import PDE.Basics.Wave.WaveGeneralSolution1D

/-!
# Second-Order 1D Equations with Factorable Principal Part

This file generalizes the d'Alembert theory of `PDE.Basics.Wave.WaveGeneralSolution1D`
and `PDE.Basics.Wave.WaveIVP1D` to constant-coefficient second-order equations whose
principal part factors into two distinct first-order transport operators:

  `(∂ₜ + a ∂ₓ)(∂ₜ + b ∂ₓ) u = u_tt + (a + b) u_xt + a b u_xx = 0`,   `a ≠ b`.

The classical wave equation `u_tt - c² u_xx = 0` is the special case `a = c`,
`b = -c`; the motivating example `u_tt + 2 u_xt - 3 u_xx = 0` is `{a, b} = {3, -1}`.

Main results:
* `Wave.factorableWaveOp` — the operator `u_tt + (a+b) u_xt + ab u_xx`.
* `Wave.IsFactorableWaveSolution1D` — the classical (`C²`) solution predicate.
* `Wave.isFactorableWaveSolution1D_travelingWaves` — for `C²` profiles `F`, `G`,
  the superposition `u(x,t) = F(x - at) + G(x - bt)` is a solution.
* `Wave.IsFactorableWaveSolution1D.exists_travelingWave_decomposition` — conversely,
  every `C²` solution has this form (via the characteristic coordinates
  `ζ = x - at`, `η = x - bt` and the mixed-derivative decomposition of
  `WaveGeneralSolution1D`); `Wave.isFactorableWaveSolution1D_iff_exists_travelingWaves`
  is the two-way version.
* `Wave.factorableIVPSolution` — the generalized d'Alembert formula
  `u(x,t) = [-b φ(x-at) + a φ(x-bt)]/(a-b) + (1/(a-b)) ∫_{x-at}^{x-bt} ψ(y) dy`
  for the initial data `u(x,0) = φ(x)`, `u_t(x,0) = ψ(x)`.
* `Wave.isFactorableWaveSolution1D_factorableIVPSolution`,
  `Wave.factorableIVPSolution_zero`, `Wave.tderiv_factorableIVPSolution_zero` —
  existence: for `φ ∈ C²`, `ψ ∈ C¹` the formula is a `C²` solution taking the data.
* `Wave.IsFactorableWaveSolution1D.eq_factorableIVPSolution` — uniqueness: every
  `C²` solution taking the data is given by the formula.

Partial derivatives are the one-variable slices `Wave.xderiv` / `Wave.tderiv`
of `PDE.Basics.Wave.WaveGeneralSolution1D`.
-/

open MeasureTheory intervalIntegral
open scoped Interval

namespace Wave

/-!
### 1. The factorable operator and its solution predicate
-/

/-- The second-order operator with factorable principal part
`(∂ₜ + a ∂ₓ)(∂ₜ + b ∂ₓ) u = u_tt + (a + b) u_xt + a b u_xx`, expressed through
the slice partial derivatives `Wave.xderiv` / `Wave.tderiv`. Its kernel consists
of the traveling-wave superpositions `F(x - at) + G(x - bt)`. -/
noncomputable def factorableWaveOp (a b : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  tderiv (tderiv u) x t + (a + b) * tderiv (xderiv u) x t
    + a * b * xderiv (xderiv u) x t

/-- A classical solution of the factorable second-order equation
`u_tt + (a + b) u_xt + a b u_xx = 0` on all of `ℝ × ℝ`: the function
`u = u(x, t)` is `C²` (jointly in both variables) and the operator vanishes
pointwise. The wave equation with speed `c` is the case `a = c`, `b = -c`. -/
structure IsFactorableWaveSolution1D (a b : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 (Function.uncurry u)
  eq : ∀ x t, factorableWaveOp a b u x t = 0

/-!
### 2. Traveling-wave solutions
-/

/-- The linear change of variables `(x, t) ↦ x + k t` is `C²`
(helper for `isFactorableWaveSolution1D_profileWave`). -/
private lemma contDiff_shiftMap' (k : ℝ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => p.1 + k * p.2) :=
  contDiff_fst.add (contDiff_const.mul contDiff_snd)

/-- Any profile wave `(x, t) ↦ G (x + k t)` with `C²` profile and `k` a root of
the characteristic polynomial `k² + (a + b) k + a b = (k + a)(k + b)` solves the
factorable equation (covers the profiles `k = -a` and `k = -b` simultaneously). -/
lemma isFactorableWaveSolution1D_profileWave {a b : ℝ} {G : ℝ → ℝ}
    (hG : ContDiff ℝ 2 G) {k : ℝ} (hk : k ^ 2 + (a + b) * k + a * b = 0) :
    IsFactorableWaveSolution1D a b (fun x t => G (x + k * t)) := by
  refine ⟨hG.comp (contDiff_shiftMap' k), fun x t => ?_⟩
  have hx : xderiv (fun x t => G (x + k * t)) = fun x t => deriv G (x + k * t) := by
    funext x t; exact xderiv_profileWave G k x t
  have ht : tderiv (fun x t => G (x + k * t)) = fun x t => k * deriv G (x + k * t) := by
    funext x t; exact tderiv_profileWave G k x t
  have htt : tderiv (tderiv (fun x t => G (x + k * t))) x t
      = k * (k * deriv (deriv G) (x + k * t)) := by
    rw [ht]
    calc tderiv (fun x t => k * deriv G (x + k * t)) x t
        = k * tderiv (fun x t => deriv G (x + k * t)) x t := by
          simp only [tderiv]; exact deriv_const_mul_field k
      _ = k * (k * deriv (deriv G) (x + k * t)) := by rw [tderiv_profileWave]
  have htx : tderiv (xderiv (fun x t => G (x + k * t))) x t
      = k * deriv (deriv G) (x + k * t) := by
    rw [hx, tderiv_profileWave]
  have hxx : xderiv (xderiv (fun x t => G (x + k * t))) x t
      = deriv (deriv G) (x + k * t) := by
    rw [hx, xderiv_profileWave]
  rw [factorableWaveOp, htt, htx, hxx]
  have : k * (k * deriv (deriv G) (x + k * t))
      + (a + b) * (k * deriv (deriv G) (x + k * t))
      + a * b * deriv (deriv G) (x + k * t)
      = (k ^ 2 + (a + b) * k + a * b) * deriv (deriv G) (x + k * t) := by ring
  rw [this, hk, zero_mul]

/-- Superposition principle: the sum of two classical solutions of the factorable
equation is again a classical solution. -/
theorem IsFactorableWaveSolution1D.add {a b : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsFactorableWaveSolution1D a b u) (hv : IsFactorableWaveSolution1D a b v) :
    IsFactorableWaveSolution1D a b (fun x t => u x t + v x t) := by
  have hud : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ => u q.1 q.2) p :=
    fun p => (hu.contDiff.differentiable (by norm_num)) p
  have hvd : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ => v q.1 q.2) p :=
    fun p => (hv.contDiff.differentiable (by norm_num)) p
  have htd : tderiv (fun x t => u x t + v x t) =
      fun x t => tderiv u x t + tderiv v x t := by
    funext x t; exact tderiv_add (hud (x, t)) (hvd (x, t))
  have hxd : xderiv (fun x t => u x t + v x t) =
      fun x t => xderiv u x t + xderiv v x t := by
    funext x t; exact xderiv_add (hud (x, t)) (hvd (x, t))
  have hutd : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ => tderiv u q.1 q.2) p :=
    fun p => ((contDiff_one_tderiv hu.contDiff).differentiable (by norm_num)) p
  have hvtd : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ => tderiv v q.1 q.2) p :=
    fun p => ((contDiff_one_tderiv hv.contDiff).differentiable (by norm_num)) p
  have huxd : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ => xderiv u q.1 q.2) p :=
    fun p => ((contDiff_one_xderiv hu.contDiff).differentiable (by norm_num)) p
  have hvxd : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ => xderiv v q.1 q.2) p :=
    fun p => ((contDiff_one_xderiv hv.contDiff).differentiable (by norm_num)) p
  refine ⟨(hu.contDiff.add hv.contDiff : _), fun x t => ?_⟩
  have hu0 := hu.eq x t
  have hv0 := hv.eq x t
  rw [factorableWaveOp] at hu0 hv0 ⊢
  rw [htd, hxd, tderiv_add (hutd (x, t)) (hvtd (x, t)),
    xderiv_add (huxd (x, t)) (hvxd (x, t)), tderiv_add (huxd (x, t)) (hvxd (x, t))]
  linarith

/-- For arbitrary `C²` profiles `F` and `G`, the superposition
`u(x, t) = F (x - a t) + G (x - b t)` is a classical solution of the factorable
equation `u_tt + (a + b) u_xt + a b u_xx = 0` (easy direction of the general
solution theorem). -/
theorem isFactorableWaveSolution1D_travelingWaves {a b : ℝ} {F G : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) :
    IsFactorableWaveSolution1D a b (fun x t => F (x - a * t) + G (x - b * t)) := by
  have h1 : IsFactorableWaveSolution1D a b (fun x t => F (x + (-a) * t)) :=
    isFactorableWaveSolution1D_profileWave hF (by ring)
  have h2 : IsFactorableWaveSolution1D a b (fun x t => G (x + (-b) * t)) :=
    isFactorableWaveSolution1D_profileWave hG (by ring)
  have h := h1.add h2
  have hfun : (fun x t => F (x + (-a) * t) + G (x + (-b) * t)) =
      fun x t => F (x - a * t) + G (x - b * t) := by
    funext x t
    rw [show x + (-a) * t = x - a * t by ring, show x + (-b) * t = x - b * t by ring]
  rwa [hfun] at h

/-!
### 3. Characteristic coordinates

The change of variables `ζ = x - at`, `η = x - bt` (inverted:
`x = (bζ - aη)/(b - a)`, `t = (ζ - η)/(b - a)`, valid for `a ≠ b`) turns the
factorable operator into a multiple of the mixed second derivative `∂_ζ ∂_η`.
-/

/-- `u` expressed in the characteristic coordinates `ζ = x - at`, `η = x - bt`:
`charCoordsFactorable a b u ζ η = u ((bζ - aη)/(b - a)) ((ζ - η)/(b - a))`. -/
noncomputable def charCoordsFactorable (a b : ℝ) (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun ζ η => u ((b * ζ - a * η) / (b - a)) ((ζ - η) / (b - a))

/-- The characteristic-coordinate expression of a `C²` function is `C²`
(the change of variables is linear). -/
theorem contDiff_charCoordsFactorable {a b : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2)) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => charCoordsFactorable a b u p.1 p.2) := by
  have hlin : ContDiff ℝ 2 (fun p : ℝ × ℝ =>
      ((b * p.1 - a * p.2) / (b - a), (p.1 - p.2) / (b - a))) :=
    (((contDiff_const.mul contDiff_fst).sub
        (contDiff_const.mul contDiff_snd)).div_const (b - a)).prodMk
      ((contDiff_fst.sub contDiff_snd).div_const (b - a))
  exact hu.comp hlin

/-- Derivative of the `ζ`-slice of `w` in the factorable characteristic
coordinates: `∂_ζ [w((bζ-aη)/(b-a), (ζ-η)/(b-a))] = (b/(b-a)) w_x + (1/(b-a)) w_t`
(helper). -/
lemma hasDerivAt_charSliceFactorable_fst {a b : ℝ} {w : ℝ → ℝ → ℝ} {ζ η : ℝ}
    (hw : DifferentiableAt ℝ (fun p : ℝ × ℝ => w p.1 p.2)
      ((b * ζ - a * η) / (b - a), (ζ - η) / (b - a))) :
    HasDerivAt (fun ξ => w ((b * ξ - a * η) / (b - a)) ((ξ - η) / (b - a)))
      (b / (b - a) * xderiv w ((b * ζ - a * η) / (b - a)) ((ζ - η) / (b - a)) +
        1 / (b - a) * tderiv w ((b * ζ - a * η) / (b - a)) ((ζ - η) / (b - a))) ζ := by
  have hp1 : b / (b - a) * ζ + -(a * η / (b - a)) = (b * ζ - a * η) / (b - a) := by
    ring
  have hp2 : 1 / (b - a) * ζ + -(η / (b - a)) = (ζ - η) / (b - a) := by ring
  have h := hasDerivAt_affine_slice (w := w) (α := b / (b - a))
    (β := -(a * η / (b - a))) (γ := 1 / (b - a)) (δ := -(η / (b - a))) (s := ζ)
    (by rw [hp1, hp2]; exact hw)
  rw [hp1, hp2] at h
  have hfun : (fun s' => w (b / (b - a) * s' + -(a * η / (b - a)))
      (1 / (b - a) * s' + -(η / (b - a)))) =
      fun ξ => w ((b * ξ - a * η) / (b - a)) ((ξ - η) / (b - a)) := by
    funext ξ
    rw [show b / (b - a) * ξ + -(a * η / (b - a)) = (b * ξ - a * η) / (b - a) by ring,
      show 1 / (b - a) * ξ + -(η / (b - a)) = (ξ - η) / (b - a) by ring]
  rwa [hfun] at h

/-- Derivative of the `η`-slice of `w` in the factorable characteristic
coordinates: `∂_η [w((bζ-aη)/(b-a), (ζ-η)/(b-a))] = (-a/(b-a)) w_x - (1/(b-a)) w_t`
(helper). -/
lemma hasDerivAt_charSliceFactorable_snd {a b : ℝ} {w : ℝ → ℝ → ℝ} {ζ η : ℝ}
    (hw : DifferentiableAt ℝ (fun p : ℝ × ℝ => w p.1 p.2)
      ((b * ζ - a * η) / (b - a), (ζ - η) / (b - a))) :
    HasDerivAt (fun τ => w ((b * ζ - a * τ) / (b - a)) ((ζ - τ) / (b - a)))
      (-a / (b - a) * xderiv w ((b * ζ - a * η) / (b - a)) ((ζ - η) / (b - a)) -
        1 / (b - a) * tderiv w ((b * ζ - a * η) / (b - a)) ((ζ - η) / (b - a))) η := by
  have hp1 : -a / (b - a) * η + b * ζ / (b - a) = (b * ζ - a * η) / (b - a) := by
    ring
  have hp2 : -(1 / (b - a)) * η + ζ / (b - a) = (ζ - η) / (b - a) := by ring
  have h := hasDerivAt_affine_slice (w := w) (α := -a / (b - a))
    (β := b * ζ / (b - a)) (γ := -(1 / (b - a))) (δ := ζ / (b - a)) (s := η)
    (by rw [hp1, hp2]; exact hw)
  rw [hp1, hp2] at h
  have hfun : (fun s' => w (-a / (b - a) * s' + b * ζ / (b - a))
      (-(1 / (b - a)) * s' + ζ / (b - a))) =
      fun τ => w ((b * ζ - a * τ) / (b - a)) ((ζ - τ) / (b - a)) := by
    funext τ
    rw [show -a / (b - a) * τ + b * ζ / (b - a) = (b * ζ - a * τ) / (b - a) by ring,
      show -(1 / (b - a)) * τ + ζ / (b - a) = (ζ - τ) / (b - a) by ring]
  rw [hfun] at h
  have hval : -a / (b - a) * xderiv w ((b * ζ - a * η) / (b - a)) ((ζ - η) / (b - a)) +
      -(1 / (b - a)) * tderiv w ((b * ζ - a * η) / (b - a)) ((ζ - η) / (b - a)) =
      -a / (b - a) * xderiv w ((b * ζ - a * η) / (b - a)) ((ζ - η) / (b - a)) -
        1 / (b - a) * tderiv w ((b * ζ - a * η) / (b - a)) ((ζ - η) / (b - a)) := by
    ring
  rwa [hval] at h

/-- First characteristic partial:
`∂_η (charCoordsFactorable a b u) = (-a/(b-a)) u_x - (1/(b-a)) u_t`
at the transported point (helper). -/
lemma tderiv_charCoordsFactorable_eq {a b : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2)) (ζ η : ℝ) :
    tderiv (charCoordsFactorable a b u) ζ η =
      -a / (b - a) * xderiv u ((b * ζ - a * η) / (b - a)) ((ζ - η) / (b - a)) -
        1 / (b - a) * tderiv u ((b * ζ - a * η) / (b - a)) ((ζ - η) / (b - a)) := by
  have hw : DifferentiableAt ℝ (fun p : ℝ × ℝ => u p.1 p.2)
      ((b * ζ - a * η) / (b - a), (ζ - η) / (b - a)) :=
    (hu.differentiable (by norm_num)) _
  exact (hasDerivAt_charSliceFactorable_snd hw).deriv

/-- In characteristic coordinates the factorable operator becomes a multiple of
the mixed second derivative: for `C²` functions `u` and `a ≠ b`,
`(∂_ζ ∂_η (charCoordsFactorable a b u))(ζ, η) = -(1/(b-a)²) ⬝ (factorableWaveOp a b u)`
evaluated at `x = (bζ - aη)/(b - a)`, `t = (ζ - η)/(b - a)`. The chain rule
gives `∂_ζ = (b w_x + w_t)/(b-a)`, `∂_η = -(a w_x + w_t)/(b-a)`, so
`∂_ζ ∂_η u = -(u_tt + (a+b) u_xt + ab u_xx)/(b-a)²`. -/
theorem tderiv_xderiv_charCoordsFactorable {a b : ℝ} (hab : a ≠ b)
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2)) (ζ η : ℝ) :
    xderiv (tderiv (charCoordsFactorable a b u)) ζ η =
      -(1 / (b - a) ^ 2) *
        factorableWaveOp a b u ((b * ζ - a * η) / (b - a)) ((ζ - η) / (b - a)) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  -- Rewrite the inner slice function via `tderiv_charCoordsFactorable_eq`.
  have hfun : (fun ξ => tderiv (charCoordsFactorable a b u) ξ η) =
      fun ξ => -a / (b - a) * xderiv u ((b * ξ - a * η) / (b - a)) ((ξ - η) / (b - a)) -
        1 / (b - a) * tderiv u ((b * ξ - a * η) / (b - a)) ((ξ - η) / (b - a)) := by
    funext ξ
    exact tderiv_charCoordsFactorable_eq hu ξ η
  -- Differentiate each summand along the `ζ`-characteristic slice.
  have hxd : DifferentiableAt ℝ (fun p : ℝ × ℝ => xderiv u p.1 p.2)
      ((b * ζ - a * η) / (b - a), (ζ - η) / (b - a)) :=
    ((contDiff_one_xderiv hu).differentiable (by norm_num)) _
  have htd : DifferentiableAt ℝ (fun p : ℝ × ℝ => tderiv u p.1 p.2)
      ((b * ζ - a * η) / (b - a), (ζ - η) / (b - a)) :=
    ((contDiff_one_tderiv hu).differentiable (by norm_num)) _
  have h1 := (hasDerivAt_charSliceFactorable_fst (w := xderiv u) hxd).const_mul
    (-a / (b - a) : ℝ)
  have h2 := (hasDerivAt_charSliceFactorable_fst (w := tderiv u) htd).const_mul
    (1 / (b - a) : ℝ)
  have hderiv : deriv (fun ξ =>
      -a / (b - a) * xderiv u ((b * ξ - a * η) / (b - a)) ((ξ - η) / (b - a)) -
        1 / (b - a) * tderiv u ((b * ξ - a * η) / (b - a)) ((ξ - η) / (b - a))) ζ =
      -a / (b - a) *
        (b / (b - a) * xderiv (xderiv u) ((b * ζ - a * η) / (b - a)) ((ζ - η) / (b - a)) +
          1 / (b - a) * tderiv (xderiv u) ((b * ζ - a * η) / (b - a)) ((ζ - η) / (b - a))) -
      1 / (b - a) *
        (b / (b - a) * xderiv (tderiv u) ((b * ζ - a * η) / (b - a)) ((ζ - η) / (b - a)) +
          1 / (b - a) * tderiv (tderiv u) ((b * ζ - a * η) / (b - a)) ((ζ - η) / (b - a))) :=
    (h1.sub h2).deriv
  rw [xderiv, hfun, hderiv]
  -- Mixed partials commute (Clairaut), then pure field algebra.
  rw [← tderiv_xderiv_comm hu, factorableWaveOp]
  field_simp
  ring

/-!
### 4. The general solution of the factorable equation
-/

/-- **General solution of the factorable equation**, hard direction: every
classical `C²` solution of `u_tt + (a + b) u_xt + a b u_xx = 0` with `a ≠ b` is
the superposition of two traveling waves, `u(x, t) = F (x - a t) + G (x - b t)`,
with `C²` profiles `F` and `G` (via the characteristic coordinates and the
mixed-derivative decomposition
`Wave.exists_add_decomposition_of_mixed_deriv_eq_zero`). -/
theorem IsFactorableWaveSolution1D.exists_travelingWave_decomposition {a b : ℝ}
    (hab : a ≠ b) {u : ℝ → ℝ → ℝ} (hu : IsFactorableWaveSolution1D a b u) :
    ∃ F G : ℝ → ℝ, ContDiff ℝ 2 F ∧ ContDiff ℝ 2 G ∧
      ∀ x t, u x t = F (x - a * t) + G (x - b * t) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  -- The characteristic-coordinate expression has vanishing mixed partial.
  have hv : ContDiff ℝ 2 (fun p : ℝ × ℝ => charCoordsFactorable a b u p.1 p.2) :=
    contDiff_charCoordsFactorable hu.contDiff
  have hmixed : ∀ ζ η, xderiv (tderiv (charCoordsFactorable a b u)) ζ η = 0 := by
    intro ζ η
    rw [tderiv_xderiv_charCoordsFactorable hab hu.contDiff ζ η, hu.eq]
    ring
  -- Split `v(ζ,η) = F(ζ) + G(η)` and substitute back.
  obtain ⟨F, G, hF, hG, hFG⟩ :=
    exists_add_decomposition_of_mixed_deriv_eq_zero hv hmixed
  refine ⟨F, G, hF, hG, fun x t => ?_⟩
  have hback : charCoordsFactorable a b u (x - a * t) (x - b * t) = u x t := by
    rw [charCoordsFactorable]
    congr 1
    · field_simp
      ring
    · field_simp
      ring
  rw [← hback, hFG]

/-- **General solution of the factorable equation**, two-way version: a `C²`
function `u` satisfies `u_tt + (a + b) u_xt + a b u_xx = 0` (`a ≠ b`) if and
only if it has the form `u(x, t) = F (x - a t) + G (x - b t)` for some `C²`
profiles `F` and `G`. (The regularity hypothesis `hu` is kept for alignment
with the informal statement; the reverse implication re-derives it from the
profiles.) -/
theorem isFactorableWaveSolution1D_iff_exists_travelingWaves {a b : ℝ} (hab : a ≠ b)
    {u : ℝ → ℝ → ℝ} (_hu : ContDiff ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2)) :
    IsFactorableWaveSolution1D a b u ↔
      ∃ F G : ℝ → ℝ, ContDiff ℝ 2 F ∧ ContDiff ℝ 2 G ∧
        ∀ x t, u x t = F (x - a * t) + G (x - b * t) := by
  constructor
  · exact fun h => h.exists_travelingWave_decomposition hab
  · rintro ⟨F, G, hF, hG, hFG⟩
    have huF : u = fun x t => F (x - a * t) + G (x - b * t) := by
      funext x t; exact hFG x t
    rw [huF]
    exact isFactorableWaveSolution1D_travelingWaves hF hG

/-!
### 5. The initial value problem: the generalized d'Alembert formula

For the data `u(x,0) = φ(x)`, `u_t(x,0) = ψ(x)` the profiles satisfy
`F + G = φ` and `-a F' - b G' = ψ`, so `F' = -(b φ' + ψ)/(a - b)` and
`G' = (a φ' + ψ)/(a - b)`; integrating and assembling gives the formula below
(the wave case `a = c`, `b = -c` recovers d'Alembert's formula).
-/

/-- **The generalized d'Alembert expression** for the factorable equation with
speeds `a ≠ b`, initial displacement `φ`, and initial velocity `ψ`:
`u(x,t) = [-b φ(x - at) + a φ(x - bt)]/(a - b) + (1/(a - b)) ∫_{x-at}^{x-bt} ψ(y) dy`. -/
noncomputable def factorableIVPSolution (a b : ℝ) (φ ψ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (-b * φ (x - a * t) + a * φ (x - b * t)) / (a - b)
    + 1 / (a - b) * ∫ y in (x - a * t)..(x - b * t), ψ y

/-- Time derivative of a two-speed traveling-wave superposition
`τ ↦ F (x - aτ) + G (x - bτ)` (chain-rule helper). -/
lemma tderiv_travelingWavesFactorable {a b : ℝ} {F G : ℝ → ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (x t : ℝ) :
    tderiv (fun x t => F (x - a * t) + G (x - b * t)) x t
      = -a * deriv F (x - a * t) - b * deriv G (x - b * t) := by
  have hin₁ : HasDerivAt (fun τ : ℝ => x - a * τ) (-a) t := by
    simpa using ((hasDerivAt_id t).const_mul a).const_sub x
  have hin₂ : HasDerivAt (fun τ : ℝ => x - b * τ) (-b) t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_sub x
  have h1 : HasDerivAt (fun τ => F (x - a * τ)) (deriv F (x - a * t) * (-a)) t :=
    ((hF _).hasDerivAt).comp t hin₁
  have h2 : HasDerivAt (fun τ => G (x - b * τ)) (deriv G (x - b * t) * (-b)) t :=
    ((hG _).hasDerivAt).comp t hin₂
  have hsum : HasDerivAt (fun τ => F (x - a * τ) + G (x - b * τ))
      (deriv F (x - a * t) * (-a) + deriv G (x - b * t) * (-b)) t := h1.add h2
  show deriv (fun τ => F (x - a * τ) + G (x - b * τ)) t = _
  rw [hsum.deriv]; ring

/-- Fundamental theorem of calculus for a `C²` function (helper):
`∫_p^q h' = h(q) - h(p)`. -/
private lemma integral_deriv_eq_sub_of_contDiff' {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (p q : ℝ) : ∫ s in p..q, deriv h s = h q - h p := by
  have hd : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv.mp hh).2.2
  exact intervalIntegral.integral_deriv_eq_sub
    (fun s _ => (hh.differentiable (by norm_num)) s)
    (hd.continuous.intervalIntegrable p q)

/-- **Existence via the generalized d'Alembert formula.** For `a ≠ b`, `φ ∈ C²`,
and `ψ ∈ C¹`, the expression `factorableIVPSolution a b φ ψ` is a classical
solution of the factorable equation taking the initial displacement `φ` and the
initial velocity `ψ` at `t = 0`. -/
theorem isFactorableWaveSolution1D_factorableIVPSolution {a b : ℝ} (hab : a ≠ b)
    {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 1 ψ) :
    IsFactorableWaveSolution1D a b (factorableIVPSolution a b φ ψ) ∧
      (∀ x, factorableIVPSolution a b φ ψ x 0 = φ x) ∧
      ∀ x, tderiv (factorableIVPSolution a b φ ψ) x 0 = ψ x := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  -- the antiderivative of `ψ` vanishing at `0`
  set Ψ : ℝ → ℝ := fun α => ∫ s in (0:ℝ)..α, ψ s with hΨdef
  have hΨderiv : ∀ α : ℝ, HasDerivAt Ψ (ψ α) α := fun α =>
    (hψ.continuous.integral_hasStrictDerivAt 0 α).hasDerivAt
  have hΨ2 : ContDiff ℝ 2 Ψ := by
    have hderiv : deriv Ψ = ψ := funext fun α => (hΨderiv α).deriv
    have h : ContDiff ℝ (1 + 1) Ψ :=
      (contDiff_succ_iff_deriv (n := 1)).mpr
        ⟨fun α => (hΨderiv α).differentiableAt, by simp, by rw [hderiv]; exact hψ⟩
    norm_num at h
    exact h
  -- the traveling-wave profiles: `F + G = φ`, `-a F' - b G' = ψ`
  set F : ℝ → ℝ := fun α => (-b * φ α - Ψ α) / (a - b) with hFdef
  set G : ℝ → ℝ := fun α => (a * φ α + Ψ α) / (a - b) with hGdef
  have hF : ContDiff ℝ 2 F := ((contDiff_const.mul hφ).sub hΨ2).div_const (a - b)
  have hG : ContDiff ℝ 2 G := ((contDiff_const.mul hφ).add hΨ2).div_const (a - b)
  have hF' : ∀ α : ℝ, HasDerivAt F ((-b * deriv φ α - ψ α) / (a - b)) α := fun α =>
    ((((hφ.differentiable (by norm_num)) α).hasDerivAt.const_mul (-b)).sub
      (hΨderiv α)).div_const (a - b)
  have hG' : ∀ α : ℝ, HasDerivAt G ((a * deriv φ α + ψ α) / (a - b)) α := fun α =>
    ((((hφ.differentiable (by norm_num)) α).hasDerivAt.const_mul a).add
      (hΨderiv α)).div_const (a - b)
  -- identify the formula with the superposition `F(x - at) + G(x - bt)`
  have hueq : factorableIVPSolution a b φ ψ =
      fun x t => F (x - a * t) + G (x - b * t) := by
    funext x t
    have hsplit : ∫ y in (x - a * t)..(x - b * t), ψ y
        = Ψ (x - b * t) - Ψ (x - a * t) := by
      rw [hΨdef]
      exact (intervalIntegral.integral_interval_sub_left
        (hψ.continuous.intervalIntegrable _ _)
        (hψ.continuous.intervalIntegrable _ _)).symm
    simp only [factorableIVPSolution, hFdef, hGdef, hsplit]
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- the PDE
    rw [hueq]
    exact isFactorableWaveSolution1D_travelingWaves hF hG
  · -- initial displacement
    intro x
    rw [hueq]
    simp only [hFdef, hGdef, mul_zero, sub_zero]
    field_simp
    ring
  · -- initial velocity
    intro x
    rw [hueq, tderiv_travelingWavesFactorable
      (hF.differentiable (by norm_num)) (hG.differentiable (by norm_num))]
    simp only [mul_zero, sub_zero]
    rw [(hF' x).deriv, (hG' x).deriv]
    field_simp
    ring

/-- **The generalized d'Alembert formula / uniqueness.** Every classical `C²`
solution of the factorable equation with `a ≠ b` taking the initial displacement
`φ` and the initial velocity `ψ` at `t = 0` is given by
`factorableIVPSolution a b φ ψ` (mirrors `IsSolutionWaveIVP1D.eq_dAlembert`). -/
theorem IsFactorableWaveSolution1D.eq_factorableIVPSolution {a b : ℝ} (hab : a ≠ b)
    {φ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsFactorableWaveSolution1D a b u)
    (hφ0 : ∀ x, u x 0 = φ x) (hψ0 : ∀ x, tderiv u x 0 = ψ x) (x t : ℝ) :
    u x t = factorableIVPSolution a b φ ψ x t := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  -- decompose into traveling waves
  obtain ⟨F, G, hF, hG, huFG⟩ := hu.exists_travelingWave_decomposition hab
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hG1 : Differentiable ℝ G := hG.differentiable (by norm_num)
  -- initial displacement: `F + G = φ`
  have hsum : ∀ α : ℝ, F α + G α = φ α := fun α => by
    have h := (huFG α 0).symm.trans (hφ0 α)
    simpa using h
  -- initial velocity: `-a F' - b G' = ψ`
  have hvel : ∀ α : ℝ, -a * deriv F α - b * deriv G α = ψ α := fun α => by
    have hslice : u = fun x t => F (x - a * t) + G (x - b * t) := by
      funext x t; exact huFG x t
    have hd := tderiv_travelingWavesFactorable (a := a) (b := b) hF1 hG1 α 0
    rw [← hψ0 α, hslice, hd]
    simp
  -- evaluate the integral in the formula via the fundamental theorem of calculus
  have hFd1 : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.mp hF).2.2
  have hGd1 : ContDiff ℝ 1 (deriv G) := (contDiff_succ_iff_deriv.mp hG).2.2
  have hFdc : Continuous (deriv F) := hFd1.continuous
  have hGdc : Continuous (deriv G) := hGd1.continuous
  have hψint : ∫ y in (x - a * t)..(x - b * t), ψ y
      = -a * (F (x - b * t) - F (x - a * t)) - b * (G (x - b * t) - G (x - a * t)) := by
    have hψeq : ψ = fun s => -a * deriv F s - b * deriv G s :=
      funext fun s => (hvel s).symm
    have hsub : ∫ y in (x - a * t)..(x - b * t),
          ((fun s => -a * deriv F s) y - (fun s => b * deriv G s) y)
        = (∫ y in (x - a * t)..(x - b * t), -a * deriv F y)
          - ∫ y in (x - a * t)..(x - b * t), b * deriv G y :=
      intervalIntegral.integral_sub
        ((continuous_const.mul hFdc).intervalIntegrable _ _)
        ((continuous_const.mul hGdc).intervalIntegrable _ _)
    rw [hψeq]
    rw [show (∫ y in (x - a * t)..(x - b * t), -a * deriv F y - b * deriv G y)
        = ∫ y in (x - a * t)..(x - b * t),
            ((fun s => -a * deriv F s) y - (fun s => b * deriv G s) y) from rfl,
      hsub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_deriv_eq_sub_of_contDiff' hF, integral_deriv_eq_sub_of_contDiff' hG]
  -- assemble
  rw [huFG x t]
  simp only [factorableIVPSolution, hψint,
    ← hsum (x - a * t), ← hsum (x - b * t)]
  field_simp
  ring

/-- **Uniqueness of the classical solution of the factorable IVP.** Two
classical solutions with the same initial data coincide. -/
theorem IsFactorableWaveSolution1D.unique {a b : ℝ} (hab : a ≠ b)
    {φ ψ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsFactorableWaveSolution1D a b u)
    (hv : IsFactorableWaveSolution1D a b v)
    (huφ : ∀ x, u x 0 = φ x) (huψ : ∀ x, tderiv u x 0 = ψ x)
    (hvφ : ∀ x, v x 0 = φ x) (hvψ : ∀ x, tderiv v x 0 = ψ x) : u = v := by
  funext x t
  rw [hu.eq_factorableIVPSolution hab huφ huψ x t,
    hv.eq_factorableIVPSolution hab hvφ hvψ x t]

end Wave
