import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import PDE.Basics.Wave.WaveGeneralSolution1D

/-!
# The Initial Value Problem for the 1D Wave Equation: D'Alembert's Formula

This file formalizes D'Alembert's solution formula for the initial value problem
for the one-dimensional wave equation on the whole line,

  `u_tt = c² u_xx`,  `u(x,0) = φ(x)`,  `u_t(x,0) = ψ(x)`,

following Rustom Choksi's Partial Differential Equations book (Chapter 3.3).

We establish:
1.  The D'Alembert expression
    `u(x,t) = ½[φ(x+ct) + φ(x-ct)] + (1/2c) ∫_{x-ct}^{x+ct} ψ(s) ds`.
2.  The classical-solution predicate for the whole-line IVP.
3.  D'Alembert's formula: every classical solution of the IVP is given by the
    D'Alembert expression (Theorem 3.1).
4.  Existence: for `φ ∈ C²` and `ψ ∈ C¹` the D'Alembert expression solves the IVP.
5.  Uniqueness of the classical solution, as a corollary.

The informal source states the wave equation for `t > 0`; here classical solutions
are taken `C²` on all of `ℝ²` (the wave equation is time reversible, and this is the
setting in which the general-solution decomposition `u = f(x+ct) + g(x-ct)` is proved),
with the initial data read off at `t = 0`.

## Reference

This formalization follows Chapter 3.3, ["Partial Differential Equations, A First Course"](https://bookstore.ams.org/amstext-54/) by Professor [Rustom Choksi](https://scholar.google.com/citations?user=Fk1zaTgAAAAJ&hl=en).

-/

open MeasureTheory intervalIntegral
open scoped Interval

namespace Wave

/-- **The D'Alembert expression.** For wave speed `c`, initial displacement `φ`, and
initial velocity `ψ`, this is the right-hand side of D'Alembert's formula
`½ [φ(x+ct) + φ(x-ct)] + (1/2c) ∫_{x-ct}^{x+ct} ψ(s) ds`. -/
noncomputable def dAlembert (c : ℝ) (φ ψ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (φ (x + c * t) + φ (x - c * t)) / 2
    + (1 / (2 * c)) * ∫ s in (x - c * t)..(x + c * t), ψ s

/-- `u` is a classical solution of the initial value problem for the 1D wave equation
on the whole line with wave speed `c`, initial displacement `φ`, and initial
velocity `ψ`:

  `u_tt = c² u_xx` on `ℝ × ℝ`, `u(x,0) = φ(x)`, `u_t(x,0) = ψ(x)`.

Here `u x t` is the displacement at position `x` and time `t`, and `u` is required
to be `C²` in both variables jointly. -/
structure IsSolutionWaveIVP1D (c : ℝ) (φ ψ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- The solution is twice continuously differentiable jointly in `(x, t)`. -/
  contDiff : ContDiff ℝ 2 (Function.uncurry u)
  /-- The wave equation `u_tt = c² u_xx` holds everywhere. -/
  waveEq : ∀ x t : ℝ,
    deriv (deriv (u x)) t = c ^ 2 * deriv (deriv fun ξ => u ξ t) x
  /-- Initial displacement: `u(x, 0) = φ(x)`. -/
  initPos : ∀ x : ℝ, u x 0 = φ x
  /-- Initial velocity: `u_t(x, 0) = ψ(x)`. -/
  initVel : ∀ x : ℝ, deriv (u x) 0 = ψ x

/-- Time derivative of a traveling-wave superposition `τ ↦ f (x + cτ) + g (x - cτ)`
(chain-rule helper for D'Alembert's formula). -/
private lemma hasDerivAt_superposition_snd {c : ℝ} {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x t : ℝ) :
    HasDerivAt (fun τ => f (x + c * τ) + g (x - c * τ))
      (c * deriv f (x + c * t) - c * deriv g (x - c * t)) t := by
  have hin₁ : HasDerivAt (fun τ : ℝ => x + c * τ) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add x
  have hin₂ : HasDerivAt (fun τ : ℝ => x - c * τ) (-c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_sub x
  have h1 : HasDerivAt (fun τ => f (x + c * τ)) (deriv f (x + c * t) * c) t :=
    ((hf _).hasDerivAt).comp t hin₁
  have h2 : HasDerivAt (fun τ => g (x - c * τ)) (deriv g (x - c * t) * (-c)) t :=
    ((hg _).hasDerivAt).comp t hin₂
  have hval : c * deriv f (x + c * t) - c * deriv g (x - c * t)
      = deriv f (x + c * t) * c + deriv g (x - c * t) * (-c) := by ring
  rw [hval]
  exact h1.add h2

/-- Fundamental theorem of calculus for a `C²` function
(helper for D'Alembert's formula): `∫_a^b h' = h(b) - h(a)`. -/
private lemma integral_deriv_eq_sub_of_contDiff {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (a b : ℝ) : ∫ s in a..b, deriv h s = h b - h a := by
  have hd : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv.mp hh).2.2
  exact intervalIntegral.integral_deriv_eq_sub
    (fun s _ => (hh.differentiable (by norm_num)) s)
    (hd.continuous.intervalIntegrable a b)

/-- **D'Alembert's formula** (Theorem 3.1). Every classical solution of the initial
value problem for the 1D wave equation on the whole line is given by
`u(x,t) = ½ [φ(x+ct) + φ(x-ct)] + (1/2c) ∫_{x-ct}^{x+ct} ψ(s) ds`. -/
theorem IsSolutionWaveIVP1D.eq_dAlembert {c : ℝ} (hc : 0 < c) {φ ψ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsSolutionWaveIVP1D c φ ψ u) (x t : ℝ) :
    u x t = dAlembert c φ ψ x t := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  -- `u` is a classical wave solution in the sense of `WaveGeneralSolution1D`
  have huw : IsWaveSolution1D c u :=
    ⟨hu.contDiff, fun x t => hu.waveEq x t⟩
  -- decompose into traveling waves (Proposition 3.2.1)
  obtain ⟨F, G, hF, hG, huFG⟩ := huw.exists_travelingWave_decomposition hc
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hG1 : Differentiable ℝ G := hG.differentiable (by norm_num)
  -- initial displacement: `F + G = φ`
  have hsum : ∀ α : ℝ, F α + G α = φ α := fun α => by
    have h := (huFG α 0).symm.trans (hu.initPos α)
    simpa using h
  -- initial velocity: `c F' - c G' = ψ`
  have hvel : ∀ α : ℝ, c * deriv F α - c * deriv G α = ψ α := fun α => by
    have hslice : u α = fun τ => F (α + c * τ) + G (α - c * τ) :=
      funext fun τ => huFG α τ
    have hd := (hasDerivAt_superposition_snd (c := c) hF1 hG1 α 0).deriv
    rw [← hu.initVel α, hslice]
    simpa using hd.symm
  -- evaluate the D'Alembert integral via the fundamental theorem of calculus
  have hFd1 : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.mp hF).2.2
  have hGd1 : ContDiff ℝ 1 (deriv G) := (contDiff_succ_iff_deriv.mp hG).2.2
  have hFdc : Continuous (deriv F) := hFd1.continuous
  have hGdc : Continuous (deriv G) := hGd1.continuous
  have hψint : ∫ s in (x - c * t)..(x + c * t), ψ s
      = c * (F (x + c * t) - F (x - c * t)) - c * (G (x + c * t) - G (x - c * t)) := by
    have hψeq : ψ = fun s => c * deriv F s - c * deriv G s :=
      funext fun s => (hvel s).symm
    have hsub : ∫ s in (x - c * t)..(x + c * t),
          ((fun s => c * deriv F s) s - (fun s => c * deriv G s) s)
        = (∫ s in (x - c * t)..(x + c * t), c * deriv F s)
          - ∫ s in (x - c * t)..(x + c * t), c * deriv G s :=
      intervalIntegral.integral_sub
        ((continuous_const.mul hFdc).intervalIntegrable _ _)
        ((continuous_const.mul hGdc).intervalIntegrable _ _)
    rw [hψeq]
    rw [show (∫ s in (x - c * t)..(x + c * t), c * deriv F s - c * deriv G s)
        = ∫ s in (x - c * t)..(x + c * t),
            ((fun s => c * deriv F s) s - (fun s => c * deriv G s) s) from rfl,
      hsub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_deriv_eq_sub_of_contDiff hF, integral_deriv_eq_sub_of_contDiff hG]
  -- assemble
  rw [huFG x t]
  simp only [dAlembert, hψint, ← hsum (x + c * t), ← hsum (x - c * t)]
  field_simp
  ring

/-- Helper: any superposition `u(x,t) = f(x+ct) + g(x-ct)` of `C²` traveling waves is a
classical solution of the whole-line IVP with data `φ = f + g`, `ψ = c f' - c g'`. -/
theorem isSolutionWaveIVP1D_travelingWaves {c : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    IsSolutionWaveIVP1D c (fun x => f x + g x)
      (fun x => c * deriv f x - c * deriv g x)
      (fun x t => f (x + c * t) + g (x - c * t)) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hfd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hgd : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hfd1 : Differentiable ℝ (deriv f) := hfd.differentiable (by norm_num)
  have hgd1 : Differentiable ℝ (deriv g) := hgd.differentiable (by norm_num)
  -- derivatives of the inner affine maps
  have hin₁ : ∀ x t : ℝ, HasDerivAt (fun τ : ℝ => x + c * τ) c t := fun x t => by
    simpa using ((hasDerivAt_id t).const_mul c).const_add x
  have hin₂ : ∀ x t : ℝ, HasDerivAt (fun τ : ℝ => x - c * τ) (-c) t := fun x t => by
    simpa using ((hasDerivAt_id t).const_mul c).const_sub x
  -- first t-derivative
  have hut : ∀ x t : ℝ, HasDerivAt (fun τ => f (x + c * τ) + g (x - c * τ))
      (c * deriv f (x + c * t) - c * deriv g (x - c * t)) t := by
    intro x t
    have h1 : HasDerivAt (fun τ => f (x + c * τ)) (deriv f (x + c * t) * c) t :=
      ((hf1 _).hasDerivAt).comp t (hin₁ x t)
    have h2 : HasDerivAt (fun τ => g (x - c * τ)) (deriv g (x - c * t) * (-c)) t :=
      ((hg1 _).hasDerivAt).comp t (hin₂ x t)
    have hval : c * deriv f (x + c * t) - c * deriv g (x - c * t)
        = deriv f (x + c * t) * c + deriv g (x - c * t) * (-c) := by ring
    rw [hval]
    exact h1.add h2
  have hut_eq : ∀ x : ℝ, (deriv fun τ => f (x + c * τ) + g (x - c * τ))
      = fun t => c * deriv f (x + c * t) - c * deriv g (x - c * t) :=
    fun x => funext fun t => (hut x t).deriv
  -- second t-derivative
  have hutt : ∀ x t : ℝ,
      HasDerivAt (fun τ => c * deriv f (x + c * τ) - c * deriv g (x - c * τ))
        (c ^ 2 * deriv (deriv f) (x + c * t) + c ^ 2 * deriv (deriv g) (x - c * t)) t := by
    intro x t
    have h1 : HasDerivAt (fun τ => deriv f (x + c * τ)) (deriv (deriv f) (x + c * t) * c) t :=
      ((hfd1 _).hasDerivAt).comp t (hin₁ x t)
    have h2 : HasDerivAt (fun τ => deriv g (x - c * τ)) (deriv (deriv g) (x - c * t) * (-c)) t :=
      ((hgd1 _).hasDerivAt).comp t (hin₂ x t)
    have hval : c ^ 2 * deriv (deriv f) (x + c * t) + c ^ 2 * deriv (deriv g) (x - c * t)
        = c * (deriv (deriv f) (x + c * t) * c) - c * (deriv (deriv g) (x - c * t) * (-c)) := by
      ring
    rw [hval]
    exact (h1.const_mul c).sub (h2.const_mul c)
  -- first x-derivative
  have hux : ∀ t x : ℝ, HasDerivAt (fun ξ => f (ξ + c * t) + g (ξ - c * t))
      (deriv f (x + c * t) + deriv g (x - c * t)) x := by
    intro t x
    have h1 : HasDerivAt (fun ξ => f (ξ + c * t)) (deriv f (x + c * t)) x :=
      ((hf1 _).hasDerivAt).comp_add_const x (c * t)
    have h2 : HasDerivAt (fun ξ => g (ξ - c * t)) (deriv g (x - c * t)) x :=
      ((hg1 _).hasDerivAt).comp_sub_const x (c * t)
    exact h1.add h2
  have hux_eq : ∀ t : ℝ, (deriv fun ξ => f (ξ + c * t) + g (ξ - c * t))
      = fun x => deriv f (x + c * t) + deriv g (x - c * t) :=
    fun t => funext fun x => (hux t x).deriv
  -- second x-derivative
  have huxx : ∀ t x : ℝ,
      HasDerivAt (fun ξ => deriv f (ξ + c * t) + deriv g (ξ - c * t))
        (deriv (deriv f) (x + c * t) + deriv (deriv g) (x - c * t)) x := by
    intro t x
    have h1 : HasDerivAt (fun ξ => deriv f (ξ + c * t)) (deriv (deriv f) (x + c * t)) x :=
      ((hfd1 _).hasDerivAt).comp_add_const x (c * t)
    have h2 : HasDerivAt (fun ξ => deriv g (ξ - c * t)) (deriv (deriv g) (x - c * t)) x :=
      ((hgd1 _).hasDerivAt).comp_sub_const x (c * t)
    exact h1.add h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- joint C² smoothness
    have haff₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ => p.1 + c * p.2) :=
      contDiff_fst.add (contDiff_const.mul contDiff_snd)
    have haff₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ => p.1 - c * p.2) :=
      contDiff_fst.sub (contDiff_const.mul contDiff_snd)
    exact (hf.comp haff₁).add (hg.comp haff₂)
  · -- the wave equation
    intro x t
    show deriv (deriv fun τ => f (x + c * τ) + g (x - c * τ)) t
      = c ^ 2 * deriv (deriv fun ξ => f (ξ + c * t) + g (ξ - c * t)) x
    have L : deriv (deriv fun τ => f (x + c * τ) + g (x - c * τ)) t
        = c ^ 2 * deriv (deriv f) (x + c * t) + c ^ 2 * deriv (deriv g) (x - c * t) := by
      rw [hut_eq x]
      exact (hutt x t).deriv
    have R : deriv (deriv fun ξ => f (ξ + c * t) + g (ξ - c * t)) x
        = deriv (deriv f) (x + c * t) + deriv (deriv g) (x - c * t) := by
      rw [hux_eq t]
      exact (huxx t x).deriv
    rw [L, R]
    ring
  · -- initial displacement
    intro x
    simp
  · -- initial velocity
    intro x
    show deriv (fun τ => f (x + c * τ) + g (x - c * τ)) 0 = c * deriv f x - c * deriv g x
    simpa using (hut x 0).deriv

/-- **Existence via D'Alembert's formula** (Exercise 3.1). For `c > 0`, `φ ∈ C²`, and
`ψ ∈ C¹`, the D'Alembert expression is a classical solution of the initial value
problem for the 1D wave equation on the whole line. -/
theorem isSolutionWaveIVP1D_dAlembert {c : ℝ} (hc : 0 < c) {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 1 ψ) :
    IsSolutionWaveIVP1D c φ ψ (dAlembert c φ ψ) := by
  have hc0 : c ≠ 0 := ne_of_gt hc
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
  -- the traveling-wave profiles
  set f : ℝ → ℝ := fun α => φ α / 2 + 1 / (2 * c) * Ψ α with hfdef
  set g : ℝ → ℝ := fun α => φ α / 2 - 1 / (2 * c) * Ψ α with hgdef
  have hf : ContDiff ℝ 2 f := (hφ.div_const 2).add (contDiff_const.mul hΨ2)
  have hg : ContDiff ℝ 2 g := (hφ.div_const 2).sub (contDiff_const.mul hΨ2)
  have hf' : ∀ α : ℝ, HasDerivAt f (deriv φ α / 2 + 1 / (2 * c) * ψ α) α := fun α =>
    (((hφ.differentiable (by norm_num)) α).hasDerivAt.div_const 2).add
      ((hΨderiv α).const_mul (1 / (2 * c)))
  have hg' : ∀ α : ℝ, HasDerivAt g (deriv φ α / 2 - 1 / (2 * c) * ψ α) α := fun α =>
    (((hφ.differentiable (by norm_num)) α).hasDerivAt.div_const 2).sub
      ((hΨderiv α).const_mul (1 / (2 * c)))
  have base := isSolutionWaveIVP1D_travelingWaves (c := c) hf hg
  -- identify the data of the traveling-wave superposition with `φ`, `ψ`
  have hφeq : (fun x => f x + g x) = φ := by
    funext x
    simp only [hfdef, hgdef]
    ring
  have hψeq : (fun x => c * deriv f x - c * deriv g x) = ψ := by
    funext x
    rw [(hf' x).deriv, (hg' x).deriv]
    field_simp
    ring
  -- identify the superposition with the D'Alembert expression
  have hueq : dAlembert c φ ψ = fun x t => f (x + c * t) + g (x - c * t) := by
    funext x t
    have hsplit : ∫ s in (x - c * t)..(x + c * t), ψ s = Ψ (x + c * t) - Ψ (x - c * t) := by
      rw [hΨdef]
      exact (intervalIntegral.integral_interval_sub_left
        (hψ.continuous.intervalIntegrable _ _) (hψ.continuous.intervalIntegrable _ _)).symm
    simp only [dAlembert, hfdef, hgdef, hsplit]
    ring
  rw [hueq, ← hφeq, ← hψeq]
  exact base

/-- **Uniqueness of the classical solution.** Two classical solutions of the initial
value problem for the 1D wave equation with the same data coincide. -/
theorem IsSolutionWaveIVP1D.unique {c : ℝ} (hc : 0 < c) {φ ψ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hu : IsSolutionWaveIVP1D c φ ψ u)
    (hv : IsSolutionWaveIVP1D c φ ψ v) : u = v := by
  funext x t
  rw [hu.eq_dAlembert hc x t, hv.eq_dAlembert hc x t]

/-!
### The half-plane d'Alembert representation

The whole-line theorem `IsSolutionWaveIVP1D.eq_dAlembert` assumes the solution is
`C²` on all of `ℝ²`. For the fixed-end problem on the half-line
(`PDE.Basics.Wave.WaveBVP1D`) the odd reflection of a solution is only controlled
on the closed upper half-plane `t ≥ 0`, so the representation theorem is needed in
that setting. The traveling-wave decomposition of `WaveGeneralSolution1D` is
global, so instead the proof integrates along characteristics: the Riemann
invariants `u_t + c u_x` and `u_t - c u_x` satisfy the transport equations
`(∂_t - c ∂_x)(u_t + c u_x) = u_tt - c² u_xx = 0` and
`(∂_t + c ∂_x)(u_t - c u_x) = 0`, hence are constant along the characteristics
`x + ct = const` and `x - ct = const` respectively; averaging the two constancy
relations determines `u_t`, and the fundamental theorem of calculus in time
recovers `u` and yields D'Alembert's expression.
-/

/-- The `t`-slice `τ ↦ u x τ` of a function differentiable within the closed
upper half-plane has, within `[0,∞)`, the derivative
`fderivWithin ℝ U (univ ×ˢ Ici 0) (x, t) (0, 1)`, where `U` is the uncurried
`u`. Within-set twin of `Wave.hasDerivAt_slice_snd`
(`PDE.Basics.Wave.WaveGeneralSolution1D`). -/
lemma hasDerivWithinAt_slice_snd {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hU : DifferentiableWithinAt ℝ (Function.uncurry u)
      (Set.univ ×ˢ Set.Ici 0) (x, t)) :
    HasDerivWithinAt (fun τ => u x τ)
      (fderivWithin ℝ (Function.uncurry u) (Set.univ ×ˢ Set.Ici 0) (x, t) (0, 1))
      (Set.Ici 0) t := by
  have hline₀ : HasDerivAt (fun τ : ℝ => ((x : ℝ), τ)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hline : HasDerivWithinAt (fun τ : ℝ => ((x : ℝ), τ)) (0, 1) (Set.Ici 0) t :=
    hline₀.hasDerivWithinAt
  have hmaps : Set.MapsTo (fun τ : ℝ => ((x : ℝ), τ)) (Set.Ici 0)
      (Set.univ ×ˢ Set.Ici 0) :=
    fun τ hτ => Set.mem_prod.mpr ⟨Set.mem_univ _, hτ⟩
  simpa [Function.comp_def] using
    hU.hasFDerivWithinAt.comp_hasDerivWithinAt t hline hmaps

/-- The `x`-slice `ξ ↦ u ξ t` of a function differentiable within the closed
upper half-plane has the genuine (two-sided) derivative
`fderivWithin ℝ U (univ ×ˢ Ici 0) (x, t) (1, 0)` — the `x`-direction is
tangent to the boundary. Within-set twin of `Wave.hasDerivAt_slice_fst`
(`PDE.Basics.Wave.WaveGeneralSolution1D`). -/
lemma hasDerivWithinAt_slice_fst {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hU : DifferentiableWithinAt ℝ (Function.uncurry u)
      (Set.univ ×ˢ Set.Ici 0) (x, t)) (ht : 0 ≤ t) :
    HasDerivAt (fun ξ => u ξ t)
      (fderivWithin ℝ (Function.uncurry u) (Set.univ ×ˢ Set.Ici 0) (x, t) (1, 0))
      x := by
  have hline : HasDerivAt (fun ξ : ℝ => (ξ, (t : ℝ))) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  have hmem : ∀ᶠ ξ in nhds x, (ξ, (t : ℝ)) ∈ Set.univ ×ˢ Set.Ici 0 :=
    Filter.Eventually.of_forall fun ξ => Set.mem_prod.mpr ⟨Set.mem_univ _, ht⟩
  simpa [Function.comp_def] using
    hU.hasFDerivWithinAt.comp_hasDerivAt x hline hmem

/-- The pure second time derivative `∂ₜ∂ₜ u` through the second Fréchet
derivative, at a point of joint `C²`-smoothness (local `ContDiffAt` version;
helper for the characteristic-constancy lemmas). -/
private lemma tderiv_tderiv_eq_fderiv2_at {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) :
    tderiv (tderiv u) x t
      = fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, t) (0, 1) (0, 1) := by
  have hev : ∀ᶠ p in nhds (x, t), DifferentiableAt ℝ (Function.uncurry u) p :=
    (hu.eventually (by simp)).mono fun p hp => hp.differentiableAt (by norm_num)
  have hslice : Filter.Tendsto (fun τ : ℝ => ((x : ℝ), τ)) (nhds t) (nhds (x, t)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have heq : (fun τ => tderiv u x τ)
      =ᶠ[nhds t] fun τ => fderiv ℝ (Function.uncurry u) (x, τ) (0, 1) :=
    (hslice.eventually hev).mono fun τ hτ => tderiv_eq_fderiv hτ
  have hDU : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) (x, t) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hline : HasDerivAt (fun τ : ℝ => ((x : ℝ), τ)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hDcomp : HasDerivAt (fun τ => fderiv ℝ (Function.uncurry u) (x, τ))
      (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, t) (0, 1)) t :=
    hDU.hasFDerivAt.comp_hasDerivAt t hline
  have hval : HasDerivAt (fun τ => fderiv ℝ (Function.uncurry u) (x, τ) (0, 1))
      (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, t) (0, 1) (0, 1)) t := by
    simpa using hDcomp.clm_apply (hasDerivAt_const t ((0 : ℝ), (1 : ℝ)))
  show deriv (fun τ => tderiv u x τ) t = _
  rw [heq.deriv_eq]
  exact hval.deriv

/-- The pure second space derivative `∂ₓ∂ₓ u` through the second Fréchet
derivative, at a point of joint `C²`-smoothness (local `ContDiffAt` version;
helper for the characteristic-constancy lemmas). -/
private lemma xderiv_xderiv_eq_fderiv2_at {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) :
    xderiv (xderiv u) x t
      = fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, t) (1, 0) (1, 0) := by
  have hev : ∀ᶠ p in nhds (x, t), DifferentiableAt ℝ (Function.uncurry u) p :=
    (hu.eventually (by simp)).mono fun p hp => hp.differentiableAt (by norm_num)
  have hslice : Filter.Tendsto (fun ξ : ℝ => ((ξ : ℝ), t)) (nhds x) (nhds (x, t)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have heq : (fun ξ => xderiv u ξ t)
      =ᶠ[nhds x] fun ξ => fderiv ℝ (Function.uncurry u) (ξ, t) (1, 0) :=
    (hslice.eventually hev).mono fun ξ hξ => xderiv_eq_fderiv hξ
  have hDU : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) (x, t) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hline : HasDerivAt (fun ξ : ℝ => ((ξ : ℝ), t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  have hDcomp : HasDerivAt (fun ξ => fderiv ℝ (Function.uncurry u) (ξ, t))
      (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, t) (1, 0)) x :=
    hDU.hasFDerivAt.comp_hasDerivAt x hline
  have hval : HasDerivAt (fun ξ => fderiv ℝ (Function.uncurry u) (ξ, t) (1, 0))
      (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, t) (1, 0) (1, 0)) x := by
    simpa using hDcomp.clm_apply (hasDerivAt_const x ((1 : ℝ), (0 : ℝ)))
  show deriv (fun ξ => xderiv u ξ t) x = _
  rw [heq.deriv_eq]
  exact hval.deriv

/-- `u` is a classical solution of the initial value problem for the 1D wave
equation on the **closed upper half-plane**: `u` is jointly `C²` on `ℝ × [0,∞)`,
satisfies `u_tt = c² u_xx` for `t > 0`, and takes the initial data `φ`, `ψ` at
`t = 0`. Partial derivatives are the one-variable slices `Wave.xderiv` /
`Wave.tderiv`. (Blueprint block `def:wave-halfplane-solution`.) -/
structure IsSolutionWaveIVPHalfPlane1D (c : ℝ) (φ ψ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) : Prop where
  /-- The solution is twice continuously differentiable jointly in `(x, t)` on the
  closed upper half-plane. -/
  contDiffOn : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ Set.Ici 0)
  /-- The wave equation `u_tt = c² u_xx` holds on the open upper half-plane. -/
  waveEq : ∀ x t : ℝ, 0 < t →
    tderiv (tderiv u) x t = c ^ 2 * xderiv (xderiv u) x t
  /-- Initial displacement: `u(x, 0) = φ(x)`. -/
  initPos : ∀ x : ℝ, u x 0 = φ x
  /-- One-sided initial velocity: the time slice `τ ↦ u x τ` has derivative
  `ψ x` at `t = 0` from within `[0,∞)`. (Plain `deriv` at the boundary of the
  closed half-plane would be the two-sided junk value; `HasDerivWithinAt`
  pins the genuine one-sided velocity.) -/
  initVel : ∀ x : ℝ, HasDerivWithinAt (fun τ => u x τ) (ψ x) (Set.Ici 0) 0

/- Proof summary: within-fderiv Riemann invariant `V = u_t + c·u_x` (built from
`fderivWithin` on `S = univ ×ˢ Ici 0`), sliced along the minus characteristic
`s ↦ (x + ct − cs, s)`. The interior derivative vanishes by Schwarz
(`isSymmSndFDerivAt`) plus `waveEq`; endpoint constancy is the one-sided FTC;
the readoffs at `s = 0` use `hasDerivWithinAt_slice_snd`/`_fst` and uniqueness
of within-derivatives. Mirrors the closed `eq_integral_tderiv` below. -/
/-- (`lem:wave-halfplane-char-plus`): **constancy of the Riemann
invariant `u_t + c u_x` along the minus characteristics.** The invariant
`v = u_t + c u_x` satisfies the transport equation `v_t - c v_x = 0` (this is the
wave equation plus equality of mixed second partials), so it is constant along
each line `x + ct = const` in the closed upper half-plane; evaluating at `t = 0`
via the initial data gives the stated right-hand side. -/
theorem IsSolutionWaveIVPHalfPlane1D.charPlus_eq {c : ℝ} {φ ψ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsSolutionWaveIVPHalfPlane1D c φ ψ u)
    {x t : ℝ} (ht : 0 < t) :
    tderiv u x t + c * xderiv u x t
      = ψ (x + c * t) + c * deriv φ (x + c * t) := by
  set S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ici 0 with hSdef
  have hUD : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  set V : ℝ → ℝ → ℝ := fun y s =>
      fderivWithin ℝ (Function.uncurry u) S (y, s) (0, 1)
        + c * fderivWithin ℝ (Function.uncurry u) S (y, s) (1, 0) with hVdef
  set F : ℝ → ℝ := fun s => V (x + c * t - c * s) s with hFdef
  have hfd : ContinuousOn (fderivWithin ℝ (Function.uncurry u) S) S :=
    hu.contDiffOn.continuousOn_fderivWithin hUD (by norm_num)
  have hline : ContinuousOn (fun s : ℝ => (x + c * t - c * s, s)) (Set.Icc 0 t) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk
      continuous_id).continuousOn
  have hmaps : Set.MapsTo (fun s : ℝ => (x + c * t - c * s, s)) (Set.Icc 0 t) S :=
    fun s hs => Set.mem_prod.mpr ⟨Set.mem_univ _, hs.1⟩
  have hFcont : ContinuousOn F (Set.Icc 0 t) := by
    have hc1 := (hfd.comp hline hmaps).clm_apply
      (continuousOn_const (c := ((0:ℝ), (1:ℝ))))
    have hc2 := (hfd.comp hline hmaps).clm_apply
      (continuousOn_const (c := ((1:ℝ), (0:ℝ))))
    have h := hc1.add ((continuousOn_const (c := c)).mul hc2)
    simp only [Function.comp_def] at h
    exact h.congr fun s _ => rfl
  -- Interior derivative: F' s = 0 on Ioo 0 t (transport equation + Schwarz)
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      HasDerivWithinAt F 0 (Set.Ioi s) s := by
    intro s hs
    have hnh : S ∈ nhds ((x + c * t - c * s : ℝ), s) :=
      prod_mem_nhds Filter.univ_mem (Ici_mem_nhds hs.1)
    have hu2 : ContDiffAt ℝ 2 (Function.uncurry u) (x + c * t - c * s, s) :=
      hu.contDiffOn.contDiffAt hnh
    have hDU : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u))
        (x + c * t - c * s, s) :=
      (hu2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    set A := fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x + c * t - c * s, s)
      with hAdef
    -- the characteristic line and its derivative
    have hline : HasDerivAt (fun s' : ℝ => ((x + c * t - c * s' : ℝ), s'))
        (-c, 1) s := by
      have h1 : HasDerivAt (fun s' : ℝ => x + c * t - c * s') (-c) s := by
        simpa using ((hasDerivAt_id s).const_mul c).const_sub (x + c * t)
      exact h1.prodMk (hasDerivAt_id s)
    have hDcomp : HasDerivAt
        (fun s' : ℝ => fderiv ℝ (Function.uncurry u) (x + c * t - c * s', s'))
        (A (-c, 1)) s := by
      have h : HasDerivAt
          (fderiv ℝ (Function.uncurry u) ∘ fun s' : ℝ => (x + c * t - c * s', s'))
          (A (-c, 1)) s :=
        hDU.hasFDerivAt.comp_hasDerivAt_of_eq s hline (by norm_num)
      simpa [Function.comp_def] using h
    have hW1 : HasDerivAt
        (fun s' => fderiv ℝ (Function.uncurry u) (x + c * t - c * s', s') (0, 1))
        (A (-c, 1) (0, 1)) s := by
      simpa using hDcomp.clm_apply (hasDerivAt_const s ((0 : ℝ), (1 : ℝ)))
    have hW2 : HasDerivAt
        (fun s' => fderiv ℝ (Function.uncurry u) (x + c * t - c * s', s') (1, 0))
        (A (-c, 1) (1, 0)) s := by
      simpa using hDcomp.clm_apply (hasDerivAt_const s ((1 : ℝ), (0 : ℝ)))
    have hFw : HasDerivAt
        (fun s' => fderiv ℝ (Function.uncurry u) (x + c * t - c * s', s') (0, 1)
          + c * fderiv ℝ (Function.uncurry u) (x + c * t - c * s', s') (1, 0))
        (A (-c, 1) (0, 1) + c * (A (-c, 1) (1, 0))) s :=
      hW1.add (hW2.const_mul c)
    -- the derivative value vanishes: Schwarz cancels the mixed terms, the
    -- wave equation cancels the pure terms
    have hA : A (-c, 1) = (-c) • A (1, 0) + A (0, 1) := by
      have hv : ((-c, 1) : ℝ × ℝ)
          = (-c) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by simp
      rw [hv, map_add, map_smul]
    have hsymm : A (0, 1) (1, 0) = A (1, 0) (0, 1) :=
      (hu2.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
    have hT : A (0, 1) (0, 1) = c ^ 2 * A (1, 0) (1, 0) := by
      rw [← tderiv_tderiv_eq_fderiv2_at hu2, ← xderiv_xderiv_eq_fderiv2_at hu2]
      exact hu.waveEq _ _ hs.1
    have hzero : A (-c, 1) (0, 1) + c * (A (-c, 1) (1, 0)) = 0 := by
      rw [hA]
      simp only [FunLike.coe_add, Pi.add_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [hsymm, hT]
      ring
    -- transport the derivative to F through the eventual equality
    have hFeq : F =ᶠ[nhds s]
        (fun s' => fderiv ℝ (Function.uncurry u) (x + c * t - c * s', s') (0, 1)
          + c * fderiv ℝ (Function.uncurry u) (x + c * t - c * s', s') (1, 0)) := by
      filter_upwards [eventually_gt_nhds hs.1] with s' hs'
      have hnh' : S ∈ nhds ((x + c * t - c * s' : ℝ), s') :=
        prod_mem_nhds Filter.univ_mem (Ici_mem_nhds hs')
      simp only [hFdef, hVdef]
      rw [fderivWithin_of_mem_nhds hnh']
    have hF : HasDerivAt F 0 s := by
      rw [← hzero]
      exact hFeq.hasDerivAt_iff.mpr hFw
    exact hF.hasDerivWithinAt
  -- Endpoint constancy F t = F 0 via the one-sided FTC with integrand 0
  have hFtF0 : F t = F 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.le
      hFcont hderiv (intervalIntegrable_const (c := (0 : ℝ)))
    have h0 : (0 : ℝ) = F t - F 0 := by simpa using hftc
    linarith
  -- Readoff at s = t: the point (x, t) is interior
  have hFt : F t = tderiv u x t + c * xderiv u x t := by
    have hxt : x + c * t - c * t = x := by ring
    have hnh : S ∈ nhds ((x : ℝ), t) :=
      prod_mem_nhds Filter.univ_mem (Ici_mem_nhds ht)
    have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ => u p.1 p.2) (x, t) :=
      (hu.contDiffOn.contDiffAt hnh).differentiableAt (by norm_num)
    simp only [hFdef, hVdef, hxt]
    rw [fderivWithin_of_mem_nhds hnh, tderiv_eq_fderiv hdiff,
      xderiv_eq_fderiv hdiff]
    rfl
  -- Readoff at s = 0: initial data (one-sided in time, tangent in space)
  have hF0 : F 0 = ψ (x + c * t) + c * deriv φ (x + c * t) := by
    have hx0 : x + c * t - c * 0 = x + c * t := by ring
    have hmem : ((x + c * t : ℝ), (0 : ℝ)) ∈ S :=
      Set.mem_prod.mpr ⟨Set.mem_univ _, Set.mem_Ici.mpr le_rfl⟩
    have hUdiff : DifferentiableWithinAt ℝ (Function.uncurry u) S (x + c * t, 0) :=
      (hu.contDiffOn.differentiableOn (by norm_num)) _ hmem
    have hui : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 :=
      (uniqueDiffOn_Ici 0) 0 (Set.mem_Ici.mpr le_rfl)
    -- time slot: uniqueness of within-derivatives against the initial velocity
    have h1 := hasDerivWithinAt_slice_snd hUdiff
    have h2 := hu.initVel (x + c * t)
    have htime : fderivWithin ℝ (Function.uncurry u) S (x + c * t, 0) (0, 1)
        = ψ (x + c * t) :=
      (h1.derivWithin hui).symm.trans (h2.derivWithin hui)
    -- space slot: differentiate the x-slice equality u(·,0) = φ
    have h3 := hasDerivWithinAt_slice_fst hUdiff (le_refl 0)
    have hφeq : (fun ξ => u ξ 0) = φ := funext fun ξ => hu.initPos ξ
    rw [hφeq] at h3
    have hspace : fderivWithin ℝ (Function.uncurry u) S (x + c * t, 0) (1, 0)
        = deriv φ (x + c * t) :=
      h3.deriv.symm
    simp only [hFdef, hVdef, hx0, htime, hspace]
  rw [← hFt, hFtF0, hF0]

/- Sign-flip twin of `charPlus_eq`: invariant `u_t − c·u_x`, sliced along
`s ↦ (x − ct + cs, s)`, same skeleton. -/
/-- (`lem:wave-halfplane-char-minus`): **constancy of the Riemann
invariant `u_t - c u_x` along the plus characteristics.** The invariant
`w = u_t - c u_x` satisfies the transport equation `w_t + c w_x = 0`, so it is
constant along each line `x - ct = const` in the closed upper half-plane;
evaluating at `t = 0` via the initial data gives the stated right-hand side. -/
theorem IsSolutionWaveIVPHalfPlane1D.charMinus_eq {c : ℝ} {φ ψ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsSolutionWaveIVPHalfPlane1D c φ ψ u)
    {x t : ℝ} (ht : 0 < t) :
    tderiv u x t - c * xderiv u x t
      = ψ (x - c * t) - c * deriv φ (x - c * t) := by
  set S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ici 0 with hSdef
  have hUD : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  set V : ℝ → ℝ → ℝ := fun y s =>
      fderivWithin ℝ (Function.uncurry u) S (y, s) (0, 1)
        - c * fderivWithin ℝ (Function.uncurry u) S (y, s) (1, 0) with hVdef
  set F : ℝ → ℝ := fun s => V (x - c * t + c * s) s with hFdef
  have hfd : ContinuousOn (fderivWithin ℝ (Function.uncurry u) S) S :=
    hu.contDiffOn.continuousOn_fderivWithin hUD (by norm_num)
  have hline : ContinuousOn (fun s : ℝ => (x - c * t + c * s, s)) (Set.Icc 0 t) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
      continuous_id).continuousOn
  have hmaps : Set.MapsTo (fun s : ℝ => (x - c * t + c * s, s)) (Set.Icc 0 t) S :=
    fun s hs => Set.mem_prod.mpr ⟨Set.mem_univ _, hs.1⟩
  have hFcont : ContinuousOn F (Set.Icc 0 t) := by
    have hc1 := (hfd.comp hline hmaps).clm_apply
      (continuousOn_const (c := ((0:ℝ), (1:ℝ))))
    have hc2 := (hfd.comp hline hmaps).clm_apply
      (continuousOn_const (c := ((1:ℝ), (0:ℝ))))
    have h := hc1.sub ((continuousOn_const (c := c)).mul hc2)
    simp only [Function.comp_def] at h
    exact h.congr fun s _ => rfl
  -- Interior derivative: F' s = 0 on Ioo 0 t (transport equation + Schwarz)
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      HasDerivWithinAt F 0 (Set.Ioi s) s := by
    intro s hs
    have hnh : S ∈ nhds ((x - c * t + c * s : ℝ), s) :=
      prod_mem_nhds Filter.univ_mem (Ici_mem_nhds hs.1)
    have hu2 : ContDiffAt ℝ 2 (Function.uncurry u) (x - c * t + c * s, s) :=
      hu.contDiffOn.contDiffAt hnh
    have hDU : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u))
        (x - c * t + c * s, s) :=
      (hu2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    set A := fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x - c * t + c * s, s)
      with hAdef
    -- the characteristic line and its derivative
    have hline : HasDerivAt (fun s' : ℝ => ((x - c * t + c * s' : ℝ), s'))
        (c, 1) s := by
      have h1 : HasDerivAt (fun s' : ℝ => x - c * t + c * s') c s := by
        simpa using ((hasDerivAt_id s).const_mul c).const_add (x - c * t)
      exact h1.prodMk (hasDerivAt_id s)
    have hDcomp : HasDerivAt
        (fun s' : ℝ => fderiv ℝ (Function.uncurry u) (x - c * t + c * s', s'))
        (A (c, 1)) s := by
      have h : HasDerivAt
          (fderiv ℝ (Function.uncurry u) ∘ fun s' : ℝ => (x - c * t + c * s', s'))
          (A (c, 1)) s :=
        hDU.hasFDerivAt.comp_hasDerivAt_of_eq s hline (by norm_num)
      simpa [Function.comp_def] using h
    have hW1 : HasDerivAt
        (fun s' => fderiv ℝ (Function.uncurry u) (x - c * t + c * s', s') (0, 1))
        (A (c, 1) (0, 1)) s := by
      simpa using hDcomp.clm_apply (hasDerivAt_const s ((0 : ℝ), (1 : ℝ)))
    have hW2 : HasDerivAt
        (fun s' => fderiv ℝ (Function.uncurry u) (x - c * t + c * s', s') (1, 0))
        (A (c, 1) (1, 0)) s := by
      simpa using hDcomp.clm_apply (hasDerivAt_const s ((1 : ℝ), (0 : ℝ)))
    have hFw : HasDerivAt
        (fun s' => fderiv ℝ (Function.uncurry u) (x - c * t + c * s', s') (0, 1)
          - c * fderiv ℝ (Function.uncurry u) (x - c * t + c * s', s') (1, 0))
        (A (c, 1) (0, 1) - c * (A (c, 1) (1, 0))) s :=
      hW1.sub (hW2.const_mul c)
    -- the derivative value vanishes: Schwarz cancels the mixed terms, the
    -- wave equation cancels the pure terms
    have hA : A (c, 1) = c • A (1, 0) + A (0, 1) := by
      have hv : ((c, 1) : ℝ × ℝ)
          = c • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by simp
      rw [hv, map_add, map_smul]
    have hsymm : A (0, 1) (1, 0) = A (1, 0) (0, 1) :=
      (hu2.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
    have hT : A (0, 1) (0, 1) = c ^ 2 * A (1, 0) (1, 0) := by
      rw [← tderiv_tderiv_eq_fderiv2_at hu2, ← xderiv_xderiv_eq_fderiv2_at hu2]
      exact hu.waveEq _ _ hs.1
    have hzero : A (c, 1) (0, 1) - c * (A (c, 1) (1, 0)) = 0 := by
      rw [hA]
      simp only [FunLike.coe_add, Pi.add_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [hsymm, hT]
      ring
    -- transport the derivative to F through the eventual equality
    have hFeq : F =ᶠ[nhds s]
        (fun s' => fderiv ℝ (Function.uncurry u) (x - c * t + c * s', s') (0, 1)
          - c * fderiv ℝ (Function.uncurry u) (x - c * t + c * s', s') (1, 0)) := by
      filter_upwards [eventually_gt_nhds hs.1] with s' hs'
      have hnh' : S ∈ nhds ((x - c * t + c * s' : ℝ), s') :=
        prod_mem_nhds Filter.univ_mem (Ici_mem_nhds hs')
      simp only [hFdef, hVdef]
      rw [fderivWithin_of_mem_nhds hnh']
    have hF : HasDerivAt F 0 s := by
      rw [← hzero]
      exact hFeq.hasDerivAt_iff.mpr hFw
    exact hF.hasDerivWithinAt
  -- Endpoint constancy F t = F 0 via the one-sided FTC with integrand 0
  have hFtF0 : F t = F 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.le
      hFcont hderiv (intervalIntegrable_const (c := (0 : ℝ)))
    have h0 : (0 : ℝ) = F t - F 0 := by simpa using hftc
    linarith
  -- Readoff at s = t: the point (x, t) is interior
  have hFt : F t = tderiv u x t - c * xderiv u x t := by
    have hxt : x - c * t + c * t = x := by ring
    have hnh : S ∈ nhds ((x : ℝ), t) :=
      prod_mem_nhds Filter.univ_mem (Ici_mem_nhds ht)
    have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ => u p.1 p.2) (x, t) :=
      (hu.contDiffOn.contDiffAt hnh).differentiableAt (by norm_num)
    simp only [hFdef, hVdef, hxt]
    rw [fderivWithin_of_mem_nhds hnh, tderiv_eq_fderiv hdiff,
      xderiv_eq_fderiv hdiff]
    rfl
  -- Readoff at s = 0: initial data (one-sided in time, tangent in space)
  have hF0 : F 0 = ψ (x - c * t) - c * deriv φ (x - c * t) := by
    have hx0 : x - c * t + c * 0 = x - c * t := by ring
    have hmem : ((x - c * t : ℝ), (0 : ℝ)) ∈ S :=
      Set.mem_prod.mpr ⟨Set.mem_univ _, Set.mem_Ici.mpr le_rfl⟩
    have hUdiff : DifferentiableWithinAt ℝ (Function.uncurry u) S (x - c * t, 0) :=
      (hu.contDiffOn.differentiableOn (by norm_num)) _ hmem
    have hui : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 :=
      (uniqueDiffOn_Ici 0) 0 (Set.mem_Ici.mpr le_rfl)
    -- time slot: uniqueness of within-derivatives against the initial velocity
    have h1 := hasDerivWithinAt_slice_snd hUdiff
    have h2 := hu.initVel (x - c * t)
    have htime : fderivWithin ℝ (Function.uncurry u) S (x - c * t, 0) (0, 1)
        = ψ (x - c * t) :=
      (h1.derivWithin hui).symm.trans (h2.derivWithin hui)
    -- space slot: differentiate the x-slice equality u(·,0) = φ
    have h3 := hasDerivWithinAt_slice_fst hUdiff (le_refl 0)
    have hφeq : (fun ξ => u ξ 0) = φ := funext fun ξ => hu.initPos ξ
    rw [hφeq] at h3
    have hspace : fderivWithin ℝ (Function.uncurry u) S (x - c * t, 0) (1, 0)
        = deriv φ (x - c * t) :=
      h3.deriv.symm
    simp only [hFdef, hVdef, hx0, htime, hspace]
  rw [← hFt, hFtF0, hF0]

/- Planner strategy: pure algebra, no analysis. Add the two characteristic
relations `hu.charPlus_eq ht` and `hu.charMinus_eq ht`: the `c * xderiv u x t`
terms cancel, leaving `2 * tderiv u x t = ψ(x+ct) + ψ(x-ct)
+ c*(deriv φ (x+ct) - deriv φ (x-ct))`; divide by 2. `linarith
[hu.charPlus_eq ht, hu.charMinus_eq ht]` (with the goal pre-normalized by
`ring_nf` if needed) or a `have h := ...; linarith` pair should close it. -/
/-- (`lem:wave-halfplane-ut`): **the time derivative of a half-plane
solution.** Averaging the two characteristic constancy relations
(`charPlus_eq` and `charMinus_eq`) eliminates `u_x` and expresses `u_t` through
the initial data alone. -/
theorem IsSolutionWaveIVPHalfPlane1D.tderiv_eq {c : ℝ} {φ ψ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsSolutionWaveIVPHalfPlane1D c φ ψ u)
    {x t : ℝ} (ht : 0 < t) :
    tderiv u x t
      = (ψ (x + c * t) + ψ (x - c * t)) / 2
        + (c / 2) * (deriv φ (x + c * t) - deriv φ (x - c * t)) := by
  linarith [hu.charPlus_eq (x := x) ht, hu.charMinus_eq (x := x) ht]

/-- (`lem:wave-halfplane-ftc`): **fundamental theorem of calculus in
time for a half-plane solution.** The time slice `τ ↦ u x τ` is `C²` on `[0, t]`
with derivative `tderiv u x ·`, so integrating from `0` recovers `u` from the
initial displacement and the time derivative. -/
theorem IsSolutionWaveIVPHalfPlane1D.eq_integral_tderiv {c : ℝ} {φ ψ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsSolutionWaveIVPHalfPlane1D c φ ψ u)
    {x t : ℝ} (ht : 0 ≤ t) :
    u x t = φ x + ∫ s in (0:ℝ)..t, tderiv u x s := by
  set S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ici 0 with hSdef
  set g : ℝ → ℝ := fun s => fderivWithin ℝ (Function.uncurry u) S (x, s) (0, 1)
    with hgdef
  have hUD : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  -- (1) the time slice τ ↦ u x τ is C² on [0,∞), hence continuous on [0,t]
  have hslice : ContDiffOn ℝ 2 (fun τ => u x τ) (Set.Ici 0) := by
    have hcomp := hu.contDiffOn.comp
      ((contDiff_const.prodMk contDiff_id).contDiffOn :
        ContDiffOn ℝ 2 (fun τ : ℝ => ((x : ℝ), τ)) (Set.Ici 0))
      (fun τ (hτ : τ ∈ Set.Ici 0) => Set.mem_prod.mpr ⟨Set.mem_univ x, hτ⟩)
    simpa [Function.comp_def, Function.uncurry] using hcomp
  have hcont : ContinuousOn (fun τ => u x τ) (Set.Icc 0 t) :=
    hslice.continuousOn.mono Set.Icc_subset_Ici_self
  -- (2) g is continuous on [0,t] (the within-derivative reaches the boundary)
  have hgcont : ContinuousOn g (Set.Icc 0 t) := by
    have hfd : ContinuousOn (fderivWithin ℝ (Function.uncurry u) S) S :=
      hu.contDiffOn.continuousOn_fderivWithin hUD (by norm_num)
    have hline : ContinuousOn (fun τ : ℝ => ((x : ℝ), τ)) (Set.Icc 0 t) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hmaps : Set.MapsTo (fun τ : ℝ => ((x : ℝ), τ)) (Set.Icc 0 t) S :=
      fun τ hτ => Set.mem_prod.mpr ⟨Set.mem_univ x, hτ.1⟩
    simpa [Function.comp_def] using
      ((hfd.comp hline hmaps).clm_apply continuousOn_const)
  -- (3) for s > 0 the within-derivative is the genuine time derivative
  have hgt : ∀ s : ℝ, 0 < s → g s = tderiv u x s := by
    intro s hs
    have hnh : S ∈ nhds ((x : ℝ), s) :=
      prod_mem_nhds Filter.univ_mem (Ici_mem_nhds hs)
    have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ => u p.1 p.2) (x, s) :=
      (hu.contDiffOn.contDiffAt hnh).differentiableAt (by norm_num)
    show fderivWithin ℝ (Function.uncurry u) S (x, s) (0, 1) = tderiv u x s
    rw [fderivWithin_of_mem_nhds hnh, tderiv_eq_fderiv hdiff]
    rfl
  -- (4) right-derivative of the slice at interior times, value g s
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      HasDerivWithinAt (fun τ => u x τ) (g s) (Set.Ioi s) s := by
    intro s hs
    have hnh : S ∈ nhds ((x : ℝ), s) :=
      prod_mem_nhds Filter.univ_mem (Ici_mem_nhds hs.1)
    have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ => u p.1 p.2) (x, s) :=
      (hu.contDiffOn.contDiffAt hnh).differentiableAt (by norm_num)
    rw [hgt s hs.1, tderiv_eq_fderiv hdiff]
    exact (hasDerivAt_slice_snd hdiff).hasDerivWithinAt
  -- (5) integrability of g on [0,t]
  have hgint : IntervalIntegrable g MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le ht]
  -- (6) one-sided FTC (handles t = 0 uniformly: Ioo 0 0 = ∅)
  have hftc : (∫ s in (0 : ℝ)..t, g s) = u x t - u x 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont hderiv hgint
  -- (7) swap integrands: tderiv u x · = g on Ι 0 t = Ioc 0 t (all s > 0 there)
  have hcongr : (∫ s in (0 : ℝ)..t, tderiv u x s) = ∫ s in (0 : ℝ)..t, g s := by
    refine intervalIntegral.integral_congr_ae
      (Filter.Eventually.of_forall fun s hs => ?_)
    rw [Set.uIoc_of_le ht] at hs
    exact (hgt s hs.1).symm
  rw [hcongr, hftc, hu.initPos x]
  ring

/-- (`thm:wave-halfplane-dalembert`): **the half-plane d'Alembert
representation.** A classical solution of the wave IVP on the closed upper
half-plane is given by the D'Alembert expression for all `t ≥ 0`. Substituting
the time-derivative formula (`tderiv_eq`) into the time integral
(`eq_integral_tderiv`) and evaluating the resulting integrals — the `ψ` terms by
the substitutions `s ↦ x ± cs`, the `deriv φ` terms by the fundamental theorem of
calculus — produces the D'Alembert expression. -/
theorem IsSolutionWaveIVPHalfPlane1D.eq_dAlembert {c : ℝ} (hc : 0 < c)
    {φ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSolutionWaveIVPHalfPlane1D c φ ψ u)
    {x t : ℝ} (ht : 0 ≤ t) :
    u x t = dAlembert c φ ψ x t := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  rcases eq_or_lt_of_le ht with h0 | htpos
  · -- t = 0: both sides are φ x (degenerate integral)
    rw [← h0, hu.initPos x]
    simp only [dAlembert, mul_zero, add_zero, sub_zero,
      intervalIntegral.integral_same, mul_zero, add_zero]
    ring
  · -- 0 < t: substitute tderiv_eq into eq_integral_tderiv and evaluate
    set S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ici 0 with hSdef
    have hUD : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
    have hui : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 :=
      (uniqueDiffOn_Ici 0) 0 (Set.mem_Ici.mpr le_rfl)
    -- φ is C² (slice of the joint regularity along t = 0)
    have hφeq : (Function.uncurry u ∘ fun ξ : ℝ => ((ξ : ℝ), (0 : ℝ))) = φ :=
      funext fun ξ => hu.initPos ξ
    have hφ2 : ContDiff ℝ 2 φ := by
      have hlineCD : ContDiffOn ℝ 2 (fun ξ : ℝ => ((ξ : ℝ), (0 : ℝ))) Set.univ :=
        (contDiff_id.prodMk contDiff_const).contDiffOn
      have hcomp := hu.contDiffOn.comp hlineCD
        (fun ξ _ => Set.mem_prod.mpr ⟨Set.mem_univ _, Set.mem_Ici.mpr le_rfl⟩)
      rw [← contDiffOn_univ, ← hφeq]
      exact hcomp
    have hφderiv1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ2).2.2
    have hφd1 : Continuous (deriv φ) := hφderiv1.continuous
    -- ψ is continuous (boundary readoff of the continuous within-derivative)
    have hfd : ContinuousOn (fderivWithin ℝ (Function.uncurry u) S) S :=
      hu.contDiffOn.continuousOn_fderivWithin hUD (by norm_num)
    have hψeq : ∀ y : ℝ,
        fderivWithin ℝ (Function.uncurry u) S (y, 0) (0, 1) = ψ y := by
      intro y
      have hmem : ((y : ℝ), (0 : ℝ)) ∈ S :=
        Set.mem_prod.mpr ⟨Set.mem_univ _, Set.mem_Ici.mpr le_rfl⟩
      have hUdiff : DifferentiableWithinAt ℝ (Function.uncurry u) S (y, 0) :=
        (hu.contDiffOn.differentiableOn (by norm_num)) _ hmem
      exact ((hasDerivWithinAt_slice_snd hUdiff).derivWithin hui).symm.trans
        ((hu.initVel y).derivWithin hui)
    have hψcont : Continuous ψ := by
      rw [← continuousOn_univ]
      have hline0 : ContinuousOn (fun y : ℝ => ((y : ℝ), (0 : ℝ))) Set.univ :=
        (continuous_id.prodMk continuous_const).continuousOn
      have hmaps0 : Set.MapsTo (fun y : ℝ => ((y : ℝ), (0 : ℝ))) Set.univ S :=
        fun y _ => Set.mem_prod.mpr ⟨Set.mem_univ _, Set.mem_Ici.mpr le_rfl⟩
      have h := (hfd.comp hline0 hmaps0).clm_apply
        (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
      exact h.congr fun y _ => (hψeq y).symm
    -- FTC in time + integrand replacement (a.e. on (0, t])
    have h1 : u x t = φ x + ∫ s in (0:ℝ)..t, tderiv u x s :=
      hu.eq_integral_tderiv ht
    have h2 : (∫ s in (0:ℝ)..t, tderiv u x s)
        = ∫ s in (0:ℝ)..t, ((ψ (x + c * s) + ψ (x - c * s)) / 2
            + c / 2 * (deriv φ (x + c * s) - deriv φ (x - c * s))) := by
      refine intervalIntegral.integral_congr_ae
        (Filter.Eventually.of_forall fun s hs => ?_)
      rw [Set.uIoc_of_le ht] at hs
      exact hu.tderiv_eq (x := x) hs.1
    -- integrability of the four elementary pieces
    have hint1 : IntervalIntegrable (fun s => ψ (x + c * s))
        MeasureTheory.volume 0 t :=
      (hψcont.comp (continuous_const.add
        (continuous_const.mul continuous_id))).intervalIntegrable 0 t
    have hint2 : IntervalIntegrable (fun s => ψ (x - c * s))
        MeasureTheory.volume 0 t :=
      (hψcont.comp (continuous_const.sub
        (continuous_const.mul continuous_id))).intervalIntegrable 0 t
    have hint3 : IntervalIntegrable (fun s => deriv φ (x + c * s))
        MeasureTheory.volume 0 t :=
      (hφd1.comp (continuous_const.add
        (continuous_const.mul continuous_id))).intervalIntegrable 0 t
    have hint4 : IntervalIntegrable (fun s => deriv φ (x - c * s))
        MeasureTheory.volume 0 t :=
      (hφd1.comp (continuous_const.sub
        (continuous_const.mul continuous_id))).intervalIntegrable 0 t
    -- the four elementary integrals, by the substitutions σ = x ± cs and FTC
    have e1 : (∫ s in (0:ℝ)..t, ψ (x + c * s))
        = c⁻¹ * ∫ σ in x..(x + c * t), ψ σ := by
      have h := intervalIntegral.integral_comp_add_mul ψ hc0 x (a := 0) (b := t)
      simpa using h
    have e2 : (∫ s in (0:ℝ)..t, ψ (x - c * s))
        = c⁻¹ * ∫ σ in (x - c * t)..x, ψ σ := by
      have h := intervalIntegral.integral_comp_sub_mul ψ hc0 x (a := 0) (b := t)
      simpa using h
    have e3 : (∫ s in (0:ℝ)..t, deriv φ (x + c * s))
        = c⁻¹ * (φ (x + c * t) - φ x) := by
      have h := intervalIntegral.integral_comp_add_mul (deriv φ) hc0 x
        (a := 0) (b := t)
      rw [integral_deriv_eq_sub_of_contDiff hφ2] at h
      simpa using h
    have e4 : (∫ s in (0:ℝ)..t, deriv φ (x - c * s))
        = c⁻¹ * (φ x - φ (x - c * t)) := by
      have h := intervalIntegral.integral_comp_sub_mul (deriv φ) hc0 x
        (a := 0) (b := t)
      rw [integral_deriv_eq_sub_of_contDiff hφ2] at h
      simpa using h
    -- glue the two ψ-integrals into one over [x - ct, x + ct]
    have hadj : (∫ σ in (x - c * t)..x, ψ σ) + (∫ σ in x..(x + c * t), ψ σ)
        = ∫ σ in (x - c * t)..(x + c * t), ψ σ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hψcont.intervalIntegrable _ _) (hψcont.intervalIntegrable _ _)
    -- split the integral of the sum into the four pieces
    have hsplit : (∫ s in (0:ℝ)..t, ((ψ (x + c * s) + ψ (x - c * s)) / 2
            + c / 2 * (deriv φ (x + c * s) - deriv φ (x - c * s))))
        = ((∫ s in (0:ℝ)..t, ψ (x + c * s))
            + ∫ s in (0:ℝ)..t, ψ (x - c * s)) / 2
          + c / 2 * ((∫ s in (0:ℝ)..t, deriv φ (x + c * s))
            - ∫ s in (0:ℝ)..t, deriv φ (x - c * s)) := by
      rw [intervalIntegral.integral_add ((hint1.add hint2).div_const 2)
          ((hint3.sub hint4).const_mul (c / 2)),
        intervalIntegral.integral_div,
        intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hint3 hint4]
    -- assemble
    rw [h1, h2, hsplit, e1, e2, e3, e4]
    simp only [dAlembert]
    rw [← hadj]
    field_simp
    ring

/-- A whole-plane classical solution is in particular a half-plane classical
solution (glue; lets the whole-line results flow into the half-plane API). -/
theorem IsSolutionWaveIVP1D.isSolutionWaveIVPHalfPlane1D {c : ℝ} {φ ψ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsSolutionWaveIVP1D c φ ψ u) :
    IsSolutionWaveIVPHalfPlane1D c φ ψ u where
  contDiffOn := hu.contDiff.contDiffOn
  waveEq := fun x t _ => hu.waveEq x t
  initPos := hu.initPos
  initVel := by
    -- Route: whole-line C² makes the slice differentiable; get `HasDerivAt`
    -- from `hasDerivAt_slice_snd` + `tderiv_eq_fderiv`, rewrite by
    -- `hu.initVel`, then `.hasDerivWithinAt`.
    intro x
    have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ => u p.1 p.2) (x, 0) :=
      (hu.contDiff.differentiable (by norm_num)) _
    have hslice := hasDerivAt_slice_snd hdiff
    rw [← tderiv_eq_fderiv hdiff] at hslice
    have hval : tderiv u x 0 = ψ x := hu.initVel x
    rw [hval] at hslice
    exact hslice.hasDerivWithinAt

end Wave
