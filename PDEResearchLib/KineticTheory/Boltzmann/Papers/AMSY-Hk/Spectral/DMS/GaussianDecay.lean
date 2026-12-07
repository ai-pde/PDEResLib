import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.HypocoercivityModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.PhaseMacroProjection
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Decay of `e^{t (L(µ) - v · ∇ₓ)}` in the Gaussian phase space

The semigroup of `L(µ) - v · ∇ₓ` on `GaussianPhaseSpace 3 = L²(𝕋³; L²(ℝ³))` is assembled from the
mode semigroups `e^{t Lₙ}` (`ModeGeneration`) through Parseval's identity: in the Fourier
coefficients `f̂(n)` of `f`, `(e^{t 𝓛} f)^(n) = e^{t Lₙ} f̂(n)`. The assembly is generic: a family
of contraction semigroups on a Hilbert space `H`, indexed by `ℤ^ι`, gives a contraction semigroup
on `L²(𝕋^ι; H)` (`phaseSemigroup`) whose generator acts mode by mode
(`torusModeCoeff_generator`, `mem_generator_domain_of_forall`). With the hypocoercive decay of
the modes (`HypocoercivityModes`),

  `‖(1 - π) e^{t 𝓛}‖ ≤ 2 e^{-κ t}`,

where `π = phaseMacroProj 3` (`PhaseMacroProjection`, reused: `Π` on the zero mode, `0` on the
others) is the orthogonal projection onto the null space `span{µ^{1/2}, v µ^{1/2}, |v|² µ^{1/2}}`
(constant in `x`). This is the small-space hypothesis `hl` of the enlargement theorem
`C0Semigroup.norm_comp_sub_projection_le_of_enlargement` (G4) for AMSY Cor. 4.2.

AMSY §4.1 obtain only the localization of the spectrum (Thm 4.2, whose eigenpair claim is false,
audit issue I4); the decay needed by the enlargement is proved here by hypocoercivity.

## Hypotheses

As in `ModeGeneration`: the angular tail bound of order `2s`, `0 < s < 1`, `γ + 2s ≥ 0`, the
kinetic factor `r^γ` and the local lower bound near grazing, all implied by AMSY's (1.3).

## Main definitions

* `lpDiag A`: the diagonal operator `(xₙ) ↦ (Aₙ xₙ)` on `ℓ²(ι; H)`;
* `phaseSemigroup S hS`: the semigroup on `L²(𝕋^ι; H)` with modes `S n`.

## Main results

* `torusModeCoeff_phaseSemigroup`, `phaseSemigroup_isBound`: modes and contractivity;
* `torusModeCoeff_generator`, `mem_generator_domain_of_forall`: the generator, mode by mode;
* `norm_sub_zeroModeProj_comp_le`: decay modulo a zero-mode projection;
* `exists_modeSemigroups`, `exists_phaseSemigroup_decay`: the Boltzmann instance,
  `‖(1 - π) e^{t 𝓛}‖ ≤ 2 e^{-κ t}`.

## Implementation note

`GaussianVelocitySpace 3` carries two definitionally equal `NormedSpace ℂ` instances (the `Lp`
one and the one of its inner product space); unifying them inside generator domains is very
slow. The construction is therefore generic in `H`, and the Boltzmann statements are phrased
for `phaseSemigroup S hS` with `(S n).generator = modeOperator K n` rather than for an abstract
`l : C0Semigroup ℂ (GaussianPhaseSpace 3)`.
-/

open MeasureTheory Filter Set PDEResLib Complex
open scoped ENNReal NNReal InnerProductSpace Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-! ### Diagonal operators on `ℓ²` -/

section Diagonal

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [InnerProductSpace ℂ H] in
/-- `fun i => ‖x i‖ ^ 2` has sum `‖x‖ ^ 2`. -/
private theorem hasSum_sq_norm_lp (x : lp (fun _ : ι => H) 2) :
    HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) x
  simpa [Real.rpow_two] using h

/-- A uniformly bounded family of coordinate operators sends square-summable vectors to
square-summable vectors by diagonal action. -/
private theorem memℓp_diag (A : ι → H →L[ℂ] H) {C : ℝ} (hA : ∀ i, ‖A i‖ ≤ C)
    (x : lp (fun _ : ι => H) 2) : Memℓp (fun i => A i (x i)) 2 := by
  refine memℓp_gen ?_
  have hs : Summable fun i => C ^ 2 * ‖x i‖ ^ 2 := ((hasSum_sq_norm_lp x).summable).mul_left _
  refine hs.of_nonneg_of_le (fun i => by positivity) fun i => ?_
  have h1 : ‖A i (x i)‖ ≤ C * ‖x i‖ :=
    ((A i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg _))
  have h0 : 0 ≤ ‖A i (x i)‖ := norm_nonneg _
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  nlinarith

/-- If `0 ≤ C` and `∀ i, ‖A i‖ ≤ C`, then the norm of `(⟨fun i => A i (x i), memℓp_diag A hA x⟩ :
lp (fun _ : ι => H) 2)` is bounded above by `C * ‖x‖`. -/
private theorem norm_diag_le (A : ι → H →L[ℂ] H) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i, ‖A i‖ ≤ C)
    (x : lp (fun _ : ι => H) 2) :
    ‖(⟨fun i => A i (x i), memℓp_diag A hA x⟩ : lp (fun _ : ι => H) 2)‖ ≤ C * ‖x‖ := by
  have hx := hasSum_sq_norm_lp x
  have hy := hasSum_sq_norm_lp (⟨fun i => A i (x i), memℓp_diag A hA x⟩ :
    lp (fun _ : ι => H) 2)
  have hle : ‖(⟨fun i => A i (x i), memℓp_diag A hA x⟩ : lp (fun _ : ι => H) 2)‖ ^ 2 ≤
      (C * ‖x‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun i => ?_) hy (hx.mul_left (C ^ 2))
    have h1 : ‖A i (x i)‖ ≤ C * ‖x i‖ :=
      ((A i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg _))
    change ‖A i (x i)‖ ^ 2 ≤ C ^ 2 * ‖x i‖ ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle

/-- The diagonal operator `(xᵢ) ↦ (Aᵢ xᵢ)` on `ℓ²(ι; H)`, for `‖Aᵢ‖ ≤ C`. -/
def lpDiag (A : ι → H →L[ℂ] H) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i, ‖A i‖ ≤ C) :
    lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => A i (x i), memℓp_diag A hA x⟩
      map_add' := fun x y => by
        ext i
        simp only [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c x => by
        ext i
        simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply] }
    C (norm_diag_le A hC hA)

/-- If `0 ≤ C` and `∀ i, ‖A i‖ ≤ C`, then the norm of `lpDiag A hC hA` is bounded above by `C`. -/
theorem norm_lpDiag_le (A : ι → H →L[ℂ] H) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i, ‖A i‖ ≤ C) :
    ‖lpDiag A hC hA‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC (norm_diag_le A hC hA)

/-- If `0 ≤ C` and `∀ i, ‖A i‖ ≤ C`, then `lpDiag A hC hA x i` equals `A i (x i)`. -/
@[simp] theorem lpDiag_apply (A : ι → H →L[ℂ] H) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i, ‖A i‖ ≤ C)
    (x : lp (fun _ : ι => H) 2) (i : ι) : lpDiag A hC hA x i = A i (x i) :=
  rfl

end Diagonal

/-! ### The semigroup on `L²(𝕋^ι; H)` assembled from modes -/

section Phase

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The space of square-integrable functions `Lp H 2 (volume : Measure (UnitAddTorus ι))`. -/
local notation "L²H" => Lp H 2 (volume : Measure (UnitAddTorus ι))

/-- The Parseval isometry `L²(𝕋^ι; H) ≃ ℓ²(ℤ^ι; H)`. -/
@[irreducible] def torusParseval :=
  (UnitAddTorus.isHilbertSum_mFourierModeLp (d := ι) (H := H)).linearIsometryEquiv

/-- `torusParseval f n` equals `torusModeCoeff H n f`. -/
theorem torusParseval_apply (f : L²H) (n : ι → ℤ) :
    torusParseval f n = torusModeCoeff H n f := by
  rw [torusModeCoeff_apply]
  unfold torusParseval
  exact UnitAddTorus.isHilbertSum_mFourierModeLp_linearIsometryEquiv_apply f n

/-- Two elements of `L²(𝕋^ι; H)` with the same Fourier coefficients are equal. -/
private theorem eq_of_torusModeCoeff {f g : L²H}
    (h : ∀ n, torusModeCoeff H n f = torusModeCoeff H n g) : f = g :=
  torusModeCoeff_injective (funext h)

variable (S : (ι → ℤ) → C0Semigroup ℂ H) (hS : ∀ n, (S n).IsBound 1 0)

omit [Fintype ι] [CompleteSpace H] in
include hS in
/-- The norm of `S n (max t 0)` is bounded above by `1`. -/
private theorem norm_mode_le (t : ℝ) (n : ι → ℤ) : ‖S n (max t 0)‖ ≤ 1 := by
  have := hS n (max t 0) (le_max_right _ _)
  simpa using this

/-- The diagonal operator of the mode semigroups at time `max t 0`. -/
def modeDiag (t : ℝ) :=
  lpDiag (fun n : ι → ℤ => S n (max t 0)) zero_le_one (norm_mode_le S hS t)

/-- The operators `e^{t 𝓛}` on `L²(𝕋^ι; H)` (for `t ≥ 0`; `t < 0` is sent to `t = 0`). -/
def phaseOp (t : ℝ) : L²H →L[ℂ] L²H :=
  ((torusParseval (ι := ι) (H := H)).symm.toContinuousLinearEquiv :
      _ →L[ℂ] L²H).comp
    ((modeDiag S hS t).comp
      ((torusParseval (ι := ι) (H := H)).toContinuousLinearEquiv : L²H →L[ℂ] _))

/-- **The modes of `e^{t 𝓛}`**: `(e^{t 𝓛} f)^(n) = e^{t Lₙ} f̂(n)` for `t ≥ 0`. -/
theorem torusModeCoeff_phaseOp {t : ℝ} (ht : 0 ≤ t) (f : L²H) (n : ι → ℤ) :
    torusModeCoeff H n (phaseOp S hS t f) = S n t (torusModeCoeff H n f) := by
  rw [← torusParseval_apply, ← torusParseval_apply]
  simp only [phaseOp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply]
  rw [modeDiag, lpDiag_apply, max_eq_left ht]

/-- `phaseOp S hS 0` equals one. -/
private theorem phaseOp_zero : phaseOp S hS 0 = 1 := by
  ext1 f
  refine eq_of_torusModeCoeff fun n => ?_
  rw [torusModeCoeff_phaseOp S hS le_rfl, (S n).map_zero_apply, one_apply_eq_self]

/-- If `0 ≤ s` and `0 ≤ t`, then `phaseOp S hS (s + t)` equals `phaseOp S hS s * phaseOp S hS t`.
-/
private theorem phaseOp_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    phaseOp S hS (s + t) = phaseOp S hS s * phaseOp S hS t := by
  ext1 f
  refine eq_of_torusModeCoeff fun n => ?_
  rw [mul_apply_eq_comp, torusModeCoeff_phaseOp S hS (add_nonneg hs ht),
    torusModeCoeff_phaseOp S hS hs, torusModeCoeff_phaseOp S hS ht, (S n).map_add_apply hs ht]

/-- Parseval for a difference of two evolutions. -/
private theorem norm_phaseOp_sub_sq {t t₀ : ℝ} (ht : 0 ≤ t) (ht₀ : 0 ≤ t₀) (f : L²H) :
    ‖phaseOp S hS t f - phaseOp S hS t₀ f‖ ^ 2 =
      ∑' n, ‖S n t (torusModeCoeff H n f) - S n t₀ (torusModeCoeff H n f)‖ ^ 2 := by
  refine ((hasSum_sq_norm_torusModeCoeff _).tsum_eq).symm.trans ?_
  congr 1
  ext1 n
  rw [map_sub, torusModeCoeff_phaseOp S hS ht, torusModeCoeff_phaseOp S hS ht₀]

/-- `fun t => phaseOp S hS t f` is continuous on `Ici 0`. -/
private theorem continuousOn_phaseOp (f : L²H) :
    ContinuousOn (fun t => phaseOp S hS t f) (Ici 0) := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  set y := fun n => torusModeCoeff H n f
  have hy : Summable fun n => ‖y n‖ ^ 2 := (hasSum_sq_norm_torusModeCoeff f).summable
  have hT : Tendsto (fun t => ∑' n, ‖S n t (y n) - S n t₀ (y n)‖ ^ 2) (𝓝[Ici 0] t₀)
      (𝓝 (∑' _ : ι → ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun n => (2 * ‖y n‖) ^ 2)
      (hy.mul_left 4 |>.congr fun n => by ring) (fun n => ?_) ?_
    · have hc := ((S n).continuousOn_apply (y n)) t₀ ht₀
      have := (tendsto_iff_norm_sub_tendsto_zero.1 hc).pow 2
      simpa using this
    · refine eventually_nhdsWithin_of_forall fun t (ht : 0 ≤ t) n => ?_
      rw [norm_pow, norm_norm]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (norm_sub_le _ _).trans ?_
      have e1 := (hS n).norm_apply_le ht (y n)
      have e2 := (hS n).norm_apply_le (show (0 : ℝ) ≤ t₀ from ht₀) (y n)
      simp only [zero_mul, Real.exp_zero, one_mul] at e1 e2
      linarith
  rw [tsum_zero] at hT
  have hsq : Tendsto (fun t => ‖phaseOp S hS t f - phaseOp S hS t₀ f‖ ^ 2) (𝓝[Ici 0] t₀)
      (𝓝 0) :=
    hT.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 ≤ t) =>
      (norm_phaseOp_sub_sq S hS ht ht₀ f).symm)
  have := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

/-- **The semigroup on `L²(𝕋^ι; H)`** assembled from contraction semigroups on the Fourier
modes. -/
def phaseSemigroup : C0Semigroup ℂ L²H where
  toFun := phaseOp S hS
  map_zero' := phaseOp_zero S hS
  map_add' _ _ hs ht := phaseOp_add S hS hs ht
  continuousOn_apply' := continuousOn_phaseOp S hS

/-- If `0 ≤ t`, then `torusModeCoeff H n (phaseSemigroup S hS t f)` equals `S n t (torusModeCoeff
H n f)`. -/
theorem torusModeCoeff_phaseSemigroup {t : ℝ} (ht : 0 ≤ t) (f : L²H) (n : ι → ℤ) :
    torusModeCoeff H n (phaseSemigroup S hS t f) = S n t (torusModeCoeff H n f) :=
  torusModeCoeff_phaseOp S hS ht f n

/-- The phase semigroup inherits the exponential bound of its mode semigroups. -/
theorem phaseSemigroup_isBound : (phaseSemigroup S hS).IsBound 1 0 := by
  intro t ht
  simp only [zero_mul, Real.exp_zero, one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  have hsq : ‖phaseSemigroup S hS t f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    refine hasSum_le (fun n => ?_) (hasSum_sq_norm_torusModeCoeff _)
      (hasSum_sq_norm_torusModeCoeff f)
    rw [torusModeCoeff_phaseSemigroup S hS ht]
    have := (hS n).norm_apply_le ht (torusModeCoeff H n f)
    simp only [zero_mul, Real.exp_zero, one_mul] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-! ### The generator, mode by mode -/

/-! ### Decay modulo the zero-mode projection -/

/-- **Decay modulo the zero-mode projection**: let `p` act on Fourier coefficients as `P` on the
zero mode and `0` on the others, with `‖y - P y‖ ≤ ‖y‖`. If the nonzero modes decay as
`2 e^{-κ t}` and the zero mode decays as `e^{-λ t}` off the range of `P`, then
`‖(1 - p) e^{t 𝓛}‖ ≤ 2 e^{-min κ λ t}`. -/
theorem norm_sub_zeroModeProj_comp_le (p : L²H →L[ℂ] L²H) (P : H →L[ℂ] H)
    (hp : ∀ g n, torusModeCoeff H n (p g) = if n = 0 then P (torusModeCoeff H 0 g) else 0)
    (hP : ∀ y, ‖y - P y‖ ≤ ‖y‖) {κ lam : ℝ}
    (hdec : ∀ n : ι → ℤ, n ≠ 0 → ∀ t : ℝ, 0 ≤ t → ∀ y : H,
      ‖S n t y‖ ≤ 2 * Real.exp (-κ * t) * ‖y‖)
    (hdec0 : ∀ t : ℝ, 0 ≤ t → ∀ y : H,
      ‖S 0 t y - P (S 0 t y)‖ ≤ Real.exp (-lam * t) * ‖y - P y‖)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖((1 : L²H →L[ℂ] L²H) - p).comp (phaseSemigroup S hS t)‖ ≤
      2 * Real.exp (-min κ lam * t) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  set E := Real.exp (-min κ lam * t)
  have hEκ : Real.exp (-κ * t) ≤ E := Real.exp_le_exp.2 (by nlinarith [min_le_left κ lam])
  have hElam : Real.exp (-lam * t) ≤ E := Real.exp_le_exp.2 (by nlinarith [min_le_right κ lam])
  have hcoef : ∀ n, ‖torusModeCoeff H n
      (((1 : L²H →L[ℂ] L²H) - p).comp (phaseSemigroup S hS t) f)‖ ≤
        2 * E * ‖torusModeCoeff H n f‖ := by
    intro n
    rw [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, map_sub, hp,
      torusModeCoeff_phaseSemigroup S hS ht, torusModeCoeff_phaseSemigroup S hS ht]
    by_cases h : n = 0
    · subst h
      rw [if_pos rfl]
      calc ‖S 0 t (torusModeCoeff H 0 f) - P (S 0 t (torusModeCoeff H 0 f))‖
          ≤ Real.exp (-lam * t) * ‖torusModeCoeff H 0 f - P (torusModeCoeff H 0 f)‖ :=
            hdec0 t ht _
        _ ≤ E * ‖torusModeCoeff H 0 f‖ :=
            mul_le_mul hElam (hP _) (norm_nonneg _) (Real.exp_pos _).le
        _ ≤ 2 * E * ‖torusModeCoeff H 0 f‖ := by
            nlinarith [norm_nonneg (torusModeCoeff H 0 f), Real.exp_pos (-min κ lam * t)]
    · rw [if_neg h, sub_zero]
      calc ‖S n t (torusModeCoeff H n f)‖ ≤ 2 * Real.exp (-κ * t) * ‖torusModeCoeff H n f‖ :=
            hdec n h t ht _
        _ ≤ 2 * E * ‖torusModeCoeff H n f‖ := by nlinarith [norm_nonneg (torusModeCoeff H n f)]
  have hsq : ‖((1 : L²H →L[ℂ] L²H) - p).comp (phaseSemigroup S hS t) f‖ ^ 2 ≤
      (2 * E * ‖f‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun n => ?_) (hasSum_sq_norm_torusModeCoeff _)
      ((hasSum_sq_norm_torusModeCoeff f).mul_left ((2 * E) ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcoef n) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

end Phase

/-! ### The Boltzmann semigroup in the Gaussian phase space -/

/-- The norm of `y - macroProjL2 y` is bounded above by the norm of `y`. -/
theorem norm_sub_macroProjL2_le (y : GaussianVelocitySpace 3) :
    ‖y - macroProjL2 y‖ ≤ ‖y‖ := by
  rw [macroProjL2_eq_starProjection (by norm_num), ← Submodule.starProjection_orthogonal_val]
  exact Submodule.norm_starProjection_apply_le _ y

/-! ### The Boltzmann semigroup -/

section Boltzmann

variable {K : CollisionKernel 3} (S : (Fin 3 → ℤ) → C0Semigroup ℂ (GaussianVelocitySpace 3))
  (hSgen : ∀ n, (S n).generator = modeOperator K n) (hS : ∀ n, (S n).IsBound 1 0)

/- The generator of `phaseSemigroup S hS` acts mode by mode as `(S n).generator`
(`torusModeCoeff_generator`, `mem_generator_domain_of_forall`); with `hSgen` this is
`(𝓛 f)^(n) = Lₙ f̂(n)`, i.e. `𝓛 = L(µ) - v · ∇ₓ` in the weak realization of the modes. -/

/-- **Mode semigroups exist**: a family of contraction semigroups generated by the mode operators
`Lₙ = L(µ) - 2πi (v · n)`. -/
theorem exists_modeSemigroups {γ s a c : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ S : (Fin 3 → ℤ) → C0Semigroup ℂ (GaussianVelocitySpace 3),
      (∀ n, (S n).generator = modeOperator K n) ∧ ∀ n, (S n).IsBound 1 0 := by
  choose S hSgen hSbd using fun n => exists_modeSemigroup h hs hs' hγ ha haπ hc hk hlow n
  exact ⟨S, hSgen, hSbd⟩

include hSgen in
/-- **Exponential decay of `e^{t (L(µ) - v · ∇ₓ)}` in the Gaussian phase space modulo the null
space** (AMSY Cor. 4.2 in the small space; the hypothesis `hl` of the enlargement theorem
`C0Semigroup.norm_comp_sub_projection_le_of_enlargement` with `E = GaussianPhaseSpace 3`,
`l = phaseSemigroup S hS`, `p = phaseMacroProj`, `Ml = 2`, `a = -κ`). For every family of mode
semigroups generated by `Lₙ` (`exists_modeSemigroups`):

  `‖(1 - π) e^{t 𝓛}‖ ≤ 2 e^{-κ t}`, `t ≥ 0`. -/
theorem exists_phaseSemigroup_decay {γ s a c : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, 0 ≤ t →
      ‖((1 : GaussianPhaseSpace 3 →L[ℂ] GaussianPhaseSpace 3) - phaseMacroProj 3).comp
        (phaseSemigroup S hS t)‖ ≤ 2 * Real.exp (-κ * t) := by
  have hd := exists_modeSemigroup_decay (K := K) h hs hs' hγ ha haπ hc hk hlow
  obtain ⟨κ, lam, hd'⟩ := hd
  exact ⟨min κ lam, lt_min hd'.1 hd'.2.1, fun t ht =>
    norm_sub_zeroModeProj_comp_le S hS (phaseMacroProj 3) macroProjL2
      (fun g n => torusModeCoeff_phaseMacroProj n g) norm_sub_macroProjL2_le
      (fun n hn t ht f => hd'.2.2.1 n hn (S n) (hSgen n) t ht f)
      (fun t ht f => hd'.2.2.2 (S 0) (hSgen 0) t ht f) ht⟩

end Boltzmann

end KineticTheory.Boltzmann.AMSY
