import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The divergence theorem on the unit torus and periodic integration by parts

Functions on the torus `𝕋ᴺ = ℝᴺ/ℤᴺ` are modelled as functions on `ℝᴺ = Fin N → ℝ` (`N = n + 1`)
that are `1`-periodic in every coordinate (`IsUnitPeriodic`), and integrals over `𝕋ᴺ` as integrals
over the periodicity cell `Q = [0,1]ᴺ = Icc 0 1`.

* `integral_divergence_eq_zero`: for a `C¹` periodic vector field `F`, `∫_Q div F = 0` — Mathlib's
  divergence theorem on the box `[0,1]ᴺ`
  (`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`) plus cancellation of the
  opposite faces `xᵢ = 0`, `xᵢ = 1` by periodicity.
* `integral_gradSq_add_mul_lap`: the **periodic integration-by-parts identity**
  `∫_Q (|∇u|² + u Δu) = 0` for `u ∈ C²(𝕋ᴺ)`, i.e. `∫_Q (−Δu) u = ∫_Q |∇u|²` (the field
  `F = u ∇u`).
* `exists_mem_Icc_ne_zero`, `setIntegral_sq_pos`: a nonzero periodic function is nonzero
  somewhere in `Q`, and then `∫_Q u² > 0` if `u` is continuous.

Here `pd i u x = Du(x) eᵢ` is the `i`-th partial derivative and `lap u = Σᵢ ∂ᵢ∂ᵢu`.

## General domains

This file covers only the periodic case. For bounded domains with `C¹` boundary, see
`PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Divergence`:
`HasCkBoundary.setIntegral_divergence_eq` is `∫_Ω div V = ∫_{∂Ω} ⟪V, ν⟫ dσ`, and Green's identities
are in the same file. Integration by parts for Sobolev functions is in
`PDEResLib.Toolkit.FunctionSpaces.Sobolev.Traces.IntegrationByParts`. For bounded Lipschitz domains,
`PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.GaussGreenBound` has the Gauss–Green
inequality and the case of zero boundary values.
-/

open MeasureTheory Set

namespace PeriodicDivergence

variable {n : ℕ}

local notation "ℝⁿ⁺¹" => Fin (n + 1) → ℝ

/-- `f` is `1`-periodic in every coordinate direction. -/
def IsUnitPeriodic {α : Type*} (f : (Fin (n + 1) → ℝ) → α) : Prop :=
  ∀ x i, f (x + Pi.single i 1) = f x

/-- The `i`-th partial derivative `∂ᵢu(x) = Du(x) eᵢ`. -/
noncomputable def pd (i : Fin (n + 1)) (u : ℝⁿ⁺¹ → ℝ) (x : ℝⁿ⁺¹) : ℝ :=
  fderiv ℝ u x (Pi.single i 1)

/-- The Laplacian `Δu = Σᵢ ∂ᵢ∂ᵢu`. -/
noncomputable def lap (u : ℝⁿ⁺¹ → ℝ) (x : ℝⁿ⁺¹) : ℝ := ∑ i, pd i (pd i u) x

/-- A partial derivative of a `C^{k+1}` function is `C^k`. -/
theorem contDiff_pd {k : ℕ} {u : ℝⁿ⁺¹ → ℝ} (hu : ContDiff ℝ (k + 1) u) (i : Fin (n + 1)) :
    ContDiff ℝ k (pd i u) :=
  (ContDiff.fderiv_right hu (m := k) le_rfl).clm_apply contDiff_const

/-- Partial derivatives of a periodic function are periodic. -/
theorem pd_periodic {u : ℝⁿ⁺¹ → ℝ} (hper : IsUnitPeriodic u) (i : Fin (n + 1)) :
    IsUnitPeriodic (pd i u) := by
  intro x j
  unfold pd
  have h1 : (fun y ↦ u (y + Pi.single j 1)) = u := funext fun y ↦ hper y j
  rw [← fderiv_comp_add_right (Pi.single j 1), h1]

/-- The `i`-th face `xᵢ = 1` is the translate of the face `xᵢ = 0` by `eᵢ`. -/
theorem insertNth_one_eq (i : Fin (n + 1)) (x : Fin n → ℝ) :
    (Fin.insertNth i (1 : ℝ) x : ℝⁿ⁺¹) = Fin.insertNth i (0 : ℝ) x + Pi.single i 1 := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [Fin.insertNth_apply_succAbove, hj]

/-- **Divergence theorem on the torus**: a `C¹` periodic vector field has `∫_Q div F = 0`. -/
theorem integral_divergence_eq_zero (F : ℝⁿ⁺¹ → ℝⁿ⁺¹) (F' : ℝⁿ⁺¹ → ℝⁿ⁺¹ →L[ℝ] ℝⁿ⁺¹)
    (hFc : Continuous F) (hFd : ∀ x, HasFDerivAt F (F' x) x) (hper : IsUnitPeriodic F)
    (hdiv : Continuous fun x ↦ ∑ i, F' x (Pi.single i 1) i) :
    ∫ x in Icc (0 : ℝⁿ⁺¹) 1, ∑ i, F' x (Pi.single i 1) i = 0 := by
  have h := integral_divergence_of_hasFDerivAt_off_countable (0 : ℝⁿ⁺¹) 1
    (fun _ ↦ zero_le_one) F F' ∅ countable_empty hFc.continuousOn (fun x _ ↦ hFd x)
    hdiv.integrableOn_Icc
  rw [h]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [sub_eq_zero]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  simp only [Pi.one_apply, Pi.zero_apply]
  rw [insertNth_one_eq, hper]

/-- **Periodic integration by parts**: `∫_Q (|∇u|² + u Δu) = 0` for `u ∈ C²(𝕋ᴺ)`. -/
theorem integral_gradSq_add_mul_lap {u : ℝⁿ⁺¹ → ℝ} (hu : ContDiff ℝ 2 u) (hper : IsUnitPeriodic u) :
    ∫ x in Icc (0 : ℝⁿ⁺¹) 1, ((∑ i, pd i u x ^ 2) + u x * lap u x) = 0 := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  have hpd1 : ∀ i, ContDiff ℝ 1 (pd i u) := fun i ↦ contDiff_pd (k := 1) hu i
  have hud : Differentiable ℝ u := hu1.differentiable one_ne_zero
  have hpdd : ∀ i, Differentiable ℝ (pd i u) := fun i ↦ (hpd1 i).differentiable one_ne_zero
  -- the field `F = u ∇u`
  obtain ⟨F, hF⟩ : ∃ F : ℝⁿ⁺¹ → ℝⁿ⁺¹, F = fun x i ↦ u x * pd i u x := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : ℝⁿ⁺¹ → ℝⁿ⁺¹ →L[ℝ] ℝⁿ⁺¹,
      F' = fun x ↦ ContinuousLinearMap.pi fun i ↦ fderiv ℝ (fun y ↦ u y * pd i u y) x := ⟨_, rfl⟩
  have hFc : Continuous F := by
    rw [hF]
    exact continuous_pi fun i ↦ hu.continuous.mul (hpd1 i).continuous
  have hFd : ∀ x, HasFDerivAt F (F' x) x := by
    intro x
    rw [hF, hF']
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    exact ((hud x).mul (hpdd i x)).hasFDerivAt
  have hFper : IsUnitPeriodic F := by
    intro x j
    rw [hF]
    funext i
    simp only
    rw [hper x j, pd_periodic hper i x j]
  have hdiv_eq : ∀ x, ∑ i, F' x (Pi.single i 1) i = (∑ i, pd i u x ^ 2) + u x * lap u x := by
    intro x
    rw [hF']
    have h : ∀ i, fderiv ℝ (fun y ↦ u y * pd i u y) x (Pi.single i 1) =
        pd i u x ^ 2 + u x * pd i (pd i u) x := by
      intro i
      rw [fderiv_fun_mul (hud x) (hpdd i x)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      unfold pd
      ring
    simp only [ContinuousLinearMap.pi_apply, h, lap, Finset.sum_add_distrib, Finset.mul_sum]
  have hdivc : Continuous fun x ↦ ∑ i, F' x (Pi.single i 1) i := by
    have : (fun x ↦ ∑ i, F' x (Pi.single i 1) i) =
        fun x ↦ (∑ i, pd i u x ^ 2) + u x * lap u x := funext hdiv_eq
    rw [this]
    exact (continuous_finsetSum _ fun i _ ↦ (hpd1 i).continuous.pow 2).add
      (hu.continuous.mul (continuous_finsetSum _ fun i _ ↦
        (contDiff_pd (k := 0) (hpd1 i) i).continuous))
  have h := integral_divergence_eq_zero F F' hFc hFd hFper hdivc
  rw [← h]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ (hdiv_eq x).symm

/-- A periodic function is invariant under integer translations in every coordinate. -/
theorem periodic_int_shift {u : ℝⁿ⁺¹ → ℝ} (hper : IsUnitPeriodic u) (x : ℝⁿ⁺¹) (i : Fin (n + 1))
    (k : ℤ) : u (x + Pi.single i (k : ℝ)) = u x := by
  have hp : Function.Periodic (fun t : ℝ ↦ u (x + Pi.single i t)) 1 := by
    intro t
    have : x + Pi.single i (t + 1) = (x + Pi.single i t) + Pi.single i 1 := by
      rw [add_assoc, ← Pi.single_add]
    change u (x + Pi.single i (t + 1)) = u (x + Pi.single i t)
    rw [this]
    exact hper _ i
  have := (hp.int_mul k) 0
  simpa using this

/-- A nonzero periodic function is nonzero at a point of the periodicity cell `Q = [0,1]ᴺ`. -/
theorem exists_mem_Icc_ne_zero {u : ℝⁿ⁺¹ → ℝ} (hper : IsUnitPeriodic u) {x₀ : ℝⁿ⁺¹}
    (hx₀ : u x₀ ≠ 0) : ∃ y ∈ Icc (0 : ℝⁿ⁺¹) 1, u y ≠ 0 := by
  have hshift : ∀ (s : Finset (Fin (n + 1))) (x : ℝⁿ⁺¹) (k : Fin (n + 1) → ℤ),
      u (x + ∑ i ∈ s, Pi.single i (k i : ℝ)) = u x := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro x k; simp
    | insert a s ha ih =>
      intro x k
      rw [Finset.sum_insert ha, ← add_assoc]
      exact (ih (x + Pi.single a (k a : ℝ)) k).trans (periodic_int_shift hper x a (k a))
  refine ⟨x₀ + ∑ i, Pi.single i ((-⌊x₀ i⌋ : ℤ) : ℝ), ?_, ?_⟩
  · have hcoord : ∀ j, (x₀ + ∑ i, Pi.single i ((-⌊x₀ i⌋ : ℤ) : ℝ)) j = x₀ j - ⌊x₀ j⌋ := by
      intro j
      simp [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, sub_eq_add_neg]
    rw [mem_Icc]
    constructor
    · intro j
      rw [hcoord j, Pi.zero_apply]
      linarith [Int.floor_le (x₀ j)]
    · intro j
      rw [hcoord j, Pi.one_apply]
      linarith [Int.lt_floor_add_one (x₀ j)]
  · exact (hshift Finset.univ x₀ fun i ↦ -⌊x₀ i⌋).trans_ne hx₀

/-- `Q = [0,1]ᴺ` is the closure of its interior. -/
theorem closure_interior_Icc : closure (interior (Icc (0 : ℝⁿ⁺¹) 1)) = Icc 0 1 := by
  have hIcc : Icc (0 : ℝⁿ⁺¹) 1 = pi univ (fun _ ↦ Icc (0 : ℝ) 1) := (pi_univ_Icc _ _).symm
  rw [hIcc, interior_pi_set finite_univ, closure_pi_set]
  simp [interior_Icc, closure_Ioo (zero_ne_one' ℝ)]

/-- If a continuous function is nonzero at a point of `Q`, then `∫_Q u² > 0`. -/
theorem setIntegral_sq_pos {u : ℝⁿ⁺¹ → ℝ} (hu : Continuous u) {y : ℝⁿ⁺¹}
    (hy : y ∈ Icc (0 : ℝⁿ⁺¹) 1) (hy0 : u y ≠ 0) :
    0 < ∫ x in Icc (0 : ℝⁿ⁺¹) 1, u x ^ 2 := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)
    (hu.pow 2).integrableOn_Icc]
  have hopen : IsOpen (Function.support fun x ↦ u x ^ 2) := by
    have : Function.support (fun x ↦ u x ^ 2) = (fun x ↦ u x ^ 2) ⁻¹' {0}ᶜ := by
      ext x; simp [Function.mem_support]
    rw [this]
    exact isOpen_compl_singleton.preimage (hu.pow 2)
  have hy_supp : y ∈ Function.support fun x ↦ u x ^ 2 := by
    simp [Function.mem_support, hy0]
  have hy_cl : y ∈ closure (interior (Icc (0 : ℝⁿ⁺¹) 1)) := by
    rw [closure_interior_Icc]; exact hy
  obtain ⟨z, hz⟩ := mem_closure_iff.mp hy_cl _ hopen hy_supp
  have hW : IsOpen ((Function.support fun x ↦ u x ^ 2) ∩ interior (Icc (0 : ℝⁿ⁺¹) 1)) :=
    hopen.inter isOpen_interior
  have hpos : 0 < volume ((Function.support fun x ↦ u x ^ 2) ∩ interior (Icc (0 : ℝⁿ⁺¹) 1)) :=
    hW.measure_pos volume ⟨z, hz⟩
  exact lt_of_lt_of_le hpos (measure_mono (inter_subset_inter_right _ interior_subset))

end PeriodicDivergence
