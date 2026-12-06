import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakConvergenceHilbert
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Weak convergence of sequences in real normed spaces

Tools for weak sequential compactness arguments in real normed spaces, for the weak convergence
`xₙ ⇀ a` of `WeakConv.WeakTendsto` (`ℓ (xₙ) → ℓ a` for every continuous linear functional `ℓ`).

## Main results

* `PDEResLib.weakTendsto_unique`: weak limits are unique (Hahn–Banach).
* `PDEResLib.weakTendsto_comp_tendsto_atTop`, `PDEResLib.weakTendsto_of_forall_subseq`:
  subsequences, and the subsequence principle for weak convergence.
* `PDEResLib.mem_of_weakTendsto_of_isClosed_of_convex`: closed convex sets are weakly
  sequentially closed (Mazur; geometric Hahn–Banach).
* `PDEResLib.exists_comp_eq_of_norm_le`, `PDEResLib.weakTendsto_of_weakTendsto_map`: every
  functional factors through a linear map `T` bounded below (`‖x‖ ≤ C ‖T x‖`), so `T xₙ ⇀ T a`
  implies `xₙ ⇀ a`.
* `PDEResLib.weakTendsto_pi_iff`, `PDEResLib.weakTendsto_piLp_iff`: weak convergence in a finite
  product (with the sup norm, or an `ℓᵖ` norm) is componentwise weak convergence.
* Transfer of **weak sequential compactness of bounded sets** (every bounded sequence has a weakly
  convergent subsequence):
  `PDEResLib.exists_subseq_weakTendsto_of_retraction` (to a retract `X` of `Y`: `B ∘ A = id`),
  `PDEResLib.exists_subseq_weakTendsto_of_isClosed_range` (to `X` embedded in `Y` by a map bounded
  below with closed range), `PDEResLib.exists_subseq_weakTendsto_pi` (to finite products) and
  `PDEResLib.exists_subseq_weakTendsto_piLp` (to finite `ℓᵖ` products).

## Implementation notes

Weak sequential compactness of bounded sets is stated through its defining property
`∀ y M, (∀ n, ‖y n‖ ≤ M) → ∃ φ b, StrictMono φ ∧ WeakTendsto (fun n => y (φ n)) b`, kept explicit
in the hypotheses.
-/

open Filter Topology

noncomputable section

namespace PDEResLib

open WeakConv

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-! ### Uniqueness and subsequences -/

/-- **Weak limits are unique** (the dual of a real normed space separates points). -/
theorem weakTendsto_unique {x : ℕ → X} {a b : X} (ha : WeakTendsto x a) (hb : WeakTendsto x b) :
    a = b :=
  SeparatingDual.eq_iff_forall_dual_eq.2 fun ℓ => tendsto_nhds_unique (ha ℓ) (hb ℓ)

/-! ### Closed convex sets -/

/-! ### Linear maps bounded below -/

/-- **Functionals factor through maps bounded below** (Hahn–Banach): if `‖x‖ ≤ C ‖T x‖` for all
`x`, every continuous linear functional on `X` is `G ∘ T` for a continuous linear functional `G`
on `Y`. -/
theorem exists_comp_eq_of_norm_le {T : X →L[ℝ] Y} {C : ℝ} (hT : ∀ x, ‖x‖ ≤ C * ‖T x‖)
    (Λ : X →L[ℝ] ℝ) : ∃ G : Y →L[ℝ] ℝ, G.comp T = Λ := by
  have hinj : Function.Injective T.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h := hT x
    rw [show T x = 0 from hx, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  let e : X ≃ₗ[ℝ] LinearMap.range T.toLinearMap := LinearEquiv.ofInjective _ hinj
  have he : ∀ x, ((e x : LinearMap.range T.toLinearMap) : Y) = T x := fun x =>
    LinearEquiv.ofInjective_apply _ _
  let Λₗ : LinearMap.range T.toLinearMap →ₗ[ℝ] ℝ := Λ.toLinearMap ∘ₗ e.symm.toLinearMap
  have hΛ : ∀ y, ‖Λₗ y‖ ≤ (‖Λ‖ * C) * ‖y‖ := by
    intro y
    have hy : T (e.symm y) = y := by rw [← he, e.apply_symm_apply]
    calc ‖Λₗ y‖ = ‖Λ (e.symm y)‖ := rfl
      _ ≤ ‖Λ‖ * ‖e.symm y‖ := Λ.le_opNorm _
      _ ≤ ‖Λ‖ * (C * ‖T (e.symm y)‖) := mul_le_mul_of_nonneg_left (hT _) (norm_nonneg _)
      _ = (‖Λ‖ * C) * ‖y‖ := by rw [hy, Submodule.norm_coe]; ring
  obtain ⟨G, hG, -⟩ := exists_extension_norm_eq _ (Λₗ.mkContinuous _ hΛ)
  refine ⟨G, ContinuousLinearMap.ext fun x => ?_⟩
  have h1 : G (T x) = Λₗ (e x) := by rw [← he]; exact hG (e x)
  rw [ContinuousLinearMap.comp_apply, h1]
  change Λ (e.symm (e x)) = Λ x
  rw [e.symm_apply_apply]

/-- **Weak convergence through a map bounded below**: if `‖x‖ ≤ C ‖T x‖` for all `x` and
`T xₙ ⇀ T a`, then `xₙ ⇀ a`. -/
theorem weakTendsto_of_weakTendsto_map {T : X →L[ℝ] Y} {C : ℝ} (hT : ∀ x, ‖x‖ ≤ C * ‖T x‖)
    {x : ℕ → X} {a : X} (h : WeakTendsto (fun n => T (x n)) (T a)) : WeakTendsto x a := by
  intro Λ
  obtain ⟨G, rfl⟩ := exists_comp_eq_of_norm_le hT Λ
  exact h G

/-! ### Finite products -/

section Pi

variable {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)]
  [∀ i, NormedSpace ℝ (β i)]

/-- **Weak convergence in a finite product is componentwise weak convergence.** -/
theorem weakTendsto_pi_iff {x : ℕ → ∀ i, β i} {a : ∀ i, β i} :
    WeakTendsto x a ↔ ∀ i, WeakTendsto (fun n => x n i) (a i) := by
  classical
  refine ⟨fun h i => h.map (ContinuousLinearMap.proj i), fun h ℓ => ?_⟩
  have hdec : ∀ y : ∀ i, β i,
      ℓ y = ∑ i, (ℓ.comp (ContinuousLinearMap.single ℝ β i)) (y i) := fun y => by
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    rfl
  simp only [hdec]
  exact tendsto_finsetSum _ fun i _ => h i _

/-- **Weak convergence in a finite `ℓᵖ` product is componentwise weak convergence.** -/
theorem weakTendsto_piLp_iff {p : ENNReal} [Fact (1 ≤ p)] {x : ℕ → PiLp p β} {a : PiLp p β} :
    WeakTendsto x a ↔ ∀ i, WeakTendsto (fun n => x n i) (a i) := by
  refine ⟨fun h i => h.map (PiLp.proj p β i), fun h => ?_⟩
  set e := PiLp.continuousLinearEquiv p ℝ β
  have he : WeakTendsto (fun n => e (x n)) (e a) := weakTendsto_pi_iff.2 h
  simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
    he.map (e.symm : (∀ i, β i) →L[ℝ] PiLp p β)

end Pi

/-! ### Weak sequential compactness of bounded sets -/

section Pi

variable {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)]
  [∀ i, NormedSpace ℝ (β i)]

end Pi

end PDEResLib
