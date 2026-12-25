import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakConvergenceHilbert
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

/-- Weak convergence passes to `x ∘ ns` for any `ns → ∞` (e.g. a subsequence). -/
theorem weakTendsto_comp_tendsto_atTop {x : ℕ → X} {a : X} (h : WeakTendsto x a)
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) : WeakTendsto (fun n => x (ns n)) a :=
  fun ℓ => (h ℓ).comp hns

/-- **Subsequence principle**: if every `x ∘ ns` (`ns → ∞`) has a further subsequence converging
weakly to `a`, then `xₙ ⇀ a`. -/
theorem weakTendsto_of_forall_subseq {x : ℕ → X} {a : X}
    (h : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ ms : ℕ → ℕ, WeakTendsto (fun n => x (ns (ms n))) a) :
    WeakTendsto x a := fun ℓ =>
  Filter.tendsto_of_subseq_tendsto fun ns hns => by
    obtain ⟨ms, hms⟩ := h ns hns
    exact ⟨ms, hms ℓ⟩

/-! ### Closed convex sets -/

/-- **Closed convex sets are weakly sequentially closed** (geometric Hahn–Banach): a weak limit of
a sequence in a closed convex set `K` lies in `K`. -/
theorem mem_of_weakTendsto_of_isClosed_of_convex {K : Set X} (hK : IsClosed K)
    (hKc : Convex ℝ K) {x : ℕ → X} {a : X} (hx : ∀ n, x n ∈ K) (h : WeakTendsto x a) :
    a ∈ K := by
  by_contra ha
  obtain ⟨f, u, hfa, hfK⟩ := geometric_hahn_banach_point_closed hKc hK ha
  have : u ≤ f a := ge_of_tendsto' (h f) fun n => (hfK _ (hx n)).le
  linarith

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

/-- **Retracts**: if bounded sequences in `Y` have weakly convergent subsequences and `X` is a
retract of `Y` (`B ∘ A = id` with `A : X → Y`, `B : Y → X` continuous linear), then bounded
sequences in `X` have weakly convergent subsequences. -/
theorem exists_subseq_weakTendsto_of_retraction (A : X →L[ℝ] Y) (B : Y →L[ℝ] X)
    (hBA : ∀ x, B (A x) = x)
    (hY : ∀ (y : ℕ → Y) (M : ℝ), (∀ n, ‖y n‖ ≤ M) →
      ∃ (φ : ℕ → ℕ) (b : Y), StrictMono φ ∧ WeakTendsto (fun n => y (φ n)) b)
    (x : ℕ → X) {M : ℝ} (hM : ∀ n, ‖x n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (a : X), StrictMono φ ∧ WeakTendsto (fun n => x (φ n)) a := by
  obtain ⟨φ, b, hφ, hb⟩ := hY (fun n => A (x n)) (‖A‖ * M) fun n =>
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _))
  refine ⟨φ, B b, hφ, ?_⟩
  simpa only [hBA] using hb.map B

/-- **Embeddings with closed range**: if bounded sequences in `Y` have weakly convergent
subsequences and `T : X → Y` is continuous linear, bounded below (`‖x‖ ≤ C ‖T x‖`) with closed
range, then bounded sequences in `X` have weakly convergent subsequences. -/
theorem exists_subseq_weakTendsto_of_isClosed_range (T : X →L[ℝ] Y) {C : ℝ}
    (hT : ∀ x, ‖x‖ ≤ C * ‖T x‖) (hcl : IsClosed (Set.range T))
    (hY : ∀ (y : ℕ → Y) (M : ℝ), (∀ n, ‖y n‖ ≤ M) →
      ∃ (φ : ℕ → ℕ) (b : Y), StrictMono φ ∧ WeakTendsto (fun n => y (φ n)) b)
    (x : ℕ → X) {M : ℝ} (hM : ∀ n, ‖x n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (a : X), StrictMono φ ∧ WeakTendsto (fun n => x (φ n)) a := by
  obtain ⟨φ, b, hφ, hb⟩ := hY (fun n => T (x n)) (‖T‖ * M) fun n =>
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _))
  have hconv : Convex ℝ (Set.range T) :=
    (LinearMap.range T.toLinearMap).convex
  obtain ⟨a, rfl⟩ := mem_of_weakTendsto_of_isClosed_of_convex hcl hconv
    (fun n => Set.mem_range_self (x (φ n))) hb
  exact ⟨φ, a, hφ, weakTendsto_of_weakTendsto_map hT hb⟩

section Pi

variable {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)]
  [∀ i, NormedSpace ℝ (β i)]

/-- **Finite products**: if bounded sequences in each factor `β i` have weakly convergent
subsequences, so do bounded sequences in `∀ i, β i` (a diagonal extraction). -/
theorem exists_subseq_weakTendsto_pi
    (h : ∀ i (y : ℕ → β i) (M : ℝ), (∀ n, ‖y n‖ ≤ M) →
      ∃ (φ : ℕ → ℕ) (b : β i), StrictMono φ ∧ WeakTendsto (fun n => y (φ n)) b)
    (x : ℕ → ∀ i, β i) {M : ℝ} (hM : ∀ n, ‖x n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (a : ∀ i, β i), StrictMono φ ∧ WeakTendsto (fun n => x (φ n)) a := by
  classical
  have key : ∀ s : Finset ι, ∃ (φ : ℕ → ℕ) (a : ∀ i, β i), StrictMono φ ∧
      ∀ i ∈ s, WeakTendsto (fun n => x (φ n) i) (a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨id, x 0, strictMono_id, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert i s _ ih =>
      obtain ⟨φ₁, a₁, hφ₁, ha₁⟩ := ih
      obtain ⟨φ₂, b, hφ₂, hb⟩ := h i (fun n => x (φ₁ n) i) M fun n =>
        (norm_le_pi_norm (x (φ₁ n)) i).trans (hM _)
      refine ⟨φ₁ ∘ φ₂, Function.update a₁ i b, hφ₁.comp hφ₂, fun j hj => ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · simpa only [Function.update_self, Function.comp_apply] using hb
      · rw [Function.update_of_ne hji]
        exact weakTendsto_comp_tendsto_atTop (ha₁ j ((Finset.mem_insert.1 hj).resolve_left hji))
          hφ₂.tendsto_atTop
  obtain ⟨φ, a, hφ, ha⟩ := key Finset.univ
  exact ⟨φ, a, hφ, weakTendsto_pi_iff.2 fun i => ha i (Finset.mem_univ i)⟩

/-- **Finite `ℓᵖ` products**: if bounded sequences in each factor `β i` have weakly convergent
subsequences, so do bounded sequences in `PiLp p β` (`1 ≤ p`). -/
theorem exists_subseq_weakTendsto_piLp {p : ENNReal} [Fact (1 ≤ p)]
    (h : ∀ i (y : ℕ → β i) (M : ℝ), (∀ n, ‖y n‖ ≤ M) →
      ∃ (φ : ℕ → ℕ) (b : β i), StrictMono φ ∧ WeakTendsto (fun n => y (φ n)) b)
    (x : ℕ → PiLp p β) {M : ℝ} (hM : ∀ n, ‖x n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (a : PiLp p β), StrictMono φ ∧ WeakTendsto (fun n => x (φ n)) a :=
  exists_subseq_weakTendsto_of_retraction (PiLp.continuousLinearEquiv p ℝ β : _ →L[ℝ] _)
    ((PiLp.continuousLinearEquiv p ℝ β).symm : _ →L[ℝ] _)
    (fun y => (PiLp.continuousLinearEquiv p ℝ β).symm_apply_apply y)
    (fun y _ hM => exists_subseq_weakTendsto_pi h y hM) x hM

end Pi

end PDEResLib
