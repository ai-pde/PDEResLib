import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderBound

/-!
# Patching and composition of uniform Hölder bounds

Hölder bounds near every point of a compact set give a Hölder bound on the whole set, with a
constant which depends on the neighborhoods and on the local constants only. In particular, locally
Hölder functions have a Hölder bound on bounded sets of proper spaces.

## Main results

* `HolderBound.comp_of_lipschitz`: composition with Lipschitz maps.
* `holderBound_of_norm_fderiv_le`: functions with a bounded differential on convex sets.
* `holderBound_of_local`: a uniform bound for the increments at small distances is enough.
* `exists_holderBound_of_cover`: patching, with uniform constants.
* `LocHolderOn.exists_holderBound_of_isBounded`: locally Hölder functions on bounded sets.
-/

open Metric Set Filter Bornology
open scoped Topology

namespace PDEResLib

variable {X Y F : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [NormedAddCommGroup F]
  {α M : ℝ} {f : X → F} {S T : Set X}

/-- Functions with a Hölder bound are continuous. -/
theorem HolderBound.continuousOn (hf : HolderBound α M f S) (hα : 0 < α) : ContinuousOn f S := by
  lift α to NNReal using hα.le
  exact hf.holderOnWith.continuousOn (by exact_mod_cast hα)

/-- **From small distances to all distances.** A bounded function with a Hölder bound for the
increments at distances less than `ρ` has a Hölder bound. -/
theorem holderBound_of_local {ρ A : ℝ} (hρ : 0 < ρ) (hα : 0 < α) (hA : 0 ≤ A)
    (h0 : ∀ x ∈ S, ‖f x‖ ≤ A)
    (h1 : ∀ x ∈ S, ∀ y ∈ S, dist x y < ρ → ‖f x - f y‖ ≤ A * dist x y ^ α) :
    HolderBound α ((1 + 2 * (ρ ^ α)⁻¹) * A) f S := by
  have h2 : 0 ≤ 2 * (ρ ^ α)⁻¹ := by positivity
  have h3 : 1 ≤ 1 + 2 * (ρ ^ α)⁻¹ := by linarith
  refine ⟨by positivity, fun x hx ↦ (h0 x hx).trans (le_mul_of_one_le_left hA h3),
    fun x hx y hy ↦ ?_⟩
  rcases lt_or_ge (dist x y) ρ with h | h
  · refine (h1 x hx y hy h).trans ?_
    gcongr
    exact le_mul_of_one_le_left hA h3
  · have h4 : 1 ≤ (ρ ^ α)⁻¹ * dist x y ^ α := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]
      gcongr
    have h5 : 0 ≤ A * dist x y ^ α := by positivity
    calc ‖f x - f y‖ ≤ 2 * A * 1 := by linarith [norm_sub_le (f x) (f y), h0 x hx, h0 y hy]
      _ ≤ 2 * A * ((ρ ^ α)⁻¹ * dist x y ^ α) := by gcongr
      _ ≤ _ := by linarith

/-- The bound of the composition with a Lipschitz map. -/
theorem HolderBound.comp_of_lipschitz (hf : HolderBound α M f S) (hα : 0 ≤ α) {k : Y → X}
    {T : Set Y} (hk : MapsTo k T S) {L : ℝ} (hL : 0 ≤ L)
    (hkL : ∀ x ∈ T, ∀ y ∈ T, dist (k x) (k y) ≤ L * dist x y) :
    HolderBound α ((1 + L ^ α) * M) (fun x ↦ f (k x)) T := by
  have hM := hf.nonneg
  have hLα : 0 ≤ L ^ α := by positivity
  refine ⟨by positivity, fun x hx ↦ (hf.norm_le _ (hk hx)).trans ?_, fun x hx y hy ↦
    (hf.norm_sub_le _ (hk hx) _ (hk hy)).trans ?_⟩
  · exact le_mul_of_one_le_left hM (le_add_of_nonneg_right hLα)
  · calc M * dist (k x) (k y) ^ α ≤ M * (L * dist x y) ^ α := by
          gcongr
          exact hkL x hx y hy
      _ = L ^ α * M * dist x y ^ α := by
          rw [Real.mul_rpow hL dist_nonneg]
          ring
      _ ≤ _ := by
          gcongr
          linarith

/-- The bound of a multiple. -/
theorem HolderBound.const_smul [NormedSpace ℝ F] {f : X → F} (hf : HolderBound α M f S) (c : ℝ) :
    HolderBound α (|c| * M) (fun x ↦ c • f x) S := by
  have hM := hf.nonneg
  refine ⟨by positivity, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    gcongr
    exact hf.norm_le x hx
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    gcongr
    exact hf.norm_sub_le x hx y hy

/-- Bounds on a set are bounds of the restriction. -/
theorem holderBound_restrict_iff {f : X → F} :
    HolderBound α M (fun x : S ↦ f x) univ ↔ HolderBound α M f S :=
  ⟨fun h ↦ ⟨h.nonneg, fun x hx ↦ h.norm_le ⟨x, hx⟩ (mem_univ _), fun x hx y hy ↦
      h.norm_sub_le ⟨x, hx⟩ (mem_univ _) ⟨y, hy⟩ (mem_univ _)⟩,
    fun h ↦ ⟨h.nonneg, fun x _ ↦ h.norm_le x x.2, fun x _ y _ ↦ h.norm_sub_le x x.2 y y.2⟩⟩

/-- The bound of the values of an operator-valued function at a vector. -/
theorem HolderBound.clm_apply_const {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace ℝ F] {P : X → G →L[ℝ] F} (hP : HolderBound α M P S) (v : G) :
    HolderBound α (M * ‖v‖) (fun x ↦ P x v) S := by
  have hM := hP.nonneg
  refine ⟨by positivity, fun x hx ↦ (P x).le_of_opNorm_le (hP.norm_le x hx) v,
    fun x hx y hy ↦ ?_⟩
  exact ((P x - P y).le_of_opNorm_le (hP.norm_sub_le x hx y hy) v).trans_eq (by ring)

/-- The bound of the values of an operator-valued function along a function. -/
theorem HolderBound.clm_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace ℝ F] {P : X → G →L[ℝ] F} {k : X → G} {N : ℝ} (hP : HolderBound α M P S)
    (hk : HolderBound α N k S) : HolderBound α (2 * (M * N)) (fun x ↦ P x (k x)) S := by
  have hM := hP.nonneg
  have hN := hk.nonneg
  refine ⟨by positivity, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have h1 := (P x).le_of_opNorm_le_of_le (hP.norm_le x hx) (hk.norm_le x hx)
    have : 0 ≤ M * N := by positivity
    linarith
  · have h1 : P x (k x) - P y (k y) = P x (k x - k y) + (P x - P y) (k y) := by simp
    rw [h1]
    refine (norm_add_le _ _).trans ((add_le_add
      ((P x).le_of_opNorm_le_of_le (hP.norm_le x hx) (hk.norm_sub_le x hx y hy))
      ((P x - P y).le_of_opNorm_le_of_le (hP.norm_sub_le x hx y hy)
        (hk.norm_le y hy))).trans_eq ?_)
    ring

/-- The Hölder bound on a convex set of diameter at most `D` of a function with a bounded
differential. -/
theorem holderBound_of_norm_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℝ F] {f : E → F} {S : Set E} (hS : Convex ℝ S) {D : ℝ} (hD : 0 ≤ D)
    (hSD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (hα : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ f x) (h0 : ∀ x ∈ S, ‖f x‖ ≤ M)
    (h1 : ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ M) : HolderBound α ((1 + D ^ (1 - α)) * M) f S := by
  have hDα : 0 ≤ D ^ (1 - α) := by positivity
  refine ⟨by positivity, fun x hx ↦ (h0 x hx).trans ?_, fun x hx y hy ↦ ?_⟩
  · exact le_mul_of_one_le_left hM (le_add_of_nonneg_right hDα)
  · have h2 := hS.norm_image_sub_le_of_norm_fderiv_le hd h1 hy hx
    rw [← dist_eq_norm x y] at h2
    refine h2.trans ?_
    have h3 : dist x y = dist x y ^ (1 - α) * dist x y ^ α := by
      rw [← Real.rpow_add_of_nonneg dist_nonneg (by linarith) hα.le, sub_add_cancel,
        Real.rpow_one]
    calc M * dist x y = M * (dist x y ^ (1 - α) * dist x y ^ α) := by rw [← h3]
      _ ≤ M * (D ^ (1 - α) * dist x y ^ α) := by
          have := hSD x hx y hy
          have h4 : 0 ≤ 1 - α := by linarith
          gcongr
      _ = D ^ (1 - α) * M * dist x y ^ α := by ring
      _ ≤ _ := by
          gcongr
          linarith

/-- **Patching of Hölder bounds.** Let `V x` be neighborhoods of the points `x` of a compact set
`K`. If `f` has the bounds `C x * N` on `V x ∩ S`, `S ⊆ K`, then `f` has the bound `C₀ * N` on `S`,
where `C₀` does not depend on `f` and `N`. -/
theorem exists_holderBound_of_cover {K : Set X} (hK : IsCompact K) (hSK : S ⊆ K) (hα : 0 ≤ α)
    {V : X → Set X} (hV : ∀ x ∈ K, V x ∈ 𝓝 x) (C : X → ℝ) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ (f : X → F) (N : ℝ), 0 ≤ N →
      (∀ x ∈ K, HolderBound α (C x * N) f (V x ∩ S)) → HolderBound α (C₀ * N) f S := by
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun x ↦ interior (V x))
    fun x hx ↦ interior_mem_nhds.2 (hV x hx)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (c := fun x : t ↦ interior (V x)) hK
    (fun x ↦ isOpen_interior) (ht.trans (iUnion₂_subset fun i hi ↦
      subset_iUnion (fun x : t ↦ interior (V x)) ⟨i, hi⟩))
  set C₁ := ∑ x ∈ t, |C x| with hC₁
  have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg fun x _ ↦ abs_nonneg _
  have hle : ∀ x ∈ t, C x ≤ C₁ := fun x hx ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun x ↦ |C x|) (fun x _ ↦ abs_nonneg _) hx)
  refine ⟨C₁ * (1 + 2 * (1 / δ) ^ α), by positivity, fun f N hN h ↦ ?_⟩
  have hloc : ∀ x ∈ S, ∃ i ∈ t, ball x δ ⊆ V i := fun x hx ↦ by
    obtain ⟨i, hi⟩ := hleb x (hSK hx)
    exact ⟨i, i.2, hi.trans interior_subset⟩
  have h0 : ∀ x ∈ S, ‖f x‖ ≤ C₁ * N := fun x hx ↦ by
    obtain ⟨i, hi, hiV⟩ := hloc x hx
    exact ((h i (htK i hi)).norm_le x ⟨hiV (mem_ball_self hδ), hx⟩).trans
      (mul_le_mul_of_nonneg_right (hle i hi) hN)
  have hδα : 0 ≤ (1 / δ) ^ α := by positivity
  have h2 : C₁ * N ≤ C₁ * (1 + 2 * (1 / δ) ^ α) * N := by
    gcongr
    exact le_mul_of_one_le_right hC₁0 (by linarith)
  refine ⟨by positivity, fun x hx ↦ (h0 x hx).trans h2, fun x hx y hy ↦ ?_⟩
  rcases lt_or_ge (dist x y) δ with hxy | hxy
  · obtain ⟨i, hi, hiV⟩ := hloc x hx
    refine ((h i (htK i hi)).norm_sub_le x ⟨hiV (mem_ball_self hδ), hx⟩ y
      ⟨hiV (by rwa [mem_ball, dist_comm]), hy⟩).trans ?_
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (hle i hi) hN).trans h2)
      (by positivity)
  · have h3 : 1 ≤ (1 / δ) ^ α * dist x y ^ α := by
      rw [← Real.mul_rpow (by positivity) dist_nonneg]
      refine Real.one_le_rpow ?_ hα
      rw [one_div_mul_eq_div]
      exact (one_le_div hδ).2 hxy
    calc ‖f x - f y‖ ≤ C₁ * N + C₁ * N := (norm_sub_le _ _).trans (add_le_add (h0 x hx) (h0 y hy))
      _ = 2 * (C₁ * N) * 1 := by ring
      _ ≤ 2 * (C₁ * N) * ((1 / δ) ^ α * dist x y ^ α) := by gcongr
      _ = C₁ * (2 * (1 / δ) ^ α) * N * dist x y ^ α := by ring
      _ ≤ _ := by
          gcongr
          linarith

/-- Locally Hölder functions have a Hölder bound on compact subsets. -/
theorem LocHolderOn.exists_holderBound_of_isCompact {U K : Set X} (h : LocHolderOn α f U)
    (hα : 0 < α) (hK : IsCompact K) (hKU : K ⊆ U) : ∃ M, HolderBound α M f K := by
  choose! r hr M hM using fun x (hx : x ∈ K) ↦ h.exists_holderBound hα (hKU hx)
  obtain ⟨C₀, -, hC₀⟩ := exists_holderBound_of_cover (F := F) hK Subset.rfl hα.le
    (fun x hx ↦ ball_mem_nhds x (hr x hx)) M
  exact ⟨_, hC₀ f 1 zero_le_one fun x hx ↦ (hM x hx).mono inter_subset_left (mul_one _).ge⟩

/-- Locally Hölder functions on a proper space have a Hölder bound on bounded sets. -/
theorem LocHolderOn.exists_holderBound_of_isBounded [ProperSpace X] (h : LocHolderOn α f univ)
    (hα : 0 < α) (hS : IsBounded S) : ∃ M, HolderBound α M f S := by
  obtain ⟨M, hM⟩ := h.exists_holderBound_of_isCompact hα hS.isCompact_closure (subset_univ _)
  exact ⟨M, hM.mono subset_closure le_rfl⟩

end PDEResLib
