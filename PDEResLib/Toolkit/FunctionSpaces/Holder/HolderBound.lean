import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Holder
import PDEResLib.Toolkit.FunctionSpaces.Holder.LocalHolder

/-!
# Uniform Hölder bounds and difference quotients

The predicate `HolderBound α M f S` says that `f` is bounded by `M` and `α`-Hölder with the factor
`M` on the set `S`, that is, the norm of `f` in `C^{0,α}(S)` is at most `M`, up to a factor `2`.
It is meant for families of functions with a common bound, such as difference quotients.

## Main definitions

* `HolderBound α M f S`: the bound.
* `diffQuot h v f`: the **difference quotient** `(f(x + h v) − f(x)) / h`.

## Main results

* `HolderBound.add`, `HolderBound.neg`, `HolderBound.bilin`: sums and products.
* `HolderBound.inv`, `HolderBound.of_tendsto`: quotients and pointwise limits.
* `exists_holderBound_of_clm_apply`: operator-valued functions with bounds on every vector.
* `LocHolderOn.exists_holderBound`: locally Hölder functions are bounded in this sense on balls.
* `HolderBound.diffQuot`: difference quotients inherit the bound of the differential.
* `norm_diffQuot_sub_le`, `tendstoUniformlyOn_diffQuot`: convergence to the derivative.
-/

open Metric Set Filter
open scoped Topology

namespace PDEResLib

section Bound

variable {X F G H : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedAddCommGroup H] {α M N : ℝ} {f g : X → F} {S T : Set X}

/-- The function `f` is bounded by `M` and `α`-Hölder with the factor `M` on `S`. -/
structure HolderBound (α M : ℝ) (f : X → F) (S : Set X) : Prop where
  /-- The constant is nonnegative. -/
  nonneg : 0 ≤ M
  /-- The bound of the function. -/
  norm_le : ∀ x ∈ S, ‖f x‖ ≤ M
  /-- The bound of the increments. -/
  norm_sub_le : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ M * dist x y ^ α

/-- Smaller sets and larger constants. -/
theorem HolderBound.mono (h : HolderBound α M f S) (hTS : T ⊆ S) (hMN : M ≤ N) :
    HolderBound α N f T where
  nonneg := h.nonneg.trans hMN
  norm_le x hx := (h.norm_le x (hTS hx)).trans hMN
  norm_sub_le x hx y hy := (h.norm_sub_le x (hTS hx) y (hTS hy)).trans (by gcongr)

/-- The Hölder exponent can be lowered on sets of diameter at most one. -/
theorem HolderBound.of_exponent_le {β : ℝ} (h : HolderBound α M f S) (hβ : 0 ≤ β) (hβα : β ≤ α)
    (hS : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) : HolderBound β M f S where
  nonneg := h.nonneg
  norm_le := h.norm_le
  norm_sub_le x hx y hy := (h.norm_sub_le x hx y hy).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg (hS x hx y hy) hβ hβα) h.nonneg)

/-- Functions which agree on `S` have the same bounds. -/
theorem HolderBound.congr (h : HolderBound α M f S) (hfg : EqOn g f S) : HolderBound α M g S where
  nonneg := h.nonneg
  norm_le x hx := by rw [hfg hx]; exact h.norm_le x hx
  norm_sub_le x hx y hy := by rw [hfg hx, hfg hy]; exact h.norm_sub_le x hx y hy

/-- The bound of a sum. -/
theorem HolderBound.add (hf : HolderBound α M f S) (hg : HolderBound α N g S) :
    HolderBound α (M + N) (fun x ↦ f x + g x) S where
  nonneg := add_nonneg hf.nonneg hg.nonneg
  norm_le x hx := (norm_add_le _ _).trans (add_le_add (hf.norm_le x hx) (hg.norm_le x hx))
  norm_sub_le x hx y hy := by
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf.norm_sub_le x hx y hy) (hg.norm_sub_le x hx y hy))

/-- The bound of the opposite function. -/
theorem HolderBound.neg (hf : HolderBound α M f S) : HolderBound α M (fun x ↦ -f x) S where
  nonneg := hf.nonneg
  norm_le x hx := by rw [norm_neg]; exact hf.norm_le x hx
  norm_sub_le x hx y hy := by
    rw [neg_sub_neg, norm_sub_rev]
    exact hf.norm_sub_le x hx y hy

/-- The bound of a difference. -/
theorem HolderBound.sub (hf : HolderBound α M f S) (hg : HolderBound α N g S) :
    HolderBound α (M + N) (fun x ↦ f x - g x) S := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- The bound of the image under a continuous linear map. -/
theorem HolderBound.clm_comp [NormedSpace ℝ F] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    (hf : HolderBound α M f S) : HolderBound α (‖L‖ * M) (fun x ↦ L (f x)) S where
  nonneg := mul_nonneg (norm_nonneg _) hf.nonneg
  norm_le x hx := L.le_opNorm_of_le (hf.norm_le x hx)
  norm_sub_le x hx y hy := by
    rw [← map_sub, mul_assoc]
    exact L.le_opNorm_of_le (hf.norm_sub_le x hx y hy)

/-- The bound of a multiple. -/
theorem HolderBound.const_smul [NormedSpace ℝ F] {f : X → F} (hf : HolderBound α M f S) (c : ℝ) :
    HolderBound α (|c| * M) (fun x ↦ c • f x) S :=
  (hf.clm_comp (c • ContinuousLinearMap.id ℝ F)).mono Subset.rfl
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c)
      fun v ↦ (norm_smul c v).le) hf.nonneg)

/-- A Hölder bound in terms of Mathlib's predicate. -/
theorem HolderBound.holderOnWith {β : NNReal} (hf : HolderBound β M f S) :
    HolderOnWith M.toNNReal β f S := fun x hx y hy ↦ by
  rw [eDist_nnDist, eDist_nnDist, ← ENNReal.coe_rpow_of_nonneg _ β.coe_nonneg, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simpa [Real.coe_toNNReal _ hf.nonneg, dist_eq_norm] using hf.norm_sub_le x hx y hy

/-- The bound of a product by a continuous bilinear map. -/
theorem HolderBound.bilin [NormedSpace ℝ F] [NormedSpace ℝ G] [NormedSpace ℝ H]
    (B : F →L[ℝ] G →L[ℝ] H) {f : X → F} {g : X → G} (hf : HolderBound α M f S)
    (hg : HolderBound α N g S) : HolderBound α (2 * (‖B‖ * M * N)) (fun x ↦ B (f x) (g x)) S := by
  have hM := hf.nonneg
  have hN := hg.nonneg
  have h1 : ∀ {a b : ℝ} {v : F} {w : G}, ‖v‖ ≤ a → ‖w‖ ≤ b → ‖B v w‖ ≤ ‖B‖ * a * b :=
    fun hv hw ↦ B.le_of_opNorm₂_le_of_le le_rfl hv hw
  refine ⟨by positivity, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · refine (h1 (hf.norm_le x hx) (hg.norm_le x hx)).trans ?_
    have : 0 ≤ ‖B‖ * M * N := by positivity
    linarith
  · have h2 : B (f x) (g x) - B (f y) (g y) = B (f x) (g x - g y) + B (f x - f y) (g y) := by simp
    rw [h2]
    refine (norm_add_le _ _).trans ((add_le_add (h1 (hf.norm_le x hx) (hg.norm_sub_le x hx y hy))
      (h1 (hf.norm_sub_le x hx y hy) (hg.norm_le y hy))).trans_eq ?_)
    ring

/-- The bound of a product with respect to a bilinear map of norm at most `1`. -/
theorem HolderBound.bilin_of_opNorm_le_one [NormedSpace ℝ F] [NormedSpace ℝ G] [NormedSpace ℝ H]
    {B : F →L[ℝ] G →L[ℝ] H} (hB : ‖B‖ ≤ 1) {f : X → F} {g : X → G} (hf : HolderBound α M f S)
    (hg : HolderBound α N g S) : HolderBound α (2 * (M * N)) (fun x ↦ B (f x) (g x)) S := by
  have hM := hf.nonneg
  have hN := hg.nonneg
  refine (hf.bilin B hg).mono Subset.rfl ?_
  gcongr
  exact mul_le_of_le_one_left hM hB

/-- The bound of a constant function. -/
theorem holderBound_const (v : F) : HolderBound α ‖v‖ (fun _ : X ↦ v) S :=
  ⟨norm_nonneg _, fun _ _ ↦ le_rfl, fun x _ y _ ↦ by rw [sub_self, norm_zero]; positivity⟩

/-- The bound of a reciprocal. -/
theorem HolderBound.inv {f : X → ℝ} (hf : HolderBound α M f S) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x ∈ S, δ ≤ f x) : HolderBound α (δ⁻¹ + M / δ ^ 2) (fun x ↦ (f x)⁻¹) S := by
  have hM := hf.nonneg
  have h1 : ∀ x ∈ S, ‖(f x)⁻¹‖ ≤ δ⁻¹ := fun x hx ↦ by
    rw [norm_inv, Real.norm_of_nonneg (hδ.le.trans (h x hx))]
    exact inv_anti₀ hδ (h x hx)
  refine ⟨by positivity, fun x hx ↦ (h1 x hx).trans (le_add_of_nonneg_right (by positivity)),
    fun x hx y hy ↦ ?_⟩
  have hx0 := (hδ.trans_le (h x hx)).ne'
  have hy0 := (hδ.trans_le (h y hy)).ne'
  have h2 : (f x)⁻¹ - (f y)⁻¹ = (f x)⁻¹ * (f y)⁻¹ * (f y - f x) := by field_simp
  rw [h2, norm_mul, norm_mul, norm_sub_rev]
  calc ‖(f x)⁻¹‖ * ‖(f y)⁻¹‖ * ‖f x - f y‖ ≤ δ⁻¹ * δ⁻¹ * (M * dist x y ^ α) := by
        gcongr
        exacts [h1 x hx, h1 y hy, hf.norm_sub_le x hx y hy]
    _ = M / δ ^ 2 * dist x y ^ α := by field_simp
    _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left (by positivity)

/-- The bound of a pointwise limit. -/
theorem HolderBound.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {k : ι → X → F}
    (hk : ∀ i, HolderBound α M (k i) S) (hlim : ∀ x ∈ S, Tendsto (fun i ↦ k i x) l (𝓝 (f x))) :
    HolderBound α M f S := by
  obtain ⟨i⟩ : Nonempty ι := l.nonempty_of_neBot
  exact ⟨(hk i).nonneg, fun x hx ↦ le_of_tendsto (hlim x hx).norm
      (.of_forall fun i ↦ (hk i).norm_le x hx), fun x hx y hy ↦
    le_of_tendsto ((hlim x hx).sub (hlim y hy)).norm
      (.of_forall fun i ↦ (hk i).norm_sub_le x hx y hy)⟩

/-- The bound of a finite sum. -/
theorem HolderBound.sum {ι : Type*} (s : Finset ι) {k : ι → X → F} {N : ι → ℝ}
    (h : ∀ i ∈ s, HolderBound α (N i) (k i) S) :
    HolderBound α (∑ i ∈ s, N i) (fun x ↦ ∑ i ∈ s, k i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using holderBound_const (X := X) (S := S) (α := α) (0 : F)
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- A function with values in the continuous linear maps on a space of finite dimension has a Hölder
bound if its values at every vector have one. -/
theorem exists_holderBound_of_clm_apply [NormedSpace ℝ F] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {L : X → G →L[ℝ] F}
    (h : ∀ v, ∃ N, HolderBound α N (fun x ↦ L x v) S) : ∃ N, HolderBound α N L S := by
  obtain ⟨n, v, T, hT⟩ := exists_clm_eq_sum_apply G F
  choose N hN using h
  exact ⟨_, (HolderBound.sum Finset.univ fun i _ ↦ (hN (v i)).clm_comp (T i)).congr
    fun x _ ↦ hT (L x)⟩

/-- A locally Hölder function has a uniform Hölder bound on small balls. -/
theorem LocHolderOn.exists_holderBound {U : Set X} (h : LocHolderOn α f U) (hα : 0 < α) {x : X}
    (hx : x ∈ U) : ∃ r, 0 < r ∧ ∃ M, HolderBound α M f (ball x r) := by
  obtain ⟨C, hC0, N, hN, hC⟩ := h x hx
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1
    (inter_mem hN ((h.continuousAt hα hx).norm.eventually_le_const (lt_add_one _)))
  refine ⟨r, hr, max C (‖f x‖ + 1), ⟨by positivity, fun y hy ↦ (hrN hy).2.trans (le_max_right _ _),
    fun y hy z hz ↦ (hC y (hrN hy).1 z (hrN hz).1).trans ?_⟩⟩
  gcongr
  exact le_max_left _ _

/-- A locally Hölder function has a uniform Hölder bound on all sufficiently small balls. -/
theorem LocHolderOn.eventually_holderBound {U : Set X} (h : LocHolderOn α f U) (hα : 0 < α) {x : X}
    (hx : x ∈ U) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ M, HolderBound α M f (ball x r) := by
  obtain ⟨r, hr, M, hM⟩ := h.exists_holderBound hα hx
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  exact ⟨M, hM.mono (ball_subset_ball hs.2.le) le_rfl⟩

/-- A Hölder bound on an open set gives a locally Hölder function. -/
theorem HolderBound.locHolderOn (h : HolderBound α M f S) (hS : IsOpen S) : LocHolderOn α f S :=
  fun _ hx ↦ ⟨M, h.nonneg, S, hS.mem_nhds hx, h.norm_sub_le⟩

end Bound

section DifferenceQuotients

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {α M h : ℝ} {f : E → F} {v : E} {S T : Set E}

/-- The **difference quotient** `(f(x + h v) − f(x)) / h`. -/
noncomputable def diffQuot (h : ℝ) (v : E) (f : E → F) (x : E) : F := h⁻¹ • (f (x + h • v) - f x)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The bound of a translate. -/
theorem HolderBound.comp_add (hf : HolderBound α M f S) (w : E) (hT : ∀ x ∈ T, x + w ∈ S) :
    HolderBound α M (fun x ↦ f (x + w)) T where
  nonneg := hf.nonneg
  norm_le x hx := hf.norm_le _ (hT x hx)
  norm_sub_le x hx y hy := by simpa using hf.norm_sub_le _ (hT x hx) _ (hT y hy)

/-- The mean value inequality for difference quotients of a function minus a linear map along a
segment. -/
theorem norm_diffQuot_le_of_segment {k : E → F} {x : E} {C : ℝ} (hh : h ≠ 0)
    (hk : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ k (x + t • h • v))
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ k (x + t • h • v) v‖ ≤ C) : ‖diffQuot h v k x‖ ≤ C := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ ↦ k (x + t • h • v))
      (fderiv ℝ k (x + t • h • v) (h • v)) (Icc 0 1) t := fun t ht ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ x + t • h • v) (h • v) t := by
      simpa using ((hasDerivAt_id t).smul_const (h • v)).const_add x
    exact ((hk t ht).hasFDerivAt.comp_hasDerivAt t h2).hasDerivWithinAt
  have h3 := norm_image_sub_le_of_norm_deriv_le_segment_01' h1 (C := |h| * C) fun t ht ↦ by
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    gcongr
    exact hC t (Ico_subset_Icc_self ht)
  simp only [one_smul, zero_smul, add_zero] at h3
  rw [diffQuot, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.2 hh)]
  exact h3

/-- The difference quotient is at most `C ‖v‖` if the differential is at most `C` on the
segment. -/
theorem norm_diffQuot_le_mul_norm_of_segment {k : E → F} {k' : ℝ → E →L[ℝ] F} {x : E} {C : ℝ}
    (hh : h ≠ 0) (hk : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt k (k' t) (x + t • h • v))
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖k' t‖ ≤ C) : ‖diffQuot h v k x‖ ≤ C * ‖v‖ :=
  norm_diffQuot_le_of_segment hh (fun t ht ↦ (hk t ht).differentiableAt) fun t ht ↦ by
    rw [(hk t ht).fderiv]
    exact (k' t).le_of_opNorm_le (hC t ht) v

/-- **Difference quotients inherit the Hölder bound of the differential.** -/
theorem HolderBound.diffQuot (hh : h ≠ 0) (hd : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hf : HolderBound α M (fderiv ℝ f) S)
    (hT : ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h • v ∈ S) :
    HolderBound α (M * ‖v‖) (diffQuot h v f) T := by
  have hM := hf.nonneg
  refine ⟨by positivity, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · exact norm_diffQuot_le_mul_norm_of_segment hh (fun t ht ↦ (hd _ (hT x hx t ht)).hasFDerivAt)
      fun t ht ↦ hf.norm_le _ (hT x hx t ht)
  · have h1 : PDEResLib.diffQuot h v f x - PDEResLib.diffQuot h v f y =
        PDEResLib.diffQuot h v (fun z ↦ f (z + x) - f (z + y)) 0 := by
      simp only [PDEResLib.diffQuot, ← smul_sub, zero_add, add_comm (h • v)]
      congr 1
      abel
    have h2 : ∀ z ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun w ↦ f (w + z))
        (fderiv ℝ f (z + t • h • v)) (0 + t • h • v) := fun z hz t ht ↦ by
      have h3 := (hd _ (hT z hz t ht)).hasFDerivAt
      rw [show z + t • h • v = 0 + t • h • v + z by abel] at h3 ⊢
      exact (hasFDerivAt_comp_add_right z).2 h3
    rw [h1, mul_right_comm]
    refine norm_diffQuot_le_mul_norm_of_segment hh
      (fun t ht ↦ (h2 x hx t ht).sub (h2 y hy t ht)) fun t ht ↦ ?_
    simpa only [dist_add_right] using hf.norm_sub_le _ (hT x hx t ht) _ (hT y hy t ht)

/-- **The error of the difference quotient**, by the Hölder bound of the differential. -/
theorem norm_diffQuot_sub_le (hα : 0 ≤ α) (hh : h ≠ 0) (hd : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hf : HolderBound α M (fderiv ℝ f) S) {x : E}
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, x + t • h • v ∈ S) :
    ‖diffQuot h v f x - fderiv ℝ f x v‖ ≤ M * (|h| * ‖v‖) ^ α * ‖v‖ := by
  have hM := hf.nonneg
  set L := fderiv ℝ f x with hL
  have h1 : diffQuot h v f x - L v = diffQuot h v (fun z ↦ f z - L z) x := by
    simp only [diffQuot, map_add, map_smul, smul_sub, smul_add, inv_smul_smul₀ hh]
    abel
  rw [h1]
  refine norm_diffQuot_le_mul_norm_of_segment hh
    (fun t ht ↦ (hd _ (hx t ht)).hasFDerivAt.sub L.hasFDerivAt) fun t ht ↦ ?_
  have h2 : dist (x + t • h • v) x ≤ |h| * ‖v‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
      Real.norm_eq_abs]
    exact mul_le_of_le_one_left (by positivity) ht.2
  refine (hf.norm_sub_le _ (hx t ht) _ (by simpa using hx 0 (by simp))).trans ?_
  gcongr

/-- Difference quotients converge uniformly to the directional derivative. -/
theorem tendstoUniformlyOn_diffQuot (hα : 0 < α) (hd : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hf : HolderBound α M (fderiv ℝ f) S) {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0)
    (ha0 : Tendsto a atTop (𝓝 0)) (hT : ∀ n, ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, x + t • a n • v ∈ S) :
    TendstoUniformlyOn (fun n ↦ diffQuot (a n) v f) (fun x ↦ fderiv ℝ f x v) atTop T := by
  have h1 : Tendsto (fun n ↦ M * (|a n| * ‖v‖) ^ α * ‖v‖) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n ↦ |a n| * ‖v‖) atTop (𝓝 0) := by
      simpa using ha0.abs.mul_const ‖v‖
    simpa using ((h2.rpow_const_nhds_zero hα).const_mul M).mul_const ‖v‖
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [h1.eventually_lt_const hε] with n hn x hx
  rw [dist_comm, dist_eq_norm]
  exact (norm_diffQuot_sub_le hα.le (ha n) hd hf (hT n x hx)).trans_lt hn

/-- The differential of a difference quotient is the difference quotient of the differential. -/
theorem fderiv_diffQuot {x : E} (h1 : DifferentiableAt ℝ f (x + h • v))
    (h2 : DifferentiableAt ℝ f x) :
    fderiv ℝ (diffQuot h v f) x = diffQuot h v (fderiv ℝ f) x := by
  have h3 : HasFDerivAt (fun y ↦ f (y + h • v)) (fderiv ℝ f (x + h • v)) x :=
    (hasFDerivAt_comp_add_right (h • v)).2 h1.hasFDerivAt
  exact ((h3.sub h2.hasFDerivAt).const_smul h⁻¹).fderiv

/-- Difference quotients of `C^n` functions are `C^n`. -/
theorem contDiffOn_diffQuot {n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f S) (hTS : T ⊆ S)
    (hT : ∀ x ∈ T, x + h • v ∈ S) : ContDiffOn ℝ n (diffQuot h v f) T :=
  ((hf.comp (contDiff_id.add contDiff_const).contDiffOn hT).sub (hf.mono hTS)).const_smul h⁻¹

end DifferenceQuotients

end PDEResLib
