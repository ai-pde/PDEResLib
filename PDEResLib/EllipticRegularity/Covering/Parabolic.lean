import PDEResLib.EllipticRegularity.Covering.Euclidean

/-!
# The parabolic dyadic system

`parabolicUnitCube d`: the parabolic dyadic cylinders `(−(j+1) 4⁻ᵏ, −j 4⁻ᵏ] × ∏ [mᵢ 2⁻ᵏ, (mᵢ+1) 2⁻ᵏ)`
of `(−1, 0] × [0, 1)ᵈ ⊆ ℝ × ℝᵈ` (time side the square of the space side), a `DyadicSystem` for
Lebesgue measure.

## Proof outline

* A point `(t, y)` lies in the cylinder of generation `k` with index `(j, m)` iff
  `j = ⌊−t 4ᵏ⌋` and `mᵢ = ⌊yᵢ 2ᵏ⌋` (`mem_parabolicDyadicCube_iff`); nesting, disjointness and
  covering follow from `⌊a / n⌋ = ⌊a⌋ / n`.
* Density (`ae_exists_density_gt_of_partition`) holds for any sequence of countable measurable
  partitions with mesh `→ 0` of a bounded set, for an inner regular measure: if `E` has density
  `≤ δ < 1` in all cells through every point of a compact `K ⊆ E`, then
  `μ K ≤ δ μ (cthickening ρₖ K) → δ μ K`, so `μ K = 0`.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace EllipticRegularity

/-- The parabolic dyadic cylinder `(−(j+1) 4⁻ᵏ, −j 4⁻ᵏ] × ∏ [mᵢ 2⁻ᵏ, (mᵢ + 1) 2⁻ᵏ)`. -/
def parabolicDyadicCube {d : ℕ} (k : ℕ) (j : ℤ) (m : Fin d → ℤ) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  Set.Ioc (-((j : ℝ) + 1) / 4 ^ k) (-(j : ℝ) / 4 ^ k) ×ˢ dyadicCube k m

/-! ### Lebesgue differentiation along partitions of vanishing mesh -/

section Density

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {top : Set X}
  {C : ℕ → Set (Set X)}

/-- If `E ⊇ K` has relative measure `≤ c` in every cell of a partition `P` of `top ⊇ K` meeting `K`, then
`μ K ≤ c μ (cthickening ρ K)`, `ρ` bounding the diameters of the cells. -/
theorem measure_le_mul_measure_cthickening {P : Set (Set X)} (hcount : (P).Countable)
    (hmeas : ∀ Q ∈ P, MeasurableSet Q) (hdisj : (P).PairwiseDisjoint id)
    (hcover : top ⊆ ⋃₀ P) {ρ : ℝ} (hdiam : ∀ Q ∈ P, ∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ ρ)
    {E K : Set X} {c : ENNReal} (hKE : K ⊆ E) (hKtop : K ⊆ top)
    (hK : ∀ x ∈ K, ∀ Q ∈ P, x ∈ Q → μ (E ∩ Q) ≤ c * μ Q) :
    μ K ≤ c * μ (Metric.cthickening ρ K) := by
  set S := {Q | Q ∈ P ∧ (K ∩ Q).Nonempty}
  have hS : S ⊆ P := fun Q hQ => hQ.1
  calc μ K ≤ μ (⋃ Q ∈ S, K ∩ Q) := by
        refine measure_mono fun x hx => ?_
        obtain ⟨Q, hQ, hxQ⟩ := hcover (hKtop hx)
        exact Set.mem_biUnion ⟨hQ, x, hx, hxQ⟩ ⟨hx, hxQ⟩
    _ ≤ ∑' Q : S, μ (K ∩ Q) := measure_biUnion_le μ (hcount.mono hS) _
    _ ≤ ∑' Q : S, c * μ Q := by
        refine ENNReal.tsum_le_tsum fun Q => ?_
        obtain ⟨hQ, x, hxK, hxQ⟩ := Q.2
        exact (measure_mono (Set.inter_subset_inter_left _ hKE)).trans (hK x hxK _ hQ hxQ)
    _ = c * μ (⋃ Q ∈ S, Q) := by
        rw [ENNReal.tsum_mul_left]
        exact congrArg _ (measure_biUnion (f := id) (hcount.mono hS) (hdisj.subset hS)
          fun Q hQ => hmeas Q hQ.1).symm
    _ ≤ c * μ (Metric.cthickening ρ K) := by
        gcongr
        simp only [Set.iUnion_subset_iff]
        rintro Q ⟨hQ, x, hxK, hxQ⟩ y hy
        exact Metric.mem_cthickening_of_dist_le y x ρ K hxK (hdiam Q hQ y hy x hxQ)

/-- A set of finite measure `a ≤ c a` with `c < 1` is null. -/
theorem ennreal_eq_zero_of_le_mul_of_lt_one {a c : ENNReal} (ha : a ≠ ⊤) (hc : c < 1)
    (h : a ≤ c * a) : a = 0 := by
  by_contra h0
  have := ENNReal.mul_lt_mul_right h0 ha hc
  rw [mul_one, mul_comm] at this
  exact (h.trans_lt this).false

variable [ProperSpace X] [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]
  [μ.InnerRegularCompactLTTop]

/-- Fixed-ratio form of `ae_exists_density_gt_of_partition`. -/
theorem ae_exists_density_gt_of_partition_of_lt_one (htop : Bornology.IsBounded top)
    (hcount : ∀ k, (C k).Countable) (hmeas : ∀ k, ∀ Q ∈ C k, MeasurableSet Q)
    (hdisj : ∀ k, (C k).PairwiseDisjoint id) (hcover : ∀ k, top ⊆ ⋃₀ C k) {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop (𝓝 0)) (hdiam : ∀ k, ∀ Q ∈ C k, ∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ ρ k)
    {E : Set X} (hE : MeasurableSet E) (hEtop : E ⊆ top) {c : ENNReal} (hc : c < 1) :
    ∀ᵐ x ∂μ.restrict E, ∃ k, ∃ Q ∈ C k, x ∈ Q ∧ c * μ Q < μ (E ∩ Q) := by
  set B := {x | x ∈ E ∧ ∀ k, ∀ Q ∈ C k, x ∈ Q → μ (E ∩ Q) ≤ c * μ Q}
  have hBm : MeasurableSet B := by
    have : B = E ∩ ⋂ k, ⋂ Q ∈ C k, {x | x ∈ Q → μ (E ∩ Q) ≤ c * μ Q} := by
      ext x; simp [B]
    rw [this]
    refine hE.inter (.iInter fun k => .biInter (hcount k) fun Q hQ => ?_)
    by_cases h : μ (E ∩ Q) ≤ c * μ Q
    · simp [h]
    · have : {x | x ∈ Q → μ (E ∩ Q) ≤ c * μ Q} = Qᶜ := by ext; simp [h]
      exact this ▸ (hmeas k Q hQ).compl
  have hB : μ B = 0 := by
    by_contra h0
    have hBtop : B ⊆ top := by
      intro x hx
      exact hEtop hx.1
    obtain ⟨K, hKB, hK, hKpos⟩ := hBm.exists_lt_isCompact_of_ne_top
      (htop.subset hBtop).measure_lt_top.ne (pos_iff_ne_zero.2 h0)
    have hKE : K ⊆ E := fun x hx => (hKB hx).1
    have hlim := ENNReal.Tendsto.const_mul
      ((tendsto_measure_cthickening_of_isCompact (μ := μ) hK).comp hρ) (Or.inr hc.ne_top)
    have hle : μ K ≤ c * μ K := ge_of_tendsto' hlim fun k =>
      measure_le_mul_measure_cthickening (P := C k) (hcount k) (hmeas k) (hdisj k)
        (hcover k) (hdiam k) hKE (hKE.trans hEtop) fun x hx => (hKB hx).2 k
    exact hKpos.ne' (ennreal_eq_zero_of_le_mul_of_lt_one hK.measure_lt_top.ne hc hle)
  rw [ae_restrict_iff' hE]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB] with x hx hxE
  by_contra hcon
  push Not at hcon
  exact hx ⟨hxE, hcon⟩

/-- **Lebesgue differentiation along partitions.** Let `C k` be countable partitions of a bounded
set into measurable cells of diameter `≤ ρ k → 0`. Then almost every point of a measurable
`E ⊆ top` lies in cells in which `E` has relative measure arbitrarily close to `1`. -/
theorem ae_exists_density_gt_of_partition (htop : Bornology.IsBounded top)
    (hcount : ∀ k, (C k).Countable) (hmeas : ∀ k, ∀ Q ∈ C k, MeasurableSet Q)
    (hdisj : ∀ k, (C k).PairwiseDisjoint id) (hcover : ∀ k, top ⊆ ⋃₀ C k) {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop (𝓝 0)) (hdiam : ∀ k, ∀ Q ∈ C k, ∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ ρ k)
    {E : Set X} (hE : MeasurableSet E) (hEtop : E ⊆ top) :
    ∀ᵐ x ∂μ.restrict E, ∀ δ : ℝ, δ < 1 →
      ∃ k, ∃ Q ∈ C k, x ∈ Q ∧ ENNReal.ofReal δ * μ Q < μ (E ∩ Q) := by
  have h := fun n : ℕ => ae_exists_density_gt_of_partition_of_lt_one (μ := μ) htop hcount hmeas hdisj
    hcover hρ hdiam hE hEtop (c := ENNReal.ofReal (1 - 1 / (n + 1)))
    (ENNReal.ofReal_lt_one.2 (by have : (0 : ℝ) < 1 / (n + 1) := by positivity
                                 linarith))
  filter_upwards [ae_all_iff.2 h] with x hx δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hδ)
  obtain ⟨k, Q, hQ, hxQ, hlt⟩ := hx n
  refine ⟨k, Q, hQ, hxQ, lt_of_le_of_lt ?_ hlt⟩
  gcongr ?_ * _
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Density

/-! ### Combinatorics of the parabolic cylinders -/

section Cubes

variable {d : ℕ}

/-- `t ∈ (−(j+1)/c, −j/c]` iff `⌊−t c⌋ = j`. -/
theorem mem_Ioc_neg_div_iff {c t : ℝ} (hc : 0 < c) (j : ℤ) :
    t ∈ Set.Ioc (-((j : ℝ) + 1) / c) (-(j : ℝ) / c) ↔ ⌊-t * c⌋ = j := by
  rw [Set.mem_Ioc, Int.floor_eq_iff, div_lt_iff₀ hc, le_div_iff₀ hc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- `y ∈ [m/c, (m+1)/c)` iff `⌊y c⌋ = m`. -/
theorem mem_Ico_div_iff {c y : ℝ} (hc : 0 < c) (m : ℤ) :
    y ∈ Set.Ico ((m : ℝ) / c) (((m : ℝ) + 1) / c) ↔ ⌊y * c⌋ = m := by
  rw [Set.mem_Ico, Int.floor_eq_iff, div_le_iff₀ hc, lt_div_iff₀ hc]

/-- A point lies in the cylinder of index `(k, j, m)` iff `j = ⌊−t 4ᵏ⌋` and `mᵢ = ⌊yᵢ 2ᵏ⌋`. -/
theorem mem_parabolicDyadicCube_iff {k : ℕ} {j : ℤ} {m : Fin d → ℤ}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} :
    p ∈ parabolicDyadicCube k j m ↔ ⌊-p.1 * 4 ^ k⌋ = j ∧ ∀ i, ⌊p.2 i * 2 ^ k⌋ = m i := by
  simp only [parabolicDyadicCube, Set.mem_prod, dyadicCube, dyadicInterval, Set.mem_setOf_eq,
    mem_Ioc_neg_div_iff (by positivity : (0 : ℝ) < 4 ^ k),
    mem_Ico_div_iff (by positivity : (0 : ℝ) < 2 ^ k)]

/-- Cylinders of one generation sharing a point have the same index. -/
theorem index_eq_of_mem {k : ℕ} {j j' : ℤ} {m m' : Fin d → ℤ} {p : ℝ × EuclideanSpace ℝ (Fin d)}
    (h : p ∈ parabolicDyadicCube k j m) (h' : p ∈ parabolicDyadicCube k j' m') :
    j = j' ∧ m = m' := by
  rw [mem_parabolicDyadicCube_iff] at h h'
  exact ⟨h.1.symm.trans h'.1, funext fun i => (h.2 i).symm.trans (h'.2 i)⟩

/-- The corner `(−j 4⁻ᵏ, m 2⁻ᵏ)` lies in the cylinder of index `(k, j, m)`. -/
theorem corner_mem_parabolicDyadicCube (k : ℕ) (j : ℤ) (m : Fin d → ℤ) :
    ((-(j : ℝ) / 4 ^ k, WithLp.toLp 2 fun i => (m i : ℝ) / 2 ^ k) :
      ℝ × EuclideanSpace ℝ (Fin d)) ∈ parabolicDyadicCube k j m := by
  rw [mem_parabolicDyadicCube_iff]
  refine ⟨?_, fun i => ?_⟩
  · rw [neg_div, neg_neg, div_mul_cancel₀ _ (by positivity), Int.floor_intCast]
  · rw [PiLp.toLp_apply, div_mul_cancel₀ _ (by positivity), Int.floor_intCast]

/-- The cylinder of index `(k + n, j, m)` lies in that of index `(k, j / 4ⁿ, m / 2ⁿ)`. -/
theorem parabolicDyadicCube_subset (k n : ℕ) (j : ℤ) (m : Fin d → ℤ) :
    parabolicDyadicCube (k + n) j m ⊆
      parabolicDyadicCube k (j / 4 ^ n) (fun i => m i / 2 ^ n) := by
  intro p hp
  rw [mem_parabolicDyadicCube_iff] at hp ⊢
  have key : ∀ (a : ℝ) (b : ℕ), 0 < b →
      a * (b : ℝ) ^ k = a * (b : ℝ) ^ (k + n) / ((b ^ n : ℕ) : ℝ) := by
    intro a b hb
    rw [Nat.cast_pow, pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  refine ⟨?_, fun i => ?_⟩
  · have := key (-p.1) 4 (by norm_num)
    simp only [Nat.cast_ofNat] at this
    rw [this, Int.floor_div_natCast, hp.1]
    push_cast; rfl
  · have := key (p.2 i) 2 (by norm_num)
    simp only [Nat.cast_ofNat] at this
    rw [this, Int.floor_div_natCast, hp.2 i]
    push_cast; rfl

/-- The generation and index of a parabolic cylinder are determined by the set. -/
theorem parabolicDyadicCube_injective {k k' : ℕ} {j j' : ℤ} {m m' : Fin d → ℤ}
    (h : parabolicDyadicCube k j m = parabolicDyadicCube k' j' m') :
    k = k' ∧ j = j' ∧ m = m' := by
  have hk : k = k' := by
    have hne := (⟨_, corner_mem_parabolicDyadicCube k j m⟩ : (parabolicDyadicCube k j m).Nonempty)
    unfold parabolicDyadicCube at h hne
    have hI := ((Set.prod_eq_prod_iff_of_nonempty hne).1 h).1
    have hlt : ∀ (k : ℕ) (j : ℤ), -((j : ℝ) + 1) / 4 ^ k < -(j : ℝ) / 4 ^ k := fun k j =>
      div_lt_div_of_pos_right (by linarith) (by positivity)
    have h1 := csSup_Ioc (hlt k j) ▸ csSup_Ioc (hlt k' j') ▸ congrArg sSup hI
    have h2 := csInf_Ioc (hlt k j) ▸ csInf_Ioc (hlt k' j') ▸ congrArg sInf hI
    have e : ∀ (k : ℕ) (j : ℤ), (1 : ℝ) / 4 ^ k = -(j : ℝ) / 4 ^ k - -((j : ℝ) + 1) / 4 ^ k :=
      fun k j => by ring
    have h3 : (1 : ℝ) / 4 ^ k = 1 / 4 ^ k' := by rw [e k j, e k' j', h1, h2]
    rw [one_div, one_div, inv_inj] at h3
    exact pow_right_injective₀ (by norm_num : (0 : ℝ) < 4) (by norm_num) h3
  subst hk
  exact ⟨rfl, index_eq_of_mem (corner_mem_parabolicDyadicCube k j m)
    (h ▸ corner_mem_parabolicDyadicCube k j m)⟩

/-- The cylinders of generation `k` (the field `cubes k` of `parabolicUnitCube`). -/
abbrev parabolicCubes (d : ℕ) (k : ℕ) : Set (Set (ℝ × EuclideanSpace ℝ (Fin d))) :=
  {Q | ∃ (j : ℤ) (m : Fin d → ℤ), (0 ≤ j ∧ j < 4 ^ k) ∧ (∀ i, 0 ≤ m i ∧ m i < 2 ^ k) ∧
    Q = parabolicDyadicCube k j m}

/-- Each generation is countable. -/
theorem countable_parabolicCubes (k : ℕ) : (parabolicCubes d k).Countable :=
  (Set.countable_range fun p : ℤ × (Fin d → ℤ) => parabolicDyadicCube k p.1 p.2).mono
    fun _ ⟨j, m, _, _, h⟩ => Set.mem_range.2 ⟨(j, m), h.symm⟩

open Classical in
/-- The parent of a cylinder: that of index `(k + 1, j, m)` is the one of index
`(k, j / 4, m / 2)`; other sets are their own parents. -/
def parabolicParent (d : ℕ) (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  if h : ∃ p : ℕ × ℤ × (Fin d → ℤ), Q = parabolicDyadicCube (p.1 + 1) p.2.1 p.2.2 then
    parabolicDyadicCube h.choose.1 (h.choose.2.1 / 4) (fun i => h.choose.2.2 i / 2)
  else Q

/-- The parent of the cylinder of index `(k + 1, j, m)` is the one of index `(k, j / 4, m / 2)`. -/
theorem parabolicParent_parabolicDyadicCube (k : ℕ) (j : ℤ) (m : Fin d → ℤ) :
    parabolicParent d (parabolicDyadicCube (k + 1) j m) =
      parabolicDyadicCube k (j / 4) (fun i => m i / 2) := by
  have h : ∃ p : ℕ × ℤ × (Fin d → ℤ),
      parabolicDyadicCube (k + 1) j m = parabolicDyadicCube (p.1 + 1) p.2.1 p.2.2 :=
    ⟨(k, j, m), rfl⟩
  rw [parabolicParent, dif_pos h]
  have hs := h.choose_spec
  generalize h.choose = p at hs ⊢
  obtain ⟨hk, rfl, rfl⟩ := parabolicDyadicCube_injective hs
  rw [Nat.succ_injective hk]

/-- Every cylinder of generation `k` with index in range lies in `(−1, 0] × [0, 1)ᵈ`. -/
theorem parabolicDyadicCube_subset_top {k : ℕ} {j : ℤ} {m : Fin d → ℤ} (hj : 0 ≤ j ∧ j < 4 ^ k)
    (hm : ∀ i, 0 ≤ m i ∧ m i < 2 ^ k) :
    parabolicDyadicCube k j m ⊆ parabolicDyadicCube 0 0 0 := by
  have := parabolicDyadicCube_subset 0 k j m
  rw [zero_add, Int.ediv_eq_zero_of_lt hj.1 hj.2] at this
  convert this using 2
  funext i
  exact (Int.ediv_eq_zero_of_lt (hm i).1 (hm i).2).symm

/-- The cylinders of generation `k` cover `(−1, 0] × [0, 1)ᵈ`. -/
theorem sUnion_parabolicCubes (k : ℕ) : ⋃₀ parabolicCubes d k = parabolicDyadicCube 0 0 0 := by
  refine subset_antisymm (Set.sUnion_subset ?_) fun p hp => ?_
  · rintro _ ⟨j, m, hj, hm, rfl⟩
    exact parabolicDyadicCube_subset_top hj hm
  rw [mem_parabolicDyadicCube_iff] at hp
  simp only [pow_zero, mul_one, Int.floor_eq_iff, Pi.zero_apply, Int.cast_zero, zero_add] at hp
  refine ⟨_, ⟨⌊-p.1 * 4 ^ k⌋, fun i => ⌊p.2 i * 2 ^ k⌋, ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩, rfl⟩,
    mem_parabolicDyadicCube_iff.2 ⟨rfl, fun i => rfl⟩⟩
  · exact Int.floor_nonneg.2 (mul_nonneg hp.1.1 (by positivity))
  · rw [Int.floor_lt]; push_cast
    exact mul_lt_of_lt_one_left (by positivity) hp.1.2
  · exact Int.floor_nonneg.2 (mul_nonneg (hp.2 i).1 (by positivity))
  · rw [Int.floor_lt]; push_cast
    exact mul_lt_of_lt_one_left (by positivity) (hp.2 i).2

/-- Two cylinders of one generation are equal or disjoint. -/
theorem parabolicDyadicCube_eq_or_disjoint (k : ℕ) (j j' : ℤ) (m m' : Fin d → ℤ) :
    parabolicDyadicCube k j m = parabolicDyadicCube k j' m' ∨
      Disjoint (parabolicDyadicCube k j m) (parabolicDyadicCube k j' m') := by
  rw [or_iff_not_imp_right, Set.not_disjoint_iff]
  rintro ⟨p, hp, hp'⟩
  obtain ⟨rfl, rfl⟩ := index_eq_of_mem hp hp'
  rfl

/-- A parabolic cylinder is measurable. -/
theorem measurableSet_parabolicDyadicCube (k : ℕ) (j : ℤ) (m : Fin d → ℤ) :
    MeasurableSet (parabolicDyadicCube k j m) := by
  refine measurableSet_Ioc.prod ?_
  have : dyadicCube k m = ⋂ i, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹'
      dyadicInterval k (m i) := by
    ext x; simp [dyadicCube]
  rw [this]
  exact .iInter fun i => (EuclideanSpace.proj i).continuous.measurable measurableSet_Ico

/-- A parabolic cylinder has positive Lebesgue measure. -/
theorem measure_parabolicDyadicCube_pos (k : ℕ) (j : ℤ) (m : Fin d → ℤ) :
    0 < volume (parabolicDyadicCube k j m) := by
  set c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => (m i : ℝ) / 2 ^ k + 1 / 2 ^ k / 2
  have hsub : Set.Ioo (-((j : ℝ) + 1) / 4 ^ k) (-(j : ℝ) / 4 ^ k) ×ˢ
      Metric.ball c (1 / 2 ^ k / 2) ⊆ parabolicDyadicCube k j m := by
    refine Set.prod_mono Set.Ioo_subset_Ioc_self fun y hy i => ?_
    have h := (PiLp.norm_apply_le (y - c) i).trans_lt (mem_ball_iff_norm.1 hy)
    have hci : c.ofLp i = (m i : ℝ) / 2 ^ k + 1 / 2 ^ k / 2 := rfl
    rw [WithLp.ofLp_sub, Pi.sub_apply, hci, Real.norm_eq_abs, abs_lt] at h
    rw [dyadicInterval, Set.mem_Ico, add_div]
    constructor <;> linarith
  refine lt_of_lt_of_le ((isOpen_Ioo.prod Metric.isOpen_ball).measure_pos _ ?_) (measure_mono hsub)
  refine ⟨(-(j : ℝ) / 4 ^ k - 1 / 4 ^ k / 2, c), ?_, Metric.mem_ball_self (by positivity)⟩
  have e : -((j : ℝ) + 1) / 4 ^ k = -(j : ℝ) / 4 ^ k - 1 / 4 ^ k := by ring
  have : (0 : ℝ) < 1 / 4 ^ k := by positivity
  rw [Set.mem_Ioo, e]
  constructor <;> linarith

/-- Two points of a cylinder of generation `k` are at distance `≤ (1 + √d) 2⁻ᵏ`. -/
theorem dist_le_of_mem_parabolicDyadicCube {k : ℕ} {j : ℤ} {m : Fin d → ℤ}
    {p q : ℝ × EuclideanSpace ℝ (Fin d)} (hp : p ∈ parabolicDyadicCube k j m)
    (hq : q ∈ parabolicDyadicCube k j m) : dist p q ≤ (1 + √d) * (1 / 2) ^ k := by
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
  obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
  have h4 : (1 : ℝ) / 4 ^ k ≤ 1 / 2 ^ k :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
  have ht : dist p.1 q.1 ≤ 1 / 2 ^ k := by
    have e : -((j : ℝ) + 1) / 4 ^ k = -(j : ℝ) / 4 ^ k - 1 / 4 ^ k := by ring
    rw [e] at hp1 hq1
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have hy : dist p.2 q.2 ≤ √d * (1 / 2 ^ k) := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    calc √(∑ i, ‖(p.2 - q.2).ofLp i‖ ^ 2) ≤ √(∑ _i : Fin d, (1 / 2 ^ k : ℝ) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
          have h1 := hp3 i
          have h2 := hq3 i
          rw [dyadicInterval, Set.mem_Ico, add_div] at h1 h2
          rw [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
          exact sq_le_sq' (by linarith) (by linarith)
      _ = √d * (1 / 2 ^ k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
  rw [Prod.dist_eq, one_div_pow]
  refine max_le (ht.trans ?_) (hy.trans ?_) <;> nlinarith [Real.sqrt_nonneg d,
    (by positivity : (0 : ℝ) < 1 / 2 ^ k)]

/-- A parabolic cylinder is bounded. -/
theorem isBounded_parabolicDyadicCube {k : ℕ} {j : ℤ} {m : Fin d → ℤ} :
    Bornology.IsBounded (parabolicDyadicCube k j m) :=
  Metric.isBounded_iff.2 ⟨_, fun _ hp _ hq => dist_le_of_mem_parabolicDyadicCube hp hq⟩

end Cubes

/-- The parabolic dyadic cylinders of `(−1, 0] × [0, 1)ᵈ` in `ℝ × ℝᵈ`. -/
def parabolicUnitCube (d : ℕ) : DyadicSystem (ℝ × EuclideanSpace ℝ (Fin d)) volume where
  top := parabolicDyadicCube 0 0 0
  cubes k := {Q | ∃ (j : ℤ) (m : Fin d → ℤ), (0 ≤ j ∧ j < 4 ^ k) ∧ (∀ i, 0 ≤ m i ∧ m i < 2 ^ k) ∧
    Q = parabolicDyadicCube k j m}
  parent := parabolicParent d
  cubes_zero := by
    ext Q
    simp only [pow_zero, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, m, hj, hm, rfl⟩
      obtain rfl : j = 0 := by omega
      obtain rfl : m = 0 := funext fun i => by have := hm i; simp only [Pi.zero_apply]; omega
      rfl
    · rintro rfl
      exact ⟨0, 0, by norm_num, fun i => by simp, rfl⟩
  countable_cubes := countable_parabolicCubes
  measurableSet_of_mem := by
    rintro k _ ⟨j, m, -, -, rfl⟩
    exact measurableSet_parabolicDyadicCube k j m
  measure_pos := by
    rintro k _ ⟨j, m, -, -, rfl⟩
    exact measure_parabolicDyadicCube_pos k j m
  measure_top_lt_top := isBounded_parabolicDyadicCube.measure_lt_top
  sUnion_cubes := sUnion_parabolicCubes
  parent_mem := by
    rintro k _ ⟨j, m, hj, hm, rfl⟩
    rw [parabolicParent_parabolicDyadicCube]
    refine ⟨j / 4, fun i => m i / 2, ⟨Int.ediv_nonneg hj.1 (by norm_num), ?_⟩,
      fun i => ⟨Int.ediv_nonneg (hm i).1 (by norm_num), ?_⟩, rfl⟩
    · rw [Int.ediv_lt_iff_lt_mul (by norm_num), ← pow_succ]; exact hj.2
    · rw [Int.ediv_lt_iff_lt_mul (by norm_num), ← pow_succ]; exact (hm i).2
  subset_parent := by
    rintro k _ ⟨j, m, -, -, rfl⟩
    rw [parabolicParent_parabolicDyadicCube]
    simpa using parabolicDyadicCube_subset k 1 j m
  subset_or_disjoint := by
    rintro k l hkl _ ⟨j, m, -, -, rfl⟩ _ ⟨j', m', -, -, rfl⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkl
    rcases parabolicDyadicCube_eq_or_disjoint k j (j' / 4 ^ n) m (fun i => m' i / 2 ^ n) with h | h
    · exact Or.inl (h ▸ parabolicDyadicCube_subset k n j' m')
    · exact Or.inr (h.mono_right (parabolicDyadicCube_subset k n j' m'))
  density E hE hEtop := by
    refine ae_exists_density_gt_of_partition (C := parabolicCubes d) isBounded_parabolicDyadicCube
      countable_parabolicCubes
      (fun k => by rintro _ ⟨j, m, -, -, rfl⟩; exact measurableSet_parabolicDyadicCube k j m)
      (fun k => ?_) (fun k => (sUnion_parabolicCubes k).ge)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul
        (1 + √d) |>.trans (by rw [mul_zero]))
      (fun k => by
        rintro _ ⟨j, m, -, -, rfl⟩ p hp q hq
        exact dist_le_of_mem_parabolicDyadicCube hp hq) hE hEtop
    rintro _ ⟨j, m, -, -, rfl⟩ _ ⟨j', m', -, -, rfl⟩ hne
    exact (parabolicDyadicCube_eq_or_disjoint k j j' m m').resolve_left hne

end EllipticRegularity
