import PDEResLib.EllipticRegularity.Foundations.Covering.Covering
import PDEResLib.Toolkit.MeasureTheory.Dyadic.CalderonZygmundCubes

/-!
# The Euclidean dyadic system

`euclideanUnitCube d`: the dyadic cubes `∏ [mᵢ 2⁻ᵏ, (mᵢ + 1) 2⁻ᵏ)` of `[0, 1)ᵈ ⊆ ℝᵈ`, a
`DyadicSystem` for Lebesgue measure.

The cube `dyadicCube k m` is the dyadic cube `⟨-k, m⟩ : DyadicCube d` (`dyadicCube_eq_set`), and
all properties are transported from `Toolkit/MeasureTheory/Dyadic/DyadicCubes.lean`; the density
property is Lebesgue differentiation along the closed dyadic cubes
(`CalderonZygmund.closedCubes_tendsto_filterAt`).

`dyadicCenter k m` is the center of `dyadicCube k m`; `norm_sub_le_of_mem_dyadicCube` and
`volume_dyadicCube` give its diameter and volume, and `exists_eq_dyadicCube_of_mem_parent` the
distance of the center from the points of the parent cube.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace EllipticRegularity

/-- The half-open dyadic interval `[m 2⁻ᵏ, (m + 1) 2⁻ᵏ)`. -/
def dyadicInterval (k : ℕ) (m : ℤ) : Set ℝ := Set.Ico ((m : ℝ) / 2 ^ k) (((m : ℝ) + 1) / 2 ^ k)

/-- The dyadic cube `∏ [mᵢ 2⁻ᵏ, (mᵢ + 1) 2⁻ᵏ)` in `ℝᵈ`. -/
def dyadicCube {d : ℕ} (k : ℕ) (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ dyadicInterval k (m i)}

/-- `dyadicCube k m` is the pde_ai dyadic cube of generation `-k` and position `m`. -/
theorem dyadicCube_eq_set {d : ℕ} (k : ℕ) (m : Fin d → ℤ) :
    dyadicCube k m = (⟨-(k : ℤ), m⟩ : DyadicCube d).set := by
  ext x
  simp [dyadicCube, dyadicInterval, DyadicCube.mem_set_iff, zpow_neg, div_eq_mul_inv]

/-- The unit cube `[0, 1)ᵈ` as a pde_ai dyadic cube (generation `0`, position `0`). -/
abbrev unitDyadicCube (d : ℕ) : DyadicCube d := ⟨0, 0⟩

/-- `⟨-k, m⟩ ⊆ [0, 1)ᵈ` iff `0 ≤ mᵢ < 2ᵏ` for all `i`. -/
theorem forall_bounds_iff_subset {d : ℕ} (k : ℕ) (m : Fin d → ℤ) :
    (∀ i, 0 ≤ m i ∧ m i < 2 ^ k) ↔
      (⟨-(k : ℤ), m⟩ : DyadicCube d).set ⊆ (unitDyadicCube d).set := by
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  constructor
  · intro h x hx i
    obtain ⟨h1, h2⟩ := hx i
    have hm0 : (0 : ℝ) ≤ m i := by exact_mod_cast (h i).1
    have hmk : (m i : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast (h i).2
    simp only [zpow_neg, zpow_natCast] at h1 h2
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, zpow_zero, one_mul]
    exact ⟨h1.trans' (by positivity), h2.trans_le (mul_inv_le_one_of_le₀ hmk hk.le)⟩
  · intro h i
    obtain ⟨h1, h2⟩ := h (DyadicCube.corner_mem_set _) i
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, zpow_zero,
      one_mul, DyadicCube.corner_apply, zpow_neg, zpow_natCast] at h1 h2
    constructor
    · have : (0 : ℝ) ≤ m i := nonneg_of_mul_nonneg_left h1 (inv_pos.mpr hk)
      exact_mod_cast this
    · have : (m i : ℝ) < 2 ^ k := by rwa [← div_eq_mul_inv, div_lt_one hk] at h2
      exact_mod_cast this

/-- A pde_ai dyadic cube of generation `-k` inside `[0, 1)ᵈ` is a cube `dyadicCube k m'` with
`0 ≤ m'ᵢ < 2ᵏ`. -/
theorem exists_eq_dyadicCube_of_subset {d : ℕ} {k : ℕ} {D : DyadicCube d} (hj : D.j = -k)
    (hD : D.set ⊆ (unitDyadicCube d).set) :
    ∃ m : Fin d → ℤ, (∀ i, 0 ≤ m i ∧ m i < 2 ^ k) ∧ D.set = dyadicCube k m := by
  obtain ⟨j, m⟩ := D
  obtain rfl : j = -k := hj
  exact ⟨m, (forall_bounds_iff_subset k m).2 hD, (dyadicCube_eq_set k m).symm⟩

/-- A dyadic cube of nonpositive generation meeting `[0, 1)ᵈ` lies in `[0, 1)ᵈ`. -/
theorem DyadicCube.set_subset_unit {d : ℕ} {D : DyadicCube d} (hj : D.j ≤ 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D.set) (hx₀ : x ∈ (unitDyadicCube d).set) :
    D.set ⊆ (unitDyadicCube d).set :=
  (DyadicCube.subset_or_disjoint hj).resolve_right (Set.not_disjoint_iff.mpr ⟨x, hx, hx₀⟩)

/-- In positive dimension a dyadic cube is determined by its point set. -/
theorem DyadicCube.eq_of_set_eq {d : ℕ} (hd : d ≠ 0) {D D' : DyadicCube d}
    (h : D.set = D'.set) : D = D' := by
  have hv := congrArg (fun s ↦ (volume s).toReal) h
  simp only [DyadicCube.volume_set, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (DyadicCube.two_zpow_pos _).le] at hv
  rw [pow_left_inj₀ (DyadicCube.two_zpow_pos _).le (DyadicCube.two_zpow_pos _).le hd,
    zpow_right_inj₀ two_pos (by norm_num)] at hv
  exact DyadicCube.eq_of_mem_of_mem hv D.corner_mem_set (h ▸ D.corner_mem_set)

/-- Dyadic cubes with the same point set have parents with the same point set. -/
theorem DyadicCube.parent_set_congr {d : ℕ} {D D' : DyadicCube d} (h : D.set = D'.set) :
    D.parent.set = D'.parent.set := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniv : ∀ E : DyadicCube 0, E.set = Set.univ :=
      fun E ↦ Set.eq_univ_of_forall fun _ i ↦ i.elim0
    rw [huniv, huniv]
  · rw [DyadicCube.eq_of_set_eq hd.ne' h]

open Classical in
/-- The parent of a set: the parent cube if the set is a dyadic cube, the set itself otherwise. -/
def dyadicParent {d : ℕ} (Q : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  if h : ∃ D : DyadicCube d, D.set = Q then (Classical.choose h).parent.set else Q

/-- `dyadicParent` of a dyadic cube is its parent cube. -/
theorem dyadicParent_set {d : ℕ} (D : DyadicCube d) : dyadicParent D.set = D.parent.set := by
  have h : ∃ D' : DyadicCube d, D'.set = D.set := ⟨D, rfl⟩
  rw [dyadicParent, dite_eq_left h]
  exact DyadicCube.parent_set_congr (Classical.choose_spec h)

/-- **Lebesgue differentiation along dyadic cubes**: for a.e. `x ∈ E`, the density of `E` in the
dyadic cube of generation `-j` containing `x` tends to `1`. -/
theorem ae_tendsto_measure_inter_cubeAt_div {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    ∀ᵐ x ∂volume.restrict E, Tendsto (fun j : ℕ ↦
      volume (E ∩ (DyadicCube.cubeAt (-(j : ℤ)) x).set) /
        volume (DyadicCube.cubeAt (-(j : ℤ)) x).set) atTop (𝓝 1) := by
  filter_upwards [(CalderonZygmund.vitaliFamily d).ae_tendsto_measure_inter_div E] with x hx
  refine (hx.comp (CalderonZygmund.closedCubes_tendsto_filterAt x)).congr fun j ↦ ?_
  simp only [Function.comp_apply, DyadicCube.volume_closedSet]
  have he : E =ᵐ[volume] E := Filter.EventuallyEqSet.rfl
  rw [measure_congr (he.inter (DyadicCube.closedSet_ae_eq_set _))]

/-- The dyadic cubes of `[0, 1)ᵈ` in `ℝᵈ`. -/
def euclideanUnitCube (d : ℕ) : DyadicSystem (EuclideanSpace ℝ (Fin d)) volume where
  top := dyadicCube 0 0
  cubes k := {Q | ∃ m : Fin d → ℤ, (∀ i, 0 ≤ m i ∧ m i < 2 ^ k) ∧ Q = dyadicCube k m}
  parent := dyadicParent
  cubes_zero := by
    ext Q
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, pow_zero]
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain rfl : m = 0 := funext fun i ↦ by have := hm i; simp only [Pi.zero_apply]; omega
      rfl
    · rintro rfl
      exact ⟨0, fun i ↦ by simp, rfl⟩
  countable_cubes k :=
    (Set.countable_range (dyadicCube k)).mono (by rintro Q ⟨m, -, rfl⟩; exact ⟨m, rfl⟩)
  measurableSet_of_mem := by
    rintro k Q ⟨m, -, rfl⟩
    rw [dyadicCube_eq_set]
    exact DyadicCube.measurableSet_set _
  measure_pos := by
    rintro k Q ⟨m, -, rfl⟩
    rw [dyadicCube_eq_set]
    exact DyadicCube.volume_set_pos _
  measure_top_lt_top := by
    rw [dyadicCube_eq_set]
    exact (DyadicCube.volume_set_ne_top _).lt_top
  sUnion_cubes k := by
    refine subset_antisymm (Set.sUnion_subset ?_) fun x hx ↦ ?_
    · rintro Q ⟨m, hm, rfl⟩
      rw [dyadicCube_eq_set, dyadicCube_eq_set]
      exact (forall_bounds_iff_subset k m).1 hm
    · rw [dyadicCube_eq_set] at hx
      obtain ⟨m, hm, hQ⟩ := exists_eq_dyadicCube_of_subset (DyadicCube.cubeAt_j _ x)
        (DyadicCube.set_subset_unit (by simp) (DyadicCube.mem_cubeAt _ x) hx)
      exact ⟨_, ⟨m, hm, hQ⟩, DyadicCube.mem_cubeAt _ x⟩
  parent_mem := by
    rintro k Q ⟨m, hm, rfl⟩
    rw [dyadicCube_eq_set, dyadicParent_set]
    set D : DyadicCube d := ⟨-((k + 1 : ℕ) : ℤ), m⟩
    refine exists_eq_dyadicCube_of_subset (by simp [D]) (DyadicCube.set_subset_unit
      (by simp [D]) (D.set_subset_parent D.corner_mem_set) ?_)
    exact (forall_bounds_iff_subset (k + 1) m).1 hm D.corner_mem_set
  subset_parent := by
    rintro k Q ⟨m, -, rfl⟩
    rw [dyadicCube_eq_set, dyadicParent_set]
    exact DyadicCube.set_subset_parent _
  subset_or_disjoint := by
    rintro k l hkl Q ⟨m, -, rfl⟩ Q' ⟨m', -, rfl⟩
    rw [dyadicCube_eq_set, dyadicCube_eq_set]
    exact (DyadicCube.subset_or_disjoint (by simpa using hkl)).imp id fun h ↦ h.symm
  density := by
    intro E hE hE₀
    filter_upwards [ae_tendsto_measure_inter_cubeAt_div E, ae_restrict_mem hE] with x hx hxE δ hδ
    obtain ⟨j, hj⟩ := (hx.eventually (lt_mem_nhds (ENNReal.ofReal_lt_one.mpr hδ))).exists
    set Q := DyadicCube.cubeAt (-(j : ℤ)) x
    have hx₀ := hE₀ hxE
    rw [dyadicCube_eq_set] at hx₀
    refine ⟨j, Q.set, exists_eq_dyadicCube_of_subset (DyadicCube.cubeAt_j _ x)
      (DyadicCube.set_subset_unit (by simp [Q]) (DyadicCube.mem_cubeAt _ x) hx₀),
      DyadicCube.mem_cubeAt _ x, ?_⟩
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl Q.volume_set_pos.ne') (Or.inl Q.volume_set_ne_top)]
      at hj

/-! ### Dyadic cubes: membership, center, diameter, volume -/

variable {d : ℕ}

/-- Membership in a dyadic cube is given coordinatewise by half-open intervals of length `(2 ^ k :
ℝ)⁻¹`. -/
theorem mem_dyadicCube_iff {k : ℕ} {m : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ dyadicCube k m ↔ ∀ i, (m i : ℝ) / 2 ^ k ≤ x i ∧ x i < ((m i : ℝ) + 1) / 2 ^ k := by
  simp [dyadicCube, dyadicInterval]

/-- A point belongs to the top Euclidean dyadic cube exactly when each coordinate lies in `Ico 0
1`. -/
theorem mem_euclideanUnitCube_top_iff {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ (euclideanUnitCube d).top ↔ ∀ i, 0 ≤ y i ∧ y i < 1 := by
  simp [euclideanUnitCube, dyadicCube, dyadicInterval]

/-- The center `((mᵢ + 1/2) 2⁻ᵏ)ᵢ` of `dyadicCube k m`. -/
def dyadicCenter (k : ℕ) (m : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ ((m i : ℝ) + 1 / 2) / 2 ^ k

/-- The ball of radius half the side around the center lies in the cube. -/
theorem ball_dyadicCenter_subset (k : ℕ) (m : Fin d → ℤ) :
    ball (dyadicCenter k m) ((2 ^ k)⁻¹ / 2) ⊆ dyadicCube k m := by
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  rw [mem_dyadicCube_iff]
  intro i
  have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (y - dyadicCenter k m) i).trans_lt hy
  have e : (1 / 2 : ℝ) / 2 ^ k = (2 ^ k)⁻¹ / 2 := by ring
  simp only [abs_lt, PiLp.sub_apply, dyadicCenter, add_div, e] at h
  rw [add_div, one_div]
  constructor <;> linarith

/-- The center of a dyadic cube lies in the cube. -/
theorem dyadicCenter_mem (k : ℕ) (m : Fin d → ℤ) : dyadicCenter k m ∈ dyadicCube k m :=
  ball_dyadicCenter_subset k m (mem_ball_self (by positivity))

/-- Points of `dyadicCube k m` are at distance at most `d 2⁻ᵏ`. -/
theorem norm_sub_le_of_mem_dyadicCube {k : ℕ} {m : Fin d → ℤ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ dyadicCube k m) (hy : y ∈ dyadicCube k m) : ‖x - y‖ ≤ d * (2 ^ k)⁻¹ := by
  rw [dyadicCube_eq_set] at hx hy
  simpa [zpow_neg, zpow_natCast] using DyadicCube.norm_sub_le_of_mem hx hy

/-- Every cube of generation `k + 1` in the unit cube is a dyadic cube, and the distance of its
center from the points of the parent cube is at most `2 d 2^{−(k+1)}`. -/
theorem exists_eq_dyadicCube_of_mem_parent {k : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : Q ∈ (euclideanUnitCube d).cubes (k + 1)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (euclideanUnitCube d).parent Q) :
    ∃ m, Q = dyadicCube (k + 1) m ∧
      ‖x - dyadicCenter (k + 1) m‖ ≤ 2 * (d * ((2 : ℝ) ^ (k + 1))⁻¹) := by
  have hQP := (euclideanUnitCube d).subset_parent k Q hQ
  obtain ⟨m', -, hP⟩ := (euclideanUnitCube d).parent_mem k Q hQ
  obtain ⟨m, -, rfl⟩ := hQ
  rw [hP] at hx hQP
  refine ⟨m, rfl, (norm_sub_le_of_mem_dyadicCube hx (hQP (dyadicCenter_mem _ _))).trans_eq ?_⟩
  rw [pow_succ, mul_inv]
  ring

/-- A dyadic cube is measurable. -/
theorem measurableSet_dyadicCube (k : ℕ) (m : Fin d → ℤ) : MeasurableSet (dyadicCube k m) := by
  rw [dyadicCube_eq_set]
  exact DyadicCube.measurableSet_set _

/-- The volume of a dyadic cube of generation `k` is its side length raised to the dimension. -/
theorem volume_dyadicCube (k : ℕ) (m : Fin d → ℤ) :
    volume (dyadicCube k m) = ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ d) := by
  rw [dyadicCube_eq_set, DyadicCube.volume_set, ENNReal.ofReal_pow (by positivity)]
  simp [zpow_neg, zpow_natCast]

/-- The center of the unit cube. -/
abbrev unitCenter (d : ℕ) : EuclideanSpace ℝ (Fin d) := dyadicCenter 0 0

end EllipticRegularity
