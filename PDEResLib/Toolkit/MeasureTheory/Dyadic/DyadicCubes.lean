import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Dyadic cubes in `ℝⁿ = EuclideanSpace ℝ (Fin n)`

A **dyadic cube** of generation `j ∈ ℤ` is `Q = ∏_i [m_i 2^j, (m_i + 1) 2^j)`, `m ∈ ℤⁿ`
(`DyadicCube n`, with `Q.set : Set (EuclideanSpace ℝ (Fin n))`, side `2^j`, lower corner
`Q.corner`). We record the elementary facts used by the Calderón–Zygmund decomposition:

* `volume_set`: `|Q| = (2^j)^n`;
* `cubeAt j x`: the unique generation-`j` cube containing `x` (`mem_cubeAt`, `cubeAt_eq_of_mem`);
* nesting: `(cubeAt j x).set ⊆ (cubeAt j' x).set` for `j ≤ j'` (`cubeAt_subset_cubeAt`), hence two
  dyadic cubes are nested or disjoint (`subset_or_disjoint`), and a strict inclusion increases the
  generation (`j_lt_of_ssubset`);
* the parent cube `Q.parent` (generation `j + 1`, `set_subset_parent`,
  `volume_parent : |Q̂| = 2^n |Q|`);
* size: `‖x − y‖ ≤ n 2^j` for `x, y ∈ Q` (`norm_sub_le_of_mem`), so `Q ⊆ closedBall x (n 2^j)`;
* the closed cube `Q.closedSet` (for the Vitali-family version of the Lebesgue differentiation
  theorem):
  closed, with nonempty interior, `Q.set ⊆ Q.closedSet ⊆ closedBall x (n 2^j)` for `x ∈ Q`, and
  `Q.closedSet =ᵐ Q.set` (`closedSet_ae_eq_set`).
-/

open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

/-- A dyadic cube of generation `j` (side `2^j`) with lower corner `(m_i 2^j)_i`. -/
@[ext]
structure DyadicCube (n : ℕ) where
  /-- The generation: the side length is `2^j`. -/
  j : ℤ
  /-- The integer position: the lower corner is `(m i * 2^j)_i`. -/
  m : Fin n → ℤ

namespace DyadicCube

variable {n : ℕ}

/-- There are countably many dyadic cubes. -/
instance : Countable (DyadicCube n) :=
  Countable.of_equiv (ℤ × (Fin n → ℤ))
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun Q ↦ (Q.j, Q.m), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The point set of the cube: `∏_i [m_i 2^j, (m_i + 1) 2^j)`. -/
def set (Q : DyadicCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, (Q.m i : ℝ) * 2 ^ Q.j ≤ x i ∧ x i < ((Q.m i : ℝ) + 1) * 2 ^ Q.j}

/-- The lower corner `(m_i 2^j)_i`. -/
def corner (Q : DyadicCube n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (Q.m i : ℝ) * 2 ^ Q.j

/-- `Q.corner i` equals `(Q.m i : ℝ) * 2 ^ Q.j`. -/
@[simp] theorem corner_apply (Q : DyadicCube n) (i : Fin n) :
    Q.corner i = (Q.m i : ℝ) * 2 ^ Q.j := rfl

/-- `x` belongs to `Q.set` if and only if for every `i`, `(Q.m i : ℝ) * 2 ^ Q.j` is bounded above
by `x i` and `x i` is strictly less than `((Q.m i : ℝ) + 1) * 2 ^ Q.j`. -/
theorem mem_set_iff {Q : DyadicCube n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ Q.set ↔ ∀ i, (Q.m i : ℝ) * 2 ^ Q.j ≤ x i ∧ x i < ((Q.m i : ℝ) + 1) * 2 ^ Q.j :=
  Iff.rfl

/-- `2 ^ j` is positive. -/
theorem two_zpow_pos (j : ℤ) : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j

/-- `Q.corner` belongs to `Q.set`. -/
theorem corner_mem_set (Q : DyadicCube n) : Q.corner ∈ Q.set := fun i ↦ by
  refine ⟨le_rfl, ?_⟩
  simp only [corner_apply]
  have := two_zpow_pos Q.j
  nlinarith

/-- A dyadic cube is nonempty. -/
theorem set_nonempty (Q : DyadicCube n) : Q.set.Nonempty := ⟨Q.corner, Q.corner_mem_set⟩

/-- The cube as the preimage of a product of half-open intervals under the coordinate map. -/
theorem set_eq_preimage (Q : DyadicCube n) :
    Q.set = (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
      Set.pi Set.univ fun i ↦ Ico ((Q.m i : ℝ) * 2 ^ Q.j) (((Q.m i : ℝ) + 1) * 2 ^ Q.j) := by
  ext x
  simp [set, Set.mem_pi]

/-- `Q.set` is measurable. -/
theorem measurableSet_set (Q : DyadicCube n) : MeasurableSet Q.set := by
  rw [set_eq_preimage]
  exact (MeasurableSet.univ_pi fun i ↦ measurableSet_Ico).preimage
    (PiLp.continuous_ofLp 2 _).measurable

/-- `|Q| = (2^j)^n`. -/
theorem volume_set (Q : DyadicCube n) :
    volume Q.set = ENNReal.ofReal ((2 : ℝ) ^ Q.j) ^ n := by
  rw [set_eq_preimage, (PiLp.volume_preserving_ofLp (ι := Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  have : ∀ i : Fin n, ENNReal.ofReal (((Q.m i : ℝ) + 1) * 2 ^ Q.j - (Q.m i : ℝ) * 2 ^ Q.j) =
      ENNReal.ofReal ((2 : ℝ) ^ Q.j) := fun i ↦ by congr 1; ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The volume of `Q.set` is positive. -/
theorem volume_set_pos (Q : DyadicCube n) : 0 < volume Q.set := by
  rw [volume_set]
  exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (two_zpow_pos _)) n

/-- The volume of `Q.set` is finite. -/
theorem volume_set_ne_top (Q : DyadicCube n) : volume Q.set ≠ ∞ := by
  rw [volume_set]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

/-! ### The cube of generation `j` containing a point -/

/-- The generation-`j` dyadic cube containing `x`: `m_i = ⌊x_i / 2^j⌋`. -/
def cubeAt (j : ℤ) (x : EuclideanSpace ℝ (Fin n)) : DyadicCube n :=
  ⟨j, fun i ↦ ⌊x i / 2 ^ j⌋⟩

/-- `(cubeAt j x).j` equals `j`. -/
@[simp] theorem cubeAt_j (j : ℤ) (x : EuclideanSpace ℝ (Fin n)) : (cubeAt j x).j = j := rfl

/-- `(cubeAt j x).m i` equals `⌊x i / 2 ^ j⌋`. -/
@[simp] theorem cubeAt_m (j : ℤ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (cubeAt j x).m i = ⌊x i / 2 ^ j⌋ := rfl

/-- `x` belongs to `(cubeAt j x).set`. -/
theorem mem_cubeAt (j : ℤ) (x : EuclideanSpace ℝ (Fin n)) : x ∈ (cubeAt j x).set := by
  intro i
  have hj := two_zpow_pos j
  simp only [cubeAt_m, cubeAt_j]
  constructor
  · rw [← le_div_iff₀ hj]; exact Int.floor_le _
  · rw [← div_lt_iff₀ hj]; exact Int.lt_floor_add_one _

/-- A point of `Q` determines `Q` among the cubes of its generation. -/
theorem cubeAt_eq_of_mem {Q : DyadicCube n} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.set) :
    cubeAt Q.j x = Q := by
  ext1
  · rfl
  · funext i
    obtain ⟨h1, h2⟩ := hx i
    have hj := two_zpow_pos Q.j
    simp only [cubeAt_m]
    rw [Int.floor_eq_iff, le_div_iff₀ hj, div_lt_iff₀ hj]
    exact ⟨h1, h2⟩

/-- Two cubes of the same generation sharing a point are equal. -/
theorem eq_of_mem_of_mem {Q Q' : DyadicCube n} (hj : Q.j = Q'.j) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Q.set) (hx' : x ∈ Q'.set) : Q = Q' := by
  rw [← cubeAt_eq_of_mem hx, ← cubeAt_eq_of_mem hx', hj]

/-- **Nesting**: the generation-`j` cube of `x` lies in its generation-`j'` cube for `j ≤ j'`. -/
theorem cubeAt_subset_cubeAt {j j' : ℤ} (h : j ≤ j') (x : EuclideanSpace ℝ (Fin n)) :
    (cubeAt j x).set ⊆ (cubeAt j' x).set := by
  intro z hz i
  obtain ⟨h1, h2⟩ := hz i
  simp only [cubeAt_m, cubeAt_j] at h1 h2 ⊢
  obtain ⟨p, hp⟩ : ∃ p : ℕ, j' = j + p := ⟨(j' - j).toNat, by omega⟩
  subst hp
  have hj := two_zpow_pos j
  have hpow : (2 : ℝ) ^ (j + p) = 2 ^ j * 2 ^ p := by
    rw [zpow_add₀ two_ne_zero, zpow_natCast]
  set a : ℤ := ⌊x i / 2 ^ (j + (p : ℤ))⌋
  set b : ℤ := ⌊x i / 2 ^ j⌋
  have ha1 : (a : ℝ) * 2 ^ (j + (p : ℤ)) ≤ x i := by
    rw [← le_div_iff₀ (two_zpow_pos _)]; exact Int.floor_le _
  have ha2 : x i < ((a : ℝ) + 1) * 2 ^ (j + (p : ℤ)) := by
    rw [← div_lt_iff₀ (two_zpow_pos _)]; exact Int.lt_floor_add_one _
  -- `a 2^p ≤ b` and `b + 1 ≤ (a + 1) 2^p` as integers
  have hab1 : a * 2 ^ p ≤ b := by
    rw [Int.le_floor, le_div_iff₀ hj]
    push_cast
    rw [hpow] at ha1
    linarith
  have hab2 : b + 1 ≤ (a + 1) * 2 ^ p := by
    have : b < (a + 1) * 2 ^ p := by
      rw [Int.floor_lt, div_lt_iff₀ hj]
      push_cast
      rw [hpow] at ha2
      linarith
    omega
  have hab1' : (a : ℝ) * 2 ^ p ≤ b := by exact_mod_cast hab1
  have hab2' : (b : ℝ) + 1 ≤ ((a : ℝ) + 1) * 2 ^ p := by exact_mod_cast hab2
  rw [hpow]
  constructor
  · nlinarith
  · nlinarith

/-- Two dyadic cubes are nested or disjoint. -/
theorem subset_or_disjoint {Q Q' : DyadicCube n} (h : Q.j ≤ Q'.j) :
    Q.set ⊆ Q'.set ∨ Disjoint Q.set Q'.set := by
  by_cases hd : Disjoint Q.set Q'.set
  · exact Or.inr hd
  · left
    obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.mp hd
    rw [← cubeAt_eq_of_mem hx, ← cubeAt_eq_of_mem hx']
    exact cubeAt_subset_cubeAt h x

/-- A strict inclusion of dyadic cubes increases the generation. -/
theorem j_lt_of_ssubset {Q Q' : DyadicCube n} (h : Q.set ⊂ Q'.set) : Q.j < Q'.j := by
  by_contra hle
  rcases subset_or_disjoint (not_lt.mp hle) with hsub | hdisj
  · exact h.ne (Set.Subset.antisymm h.subset hsub)
  · obtain ⟨x, hx⟩ := Q.set_nonempty
    exact Set.disjoint_left.mp hdisj (h.subset hx) hx

/-! ### The parent cube -/

/-- The parent cube (generation `j + 1`). -/
def parent (Q : DyadicCube n) : DyadicCube n := cubeAt (Q.j + 1) Q.corner

/-- `Q.parent.j` equals `Q.j + 1`. -/
@[simp] theorem parent_j (Q : DyadicCube n) : Q.parent.j = Q.j + 1 := rfl

/-- `Q.set` is contained in `Q.parent.set`. -/
theorem set_subset_parent (Q : DyadicCube n) : Q.set ⊆ Q.parent.set := by
  rw [parent]
  conv_lhs => rw [← cubeAt_eq_of_mem Q.corner_mem_set]
  exact cubeAt_subset_cubeAt (by omega) _

/-- A dyadic cube is different from its parent. -/
theorem parent_ne (Q : DyadicCube n) : Q ≠ Q.parent := fun h ↦ by
  have := congrArg DyadicCube.j h
  simp at this

/-- `Q.j` is strictly less than `Q.parent.j`. -/
theorem j_lt_parent_j (Q : DyadicCube n) : Q.j < Q.parent.j := by simp

/-- `|Q̂| = 2^n |Q|`. -/
theorem volume_parent (Q : DyadicCube n) : volume Q.parent.set = 2 ^ n * volume Q.set := by
  rw [volume_set, volume_set, parent_j, zpow_add_one₀ two_ne_zero,
    ENNReal.ofReal_mul (two_zpow_pos _).le, mul_pow, ENNReal.ofReal_ofNat, mul_comm]

/-! ### Size -/

/-- Points of a cube of generation `j` are at distance at most `n 2^j`. -/
theorem norm_sub_le_of_mem {Q : DyadicCube n} {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.set)
    (hy : y ∈ Q.set) : ‖x - y‖ ≤ n * 2 ^ Q.j := by
  have hj := two_zpow_pos Q.j
  have hcoord : ∀ i, ‖(x - y) i‖ ≤ 2 ^ Q.j := fun i ↦ by
    obtain ⟨hx1, hx2⟩ := hx i
    obtain ⟨hy1, hy2⟩ := hy i
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i, ‖(x - y) i‖ ^ 2 ≤ ∑ _i : Fin n, ((2 : ℝ) ^ Q.j) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc √(∑ i, ‖(x - y) i‖ ^ 2) ≤ √((n : ℝ) * ((2 : ℝ) ^ Q.j) ^ 2) := Real.sqrt_le_sqrt hsum
    _ ≤ √(((n : ℝ) * 2 ^ Q.j) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [mul_pow]
        have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos n with h0 | hpos
          · subst h0; simp
          · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
            nlinarith
        nlinarith [pow_pos hj 2]
    _ = n * 2 ^ Q.j := Real.sqrt_sq (by positivity)

/-- A dyadic cube of side `2^j` lies in the closed ball of radius `n 2^j` around each of its points.
-/
theorem set_subset_closedBall {Q : DyadicCube n} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.set) :
    Q.set ⊆ closedBall x (n * 2 ^ Q.j) := fun y hy ↦ by
  rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
  exact norm_sub_le_of_mem hx hy

/-! ### The closed cube -/

/-- The closed cube `∏_i [m_i 2^j, (m_i + 1) 2^j]`. -/
def closedSet (Q : DyadicCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
    Set.pi Set.univ fun i ↦ Icc ((Q.m i : ℝ) * 2 ^ Q.j) (((Q.m i : ℝ) + 1) * 2 ^ Q.j)

/-- `x` belongs to `Q.closedSet` if and only if for every `i`, `(Q.m i : ℝ) * 2 ^ Q.j` is bounded
above by `x i` and `x i` is bounded above by `((Q.m i : ℝ) + 1) * 2 ^ Q.j`. -/
theorem mem_closedSet_iff {Q : DyadicCube n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ Q.closedSet ↔ ∀ i, (Q.m i : ℝ) * 2 ^ Q.j ≤ x i ∧ x i ≤ ((Q.m i : ℝ) + 1) * 2 ^ Q.j := by
  rw [closedSet, Set.mem_preimage, Set.mem_univ_pi]
  exact forall_congr' fun i ↦ Set.mem_Icc

/-- The open cube `∏_i (m_i 2^j, (m_i + 1) 2^j)`. -/
def openSet (Q : DyadicCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
    Set.pi Set.univ fun i ↦ Ioo ((Q.m i : ℝ) * 2 ^ Q.j) (((Q.m i : ℝ) + 1) * 2 ^ Q.j)

/-- `x` belongs to `Q.openSet` if and only if for every `i`, `(Q.m i : ℝ) * 2 ^ Q.j` is strictly
less than `x i` and `x i` is strictly less than `((Q.m i : ℝ) + 1) * 2 ^ Q.j`. -/
theorem mem_openSet_iff {Q : DyadicCube n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ Q.openSet ↔ ∀ i, (Q.m i : ℝ) * 2 ^ Q.j < x i ∧ x i < ((Q.m i : ℝ) + 1) * 2 ^ Q.j := by
  rw [openSet, Set.mem_preimage, Set.mem_univ_pi]
  exact forall_congr' fun i ↦ Set.mem_Ioo

/-- The open version of a dyadic cube is open. -/
theorem isOpen_openSet (Q : DyadicCube n) : IsOpen Q.openSet :=
  (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)

/-- The open cube is contained in the closed cube. -/
theorem openSet_subset_closedSet (Q : DyadicCube n) : Q.openSet ⊆ Q.closedSet := fun x hx ↦ by
  rw [mem_openSet_iff] at hx
  rw [mem_closedSet_iff]
  exact fun i ↦ ⟨(hx i).1.le, (hx i).2.le⟩

/-- `Q.closedSet` is closed. -/
theorem isClosed_closedSet (Q : DyadicCube n) : IsClosed Q.closedSet :=
  (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage (PiLp.continuous_ofLp 2 _)

/-- The half-open cube is contained in the closed cube. -/
theorem set_subset_closedSet (Q : DyadicCube n) : Q.set ⊆ Q.closedSet := fun x hx ↦ by
  rw [mem_closedSet_iff]
  exact fun i ↦ ⟨(hx i).1, (hx i).2.le⟩

/-- The open cube `∏_i (m_i 2^j, (m_i + 1) 2^j)` lies in the interior of the closed cube. -/
theorem interior_closedSet_nonempty (Q : DyadicCube n) : (interior Q.closedSet).Nonempty := by
  have hj := two_zpow_pos Q.j
  refine ⟨WithLp.toLp 2 fun i ↦ ((Q.m i : ℝ) + 1 / 2) * 2 ^ Q.j,
    interior_maximal Q.openSet_subset_closedSet Q.isOpen_openSet ?_⟩
  rw [mem_openSet_iff]
  intro i
  constructor <;> nlinarith

/-- If `x ∈ Q.set`, then `Q.closedSet` is contained in `closedBall x (n * 2 ^ Q.j)`. -/
theorem closedSet_subset_closedBall {Q : DyadicCube n} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Q.set) : Q.closedSet ⊆ closedBall x (n * 2 ^ Q.j) := fun y hy ↦ by
  rw [mem_closedSet_iff] at hy
  have hj := two_zpow_pos Q.j
  have hcoord : ∀ i, ‖(y - x) i‖ ≤ 2 ^ Q.j := fun i ↦ by
    obtain ⟨hx1, hx2⟩ := hx i
    obtain ⟨hy1, hy2⟩ := hy i
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum : ∑ i, ‖(y - x) i‖ ^ 2 ≤ ∑ _i : Fin n, ((2 : ℝ) ^ Q.j) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc √(∑ i, ‖(y - x) i‖ ^ 2) ≤ √((n : ℝ) * ((2 : ℝ) ^ Q.j) ^ 2) := Real.sqrt_le_sqrt hsum
    _ ≤ √(((n : ℝ) * 2 ^ Q.j) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [mul_pow]
        have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos n with h0 | hpos
          · subst h0; simp
          · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
            nlinarith
        nlinarith [pow_pos hj 2]
    _ = n * 2 ^ Q.j := Real.sqrt_sq (by positivity)

/-- The closed cube and the half-open cube differ by a null set. -/
theorem closedSet_ae_eq_set (Q : DyadicCube n) : Q.closedSet =ᵐ[volume] Q.set := by
  rw [set_eq_preimage, closedSet]
  exact (PiLp.volume_preserving_ofLp (ι := Fin n)).quasiMeasurePreserving.preimage_ae_eq
    Measure.pi_Ico_ae_eq_pi_Icc.symm

/-- The volume of `Q.closedSet` equals the volume of `Q.set`. -/
theorem volume_closedSet (Q : DyadicCube n) : volume Q.closedSet = volume Q.set :=
  measure_congr Q.closedSet_ae_eq_set

/-- `∫⁻ x in Q.closedSet, f x` is the integral `∫⁻ x in Q.set, f x`. -/
theorem setLIntegral_closedSet (Q : DyadicCube n) (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ x in Q.closedSet, f x = ∫⁻ x in Q.set, f x := by
  rw [Measure.restrict_congr_set Q.closedSet_ae_eq_set]

end DyadicCube

end
