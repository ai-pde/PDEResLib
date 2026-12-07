import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Log
import Mathlib.MeasureTheory.Integral.Average

/-! ## L114: Dyadic cubes and the Calderón–Zygmund decomposition -/

/-! ### Dyadic cubes

Ported from `PDE/MeasureTheory/DyadicCubes.lean` (reference snapshot). -/

namespace Library
open RefRoot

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
/-- The family of dyadic cubes in a fixed dimension is countable. -/
instance : Countable (DyadicCube n) :=
  Countable.of_equiv (ℤ × (Fin n → ℤ))
    ⟨fun p => ⟨p.1, p.2⟩, fun Q => (Q.j, Q.m), fun _ => rfl, fun _ => rfl⟩

/-- The point set of the cube: `∏_i [m_i 2^j, (m_i + 1) 2^j)`. -/
def set (Q : DyadicCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, (Q.m i : ℝ) * 2 ^ Q.j ≤ x i ∧ x i < ((Q.m i : ℝ) + 1) * 2 ^ Q.j}

/-- The lower corner `(m_i 2^j)_i`. -/
def corner (Q : DyadicCube n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (Q.m i : ℝ) * 2 ^ Q.j

/-- `Q.corner i` equals `(Q.m i : ℝ) * 2 ^ Q.j`. -/
@[simp] theorem corner_apply (Q : DyadicCube n) (i : Fin n) :
    Q.corner i = (Q.m i : ℝ) * 2 ^ Q.j := rfl

/-- `2 ^ j` is positive. -/
theorem two_zpow_pos (j : ℤ) : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j

/-- `Q.corner` belongs to `Q.set`. -/
theorem corner_mem_set (Q : DyadicCube n) : Q.corner ∈ Q.set := fun i => by
  refine ⟨le_rfl, ?_⟩
  simp only [corner_apply]
  have := two_zpow_pos Q.j
  nlinarith

/-- The cube as the preimage of a product of half-open intervals under the coordinate map. -/
theorem set_eq_preimage (Q : DyadicCube n) :
    Q.set = (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
      Set.pi Set.univ fun i => Ico ((Q.m i : ℝ) * 2 ^ Q.j) (((Q.m i : ℝ) + 1) * 2 ^ Q.j) := by
  ext x
  simp [set, Set.mem_pi]

/-- `Q.set` is measurable. -/
theorem measurableSet_set (Q : DyadicCube n) : MeasurableSet Q.set := by
  rw [set_eq_preimage]
  exact (MeasurableSet.univ_pi fun i => measurableSet_Ico).preimage
    (PiLp.continuous_ofLp 2 _).measurable

/-- `|Q| = (2^j)^n`. -/
theorem volume_set (Q : DyadicCube n) :
    volume Q.set = ENNReal.ofReal ((2 : ℝ) ^ Q.j) ^ n := by
  rw [set_eq_preimage, (PiLp.volume_preserving_ofLp (ι := Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  have : ∀ i : Fin n, ENNReal.ofReal (((Q.m i : ℝ) + 1) * 2 ^ Q.j - (Q.m i : ℝ) * 2 ^ Q.j) =
      ENNReal.ofReal ((2 : ℝ) ^ Q.j) := fun i => by congr 1; ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The volume of `Q.set` is positive. -/
theorem volume_set_pos (Q : DyadicCube n) : 0 < volume Q.set := by
  rw [volume_set]
  exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (two_zpow_pos _)) n

/-- The volume of `Q.set` is finite. -/
theorem volume_set_ne_top (Q : DyadicCube n) : volume Q.set ≠ ∞ := by
  rw [volume_set]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

/-- The generation-`j` dyadic cube containing `x`: `m_i = ⌊x_i / 2^j⌋`. -/
def cubeAt (j : ℤ) (x : EuclideanSpace ℝ (Fin n)) : DyadicCube n :=
  ⟨j, fun i => ⌊x i / 2 ^ j⌋⟩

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

/-- The parent cube (generation `j + 1`). -/
def parent (Q : DyadicCube n) : DyadicCube n := cubeAt (Q.j + 1) Q.corner

/-- `Q.parent.j` equals `Q.j + 1`. -/
@[simp] theorem parent_j (Q : DyadicCube n) : Q.parent.j = Q.j + 1 := rfl

/-- `Q.set` is contained in `Q.parent.set`. -/
theorem set_subset_parent (Q : DyadicCube n) : Q.set ⊆ Q.parent.set := by
  rw [parent]
  conv_lhs => rw [← cubeAt_eq_of_mem Q.corner_mem_set]
  exact cubeAt_subset_cubeAt (by omega) _

/-- `Q.j` is strictly less than `Q.parent.j`. -/
theorem j_lt_parent_j (Q : DyadicCube n) : Q.j < Q.parent.j := by simp

/-- `|Q̂| = 2^n |Q|`. -/
theorem volume_parent (Q : DyadicCube n) : volume Q.parent.set = 2 ^ n * volume Q.set := by
  rw [volume_set, volume_set, parent_j, zpow_add_one₀ two_ne_zero,
    ENNReal.ofReal_mul (two_zpow_pos _).le, mul_pow, ENNReal.ofReal_ofNat, mul_comm]

/-- Points of a cube of generation `j` are at distance at most `n 2^j`. -/
theorem norm_sub_le_of_mem {Q : DyadicCube n} {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.set)
    (hy : y ∈ Q.set) : ‖x - y‖ ≤ n * 2 ^ Q.j := by
  have hj := two_zpow_pos Q.j
  have hcoord : ∀ i, ‖(x - y) i‖ ≤ 2 ^ Q.j := fun i => by
    obtain ⟨hx1, hx2⟩ := hx i
    obtain ⟨hy1, hy2⟩ := hy i
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i, ‖(x - y) i‖ ^ 2 ≤ ∑ _i : Fin n, ((2 : ℝ) ^ Q.j) ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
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

/-- The closed cube `∏_i [m_i 2^j, (m_i + 1) 2^j]`. -/
def closedSet (Q : DyadicCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
    Set.pi Set.univ fun i => Icc ((Q.m i : ℝ) * 2 ^ Q.j) (((Q.m i : ℝ) + 1) * 2 ^ Q.j)

/-- `x` belongs to `Q.closedSet` if and only if for every `i`, `(Q.m i : ℝ) * 2 ^ Q.j` is bounded
above by `x i` and `x i` is bounded above by `((Q.m i : ℝ) + 1) * 2 ^ Q.j`. -/
theorem mem_closedSet_iff {Q : DyadicCube n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ Q.closedSet ↔ ∀ i, (Q.m i : ℝ) * 2 ^ Q.j ≤ x i ∧ x i ≤ ((Q.m i : ℝ) + 1) * 2 ^ Q.j := by
  rw [closedSet, Set.mem_preimage, Set.mem_univ_pi]
  exact forall_congr' fun i => Set.mem_Icc

/-- The open cube `∏_i (m_i 2^j, (m_i + 1) 2^j)`. -/
def openSet (Q : DyadicCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
    Set.pi Set.univ fun i => Ioo ((Q.m i : ℝ) * 2 ^ Q.j) (((Q.m i : ℝ) + 1) * 2 ^ Q.j)

/-- `x` belongs to `Q.openSet` if and only if for every `i`, `(Q.m i : ℝ) * 2 ^ Q.j` is strictly
less than `x i` and `x i` is strictly less than `((Q.m i : ℝ) + 1) * 2 ^ Q.j`. -/
theorem mem_openSet_iff {Q : DyadicCube n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ Q.openSet ↔ ∀ i, (Q.m i : ℝ) * 2 ^ Q.j < x i ∧ x i < ((Q.m i : ℝ) + 1) * 2 ^ Q.j := by
  rw [openSet, Set.mem_preimage, Set.mem_univ_pi]
  exact forall_congr' fun i => Set.mem_Ioo

/-- `Q.openSet` is open. -/
theorem isOpen_openSet (Q : DyadicCube n) : IsOpen Q.openSet :=
  (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)

/-- `Q.openSet` is contained in `Q.closedSet`. -/
theorem openSet_subset_closedSet (Q : DyadicCube n) : Q.openSet ⊆ Q.closedSet := fun x hx => by
  rw [mem_openSet_iff] at hx
  rw [mem_closedSet_iff]
  exact fun i => ⟨(hx i).1.le, (hx i).2.le⟩

/-- `Q.closedSet` is closed. -/
theorem isClosed_closedSet (Q : DyadicCube n) : IsClosed Q.closedSet :=
  (isClosed_set_pi fun _ _ => isClosed_Icc).preimage (PiLp.continuous_ofLp 2 _)

/-- The open cube `∏_i (m_i 2^j, (m_i + 1) 2^j)` lies in the interior of the closed cube. -/
theorem interior_closedSet_nonempty (Q : DyadicCube n) : (interior Q.closedSet).Nonempty := by
  have hj := two_zpow_pos Q.j
  refine ⟨WithLp.toLp 2 fun i => ((Q.m i : ℝ) + 1 / 2) * 2 ^ Q.j,
    interior_maximal Q.openSet_subset_closedSet Q.isOpen_openSet ?_⟩
  rw [mem_openSet_iff]
  intro i
  constructor <;> nlinarith

/-- If `x ∈ Q.set`, then `Q.closedSet` is contained in `closedBall x (n * 2 ^ Q.j)`. -/
theorem closedSet_subset_closedBall {Q : DyadicCube n} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Q.set) : Q.closedSet ⊆ closedBall x (n * 2 ^ Q.j) := fun y hy => by
  rw [mem_closedSet_iff] at hy
  have hj := two_zpow_pos Q.j
  have hcoord : ∀ i, ‖(y - x) i‖ ≤ 2 ^ Q.j := fun i => by
    obtain ⟨hx1, hx2⟩ := hx i
    obtain ⟨hy1, hy2⟩ := hy i
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum : ∑ i, ‖(y - x) i‖ ^ 2 ≤ ∑ _i : Fin n, ((2 : ℝ) ^ Q.j) ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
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

end Library

/-! ### Calderón–Zygmund cubes (stopping-time selection)

Ported from `PDE/MeasureTheory/CalderonZygmundCubes.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace CalderonZygmund
variable {n : ℕ}
/-- `Q` is a **Calderón–Zygmund cube** for `f` at height `l`: `∫_Q ‖f‖ > l |Q|`, and every strict
dyadic ancestor `Q'` has `∫_{Q'} ‖f‖ ≤ l |Q'|`. -/
def IsCZCube (f : EuclideanSpace ℝ (Fin n) → ℂ) (l : ℝ) (Q : DyadicCube n) : Prop :=
  ENNReal.ofReal l * volume Q.set < ∫⁻ x in Q.set, ‖f x‖ₑ ∧
    ∀ Q' : DyadicCube n, Q.j < Q'.j → Q.set ⊆ Q'.set →
      ∫⁻ x in Q'.set, ‖f x‖ₑ ≤ ENNReal.ofReal l * volume Q'.set

/-- The set of Calderón–Zygmund cubes. -/
def czCubes (f : EuclideanSpace ℝ (Fin n) → ℂ) (l : ℝ) : Set (DyadicCube n) := {Q | IsCZCube f l Q}

/-- The exceptional set `Ω = ⋃ Q`, the union of the Calderón–Zygmund cubes. -/
def czSet (f : EuclideanSpace ℝ (Fin n) → ℂ) (l : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ Q ∈ czCubes f l, Q.set

variable {f : EuclideanSpace ℝ (Fin n) → ℂ} {l : ℝ}
/-- The selected Calderón–Zygmund cubes form a countable family. -/
theorem countable_czCubes : (czCubes f l).Countable := Set.to_countable _

/-- `x` belongs to `czSet f l` if and only if there exists `Q ∈ czCubes f l` such that `x` belongs
to `Q.set`. -/
theorem mem_czSet_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ czSet f l ↔ ∃ Q ∈ czCubes f l, x ∈ Q.set := by
  simp only [czSet, Set.mem_iUnion, exists_prop]

/-- If `Q ∈ czCubes f l`, then `Q.set` is contained in `czSet f l`. -/
theorem set_subset_czSet {Q : DyadicCube n} (hQ : Q ∈ czCubes f l) : Q.set ⊆ czSet f l :=
  Set.subset_biUnion_of_mem (u := fun Q : DyadicCube n => Q.set) hQ

/-- `czSet f l` is measurable. -/
theorem measurableSet_czSet : MeasurableSet (czSet f l) :=
  MeasurableSet.biUnion countable_czCubes fun Q _ => Q.measurableSet_set

/-- Two distinct Calderón–Zygmund cubes are disjoint (ordered case). -/
theorem disjoint_of_mem_czCubes_of_le {Q Q' : DyadicCube n} (hQ : Q ∈ czCubes f l)
    (hQ' : Q' ∈ czCubes f l) (hne : Q ≠ Q') (hj : Q.j ≤ Q'.j) : Disjoint Q.set Q'.set := by
  rcases DyadicCube.subset_or_disjoint hj with hsub | hdisj
  · exfalso
    rcases lt_or_eq_of_le hj with hlt | heq
    · exact absurd (hQ.2 Q' hlt hsub) (not_le.mpr hQ'.1)
    · exact hne (DyadicCube.eq_of_mem_of_mem heq Q.corner_mem_set (hsub Q.corner_mem_set))
  · exact hdisj

/-- **Disjointness**: the Calderón–Zygmund cubes are pairwise disjoint. -/
theorem czCubes_pairwiseDisjoint : (czCubes f l).PairwiseDisjoint DyadicCube.set := by
  intro Q hQ Q' hQ' hne
  rcases le_total Q.j Q'.j with hj | hj
  · exact disjoint_of_mem_czCubes_of_le hQ hQ' hne hj
  · exact (disjoint_of_mem_czCubes_of_le hQ' hQ (Ne.symm hne) hj).symm

/-- Distinct cubes of the Calderón–Zygmund decomposition are disjoint. -/
theorem pairwise_disjoint_czCubes_subtype :
    Pairwise fun Q Q' : czCubes f l => Disjoint (Q : DyadicCube n).set (Q' : DyadicCube n).set :=
  fun Q Q' hne => czCubes_pairwiseDisjoint Q.2 Q'.2 fun h => hne (Subtype.ext h)

/-- `⋃ Q : czCubes f l, (Q : DyadicCube n).set` equals `czSet f l`. -/
theorem iUnion_czCubes_subtype : ⋃ Q : czCubes f l, (Q : DyadicCube n).set = czSet f l :=
  (Set.biUnion_eq_iUnion (czCubes f l) fun Q _ => Q.set).symm

/-- **Upper bound on the averages**: `∫_Q ‖f‖ ≤ 2^n l |Q|` for a Calderón–Zygmund cube (via the
parent cube). -/
theorem lintegral_le_of_mem_czCubes {Q : DyadicCube n} (hQ : Q ∈ czCubes f l) :
    ∫⁻ x in Q.set, ‖f x‖ₑ ≤ 2 ^ n * ENNReal.ofReal l * volume Q.set := by
  calc ∫⁻ x in Q.set, ‖f x‖ₑ ≤ ∫⁻ x in Q.parent.set, ‖f x‖ₑ :=
        lintegral_mono_set Q.set_subset_parent
    _ ≤ ENNReal.ofReal l * volume Q.parent.set := hQ.2 Q.parent Q.j_lt_parent_j Q.set_subset_parent
    _ = 2 ^ n * ENNReal.ofReal l * volume Q.set := by rw [DyadicCube.volume_parent]; ring

/-- `|Q| ≤ (∫_Q ‖f‖) / l` for a Calderón–Zygmund cube. -/
theorem volume_le_of_mem_czCubes (hl : 0 < l) {Q : DyadicCube n} (hQ : Q ∈ czCubes f l) :
    volume Q.set ≤ (∫⁻ x in Q.set, ‖f x‖ₑ) / ENNReal.ofReal l := by
  have h : volume Q.set * ENNReal.ofReal l ≤ ∫⁻ x in Q.set, ‖f x‖ₑ := by
    rw [mul_comm]; exact hQ.1.le
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hl).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr h

/-- The integral of `‖f‖` over `Ω` is the sum over the Calderón–Zygmund cubes. -/
theorem lintegral_czSet (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ x in czSet f l, g x = ∑' Q : czCubes f l, ∫⁻ x in (Q : DyadicCube n).set, g x :=
  lintegral_biUnion countable_czCubes (fun Q _ => Q.measurableSet_set) czCubes_pairwiseDisjoint g

/-- **Total measure**: `∑_Q |Q| ≤ ‖f‖₁ / l`. -/
theorem tsum_volume_czCubes_le (hl : 0 < l) :
    ∑' Q : czCubes f l, volume (Q : DyadicCube n).set ≤ (∫⁻ x, ‖f x‖ₑ) / ENNReal.ofReal l := by
  calc ∑' Q : czCubes f l, volume (Q : DyadicCube n).set
      ≤ ∑' Q : czCubes f l, (∫⁻ x in (Q : DyadicCube n).set, ‖f x‖ₑ) / ENNReal.ofReal l :=
        ENNReal.tsum_le_tsum fun Q => volume_le_of_mem_czCubes hl Q.2
    _ = (∑' Q : czCubes f l, ∫⁻ x in (Q : DyadicCube n).set, ‖f x‖ₑ) / ENNReal.ofReal l := by
        simp only [div_eq_mul_inv]; exact ENNReal.tsum_mul_right
    _ = (∫⁻ x in czSet f l, ‖f x‖ₑ) / ENNReal.ofReal l := by rw [lintegral_czSet]
    _ ≤ (∫⁻ x, ‖f x‖ₑ) / ENNReal.ofReal l :=
        ENNReal.div_le_div_right (setLIntegral_le_lintegral _ _) _

/-- For `n ≥ 1`, a cube of generation `j ≥ 1` has `|Q| ≥ 2^j`; so a cube with `l |Q| < ∫ ‖f‖ < ∞` has
bounded generation. -/
theorem j_le_of_lt (hn : 0 < n) (hf : Integrable f) (hl : 0 < l) {Q : DyadicCube n}
    (hQ : ENNReal.ofReal l * volume Q.set < ∫⁻ x in Q.set, ‖f x‖ₑ) :
    Q.j ≤ max 0 (Int.log 2 ((∫⁻ x, ‖f x‖ₑ).toReal / l)) := by
  by_contra hlt
  rw [not_le, max_lt_iff] at hlt
  obtain ⟨hj0, hjlog⟩ := hlt
  set I := ∫⁻ x, ‖f x‖ₑ
  have hI : I ≠ ∞ := hf.hasFiniteIntegral.ne
  have hQI : ∫⁻ x in Q.set, ‖f x‖ₑ ≤ I := setLIntegral_le_lintegral _ _
  have h1 : ENNReal.ofReal (l * (2 ^ Q.j) ^ n) < I := by
    rw [ENNReal.ofReal_mul hl.le, ENNReal.ofReal_pow (DyadicCube.two_zpow_pos _).le,
      ← DyadicCube.volume_set]
    exact hQ.trans_le hQI
  rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hI] at h1
  have hIpos : 0 < I.toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le (lt_of_le_of_lt bot_le hQ) hQI).ne' hI
  -- `2^j > I.toReal / l` and `2^j ≥ 1`, so `l (2^j)^n ≥ l 2^j > I.toReal`
  have h2 : I.toReal / l < (2 : ℝ) ^ Q.j := by
    have := (Int.lt_zpow_iff_log_lt one_lt_two (by positivity : 0 < I.toReal / l)).mpr hjlog
    push_cast at this
    exact this
  have h3 : (1 : ℝ) ≤ 2 ^ Q.j := one_le_zpow₀ (by norm_num) hj0.le
  have h4 : (2 : ℝ) ^ Q.j ≤ (2 ^ Q.j) ^ n := le_self_pow₀ h3 hn.ne'
  rw [div_lt_iff₀ hl] at h2
  nlinarith

/-- **Maximal ancestor**: for `n ≥ 1`, every dyadic cube `Q` with `l |Q| < ∫_Q ‖f‖` is contained in a
Calderón–Zygmund cube. -/
theorem exists_mem_czCubes_of_lt (hn : 0 < n) (hf : Integrable f) (hl : 0 < l) {Q : DyadicCube n}
    (hQ : ENNReal.ofReal l * volume Q.set < ∫⁻ x in Q.set, ‖f x‖ₑ) :
    ∃ Q' ∈ czCubes f l, Q.set ⊆ Q'.set := by
  set x := Q.corner
  -- the generations `j' ≥ Q.j` at which the cube of `x` has large average
  let P : ℤ → Prop := fun j' => Q.j ≤ j' ∧
    ENNReal.ofReal l * volume (DyadicCube.cubeAt j' x).set <
      ∫⁻ y in (DyadicCube.cubeAt j' x).set, ‖f y‖ₑ
  have hP0 : P Q.j := ⟨le_rfl, by rw [DyadicCube.cubeAt_eq_of_mem Q.corner_mem_set]; exact hQ⟩
  have hbdd : ∃ b : ℤ, ∀ j', P j' → j' ≤ b :=
    ⟨max 0 (Int.log 2 ((∫⁻ x, ‖f x‖ₑ).toReal / l)), fun j' hj' => j_le_of_lt hn hf hl hj'.2⟩
  obtain ⟨j₀, hj₀, hmax⟩ := Int.exists_greatest_of_bdd hbdd ⟨Q.j, hP0⟩
  refine ⟨DyadicCube.cubeAt j₀ x, ⟨hj₀.2, fun Q' hlt hsub => ?_⟩, ?_⟩
  · -- a strict ancestor `Q'` of `cubeAt j₀ x` is `cubeAt Q'.j x`, with `Q'.j > j₀`: by maximality
    -- its average is at most `l`
    have hxQ' : x ∈ Q'.set := hsub (DyadicCube.mem_cubeAt j₀ x)
    rw [← DyadicCube.cubeAt_eq_of_mem hxQ']
    by_contra hcon
    rw [not_le] at hcon
    have hP' : P Q'.j := ⟨hj₀.1.trans (by simpa using hlt.le), hcon⟩
    exact absurd (hmax _ hP') (not_le.mpr (by simpa using hlt))
  · rw [← DyadicCube.cubeAt_eq_of_mem Q.corner_mem_set]
    exact DyadicCube.cubeAt_subset_cubeAt hj₀.1 x

/-- Outside `Ω`, every dyadic cube containing the point has average at most `l`. -/
theorem lintegral_cubeAt_le_of_notMem_czSet (hn : 0 < n) (hf : Integrable f) (hl : 0 < l)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ czSet f l) (j : ℤ) :
    ∫⁻ y in (DyadicCube.cubeAt j x).set, ‖f y‖ₑ ≤
      ENNReal.ofReal l * volume (DyadicCube.cubeAt j x).set := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨Q', hQ', hsub⟩ := exists_mem_czCubes_of_lt hn hf hl hcon
  exact hx (set_subset_czSet hQ' (hsub (DyadicCube.mem_cubeAt j x)))

/-- The doubling constant used for the Vitali family: `C = (3n)^n |B(0,1)| + 3^n`. -/
def vitaliConst (n : ℕ) : ℝ≥0 :=
  ((3 * n : ℝ) ^ n).toNNReal * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toNNReal + 3 ^ n

/-- `Module.finrank ℝ (EuclideanSpace ℝ (Fin n))` equals `n`. -/
theorem finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
  simp

/-- `|closedBall x (3r)| ≤ C |closedBall x r|` (the hypothesis of `Vitali.vitaliFamily`). -/
theorem frequently_closedBall_le (x : EuclideanSpace ℝ (Fin n)) :
    ∃ᶠ r in 𝓝[>] (0 : ℝ), volume (closedBall x (3 * r)) ≤
      (vitaliConst n : ℝ≥0∞) * volume (closedBall x r) := by
  refine (eventually_nhdsWithin_of_forall (s := Ioi 0) fun r hr => ?_).frequently
  have hr : 0 < r := hr
  rw [Measure.addHaar_closedBall volume x (by positivity), Measure.addHaar_closedBall volume x hr.le,
    finrank_euclideanSpace_fin, mul_pow, ENNReal.ofReal_mul (by positivity)]
  calc ENNReal.ofReal ((3 : ℝ) ^ n) * ENNReal.ofReal (r ^ n) *
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      = ENNReal.ofReal ((3 : ℝ) ^ n) *
          (ENNReal.ofReal (r ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by ring
    _ ≤ (vitaliConst n : ℝ≥0∞) *
          (ENNReal.ofReal (r ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
        gcongr
        simp only [vitaliConst, ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_ofNat]
        rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_pow (by norm_num)]
        exact le_add_self

/-- The Vitali family of closed sets comparable to balls in `ℝⁿ`. -/
def vitaliFamily (n : ℕ) : VitaliFamily (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  Vitali.vitaliFamily volume (vitaliConst n) frequently_closedBall_le

/-- `a` belongs to `(vitaliFamily n).setsAt x` if and only if `a` is closed and `(interior
a).Nonempty` and there exists `r` such that `a` is contained in `closedBall x r` and the volume of
`closedBall x (3 * r)` is bounded above by `(vitaliConst n : ℝ≥0∞) * volume a`. -/
theorem mem_vitaliFamily_setsAt_iff {x : EuclideanSpace ℝ (Fin n)}
    {a : Set (EuclideanSpace ℝ (Fin n))} :
    a ∈ (vitaliFamily n).setsAt x ↔ IsClosed a ∧ (interior a).Nonempty ∧
      ∃ r, a ⊆ closedBall x r ∧
        volume (closedBall x (3 * r)) ≤ (vitaliConst n : ℝ≥0∞) * volume a :=
  Iff.rfl

/-- The closed dyadic cube of generation `j` containing `x` belongs to the Vitali family at `x`. -/
theorem closedSet_cubeAt_mem_setsAt (x : EuclideanSpace ℝ (Fin n)) (j : ℤ) :
    (DyadicCube.cubeAt j x).closedSet ∈ (vitaliFamily n).setsAt x := by
  rw [mem_vitaliFamily_setsAt_iff]
  refine ⟨DyadicCube.isClosed_closedSet _, DyadicCube.interior_closedSet_nonempty _,
    n * 2 ^ j, DyadicCube.closedSet_subset_closedBall (DyadicCube.mem_cubeAt j x), ?_⟩
  have hj := DyadicCube.two_zpow_pos j
  rw [DyadicCube.volume_closedSet, DyadicCube.volume_set, DyadicCube.cubeAt_j,
    Measure.addHaar_closedBall volume x (by positivity), finrank_euclideanSpace_fin]
  calc ENNReal.ofReal ((3 * (n * 2 ^ j)) ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      = ENNReal.ofReal ((3 * n : ℝ) ^ n) * ENNReal.ofReal ((2 : ℝ) ^ j) ^ n *
          volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
        rw [← ENNReal.ofReal_pow hj.le, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        congr 2; ring
    _ = (((3 * n : ℝ) ^ n).toNNReal * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toNNReal :
          ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ j) ^ n := by
        rw [ENNReal.coe_toNNReal measure_ball_lt_top.ne]
        simp only [ENNReal.ofReal]
        ring
    _ ≤ (vitaliConst n : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ j) ^ n := by
        gcongr
        simp only [vitaliConst, ENNReal.coe_add]
        exact le_self_add

/-- `n 2^{-j} → 0`: the closed cubes of generation `-j` containing `x` shrink to `x`. -/
theorem eventually_closedSet_cubeAt_subset (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, (DyadicCube.cubeAt (-(j : ℤ)) x).closedSet ⊆ closedBall x ε := by
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, (n : ℝ) * (1 / 2) ^ J ≤ ε := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact ⟨0, by rw [h0]; simpa using hε.le⟩
    · obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (x := ε / n) (y := (1 / 2 : ℝ)) (by positivity)
        (by norm_num)
      exact ⟨J, by rw [lt_div_iff₀ (by exact_mod_cast hpos)] at hJ; linarith⟩
  rw [Filter.eventually_atTop]
  refine ⟨J, fun j hj => ?_⟩
  refine (DyadicCube.closedSet_subset_closedBall (DyadicCube.mem_cubeAt _ x)).trans
    (closedBall_subset_closedBall ?_)
  rw [DyadicCube.cubeAt_j, zpow_neg, zpow_natCast, inv_eq_one_div, ← one_div_pow]
  calc (n : ℝ) * (1 / 2) ^ j ≤ n * (1 / 2) ^ J :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj)
          (Nat.cast_nonneg n)
    _ ≤ ε := hJ

/-- The closed dyadic cubes of generation `-j` containing `x` converge to `x` in the Vitali family. -/
theorem closedCubes_tendsto_filterAt (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun j : ℕ => (DyadicCube.cubeAt (-(j : ℤ)) x).closedSet) atTop
      ((vitaliFamily n).filterAt x) := by
  rw [VitaliFamily.tendsto_filterAt_iff]
  exact ⟨Filter.Eventually.of_forall fun j => closedSet_cubeAt_mem_setsAt x _,
    fun ε hε => eventually_closedSet_cubeAt_subset x hε⟩

/-- **Lebesgue differentiation along dyadic cubes**: for a.e. `x`, the averages of `‖f‖` over the
closed dyadic cubes of generation `-j` containing `x` converge to `‖f x‖`. -/
theorem ae_tendsto_closedSet_cubeAt (hf : Integrable f) :
    ∀ᵐ x, Tendsto (fun j : ℕ => (∫⁻ y in (DyadicCube.cubeAt (-(j : ℤ)) x).closedSet, ‖f y‖ₑ) /
      volume (DyadicCube.cubeAt (-(j : ℤ)) x).closedSet) atTop (𝓝 ‖f x‖ₑ) := by
  filter_upwards [(vitaliFamily n).ae_tendsto_lintegral_div hf.aestronglyMeasurable.enorm
    hf.hasFiniteIntegral.ne] with x hx
  exact hx.comp (closedCubes_tendsto_filterAt x)

/-- **The good part is bounded**: `‖f‖ ≤ l` a.e. outside `Ω` (for `n ≥ 1`). -/
theorem ae_enorm_le_of_notMem_czSet (hn : 0 < n) (hf : Integrable f) (hl : 0 < l) :
    ∀ᵐ x, x ∉ czSet f l → ‖f x‖ₑ ≤ ENNReal.ofReal l := by
  filter_upwards [ae_tendsto_closedSet_cubeAt hf] with x hx hxΩ
  refine le_of_tendsto' hx fun j => ?_
  rw [DyadicCube.setLIntegral_closedSet, DyadicCube.volume_closedSet]
  exact ENNReal.div_le_of_le_mul (lintegral_cubeAt_le_of_notMem_czSet hn hf hl hxΩ _)

end CalderonZygmund
end

end Library

/-! ### The Calderón–Zygmund decomposition into good and bad parts

Ported from `PDE/MeasureTheory/CalderonZygmundDecomposition.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace CalderonZygmund
variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ} {l : ℝ}
/-- The Calderón–Zygmund cube containing a point `x ∈ Ω`. -/
def czCubeOf {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ czSet f l) : DyadicCube n :=
  (mem_czSet_iff.mp hx).choose

/-- If `x ∈ czSet f l`, then `czCubeOf hx` belongs to `czCubes f l`. -/
theorem czCubeOf_mem {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ czSet f l) :
    czCubeOf hx ∈ czCubes f l := (mem_czSet_iff.mp hx).choose_spec.1

/-- If `x ∈ czSet f l`, then `x` belongs to `(czCubeOf hx).set`. -/
theorem mem_czCubeOf {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ czSet f l) :
    x ∈ (czCubeOf hx).set := (mem_czSet_iff.mp hx).choose_spec.2

/-- Assume `x ∈ czSet f l`, `Q ∈ czCubes f l`, and `x ∈ Q.set`. Then `czCubeOf hx` equals `Q`. -/
theorem czCubeOf_eq {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ czSet f l) {Q : DyadicCube n}
    (hQ : Q ∈ czCubes f l) (hxQ : x ∈ Q.set) : czCubeOf hx = Q := by
  by_contra hne
  exact Set.disjoint_left.mp (czCubes_pairwiseDisjoint (czCubeOf_mem hx) hQ hne) (mem_czCubeOf hx) hxQ

open Classical in
/-- The **good part**: the average of `f` on the Calderón–Zygmund cube containing `x`, and `f x`
outside `Ω`. -/
def goodPart (f : EuclideanSpace ℝ (Fin n) → ℂ) (l : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  if hx : x ∈ czSet f l then ⨍ y in (czCubeOf hx).set, f y else f x

/-- The **bad part** attached to a cube: `b_Q = 𝟙_Q (f − ⨍_Q f)`. -/
def badPart (f : EuclideanSpace ℝ (Fin n) → ℂ) (_l : ℝ) (Q : DyadicCube n) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  Q.set.indicator fun x => f x - ⨍ y in Q.set, f y

/-- If `Q ∈ czCubes f l` and `x ∈ Q.set`, then `goodPart f l x` equals `⨍ y in Q.set, f y`. -/
theorem goodPart_of_mem {Q : DyadicCube n} (hQ : Q ∈ czCubes f l) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Q.set) : goodPart f l x = ⨍ y in Q.set, f y := by
  have hx' : x ∈ czSet f l := set_subset_czSet hQ hx
  rw [goodPart, dif_pos hx', czCubeOf_eq hx' hQ hx]

/-- If `x` lies outside `czSet f l`, then `goodPart f l x` equals `f x`. -/
theorem goodPart_of_notMem {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ czSet f l) :
    goodPart f l x = f x := by
  rw [goodPart, dif_neg hx]

/-- If `x ∈ Q.set`, then `badPart f l Q x` equals `f x - ⨍ y in Q.set, f y`. -/
theorem badPart_of_mem {Q : DyadicCube n} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.set) :
    badPart f l Q x = f x - ⨍ y in Q.set, f y := Set.indicator_of_mem hx _

/-- If `x` lies outside `Q.set`, then `badPart f l Q x` vanishes. -/
theorem badPart_of_notMem {Q : DyadicCube n} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ Q.set) :
    badPart f l Q x = 0 := Set.indicator_of_notMem hx _

/-- `𝟙_Q (f − g) = b_Q` for a Calderón–Zygmund cube `Q`. -/
theorem indicator_sub_goodPart {Q : DyadicCube n} (hQ : Q ∈ czCubes f l) :
    Q.set.indicator (f - goodPart f l) = badPart f l Q := by
  funext x
  by_cases hx : x ∈ Q.set
  · rw [Set.indicator_of_mem hx, badPart_of_mem hx, Pi.sub_apply, goodPart_of_mem hQ hx]
  · rw [Set.indicator_of_notMem hx, badPart_of_notMem hx]

/-- If `x` lies outside `czSet f l`, then `(f - goodPart f l) x` vanishes. -/
theorem sub_goodPart_eq_zero_of_notMem {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ czSet f l) :
    (f - goodPart f l) x = 0 := by
  rw [Pi.sub_apply, goodPart_of_notMem hx, sub_self]

/-- `‖⨍_Q f‖ ≤ (∫_Q ‖f‖) / |Q|` (in `ℝ≥0∞`). -/
theorem enorm_setAverage_le_div (Q : DyadicCube n) :
    ‖⨍ y in Q.set, f y‖ₑ ≤ (∫⁻ y in Q.set, ‖f y‖ₑ) / volume Q.set := by
  rw [setAverage_eq, enorm_eq_nnnorm, nnnorm_smul, ENNReal.coe_mul, ← enorm_eq_nnnorm,
    ← enorm_eq_nnnorm, Real.enorm_eq_ofReal_abs, measureReal_def,
    abs_of_pos (inv_pos.mpr (ENNReal.toReal_pos Q.volume_set_pos.ne' Q.volume_set_ne_top)),
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos Q.volume_set_pos.ne' Q.volume_set_ne_top),
    ENNReal.ofReal_toReal Q.volume_set_ne_top, div_eq_mul_inv, mul_comm]
  gcongr
  exact enorm_integral_le_lintegral_enorm _

/-- `|Q| ‖⨍_Q f‖ ≤ ∫_Q ‖f‖`. -/
theorem volume_mul_enorm_setAverage_le (Q : DyadicCube n) :
    volume Q.set * ‖⨍ y in Q.set, f y‖ₑ ≤ ∫⁻ y in Q.set, ‖f y‖ₑ := by
  calc volume Q.set * ‖⨍ y in Q.set, f y‖ₑ
      ≤ volume Q.set * ((∫⁻ y in Q.set, ‖f y‖ₑ) / volume Q.set) := by
        gcongr; exact enorm_setAverage_le_div Q
    _ = ∫⁻ y in Q.set, ‖f y‖ₑ := by
        rw [mul_comm]
        exact ENNReal.div_mul_cancel Q.volume_set_pos.ne' Q.volume_set_ne_top

/-- `‖⨍_Q f‖ ≤ 2^n l` for a Calderón–Zygmund cube. -/
theorem enorm_setAverage_le_of_mem_czCubes {Q : DyadicCube n} (hQ : Q ∈ czCubes f l) :
    ‖⨍ y in Q.set, f y‖ₑ ≤ 2 ^ n * ENNReal.ofReal l := by
  calc ‖⨍ y in Q.set, f y‖ₑ ≤ (∫⁻ y in Q.set, ‖f y‖ₑ) / volume Q.set := enorm_setAverage_le_div Q
    _ ≤ (2 ^ n * ENNReal.ofReal l * volume Q.set) / volume Q.set :=
        ENNReal.div_le_div_right (lintegral_le_of_mem_czCubes hQ) _
    _ = 2 ^ n * ENNReal.ofReal l :=
        ENNReal.mul_div_cancel_right Q.volume_set_pos.ne' Q.volume_set_ne_top

/-- **The good part is bounded**: `‖g‖ ≤ 2^n l` a.e. (for `n ≥ 1`). -/
theorem ae_enorm_goodPart_le (hn : 0 < n) (hf : Integrable f) (hl : 0 < l) :
    ∀ᵐ x, ‖goodPart f l x‖ₑ ≤ 2 ^ n * ENNReal.ofReal l := by
  filter_upwards [ae_enorm_le_of_notMem_czSet hn hf hl] with x hx
  by_cases hxΩ : x ∈ czSet f l
  · rw [goodPart_of_mem (czCubeOf_mem hxΩ) (mem_czCubeOf hxΩ)]
    exact enorm_setAverage_le_of_mem_czCubes (czCubeOf_mem hxΩ)
  · rw [goodPart_of_notMem hxΩ]
    exact (hx hxΩ).trans (le_mul_of_one_le_left bot_le (one_le_pow₀ (by norm_num)))

/-- `∫ ‖g‖ ≤ ∫ ‖f‖`. -/
theorem lintegral_enorm_goodPart_le : ∫⁻ x, ‖goodPart f l x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ := by
  rw [← lintegral_add_compl _ (measurableSet_czSet (f := f) (l := l)),
    ← lintegral_add_compl (fun x => ‖f x‖ₑ) (measurableSet_czSet (f := f) (l := l))]
  refine add_le_add ?_ ?_
  · rw [lintegral_czSet, lintegral_czSet]
    refine ENNReal.tsum_le_tsum fun Q => ?_
    calc ∫⁻ x in (Q : DyadicCube n).set, ‖goodPart f l x‖ₑ
        = ∫⁻ _ in (Q : DyadicCube n).set, ‖⨍ y in (Q : DyadicCube n).set, f y‖ₑ :=
          setLIntegral_congr_fun Q.1.measurableSet_set fun x hx => by rw [goodPart_of_mem Q.2 hx]
      _ = ‖⨍ y in (Q : DyadicCube n).set, f y‖ₑ * volume (Q : DyadicCube n).set :=
          setLIntegral_const _ _
      _ ≤ ∫⁻ y in (Q : DyadicCube n).set, ‖f y‖ₑ := by
          rw [mul_comm]; exact volume_mul_enorm_setAverage_le _
  · refine le_of_eq (setLIntegral_congr_fun measurableSet_czSet.compl fun x hx => ?_)
    rw [goodPart_of_notMem hx]

open Classical in
/-- The good part on `Ω`, extended by `0`. -/
def goodPartOn (f : EuclideanSpace ℝ (Fin n) → ℂ) (l : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  if hx : x ∈ czSet f l then ⨍ y in (czCubeOf hx).set, f y else 0

/-- `goodPart f l` equals `(czSet f l)ᶜ.indicator f + goodPartOn f l`. -/
theorem goodPart_eq_indicator_add : goodPart f l = (czSet f l)ᶜ.indicator f + goodPartOn f l := by
  funext x
  by_cases hx : x ∈ czSet f l
  · rw [Pi.add_apply, Set.indicator_of_notMem (by simpa using hx), zero_add, goodPart, goodPartOn,
      dif_pos hx, dif_pos hx]
  · rw [Pi.add_apply, Set.indicator_of_mem (by simpa using hx), goodPart, goodPartOn, dif_neg hx,
      dif_neg hx, add_zero]

/-- `goodPartOn` is measurable: it is constant on each Calderón–Zygmund cube and vanishes off `Ω`. -/
theorem measurable_goodPartOn : Measurable (goodPartOn f l) := by
  intro s _
  have : goodPartOn f l ⁻¹' s =
      (⋃ Q ∈ {Q ∈ czCubes f l | (⨍ y in Q.set, f y) ∈ s}, Q.set) ∪
        ((czSet f l)ᶜ ∩ {_x | (0 : ℂ) ∈ s}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_setOf_eq, exists_prop]
    by_cases hx : x ∈ czSet f l
    · rw [goodPartOn, dif_pos hx]
      constructor
      · intro h
        exact Or.inl ⟨czCubeOf hx, ⟨czCubeOf_mem hx, h⟩, mem_czCubeOf hx⟩
      · rintro (⟨Q, ⟨hQ, hs⟩, hxQ⟩ | ⟨hx', -⟩)
        · rwa [czCubeOf_eq hx hQ hxQ]
        · exact absurd hx hx'
    · rw [goodPartOn, dif_neg hx]
      constructor
      · intro h; exact Or.inr ⟨hx, h⟩
      · rintro (⟨Q, ⟨hQ, -⟩, hxQ⟩ | ⟨-, h⟩)
        · exact absurd (set_subset_czSet hQ hxQ) hx
        · exact h
  rw [this]
  refine (MeasurableSet.biUnion (Set.to_countable _) fun Q _ => Q.measurableSet_set).union
    (measurableSet_czSet.compl.inter ?_)
  by_cases h0 : (0 : ℂ) ∈ s
  · simp only [h0, Set.setOf_true]; exact MeasurableSet.univ
  · simp only [h0, Set.setOf_false]; exact MeasurableSet.empty

/-- If `f` is integrable, then `goodPart f l` is almost everywhere strongly measurable with
respect to `volume`. -/
theorem aestronglyMeasurable_goodPart (hf : Integrable f) :
    AEStronglyMeasurable (goodPart f l) volume := by
  rw [goodPart_eq_indicator_add]
  exact (hf.aestronglyMeasurable.indicator measurableSet_czSet.compl).add
    measurable_goodPartOn.aestronglyMeasurable

/-- **The good part is integrable.** -/
theorem integrable_goodPart (hf : Integrable f) : Integrable (goodPart f l) :=
  ⟨aestronglyMeasurable_goodPart hf,
    hasFiniteIntegral_iff_enorm.mpr (lintegral_enorm_goodPart_le.trans_lt
      (hasFiniteIntegral_iff_enorm.mp hf.hasFiniteIntegral))⟩

/-- **The good part is in `L²`**: `∫ ‖g‖² ≤ 2^n l ∫ ‖f‖` (for `n ≥ 1`). -/
theorem lintegral_enorm_goodPart_sq_le (hn : 0 < n) (hf : Integrable f) (hl : 0 < l) :
    ∫⁻ x, ‖goodPart f l x‖ₑ ^ 2 ≤ 2 ^ n * ENNReal.ofReal l * ∫⁻ x, ‖f x‖ₑ := by
  calc ∫⁻ x, ‖goodPart f l x‖ₑ ^ 2
      ≤ ∫⁻ x, 2 ^ n * ENNReal.ofReal l * ‖goodPart f l x‖ₑ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_enorm_goodPart_le hn hf hl] with x hx
        rw [pow_two]
        gcongr
    _ = 2 ^ n * ENNReal.ofReal l * ∫⁻ x, ‖goodPart f l x‖ₑ :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
          ENNReal.ofReal_ne_top)
    _ ≤ 2 ^ n * ENNReal.ofReal l * ∫⁻ x, ‖f x‖ₑ :=
        mul_le_mul_right (lintegral_enorm_goodPart_le) _

/-- `f − g` is integrable. -/
theorem integrable_sub_goodPart (hf : Integrable f) : Integrable (f - goodPart f l) :=
  hf.sub (integrable_goodPart hf)

/-- The bad parts are integrable. -/
theorem integrable_badPart (hf : Integrable f) (Q : DyadicCube n) : Integrable (badPart f l Q) := by
  rw [badPart, integrable_indicator_iff Q.measurableSet_set]
  haveI : IsFiniteMeasure (volume.restrict Q.set) :=
    isFiniteMeasure_restrict.mpr Q.volume_set_ne_top
  exact hf.integrableOn.sub (integrable_const _)

/-- **Mean zero**: `∫ b_Q = 0`. -/
theorem integral_badPart (Q : DyadicCube n) : ∫ x, badPart f l Q x = 0 := by
  rw [badPart, integral_indicator Q.measurableSet_set]
  haveI : IsFiniteMeasure (volume.restrict Q.set) :=
    isFiniteMeasure_restrict.mpr Q.volume_set_ne_top
  exact integral_sub_average (volume.restrict Q.set) f

/-- `∫ ‖b_Q‖ ≤ 2 ∫_Q ‖f‖`. -/
theorem lintegral_enorm_badPart_le (Q : DyadicCube n) :
    ∫⁻ x, ‖badPart f l Q x‖ₑ ≤ 2 * ∫⁻ x in Q.set, ‖f x‖ₑ := by
  rw [badPart]
  simp_rw [enorm_indicator_eq_indicator_enorm]
  rw [lintegral_indicator Q.measurableSet_set]
  calc ∫⁻ x in Q.set, ‖f x - ⨍ y in Q.set, f y‖ₑ
      ≤ ∫⁻ x in Q.set, (‖f x‖ₑ + ‖⨍ y in Q.set, f y‖ₑ) := lintegral_mono fun x => enorm_sub_le
    _ = (∫⁻ x in Q.set, ‖f x‖ₑ) + ‖⨍ y in Q.set, f y‖ₑ * volume Q.set := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ (∫⁻ x in Q.set, ‖f x‖ₑ) + ∫⁻ x in Q.set, ‖f x‖ₑ := by
        gcongr
        rw [mul_comm]; exact volume_mul_enorm_setAverage_le Q
    _ = 2 * ∫⁻ x in Q.set, ‖f x‖ₑ := (two_mul _).symm

/-- **Total size of the bad parts**: `∑_Q ∫ ‖b_Q‖ ≤ 2 ∫ ‖f‖`. -/
theorem tsum_lintegral_enorm_badPart_le :
    ∑' Q : czCubes f l, ∫⁻ x, ‖badPart f l (Q : DyadicCube n) x‖ₑ ≤ 2 * ∫⁻ x, ‖f x‖ₑ := by
  calc ∑' Q : czCubes f l, ∫⁻ x, ‖badPart f l (Q : DyadicCube n) x‖ₑ
      ≤ ∑' Q : czCubes f l, 2 * ∫⁻ x in (Q : DyadicCube n).set, ‖f x‖ₑ :=
        ENNReal.tsum_le_tsum fun Q => lintegral_enorm_badPart_le _
    _ = 2 * ∫⁻ x in czSet f l, ‖f x‖ₑ := by rw [ENNReal.tsum_mul_left, lintegral_czSet]
    _ ≤ 2 * ∫⁻ x, ‖f x‖ₑ := mul_le_mul_right (setLIntegral_le_lintegral _ _) _

end CalderonZygmund
end

end Library

/-! ## L232: The lattice tiling of `ℝᵈ` by cubes: disjointness, summation of integrals over the tiles, cubes inside Euclidean balls -/

/-! For `r > 0` the open cubes `Q_k = ∏ᵢ (2r kᵢ − r, 2r kᵢ + r)`, `k ∈ ℤᵈ`, are the sup-norm balls
`Metric.ball (fun i => 2 * r * (k i : ℝ)) r` of the coordinate model `Fin d → ℝ`; the Euclidean
balls are `Library.euclidBallAt`. -/

namespace Library

section
open MeasureTheory Set

namespace LatticeTiling

variable {d : ℕ}

end LatticeTiling

end

end Library
