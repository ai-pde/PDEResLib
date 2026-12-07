import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.HarmonicAnalysis.DyadicCutoffSymbols
import PDEResearchLib.Toolkit.MeasureTheory.DyadicCubes.Library.DyadicCubes

/-!
# Dyadic cubes in `ℝⁿ = EuclideanSpace ℝ (Fin n)`

A **dyadic cube** of generation `j ∈ ℤ` is `Q = ∏_i [m_i 2^j, (m_i + 1) 2^j)`, `m ∈ ℤⁿ`
(`DyadicCube n`, with `Q.set : Set (EuclideanSpace ℝ (Fin n))`, side `2^j`, lower corner `Q.corner`).
We record the elementary facts used by the Calderón–Zygmund decomposition:

* `volume_set`: `|Q| = (2^j)^n`;
* `cubeAt j x`: the unique generation-`j` cube containing `x` (`mem_cubeAt`, `cubeAt_eq_of_mem`);
* nesting: `(cubeAt j x).set ⊆ (cubeAt j' x).set` for `j ≤ j'` (`cubeAt_subset_cubeAt`), hence two dyadic
  cubes are nested or disjoint (`subset_or_disjoint`), and a strict inclusion increases the generation
  (`j_lt_of_ssubset`);
* the parent cube `Q.parent` (generation `j + 1`, `set_subset_parent`, `volume_parent : |Q̂| = 2^n |Q|`);
* size: `‖x − y‖ ≤ n 2^j` for `x, y ∈ Q` (`norm_sub_le_of_mem`), so `Q ⊆ closedBall x (n 2^j)`;
* the closed cube `Q.closedSet` (for the Vitali-family version of the Lebesgue differentiation theorem):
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
  j : toolkit_field% (@_root_.Library.DyadicCube.mk n)
  /-- The integer position: the lower corner is `(m i * 2^j)_i`. -/
  m : toolkit_field% (@_root_.Library.DyadicCube.mk n j)

/-- Fieldwise conversion to the migrated structure. -/
def DyadicCube.equivMigrated (n : ℕ) :
    @DyadicCube n ≃ @_root_.Library.DyadicCube n where
  toFun x := ⟨x.j, x.m⟩
  invFun x := ⟨x.j, x.m⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace DyadicCube

variable {n : ℕ}

/-- The family of dyadic cubes in a fixed dimension is countable. -/
instance : Countable (DyadicCube n) :=
  (equivMigrated n).countable_iff.mpr _root_.Library.DyadicCube.instCountable

/-- The point set of the cube: `∏_i [m_i 2^j, (m_i + 1) 2^j)`. -/
def set (Q : DyadicCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  toolkit_formula% (_root_.Library.DyadicCube.set ((equivMigrated n) Q)) presenting (
    {x | ∀ i, (Q.m i : ℝ) * 2 ^ Q.j ≤ x i ∧ x i < ((Q.m i : ℝ) + 1) * 2 ^ Q.j})

/-- The lower corner `(m_i 2^j)_i`. -/
def corner (Q : DyadicCube n) : EuclideanSpace ℝ (Fin n) :=
  toolkit_formula% (_root_.Library.DyadicCube.corner ((equivMigrated n) Q)) presenting (
    WithLp.toLp 2 fun i => (Q.m i : ℝ) * 2 ^ Q.j)

/-- `Q.corner i` equals `(Q.m i : ℝ) * 2 ^ Q.j`. -/
@[simp] theorem corner_apply (Q : DyadicCube n) (i : Fin n) :
    Q.corner i = (Q.m i : ℝ) * 2 ^ Q.j :=
  _root_.Library.DyadicCube.corner_apply ((equivMigrated n) Q) i

/-- `x` belongs to `Q.set` if and only if for every `i`, `(Q.m i : ℝ) * 2 ^ Q.j` is bounded above
by `x i` and `x i` is strictly less than `((Q.m i : ℝ) + 1) * 2 ^ Q.j`. -/
theorem mem_set_iff {Q : DyadicCube n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ Q.set ↔ ∀ i, (Q.m i : ℝ) * 2 ^ Q.j ≤ x i ∧ x i < ((Q.m i : ℝ) + 1) * 2 ^ Q.j :=
  Iff.rfl

/-- `2 ^ j` is positive. -/
theorem two_zpow_pos (j : ℤ) : (0 : ℝ) < 2 ^ j :=
  _root_.DyadicCutoff.two_zpow_pos j

/-- `Q.corner` belongs to `Q.set`. -/
theorem corner_mem_set (Q : DyadicCube n) : Q.corner ∈ Q.set :=
  _root_.Library.DyadicCube.corner_mem_set ((equivMigrated n) Q)

/-- The cube as the preimage of a product of half-open intervals under the coordinate map. -/
theorem set_eq_preimage (Q : DyadicCube n) :
    Q.set = (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
      Set.pi Set.univ fun i => Ico ((Q.m i : ℝ) * 2 ^ Q.j) (((Q.m i : ℝ) + 1) * 2 ^ Q.j) :=
  _root_.Library.DyadicCube.set_eq_preimage ((equivMigrated n) Q)

/-- `Q.set` is measurable. -/
theorem measurableSet_set (Q : DyadicCube n) : MeasurableSet Q.set :=
  _root_.Library.DyadicCube.measurableSet_set ((equivMigrated n) Q)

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

/-! ### The cube of generation `j` containing a point -/

/-- The generation-`j` dyadic cube containing `x`: `m_i = ⌊x_i / 2^j⌋`. -/
def cubeAt (j : ℤ) (x : EuclideanSpace ℝ (Fin n)) : DyadicCube n :=
  (equivMigrated n).symm (_root_.Library.DyadicCube.cubeAt j x)

/-- `(cubeAt j x).j` equals `j`. -/
@[simp] theorem cubeAt_j (j : ℤ) (x : EuclideanSpace ℝ (Fin n)) : (cubeAt j x).j = j :=
  @_root_.Library.DyadicCube.cubeAt_j n j x

/-- `(cubeAt j x).m i` equals `⌊x i / 2 ^ j⌋`. -/
@[simp] theorem cubeAt_m (j : ℤ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (cubeAt j x).m i = ⌊x i / 2 ^ j⌋ :=
  @_root_.Library.DyadicCube.cubeAt_m n j x i

/-- `x` belongs to `(cubeAt j x).set`. -/
theorem mem_cubeAt (j : ℤ) (x : EuclideanSpace ℝ (Fin n)) : x ∈ (cubeAt j x).set :=
  @_root_.Library.DyadicCube.mem_cubeAt n j x

/-- A point of `Q` determines `Q` among the cubes of its generation. -/
theorem cubeAt_eq_of_mem {Q : DyadicCube n} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.set) :
    cubeAt Q.j x = Q :=
  (equivMigrated n).injective (_root_.Library.DyadicCube.cubeAt_eq_of_mem (Q := (equivMigrated n) Q) hx)

/-- Two cubes of the same generation sharing a point are equal. -/
theorem eq_of_mem_of_mem {Q Q' : DyadicCube n} (hj : Q.j = Q'.j) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Q.set) (hx' : x ∈ Q'.set) : Q = Q' :=
  (equivMigrated n).injective (_root_.Library.DyadicCube.eq_of_mem_of_mem (Q := (equivMigrated n) Q) (Q' := (equivMigrated n) Q') hj hx hx')

/-- **Nesting**: the generation-`j` cube of `x` lies in its generation-`j'` cube for `j ≤ j'`. -/
theorem cubeAt_subset_cubeAt {j j' : ℤ} (h : j ≤ j') (x : EuclideanSpace ℝ (Fin n)) :
    (cubeAt j x).set ⊆ (cubeAt j' x).set :=
  @_root_.Library.DyadicCube.cubeAt_subset_cubeAt n j j' h x

/-- Two dyadic cubes are nested or disjoint. -/
theorem subset_or_disjoint {Q Q' : DyadicCube n} (h : Q.j ≤ Q'.j) :
    Q.set ⊆ Q'.set ∨ Disjoint Q.set Q'.set := by
  by_cases hd : Disjoint Q.set Q'.set
  · exact Or.inr hd
  · left
    obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.mp hd
    rw [← cubeAt_eq_of_mem hx, ← cubeAt_eq_of_mem hx']
    exact cubeAt_subset_cubeAt h x

/-! ### The parent cube -/

/-- The parent cube (generation `j + 1`). -/
def parent (Q : DyadicCube n) : DyadicCube n :=
  (equivMigrated n).symm (_root_.Library.DyadicCube.parent ((equivMigrated n) Q))

/-- `Q.parent.j` equals `Q.j + 1`. -/
@[simp] theorem parent_j (Q : DyadicCube n) : Q.parent.j = Q.j + 1 :=
  _root_.Library.DyadicCube.parent_j ((equivMigrated n) Q)

/-- `Q.set` is contained in `Q.parent.set`. -/
theorem set_subset_parent (Q : DyadicCube n) : Q.set ⊆ Q.parent.set :=
  _root_.Library.DyadicCube.set_subset_parent ((equivMigrated n) Q)

/-- `Q.j` is strictly less than `Q.parent.j`. -/
theorem j_lt_parent_j (Q : DyadicCube n) : Q.j < Q.parent.j :=
  _root_.Library.DyadicCube.j_lt_parent_j ((equivMigrated n) Q)

/-- `|Q̂| = 2^n |Q|`. -/
theorem volume_parent (Q : DyadicCube n) : volume Q.parent.set = 2 ^ n * volume Q.set := by
  rw [volume_set, volume_set, parent_j, zpow_add_one₀ two_ne_zero,
    ENNReal.ofReal_mul (two_zpow_pos _).le, mul_pow, ENNReal.ofReal_ofNat, mul_comm]

/-! ### Size -/

/-- Points of a cube of generation `j` are at distance at most `n 2^j`. -/
theorem norm_sub_le_of_mem {Q : DyadicCube n} {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.set)
    (hy : y ∈ Q.set) : ‖x - y‖ ≤ n * 2 ^ Q.j :=
  _root_.Library.DyadicCube.norm_sub_le_of_mem (Q := (equivMigrated n) Q) hx hy

/-! ### The closed cube -/

/-- The closed cube `∏_i [m_i 2^j, (m_i + 1) 2^j]`. -/
def closedSet (Q : DyadicCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  toolkit_formula% (_root_.Library.DyadicCube.closedSet ((equivMigrated n) Q)) presenting (
    (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        Set.pi Set.univ fun i => Icc ((Q.m i : ℝ) * 2 ^ Q.j) (((Q.m i : ℝ) + 1) * 2 ^ Q.j))

/-- `x` belongs to `Q.closedSet` if and only if for every `i`, `(Q.m i : ℝ) * 2 ^ Q.j` is bounded
above by `x i` and `x i` is bounded above by `((Q.m i : ℝ) + 1) * 2 ^ Q.j`. -/
theorem mem_closedSet_iff {Q : DyadicCube n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ Q.closedSet ↔ ∀ i, (Q.m i : ℝ) * 2 ^ Q.j ≤ x i ∧ x i ≤ ((Q.m i : ℝ) + 1) * 2 ^ Q.j :=
  _root_.Library.DyadicCube.mem_closedSet_iff (Q := (equivMigrated n) Q)

/-- The open cube `∏_i (m_i 2^j, (m_i + 1) 2^j)`. -/
def openSet (Q : DyadicCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  toolkit_formula% (_root_.Library.DyadicCube.openSet ((equivMigrated n) Q)) presenting (
    (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        Set.pi Set.univ fun i => Ioo ((Q.m i : ℝ) * 2 ^ Q.j) (((Q.m i : ℝ) + 1) * 2 ^ Q.j))

/-- `x` belongs to `Q.openSet` if and only if for every `i`, `(Q.m i : ℝ) * 2 ^ Q.j` is strictly
less than `x i` and `x i` is strictly less than `((Q.m i : ℝ) + 1) * 2 ^ Q.j`. -/
theorem mem_openSet_iff {Q : DyadicCube n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ Q.openSet ↔ ∀ i, (Q.m i : ℝ) * 2 ^ Q.j < x i ∧ x i < ((Q.m i : ℝ) + 1) * 2 ^ Q.j :=
  _root_.Library.DyadicCube.mem_openSet_iff (Q := (equivMigrated n) Q)

/-- `Q.closedSet` is closed. -/
theorem isClosed_closedSet (Q : DyadicCube n) : IsClosed Q.closedSet :=
  _root_.Library.DyadicCube.isClosed_closedSet ((equivMigrated n) Q)

/-- The open cube `∏_i (m_i 2^j, (m_i + 1) 2^j)` lies in the interior of the closed cube. -/
theorem interior_closedSet_nonempty (Q : DyadicCube n) : (interior Q.closedSet).Nonempty :=
  _root_.Library.DyadicCube.interior_closedSet_nonempty ((equivMigrated n) Q)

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

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  DyadicCube.openSet.eq_1
  DyadicCube.parent.eq_1
  DyadicCube.set.eq_1
