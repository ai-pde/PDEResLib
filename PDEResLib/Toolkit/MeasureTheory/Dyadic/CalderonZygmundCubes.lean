import PDEResLib.Toolkit.MeasureTheory.Dyadic.DyadicCubes
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Log
import PDEResLib.Toolkit.DeclarationCompatibility
import PDEResLib.Toolkit.MeasureTheory.DyadicCubes.Library.DyadicCubes

/-!
# Calderón–Zygmund cubes

Let `f : ℝⁿ → ℂ` be integrable and `λ > 0`. A **Calderón–Zygmund cube** at height `λ` is a dyadic cube
`Q` with `∫_Q |f| > λ|Q|` all of whose strict dyadic ancestors `Q'` have `∫_{Q'} |f| ≤ λ|Q'|`
(`CalderonZygmund.IsCZCube`). The family `czCubes f λ` of these cubes is countable and pairwise
disjoint (`czCubes_pairwiseDisjoint`), each satisfies `∫_Q |f| ≤ 2^n λ |Q|` (`lintegral_le_of_mem_czCubes`,
via the parent cube), their total measure is at most `‖f‖₁/λ` (`tsum_volume_czCubes_le`,
`volume_czSet_le`), every dyadic cube with `∫_Q |f| > λ|Q|` lies in one of them
(`exists_mem_czCubes_of_lt`, for `n ≥ 1`: the maximal ancestor exists because `|Q| → ∞` with the
generation), and `|f| ≤ λ` a.e. outside their union `Ω = czSet f λ` (`ae_enorm_le_of_notMem_czSet`).

The last statement is the **Lebesgue differentiation theorem along dyadic cubes**: it is derived from
Mathlib's `VitaliFamily.ae_tendsto_lintegral_div` for the Vitali family `Vitali.vitaliFamily volume C _`,
whose `setsAt x` contains every closed set `a ⊆ closedBall x r` with `|closedBall x (3r)| ≤ C |a|` — in
particular the closed dyadic cubes containing `x` (`closedCubes_tendsto_filterAt`).
-/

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

theorem pairwise_disjoint_czCubes_subtype :
    Pairwise fun Q Q' : czCubes f l => Disjoint (Q : DyadicCube n).set (Q' : DyadicCube n).set :=
  fun Q Q' hne => czCubes_pairwiseDisjoint Q.2 Q'.2 fun h => hne (Subtype.ext h)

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

/-! ### Maximal ancestors -/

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

/-! ### Lebesgue differentiation along dyadic cubes -/

/-- The doubling constant used for the Vitali family: `C = (3n)^n |B(0,1)| + 3^n`. -/
def vitaliConst (n : ℕ) : ℝ≥0 :=
  toolkit_unfold% (_root_.Library.CalderonZygmund.vitaliConst n)

/-- The Vitali family of closed sets comparable to balls in `ℝⁿ`. -/
def vitaliFamily (n : ℕ) : VitaliFamily (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  toolkit_unfold% (_root_.Library.CalderonZygmund.vitaliFamily n)

/-- The closed dyadic cubes of generation `-j` containing `x` converge to `x` in the Vitali family. -/
theorem closedCubes_tendsto_filterAt (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun j : ℕ => (DyadicCube.cubeAt (-(j : ℤ)) x).closedSet) atTop
      ((vitaliFamily n).filterAt x) :=
  _root_.Library.CalderonZygmund.closedCubes_tendsto_filterAt x

/-- **Lebesgue differentiation along dyadic cubes**: for a.e. `x`, the averages of `‖f‖` over the
closed dyadic cubes of generation `-j` containing `x` converge to `‖f x‖`. -/
theorem ae_tendsto_closedSet_cubeAt (hf : Integrable f) :
    ∀ᵐ x, Tendsto (fun j : ℕ => (∫⁻ y in (DyadicCube.cubeAt (-(j : ℤ)) x).closedSet, ‖f y‖ₑ) /
      volume (DyadicCube.cubeAt (-(j : ℤ)) x).closedSet) atTop (𝓝 ‖f x‖ₑ) :=
  _root_.Library.CalderonZygmund.ae_tendsto_closedSet_cubeAt hf

/-- **The good part is bounded**: `‖f‖ ≤ l` a.e. outside `Ω` (for `n ≥ 1`). -/
theorem ae_enorm_le_of_notMem_czSet (hn : 0 < n) (hf : Integrable f) (hl : 0 < l) :
    ∀ᵐ x, x ∉ czSet f l → ‖f x‖ₑ ≤ ENNReal.ofReal l := by
  filter_upwards [ae_tendsto_closedSet_cubeAt hf] with x hx hxΩ
  refine le_of_tendsto' hx fun j => ?_
  rw [DyadicCube.setLIntegral_closedSet, DyadicCube.volume_closedSet]
  exact ENNReal.div_le_of_le_mul (lintegral_cubeAt_le_of_notMem_czSet hn hf hl hxΩ _)

end CalderonZygmund

end

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  CalderonZygmund.vitaliConst.eq_1
