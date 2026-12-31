import PDEResLib.Toolkit.FunctionSpaces.BMO.Hardy.MeanZero
import PDEResLib.Toolkit.MeasureTheory.Dyadic.CalderonZygmundDecomposition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Atomic decomposition of `L²` functions by iterated Calderón–Zygmund decompositions

Let `h` be a bounded real function supported in the cube `Q₀ = cube 0 R`, `R = 2^k`, with `∫ h = 0`.
We show that `h` is a sum of bounded mean-zero pieces on cubes, `h = Σ_i φ_i`, with
`Σ_i B_i |Q_i| ≤ C(n, R) ‖h‖₂`, where `|φ_i| ≤ B_i` on the cube `Q_i`. Stated for an abstract
size functional `P` (`AtomicGauge`: controlled on bounded mean-zero pieces, subadditive, countably
subadditive over disjoint dyadic pieces), this gives `‖h‖_{H¹} ≤ C ‖h‖₂` for the atomic Hardy
space (`AtomicGauge.le_sqrt_integral_sq`).

## Proof

For heights `l_j = 2^j l₀` let `g_j` be the Calderón–Zygmund good part of `h` at height `l_j`
(pde_ai's `CalderonZygmund.goodPart`, real part; `czGood`). Then `|g_j| ≤ 2^n l_j`, `g_j = h` for
`l_j ≥ ‖h‖_∞`, and `g_0` is a bounded mean-zero function on `cube 0 (2R)` when `l₀ ≥ ⨍_{Q₀} |h|`.
The Calderón–Zygmund cubes at height `l_{j+1}` refine those at height `l_j`, so
`g_{j+1} − g_j` vanishes off the cubes `Q` at height `l_j` and has mean zero on each of them, with
`|g_{j+1} − g_j| ≤ 3 · 2^n l_j`. Finally `|Q| ≤ l_j^{−2} ∫_Q h²` for a Calderón–Zygmund cube
(`l_j |Q| < ∫_Q |h| ≤ l_j |Q| / 2 + (2 l_j)^{−1} ∫_Q h²`), so the pieces at height `l_j` have total
size `≲ l_j^{−1} ∫ h²`, a geometric series in `j`. With `l₀ = (∫ h² / |Q₀|)^{1/2}` the total is
`≲ R^{n/2} ‖h‖₂`.
-/

open MeasureTheory Set CalderonZygmund
open scoped ENNReal

noncomputable section

namespace BMO

variable {n : ℕ}

/-! ### The real good part -/

/-- The complexification of a real function, the input of pde_ai's Calderón–Zygmund machinery. -/
def cplx (h : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ (h y : ℂ)

/-- The (real) Calderón–Zygmund good part of `h` at height `l`. -/
def czGood (h : EuclideanSpace ℝ (Fin n) → ℝ) (l : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (goodPart (cplx h) l x).re

variable {h : EuclideanSpace ℝ (Fin n) → ℝ} {l : ℝ}

/-- The complex-valued copy of a real function has the same norm. -/
theorem enorm_cplx (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖cplx h x‖ₑ = ‖h x‖ₑ := by
  simp [cplx, eNorm_eq_nnNorm]

/-- The complex-valued copy of an integrable function is integrable. -/
theorem integrable_cplx (hh : Integrable h) : Integrable (cplx h) := hh.ofReal

/-- The good part of the Calderón–Zygmund decomposition is integrable. -/
theorem integrable_czGood (hh : Integrable h) (l : ℝ) : Integrable (czGood h l) :=
  (integrable_goodPart (integrable_cplx hh)).re

/-- Outside the Calderón–Zygmund set, the good part equals the function. -/
theorem czGood_of_notMem {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ czSet (cplx h) l) :
    czGood h l x = h x := by
  rw [czGood, goodPart_of_notMem hx, cplx, Complex.ofReal_re]

/-- The good part at height `l` is bounded by `2ⁿ l` almost everywhere. -/
theorem ae_abs_czGood_le (hn : 0 < n) (hh : Integrable h) (hl : 0 < l) :
    ∀ᵐ x, |czGood h l x| ≤ 2 ^ n * l := by
  filter_upwards [ae_enorm_goodPart_le hn (integrable_cplx hh) hl] with x hx
  refine (Complex.abs_re_le_norm _).trans ?_
  have := ENNReal.toReal_mono (by finiteness) hx
  simpa [ENNReal.toReal_mul, hl.le] using this

/-- `∫_E g = ∫_E h` over every measurable `E` that does not split a Calderón–Zygmund cube. -/
theorem setIntegral_czGood (hh : Integrable h) {E : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : ∀ Q ∈ czCubes (cplx h) l, Q.set ⊆ E ∨ Disjoint Q.set E) :
    ∫ x in E, czGood h l x = ∫ x in E, h x := by
  have hc := integrable_cplx hh
  have hb : ∫ x in E, (cplx h x - goodPart (cplx h) l x) = 0 := by
    simp_rw [sub_goodPart_eq_tsum_badPart]
    rw [integral_tsum (fun Q ↦ (integrable_badPart hc _).aestronglyMeasurable.restrict)]
    · refine (tsum_congr fun Q ↦ ?_).trans tsum_zero
      rcases hcomp _ Q.property with hQE | hQE
      · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
          badPart_of_notMem fun hxQ ↦ hx (hQE hxQ), integral_badPart]
      · exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
          badPart_of_notMem fun hxQ ↦ hQE.notMem_of_mem_left hxQ hx
    · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hc.hasFiniteIntegral.ne)
        ((tsum_le_tsum fun Q ↦ setLIntegral_le_lintegral _ _).trans
          tsum_lintegral_enorm_badPart_le)
  have hg : ∫ x in E, goodPart (cplx h) l x = ∫ x in E, cplx h x := by
    rw [integral_sub hc.integrableOn (integrable_goodPart hc).integrableOn, sub_eq_zero] at hb
    exact hb.symm
  have hre := congrArg Complex.re hg
  have h1 := integral_re (𝕜 := ℂ) (μ := volume.restrict E)
    (integrable_goodPart (l := l) hc).integrableOn
  simp only [RCLike.re_to_complex] at h1
  rw [← h1] at hre
  simp only [cplx, integral_complex_ofReal, Complex.ofReal_re] at hre
  exact hre

/-! ### Nesting and location of the Calderón–Zygmund cubes -/

/-- Calderón–Zygmund cubes at a larger height lie in Calderón–Zygmund cubes at a smaller one. -/
theorem exists_czCube_superset (hn : 0 < n) (hh : Integrable h) {l l' : ℝ} (hl : 0 < l)
    (hll' : l ≤ l') {Q' : DyadicCube n} (hQ' : Q' ∈ czCubes (cplx h) l') :
    ∃ Q ∈ czCubes (cplx h) l, Q'.set ⊆ Q.set :=
  exists_mem_czCubes_of_lt hn.ne' (integrable_cplx hh) hl
    ((mul_le_mul_left (ENNReal.ofReal_le_ofReal hll') _).trans_lt hQ'.1)

/-- A Calderón–Zygmund cube at a larger height lies in, or is disjoint from, each cube at a smaller
height. -/
theorem subset_or_disjoint_of_mem_czCubes (hn : 0 < n) (hh : Integrable h) {l l' : ℝ}
    (hl : 0 < l) (hll' : l ≤ l') {Q Q' : DyadicCube n} (hQ : Q ∈ czCubes (cplx h) l)
    (hQ' : Q' ∈ czCubes (cplx h) l') : Q'.set ⊆ Q.set ∨ Disjoint Q'.set Q.set := by
  obtain ⟨Q'', hQ'', hsub⟩ := exists_czCube_superset hn hh hl hll' hQ'
  by_cases he : Q'' = Q
  · exact Or.inl (he ▸ hsub)
  · exact Or.inr ((czCubes_pairwiseDisjoint hQ'' hQ he).mono_left hsub)

/-- The Calderón–Zygmund sets decrease as the height increases. -/
theorem czSet_anti (hn : 0 < n) (hh : Integrable h) {l l' : ℝ} (hl : 0 < l) (hll' : l ≤ l') :
    czSet (cplx h) l' ⊆ czSet (cplx h) l := fun x hx ↦ by
  obtain ⟨Q', hQ', hxQ'⟩ := mem_czSet_iff.mp hx
  obtain ⟨Q, hQ, hsub⟩ := exists_czCube_superset hn hh hl hll' hQ'
  exact set_subset_czSet hQ (hsub hxQ')

/-- A dyadic cube lies in the open cube centred at its corner with half-side its side. -/
theorem DyadicCube.set_subset_cube (Q : DyadicCube n) : Q.set ⊆ cube Q.corner (2 ^ Q.j) :=
  fun x hx i ↦ by
    obtain ⟨h1, h2⟩ := hx i
    rw [DyadicCube.corner_apply, abs_lt]
    constructor <;> nlinarith [DyadicCube.two_zpow_pos Q.j]

/-- The cube with half-side `2^j` centred at a corner of a dyadic cube `Q` has volume `2ⁿ |Q|`. -/
theorem volume_real_cube_corner (Q : DyadicCube n) :
    volume.real (cube Q.corner (2 ^ Q.j)) = 2 ^ n * volume.real Q.set := by
  rw [volume_real_cube _ (DyadicCube.two_zpow_pos Q.j).le, measureReal_def,
    DyadicCube.volume_set, ← ENNReal.ofReal_pow (DyadicCube.two_zpow_pos Q.j).le,
    ENNReal.toReal_ofReal (by positivity), mul_pow]

/-- **Location**: if `h` vanishes off `cube 0 R`, `R = 2^k`, and `∫ |h| ≤ l (2R)ⁿ`, then the
Calderón–Zygmund cubes at height `l` lie in `cube 0 (2R)` (a cube meeting `cube 0 R` is either
small, hence inside `cube 0 (2R)`, or of volume `≥ (2R)ⁿ`, hence of average `≤ l`). -/
theorem czCube_subset_cube {k : ℤ} (hh : Integrable h)
    (hsupp : Function.support h ⊆ cube 0 (2 ^ k)) (hI : ∫ x, |h x| ≤ l * (2 * 2 ^ k) ^ n)
    {Q : DyadicCube n} (hQ : Q ∈ czCubes (cplx h) l) : Q.set ⊆ cube 0 (2 * 2 ^ k) := by
  have hQ1 := hQ.1
  simp_rw [enorm_cplx] at hQ1
  have hR := DyadicCube.two_zpow_pos k
  rcases le_or_gt Q.j k with hj | hj
  · -- some point of `Q` lies in `cube 0 R`
    obtain ⟨z, hzQ, hz⟩ : ∃ z ∈ Q.set, h z ≠ 0 := by
      by_contra! h0
      rw [setLIntegral_congr_fun Q.measurableSet_set (g := fun _ ↦ 0) fun x hx ↦ by
        simp only [h0 x hx, eNorm_zero], lintegral_zero] at hQ1
      exact not_lt_zero hQ1
    have hzR := hsupp hz
    have hside : (2 : ℝ) ^ Q.j ≤ 2 ^ k := zpow_le_zpow_right₀ one_le_two hj
    intro x hx i
    obtain ⟨hx1, hx2⟩ := hx i
    obtain ⟨hz1, hz2⟩ := hzQ i
    have := hzR i
    simp only [PiLp.zero_apply, sub_zero, abs_lt] at this ⊢
    constructor <;> nlinarith
  · exfalso
    have hside : 2 * (2 : ℝ) ^ k ≤ 2 ^ Q.j := by
      rw [← zpow_one_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ one_le_two (by omega)
    have hl : 0 ≤ l := by
      by_contra! hl
      have : l * (2 * 2 ^ k) ^ n < 0 := mul_neg_of_neg_of_pos hl (by positivity)
      have : 0 ≤ ∫ x, |h x| := integral_nonneg fun x ↦ abs_nonneg (h x)
      linarith
    refine hQ1.not_ge ((setLIntegral_le_lintegral _ _).trans ?_)
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hh, DyadicCube.volume_set,
      ← ENNReal.ofReal_pow (DyadicCube.two_zpow_pos Q.j).le, ← ENNReal.ofReal_mul hl]
    refine ENNReal.ofReal_le_ofReal (hI.trans' ?_ |>.trans ?_)
    · simp only [Real.norm_eq_abs, le_refl]
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hside n) hl

/-! ### Size of the Calderón–Zygmund cubes -/

/-- `|Q| ≤ l⁻² ∫_Q h²` for a Calderón–Zygmund cube at height `l > 0`, from
`l |Q| < ∫_Q |h| ≤ l |Q| / 2 + (2l)⁻¹ ∫_Q h²`. -/
theorem volume_real_le_of_mem_czCubes (hh : Integrable h) (hh2 : Integrable fun x ↦ h x ^ 2)
    (hl : 0 < l) {Q : DyadicCube n} (hQ : Q ∈ czCubes (cplx h) l) :
    volume.real Q.set ≤ l⁻¹ ^ 2 * ∫ x in Q.set, h x ^ 2 := by
  have hQ1 := hQ.1
  simp_rw [enorm_cplx] at hQ1
  have hQf : volume Q.set ≠ ⊤ := Q.volume_set_ne_top
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hh.integrableOn, ← ofReal_measureReal hQf,
    ← ENNReal.ofReal_mul hl.le, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at hQ1
  have hc : IntegrableOn (fun _ ↦ l / 2) Q.set := integrableOn_const hQf
  have hamgm : ∫ x in Q.set, ‖h x‖ ≤ ∫ x in Q.set, (l / 2 + (2 * l)⁻¹ * h x ^ 2) := by
    refine integral_mono hh.integrableOn.norm (hc.add (hh2.integrableOn.const_mul _)) fun x ↦ ?_
    have : 0 ≤ (‖h x‖ - l) ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs] at this ⊢
    rw [← sq_abs (h x)]
    field_simp
    nlinarith
  rw [integral_add hc (hh2.integrableOn.const_mul _), integral_const,
    integral_const_mul, smul_eq_mul, measureReal_restrict_apply_univ] at hamgm
  have key : l ^ 2 * volume.real Q.set ≤ ∫ x in Q.set, h x ^ 2 := by
    have h1 := hQ1.trans_le hamgm
    field_simp at h1
    nlinarith
  rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  linarith

/-- **Total volume** of the Calderón–Zygmund cubes: `Σ_Q |Q| ≤ l⁻² ∫ h²`. -/
theorem summable_volume_real_czCubes (hh : Integrable h) (hh2 : Integrable fun x ↦ h x ^ 2)
    (hl : 0 < l) :
    Summable (fun Q : czCubes (cplx h) l ↦ volume.real (Q : DyadicCube n).set) ∧
      ∑' Q : czCubes (cplx h) l, volume.real (Q : DyadicCube n).set ≤
        l⁻¹ ^ 2 * ∫ x, h x ^ 2 := by
  have hsum :=
    hasSum_integral_iUnion (fun Q : czCubes (cplx h) l ↦ (Q : DyadicCube n).measurableSet_set)
    pairwise_disjoint_czCubes_subtype hh2.integrableOn
  have hle : ∀ Q : czCubes (cplx h) l,
      volume.real (Q : DyadicCube n).set ≤ l⁻¹ ^ 2 * ∫ x in (Q : DyadicCube n).set, h x ^ 2 :=
    fun Q ↦ volume_real_le_of_mem_czCubes hh hh2 hl Q.property
  have hs : Summable (fun Q : czCubes (cplx h) l ↦ volume.real (Q : DyadicCube n).set) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hle (hsum.summable.mul_left _)
  refine ⟨hs, (hs.tsum_le_tsum hle (hsum.summable.mul_left _)).trans ?_⟩
  rw [tsum_mul_left, hsum.tsum_eq]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hh2 (ae_of_all _ fun x ↦ sq_nonneg _))
    (by positivity)

/-- A dyadic cube of generation `j` has volume `(2^j)ⁿ`. -/
theorem DyadicCube.volume_real_set (Q : DyadicCube n) : volume.real Q.set =
    ((2 : ℝ) ^ Q.j) ^ n := by
  rw [measureReal_def, DyadicCube.volume_set, ← ENNReal.ofReal_pow (DyadicCube.two_zpow_pos _).le,
    ENNReal.toReal_ofReal (by positivity)]

/-! ### Atomic gauges -/

/-- A size functional `P f X` ("`f` has size at most `X`") which is at most `B (2r)ⁿ` on functions
bounded by `B` with mean zero on `cube c r`, subadditive, monotone, insensitive to null sets, and
countably subadditive over disjoint dyadic pieces. The atomic `H¹` norm is the example. -/
structure AtomicGauge (P : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ → Prop) : Prop where
  /-- For every `φ c r B`, if `BddMeanZero φ c r B`, then `P φ (B * (2 * r) ^ n)`. -/
  piece : ∀ φ c r B, BddMeanZero φ c r B → P φ (B * (2 * r) ^ n)
  /-- Adding two functions adds their admissible bounds. -/
  add : ∀ f g X Y, P f X → P g Y → P (f + g) (X + Y)
  /-- The bound is preserved by almost-everywhere equality of functions and by increasing the
  bound. -/
  mono : ∀ f g X Y, f =ᵐ[volume] g → X ≤ Y → P f X → P g Y
  /-- For an integrable function supported on a pairwise disjoint family of dyadic cubes, summable
  bounds on its restrictions give a bound on the whole function by their sum. -/
  tsum : ∀ (S : Set (DyadicCube n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) (X : DyadicCube n → ℝ),
    S.PairwiseDisjoint DyadicCube.set → Integrable f → (∀ x, (∀ Q ∈ S, x ∉ Q.set) → f x = 0) →
    (∀ Q ∈ S, P (Q.set.indicator f) (X Q)) → Summable (fun Q : S ↦ X Q) →
    P f (∑' Q : S, X Q)

namespace AtomicGauge

variable {P : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ → Prop}

/-- The zero function has zero cost in every atomic gauge. -/
theorem zero (hP : AtomicGauge P) : P 0 0 := by
  simpa using hP.piece 0 0 1 0 ⟨one_pos, aestronglyMeasurable_const, by simp,
    ae_of_all _ fun _ ↦ by simp, by simp⟩

/-- The atomic gauge of a finite sum is bounded by the sum of the component costs. -/
theorem sum_range (hP : AtomicGauge P) {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {X : ℕ → ℝ}
    (h : ∀ j, P (f j) (X j)) (K : ℕ) :
    P (∑ j ∈ Finset.range K, f j) (∑ j ∈ Finset.range K, X j) := by
  induction K with
  | zero => simpa using hP.zero
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact hP.add _ _ _ _ ih (h K)

end AtomicGauge

/-- The constant `7 · 8ⁿ Rⁿ / (2R)^{n/2}`, `R = 2^k`, of `AtomicGauge.le_sqrt_integral_sq`. -/
def czConst (n : ℕ) (k : ℤ) : ℝ := 7 * 8 ^ n * ((2 : ℝ) ^ k) ^ n / Real.sqrt ((2 * 2 ^ k) ^ n)

/-- **`L²` functions are atomic**: a bounded mean-zero `h` supported in `cube 0 (2^k)` has
`P h ≤ czConst n k · ‖h‖₂` for every atomic gauge `P`. -/
theorem AtomicGauge.le_sqrt_integral_sq {P : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ → Prop}
    (hP : AtomicGauge P) (hn : 0 < n) (k : ℤ) (hh : Integrable h) {M : ℝ}
    (hM : ∀ᵐ x, |h x| ≤ M) (hsupp : Function.support h ⊆ cube 0 (2 ^ k))
    (hmean : ∫ x, h x = 0) : P h (czConst n k * Real.sqrt (∫ x, h x ^ 2)) := by
  set R : ℝ := 2 ^ k
  have hR : 0 < R := DyadicCube.two_zpow_pos k
  set V : ℝ := (2 * R) ^ n
  have hV : 0 < V := by positivity
  have hh2 : Integrable fun x ↦ h x ^ 2 := by
    simpa [pow_two] using hh.bdd_mul hh.aestronglyMeasurable (c := M)
      (hM.mono fun x hx ↦ by rwa [Real.norm_eq_abs])
  set A := ∫ x, h x ^ 2
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg _
  rcases hA.eq_or_lt with hA0 | hApos
  · have h0 : (fun x ↦ h x ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hh2).mp hA0.symm
    refine hP.mono 0 h 0 _ (h0.mono fun x hx ↦ ?_) (by rw [← hA0, Real.sqrt_zero, mul_zero])
      hP.zero
    exact (pow_eq_zero_iff two_ne_zero).mp hx |>.symm
  -- the heights `l_j = 2^j l₀`, `l₀ = (A / V)^{1/2}`
  set l₀ := Real.sqrt (A / V)
  have hl₀ : 0 < l₀ := Real.sqrt_pos.mpr (div_pos hApos hV)
  have hl₀sq : A = l₀ ^ 2 * V := by
    rw [Real.sq_sqrt (div_pos hApos hV).le, div_mul_cancel₀ _ hV.ne']
  set lv : ℕ → ℝ := fun j ↦ 2 ^ j * l₀
  have hlv : ∀ j, 0 < lv j := fun j ↦ by positivity
  have hlv_mono : ∀ j, lv j ≤ lv (j + 1) := fun j ↦ by
    simp only [lv, pow_succ]; nlinarith [pow_pos (two_pos (α := ℝ)) j]
  set G : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun j ↦ czGood h (lv j)
  -- `⨍_{cube 0 R} |h| ≤ l₀`, by `|h| ≤ l₀ / 2 + h² / (2 l₀)`
  have hI : ∫ x, |h x| ≤ l₀ * V := by
    have hc : IntegrableOn (fun _ ↦ l₀ / 2) (cube (0 : EuclideanSpace ℝ (Fin n)) R) :=
      integrableOn_const (volume_cube_lt_top 0 hR.le).ne
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [Function.notMem_support.mp fun h' ↦ hx (hsupp h'), abs_zero]]
    calc ∫ x in cube 0 R, |h x|
        ≤ ∫ x in cube 0 R, (l₀ / 2 + (2 * l₀)⁻¹ * h x ^ 2) := by
          refine integral_mono hh.integrableOn.abs (hc.add (hh2.integrableOn.const_mul _))
            fun x ↦ ?_
          have : 0 ≤ (|h x| - l₀) ^ 2 := sq_nonneg _
          rw [← sq_abs (h x)]
          field_simp
          nlinarith
      _ ≤ l₀ / 2 * V + (2 * l₀)⁻¹ * A := by
          rw [integral_add hc (hh2.integrableOn.const_mul _), integral_const, smul_eq_mul,
            measureReal_restrict_apply_univ, volume_real_cube 0 hR.le, integral_const_mul,
            mul_comm ((2 * R) ^ n)]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hh2 (ae_of_all _ fun x ↦ sq_nonneg _)) (by positivity))
      _ = l₀ * V := by rw [hl₀sq]; field_simp; ring
  have hIj : ∀ j, ∫ x, |h x| ≤ lv j * (2 * R) ^ n := fun j ↦
    hI.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hl₀.le (one_le_pow₀ one_le_two))
      hV.le)
  have hcube : ∀ j, ∀ Q ∈ czCubes (cplx h) (lv j), Q.set ⊆ cube 0 (2 * R) := fun j _ hQ ↦
    czCube_subset_cube hh hsupp (hIj j) hQ
  -- at a height above `M` there are no cubes
  obtain ⟨K, hK⟩ : ∃ K : ℕ, M ≤ lv K := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (M / l₀) one_lt_two
    exact ⟨K, ((div_lt_iff₀ hl₀).mp hK).le⟩
  have hGK : G K = h := funext fun x ↦ czGood_of_notMem fun hx ↦ by
    obtain ⟨Q, hQ, -⟩ := mem_czSet_iff.mp hx
    have hQ1 := hQ.1
    simp_rw [enorm_cplx] at hQ1
    refine hQ1.not_ge ?_
    calc ∫⁻ x in Q.set, ‖h x‖ₑ ≤ ∫⁻ _ in Q.set, ENNReal.ofReal M :=
          lintegral_mono_ae ((ae_restrict_of_ae hM).mono fun x hx ↦ by
            rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hx)
      _ ≤ ENNReal.ofReal (lv K) * volume Q.set := by
          rw [setLIntegral_const]; gcongr
  have htel : G 0 + ∑ j ∈ Finset.range K, (G (j + 1) - G j) = h := by
    rw [Finset.sum_range_sub, ← hGK, add_sub_cancel]
  -- the piece `g_0`
  have hG0 : BddMeanZero (G 0) 0 (2 * R) (2 ^ n * lv 0) := by
    refine ⟨by positivity, (integrable_czGood hh _).aestronglyMeasurable, fun x hx ↦ ?_,
      ae_abs_czGood_le hn hh (hlv 0), ?_⟩
    · by_contra hxc
      have hxΩ : x ∉ czSet (cplx h) (lv 0) := fun h' ↦ by
        obtain ⟨Q, hQ, hxQ⟩ := mem_czSet_iff.mp h'
        exact hxc (hcube 0 Q hQ hxQ)
      have hx0 : h x = 0 := Function.notMem_support.mp fun hs ↦
        hxc (cube_mono 0 (by linarith) (hsupp hs))
      exact hx (show czGood h (lv 0) x = 0 by rw [czGood_of_notMem hxΩ, hx0])
    · have := setIntegral_czGood (l := lv 0) hh (E := Set.univ)
        fun Q _ ↦ Or.inl (Set.subset_univ _)
      rwa [setIntegral_univ, setIntegral_univ, hmean] at this
  -- the pieces at height `l_j`
  set X : ℕ → DyadicCube n → ℝ := fun j Q ↦ 3 * 2 ^ n * lv j * (2 * 2 ^ Q.j) ^ n
  have hvol := fun j ↦ summable_volume_real_czCubes hh hh2 (hlv j)
  have hXeq : ∀ j (Q : DyadicCube n),
      X j Q = 3 * 2 ^ n * lv j * 2 ^ n * volume.real Q.set := fun j Q ↦ by
    rw [DyadicCube.volume_real_set]; simp only [X]; ring
  have hD : ∀ j, P (G (j + 1) - G j) (∑' Q : czCubes (cplx h) (lv j), X j Q) := fun j ↦ by
    have hl := hlv j
    refine hP.tsum _ _ _ czCubes_pairwiseDisjoint
      ((integrable_czGood hh _).sub (integrable_czGood hh _)) (fun x hx ↦ ?_) (fun Q hQ ↦ ?_) ?_
    · have hxΩ : x ∉ czSet (cplx h) (lv j) := fun h' ↦ by
        obtain ⟨Q, hQ, hxQ⟩ := mem_czSet_iff.mp h'
        exact hx Q hQ hxQ
      simp only [Pi.sub_apply, G]
      rw [czGood_of_notMem hxΩ, czGood_of_notMem fun h' ↦
        hxΩ (czSet_anti hn hh hl (hlv_mono j) h'), sub_self]
    · refine hP.piece _ _ _ _ ⟨DyadicCube.two_zpow_pos _,
        ((integrable_czGood hh _).sub (integrable_czGood hh _)).aestronglyMeasurable.indicator
          Q.measurableSet_set,
        Set.support_indicator_subset.trans (DyadicCube.set_subset_cube Q), ?_, ?_⟩
      · filter_upwards [ae_abs_czGood_le hn hh (hlv (j + 1)), ae_abs_czGood_le hn hh hl]
          with x h1 h2
        by_cases hxQ : x ∈ Q.set
        · rw [Set.indicator_of_mem hxQ]
          have : lv (j + 1) = 2 * lv j := by simp only [lv, pow_succ]; ring
          calc |(G (j + 1) - G j) x| ≤ |G (j + 1) x| + |G j x| := abs_sub _ _
            _ ≤ 2 ^ n * lv (j + 1) + 2 ^ n * lv j := add_le_add h1 h2
            _ = 3 * 2 ^ n * lv j := by rw [this]; ring
        · rw [Set.indicator_of_notMem hxQ, abs_zero]; positivity
      · rw [integral_indicator Q.measurableSet_set]
        simp only [Pi.sub_apply, G]
        rw [integral_sub
          (integrable_czGood hh _).integrableOn (integrable_czGood hh _).integrableOn,
          setIntegral_czGood hh fun Q' hQ' ↦
            subset_or_disjoint_of_mem_czCubes hn hh hl (hlv_mono j) hQ hQ',
          setIntegral_czGood hh fun Q' hQ' ↦
            subset_or_disjoint_of_mem_czCubes hn hh hl le_rfl hQ hQ', sub_self]
    · simp_rw [hXeq]
      exact (hvol j).1.mul_left _
  have hXle : ∀ j, ∑' Q : czCubes (cplx h) (lv j), X j Q ≤ 3 * 4 ^ n * A / lv j := fun j ↦ by
    simp_rw [hXeq]
    rw [tsum_mul_left]
    calc 3 * 2 ^ n * lv j * 2 ^ n * ∑' Q :
      czCubes (cplx h) (lv j), volume.real (Q : DyadicCube n).set
        ≤ 3 * 2 ^ n * lv j * 2 ^ n * ((lv j)⁻¹ ^ 2 * A) :=
          mul_le_mul_of_nonneg_left (hvol j).2 (by have := hlv j; positivity)
      _ = 3 * 4 ^ n * A / lv j := by
          have := (hlv j).ne'
          rw [show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
          field_simp
  -- assembling
  have htot := hP.add _ _ _ _ (hP.piece _ _ _ _ hG0) (hP.sum_range hD K)
  rw [htel] at htot
  refine hP.mono _ _ _ _ (ae_of_all _ fun _ ↦ rfl) ?_ htot
  have hgeom : ∑ j ∈ Finset.range K, ∑' Q : czCubes (cplx h) (lv j), X j Q ≤
      6 * 4 ^ n * A / l₀ := by
    calc ∑ j ∈ Finset.range K, ∑' Q : czCubes (cplx h) (lv j), X j Q
        ≤ ∑ j ∈ Finset.range K, 3 * 4 ^ n * A / l₀ * (1 / 2) ^ j :=
          Finset.sum_le_sum fun j _ ↦ (hXle j).trans_eq (by
            simp only [lv]; field_simp; rw [← mul_pow]; norm_num)
      _ = 3 * 4 ^ n * A / l₀ * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
      _ ≤ 3 * 4 ^ n * A / l₀ * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le K) (by positivity)
      _ = 6 * 4 ^ n * A / l₀ := by ring
  have hsqrt : Real.sqrt A = l₀ * Real.sqrt V := by
    rw [hl₀sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl₀.le]
  have hsV : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  calc 2 ^ n * lv 0 * (2 * (2 * R)) ^ n + ∑ j ∈ Finset.range K, ∑' Q :
    czCubes (cplx h) (lv j), X j Q
      ≤ 2 ^ n * lv 0 * (2 * (2 * R)) ^ n + 6 * 4 ^ n * A / l₀ := by gcongr
    _ = czConst n k * Real.sqrt A := by
        have e1 : czConst n k * Real.sqrt A = 7 * 8 ^ n * R ^ n * l₀ := by
          rw [czConst, hsqrt]
          field_simp
          rw [mul_comm ((2 : ℝ) ^ k) 2]
          change R ^ n * Real.sqrt V = Real.sqrt V * R ^ n
          ring
        have e2 : 6 * 4 ^ n * A / l₀ = 6 * 4 ^ n * l₀ * V := by
          rw [hl₀sq]; field_simp
        rw [e1, e2]
        simp only [lv, V, pow_zero, one_mul, mul_pow]
        rw [show (8 : ℝ) ^ n = 2 ^ n * 2 ^ n * 2 ^ n by rw [← mul_pow, ← mul_pow]; norm_num,
          show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
        ring

end BMO
