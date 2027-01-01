import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Functions of bounded mean oscillation

On `ℝⁿ = EuclideanSpace ℝ (Fin n)`, for `f` with values in a Banach space `F`, the **mean
oscillation** of `f` over a set `s` is `⨍_s |f − f_s|`, and the **BMO seminorm** on a set `Ω` is
the supremum of the mean oscillations over the open cubes `Q ⊆ Ω` (axis-parallel; `cube c r` has
centre `c` and half-side `r`). `Ω = univ` gives `BMO(ℝⁿ)`. Balls give an equivalent seminorm
(`meanOsc_ball_le`).

## Main definitions

* `BMO.cube c r`, `BMO.meanOsc f s`, `BMO.seminormOn Ω f`, `BMO.seminorm f`;
* `BMO.MemBMOOn Ω f` — integrable on every cube in `Ω`, with finite seminorm; `BMO.MemBMO f`.

## Main statements

* `meanOsc_le_two_mul` — `⨍_s |f − f_s| ≤ 2 ⨍_s |f − a|` for every constant `a`;
* seminorm algebra: `seminormOn_mono`, `seminormOn_add_le`, `seminormOn_smul`,
  `seminormOn_add_const`, `seminormOn_congr_ae`; invariance under translations and dilations;
* `seminormOn_le_of_ae_norm_le`, `memBMOOn_of_ae_norm_le` — `L^∞ ⊂ BMO`, `‖f‖_BMO ≤ 2 ‖f‖_∞`;
* `meanOsc_ball_le` — mean oscillation over balls is controlled by the (cube) BMO seminorm;
* `seminormOn_le_liminf` — lower semicontinuity under `L¹_loc` convergence;
* `BMO.Space n F` — `BMO(ℝⁿ)` (a.e.-classes) with its seminorm; `seminorm_eq_zero_iff`: the null
  elements are the a.e. constants;
* `BMO.Quot n F` — **BMO modulo constants** (the separation quotient), a Banach space
  (`Quot.instCompleteSpace`: normalize by the average over a fixed cube; Cauchy sequences then
  converge in `L¹` of every cube, and `seminormOn_le_liminf`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace BMO

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The open cube with centre `c` and half-side `r`: `{x : |xᵢ − cᵢ| < r for all i}`. -/
def cube (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, |x i - c i| < r}

/-- The cube as the preimage of a product of open intervals under the coordinate map. -/
theorem cube_eq_preimage (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    cube c r = (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
      Set.pi Set.univ fun i ↦ Set.Ioo (c i - r) (c i + r) := by
  ext x
  simp only [cube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioo, abs_lt]
  exact forall_congr' fun i ↦ by constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- `cube c r` is open. -/
theorem isOpen_cube (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) : IsOpen (cube c r) := by
  rw [cube_eq_preimage]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)

/-- Cubes are measurable. -/
theorem measurableSet_cube (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) : MeasurableSet (cube c r) :=
  (isOpen_cube c r).measurableSet

/-- If `0 ≤ r`, then the volume of `cube c r` equals the nonnegative extended-real value of `(2 *
r) ^ n`. -/
theorem volume_cube (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (cube c r) = ENNReal.ofReal ((2 * r) ^ n) := by
  rw [cube_eq_preimage, (PiLp.volume_preserving_ofLp (ι := Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]
  have : ∀ i : Fin n, ENNReal.ofReal (c i + r - (c i - r)) = ENNReal.ofReal (2 * r) :=
    fun i ↦ by congr 1; ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * r)]

/-- A cube of positive half-side has positive volume. -/
theorem volume_cube_pos (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    0 < volume (cube c r) := by
  rw [volume_cube c hr.le]; exact ENNReal.ofReal_pos.mpr (by positivity)

/-- Cubes with the same centre are nested. -/
theorem cube_mono (c : EuclideanSpace ℝ (Fin n)) {r r' : ℝ} (h : r ≤ r') : cube c r ⊆ cube c r' :=
  fun _ hx i ↦ (hx i).trans_le h

/-- Cubes have finite volume. -/
theorem volume_cube_ne_top (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) : volume (cube c r) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [volume_cube c (le_max_right r 0)]; exact ENNReal.ofReal_ne_top)
    (measure_mono (cube_mono c (le_max_left r 0)))

/-- Dilation by `a ≥ 0` multiplies the volume of a cube by `aⁿ`; the centres are arbitrary. -/
theorem volume_cube_mul (c c' : EuclideanSpace ℝ (Fin n)) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    volume (cube c (a * r)) = ENNReal.ofReal a ^ n * volume (cube c' r) := by
  rw [volume_cube c (by positivity), volume_cube c' hr, ← ENNReal.ofReal_pow ha,
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_left_comm]

/-- A cube lies in a cube `cube 0 (R + 1)` centred at the origin, `R ∈ ℕ`. -/
theorem exists_cube_subset (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ∃ R : ℕ, cube c r ⊆ cube 0 ((R : ℝ) + 1) := by
  refine ⟨⌈‖c‖ + r⌉₊, fun x hx i ↦ ?_⟩
  have h₁ := PiLp.norm_apply_le c i
  have h₂ := Nat.le_ceil (‖c‖ + r)
  have h₃ := abs_sub_abs_le_abs_sub (x i) (c i)
  simp only [PiLp.zero_apply, sub_zero, Real.norm_eq_abs] at h₁ ⊢
  linarith [hx i]

/-- The cubes `cube 0 (R + 1)`, `R ∈ ℕ`, exhaust `ℝⁿ`. -/
theorem iUnion_cube_nat : ⋃ R : ℕ, cube (0 : EuclideanSpace ℝ (Fin n)) ((R : ℝ) + 1) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨R, hR⟩ := exists_cube_subset x 1
    exact Set.mem_iUnion.mpr ⟨R, hR fun i ↦ by simp⟩

/-- The Euclidean ball `B(c, r)` lies in the cube `cube c r`. -/
theorem ball_subset_cube (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Metric.ball c r ⊆ cube c r :=
  fun x hx i ↦ by
    have := PiLp.norm_apply_le (x - c) i
    rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at this
    exact this.trans_lt hx

/-- Points of a cube of half-side `r` have distance at most `√n r` from its centre. -/
theorem dist_le_of_mem_cube {c x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ cube c r) : dist x c ≤ √n * r := by
  rw [EuclideanSpace.dist_eq]
  calc √(∑ i, dist (x i) (c i) ^ 2) ≤ √(∑ _i : Fin n, r ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
        have h : dist (x i) (c i) ≤ r := by rw [Real.dist_eq]; exact (hx i).le
        gcongr
    _ = √n * r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hr]

/-- Points of `cube c r` lie within distance `n r` of the centre. -/
theorem norm_sub_le_of_mem_cube {c x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ cube c r) : ‖x - c‖ ≤ n * r := by
  refine (dist_eq_norm x c ▸ dist_le_of_mem_cube hr hx).trans ?_
  gcongr
  exact Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast Nat.le_self_pow two_ne_zero n⟩

/-! ### Oscillation with respect to a probability measure -/

section Osc

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The normalized measure `μ(univ)⁻¹ μ`, with respect to which `⨍` and `⨍⁻` are integrals. -/
private abbrev nrm (μ : Measure α) : Measure α := (μ Set.univ)⁻¹ • μ

/-- The oscillation `∫ ‖f − ∫ f dν‖ dν`; `meanOsc f s` is the oscillation for
`nrm (volume.restrict s)`. -/
private def osc (ν : Measure α) (f : α → F) : ℝ≥0∞ := ∫⁻ x, ‖f x - ∫ y, f y ∂ν‖ₑ ∂ν

omit [CompleteSpace F] in
/-- The oscillation only depends on the a.e.-class. -/
private theorem osc_congr_ae {ν : Measure α} {f g : α → F} (h : f =ᵐ[ν] g) : osc ν f = osc ν g := by
  unfold osc
  rw [integral_congr_ae h]
  exact lintegral_congr_ae (h.mono fun x hx ↦ by simp only [hx])

/-- `‖∫ f − a‖ ≤ ∫ ‖f − a‖` for a probability measure. -/
private theorem enorm_integral_sub_le {ν : Measure α} [IsProbabilityMeasure ν] {f : α → F}
    (hf : Integrable f ν) (a : F) : ‖∫ y, f y ∂ν - a‖ₑ ≤ ∫⁻ x, ‖f x - a‖ₑ ∂ν := by
  have : ∫ y, f y - a ∂ν = ∫ y, f y ∂ν - a := by
    rw [integral_sub hf (integrable_const a), integral_const, probReal_univ, one_smul]
  rw [← this]
  exact eNorm_integral_le_lintegral_eNorm _

/-- `osc f ≤ 2 ∫ ‖f − a‖` for every constant `a`. -/
private theorem osc_le_two_mul {ν : Measure α} [IsProbabilityMeasure ν] {f : α → F}
    (hf : Integrable f ν) (a : F) : osc ν f ≤ 2 * ∫⁻ x, ‖f x - a‖ₑ ∂ν := by
  calc osc ν f ≤ ∫⁻ x, ‖f x - a‖ₑ + ‖∫ y, f y ∂ν - a‖ₑ ∂ν := lintegral_mono fun x ↦ by
        simpa using eNorm_sub_le (a := f x - a) (b := ∫ y, f y ∂ν - a)
    _ = ∫⁻ x, ‖f x - a‖ₑ ∂ν + ‖∫ y, f y ∂ν - a‖ₑ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ 2 * ∫⁻ x, ‖f x - a‖ₑ ∂ν := by rw [two_mul]; gcongr; exact enorm_integral_sub_le hf a

omit [CompleteSpace F] in
/-- Stability: `osc f ≤ osc g + 2 ∫ ‖g − f‖`. -/
private theorem osc_le_osc_add {ν : Measure α} [IsProbabilityMeasure ν] {f g : α → F}
    (hf : Integrable f ν) (hg : Integrable g ν) :
    osc ν f ≤ osc ν g + 2 * ∫⁻ x, ‖g x - f x‖ₑ ∂ν := by
  have hm : AEMeasurable (fun x ↦ ‖g x - f x‖ₑ) ν := (hg.sub hf).aestronglyMeasurable.eNorm
  have hI : ‖∫ y, g y ∂ν - ∫ y, f y ∂ν‖ₑ ≤ ∫⁻ x, ‖g x - f x‖ₑ ∂ν := by
    rw [← integral_sub hg hf]; exact eNorm_integral_le_lintegral_eNorm _
  calc osc ν f ≤ ∫⁻ x, ‖g x - f x‖ₑ + ‖g x - ∫ y, g y ∂ν‖ₑ
        + ‖∫ y, g y ∂ν - ∫ y, f y ∂ν‖ₑ ∂ν := lintegral_mono fun x ↦ by
        calc ‖f x - ∫ y, f y ∂ν‖ₑ
            = ‖-(g x - f x) + ((g x - ∫ y, g y ∂ν) + (∫ y, g y ∂ν - ∫ y, f y ∂ν))‖ₑ := by
              congr 1; abel
          _ ≤ _ := (eNorm_add_le _ _).trans (by
              rw [eNorm_neg, add_assoc]; gcongr; exact eNorm_add_le _ _)
    _ = ∫⁻ x, ‖g x - f x‖ₑ ∂ν + osc ν g + ‖∫ y, g y ∂ν - ∫ y, f y ∂ν‖ₑ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_add_left' hm]; rfl
    _ ≤ osc ν g + 2 * ∫⁻ x, ‖g x - f x‖ₑ ∂ν := by
        calc _ ≤ ∫⁻ x, ‖g x - f x‖ₑ ∂ν + osc ν g + ∫⁻ x, ‖g x - f x‖ₑ ∂ν := by gcongr
          _ = _ := by ring

omit [CompleteSpace F] in
/-- Subadditivity of the oscillation. -/
private theorem osc_add_le {ν : Measure α} [IsProbabilityMeasure ν] {f g : α → F}
    (hf : Integrable f ν) (hg : Integrable g ν) : osc ν (f + g) ≤ osc ν f + osc ν g := by
  have hm : AEMeasurable (fun x ↦ ‖f x - ∫ y, f y ∂ν‖ₑ) ν :=
    (hf.sub (integrable_const _)).aestronglyMeasurable.eNorm
  unfold osc
  rw [← lintegral_add_left' hm]
  refine lintegral_mono fun x ↦ ?_
  simp only [Pi.add_apply]
  rw [integral_add hf hg, add_sub_add_comm]
  exact eNorm_add_le _ _

/-- Adding a constant does not change the oscillation. -/
private theorem osc_add_const {ν : Measure α} [IsProbabilityMeasure ν] {f : α → F}
    (hf : Integrable f ν) (a : F) : osc ν (fun x ↦ f x + a) = osc ν f := by
  simp only [osc, integral_add hf (integrable_const a), integral_const, probReal_univ, one_smul,
    add_sub_add_right_eq_sub]

/-- Constants have zero oscillation. -/
private theorem osc_const (ν : Measure α) [IsProbabilityMeasure ν] (a : F) :
    osc ν (fun _ ↦ a) = 0 := by
  simp [osc]

omit [CompleteSpace F] in
/-- Homogeneity of the oscillation. -/
private theorem osc_smul (ν : Measure α) (c : ℝ) (f : α → F) : osc ν (c • f) = ‖c‖ₑ * osc ν f := by
  simp only [osc, Pi.smul_apply, integral_smul, ← smul_sub, eNorm_smul]
  exact lintegral_const_mul' _ _ eNorm_ne_top

omit [CompleteSpace F] in
/-- `osc f ≤ 2 ‖f‖_∞`. -/
private theorem osc_le_of_norm_le {ν : Measure α} [IsProbabilityMeasure ν] {f : α → F} {M : ℝ}
    (hM : ∀ᵐ x ∂ν, ‖f x‖ ≤ M) : osc ν f ≤ ENNReal.ofReal (2 * M) := by
  have hI : ‖∫ y, f y ∂ν‖ ≤ M := by simpa using norm_integral_le_of_norm_le_const hM
  calc osc ν f ≤ ∫⁻ _, ENNReal.ofReal (2 * M) ∂ν := lintegral_mono_ae <| hM.mono fun x hx ↦ by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by linarith))
    _ = ENNReal.ofReal (2 * M) := by simp

omit [CompleteSpace F] in
/-- Zero oscillation forces `f` to be a.e. equal to its integral. -/
private theorem ae_eq_of_osc_eq_zero {ν : Measure α} [IsFiniteMeasure ν] {f : α → F}
    (hf : Integrable f ν) (h : osc ν f = 0) : ∀ᵐ x ∂ν, f x = ∫ y, f y ∂ν := by
  have := (lintegral_eq_zero_iff' (hf.sub (integrable_const _)).aestronglyMeasurable.eNorm).mp h
  exact this.mono fun x hx ↦ sub_eq_zero.mp (eNorm_eq_zero.mp hx)

omit [CompleteSpace F] in
/-- Minkowski's inequality: `osc (∫ G(·, t) dt) ≤ ∫ osc G(·, t) dt`. -/
private theorem osc_integral_le {ν : Measure α} {κ : Measure β} [SFinite ν] [SFinite κ]
    {G : α → β → F} (hG : Integrable (Function.uncurry G) (ν.prod κ)) :
    osc ν (fun x ↦ ∫ t, G x t ∂κ) ≤ ∫⁻ t, osc ν (G · t) ∂κ := by
  have hm : Integrable (fun t ↦ ∫ x, G x t ∂ν) κ := hG.swap.integral_prod_left
  unfold osc
  rw [integral_integral_swap hG, ← lintegral_lintegral_swap
    (hG.aestronglyMeasurable.sub hm.aestronglyMeasurable.comp_snd).eNorm]
  refine lintegral_mono_ae ?_
  filter_upwards [hG.prod_right_ae] with x hx
  rw [← integral_sub (f := G x) hx hm]
  exact eNorm_integral_le_lintegral_eNorm _

omit [CompleteSpace F] in
/-- Change of variables along a measurable equivalence. -/
private theorem osc_map (e : α ≃ᵐ β) (ν : Measure α) (f : β → F) :
    osc (ν.map e) f = osc ν (fun x ↦ f (e x)) := by
  simp only [osc, integral_map_equiv, lintegral_map_equiv]

/-- Normalization ignores finite nonzero rescalings of the measure. -/
private theorem nrm_smul (μ : Measure α) {k : ℝ≥0∞} (hk0 : k ≠ 0) (hk : k ≠ ⊤) :
    nrm (k • μ) = nrm μ := by
  rw [nrm, nrm, smul_apply, smul_eq_mul, smul_smul, ENNReal.mul_inv (.inl hk0) (.inl hk),
    mul_right_comm, ENNReal.inv_mul_cancel hk0 hk, one_mul]

/-- Normalization commutes with pushforward by a measurable equivalence. -/
private theorem map_nrm (e : α ≃ᵐ β) (μ : Measure α) : (nrm μ).map e = nrm (μ.map e) := by
  rw [nrm, nrm, Measure.map_smul _ e.measurable.aemeasurable, e.map_apply, Set.preimage_univ]

/-- The normalized restriction to a set of finite positive measure is a probability measure. -/
private theorem isProbabilityMeasure_nrm {s : Set α} {μ : Measure α} (h0 : μ s ≠ 0)
    (hT : μ s ≠ ⊤) : IsProbabilityMeasure (nrm (μ.restrict s)) := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hT
  have : NeZero (μ.restrict s) := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
  exact isProbabilityMeasureSMul

end Osc

/-- The mean oscillation `⨍_s ‖f − f_s‖`. -/
def meanOsc (f : EuclideanSpace ℝ (Fin n) → F) (s : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨍⁻ x in s, ‖f x - ⨍ y in s, f y‖ₑ ∂volume

/-- The BMO seminorm on `Ω`: the supremum of the mean oscillations over cubes `Q ⊆ Ω`. -/
def seminormOn (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → F) : ℝ≥0∞ :=
  ⨆ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r) (_ : cube c r ⊆ Ω), meanOsc f (cube c r)

/-- The BMO seminorm on `ℝⁿ`. -/
def seminorm (f : EuclideanSpace ℝ (Fin n) → F) : ℝ≥0∞ := seminormOn Set.univ f

/-- `f ∈ BMO(Ω)`: integrable on every cube in `Ω`, with finite BMO seminorm. -/
structure MemBMOOn (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → F) :
    Prop where
  /-- The function is integrable on every cube of positive radius contained in the domain. -/
  integrableOn : ∀ c r, 0 < r → cube c r ⊆ Ω → IntegrableOn f (cube c r)
  /-- `seminormOn Ω f` is finite. -/
  seminormOn_lt_top : seminormOn Ω f < ⊤

/-- `f ∈ BMO(ℝⁿ)`. -/
def MemBMO (f : EuclideanSpace ℝ (Fin n) → F) : Prop := MemBMOOn Set.univ f

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → F}

omit [CompleteSpace F] in
/-- The mean oscillation is the oscillation for the normalized restricted measure. -/
private theorem meanOsc_eq_osc (f : EuclideanSpace ℝ (Fin n) → F)
    (s : Set (EuclideanSpace ℝ (Fin n))) : meanOsc f s = osc (nrm (volume.restrict s)) f := rfl

/-- The normalized restriction to a nondegenerate cube is a probability measure. -/
private instance isProbabilityMeasure_cube (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) [Fact (0 < r)] :
    IsProbabilityMeasure (nrm (volume.restrict (cube c r))) :=
  isProbabilityMeasure_nrm (volume_cube_pos c Fact.out).ne' (volume_cube_ne_top c r)

omit [CompleteSpace F] in
/-- If `0 < r` and `cube c r ⊆ Ω`, then `meanOsc f (cube c r)` is bounded above by `seminormOn Ω
f`. -/
theorem meanOsc_le_seminormOn {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (h : cube c r ⊆ Ω) : meanOsc f (cube c r) ≤ seminormOn Ω f :=
  le_iSup₂_of_le c r <| le_iSup₂_of_le (f := fun _ _ ↦ meanOsc f (cube c r)) hr h le_rfl

omit [CompleteSpace F] in
/-- The seminorm is bounded by any bound on the mean oscillations over cubes in `Ω`. -/
theorem seminormOn_le_of_forall {A : ℝ≥0∞}
    (h : ∀ c r, 0 < r → cube c r ⊆ Ω → meanOsc f (cube c r) ≤ A) : seminormOn Ω f ≤ A :=
  iSup₂_le fun c r ↦ iSup₂_le fun hr hQ ↦ h c r hr hQ

/-- Any constant does at most twice as well as the mean. -/
theorem meanOsc_le_two_mul {s : Set (EuclideanSpace ℝ (Fin n))} (hs : volume s ≠ ⊤)
    (hf : IntegrableOn f s) (a : F) : meanOsc f s ≤ 2 * ⨍⁻ x in s, ‖f x - a‖ₑ ∂volume := by
  rcases eq_or_ne (volume s) 0 with h0 | h0
  · simp [meanOsc, Measure.restrict_eq_zero.mpr h0]
  have := isProbabilityMeasure_nrm h0 hs
  exact osc_le_two_mul hf.to_average a

/-- If `∫_Q |f - a| ≤ A |Q|` for some constant `a`, then the mean oscillation of `f` over the cube
`Q` is at most `2 A`. -/
theorem meanOsc_cube_le_of_lintegral_le {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hf : IntegrableOn f (cube c r)) (a : F) {A : ℝ≥0∞}
    (h : ∫⁻ x in cube c r, ‖f x - a‖ₑ ≤ A * volume (cube c r)) : meanOsc f (cube c r) ≤ 2 * A := by
  refine (meanOsc_le_two_mul (volume_cube_ne_top c r) hf a).trans ?_
  rw [setLAverage_eq]
  gcongr
  exact (ENNReal.div_le_iff (volume_cube_pos c hr).ne' (volume_cube_ne_top c r)).2 h

omit [CompleteSpace F] in
/-- Homogeneity of the mean oscillation. -/
theorem meanOsc_smul (a : ℝ) (f : EuclideanSpace ℝ (Fin n) → F)
    (s : Set (EuclideanSpace ℝ (Fin n))) : meanOsc (a • f) s = ‖a‖ₑ * meanOsc f s :=
  osc_smul _ a f

omit [CompleteSpace F] in
/-- **Minkowski's inequality for the mean oscillation**: the mean oscillation of `∫ G(·, t) dt` over
`s` is at most the integral of the mean oscillations of the functions `G(·, t)`. -/
theorem meanOsc_integral_le {β : Type*} [MeasurableSpace β] {κ : Measure β} [SFinite κ]
    {s : Set (EuclideanSpace ℝ (Fin n))} {G : EuclideanSpace ℝ (Fin n) → β → F}
    (hG : Integrable (Function.uncurry G) ((volume.restrict s).prod κ)) :
    meanOsc (fun x ↦ ∫ t, G x t ∂κ) s ≤ ∫⁻ t, meanOsc (G · t) s ∂κ := by
  rcases eq_or_ne (volume s) 0 with h0 | h0
  · simp [meanOsc, Measure.restrict_eq_zero.mpr h0]
  refine osc_integral_le (ν := nrm (volume.restrict s)) ?_
  rw [nrm, Measure.prod_smul_left]
  exact hG.smul_measure (ENNReal.inv_ne_top.2 (by simpa using h0))

/-- If `|f - u - a| ≤ D` on the cube `Q` and `∫_Q |u| ≤ A |Q|`, then the mean oscillation of `f`
over `Q` is at most `2 (A + D)`. -/
theorem meanOsc_cube_le_of_forall_sub_le {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hf : IntegrableOn f (cube c r)) {u : EuclideanSpace ℝ (Fin n) → F} (a : F) {A D : ℝ≥0∞}
    (hu : ∫⁻ x in cube c r, ‖u x‖ₑ ≤ A * volume (cube c r))
    (h : ∀ x ∈ cube c r, ‖f x - u x - a‖ₑ ≤ D) : meanOsc f (cube c r) ≤ 2 * (A + D) := by
  refine meanOsc_cube_le_of_lintegral_le hr hf a ?_
  calc ∫⁻ x in cube c r, ‖f x - a‖ₑ ≤ ∫⁻ x in cube c r, (‖u x‖ₑ + D) := by
        refine setLIntegral_mono' (measurableSet_cube c r) fun x hx ↦ ?_
        rw [← add_sub_cancel (u x) (f x), add_sub_assoc]
        exact (eNorm_add_le _ _).trans (by gcongr; exact h x hx)
    _ ≤ (A + D) * volume (cube c r) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, add_mul]
        gcongr

omit [CompleteSpace F] in
/-- If `Ω' ⊆ Ω`, then `seminormOn Ω' f` is bounded above by `seminormOn Ω f`. -/
theorem seminormOn_mono {Ω' : Set (EuclideanSpace ℝ (Fin n))} (h : Ω' ⊆ Ω) :
    seminormOn Ω' f ≤ seminormOn Ω f :=
  seminormOn_le_of_forall fun _ _ hr hQ ↦ meanOsc_le_seminormOn hr (hQ.trans h)

omit [CompleteSpace F] in
/-- `seminormOn Ω f` equals `seminormOn Ω g`. -/
theorem seminormOn_congr_ae (h : f =ᵐ[volume.restrict Ω] g) : seminormOn Ω f = seminormOn Ω g := by
  have key : ∀ {f g : EuclideanSpace ℝ (Fin n) → F}, f =ᵐ[volume.restrict Ω] g →
      seminormOn Ω f ≤ seminormOn Ω g := fun h ↦
    seminormOn_le_of_forall fun c r hr hQ ↦ by
      rw [meanOsc_eq_osc, osc_congr_ae (Measure.ae_smul_measure
        (ae_restrict_of_ae_restrict_of_subset hQ h) _)]
      exact meanOsc_le_seminormOn hr hQ
  exact le_antisymm (key h) (key h.symm)

omit [CompleteSpace F] in
/-- Assume `∀ c r, 0 < r → cube c r ⊆ Ω → IntegrableOn f (cube c r)` and `∀ c r, 0 < r → cube c r
⊆ Ω → IntegrableOn g (cube c r)`. Then `seminormOn Ω (f + g)` is bounded above by `seminormOn Ω f
+ seminormOn Ω g`. -/
theorem seminormOn_add_le (hf : ∀ c r, 0 < r → cube c r ⊆ Ω → IntegrableOn f (cube c r))
    (hg : ∀ c r, 0 < r → cube c r ⊆ Ω → IntegrableOn g (cube c r)) :
    seminormOn Ω (f + g) ≤ seminormOn Ω f + seminormOn Ω g :=
  seminormOn_le_of_forall fun c r hr hQ ↦ by
    have : Fact (0 < r) := ⟨hr⟩
    exact (osc_add_le (hf c r hr hQ).to_average (hg c r hr hQ).to_average).trans
      (add_le_add (meanOsc_le_seminormOn hr hQ) (meanOsc_le_seminormOn hr hQ))

omit [CompleteSpace F] in
/-- `seminormOn Ω (a • f)` equals `‖a‖ₑ * seminormOn Ω f`. -/
theorem seminormOn_smul (a : ℝ) : seminormOn Ω (a • f) = ‖a‖ₑ * seminormOn Ω f := by
  simp only [seminormOn, meanOsc_eq_osc, osc_smul, ENNReal.mul_iSup]

omit [CompleteSpace F] in
/-- `‖f − g‖ ≤ ‖f‖ + ‖g‖`. -/
theorem seminormOn_sub_le (hf : ∀ c r, 0 < r → cube c r ⊆ Ω → IntegrableOn f (cube c r))
    (hg : ∀ c r, 0 < r → cube c r ⊆ Ω → IntegrableOn g (cube c r)) :
    seminormOn Ω (f - g) ≤ seminormOn Ω f + seminormOn Ω g := by
  calc seminormOn Ω (f - g) = seminormOn Ω (f + (-1 : ℝ) • g) := by
        rw [neg_one_smul, sub_eq_add_neg]
    _ ≤ _ := seminormOn_add_le hf fun c r hr hQ ↦ (hg c r hr hQ).smul (-1 : ℝ)
    _ = _ := by rw [seminormOn_smul, eNorm_neg, eNorm_one, one_mul]

/-- Constants have zero oscillation. -/
theorem seminormOn_add_const (hf : ∀ c r, 0 < r → cube c r ⊆ Ω → IntegrableOn f (cube c r))
    (a : F) : seminormOn Ω (fun x ↦ f x + a) = seminormOn Ω f := by
  simp only [seminormOn]
  refine iSup_congr fun c ↦ iSup_congr fun r ↦ iSup_congr fun hr ↦ iSup_congr fun hQ ↦ ?_
  have : Fact (0 < r) := ⟨hr⟩
  exact osc_add_const (hf c r hr hQ).to_average a

/-- Constants have zero BMO seminorm. -/
theorem seminormOn_const (a : F) : seminormOn Ω (fun _ ↦ a) = 0 :=
  le_antisymm (seminormOn_le_of_forall fun c r hr _ ↦ by
    have : Fact (0 < r) := ⟨hr⟩
    exact (osc_const _ a).le) bot_le

omit [CompleteSpace F] in
/-- The BMO seminorm on `ℝⁿ` only depends on the a.e.-class. -/
theorem seminorm_congr_ae (h : f =ᵐ[volume] g) : seminorm f = seminorm g :=
  seminormOn_congr_ae (by rwa [Measure.restrict_univ])

omit [CompleteSpace F] in
/-- Change of variables: if `e` maps Lebesgue measure to a multiple of itself, then the mean
oscillation of `f ∘ e` over `e ⁻¹' s` is that of `f` over `s`. -/
private theorem meanOsc_comp (e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n))
    {k : ℝ≥0∞} (hk0 : k ≠ 0) (hk : k ≠ ⊤) (he : volume.map e = k • volume)
    (s : Set (EuclideanSpace ℝ (Fin n))) : meanOsc (fun x ↦ f (e x)) (e ⁻¹' s) = meanOsc f s := by
  rw [meanOsc_eq_osc, meanOsc_eq_osc, ← osc_map, map_nrm, ← e.restrict_map, he,
    Measure.restrict_smul, nrm_smul _ hk0 hk]

omit [CompleteSpace F] in
/-- Comparison of seminorms through a correspondence of cubes. -/
private theorem seminorm_le_of_forall {g : EuclideanSpace ℝ (Fin n) → F}
    (h : ∀ c r, 0 < r → ∃ c' r', 0 < r' ∧ meanOsc f (cube c r) = meanOsc g (cube c' r')) :
    seminorm f ≤ seminorm g :=
  seminormOn_le_of_forall fun c r hr _ ↦ by
    obtain ⟨c', r', hr', h⟩ := h c r hr
    exact h ▸ meanOsc_le_seminormOn hr' (Set.subset_univ _)

omit [CompleteSpace F] in
/-- Translation invariance. -/
theorem seminorm_comp_add (a : EuclideanSpace ℝ (Fin n)) :
    seminorm (fun x ↦ f (x + a)) = seminorm f := by
  have key : ∀ c r, meanOsc (fun x ↦ f (x + a)) (cube c r) = meanOsc f (cube (c + a) r) :=
    fun c r ↦ by
      have hpre : (MeasurableEquiv.addRight a) ⁻¹' cube (c + a) r = cube c r := by
        ext x; simp [cube]
      have := meanOsc_comp (f := f) (MeasurableEquiv.addRight a) one_ne_zero ENNReal.one_ne_top
        (by rw [MeasurableEquiv.coe_addRight, map_add_right_eq_self, one_smul]) (cube (c + a) r)
      rwa [hpre] at this
  refine le_antisymm (seminorm_le_of_forall fun c r hr ↦ ⟨c + a, r, hr, key c r⟩)
    (seminorm_le_of_forall fun c r hr ↦ ⟨c - a, r, hr, by rw [key, sub_add_cancel]⟩)

omit [CompleteSpace F] in
/-- Dilation invariance. -/
theorem seminorm_comp_smul {t : ℝ} (ht : 0 < t) : seminorm (fun x ↦ f (t • x)) = seminorm f := by
  have key : ∀ c r, meanOsc (fun x ↦ f (t • x)) (cube c r) = meanOsc f (cube (t • c) (t * r)) :=
    fun c r ↦ by
      have hpre : (MeasurableEquiv.smul₀ t ht.ne') ⁻¹' cube (t • c) (t * r) = cube c r := by
        ext x
        simp only [cube, MeasurableEquiv.coe_smul₀, Set.mem_preimage, Set.mem_ofPred_eq,
          PiLp.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos ht]
        exact forall_congr' fun i ↦ mul_lt_mul_iff_right₀ ht
      have := meanOsc_comp (f := f) (MeasurableEquiv.smul₀ t ht.ne')
        (k := ENNReal.ofReal |(t ^ n)⁻¹|) (by simp [ht.ne']) ENNReal.ofReal_ne_top (by
          rw [MeasurableEquiv.coe_smul₀, Measure.map_addHaar_smul _ ht.ne',
            finrank_euclideanSpace_fin]) (cube (t • c) (t * r))
      rwa [hpre] at this
  refine le_antisymm (seminorm_le_of_forall fun c r hr ↦ ⟨t • c, t * r, by positivity, key c r⟩)
    (seminorm_le_of_forall fun c r hr ↦ ⟨t⁻¹ • c, t⁻¹ * r, by positivity, ?_⟩)
  rw [key, smul_inv_smul₀ ht.ne', mul_inv_cancel_left₀ ht.ne']

omit [CompleteSpace F] in
/-- `L^∞ ⊂ BMO`: `‖f‖_BMO ≤ 2 ‖f‖_∞`. -/
theorem seminormOn_le_of_ae_norm_le {M : ℝ} (hM : ∀ᵐ x ∂(volume.restrict Ω), ‖f x‖ ≤ M) :
    seminormOn Ω f ≤ ENNReal.ofReal (2 * M) :=
  seminormOn_le_of_forall fun c r hr hQ ↦ by
    have : Fact (0 < r) := ⟨hr⟩
    exact osc_le_of_norm_le (Measure.ae_smul_measure (ae_restrict_of_ae_restrict_of_subset hQ hM) _)

omit [CompleteSpace F] in
/-- An almost-everywhere uniform norm bound gives bounded mean oscillation on the domain. -/
theorem memBMOOn_of_ae_norm_le (hf : AEStronglyMeasurable f (volume.restrict Ω))
    {M : ℝ} (hM : ∀ᵐ x ∂(volume.restrict Ω), ‖f x‖ ≤ M) : MemBMOOn Ω f where
  integrableOn c r _ hQ := by
    have := isFiniteMeasure_restrict.mpr (volume_cube_ne_top c r)
    exact Integrable.of_bound (hf.mono_measure (Measure.restrict_mono hQ le_rfl)) M
      (ae_restrict_of_ae_restrict_of_subset hQ hM)
  seminormOn_lt_top := (seminormOn_le_of_ae_norm_le hM).trans_lt ENNReal.ofReal_lt_top

omit [CompleteSpace F] in
/-- `∫_s ‖f − f_s‖ = |s| ⨍_s ‖f − f_s‖`. -/
theorem lintegral_eq_volume_mul_meanOsc {s : Set (EuclideanSpace ℝ (Fin n))} (h0 : volume s ≠ 0)
    (hT : volume s ≠ ⊤) : ∫⁻ x in s, ‖f x - ⨍ y in s, f y‖ₑ = volume s * meanOsc f s := by
  rw [meanOsc, setLAverage_eq, ENNReal.mul_div_cancel h0 hT]

/-- `|B(c, r)| = rⁿ |B(0, 1)|` (also for `n = 0`). -/
theorem volume_ball_eq (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball c r) =
      ENNReal.ofReal (r ^ n) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Subsingleton.eq_univ_of_nonempty ⟨c, Metric.mem_ball_self hr⟩,
      Subsingleton.eq_univ_of_nonempty ⟨0, Metric.mem_ball_self one_pos⟩, pow_zero,
      ENNReal.ofReal_one, one_mul]
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  rw [Measure.addHaar_ball _ _ hr.le, finrank_euclideanSpace_fin]

/-- **Balls**: for every Euclidean ball `B`, `⨍_B |f − f_B| ≤ C(n) ‖f‖_BMO`. -/
theorem meanOsc_ball_le (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → F) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      0 < r → IntegrableOn f (cube c r) →
      meanOsc f (Metric.ball c r) ≤ ENNReal.ofReal C * seminorm f := by
  have hβ0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 :=
    (Metric.measure_ball_pos _ _ one_pos).ne'
  have hβT : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  set b := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hb : 0 < b := ENNReal.toReal_pos hβ0 hβT
  have hβ : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal b :=
    (ENNReal.ofReal_toReal hβT).symm
  refine ⟨2 * 2 ^ n / b, by positivity, fun f c r hr hf ↦ ?_⟩
  have hB : volume (Metric.ball c r) = ENNReal.ofReal (r ^ n * b) := by
    rw [volume_ball_eq c hr, hβ, ENNReal.ofReal_mul (by positivity)]
  have hBT : volume (Metric.ball c r) ≠ ⊤ := by rw [hB]; exact ENNReal.ofReal_ne_top
  have hQ0 := (volume_cube_pos c hr).ne'
  have hratio :
      2 * volume (cube c r) / volume (Metric.ball c r) = ENNReal.ofReal (2 * 2 ^ n / b) := by
    rw [volume_cube c hr.le, hB, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
    ring
  set φ := fun x ↦ ‖f x - ⨍ y in cube c r, f y‖ₑ
  calc meanOsc f (Metric.ball c r) ≤ 2 * ⨍⁻ x in Metric.ball c r, φ x ∂volume :=
        meanOsc_le_two_mul hBT (hf.mono_set (ball_subset_cube c r)) _
    _ = 2 * (∫⁻ x in Metric.ball c r, φ x) / volume (Metric.ball c r) := by
        rw [setLAverage_eq, mul_div_assoc]
    _ ≤ 2 * (∫⁻ x in cube c r, φ x) / volume (Metric.ball c r) := by
        gcongr; exact ball_subset_cube c r
    _ = 2 * volume (cube c r) / volume (Metric.ball c r) * meanOsc f (cube c r) := by
        rw [lintegral_eq_volume_mul_meanOsc hQ0 (volume_cube_ne_top c r)]
        simp only [div_eq_mul_inv]; ring
    _ ≤ ENNReal.ofReal (2 * 2 ^ n / b) * seminorm f := by
        rw [hratio]; gcongr; exact meanOsc_le_seminormOn hr (Set.subset_univ _)

omit [CompleteSpace F] in
/-- Lower semicontinuity of the mean oscillation on a cube, for integrable functions. -/
private theorem meanOsc_le_liminf {u : ℕ → EuclideanSpace ℝ (Fin n) → F}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hf : IntegrableOn f (cube c r))
    (hui : ∀ k, IntegrableOn (u k) (cube c r))
    (hu : Tendsto (fun k ↦ ∫⁻ x in cube c r, ‖u k x - f x‖ₑ) atTop (𝓝 0)) :
    meanOsc f (cube c r) ≤ liminf (fun k ↦ meanOsc (u k) (cube c r)) atTop := by
  have : Fact (0 < r) := ⟨hr⟩
  set μ := volume.restrict (cube c r)
  have hv : Tendsto (fun k ↦ 2 * ∫⁻ x, ‖u k x - f x‖ₑ ∂nrm μ) atTop (𝓝 0) := by
    simp only [lintegral_smul_measure, smul_eq_mul]
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hu
      (.inr (ENNReal.inv_ne_top.mpr (by simpa [μ] using (volume_cube_pos c hr).ne'))))
      (.inr ENNReal.ofNat_ne_top)
  rw [← ENNReal.liminf_add_of_right_tendsto_zero hv]
  exact le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun k ↦
    osc_le_osc_add hf.to_average (hui k).to_average)

omit [CompleteSpace F] in
/-- **Lower semicontinuity**: if `f` and the `u_k` are integrable on every cube in `Ω` and
`u_k → f` in `L¹` of every such cube, then `‖f‖_{BMO(Ω)} ≤ liminf ‖u_k‖_{BMO(Ω)}`. -/
theorem seminormOn_le_liminf {u : ℕ → EuclideanSpace ℝ (Fin n) → F}
    (hf : ∀ c r, 0 < r → cube c r ⊆ Ω → IntegrableOn f (cube c r))
    (hui : ∀ k c r, 0 < r → cube c r ⊆ Ω → IntegrableOn (u k) (cube c r))
    (hu : ∀ c r, 0 < r → cube c r ⊆ Ω →
      Tendsto (fun k ↦ ∫⁻ x in cube c r, ‖u k x - f x‖ₑ) atTop (𝓝 0)) :
    seminormOn Ω f ≤ liminf (fun k ↦ seminormOn Ω (u k)) atTop :=
  seminormOn_le_of_forall fun c r hr hQ ↦
    (meanOsc_le_liminf hr (hf c r hr hQ) (fun k ↦ hui k c r hr hQ) (hu c r hr hQ)).trans
      (liminf_le_liminf (Eventually.of_forall fun k ↦ meanOsc_le_seminormOn hr hQ))

omit [CompleteSpace F] in
/-- `BMO` membership only depends on the a.e.-class. -/
theorem MemBMO.congr (hf : MemBMO f) (h : f =ᵐ[volume] g) : MemBMO g where
  integrableOn c r hr hQ := (hf.integrableOn c r hr hQ).congr_fun_ae (ae_restrict_of_ae h)
  seminormOn_lt_top := (seminorm_congr_ae h).symm.trans_lt hf.seminormOn_lt_top

omit [CompleteSpace F] in
/-- `BMO` is closed under addition. -/
theorem MemBMO.add (hf : MemBMO f) (hg : MemBMO g) : MemBMO (f + g) where
  integrableOn c r hr hQ := (hf.integrableOn c r hr hQ).add (hg.integrableOn c r hr hQ)
  seminormOn_lt_top := (seminormOn_add_le hf.integrableOn hg.integrableOn).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hf.seminormOn_lt_top, hg.seminormOn_lt_top⟩)

omit [CompleteSpace F] in
/-- `BMO` is closed under subtraction. -/
theorem MemBMO.sub (hf : MemBMO f) (hg : MemBMO g) : MemBMO (f - g) where
  integrableOn c r hr hQ := (hf.integrableOn c r hr hQ).sub (hg.integrableOn c r hr hQ)
  seminormOn_lt_top := (seminormOn_sub_le hf.integrableOn hg.integrableOn).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hf.seminormOn_lt_top, hg.seminormOn_lt_top⟩)

omit [CompleteSpace F] in
/-- `BMO` is closed under scalar multiplication. -/
theorem MemBMO.smul (hf : MemBMO f) (a : ℝ) : MemBMO (a • f) where
  integrableOn c r hr hQ := (hf.integrableOn c r hr hQ).smul a
  seminormOn_lt_top := by
    rw [seminormOn_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hf.seminormOn_lt_top

/-- Constants are in `BMO`. -/
theorem memBMO_const (a : F) : MemBMO (fun _ : EuclideanSpace ℝ (Fin n) ↦ a) where
  integrableOn c r _ _ := integrableOn_const (volume_cube_ne_top c r)
  seminormOn_lt_top := by rw [seminormOn_const]; exact ENNReal.zero_lt_top

/-! ### `BMO` modulo constants as a Banach space -/

section Space

variable (n F)

/-- The a.e.-classes of functions in `BMO(ℝⁿ)`. -/
def submodule : Submodule ℝ (EuclideanSpace ℝ (Fin n) →ₘ[volume] F) where
  carrier := {f | MemBMO (f : EuclideanSpace ℝ (Fin n) → F)}
  add_mem' {f g} hf hg := (MemBMO.add hf hg).congr (AEEqFun.coeFn_add f g).symm
  zero_mem' := (memBMO_const 0).congr AEEqFun.coeFn_zero.symm
  smul_mem' a f hf := (MemBMO.smul hf a).congr (AEEqFun.coeFn_smul a f).symm

/-- `BMO(ℝⁿ)` with its seminorm. -/
def Space : Type _ := ↥(submodule n F)

namespace Space

variable {n F}

/-- The additive commutative group structure on `Space n F`. -/
instance : AddCommGroup (Space n F) := inferInstanceAs (AddCommGroup ↥(submodule n F))

/-- The module structure over `ℝ` on `Space n F`. -/
instance : Module ℝ (Space n F) := inferInstanceAs (Module ℝ ↥(submodule n F))

/-- The underlying function. -/
def toFun (f : Space n F) : EuclideanSpace ℝ (Fin n) → F :=
  ((show ↥(submodule n F) from f).val : EuclideanSpace ℝ (Fin n) → F)

/-- The representative of a bounded mean oscillation element has bounded mean oscillation. -/
theorem memBMO (f : Space n F) : MemBMO f.toFun := (show ↥(submodule n F) from f).property

/-- The underlying function is strongly measurable. -/
theorem stronglyMeasurable_toFun (f : Space n F) : StronglyMeasurable f.toFun :=
  AEEqFun.stronglyMeasurable _

/-- `toFun` is additive and homogeneous up to null sets. -/
theorem toFun_zero : (0 : Space n F).toFun =ᵐ[volume] 0 := AEEqFun.coeFn_zero

/-- `(f + g).toFun` agrees with `f.toFun + g.toFun` almost everywhere with respect to `volume`. -/
theorem toFun_add (f g : Space n F) : (f + g).toFun =ᵐ[volume] f.toFun + g.toFun :=
  AEEqFun.coeFn_add _ _

/-- `(f - g).toFun` agrees with `f.toFun - g.toFun` almost everywhere with respect to `volume`. -/
theorem toFun_sub (f g : Space n F) : (f - g).toFun =ᵐ[volume] f.toFun - g.toFun :=
  AEEqFun.coeFn_sub _ _

/-- `(-f).toFun` agrees with `-f.toFun` almost everywhere with respect to `volume`. -/
theorem toFun_neg (f : Space n F) : (-f).toFun =ᵐ[volume] -f.toFun := AEEqFun.coeFn_neg _

/-- `(a • f).toFun` agrees with `a • f.toFun` almost everywhere with respect to `volume`. -/
theorem toFun_smul (a : ℝ) (f : Space n F) : (a • f).toFun =ᵐ[volume] a • f.toFun :=
  AEEqFun.coeFn_smul _ _

/-- The BMO seminorm as an additive group seminorm. -/
def addGroupSeminorm : AddGroupSeminorm (Space n F) where
  toFun f := (seminorm f.toFun).toReal
  map_zero' := by
    show (seminorm _).toReal = 0
    rw [seminorm_congr_ae toFun_zero, seminorm, Pi.zero_def, seminormOn_const, ENNReal.toReal_zero]
  add_le' f g := by
    have hf := f.memBMO.seminormOn_lt_top.ne
    have hg := g.memBMO.seminormOn_lt_top.ne
    change (seminorm _).toReal ≤ (seminorm _).toReal + (seminorm _).toReal
    rw [seminorm_congr_ae (toFun_add f g)]
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, hg⟩)
      (seminormOn_add_le f.memBMO.integrableOn g.memBMO.integrableOn)).trans_eq
      (ENNReal.toReal_add hf hg)
  neg' f := by
    rw [seminorm_congr_ae (toFun_neg f), ← neg_one_smul ℝ f.toFun, seminorm, seminormOn_smul,
      eNorm_neg, eNorm_one, one_mul]; rfl

/-- The seminormed additive group structure on `Space n F`. -/
instance : SeminormedAddCommGroup (Space n F) := addGroupSeminorm.toSeminormedAddCommGroup

/-- The norm of `f` equals `(seminorm f.toFun).toReal`. -/
theorem norm_def (f : Space n F) : ‖f‖ = (seminorm f.toFun).toReal := rfl

/-- The normed vector space structure over `ℝ` on `Space n F`. -/
instance : NormedSpace ℝ (Space n F) where
  norm_smul_le a f := by
    rw [norm_def, norm_def, seminorm_congr_ae (toFun_smul a f), seminorm, seminormOn_smul,
      ENNReal.toReal_mul, toReal_eNorm]; rfl

/-- The element of `BMO` given by a function. -/
def mk (f : EuclideanSpace ℝ (Fin n) → F) (hf : MemBMO f) (hm : AEStronglyMeasurable f volume) :
    Space n F :=
  show ↥(submodule n F) from ⟨AEEqFun.mk f hm, hf.congr (AEEqFun.coeFn_mk f hm).symm⟩

/-- If `MemBMO f` and `f` is almost everywhere strongly measurable with respect to `volume`, then
`(mk f hf hm).toFun` agrees with `f` almost everywhere with respect to `volume`. -/
theorem toFun_mk (f : EuclideanSpace ℝ (Fin n) → F) (hf : MemBMO f)
    (hm : AEStronglyMeasurable f volume) :
    (mk f hf hm).toFun =ᵐ[volume] f :=
  AEEqFun.coeFn_mk f hm

/-- The distance in `BMO` is the BMO seminorm of the difference of representatives. -/
theorem dist_eq (f g : Space n F) : dist f g = (seminorm (f.toFun - g.toFun)).toReal := by
  rw [dist_eq_norm, norm_def, seminorm_congr_ae (toFun_sub f g)]

end Space

variable {n F}

omit [CompleteSpace F] in
/-- If `f` has vanishing mean oscillation on a cube, it is a.e. equal to its average there. -/
theorem ae_eq_setAverage_of_meanOsc_eq_zero {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hf : IntegrableOn f (cube c r)) (h : meanOsc f (cube c r) = 0) :
    ∀ᵐ x ∂volume.restrict (cube c r), f x = ⨍ y in cube c r, f y := by
  refine (Measure.ae_ennreal_smul_measure_iff ?_).mp (ae_eq_of_osc_eq_zero hf.to_average h)
  simpa using volume_cube_ne_top c r

/-- **Null elements are the constants**: `‖f‖_BMO = 0` iff `f` is a.e. constant. -/
theorem seminorm_eq_zero_iff {f : EuclideanSpace ℝ (Fin n) → F} (hf : MemBMO f) :
    seminorm f = 0 ↔ ∃ a : F, f =ᵐ[volume] fun _ ↦ a := by
  refine ⟨fun h ↦ ?_, fun ⟨a, ha⟩ ↦ by rw [seminorm_congr_ae ha, seminorm, seminormOn_const]⟩
  -- `f` is a.e. equal to its average `a R` on each cube `Q_R = cube 0 (R + 1)`
  have hQ : ∀ R : ℕ, ∀ᵐ x ∂volume.restrict (cube 0 ((R : ℝ) + 1)),
      f x = ⨍ y in cube 0 ((R : ℝ) + 1), f y := fun R ↦
    ae_eq_setAverage_of_meanOsc_eq_zero (hf.integrableOn _ _ (by positivity)
      (Set.subset_univ _)) (le_antisymm (h ▸ meanOsc_le_seminormOn (by positivity)
      (Set.subset_univ _)) bot_le)
  -- the averages agree, since the cubes `Q_R` all contain `Q_0`
  have hpos : volume.restrict (cube (0 : EuclideanSpace ℝ (Fin n)) (((0 : ℕ) : ℝ) + 1)) ≠ 0 := by
    simpa [Measure.restrict_eq_zero] using (volume_cube_pos _ (zero_lt_one' ℝ)).ne'
  have hconst : ∀ R : ℕ,
      ⨍ y in cube 0 ((R : ℝ) + 1), f y = ⨍ y in cube 0 (((0 : ℕ) : ℝ) + 1), f y :=
    fun R ↦ by
      have := ae_neBot.mpr hpos
      obtain ⟨x, hx₁, hx₂⟩ := ((ae_restrict_of_ae_restrict_of_subset
        (cube_mono 0 (by simp : ((0 : ℕ) : ℝ) + 1 ≤ R + 1)) (hQ R)).and (hQ 0)).exists
      exact hx₁.symm.trans hx₂
  have := (ae_restrict_iUnion_iff _ _).mpr fun R ↦ (hQ R).mono fun x hx ↦ hx.trans (hconst R)
  rw [iUnion_cube_nat, Measure.restrict_univ] at this
  exact ⟨_, this⟩

/-! #### Completeness: normalization at `cube 0 1` and a weighted `L¹` space -/

/-- For `s ⊆ t`: `‖f_s − f_t‖ ≤ |s|⁻¹ |t| ⨍_t ‖f − f_t‖`. -/
theorem enorm_setAverage_sub_le {s t : Set (EuclideanSpace ℝ (Fin n))} (hst : s ⊆ t)
    (hs : volume s ≠ 0) (ht : volume t ≠ ⊤) (hf : IntegrableOn f t) :
    ‖(⨍ y in s, f y) - ⨍ y in t, f y‖ₑ ≤ (volume s)⁻¹ * (volume t * meanOsc f t) := by
  have := isProbabilityMeasure_nrm hs (ne_top_of_le_ne_top ht (measure_mono hst))
  calc ‖(⨍ y in s, f y) - ⨍ y in t, f y‖ₑ ≤ ⨍⁻ x in s, ‖f x - ⨍ y in t, f y‖ₑ ∂volume :=
        enorm_integral_sub_le (hf.mono_set hst).to_average _
    _ = (volume s)⁻¹ * ∫⁻ x in s, ‖f x - ⨍ y in t, f y‖ₑ := by
        rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
    _ ≤ _ := by
        rw [← lintegral_eq_volume_mul_meanOsc (fun h ↦ hs (measure_mono_null hst h)) ht]
        gcongr

/-- For `s ⊆ t`: `∫_t ‖f − f_s‖ ≤ |t| (1 + |s|⁻¹ |t|) ⨍_t ‖f − f_t‖`. -/
theorem lintegral_sub_setAverage_le {s t : Set (EuclideanSpace ℝ (Fin n))} (hst : s ⊆ t)
    (hs : volume s ≠ 0) (ht : volume t ≠ ⊤) (hf : IntegrableOn f t) :
    ∫⁻ x in t, ‖f x - ⨍ y in s, f y‖ₑ ≤
      volume t * (1 + (volume s)⁻¹ * volume t) * meanOsc f t := by
  calc ∫⁻ x in t, ‖f x - ⨍ y in s, f y‖ₑ
      ≤ ∫⁻ x in t, ‖f x - ⨍ y in t, f y‖ₑ + ‖(⨍ y in s, f y) - ⨍ y in t, f y‖ₑ :=
        lintegral_mono fun x ↦ by
          simpa using eNorm_sub_le (a := f x - ⨍ y in t, f y) (b := (⨍ y in s, f y) - ⨍ y in t, f y)
    _ = volume t * meanOsc f t + volume t * ‖(⨍ y in s, f y) - ⨍ y in t, f y‖ₑ := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const,
          lintegral_eq_volume_mul_meanOsc (fun h ↦ hs (measure_mono_null hst h)) ht,
          mul_comm (‖_‖ₑ)]
    _ ≤ volume t * meanOsc f t + volume t * ((volume s)⁻¹ * (volume t * meanOsc f t)) := by
        gcongr; exact enorm_setAverage_sub_le hst hs ht hf
    _ = _ := by ring

variable (n) in
/-- The constant `|Q_R| (1 + |Q_R| / |Q₀|)` comparing `cube 0 (R + 1)` with `Q₀ = cube 0 1`. -/
private def weight (R : ℕ) : ℝ≥0∞ :=
  volume (cube (0 : EuclideanSpace ℝ (Fin n)) ((R : ℝ) + 1)) *
    (1 + (volume (cube (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
      volume (cube (0 : EuclideanSpace ℝ (Fin n)) ((R : ℝ) + 1)))

/-- The normalizing weights are nonzero. -/
private theorem weight_ne_zero (R : ℕ) : 2 ^ R * weight n R ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ two_ne_zero) (mul_ne_zero (volume_cube_pos _ (by positivity)).ne'
    (by simp))

/-- The normalizing weights are finite. -/
private theorem weight_ne_top (R : ℕ) : 2 ^ R * weight n R ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) (ENNReal.mul_ne_top
    (volume_cube_ne_top _ _) (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (volume_cube_pos _ one_pos).ne') (volume_cube_ne_top _ _)⟩))

variable (n) in
/-- The weighted measure `∑_R (2^R K_R)⁻¹ 𝟙_{cube 0 (R+1)} dx`, in whose `L¹` space the
`cube 0 1`-normalized BMO functions embed continuously. -/
private def weightMeasure : Measure (EuclideanSpace ℝ (Fin n)) :=
  Measure.sum fun R : ℕ ↦ (2 ^ R * weight n R)⁻¹ • volume.restrict (cube 0 ((R : ℝ) + 1))

/-- `∫ ‖f − f_{Q₀}‖ dμ ≤ 2 ‖f‖_BMO` for the weighted measure `μ`. -/
private theorem lintegral_weightMeasure_le (hf : MemBMO f) :
    ∫⁻ x, ‖f x - ⨍ y in cube 0 1, f y‖ₑ ∂weightMeasure n ≤ 2 * seminorm f := by
  have h01 : cube (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ cube 0 ((0 : ℕ) + 1) := by simp
  calc ∫⁻ x, ‖f x - ⨍ y in cube 0 1, f y‖ₑ ∂weightMeasure n
      ≤ ∑' R : ℕ, (2 ^ R * weight n R)⁻¹ * (weight n R * seminorm f) := by
        rw [weightMeasure, lintegral_sum_measure]
        refine tsum_le_tsum fun R ↦ ?_
        rw [lintegral_smul_measure, smul_eq_mul]
        gcongr
        refine (lintegral_sub_setAverage_le (h01.trans (cube_mono 0 (by simp)))
          (volume_cube_pos _ one_pos).ne' (volume_cube_ne_top _ _)
          (hf.integrableOn 0 ((R : ℝ) + 1) (by positivity) (Set.subset_univ _))).trans ?_
        exact mul_le_mul' le_rfl (meanOsc_le_seminormOn (by positivity) (Set.subset_univ _))
    _ = ∑' R : ℕ, 2⁻¹ ^ R * seminorm f := by
        refine tsum_congr fun R ↦ ?_
        rw [ENNReal.mul_inv (.inl (pow_ne_zero _ two_ne_zero))
          (.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)), ← mul_assoc, mul_assoc _ _ (weight n R),
          ENNReal.inv_mul_cancel (fun h ↦ weight_ne_zero R (by rw [h, mul_zero]))
          (fun h ↦ weight_ne_top R (by rw [h, ENNReal.mul_top (pow_ne_zero _ two_ne_zero)])),
          mul_one, ENNReal.inv_pow]
    _ = 2 * seminorm f := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

/-- Every cube is controlled by the weighted measure. -/
private theorem exists_lintegral_cube_le (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      ∫⁻ x in cube c r, φ x ≤ C * ∫⁻ x, φ x ∂weightMeasure n := by
  obtain ⟨R, hR⟩ := exists_cube_subset c r
  refine ⟨2 ^ R * weight n R, weight_ne_top R, fun φ ↦ ?_⟩
  have h := lintegral_mono' (Measure.le_sum (fun R : ℕ ↦ (2 ^ R * weight n R)⁻¹ •
    volume.restrict (cube 0 ((R : ℝ) + 1))) R) (le_refl φ)
  rw [lintegral_smul_measure, smul_eq_mul] at h
  calc ∫⁻ x in cube c r, φ x ≤ ∫⁻ x in cube 0 ((R : ℝ) + 1), φ x := lintegral_mono_set hR
    _ = 2 ^ R * weight n R * ((2 ^ R * weight n R)⁻¹ * ∫⁻ x in cube 0 ((R : ℝ) + 1), φ x) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (weight_ne_zero R) (weight_ne_top R), one_mul]
    _ ≤ _ := by gcongr; exact h

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- Functions in `L¹` of the weighted measure are integrable on cubes. -/
private theorem integrableOn_cube_of_memLp {φ : EuclideanSpace ℝ (Fin n) → F}
    (hφ : MemLp φ 1 (weightMeasure n)) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IntegrableOn φ (cube c r) := by
  obtain ⟨R, hR⟩ := exists_cube_subset c r
  obtain ⟨C, hC, hle⟩ := exists_lintegral_cube_le c r
  have hac : volume.restrict (cube c r) ≪ weightMeasure n :=
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hR le_rfl)).trans <|
      (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (weight_ne_top R))).trans
        (Measure.absolutelyContinuous_of_le (Measure.le_sum (fun j : ℕ ↦
          (2 ^ j * weight n j)⁻¹ • volume.restrict (cube 0 ((j : ℝ) + 1))) R))
  refine ⟨hφ.aestronglyMeasurable.mono_ac hac, (hle _).trans_lt (ENNReal.mul_lt_top hC.lt_top ?_)⟩
  rw [← eLpNorm_one_eq_lintegral_eNorm hφ.aestronglyMeasurable]
  exact hφ.eLpNorm_lt_top

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- Functions in `L¹` of the weighted measure are a.e.-strongly measurable. -/
private theorem aestronglyMeasurable_of_memLp {φ : EuclideanSpace ℝ (Fin n) → F}
    (hφ : MemLp φ 1 (weightMeasure n)) : AEStronglyMeasurable φ volume := by
  rw [← Measure.restrict_univ (μ := volume), ← iUnion_cube_nat, aestronglyMeasurable_iUnion_iff]
  exact fun R ↦ (integrableOn_cube_of_memLp hφ _ _).aestronglyMeasurable

omit [CompleteSpace F] in
/-- Averages of differences are differences of averages. -/
private theorem setAverage_sub {s : Set (EuclideanSpace ℝ (Fin n))}
    (hf : IntegrableOn f s) (hg : IntegrableOn g s) :
    ⨍ y in s, (f y - g y) = (⨍ y in s, f y) - ⨍ y in s, g y :=
  integral_sub hf.to_average hg.to_average

/-- `⨍_s (f − a) = f_s − a` on a set of finite positive measure. -/
private theorem setAverage_sub_const {s : Set (EuclideanSpace ℝ (Fin n))} (h0 : volume s ≠ 0)
    (hT : volume s ≠ ⊤) (hf : IntegrableOn f s) (a : F) :
    ⨍ y in s, (f y - a) = (⨍ y in s, f y) - a := by
  have := isProbabilityMeasure_nrm h0 hT
  rw [setAverage_sub hf (integrableOn_const hT)]
  exact congrArg _ ((integral_const a).trans (by rw [probReal_univ, one_smul]))

namespace Space

/-- `BMO(ℝⁿ)` is complete: normalize Cauchy sequences at `cube 0 1`, take the limit in the weighted
`L¹` space, and conclude by lower semicontinuity. -/
instance instCompleteSpace : CompleteSpace (Space n F) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun N ↦ (2⁻¹ : ℝ) ^ N)
    (fun N ↦ by positivity) fun u hu ↦ ?_
  have h0 := (volume_cube_pos (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne'
  have hT := volume_cube_ne_top (0 : EuclideanSpace ℝ (Fin n)) 1
  have hint : ∀ k c r, IntegrableOn (u k).toFun (cube c r) := fun k c r ↦
    ((u k).memBMO.integrableOn c (max r 1) (by positivity) (Set.subset_univ _)).mono_set
      (cube_mono c (le_max_left _ _))
  -- the representatives normalized to have mean zero on `cube 0 1`
  set a : ℕ → F := fun k ↦ ⨍ y in cube 0 1, (u k).toFun y
  set g : ℕ → EuclideanSpace ℝ (Fin n) → F := fun k x ↦ (u k).toFun x - a k
  have hgint : ∀ k c r, IntegrableOn (g k) (cube c r) := fun k c r ↦
    (hint k c r).sub (integrableOn_const (volume_cube_ne_top c r))
  have hseminorm : ∀ k (φ : EuclideanSpace ℝ (Fin n) → F), (∀ c r, IntegrableOn φ (cube c r)) →
      seminorm (g k - φ) = seminorm ((u k).toFun - φ) := fun k φ hφ ↦ by
    rw [show g k - φ = fun x ↦ ((u k).toFun - φ) x + -a k by
      funext x; simp only [g, Pi.sub_apply]; abel]
    exact seminormOn_add_const (fun c r _ _ ↦ (hint k c r).sub (hφ c r)) _
  have hdist : ∀ k m, seminorm (g k - g m) = ENNReal.ofReal (dist (u k) (u m)) := fun k m ↦ by
    rw [dist_eq, ENNReal.ofReal_toReal (a := seminorm ((u k).toFun - (u m).toFun))
      ((u k).memBMO.sub (u m).memBMO).seminormOn_lt_top.ne, hseminorm k _ (hgint m),
      show (u k).toFun - g m = fun x ↦ ((u k).toFun - (u m).toFun) x + a m
      by funext x; simp only [g, Pi.sub_apply]; abel]
    exact seminormOn_add_const (fun c r _ _ ↦ (hint k c r).sub (hint m c r)) _
  -- the normalized sequence is Cauchy in the weighted `L¹`
  have hgBMO : ∀ k, MemBMO (g k) := fun k ↦ (u k).memBMO.sub (memBMO_const _)
  have hmean : ∀ k, ⨍ y in cube 0 1, g k y = 0 := fun k ↦
    (setAverage_sub_const h0 hT (hint k 0 1) _).trans (sub_self _)
  have hgmeas (k : ℕ) : AEStronglyMeasurable (g k) (weightMeasure n) :=
    ((u k).stronglyMeasurable_toFun.sub stronglyMeasurable_const).aestronglyMeasurable
  have hL1 : ∀ k m,
      eLpNorm (g k - g m) 1 (weightMeasure n) ≤ 2 * ENNReal.ofReal (dist (u k) (u m)) :=
    fun k m ↦ by
      have hmean' : ⨍ y in cube 0 1, (g k y - g m y) = 0 := by
        rw [setAverage_sub (hgint k 0 1) (hgint m 0 1), hmean, hmean, sub_self]
      rw [← hdist, eLpNorm_one_eq_lintegral_eNorm ((hgmeas k).sub (hgmeas m))]
      simpa [hmean'] using lintegral_weightMeasure_le ((hgBMO k).sub (hgBMO m))
  have hmem : ∀ k, MemLp (g k) 1 (weightMeasure n) := fun k ↦ by
    rw [memLp_iff_eLpNorm_of_ne_zero one_ne_zero, eLpNorm_one_eq_lintegral_eNorm (hgmeas k)]
    exact (lintegral_weightMeasure_le (u k).memBMO).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (u k).memBMO.seminormOn_lt_top)
  have hB : ∀ N, ENNReal.ofReal ((2⁻¹ : ℝ) ^ N) = 2⁻¹ ^ N := fun N ↦ by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  obtain ⟨f, hf, hlim⟩ := Lp.cauchy_complete_eLpNorm le_rfl hmem
    (B := fun N ↦ 2 * 2⁻¹ ^ N) (by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top)
    fun N k m hk hm ↦ (hL1 k m).trans_lt <| by
      rw [mul_comm, mul_comm 2, ← hB]
      exact ENNReal.mul_lt_mul_left two_ne_zero ENNReal.ofNat_ne_top
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (hu N k m hk hm))
  -- the limit is the `L¹_loc` limit, and the convergence holds in BMO
  have hfint : ∀ c r, IntegrableOn f (cube c r) := integrableOn_cube_of_memLp hf
  have hcube : ∀ c r, Tendsto (fun k ↦ ∫⁻ x in cube c r, ‖g k x - f x‖ₑ) atTop (𝓝 0) :=
    fun c r ↦ by
      obtain ⟨C, hC, hle⟩ := exists_lintegral_cube_le c r
      have := ENNReal.Tendsto.const_mul hlim (.inr hC)
      rw [mul_zero] at this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ ↦ bot_le)
        fun k ↦ by
          rw [eLpNorm_one_eq_lintegral_eNorm ((hgmeas k).sub hf.aestronglyMeasurable)]
          exact hle _
  have hbound : ∀ k, seminorm (g k - f) ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ k) := fun k ↦ by
    refine (seminormOn_le_liminf (u := fun m ↦ g k - g m)
      (fun c r _ _ ↦ (hgint k c r).sub (hfint c r))
      (fun m c r _ _ ↦ (hgint k c r).sub (hgint m c r)) fun c r _ _ ↦ ?_).trans ?_
    · refine (hcube c r).congr fun m ↦ lintegral_congr fun x ↦ ?_
      rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_left, eNorm_sub_rev]
    · refine liminf_le_of_frequently_le' ((eventually_ge_atTop k).mono fun m hm ↦ ?_).frequently
      exact (hdist k m).trans_le (ENNReal.ofReal_le_ofReal (hu k k m le_rfl hm).le)
  have hBMO : MemBMO f := ⟨fun c r _ _ ↦ hfint c r, by
    rw [show f = g 0 - (g 0 - f) by abel]
    exact (seminormOn_sub_le (fun c r _ _ ↦ hgint 0 c r)
      (fun c r _ _ ↦ (hgint 0 c r).sub (hfint c r))).trans_lt (ENNReal.add_lt_top.mpr
      ⟨((u 0).memBMO.sub (memBMO_const _)).seminormOn_lt_top,
        (hbound 0).trans_lt ENNReal.ofReal_lt_top⟩)⟩
  refine ⟨mk f hBMO (aestronglyMeasurable_of_memLp hf), tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num))⟩
  rw [dist_eq, seminorm_congr_ae ((EventuallyEq.refl _ _).sub (toFun_mk f _ _)),
    ← hseminorm k f hfint]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound k)

end Space

variable (n F) in
/-- **BMO modulo constants**, a normed space. -/
abbrev Quot : Type _ := SeparationQuotient (Space n F)

/-- `BMO(ℝⁿ)` modulo constants is a **Banach space**. -/
instance Quot.instCompleteSpace : CompleteSpace (Quot n F) := by
  infer_instance

end Space

end BMO
