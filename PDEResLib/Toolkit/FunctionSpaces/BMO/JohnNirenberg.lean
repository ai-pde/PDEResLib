import PDEResLib.Toolkit.FunctionSpaces.BMO.Basic
import PDEResLib.Toolkit.MeasureTheory.Dyadic.CalderonZygmundCubes

/-!
# The John–Nirenberg inequality

For `f ∈ BMO(Q)` on a cube `Q` with `‖f‖_{BMO(Q)} ≤ M`, `M > 0`:

* `volume_lt_le` — **John–Nirenberg**: `|{x ∈ Q : |f(x) − f_Q| > λ}| ≤ C₁ e^{−C₂ λ / M} |Q|`
  (`C₁, C₂ > 0` depending only on `n`); proof by iterated Calderón–Zygmund decomposition of `Q`;
* `laverage_exp_le` — exponential integrability `⨍_Q e^{c₀ |f − f_Q| / M} ≤ C`;
* `laverage_rpow_le` — the `Lᵖ` characterization `(⨍_Q |f − f_Q|^p)^{1/p} ≤ C(n,p) ‖f‖_{BMO(Q)}`,
  `0 < p < ∞` (the converse for `p ≥ 1` is Jensen);
* `laverage_exp_mul_laverage_exp_neg_le` — for real `f`: `(⨍_Q e^{c₀ f / M})(⨍_Q e^{−c₀ f / M}) ≤
  C²` (the crossover estimate of Moser's Harnack proof).
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BMO

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-! ### The affine map of the unit cube onto a cube -/

namespace JohnNirenberg

/-- The affine map `y ↦ 2r y + (c − r𝟙)`, sending `[0,1)ⁿ` onto `[c − r, c + r)ⁿ`. -/
def aff (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (2 * r) • y + WithLp.toLp 2 fun i ↦ c i - r

variable {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}

/-- Coordinates of `aff c r y`. -/
@[simp] theorem aff_apply (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    aff c r y i = 2 * r * y i + (c i - r) := by
  simp [aff]

/-- `aff c r` as a homeomorphism. -/
def affHomeomorph (hr : 0 < r) : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  (Homeomorph.smulOfNeZero (2 * r) (by positivity)).trans
    (Homeomorph.addRight (WithLp.toLp 2 fun i ↦ c i - r))

/-- The homeomorphism `affHomeomorph` is `aff c r`. -/
theorem coe_affHomeomorph (hr : 0 < r) : ⇑(affHomeomorph (c := c) hr) = aff c r := rfl

/-- `aff c r` is a measurable embedding. -/
theorem measurableEmbedding_aff (hr : 0 < r) : MeasurableEmbedding (aff c r) :=
  coe_affHomeomorph (c := c) hr ▸ (affHomeomorph hr).measurableEmbedding

/-- `aff c r` is surjective. -/
theorem surjective_aff (hr : 0 < r) : Function.Surjective (aff c r) :=
  coe_affHomeomorph (c := c) hr ▸ (affHomeomorph hr).surjective

/-- `aff c r` pushes Lebesgue measure to `(2r)^{-n}` times Lebesgue measure. -/
theorem map_aff (hr : 0 < r) :
    Measure.map (aff c r) volume = ENNReal.ofReal (((2 * r) ^ n)⁻¹) • volume := by
  have : aff c r = (· + WithLp.toLp 2 fun i ↦ c i - r) ∘ ((2 * r) • ·) := rfl
  rw [this, ← Measure.map_map (measurable_add_const _) (measurable_const_smul _),
    Measure.map_addHaar_smul volume (by positivity),
    Measure.map_smul _ (measurable_add_const _).aemeasurable, map_add_right_eq_self,
    finrank_euclideanSpace_fin, abs_of_pos (by positivity)]

/-- Change of variables `x = aff c r y` in a lower integral. -/
theorem setLIntegral_comp_aff (hr : 0 < r) (S : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ y in aff c r ⁻¹' S, h (aff c r y) = ENNReal.ofReal (((2 * r) ^ n)⁻¹) * ∫⁻ x in S, h x := by
  rw [← (measurableEmbedding_aff hr).lintegral_map, ← (measurableEmbedding_aff hr).restrict_map,
    map_aff hr, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

/-- An a.e. property pulled back by `aff c r` holds a.e. -/
theorem ae_of_ae_comp_aff (hr : 0 < r) {P : EuclideanSpace ℝ (Fin n) → Prop}
    (h : ∀ᵐ y, P (aff c r y)) : ∀ᵐ x, P x := by
  rwa [← (measurableEmbedding_aff hr).ae_map_iff, map_aff hr,
    Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.2 (by positivity)).ne'] at h

/-- Composition with `aff c r` preserves a.e. strong measurability. -/
theorem aestronglyMeasurable_comp_aff (hr : 0 < r) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : AEStronglyMeasurable h volume) : AEStronglyMeasurable (fun y ↦ h (aff c r y)) volume := by
  have := hh.smul_measure (ENNReal.ofReal (((2 * r) ^ n)⁻¹))
  rw [← map_aff hr] at this
  exact this.comp_measurable (measurableEmbedding_aff hr).measurable

/-- The centre of a dyadic cube. -/
def center (D : DyadicCube n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ((D.m i : ℝ) + 1 / 2) * 2 ^ D.j

/-- `aff c r` maps the open dyadic cube `D` onto an open cube. -/
theorem preimage_aff_cube (hr : 0 < r) (D : DyadicCube n) :
    aff c r ⁻¹' cube (aff c r (center D)) (r * 2 ^ D.j) = D.openSet := by
  ext y
  simp only [mem_preimage, cube, mem_ofPred_eq, DyadicCube.mem_openSet_iff, aff_apply, center]
  refine forall_congr' fun i ↦ ?_
  have hj := DyadicCube.two_zpow_pos D.j
  rw [show 2 * r * y i + (c i - r) - (2 * r * (((D.m i : ℝ) + 1 / 2) * 2 ^ D.j) + (c i - r)) =
    r * (2 * y i - (2 * D.m i + 1) * 2 ^ D.j) by simp; ring, abs_mul, abs_of_pos hr,
    mul_lt_mul_iff_right₀ hr, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The unit dyadic cube `[0,1)ⁿ`. -/
def unitCube : DyadicCube n := ⟨0, 0⟩

/-- `aff c r` maps `(0,1)ⁿ` onto the cube `Q = cube c r`. -/
theorem preimage_aff_cube_self (hr : 0 < r) :
    aff c r ⁻¹' cube c r = (unitCube : DyadicCube n).openSet := by
  convert preimage_aff_cube (c := c) hr unitCube using 3
  · ext i; simp [unitCube, center]; ring
  · simp [unitCube]

/-- The open dyadic cube lies in the half-open one. -/
theorem openSet_subset_set (D : DyadicCube n) : D.openSet ⊆ D.set := fun y hy i ↦ by
  have := (DyadicCube.mem_openSet_iff.1 hy) i
  exact ⟨this.1.le, this.2⟩

/-- The open and the half-open dyadic cubes differ by a null set. -/
theorem openSet_ae_eq_set (D : DyadicCube n) : D.openSet =ᵐ[volume] D.set :=
  ((PiLp.volume_preserving_ofLp (ι := Fin n)).quasiMeasurePreserving.preimage_ae_eq
    Measure.pi_Ioo_ae_eq_pi_Icc).trans D.closedSet_ae_eq_set

/-- A dyadic subcube of `[0,1)ⁿ` has its open cube inside `(0,1)ⁿ`. -/
theorem openSet_subset_unitCube {D : DyadicCube n} (hj : D.j ≤ 0)
    (hD : D.set ⊆ (unitCube : DyadicCube n).set) :
    D.openSet ⊆ (unitCube : DyadicCube n).openSet := by
  intro y hy
  rw [DyadicCube.mem_openSet_iff]
  intro i
  obtain ⟨hy1, hy2⟩ := DyadicCube.mem_openSet_iff.1 hy i
  obtain ⟨h0, h1⟩ := hD D.corner_mem_set i
  simp only [unitCube, Pi.zero_apply, Int.cast_zero, zero_mul, zpow_zero, zero_add, one_mul,
    DyadicCube.corner_apply] at h0 h1 ⊢
  -- `m 2^j < 1` with `2^{-j} ∈ ℕ` forces `(m + 1) 2^j ≤ 1`
  obtain ⟨k, hk⟩ : ∃ k : ℕ, D.j = -k := ⟨(-D.j).toNat, by omega⟩
  have h2 : (2 : ℝ) ^ D.j * 2 ^ k = 1 := by
    rw [hk, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
  have hpos := DyadicCube.two_zpow_pos D.j
  have hm : (D.m i : ℝ) < ((2 ^ k : ℤ) : ℝ) := by push_cast; nlinarith
  have hm' : (D.m i : ℝ) + 1 ≤ 2 ^ k := by
    exact_mod_cast Int.add_one_le_of_lt (by exact_mod_cast hm)
  constructor <;> nlinarith

/-- `‖⨍_s f − a‖ ≤ ⨍_s ‖f − a‖`. -/
theorem enorm_setAverage_sub_le {s : Set (EuclideanSpace ℝ (Fin n))} (h0 : volume s ≠ 0)
    (htop : volume s ≠ ∞) {f : EuclideanSpace ℝ (Fin n) → F} (hf : IntegrableOn f s) (a : F) :
    ‖(⨍ x in s, f x) - a‖ₑ ≤ ⨍⁻ x in s, ‖f x - a‖ₑ ∂volume := by
  have : IsProbabilityMeasure ((volume s)⁻¹ • volume.restrict s) :=
    ⟨by simp [ENNReal.inv_mul_cancel h0 htop]⟩
  rw [setAverage_eq', setLAverage_eq']
  have hfi : Integrable f ((volume s)⁻¹ • volume.restrict s) :=
    hf.smul_measure (ENNReal.inv_ne_top.2 h0)
  calc ‖(∫ x, f x ∂(volume s)⁻¹ • volume.restrict s) - a‖ₑ
      = ‖∫ x, (f x - a) ∂(volume s)⁻¹ • volume.restrict s‖ₑ := by
        rw [integral_sub hfi (integrable_const a), integral_const]; simp
    _ ≤ _ := eNorm_integral_le_lintegral_eNorm _

/-! ### One Calderón–Zygmund step inside a cube -/

open CalderonZygmund in
/-- **Calderón–Zygmund decomposition of a cube** at height `2M`, for `⨍_Q |f − f_Q| ≤ M`: countably
many open subcubes `Q_i ⊆ Q` with `∑ |Q_i| ≤ |Q|/2`, `|f_{Q_i} − f_Q| ≤ 2ⁿ · 2M`, and
`|f − f_Q| ≤ 2M` a.e. on `Q \ ⋃ Q_i`. (The dyadic Calderón–Zygmund cubes of `|f − f_Q| ∘ aff c r`.)
-/
theorem exists_czCubes (hr : 0 < r) {M : ℝ} (hM : 0 < M) {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : IntegrableOn f (cube c r)) (hosc : meanOsc f (cube c r) ≤ ENNReal.ofReal M) :
    ∃ (ι : Type) (_ : Countable ι) (c' : ι → EuclideanSpace ℝ (Fin n)) (r' : ι → ℝ),
      (∀ i, 0 < r' i) ∧ (∀ i, cube (c' i) (r' i) ⊆ cube c r) ∧
      ∑' i, volume (cube (c' i) (r' i)) ≤ 2⁻¹ * volume (cube c r) ∧
      (∀ i, ‖(⨍ y in cube (c' i) (r' i), f y) - ⨍ y in cube c r, f y‖ ≤ 2 ^ n * (2 * M)) ∧
      ∀ᵐ x, x ∈ cube c r → (∀ i, x ∉ cube (c' i) (r' i)) →
        ‖f x - ⨍ y in cube c r, f y‖ ≤ 2 * M := by
  have hQm : MeasurableSet (cube c r) := (isOpen_cube c r).measurableSet
  have hvolQ : volume (cube c r) = ENNReal.ofReal ((2 * r) ^ n) := volume_cube c hr.le
  set fQ := ⨍ y in cube c r, f y
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: `ℝ⁰` is a point, so `f = f_Q`
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i ↦ i.elim, fun i ↦ i.elim,
      by simp, fun i ↦ i.elim, Filter.Eventually.of_forall fun x _ _ ↦ ?_⟩
    have hx : ∀ y : EuclideanSpace ℝ (Fin 0), f y = f x := fun y ↦
      congrArg f (PiLp.ext fun i ↦ i.elim0)
    have : fQ = f x := by
      rw [show fQ = ⨍ _ in cube c r, f x from setAverage_congr_fun hQm
        (Filter.Eventually.of_forall fun y _ ↦ hx y), setAverage_const (by simp [hvolQ])
        (by simp [hvolQ])]
    rw [this, sub_self, norm_zero]
    positivity
  set T := aff c r
  set H : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := (cube c r).indicator fun x ↦ ‖f x - fQ‖ₑ
  set g : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun y ↦ (((cube c r).indicator (fun x ↦ ‖f x - fQ‖) (T y) : ℝ) : ℂ)
  have hg : ∀ y, ‖g y‖ₑ = H (T y) := fun y ↦ by
    by_cases h : T y ∈ cube c r
    · simp only [g, H, indicator_of_mem h]
      rw [← ofReal_norm, Complex.norm_real, norm_norm, ofReal_norm]
    · simp [g, H, h]
  have hκ : ENNReal.ofReal (((2 * r) ^ n)⁻¹) = (volume (cube c r))⁻¹ := by
    rw [hvolQ, ENNReal.ofReal_inv_of_pos (by positivity)]
  have hgint_eq : ∫⁻ y, ‖g y‖ₑ = meanOsc f (cube c r) := by
    simp_rw [hg]
    have := setLIntegral_comp_aff (c := c) hr univ H
    simp only [preimage_univ, Measure.restrict_univ] at this
    rw [this, lintegral_indicator hQm, meanOsc, setLAverage_eq, hκ, ENNReal.div_eq_inv_mul]
  have hg_int : Integrable g := by
    refine ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable (aestronglyMeasurable_comp_aff hr
      ((aestronglyMeasurable_indicator_iff hQm).2
        (hf.aestronglyMeasurable.sub aestronglyMeasurable_const).norm)), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, hgint_eq]
    exact hosc.trans_lt ENNReal.ofReal_lt_top
  -- the integral of `|g|` over a dyadic cube whose image lies in `Q`
  have hD_int : ∀ D : DyadicCube n, cube (T (center D)) (r * 2 ^ D.j) ⊆ cube c r →
      ∫⁻ y in D.set, ‖g y‖ₑ = (volume (cube c r))⁻¹ *
        ∫⁻ x in cube (T (center D)) (r * 2 ^ D.j), ‖f x - fQ‖ₑ := fun D hD ↦ by
    simp_rw [hg]
    rw [← Measure.restrict_congr_set (openSet_ae_eq_set D), ← preimage_aff_cube hr D,
      setLIntegral_comp_aff hr, hκ]
    exact congrArg _ (setLIntegral_congr_fun (isOpen_cube _ _).measurableSet
      fun x hx ↦ indicator_of_mem (hD hx) _)
  -- the Calderón–Zygmund cubes are dyadic subcubes of `[0,1)ⁿ`
  have hsub : ∀ D ∈ czCubes g (2 * M), D.j ≤ 0 ∧ D.set ⊆ (unitCube : DyadicCube n).set := by
    intro D hD
    have hlt := hD.1
    have hle : ∫⁻ y in D.set, ‖g y‖ₑ ≤ ENNReal.ofReal M :=
      (setLIntegral_le_lintegral _ _).trans (hgint_eq ▸ hosc)
    have hj : D.j ≤ 0 := by
      by_contra hj
      have h1 : 1 ≤ volume D.set := by
        rw [DyadicCube.volume_set]
        exact one_le_pow₀ (ENNReal.one_le_ofReal.2 (one_le_zpow₀ one_le_two (not_le.1 hj).le))
      have : ENNReal.ofReal (2 * M) ≤ ENNReal.ofReal M :=
        calc ENNReal.ofReal (2 * M) = ENNReal.ofReal (2 * M) * 1 := (mul_one _).symm
          _ ≤ ENNReal.ofReal (2 * M) * volume D.set := by gcongr
          _ ≤ _ := hlt.le.trans hle
      have := (ENNReal.ofReal_le_ofReal_iff hM.le).1 this
      linarith
    refine ⟨hj, (DyadicCube.subset_or_disjoint (Q' := unitCube) hj).resolve_right fun hdis ↦ ?_⟩
    have : ∫⁻ y in D.set, ‖g y‖ₑ = 0 := by
      rw [setLIntegral_congr_fun D.measurableSet_set (g := fun _ ↦ 0) fun y hy ↦ ?_,
        lintegral_zero]
      rw [hg]
      refine indicator_of_notMem (fun hTy ↦ ?_) _
      have : y ∈ (unitCube : DyadicCube n).openSet := by
        rw [← preimage_aff_cube_self hr]; exact hTy
      exact Set.disjoint_left.1 hdis hy (openSet_subset_set _ this)
    rw [this] at hlt
    exact not_lt_zero hlt
  have hsubQ : ∀ D ∈ czCubes g (2 * M), cube (T (center D)) (r * 2 ^ D.j) ⊆ cube c r := by
    intro D hD
    obtain ⟨hj, hDs⟩ := hsub D hD
    refine ((surjective_aff (c := c) hr).preimage_subset_preimage_iff).1 ?_
    rw [preimage_aff_cube hr, preimage_aff_cube_self hr]
    exact openSet_subset_unitCube hj hDs
  have hvol : ∀ D : DyadicCube n,
      volume (cube (T (center D)) (r * 2 ^ D.j)) = volume (cube c r) * volume D.set := by
    intro D
    rw [volume_cube _ (by positivity), hvolQ, DyadicCube.volume_set,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    congr 2; ring
  refine ⟨czCubes g (2 * M), inferInstance, fun D ↦ T (center D.val), fun D ↦ r * 2 ^ D.val.j,
    fun D ↦ by positivity, fun D ↦ hsubQ D D.property, ?_, fun D ↦ ?_, ?_⟩
  · -- total measure
    have hhalf : ENNReal.ofReal M = 2⁻¹ * ENNReal.ofReal (2 * M) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← mul_assoc,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    calc ∑' D : czCubes g (2 * M), volume (cube (T (center D.val)) (r * 2 ^ D.val.j))
        = volume (cube c r) * ∑' D : czCubes g (2 * M), volume (D : DyadicCube n).set := by
          simp_rw [hvol]; exact ENNReal.tsum_mul_left
      _ ≤ volume (cube c r) * ((∫⁻ y, ‖g y‖ₑ) / ENNReal.ofReal (2 * M)) := by
          gcongr; exact tsum_volume_czCubes_le (by positivity)
      _ ≤ volume (cube c r) * 2⁻¹ := by
          gcongr
          rw [hgint_eq]
          exact ENNReal.div_le_of_le_mul (hosc.trans hhalf.le)
      _ = 2⁻¹ * volume (cube c r) := mul_comm _ _
  · -- the averages over the selected cubes
    set Q' := cube (T (center D.val)) (r * 2 ^ D.val.j)
    have hQ'0 : volume Q' ≠ 0 := by
      rw [volume_cube _ (by positivity)]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hQ'top : volume Q' ≠ ∞ := by
      rw [volume_cube _ (by positivity)]
      exact ENNReal.ofReal_ne_top
    have key : ‖(⨍ y in Q', f y) - fQ‖ₑ ≤ 2 ^ n * ENNReal.ofReal (2 * M) := by
      refine (enorm_setAverage_sub_le hQ'0 hQ'top (hf.mono_set (hsubQ D D.property)) fQ).trans ?_
      rw [setLAverage_eq]
      refine ENNReal.div_le_of_le_mul ?_
      have h1 := lintegral_le_of_mem_czCubes D.property
      rw [hD_int D (hsubQ D D.property)] at h1
      have hQ0 : volume (cube c r) ≠ 0 := by
        rw [hvolQ]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
      have hQtop : volume (cube c r) ≠ ∞ := by rw [hvolQ]; exact ENNReal.ofReal_ne_top
      calc ∫⁻ x in Q', ‖f x - fQ‖ₑ
          = volume (cube c r) * ((volume (cube c r))⁻¹ * ∫⁻ x in Q', ‖f x - fQ‖ₑ) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hQ0 hQtop, one_mul]
        _ ≤ volume (cube c r) *
            (2 ^ n * ENNReal.ofReal (2 * M) * volume (D : DyadicCube n).set) := by
            gcongr
        _ = 2 ^ n * ENNReal.ofReal (2 * M) * volume Q' := by rw [hvol]; ring
    rw [← ofReal_norm, show (2 : ℝ≥0∞) ^ n * ENNReal.ofReal (2 * M) =
      ENNReal.ofReal (2 ^ n * (2 * M)) by
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ n), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat]] at key
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key
  · -- the good part
    have h1 := ae_enorm_le_of_notMem_czSet hn hg_int (show (0 : ℝ) < 2 * M by positivity)
    have h2 : ∀ᵐ y, ∀ D : DyadicCube n, y ∈ D.set → y ∈ D.openSet :=
      ae_all_iff.2 fun D ↦ (openSet_ae_eq_set D).mem_iff.mono fun y hy ↦ hy.2
    refine ae_of_ae_comp_aff (c := c) hr ?_
    filter_upwards [h1, h2] with y hy1 hy2 hyQ hyD
    have hyΩ : y ∉ czSet g (2 * M) := by
      rw [mem_czSet_iff]
      rintro ⟨D, hD, hyD'⟩
      refine hyD ⟨D, hD⟩ ?_
      change y ∈ T ⁻¹' cube (T (center D)) (r * 2 ^ D.j)
      rw [preimage_aff_cube hr]
      exact hy2 D hyD'
    have := hy1 hyΩ
    rw [hg, show H (T y) = ‖f (T y) - fQ‖ₑ from indicator_of_mem hyQ _, ← ofReal_norm] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this

/-! ### Iteration -/

/-- **Geometric decay** (iterated Calderón–Zygmund decomposition): if `‖f‖_{BMO(Q)} ≤ M`, then
`|{x ∈ Q : |f − f_Q| ≥ k · 4·2ⁿ M}| ≤ 2^{-k} |Q|`. -/
theorem volume_le_inv_two_pow (f : EuclideanSpace ℝ (Fin n) → F) {M : ℝ} (hM : 0 < M) (k : ℕ) :
    ∀ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r → IntegrableOn f (cube c r) →
      seminormOn (cube c r) f ≤ ENNReal.ofReal M →
      volume {x | x ∈ cube c r ∧ k * (4 * 2 ^ n * M) ≤ ‖f x - ⨍ y in cube c r, f y‖} ≤
        2⁻¹ ^ k * volume (cube c r) := by
  induction k with
  | zero => exact fun c r _ _ _ ↦ by simp
  | succ k ih =>
    intro c r hr hf hfM
    obtain ⟨ι, _, c', r', hr', hsub, hsum, havg, hae⟩ :=
      exists_czCubes hr hM hf ((meanOsc_le_seminormOn hr subset_rfl).trans hfM)
    set A := 4 * 2 ^ n * M
    have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    have hA : 2 * M < A := by simp only [A]; nlinarith
    have hA' : 2 ^ n * (2 * M) ≤ A := by simp only [A]; nlinarith
    have hkA : 0 ≤ (k : ℝ) * A := by positivity
    calc volume {x | x ∈ cube c r ∧ ((k + 1 : ℕ) : ℝ) * A ≤ ‖f x - ⨍ y in cube c r, f y‖}
        ≤ volume (⋃ i, {x | x ∈ cube (c' i) (r' i) ∧
            k * A ≤ ‖f x - ⨍ y in cube (c' i) (r' i), f y‖}) := by
          refine measure_mono_ae ?_
          filter_upwards [hae] with x hx ⟨hxQ, hxk⟩
          push_cast at hxk
          by_cases h : ∃ i, x ∈ cube (c' i) (r' i)
          · obtain ⟨i, hi⟩ := h
            refine mem_iUnion.2 ⟨i, hi, ?_⟩
            have := norm_sub_le_norm_sub_add_norm_sub (f x) (⨍ y in cube (c' i) (r' i), f y)
              (⨍ y in cube c r, f y)
            linarith [havg i]
          · linarith [hx hxQ (not_exists.1 h)]
      _ ≤ ∑' i, volume {x | x ∈ cube (c' i) (r' i) ∧
            k * A ≤ ‖f x - ⨍ y in cube (c' i) (r' i), f y‖} := measure_iUnion_le _
      _ ≤ ∑' i, 2⁻¹ ^ k * volume (cube (c' i) (r' i)) := tsum_le_tsum fun i ↦
          ih _ _ (hr' i) (hf.mono_set (hsub i)) ((seminormOn_mono (hsub i)).trans hfM)
      _ = 2⁻¹ ^ k * ∑' i, volume (cube (c' i) (r' i)) := ENNReal.tsum_mul_left
      _ ≤ 2⁻¹ ^ k * (2⁻¹ * volume (cube c r)) := by gcongr
      _ = 2⁻¹ ^ (k + 1) * volume (cube c r) := by rw [pow_succ, mul_assoc]

end JohnNirenberg

open JohnNirenberg

/-- **John–Nirenberg inequality.** -/
theorem volume_lt_le (n : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (f : EuclideanSpace ℝ (Fin n) → F) (c : EuclideanSpace ℝ (Fin n)) (r M : ℝ), 0 < r → 0 < M →
        MemBMOOn (cube c r) f → seminormOn (cube c r) f ≤ ENNReal.ofReal M → ∀ l : ℝ,
          volume {x | x ∈ cube c r ∧ l < ‖f x - ⨍ y in cube c r, f y‖} ≤
            ENNReal.ofReal (C₁ * Real.exp (-(C₂ * l / M))) * volume (cube c r) := by
  refine ⟨2, Real.log 2 / (4 * 2 ^ n), two_pos, by positivity, fun f c r M hr hM hf hfM l ↦ ?_⟩
  set A := 4 * 2 ^ n * M
  have hA : 0 < A := by positivity
  set k := ⌊l / A⌋₊
  have hsub : {x | x ∈ cube c r ∧ l < ‖f x - ⨍ y in cube c r, f y‖} ⊆
      {x | x ∈ cube c r ∧ k * A ≤ ‖f x - ⨍ y in cube c r, f y‖} := by
    rintro x ⟨hx, hl⟩
    refine ⟨hx, ?_⟩
    rcases le_or_gt 0 l with h0 | h0
    · calc (k : ℝ) * A ≤ l / A * A := by gcongr; exact Nat.floor_le (div_nonneg h0 hA.le)
        _ = l := div_mul_cancel₀ _ hA.ne'
        _ ≤ _ := hl.le
    · rw [show k = 0 from Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg h0.le hA.le)]
      simp
  refine (measure_mono hsub).trans ((volume_le_inv_two_pow f hM k c r hr
    (hf.integrableOn c r hr subset_rfl) hfM).trans ?_)
  gcongr
  have hlog := Real.log_pos one_lt_two
  have hlt : l / A < k + 1 := Nat.lt_floor_add_one _
  have key : (2⁻¹ : ℝ) ^ k ≤ 2 * Real.exp (-(Real.log 2 / (4 * 2 ^ n) * l / M)) :=
    calc (2⁻¹ : ℝ) ^ k = 2 * Real.exp (((k + 1 : ℕ) : ℝ) * -Real.log 2) := by
          rw [Real.exp_natCast_mul, Real.exp_neg, Real.exp_log two_pos, pow_succ]; ring
      _ ≤ 2 * Real.exp (-(Real.log 2 / (4 * 2 ^ n) * l / M)) := by
          gcongr
          rw [show Real.log 2 / (4 * 2 ^ n) * l / M = Real.log 2 * (l / A) by
            simp only [A]; field_simp]
          push_cast
          nlinarith
  rw [show (2⁻¹ : ℝ≥0∞) ^ k = ENNReal.ofReal ((2⁻¹ : ℝ) ^ k) by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
  exact ENNReal.ofReal_le_ofReal key


/-- **Exponential integrability.** -/
theorem laverage_exp_le (n : ℕ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
      ∀ (f : EuclideanSpace ℝ (Fin n) → F) (c : EuclideanSpace ℝ (Fin n)) (r M : ℝ), 0 < r → 0 < M →
        MemBMOOn (cube c r) f → seminormOn (cube c r) f ≤ ENNReal.ofReal M →
          ⨍⁻ x in cube c r, ENNReal.ofReal
          (Real.exp (c₀ * ‖f x - ⨍ y in cube c r, f y‖ / M)) ∂volume ≤
            ENNReal.ofReal C := by
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  refine ⟨Real.log (3 / 2) / (4 * 2 ^ n), 6, by positivity, by norm_num,
    fun f c r M hr hM hf hfM ↦ ?_⟩
  set Q := cube c r
  set A := 4 * 2 ^ n * M
  have hA : 0 < A := by positivity
  set s : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖f x - ⨍ y in Q, f y‖
  have hfQ := hf.integrableOn c r hr subset_rfl
  have hQm : MeasurableSet Q := (isOpen_cube c r).measurableSet
  have hvol0 : volume Q ≠ 0 := by
    rw [volume_cube c hr.le]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hvoltop : volume Q ≠ ∞ := by rw [volume_cube c hr.le]; exact ENNReal.ofReal_ne_top
  have hs : AEMeasurable s (volume.restrict Q) :=
    (hfQ.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.aemeasurable
  -- pointwise: `e^{c₀ s / M} ≤ ∑_k (3/2)^{k+1} 1_{s ≥ k A}`
  have hpt : ∀ x, ENNReal.ofReal (Real.exp (Real.log (3 / 2) / (4 * 2 ^ n) * s x / M)) ≤
      ∑' k : ℕ, (Ici ((k : ℝ) * A)).indicator
      (fun _ ↦ ENNReal.ofReal ((3 / 2) ^ (k + 1))) (s x) := by
    intro x
    have ht : 0 ≤ s x / A := div_nonneg (norm_nonneg _) hA.le
    refine le_trans ?_ (le_tsum _ ⌊s x / A⌋₊)
    rw [indicator_of_mem (show s x ∈ Ici ((⌊s x / A⌋₊ : ℝ) * A) from
      (le_div_iff₀ hA).1 (Nat.floor_le ht))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.exp (Real.log (3 / 2) / (4 * 2 ^ n) * s x / M) =
        Real.exp (Real.log (3 / 2) * (s x / A)) := by
          congr 1; simp only [A]; field_simp
      _ ≤ Real.exp (((⌊s x / A⌋₊ + 1 : ℕ) : ℝ) * Real.log (3 / 2)) := by
          refine Real.exp_le_exp.2 ?_
          push_cast
          nlinarith [Nat.lt_floor_add_one (s x / A)]
      _ = (3 / 2) ^ (⌊s x / A⌋₊ + 1) := by rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have hterm : ∀ k : ℕ, ∫⁻ x in Q, (Ici ((k : ℝ) * A)).indicator
      (fun _ ↦ ENNReal.ofReal ((3 / 2) ^ (k + 1))) (s x) ≤
        ENNReal.ofReal (3 / 2 * (3 / 4) ^ k) * volume Q := by
    intro k
    calc ∫⁻ x in Q, (Ici ((k : ℝ) * A)).indicator (fun _ ↦ ENNReal.ofReal ((3 / 2) ^ (k + 1))) (s x)
        = ∫⁻ x in Q, (s ⁻¹' Ici ((k : ℝ) * A)).indicator
            (fun _ ↦ ENNReal.ofReal ((3 / 2) ^ (k + 1))) x := rfl
      _ ≤ ENNReal.ofReal ((3 / 2) ^ (k + 1)) * volume.restrict Q (s ⁻¹' Ici ((k : ℝ) * A)) :=
          lintegral_indicator_const_le _ _
      _ = ENNReal.ofReal ((3 / 2) ^ (k + 1)) * volume {x | x ∈ Q ∧ k * A ≤ s x} := by
          rw [Measure.restrict_apply' hQm, inter_comm]; rfl
      _ ≤ ENNReal.ofReal ((3 / 2) ^ (k + 1)) * (2⁻¹ ^ k * volume Q) := by
          gcongr; exact volume_le_inv_two_pow f hM k c r hr hfQ hfM
      _ = ENNReal.ofReal (3 / 2 * (3 / 4) ^ k) * volume Q := by
          rw [← mul_assoc, show (2⁻¹ : ℝ≥0∞) ^ k = ENNReal.ofReal ((2⁻¹ : ℝ) ^ k) by
            rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
              ENNReal.ofReal_ofNat], ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [pow_succ, show (3 / 4 : ℝ) = 3 / 2 * 2⁻¹ by norm_num, mul_pow]
          ring
  have hsum : ∑' k : ℕ, ENNReal.ofReal (3 / 2 * (3 / 4) ^ k) = ENNReal.ofReal 6 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _), tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ x in Q, ENNReal.ofReal (Real.exp (Real.log (3 / 2) / (4 * 2 ^ n) * s x / M))
      ≤ ∫⁻ x in Q, ∑' k : ℕ, (Ici ((k : ℝ) * A)).indicator
          (fun _ ↦ ENNReal.ofReal ((3 / 2) ^ (k + 1))) (s x) := lintegral_mono hpt
    _ = ∑' k : ℕ, ∫⁻ x in Q, (Ici ((k : ℝ) * A)).indicator
          (fun _ ↦ ENNReal.ofReal ((3 / 2) ^ (k + 1))) (s x) :=
        lintegral_tsum fun k ↦ (measurable_const.indicator measurableSet_Ici).comp_aemeasurable hs
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (3 / 2 * (3 / 4) ^ k) * volume Q := tsum_le_tsum hterm
    _ = ENNReal.ofReal 6 * volume Q := by rw [ENNReal.tsum_mul_right, hsum]

/-- `x^p ≤ (1 + N!) eˣ` for `x ≥ 0`, `0 ≤ p ≤ N`. -/
private theorem rpow_le_mul_exp {p : ℝ} (hp : 0 ≤ p) {x : ℝ} (hx : 0 ≤ x) :
    x ^ p ≤ (1 + (⌈p⌉₊).factorial) * Real.exp x := by
  have hN : (0 : ℝ) < (⌈p⌉₊).factorial := by exact_mod_cast Nat.factorial_pos _
  have hexp := Real.add_one_le_exp x
  rcases le_total x 1 with h1 | h1
  · nlinarith [Real.rpow_le_one hx h1 hp]
  · have := Real.pow_div_factorial_le_exp x hx ⌈p⌉₊
    rw [div_le_iff₀ hN] at this
    have : x ^ p ≤ x ^ (⌈p⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil p)
    rw [Real.rpow_natCast] at this
    nlinarith

/-- Pulling a constant out of a lower average. -/
private theorem setLAverage_const_mul (a : ℝ≥0∞) (ha : a ≠ ∞) (s : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ⨍⁻ x in s, a * g x ∂volume = a * ⨍⁻ x in s, g x ∂volume := by
  rw [setLAverage_eq, setLAverage_eq, lintegral_const_mul' _ _ ha, mul_div_assoc]

/-- **`Lᵖ` characterization of BMO.** -/
theorem laverage_rpow_le (n : ℕ) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : EuclideanSpace ℝ (Fin n) → F) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
        MemBMOOn (cube c r) f →
          (⨍⁻ x in cube c r, ‖f x - ⨍ y in cube c r, f y‖ₑ ^ p ∂volume) ^ (1 / p) ≤
            ENNReal.ofReal C * seminormOn (cube c r) f := by
  obtain ⟨c₀, C, hc₀, hC, hexp⟩ := laverage_exp_le (F := F) n
  set K : ℝ := 1 + (⌈p⌉₊).factorial
  have hK : 0 < K := by positivity
  set Cp := (K * C) ^ (1 / p) / c₀
  have hCp : 0 < Cp := by positivity
  refine ⟨Cp, hCp, fun f c r hr hf ↦ ?_⟩
  set fQ := ⨍ y in cube c r, f y
  -- the bound for each admissible `M`
  have hmain : ∀ M : ℝ, 0 < M → seminormOn (cube c r) f ≤ ENNReal.ofReal M →
      (⨍⁻ x in cube c r, ‖f x - fQ‖ₑ ^ p ∂volume) ^ (1 / p) ≤ ENNReal.ofReal (Cp * M) := by
    intro M hM hfM
    have h1 : ∀ x, ‖f x - fQ‖ₑ ^ p ≤ ENNReal.ofReal (K * (M / c₀) ^ p) *
        ENNReal.ofReal (Real.exp (c₀ * ‖f x - fQ‖ / M)) := by
      intro x
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := rpow_le_mul_exp hp.le (x := c₀ * ‖f x - fQ‖ / M) (by positivity)
      calc ‖f x - fQ‖ ^ p = (M / c₀) ^ p * (c₀ * ‖f x - fQ‖ / M) ^ p := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            congr 1
            field_simp
        _ ≤ (M / c₀) ^ p * (K * Real.exp (c₀ * ‖f x - fQ‖ / M)) := by gcongr
        _ = _ := by ring
    have h2 : ⨍⁻ x in cube c r, ‖f x - fQ‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal (K * (M / c₀) ^ p * C) := by
      calc ⨍⁻ x in cube c r, ‖f x - fQ‖ₑ ^ p ∂volume
          ≤ ⨍⁻ x in cube c r, ENNReal.ofReal (K * (M / c₀) ^ p) *
              ENNReal.ofReal (Real.exp (c₀ * ‖f x - fQ‖ / M)) ∂volume :=
            setLAverage_mono_ae _ (Filter.Eventually.of_forall h1)
        _ ≤ ENNReal.ofReal (K * (M / c₀) ^ p) * ENNReal.ofReal C := by
            rw [setLAverage_const_mul _ ENNReal.ofReal_ne_top]
            gcongr
            exact hexp f c r M hr hM hf hfM
        _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
    calc (⨍⁻ x in cube c r, ‖f x - fQ‖ₑ ^ p ∂volume) ^ (1 / p)
        ≤ ENNReal.ofReal (K * (M / c₀) ^ p * C) ^ (1 / p) := by gcongr
      _ = ENNReal.ofReal (Cp * M) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        congr 1
        rw [mul_right_comm, Real.mul_rpow (by positivity) (by positivity), one_div,
          Real.rpow_rpow_inv (by positivity) hp.ne']
        simp only [Cp, one_div]
        ring
  -- optimize over `M`
  set S := seminormOn (cube c r) f
  have hS : S ≠ ∞ := hf.seminormOn_lt_top.ne
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε' : (0 : ℝ) < ε := hε
  refine (hmain (S.toReal + ε / Cp) (by positivity) ?_).trans (le_of_eq ?_)
  · rw [← ENNReal.ofReal_toReal hS]
    exact ENNReal.ofReal_le_ofReal (by
      simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      linarith [div_pos hε' hCp])
  · rw [mul_add, mul_div_cancel₀ _ hCp.ne', ENNReal.ofReal_add (by positivity) hε'.le,
      ENNReal.ofReal_mul hCp.le, ENNReal.ofReal_toReal hS, ENNReal.ofReal_coe_nnreal]

/-- **Crossover**: for real `f ∈ BMO(Q)` with `‖f‖_{BMO(Q)} ≤ M`,
`(⨍_Q e^{c₀ f / M}) (⨍_Q e^{−c₀ f / M}) ≤ C²`. -/
theorem laverage_exp_mul_laverage_exp_neg_le (n : ℕ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n)) (r M : ℝ), 0 < r → 0 < M →
        MemBMOOn (cube c r) f → seminormOn (cube c r) f ≤ ENNReal.ofReal M →
          (⨍⁻ x in cube c r, ENNReal.ofReal (Real.exp (c₀ * f x / M)) ∂volume) *
            (⨍⁻ x in cube c r, ENNReal.ofReal (Real.exp (-(c₀ * f x / M))) ∂volume) ≤
            ENNReal.ofReal (C ^ 2) := by
  obtain ⟨c₀, C, hc₀, hC, hexp⟩ := laverage_exp_le (F := ℝ) n
  refine ⟨c₀, C, hc₀, hC, fun f c r M hr hM hf hfM ↦ ?_⟩
  set a := ⨍ y in cube c r, f y
  -- `⨍ e^{g} ≤ e^{b} C` whenever `g ≤ b + c₀ |f − f_Q| / M`
  have key : ∀ (b : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ x, g x ≤ b + c₀ * ‖f x - a‖ / M) →
        ⨍⁻ x in cube c r, ENNReal.ofReal (Real.exp (g x)) ∂volume ≤
          ENNReal.ofReal (Real.exp b * C) := by
    intro b g hg
    calc ⨍⁻ x in cube c r, ENNReal.ofReal (Real.exp (g x)) ∂volume
        ≤ ⨍⁻ x in cube c r, ENNReal.ofReal (Real.exp b) *
            ENNReal.ofReal (Real.exp (c₀ * ‖f x - a‖ / M)) ∂volume := by
          refine setLAverage_mono_ae _ (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hg x))
      _ ≤ ENNReal.ofReal (Real.exp b) * ENNReal.ofReal C := by
          rw [setLAverage_const_mul _ ENNReal.ofReal_ne_top]
          gcongr
          exact hexp f c r M hr hM hf hfM
      _ = _ := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  have hcM : 0 < c₀ / M := div_pos hc₀ hM
  calc (⨍⁻ x in cube c r, ENNReal.ofReal (Real.exp (c₀ * f x / M)) ∂volume) *
        (⨍⁻ x in cube c r, ENNReal.ofReal (Real.exp (-(c₀ * f x / M))) ∂volume)
      ≤ ENNReal.ofReal (Real.exp (c₀ * a / M) * C) *
          ENNReal.ofReal (Real.exp (-(c₀ * a / M)) * C) := by
        gcongr
        · refine key _ _ fun x ↦ ?_
          have := mul_le_mul_of_nonneg_left (le_abs_self (f x - a)) hcM.le
          rw [Real.norm_eq_abs]
          simp only [mul_div_right_comm c₀] at this ⊢
          nlinarith
        · refine key _ _ fun x ↦ ?_
          have := mul_le_mul_of_nonneg_left (neg_abs_le (f x - a)) hcM.le
          rw [Real.norm_eq_abs]
          simp only [mul_div_right_comm c₀] at this ⊢
          nlinarith
    _ = ENNReal.ofReal (C ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), Real.exp_neg]
        congr 1
        field_simp

end BMO
