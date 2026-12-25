import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Standard mollifiers: smoothing, a.e. convergence, local uniform convergence

(`pde_latex/PDE/Background/MeasureTheory/MollifiersAndConvolution.tex`, general mollifier
version.)

A *standard mollifier* on `ℝⁿ` is any `η ∈ C_c^∞(ℝⁿ)` with `η ≥ 0`, `supp η ⊆ closedBall 0 1`
and `∫ η = 1` (`StandardMollifier.IsStdMollifier`). For `ε > 0` we set
`η_ε(z) = ε^{-n} η(z/ε)` (`StandardMollifier.scaled`), `U_ε = {x ∈ U | closedBall x ε ⊆ U}`
(`StandardMollifier.innerSet`) and, for `f ∈ L¹_loc(U)`,
`f^ε(x) = ∫_U η_ε(x − y) f(y) dy` (`StandardMollifier.mollifyWith`).

Unlike `PDE.Background.MeasureTheory.MollifiersAndConvolution` (which uses Mathlib's
`ContDiffBump.normed` family), the mollifier here is an arbitrary function satisfying the four
defining properties.

Main results:
* `StandardMollifier.contDiffOn_mollifyWith` — `f^ε ∈ C^∞(U_ε)`;
* `StandardMollifier.ae_tendsto_mollifyWith` — `f^ε(x) → f(x)` for a.e. `x ∈ U` as `ε ↓ 0`
  (Lebesgue differentiation, via Mathlib's `tendsto_integral_smul_of_tendsto_average_norm_sub`);
* `StandardMollifier.tendstoUniformlyOn_mollifyWith` — if `f ∈ C(U)` then `f^ε → f` uniformly
  on every `V ⋐ U`.

Auxiliary: `StandardMollifier.ae_of_forall_ball` — an a.e. statement on an open set can be
checked on a countable family of balls `ball q r` with `closedBall q (2r) ⊆ U`.
-/

open MeasureTheory Metric Filter Topology Set Function
open scoped ContDiff Convolution

namespace StandardMollifier

variable {n : ℕ}

local notation "X" => (Fin n → ℝ)

/-- A **standard mollifier**: smooth, nonnegative, supported in the closed unit ball, integral one.
(Compact support follows from `tsupport_subset`.) -/
structure IsStdMollifier (η : X → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ η
  nonneg : ∀ z, 0 ≤ η z
  tsupport_subset : tsupport η ⊆ closedBall 0 1
  integral_eq_one : ∫ z, η z = 1

/-- The rescaled mollifier `η_ε(z) = ε^{-n} η(z/ε)`. -/
noncomputable def scaled (η : X → ℝ) (ε : ℝ) (z : X) : ℝ := (ε ^ n)⁻¹ * η (ε⁻¹ • z)

/-- `U_ε = {x ∈ U | closedBall x ε ⊆ U}`. -/
def innerSet (U : Set X) (ε : ℝ) : Set X := {x ∈ U | closedBall x ε ⊆ U}

/-- The mollification `f^ε(x) = ∫_U η_ε(x − y) f(y) dy`. -/
noncomputable def mollifyWith (η : X → ℝ) (ε : ℝ) (f : X → ℝ) (U : Set X) (x : X) : ℝ :=
  ∫ y in U, scaled η ε (x - y) * f y

variable {η : (Fin n → ℝ) → ℝ} {ε : ℝ}

theorem IsStdMollifier.hasCompactSupport (hη : IsStdMollifier η) : HasCompactSupport η :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hη.tsupport_subset

/-- A standard mollifier is bounded. -/
theorem IsStdMollifier.exists_bound (hη : IsStdMollifier η) : ∃ M, ∀ z, |η z| ≤ M :=
  hη.contDiff.continuous.bounded_above_of_compact_support hη.hasCompactSupport

theorem scaled_nonneg (hη : IsStdMollifier η) (hε : 0 < ε) (z : X) : 0 ≤ scaled η ε z :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg hε.le _)) (hη.nonneg _)

theorem contDiff_scaled (hη : IsStdMollifier η) : ContDiff ℝ ∞ (scaled η ε) :=
  contDiff_const.mul (hη.contDiff.comp (contDiff_const_smul ε⁻¹))

theorem continuous_scaled (hη : IsStdMollifier η) : Continuous (scaled η ε) :=
  (contDiff_scaled hη).continuous

theorem support_scaled_subset (hη : IsStdMollifier η) (hε : 0 < ε) :
    support (scaled η ε) ⊆ closedBall 0 ε := by
  intro z hz
  have h1 : η (ε⁻¹ • z) ≠ 0 := by
    intro h; apply hz; simp [scaled, h]
  have h2 : ε⁻¹ • z ∈ closedBall (0 : X) 1 :=
    hη.tsupport_subset (subset_tsupport _ (mem_support.2 h1))
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε] at h2
  rw [mem_closedBall_zero_iff]
  rwa [inv_mul_le_iff₀ hε, mul_one] at h2

theorem tsupport_scaled_subset (hη : IsStdMollifier η) (hε : 0 < ε) :
    tsupport (scaled η ε) ⊆ closedBall 0 ε :=
  closure_minimal (support_scaled_subset hη hε) isClosed_closedBall

theorem hasCompactSupport_scaled (hη : IsStdMollifier η) (hε : 0 < ε) :
    HasCompactSupport (scaled η ε) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_scaled_subset hη hε)

/-- `|η_ε| ≤ M / εⁿ` when `|η| ≤ M`. -/
theorem abs_scaled_le (hε : 0 < ε) {M : ℝ} (hM : ∀ z, |η z| ≤ M) (z : X) :
    |scaled η ε z| ≤ M / ε ^ n := by
  rw [scaled, abs_mul, abs_inv, abs_of_pos (pow_pos hε n), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.2 (pow_pos hε n).le)

/-- `∫ η_ε = 1`. -/
theorem integral_scaled (hη : IsStdMollifier η) (hε : 0 < ε) : ∫ z, scaled η ε z = 1 := by
  simp only [scaled]
  rw [integral_const_mul, Measure.integral_comp_inv_smul volume η ε, Module.finrank_fin_fun,
    hη.integral_eq_one, abs_of_pos (pow_pos hε n), smul_eq_mul, mul_one,
    inv_mul_cancel₀ (pow_pos hε n).ne']

/-- The translated, reflected kernel `y ↦ η_ε(x − y)` is supported in `closedBall x ε`. -/
theorem support_scaled_sub_subset (hη : IsStdMollifier η) (hε : 0 < ε) (x : X) :
    support (fun y => scaled η ε (x - y)) ⊆ closedBall x ε := by
  intro y hy
  have := support_scaled_subset hη hε (mem_support.2 (mem_support.1 hy))
  rw [mem_closedBall_zero_iff] at this
  rw [mem_closedBall, dist_comm, dist_eq_norm]; exact this

/-- `∫_s η_ε(x − y) dy = 1` whenever `closedBall x ε ⊆ s`. -/
theorem setIntegral_scaled_sub (hη : IsStdMollifier η) (hε : 0 < ε) {x : X} {s : Set X}
    (hs : closedBall x ε ⊆ s) : ∫ y in s, scaled η ε (x - y) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_),
    integral_sub_left_eq_self (fun z => scaled η ε z) volume x, integral_scaled hη hε]
  by_contra h
  exact hy (hs (support_scaled_sub_subset hη hε x (mem_support.2 h)))

/-- If `closedBall x ε ⊆ s ⊆ U`, the mollification only sees `f` on `s`. -/
theorem mollifyWith_eq_setIntegral (hη : IsStdMollifier η) (hε : 0 < ε) {f : X → ℝ}
    {U s : Set X} {x : X} (hs : closedBall x ε ⊆ s) (hsU : s ⊆ U) :
    mollifyWith η ε f U x = ∫ y in s, scaled η ε (x - y) * f y := by
  have hvan : ∀ y, y ∉ s → scaled η ε (x - y) * f y = 0 := by
    intro y hy
    have : scaled η ε (x - y) = 0 := by
      by_contra h
      exact hy (hs (support_scaled_sub_subset hη hε x (mem_support.2 h)))
    rw [this, zero_mul]
  unfold mollifyWith
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hvan,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => hvan y (fun h => hy (hsU h)))]

/-- If `closedBall x ε ⊆ K ⊆ U`, `f^ε(x) = ∫ η_ε(x − y) (1_K f)(y) dy`. -/
theorem mollifyWith_eq_integral_indicator (hη : IsStdMollifier η) (hε : 0 < ε) {f : X → ℝ}
    {U K : Set X} (hK : MeasurableSet K) {x : X} (hs : closedBall x ε ⊆ K) (hKU : K ⊆ U) :
    mollifyWith η ε f U x = ∫ y, scaled η ε (x - y) * K.indicator f y := by
  rw [mollifyWith_eq_setIntegral hη hε hs hKU, ← integral_indicator hK]
  congr 1; ext y
  by_cases hy : y ∈ K <;> simp [indicator, hy]

/-- Integrability of `y ↦ η_ε(x − y) g(y)` on a set where `g` is integrable. -/
theorem integrableOn_scaled_sub_mul (hη : IsStdMollifier η) (hε : 0 < ε) {g : (Fin n → ℝ) → ℝ}
    {s : Set (Fin n → ℝ)} (hg : IntegrableOn g s) (x : Fin n → ℝ) :
    IntegrableOn (fun y => scaled η ε (x - y) * g y) s := by
  obtain ⟨M, hM⟩ := hη.exists_bound
  refine Integrable.bdd_mul (c := M / ε ^ n) hg ?_ (Eventually.of_forall fun y => ?_)
  · exact ((continuous_scaled hη).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact abs_scaled_le hε hM _

theorem integrableOn_scaled_sub_mul_const (hη : IsStdMollifier η) (x : Fin n → ℝ) (ε : ℝ)
    (C : ℝ) :
    IntegrableOn (fun y => scaled η ε (x - y) * C) (closedBall x ε) :=
  (((continuous_scaled hη).comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)).mul_const C

/-- `f^ε(x) − f(x) = ∫_{closedBall x ε} η_ε(x − y) (f(y) − f(x)) dy` when `closedBall x ε ⊆ U`. -/
theorem mollifyWith_sub_eq (hη : IsStdMollifier η) (hε : 0 < ε) {f : (Fin n → ℝ) → ℝ}
    {U : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : closedBall x ε ⊆ U)
    (hf : IntegrableOn f (closedBall x ε)) :
    mollifyWith η ε f U x - f x = ∫ y in closedBall x ε, scaled η ε (x - y) * (f y - f x) := by
  rw [mollifyWith_eq_setIntegral hη hε subset_rfl hx]
  have h1 : IntegrableOn (fun y => scaled η ε (x - y) * f y) (closedBall x ε) :=
    integrableOn_scaled_sub_mul hη hε hf x
  have h2 : IntegrableOn (fun y => scaled η ε (x - y) * f x) (closedBall x ε) :=
    integrableOn_scaled_sub_mul_const hη x ε (f x)
  simp_rw [mul_sub]
  rw [integral_sub h1 h2, integral_mul_const,
    setIntegral_scaled_sub hη hε (subset_refl (closedBall x ε)), one_mul]

/-- **Basic mollification estimate**: if `|f(y) − f(x)| ≤ C` on `closedBall x ε ⊆ U`, then
`|f^ε(x) − f(x)| ≤ C`. -/
theorem abs_mollifyWith_sub_le (hη : IsStdMollifier η) (hε : 0 < ε) {f : (Fin n → ℝ) → ℝ}
    {U : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : closedBall x ε ⊆ U)
    (hf : IntegrableOn f (closedBall x ε)) {C : ℝ}
    (hC : ∀ y ∈ closedBall x ε, |f y - f x| ≤ C) :
    |mollifyWith η ε f U x - f x| ≤ C := by
  rw [mollifyWith_sub_eq hη hε hx hf]
  have hint : IntegrableOn (fun y => scaled η ε (x - y) * C) (closedBall x ε) :=
    integrableOn_scaled_sub_mul_const hη x ε C
  have hle : ∀ᵐ y ∂(volume.restrict (closedBall x ε)),
      ‖scaled η ε (x - y) * (f y - f x)‖ ≤ scaled η ε (x - y) * C := by
    rw [ae_restrict_iff' measurableSet_closedBall]
    refine Eventually.of_forall fun y hy => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaled_nonneg hη hε _)]
    exact mul_le_mul_of_nonneg_left (hC y hy) (scaled_nonneg hη hε _)
  have := norm_integral_le_of_norm_le hint hle
  rwa [Real.norm_eq_abs, integral_mul_const,
    setIntegral_scaled_sub hη hε (subset_refl (closedBall x ε)), one_mul] at this

/-- An a.e. statement on an open set `U` may be verified on the countable family of balls
`ball q r` (`q` in a countable dense set, `r = 1/(m+1)`) with `closedBall q (2r) ⊆ U`. -/
theorem ae_of_forall_ball {U : Set (Fin n → ℝ)} (hU : IsOpen U) {P : (Fin n → ℝ) → Prop}
    (h : ∀ (q : Fin n → ℝ) (r : ℝ), 0 < r → closedBall q (2 * r) ⊆ U →
      ∀ᵐ x, x ∈ ball q r → P x) :
    ∀ᵐ x, x ∈ U → P x := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Fin n → ℝ)
  have key : ∀ᵐ x, ∀ q ∈ D, ∀ m : ℕ, (x ∈ ball q (1 / ((m : ℝ) + 1)) ∧
      closedBall q (2 * (1 / ((m : ℝ) + 1))) ⊆ U) → P x := by
    rw [ae_ball_iff hDc]
    intro q _
    rw [ae_all_iff]
    intro m
    by_cases hqm : closedBall q (2 * (1 / ((m : ℝ) + 1))) ⊆ U
    · filter_upwards [h q _ (by positivity) hqm] with x hx hx'
      exact hx hx'.1
    · exact Eventually.of_forall fun x hx => absurd hx.2 hqm
  filter_upwards [key] with x hx hxU
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ρ / 3 by positivity)
  obtain ⟨q, hqD, hqx⟩ := hDd.exists_dist_lt x (show 0 < 1 / ((m : ℝ) + 1) by positivity)
  refine hx q hqD m ⟨mem_ball.2 hqx, fun y hy => hρU ?_⟩
  rw [mem_ball]
  rw [mem_closedBall] at hy
  calc dist y x ≤ dist y q + dist q x := dist_triangle _ _ _
    _ ≤ 2 * (1 / ((m : ℝ) + 1)) + 1 / ((m : ℝ) + 1) := by rw [dist_comm q x]; linarith
    _ < ρ := by linarith

theorem ae_restrict_of_forall_ball {U : Set (Fin n → ℝ)} (hU : IsOpen U) {P : (Fin n → ℝ) → Prop}
    (h : ∀ (q : Fin n → ℝ) (r : ℝ), 0 < r → closedBall q (2 * r) ⊆ U →
      ∀ᵐ x, x ∈ ball q r → P x) :
    ∀ᵐ x ∂(volume.restrict U), P x :=
  (ae_restrict_iff' hU.measurableSet).2 (ae_of_forall_ball hU h)

/-- **Smoothness**: `f^ε ∈ C^∞(U_ε)` for `f ∈ L¹_loc(U)`. -/
theorem contDiffOn_mollifyWith (hη : IsStdMollifier η) {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) → ℝ} (hf : LocallyIntegrableOn f U volume) (hε : 0 < ε) :
    ContDiffOn ℝ ∞ (mollifyWith η ε f U) (innerSet U ε) := by
  intro x₀ hx₀
  obtain ⟨_, hx₀b⟩ := hx₀
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall x₀ ε).exists_cthickening_subset_open hU hx₀b
  rw [cthickening_closedBall hδ.le hε.le] at hδU
  set K := closedBall x₀ (δ + ε) with hK
  have hKint : IntegrableOn f K := hf.integrableOn_compact_subset hδU (isCompact_closedBall _ _)
  have hg : LocallyIntegrable (K.indicator f) volume :=
    (hKint.integrable_indicator measurableSet_closedBall).locallyIntegrable
  have hconv : ContDiff ℝ ∞ (K.indicator f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] scaled η ε) :=
    (hasCompactSupport_scaled hη hε).contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hg (contDiff_scaled hη)
  apply ContDiffAt.contDiffWithinAt
  apply hconv.contDiffAt.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x₀ hδ] with x hx
  have hsub : closedBall x ε ⊆ K := by
    intro y hy
    rw [mem_closedBall] at hy ⊢
    calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle _ _ _
      _ ≤ ε + δ := add_le_add hy (mem_ball.1 hx).le
      _ = δ + ε := add_comm _ _
  rw [mollifyWith_eq_integral_indicator hη hε measurableSet_closedBall hsub hδU, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  congr 1; ext y; ring

/-- Local form of the a.e. convergence: on a ball `ball q r` with `closedBall q (2r) ⊆ U`. -/
theorem ae_tendsto_mollifyWith_ball (hη : IsStdMollifier η) {U : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : LocallyIntegrableOn f U volume) {q : Fin n → ℝ} {r : ℝ}
    (hr : 0 < r) (hqU : closedBall q (2 * r) ⊆ U) :
    ∀ᵐ x, x ∈ ball q r → Tendsto (fun ε => mollifyWith η ε f U x) (𝓝[>] 0) (𝓝 (f x)) := by
  set K := closedBall q (2 * r) with hK
  have hKint : IntegrableOn f K := hf.integrableOn_compact_subset hqU (isCompact_closedBall _ _)
  set g := K.indicator f with hg_def
  have hg : LocallyIntegrable g volume :=
    (hKint.integrable_indicator measurableSet_closedBall).locallyIntegrable
  obtain ⟨M, hM⟩ := hη.exists_bound
  have hV : 0 < volume.real (ball (0 : Fin n → ℝ) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hg] with x hx hxq
  have hsub : ∀ ε, ε ≤ r → closedBall x ε ⊆ K := by
    intro ε hε y hy
    rw [mem_closedBall] at hy ⊢
    calc dist y q ≤ dist y x + dist x q := dist_triangle _ _ _
      _ ≤ ε + r := add_le_add hy (mem_ball.1 hxq).le
      _ ≤ 2 * r := by linarith
  have hxK : x ∈ K := hsub 0 hr.le (mem_closedBall_self le_rfl)
  have hgx : g x = f x := indicator_of_mem hxK f
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < r :=
    eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hr))
  have havg : Tendsto (fun ε => ⨍ y in closedBall x ε, ‖g y - g x‖) (𝓝[>] 0) (𝓝 0) :=
    hx.comp (Besicovitch.tendsto_filterAt volume x)
  have hmain : Tendsto (fun ε => ∫ y, scaled η ε (x - y) • g y) (𝓝[>] 0) (𝓝 (g x)) := by
    refine tendsto_integral_smul_of_tendsto_average_norm_sub
      (M * volume.real (ball (0 : Fin n → ℝ) 1)) havg ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun ε => hg.integrableOn_isCompact (isCompact_closedBall _ _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [integral_sub_left_eq_self (scaled η ε) volume x, integral_scaled hη hε]
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact support_scaled_sub_subset hη hε x
    · filter_upwards [self_mem_nhdsWithin] with ε hε y
      have hε' : (0 : ℝ) < ε := hε
      rw [Measure.addHaar_real_closedBall volume x hε'.le, Module.finrank_fin_fun]
      have hpos : (0 : ℝ) < ε ^ n := pow_pos hε' n
      rw [show M * volume.real (ball (0 : Fin n → ℝ) 1) /
          (ε ^ n * volume.real (ball (0 : Fin n → ℝ) 1)) = M / ε ^ n by
        field_simp]
      exact abs_scaled_le hε' hM _
  rw [hgx] at hmain
  refine hmain.congr' ?_
  filter_upwards [hev] with ε hε
  rw [mollifyWith_eq_integral_indicator hη hε.1 measurableSet_closedBall (hsub ε hε.2.le) hqU]
  simp only [smul_eq_mul, g, K]

/-- **A.e. convergence**: for `f ∈ L¹_loc(U)`, `f^ε(x) → f(x)` as `ε ↓ 0` for a.e. `x ∈ U`. -/
theorem ae_tendsto_mollifyWith (hη : IsStdMollifier η) {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) → ℝ} (hf : LocallyIntegrableOn f U volume) :
    ∀ᵐ x ∂(volume.restrict U),
      Tendsto (fun ε => mollifyWith η ε f U x) (𝓝[>] 0) (𝓝 (f x)) :=
  ae_restrict_of_forall_ball hU fun _ _ hr hqU => ae_tendsto_mollifyWith_ball hη hf hr hqU

/-- **Local uniform convergence**: if `f ∈ C(U)` then `f^ε → f` uniformly on every `V ⋐ U`
(`closure V` compact and contained in `U`). -/
theorem tendstoUniformlyOn_mollifyWith (hη : IsStdMollifier η) {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {f : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f U) {V : Set (Fin n → ℝ)}
    (hV : closure V ⊆ U) (hVc : IsCompact (closure V)) :
    TendstoUniformlyOn (fun ε x => mollifyWith η ε f U x) f (𝓝[>] 0) V := by
  obtain ⟨ρ, hρ, hρU⟩ := hVc.exists_cthickening_subset_open hU hV
  set K := cthickening ρ (closure V) with hK
  have hKc : IsCompact K := hVc.cthickening
  have hfK : UniformContinuousOn f K := hKc.uniformContinuousOn_of_continuous (hf.mono hρU)
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  obtain ⟨s, hs, hsδ⟩ := Metric.uniformContinuousOn_iff.1 hfK (δ / 2) (by positivity)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < min ρ s :=
    eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (lt_min hρ hs)))
  filter_upwards [hev] with ε hε x hxV
  have hεpos : 0 < ε := hε.1
  have hball : closedBall x ε ⊆ K := fun y hy =>
    mem_cthickening_of_dist_le y x ρ _ (subset_closure hxV)
      ((mem_closedBall.1 hy).trans (hε.2.le.trans (min_le_left _ _)))
  have hballU : closedBall x ε ⊆ U := hball.trans hρU
  have hfint : IntegrableOn f (closedBall x ε) :=
    (hf.mono hballU).integrableOn_compact (isCompact_closedBall _ _)
  have hxK : x ∈ K := hball (mem_closedBall_self hεpos.le)
  have hC : ∀ y ∈ closedBall x ε, |f y - f x| ≤ δ / 2 := by
    intro y hy
    have hdy : dist y x < s := lt_of_le_of_lt (mem_closedBall.1 hy) (hε.2.trans_le (min_le_right _ _))
    have := hsδ y (hball hy) x hxK hdy
    rw [Real.dist_eq] at this
    exact this.le
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (abs_mollifyWith_sub_le hη hεpos hballU hfint hC) (by linarith)

end StandardMollifier
