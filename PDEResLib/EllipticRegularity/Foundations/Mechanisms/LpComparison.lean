import Mathlib.MeasureTheory.Covering.DensityTheorem
import PDEResLib.Toolkit.HarmonicAnalysis.Potential.MaximalFunction
import PDEResLib.Toolkit.MeasureTheory.Convolution.KernelYoung
import PDEResLib.Toolkit.MeasureTheory.Integrals.Fatou

/-!
# Integrability by comparison

Let `F ≥ 0` be a function on a metric space with a doubling measure. Suppose that on every ball `B`
the function `F` is at most the sum of a constant, which is bounded by the average of `F` over `2B`,
and of a function whose average over `B` is small compared to the average of `F` over `2B`, up to
averages of a function `G`. Then `F` is as integrable as `G`.

For solutions of elliptic and parabolic equations with continuous coefficients `F` is a power of the
gradient, and the comparison function solves an equation with constant coefficients. The proof is a
stopping-time argument for the averages of `F + L G` and does not use maximal functions.

## Main results

* `lintegral_level_le`: the estimate of the level sets.
* `lintegral_mul_min_rpow_le`: from level sets to powers.
* `exists_lintegral_rpow_le_of_comparison`: the **integrability by comparison**.
* `exists_lintegral_sum_rpow_le_of_comparison`: the form for sums which is used for the gradients of
  solutions of linear equations.

## References

* L. A. Caffarelli, I. Peral, *On `W^{1,p}` estimates for elliptic equations in divergence form*,
  Comm. Pure Appl. Math. 51 (1998), 1–21.
* E. Acerbi, G. Mingione, *Gradient estimates for a class of parabolic systems*, Duke Math. J. 136
  (2007), 285–320.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- A measure for which closed balls have positive finite measure, and which is **doubling** with
the constant `D` at all scales. -/
structure IsDoublingWith (μ : Measure X) (D : ℝ≥0) : Prop where
  /-- Balls have positive measure. -/
  pos : ∀ x r, 0 < r → μ (closedBall x r) ≠ 0
  /-- Balls have finite measure. -/
  ne_top : ∀ x r, μ (closedBall x r) ≠ ∞
  /-- Doubling the radius increases the measure at most by the factor `D`. -/
  two_mul_le : ∀ x r, 0 < r → μ (closedBall x (2 * r)) ≤ D * μ (closedBall x r)

/-- Iterated doubling. -/
theorem IsDoublingWith.pow_mul_le {D : ℝ≥0} (h : IsDoublingWith μ D) (x : X) {r : ℝ} (hr : 0 < r)
    (n : ℕ) : μ (closedBall x (2 ^ n * r)) ≤ D ^ n * μ (closedBall x r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (h.two_mul_le x _ (by positivity)).trans (by gcongr)

/-- Measures which are doubling at all scales are doubling in the sense of Mathlib. -/
theorem IsDoublingWith.isUnifLocDoublingMeasure {D : ℝ≥0} (h : IsDoublingWith μ D) :
    IsUnifLocDoublingMeasure μ :=
  ⟨⟨D, eventually_nhdsWithin_of_forall fun r hr x ↦ h.two_mul_le x r hr⟩⟩

/-- A measure for which closed balls have finite measure is locally finite. -/
theorem IsDoublingWith.isLocallyFiniteMeasure {D : ℝ≥0} (h : IsDoublingWith μ D) :
    IsLocallyFiniteMeasure μ :=
  ⟨fun x ↦ ⟨closedBall x 1, closedBall_mem_nhds x one_pos, (h.ne_top x 1).lt_top⟩⟩

/-- If `a ≤ c + w` and `2 c < a`, then `a ≤ 2 w`. -/
theorem le_two_mul_of_le_add {a c w : ℝ≥0∞} (h : a ≤ c + w) (hc : 2 * c < a) : a ≤ 2 * w := by
  have h1 : c < w := lt_of_not_ge fun h2 ↦
    (h.trans ((add_le_add_right h2 c).trans_eq (two_mul c).symm)).not_gt hc
  exact h.trans ((add_le_add_left h1.le w).trans_eq (two_mul w).symm)

variable [BorelSpace X] [SecondCountableTopology X] {D N : ℝ≥0} {F P : X → ℝ≥0∞}

/-- **The stopping radius.** At almost every point where `P` is larger than `t` there is a ball
whose average is larger than `t`, while the averages over all balls of at least twice its radius are
at most `t`. -/
theorem ae_exists_stopping_radius (hD : IsDoublingWith μ D) (hP : Measurable P) {E₀ E₁ : Set X}
    (hE₁ : MeasurableSet E₁) {ρ : ℝ} (hρ : 0 < ρ) (hsub : ∀ z ∈ E₀, closedBall z ρ ⊆ E₁)
    (hfin : ∫⁻ x in E₁, P x ∂μ ≠ ∞) {t : ℝ≥0∞}
    (hstop : ∀ z ∈ E₀, ∀ r, ρ ≤ r → r ≤ 10 * ρ →
      ∫⁻ x in closedBall z r, P x ∂μ ≤ t * μ (closedBall z r)) :
    ∀ᵐ z ∂μ, z ∈ E₀ → t < P z → ∃ r, 0 < r ∧ r ≤ ρ ∧
      t * μ (closedBall z r) < ∫⁻ x in closedBall z r, P x ∂μ ∧
      ∀ r', 2 * r ≤ r' → r' ≤ 10 * ρ →
        ∫⁻ x in closedBall z r', P x ∂μ ≤ t * μ (closedBall z r') := by
  have := hD.isUnifLocDoublingMeasure
  have := hD.isLocallyFiniteMeasure
  have hfin' : ∫⁻ x, E₁.indicator P x ∂μ ≠ ∞ := by rwa [lintegral_indicator hE₁]
  have hae := (IsUnifLocDoublingMeasure.vitaliFamily μ 1).ae_tendsto_lintegral_div
    (hP.indicator hE₁).aemeasurable hfin'
  filter_upwards [hae] with z hz hzE hzt
  have hzE₁ : z ∈ E₁ := hsub z hzE (mem_closedBall_self hρ.le)
  rw [indicator_of_mem hzE₁] at hz
  have hball : Tendsto (fun r : ℝ ↦ closedBall z r) (𝓝[>] 0)
      ((IsUnifLocDoublingMeasure.vitaliFamily μ 1).filterAt z) :=
    IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt μ (fun _ ↦ z) id tendsto_id
      (eventually_nhdsWithin_of_forall fun r hr ↦ by
        have : (0 : ℝ) < r := hr
        simpa using this.le)
  set Q : Set ℝ := {r | 0 < r ∧ r ≤ ρ ∧ t * μ (closedBall z r) < ∫⁻ x in closedBall z r, P x ∂μ}
    with hQ
  have hne : Q.Nonempty := by
    obtain ⟨r, hr, hr0, hrρ⟩ := (((hz.comp hball).eventually_const_lt hzt).and
      (Ioc_mem_nhdsGT hρ)).exists
    refine ⟨r, hr0, hrρ, ?_⟩
    have h1 : ∫⁻ y in closedBall z r, E₁.indicator P y ∂μ = ∫⁻ y in closedBall z r, P y ∂μ :=
      setLIntegral_congr_fun measurableSet_closedBall fun y hy ↦
        indicator_of_mem (hsub z hzE (closedBall_subset_closedBall hrρ hy)) _
    rw [Function.comp_apply, h1] at hr
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl (hD.pos z r hr0)) (Or.inl (hD.ne_top z r))).1 hr
  have hbdd : BddAbove Q := ⟨ρ, fun r hr ↦ hr.2.1⟩
  have hs : 0 < sSup Q := by
    obtain ⟨r, hr⟩ := hne
    exact hr.1.trans_le (le_csSup hbdd hr)
  obtain ⟨r, hr, hsr⟩ := exists_lt_of_lt_csSup hne (half_lt_self hs)
  refine ⟨r, hr.1, hr.2.1, hr.2.2, fun r' h1 h2 ↦ ?_⟩
  rcases le_total ρ r' with h3 | h3
  · exact hstop z hzE r' h3 h2
  · by_contra h4
    have h5 : r' ∈ Q := ⟨by linarith [hr.1], h3, not_le.1 h4⟩
    linarith [le_csSup hbdd h5]

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- If the average of `P` over `A` is at least `t`, then half of `t μ(A)` comes from the points of
`A` where `P > t/2`. -/
theorem mul_measure_le_two_mul_lintegral (hP : Measurable P) {A : Set X} (hA : MeasurableSet A)
    {t : ℝ≥0∞} (ht : t * μ A ≠ ∞) (h : t * μ A ≤ ∫⁻ x in A, P x ∂μ) :
    t * μ A ≤ 2 * ∫⁻ x in A ∩ {x | t / 2 < P x}, P x ∂μ := by
  have hS : MeasurableSet {x | t / 2 < P x} := measurableSet_lt measurable_const hP
  have h1 : ∫⁻ x in A \ {x | t / 2 < P x}, P x ∂μ ≤ t * μ A / 2 :=
    calc _ ≤ ∫⁻ _ in A \ {x | t / 2 < P x}, t / 2 ∂μ :=
          setLIntegral_mono' (hA.diff hS) fun x hx ↦ not_lt.1 hx.2
      _ ≤ t / 2 * μ A := by
          rw [setLIntegral_const]
          gcongr
          exact sdiff_subset
      _ = _ := by rw [ENNReal.mul_div_right_comm]
  rw [← lintegral_inter_add_sdiff P A hS] at h
  rw [mul_comm 2, ← ENNReal.div_le_iff two_ne_zero ENNReal.ofNat_ne_top, ← ENNReal.sub_half ht]
  exact tsub_le_iff_right.2 (h.trans (by gcongr))

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- If `F ≤ c + W` on `B` and `F > 2 c` on `T`, then `∫_{T ∩ B} F ≤ 2 ∫_B W`. -/
theorem setLIntegral_le_two_mul_of_le_add (hF : Measurable F) {B T : Set X} {W : X → ℝ≥0∞}
    {c : ℝ≥0∞} (h : ∀ᵐ x ∂μ.restrict B, F x ≤ c + W x) (hT : ∀ x ∈ T, 2 * c < F x) :
    ∫⁻ x in T ∩ B, F x ∂μ ≤ 2 * ∫⁻ x in B, W x ∂μ := by
  have hS : MeasurableSet {x | 2 * c < F x} := measurableSet_lt measurable_const hF
  calc ∫⁻ x in T ∩ B, F x ∂μ ≤ ∫⁻ x in {x | 2 * c < F x}, F x ∂μ.restrict B := by
        rw [Measure.restrict_restrict hS]
        exact lintegral_mono_set (inter_subset_inter_left _ hT)
    _ ≤ ∫⁻ x in {x | 2 * c < F x}, 2 * W x ∂μ.restrict B :=
        setLIntegral_mono_ae' hS (h.mono fun x hx ↦ le_two_mul_of_le_add hx)
    _ ≤ _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        exact setLIntegral_le_lintegral _ _

/-- **The estimate of the level sets.** If `F ≤ P` and on every ball `B` the function `F` is at most
`N` times the average of `P` over `2B`, up to a function whose average is at most `η` times the
average of `P` over `2B`, then the integral of `F` over its level sets is bounded by `η` times the
integral of `P` over its level sets. -/
theorem lintegral_level_le (hD : IsDoublingWith μ D) (hN : 1 ≤ N) (hF : Measurable F)
    (hP : Measurable P) (hFP : ∀ x, F x ≤ P x) {E₀ E₁ : Set X} (hE₁ : MeasurableSet E₁) {ρ : ℝ}
    (hρ : 0 < ρ) (hsub : ∀ z ∈ E₀, closedBall z ρ ⊆ E₁) (hfin : ∫⁻ x in E₁, P x ∂μ ≠ ∞)
    {t η : ℝ≥0∞} (ht : t ≠ ∞) (hstop : ∀ z ∈ E₀, ∀ r, ρ ≤ r → r ≤ 10 * ρ →
      ∫⁻ x in closedBall z r, P x ∂μ ≤ t * μ (closedBall z r))
    (hcomp : ∀ z ∈ E₀, ∀ r, 0 < r → r ≤ 5 * ρ → ∃ W : X → ℝ≥0∞,
      (∀ᵐ x ∂μ.restrict (closedBall z r), F x ≤
        N * ((μ (closedBall z (2 * r)))⁻¹ * ∫⁻ y in closedBall z (2 * r), P y ∂μ) + W x) ∧
      ∫⁻ x in closedBall z r, W x ∂μ ≤
        η * ((μ (closedBall z (2 * r)))⁻¹ * ∫⁻ y in closedBall z (2 * r), P y ∂μ) *
          μ (closedBall z r)) :
    ∫⁻ x in E₀ ∩ {x | 2 * (N * t) < F x}, F x ∂μ ≤
      4 * D ^ 3 * η * ∫⁻ x in E₁ ∩ {x | t / 2 < P x}, P x ∂μ := by
  have hNt : t ≤ 2 * (N * t) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast hN.trans (le_mul_of_one_le_left zero_le
      one_le_two))
  set T : Set X := {z | z ∈ E₀ ∧ 2 * (N * t) < F z ∧ ∃ r, 0 < r ∧ r ≤ ρ ∧
      t * μ (closedBall z r) < ∫⁻ x in closedBall z r, P x ∂μ ∧
      ∀ r', 2 * r ≤ r' → r' ≤ 10 * ρ →
        ∫⁻ x in closedBall z r', P x ∂μ ≤ t * μ (closedBall z r')}
  have hET : (E₀ ∩ {x | 2 * (N * t) < F x} : Set X) ≤ᵐ[μ] T := by
    filter_upwards [ae_exists_stopping_radius hD hP hE₁ hρ hsub hfin hstop] with z hz hzE
    exact ⟨hzE.1, hzE.2, hz hzE.1 (hNt.trans_lt (hzE.2.trans_le (hFP z)))⟩
  refine (lintegral_mono_set' hET).trans ?_
  choose! r hr0 hrρ hrt hrs using fun z (hz : z ∈ T) ↦ hz.2.2
  obtain ⟨u, huT, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    T id r ρ hrρ 5 (by norm_num)
  have : Countable u := (hdisj.countable_of_nonempty_interior fun z hz ↦
    ⟨z, ball_subset_interior_closedBall (mem_ball_self (hr0 z (huT hz)))⟩).to_subtype
  have hTu : T ⊆ ⋃ z : u, T ∩ closedBall (z : X) (5 * r z) := fun z hz ↦ by
    obtain ⟨w, hw, hzw⟩ := hcov z hz
    exact mem_iUnion.2 ⟨⟨w, hw⟩, hz, hzw (mem_closedBall_self (hr0 z hz).le)⟩
  -- the estimate on one ball
  have hone (z) (hz : z ∈ u) : ∫⁻ x in T ∩ closedBall z (5 * r z), F x ∂μ ≤
      4 * D ^ 3 * η * ∫⁻ x in closedBall z (r z) ∩ {x | t / 2 < P x}, P x ∂μ := by
    have hzT := huT hz
    have h0 := hr0 z hzT
    have h1 := hrρ z hzT
    obtain ⟨W, hW1, hW2⟩ := hcomp z hzT.1 (5 * r z) (by positivity) (by linarith)
    have hat : (μ (closedBall z (2 * (5 * r z))))⁻¹ *
        ∫⁻ y in closedBall z (2 * (5 * r z)), P y ∂μ ≤ t := by
      rw [← ENNReal.div_eq_inv_mul]
      exact ENNReal.div_le_of_le_mul (hrs z hzT _ (by linarith) (by linarith))
    have h4 : μ (closedBall z (5 * r z)) ≤ D ^ 3 * μ (closedBall z (r z)) :=
      (measure_mono (closedBall_subset_closedBall (by linarith))).trans (hD.pow_mul_le z h0 3)
    calc ∫⁻ x in T ∩ closedBall z (5 * r z), F x ∂μ
        ≤ 2 * (η * t * (D ^ 3 * μ (closedBall z (r z)))) :=
          (setLIntegral_le_two_mul_of_le_add (c := N * t) hF (hW1.mono fun x hx ↦ hx.trans
            (by gcongr)) fun x (hx : x ∈ T) ↦ hx.2.1).trans
              (by gcongr; exact hW2.trans (by gcongr))
      _ = 2 * η * D ^ 3 * (t * μ (closedBall z (r z))) := by ring
      _ ≤ 2 * η * D ^ 3 * (2 * ∫⁻ x in closedBall z (r z) ∩ {x | t / 2 < P x}, P x ∂μ) := by
          gcongr 2 * η * D ^ 3 * ?_
          exact mul_measure_le_two_mul_lintegral hP measurableSet_closedBall
            (ENNReal.mul_ne_top ht (hD.ne_top _ _)) (hrt z hzT).le
      _ = _ := by ring
  calc ∫⁻ x in T, F x ∂μ ≤ ∑' z : u, ∫⁻ x in T ∩ closedBall (z : X) (5 * r z), F x ∂μ :=
        (lintegral_mono_set hTu).trans (lintegral_iUnion_le _ _)
    _ ≤ ∑' z : u, 4 * D ^ 3 * η * ∫⁻ x in closedBall (z : X) (r z) ∩ {x | t / 2 < P x}, P x ∂μ :=
        tsum_le_tsum fun z ↦ hone z z.2
    _ = 4 * D ^ 3 * η * ∫⁻ x in ⋃ z : u, closedBall (z : X) (r z) ∩ {x | t / 2 < P x}, P x ∂μ := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion (fun z ↦ measurableSet_closedBall.inter
          (measurableSet_lt measurable_const hP)) fun z w hzw ↦ ?_]
        exact (hdisj z.2 w.2 fun h ↦ hzw (Subtype.ext h)).mono inter_subset_left inter_subset_left
    _ ≤ _ := by
        gcongr
        refine iUnion_subset fun z ↦ inter_subset_inter_left _ ?_
        exact (closedBall_subset_closedBall (hrρ z (huT z.2))).trans (hsub z (huT z.2).1)

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- **From level sets to powers.** -/
theorem lintegral_mul_min_rpow_le {ν₀ ν₁ : Measure X} [SFinite ν₀] [SFinite ν₁] (hF : Measurable F)
    (hP : Measurable P) {σ : ℝ} (hσ : 0 < σ) {a c I₀ : ℝ≥0∞} {t₁ : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t → ∫⁻ x in {x | a * ENNReal.ofReal t < F x}, F x ∂ν₀ ≤
      c * ∫⁻ x in {x | ENNReal.ofReal t / 2 < P x}, P x ∂ν₁ +
        if ENNReal.ofReal t < t₁ then I₀ else 0) (ha : a ≠ 0) (ha' : a ≠ ∞) (hc : c ≠ ∞)
    (k : ℝ≥0∞) : ∫⁻ x, F x * min (F x / a) k ^ σ ∂ν₀ ≤
      c * ∫⁻ x, P x * min (2 * P x) k ^ σ ∂ν₁ + t₁ ^ σ * I₀ := by
  -- integration over the levels, for the measure with the density `f`
  have key (ν : Measure X) [SFinite ν] {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
      ∫⁻ x, f x * min (g x) k ^ σ ∂ν = ∫⁻ t in Ioi (0 : ℝ),
        (∫⁻ x in {x | ENNReal.ofReal t < min (g x) k}, f x ∂ν) *
          ENNReal.ofReal (σ * t ^ (σ - 1)) := by
    have hm : Measurable fun x ↦ min (g x) k := hg.min measurable_const
    refine (lintegral_withDensity_eq_lintegral_mul ν hf (hm.pow_const σ)).symm.trans ?_
    rw [PDEResLib.lintegral_rpow_eq_lintegral_meas_lt hm.aemeasurable hσ]
    simp only [withDensity_apply _ (measurableSet_lt measurable_const hm)]
  have hm1 : Measurable ({t : ℝ | ENNReal.ofReal t < t₁}.indicator
      fun t ↦ ENNReal.ofReal (σ * t ^ (σ - 1))) := Measurable.indicator (by fun_prop)
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  rw [key ν₀ hF (hF.div_const a), key ν₁ hP (hP.const_mul 2),
    ← PDEResLib.lintegral_Ioi_indicator_rpow t₁ hσ, ← lintegral_mul_const _ hm1,
    ← lintegral_const_mul' _ _ hc, ← lintegral_add_right _ (hm1.mul_const _)]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
  by_cases htk : ENNReal.ofReal t < k
  · have h2 (x) : ENNReal.ofReal t < 2 * P x ↔ ENNReal.ofReal t / 2 < P x := by
      rw [ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
    simp only [lt_min_iff, htk, and_true, h2, ENNReal.lt_div_iff_mul_lt (Or.inl ha) (Or.inl ha'),
      mul_comm _ a]
    refine (mul_le_mul_left (h t ht) _).trans ?_
    rw [add_mul, mul_assoc]
    split_ifs with h3 <;> simp [h3, mul_comm]
  · simp [lt_min_iff, htk]

/-- **Absorption along a sequence.** If `φ n ≤ θ φ (n + 1) + A qⁿ + B` for a bounded sequence, where
`θ` and `θ q` are at most `1/2`, then `φ 0 ≤ 2 A + 2 B`. -/
theorem le_of_geometric_absorption {φ : ℕ → ℝ≥0∞} {θ q A B Φ : ℝ≥0∞} (hθ : θ ≤ 1 / 2)
    (hθq : θ * q ≤ 1 / 2) (hΦ : Φ ≠ ∞) (hφ : ∀ n, φ n ≤ Φ)
    (h : ∀ n, φ n ≤ θ * φ (n + 1) + A * q ^ n + B) : φ 0 ≤ 2 * A + 2 * B := by
  have hhalf (x : ℝ≥0∞) : 1 / 2 * (2 * x) = x := by
    rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have key (n m) : φ m ≤ 2 * (A * q ^ m) + 2 * B + (1 / 2) ^ n * Φ := by
    induction n generalizing m with
    | zero => exact (hφ m).trans (by simp)
    | succ n ih =>
      calc φ m ≤ θ * (2 * (A * q ^ (m + 1)) + 2 * B + (1 / 2) ^ n * Φ) + A * q ^ m + B :=
            (h m).trans (by gcongr; exact ih (m + 1))
        _ = θ * q * (2 * (A * q ^ m)) + θ * (2 * B) + θ * ((1 / 2) ^ n * Φ) + A * q ^ m + B := by
            ring
        _ ≤ 1 / 2 * (2 * (A * q ^ m)) + 1 / 2 * (2 * B) + 1 / 2 * ((1 / 2) ^ n * Φ) + A * q ^ m +
              B := by gcongr
        _ = _ := by rw [hhalf, hhalf]; ring
  have hlim := (tendsto_const_nhds (x := 2 * A + 2 * B)).add (ENNReal.Tendsto.mul_const
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by simp)) (Or.inr hΦ))
  simpa using ge_of_tendsto' hlim fun n ↦ by simpa using key n 0

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- **Jensen's inequality** for powers of averages. -/
theorem measure_mul_average_rpow_le {B : Set X} (h0 : μ B ≠ 0) (ht : μ B ≠ ∞) {G : X → ℝ≥0∞}
    (hG : Measurable G) {s : ℝ} (hs : 1 < s) :
    μ B * ((μ B)⁻¹ * ∫⁻ x in B, G x ∂μ) ^ s ≤ ∫⁻ x in B, G x ^ s ∂μ := by
  have h := PDEResLib.lintegral_rpow_le_measure_univ_rpow_mul (ν := (μ B)⁻¹ • μ.restrict B)
    hG.aemeasurable hs.le
  simp only [lintegral_smul_measure, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 ht, ENNReal.one_rpow, one_mul] at h
  calc _ ≤ μ B * ((μ B)⁻¹ * ∫⁻ x in B, G x ^ s ∂μ) := by gcongr
    _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]

/-- The pointwise bound of the truncated powers of a sum. -/
theorem add_mul_min_rpow_le {σ : ℝ} (hσ : 0 < σ) (f g k : ℝ≥0∞) :
    (f + g) * min (2 * (f + g)) k ^ σ ≤
      2 * 4 ^ σ * (f * min f k ^ σ) + 2 * 4 ^ σ * g ^ (1 + σ) := by
  set m := max f g with hm
  have h1 : f + g ≤ 2 * m := by
    rw [two_mul]
    exact add_le_add (le_max_left f g) (le_max_right f g)
  have h2 : min (2 * (f + g)) k ≤ 4 * min m k := by
    rw [mul_min]
    exact min_le_min ((mul_le_mul_right h1 2).trans_eq (by rw [← mul_assoc]; norm_num))
      (le_mul_of_one_le_left zero_le (by norm_num))
  calc (f + g) * min (2 * (f + g)) k ^ σ ≤ 2 * m * (4 * min m k) ^ σ := by gcongr
    _ = 2 * 4 ^ σ * (m * min m k ^ σ) := by rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le]; ring
    _ ≤ _ := by
      rw [← mul_add]
      gcongr
      rcases le_total g f with h | h
      · rw [hm, max_eq_left h]
        exact le_self_add
      · rw [hm, max_eq_right h, ENNReal.rpow_add_of_nonneg _ _ zero_le_one hσ.le,
          ENNReal.rpow_one]
        exact le_add_of_le_right (by gcongr; exact min_le_left _ _)

/-- One step of the proof of the integrability by comparison: the truncated powers of `F` on a set
are bounded by those on a larger set with a small factor. -/
theorem lintegral_truncated_step (hD : IsDoublingWith μ D) (hN : 1 ≤ N) (hF : Measurable F)
    {G : X → ℝ≥0∞} (hG : Measurable G) {E₀ E₁ : Set X} (hE₁ : MeasurableSet E₁)
    {ρ : ℝ} (hρ : 0 < ρ) (hsub : ∀ z ∈ E₀, closedBall z ρ ⊆ E₁)
    (hfin : ∫⁻ x in E₁, (F x + G x) ∂μ ≠ ∞) {t₁ : ℝ≥0∞} {ε : ℝ≥0}
    (hstop : ∀ z ∈ E₀, ∀ r, ρ ≤ r → r ≤ 10 * ρ →
      ∫⁻ x in closedBall z r, (F x + G x) ∂μ ≤ t₁ * μ (closedBall z r))
    (hcomp : ∀ z ∈ E₀, ∀ r, 0 < r → r ≤ 5 * ρ → ∃ W : X → ℝ≥0∞,
      (∀ᵐ x ∂μ.restrict (closedBall z r), F x ≤ N * ((μ (closedBall z (2 * r)))⁻¹ *
        ∫⁻ y in closedBall z (2 * r), (F y + G y) ∂μ) + W x) ∧
      ∫⁻ x in closedBall z r, W x ∂μ ≤ ε * ((μ (closedBall z (2 * r)))⁻¹ *
        ∫⁻ y in closedBall z (2 * r), (F y + G y) ∂μ) * μ (closedBall z r))
    {σ : ℝ} (hσ : 0 < σ) (k : ℝ≥0∞) :
    ∫⁻ x in E₀, F x * min (F x) k ^ σ ∂μ ≤
      (2 * N) ^ σ * (4 * D ^ 3 * ε) * (2 * 4 ^ σ) * ∫⁻ x in E₁, F x * min (F x) k ^ σ ∂μ +
        (2 * N) ^ σ * (t₁ ^ σ * ∫⁻ x in E₀, F x ∂μ) +
        (2 * N) ^ σ * (4 * D ^ 3 * ε) * (2 * 4 ^ σ) * ∫⁻ x in E₁, G x ^ (1 + σ) ∂μ := by
  have := hD.isLocallyFiniteMeasure
  have hN' : (1 : ℝ≥0∞) ≤ N := by exact_mod_cast hN
  have ha1 : (1 : ℝ≥0∞) ≤ 2 * N := hN'.trans (by rw [two_mul]; exact le_self_add)
  have ha0 : (2 * N : ℝ≥0∞) ≠ 0 := (one_pos.trans_le ha1).ne'
  have hat : (2 * N : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top
  have hP : Measurable fun x ↦ F x + G x := hF.add hG
  have hlev : ∀ t : ℝ, 0 < t → ∫⁻ x in {x | 2 * N * ENNReal.ofReal t < F x}, F x ∂μ.restrict E₀ ≤
      4 * D ^ 3 * ε * ∫⁻ x in {x | ENNReal.ofReal t / 2 < F x + G x}, (F x + G x) ∂μ.restrict E₁ +
        if ENNReal.ofReal t < t₁ then ∫⁻ x in E₀, F x ∂μ else 0 := by
    intro t ht
    by_cases h : ENNReal.ofReal t < t₁
    · rw [ite_eq_left h]
      exact le_add_of_le_right (setLIntegral_le_lintegral _ _)
    · rw [ite_eq_right h, add_zero,
        Measure.restrict_restrict (measurableSet_lt measurable_const hF),
        Measure.restrict_restrict (measurableSet_lt measurable_const hP), inter_comm _ E₀,
        inter_comm _ E₁]
      have h1 := lintegral_level_le (t := ENNReal.ofReal t) (η := ε) hD hN hF hP
        (fun x ↦ le_self_add) hE₁ hρ hsub hfin ENNReal.ofReal_ne_top
        (fun z hz r h2 h3 ↦ (hstop z hz r h2 h3).trans (by gcongr; exact not_lt.1 h)) hcomp
      simpa only [mul_assoc] using h1
  have h1 := lintegral_mul_min_rpow_le (ν₀ := μ.restrict E₀) (ν₁ := μ.restrict E₁) hF hP hσ hlev
    ha0 hat (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)) ENNReal.coe_ne_top) k
  have h2 : ∫⁻ x in E₀, F x * min (F x) k ^ σ ∂μ ≤
      (2 * N) ^ σ * ∫⁻ x in E₀, F x * min (F x / (2 * N)) k ^ σ ∂μ := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hσ.le hat)]
    refine lintegral_mono fun x ↦ ?_
    have h3 : min (F x) k ≤ 2 * N * min (F x / (2 * N)) k := by
      rw [mul_min, ENNReal.mul_div_cancel ha0 hat]
      exact min_le_min le_rfl (le_mul_of_one_le_left zero_le ha1)
    calc F x * min (F x) k ^ σ ≤ F x * (2 * N * min (F x / (2 * N)) k) ^ σ := by gcongr
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le]; ring
  have hmin : Measurable fun x ↦ F x * min (F x) k ^ σ :=
    hF.mul ((hF.min measurable_const).pow_const σ)
  have h4 : ∫⁻ x in E₁, (F x + G x) * min (2 * (F x + G x)) k ^ σ ∂μ ≤
      2 * 4 ^ σ * ∫⁻ x in E₁, F x * min (F x) k ^ σ ∂μ +
        2 * 4 ^ σ * ∫⁻ x in E₁, G x ^ (1 + σ) ∂μ := by
    rw [← lintegral_const_mul _ hmin, ← lintegral_const_mul _ (hG.pow_const _),
      ← lintegral_add_left (hmin.const_mul _)]
    exact lintegral_mono fun x ↦ add_mul_min_rpow_le hσ _ _ _
  refine (h2.trans (mul_le_mul_right h1 _)).trans ?_
  refine (mul_le_mul_right (add_le_add (mul_le_mul_right h4 _) le_rfl) _).trans (le_of_eq ?_)
  ring

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Bounds of the truncated powers bound the powers. -/
theorem lintegral_rpow_le_of_truncated (hF : Measurable F) {E : Set X}
    (hfin : ∫⁻ x in E, F x ∂μ ≠ ∞) {σ : ℝ} (hσ : 0 < σ) {M : ℝ≥0∞}
    (h : ∀ k : ℕ, ∫⁻ x in E, F x * min (F x) k ^ σ ∂μ ≤ M) :
    ∫⁻ x in E, F x ^ (1 + σ) ∂μ ≤ M := by
  refine PDEResLib.lintegral_le_of_tendsto (l := atTop)
    (fun k : ℕ ↦ (hF.mul ((hF.min measurable_const).pow_const σ)).aemeasurable) ?_ (.of_forall h)
  filter_upwards [ae_lt_top hF hfin] with x hx
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hx.ne
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono fun l hl ↦ ?_)
  change F x ^ (1 + σ) = F x * min (F x) l ^ σ
  rw [min_eq_left (hk.le.trans (by exact_mod_cast hl)),
    ENNReal.rpow_add_of_nonneg _ _ zero_le_one hσ.le, ENNReal.rpow_one]

omit [BorelSpace X] [SecondCountableTopology X] in
/-- For nested balls `B_r(z) ⊆ B ⊆ B_{2^n r}(z)`, the average of `P` over `B_r(z)` is at most `D^n`
times its average over `B`. -/
theorem IsDoublingWith.lintegral_closedBall_le (hD : IsDoublingWith μ D) {B : Set X} {z : X} {r : ℝ}
    (hr : 0 < r) {n : ℕ} (h₁ : closedBall z r ⊆ B) (h₂ : B ⊆ closedBall z (2 ^ n * r)) :
    ∫⁻ x in closedBall z r, P x ∂μ ≤
      D ^ n * ((μ B)⁻¹ * ∫⁻ x in B, P x ∂μ) * μ (closedBall z r) := by
  have hB0 : μ B ≠ 0 := fun h ↦ hD.pos z r hr (measure_mono_null h₁ h)
  have hBt : μ B ≠ ∞ := measure_ne_top_of_subset h₂ (hD.ne_top _ _)
  calc _ ≤ (μ B)⁻¹ * μ B * ∫⁻ x in B, P x ∂μ := by
        rw [ENNReal.inv_mul_cancel hB0 hBt, one_mul]
        exact lintegral_mono_set h₁
    _ ≤ (μ B)⁻¹ * (D ^ n * μ (closedBall z r)) * ∫⁻ x in B, P x ∂μ := by
        gcongr
        exact (measure_mono h₂).trans (hD.pow_mul_le z hr n)
    _ = _ := by ring

/-- **Integrability by comparison**, with explicit smallness conditions. -/
theorem lintegral_rpow_le_of_small (hD : IsDoublingWith μ D) (hN : 1 ≤ N) (hF : Measurable F)
    {G : X → ℝ≥0∞} (hG : Measurable G) {x₀ : X} {R : ℝ} (hR : 0 < R)
    (hfin : ∫⁻ x in closedBall x₀ (2 * R), (F x + G x) ∂μ ≠ ∞) {ε : ℝ≥0} {σ : ℝ} (hσ : 0 < σ)
    (hcomp : ∀ z r, 0 < r → closedBall z (2 * r) ⊆ closedBall x₀ (2 * R) → ∃ W : X → ℝ≥0∞,
      (∀ᵐ x ∂μ.restrict (closedBall z r), F x ≤ N * ((μ (closedBall z (2 * r)))⁻¹ *
        ∫⁻ y in closedBall z (2 * r), (F y + G y) ∂μ) + W x) ∧
      ∫⁻ x in closedBall z r, W x ∂μ ≤ ε * ((μ (closedBall z (2 * r)))⁻¹ *
        ∫⁻ y in closedBall z (2 * r), (F y + G y) ∂μ) * μ (closedBall z r))
    {θ : ℝ≥0∞} (hθε : (2 * N) ^ σ * (4 * D ^ 3 * ε) * (2 * 4 ^ σ) ≤ θ) (hθ : θ ≤ 1 / 2)
    (hθD : θ * (D : ℝ≥0∞) ^ σ ≤ 1 / 2) :
    ∫⁻ x in closedBall x₀ R, F x ^ (1 + σ) ∂μ ≤
      2 * ((2 * N) ^ σ * ((D ^ 8 * ((μ (closedBall x₀ (2 * R)))⁻¹ *
        ∫⁻ x in closedBall x₀ (2 * R), (F x + G x) ∂μ)) ^ σ *
          ∫⁻ x in closedBall x₀ (2 * R), F x ∂μ)) +
        2 * (θ * ∫⁻ x in closedBall x₀ (2 * R), G x ^ (1 + σ) ∂μ) := by
  set B := closedBall x₀ (2 * R) with hB
  set a := (μ B)⁻¹ * ∫⁻ x in B, (F x + G x) ∂μ
  have hFfin : ∫⁻ x in B, F x ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top hfin (lintegral_mono fun x ↦ le_self_add)
  set δ : ℕ → ℝ := fun i ↦ (1 / 2) ^ i * R with hδ
  have hδ0 (i) : 0 < δ i := by positivity
  have hδs (i) : δ (i + 1) = δ i / 2 := by simp only [hδ, pow_succ]; ring
  set E : ℕ → Set X := fun i ↦ closedBall x₀ (2 * R - δ i) with hE
  have hEB (i) : E i ⊆ B := closedBall_subset_closedBall (by linarith [hδ0 i])
  have hin (i) (z) (hz : z ∈ E i) (r) (hr : r ≤ δ i) : closedBall z r ⊆ B :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hz])
  rw [show closedBall x₀ R = E 0 by simp only [hE, hδ, pow_zero, one_mul]; congr 1; ring]
  refine lintegral_rpow_le_of_truncated hF
    (ne_top_of_le_ne_top hFfin (lintegral_mono_set (hEB 0))) hσ fun k ↦ ?_
  have hkt : (k : ℝ≥0∞) ^ σ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hσ.le (ENNReal.natCast_ne_top k)
  refine le_of_geometric_absorption (φ := fun i ↦ ∫⁻ x in E i, F x * min (F x) k ^ σ ∂μ)
    (Φ := (∫⁻ x in B, F x ∂μ) * (k : ℝ≥0∞) ^ σ) hθ hθD (ENNReal.mul_ne_top hFfin hkt)
    (fun i ↦ ?_) fun i ↦ ?_
  · rw [← lintegral_mul_const' _ _ hkt]
    exact (lintegral_mono_set (hEB i)).trans (lintegral_mono fun x ↦ by
      dsimp only
      gcongr
      exact min_le_right _ _)
  have h0 := hδ0 i
  refine (lintegral_truncated_step (E₀ := E i) (E₁ := E (i + 1)) (ρ := δ i / 64)
    (t₁ := D ^ (i + 8) * a) (ε := ε) hD hN hF hG measurableSet_closedBall (by positivity)
    (fun z hz ↦ closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hz, hδs i]))
    (ne_top_of_le_ne_top hfin (lintegral_mono_set (hEB (i + 1)))) (fun z hz r hr1 hr2 ↦ ?_)
    (fun z hz r hr1 hr2 ↦ hcomp z r hr1 (hin i z hz _ (by linarith))) hσ k).trans ?_
  · refine hD.lintegral_closedBall_le (by linarith) (hin i z hz r (by linarith))
      (closedBall_subset_closedBall' ?_)
    have h5 : 4 * R ≤ 2 ^ (i + 8) * r := by
      calc 4 * R = 2 ^ (i + 8) * (δ i / 64) := by
            simp only [hδ, one_div, inv_pow, pow_add]
            field_simp
            norm_num
        _ ≤ _ := by gcongr
    linarith [mem_closedBall'.1 hz]
  · have h1 : ((D : ℝ≥0∞) ^ (i + 8) * a) ^ σ = (D ^ 8 * a) ^ σ * ((D : ℝ≥0∞) ^ σ) ^ i := by
      rw [pow_add, mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hσ.le, mul_comm,
        ← ENNReal.rpow_natCast (_ ^ σ), ← ENNReal.rpow_natCast _ i, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, mul_comm (i : ℝ)]
    rw [h1]
    refine add_le_add (add_le_add (by gcongr) ?_) (by gcongr; exact hEB (i + 1))
    calc _ ≤ (2 * N : ℝ≥0∞) ^ σ * ((D ^ 8 * a) ^ σ * ((D : ℝ≥0∞) ^ σ) ^ i * ∫⁻ x in B, F x ∂μ) := by
          gcongr
          exact hEB i
      _ = _ := by ring

/-- `(E (f + g))^σ f m ≤ E^σ 2^σ (m f^{1+σ} + m g^{1+σ})`. -/
private theorem rpow_mul_mul_le {σ : ℝ} (hσ : 0 < σ) (E f g m : ℝ≥0∞) :
    (E * (f + g)) ^ σ * (f * m) ≤ E ^ σ * 2 ^ σ * (m * f ^ (1 + σ) + m * g ^ (1 + σ)) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow f g (by linarith : 1 ≤ 1 + σ)
  rw [add_sub_cancel_left] at h
  calc (E * (f + g)) ^ σ * (f * m) ≤ (E * (f + g)) ^ σ * ((f + g) * m) := by
        gcongr
        exact le_self_add
    _ = E ^ σ * (f + g) ^ (1 + σ) * m := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le, ENNReal.rpow_add_of_nonneg _ _ zero_le_one hσ.le,
          ENNReal.rpow_one]
        ring
    _ ≤ E ^ σ * (2 ^ σ * (f ^ (1 + σ) + g ^ (1 + σ))) * m := by gcongr
    _ = _ := by ring

/-- For constants `c` and `E` there is `ε > 0` with `c ε ≤ 1/2` and `c ε E ≤ 1/2`. -/
private theorem exists_pos_mul_le_half (c E : ℝ≥0) : ∃ ε : ℝ≥0, 0 < ε ∧
    ((c * ε : ℝ≥0) : ℝ≥0∞) ≤ 1 / 2 ∧ ((c * ε : ℝ≥0) : ℝ≥0∞) * E ≤ 1 / 2 := by
  set ε : ℝ≥0 := (2 * (c + 1) * (1 + E))⁻¹ with hε
  have h : c * ε * (1 + E) ≤ 1 / 2 := by
    calc c * ε * (1 + E) ≤ (c + 1) * ε * (1 + E) := by gcongr; exact le_self_add
      _ = _ := by rw [hε]; field_simp
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by simp
  refine ⟨ε, by positivity, ?_⟩
  rw [← hhalf, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ENNReal.coe_le_coe]
  exact ⟨(le_mul_of_one_le_right zero_le le_self_add).trans h,
    (mul_le_mul_right le_add_self _).trans h⟩

/-- The case of `exists_lintegral_rpow_le_of_comparison` where the averages of `F` and of `G` both
have the small factor `ε`. -/
private theorem exists_lintegral_rpow_le_of_small (D : ℝ≥0) {N : ℝ≥0} (hN : 1 ≤ N) {σ : ℝ}
    (hσ : 0 < σ) :
    ∃ ε C : ℝ≥0, 0 < ε ∧ ∀ {X : Type*} [PseudoMetricSpace X]
      [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {μ : Measure X}
      (F G : X → ℝ≥0∞) (x₀ : X) (R : ℝ), IsDoublingWith μ D → Measurable F → Measurable G →
      0 < R → ∫⁻ x in closedBall x₀ (2 * R), F x ∂μ ≠ ∞ →
      (∀ z r, 0 < r → closedBall z (2 * r) ⊆ closedBall x₀ (2 * R) → ∃ W : X → ℝ≥0∞,
        (∀ᵐ x ∂μ.restrict (closedBall z r), F x ≤ N * ((μ (closedBall z (2 * r)))⁻¹ *
          ∫⁻ y in closedBall z (2 * r), (F y + G y) ∂μ) + W x) ∧
        ∫⁻ x in closedBall z r, W x ∂μ ≤ ε * ((μ (closedBall z (2 * r)))⁻¹ *
          ∫⁻ y in closedBall z (2 * r), (F y + G y) ∂μ) * μ (closedBall z r)) →
      ∫⁻ x in closedBall x₀ R, F x ^ (1 + σ) ∂μ ≤ C * (μ (closedBall x₀ (2 * R)) *
        ((μ (closedBall x₀ (2 * R)))⁻¹ * ∫⁻ x in closedBall x₀ (2 * R), F x ∂μ) ^ (1 + σ)) +
          (C + 1) * ∫⁻ x in closedBall x₀ (2 * R), G x ^ (1 + σ) ∂μ := by
  set c : ℝ≥0 := (2 * N) ^ σ * (4 * D ^ 3) * (2 * 4 ^ σ) with hc
  obtain ⟨ε, hε, hθ, hθD⟩ := exists_pos_mul_le_half c (D ^ σ)
  rw [ENNReal.coe_rpow_of_nonneg _ hσ.le] at hθD
  refine ⟨ε, 2 * ((2 * N) ^ σ * (D ^ 8) ^ σ * 2 ^ σ), hε, ?_⟩
  intro X _ _ _ _ μ F G x₀ R hD hF hG hR hfin hcomp
  set B := closedBall x₀ (2 * R) with hB
  have hB0 : μ B ≠ 0 := hD.pos _ _ (by positivity)
  have hBt : μ B ≠ ∞ := hD.ne_top _ _
  have hJ := measure_mul_average_rpow_le hB0 hBt hG (by linarith : 1 < 1 + σ)
  by_cases hGt : ∫⁻ x in B, G x ^ (1 + σ) ∂μ = ∞
  · rw [hGt, ENNReal.mul_top (by positivity), add_top]
    exact le_top
  have hGfin : ∫⁻ x in B, G x ∂μ ≠ ∞ := by
    intro h
    rw [h, ENNReal.mul_top (ENNReal.inv_ne_zero.2 hBt), ENNReal.top_rpow_of_pos (by positivity),
      ENNReal.mul_top hB0, top_le_iff] at hJ
    exact hGt hJ
  have hsum := lintegral_add_left (μ := μ.restrict B) hF G
  have hmain := lintegral_rpow_le_of_small (θ := (c * ε : ℝ≥0)) hD hN hF hG hR
    (by rw [hsum]; exact ENNReal.add_ne_top.2 ⟨hfin, hGfin⟩) hσ hcomp
    (by rw [hc]; push_cast [ENNReal.coe_rpow_of_nonneg _ hσ.le]; exact le_of_eq (by ring)) hθ hθD
  set f := (μ B)⁻¹ * ∫⁻ x in B, F x ∂μ with hf
  have hfB : ∫⁻ x in B, F x ∂μ = f * μ B := by
    rw [hf, mul_right_comm, ENNReal.inv_mul_cancel hB0 hBt, one_mul]
  rw [← hB, hsum, mul_add, ← hf, hfB] at hmain
  set J := ∫⁻ x in B, G x ^ (1 + σ) ∂μ
  have h1 := (rpow_mul_mul_le hσ (D ^ 8) f _ (μ B)).trans
    (mul_le_mul_right (add_le_add_right hJ _) _)
  calc ∫⁻ x in closedBall x₀ R, F x ^ (1 + σ) ∂μ
      ≤ 2 * ((2 * N) ^ σ * ((D ^ 8) ^ σ * 2 ^ σ * (μ B * f ^ (1 + σ) + J))) + 2 * (1 / 2 * J) :=
        hmain.trans (add_le_add (mul_le_mul_right (mul_le_mul_right h1 _) _) (by gcongr))
    _ = _ := by
        rw [← mul_assoc 2 (1 / 2), ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
        push_cast [ENNReal.coe_rpow_of_nonneg _ hσ.le]
        ring

/-- **Integrability by comparison.** Let `μ` be doubling with the constant `D`, `N ≥ 1` and `s > 1`.
There is `ε > 0` with the following property. Suppose that on every ball `B` with
`2B ⊆ B_{2R}(x₀)` there is `W ≥ 0` with `F ≤ N ⨍_{2B} (F + G) + W` and
`⨍_B W ≤ ε ⨍_{2B} F + K ⨍_{2B} G`. If `F` is integrable on `B_{2R}(x₀)`, then

`∫_{B_R} F^s ≤ C (|B_{2R}| (⨍_{B_{2R}} F)^s + ∫_{B_{2R}} G^s)`.

The constants depend only on `D`, `N`, `s` and `K`. -/
theorem exists_lintegral_rpow_le_of_comparison (D : ℝ≥0) {N : ℝ≥0} (hN : 1 ≤ N) {s : ℝ}
    (hs : 1 < s) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ K : ℝ≥0, ∃ C : ℝ≥0, ∀ {X : Type*} [PseudoMetricSpace X]
      [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {μ : Measure X}
      (F G : X → ℝ≥0∞) (x₀ : X) (R : ℝ), IsDoublingWith μ D → Measurable F → Measurable G →
      0 < R → ∫⁻ x in closedBall x₀ (2 * R), F x ∂μ ≠ ∞ →
      (∀ z r, 0 < r → closedBall z (2 * r) ⊆ closedBall x₀ (2 * R) → ∃ W : X → ℝ≥0∞,
        (∀ᵐ x ∂μ.restrict (closedBall z r), F x ≤ N * ((μ (closedBall z (2 * r)))⁻¹ *
          ∫⁻ y in closedBall z (2 * r), (F y + G y) ∂μ) + W x) ∧
        ∫⁻ x in closedBall z r, W x ∂μ ≤ ((μ (closedBall z (2 * r)))⁻¹ *
          (ε * ∫⁻ y in closedBall z (2 * r), F y ∂μ + K * ∫⁻ y in closedBall z (2 * r), G y ∂μ)) *
            μ (closedBall z r)) →
      ∫⁻ x in closedBall x₀ R, F x ^ s ∂μ ≤ C * (μ (closedBall x₀ (2 * R)) *
        ((μ (closedBall x₀ (2 * R)))⁻¹ * ∫⁻ x in closedBall x₀ (2 * R), F x ∂μ) ^ s +
          ∫⁻ x in closedBall x₀ (2 * R), G x ^ s ∂μ) := by
  obtain ⟨σ, rfl⟩ : ∃ σ, s = 1 + σ := ⟨s - 1, by ring⟩
  have hs0 : 0 ≤ 1 + σ := by linarith
  obtain ⟨ε, C₀, hε, h⟩ := exists_lintegral_rpow_le_of_small D hN (by linarith : 0 < σ)
  refine ⟨ε, hε, fun K ↦ ?_⟩
  -- the estimate is applied to `F` and a large multiple of `G`
  set L : ℝ≥0 := max 1 (K / ε)
  have hL1 : (1 : ℝ≥0∞) ≤ L := by exact_mod_cast le_max_left _ _
  have hKL : (K : ℝ≥0∞) ≤ ε * L := by
    exact_mod_cast (div_le_iff₀' (by positivity)).1 (le_max_right 1 (K / ε))
  refine ⟨C₀ + (C₀ + 1) * L ^ (1 + σ), ?_⟩
  intro X _ _ _ _ μ F G x₀ R hD hF hG hR hfin hcomp
  refine (h F (fun x ↦ L * G x) x₀ R hD hF (hG.const_mul _) hR hfin fun z r hr hzr ↦ ?_).trans ?_
  · obtain ⟨W, hW1, hW2⟩ := hcomp z r hr hzr
    refine ⟨W, hW1.mono fun x hx ↦ hx.trans ?_, hW2.trans ?_⟩
    · gcongr with y
      exact le_mul_of_one_le_left zero_le hL1
    · rw [mul_left_comm (ε : ℝ≥0∞), lintegral_add_left hF, lintegral_const_mul _ hG,
        mul_add (ε : ℝ≥0∞), ← mul_assoc (ε : ℝ≥0∞)]
      gcongr
  · simp only [ENNReal.mul_rpow_of_nonneg _ _ hs0]
    rw [lintegral_const_mul _ (hG.pow_const _), ← mul_assoc (_ + 1)]
    push_cast [ENNReal.coe_rpow_of_nonneg L hs0]
    rw [mul_add]
    exact add_le_add (mul_le_mul_left le_self_add _) (mul_le_mul_left le_add_self _)

/-- `exists_lintegral_rpow_le_of_comparison` for functions which are almost everywhere measurable
on `B_{2R}(x₀)`. -/
private theorem exists_lintegral_rpow_le_of_comparison_ae (D : ℝ≥0) {N : ℝ≥0} (hN : 1 ≤ N) {s : ℝ}
    (hs : 1 < s) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ K : ℝ≥0, ∃ C : ℝ≥0, ∀ {X : Type*} [PseudoMetricSpace X]
      [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {μ : Measure X}
      (F G : X → ℝ≥0∞) (x₀ : X) (R : ℝ), IsDoublingWith μ D →
      AEMeasurable F (μ.restrict (closedBall x₀ (2 * R))) →
      AEMeasurable G (μ.restrict (closedBall x₀ (2 * R))) →
      0 < R → ∫⁻ x in closedBall x₀ (2 * R), F x ∂μ ≠ ∞ →
      (∀ z r, 0 < r → closedBall z (2 * r) ⊆ closedBall x₀ (2 * R) → ∃ W : X → ℝ≥0∞,
        (∀ᵐ x ∂μ.restrict (closedBall z r), F x ≤ N * ((μ (closedBall z (2 * r)))⁻¹ *
          ∫⁻ y in closedBall z (2 * r), (F y + G y) ∂μ) + W x) ∧
        ∫⁻ x in closedBall z r, W x ∂μ ≤ ((μ (closedBall z (2 * r)))⁻¹ *
          (ε * ∫⁻ y in closedBall z (2 * r), F y ∂μ + K * ∫⁻ y in closedBall z (2 * r), G y ∂μ)) *
            μ (closedBall z r)) →
      ∫⁻ x in closedBall x₀ R, F x ^ s ∂μ ≤ C * (μ (closedBall x₀ (2 * R)) *
        ((μ (closedBall x₀ (2 * R)))⁻¹ * ∫⁻ x in closedBall x₀ (2 * R), F x ∂μ) ^ s +
          ∫⁻ x in closedBall x₀ (2 * R), G x ^ s ∂μ) := by
  obtain ⟨ε, hε, h⟩ := exists_lintegral_rpow_le_of_comparison D hN hs
  refine ⟨ε, hε, fun K ↦ (h K).imp fun C hC ↦ ?_⟩
  intro X _ _ _ _ μ F G x₀ R hD hF hG hR hfin hcomp
  have hrep {g g' : X → ℝ≥0∞} (h : g =ᵐ[μ.restrict (closedBall x₀ (2 * R))] g') {S : Set X}
      (hS : S ⊆ closedBall x₀ (2 * R)) : g =ᵐ[μ.restrict S] g' :=
    ae_restrict_of_ae_restrict_of_subset hS h
  have key := hC (hF.mk F) (hG.mk G) x₀ R hD hF.measurable_mk hG.measurable_mk hR
    (by rwa [← lintegral_congr_ae hF.ae_eq_mk]) fun z r hr hzr ↦ by
      obtain ⟨W, hW1, hW2⟩ := hcomp z r hr hzr
      have hF' := hrep hF.ae_eq_mk hzr
      have hG' := hrep hG.ae_eq_mk hzr
      refine ⟨W, ?_, by rwa [← lintegral_congr_ae hF', ← lintegral_congr_ae hG']⟩
      filter_upwards [hW1, hrep hF.ae_eq_mk
        ((closedBall_subset_closedBall (by linarith)).trans hzr)] with x hx hx2
      have hsum : ∫⁻ y in closedBall z (2 * r), (F y + G y) ∂μ =
        ∫⁻ y in closedBall z (2 * r), (hF.mk F y + hG.mk G y) ∂μ :=
          lintegral_congr_ae (hF'.add hG')
      rwa [← hx2, ← hsum]
  have hpow {g g' : X → ℝ≥0∞} (h : g =ᵐ[μ.restrict (closedBall x₀ (2 * R))] g') {S : Set X}
      (hS : S ⊆ closedBall x₀ (2 * R)) : ∫⁻ x in S, g x ^ s ∂μ = ∫⁻ x in S, g' x ^ s ∂μ :=
    lintegral_congr_ae ((hrep h hS).fun_comp (· ^ s))
  rwa [← lintegral_congr_ae hF.ae_eq_mk, ← hpow hG.ae_eq_mk subset_rfl,
    ← hpow hF.ae_eq_mk (closedBall_subset_closedBall (by linarith))] at key

/-- **Integrability by comparison for sums.** Let `μ` be doubling, let `Φ = ∑ Φᵢ`, and suppose that
on every ball `B` with `2B ⊆ B_{2R}(x₀)` there are `Wᵢ ≥ 0` with `Φᵢ ≤ C₀ ⨍_{2B} (Φᵢ + Hᵢ) + Wᵢ` and
`∫_B Wᵢ ≤ C₀ ∫_{2B} Hᵢ`. If `∑ Hᵢ ≤ δ Φ + G` with a small `δ`, then
`∫_{B_R} Φ^s ≤ C (|B_{2R}| (⨍_{B_{2R}} Φ)^s + ∫_{B_{2R}} G^s)`. This is the form in which the
comparison of solutions of linear equations with solutions of model equations is used: `Φᵢ` is the
square of a gradient, and `Hᵢ` is the square of the data, which may contain the solution. -/
theorem exists_lintegral_sum_rpow_le_of_comparison (D : ℝ≥0) {C₀ : ℝ≥0} (hC₀ : 1 ≤ C₀) {s : ℝ}
    (hs : 1 < s) :
    ∃ δ C : ℝ≥0, 0 < δ ∧ ∀ {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
      [SecondCountableTopology X] [Fintype ι] {μ : Measure X} (Φ H : ι → X → ℝ≥0∞) (G : X → ℝ≥0∞)
      (x₀ : X) (R : ℝ), IsDoublingWith μ D → 0 < R →
      (∀ i, AEMeasurable (Φ i) (μ.restrict (closedBall x₀ (2 * R)))) →
      (∀ i, AEMeasurable (H i) (μ.restrict (closedBall x₀ (2 * R)))) →
      AEMeasurable G (μ.restrict (closedBall x₀ (2 * R))) →
      (∀ i, ∫⁻ x in closedBall x₀ (2 * R), Φ i x ∂μ ≠ ∞) →
      (∀ᵐ x ∂μ.restrict (closedBall x₀ (2 * R)), ∑ i, H i x ≤ δ * ∑ i, Φ i x + G x) →
      (∀ i z r, 0 < r → closedBall z (2 * r) ⊆ closedBall x₀ (2 * R) → ∃ W : X → ℝ≥0∞,
        AEMeasurable W (μ.restrict (closedBall z r)) ∧
        (∀ᵐ x ∂μ.restrict (closedBall z r), Φ i x ≤ C₀ * ((μ (closedBall z (2 * r)))⁻¹ *
          ∫⁻ y in closedBall z (2 * r), (Φ i y + H i y) ∂μ) + W x) ∧
        ∫⁻ x in closedBall z r, W x ∂μ ≤ C₀ * ∫⁻ y in closedBall z (2 * r), H i y ∂μ) →
      ∫⁻ x in closedBall x₀ R, (∑ i, Φ i x) ^ s ∂μ ≤ C * (μ (closedBall x₀ (2 * R)) *
        ((μ (closedBall x₀ (2 * R)))⁻¹ * ∫⁻ x in closedBall x₀ (2 * R), ∑ i, Φ i x ∂μ) ^ s +
          ∫⁻ x in closedBall x₀ (2 * R), G x ^ s ∂μ) := by
  obtain ⟨ε, hε, hLp⟩ := exists_lintegral_rpow_le_of_comparison_ae D (N := 2 * C₀)
    (hC₀.trans (le_mul_of_one_le_left zero_le one_le_two)) hs
  obtain ⟨C, hC⟩ := hLp (C₀ * D)
  have hC₀0 : 0 < C₀ := one_pos.trans_le hC₀
  set δ : ℝ≥0 := min 1 (ε / (C₀ * D + 1))
  have hδ1 : (δ : ℝ≥0∞) ≤ 1 := by exact_mod_cast min_le_left _ _
  have hδε : C₀ * D * δ ≤ ε :=
    calc C₀ * D * δ ≤ (C₀ * D + 1) * (ε / (C₀ * D + 1)) :=
          mul_le_mul' le_self_add (min_le_right _ _)
      _ = ε := by field_simp
  refine ⟨δ, C, lt_min one_pos (by positivity),
    fun {X ι} _ _ _ _ _ {μ} Φ H G x₀ R hD hR mΦi mH hG hfin hdata hcomp ↦ ?_⟩
  have mΨ := Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ mΦi i
  refine hC _ G x₀ R hD mΨ hG hR ?_ fun z r hr hzr ↦ ?_
  · rw [lintegral_finsetSum' _ fun i _ ↦ mΦi i]
    exact (ENNReal.sum_lt_top.2 fun i _ ↦ (hfin i).lt_top).ne
  choose W hWm hW1 hW2 using fun i ↦ hcomp i z r hr hzr
  set B := closedBall z (2 * r)
  have hres : μ.restrict B ≤ μ.restrict (closedBall x₀ (2 * R)) := Measure.restrict_mono hzr le_rfl
  set IΨ := ∫⁻ y in B, ∑ i, Φ i y ∂μ with hIΨ
  set IG := ∫⁻ y in B, G y ∂μ
  have hIH : ∑ i, ∫⁻ y in B, H i y ∂μ ≤ δ * IΨ + IG := by
    rw [← lintegral_finsetSum' _ fun i _ ↦ (mH i).mono_measure hres,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top,
      ← lintegral_add_left' ((mΨ.mono_measure hres).const_mul _)]
    exact lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset hzr hdata)
  rw [lintegral_add_left' (mΨ.mono_measure hres)]
  refine ⟨fun x ↦ ∑ i, W i x, ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 hW1] with x hx
    calc ∑ i, Φ i x ≤ ∑ i, (C₀ * ((μ B)⁻¹ * ∫⁻ y in B, (Φ i y + H i y) ∂μ) + W i x) :=
          Finset.sum_le_sum fun i _ ↦ hx i
      _ = C₀ * ((μ B)⁻¹ * (IΨ + ∑ i, ∫⁻ y in B, H i y ∂μ)) + ∑ i, W i x := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hIΨ,
            lintegral_add_left' ((mΦi _).mono_measure hres),
            lintegral_finsetSum' _ fun i _ ↦ (mΦi i).mono_measure hres]
      _ ≤ C₀ * ((μ B)⁻¹ * (IΨ + (1 * IΨ + IG) + IG)) + ∑ i, W i x := by
          gcongr C₀ * ((μ B)⁻¹ * ?_) + _
          exact (add_le_add_right (hIH.trans (by gcongr)) _).trans le_self_add
      _ = _ := by
          push_cast
          ring
  · have hvol : 1 ≤ (μ B)⁻¹ * (D * μ (closedBall z r)) := by
      rw [← ENNReal.inv_mul_cancel (hD.pos z (2 * r) (by positivity)) (hD.ne_top z (2 * r))]
      exact mul_le_mul' le_rfl (hD.two_mul_le z r hr)
    calc ∫⁻ x in closedBall z r, ∑ i, W i x ∂μ ≤ ∑ i, C₀ * ∫⁻ y in B, H i y ∂μ := by
          rw [lintegral_finsetSum' _ fun i _ ↦ hWm i]
          exact Finset.sum_le_sum fun i _ ↦ hW2 i
      _ ≤ C₀ * (δ * IΨ + IG) * ((μ B)⁻¹ * (D * μ (closedBall z r))) := by
          rw [← Finset.mul_sum]
          exact (mul_le_mul' le_rfl hIH).trans (le_mul_of_one_le_right zero_le hvol)
      _ = (μ B)⁻¹ * (((C₀ * D * δ : ℝ≥0) : ℝ≥0∞) * IΨ + ((C₀ * D : ℝ≥0) : ℝ≥0∞) * IG) *
            μ (closedBall z r) := by
          push_cast
          ring
      _ ≤ _ := by gcongr

end EllipticRegularity
