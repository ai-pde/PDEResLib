import Mathlib.MeasureTheory.Covering.DensityTheorem
import PDEResLib.Toolkit.HarmonicAnalysis.Potential.MaximalFunction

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
    calc μ (closedBall x (2 ^ (n + 1) * r)) = μ (closedBall x (2 * (2 ^ n * r))) := by
          congr 2; ring
      _ ≤ D * (D ^ n * μ (closedBall x r)) := (h.two_mul_le x _ (by positivity)).trans (by gcongr)
      _ = _ := by ring

/-- Measures which are doubling at all scales are doubling in the sense of Mathlib. -/
theorem IsDoublingWith.isUnifLocDoublingMeasure {D : ℝ≥0} (h : IsDoublingWith μ D) :
    IsUnifLocDoublingMeasure μ :=
  ⟨⟨D, eventually_nhdsWithin_of_forall fun r hr x ↦ h.two_mul_le x r hr⟩⟩

/-- If `a ≤ c + w` and `2 c < a`, then `a ≤ 2 w`. -/
theorem le_two_mul_of_le_add {a c w : ℝ≥0∞} (h : a ≤ c + w) (hc : 2 * c < a) : a ≤ 2 * w := by
  have h1 : c ≤ w := by
    by_contra h2
    refine (h.trans ?_).not_gt hc
    rw [two_mul]
    gcongr
    exact (not_le.1 h2).le
  rw [two_mul]
  exact h.trans (by gcongr)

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
  have : IsLocallyFiniteMeasure μ :=
    ⟨fun x ↦ ⟨closedBall x 1, closedBall_mem_nhds x one_pos, (hD.ne_top x 1).lt_top⟩⟩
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
    have h1 : (1 : ℝ≥0∞) ≤ 2 * N := by
      have : (1 : ℝ≥0∞) ≤ N := by exact_mod_cast hN
      calc (1 : ℝ≥0∞) ≤ N := this
        _ ≤ 2 * N := by rw [two_mul]; exact le_self_add
    calc t = 1 * t := (one_mul t).symm
      _ ≤ 2 * N * t := by gcongr
      _ = _ := by ring
  set T : Set X := {z | z ∈ E₀ ∧ 2 * (N * t) < F z ∧ ∃ r, 0 < r ∧ r ≤ ρ ∧
      t * μ (closedBall z r) < ∫⁻ x in closedBall z r, P x ∂μ ∧
      ∀ r', 2 * r ≤ r' → r' ≤ 10 * ρ →
        ∫⁻ x in closedBall z r', P x ∂μ ≤ t * μ (closedBall z r')} with hT
  have hET : (E₀ ∩ {x | 2 * (N * t) < F x} : Set X) ≤ᵐ[μ] T := by
    filter_upwards [ae_exists_stopping_radius hD hP hE₁ hρ hsub hfin hstop] with z hz hzE
    exact ⟨hzE.1, hzE.2, hz hzE.1 (hNt.trans_lt (hzE.2.trans_le (hFP z)))⟩
  refine (lintegral_mono_set' hET).trans ?_
  have hr : ∀ z ∈ T, ∃ r, 0 < r ∧ r ≤ ρ ∧ t * μ (closedBall z r) < ∫⁻ x in closedBall z r, P x ∂μ ∧
      ∀ r', 2 * r ≤ r' → r' ≤ 10 * ρ →
        ∫⁻ x in closedBall z r', P x ∂μ ≤ t * μ (closedBall z r') := fun z hz ↦ hz.2.2
  choose! r hr0 hrρ hrt hrs using hr
  obtain ⟨u, huT, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    T id r ρ hrρ 5 (by norm_num)
  have hu : u.Countable := hdisj.countable_of_nonempty_interior fun z hz ↦
    ⟨z, ball_subset_interior_closedBall (mem_ball_self (hr0 z (huT hz)))⟩
  have : Countable u := hu.to_subtype
  have hTu : T ⊆ ⋃ z : u, T ∩ closedBall (z : X) (5 * r z) := fun z hz ↦ by
    obtain ⟨w, hw, hzw⟩ := hcov z hz
    exact mem_iUnion.2 ⟨⟨w, hw⟩, hz, hzw (mem_closedBall_self (hr0 z hz).le)⟩
  -- the estimate on one ball
  have hone : ∀ z ∈ u, ∫⁻ x in T ∩ closedBall z (5 * r z), F x ∂μ ≤
      4 * D ^ 3 * η * ∫⁻ x in closedBall z (r z) ∩ {x | t / 2 < P x}, P x ∂μ := by
    intro z hz
    have hzT := huT hz
    have h0 := hr0 z hzT
    have h1 := hrρ z hzT
    obtain ⟨W, hW1, hW2⟩ := hcomp z hzT.1 (5 * r z) (by positivity) (by linarith)
    set a := (μ (closedBall z (2 * (5 * r z))))⁻¹ * ∫⁻ y in closedBall z (2 * (5 * r z)), P y ∂μ
      with ha
    have hat : a ≤ t := by
      rw [ha, ← ENNReal.div_eq_inv_mul]
      exact ENNReal.div_le_of_le_mul (hrs z hzT _ (by linarith) (by linarith))
    have h2 : ∫⁻ x in T ∩ closedBall z (5 * r z), F x ∂μ ≤
        2 * ∫⁻ x in closedBall z (5 * r z), W x ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      have hS : MeasurableSet {x | 2 * (N * t) < F x} := measurableSet_lt measurable_const hF
      calc ∫⁻ x in T ∩ closedBall z (5 * r z), F x ∂μ
          ≤ ∫⁻ x in {x | 2 * (N * t) < F x} ∩ closedBall z (5 * r z), F x ∂μ :=
            lintegral_mono_set (inter_subset_inter_left _ fun x hx ↦ hx.2.1)
        _ = ∫⁻ x in closedBall z (5 * r z), {x | 2 * (N * t) < F x}.indicator F x ∂μ := by
            rw [lintegral_indicator hS, Measure.restrict_restrict hS]
        _ ≤ _ := by
            refine lintegral_mono_ae ?_
            filter_upwards [hW1] with x hx
            by_cases hxS : 2 * (N * t) < F x
            · rw [indicator_of_mem (by exact hxS)]
              exact le_two_mul_of_le_add (hx.trans (by gcongr)) hxS
            · rw [indicator_of_notMem (by exact hxS)]
              exact zero_le
    have h3 : t * μ (closedBall z (r z)) ≤
        2 * ∫⁻ x in closedBall z (r z) ∩ {x | t / 2 < P x}, P x ∂μ := by
      set V := μ (closedBall z (r z)) with hV
      set Y := ∫⁻ x in closedBall z (r z) ∩ {x | t / 2 < P x}, P x ∂μ with hY
      have hfinV : t / 2 * V ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.div_ne_top ht two_ne_zero) (hD.ne_top _ _)
      have h5 : t / 2 * V + t / 2 * V ≤ Y + t / 2 * V := by
        rw [← add_mul, ENNReal.add_halves]
        refine (hrt z hzT).le.trans ?_
        rw [← lintegral_inter_add_sdiff P (closedBall z (r z))
          (measurableSet_lt measurable_const hP : MeasurableSet {x | t / 2 < P x})]
        refine add_le_add le_rfl ?_
        calc ∫⁻ x in closedBall z (r z) \ {x | t / 2 < P x}, P x ∂μ
            ≤ ∫⁻ _ in closedBall z (r z) \ {x | t / 2 < P x}, t / 2 ∂μ :=
              setLIntegral_mono' (measurableSet_closedBall.diff
                (measurableSet_lt measurable_const hP)) fun x hx ↦ not_lt.1 hx.2
          _ ≤ t / 2 * V := by
              rw [setLIntegral_const]
              gcongr
              exact measure_mono sdiff_subset
      have h6 := (ENNReal.add_le_add_iff_right hfinV).1 h5
      calc t * V = 2 * (t / 2 * V) := by
            rw [← mul_assoc, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
        _ ≤ 2 * Y := by gcongr
    have h4 : μ (closedBall z (5 * r z)) ≤ D ^ 3 * μ (closedBall z (r z)) :=
      (measure_mono (closedBall_subset_closedBall (by linarith))).trans (hD.pow_mul_le z h0 3)
    calc ∫⁻ x in T ∩ closedBall z (5 * r z), F x ∂μ
        ≤ 2 * (η * t * (D ^ 3 * μ (closedBall z (r z)))) :=
          h2.trans (by gcongr; exact hW2.trans (by gcongr))
      _ = 2 * η * D ^ 3 * (t * μ (closedBall z (r z))) := by ring
      _ ≤ 2 * η * D ^ 3 * (2 * ∫⁻ x in closedBall z (r z) ∩ {x | t / 2 < P x}, P x ∂μ) := by gcongr
      _ = _ := by ring
  have hPm : MeasurableSet {x | t / 2 < P x} := measurableSet_lt measurable_const hP
  calc ∫⁻ x in T, F x ∂μ ≤ ∫⁻ x in ⋃ z : u, T ∩ closedBall (z : X) (5 * r z), F x ∂μ :=
        lintegral_mono_set hTu
    _ ≤ ∑' z : u, ∫⁻ x in T ∩ closedBall (z : X) (5 * r z), F x ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' z : u, 4 * D ^ 3 * η * ∫⁻ x in closedBall (z : X) (r z) ∩ {x | t / 2 < P x}, P x ∂μ :=
        tsum_le_tsum fun z ↦ hone z z.2
    _ = 4 * D ^ 3 * η * ∫⁻ x in ⋃ z : u, closedBall (z : X) (r z) ∩ {x | t / 2 < P x}, P x ∂μ := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion
          (fun z ↦ measurableSet_closedBall.inter hPm) fun z w hzw ↦ ?_]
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
  -- integration over the levels
  have key : ∀ (ν : Measure X) [SFinite ν] (f g : X → ℝ≥0∞), Measurable f → Measurable g →
      ∫⁻ x, f x * min (g x) k ^ σ ∂ν = ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ENNReal.ofReal t < k}.indicator
        (fun t ↦ (∫⁻ x in {x | ENNReal.ofReal t < g x}, f x ∂ν) *
          ENNReal.ofReal (σ * t ^ (σ - 1))) t := by
    intro ν _ f g hf hg
    set w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (σ * t ^ (σ - 1)) with hw
    have hwm : Measurable w := by fun_prop
    have hm : MeasurableSet {q : X × ℝ | ENNReal.ofReal q.2 < min (g q.1) k} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        ((hg.comp measurable_fst).min measurable_const)
    calc ∫⁻ x, f x * min (g x) k ^ σ ∂ν = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ),
          {q : X × ℝ | ENNReal.ofReal q.2 < min (g q.1) k}.indicator
            (fun q ↦ f q.1 * w q.2) (x, t)) ∂ν := by
          refine lintegral_congr fun x ↦ ?_
          rw [← PDEResLib.lintegral_Ioi_indicator_rpow _ hσ, ← lintegral_const_mul _
            (hwm.indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const))]
          refine lintegral_congr fun t ↦ ?_
          by_cases ht : ENNReal.ofReal t < min (g x) k
          · rw [indicator_of_mem (by exact ht), indicator_of_mem (by exact ht)]
          · rw [indicator_of_notMem (by exact ht), indicator_of_notMem (by exact ht), mul_zero]
      _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, {q : X × ℝ | ENNReal.ofReal q.2 < min (g q.1) k}.indicator
            (fun q ↦ f q.1 * w q.2) (x, t) ∂ν :=
          lintegral_lintegral_swap (((hf.comp measurable_fst).mul
            (hwm.comp measurable_snd)).indicator hm).aemeasurable
      _ = _ := by
          refine lintegral_congr fun t ↦ ?_
          by_cases htk : ENNReal.ofReal t < k
          · rw [indicator_of_mem (by exact htk), ← lintegral_mul_const _ hf,
              ← lintegral_indicator (measurableSet_lt measurable_const hg)]
            refine lintegral_congr fun x ↦ ?_
            by_cases hx : ENNReal.ofReal t < g x
            · rw [indicator_of_mem (by exact lt_min hx htk), indicator_of_mem (by exact hx)]
            · rw [indicator_of_notMem (fun h ↦ hx (lt_min_iff.1 h).1),
                indicator_of_notMem (by exact hx)]
          · rw [indicator_of_notMem (by exact htk)]
            simp [indicator, lt_min_iff, htk]
  rw [key ν₀ F (fun x ↦ F x / a) hF (hF.div_const a),
    key ν₁ P (fun x ↦ 2 * P x) hP (hP.const_mul 2)]
  have hm1 : Measurable fun t : ℝ ↦ ENNReal.ofReal (σ * t ^ (σ - 1)) := by fun_prop
  have hI : t₁ ^ σ * I₀ = ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ENNReal.ofReal t < t₁}.indicator
      (fun t ↦ ENNReal.ofReal (σ * t ^ (σ - 1))) t * I₀ := by
    rw [lintegral_mul_const _ (hm1.indicator (measurableSet_lt ENNReal.measurable_ofReal
      measurable_const)), PDEResLib.lintegral_Ioi_indicator_rpow _ hσ]
  rw [hI, ← lintegral_const_mul' _ _ hc, ← lintegral_add_right _
    ((hm1.indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const)).mul_const _)]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (0 : ℝ) < t := ht
  by_cases htk : ENNReal.ofReal t < k
  · rw [indicator_of_mem (by exact htk), indicator_of_mem (by exact htk)]
    have h1 : {x | ENNReal.ofReal t < F x / a} = {x | a * ENNReal.ofReal t < F x} := by
      ext x
      simp only [mem_ofPred_eq]
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl ha) (Or.inl ha'), mul_comm]
    have h2 : {x | ENNReal.ofReal t < 2 * P x} = {x | ENNReal.ofReal t / 2 < P x} := by
      ext x
      simp only [mem_ofPred_eq]
      rw [ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
    rw [h1, h2]
    refine (mul_le_mul_left (h t ht0) _).trans ?_
    rw [add_mul, mul_assoc]
    refine add_le_add le_rfl ?_
    by_cases h3 : ENNReal.ofReal t < t₁
    · rw [ite_eq_left h3, indicator_of_mem (by exact h3), mul_comm]
    · rw [ite_eq_right h3, zero_mul]
      exact zero_le
  · rw [indicator_of_notMem (by exact htk)]
    exact zero_le

/-- **Absorption along a sequence.** If `φ n ≤ θ φ (n + 1) + A qⁿ + B` for a bounded sequence, where
`θ` and `θ q` are at most `1/2`, then `φ 0 ≤ 2 A + 2 B`. -/
theorem le_of_geometric_absorption {φ : ℕ → ℝ≥0∞} {θ q A B Φ : ℝ≥0∞} (hθ : θ ≤ 1 / 2)
    (hθq : θ * q ≤ 1 / 2) (hΦ : Φ ≠ ∞) (hφ : ∀ n, φ n ≤ Φ)
    (h : ∀ n, φ n ≤ θ * φ (n + 1) + A * q ^ n + B) : φ 0 ≤ 2 * A + 2 * B := by
  have hhalf : ∀ x : ℝ≥0∞, 1 / 2 * (2 * x) = x := fun x ↦ by
    rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have key : ∀ n m, φ m ≤ 2 * (A * q ^ m) + 2 * B + (1 / 2) ^ n * Φ := by
    intro n
    induction n with
    | zero => exact fun m ↦ (hφ m).trans (by simp)
    | succ n ih =>
      intro m
      calc φ m ≤ θ * (2 * (A * q ^ (m + 1)) + 2 * B + (1 / 2) ^ n * Φ) + A * q ^ m + B :=
            (h m).trans (by gcongr; exact ih (m + 1))
        _ = θ * q * (2 * (A * q ^ m)) + θ * (2 * B) + θ * ((1 / 2) ^ n * Φ) + A * q ^ m + B := by
            ring
        _ ≤ 1 / 2 * (2 * (A * q ^ m)) + 1 / 2 * (2 * B) + 1 / 2 * ((1 / 2) ^ n * Φ) + A * q ^ m +
              B := by gcongr
        _ = _ := by rw [hhalf, hhalf]; ring
  have hlim : Tendsto (fun n : ℕ ↦ 2 * (A * q ^ 0) + 2 * B + (1 / 2 : ℝ≥0∞) ^ n * Φ) atTop
      (𝓝 (2 * (A * q ^ 0) + 2 * B + 0 * Φ)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
        rw [one_div]; exact ENNReal.inv_lt_one.2 ENNReal.one_lt_two)) (Or.inr hΦ))
  have h1 := ge_of_tendsto' hlim fun n ↦ key n 0
  simpa using h1

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- **Jensen's inequality** for powers of averages. -/
theorem measure_mul_average_rpow_le {B : Set X} (h0 : μ B ≠ 0) (ht : μ B ≠ ∞) {G : X → ℝ≥0∞}
    (hG : Measurable G) {s : ℝ} (hs : 1 < s) :
    μ B * ((μ B)⁻¹ * ∫⁻ x in B, G x ∂μ) ^ s ≤ ∫⁻ x in B, G x ^ s ∂μ := by
  have hs0 : 0 < s := one_pos.trans hs
  have hpq : s.HolderConjugate (s / (s - 1)) := Real.HolderConjugate.conjExponent hs
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict B) hpq hG.aemeasurable
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ,
    one_mul] at h1
  have h2 : (∫⁻ x in B, G x ∂μ) ^ s ≤ (∫⁻ x in B, G x ^ s ∂μ) * μ B ^ (s - 1) := by
    refine (ENNReal.rpow_le_rpow h1 hs0.le).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hs0.ne', ENNReal.rpow_one]
    congr 2
    have : s - 1 ≠ 0 := (sub_pos.2 hs).ne'
    field_simp
  calc μ B * ((μ B)⁻¹ * ∫⁻ x in B, G x ∂μ) ^ s
      = μ B * (μ B ^ (-s) * (∫⁻ x in B, G x ∂μ) ^ s) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ENNReal.inv_rpow, ENNReal.rpow_neg]
    _ ≤ μ B * (μ B ^ (-s) * ((∫⁻ x in B, G x ^ s ∂μ) * μ B ^ (s - 1))) := by gcongr
    _ = (μ B ^ (1 : ℝ) * μ B ^ (-s) * μ B ^ (s - 1)) * ∫⁻ x in B, G x ^ s ∂μ := by
        rw [ENNReal.rpow_one]; ring
    _ = _ := by
        rw [← ENNReal.rpow_add _ _ h0 ht, ← ENNReal.rpow_add _ _ h0 ht,
          show 1 + -s + (s - 1) = (0 : ℝ) by ring, ENNReal.rpow_zero, one_mul]

/-- The pointwise bound of the truncated powers of a sum. -/
theorem add_mul_min_rpow_le {σ : ℝ} (hσ : 0 < σ) (f g k : ℝ≥0∞) :
    (f + g) * min (2 * (f + g)) k ^ σ ≤
      2 * 4 ^ σ * (f * min f k ^ σ) + 2 * 4 ^ σ * g ^ (1 + σ) := by
  rcases le_total g f with h | h
  · refine le_add_of_le_left ?_
    have h1 : f + g ≤ 2 * f := by rw [two_mul]; gcongr
    have h2 : min (2 * (f + g)) k ≤ 4 * min f k := by
      rw [mul_min]
      refine min_le_min ?_ ?_
      · calc 2 * (f + g) ≤ 2 * (2 * f) := by gcongr
          _ = 4 * f := by rw [← mul_assoc]; norm_num
      · exact le_mul_of_one_le_left zero_le (by norm_num)
    calc (f + g) * min (2 * (f + g)) k ^ σ ≤ 2 * f * (4 * min f k) ^ σ := by gcongr
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le]; ring
  · refine le_add_of_le_right ?_
    have h1 : f + g ≤ 2 * g := by rw [two_mul]; gcongr
    have h2 : min (2 * (f + g)) k ≤ 4 * g := (min_le_left _ _).trans
      (calc 2 * (f + g) ≤ 2 * (2 * g) := by gcongr
        _ = 4 * g := by rw [← mul_assoc]; norm_num)
    calc (f + g) * min (2 * (f + g)) k ^ σ ≤ 2 * g * (4 * g) ^ σ := by gcongr
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le, ENNReal.rpow_add_of_nonneg _ _ zero_le_one hσ.le,
          ENNReal.rpow_one]
        ring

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
  have hloc : SigmaFinite μ := by
    have : IsLocallyFiniteMeasure μ :=
      ⟨fun x ↦ ⟨closedBall x 1, closedBall_mem_nhds x one_pos, (hD.ne_top x 1).lt_top⟩⟩
    infer_instance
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
  have hmono : Monotone fun (k : ℕ) x ↦ F x * min (F x) k ^ σ := fun k l hkl x ↦ by
    dsimp only
    gcongr
  calc ∫⁻ x in E, F x ^ (1 + σ) ∂μ ≤ ∫⁻ x in E, ⨆ k : ℕ, F x * min (F x) k ^ σ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_lt_top hF hfin] with x hx
        obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hx.ne
        refine le_iSup_of_le k ?_
        rw [min_eq_left hk.le, ENNReal.rpow_add_of_nonneg _ _ zero_le_one hσ.le, ENNReal.rpow_one]
    _ = ⨆ k : ℕ, ∫⁻ x in E, F x * min (F x) k ^ σ ∂μ :=
        lintegral_iSup (fun k ↦ hF.mul ((hF.min measurable_const).pow_const σ)) hmono
    _ ≤ M := iSup_le h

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
  set a := (μ B)⁻¹ * ∫⁻ x in B, (F x + G x) ∂μ with ha
  have hB0 : μ B ≠ 0 := hD.pos _ _ (by positivity)
  have hBt : μ B ≠ ∞ := hD.ne_top _ _
  have hFfin : ∫⁻ x in B, F x ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top hfin (lintegral_mono fun x ↦ le_self_add)
  have haB : ∫⁻ x in B, (F x + G x) ∂μ = a * μ B := by
    rw [ha, mul_right_comm, ENNReal.inv_mul_cancel hB0 hBt, one_mul]
  set δ : ℕ → ℝ := fun i ↦ (1 / 2) ^ i * R with hδ
  have hδ0 : ∀ i, 0 < δ i := fun i ↦ by positivity
  have hδs : ∀ i, δ (i + 1) = δ i / 2 := fun i ↦ by simp only [hδ, pow_succ]; ring
  set E : ℕ → Set X := fun i ↦ closedBall x₀ (2 * R - δ i) with hE
  have hEB : ∀ i, E i ⊆ B := fun i ↦ closedBall_subset_closedBall (by linarith [hδ0 i])
  have hin : ∀ i, ∀ z ∈ E i, ∀ r ≤ δ i, closedBall z r ⊆ B := fun i z hz r hr ↦
    closedBall_subset_closedBall' (by have := mem_closedBall.1 hz; linarith)
  have hE0 : closedBall x₀ R = E 0 := by simp only [hE, hδ, pow_zero, one_mul]; congr 1; ring
  rw [hE0]
  refine lintegral_rpow_le_of_truncated hF
    (ne_top_of_le_ne_top hFfin (lintegral_mono_set (hEB 0))) hσ fun k ↦ ?_
  have hkt : (k : ℝ≥0∞) ^ σ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hσ.le (ENNReal.natCast_ne_top k)
  refine le_of_geometric_absorption (φ := fun i ↦ ∫⁻ x in E i, F x * min (F x) k ^ σ ∂μ)
    (Φ := (∫⁻ x in B, F x ∂μ) * (k : ℝ≥0∞) ^ σ) hθ hθD (ENNReal.mul_ne_top hFfin hkt) ?_ ?_
  · intro i
    rw [← lintegral_mul_const' _ _ hkt]
    refine (lintegral_mono_set (hEB i)).trans (lintegral_mono fun x ↦ ?_)
    dsimp only
    gcongr
    exact min_le_right _ _
  intro i
  have hstep := lintegral_truncated_step (E₀ := E i) (E₁ := E (i + 1)) (ρ := δ i / 64)
    (t₁ := D ^ (i + 8) * a) (ε := ε) hD hN hF hG measurableSet_closedBall
    (by have := hδ0 i; positivity)
    (fun z hz ↦ closedBall_subset_closedBall' (by
      have := mem_closedBall.1 hz
      have := hδ0 i
      rw [hδs i]
      linarith))
    (ne_top_of_le_ne_top hfin (lintegral_mono_set (hEB (i + 1)))) ?_ ?_ hσ k
  · refine hstep.trans ?_
    have h1 : ((D : ℝ≥0∞) ^ (i + 8) * a) ^ σ = (D ^ 8 * a) ^ σ * ((D : ℝ≥0∞) ^ σ) ^ i := by
      have h2 : ((D : ℝ≥0∞) ^ i) ^ σ = ((D : ℝ≥0∞) ^ σ) ^ i := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, mul_comm]
      rw [pow_add, mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hσ.le, h2, mul_comm]
    rw [h1]
    refine add_le_add (add_le_add (by gcongr) ?_) (by gcongr; exact hEB (i + 1))
    calc (2 * N : ℝ≥0∞) ^ σ * ((D ^ 8 * a) ^ σ * ((D : ℝ≥0∞) ^ σ) ^ i * ∫⁻ x in E i, F x ∂μ)
        ≤ (2 * N : ℝ≥0∞) ^ σ * ((D ^ 8 * a) ^ σ * ((D : ℝ≥0∞) ^ σ) ^ i * ∫⁻ x in B, F x ∂μ) := by
          gcongr
          exact hEB i
      _ = _ := by ring
  · intro z hz r hr1 hr2
    have h3 : B ⊆ closedBall z (2 ^ (i + 8) * r) := by
      refine closedBall_subset_closedBall' ?_
      have h4 := mem_closedBall'.1 hz
      have h5 : 4 * R ≤ 2 ^ (i + 8) * r := by
        calc 4 * R = 2 ^ (i + 8) * (δ i / 64) := by
              simp only [hδ, one_div, inv_pow, pow_add]
              field_simp
              norm_num
          _ ≤ _ := by gcongr
      linarith [hδ0 i]
    calc ∫⁻ x in closedBall z r, (F x + G x) ∂μ ≤ a * μ B :=
          haB ▸ lintegral_mono_set (hin i z hz r (by linarith [hδ0 i]))
      _ ≤ a * (D ^ (i + 8) * μ (closedBall z r)) := by
          gcongr
          exact (measure_mono h3).trans (hD.pow_mul_le z
            ((by have := hδ0 i; positivity : 0 < δ i / 64).trans_le hr1) _)
      _ = _ := by ring
  · exact fun z hz r hr1 hr2 ↦ hcomp z r hr1 (hin i z hz _ (by linarith [hδ0 i]))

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
  have hσ : 0 < σ := by linarith
  set c : ℝ≥0 := (2 * N) ^ σ * (4 * D ^ 3) * (2 * 4 ^ σ) with hc
  set ε : ℝ≥0 := (2 * (c + 1) * (1 + D ^ σ))⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hcε : c * ε ≤ (2 * (1 + D ^ σ))⁻¹ := by
    calc c * ε ≤ (c + 1) * ε := by gcongr; exact le_self_add
      _ = _ := by rw [hε]; field_simp
  have hθ : c * ε ≤ 1 / 2 := by
    refine hcε.trans ?_
    rw [one_div]
    gcongr
    exact le_mul_of_one_le_right zero_le le_self_add
  have hθD : c * ε * D ^ σ ≤ 1 / 2 := by
    calc c * ε * D ^ σ ≤ (2 * (1 + D ^ σ))⁻¹ * (1 + D ^ σ) := by gcongr; exact le_add_self
      _ = _ := by field_simp
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by
    rw [ENNReal.coe_div two_ne_zero, ENNReal.coe_one, ENNReal.coe_ofNat]
  refine ⟨ε, hε0, fun K ↦ ?_⟩
  set L : ℝ≥0 := max 1 (K / ε) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  have hKL : K ≤ ε * L := by
    calc K = ε * (K / ε) := by field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _
  set C₀ : ℝ≥0 := 2 * ((2 * N) ^ σ * (D ^ 8) ^ σ * 2 ^ σ) with hC₀
  refine ⟨C₀ + (C₀ + 1) * L ^ (1 + σ), ?_⟩
  intro X _ _ _ _ μ F G x₀ R hD hF hG hR hfin hcomp
  set B := closedBall x₀ (2 * R) with hB
  have hB0 : μ B ≠ 0 := hD.pos _ _ (by positivity)
  have hBt : μ B ≠ ∞ := hD.ne_top _ _
  have hJ := measure_mul_average_rpow_le hB0 hBt (hG.const_mul (L : ℝ≥0∞)) hs
  have hLG : ∫⁻ x in B, (L * G x) ^ (1 + σ) ∂μ = L ^ (1 + σ) * ∫⁻ x in B, G x ^ (1 + σ) ∂μ := by
    rw [← lintegral_const_mul _ (hG.pow_const _)]
    exact lintegral_congr fun x ↦ ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
  have hL0 : (0 : ℝ≥0∞) < L ^ (1 + σ) :=
    ENNReal.rpow_pos (by exact_mod_cast one_pos.trans_le hL1) ENNReal.coe_ne_top
  by_cases hGt : ∫⁻ x in B, G x ^ (1 + σ) ∂μ = ∞
  · refine le_top.trans (le_of_eq ?_)
    rw [hGt, add_top, ENNReal.mul_top]
    push_cast [ENNReal.coe_rpow_of_nonneg L (by positivity : 0 ≤ 1 + σ)]
    refine (lt_of_lt_of_le hL0 (le_add_left ?_)).ne'
    exact le_mul_of_one_le_left zero_le le_add_self
  have hLGt : ∫⁻ x in B, (L * G x) ^ (1 + σ) ∂μ ≠ ∞ := by
    rw [hLG]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top) hGt
  have hGfin : ∫⁻ x in B, L * G x ∂μ ≠ ∞ := by
    intro h
    rw [h, ENNReal.mul_top (ENNReal.inv_ne_zero.2 hBt), ENNReal.top_rpow_of_pos (by positivity),
      ENNReal.mul_top hB0] at hJ
    exact hLGt (top_le_iff.1 hJ)
  have hsum : ∀ A : Set X, ∫⁻ x in A, (F x + L * G x) ∂μ =
      ∫⁻ x in A, F x ∂μ + ∫⁻ x in A, L * G x ∂μ := fun A ↦ lintegral_add_left hF _
  have hmain := lintegral_rpow_le_of_small (G := fun x ↦ L * G x) (ε := ε) (θ := (c * ε : ℝ≥0))
    hD hN
    hF (hG.const_mul _) hR (by rw [hsum]; exact ENNReal.add_ne_top.2 ⟨hfin, hGfin⟩) hσ ?_ ?_
    (hhalf ▸ ENNReal.coe_le_coe.2 hθ) ?_
  · set f := (μ B)⁻¹ * ∫⁻ x in B, F x ∂μ with hf
    set g := (μ B)⁻¹ * ∫⁻ x in B, L * G x ∂μ with hg
    have hfB : ∫⁻ x in B, F x ∂μ ≤ (f + g) * μ B := by
      calc ∫⁻ x in B, F x ∂μ = f * μ B := by
            rw [hf, mul_right_comm, ENNReal.inv_mul_cancel hB0 hBt, one_mul]
        _ ≤ _ := by gcongr; exact le_self_add
    rw [hsum, mul_add] at hmain
    have h2 : (2 : ℝ≥0∞) * ((2 * N) ^ σ * ((D ^ 8 * (f + g)) ^ σ * ∫⁻ x in B, F x ∂μ)) ≤
        C₀ * (μ B * f ^ (1 + σ) + μ B * g ^ (1 + σ)) := by
      have h3 := ENNReal.rpow_add_le_mul_rpow_add_rpow f g hs.le
      rw [add_sub_cancel_left] at h3
      calc (2 : ℝ≥0∞) * ((2 * N) ^ σ * ((D ^ 8 * (f + g)) ^ σ * ∫⁻ x in B, F x ∂μ))
          ≤ 2 * ((2 * N) ^ σ * ((D ^ 8 * (f + g)) ^ σ * ((f + g) * μ B))) := by gcongr
        _ = 2 * ((2 * N) ^ σ * (D ^ 8) ^ σ * (f + g) ^ (1 + σ) * μ B) := by
            rw [ENNReal.mul_rpow_of_nonneg (D ^ 8 : ℝ≥0∞) _ hσ.le,
              ENNReal.rpow_add_of_nonneg _ _ zero_le_one hσ.le, ENNReal.rpow_one]
            ring
        _ ≤ 2 * ((2 * N) ^ σ * (D ^ 8) ^ σ * (2 ^ σ * (f ^ (1 + σ) + g ^ (1 + σ))) * μ B) := by
            gcongr
        _ = _ := by
            rw [hC₀]
            push_cast [ENNReal.coe_rpow_of_nonneg _ hσ.le]
            ring
    have h4 : (2 : ℝ≥0∞) * (c * ε : ℝ≥0) ≤ 1 := by
      have : 2 * (c * ε) ≤ 1 := by
        calc 2 * (c * ε) ≤ 2 * (1 / 2) := by gcongr
          _ = 1 := by norm_num
      exact_mod_cast this
    calc ∫⁻ x in closedBall x₀ R, F x ^ (1 + σ) ∂μ
        ≤ C₀ * (μ B * f ^ (1 + σ) + μ B * g ^ (1 + σ)) +
            2 * ((c * ε : ℝ≥0) * ∫⁻ x in B, (L * G x) ^ (1 + σ) ∂μ) :=
          hmain.trans (add_le_add h2 le_rfl)
      _ ≤ C₀ * (μ B * f ^ (1 + σ) + ∫⁻ x in B, (L * G x) ^ (1 + σ) ∂μ) +
            1 * ∫⁻ x in B, (L * G x) ^ (1 + σ) ∂μ := by
          rw [← mul_assoc 2]
          gcongr
      _ = C₀ * (μ B * f ^ (1 + σ)) + (C₀ + 1) * L ^ (1 + σ) * ∫⁻ x in B, G x ^ (1 + σ) ∂μ := by
          rw [hLG]; ring
      _ ≤ (C₀ + (C₀ + 1) * L ^ (1 + σ)) * (μ B * f ^ (1 + σ)) +
            (C₀ + (C₀ + 1) * L ^ (1 + σ)) * ∫⁻ x in B, G x ^ (1 + σ) ∂μ := by
          gcongr
          · exact le_self_add
          · exact le_add_self
      _ = _ := by
          push_cast [ENNReal.coe_rpow_of_nonneg L (by positivity : 0 ≤ 1 + σ)]
          ring
  · intro z r hr hzr
    obtain ⟨W, hW1, hW2⟩ := hcomp z r hr hzr
    refine ⟨W, ?_, ?_⟩
    · filter_upwards [hW1] with x hx
      refine hx.trans ?_
      gcongr with y
      exact le_mul_of_one_le_left zero_le (by exact_mod_cast hL1)
    · refine hW2.trans ?_
      rw [mul_left_comm (ε : ℝ≥0∞)]
      gcongr
      rw [hsum, mul_add, lintegral_const_mul _ hG, ← mul_assoc]
      gcongr
      exact_mod_cast hKL
  · rw [hc]
    push_cast [ENNReal.coe_rpow_of_nonneg _ hσ.le]
    exact le_of_eq (by ring)
  · rw [← ENNReal.coe_rpow_of_nonneg _ hσ.le, ← ENNReal.coe_mul, ← hhalf]
    exact ENNReal.coe_le_coe.2 hθD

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
  have hC₀0 : 0 < C₀ := one_pos.trans_le hC₀
  obtain ⟨ε, hε, hLp⟩ := exists_lintegral_rpow_le_of_comparison D (N := 2 * C₀)
    (hC₀.trans (le_mul_of_one_le_left zero_le one_le_two)) hs
  obtain ⟨C, hC⟩ := hLp (C₀ * D)
  set δ : ℝ≥0 := min 1 (ε / (C₀ * D + 1)) with hδ
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : C₀ * D * δ ≤ ε := by
    calc C₀ * D * δ ≤ (C₀ * D + 1) * (ε / (C₀ * D + 1)) := by
          gcongr
          · exact le_self_add
          · exact min_le_right _ _
      _ = ε := by field_simp
  refine ⟨δ, C, lt_min one_pos (by positivity),
    fun {X ι} _ _ _ _ _ {μ} Φ H G x₀ R hD hR mΦi mH hG hfin hdata hcomp ↦ ?_⟩
  set T := closedBall x₀ (2 * R) with hT
  set Ψ : X → ℝ≥0∞ := fun x ↦ ∑ i, Φ i x with hΨ
  have mΨ : AEMeasurable Ψ (μ.restrict T) := Finset.aemeasurable_fun_sum _ fun i _ ↦ mΦi i
  have hΨfin : ∫⁻ x in T, Ψ x ∂μ ≠ ∞ := by
    rw [hΨ, lintegral_finsetSum' _ fun i _ ↦ mΦi i]
    exact (ENNReal.sum_lt_top.2 fun i _ ↦ (hfin i).lt_top).ne
  -- measurable representatives give the same integrals
  have hrep : ∀ {g g' : X → ℝ≥0∞}, g =ᵐ[μ.restrict T] g' → ∀ {S : Set X}, S ⊆ T →
      g =ᵐ[μ.restrict S] g' := fun {_ _} h {_} hS ↦ ae_restrict_of_ae_restrict_of_subset hS h
  have key := hC (mΨ.mk Ψ) (hG.mk G) x₀ R hD mΨ.measurable_mk hG.measurable_mk hR ?_ ?_
  · have h1 : ∫⁻ x in closedBall x₀ R, Ψ x ^ s ∂μ = ∫⁻ x in closedBall x₀ R, mΨ.mk Ψ x ^ s ∂μ :=
      lintegral_congr_ae ((hrep mΨ.ae_eq_mk (closedBall_subset_closedBall (by linarith))).fun_comp
        (· ^ s))
    have h2 : ∫⁻ x in T, G x ^ s ∂μ = ∫⁻ x in T, hG.mk G x ^ s ∂μ :=
      lintegral_congr_ae (hG.ae_eq_mk.fun_comp (· ^ s))
    rw [← lintegral_congr_ae mΨ.ae_eq_mk] at key
    change ∫⁻ x in closedBall x₀ R, Ψ x ^ s ∂μ ≤ _
    rw [h1, h2]
    exact key
  · rw [← lintegral_congr_ae mΨ.ae_eq_mk]
    exact hΨfin
  intro z r hr hzr
  choose W hWm hW1 hW2 using fun i ↦ hcomp i z r hr hzr
  set B := closedBall z (2 * r) with hB
  have hball : closedBall z r ⊆ B := closedBall_subset_closedBall (by linarith)
  have hres : μ.restrict B ≤ μ.restrict T := Measure.restrict_mono hzr le_rfl
  have hΨ' := hrep mΨ.ae_eq_mk hzr
  have hG' := hrep hG.ae_eq_mk hzr
  have hsum : ∫⁻ y in B, (mΨ.mk Ψ y + hG.mk G y) ∂μ = ∫⁻ y in B, (Ψ y + G y) ∂μ :=
    (lintegral_congr_ae (hΨ'.add hG')).symm
  rw [hsum, ← lintegral_congr_ae hΨ', ← lintegral_congr_ae hG']
  have hIH : ∑ i, ∫⁻ y in B, H i y ∂μ ≤ δ * (∫⁻ y in B, Ψ y ∂μ) + ∫⁻ y in B, G y ∂μ := by
    rw [← lintegral_finsetSum' _ fun i _ ↦ (mH i).mono_measure hres,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top,
      ← lintegral_add_left' ((mΨ.mono_measure hres).const_mul _)]
    exact lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset hzr hdata)
  have hIsum : ∑ i, ∫⁻ y in B, Φ i y ∂μ = ∫⁻ y in B, Ψ y ∂μ :=
    (lintegral_finsetSum' _ fun i _ ↦ (mΦi i).mono_measure hres).symm
  set V := (μ B)⁻¹ with hV
  set IΨ := ∫⁻ y in B, Ψ y ∂μ with hIΨ
  set IG := ∫⁻ y in B, G y ∂μ with hIG
  refine ⟨fun x ↦ ∑ i, W i x, ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 hW1, hrep mΨ.ae_eq_mk (hball.trans hzr)] with x hx hx2
    rw [← hx2]
    calc Ψ x ≤ ∑ i, (C₀ * (V * ∫⁻ y in B, (Φ i y + H i y) ∂μ) + W i x) :=
          Finset.sum_le_sum fun i _ ↦ hx i
      _ = C₀ * (V * (IΨ + ∑ i, ∫⁻ y in B, H i y ∂μ)) + ∑ i, W i x := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hIsum,
            ← Finset.sum_add_distrib]
          simp only [lintegral_add_left' ((mΦi _).mono_measure hres)]
      _ ≤ C₀ * (V * (IΨ + (1 * IΨ + IG))) + ∑ i, W i x := by
          gcongr
          refine hIH.trans ?_
          gcongr
          exact_mod_cast hδ1
      _ ≤ C₀ * (V * (2 * (IΨ + IG))) + ∑ i, W i x := by
          gcongr
          rw [one_mul, ← add_assoc, ← two_mul, mul_add]
          gcongr
          exact le_mul_of_one_le_left zero_le one_le_two
      _ = _ := by
          rw [lintegral_add_left' (mΨ.mono_measure hres)]
          push_cast
          ring
  · have hvol : 1 ≤ V * μ (closedBall z r) * D := by
      rw [mul_assoc, mul_comm (μ _) (D : ℝ≥0∞), hV,
        ← ENNReal.inv_mul_cancel (hD.pos z (2 * r) (by positivity)) (hD.ne_top z (2 * r))]
      exact mul_le_mul' le_rfl (hD.two_mul_le z r hr)
    calc ∫⁻ x in closedBall z r, ∑ i, W i x ∂μ = ∑ i, ∫⁻ x in closedBall z r, W i x ∂μ :=
          lintegral_finsetSum' _ fun i _ ↦ hWm i
      _ ≤ ∑ i, C₀ * ∫⁻ y in B, H i y ∂μ := Finset.sum_le_sum fun i _ ↦ hW2 i
      _ ≤ C₀ * (δ * IΨ + IG) * (V * μ (closedBall z r) * D) := by
          rw [← Finset.mul_sum]
          refine (mul_le_mul' le_rfl hIH).trans (le_mul_of_one_le_right zero_le hvol)
      _ = V * (((C₀ * D * δ : ℝ≥0) : ℝ≥0∞) * IΨ + ((C₀ * D : ℝ≥0) : ℝ≥0∞) * IG) *
            μ (closedBall z r) := by
          push_cast
          ring
      _ ≤ _ := by gcongr

end EllipticRegularity
