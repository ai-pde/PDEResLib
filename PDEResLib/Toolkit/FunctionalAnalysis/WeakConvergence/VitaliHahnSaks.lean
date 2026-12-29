import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.DunfordPettis

/-!
# Weakly convergent sequences in `L¹` are uniformly integrable

The converse of the Dunford–Pettis theorem, for an arbitrary measure space `(α, μ)` and functions
with values in a Hilbert space: a sequence which converges weakly in `L¹` is bounded in `L¹`,
uniformly integrable and uniformly tight (Vitali–Hahn–Saks, Nikodym). The proof uses the
category theorem of Baire in the unit ball of `L^∞` with the metric of `L²(ν)`, where `ν` is a
finite measure which controls all members of the sequence.

## Main results

* `PDEResLib.TendstoWeakL1.uniformIntegrable`, `PDEResLib.TendstoWeakL1.unifTight`.
* `PDEResLib.forall_subseq_tendstoWeakL1_iff`: **the Dunford–Pettis criterion**. A sequence in `L¹`
  is uniformly integrable and tight if and only if every subsequence has a further subsequence which
  converges weakly in `L¹`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {α F : Type*} [MeasurableSpace α] {μ ν : Measure α} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F]

/-! ### The Baire argument on a finite measure space -/

section Baire

variable [IsFiniteMeasure ν]

variable (ν F) in
/-- The unit ball of `L^∞` as a subset of `L²`. -/
private def unitBall : Set (Lp F 2 ν) := {g | ∀ᵐ x ∂ν, ‖g x‖ ≤ 1}

omit [InnerProductSpace ℝ F] [CompleteSpace F] [IsFiniteMeasure ν] in
/-- The unit ball of `L^∞` is closed in `L²`. -/
private theorem isClosed_unitBall : IsClosed (unitBall F ν) := by
  refine IsSeqClosed.isClosed fun g g₀ hg hlim ↦ ?_
  have h1 := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  obtain ⟨ns, -, h2⟩ := h1
  have h3 : ∀ᵐ x ∂ν, ∀ n, ‖g n x‖ ≤ 1 := ae_all_iff.2 hg
  filter_upwards [h2, h3] with x hx hx'
  exact le_of_tendsto hx.norm (.of_forall fun n ↦ hx' _)

omit [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- A bounded measurable function as an element of the unit ball. -/
private theorem memLp_of_norm_le_one {g : α → F} (hg : AEStronglyMeasurable g ν)
    (h : ∀ᵐ x ∂ν, ‖g x‖ ≤ 1) :
    MemLp g 2 ν := MemLp.of_bound hg 1 h

omit [IsFiniteMeasure ν] in
/-- **The Baire step.** If `⟪ψₙ, g⟫` is a Cauchy sequence for every `g` in the unit ball of `L^∞`,
then on a ball of the unit ball the convergence is uniform. -/
private theorem exists_uniform_ball {ψ : ℕ → Lp F 2 ν}
    (h : ∀ g ∈ unitBall F ν, CauchySeq fun n ↦ ⟪ψ n, g⟫) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ g₀ ∈ unitBall F ν, ∃ r > 0, ∀ g ∈ unitBall F ν, ‖g - g₀‖ < r →
      ∀ n ≥ N, |⟪ψ n - ψ N, g⟫| ≤ ε := by
  have hne : Nonempty (unitBall F ν) := ⟨⟨0, by
    filter_upwards [Lp.coeFn_zero F 2 ν] with x hx
    rw [hx]
    simp⟩⟩
  have : CompleteSpace (unitBall F ν) := isClosed_unitBall.completeSpace_coe
  let S : ℕ → Set (unitBall F ν) := fun N ↦ {g | ∀ n ≥ N, |⟪ψ n - ψ N, (g : Lp F 2 ν)⟫| ≤ ε}
  have hS (N : ℕ) : IsClosed (S N) := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      isClosed_le ((continuous_const.inner continuous_subtypeVal).abs) continuous_const
  have hU : ⋃ N, S N = univ := by
    refine eq_univ_of_forall fun g ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (h g g.property) ε hε
    refine mem_iUnion.2 ⟨N, fun n hn ↦ ?_⟩
    rw [inner_sub_left, ← Real.dist_eq]
    exact (hN n hn).le
  obtain ⟨N, g₀, hg₀⟩ := nonempty_interior_of_iUnion_of_closed hS hU
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 isOpen_interior g₀ hg₀
  refine ⟨N, g₀, g₀.property, r, hr, fun g hg hd n hn ↦ ?_⟩
  have h1 : (⟨g, hg⟩ : unitBall F ν) ∈ Metric.ball g₀ r := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    exact hd
  exact interior_subset (hb h1) n hn

omit [CompleteSpace F] in
/-- The pairing of `L²` functions with the indicator of a set in terms of integrals. -/
private theorem exists_test {ψ : Lp F 2 ν} {A : Set α} (hA : MeasurableSet A) :
    ∃ s : Lp F 2 ν, s ∈ unitBall F ν ∧ (∀ᵐ x ∂ν, x ∉ A → s x = 0) ∧
      ⟪ψ, s⟫ = (eLpNorm ψ 1 (ν.restrict A)).toReal := by
  have hi : Integrable ψ (ν.restrict A) := ((Lp.memLp ψ).restrict A).integrable (by norm_num)
  obtain ⟨g, hg, hg1, e⟩ := exists_integral_inner_eq (μ := ν.restrict A) ψ hi
  have hb (x : α) : ‖A.indicator g x‖ ≤ 1 :=
    (norm_indicator_le_norm_self g x).trans (hg1 x)
  have hm := memLp_of_norm_le_one (ν := ν) (hg.indicator hA).aestronglyMeasurable (.of_forall hb)
  refine ⟨hm.toLp, ?_, ?_, ?_⟩
  · filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]
    exact hb x
  · filter_upwards [hm.coeFn_toLp] with x hx hxA
    rw [hx, indicator_of_notMem hxA]
  · rw [← e, L2.inner_def, ← integral_indicator hA]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]
    by_cases hxA : x ∈ A <;> simp [hxA]

/-- Weakly Cauchy sequences on a finite measure space: a bound in `L¹` and uniform integrability,
for the differences from one member of the sequence. -/
private theorem exists_bounds {ψ : ℕ → Lp F 2 ν}
    (h : ∀ g ∈ unitBall F ν, CauchySeq fun n ↦ ⟪ψ n, g⟫) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (∃ C : ℝ, ∀ n ≥ N, (eLpNorm (ψ n - ψ N : Lp F 2 ν) 1 ν).toReal ≤ C) ∧
      ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ A, MeasurableSet A → ν A ≤ δ → ∀ n ≥ N,
        (eLpNorm (ψ n - ψ N : Lp F 2 ν) 1 (ν.restrict A)).toReal ≤ ε := by
  obtain ⟨N, g₀, hg₀, r, hr, hN⟩ := exists_uniform_ball h (half_pos hε)
  have h0 (n : ℕ) (hn : n ≥ N) : |⟪ψ n - ψ N, g₀⟫| ≤ ε / 2 :=
    hN g₀ hg₀ (by rwa [sub_self, norm_zero]) n hn
  refine ⟨N, ?_, ?_⟩
  · -- the bound: move from `g₀` a little towards `s`
    obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ s ∈ unitBall F ν, ‖s - g₀‖ ≤ K := by
      refine ⟨(ν univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal 2).toReal, fun s hs ↦ ?_⟩
      rw [Lp.norm_def]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by simp)
        (measure_ne_top _ _)) ENNReal.ofReal_ne_top) (eLpNorm_le_of_ae_bound
          (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [hs, hg₀, Lp.coeFn_sub s g₀] with x h1 h2 h3
      rw [h3]
      exact (norm_sub_le _ _).trans (by linarith)
    set t : ℝ := min 1 (r / (2 * (|K| + 1)))
    have ht : 0 < t := by positivity
    refine ⟨ε / t + ε / 2, fun n hn ↦ ?_⟩
    obtain ⟨s, hs, -, e⟩ := exists_test (ψ := ψ n - ψ N) MeasurableSet.univ
    rw [Measure.restrict_univ] at e
    rw [← e]
    have hg : g₀ + t • (s - g₀) ∈ unitBall F ν := by
      filter_upwards [hs, hg₀, Lp.coeFn_sub s g₀, Lp.coeFn_smul t (s - g₀),
        Lp.coeFn_add g₀ (t • (s - g₀))] with x h1 h2 h3 h4 h5
      rw [h5, Pi.add_apply, h4, Pi.smul_apply, h3, Pi.sub_apply]
      have e : g₀ x + t • (s x - g₀ x) = (1 - t) • g₀ x + t • s x := by module
      rw [e]
      have ht1 : t ≤ 1 := min_le_left _ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (g₀ x), norm_nonneg (s x)]
    have hd : ‖g₀ + t • (s - g₀) - g₀‖ < r := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      have h1 : ‖s - g₀‖ ≤ |K| + 1 := (hK s hs).trans ((le_abs_self K).trans (by linarith))
      have h2 : t ≤ r / (2 * (|K| + 1)) := min_le_right _ _
      calc t * ‖s - g₀‖ ≤ r / (2 * (|K| + 1)) * (|K| + 1) := by gcongr
        _ = r / 2 := by field_simp
        _ < r := half_lt_self hr
    have h1 := hN _ hg hd n hn
    have h2 := h0 n hn
    rw [inner_add_right, real_inner_smul_right, inner_sub_right] at h1
    set a := ⟪ψ n - ψ N, g₀⟫
    set b := ⟪ψ n - ψ N, s⟫
    rw [abs_le] at h1 h2
    have h3 : t * (b - a) ≤ ε := by linarith [h1.2, h2.1]
    have h4 : b - a ≤ ε / t := by
      rw [le_div_iff₀ ht]
      linarith
    linarith [h2.2]
  · -- uniform integrability: change `g₀` on a small set
    refine ⟨ENNReal.ofReal ((r / 4) ^ 2), ENNReal.ofReal_pos.2 (by positivity),
      fun A hA hAδ n hn ↦ ?_⟩
    obtain ⟨s, hs, hsA, e⟩ := exists_test (ψ := ψ n - ψ N) hA
    rw [← e]
    have hm : MemLp (Aᶜ.indicator g₀) 2 ν := (Lp.memLp g₀).indicator hA.compl.nullMeasurableSet
    set g₁ : Lp F 2 ν := hm.toLp
    have hg₁ : g₁ =ᵐ[ν] Aᶜ.indicator g₀ := hm.coeFn_toLp
    have key (w : Lp F 2 ν) (hw : w ∈ unitBall F ν) (hwA : ∀ᵐ x ∂ν, x ∉ A → w x = 0) :
        |⟪ψ n - ψ N, g₁ + w⟫| ≤ ε / 2 := by
      refine hN _ ?_ ?_ n hn
      · filter_upwards [hg₀, hg₁, hw, hwA, Lp.coeFn_add g₁ w] with x h1 h2 h3 h4 h5
        rw [h5, Pi.add_apply, h2]
        by_cases hx : x ∈ A
        · rw [indicator_of_notMem (not_not.2 hx), zero_add]
          exact h3
        · rw [indicator_of_mem hx, h4 hx, add_zero]
          exact h1
      · have hle : eLpNorm (g₁ + w - g₀ : Lp F 2 ν) 2 ν ≤ ENNReal.ofReal (r / 2) := by
          have h6 : (g₁ + w - g₀ : Lp F 2 ν) =ᵐ[ν]
              A.indicator (g₁ + w - g₀ : Lp F 2 ν) := by
            filter_upwards [hg₁, hwA, Lp.coeFn_add g₁ w, Lp.coeFn_sub (g₁ + w) g₀]
              with x h2 h4 h5 h7
            by_cases hx : x ∈ A
            · rw [indicator_of_mem hx]
            · rw [indicator_of_notMem hx, h7, Pi.sub_apply, h5, Pi.add_apply, h2,
                indicator_of_mem hx, h4 hx, add_zero, sub_self]
          rw [eLpNorm_congr_ae h6, eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet]
          refine (eLpNorm_le_of_ae_bound (C := 2) (Lp.aestronglyMeasurable _).restrict ?_).trans ?_
          · refine ae_restrict_of_ae ?_
            filter_upwards [hg₀, hg₁, hw, hwA, Lp.coeFn_add g₁ w, Lp.coeFn_sub (g₁ + w) g₀]
              with x h1 h2 h3 h4 h5 h7
            rw [h7, Pi.sub_apply, h5, Pi.add_apply, h2]
            by_cases hx : x ∈ A
            · rw [indicator_of_notMem (not_not.2 hx), zero_add]
              exact (norm_sub_le _ _).trans (by linarith)
            · rw [indicator_of_mem hx, h4 hx, add_zero, sub_self, norm_zero]
              norm_num
          · rw [Measure.restrict_apply_univ]
            have h8 : ν A ^ (2 : ℝ≥0∞).toReal⁻¹ ≤ ENNReal.ofReal (r / 4) := by
              refine (ENNReal.rpow_le_rpow hAδ (by simp)).trans_eq ?_
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by simp)]
              congr 1
              simpa using Real.pow_rpow_inv_natCast (x := r / 4) (by positivity) two_ne_zero
            refine (mul_le_mul_left h8 _).trans_eq ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
        rw [Lp.norm_def]
        refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_lt ?_
        rw [ENNReal.toReal_ofReal (by positivity)]
        exact half_lt_self hr
    have h1 := key s hs hsA
    have h2 := key 0 (by
      filter_upwards [Lp.coeFn_zero F 2 ν] with x hx
      rw [hx]
      simp) (by
      filter_upwards [Lp.coeFn_zero F 2 ν] with x hx _
      rw [hx]
      rfl)
    rw [add_zero] at h2
    rw [inner_add_right] at h1
    rw [abs_le] at h1 h2
    linarith [h1.2, h2.1]

end Baire

/-! ### General measure spaces -/

section Transfer

variable {f : ℕ → α → F}

omit [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- A finite measure `h μ` which controls countably many integrable functions. -/
private theorem exists_control (hfm : ∀ n, StronglyMeasurable (f n))
    (hf : ∀ n, Integrable (f n) μ) :
    ∃ (h : α → ℝ≥0∞) (c : ℕ → ℝ≥0), Measurable h ∧ ∫⁻ x, h x ∂μ ≠ ⊤ ∧ (∀ n, 0 < c n) ∧
      ∀ n x, c n * ‖f n x‖ₑ ≤ h x := by
  obtain ⟨c, hc, hlt⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable one_ne_zero
    (fun n ↦ ∫⁻ x, ‖f n x‖ₑ ∂μ) fun n ↦ (hf n).2.ne
  refine ⟨fun x ↦ ∑' n, c n * ‖f n x‖ₑ, c, ?_, ?_, hc, fun n x ↦
    le_tsum (fun n ↦ (c n : ℝ≥0∞) * ‖f n x‖ₑ) n⟩
  · exact Measurable.tsum fun n ↦ (hfm n).eNorm.const_mul _
  · rw [lintegral_tsum fun n ↦ ((hfm n).eNorm.const_mul _).aemeasurable]
    refine ne_of_lt (lt_of_eq_of_lt (tsum_congr fun n ↦ ?_) (hlt.trans ENNReal.one_lt_top))
    rw [lintegral_const_mul _ (hfm n).eNorm, mul_comm]

omit [CompleteSpace F] in
/-- Integrals of the normalised functions with respect to the controlling measure. -/
private theorem withDensity_identities {h : α → ℝ≥0∞} (hh : Measurable h)
    (hht : ∀ᵐ x ∂μ, h x < ⊤) {w : α → F} (hw : StronglyMeasurable w)
    (h0 : ∀ x, h x = 0 → w x = 0) :
    (∀ A, MeasurableSet A → eLpNorm (fun x ↦ (h x).toReal⁻¹ • w x) 1
        ((μ.withDensity h).restrict A) = eLpNorm w 1 (μ.restrict A)) ∧
      ∀ g : α → F, ∫ x, ⟪(h x).toReal⁻¹ • w x, g x⟫ ∂μ.withDensity h = ∫ x, ⟪w x, g x⟫ ∂μ := by
  have hm : StronglyMeasurable fun x ↦ (h x).toReal⁻¹ • w x :=
    hh.ennreal_toReal.inv.stronglyMeasurable.smul hw
  constructor
  · intro A hA
    rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hw.aestronglyMeasurable, restrict_withDensity hA,
      lintegral_withDensity_eq_lintegral_mul _ hh hm.eNorm]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hht] with x hx
    rcases eq_or_ne (h x) 0 with hx0 | hx0
    · simp [hx0, h0 x hx0]
    · have hp : 0 < (h x).toReal := ENNReal.toReal_pos hx0 hx.ne
      rw [Pi.mul_apply, eNorm_smul, ← mul_assoc, ← ofReal_norm (h x).toReal⁻¹,
        Real.norm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos hp,
        ENNReal.ofReal_toReal hx.ne, ENNReal.mul_inv_cancel hx0 hx.ne, one_mul]
  · intro g
    rw [integral_withDensity_eq_integral_toReal_smul hh hht]
    refine integral_congr_ae ?_
    filter_upwards [hht] with x hx
    rcases eq_or_ne (h x) 0 with hx0 | hx0
    · simp [hx0, h0 x hx0]
    · have hp : 0 < (h x).toReal := ENNReal.toReal_pos hx0 hx.ne
      rw [real_inner_smul_left, smul_eq_mul, mul_inv_cancel_left₀ hp.ne']

/-- The bounds of the Vitali–Hahn–Saks theorem in terms of a controlling measure, for strongly
measurable functions. -/
private theorem exists_control_bounds (hfm : ∀ n, StronglyMeasurable (f n))
    (hf : ∀ n, Integrable (f n) μ)
    (hw : ∀ g : α → F, StronglyMeasurable g → (∀ x, ‖g x‖ ≤ 1) →
      CauchySeq fun n ↦ ∫ x, ⟪f n x, g x⟫ ∂μ) :
    (∃ C : ℝ≥0, ∀ n, eLpNorm (f n) 1 μ ≤ C) ∧
      ∃ h : α → ℝ≥0∞, Measurable h ∧ ∫⁻ x, h x ∂μ ≠ ⊤ ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
        ∀ A, MeasurableSet A → ∫⁻ x in A, h x ∂μ ≤ δ → ∀ n, eLpNorm (f n) 1 (μ.restrict A) ≤ ε := by
  obtain ⟨h, c, hh, hhi, hc, hle⟩ := exists_control hfm hf
  have hht : ∀ᵐ x ∂μ, h x < ⊤ := ae_lt_top hh hhi
  have h0 (n : ℕ) (x : α) (hx : h x = 0) : f n x = 0 := by
    have h1 := hle n x
    rw [hx, nonpos_iff_eq_zero, mul_eq_zero] at h1
    exact eNorm_eq_zero.1 (h1.resolve_left (ENNReal.coe_ne_zero.2 (hc n).ne'))
  set ν := μ.withDensity h with hν
  have hνA {A : Set α} (hA : MeasurableSet A) : ν A = ∫⁻ x in A, h x ∂μ := withDensity_apply _ hA
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hhi
  have hht' : ∀ᵐ x ∂ν, h x < ⊤ := withDensity_absolutelyContinuous μ h hht
  let φ : ℕ → α → F := fun n x ↦ (h x).toReal⁻¹ • f n x
  have hφm (n : ℕ) : StronglyMeasurable (φ n) :=
    hh.ennreal_toReal.inv.stronglyMeasurable.smul (hfm n)
  have hφ (n : ℕ) : MemLp (φ n) 2 ν := by
    refine MemLp.of_bound (hφm n).aestronglyMeasurable ((c n : ℝ)⁻¹) ?_
    filter_upwards [hht'] with x hx
    have hcn : (0 : ℝ) < c n := hc n
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have h1 : (c n : ℝ) * ‖f n x‖ ≤ (h x).toReal := by
      have h2 := ENNReal.toReal_mono hx.ne (hle n x)
      rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] at h2
    rcases (ENNReal.toReal_nonneg (a := h x)).eq_or_lt with h2 | h2
    · rw [← h2, inv_zero, zero_mul]
      positivity
    · rw [inv_mul_le_iff₀ h2, ← div_eq_mul_inv, le_div_iff₀ hcn, mul_comm]
      exact h1
  let ψ : ℕ → Lp F 2 ν := fun n ↦ (hφ n).toLp
  have hψ (n : ℕ) : ψ n =ᵐ[ν] φ n := (hφ n).coeFn_toLp
  have hcau : ∀ g ∈ unitBall F ν, CauchySeq fun n ↦ ⟪ψ n, g⟫ := by
    intro g hg
    have hgm : StronglyMeasurable g := Lp.stronglyMeasurable g
    let g' : α → F := {x | ‖g x‖ ≤ 1}.indicator g
    have hg' : StronglyMeasurable g' :=
      hgm.indicator (measurableSet_le hgm.norm.measurable measurable_const)
    have e1 (x : α) (hx : ‖g x‖ ≤ 1) : g' x = g x := indicator_of_mem (s := {x | ‖g x‖ ≤ 1}) hx _
    have e2 (x : α) (hx : ¬‖g x‖ ≤ 1) : g' x = 0 :=
      indicator_of_notMem (s := {x | ‖g x‖ ≤ 1}) hx _
    have h1 := hw g' hg' fun x ↦ by
      by_cases hx : ‖g x‖ ≤ 1
      · rw [e1 x hx]
        exact hx
      · rw [e2 x hx, norm_zero]
        exact zero_le_one
    refine (congrArg CauchySeq (funext fun n ↦ ?_)).mp h1
    rw [← (withDensity_identities hh hht (hfm n) (h0 n)).2 g', L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ n, hg] with x hx hx'
    rw [hx, e1 x hx']
  have hdiff (n N : ℕ) {A : Set α} (hA : MeasurableSet A) :
      eLpNorm (ψ n - ψ N : Lp F 2 ν) 1 (ν.restrict A) = eLpNorm (f n - f N) 1 (μ.restrict A) := by
    rw [← (withDensity_identities hh hht ((hfm n).sub (hfm N)) fun x hx ↦ by
      rw [Pi.sub_apply, h0 n x hx, h0 N x hx, sub_zero]).1 A hA]
    refine eLpNorm_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hψ n, hψ N, Lp.coeFn_sub (ψ n) (ψ N)] with x h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2, Pi.sub_apply, smul_sub]
  have hfin (n N : ℕ) (A : Set α) : eLpNorm (f n - f N) 1 (μ.restrict A) ≠ ⊤ :=
    (memLp_one_iff_integrable.2 (((hf n).sub (hf N)).restrict (s := A))).eLpNorm_ne_top
  have htri (n N : ℕ) (A : Set α) : eLpNorm (f n) 1 (μ.restrict A) ≤
      eLpNorm (f n - f N) 1 (μ.restrict A) + eLpNorm (f N) 1 (μ.restrict A) := by
    conv_lhs => rw [← sub_add_cancel (f n) (f N)]
    exact eLpNorm_add_le le_rfl
  refine ⟨?_, h, hh, hhi, fun ε hε ↦ ?_⟩
  · obtain ⟨N, ⟨C, hC⟩, -⟩ := exists_bounds hcau one_pos
    let a : ℕ → ℝ≥0 := fun n ↦ (eLpNorm (f n) 1 μ).toNNReal
    have ha (n : ℕ) : eLpNorm (f n) 1 μ = a n :=
      (ENNReal.coe_toNNReal (memLp_one_iff_integrable.2 (hf n)).eLpNorm_ne_top).symm
    refine ⟨C.toNNReal + ∑ i ∈ Finset.range (N + 1), a i, fun n ↦ ?_⟩
    have hsum {i : ℕ} (hi : i ≤ N) : a i ≤ ∑ i ∈ Finset.range (N + 1), a i :=
      Finset.single_le_sum (f := a) (fun _ _ ↦ zero_le) (Finset.mem_range.2 (by omega))
    rcases le_total n N with hn | hn
    · rw [ha]
      exact ENNReal.coe_le_coe.2 ((hsum hn).trans le_add_self)
    · have h1 := htri n N univ
      have h2 := hC n hn
      have h3 := hdiff n N .univ
      rw [Measure.restrict_univ] at h1 h3
      rw [h3, Measure.restrict_univ] at h2
      refine h1.trans ?_
      rw [ENNReal.coe_add, ha N]
      refine add_le_add ?_ (ENNReal.coe_le_coe.2 (hsum le_rfl))
      have h4 := hfin n N univ
      rw [Measure.restrict_univ] at h4
      exact (ENNReal.ofReal_toReal h4).symm.trans_le (ENNReal.ofReal_le_ofReal h2)
  · wlog hεt : ε ≠ ⊤ generalizing ε
    · obtain ⟨δ, hδ, h1⟩ := this 1 one_pos ENNReal.one_ne_top
      refine ⟨δ, hδ, fun A hA hAδ n ↦ ?_⟩
      rw [not_not.1 hεt]
      exact le_top
    have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    have hε2t : ε / 2 ≠ ⊤ := ENNReal.div_ne_top hεt two_ne_zero
    obtain ⟨N, -, δ, hδ, hN⟩ := exists_bounds hcau (ENNReal.toReal_pos hε2.ne' hε2t)
    -- the members up to `N` are controlled directly
    let c' : ℝ≥0 := (Finset.range (N + 1)).inf' ⟨0, by simp⟩ c
    have hc' : 0 < c' := (Finset.lt_inf'_iff _).2 fun n _ ↦ hc n
    have hsmall (n : ℕ) (hn : n ≤ N) {A : Set α} (hA : MeasurableSet A)
        (hAδ : ∫⁻ x in A, h x ∂μ ≤ c' * (ε / 2)) : eLpNorm (f n) 1 (μ.restrict A) ≤ ε / 2 := by
      have h1 : c' ≤ c n := Finset.inf'_le _ (Finset.mem_range.2 (by omega))
      have h2 : (c' : ℝ≥0∞) * eLpNorm (f n) 1 (μ.restrict A) ≤ c' * (ε / 2) := by
        refine le_trans ?_ hAδ
        rw [eLpNorm_one_eq_lintegral_eNorm (hfm n).aestronglyMeasurable,
          ← lintegral_const_mul _ (hfm n).eNorm]
        exact lintegral_mono fun x ↦ (mul_le_mul_left (ENNReal.coe_le_coe.2 h1) _).trans (hle n x)
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.2 hc'.ne') ENNReal.coe_ne_top).1 h2
    refine ⟨min δ (c' * (ε / 2)), lt_min hδ (ENNReal.mul_pos (ENNReal.coe_ne_zero.2 hc'.ne')
      hε2.ne'), fun A hA hAδ n ↦ ?_⟩
    have h1 := hsmall N le_rfl hA (hAδ.trans (min_le_right _ _))
    rcases le_total n N with hn | hn
    · exact (hsmall n hn hA (hAδ.trans (min_le_right _ _))).trans ENNReal.half_le_self
    · have h2 := hN A hA ((hνA hA).trans_le (hAδ.trans (min_le_left _ _))) n hn
      rw [hdiff n N hA] at h2
      have h3 := (ENNReal.toReal_le_toReal (hfin n N A) hε2t).1 h2
      exact (htri n N A).trans ((add_le_add h3 h1).trans_eq (ENNReal.add_halves ε))

/-- The bounds of the Vitali–Hahn–Saks theorem in terms of a controlling measure. -/
private theorem TendstoWeakL1.exists_control_bounds {f₀ : α → F} (h : TendstoWeakL1 f f₀ μ)
    (hf : ∀ n, Integrable (f n) μ) :
    (∃ C : ℝ≥0, ∀ n, eLpNorm (f n) 1 μ ≤ C) ∧
      ∃ h : α → ℝ≥0∞, Measurable h ∧ ∫⁻ x, h x ∂μ ≠ ⊤ ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
        ∀ A, MeasurableSet A → ∫⁻ x in A, h x ∂μ ≤ δ → ∀ n, eLpNorm (f n) 1 (μ.restrict A) ≤ ε := by
  let f' : ℕ → α → F := fun n ↦ (hf n).1.mk (f n)
  have e (n : ℕ) : f n =ᵐ[μ] f' n := (hf n).1.ae_eq_mk
  obtain ⟨⟨C, hC⟩, w, hw, hwi, hb⟩ := PDEResLib.exists_control_bounds (f := f')
    (fun n ↦ (hf n).1.stronglyMeasurable_mk) (fun n ↦ (hf n).congr (e n)) fun g hg hg1 ↦ by
      refine (congrArg CauchySeq (funext fun n ↦ ?_)).mp (h g hg hg1).cauchySeq
      refine integral_congr_ae ?_
      filter_upwards [e n] with x hx
      rw [hx]
  refine ⟨⟨C, fun n ↦ (eLpNorm_congr_ae (e n)).trans_le (hC n)⟩, w, hw, hwi, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, h1⟩ := hb ε hε
  exact ⟨δ, hδ, fun A hA hAδ n ↦
    (eLpNorm_congr_ae (ae_restrict_of_ae (e n))).trans_le (h1 A hA hAδ n)⟩

namespace TendstoWeakL1

variable {f₀ : α → F}

/-- **Weakly convergent sequences in `L¹` are bounded and uniformly integrable**
(Vitali–Hahn–Saks). -/
theorem uniformIntegrable (h : TendstoWeakL1 f f₀ μ) (hf : ∀ n, Integrable (f n) μ) :
    UniformIntegrable f 1 μ := by
  obtain ⟨⟨C, hC⟩, w, hw, hwi, hb⟩ := h.exists_control_bounds hf
  refine ⟨unifIntegrable_iff'.2 fun ε hε ↦ ?_, (iSup_le hC).trans_lt ENNReal.coe_lt_top⟩
  obtain ⟨δ, hδ, h1⟩ := hb ε hε
  obtain ⟨η, hη, h2⟩ := exists_pos_setLIntegral_lt_of_measure_lt hwi hδ.ne'
  obtain ⟨η', hη', hlt⟩ := exists_between hη
  exact ⟨η', hη', fun n A hA hAη ↦ h1 A hA (h2 A (hAη.trans_lt hlt)).le n⟩

/-- **Weakly convergent sequences in `L¹` are uniformly tight.** -/
theorem unifTight (h : TendstoWeakL1 f f₀ μ) (hf : ∀ n, Integrable (f n) μ) :
    UnifTight f 1 μ := by
  obtain ⟨-, w, hw, hwi, hb⟩ := h.exists_control_bounds hf
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := hb ε hε
  obtain ⟨s, hs, hμs, hsδ⟩ := exists_setLIntegral_compl_lt hwi hδ.ne'
  refine ⟨s, hμs.ne, fun n ↦ ?_⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.compl.nullMeasurableSet]
  exact h1 sᶜ hs.compl hsδ.le n

end TendstoWeakL1

/-! ### The criterion -/

omit [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- A sequence in `L¹` is uniformly integrable and tight if this holds for a further subsequence of
every subsequence. -/
theorem uniformIntegrable_and_unifTight_of_subseq (hf : ∀ n, Integrable (f n) μ)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      UniformIntegrable (fun n ↦ f (φ (ψ n))) 1 μ ∧ UnifTight (fun n ↦ f (φ (ψ n))) 1 μ) :
    UniformIntegrable f 1 μ ∧ UnifTight f 1 μ := by
  have hfin (n : ℕ) : eLpNorm (f n) 1 μ ≠ ⊤ := (memLp_one_iff_integrable.2 (hf n)).eLpNorm_ne_top
  -- the bound in `L¹`
  have hb : ∃ C : ℕ, ∀ᶠ n in atTop, eLpNorm (f n) 1 μ ≤ C := by
    by_contra! H
    obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently
      (P := fun k n ↦ (k : ℝ≥0∞) < eLpNorm (f n) 1 μ) H
    obtain ⟨ψ, hψ, hU, -⟩ := h φ hφ
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hU.iSup_eLpNorm_lt.ne
    have h1 : (k : ℝ≥0∞) ≤ ψ k := by exact_mod_cast hψ.le_apply
    exact absurd ((hk.trans_le h1).trans (hP (ψ k)))
      (not_lt.2 (le_iSup (fun n ↦ eLpNorm (f (φ (ψ n))) 1 μ) k))
  -- uniform integrability
  have hu : ∀ ε : ℝ≥0∞, 0 < ε → ∃ k : ℕ, ∀ᶠ n in atTop, ∀ A, MeasurableSet A →
      μ A ≤ (k + 1 : ℝ≥0∞)⁻¹ → eLpNorm (f n) 1 (μ.restrict A) ≤ ε := by
    intro ε hε
    by_contra! H
    obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently
      (P := fun k n ↦ ∃ A, MeasurableSet A ∧ μ A ≤ (k + 1 : ℝ≥0∞)⁻¹ ∧
        ε < eLpNorm (f n) 1 (μ.restrict A)) H
    obtain ⟨ψ, hψ, hU, -⟩ := h φ hφ
    obtain ⟨δ, hδ, h1⟩ := unifIntegrable_iff'.1 hU.unifIntegrable ε hε
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
    obtain ⟨A, hA, hAμ, hlt⟩ := hP (ψ k)
    refine absurd (h1 k A hA (hAμ.trans (le_trans ?_ hk.le))) (not_le.2 hlt)
    have h2 : (k : ℝ≥0∞) ≤ ψ k := by exact_mod_cast hψ.le_apply
    exact ENNReal.inv_le_inv.2 (h2.trans le_self_add)
  have hUI : UnifIntegrable f 1 μ := by
    refine unifIntegrable_iff'.2 fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := hu ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 hk
    obtain ⟨δ, hδ, h1⟩ := unifIntegrable_iff'.1 (unifIntegrable_finite (ι := Fin N) le_rfl
      ENNReal.one_ne_top fun i ↦ memLp_one_iff_integrable.2 (hf i)) ε hε
    refine ⟨min δ (k + 1 : ℝ≥0∞)⁻¹, lt_min hδ (ENNReal.inv_pos.2 (by finiteness)),
      fun n A hA hAδ ↦ ?_⟩
    rcases lt_or_ge n N with hn | hn
    · exact h1 ⟨n, hn⟩ A hA (hAδ.trans (min_le_left _ _))
    · exact hN n hn A hA (hAδ.trans (min_le_right _ _))
  have hbd : ⨆ n, eLpNorm (f n) 1 μ < ⊤ := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨N, hN⟩ := eventually_atTop.1 hC
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (b := C + ∑ i ∈ Finset.range N, eLpNorm (f i) 1 μ)
      (ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top C, ENNReal.sum_lt_top.2 fun i _ ↦
        (hfin i).lt_top⟩)
    rcases lt_or_ge n N with hn | hn
    · exact (Finset.single_le_sum (f := fun i ↦ eLpNorm (f i) 1 μ) (fun _ _ ↦ zero_le)
        (Finset.mem_range.2 hn)).trans le_add_self
    · exact (hN n hn).trans le_self_add
  refine ⟨⟨hUI, hbd⟩, ?_⟩
  -- tightness: exhaust the carrier of the sequence by sets of finite measure
  let f' : ℕ → α → F := fun n ↦ (hf n).1.mk (f n)
  have ef (n : ℕ) : f n =ᵐ[μ] f' n := (hf n).1.ae_eq_mk
  obtain ⟨w, c, hw, hwi, hc, hle⟩ := exists_control (f := f')
    (fun n ↦ (hf n).1.stronglyMeasurable_mk) (fun n ↦ (hf n).congr (ef n))
  let T : ℕ → Set α := fun k ↦ {x | (k + 1 : ℝ≥0∞)⁻¹ ≤ w x}
  have hT (k : ℕ) : MeasurableSet (T k) := measurableSet_le measurable_const hw
  have hTμ (k : ℕ) : μ (T k) < ⊤ :=
    (meas_ge_le_lintegral_div hw.aemeasurable (ENNReal.inv_ne_zero.2 (by finiteness))
      (ENNReal.inv_ne_top.2 (by simp))).trans_lt
        (ENNReal.div_lt_top hwi (ENNReal.inv_ne_zero.2 (by finiteness)))
  have hTm : Monotone T := fun i j hij x (hx : _ ≤ w x) ↦
    le_trans (ENNReal.inv_le_inv.2 (by gcongr)) hx
  have ht : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ k : ℕ, ∀ᶠ n in atTop, eLpNorm (f n) 1 (μ.restrict (T k)ᶜ) ≤ ε := by
    intro ε hε
    by_contra! H
    obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently
      (P := fun k n ↦ ε < eLpNorm (f n) 1 (μ.restrict (T k)ᶜ)) H
    obtain ⟨ψ, hψ, hU, hUT⟩ := h φ hφ
    have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    obtain ⟨δ, hδ, h1⟩ := unifIntegrable_iff'.1 hU.unifIntegrable (ε / 2) hε2
    obtain ⟨s, hs, hμs, hsε⟩ := hUT.exists_measurableSet_indicator hε2.ne'
    -- the part of `s` in the carrier is covered by the sets `T k` up to a small set
    have hlim : Tendsto (fun k ↦ μ ((s ∩ {x | 0 < w x}) \ T k)) atTop (𝓝 0) := by
      have h2 : ⋂ k, (s ∩ {x | 0 < w x}) \ T k = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx ↦ ?_
        rw [mem_iInter] at hx
        obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (hx 0).1.2.ne'
        refine (hx k).2 (le_trans (ENNReal.inv_le_inv.2 le_self_add) hk.le)
      have h3 := tendsto_measure_iInter_atTop (μ := μ) (s := fun k ↦ (s ∩ {x | 0 < w x}) \ T k)
        (fun k ↦ ((hs.inter (measurableSet_lt measurable_const hw)).diff (hT k)).nullMeasurableSet)
        (fun i j hij ↦ sdiff_subset_sdiff_right (hTm hij))
          ⟨0, ((measure_mono (sdiff_subset.trans inter_subset_left)).trans_lt hμs).ne⟩
      rw [h2, measure_empty] at h3
      exact h3
    obtain ⟨k, hk⟩ := (hlim.eventually (ge_mem_nhds hδ)).exists
    refine absurd ?_ (not_le.2 (hP (ψ k)))
    have hsub : (T (ψ k))ᶜ ⊆ (T k)ᶜ := compl_subset_compl.2 (hTm hψ.le_apply)
    have h3 := h1 k _ ((hs.inter (measurableSet_lt measurable_const hw)).diff (hT k)) hk
    have h4 := hsε k
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.compl.nullMeasurableSet] at h4
    set g := f (φ (ψ k))
    have hg : AEStronglyMeasurable g μ := (hf _).1
    rw [eLpNorm_one_eq_lintegral_eNorm hg.restrict] at h3 h4 ⊢
    -- outside the carrier the functions vanish
    have h5 : ∀ᵐ x ∂μ, w x = 0 → g x = 0 := by
      filter_upwards [ef (φ (ψ k))] with x hx hx0
      have h6 := hle (φ (ψ k)) x
      rw [hx0, nonpos_iff_eq_zero, mul_eq_zero] at h6
      change f (φ (ψ k)) x = 0
      rw [hx]
      exact eNorm_eq_zero.1 (h6.resolve_left (ENNReal.coe_ne_zero.2 (hc _).ne'))
    calc ∫⁻ x in (T (ψ k))ᶜ, ‖g x‖ₑ ∂μ
        ≤ ∫⁻ x in ((s ∩ {x | 0 < w x}) \ T k) ∪ sᶜ, ‖g x‖ₑ ∂μ := by
          rw [← lintegral_indicator (hT _).compl, ← lintegral_indicator
            (((hs.inter (measurableSet_lt measurable_const hw)).diff (hT k)).union hs.compl)]
          refine lintegral_mono_ae ?_
          filter_upwards [h5] with x hx
          by_cases h0 : g x = 0
          · simp [indicator_apply, h0]
          · by_cases hxT : x ∈ (T (ψ k))ᶜ
            · have hxw : 0 < w x := pos_iff_ne_zero.2 fun h7 ↦ h0 (hx h7)
              rw [indicator_of_mem hxT, indicator_of_mem]
              by_cases hxs : x ∈ s
              · exact .inl ⟨⟨hxs, hxw⟩, hsub hxT⟩
              · exact .inr hxs
            · rw [indicator_of_notMem hxT]
              exact zero_le
      _ ≤ ε / 2 + ε / 2 := (lintegral_union_le _ _ _).trans (add_le_add h3 h4)
      _ = ε := ENNReal.add_halves ε
  intro ε hε
  obtain ⟨k, hk⟩ := ht ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hk
  obtain ⟨s, hs, hμs, h1⟩ := (unifTight_finite (ι := Fin N) ENNReal.one_ne_top fun i ↦
    memLp_one_iff_integrable.2 (hf i)).exists_measurableSet_indicator hε.ne'
  refine ⟨s ∪ T k, (measure_union_lt_top hμs (hTμ k)).ne, fun n ↦ ?_⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (hs.union (hT k)).compl.nullMeasurableSet]
  rcases lt_or_ge n N with hn | hn
  · refine le_trans ?_ (h1 ⟨n, hn⟩)
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.compl.nullMeasurableSet]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono (compl_subset_compl.2 subset_union_left)
      le_rfl)
  · exact (eLpNorm_mono_measure _ (Measure.restrict_mono (compl_subset_compl.2 subset_union_right)
      le_rfl)).trans (hN n hn)

/-- **The Dunford–Pettis criterion**: a sequence in `L¹` is uniformly integrable (and bounded) and
uniformly tight if and only if every subsequence has a further subsequence which converges weakly in
`L¹`. -/
theorem forall_subseq_tendstoWeakL1_iff (hf : ∀ n, Integrable (f n) μ) :
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (f₀ : α → F), StrictMono ψ ∧ Integrable f₀ μ ∧
      TendstoWeakL1 (fun n ↦ f (φ (ψ n))) f₀ μ) ↔
        UniformIntegrable f 1 μ ∧ UnifTight f 1 μ := by
  constructor
  · intro h
    refine uniformIntegrable_and_unifTight_of_subseq hf fun φ hφ ↦ ?_
    obtain ⟨ψ, f₀, hψ, -, hw⟩ := h φ hφ
    exact ⟨ψ, hψ, hw.uniformIntegrable fun n ↦ hf _, hw.unifTight fun n ↦ hf _⟩
  · rintro ⟨hU, hT⟩ φ -
    refine exists_subseq_tendstoWeakL1 (f := fun n ↦ f (φ n))
      ⟨unifIntegrable_iff'.2 fun ε hε ↦ ?_, ?_⟩ fun ε hε ↦ ?_
    · obtain ⟨δ, hδ, h1⟩ := unifIntegrable_iff'.1 hU.unifIntegrable ε hε
      exact ⟨δ, hδ, fun n ↦ h1 _⟩
    · exact (iSup_le fun n ↦ le_iSup (fun n ↦ eLpNorm (f n) 1 μ) (φ n)).trans_lt
        hU.iSup_eLpNorm_lt
    · obtain ⟨s, hs, h1⟩ := hT ε hε
      exact ⟨s, hs, fun n ↦ h1 _⟩

end Transfer

end PDEResLib
