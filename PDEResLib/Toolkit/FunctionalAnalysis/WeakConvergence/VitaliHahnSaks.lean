import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.DunfordPettis
import PDEResLib.Toolkit.MeasureTheory.Lp.UniformIntegrability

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

omit [CompleteSpace F] in
/-- An element of the unit ball of `L^∞` which is carried by `A` has `L²` norm at most
`ν(A)^{1/2}`. -/
private theorem norm_sq_le_of_mem_unitBall {g : Lp F 2 ν} (hg : g ∈ unitBall F ν) {A : Set α}
    (hA : MeasurableSet A) (h0 : ∀ᵐ x ∂ν, x ∉ A → g x = 0) : ‖g‖ ^ 2 ≤ ν.real A := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator_one hA]
  refine integral_mono_ae (L2.integrable_inner g g) ((integrable_const 1).indicator hA) ?_
  filter_upwards [hg, h0] with x h1 h2
  by_cases hx : x ∈ A
  · simpa [hx, real_inner_self_eq_norm_sq] using h1
  · simp [hx, h2 hx]

/-- Weakly Cauchy sequences on a finite measure space: a bound in `L¹` for the differences from
one member of the sequence. -/
private theorem exists_bound {ψ : ℕ → Lp F 2 ν}
    (h : ∀ g ∈ unitBall F ν, CauchySeq fun n ↦ ⟪ψ n, g⟫) :
    ∃ N : ℕ, ∃ C : ℝ, ∀ n ≥ N, (eLpNorm (ψ n - ψ N : Lp F 2 ν) 1 ν).toReal ≤ C := by
  obtain ⟨N, g₀, hg₀, r, hr, hN⟩ := exists_uniform_ball h one_pos
  set K : ℝ := √(ν.real univ)
  have hK {g : Lp F 2 ν} (hg : g ∈ unitBall F ν) : ‖g‖ ≤ K :=
    Real.le_sqrt_of_sq_le (norm_sq_le_of_mem_unitBall hg .univ (by simp))
  -- move from `g₀` a little towards `s`
  set t : ℝ := min 1 (r / (2 * (2 * K + 1)))
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  refine ⟨N, 2 / t + 1, fun n hn ↦ ?_⟩
  obtain ⟨s, hs, -, e⟩ := exists_test (ψ := ψ n - ψ N) MeasurableSet.univ
  rw [Measure.restrict_univ] at e
  rw [← e]
  have hg : g₀ + t • (s - g₀) ∈ unitBall F ν := by
    filter_upwards [hs, hg₀, Lp.coeFn_sub s g₀, Lp.coeFn_smul t (s - g₀),
      Lp.coeFn_add g₀ (t • (s - g₀))] with x h1 h2 h3 h4 h5
    rw [h5, Pi.add_apply, h4, Pi.smul_apply, h3, Pi.sub_apply]
    simpa using (convex_closedBall (0 : F) 1).add_smul_sub_mem (by simpa using h2)
      (by simpa using h1) ⟨ht.le, ht1⟩
  have hd : ‖g₀ + t • (s - g₀) - g₀‖ < r := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    calc t * ‖s - g₀‖ ≤ r / (2 * (2 * K + 1)) * (2 * K + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith [norm_sub_le s g₀, hK hs, hK hg₀]
      _ = r / 2 := by
          have : 2 * K + 1 ≠ 0 := by positivity
          field_simp
      _ < r := half_lt_self hr
  have h1 := abs_le.1 (hN _ hg hd n hn)
  have h2 := abs_le.1 (hN g₀ hg₀ (by rwa [sub_self, norm_zero]) n hn)
  rw [inner_add_right, real_inner_smul_right, inner_sub_right] at h1
  have h3 : ⟪ψ n - ψ N, s⟫ - ⟪ψ n - ψ N, g₀⟫ ≤ 2 / t := by
    rw [le_div_iff₀ ht]
    linarith
  linarith

/-- Weakly Cauchy sequences on a finite measure space: uniform integrability of the differences
from one member of the sequence. -/
private theorem exists_small {ψ : ℕ → Lp F 2 ν}
    (h : ∀ g ∈ unitBall F ν, CauchySeq fun n ↦ ⟪ψ n, g⟫) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ A, MeasurableSet A → ν A ≤ δ → ∀ n ≥ N,
      (eLpNorm (ψ n - ψ N : Lp F 2 ν) 1 (ν.restrict A)).toReal ≤ ε := by
  obtain ⟨N, g₀, hg₀, r, hr, hN⟩ := exists_uniform_ball h (half_pos hε)
  refine ⟨N, ENNReal.ofReal ((r / 4) ^ 2), ENNReal.ofReal_pos.2 (by positivity),
    fun A hA hAδ n hn ↦ ?_⟩
  have hsmall {w : Lp F 2 ν} (hw : w ∈ unitBall F ν) (hwA : ∀ᵐ x ∂ν, x ∉ A → w x = 0) :
      ‖w‖ ≤ r / 4 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    exact (norm_sq_le_of_mem_unitBall hw hA hwA).trans
      (ENNReal.toReal_le_of_le_ofReal (by positivity) hAδ)
  obtain ⟨s, hs, hsA, e⟩ := exists_test (ψ := ψ n - ψ N) hA
  rw [← e]
  -- replace `g₀` on `A` by `w`
  set a : Lp F 2 ν := ((Lp.memLp g₀).indicator hA.nullMeasurableSet).toLp
  have ha : a =ᵐ[ν] A.indicator g₀ := MemLp.coeFn_toLp _
  have haA : ∀ᵐ x ∂ν, x ∉ A → a x = 0 := by
    filter_upwards [ha] with x h1 hx
    rw [h1, indicator_of_notMem hx]
  have ha1 : ∀ᵐ x ∂ν, ‖a x‖ ≤ 1 := by
    filter_upwards [ha, hg₀] with x h1 h2
    rw [h1]
    exact (norm_indicator_le_norm_self _ _).trans h2
  have key {w : Lp F 2 ν} (hw : w ∈ unitBall F ν) (hwA : ∀ᵐ x ∂ν, x ∉ A → w x = 0) :
      |⟪ψ n - ψ N, g₀ + (w - a)⟫| ≤ ε / 2 := by
    refine hN _ ?_ ?_ n hn
    · filter_upwards [hg₀, ha, hw, hwA, Lp.coeFn_add g₀ (w - a), Lp.coeFn_sub w a]
        with x h1 h2 h3 h4 h5 h6
      rw [h5, Pi.add_apply, h6, Pi.sub_apply, h2]
      by_cases hx : x ∈ A
      · simpa [hx] using h3
      · simpa [hx, h4 hx] using h1
    · rw [add_sub_cancel_left]
      linarith [norm_sub_le w a, hsmall hw hwA, hsmall ha1 haA]
  have h0 : ∀ᵐ x ∂ν, (0 : Lp F 2 ν) x = 0 := Lp.coeFn_zero F 2 ν
  have h1 := abs_le.1 (key hs hsA)
  have h2 := abs_le.1 (key (h0.mono fun x hx ↦ (congrArg norm hx).trans_le (by simp))
    (h0.mono fun x hx _ ↦ hx))
  rw [inner_add_right, inner_sub_right] at h1 h2
  rw [inner_zero_right] at h2
  linarith

/-- Weakly Cauchy sequences on a finite measure space are uniformly integrable. -/
private theorem uniformIntegrable_of_cauchySeq_inner {ψ : ℕ → Lp F 2 ν}
    (h : ∀ g ∈ unitBall F ν, CauchySeq fun n ↦ ⟪ψ n, g⟫) :
    UniformIntegrable (fun n ↦ ψ n) 1 ν := by
  have hL (g : Lp F 2 ν) : MemLp g 1 ν := (Lp.memLp g).mono_exponent (by norm_num)
  have htri (n N : ℕ) (A : Set α) : eLpNorm (ψ n) 1 (ν.restrict A) ≤
      eLpNorm (ψ n - ψ N : Lp F 2 ν) 1 (ν.restrict A) + eLpNorm (ψ N) 1 (ν.restrict A) := by
    have e : ψ n =ᵐ[ν] (ψ n - ψ N : Lp F 2 ν) + ψ N := by
      simpa using Lp.coeFn_add (ψ n - ψ N) (ψ N)
    exact (eLpNorm_congr_ae (ae_restrict_of_ae e)).trans_le (eLpNorm_add_le le_rfl)
  constructor
  · refine unifIntegrable_of_eventually le_rfl ENNReal.one_ne_top (fun n ↦ hL _) fun ε hε ↦ ?_
    obtain ⟨η, hη, hηε⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.half_pos hε.ne')
    have hη0 : 0 < η := ENNReal.ofReal_pos.1 hηε.1
    obtain ⟨N, δ, hδ, hN⟩ := exists_small h hη0
    obtain ⟨δ', hδ', h1⟩ := unifIntegrable_iff'.1 (unifIntegrable_finite (ι := Unit) le_rfl
      ENNReal.one_ne_top fun _ ↦ hL (ψ N)) (ε / 2) (ENNReal.half_pos hε.ne')
    refine ⟨min δ δ', lt_min hδ hδ', eventually_atTop.2 ⟨N, fun n hn A hA hAδ ↦ ?_⟩⟩
    refine (htri n N A).trans ((add_le_add ?_ (h1 () A hA (hAδ.trans (min_le_right _ _)))).trans_eq
      (ENNReal.add_halves ε))
    exact ((ENNReal.le_ofReal_iff_toReal_le ((hL _).restrict A).eLpNorm_ne_top hη0.le).2
      (hN A hA (hAδ.trans (min_le_left _ _)) n hn)).trans hηε.2.le
  · obtain ⟨N, C, hC⟩ := exists_bound h
    refine ENNReal.iSup_lt_top_of_eventually_le (fun n ↦ (hL _).eLpNorm_ne_top)
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, (hL (ψ N)).eLpNorm_ne_top⟩)
      (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩) (C := ENNReal.ofReal C + _)
    have h1 := htri n N univ
    rw [Measure.restrict_univ] at h1
    exact h1.trans (add_le_add_left ((ENNReal.ofReal_toReal (hL _).eLpNorm_ne_top).symm.trans_le
      (ENNReal.ofReal_le_ofReal (hC n hn))) _)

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
  have hU := uniformIntegrable_of_cauchySeq_inner hcau
  have e (n : ℕ) {A : Set α} (hA : MeasurableSet A) :
      eLpNorm (f n) 1 (μ.restrict A) = eLpNorm (ψ n) 1 (ν.restrict A) := by
    rw [← (withDensity_identities hh hht (hfm n) (h0 n)).1 A hA]
    exact (eLpNorm_congr_ae (ae_restrict_of_ae (hψ n))).symm
  refine ⟨⟨(⨆ n, eLpNorm (ψ n) 1 ν).toNNReal, fun n ↦ ?_⟩, h, hh, hhi, fun ε hε ↦ ?_⟩
  · rw [ENNReal.coe_toNNReal hU.iSup_eLpNorm_lt.ne, ← μ.restrict_univ, e n .univ, ν.restrict_univ]
    exact le_iSup (fun n ↦ eLpNorm (ψ n) 1 ν) n
  · obtain ⟨δ, hδ, h1⟩ := unifIntegrable_iff'.1 hU.unifIntegrable ε hε
    exact ⟨δ, hδ, fun A hA hAδ n ↦ (e n hA).trans_le (h1 n A hA ((hνA hA).trans_le hAδ))⟩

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
/-- A sequence in `L¹` is uniformly integrable if every subsequence has a uniformly integrable
subsequence. -/
theorem uniformIntegrable_of_subseq (hf : ∀ n, Integrable (f n) μ)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      UniformIntegrable (fun n ↦ f (φ (ψ n))) 1 μ) :
    UniformIntegrable f 1 μ := by
  have hfin (n : ℕ) : eLpNorm (f n) 1 μ ≠ ⊤ := (memLp_one_iff_integrable.2 (hf n)).eLpNorm_ne_top
  -- the bound in `L¹`
  have hb : ∃ C : ℕ, ∀ᶠ n in atTop, eLpNorm (f n) 1 μ ≤ C := by
    by_contra! H
    obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently
      (P := fun k n ↦ (k : ℝ≥0∞) < eLpNorm (f n) 1 μ) H
    obtain ⟨ψ, hψ, hU⟩ := h φ hφ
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
    obtain ⟨ψ, hψ, hU⟩ := h φ hφ
    obtain ⟨δ, hδ, h1⟩ := unifIntegrable_iff'.1 hU.unifIntegrable ε hε
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
    obtain ⟨A, hA, hAμ, hlt⟩ := hP (ψ k)
    refine absurd (h1 k A hA (hAμ.trans (le_trans ?_ hk.le))) (not_le.2 hlt)
    have h2 : (k : ℝ≥0∞) ≤ ψ k := by exact_mod_cast hψ.le_apply
    exact ENNReal.inv_le_inv.2 (h2.trans le_self_add)
  have hL (n : ℕ) : MemLp (f n) 1 μ := memLp_one_iff_integrable.2 (hf n)
  refine ⟨unifIntegrable_of_eventually le_rfl ENNReal.one_ne_top hL fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hu ε hε
    exact ⟨_, ENNReal.inv_pos.2 (by finiteness), hk⟩
  · obtain ⟨C, hC⟩ := hb
    exact ENNReal.iSup_lt_top_of_eventually_le hfin (ENNReal.natCast_ne_top C) hC

/-- In a set of finite measure, the part where `w > 0` is exhausted by the sets
`{x | (k + 1)⁻¹ ≤ w x}`. -/
private theorem tendsto_measure_inter_pos_diff_superlevel {w : α → ℝ≥0∞} (hw : Measurable w)
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s < ⊤) :
    Tendsto (fun k : ℕ ↦ μ ((s ∩ {x | 0 < w x}) \ {x | (k + 1 : ℝ≥0∞)⁻¹ ≤ w x})) atTop (𝓝 0) := by
  have h2 : ⋂ k : ℕ, (s ∩ {x | 0 < w x}) \ {x | (k + 1 : ℝ≥0∞)⁻¹ ≤ w x} = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    rw [mem_iInter] at hx
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (hx 0).1.2.ne'
    exact (hx k).2 (le_trans (ENNReal.inv_le_inv.2 le_self_add) hk.le)
  have h3 := tendsto_measure_iInter_atTop (μ := μ)
    (s := fun k : ℕ ↦ (s ∩ {x | 0 < w x}) \ {x | (k + 1 : ℝ≥0∞)⁻¹ ≤ w x})
    (fun k ↦ ((hs.inter (measurableSet_lt measurable_const hw)).diff
      (measurableSet_le measurable_const hw)).nullMeasurableSet)
    (fun i j hij ↦ sdiff_subset_sdiff_right fun x (hx : _ ≤ w x) ↦
      le_trans (ENNReal.inv_le_inv.2 (by gcongr)) hx)
    ⟨0, ((measure_mono (sdiff_subset.trans inter_subset_left)).trans_lt hμs).ne⟩
  rwa [h2, measure_empty] at h3

omit [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- A sequence in `L¹` is uniformly tight if every subsequence has a uniformly integrable and tight
subsequence. -/
theorem unifTight_of_subseq (hf : ∀ n, Integrable (f n) μ)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      UniformIntegrable (fun n ↦ f (φ (ψ n))) 1 μ ∧ UnifTight (fun n ↦ f (φ (ψ n))) 1 μ) :
    UnifTight f 1 μ := by
  have hL (n : ℕ) : MemLp (f n) 1 μ := memLp_one_iff_integrable.2 (hf n)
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
    obtain ⟨k, hk⟩ := ((tendsto_measure_inter_pos_diff_superlevel hw hs hμs).eventually
      (ge_mem_nhds hδ)).exists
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
    have h6 : ∫⁻ x in {x | 0 < w x}ᶜ, ‖g x‖ₑ ∂μ = 0 := by
      refine (setLIntegral_congr_fun_ae (measurableSet_lt measurable_const hw).compl ?_).trans
        lintegral_zero
      filter_upwards [h5] with x hx hxw
      simp [hx (by simpa using hxw)]
    have hcov : (T (ψ k))ᶜ ⊆ ((s ∩ {x | 0 < w x}) \ T k ∪ sᶜ) ∪ {x | 0 < w x}ᶜ := fun x hx ↦ by
      have := hsub hx
      simp only [mem_union, Set.mem_sdiff, mem_inter_iff, mem_compl_iff] at this ⊢
      tauto
    calc ∫⁻ x in (T (ψ k))ᶜ, ‖g x‖ₑ ∂μ ≤ ε / 2 + ε / 2 + 0 :=
          (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans
            (add_le_add ((lintegral_union_le _ _ _).trans (add_le_add h3 h4)) h6.le))
      _ = ε := by rw [add_zero, ENNReal.add_halves]
  refine unifTight_of_eventually ENNReal.one_ne_top hL fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := ht ε hε
  exact ⟨T k, hT k, (hTμ k).ne, hk⟩

omit [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- A sequence in `L¹` is uniformly integrable and tight if this holds for a further subsequence of
every subsequence. -/
theorem uniformIntegrable_and_unifTight_of_subseq (hf : ∀ n, Integrable (f n) μ)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      UniformIntegrable (fun n ↦ f (φ (ψ n))) 1 μ ∧ UnifTight (fun n ↦ f (φ (ψ n))) 1 μ) :
    UniformIntegrable f 1 μ ∧ UnifTight f 1 μ := by
  exact ⟨uniformIntegrable_of_subseq hf fun φ hφ ↦ (h φ hφ).imp fun _ h1 ↦ ⟨h1.1, h1.2.1⟩,
    unifTight_of_subseq hf h⟩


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
