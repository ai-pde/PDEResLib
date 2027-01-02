import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Average
import PDEResLib.EllipticRegularity.Foundations.Geometry.Cylinders
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Iteration

/-!
# Pointwise bounds from one-sided averages

The common part of the local maximum principles for elliptic and parabolic equations. Let `δ` be the
distance to the (parabolic) boundary of `K`. At a maximum point `z₀` of `u δ^{n/p}` the function `u`
is at most `m = κ u(z₀)` at all points with `δ ≥ s δ(z₀)`, where `κ = s^{-n/p}` is close to `1`. If
the average of a power of `m - u` over a set `A` is controlled by `m - u(z₀)`, as in the weak
Harnack inequality, then `u ≥ u(z₀)/2` on half of `A`. This bounds `u(z₀)` by the integral of
`(u⁺)ᵖ`.

## Main results

* `exists_forall_le_of_setLAverage_sub_rpow_le`: the bound of `u`.
* `exists_ae_le_of_lintegral_rpow_le`: from a local bound by the `Lᵖ` norm to one by small powers.
* `le_ofReal_mul_add_of_forall_pos`: from a normalized estimate to a homogeneous estimate.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace EllipticRegularity

/-- `X^{1/ε} ≤ Y` gives `X ≤ Y^ε`. -/
theorem le_ofReal_rpow_of_rpow_one_div_le {X : ENNReal} {ε Y : ℝ} (hε : 0 < ε) (hY : 0 ≤ Y)
    (h : X ^ (1 / ε) ≤ ENNReal.ofReal Y) : X ≤ ENNReal.ofReal (Y ^ ε) := by
  have := ENNReal.rpow_le_rpow h hε.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hε.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hY hε.le] at this

/-- If `X ≤ K τ` for all `τ > 0` with `A ≤ τ` and `F ≤ δ τ`, then `X ≤ K (1 + 1/δ) (A + F)`. -/
theorem le_ofReal_mul_add_of_forall_pos {X A F : ℝ≥0∞} {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (h : ∀ τ : ℝ, 0 < τ → A ≤ ENNReal.ofReal τ → F ≤ ENNReal.ofReal (δ * τ) →
      X ≤ ENNReal.ofReal (K * τ)) : X ≤ ENNReal.ofReal (K * (1 + 1 / δ)) * (A + F) := by
  have hC : ENNReal.ofReal (K * (1 + 1 / δ)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rcases eq_or_ne (A + F) ∞ with hAF | hAF
  · rw [hAF, ENNReal.mul_top hC]
    exact le_top
  obtain ⟨hA, hF⟩ := ENNReal.add_ne_top.1 hAF
  lift A to NNReal using hA
  lift F to NNReal using hF
  set τ₀ : ℝ := (1 + 1 / δ) * (A + F) with hτ₀
  have h0 : 0 ≤ 1 / δ * (A : ℝ) := by positivity
  have h1 : (A : ℝ) ≤ τ₀ := by nlinarith [F.coe_nonneg, one_div_pos.2 hδ]
  have h2 : F ≤ δ * τ₀ := by
    rw [hτ₀, ← mul_assoc, mul_one_add, mul_one_div_cancel hδ.ne']
    nlinarith [A.coe_nonneg, F.coe_nonneg]
  have h3 : X ≤ ENNReal.ofReal (K * τ₀) := by
    have hc : Continuous fun τ : ℝ ↦ ENNReal.ofReal (K * τ) :=
      ENNReal.continuous_ofReal.comp (continuous_const_mul K)
    refine ge_of_tendsto ((hc.tendsto τ₀).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Ioi τ₀) fun τ hτ ↦ h τ ?_ ?_ ?_)
    · exact (A.coe_nonneg.trans h1).trans_lt hτ
    · exact ENNReal.ofReal_coe_nnreal.symm.trans_le (ENNReal.ofReal_le_ofReal (h1.trans hτ.le))
    · refine ENNReal.ofReal_coe_nnreal.symm.trans_le (ENNReal.ofReal_le_ofReal (h2.trans ?_))
      exact mul_le_mul_of_nonneg_left (le_of_lt hτ) hδ.le
  rwa [hτ₀, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add A.coe_nonneg
    F.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal] at h3

/-- `‖f‖_p ≤ δ τ` gives `‖τ⁻¹ f‖_p ≤ δ`. -/
theorem eLpNorm_inv_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {p : ℝ≥0∞}
    {δ τ : ℝ} (hτ : 0 < τ) (h : eLpNorm f p μ ≤ ENNReal.ofReal (δ * τ)) :
    eLpNorm (fun y ↦ τ⁻¹ * f y) p μ ≤ ENNReal.ofReal δ := by
  change eLpNorm (τ⁻¹ • f) p μ ≤ _
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos hτ,
    mul_comm, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul (h.trans_eq ?_)
  rw [mul_comm δ, ENNReal.ofReal_mul hτ.le, mul_comm]

/-- `‖(f + ξ)⁺‖_p ≤ ‖f‖_p + B μ(S)^{1/p}` for `1 ≤ p < ∞`, if `ξ ≤ B` on `S` and `ξ ≤ 0` outside
`S`. -/
theorem eLpNorm_max_add_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f ξ : X → ℝ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) (hf : AEStronglyMeasurable f μ)
    (hξ : AEStronglyMeasurable ξ μ) {S : Set X} (hS : MeasurableSet S) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x, ξ x ≤ S.indicator (fun _ ↦ B) x) :
    eLpNorm (fun x ↦ max (f x + ξ x) 0) p μ ≤
      eLpNorm f p μ + ENNReal.ofReal B * μ S ^ (1 / p.toReal) := by
  have hm : AEStronglyMeasurable (fun x ↦ max (f x + ξ x) 0) μ :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable (hf.add hξ)
  calc _ ≤ eLpNorm ((fun x ↦ ‖f x‖) + S.indicator fun _ ↦ B) p μ := by
        refine eLpNorm_mono hm fun x ↦ ?_
        have h2 : 0 ≤ S.indicator (fun _ ↦ B) x := Set.indicator_nonneg (fun _ _ ↦ hB) x
        rw [Real.norm_of_nonneg (le_max_right _ _), Pi.add_apply,
          Real.norm_of_nonneg (by positivity)]
        exact max_le (by linarith [h x, Real.le_norm_self (f x)]) (by positivity)
    _ ≤ eLpNorm (fun x ↦ ‖f x‖) p μ + eLpNorm (S.indicator fun _ ↦ B) p μ := eLpNorm_add_le hp
    _ = _ := by
        rw [eLpNorm_norm f hf, eLpNorm_indicator_const hS.nullMeasurableSet
          (one_pos.trans_le hp).ne' hpt, Real.eNorm_of_nonneg hB]

/-- `∫_A (τ⁻¹ g)ᵖ ≤ b` if and only if `∫_A gᵖ ≤ τᵖ b`, for `g ≥ 0` on `A` and `τ > 0`. -/
theorem setLIntegral_inv_mul_rpow_le_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : Set X} (hA : MeasurableSet A) {g : X → ℝ} (hg : ∀ x ∈ A, 0 ≤ g x) {τ : ℝ} (hτ : 0 < τ)
    (p : ℝ) (b : ℝ≥0∞) :
    ∫⁻ x in A, ENNReal.ofReal ((τ⁻¹ * g x) ^ p) ∂μ ≤ b ↔
      ∫⁻ x in A, ENNReal.ofReal (g x ^ p) ∂μ ≤ ENNReal.ofReal (τ ^ p) * b := by
  have h1 : ∫⁻ x in A, ENNReal.ofReal (g x ^ p) ∂μ =
      ENNReal.ofReal (τ ^ p) * ∫⁻ x in A, ENNReal.ofReal ((τ⁻¹ * g x) ^ p) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hA fun x hx ↦ ?_
    have h2 := hg x hx
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hτ.le (by positivity),
      mul_inv_cancel_left₀ hτ.ne']
  rw [h1, ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top]

/-- `∫ u₊^p ≤ M^{p−ε} ∫ u₊^ε` if `u ≤ M` almost everywhere, for `0 < ε < p`. -/
theorem lintegral_max_zero_rpow_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} {p ε M : ℝ} (hε : 0 < ε) (hεp : ε < p) (hM : 0 ≤ M) (h : ∀ᵐ y ∂μ, u y ≤ M) :
    ∫⁻ y, ENNReal.ofReal (max (u y) 0 ^ p) ∂μ ≤
      ENNReal.ofReal (M ^ (p - ε)) * ∫⁻ y, ENNReal.ofReal (max (u y) 0 ^ ε) ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (h.mono fun y hy ↦ ?_)
  have h1 := le_max_right (u y) 0
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc max (u y) 0 ^ p = max (u y) 0 ^ (p - ε) * max (u y) 0 ^ ε := by
        rw [← Real.rpow_add_of_nonneg h1 (by linarith) hε.le, sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow h1 (max_le hy hM) (by linarith)) (by positivity)

/-- **Smaller exponents**: let `B_s` be increasing sets, and suppose that a bound `a` of the `Lᵖ`
norm of `u₊` on `B_t` and a bound `M` of `u` on `B_t` give the bound
`u ≤ M/2 + C₀ ((t - s)^{-n} a + K)` on `B_s`. Then a bound `I` of `(∫ u₊^ε)^{1/ε}` on `B_R` gives
the bound `u ≤ C ((R - ρ)^{-np/ε} I + K)` on `B_ρ`, for `0 < ε < p`. -/
theorem exists_ae_le_of_lintegral_rpow_le {n p ε C₀ : ℝ} (hn : 0 < n) (hε : 0 < ε) (hεp : ε < p)
    (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) (B : ℝ → Set X) (u : X → ℝ)
      (K ρ R I : ℝ), Monotone B → 0 ≤ K → ρ < R → 0 ≤ I →
      (∃ M, ∀ᵐ y ∂μ.restrict (B R), u y ≤ M) →
      (∀ s t a M, ρ ≤ s → s < t → t ≤ R → 0 ≤ a → 0 ≤ M →
        ∫⁻ y in B t, ENNReal.ofReal (max (u y) 0 ^ p) ∂μ ≤ ENNReal.ofReal (a ^ p) →
        (∀ᵐ y ∂μ.restrict (B t), u y ≤ M) →
        ∀ᵐ y ∂μ.restrict (B s), u y ≤ 1 / 2 * M + C₀ * ((t - s) ^ (-n) * a + K)) →
      ∫⁻ y in B R, ENNReal.ofReal (max (u y) 0 ^ ε) ∂μ ≤ ENNReal.ofReal (I ^ ε) →
      ∀ᵐ y ∂μ.restrict (B ρ), u y ≤ C * ((R - ρ) ^ (-(n * p / ε)) * I + K) := by
  have hp : 0 < p := hε.trans hεp
  obtain ⟨b, hb, hyoung⟩ :=
    exists_mul_rpow_mul_rpow_le (mul_pos two_pos hC₀) (div_pos hε hp) ((div_lt_one hp).2 hεp)
  obtain ⟨C, hC, habs⟩ := exists_bound_of_absorption (ϑ := 3 / 4) (γ := n * p / ε) (by norm_num)
    (by norm_num) (by positivity)
  refine ⟨C * (b + C₀), by positivity, fun μ B u K ρ R I hB hK hρ hI ⟨M, hM⟩ hstep hint ↦ ?_⟩
  refine (habs (fun σ m ↦ ∀ᵐ y ∂μ.restrict (B σ), u y ≤ m) ρ R (b * I) (C₀ * K) (max M 0) hρ
    (by positivity) (by positivity) (le_max_right _ _) (fun σ hσ ↦
      (ae_restrict_of_ae_restrict_of_subset (hB hσ.2) hM).mono fun y hy ↦ le_max_of_le_left hy)
    (fun σ m hσ ↦ ae_le_of_forall_pos_le_add fun η hη ↦
      let ⟨_, hm', h'⟩ := hσ η hη; h'.mono fun _ hy ↦ hy.trans hm')
    fun s t hs hst ht m hm hmt ↦ ?_).mono fun y hy ↦ hy.trans ?_
  · have hts : 0 < t - s := sub_pos.2 hst
    have e1 : (m ^ (1 - ε / p) * I ^ (ε / p)) ^ p = m ^ (p - ε) * I ^ ε := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hm, ← Real.rpow_mul hI]
      congr 2 <;> field_simp
    have e2 : ((t - s) ^ (-(n * p / ε))) ^ (ε / p) = (t - s) ^ (-n) := by
      rw [← Real.rpow_mul hts.le]
      congr 1
      field_simp
    have h1 := (lintegral_max_zero_rpow_le hε hεp hm hmt).trans (mul_le_mul_right
      ((lintegral_mono_set (hB ht)).trans hint) _)
    rw [← ENNReal.ofReal_mul (by positivity), ← e1] at h1
    refine (hstep s t _ m hs hst ht (by positivity) hm h1 hmt).mono fun y hy ↦ hy.trans ?_
    have h2 := hyoung m ((t - s) ^ (-(n * p / ε)) * I) hm (by positivity)
    rw [Real.mul_rpow (by positivity) hI, e2] at h2
    have h3 : 0 ≤ b * ((t - s) ^ (-(n * p / ε)) * I) := by positivity
    linarith
  · have : 0 ≤ b * K + C₀ * ((R - ρ) ^ (-(n * p / ε)) * I) := by
      have := sub_pos.2 hρ
      positivity
    rw [mul_assoc C]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    linarith

/-- `s^{-γ} < 1 + η` for some `s ∈ [1/2, 1)`. -/
theorem exists_rpow_neg_lt_one_add (γ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℝ, 1 / 2 ≤ s ∧ s < 1 ∧ s ^ (-γ) < 1 + η := by
  have h1 : ContinuousAt (fun s : ℝ ↦ s ^ (-γ)) 1 := by fun_prop (disch := simp)
  have h2 : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ^ (-γ) < 1 + η :=
    (h1.eventually (gt_mem_nhds (by simpa using hη))).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, h, hs⟩ := (h2.and (Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))).exists
  exact ⟨s, hs.1, hs.2, h⟩

/-- Let `0 ≤ δ ≤ 1` on a compact set `K`, `γ > 0` and `T ≥ 1`. For `u δ^γ ≤ T` on `K` it is enough
to bound `u(z₀) δ(z₀)^γ` at the points `z₀` with `u(z₀) ≥ 1` and `δ(z₀) > 0` for which
`u ≤ s^{-γ} u(z₀)` at all points with `δ ≥ s δ(z₀)`. -/
theorem mul_rpow_le_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {u δ : X → ℝ} (hu : ContinuousOn u K) (hδ : ContinuousOn δ K) (hδ0 : ∀ z ∈ K, 0 ≤ δ z)
    (hδ1 : ∀ z ∈ K, δ z ≤ 1) {γ s T : ℝ} (hγ : 0 < γ) (hs : 0 < s) (hT : 1 ≤ T)
    (h : ∀ z₀ ∈ K, 0 < δ z₀ → 1 ≤ u z₀ →
      (∀ z ∈ K, s * δ z₀ ≤ δ z → u z ≤ s ^ (-γ) * u z₀) → u z₀ * δ z₀ ^ γ ≤ T) :
    ∀ z ∈ K, u z * δ z ^ γ ≤ T := by
  intro z hz
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn ⟨z, hz⟩
    (hu.mul (hδ.rpow_const fun _ _ ↦ Or.inr hγ.le))
  refine (hmax hz).trans (le_of_not_gt fun hcon ↦ hcon.not_ge ?_)
  have h1 : 1 < u z₀ * δ z₀ ^ γ := hT.trans_lt hcon
  have hδz : 0 < δ z₀ := (hδ0 z₀ hz₀).lt_of_ne fun h2 ↦ by
    rw [← h2, Real.zero_rpow hγ.ne', mul_zero] at h1
    linarith
  have h2 : 0 < δ z₀ ^ γ := by positivity
  have hν : 0 < u z₀ := pos_of_mul_pos_left (one_pos.trans h1) h2.le
  refine h z₀ hz₀ hδz ?_ fun y hy hys ↦ ?_
  · exact h1.le.trans (mul_le_of_le_one_right hν.le (Real.rpow_le_one hδz.le (hδ1 z₀ hz₀) hγ.le))
  · rcases le_or_gt (u y) 0 with h3 | h3
    · exact h3.trans (by positivity)
    · rw [Real.rpow_neg hs.le, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ h2
      calc u y * s ^ γ * δ z₀ ^ γ = u y * (s * δ z₀) ^ γ := by
            rw [Real.mul_rpow hs.le hδz.le, mul_assoc]
        _ ≤ u y * δ y ^ γ := by gcongr
        _ ≤ _ := hmax hy

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **From the average of a small power to an integral bound.** If `m ≥ ν > 0` and the average of
`(m - u)^ε` over `A` is at most `(ν/2)^ε / 2`, then `(ν/2)ᵖ μ(A) ≤ 2 ∫_A (u⁺)ᵖ`. -/
theorem ofReal_rpow_mul_measure_le_two_mul_lintegral {A : Set X} (hA0 : μ A ≠ 0) (hAt : μ A ≠ ∞)
    {u : X → ℝ} (hu : AEMeasurable u (μ.restrict A)) {m ν ε p : ℝ} (hm : ν ≤ m) (hν : 0 < ν)
    (hε : 0 < ε) (hp : 0 < p) (havg : ⨍⁻ q in A, ENNReal.ofReal ((m - u q) ^ ε) ∂μ ≤
      ENNReal.ofReal ((ν / 2) ^ ε / 2)) :
    ENNReal.ofReal ((ν / 2) ^ p) * μ A ≤ 2 * ∫⁻ q in A, ENNReal.ofReal (max (u q) 0 ^ p) ∂μ := by
  have h1 := mul_meas_ge_le_lintegral₀ ((hu.const_sub m).pow_const ε).ennreal_ofReal
    (ENNReal.ofReal ((ν / 2) ^ ε))
  have h2 := mul_meas_ge_le_lintegral₀
    ((hu.max (aemeasurable_const (b := 0))).pow_const p).ennreal_ofReal
    (ENNReal.ofReal ((ν / 2) ^ p))
  set S := {q | ENNReal.ofReal ((ν / 2) ^ ε) ≤ ENNReal.ofReal ((m - u q) ^ ε)}
  set S' := {q | ENNReal.ofReal ((ν / 2) ^ p) ≤ ENNReal.ofReal (max (u q) 0 ^ p)}
  have h3 : μ.restrict A S ≤ μ A / 2 := by
    rw [setLAverage_eq, ENNReal.div_le_iff hA0 hAt] at havg
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ENNReal.ofReal_ne_top).1 ((h1.trans havg).trans_eq ?_)
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, ← ENNReal.mul_div_right_comm,
      mul_div_assoc]
  have h4 : μ A ≤ μ A / 2 + μ.restrict A S' := by
    have h5 : S ∪ S' = univ := eq_univ_of_forall fun q ↦ by
      rcases le_or_gt (ν / 2) (m - u q) with h | h
      · exact Or.inl (ENNReal.ofReal_le_ofReal (by gcongr))
      · refine Or.inr (ENNReal.ofReal_le_ofReal ?_)
        gcongr
        exact le_max_of_le_left (by linarith)
    calc μ A = μ.restrict A (S ∪ S') := by rw [h5, Measure.restrict_apply_univ]
      _ ≤ _ := (measure_union_le _ _).trans (by gcongr)
  have h5 : μ A ≤ 2 * μ.restrict A S' := by
    rw [mul_comm, ← ENNReal.div_le_iff two_ne_zero ENNReal.ofNat_ne_top, ← ENNReal.sub_half hAt]
    exact tsub_le_iff_left.2 h4
  calc _ ≤ ENNReal.ofReal ((ν / 2) ^ p) * (2 * μ.restrict A S') := by gcongr
    _ = 2 * (ENNReal.ofReal ((ν / 2) ^ p) * μ.restrict A S') := mul_left_comm _ _ _
    _ ≤ _ := by gcongr

/-- If `C η = 2^{-1/ε} / 4` and `ν ≤ m ≤ (1 + η) ν` with `ν ≥ 1`, then
`(C (m - ν + η))^ε ≤ (ν/2)^ε / 2`. -/
private theorem rpow_mul_sub_add_le_half {ε C η ν m : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (hη : η = (1 / 2) ^ (1 / ε) / (4 * C)) (hν : 1 ≤ ν) (hm : ν ≤ m) (hm' : m ≤ (1 + η) * ν) :
    (C * (m - ν + η)) ^ ε ≤ (ν / 2) ^ ε / 2 := by
  have hη0 : 0 < η := by rw [hη]; positivity
  calc _ ≤ (C * (2 * η * ν)) ^ ε := by
        have : 0 ≤ m - ν + η := by linarith
        gcongr
        nlinarith
    _ = ((1 / 2) ^ (1 / ε) * (ν / 2)) ^ ε := by
        rw [hη]
        congr 1
        field_simp
        norm_num
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
          one_div_mul_cancel hε.ne', Real.rpow_one]
        ring

/-- **A bound of `u` from averages of powers of `m - u`.** Let `u`, `δ` be continuous on a compact
set `K` with `0 ≤ δ ≤ 1` and `∫_K (u⁺)ᵖ ≤ M`. Suppose that for every `z₀ ∈ K` and every `m` with
`u ≤ m` where `δ ≥ s δ(z₀)` there is a set `A ⊆ K` with `μ(A) ≥ c δ(z₀)ⁿ` such that
`(⨍_A (m - u)^ε)^{1/ε} ≤ C (m - u(z₀) + η)`. If `s < 1` is close to `1` and `η` is small, then
`u ≤ T` at the points with `δ ≥ σ`, where `T` depends only on the constants. -/
theorem exists_forall_le_of_setLAverage_sub_rpow_le [TopologicalSpace X] [OpensMeasurableSpace X]
    {ε C p n : ℝ} (hε : 0 < ε) (hC : 0 < C) (hp : 0 < p) (hn : 0 < n) :
    ∃ s η : ℝ, 1 / 2 ≤ s ∧ s < 1 ∧ 0 < η ∧ ∀ c M σ : ℝ, 0 < c → 0 < M → 0 < σ → ∃ T : ℝ, 0 < T ∧
      ∀ (K : Set X) (u δ : X → ℝ), IsCompact K → MeasurableSet K → ContinuousOn u K →
        ContinuousOn δ K → (∀ z ∈ K, 0 ≤ δ z) → (∀ z ∈ K, δ z ≤ 1) →
        ∫⁻ q in K, ENNReal.ofReal (max (u q) 0 ^ p) ∂μ ≤ ENNReal.ofReal M →
        (∀ z₀ ∈ K, ∀ m : ℝ, 0 < δ z₀ → (∀ z ∈ K, s * δ z₀ ≤ δ z → u z ≤ m) →
          ∃ A ⊆ K, μ A ≠ ∞ ∧ ENNReal.ofReal (c * δ z₀ ^ n) ≤ μ A ∧
            ⨍⁻ q in A, ENNReal.ofReal ((m - u q) ^ ε) ∂μ ≤
              ENNReal.ofReal ((C * (m - u z₀ + η)) ^ ε)) →
        ∀ z ∈ K, σ ≤ δ z → u z ≤ T := by
  have hγ : 0 < n / p := by positivity
  set η : ℝ := (1 / 2) ^ (1 / ε) / (4 * C) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨s, hs, hs1, hsη⟩ := exists_rpow_neg_lt_one_add (n / p) hη0
  have hs0 : 0 < s := by linarith
  refine ⟨s, η, hs, hs1, hη0, fun c M σ hc hM hσ ↦ ?_⟩
  set T₀ : ℝ := max 1 ((2 ^ p * (2 * M / c)) ^ (1 / p))
  refine ⟨T₀ * σ ^ (-(n / p)), by positivity,
    fun K u δ hK hKm hu hδ hδ0 hδ1 hI h z hz hσz ↦ ?_⟩
  have key := mul_rpow_le_of_isCompact hK hu hδ hδ0 hδ1 hγ hs0 (le_max_left _ _ : 1 ≤ T₀)
    (fun z₀ hz₀ hδz hν1 hupper ↦ ?_) z hz
  · rcases le_or_gt (u z) 0 with h1 | h1
    · exact h1.trans (by positivity)
    · rw [Real.rpow_neg hσ.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact le_trans (by gcongr) key
  -- the bound at a point `z₀` with `u ≤ s^{-γ} u(z₀)` near `z₀`
  obtain ⟨A, hAK, hAt, hAv, havg⟩ := h z₀ hz₀ _ hδz hupper
  set ν := u z₀
  have hν : 0 < ν := by linarith
  have hκ1 : 1 ≤ s ^ (-(n / p)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs0 hs1.le (by linarith)
  have hκν : ν ≤ s ^ (-(n / p)) * ν := le_mul_of_one_le_left hν.le hκ1
  have hA0 : μ A ≠ 0 := ((ENNReal.ofReal_pos.2 (by positivity)).trans_le hAv).ne'
  have h2 := (ofReal_rpow_mul_measure_le_two_mul_lintegral hA0 hAt
    ((hu.aemeasurable hKm).mono_set hAK) hκν hν hε hp
    (havg.trans (ENNReal.ofReal_le_ofReal
      (rpow_mul_sub_add_le_half hε hC hη hν1 hκν (by nlinarith))))).trans
    (mul_le_mul_right ((lintegral_mono_set hAK).trans hI) 2)
  have h3 : (ν / 2) ^ p * (c * δ z₀ ^ n) ≤ 2 * M := by
    have h4 := (mul_le_mul_right hAv (ENNReal.ofReal ((ν / 2) ^ p))).trans h2
    rwa [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  refine le_max_of_le_right ?_
  rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hp,
    Real.mul_rpow hν.le (by positivity), ← Real.rpow_mul hδz.le, div_mul_cancel₀ _ hp.ne']
  calc ν ^ p * δ z₀ ^ n = 2 ^ p * ((ν / 2) ^ p * δ z₀ ^ n) := by
        rw [← mul_assoc, ← Real.mul_rpow two_pos.le (by positivity), mul_div_cancel₀ _ two_ne_zero]
    _ ≤ _ := by
        gcongr
        rw [le_div_iff₀ hc]
        linarith

end EllipticRegularity
