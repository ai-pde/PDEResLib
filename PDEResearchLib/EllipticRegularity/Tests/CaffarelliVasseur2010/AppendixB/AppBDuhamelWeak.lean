import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBDuhamelLambda
import PDEResearchLib.Toolkit.FunctionalAnalysis.Distributions.DuBoisReymond1D

/-!
# Appendix B, Duhamel formula: the weak formulation tested with separated test functions

Let `θ` be a weak solution on every `(0, T)` with continuous representatives `g`, `w` of `θ`, `u`
on `[t₁, ∞) × ℝᴺ`, bounded by `C` there. Testing with `φ(r, y) = η(r) f(y)` (`η ∈ C_c^∞(t₁, T)`,
`f ∈ C_c^∞(ℝᴺ)`) and using the du Bois-Reymond lemma in time gives

* `weak_time_identity` — for `t₁ ≤ s₁ ≤ s₂`:
  `∫ g(s₂) f − ∫ g(s₁) f = ∫_{s₁}^{s₂} ∫ g(r, y) (∇f(y) · w(r, y) − Λf(y)) dy dr`;
* `divFree_slice` — `∫ ∇f · w(s) = 0` for every `s > t₁` (`div w(s) = 0`).

Times below `t₁` are never used: all time-dependent quantities are evaluated at `max r t₁`.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

section Weak

variable {θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
  {u : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {g : ℝ × EuclideanSpace ℝ (Fin N) → ℝ}
  {w : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {t₁ C : ℝ}

/-- `θ = g` and `u = w` almost everywhere on `[t₁, ∞) × ℝᴺ` (from the slice-wise hypotheses). -/
theorem ae_eq_repr_prod (hθm : Measurable (Function.uncurry θ))
    (hum : Measurable (Function.uncurry u)) (hgc : Continuous g) (hwc : Continuous w)
    (hθg : ∀ t, t₁ ≤ t → θ t =ᵐ[volume] fun x => g (t, x))
    (huw : ∀ t, t₁ ≤ t → u t =ᵐ[volume] fun x => w (t, x)) :
    ∀ᵐ q ∂(volume : Measure (ℝ × E)), t₁ ≤ q.1 → θ q.1 q.2 = g q ∧ u q.1 q.2 = w q := by
  set B : Set (ℝ × E) := {q | t₁ ≤ q.1} ∩ ({q | θ q.1 q.2 = g q} ∩ {q | u q.1 q.2 = w q})ᶜ
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_eq_fun hθm hgc.measurable).inter
        (measurableSet_eq_fun hum hwc.measurable)).compl
  rw [ae_iff]
  have hset : {q : ℝ × E | ¬(t₁ ≤ q.1 → θ q.1 q.2 = g q ∧ u q.1 q.2 = w q)} = B := by
    ext q; simp [B]
  rw [hset, Measure.volume_eq_prod, Measure.measure_prod_null hB]
  refine Eventually.of_forall fun r => ?_
  by_cases hr : t₁ ≤ r
  · have h := (hθg r hr).and (huw r hr)
    rw [ae_iff] at h
    simp only [Pi.zero_apply]
    refine measure_mono_null (fun y hy => ?_) h
    simp only [B, mem_preimage, mem_inter_iff, mem_setOf_eq, mem_compl_iff] at hy ⊢
    exact hy.2
  · simp only [Pi.zero_apply]
    convert measure_empty (μ := (volume : Measure E))
    ext y; simp [B, hr]

/-- Outside `tsupport η`, both `η` and `η'` vanish. -/
theorem eq_zero_and_deriv_eq_zero_of_notMem {η : ℝ → ℝ} {r : ℝ} (hr : r ∉ tsupport η) :
    η r = 0 ∧ deriv η r = 0 := by
  refine ⟨image_eq_zero_of_notMem_tsupport hr, ?_⟩
  rw [(notMem_tsupport_iff_eventuallyEq.1 hr).deriv_eq]; simp

/-- The separated test function `φ(r, y) = η(r) f(y)`: smooth, compactly supported, and
`tsupport φ ⊆ tsupport η × ℝᴺ`. -/
theorem sepTest_props {η : ℝ → ℝ} {f : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ContDiff ℝ ∞ (fun q : ℝ × E => η q.1 * f q.2) ∧
      HasCompactSupport (fun q : ℝ × E => η q.1 * f q.2) ∧
      tsupport (fun q : ℝ × E => η q.1 * f q.2) ⊆ tsupport η ×ˢ univ := by
  have hsub : tsupport (fun q : ℝ × E => η q.1 * f q.2) ⊆ tsupport η ×ˢ tsupport f := by
    refine closure_minimal (fun q hq => ?_) (isClosed_tsupport _ |>.prod (isClosed_tsupport _))
    have h := mul_ne_zero_iff.1 hq
    exact ⟨subset_tsupport _ h.1, subset_tsupport _ h.2⟩
  refine ⟨(hη.comp contDiff_fst).mul (hf.comp contDiff_snd), ?_, hsub.trans
    (prod_mono le_rfl (subset_univ _))⟩
  exact IsCompact.of_isClosed_subset (hηc.isCompact.prod hfc.isCompact) (isClosed_tsupport _) hsub

/-- Derivatives of the separated test function. -/
theorem fderiv_sepTest {η : ℝ → ℝ} {f : E → ℝ} (hη : ContDiff ℝ ∞ η) (hf : ContDiff ℝ ∞ f)
    (q : ℝ × E) (v : E) :
    fderiv ℝ (fun q : ℝ × E => η q.1 * f q.2) q (1, 0) = deriv η q.1 * f q.2 ∧
      fderiv ℝ (fun q : ℝ × E => η q.1 * f q.2) q (0, v) = η q.1 * fderiv ℝ f q.2 v := by
  have h1 : HasFDerivAt (fun q : ℝ × E => η q.1)
      ((fderiv ℝ η q.1).comp (ContinuousLinearMap.fst ℝ ℝ E)) q :=
    ((hη.differentiable (by simp)) q.1).hasFDerivAt.comp q (hasFDerivAt_fst)
  have h2 : HasFDerivAt (fun q : ℝ × E => f q.2)
      ((fderiv ℝ f q.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) q :=
    ((hf.differentiable (by simp)) q.2).hasFDerivAt.comp q (hasFDerivAt_snd)
  have h3 : HasFDerivAt (fun q : ℝ × E => η q.1 * f q.2) _ q := h1.mul h2
  rw [h3.fderiv]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    map_zero, smul_eq_mul, mul_zero, zero_add, add_zero]
  refine ⟨?_, trivial⟩
  rw [deriv, mul_comm]

/-- `Λ(η(r) f) = η(r) Λf`. -/
theorem fracLap_const_mul (a : ℝ) (f : E → ℝ) (y : E) :
    fracLap (fun x => a * f x) y = a * fracLap f y := by
  have : ∀ h : E, (2 * (a * f y) - a * f (y + h) - a * f (y - h)) * ‖h‖ ^ (-((N : ℝ) + 1)) =
      a * ((2 * f y - f (y + h) - f (y - h)) * ‖h‖ ^ (-((N : ℝ) + 1))) := fun h => by ring
  simp only [fracLap, this, integral_const_mul]; ring

/-- `Λ` commutes with translations. -/
theorem fracLap_comp_sub (f : E → ℝ) (z y : E) :
    fracLap (fun x => f (x - z)) y = fracLap f (y - z) := by
  simp only [fracLap, sub_right_comm _ z, add_sub_right_comm _ _ z]

/-- Bounds and continuity of the clamped data `g(max r t₁, ·)`, `w(max r t₁, ·)`. -/
theorem clamp_bounds (hg : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖g p‖ ≤ C)
    (hw : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖w p‖ ≤ C) (r : ℝ) (y : E) :
    |g (max r t₁, y)| ≤ C ∧ ‖w (max r t₁, y)‖ ≤ C := by
  have hm : (max r t₁, y) ∈ Ici t₁ ×ˢ (univ : Set E) := ⟨mem_Ici.2 (le_max_right _ _), trivial⟩
  exact ⟨by rw [← Real.norm_eq_abs]; exact hg _ hm, hw _ hm⟩

/-- The pairing `m(r) = ∫ g(max r t₁, y) f(y) dy` is continuous. -/
theorem continuous_clamp_pairing (hgc : Continuous g)
    (hg : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖g p‖ ≤ C) {F : E → ℝ} (hF : Integrable F) :
    Continuous fun r => ∫ y, g (max r t₁, y) * F y := by
  refine continuous_of_dominated (bound := fun y => C * ‖F y‖) (fun r => ?_) (fun r => ?_)
    (hF.norm.const_mul C) (ae_of_all _ fun y => by fun_prop)
  · exact (hgc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hF.1
  · refine ae_of_all _ fun y => ?_
    have hm : (max r t₁, y) ∈ Ici t₁ ×ˢ (univ : Set E) := ⟨mem_Ici.2 (le_max_right _ _), trivial⟩
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hg _ hm) (norm_nonneg _)

/-- Continuity of `r ↦ ∫ g(max r t₁, y) ∇f(y)·w(max r t₁, y) dy`-type pairings. -/
theorem continuous_clamp_pairing_w (hgc : Continuous g) (hwc : Continuous w)
    (hg : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖g p‖ ≤ C)
    (hw : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖w p‖ ≤ C) {L : E → E →L[ℝ] ℝ}
    (hL : Continuous L) (hLi : Integrable L) :
    Continuous fun r => ∫ y, g (max r t₁, y) * L y (w (max r t₁, y)) := by
  refine continuous_of_dominated (bound := fun y => C * (‖L y‖ * C)) (fun r => ?_) (fun r => ?_)
    ((hLi.norm.mul_const C).const_mul C) (ae_of_all _ fun y => by fun_prop)
  · exact ((hgc.comp (continuous_const.prodMk continuous_id)).mul (hL.clm_apply
      (hwc.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  · refine ae_of_all _ fun y => ?_
    obtain ⟨h1, h2⟩ := clamp_bounds hg hw r y
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul h1 ((L y).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
      (norm_nonneg _) ((abs_nonneg _).trans h1)

/-- Pointwise bound for the clamped integrand `g (∇f · w − Λf)`. -/
theorem abs_clamp_integrand_le (hg : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖g p‖ ≤ C)
    (hw : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖w p‖ ≤ C) (f : E → ℝ) (r : ℝ) (y : E) :
    |g (max r t₁, y) * (fderiv ℝ f y (w (max r t₁, y)) - fracLap f y)| ≤
      C * (C * ‖fderiv ℝ f y‖ + |fracLap f y|) := by
  obtain ⟨h1, h2⟩ := clamp_bounds hg hw r y
  have hC0 : 0 ≤ C := (abs_nonneg _).trans h1
  have h3 : |fderiv ℝ f y (w (max r t₁, y))| ≤ C * ‖fderiv ℝ f y‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f y).le_opNorm _).trans ((mul_le_mul_of_nonneg_left h2
      (norm_nonneg _)).trans_eq (mul_comm _ _))
  rw [abs_mul]
  exact mul_le_mul h1 ((abs_sub _ _).trans (add_le_add h3 le_rfl)) (abs_nonneg _) hC0

/-- Continuity of `A(r) = ∫ g(max r t₁, y)(∇f(y) · w(max r t₁, y) − Λf(y)) dy`. -/
theorem continuous_clamp_A (hN : 1 ≤ N) (hgc : Continuous g) (hwc : Continuous w)
    (hg : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖g p‖ ≤ C)
    (hw : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖w p‖ ≤ C) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) :
    Continuous fun r => ∫ y, g (max r t₁, y) * (fderiv ℝ f y (w (max r t₁, y)) - fracLap f y) := by
  have hDfc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  refine continuous_of_dominated (bound := fun y => C * (C * ‖fderiv ℝ f y‖ + |fracLap f y|))
    (fun r => ?_) (fun r => ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact abs_clamp_integrand_le hg hw f r y)
    (((testFn_integrable_fderiv hf hfc).norm.const_mul C).add
      (integrable_fracLap hN hf hfc).abs |>.const_mul C) (ae_of_all _ fun y => by fun_prop)
  exact ((hgc.comp (continuous_const.prodMk continuous_id)).measurable.mul
    (((hDfc.clm_apply (hwc.comp (continuous_const.prodMk continuous_id))).measurable).sub
      (measurable_fracLap hf))).aestronglyMeasurable

/-- `|A(r)| ≤ C ∫ (C|∇f| + |Λf|)`. -/
theorem abs_clamp_A_le (hg : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖g p‖ ≤ C)
    (hw : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖w p‖ ≤ C) {f : E → ℝ}
    (hi : Integrable fun y => C * (C * ‖fderiv ℝ f y‖ + |fracLap f y|)) (r : ℝ) :
    ‖∫ y, g (max r t₁, y) * (fderiv ℝ f y (w (max r t₁, y)) - fracLap f y)‖ ≤
      ∫ y, C * (C * ‖fderiv ℝ f y‖ + |fracLap f y|) :=
  norm_integral_le_of_norm_le hi (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs]; exact abs_clamp_integrand_le hg hw f r y)

/-- `|m(r)| ≤ C ∫ |f|`. -/
theorem abs_clamp_m_le (hg : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖g p‖ ≤ C) {f : E → ℝ}
    (hf : Integrable f) (r : ℝ) :
    ‖∫ y, g (max r t₁, y) * f y‖ ≤ ∫ y, C * ‖f y‖ :=
  norm_integral_le_of_norm_le (hf.norm.const_mul C) (ae_of_all _ fun y => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hg _ ⟨mem_Ici.2 (le_max_right _ _), trivial⟩)
      (norm_nonneg _))

/-- **The weak formulation tested with `η(r) f(y)`**, `η ∈ C_c^∞(t₁, T)`, `f ∈ C_c^∞(ℝᴺ)`:
`∫ η' m + ∫ η A = 0` with `m(r) = ∫ g(r) f`, `A(r) = ∫ g(r)(∇f · w(r) − Λf)`, and
`∫ η Q = 0` with `Q(r) = ∫ ∇f · w(r)` (divergence-free condition). -/
theorem weak_sep (hN : 1 ≤ N) {T : ℝ} (hsol : IsWeakSolution θ u (θ 0) T) (ht₁ : 0 < t₁)
    (hgc : Continuous g) (hwc : Continuous w)
    (hg : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖g p‖ ≤ C)
    (hw : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖w p‖ ≤ C)
    (hθg : ∀ t, t₁ ≤ t → θ t =ᵐ[volume] fun x => g (t, x))
    (huw : ∀ t, t₁ ≤ t → u t =ᵐ[volume] fun x => w (t, x))
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ioo t₁ T) :
    ((∫ r, deriv η r * ∫ y, g (max r t₁, y) * f y) +
      ∫ r, η r * ∫ y, g (max r t₁, y) * (fderiv ℝ f y (w (max r t₁, y)) - fracLap f y)) = 0 ∧
    ∫ r, η r * ∫ y, fderiv ℝ f y (w (max r t₁, y)) = 0 := by
  obtain ⟨hθm, hum, -, -, -, -, hdiv, hweak⟩ := hsol
  obtain ⟨hφs, hφc, hφt⟩ := sepTest_props hη hηc hf hfc
  have hφT : tsupport (fun q : ℝ × E => η q.1 * f q.2) ⊆ Iio T ×ˢ univ :=
    hφt.trans (prod_mono (hηs.trans Ioo_subset_Iio_self) le_rfl)
  have hae := ae_eq_repr_prod hθm hum hgc hwc hθg huw
  have hzero : ∀ r, r ∉ Ioo t₁ T → η r = 0 ∧ deriv η r = 0 := fun r hr =>
    eq_zero_and_deriv_eq_zero_of_notMem (fun h => hr (hηs h))
  have hzero0 : ∀ r, r ∉ Ioo 0 T → η r = 0 ∧ deriv η r = 0 := fun r hr =>
    hzero r (fun h => hr ⟨ht₁.trans h.1, h.2⟩)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hg (t₁, 0) ⟨mem_Ici.2 le_rfl, trivial⟩)
  -- integrability ingredients
  have hfi := testFn_integrable hf hfc
  have hDfi := testFn_integrable_fderiv hf hfc
  have hΛi := integrable_fracLap hN hf hfc
  have hηi : Integrable η := hη.continuous.integrable_of_hasCompactSupport hηc
  have hη'c : Continuous (deriv η) := hη.continuous_deriv (by simp)
  have hη'i : Integrable (deriv η) := hη'c.integrable_of_hasCompactSupport hηc.deriv
  have hc1 : Continuous fun q : ℝ × E => g (max q.1 t₁, q.2) :=
    hgc.comp ((continuous_fst.max continuous_const).prodMk continuous_snd)
  have hcw : Continuous fun q : ℝ × E => w (max q.1 t₁, q.2) :=
    hwc.comp ((continuous_fst.max continuous_const).prodMk continuous_snd)
  have hDfc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hc2 : Continuous fun q : ℝ × E => fderiv ℝ f q.2 (w (max q.1 t₁, q.2)) :=
    (hDfc.comp continuous_snd).clm_apply hcw
  have hm3 : Measurable fun q : ℝ × E => fracLap f q.2 :=
    (measurable_fracLap hf).comp measurable_snd
  have hDw : ∀ r, Integrable fun y => fderiv ℝ f y (w (max r t₁, y)) := fun r =>
    Integrable.mono' (hDfi.norm.mul_const C) ((hc2.comp (continuous_const.prodMk
      continuous_id)).aestronglyMeasurable) (ae_of_all _ fun y => ((fderiv ℝ f y).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (clamp_bounds hg hw r y).2 (norm_nonneg _)))
  have hgb : ∀ r, AEStronglyMeasurable (fun y => g (max r t₁, y)) volume ∧
      ∀ᵐ y ∂(volume : Measure E), ‖g (max r t₁, y)‖ ≤ C := fun r =>
    ⟨(hc1.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
      ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact (clamp_bounds hg hw r y).1⟩
  constructor
  · -- the evolution equation
    have hw1 := hweak _ hφs hφc hφT
    have h0 : ∫ x, θ 0 x * (η (0 : ℝ) * f x) = 0 := by
      rw [(hzero0 0 (fun h => lt_irrefl _ h.1)).1]; simp
    set J : ℝ × E → ℝ := fun q => g (max q.1 t₁, q.2) * (deriv η q.1 * f q.2 +
      η q.1 * (fderiv ℝ f q.2 (w (max q.1 t₁, q.2)) - fracLap f q.2))
    have hJ : ∀ᵐ q ∂((volume : Measure (ℝ × E)).restrict (Ioo 0 T ×ˢ univ)),
        θ q.1 q.2 * (fderiv ℝ (fun q : ℝ × E => η q.1 * f q.2) q (1, 0) +
          fderiv ℝ (fun q : ℝ × E => η q.1 * f q.2) q (0, u q.1 q.2) -
          fracLap (fun x => (fun q : ℝ × E => η q.1 * f q.2) (q.1, x)) q.2) = J q := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hae] with q hq
      rw [(fderiv_sepTest hη hf q 0).1, (fderiv_sepTest hη hf q (u q.1 q.2)).2]
      rw [fracLap_const_mul]
      by_cases hq1 : q.1 ∈ Ioo t₁ T
      · obtain ⟨h1, h2⟩ := hq hq1.1.le
        simp only [J, max_eq_left hq1.1.le, h1, h2, Prod.mk.eta]; ring
      · obtain ⟨h1, h2⟩ := hzero q.1 hq1; simp [J, h1, h2]
    simp only at hw1
    rw [h0, add_zero, integral_congr_ae hJ] at hw1
    have hJm : Measurable J := hc1.measurable.mul
      (((hη'c.comp continuous_fst).measurable.mul
          (hf.continuous.comp continuous_snd).measurable).add
        ((hη.continuous.comp continuous_fst).measurable.mul (hc2.measurable.sub hm3)))
    have hJi : Integrable J (volume.prod volume) := by
      refine Integrable.mono' (((hη'i.norm.mul_prod hfi.norm).const_mul C).add
        ((hηi.norm.mul_prod ((hDfi.norm.const_mul C).add hΛi.norm)).const_mul C))
        hJm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
      obtain ⟨h1, h2⟩ := clamp_bounds hg hw q.1 q.2
      have h3 : ‖fderiv ℝ f q.2 (w (max q.1 t₁, q.2))‖ ≤ C * ‖fderiv ℝ f q.2‖ :=
        ((fderiv ℝ f q.2).le_opNorm _).trans ((mul_le_mul_of_nonneg_left h2
          (norm_nonneg _)).trans_eq (mul_comm _ _))
      simp only [J, norm_mul, Real.norm_eq_abs, Pi.add_apply] at h3 ⊢
      calc |g (max q.1 t₁, q.2)| * |deriv η q.1 * f q.2 +
            η q.1 * (fderiv ℝ f q.2 (w (max q.1 t₁, q.2)) - fracLap f q.2)|
          ≤ C * (|deriv η q.1| * |f q.2| + |η q.1| * (C * ‖fderiv ℝ f q.2‖ + |fracLap f q.2|)) := by
            refine mul_le_mul h1 ?_ (abs_nonneg _) hC0
            refine (abs_add_le _ _).trans (add_le_add (abs_mul _ _).le ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h3 le_rfl))
              (abs_nonneg _)
        _ = _ := by ring
    rw [Measure.volume_eq_prod, setIntegral_prod J hJi.integrableOn] at hw1
    simp only [Measure.restrict_univ] at hw1
    have hin : ∀ r, ∫ y, J (r, y) = deriv η r * (∫ y, g (max r t₁, y) * f y) +
        η r * ∫ y, g (max r t₁, y) * (fderiv ℝ f y (w (max r t₁, y)) - fracLap f y) := by
      intro r
      have i1 : Integrable fun y => g (max r t₁, y) * f y := hfi.bdd_mul (hgb r).1 (hgb r).2
      have i2 : Integrable fun y => g (max r t₁, y) *
          (fderiv ℝ f y (w (max r t₁, y)) - fracLap f y) :=
        ((hDw r).sub hΛi).bdd_mul (hgb r).1 (hgb r).2
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _)
        (i2.const_mul _)]
      congr 1; funext y; simp only [J]; ring
    simp_rw [hin] at hw1
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by
      obtain ⟨h1, h2⟩ := hzero0 r hr; simp [h1, h2])] at hw1
    have hA := continuous_clamp_A hN hgc hwc hg hw hf hfc
    have hAi : Integrable fun y => C * (C * ‖fderiv ℝ f y‖ + |fracLap f y|) :=
      ((hDfi.norm.const_mul C).add hΛi.abs).const_mul C
    rw [integral_add (hη'i.mul_bdd (continuous_clamp_pairing hgc hg hfi).aestronglyMeasurable
      (ae_of_all _ (abs_clamp_m_le hg hfi))) (hηi.mul_bdd hA.aestronglyMeasurable
      (ae_of_all _ (abs_clamp_A_le hg hw hAi)))] at hw1
    exact hw1
  · -- the divergence-free condition
    have hw1 := hdiv _ hφs hφc
    set J : ℝ × E → ℝ := fun q => η q.1 * fderiv ℝ f q.2 (w (max q.1 t₁, q.2))
    have hJ : ∀ᵐ q ∂((volume : Measure (ℝ × E)).restrict (Ioo 0 T ×ˢ univ)),
        fderiv ℝ (fun q : ℝ × E => η q.1 * f q.2) q (0, u q.1 q.2) = J q := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hae] with q hq
      rw [(fderiv_sepTest hη hf q (u q.1 q.2)).2]
      by_cases hq1 : q.1 ∈ Ioo t₁ T
      · obtain ⟨h1, h2⟩ := hq hq1.1.le
        simp only [J, max_eq_left hq1.1.le, h2]
      · obtain ⟨h1, h2⟩ := hzero q.1 hq1; simp [J, h1]
    rw [integral_congr_ae hJ] at hw1
    have hJi : Integrable J (volume.prod volume) := by
      refine Integrable.mono' (hηi.norm.mul_prod (hDfi.norm.const_mul C))
        ((hη.continuous.comp continuous_fst).mul hc2).aestronglyMeasurable
        (ae_of_all _ fun q => ?_)
      obtain ⟨h1, h2⟩ := clamp_bounds hg hw q.1 q.2
      simp only [J, norm_mul]
      exact mul_le_mul_of_nonneg_left (((fderiv ℝ f q.2).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq (mul_comm _ _))) (norm_nonneg _)
    rw [Measure.volume_eq_prod, setIntegral_prod J hJi.integrableOn] at hw1
    simp only [Measure.restrict_univ, J, integral_const_mul] at hw1
    rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by
      simp [(hzero0 r hr).1])] at hw1

/-- **Weak time identity**: for `f ∈ C_c^∞(ℝᴺ)` and `t₁ ≤ s₁ ≤ s₂`,
`∫ g(s₂) f − ∫ g(s₁) f = ∫_{s₁}^{s₂} ∫ g(r, y)(∇f(y) · w(r, y) − Λf(y)) dy dr`. -/
theorem weak_time_identity (hN : 1 ≤ N) (hsol : ∀ T : ℝ, 0 < T → IsWeakSolution θ u (θ 0) T)
    (ht₁ : 0 < t₁) (hgc : Continuous g) (hwc : Continuous w)
    (hg : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖g p‖ ≤ C)
    (hw : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖w p‖ ≤ C)
    (hθg : ∀ t, t₁ ≤ t → θ t =ᵐ[volume] fun x => g (t, x))
    (huw : ∀ t, t₁ ≤ t → u t =ᵐ[volume] fun x => w (t, x))
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {s₁ s₂ : ℝ} (h1 : t₁ ≤ s₁)
    (h12 : s₁ ≤ s₂) :
    (∫ y, g (s₂, y) * f y) - ∫ y, g (s₁, y) * f y =
      ∫ r in s₁..s₂, ∫ y, g (r, y) * (fderiv ℝ f y (w (r, y)) - fracLap f y) := by
  have hT : t₁ < s₂ + 1 := by linarith
  set m : ℝ → ℝ := fun r => ∫ y, g (max r t₁, y) * f y with hm
  set A : ℝ → ℝ := fun r =>
    ∫ y, g (max r t₁, y) * (fderiv ℝ f y (w (max r t₁, y)) - fracLap f y) with hA
  have hmc : Continuous m := continuous_clamp_pairing hgc hg (testFn_integrable hf hfc)
  have hAc : Continuous A := continuous_clamp_A hN hgc hwc hg hw hf hfc
  have hprim : ∀ r, HasDerivAt (fun r => ∫ r' in t₁..r, A r') (A r) r := fun r =>
    (hAc.integral_hasStrictDerivAt t₁ r).hasDerivAt
  have hPc : Continuous fun r => ∫ r' in t₁..r, A r' :=
    continuous_iff_continuousAt.2 fun r => (hprim r).continuousAt
  set q : ℝ → ℝ := fun r => m r - ∫ r' in t₁..r, A r' with hq
  have hqc : Continuous q := hmc.sub hPc
  have hzero : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo t₁ (s₂ + 1) →
      ∫ r, q r * deriv η r = 0 := by
    intro η hη hηc hηs
    obtain ⟨hW, -⟩ := weak_sep hN (hsol (s₂ + 1) (by linarith)) ht₁ hgc hwc hg hw hθg huw hf hfc
      hη hηc hηs
    have hη'c : Continuous (deriv η) := hη.continuous_deriv (by simp)
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun r => ∫ r' in t₁..r, A r') (v := η) (u' := A) (v' := deriv η)
      (fun r _ => hprim r) (fun r _ => ((hη.differentiable (by simp)) r).hasDerivAt)
      ((hPc.mul hη'c).integrable_of_hasCompactSupport hηc.deriv.mul_left)
      ((hAc.mul hη.continuous).integrable_of_hasCompactSupport hηc.mul_left)
      ((hPc.mul hη.continuous).integrable_of_hasCompactSupport hηc.mul_left)
    have e : ∫ r, q r * deriv η r = (∫ r, deriv η r * m r) + ∫ r, η r * A r := by
      simp only [q, sub_mul]
      rw [integral_sub (f := fun r => m r * deriv η r)
        (g := fun r => (∫ r' in t₁..r, A r') * deriv η r)
        ((hmc.mul hη'c).integrable_of_hasCompactSupport hηc.deriv.mul_left)
        ((hPc.mul hη'c).integrable_of_hasCompactSupport hηc.deriv.mul_left), hibp]
      simp only [mul_comm (deriv η _), mul_comm (η _)]
      ring
    rw [e]; exact hW
  obtain ⟨k, hk⟩ := DuBoisReymond.eq_const_of_integral_mul_deriv_eq_zero hT hqc hzero
  have hk' : ∀ r, t₁ ≤ r → r < s₂ + 1 → q r = k := by
    intro r hr hrT
    rcases hr.lt_or_eq with hr | rfl
    · exact hk r ⟨hr, hrT⟩
    · have hlim : Tendsto q (𝓝[>] t₁) (𝓝 k) :=
        tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT hT)
          (fun r hr => (hk r hr).symm))
      exact tendsto_nhds_unique ((hqc.tendsto t₁).mono_left nhdsWithin_le_nhds) hlim
  have e1 := hk' s₁ h1 (by linarith)
  have e2 := hk' s₂ (h1.trans h12) (by linarith)
  simp only [q, m, max_eq_left h1, max_eq_left (h1.trans h12)] at e1 e2
  have hsub := intervalIntegral.integral_interval_sub_left
    (hAc.intervalIntegrable (μ := volume) t₁ s₂) (hAc.intervalIntegrable (μ := volume) t₁ s₁)
  have hAA : ∫ r in s₁..s₂, A r =
      ∫ r in s₁..s₂, ∫ y, g (r, y) * (fderiv ℝ f y (w (r, y)) - fracLap f y) :=
    intervalIntegral.integral_congr (fun r hr => by
      rw [uIcc_of_le h12] at hr; simp only [A, max_eq_left (h1.trans hr.1)])
  linarith

/-- **`div w(s) = 0`** for every `s > t₁`: `∫ ∇f · w(s) = 0` for `f ∈ C_c^∞(ℝᴺ)`. -/
theorem divFree_slice (hN : 1 ≤ N) (hsol : ∀ T : ℝ, 0 < T → IsWeakSolution θ u (θ 0) T)
    (ht₁ : 0 < t₁) (hgc : Continuous g) (hwc : Continuous w)
    (hg : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖g p‖ ≤ C)
    (hw : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖w p‖ ≤ C)
    (hθg : ∀ t, t₁ ≤ t → θ t =ᵐ[volume] fun x => g (t, x))
    (huw : ∀ t, t₁ ≤ t → u t =ᵐ[volume] fun x => w (t, x))
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {s : ℝ} (hs : t₁ < s) :
    ∫ y, fderiv ℝ f y (w (s, y)) = 0 := by
  have hDfc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hQc : Continuous fun r => ∫ y, fderiv ℝ f y (w (max r t₁, y)) := by
    refine continuous_of_dominated (bound := fun y => ‖fderiv ℝ f y‖ * C) (fun r => ?_)
      (fun r => ae_of_all _ fun y => ((fderiv ℝ f y).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (clamp_bounds hg hw r y).2 (norm_nonneg _)))
      ((testFn_integrable_fderiv hf hfc).norm.mul_const C) (ae_of_all _ fun y => by fun_prop)
    exact (hDfc.clm_apply (hwc.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have h := PDEResLib.TestFunctionPairing.eq_zero_of_integral_mul_eq_zero_of_continuousOn
    (μ := volume) isOpen_Ioo hQc.continuousOn (fun η hη hηc hηs =>
      (weak_sep hN (hsol (s + 1) (by linarith)) ht₁ hgc hwc hg hw hθg huw hf hfc hη hηc hηs).2)
    s ⟨hs, by linarith⟩
  simpa [max_eq_left hs.le] using h

end Weak

end CaffarelliVasseur2010
