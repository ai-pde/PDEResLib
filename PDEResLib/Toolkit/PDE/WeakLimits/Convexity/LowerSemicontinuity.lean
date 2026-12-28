import Mathlib.Analysis.Convex.Approximation
import Mathlib.MeasureTheory.Function.Holder
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.DunfordPettis

/-!
# Convex integrals are weakly lower semicontinuous

Let `φ` be a convex lower semicontinuous function on a separable normed space `F`, and let
`fₙ, f₀` be functions on a `σ`-finite measure space such that the integrals of `fₙ` over every set
of finite measure converge weakly to the integral of `f₀`. Then
`∫ φ⁺(f₀) ≤ liminf ∫ φ⁺(fₙ)`, where `φ⁺ = max(φ, 0)`.

The hypothesis holds for sequences which converge weakly in some `Lᵖ`, `1 ≤ p < ∞`, or weakly-* in
`L^∞`.

## Main definitions

* `PDEResLib.TendstoSetIntegral f f₀ μ`: convergence of the integrals over sets of finite measure.

## Main results

* `PDEResLib.TendstoWeakL1.tendstoSetIntegral`, `PDEResLib.tendstoSetIntegral_of_weakTendsto_Lp`.
* `PDEResLib.TendstoSetIntegral.lintegral_convex_le_liminf`: **weak lower semicontinuity**.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Convergence of the integrals over all sets of finite measure, tested with functionals. -/
structure TendstoSetIntegral (f : ℕ → α → F) (f₀ : α → F) (μ : Measure α) : Prop where
  /-- The members are integrable on sets of finite measure. -/
  integrableOn : ∀ n s, MeasurableSet s → μ s < ⊤ → IntegrableOn (f n) s μ
  /-- The limit is integrable on sets of finite measure. -/
  integrableOn_limit : ∀ s, MeasurableSet s → μ s < ⊤ → IntegrableOn f₀ s μ
  /-- The integrals converge. -/
  tendsto : ∀ s, MeasurableSet s → μ s < ⊤ → ∀ ℓ : F →L[ℝ] ℝ,
    Tendsto (fun n ↦ ∫ x in s, ℓ (f n x) ∂μ) atTop (𝓝 (∫ x in s, ℓ (f₀ x) ∂μ))

/-- Convergence of the integrals over sets is inherited by measurable subsets. -/
theorem TendstoSetIntegral.restrict {f : ℕ → α → F} {f₀ : α → F} (h : TendstoSetIntegral f f₀ μ)
    {t : Set α} (ht : MeasurableSet t) : TendstoSetIntegral f f₀ (μ.restrict t) := by
  have e {s : Set α} (hs : MeasurableSet s) :
      (μ.restrict t).restrict s = μ.restrict (s ∩ t) := Measure.restrict_restrict hs
  have hfin {s : Set α} (hs : MeasurableSet s) (hμs : μ.restrict t s < ⊤) : μ (s ∩ t) < ⊤ := by
    rwa [Measure.restrict_apply hs] at hμs
  refine ⟨fun n s hs hμs ↦ ?_, fun s hs hμs ↦ ?_, fun s hs hμs ℓ ↦ ?_⟩
  · rw [IntegrableOn, e hs]
    exact h.integrableOn n _ (hs.inter ht) (hfin hs hμs)
  · rw [IntegrableOn, e hs]
    exact h.integrableOn_limit _ (hs.inter ht) (hfin hs hμs)
  · rw [e hs]
    exact h.tendsto _ (hs.inter ht) (hfin hs hμs) ℓ

/-- Weak convergence in `L¹` implies convergence of the integrals over sets. -/
theorem TendstoWeakL1.tendstoSetIntegral {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : ℕ → α → H} {f₀ : α → H} (h : TendstoWeakL1 f f₀ μ)
    (hf : ∀ n, Integrable (f n) μ) (hf₀ : Integrable f₀ μ) : TendstoSetIntegral f f₀ μ where
  integrableOn n s _ _ := (hf n).integrableOn
  integrableOn_limit s _ _ := hf₀.integrableOn
  tendsto s hs _ ℓ := by
    set ξ := (InnerProductSpace.toDual ℝ H).symm ℓ
    have hξ (z : H) : ℓ z = ⟪z, ξ⟫ := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    have e (w : α → H) : ∫ x in s, ℓ (w x) ∂μ = ∫ x, ⟪w x, s.indicator (fun _ ↦ ξ) x⟫ ∂μ := by
      rw [← integral_indicator hs]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ s <;> simp [hx, hξ]
    simp only [e]
    exact h.tendsto_integral (stronglyMeasurable_const.indicator hs) (C := ‖ξ‖)
      fun x ↦ norm_indicator_le_norm_self (fun _ ↦ ξ) x

/-- Weak convergence in `Lᵖ`, `p ≥ 1`, implies convergence of the integrals over sets. -/
theorem tendstoSetIntegral_of_weakTendsto_Lp {p : ℝ≥0∞} [Fact (1 ≤ p)] [CompleteSpace F]
    {f : ℕ → Lp F p μ} {f₀ : Lp F p μ} (h : WeakConv.WeakTendsto f f₀) :
    TendstoSetIntegral (fun n ↦ f n) f₀ μ where
  integrableOn n s _ hμs := by
    have : IsFiniteMeasure (μ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact ((Lp.memLp (f n)).restrict s).integrable Fact.out
  integrableOn_limit s _ hμs := by
    have : IsFiniteMeasure (μ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact ((Lp.memLp f₀).restrict s).integrable Fact.out
  tendsto s hs hμs ℓ := by
    have hq : ENNReal.HolderConjugate p (ENNReal.conjExponent p) := .conjExponent Fact.out
    have hq1 : Fact (1 ≤ ENNReal.conjExponent p) := ⟨hq.symm.one_le⟩
    set B := (ContinuousLinearMap.id ℝ (F →L[ℝ] ℝ)).flip
    set g := indicatorConstLp (ENNReal.conjExponent p) hs hμs.ne ℓ
    have e (w : Lp F p μ) : B.lpPairing μ p (ENNReal.conjExponent p) w g =
        ∫ x in s, ℓ (w x) ∂μ := by
      rw [B.lpPairing_eq_integral, ← integral_indicator hs]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := ENNReal.conjExponent p) (hs := hs)
        (hμs := hμs.ne) (c := ℓ)] with x hx
      rw [show g x = _ from hx]
      by_cases hxs : x ∈ s <;> simp [hxs, B]
    have := h ((B.lpPairing μ p (ENNReal.conjExponent p)).flip g)
    simpa only [ContinuousLinearMap.flip_apply, e] using this

variable {f : ℕ → α → F} {f₀ : α → F}

/-- The bound with one affine minorant. -/
private theorem setLIntegral_affine_le_liminf (h : TendstoSetIntegral f f₀ μ)
    (hf₀ : StronglyMeasurable f₀) {φ : F → ℝ} {ℓ : F →L[ℝ] ℝ} {c : ℝ} (hℓ : ∀ z, ℓ z + c ≤ φ z)
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s < ⊤) :
    ∫⁻ x in s, ENNReal.ofReal (ℓ (f₀ x) + c) ∂μ ≤
      liminf (fun n ↦ ∫⁻ x in s, ENNReal.ofReal (φ (f n x)) ∂μ) atTop := by
  have hm : Measurable fun x ↦ ℓ (f₀ x) + c :=
    ((ℓ.continuous.comp_stronglyMeasurable hf₀).measurable).add_const c
  set t := s ∩ {x | 0 ≤ ℓ (f₀ x) + c} with ht
  have htm : MeasurableSet t := hs.inter (measurableSet_le measurable_const hm)
  have hμt : μ t < ⊤ := (measure_mono inter_subset_left).trans_lt hμs
  have : IsFiniteMeasure (μ.restrict t) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hi {w : α → F} (hw : IntegrableOn w t μ) :
      Integrable (fun x ↦ ℓ (w x) + c) (μ.restrict t) :=
    (ℓ.integrable_comp hw).add (integrable_const c)
  have e1 : ∫⁻ x in s, ENNReal.ofReal (ℓ (f₀ x) + c) ∂μ =
      ENNReal.ofReal (∫ x in t, (ℓ (f₀ x) + c) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi (h.integrableOn_limit t htm hμt))
      ((ae_restrict_iff' htm).2 (.of_forall fun x hx ↦ hx.2)), ← lintegral_indicator hs,
      ← lintegral_indicator htm]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxs : x ∈ s
    · by_cases hx : 0 ≤ ℓ (f₀ x) + c
      · rw [indicator_of_mem hxs, indicator_of_mem (show x ∈ t from ⟨hxs, hx⟩)]
      · rw [indicator_of_mem hxs, indicator_of_notMem (fun hh : x ∈ t ↦ hx hh.2),
          ENNReal.ofReal_of_nonpos (not_le.1 hx).le]
    · rw [indicator_of_notMem hxs, indicator_of_notMem fun hh : x ∈ t ↦ hxs hh.1]
  have h1 : Tendsto (fun n ↦ ENNReal.ofReal (∫ x in t, (ℓ (f n x) + c) ∂μ)) atTop
      (𝓝 (ENNReal.ofReal (∫ x in t, (ℓ (f₀ x) + c) ∂μ))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h2 := (h.tendsto t htm hμt ℓ).add_const (∫ x in t, c ∂μ)
    rw [← integral_add (ℓ.integrable_comp (h.integrableOn_limit t htm hμt))
      (integrable_const c)] at h2
    refine h2.congr fun n ↦ ?_
    rw [← integral_add (ℓ.integrable_comp (h.integrableOn n t htm hμt)) (integrable_const c)]
  rw [e1, ← h1.liminf_eq]
  refine liminf_le_liminf (.of_forall fun n ↦ ?_)
  calc ENNReal.ofReal (∫ x in t, (ℓ (f n x) + c) ∂μ)
      ≤ ∫⁻ x in t, ENNReal.ofReal (ℓ (f n x) + c) ∂μ := by
        rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part
          (hi (h.integrableOn n t htm hμt))]
        exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
          ENNReal.ofReal_toReal_le
    _ ≤ ∫⁻ x in t, ENNReal.ofReal (φ (f n x)) ∂μ :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hℓ _)
    _ ≤ ∫⁻ x in s, ENNReal.ofReal (φ (f n x)) ∂μ :=
        lintegral_mono_set inter_subset_left

/-- The bound with finitely many affine minorants, by induction and localisation. -/
private theorem setLIntegral_sup_affine_le_liminf (h : TendstoSetIntegral f f₀ μ)
    (hf₀ : StronglyMeasurable f₀) {φ : F → ℝ} {ℓ : ℕ → F →L[ℝ] ℝ} {c : ℕ → ℝ}
    (hℓ : ∀ i z, ℓ i z + c i ≤ φ z) (K : ℕ) {s : Set α} (hs : MeasurableSet s) (hμs : μ s < ⊤) :
    ∫⁻ x in s, partialSups (fun i ↦ ENNReal.ofReal (ℓ i (f₀ x) + c i)) K ∂μ ≤
      liminf (fun n ↦ ∫⁻ x in s, ENNReal.ofReal (φ (f n x)) ∂μ) atTop := by
  have hm (i : ℕ) : Measurable fun x ↦ ENNReal.ofReal (ℓ i (f₀ x) + c i) :=
    (((ℓ i).continuous.comp_stronglyMeasurable hf₀).measurable.add_const _).ennreal_ofReal
  have hmK (K : ℕ) :
      Measurable fun x ↦ partialSups (fun i ↦ ENNReal.ofReal (ℓ i (f₀ x) + c i)) K := by
    induction K with
    | zero => simpa only [partialSups_zero] using hm 0
    | succ K ih =>
      simp only [partialSups_add_one]
      exact ih.sup (hm _)
  induction K generalizing s with
  | zero =>
    simp only [partialSups_zero]
    exact setLIntegral_affine_le_liminf h hf₀ (hℓ 0) hs hμs
  | succ K ih =>
    simp only [partialSups_add_one]
    set P : α → ℝ≥0∞ := fun x ↦ partialSups (fun i ↦ ENNReal.ofReal (ℓ i (f₀ x) + c i)) K
    set Q : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (ℓ (K + 1) (f₀ x) + c (K + 1))
    set T : Set α := {x | P x ≤ Q x}
    have hT : MeasurableSet T := measurableSet_le (hmK K) (hm _)
    have a1 : ∫⁻ x in s ∩ T, P x ⊔ Q x ∂μ ≤
        liminf (fun n ↦ ∫⁻ x in s ∩ T, ENNReal.ofReal (φ (f n x)) ∂μ) atTop := by
      refine le_trans (le_of_eq ?_) (setLIntegral_affine_le_liminf h hf₀ (hℓ (K + 1))
        (hs.inter hT) ((measure_mono inter_subset_left).trans_lt hμs))
      exact setLIntegral_congr_fun (hs.inter hT) fun x hx ↦ sup_eq_right.2 hx.2
    have a2 : ∫⁻ x in s \ T, P x ⊔ Q x ∂μ ≤
        liminf (fun n ↦ ∫⁻ x in s \ T, ENNReal.ofReal (φ (f n x)) ∂μ) atTop := by
      refine le_trans (le_of_eq ?_) (ih (hs.diff hT)
        ((measure_mono sdiff_subset).trans_lt hμs))
      exact setLIntegral_congr_fun (hs.diff hT) fun x hx ↦ sup_eq_left.2 (not_le.1 hx.2).le
    rw [← lintegral_inter_add_sdiff _ s hT]
    refine (add_le_add a1 a2).trans ((ENNReal.le_liminf_add _ _).trans (le_of_eq ?_))
    congr 1
    funext n
    exact lintegral_inter_add_sdiff _ s hT

/-- **Convex integrals are weakly lower semicontinuous**: if `φ` is convex and lower
semicontinuous and the integrals of `fₙ` over sets of finite measure converge weakly to those of
`f₀`, then `∫ φ⁺(f₀) ≤ liminf ∫ φ⁺(fₙ)`. For `φ ≥ 0` this is the statement for `φ` itself. -/
theorem TendstoSetIntegral.lintegral_convex_le_liminf [SigmaFinite μ] [SecondCountableTopology F]
    (h : TendstoSetIntegral f f₀ μ) (hf₀ : AEStronglyMeasurable f₀ μ) {φ : F → ℝ}
    (hφ : ConvexOn ℝ univ φ) (hc : LowerSemicontinuous φ) :
    ∫⁻ x, ENNReal.ofReal (φ (f₀ x)) ∂μ ≤
      liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (φ (f n x)) ∂μ) atTop := by
  wlog hm : StronglyMeasurable f₀ generalizing f₀
  · have e := hf₀.ae_eq_mk
    have h' : TendstoSetIntegral f (hf₀.mk f₀) μ :=
      { integrableOn := h.integrableOn
        integrableOn_limit := fun s hs hμs ↦
          (h.integrableOn_limit s hs hμs).congr (ae_restrict_of_ae e)
        tendsto := fun s hs hμs ℓ ↦ by
          have e' : ∫ x in s, ℓ (f₀ x) ∂μ = ∫ x in s, ℓ (hf₀.mk f₀ x) ∂μ := by
            refine integral_congr_ae (ae_restrict_of_ae ?_)
            filter_upwards [e] with x hx
            rw [hx]
          rw [← e']
          exact h.tendsto s hs hμs ℓ }
    refine le_trans (le_of_eq (lintegral_congr_ae ?_))
      (this h' hf₀.stronglyMeasurable_mk.aestronglyMeasurable hf₀.stronglyMeasurable_mk)
    filter_upwards [e] with x hx
    rw [hx]
  obtain ⟨ℓ, c, hle, hsup⟩ := hφ.real_univ_sSup_of_nat_affine_eq hc
  have hℓ (i : ℕ) (z : F) : ℓ i z + c i ≤ φ z := hle i z
  have hsup' (z : F) : ENNReal.ofReal (φ z) = ⨆ i, ENNReal.ofReal (ℓ i z + c i) := by
    have h1 : φ z = ⨆ i, (ℓ i z + c i) := by
      have := congrFun hsup z
      rw [iSup_apply] at this
      exact this.symm
    refine le_antisymm ?_ (iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (hℓ i z))
    rw [h1]
    rcases eq_or_ne (⨆ i, ENNReal.ofReal (ℓ i z + c i)) ⊤ with ht | ht
    · exact ht ▸ le_top
    · exact ENNReal.ofReal_le_of_le_toReal (ciSup_le fun i ↦
        (ENNReal.ofReal_le_iff_le_toReal ht).1 (le_iSup (fun i ↦ ENNReal.ofReal (ℓ i z + c i)) i))
  have hmm (i : ℕ) : Measurable fun x ↦ ENNReal.ofReal (ℓ i (f₀ x) + c i) :=
    (((ℓ i).continuous.comp_stronglyMeasurable hm).measurable.add_const _).ennreal_ofReal
  have hmK (K : ℕ) :
      Measurable fun x ↦ partialSups (fun i ↦ ENNReal.ofReal (ℓ i (f₀ x) + c i)) K := by
    induction K with
    | zero => simpa only [partialSups_zero] using hmm 0
    | succ K ih =>
      simp only [partialSups_add_one]
      exact ih.sup (hmm _)
  -- exhaust the space by sets of finite measure, and use finitely many minorants
  have key (j : ℕ) : ∫⁻ x in spanningSets μ j, ENNReal.ofReal (φ (f₀ x)) ∂μ ≤
      liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (φ (f n x)) ∂μ) atTop := by
    have e : ∫⁻ x in spanningSets μ j, ENNReal.ofReal (φ (f₀ x)) ∂μ =
        ∫⁻ x in spanningSets μ j,
          ⨆ K, partialSups (fun i ↦ ENNReal.ofReal (ℓ i (f₀ x) + c i)) K ∂μ :=
      lintegral_congr fun x ↦ by rw [hsup', iSup_partialSups_eq]
    rw [e, lintegral_iSup hmK fun i k hik x ↦ (partialSups _).mono hik]
    refine iSup_le fun K ↦ (setLIntegral_sup_affine_le_liminf h hm hℓ K
      (measurableSet_spanningSets μ j) (measure_spanningSets_lt_top μ j)).trans ?_
    exact liminf_le_liminf (.of_forall fun n ↦ setLIntegral_le_lintegral _ _)
  rw [← setLIntegral_univ, ← iUnion_spanningSets μ,
    setLIntegral_iUnion_of_directed _ (monotone_spanningSets μ).directed_le]
  exact iSup_le key

end PDEResLib
