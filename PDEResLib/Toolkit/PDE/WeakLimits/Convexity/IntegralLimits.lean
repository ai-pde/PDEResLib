import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Limits of integrals from lower bounds and from approximation

## Main results

* `PDEResLib.tendsto_of_forall_exists_dist_le`: a uniform limit of convergent functions converges.
* `PDEResLib.lintegral_iSup_le_liminf_of_forall_setLIntegral_le`: if the integrals of `gᵢ` over all
  sets of finite measure are at most the lower limit of the integrals of `Fₙ`, then the same is
  true for `supᵢ gᵢ`.
* `PDEResLib.tendsto_integral_of_lintegral_le_liminf`: if the integrals of `C + f ≥ 0` and
  `C - f ≥ 0` are lower semicontinuous along a sequence of measures, then `∫ f` is continuous.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace PDEResLib

/-- If for every `ε > 0` there is a function `g` with `g → b`, `dist (f i) (g i) ≤ ε` eventually
and `dist a b ≤ ε`, then `f → a`. -/
theorem tendsto_of_forall_exists_dist_le {ι X : Type*} [PseudoMetricSpace X]
    {l : Filter ι} {f : ι → X} {a : X} (h : ∀ ε : ℝ, 0 < ε → ∃ (g : ι → X) (b : X),
      (∀ᶠ i in l, dist (f i) (g i) ≤ ε) ∧ dist a b ≤ ε ∧ Tendsto g l (𝓝 b)) :
    Tendsto f l (𝓝 a) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨g, b, h1, h2, h3⟩ := h (ε / 3) (by positivity)
  filter_upwards [h1, Metric.tendsto_nhds.1 h3 (ε / 3) (by positivity)] with i hi hi'
  rw [dist_comm] at h2
  linarith [dist_triangle4 (f i) (g i) b a]

/-- **Localisation of lower bounds**: if `∫_s gᵢ ≤ liminf ∫_s Fₙ` for all `i` and all sets `s` of
finite measure, then `∫ supᵢ gᵢ ≤ liminf ∫ Fₙ`. -/
theorem lintegral_iSup_le_liminf_of_forall_setLIntegral_le {α ι κ : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] [Countable ι] {l : Filter κ} {g : ι → α → ℝ≥0∞}
    {F : κ → α → ℝ≥0∞} (hg : ∀ i, Measurable (g i))
    (h : ∀ i s, MeasurableSet s → μ s < ⊤ →
      ∫⁻ x in s, g i x ∂μ ≤ liminf (fun n ↦ ∫⁻ x in s, F n x ∂μ) l) :
    ∫⁻ x, ⨆ i, g i x ∂μ ≤ liminf (fun n ↦ ∫⁻ x, F n x ∂μ) l := by
  have hm (J : Finset ι) : Measurable fun x ↦ J.sup fun i ↦ g i x := by
    simp only [Finset.sup_eq_iSup]
    exact .biSup _ J.countable_toSet fun i _ ↦ hg i
  have key (J : Finset ι) : ∀ s, MeasurableSet s → μ s < ⊤ →
      ∫⁻ x in s, J.sup (fun i ↦ g i x) ∂μ ≤ liminf (fun n ↦ ∫⁻ x in s, F n x ∂μ) l := by
    induction J using Finset.cons_induction with
    | empty => simp
    | cons i J hi ih =>
      intro s hs hμs
      -- split `s` along the set where `gᵢ` is the larger function
      set T : Set α := {x | J.sup (fun i ↦ g i x) ≤ g i x}
      have hT : MeasurableSet T := measurableSet_le (hm J) (hg i)
      simp only [Finset.sup_cons]
      simp only [← lintegral_inter_add_sdiff _ s hT]
      refine (add_le_add ((setLIntegral_congr_fun (hs.inter hT) fun x hx ↦
        sup_eq_left.2 hx.2).trans_le (h i _ (hs.inter hT) (measure_inter_lt_top_of_left_ne_top
          hμs.ne))) ((setLIntegral_congr_fun (hs.diff hT) fun x hx ↦ sup_eq_right.2
        (not_le.1 hx.2).le).trans_le (ih _ (hs.diff hT)
          ((measure_mono sdiff_subset).trans_lt hμs)))).trans (ENNReal.le_liminf_add _ _)
  rw [← setLIntegral_univ, ← iUnion_spanningSets μ,
    setLIntegral_iUnion_of_directed _ (monotone_spanningSets μ).directed_le]
  refine iSup_le fun j ↦ ?_
  rw [lintegral_congr fun x ↦ (iSup_eq_iSup_finset fun i ↦ g i x).trans
    (iSup_congr fun J ↦ (Finset.sup_eq_iSup J _).symm),
    lintegral_iSup_directed_of_measurable hm
    (directed_of_isDirected_le fun J K hJK x ↦ Finset.sup_mono hJK)]
  exact iSup_le fun J ↦ (key J _ (measurableSet_spanningSets μ j)
    (measure_spanningSets_lt_top μ j)).trans
      (liminf_le_liminf (.of_forall fun n ↦ setLIntegral_le_lintegral _ _))

/-- Let `|f| ≤ C` and let `νᵢ` be finite measures with `νᵢ(univ) → ν(univ)`. If
`∫ (C ± f) dν ≤ liminf ∫ (C ± f) dνᵢ` for both signs, then `∫ f dνᵢ → ∫ f dν`. -/
theorem tendsto_integral_of_lintegral_le_liminf {X ι : Type*} [MeasurableSpace X] {l : Filter ι}
    {ν : Measure X} [IsFiniteMeasure ν] {νs : ι → Measure X} [∀ i, IsFiniteMeasure (νs i)]
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hu : Tendsto (fun i ↦ νs i univ) l (𝓝 (ν univ)))
    (h1 : ∫⁻ x, ENNReal.ofReal (C + f x) ∂ν ≤
      liminf (fun i ↦ ∫⁻ x, ENNReal.ofReal (C + f x) ∂νs i) l)
    (h2 : ∫⁻ x, ENNReal.ofReal (C - f x) ∂ν ≤
      liminf (fun i ↦ ∫⁻ x, ENNReal.ofReal (C - f x) ∂νs i) l) :
    Tendsto (fun i ↦ ∫ x, f x ∂νs i) l (𝓝 (∫ x, f x ∂ν)) := by
  have low {g : X → ℝ} (hg : Measurable g) (hgC : ∀ x, |g x| ≤ C)
      (h : ∫⁻ x, ENNReal.ofReal (C + g x) ∂ν ≤
        liminf (fun i ↦ ∫⁻ x, ENNReal.ofReal (C + g x) ∂νs i) l) {a : ℝ} (ha : a < ∫ x, g x ∂ν) :
      ∀ᶠ i in l, a < ∫ x, g x ∂νs i := by
    have h0 (x : X) : 0 ≤ C + g x := neg_le_iff_add_nonneg'.1 (neg_le_of_abs_le (hgC x))
    have hi (m : Measure X) [IsFiniteMeasure m] : Integrable g m :=
      .of_bound hg.aestronglyMeasurable C (.of_forall hgC)
    have e (m : Measure X) [IsFiniteMeasure m] :
        ∫ x, (C + g x) ∂m = m.real univ * C + ∫ x, g x ∂m := by
      rw [integral_add (integrable_const _) (hi m), integral_const, smul_eq_mul]
    have hr : Tendsto (fun i ↦ (νs i).real univ * C) l (𝓝 (ν.real univ * C)) :=
      ((ENNReal.tendsto_toReal (measure_ne_top ν _)).comp hu).mul_const _
    obtain ⟨b, hab, hb⟩ := exists_between ha
    have h3 : ∀ᶠ i in l, ν.real univ * C + b < ∫ x, (C + g x) ∂νs i := by
      rcases lt_or_ge (ν.real univ * C + b) 0 with hn | hn
      · exact .of_forall fun i ↦ hn.trans_le (integral_nonneg h0)
      have e' (m : Measure X) [IsFiniteMeasure m] :=
        ofReal_integral_eq_lintegral_ofReal ((integrable_const C).add (hi m)) (.of_forall h0)
      simp only [Pi.add_apply] at e'
      simp only [← e'] at h
      refine (eventually_lt_of_lt_liminf (lt_of_lt_of_le ?_ h)).mono fun i ↦
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hn).1
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hn).2 (by rw [e]; linarith)
    filter_upwards [hr.eventually_lt_const (lt_add_of_pos_right _ (sub_pos.2 hab)), h3] with i h4 h5
    rw [e] at h5
    linarith
  refine tendsto_order.2 ⟨fun a ha ↦ low hf hC h1 ha, fun a ha ↦ ?_⟩
  filter_upwards [low hf.neg (fun x ↦ (abs_neg _).trans_le (hC x)) h2
    (a := -a) (by simpa [integral_neg] using ha)] with n hn
  simpa [integral_neg] using hn

end PDEResLib
