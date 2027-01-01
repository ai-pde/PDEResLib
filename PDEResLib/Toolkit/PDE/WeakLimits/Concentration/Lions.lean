import PDEResLib.Toolkit.PDE.WeakLimits.Concentration.BrezisLieb
import PDEResLib.Toolkit.PDE.WeakLimits.Concentration.CriticalSpace
import PDEResLib.Toolkit.PDE.WeakLimits.Concentration.ReverseHolder
import PDEResLib.Toolkit.PDE.WeakLimits.Convexity.LowerSemicontinuity

/-!
# Concentration at the critical Sobolev exponent

Let `1 ≤ p < n` and `1/q = 1/p - 1/n`. Let `uₙ` be functions in `W^{1,p}(E; F)` which converge to
`u` almost everywhere, locally in `Lᵖ`, and with weakly convergent gradients, and suppose that
`|Duₙ|ᵖ dx → m` and `|uₙ|^q dx → ν` in the sense of measures. Then compactness in `L^q` can only
fail at countably many points (P.-L. Lions):

* `ν = |u|^q dx + ∑ ν_x δ_x`, the sum extending over the atoms `x` of `m`;
* `m ≥ |Du|ᵖ dx + ∑ m_x δ_x`;
* `ν_x^{1/q} ≤ S m_x^{1/p}`, where `S` is a constant of the Sobolev inequality.

## Main definitions

* `PDEResLib.TendstoVague g m μ`: `gₙ dμ → m`, tested with continuous functions `φ ≥ 0` of compact
  support.

## Main results

* `PDEResLib.TendstoVague.withDensity_le`: Fatou's lemma for limit measures.
* `PDEResLib.MemD1.concentration_compactness`: the theorem of Lions for functions in `L^q` with
  gradients in `Lᵖ`, with any constant `S` for which the Sobolev inequality holds.
* `PDEResLib.concentration_compactness`: the theorem in `W^{1,p}`, with Mathlib's constant.
-/

open MeasureTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The measures `gₙ dμ` converge to `m`, tested with continuous `φ ≥ 0` of compact support. -/
def TendstoVague (g : ℕ → E → ℝ≥0∞) (m μ : Measure E) : Prop :=
  ∀ φ : E → ℝ, Continuous φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
    Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (φ x) * g n x ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (φ x) ∂m))

/-- If `θ ≥ 1` on `s`, then `∫_s g ≤ ∫ θ g`. -/
private theorem setLIntegral_le_lintegral_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) {θ : X → ℝ≥0∞} (hθ : ∀ x ∈ s, 1 ≤ θ x) (g : X → ℝ≥0∞) :
    ∫⁻ x in s, g x ∂μ ≤ ∫⁻ x, θ x * g x ∂μ :=
  (setLIntegral_mono' hs fun x hx ↦ le_mul_of_one_le_left zero_le (hθ x hx)).trans
    (setLIntegral_le_lintegral _ _)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- If `0 ≤ φ ≤ 1` is supported in `s`, then `∫ φ g ≤ ∫_s g`. -/
private theorem lintegral_mul_le_setLIntegral {μ : Measure E} {s : Set E} (hs : MeasurableSet s)
    {φ : E → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hφs : tsupport φ ⊆ s) (g : E → ℝ≥0∞) :
    ∫⁻ x, ENNReal.ofReal (φ x) * g x ∂μ ≤ ∫⁻ x in s, g x ∂μ := by
  rw [← lintegral_indicator hs]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 (hφ x).2)
  · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφs h)]

/-- **Upper bound on compact sets**: if `gₙ dμ → m` vaguely, then `limsup ∫_K gₙ dμ ≤ m(V)` for
compact `K` and open `V ⊇ K`. -/
theorem TendstoVague.limsup_setLIntegral_le_of_subset {g : ℕ → E → ℝ≥0∞} {m μ : Measure E}
    (h : TendstoVague g m μ) {K V : Set E} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    limsup (fun n ↦ ∫⁻ x in K, g n x ∂μ) atTop ≤ m V := by
  obtain ⟨φ, hφd, hφc, hφs, hφ1, hφr⟩ := exists_smooth_cutoff hK hV hKV
  calc limsup (fun n ↦ ∫⁻ x in K, g n x ∂μ) atTop
      ≤ limsup (fun n ↦ ∫⁻ x, ENNReal.ofReal (φ x) * g n x ∂μ) atTop :=
        limsup_le_limsup (.of_forall fun n ↦ setLIntegral_le_lintegral_mul hK.measurableSet
          (fun x hx ↦ by simp [hφ1 hx]) _)
    _ = ∫⁻ x, ENNReal.ofReal (φ x) * 1 ∂m := by
        simpa using (h φ hφd.continuous hφc fun x ↦ (hφr x).1).limsup_eq
    _ ≤ m V := (lintegral_mul_le_setLIntegral hV.measurableSet hφr hφs _).trans (by simp)

/-- **Lower bound on open sets**: if `gₙ dμ → m` vaguely, then `m(K) ≤ liminf ∫_V gₙ dμ` for
open `V` and compact `K ⊆ V`. -/
theorem TendstoVague.le_liminf_setLIntegral_of_subset {g : ℕ → E → ℝ≥0∞} {m μ : Measure E}
    (h : TendstoVague g m μ) {K V : Set E} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    m K ≤ liminf (fun n ↦ ∫⁻ x in V, g n x ∂μ) atTop := by
  obtain ⟨φ, hφd, hφc, hφs, hφ1, hφr⟩ := exists_smooth_cutoff hK hV hKV
  calc m K = ∫⁻ x in K, 1 ∂m := (setLIntegral_one K).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (φ x) * 1 ∂m :=
        setLIntegral_le_lintegral_mul hK.measurableSet (fun x hx ↦ by simp [hφ1 hx]) _
    _ = liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (φ x) * g n x ∂μ) atTop := by
        simpa using (h φ hφd.continuous hφc fun x ↦ (hφr x).1).liminf_eq.symm
    _ ≤ _ := liminf_le_liminf (.of_forall fun n ↦
        lintegral_mul_le_setLIntegral hV.measurableSet hφr hφs _)

/-- If `gₙ dμ → m` and `∫_K g ≤ liminf ∫_K gₙ` for compact `K`, then `g dμ ≤ m`. -/
theorem TendstoVague.withDensity_le {g : ℕ → E → ℝ≥0∞} {m μ : Measure E} [IsFiniteMeasure m]
    (h : TendstoVague g m μ) {g₀ : E → ℝ≥0∞} (hfin : ∫⁻ x, g₀ x ∂μ ≠ ⊤)
    (hK : ∀ K, IsCompact K → ∫⁻ x in K, g₀ x ∂μ ≤ liminf (fun n ↦ ∫⁻ x in K, g n x ∂μ) atTop) :
    μ.withDensity g₀ ≤ m := by
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  have hf : IsFiniteMeasure (μ.withDensity g₀) := isFiniteMeasure_withDensity hfin
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [hA.measure_eq_iSup_isCompact]
  refine iSup₂_le fun K hKA ↦ iSup_le fun hKc ↦ le_trans ?_ (measure_mono hKA)
  rw [withDensity_apply _ hKc.measurableSet]
  refine ge_of_tendsto ((tendsto_measure_cthickening_of_isCompact (μ := m) hKc).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact ((hK K hKc).trans liminf_le_limsup).trans ((h.limsup_setLIntegral_le_of_subset hKc
    isOpen_thickening (self_subset_thickening hδ K)).trans
      (measure_mono (thickening_subset_cthickening δ K)))

/-- **The Brezis–Lieb lemma for limit measures**: if `uₙ → u₀` almost everywhere and
`|uₙ|^q dμ → ν` vaguely, then `|u₀|^q dμ ≤ ν` and `|uₙ - u₀|^q dμ → ν - |u₀|^q dμ` vaguely. -/
theorem TendstoVague.sub_withDensity {F : Type*} [NormedAddCommGroup F] {q : ℝ} (hq : 0 < q)
    {μ ν : Measure E} [IsFiniteMeasure ν] {u : ℕ → E → F} {u₀ : E → F}
    (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x)))
    (hfin : ∫⁻ x, ‖u₀ x‖ₑ ^ q ∂μ ≠ ⊤) (hν : TendstoVague (fun n x ↦ ‖u n x‖ₑ ^ q) ν μ) :
    μ.withDensity (fun x ↦ ‖u₀ x‖ₑ ^ q) ≤ ν ∧
      TendstoVague (fun n x ↦ ‖u n x - u₀ x‖ₑ ^ q)
        (ν - μ.withDensity fun x ↦ ‖u₀ x‖ₑ ^ q) μ := by
  have hu₀ : AEStronglyMeasurable u₀ μ := aestronglyMeasurable_of_tendsto_ae atTop hu hae
  have hρ : IsFiniteMeasure (μ.withDensity fun x ↦ ‖u₀ x‖ₑ ^ q) := isFiniteMeasure_withDensity hfin
  have hle : μ.withDensity (fun x ↦ ‖u₀ x‖ₑ ^ q) ≤ ν := hν.withDensity_le hfin fun K _ ↦ by
    refine (lintegral_congr_ae (ae_restrict_of_ae ?_)).trans_le
      (lintegral_liminf_le' fun n ↦ ((hu n).eNorm.pow_const _).restrict)
    filter_upwards [hae] with x hx
    exact (((ENNReal.continuous_rpow_const.comp continuous_eNorm).tendsto _).comp
      hx).liminf_eq.symm
  refine ⟨hle, fun φ hφ hφc h0 ↦ ?_⟩
  set θ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (φ x)
  have hθ : AEMeasurable θ μ := hφ.measurable.ennreal_ofReal.aemeasurable
  have hθfin {κ : Measure E} [IsFiniteMeasure κ] : ∫⁻ x, θ x ∂κ ≠ ⊤ :=
    (hφ.integrable_of_hasCompactSupport hφc).lintegral_lt_top.ne
  have hdens {w : E → F} (hw : AEStronglyMeasurable w μ) :
      ∫⁻ x, ‖w x‖ₑ ^ q ∂(μ.withDensity θ) = ∫⁻ x, θ x * ‖w x‖ₑ ^ q ∂μ :=
    lintegral_withDensity_eq_lintegral_mul₀ hθ (hw.eNorm.pow_const _)
  have hac := withDensity_absolutelyContinuous μ θ
  have hBL := tendsto_lintegral_sub_of_tendsto (μ := μ.withDensity θ) hq
    (fun n ↦ (hu n).mono_ac hac) (hac.ae_le hae) (L := ∫⁻ x, θ x ∂ν) hθfin
    (by simpa only [hdens (hu _)] using hν φ hφ hφc h0)
  have hs (n : ℕ) : AEStronglyMeasurable (fun x ↦ u n x - u₀ x) μ := (hu n).sub hu₀
  simp only [hdens (hs _), hdens hu₀] at hBL
  have h1 : ∫⁻ x, θ x * ‖u₀ x‖ₑ ^ q ∂μ = ∫⁻ x, θ x ∂μ.withDensity fun x ↦ ‖u₀ x‖ₑ ^ q := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ (hu₀.eNorm.pow_const _) hθ]
    exact lintegral_congr fun x ↦ mul_comm _ _
  have h2 : ∫⁻ x, θ x ∂ν = _ := congrArg (fun κ : Measure E ↦ ∫⁻ x, θ x ∂κ)
    (Measure.sub_add_cancel_of_le hle).symm
  rwa [h1, h2, lintegral_add_measure, ENNReal.add_sub_cancel_right hθfin] at hBL

variable {μ : Measure E} [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F] {p q : ℝ≥0}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- If `|fₙ|ᵖ dμ → m` vaguely, then `‖φ fₙ‖_{Lᵖ} → (∫ φᵖ dm)^{1/p}` for `φ ≥ 0` in `C_c`. -/
theorem TendstoVague.tendsto_eLpNorm_smul (hp : 0 < p) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : ℕ → E → G} (hf : ∀ n, AEStronglyMeasurable (f n) μ) {m : Measure E}
    (h : TendstoVague (fun n x ↦ ‖f n x‖ₑ ^ (p : ℝ)) m μ) {φ : E → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (h0 : ∀ x, 0 ≤ φ x) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ φ x • f n x) p μ) atTop
      (𝓝 ((∫⁻ x, ENNReal.ofReal (φ x) ^ (p : ℝ) ∂m) ^ (1 / (p : ℝ)))) := by
  have hp' : (0 : ℝ) < p := hp
  have h1 := h (fun x ↦ φ x ^ (p : ℝ)) (hφ.rpow_const fun _ ↦ .inr hp'.le)
    (hφc.comp_left (g := fun t : ℝ ↦ t ^ (p : ℝ)) (Real.zero_rpow hp'.ne'))
    fun x ↦ Real.rpow_nonneg (h0 x) _
  simp only [← ENNReal.ofReal_rpow_of_nonneg (h0 _) hp'.le] at h1
  refine (((ENNReal.continuous_rpow_const (y := 1 / (p : ℝ))).tendsto _).comp h1).congr fun n ↦ ?_
  have hm : AEStronglyMeasurable (fun x ↦ φ x • f n x) μ := hφ.aestronglyMeasurable.smul (hf n)
  rw [eLpNorm_nnreal_eq_lintegral hp.ne' hm]
  refine congrArg (· ^ (1 / (p : ℝ))) (lintegral_congr fun x ↦ ?_)
  rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp'.le, Real.eNorm_eq_ofReal (h0 x)]

omit [FiniteDimensional ℝ F] [CompleteSpace F] in
/-- **Lower semicontinuity for limit measures**: if `fₙ ⇀ f₀` and `|fₙ|ᵖ dμ → m` vaguely, `p ≥ 1`,
then `|f₀|ᵖ dμ ≤ m`. -/
theorem TendstoVague.withDensity_rpow_le_of_tendstoSetIntegral (hp : 1 ≤ p)
    [SecondCountableTopology F] {f : ℕ → E → F} {f₀ : E → F} (hf₀ : AEStronglyMeasurable f₀ μ)
    (hfin : ∫⁻ x, ‖f₀ x‖ₑ ^ (p : ℝ) ∂μ ≠ ⊤) (hD : TendstoSetIntegral f f₀ μ) {m : Measure E}
    [IsFiniteMeasure m] (hm : TendstoVague (fun n x ↦ ‖f n x‖ₑ ^ (p : ℝ)) m μ) :
    μ.withDensity (fun x ↦ ‖f₀ x‖ₑ ^ (p : ℝ)) ≤ m := by
  have hp0 : (0 : ℝ) ≤ p := p.coe_nonneg
  refine hm.withDensity_le hfin fun K hK ↦ ?_
  have himg : (norm '' (univ : Set F)) ⊆ Ici 0 := image_subset_iff.2 fun A _ ↦ norm_nonneg A
  have hφ : ConvexOn ℝ univ fun A : F ↦ ‖A‖ ^ (p : ℝ) :=
    ((convexOn_rpow (by exact_mod_cast hp)).subset himg (Real.convex_iff_isPreconnected.2
      (isPreconnected_univ.image _ continuous_norm.continuousOn))).comp
      (convexOn_norm convex_univ) fun a ha b _ hab ↦ Real.rpow_le_rpow (himg ha) hab hp0
  have h2 := (hD.restrict hK.measurableSet).lintegral_convex_le_liminf hf₀.restrict hφ
    (continuous_norm.rpow_const fun _ ↦ .inr hp0).lowerSemicontinuous
  simpa only [ofReal_rpow_norm hp0] using h2

/-- If `ρ ≤ m` and `ρ` vanishes on the countable set `D` of atoms of `m`, then
`ρ + ∑_{x ∈ D} m{x} δ_x ≤ m`. -/
private theorem add_sum_dirac_le {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {m ρ : Measure X}
    (hD : {x | m {x} ≠ 0}.Countable) (hρ : ρ ≤ m) (h0 : ρ {x | m {x} ≠ 0} = 0) :
    ρ + Measure.sum (fun x : {x | m {x} ≠ 0} ↦ m {(x : X)} • Measure.dirac (x : X)) ≤ m := by
  have := hD.to_subtype
  set D := {x | m {x} ≠ 0}
  have hDm : MeasurableSet D := hD.measurableSet
  have h1 : ρ.restrict Dᶜ = ρ :=
    Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 h0)
  simp only [← Measure.restrict_singleton]
  rw [← Measure.restrict_iUnion (fun x y h ↦ by simpa [Subtype.ext_iff] using h)
    fun _ ↦ measurableSet_singleton _, iUnion_of_singleton_coe, ← h1]
  exact (by gcongr : _ ≤ m.restrict Dᶜ + m.restrict D).trans_eq
    (Measure.restrict_compl_add_restrict hDm)

omit [FiniteDimensional ℝ F] in
/-- The Sobolev inequality for `φ (u - v)`, with the product rule. -/
theorem MemD1.eLpNorm_smul_sub_le (hp : 1 ≤ p) (hpq : p ≤ q) {S : ℝ≥0∞}
    (hS : ∀ w : E → F, MemWkp μ ⊤ p 1 w → eLpNorm w q μ ≤ S * eLpNorm (weakFDeriv μ ⊤ w) p μ)
    {u v : E → F} (hu : MemD1 μ p q u) (hv : MemD1 μ p q v) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    eLpNorm (fun x ↦ φ x • (u x - v x)) q μ ≤
      S * ((eLpNorm (fun x ↦ φ x • weakFDeriv μ ⊤ u x) p μ +
        eLpNorm (fun x ↦ φ x • weakFDeriv μ ⊤ v x) p μ) +
        eLpNorm (fun x ↦ (fderiv ℝ φ x).smulRight (u x - v x)) p μ) := by
  have hsub := hu.sub hv
  have hp' : (1 : ℝ≥0∞) ≤ p := ENNReal.one_le_coe_iff.2 hp
  refine (hS _ (hsub.memWkp_smul (one_pos.trans_le hp').ne' (by exact_mod_cast hpq) hφ
    hφc)).trans ?_
  gcongr
  refine (hsub.eLpNorm_weakFDeriv_smul_le hp' hφ).trans (add_le_add ?_ le_rfl)
  refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_sub_le hp')
  filter_upwards [hu.weakFDeriv_sub_ae_eq hv] with x hx
  rw [hx, Pi.sub_apply, Pi.sub_apply, smul_sub]

/-- **Concentration–compactness at the critical exponent** (P.-L. Lions), in `D^{1,p}`: let
`1 ≤ p < q` and let `‖w‖_{L^q} ≤ S ‖Dw‖_{Lᵖ}` for `w ∈ W^{1,p}(E; F)`. Let `uₙ → u` almost
everywhere, in `Lᵖ` on compact sets, and with `Duₙ ⇀ Du`, where `uₙ, u ∈ L^q` have gradients in
`Lᵖ`. If `|Duₙ|ᵖ dx → m` and `|uₙ|^q dx → ν` as measures, then with `D` the countable set of atoms
of `m`

* `ν = |u|^q dx + ∑_{x ∈ D} ν{x} δ_x`,
* `|Du|ᵖ dx + ∑_{x ∈ D} m{x} δ_x ≤ m`,
* `ν{x}^{1/q} ≤ S m{x}^{1/p}` for every `x`. -/
theorem MemD1.concentration_compactness (hp : 1 ≤ p) (hpq' : p < q)
    (hn : 0 < Module.finrank ℝ E) {S : ℝ≥0∞} (hS0 : S ≠ ⊤)
    (hS : ∀ w : E → F, MemWkp μ ⊤ p 1 w → eLpNorm w q μ ≤ S * eLpNorm (weakFDeriv μ ⊤ w) p μ)
    {u : ℕ → E → F} {u₀ : E → F} (hu : ∀ n, MemD1 μ p q (u n)) (hu₀ : MemD1 μ p q u₀)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x)))
    (hloc : ∀ K, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ u n x - u₀ x) p (μ.restrict K)) atTop (𝓝 0))
    (hD : TendstoSetIntegral (fun n ↦ weakFDeriv μ ⊤ (u n)) (weakFDeriv μ ⊤ u₀) μ)
    {m ν : Measure E} [IsFiniteMeasure m] [IsFiniteMeasure ν]
    (hm : TendstoVague (fun n x ↦ ‖weakFDeriv μ ⊤ (u n) x‖ₑ ^ (p : ℝ)) m μ)
    (hν : TendstoVague (fun n x ↦ ‖u n x‖ₑ ^ (q : ℝ)) ν μ) :
    {x | m {x} ≠ 0}.Countable ∧
      ν = μ.withDensity (fun x ↦ ‖u₀ x‖ₑ ^ (q : ℝ)) +
        Measure.sum (fun x : {x | m {x} ≠ 0} ↦ ν {(x : E)} • Measure.dirac (x : E)) ∧
      μ.withDensity (fun x ↦ ‖weakFDeriv μ ⊤ u₀ x‖ₑ ^ (p : ℝ)) +
        Measure.sum (fun x : {x | m {x} ≠ 0} ↦ m {(x : E)} • Measure.dirac (x : E)) ≤ m ∧
      ∀ x, ν {x} ^ (1 / (q : ℝ)) ≤ S * m {x} ^ (1 / (p : ℝ)) := by
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  have : Nontrivial E := Module.finrank_pos_iff.1 hn
  have hp0 : 0 < p := one_pos.trans_le hp
  have hp0' : (0 : ℝ) < p := hp0
  have hq0 : 0 < q := hp0.trans hpq'
  have hq0' : (0 : ℝ) < q := hq0
  have hum (n : ℕ) : AEStronglyMeasurable (u n) μ := (hu n).memLp.aestronglyMeasurable
  have hu₀m : AEStronglyMeasurable u₀ μ := hu₀.memLp.aestronglyMeasurable
  have hDm (n : ℕ) := (hu n).memLp_weakFDeriv.aestronglyMeasurable
  have hD₀m := hu₀.memLp_weakFDeriv.aestronglyMeasurable
  have hfinD : ∫⁻ x, ‖weakFDeriv μ ⊤ u₀ x‖ₑ ^ (p : ℝ) ∂μ ≠ ⊤ :=
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by exact_mod_cast hp0.ne') ENNReal.coe_ne_top
      hu₀.memLp_weakFDeriv.eLpNorm_lt_top).ne
  have hfinu : ∫⁻ x, ‖u₀ x‖ₑ ^ (q : ℝ) ∂μ ≠ ⊤ :=
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by exact_mod_cast hq0.ne') ENNReal.coe_ne_top
      hu₀.memLp.eLpNorm_lt_top).ne
  obtain ⟨hleu, hBL⟩ := hν.sub_withDensity hq0' hum hae hfinu
  have hleD := hm.withDensity_rpow_le_of_tendstoSetIntegral hp hD₀m hfinD hD
  set ρu := μ.withDensity fun x ↦ ‖u₀ x‖ₑ ^ (q : ℝ) with hρu
  set ρD := μ.withDensity fun x ↦ ‖weakFDeriv μ ⊤ u₀ x‖ₑ ^ (p : ℝ) with hρD
  have hρuf : IsFiniteMeasure ρu := isFiniteMeasure_withDensity hfinu
  have hρDf : IsFiniteMeasure ρD := isFiniteMeasure_withDensity hfinD
  set ν' := ν - ρu
  have hsum : ν = ρu + ν' := by rw [add_comm]; exact (Measure.sub_add_cancel_of_le hleu).symm
  have hρ : TendstoVague (fun _ x ↦ ‖weakFDeriv μ ⊤ u₀ x‖ₑ ^ (p : ℝ)) ρD μ := fun φ hφ _ _ ↦ by
    rw [hρD, lintegral_withDensity_eq_lintegral_mul₀ (hD₀m.eNorm.pow_const _)
      hφ.measurable.ennreal_ofReal.aemeasurable]
    simp only [Pi.mul_apply, mul_comm, tendsto_const_nhds]
  -- the main estimate: the limit of Sobolev's inequality for `φ (uₙ - u₀)`
  have hK (K : Set E) (hKc : IsCompact K) : ν' K ^ (1 / (q : ℝ)) ≤
      S * (m K ^ (1 / (p : ℝ)) + ρD K ^ (1 / (p : ℝ))) := by
    refine rpow_measure_le_of_testFunction hS0 hp0' hq0' (fun φ hφ hφc h0 _ ↦ ?_) hKc
    obtain ⟨C, hC, hCφ⟩ := exists_eLpNorm_fderiv_smulRight_le (F := F) (μ := μ) hφ hφc p
    have hr3 : Tendsto (fun n ↦ eLpNorm (fun x ↦ (fderiv ℝ φ x).smulRight (u n x - u₀ x)) p μ)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ENNReal.Tendsto.const_mul (hloc _ hφc) (.inr hC)) (fun _ ↦ zero_le)
        fun n ↦ hCφ _ ((hum n).sub hu₀m)
    refine le_of_tendsto_of_tendsto' (hBL.tendsto_eLpNorm_smul hq0 (fun n ↦ (hum n).sub hu₀m)
      hφ.continuous hφc h0) ?_ fun n ↦ (hu n).eLpNorm_smul_sub_le hp hpq'.le hS hu₀ hφ hφc
    simpa using ENNReal.Tendsto.const_mul (((hm.tendsto_eLpNorm_smul hp0 hDm hφ.continuous hφc
      h0).add (hρ.tendsto_eLpNorm_smul hp0 (fun _ ↦ hD₀m) hφ.continuous hφc h0)).add hr3)
      (.inr hS0)
  have hatom {g : E → ℝ≥0∞} (x : E) : μ.withDensity g {x} = 0 :=
    withDensity_absolutelyContinuous μ g (measure_singleton x)
  have hνx (x : E) : ν {x} = ν' {x} := by
    nth_rewrite 1 [hsum]
    rw [add_apply, hρu, hatom, zero_add]
  have hK' (K : Set E) (hKc : IsCompact K) :
      ν' K ≤ (S * 2) ^ (q : ℝ) * m K ^ ((q : ℝ) / p) := by
    have h1 : ν' K ^ (1 / (q : ℝ)) ≤ S * 2 * m K ^ (1 / (p : ℝ)) := by
      refine (hK K hKc).trans ?_
      rw [mul_assoc, two_mul]
      gcongr
    have h2 := ENNReal.rpow_le_rpow h1 hq0'.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0'.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hq0'.le, ← ENNReal.rpow_mul, one_div_mul_eq_div] at h2
  obtain ⟨hcount, hdec⟩ := eq_sum_dirac_of_measure_le_rpow (μ := m) (ν := ν')
    (c := (S * 2) ^ (q : ℝ)) (by finiteness) ((one_lt_div hp0').2 (by exact_mod_cast hpq')) hK'
  refine ⟨hcount, ?_, add_sum_dirac_le hcount hleD
    (withDensity_absolutelyContinuous μ _ (hcount.measure_zero μ)), fun x ↦ ?_⟩
  · simp only [hνx]
    rw [← hdec]
    exact hsum
  · have h1 := hK {x} isCompact_singleton
    rwa [hρD, hatom, ENNReal.zero_rpow_of_pos (by positivity), add_zero, ← hνx] at h1

/-- **Concentration–compactness at the critical exponent** (P.-L. Lions): let `1 ≤ p < n`,
`1/q = 1/p - 1/n`, and let `uₙ → u` almost everywhere, in `Lᵖ` on compact sets, and with `Duₙ ⇀ Du`.
If `|Duₙ|ᵖ dx → m` and `|uₙ|^q dx → ν` as measures, then with `D` the countable set of atoms of `m`

* `ν = |u|^q dx + ∑_{x ∈ D} ν{x} δ_x`,
* `|Du|ᵖ dx + ∑_{x ∈ D} m{x} δ_x ≤ m`,
* `ν{x}^{1/q} ≤ S m{x}^{1/p}` for every `x`, with the constant `S` of the Sobolev inequality. -/
theorem concentration_compactness (hp : 1 ≤ p) (hn : 0 < Module.finrank ℝ E)
    (hq0 : 0 < q) (hq : (q : ℝ)⁻¹ = p⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹) {u : ℕ → E → F} {u₀ : E → F}
    (hu : ∀ n, MemWkp μ ⊤ p 1 (u n)) (hu₀ : MemWkp μ ⊤ p 1 u₀)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x)))
    (hloc : ∀ K, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ u n x - u₀ x) p (μ.restrict K)) atTop (𝓝 0))
    (hD : TendstoSetIntegral (fun n ↦ weakFDeriv μ ⊤ (u n)) (weakFDeriv μ ⊤ u₀) μ)
    {m ν : Measure E} [IsFiniteMeasure m] [IsFiniteMeasure ν]
    (hm : TendstoVague (fun n x ↦ ‖weakFDeriv μ ⊤ (u n) x‖ₑ ^ (p : ℝ)) m μ)
    (hν : TendstoVague (fun n x ↦ ‖u n x‖ₑ ^ (q : ℝ)) ν μ) :
    {x | m {x} ≠ 0}.Countable ∧
      ν = μ.withDensity (fun x ↦ ‖u₀ x‖ₑ ^ (q : ℝ)) +
        Measure.sum (fun x : {x | m {x} ≠ 0} ↦ ν {(x : E)} • Measure.dirac (x : E)) ∧
      μ.withDensity (fun x ↦ ‖weakFDeriv μ ⊤ u₀ x‖ₑ ^ (p : ℝ)) +
        Measure.sum (fun x : {x | m {x} ≠ 0} ↦ m {(x : E)} • Measure.dirac (x : E)) ≤ m ∧
      ∀ x, ν {x} ^ (1 / (q : ℝ)) ≤ SNormLESNormFDerivOfEqConst F μ p * m {x} ^ (1 / (p : ℝ)) :=
  MemD1.concentration_compactness hp (lt_of_inv_eq_sub hp hn hq0 hq) hn ENNReal.coe_ne_top
    (fun _ hw ↦ hw.eLpNorm_le_weakFDeriv hp hn hq) (fun n ↦ (hu n).memD1 hp hn hq0.ne' hq)
    (hu₀.memD1 hp hn hq0.ne' hq) hae hloc hD hm hν

end PDEResLib
