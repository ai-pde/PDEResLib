import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Leibniz
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Basic
import PDEResLib.Toolkit.PDE.WeakLimits.Concentration.BrezisLieb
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
* `PDEResLib.concentration_compactness`: the theorem of Lions.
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

/-- If `gₙ dμ → m` and `∫_K g ≤ liminf ∫_K gₙ` for compact `K`, then `g dμ ≤ m`. -/
theorem TendstoVague.withDensity_le {g : ℕ → E → ℝ≥0∞} {m μ : Measure E} [IsFiniteMeasure m]
    (h : TendstoVague g m μ) {g₀ : E → ℝ≥0∞} (hfin : ∫⁻ x, g₀ x ∂μ ≠ ⊤)
    (hK : ∀ K, IsCompact K → ∫⁻ x in K, g₀ x ∂μ ≤ liminf (fun n ↦ ∫⁻ x in K, g n x ∂μ) atTop) :
    μ.withDensity g₀ ≤ m := by
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  have hf : IsFiniteMeasure (μ.withDensity g₀) := isFiniteMeasure_withDensity hfin
  have key (K : Set E) (hKc : IsCompact K) : μ.withDensity g₀ K ≤ m K := by
    rw [withDensity_apply _ hKc.measurableSet]
    refine ge_of_tendsto ((tendsto_measure_cthickening_of_isCompact (μ := m) hKc).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨φ, hφd, hφc, hφs, hφ1, hφr⟩ := exists_smooth_cutoff hKc
      (isOpen_thickening (δ := δ) (E := K)) (self_subset_thickening hδ K)
    calc ∫⁻ x in K, g₀ x ∂μ ≤ liminf (fun n ↦ ∫⁻ x in K, g n x ∂μ) atTop := hK K hKc
      _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (φ x) * g n x ∂μ) atTop := by
          refine liminf_le_liminf (.of_forall fun n ↦ ?_)
          refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral K _)
          exact setLIntegral_congr_fun hKc.measurableSet fun x hx ↦ by simp [hφ1 hx]
      _ = ∫⁻ x, ENNReal.ofReal (φ x) ∂m :=
          (h φ hφd.continuous hφc fun x ↦ (hφr x).1).liminf_eq
      _ ≤ ∫⁻ x, (cthickening δ K).indicator 1 x ∂m := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ cthickening δ K
          · rw [indicator_of_mem hx]
            exact ENNReal.ofReal_le_one.2 (hφr x).2
          · have h0 : φ x = 0 := by
              by_contra h0
              exact hx (thickening_subset_cthickening _ _ (hφs (subset_tsupport φ h0)))
            rw [h0, ENNReal.ofReal_zero]
            exact zero_le
      _ = m (cthickening δ K) := lintegral_indicator_one isClosed_cthickening.measurableSet
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [hA.measure_eq_iSup_isCompact]
  exact iSup₂_le fun K hKA ↦ iSup_le fun hKc ↦ (key K hKc).trans (measure_mono hKA)

variable {μ : Measure E} [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F] {p q : ℝ≥0}

/-- The `Lᵖ` norm as a power of an integral. -/
private theorem eLpNorm_eq_rpow {X G : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup G] (hp : p ≠ 0) {f : X → G} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ = (∫⁻ x, ‖f x‖ₑ ^ (p : ℝ) ∂μ) ^ (1 / (p : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hp) ENNReal.coe_ne_top hf,
    ENNReal.coe_toReal]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] in
/-- Functions in `W^{1,p}` of the whole space are in `Lᵖ`. -/
private theorem memLp_top {w : E → F} (hw : MemWkp μ ⊤ p 1 w) : MemLp w p μ := by
  have := hw.memLp
  rwa [Opens.coe_top, Measure.restrict_univ] at this

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] in
/-- Gradients of functions in `W^{1,p}` of the whole space are in `Lᵖ`. -/
private theorem memLp_weakFDeriv_top {w : E → F} (hw : MemWkp μ ⊤ p 1 w) :
    MemLp (weakFDeriv μ ⊤ w) p μ := by
  have := hw.memLp_weakFDeriv le_rfl
  rwa [Opens.coe_top, Measure.restrict_univ] at this

/-- The Sobolev inequality for `φ w`, with the product rule. -/
private theorem eLpNorm_cutoff_smul_le (hp : 1 ≤ p) (hn : 0 < Module.finrank ℝ E)
    (hq : (q : ℝ)⁻¹ = p⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹) {w : E → F} (hw : MemWkp μ ⊤ p 1 w)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    eLpNorm (fun x ↦ φ x • w x) q μ ≤ SNormLESNormFDerivOfEqConst F μ p *
      (eLpNorm (fun x ↦ φ x • weakFDeriv μ ⊤ w x) p μ +
        eLpNorm (fun x ↦ (fderiv ℝ φ x).smulRight (w x)) p μ) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have h1 := (hw.contDiff_smul_of_hasCompactSupport (hφ.of_le (by exact_mod_cast le_top))
    hφc).eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_eq hp hn hq
  refine h1.trans ?_
  have hD := memLp_weakFDeriv_top hw
  have hwp := memLp_top hw
  have h2 := HasWeakFDeriv.weakFDeriv_smul_of_contDiffOn (μ := μ) (Ω := ⊤) hφ1.contDiffOn
    (hw.hasWeakFDeriv_weakFDeriv le_rfl)
  rw [Opens.coe_top, Measure.restrict_univ] at h2
  have hφw : MemWkp μ ⊤ p 1 fun x ↦ φ x • w x :=
    hw.contDiff_smul_of_hasCompactSupport (hφ.of_le (by exact_mod_cast le_top)) hφc
  have hi := (hφw.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
  rw [Opens.coe_top, Measure.restrict_univ] at hi
  have h3 : eLpNorm (weakIteratedFDeriv μ ⊤ 1 fun x ↦ φ x • w x) p μ =
      eLpNorm (fun x ↦ φ x • weakFDeriv μ ⊤ w x + (fderiv ℝ φ x).smulRight (w x)) p μ := by
    rw [← eLpNorm_congr_ae h2]
    exact eLpNorm_congr_norm_ae hi (memLp_weakFDeriv_top hφw).aestronglyMeasurable
      (.of_forall fun x ↦ (LinearIsometryEquiv.norm_map _ _).symm)
  rw [h3]
  gcongr
  exact eLpNorm_add_le (f := fun x ↦ φ x • weakFDeriv μ ⊤ w x)
    (g := fun x ↦ (fderiv ℝ φ x).smulRight (w x)) (ENNReal.one_le_coe_iff.2 hp)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- `(∫ (φ a)ᵖ)^{1/p}` is the `Lᵖ` norm of `φ • f`, `a = |f|`. -/
private theorem eLpNorm_smul_eq (hp : p ≠ 0) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : E → ℝ} (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x) {f : E → G}
    (hf : AEStronglyMeasurable f μ) : eLpNorm (fun x ↦ φ x • f x) p μ =
      (∫⁻ x, ENNReal.ofReal (φ x ^ (p : ℝ)) * ‖f x‖ₑ ^ (p : ℝ) ∂μ) ^ (1 / (p : ℝ)) := by
  have hm : AEStronglyMeasurable (fun x ↦ φ x • f x) μ := hφ.aestronglyMeasurable.smul hf
  rw [eLpNorm_eq_rpow hp hm]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ p.coe_nonneg, Real.eNorm_eq_ofReal (h0 x),
    ENNReal.ofReal_rpow_of_nonneg (h0 x) p.coe_nonneg]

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
      ∀ x, ν {x} ^ (1 / (q : ℝ)) ≤ SNormLESNormFDerivOfEqConst F μ p * m {x} ^ (1 / (p : ℝ)) := by
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  have : Nontrivial E := Module.finrank_pos_iff.1 hn
  have hp0 : 0 < p := one_pos.trans_le hp
  have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hpq : (p : ℝ) < q := by
    have h1 : (0 : ℝ) < (Module.finrank ℝ E : ℝ)⁻¹ := by positivity
    exact (inv_lt_inv₀ hq0' hp0').1 (by rw [hq]; push_cast; linarith)
  set S : ℝ≥0 := SNormLESNormFDerivOfEqConst F μ p
  have hum (n : ℕ) : AEStronglyMeasurable (u n) μ := (memLp_top (hu n)).aestronglyMeasurable
  have hu₀m : AEStronglyMeasurable u₀ μ := (memLp_top hu₀).aestronglyMeasurable
  have hDm (n : ℕ) := (memLp_weakFDeriv_top (hu n)).aestronglyMeasurable
  have hD₀m := (memLp_weakFDeriv_top hu₀).aestronglyMeasurable
  -- the limits of the integrals over compact sets
  have hfinD : ∫⁻ x, ‖weakFDeriv μ ⊤ u₀ x‖ₑ ^ (p : ℝ) ∂μ ≠ ⊤ := by
    have h1 := (memLp_weakFDeriv_top hu₀).eLpNorm_ne_top
    rw [eLpNorm_eq_rpow hp0.ne' hD₀m] at h1
    exact fun h ↦ h1 (by rw [h, ENNReal.top_rpow_of_pos (by positivity)])
  have hfinu : ∫⁻ x, ‖u₀ x‖ₑ ^ (q : ℝ) ∂μ ≠ ⊤ := by
    have h1 : eLpNorm u₀ q μ ≠ ⊤ := ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (by
        have := (hu₀.memLp_weakIteratedFDeriv le_rfl).eLpNorm_ne_top
        rwa [Opens.coe_top, Measure.restrict_univ] at this))
      (hu₀.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_eq hp hn hq)
    rw [eLpNorm_eq_rpow hq0.ne' hu₀m] at h1
    exact fun h ↦ h1 (by rw [h, ENNReal.top_rpow_of_pos (by positivity)])
  set ρu := μ.withDensity fun x ↦ ‖u₀ x‖ₑ ^ (q : ℝ) with hρu
  set ρD := μ.withDensity fun x ↦ ‖weakFDeriv μ ⊤ u₀ x‖ₑ ^ (p : ℝ) with hρD
  have hρuf : IsFiniteMeasure ρu := isFiniteMeasure_withDensity hfinu
  have hρDf : IsFiniteMeasure ρD := isFiniteMeasure_withDensity hfinD
  have hleu : ρu ≤ ν := hν.withDensity_le hfinu fun K hK ↦ by
    calc ∫⁻ x in K, ‖u₀ x‖ₑ ^ (q : ℝ) ∂μ
        = ∫⁻ x in K, liminf (fun n ↦ ‖u n x‖ₑ ^ (q : ℝ)) atTop ∂μ := by
          refine lintegral_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [hae] with x hx
          exact (((ENNReal.continuous_rpow_const.comp continuous_eNorm).tendsto _).comp
            hx).liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le' fun n ↦ ((hum n).eNorm.pow_const _).restrict
  have hleD : ρD ≤ m := hm.withDensity_le hfinD fun K hK ↦ by
    have himg : (norm '' (univ : Set (E →L[ℝ] F))) ⊆ Ici 0 := by
      rintro _ ⟨A, -, rfl⟩
      exact norm_nonneg A
    have hφ : ConvexOn ℝ univ fun A : E →L[ℝ] F ↦ ‖A‖ ^ (p : ℝ) :=
      ConvexOn.comp (g := fun t : ℝ ↦ t ^ (p : ℝ)) ((convexOn_rpow (by exact_mod_cast hp)).subset
        himg (by
          refine Real.convex_iff_isPreconnected.2 ?_
          exact isPreconnected_univ.image _ continuous_norm.continuousOn))
        (convexOn_norm convex_univ)
        fun a ha b _ hab ↦ Real.rpow_le_rpow (himg ha) hab hp0'.le
    have hKf : IsFiniteMeasure (μ.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    have h1 : TendstoSetIntegral (fun n ↦ weakFDeriv μ ⊤ (u n)) (weakFDeriv μ ⊤ u₀)
        (μ.restrict K) := hD.restrict hK.measurableSet
    have h2 := h1.lintegral_convex_le_liminf hD₀m.restrict hφ
      (continuous_norm.rpow_const fun _ ↦ .inr hp0'.le).lowerSemicontinuous
    simpa only [ofReal_rpow_norm hp0'] using h2
  set ν' := ν - ρu with hν'
  have hsum : ν = ρu + ν' := by rw [add_comm]; exact (Measure.sub_add_cancel_of_le hleu).symm
  -- the main estimate for test functions
  have main (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (h0 : ∀ x, 0 ≤ φ x)
      (_ : ∀ x, φ x ≤ 1) : (∫⁻ x, ENNReal.ofReal (φ x) ^ (q : ℝ) ∂ν') ^ (1 / (q : ℝ)) ≤
        S * ((∫⁻ x, ENNReal.ofReal (φ x) ^ (p : ℝ) ∂m) ^ (1 / (p : ℝ)) +
          (∫⁻ x, ENNReal.ofReal (φ x) ^ (p : ℝ) ∂ρD) ^ (1 / (p : ℝ))) := by
    have hcs {r : ℝ} (hr : 0 < r) : HasCompactSupport fun x ↦ φ x ^ r :=
      hφc.comp_left (g := fun t : ℝ ↦ t ^ r) (Real.zero_rpow hr.ne')
    have hct {r : ℝ} (hr : 0 < r) : Continuous fun x ↦ φ x ^ r :=
      hφ.continuous.rpow_const fun _ ↦ .inr hr.le
    have hpow {r : ℝ} (hr : 0 < r) (x : E) : ENNReal.ofReal (φ x) ^ r = ENNReal.ofReal (φ x ^ r) :=
      ENNReal.ofReal_rpow_of_nonneg (h0 x) hr.le
    simp only [hpow hp0', hpow hq0']
    -- the left-hand side is a limit, by the Brezis–Lieb lemma
    set θ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (φ x ^ (q : ℝ))
    have hθ : Measurable θ := (hct hq0').measurable.ennreal_ofReal
    have hθfin {κ : Measure E} [IsFiniteMeasure κ] : ∫⁻ x, θ x ∂κ ≠ ⊤ :=
      (((hct hq0').integrable_of_hasCompactSupport (hcs hq0')).lintegral_lt_top).ne
    have hdens {w : E → F} (hw : AEStronglyMeasurable w μ) :
        ∫⁻ x, ‖w x‖ₑ ^ (q : ℝ) ∂(μ.withDensity θ) = ∫⁻ x, θ x * ‖w x‖ₑ ^ (q : ℝ) ∂μ :=
      lintegral_withDensity_eq_lintegral_mul₀ hθ.aemeasurable (hw.eNorm.pow_const _)
    have hBL := tendsto_lintegral_sub_of_tendsto (μ := μ.withDensity θ) hq0'
      (fun n ↦ (hum n).mono_ac (withDensity_absolutelyContinuous μ θ))
      ((withDensity_absolutelyContinuous μ θ).ae_le hae) (L := ∫⁻ x, θ x ∂ν) hθfin (by
        simp only [hdens (hum _)]
        exact hν _ (hct hq0') (hcs hq0') fun x ↦ Real.rpow_nonneg (h0 x) _)
    have hlhs : Tendsto (fun n ↦ eLpNorm (fun x ↦ φ x • (u n x - u₀ x)) q μ) atTop
        (𝓝 ((∫⁻ x, θ x ∂ν') ^ (1 / (q : ℝ)))) := by
      have e1 (n : ℕ) : eLpNorm (fun x ↦ φ x • (u n x - u₀ x)) q μ =
          (∫⁻ x, ‖u n x - u₀ x‖ₑ ^ (q : ℝ) ∂(μ.withDensity θ)) ^ (1 / (q : ℝ)) := by
        have hs : AEStronglyMeasurable (fun x ↦ u n x - u₀ x) μ := (hum n).sub hu₀m
        rw [eLpNorm_smul_eq hq0.ne' hφ.continuous h0 hs, hdens hs]
      have e2 : ∫⁻ x, θ x ∂ν - ∫⁻ x, ‖u₀ x‖ₑ ^ (q : ℝ) ∂(μ.withDensity θ) = ∫⁻ x, θ x ∂ν' := by
        have e3 : ∫⁻ x, ‖u₀ x‖ₑ ^ (q : ℝ) ∂(μ.withDensity θ) = ∫⁻ x, θ x ∂ρu := by
          rw [hdens hu₀m, hρu, lintegral_withDensity_eq_lintegral_mul₀ (hu₀m.eNorm.pow_const _)
            hθ.aemeasurable]
          exact lintegral_congr fun x ↦ mul_comm _ _
        rw [e3]
        nth_rewrite 1 [hsum]
        rw [lintegral_add_measure]
        exact ENNReal.add_sub_cancel_left hθfin
      simp only [e1]
      rw [← e2]
      exact ((ENNReal.continuous_rpow_const (y := 1 / (q : ℝ))).tendsto _).comp hBL
    -- the terms on the right-hand side
    have hr1 : Tendsto (fun n ↦ eLpNorm (fun x ↦ φ x • weakFDeriv μ ⊤ (u n) x) p μ) atTop
        (𝓝 ((∫⁻ x, ENNReal.ofReal (φ x ^ (p : ℝ)) ∂m) ^ (1 / (p : ℝ)))) := by
      simp only [eLpNorm_smul_eq hp0.ne' hφ.continuous h0 (hDm _)]
      exact ((ENNReal.continuous_rpow_const (y := 1 / (p : ℝ))).tendsto _).comp
        (hm _ (hct hp0') (hcs hp0') fun x ↦ Real.rpow_nonneg (h0 x) _)
    have hr2 : eLpNorm (fun x ↦ φ x • weakFDeriv μ ⊤ u₀ x) p μ =
        (∫⁻ x, ENNReal.ofReal (φ x ^ (p : ℝ)) ∂ρD) ^ (1 / (p : ℝ)) := by
      rw [eLpNorm_smul_eq hp0.ne' hφ.continuous h0 hD₀m, hρD,
        lintegral_withDensity_eq_lintegral_mul₀ (hD₀m.eNorm.pow_const _)
          (hct hp0').measurable.ennreal_ofReal.aemeasurable]
      congr 1
      exact lintegral_congr fun x ↦ mul_comm _ _
    have hr3 : Tendsto (fun n ↦ eLpNorm (fun x ↦ (fderiv ℝ φ x).smulRight (u n x - u₀ x)) p μ)
        atTop (𝓝 0) := by
      obtain ⟨M, hM⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support
        (hφc.fderiv ℝ)
      have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) (hloc _ hφc) (.inr (by simp))
      rw [mul_zero] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
        fun n ↦ ?_
      have hsm : AEStronglyMeasurable (fun x ↦ (fderiv ℝ φ x).smulRight (u n x - u₀ x)) μ :=
        ((StrongDual.smulRightL ℝ E F).aestronglyMeasurable_comp₂
          (hφ.continuous_fderiv (by simp)).aestronglyMeasurable ((hum n).sub hu₀m))
      have hsupp : Function.support (fun x ↦ (fderiv ℝ φ x).smulRight (u n x - u₀ x)) ⊆
          tsupport φ := by
        intro x hx
        by_contra hcon
        refine hx ?_
        have : fderiv ℝ φ x = 0 := by
          by_contra h2
          exact hcon (support_fderiv_subset ℝ h2)
        simp [this]
      rw [← eLpNorm_restrict_eq_of_support_subset hsm hsupp]
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hsm.restrict (.of_forall fun x ↦ ?_) p
      rw [ContinuousLinearMap.norm_smulRight_apply]
      gcongr
      exact hM x
    -- Sobolev's inequality
    have hest (n : ℕ) : eLpNorm (fun x ↦ φ x • (u n x - u₀ x)) q μ ≤
        S * ((eLpNorm (fun x ↦ φ x • weakFDeriv μ ⊤ (u n) x) p μ +
          eLpNorm (fun x ↦ φ x • weakFDeriv μ ⊤ u₀ x) p μ) +
          eLpNorm (fun x ↦ (fderiv ℝ φ x).smulRight (u n x - u₀ x)) p μ) := by
      refine (eLpNorm_cutoff_smul_le hp hn hq ((hu n).sub hu₀) hφ hφc).trans ?_
      gcongr
      · have h1 : weakFDeriv μ ⊤ (u n - u₀) =ᵐ[μ] weakFDeriv μ ⊤ (u n) - weakFDeriv μ ⊤ u₀ := by
          have := (((hu n).sub hu₀).hasWeakFDeriv_weakFDeriv le_rfl).ae_eq
            (((hu n).hasWeakFDeriv_weakFDeriv le_rfl).sub (hu₀.hasWeakFDeriv_weakFDeriv le_rfl))
          rwa [Opens.coe_top, Measure.restrict_univ] at this
        have h2 : (fun x ↦ φ x • weakFDeriv μ ⊤ (u n - u₀) x) =ᵐ[μ]
            (fun x ↦ φ x • weakFDeriv μ ⊤ (u n) x) - fun x ↦ φ x • weakFDeriv μ ⊤ u₀ x := by
          filter_upwards [h1] with x hx
          rw [hx, Pi.sub_apply, Pi.sub_apply, smul_sub]
        rw [eLpNorm_congr_ae h2]
        exact eLpNorm_sub_le (ENNReal.one_le_coe_iff.2 hp)
      · exact le_rfl
    refine le_of_tendsto_of_tendsto' hlhs ?_ hest
    rw [← hr2]
    simpa using ENNReal.Tendsto.const_mul ((hr1.add_const _).add hr3) (.inr ENNReal.coe_ne_top)
  -- from test functions to compact sets
  have hK (K : Set E) (hKc : IsCompact K) : ν' K ^ (1 / (q : ℝ)) ≤
      S * (m K ^ (1 / (p : ℝ)) + ρD K ^ (1 / (p : ℝ))) :=
    rpow_measure_le_of_testFunction ENNReal.coe_ne_top hp0' hq0' main hKc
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
    calc ν' K = (ν' K ^ (1 / (q : ℝ))) ^ (q : ℝ) := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0'.ne', ENNReal.rpow_one]
      _ ≤ (S * 2 * m K ^ (1 / (p : ℝ))) ^ (q : ℝ) := ENNReal.rpow_le_rpow h1 hq0'.le
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0'.le, ← ENNReal.rpow_mul, one_div_mul_eq_div]
  have hs : 1 < (q : ℝ) / p := (one_lt_div hp0').2 hpq
  obtain ⟨hcount, hdec⟩ := eq_sum_dirac_of_measure_le_rpow (μ := m) (ν := ν')
    (c := (S * 2) ^ (q : ℝ)) (by finiteness) hs hK'
  refine ⟨hcount, ?_, ?_, fun x ↦ ?_⟩
  · simp only [hνx]
    rw [← hdec]
    exact hsum
  · have := hcount.to_subtype
    set D := {x | m {x} ≠ 0}
    have hDm : MeasurableSet D := hcount.measurableSet
    refine Measure.le_iff.2 fun A hA ↦ ?_
    have h1 : ρD A = ρD (A \ D) := by
      refine (measure_sdiff_null ?_).symm
      exact withDensity_absolutelyContinuous μ _ (hcount.measure_zero μ)
    have h2 : Measure.sum (fun x : D ↦ m {(x : E)} • Measure.dirac (x : E)) A = m (A ∩ D) := by
      have e : A ∩ D = ⋃ x : D, A ∩ {(x : E)} := by rw [← inter_iUnion, iUnion_of_singleton_coe]
      rw [Measure.sum_apply _ hA, e, measure_iUnion (fun x y hxy ↦ ?_)
        fun x ↦ hA.inter (measurableSet_singleton _)]
      · refine tsum_congr fun x ↦ ?_
        rw [smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
        by_cases hx : (x : E) ∈ A
        · rw [inter_eq_right.2 (singleton_subset_iff.2 hx)]
          simp [hx]
        · rw [inter_singleton_eq_empty.2 hx]
          simp [hx]
      · refine Disjoint.mono inter_subset_right inter_subset_right ?_
        simpa [Subtype.ext_iff] using hxy
    rw [add_apply, h1, h2, ← measure_sdiff_add_inter A hDm]
    gcongr
  · have h1 := hK {x} isCompact_singleton
    rwa [hρD, hatom, ENNReal.zero_rpow_of_pos (by positivity), add_zero, ← hνx] at h1

end PDEResLib
