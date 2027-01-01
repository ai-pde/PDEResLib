import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex.Rellich
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Weak.Sobolev
import PDEResLib.Toolkit.MeasureTheory.RadonMeasures.VagueCompactness
import PDEResLib.Toolkit.PDE.WeakLimits.Concentration.Lions
import PDEResLib.Toolkit.PDE.WeakLimits.YoungMeasures.StrongConvergence

/-!
# Concentration at the critical exponent, for subsequences

A sequence bounded in `D^{1,p}` (or in `W^{1,p}`), `1 < p < n`, has a subsequence to which the
result `PDEResLib.concentration_compactness` of Lions applies: no convergence has to be assumed.

## Main results

* `PDEResLib.exists_subseq_tendstoVague`: functions `gₙ ≥ 0` with bounded integrals have a
  subsequence for which `gₙ dμ` converges to a finite measure.
* `PDEResLib.MemD1.exists_subseq_tendsto`: a sequence bounded in `D^{1,p}` has a subsequence which
  converges a.e., in `Lᵖ` on compact sets, and with weakly convergent gradients.
* `PDEResLib.MemD1.exists_subseq_concentration_compactness`,
  `PDEResLib.exists_subseq_concentration_compactness`: Lions's theorem for subsequences.
-/

open MeasureTheory Set Filter Topology TopologicalSpace Metric Module
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEResLib

open WeakConv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Vague convergence passes to subsequences. -/
theorem TendstoVague.comp_tendsto {g : ℕ → E → ℝ≥0∞} {m : Measure E} (h : TendstoVague g m μ)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) : TendstoVague (fun n ↦ g (k n)) m μ :=
  fun φ h1 h2 h3 ↦ (h φ h1 h2 h3).comp hk

/-- **Vague compactness for densities**: if `∫ gₙ dμ ≤ C < ∞`, then a subsequence of the measures
`gₙ dμ` converges vaguely to a measure of mass at most `C`. -/
theorem exists_subseq_tendstoVague {g : ℕ → E → ℝ≥0∞} (hg : ∀ n, AEMeasurable (g n) μ)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hgC : ∀ n, ∫⁻ x, g n x ∂μ ≤ C) :
    ∃ (φ : ℕ → ℕ) (m : Measure E), StrictMono φ ∧ m univ ≤ C ∧
      TendstoVague (fun n ↦ g (φ n)) m μ := by
  obtain ⟨φ, m, hφ, hm, h⟩ := exists_subseq_tendsto_integral_of_measure_univ_le
    (ρ := fun n ↦ μ.withDensity (g n)) hC fun n ↦ by
      rw [withDensity_apply _ .univ, Measure.restrict_univ]; exact hgC n
  have hfin (n : ℕ) : IsFiniteMeasure (μ.withDensity (g n)) :=
    isFiniteMeasure_withDensity (ne_top_of_le_ne_top hC (hgC n))
  have hmf : IsFiniteMeasure m := ⟨hm.trans_lt hC.lt_top⟩
  refine ⟨φ, m, hφ, hm, fun f hf hfc hf0 ↦ ?_⟩
  have key (ρ : Measure E) [IsFiniteMeasure ρ] :
      ENNReal.ofReal (∫ x, f x ∂ρ) = ∫⁻ x, ENNReal.ofReal (f x) ∂ρ :=
    ofReal_integral_eq_lintegral_ofReal (hf.integrable_of_hasCompactSupport hfc) (.of_forall hf0)
  have h1 := (ENNReal.continuous_ofReal.tendsto _).comp (h f hf hfc)
  rw [key] at h1
  refine h1.congr fun n ↦ ?_
  rw [Function.comp_apply, key, lintegral_withDensity_eq_lintegral_mul₀ (hg _)
    hf.measurable.ennreal_ofReal.aemeasurable]
  exact lintegral_congr fun x ↦ mul_comm _ _

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Convergence of the integrals over sets of finite measure depends only on the a.e. classes. -/
theorem TendstoSetIntegral.congr_ae {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f g : ℕ → X → F} {f₀ g₀ : X → F} (h : TendstoSetIntegral f f₀ ν)
    (hfg : ∀ n, f n =ᵐ[ν] g n) (hfg₀ : f₀ =ᵐ[ν] g₀) : TendstoSetIntegral g g₀ ν where
  integrableOn n s hs hνs := (h.integrableOn n s hs hνs).congr (ae_restrict_of_ae (hfg n))
  integrableOn_limit s hs hνs := (h.integrableOn_limit s hs hνs).congr (ae_restrict_of_ae hfg₀)
  tendsto s hs hνs ℓ := by
    have e {a b : X → F} (hab : a =ᵐ[ν] b) : ∫ x in s, ℓ (a x) ∂ν = ∫ x in s, ℓ (b x) ∂ν :=
      integral_congr_ae (ae_restrict_of_ae (hab.mono fun x hx ↦ by simp only [hx]))
    rw [← e hfg₀]
    exact (h.tendsto s hs hνs ℓ).congr fun n ↦ e (hfg n)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `Lᵖ` functions for the restriction to `⊤`. -/
private theorem memLp_of_restrict_top {G : Type*} [NormedAddCommGroup G] {r : ℝ≥0∞} {f : E → G}
    (h : MemLp f r (μ.restrict ((⊤ : Opens E) : Set E))) : MemLp f r μ := by
  rwa [restrict_top_eq] at h

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Convergence of set integrals for the restriction to `⊤`. -/
private theorem tendstoSetIntegral_of_restrict_top {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : ℕ → E → G} {f₀ : E → G}
    (h : TendstoSetIntegral f f₀ (μ.restrict ((⊤ : Opens E) : Set E))) :
    TendstoSetIntegral f f₀ μ := by
  rwa [restrict_top_eq] at h

variable [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] [CompleteSpace F] {p q : ℝ≥0}

omit [CompleteSpace F] in
/-- A sequence bounded in `Lᵖ(μ)`, `1 < p < ∞`, has a subsequence which converges weakly. -/
private theorem exists_subseq_weak {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] {ν : Measure X} [SigmaFinite ν] {r : ℝ≥0}
    [Fact (1 ≤ (r : ℝ≥0∞))] (hr : 1 < r) {f : ℕ → X → F} (hf : ∀ n, MemLp (f n) r ν) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hfM : ∀ n, eLpNorm (f n) r ν ≤ M) :
    ∃ (φ : ℕ → ℕ) (f₀ : Lp F r ν), StrictMono φ ∧
      WeakTendsto (fun n ↦ (hf (φ n)).toLp (f (φ n))) f₀ := by
  refine exists_subseq_weakTendsto_Lp (by exact_mod_cast hr) ENNReal.coe_ne_top
    (fun n ↦ (hf n).toLp (f n)) (M := M.toReal) fun n ↦ ?_
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_mono hM (hfM n)

/-- **Strong convergence on balls**: if `(uₙ)` is bounded in `D^{1,p}`, `1 ≤ p ≤ q < ∞`, and the
integrals of `uₙ` over sets converge weakly to those of `U ∈ L^q`, then `uₙ → U` in `Lᵖ` on
balls. -/
theorem MemD1.tendsto_eLpNorm_ball_of_tendstoSetIntegral (hp : 1 ≤ p) (hpq : p ≤ q)
    {u : ℕ → E → F} (hu : ∀ n, MemD1 μ p q (u n)) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (huM : ∀ n, eLpNorm (u n) q μ ≤ M) (hDM : ∀ n, eLpNorm (weakFDeriv μ ⊤ (u n)) p μ ≤ M)
    {U : E → F} (hU : TendstoSetIntegral u U μ) (R : ℝ) :
    Tendsto (fun n ↦ eLpNorm (u n - U) p (μ.restrict (ball 0 R))) atTop (𝓝 0) := by
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  have hp1 : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
  have hpq' : (p : ℝ≥0∞) ≤ q := by exact_mod_cast hpq
  have hfin : IsFiniteMeasure (μ.restrict (ball (0 : E) R)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let B : Opens E := ⟨ball (0 : E) R, isOpen_ball⟩
  have hup (n : ℕ) : MemLp (u n) p (μ.restrict (ball 0 R)) :=
    ((hu n).memLp.restrict _).mono_exponent hpq'
  obtain ⟨C, hC, hCu⟩ : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ n, eLpNorm (u n) p (μ.restrict (ball 0 R)) ≤ C := by
    have he : 0 ≤ 1 / (p : ℝ≥0∞).toReal - 1 / (q : ℝ≥0∞).toReal := by
      rw [sub_nonneg, ENNReal.coe_toReal, ENNReal.coe_toReal]
      exact one_div_le_one_div_of_le (by exact_mod_cast one_pos.trans_le hp) (by exact_mod_cast hpq)
    refine ⟨_, ENNReal.mul_ne_top hM (ENNReal.rpow_ne_top_of_nonneg he
      (measure_ne_top (μ.restrict (ball (0 : E) R)) univ)),
      fun n ↦ (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq'
        (hu n).memLp.aestronglyMeasurable.restrict).trans ?_⟩
    gcongr
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (huM n)
  have hA : ENNReal.ofReal (C + M).toReal = C + M :=
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨hC, hM⟩)
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨g, ψ, hψ, hg, hlim⟩ := MemWkp.exists_subseq_tendsto_eLpNorm_of_convex (Ω := B)
    ENNReal.coe_ne_top (convex_ball 0 _) isBounded_ball (f := fun n ↦ u (ns n))
    (fun n ↦ memWkp_one_iff.2 ⟨hup _, _, (hu _).hasWeakFDeriv.mono le_top,
      (hu _).memLp_weakFDeriv.restrict _⟩) (M := (C + M).toReal)
    (fun n ↦ by rw [hA]; exact (hCu _).trans le_self_add) fun n ↦ by
      rw [hA, ← eLpNorm_weakFDeriv, eLpNorm_congr_ae
        ((hu _).hasWeakFDeriv.mono (Ω' := B) le_top).weakFDeriv_ae_eq]
      exact ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hDM _)).trans le_add_self
  refine ⟨ψ, hlim.congr fun n ↦ eLpNorm_congr_ae ?_⟩
  -- the strong limit is the weak limit
  have h3 := (tendstoSetIntegral_of_weakTendsto_Lp fun ℓ ↦ (ℓ.continuous.tendsto _).comp
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n ↦ hup (ns (ψ n))) g hg).2 hlim)).congr_ae
      (fun n ↦ (hup (ns (ψ n))).coeFn_toLp) hg.coeFn_toLp
  filter_upwards [h3.ae_eq ((hU.comp_tendsto (hns.comp hψ.tendsto_atTop)).restrict
    measurableSet_ball)] with x hx
  simp only [Pi.sub_apply, hx]

/-- **Compactness in `D^{1,p}`**, `1 < p ≤ q < ∞`: if `‖uₙ‖_{L^q} ≤ M` and `‖Duₙ‖_{Lᵖ} ≤ M`, then
there are `u ∈ D^{1,p}` and a subsequence with `uₙ → u` a.e. and in `Lᵖ` on compact sets, and with
`Duₙ ⇀ Du`. -/
theorem MemD1.exists_subseq_tendsto (hp : 1 < p) (hpq : p ≤ q) {u : ℕ → E → F}
    (hu : ∀ n, MemD1 μ p q (u n)) {M : ℝ≥0∞} (hM : M ≠ ⊤) (huM : ∀ n, eLpNorm (u n) q μ ≤ M)
    (hDM : ∀ n, eLpNorm (weakFDeriv μ ⊤ (u n)) p μ ≤ M) :
    ∃ (φ : ℕ → ℕ) (u₀ : E → F), StrictMono φ ∧ MemD1 μ p q u₀ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ u (φ n) x) atTop (𝓝 (u₀ x))) ∧
      (∀ K, IsCompact K → Tendsto (fun n ↦ eLpNorm (fun x ↦ u (φ n) x - u₀ x) p (μ.restrict K))
        atTop (𝓝 0)) ∧
      TendstoSetIntegral (fun n ↦ weakFDeriv μ ⊤ (u (φ n))) (weakFDeriv μ ⊤ u₀) μ := by
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  have hp1 : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp.le⟩
  have hq1 : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hp.le.trans hpq⟩
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (one_pos.trans hp).ne'
  have hμ : μ.restrict ((⊤ : Opens E) : Set E) = μ := restrict_top_eq μ
  have hu' (n : ℕ) : MemLp (u n) q (μ.restrict ((⊤ : Opens E) : Set E)) := by
    rw [hμ]; exact (hu n).memLp
  have hD' (n : ℕ) : MemLp (weakFDeriv μ ⊤ (u n)) p (μ.restrict ((⊤ : Opens E) : Set E)) := by
    rw [hμ]; exact (hu n).memLp_weakFDeriv
  -- weak limits
  obtain ⟨φ₁, U, hφ₁, hU⟩ := exists_subseq_weak (hp.trans_le hpq) hu' hM (by rwa [hμ])
  obtain ⟨φ₂, D, hφ₂, hD⟩ := exists_subseq_weak hp (fun n ↦ hD' (φ₁ n)) hM
    (fun n ↦ by rw [hμ]; exact hDM _)
  have hU2 := weakTendsto_comp_tendsto_atTop hU hφ₂.tendsto_atTop
  set θ : ℕ → ℕ := φ₁ ∘ φ₂ with hθ
  have hθm : StrictMono θ := hφ₁.comp hφ₂
  have hUD : HasWeakFDeriv μ ⊤ U D := hasWeakFDeriv_of_weakTendsto hU2 hD fun n ↦
    (hu (θ n)).hasWeakFDeriv.congr_ae (hu' (θ n)).coeFn_toLp.symm (hD' (θ n)).coeFn_toLp.symm
  have hUq : MemLp U q μ := memLp_of_restrict_top (Lp.memLp U)
  have hDp : MemLp D p μ := memLp_of_restrict_top (Lp.memLp D)
  have hU₀ : MemD1 μ p q U := ⟨hUq, D, hUD, hDp⟩
  have hsetU : TendstoSetIntegral (fun n ↦ u (θ n)) U μ :=
    tendstoSetIntegral_of_restrict_top ((tendstoSetIntegral_of_weakTendsto_Lp hU2).congr_ae
      (fun n ↦ (hu' (θ n)).coeFn_toLp) (EventuallyEq.refl _ _))
  have hsetD : TendstoSetIntegral (fun n ↦ weakFDeriv μ ⊤ (u (θ n))) (weakFDeriv μ ⊤ U) μ :=
    tendstoSetIntegral_of_restrict_top ((tendstoSetIntegral_of_weakTendsto_Lp hD).congr_ae
      (fun n ↦ (hD' (θ n)).coeFn_toLp) hUD.weakFDeriv_ae_eq.symm)
  -- strong convergence on balls
  have hball (k : ℕ) : Tendsto (fun n ↦ eLpNorm (u (θ n) - ⇑U) p (μ.restrict (ball 0 k))) atTop
      (𝓝 0) :=
    MemD1.tendsto_eLpNorm_ball_of_tendstoSetIntegral hp.le hpq (fun n ↦ hu _) hM
      (fun n ↦ huM _) (fun n ↦ hDM _) hsetU k
  -- almost everywhere convergence
  obtain ⟨ψ, hψ, hψae⟩ := exists_strictMono_forall (P := fun k σ ↦
      ∀ᵐ x ∂μ.restrict (ball (0 : E) k), Tendsto (fun n ↦ u (θ (σ n)) x) atTop (𝓝 (U x)))
    (fun k σ hσ ↦ (tendstoInMeasure_of_tendsto_eLpNorm hp0
      ((hball k).comp hσ.tendsto_atTop)).exists_seq_tendsto_ae)
    (fun k σ τ hτ h ↦ h.mono fun x hx ↦ hx.comp hτ.tendsto_atTop)
    (fun k σ m h ↦ h.mono fun x hx ↦ (tendsto_add_atTop_iff_nat m).1 hx)
  refine ⟨θ ∘ ψ, U, hθm.comp hψ, hU₀, ?_, fun K hK ↦ ?_, hsetD.comp_tendsto hψ.tendsto_atTop⟩
  · have h1 := ae_restrict_iUnion_iff (μ := μ) (fun k : ℕ ↦ ball (0 : E) k)
      (fun x ↦ Tendsto (fun n ↦ u (θ (ψ n)) x) atTop (𝓝 (U x))) |>.2 hψae
    rwa [iUnion_ball_nat, Measure.restrict_univ] at h1
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    obtain ⟨k, hk⟩ := exists_nat_ge R
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hball k).comp hψ.tendsto_atTop) (fun _ ↦ zero_le) fun n ↦ ?_
    exact eLpNorm_mono_measure _ (Measure.restrict_mono (hR.trans (ball_subset_ball hk)) le_rfl)

/-- The `Lʳ` bound, as a bound for the integral of the power. -/
theorem lintegral_rpow_le_of_eLpNorm_le {X G : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup G] {r : ℝ≥0} (hr : r ≠ 0) {f : X → G} (hf : AEStronglyMeasurable f ν)
    {M : ℝ≥0∞} (h : eLpNorm f r ν ≤ M) : ∫⁻ x, ‖f x‖ₑ ^ (r : ℝ) ∂ν ≤ M ^ (r : ℝ) := by
  rw [← eLpNorm_nnreal_pow_eq_lintegral hr hf]
  gcongr

/-- **Concentration–compactness for subsequences**, in `D^{1,p}`, `1 < p < q`, with a constant `S`
of the Sobolev inequality on `W^{1,p}(E; F)`: a sequence with `‖uₙ‖_{L^q} ≤ M`, `‖Duₙ‖_{Lᵖ} ≤ M`
has a subsequence which converges a.e., in `Lᵖ` on compact sets and with weakly convergent
gradients to some `u ∈ D^{1,p}`, such that `|Duₙ|ᵖ dx → m` and `|uₙ|^q dx → ν` as measures, where

* `ν = |u|^q dx + ∑_{x ∈ D} ν{x} δ_x`, with the countable set `D` of atoms of `m`,
* `|Du|ᵖ dx + ∑_{x ∈ D} m{x} δ_x ≤ m`,
* `ν{x}^{1/q} ≤ S m{x}^{1/p}` for every `x`. -/
theorem MemD1.exists_subseq_concentration_compactness (hp : 1 < p) (hpq : p < q)
    (hn : 0 < finrank ℝ E) {S : ℝ≥0∞} (hS0 : S ≠ ⊤)
    (hS : ∀ w : E → F, MemWkp μ ⊤ p 1 w → eLpNorm w q μ ≤ S * eLpNorm (weakFDeriv μ ⊤ w) p μ)
    {u : ℕ → E → F} (hu : ∀ n, MemD1 μ p q (u n)) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (huM : ∀ n, eLpNorm (u n) q μ ≤ M) (hDM : ∀ n, eLpNorm (weakFDeriv μ ⊤ (u n)) p μ ≤ M) :
    ∃ (φ : ℕ → ℕ) (u₀ : E → F) (m ν : Measure E), StrictMono φ ∧ MemD1 μ p q u₀ ∧
      IsFiniteMeasure m ∧ IsFiniteMeasure ν ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ u (φ n) x) atTop (𝓝 (u₀ x))) ∧
      (∀ K, IsCompact K → Tendsto (fun n ↦ eLpNorm (fun x ↦ u (φ n) x - u₀ x) p (μ.restrict K))
        atTop (𝓝 0)) ∧
      TendstoSetIntegral (fun n ↦ weakFDeriv μ ⊤ (u (φ n))) (weakFDeriv μ ⊤ u₀) μ ∧
      TendstoVague (fun n x ↦ ‖weakFDeriv μ ⊤ (u (φ n)) x‖ₑ ^ (p : ℝ)) m μ ∧
      TendstoVague (fun n x ↦ ‖u (φ n) x‖ₑ ^ (q : ℝ)) ν μ ∧
      {x | m {x} ≠ 0}.Countable ∧
      ν = μ.withDensity (fun x ↦ ‖u₀ x‖ₑ ^ (q : ℝ)) +
        Measure.sum (fun x : {x | m {x} ≠ 0} ↦ ν {(x : E)} • Measure.dirac (x : E)) ∧
      μ.withDensity (fun x ↦ ‖weakFDeriv μ ⊤ u₀ x‖ₑ ^ (p : ℝ)) +
        Measure.sum (fun x : {x | m {x} ≠ 0} ↦ m {(x : E)} • Measure.dirac (x : E)) ≤ m ∧
      ∀ x, ν {x} ^ (1 / (q : ℝ)) ≤ S * m {x} ^ (1 / (p : ℝ)) := by
  have hp0 : 0 < p := one_pos.trans hp
  have hq0 : 0 < q := hp0.trans hpq
  obtain ⟨φ₁, u₀, hφ₁, hu₀, hae, hloc, hD⟩ :=
    MemD1.exists_subseq_tendsto hp hpq.le hu hM huM hDM
  have hum (n : ℕ) := (hu n).memLp.aestronglyMeasurable
  have hDm (n : ℕ) := (hu n).memLp_weakFDeriv.aestronglyMeasurable
  obtain ⟨φ₂, m, hφ₂, hm, hmv⟩ := exists_subseq_tendstoVague (μ := μ)
    (g := fun n x ↦ ‖weakFDeriv μ ⊤ (u (φ₁ n)) x‖ₑ ^ (p : ℝ)) (C := M ^ (p : ℝ))
    (fun n ↦ (hDm _).eNorm.pow_const _) (by finiteness)
    fun n ↦ lintegral_rpow_le_of_eLpNorm_le hp0.ne' (hDm _) (hDM _)
  obtain ⟨φ₃, ν, hφ₃, hν, hνv⟩ := exists_subseq_tendstoVague (μ := μ)
    (g := fun n x ↦ ‖u (φ₁ (φ₂ n)) x‖ₑ ^ (q : ℝ)) (C := M ^ (q : ℝ))
    (fun n ↦ (hum _).eNorm.pow_const _) (by finiteness)
    fun n ↦ lintegral_rpow_le_of_eLpNorm_le hq0.ne' (hum _) (huM _)
  have hmf : IsFiniteMeasure m := ⟨hm.trans_lt (by finiteness)⟩
  have hνf : IsFiniteMeasure ν := ⟨hν.trans_lt (by finiteness)⟩
  have h23 : Tendsto (φ₂ ∘ φ₃) atTop atTop := (hφ₂.comp hφ₃).tendsto_atTop
  have hae' : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u (φ₁ (φ₂ (φ₃ n))) x) atTop (𝓝 (u₀ x)) :=
    hae.mono fun x hx ↦ hx.comp h23
  have hloc' (K : Set E) (hK : IsCompact K) :
      Tendsto (fun n ↦ eLpNorm (fun x ↦ u (φ₁ (φ₂ (φ₃ n))) x - u₀ x) p (μ.restrict K)) atTop
        (𝓝 0) := (hloc K hK).comp h23
  have hD' := hD.comp_tendsto h23
  have hmv' := hmv.comp_tendsto hφ₃.tendsto_atTop
  exact ⟨fun n ↦ φ₁ (φ₂ (φ₃ n)), u₀, m, ν, hφ₁.comp (hφ₂.comp hφ₃), hu₀, hmf, hνf, hae', hloc',
    hD', hmv', hνv, MemD1.concentration_compactness hp.le hpq hn hS0 hS (fun n ↦ hu _) hu₀ hae'
      hloc' hD' hmv' hνv⟩

/-- **Concentration–compactness for subsequences** (P.-L. Lions): let `1 < p < n`,
`1/q = 1/p - 1/n`, and let `(uₙ)` be bounded in `W^{1,p}(E; F)`. Then there are `u ∈ W^{1,p}`,
finite measures `m`, `ν` and a subsequence with `uₙ → u` a.e. and in `Lᵖ` on compact sets,
`Duₙ ⇀ Du`, `|Duₙ|ᵖ dx → m`, `|uₙ|^q dx → ν`, and

* `ν = |u|^q dx + ∑_{x ∈ D} ν{x} δ_x`, with the countable set `D` of atoms of `m`,
* `|Du|ᵖ dx + ∑_{x ∈ D} m{x} δ_x ≤ m`,
* `ν{x}^{1/q} ≤ S m{x}^{1/p}` for every `x`, with the constant `S` of the Sobolev inequality. -/
theorem exists_subseq_concentration_compactness (hp : 1 < p) (hn : 0 < finrank ℝ E)
    (hq0 : 0 < q) (hq : (q : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) {u : ℕ → E → F}
    (hu : ∀ n, MemWkp μ ⊤ p 1 (u n)) {M : ℝ≥0∞} (hM : M ≠ ⊤) (huM : ∀ n, eLpNorm (u n) p μ ≤ M)
    (hDM : ∀ n, eLpNorm (weakFDeriv μ ⊤ (u n)) p μ ≤ M) :
    ∃ (φ : ℕ → ℕ) (u₀ : E → F) (m ν : Measure E), StrictMono φ ∧ MemWkp μ ⊤ p 1 u₀ ∧
      IsFiniteMeasure m ∧ IsFiniteMeasure ν ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ u (φ n) x) atTop (𝓝 (u₀ x))) ∧
      (∀ K, IsCompact K → Tendsto (fun n ↦ eLpNorm (fun x ↦ u (φ n) x - u₀ x) p (μ.restrict K))
        atTop (𝓝 0)) ∧
      TendstoSetIntegral (fun n ↦ weakFDeriv μ ⊤ (u (φ n))) (weakFDeriv μ ⊤ u₀) μ ∧
      TendstoVague (fun n x ↦ ‖weakFDeriv μ ⊤ (u (φ n)) x‖ₑ ^ (p : ℝ)) m μ ∧
      TendstoVague (fun n x ↦ ‖u (φ n) x‖ₑ ^ (q : ℝ)) ν μ ∧
      {x | m {x} ≠ 0}.Countable ∧
      ν = μ.withDensity (fun x ↦ ‖u₀ x‖ₑ ^ (q : ℝ)) +
        Measure.sum (fun x : {x | m {x} ≠ 0} ↦ ν {(x : E)} • Measure.dirac (x : E)) ∧
      μ.withDensity (fun x ↦ ‖weakFDeriv μ ⊤ u₀ x‖ₑ ^ (p : ℝ)) +
        Measure.sum (fun x : {x | m {x} ≠ 0} ↦ m {(x : E)} • Measure.dirac (x : E)) ≤ m ∧
      ∀ x, ν {x} ^ (1 / (q : ℝ)) ≤ SNormLESNormFDerivOfEqConst F μ p * m {x} ^ (1 / (p : ℝ)) := by
  set S : ℝ≥0∞ := ((SNormLESNormFDerivOfEqConst F μ p : ℝ≥0) : ℝ≥0∞)
  have hum (n : ℕ) : AEStronglyMeasurable (u n) μ := by
    have := (hu n).aestronglyMeasurable
    rwa [Opens.coe_top, Measure.restrict_univ] at this
  obtain ⟨φ, u₀, m, ν, hφ, hu₀, hm, hν, hae, h⟩ := MemD1.exists_subseq_concentration_compactness hp
    (lt_of_inv_eq_sub hp.le hn hq0 hq) hn (S := S) ENNReal.coe_ne_top
    (fun _ hw ↦ hw.eLpNorm_le_weakFDeriv hp.le hn hq) (fun n ↦ (hu n).memD1 hp.le hn hq0.ne' hq)
    (M := M + S * M) (ENNReal.add_ne_top.2 ⟨hM, ENNReal.mul_ne_top ENNReal.coe_ne_top hM⟩)
    (fun n ↦ (((hu n).eLpNorm_le_weakFDeriv hp.le hn hq).trans (by gcongr; exact hDM n)).trans
      le_add_self) (fun n ↦ (hDM n).trans le_self_add)
  refine ⟨φ, u₀, m, ν, hφ, memWkp_one_iff.2 ⟨?_, _, hu₀.hasWeakFDeriv, ?_⟩, hm, hν, hae, h⟩
  · rw [Opens.coe_top, Measure.restrict_univ,
      memLp_iff_eLpNorm_of_ne_zero (by exact_mod_cast (one_pos.trans hp).ne')]
    refine ((Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ hum (φ n)) u₀
      hu₀.memLp.aestronglyMeasurable hae).trans ?_).trans_lt hM.lt_top
    exact liminf_le_of_frequently_le' (.of_forall fun n ↦ huM _)
  · rw [Opens.coe_top, Measure.restrict_univ]
    exact hu₀.memLp_weakFDeriv

end PDEResLib
