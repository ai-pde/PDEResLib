import Mathlib.Topology.Algebra.Order.LiminfLimsup
import PDEResLib.Toolkit.PDE.WeakLimits.Concentration.Lions

/-!
# The loss of mass at infinity

If `gₙ dμ → m` is tested with functions of compact support only, then mass may escape to infinity.
The escaping mass is `lim_{R → ∞} lim sup_{n → ∞} ∫_{|x| ≥ R} gₙ dμ`. With it the balance of the
masses is exact, and the Sobolev inequality relates the masses at infinity of `|uₙ|^q` and `|Duₙ|ᵖ`
in the same way as the masses of the atoms of the limit measures.

## Main definitions

* `PDEResLib.massAtInfinity g μ`: the mass at infinity of the sequence `gₙ dμ`.

## Main results

* `PDEResLib.TendstoVague.limsup_lintegral_eq`: `lim sup ∫ gₙ dμ = m(E) + g_∞`.
* `PDEResLib.massAtInfinity_rpow_le`: `ν_∞^{1/q} ≤ S m_∞^{1/p}` at the critical exponent.
-/

open MeasureTheory Set Filter Topology TopologicalSpace Metric Module
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The mass at infinity of the measures `gₙ dμ`:
`lim_{k → ∞} lim sup_{n → ∞} ∫_{|x| ≥ k + 1} gₙ dμ`. The limit in `k` is an infimum, since the
integrals decrease. -/
def massAtInfinity (g : ℕ → E → ℝ≥0∞) (μ : Measure E) : ℝ≥0∞ :=
  ⨅ k : ℕ, limsup (fun n ↦ ∫⁻ x in (ball 0 (k + 1))ᶜ, g n x ∂μ) atTop

/-- The integrals outside balls decrease with the radius. -/
theorem antitone_limsup_lintegral_ball_compl (g : ℕ → E → ℝ≥0∞) (μ : Measure E) :
    Antitone fun k : ℕ ↦ limsup (fun n ↦ ∫⁻ x in (ball 0 ((k : ℝ) + 1))ᶜ, g n x ∂μ) atTop := by
  intro j k hjk
  refine limsup_le_limsup (.of_forall fun n ↦ lintegral_mono' (Measure.restrict_mono
    (compl_subset_compl.2 (ball_subset_ball ?_)) le_rfl) le_rfl)
  gcongr

/-- The mass at infinity is the limit of the masses outside large balls. -/
theorem tendsto_massAtInfinity (g : ℕ → E → ℝ≥0∞) (μ : Measure E) :
    Tendsto (fun k : ℕ ↦ limsup (fun n ↦ ∫⁻ x in (ball 0 ((k : ℝ) + 1))ᶜ, g n x ∂μ) atTop) atTop
      (𝓝 (massAtInfinity g μ)) :=
  tendsto_atTop_iInf (antitone_limsup_lintegral_ball_compl g μ)

/-- `liminf a + limsup b ≤ limsup (a + b)` in `[0, ∞]`. -/
theorem liminf_add_limsup_le (a b : ℕ → ℝ≥0∞) :
    liminf a atTop + limsup b atTop ≤ limsup (fun n ↦ a n + b n) atTop := by
  rw [liminf_eq_iSup_iInf_of_nat, ENNReal.iSup_add]
  refine iSup_le fun N ↦ ?_
  rw [← limsup_const_add atTop b _ (by isBoundedDefault) (by isBoundedDefault)]
  refine limsup_le_limsup ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
  exact add_le_add (iInf₂_le n hn) le_rfl

/-- The upper limit of a sum, one of whose terms converges. -/
theorem limsup_add_eq_of_tendsto {a b : ℕ → ℝ≥0∞} {L : ℝ≥0∞} (ha : Tendsto a atTop (𝓝 L)) :
    limsup (fun n ↦ a n + b n) atTop = L + limsup b atTop := by
  refine le_antisymm ?_ ?_
  · exact ha.limsup_eq ▸ ENNReal.limsup_add_le (f := atTop) a b
  · exact ha.liminf_eq ▸ liminf_add_limsup_le a b

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}

/-- **The balance of the masses**: if `gₙ dμ → m` vaguely, then the upper limit of the total masses
is `m(E)` plus the mass at infinity. -/
theorem TendstoVague.limsup_lintegral_eq {g : ℕ → E → ℝ≥0∞} {m : Measure E}
    (h : TendstoVague g m μ) (hg : ∀ n, AEMeasurable (g n) μ) :
    limsup (fun n ↦ ∫⁻ x, g n x ∂μ) atTop = m univ + massAtInfinity g μ := by
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  have _ := hg
  have hT := tendsto_massAtInfinity g μ
  have hs (k : ℕ) : limsup (fun n ↦ ∫⁻ x, g n x ∂μ) atTop =
      limsup (fun n ↦ ∫⁻ x in ball 0 ((k : ℝ) + 1), g n x ∂μ +
        ∫⁻ x in (ball 0 ((k : ℝ) + 1))ᶜ, g n x ∂μ) atTop := by
    simp only [lintegral_add_compl _ measurableSet_ball]
  refine le_antisymm (ge_of_tendsto' (hT.const_add _) fun k ↦ ?_) (le_of_tendsto' (Tendsto.add
    (f := fun k : ℕ ↦ m (closedBall 0 k)) ?_ hT) fun k ↦ ?_)
  · rw [hs k]
    refine (ENNReal.limsup_add_le _ _).trans (add_le_add ((limsup_le_limsup (.of_forall fun n ↦
      lintegral_mono_set ball_subset_closedBall)).trans ?_) le_rfl)
    exact h.limsup_setLIntegral_le_of_subset (isCompact_closedBall _ _) isOpen_univ
      (subset_univ _)
  · rw [← iUnion_closedBall_nat (0 : E)]
    exact tendsto_measure_iUnion_atTop fun i j hij ↦ closedBall_subset_closedBall (by gcongr)
  · rw [hs k]
    exact (add_le_add (h.le_liminf_setLIntegral_of_subset (isCompact_closedBall _ _) isOpen_ball
      (closedBall_subset_ball (lt_add_one _))) le_rfl).trans (liminf_add_limsup_le _ _)

variable [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {p q : ℝ≥0}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  [NormedSpace ℝ F] [CompleteSpace F] in
/-- The mass at infinity of `|fₙ|ʳ`, in terms of `Lʳ` norms. -/
theorem tendsto_limsup_eLpNorm_ball_compl {r : ℝ≥0} (hr : 0 < r) {f : ℕ → E → F}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) :
    Tendsto (fun k : ℕ ↦ limsup (fun n ↦ eLpNorm (f n) r (μ.restrict (ball 0 ((k : ℝ) + 1))ᶜ))
      atTop) atTop (𝓝 (massAtInfinity (fun n x ↦ ‖f n x‖ₑ ^ (r : ℝ)) μ ^ (1 / (r : ℝ)))) := by
  have hr' : (0 : ℝ) < 1 / r := by have : (0 : ℝ) < r := hr; positivity
  refine (((ENNReal.continuous_rpow_const (y := 1 / (r : ℝ))).tendsto _).comp
    (tendsto_massAtInfinity _ μ)).congr fun k ↦ ?_
  have h1 := OrderIso.limsup_apply (f := atTop) (ENNReal.orderIsoRpow (1 / (r : ℝ)) hr')
    (u := fun n ↦ ∫⁻ x in (ball 0 ((k : ℝ) + 1))ᶜ, ‖f n x‖ₑ ^ (r : ℝ) ∂μ) (by isBoundedDefault)
    (by isBoundedDefault) (by isBoundedDefault) (by isBoundedDefault)
  refine h1.trans ?_
  congr 1
  ext n
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hr.ne') ENNReal.coe_ne_top
    (hf n).restrict, ENNReal.coe_toReal]
  rfl

/-- The Sobolev inequality for `(1 - φ) u`, with the product rule. -/
theorem MemD1.eLpNorm_sub_smul_le (hp : 1 ≤ p) (hpq : p ≤ q) (hn : 0 < finrank ℝ E)
    (hq : (q : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) {S : ℝ≥0∞} (hS0 : S ≠ ⊤)
    (hS : ∀ w : E → F, MemWkp μ ⊤ p 1 w → eLpNorm w q μ ≤ S * eLpNorm (weakFDeriv μ ⊤ w) p μ)
    {u : E → F} (hu : MemD1 μ p q u) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    eLpNorm (fun x ↦ (1 - φ x) • u x) q μ ≤
      S * (eLpNorm (fun x ↦ (1 - φ x) • weakFDeriv μ ⊤ u x) p μ +
        eLpNorm (fun x ↦ (fderiv ℝ φ x).smulRight (u x)) p μ) := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (one_pos.trans_le hp).ne'
  have hφu := hu.smul_cutoff hp0 (by exact_mod_cast hpq) hφ hφc
  have e1 : (fun x ↦ (1 - φ x) • u x) = u - fun x ↦ φ x • u x := by
    ext x
    rw [Pi.sub_apply, sub_smul, one_smul]
  have e2 : weakFDeriv μ ⊤ (u - fun x ↦ φ x • u x) =ᵐ[μ]
      (fun x ↦ (1 - φ x) • weakFDeriv μ ⊤ u x) - fun x ↦ (fderiv ℝ φ x).smulRight (u x) := by
    filter_upwards [hu.weakFDeriv_sub_ae_eq hφu, hu.weakFDeriv_smul_ae_eq hφ] with x h1 h2
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, sub_smul, one_smul]
    abel
  rw [e1]
  refine ((hu.sub hφu).eLpNorm_le hp hpq hn hq hS0 hS).trans ?_
  gcongr
  rw [eLpNorm_congr_ae e2]
  exact eLpNorm_sub_le (by exact_mod_cast hp)

/-- **The Sobolev inequality for the masses at infinity**: let `1/q = 1/p - 1/n` and let `uₙ → u`
in `Lᵖ` on compact sets, where `uₙ, u ∈ D^{1,p}`. Then `ν_∞^{1/q} ≤ S m_∞^{1/p}` for the masses at
infinity `ν_∞` of `|uₙ|^q dx` and `m_∞` of `|Duₙ|ᵖ dx`. -/
theorem massAtInfinity_rpow_le (hp : 1 ≤ p) (hq0 : 0 < q) (hn : 0 < finrank ℝ E)
    (hq : (q : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) {S : ℝ≥0∞} (hS0 : S ≠ ⊤)
    (hS : ∀ w : E → F, MemWkp μ ⊤ p 1 w → eLpNorm w q μ ≤ S * eLpNorm (weakFDeriv μ ⊤ w) p μ)
    {u : ℕ → E → F} {u₀ : E → F} (hu : ∀ n, MemD1 μ p q (u n)) (hu₀ : MemD1 μ p q u₀)
    (hloc : ∀ K, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ u n x - u₀ x) p (μ.restrict K)) atTop (𝓝 0)) :
    massAtInfinity (fun n x ↦ ‖u n x‖ₑ ^ (q : ℝ)) μ ^ (1 / (q : ℝ)) ≤
      S * massAtInfinity (fun n x ↦ ‖weakFDeriv μ ⊤ (u n) x‖ₑ ^ (p : ℝ)) μ ^ (1 / (p : ℝ)) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hpq : p ≤ q := (lt_of_inv_eq_sub hp hn hq0 hq).le
  have hum (n : ℕ) := (hu n).memLp.aestronglyMeasurable
  have hDm (n : ℕ) := (hu n).memLp_weakFDeriv.aestronglyMeasurable
  have hu₀m := hu₀.memLp.aestronglyMeasurable
  obtain ⟨χ, hχ, hχc, hχI, hχ1, hχs, C, hC, hest⟩ := exists_seq_cutoff (μ := μ) hpq hn hq F
  -- the terms with the gradient of the cutoff functions
  have hterm (k : ℕ) : limsup (fun n ↦ eLpNorm (fun x ↦ (fderiv ℝ (χ k) x).smulRight (u n x)) p μ)
      atTop ≤ C * eLpNorm u₀ q (μ.restrict (ball 0 (k + 1))ᶜ) := by
    obtain ⟨M, hM, hMχ⟩ := exists_eLpNorm_fderiv_smulRight_le (F := F) (μ := μ) (hχ k) (hχc k) p
    have h2 := (ENNReal.Tendsto.const_mul (hloc _ (hχc k)) (a := M) (.inr hM)).add_const
      (C * eLpNorm u₀ q (μ.restrict (ball 0 (k + 1))ᶜ))
    rw [mul_zero, zero_add] at h2
    refine (limsup_le_limsup (.of_forall fun n ↦ ?_)).trans h2.limsup_eq.le
    have e : (fun x ↦ (fderiv ℝ (χ k) x).smulRight (u n x)) =
        (fun x ↦ (fderiv ℝ (χ k) x).smulRight (u n x - u₀ x)) +
          fun x ↦ (fderiv ℝ (χ k) x).smulRight (u₀ x) := by
      ext x v
      simp [smul_sub]
    rw [e]
    exact (eLpNorm_add_le (by exact_mod_cast hp)).trans
      (add_le_add (hMχ _ ((hum n).sub hu₀m)) (hest k u₀ hu₀m))
  -- the estimate for fixed `k` and `n`
  have hkn (k n : ℕ) : eLpNorm (u n) q (μ.restrict (ball 0 (((2 * k + 1 : ℕ) : ℝ) + 1))ᶜ) ≤
      S * (eLpNorm (weakFDeriv μ ⊤ (u n)) p (μ.restrict (ball 0 ((k : ℝ) + 1))ᶜ) +
        eLpNorm (fun x ↦ (fderiv ℝ (χ k) x).smulRight (u n x)) p μ) := by
    have hζ : AEStronglyMeasurable (fun x ↦ 1 - χ k x) μ :=
      (continuous_const.sub (hχ k).continuous).aestronglyMeasurable
    have hb (r : ℝ) : MeasurableSet (ball (0 : E) r)ᶜ := measurableSet_ball.compl
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict (hb _).nullMeasurableSet,
      ← eLpNorm_indicator_eq_eLpNorm_restrict (hb _).nullMeasurableSet]
    refine le_trans (eLpNorm_mono ((hum n).indicator (hb _)) fun x ↦ ?_)
      (((hu n).eLpNorm_sub_smul_le hp hpq hn hq hS0 hS (hχ k) (hχc k)).trans ?_)
    · by_cases hx : x ∈ ball (0 : E) (((2 * k + 1 : ℕ) : ℝ) + 1)
      · rw [indicator_of_notMem (by simpa using hx), norm_zero]
        exact norm_nonneg _
      · have h0 : χ k x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
          hx (ball_subset_ball (by push_cast; linarith) (hχs k h))
        simpa [h0] using norm_indicator_le_norm_self _ _
    · gcongr
      refine eLpNorm_mono (hζ.smul (hDm n)) fun x ↦ ?_
      change ‖(1 - χ k x) • weakFDeriv μ ⊤ (u n) x‖ ≤ _
      by_cases hx : x ∈ ball (0 : E) ((k : ℝ) + 1)
      · simp [hχ1 k x hx]
      · rw [indicator_of_mem (by exact hx), norm_smul,
          Real.norm_of_nonneg (sub_nonneg.2 (hχI k x).2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχI k x).1])
  -- the limits
  have hC0 := ENNReal.Tendsto.const_mul (tendsto_eLpNorm_restrict_ball_compl hq0 hu₀.memLp)
    (a := C) (.inr hC)
  rw [mul_zero] at hC0
  have hlim := ENNReal.Tendsto.const_mul ((tendsto_limsup_eLpNorm_ball_compl hp0 hDm).add hC0)
    (a := S) (.inr hS0)
  rw [add_zero] at hlim
  refine le_of_tendsto_of_tendsto' ((tendsto_limsup_eLpNorm_ball_compl hq0 hum).comp
    (tendsto_atTop_mono (fun k ↦ (by omega : k ≤ 2 * k + 1)) tendsto_id)) hlim fun k ↦ ?_
  refine (limsup_le_limsup (.of_forall (hkn k))).trans ?_
  rw [ENNReal.limsup_const_mul_of_ne_top hS0]
  gcongr
  exact (ENNReal.limsup_add_le _ _).trans (add_le_add le_rfl (hterm k))

end PDEResLib
