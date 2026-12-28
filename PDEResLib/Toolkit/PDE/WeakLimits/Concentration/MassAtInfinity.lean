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

/-- The upper limit of a sum, one of whose terms converges. -/
theorem limsup_add_eq_of_tendsto {a b : ℕ → ℝ≥0∞} {L : ℝ≥0∞} (ha : Tendsto a atTop (𝓝 L)) :
    limsup (fun n ↦ a n + b n) atTop = L + limsup b atTop := by
  refine le_antisymm ?_ ?_
  · have h := ENNReal.limsup_add_le (f := atTop) a b
    rwa [ha.limsup_eq] at h
  · rcases eq_or_ne L 0 with rfl | hL
    · rw [zero_add]
      exact limsup_le_limsup (.of_forall fun n ↦ le_add_self)
    have hne : (𝓝[<] L).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hL⟩
    have h1 : Tendsto (fun t ↦ t + limsup b atTop) (𝓝[<] L) (𝓝 (L + limsup b atTop)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).add_const _
    refine le_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← limsup_const_add atTop b t (by isBoundedDefault) (by isBoundedDefault)]
    refine limsup_le_limsup ?_
    filter_upwards [ha.eventually (lt_mem_nhds ht)] with n hn
    gcongr

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}

/-- **The balance of the masses**: if `gₙ dμ → m` vaguely, then the upper limit of the total masses
is `m(E)` plus the mass at infinity. -/
theorem TendstoVague.limsup_lintegral_eq {g : ℕ → E → ℝ≥0∞} {m : Measure E} [IsFiniteMeasure m]
    (h : TendstoVague g m μ) (hg : ∀ n, AEMeasurable (g n) μ) :
    limsup (fun n ↦ ∫⁻ x, g n x ∂μ) atTop = m univ + massAtInfinity g μ := by
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  choose χ hχ hχc hχs hχ1 hχI using fun k : ℕ ↦ exists_smooth_cutoff
    (isCompact_closedBall (0 : E) (k + 1)) (isOpen_ball : IsOpen (ball (0 : E) (k + 2)))
    (closedBall_subset_ball (by linarith))
  set T : ℕ → ℝ≥0∞ := fun k ↦ limsup (fun n ↦ ∫⁻ x in (ball 0 ((k : ℝ) + 1))ᶜ, g n x ∂μ) atTop
  have hT : Tendsto T atTop (𝓝 (massAtInfinity g μ)) := tendsto_massAtInfinity g μ
  -- the mass of `m` is the limit of the integrals of the cutoff functions
  have ha : Tendsto (fun k ↦ ∫⁻ x, ENNReal.ofReal (χ k x) ∂m) atTop (𝓝 (m univ)) := by
    have h1 : Tendsto (fun k : ℕ ↦ m (closedBall 0 ((k : ℝ) + 1))) atTop (𝓝 (m univ)) := by
      have h2 := tendsto_measure_iUnion_atTop (μ := m)
        (s := fun k : ℕ ↦ closedBall (0 : E) (k + 1))
        (fun i j hij ↦ closedBall_subset_closedBall (by gcongr))
      have h3 : ⋃ k : ℕ, closedBall (0 : E) (k + 1) = univ := by
        rw [eq_univ_iff_forall]
        intro x
        obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
        exact mem_iUnion.2 ⟨k, by rw [mem_closedBall_zero_iff]; linarith⟩
      rwa [h3] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun k ↦ ?_) fun k ↦ ?_
    · rw [← lintegral_indicator_one measurableSet_closedBall]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ closedBall (0 : E) (k + 1)
      · simp [hx, hχ1 k hx]
      · simp [hx]
    · refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_one.2 (hχI k x).2).trans ?_
      simp
  -- splitting with the cutoff functions
  have hsplit (k : ℕ) : limsup (fun n ↦ ∫⁻ x, g n x ∂μ) atTop =
      ∫⁻ x, ENNReal.ofReal (χ k x) ∂m +
        limsup (fun n ↦ ∫⁻ x, ENNReal.ofReal (1 - χ k x) * g n x ∂μ) atTop := by
    rw [← limsup_add_eq_of_tendsto (h (χ k) (hχ k).continuous (hχc k) fun x ↦ (hχI k x).1)]
    congr 1
    ext n
    have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (χ k x) * g n x) μ :=
      (hχ k).continuous.measurable.ennreal_ofReal.aemeasurable.mul (hg n)
    rw [← lintegral_add_left' hm]
    refine lintegral_congr fun x ↦ ?_
    rw [← add_mul, ← ENNReal.ofReal_add (hχI k x).1 (sub_nonneg.2 (hχI k x).2), add_sub_cancel,
      ENNReal.ofReal_one, one_mul]
  have hup (k : ℕ) : limsup (fun n ↦ ∫⁻ x, ENNReal.ofReal (1 - χ k x) * g n x ∂μ) atTop ≤ T k := by
    refine limsup_le_limsup (.of_forall fun n ↦ ?_)
    rw [← lintegral_indicator measurableSet_ball.compl]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ ball (0 : E) (k + 1)
    · simp [hχ1 k (ball_subset_closedBall hx)]
    · rw [indicator_of_mem (by exact hx)]
      refine mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 ?_)
      linarith [(hχI k x).1]
  have hlow (k : ℕ) : T (k + 1) ≤
      limsup (fun n ↦ ∫⁻ x, ENNReal.ofReal (1 - χ k x) * g n x ∂μ) atTop := by
    refine limsup_le_limsup (.of_forall fun n ↦ ?_)
    rw [← lintegral_indicator measurableSet_ball.compl]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ ball (0 : E) (((k + 1 : ℕ) : ℝ) + 1)
    · simp only [mem_compl_iff, hx, not_true_eq_false, not_false_eq_true, indicator_of_notMem]
      exact zero_le
    · rw [indicator_of_mem (by exact hx)]
      have h0 : χ k x = 0 := by
        by_contra h0
        have h1 := hχs k (subset_tsupport _ h0)
        rw [mem_ball_zero_iff] at h1 hx
        push_cast at hx
        linarith
      simp [h0]
  refine le_antisymm (ge_of_tendsto' (ha.add hT) fun k ↦ ?_)
    (le_of_tendsto' (ha.add (hT.comp (tendsto_add_atTop_nat 1))) fun k ↦ ?_)
  · rw [hsplit k]
    gcongr
    exact hup k
  · rw [hsplit k]
    gcongr
    exact hlow k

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
  have hA := tendsto_limsup_eLpNorm_ball_compl hq0 hum
  have hB := tendsto_limsup_eLpNorm_ball_compl hp0 hDm
  have hC0 := ENNReal.Tendsto.const_mul (tendsto_eLpNorm_restrict_ball_compl hq0 hu₀.memLp)
    (a := C) (.inr hC)
  rw [mul_zero] at hC0
  -- the terms with the gradient of the cutoff functions
  have hterm (k : ℕ) : limsup (fun n ↦ eLpNorm (fun x ↦ (fderiv ℝ (χ k) x).smulRight (u n x)) p μ)
      atTop ≤ C * eLpNorm u₀ q (μ.restrict (ball 0 (k + 1))ᶜ) := by
    obtain ⟨M, hM⟩ := ((hχ k).continuous_fderiv (by simp)).bounded_above_of_compact_support
      ((hχc k).fderiv ℝ)
    have h1 := ENNReal.Tendsto.const_mul (hloc _ (hχc k)) (a := ENNReal.ofReal M) (.inr (by simp))
    have h2 := h1.add_const (C * eLpNorm u₀ q (μ.restrict (ball 0 (k + 1))ᶜ))
    rw [mul_zero, zero_add] at h2
    rw [← h2.limsup_eq]
    refine limsup_le_limsup (.of_forall fun n ↦ ?_)
    have hsub : AEStronglyMeasurable (fun x ↦ u n x - u₀ x) μ := (hum n).sub hu₀m
    have e : (fun x ↦ (fderiv ℝ (χ k) x).smulRight (u n x)) =
        (fun x ↦ (fderiv ℝ (χ k) x).smulRight (u n x - u₀ x)) +
          fun x ↦ (fderiv ℝ (χ k) x).smulRight (u₀ x) := by
      ext x v
      simp [smul_sub]
    rw [e]
    refine (eLpNorm_add_le (by exact_mod_cast hp)).trans (add_le_add ?_ (hest k u₀ hu₀m))
    have hsm := aestronglyMeasurable_fderiv_smulRight (hχ k) hsub
    have hsupp : Function.support (fun x ↦ (fderiv ℝ (χ k) x).smulRight (u n x - u₀ x)) ⊆
        tsupport (χ k) := by
      intro x hx
      by_contra hcon
      refine hx ?_
      have : fderiv ℝ (χ k) x = 0 := by
        by_contra h2
        exact hcon (support_fderiv_subset ℝ h2)
      simp [this]
    rw [← eLpNorm_restrict_eq_of_support_subset hsm hsupp]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hsm.restrict (.of_forall fun x ↦ ?_) p
    rw [ContinuousLinearMap.norm_smulRight_apply]
    gcongr
    exact hM x
  -- the estimate for fixed `k` and `n`
  have hkn (k n : ℕ) : eLpNorm (u n) q (μ.restrict (ball 0 (((2 * k + 1 : ℕ) : ℝ) + 1))ᶜ) ≤
      S * (eLpNorm (weakFDeriv μ ⊤ (u n)) p (μ.restrict (ball 0 ((k : ℝ) + 1))ᶜ) +
        eLpNorm (fun x ↦ (fderiv ℝ (χ k) x).smulRight (u n x)) p μ) := by
    have hζ : AEStronglyMeasurable (fun x ↦ (1 - χ k x) • u n x) μ :=
      (continuous_const.sub (hχ k).continuous).aestronglyMeasurable.smul (hum n)
    have hζD : AEStronglyMeasurable (fun x ↦ (1 - χ k x) • weakFDeriv μ ⊤ (u n) x) μ :=
      (continuous_const.sub (hχ k).continuous).aestronglyMeasurable.smul (hDm n)
    refine le_trans ?_ (((hu n).eLpNorm_sub_smul_le hp hpq hn hq hS0 hS (hχ k) (hχc k)).trans ?_)
    · refine le_trans (le_of_eq ?_) (eLpNorm_mono_measure _
        (Measure.restrict_le_self (s := (ball 0 (((2 * k + 1 : ℕ) : ℝ) + 1))ᶜ)))
      refine eLpNorm_congr_ae ((ae_restrict_iff' measurableSet_ball.compl).2 (.of_forall ?_))
      intro x hx
      have h0 : χ k x = 0 := by
        by_contra h0
        refine hx (ball_subset_ball ?_ (hχs k (subset_tsupport _ h0)))
        push_cast
        linarith
      simp only [h0, sub_zero, one_smul]
    · gcongr
      have hsupp : Function.support (fun x ↦ (1 - χ k x) • weakFDeriv μ ⊤ (u n) x) ⊆
          (ball 0 ((k : ℝ) + 1))ᶜ := fun x hx hxb ↦ hx (by simp [hχ1 k x hxb])
      rw [← eLpNorm_restrict_eq_of_support_subset hζD hsupp]
      refine eLpNorm_mono_ae hζD.restrict (.of_forall fun x ↦ ?_)
      have h1 := hχI k x
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h1.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [h1.1])
  -- the limits
  have hk (k : ℕ) : limsup (fun n ↦ eLpNorm (u n) q
      (μ.restrict (ball 0 (((2 * k + 1 : ℕ) : ℝ) + 1))ᶜ)) atTop ≤
      S * (limsup (fun n ↦ eLpNorm (weakFDeriv μ ⊤ (u n)) p (μ.restrict (ball 0 ((k : ℝ) + 1))ᶜ))
        atTop + C * eLpNorm u₀ q (μ.restrict (ball 0 (k + 1))ᶜ)) := by
    refine (limsup_le_limsup (.of_forall (hkn k))).trans ?_
    rw [ENNReal.limsup_const_mul_of_ne_top hS0]
    gcongr
    refine (ENNReal.limsup_add_le _ _).trans ?_
    gcongr
    exact hterm k
  have h2k : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (by omega : k ≤ 2 * k + 1)) tendsto_id
  have hlim := ENNReal.Tendsto.const_mul (hB.add hC0) (a := S) (.inr hS0)
  rw [add_zero] at hlim
  exact le_of_tendsto_of_tendsto' (hA.comp h2k) hlim hk

end PDEResLib
