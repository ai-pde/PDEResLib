import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Quasilinear.LocalExistence.Solution

/-!
# Quasilinear systems: continuity in `Hˢ`

Solutions (`IsSolutionOn`) are continuous into `Hˢ` and `C¹` into `H^{s−1}`.

Proof: the energy inequality `‖w(t)‖² ≤ e^{(2CR + 1)t}‖w(0)‖²` (from `lin_existence` and
`lin_uniqueness` on `[0, t]`, extended to every `t` because closed `Hˢ`-balls are closed in
`H^{s−1}`) gives `limsup_{t→t₀⁺} ‖w(t)‖ ≤ ‖w(t₀)‖` after restarting at `t₀`
(`IsSolutionOn.shift`), and the same from the left after time reversal
(`IsSolutionOn.reverse`). With weak continuity in `Hˢ` (bounded in `Hˢ` and continuous into
`H^{s−1}`; test against frequency truncations), `‖w(t) − w(t₀)‖² → 0`.

## Main statements

* `IsSolutionOn.norm_sq_le` — the energy inequality;
* `IsSolutionOn.continuousOn_inner` — weak continuity in `Hˢ`;
* `IsSolutionOn.continuousOn` — continuity into `Hˢ`;
* `IsSolutionOn.hasDerivWithinAt` — `∂ₜw = −Σₖ Aₖ(w)∂ₖw` in `H^{s−1}` on `[0, T]`.
-/

open MeasureTheory Set Filter Topology PDEResLib PDEResLib.BesselPotentialSpace

noncomputable section

namespace HyperbolicEquations.Quasilinear

variable {n m : ℕ} {a : AffineCoeff n m} {s : ℝ}

/-! ### Auxiliary lemmas -/

/-- For `n = 0` there are no derivatives: the drift vanishes. -/
private theorem drift_eq_zero_of_n (hn : n = 0) (hs : (n : ℝ) / 2 + 1 < s)
    (v h : 𝐇ᵣ[n, m] s) : drift a hs v h = 0 := by
  subst hn
  rw [drift_apply, quasiOp_apply]
  refine ext_component fun i => ?_
  rw [map_add, comp_opConst, comp_opVar]
  simp

/-- For `m = 0` every field vanishes. -/
private theorem norm_eq_zero_of_m {t : ℝ} (hm : m = 0) (u : 𝐇[n, m] t) : ‖u‖ = 0 := by
  subst hm
  have h := norm_sq_eq_sum u
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
  exact pow_eq_zero_iff two_ne_zero |>.1 h

/-- The frequency truncations `P_N φ ∈ H^{s+1}` converge to `φ` in `Hˢ`. -/
private theorem tendsto_incl_projSmooth {r : ℝ} (h : r ≤ r + 1) (φ : 𝐇[n, m] r) :
    Tendsto (fun N : ℕ => inclusion _ h (projSmooth _ (N : ℝ) h φ)) atTop (𝓝 φ) := by
  simp_rw [inclusion_projSmooth]
  exact (tendsto_proj φ).comp tendsto_natCast_atTop_atTop

/-- **Energy inequality**: `‖w(t)‖² ≤ e^{(2CR + 1)t}‖w(0)‖²`, `C = quasiEnergyConst a hs`. -/
theorem IsSolutionOn.norm_sq_le {hs : (n : ℝ) / 2 + 1 < s} {T R : ℝ}
    {w : ℝ → 𝐇ᵣ[n, m] s} (h : IsSolutionOn a hs T w) (hR : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ R) :
    ∀ t ∈ Icc 0 T,
      ‖w t‖ ^ 2 ≤ Real.exp ((2 * (quasiEnergyConst a hs * R) + 1) * t) * ‖w 0‖ ^ 2 := by
  intro t ht
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 h0T)
  have hC := quasiEnergyConst_nonneg a hs
  set E := Real.exp ((2 * (quasiEnergyConst a hs * R) + 1) * t) * ‖w 0‖ ^ 2 with hE
  have hE1 : 1 ≤ Real.exp ((2 * (quasiEnergyConst a hs * R) + 1) * t) :=
    Real.one_le_exp (by have := ht.1; positivity)
  have hE0 : 0 ≤ E := by positivity
  -- trivial cases `m = 0`, `n = 0`, `t = 0`
  rcases Nat.eq_zero_or_pos m with hm | hm
  · rw [show ‖w t‖ = 0 from norm_eq_zero_of_m hm (w t : 𝐇[n, m] s)]
    simpa using hE0
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hwt : w t = w 0 := by
      have := h.2.2 t ht
      simp only [drift_eq_zero_of_n hn, intervalIntegral.integral_zero, sub_zero] at this
      exact Subtype.ext (inclusion_injective _ this)
    rw [hwt]
    nlinarith [sq_nonneg ‖w 0‖]
  rcases ht.1.eq_or_lt with ht0 | ht0
  · subst ht0
    simp [hE]
  -- the main case: a solution of the linearized problem with a bounded coefficient field
  have h' := h.mono ht.2
  obtain ⟨hlin, -⟩ := h'.isQuasiSolution
  have hwm : AEStronglyMeasurable w (volume.restrict (Ioc 0 t)) := h'.2.1
  set g := hwm.mk w with hg_def
  have hg : StronglyMeasurable g := hwm.stronglyMeasurable_mk
  set v : ℝ → 𝐇ᵣ[n, m] s := fun τ => if ‖g τ‖ ≤ R then g τ else 0 with hv_def
  have hv : StronglyMeasurable v :=
    StronglyMeasurable.ite (measurableSet_le hg.norm.measurable measurable_const) hg
      stronglyMeasurable_const
  have hvR : ∀ τ, ‖v τ‖ ≤ R := fun τ => by
    simp only [hv_def]
    split_ifs with h1
    exacts [h1, by simpa using hR0]
  have hwv : w =ᵐ[volume.restrict (Ioc 0 t)] v := by
    filter_upwards [hwm.ae_eq_mk, ae_restrict_mem measurableSet_Ioc] with τ h1 h2
    have : ‖g τ‖ ≤ R := by rw [hg_def, ← h1]; exact hR τ ⟨h2.1.le, h2.2.trans ht.2⟩
    show w τ = if ‖g τ‖ ≤ R then g τ else 0
    rw [if_pos this, h1]
  have hvlin := isLinSolution_congr_self a hs hlin hwv
  obtain ⟨u, hu, hub⟩ := lin_existence a hn hm hs ht0 hv hvR (f := 0) MemLp.zero (w 0)
  have huv := lin_uniqueness a hs hvR hvlin hu
  -- the bound a.e., then everywhere since closed balls are closed in `H^{s−1}`
  have hs1 : s - 1 ≤ s := by linarith
  have hae : ∀ᵐ τ ∂(volume.restrict (Ioc 0 t)), inclusion _ hs1 (w τ : 𝐇[n, m] s) ∈
      inclusion _ hs1 '' ((realSubmodule (Sp n) s (Fin m) : Set (𝐇[n, m] s)) ∩
        Metric.closedBall 0 (Real.sqrt E)) := by
    filter_upwards [hwv, huv, hub] with τ h1 h2 h3
    refine ⟨w τ, ⟨(w τ).2, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, intervalIntegral.integral_zero, add_zero] at h3
    have : ‖w τ‖ ^ 2 ≤ E := by rw [h1, h2]; exact h3
    exact (le_abs_self _).trans (Real.abs_le_sqrt this)
  obtain ⟨y, ⟨-, hyB⟩, hyw⟩ := forall_mem_of_ae ht0 h'.continuousOn_incl
    (isClosed_inclusion_image_realSubmodule_closedBall hs1 _) hae t ⟨ht0.le, le_rfl⟩
  rw [inclusion_injective hs1 hyw, mem_closedBall_zero_iff] at hyB
  calc ‖w t‖ ^ 2 ≤ Real.sqrt E ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyB 2
    _ = E := Real.sq_sqrt hE0

/-- **Weak continuity** in `Hˢ`. -/
theorem IsSolutionOn.continuousOn_inner {hs : (n : ℝ) / 2 + 1 < s} {T : ℝ}
    {w : ℝ → 𝐇ᵣ[n, m] s} (h : IsSolutionOn a hs T w) (φ : 𝐇[n, m] s) :
    ContinuousOn (fun t => inner ℂ (w t : 𝐇[n, m] s) φ) (Icc 0 T) := by
  obtain ⟨R, hR⟩ := h.1
  have h1 : s ≤ s + 1 := by linarith
  -- against `P_N φ ∈ H^{s+1}`: a continuous functional of `incl (w t) ∈ H^{s−1}`
  have hc : ∀ N : ℕ, ContinuousOn (fun t => inner ℂ (w t : 𝐇[n, m] s)
      (inclusion _ h1 (projSmooth _ (N : ℝ) h1 φ))) (Icc 0 T) := fun N => by
    have hp : Continuous fun f : 𝐇[n, m] (s - 1) =>
        pair f (projSmooth _ (N : ℝ) h1 φ) := by
      unfold pair
      fun_prop
    refine (hp.comp_continuousOn h.continuousOn_incl).congr fun t _ => ?_
    exact (pair_inclusion_left _ _).symm
  refine TendstoUniformlyOn.continuousOn (p := atTop) ?_ (Eventually.of_forall hc).frequently
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hδ : 0 < ε / (|R| + 1) := by positivity
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_incl_projSmooth h1 φ) _ hδ] with N hN t ht
  rw [dist_eq_norm, ← inner_sub_right]
  calc ‖inner ℂ (w t : 𝐇[n, m] s) (φ - inclusion _ h1 (projSmooth _ (N : ℝ) h1 φ))‖
      ≤ ‖(w t : 𝐇[n, m] s)‖ * ‖φ - inclusion _ h1 (projSmooth _ (N : ℝ) h1 φ)‖ :=
        norm_inner_le_norm _ _
    _ < (|R| + 1) * (ε / (|R| + 1)) := by
        rw [← dist_eq_norm, dist_comm]
        exact mul_lt_mul' ((hR t ht).trans ((le_abs_self R).trans (le_add_of_nonneg_right
          zero_le_one))) hN dist_nonneg (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- The energy inequality around any `t₀ ∈ [0, T]`: forward by restarting at `t₀`, backward by
time reversal. -/
private theorem IsSolutionOn.norm_sq_le_exp_abs {hs : (n : ℝ) / 2 + 1 < s} {T R : ℝ}
    {w : ℝ → 𝐇ᵣ[n, m] s} (h : IsSolutionOn a hs T w) (hR : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ R) :
    ∃ K : ℝ, ∀ t₀ ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖w t‖ ^ 2 ≤ Real.exp (K * |t - t₀|) * ‖w t₀‖ ^ 2 := by
  refine ⟨max (2 * (quasiEnergyConst a hs * R) + 1) (2 * (quasiEnergyConst a.neg hs * R) + 1),
    fun t₀ ht₀ t ht => ?_⟩
  have hw0 : 0 ≤ ‖w t₀‖ ^ 2 := by positivity
  rcases le_total t₀ t with htt | htt
  · have hb := (h.shift ht₀).norm_sq_le (R := R)
      (fun τ hτ => hR _ ⟨by linarith [hτ.1, ht₀.1], by linarith [hτ.2]⟩) (t - t₀)
      ⟨by linarith, by linarith [ht.2]⟩
    simp only [add_sub_cancel, add_zero] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hw0)
    rw [abs_of_nonneg (sub_nonneg.2 htt)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 htt)
  · have hb := (h.reverse ht₀).norm_sq_le (R := R)
      (fun τ hτ => hR _ ⟨by linarith [hτ.2], by linarith [hτ.1, ht₀.2]⟩) (t₀ - t)
      ⟨by linarith, by linarith [ht.1]⟩
    simp only [sub_sub_cancel, sub_zero] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hw0)
    rw [abs_of_nonpos (sub_nonpos.2 htt), neg_sub]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.2 htt)

/-- **Continuity in `Hˢ`.** -/
theorem IsSolutionOn.continuousOn {hs : (n : ℝ) / 2 + 1 < s} {T : ℝ}
    {w : ℝ → 𝐇ᵣ[n, m] s} (h : IsSolutionOn a hs T w) : ContinuousOn w (Icc 0 T) := by
  obtain ⟨R, hR⟩ := h.1
  obtain ⟨K, hK⟩ := h.norm_sq_le_exp_abs hR
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 fun t₀ ht₀ => ?_
  set x₀ : 𝐇[n, m] s := (w t₀ : 𝐇[n, m] s) with hx₀
  -- `‖w(t) − w(t₀)‖² ≤ U(t) → U(t₀) = 0`
  set U : ℝ → ℝ := fun t => (Real.exp (K * |t - t₀|) + 1) * ‖x₀‖ ^ 2
    - 2 * RCLike.re (inner ℂ (w t : 𝐇[n, m] s) x₀) with hU_def
  have hU : ContinuousWithinAt U (Icc 0 T) t₀ := by
    have h1 := (RCLike.continuous_re.continuousAt).comp_continuousWithinAt
      ((h.continuousOn_inner x₀) t₀ ht₀)
    refine ContinuousWithinAt.sub ?_ (h1.const_smul (2 : ℝ))
    exact (by fun_prop : Continuous fun t =>
      (Real.exp (K * |t - t₀|) + 1) * ‖x₀‖ ^ 2).continuousWithinAt
  have hU0 : U t₀ = 0 := by
    simp only [hU_def, sub_self, abs_zero, mul_zero, Real.exp_zero]
    rw [← hx₀, inner_self_eq_norm_sq]
    ring
  have hsq : Tendsto (fun t => ‖(w t : 𝐇[n, m] s) - x₀‖ ^ 2) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hU0 ▸ hU.tendsto)
      (Eventually.of_forall fun t => by positivity) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hb : ‖(w t : 𝐇[n, m] s)‖ ^ 2 ≤ Real.exp (K * |t - t₀|) * ‖x₀‖ ^ 2 :=
      hK t₀ ht₀ t ht
    rw [norm_sub_sq (𝕜 := ℂ)]
    simp only [hU_def]
    linarith
  have hn : Tendsto (fun t => ‖(w t : 𝐇[n, m] s) - x₀‖) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
  exact tendsto_iff_norm_sub_tendsto_zero.2 hn

/-- `w ∈ C¹([0, T]; H^{s−1})` with `∂ₜw = −Σₖ Aₖ(w)∂ₖw`. -/
theorem IsSolutionOn.hasDerivWithinAt {hs : (n : ℝ) / 2 + 1 < s} {T : ℝ}
    {w : ℝ → 𝐇ᵣ[n, m] s} (h : IsSolutionOn a hs T w) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ => inclusion _ (s' := s - 1) (by linarith) (w τ : 𝐇[n, m] s))
      (-drift a hs (w t) (w t)) (Icc 0 T) t := by
  have hg : ContinuousOn (fun τ => drift a hs (w τ) (w τ)) (Icc 0 T) :=
    (continuous_drift_self a hs).comp_continuousOn h.continuousOn
  haveI : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T) (t := Icc 0 T)
    ((hg.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)
  have := (hasDerivWithinAt_const t (Icc 0 T)
    (inclusion _ (s' := s - 1) (by linarith) (w 0 : 𝐇[n, m] s))).sub hd
  rw [zero_sub] at this
  exact this.congr_of_mem (fun τ hτ => h.2.2 τ hτ) ht

end HyperbolicEquations.Quasilinear

end
