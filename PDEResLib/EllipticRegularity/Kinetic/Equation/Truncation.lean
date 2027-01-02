import PDEResLib.EllipticRegularity.Kinetic.Equation.ChainRule
import PDEResLib.EllipticRegularity.Kinetic.Equation.EllipticSubsolutions
import PDEResLib.Toolkit.Calculus.Cutoffs.ConcentricBallCutoff

/-!
# Truncations of kinetic subsolutions

The positive part `(f - k)₊` is the limit of `Φₙ(f)` for the convex functions `Φₙ` that vanish below
`k` and have the derivatives `σ((n + 1) (s - k))`, where `σ` is the smooth transition. The chain
rule applies to `Φₙ(f)`, and the term with `Φₙ''` has a sign.

## Main results

* `IsKineticSub.posPart_sub_const`, `IsEllipticSub.posPart_sub_const`: the positive part of `f - k`
  is a subsolution.
* `IsEllipticFlux.smul`: multiples of elliptic fluxes by a scalar function are elliptic.
-/

open MeasureTheory Set Filter Topology Metric PDEResLib
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- The primitive of a `C¹` function is `C²`. -/
theorem contDiff_two_integral {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) (a : ℝ) :
    deriv (fun s ↦ ∫ t in a..s, p t) = p ∧ ContDiff ℝ 2 fun s ↦ ∫ t in a..s, p t := by
  have h (s : ℝ) := hp.continuous.integral_hasStrictDerivAt a s
  have h' : deriv (fun s ↦ ∫ t in a..s, p t) = p := funext fun s ↦ (h s).hasDerivAt.deriv
  exact ⟨h', (contDiff_succ_iff_deriv (n := 1)).2
    ⟨fun s ↦ (h s).hasDerivAt.differentiableAt, by simp, by rwa [h']⟩⟩

/-- The smooth transitions of width `1 / (n + 1)` converge to the indicator of `(k, ∞)`. -/
private theorem tendsto_smoothTransition_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k s : ℝ) (v : V) : Tendsto (fun n : ℕ ↦ Real.smoothTransition ((n + 1) * (s - k)) • v) atTop
      (𝓝 (if k < s then v else 0)) := by
  refine tendsto_const_nhds.congr' ?_
  split_ifs with h
  · have t := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    filter_upwards [(t.atTop_mul_const (sub_pos.2 h)).eventually_ge_atTop 1] with n hn
    rw [Real.smoothTransition.one_of_one_le hn, one_smul]
  · refine .of_forall fun n ↦ ?_
    have hn : ((n : ℝ) + 1) * (s - k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    simp only [Real.smoothTransition.zero_of_nonpos hn, zero_smul]

/-- The smooth transition is bounded by one. -/
private theorem abs_smoothTransition_le (x : ℝ) : |Real.smoothTransition x| ≤ 1 :=
  abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg x], Real.smoothTransition.le_one x⟩

/-- The primitives of the smooth transitions converge to the positive part. -/
private theorem tendsto_integral_smoothTransition (k s : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t in k..s, Real.smoothTransition ((n + 1) * (t - k))) atTop
      (𝓝 (max (s - k) 0)) := by
  have h : ∫ t in k..s, (if k < t then 1 else 0 : ℝ) = max (s - k) 0 := by
    rcases le_total k s with hs | hs
    · rw [max_eq_left (sub_nonneg.2 hs), intervalIntegral.integral_congr_ae (g := fun _ ↦ 1)
        (.of_forall fun t ht ↦ ite_eq_left (uIoc_of_le hs ▸ ht).1)]
      simp
    · rw [max_eq_right (sub_nonpos.2 hs), intervalIntegral.integral_congr (g := fun _ ↦ 0)
        fun t ht ↦ ite_eq_right (uIcc_of_ge hs ▸ ht).2.not_gt]
      simp
  rw [← h]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    (.of_forall fun n ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun n ↦ .of_forall fun t _ ↦ abs_smoothTransition_le _) (by simp)
    (.of_forall fun t _ ↦ ?_)
  simpa using tendsto_smoothTransition_smul k t (1 : ℝ)

/-- The approximations of the truncation are subsolutions. -/
private theorem IsKineticSub.comp_integral_smoothTransition {U : Set (Phase d)} {f g : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsKineticSub U f H S g) (hU : IsOpen U)
    (hS : ∀ᵐ z ∂volume.restrict U, 0 ≤ inner ℝ (S z) (H z)) (k : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    IsKineticSub U (fun z ↦ ∫ t in k..f z, Real.smoothTransition (m * (t - k)))
      (fun z ↦ Real.smoothTransition (m * (f z - k)) • H z)
      (fun z ↦ Real.smoothTransition (m * (f z - k)) • S z)
      (fun z ↦ Real.smoothTransition (m * (f z - k)) • g z) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_smoothTransition
  have hσ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hp : ContDiff ℝ 1 fun t ↦ Real.smoothTransition (m * (t - k)) := hσ.comp (by fun_prop)
  obtain ⟨e, hΦ⟩ := contDiff_two_integral hp k
  have e' (s : ℝ) : deriv (fun t ↦ Real.smoothTransition (m * (t - k))) s =
      deriv Real.smoothTransition (m * (s - k)) * m := by
    simpa [Function.comp_def] using ((hσ.differentiable one_ne_zero _).hasDerivAt.comp s
      (((hasDerivAt_id s).sub_const k).const_mul m)).deriv
  have hc := h.comp hU isClosed_univ convex_univ (.of_forall fun _ ↦ mem_univ _) hΦ
    (B := 1 + M * m) (fun s ↦ ?_) (fun s ↦ ?_) fun s _ ↦ ?_
  · simp only [e, e'] at hc
    refine hc.mono_source (fun K hK hKc ↦ ?_) (hS.mono fun z hz ↦ ?_)
    · exact (h.integrableOn K hK hKc).bdd_mul (hp.continuous.comp_aestronglyMeasurable
        (h.memLp K hK hKc).aestronglyMeasurable) (.of_forall fun z ↦ abs_smoothTransition_le _)
    · exact sub_le_self _ (mul_nonneg
        (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg hm) hz)
  · rw [e]
    exact (abs_smoothTransition_le _).trans (le_add_of_nonneg_right (by positivity))
  · rw [e, e', abs_mul, abs_of_nonneg hm]
    exact (mul_le_mul_of_nonneg_right (hM _) hm).trans (by linarith)
  · rw [e]
    exact Real.smoothTransition.nonneg _

/-- **Truncation.** The positive part of `f - k` is a subsolution. -/
theorem IsKineticSub.posPart_sub_const {U : Set (Phase d)} {f g : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsKineticSub U f H S g) (hU : IsOpen U)
    (hS : ∀ᵐ z ∂volume.restrict U, 0 ≤ inner ℝ (S z) (H z)) (k : ℝ) :
    IsKineticSub U (fun z ↦ max (f z - k) 0) ({z | k < f z}.indicator H)
      ({z | k < f z}.indicator S) ({z | k < f z}.indicator g) := by
  have key {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} (hp : p ≠ ⊤)
      {a : Phase d → V} {K : Set (Phase d)} (hK : K ⊆ U) (hKc : IsCompact K)
      (ha : MemLp a p (volume.restrict K)) :=
    memLp_and_tendsto_eLpNorm_smul_sub (a₀ := {z | k < f z}.indicator a) hp
      (fun n : ℕ ↦ (show Continuous fun s ↦ Real.smoothTransition ((n + 1) * (s - k)) by
        fun_prop).comp_aestronglyMeasurable (h.memLp K hK hKc).aestronglyMeasurable)
      (fun _ _ ↦ abs_smoothTransition_le _) ha fun z ↦ by
        simpa [indicator_apply] using tendsto_smoothTransition_smul k (f z) (a z)
  have hk {K : Set (Phase d)} (hK : K ⊆ U) (hKc : IsCompact K) :
      MemLp (fun z ↦ f z - k) 2 (volume.restrict K) :=
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
    (h.memLp K hK hKc).sub (memLp_const k)
  have hg {K : Set (Phase d)} (hK : K ⊆ U) (hKc : IsCompact K) :=
    key ENNReal.one_ne_top hK hKc (memLp_one_iff_integrable.2 (h.integrableOn K hK hKc))
  have hc (n : ℕ) := h.comp_integral_smoothTransition hU hS k n.cast_add_one_pos.le
  refine .of_tendsto (fun K hK hKc ↦ (hk hK hKc).pos_part)
    (fun K hK hKc ↦ (key (by simp) hK hKc (h.memLp_grad K hK hKc)).1)
    (fun K hK hKc ↦ (key (by simp) hK hKc (h.memLp_flux K hK hKc)).1)
    (fun K hK hKc ↦ memLp_one_iff_integrable.1 (hg hK hKc).1) fun K hK hKc ↦
      ⟨U, _, _, _, _, hK, hc, ?_, (key (by simp) hK hKc (h.memLp_grad K hK hKc)).2,
        (key (by simp) hK hKc (h.memLp_flux K hK hKc)).2, (hg hK hKc).2⟩
  refine tendsto_eLpNorm_zero_of_dominated (by simp) (fun n ↦ ?_)
    ((hk hK hKc).norm.add (hk hK hKc).norm) (fun n ↦ .of_forall fun z ↦ ?_) (.of_forall fun z ↦ ?_)
  · exact ((hc n).memLp K hK hKc).aestronglyMeasurable.sub
      (hk hK hKc).pos_part.aestronglyMeasurable
  · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦
        abs_smoothTransition_le _).trans_eq (one_mul _)
    · have hm := abs_max_sub_max_le_abs (f z - k) 0 0
      rwa [max_self, sub_zero, sub_zero] at hm
  · simpa using (tendsto_integral_smoothTransition k (f z)).sub_const (max (f z - k) 0)

/-- Multiples of elliptic fluxes by a scalar function are elliptic. -/
theorem IsEllipticFlux.smul {U : Set (Phase d)} {lam Lam : ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsEllipticFlux U lam Lam H S)
    (c : Phase d → ℝ) : IsEllipticFlux U lam Lam (fun z ↦ c z • H z) fun z ↦ c z • S z := by
  refine ⟨h.lower.mono fun z hz ↦ ?_, h.upper.mono fun z hz ↦ ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    linarith [mul_le_mul_of_nonneg_left hz (sq_nonneg (c z))]
  · rw [norm_smul, norm_smul]
    linarith [mul_le_mul_of_nonneg_left hz (norm_nonneg (c z))]

/-- Restrictions of elliptic fluxes to a set are elliptic. -/
theorem IsEllipticFlux.indicator {U : Set (Phase d)} {lam Lam : ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsEllipticFlux U lam Lam H S)
    (E : Set (Phase d)) : IsEllipticFlux U lam Lam (E.indicator H) (E.indicator S) := by
  have e (a : Phase d → EuclideanSpace ℝ (Fin d)) :
      E.indicator a = fun z ↦ E.indicator (fun _ ↦ (1 : ℝ)) z • a z := by
    ext1 z
    by_cases hz : z ∈ E <;> simp [hz]
  rw [e H, e S]
  exact h.smul _

/-- The pairing of an elliptic flux with the gradient is nonnegative. -/
theorem IsEllipticFlux.inner_nonneg {U : Set (Phase d)} {lam Lam : ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsEllipticFlux U lam Lam H S)
    (hlam : 0 ≤ lam) : ∀ᵐ z ∂volume.restrict U, 0 ≤ inner ℝ (S z) (H z) :=
  h.lower.mono fun _ hz ↦ (by positivity : (0 : ℝ) ≤ _).trans hz

/-- **Truncation** of subsolutions with an elliptic flux. -/
theorem IsEllipticSub.posPart_sub_const {U : Set (Phase d)} {lam Lam : ℝ} {f G : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsEllipticSub U lam Lam f H S G)
    (hU : IsOpen U) (hlam : 0 ≤ lam) (k : ℝ) :
    IsEllipticSub U lam Lam (fun z ↦ max (f z - k) 0) ({z | k < f z}.indicator H)
      ({z | k < f z}.indicator S) ({z | k < f z}.indicator G) := by
  refine ⟨?_, h.flux.indicator _⟩
  convert h.sub.posPart_sub_const hU (h.flux.inner_nonneg hlam) k using 2 with z
  by_cases hz : k < f z <;> simp [hz]

end EllipticRegularity.Kinetic
