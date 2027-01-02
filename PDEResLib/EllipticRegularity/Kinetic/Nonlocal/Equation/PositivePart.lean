import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Equation.ChainRule
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Moser.Composition

/-!
# Positive parts of subsolutions with jumps

The positive part is the uniform limit of smooth convex functions `βₙ`. For each of them the chain
rule and the convexity of the jump form show that `βₙ(f)` is a subsolution. The form is continuous
in the first argument for functions that converge uniformly and locally in the energy norm.

## Main results

* `exists_abs_jumpForm_le`: a bound of the form by the local energy and the supremum of the first
  argument.
* `tendsto_jumpForm_comp`: continuity of the form in the first argument.
* `IsJumpSub.comp`: convex increasing functions of subsolutions are subsolutions.
* `IsJumpSub.posPart`: positive parts of subsolutions are subsolutions.
-/

open MeasureTheory Set Filter Topology Metric Function PDEResLib
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s lam Lam R : ℝ} {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ}
  {U : Set (Phase d)} {f g h φ : Phase d → ℝ}

/-- The primitive of an increasing function that is zero at the origin and equal to one at `a` is
close to the positive part. -/
private theorem abs_sub_max_le {β σ : ℝ → ℝ} (hd : ∀ r, HasDerivAt β (σ r) r) (hm : Monotone σ)
    (hσ : ∀ r, 0 ≤ σ r ∧ σ r ≤ 1) (hβ0 : β 0 = 0) (h0 : σ 0 = 0) {a : ℝ} (ha : 0 ≤ a)
    (h1 : σ a = 1) (r : ℝ) : |β r - max r 0| ≤ a := by
  have tangent := Parabolic.add_mul_sub_le_of_monotone hd hm
  have h2 (r) : 0 ≤ β r := by simpa [hβ0, h0] using tangent 0 r
  have h3 := tangent a r
  rw [h1] at h3
  have h4 : σ r * r ≤ max r 0 := (mul_le_mul_of_nonneg_left (le_max_left r 0) (hσ r).1).trans
    (mul_le_of_le_one_left (le_max_right _ _) (hσ r).2)
  have h5 : max r 0 ≤ β r + a := max_le (by linarith [h2 a]) (by linarith [h2 r])
  exact abs_le.2 ⟨by linarith, by linarith [tangent r 0]⟩

/-- Smooth convex functions that are close to the positive part. -/
private theorem exists_contDiff_abs_sub_posPart_le {a : ℝ} (ha : 0 < a) : ∃ β : ℝ → ℝ,
    ContDiff ℝ ∞ β ∧ ConvexOn ℝ univ β ∧ (∀ r, 0 ≤ deriv β r ∧ deriv β r ≤ 1) ∧ β 0 = 0 ∧
    (∀ r, |β r - max r 0| ≤ a) ∧ (∀ r ≤ 0, deriv β r = 0) ∧ ∀ r, a ≤ r → deriv β r = 1 := by
  let σ (t : ℝ) := Real.smoothTransition (t / a)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hσ1 (r) : 0 ≤ σ r ∧ σ r ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h0 (t) (ht : t ≤ 0) : σ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht ha.le)
  have h1 (t) (ht : a ≤ t) : σ t = 1 := Real.smoothTransition.one_of_one_le ((one_le_div ha).2 ht)
  have hm : Monotone σ := fun _ _ h ↦ Real.smoothTransition.monotone (by gcongr)
  have hd (r) : HasDerivAt (fun r ↦ ∫ t in (0 : ℝ)..r, σ t) (σ r) r :=
    (hσ.continuous.integral_hasStrictDerivAt 0 r).hasDerivAt
  have e : deriv (fun r ↦ ∫ t in (0 : ℝ)..r, σ t) = σ := funext fun r ↦ (hd r).deriv
  have hD : Differentiable ℝ fun r ↦ ∫ t in (0 : ℝ)..r, σ t := fun r ↦ (hd r).differentiableAt
  refine ⟨_, contDiff_infty_iff_deriv.2 ⟨hD, e.symm ▸ hσ⟩, (e.symm ▸ hm).convexOn_univ_of_deriv hD,
    e.symm ▸ hσ1, intervalIntegral.integral_same, abs_sub_max_le hd hm hσ1
      intervalIntegral.integral_same (h0 0 le_rfl) ha.le (h1 a le_rfl), e.symm ▸ h0, e.symm ▸ h1⟩

/-- Smooth convex functions that converge uniformly to the positive part. -/
private theorem exists_seq_tendsto_posPart : ∃ β : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (β n)) ∧
    (∀ n, ConvexOn ℝ univ (β n)) ∧ (∀ n r, 0 ≤ deriv (β n) r ∧ deriv (β n) r ≤ 1) ∧
    (∀ n, β n 0 = 0) ∧ (∀ n r, |β n r - max r 0| ≤ 1 / ((n : ℝ) + 1)) ∧
    ∀ r, Tendsto (fun n ↦ deriv (β n) r) atTop (𝓝 (if 0 < r then 1 else 0)) := by
  choose β h1 h2 h3 h4 h5 h6 h7 using fun n : ℕ ↦
    exists_contDiff_abs_sub_posPart_le (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  refine ⟨β, h1, h2, h3, h4, h5, fun r ↦ ?_⟩
  split_ifs with hr
  · exact tendsto_const_nhds.congr' (((tendsto_one_div_add_atTop_nhds_zero_nat
      (𝕜 := ℝ)).eventually_le_const hr).mono fun n hn ↦ (h7 n r hn).symm)
  · simp [h6 _ r (not_lt.1 hr)]

/-- Integrals of bounded functions that vanish for short jumps. -/
theorem IsJumpKernel.abs_integral_mul_le (hK : IsJumpKernel s lam Lam R K) (hLam : 0 ≤ Lam)
    {z : Phase d} (hz : z ∈ velocityBall d R) {r ε : ℝ} (hr : 0 < r)
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : ∀ w, |G w| ≤ ε) (h0 : ∀ w, ‖w‖ < r → G w = 0) :
    |∫ w, G w * K z w| ≤ ε * (Lam * r ^ (-2 * s)) := by
  have h := hK.abs_longJumps_le hLam hz hr (f := fun y ↦ G (y.2.2 - z.2.2)) fun _ ↦ hG _
  rw [longJumps, setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
    simp [jump, h0 w (not_le.1 hw)]] at h
  simpa [jump] using h

/-- The form for a bounded function that vanishes near the support of the test function. -/
theorem IsJumpKernel.abs_jumpForm_le_of_eq_zero (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hU : IsOpen U) (hUR : U ⊆ velocityBall d R)
    (hg : HasLocalVelocityEnergy s U g) (hφ : IsTest U φ) {r ε : ℝ} (hr : 0 < r)
    (hrU : cthickening r (tsupport φ) ⊆ U) (h0 : ∀ z ∈ U, g z = 0) (hε : ∀ z, |g z| ≤ ε) :
    |jumpForm K g φ| ≤ ε * (Lam * r ^ (-2 * s)) * ∫ z, |φ z| := by
  have tφ := hφ.isEnergyTest hs hs1
  rw [jumpForm_eq_of_ae_eq_zero hs hs1 hLam hK hU hUR hg
    ((ae_restrict_mem hU.measurableSet).mono h0) tφ, abs_neg, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (tφ.integrable.abs.const_mul _) (.of_forall
    (norm_mul_le_of_support fun z hz ↦ hK.abs_integral_mul_le hLam
      (hUR (hφ.tsupport_subset (subset_tsupport φ hz))) hr (fun w ↦ hε _) fun w hw ↦ h0 _ <|
        hrU (mem_cthickening_of_dist_le _ z r _ (subset_tsupport φ hz)
          (by simpa [norm_jump] using hw.le))))

/-- **A bound of the form** by the local energy and the supremum of the first argument. -/
theorem exists_abs_jumpForm_le (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hU : IsOpen U) (hUR : U ⊆ velocityBall d R)
    (hφ : IsTest U φ) : ∃ (C : ℝ) (χ : Phase d → ℝ), IsTest U χ ∧
      ∀ (g : Phase d → ℝ) (ε : ℝ), HasLocalVelocityEnergy s U g → (∀ z, |g z| ≤ ε) →
      |jumpForm K g φ| ≤ C * ((velocityNorm s fun z ↦ χ z * g z).toReal + ε) := by
  obtain ⟨χ, hχ, A, h⟩ := exists_abs_jumpForm_le_mul hs hs1 hLam hK hU hUR hφ.hasCompactSupport
    hφ.tsupport_subset
  refine ⟨(Lam + |A|) * (velocityNorm s φ).toReal, χ, hχ, fun g ε hg hε ↦
    (h g hg ε (.of_forall hε) φ ⟨(hφ.isEnergyTest hs hs1).1, hφ.2, subset_rfl⟩).trans ?_⟩
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0)
  rw [mul_right_comm]
  gcongr
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self A) hε0, mul_nonneg hLam hε0, mul_nonneg
    (abs_nonneg A) (ENNReal.toReal_nonneg (a := velocityNorm s fun z ↦ χ z * g z))]

/-- The set where a measurable function is positive. -/
theorem nullMeasurableSet_pos {g : Phase d → ℝ} (hg : AEStronglyMeasurable g volume) :
    NullMeasurableSet {z | 0 < g z} volume :=
  nullMeasurableSet_lt aemeasurable_const hg.aemeasurable

/-- Convergence of real sequences with a bound of the error. -/
private theorem tendsto_of_abs_sub_le {a ε : ℕ → ℝ} {b : ℝ} (h : ∀ n, |a n - b| ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) : Tendsto a atTop (𝓝 b) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) h hε)

/-- Functions with derivative between zero and one are Lipschitz. -/
private theorem lipschitzWith_of_deriv_mem {β : ℝ → ℝ} (hβ : Differentiable ℝ β)
    (hβ1 : ∀ r, 0 ≤ deriv β r ∧ deriv β r ≤ 1) : LipschitzWith 1 β :=
  lipschitzWith_of_nnNorm_deriv_le hβ fun r ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (hβ1 r).1]
    exact (hβ1 r).2

/-- **Convex increasing functions of subsolutions are subsolutions.** -/
theorem IsJumpSub.comp (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hU : IsOpen U) (hUR : U ⊆ velocityBall d R)
    (hf : IsJumpSub s K U f h) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβc : ConvexOn ℝ univ β)
    (hβ1 : ∀ r, 0 ≤ deriv β r ∧ deriv β r ≤ 1) :
    IsJumpSub s K U (fun z ↦ β (f z)) fun z ↦ deriv β (f z) * h z := by
  have hL := lipschitzWith_of_deriv_mem (hβ.differentiable (by simp)) hβ1
  refine ⟨hf.energy.comp hs hs1 hU hL, fun k hk hkc ↦ (hf.memLp_source k hk hkc).of_le
    (((contDiff_infty_iff_deriv.1 hβ).2.continuous.comp_aestronglyMeasurable
      hf.energy.aestronglyMeasurable.restrict).mul (hf.memLp_source k hk hkc).aestronglyMeasurable)
    (.of_forall fun z ↦ ?_), fun φ hφ h0 ↦ ?_⟩
  · rw [norm_mul, Real.norm_of_nonneg (hβ1 _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hβ1 _).2
  · have h1 := hf.integral_comp_add_jumpForm_le hs hs1 hLam hK hU hUR hβ isClosed_univ convex_univ
      (.of_forall fun _ ↦ mem_univ _) (fun r _ ↦ (hβ1 r).1) hφ h0
    have h2 := jumpForm_comp_le hs hs1 hLam hK hU hUR hf.energy hβ hβc hφ h0
    have e (z) : deriv β (f z) * h z * φ z = h z * (deriv β (f z) * φ z) := by ring
    simp only [e]
    linarith

/-- The norm of the zero function. -/
@[simp]
theorem velocityNorm_zero : velocityNorm s (0 : Phase d → ℝ) = 0 := by
  simpa using velocityNorm_const_smul (s := s) 0 (0 : Phase d → ℝ)

/-- Uniform limits of Lipschitz functions converge in the local energy norm. -/
private theorem tendsto_velocityNorm_mul_comp (hs : 0 < s) (hs1 : s < 1) (hU : IsOpen U)
    (hf : HasLocalVelocityEnergy s U f) {β : ℕ → ℝ → ℝ} {b : ℝ → ℝ}
    (hβ : ∀ n, LipschitzWith 1 (β n)) (h0 : ∀ n, β n 0 = 0)
    (hβb : ∀ r, Tendsto (fun n ↦ β n r) atTop (𝓝 (b r))) (hφ : IsTest U φ) :
    Tendsto (fun n ↦ velocityNorm s fun z ↦ φ z * (β n (f z) - b (f z))) atTop (𝓝 0) := by
  obtain ⟨L, η, -, hφL, -, hη, -, hηL⟩ :=
    exists_isTest_eq_one hφ.hasCompactSupport hU hφ.tsupport_subset
  have hF := hf.velocityNorm_mul_ne_top η hη
  refine (hφ.tendsto_velocityNorm_mul hs hs1 (tendsto_velocityNorm_comp hβ h0 hβb hF (fun _ ↦ hF)
    (by simp))).congr fun n ↦ congrArg (velocityNorm s) (funext fun z ↦ ?_)
  by_cases hz : z ∈ tsupport φ
  · simp [hηL z (interior_subset (hφL hz))]
  · simp [image_eq_zero_of_notMem_tsupport hz]

/-- Uniform limits with convergent local energy can be taken in the first argument of the form. -/
theorem tendsto_jumpForm_comp (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hU : IsOpen U) (hUR : U ⊆ velocityBall d R)
    (hf : HasLocalVelocityEnergy s U f) {β : ℕ → ℝ → ℝ} {b : ℝ → ℝ} {ε : ℕ → ℝ}
    (hβ : ∀ n, LipschitzWith 1 (β n)) (hb : LipschitzWith 1 b) (h0 : ∀ n, β n 0 = 0)
    (hβb : ∀ n r, |β n r - b r| ≤ ε n) (hε : Tendsto ε atTop (𝓝 0)) (hφ : IsTest U φ) :
    Tendsto (fun n ↦ jumpForm K (fun z ↦ β n (f z)) φ) atTop (𝓝 (jumpForm K (fun z ↦ b (f z)) φ))
      := by
  obtain ⟨C, χ, hχ, hC⟩ := exists_abs_jumpForm_le hs hs1 hLam hK hU hUR hφ
  have eb := hf.comp hs hs1 hU hb
  have en (n) := hf.comp hs hs1 hU (hβ n)
  have tφ := hφ.isEnergyTest hs hs1
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_velocityNorm_mul_comp hs
    hs1 hU hf hβ h0 (fun r ↦ tendsto_of_abs_sub_le (hβb · r) hε) hχ)
  refine tendsto_of_abs_sub_le (fun n ↦ ?_) (by simpa using (h1.add hε).const_mul C)
  have h2 := hC _ (ε n) ((en n).add (eb.const_smul (-1))) fun z ↦ by
    simpa [sub_eq_add_neg] using hβb n (f z)
  rw [jumpForm_add_left hs hs1 hLam hK hU hUR (en n) (eb.const_smul _) tφ,
    jumpForm_const_smul_left hs hs1 hLam hK hU hUR eb _ tφ, neg_one_mul, ← sub_eq_add_neg] at h2
  simpa [sub_eq_add_neg] using h2

/-- Dominated convergence for products with a fixed function. -/
private theorem tendsto_integral_mul_of_abs_le {a : ℕ → Phase d → ℝ} {a₀ b ψ : Phase d → ℝ}
    (ha : ∀ n, AEStronglyMeasurable (fun z ↦ a n z * ψ z) volume)
    (hb : Integrable fun z ↦ b z * ψ z) (hab : ∀ n z, |a n z| ≤ |b z|)
    (h : ∀ z, Tendsto (fun n ↦ a n z) atTop (𝓝 (a₀ z))) :
    Tendsto (fun n ↦ ∫ z, a n z * ψ z) atTop (𝓝 (∫ z, a₀ z * ψ z)) :=
  tendsto_integral_of_dominated_convergence _ ha hb.norm
    (fun n ↦ .of_forall fun z ↦ by
      rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_right (hab n z) (norm_nonneg _))
    (.of_forall fun z ↦ (h z).mul_const _)

/-- Positive parts of subsolutions are subsolutions. -/
theorem IsJumpSub.posPart (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hU : IsOpen U) (hUR : U ⊆ velocityBall d R)
    (hf : IsJumpSub s K U f h) :
    IsJumpSub s K U (fun z ↦ max (f z) 0) ({z | 0 < f z}.indicator h) := by
  obtain ⟨β, h1, h2, h3, h4, h5, h6⟩ := exists_seq_tendsto_posPart
  have hε := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hL (n) := lipschitzWith_of_deriv_mem ((h1 n).differentiable (by simp)) (h3 n)
  have hb : LipschitzWith 1 fun r : ℝ ↦ max r 0 := LipschitzWith.id.max_const 0
  have mf := hf.energy.aestronglyMeasurable
  have hβ (n) := hf.comp hs hs1 hLam hK hU hUR (h1 n) (h2 n) (h3 n)
  refine ⟨hf.energy.comp hs hs1 hU hb, fun k hk hkc ↦ .indicator
    ((nullMeasurableSet_pos mf).mono Measure.restrict_le_self) (hf.memLp_source k hk hkc),
    fun φ hφ h0 ↦ ?_⟩
  have cT := continuous_transport hφ.contDiff
  have l1 := tendsto_integral_mul_of_abs_le
    (fun n ↦ ((h1 n).continuous.comp_aestronglyMeasurable mf).mul cT.aestronglyMeasurable)
    (integrable_mul_of_support hφ.hasCompactSupport (hf.energy.memLp hφ.hasCompactSupport) cT
      fun _ ↦ transport_of_notMem_tsupport)
    (fun n z ↦ by simpa [h4 n] using (hL n).dist_le_mul (f z) 0)
    fun z ↦ tendsto_of_abs_sub_le (h5 · (f z)) hε
  have l2 := tendsto_jumpForm_comp hs hs1 hLam hK hU hUR hf.energy hL hb h4 h5 hε hφ
  have l3 := tendsto_integral_mul_of_abs_le (a₀ := {z | 0 < f z}.indicator h)
    (fun n ↦ ((hβ n).integrable_source_mul hφ).aestronglyMeasurable)
    (hf.integrable_source_mul hφ) (fun n z ↦ ?_) fun z ↦ ?_
  · exact le_of_tendsto_of_tendsto' (l1.neg.add l2) l3 fun n ↦ (hβ n).le φ hφ h0
  · rw [abs_mul, abs_of_nonneg (h3 n _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (h3 n _).2
  · simpa [indicator_apply, ite_mul] using (h6 (f z)).mul_const (h z)

end EllipticRegularity.Kinetic.Nonlocal
