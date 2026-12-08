import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.ForwardSolution
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.Viscosity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedMacroProjection

/-! # Exponentially weighted solutions of the framework problem in (E1) -/

open MeasureTheory PDEResLib Set Filter
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- `Real.exp (rate * t) * Real.exp (-rate * t)` equals one. -/
private theorem exp_time_mul_exp_neg (rate t : ℝ) :
    Real.exp (rate * t) * Real.exp (-rate * t) = 1 := by
  rw [← Real.exp_add, show rate * t + -rate * t = 0 by ring, Real.exp_zero]

section

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

open TimeDependent

omit [CompleteSpace V] in
/-- If `h ∈ backwardTests V T`, then `(fun t : ℝ => Real.exp (-rate * t) • h t)` belongs to
`backwardTests V T`. -/
private theorem attenuated_test_mem {T rate : ℝ} {h : ℝ → V}
    (htest : h ∈ backwardTests V T) :
    (fun t : ℝ => Real.exp (-rate * t) • h t) ∈ backwardTests V T := by
  refine ⟨?_, fun t ht => ?_⟩
  · exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).smul htest.1
  · change Real.exp (-rate * t) • h t = 0
    rw [htest.2 t ht, smul_zero]

omit [CompleteSpace V] in
/-- If `h ∈ backwardTests V T`, then the derivative of `(fun r : ℝ => Real.exp (-rate * r) • h r)`
at `t` equals `(-rate * Real.exp (-rate * t)) • h t + Real.exp (-rate * t) • deriv h t`. -/
private theorem deriv_attenuated_test {T rate : ℝ} {h : ℝ → V}
    (htest : h ∈ backwardTests V T) (t : ℝ) :
    deriv (fun r : ℝ => Real.exp (-rate * r) • h r) t =
      (-rate * Real.exp (-rate * t)) • h t + Real.exp (-rate * t) • deriv h t := by
  have hr : HasDerivAt (fun r : ℝ => Real.exp (-rate * r))
      (-rate * Real.exp (-rate * t)) t := by
    simpa only [id_eq, mul_one, mul_comm] using
      (((hasDerivAt_id t).const_mul (-rate)).exp)
  have ht : HasDerivAt h (deriv h t) t :=
    (differentiable_of_mem_backwardTests htest).differentiableAt.hasDerivAt
  have hd := (hr.smul ht).deriv
  exact hd.trans (add_comm _ _)

set_option maxHeartbeats 700000 in
/-- Remove the exponential conjugation from the weak equation.
The positive mass term restores the collision form of the original equation. -/
theorem forward_weakEquation_of_exponential_solution (P : LinearEvolutionData V W H)
    {u₀ : H} {F : ℝ → StrongDual ℝ W} {u : ℝ → W} {rate : ℝ}
    (hu : P.IsWeakSolution u₀ (fun t => Real.exp (rate * t) • F t) u) :
    let p (t : ℝ) := Real.exp (-rate * t) • u t
    ∀ h ∈ backwardTests V P.T,
      (∫ t in Ioo 0 P.T,
        P.adjointDual h t (p t) + rate * ⟪P.incWH (p t), P.ι (h t)⟫_ℝ) =
        P.dataFunctional u₀ F h := by
  intro p h ht
  let q (t : ℝ) := Real.exp (-rate * t)
  let v (t : ℝ) := q t • h t
  have hv : v ∈ backwardTests V P.T := attenuated_test_mem ht
  have he := hu v hv
  have hi (t : ℝ) : P.adjointDual h t (p t) + rate * ⟪P.incWH (p t), P.ι (h t)⟫_ℝ =
      -⟪P.incWH (u t), P.ι (deriv v t)⟫_ℝ - P.skewForm (v t) (P.incWH (u t)) +
        P.gardingForm t (u t) (v t) := by
    have hd : deriv v t = (-rate * q t) • h t + q t • deriv h t :=
      deriv_attenuated_test ht t
    rw [P.adjointDual_apply, hd]
    change _ = -⟪P.incWH (u t), P.ι ((-rate * q t) • h t + q t • deriv h t)⟫_ℝ -
      P.skewForm (q t • h t) (P.incWH (u t)) + P.gardingForm t (u t) (q t • h t)
    dsimp only [p]
    change -⟪P.incWH (q t • u t), P.ι (deriv h t)⟫_ℝ -
      P.skewForm (h t) (P.incWH (q t • u t)) + P.gardingForm t (q t • u t) (h t) +
      rate * ⟪P.incWH (q t • u t), P.ι (h t)⟫_ℝ = _
    simp only [map_add, map_smul, smul_apply, smul_eq_mul, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hd : P.dataFunctional u₀ (fun t => Real.exp (rate * t) • F t) v =
      P.dataFunctional u₀ F h := by
    have hz : v 0 = h 0 := by simp [v, q]
    unfold LinearEvolutionData.dataFunctional
    rw [hz]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun t => by
      change (Real.exp (rate * t) • F t) (P.incVW (q t • h t)) = _
      simp only [map_smul, smul_apply, smul_eq_mul]
      have hprod : q t * Real.exp (rate * t) = 1 :=
        (mul_comm _ _).trans (exp_time_mul_exp_neg rate t)
      rw [← mul_assoc, hprod, one_mul]
  exact (integral_congr_ae (ae_of_all _ hi)).trans (he.trans hd)

set_option maxHeartbeats 700000 in
/-- Insert the time weight into the physical weak equation for (E1). -/
theorem forward_exponential_solution_of_weakEquation (P : LinearEvolutionData V W H)
    {u₀ : H} {F : ℝ → StrongDual ℝ W} {p : ℝ → W} {rate : ℝ}
    (hp : ∀ h ∈ backwardTests V P.T,
      (∫ t in Ioo 0 P.T,
        P.adjointDual h t (p t) + rate * ⟪P.incWH (p t), P.ι (h t)⟫_ℝ) =
        P.dataFunctional u₀ F h) :
    P.IsWeakSolution u₀ (fun t => Real.exp (rate * t) • F t)
      (fun t => Real.exp (rate * t) • p t) := by
  intro h ht
  let q (t : ℝ) := Real.exp (rate * t)
  let v (t : ℝ) := q t • h t
  have hv : v ∈ backwardTests V P.T := by
    simpa only [v, q, neg_neg] using (attenuated_test_mem (rate := -rate) ht)
  have hi (t : ℝ) : P.adjointDual h t (q t • p t) =
      P.adjointDual v t (p t) + rate * ⟪P.incWH (p t), P.ι (v t)⟫_ℝ := by
    have hd : deriv v t = (rate * q t) • h t + q t • deriv h t := by
      simpa only [v, q, neg_neg] using (deriv_attenuated_test (rate := -rate) ht t)
    rw [P.adjointDual_apply, P.adjointDual_apply, hd]
    dsimp only [v]
    simp only [map_add, map_smul, smul_apply, smul_eq_mul, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have he := hp v hv
  have hf : P.dataFunctional u₀ F v = P.dataFunctional u₀ (fun t => q t • F t) h := by
    have hz : v 0 = h 0 := by simp [v, q]
    unfold LinearEvolutionData.dataFunctional
    rw [hz]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun t => by
      simp only [v, map_smul, smul_apply, smul_eq_mul]
  have hEq := (integral_congr_ae (ae_of_all _ hi)).trans (he.trans hf)
  simpa only [P.adjointDual_apply, q] using hEq

set_option maxHeartbeats 700000 in
/-- Obtain the polynomial solution and both bounds of (E1) from the
exponentially conjugated framework problem. -/
theorem exists_forward_solution_with_weighted_energy (P : LinearEvolutionData V W H)
    (u₀ : H) {F : ℝ → StrongDual ℝ W} (hF : MemLp F 2 P.μ) (rate : ℝ) :
    let E := P.energyBound u₀ (fun t => Real.exp (rate * t) • F t)
    ∃ p : ℝ → W, MemLp p 2 P.μ ∧
      (∀ h ∈ backwardTests V P.T,
        (∫ t in Ioo 0 P.T,
          P.adjointDual h t (p t) + rate * ⟪P.incWH (p t), P.ι (h t)⟫_ℝ) =
          P.dataFunctional u₀ F h) ∧
      (∀ᵐ t ∂P.μ, (Real.exp (rate * t) * ‖P.incWH (p t)‖) ^ 2 ≤ E) ∧
      P.gardingConst * (∫ t in Ioo 0 P.T, (Real.exp (rate * t) * ‖p t‖) ^ 2) ≤ E ∧
      P.IsWeakSolution u₀ (fun t => Real.exp (rate * t) • F t)
        (fun t => Real.exp (rate * t) • p t) := by
  intro E
  let S (t : ℝ) := Real.exp (rate * t) • F t
  have hS : MemLp S 2 P.μ := hF.smul (memLp_exp_time (rate := rate))
  obtain ⟨u, hu, hH, hW⟩ := P.exists_weak_solution u₀ hS
  let p (t : ℝ) := Real.exp (-rate * t) • u t
  have hp : MemLp p 2 P.μ := (Lp.memLp u).smul (memLp_exp_time (rate := -rate))
  have hnorm (t : ℝ) : Real.exp (rate * t) * ‖p t‖ = ‖u t‖ := by
    rw [show p t = Real.exp (-rate * t) • u t from rfl, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_assoc, exp_time_mul_exp_neg, one_mul]
  have hnormH (t : ℝ) : Real.exp (rate * t) * ‖P.incWH (p t)‖ = ‖P.incWH (u t)‖ := by
    rw [show p t = Real.exp (-rate * t) • u t from rfl, map_smul, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_assoc, exp_time_mul_exp_neg, one_mul]
  have heq : (fun t => Real.exp (rate * t) • p t) = (fun t => u t) := by
    funext t
    change Real.exp (rate * t) • (Real.exp (-rate * t) • u t) = u t
    rw [smul_smul, exp_time_mul_exp_neg, one_smul]
  refine ⟨p, hp, forward_weakEquation_of_exponential_solution P hu, ?_, ?_, heq.symm ▸ hu⟩
  · exact hH.mono fun t ht => (congrArg (· ^ 2) (hnormH t)).le.trans ht
  · have hi : (∫ t in Ioo 0 P.T, (Real.exp (rate * t) * ‖p t‖) ^ 2) =
        ∫ t in Ioo 0 P.T, ‖u t‖ ^ 2 :=
      integral_congr_ae (ae_of_all _ fun t => congrArg (· ^ 2) (hnorm t))
    exact (congrArg (P.gardingConst * ·) hi).le.trans hW

set_option maxHeartbeats 725000 in
/-- A uniform version of (E1) in terms of the integrated background and source budgets. -/
theorem exists_forward_solution_of_integral_budgets (P : LinearEvolutionData V W H)
    (u₀ : H) {F : ℝ → StrongDual ℝ W} (hF : MemLp F 2 P.μ) (rate : ℝ) {N B : ℝ}
    (hSkew : P.skewConst = 0)
    (hN : (∫ t in Ioo 0 P.T, P.gardingCoeff t) ≤ N)
    (hB : (∫ t in Ioo 0 P.T, (Real.exp (rate * t) * ‖F t‖) ^ 2) ≤ B) :
    let E := (‖u₀‖ ^ 2 + B / P.gardingConst) * Real.exp (2 * N)
    ∃ p : ℝ → W, MemLp p 2 P.μ ∧
      (∀ h ∈ backwardTests V P.T,
        (∫ t in Ioo 0 P.T,
          P.adjointDual h t (p t) + rate * ⟪P.incWH (p t), P.ι (h t)⟫_ℝ) =
          P.dataFunctional u₀ F h) ∧
      (∀ᵐ t ∂P.μ, (Real.exp (rate * t) * ‖P.incWH (p t)‖) ^ 2 ≤ E) ∧
      P.gardingConst * (∫ t in Ioo 0 P.T, (Real.exp (rate * t) * ‖p t‖) ^ 2) ≤ E ∧
      P.IsWeakSolution u₀ (fun t => Real.exp (rate * t) • F t)
        (fun t => Real.exp (rate * t) • p t) := by
  intro E
  have hB' : (∫ t in Ioo 0 P.T, ‖Real.exp (rate * t) • F t‖ ^ 2) ≤ B := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hB
  have hE := forward_energyBound_le_of_integral_budgets P u₀ hSkew hN hB'
  obtain ⟨p, hp, hw, he, hd, heq⟩ := exists_forward_solution_with_weighted_energy P u₀ hF rate
  exact ⟨p, hp, hw, he.mono (fun _ ht => ht.trans hE), hd.trans hE, heq⟩

omit [CompleteSpace W] in
/-- The two mixed collision contributions give the weighted source budget in (E1).
The small factor for the second contribution comes from the Gaussian supremum bound. -/
theorem forward_mixed_source_integral_bound {T rate C ρ B : ℝ}
    {F : ℝ → StrongDual ℝ W} {d g : ℝ → ℝ}
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hF : MemLp (fun t => Real.exp (rate * t) • F t) 2 (volume.restrict (Ioo 0 T)))
    (hd : MemLp (fun t => Real.exp (rate * t) * d t) 2 (volume.restrict (Ioo 0 T)))
    (hg : MemLp (fun t => Real.exp (rate * t) * g t) 2 (volume.restrict (Ioo 0 T)))
    (hbound : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖F t‖ ≤ C * (ρ * g t + B * ρ * d t)) :
    (∫ t in Ioo 0 T, (Real.exp (rate * t) * ‖F t‖) ^ 2) ≤
      (2 * C ^ 2 * (1 + B ^ 2)) * ρ *
        ((∫ t in Ioo 0 T, (Real.exp (rate * t) * d t) ^ 2) +
         (∫ t in Ioo 0 T, (Real.exp (rate * t) * g t) ^ 2)) := by
  let c := (2 * C ^ 2 * (1 + B ^ 2)) * ρ
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hF₂ := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have hd₂ := (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).1 hd
  have hg₂ := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  simp only [Real.norm_eq_abs, sq_abs] at hd₂ hg₂
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hF₂
  change _ ≤ c * (_ + _)
  rw [← integral_add hd₂ hg₂, ← integral_const_mul]
  apply integral_mono_ae hF₂ ((hd₂.add hg₂).const_mul c)
  filter_upwards [hbound] with t ht
  let x := Real.exp (rate * t) * g t
  let y := Real.exp (rate * t) * d t
  let z := Real.exp (rate * t) * ‖F t‖
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : z ≤ (C * ρ) * (x + B * y) := by
    refine (mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)).trans_eq ?_
    dsimp only [x, y]
    ring
  have h₁ := pow_le_pow_left₀ hz hz' 2
  have h₂ : (x + B * y) ^ 2 ≤ 2 * (x ^ 2 + B ^ 2 * y ^ 2) := by
    nlinarith only [sq_nonneg (x - B * y)]
  have h₃ : 2 * (x ^ 2 + B ^ 2 * y ^ 2) ≤ 2 * (1 + B ^ 2) * (y ^ 2 + x ^ 2) := by
    nlinarith only [sq_nonneg y, mul_nonneg (sq_nonneg B) (sq_nonneg x)]
  have h₄ := mul_le_mul_of_nonneg_left (h₂.trans h₃) (sq_nonneg (C * ρ))
  have h₅ : ρ ^ 2 ≤ ρ := by nlinarith [mul_nonneg hρ (sub_nonneg.mpr hρ₁)]
  have hh := mul_le_mul_of_nonneg_left h₅
    (show 0 ≤ 2 * C ^ 2 * (1 + B ^ 2) * (y ^ 2 + x ^ 2) by positivity)
  change z ^ 2 ≤ c * (y ^ 2 + x ^ 2)
  rw [mul_pow] at h₄
  calc
    _ ≤ (C * ρ) ^ 2 * (x + B * y) ^ 2 := by simpa only [mul_pow] using h₁
    _ ≤ (C ^ 2 * ρ ^ 2) * (2 * (1 + B ^ 2) * (y ^ 2 + x ^ 2)) :=
      by rw [mul_pow]; exact h₄
    _ ≤ _ := by dsimp only [c]; nlinarith only [hh]

set_option maxHeartbeats 700000 in
/-- Transfer (E1) to a solution identified by the framework's lower-weight uniqueness theorem.
The comparison is performed in the same exponentially weighted weak equation. -/
theorem forward_energy_of_weakSolution {Vminus Hminus : Type*}
    [NormedAddCommGroup Vminus] [NormedSpace ℝ Vminus] [CompleteSpace Vminus]
    [NormedAddCommGroup Hminus] [InnerProductSpace ℝ Hminus] [CompleteSpace Hminus]
    (P : LinearEvolutionData V W H) (R : WeakerTriple W Vminus Hminus P.T)
    {D : Set Vminus} (hD : Dense (Submodule.span ℝ D : Set Vminus))
    (hrep : ForwardWeakerTestRepresentation P R D)
    (u₀ : H) {F : ℝ → StrongDual ℝ W} (hF : MemLp F 2 P.μ) {rate N B : ℝ}
    (hSkew : P.skewConst = 0) (hN : (∫ t in Ioo 0 P.T, P.gardingCoeff t) ≤ N)
    (hB : (∫ t in Ioo 0 P.T, (Real.exp (rate * t) * ‖F t‖) ^ 2) ≤ B)
    {f : ℝ → W} (hf : MemLp (fun t => Real.exp (rate * t) • f t) 2 P.μ)
    (hEq : P.IsWeakSolution u₀ (fun t => Real.exp (rate * t) • F t)
      (fun t => Real.exp (rate * t) • f t)) :
    let E := (‖u₀‖ ^ 2 + B / P.gardingConst) * Real.exp (2 * N)
    ∃ p : ℝ → W, p =ᵐ[P.μ] f ∧
      (∀ᵐ t ∂P.μ, (Real.exp (rate * t) * ‖P.incWH (f t)‖) ^ 2 ≤ E) ∧
      P.gardingConst * (∫ t in Ioo 0 P.T, (Real.exp (rate * t) * ‖f t‖) ^ 2) ≤ E := by
  intro E
  obtain ⟨p, hp, _, he, hd, hP⟩ :=
    exists_forward_solution_of_integral_budgets P u₀ hF rate hSkew hN hB
  have hp' : MemLp (fun t => Real.exp (rate * t) • p t) 2 P.μ :=
    hp.smul (memLp_exp_time (rate := rate))
  have h := P.ae_eq_of_isWeakSolution R hD hrep hp' hf hP hEq
  have heq : p =ᵐ[P.μ] f := h.mono fun t ht => by
    have hh := congrArg ((Real.exp (-rate * t)) • ·) ht
    rw [smul_smul, smul_smul, mul_comm, exp_time_mul_exp_neg, one_smul, one_smul] at hh
    exact hh
  refine ⟨p, heq, ?_, ?_⟩
  · filter_upwards [heq, he] with t ht hte
    rw [← ht]
    exact hte
  · have hi : (∫ t in Ioo 0 P.T, (Real.exp (rate * t) * ‖p t‖) ^ 2) =
        ∫ t in Ioo 0 P.T, (Real.exp (rate * t) * ‖f t‖) ^ 2 :=
      integral_congr_ae (heq.mono fun t ht =>
        congrArg (fun x => (Real.exp (rate * t) * ‖x‖) ^ 2) ht)
    exact (congrArg (P.gardingConst * ·) hi.symm).le.trans hd

end

end KineticTheory.Boltzmann.AMSY
