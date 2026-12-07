import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.MixedSourceTime

/-! # The mixed-source budget in the finite-horizon profile closure -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

section

variable {X W : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Gaussian supremum bound turns the unweighted background dissipation
into the small second term of the forward mixed-source budget. -/
theorem forward_profile_mixed_budget {T ρ cB C₀ G : ℝ}
    (C : FrameworkProfileConstants) (p : ℝ → X)
    (F : ℝ → StrongDual ℝ W) (d g q : ℝ → ℝ)
    (hC₀ : 0 ≤ C₀) (hcB : 0 ≤ cB) (hG : 0 ≤ G)
    (hF : WeightedProfileMemLp (volume.restrict (Ioo 0 T)) C.rate F)
    (hd : MemLp d 2 (volume.restrict (Ioo 0 T)))
    (hg : MemLp (fun t => Real.exp (C.rate * t) * g t) 2 (volume.restrict (Ioo 0 T)))
    (hd₀ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ d t)
    (hbound : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖F t‖ ≤ C₀ * (ρ * g t + q t * d t))
    (hDiss : (∫ t in Ioo 0 T, d t ^ 2) ≤ ρ ^ 2)
    (hGauss : (∫ t in Ioo 0 T, (Real.exp (C.rate * t) * g t) ^ 2) ≤ G)
    (hCompare : ∀ B ≥ 0,
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖p t‖ ≤ Real.exp (-C.rate * t) * B) →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), q t ≤ cB * (Real.exp (-C.rate * t) * B))
    (hSmall : C.pivot * C.growth / C.coercivity * (2 * C₀ ^ 2 * ρ ^ 2) *
      max 1 (cB ^ 2) ≤ C.small) :
    ∀ E ≥ 0, WeightedProfileBound T C.rate E p →
      C.pivot * (forwardProfileDissipation T C.rate F / C.coercivity * C.growth) ≤
        C.small * (G + E) := by
  intro E hE hSup
  have hExp (t : ℝ) : Real.exp (C.rate * t) * Real.exp (-C.rate * t) = 1 := by
    rw [← Real.exp_add, show C.rate * t + -C.rate * t = 0 by ring, Real.exp_zero]
  have hP : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖p t‖ ≤ Real.exp (-C.rate * t) * Real.sqrt E := by
    filter_upwards [hSup] with t ht
    have h : Real.exp (C.rate * t) * ‖p t‖ ≤ Real.sqrt E :=
      (Real.le_sqrt (by positivity) hE).mpr ht
    have hh := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-C.rate * t))
    rwa [← mul_assoc, mul_comm (Real.exp (-C.rate * t)), hExp, one_mul] at hh
  have hQ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Real.exp (C.rate * t) * q t ≤ cB * Real.sqrt E := by
    filter_upwards [hCompare (Real.sqrt E) (Real.sqrt_nonneg _) hP] with t ht
    refine (mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)).trans_eq ?_
    calc
      _ = cB * (Real.exp (C.rate * t) * Real.exp (-C.rate * t)) * Real.sqrt E := by ring
      _ = _ := by rw [hExp, mul_one]
  let bound := @forward_mixed_budget_of_profiles W _ _ T C.rate C₀ ρ cB G E C.coercivity
    C.pivot C.growth C.small F d g q
  exact bound hC₀ hcB hG hE C.coercivity_pos (by linarith [C.pivot_ge_one]) C.growth_pos.le
    hF hd hg hd₀ hQ hbound hDiss hGauss hSmall

end

/-- Lebesgue measure on the open time interval `Ioo 0 T`. -/
local notation "ν[" T "]" => Measure.restrict (volume : Measure ℝ) (Ioo 0 T)

set_option maxHeartbeats 500000 in
/-- The local smallness radius absorbs the mixed source measured on the
background and Gaussian trajectories. -/
theorem forward_profile_mixed_budget_of_trajectories
    {X Y W Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup Z]
    {T δ C₀ cB : ℝ} (C : FrameworkProfileConstants) (p : ℝ → X)
    (F : ℝ → StrongDual ℝ W) (d : ℝ → W) (g : ℝ → Y) (q : ℝ → Z)
    (hT : 0 < T) (hδ : 0 ≤ δ) (hδC : δ ≤ C.radius) (hC₀ : 0 ≤ C₀) (hcB : 0 ≤ cB)
    (hSmall : C.pivot * C.growth / C.coercivity * (2 * C₀ ^ 2 * C.radius ^ 2) *
      max 1 (cB ^ 2) ≤ C.small)
    (hFW : WeightedProfileMemLp ν[T] C.rate F)
    (hd : MemLp d 2 ν[T]) (hg : MemLp g 2 ν[T])
    (hBound : ∀ᵐ t ∂ν[T], ‖F t‖ ≤ C₀ * (δ * ‖g t‖ + ‖q t‖ * ‖d t‖))
    (hDiss : (∫ t in Ioo 0 T, ‖d t‖ ^ 2) ≤ δ ^ 2)
    (hComp : ∀ B ≥ 0, (∀ᵐ t ∂ν[T], ‖p t‖ ≤ Real.exp (-C.rate * t) * B) →
      ∀ᵐ t ∂ν[T], ‖q t‖ ≤ cB * (Real.exp (-C.rate * t) * B)) :
    ∀ E, WeightedProfileBound T C.rate E p →
      C.pivot * (forwardProfileDissipation T C.rate F / C.coercivity * C.growth) ≤
        C.small * (forwardProfileDissipation T C.rate g + E) := by
  intro E hE
  have hν : ν[T] ≠ 0 := by
    intro hzero
    have hMass := congrArg (fun μ : Measure ℝ => μ (Set.univ : Set ℝ)) hzero
    change ν[T] Set.univ = 0 at hMass
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hMass
    exact hT.not_ge hMass
  letI : NeBot (ae ν[T]) := ae_neBot.mpr hν
  have hE₀ : 0 ≤ E := by
    have hE' : ∀ᵐ t ∂ν[T], (Real.exp (C.rate * t) * ‖p t‖) ^ 2 ≤ E := hE
    obtain ⟨t, ht⟩ := hE'.exists
    exact (sq_nonneg (Real.exp (C.rate * t) * ‖p t‖)).trans ht
  have hG : 0 ≤ forwardProfileDissipation T C.rate g := integral_nonneg fun _ => sq_nonneg _
  have hG' : MemLp (fun t => Real.exp (C.rate * t) * ‖g t‖) 2 ν[T] := by
    have hv : MemLp (fun t => Real.exp (C.rate * t) • g t) 2 ν[T] :=
      hg.smul (memLp_exp_time (rate := C.rate))
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hv.norm
  have hSmall' : C.pivot * C.growth / C.coercivity * (2 * C₀ ^ 2 * δ ^ 2) *
      max 1 (cB ^ 2) ≤ C.small := by
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ hδC 2)
      (show 0 ≤ 2 * C₀ ^ 2 by positivity)
    have hb := div_nonneg (mul_nonneg (show 0 ≤ C.pivot by linarith [C.pivot_ge_one])
      C.growth_pos.le) C.coercivity_pos.le
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hb)
      (zero_le_one.trans (le_max_left _ _))).trans hSmall
  exact forward_profile_mixed_budget C p F (fun t => ‖d t‖) (fun t => ‖g t‖)
    (fun t => ‖q t‖) hC₀ hcB hG hFW hd.norm hG'
    (ae_of_all _ fun _ => norm_nonneg _) hBound hDiss le_rfl hComp hSmall' E hE₀ hE

end KineticTheory.Boltzmann.AMSY
