import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Iteration.IterationAssembly
/-! # Iterating the autonomous linearized problem of AA Section 3 -/
open Filter MeasureTheory PDEResLib Set
open scoped ENNReal Topology
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA
local notation "W" => PhaseDissipationSpace
local notation "H" => PhaseSobolevSpace
local notation "D" => phaseCollisionNorm
/-- Advance one iteration by a zero-data correction on the same interval. -/
private theorem exists_semilinearCorrection
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
    (P : LinearEvolutionData V (W K I wt) (H I wt))
    (hPWH : P.incWH = PhaseDissipationSpace.toEnergy)
    (Γ : W K I wt →L[ℝ] W K I wt →L[ℝ] W K I wt →L[ℝ] ℝ)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hΓ : ∀ f g h, ‖Γ f g h‖ ≤ C * (‖f.toEnergy‖ * D g + D f * ‖g.toEnergy‖) * D h)
    (hMult : ENNReal.ofReal (√(Real.exp (2 * P.backwardRate 0 0) /
      (P.gardingConst * min 1 P.gardingConst))) *
      (4 * ENNReal.ofReal C * ENNReal.ofReal r) ≤ (2 : ℝ≥0∞)⁻¹)
    {u₀ : H I wt} {f g : ℝ → W K I wt} (hf : MemLp f 2 P.μ) (hg : MemLp g 2 P.μ)
    (hfR : phaseTimeEnergySize P.μ f ≤ ENNReal.ofReal r)
    (hgR : phaseTimeEnergySize P.μ g ≤ ENNReal.ofReal r)
    (hfg : P.IsWeakSolution u₀ (fun t => Γ (f t) (f t)) g) :
    ∃ z, MemLp z 2 P.μ ∧ P.IsWeakSolution u₀ (fun t => Γ (g t) (g t)) z ∧
      phaseTimeEnergySize P.μ (z - g) ≤ 2⁻¹ * phaseTimeEnergySize P.μ (g - f) := by
  let Y := W K I wt
  let E := phaseTimeEnergySize (K := K) (I := I) (weight := wt) P.μ
  let F (f : ℝ → Y) (t : ℝ) := Γ (f t) (f t)
  have hF {f : ℝ → Y} (hf : MemLp f 2 P.μ) (hfR : E f ≤ ENNReal.ofReal r) :
      MemLp (F f) 2 P.μ := by
    simpa only [F, zero_apply, sub_zero] using
      collisionSource_memLp hf hf hr hC (by norm_num : 0 ≤ (0 : ℝ))
        hfR hfR 0 Γ (fun _ _ => by simp) hΓ
  let d := g - f
  have hd := hg.sub hf
  have hD : E d ≠ ⊤ := ne_top_of_le_ne_top (by finiteness)
    ((phaseTimeEnergySize_sub_le hg hf).trans (add_le_add hgR hfR))
  have hFlip (f g h : Y) : ‖Γ.flip f g h‖ ≤
      C * (‖f.toEnergy‖ * D g + D f * ‖g.toEnergy‖) * D h :=
    (hΓ g f h).trans_eq (by ring)
  obtain ⟨hM₁, hN₁⟩ := collisionCorrectionSource_memLp_le hd hg hD hr hC
    (by norm_num : 0 ≤ (0 : ℝ)) hgR 0 Γ (fun _ _ => by simp) hΓ
  obtain ⟨hM₂, hN₂⟩ := collisionCorrectionSource_memLp_le hd hf hD hr hC
    (by norm_num : 0 ≤ (0 : ℝ)) hfR 0 Γ.flip (fun _ _ => by simp) hFlip
  simp only [zero_apply, sub_zero, ENNReal.ofReal_zero, zero_mul, add_zero] at hM₁ hN₁ hM₂ hN₂
  have hEq : F g - F f = (fun t => Γ (d t) (g t)) + (fun t => Γ.flip (d t) (f t)) := by
    funext t
    change Γ (g t) (g t) - Γ (f t) (f t) =
      Γ (g t - f t) (g t) + Γ (f t) (g t - f t)
    simp only [map_sub, sub_apply]
    abel
  let R₁ : ℝ → StrongDual ℝ Y := fun t => Γ (d t) (g t)
  let R₂ : ℝ → StrongDual ℝ Y := fun t => Γ.flip (d t) (f t)
  have hM₁' : MemLp R₁ 2 P.μ := hM₁
  have hM₂' : MemLp R₂ 2 P.μ := hM₂
  have hDiff : MemLp (F g - F f) 2 P.μ := by
    rw [hEq]
    change MemLp (R₁ + R₂) 2 P.μ
    have hsub : MemLp (R₁ - -R₂) 2 P.μ := hM₁'.sub hM₂'.neg
    simpa only [sub_neg_eq_add] using hsub
  have hAdd : eLpNorm (R₁ + R₂) 2 P.μ ≤
      eLpNorm R₁ 2 P.μ + eLpNorm R₂ 2 P.μ := by
    have h := eLpNorm_sub_le (p := 2) (f := R₁) (g := -R₂)
      hM₁'.1 hM₂'.neg.1 (by norm_num)
    simpa only [sub_neg_eq_add, eLpNorm_neg] using h
  have hDiffN : eLpNorm (F g - F f) 2 P.μ ≤
      (4 * ENNReal.ofReal C * ENNReal.ofReal r) * E d := by
    rw [hEq]
    change eLpNorm (R₁ + R₂) 2 P.μ ≤ _
    refine hAdd.trans ?_
    refine (add_le_add hN₁ hN₂).trans_eq ?_
    ring
  obtain ⟨z, hz, hzN⟩ := exists_zeroData_timeEnergy_le P hPWH le_rfl hDiff
  let z' : ℝ → Y := z
  have hz' : MemLp z' 2 P.μ := Lp.memLp z
  refine ⟨g + z', hg.add hz', ?_, ?_⟩
  · exact weakSolution_add_correction P P rfl rfl rfl rfl hg hz'
      (hF hf hfR) (hF hg hgR) hDiff hfg hz (fun t v => by simp [F])
  · rw [show g + z' - g = z' by abel]
    refine hzN.trans ((mul_le_mul' le_rfl hDiffN).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul' hMult le_rfl
/-- Choose the iteration ball and a data threshold for the autonomous problem. -/
private theorem exists_semilinearParameters {c A C cap : ℝ}
    (hc : 0 < c) (hA : 0 < A) (hC : 0 ≤ C) (hcap : 0 < cap) :
    let k := min 1 c
    let B := √(A / (c * k))
    let S := √(A / k)
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ r ≤ cap ∧
      ENNReal.ofReal B * (4 * ENNReal.ofReal C * ENNReal.ofReal r) ≤ (2 : ℝ≥0∞)⁻¹ ∧
      δ * S ≤ r / 2 := by
  intro k B S
  have hk : 0 < k := lt_min zero_lt_one hc
  have hB : 0 < B := Real.sqrt_pos.2 (by positivity)
  have hS : 0 < S := Real.sqrt_pos.2 (by positivity)
  let r := min cap (1 / (8 * (B + 1) * (C + 1)))
  let δ := r / (2 * (S + 1))
  have hr : 0 < r := lt_min hcap (by positivity)
  have hδ : 0 < δ := by unfold δ; positivity
  have hMult : ENNReal.ofReal B * (4 * ENNReal.ofReal C * ENNReal.ofReal r) ≤
      (2 : ℝ≥0∞)⁻¹ := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * (B + 1) * (C + 1))).1
      (show r ≤ 1 / (8 * (B + 1) * (C + 1)) from min_le_right _ _)
    have hm : B * (4 * C * r) ≤ 1 / 2 := by
      nlinarith only [h, mul_nonneg hB.le hr.le, mul_nonneg hC hr.le, hr.le]
    rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * C), ← ENNReal.ofReal_mul hB.le,
      ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ))]
    exact ENNReal.ofReal_le_ofReal (by simpa only [one_div] using hm)
  refine ⟨δ, r, hδ, hr, min_le_left _ _, hMult, ?_⟩
  dsimp only [δ]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 2 * (S + 1))).2
  nlinarith only [hr.le]
/-- The first iterate solves the homogeneous linear problem. -/
private theorem memLp_zero_source {E : Type*} [NormedAddCommGroup E] (μ : Measure ℝ) :
    MemLp (fun _ : ℝ => (0 : E)) 2 μ :=
  MemLp.zero
private theorem exists_semilinearFirstIterate
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
    (P : LinearEvolutionData V (W K I wt) (H I wt))
    (hPWH : P.incWH = PhaseDissipationSpace.toEnergy) (u₀ : H I wt)
    {r : ℝ} (hr : 0 ≤ r)
    (hSmall : ‖u₀‖ * √(Real.exp (2 * P.backwardRate 0 0) / min 1 P.gardingConst) ≤ r / 2) :
    ∃ u : Lp (W K I wt) 2 P.μ, P.IsWeakSolution u₀ 0 u ∧
      phaseTimeEnergySize P.μ u ≤ ENNReal.ofReal r * (2 : ℝ≥0∞)⁻¹ := by
  let Y := W K I wt
  let z : ℝ → StrongDual ℝ Y := fun _ => 0
  have hz : MemLp z 2 P.μ := memLp_zero_source (E := StrongDual ℝ Y) P.μ
  obtain ⟨u, hu, h₁, h₂⟩ := P.exists_weak_solution u₀ hz
  refine ⟨u, hu, (phaseTimeEnergySize_le_of_energyBound P hPWH u h₁ h₂).trans ?_⟩
  simp only [LinearEvolutionData.energyBound, z, norm_zero,
    zero_pow (show (2 : ℕ) ≠ 0 by decide),
    integral_zero, zero_div, add_zero]
  rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)),
    ← ENNReal.ofReal_mul hr]
  exact ENNReal.ofReal_le_ofReal (by simpa only [div_eq_mul_inv] using hSmall)
/-- Put both linearized terms in the autonomous evolution and iterate the
quadratic source. Every correction uses the same linear evolution data. -/
theorem exists_semilinearEnergySolution
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
    (P : LinearEvolutionData V (W K I wt) (H I wt))
    (hPWH : P.incWH = PhaseDissipationSpace.toEnergy)
    (Γ : W K I wt →L[ℝ] W K I wt →L[ℝ] W K I wt →L[ℝ] ℝ)
    {C cap : ℝ} (hC : 0 ≤ C) (hcap : 0 < cap)
    (hΓ : ∀ f g h, ‖Γ f g h‖ ≤ C * (‖f.toEnergy‖ * D g + D f * ‖g.toEnergy‖) * D h) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ r ≤ cap ∧ ∀ u₀ : H I wt, ‖u₀‖ ≤ δ →
      ∃ u : Lp (W K I wt) 2 P.μ, P.IsWeakSolution u₀ (fun t => Γ (u t) (u t)) u ∧
        phaseTimeEnergySize P.μ u ≤ ENNReal.ofReal r := by
  let E := phaseTimeEnergySize (K := K) (I := I) (weight := wt) P.μ
  let A := Real.exp (2 * P.backwardRate 0 0)
  obtain ⟨δ, r, hδ, hr, hrcap, hMult, hSmall⟩ :=
    exists_semilinearParameters P.gardingConst_pos (Real.exp_pos (2 * P.backwardRate 0 0))
      hC hcap
  let Y := W K I wt
  let F (f : ℝ → Y) (t : ℝ) := Γ (f t) (f t)
  have hF {f : ℝ → Y} (hf : MemLp f 2 P.μ) (hfR : E f ≤ ENNReal.ofReal r) :
      MemLp (F f) 2 P.μ := by
    simpa only [F, zero_apply, sub_zero] using
      collisionSource_memLp hf hf hr.le hC (by norm_num : 0 ≤ (0 : ℝ))
        hfR hfR 0 Γ (fun _ _ => by simp) hΓ
  refine ⟨δ, r, hδ, hr, hrcap, fun u₀ h₀ => ?_⟩
  have hSmall₀ : ‖u₀‖ * √(A / min 1 P.gardingConst) ≤ r / 2 :=
    (mul_le_mul_of_nonneg_right h₀ (Real.sqrt_nonneg _)).trans hSmall
  obtain ⟨u₁, hu₁, hInitBound⟩ := exists_semilinearFirstIterate P hPWH u₀ hr.le hSmall₀
  let step (f u : ℝ → Y) := P.IsWeakSolution u₀ (F f) u
  have hBase : step 0 u₁ := by
    have hfZero : F 0 = 0 := by
      funext t
      simp only [F, Pi.zero_apply, map_zero]
    change P.IsWeakSolution u₀ (F 0) u₁
    rwa [hfZero]
  have hStep {f g : ℝ → Y} (hf : MemLp f 2 P.μ) (hg : MemLp g 2 P.μ)
      (hfR : E f ≤ ENNReal.ofReal r) (hgR : E g ≤ ENNReal.ofReal r) (hfg : step f g) :
      ∃ z, MemLp z 2 P.μ ∧ step g z ∧ E (z - g) ≤ 2⁻¹ * E (g - f) :=
    exists_semilinearCorrection P hPWH Γ hC hr.le hΓ hMult hf hg hfR hgR hfg
  obtain ⟨g, u, _, _, hg, hgStep, hgR, hu⟩ :=
    exists_frozenIterationSequence ENNReal.ofReal_ne_top step (Lp.memLp u₁) hBase hInitBound hStep
  have huL : MemLp (u : ℝ → Y) 2 P.μ := Lp.memLp u
  have huR : E u ≤ ENNReal.ofReal r := by
    have hlim := hu.add (tendsto_const_nhds (x := ENNReal.ofReal r) (f := atTop))
    simp only [zero_add] at hlim
    exact ge_of_tendsto hlim (Eventually.of_forall fun n => (show E u ≤ E (g n - ⇑u) + E (g n) by
      calc E u = E ((⇑u - g n) + g n) := by rw [sub_add_cancel]
        _ ≤ _ := (phaseTimeEnergySize_add_le (huL.sub (hg n)) (hg n)).trans_eq (by
          rw [phaseTimeEnergySize_sub_comm])).trans (add_le_add le_rfl (hgR n)))
  have huShift := hu.comp (tendsto_add_atTop_nat 1)
  have hFconv := collisionSource_tendsto_of_timeEnergy hg hg huL
    hr.le hC (by norm_num : 0 ≤ (0 : ℝ)) hgR hgR huR hu hu
    0 Γ (fun _ _ => by simp) hΓ
  have huConv : Tendsto (fun n => eLpNorm (g (n + 1) - ⇑u) 2 P.μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds huShift
      (fun _ => zero_le) (fun _ => le_max_right _ _)
  refine ⟨u, ?_, huR⟩
  apply weakSolution_of_timeLp_tendsto P (u := fun n => g (n + 1))
    (F := fun n => F (g n))
  · exact fun n => hF (hg n) (hgR n)
  · exact hF huL huR
  · exact fun n => hg (n + 1)
  · exact huL
  · have he (n : ℕ) : F (g n) - (fun t => Γ (u t) (u t)) =
        fun t => Γ (g n t) (g n t) - Γ (u t) (u t) := rfl
    simp_rw [he]
    simpa only [zero_apply, sub_zero] using hFconv
  · exact huConv
  · exact hgStep
end KineticTheory.Boltzmann.AMUXY.AA
