import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Iteration.IterationData
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Iteration.IterationSequence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Bounds.NonlinearLimit

/-!
# Iteration and convergence in the local energy formulation

This file carries out the nonlinear iteration of Section 5 (Theorems 5.2 and 5.5; the paper refers
to [9] for this step). Starting from the linear solution with `f = 0`, each iterate `g^{n+1}` solves
(5.1) with `f = g^n`. The parameters of `IterationParameters` ensure that all iterates stay in the
time-energy ball and that consecutive differences contract by `1/2`. The iterates converge in
`L^∞_t H ∩ L²_t W`, and the limit solves the nonlinear weak equation (`NonlinearLimit`,
`WeakEquationLimit`).

## Main results

* `nonlinearIteration_next_step`: one induction step, preserving the bounds.
* `exists_nonlinearEnergySolution_below_of_shift`, `exists_nonlinearEnergySolution_below`: the limit
  on a common interval, with a prescribed radius.
* `exists_nonlinearEnergySolution`: small-data local nonlinear existence.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "Idx" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (w ∘ p)
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (w ∘ p)
local notation "V" => RegularizedTestSpace
local notation "Data" => fun K N M p => LinearEvolutionData (V N M p) (W K N M p) (H N M p)
local notation "D" => phaseCollisionNorm

/-- The first iterate, the linear solution with zero frozen input, has time-energy size at most
`r/2` when `δ² e^{2R} / min(1, c) ≤ (r/2)²` and `‖u₀‖ ≤ δ`. -/
private theorem initial_frozen_halfBall
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
    {c R δ r : ℝ}
    (P : LinearEvolutionData Y (PhaseDissipationSpace K I wt) (PhaseSobolevSpace I wt))
    (hInc : P.incWH = PhaseDissipationSpace.toEnergy)
    (hC : P.gardingConst = c) (hRate : P.backwardRate 0 0 ≤ R)
    (hr : 0 ≤ r) (hδ : δ ^ 2 * Real.exp (2 * R) / min 1 c ≤ (r / 2) ^ 2)
    {u₀ : PhaseSobolevSpace I wt} (h₀ : ‖u₀‖ ≤ δ) :
    ∃ u : Lp (PhaseDissipationSpace K I wt) 2 P.μ, P.IsWeakSolution u₀ 0 u ∧
      phaseTimeEnergySize P.μ u ≤ ENNReal.ofReal r * 2⁻¹ := by
  have hF := MemLp.zero (ε := StrongDual ℝ (PhaseDissipationSpace K I wt)) (μ := P.μ) (p := 2)
  obtain ⟨u, hu, h₁, h₂⟩ := P.exists_weak_solution u₀ (F := 0) hF
  have he := phaseTimeEnergySize_le_of_energyBound P hInc (u₀ := u₀) (F := 0) u h₁ h₂
  refine ⟨u, hu, he.trans ?_⟩
  change ENNReal.ofReal (√(P.energyBound u₀ 0 / min 1 P.gardingConst)) ≤ _
  have hc : 0 < c := hC ▸ P.gardingConst_pos
  have hB : P.energyBound u₀ 0 / min 1 c ≤ (r / 2) ^ 2 := by
    simp only [LinearEvolutionData.energyBound, Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
      integral_zero, zero_div, add_zero]
    exact (div_le_div_of_nonneg_right (mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) h₀ 2)
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hRate (by norm_num)))
      (Real.exp_nonneg _) (sq_nonneg _)) (le_min zero_le_one hc.le)).trans hδ
  rw [hC, ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ← ENNReal.ofReal_mul hr,
    ← div_eq_mul_inv]
  exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_sq (by positivity)))

/-- A solution of the frozen equation with input `f` is also a solution of the equation with zero
frozen input, once the nonlinear term `Γ(f, u)` is moved into the source. -/
private theorem frozenStep_to_baseWeakSolution {K : CollisionKernel 3} {N M : ℕ} {p : Idx → ℝ}
    (hp : Antitone p) {ht : IsTransportWeight p} {T c R : ℝ}
    {L₁ L₂ : W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ}
    {Γ : W K N M p →L[ℝ] W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ}
    {f u : ℝ → W K N M p} {P Q : Data K N M p}
    (hP : FrozenIterationData ht T c R L₁ Γ f P)
    (hQ : FrozenIterationData ht T c R L₁ Γ 0 Q) {u₀ : H N M p}
    (hf : MemLp f 2 Q.μ) (hu : MemLp u 2 Q.μ)
    (hF : MemLp (fun t => Γ (f t) (u t) - L₂ (f t)) 2 Q.μ)
    (he : P.IsWeakSolution u₀ (fun t => -L₂ (f t)) u) :
    Q.IsWeakSolution u₀ (fun t => Γ (f t) (u t) - L₂ (f t)) u := by
  obtain ⟨hj, hσ⟩ := frozenEvolutionData_sameTests hp ht P Q hP.inc_eq hQ.inc_eq
    hP.test_eq hQ.test_eq hP.skew_eq hQ.skew_eq
  have hfm : MemLp (fun t => -L₂ (f t)) 2 Q.μ := (L₂.comp_memLp' hf).neg
  refine weakSolution_change_form P Q (hP.time_eq.trans hQ.time_eq.symm) hj
    (hP.inc_eq.trans hQ.inc_eq.symm) hσ hu hfm hF he ?_
  intro t v
  rw [hQ.form_eq, hP.form_eq, hj]
  simp only [Pi.zero_apply, map_zero, zero_apply, sub_zero, sub_apply, neg_apply]
  ring

/-- The numerical condition on `r` and `T` that makes the contraction factor of the correction at
most `1/2`. -/
private theorem correctionMultiplier_le_half {r c R T C₂ C₃ : ℝ}
    (hr : 0 ≤ r) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hT : 0 < T)
    (h : √(Real.exp (2 * R) / (c * min 1 c)) * (2 * C₂ * r + C₃ * √T) ≤ 1 / 2) :
    ENNReal.ofReal (√(Real.exp (2 * R) / (c * min 1 c))) *
      (2 * ENNReal.ofReal C₂ * ENNReal.ofReal r +
        ENNReal.ofReal C₃ * ((volume : Measure ℝ).restrict (Ioo 0 T) univ) ^ (1 / 2 : ℝ)) ≤
      2⁻¹ := by
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_rpow_of_nonneg hT.le (by norm_num), ← Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * C₂),
    ← ENNReal.ofReal_mul hC₃, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ))]
  exact ENNReal.ofReal_le_ofReal (by simpa only [one_div] using h)

/-- Construct the next frozen solution and preserve the induction bounds. -/
private theorem nonlinearIteration_next_step
    {K : CollisionKernel 3} {N M : ℕ} {p : Idx → ℝ} (hp : Antitone p)
    (ht : IsTransportWeight p) {C₁ C₂ C₃ c : ℝ} (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (L₁ L₂ : W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (Γ : W K N M p →L[ℝ] W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (hL₂ : ∀ u v, ‖L₂ u v‖ ≤ C₃ * ‖u.toEnergy‖ * ‖v.toEnergy‖)
    (hΓ : ∀ f u v, ‖Γ f u v‖ ≤ C₂ * (‖f.toEnergy‖ * D u + D f * ‖u.toEnergy‖) * D v)
    (r T : ℝ) (hr : 0 < r) (hT : 0 < T) :
    let a := C₁ + c + frozenTransportBound N M
    let R := a + C₂ ^ 2 / c
    √(Real.exp (2 * R) / (c * min 1 c)) * (2 * C₂ * r + C₃ * √T) ≤ 1 / 2 →
    let μ := volume.restrict (Ioo 0 T)
    let X := ℝ → W K N M p
    let U (f : X) := phaseTimeEnergySize μ f
    (∀ {f : X}, MemLp f 2 μ → U f ≤ ENNReal.ofReal r →
      ∃ P : Data K N M p, FrozenIterationData ht T c R L₁ Γ f P) →
    ∀ (u₀ : H N M p),
      let step (f u : X) := ∃ Q : Data K N M p,
        FrozenIterationData ht T c R L₁ Γ f Q ∧ Q.IsWeakSolution u₀ (fun t => -L₂ (f t)) u
      ∀ {f u : X}, MemLp f 2 μ → MemLp u 2 μ →
        U f ≤ ENNReal.ofReal r → U u ≤ ENNReal.ofReal r → step f u →
        ∃ z, MemLp z 2 μ ∧ step u z ∧ U (z - u) ≤ 2⁻¹ * U (u - f) := by
  intro a R hMult μ X U hData u₀ step f u hf hu hfR huR he
  obtain ⟨Q, hQ, hQsol⟩ := he
  obtain ⟨P', hP'⟩ := hData hu huR
  have hμ' : P'.μ = μ := hP'.measure_eq
  have hfin : U (u - f) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
      ((phaseTimeEnergySize_sub_le hu hf).trans (add_le_add huR hfR))
  obtain ⟨d, hd, hdSize⟩ := exists_next_frozenCorrection hp ht Q P'
    (hQ.time_eq.trans hP'.time_eq.symm) hQ.inc_eq hP'.inc_eq hQ.test_eq hP'.test_eq
    hQ.skew_eq hP'.skew_eq L₁ L₂ Γ (hμ'.symm ▸ hf) (hμ'.symm ▸ hu) hQ.form_eq hP'.form_eq
    (hμ'.symm ▸ hfin) hr.le hC₂ hC₃ (hμ'.symm ▸ huR) hP'.rate_le hL₂ hΓ hQsol
  let d' : X := d
  have hdL : MemLp d' 2 μ := hμ' ▸ (show MemLp d' 2 P'.μ from Lp.memLp d)
  have hdb : phaseTimeEnergySize P'.μ d' ≤
      ENNReal.ofReal (√(Real.exp (2 * R) / (P'.gardingConst * min 1 P'.gardingConst))) *
        ((2 * ENNReal.ofReal C₂ * ENNReal.ofReal r +
          ENNReal.ofReal C₃ * (P'.μ univ) ^ (1 / 2 : ℝ)) * phaseTimeEnergySize P'.μ (u - f)) :=
    hdSize
  rw [hP'.garding_eq, hμ'] at hdb
  refine ⟨u + d', hu.add hdL, ⟨P', hP', hd⟩, ?_⟩
  have he' : u + d' - u = d' := by abel
  rw [he']
  exact hdb.trans (by
    rw [← mul_assoc]
    exact mul_le_mul' (correctionMultiplier_le_half hr.le hC₂ hC₃ hT hMult) le_rfl)

/-- Nonlinear iteration with the soft-potential gain in the velocity weight step. -/
theorem exists_nonlinearEnergySolution_below_of_shift {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {N M : ℕ} {p : Idx → ℝ}
    (hp : Antitone p) (ht : IsTransportWeight p)
    (hstep : ∀ a i, p a + (s + γ / 2) ≤ p (a + Pi.single (Sum.inr i) 1) + 1)
    {C₁ C₂ C₃ c : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hc : 0 < c)
    (L₁ L₂ : W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (Γ : W K N M p →L[ℝ] W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (hL₁ : ∀ u, 3 * c * D u ^ 2 - C₁ * ‖u.toEnergy‖ ^ 2 ≤ L₁ u u)
    (hL₂ : ∀ u v, ‖L₂ u v‖ ≤ C₃ * ‖u.toEnergy‖ * ‖v.toEnergy‖)
    (hΓ : ∀ f u v, ‖Γ f u v‖ ≤ C₂ * (‖f.toEnergy‖ * D u + D f * ‖u.toEnergy‖) * D v)
    {cap : ℝ} (hcap : 0 < cap) :
    ∃ T δ r R : ℝ, 0 < T ∧ 0 < δ ∧ 0 < r ∧ r ≤ cap ∧ ∀ u₀ : H N M p, ‖u₀‖ ≤ δ →
      ∃ P : Data K N M p, FrozenIterationData ht T c R L₁ Γ 0 P ∧
        ∃ u : ℝ → W K N M p, MemLp u 2 P.μ ∧
          MemLp (fun t => Γ (u t) (u t) - L₂ (u t)) 2 P.μ ∧
          P.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - L₂ (u t)) u ∧
          phaseTimeEnergySize P.μ u ≤ ENNReal.ofReal r := by
  let a := C₁ + c + frozenTransportBound N M
  have ha : 0 ≤ a := by
    dsimp [a]
    exact add_nonneg (add_nonneg hC₁ hc.le) (frozenTransportBound_nonneg N M)
  let R := a + C₂ ^ 2 / c
  obtain ⟨r, T, δ, hr, hrCap, hrc, _, hT, _, hδ, hRate, hMult, hInit⟩ :=
    exists_frozenIterationParameters_below ha hC₂ hC₃ hc hcap
  let μ := volume.restrict (Ioo 0 T)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; finiteness)
  let X := ℝ → W K N M p
  let U (f : X) := phaseTimeEnergySize μ f
  have hData {f : X} (hf : MemLp f 2 μ) (hfR : U f ≤ ENNReal.ofReal r) :
      ∃ P : Data K N M p, FrozenIterationData ht T c R L₁ Γ f P :=
    exists_frozenIterationData_of_shift hK hsoft hp ht hstep hC₁ hC₂ hc hr.le hrc hT hRate
      L₁ Γ hL₁ hΓ hf hfR
  have hz : U 0 = 0 := by
    change phaseTimeEnergySize μ (0 : X) = 0
    unfold phaseTimeEnergySize
    have he : (fun t : ℝ => ((0 : X) t).toEnergy) = 0 := by funext t; exact map_zero _
    rw [he, eLpNorm_zero, eLpNorm_zero, max_self]
  obtain ⟨P, hP⟩ := hData MemLp.zero (by rw [hz]; exact zero_le)
  have hμ : P.μ = μ := hP.measure_eq
  refine ⟨T, δ, r, R, hT, hδ, hr, hrCap, fun u₀ h₀ => ?_⟩
  obtain ⟨u₁, hu₁, hu₁r⟩ :=
    initial_frozen_halfBall P hP.inc_eq hP.garding_eq hP.rate_le hr.le hInit h₀
  let step (f u : X) : Prop := ∃ Q : Data K N M p,
    FrozenIterationData ht T c R L₁ Γ f Q ∧ Q.IsWeakSolution u₀ (fun t => -L₂ (f t)) u
  let g₁ : X := u₁
  have hg₁ : MemLp g₁ 2 μ := hμ ▸ (show MemLp g₁ 2 P.μ from Lp.memLp u₁)
  have h₁R : U g₁ ≤ ENNReal.ofReal r * 2⁻¹ := by
    change phaseTimeEnergySize μ g₁ ≤ _
    exact hμ ▸ (show phaseTimeEnergySize P.μ g₁ ≤ ENNReal.ofReal r * 2⁻¹ from hu₁r)
  have hb : step 0 g₁ := by
    refine ⟨P, hP, ?_⟩
    have hzF : (fun t : ℝ => -L₂ ((0 : X) t)) = 0 := by
      funext t
      change -L₂ 0 = 0
      rw [map_zero, neg_zero]
    rwa [hzF]
  have hnxt {f u : X} (hf : MemLp f 2 μ) (hu : MemLp u 2 μ)
      (hfR : U f ≤ ENNReal.ofReal r) (huR : U u ≤ ENNReal.ofReal r) (he : step f u) :
      ∃ z, MemLp z 2 μ ∧ step u z ∧ U (z - u) ≤ 2⁻¹ * U (u - f) := by
    exact @nonlinearIteration_next_step K N M p hp ht C₁ C₂ C₃ c hC₂ hC₃ L₁ L₂ Γ hL₂ hΓ r T hr hT
      hMult hData u₀ f u hf hu hfR huR he
  obtain ⟨g, v, _, _, hg, hgStep, hgSize, hv⟩ := exists_frozenIterationSequence
    ENNReal.ofReal_ne_top step hg₁ hb h₁R hnxt
  have hvSize : U v ≤ ENNReal.ofReal r := by
    have hk : Tendsto (fun _ : ℕ => ENNReal.ofReal r) atTop (𝓝 (ENNReal.ofReal r)) :=
      tendsto_const_nhds
    have hlim := hv.add hk
    simp only [zero_add] at hlim
    exact ge_of_tendsto hlim (Eventually.of_forall fun n =>
      (show U v ≤ U (g n - ⇑v) + U (g n) by
        calc U v = U ((⇑v - g n) + g n) := by rw [sub_add_cancel]
          _ ≤ _ := (phaseTimeEnergySize_add_le ((Lp.memLp v).sub (hg n)) (hg n)).trans_eq
            (by rw [phaseTimeEnergySize_sub_comm])).trans
        (add_le_add le_rfl (hgSize n)))
  have hf (n : ℕ) := collisionSource_memLp (hg n) (hg (n + 1)) hr.le hC₂ hC₃
    (hgSize n) (hgSize (n + 1)) L₂ Γ hL₂ hΓ
  have hfv := collisionSource_memLp (Lp.memLp v) (Lp.memLp v) hr.le hC₂ hC₃ hvSize hvSize
    L₂ Γ hL₂ hΓ
  have hvShift := hv.comp (tendsto_add_atTop_nat 1)
  have hF := collisionSource_tendsto_of_timeEnergy hg (fun n => hg (n + 1)) (Lp.memLp v)
    hr.le hC₂ hC₃ hgSize (fun n => hgSize (n + 1)) hvSize hv hvShift L₂ Γ hL₂ hΓ
  have hV : Tendsto (fun n => eLpNorm (g (n + 1) - ⇑v) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvShift (fun _ => zero_le)
      (fun _ => le_max_right _ _)
  have he (n : ℕ) : P.IsWeakSolution u₀ (fun t => Γ (g n t) (g (n + 1) t) -
      L₂ (g n t)) (g (n + 1)) := by
    obtain ⟨Q, hQ, hQsol⟩ := hgStep n
    exact frozenStep_to_baseWeakSolution hp hQ hP (hμ.symm ▸ hg n) (hμ.symm ▸ hg (n + 1))
      (hμ.symm ▸ hf n) hQsol
  let u : X := v
  have hu : MemLp u 2 μ := Lp.memLp v
  refine ⟨P, hP, u, hμ.symm ▸ hu, hμ.symm ▸ hfv, ?_, ?_⟩
  · exact weakSolution_of_timeLp_tendsto P (fun n => hμ.symm ▸ hf n) (hμ.symm ▸ hfv)
      (fun n => hμ.symm ▸ hg (n + 1)) (hμ.symm ▸ hu)
      (hμ.symm ▸ hF) (hμ.symm ▸ hV) he
  · rw [hμ]
    exact hvSize

/-- Iterate the frozen equation on one common time interval. The limit
solves its nonlinear weak energy equation with the zero-frozen
transport and linearized part. -/
theorem exists_nonlinearEnergySolution_below {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {N M : ℕ} {p : Idx → ℝ}
    (hp : Antitone p) (ht : IsTransportWeight p)
    (hstep : ∀ a i, p a ≤ p (a + Pi.single (Sum.inr i) 1) + 1)
    {C₁ C₂ C₃ c : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hc : 0 < c)
    (L₁ L₂ : W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (Γ : W K N M p →L[ℝ] W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (hL₁ : ∀ u, 3 * c * D u ^ 2 - C₁ * ‖u.toEnergy‖ ^ 2 ≤ L₁ u u)
    (hL₂ : ∀ u v, ‖L₂ u v‖ ≤ C₃ * ‖u.toEnergy‖ * ‖v.toEnergy‖)
    (hΓ : ∀ f u v, ‖Γ f u v‖ ≤ C₂ * (‖f.toEnergy‖ * D u + D f * ‖u.toEnergy‖) * D v)
    {cap : ℝ} (hcap : 0 < cap) :
    ∃ T δ r R : ℝ, 0 < T ∧ 0 < δ ∧ 0 < r ∧ r ≤ cap ∧ ∀ u₀ : H N M p, ‖u₀‖ ≤ δ →
      ∃ P : Data K N M p, FrozenIterationData ht T c R L₁ Γ 0 P ∧
        ∃ u : ℝ → W K N M p, MemLp u 2 P.μ ∧
          MemLp (fun t => Γ (u t) (u t) - L₂ (u t)) 2 P.μ ∧
          P.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - L₂ (u t)) u ∧
          phaseTimeEnergySize P.μ u ≤ ENNReal.ofReal r :=
  exists_nonlinearEnergySolution_below_of_shift hK hsoft hp ht
    (fun a i => by linarith [hstep a i, show γ + 2 * s ≤ 0 from hsoft])
    hC₁ hC₂ hC₃ hc L₁ L₂ Γ hL₁ hL₂ hΓ hcap

/-- Small-data local nonlinear existence with a common time horizon. -/
theorem exists_nonlinearEnergySolution {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {N M : ℕ} {p : Idx → ℝ}
    (hp : Antitone p) (ht : IsTransportWeight p)
    (hstep : ∀ a i, p a ≤ p (a + Pi.single (Sum.inr i) 1) + 1)
    {C₁ C₂ C₃ c : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hc : 0 < c)
    (L₁ L₂ : W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (Γ : W K N M p →L[ℝ] W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (hL₁ : ∀ u, 3 * c * D u ^ 2 - C₁ * ‖u.toEnergy‖ ^ 2 ≤ L₁ u u)
    (hL₂ : ∀ u v, ‖L₂ u v‖ ≤ C₃ * ‖u.toEnergy‖ * ‖v.toEnergy‖)
    (hΓ : ∀ f u v, ‖Γ f u v‖ ≤ C₂ * (‖f.toEnergy‖ * D u + D f * ‖u.toEnergy‖) * D v) :
    ∃ T δ r R : ℝ, 0 < T ∧ 0 < δ ∧ 0 < r ∧ ∀ u₀ : H N M p, ‖u₀‖ ≤ δ →
      ∃ P : Data K N M p, FrozenIterationData ht T c R L₁ Γ 0 P ∧
        ∃ u : ℝ → W K N M p, MemLp u 2 P.μ ∧
          MemLp (fun t => Γ (u t) (u t) - L₂ (u t)) 2 P.μ ∧
          P.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - L₂ (u t)) u ∧
          phaseTimeEnergySize P.μ u ≤ ENNReal.ofReal r := by
  obtain ⟨T, δ, r, R, hT, hδ, hr, _, hSol⟩ :=
    exists_nonlinearEnergySolution_below hK hsoft hp ht hstep hC₁ hC₂ hC₃ hc L₁ L₂ Γ
      hL₁ hL₂ hΓ zero_lt_one
  exact ⟨T, δ, r, R, hT, hδ, hr, hSol⟩

end KineticTheory.Boltzmann.AMUXY.JFA
