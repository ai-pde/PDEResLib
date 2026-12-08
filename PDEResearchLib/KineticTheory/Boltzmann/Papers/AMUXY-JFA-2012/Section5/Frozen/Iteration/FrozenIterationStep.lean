import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Bounds.TimeEnergySize

/-!
# One controlled step of the nonlinear frozen iteration

Given iterates `g^{n−1}` and `g^n` in the time-energy ball, the next iterate `g^{n+1}` solves (5.1)
with `f = g^n`. Since `g^n` solves (5.1) with `f = g^{n−1}`, the difference `g^{n+1} − g^n` solves
the linear problem with frozen input `g^n`, zero data and source `Γ(e, g^n) − L₂ e`, where
`e = g^n − g^{n−1}`. This source is bounded by the time-energy size of `e`, with the linear part
gaining a factor `√T`. With the zero-data bound this gives the contraction step of Theorems 5.2 and
5.5.

## Main results

* `collisionCorrectionSource_memLp_le`: the bound on the difference source.
* `exists_next_frozenCorrection`: the next iterate with the zero-data bound on the difference.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "Idx" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (w ∘ p)
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (w ∘ p)
local notation "V" => RegularizedTestSpace
local notation "D" => phaseCollisionNorm

/-- The frozen difference source is bounded by the time energy size of the
difference of two inputs. Its linear part gains the square root of the
length of the time interval. -/
theorem collisionCorrectionSource_memLp_le
    {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
    {μ : Measure ℝ} {e u : ℝ → PhaseDissipationSpace K I wt}
    (he : MemLp e 2 μ) (hu : MemLp u 2 μ)
    (hE : phaseTimeEnergySize μ e ≠ ⊤) {r C₂ C₃ : ℝ}
    (hr : 0 ≤ r) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (huR : phaseTimeEnergySize μ u ≤ ENNReal.ofReal r)
    (L₂ : PhaseDissipationSpace K I wt →L[ℝ] PhaseDissipationSpace K I wt →L[ℝ] ℝ)
    (Γ : PhaseDissipationSpace K I wt →L[ℝ] PhaseDissipationSpace K I wt →L[ℝ]
      PhaseDissipationSpace K I wt →L[ℝ] ℝ)
    (hL₂ : ∀ f z, ‖L₂ f z‖ ≤ C₃ * ‖f.toEnergy‖ * ‖z.toEnergy‖)
    (hΓ : ∀ f g z, ‖Γ f g z‖ ≤ C₂ * (‖f.toEnergy‖ * D g + D f * ‖g.toEnergy‖) * D z) :
    MemLp (fun t => Γ (e t) (u t) - L₂ (e t)) 2 μ ∧
      eLpNorm (fun t => Γ (e t) (u t) - L₂ (e t)) 2 μ ≤
        (2 * ENNReal.ofReal C₂ * ENNReal.ofReal r +
          ENNReal.ofReal C₃ * (μ univ) ^ (1 / 2 : ℝ)) * phaseTimeEnergySize μ e := by
  let E := phaseTimeEnergySize μ e
  let a := E.toReal
  have hEa : ENNReal.ofReal a = E := ENNReal.ofReal_toReal hE
  obtain ⟨heR, he₂⟩ := (phaseTimeEnergySize_eq_le μ e E).mp le_rfl
  obtain ⟨hu₁, hu₂⟩ := (phaseTimeEnergySize_eq_le μ u (ENNReal.ofReal r)).mp huR
  have heR' : ∀ᵐ t ∂μ, ‖(e t).toEnergy‖ ≤ a := by
    filter_upwards [heR] with t ht
    exact ENNReal.le_ofReal_iff_toReal_le enorm_ne_top ENNReal.toReal_nonneg |>.mp
      (hEa.symm ▸ ht) |>.trans_eq (by rfl)
  have huR' : ∀ᵐ t ∂μ, ‖(u t).toEnergy‖ ≤ r := by
    filter_upwards [hu₁] with t ht
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hr] at ht
  obtain ⟨hΓm, hΓb⟩ :=
    memLp_collisionSource_and_eLpNorm_le he hu ENNReal.toReal_nonneg hr hC₂ heR' huR' Γ hΓ
  have hΓ' : eLpNorm (fun t => Γ (e t) (u t)) 2 μ ≤
      2 * ENNReal.ofReal C₂ * ENNReal.ofReal r * E :=
    hΓb.trans (by
      rw [hEa]
      exact (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hu₂)
        (mul_le_mul' le_rfl he₂))).trans_eq (by ring))
  have hL₂m := L₂.comp_memLp' he
  have hL₂p : ∀ᵐ t ∂μ, ‖L₂ (e t)‖ ≤ C₃ * a := by
    filter_upwards [heR'] with t ht
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    exact (hL₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left ht hC₃)
      v.norm_toEnergy_le (norm_nonneg _) (by positivity))
  have hL₂' := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hL₂p
  have hL₂'' : eLpNorm (fun t => L₂ (e t)) 2 μ ≤ ENNReal.ofReal C₃ * (μ univ) ^ (1 / 2 : ℝ) * E := by
    refine hL₂'.trans_eq ?_
    rw [ENNReal.ofReal_mul hC₃, hEa, ENNReal.toReal_ofNat, one_div]
    ring
  refine ⟨hΓm.sub hL₂m, ?_⟩
  have hlm : MemLp (fun t => -L₂ (e t)) 2 μ := hL₂m.neg
  have ht := eLpNorm_add_le (p := (2 : ℝ≥0∞)) hΓm.1 hlm.1 (by norm_num)
  change eLpNorm (fun t => Γ (e t) (u t) + -L₂ (e t)) 2 μ ≤ _ at ht
  have hn : eLpNorm (fun t => -L₂ (e t)) 2 μ = eLpNorm (fun t => L₂ (e t)) 2 μ :=
    eLpNorm_neg (fun t => L₂ (e t)) 2 μ
  rw [hn] at ht
  simpa only [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg] using
    ht.trans ((add_le_add hΓ' hL₂'').trans_eq (by rw [add_mul]))

/-- The next iterate of the frozen scheme can be chosen so that its
difference from the current iterate obeys the zero-data energy bound.
The Hölder estimate for its source is in the same phase energy space. -/
theorem exists_next_frozenCorrection
    {K : CollisionKernel 3} {N M : ℕ} {p : Idx → ℝ} (hp : Antitone p)
    (ht : IsTransportWeight p)
    (P Q : LinearEvolutionData (V N M p) (W K N M p) (H N M p))
    (hT : P.T = Q.T)
    (hPWH : P.incWH = PhaseDissipationSpace.toEnergy)
    (hQWH : Q.incWH = PhaseDissipationSpace.toEnergy)
    (hPι : P.ι = regularizedToEnergy N M p) (hQι : Q.ι = regularizedToEnergy N M p)
    (hPσ : ∀ v z, -P.skewForm v (P.ι z) = ⟪regularizedTransport ht z, P.ι v⟫)
    (hQσ : ∀ v z, -Q.skewForm v (Q.ι z) = ⟪regularizedTransport ht z, Q.ι v⟫)
    (L₁ L₂ : W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (Γ : W K N M p →L[ℝ] W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    {f u : ℝ → W K N M p} {u₀ : H N M p}
    (hf : MemLp f 2 Q.μ) (hu : MemLp u 2 Q.μ)
    (hPb : ∀ t y v, P.gardingForm t y v = L₁ y (P.incVW v) - Γ (f t) y (P.incVW v))
    (hQb : ∀ t y v, Q.gardingForm t y v = L₁ y (Q.incVW v) - Γ (u t) y (Q.incVW v))
    (he : phaseTimeEnergySize Q.μ (u - f) ≠ ⊤)
    {r C₂ C₃ R : ℝ} (hr : 0 ≤ r) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (huR : phaseTimeEnergySize Q.μ u ≤ ENNReal.ofReal r) (hR : Q.backwardRate 0 0 ≤ R)
    (hL₂ : ∀ f z, ‖L₂ f z‖ ≤ C₃ * ‖f.toEnergy‖ * ‖z.toEnergy‖)
    (hΓ : ∀ f g z, ‖Γ f g z‖ ≤ C₂ * (‖f.toEnergy‖ * D g + D f * ‖g.toEnergy‖) * D z)
    (huEq : P.IsWeakSolution u₀ (fun t => -L₂ (f t)) u) :
    ∃ d : Lp (W K N M p) 2 Q.μ, Q.IsWeakSolution u₀ (fun t => -L₂ (u t)) (u + d) ∧
      phaseTimeEnergySize Q.μ d ≤
        ENNReal.ofReal (√(Real.exp (2 * R) / (Q.gardingConst * min 1 Q.gardingConst))) *
          ((2 * ENNReal.ofReal C₂ * ENNReal.ofReal r +
            ENNReal.ofReal C₃ * (Q.μ univ) ^ (1 / 2 : ℝ)) * phaseTimeEnergySize Q.μ (u - f)) := by
  let e := u - f
  let F (t : ℝ) := Γ (e t) (u t) - L₂ (e t)
  obtain ⟨hF, hFb⟩ := collisionCorrectionSource_memLp_le (hu.sub hf) hu he hr hC₂ hC₃
    huR L₂ Γ hL₂ hΓ
  obtain ⟨d, hd, hdb⟩ := exists_zeroData_timeEnergy_le Q hQWH hR (F := F) hF
  refine ⟨d, ?_, hdb.trans (mul_le_mul' le_rfl hFb)⟩
  obtain ⟨hj, hσ⟩ := frozenEvolutionData_sameTests hp ht P Q hPWH hQWH hPι hQι hPσ hQσ
  refine weakSolution_add_correction P Q hT hj (hPWH.trans hQWH.symm) hσ hu (Lp.memLp d)
    ((L₂.comp_memLp' hf).neg) ((L₂.comp_memLp' hu).neg) hF huEq hd ?_
  intro t v
  rw [hQb, hPb, hj]
  simp only [Pi.sub_apply, map_sub, sub_apply, neg_apply, Function.comp_apply, Pi.neg_apply]
  ring

end KineticTheory.Boltzmann.AMUXY.JFA
