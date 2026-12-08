import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.TestEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.MixedLinearized
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.FrozenEnergyBound
/-! # The fixed-weight frozen equation via the linear evolution framework -/
open Filter MeasureTheory PDEResLib Set
open scoped RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => FixedTest
local notation "W" => FixedDissipation
local notation "H" => FixedEnergy
local notation "D" => phaseCollisionNorm
/-- Smallness of the frozen pivot norm absorbs the principal nonlinear
term. Young's inequality puts the remaining term in the time coefficient. -/
private theorem frozenGarding {K : CollisionKernel 3} {n : ℕ} {ℓ A B c : ℝ}
    (hB : 0 ≤ B) (hc : 0 < c) (f u : W K n ℓ) (hf : ‖f.toEnergy‖ ≤ c / (B + 1))
    {l q : ℝ} (hl : 3 * c * D u ^ 2 - A * ‖u.toEnergy‖ ^ 2 ≤ l)
    (hq : ‖q‖ ≤ B * (‖f.toEnergy‖ * D u + D f * ‖u.toEnergy‖) * D u) :
    c * ‖u‖ ^ 2 - frozenGardingCoeff A B c f * ‖u.toEnergy‖ ^ 2 ≤ l - q := by
  have hsmall : B * ‖f.toEnergy‖ ≤ c := by
    have h := (le_div_iff₀ (show 0 < B + 1 by positivity)).mp hf
    nlinarith only [h, norm_nonneg f.toEnergy]
  have hy : B * D f * ‖u.toEnergy‖ * D u ≤
      c * D u ^ 2 + (B ^ 2 / c) * D f ^ 2 * ‖u.toEnergy‖ ^ 2 := by
    have hsq := sq_nonneg (c * D u - B * D f * ‖u.toEnergy‖)
    apply (le_of_mul_le_mul_right ?_ hc)
    rw [add_mul, show (B ^ 2 / c * D f ^ 2 * ‖u.toEnergy‖ ^ 2) * c =
      B ^ 2 * D f ^ 2 * ‖u.toEnergy‖ ^ 2 by field_simp]
    nlinarith only [hsq, sq_nonneg (c * D u), sq_nonneg (B * D f * ‖u.toEnergy‖)]
  have hmain := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (D u))
  have hq' : q ≤ B * ‖f.toEnergy‖ * D u ^ 2 + B * D f * ‖u.toEnergy‖ * D u :=
    (le_abs_self q).trans (hq.trans_eq (by ring))
  have hu : ‖u‖ ^ 2 = ‖u.toEnergy‖ ^ 2 + D u ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 u.coordinates
  rw [hu, frozenGardingCoeff]
  linarith only [hl, hmain, hy, hq']
/-- The fixed-weight test inclusion and adjoint transport form realize
the frozen problem (3.1) as an abstract evolution equation. -/
theorem exists_fixedFrozenData {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ A B c : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c)
    (L : W K n ℓ →L[ℝ] W K n ℓ →L[ℝ] ℝ)
    (Γ : W K n ℓ →L[ℝ] W K n ℓ →L[ℝ] W K n ℓ →L[ℝ] ℝ)
    (hL : ∀ u, 3 * c * D u ^ 2 - A * ‖u.toEnergy‖ ^ 2 ≤ L u u)
    (hΓ : ∀ f u v, ‖Γ f u v‖ ≤ B * (‖f.toEnergy‖ * D u + D f * ‖u.toEnergy‖) * D v)
    {T : ℝ} (hT : 0 < T) {f : ℝ → W K n ℓ} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hsmall : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(f t).toEnergy‖ ≤ c / (B + 1)) :
    ∃ P : LinearEvolutionData (V n ℓ s γ) (W K n ℓ) (H n ℓ),
      P.T = T ∧ P.incWH = PhaseDissipationSpace.toEnergy ∧ P.ι = fixedTestToEnergy n ℓ s γ ∧
      P.gardingConst = c ∧ P.skewConst = frozenTransportBound n n ∧
      P.gardingCoeff = (fun t => frozenGardingCoeff A B c (f t)) ∧
      (∀ v u, -P.skewForm v (P.ι u) = ⟪fixedTransport n ℓ s γ u, P.ι v⟫) ∧
      (∀ t u v, P.gardingForm t u v = L u (P.incVW v) - Γ (f t) u (P.incVW v)) := by
  let X := V n ℓ s γ
  let Y := W K n ℓ
  let μ := volume.restrict (Ioo 0 T)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; finiteness)
  obtain ⟨j, hj⟩ := exists_fixedTestToDissipation hK n ℓ
  obtain ⟨σ, hσ, hσ'⟩ := exists_fixedTransportForm n ℓ s γ
  letI : NormedAddCommGroup (Y →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (Y →L[ℝ] Y →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (Y →L[ℝ] X →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let Q : (Y →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ X Y ℝ).flip j
  let S := ContinuousLinearMap.compL ℝ Y (Y →L[ℝ] ℝ) (X →L[ℝ] ℝ) Q
  let F (t : ℝ) := S (L - Γ (f t))
  let coeff (t : ℝ) := frozenGardingCoeff A B c (f t)
  have hF : MemLp F 2 μ := by
    have hPart (g : Y) : D g ≤ ‖g‖ := WithLp.norm_snd_le _ g.coordinates
    have hNorm (g : Y) : ‖Γ g‖ ≤ 2 * B * ‖g‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro u
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      refine (hΓ g u v).trans ?_
      calc
        _ ≤ B * (‖g‖ * ‖u‖ + ‖g‖ * ‖u‖) * ‖v‖ := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hB) (hPart v) (norm_nonneg _)
            (by positivity)
          · exact mul_le_mul g.norm_toEnergy_le (hPart u) (norm_nonneg _) (norm_nonneg _)
          · exact mul_le_mul (hPart g) u.norm_toEnergy_le (norm_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    have hΓf : MemLp (Γ ∘ f) 2 μ :=
      hf.of_le_mul (c := 2 * B) (Γ.continuous.comp_aestronglyMeasurable hf.1)
        (ae_of_all _ fun t => hNorm (f t))
    have hSub : MemLp ((fun _ : ℝ => L) - Γ ∘ f) 2 μ := (memLp_const L).sub hΓf
    exact S.comp_memLp' hSub
  have hCoeff : Integrable coeff μ := by
    let E : Y →L[ℝ] _ := (WithLp.sndL 2 ℝ _ _).comp
      PhaseDissipationSpace.coordinatesIsometry.toContinuousLinearMap
    have hd : MemLp (fun t => E (f t)) 2 μ := E.comp_memLp' hf
    have hDi := (memLp_two_iff_integrable_sq_norm hd.1).1 hd
    exact (integrable_const _).add (hDi.const_mul _)
  have hj' (v : X) : (j v).toEnergy = fixedTestToEnergy n ℓ s γ v :=
    congrArg (fun l : X →L[ℝ] H n ℓ => l v) hj
  let P : LinearEvolutionData X Y (H n ℓ) :=
    { T := T
      T_pos := hT
      incVW := j
      incWH := PhaseDissipationSpace.toEnergy
      injective := hj ▸ fixedTestToEnergy_injective n ℓ s γ
      denseRange := hj ▸ denseRange_fixedTestToEnergy n ℓ s γ
      skewForm := σ
      skewConst := frozenTransportBound n n
      skewConst_nonneg := frozenTransportBound_nonneg n n
      abs_skewForm_self_le := fun v => by rw [hj']; exact hσ v
      gardingForm := F
      memLp_gardingForm := hF
      gardingConst := c
      gardingConst_pos := hc
      gardingCoeff := coeff
      integrableOn_gardingCoeff := hCoeff
      gardingCoeff_nonneg := ae_of_all _ fun _ =>
        add_nonneg (add_nonneg hA hc.le) (by positivity)
      garding := hsmall.mono fun t ht v => frozenGarding hB hc (f t) (j v) ht
        (hL (j v)) (hΓ (f t) (j v) (j v)) }
  refine ⟨P, rfl, rfl, hj, rfl, rfl, rfl, ?_, fun _ _ _ => rfl⟩
  intro v u
  change -σ v ((j u).toEnergy) = ⟪fixedTransport n ℓ s γ u, (j v).toEnergy⟫
  rw [hj', hj']
  exact hσ' v u
/-- The frozen solver with the second linearized source. The hypotheses
are the two form estimates used for the Gårding step in Theorem 3.5. -/
theorem exists_fixedFrozenSolution {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ A B c : ℝ} (hℓ : 0 ≤ ℓ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c)
    (L : W K n ℓ →L[ℝ] W K n ℓ →L[ℝ] ℝ)
    (Γ : W K n ℓ →L[ℝ] W K n ℓ →L[ℝ] W K n ℓ →L[ℝ] ℝ)
    (hL : ∀ u, 3 * c * D u ^ 2 - A * ‖u.toEnergy‖ ^ 2 ≤ L u u)
    (hΓ : ∀ f u v, ‖Γ f u v‖ ≤ B * (‖f.toEnergy‖ * D u + D f * ‖u.toEnergy‖) * D v)
    {T : ℝ} (hT : 0 < T) {f : ℝ → W K n ℓ} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hsmall : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(f t).toEnergy‖ ≤ c / (B + 1))
    (u₀ : H n ℓ) :
    ∃ M : H n ℓ →L[ℝ] H n ℓ →L[ℝ] ℝ,
      (∀ a b : smoothCollisionCore,
        M (smoothEnergyLinear (derivativeOrders n n) (fun _ => ℓ) a)
          (smoothEnergyLinear (derivativeOrders n n) (fun _ => ℓ) b) =
        ∑ j : PhaseDerivativeIndex (derivativeOrders n n),
          FixedCollisionInput.second.energyComponentCore hK j.val ℓ a b) ∧
      ∃ P : LinearEvolutionData (V n ℓ s γ) (W K n ℓ) (H n ℓ),
        P.T = T ∧ P.incWH = PhaseDissipationSpace.toEnergy ∧ P.gardingConst = c ∧
        (∀ t u v, P.gardingForm t u v = L u (P.incVW v) - Γ (f t) u (P.incVW v)) ∧
        let F (t : ℝ) : StrongDual ℝ (W K n ℓ) :=
          -((M (f t).toEnergy).comp PhaseDissipationSpace.toEnergy)
        ∃ u : Lp (W K n ℓ) 2 P.μ, P.IsWeakSolution u₀ F u ∧
          (∀ᵐ t ∂P.μ, ‖(u t).toEnergy‖ ^ 2 ≤ P.energyBound u₀ F) ∧
          c * (∫ t in Ioo 0 T, ‖u t‖ ^ 2) ≤ P.energyBound u₀ F := by
  obtain ⟨M, hM⟩ := exists_mixedFixedEnergyForm hK (n := n) hℓ
  obtain ⟨P, hPT, hPWH, _, hcP, _, _, _, hPF⟩ :=
    exists_fixedFrozenData hK hA hB hc L Γ hL hΓ hT hf hsmall
  let E : W K n ℓ →L[ℝ] H n ℓ := PhaseDissipationSpace.toEnergy
  let R : (H n ℓ →L[ℝ] ℝ) →L[ℝ] W K n ℓ →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ (W K n ℓ) (H n ℓ) ℝ).flip E
  have hF : MemLp (fun t => -((M (f t).toEnergy).comp E)) 2 P.μ := by
    change MemLp _ 2 (volume.restrict (Ioo 0 P.T))
    rw [hPT]
    exact ((R.comp (M.comp E)).comp_memLp' hf).neg
  obtain ⟨u, hu, hE, hD⟩ := P.exists_weak_solution u₀ hF
  refine ⟨M, hM, P, hPT, hPWH, hcP, hPF, u, hu, ?_, ?_⟩
  · simpa only [hPWH] using hE
  · simpa only [hcP, hPT] using hD
end KineticTheory.Boltzmann.AMUXY.AA
