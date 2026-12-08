import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.IntegratedEnergy.IntegratedEstimate
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.Evolution.LocalEnergySolution
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.PhysicalTests.EnergyRepresentative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.PhysicalTests.WeakEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Continuation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.GlobalEnergySpace
/-!
# AMUXY AA 2011, Theorem 1.1

Local weak solutions in the fixed-weight collision graph satisfy the integrated estimate
of Proposition 4.1. The continuation argument joins autonomous solution segments and
supplies a single jointly measurable phase-space representative for all finite horizons.
-/
open Filter MeasureTheory PDEResLib Set
open scoped ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
/-- The continuation argument of AA 2011, Theorem 1.1 given the small-data
energy estimate. Each time interval uses the same autonomous local solution equation. -/
theorem globalExistence_hard_of_integratedEnergy {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ)
    {n : ℕ} (hn : 6 ≤ n) {ℓ : ℝ} (hℓ : 3 / 2 + 2 * s + γ < ℓ)
    (hEnergy : HasHardIntegratedEnergyEstimate K n ℓ) :
    ∃ ε > 0, ∀ u₀ : FixedEnergy n ℓ, ‖u₀‖ ≤ ε →
      ∃ (g : ℝ × Phase → ℝ) (u : ℝ → FixedEnergy n ℓ),
        IsGlobalPhysicalWeakSolution K u₀.representative (fun t z => g (t, z)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi 0), (u t).representative =ᵐ[volume] fun z => g (t, z)) ∧
        MemLp u ⊤ (volume.restrict (Ioi 0)) := by
  have hℓ₀ : 0 ≤ ℓ := by linarith [show 0 < γ + 2 * s from hhard]
  obtain ⟨cap, m, M, hcap, hm, hM, E, hComp, hMonotone⟩ := hEnergy
  obtain ⟨c, hc, L₁, L₂, h₁, h₂, _, _, hData⟩ := exists_scaledLinearEvolutionData hK (n := n) hℓ₀
  obtain ⟨P, hT, hInc, _, hι, _, _, hSkew, hForm⟩ := hData (show 0 < (1 : ℝ) by norm_num)
  obtain ⟨C, hC, Γ, hΓ, hΓCore⟩ := exists_scaledFixedCollisionForm hK hhard hn hℓ c hc
  let weight : PhaseWeight 3 3 := fun _ => ContinuousWeight.bracketRpow (Vel 3) ℓ
  let I := derivativeOrders n n
  let W := PhaseDissipationSpace K I (scalePhaseWeight c hc weight)
  let T := scaleDissipationEquiv (K := K) («I» := I) (w := weight) c hc
  let H := PhaseSobolevSpace I (scalePhaseWeight c hc weight)
  let S := scaleEnergyEquiv («I» := I) (w := weight) c hc
  let U := T.symm.toContinuousLinearMap
  let R : W →L[ℝ] FixedEnergy n ℓ := PhaseDissipationSpace.toEnergy.comp U
  let E' (v : H) := E (S.symm v)
  let f (v : W) := Γ v v
  have hAut (t : ℝ) : P.gardingForm t = P.gardingForm 0 := by
    ext u v
    rw [hForm, hForm]
  have hGraph (u : W) : (U u).toEnergy = S.symm u.toEnergy := by
    have he := scaleDissipation_toEnergy c hc (U u)
    change (T (T.symm u)).toEnergy = S ((U u).toEnergy) at he
    rw [T.apply_symm_apply] at he
    exact S.injective (he.symm.trans (S.apply_symm_apply _).symm)
  have hRep (u : W) : u.toEnergy.representative =ᵐ[volume] (U u).toEnergy.representative := by
    have h := scaleEnergy_representative c hc (U u).toEnergy
    change (S (U u).toEnergy).representative =ᵐ[volume] (U u).toEnergy.representative at h
    have he := congrArg S (hGraph u)
    rw [S.apply_symm_apply] at he
    rwa [he] at h
  let cap' := cap / (‖S.symm.toContinuousLinearMap‖ + 1)
  have hcap' : 0 < cap' := div_pos hcap (by positivity)
  have hb (u v w : W) : ‖Γ u v w‖ ≤ C * (‖u.toEnergy‖ * phaseCollisionNorm v +
      phaseCollisionNorm u * ‖v.toEnergy‖) * phaseCollisionNorm w := by
    refine (hΓ u v w).trans ?_
    rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hC)
      (norm_nonneg _)
  obtain ⟨δ, r, hδ, hr, hrcap, hLocal⟩ := exists_semilinearEnergySolution P hInc Γ hC hcap' hb
  let d := δ / (‖S.toContinuousLinearMap‖ + 1)
  have hd : 0 < d := div_pos hδ (by positivity)
  have hLocal' (x : H) (hx : E' x ≤ m * d ^ 2) :
      ∃ u : ℝ → W, MemLp u 2 P.μ ∧ MemLp (f ∘ u) 2 P.μ ∧ P.IsWeakSolution x (f ∘ u) u ∧
        ∀ᵐ t ∂P.μ, E' (P.incWH (u t)) ≤ E' x := by
    have hs : ‖S.symm x‖ ≤ d := (sq_le_sq₀ (norm_nonneg _) hd.le).mp
      (le_of_mul_le_mul_left ((hComp (S.symm x)).1.trans hx) hm)
    have hxδ : ‖x‖ ≤ δ := calc
      _ = ‖S (S.symm x)‖ := by rw [S.apply_symm_apply]
      _ ≤ ‖S.toContinuousLinearMap‖ * d := (S.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
      _ ≤ _ := by dsimp only [d]; rw [← mul_div_assoc]; exact (div_le_iff₀ (by positivity)).2
                    (by linarith)
    obtain ⟨u, hSol, hSize⟩ := hLocal x hxδ
    have hu : MemLp u 2 P.μ := Lp.memLp u
    have hf : MemLp (f ∘ u) 2 P.μ := by
      change MemLp (fun t => Γ (u t) (u t)) 2 P.μ
      simpa only [f, Function.comp_apply, zero_apply, sub_zero] using
        collisionSource_memLp hu hu hr.le hC (show (0 : ℝ) ≤ 0 from le_rfl)
          hSize hSize 0 Γ (fun _ _ => by simp) hb
    have huv : MemLp (U ∘ u) 2 P.μ := U.comp_memLp' hu
    obtain ⟨g, hg, hgv⟩ := exists_fixedJointRepresentative hK hℓ₀ huv
    have hPhysical := fixedWeakSolution_physical hK (hhard.trilinear_range hK) hℓ₀
      c hc P hInc hι hSkew L₁ L₂ Γ h₁ h₂ hΓCore hForm (S.symm x) u hu hf
      (by
        change P.IsWeakSolution (S (S.symm x)) (f ∘ u) u
        rwa [S.apply_symm_apply])
      g hg (hgv.mono fun t ht => (hRep (u t)).trans ht)
    have hSmall : ∀ᵐ t ∂P.μ, ‖(U (u t)).toEnergy‖ ≤ cap := by
      filter_upwards [((phaseTimeEnergySize_eq_le _ _ _).mp hSize).1] with t ht
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hr.le] at ht
      rw [hGraph]
      refine (S.symm.toContinuousLinearMap.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left (ht.trans hrcap) (norm_nonneg _)).trans ?_)
      dsimp only [cap']
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity)).2 (by linarith [hcap.le])
    have he := hMonotone P.T_pos (S.symm x) (U ∘ u) g huv hgv hPhysical hSmall
    exact ⟨u, hu, hf, hSol, he.mono fun t ht => by simpa only [E', hInc, hGraph,
      Function.comp_apply] using ht⟩
  let ε := Real.sqrt (m * d ^ 2 / M)
  refine ⟨ε, Real.sqrt_pos.2 (by positivity), fun u₀ h₀ => ?_⟩
  have hx : E' (S u₀) ≤ m * d ^ 2 := by
    dsimp only [E']
    rw [S.symm_apply_apply]
    refine (hComp u₀).2.trans ((mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr h₀) hM.le).trans_eq ?_)
    rw [Real.sq_sqrt (by positivity), mul_comm, div_mul_cancel₀ _ hM.ne']
  obtain ⟨u, hu, he⟩ := exists_globalWeak_of_localEnergyBound P hAut f E' hLocal' (S u₀) hx
  have huv (t : ℝ) (ht : 0 < t) : MemLp (U ∘ u) 2 (volume.restrict (Ioo 0 t)) :=
    U.comp_memLp' (hu t ht).1
  obtain ⟨g, hg, hgv⟩ := exists_globalFixedJointRepresentative hK hℓ₀ huv
  refine ⟨g, R ∘ u, fun t ht => ?_, ?_, ?_⟩
  · let Q := P.autonomousRetime ht hAut
    obtain ⟨hu₂, hf₂, hSol₂⟩ := hu t ht
    exact fixedWeakSolution_physical hK (hhard.trilinear_range hK) hℓ₀
      c hc Q hInc hι hSkew L₁ L₂ Γ h₁ h₂ hΓCore (fun _ => hForm 0) u₀ u hu₂ hf₂
      hSol₂ g hg ((hgv t ht).mono fun r hr => (hRep (u r)).trans hr)
  · apply ae_restrict_Ioi_of_forall_exists_le
    intro t
    refine ⟨max 1 t, le_max_right _ _, ?_⟩
    exact hgv _ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  · apply memLp_top_of_finiteHorizon_bound (M := Real.sqrt (m * d ^ 2 / m))
    · exact fun t ht => (PhaseDissipationSpace.toEnergy.comp_memLp' (huv t ht)).1
    · intro t ht
      have hs : Ioo 0 t ⊆ Ioi 0 := Ioo_subset_Ioi_self
      have hb := ae_restrict_of_ae_restrict_of_subset hs he
      filter_upwards [hb] with r hr
      have hnorm := (hComp (R (u r))).1
      have hr' : E (R (u r)) ≤ m * d ^ 2 := by
        rw [show R (u r) = S.symm ((u r).toEnergy) from hGraph _]
        exact (show E' (u r).toEnergy ≤ _ from hInc ▸ hr).trans hx
      change ‖R (u r)‖ ≤ _
      refine (Real.le_sqrt (norm_nonneg _) (by positivity)).2 ((le_div_iff₀ hm).2 ?_)
      rw [mul_comm]
      exact hnorm.trans hr'
/-- AMUXY AA 2011, Theorem 1.1. Small initial perturbations at integer Sobolev order
`n ≥ 6` generate a global physical weak solution with uniformly bounded fixed-weight energy.
The bundle `IsPowerLawNonCutoff` reads (1.2) as a positive grazing limit. The weak equation
includes the initial data and holds on each finite horizon. Remark 1.2 refers uniqueness and
non-negativity to ARMA 2011. -/
theorem globalExistence_hard {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ)
    {n : ℕ} (hn : 6 ≤ n) {ℓ : ℝ} (hℓ : 3 / 2 + 2 * s + γ < ℓ) :
    ∃ ε > 0, ∀ u₀ : FixedEnergy n ℓ, ‖u₀‖ ≤ ε →
      ∃ (g : ℝ × Phase → ℝ) (u : ℝ → FixedEnergy n ℓ),
        IsGlobalPhysicalWeakSolution K u₀.representative (fun t z => g (t,z)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi 0), (u t).representative =ᵐ[volume] fun z => g (t,z)) ∧
        MemLp u ⊤ (volume.restrict (Ioi 0)) :=
  globalExistence_hard_of_integratedEnergy hK hhard hn hℓ
    (hasHardIntegratedEnergyEstimate hK hhard hn hℓ)
end KineticTheory.Boltzmann.AMUXY.AA
