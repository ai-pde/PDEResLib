import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.DissipationSpace
/-! # Equivalent Hilbert norms for positive combinations of derivative energies -/
open Filter MeasureTheory PDEResLib TopologicalSpace
open scoped ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA
local notation "Ix" => PhaseDerivativeIndex
local notation "A" => PhaseMultiIndex 3 3
/-- Multiply each velocity weight by a positive constant. This realizes
a positive combination of derivative energies in the same phase Sobolev construction. -/
def scalePhaseWeight (c : A → ℝ) (hc : ∀ a, 0 < c a) (w : PhaseWeight 3 3) :
    PhaseWeight 3 3 :=
  fun a =>
    { toFun := fun v => c a * w a v
      continuousOn := (w a).continuousOn.const_mul (c a)
      pos := fun v hv => mul_pos (hc a) ((w a).pos v hv) }
private def scaleComponents {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ a, NormedAddCommGroup (E a)] [∀ a, NormedSpace ℝ (E a)] (c : ι → ℝ) :
    PiLp 2 E →L[ℝ] PiLp 2 E :=
  ((PiLp.continuousLinearEquiv 2 ℝ E).symm : (∀ a, E a) →L[ℝ] PiLp 2 E).comp
    ((ContinuousLinearMap.pi fun a => c a • ContinuousLinearMap.proj a).comp
      (PiLp.continuousLinearEquiv 2 ℝ E).toContinuousLinearMap)
variable {I : PhaseDerivativeSet 3 3} {w : PhaseWeight 3 3}
/-- With weights scaled accordingly, the unweighted representative of
every derivative component is preserved. -/
private theorem scaleComponents_representative (c : A → ℝ) (hc : ∀ a, 0 < c a)
    (u : PhaseSobolevSpace I w) (a : Ix I) :
    phaseComponentRepresentative (scalePhaseWeight c hc w)
      (scaleComponents (fun i : Ix I => c i.val) u.components) a.val =ᵐ[volume]
        phaseComponentRepresentative w u.components a.val := by
  rw [phaseComponentRepresentative_apply _ _ a, phaseComponentRepresentative_apply _ _ a]
  change unweightPhase (scalePhaseWeight c hc w a.val) (c a.val • u.components a) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul (c a.val) (u.components a)] with z hz
  simp only [unweightPhase, hz]
  change (c a.val * w a.val z.2)⁻¹ * (c a.val * u.components a z) =
    (w a.val z.2)⁻¹ * u.components a z
  field_simp [(hc a.val).ne', ((w a.val).pos z.2 (by simp)).ne']
/-- Scale a Sobolev element component by component. The underlying field
and all its distributional derivatives have the same representatives. -/
def scaleEnergy (c : A → ℝ) (hc : ∀ a, 0 < c a) :
    PhaseSobolevSpace I w →L[ℝ] PhaseSobolevSpace I (scalePhaseWeight c hc w) := by
  let T := scaleComponents (E := fun _ : Ix I => PhaseL2 3 3) (fun a => c a.val)
  have hMem (u : PhaseSobolevSpace I w) :
      T u.components ∈ phaseSobolevGraph I (scalePhaseWeight c hc w) := by
    apply (mem_phaseSobolevGraph_iff _ _).2
    intro a i ha
    have hBase := (mem_phaseSobolevGraph_iff _ _).1 u.ofGraph.property
    have ha₀ := I.downward_closed
      (le_add_of_nonneg_right (show 0 ≤ (Pi.single i 1 : A) from fun _ => Nat.zero_le _)) ha
    refine (hBase a i ha).congr_ae ?_ ?_
    · simpa only [Opens.coe_top, Measure.restrict_univ, PhaseSobolevSpace.components, T] using
        (scaleComponents_representative c hc u ⟨a, ha₀⟩).symm
    · simpa only [Opens.coe_top, Measure.restrict_univ, PhaseSobolevSpace.components, T] using
        (scaleComponents_representative c hc u ⟨_, ha⟩).symm
  let L : PhaseSobolevSpace I w →ₗ[ℝ] PhaseSobolevSpace I (scalePhaseWeight c hc w) :=
    { toFun := fun u => ⟨⟨T u.components, hMem u⟩⟩
      map_add' := fun u v => PhaseSobolevSpace.components_injective (T.map_add _ _)
      map_smul' := fun r u => PhaseSobolevSpace.components_injective (T.map_smul _ _) }
  exact L.mkContinuous ‖T‖ fun u => T.le_opNorm u.components
/-- The scaled Sobolev norm uses the scaled coordinates. -/
theorem scaleEnergy_component (c : A → ℝ) (hc : ∀ a, 0 < c a)
    (u : PhaseSobolevSpace I w) (a : Ix I) :
    (scaleEnergy c hc u).components a = c a.val • u.components a := rfl
/-- Changing the coefficients in the energy sum keeps the same physical field. -/
theorem scaleEnergy_representative (c : A → ℝ) (hc : ∀ a, 0 < c a)
    (u : PhaseSobolevSpace I w) :
    (scaleEnergy c hc u).representative =ᵐ[volume] u.representative :=
  scaleComponents_representative c hc u ⟨0, I.zero_mem⟩
private theorem phaseCollisionVector_scale (r : ℝ) (f : Phase → ℝ) (x : PhaseCollision) :
    phaseCollisionVector (r • f) x = r • phaseCollisionVector f x := by
  apply WithLp.ofLp_injective
  apply Prod.ext <;> simp [phaseCollisionVector, smul_eq_mul] <;> ring
/-- The same coefficients scale the collision graph because its increments
are linear in each component. -/
def scaleDissipation {K : CollisionKernel 3} (c : A → ℝ) (hc : ∀ a, 0 < c a) :
    PhaseDissipationSpace K I w →L[ℝ] PhaseDissipationSpace K I (scalePhaseWeight c hc w) := by
  let Y := PiLp 2 (fun _ : Ix I => CollisionL2 K)
  let D := scaleComponents (E := fun _ : Ix I => CollisionL2 K) (fun a => c a.val)
  let H := PhaseSobolevSpace I w
  let H' := PhaseSobolevSpace I (scalePhaseWeight c hc w)
  let T : WithLp 2 (H × Y) →L[ℝ] WithLp 2 (H' × Y) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ H' Y).symm.toContinuousLinearMap).comp
      (((scaleEnergy c hc).comp (WithLp.fstL 2 ℝ H Y)).prod
        (D.comp (WithLp.sndL 2 ℝ H Y)))
  have hMem (u : PhaseDissipationSpace K I w) :
      T u.coordinates ∈ phaseDissipationGraph K I (scalePhaseWeight c hc w) := by
    intro a
    change ⇑(c a.val • u.coordinates.snd a) =ᵐ[phaseCollisionMeasure K]
      phaseCollisionVector (c a.val • u.toEnergy.components a : PhaseL2 3 3)
    have h := phaseCollisionVector_congr_ae K
      (Lp.coeFn_smul (c a.val) (u.toEnergy.components a))
    filter_upwards [Lp.coeFn_smul (c a.val) (u.coordinates.snd a), u.ofGraph.property a, h]
      with x hx hu hV
    exact hx.trans ((congrArg (c a.val • ·) hu).trans
      ((phaseCollisionVector_scale _ _ _).symm.trans hV.symm))
  let L : PhaseDissipationSpace K I w →ₗ[ℝ]
      PhaseDissipationSpace K I (scalePhaseWeight c hc w) :=
    { toFun := fun u => ⟨⟨T u.coordinates, hMem u⟩⟩
      map_add' := fun u v => PhaseDissipationSpace.coordinatesIsometry.injective (T.map_add _ _)
      map_smul' := fun r u => PhaseDissipationSpace.coordinatesIsometry.injective (T.map_smul _ _) }
  exact L.mkContinuous ‖T‖ fun u => T.le_opNorm u.coordinates
/-- Scaling the graph and passing to the pivot commutes with scaling the pivot. -/
theorem scaleDissipation_toEnergy {K : CollisionKernel 3} (c : A → ℝ) (hc : ∀ a, 0 < c a)
    (u : PhaseDissipationSpace K I w) :
    (scaleDissipation c hc u).toEnergy = scaleEnergy c hc u.toEnergy := rfl
/-- Each collision component is rescaled by the same coefficient as its energy component. -/
theorem scaleDissipation_component {K : CollisionKernel 3} (c : A → ℝ) (hc : ∀ a, 0 < c a)
    (u : PhaseDissipationSpace K I w) (a : Ix I) :
    (scaleDissipation c hc u).coordinates.snd a = c a.val • u.coordinates.snd a := rfl
/-- Scaling every coefficient by its reciprocal recovers the starting weight. -/
private theorem scalePhaseWeight_inv (c : A → ℝ) (hc : ∀ a, 0 < c a) :
    scalePhaseWeight (fun a => (c a)⁻¹) (fun a => inv_pos.mpr (hc a))
      (scalePhaseWeight c hc w) = w := by
  funext a
  cases h : w a with
  | mk f hcont hpos =>
    have he : (fun v => (c a)⁻¹ * (c a * f v)) = f := by
      funext v
      rw [← mul_assoc, inv_mul_cancel₀ (hc a).ne', one_mul]
    simp only [scalePhaseWeight, h]
    congr
/-- Coefficient rescaling is a continuous linear equivalence of pivot spaces. -/
def scaleEnergyEquiv (c : A → ℝ) (hc : ∀ a, 0 < c a) :
    PhaseSobolevSpace I w ≃L[ℝ] PhaseSobolevSpace I (scalePhaseWeight c hc w) := by
  let T : PhaseSobolevSpace I w →L[ℝ] PhaseSobolevSpace I (scalePhaseWeight c hc w) :=
    scaleEnergy c hc
  apply ContinuousLinearEquiv.ofBijective T
  · apply LinearMap.ker_eq_bot.mpr
    intro u v h
    apply PhaseSobolevSpace.ext_ae
    exact (scaleEnergy_representative c hc u).symm.trans
      (h ▸ scaleEnergy_representative c hc v)
  · apply LinearMap.range_eq_top.mpr
    intro u
    let v := scaleEnergy (fun a => (c a)⁻¹) (fun a => inv_pos.mpr (hc a)) u
    have hv := scaleEnergy_representative (fun a => (c a)⁻¹) (fun a => inv_pos.mpr (hc a)) u
    let w' := scalePhaseWeight (fun a => (c a)⁻¹) (fun a => inv_pos.mpr (hc a))
      (scalePhaseWeight c hc w)
    have he : w' = w := scalePhaseWeight_inv c hc
    let castEnergy {w₁ w₂ : PhaseWeight 3 3} (h : w₁ = w₂) :
        PhaseSobolevSpace I w₁ → PhaseSobolevSpace I w₂ := by
      subst w₂
      exact id
    have hcst {w₁ w₂ : PhaseWeight 3 3} (h : w₁ = w₂) (f : PhaseSobolevSpace I w₁) :
        (castEnergy h f).representative = f.representative := by subst w₂; rfl
    refine ⟨castEnergy he v, PhaseSobolevSpace.ext_ae
      ((scaleEnergy_representative c hc _).trans ?_)⟩
    rw [hcst]
    exact hv
/-- Coefficient rescaling is a continuous linear equivalence of the
corresponding collision graphs. -/
def scaleDissipationEquiv {K : CollisionKernel 3} (c : A → ℝ) (hc : ∀ a, 0 < c a) :
    PhaseDissipationSpace K I w ≃L[ℝ] PhaseDissipationSpace K I (scalePhaseWeight c hc w) := by
  let T : PhaseDissipationSpace K I w →L[ℝ]
      PhaseDissipationSpace K I (scalePhaseWeight c hc w) := scaleDissipation c hc
  apply ContinuousLinearEquiv.ofBijective T
  · apply LinearMap.ker_eq_bot.mpr
    intro u v h
    apply PhaseDissipationSpace.toEnergy_injective
    exact (scaleEnergyEquiv c hc).injective (congrArg (fun x => x.toEnergy) h)
  · apply LinearMap.range_eq_top.mpr
    intro u
    let v := scaleDissipation (fun a => (c a)⁻¹) (fun a => inv_pos.mpr (hc a)) u
    let w' := scalePhaseWeight (fun a => (c a)⁻¹) (fun a => inv_pos.mpr (hc a))
      (scalePhaseWeight c hc w)
    have he : w' = w := scalePhaseWeight_inv c hc
    let castDissipation {w₁ w₂ : PhaseWeight 3 3} (h : w₁ = w₂) :
        PhaseDissipationSpace K I w₁ → PhaseDissipationSpace K I w₂ := by
      subst w₂
      exact id
    have hcst {w₁ w₂ : PhaseWeight 3 3} (h : w₁ = w₂) (f : PhaseDissipationSpace K I w₁) :
        (castDissipation h f).toEnergy.representative = f.toEnergy.representative := by
      subst w₂
      rfl
    refine ⟨castDissipation he v, PhaseDissipationSpace.toEnergy_injective
      (PhaseSobolevSpace.ext_ae ?_)⟩
    change (scaleDissipation c hc (castDissipation he v)).toEnergy.representative =ᵐ[volume] _
    rw [scaleDissipation_toEnergy]
    exact (scaleEnergy_representative c hc _).trans
      ((EventuallyEq.of_eq (hcst he v)).trans
        (scaleEnergy_representative (fun a => (c a)⁻¹) (fun a => inv_pos.mpr (hc a)) u.toEnergy))
end KineticTheory.Boltzmann.AMUXY.AA
