import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.VelocityGraphSections
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.PhysicalEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedPhase.FixedBackgroundPhase
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalNorms
import PDEResearchLib.KineticTheory.Boltzmann.MacroMicro.PolynomialBasis
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-!
# The two undifferentiated linearized forms on the phase graph

The linearized operators `L₁ g = −Γ(μ^{1/2}, g)` and `L₂ g = −Γ(g, μ^{1/2})` are the global
collision form of Theorem 1.2 with one input fixed to the Maxwellian `μ^{1/2}`. This file builds
their phase-space forms `(L₁ u, v)_{L²(ℝ⁶)}` and `(L₂ u, v)_{L²(ℝ⁶)}` on the ordinary phase
collision graph by integrating the continuous velocity forms over position, and identifies them with
the physical weak pairings on measurable representatives. These are the linear terms of the physical
weak equation of (1.3).

## Main results

* `spatialFixedInputForm`, `spatialFixedInputCLM`: the integrated fixed-input forms.
* `continuous_spatialFixedInputForm_left`, `continuous_spatialFixedInputForm_right`: continuity in
  each argument.
* `spatialFixedInputForm_eq_physical`: agreement with the physical pairing.
* `integrable_spatialPhysicalFixedPairing`: integrability in position.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "D" => VelocityDissipationSpace
local notation "P" => PlainCollisionGraph
local notation "X" => fun K => Lp (D K) 2 (volume : Measure V)

/-- The Maxwellian square root `μ^{1/2}` as a Schwartz function, taken from the macroscopic moment
basis. -/
private def maxwellianSchwartz : 𝓢(V, ℝ) :=
  macroMomentSchwartz (.inr (.inr (.inr (.inr ()))))

/-- The Schwartz function `maxwellianSchwartz` is `v ↦ √μ(v)`. -/
private theorem maxwellianSchwartz_apply (v : V) :
    maxwellianSchwartz v = Real.sqrt (stdMaxwellian 3 v) := by
  rw [maxwellianSchwartz, macroMomentSchwartz_apply, Real.sqrt_eq_rpow]
  simp [macroMomentPolynomial]

/-- The bilinear velocity form obtained from a trilinear form `B` by fixing its first input to `q`.
-/
private def fixedFirstVelocityForm {K : CollisionKernel 3}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => D K) ℝ) (q : D K) :
    D K →L[ℝ] D K →L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ (D K) ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (B.curryLeft q).curryLeft

/-- Evaluation of `fixedFirstVelocityForm`: `(u, v) ↦ B(q, u, v)`. -/
private theorem fixedFirstVelocityForm_apply {K : CollisionKernel 3}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => D K) ℝ) (q u v : D K) :
    fixedFirstVelocityForm B q u v = B ![q, u, v] := by
  simp only [fixedFirstVelocityForm, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryLeft_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The velocity forms of the two linearized operators: `−B(μ^{1/2}, u, v)` for `L₁` and
`−B(u, μ^{1/2}, v)` for `L₂`, where `B` is the global collision form of Theorem 1.2. -/
private def fixedVelocityForm {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (side : FixedCollisionInput) :
    D K →L[ℝ] D K →L[ℝ] ℝ :=
  let q := hK.schwartzToVelocityDissipation maxwellianSchwartz
  let B := hK.globalCollisionForm hγ
  match side with
  | .first => -fixedFirstVelocityForm B q
  | .second => -fixedFirstVelocityForm (B.domDomCongr (Equiv.swap 0 1)) q

/-- Evaluation of `fixedVelocityForm` in terms of the global collision form. -/
private theorem fixedVelocityForm_apply {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (side : FixedCollisionInput) (u v : D K) :
    let q := hK.schwartzToVelocityDissipation maxwellianSchwartz
    fixedVelocityForm hK hγ side u v =
      -(hK.globalCollisionForm hγ) (match side with
        | .first => ![q, u, v]
        | .second => ![u, q, v]) := by
  intro q
  cases side <;> simp only [fixedVelocityForm, neg_apply, fixedFirstVelocityForm_apply]
  case first => rfl
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  apply congrArg (fun z : Fin 3 → D K => -(hK.globalCollisionForm hγ) z)
  funext i
  fin_cases i <;> rfl

/-- The operator `E → E` obtained from a bounded map `E → E*` by the Riesz isomorphism. -/
private def dualRieszMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (B : E →L[ℝ] StrongDual ℝ E) : E →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp B

/-- Pairing the pointwise Riesz operator in `L²(ℝ³_x; E)` is the spatial integral of the bilinear
form `B(u(x), v(x))`. -/
private theorem inner_compLp_dualRieszMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (B : E →L[ℝ] StrongDual ℝ E)
    (u v : Lp E 2 (volume : Measure V)) :
    ⟪((dualRieszMap B).compLpL 2 volume) u, v⟫ = ∫ x : V, B (u x) (v x) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(dualRieszMap B).coeFn_compLpL (p := 2) u] with x hx
  rw [hx]
  exact InnerProductSpace.toDual_symm_apply

/-- The undifferentiated linearized phase form is obtained by integrating
the continuous velocity form with one fixed Maxwellian input. -/
def spatialFixedInputForm {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (side : FixedCollisionInput)
    (u v : P K) : ℝ :=
  let S := plainGraphSections K
  let B := dualRieszMap (fixedVelocityForm hK hγ side)
  ⟪(B.compLpL 2 volume) (S u), S v⟫

/-- The bilinear form `(u, v) ↦ ⟨A u, B v⟩` obtained by pulling back the inner product. -/
private def innerPullback {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A B : E →L[ℝ] F) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ (E := F)).bilinearComp A B

/-- The fixed-input phase form bundled as a bounded bilinear map. -/
def spatialFixedInputCLM {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (side : FixedCollisionInput) : P K →L[ℝ] P K →L[ℝ] ℝ := by
  let S : P K →L[ℝ] X K := (plainGraphSections K).toContinuousLinearMap
  let B : X K →L[ℝ] X K := (dualRieszMap (fixedVelocityForm hK hγ side)).compLpL 2 volume
  exact innerPullback (F := X K) (B.comp S) S

/-- The bundled form evaluates to `spatialFixedInputForm`. -/
theorem spatialFixedInputCLM_apply {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (side : FixedCollisionInput) (u v : P K) :
    spatialFixedInputCLM hK hγ side u v = spatialFixedInputForm hK hγ side u v :=
  rfl

/-- The fixed-input phase form is continuous in its first argument. -/
theorem continuous_spatialFixedInputForm_left {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (side : FixedCollisionInput) (v : P K) :
    Continuous (fun u => spatialFixedInputForm hK hγ side u v) := by
  let B : X K →L[ℝ] X K := (dualRieszMap (fixedVelocityForm hK hγ side)).compLpL 2 volume
  have h₁ : Continuous (fun u : P K => B (plainGraphSections K u)) :=
    B.continuous.comp (plainGraphSections K).continuous
  have h₂ : Continuous (fun _ : P K => plainGraphSections K v) := continuous_const
  exact h₁.inner (𝕜 := ℝ) h₂

/-- The fixed-input phase form is continuous in its second argument. -/
theorem continuous_spatialFixedInputForm_right {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (side : FixedCollisionInput) (u : P K) :
    Continuous (fun v => spatialFixedInputForm hK hγ side u v) := by
  let B : X K →L[ℝ] X K := (dualRieszMap (fixedVelocityForm hK hγ side)).compLpL 2 volume
  have h₁ : Continuous (fun _ : P K => B (plainGraphSections K u)) := continuous_const
  exact h₁.inner (𝕜 := ℝ) (plainGraphSections K).continuous

/-- The fixed-input phase form is the spatial integral of the velocity form applied to the velocity
graph sections of the two inputs. -/
private theorem spatialFixedInputForm_eq_integral {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (side : FixedCollisionInput) (u v : P K) :
    spatialFixedInputForm hK hγ side u v = ∫ x : V,
      fixedVelocityForm hK hγ side (velocitySlice K u.toEnergy.representative x)
        (velocitySlice K v.toEnergy.representative x) := by
  unfold spatialFixedInputForm
  rw [inner_compLp_dualRieszMap]
  apply integral_congr_ae
  filter_upwards [plainGraphSections_ae u, plainGraphSections_ae v] with x hu hv
  rw [hu, hv]

/-- The fixed-input integrand agrees with the physical velocity pairing almost everywhere. -/
private theorem spatialFixedInputIntegrand_eq_ae {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (side : FixedCollisionInput) (u v : P K) {f h : Phase → ℝ}
    (hf : Measurable f) (hh : Measurable h)
    (hu : u.toEnergy.representative =ᵐ[volume] f) (hv : v.toEnergy.representative =ᵐ[volume] h) :
    let q (z : Phase) := Real.sqrt (stdMaxwellian 3 z.2)
    ∀ᵐ x ∂(volume : Measure V),
      fixedVelocityForm hK hγ side (velocitySlice K u.toEnergy.representative x)
        (velocitySlice K v.toEnergy.representative x) =
      -(match side with
        | .first => collisionForm K (fun w => q (x, w)) (fun w => f (x, w)) (fun w => h (x, w))
        | .second =>
          collisionForm K (fun w => f (x, w)) (fun w => q (x, w)) (fun w => h (x, w))) := by
  intro q
  have hI (p : P K) : MemLp p.toEnergy.representative 2 volume := by
    rw [← plainCollisionGraph_component_eq p ⟨0, (derivativeOrders 0 0).zero_mem⟩]
    exact Lp.memLp _
  have hD (p : P K) : sliceDissipation K p.toEnergy.representative ≠ ⊤ := by
    rw [sliceDissipation_plainRepresentative]
    finiteness
  have hS (p : P K) {g : Phase → ℝ} (he : p.toEnergy.representative =ᵐ[volume] g) :
      ∀ᵐ x ∂(volume : Measure V),
        ((velocitySlice K p.toEnergy.representative x).toL2 : V → ℝ) =ᵐ[volume]
          fun w => g (x, w) := by
    have hG : ∀ᵐ x ∂(volume : Measure V),
        (fun w => p.toEnergy.representative (x, w)) =ᵐ[volume] fun w => g (x, w) :=
      Measure.ae_ae_of_ae_prod he
    filter_upwards [ae_velocitySlice_toL2_ae_eq (hI p)
      (memLp_sliceCollisionVector_of_sliceDissipation (measurable_plainRepresentative p) (hD p)),
      hG] with x hx hx'
    exact hx.trans hx'
  have hm : Measurable (fun w : V => Real.sqrt (stdMaxwellian 3 w)) :=
    (Real.continuous_sqrt.comp continuous_maxwellian).measurable
  let Q := hK.schwartzToVelocityDissipation maxwellianSchwartz
  have hq : (Q.toL2 : V → ℝ) =ᵐ[volume] fun w => Real.sqrt (stdMaxwellian 3 w) :=
    (maxwellianSchwartz.coeFn_toLp 2).trans (ae_of_all _ maxwellianSchwartz_apply)
  filter_upwards [hS u hu, hS v hv] with x hx hy
  rw [fixedVelocityForm_apply]
  cases side <;> apply congrArg Neg.neg
  · exact hK.globalCollisionForm_eq_of_ae hγ ![Q, _, _]
      (f := ![fun w => q (x, w), fun w => f (x, w), fun w => h (x, w)])
      (fun i => by fin_cases i <;> first | exact hm | exact hf.comp (by fun_prop) |
        exact hh.comp (by fun_prop))
      (fun i => by fin_cases i <;> first | exact hq | exact hx | exact hy)
  · exact hK.globalCollisionForm_eq_of_ae hγ ![_, Q, _]
      (f := ![fun w => f (x, w), fun w => q (x, w), fun w => h (x, w)])
      (fun i => by fin_cases i <;> first | exact hm | exact hf.comp (by fun_prop) |
        exact hh.comp (by fun_prop))
      (fun i => by fin_cases i <;> first | exact hq | exact hx | exact hy)

/-- Both continuous linearized phase forms equal their physical weak
pairings on measurable representatives of the phase graph. -/
theorem spatialFixedInputForm_eq_physical {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (side : FixedCollisionInput) (u v : P K) {f h : Phase → ℝ}
    (hf : Measurable f) (hh : Measurable h)
    (hu : u.toEnergy.representative =ᵐ[volume] f) (hv : v.toEnergy.representative =ᵐ[volume] h) :
    let q (z : Phase) := Real.sqrt (stdMaxwellian 3 z.2)
    spatialFixedInputForm hK hγ side u v =
      -(match side with
        | .first => physicalPhaseCollision K q f h
        | .second => physicalPhaseCollision K f q h) := by
  intro q
  have he := spatialFixedInputIntegrand_eq_ae hK hγ side u v hf hh hu hv
  rw [spatialFixedInputForm_eq_integral]
  cases side <;> simp only [physicalPhaseCollision, ← integral_neg]
  all_goals exact integral_congr_ae he

/-- Both fixed-input velocity pairings are integrable in position for
measurable representatives of the ordinary phase collision graph. -/
theorem integrable_spatialPhysicalFixedPairing {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (side : FixedCollisionInput) (u v : P K) {f h : Phase → ℝ}
    (hf : Measurable f) (hh : Measurable h)
    (hu : u.toEnergy.representative =ᵐ[volume] f) (hv : v.toEnergy.representative =ᵐ[volume] h) :
    let q (z : Phase) := Real.sqrt (stdMaxwellian 3 z.2)
    Integrable (fun x : V => match side with
      | .first => collisionForm K (fun w => q (x, w)) (fun w => f (x, w)) (fun w => h (x, w))
      | .second => collisionForm K (fun w => f (x, w)) (fun w => q (x, w)) (fun w => h (x, w)))
      volume := by
  intro q
  let B := dualRieszMap (fixedVelocityForm hK hγ side)
  let U := (B.compLpL 2 volume) (plainGraphSections K u)
  let W := plainGraphSections K v
  refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) U W).neg.congr ?_
  filter_upwards [B.coeFn_compLpL (p := 2) (plainGraphSections K u),
    plainGraphSections_ae u, plainGraphSections_ae v,
    spatialFixedInputIntegrand_eq_ae hK hγ side u v hf hh hu hv] with x hB hU hV h
  change -⟪U x, W x⟫ = _
  change U x = B (plainGraphSections K u x) at hB
  rw [hB, hU, hV]
  exact (congrArg Neg.neg ((InnerProductSpace.toDual_symm_apply).trans h)).trans (neg_neg _)

end KineticTheory.Boltzmann.AMUXY.JFA
