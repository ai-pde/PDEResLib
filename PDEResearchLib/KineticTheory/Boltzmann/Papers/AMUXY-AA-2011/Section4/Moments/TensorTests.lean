import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Nonlinear.MacroApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Time.TestIdentity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Components.ComponentPairings
/-! # Gaussian tensor tests in the plain collision graph -/
open Filter MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap Topology ContDiff LineDeriv RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "P" => PlainCollisionGraph
local notation "H" => PhaseL2 3 3
/-- An (L^2_x) coefficient times a Schwartz velocity profile has a plain collision graph
realization. Both graph coordinates are tensors. -/
theorem exists_plainCollisionGraph_tensor {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (c : Lp ℝ 2 (volume : Measure V)) (ψ : S) :
    ∃ u : PlainCollisionGraph K,
      u.toEnergy.representative =ᵐ[volume] (fun z : Phase => c z.1 * ψ z.2) := by
  let f (z : Phase) := c z.1 * ψ z.2
  have hf : Measurable f := (((Lp.stronglyMeasurable c).measurable).comp measurable_fst).mul
    (ψ.continuous.measurable.comp measurable_snd)
  have h₂ : MemLp f 2 volume := (Lp.memLp (macroTensorLp c (ψ.toLp 2 volume))).ae_eq
    (macroTensorLp_scalar_ae c ψ)
  have hD : sliceDissipation K f ≠ ⊤ := by
    rw [sliceDissipation_eq_eLpNorm_sq K hf, ← eLpNorm_congr_ae (hK.macroTensorLp_collision_ae c ψ)]
    exact ENNReal.pow_ne_top (Lp.memLp _).eLpNorm_ne_top
  obtain ⟨u, hu, _⟩ := exists_plainCollisionGraph hf h₂ hD
  exact ⟨u, hu⟩
/-- The two stored coordinates of a plain tensor are the tensors of the corresponding
velocity graph coordinates. -/
theorem plainCollisionGraph_tensor_coordinates {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (c : Lp ℝ 2 (volume : Measure V))
    (u : PlainCollisionGraph K) (a : PhaseDerivativeIndex (derivativeOrders 0 0))
    (f : S) (hu : u.toEnergy.representative =ᵐ[volume] fun z : Phase => c z.1 * f z.2) :
    u.toEnergy.components a = macroTensorLp c (f.toLp 2 volume) ∧
      u.coordinates.snd a = macroTensorLp c (hK.schwartzToVelocityDissipation f).val.snd := by
  have h := (EventuallyEq.of_eq (plainCollisionGraph_component_eq u a)).trans hu
  exact ⟨Lp.ext (h.trans (macroTensorLp_scalar_ae c f).symm), Lp.ext
    ((u.ofGraph.property a).trans ((phaseCollisionVector_congr_ae K h).trans
      (hK.macroTensorLp_collision_ae c f).symm))⟩
/-- The plain graph lift of a fixed spatial coefficient is continuous in its Schwartz velocity
profile. Compact velocity approximants therefore converge on the actual energy-test domain. -/
theorem tendsto_plainCollisionGraph_tensor {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (c : Lp ℝ 2 (volume : Measure V))
    {ψ : S} {ψₙ : ℕ → S} (hψ : Tendsto ψₙ atTop (𝓝 ψ))
    {v : PlainCollisionGraph K} {vₙ : ℕ → PlainCollisionGraph K}
    (hv : v.toEnergy.representative =ᵐ[volume] (fun z : Phase => c z.1 * ψ z.2))
    (hvₙ : ∀ n, (vₙ n).toEnergy.representative =ᵐ[volume] fun z : Phase => c z.1 * ψₙ n z.2) :
    Tendsto vₙ atTop (𝓝 v) := by
  apply tendsto_graph_of_coordinates
  · intro a
    have h := ((continuous_macroTensorLp (μ := (volume : Measure V))
      (ν := (volume : Measure V)) (E := ℝ)).comp
      ((continuous_const (y := c)).prodMk
        (SchwartzMap.toLpCLM ℝ ℝ 2 volume).continuous)).tendsto ψ
    refine (h.comp hψ).congr' ?_ |>.trans_eq
      (congrArg 𝓝 (plainCollisionGraph_tensor_coordinates hK c v a ψ hv).1.symm)
    exact Eventually.of_forall fun n =>
      (plainCollisionGraph_tensor_coordinates hK c (vₙ n) a (ψₙ n) (hvₙ n)).1.symm
  · intro a
    have h := ((continuous_macroTensorLp (μ := (volume : Measure V))
      (ν := K.collisionMeasure)).comp
      ((continuous_const (y := c)).prodMk
        hK.continuous_schwartzVelocityCollisionCoordinate)).tendsto ψ
    refine (h.comp hψ).congr' ?_ |>.trans_eq
      (congrArg 𝓝 (plainCollisionGraph_tensor_coordinates hK c v a ψ hv).2.symm)
    exact Eventually.of_forall fun n =>
      (plainCollisionGraph_tensor_coordinates hK c (vₙ n) a (ψₙ n) (hvₙ n)).2.symm
set_option maxHeartbeats 1600000 in
/-- The free transport of compact tensor approximants converges in the ordinary phase pivot.
Differentiation acts only on the spatial factor and velocity multiplication acts on the
Schwartz factor. -/
theorem tendsto_tensorTest_transport {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (c : S) (hc : HasCompactSupport c)
    {ψ : S} {ψₙ : ℕ → S} (hψ : Tendsto ψₙ atTop (𝓝 ψ))
    (hcₙ : ∀ n, HasCompactSupport (ψₙ n)) :
    let e (i : Fin 3) := EuclideanSpace.single i (1 : ℝ)
    let f (p : S) : H := ∑ i : Fin 3, macroTensorLp ((∂_{e i} c).toLp 2 volume)
      ((velocityCoordinateTest i p).toLp 2 volume)
    Tendsto (fun n => plainFieldL2 K (hK.smoothGraphLinear 0 0 0
      (phaseTransportCore (compactPhaseTensor c (ψₙ n) hc (hcₙ n))))) atTop (𝓝 (f ψ)) := by
  intro e f
  have hF : Continuous f := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact continuous_macroTensorLp.comp
      ((continuous_const (y := (∂_{e i} c).toLp 2 volume)).prodMk
        ((SchwartzMap.toLpCLM ℝ ℝ 2 volume).continuous.comp
          (SchwartzMap.smulLeftCLM ℝ (fun v : V => v i)).continuous))
  refine ((hF.tendsto ψ).comp hψ).congr fun n => ?_
  let p := ψₙ n
  let t := compactPhaseTensor c p hc (hcₙ n)
  apply Lp.ext
  rw [plainFieldL2_representative]
  refine EventuallyEq.trans ?_ (hK.smoothGraphLinear_spec 0 0 0 (phaseTransportCore t)).1.symm
  let C (i : Fin 3) := (∂_{e i} c).toLp 2 volume
  let v (i : Fin 3) := macroTensorLp (C i) ((velocityCoordinateTest i p).toLp 2 volume)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ v,
    ae_all_iff.mpr (fun i => macroTensorLp_scalar_ae (C i) (velocityCoordinateTest i p)),
    ae_all_iff.mpr (fun i => Measure.quasiMeasurePreserving_fst.ae_eq
      ((∂_{e i} c).coeFn_toLp 2 volume))] with z hz hv hC
  change (∑ i, v i) z = (phaseTransportCore t).val z
  rw [hz, phaseTransportCore_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hC' : C i z.1 = (∂_{e i} c) z.1 := hC i
  have hd := fderiv_smoothPhaseDerivatives t.property.1 0 (.inl i) z
  rw [smoothPhaseDerivatives_zero, zero_add] at hd
  rw [hv i, hC', velocityCoordinateTest_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, ← hd]
  change _ = z.2 i * fderiv ℝ (schwartzTensor c p) z (phaseDirection (.inl i))
  rw [fderiv_schwartzTensor]
  simp only [phaseDirection, Sum.elim_inl, map_zero, mul_zero, add_zero]
  ring
/-- The integrated scalar transport equation is closed under convergence of the graph tests
and convergence of their free transport in phase L². -/
theorem tensorEquation_of_graphLimits {K : CollisionKernel 3} {T : ℝ} {u : ℝ → H}
    {F : ℝ → StrongDual ℝ (P K)} {u₀ : H} {η : ℝ → ℝ}
    (hη : ContDiff ℝ 1 η)
    (hu : IntegrableOn u (Set.Ioo 0 T)) (hF : IntegrableOn F (Set.Ioo 0 T))
    {v : P K} {vₙ : ℕ → P K} {w : H} {wₙ : ℕ → H}
    (hv : Tendsto vₙ atTop (𝓝 v)) (hw : Tendsto wₙ atTop (𝓝 w))
    (hEq : ∀ n, -(∫ t in Set.Ioo 0 T, ⟪u t, plainFieldL2 K (vₙ n)⟫ * deriv η t) =
      η 0 * ⟪u₀, plainFieldL2 K (vₙ n)⟫ + ∫ t in Set.Ioo 0 T,
        (F t (vₙ n) + ⟪u t, wₙ n⟫) * η t) :
    -(∫ t in Set.Ioo 0 T, ⟪u t, plainFieldL2 K v⟫ * deriv η t) =
      η 0 * ⟪u₀, plainFieldL2 K v⟫ + ∫ t in Set.Ioo 0 T, (F t v + ⟪u t, w⟫) * η t := by
  let ν := volume.restrict (Set.Ioo 0 T)
  let U := ∫ t, η t • u t ∂ν
  let U' := ∫ t, deriv η t • u t ∂ν
  let B := ∫ t, η t • F t ∂ν
  have hηd := (contDiff_one_iff_deriv.1 hη).2
  have hI {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
      (hf : IntegrableOn f (Set.Ioo 0 T)) {g : ℝ → ℝ} (hg : Continuous g) :
      Integrable (fun t => g t • f t) ν :=
    IntegrableOn.continuousOn_smul_of_subset hg.continuousOn hf isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self
  have hLeft (x : H) : (∫ t, ⟪u t, x⟫ * deriv η t ∂ν) = ⟪U', x⟫ := by
    let A := (innerSL ℝ).flip x
    have he := A.integral_comp_comm (hI hu hηd)
    simpa only [U', A, ContinuousLinearMap.flip_apply, innerSL_apply_apply, inner_smul_left,
      RCLike.conj_to_real, mul_comm] using he
  have hRight (v : P K) (x : H) : (∫ t, (F t v + ⟪u t, x⟫) * η t ∂ν) = B v + ⟪U, x⟫ := by
    let A := (innerSL ℝ).flip x
    let C := ContinuousLinearMap.apply ℝ ℝ v
    have h₁ := C.integral_comp_comm (hI hF hη.continuous)
    have h₂ := A.integral_comp_comm (hI hu hη.continuous)
    have h₁' := C.integrable_comp (hI hF hη.continuous)
    have h₂' := A.integrable_comp (hI hu hη.continuous)
    have h := integral_add h₁' h₂'
    simp only [C, A, ContinuousLinearMap.apply_apply, ContinuousLinearMap.flip_apply,
      innerSL_apply_apply, smul_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real] at h h₁ h₂
    simpa only [B, U, ← h₁, ← h₂, mul_add, add_mul, mul_comm (η _)] using h
  have he (n : ℕ) : -⟪U', plainFieldL2 K (vₙ n)⟫ =
      η 0 * ⟪u₀, plainFieldL2 K (vₙ n)⟫ + B (vₙ n) + ⟪U, wₙ n⟫ := by
    have h := hEq n
    rw [hLeft, hRight, ← add_assoc] at h
    exact h
  have hv' := ((plainFieldL2 K).continuous.tendsto v).comp hv
  have hL := ((tendsto_const_nhds (x := U')).inner (𝕜 := ℝ) hv').neg
  have hR := ((((tendsto_const_nhds (x := u₀)).inner (𝕜 := ℝ) hv').const_mul
    (η 0)).add ((B.continuous.tendsto v).comp hv)).add
      ((tendsto_const_nhds (x := U)).inner (𝕜 := ℝ) hw)
  rw [hLeft, hRight, ← add_assoc]
  exact tendsto_nhds_unique (hL.congr he) hR
/-- A compact spatial test times a Schwartz velocity moment can be used in the scalar transport
equation with the same time source and initial value as the compact phase tests. -/
theorem testedTransport_tensor {K : CollisionKernel 3} {s γ T : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {u : ℝ → H} {F : ℝ → StrongDual ℝ (P K)} (u₀ : H)
    (hu : IntegrableOn u (Ioo 0 T)) (hF : IntegrableOn F (Ioo 0 T))
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    (hEq : ∀ φ : smoothCollisionCore,
      let v := hK.smoothGraphLinear 0 0 0 φ
      let w := plainFieldL2 K (hK.smoothGraphLinear 0 0 0 (phaseTransportCore φ));
      -(∫ t in Ioo 0 T, ⟪u t, plainFieldL2 K v⟫ * deriv η t) =
        η 0 * ⟪u₀, plainFieldL2 K v⟫ + ∫ t in Ioo 0 T, (F t v + ⟪u t, w⟫) * η t)
    (c : S) (hc : HasCompactSupport c) (ψ : S) :
    let e (i : Fin 3) := EuclideanSpace.single i (1 : ℝ)
    let w : H := ∑ i : Fin 3, macroTensorLp ((∂_{e i} c).toLp 2 volume)
      ((velocityCoordinateTest i ψ).toLp 2 volume)
    ∃ v : P K,
      v.toEnergy.representative =ᵐ[volume] (fun z : Phase => c z.1 * ψ z.2) ∧
      -(∫ t in Ioo 0 T, ⟪u t, plainFieldL2 K v⟫ * deriv η t) =
        η 0 * ⟪u₀, plainFieldL2 K v⟫ + ∫ t in Ioo 0 T, (F t v + ⟪u t, w⟫) * η t := by
  intro e w
  obtain ⟨ψₙ, hψc, hψ⟩ := exists_compactVelocitySchwartz_tendsto ψ
  let c₀ := c.toLp 2 volume
  obtain ⟨v, hv⟩ := exists_plainCollisionGraph_tensor hK c₀ ψ
  have hc₀ := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure V)) (ν := (volume : Measure V))).ae_eq (c.coeFn_toLp 2 volume)
  refine ⟨v, hv.trans (hc₀.mul EventuallyEq.rfl), ?_⟩
  let φ (n : ℕ) := compactPhaseTensor c (ψₙ n) hc (hψc n)
  let vₙ (n : ℕ) := hK.smoothGraphLinear 0 0 0 (φ n)
  let wₙ (n : ℕ) := plainFieldL2 K (hK.smoothGraphLinear 0 0 0 (phaseTransportCore (φ n)))
  have hn (n : ℕ) : (vₙ n).toEnergy.representative =ᵐ[volume]
      fun z : Phase => c₀ z.1 * ψₙ n z.2 :=
    ((hK.smoothGraphLinear_spec 0 0 0 (φ n)).1).trans (hc₀.symm.mul EventuallyEq.rfl)
  exact tensorEquation_of_graphLimits hη hu hF
    (tendsto_plainCollisionGraph_tensor hK c₀ hψ hv hn)
    (tendsto_tensorTest_transport hK c hc hψ hψc) (fun n => hEq (φ n))
end KineticTheory.Boltzmann.AMUXY.AA
