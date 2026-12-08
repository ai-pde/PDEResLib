import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.LocalExistence
import PDEResearchLib.KineticTheory.Boltzmann.MacroMicro.MomentWeakForm

/-!
# The spatial Boltzmann equation tested on velocity moments

Testing the physical weak equation with a tensor test `η(t, x) ψ(v)` gives, after Fubini, the
spacetime weak equation of the velocity moment `m(t, x) = ∫ g ψ dv`:
`∫∫ [−m ∂_t η − ∑ⱼ (∫ g vⱼ ψ dv) ∂_{xⱼ} η + (L g, ψ) η − (Γ(g, g), ψ) η] = ∫ m(0) η(0)`. This is the
step "multiply (6.1) by `e*_j` and integrate in `v`" (p. 990).

## Main results

* `weakMomentTransport`: the transport part of the moment equation.
* `velocityCoordinateTest`: the flux test `vⱼ ψ`.
* `VelocityMomentTestIdentity`: the scalar moment equation.
* `velocityMomentTestIdentity_of_schwartzTest`: Fubini on tensor tests.
* `spatialNonlinearWeakSolution_velocityMoment`: the moment equation for the local solution.
-/

open Filter LineDeriv MeasureTheory PDEResLib TimeDependent
open scoped ContDiff LineDeriv SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "X" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "D" => fun N => RegularizedTestSpace N 0 (fun _ => 0)
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "e" => fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)
local notation "m" => velocityMoment (volume : Measure V)

/-- The spacetime weak form of the transport part of a velocity moment.
The spatial flux is the moment tested against (v_jpsi). -/
def weakMomentTransport (f : Phase → ℝ) (η : 𝓢(ℝ × V, ℝ)) (ψ : S) (t : ℝ) : ℝ :=
  ∫ x, fderiv ℝ η (t, x) (1, 0) * m f ψ x +
    ∑ j : Fin 3, fderiv ℝ η (t, x) (0, e j) * m f (fun v => v j * ψ v) x

/-- The free derivative `∂_t + v·∇_x` of a tensor test `η(t, x) ψ(v)` is
`∂_t η ψ + ∑ⱼ ∂_{xⱼ} η vⱼ ψ`. -/
theorem schwartzFreeDerivative_momentTest (η : 𝓢(ℝ × V, ℝ)) (ψ : S)
    (t : ℝ) (x v : V) :
    schwartzFreeDerivative (schwartzMomentTest η ψ) t (x, v) =
      fderiv ℝ η (t, x) (1, 0) * ψ v +
        ∑ j : Fin 3, fderiv ℝ η (t, x) (0, e j) * (v j * ψ v) := by
  rw [schwartzFreeDerivative]
  have hD : fderiv ℝ (schwartzMomentTest η ψ) (t, (x, v)) (1, 0) =
      fderiv ℝ η (t, x) (1, 0) * ψ v :=
    fderiv_schwartzMomentTest_spacetime η ψ t x v 1 (0 : V)
  rw [hD]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  change v j * fderiv ℝ (schwartzMomentTest η ψ) (t, (x, v)) (0, (e j, 0)) = _
  rw [fderiv_schwartzMomentTest_spacetime]
  ring

/-- Multiplying a velocity test by one coordinate gives the test
for the corresponding transport flux. -/
def velocityCoordinateTest (j : Fin 3) (ψ : S) : S :=
  SchwartzMap.smulLeftCLM ℝ (fun v : V => v j) ψ

/-- The flux test is ordinary pointwise multiplication. -/
theorem velocityCoordinateTest_apply (j : Fin 3) (ψ : S) (v : V) :
    velocityCoordinateTest j ψ v = v j * ψ v := by
  exact SchwartzMap.smulLeftCLM_apply_apply
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasTemperateGrowth ψ v

/-- The transport derivative of the moment test, at a fixed time, lies
in ordinary square integrability on phase space. -/
theorem memLp_freeDerivative_momentTest (η : 𝓢(ℝ × V, ℝ)) (ψ : S) (t : ℝ) :
    MemLp (schwartzFreeDerivative (schwartzMomentTest η ψ) t) 2 volume := by
  let a := schwartzTimeSlice (∂_{((1, 0) : ℝ × V)} η) t
  let b (j : Fin 3) := schwartzTimeSlice (∂_{((0, e j) : ℝ × V)} η) t
  let F := schwartzTensor a ψ + ∑ j : Fin 3, schwartzTensor (b j) (velocityCoordinateTest j ψ)
  have hF : (F : Phase → ℝ) = schwartzFreeDerivative (schwartzMomentTest η ψ) t := by
    funext z
    rcases z with ⟨x, v⟩
    rw [schwartzFreeDerivative_momentTest]
    simp only [F, add_apply, sum_apply, schwartzTensor_apply, a, b, schwartzTimeSlice_apply,
      SchwartzMap.lineDerivOp_apply_eq_fderiv, velocityCoordinateTest_apply]
  rw [← hF]
  exact F.memLp 2 volume

/-- An `L²` phase field times a tensor of two Schwartz functions is integrable. -/
private theorem integrable_momentTest_mul {f : Phase → ℝ} (hf : MemLp f 2 volume)
    (a : S) (ψ : S) :
    Integrable (fun z : Phase => f z * (a z.1 * ψ z.2)) volume := by
  have hm : MemLp (fun z : Phase => a z.1 * ψ z.2) 2 volume :=
    (schwartzTensor a ψ).memLp 2 (volume : Measure Phase)
  exact hf.integrable_mul hm

/-- Fubini: the pairing of a phase field with the free derivative of a tensor test is the weak
transport term of the moment equation. -/
theorem integral_momentTest_freeDerivative {f : Phase → ℝ}
    (hf : MemLp f 2 volume) (η : 𝓢(ℝ × V, ℝ)) (ψ : S) (t : ℝ) :
    (∫ z, f z * schwartzFreeDerivative (schwartzMomentTest η ψ) t z) =
      weakMomentTransport f η ψ t := by
  let a := schwartzTimeSlice (∂_{((1, 0) : ℝ × V)} η) t
  let b (j : Fin 3) := schwartzTimeSlice (∂_{((0, e j) : ℝ × V)} η) t
  have ha (x : V) : a x = fderiv ℝ η (t, x) (1, 0) :=
    SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _
  have hb (j : Fin 3) (x : V) : b j x = fderiv ℝ η (t, x) (0, e j) :=
    SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _
  let F (z : Phase) := f z * (a z.1 * ψ z.2)
  let G (j : Fin 3) (z : Phase) := f z * (b j z.1 * velocityCoordinateTest j ψ z.2)
  have hI : Integrable F volume := integrable_momentTest_mul hf a ψ
  have hG (j : Fin 3) : Integrable (G j) volume :=
    integrable_momentTest_mul hf (b j) (velocityCoordinateTest j ψ)
  have he (z : Phase) :
      f z * schwartzFreeDerivative (schwartzMomentTest η ψ) t z = F z + ∑ j, G j z := by
    rw [schwartzFreeDerivative_momentTest η ψ t z.1 z.2, mul_add, Finset.mul_sum]
    simp only [F, G, ha, hb, velocityCoordinateTest_apply]
  simp_rw [he]
  rw [integral_add hI (integrable_finsetSum _ fun j _ => hG j),
    integral_finsetSum _ fun j _ => hG j]
  have h₁ : (∫ z, F z) = ∫ x, a x * m f ψ x :=
    integral_mul_velocityMoment f a ψ hI
  have h₂ (j : Fin 3) : (∫ z, G j z) = ∫ x, b j x * m f (velocityCoordinateTest j ψ) x :=
    integral_mul_velocityMoment f (b j) (velocityCoordinateTest j ψ) (hG j)
  change (∫ z, F z) + (∑ j, ∫ z, G j z) = _
  rw [h₁]
  simp_rw [h₂]
  have hX (c d : S) :
      Integrable (fun x => c x * m f d x) volume := by
    have h := (integrable_momentTest_mul hf c d).integral_prod_left
    refine h.congr (ae_of_all _ fun x => ?_)
    change (∫ v, f (x, v) * (c x * d v)) = _
    simp_rw [show ∀ v, f (x, v) * (c x * d v) = c x * (f (x, v) * d v) by intro v; ring]
    exact integral_const_mul _ _
  rw [← integral_finsetSum _ (fun j _ => hX (b j) (velocityCoordinateTest j ψ)),
    ← integral_add (hX a ψ) (integrable_finsetSum _ fun j _ =>
      hX (b j) (velocityCoordinateTest j ψ))]
  simp only [ha, hb, weakMomentTransport, velocityMoment, velocityCoordinateTest_apply]


/-- The physical weak identity for the product of a position-time
test and a velocity test. This is the scalar equation for one moment. -/
def VelocityMomentTestIdentity (K : CollisionKernel 3) (T : ℝ) (g₀ : Phase → ℝ)
    (g : ℝ → Phase → ℝ) (η : 𝓢(ℝ × V, ℝ)) (ψ : S) : Prop :=
  let φ (t : ℝ) (z : Phase) := η (t, z.1) * ψ z.2
  (∫ t in Set.Ioo 0 T, -weakMomentTransport (g t) η ψ t +
    physicalLinearizedPairing K (g t) (φ t) -
    physicalPhaseCollision K (g t) (g t) (φ t)) =
    ∫ x, η (0, x) * m g₀ ψ x

/-- Fubini converts the physical weak identity on a tensor test to
the scalar velocity-moment equation. The energy space is immaterial. -/
theorem velocityMomentTestIdentity_of_schwartzTest {K : CollisionKernel 3} {T : ℝ}
    {g₀ : Phase → ℝ} {g : ℝ → Phase → ℝ} (h₀ : MemLp g₀ 2 volume)
    (hg : ∀ t, MemLp (g t) 2 volume) (η : 𝓢(ℝ × V, ℝ)) (ψ : S)
    (he :
      let f := schwartzMomentTest η ψ
      let φ (t : ℝ) (z : Phase) := f (t, z)
      (∫ t in Set.Ioo 0 T, -(∫ z, g t z * schwartzFreeDerivative f t z) +
        physicalLinearizedPairing K (g t) (φ t) - physicalPhaseCollision K (g t) (g t) (φ t)) =
        ∫ z, g₀ z * f (0, z)) :
    VelocityMomentTestIdentity K T g₀ g η ψ := by
  unfold VelocityMomentTestIdentity
  dsimp only at he ⊢
  simp_rw [fun t => integral_momentTest_freeDerivative (hg t) η ψ t] at he
  let a := schwartzTimeSlice η 0
  exact he.trans (integral_mul_velocityMoment g₀ a ψ (integrable_momentTest_mul h₀ a ψ))

/-- The local spatial framework equation induces the spacetime weak equation
of each velocity moment. The collision terms keep their common physical
form on the product test. -/
theorem spatialNonlinearWeakSolution_velocityMoment
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (P : LinearEvolutionData (D N) (W K N) (H N)) {T c R : ℝ}
    (L₁ L₂ : W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (Γ : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (hP : FrozenIterationData isTransportWeight_spatial T c R L₁ Γ 0 P)
    (h₁ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₁ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.first.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (h₂ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₂ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.second.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (hΓ : ∀ f g h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      Γ (L f) (L g) (L h) = ∑ a : Ix (derivativeOrders N 0), spatialEnergyCoreTerm hK a f g h)
    {u₀ : H N} {u : ℝ → W K N} (hu : MemLp u 2 P.μ)
    (hF : MemLp (fun t => Γ (u t) (u t) - L₂ (u t)) 2 P.μ)
    (hSol : P.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - L₂ (u t)) u)
    (η : 𝓢(ℝ × V, ℝ)) (hη : ∀ t ≥ P.T, ∀ x, η (t, x) = 0) (ψ : S) :
    let g (t : ℝ) := (u t).toEnergy.representative
    let φ (t : ℝ) (z : Phase) := η (t, z.1) * ψ z.2
    (∫ t, -weakMomentTransport (g t) η ψ t + physicalLinearizedPairing K (g t) (φ t) -
      physicalPhaseCollision K (g t) (g t) (φ t) ∂P.μ) =
      ∫ x, η (0, x) * m u₀.representative ψ x := by
  intro g φ
  have hgM (t : ℝ) : Measurable (g t) := by
    change Measurable (u t).toEnergy.representative
    rw [← rawSpatialField_eq_representative]
    exact rawSpatialField_measurable (u t)
  have hg (t : ℝ) : MemLp (g t) 2 volume := by
    change MemLp (u t).toEnergy.representative 2 volume
    rw [← rawSpatialField_eq_representative]
    exact (rawSpatialField_finite (u t)).1
  let f := schwartzMomentTest η ψ
  have hf (t : ℝ) (ht : P.T ≤ t) (z : Phase) : f (t, z) = 0 := by
    change η (t, z.1) * ψ z.2 = 0
    rw [hη t ht z.1, zero_mul]
  obtain ⟨_, _, _, he⟩ := spatialNonlinearWeakSolution_schwartz_test hK hsoft hγ hN
    P L₁ L₂ Γ hP h₁ h₂ hΓ hu hF hSol g hgM (ae_of_all _ fun _ => EventuallyEq.rfl) f hf
  have h₀ : MemLp u₀.representative 2 volume := by
    let a : Ix (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩
    have ee : u₀.representative = u₀.components a := by
      change phaseComponentRepresentative _ u₀.components a.val = _
      rw [phaseComponentRepresentative_apply]
      funext z
      change (bracket z.2 ^ (0 : ℝ))⁻¹ * u₀.components a z = _
      rw [Real.rpow_zero, inv_one, one_mul]
    rw [ee]
    exact Lp.memLp _
  exact velocityMomentTestIdentity_of_schwartzTest h₀ hg η ψ he

end KineticTheory.Boltzmann.AMUXY.JFA
