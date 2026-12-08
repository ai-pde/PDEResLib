import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.MacroPolynomial
import PDEResearchLib.KineticTheory.Boltzmann.MacroMicro.StressL2

/-!
# The transport coefficients of the macroscopic spatial flux

The left sides of (6.3) are the transport of the macroscopic part `g₁ = P g` tested against the dual
tests: `v·∇_x g₁` tested with `e*` produces the gradients `∇_x c`, `∂ᵢ bᵢ`, `∂ᵢ bⱼ + ∂ⱼ bᵢ`, `∂ᵢ a`.
This file computes these flux coefficients on the spatial graph and proves the two facts used in
Lemma 6.3: the density and temperature rows are exact gradients, and the stress combination controls
all nine first derivatives of `b`.

## Main results

* `spatialMacroFluxCoefficients`: the differentiated macroscopic polynomials of the flux.
* `spatialFluxDivergenceCLM_macro_eq_transport_ae`: the flux gives the transport coefficients.
* `spatialMacroPolynomialGradient`: a first derivative of a coefficient.
* `spatialFluxDivergenceCLM_macro_density_energy`: the density and temperature rows.
* `sum_inner_spatialFluxDivergenceCLM_macro_momentum`: the stress controls `∇_x b`.
* `spatialMomentCLM_macro_cubic_linear`, `macroMomentumStressL2_spatialMomentCLM_macro_eq_zero`: the
  macroscopic contributions to the tested moments `r`.
-/

open Filter MeasureTheory PDEResLib TopologicalSpace
open scoped ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => Fin 3 → ℕ
local notation "Ix" => PhaseDerivativeIndex
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))

/-- The zero macroscopic coefficient vector. -/
private def zeroMacroCoefficients : MacroCoefficients := ⟨0, fun _ => 0, 0⟩

/-- Adding one spatial derivative to an index of order `< N` gives an index of order `≤ N`. -/
private theorem macroPolynomialFlux_index_mem {N : ℕ} {a : A} (ha : (∑ j, a j) < N)
    (i : Fin 3) : (∑ j, (a + Pi.single i 1 : A) j) ≤ N := by
  classical
  simp [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single']
  omega

/-- The three differentiated macroscopic polynomials of the flux. -/
def spatialMacroFluxCoefficients {N : ℕ} (u : H N) {a : A} (ha : (∑ j, a j) < N)
    (j : Fin 3) (x : V) : MacroCoefficients :=
  let k : Ix (derivativeOrders N 0) :=
    ⟨momentSpatialIndex (a + Pi.single j 1), momentSpatialIndex_mem
      (macroPolynomialFlux_index_mem ha j)⟩
  ⟨spatialMacroPolynomialCLM k .mass u x, fun l => spatialMacroPolynomialCLM k (.mom l) u x,
    spatialMacroPolynomialCLM k .energy u x⟩

/-- The coefficients `(a, b, c)` of the macroscopic polynomial of a stored spatial derivative, at
the position `x`. -/
private def macroPolynomialCoefficients {N : ℕ} (u : H N)
    (b : Ix (derivativeOrders N 0)) (x : V) : MacroCoefficients :=
  ⟨spatialMacroPolynomialCLM b .mass u x, fun j => spatialMacroPolynomialCLM b (.mom j) u x,
    spatialMacroPolynomialCLM b .energy u x⟩

/-- The coefficients agree almost everywhere with those computed from the velocity slice. -/
private theorem macroPolynomialCoefficients_ae {N : ℕ} (u : H N)
    (b : Ix (derivativeOrders N 0)) :
    ∀ᵐ x ∂(volume : Measure V), macroPolynomialCoefficients u b x =
      MacroCoefficients.ofVelocity (fun v => u.components b (x, v)) := by
  filter_upwards [spatialMacroPolynomialCLM_apply_ae b u] with x hx
  have h₁ := hx.1
  have h₂ := funext hx.2.1
  have h₃ := hx.2.2
  unfold macroPolynomialCoefficients
  rw [h₁, h₂, h₃]

/-- The velocity slice of a component of `P g` is the macroscopic field of its coefficients. -/
private theorem macroPolynomialFlux_apply_ae {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (u : W K N) (b : Ix (derivativeOrders N 0)) :
    ∀ᵐ x ∂(volume : Measure V),
      (fun v => (spatialMacroPart hK u).toEnergy.components b (x, v)) =ᵐ[volume]
        (macroPolynomialCoefficients u.toEnergy b x).field := by
  have hP := Measure.ae_ae_of_ae_prod (spatialMacroPart_component hK u b)
  filter_upwards [hP, macroPolynomialCoefficients_ae u.toEnergy b] with x hx he
  filter_upwards [hx] with v hv
  change (spatialMacroPart hK u).toEnergy.components b (x, v) =
    (macroPolynomialCoefficients u.toEnergy b x).field v
  rw [hv, he]
  exact macroProj_eq_coefficients_field _ _

/-- The macroscopic flux gives the transport coefficient of (6.3)
with the time derivative set to zero. -/
theorem spatialFluxDivergenceCLM_macro_eq_transport_ae {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (u : W K N) {a : A} (ha : (∑ j, a j) < N)
    (i : MacroMomentIdx) :
    (spatialFluxDivergenceCLM (macroMomentDual i) ha (spatialMacroPart hK u) : V → ℝ) =ᵐ[volume]
      fun x => macroTransportMomentCoefficients zeroMacroCoefficients
        (fun j => spatialMacroFluxCoefficients u.toEnergy ha j x) i := by
  let ψ := macroMomentDual i
  let p := spatialMacroPart hK u
  let b (j : Fin 3) : Ix (derivativeOrders N 0) :=
    ⟨momentSpatialIndex (a + Pi.single j 1), momentSpatialIndex_mem
      (macroPolynomialFlux_index_mem ha j)⟩
  let F (j : Fin 3) := fun x : V => velocityMoment volume (p.toEnergy.components (b j))
    (velocityCoordinateTest j ψ) x
  let G (j : Fin 3) := fun x : V => ∫ v, v j * (spatialMacroFluxCoefficients u.toEnergy ha j
    x).field v * ψ v
  have hFG (j : Fin 3) : F j =ᵐ[volume] G j := by
    filter_upwards [macroPolynomialFlux_apply_ae hK u (b j)] with x hx
    apply integral_congr_ae
    filter_upwards [hx] with v hv
    dsimp only [velocityMoment, F, G, p, b]
    have h' : (macroPolynomialCoefficients u.toEnergy (b j) x).field v =
        (spatialMacroFluxCoefficients u.toEnergy ha j x).field v := rfl
    rw [hv, h', velocityCoordinateTest_apply]
    ring
  refine (spatialFluxDivergenceCLM_apply_ae p ψ ha).trans ?_
  have hc (j : Fin 3) := macroPolynomialCoefficients_ae u.toEnergy (b j)
  filter_upwards [ae_all_iff.mpr hFG, ae_all_iff.mpr hc] with x hx hC
  have hF : spatialFluxDivergence p ψ a x = ∑ j, F j x := by
    unfold spatialFluxDivergence spatialMomentDerivative
    exact Finset.sum_congr rfl fun j _ => by
      rw [show momentSpatialIndex (a + Pi.single j 1) = (b j).val from rfl,
        spatialDerivativeRepresentative_component]
  rw [hF, Finset.sum_congr rfl (fun j _ => hx j)]
  have hInt (j : Fin 3) : Integrable
      (fun v => v j * (spatialMacroFluxCoefficients u.toEnergy ha j x).field v * ψ v) volume := by
    let q := macroProjectionSchwartz (fun v => u.toEnergy.components (b j) (x, v))
    -- Any polynomial times the Maxwellian is Schwartz, regardless of the input slice.
    have he : (q : V → ℝ) = (spatialMacroFluxCoefficients u.toEnergy ha j x).field := by
      funext v
      rw [macroProjectionSchwartz_apply, macroProj_eq_coefficients_field]
      exact congrArg (fun f : MacroCoefficients => f.field v) (hC j).symm
    rw [← he]
    have h := ((velocityCoordinateTest j q).memLp 2 volume).integrable_mul (ψ.memLp 2 volume)
    exact h.congr (ae_of_all _ fun v => by
      change velocityCoordinateTest j q v * ψ v = _
      rw [velocityCoordinateTest_apply])
  unfold G
  rw [← integral_finsetSum _ (fun j _ => hInt j)]
  rw [← integral_macroTransport_mul_dual zeroMacroCoefficients
    (fun j => spatialMacroFluxCoefficients u.toEnergy ha j x) i]
  apply integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [MacroCoefficients.field, MacroCoefficients.polynomial, zeroMacroCoefficients,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add, ← Finset.sum_mul, ψ]

/-- The first derivative of a coefficient, at a selected spatial order. -/
def spatialMacroPolynomialGradient {N : ℕ} {a : A} (ha : (∑ j, a j) < N)
    (u : H N) (i : HydroIdx 3) (j : Fin 3) : Z :=
  spatialMacroPolynomialCLM
    ⟨momentSpatialIndex (a + Pi.single j 1), momentSpatialIndex_mem
      (macroPolynomialFlux_index_mem ha j)⟩ i u

/-- The macroscopic density and temperature flux rows are identities
on the corresponding spatial gradients. -/
theorem spatialFluxDivergenceCLM_macro_density_energy {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (u : W K N) {a : A} (ha : (∑ j, a j) < N)
    (j : Fin 3) :
    spatialFluxDivergenceCLM (macroMomentDual (.inr (.inr (.inr (.inl j)))))
      ha (spatialMacroPart hK u)
      = spatialMacroPolynomialGradient ha u.toEnergy .mass j ∧
    spatialFluxDivergenceCLM (macroMomentDual (.inl j)) ha (spatialMacroPart hK u)
      = spatialMacroPolynomialGradient ha u.toEnergy .energy j := by
  constructor
  · apply Lp.ext
    refine (spatialFluxDivergenceCLM_macro_eq_transport_ae hK u ha _).trans ?_
    exact ae_of_all _ fun x => zero_add _
  · exact Lp.ext (spatialFluxDivergenceCLM_macro_eq_transport_ae hK u ha _)

/-- Below the top order, each polynomial coefficient is in `W^{1,2}(ℝ³_x)`. -/
private theorem memWkp_spatialMacroPolynomialCLM {N : ℕ} (u : H N)
    {a : A} (ha : (∑ j, a j) < N) (i : HydroIdx 3) :
    MemWkp volume ⊤ 2 1
      (spatialMacroPolynomialCLM ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩ i u : V →
        ℝ) := by
  let f (b : A) : V → ℝ :=
    if h : (∑ j, (a + b : A) j) ≤ N then
      ⇑(spatialMacroPolynomialCLM ⟨momentSpatialIndex (a + b), momentSpatialIndex_mem h⟩ i u)
    else 0
  have hMem (b : A) (h : (∑ j, (a + b : A) j) ≤ N) :
      f b = ⇑(spatialMacroPolynomialCLM ⟨momentSpatialIndex (a + b), momentSpatialIndex_mem h⟩ i
        u) :=
    dif_pos h
  have h₀ : f 0 =
      (spatialMacroPolynomialCLM ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩ i u : V →
        ℝ) := by
    simpa only [add_zero] using hMem 0 (by simpa using ha.le)
  refine memWkp_iff_exists_multiIndex.mpr ⟨f, h₀, ?_, ?_⟩
  · intro b hb j
    have hb₀ : b = 0 := funext fun k => by
      have h := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      simp only [Pi.zero_apply]
      omega
    subst b
    rw [h₀, zero_add, hMem _ (macroPolynomialFlux_index_mem ha j)]
    exact hasWeakLineDeriv_spatialMacroPolynomialCLM u ha.le j (macroPolynomialFlux_index_mem ha
      j) i
  · intro b hb
    rw [restrict_top_eq, hMem _ (by simp [Pi.add_apply, Finset.sum_add_distrib]; omega)]
    exact Lp.memLp _

/-- The stress in (6.3) controls all nine first derivatives of the
macroscopic momentum, in the spatial L² inner product. -/
theorem sum_inner_spatialFluxDivergenceCLM_macro_momentum {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (u : W K N) {a : A} (ha : (∑ j, a j) < N) :
    let F (i : MacroMomentIdx) := spatialFluxDivergenceCLM (macroMomentDual i)
      ha (spatialMacroPart hK u)
    let g (i j : Fin 3) := spatialMacroPolynomialGradient ha u.toEnergy (.mom i) j
    (∑ i, ∑ j, ‖g i j‖ ^ 2) ≤ ∑ i, ∑ j, ⟪macroMomentumStressL2 F i j, g i j⟫ := by
  intro F g
  let b (i : Fin 3) := spatialMacroPolynomialCLM
    ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩ (.mom i) u.toEnergy
  have hMem (i : Fin 3) : MemWkp volume ⊤ 2 1 (b i : V → ℝ) :=
    memWkp_spatialMacroPolynomialCLM u.toEnergy ha (.mom i)
  have hd (i j : Fin 3) :
      HasWeakLineDeriv volume ⊤ (b i : V → ℝ) (EuclideanSpace.single j 1) (g i j : V → ℝ) :=
    hasWeakLineDeriv_spatialMacroPolynomialCLM u.toEnergy ha.le j
      (macroPolynomialFlux_index_mem ha j) (.mom i)
  refine sum_inner_macroMomentumStressL2_ge _ _ hMem (fun j => EuclideanSpace.single j 1) hd ?_
  intro i j
  refine (macroMomentumStressL2_apply_ae F i j).trans ?_
  have h (k : MacroMomentIdx) := spatialFluxDivergenceCLM_macro_eq_transport_ae hK u ha k
  filter_upwards [ae_all_iff.mpr h] with x hx
  have he : (fun k => F k x) = macroTransportMomentCoefficients zeroMacroCoefficients
      (fun j => spatialMacroFluxCoefficients u.toEnergy ha j x) := funext hx
  change macroMomentumStress (fun k => F k x) i j = _
  rw [he, macroMomentumStress_transport]
  rfl

/-- The moment of the macroscopic part against a dual test is given by the macroscopic transport
coefficients with zero time derivative. -/
private theorem spatialMomentCLM_macro_eq_transport_ae {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (u : W K N)
    (a : Ix (derivativeOrders N 0)) (i : MacroMomentIdx) :
    (spatialMomentCLM (macroMomentDual i) a (spatialMacroPart hK u) : V → ℝ) =ᵐ[volume]
      fun x => macroTransportMomentCoefficients (macroPolynomialCoefficients u.toEnergy a x)
        (fun _ => zeroMacroCoefficients) i := by
  let ψ := macroMomentDual i
  let p := spatialMacroPart hK u
  refine (spatialEnergyMomentCLM_apply_ae a ψ p.toEnergy).trans ?_
  filter_upwards [macroPolynomialFlux_apply_ae hK u a] with x hx
  change (∫ v, p.toEnergy.components a (x, v) * ψ v) = _
  rw [← integral_macroTransport_mul_dual (macroPolynomialCoefficients u.toEnergy a x)
    (fun _ => zeroMacroCoefficients) i]
  apply integral_congr_ae
  filter_upwards [hx] with v hv
  have hz : zeroMacroCoefficients.field v = 0 := by
    simp [zeroMacroCoefficients, MacroCoefficients.field, MacroCoefficients.polynomial]
  rw [hv, hz]
  simp only [mul_zero, Finset.sum_const_zero, add_zero, ψ]

/-- In the cubic row the macroscopic contribution to the tested moment
vanishes. In the linear row it is just the momentum coefficient. -/
theorem spatialMomentCLM_macro_cubic_linear {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (u : W K N)
    (a : Ix (derivativeOrders N 0)) (j : Fin 3) :
    spatialMomentCLM (macroMomentDual (.cubic j)) a (spatialMacroPart hK u) = 0 ∧
    spatialMomentCLM (macroMomentDual (.linear j)) a (spatialMacroPart hK u) =
      spatialMacroPolynomialCLM a (.mom j) u.toEnergy := by
  constructor
  · apply Lp.ext
    exact (spatialMomentCLM_macro_eq_transport_ae hK u a _).trans
      (Lp.coeFn_zero _ _ _).symm
  · apply Lp.ext
    refine (spatialMomentCLM_macro_eq_transport_ae hK u a _).trans ?_
    exact ae_of_all _ fun x => add_zero _

/-- The momentum stress combination erases the common macroscopic
temperature moment on the diagonal. -/
theorem macroMomentumStressL2_spatialMomentCLM_macro_eq_zero {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (u : W K N)
    (a : Ix (derivativeOrders N 0)) (i j : Fin 3) :
    macroMomentumStressL2 (fun k => spatialMomentCLM (macroMomentDual k) a (spatialMacroPart hK u))
      i j = 0 := by
  apply Lp.ext
  refine (macroMomentumStressL2_apply_ae _ i j).trans ?_
  filter_upwards [ae_all_iff.mpr (spatialMomentCLM_macro_eq_transport_ae hK u a),
    Lp.coeFn_zero ℝ 2 (volume : Measure V)] with x hx hz
  have he : (fun k => spatialMomentCLM (macroMomentDual k) a (spatialMacroPart hK u) x) =
      macroTransportMomentCoefficients (macroPolynomialCoefficients u.toEnergy a x)
        (fun _ => zeroMacroCoefficients) := funext hx
  rw [hz, he, macroMomentumStress_transport]
  simp [zeroMacroCoefficients]

end KineticTheory.Boltzmann.AMUXY.JFA
