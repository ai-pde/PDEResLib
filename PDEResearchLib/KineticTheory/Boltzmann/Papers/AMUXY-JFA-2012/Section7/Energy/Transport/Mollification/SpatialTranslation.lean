import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Forward.LowerMultipliers
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.JointLp
import PDEResearchLib.Toolkit.MeasureTheory.Convolution.ApproximateIdentity

/-! # Spatial translation on the order-zero collision graph

Position translations `(x, v) ↦ (x - h, v)` act isometrically on the order-zero collision graph
`B⁰`, i.e. on `L²(ℝ⁶)` together with the integrated non-isotropic norm. The collision operator acts
only in velocity, so the collision increments commute with position translations. The translations
form a strongly continuous group. This is the basis for spatial mollification on `B⁰`
(`SpatialMollifier.lean`).

## Main definitions and results

* `shiftPosition`: `(x, y) ↦ (x - h, y)`.
* `positionShiftLp`: translation on `L²(ℝ³ₓ × Y)`, for the energy and the collision coordinates.
* `plainPositionShift`: translation as a linear isometry of `B⁰`.
* `continuous_plainPositionShift`, `plainPositionShift_add`: strong continuity and the group law.

## Implementation notes

The translate of `u ∈ B⁰` is the unique graph element represented by `u ∘ shiftPosition h`
(`plainPositionShiftAux`). It exists because translations preserve both the `L²` norm and the
integrated slice dissipation. Strong continuity is proved on the two square-integrable coordinates
separately (`tendsto_norm_positionShiftLp_sub`), using the Toolkit's approximate identity on
`L²(ℝ³ₓ × Y; E)`.
-/

open Filter MeasureTheory PDEResLib TimeDependent TopologicalSpace
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "W" => PlainCollisionGraph
local notation "L" => PhaseL2 3 3

/-! ### Translations of phase space

The collision increments act only in velocity, so they commute with position translations.
-/

/-- Spatial translation `(x, y) ↦ (x - h, y)`, which leaves the velocity variable fixed. -/
def shiftPosition {Y : Type*} (h : V) (z : V × Y) : V × Y :=
  (z.1 - h, z.2)

/-- Spatial translation preserves the product measure. -/
theorem shiftPosition_measurePreserving {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] (h : V) :
    MeasurePreserving (shiftPosition h) (volume.prod ν) (volume.prod ν) :=
  (measurePreserving_sub_right volume h).prod (MeasurePreserving.id ν)

/-- The Boltzmann collision increments commute with position translations. -/
theorem phaseCollisionVector_shiftPosition (f : Phase → ℝ) (h : V) :
    phaseCollisionVector (f ∘ shiftPosition h) = phaseCollisionVector f ∘ shiftPosition h := rfl

/-- The integrated slice dissipation `∫ₓ |||f(x, ·)|||²` is invariant under position translation. -/
theorem sliceDissipation_shiftPosition (K : CollisionKernel 3) (h : V)
    {f : Phase → ℝ} (hf : Measurable f) :
    sliceDissipation K (f ∘ shiftPosition h) = sliceDissipation K f := by
  have hmp := shiftPosition_measurePreserving (volume : Measure V) h
  rw [sliceDissipation_eq_eLpNorm_sq K (hf.comp hmp.measurable),
    sliceDissipation_eq_eLpNorm_sq K hf, phaseCollisionVector_shiftPosition]
  exact congrArg (fun r : ℝ≥0∞ => r ^ (2 : ℕ))
    (eLpNorm_comp_measurePreserving (measurable_phaseCollisionVector hf).aestronglyMeasurable
      (shiftPosition_measurePreserving K.collisionMeasure h))

/-- Translation preserves the position integral in both parts of the graph norm, so a translated
field of `B⁰` is again in `B⁰`. -/
private theorem exists_plainPositionShift {K : CollisionKernel 3} (h : V) (u : W K) :
    ∃ v : W K,
      v.toEnergy.representative =ᵐ[volume] u.toEnergy.representative ∘ shiftPosition h := by
  let f := u.toEnergy.representative
  have hm := measurable_plainRepresentative u
  have hmp := shiftPosition_measurePreserving (volume : Measure V) h
  have h₂ : MemLp f 2 volume := by
    change MemLp u.toEnergy.representative 2 volume
    rw [← plainFieldL2_representative u]
    exact Lp.memLp _
  have hD : sliceDissipation K f ≠ ⊤ := by
    rw [sliceDissipation_plainRepresentative]
    finiteness
  obtain ⟨v, hv, _⟩ := exists_plainCollisionGraph (K := K) (hm.comp hmp.measurable)
    (h₂.comp_measurePreserving hmp) (sliceDissipation_shiftPosition K h hm ▸ hD)
  exact ⟨v, hv⟩

/-- The two square-integrable coordinates give the order-zero graph norm:
`‖u‖² = ‖u‖²_{L²} + ‖collision coordinate‖²`. -/
theorem plainGraph_norm_sq {K : CollisionKernel 3} (u : W K) :
    ‖u‖ ^ 2 = ‖plainFieldL2 K u‖ ^ 2 + ‖u.coordinates.snd‖ ^ 2 := by
  change ‖u.coordinates‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖u.toEnergy‖ ^ 2 + _ = _
  rw [PhaseSobolevSpace.norm_sq,
    Finset.sum_eq_single plainZeroIndex (fun a _ ha =>
      False.elim (ha (Subtype.ext (eq_zero_of_mem_zeroDerivativeOrders a.property)))) (by simp)]
  rfl

/-! ### Translation on the square-integrable coordinates and on `B⁰` -/

/-- A spatial translation also acts on each square-integrable coordinate of the graph, as a linear
isometry of `L²(ℝ³ₓ × Y; E)`. -/
def positionShiftLp {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure Y) [SFinite ν] (h : V) :
    Lp E 2 ((volume : Measure V).prod ν) →ₗᵢ[ℝ] Lp E 2 ((volume : Measure V).prod ν) :=
  Lp.compMeasurePreservingₗᵢ ℝ (shiftPosition h : V × Y → V × Y)
    (shiftPosition_measurePreserving ν h)

/-- Choose the unique element of the graph representing a translated field. -/
private def plainPositionShiftAux {K : CollisionKernel 3} (h : V) (u : W K) : W K :=
  (exists_plainPositionShift h u).choose

/-- The representative of the chosen translate is the translated representative. -/
private theorem plainPositionShiftAux_representative {K : CollisionKernel 3} (h : V) (u : W K) :
    (plainPositionShiftAux h u).toEnergy.representative =ᵐ[volume]
      u.toEnergy.representative ∘ shiftPosition h :=
  (exists_plainPositionShift h u).choose_spec

/-- The `L²` coordinate of the chosen translate is the translated `L²` coordinate. -/
private theorem plainFieldL2_plainPositionShiftAux {K : CollisionKernel 3} (h : V) (u : W K) :
    plainFieldL2 K (plainPositionShiftAux h u) =
      positionShiftLp (volume : Measure V) h (plainFieldL2 K u) := by
  apply Lp.ext
  rw [plainFieldL2_representative]
  refine (plainPositionShiftAux_representative h u).trans ?_
  rw [← plainFieldL2_representative u]
  exact (Lp.coeFn_compMeasurePreserving (plainFieldL2 K u)
    (shiftPosition_measurePreserving (volume : Measure V) h)).symm

/-- Translation preserves the graph norm. -/
private theorem norm_plainPositionShiftAux {K : CollisionKernel 3} (h : V) (u : W K) :
    ‖plainPositionShiftAux h u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [plainGraph_norm_sq, plainGraph_norm_sq, plainFieldL2_plainPositionShiftAux,
    LinearIsometry.norm_map]
  have hD := plainCollisionGraph_norm_eq (plainPositionShiftAux h u)
    ((measurable_plainRepresentative u).comp
      (shiftPosition_measurePreserving (volume : Measure V) h).measurable)
    (plainPositionShiftAux_representative h u)
  rw [sliceDissipation_shiftPosition K h (measurable_plainRepresentative u),
    ← plainCollisionGraph_norm_eq u (measurable_plainRepresentative u) (EventuallyEq.rfl)] at hD
  have he : ‖(plainPositionShiftAux h u).coordinates.snd‖ ^ 2 = ‖u.coordinates.snd‖ ^ 2 :=
    congrArg (fun r : ℝ≥0∞ => r.toReal ^ (2 : ℕ)) hD
  rw [he]

/-- Spatial translations act isometrically on the physical collision graph. -/
def plainPositionShift (K : CollisionKernel 3) (h : V) : W K →ₗᵢ[ℝ] W K where
  toFun := plainPositionShiftAux h
  map_add' u v := by
    apply plainFieldL2_injective K
    simp only [plainFieldL2_plainPositionShiftAux, map_add]
  map_smul' c u := by
    apply plainFieldL2_injective K
    simp only [RingHom.id_apply, plainFieldL2_plainPositionShiftAux, map_smul]
  norm_map' := norm_plainPositionShiftAux h

/-- The representative of a translate is the translated representative. -/
theorem plainPositionShift_representative {K : CollisionKernel 3} (h : V) (u : W K) :
    (plainPositionShift K h u).toEnergy.representative =ᵐ[volume]
      u.toEnergy.representative ∘ shiftPosition h :=
  plainPositionShiftAux_representative h u

/-- The `L²` coordinate of a translate is the translated `L²` coordinate. -/
theorem plainFieldL2_plainPositionShift {K : CollisionKernel 3} (h : V) (u : W K) :
    plainFieldL2 K (plainPositionShift K h u) =
      positionShiftLp (volume : Measure V) h (plainFieldL2 K u) :=
  plainFieldL2_plainPositionShiftAux h u

/-- The collision coordinate gives the same translated increments, including for inputs represented
only almost everywhere. -/
theorem collisionCoordinate_plainPositionShift {K : CollisionKernel 3} (h : V) (u : W K) :
    (plainPositionShift K h u).coordinates.snd plainZeroIndex =
      positionShiftLp K.collisionMeasure h (u.coordinates.snd plainZeroIndex) := by
  let v := plainPositionShift K h u
  apply Lp.ext
  have hu := u.ofGraph.property plainZeroIndex
  have hv := v.ofGraph.property plainZeroIndex
  change (u.coordinates.snd plainZeroIndex : PhaseCollision → _) =ᵐ[_]
    phaseCollisionVector (u.toEnergy.components plainZeroIndex) at hu
  change (v.coordinates.snd plainZeroIndex : PhaseCollision → _) =ᵐ[_]
    phaseCollisionVector (v.toEnergy.components plainZeroIndex) at hv
  rw [plainCollisionGraph_component_eq] at hu hv
  refine hv.trans
    ((phaseCollisionVector_congr_ae K (plainPositionShift_representative h u)).trans ?_)
  rw [phaseCollisionVector_shiftPosition]
  have hmp := shiftPosition_measurePreserving K.collisionMeasure h
  exact ((Lp.coeFn_compMeasurePreserving (u.coordinates.snd plainZeroIndex) hmp).trans
    (hmp.quasiMeasurePreserving.ae_eq_comp hu)).symm

/-! ### Group law and strong continuity -/

/-- Translations are strongly continuous at zero on `L²(ℝ³ₓ × Y; E)`: `‖τ_h u - u‖ → 0` as `h → 0`.
-/
theorem tendsto_norm_positionShiftLp_sub {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    (ν : Measure Y) [SFinite ν] [MeasureTheory.IsSeparable ν]
    (u : Lp E 2 ((volume : Measure V).prod ν)) :
    Tendsto (fun h => ‖positionShiftLp ν h u - u‖) (𝓝 0) (𝓝 0) := by
  let e : Lp E 2 ((volume : Measure V).prod ν) ≃ₗᵢ[ℝ] Lp (Lp E 2 ν) 2 (volume : Measure V) :=
    (lpUncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).symm
  have he (h : V) :
      e (positionShiftLp ν h u) =ᵐ[volume] fun x => e u (x - h) := by
    apply EventuallyEq.symm
    apply (ae_eq_lpUncurry_symm_iff ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) _).2
    have hmp := measurePreserving_sub_right (volume : Measure V) h
    have hu := hmp.quasiMeasurePreserving.ae (lpUncurry_symm_apply_ae ℝ (by norm_num) u)
    filter_upwards [hu, Measure.ae_ae_of_ae_prod
      (Lp.coeFn_compMeasurePreserving u (shiftPosition_measurePreserving ν h))]
      with x hx hs
    have hr : (fun y => positionShiftLp ν h u (x, y)) =ᵐ[ν] fun y => u (x - h, y) := hs
    exact hx.trans hr.symm
  have hn (h : V) : ‖positionShiftLp ν h u - u‖ =
      (eLpNorm (fun x => e u (x - h) - e u x) 2 volume).toReal := by
    rw [← e.norm_map, map_sub, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae
      ((Lp.coeFn_sub _ _).trans ((he h).sub EventuallyEq.rfl)))
  simp_rw [hn]
  have hl := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp
    (tendsto_eLpNorm_comp_sub_sub (by norm_num) (by norm_num) (Lp.memLp (e u)))
  rw [ENNReal.toReal_zero] at hl
  exact hl

/-- The two position shifts compose by adding their displacements. -/
theorem positionShiftLp_add {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Measure Y) [SFinite ν]
    (h k : V) (f : Lp E 2 ((volume : Measure V).prod ν)) :
    positionShiftLp ν (h + k) f = positionShiftLp ν h (positionShiftLp ν k f) := by
  apply Lp.ext
  have hmp := shiftPosition_measurePreserving ν h
  have he := hmp.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f (shiftPosition_measurePreserving ν k))
  filter_upwards [Lp.coeFn_compMeasurePreserving f (shiftPosition_measurePreserving ν (h + k)),
    Lp.coeFn_compMeasurePreserving (positionShiftLp ν k f) hmp, he] with z h₀ h₁ h₂
  exact h₀.trans ((show f (shiftPosition (h + k) z) = f (shiftPosition k (shiftPosition h z)) by
    simp only [shiftPosition, sub_sub]).trans (h₂.symm.trans h₁.symm))

/-- The zero shift is the identity. -/
@[simp] theorem positionShiftLp_zero {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Measure Y) [SFinite ν]
    (f : Lp E 2 ((volume : Measure V).prod ν)) : positionShiftLp ν 0 f = f := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving f (shiftPosition_measurePreserving ν 0)).mono
    fun z hz => by
      change positionShiftLp ν 0 f z = f (shiftPosition 0 z) at hz
      rw [show shiftPosition 0 z = z by simp [shiftPosition]] at hz
      exact hz

/-- Translations are strongly continuous on `L²(ℝ³ₓ × Y; E)`. -/
theorem continuous_positionShiftLp {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    (ν : Measure Y) [SFinite ν] [MeasureTheory.IsSeparable ν]
    (f : Lp E 2 ((volume : Measure V).prod ν)) :
    Continuous (fun h => positionShiftLp ν h f) := by
  rw [continuous_iff_continuousAt]
  intro h
  have ht : Tendsto (fun k : V => k - h) (𝓝 h) (𝓝 0) := by
    rw [show (0 : V) = h - h from (sub_self h).symm]
    exact continuousAt_id.sub continuousAt_const
  have h0 := tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_norm_positionShiftLp_sub ν f)
  have he (k : V) : positionShiftLp ν k f =
      positionShiftLp ν h (positionShiftLp ν (k - h) f) := by
    rw [← positionShiftLp_add, add_comm h, sub_add_cancel]
  rw [show (fun k => positionShiftLp ν k f) =
    fun k => positionShiftLp ν h (positionShiftLp ν (k - h) f) from funext he]
  change Tendsto (fun k => positionShiftLp ν h (positionShiftLp ν (k - h) f))
    (𝓝 h) (𝓝 (positionShiftLp ν h (positionShiftLp ν (h - h) f)))
  rw [sub_self, positionShiftLp_zero]
  exact (positionShiftLp ν h).continuous.continuousAt.tendsto.comp (h0.comp ht)

/-- Translations are strongly continuous at zero on the collision graph. The squared graph norm is
the sum of the squared norms of the two coordinates, and both converge by
`tendsto_norm_positionShiftLp_sub`. -/
theorem tendsto_plainPositionShift_zero {K : CollisionKernel 3} (u : W K) :
    Tendsto (fun h => plainPositionShift K h u) (𝓝 0) (𝓝 u) := by
  have h₀ := tendsto_norm_positionShiftLp_sub (volume : Measure V) (plainFieldL2 K u)
  let S (h : V) : CollisionL2 K →ₗᵢ[ℝ] CollisionL2 K := positionShiftLp K.collisionMeasure h
  let c : CollisionL2 K := u.coordinates.snd plainZeroIndex
  have h₁ : Tendsto (fun h => ‖S h c - c‖) (𝓝 0) (𝓝 0) :=
    tendsto_norm_positionShiftLp_sub K.collisionMeasure c
  have hn (h : V) : ‖plainPositionShift K h u - u‖ ≤
      ‖positionShiftLp (volume : Measure V) h (plainFieldL2 K u) - plainFieldL2 K u‖ +
      ‖S h c - c‖ := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [plainGraph_norm_sq, map_sub, plainFieldL2_plainPositionShift, PiLp.norm_sq_eq_of_L2]
    rw [Finset.sum_eq_single plainZeroIndex (fun a _ ha =>
      False.elim (ha (Subtype.ext (eq_zero_of_mem_zeroDerivativeOrders a.property)))) (by simp)]
    change _ + ‖(plainPositionShift K h u).coordinates.snd plainZeroIndex -
      u.coordinates.snd plainZeroIndex‖ ^ 2 ≤ _
    have he : (plainPositionShift K h u).coordinates.snd plainZeroIndex = S h c :=
      collisionCoordinate_plainPositionShift h u
    rw [he]
    nlinarith only [mul_nonneg
      (norm_nonneg (positionShiftLp (volume : Measure V) h (plainFieldL2 K u) - plainFieldL2 K u))
      (norm_nonneg (S h c - c))]
  apply tendsto_iff_norm_sub_tendsto_zero.2
  exact squeeze_zero (fun _ => norm_nonneg _) hn (by simpa using h₀.add h₁)

/-- Graph translations compose by adding their displacements. -/
theorem plainPositionShift_add {K : CollisionKernel 3} (h k : V) (u : W K) :
    plainPositionShift K (h + k) u = plainPositionShift K h (plainPositionShift K k u) := by
  apply PhaseDissipationSpace.toEnergy_injective
  apply PhaseSobolevSpace.ext_ae
  have e₀ := plainPositionShift_representative (h + k) u
  have e₁ := plainPositionShift_representative h (plainPositionShift K k u)
  have hp := shiftPosition_measurePreserving (volume : Measure V) h
  have e₂ := hp.quasiMeasurePreserving.ae_eq_comp (plainPositionShift_representative k u)
  filter_upwards [e₀, e₁, e₂] with z hz₀ hz₁ hz₂
  rw [hz₀, hz₁]
  change _ = (plainPositionShift K k u).toEnergy.representative (shiftPosition h z)
  change (plainPositionShift K k u).toEnergy.representative (shiftPosition h z) =
    u.toEnergy.representative (shiftPosition k (shiftPosition h z)) at hz₂
  rw [hz₂]
  simp only [Function.comp_apply, shiftPosition]
  rw [sub_sub]

/-- The zero graph translation is the identity. -/
@[simp] theorem plainPositionShift_zero {K : CollisionKernel 3} (u : W K) :
    plainPositionShift K 0 u = u := by
  apply PhaseDissipationSpace.toEnergy_injective
  apply PhaseSobolevSpace.ext_ae
  exact (plainPositionShift_representative 0 u).mono fun z hz => by
    simpa only [Function.comp_apply, shiftPosition, sub_zero, Prod.mk.eta] using hz

/-- Strong continuity of spatial translations for each finite-energy field. -/
theorem continuous_plainPositionShift {K : CollisionKernel 3} (u : W K) :
    Continuous (fun h => plainPositionShift K h u) := by
  rw [continuous_iff_continuousAt]
  intro h
  have ht : Tendsto (fun k : V => k - h) (𝓝 h) (𝓝 0) := by
    rw [show (0 : V) = h - h from (sub_self h).symm]
    exact continuousAt_id.sub continuousAt_const
  have he (k : V) : plainPositionShift K k u =
      plainPositionShift K h (plainPositionShift K (k - h) u) := by
    rw [← plainPositionShift_add, add_comm h, sub_add_cancel]
  rw [show (fun k => plainPositionShift K k u) =
    fun k => plainPositionShift K h (plainPositionShift K (k - h) u) from funext he]
  change Tendsto (fun k => plainPositionShift K h (plainPositionShift K (k - h) u))
    (𝓝 h) (𝓝 (plainPositionShift K h (plainPositionShift K (h - h) u)))
  rw [sub_self, plainPositionShift_zero]
  exact (plainPositionShift K h).continuous.continuousAt.tendsto.comp
    ((tendsto_plainPositionShift_zero u).comp ht)

end KineticTheory.Boltzmann.AMUXY.JFA
