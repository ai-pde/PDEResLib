import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.MacroSliceExpansion

/-!
# Weak spatial differentiation of the velocity graph sections

The collision moments of the macroscopic system are computed from velocity graph sections
`x ↦ g(x, ·) ∈ L²_v ∩ D_v`. This file shows that spatial weak derivatives commute with taking
sections, so that `x ↦ ∂^α_x g(x, ·)` is a weak derivative of the section field with values in the
velocity graph; equality is checked against Schwartz probes in the `L²_v` coordinate.

## Main results

* `HasWeakLineDeriv.velocitySlice_of_energy`: the commutation.
* `spatialVelocitySection`, `memLp_spatialVelocitySection`,
  `hasWeakLineDeriv_spatialVelocitySection`, `memWkp_spatialVelocitySection_one`: the section fields
  and their Sobolev regularity.
-/

open Filter MeasureTheory PDEResLib TopologicalSpace
open scoped ENNReal LineDeriv RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "D" => VelocityDissipationSpace
local notation "L" => Lp ℝ 2 (volume : Measure V)

/-- The `L²_v` coordinate of the velocity graph as a bounded linear map. -/
private def sectionVelocityL2 {K : CollisionKernel 3} : D K →L[ℝ] L :=
  (show D K →ₗ[ℝ] L from
    { toFun := VelocityDissipationSpace.toL2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).mkContinuous 1 fun u => by
    change ‖u.val.fst‖ ≤ 1 * ‖u.val‖
    rw [one_mul]
    exact WithLp.norm_fst_le _ u.val

/-- Probing a velocity section with a Schwartz function gives the velocity moment. -/
private theorem sectionProbe_apply_ae {K : CollisionKernel 3} {f : Phase → ℝ}
    (hf : Measurable f) (hf₂ : MemLp f 2 volume) (hfD : sliceDissipation K f ≠ ⊤)
    (ψ : 𝓢(V, ℝ)) :
    (fun x => ⟪ψ.toLp 2 volume, sectionVelocityL2 (velocitySlice K f x)⟫) =ᵐ[volume]
      velocityMoment (volume : Measure V) f ψ := by
  filter_upwards [ae_finite_velocity_section hf hf₂ hfD] with x hx
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.2.2, ψ.coeFn_toLp 2 volume] with v hv hψ
  change ⟪(ψ.toLp 2 volume) v, (velocitySlice K f x).toL2 v⟫ = f (x, v) * ψ v
  rw [Real.inner_apply, hv, hψ, mul_comm]

/-- Two elements of `L²_v` with the same Schwartz probes are equal. -/
private theorem eq_velocityL2_of_schwartz_probes {u v : L}
    (h : ∀ ψ : 𝓢(V, ℝ), ⟪ψ.toLp 2 volume, u⟫ = ⟪ψ.toLp 2 volume, v⟫) : u = v := by
  have hS : DenseRange (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure V)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  have hLin : innerSL ℝ u = innerSL ℝ v := by
    apply ContinuousLinearMap.ext_on (hS.mono Submodule.subset_span)
    rintro _ ⟨ψ, rfl⟩
    change ⟪u, ψ.toLp 2 volume⟫ = ⟪v, ψ.toLp 2 volume⟫
    simpa only [real_inner_comm] using h ψ
  exact ext_inner_left ℝ fun x => by
    simpa only [innerSL_apply_apply, real_inner_comm] using congrArg (fun A => A x) hLin

/-- Spatial weak derivatives commute with taking values in the
velocity dissipation graph. Equality of graph integrals is checked
through the injective ordinary velocity coordinate. -/
theorem HasWeakLineDeriv.velocitySlice_of_energy {K : CollisionKernel 3} {f g : Phase → ℝ} {d : V}
    (h : HasWeakLineDeriv volume ⊤ f (d, 0) g)
    (hf : Measurable f) (hg : Measurable g) (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume)
    (hfD : sliceDissipation K f ≠ ⊤) (hgD : sliceDissipation K g ≠ ⊤) :
    HasWeakLineDeriv volume ⊤ (velocitySlice K f) d (velocitySlice K g) := by
  let F := velocitySlice K f
  let G := velocitySlice K g
  have hF := memLp_velocitySlice_of_energy hf hf₂ hfD
  have hG := memLp_velocitySlice_of_energy hg hg₂ hgD
  rw [hasWeakLineDeriv_iff_integral]
  refine ⟨(hF.locallyIntegrable (by norm_num)).locallyIntegrableOn _,
    (hG.locallyIntegrable (by norm_num)).locallyIntegrableOn _, fun φ => ?_⟩
  let a := fun x : V => fderiv ℝ φ x d
  let b := (φ : V → ℝ)
  let φS := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hφ : MemLp b 2 volume := φS.memLp _ _
  have ha : MemLp a 2 volume := by
    rw [show a = ((∂_{d} φS : 𝓢(V, ℝ)) : V → ℝ) from
      funext fun x => (SchwartzMap.lineDerivOp_apply_eq_fderiv d φS x).symm]
    exact SchwartzMap.memLp _ _ _
  have hi₁ : Integrable (fun x => a x • F x) volume := memLp_one_iff_integrable.mp
    (hF.smul (r := 1) ha)
  have hi₂ : Integrable (fun x => b x • G x) volume := memLp_one_iff_integrable.mp
    (hG.smul (r := 1) hφ)
  apply velocityDissipation_ext_toL2
  change sectionVelocityL2 (∫ x, a x • F x) = sectionVelocityL2 (-(∫ x, b x • G x))
  let u := sectionVelocityL2 (∫ x, a x • F x)
  let v := sectionVelocityL2 (-(∫ x, b x • G x))
  have hEq (ψ : 𝓢(V, ℝ)) : ⟪ψ.toLp 2 volume, u⟫ = ⟪ψ.toLp 2 volume, v⟫ := by
    let B := (innerSL ℝ (ψ.toLp 2 volume)).comp (sectionVelocityL2 (K := K))
    change B (∫ x, a x • F x) = B (-(∫ x, b x • G x))
    rw [map_neg, ← B.integral_comp_comm hi₁, ← B.integral_comp_comm hi₂]
    simp only [map_smul]
    have h₁ : (∫ x, a x • B (F x)) = ∫ x, a x * velocityMoment volume f ψ x :=
      integral_congr_ae ((sectionProbe_apply_ae hf hf₂ hfD ψ).mono fun x hx =>
        congrArg (a x * ·) hx)
    have h₂ : (∫ x, b x • B (G x)) = ∫ x, b x * velocityMoment volume g ψ x :=
      integral_congr_ae ((sectionProbe_apply_ae hg hg₂ hgD ψ).mono fun x hx =>
        congrArg (b x * ·) hx)
    rw [h₁, h₂]
    have hh := (hasWeakLineDeriv_iff_integral.mp (h.velocityMoment hf₂ hg₂ ψ)).2.2 φ
    exact hh
  exact eq_velocityL2_of_schwartz_probes hEq

local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))

/-- Velocity graph sections of an ordinary spatial derivative. -/
def spatialVelocitySection {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (a : Fin 3 → ℕ) : V → D K :=
  velocitySlice K (spatialDerivativeRepresentative u (momentSpatialIndex a))

/-- The section field of a stored component is the velocity slice of that component. -/
theorem spatialVelocitySection_eq_component {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (a : PhaseDerivativeIndex (derivativeOrders N 0)) :
    spatialVelocitySection u (macroSpatialIndex a) = velocitySlice K (u.toEnergy.components a) := by
  rw [spatialVelocitySection, momentSpatialIndex_macroSpatialIndex,
    spatialDerivativeRepresentative_component]

/-- The section field of each available spatial derivative is square integrable in `x`. -/
theorem memLp_spatialVelocitySection {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) {a : Fin 3 → ℕ} (ha : (∑ j, a j) ≤ N) :
    MemLp (spatialVelocitySection u a) 2 volume := by
  let i : PhaseDerivativeIndex (derivativeOrders N 0) :=
    ⟨momentSpatialIndex a, momentSpatialIndex_mem ha⟩
  have h := finite_spatialGraphComponent u i
  unfold spatialVelocitySection
  rw [show momentSpatialIndex a = i.val from rfl, spatialDerivativeRepresentative_component]
  exact memLp_velocitySlice_of_energy h.1 h.2.1 h.2.2

/-- The section field of `∂^a` has weak derivative the section field of `∂^{a+eⱼ}`, below the top
order. -/
theorem hasWeakLineDeriv_spatialVelocitySection {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) {a : Fin 3 → ℕ} (ha : (∑ j, a j) < N) (j : Fin 3) :
    HasWeakLineDeriv volume ⊤ (spatialVelocitySection u a) (EuclideanSpace.single j 1)
      (spatialVelocitySection u (a + Pi.single j 1)) := by
  have ha' : (∑ k, (a + Pi.single j 1 : Fin 3 → ℕ) k) ≤ N := by
    classical
    simp [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single']
    omega
  have hi := momentSpatialIndex_mem ha'
  rw [momentSpatialIndex_add_single] at hi
  let i : PhaseDerivativeIndex (derivativeOrders N 0) :=
    ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
  let k : PhaseDerivativeIndex (derivativeOrders N 0) :=
    ⟨momentSpatialIndex a + Pi.single (.inl j) 1, hi⟩
  have hw := spatialDerivativeRepresentative_hasWeakDerivatives u (momentSpatialIndex a) (.inl j) hi
  change HasWeakLineDeriv volume ⊤ (spatialDerivativeRepresentative u i.val)
    (EuclideanSpace.single j 1, 0) (spatialDerivativeRepresentative u k.val) at hw
  rw [spatialDerivativeRepresentative_component, spatialDerivativeRepresentative_component] at hw
  unfold spatialVelocitySection
  rw [momentSpatialIndex_add_single, show momentSpatialIndex a = i.val from rfl,
    show i.val + Pi.single (.inl j) 1 = k.val from rfl, spatialDerivativeRepresentative_component,
    spatialDerivativeRepresentative_component]
  have hF := finite_spatialGraphComponent u i
  have hG := finite_spatialGraphComponent u k
  exact HasWeakLineDeriv.velocitySlice_of_energy hw hF.1 hG.1 hF.2.1 hG.2.1 hF.2.2 hG.2.2

/-- Every spatial derivative below the top order has one further
Sobolev derivative as a velocity-graph-valued function. -/
theorem memWkp_spatialVelocitySection_one {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) {a : Fin 3 → ℕ} (ha : (∑ j, a j) < N) :
    MemWkp volume ⊤ 2 1 (spatialVelocitySection u a) := by
  refine memWkp_iff_exists_multiIndex.mpr ⟨fun b => spatialVelocitySection u (a + b), by simp,
    ?_, fun b hb => ?_⟩
  · intro b hb j
    have he : b = 0 := funext fun i => by
      have hi := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact Nat.eq_zero_of_le_zero (by omega : b i ≤ 0)
    subst b
    simpa only [add_zero, zero_add] using hasWeakLineDeriv_spatialVelocitySection u ha j
  · rw [restrict_top_eq]
    apply memLp_spatialVelocitySection u
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    omega

end KineticTheory.Boltzmann.AMUXY.JFA
