import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.CauchyProblem.Existence

/-!
# Duality for the Cauchy–Dirichlet problem

Let `u` solve `∂ₜu − ∇·(A ∇u) = 0` on `(T₀, T₁) × Ω` with `u(T₀) = f`, and let `v` solve the
equation with the transposed and time-reversed coefficients and `v(T₀) = g`. Then
`⟪u(T₁), g⟫ = ⟪f, v(T₁)⟫`.

## Main definitions

* `reversedAdjoint T₀ T₁ A`: the coefficients `(t, x) ↦ A(T₀ + T₁ − t, x)ᵀ`.

## Main results

* `exists_isWeakSolution_adjoint`: the two solutions and the duality identity.

## Implementation notes

The time reversal of a path in the Lions–Magenes space `W` is again in `W`. The identity is the
integration by parts formula for `t ↦ ⟪u(t), v(T₀ + T₁ − t)⟫`, where the terms with the coefficients
cancel.

## References

* L. C. Evans, *Partial Differential Equations*, American Mathematical Society, 2010, Section 7.1.
-/

open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal Topology InnerProductSpace

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {T₀ T₁ T lam Lam B : ℝ}
  {A : ℝ × E → E →L[ℝ] E}

/-- **The adjoint coefficients backwards in time**: `(t, x) ↦ A(T₀ + T₁ − t, x)ᵀ`. -/
def reversedAdjoint (T₀ T₁ : ℝ) (A : ℝ × E → E →L[ℝ] E) (z : ℝ × E) : E →L[ℝ] E :=
  ContinuousLinearMap.adjoint (A (T₀ + T₁ - z.1, z.2))

/-- The reversal of time preserves the measure on the cylinder. -/
theorem measurePreserving_reverse (T₀ T₁ : ℝ) (Ω : Opens E) :
    MeasurePreserving (fun z : ℝ × E ↦ (T₀ + T₁ - z.1, z.2))
      (volume.restrict (timeCylinder T₀ T₁ Ω)) (volume.restrict (timeCylinder T₀ T₁ Ω)) := by
  have h1 : MeasurePreserving (fun t : ℝ ↦ T₀ + T₁ - t) (volume.restrict (Ioo T₀ T₁))
      (volume.restrict (Ioo T₀ T₁)) := by
    have := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (T₀ + T₁)).restrict_preimage
      (measurableSet_Ioo (a := T₀) (b := T₁))
    simpa using this
  rw [restrict_timeCylinder]
  exact h1.prod (MeasurePreserving.id _)

/-- The adjoint coefficients are elliptic with the same constants. -/
theorem IsEllipticCoeff.reversedAdjoint
    (h : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A 0) :
    IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B (reversedAdjoint T₀ T₁ A) 0 where
  lam_pos := h.lam_pos
  aestronglyMeasurable :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_aestronglyMeasurable
      (h.aestronglyMeasurable.comp_measurePreserving (measurePreserving_reverse T₀ T₁ Ω))
  lower := by
    filter_upwards [(measurePreserving_reverse T₀ T₁ Ω).quasiMeasurePreserving.ae h.lower]
      with z hz ξ
    rw [Parabolic.reversedAdjoint, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    exact hz ξ
  upper := by
    filter_upwards [(measurePreserving_reverse T₀ T₁ Ω).quasiMeasurePreserving.ae h.upper] with z hz
    rw [Parabolic.reversedAdjoint, LinearIsometryEquiv.norm_map]
    exact hz
  aestronglyMeasurable_drift := h.aestronglyMeasurable_drift
  drift_le := h.drift_le
  bound_nonneg := h.bound_nonneg

/-- The reversal of time of a path in the Lions–Magenes space. -/
theorem memW_reverse {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {G : GelfandTriple V H}
    {v : ℝ → V} {v' : ℝ → StrongDual ℝ V} (h : G.MemW 0 T 2 2 v v') :
    G.MemW 0 T 2 2 (fun t ↦ v (T - t)) fun t ↦ -v' (T - t) := by
  have hq : MeasurePreserving (fun t : ℝ ↦ T - t) (volume.restrict (Ioo 0 T))
      (volume.restrict (Ioo 0 T)) := by
    have := (Measure.measurePreserving_sub_left (volume : Measure ℝ) T).restrict_preimage
      (measurableSet_Ioo (a := 0) (b := T))
    simpa using this
  refine ⟨h.1.comp_measurePreserving hq, (h.2.1.comp_measurePreserving hq).neg, ?_⟩
  have h1 : HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ G.jι (v t))
      ((-ContinuousLinearMap.id ℝ ℝ) (1 : ℝ)) (fun t ↦ -v' t) := by
    have e : (fun t ↦ -v' t) = (-1 : ℝ) • v' := by
      ext t
      simp
    rw [e]
    simpa using h.2.2.smul_direction (-1)
  have h2 := h1.comp_homeomorph_of_map_eq (μ := volume) (c := 1) (Homeomorph.subLeft T)
    (by
      rw [one_smul]
      exact (Measure.measurePreserving_sub_left (volume : Measure ℝ) T).map_eq)
    (fun x ↦ by simpa using (hasFDerivAt_id x).const_sub T)
    (contDiff_id.neg.add contDiff_const)
  convert h2 using 1
  · ext t
    simp [and_comm]
  · rfl
  · rfl

/-- **The duality identity on `(0, T)`** for the abstract evolution equations with the forms `a(t)`
and `a(T − t)ᵀ`. -/
private theorem inner_eq_of_paths (hT : 0 < T)
    {a a' : ℝ → H1Zero volume Ω ℝ →L[ℝ] H1Zero volume Ω ℝ →L[ℝ] ℝ}
    (haa : ∀ t u v, a' (T - t) u v = a t v u)
    {u v : ℝ → H1Zero volume Ω ℝ} {u' v' : ℝ → StrongDual ℝ (H1Zero volume Ω ℝ)}
    {uc vc : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hu : (h1Triple Ω).MemW 0 T 2 2 u u') (hv : (h1Triple Ω).MemW 0 T 2 2 v v')
    (hu' : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ w, u' t w + a t (u t) w = 0)
    (hv' : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ w, v' t w + a' t (v t) w = 0)
    (huc : ContinuousOn uc (Icc 0 T)) (hvc : ContinuousOn vc (Icc 0 T))
    (hue : ∀ᵐ t ∂volume.restrict (Ioo 0 T), uc t = (h1Triple Ω).ι (u t))
    (hve : ∀ᵐ t ∂volume.restrict (Ioo 0 T), vc t = (h1Triple Ω).ι (v t)) :
    ⟪uc T, vc 0⟫_ℝ = ⟪uc 0, vc T⟫_ℝ := by
  have hq : MeasurePreserving (fun t : ℝ ↦ T - t) (volume.restrict (Ioo 0 T))
      (volume.restrict (Ioo 0 T)) := by
    have := (Measure.measurePreserving_sub_left (volume : Measure ℝ) T).restrict_preimage
      (measurableSet_Ioo (a := 0) (b := T))
    simpa using this
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have h1 : T ∈ Icc 0 T := right_mem_Icc.2 hT.le
  have key := hu.inner_continuousRep_eq hT (memW_reverse hv) h0 h1
  have e1 := (h1Triple Ω).eqOn_continuousRep hT.ne huc hue
  have e2 := (h1Triple Ω).eqOn_continuousRep (u := fun t ↦ v (T - t)) hT.ne
    (ũ := fun t ↦ vc (T - t))
    (hvc.comp (by fun_prop) fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (hq.quasiMeasurePreserving.ae hve)
  rw [e1 h0, e1 h1, e2 h0, e2 h1] at key
  simp only [sub_self, sub_zero] at key
  rw [key, add_eq_left, intervalIntegral.integral_of_le hT.le, ← restrict_Ioo_eq_restrict_Ioc]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hu', hq.quasiMeasurePreserving.ae hv'] with t k1 k2
  have k3 := k1 (v (T - t))
  have k4 := k2 (u t)
  rw [haa] at k4
  simp only [neg_apply, Pi.zero_apply]
  linarith

/-- **Duality for the Cauchy–Dirichlet problem**: for `f, g ∈ L²(Ω)` there are solutions `u` of
`∂ₜu − ∇·(A ∇u) = 0` with `u(T₀) = f` and `v` of the equation with the coefficients
`A(T₀ + T₁ − t, x)ᵀ` with `v(T₀) = g`, continuous in time with values in `L²(Ω)`, and
`⟪u(T₁), g⟫ = ⟪f, v(T₁)⟫`. -/
theorem exists_isWeakSolution_adjoint [Nontrivial E] (hΩ : (Ω : Set E).Nonempty) (hT : T₀ < T₁)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A 0)
    (f g : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ∃ (u v : ℝ × E → ℝ) (Du Dv : ℝ × E → E →L[ℝ] ℝ)
      (uc vc : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))),
      IsWeakSolution T₀ T₁ Ω A 0 0 0 u Du ∧
      IsWeakSolution T₀ T₁ Ω (reversedAdjoint T₀ T₁ A) 0 0 0 v Dv ∧
      ContinuousOn uc (Icc T₀ T₁) ∧ ContinuousOn vc (Icc T₀ T₁) ∧ uc T₀ = f ∧ vc T₀ = g ∧
      (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁),
        uc t =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ u (t, x)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁),
        vc t =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ v (t, x)) ∧
      ⟪uc T₁, g⟫_ℝ = ⟪f, vc T₁⟫_ℝ := by
  obtain ⟨A₁, -, h1, -, h3, h4, -, h6, -⟩ := hA.exists_stronglyMeasurable
  have hT' : 0 < T₁ - T₀ := sub_pos.2 hT
  have hmS : Measurable (timeShift T₀ : ℝ × E → ℝ × E) :=
    (measurable_fst.add_const T₀).prodMk measurable_snd
  have hmR : Measurable (fun z : ℝ × E ↦ (T₀ + T₁ - z.1, z.2)) :=
    (measurable_fst.const_sub _).prodMk measurable_snd
  have h1' : StronglyMeasurable (reversedAdjoint T₀ T₁ A₁) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_stronglyMeasurable
      (h1.comp_measurable hmR)
  have h3' (z : ℝ × E) (ξ : E) : lam * ‖ξ‖ ^ 2 ≤ inner ℝ (reversedAdjoint T₀ T₁ A₁ z ξ) ξ := by
    rw [Parabolic.reversedAdjoint, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    exact h3 _ ξ
  have h4' (z : ℝ × E) : ‖reversedAdjoint T₀ T₁ A₁ z‖ ≤ max lam Lam := by
    rw [Parabolic.reversedAdjoint, LinearIsometryEquiv.norm_map]
    exact h4 _
  have h6' : reversedAdjoint T₀ T₁ A =ᵐ[volume.restrict (timeCylinder T₀ T₁ Ω)]
      reversedAdjoint T₀ T₁ A₁ := by
    filter_upwards [(measurePreserving_reverse T₀ T₁ Ω).quasiMeasurePreserving.ae h6] with z hz
    rw [Parabolic.reversedAdjoint, Parabolic.reversedAdjoint, hz]
  have hb : StronglyMeasurable (0 : ℝ × E → E) := stronglyMeasurable_zero
  have hb0 (z : ℝ × E) : ‖(0 : ℝ × E → E) z‖ ≤ 0 := by simp
  obtain ⟨a, M, θ, γ, ha, hform⟩ := exists_parabolicForm hA.lam_pos (h1.comp_measurable hmS) hb
    (fun z ↦ h3 _) (fun z ↦ h4 _) hb0 Ω
  obtain ⟨a', M', θ', γ', ha', hform'⟩ := exists_parabolicForm hA.lam_pos
    (h1'.comp_measurable hmS) hb (fun z ↦ h3' _) (fun z ↦ h4' _) hb0 Ω
  obtain ⟨u, u', uc, hu, hueq, huc, hue, hu0⟩ := exists_path hΩ hT' ha f
  obtain ⟨v, v', vc, hv, hveq, hvc, hve, hv0⟩ := exists_path hΩ hT' ha' g
  obtain ⟨U, DU, hU, hU0, hcU⟩ := exists_isWeakSolution_of_path hT'
    (IsEllipticCoeff.of_forall hA.lam_pos (h1.comp_measurable hmS) hb
      (fun z ↦ h3 _) (fun z ↦ h4 _) hb0) hform hu hueq hue
  obtain ⟨V, DV, hV, hV0, hcV⟩ := exists_isWeakSolution_of_path hT'
    (IsEllipticCoeff.of_forall hA.lam_pos (h1'.comp_measurable hmS) hb
      (fun z ↦ h3' _) (fun z ↦ h4' _) hb0) hform' hv hveq hve
  have haa (t : ℝ) (w w' : H1Zero volume Ω ℝ) : a' (T₁ - T₀ - t) w w' = a t w' w := by
    rw [hform, hform']
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have e : ((T₀ + T₁ - (T₁ - T₀ - t + T₀), x) : ℝ × E) = (t + T₀, x) := by
      congr 1
      ring
    simp only [Function.comp_apply, timeShift, Parabolic.reversedAdjoint, Pi.zero_apply, map_zero,
      mul_zero, add_zero, e]
    rw [← inner_gradOf, ContinuousLinearMap.adjoint_inner_right, real_inner_comm, inner_gradOf]
  have hdual := inner_eq_of_paths hT' haa hu hv hueq hveq huc hvc hue hve
  obtain ⟨j1, -, j3, j4⟩ := isWeakSolution_translate_path (f := 0) (F := 0) (b := 0) hU hU0 huc hcU
  obtain ⟨k1, -, k3, k4⟩ := isWeakSolution_translate_path (f := 0) (F := 0) (b := 0) hV hV0 hvc hcV
  refine ⟨_, _, _, _, _, _, j1.congr_coeff h6 .rfl, k1.congr_coeff h6' .rfl, j3, k3, by simpa using
    hu0, by simpa using hv0, j4, k4, ?_⟩
  rw [hu0, hv0] at hdual
  simpa [sub_eq_add_neg] using hdual

end EllipticRegularity.Parabolic
