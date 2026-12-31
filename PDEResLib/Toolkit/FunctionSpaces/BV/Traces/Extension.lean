import PDEResLib.Toolkit.FunctionSpaces.BV.Traces.GaussGreen

/-!
# Extension by zero and gluing of functions of bounded variation

Unlike a Sobolev function, a function `u ∈ BV(Ω; F)` on a bounded `C¹` domain can be extended by
zero: the extension is in `BV(E; F)`, and its gradient is `Du ⌞ Ω - T ⊗ ν σ`, where `T` is the trace
of `u`, `ν` the outward normal and `σ` the surface measure of `∂Ω`. More generally functions of
bounded variation on two disjoint `C¹` domains can be glued; on the common part of the boundaries
the variation of the result is `|T₁ - T₂| σ` (Evans–Gariepy §5.4, Theorem 1; Ambrosio–Fusco–Pallara
§3.7).

## Main results

* `PDEResLib.MemBV.memBV_indicator`: the extension by zero is in `BV(E; F)`.
* `PDEResLib.IsBVTrace.variationMeasure_indicator`: `|D(1_Ω u)| = |Du| + |T| σ`.
* `PDEResLib.outwardNormal_eq_neg_of_disjoint`: the outward normals of disjoint domains are opposite
  on the common boundary.
* `PDEResLib.memBV_glue`, `PDEResLib.variationMeasure_glue`: gluing on disjoint `C¹` domains.
* `PDEResLib.variationMeasure_glue_interface`: the variation on the interface is `|T₁ - T₂| σ`.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology Metric Bornology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### Integration against a sum of measures carried by disjoint sets -/

section Piecewise

variable {X : Type*} [MeasurableSpace X] {ν₁ ν₂ : Measure X} {S : Set X} [DecidablePred (· ∈ S)]
  {G : Type*} [NormedAddCommGroup G]

omit [NormedAddCommGroup G] in
/-- If `ν₁` is carried by `S`, a function given piecewise is a.e. equal to its first piece. -/
theorem piecewise_ae_eq_left (h : ν₁ Sᶜ = 0) (g₁ g₂ : X → G) : S.piecewise g₁ g₂ =ᵐ[ν₁] g₁ :=
  (show ∀ᵐ x ∂ν₁, x ∈ S from h).mono fun _ hx ↦ piecewise_eq_of_mem _ _ _ hx

omit [NormedAddCommGroup G] in
/-- If `ν₂ S = 0`, a function given piecewise is a.e. equal to its second piece. -/
theorem piecewise_ae_eq_right (h : ν₂ S = 0) (g₁ g₂ : X → G) : S.piecewise g₁ g₂ =ᵐ[ν₂] g₂ :=
  (measure_eq_zero_iff_ae_notMem.1 h).mono fun _ hx ↦ piecewise_eq_of_notMem _ _ _ hx

/-- A function given piecewise is integrable for the sum of two measures carried by the pieces. -/
theorem integrable_piecewise_add (h₁ : ν₁ Sᶜ = 0) (h₂ : ν₂ S = 0) {g₁ g₂ : X → G}
    (hg₁ : Integrable g₁ ν₁) (hg₂ : Integrable g₂ ν₂) :
    Integrable (S.piecewise g₁ g₂) (ν₁ + ν₂) :=
  (hg₁.congr (piecewise_ae_eq_left h₁ g₁ g₂).symm).add_measure
    (hg₂.congr (piecewise_ae_eq_right h₂ g₁ g₂).symm)

/-- The density of a function given piecewise, for the sum of two measures carried by the pieces. -/
theorem withDensity_piecewise_add (h₁ : ν₁ Sᶜ = 0) (h₂ : ν₂ S = 0) (g₁ g₂ : X → G) :
    (ν₁ + ν₂).withDensity (fun x ↦ ‖S.piecewise g₁ g₂ x‖ₑ) =
      ν₁.withDensity (fun x ↦ ‖g₁ x‖ₑ) + ν₂.withDensity (fun x ↦ ‖g₂ x‖ₑ) := by
  rw [withDensity_add_measure]
  congr 1
  · exact withDensity_congr_ae ((piecewise_ae_eq_left h₁ g₁ g₂).mono fun x hx ↦ by simp only [hx])
  · exact withDensity_congr_ae ((piecewise_ae_eq_right h₂ g₁ g₂).mono fun x hx ↦ by simp only [hx])

omit [NormedAddCommGroup G] in
/-- The pairing of a function given piecewise with a bounded function, for the sum of two measures
carried by the pieces. -/
theorem integral_inner_piecewise_add [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (h₁ : ν₁ Sᶜ = 0) (h₂ : ν₂ S = 0) {g₁ g₂ φ : X → G}
    (hφ₁ : Integrable (fun x ↦ ⟪g₁ x, φ x⟫) ν₁)
    (hφ₂ : Integrable (fun x ↦ ⟪g₂ x, φ x⟫) ν₂) :
    ∫ x, ⟪S.piecewise g₁ g₂ x, φ x⟫ ∂(ν₁ + ν₂) =
      ∫ x, ⟪g₁ x, φ x⟫ ∂ν₁ + ∫ x, ⟪g₂ x, φ x⟫ ∂ν₂ := by
  have e₁ : (fun x ↦ ⟪S.piecewise g₁ g₂ x, φ x⟫) =ᵐ[ν₁] fun x ↦ ⟪g₁ x, φ x⟫ :=
    (piecewise_ae_eq_left h₁ g₁ g₂).mono fun x hx ↦ by simp only [hx]
  have e₂ : (fun x ↦ ⟪S.piecewise g₁ g₂ x, φ x⟫) =ᵐ[ν₂] fun x ↦ ⟪g₂ x, φ x⟫ :=
    (piecewise_ae_eq_right h₂ g₁ g₂).mono fun x hx ↦ by simp only [hx]
  rw [integral_add_measure (hφ₁.congr e₁.symm) (hφ₂.congr e₂.symm), integral_congr_ae e₁,
    integral_congr_ae e₂]

end Piecewise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Ω Ω₁ Ω₂ : Opens E}

/-- The pairing of an integrable function with a test function is integrable. -/
private theorem integrable_inner_test {ν : Measure E} {g : E → HSHom E F} (hg : Integrable g ν)
    (Φ : 𝓓((⊤ : Opens E), HSHom E F)) : Integrable (fun x ↦ ⟪g x, Φ x⟫) ν := by
  obtain ⟨M, hM⟩ := Φ.hasCompactSupport.exists_bound_of_continuous Φ.continuous
  refine (hg.norm.mul_const M).mono' (hg.aestronglyMeasurable.inner
    Φ.continuous.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _))

omit [MeasurableSpace E] [BorelSpace E] in
/-- The norm of the sum of two boundary terms with opposite normals. -/
private theorem norm_neg_tensor_add_neg_tensor (n : E) (a b : F) :
    ‖-HSHom.tensor n a + -HSHom.tensor (-n) b‖ = ‖n‖ * ‖a - b‖ := by
  have h : -HSHom.tensor n a + -HSHom.tensor (-n) b = HSHom.tensor n (b - a) := by
    refine HSHom.ext_eval fun v ↦ ?_
    simp only [map_add, map_neg, HSHom.eval_tensor, inner_neg_left, neg_smul, neg_neg, smul_sub]
    abel
  rw [h, HSHom.norm_tensor, norm_sub_rev]

/-- **The variation measure from a gradient in two mutually singular parts**: if the distributional
gradient of `u` is `g₁ ν₁ + g₂ ν₂`, where `ν₁` is carried by `S` and `ν₂` by the complement of `S`,
then `|Du| = |g₁| ν₁ + |g₂| ν₂`. -/
theorem variationMeasure_eq_withDensity_add {μ : Measure E} {u : E → F}
    (hu : LocallyIntegrableOn u (⊤ : Opens E) μ) {ν₁ ν₂ : Measure E} [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] {S : Set E} (h₁ : ν₁ Sᶜ = 0) (h₂ : ν₂ S = 0) {g₁ g₂ : E → HSHom E F}
    (hg₁ : Integrable g₁ ν₁) (hg₂ : Integrable g₂ ν₂)
    (h : ∀ Φ : 𝓓((⊤ : Opens E), HSHom E F), ∫ x, ⟪u x, fieldDiv Φ x⟫ ∂μ =
      -(∫ x, ⟪g₁ x, Φ x⟫ ∂ν₁ + ∫ x, ⟪g₂ x, Φ x⟫ ∂ν₂)) :
    variationMeasure μ ⊤ u =
      ν₁.withDensity (fun x ↦ ‖g₁ x‖ₑ) + ν₂.withDensity (fun x ↦ ‖g₂ x‖ₑ) := by
  classical
  have hi := integrable_piecewise_add h₁ h₂ hg₁ hg₂
  have key := MemBV.variationMeasure_eq_withDensity (Ω := (⊤ : Opens E)) hu (ν := ν₁ + ν₂)
    hi.integrableOn fun Φ ↦ by
      rw [Opens.coe_top, Measure.restrict_univ, Measure.restrict_univ, h Φ,
        integral_inner_piecewise_add h₁ h₂ (integrable_inner_test hg₁ Φ)
          (integrable_inner_test hg₂ Φ)]
  rw [key, Opens.coe_top, Measure.restrict_univ, withDensity_piecewise_add h₁ h₂]

/-- The density of `Du` with respect to `|Du|` has norm `1`, so `|gradDensity| |Du| = |Du|`. -/
theorem MemBV.withDensity_eNorm_gradDensity [CompleteSpace F] {μ : Measure E} {u : E → F}
    (hu : MemBV μ Ω u) : (variationMeasure μ Ω u).withDensity (fun x ↦ ‖gradDensity μ Ω u x‖ₑ) =
      variationMeasure μ Ω u := by
  conv_rhs => rw [← withDensity_one (μ := variationMeasure μ Ω u)]
  refine withDensity_congr_ae (hu.norm_gradDensity.mono fun x hx ↦ ?_)
  dsimp only
  rw [← ofReal_norm, hx, ENNReal.ofReal_one, Pi.one_apply]

variable [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- The boundary of an open set does not meet the set: `σ(Ω) = 0`. -/
theorem boundaryMeasure_self_eq_zero [NormedSpace ℝ E]
    (Ω : Opens E) : boundaryMeasure (Ω : Set E) Ω = 0 := by
  rw [boundaryMeasure_apply, (disjoint_frontier_iff_isOpen.2 Ω.isOpen).symm.inter_eq, measure_empty]

omit [FiniteDimensional ℝ F] in
/-- The extension by zero is integrable. -/
private theorem MemBV.integrable_indicator {u : E → F} (hu : MemBV volume Ω u) :
    Integrable ((Ω : Set E).indicator u) :=
  hu.integrableOn.integrable_indicator Ω.isOpen.measurableSet

/-- The distributional gradient of the extension by zero. -/
theorem IsBVTrace.integral_inner_indicator_fieldDiv_eq (hΩ : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {u : E → F} (hu : MemBV volume Ω u)
    {T : Lp F 1 (boundaryMeasure (Ω : Set E))} (hT : IsBVTrace volume Ω u T)
    (Φ : 𝓓((⊤ : Opens E), HSHom E F)) :
    ∫ x, ⟪(Ω : Set E).indicator u x, fieldDiv Φ x⟫ =
      -(∫ x, ⟪gradDensity volume Ω u x, Φ x⟫ ∂variationMeasure volume Ω u +
        ∫ x, ⟪-HSHom.tensor (outwardNormal (Ω : Set E) x) (T x), Φ x⟫
          ∂boundaryMeasure (Ω : Set E)) := by
  have h := hT.setIntegral_inner_fieldDiv_eq hΩ hb hu (Φ.contDiff.of_le (by simp))
  have e1 : ∫ x, ⟪(Ω : Set E).indicator u x, fieldDiv Φ x⟫ = ∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ := by
    rw [← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ (Ω : Set E) <;> simp [hx]
  simp only [inner_neg_left, HSHom.inner_tensor_left, integral_neg]
  rw [e1, h]
  ring

/-- **The gradient of the extension by zero**: `|D(1_Ω u)| = |Du| + |T| σ`, where `T` is the trace
of `u ∈ BV(Ω; F)` on the boundary of the bounded `C¹` domain `Ω`. -/
theorem IsBVTrace.variationMeasure_indicator (hΩ : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {u : E → F} (hu : MemBV volume Ω u)
    {T : Lp F 1 (boundaryMeasure (Ω : Set E))} (hT : IsBVTrace volume Ω u T) :
    variationMeasure volume ⊤ ((Ω : Set E).indicator u) = variationMeasure volume Ω u +
      (boundaryMeasure (Ω : Set E)).withDensity fun x ↦ ‖T x‖ₑ := by
  have := (hΩ.hasLipschitzBoundary le_rfl).isFiniteMeasure_boundaryMeasure hb
  have := hu.isFiniteMeasure_variationMeasure
  rw [variationMeasure_eq_withDensity_add
    (hu.integrable_indicator.locallyIntegrable.locallyIntegrableOn _)
    (S := (Ω : Set E)) variationMeasure_compl (boundaryMeasure_self_eq_zero Ω)
    hu.integrable_gradDensity (hΩ.integrable_tensor_outwardNormal (L1.integrable_coeFn T)).neg
    (hT.integral_inner_indicator_fieldDiv_eq hΩ hb hu), hu.withDensity_eNorm_gradDensity]
  congr 1
  refine withDensity_congr_ae (ae_mem_frontier_boundaryMeasure.mono fun x hx ↦ ?_)
  dsimp only
  rw [Pi.neg_apply, eNorm_neg, ← ofReal_norm, HSHom.norm_tensor, hΩ.norm_outwardNormal le_rfl hx,
    one_mul, ofReal_norm]

/-- **Extension by zero**: `1_Ω u ∈ BV(E; F)` for `u ∈ BV(Ω; F)`, `Ω` a bounded `C¹` domain, with
`|D(1_Ω u)|(E) = |Du|(Ω) + ‖T‖_{L¹(∂Ω)}`. -/
theorem IsBVTrace.variation_indicator (hΩ : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {u : E → F} (hu : MemBV volume Ω u)
    {T : Lp F 1 (boundaryMeasure (Ω : Set E))} (hT : IsBVTrace volume Ω u T) :
    variation volume ⊤ ((Ω : Set E).indicator u) = variation volume Ω u + ‖T‖ₑ := by
  have hi := hu.integrable_indicator
  rw [← variationMeasure_univ (hi.locallyIntegrable.locallyIntegrableOn _),
    hT.variationMeasure_indicator hΩ hb hu, add_apply,
    variationMeasure_univ hu.locallyIntegrableOn, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, Lp.eNorm_def,
    eLpNorm_one_eq_lintegral_eNorm (L1.integrable_coeFn T).aestronglyMeasurable]

/-- The extension by zero of a function of bounded variation on a bounded `C¹` domain has bounded
variation. -/
theorem MemBV.memBV_indicator (hΩ : HasCkBoundary 1 (Ω : Set E)) (hb : IsBounded (Ω : Set E))
    {u : E → F} (hu : MemBV volume Ω u) : MemBV volume ⊤ ((Ω : Set E).indicator u) := by
  have hT := hu.isBVTrace_bvTrace (hΩ.hasLipschitzBoundary le_rfl) hb
  refine ⟨?_, ?_⟩
  · rw [Opens.coe_top, Measure.restrict_univ]
    exact memLp_one_iff_integrable.2 hu.integrable_indicator
  · rw [hT.variation_indicator hΩ hb hu]
    exact ENNReal.add_lt_top.2 ⟨hu.2, eNorm_lt_top⟩

/-! ### Gluing -/

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- **The outward normals of disjoint sets are opposite** at a common boundary point. -/
theorem IsOutwardNormal.eq_neg_of_disjoint {A B : Set E} (hAB : Disjoint A B) {x n m : E}
    (hn : IsOutwardNormal A x n) (hm : IsOutwardNormal B x m) : m = -n := by
  by_contra hne
  have h1 : -1 < ⟪n, m⟫ := by
    refine lt_of_le_of_ne ?_ fun h ↦ hne ?_
    · have := (abs_le.1 (abs_real_inner_le_norm n m)).1
      rwa [hn.norm_eq_one, hm.norm_eq_one, one_mul] at this
    · refine ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) ?_ hm.norm_eq_one).1 ?_).symm
      · rw [norm_neg, hn.norm_eq_one]
      · rw [inner_neg_left, ← h, neg_neg]
  have hw1 : ⟪-(n + m), n⟫ < 0 := by
    rw [inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq, hn.norm_eq_one,
      real_inner_comm]
    linarith
  have hw2 : ⟪-(n + m), m⟫ < 0 := by
    rw [inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq, hm.norm_eq_one]
    linarith
  obtain ⟨t, h2, h3⟩ := ((hn.eventually_mem_interior hw1).and
    (hm.eventually_mem_interior hw2)).exists
  exact disjoint_left.1 hAB (interior_subset h2) (interior_subset h3)

omit [MeasurableSpace E] [BorelSpace E] in
/-- On the common boundary of two disjoint `C¹` domains the outward normals are opposite. -/
theorem outwardNormal_eq_neg_of_disjoint (h₁ : HasCkBoundary 1 (Ω₁ : Set E))
    (h₂ : HasCkBoundary 1 (Ω₂ : Set E)) (hd : Disjoint (Ω₁ : Set E) Ω₂) {x : E}
    (hx₁ : x ∈ frontier (Ω₁ : Set E)) (hx₂ : x ∈ frontier (Ω₂ : Set E)) :
    outwardNormal (Ω₂ : Set E) x = -outwardNormal (Ω₁ : Set E) x :=
  (h₁.isOutwardNormal_outwardNormal le_rfl hx₁).eq_neg_of_disjoint hd
    (h₂.isOutwardNormal_outwardNormal le_rfl hx₂)

variable (Ω₁ Ω₂) in
/-- The function equal to `u₁` on `Ω₁`, to `u₂` on `Ω₂`, and `0` elsewhere (for disjoint `Ω₁`,
`Ω₂`). -/
def glue (u₁ u₂ : E → F) : E → F :=
  (Ω₁ : Set E).indicator u₁ + (Ω₂ : Set E).indicator u₂

/-- **Gluing**: functions of bounded variation on two bounded `C¹` domains can be glued. -/
theorem memBV_glue (h₁ : HasCkBoundary 1 (Ω₁ : Set E)) (hb₁ : IsBounded (Ω₁ : Set E))
    (h₂ : HasCkBoundary 1 (Ω₂ : Set E)) (hb₂ : IsBounded (Ω₂ : Set E)) {u₁ u₂ : E → F}
    (hu₁ : MemBV volume Ω₁ u₁) (hu₂ : MemBV volume Ω₂ u₂) :
    MemBV volume ⊤ (glue Ω₁ Ω₂ u₁ u₂) :=
  (hu₁.memBV_indicator h₁ hb₁).add (hu₂.memBV_indicator h₂ hb₂)

variable (Ω₁ Ω₂) in
/-- The surface measure on the union of the boundaries of `Ω₁` and `Ω₂`. -/
def unionBoundaryMeasure : Measure E :=
  (μHE[Module.finrank ℝ E - 1] : Measure E).restrict
    (frontier (Ω₁ : Set E) ∪ frontier (Ω₂ : Set E))

/-- The jump of the glued function: `|T₁ - T₂|` on the common boundary, `|Tᵢ|` on the rest of the
boundary of `Ωᵢ`. -/
def glueJump (Ω₁ Ω₂ : Opens E) (T₁ T₂ : E → F) (x : E) : F :=
  (frontier (Ω₁ : Set E)).indicator T₁ x - (frontier (Ω₂ : Set E)).indicator T₂ x

/-- **The gradient of a glued function**: for `uᵢ ∈ BV(Ωᵢ; F)` with traces `Tᵢ` on two disjoint
bounded `C¹` domains, `|D(1_{Ω₁} u₁ + 1_{Ω₂} u₂)|` is `|Du₁| + |Du₂|` plus the surface measure of
`∂Ω₁ ∪ ∂Ω₂` with the density `|1_{∂Ω₁} T₁ - 1_{∂Ω₂} T₂|`. -/
theorem variationMeasure_glue (h₁ : HasCkBoundary 1 (Ω₁ : Set E)) (hb₁ : IsBounded (Ω₁ : Set E))
    (h₂ : HasCkBoundary 1 (Ω₂ : Set E)) (hb₂ : IsBounded (Ω₂ : Set E))
    (hd : Disjoint (Ω₁ : Set E) Ω₂) {u₁ u₂ : E → F}
    (hu₁ : MemBV volume Ω₁ u₁) (hu₂ : MemBV volume Ω₂ u₂)
    {T₁ : Lp F 1 (boundaryMeasure (Ω₁ : Set E))} {T₂ : Lp F 1 (boundaryMeasure (Ω₂ : Set E))}
    (hT₁ : IsBVTrace volume Ω₁ u₁ T₁) (hT₂ : IsBVTrace volume Ω₂ u₂ T₂) :
    variationMeasure volume ⊤ (glue Ω₁ Ω₂ u₁ u₂) =
      variationMeasure volume Ω₁ u₁ + variationMeasure volume Ω₂ u₂ +
        (unionBoundaryMeasure Ω₁ Ω₂).withDensity fun x ↦ ‖glueJump Ω₁ Ω₂ T₁ T₂ x‖ₑ := by
  classical
  have hf₁ := (h₁.hasLipschitzBoundary le_rfl).isFiniteMeasure_boundaryMeasure hb₁
  have hf₂ := (h₂.hasLipschitzBoundary le_rfl).isFiniteMeasure_boundaryMeasure hb₂
  have := hu₁.isFiniteMeasure_variationMeasure
  have := hu₂.isFiniteMeasure_variationMeasure
  have hle : unionBoundaryMeasure Ω₁ Ω₂ ≤
      boundaryMeasure (Ω₁ : Set E) + boundaryMeasure (Ω₂ : Set E) :=
    Measure.restrict_union_le _ _
  have hσ : IsFiniteMeasure (unionBoundaryMeasure Ω₁ Ω₂) := isFiniteMeasure_of_le _ hle
  have hr₁ : (unionBoundaryMeasure Ω₁ Ω₂).restrict (frontier (Ω₁ : Set E)) =
      boundaryMeasure (Ω₁ : Set E) := by
    rw [unionBoundaryMeasure, Measure.restrict_restrict isClosed_frontier.measurableSet,
      inter_eq_left.2 subset_union_left]
  have hr₂ : (unionBoundaryMeasure Ω₁ Ω₂).restrict (frontier (Ω₂ : Set E)) =
      boundaryMeasure (Ω₂ : Set E) := by
    rw [unionBoundaryMeasure, Measure.restrict_restrict isClosed_frontier.measurableSet,
      inter_eq_left.2 subset_union_right]
  -- the domains do not meet the boundaries
  have hΩ₂1 : (variationMeasure volume Ω₂ u₂) (Ω₁ : Set E) = 0 :=
    measure_mono_null (fun x hx ↦ disjoint_left.1 hd hx) variationMeasure_compl
  have hd₁ : Disjoint (Ω₁ : Set E) (frontier (Ω₂ : Set E)) :=
    (hd.closure_right Ω₁.isOpen).mono_right frontier_subset_closure
  have hd₂ : Disjoint (Ω₂ : Set E) (frontier (Ω₁ : Set E)) :=
    (hd.symm.closure_right Ω₂.isOpen).mono_right frontier_subset_closure
  have hS1 : (variationMeasure volume Ω₁ u₁ + variationMeasure volume Ω₂ u₂)
      ((Ω₁ : Set E) ∪ Ω₂)ᶜ = 0 := by
    rw [add_apply, add_eq_zero]
    exact ⟨measure_mono_null (compl_subset_compl.2 subset_union_left) variationMeasure_compl,
      measure_mono_null (compl_subset_compl.2 subset_union_right) variationMeasure_compl⟩
  have hS2 : unionBoundaryMeasure Ω₁ Ω₂ ((Ω₁ : Set E) ∪ Ω₂) = 0 := by
    rw [unionBoundaryMeasure, Measure.restrict_apply (Ω₁.isOpen.union Ω₂.isOpen).measurableSet]
    have : ((Ω₁ : Set E) ∪ Ω₂) ∩ (frontier (Ω₁ : Set E) ∪ frontier (Ω₂ : Set E)) = ∅ :=
      Disjoint.inter_eq (disjoint_union_left.2
        ⟨disjoint_union_right.2 ⟨(disjoint_frontier_iff_isOpen.2 Ω₁.isOpen).symm, hd₁⟩,
          disjoint_union_right.2 ⟨hd₂, (disjoint_frontier_iff_isOpen.2 Ω₂.isOpen).symm⟩⟩)
    rw [this, measure_empty]
  -- the boundary part
  have hB₁ : Integrable ((frontier (Ω₁ : Set E)).indicator
      fun x ↦ -HSHom.tensor (outwardNormal (Ω₁ : Set E) x) (T₁ x))
      (unionBoundaryMeasure Ω₁ Ω₂) := by
    rw [integrable_indicator_iff isClosed_frontier.measurableSet, IntegrableOn, hr₁]
    exact (h₁.integrable_tensor_outwardNormal (L1.integrable_coeFn T₁)).neg
  have hB₂ : Integrable ((frontier (Ω₂ : Set E)).indicator
      fun x ↦ -HSHom.tensor (outwardNormal (Ω₂ : Set E) x) (T₂ x))
      (unionBoundaryMeasure Ω₁ Ω₂) := by
    rw [integrable_indicator_iff isClosed_frontier.measurableSet, IntegrableOn, hr₂]
    exact (h₂.integrable_tensor_outwardNormal (L1.integrable_coeFn T₂)).neg
  have hBi (A : Set E) (hA : MeasurableSet A) (B : E → HSHom E F)
      (Φ : 𝓓((⊤ : Opens E), HSHom E F)) :
      ∫ x, ⟪A.indicator B x, Φ x⟫ ∂unionBoundaryMeasure Ω₁ Ω₂ =
        ∫ x, ⟪B x, Φ x⟫ ∂(unionBoundaryMeasure Ω₁ Ω₂).restrict A := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A <;> simp [hx]
  -- the interior part
  have hI := integrable_piecewise_add (S := (Ω₁ : Set E)) variationMeasure_compl hΩ₂1
    hu₁.integrable_gradDensity hu₂.integrable_gradDensity
  have hg := (memBV_glue h₁ hb₁ h₂ hb₂ hu₁ hu₂).locallyIntegrableOn
  rw [variationMeasure_eq_withDensity_add hg hS1 hS2 hI (hB₁.add hB₂) fun Φ ↦ ?_]
  · congr 1
    · rw [withDensity_piecewise_add variationMeasure_compl hΩ₂1, hu₁.withDensity_eNorm_gradDensity,
        hu₂.withDensity_eNorm_gradDensity]
    · have hmem : ∀ᵐ x ∂unionBoundaryMeasure Ω₁ Ω₂,
          x ∈ frontier (Ω₁ : Set E) ∪ frontier (Ω₂ : Set E) :=
        ae_restrict_mem (isClosed_frontier.union isClosed_frontier).measurableSet
      refine withDensity_congr_ae (hmem.mono fun x hx ↦ ?_)
      dsimp only
      rw [← ofReal_norm, ← ofReal_norm, Pi.add_apply]
      congr 1
      by_cases hx₁ : x ∈ frontier (Ω₁ : Set E) <;> by_cases hx₂ : x ∈ frontier (Ω₂ : Set E)
      · rw [indicator_of_mem hx₁, indicator_of_mem hx₂, glueJump, indicator_of_mem hx₁,
          indicator_of_mem hx₂, outwardNormal_eq_neg_of_disjoint h₁ h₂ hd hx₁ hx₂,
          norm_neg_tensor_add_neg_tensor, h₁.norm_outwardNormal le_rfl hx₁, one_mul]
      · rw [indicator_of_mem hx₁, indicator_of_notMem hx₂, glueJump, indicator_of_mem hx₁,
          indicator_of_notMem hx₂, add_zero, sub_zero, norm_neg, HSHom.norm_tensor,
          h₁.norm_outwardNormal le_rfl hx₁, one_mul]
      · rw [indicator_of_notMem hx₁, indicator_of_mem hx₂, glueJump, indicator_of_notMem hx₁,
          indicator_of_mem hx₂, zero_add, zero_sub, norm_neg, norm_neg, HSHom.norm_tensor,
          h₂.norm_outwardNormal le_rfl hx₂, one_mul]
      · exact absurd hx (by simp [hx₁, hx₂])
  · have k₁ := hT₁.integral_inner_indicator_fieldDiv_eq h₁ hb₁ hu₁ Φ
    have k₂ := hT₂.integral_inner_indicator_fieldDiv_eq h₂ hb₂ hu₂ Φ
    have hdivi {v : E → F} (hv : Integrable v) : Integrable fun x ↦ ⟪v x, fieldDiv Φ x⟫ := by
      have := integrable_inner_fieldDiv (hv.locallyIntegrable.locallyIntegrableOn _) Φ
      simpa using this
    rw [integral_inner_piecewise_add variationMeasure_compl hΩ₂1
      (integrable_inner_test hu₁.integrable_gradDensity Φ)
      (integrable_inner_test hu₂.integrable_gradDensity Φ)]
    simp only [glue, Pi.add_apply, inner_add_left]
    rw [integral_add (hdivi hu₁.integrable_indicator) (hdivi hu₂.integrable_indicator), k₁, k₂,
      integral_add (integrable_inner_test hB₁ Φ) (integrable_inner_test hB₂ Φ),
      hBi _ isClosed_frontier.measurableSet, hBi _ isClosed_frontier.measurableSet, hr₁, hr₂]
    ring

/-- **The jump on an interface**: on the common boundary `Γ = ∂Ω₁ ∩ ∂Ω₂` the variation of the glued
function is `|T₁ - T₂|` times the surface measure. -/
theorem variationMeasure_glue_interface (h₁ : HasCkBoundary 1 (Ω₁ : Set E))
    (hb₁ : IsBounded (Ω₁ : Set E)) (h₂ : HasCkBoundary 1 (Ω₂ : Set E))
    (hb₂ : IsBounded (Ω₂ : Set E)) (hd : Disjoint (Ω₁ : Set E) Ω₂) {u₁ u₂ : E → F}
    (hu₁ : MemBV volume Ω₁ u₁) (hu₂ : MemBV volume Ω₂ u₂)
    {T₁ : Lp F 1 (boundaryMeasure (Ω₁ : Set E))} {T₂ : Lp F 1 (boundaryMeasure (Ω₂ : Set E))}
    (hT₁ : IsBVTrace volume Ω₁ u₁ T₁) (hT₂ : IsBVTrace volume Ω₂ u₂ T₂) :
    variationMeasure volume ⊤ (glue Ω₁ Ω₂ u₁ u₂)
        (frontier (Ω₁ : Set E) ∩ frontier (Ω₂ : Set E)) =
      ∫⁻ x in frontier (Ω₁ : Set E) ∩ frontier (Ω₂ : Set E), ‖T₁ x - T₂ x‖ₑ
        ∂(μHE[Module.finrank ℝ E - 1] : Measure E) := by
  have hm : MeasurableSet (frontier (Ω₁ : Set E) ∩ frontier (Ω₂ : Set E)) :=
    (isClosed_frontier.inter isClosed_frontier).measurableSet
  have hz₁ : variationMeasure volume Ω₁ u₁ (frontier (Ω₁ : Set E) ∩ frontier (Ω₂ : Set E)) = 0 :=
    measure_mono_null (fun x hx ↦ disjoint_left.1 (disjoint_frontier_iff_isOpen.2 Ω₁.isOpen) hx.1)
      variationMeasure_compl
  have hz₂ : variationMeasure volume Ω₂ u₂ (frontier (Ω₁ : Set E) ∩ frontier (Ω₂ : Set E)) = 0 :=
    measure_mono_null (fun x hx ↦ disjoint_left.1 (disjoint_frontier_iff_isOpen.2 Ω₂.isOpen) hx.2)
      variationMeasure_compl
  rw [variationMeasure_glue h₁ hb₁ h₂ hb₂ hd hu₁ hu₂ hT₁ hT₂, add_apply, add_apply, hz₁, hz₂,
    add_zero, zero_add, withDensity_apply _ hm, unionBoundaryMeasure, Measure.restrict_restrict hm,
    inter_eq_left.2 (inter_subset_left.trans subset_union_left)]
  refine setLIntegral_congr_fun hm fun x hx ↦ ?_
  rw [glueJump, indicator_of_mem hx.1, indicator_of_mem hx.2]

end PDEResLib
