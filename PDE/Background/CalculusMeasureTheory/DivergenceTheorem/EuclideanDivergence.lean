import PDE.Background.CalculusMeasureTheory.EuclideanDifferentialOperators
import PDE.Background.CalculusMeasureTheory.DivergenceTheorem.GeneralizedDivergence
import PDE.Background.CalculusMeasureTheory.SphereSurfaceMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.Trace

open Real Set MeasureTheory Metric Filter Function Pointwise InnerProductSpace
  RealInnerProductSpace
open scoped BigOperators Topology Classical

namespace PDEDomain

/-- A bounded open set with C¹ boundary has finite normalized surface area. -/
theorem surfaceArea_frontier_lt_top {s : Set E} (hs : IsOpen s)
    (hb : Bornology.IsBounded s) (hC1 : HasC1Boundary s) :
    surfaceArea (frontier s) < ⊤ := by
  have h_surface_preserving : MeasurePreserving E_to_EN2 surfaceArea
      (μHE[2] : Measure (GeneralizedDivergenceStandalone.EN 2)) := by
    refine ⟨E_to_EN2.continuous.measurable, ?_⟩
    unfold surfaceArea
    have h := E_to_EN2.isometry.map_euclideanHausdorffMeasure (d := 2)
    rw [Set.range_eq_univ.mpr E_to_EN2.surjective, Measure.restrict_univ] at h
    exact h
  have hpre : E_to_EN2 ⁻¹' frontier (E_to_EN2 '' s) = frontier s := by
    rw [image_frontier]
    exact E_to_EN2.toEquiv.preimage_image (frontier s)
  have hmeasure := h_surface_preserving.measure_preimage_emb
    E_to_EN2.toHomeomorph.measurableEmbedding (frontier (E_to_EN2 '' s))
  rw [hpre] at hmeasure
  rw [hmeasure]
  exact GeneralizedDivergenceStandalone.measure_frontier_lt_top
    (m := 2) (by decide) (isOpen_image hs) (by
      rw [Metric.isBounded_iff] at hb ⊢
      obtain ⟨C, hC⟩ := hb
      refine ⟨C, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [E_to_EN2.isometry.dist_eq]
      exact hC hx hy) hC1

private lemma divergence_transport {O : Set E} (hO : IsOpen O) {F : E → E}
    (hF : ContDiffOn ℝ 1 F O) {x : E} (hx : x ∈ O) :
    GeneralizedDivergenceStandalone.div
        (fun y => E_to_EN2 (F (E_to_EN2.symm y))) (E_to_EN2 x) =
      div_field F x := by
  have hFdiff : DifferentiableAt ℝ F x :=
    (hF.contDiffAt (hO.mem_nhds hx)).differentiableAt one_ne_zero
  let FEN : GeneralizedDivergenceStandalone.EN 2 →
      GeneralizedDivergenceStandalone.EN 2 :=
    fun y => E_to_EN2 (F (E_to_EN2.symm y))
  have hderiv : fderiv ℝ FEN (E_to_EN2 x) =
      (E_to_EN2 : E →L[ℝ] GeneralizedDivergenceStandalone.EN 2).comp
        ((fderiv ℝ F x).comp
          (E_to_EN2.symm : GeneralizedDivergenceStandalone.EN 2 →L[ℝ] E)) := by
    have hFdiff' : DifferentiableAt ℝ F (E_to_EN2.symm (E_to_EN2 x)) := by
      simpa using hFdiff
    change fderiv ℝ (E_to_EN2 ∘ F ∘ E_to_EN2.symm) (E_to_EN2 x) = _
    rw [fderiv_comp (x := E_to_EN2 x) E_to_EN2.differentiableAt
      (hFdiff'.comp (E_to_EN2 x) E_to_EN2.symm.differentiableAt)]
    rw [fderiv_comp (x := E_to_EN2 x) hFdiff' E_to_EN2.symm.differentiableAt]
    have he : fderiv ℝ (fun y : E => E_to_EN2 y) (F (E_to_EN2.symm (E_to_EN2 x))) =
        (E_to_EN2 : E →L[ℝ] GeneralizedDivergenceStandalone.EN 2) :=
      ContinuousLinearEquiv.fderiv E_to_EN2.toContinuousLinearEquiv
    have he_symm : fderiv ℝ
        (fun y : GeneralizedDivergenceStandalone.EN 2 => E_to_EN2.symm y) (E_to_EN2 x) =
        (E_to_EN2.symm : GeneralizedDivergenceStandalone.EN 2 →L[ℝ] E) :=
      ContinuousLinearEquiv.fderiv E_to_EN2.symm.toContinuousLinearEquiv
    change (fderiv ℝ (fun y : E => E_to_EN2 y) (F (E_to_EN2.symm (E_to_EN2 x)))).comp
        ((fderiv ℝ F (E_to_EN2.symm (E_to_EN2 x))).comp
          (fderiv ℝ (fun y : GeneralizedDivergenceStandalone.EN 2 => E_to_EN2.symm y)
            (E_to_EN2 x))) =
      (E_to_EN2 : E →L[ℝ] GeneralizedDivergenceStandalone.EN 2).comp
        ((fderiv ℝ F x).comp
          (E_to_EN2.symm : GeneralizedDivergenceStandalone.EN 2 →L[ℝ] E))
    rw [he, he_symm, E_to_EN2.symm_apply_apply]
  unfold GeneralizedDivergenceStandalone.div div_field
  rw [hderiv]
  let T : GeneralizedDivergenceStandalone.EN 2 →L[ℝ]
      GeneralizedDivergenceStandalone.EN 2 :=
    (E_to_EN2 : E →L[ℝ] GeneralizedDivergenceStandalone.EN 2).comp
      ((fderiv ℝ F x).comp
        (E_to_EN2.symm : GeneralizedDivergenceStandalone.EN 2 →L[ℝ] E))
  let b := stdOrthonormalBasis ℝ (GeneralizedDivergenceStandalone.EN 2)
  change (∑ i, ⟪T (b i), b i⟫_ℝ) = _
  calc
    (∑ i, ⟪T (b i), b i⟫_ℝ) = ∑ i, ⟪b i, T (b i)⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      exact real_inner_comm _ _
    _ = LinearMap.trace ℝ (GeneralizedDivergenceStandalone.EN 2) T.toLinearMap :=
      (LinearMap.trace_eq_sum_inner T.toLinearMap b).symm
    _ = LinearMap.trace ℝ E (fderiv ℝ F x).toLinearMap := by
      have hT : T.toLinearMap =
          E_to_EN2.toLinearEquiv.conj (fderiv ℝ F x).toLinearMap := by
        ext z
        simp [T, LinearEquiv.conj_apply]
      rw [hT, LinearMap.trace_conj']

/-- The divergence theorem on the canonical Euclidean PDE space. The C¹
boundary structure is transported internally to the product model used by the
generalized theorem. -/
theorem divergence_theorem_vector_field {s : Set E} (hs : IsOpen s)
    (hb : Bornology.IsBounded s) (hC1 : HasC1Boundary s) {O : Set E}
    (hO : IsOpen O) (hsO : closure s ⊆ O) {F : E → E}
    (hF : ContDiffOn ℝ 1 F O) {n : E → E} (hn : IsOutwardUnitNormal s n) :
    ∫ x in s, div_field F x =
      ∫ x in frontier s, ⟪F x, n x⟫_ℝ ∂surfaceArea := by
  let sEN : Set (GeneralizedDivergenceStandalone.EN 2) := E_to_EN2 '' s
  let OEN : Set (GeneralizedDivergenceStandalone.EN 2) := E_to_EN2 '' O
  let FEN : GeneralizedDivergenceStandalone.EN 2 →
      GeneralizedDivergenceStandalone.EN 2 :=
    fun y => E_to_EN2 (F (E_to_EN2.symm y))
  let nEN : GeneralizedDivergenceStandalone.EN 2 →
      GeneralizedDivergenceStandalone.EN 2 :=
    fun y => E_to_EN2 (n (E_to_EN2.symm y))
  have hsEN : IsOpen sEN := isOpen_image hs
  have hOEN : IsOpen OEN := isOpen_image hO
  have hbEN : Bornology.IsBounded sEN := by
    rw [Metric.isBounded_iff] at hb ⊢
    obtain ⟨C, hC⟩ := hb
    refine ⟨C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [E_to_EN2.isometry.dist_eq]
    exact hC hx hy
  have hclosure : closure sEN ⊆ OEN := by
    dsimp [sEN, OEN]
    rw [image_closure_E_to_EN2]
    exact Set.image_mono hsO
  have hFEN : ContDiffOn ℝ 1 FEN OEN := by
    have hmaps : MapsTo E_to_EN2.symm OEN O := by
      rintro y ⟨x, hx, rfl⟩
      simpa using hx
    have hpre : ContDiffOn ℝ 1 (F ∘ E_to_EN2.symm) OEN :=
      hF.comp E_to_EN2.symm.contDiff.contDiffOn hmaps
    have hpost := E_to_EN2.contDiff.comp_contDiffOn hpre
    simpa [FEN, Function.comp_def] using hpost
  have hnEN : GeneralizedDivergenceStandalone.IsOutwardNormal sEN nEN := by
    exact hn
  have hgeneral :=
    GeneralizedDivergenceStandalone.divergence_theorem_vector_field
      (m := 2) (by decide) hsEN hbEN hC1 hOEN hclosure hFEN hnEN
  have h_embed : MeasurableEmbedding E_to_EN2 :=
    E_to_EN2.toHomeomorph.measurableEmbedding
  have hpre_s : E_to_EN2 ⁻¹' sEN = s := by
    exact E_to_EN2.toEquiv.preimage_image s
  have hleft :
      ∫ x in s, div_field F x =
        ∫ y in sEN, GeneralizedDivergenceStandalone.div FEN y := by
    calc
      ∫ x in s, div_field F x =
          ∫ x in s, GeneralizedDivergenceStandalone.div FEN (E_to_EN2 x) := by
        exact setIntegral_congr_fun hs.measurableSet fun x hx =>
          (divergence_transport hO hF (hsO (subset_closure hx))).symm
      _ = ∫ y in sEN, GeneralizedDivergenceStandalone.div FEN y := by
        have h := E_to_EN2.measurePreserving.setIntegral_preimage_emb h_embed
          (fun y => GeneralizedDivergenceStandalone.div FEN y) sEN
        simpa [hpre_s] using h
  have h_surface_preserving : MeasurePreserving E_to_EN2 surfaceArea
      (μHE[2] : Measure (GeneralizedDivergenceStandalone.EN 2)) := by
    refine ⟨E_to_EN2.continuous.measurable, ?_⟩
    unfold surfaceArea
    have h := E_to_EN2.isometry.map_euclideanHausdorffMeasure (d := 2)
    rw [Set.range_eq_univ.mpr E_to_EN2.surjective, Measure.restrict_univ] at h
    exact h
  have hpre_frontier : E_to_EN2 ⁻¹' frontier sEN = frontier s := by
    dsimp [sEN]
    rw [image_frontier]
    exact E_to_EN2.toEquiv.preimage_image (frontier s)
  have hright :
      ∫ x in frontier s, ⟪F x, n x⟫_ℝ ∂surfaceArea =
        ∫ y in frontier sEN, ⟪FEN y, nEN y⟫_ℝ ∂μHE[2] := by
    have h := h_surface_preserving.setIntegral_preimage_emb h_embed
      (fun y => ⟪FEN y, nEN y⟫_ℝ) (frontier sEN)
    rw [hpre_frontier] at h
    have h_integrand : (fun x : E => ⟪FEN (E_to_EN2 x), nEN (E_to_EN2 x)⟫_ℝ) =
        fun x => ⟪F x, n x⟫_ℝ := by
      funext x
      simp [FEN, nEN, E_to_EN2.inner_map_map]
    rw [h_integrand] at h
    exact h
  rw [hleft, hgeneral, hright]

end PDEDomain
