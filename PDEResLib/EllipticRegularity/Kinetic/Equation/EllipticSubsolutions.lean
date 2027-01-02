import PDEResLib.EllipticRegularity.Kinetic.Equation.Limits

/-!
# Subsolutions with an elliptic flux

## Main definitions

* `IsEllipticSub U lam Lam f H S G`: `(∂ₜ + v · ∇ₓ) f ≤ ∇ᵥ · S + Lam ‖∇ᵥ f‖ + G` for an elliptic
  flux `S`. This contains all equations with measurable elliptic coefficients, a bounded drift and a
  source bounded by `G`.

## Main results

* `IsKineticSub.mono`, `IsEllipticSub.mono`: restriction to smaller sets.
* `IsKineticSub.isEllipticSub`: subsolutions with an elliptic flux and a bounded source.
* `IsEllipticSub.mono_source`: the source can be increased.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- **Subsolutions with an elliptic flux**:
`(∂ₜ + v · ∇ₓ) f ≤ ∇ᵥ · S + Lam ‖H‖ + G` on `U`, where `H = ∇ᵥ f`, `lam ‖H‖² ≤ S · H` and
`‖S‖ ≤ Lam ‖H‖`. -/
structure IsEllipticSub (U : Set (Phase d)) (lam Lam : ℝ) (f : Phase d → ℝ)
    (H S : Phase d → EuclideanSpace ℝ (Fin d)) (G : Phase d → ℝ) : Prop where
  /-- The differential inequality. -/
  sub : IsKineticSub U f H S fun z ↦ Lam * ‖H z‖ + G z
  /-- The bounds of the flux. -/
  flux : IsEllipticFlux U lam Lam H S

variable {U V : Set (Phase d)} {lam Lam : ℝ} {f g G : Phase d → ℝ}
  {H S : Phase d → EuclideanSpace ℝ (Fin d)}

/-- Subsolutions on `U` are subsolutions on subsets of `U`. -/
theorem IsKineticSub.mono (h : IsKineticSub U f H S g) (hV : V ⊆ U) : IsKineticSub V f H S g :=
  ⟨fun K hK ↦ h.memLp K (hK.trans hV), fun K hK ↦ h.memLp_grad K (hK.trans hV),
    fun K hK ↦ h.memLp_flux K (hK.trans hV), fun K hK ↦ h.integrableOn K (hK.trans hV),
    fun φ hφ ↦ h.weakGrad φ (hφ.mono hV), fun φ hφ ↦ h.le φ (hφ.mono hV)⟩

/-- Subsolutions on an open set are measurable there. -/
theorem IsKineticSub.aestronglyMeasurable (h : IsKineticSub U f H S g) (hU : IsOpen U) :
    AEStronglyMeasurable f (volume.restrict U) :=
  LocallyIntegrableOn.aestronglyMeasurable ((locallyIntegrableOn_iff hU.isLocallyClosed).2
    fun K hK hKc ↦ (h.memLp K hK hKc).integrableOn_of_subset one_le_two le_rfl
      hKc.measure_lt_top.ne)

/-- A subsolution with an elliptic flux and a source that is bounded by `Lam ‖H‖ + G`. -/
theorem IsKineticSub.isEllipticSub (h : IsKineticSub U f H S g) (hS : IsEllipticFlux U lam Lam H S)
    (hG : ∀ K ⊆ U, IsCompact K → IntegrableOn G K)
    (hle : ∀ᵐ z ∂volume.restrict U, g z ≤ Lam * ‖H z‖ + G z) : IsEllipticSub U lam Lam f H S G :=
  ⟨h.mono_source (fun K hK hKc ↦ (((h.memLp_grad K hK hKc).integrableOn_of_subset one_le_two le_rfl
    hKc.measure_lt_top.ne).norm.const_mul Lam).add (hG K hK hKc)) hle, hS⟩

/-- The bound of the source of a subsolution with an elliptic flux can be increased. -/
theorem IsEllipticSub.mono_source (h : IsEllipticSub U lam Lam f H S G) {G' : Phase d → ℝ}
    (hG : ∀ K ⊆ U, IsCompact K → IntegrableOn G' K) (hle : ∀ᵐ z ∂volume.restrict U, G z ≤ G' z) :
    IsEllipticSub U lam Lam f H S G' :=
  h.sub.isEllipticSub h.flux hG (hle.mono fun _ hz ↦ add_le_add_right hz _)

/-- Subsolutions with an elliptic flux on `U` are such subsolutions on subsets of `U`. -/
theorem IsEllipticSub.mono (h : IsEllipticSub U lam Lam f H S G) (hV : V ⊆ U) :
    IsEllipticSub V lam Lam f H S G :=
  ⟨h.sub.mono hV, ae_restrict_of_ae_restrict_of_subset hV h.flux.lower,
    ae_restrict_of_ae_restrict_of_subset hV h.flux.upper⟩

end EllipticRegularity.Kinetic
