import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.CompactProjection
import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.ClosedRiesz
import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.AnalyticFredholm

/-!
# Spectral localization under relatively compact perturbations

Isolated eigenvalues with finite-dimensional Riesz subspaces for relatively compact
perturbations of a closed operator (analytic Fredholm alternative).
-/

open Set Metric Topology ContinuousLinearMap
open Filter

noncomputable section

namespace Spectral

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Add a perturbation on the reference domain. At a reference resolvent
point w, C is the perturbation composed with the resolvent at w. -/
def relativePerturbation (B : X →ₗ.[ℂ] X) (w : ℂ)
    (C : X →L[ℂ] X) : X →ₗ.[ℂ] X where
  domain := B.domain
  toFun := B.toFun + C.toLinearMap.comp (w • B.domain.subtype - B.toFun)

omit [CompleteSpace X] in
/-- A compact perturbation on the reference graph gives a compact
bounded perturbation factor on the ambient space. -/
theorem exists_compact_factor_of_graph
    (B : X →ₗ.[ℂ] X) {w : ℂ} (hw : w ∈ resolventSet B)
    (K : B.graph →L[ℂ] X) (hK : IsCompactOperator K) :
    ∃ C : X →L[ℂ] X, IsCompactOperator C ∧
      ∀ x : B.domain, relativePerturbation B w C ⟨x, x.property⟩ =
        B x + K ⟨(x, B x), (LinearPMap.mem_graph_iff' B).mpr ⟨x, rfl⟩⟩ := by
  let R := resolvent B w
  let G := R.prod (w • R - 1)
  have hG (y : X) : G y ∈ B.graph := by
    refine (LinearPMap.mem_graph_iff' B).mpr
      ⟨⟨R y, resolvent_mem_domain hw y⟩, Prod.ext rfl ?_⟩
    change B ⟨R y, _⟩ = w • R y - y
    linear_combination (norm := module) -smul_sub_apply_resolvent hw y
  let J := G.codRestrict B.graph hG
  refine ⟨K.comp J, hK.comp_clm J, fun x ↦ ?_⟩
  refine congrArg (B x + K ·) (Subtype.ext (Prod.ext (resolvent_smul_sub hw x) ?_))
  change w • R (w • (x : X) - B x) - (w • (x : X) - B x) = B x
  rw [show R (w • (x : X) - B x) = x from resolvent_smul_sub hw x, sub_sub_cancel]

variable (B : X →ₗ.[ℂ] X) (w : ℂ) (C : X →L[ℂ] X)

/-- The relative resolvent factor $C(1+(w-z)R_B(z))$. -/
private def relativeFactor (z : ℂ) : X →L[ℂ] X :=
  C * (1 + (w - z) • resolvent B z)

omit [CompleteSpace X] in
/-- If `C` is a compact operator, then `relativeFactor B w C z` is a compact operator. -/
private theorem relativeFactor_compact (hC : IsCompactOperator C) (z : ℂ) :
    IsCompactOperator (relativeFactor B w C z) :=
  hC.comp_clm (1 + (w - z) • resolvent B z)

omit [CompleteSpace X] in
/-- If `z ∈ resolventSet B`, then `z • (x : X) - relativePerturbation B w C ⟨x, x.property⟩`
equals `(1 - relativeFactor B w C z) (z • (x : X) - B x)`. -/
private theorem relativePerturbation_factor {z : ℂ} (hz : z ∈ resolventSet B)
    (x : B.domain) :
    z • (x : X) - relativePerturbation B w C ⟨x, x.property⟩ =
      (1 - relativeFactor B w C z) (z • (x : X) - B x) := by
  change z • (x : X) - (B x + C (w • (x : X) - B x)) = _
  have hsplit : w • (x : X) - B x =
      (z • (x : X) - B x) + (w - z) • (x : X) := by simp [sub_smul]
  rw [hsplit]
  simp only [relativeFactor, sub_apply, one_apply_eq_self, mul_apply_eq_comp,
    add_apply, smul_apply, resolvent_smul_sub hz, sub_sub]

omit [CompleteSpace X] in
/-- The relative perturbation criterion gives a resolvent for the perturbed operator. -/
private theorem hasResolventAt_relativePerturbation {z : ℂ} (hz : z ∈ resolventSet B)
    (hu : IsUnit (1 - relativeFactor B w C z)) :
    HasResolventAt (relativePerturbation B w C) z
      (resolvent B z * Ring.inverse (1 - relativeFactor B w C z)) := by
  let T := 1 - relativeFactor B w C z
  refine ⟨fun y ↦ ⟨resolvent_mem_domain hz (Ring.inverse T y), ?_⟩, fun x ↦ ?_⟩
  · have h := relativePerturbation_factor B w C hz
      ⟨resolvent B z (Ring.inverse T y), resolvent_mem_domain hz _⟩
    exact h.trans (by
      rw [smul_sub_apply_resolvent hz, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu]
      rfl)
  · let x' : B.domain := ⟨x, x.property⟩
    rw [relativePerturbation_factor B w C hz x']
    change resolvent B z ((Ring.inverse T * T) (z • (x' : X) - B x')) = x
    simpa [Ring.inverse_mul_cancel T hu, one_apply_eq_self] using resolvent_smul_sub hz x'

/-- If `z` is in the resolvent set of `B` and one minus the relative factor is noninvertible, then
`z` is an eigenvalue of the relative perturbation by the compact operator `C`. -/
private theorem hasEigenvalue_relativePerturbation {z : ℂ} (hz : z ∈ resolventSet B)
    (hC : IsCompactOperator C) (hu : ¬ IsUnit (1 - relativeFactor B w C z)) :
    HasEigenvalue (relativePerturbation B w C) z := by
  rcases (relativeFactor_compact B w C hC z).hasEigenvalue_or_mem_resolventSet
    (one_ne_zero (α := ℂ)) with he | he
  · obtain ⟨y, hy⟩ := he.exists_hasEigenvector
    have hfix : relativeFactor B w C z y = y := by simpa using hy.apply_eq_smul
    let x : B.domain := ⟨resolvent B z y, resolvent_mem_domain hz y⟩
    have hxy : z • (x : X) - B x = y := smul_sub_apply_resolvent hz y
    refine ⟨⟨x, x.property⟩, ?_, ?_⟩
    · intro hzero
      apply hy.2
      rw [← hxy]
      have hx0 : x = 0 := Subtype.ext hzero
      rw [hx0, Submodule.coe_zero, LinearPMap.map_zero, smul_zero, sub_zero]
    · apply (sub_eq_zero.mp ?_).symm
      rw [relativePerturbation_factor B w C hz x, hxy, sub_apply, one_apply_eq_self, hfix,
        sub_self]
  · exact (hu (by rwa [spectrum.mem_resolventSet_iff, map_one] at he)).elim

/-- If `z ∈ resolventSet B` and `C` is a compact operator, then `z` belongs to `resolventSet
(relativePerturbation B w C)` if and only if `1 - relativeFactor B w C z` is a unit. -/
private theorem relativePerturbation_resolvent_iff
    {z : ℂ} (hz : z ∈ resolventSet B) (hC : IsCompactOperator C) :
    z ∈ resolventSet (relativePerturbation B w C) ↔
      IsUnit (1 - relativeFactor B w C z) := by
  refine ⟨?_, fun hu ↦ ⟨_, hasResolventAt_relativePerturbation B w C hz hu⟩⟩
  intro h
  by_contra hn
  exact (hasEigenvalue_relativePerturbation B w C hz hC hn).mem_spectrum h

omit B w C in
/-- If the reference resolvent is analytic through the disk and the two
resolvents differ by compact operators on its boundary, the perturbed
Riesz projection has finite rank. -/
theorem finiteDimensional_range_rieszProjClosed_of_compact_resolvent_sub
    {A B : X →ₗ.[ℂ] X} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hA : sphere c r ⊆ resolventSet A) (hB : closedBall c r ⊆ resolventSet B)
    (hK : ∀ z ∈ sphere c r, IsCompactOperator (resolvent A z - resolvent B z)) :
    FiniteDimensional ℂ (LinearMap.range (rieszProjClosed A c r).toLinearMap) := by
  have hBc := ((analyticOnNhd_resolvent B).continuousOn).mono
    (sphere_subset_closedBall.trans hB)
  have hAc := ((analyticOnNhd_resolvent A).continuousOn).mono hA
  have h0 := ((analyticOnNhd_resolvent B).differentiableOn.diffContOnCl_ball hB
    ).circleIntegral_eq_zero hr.le
  have hk := isCompactOperator_circleIntegral hr.le (hAc.sub hBc) hK
  change IsCompactOperator (∮ z in C(c, r), resolvent A z - resolvent B z : X →L[ℂ] X) at hk
  rw [circleIntegral.integral_sub (hAc.circleIntegrable hr.le)
    (hBc.circleIntegrable hr.le), h0, sub_zero] at hk
  exact finiteDimensional_range_of_compact_idempotent
    ((compactOperator (RingHom.id ℂ) X X).smul_mem _ hk)
    (rieszProjClosed_mul_self hr hA)

/-- Assume `z ∈ resolventSet B`, `C` is a compact operator, and `z ∈ resolventSet
(relativePerturbation B w C)`. Then `resolvent (relativePerturbation B w C) z - resolvent B z` is
a compact operator. -/
private theorem compact_resolvent_sub_relativePerturbation {z : ℂ}
    (hz : z ∈ resolventSet B) (hC : IsCompactOperator C)
    (hA : z ∈ resolventSet (relativePerturbation B w C)) :
    IsCompactOperator (resolvent (relativePerturbation B w C) z - resolvent B z) := by
  let F := relativeFactor B w C z
  have hu : IsUnit (1 - F) := (relativePerturbation_resolvent_iff B w C hz hC).mp hA
  have hR := (hasResolventAt_relativePerturbation B w C hz hu).resolvent_eq
  have h := Ring.inverse_mul_cancel _ hu
  rw [mul_sub, mul_one, sub_eq_iff_eq_add] at h
  rw [hR, h, mul_add, mul_one, add_sub_cancel_left, ← mul_assoc]
  exact (relativeFactor_compact B w C hC z).clm_comp
    (resolvent B z * Ring.inverse (1 - F))

/-- On a connected open reference resolvent region containing a common
resolvent point, a relatively compact perturbation has only isolated
eigenvalues with finite-dimensional Riesz subspaces. -/
theorem spectrum_relativePerturbation_discrete
    {Ω : Set ℂ} (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hΩ : Ω ⊆ resolventSet B)
    (hC : IsCompactOperator C)
    (hreg : ∃ z ∈ Ω, ¬ HasEigenvalue (relativePerturbation B w C) z) :
    let A := relativePerturbation B w C
    (spectrum A ∩ Ω).Countable ∧
      ∀ z ∈ spectrum A ∩ Ω, HasEigenvalue A z ∧
        ∃ r > 0, closedBall z r ⊆ Ω ∧
          closedBall z r \ {z} ⊆ resolventSet A ∧
          FiniteDimensional ℂ (LinearMap.range (rieszProjClosed A z r).toLinearMap) := by
  let A := relativePerturbation B w C
  let F := relativeFactor B w C
  have hF : AnalyticOnNhd ℂ F Ω := by
    intro z hz
    exact analyticAt_const.mul (analyticAt_const.add
      ((analyticAt_const.sub analyticAt_id).smul (analyticOnNhd_resolvent B z (hΩ hz))))
  have hk : ∀ z ∈ Ω, IsCompactOperator (F z) := fun z _ ↦ relativeFactor_compact B w C hC z
  obtain ⟨z₀, hz₀, hn₀⟩ := hreg
  have hu₀ : IsUnit (1 - F z₀) := by
    by_contra h
    exact hn₀ (hasEigenvalue_relativePerturbation B w C (hΩ hz₀) hC h)
  have hlocal := (AnalyticFredholmAux.global_dichotomy ho hc hF hk).resolve_left
    (fun h ↦ (h z₀ hz₀).self_of_nhds hu₀)
  -- hence the spectrum in `Ω` is discrete
  have hn {z : ℂ} (hz : z ∈ spectrum A ∩ Ω) : ¬ IsUnit (1 - F z) := fun hu ↦
    hz.1 ((relativePerturbation_resolvent_iff B w C (hΩ hz.2) hC).mpr hu)
  refine ⟨(?_ : (spectrum A ∩ Ω).Countable), fun z hz ↦
    ⟨hasEigenvalue_relativePerturbation B w C (hΩ hz.2) hC (hn hz), ?_⟩⟩
  · have : DiscreteTopology ↥(spectrum A ∩ Ω) := discreteTopology_subtype_iff.2 fun z hz ↦
      inf_principal_eq_bot.2 ((hlocal z hz.2).mono fun x hx hx' ↦ hn hx' hx)
    exact Set.countable_coe_iff.1 (countable_of_Lindelof_of_discrete)
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((ho.eventually_mem hz.2).and (eventually_nhdsWithin_iff.1 (hlocal z hz.2)))
  have hAr : closedBall z r \ {z} ⊆ resolventSet A := fun x hx ↦
    (relativePerturbation_resolvent_iff B w C (hΩ (hb hx.1).1) hC).mpr ((hb hx.1).2 hx.2)
  have hAs : sphere z r ⊆ resolventSet A := fun x hx ↦
    hAr ⟨sphere_subset_closedBall hx, ne_of_mem_sphere hx hr.ne'⟩
  exact ⟨r, hr, fun x hx ↦ (hb hx).1, hAr,
    finiteDimensional_range_rieszProjClosed_of_compact_resolvent_sub hr hAs
      (fun x hx ↦ hΩ (hb hx).1) fun x hx ↦ compact_resolvent_sub_relativePerturbation B w C
        (hΩ (hb (sphere_subset_closedBall hx)).1) hC (hAs hx)⟩

end Spectral
