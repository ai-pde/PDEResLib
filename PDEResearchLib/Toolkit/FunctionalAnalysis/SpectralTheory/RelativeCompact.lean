import PDEResearchLib.Toolkit.FunctionalAnalysis.SpectralTheory.CompactProjection
import PDEResearchLib.Toolkit.FunctionalAnalysis.SpectralTheory.ClosedRiesz
import PDEResearchLib.Toolkit.FunctionalAnalysis.SpectralTheory.AnalyticFredholm

/-!
# Spectral localization under relatively compact perturbations

This is the relative compact perturbation argument used in
Alonso–Morimoto–Sun–Yang, §4.1.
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
    refine (LinearPMap.mem_graph_iff' B).mpr ⟨⟨R y, resolvent_mem_domain hw y⟩, ?_⟩
    have he := smul_sub_apply_resolvent hw y
    apply Prod.ext
    · rfl
    · let x : B.domain := ⟨R y, resolvent_mem_domain hw y⟩
      change B x = w • R y - y
      calc
        B x = w • R y - (w • R y - B x) := (sub_sub_cancel _ _).symm
        _ = _ := congrArg (fun q => w • R y - q) he
  let J := G.codRestrict B.graph hG
  refine ⟨K.comp J, hK.comp_clm J, fun x => ?_⟩
  change B x + K (J (w • (x : X) - B x)) = _
  congr 2
  apply Subtype.ext
  change G (w • (x : X) - B x) = ((x : X), B x)
  apply Prod.ext
  · exact resolvent_smul_sub hw x
  · change w • R (w • (x : X) - B x) - (w • (x : X) - B x) = B x
    rw [show R (w • (x : X) - B x) = x from resolvent_smul_sub hw x]
    abel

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
      (z • (x : X) - B x) + (w - z) • (x : X) := by
    rw [sub_smul]
    abel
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
  refine ⟨fun y => ⟨resolvent_mem_domain hz (Ring.inverse T y), ?_⟩, fun x => ?_⟩
  · have h := relativePerturbation_factor B w C hz
      ⟨resolvent B z (Ring.inverse T y), resolvent_mem_domain hz _⟩
    exact h.trans (by
      rw [smul_sub_apply_resolvent hz, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu]
      rfl)
  · let x' : B.domain := ⟨x, x.property⟩
    change resolvent B z (Ring.inverse T (z • (x' : X) - relativePerturbation B w C x)) = x
    rw [relativePerturbation_factor B w C hz x']
    change resolvent B z ((Ring.inverse T * T) (z • (x' : X) - B x')) = x
    rw [Ring.inverse_mul_cancel T hu, one_apply_eq_self]
    exact resolvent_smul_sub hz x'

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
  · exfalso
    apply hu
    change IsUnit (algebraMap ℂ (X →L[ℂ] X) 1 - relativeFactor B w C z) at he
    rwa [map_one] at he

/-- If `z ∈ resolventSet B` and `C` is a compact operator, then `z` belongs to `resolventSet
(relativePerturbation B w C)` if and only if `1 - relativeFactor B w C z` is a unit. -/
private theorem relativePerturbation_resolvent_iff
    {z : ℂ} (hz : z ∈ resolventSet B) (hC : IsCompactOperator C) :
    z ∈ resolventSet (relativePerturbation B w C) ↔
      IsUnit (1 - relativeFactor B w C z) := by
  constructor
  · intro h
    by_contra! hn
    exact (hasEigenvalue_relativePerturbation B w C hz hC hn).mem_spectrum h
  · intro hu
    exact ⟨_, hasResolventAt_relativePerturbation B w C hz hu⟩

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
  have hinv : Ring.inverse (1 - F) - 1 = Ring.inverse (1 - F) * F := by
    calc
      _ = Ring.inverse (1 - F) - Ring.inverse (1 - F) * (1 - F) := by
        rw [Ring.inverse_mul_cancel _ hu]
      _ = _ := by rw [mul_sub, mul_one, sub_sub_cancel]
  rw [hR]
  change IsCompactOperator (resolvent B z * Ring.inverse (1 - F) - resolvent B z)
  have he : resolvent B z * Ring.inverse (1 - F) - resolvent B z =
      resolvent B z * (Ring.inverse (1 - F) - 1) := by rw [mul_sub, mul_one]
  rw [he, hinv, ← mul_assoc]
  exact (relativeFactor_compact B w C hC z).clm_comp
    (resolvent B z * Ring.inverse (1 - F))

/-- On a connected open reference resolvent region containing a common
resolvent point, a relatively compact perturbation has only isolated
eigenvalues with finite-dimensional Riesz subspaces. This is the
spectral localization needed in Alonso–Morimoto–Sun–Yang, §4.1. -/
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
  have hk : ∀ z ∈ Ω, IsCompactOperator (F z) := fun z _ => relativeFactor_compact B w C hC z
  obtain ⟨z₀, hz₀, hn₀⟩ := hreg
  have hu₀ : IsUnit (1 - F z₀) := by
    by_contra! h
    exact hn₀ (hasEigenvalue_relativePerturbation B w C (hΩ hz₀) hC h)
  have hregular := (forall_not_isUnit_one_sub_or_meromorphicOn_inverse ho hc hF hk).resolve_left
    (fun h => h z₀ hz₀ hu₀)
  have hlocal := (AnalyticFredholmAux.global_dichotomy ho hc hF hk).resolve_left
    (fun h => (h z₀ hz₀).self_of_nhds hu₀)
  letI : LocallyCompactSpace Ω := ho.locallyCompactSpace
  let K (n : ℕ) := (Subtype.val : Ω → ℂ) '' compactCovering Ω n
  have hKc (n : ℕ) : IsCompact (K n) :=
    (isCompact_compactCovering Ω n).image continuous_subtype_val
  have hKO (n : ℕ) : K n ⊆ Ω := by rintro _ ⟨x, -, rfl⟩; exact x.property
  refine ⟨(?_ : (spectrum A ∩ Ω).Countable), ?_⟩
  · have hU := Set.countable_iUnion fun n => (hregular.1 (K n) (hKc n) (hKO n)).countable
    refine hU.mono ?_
    intro z hz
    obtain ⟨n, hn⟩ := exists_mem_compactCovering (⟨z, hz.2⟩ : Ω)
    exact mem_iUnion.mpr ⟨n, ⟨⟨⟨z, hz.2⟩, hn, rfl⟩,
      fun hu => hz.1 ((relativePerturbation_resolvent_iff B w C (hΩ hz.2) hC).mpr hu)⟩⟩
  · intro z hz
    refine ⟨hasEigenvalue_relativePerturbation B w C (hΩ hz.2) hC
      (fun hu => hz.1 ((relativePerturbation_resolvent_iff B w C (hΩ hz.2) hC).mpr hu)), ?_⟩
    have hO : ∀ᶠ x in 𝓝 z, x ∈ Ω := ho.mem_nhds hz.2
    have hN := hO.and (eventually_nhdsWithin_iff.mp (hlocal z hz.2))
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp hN
    have hhalf : 0 < r / 2 := by positivity
    have hcb : closedBall z (r / 2) ⊆ ball z r :=
      closedBall_subset_ball (by linarith)
    have hΩ' : closedBall z (r / 2) ⊆ Ω := fun x hx => (hb x (hcb hx)).1
    have hAr : closedBall z (r / 2) \ {z} ⊆ resolventSet A := fun x hx =>
      (relativePerturbation_resolvent_iff B w C (hΩ (hΩ' hx.1)) hC).mpr
        ((hb x (hcb hx.1)).2 hx.2)
    have hAs : sphere z (r / 2) ⊆ resolventSet A := fun x hx =>
      hAr ⟨sphere_subset_closedBall hx, fun he => by
        have he' : x = z := he
        subst x
        exact hhalf.ne' ((mem_sphere.mp hx).symm.trans (dist_self _))⟩
    refine ⟨r / 2, hhalf, hΩ', hAr, ?_⟩
    exact finiteDimensional_range_rieszProjClosed_of_compact_resolvent_sub
      hhalf hAs (hΩ'.trans hΩ) fun x hx =>
        compact_resolvent_sub_relativePerturbation B w C
          (hΩ (hΩ' (sphere_subset_closedBall hx))) hC (hAs hx)


end Spectral
