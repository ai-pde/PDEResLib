import PDEResLib.EllipticRegularity.Kinetic.Equation.Subsolutions
import PDEResLib.EllipticRegularity.Kinetic.Geometry.ProductRules
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.LaplacianHessian
import PDEResLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-!
# Limits of kinetic subsolutions

## Main results

* `IsKineticSub.of_tendsto`: limits of subsolutions, in `L²` for the function, the velocity gradient
  and the flux, and in `L¹` for the source, are subsolutions.
* `IsKineticSub.mono_source`: the source can be increased.
* `IsKineticSub.congr`: the function can be changed on a null set.
-/

open MeasureTheory Set Filter Topology PDEResLib
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {U : Set (Phase d)} {f g : Phase d → ℝ} {H S : Phase d → EuclideanSpace ℝ (Fin d)}

/-- Pairings with a continuous function supported in `K` pass to limits in `Lᵖ(K)`. -/
private theorem tendsto_integral_bilin_of_support {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {p q : ℝ≥0∞} [p.HolderConjugate q]
    (B : V →L[ℝ] W →L[ℝ] ℝ) {K : Set (Phase d)} (hK : IsCompact K)
    {a : ℕ → Phase d → V} {a₀ : Phase d → V} {c : Phase d → W} (hc : Continuous c)
    (hcK : ∀ z ∉ K, c z = 0) (ha : ∀ n, MemLp (a n) p (volume.restrict K))
    (ha₀ : MemLp a₀ p (volume.restrict K))
    (ht : Tendsto (fun n ↦ eLpNorm (a n - a₀) p (volume.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z, B (a n z) (c z)) atTop (𝓝 (∫ z, B (a₀ z) (c z))) := by
  have hcL : MemLp c q (volume.restrict K) :=
    (hc.memLp_of_hasCompactSupport (.intro hK hcK)).restrict K
  have h := tendsto_integral_bilin_of_tendsto_eLpNorm B ha ha₀ (fun _ ↦ hcL) hcL ht (by simp)
  have e (b : Phase d → V) : ∫ z in K, B (b z) (c z) = ∫ z, B (b z) (c z) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by simp [hcK z hz]
  simpa only [e] using h

/-- Inner products with a continuous function supported in `K` pass to limits in `L²(K)`. -/
private theorem tendsto_integral_inner_of_support {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {K : Set (Phase d)} (hK : IsCompact K)
    {a : ℕ → Phase d → V} {a₀ c : Phase d → V} (hc : Continuous c) (hcK : ∀ z ∉ K, c z = 0)
    (ha : ∀ n, MemLp (a n) 2 (volume.restrict K)) (ha₀ : MemLp a₀ 2 (volume.restrict K))
    (ht : Tendsto (fun n ↦ eLpNorm (a n - a₀) 2 (volume.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z, inner ℝ (a n z) (c z)) atTop (𝓝 (∫ z, inner ℝ (a₀ z) (c z))) :=
  tendsto_integral_bilin_of_support (q := 2) (innerSL ℝ) hK hc hcK ha ha₀ ht

/-- The left side of the weak inequality is the sum of its two terms. -/
theorem IsTest.integral_add_eq {φ : Phase d → ℝ} (hφ : IsTest U φ)
    (hf : MemLp f 2 (volume.restrict (tsupport φ)))
    (hS : MemLp S 2 (volume.restrict (tsupport φ))) :
    ∫ z, (-(f z * transport φ z) + inner ℝ (S z) (vGrad φ z)) =
      -(∫ z, f z * transport φ z) + ∫ z, inner ℝ (S z) (vGrad φ z) := by
  have hK := hφ.hasCompactSupport
  have cφ := hφ.contDiff
  have h0 {z : Phase d} (hz : z ∉ tsupport φ) := transport_of_notMem_tsupport hz
  have h1 {z : Phase d} (hz : z ∉ tsupport φ) := vGrad_of_notMem_tsupport hz
  have i1 : IntegrableOn (fun z ↦ f z * transport φ z) (tsupport φ) := hf.integrable_mul (q := 2)
    (((continuous_transport cφ).memLp_of_hasCompactSupport (.intro hK fun _ ↦ h0)).restrict _)
  have i2 : IntegrableOn (fun z ↦ inner ℝ (S z) (vGrad φ z)) (tsupport φ) :=
    integrable_inner_of_memLp hS
    (((continuous_vGrad cφ).memLp_of_hasCompactSupport (.intro hK fun _ ↦ h1)).restrict _)
  rw [← integral_neg, ← integral_add]
  · exact (i1.integrable_of_forall_notMem_eq_zero fun z hz ↦ by simp [h0 hz]).neg
  · exact i2.integrable_of_forall_notMem_eq_zero fun z hz ↦ by simp [h1 hz]

/-- **Limits of subsolutions are subsolutions.** The approximations may depend on the compact set
and need only be subsolutions near it. -/
theorem IsKineticSub.of_tendsto (hf : ∀ K ⊆ U, IsCompact K → MemLp f 2 (volume.restrict K))
    (hH : ∀ K ⊆ U, IsCompact K → MemLp H 2 (volume.restrict K))
    (hS : ∀ K ⊆ U, IsCompact K → MemLp S 2 (volume.restrict K))
    (hg : ∀ K ⊆ U, IsCompact K → IntegrableOn g K)
    (h : ∀ K ⊆ U, IsCompact K → ∃ (V : Set (Phase d)) (F G : ℕ → Phase d → ℝ)
      (H' S' : ℕ → Phase d → EuclideanSpace ℝ (Fin d)), K ⊆ V ∧
      (∀ n, IsKineticSub V (F n) (H' n) (S' n) (G n)) ∧
      Tendsto (fun n ↦ eLpNorm (F n - f) 2 (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (H' n - H) 2 (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (S' n - S) 2 (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (G n - g) 1 (volume.restrict K)) atTop (𝓝 0)) :
    IsKineticSub U f H S g := by
  refine ⟨hf, hH, hS, hg, fun φ hφ w ↦ ?_, fun φ hφ h0 ↦ ?_⟩
  all_goals
    have hK := hφ.hasCompactSupport.isCompact
    have hU := hφ.tsupport_subset
    have cφ := hφ.contDiff
    obtain ⟨V, F, G, H', S', hV, hs, tF, tH, tS, tG⟩ := h _ hU hK
    have hφV : IsTest V φ := ⟨cφ, hφ.hasCompactSupport, hV⟩
  · have h1 := tendsto_integral_bilin_of_support (q := 2) (.mul ℝ ℝ) hK
      (c := fun z ↦ inner ℝ (vGrad φ z) w) (by fun_prop)
      (fun z hz ↦ by simp [vGrad_of_notMem_tsupport hz]) (fun n ↦ (hs n).memLp _ hV hK)
      (hf _ hU hK) tF
    have h2 : Tendsto (fun n ↦ ∫ z, inner ℝ (H' n z) (φ z • w)) atTop
        (𝓝 (∫ z, inner ℝ (H z) (φ z • w))) := tendsto_integral_inner_of_support hK
      (by fun_prop) (fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz])
      (fun n ↦ (hs n).memLp_grad _ hV hK) (hH _ hU hK) tH
    simp only [real_inner_smul_right] at h2
    exact tendsto_nhds_unique h1 (h2.neg.congr fun n ↦ ((hs n).weakGrad φ hφV w).symm)
  · have h1 := tendsto_integral_bilin_of_support (q := 2) (.mul ℝ ℝ) hK (continuous_transport cφ)
      (fun z ↦ transport_of_notMem_tsupport) (fun n ↦ (hs n).memLp _ hV hK) (hf _ hU hK) tF
    have h2 : Tendsto (fun n ↦ ∫ z, inner ℝ (S' n z) (vGrad φ z)) atTop
        (𝓝 (∫ z, inner ℝ (S z) (vGrad φ z))) :=
      tendsto_integral_inner_of_support hK (continuous_vGrad cφ)
      (fun z ↦ vGrad_of_notMem_tsupport) (fun n ↦ (hs n).memLp_flux _ hV hK) (hS _ hU hK) tS
    have h3 := tendsto_integral_bilin_of_support (q := ⊤) (.mul ℝ ℝ) hK cφ.continuous
      (fun z ↦ image_eq_zero_of_notMem_tsupport)
      (fun n ↦ memLp_one_iff_integrable.2 ((hs n).integrableOn _ hV hK))
      (memLp_one_iff_integrable.2 (hg _ hU hK)) tG
    simp only [ContinuousLinearMap.mul_apply'] at h1 h3
    rw [hφ.integral_add_eq (hf _ hU hK) (hS _ hU hK)]
    exact le_of_tendsto_of_tendsto' (h1.neg.add h2) h3 fun n ↦ (hφV.integral_add_eq
      ((hs n).memLp _ hV hK) ((hs n).memLp_flux _ hV hK)).symm.trans_le ((hs n).le φ hφV h0)

/-- The source of a subsolution can be increased. -/
theorem IsKineticSub.mono_source (h : IsKineticSub U f H S g) {g' : Phase d → ℝ}
    (hg' : ∀ K ⊆ U, IsCompact K → IntegrableOn g' K) (hle : ∀ᵐ z ∂volume.restrict U, g z ≤ g' z) :
    IsKineticSub U f H S g' := by
  refine { h with integrableOn := hg', le := fun φ hφ h0 ↦ (h.le φ hφ h0).trans ?_ }
  have hK := hφ.hasCompactSupport.isCompact
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ) fun z hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport hz],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ) (f := fun z ↦ g' z * φ z)
      fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]]
  have cφ := hφ.contDiff.continuous.continuousOn (s := tsupport φ)
  refine setIntegral_mono_ae_restrict ((h.integrableOn _ hφ.tsupport_subset hK).mul_continuousOn
    cφ hK) ((hg' _ hφ.tsupport_subset hK).mul_continuousOn cφ hK) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hφ.tsupport_subset hle] with z hz
  exact mul_le_mul_of_nonneg_right hz (h0 z)

/-- Subsolutions can be changed on null sets. -/
theorem IsKineticSub.congr {f f' g : Phase d → ℝ} {H S : Phase d → EuclideanSpace ℝ (Fin d)}
    (h : IsKineticSub U f H S g) (hf : f =ᵐ[volume.restrict U] f') : IsKineticSub U f' H S g := by
  have e {K : Set (Phase d)} (hK : K ⊆ U) := ae_restrict_of_ae_restrict_of_subset hK hf
  refine .of_tendsto (fun K hK hKc ↦ (h.memLp K hK hKc).ae_eq (e hK)) h.memLp_grad h.memLp_flux
    h.integrableOn fun K hK _ ↦ ⟨U, fun _ ↦ f, fun _ ↦ g, fun _ ↦ H, fun _ ↦ S, hK, fun _ ↦ h, ?_⟩
  have h0 : f - f' =ᵐ[volume.restrict K] 0 := (e hK).mono fun z hz ↦ sub_eq_zero.2 hz
  simp [eLpNorm_congr_ae h0]

end EllipticRegularity.Kinetic
