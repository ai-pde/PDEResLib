import Mathlib.MeasureTheory.Function.L2Space
import PDEResLib.EllipticRegularity.Kinetic.Equation.Mollification

/-!
# Approximation of kinetic subsolutions by smooth subsolutions

Mollification by left translations of the Galilean group commutes exactly with `∂ₜ + v · ∇ₓ` and
with `∇ᵥ`, so the mollified functions are smooth subsolutions, without a commutator.

## Main results

* `IsKineticSub.transport_mollify_le`, `IsKineticSub.vGrad_mollify`: the mollified relations hold
  pointwise.
* `IsKineticSub.exists_approx`: approximation by smooth subsolutions on compact sets.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- On a subset `V` of a measurable set `L ⊆ U` a subsolution on `U` may be replaced by zero
outside `L`. -/
theorem IsKineticSub.indicator {U V L : Set (Phase d)} {f g : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsKineticSub U f H S g)
    (hL : MeasurableSet L) (hVL : V ⊆ L) (hLU : L ⊆ U) :
    IsKineticSub V (L.indicator f) (L.indicator H) (L.indicator S) (L.indicator g) := by
  have hV {φ : Phase d → ℝ} (hφ : IsTest V φ) : IsTest U φ :=
    hφ.mono (hVL.trans hLU)
  have h0 {φ : Phase d → ℝ} (hφ : IsTest V φ) {z} (hz : z ∉ L) : φ z = 0 ∧ fderiv ℝ φ z = 0 :=
    have hz : z ∉ tsupport φ := fun h ↦ hz (hVL (hφ.tsupport_subset h))
    ⟨image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz⟩
  refine ⟨fun K hK hc ↦ (h.memLp K (hK.trans (hVL.trans hLU)) hc).indicator hL.nullMeasurableSet,
    fun K hK hc ↦ (h.memLp_grad K (hK.trans (hVL.trans hLU)) hc).indicator hL.nullMeasurableSet,
    fun K hK hc ↦ (h.memLp_flux K (hK.trans (hVL.trans hLU)) hc).indicator hL.nullMeasurableSet,
    fun K hK hc ↦ (h.integrableOn K (hK.trans (hVL.trans hLU)) hc).indicator hL, fun φ hφ w ↦ ?_,
    fun φ hφ hp ↦ ?_⟩
  · convert h.weakGrad φ (hV hφ) w using 3 with z
    · by_cases hz : z ∈ L <;> simp [hz, inner_vGrad, h0 hφ]
    · funext z
      by_cases hz : z ∈ L <;> simp [hz, h0 hφ]
  · convert h.le φ (hV hφ) hp using 3 with z z
    · by_cases hz : z ∈ L <;> simp [hz, transport, vGrad, h0 hφ]
    · by_cases hz : z ∈ L <;> simp [hz, h0 hφ]

section Mollify

variable {V N : Set (Phase d)} {ρ f g : Phase d → ℝ} {H S : Phase d → EuclideanSpace ℝ (Fin d)}
  {z : Phase d}

/-- The velocity gradient of the mollification is the mollified weak velocity gradient. -/
theorem IsKineticSub.vGrad_mollify (h : IsKineticSub V f H S g) (hρ : IsTest N ρ)
    (hz : ∀ ζ ∈ N, kmul ζ z ∈ V) (hf : LocallyIntegrable f) (hH : LocallyIntegrable H) :
    vGrad (mollify ρ f) z = mollify ρ H z := by
  have hk := hρ.comp_kmul_kinv hz
  refine ext_inner_right ℝ fun w ↦ ?_
  have h1 := fderiv_mollify hρ.contDiff hρ.hasCompactSupport hf z (0, 0, w)
  have h2 := h.weakGrad _ hk w
  have h3 := integral_inner (𝕜 := ℝ) (hH.integrable_smul_left_of_hasCompactSupport
    hk.contDiff.continuous hk.hasCompactSupport) w
  simp only [zero_smul, add_zero, smul_eq_mul] at h1
  simp only [inner_vGrad] at h2
  simp only [inner_vGrad, h1, mul_comm, h2, mollify, neg_neg]
  simpa [real_inner_comm, real_inner_smul_right, mul_comm] using h3

/-- **The mollified inequality holds pointwise.** -/
theorem IsKineticSub.transport_mollify_le (h : IsKineticSub V f H S g) (hρ : IsTest N ρ)
    (h0 : ∀ ζ, 0 ≤ ρ ζ) (hz : ∀ ζ ∈ N, kmul ζ z ∈ V) (hf : LocallyIntegrable f)
    (hS : LocallyIntegrable S) :
    transport (mollify ρ f) z ≤ vDiv (mollify ρ S) z + mollify ρ g z := by
  have hk := hρ.comp_kmul_kinv hz
  have h1 := h.le _ hk fun w ↦ h0 _
  have h2 : Integrable fun w ↦ f w * transport (fun w ↦ ρ (kmul w (kinv z))) w := by
    simpa only [mul_comm, smul_eq_mul] using!
      hk.integrable_fderiv_smul hf (X := fun w ↦ (1, w.2.2, 0)) (by fun_prop)
  rw [integral_add h2.fun_neg (hk.integrable_inner_vGrad hS), integral_neg] at h1
  rw [transport_mollify hρ.contDiff hρ.hasCompactSupport hf,
    vDiv_mollify hρ.contDiff hρ.hasCompactSupport hS]
  simp only [mollify, smul_eq_mul, mul_comm _ (g _)]
  linarith

end Mollify

/-- **Smooth approximation of subsolutions.** On a compact subset `K` of `U` a subsolution is the
limit of smooth functions which satisfy the differential inequality pointwise on `K`, and which take
their values in every closed convex set that contains the values of `f`. -/
theorem IsKineticSub.exists_approx {U : Set (Phase d)} {f g : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsKineticSub U f H S g) (hU : IsOpen U)
    {K : Set (Phase d)} (hK : IsCompact K) (hKU : K ⊆ U) {I : Set ℝ} (hI : IsClosed I)
    (hIc : Convex ℝ I) (hfI : ∀ᵐ z ∂volume.restrict U, f z ∈ I) :
    ∃ (F : ℕ → Phase d → ℝ) (S' : ℕ → Phase d → EuclideanSpace ℝ (Fin d)) (G : ℕ → Phase d → ℝ),
      (∀ n, ContDiff ℝ ∞ (F n)) ∧ (∀ n, ContDiff ℝ ∞ (S' n)) ∧ (∀ n, ContDiff ℝ ∞ (G n)) ∧
      (∀ n, ∀ z ∈ K, F n z ∈ I) ∧
      (∀ n, ∀ z ∈ K, transport (F n) z ≤ vDiv (S' n) z + G n z) ∧
      Tendsto (fun n ↦ eLpNorm (F n - f) 2 (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (vGrad (F n) - H) 2 (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (S' n - S) 2 (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (G n - g) 1 (volume.restrict K)) atTop (𝓝 0) := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  have hV := h.indicator hL.measurableSet interior_subset hLU
  have hf := h.memLp L hLU hL
  have hH := h.memLp_grad L hLU hL
  have hS := h.memLp_flux L hLU hL
  have hg := memLp_one_iff_integrable.2 (h.integrableOn L hLU hL)
  have hfi := integrable_indicator_of_memLp hL one_le_two hf
  have hHi := (integrable_indicator_of_memLp hL one_le_two hH).locallyIntegrable
  have hSi := (integrable_indicator_of_memLp hL one_le_two hS).locallyIntegrable
  have hgi := (integrable_indicator_of_memLp hL le_rfl hg).locallyIntegrable
  obtain ⟨N, ρ, hρ, h0, h1, hN, hz⟩ := exists_seq_isTest hK isOpen_interior hKL
  have hs n := (hρ n).contDiff
  have hc n := (hρ n).hasCompactSupport
  have hKL' := hKL.trans interior_subset
  refine ⟨fun n ↦ mollify (ρ n) (L.indicator f), fun n ↦ mollify (ρ n) (L.indicator S),
    fun n ↦ mollify (ρ n) (L.indicator g), fun n ↦ contDiff_mollify (hs n) (hc n)
      hfi.locallyIntegrable, fun n ↦ contDiff_mollify (hs n) (hc n) hSi,
    fun n ↦ contDiff_mollify (hs n) (hc n) hgi, fun n z hzK ↦ ?_, fun n z hzK ↦
      hV.transport_mollify_le (hρ n) (h0 n) (hz n z hzK) hfi.locallyIntegrable hSi,
    tendsto_eLpNorm_mollify_indicator_sub hρ h0 h1 hN hK.measurableSet hL hKL' one_le_two
      (by simp) hf, ?_, tendsto_eLpNorm_mollify_indicator_sub hρ h0 h1 hN hK.measurableSet hL hKL'
      one_le_two (by simp) hS, tendsto_eLpNorm_mollify_indicator_sub hρ h0 h1 hN hK.measurableSet
      hL hKL' le_rfl (by simp) hg⟩
  · refine mollify_mem (hρ n) (h0 n) (h1 n) hfi hI hIc ?_ (hz n z hzK)
    filter_upwards [ae_imp_of_ae_restrict hfI] with z h hz
    simpa [interior_subset hz] using h (hLU (interior_subset hz))
  · refine (tendsto_eLpNorm_mollify_indicator_sub hρ h0 h1 hN hK.measurableSet hL hKL' one_le_two
      (by simp) hH).congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hzK
    simp [hV.vGrad_mollify (hρ n) (hz n z hzK) hfi.locallyIntegrable hHi]

end EllipticRegularity.Kinetic
