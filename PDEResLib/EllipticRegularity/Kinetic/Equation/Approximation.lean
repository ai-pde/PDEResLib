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

/-- **A sequence of mollifications** near a compact subset `K` of `U`, which converges in `Lᵖ(K)`
for every function that is in `Lᵖ` on the compact subsets of `U`. -/
theorem exists_seq_mollify {U : Set (Phase d)} (hU : IsOpen U) {K : Set (Phase d)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (L : Set (Phase d)) (N : ℕ → Set (Phase d)) (ρ : ℕ → Phase d → ℝ), IsCompact L ∧ L ⊆ U ∧
      (∀ n, IsTest (N n) (ρ n)) ∧ (∀ n ζ, 0 ≤ ρ n ζ) ∧ (∀ n, ∫ ζ, ρ n ζ = 1) ∧
      (∀ n, ∀ z ∈ K, ∀ ζ ∈ N n, kmul ζ z ∈ interior L) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ≥0∞}
        {f : Phase d → E}, 1 ≤ p → p ≠ ⊤ → (∀ K ⊆ U, IsCompact K → MemLp f p (volume.restrict K)) →
        LocallyIntegrable (L.indicator f) ∧
        Tendsto (fun n ↦ eLpNorm (mollify (ρ n) (L.indicator f) - f) p (volume.restrict K)) atTop
          (𝓝 0) := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨N, ρ, hρ, h0, h1, hN, hz⟩ := exists_seq_isTest hK isOpen_interior hKL
  exact ⟨L, N, ρ, hL, hLU, hρ, h0, h1, hz, fun hp hp' hf ↦
    ⟨(integrable_indicator_of_memLp hL hp (hf L hLU hL)).locallyIntegrable,
      tendsto_eLpNorm_mollify_indicator_sub hρ h0 h1 hN hK.measurableSet hL
        (hKL.trans interior_subset) hp hp' (hf L hLU hL)⟩⟩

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
  obtain ⟨L, N, ρ, hL, hLU, hρ, h0, h1, hz, hlim⟩ := exists_seq_mollify hU hK hKU
  have hV := h.indicator hL.measurableSet interior_subset hLU
  obtain ⟨hfi, hf⟩ := hlim one_le_two (by simp) h.memLp
  obtain ⟨hHi, hH⟩ := hlim one_le_two (by simp) h.memLp_grad
  obtain ⟨hSi, hS⟩ := hlim one_le_two (by simp) h.memLp_flux
  obtain ⟨hgi, hg⟩ := hlim le_rfl (by simp) fun K hK hKc ↦
    memLp_one_iff_integrable.2 (h.integrableOn K hK hKc)
  have hs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Phase d → E}
      (hf : LocallyIntegrable f) (n : ℕ) : ContDiff ℝ ∞ (mollify (ρ n) f) :=
    contDiff_mollify (hρ n).contDiff (hρ n).hasCompactSupport hf
  refine ⟨_, _, _, hs hfi, hs hSi, hs hgi, fun n z hzK ↦ ?_, fun n z hzK ↦
    hV.transport_mollify_le (hρ n) (h0 n) (hz n z hzK) hfi hSi, hf, hH.congr fun n ↦
      eLpNorm_congr_ae ?_, hS, hg⟩
  · refine mollify_mem (hρ n) (h0 n) (h1 n) (integrable_indicator_of_memLp hL one_le_two
      (h.memLp L hLU hL)) hI hIc ?_ (hz n z hzK)
    filter_upwards [ae_imp_of_ae_restrict hfI] with z h hz
    simpa [interior_subset hz] using h (hLU (interior_subset hz))
  · filter_upwards [ae_restrict_mem hK.measurableSet] with z hzK
    simp [hV.vGrad_mollify (hρ n) (hz n z hzK) hfi hHi]

end EllipticRegularity.Kinetic
