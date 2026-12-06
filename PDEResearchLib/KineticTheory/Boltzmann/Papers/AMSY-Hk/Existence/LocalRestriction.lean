import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LocalStatement
import Mathlib.Analysis.Calculus.Deriv.Support

/-! # Restriction of local solutions to shorter time intervals -/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 170000

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {K : CollisionKernel 3} {s γ U T δ k : ℝ} {m₀ : ℝ≥0}
  {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k}

/-- The separated weak equation restricts to any shorter interval with the same initial value. -/
theorem IsWeakSolution.restrict (h : IsWeakSolution K T f₀ f) (hUT : U ≤ T) :
    IsWeakSolution K U f₀ f := by
  have hset : Ioo 0 U ⊆ Ioo 0 T := Ioo_subset_Ioo_right hUT
  have hμ : volume.restrict (Ioo 0 U) ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono_set volume hset
  refine ⟨h.1.mono_measure hμ, ae_mono hμ h.2.1, fun n φ => ?_⟩
  obtain ⟨hSpace, hTime, hEq⟩ := h.2.2 n φ
  refine ⟨ae_mono hμ hSpace, hTime.mono_set hset, fun η hη hSupport => ?_⟩
  have hSupport' : tsupport η ⊆ Iio T := hSupport.trans (Iio_subset_Iio hUT)
  have heq := hEq η hη hSupport'
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hset]
  · exact heq
  · intro t ht
    have hn : t ∉ tsupport (η : ℝ → ℝ) := fun h =>
      ht.2 ⟨ht.1.1, hSupport h⟩
    simp only [deriv_of_notMem_tsupport hn, image_eq_zero_of_notMem_tsupport hn,
      Complex.ofReal_zero, zero_mul, add_zero]

/-- The weak formulation depends only on the solution's time equivalence class. -/
theorem IsWeakSolution.congr_ae {g : ℝ → WeightedJet 0 m₀ k}
    (h : IsWeakSolution K T f₀ f) (he : f =ᵐ[volume.restrict (Ioo 0 T)] g) :
    IsWeakSolution K T f₀ g := by
  refine ⟨h.1.ae_eq he, ?_, fun n φ => ?_⟩
  · filter_upwards [h.2.1, he] with t ht heq
    exact heq ▸ ht
  obtain ⟨hSpace, hTime, hEq⟩ := h.2.2 n φ
  refine ⟨?_, ?_, fun η hη hηT => ?_⟩
  · filter_upwards [hSpace, he] with t ht heq
    exact heq ▸ ht
  · exact hTime.congr (he.mono fun _ hfg => by dsimp only; rw [hfg])
  · have hInt : (∫ t in Ioo 0 T,
        Complex.ofReal (deriv (η : ℝ → ℝ) t) * (f t).moment n φ +
          (η t : ℂ) * ((f t).moment n (transportTest n φ) +
            collisionMoment K n φ (f t).density (f t).density)) =
        ∫ t in Ioo 0 T, Complex.ofReal (deriv (η : ℝ → ℝ) t) * (g t).moment n φ +
          (η t : ℂ) * ((g t).moment n (transportTest n φ) +
            collisionMoment K n φ (g t).density (g t).density) :=
      integral_congr_ae (he.mono fun _ hfg => by dsimp only; rw [hfg])
    rw [← hInt]
    exact hEq η hη hηT

/-- Almost-everywhere replacement also preserves the positivity and dissipation bounds. -/
theorem IsLocalSolution.congr_ae {g : ℝ → WeightedJet 0 m₀ k}
    (h : IsLocalSolution K s γ T δ f₀ f)
    (he : f =ᵐ[volume.restrict (Ioo 0 T)] g) :
    IsLocalSolution K s γ T δ f₀ g := by
  refine ⟨h.weak.congr_ae he, ?_, (eLpNorm_congr_ae he).symm.trans_le h.bounded, ?_⟩
  · filter_upwards [h.nonnegative, he] with t ht heq
    exact heq ▸ ht
  obtain ⟨F, hF, hFrep, hFbound⟩ := h.dissipative
  refine ⟨F, hF, ?_, hFbound⟩
  filter_upwards [hFrep, he] with t ht heq
  exact heq ▸ ht

/-- The solution and dissipation bounds of Theorem 1.1 persist under restriction in time. -/
theorem IsLocalSolution.restrict (h : IsLocalSolution K s γ T δ f₀ f) (hUT : U ≤ T) :
    IsLocalSolution K s γ U δ f₀ f := by
  have hset : Ioo 0 U ⊆ Ioo 0 T := Ioo_subset_Ioo_right hUT
  have hμ : volume.restrict (Ioo 0 U) ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono_set volume hset
  refine ⟨h.weak.restrict hUT, ae_mono hμ h.nonnegative, ?_, ?_⟩
  · exact (eLpNorm_mono_measure f hμ).trans h.bounded
  obtain ⟨F, hF, hsame, hD⟩ := h.dissipative
  refine ⟨F, hF.mono_measure hμ, ae_mono hμ hsame, lt_of_le_of_lt ?_ hD⟩
  exact integral_mono_measure hμ (ae_of_all _ fun _ => sq_nonneg _)
    (hF.integrable_norm_pow (by norm_num))

/-- A larger solution radius also increases the admissible dissipation budget. -/
theorem IsLocalSolution.increase_radius {δ' : ℝ}
    (h : IsLocalSolution K s γ T δ f₀ f) (hδ : 0 ≤ δ) (hle : δ ≤ δ') :
    IsLocalSolution K s γ T δ' f₀ f := by
  refine ⟨h.weak, h.nonnegative, h.bounded.trans (ENNReal.ofReal_le_ofReal hle), ?_⟩
  obtain ⟨u, hu, he, hd⟩ := h.dissipative
  exact ⟨u, hu, he, hd.trans_le (pow_le_pow_left₀ hδ hle 2)⟩

end KineticTheory.Boltzmann.AMSY
