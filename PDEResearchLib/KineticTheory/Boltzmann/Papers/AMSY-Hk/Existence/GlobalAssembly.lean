import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LocalRestriction

/-! # Assembling consistent solutions on arbitrary finite time horizons -/

open Filter MeasureTheory Set
open scoped NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 190000

variable {K : CollisionKernel 3} {s γ δ k : ℝ} {m₀ : ℝ≥0}
    {f₀ : WeightedJet 0 m₀ k}

/-- If `∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioo 0 ((n : ℝ) + 1)), p t`, then for almost every `t` with
respect to `volume.restrict (Ioi 0)`, `p t`. -/
private theorem ae_on_positive_of_ae_on_natural_intervals {p : ℝ → Prop}
    (h : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioo 0 ((n : ℝ) + 1)), p t) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), p t := by
  have hall : ∀ᵐ t ∂(volume : Measure ℝ), ∀ n : ℕ, t ∈ Ioo 0 ((n : ℝ) + 1) → p t :=
    ae_all_iff.2 fun n => (ae_restrict_iff' measurableSet_Ioo).1 (h n)
  apply (ae_restrict_iff' measurableSet_Ioi).2
  filter_upwards [hall] with t ht hpos
  exact ht ⌊t⌋₊ ⟨hpos, Nat.lt_floor_add_one t⟩

/-- Compatible solutions on arbitrarily long intervals determine a single solution
with the same weighted bounds on every finite interval. -/
theorem exists_globalSolution_of_compatible
    (u : ℕ → ℝ → WeightedJet 0 m₀ k)
    (hu : ∀ n : ℕ, IsLocalSolution K s γ ((n : ℝ) + 1) δ f₀ (u n))
    (he : ∀ j n : ℕ, j ≤ n → u j =ᵐ[volume.restrict (Ioo 0 ((j : ℝ) + 1))] u n) :
    ∃ f : ℝ → WeightedJet 0 m₀ k,
      (∀ T > (0 : ℝ), IsLocalSolution K s γ T δ f₀ f) ∧
        ∀ n : ℕ, f =ᵐ[volume.restrict (Ioo 0 ((n : ℝ) + 1))] u n := by
  let f (t : ℝ) := u ⌊t⌋₊ t
  have hf (n : ℕ) : f =ᵐ[volume.restrict (Ioo 0 ((n : ℝ) + 1))] u n := by
    have hall : ∀ᵐ t ∂(volume : Measure ℝ), ∀ j : ℕ, j ≤ n →
        t ∈ Ioo 0 ((j : ℝ) + 1) → u j t = u n t :=
      ae_all_iff.2 fun j => by
        by_cases hj : j ≤ n
        · exact ((ae_restrict_iff' measurableSet_Ioo).1 (he j n hj)).mono
            fun _ h _ => h
        · exact ae_of_all _ fun _ hj' => (hj hj').elim
    apply (ae_restrict_iff' measurableSet_Ioo).2
    filter_upwards [hall] with t ht hmem
    have hj : ⌊t⌋₊ ≤ n := by
      have hlt := (Nat.floor_le hmem.1.le).trans_lt hmem.2
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
    exact ht _ hj ⟨hmem.1, Nat.lt_floor_add_one t⟩
  refine ⟨f, fun T _ => ?_, hf⟩
  obtain ⟨n, hn⟩ := exists_nat_ge T
  exact ((hu n).congr_ae (hf n).symm).restrict (hn.trans (by linarith))

/-- Almost-everywhere estimates on the compatible finite-horizon solutions pass to
the assembled solution. -/
theorem ae_global_of_compatible {f : ℝ → WeightedJet 0 m₀ k}
    (u : ℕ → ℝ → WeightedJet 0 m₀ k)
    (hf : ∀ n : ℕ, f =ᵐ[volume.restrict (Ioo 0 ((n : ℝ) + 1))] u n)
    {p : ℝ → WeightedJet 0 m₀ k → Prop}
    (hp : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioo 0 ((n : ℝ) + 1)), p t (u n t)) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), p t (f t) :=
  ae_on_positive_of_ae_on_natural_intervals fun n => by
    filter_upwards [hf n, hp n] with t he ht
    exact he.symm ▸ ht

/-- Uniform decay and uniqueness on the finite horizons pass to the single
global solution. The hypotheses are the existence and estimates produced
by the continuation step for the fixed initial datum. -/
theorem exists_globalSolution_of_finite_horizon {rate C : ℝ}
    (h : ∀ n : ℕ, ∃ u : ℝ → WeightedJet 0 m₀ k,
      IsLocalSolution K s γ ((n : ℝ) + 1) δ f₀ u ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 ((n : ℝ) + 1)),
        ‖u t‖ ≤ C * Real.exp (-rate * t) * ‖f₀‖) ∧
      ∀ v : ℝ → WeightedJet 0 m₀ k, IsLocalSolution K s γ ((n : ℝ) + 1) δ f₀ v →
        v =ᵐ[volume.restrict (Ioo 0 ((n : ℝ) + 1))] u) :
    ∃ f : ℝ → WeightedJet 0 m₀ k,
      (∀ T > (0 : ℝ), IsLocalSolution K s γ T δ f₀ f) ∧
      (∀ᵐ t ∂volume.restrict (Ioi 0), ‖f t‖ ≤ C * Real.exp (-rate * t) * ‖f₀‖) ∧
      ∀ v : ℝ → WeightedJet 0 m₀ k, (∀ T > (0 : ℝ), IsLocalSolution K s γ T δ f₀ v) →
        v =ᵐ[volume.restrict (Ioi 0)] f := by
  choose u hsol hdec huniq using h
  have hc (j n : ℕ) (hjn : j ≤ n) :
      u j =ᵐ[volume.restrict (Ioo 0 ((j : ℝ) + 1))] u n := by
    have hle : (j : ℝ) + 1 ≤ (n : ℝ) + 1 := add_le_add_left (Nat.cast_le.mpr hjn) 1
    exact (huniq j (u n) ((hsol n).restrict hle)).symm
  obtain ⟨f, hf, he⟩ := exists_globalSolution_of_compatible u hsol hc
  refine ⟨f, hf, ?_, fun v hv => ?_⟩
  · exact ae_global_of_compatible u he
      (p := fun t w => ‖w‖ ≤ C * Real.exp (-rate * t) * ‖f₀‖) hdec
  · exact ae_on_positive_of_ae_on_natural_intervals fun n =>
      (huniq n v (hv ((n : ℝ) + 1) (by positivity))).trans (he n).symm

end KineticTheory.Boltzmann.AMSY
