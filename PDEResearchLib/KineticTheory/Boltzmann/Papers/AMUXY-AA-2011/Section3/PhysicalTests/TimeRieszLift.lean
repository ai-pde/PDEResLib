import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.PhysicalTests.RieszLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.TimeRieszLift
/-! # Time-dependent compact tests in the fixed-weight evolution -/
open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff LineDeriv RealInnerProductSpace SchwartzMap Topology
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA
local notation "A" => PhaseMultiIndex 3 3
local notation "S" => smoothCollisionCore
local notation "Q" => 𝓢(ℝ × Phase, ℝ)
/-- The fixed-weight Riesz lift is linear and bounded on every common compact support. -/
theorem exists_fixedRieszLiftLinear {n : ℕ} {ℓ s γ : ℝ}
    (c : A → ℝ) (hc : ∀ a, 0 < c a) :
    ∃ L : S →ₗ[ℝ] FixedTest n ℓ s γ,
      (∀ φ u, ⟪scaleEnergy c hc (fixedTestToEnergy n ℓ s γ (L φ)), scaleEnergy c hc u⟫ =
        phasePhysicalTestDual φ u) ∧
      ∀ R : ℝ, ∃ C ≥ 0, ∀ φ : S, tsupport (φ : Phase → ℝ) ⊆ ball 0 R →
        ‖L φ‖ ≤ C * (SchwartzMap.seminorm ℝ 0 0 (compactCoreSchwartz φ) +
          SchwartzMap.seminorm ℝ 0 1 (compactCoreSchwartz φ)) := by
  let E := scaleEnergyEquiv (I := derivativeOrders n n)
    (w := fun _ => ContinuousWeight.bracketRpow (Vel 3) ℓ) c hc
  let j := E.toContinuousLinearMap.comp (fixedTestToEnergy n ℓ s γ)
  have hj : Function.Injective j := E.injective.comp (fixedTestToEnergy_injective n ℓ s γ)
  have hd : 0 ≤ fixedTestShift s γ := zero_le_one.trans (le_max_left _ _)
  have bounds (R : ℝ) := exists_fixedRieszLift_on_ball (n := n) (ℓ := ℓ) hd c hc R
  have lift (R : ℝ) (φ : S) (hφ : tsupport (φ : Phase → ℝ) ⊆ ball 0 R) :
      ∃ v : FixedTest n ℓ s γ, ‖v‖ ≤ (bounds R).choose *
        (SchwartzMap.seminorm ℝ 0 0 (compactCoreSchwartz φ) +
          SchwartzMap.seminorm ℝ 0 1 (compactCoreSchwartz φ)) ∧
        ∀ u, ⟪j v, E u⟫ = phasePhysicalTestDual φ u := by
    let ψ := compactCoreSchwartz φ
    let D := SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ 0 1 ψ
    exact (bounds R).choose_spec.2 φ hφ
      (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
      (fun z => (SchwartzMap.norm_le_seminorm ℝ ψ z).trans
        (le_add_of_nonneg_right (apply_nonneg _ _))) (fun z => by
          change ‖fderiv ℝ ψ z‖ ≤ D
          rw [← norm_iteratedFDeriv_one]
          exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ ψ 1 z).trans
            (le_add_of_nonneg_left (apply_nonneg _ _)))
  have hF (φ : S) : ∃ v : FixedTest n ℓ s γ, ∀ u, ⟪j v, E u⟫ = phasePhysicalTestDual φ u := by
    obtain ⟨R, hR⟩ := φ.property.2.isCompact.isBounded.subset_ball (0 : Phase)
    obtain ⟨v, _, hv⟩ := lift R φ hR
    exact ⟨v, hv⟩
  choose F hF using hF
  have eq (v w : FixedTest n ℓ s γ) (h : ∀ u, ⟪j v, E u⟫ = ⟪j w, E u⟫) : v = w :=
    hj (ext_inner_right ℝ fun x => by simpa only [E.apply_symm_apply] using h (E.symm x))
  let L : S →ₗ[ℝ] FixedTest n ℓ s γ :=
    { toFun := F
      map_add' := fun φ ψ => eq _ _ fun u => by
        rw [hF, map_add, inner_add_left, hF, hF]
        exact (fixedPhysicalTestLinear u).map_add φ ψ
      map_smul' := fun b φ => eq _ _ fun u => by
        rw [hF, RingHom.id_apply, map_smul, real_inner_smul_left, hF]
        exact (fixedPhysicalTestLinear u).map_smul b φ }
  refine ⟨L, hF, fun R => ⟨(bounds R).choose, (bounds R).choose_spec.1, fun φ hφ => ?_⟩⟩
  obtain ⟨v, hv, hPair⟩ := lift R φ hφ
  change ‖F φ‖ ≤ _
  rw [eq (F φ) v (fun u => (hF φ u).trans (hPair u).symm)]
  exact hv
/-- A bounded lift on a fixed support commutes with differentiation of a compact time test. -/
theorem hasDerivAt_fixedRiesz_timeSlice {n : ℕ} {ℓ s γ : ℝ}
    (L : S →ₗ[ℝ] FixedTest n ℓ s γ)
    (hL : ∀ R : ℝ, ∃ C ≥ 0, ∀ φ : S, tsupport (φ : Phase → ℝ) ⊆ ball 0 R →
      ‖L φ‖ ≤ C * (SchwartzMap.seminorm ℝ 0 0 (compactCoreSchwartz φ) +
        SchwartzMap.seminorm ℝ 0 1 (compactCoreSchwartz φ)))
    (f : Q) (hf : HasCompactSupport f) (t : ℝ) :
    HasDerivAt (fun r => L (compactSchwartzTimeSlice f hf r))
      (L (compactSchwartzTimeSlice (∂_{((1, 0) : ℝ × Phase)} f)
        (compactSupport_timeLineDeriv hf) t)) t := by
  let F := compactSchwartzTimeSlice f hf
  let d : Q := ∂_{((1, 0) : ℝ × Phase)} f
  let G := compactSchwartzTimeSlice d (compactSupport_timeLineDeriv hf) t
  let W (r : ℝ) := slope F t r - G
  obtain ⟨R, hR⟩ := (hf.isCompact.union
    (compactSupport_timeLineDeriv hf).isCompact).isBounded.subset_ball (0 : ℝ × Phase)
  obtain ⟨C, _, hC⟩ := hL R
  have slice {a : Q} {ha : HasCompactSupport a}
      (h : tsupport a ⊆ ball (0 : ℝ × Phase) R) (r : ℝ) :
      tsupport (compactSchwartzTimeSlice a ha r : Phase → ℝ) ⊆ ball 0 R := by
    refine (tsupport_comp_subset_preimage (a : ℝ × Phase → ℝ)
      (continuous_const.prodMk continuous_id : Continuous (fun z : Phase => (r, z)))).trans ?_
    exact fun z hz => mem_ball_zero_iff.mpr
      ((norm_snd_le (r, z)).trans_lt (mem_ball_zero_iff.mp (h hz)))
  have hW (r : ℝ) : tsupport (W r : Phase → ℝ) ⊆ ball 0 R := by
    let U := tsupport (F r : Phase → ℝ) ∪ tsupport (F t : Phase → ℝ) ∪ tsupport (G : Phase → ℝ)
    have hU : IsClosed U := ((isClosed_tsupport _).union (isClosed_tsupport _)).union
      (isClosed_tsupport _)
    have hF (u : ℝ) : tsupport (F u : Phase → ℝ) ⊆ ball 0 R :=
      slice (ha := hf) (fun _ h => hR (Or.inl h)) u
    have hG : tsupport (G : Phase → ℝ) ⊆ ball 0 R :=
      slice (ha := compactSupport_timeLineDeriv hf) (fun _ h => hR (Or.inr h)) t
    refine (closure_minimal ?_ hU).trans (union_subset (union_subset (hF r) (hF t)) hG)
    intro z hz
    contrapose! hz
    have h₁ := image_eq_zero_of_notMem_tsupport (fun h => hz (Or.inl (Or.inl h)))
    have h₂ := image_eq_zero_of_notMem_tsupport (fun h => hz (Or.inl (Or.inr h)))
    have h₃ := image_eq_zero_of_notMem_tsupport (fun h => hz (Or.inr h))
    rw [Function.notMem_support]
    change (r - t)⁻¹ • ((F r : Phase → ℝ) z - (F t : Phase → ℝ) z) - (G : Phase → ℝ) z = 0
    simp only [h₁, h₂, h₃, sub_self, smul_zero]
  have hSch : Tendsto (fun r => compactCoreSchwartz (W r)) (𝓝[≠] t) (𝓝 0) := by
    have hW' (r : ℝ) :
        compactCoreSchwartz (W r) = slope (schwartzTimeSlice f) t r - schwartzTimeSlice d t := by
      ext z
      rfl
    simpa only [hW', d, sub_self] using
      (tendsto_slope_schwartzTimeSlice f t).sub (tendsto_const_nhds (x := schwartzTimeSlice d t))
  have hSem (k : ℕ) :
      Tendsto (fun r => SchwartzMap.seminorm ℝ 0 k (compactCoreSchwartz (W r)))
        (𝓝[≠] t) (𝓝 0) := by
    let P := SchwartzMap.seminorm ℝ 0 k (E := Phase) (F := ℝ)
    have hP : Continuous P := (schwartz_withSeminorms ℝ Phase ℝ).continuous_seminorm (0, k)
    have ht : Tendsto (fun r => P (compactCoreSchwartz (W r))) (𝓝[≠] t) (𝓝 (P 0)) :=
      (hP.tendsto _).comp hSch
    rwa [map_zero] at ht
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero, mul_zero] using ((hSem 0).add (hSem 1)).const_mul C)
    (fun _ => norm_nonneg _) (fun r => ?_)
  have he : slope (fun r => L (F r)) t r - L G = L (W r) := by
    unfold W
    rw [map_sub]
    congr 1
    change (r - t)⁻¹ • (L (F r) - L (F t)) = L ((r - t)⁻¹ • (F r - F t))
    rw [map_smul, map_sub]
  rw [he]
  exact hC _ (hW r)
end KineticTheory.Boltzmann.AMUXY.AA
