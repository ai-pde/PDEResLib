import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.GraphCoefficients
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.Inclusions
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.FiniteSpatialModes
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.FiniteModeSchwartzApprox

/-! # Finite Fourier fields in the graph norm

Finite Fourier sums are used here for density of the form domain.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal NNReal SchwartzMap Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Ordered coordinate pairs indexing distinct second-order partial derivatives in dimension
three. -/
private abbrev SecondIndex := {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)

private theorem hasSum_forward_phase_modes {s w : ℝ} (f : PhaseL2 s w) :
    HasSum (fun n : Modes => UnitAddTorus.mFourierModeLp n (phaseFourierCoeff s w n f)) f := by
  let L := UnitAddTorus.isHilbertSum_mFourierModeLp (d := Fin 3)
    (H := WeightedBesselPotentialSpace (Vel 3) ℂ s w 2)
  let U := L.linearIsometryEquiv
  have h := (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top (U f)).map
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap U.symm.continuous
  change HasSum (fun n => U.symm (lp.single 2 n (U f n))) (U.symm (U f)) at h
  have he (n : Modes) : U.symm (lp.single 2 n (U f n)) =
      UnitAddTorus.mFourierModeLp n (phaseFourierCoeff s w n f) :=
    L.linearIsometryEquiv_symm_apply_single (U f n)
  simpa only [he, U.symm_apply_apply] using h

private theorem tendsto_forward_extra_modes (m₀ : ℝ≥0) (k : ℝ)
    (F : ForwardSpatialDerivatives m₀ k) :
    Tendsto (fun B : Finset Modes => WithLp.toLp 2 (fun a : SecondIndex × Fin 3 =>
      ∑ n ∈ B, UnitAddTorus.mFourierModeLp n
        (phaseFourierCoeff 1 (k + 3 * m₀ - m₀ * 2) n (F a)))) atTop (𝓝 F) := by
  apply (PiLp.homeomorph (2 : ℝ≥0∞) _).isInducing.tendsto_nhds_iff.mpr
  exact tendsto_pi_nhds.mpr fun a => hasSum_forward_phase_modes (F a)

set_option maxHeartbeats 550000 in
/-- Finite Fourier fields are dense in the norm of the forward trial space,
including its additional derivatives. -/
theorem dense_forwardTrial_finite_modes (m₀ : ℝ≥0) (k : ℝ) :
    Dense {v : ForwardTrialSpace m₀ k | ∃ A : Finset Modes,
      ∀ n ∉ A, phaseFourierCoeff 1 (derivativeWeight m₀ (k + 3 * m₀) none) n
        ((forwardTrialToViscous m₀ k v).toComplex.derivative none) = 0} := by
  classical
  intro u
  let f := (forwardTrialToViscous m₀ k u).toComplex
  let F := (WithLp.ofLp u.val).2
  let v (j : ℕ) : RealPhaseSobolev 1 m₀ (k + 3 * m₀) :=
    RealPhaseSobolev.ofReal (∑ n ∈ spatialModeBox j, f.spatialMode n)
      (PhaseSobolev.IsReal.sum_spatialMode (fun _ hn => neg_mem_spatialModeBox hn)
        (forwardTrialToViscous m₀ k u).isReal_toComplex)
  have hv (j : ℕ) (n : Modes) (hn : n ∉ spatialModeBox j) :
      phaseFourierCoeff 1 (derivativeWeight m₀ (k + 3 * m₀) none) n
        ((v j).toComplex.derivative none) = 0 := by
    change phaseFourierCoeff 1 _ n ((∑ n ∈ spatialModeBox j, f.spatialMode n).derivative none) = 0
    rw [PhaseSobolev.phaseFourierCoeff_sum_spatialMode, if_neg hn]
  let x (j : ℕ) := Classical.choose (exists_forwardTrial_of_finite_support (v j) (spatialModeBox j)
    (hv j))
  have hx (j : ℕ) : forwardTrialToViscous m₀ k (x j) = v j :=
    Classical.choose_spec (exists_forwardTrial_of_finite_support (v j) (spatialModeBox j) (hv j))
  have hcofinal : Tendsto spatialModeBox atTop atTop := by
    refine tendsto_atTop.2 fun A => ?_
    exact (eventually_all_finset A).2 fun n _ => eventually_mem_spatialModeBox n
  have h₁ : Tendsto (fun j => (WithLp.ofLp (x j).val).1) atTop (𝓝 f) := by
    have he (j : ℕ) : (WithLp.ofLp (x j).val).1 = ∑ n ∈ spatialModeBox j, f.spatialMode n :=
      congrArg Subtype.val (hx j)
    simpa only [he, Function.comp_def] using f.hasSum_spatialMode.comp hcofinal
  have h₂ : Tendsto (fun j => (WithLp.ofLp (x j).val).2) atTop (𝓝 F) := by
    let w := k + 3 * m₀ - m₀ * 2
    let R (j : ℕ) : ForwardSpatialDerivatives m₀ k :=
      WithLp.toLp 2 (fun a : SecondIndex × Fin 3 => ∑ n ∈ spatialModeBox j,
        UnitAddTorus.mFourierModeLp n (phaseFourierCoeff 1 w n (F a)))
    have hR (j : ℕ) : (WithLp.ofLp (x j).val).2 = R j := by
      apply PiLp.ext
      intro a
      apply phaseFourierCoeff_injective 1 w
      funext n
      have he := forwardTrial_spatial_coeff (x j) a.1 a.2 n
      dsimp only at he
      rw [hx j] at he
      have hf := forwardTrial_spatial_coeff u a.1 a.2 n
      dsimp only at hf
      change phaseFourierCoeff 1 w n ((WithLp.ofLp (x j).val).2 (a.1, a.2)) =
        phaseFourierCoeff 1 w n (∑ m ∈ spatialModeBox j,
          UnitAddTorus.mFourierModeLp m (phaseFourierCoeff 1 w m (F a)))
      have he' : phaseFourierCoeff 1 w n ((WithLp.ofLp (x j).val).2 (a.1, a.2)) =
          SpatialDerivative.symbol (some (.inl a.2)) n •
            phaseFourierCoeff 1 w n ((v j).toComplex.derivative (some (.inr a.1))) := he
      rw [he']
      -- All graph components are determined by the same scalar Fourier cutoff.
      have hmode (m : Modes) :
          phaseFourierCoeff 1 w n (UnitAddTorus.mFourierModeLp m
            (phaseFourierCoeff 1 w m (F a))) =
            if m = n then phaseFourierCoeff 1 w m (F a) else 0 := by
        classical
        let L := UnitAddTorus.isHilbertSum_mFourierModeLp (d := Fin 3)
          (H := WeightedBesselPotentialSpace (Vel 3) ℂ 1 w 2)
        rw [← L.linearIsometryEquiv_symm_apply_single (phaseFourierCoeff 1 w m (F a))]
        change L.linearIsometryEquiv (L.linearIsometryEquiv.symm
          (lp.single 2 m (phaseFourierCoeff 1 w m (F a)))) n = _
        rw [LinearIsometryEquiv.apply_symm_apply]
        simp only [lp.single_apply, Pi.single_apply, eq_comm]
      have hsum := map_sum (phaseFourierCoeff 1 w n)
        (fun m => UnitAddTorus.mFourierModeLp m (phaseFourierCoeff 1 w m (F a))) (spatialModeBox j)
      rw [hsum]
      simp only [hmode, Finset.sum_ite_eq']
      change SpatialDerivative.symbol (some (.inl a.2)) n •
        phaseFourierCoeff 1 (derivativeWeight m₀ (k + 3 * m₀) (some (.inr a.1))) n
          ((∑ m ∈ spatialModeBox j, f.spatialMode m).derivative (some (.inr a.1))) = _
      rw [PhaseSobolev.phaseFourierCoeff_sum_spatialMode]
      split_ifs with hn
      · exact hf.symm
      · exact smul_zero _
    simpa only [hR, Function.comp_def] using (tendsto_forward_extra_modes m₀ k F).comp hcofinal
  have ht : Tendsto x atTop (𝓝 u) := by
    apply tendsto_subtype_rng.mpr
    let E := WithLp.prodContinuousLinearEquiv 2 ℂ (PhaseSobolev 1 m₀ (k + 3 * m₀))
      (ForwardSpatialDerivatives m₀ k)
    apply E.toHomeomorph.isInducing.tendsto_nhds_iff.mpr
    exact h₁.prodMk_nhds h₂
  exact isClosed_closure.mem_of_tendsto ht
    (Eventually.of_forall fun j => subset_closure ⟨spatialModeBox j, by rw [hx j]; exact hv j⟩)

/-- Finite Fourier fields with Schwartz velocity coefficients are dense in the trial norm. -/
theorem dense_forwardTrial_schwartz (m₀ : ℝ≥0) (k : ℝ) :
    Dense {v : ForwardTrialSpace m₀ k | ∃ A : Finset Modes, ∃ ψ : Modes → 𝓢(Vel 3, ℂ),
      HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ ∧ ∀ n ∉ A, ψ n = 0} := by
  classical
  let C := {v : ForwardTrialSpace m₀ k | ∃ A : Finset Modes, ∃ ψ : Modes → 𝓢(Vel 3, ℂ),
    HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ ∧ ∀ n ∉ A, ψ n = 0}
  intro v
  apply closure_minimal _ isClosed_closure (dense_forwardTrial_finite_modes m₀ k v)
  rintro u ⟨B, hB⟩
  let A := B ∪ B.image (fun j => -j)
  have hA : ∀ j ∈ A, -j ∈ A := by
    intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_union_left _ (by simpa only [neg_neg] using hi)
  let f := forwardTrialToViscous m₀ k u
  have hf : f.toSubmodule ∈ realFiniteFourierSpace 1 m₀ (k + 3 * m₀) A :=
    (mem_realFiniteFourierSpace_iff f.toSubmodule).2 fun n hn => hB n (hn ∘ Finset.mem_union_left _)
  have hApprox := mem_closure_real_finiteSchwartz_fields A hA f.toSubmodule hf
  let L := forwardFiniteFieldAmbient (m₀ := m₀) (k := k) A
  have hLift (g : RealPhaseSobolev 1 m₀ (k + 3 * m₀))
      (hg : g.toSubmodule ∈ realFiniteFourierSpace 1 m₀ (k + 3 * m₀) A) :
      L g.toComplex ∈ forwardTrialSubmodule m₀ k :=
    forwardFiniteFieldAmbient_mem g A ((mem_realFiniteFourierSpace_iff g.toSubmodule).1 hg)
  have he : L f.toComplex = u.val := congrArg ForwardTrialSpace.val
    (forwardTrialToViscous_injective m₀ k
      (show forwardTrialToViscous m₀ k ⟨L f.toComplex, hLift f hf⟩ =
        forwardTrialToViscous m₀ k u from RealPhaseSobolev.ext rfl))
  change u ∈ closure C
  rw [(ForwardTrialSpace.valₗᵢ m₀ k).isometry.isEmbedding.closure_eq_preimage_closure_image]
  change u.val ∈ closure (ForwardTrialSpace.val '' C)
  rw [← he]
  apply closure_mono _ (image_closure_subset_closure_image
    (continuous_forwardFiniteFieldAmbient (m₀ := m₀) (k := k) A) ⟨f.toComplex, hApprox, rfl⟩)
  rintro _ ⟨g, hg, rfl⟩
  change g.IsReal ∧ ∃ ψ : Modes → 𝓢(Vel 3, ℂ),
    HasSchwartzTopCoeffs g ψ ∧ ∀ n ∉ A, ψ n = 0 at hg
  obtain ⟨hreal, ψ, hψ, hψ₀⟩ := hg
  let gR : RealPhaseSobolev 1 m₀ (k + 3 * m₀) := RealPhaseSobolev.ofReal g hreal
  have hg : gR.toSubmodule ∈ realFiniteFourierSpace 1 m₀ (k + 3 * m₀) A := by
    apply (mem_realFiniteFourierSpace_iff gR.toSubmodule).2
    intro n hn
    apply WeightedBesselPotentialSpace.toDistribution_injective
    have h := hψ n
    rw [hψ₀ n hn, map_zero] at h
    exact h.trans WeightedBesselPotentialSpace.toDistribution_zero.symm
  exact ⟨⟨L g, hLift gR hg⟩, ⟨A, ψ, hψ, hψ₀⟩, rfl⟩

/-- The smooth trial core also gives a dense set of tests for the dissipation dual. -/
theorem dense_forward_dissipation_schwartz {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : s ≤ 1) (hγ : γ / 2 ≤ 3 * (m₀ : ℝ)) :
    Dense {u : RealPhaseSobolev s m₀ (k + γ / 2) |
      ∃ A : Finset Modes, ∃ φ : Modes → 𝓢(Vel 3, ℂ),
        HasSchwartzTopCoeffs u.toComplex φ ∧ ∀ n ∉ A, φ n = 0} := by
  let hW := add_le_add (le_refl k) hγ
  let L := forwardRealInclusion (m₀ := m₀) hs hW
  let I := forwardTrialToDissipation m₀ k hs hγ
  have hI : DenseRange I := (denseRange_forwardRealInclusion hs hW).comp
    (denseRange_forwardTrialToViscous m₀ k) L.continuous
  let D := {u : RealPhaseSobolev s m₀ (k + γ / 2) |
    ∃ A : Finset Modes, ∃ φ : Modes → 𝓢(Vel 3, ℂ),
      HasSchwartzTopCoeffs u.toComplex φ ∧ ∀ n ∉ A, φ n = 0}
  intro u
  refine closure_minimal (s := Set.range I) ?_ isClosed_closure (hI u)
  rintro _ ⟨v, rfl⟩
  apply closure_mono _ (image_closure_subset_closure_image I.continuous
    ⟨v, dense_forwardTrial_schwartz m₀ k v, rfl⟩)
  rintro _ ⟨u, hu, rfl⟩
  change I u ∈ D
  change ∃ A : Finset Modes, ∃ φ : Modes → 𝓢(Vel 3, ℂ),
    HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k u).toComplex φ ∧ ∀ n ∉ A, φ n = 0 at hu
  obtain ⟨A, φ, hφ, hA⟩ := hu
  exact ⟨A, φ, hasSchwartzTopCoeffs_inclusion hs hW hφ, hA⟩

end KineticTheory.Boltzmann.AMSY
