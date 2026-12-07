import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointFiniteSupport
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointTestSpace

/-! # The separated adjoint test core in a finite spatial Fourier range -/

open MeasureTheory PDEResLib Set
open scoped ENNReal NNReal SchwartzMap Interval InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)

/-- Assume `∀ n ∈ A, -n ∈ A`, `∀ i ∈ F.support, i.mode ∈ A`, and `i ∈ F.indices`. Then
`i.1.reflectedMode i.2` belongs to `A`. -/
private theorem AdjointTestSpace.reflectedMode_mem {T : ℝ} (F : AdjointTestSpace T)
    {A : Finset Λ} (hA : ∀ n ∈ A, -n ∈ A)
    (hF : ∀ i ∈ F.support, i.mode ∈ A) {i : AdjointSeparatedTest T × Bool}
    (hi : i ∈ F.indices) : i.1.reflectedMode i.2 ∈ A := by
  have h := hF i.1 (Finset.mem_product.mp hi).1
  cases i.2
  · exact h
  · exact hA _ h

set_option synthInstance.maxHeartbeats 150000 in
/-- A test with modes in the Galerkin range stays in that range after
taking its real combination. -/
theorem AdjointTestSpace.realizedViscous_mem_realFiniteFourierSpace {T k : ℝ} {m₀ : ℝ≥0}
    (F : AdjointTestSpace T) {A : Finset Λ} (hA : ∀ n ∈ A, -n ∈ A)
    (hF : ∀ i ∈ F.support, i.mode ∈ A) (t : ℝ) :
    F.realizedViscous m₀ k t ∈ realFiniteFourierSpace 1 m₀ (k + 3 * m₀) A := by
  apply (mem_realFiniteFourierSpace_iff (F.realizedViscous m₀ k t)).2
  intro j hj
  change phaseFourierCoeff 1 (derivativeWeight m₀ (k + 3 * m₀) none) j
    ((F.realized 1 m₀ (k + 3 * m₀) t).component none) = 0
  unfold AdjointTestSpace.realized
  rw [phaseFourierCoeff_adjointTimeTestJet]
  have hEmpty : (F.indices.filter fun i => i.1.reflectedMode i.2 = j) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi', he⟩ := Finset.mem_filter.mp hi
    exact hj (he ▸ F.reflectedMode_mem hA hF hi')
  rw [hEmpty, Finset.sum_empty]
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [WeightedBesselPotentialSpace.toDistribution_ofSchwartz, map_zero,
    WeightedBesselPotentialSpace.toDistribution_zero]

/-- The linear subspace of separated tests with active Galerkin modes. -/
def adjointTestSubmodule (T : ℝ) (A : Finset Λ) : Submodule ℝ (AdjointTestSpace T) :=
  Finsupp.supported ℝ ℝ {i | i.mode ∈ A}

/-- `F` belongs to `adjointTestSubmodule T A` if and only if for every `i ∈ F.support`, `i.mode`
belongs to `A`. -/
theorem mem_adjointTestSubmodule {T : ℝ} {A : Finset Λ} (F : AdjointTestSpace T) :
    F ∈ adjointTestSubmodule T A ↔ ∀ i ∈ F.support, i.mode ∈ A :=
  Finsupp.mem_supported ℝ F

/-- Orthogonal projection of the adjoint image preserves its representation
when the viscous argument has active Galerkin modes. -/
theorem AdjointTestSpace.Represents.starProjection {T : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ν : Measure ℝ}
    (S : Submodule ℝ H) [S.HasOrthogonalProjection] {L : AdjointTestSpace T →ₗ[ℝ] Lp H 2 ν}
    {a : AdjointSeparatedTest T → ℝ → H → ℝ} (hL : AdjointTestSpace.Represents L a)
    (F : AdjointTestSpace T) :
    ∀ᵐ t ∂ν, ∀ u ∈ S, ⟪(S.starProjection.compLpL 2 ν (L F)) t, u⟫_ℝ =
      ∑ i ∈ F.support, (2 * F i) * a i t u := by
  filter_upwards [S.starProjection.coeFn_compLpL (L F), hL F] with t ht hf u hu
  rw [ht, S.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.mpr hu]
  exact hf u

end KineticTheory.Boltzmann.AMSY

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- The projected adjoint image and its two energy bounds. -/
def ProjectedAdjointEstimate {T : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ν : Measure ℝ}
    (κ : ℝ) (A : Finset (Fin 3 → ℤ)) (U : Submodule ℝ H)
    (a : AdjointSeparatedTest T → ℝ → H → ℝ) (E₀ E₁ : AdjointTestSpace T → ℝ) : Prop :=
  ∃ (L : adjointTestSubmodule T A →ₗ[ℝ] Lp H 2 ν) (C : ℝ), 0 ≤ C ∧
    (∀ F : adjointTestSubmodule T A, ∀ᵐ t ∂ν,
      L F t ∈ U ∧ ∀ u ∈ U, ⟪L F t, u⟫_ℝ = ∑ i ∈ F.val.support, (2 * F.val i) * a i t u) ∧
    ∀ F : adjointTestSubmodule T A, E₀ F.val ≤ C * ‖L F‖ ^ 2 ∧ κ * E₁ F.val ≤ C * ‖L F‖ ^ 2

/-- The diagonal energy estimate yields the projected adjoint estimate for the time-dependent
residual. -/
theorem projectedAdjointEstimate_of_diagonal {T : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ν : Measure ℝ}
    {κ : ℝ} {A : Finset (Fin 3 → ℤ)} (U : Submodule ℝ H) [U.HasOrthogonalProjection]
    {a : AdjointSeparatedTest T → ℝ → H → ℝ} {E₀ E₁ : AdjointTestSpace T → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (v : AdjointTestSpace T → ℝ → H)
    (hv : ∀ F ∈ adjointTestSubmodule T A, ∀ᵐ t ∂ν, v F t ∈ U)
    (hE : ∀ (F : AdjointTestSpace T) (R : Lp H 2 ν),
      (∀ᵐ t ∂ν, ⟪R t, v F t⟫_ℝ = ∑ i ∈ F.support, (2 * F i) * a i t (v F t)) →
      E₀ F ≤ C * ‖R‖ ^ 2 ∧ κ * E₁ F ≤ C * ‖R‖ ^ 2)
    {L : AdjointTestSpace T →ₗ[ℝ] Lp H 2 ν} (hL : AdjointTestSpace.Represents L a) :
    ProjectedAdjointEstimate (ν := ν) κ A U a E₀ E₁ := by
  let P := U.starProjection.compLpL 2 ν
  let B := (P.toLinearMap.comp L).comp (adjointTestSubmodule T A).subtype
  have hB (F : adjointTestSubmodule T A) :
      ∀ᵐ t ∂ν, B F t ∈ U ∧ ∀ u ∈ U,
        ⟪B F t, u⟫_ℝ = ∑ i ∈ F.val.support, (2 * F.val i) * a i t u := by
    filter_upwards [U.starProjection.coeFn_compLpL (L F.val),
      hL.starProjection U F.val] with t ht hR
    refine ⟨?_, hR⟩
    change P (L F.val) t ∈ U
    rw [ht]
    exact U.starProjection_apply_mem _
  exact ⟨B, C, hC, hB, fun F =>
    hE F.val (B F) (by
      filter_upwards [hB F, hv F.val F.property] with t ht hvt
      exact ht.2 (v F.val t) hvt)⟩

/-- If `∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), p t`, then for almost every `t` with respect to
`volume.restrict (Icc (0 : ℝ) T)`, `p t`. -/
theorem ae_Icc_of_projectedAdjoint_Ioo {T : ℝ} {p : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), p t) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), p t := by
  rwa [← restrict_Ioo_eq_restrict_Icc]

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Estimate (7.9) for the adjoint of the spatially projected equation. -/
theorem exists_projected_adjoint_estimate {K : CollisionKernel 3}
    {s γ k T κ lam δ A₀ : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (hcoll : AdjointCollisionEnergyBound K s γ k δ A₀ m₀) (hA₀ : 0 ≤ A₀)
    (hT : 0 ≤ T) (hκ : 0 < κ)
    (hLam : ∀ a : SpatialDerivative, 1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2 ≤ lam)
    (g : ℝ → WeightedJet 0 m₀ k) (G : ℝ → WeightedJet s m₀ (k + γ / 2))
    (hgp : MemLp g 2 (volume.restrict (Ioo 0 T))) (hGp : MemLp G 2 (volume.restrict (Ioo 0 T)))
    (hg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (g t).SameTopCoeffs (G t) ∧
      (G t).IsReal ∧ (g t).HasNonnegativeDensity ∧ ‖(g t).val‖ ≤ δ)
    (A : Finset (Fin 3 → ℤ)) (hA : ∀ n ∈ A, -n ∈ A) :
    @ProjectedAdjointEstimate T (WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀))
      (WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀)).normedAddCommGroup
      (WeightedJet.realSubmoduleInnerProductSpace 1 m₀ (k + 3 * m₀))
      (volume.restrict (Ioo 0 T)) κ A (realFiniteFourierSpace 1 m₀ (k + 3 * m₀) A)
      (adjointGeneratorResidual (K := K) (T := T) κ lam g)
      (fun F => (F.realized 0 m₀ k 0).energy)
      (fun F => ∫ τ in 0..T, (F.realized 1 m₀ (k + 3 * m₀) τ).energy) := by
  let R := WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀)
  letI : InnerProductSpace ℝ R := WeightedJet.realSubmoduleInnerProductSpace 1 m₀ (k + 3 * m₀)
  let S : Submodule ℝ R := realFiniteFourierSpace 1 m₀ (k + 3 * m₀) A
  letI : CompleteSpace S := realFiniteFourierSpace_complete 1 m₀ (k + 3 * m₀) A
  let v (F : AdjointTestSpace T) := F.realizedViscous m₀ k
  have hImage := exists_adjoint_testSpace_image (κ := κ) (lam := lam) hK hk hs hγ hγ₁ hkin hw hgp
  rcases hImage with ⟨L, hL⟩
  obtain ⟨C, hC, hnorm⟩ :=
    exists_norm_sq_le_energy (s := 1) (k := k + 3 * m₀) (m₀ := m₀)
  let q (t : ℝ) := (2 * A₀) * (1 + ‖(g t).val‖ + (1 + ‖(G t).val‖) ^ 2)
  let M := ((2 * Real.exp (∫ τ in 0..T, q τ)) ^ 2 / (8 * κ)) * C
  have hM : 0 ≤ M := by unfold M; exact mul_nonneg (by positivity) (by linarith)
  have hp : ∀ F ∈ adjointTestSubmodule T A, ∀ᵐ t ∂volume.restrict (Ioo 0 T), v F t ∈ S :=
    fun F hF => ae_of_all _ fun t => F.realizedViscous_mem_realFiniteFourierSpace hA
      ((mem_adjointTestSubmodule F).1 hF) t
  refine @projectedAdjointEstimate_of_diagonal T R R.normedAddCommGroup
    (WeightedJet.realSubmoduleInnerProductSpace 1 m₀ (k + 3 * m₀))
    (volume.restrict (Ioo 0 T)) κ A S
    (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ R inferInstance
      R.normedAddCommGroup (WeightedJet.realSubmoduleInnerProductSpace 1 m₀ (k + 3 * m₀))
      S (realFiniteFourierSpace_complete 1 m₀ (k + 3 * m₀) A)) _ _ _ M hM v hp ?_ L hL
  intro F Z hZ
  exact F.energy_le_residual hK hk hs hγ hγ₁ hkin hw hcoll hA₀ hT hκ
    (by linarith : 0 ≤ C) hLam g G hgp hGp (ae_Icc_of_projectedAdjoint_Ioo hg)
    (fun f => (hnorm f).2) Z (Lp.memLp Z) (ae_Icc_of_projectedAdjoint_Ioo hZ)

end KineticTheory.Boltzmann.AMSY
