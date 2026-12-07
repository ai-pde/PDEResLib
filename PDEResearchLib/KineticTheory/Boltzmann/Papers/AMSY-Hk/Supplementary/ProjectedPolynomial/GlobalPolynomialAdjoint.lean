import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointData
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointTestSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalProjectedDamping
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedAdjointTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.VelocityDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointTestSpace

/-! # Separated tests of the extra linear terms of the polynomial equation -/

open MeasureTheory Set
open scoped NNReal SchwartzMap InnerProductSpace RealInnerProductSpace Interval
  PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)

set_option synthInstance.maxHeartbeats 150000 in
/-- The additional backward residual for (S1) in the physical velocity test.
It includes the restored Maxwellian slot and the bounded damping. -/
def polynomialAdjointCorrection (K : CollisionKernel 3) {k T : ℝ} {m₀ : ℝ≥0}
    (R : ℕ) (M : ℝ) (i : AdjointSeparatedTest T) (t : ℝ)
    (u : WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀)) : ℝ :=
  let w := derivativeWeight m₀ k none
  let a := realViscousJetToEnergyPhase m₀ k u
  let φ := weightedAdjointModeTest m₀ k i.mode i.velocity
  let f (x : Position) (v : Vel 3) := (velocityRepresentative (a x) v).re
  let cut := (weightedVelocityCutoff R w).compLpL 2 volume
  i.time t * (M * (phaseMomentCLM w i.mode φ (cut a)).re -
    (collisionMoment K i.mode φ f (fun _ => stdMaxwellian 3)).re)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- For each smooth separated test, the correction of (S1) admits a
square-integrable Riesz representative in the same trial space as §7. -/
theorem exists_polynomialAdjointCorrection_riesz {K : CollisionKernel 3}
    {s γ k T : ℝ} {m₀ : ℝ≥0} {B : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (R : ℕ) (M : ℝ) (i : AdjointSeparatedTest T) :
    let H := WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀)
    letI : InnerProductSpace ℝ H := WeightedJet.realSubmoduleInnerProductSpace 1 m₀ (k + 3 * m₀)
    ∃ A : ℝ → H, MemLp A 2 (volume.restrict (Ioo 0 T)) ∧ ∀ t u,
      ⟪A t, u⟫_ℝ = polynomialAdjointCorrection K R M i t u := by
  intro H
  letI : InnerProductSpace ℝ H := WeightedJet.realSubmoduleInnerProductSpace 1 m₀ (k + 3 * m₀)
  letI : CompleteSpace H := WeightedJet.realSubmoduleCompleteSpace 1 m₀ (k + 3 * m₀)
  let w := derivativeWeight m₀ k none
  let E := realViscousJetToEnergyPhase m₀ k
  let φ := weightedAdjointModeTest m₀ k i.mode i.velocity
  obtain ⟨Q, hQ⟩ := exists_continuous_Maxwellian_sourceMoment hK hk hs hγ hγ₁ hkin hw i.mode φ
  let D := ((phaseMomentCLM w i.mode φ).comp
    ((weightedVelocityCutoff R w).compLpL 2 volume)).restrictScalars ℝ
  let L : H →L[ℝ] ℝ := (Complex.reCLM.comp (M • D - Q)).comp E
  let a := (InnerProductSpace.toDual ℝ H).symm L
  have hη : MemLp i.time 2 (volume.restrict (Ioo 0 T)) := i.time.memLp 2 _
  let J : ℝ →L[ℝ] H := ContinuousLinearMap.toSpanSingleton ℝ a
  refine ⟨fun t => i.time t • a, J.comp_memLp' hη, fun t u => ?_⟩
  have ha (u : H) : ⟪a, u⟫_ℝ = L u := by
    rw [← InnerProductSpace.toDual_apply_apply]
    exact congrArg (fun F : StrongDual ℝ H => F u)
      ((InnerProductSpace.toDual ℝ H).apply_symm_apply L)
  change ⟪i.time t • a, u⟫_ℝ = _
  have hInner : ⟪i.time t • a, u⟫_ℝ = i.time t * ⟪a, u⟫_ℝ :=
    real_inner_smul_left a u (i.time t)
  rw [hInner, ha]
  have hL : L u = M * (D (E u)).re - (Q (E u)).re := by
    change ((M : ℂ) * D (E u) - Q (E u)).re = _
    rw [Complex.sub_re, Complex.re_ofReal_mul]
  rw [hL, (hQ (E u)).2]
  rfl

/-- Adjoint test images are closed under addition. -/
private theorem add_adjoint_test_images {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ν : Measure ℝ} {T : ℝ}
    {a b : AdjointSeparatedTest T → ℝ → H → ℝ}
    (ha : AdjointTestSpace.HasImage (μ := ν) a)
    (hb : AdjointTestSpace.HasImage (μ := ν) b) :
    AdjointTestSpace.HasImage (μ := ν) (fun i t u => a i t u + b i t u) := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  refine ⟨A + B, fun F => ?_⟩
  filter_upwards [hA F, hB F, Lp.coeFn_add (A F) (B F)] with t ht ht' he u
  change ⟪(A F + B F) t, u⟫_ℝ = _
  rw [he, Pi.add_apply, inner_add_left, ht, ht']
  simp only [mul_add, Finset.sum_add_distrib]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The augmented separated residual of (S1) has a real Riesz test image.
The additional external source belongs on the right-hand side. -/
theorem exists_polynomialAdjoint_image {K : CollisionKernel 3}
    {s γ k T κ lam : ℝ} {m₀ : ℝ≥0} {B : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (R : ℕ) (M : ℝ) {g : ℝ → WeightedJet 0 m₀ k}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    let H := WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀)
    letI : InnerProductSpace ℝ H := WeightedJet.realSubmoduleInnerProductSpace 1 m₀ (k + 3 * m₀)
    AdjointTestSpace.HasImage (T := T) (μ := volume.restrict (Ioo 0 T))
      (fun (i : AdjointSeparatedTest T) t (u : H) =>
        adjointGeneratorResidual (K := K) κ lam g i t u +
        polynomialAdjointCorrection K R M i t u) := by
  intro H
  letI : InnerProductSpace ℝ H := WeightedJet.realSubmoduleInnerProductSpace 1 m₀ (k + 3 * m₀)
  have hOrig := exists_adjoint_testSpace_image (κ := κ) (lam := lam)
    hK hk hs hγ hγ₁ hkin hw hg
  let ν := volume.restrict (Ioo 0 T)
  let b (i : AdjointSeparatedTest T) (t : ℝ) (u : H) :=
    polynomialAdjointCorrection K R M i t u
  have hR (i : AdjointSeparatedTest T) : ∃ x : ℝ → H, MemLp x 2 ν ∧ ∀ t u,
      ⟪x t, u⟫_ℝ = b i t u :=
    exists_polynomialAdjointCorrection_riesz hK hk hs hγ hγ₁ hkin hw R M i
  have hImage : AdjointTestSpace.HasImage (μ := ν) b :=
    exists_l2_linearCombination_real_representation hR
  exact add_adjoint_test_images hOrig hImage

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the diagonal estimate for (S1), the Maxwellian term of the unknown
uses part of the order-zero weighted dissipation already present in §6. -/
theorem polynomial_linearCollision_diagonal_le
    {K : CollisionKernel 3} {s γ k δ α β A D : ℝ} {m₀ : ℝ≥0} (hs₀ : 0 ≤ s)
    (hα : 0 ≤ α)
    (hC : CollisionEnergyDissipationBound K hs₀ γ k δ α β A m₀)
    (g h : WeightedJet 0 m₀ k) (G U : WeightedJet s m₀ (k + γ / 2))
    (hg : g.SameTopCoeffs G) (hh : h.SameTopCoeffs U)
    (hG : G.IsReal) (hU : U.IsReal) (hp : g.HasNonnegativeDensity)
    (hSmall : ‖g.val‖ ≤ δ)
    (A₀ : Finset Modes) (P : Modes → S) (hP : HasSchwartzTopCoeffs U P)
    (hP₀ : ∀ n ∉ A₀, P n = 0) :
    let I := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀ le_rfl
    (∑ n ∈ A₀, (collisionMoment K n (weightedAdjointModeTest m₀ k n (P n))
        h.perturbation (fun _ => stdMaxwellian 3)).re) ≤
        α / 2 * (I U).energy + α / 256 * (I U).energy + D * h.energy →
    let C₁ := ∑ n ∈ A₀, (collisionMoment K n (weightedAdjointModeTest m₀ k n (P n))
      g.density h.perturbation).re
    let C₂ := ∑ n ∈ A₀, (collisionMoment K n (weightedAdjointModeTest m₀ k n (P n))
      h.perturbation (fun _ => stdMaxwellian 3)).re
    C₁ + C₂ + α / 4 * (I U).energy + β * U.energy ≤
      (A * (1 + ‖g.val‖ + (1 + ‖G.val‖) ^ 2) + D) * h.energy := by
  intro I hSource C₁ C₂
  have hc := hC g h G U hg hh hG hU hp hSmall A₀ P hP hP₀
  have hNonneg : 0 ≤ (I U).energy := adjoint_energy_nonneg _
  change C₂ ≤ α / 2 * (I U).energy + α / 256 * (I U).energy + D * h.energy at hSource
  change C₁ + α * (I U).energy + β * U.energy ≤
    A * (1 + ‖g.val‖ + (1 + ‖G.val‖) ^ 2) * h.energy at hc
  rw [add_mul]
  nlinarith only [hc, hSource, mul_nonneg hα hNonneg]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the diagonal adjoint test, the cutoff term is nonnegative and
the restored Maxwellian term is the source moment of the test itself. -/
theorem polynomialAdjointCorrection_diagonal_ge
    {K : CollisionKernel 3} {s γ k T : ℝ} {m₀ : ℝ≥0} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    (R : ℕ) (M : ℝ) (hM : 0 ≤ M) (hk₀ : 0 ≤ k - 2 * m₀)
    (F : AdjointTestSpace T) (t : ℝ) :
    let z := F.realized 0 m₀ k t
    (-F.sourceMoment (K := K) z t) ≤
      ∑ i ∈ F.support, (2 * F i) *
        polynomialAdjointCorrection K R M i t (F.realizedViscous m₀ k t) := by
  intro z
  let u := F.realizedViscous m₀ k t
  let zC := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk₀ z)
  let w := derivativeWeight m₀ k none
  let r (i : AdjointSeparatedTest T) := weightedAdjointModeTest m₀ k i.mode i.velocity
  have hZ : realViscousJetToEnergyPhase m₀ k u = z.component none := by
    have he := F.inclusion_realized (m₀ := m₀) (k := k) (l := k + 3 * m₀)
      (by norm_num : (0 : ℝ) ≤ 1)
      (le_add_of_nonneg_right (show 0 ≤ 3 * (m₀ : ℝ) by positivity)) t
    exact congrArg (WeightedJet.component none) he
  have hC : (weightedVelocityCutoff R w).compLpL 2 volume (z.component none) =
      zC.component none :=
    (gaussianSpatialEmbedding_cutoff_component R hk₀ z none).symm
  have hAtom (i : AdjointSeparatedTest T) :
      polynomialAdjointCorrection K R M i t u =
        i.time t * (M * (zC.moment i.mode (r i)).re -
          (collisionMoment K i.mode (r i) z.perturbation (fun _ => stdMaxwellian 3)).re) := by
    unfold polynomialAdjointCorrection
    dsimp only
    rw [hZ, hC]
    rfl
  have hReal : zC.IsReal := gaussianEmbeddedCutoff_isReal R hk₀ (F.realized_isReal 0 m₀ k t)
  have hEq : (∑ i ∈ F.support, (2 * F i) * polynomialAdjointCorrection K R M i t u) =
      M * F.fieldMoment zC t - F.sourceMoment (K := K) z t := by
    rw [F.fieldMoment_eq_sum zC hReal t, F.sourceMoment_eq_sum hK hk hs hγ hγ₁ hkin hw,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hAtom i]
    dsimp only [r]
    ring
  let n (i : AdjointSeparatedTest T × Bool) := i.1.reflectedMode i.2
  let φ (i : AdjointSeparatedTest T × Bool) := i.1.reflectedVelocity i.2
  let D := F.indices.image n
  let P := adjointTimeCoeffs F.indices n F.scalarTime φ t
  have hP : ∀ j ∉ D, P j = 0 := adjointTimeCoeffs_eq_zero F.indices n F.scalarTime φ t
  have hInner := z.inner_energy_eq_sum_moment zC D P
    (phaseFourierCoeff_adjointTimeTestJet 0 m₀ k F.indices n F.scalarTime φ t) hP
  have hCut (a : SpatialDerivative) : 0 ≤ (⟪z.component a, zC.component a⟫_ℂ).re := by
    have h := gaussianSpatialEmbedding_cutoff_component R hk₀ z a
    change zC.component a = _ at h
    rw [h]
    exact inner_phaseVelocityCutoff_nonneg R _ _
  have hNonneg : 0 ≤ F.fieldMoment zC t := by
    have he := congrArg Complex.re hInner
    change _ = F.fieldMoment zC t at he
    rw [← he, Complex.add_re, Complex.re_sum]
    exact add_nonneg (hCut none) (Finset.sum_nonneg fun i _ => hCut (some (.inr i)))
  rw [hEq]
  linarith only [mul_nonneg hM hNonneg]


set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Differential estimate for the augmented adjoint of (S1). The
Maxwellian source uses the frozen coercivity before it is discarded. -/
theorem polynomialAdjoint_energy_derivative_le
    {K : CollisionKernel 3} {s γ k T κ lam δ α β A D : ℝ} {m₀ : ℝ≥0}
    (hs₀ : 0 ≤ s) (hκ : 0 ≤ κ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hC : CollisionEnergyDissipationBound K hs₀ γ k δ α β A m₀)
    (hLam : ∀ a : SpatialDerivative, 1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2 ≤ lam)
    (g : WeightedJet 0 m₀ k) (G : WeightedJet s m₀ (k + γ / 2))
    (hg : g.SameTopCoeffs G) (hG : G.IsReal) (hpos : g.HasNonnegativeDensity)
    (hgn : ‖g.val‖ ≤ δ) (F : AdjointTestSpace T) (t : ℝ) :
    let h := F.realized 0 m₀ k
    let U := F.realized s m₀ (k + γ / 2) t
    let I := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀ le_rfl
    F.sourceMoment (K := K) (h t) t ≤
        α / 2 * (I U).energy + α / 256 * (I U).energy + D * (h t).energy →
    let n (i : AdjointSeparatedTest T × Bool) := i.1.reflectedMode i.2
    let φ (i : AdjointSeparatedTest T × Bool) := i.1.reflectedVelocity i.2
    let P := adjointTimeCoeffs F.indices n F.scalarTime φ t
    let P' := adjointTimeCoeffs F.indices n (fun i r => deriv (F.scalarTime i) r) φ t
    (-deriv (fun r => (h r).energy) t) / 2 + (2 * κ) *
        (F.realized 1 m₀ (k + 3 * m₀) t).energy ≤
      (A * (1 + ‖g.val‖ + (1 + ‖G.val‖) ^ 2) + D) * (h t).energy +
        (adjointTimeResidualEnergy K κ lam g (h t) (F.indices.image n) P P' -
          F.sourceMoment (K := K) (h t) t) := by
  intro h U I hSrc n φ P P'
  let u := F.realized 1 m₀ (k + 3 * m₀) t
  let W := F.indices.image n
  let Ptime := fun i r => deriv (F.scalarTime i) r
  let Q₁ (j : Modes) := collisionMoment K j (weightedAdjointModeTest m₀ k j (P j))
    g.density (h t).perturbation
  let Q₂ (j : Modes) := collisionMoment K j (weightedAdjointModeTest m₀ k j (P j))
    (h t).perturbation (fun _ => stdMaxwellian 3)
  have hp := hasSchwartzTopCoeffs_adjointTimeTest s m₀ (k + γ / 2) F.indices n F.scalarTime φ t
  have hhp := hasSchwartzTopCoeffs_adjointTimeTest 0 m₀ k F.indices n F.scalarTime φ t
  have hh : (h t).SameTopCoeffs U := fun j => (hhp j).trans (hp j).symm
  have hP := adjointTimeCoeffs_eq_zero F.indices n F.scalarTime φ t
  have hP' := adjointTimeCoeffs_eq_zero F.indices n Ptime φ t
  have hSum : (∑ j ∈ W, (Q₂ j).re) = F.sourceMoment (K := K) (h t) t := by
    unfold AdjointTestSpace.sourceMoment
    exact (Complex.re_sum _ _).symm
  have hSrc' : (∑ j ∈ W, (Q₂ j).re) ≤
      α / 2 * (I U).energy + α / 256 * (I U).energy + D * (h t).energy :=
    hSum.trans_le hSrc
  have hc := polynomial_linearCollision_diagonal_le hs₀ hα hC g (h t) G U hg hh hG
    (F.realized_isReal s m₀ (k + γ / 2) t) hpos hgn W P hp hP hSrc'
  have hQ : (∑ j ∈ W, (Q₁ j + Q₂ j).re) ≤
      (A * (1 + ‖g.val‖ + (1 + ‖G.val‖) ^ 2) + D) * (h t).energy := by
    simp only [Complex.add_re, Finset.sum_add_distrib]
    have hn : 0 ≤ α / 4 * (I U).energy + β * U.energy :=
      add_nonneg (mul_nonneg (div_nonneg hα (by norm_num)) (adjoint_energy_nonneg (I U)))
        (mul_nonneg hβ (adjoint_energy_nonneg U))
    have hc' : (∑ j ∈ W, (Q₁ j).re) + (∑ j ∈ W, (Q₂ j).re) +
        α / 4 * (I U).energy + β * U.energy ≤ _ := hc
    rw [add_assoc] at hc'
    exact (le_add_of_nonneg_right hn).trans hc'
  have hd (i : AdjointSeparatedTest T × Bool) (_ : i ∈ F.indices) :
      HasDerivAt (F.scalarTime i) (Ptime i t) t :=
    ((F.scalarTime_contDiff i).differentiable (by norm_num) t).hasDerivAt
  have hder := hasDerivAt_component_adjointTimeTestJet (s := 0) (k := k) (m₀ := m₀)
    F.indices n F.scalarTime (fun i => Ptime i t) φ hd
  have hb := adjoint_energy_derivative_le hκ h
    (adjointTimeTestJet 0 m₀ k F.indices n Ptime φ t) u W P P'
    (phaseFourierCoeff_adjointTimeTestJet 0 m₀ k F.indices n F.scalarTime φ t)
    (phaseFourierCoeff_adjointTimeTestJet 0 m₀ k F.indices n Ptime φ t)
    (phaseFourierCoeff_adjointTimeTestJet 1 m₀ (k + 3 * m₀) F.indices n F.scalarTime φ t)
    hP hP' (hder none) (fun i => hder (some (.inr i))) hLam (fun j => Q₁ j + Q₂ j) hQ
  refine hb.trans_eq ?_
  rw [← hSum]
  unfold adjointTimeResidualEnergy
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.add_re, Q₁]
  ring


set_option synthInstance.maxHeartbeats 150000 in
/-- The inner product space structure over `ℝ` on `WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀)`.
-/
local instance (m₀ : ℝ≥0) (k : ℝ) :
    InnerProductSpace ℝ (WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀)) :=
  WeightedJet.realSubmoduleInnerProductSpace 1 m₀ (k + 3 * m₀)

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The time derivative of the polynomial adjoint energy is bounded by a multiple of the energy
and the viscous residual pairing. -/
private theorem polynomialAdjoint_derivative_le_inner
    {K : CollisionKernel 3} {s γ k T κ lam δ α β A D : ℝ} {m₀ B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (hk₀ : 0 ≤ k - 2 * m₀) (hκ : 0 ≤ κ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcoll : CollisionEnergyDissipationBound K hs₀.le γ k δ α β A m₀)
    (hLam : ∀ a : SpatialDerivative, 1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2 ≤ lam)
    (g : ℝ → WeightedJet 0 m₀ k) (G : WeightedJet s m₀ (k + γ / 2))
    (R : ℕ) (M : ℝ) (hM : 0 ≤ M) (F : AdjointTestSpace T)
    (t : ℝ) (Z : WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀))
    (he : (g t).SameTopCoeffs G) (hre : G.IsReal) (hp : (g t).HasNonnegativeDensity)
    (hn : ‖(g t).val‖ ≤ δ)
    (hLt : ⟪Z, F.realizedViscous m₀ k t⟫_ℝ = ∑ i ∈ F.support, (2 * F i) *
      (adjointGeneratorResidual (K := K) κ lam g i t (F.realizedViscous m₀ k t) +
        polynomialAdjointCorrection K R M i t (F.realizedViscous m₀ k t))) :
    let h := F.realized 0 m₀ k
    let u := F.realized 1 m₀ (k + 3 * m₀)
    let I := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀.le le_rfl
    let U := F.realized s m₀ (k + γ / 2)
    F.sourceMoment (K := K) (h t) t ≤
      α / 2 * (I (U t)).energy + α / 256 * (I (U t)).energy + D * (h t).energy →
    (-deriv (fun τ => (h τ).energy) t) + (4 * κ) * (u t).energy ≤
      ((2 * A) * (1 + ‖(g t).val‖ + (1 + ‖G.val‖) ^ 2) + 2 * D) * (h t).energy +
        2 * ⟪Z, F.realizedViscous m₀ k t⟫_ℝ := by
  intro h u I U hSrc
  have hb := polynomialAdjoint_energy_derivative_le hs₀.le hκ hα hβ hcoll hLam
    (g t) G he hre hp hn F t hSrc
  have hc := polynomialAdjointCorrection_diagonal_ge hK hk hs hγ.le hγ₁ hkin hw R M hM hk₀ F t
  have hr := F.adjointResidualEnergy_eq_generatorSum (κ := κ) (lam := lam)
    hK hk hs hγ.le hγ₁ hkin hw g t
  simp only [mul_add, Finset.sum_add_distrib] at hLt
  dsimp only at hb hc hr
  rw [hr] at hb
  linarith only [hb, hc, hLt]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The backward Hilbert estimate for (S1) on the finite smooth time tests,
including the restored Maxwellian slot and the bounded velocity damping. -/
theorem polynomialAdjoint_energy_le_residual
    {K : CollisionKernel 3} {s γ k T κ lam δ α β A D C : ℝ} {m₀ B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (hk₀ : 0 ≤ k - 2 * m₀) (hT : 0 ≤ T) (hκ : 0 < κ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : 0 ≤ A) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hcoll : CollisionEnergyDissipationBound K hs₀.le γ k δ α β A m₀)
    (hLam : ∀ a : SpatialDerivative, 1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2 ≤ lam)
    (g : ℝ → WeightedJet 0 m₀ k) (G : ℝ → WeightedJet s m₀ (k + γ / 2))
    (hgp : MemLp g 2 (volume.restrict (Ioo 0 T))) (hGp : MemLp G 2 (volume.restrict (Ioo 0 T)))
    (hg : ∀ᵐ t ∂volume.restrict (Icc 0 T), (g t).SameTopCoeffs (G t) ∧
      (G t).IsReal ∧ (g t).HasNonnegativeDensity ∧ ‖(g t).val‖ ≤ δ)
    (R : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (F : AdjointTestSpace T) (Z : ℝ → WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀))
    (hZ : MemLp Z 2 (volume.restrict (Ioo 0 T)))
    (hNorm : ∀ u : WeightedJet 1 m₀ (k + 3 * m₀), ‖u‖ ^ 2 ≤ C * u.energy)
    (hL : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ⟪Z t, F.realizedViscous m₀ k t⟫_ℝ = ∑ i ∈ F.support, (2 * F i) *
        (adjointGeneratorResidual (K := K) κ lam g i t (F.realizedViscous m₀ k t) +
          polynomialAdjointCorrection K R M i t (F.realizedViscous m₀ k t))) :
    let h := F.realized 0 m₀ k
    let u := F.realized 1 m₀ (k + 3 * m₀)
    let I := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀.le le_rfl
    let U := F.realized s m₀ (k + γ / 2)
    (∀ t, F.sourceMoment (K := K) (h t) t ≤
      α / 2 * (I (U t)).energy + α / 256 * (I (U t)).energy + D * (h t).energy) →
    let a (t : ℝ) := (2 * A) * (1 + ‖(g t).val‖ + (1 + ‖(G t).val‖) ^ 2) + 2 * D
    let b := ((2 * Real.exp (∫ τ in 0..T, a τ)) ^ 2 / (8 * κ)) * C *
      (eLpNorm Z 2 (volume.restrict (Ioo 0 T))).toReal ^ 2
    (h 0).energy ≤ b ∧ κ * (∫ t in 0..T, (u t).energy) ≤ b := by
  intro h u I U hSrc a b
  let n (i : AdjointSeparatedTest T × Bool) := i.1.reflectedMode i.2
  let φ (i : AdjointSeparatedTest T × Bool) := i.1.reflectedVelocity i.2
  let v := F.realizedViscous m₀ k
  have hη (i : AdjointSeparatedTest T × Bool) (_ : i ∈ F.indices) :
      ContDiff ℝ 1 (F.scalarTime i) := F.scalarTime_contDiff i
  have hE := (contDiff_adjointTime_energy (s := 0) (k := k) (m₀ := m₀)
    F.indices n F.scalarTime φ hη).absolutelyContinuousOnInterval 0 T
  have hET : (h T).energy = 0 := adjointTime_energy_zero_of_coefficients
    F.indices n F.scalarTime φ (fun i _ => F.scalarTime_terminal i)
  have hU : ContinuousOn (fun t => (u t).energy) (Icc 0 T) :=
    (contDiff_adjointTime_energy (s := 1) (k := k + 3 * m₀) (m₀ := m₀)
      F.indices n F.scalarTime φ hη).continuous.continuousOn
  have hdiff : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      -deriv (fun τ => (h τ).energy) t + (4 * κ) * (u t).energy ≤
        a t * (h t).energy + 2 * ⟪Z t, v t⟫_ℝ := by
    filter_upwards [hg, hL] with t ⟨he, hre, hp, hn⟩ hLt
    exact polynomialAdjoint_derivative_le_inner hK hk hs₀ hs hγ hγ₁ hkin hw hk₀ hκ.le
      hα hβ hcoll hLam g (G t) R M hM F t (Z t) he hre hp hn hLt (hSrc t)
  have ha : IntervalIntegrable a volume 0 T :=
    (intervalIntegrable_adjoint_loss (A := A) hT hgp hGp).add intervalIntegrable_const
  have ha₀ (t : ℝ) : 0 ≤ a t := by
    have hq : 0 ≤ 1 + ‖(g t).val‖ + (1 + ‖(G t).val‖) ^ 2 :=
      add_nonneg (add_nonneg zero_le_one (norm_nonneg _)) (sq_nonneg _)
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) hq)
      (mul_nonneg (by norm_num) hD)
  have hv (t : ℝ) : ‖v t‖ ^ 2 ≤ C * (u t).energy := hNorm (u t)
  have hbound := backward_viscous_energy_le_hilbert
    (E := fun t => (h t).energy) (r := a) (D := fun t => (u t).energy) (u := v) (A := Z)
    hT (mul_pos (by norm_num : (0 : ℝ) < 4) hκ) hC hZ hE hET ha hU
    (fun t _ => adjoint_energy_nonneg (h t)) (fun t _ => ha₀ t)
    (fun t _ => adjoint_energy_nonneg (u t)) (fun t _ => hv t) hdiff 0 ⟨le_rfl, hT⟩
  have hb : (h 0).energy + 2 * κ * (∫ t in 0..T, (u t).energy) ≤ b := by
    simpa only [b, show 4 * κ / 2 = 2 * κ by ring, show 2 * (4 * κ) = 8 * κ by ring] using hbound
  have hD₀ : 0 ≤ ∫ t in 0..T, (u t).energy :=
    intervalIntegral.integral_nonneg hT fun t _ => adjoint_energy_nonneg (u t)
  have hc := mul_nonneg hκ.le hD₀
  have he := adjoint_energy_nonneg (h 0)
  constructor <;> linarith only [hb, hc, he]


set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The augmented adjoint estimate in a finite set of spatial Fourier modes.
The coefficient in the Maxwellian estimate comes from Proposition 3.3. -/
theorem exists_projected_polynomialAdjoint_estimate
    {K : CollisionKernel 3} {s γ k T κ lam δ α β A : ℝ} {m₀ B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hfwd : NonCutoff.IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (hweight : (24 : ℝ) ≤ k - 2 * m₀ - (3 + γ) / 2)
    (hT : 0 ≤ T) (hκ : 0 < κ) (hα : 0 < α) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (hαeq : α = angularCosineLoss K 2 / 32)
    (hcoll : CollisionEnergyDissipationBound K hs₀.le γ k δ α β A m₀)
    (hLam : ∀ a : SpatialDerivative, 1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2 ≤ lam)
    (g : ℝ → WeightedJet 0 m₀ k) (G : ℝ → WeightedJet s m₀ (k + γ / 2))
    (hgp : MemLp g 2 (volume.restrict (Ioo 0 T))) (hGp : MemLp G 2 (volume.restrict (Ioo 0 T)))
    (hg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (g t).SameTopCoeffs (G t) ∧
      (G t).IsReal ∧ (g t).HasNonnegativeDensity ∧ ‖(g t).val‖ ≤ δ)
    (R : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (N : Finset Modes) (hN : ∀ n ∈ N, -n ∈ N) :
    ProjectedAdjointEstimate (ν := volume.restrict (Ioo 0 T)) κ N
      (realFiniteFourierSpace 1 m₀ (k + 3 * m₀) N)
      (fun (i : AdjointSeparatedTest T) t (u : WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀)) =>
        adjointGeneratorResidual (K := K) κ lam g i t u + polynomialAdjointCorrection K R M i t u)
      (fun F => (F.realized 0 m₀ k 0).energy)
      (fun F => ∫ t in 0..T, (F.realized 1 m₀ (k + 3 * m₀) t).energy) := by
  have hr : 9 / 2 < derivativeWeight m₀ k none := by
    linarith [commonWeight_le m₀ k none, le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hk₀ : 0 ≤ k - 2 * (m₀ : ℝ) := by
    linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  obtain ⟨D, hD, hSrc⟩ := exists_forward_source_modes_le
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw hweight hα hαeq
  obtain ⟨L, hL⟩ := exists_polynomialAdjoint_image (κ := κ) (lam := lam)
    hK hk hs hγ.le hγ₁ hkin hr R M hgp
  obtain ⟨C, hC, hNorm⟩ :=
    exists_norm_sq_le_energy (s := 1) (k := k + 3 * m₀) (m₀ := m₀)
  let a (t : ℝ) := (2 * A) * (1 + ‖(g t).val‖ + (1 + ‖(G t).val‖) ^ 2) + 2 * D
  let C₀ := ((2 * Real.exp (∫ τ in 0..T, a τ)) ^ 2 / (8 * κ)) * C
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; exact mul_nonneg (by positivity) (by linarith)
  let U₀ := realFiniteFourierSpace 1 m₀ (k + 3 * m₀) N
  letI : CompleteSpace U₀ := realFiniteFourierSpace_complete 1 m₀ (k + 3 * m₀) N
  let v (F : AdjointTestSpace T) := F.realizedViscous m₀ k
  have hv : ∀ F ∈ adjointTestSubmodule T N, ∀ᵐ t ∂volume.restrict (Ioo 0 T), v F t ∈ U₀ :=
    fun F hF => ae_of_all _ fun t =>
      F.realizedViscous_mem_realFiniteFourierSpace hN ((mem_adjointTestSubmodule F).1 hF) t
  refine projectedAdjointEstimate_of_diagonal U₀ hC₀ v hv ?_ hL
  intro F Z hZ
  refine polynomialAdjoint_energy_le_residual hK hk hs₀ hs hγ hγ₁ hkin hr hk₀ hT hκ
    hα.le hβ hA hD (by linarith : 0 ≤ C) hcoll hLam g G hgp hGp
    (ae_Icc_of_projectedAdjoint_Ioo hg) R M hM F Z (Lp.memLp Z)
    (fun u => (hNorm u).2) (ae_Icc_of_projectedAdjoint_Ioo hZ) ?_
  intro t
  let n (i : AdjointSeparatedTest T × Bool) := i.1.reflectedMode i.2
  let φ (i : AdjointSeparatedTest T × Bool) := i.1.reflectedVelocity i.2
  let U := F.realized s m₀ (k + γ / 2) t
  have he : (F.realized 0 m₀ k t).SameTopCoeffs U := by
    intro j
    exact (hasSchwartzTopCoeffs_adjointTimeTest 0 m₀ k F.indices n F.scalarTime φ t j).trans
      (hasSchwartzTopCoeffs_adjointTimeTest s m₀ (k + γ / 2)
        F.indices n F.scalarTime φ t j).symm
  rw [AdjointTestSpace.sourceMoment]
  exact hSrc (F.realized 0 m₀ k t) U U he (F.realized_isReal s m₀ (k + γ / 2) t)
    (F.indices.image n) (adjointTimeCoeffs F.indices n F.scalarTime φ t)
    (hasSchwartzTopCoeffs_adjointTimeTest s m₀ (k + γ / 2) F.indices n F.scalarTime φ t)

end KineticTheory.Boltzmann.AMSY
