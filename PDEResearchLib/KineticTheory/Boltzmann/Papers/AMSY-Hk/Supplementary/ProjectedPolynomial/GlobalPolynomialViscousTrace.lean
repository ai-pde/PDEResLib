import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialDerivative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialSeparatedTrace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.VelocityDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.WeakTimeEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointTestSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.ViscousExistence

/-! # Moment identities for the Gelfand trace of the polynomial approximation -/

open Filter MeasureTheory Set PDEResLib
open scoped NNReal ENNReal SchwartzMap InnerProductSpace RealInnerProductSpace
  PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal ProjectedSpace

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- The real trial space supported on the chosen finite Fourier set `realFiniteFourierSpace 1 m (k
+ 3 * m) A`. -/
local notation "Trial[" m "," k "," A "]" => realFiniteFourierSpace 1 m (k + 3 * m) A

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A real projected Schwartz test represents the (6.3) pivot through
the same finite sum of physical moments as the polynomial equation. -/
theorem projectedPolynomialPivot_eq_moments {k : ℝ} {m₀ : ℝ≥0}
    (A : Finset Modes) (v : Trial[m₀, k, A]) (ψ : Modes → S)
    (hψ : HasSchwartzTopCoeffs v.val.val ψ) (hψ₀ : ∀ n ∉ A, ψ n = 0)
    (z : WeightedJet 0 m₀ k) :
    ⟪projectedEnergyInjection m₀ k A v, weightedEnergyToRange 0 m₀ k z⟫_ℝ =
      ∑ n ∈ A, (z.moment n (weightedAdjointModeTest m₀ k n (ψ n))).re := by
  let f := projectedPolynomialInput m₀ k A v
  have hf : HasSchwartzTopCoeffs f ψ :=
    hasSchwartzTopCoeffs_inclusion (by norm_num) (le_add_of_nonneg_right (by positivity)) hψ
  change ⟪weightedEnergyToRange 0 m₀ k f, weightedEnergyToRange 0 m₀ k z⟫_ℝ = _
  exact weightedEnergyToRange_inner_eq_moments A f z ψ hf hψ₀

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Testing the polynomial viscous correction against a Schwartz time factor gives an integrable
function. -/
private theorem integrable_polynomialViscousCorrection_test {K : CollisionKernel 3}
    {s γ k T M : ℝ} {m₀ B : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (R : ℕ) (f : ℝ → WeightedJet 0 m₀ k) (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (n : Modes) (φ : S) (η : 𝓢(ℝ, ℝ)) :
    IntegrableOn (fun t => η t * polynomialViscousCorrection K R M (f t) n φ) (Ioo 0 T) := by
  let ν := volume.restrict (Ioo 0 T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let w := derivativeWeight m₀ k none
  obtain ⟨L, hL⟩ := exists_continuous_Maxwellian_sourceMoment hK hk hs hγ hγ₁ hkin hw n φ
  let B := (((phaseMomentCLM w n φ).comp
    ((weightedVelocityCutoff R w).compLpL 2 volume)).restrictScalars ℝ)
  let Q := Complex.reCLM.comp (M • B - L)
  have hi : Integrable (fun t => Q ((f t).component none)) ν :=
    Q.integrable_comp ((WeightedJet.memLp_top_component hf).integrable (by norm_num))
  have hQ (t : ℝ) : Q ((f t).component none) = polynomialViscousCorrection K R M (f t) n φ := by
    simp only [Q, B, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
      ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, Complex.sub_re,
      Complex.real_smul, Complex.re_ofReal_mul]
    rw [(hL ((f t).component none)).2]
    rfl
  have ht : Integrable (fun t => polynomialViscousCorrection K R M (f t) n φ) ν :=
    hi.congr (ae_of_all _ hQ)
  exact ht.bdd_mul η.continuous.aestronglyMeasurable
    (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A projected polynomial trial input has real velocity distributions. -/
private theorem projectedPolynomialInput_isReal {k : ℝ} {m₀ : ℝ≥0}
    (A : Finset Modes) (u : Trial[m₀, k, A]) :
    (projectedPolynomialInput m₀ k A u).IsReal := by
  let z := projectedPolynomialInput m₀ k A u
  have hz : z.SameTopCoeffs u.val.val := fun n =>
    WeightedJet.toDistribution_coeff_inclusion (by norm_num)
      (le_add_of_nonneg_right (by positivity)) u.val.val none n
  have h := u.val.property
  intro a
  filter_upwards [hz.ae_component_toDistribution_eq a, h a] with x hx hr
  exact hx.symm ▸ hr

set_option maxHeartbeats 475000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The polynomial viscous residual with its correction is integrable on the open time interval.
-/
private theorem integrable_polynomialViscousResidual {K : CollisionKernel 3}
    {s γ k T κ lam M : ℝ} {m₀ B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (R : ℕ) (n : Modes)
    (g f : ℝ → WeightedJet 0 m₀ k) (φ : S) (η : 𝓢(ℝ, ℝ))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun t =>
      separatedAdjointResidual K κ lam (g t) (f t) n φ (η t) (deriv η t) +
        η t * polynomialViscousCorrection K R M (f t) n φ) (Ioo 0 T) :=
  (integrable_separatedAdjointResidual (κ := κ) (lam := lam)
    hK hk hs hγ hγ₁ hkin hw g f n φ η hg hf).1.add
    (integrable_polynomialViscousCorrection_test (M := M) hK hk hs hγ hγ₁ hkin hw R f hf n φ η)

set_option maxHeartbeats 675000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Testing the projected polynomial viscous equation with time-dependent Fourier coefficients
gives the differentiated moment and source identity. -/
private theorem projectedPolynomial_viscous_derivative_test {K : CollisionKernel 3}
    {s γ k κ lam M : ℝ} {m₀ B : ℝ≥0} {ν : Measure ℝ}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < k - 2 * (m₀ : ℝ)) (A : Finset Modes)
    (hA : ∀ n ∈ A, -n ∈ A) (hA₀ : 0 ∈ A)
    (hr : 1 ≤ 2 * (3 * (m₀ : ℝ))) (Q : ProjectedVelocityCollision K m₀ k)
    (R : ℕ) (hk₀ : 0 ≤ k - 2 * m₀)
    (g : ℝ → WeightedJet 0 m₀ k) (u : ℝ → Trial[m₀, k, A])
    (F : ℝ → Modes → S → ℂ) (source : ℝ → StrongDual ℝ Trial[m₀, k, A])
    (v : Trial[m₀, k, A]) (ψ : Modes → S) (hψ : HasSchwartzTopCoeffs v.val.val ψ)
    (hψ₀ : ∀ n ∉ A, ψ n = 0)
    (hgR : ∀ᵐ t ∂ν, (g t).IsReal)
    (hSource : ∀ᵐ t ∂ν, source t v =
      ∑ n ∈ A, (F t n (weightedAdjointModeTest m₀ k n (ψ n))).re) :
    let f (t : ℝ) := projectedPolynomialInput m₀ k A (u t)
    let W (t : ℝ) := projectedPolynomialRHS A hr κ lam M Q
      (projectedVelocityDamping A R hk₀) (g t) (u t) (source t)
    let χ (n : Modes) := weightedAdjointModeTest m₀ k n (ψ n)
    ∀ᵐ t ∂ν, W t v =
      (∑ n ∈ A, ((frozenSpatialResidual K κ lam (g t) (f t) n (χ n)).re -
        polynomialViscousCorrection K R M (f t) n (χ n))) +
      ∑ n ∈ A, (F t n (χ n)).re := by
  intro f W χ
  filter_upwards [hgR, hSource] with t ht ht'
  have hf : (f t).IsReal := projectedPolynomialInput_isReal A (u t)
  have h := projectedPolynomialRHS_eq_moments (κ := κ) (lam := lam) (M := M)
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw A hA hA₀ hr Q R hk₀
    (g t) (f t) ht hf (u t) v (source t) ψ hψ hψ₀ rfl
  exact h.trans (congrArg (_ + ·) ht')

attribute [local irreducible] WeightedBesselPotentialSpace.equiv

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The polynomial Galerkin solution given by transposition has the required
energy-space derivative and attains the projected initial value. The external
force is used both in its smooth tests and in its projected continuous dual. -/
theorem projectedPolynomial_viscous_memW {K : CollisionKernel 3}
    {s γ k T κ lam M : ℝ} {m₀ B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < k - 2 * (m₀ : ℝ)) (A : Finset Modes)
    (hA : ∀ n ∈ A, -n ∈ A) (hA₀ : 0 ∈ A)
    (hr : 1 ≤ 2 * (3 * (m₀ : ℝ))) (Q : ProjectedVelocityCollision K m₀ k)
    (R : ℕ) (hk₀ : 0 ≤ k - 2 * m₀) (hT : 0 < T)
    (f₀ : WeightedJet 0 m₀ k) (g : ℝ → WeightedJet 0 m₀ k) (u : ℝ → Trial[m₀, k, A])
    (F : ℝ → Modes → S → ℂ) (source : ℝ → StrongDual ℝ Trial[m₀, k, A]) :
    let ν := volume.restrict (Ioo 0 T)
    let f (t : ℝ) := projectedPolynomialInput m₀ k A (u t)
    let P := projectedEnergyInjection m₀ k A
    letI : CompleteSpace (projectedEnergyRange P) := projectedEnergyRange_complete P
    let G := projectedEnergyGelfand P (projectedEnergyInjection_injective m₀ k A)
    let W (t : ℝ) := projectedPolynomialRHS A hr κ lam M Q
      (projectedVelocityDamping A R hk₀) (g t) (u t) (source t)
    MemLp u 2 ν → MemLp W 2 ν → MemLp g 2 ν → (∀ᵐ t ∂ν, (g t).IsReal) →
    (∀ (v : Trial[m₀, k, A]) (ψ : Modes → S), HasSchwartzTopCoeffs v.val.val ψ →
      (∀ n ∉ A, ψ n = 0) → ∀ᵐ t ∂ν,
      source t v = ∑ n ∈ A, (F t n (weightedAdjointModeTest m₀ k n (ψ n))).re) →
    (∀ (n : Modes) (φ : S) (η : 𝓢(ℝ, ℝ)),
      IntegrableOn (fun t => η t * (F t n φ).re) (Ioo 0 T)) →
    (∀ n ∈ A, ∀ (φ : S) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
      (∫ t in Ioo 0 T, separatedAdjointResidual K κ lam (g t) (f t) n φ (η t) (deriv η t) +
          η t * polynomialViscousCorrection K R M (f t) n φ) =
        η 0 * (f₀.moment n φ).re + ∫ t in Ioo 0 T, η t * (F t n φ).re) →
    G.MemW 0 T 2 2 u W ∧ ‖G.continuousRep 0 T u 0‖ ^ 2 ≤ f₀.energy := by
  intro ν f P G W hu hW hg hgR hSource hF hEq
  let X := ProjectedSchwartzTest m₀ k A
  let j (x : X) : Trial[m₀, k, A] := x.val
  have hd := denseRange_projectedSchwartzTest m₀ k A hA
  let z := weightedEnergyToRange 0 m₀ k f₀
  let ψ (x : X) := Classical.choose x.property
  let m (t : ℝ) (n : Modes) (φ : S) := ((f t).moment n φ).re
  let b (t : ℝ) (n : Modes) (φ : S) := (frozenSpatialResidual K κ lam (g t) (f t) n φ).re
  let c (t : ℝ) (n : Modes) (φ : S) := polynomialViscousCorrection K R M (f t) n φ
  let ff (t : ℝ) (n : Modes) (φ : S) := (F t n φ).re
  let d (n : Modes) (φ : S) := (f₀.moment n φ).re
  let χ (x : X) (n : Modes) := weightedAdjointModeTest m₀ k n (ψ x n)
  have hχ (x : X) : HasSchwartzTopCoeffs (j x).val.val (ψ x) ∧ ∀ n ∉ A, ψ x n = 0 :=
    Classical.choose_spec x.property
  have hp (x : X) (t : ℝ) : (∑ n ∈ A, m t n (χ x n)) = ⟪P (j x), P (u t)⟫_ℝ :=
    (projectedPolynomialPivot_eq_moments A (j x) (ψ x) (hχ x).1 (hχ x).2 (f t)).symm
  have h₀ (x : X) : (∑ n ∈ A, d n (χ x n)) = ⟪P (j x), z⟫_ℝ :=
    (projectedPolynomialPivot_eq_moments A (j x) (ψ x) (hχ x).1 (hχ x).2 f₀).symm
  have hD (x : X) : ∀ᵐ t ∂ν, W t (j x) =
      (∑ n ∈ A, (b t n (χ x n) - c t n (χ x n))) + ∑ n ∈ A, ff t n (χ x n) :=
    projectedPolynomial_viscous_derivative_test (κ := κ) (lam := lam) (M := M)
      hK hfwd hk hkin hs₀ hs hγ hγ₁ hw A hA hA₀ hr Q R hk₀ g u F source
      (j x) (ψ x) (hχ x).1 (hχ x).2 hgR (hSource (j x) (ψ x) (hχ x).1 (hχ x).2)
  have hf : MemLp f 2 ν := (projectedPolynomialInput m₀ k A).comp_memLp' hu
  have hMomentI : 9 / 2 < derivativeWeight m₀ k none := hw.trans_le (commonWeight_le m₀ k none)
  have hScalar (n : Modes) (hn : n ∈ A) (φ : S) (η : 𝓢(ℝ, ℝ))
      (hη : HasCompactSupport η) (hηT : tsupport η ⊆ Iio T) :
      let r (t : ℝ) := -(deriv η t * m t n φ + η t * b t n φ) + η t * c t n φ
      let q (t : ℝ) := η t * ff t n φ
      IntegrableOn r (Ioo 0 T) ∧ IntegrableOn q (Ioo 0 T) ∧
        (∫ t in Ioo 0 T, r t) = η 0 * d n φ + ∫ t in Ioo 0 T, q t := by
    exact ⟨integrable_polynomialViscousResidual hK hk hs hγ.le hγ₁ hkin hMomentI
      R n g f φ η hg hf, hF n φ η, hEq n hn φ η hη hηT⟩
  have hP := projectedEnergyInjection_injective m₀ k A
  have hrange : ‖z‖ ^ 2 = f₀.energy := norm_sq_weightedEnergyToRange f₀
  let V := Trial[m₀, k, A]
  let H := weightedEnergyRange 0 m₀ k
  have h :
      (projectedEnergyGelfand P hP).MemW 0 T 2 2 u W ∧
        ‖(projectedEnergyGelfand P hP).continuousRep 0 T u 0‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    refine @projected_memW_of_polynomial_moments V H S Modes X
      (ProjectedSpace.instProjectedFourierNorm 1 m₀ _ A)
      (ProjectedSpace.instProjectedFourierScalar 1 m₀ _ A)
      (realFiniteFourierSpace_complete 1 m₀ _ A) _ _ _
      P hP T hT u W z hu hW A j ?_ χ m b c ff d hp h₀ hD ?_
    · change DenseRange (Subtype.val : ProjectedSchwartzTest m₀ k A → Trial[m₀, k, A])
      exact hd
    · exact hScalar
  exact ⟨h.1, h.2.trans_eq hrange⟩

end KineticTheory.Boltzmann.AMSY
