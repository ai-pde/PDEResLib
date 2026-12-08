import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GaussianGraphSource
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.LowerGraphSource

/-! # The weighted energy identity for Gaussian solution differences -/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff WeakSolutions

local notation "H" => PhaseL2 3 3
local notation "W" => PlainCollisionGraph
local notation "X" => smoothCollisionCore

/-- The two frozen-background collision pairings on a weighted test. -/
def compactWeightedCollisionDifference {T : ℝ} (K : CollisionKernel 3)
    (ρ κ α ℓ : ℝ) (F G : ℝ → Phase → ℝ) (φ : WeakSolutions.PhaseTest 3 T) : ℝ :=
  let ψ := weightPhaseTest φ (phaseVelocityWeight α ℓ) (contDiff_phaseVelocityWeight α ℓ)
  let f (y : ℝ × Phase) := gaussianProfile ρ κ F y.1 y.2
  let g (y : ℝ × Phase) := gaussianProfile ρ κ G y.1 y.2
  let d (y : ℝ × Phase) := gaussianProfile ρ κ (F - G) y.1 y.2
  compactModifiedCollision K ρ κ f d ψ + compactModifiedCollision K ρ κ d g ψ

/-- The weighted difference source includes the transport derivative of the weight and damping. -/
def weightedGaussianDifferenceSource {T : ℝ} (K : CollisionKernel 3)
    (ρ κ α ℓ : ℝ) (F G : ℝ → Phase → ℝ) (φ : WeakSolutions.PhaseTest 3 T) : ℝ :=
  let w := phaseVelocityWeight α ℓ
  let d := gaussianProfile ρ κ (F - G)
  compactWeightedCollisionDifference K ρ κ α ℓ F G φ +
    (∫ t in Ioo 0 T, ∫ z, (transportWeight w z * d t z) * φ.toFun (t, z)) -
    ∫ t in Ioo 0 T, ∫ z, (κ * (1 + ‖z.2‖ ^ 2) * (w z * d t z)) * φ.toFun (t, z)

private theorem hasPhaseWeakEquation_weightedGaussian_physical_sub
    {K : CollisionKernel 3} {s γ α ℓ ρ κ T ρ₀ a b : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hκ : 0 ≤ κ) (hρT : 0 < ρ - κ * T) (hρ : ρ ≤ ρ₀)
    {F₀ : Phase → ℝ} {F G : ℝ → Phase → ℝ}
    (hf : IsWeakSolutionF K T F₀ F) (hg : IsWeakSolutionF K T F₀ G)
    (hF : HasGaussianVelocitySlices T a ρ₀ F) (hG : HasGaussianVelocitySlices T b ρ₀ G)
    (h₀ : LocallyIntegrable (fun z => gaussianGauge ρ κ (0, z) * F₀ z) volume) :
    HasPhaseWeakEquation 3 T 0
      (fun t z => phaseVelocityWeight α ℓ z * gaussianProfile ρ κ (F - G) t z)
      (weightedGaussianDifferenceSource K ρ κ α ℓ F G) := by
  obtain ⟨M, _, _, hFs⟩ := hF.2
  obtain ⟨N, _, _, hGs⟩ := hG.2
  have hf₀ := hFs.mono fun _ ht => ht.mono fun _ hx => hx.1
  have hg₀ := hGs.mono fun _ ht => ht.mono fun _ hx => hx.1
  have hfLoc := locallyIntegrable_gaussianProfile_of_sliceBounds hF.1 le_rfl hρ hκ hf₀
  have hgLoc := locallyIntegrable_gaussianProfile_of_sliceBounds hG.1 le_rfl hρ hκ hg₀
  have hEq := hasPhaseWeakEquation_weighted_gaussian_sub hK hκ hρT
    ((hf.isWeakGaussianSolution ρ κ).hasPhaseWeakEquation_of_locallyIntegrable hfLoc)
    ((hg.isWeakGaussianSolution ρ κ).hasPhaseWeakEquation_of_locallyIntegrable hgLoc)
    h₀ h₀ hfLoc hgLoc (M := ENNReal.ofReal M) (N := ENNReal.ofReal N)
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    ((ae_eLpNorm_gaussianProfile_le hF.1 hρ hκ hf₀).and
      (ae_eLpNorm_gaussianProfile_le hG.1 hρ hκ hg₀))
    (phaseVelocityWeight α ℓ) (contDiff_phaseVelocityWeight α ℓ)
  change HasPhaseWeakEquation 3 T _ _ _ at hEq
  convert hEq using 1
  · ext z
    simp
  · ext t z
    simp [gaussianProfile_sub]
  · funext φ
    simp only [weightedGaussianDifferenceSource, compactWeightedCollisionDifference,
      gaussianProfile_sub, weightPhaseTest, Pi.sub_apply]
    congr 1
    · congr 1
      congr with t
      congr with z
      ring
    · congr with t
      congr with z
      ring

theorem integrable_graphSource_mul {K : CollisionKernel 3} {ν : Measure ℝ}
    {P : ℝ → StrongDual ℝ (W K)} (hP : MemLp P 2 ν)
    (h : W K) {η : ℝ → ℝ} (hη : MemLp η 2 ν) :
    Integrable (fun t => P t h * η t) ν :=
  ((ContinuousLinearMap.apply ℝ ℝ h).comp_memLp' hP).integrable_mul hη

private theorem weightedGaussianDifferenceSource_separated
    {K : CollisionKernel 3} {s γ α ℓ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {F G : ℝ → Phase → ℝ} {Q : ℝ → StrongDual ℝ (W K)} {p q : ℝ → H}
    (hQ : MemLp Q 2 (volume.restrict (Ioo 0 T)))
    (hp : MemLp p 2 (volume.restrict (Ioo 0 T))) (hq : MemLp q 2 (volume.restrict (Ioo 0 T)))
    (hRep : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      let w := phaseVelocityWeight α ℓ
      let d := gaussianProfile ρ κ (F - G)
      (p t : Phase → ℝ) =ᵐ[volume] (fun z => transportWeight w z * d t z) ∧
      (q t : Phase → ℝ) =ᵐ[volume] (fun z => κ * (1 + ‖z.2‖ ^ 2) * (w z * d t z)))
    (φ : X) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hEnd : ∃ τ < T, ∀ t ≥ τ, η t = 0)
    (hCut : compactWeightedCollisionDifference K ρ κ α ℓ F G
      (separatedPhaseTest φ η hη hηc hEnd) =
      ∫ t in Ioo 0 T, Q t (hK.smoothGraphLinear 0 0 0 φ) * η t) :
    weightedGaussianDifferenceSource K ρ κ α ℓ F G (separatedPhaseTest φ η hη hηc hEnd) =
      ∫ t in Ioo 0 T,
        ((Q t + (plainCollisionTriple hK).j (p t)) - (plainCollisionTriple hK).j (q t))
          (hK.smoothGraphLinear 0 0 0 φ) * η t := by
  let h := hK.smoothGraphLinear 0 0 0 φ
  let J := (plainCollisionTriple hK).j
  have hη₂ : MemLp η 2 (volume.restrict (Ioo 0 T)) :=
    (hη.continuous.memLp_of_hasCompactSupport hηc).restrict _
  have hQi := integrable_graphSource_mul hQ h hη₂
  have hPi := integrable_graphSource_mul (J.comp_memLp' hp) h hη₂
  have hDi := integrable_graphSource_mul (J.comp_memLp' hq) h hη₂
  have hP := integral_separated_eq_graphSource hK (hRep.mono fun _ ht => ht.1) φ hη hηc hEnd
  have hD := integral_separated_eq_graphSource hK (hRep.mono fun _ ht => ht.2) φ hη hηc hEnd
  simp only [weightedGaussianDifferenceSource]
  rw [hCut, hP, hD]
  change _ = ∫ t in Ioo 0 T, (Q t h + J (p t) h - J (q t) h) * η t
  simp only [sub_mul, add_mul]
  exact ((integral_sub (hQi.add hPi) hDi).trans
    (congrArg (fun x : ℝ => x - ∫ t in Ioo 0 T, J (q t) h * η t) (integral_add hQi hPi))).symm

/-- The work of the collision, transport and damping sources on a phase graph element. -/
def gaussianGraphWork {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (Q : StrongDual ℝ (W K)) (p q : H) (u : W K) : ℝ :=
  (Q + (plainCollisionTriple hK).j p - (plainCollisionTriple hK).j q) u

theorem gaussianGraphWork_eq {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (Q : StrongDual ℝ (W K)) (p q : H) (u : W K) :
    gaussianGraphWork hK Q p q u = Q u + ⟪p - q, plainFieldL2 K u⟫ := by
  change Q u + ⟪p, plainFieldL2 K u⟫ - ⟪q, plainFieldL2 K u⟫ = _
  rw [inner_sub_left]
  ring

private theorem memLp_add_sub {E : Type*} [NormedAddCommGroup E] {ν : Measure ℝ}
    {f g h : ℝ → E} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (hh : MemLp h 2 ν) :
    MemLp (f + g - h) 2 ν :=
  (hf.add hg).sub hh

/-- The work of the graph source along the energy test is integrable in time. -/
theorem integrable_gaussianGraphWork {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {ν : Measure ℝ}
    {Q : ℝ → StrongDual ℝ (W K)} {p q : ℝ → H} {u : ℝ → W K}
    (hQ : MemLp Q 2 ν) (hp : MemLp p 2 ν) (hq : MemLp q 2 ν) (hu : MemLp u 2 ν) :
    Integrable (fun t => gaussianGraphWork hK (Q t) (p t) (q t) (u t)) ν := by
  let J := (plainCollisionTriple hK).j
  have hpJ : MemLp (J ∘ p) 2 ν := J.comp_memLp' hp
  have hqJ : MemLp (J ∘ q) 2 ν := J.comp_memLp' hq
  let P := Q + (J ∘ p) - (J ∘ q)
  have hP : MemLp P 2 ν := memLp_add_sub hQ hpJ hqJ
  change Integrable (fun t => P t (u t)) ν
  exact (hP.norm.integrable_mul hu.norm).mono'
    ((ContinuousLinearMap.id ℝ (StrongDual ℝ (W K))).aestronglyMeasurable_comp₂ hP.1 hu.1)
    (ae_of_all _ fun t => (P t).le_opNorm (u t))

/-- The graph-dual collision source and the phase L² lower-order fields give the
energy balance of the weighted Gaussian difference with zero initial trace. -/
theorem exists_energy_of_weightedGaussianSource {K : CollisionKernel 3}
    {s γ α ℓ ρ κ T ρ₀ a b : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hT : 0 < T) (hκ : 0 ≤ κ) (hρT : 0 < ρ - κ * T) (hρ : ρ < ρ₀)
    (hα : 3 / 2 < α) (ha : s ≤ a) (hb : s ≤ b)
    {F₀ : Phase → ℝ} {F G : ℝ → Phase → ℝ}
    (hf : IsWeakSolutionF K T F₀ F) (hg : IsWeakSolutionF K T F₀ G)
    (hF : HasGaussianVelocitySlices T a ρ₀ F) (hG : HasGaussianVelocitySlices T b ρ₀ G)
    (h₀ : LocallyIntegrable (fun z => gaussianGauge ρ κ (0, z) * F₀ z) volume)
    {Q : ℝ → StrongDual ℝ (W K)} (hQ : MemLp Q 2 (volume.restrict (Ioo 0 T)))
    (hQtest : ∀ (φ : X) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hηc : HasCompactSupport η) (hEnd : ∃ τ < T, ∀ t ≥ τ, η t = 0),
      compactWeightedCollisionDifference K ρ κ α ℓ F G (separatedPhaseTest φ η hη hηc hEnd) =
        ∫ t in Ioo 0 T, Q t (hK.smoothGraphLinear 0 0 0 φ) * η t) :
    let ν := volume.restrict (Ioo 0 T)
    let w := phaseVelocityWeight α ℓ
    let d := gaussianProfile ρ κ (F - G)
    ∃ (u : ℝ → W K) (p q : ℝ → H), MemLp u 2 ν ∧ MemLp p 2 ν ∧ MemLp q 2 ν ∧
      (∀ᵐ t ∂ν,
        (plainFieldL2 K (u t) : Phase → ℝ) =ᵐ[volume] (fun z => w z * d t z) ∧
        (p t : Phase → ℝ) =ᵐ[volume] (fun z => transportWeight w z * d t z) ∧
        (q t : Phase → ℝ) =ᵐ[volume]
          (fun z => κ * (1 + ‖z.2‖ ^ 2) * (w z * d t z))) ∧
      ∀ᵐ t ∂ν, ‖plainFieldL2 K (u t)‖ ^ 2 =
        2 * ∫ τ in 0..t, gaussianGraphWork hK (Q τ) (p τ) (q τ) (u τ) := by
  intro ν w d
  have hD := (hF.mono_order ha).sub (hG.mono_order hb)
  obtain ⟨u, hu, hU⟩ := hD.exists_memLp_plainCollisionGraph hK le_rfl hκ hρ α ℓ hα
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_weightedGaussian_lowerFields hK hD
    le_rfl hκ hρ hα hu hU
  have hEq := hasPhaseWeakEquation_weightedGaussian_physical_sub (α := α) (ℓ := ℓ)
    hK hκ hρT hρ.le hf hg hF hG h₀
  let J := (plainCollisionTriple hK).j
  have hpJ : MemLp (J ∘ p) 2 ν := J.comp_memLp' hp
  have hqJ : MemLp (J ∘ q) 2 ν := J.comp_memLp' hq
  have hQν : MemLp Q 2 ν := hQ
  let P := (Q + (J ∘ p)) - (J ∘ q)
  have hP : MemLp P 2 ν := memLp_add_sub hQν hpJ hqJ
  have hInit : ((0 : H) : Phase → ℝ) =ᵐ[volume] (0 : Phase → ℝ) :=
    Lp.coeFn_zero ℝ 2 (volume : Measure Phase)
  have hTest (φ : X) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
      (hEnd : ∃ τ < T, ∀ t ≥ τ, η t = 0) :
      weightedGaussianDifferenceSource K ρ κ α ℓ F G (separatedPhaseTest φ η hη hηc hEnd) =
      ∫ t in Ioo 0 T, P t (hK.smoothGraphLinear 0 0 0 φ) * η t :=
    weightedGaussianDifferenceSource_separated hK hQ hp hq hpq
      φ η hη hηc hEnd (hQtest φ η hη hηc hEnd)
  have hE : ∀ᵐ t ∂ν, ‖plainFieldL2 K (u t)‖ ^ 2 =
      ‖(0 : H)‖ ^ 2 + 2 * ∫ τ in 0..t, P τ (u τ) :=
    ae_energy_eq_of_graph_source (u := u) (F := P) (u₀ := (0 : H))
      hK hT hEq hInit hu hP hU hTest
  refine ⟨u, p, q, hu, hp, hq, hU.and hpq, ?_⟩
  refine hE.mono fun _ ht => ?_
  simp only [P, Pi.add_apply, Pi.sub_apply, Function.comp_apply, J,
    norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at ht
  exact ht

end KineticTheory.Boltzmann.AMUXY.ARMA
