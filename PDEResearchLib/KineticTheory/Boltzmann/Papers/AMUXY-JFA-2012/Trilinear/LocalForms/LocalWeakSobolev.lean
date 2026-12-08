import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalForms.LocalFormContinuity
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Identification.IntegerOrder

/-!
# The local soft-potential bound in real weak Sobolev norms

The local term of Proposition 3.3 (p. 948) is proved by a Fourier argument on complex Sobolev
spaces. Proposition 4.6 applies it to high velocity derivatives `∂^{α₂}_{β₂} g`, which are given as
real weak Sobolev functions. This file transfers the input: a real `W^{2,2}` velocity function
defines an element of the complex Sobolev space with the same norm and representative.

## Main results

* `exists_velocitySobolevTwo_of_memWkp`: the transfer.
* `IsPowerLawNonCutoff.exists_norm_collisionForm_le_local_weakSobolev`: Proposition 3.3 on the real
  weak Sobolev domain.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "W" "[" F "]" => WkpSpace (volume : Measure V) ⊤ 2 2 F
local notation "E" "(" K "," f ")" => nonIsotropicEnergy K f
local notation "J" "(" K "," f ")" => E(K,f) ^ (1 / 2 : ℝ)
local notation "L" "(" f ")" => eLpNorm (f : V → ℝ) 2 volume

/-- Complexifying the values of a real multilinear map preserves its Frobenius norm. -/
private theorem AMUXY.JFA.norm_toFrobenius_ofReal_comp {k : ℕ} (D : V [×k]→L[ℝ] ℝ) :
    ‖FrobeniusMultilinear.toFrobenius (Complex.ofRealCLM.compContinuousMultilinearMap D)‖ =
      ‖FrobeniusMultilinear.toFrobenius D‖ := by
  let b := stdOrthonormalBasis ℝ V
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    FrobeniusMultilinear.norm_sq_eq_sum b, FrobeniusMultilinear.norm_sq_eq_sum b]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖(D (fun j => b (i j)) : ℂ)‖ ^ 2 = ‖D (fun j => b (i j))‖ ^ 2
  rw [Complex.norm_real]

/-- Complexifying a real `W^{2,2}` function preserves its Sobolev norm. -/
private theorem AMUXY.JFA.norm_complexification_ofMemWkp {g : V → ℝ}
    (hg : MemWkp (volume : Measure V) ⊤ 2 2 g) :
    ‖WkpSpace.ofMemWkp (hg.continuousLinearMap_comp Complex.ofRealCLM)‖ =
      ‖WkpSpace.ofMemWkp hg‖ := by
  let G := WkpSpace.ofMemWkp (hg.continuousLinearMap_comp Complex.ofRealCLM)
  let u := WkpSpace.ofMemWkp hg
  change ‖G‖ = ‖u‖
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WkpSpace.norm_sq_eq_sum, WkpSpace.norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ 2 := Nat.lt_succ_iff.1 j.isLt
  have hG := weakIteratedFDeriv_congr_ae (j := (j : ℕ))
    (WkpSpace.coeFn_ofMemWkp (hg.continuousLinearMap_comp Complex.ofRealCLM))
  have hU := weakIteratedFDeriv_congr_ae (j := (j : ℕ)) (WkpSpace.coeFn_ofMemWkp hg)
  have hD := hg.weakIteratedFDeriv_continuousLinearMap_comp Complex.ofRealCLM hj
  have hLp : ‖WkpSpace.derivLp j hj G‖ₑ = ‖WkpSpace.derivLp j hj u‖ₑ := by
    rw [WkpSpace.enorm_derivLp, WkpSpace.enorm_derivLp]
    apply eLpNorm_congr_enorm_ae
    filter_upwards [hG, hU, hD] with x hx hy hz
    rw [hx, hy, hz, ← ofReal_norm, ← ofReal_norm, norm_toFrobenius_ofReal_comp]
  have hEq := congrArg ENNReal.toReal hLp
  rw [toReal_enorm, toReal_enorm] at hEq
  rw [hEq]

/-- The Fourier argument for the local collision bound takes the ordinary
real weak Sobolev input and preserves its representative. -/
theorem AMUXY.JFA.exists_velocitySobolevTwo_of_memWkp {g : V → ℝ}
    (hg : MemWkp (volume : Measure V) ⊤ 2 2 g) :
    ∃ u : VelocitySobolevTwo, RepresentsVelocitySobolevTwo u g ∧
      ‖u‖ ≤ (Real.sqrt 2) ^ 2 * ‖WkpSpace.ofMemWkp hg‖ := by
  let G : W[ℂ] := WkpSpace.ofMemWkp (hg.continuousLinearMap_comp Complex.ofRealCLM)
  let S := WkpSpace.equivBesselPotentialSpace ℂ 2 G
  let B : WeightedBesselPotentialSpace V ℂ 2 0 2 := WeightedBesselPotentialSpace.ofBessel S
  have hG : (G : V → ℂ) =ᵐ[volume] fun v => (g v : ℂ) := by
    have h := WkpSpace.coeFn_ofMemWkp (hg.continuousLinearMap_comp Complex.ofRealCLM)
    change (G : V → ℂ) =ᵐ[_] fun v => (g v : ℂ) at h
    exact h.filter_mono (by rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ])
  let m := G.memWkp.memLp_top
  have hM : ⇑(m.toLp G) =ᵐ[volume] fun v => (g v : ℂ) := m.coeFn_toLp.trans hG
  have hS : S.toDistribution = (m.toLp G : 𝓢'(V, ℂ)) :=
    WkpSpace.toDistribution_equivBesselPotentialSpace G
  let u : VelocitySobolevTwo := ⟨B, by
    change B.toDistribution.IsReal
    rw [WeightedBesselPotentialSpace.toDistribution_ofBessel, neg_zero,
      bracketWeight_zero, TemperedDistribution.smulLeftCLM_const, one_smul, hS,
      TemperedDistribution.isReal_lp_iff]
    exact hM.mono fun v hv => by simp [hv]⟩
  refine ⟨u, ?_, ?_⟩
  · change ⇑(weightedSobolevToL2 (by norm_num : (0 : ℝ) ≤ 2) B) =ᵐ[volume] _
    have hs : S = BesselPotentialSpace.ofMemSobolev G.memWkp.memSobolev := by
      apply BesselPotentialSpace.ext
      rw [hS, BesselPotentialSpace.toDistribution_ofMemSobolev]
    unfold weightedSobolevToL2
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, WeightedBesselPotentialSpace.toBesselₗᵢ_apply,
      WeightedBesselPotentialSpace.toBessel_ofBessel, hs, BesselPotentialSpace.toL2_ofMemSobolev]
    exact hM
  · change ‖B‖ ≤ _
    rw [WeightedBesselPotentialSpace.norm_def, WeightedBesselPotentialSpace.toBessel_ofBessel]
    exact (WkpSpace.norm_equivBesselPotentialSpace_le G).trans_eq
      (congrArg ((Real.sqrt 2) ^ 2 * ·) (norm_complexification_ofMemWkp hg))

/-- Proposition 3.3 (p. 948) on the real weak Sobolev domain, for `γ > −3` in the soft range: the
collision form is bounded by `|||h|||` times the global terms and the local term
`‖μ^{1/40} f‖_{L²} ‖μ^{1/60} g‖_{H^{max(−γ/2, 1)}}`, with `g ∈ W^{2,2}`. This is the form needed in
case (3) of the proof of Proposition 4.6 (p. 980) for the high derivatives of the first input. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_norm_collisionForm_le_local_weakSobolev
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : γ + 2 * s ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      MemLp f 2 volume → E(K,f) ≠ ⊤ → E(K,h) ≠ ⊤ →
      ∀ hg₂ : MemWkp (volume : Measure V) ⊤ 2 2 g,
      ‖collisionForm K f g h‖ ≤
        C * (L(f).toReal + J(K,f).toReal) * ‖WkpSpace.ofMemWkp hg₂‖ * J(K,h).toReal := by
  obtain ⟨A, hA, ha⟩ := hK.exists_localSymmetricIntegrand_le hβ
  refine ⟨A.toReal * (Real.sqrt 2) ^ 2, by positivity,
    fun {f g h} hf hg hh hf₂ hfE hhE hg₂ => ?_⟩
  obtain ⟨u, hu, hu₂⟩ := exists_velocitySobolevTwo_of_memWkp hg₂
  rw [hK.collisionForm_eq_symmetricPairing_local hβ hf hg hh hf₂ hfE hhE hu]
  have hfLp := hf₂.eLpNorm_ne_top
  have hfJ : J(K,f) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfE
  have hhJ : J(K,h) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hhE
  have hfin : A * (L(f) + J(K,f)) * ‖u‖ₑ * J(K,h) ≠ ⊤ := by finiteness
  have hb : ‖symmetricPerturbationPairing K f g h‖ₑ ≤
      A * (L(f) + J(K,f)) * ‖u‖ₑ * J(K,h) := by
    change ‖(1 / 2 : ℝ) * (∫ z, localSymmetricIntegrand f g h z ∂K.collisionMeasure)‖ₑ ≤ _
    rw [enorm_mul]
    have hhalf : ‖(1 / 2 : ℝ)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, Real.norm_of_nonneg (by norm_num)]
      exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact (mul_le_of_le_one_left' hhalf).trans
      ((enorm_integral_le_lintegral_enorm _).trans (ha hf hg hh hf₂ hfE hhE u hu))
  have hreal := ENNReal.toReal_mono hfin hb
  simp only [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_add hfLp hfJ] at hreal
  refine hreal.trans ?_
  calc
    _ ≤ A.toReal * (L(f).toReal + J(K,f).toReal) *
        ((Real.sqrt 2) ^ 2 * ‖WkpSpace.ofMemWkp hg₂‖) * J(K,h).toReal := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu₂ (by positivity)) ENNReal.toReal_nonneg
    _ = _ := by ring

end KineticTheory.Boltzmann
