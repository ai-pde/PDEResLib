import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.VelocityIntegerSobolev
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Identification.Besov

/-! # Collision energy controlled by a first velocity derivative

The upper bound of Proposition 2.2 in [AMUXY12] gives `|||g|||² ≲ ‖⟨v⟩^{s+γ/2} g‖²_{H^s}` for the
non-isotropic norm. Since `0 < s < 1`, the `H^s` norm is bounded by the `H¹` norm, which in turn
is the `L²` norm of `g` and its three coordinate derivatives. This file records the resulting
estimates on the Schwartz core.

## Main results

* `IsPowerLawNonCutoff.exists_energy_le_weightedVelocityH1`: with `G = ⟨v⟩^{s+γ/2} g`,
  `|||g|||² ≤ C (‖G‖²_{L²} + ∑_j ‖∂_j G‖²_{L²})`.
* `IsPowerLawNonCutoff.exists_energy_le_velocityH1`: in the soft range `γ + 2s ≤ 0`, where
  `⟨v⟩^{s+γ/2} ≤ 1`, `|||g|||² ≤ C (‖g‖²_{L²} + ∑_j ‖∂_j g‖²_{L²})`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap FourierTransform LineDeriv RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "X" => Lp ℂ 2 (volume : Measure V)
local notation "b" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "L₂" => fun (g : S) => eLpNorm (g : V → ℝ) 2 volume
local notation "B" "[" s ", " g "]" =>
  (BesselPotentialSpace.ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM (g : S)) :
    BesselPotentialSpace V ℂ s 2)

/-- The squared `H¹` Bessel norm of a Schwartz function is at most
`‖g‖²_{L²} + ∑_j ‖∂_j g‖²_{L²}` (Plancherel with the multiplier `1 + 4π²|ξ|²`). -/
private theorem enorm_velocityBesselOne_sq_le (g : S) :
    ‖B[1, g]‖ₑ ^ 2 ≤ L₂ g ^ 2 + ∑ j : Fin 3, L₂ (∂_{b j} g) ^ 2 := by
  let u := SchwartzMap.postcompCLM Complex.ofRealCLM g
  let a := (u.memLp 2 volume).toLp u
  let F (ξ : V) := ‖(𝓕 a : X) ξ‖ₑ ^ (2 : ℕ)
  have hA : a = u.toLp 2 := rfl
  have hF : Measurable F := (Lp.stronglyMeasurable (𝓕 a : X)).measurable.enorm.pow_const 2
  have hBase : (∫⁻ ξ, F ξ ∂(volume : Measure V)) = L₂ g ^ 2 := by
    unfold F
    rw [lintegral_enorm_fourier_sq, ← eLpNorm_two_sq]
    have h : eLpNorm (u : V → ℂ) 2 volume = L₂ g := by
      simpa only [BesselPotentialSpace.enorm_ofSchwartz_zero] using enorm_velocityBessel_zero g
    rw [hA, eLpNorm_congr_ae (SchwartzMap.coeFn_toLp u 2 volume), h]
  have hDeriv (j : Fin 3) :
      (∫⁻ ξ, ENNReal.ofReal ((2 * Real.pi * ⟪ξ, b j⟫) ^ 2) * F ξ) =
        L₂ (∂_{b j} g) ^ 2 := by
    let v := SchwartzMap.postcompCLM Complex.ofRealCLM (∂_{b j} g : S)
    have hW := hasWeakLineDeriv_of_contDiffOn (μ := (volume : Measure V))
      (Ω := (⊤ : TopologicalSpace.Opens V)) (u.smooth 1).contDiffOn (b j)
    have he : (fun x : V => fderiv ℝ u x (b j)) = v := by
      funext x
      have h := (Complex.ofRealCLM.hasFDerivAt.comp x
        g.differentiable.differentiableAt.hasFDerivAt).fderiv
      change fderiv ℝ u x = _ at h
      rw [h, ContinuousLinearMap.comp_apply]
      simp only [v, SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [he] at hW
    have hEq := hW.lintegral_enorm_sq_eq (u.memLp 2 volume) (v.memLp 2 volume)
    have hV : eLpNorm (v : V → ℂ) 2 volume = L₂ (∂_{b j} g) := by
      simpa only [BesselPotentialSpace.enorm_ofSchwartz_zero] using enorm_velocityBessel_zero
        (∂_{b j} g)
    rw [← eLpNorm_two_sq, hV] at hEq
    exact hEq.symm
  rw [BesselPotentialSpace.enorm_sq_eq_lintegral_fourier_toL2 (by norm_num),
    BesselPotentialSpace.toL2_ofSchwartz (by norm_num), ← hA]
  have h₂π : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have hle (ξ : V) : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (1 : ℝ)) * F ξ ≤
      F ξ + ∑ j : Fin 3, ENNReal.ofReal ((2 * Real.pi * ⟪ξ, b j⟫) ^ 2) * F ξ := by
    have hs := sum_inner_sq (b : OrthonormalBasis (Fin 3) ℝ V) ξ
    have hr : 1 + ‖ξ‖ ^ 2 ≤ 1 + ∑ j : Fin 3, (2 * Real.pi * ⟪ξ, b j⟫) ^ 2 := by
      rw [hs, mul_pow]
      nlinarith [mul_nonneg (sub_nonneg.mpr h₂π) (sq_nonneg ‖ξ‖)]
    rw [Real.rpow_one]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hr) le_rfl).trans_eq ?_
    rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), add_mul, Finset.sum_mul,
      ENNReal.ofReal_one, one_mul]
  refine (lintegral_mono hle).trans_eq ?_
  rw [lintegral_add_left hF, hBase, lintegral_finsetSum]
  · simp only [hDeriv]
  · intro j _
    have hj : Continuous (fun ξ : V => (2 * Real.pi * ⟪ξ, b j⟫) ^ (2 : ℕ)) := by fun_prop
    exact hj.measurable.ennreal_ofReal.mul hF

/-- The first-derivative upper bound retains the power `s + γ / 2`
from Proposition 2.2. In the soft range it allows lower weights on the
one extra derivative of a viscous test. With `G g = ⟨v⟩^{s+γ/2} g`:
`|||g|||² ≤ C (‖G g‖²_{L²} + ∑_j ‖∂_j (G g)‖²_{L²})`. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_energy_le_weightedVelocityH1
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    let G (g : S) := SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ (s + γ / 2)) g
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : S,
      nonIsotropicEnergy K g ≤ C * (L₂ (G g) ^ 2 + ∑ j : Fin 3, L₂ (∂_{b j} (G g)) ^ 2) := by
  intro G
  obtain ⟨C, hC, hCore⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  refine ⟨C, hC, fun g => (hCore g).trans ?_⟩
  have h : ‖(WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) :
      WeightedBesselPotentialSpace V ℂ s (s + γ / 2) 2)‖ₑ = ‖B[s, G g]‖ₑ := by
    let U : WeightedBesselPotentialSpace V ℂ s (s + γ / 2) 2 :=
      WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM)
    calc
      ‖U‖ₑ = ‖WeightedBesselPotentialSpace.toBessel U‖ₑ :=
        ((WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ s (s + γ / 2) 2).enorm_map U).symm
      _ = _ := by
        rw [WeightedBesselPotentialSpace.toBessel_ofSchwartz]
        congr 2
        have hw : (fun v : V => bracket v ^ (s + γ / 2)).HasTemperateGrowth := by
          simp_rw [bracket_rpow_eq]
          fun_prop
        ext v
        simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _)]
        change bracketWeight (s + γ / 2) v • (g v : ℂ) = Complex.ofReal (G g v)
        rw [show G g v = bracket v ^ (s + γ / 2) * g v from
          SchwartzMap.smulLeftCLM_apply_apply hw g v]
        simp [bracketWeight_eq, smul_eq_mul]
  rw [h]
  exact mul_le_mul_right
    ((pow_le_pow_left' (enorm_velocityBessel_schwartz_le hK.s_lt_one.le (G g)) 2).trans
      (enorm_velocityBesselOne_sq_le (G g))) C

/-- In the soft range one ordinary velocity derivative controls the
collision norm on the Schwartz core: `|||g|||² ≤ C (‖g‖²_{L²} + ∑_j ‖∂_j g‖²_{L²})`. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_energy_le_velocityH1
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : S,
      nonIsotropicEnergy K g ≤ C * (L₂ g ^ 2 + ∑ j : Fin 3, L₂ (∂_{b j} g) ^ 2) := by
  let p := s + γ / 2
  have hp : p ≤ 0 := by
    have h : γ + 2 * s ≤ 0 := hsoft
    dsimp [p]
    linarith
  obtain ⟨A, hA, hCore⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  obtain ⟨C, hC, hW⟩ :=
    WeightedBesselPotentialSpace.exists_norm_le_of_weight_le (E := V) (F := ℂ) s hp
  refine ⟨A * ENNReal.ofReal C ^ 2, by finiteness, fun g => ?_⟩
  let G := g.postcompCLM Complex.ofRealCLM
  let T (r : ℝ) : WeightedBesselPotentialSpace V ℂ s r 2 :=
    WeightedBesselPotentialSpace.ofSchwartz G
  have h := hW (T 0) (T p) (by simp [T, WeightedBesselPotentialSpace.toDistribution_ofSchwartz])
  change ‖T p‖ ≤ C * ‖T 0‖ at h
  have he := congrArg ENNReal.ofReal (WeightedBesselPotentialSpace.norm_ofSchwartz_of_eq_zero
    (s := s) rfl G)
  change ENNReal.ofReal ‖T 0‖ = ENNReal.ofReal ‖B[s, g]‖ at he
  have hb := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul hC, he, ofReal_norm, ofReal_norm] at hb
  have h₁ := hb.trans (mul_le_mul' le_rfl
    (enorm_velocityBessel_schwartz_le hK.s_lt_one.le g))
  exact (hCore g).trans ((mul_le_mul' le_rfl (pow_le_pow_left' h₁ 2)).trans (by
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul' le_rfl (enorm_velocityBesselOne_sq_le g)))

end KineticTheory.Boltzmann.AMUXY.JFA
