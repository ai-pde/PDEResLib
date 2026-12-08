import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeakDerivatives
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# The inverse of the spatial Sobolev energy operator on Schwartz tests

In the spatial energy space `H^N_x L²_v`, the energy operator is
`A = ∑_{|α|≤N} (−1)^{|α|} ∂^{2α}_x`, with Fourier symbol `m(ξ) = ∑_{|α|≤N} ξ^{2α} ≥ 1` (up to the
factors `2π`). A physical Schwartz test `φ` is the image `A ψ` of the Schwartz test
`ψ = 𝓕⁻¹(m⁻¹ 𝓕 φ)`. This file shows that `m⁻¹` is a multiplier of temperate growth and defines the
inverse.

## Main results

* `hasTemperateGrowth_inv_of_one_le`: reciprocals of temperate multipliers bounded below by one are
  temperate.
* `spatialEnergySymbol`, `one_le_spatialEnergySymbol`, `hasTemperateGrowth_spatialEnergySymbol`: the
  symbol.
* `spatialEnergyInverse`, `spatialEnergyInverse_fourier`: the inverse multiplier.
-/

open Filter FourierTransform MeasureTheory PDEResLib Set
open scoped ContDiff FourierTransform LineDeriv SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex

/-- Hilbert norm for the product of the two Euclidean spaces, used in the
Fourier transform of the spatial energy operator. -/
abbrev HilbertPhase := WithLp 2 (PhaseSpace 3 3)

/-- The derivatives of `y ↦ 1/y` on `(1/2, ∞)` satisfy `‖D^n (1/y)‖ ≤ n! 2^{n+1}`. -/
private theorem norm_iteratedFDerivWithin_one_div_le (n : ℕ) {x : ℝ} (hx : (1 / 2 : ℝ) < x) :
    ‖iteratedFDerivWithin ℝ n (fun y : ℝ => 1 / y) (Ioi (1 / 2)) x‖ ≤
      (n.factorial : ℝ) * 2 ^ (n + 1) := by
  have h0 : 0 < x := lt_trans (by norm_num) hx
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_one_div n isOpen_Ioi hx, norm_mul, norm_mul]
  have hn : (-1 - (n : ℤ)) = -((n + 1 : ℕ) : ℤ) := by omega
  have hInv : x⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ h0]
    linarith
  have hp : ‖x ^ (-1 - (n : ℤ))‖ ≤ (2 : ℝ) ^ (n + 1) := by
    rw [hn, zpow_neg, zpow_natCast, ← inv_pow, Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) hInv _
  simpa [norm_pow] using mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n.factorial)

/-- A real multiplier of temperate growth bounded below by one has a
reciprocal of temperate growth. -/
theorem hasTemperateGrowth_inv_of_one_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : f.HasTemperateGrowth) (h₁ : ∀ x, 1 ≤ f x) :
    Function.HasTemperateGrowth (fun x => (f x)⁻¹) := by
  have h : Function.HasTemperateGrowth ((fun y : ℝ => 1 / y) ∘ f) := by
    apply hf.comp' (t := Ioi (1 / 2 : ℝ))
    · rintro _ ⟨x, rfl⟩
      exact lt_of_lt_of_le (by norm_num) (h₁ x)
    · exact isOpen_Ioi.uniqueDiffOn
    · exact contDiffOn_const.div contDiffOn_id (fun x hx => ne_of_gt (lt_trans (by norm_num) hx))
    · intro N
      refine ⟨0, (N.factorial : ℝ) * 2 ^ (N + 1), by positivity, fun n hn x hx => ?_⟩
      rw [pow_zero, mul_one]
      exact (norm_iteratedFDerivWithin_one_div_le n hx).trans
        (mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hn))
          (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hn)) (by positivity) (by positivity))
  rwa [show (fun y : ℝ => 1 / y) ∘ f = (fun x => (f x)⁻¹) from
    funext fun x => one_div (f x)] at h

/-- The spatial Fourier frequency in one coordinate. -/
def spatialFrequency (j : Fin 3) : HilbertPhase →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).comp (WithLp.fstL 2 ℝ _ _)

/-- The real monomial corresponding to a spatial derivative. -/
def spatialMonomial (a : A) (ξ : HilbertPhase) : ℝ :=
  ∏ j : Fin 3, (2 * Real.pi * spatialFrequency j ξ) ^ a (Sum.inl j)

/-- The positive symbol of the sum of spatial derivative squares in the
Sobolev energy pairing. The order-zero summand is one. -/
def spatialEnergySymbol (N : ℕ) (ξ : HilbertPhase) : ℝ :=
  ∑ a : Ix (derivativeOrders N 0), spatialMonomial a.val ξ ^ 2

/-- The spatial energy symbol is at least one, because of its order-zero summand. -/
theorem one_le_spatialEnergySymbol (N : ℕ) (ξ : HilbertPhase) :
    1 ≤ spatialEnergySymbol N ξ := by
  let i : Ix (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩
  have h := Finset.single_le_sum (f := fun a : Ix (derivativeOrders N 0) =>
    spatialMonomial a.val ξ ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ i)
  simpa only [spatialEnergySymbol, i, spatialMonomial, Pi.zero_apply, pow_zero,
    Finset.prod_const_one, one_pow] using h

/-- The spatial energy symbol is a polynomial and has temperate growth. -/
theorem hasTemperateGrowth_spatialEnergySymbol (N : ℕ) :
    Function.HasTemperateGrowth (spatialEnergySymbol N) := by
  unfold spatialEnergySymbol
  apply Function.HasTemperateGrowth.sum
  intro a _
  apply Function.HasTemperateGrowth.pow
  have h : spatialMonomial a.val =
      ∏ j : Fin 3, fun ξ => (2 * Real.pi * spatialFrequency j ξ) ^ a.val (Sum.inl j) := by
    funext ξ
    rw [Finset.prod_apply]
    rfl
  rw [h]
  exact Finset.prod_induction _ Function.HasTemperateGrowth (fun _ _ h₁ h₂ => h₁.mul h₂)
    (Function.HasTemperateGrowth.const 1) (fun j _ =>
      ((Function.HasTemperateGrowth.const _).mul (spatialFrequency j).hasTemperateGrowth).pow _)

/-- The inverse multiplier sends a Schwartz physical test to the spatial
Sobolev energy test. -/
def spatialEnergyInverse (N : ℕ) : 𝓢(HilbertPhase, ℂ) →L[ℂ] 𝓢(HilbertPhase, ℂ) :=
  (fourierInvCLM ℂ _).comp
    ((SchwartzMap.smulLeftCLM ℂ (fun ξ => Complex.ofReal (spatialEnergySymbol N ξ)⁻¹)).comp
      (fourierCLM ℂ _))

/-- Applying the positive spatial symbol to the lifted test recovers the
Fourier transform of the physical test. -/
theorem spatialEnergyInverse_fourier (N : ℕ) (φ : 𝓢(HilbertPhase, ℂ)) (ξ : HilbertPhase) :
    (spatialEnergySymbol N ξ : ℂ) * 𝓕 (spatialEnergyInverse N φ) ξ = 𝓕 φ ξ := by
  have ht := hasTemperateGrowth_inv_of_one_le (hasTemperateGrowth_spatialEnergySymbol N)
    (one_le_spatialEnergySymbol N)
  have hC : Function.HasTemperateGrowth (fun x : HilbertPhase =>
      Complex.ofReal (spatialEnergySymbol N x)⁻¹) := Complex.ofRealCLM.hasTemperateGrowth.comp ht
  simp only [spatialEnergyInverse, ContinuousLinearMap.comp_apply, fourierInvCLM_apply,
    fourierCLM_apply, FourierTransform.fourier_fourierInv_eq]
  rw [SchwartzMap.smulLeftCLM_apply_apply hC]
  simp only [smul_eq_mul, Complex.ofReal_inv, ← mul_assoc]
  have hn : (spatialEnergySymbol N ξ : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (one_le_spatialEnergySymbol N ξ)).ne'
  rw [mul_inv_cancel₀ hn, one_mul]

end KineticTheory.Boltzmann.AMUXY.JFA
