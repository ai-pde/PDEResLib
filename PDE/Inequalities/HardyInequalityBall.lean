import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hardy's inequality on `ℝᵈ` (`d ≥ 3`) for compactly supported `C¹` functions

For `u ∈ C¹_c(ℝᵈ)`, `d ≥ 3`, with `|x|² = ∑ᵢ xᵢ²` and `|∇u|² = ∑ᵢ (∂ᵢu)²`:

* `Hardy.integral_sq_div_normSq_le`: `u/|x| ∈ L²(ℝᵈ)` and
  `∫ u²/|x|² ≤ (2/(d−2))² ∫ |∇u|²` (the sharp Hardy inequality).
* `Hardy.hardy_ball_of_tsupport_subset`: the same on the Euclidean ball `B_r` for
  `u ∈ C¹` with `tsupport u ⊆ B_r`, in the form
  `∫_{B_r} u²/|x|² ≤ C_d ∫_{B_r} (|∇u|² + u²/r²)`, `C_d = 4/(d−2)²`.

**Proof.** For `ε > 0` the vector field `x ↦ x/(|x|²+ε)` is smooth with divergence
`((d−2)|x|² + dε)/(|x|²+ε)²`; integrating `u²` against it by parts (no boundary terms, `u` has
compact support) gives
`∫ ((d−2)|x|²+dε)/(|x|²+ε)² u² = −2 ∫ u (x·∇u)/(|x|²+ε)`, whence by Cauchy–Schwarz
`(d−2) I_ε ≤ 2 I_ε^{1/2} ‖∇u‖₂`, `I_ε = ∫ u²|x|²/(|x|²+ε)²`, so `I_ε ≤ (2/(d−2))² ‖∇u‖₂²`; Fatou's
lemma as `ε ↓ 0` gives the result.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

namespace Hardy

variable {d : ℕ}

/-- The Euclidean norm squared on `Fin d → ℝ`. -/
def normSq (x : Fin d → ℝ) : ℝ := ∑ j, x j ^ 2

/-- The Euclidean open ball of radius `r` about the origin in `Fin d → ℝ`. -/
def euclBall (d : ℕ) (r : ℝ) : Set (Fin d → ℝ) := {x | normSq x < r ^ 2}

/-- `|∇u|² = ∑ᵢ (∂ᵢu)²`. -/
noncomputable def gradSq (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ := ∑ i, (fderiv ℝ u x (Pi.single i 1)) ^ 2

theorem normSq_nonneg (x : Fin d → ℝ) : 0 ≤ normSq x := Finset.sum_nonneg fun j _ => sq_nonneg _

theorem gradSq_nonneg (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : 0 ≤ gradSq u x :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

theorem continuous_normSq : Continuous (normSq (d := d)) :=
  continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2

theorem normSq_eq_zero_iff (x : Fin d → ℝ) : normSq x = 0 ↔ x = 0 := by
  unfold normSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)]
  constructor
  · intro h; funext j; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (h j (Finset.mem_univ _))
  · intro h j _; rw [h]; simp

theorem hasCompactSupport_div_right {f g : (Fin d → ℝ) → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport fun x => f x / g x := by
  have : (fun x => f x / g x) = fun x => f x * (g x)⁻¹ := by funext x; rw [div_eq_mul_inv]
  rw [this]; exact hf.mul_right

theorem continuous_partial {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin d) :
    Continuous fun x => fderiv ℝ u x (Pi.single i 1) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem continuous_gradSq {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) : Continuous (gradSq u) :=
  continuous_finsetSum _ fun i _ => (continuous_partial hu i).pow 2

/-! ## The regularised vector field `x ↦ x/(|x|²+ε)` -/

/-- `ψ_ε,i (x) = xᵢ/(|x|²+ε)`. -/
noncomputable def psi (ε : ℝ) (i : Fin d) (x : Fin d → ℝ) : ℝ := x i / (normSq x + ε)

theorem normSq_add_pos {ε : ℝ} (hε : 0 < ε) (x : Fin d → ℝ) : 0 < normSq x + ε :=
  add_pos_of_nonneg_of_pos (normSq_nonneg x) hε

theorem continuous_psi {ε : ℝ} (hε : 0 < ε) (i : Fin d) : Continuous (psi ε i) :=
  (continuous_apply i).div (continuous_normSq.add continuous_const)
    fun x => (normSq_add_pos hε x).ne'

theorem hasFDerivAt_normSq_add (ε : ℝ) (x : Fin d → ℝ) :
    HasFDerivAt (fun y : Fin d → ℝ => normSq y + ε)
      (∑ j, ((2 : ℕ) • x j ^ (2 - 1)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j)) x := by
  have := HasFDerivAt.sum (u := Finset.univ) (fun j _ => (hasFDerivAt_apply (𝕜 := ℝ) j x).pow 2)
  have h' := this.add_const ε
  refine h'.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp [normSq, Finset.sum_apply]

/-- The partial derivative `∂ᵢ ψ_ε,i (x) = ((|x|²+ε) − 2xᵢ²)/(|x|²+ε)²`. -/
theorem fderiv_psi_apply {ε : ℝ} (hε : 0 < ε) (i : Fin d) (x : Fin d → ℝ) :
    fderiv ℝ (psi ε i) x (Pi.single i 1) = ((normSq x + ε) - 2 * x i ^ 2) / (normSq x + ε) ^ 2 := by
  have h1 : HasFDerivAt (fun y : Fin d → ℝ => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x :=
    hasFDerivAt_apply (𝕜 := ℝ) i x
  have h2 := hasFDerivAt_normSq_add ε x
  have hne : normSq x + ε ≠ 0 := (normSq_add_pos hε x).ne'
  have h3 := (hasFDerivAt_inv hne).comp x h2
  have h4 := h1.mul h3
  have h5 : HasFDerivAt (psi ε i) _ x :=
    h4.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [psi, div_eq_mul_inv])
  rw [h5.fderiv]
  simp [Pi.single_apply, normSq]
  field_simp
  ring

theorem differentiable_psi {ε : ℝ} (hε : 0 < ε) (i : Fin d) : Differentiable ℝ (psi ε i) := by
  intro x
  have h1 : HasFDerivAt (fun y : Fin d → ℝ => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x :=
    hasFDerivAt_apply (𝕜 := ℝ) i x
  have h2 := hasFDerivAt_normSq_add ε x
  have hne : normSq x + ε ≠ 0 := (normSq_add_pos hε x).ne'
  have h4 := h1.mul ((hasFDerivAt_inv hne).comp x h2)
  exact (h4.congr_of_eventuallyEq (Eventually.of_forall fun y => by
    simp [psi, div_eq_mul_inv])).differentiableAt

/-- The divergence `∑ᵢ ∂ᵢψ_ε,i (x) = ((d−2)|x|² + dε)/(|x|²+ε)²`. -/
theorem sum_fderiv_psi {ε : ℝ} (hε : 0 < ε) (x : Fin d → ℝ) :
    ∑ i, fderiv ℝ (psi ε i) x (Pi.single i 1)
      = (((d : ℝ) - 2) * normSq x + d * ε) / (normSq x + ε) ^ 2 := by
  simp_rw [fderiv_psi_apply hε]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  congr 1
  unfold normSq
  ring

theorem fderiv_sq_apply {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (x v : Fin d → ℝ) :
    fderiv ℝ (fun y => u y ^ 2) x v = 2 * u x * fderiv ℝ u x v := by
  rw [((hu.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv]
  simp

/-! ## The regularised integral identity -/

/-- `∫ ((d−2)|x|²+dε)/(|x|²+ε)² u² = −∫ 2u (x·∇u)/(|x|²+ε)` for `u ∈ C¹_c`. -/
theorem integral_identity {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x, (((d : ℝ) - 2) * normSq x + d * ε) / (normSq x + ε) ^ 2 * u x ^ 2
      = - ∫ x, 2 * u x * (∑ i, x i * fderiv ℝ u x (Pi.single i 1)) / (normSq x + ε) := by
  have hu2 : ContDiff ℝ 1 fun y => u y ^ 2 := hu.pow 2
  have hu2c : HasCompactSupport fun y => u y ^ 2 := by
    have : (fun y => u y ^ 2) = fun y => u y * u y := by funext y; ring
    rw [this]; exact huc.mul_left
  have hint : ∀ g : (Fin d → ℝ) → ℝ, Continuous g →
      Integrable (fun x => u x ^ 2 * g x) volume := fun g hg =>
    ((hu.continuous.pow 2).mul hg).integrable_of_hasCompactSupport hu2c.mul_right
  have hDpsi_cont : ∀ i : Fin d, Continuous fun x => fderiv ℝ (psi ε i) x (Pi.single i 1) := by
    intro i
    simp_rw [fderiv_psi_apply hε]
    exact ((continuous_normSq.add continuous_const).sub
      (continuous_const.mul ((continuous_apply i).pow 2))).div
      ((continuous_normSq.add continuous_const).pow 2) fun x =>
        pow_ne_zero _ (normSq_add_pos hε x).ne'
  have hint2 : ∀ i : Fin d, Integrable
      (fun x => (2 * u x * fderiv ℝ u x (Pi.single i 1)) * psi ε i x) volume := by
    intro i
    have hcont : Continuous fun x => (2 * u x * fderiv ℝ u x (Pi.single i 1)) * psi ε i x :=
      ((continuous_const.mul hu.continuous).mul (continuous_partial hu i)).mul (continuous_psi hε i)
    have hcs : HasCompactSupport fun x => (2 * u x * fderiv ℝ u x (Pi.single i 1)) * psi ε i x := by
      have h1 : HasCompactSupport fun x => 2 * u x := huc.mul_left
      exact (h1.mul_right).mul_right
    exact hcont.integrable_of_hasCompactSupport hcs
  -- integration by parts in each direction
  have hibp : ∀ i : Fin d, ∫ x, u x ^ 2 * fderiv ℝ (psi ε i) x (Pi.single i 1)
      = - ∫ x, (2 * u x * fderiv ℝ u x (Pi.single i 1)) * psi ε i x := by
    intro i
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun y => u y ^ 2) (g := psi ε i) (v := Pi.single i 1) ?_ ?_ ?_ ?_ ?_
    · rw [h]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [fderiv_sq_apply hu]
    · refine (hint2 i).congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [fderiv_sq_apply hu]
    · exact hint _ (hDpsi_cont i)
    · exact hint _ (continuous_psi hε i)
    · exact fun x _ => (hu2.differentiable one_ne_zero x)
    · exact fun x _ => (differentiable_psi hε i x)
  calc ∫ x, (((d : ℝ) - 2) * normSq x + d * ε) / (normSq x + ε) ^ 2 * u x ^ 2
      = ∫ x, u x ^ 2 * ∑ i, fderiv ℝ (psi ε i) x (Pi.single i 1) := by
        congr 1; funext x; rw [sum_fderiv_psi hε]; ring
    _ = ∑ i, ∫ x, u x ^ 2 * fderiv ℝ (psi ε i) x (Pi.single i 1) := by
        simp_rw [Finset.mul_sum]
        exact integral_finsetSum _ fun i _ => hint _ (hDpsi_cont i)
    _ = ∑ i, -∫ x, (2 * u x * fderiv ℝ u x (Pi.single i 1)) * psi ε i x :=
        Finset.sum_congr rfl fun i _ => hibp i
    _ = -∫ x, ∑ i, (2 * u x * fderiv ℝ u x (Pi.single i 1)) * psi ε i x := by
        rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => hint2 i]
    _ = -∫ x, 2 * u x * (∑ i, x i * fderiv ℝ u x (Pi.single i 1)) / (normSq x + ε) := by
        refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x => ?_))
        dsimp only
        simp only [psi]
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-! ## The regularised Hardy estimate -/

/-- `I_ε ≤ (2/(d−2))² ∫ |∇u|²`, where `I_ε = ∫ u²|x|²/(|x|²+ε)²`, for `u ∈ C¹_c`, `d ≥ 3`. -/
theorem integral_reg_le (hd : 3 ≤ d) {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, u x ^ 2 * normSq x / (normSq x + ε) ^ 2 ≤ (2 / ((d : ℝ) - 2)) ^ 2 * ∫ x, gradSq u x := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have hu2c : HasCompactSupport fun y => u y ^ 2 := by
    have : (fun y => u y ^ 2) = fun y => u y * u y := by funext y; ring
    rw [this]; exact huc.mul_left
  have hint : ∀ g : (Fin d → ℝ) → ℝ, Continuous g →
      Integrable (fun x => u x ^ 2 * g x) volume := fun g hg =>
    ((hu.continuous.pow 2).mul hg).integrable_of_hasCompactSupport hu2c.mul_right
  have hSε : ∀ x : Fin d → ℝ, 0 < normSq x + ε := normSq_add_pos hε
  set I : ℝ := ∫ x, u x ^ 2 * normSq x / (normSq x + ε) ^ 2 with hI
  set Gsq : ℝ := ∫ x, gradSq u x with hGsq
  have hGsq_nn : 0 ≤ Gsq := integral_nonneg fun x => gradSq_nonneg u x
  have hI_nn : 0 ≤ I := integral_nonneg fun x =>
    div_nonneg (mul_nonneg (sq_nonneg _) (normSq_nonneg x)) (sq_nonneg _)
  -- the weight integrand continuity
  have hw_cont : Continuous fun x => normSq x / (normSq x + ε) ^ 2 :=
    continuous_normSq.div ((continuous_normSq.add continuous_const).pow 2) fun x =>
      pow_ne_zero _ (hSε x).ne'
  have hw2_cont : Continuous fun x => (((d : ℝ) - 2) * normSq x + d * ε) / (normSq x + ε) ^ 2 :=
    ((continuous_const.mul continuous_normSq).add continuous_const).div
      ((continuous_normSq.add continuous_const).pow 2) fun x => pow_ne_zero _ (hSε x).ne'
  -- Step 1: `(d − 2) I ≤ J`
  have step1 : ((d : ℝ) - 2) * I ≤
      ∫ x, (((d : ℝ) - 2) * normSq x + d * ε) / (normSq x + ε) ^ 2 * u x ^ 2 := by
    rw [hI, ← integral_const_mul]
    refine integral_mono ?_ ?_ fun x => ?_
    · have := (hint _ hw_cont).const_mul ((d : ℝ) - 2)
      refine this.congr (Eventually.of_forall fun x => ?_)
      dsimp only; ring
    · have := hint _ hw2_cont
      refine this.congr (Eventually.of_forall fun x => ?_)
      dsimp only; ring
    · dsimp only
      have hpos : 0 ≤ (d : ℝ) * ε * u x ^ 2 / (normSq x + ε) ^ 2 := by positivity
      have : (((d : ℝ) - 2) * normSq x + d * ε) / (normSq x + ε) ^ 2 * u x ^ 2
          = ((d : ℝ) - 2) * (u x ^ 2 * normSq x / (normSq x + ε) ^ 2)
            + (d : ℝ) * ε * u x ^ 2 / (normSq x + ε) ^ 2 := by ring
      rw [this]; linarith
  -- Step 2: `J ≤ 2 ∫ f g` with `f = |u|√|x|²/(|x|²+ε)`, `g = √|∇u|²`
  set f : (Fin d → ℝ) → ℝ := fun x => |u x| * Real.sqrt (normSq x) / (normSq x + ε) with hf
  set g : (Fin d → ℝ) → ℝ := fun x => Real.sqrt (gradSq u x) with hg
  have hf_cont : Continuous f :=
    (hu.continuous.abs.mul (continuous_normSq.sqrt)).div (continuous_normSq.add continuous_const)
      fun x => (hSε x).ne'
  have hg_cont : Continuous g := (continuous_gradSq hu).sqrt
  have hf_cs : HasCompactSupport f := by
    have h1 : HasCompactSupport fun x => |u x| := huc.abs
    exact (h1.mul_right).mul_right
  have hf_nn : ∀ x, 0 ≤ f x := fun x =>
    div_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (hSε x).le
  have hg_nn : ∀ x, 0 ≤ g x := fun x => Real.sqrt_nonneg _
  have hCS : ∀ x, |∑ i, x i * fderiv ℝ u x (Pi.single i 1)| ≤
      Real.sqrt (normSq x) * Real.sqrt (gradSq u x) := by
    intro x
    rw [← Real.sqrt_mul (normSq_nonneg x)]
    refine Real.abs_le_sqrt ?_
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have step2 : ∫ x, (((d : ℝ) - 2) * normSq x + d * ε) / (normSq x + ε) ^ 2 * u x ^ 2
      ≤ 2 * ∫ x, f x * g x := by
    rw [integral_identity hu huc hε, ← integral_const_mul]
    have hh_int : Integrable (fun x => 2 * u x * (∑ i, x i * fderiv ℝ u x (Pi.single i 1))
        / (normSq x + ε)) volume := by
      have hcont : Continuous fun x => 2 * u x * (∑ i, x i * fderiv ℝ u x (Pi.single i 1))
          / (normSq x + ε) :=
        ((continuous_const.mul hu.continuous).mul (continuous_finsetSum _ fun i _ =>
          (continuous_apply i).mul (continuous_partial hu i))).div
          (continuous_normSq.add continuous_const) fun x => (hSε x).ne'
      have hcs : HasCompactSupport fun x => 2 * u x * (∑ i, x i * fderiv ℝ u x (Pi.single i 1))
          / (normSq x + ε) := by
        have h1 : HasCompactSupport fun x => 2 * u x := huc.mul_left
        exact hasCompactSupport_div_right (h1.mul_right)
      exact hcont.integrable_of_hasCompactSupport hcs
    calc -∫ x, 2 * u x * (∑ i, x i * fderiv ℝ u x (Pi.single i 1)) / (normSq x + ε)
        ≤ |∫ x, 2 * u x * (∑ i, x i * fderiv ℝ u x (Pi.single i 1)) / (normSq x + ε)| :=
          neg_le_abs _
      _ ≤ ∫ x, |2 * u x * (∑ i, x i * fderiv ℝ u x (Pi.single i 1)) / (normSq x + ε)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, 2 * (f x * g x) := by
          refine integral_mono hh_int.abs ((hf_cont.mul hg_cont).integrable_of_hasCompactSupport
            hf_cs.mul_right |>.const_mul 2) fun x => ?_
          dsimp only
          rw [abs_div, abs_of_pos (hSε x), abs_mul, abs_mul, abs_two, div_eq_mul_inv, hf, hg]
          have := hCS x
          have hinv : 0 ≤ (normSq x + ε)⁻¹ := inv_nonneg.mpr (hSε x).le
          calc 2 * |u x| * |∑ i, x i * fderiv ℝ u x (Pi.single i 1)| * (normSq x + ε)⁻¹
              ≤ 2 * |u x| * (Real.sqrt (normSq x) * Real.sqrt (gradSq u x)) * (normSq x + ε)⁻¹ := by
                gcongr
            _ = 2 * (|u x| * Real.sqrt (normSq x) / (normSq x + ε) * Real.sqrt (gradSq u x)) := by
                ring
  -- Step 3: Cauchy–Schwarz
  have h22 : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hf_L2 : MemLp f (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]; exact hf_cont.memLp_of_hasCompactSupport hf_cs
  have hg_L2 : MemLp g (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]
    have hgs : HasCompactSupport g := by
      have : g = fun x => Real.sqrt (gradSq u x) := rfl
      rw [this]
      refine HasCompactSupport.comp_left (g := Real.sqrt) ?_ Real.sqrt_zero
      -- gradSq u has compact support
      refine (huc.fderiv (𝕜 := ℝ)).comp_left (g := fun T : (Fin d → ℝ) →L[ℝ] ℝ =>
        ∑ i, (T (Pi.single i 1)) ^ 2) ?_
      simp
    exact hg_cont.memLp_of_hasCompactSupport hgs
  have step3 : ∫ x, f x * g x ≤ Real.sqrt I * Real.sqrt Gsq := by
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) h22
      (Eventually.of_forall hf_nn) (Eventually.of_forall hg_nn) hf_L2 hg_L2
    have hf2 : ∀ x, f x ^ (2 : ℝ) = u x ^ 2 * normSq x / (normSq x + ε) ^ 2 := by
      intro x
      rw [Real.rpow_two, hf]
      dsimp only
      rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt (normSq_nonneg x)]
    have hg2 : ∀ x, g x ^ (2 : ℝ) = gradSq u x := by
      intro x
      rw [Real.rpow_two, hg]
      dsimp only
      rw [Real.sq_sqrt (gradSq_nonneg u x)]
    simp only [hf2, hg2] at hH
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    exact hH
  -- conclude
  have hkey : ((d : ℝ) - 2) * I ≤ 2 * (Real.sqrt I * Real.sqrt Gsq) :=
    step1.trans (step2.trans (mul_le_mul_of_nonneg_left step3 (by norm_num)))
  rcases eq_or_lt_of_le hI_nn with hI0 | hIpos
  · rw [← hI0]; positivity
  · have hsI : 0 < Real.sqrt I := Real.sqrt_pos.mpr hIpos
    have hI_eq : I = Real.sqrt I * Real.sqrt I := (Real.mul_self_sqrt hI_nn).symm
    have h1 : ((d : ℝ) - 2) * Real.sqrt I ≤ 2 * Real.sqrt Gsq := by
      have := hkey
      rw [hI_eq] at this
      have h' : ((d : ℝ) - 2) * Real.sqrt I * Real.sqrt I ≤ 2 * Real.sqrt Gsq * Real.sqrt I := by
        nlinarith
      exact le_of_mul_le_mul_right h' hsI
    have h2 : Real.sqrt I ≤ 2 / ((d : ℝ) - 2) * Real.sqrt Gsq := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd2]; linarith
    have h3 : Real.sqrt I ^ 2 ≤ (2 / ((d : ℝ) - 2) * Real.sqrt Gsq) ^ 2 :=
      pow_le_pow_left₀ hsI.le h2 2
    rw [Real.sq_sqrt hI_nn, mul_pow, Real.sq_sqrt hGsq_nn] at h3
    exact h3

/-! ## Hardy's inequality -/

/-- **Hardy's inequality on `ℝᵈ`, `d ≥ 3`, for `u ∈ C¹_c(ℝᵈ)`**: `u/|x| ∈ L²` (i.e. `u²/|x|²` is
integrable) and `∫ u²/|x|² ≤ (2/(d−2))² ∫ |∇u|²`. -/
theorem integral_sq_div_normSq_le (hd : 3 ≤ d) {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) :
    Integrable (fun x => u x ^ 2 / normSq x) volume ∧
      ∫ x, u x ^ 2 / normSq x ≤ (2 / ((d : ℝ) - 2)) ^ 2 * ∫ x, gradSq u x := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set C : ℝ := (2 / ((d : ℝ) - 2)) ^ 2 * ∫ x, gradSq u x with hC
  have hC_nn : 0 ≤ C := mul_nonneg (sq_nonneg _) (integral_nonneg fun x => gradSq_nonneg u x)
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hε
  have hε_pos : ∀ k, 0 < ε k := fun k => by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set F : ℕ → (Fin d → ℝ) → ℝ≥0∞ :=
    fun k x => ENNReal.ofReal (u x ^ 2 * normSq x / (normSq x + ε k) ^ 2) with hF
  have hu2c : HasCompactSupport fun y => u y ^ 2 := by
    have : (fun y => u y ^ 2) = fun y => u y * u y := by funext y; ring
    rw [this]; exact huc.mul_left
  have hF_meas : ∀ k, Measurable (F k) := fun k =>
    ENNReal.measurable_ofReal.comp (((hu.continuous.pow 2).mul continuous_normSq).div
      ((continuous_normSq.add continuous_const).pow 2) fun x =>
        pow_ne_zero _ (normSq_add_pos (hε_pos k) x).ne').measurable
  have hmeas : Measurable fun x => u x ^ 2 / normSq x :=
    (hu.continuous.pow 2).measurable.div continuous_normSq.measurable
  -- pointwise convergence
  have hlim : ∀ x, Tendsto (fun k => F k x) atTop (𝓝 (ENNReal.ofReal (u x ^ 2 / normSq x))) := by
    intro x
    by_cases hS : normSq x = 0
    · have : ∀ k, F k x = 0 := fun k => by simp [hF, hS]
      simp only [this, hS, div_zero, ENNReal.ofReal_zero]
      exact tendsto_const_nhds
    · have hSpos : 0 < normSq x := lt_of_le_of_ne (normSq_nonneg x) (Ne.symm hS)
      have hreal : Tendsto (fun k => u x ^ 2 * normSq x / (normSq x + ε k) ^ 2) atTop
          (𝓝 (u x ^ 2 / normSq x)) := by
        have h1 : Tendsto (fun k => (normSq x + ε k) ^ 2) atTop (𝓝 ((normSq x + 0) ^ 2)) :=
          (tendsto_const_nhds.add hε_lim).pow 2
        have h2 := (tendsto_const_nhds (x := u x ^ 2 * normSq x)).div h1
          (by rw [add_zero]; exact pow_ne_zero _ hS)
        rw [add_zero] at h2
        have h3 : (fun k => u x ^ 2 * normSq x / (normSq x + ε k) ^ 2)
            = ((fun _ => u x ^ 2 * normSq x) / fun k => (normSq x + ε k) ^ 2) := by
          funext k; rfl
        have h4 : u x ^ 2 / normSq x = u x ^ 2 * normSq x / normSq x ^ 2 := by
          field_simp
        rw [h3, h4]; exact h2
      exact (ENNReal.continuous_ofReal.tendsto _).comp hreal
  -- Fatou
  have hF_int : ∀ k, Integrable (fun x => u x ^ 2 * normSq x / (normSq x + ε k) ^ 2) volume := by
    intro k
    have hcont : Continuous fun x => u x ^ 2 * normSq x / (normSq x + ε k) ^ 2 :=
      ((hu.continuous.pow 2).mul continuous_normSq).div
        ((continuous_normSq.add continuous_const).pow 2) fun x =>
          pow_ne_zero _ (normSq_add_pos (hε_pos k) x).ne'
    exact hcont.integrable_of_hasCompactSupport (hasCompactSupport_div_right hu2c.mul_right)
  have hF_le : ∀ k, ∫⁻ x, F k x ≤ ENNReal.ofReal C := by
    intro k
    rw [hF]
    dsimp only
    rw [← ofReal_integral_eq_lintegral_ofReal (hF_int k) (Eventually.of_forall fun x =>
      div_nonneg (mul_nonneg (sq_nonneg _) (normSq_nonneg x)) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (integral_reg_le hd hu huc (hε_pos k))
  have hFatou : ∫⁻ x, ENNReal.ofReal (u x ^ 2 / normSq x) ≤ ENNReal.ofReal C := by
    calc ∫⁻ x, ENNReal.ofReal (u x ^ 2 / normSq x)
        = ∫⁻ x, liminf (fun k => F k x) atTop := by
          refine lintegral_congr fun x => ?_
          rw [(hlim x).liminf_eq]
      _ ≤ liminf (fun k => ∫⁻ x, F k x) atTop := lintegral_liminf_le hF_meas
      _ ≤ ENNReal.ofReal C := liminf_le_of_frequently_le' (Frequently.of_forall hF_le)
  have hnn : ∀ x, 0 ≤ u x ^ 2 / normSq x := fun x => div_nonneg (sq_nonneg _) (normSq_nonneg x)
  have hint : Integrable (fun x => u x ^ 2 / normSq x) volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ x, ‖u x ^ 2 / normSq x‖ₑ = ∫⁻ x, ENNReal.ofReal (u x ^ 2 / normSq x) := by
          refine lintegral_congr fun x => ?_
          rw [Real.enorm_of_nonneg (hnn x)]
      _ ≤ ENNReal.ofReal C := hFatou
      _ < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)
  rw [← this] at hFatou
  exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp hFatou

/-- **Hardy's inequality on the Euclidean ball `B_r`, `d ≥ 3`, for `u ∈ C¹` supported in `B_r`**:
`u/|x| ∈ L²(B_r)` and `∫_{B_r} u²/|x|² ≤ C_d ∫_{B_r} (|∇u|² + u²/r²)` with `C_d = 4/(d−2)²`. -/
theorem hardy_ball_of_tsupport_subset (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (hsupp : tsupport u ⊆ euclBall d r) :
    MemLp (fun x => u x / Real.sqrt (normSq x)) 2 (volume.restrict (euclBall d r)) ∧
      ∫ x in euclBall d r, u x ^ 2 / normSq x
        ≤ (4 / ((d : ℝ) - 2) ^ 2) * ∫ x in euclBall d r, (gradSq u x + u x ^ 2 / r ^ 2) := by
  obtain ⟨hint, hineq⟩ := integral_sq_div_normSq_le hd hu huc
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : ∀ x, (u x / Real.sqrt (normSq x)) ^ 2 = u x ^ 2 / normSq x := fun x => by
    rw [div_pow, Real.sq_sqrt (normSq_nonneg x)]
  refine ⟨?_, ?_⟩
  · have hmeas : AEStronglyMeasurable (fun x => u x / Real.sqrt (normSq x))
        (volume.restrict (euclBall d r)) :=
      (hu.continuous.measurable.div (continuous_normSq.sqrt.measurable)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hmeas]
    simp_rw [hsq]
    exact hint.mono_measure Measure.restrict_le_self
  · have hzero : ∀ x, x ∉ euclBall d r → u x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)
    have e1 : ∫ x in euclBall d r, u x ^ 2 / normSq x = ∫ x, u x ^ 2 / normSq x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hzero x hx]; simp
    have e2 : ∫ x in euclBall d r, gradSq u x = ∫ x, gradSq u x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have hx' : x ∉ tsupport u := fun h => hx (hsupp h)
      simp [gradSq, fderiv_of_notMem_tsupport ℝ hx']
    have hgrad_int : IntegrableOn (gradSq u) (euclBall d r) volume := by
      refine Integrable.mono_measure ?_ Measure.restrict_le_self
      refine (continuous_gradSq hu).integrable_of_hasCompactSupport ?_
      refine (huc.fderiv (𝕜 := ℝ)).comp_left (g := fun T : (Fin d → ℝ) →L[ℝ] ℝ =>
        ∑ i, (T (Pi.single i 1)) ^ 2) ?_
      simp
    have hu2_int : IntegrableOn (fun x => u x ^ 2 / r ^ 2) (euclBall d r) volume := by
      refine Integrable.mono_measure ?_ Measure.restrict_le_self
      have hu2c : HasCompactSupport fun y => u y ^ 2 := by
        have : (fun y => u y ^ 2) = fun y => u y * u y := by funext y; ring
        rw [this]; exact huc.mul_left
      exact ((hu.continuous.pow 2).div_const _).integrable_of_hasCompactSupport
        (hasCompactSupport_div_right hu2c)
    have hC : (4 / ((d : ℝ) - 2) ^ 2) = (2 / ((d : ℝ) - 2)) ^ 2 := by rw [div_pow]; norm_num
    rw [e1, hC, integral_add hgrad_int hu2_int, e2]
    have h5 : (∫ x, gradSq u x) ≤ (∫ x, gradSq u x) + ∫ x in euclBall d r, u x ^ 2 / r ^ 2 :=
      le_add_of_nonneg_right (integral_nonneg fun x => by positivity)
    have h6 : (2 / ((d : ℝ) - 2)) ^ 2 * ∫ x, gradSq u x
        ≤ (2 / ((d : ℝ) - 2)) ^ 2 * ((∫ x, gradSq u x) + ∫ x in euclBall d r, u x ^ 2 / r ^ 2) :=
      mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
    exact hineq.trans h6

end Hardy
