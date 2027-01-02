import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.OscillationEstimate
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density
import PDEResLib.Toolkit.MeasureTheory.Lp.LpLimitUniqueness
import PDEResLib.Toolkit.MeasureTheory.Lp.ENNRealEstimates
import Mathlib.Topology.MetricSpace.HolderNorm
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals

/-!
# Hölder continuity of `W^{1,p}(E; F)` functions for `p > n`

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `F` a real Banach space and `n < p < ∞`, `1 ≤ p`. Morrey's inequality: every
`f ∈ W^{1,p}(E; F)` has a continuous representative `g` with

* `μ(B(x, r))^{1/p} ‖g x‖ ≤ ‖f‖_{Lᵖ(B(x, r))} + r (1 - n/p)⁻¹ ‖Df‖_{Lᵖ(B(x, r))}` for every ball,
  hence `‖g‖_∞ ≤ μ(B(0, 1))^{-1/p} (‖f‖_{Lᵖ} + (1 - n/p)⁻¹ ‖Df‖_{Lᵖ})`;
* `‖g x - g y‖ ≤ 3 μ(B(0, 1))^{-1/p} (1 - n/p)⁻¹ ‖x - y‖^{1 - n/p} ‖Df‖_{Lᵖ(B)}`, where `B` is the
  ball of radius `‖x - y‖` around the midpoint of `x` and `y`; hence `g` is Hölder continuous
  with exponent `1 - n/p` and `eHolderNorm (1 - n/p) g ≤ 3 μ(B(0, 1))^{-1/p} (1 - n/p)⁻¹ ‖Df‖_{Lᵖ}`.

Here `Df = weakFDeriv μ ⊤ f` is measured pointwise in the operator norm. The same holds on
`W₀^{1,p}(Ω; F)` for every open `Ω`, with norms over `Ω`, through the extension by zero.

## Main results

* `PDEResLib.MemWkp.exists_contDiff_tendsto`: approximation of `f ∈ W^{1,p}(E; F)` by `C¹_c`
  functions in the form `ψₖ → f`, `Dψₖ → Df` in `Lᵖ`.
* `PDEResLib.MemWkp.exists_continuous_ae_eq_estimates`: the continuous representative with the
  local sup and Hölder estimates (Morrey's inequality).
* `PDEResLib.MemWkp.exists_holderWith_ae_eq`: a representative which is `HolderWith` with exponent
  `1 - n/p` and bounded by `μ(B(0, 1))^{-1/p} (‖f‖_{Lᵖ} + (1 - n/p)⁻¹ ‖Df‖_{Lᵖ})`;
  the bound on Mathlib's `eHolderNorm` is `PDEResLib.MemWkp.exists_eHolderNorm_le`.
* `PDEResLib.MemWkp.eLpNorm_top_le`: `W^{1,p}(E; F) ⊆ L^∞(E; F)` with the explicit bound.
* `PDEResLib.MemWkp.tendsto_sub_div_rpow`, `PDEResLib.MemWkp.tendsto_secondDiff_div_rpow`: at
  every point, `‖g (x + h) - g x‖` and `‖g (x + h) + g (x - h) - 2 g x‖` are `o(‖h‖^{1 - n/p})`,
  since `‖Df‖_{Lᵖ(B(x, r))} → 0` as `r → 0` (`PDEResLib.tendsto_eLpNorm_restrict_ball`).
* `PDEResLib.MemWkpZero.exists_holderWith_ae_eq`, `PDEResLib.MemWkpZero.eLpNorm_top_le`: the same
  for `W₀^{1,p}(Ω; F)`, any open `Ω`.

## Implementation notes

* The estimates for `C¹` functions are in `Sobolev/Embeddings/Holder/OscillationEstimate.lean`. The
  sup bound applied to `ψₖ - ψₘ` and `LpCauchyLimit.exists_continuous_ae_eq_of_enorm_sub_le` give a
  continuous uniform limit which agrees a.e. with the `Lᵖ` limit `f`; the estimates pass to the
  limit since the `Lᵖ` norms over balls converge.
* Triangle inequalities for `Lᵖ` norms of operator-valued functions are taken through real-valued
  pointwise norms (`PDEResLib.eLpNorm_le_add_of_norm_le`).
* The Hölder exponent is `(1 - n/p).toNNReal` with `n / p.toReal`, as Mathlib's Hölder exponents
  are in `ℝ≥0`.
-/

open MeasureTheory Set Filter Topology Metric Module TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-- A pointwise triangle bound `‖u x‖ ≤ ‖v x‖ + ‖w x‖` gives `‖u‖_p ≤ ‖v‖_p + ‖w‖_p`
(`1 ≤ p`), for functions with values in possibly different normed groups. -/
theorem eLpNorm_le_add_of_norm_le {α G H₁ H₂ : Type*}
    [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup G]
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] {u : α → G} {v : α → H₁} {w : α → H₂}
    (hu : AEStronglyMeasurable u ν) (hv : AEStronglyMeasurable v ν) (hw : AEStronglyMeasurable w ν)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (h : ∀ x, ‖u x‖ ≤ ‖v x‖ + ‖w x‖) :
    eLpNorm u p ν ≤ eLpNorm v p ν + eLpNorm w p ν := by
  simpa using eLpNorm_le_of_ae_norm_le_add hp1 hu hv hw zero_le_one zero_le_one
    (.of_forall fun x ↦ by simpa using h x)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} {f : E → F}

/-! ### Approximation by `C¹_c` functions -/

/-- **Approximation in `W^{1,p}(E; F)`** (`1 ≤ p < ∞`): there are `ψₖ ∈ C¹_c(E; F)` with
`ψₖ → f` and `Dψₖ → Df` in `Lᵖ`, `Df = weakFDeriv μ ⊤ f`. -/
theorem MemWkp.exists_contDiff_tendsto (hf : MemWkp μ ⊤ p 1 f) (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) :
    ∃ ψ : ℕ → E → F, (∀ k, ContDiff ℝ 1 (ψ k)) ∧ (∀ k, HasCompactSupport (ψ k)) ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ ψ k x - f x) p μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ fderiv ℝ (ψ k) x - weakFDeriv μ ⊤ f x) p μ) atTop
        (𝓝 0) := by
  obtain ⟨φ, hφ⟩ := hf.exists_testFunction_tendsto hp1 hpt
  exact ⟨fun k ↦ φ k, fun k ↦ (φ k).contDiff.of_le (by exact_mod_cast le_top),
    fun k ↦ (φ k).hasCompactSupport,
    (hφ 0 zero_le_one).congr fun _ ↦ eLpNorm_iteratedFDeriv_zero_sub ..,
    (hφ 1 le_rfl).congr fun _ ↦ eLpNorm_iteratedFDeriv_one_sub ..⟩

/-! ### Morrey's inequality on `W^{1,p}(E; F)` -/

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Dividing by `μ(B(0, 1))^{1/p}`: `A X ≤ Y` gives `X ≤ μ(B(0, 1))^{-1/p} Y`. -/
theorem le_rpow_neg_mul_of_mul_le [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    {X Y : ℝ≥0∞} {P : ℝ}
    (h : μ (ball (0 : E) 1) ^ (1 / P) * X ≤ Y) : X ≤ μ (ball (0 : E) 1) ^ (-(1 / P)) * Y := by
  have hB1 : 0 < μ (ball (0 : E) 1) := measure_ball_pos μ 0 one_pos
  rwa [ENNReal.rpow_neg, ← ENNReal.mul_le_iff_le_inv
    (ENNReal.rpow_pos hB1 measure_ball_lt_top.ne).ne'
    (ENNReal.rpow_ne_top_of_ne_zero hB1.ne' measure_ball_lt_top.ne)]

/-- **Morrey's inequality on `W^{1,p}(E; F)`**, `n < p < ∞`, `1 ≤ p`: `f` has a continuous
representative `g` with the local sup bound
`μ(B(x, r))^{1/p} ‖g x‖ ≤ ‖f‖_{Lᵖ(B(x, r))} + r (1 - n/p)⁻¹ ‖Df‖_{Lᵖ(B(x, r))}` and the local
Hölder bound `‖g x - g y‖ ≤ 3 μ(B(0, 1))^{-1/p} (1 - n/p)⁻¹ ‖x - y‖^{1 - n/p} ‖Df‖_{Lᵖ(B)}`,
`B = B(midpoint x y, ‖x - y‖)`. -/
theorem MemWkp.exists_continuous_ae_eq_estimates (hf : MemWkp μ ⊤ p 1 f) (hp1 : 1 ≤ p)
    (hpt : p ≠ ⊤) (hnp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ g : E → F, Continuous g ∧ g =ᵐ[μ] f ∧
      (∀ x : E, ∀ r : ℝ, 0 < r → μ (ball x r) ^ (1 / p.toReal) * ‖g x‖ₑ ≤
        eLpNorm f p (μ.restrict (ball x r)) + ENNReal.ofReal r *
          ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ *
            eLpNorm (weakFDeriv μ ⊤ f) p (μ.restrict (ball x r))) ∧
      ∀ x y : E, ‖g x - g y‖ₑ ≤ 3 * μ (ball 0 1) ^ (-(1 / p.toReal)) *
        ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ *
          ENNReal.ofReal (‖x - y‖ ^ (1 - finrank ℝ E / p.toReal)) *
            eLpNorm (weakFDeriv μ ⊤ f) p (μ.restrict (ball (midpoint ℝ x y) ‖x - y‖)) := by
  obtain ⟨ψ, hψc, -, hψf, hψD⟩ := hf.exists_contDiff_tendsto hp1 hpt
  have : Fact (1 ≤ p) := ⟨hp1⟩
  set c := ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfL : MemLp f p μ := by simpa using (memWkp_one_iff.1 hf).1
  have hDfL : MemLp (weakFDeriv μ ⊤ f) p μ := by simpa using hf.memLp_weakFDeriv le_rfl
  have hB1 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hD S := tendsto_eLpNorm_of_tendsto_eLpNorm_sub (hDfL.mono_measure
    (Measure.restrict_le_self (s := S))) (tendsto_eLpNorm_mono_measure Measure.restrict_le_self hψD)
  obtain ⟨g, hgc, hgf, hg⟩ := LpCauchyLimit.exists_continuous_ae_eq_of_enorm_sub_le
    (zero_lt_one.trans_le hp1).ne' (fun k ↦ (hψc k).continuous) hψf
    (ENNReal.rpow_ne_top_of_ne_zero (y := -(1 / p.toReal)) hB1 measure_ball_lt_top.ne)
    (by simpa using hψf.add (ENNReal.Tendsto.const_mul hψD (.inr hct)))
    fun k m x ↦ le_rpow_neg_mul_of_mul_le <| by
      have h := enorm_le_of_ball (μ := μ) isOpen_univ ((hψc k).sub (hψc m)).contDiffOn one_pos
        (subset_univ _) hp1 hnp (x := x)
      rw [Measure.addHaar_ball_center, ENNReal.ofReal_one, one_mul, (funext fun y ↦ fderiv_fun_sub
        ((hψc k).differentiable one_ne_zero y) ((hψc m).differentiable one_ne_zero y) :
          fderiv ℝ (fun y ↦ ψ k y - ψ m y) = _)] at h
      refine h.trans ((add_le_add (eLpNorm_sub_le_of_le_measure hp1 Measure.restrict_le_self _ f _)
        (mul_le_mul_right (eLpNorm_sub_le_of_le_measure hp1 Measure.restrict_le_self _
          (weakFDeriv μ ⊤ f) _) c)).trans_eq ?_)
      ring
  refine ⟨g, hgc, hgf, fun x r hr ↦ ?_, fun x y ↦ ?_⟩
  · exact le_of_tendsto_of_tendsto' (ENNReal.Tendsto.const_mul (hg x).eNorm
      (.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne)))
      ((tendsto_eLpNorm_of_tendsto_eLpNorm_sub (hfL.mono_measure Measure.restrict_le_self)
        (tendsto_eLpNorm_mono_measure Measure.restrict_le_self hψf)).add
          (ENNReal.Tendsto.const_mul (hD _)
            (.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))))
      fun k ↦ enorm_le_of_ball isOpen_univ (hψc k).contDiffOn hr (subset_univ _) hp1 hnp
  · rcases subsingleton_or_nontrivial E with hE | hE
    · simp [Subsingleton.elim x y]
    have hK : 3 * μ (ball (0 : E) 1) ^ (-(1 / p.toReal)) ≠ ⊤ := ENNReal.mul_ne_top (by simp)
      (ENNReal.rpow_ne_top_of_ne_zero hB1 measure_ball_lt_top.ne)
    exact le_of_tendsto_of_tendsto' ((hg x).sub (hg y)).eNorm (ENNReal.Tendsto.const_mul (hD _)
      (.inr (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top)))
      fun k ↦ enorm_sub_le_of_ball isOpen_univ (hψc k).contDiffOn (subset_univ _) hp1 hnp

/-- **Morrey's inequality, global form**: for `f ∈ W^{1,p}(E; F)`, `n < p < ∞`, `1 ≤ p`, there is
a representative `g` which is Hölder continuous with exponent `1 - n/p`,
`HolderWith (3 μ(B(0, 1))^{-1/p} (1 - n/p)⁻¹ ‖Df‖_{Lᵖ}) (1 - n/p) g`, and bounded:
`‖g x‖ ≤ μ(B(0, 1))^{-1/p} (‖f‖_{Lᵖ} + (1 - n/p)⁻¹ ‖Df‖_{Lᵖ})`. -/
theorem MemWkp.exists_holderWith_ae_eq (hf : MemWkp μ ⊤ p 1 f) (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    (hnp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ g : E → F, g =ᵐ[μ] f ∧
      HolderWith (3 * μ (ball 0 1) ^ (-(1 / p.toReal)) *
        ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ *
          eLpNorm (weakIteratedFDeriv μ ⊤ 1 f) p μ).toNNReal
        (1 - finrank ℝ E / p.toReal).toNNReal g ∧
      ∀ x, ‖g x‖ₑ ≤ μ (ball 0 1) ^ (-(1 / p.toReal)) * (eLpNorm f p μ +
        ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ * eLpNorm (weakIteratedFDeriv μ ⊤ 1 f) p μ)
    := by
  obtain ⟨-, ha⟩ := exponent_bounds_of_lt hp1 hnp
  obtain ⟨g, -, hgf, hsup, hhol⟩ := hf.exists_continuous_ae_eq_estimates hp1 hpt hnp
  have hB1 : 0 < μ (ball (0 : E) 1) := measure_ball_pos μ 0 one_pos
  have hD : MemLp (weakIteratedFDeriv μ ⊤ 1 f) p μ := by
    simpa only [restrict_top_eq] using hf.memLp_weakIteratedFDeriv le_rfl
  have hDf := hD.eLpNorm_ne_top
  refine ⟨g, hgf, fun x y ↦ ?_, fun x ↦ le_rpow_neg_mul_of_mul_le ?_⟩
  · rw [eDist_eq_eNorm_sub, ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by simp) (ENNReal.rpow_ne_top_of_ne_zero hB1.ne'
        measure_ball_lt_top.ne)) ENNReal.ofReal_ne_top) hDf), Real.coe_toNNReal _ (by linarith),
      edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by linarith), dist_eq_norm]
    refine (hhol x y).trans ?_
    rw [← eLpNorm_weakFDeriv]
    calc _ ≤ 3 * μ (ball 0 1) ^ (-(1 / p.toReal)) * ENNReal.ofReal (1 - ↑(finrank ℝ E) /
          p.toReal)⁻¹ * ENNReal.ofReal (‖x - y‖ ^ (1 - ↑(finrank ℝ E) / p.toReal)) *
            eLpNorm (weakFDeriv μ ⊤ f) p μ := by
          gcongr
          exact Measure.restrict_le_self
      _ = _ := by ring
  · have h := hsup x 1 one_pos
    rw [Measure.addHaar_ball_center, ENNReal.ofReal_one, one_mul] at h
    refine h.trans (add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self) ?_)
    rw [← eLpNorm_weakFDeriv]
    gcongr
    exact Measure.restrict_le_self

/-- `W^{1,p}(E; F) ⊆ C^{0, 1 - n/p}(E; F)`: for `n < p < ∞`, `1 ≤ p`, every `f ∈ W^{1,p}(E; F)`
has a continuous representative with
`eHolderNorm (1 - n/p) g ≤ 3 μ(B(0, 1))^{-1/p} (1 - n/p)⁻¹ ‖Df‖_{Lᵖ}` (in particular
`MemHolder (1 - n/p) g`). -/
theorem MemWkp.exists_eHolderNorm_le (hf : MemWkp μ ⊤ p 1 f) (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    (hnp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ g : E → F, Continuous g ∧ g =ᵐ[μ] f ∧ MemHolder (1 - finrank ℝ E / p.toReal).toNNReal g ∧
      eHolderNorm (1 - finrank ℝ E / p.toReal).toNNReal g ≤ 3 * μ (ball 0 1) ^ (-(1 / p.toReal)) *
        ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ * eLpNorm (weakIteratedFDeriv μ ⊤ 1 f) p μ
    := by
  obtain ⟨-, ha⟩ := exponent_bounds_of_lt hp1 hnp
  obtain ⟨g, hgf, hg, -⟩ := hf.exists_holderWith_ae_eq hp1 hpt hnp
  refine ⟨g, hg.continuous (Real.toNNReal_pos.2 (by linarith)), hgf, hg.memHolder,
    hg.eHolderNorm_le.trans ENNReal.coe_toNNReal_le_self⟩

/-- **`W^{1,p}(E; F) ⊆ L^∞(E; F)`** for `n < p < ∞`, `1 ≤ p`:
`‖f‖_{L^∞} ≤ μ(B(0, 1))^{-1/p} (‖f‖_{Lᵖ} + (1 - n/p)⁻¹ ‖Df‖_{Lᵖ})`. -/
theorem MemWkp.eLpNorm_top_le (hf : MemWkp μ ⊤ p 1 f) (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    (hnp : (finrank ℝ E : ℝ≥0∞) < p) :
    eLpNorm f ⊤ μ ≤ μ (ball 0 1) ^ (-(1 / p.toReal)) * (eLpNorm f p μ +
      ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ *
        eLpNorm (weakIteratedFDeriv μ ⊤ 1 f) p μ) := by
  obtain ⟨g, hgf, -, hsup⟩ := hf.exists_holderWith_ae_eq hp1 hpt hnp
  rw [← eLpNorm_congr_ae hgf,
    eLpNorm_exponent_top (hf.memLp_top.aestronglyMeasurable.congr hgf.symm)]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall hsup)

/-! ### `W₀^{1,p}(Ω; F)` -/

section Zero

variable {Ω : Opens E}

/-- The extension by zero of `f ∈ W₀^{1,p}(Ω; F)` lies in `W^{1,p}(E; F)`, with the same `Lᵖ`
norms of the function and of its weak differential. -/
theorem MemWkpZero.memWkp_indicator_eLpNorm (hf : MemWkpZero μ Ω p 1 f) (hp1 : 1 ≤ p) :
    MemWkp μ ⊤ p 1 ((Ω : Set E).indicator f) ∧
      eLpNorm ((Ω : Set E).indicator f) p μ = eLpNorm f p (μ.restrict Ω) ∧
      eLpNorm (weakIteratedFDeriv μ ⊤ 1 ((Ω : Set E).indicator f)) p μ =
        eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have hΩ := Ω.isOpen.measurableSet.nullMeasurableSet (μ := μ)
  have hae := hf.weakIteratedFDeriv_indicator_ae_eq (Ω' := ⊤) le_top le_rfl
  rw [restrict_top_eq] at hae
  exact ⟨hf.memWkp_indicator le_top, eLpNorm_indicator_eq_eLpNorm_restrict hΩ,
    (eLpNorm_congr_ae hae).trans (eLpNorm_indicator_eq_eLpNorm_restrict (ε := E [×1]→L[ℝ] F) hΩ)⟩

/-- **Morrey's inequality on `W₀^{1,p}(Ω; F)`**, any open `Ω`, `n < p < ∞`, `1 ≤ p`: the extension
by zero of `f` has a representative `g` on `E` which is Hölder continuous with exponent `1 - n/p`
and constant `3 μ(B(0, 1))^{-1/p} (1 - n/p)⁻¹ ‖Df‖_{Lᵖ(Ω)}`, and bounded by
`μ(B(0, 1))^{-1/p} (‖f‖_{Lᵖ(Ω)} + (1 - n/p)⁻¹ ‖Df‖_{Lᵖ(Ω)})`. -/
theorem MemWkpZero.exists_holderWith_ae_eq (hf : MemWkpZero μ Ω p 1 f) (hp1 : 1 ≤ p)
    (hpt : p ≠ ⊤) (hnp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ g : E → F, g =ᵐ[μ] (Ω : Set E).indicator f ∧
      HolderWith (3 * μ (ball 0 1) ^ (-(1 / p.toReal)) *
        ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ *
          eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω)).toNNReal
        (1 - finrank ℝ E / p.toReal).toNNReal g ∧
      ∀ x, ‖g x‖ₑ ≤ μ (ball 0 1) ^ (-(1 / p.toReal)) * (eLpNorm f p (μ.restrict Ω) +
        ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ *
          eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω)) := by
  obtain ⟨hW, h0, h1⟩ := hf.memWkp_indicator_eLpNorm hp1
  rw [← h0, ← h1]
  exact hW.exists_holderWith_ae_eq hp1 hpt hnp

/-- **`W₀^{1,p}(Ω; F) ⊆ L^∞(Ω; F)`**, any open `Ω`, `n < p < ∞`, `1 ≤ p`:
`‖f‖_{L^∞(Ω)} ≤ μ(B(0, 1))^{-1/p} (‖f‖_{Lᵖ(Ω)} + (1 - n/p)⁻¹ ‖Df‖_{Lᵖ(Ω)})`. -/
theorem MemWkpZero.eLpNorm_top_le (hf : MemWkpZero μ Ω p 1 f) (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    (hnp : (finrank ℝ E : ℝ≥0∞) < p) :
    eLpNorm f ⊤ (μ.restrict Ω) ≤ μ (ball 0 1) ^ (-(1 / p.toReal)) *
      (eLpNorm f p (μ.restrict Ω) + ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ *
        eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω)) := by
  obtain ⟨hW, h0, h1⟩ := hf.memWkp_indicator_eLpNorm hp1
  rw [← h0, ← h1, ← eLpNorm_indicator_eq_eLpNorm_restrict
    Ω.isOpen.measurableSet.nullMeasurableSet]
  exact hW.eLpNorm_top_le hp1 hpt hnp

end Zero

/-! ### The local Hölder modulus is `o(‖h‖^{1 - n/p})` -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `c ‖h‖ → 0⁺` as `h → 0`, `h ≠ 0`, for `c > 0`. -/
theorem tendsto_const_mul_norm_nhdsNE_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun h : E ↦ c * ‖h‖) (𝓝[≠] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun h hh ↦
    mul_pos hc (norm_pos_iff.2 hh)⟩
  simpa using (tendsto_norm_nhdsNE_zero.mono_right nhdsWithin_le_nhds).const_mul c

/-- `Lᵖ` norms over shrinking balls tend to `0`: for `‖u‖_{Lᵖ} < ∞`, `0 < p < ∞`,
`‖u‖_{Lᵖ(B(x, r))} → 0` as `r → 0⁺`. -/
theorem tendsto_eLpNorm_restrict_ball [Nontrivial E] {G : Type*} [NormedAddCommGroup G]
    {u : E → G} (hu : eLpNorm u p μ ≠ ⊤) (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (x : E) :
    Tendsto (fun r : ℝ ↦ eLpNorm u p (μ.restrict (ball x r))) (𝓝[>] 0) (𝓝 0) := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hum := aestronglyMeasurable_of_eLpNorm_ne_top hu
  have hlin : ∫⁻ y, ‖u y‖ₑ ^ p.toReal ∂μ ≠ ⊤ :=
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hpt hu.lt_top).ne
  have h2 := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp
    (tendsto_setLIntegral_zero hlin (tendsto_measure_ball_nhdsGT_zero μ x))
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h2
  refine h2.congr fun r ↦ ?_
  simp [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (hum.mono_measure Measure.restrict_le_self)]

/-- **The Hölder modulus is `o(‖h‖^α)`**, `α = 1 - n/p`: for `f ∈ W^{1,p}(E; F)`, `n < p < ∞`,
`1 ≤ p`, and every continuous representative `g` of `f`,
`‖g (x + h) - g x‖ / ‖h‖^α → 0` as `h → 0`, `h ≠ 0`, at every point `x`. -/
theorem MemWkp.tendsto_sub_div_rpow (hf : MemWkp μ ⊤ p 1 f) (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    (hnp : (finrank ℝ E : ℝ≥0∞) < p) {g : E → F} (hgc : Continuous g) (hgf : g =ᵐ[μ] f)
    (x : E) :
    Tendsto (fun h : E ↦ ‖g (x + h) - g x‖ / ‖h‖ ^ (1 - finrank ℝ E / p.toReal)) (𝓝[≠] 0)
      (𝓝 0) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : ({0}ᶜ : Set E) = ∅ := by
      ext y; simp [Subsingleton.elim y 0]
    rw [this, nhdsWithin_empty]
    exact tendsto_bot
  obtain ⟨hq, ha⟩ := exponent_bounds_of_lt hp1 hnp
  obtain ⟨g', hg'c, hg'f, -, hhol⟩ := hf.exists_continuous_ae_eq_estimates hp1 hpt hnp
  have hgg : g = g' := (Continuous.ae_eq_iff_eq μ hgc hg'c).1 (hgf.trans hg'f.symm)
  subst hgg
  set α := 1 - finrank ℝ E / p.toReal
  set K := 3 * μ (ball (0 : E) 1) ^ (-(1 / p.toReal)) *
    ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹
  set L : ℝ → ℝ≥0∞ := fun r ↦ eLpNorm (weakFDeriv μ ⊤ f) p (μ.restrict (ball x r))
  have hB1 : 0 < μ (ball (0 : E) 1) := measure_ball_pos μ 0 one_pos
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
    (ENNReal.rpow_ne_top_of_ne_zero hB1.ne' measure_ball_lt_top.ne)) ENNReal.ofReal_ne_top
  have hDf : eLpNorm (weakFDeriv μ ⊤ f) p μ ≠ ⊤ := by
    simpa only [restrict_top_eq] using (hf.memLp_weakFDeriv le_rfl).eLpNorm_ne_top
  have hLt : ∀ r, L r ≠ ⊤ := fun r ↦
    ne_top_of_le_ne_top hDf (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hL := tendsto_eLpNorm_restrict_ball hDf (by positivity) hpt x
  have hlim : Tendsto (fun h : E ↦ (K * L (2 * ‖h‖)).toReal) (𝓝[≠] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul
      (hL.comp (tendsto_const_mul_norm_nhdsNE_zero (E := E) two_pos)) (Or.inr hKt)
    rw [mul_zero] at this
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  refine squeeze_zero' (Eventually.of_forall fun h ↦ by positivity) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  have hpos : 0 < ‖h‖ := norm_pos_iff.2 hh
  have hm : dist x (midpoint ℝ (x + h) x) = ‖h‖ / 2 := by
    rw [dist_right_midpoint, Real.norm_two, dist_eq_norm, add_sub_cancel_left]; ring
  have hsub : ball (midpoint ℝ (x + h) x) ‖h‖ ⊆ ball x (2 * ‖h‖) :=
    ball_subset_ball' (by rw [dist_comm, hm]; linarith)
  have h1 := hhol (x + h) x
  rw [add_sub_cancel_left] at h1
  have h2 : ‖g (x + h) - g x‖ₑ ≤ ENNReal.ofReal (‖h‖ ^ α) * (K * L (2 * ‖h‖)) := by
    refine h1.trans ?_
    calc _ = ENNReal.ofReal (‖h‖ ^ α) * (K * eLpNorm (weakFDeriv μ ⊤ f) p
          (μ.restrict (ball (midpoint ℝ (x + h) x) ‖h‖))) := by ring
      _ ≤ _ := by
          gcongr
          exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hKt (hLt _))) h2
  rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Second differences**: for `f ∈ W^{1,p}(E; F)`, `n < p < ∞`, `1 ≤ p`, and every continuous
representative `g` of `f`, `‖g (x + h) + g (x - h) - 2 g x‖ / ‖h‖^{1 - n/p} → 0` as `h → 0`,
`h ≠ 0`, at every point `x`. -/
theorem MemWkp.tendsto_secondDiff_div_rpow (hf : MemWkp μ ⊤ p 1 f) (hp1 : 1 ≤ p)
    (hpt : p ≠ ⊤) (hnp : (finrank ℝ E : ℝ≥0∞) < p) {g : E → F} (hgc : Continuous g)
    (hgf : g =ᵐ[μ] f) (x : E) :
    Tendsto (fun h : E ↦ ‖g (x + h) + g (x - h) - (2 : ℝ) • g x‖ /
      ‖h‖ ^ (1 - finrank ℝ E / p.toReal)) (𝓝[≠] 0) (𝓝 0) := by
  have h1 := hf.tendsto_sub_div_rpow hp1 hpt hnp hgc hgf x
  have hneg : Tendsto (fun h : E ↦ -h) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (continuous_neg (G := E)).tendsto 0))
        (eventually_mem_nhdsWithin.mono fun h hh ↦ neg_ne_zero.2 hh)
  have h2 := h1.comp hneg
  simp only [Function.comp_def, norm_neg, ← sub_eq_add_neg] at h2
  have h12 := h1.add h2
  rw [add_zero] at h12
  refine squeeze_zero (fun h ↦ by positivity) (fun h ↦ ?_) h12
  rw [← add_div]
  gcongr
  calc ‖g (x + h) + g (x - h) - (2 : ℝ) • g x‖ = ‖(g (x + h) - g x) + (g (x - h) - g x)‖ := by
        rw [two_smul]; congr 1; abel
    _ ≤ _ := norm_add_le _ _

end PDEResLib
