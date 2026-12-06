import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Weak derivatives in one dimension: the Heaviside function

The Heaviside function `1_{(c, ∞)}` on `ℝ` has no weak derivative
(`PDEResLib.HasWeakLineDeriv volume Ω u 1 g`, `Ω : Opens ℝ`, direction `1`) on any open set
containing the jump `c`.

## Main results

* `PDEResLib.integral_Ioi_deriv_eq_neg`: `∫_{(c, ∞)} φ' = -φ(c)` for `φ ∈ C¹_c(ℝ; G)`.
* `PDEResLib.not_hasWeakLineDeriv_indicator_Ioi`: **the Heaviside function has no weak
  derivative** on an open set containing `c`: testing against bumps `φₙ` concentrating at `c`
  gives `∫ φₙ g = φₙ(c) = 1`, while `∫ φₙ g → 0` by dominated convergence.

General jumps `G + 1_{(c, ∞)} F` (`PDEResLib.not_hasWeakLineDeriv_of_jump`) and the sign function
(`PDEResLib.not_hasWeakLineDeriv_sign`) reduce to this case by the product rule with a `C¹`
multiplier; they are in `Sobolev/Embeddings/Representatives/OneDimensional.lean`.
-/

open MeasureTheory TopologicalSpace Filter Topology Set Metric
open scoped ENNReal ContDiff

noncomputable section

namespace PDEResLib

/-- `∫_{(c, ∞)} φ' = -φ(c)` for `φ ∈ C¹_c(ℝ)`. -/
theorem integral_Ioi_deriv_eq_neg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {φ : ℝ → G} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (c : ℝ) :
    ∫ x in Ioi c, deriv φ x = -φ c := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := c) (m := 0)
    (fun x _ => (hφ.differentiable one_ne_zero x).hasDerivAt)
    ((hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv).integrableOn
    (hc.is_zero_at_infty.mono_left atTop_le_cocompact)
  rw [h, zero_sub]

/-- **The Heaviside function has no weak derivative** on an open set containing the jump. -/
theorem not_hasWeakLineDeriv_indicator_Ioi {Ω : Opens ℝ} {c : ℝ} (hc : c ∈ Ω) (g : ℝ → ℝ) :
    ¬ HasWeakLineDeriv volume Ω ((Ioi c).indicator fun _ => (1 : ℝ)) 1 g := by
  intro h
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 Ω.isOpen c hc
  have hKΩ : closedBall c (r / 2) ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hsub
  have hgK : IntegrableOn g (closedBall c (r / 2)) :=
    h.2.1.integrableOn_compact_subset hKΩ (isCompact_closedBall _ _)
  let φ : ℕ → ContDiffBump c := fun n =>
    ⟨r / (4 * (n + 1)), r / (2 * (n + 1)), by positivity, by
      apply div_lt_div_of_pos_left hr (by positivity); nlinarith⟩
  have hrOut : ∀ n : ℕ, (φ n).rOut ≤ r / 2 := fun n => by
    change r / (2 * (n + 1)) ≤ r / 2
    exact div_le_div_of_nonneg_left hr.le (by norm_num) (by nlinarith)
  have hsupp : ∀ n, tsupport (φ n) ⊆ Ω := fun n => by
    rw [(φ n).tsupport_eq]; exact (closedBall_subset_closedBall (hrOut n)).trans hKΩ
  -- the weak derivative identity tested against `φ n` gives `∫ φ n • g = φ n c = 1`
  have key : ∀ n, ∫ x in Ω, (φ n) x • g x = 1 := by
    intro n
    have hn := (hasWeakLineDeriv_iff.1 h).2.2 (φ n) (φ n).contDiff (φ n).hasCompactSupport
      (hsupp n)
    have hzero : ∀ x ∉ (Ω : Set ℝ), fderiv ℝ (φ n) x 1 • (Ioi c).indicator (fun _ => (1 : ℝ)) x
        = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h' => hx
        (((tsupport_fderiv_subset ℝ (f := φ n)).trans (hsupp n)) h')),
        zero_apply, zero_smul]
    have hL : ∫ x in Ω, fderiv ℝ (φ n) x 1 • (Ioi c).indicator (fun _ => (1 : ℝ)) x = -1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      have : (fun x => fderiv ℝ (φ n) x 1 • (Ioi c).indicator (fun _ => (1 : ℝ)) x) =
          (Ioi c).indicator (deriv (φ n)) := by
        ext x; by_cases hx : x ∈ Ioi c <;> simp [hx]
      rw [this, integral_indicator measurableSet_Ioi,
        integral_Ioi_deriv_eq_neg (φ n).contDiff (φ n).hasCompactSupport,
        (φ n).one_of_mem_closedBall (by simp [(φ n).rIn_pos.le])]
    rw [hL] at hn; linarith
  -- dominated convergence: `∫ φ n • g → 0`
  have hlim : Tendsto (fun n => ∫ x in Ω, (φ n) x • g x) atTop (𝓝 0) := by
    have hbd : Integrable ((closedBall c (r / 2)).indicator fun x => ‖g x‖)
        (volume.restrict Ω) :=
      ((integrable_indicator_iff measurableSet_closedBall).2 hgK.norm).restrict
    have h0 := tendsto_integral_of_dominated_convergence _ (fun n =>
      ((φ n).continuous.aestronglyMeasurable.smul h.2.1.aestronglyMeasurable)) hbd
      (fun n => ae_of_all _ fun x => by
        by_cases hx : x ∈ closedBall c (r / 2)
        · rw [indicator_of_mem hx]
          change ‖(φ n) x • g x‖ ≤ ‖g x‖
          rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (by rw [Real.norm_eq_abs, abs_of_nonneg (φ n).nonneg]; exact (φ n).le_one)
        · rw [indicator_of_notMem hx]
          change ‖(φ n) x • g x‖ ≤ 0
          rw [(φ n).zero_of_le_dist (by
            have := hrOut n; simp only [mem_closedBall, not_le] at hx; linarith), zero_smul,
            norm_zero])
      (ae_restrict_of_ae (by
        have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
          simp [ae_iff]
        filter_upwards [hne] with x hx
        have hpos : 0 < dist x c := dist_pos.2 hx
        obtain ⟨N, hN⟩ := exists_nat_gt (r / (2 * dist x c))
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
        change (0 : ℝ) = (φ n) x • g x
        rw [(φ n).zero_of_le_dist, zero_smul]
        change r / (2 * (n + 1)) ≤ dist x c
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hN
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith))
    simpa using h0
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (key n).symm) hlim)

end PDEResLib
