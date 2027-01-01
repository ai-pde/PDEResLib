import Mathlib.Analysis.Complex.OperatorNorm
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.AnnularCutoff.BoundedMultiplierLpTruncation

/-!
# The Mikhlin–Hörmander multiplier theorem

Let `n ≥ 1`, `1 < p < ∞`, and let `m : ℝⁿ → ℂ` be a **Mikhlin symbol**: smooth away from the
origin with

  `|ξ|^j ‖D^j m(ξ)‖ ≤ A_j`   for `ξ ≠ 0`, `j ≤ n + 2`

(`SymbolClassZero.IsSymbolZero (n + 2) A m`). Then the Fourier multiplier `T_m f = 𝓕⁻(m · 𝓕 f)`
is bounded on `L^p`:

  `‖T_m f‖_{L^p} ≤ C ‖f‖_{L^p}`   for all Schwartz `f`

(`Mikhlin.exists_eLpNorm_fourierInv_mul_fourier_le`), with a constant `C = C(n, p, A)` that depends
on `m` only through the symbol constants `A`.

This is the multiplier theorem with `n + 2` derivatives. The sharp Hörmander form needs only
`L²`-Sobolev regularity of order `> n/2` on dyadic annuli, and the classical Mikhlin form needs
`⌊n/2⌋ + 1` derivatives; both are weaker hypotheses. The present form covers the symbols met in
practice: homogeneous symbols of degree `0` smooth on the sphere (Riesz transforms, the Leray
projection, `ξᵢξⱼ/|ξ|²`), and smooth symbols with symbol-type decay of their derivatives.

## Proof

The ingredients are all in pde_ai. This file assembles them for a general symbol; before, the
assembly existed only for `ξᵢξⱼ/|ξ|²` (`BoundedMultiplierLp.exists_eLpNorm_symbol_le`).

1. **Truncation.** With the annular cutoffs `Ψ_ε` (`AnnularCutoff.cutoff`), `Ψ_ε m` is smooth,
   compactly supported, and a symbol of order `0` with constants independent of `ε`
   (`SymbolClassZero.exists_isSymbolZero_cutoff`, `IsSymbolZero.mul`).
2. **Kernel bounds.** Hence `K_ε = 𝓕⁻(Ψ_ε m)` satisfies `|K_ε(x)| ≤ C|x|^{−n}` and
   `|∇K_ε(x)| ≤ C|x|^{−n−1}` uniformly in `ε` (`SymbolZeroKernel.exists_norm_fourierInv_le`,
   `exists_norm_fderiv_fourierInv_le`).
3. **Calderón–Zygmund.** The `L^p` bound for `Ψ_ε m` with a constant independent of `ε`
   (`CZKernel.exists_eLpNorm_fourierInv_mul_fourier_le`).
4. **Removing the truncation.** Fatou's lemma as `ε → 0`
   (`BoundedMultiplierLp.eLpNorm_fourierInv_mul_fourier_le_of_cutoff_complex`).
-/

open MeasureTheory Filter Topology AnnularCutoff SymbolClassZero
open scoped FourierTransform ENNReal SchwartzMap ContDiff

noncomputable section

namespace Mikhlin

/-! ### Real and imaginary parts of a symbol -/

section CompLeft

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {N : ℕ} {A : ℕ → ℝ}

/-- Composition with a continuous linear map of norm `≤ 1` preserves symbols of order `0`. -/
theorem _root_.SymbolClassZero.IsSymbolZero.comp_clm {a : V → F} (ha : IsSymbolZero N A a)
    (L : F →L[ℝ] G)
    (hL : ‖L‖ ≤ 1) : IsSymbolZero N A (fun w ↦ L (a w)) where
  contDiffOn := L.contDiff.comp_contDiffOn ha.contDiffOn
  bound := by
    intro j hj w hw
    have hfun : (fun w ↦ L (a w)) = L ∘ a := rfl
    rw [hfun, L.iteratedFDerivWithin_comp_left (ha.contDiffOn.contDiffWithinAt (mem_punctured hw))
      uniqueDiffOn_punctured
      (mem_punctured hw) (by exact_mod_cast hj)]
    calc ‖w‖ ^ j * ‖L.compContinuousMultilinearMap (iteratedFDerivWithin ℝ j a {0}ᶜ w)‖
        ≤ ‖w‖ ^ j * (‖L‖ * ‖iteratedFDerivWithin ℝ j a {0}ᶜ w‖) :=
          mul_le_mul_of_nonneg_left (L.norm_compContinuousMultilinearMap_le _) (by positivity)
      _ ≤ ‖w‖ ^ j * (1 * ‖iteratedFDerivWithin ℝ j a {0}ᶜ w‖) := by gcongr
      _ = ‖w‖ ^ j * ‖iteratedFDerivWithin ℝ j a {0}ᶜ w‖ := by rw [one_mul]
      _ ≤ A j := ha.bound j hj w hw

/-- The real part of an order-zero symbol satisfies the same symbol estimates. -/
theorem _root_.SymbolClassZero.IsSymbolZero.re {a : V → ℂ} (ha : IsSymbolZero N A a) :
    IsSymbolZero N A (fun w ↦ (a w).re) :=
  ha.comp_clm Complex.reCLM (by rw [Complex.reCLM_norm])

/-- The imaginary part of an order-zero symbol satisfies the same symbol estimates. -/
theorem _root_.SymbolClassZero.IsSymbolZero.im {a : V → ℂ} (ha : IsSymbolZero N A a) :
    IsSymbolZero N A (fun w ↦ (a w).im) :=
  ha.comp_clm Complex.imCLM (by rw [Complex.imCLM_norm])

end CompLeft

local notation "E" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The `j = 0` bound: a symbol of order `0` is bounded away from the origin. -/
theorem _root_.SymbolClassZero.IsSymbolZero.norm_le {N : ℕ} {A : ℕ → ℝ} {F : Type*}
    [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a : (EuclideanSpace ℝ (Fin n)) → F} (ha : IsSymbolZero N A a)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) : ‖a w‖ ≤ A 0 := by
  have h := ha.bound 0 (Nat.zero_le N) w hw
  rwa [pow_zero, one_mul, norm_iteratedFDerivWithin_zero] at h

/-! ### The multiplier theorem -/

/-- If `m` is measurable and `∀ w, |m w| ≤ B`, then `fun w ↦ ((m w : ℝ) : ℂ) * 𝓕 (F :
(EuclideanSpace ℝ (Fin n)) → ℂ) w` is integrable. -/
theorem integrable_mul_fourier {m : (EuclideanSpace ℝ (Fin n)) → ℝ} (hm : Measurable m) {B : ℝ}
    (hb : ∀ w, |m w| ≤ B) (F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fun w ↦ ((m w : ℝ) : ℂ) * 𝓕 (F : (EuclideanSpace ℝ (Fin n)) → ℂ) w) :=
  BoundedMultiplierL2.integrable_mul_fourier hm hb F

/-- **The Mikhlin–Hörmander multiplier theorem.** For `n ≥ 1`, `1 < p < ∞` and symbol constants
`A`, there is `C` such that every symbol `m` smooth away from `0` with
`|ξ|^j ‖D^j m(ξ)‖ ≤ A_j` (`j ≤ n + 2`) satisfies `‖𝓕⁻(m 𝓕 f)‖_{L^p} ≤ C ‖f‖_{L^p}` for all
Schwartz `f`. -/
theorem exists_eLpNorm_fourierInv_mul_fourier_le (hn : 0 < n) {p : ℝ≥0∞} (hp1 : 1 < p)
    (hp2 : p ≠ ⊤) (A : ℕ → ℝ) :
    ∃ C : ℝ, ∀ m : (EuclideanSpace ℝ (Fin n)) → ℂ,
      (∀ w, w ≠ 0 → ContDiffAt ℝ ∞ m w) → IsSymbolZero (n + 2) A m →
      ∀ F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        eLpNorm (𝓕⁻ (fun w ↦ m w * 𝓕 (F : (EuclideanSpace ℝ (Fin n)) → ℂ) w)) p volume ≤
          ENNReal.ofReal C * eLpNorm (F : (EuclideanSpace ℝ (Fin n)) → ℂ) p volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), 0, fun h ↦ ?_⟩⟩
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  obtain ⟨η, hη⟩ := CZLaplacianSchwartz.exists_isProfile
  -- uniform symbol constants for the truncations `Ψ_ε m`
  obtain ⟨A₁, hA₁⟩ := exists_isSymbolZero_cutoff (V := EuclideanSpace ℝ (Fin n)) hη (n + 2)
  obtain ⟨C₁, hC₁⟩ := SymbolZeroKernel.exists_norm_fourierInv_le
    (V := EuclideanSpace ℝ (Fin n)) hη (mulConst A₁ A)
  obtain ⟨C₂, hC₂⟩ := SymbolZeroKernel.exists_norm_fderiv_fourierInv_le
    (V := EuclideanSpace ℝ (Fin n)) hη (mulConst A₁ A)
  rw [hfr] at hC₁ hC₂
  obtain ⟨B', hB'1, hB'⟩ := abs_cutoff_le (V := EuclideanSpace ℝ (Fin n)) hη
  obtain ⟨C, hC⟩ := CZKernel.exists_eLpNorm_fourierInv_mul_fourier_le n hp1 hp2 (max C₁ C₂)
    (B' * A 0)
  refine ⟨C, fun m hsm hsym F ↦ ?_⟩
  refine BoundedMultiplierLp.eLpNorm_fourierInv_mul_fourier_le_of_cutoff_complex hη
    (measurable_of_continuousOn_compl_singleton 0
      fun w hw ↦ (hsm w hw).continuousAt.continuousWithinAt)
    (B := max (A 0) ‖m 0‖) (fun w ↦ ?_) (fun ε hε F ↦ ?_) F
  · rcases eq_or_ne w 0 with rfl | hw
    exacts [le_max_right _ _, (hsym.norm_le hw).trans (le_max_left _ _)]
  -- the truncated symbol
  have hz (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ ≤ ε / 2) :
      ((cutoff η ε w : ℝ) : ℂ) * m w = 0 := by
    rw [cutoff_eq_zero_of_le hη hε hw, Complex.ofReal_zero, zero_mul]
  have htsm : ContDiff ℝ ∞ fun w ↦ ((cutoff η ε w : ℝ) : ℂ) * m w := by
    refine contDiff_iff_contDiffAt.mpr fun w ↦ ?_
    rcases eq_or_ne w 0 with rfl | hw
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds 0 (half_pos hε)] with v hv
      exact hz v (mem_ball_zero_iff.mp hv).le
    · exact (Complex.ofRealCLM.contDiff.comp (contDiff_cutoff hη hε)).contDiffAt.mul (hsm w hw)
  have htcs : HasCompactSupport fun w ↦ ((cutoff η ε w : ℝ) : ℂ) * m w :=
    ((hasCompactSupport_cutoff hη hε).comp_left Complex.ofReal_zero).mul_right
  have htsym := (hA₁ ε hε).ofReal.mul hsym
  refine hC _ (htsm.continuous.integrable_of_hasCompactSupport htcs) (fun w ↦ ?_)
    (SymbolZeroKernel.differentiable_fourierInv_of_hasCompactSupport htsm.continuous htcs)
    (fun x hx ↦ ?_) F
  · rcases eq_or_ne w 0 with rfl | hw
    · obtain ⟨w₀, hw₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
      rw [hz 0 (by rw [norm_zero]; positivity), norm_zero]
      exact mul_nonneg (by linarith) (hsym.nonneg (Nat.zero_le _) hw₀)
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hB' ε w) (hsym.norm_le hw) (norm_nonneg _) (by linarith)
  · have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [le_div_iff₀' (by positivity), le_div_iff₀' (by positivity)]
    exact ⟨(hC₁ _ htsm htcs (htsym.of_le (by omega)) x hx).trans (le_max_left _ _),
      (hC₂ _ htsm htcs htsym x hx).trans (le_max_right _ _)⟩

/-- **Mikhlin's theorem for real symbols.** -/
theorem exists_eLpNorm_fourierInv_mul_fourier_le_real (hn : 0 < n) {p : ℝ≥0∞} (hp1 : 1 < p)
    (hp2 : p ≠ ⊤) (A : ℕ → ℝ) :
    ∃ C : ℝ, ∀ m : (EuclideanSpace ℝ (Fin n)) → ℝ,
      (∀ w, w ≠ 0 → ContDiffAt ℝ ∞ m w) → IsSymbolZero (n + 2) A m →
      ∀ F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        eLpNorm (𝓕⁻ (fun w ↦ ((m w : ℝ) : ℂ) * 𝓕 (F : (EuclideanSpace ℝ (Fin n)) → ℂ) w))
          p volume ≤
          ENNReal.ofReal C * eLpNorm (F : (EuclideanSpace ℝ (Fin n)) → ℂ) p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_fourierInv_mul_fourier_le hn hp1 hp2 A
  exact ⟨C, fun m hsm hsym ↦ hC (fun w ↦ (m w : ℂ)) (fun w hw ↦
    Complex.ofRealCLM.contDiff.contDiffAt.comp w (hsm w hw)) hsym.ofReal⟩

end Mikhlin
