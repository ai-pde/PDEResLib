import Mathlib.Analysis.Complex.OperatorNorm
import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.BoundedMultiplierLpTruncation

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
   (`BoundedMultiplierLp.eLpNorm_fourierInv_mul_fourier_le_of_cutoff`). This step is stated for
   real symbols, so a complex symbol is split as `T_m = T_{Re m} + i T_{Im m}`.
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
    (hL : ‖L‖ ≤ 1) : IsSymbolZero N A (fun w => L (a w)) where
  contDiffOn := L.contDiff.comp_contDiffOn ha.contDiffOn
  bound := by
    intro j hj w hw
    have hfun : (fun w => L (a w)) = L ∘ a := rfl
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
    IsSymbolZero N A (fun w => (a w).re) :=
  ha.comp_clm Complex.reCLM (by rw [Complex.reCLM_norm])

/-- The imaginary part of an order-zero symbol satisfies the same symbol estimates. -/
theorem _root_.SymbolClassZero.IsSymbolZero.im {a : V → ℂ} (ha : IsSymbolZero N A a) :
    IsSymbolZero N A (fun w => (a w).im) :=
  ha.comp_clm Complex.imCLM (by rw [Complex.imCLM_norm])

end CompLeft

/-- The real Euclidean space of dimension `n`. -/
local notation "E" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The `j = 0` bound: a symbol of order `0` is bounded away from the origin. -/
theorem _root_.SymbolClassZero.IsSymbolZero.norm_le {N : ℕ} {A : ℕ → ℝ} {F : Type*}
    [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a : (EuclideanSpace ℝ (Fin n)) → F} (ha : IsSymbolZero N A a)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) : ‖a w‖ ≤ A 0 := by
  have h := ha.bound 0 (Nat.zero_le N) w hw
  rwa [pow_zero, one_mul, norm_iteratedFDerivWithin_zero] at h

/-! ### Real symbols -/

/-- **Mikhlin's theorem for real symbols.** -/
theorem exists_eLpNorm_fourierInv_mul_fourier_le_real (hn : 0 < n) {p : ℝ≥0∞} (hp1 : 1 < p)
    (hp2 : p ≠ ⊤) (A : ℕ → ℝ) :
    ∃ C : ℝ, ∀ m : (EuclideanSpace ℝ (Fin n)) → ℝ,
      (∀ w, w ≠ 0 → ContDiffAt ℝ ∞ m w) → IsSymbolZero (n + 2) A m →
      ∀ F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        eLpNorm (𝓕⁻ (fun w => ((m w : ℝ) : ℂ) * 𝓕 (F : (EuclideanSpace ℝ (Fin n)) → ℂ) w))
          p volume ≤
          ENNReal.ofReal C * eLpNorm (F : (EuclideanSpace ℝ (Fin n)) → ℂ) p volume := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), 0, fun h => ?_⟩⟩
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, hn⟩) h
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  obtain ⟨η, hη⟩ := CZLaplacianSchwartz.exists_isProfile
  -- uniform symbol constants for the truncations `Ψ_ε m`
  obtain ⟨A₁, hA₁⟩ := exists_isSymbolZero_cutoff (V := EuclideanSpace ℝ (Fin n)) hη (n + 2)
  set A' : ℕ → ℝ := mulConst A₁ A with hA'
  obtain ⟨C₁, hC₁⟩ :=
    SymbolZeroKernel.exists_norm_fourierInv_le (V := EuclideanSpace ℝ (Fin n)) hη A'
  obtain ⟨C₂, hC₂⟩ :=
    SymbolZeroKernel.exists_norm_fderiv_fourierInv_le (V := EuclideanSpace ℝ (Fin n)) hη A'
  obtain ⟨B', hB'1, hB'⟩ := abs_cutoff_le (V := EuclideanSpace ℝ (Fin n)) hη
  obtain ⟨C, hC⟩ := CZKernel.exists_eLpNorm_fourierInv_mul_fourier_le n hp1 hp2 (max C₁ C₂)
    (B' * A 0)
  refine ⟨C, fun m hsm hsym F => ?_⟩
  have hmeas : Measurable m := measurable_of_continuousOn_compl_singleton 0
    fun w hw => (hsm w hw).continuousAt.continuousWithinAt
  have hbd : ∀ w, w ≠ 0 → |m w| ≤ A 0 := fun w hw => by
    simpa [Real.norm_eq_abs] using IsSymbolZero.norm_le hsym hw
  refine BoundedMultiplierLp.eLpNorm_fourierInv_mul_fourier_le_of_cutoff hη hmeas
    (B := max (A 0) |m 0|) (fun w => ?_) (fun ε hε F => ?_) F
  · by_cases hw : w = 0
    · rw [hw]; exact le_max_right _ _
    · exact (hbd w hw).trans (le_max_left _ _)
  -- the truncated symbol
  set t : (EuclideanSpace ℝ (Fin n)) → ℂ := fun w => ((cutoff η ε w * m w : ℝ) : ℂ) with ht
  have htsm : ContDiff ℝ ∞ t := Complex.ofRealCLM.contDiff.comp (contDiff_cutoff_mul hη hε hsm)
  have htcs : HasCompactSupport t :=
    (hasCompactSupport_cutoff_mul hη hε m).comp_left Complex.ofReal_zero
  have htsym : IsSymbolZero (n + 2) A' t := (((hA₁ ε hε).mul hsym).ofReal).congr fun w => rfl
  have hfr1 : IsSymbolZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1) A' t := by
    rw [hfr]; exact htsym.of_le (by omega)
  have hfr2 : IsSymbolZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 2) A' t := by
    rw [hfr]; exact htsym
  have hbound : ∀ w, ‖t w‖ ≤ B' * A 0 := fun w => by
    rw [ht, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    by_cases hw : w = 0
    · have h0 : cutoff η ε w = 0 := cutoff_eq_zero_of_le hη hε (by rw [hw, norm_zero]; positivity)
      rw [h0, abs_zero, zero_mul]
      obtain ⟨w₀, hw₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
      exact mul_nonneg (by linarith) (hsym.nonneg (Nat.zero_le _) hw₀)
    · exact mul_le_mul (hB' ε w) (hbd w hw) (abs_nonneg _) (by linarith)
  have hker : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ‖𝓕⁻ t x‖ ≤ max C₁ C₂ / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ t) x‖ ≤ max C₁ C₂ / ‖x‖ ^ (n + 1) := by
    intro x hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h1 := hC₁ t htsm htcs hfr1 x hx
    have h2 := hC₂ t htsm htcs hfr2 x hx
    rw [hfr] at h1 h2
    constructor
    · rw [le_div_iff₀ (by positivity), mul_comm]; exact h1.trans (le_max_left _ _)
    · rw [le_div_iff₀ (by positivity), mul_comm]; exact h2.trans (le_max_right _ _)
  have h := hC t (htsm.continuous.integrable_of_hasCompactSupport htcs) hbound
    (SymbolZeroKernel.differentiable_fourierInv_of_hasCompactSupport htsm.continuous htcs)
    hker F
  simpa only [ht] using h

/-! ### Complex symbols -/

/-- If `m` is measurable and `∀ w, |m w| ≤ B`, then `fun w => ((m w : ℝ) : ℂ) * 𝓕 (F :
(EuclideanSpace ℝ (Fin n)) → ℂ) w` is integrable. -/
theorem integrable_mul_fourier {m : (EuclideanSpace ℝ (Fin n)) → ℝ} (hm : Measurable m) {B : ℝ}
    (hb : ∀ w, |m w| ≤ B) (F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fun w => ((m w : ℝ) : ℂ) * 𝓕 (F : (EuclideanSpace ℝ (Fin n)) → ℂ) w) :=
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
        eLpNorm (𝓕⁻ (fun w => m w * 𝓕 (F : (EuclideanSpace ℝ (Fin n)) → ℂ) w)) p volume ≤
          ENNReal.ofReal C * eLpNorm (F : (EuclideanSpace ℝ (Fin n)) → ℂ) p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_fourierInv_mul_fourier_le_real hn hp1 hp2 A
  refine ⟨2 * max C 0, fun m hsm hsym F => ?_⟩
  set G : (EuclideanSpace ℝ (Fin n)) → ℂ := 𝓕 (F : (EuclideanSpace ℝ (Fin n)) → ℂ) with hG
  set mr : (EuclideanSpace ℝ (Fin n)) → ℝ := fun w => (m w).re with hmr
  set mi : (EuclideanSpace ℝ (Fin n)) → ℝ := fun w => (m w).im with hmi
  have hsr : ∀ w, w ≠ 0 → ContDiffAt ℝ ∞ mr w := fun w hw =>
    Complex.reCLM.contDiff.contDiffAt.comp w (hsm w hw)
  have hsi : ∀ w, w ≠ 0 → ContDiffAt ℝ ∞ mi w := fun w hw =>
    Complex.imCLM.contDiff.contDiffAt.comp w (hsm w hw)
  have hmeas : ∀ g : (EuclideanSpace ℝ (Fin n)) → ℝ, (∀ w, w ≠ 0 → ContDiffAt ℝ ∞ g w) →
      Measurable g := fun g hg => measurable_of_continuousOn_compl_singleton 0
    fun w hw => (hg w hw).continuousAt.continuousWithinAt
  have hbd : ∀ g : (EuclideanSpace ℝ (Fin n)) → ℝ, IsSymbolZero (n + 2) A g →
      ∀ w, |g w| ≤ max (A 0) |g 0| := fun g hg w => by
    by_cases hw : w = 0
    · rw [hw]; exact le_max_right _ _
    · exact (by simpa [Real.norm_eq_abs] using IsSymbolZero.norm_le hg hw :
        |g w| ≤ A 0).trans (le_max_left _ _)
  have hir := integrable_mul_fourier (hmeas mr hsr) (hbd mr hsym.re) F
  have hii := integrable_mul_fourier (hmeas mi hsi) (hbd mi hsym.im) F
  have hsplit : (fun w => m w * G w) =
      (fun w => ((mr w : ℝ) : ℂ) * G w) + Complex.I • (fun w => ((mi w : ℝ) : ℂ) * G w) := by
    funext w
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmr, hmi]
    conv_lhs => rw [← Complex.re_add_im (m w)]
    ring
  have hlin : 𝓕⁻ (fun w => m w * G w) =
      𝓕⁻ (fun w => ((mr w : ℝ) : ℂ) * G w) + Complex.I • 𝓕⁻ (fun w => ((mi w : ℝ) : ℂ) * G w) := by
    rw [hsplit, SymbolZeroKernel.fourierInv_add hir (hii.smul Complex.I)]
    congr 1
    ext x
    simp only [Real.fourierInv_eq, Pi.smul_apply]
    simp_rw [smul_comm _ Complex.I]
    exact integral_smul _ _
  have hCm : ENNReal.ofReal C ≤ ENNReal.ofReal (max C 0) :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have h1 := hC mr hsr hsym.re F
  have h2 := hC mi hsi hsym.im F
  rw [hlin]
  calc eLpNorm (𝓕⁻ (fun w => ((mr w : ℝ) : ℂ) * G w) +
        Complex.I • 𝓕⁻ (fun w => ((mi w : ℝ) : ℂ) * G w)) p volume
      ≤ eLpNorm (𝓕⁻ (fun w => ((mr w : ℝ) : ℂ) * G w)) p volume +
          eLpNorm (Complex.I • 𝓕⁻ (fun w => ((mi w : ℝ) : ℂ) * G w)) p volume :=
        eLpNorm_add_le (FourierCutoffApproxIdentity.continuous_fourierInv hir).aestronglyMeasurable
          ((FourierCutoffApproxIdentity.continuous_fourierInv hii).aestronglyMeasurable.const_smul
            _)
          (hp1.le)
    _ = eLpNorm (𝓕⁻ (fun w => ((mr w : ℝ) : ℂ) * G w)) p volume +
          eLpNorm (𝓕⁻ (fun w => ((mi w : ℝ) : ℂ) * G w)) p volume := by
        rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (max C 0) * eLpNorm (F : (EuclideanSpace ℝ (Fin n)) → ℂ) p volume +
          ENNReal.ofReal (max C 0) * eLpNorm (F : (EuclideanSpace ℝ (Fin n)) → ℂ) p volume :=
        add_le_add (h1.trans (mul_le_mul_left hCm _)) (h2.trans (mul_le_mul_left hCm _))
    _ = ENNReal.ofReal (2 * max C 0) * eLpNorm (F : (EuclideanSpace ℝ (Fin n)) → ℂ) p volume := by
        rw [← add_mul, ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _), two_mul]

end Mikhlin
