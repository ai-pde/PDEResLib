import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals

/-!
# Lipschitz multipliers and localization for the Gagliardo seminorm

Let `E` be a finite-dimensional real normed space (`n = dim E`, no inner product and no
coordinates) with an additive Haar measure `μ`, `G` a real normed space and `𝕜` a normed field
acting on `G`. This file bounds the Gagliardo seminorm `[φ g]_{W^{s,p}(Ω)}` of a product with a
Lipschitz multiplier `φ : E → 𝕜`, localizes it from a set to the whole space, and bounds the
seminorm of compactly supported Lipschitz and `C¹` functions. Everything holds for
`1 ≤ p < ∞` (`0 < p < ∞` where no triangle inequality is used) and arbitrary sets `Ω`.

## Main results

* `PDEResLib.fracDiffQuot_smul`, `PDEResLib.norm_fracDiffQuot_smul_le`: the product rule
  `Q_{φ g}(x, y) = φ(x) Q_g(x, y) + Q_φ(x, y) g(y)` for the difference quotient.
* `PDEResLib.norm_fracDiffQuot_le_fracLipKernel`: `‖Q_g(x, y)‖ ≤ κ_{L,B}(x - y)` for `g`
  `L`-Lipschitz with oscillation `≤ B`, where `κ_{L,B}(h) = ‖h‖^{-(s+n/p)} min(L‖h‖, B)` is
  `PDEResLib.fracLipKernel`; `PDEResLib.eLpNorm_fracLipKernel_le`:
  `‖κ_{L,B}‖_{Lᵖ} ≤ L^s B^{1-s} c` with `c = ‖κ_{1,1}‖_{Lᵖ}`, whose exact value
  `(n / (p s (1-s)) · μ(B(0,1)))^{1/p}` is `PDEResLib.eLpNorm_fracLipKernel`.
* **Lipschitz multipliers**: `PDEResLib.fracDiffENorm_smul_le_of_lipschitzOnWith` (`φ`
  `L`-Lipschitz and bounded by `M` on a null-measurable `Ω`) and
  `PDEResLib.fracDiffENorm_smul_le_of_lipschitzWith` (on `E`, any `Ω`):
  `[φ g]_{W^{s,p}(Ω)} ≤ M [g]_{W^{s,p}(Ω)} + L^s (2M)^{1-s} c ‖g‖_{Lᵖ(Ω)}`; finiteness
  `PDEResLib.fracDiffENorm_smul_lt_top_of_lipschitzOnWith`. They come from the bound
  `PDEResLib.fracDiffENorm_le_of_norm_fracDiffQuot_le` for any function whose difference quotients
  obey a product rule.
* `PDEResLib.fracDiffENorm_univ_rpow_le_add_two_mul`: splitting of the whole-space seminorm along
  a set, `[u]_{W^{s,p}(E)}ᵖ ≤ [u]_{W^{s,p}(U)}ᵖ + 2 ∫_{Uᶜ × E} ‖Q_u‖ᵖ`.
* **Localization**: `PDEResLib.fracDiffENorm_univ_smul_le_of_thickening_subset`: if `φ` vanishes
  outside `K` and the `δ`-neighbourhood of `K` lies in `U`, then
  `[φ g]_{W^{s,p}(E)} ≤ M [g]_{W^{s,p}(U)} + (L^s (2M)^{1-s} + 2 M δ^{-s}) c ‖g‖_{Lᵖ(U)}`.
* **Compactly supported Lipschitz functions**: for `g` `L`-Lipschitz, `‖g‖ ≤ M`, `g = 0` off `K`,
  `[g]_{W^{s,p}(E)}ᵖ ≤ 2 μ(K) ‖κ_{L,2M}‖ᵖ` (`PDEResLib.fracDiffENorm_rpow_le_of_support_subset`),
  hence `[g] ≤ (2μ(K))^{1/p} L^s (2M)^{1-s} c`
  (`PDEResLib.fracDiffENorm_le_of_support_subset`), and for every threshold `R > 0` the
  near/far form with `A_s = n R^{(1-s)p} / ((1-s)p)`, `B_s = n R^{-sp} / (sp)`
  (`PDEResLib.fracDiffENorm_rpow_le_near_far_of_support_subset`). Finiteness:
  `PDEResLib.fracDiffENorm_lt_top_of_lipschitzWith`, `PDEResLib.fracDiffENorm_lt_top_of_contDiff`
  (`C¹_c`).
* **`C¹` multipliers on bounded sets**: `PDEResLib.exists_norm_le_of_isBounded`,
  `PDEResLib.exists_lipschitzOnWith_of_isBounded` and
  `PDEResLib.fracDiffENorm_smul_lt_top_of_contDiff` (`[φ g]_{W^{s,p}(Ω)} < ∞` for bounded `Ω`,
  `φ ∈ C¹`, `g ∈ Lᵖ(Ω)` with `[g]_{W^{s,p}(Ω)} < ∞`).

## Implementation notes

* The proofs bound `‖Q_{φ g}‖` pointwise by the real-valued function
  `M ‖Q_g(x, y)‖ + ‖g(y)‖ κ(x - y)` and apply the triangle inequality to that function, so `φ`
  needs no measurability, and Tonelli with translation invariance
  (`PDEResLib.eLpNorm_prod_le_of_le_mul`) for the second term.
* Lipschitz hypotheses are Mathlib's `LipschitzWith`/`LipschitzOnWith` for the norm of `E`. A
  multiplier Lipschitz only on `Ω` needs `Ω` null-measurable (to know a.e. pairs lie in
  `Ω × Ω`); the `C¹` result needs no measurability, as `φ` is Lipschitz on `closure Ω`.
* The support set `K` in the quantitative bounds is arbitrary (its measure is that of a
  measurable hull).
-/

open MeasureTheory Set Metric Function
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### Pointwise bounds on difference quotients -/

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 G] {p : ℝ≥0∞} {s : ℝ}

local notation "n" => (Module.finrank ℝ E : ℝ)

/-- **Product rule for the difference quotient**:
`Q_{φ g}(x, y) = φ(x) Q_g(x, y) + Q_φ(x, y) g(y)`, for a scalar multiplier `φ`. -/
theorem fracDiffQuot_smul [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 G] (φ : E → 𝕜) (g : E → G)
    (z : E × E) :
    fracDiffQuot p s (fun x ↦ φ x • g x) z =
      φ z.1 • fracDiffQuot p s g z + fracDiffQuot p s φ z • g z.2 := by
  simp [fracDiffQuot_apply, smul_comm (φ z.1), smul_assoc, smul_sub, sub_smul]

/-- If `‖u(x) - u(y)‖ ≤ A (‖φ(x)‖ ‖g(x) - g(y)‖ + ‖φ(x) - φ(y)‖ ‖g(y)‖)`, then the difference
quotient of `u` at `(x, y)` is at most
`A (‖φ(x)‖ ‖Q_g(x, y)‖ + ‖g(y)‖ ‖x - y‖^{-(s + n/p)} ‖φ(x) - φ(y)‖)`. -/
theorem norm_fracDiffQuot_le_of_norm_sub_le {G' H : Type*} [NormedAddCommGroup G']
    [NormedSpace ℝ G'] [NormedAddCommGroup H] {u : E → G'} {φ : E → H} {g : E → G} {A : ℝ}
    {z : E × E} (h : ‖u z.1 - u z.2‖ ≤
      A * (‖φ z.1‖ * ‖g z.1 - g z.2‖ + ‖φ z.1 - φ z.2‖ * ‖g z.2‖)) :
    ‖fracDiffQuot p s u z‖ ≤ A * (‖φ z.1‖ * ‖fracDiffQuot p s g z‖ +
      ‖g z.2‖ * (‖z.1 - z.2‖ ^ (-(s + n * p⁻¹.toReal)) * ‖φ z.1 - φ z.2‖)) := by
  have hr : 0 ≤ ‖z.1 - z.2‖ ^ (-(s + n * p⁻¹.toReal)) := Real.rpow_nonneg (norm_nonneg _) _
  simp only [fracDiffQuot_apply, norm_smul, Real.norm_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_left h hr).trans_eq (by ring)

/-- **Pointwise product bound**: `‖Q_{φ g}(x, y)‖ ≤ ‖φ x‖ ‖Q_g(x, y)‖ +
‖g y‖ ‖x - y‖^{-(s+n/p)} ‖φ x - φ y‖` (no structure on `𝕜` beyond a normed field acting on
`G`). -/
theorem norm_fracDiffQuot_smul_le (φ : E → 𝕜) (g : E → G) (z : E × E) :
    ‖fracDiffQuot p s (fun x ↦ φ x • g x) z‖ ≤ ‖φ z.1‖ * ‖fracDiffQuot p s g z‖ +
      ‖g z.2‖ * (‖z.1 - z.2‖ ^ (-(s + n * p⁻¹.toReal)) * ‖φ z.1 - φ z.2‖) := by
  have h : φ z.1 • g z.1 - φ z.2 • g z.2 = φ z.1 • (g z.1 - g z.2) + (φ z.1 - φ z.2) • g z.2 := by
    rw [smul_sub, sub_smul, sub_add_sub_cancel]
  simpa only [one_mul] using norm_fracDiffQuot_le_of_norm_sub_le (A := 1) (by
    rw [h, one_mul, ← norm_smul, ← norm_smul]
    exact norm_add_le _ _)

/-- **Pointwise kernel bound**: if `‖g x - g y‖ ≤ L ‖x - y‖` and `‖g x - g y‖ ≤ B`, then
`‖Q_g(x, y)‖ ≤ κ_{L,B}(x - y)` (`PDEResLib.fracLipKernel`). -/
theorem norm_fracDiffQuot_le_fracLipKernel {g : E → G} {L B : ℝ} {z : E × E}
    (hL : ‖g z.1 - g z.2‖ ≤ L * ‖z.1 - z.2‖) (hB : ‖g z.1 - g z.2‖ ≤ B) :
    ‖fracDiffQuot p s g z‖ ≤ fracLipKernel p s L B (z.1 - z.2) := by
  rw [fracDiffQuot_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact rpow_mul_le_fracLipKernel hL hB

/-- The kernel `κ_{L,B}` is even. -/
theorem fracLipKernel_neg (L B : ℝ) (h : E) :
    fracLipKernel p s L B (-h) = fracLipKernel p s L B h := by
  simp only [fracLipKernel, norm_neg]

/-- The kernel `κ_{L,B}` is nonnegative for `L, B ≥ 0`. -/
theorem fracLipKernel_nonneg {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (h : E) :
    0 ≤ fracLipKernel p s L B h :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_min (mul_nonneg hL (norm_nonneg _)) hB)

end Pointwise

/-! ### The kernel norm -/

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} {s : ℝ}

/-- `‖κ_{L,B}‖_{Lᵖ} ≤ L^s B^{1-s} ‖κ_{1,1}‖_{Lᵖ}` for `0 < p < ∞`, `s ≥ 0` and all `L, B ≥ 0`
(equality if `L, B > 0`, `PDEResLib.eLpNorm_fracLipKernel_eq_mul`). -/
theorem eLpNorm_fracLipKernel_le (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (hs : 0 ≤ s) {L B : ℝ} (hL : 0 ≤ L)
    (hB : 0 ≤ B) :
    eLpNorm (fracLipKernel p s L B) p μ ≤
      ENNReal.ofReal (L ^ s * B ^ (1 - s)) * eLpNorm (fracLipKernel p s 1 1) p μ := by
  rcases hL.eq_or_lt with rfl | hL'
  · have : fracLipKernel (E := E) p s 0 B = 0 := funext fun h ↦ by
      simp [fracLipKernel, min_eq_left hB]
    simp [this]
  rcases hB.eq_or_lt with rfl | hB'
  · have : fracLipKernel (E := E) p s L 0 = 0 := funext fun h ↦ by
      simp [fracLipKernel, min_eq_right (mul_nonneg hL (norm_nonneg h))]
    simp [this]
  exact (eLpNorm_fracLipKernel_eq_mul μ hp₀ hp hs hL' hB').le

end Kernel

/-! ### Lipschitz multipliers -/

section Multiplier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 G] {p : ℝ≥0∞} {s : ℝ}

omit [μ.IsAddHaarMeasure] in
/-- **Product bound from a pointwise product rule**: let `φ` be `L`-Lipschitz and bounded by `M` on
a set `V` containing a.e. point of `Ω`. If the difference quotients satisfy
`‖Q_u(x, y)‖ ≤ A (‖φ x‖ ‖Q_g(x, y)‖ + ‖g y‖ ‖x - y‖^{-(s+n/p)} ‖φ x - φ y‖)`, as for a product
`u = Φ(φ, g)`, then for `1 ≤ p < ∞`
`[u]_{W^{s,p}(Ω)} ≤ A (M [g]_{W^{s,p}(Ω)} + ‖κ_{L,2M}‖_{Lᵖ} ‖g‖_{Lᵖ(Ω)})`. -/
theorem fracDiffENorm_le_of_norm_fracDiffQuot_le [μ.IsAddLeftInvariant] [SigmaFinite μ]
    {G' H : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [NormedAddCommGroup H]
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) {Ω V : Set E} (hΩV : ∀ᵐ x ∂μ.restrict Ω, x ∈ V) {φ : E → H}
    {A L M : ℝ≥0} (hφL : LipschitzOnWith L φ V) (hφM : ∀ x ∈ V, ‖φ x‖ ≤ M) {g : E → G} {u : E → G'}
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) (hu : AEStronglyMeasurable u (μ.restrict Ω))
    (h : ∀ z : E × E, ‖fracDiffQuot p s u z‖ ≤ A * (‖φ z.1‖ * ‖fracDiffQuot p s g z‖ +
      ‖g z.2‖ * (‖z.1 - z.2‖ ^ (-(s + Module.finrank ℝ E * p⁻¹.toReal)) * ‖φ z.1 - φ z.2‖))) :
    fracDiffENorm μ Ω p s u ≤ A * (M * fracDiffENorm μ Ω p s g +
      eLpNorm (fracLipKernel p s L (2 * M)) p μ * eLpNorm g p (μ.restrict Ω)) := by
  set k := fracLipKernel (E := E) p s L (2 * M)
  have hk : StronglyMeasurable k := (measurable_fracLipKernel _ _ _ _).stronglyMeasurable
  have hgm := hg.fracDiffQuot p s
  have h₂ : AEStronglyMeasurable (fun z : E × E ↦ ‖g z.2‖ * ‖k (z.1 - z.2)‖)
      ((μ.restrict Ω).prod (μ.restrict Ω)) := hg.comp_snd.norm.mul (hk.comp_measurable
    (measurable_fst.sub measurable_snd)).aestronglyMeasurable.norm
  refine (eLpNorm_mono_ae (g := (A : ℝ) • (((M : ℝ) • fun z ↦ ‖fracDiffQuot p s g z‖) +
    fun z : E × E ↦ ‖g z.2‖ * ‖k (z.1 - z.2)‖)) (hu.fracDiffQuot p s) ?_).trans ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hΩV,
      Measure.quasiMeasurePreserving_snd.ae hΩV] with z hz₁ hz₂
    refine ((h z).trans ?_).trans (Real.le_norm_self _)
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    gcongr
    · exact hφM _ hz₁
    · refine (rpow_mul_le_fracLipKernel (hφL.norm_sub_le hz₁ hz₂) ?_).trans (Real.le_norm_self _)
      exact (norm_sub_le_of_le (hφM _ hz₁) (hφM _ hz₂)).trans_eq (two_mul _).symm
  · rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal A.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    gcongr
    refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
    · rw [eLpNorm_const_smul, eLpNorm_norm _ hgm, Real.eNorm_eq_ofReal M.coe_nonneg,
        ENNReal.ofReal_coe_nnreal, fracDiffENorm]
    · rw [mul_comm]
      exact eLpNorm_prod_le_of_le_mul (zero_lt_one.trans_le hp).ne' hp' (ν₀ := μ)
        Measure.restrict_le_self h₂ hg hk (ae_of_all _ fun z ↦ by simp)

omit [μ.IsAddHaarMeasure] in
/-- The multiplier bound with the kernel norm, for a multiplier which is `L`-Lipschitz and bounded
by `M` on a set `V` containing a.e. point of `Ω`. -/
private theorem fracDiffENorm_smul_le_aux [μ.IsAddLeftInvariant] [SigmaFinite μ]
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) {Ω V : Set E}
    (hΩV : ∀ᵐ x ∂μ.restrict Ω, x ∈ V) {φ : E → 𝕜} {L M : ℝ≥0} (hφL : LipschitzOnWith L φ V)
    (hφM : ∀ x ∈ V, ‖φ x‖ ≤ M) {g : E → G} (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    fracDiffENorm μ Ω p s (fun x ↦ φ x • g x) ≤ M * fracDiffENorm μ Ω p s g +
      eLpNorm (fracLipKernel p s L (2 * M)) p μ * eLpNorm g p (μ.restrict Ω) := by
  have h := fracDiffENorm_le_of_norm_fracDiffQuot_le (A := 1) (u := fun x ↦ φ x • g x) (s := s)
    hp hp' hΩV hφL hφM hg
    ((hφL.continuousOn.aestronglyMeasurable_of_ae_mem hΩV).smul hg)
    fun z ↦ by rw [NNReal.coe_one, one_mul]; exact norm_fracDiffQuot_smul_le φ g z
  rwa [ENNReal.coe_one, one_mul] at h

/-- The multiplier bound with the normalised kernel, for a multiplier which is `L`-Lipschitz and
bounded by `M` on a set `V` containing a.e. point of `Ω`. -/
private theorem fracDiffENorm_smul_le_of_ae_mem (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hs : 0 ≤ s)
    {Ω V : Set E} (hΩV : ∀ᵐ x ∂μ.restrict Ω, x ∈ V) {φ : E → 𝕜} {L M : ℝ≥0}
    (hφL : LipschitzOnWith L φ V) (hφM : ∀ x ∈ V, ‖φ x‖ ≤ M) {g : E → G}
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    fracDiffENorm μ Ω p s (fun x ↦ φ x • g x) ≤ M * fracDiffENorm μ Ω p s g +
      ENNReal.ofReal (L ^ s * (2 * M) ^ (1 - s)) * eLpNorm (fracLipKernel p s 1 1) p μ *
        eLpNorm g p (μ.restrict Ω) := by
  refine (fracDiffENorm_smul_le_aux hp hp' hΩV hφL hφM hg).trans ?_
  gcongr
  exact_mod_cast eLpNorm_fracLipKernel_le (zero_lt_one.trans_le hp).ne' hp' hs L.coe_nonneg
    (2 * M).coe_nonneg

/-- Finiteness of the seminorm of `φ g`, for a multiplier which is `L`-Lipschitz and bounded by `M`
on a set `V` containing a.e. point of `Ω`. -/
private theorem fracDiffENorm_smul_lt_top_of_ae_mem (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hs₀ : 0 < s)
    (hs₁ : s < 1) {Ω V : Set E} (hΩV : ∀ᵐ x ∂μ.restrict Ω, x ∈ V) {φ : E → 𝕜} {L M : ℝ≥0}
    (hφL : LipschitzOnWith L φ V) (hφM : ∀ x ∈ V, ‖φ x‖ ≤ M) {g : E → G}
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) (hgs : fracDiffENorm μ Ω p s g < ⊤)
    (hg₂ : eLpNorm g p (μ.restrict Ω) < ⊤) :
    fracDiffENorm μ Ω p s (fun x ↦ φ x • g x) < ⊤ :=
  (fracDiffENorm_smul_le_aux hp hp' hΩV hφL hφM hg).trans_lt <| ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top hgs, ENNReal.mul_lt_top (eLpNorm_fracLipKernel_lt_top μ
      (zero_lt_one.trans_le hp).ne' hp' hs₀ hs₁ L.coe_nonneg (2 * M).coe_nonneg) hg₂⟩

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- **Splitting the seminorm along a set**: for measurable `U`, `0 < p < ∞` and a.e. strongly
measurable `u`, with the difference quotient `Q_u`,
`[u]_{W^{s,p}(E)}ᵖ ≤ [u]_{W^{s,p}(U)}ᵖ + 2 ∫_{Uᶜ × E} ‖Q_u‖ᵖ`. -/
theorem fracDiffENorm_univ_rpow_le_add_two_mul [OpensMeasurableSpace E]
    [SecondCountableTopology E] [SFinite μ] (hp₀ : p ≠ 0) (hp : p ≠ ⊤) {U : Set E}
    (hU : MeasurableSet U) {u : E → G} (hu : AEStronglyMeasurable u μ) :
    fracDiffENorm μ univ p s u ^ p.toReal ≤ fracDiffENorm μ U p s u ^ p.toReal +
      2 * ∫⁻ z, ‖fracDiffQuot p s u z‖ₑ ^ p.toReal ∂(μ.restrict Uᶜ).prod μ := by
  have hswap : ∀ z : E × E, ‖fracDiffQuot p s u z.swap‖ₑ ^ p.toReal =
      ‖fracDiffQuot p s u z‖ₑ ^ p.toReal := fun z ↦ by
    rw [← ofReal_norm, ← ofReal_norm, norm_fracDiffQuot_swap]
  rw [fracDiffENorm_univ, eLpNorm_rpow_toReal_eq_lintegral hp₀ hp (hu.fracDiffQuot p s),
    fracDiffENorm, eLpNorm_rpow_toReal_eq_lintegral hp₀ hp (hu.restrict.fracDiffQuot p s),
    ← lintegral_add_compl _ (hU.prod hU), compl_prod_eq_union, two_mul, Measure.prod_restrict]
  refine add_le_add le_rfl ((lintegral_union_le _ _ _).trans (add_le_add (le_of_eq ?_)
    (le_of_eq ?_)))
  · rw [← Measure.prod_restrict, Measure.restrict_univ]
  · rw [← Measure.prod_restrict, Measure.restrict_univ, ← lintegral_prod_swap]
    simp_rw [hswap]

/-- **Lipschitz multipliers on a set**: if `φ` is `L`-Lipschitz on `Ω` with `‖φ‖ ≤ M` on `Ω`
(`Ω` null-measurable), then for `1 ≤ p < ∞`, `s ≥ 0` and `g` a.e. strongly measurable on `Ω`,
`[φ g]_{W^{s,p}(Ω)} ≤ M [g]_{W^{s,p}(Ω)} + L^s (2M)^{1-s} c ‖g‖_{Lᵖ(Ω)}`,
with `c = ‖κ_{1,1}‖_{Lᵖ}` (`PDEResLib.fracLipKernel`; explicit value in
`PDEResLib.eLpNorm_fracLipKernel`, finite for `0 < s < 1`). -/
theorem fracDiffENorm_smul_le_of_lipschitzOnWith (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hs : 0 ≤ s)
    {Ω : Set E} (hΩ : NullMeasurableSet Ω μ) {φ : E → 𝕜} {L M : ℝ≥0}
    (hφL : LipschitzOnWith L φ Ω) (hφM : ∀ x ∈ Ω, ‖φ x‖ ≤ M) {g : E → G}
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    fracDiffENorm μ Ω p s (fun x ↦ φ x • g x) ≤ M * fracDiffENorm μ Ω p s g +
      ENNReal.ofReal (L ^ s * (2 * M) ^ (1 - s)) * eLpNorm (fracLipKernel p s 1 1) p μ *
        eLpNorm g p (μ.restrict Ω) :=
  fracDiffENorm_smul_le_of_ae_mem hp hp' hs (ae_restrict_mem₀ hΩ) hφL hφM hg

/-- **Finiteness for Lipschitz multipliers on a set**: if `φ` is Lipschitz and bounded on a
null-measurable `Ω`, `1 ≤ p < ∞`, `0 < s < 1`, `[g]_{W^{s,p}(Ω)} < ∞` and `g ∈ Lᵖ(Ω)`, then
`[φ g]_{W^{s,p}(Ω)} < ∞`. -/
theorem fracDiffENorm_smul_lt_top_of_lipschitzOnWith (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hs₀ : 0 < s)
    (hs₁ : s < 1) {Ω : Set E} (hΩ : NullMeasurableSet Ω μ) {φ : E → 𝕜} {L M : ℝ≥0}
    (hφL : LipschitzOnWith L φ Ω) (hφM : ∀ x ∈ Ω, ‖φ x‖ ≤ M) {g : E → G}
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) (hgs : fracDiffENorm μ Ω p s g < ⊤)
    (hg₂ : eLpNorm g p (μ.restrict Ω) < ⊤) :
    fracDiffENorm μ Ω p s (fun x ↦ φ x • g x) < ⊤ :=
  fracDiffENorm_smul_lt_top_of_ae_mem hp hp' hs₀ hs₁ (ae_restrict_mem₀ hΩ) hφL hφM hg hgs hg₂

/-- **Lipschitz multipliers**: if `φ` is `L`-Lipschitz with `‖φ‖ ≤ M`, then for every set `Ω`,
`1 ≤ p < ∞`, `s ≥ 0` and `g` a.e. strongly measurable on `Ω`,
`[φ g]_{W^{s,p}(Ω)} ≤ M [g]_{W^{s,p}(Ω)} + L^s (2M)^{1-s} c ‖g‖_{Lᵖ(Ω)}`,
`c = ‖κ_{1,1}‖_{Lᵖ}`. -/
theorem fracDiffENorm_smul_le_of_lipschitzWith (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hs : 0 ≤ s)
    (Ω : Set E) {φ : E → 𝕜} {L M : ℝ≥0} (hφL : LipschitzWith L φ) (hφM : ∀ x, ‖φ x‖ ≤ M)
    {g : E → G} (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    fracDiffENorm μ Ω p s (fun x ↦ φ x • g x) ≤ M * fracDiffENorm μ Ω p s g +
      ENNReal.ofReal (L ^ s * (2 * M) ^ (1 - s)) * eLpNorm (fracLipKernel p s 1 1) p μ *
        eLpNorm g p (μ.restrict Ω) :=
  fracDiffENorm_smul_le_of_ae_mem hp hp' hs (ae_of_all _ (mem_univ (α := E)))
    (hφL.lipschitzOnWith (s := univ)) (fun x _ ↦ hφM x) hg

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- If `supp φ ⊆ K`, the `δ`-neighbourhood of `K` is contained in `U`, `‖φ‖ ≤ M` on `U` and `x ∉ U`,
then the difference quotient of `φ g` at `(x, y)` is at most
`M ‖(1_U g)(y)‖ min(δ⁻¹ ‖x - y‖, 1) ‖x - y‖^{-(s + n/p)}`. -/
private theorem norm_fracDiffQuot_smul_le_of_notMem {U K : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hKU : thickening δ K ⊆ U) {φ : E → 𝕜} {M : ℝ≥0} (hφK : support φ ⊆ K)
    (hφM : ∀ x ∈ U, ‖φ x‖ ≤ M) (g : E → G) {x : E} (hx : x ∉ U) (y : E) :
    ‖fracDiffQuot p s (fun x ↦ φ x • g x) (x, y)‖ ≤
      ‖((M : ℝ) • U.indicator g) y‖ * ‖fracLipKernel p s δ⁻¹ 1 (x - y)‖ := by
  have hKU' : K ⊆ U := (self_subset_thickening hδ K).trans hKU
  have hφx : φ x = 0 := notMem_support.1 fun h ↦ hx (hKU' (hφK h))
  by_cases hy : y ∈ K
  · have hxy : δ ≤ ‖x - y‖ := by
      by_contra h
      exact hx (hKU (mem_thickening_iff.2 ⟨y, hy, by rw [dist_eq_norm]; linarith⟩))
    have hr : 0 ≤ ‖x - y‖ ^ (-(s + Module.finrank ℝ E * p⁻¹.toReal)) :=
      Real.rpow_nonneg (norm_nonneg _) _
    simp only [fracDiffQuot_apply, hφx, zero_smul, zero_sub, norm_smul, norm_neg,
      Real.norm_of_nonneg hr, Pi.smul_apply, indicator_of_mem (hKU' hy),
      Real.norm_of_nonneg M.coe_nonneg, fracLipKernel,
      min_eq_right ((one_le_inv_mul₀ hδ).2 hxy), mul_one]
    rw [mul_comm]
    gcongr
    exact hφM y (hKU' hy)
  · simp only [fracDiffQuot_apply, hφx, notMem_support.1 fun h ↦ hy (hφK h),
      zero_smul, sub_zero, smul_zero, norm_zero]
    positivity

/-- **Localization from a set to the whole space.** Let `U` be measurable, `δ > 0`, and let `φ`
vanish outside `K`, where the `δ`-neighbourhood of `K` lies in `U`; let `φ` be `L`-Lipschitz on
`U` with `‖φ‖ ≤ M` on `U`. Then for `1 ≤ p < ∞`, `s ≥ 0` and `g` a.e. strongly measurable on `U`,
`[φ g]_{W^{s,p}(E)} ≤ M [g]_{W^{s,p}(U)} + (L^s (2M)^{1-s} + 2 M δ^{-s}) c ‖g‖_{Lᵖ(U)}`,
`c = ‖κ_{1,1}‖_{Lᵖ}`. The values of `g` outside `U` play no role. -/
theorem fracDiffENorm_univ_smul_le_of_thickening_subset (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hs : 0 ≤ s)
    {U K : Set E} (hU : MeasurableSet U) {δ : ℝ} (hδ : 0 < δ) (hKU : thickening δ K ⊆ U)
    {φ : E → 𝕜} {L M : ℝ≥0} (hφK : support φ ⊆ K) (hφL : LipschitzOnWith L φ U)
    (hφM : ∀ x ∈ U, ‖φ x‖ ≤ M) {g : E → G} (hg : AEStronglyMeasurable g (μ.restrict U)) :
    fracDiffENorm μ univ p s (fun x ↦ φ x • g x) ≤ M * fracDiffENorm μ U p s g +
      (ENNReal.ofReal (L ^ s * (2 * M) ^ (1 - s)) + 2 * M * ENNReal.ofReal (δ ^ (-s))) *
        eLpNorm (fracLipKernel p s 1 1) p μ * eLpNorm g p (μ.restrict U) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp'
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  set c := eLpNorm (fracLipKernel (E := E) p s 1 1) p μ
  set N := eLpNorm g p (μ.restrict U)
  set A := M * fracDiffENorm μ U p s g + ENNReal.ofReal (L ^ s * (2 * M) ^ (1 - s)) * c * N
  set B := M * N * (ENNReal.ofReal (δ ^ (-s)) * c)
  have hφg : AEStronglyMeasurable (fun x ↦ φ x • g x) μ := by
    have e : (fun x ↦ φ x • g x) = U.indicator fun x ↦ φ x • g x :=
      (indicator_eq_self.2 fun x hx ↦ hKU (self_subset_thickening hδ K
        (hφK fun h ↦ hx (by simp [h])))).symm
    rw [e]
    exact (aestronglyMeasurable_indicator_iff hU).2
      ((hφL.continuousOn.aestronglyMeasurable hU).smul hg)
  have hQm := (hφg.fracDiffQuot p s).mono_ac
    ((Measure.restrict_le_self (μ := μ) (s := Uᶜ)).absolutelyContinuous.prod
      (Measure.AbsolutelyContinuous.rfl (μ := μ)))
  -- on `Uᶜ × E`: only pairs at distance `≥ δ` contribute
  have hoff : ∫⁻ z, ‖fracDiffQuot p s (fun x ↦ φ x • g x) z‖ₑ ^ p.toReal
      ∂(μ.restrict Uᶜ).prod μ ≤ B ^ p.toReal := by
    rw [← eLpNorm_rpow_toReal_eq_lintegral hp₀ hp' hQm]
    refine ENNReal.rpow_le_rpow ?_ hq.le
    refine (eLpNorm_prod_le_of_le_mul hp₀ hp' Measure.restrict_le_self hQm
      (((aestronglyMeasurable_indicator_iff hU).2 hg).const_smul (M : ℝ))
      (measurable_fracLipKernel (E := E) p s δ⁻¹ 1).stronglyMeasurable ?_).trans ?_
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hU.compl)]
        with ⟨x, y⟩ hx
      exact norm_fracDiffQuot_smul_le_of_notMem hδ hKU hφK hφM g hx y
    · have hk' := eLpNorm_fracLipKernel_le (μ := μ) hp₀ hp' hs (inv_nonneg.2 hδ.le) zero_le_one
      rw [Real.one_rpow, mul_one, Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le] at hk'
      rw [eLpNorm_const_smul, eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet,
        Real.eNorm_eq_ofReal M.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact mul_le_mul_right hk' _
  -- assembly: `[φ g]ᵖ ≤ Aᵖ + 2 Bᵖ ≤ (A + B + B)ᵖ`
  refine ((ENNReal.rpow_le_rpow_iff hq).1 ?_ : _ ≤ A + B + B).trans_eq (by ring)
  calc _ ≤ A ^ p.toReal + 2 * B ^ p.toReal :=
        (fracDiffENorm_univ_rpow_le_add_two_mul hp₀ hp' hU hφg).trans (add_le_add
          (ENNReal.rpow_le_rpow (fracDiffENorm_smul_le_of_lipschitzOnWith hp hp' hs
            hU.nullMeasurableSet hφL hφM hg) hq.le) (mul_le_mul' le_rfl hoff))
    _ ≤ (A + B + B) ^ p.toReal := by
        rw [two_mul, ← add_assoc]
        exact (add_le_add (ENNReal.add_rpow_le_rpow_add A B hq1) le_rfl).trans
          (ENNReal.add_rpow_le_rpow_add _ _ hq1)

end Multiplier

/-! ### Compactly supported Lipschitz functions -/

section Support

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞} {s : ℝ}

local notation "n" => (Module.finrank ℝ E : ℝ)

omit [μ.IsAddHaarMeasure] in
/-- **Seminorm of a Lipschitz function supported in `K`**: if `g` is `L`-Lipschitz with
`‖g‖ ≤ M` and `g = 0` outside `K` (any set), then for `0 < p < ∞`,
`[g]_{W^{s,p}(E)}ᵖ ≤ 2 μ(K) ‖κ_{L,2M}‖_{Lᵖ}ᵖ` (`PDEResLib.fracLipKernel`). -/
theorem fracDiffENorm_rpow_le_of_support_subset [μ.IsAddLeftInvariant] [SigmaFinite μ]
    (hp₀ : p ≠ 0) (hp : p ≠ ⊤) {g : E → G}
    {L M : ℝ≥0} (hgL : LipschitzWith L g) (hgM : ∀ x, ‖g x‖ ≤ M) {K : Set E}
    (hK : support g ⊆ K) :
    fracDiffENorm μ univ p s g ^ p.toReal ≤
      2 * μ K * eLpNorm (fracLipKernel p s L (2 * M)) p μ ^ p.toReal := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  set K' := toMeasurable μ K
  have hK' : MeasurableSet K' := measurableSet_toMeasurable μ K
  set k := fracLipKernel (E := E) p s L (2 * M)
  have hk : Measurable fun h ↦ ‖k h‖ₑ ^ p.toReal :=
    (measurable_fracLipKernel _ _ _ _).eNorm.pow_const _
  have hm := hgL.continuous.aestronglyMeasurable (μ := μ)
  have h0 : fracDiffENorm μ K'ᶜ p s g = 0 := by
    rw [fracDiffENorm_congr_ae (g := 0), fracDiffENorm_zero]
    filter_upwards [ae_restrict_mem hK'.compl] with x hx
    exact notMem_support.1 fun h ↦ hx (subset_toMeasurable _ _ (hK h))
  have hpt : ∀ z : E × E, ‖fracDiffQuot p s g z‖ₑ ^ p.toReal ≤ ‖k (z.2 - z.1)‖ₑ ^ p.toReal := by
    intro z
    refine ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.2 ?_) hq.le
    rw [← neg_sub, show k (-(z.1 - z.2)) = _ from fracLipKernel_neg _ _ _]
    exact (norm_fracDiffQuot_le_fracLipKernel (hgL.norm_sub_le _ _) ((norm_sub_le_of_le (hgM _)
      (hgM _)).trans_eq (two_mul _).symm)).trans (Real.le_norm_self _)
  refine (fracDiffENorm_univ_rpow_le_add_two_mul hp₀ hp hK'.compl hm).trans ?_
  rw [h0, ENNReal.zero_rpow_of_pos hq, zero_add, compl_compl, mul_assoc, ← measure_toMeasurable K,
    eLpNorm_rpow_toReal_eq_lintegral hp₀ hp (measurable_fracLipKernel _ _ _ _).aestronglyMeasurable]
  refine mul_le_mul' le_rfl ((lintegral_mono hpt).trans_eq ?_)
  rw [lintegral_prod (fun z : E × E ↦ ‖k (z.2 - z.1)‖ₑ ^ p.toReal)
    (hk.comp (measurable_snd.sub measurable_fst)).aemeasurable]
  simp_rw [lintegral_sub_right_eq_self (fun h ↦ ‖k h‖ₑ ^ p.toReal)]
  rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]

/-- **Quantitative bound for a Lipschitz function supported in `K`**: if `g` is `L`-Lipschitz
with `‖g‖ ≤ M` and `g = 0` outside `K`, then for `0 < p < ∞` and `s ≥ 0`,
`[g]_{W^{s,p}(E)} ≤ (2 μ(K))^{1/p} L^s (2M)^{1-s} c`, `c = ‖κ_{1,1}‖_{Lᵖ}` (explicit value in
`PDEResLib.eLpNorm_fracLipKernel`). -/
theorem fracDiffENorm_le_of_support_subset (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (hs : 0 ≤ s) {g : E → G}
    {L M : ℝ≥0} (hgL : LipschitzWith L g) (hgM : ∀ x, ‖g x‖ ≤ M) {K : Set E}
    (hK : support g ⊆ K) :
    fracDiffENorm μ univ p s g ≤ (2 * μ K) ^ p.toReal⁻¹ *
      ENNReal.ofReal (L ^ s * (2 * M) ^ (1 - s)) * eLpNorm (fracLipKernel p s 1 1) p μ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  refine (ENNReal.rpow_le_rpow_iff hq).1 ?_
  calc fracDiffENorm μ univ p s g ^ p.toReal
      ≤ 2 * μ K * eLpNorm (fracLipKernel p s L (2 * M)) p μ ^ p.toReal :=
        fracDiffENorm_rpow_le_of_support_subset hp₀ hp hgL hgM hK
    _ ≤ 2 * μ K * (ENNReal.ofReal (L ^ s * (2 * M) ^ (1 - s)) *
          eLpNorm (fracLipKernel p s 1 1) p μ) ^ p.toReal := by
        gcongr
        exact_mod_cast eLpNorm_fracLipKernel_le hp₀ hp hs L.coe_nonneg (2 * M).coe_nonneg
    _ = _ := by
        rw [mul_assoc ((2 * μ K) ^ p.toReal⁻¹),
          ENNReal.mul_rpow_of_nonneg ((2 * μ K) ^ p.toReal⁻¹) _ hq.le,
          ENNReal.rpow_inv_rpow hq.ne']

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- **Near/far bound on the kernel**: for `0 < p < ∞`, `L, B ≥ 0` and a threshold `R > 0`,
`‖κ_{L,B}(h)‖ᵖ ≤ Lᵖ ‖h‖^{(1-s)p - n}` for `‖h‖ < R` and `≤ Bᵖ ‖h‖^{-(n+sp)}` for `‖h‖ ≥ R`. -/
theorem enorm_fracLipKernel_rpow_le (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (L B : ℝ≥0) {R : ℝ} (h : E) :
    ‖fracLipKernel p s L B h‖ₑ ^ p.toReal ≤
      if ‖h‖ < R then (L : ℝ≥0∞) ^ p.toReal * ‖h‖ₑ ^ ((1 - s) * p.toReal - n)
      else (B : ℝ≥0∞) ^ p.toReal * ‖h‖ₑ ^ (-(n + s * p.toReal)) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rcases eq_or_ne h 0 with rfl | h0
  · simp [fracLipKernel, ENNReal.zero_rpow_of_pos hq]
  have hr0 : ‖h‖ₑ ≠ 0 := eNorm_ne_zero.2 h0
  rw [enorm_fracLipKernel_rpow hp₀ hp L.coe_nonneg B.coe_nonneg, div_eq_mul_inv,
    ← ENNReal.rpow_neg]
  split_ifs
  · calc ENNReal.ofReal (min (L * ‖h‖) B) ^ p.toReal * ‖h‖ₑ ^ (-(n + s * p.toReal))
        ≤ ENNReal.ofReal (L * ‖h‖) ^ p.toReal * ‖h‖ₑ ^ (-(n + s * p.toReal)) := by
          gcongr
          exact min_le_left _ _
      _ = _ := by
          rw [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm,
            ENNReal.mul_rpow_of_nonneg _ _ hq.le, mul_assoc,
            ← ENNReal.rpow_add _ _ hr0 eNorm_ne_top]
          congr 2
          ring
  · gcongr
    exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq ENNReal.ofReal_coe_nnreal

/-- **Near/far form of the quantitative bound**: if `g` is `L`-Lipschitz with `‖g‖ ≤ M` and
`g = 0` outside `K`, then for `0 < p < ∞`, `0 < s < 1` and every threshold `R > 0`,
`[g]_{W^{s,p}(E)}ᵖ ≤ 2 μ(K) (Lᵖ n R^{(1-s)p} / ((1-s)p) + (2M)ᵖ n R^{-sp} / (sp)) μ(B(0,1))`.
Taking `R = 1/c` gives the bound `[g] ≲ c^s` for functions oscillating at frequency `c`. -/
theorem fracDiffENorm_rpow_le_near_far_of_support_subset [Nontrivial E] (hp₀ : p ≠ 0)
    (hp : p ≠ ⊤) (hs₀ : 0 < s) (hs₁ : s < 1) {R : ℝ} (hR : 0 < R) {g : E → G} {L M : ℝ≥0}
    (hgL : LipschitzWith L g) (hgM : ∀ x, ‖g x‖ ≤ M) {K : Set E} (hK : support g ⊆ K) :
    fracDiffENorm μ univ p s g ^ p.toReal ≤ 2 * μ K *
      (((L : ℝ≥0∞) ^ p.toReal * ENNReal.ofReal (n * R ^ ((1 - s) * p.toReal) /
          ((1 - s) * p.toReal)) +
        ((2 * M : ℝ≥0) : ℝ≥0∞) ^ p.toReal * ENNReal.ofReal (n * R ^ (-(s * p.toReal)) /
          (s * p.toReal))) * μ (ball 0 1)) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  refine (fracDiffENorm_rpow_le_of_support_subset hp₀ hp hgL hgM hK).trans ?_
  gcongr
  rw [eLpNorm_rpow_toReal_eq_lintegral hp₀ hp
    (measurable_fracLipKernel _ _ _ _).aestronglyMeasurable,
    ← lintegral_near_far_profile μ hs₀ hs₁ hq hR
    (by finiteness) (by finiteness)]
  exact lintegral_mono fun h ↦ by exact_mod_cast enorm_fracLipKernel_rpow_le hp₀ hp L (2 * M) h

/-- **Finiteness for Lipschitz functions with support of finite measure**: if `g` is Lipschitz
and bounded and vanishes outside a set of finite measure, then `[g]_{W^{s,p}(Ω)} < ∞` for every
set `Ω`, `0 < p < ∞` and `0 < s < 1`. -/
theorem fracDiffENorm_lt_top_of_lipschitzWith (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (hs₀ : 0 < s)
    (hs₁ : s < 1) (Ω : Set E) {g : E → G} {L M : ℝ≥0} (hgL : LipschitzWith L g)
    (hgM : ∀ x, ‖g x‖ ≤ M) {K : Set E} (hK : support g ⊆ K) (hKμ : μ K ≠ ⊤) :
    fracDiffENorm μ Ω p s g < ⊤ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hk := (eLpNorm_fracLipKernel_lt_top μ hp₀ hp hs₀ hs₁ L.coe_nonneg (2 * M).coe_nonneg).ne
  exact (fracDiffENorm_le_univ g).trans_lt ((ENNReal.rpow_lt_top_iff_of_pos hq).1
    ((fracDiffENorm_rpow_le_of_support_subset hp₀ hp hgL hgM hK).trans_lt (by finiteness)))

/-- **`C¹` functions with compact support** have finite Gagliardo seminorm: for
`g ∈ C¹_c(E; G)`, every set `Ω`, `0 < p < ∞` and `0 < s < 1`, `[g]_{W^{s,p}(Ω)} < ∞`. -/
theorem fracDiffENorm_lt_top_of_contDiff (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (hs₀ : 0 < s) (hs₁ : s < 1)
    (Ω : Set E) {g : E → G} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    fracDiffENorm μ Ω p s g < ⊤ := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hg one_ne_zero
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hg.continuous
  exact fracDiffENorm_lt_top_of_lipschitzWith hp₀ hp hs₀ hs₁ Ω hL
    (fun x ↦ (hC x).trans (Real.le_coe_toNNReal C)) (subset_tsupport g)
    hc.isCompact.measure_lt_top.ne

end Support

/-! ### `C¹` multipliers on bounded sets -/

section Bounded

/-- A function continuous on the closure of a bounded set `U` of a proper space is bounded
on `U`. -/
theorem exists_norm_le_of_isBounded {X F : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [SeminormedAddGroup F] {U : Set X} (hU : Bornology.IsBounded U) {g : X → F}
    (hg : ContinuousOn g (closure U)) : ∃ M : ℝ≥0, ∀ x ∈ U, ‖g x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hU.isCompact_closure.exists_bound_of_continuousOn hg
  exact ⟨C.toNNReal, fun x hx ↦ (hC x (subset_closure hx)).trans (Real.le_coe_toNNReal C)⟩

/-- A `C¹` function on a finite-dimensional space is Lipschitz on every bounded set (mean value
inequality on the closed convex hull, which is compact). -/
theorem exists_lipschitzOnWith_of_isBounded {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : Bornology.IsBounded U) {φ : E → F} (hφ : ContDiff ℝ 1 φ) :
    ∃ L, LipschitzOnWith L φ U := by
  obtain ⟨L, hL⟩ := hφ.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_convexHull ℝ U).closure (isBounded_convexHull.2 hU).isCompact_closure
  exact ⟨L, hL.mono ((subset_convexHull ℝ U).trans subset_closure)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedSpace 𝕜 G] {p : ℝ≥0∞} {s : ℝ}

/-- **`C¹` multipliers on bounded sets**: for a bounded set `Ω` (not necessarily measurable),
`φ ∈ C¹(E; 𝕜)`, `1 ≤ p < ∞`, `0 < s < 1` and `g` a.e. strongly measurable on `Ω` with
`[g]_{W^{s,p}(Ω)} < ∞` and `g ∈ Lᵖ(Ω)`, the product has `[φ g]_{W^{s,p}(Ω)} < ∞`. -/
theorem fracDiffENorm_smul_lt_top_of_contDiff (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hs₀ : 0 < s)
    (hs₁ : s < 1) {Ω : Set E} (hΩ : Bornology.IsBounded Ω) {φ : E → 𝕜} (hφ : ContDiff ℝ 1 φ)
    {g : E → G} (hg : AEStronglyMeasurable g (μ.restrict Ω)) (hgs : fracDiffENorm μ Ω p s g < ⊤)
    (hg₂ : eLpNorm g p (μ.restrict Ω) < ⊤) :
    fracDiffENorm μ Ω p s (fun x ↦ φ x • g x) < ⊤ := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_isBounded hΩ.closure hφ
  obtain ⟨M, hM⟩ := exists_norm_le_of_isBounded hΩ.closure hφ.continuous.continuousOn
  exact fracDiffENorm_smul_lt_top_of_ae_mem hp hp' hs₀ hs₁ ae_restrict_mem_closure hL hM hg hgs hg₂

end Bounded

end PDEResLib
