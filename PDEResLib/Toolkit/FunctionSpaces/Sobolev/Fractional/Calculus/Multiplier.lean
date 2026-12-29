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
  `PDEResLib.fracDiffENorm_smul_lt_top_of_lipschitzOnWith`.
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
  simp only [fracDiffQuot_apply]
  rw [smul_comm (φ z.1), smul_assoc, ← smul_add]
  congr 1
  rw [smul_sub, sub_smul]
  abel

/-- **Pointwise product bound**: `‖Q_{φ g}(x, y)‖ ≤ ‖φ x‖ ‖Q_g(x, y)‖ +
‖g y‖ ‖x - y‖^{-(s+n/p)} ‖φ x - φ y‖` (no structure on `𝕜` beyond a normed field acting on
`G`). -/
theorem norm_fracDiffQuot_smul_le (φ : E → 𝕜) (g : E → G) (z : E × E) :
    ‖fracDiffQuot p s (fun x ↦ φ x • g x) z‖ ≤ ‖φ z.1‖ * ‖fracDiffQuot p s g z‖ +
      ‖g z.2‖ * (‖z.1 - z.2‖ ^ (-(s + n * p⁻¹.toReal)) * ‖φ z.1 - φ z.2‖) := by
  have hr : 0 ≤ ‖z.1 - z.2‖ ^ (-(s + n * p⁻¹.toReal)) := Real.rpow_nonneg (norm_nonneg _) _
  simp only [fracDiffQuot_apply, norm_smul, Real.norm_of_nonneg hr]
  have h : φ z.1 • g z.1 - φ z.2 • g z.2 = φ z.1 • (g z.1 - g z.2) + (φ z.1 - φ z.2) • g z.2 := by
    rw [smul_sub, sub_smul, sub_add_sub_cancel]
  calc ‖z.1 - z.2‖ ^ (-(s + n * p⁻¹.toReal)) * ‖φ z.1 • g z.1 - φ z.2 • g z.2‖
      ≤ ‖z.1 - z.2‖ ^ (-(s + n * p⁻¹.toReal)) *
          (‖φ z.1‖ * ‖g z.1 - g z.2‖ + ‖φ z.1 - φ z.2‖ * ‖g z.2‖) := by
        rw [h]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hr
        rw [norm_smul, norm_smul]
    _ = _ := by ring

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
/-- The multiplier bound with the kernel norm, for a multiplier which is `L`-Lipschitz and bounded
by `M` on a set `V` containing a.e. point of `Ω`. -/
private theorem fracDiffENorm_smul_le_aux [μ.IsAddLeftInvariant] [SigmaFinite μ]
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) {Ω V : Set E}
    (hΩV : ∀ᵐ x ∂μ.restrict Ω, x ∈ V) {φ : E → 𝕜} {L M : ℝ≥0} (hφL : LipschitzOnWith L φ V)
    (hφM : ∀ x ∈ V, ‖φ x‖ ≤ M) {g : E → G} (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    fracDiffENorm μ Ω p s (fun x ↦ φ x • g x) ≤ M * fracDiffENorm μ Ω p s g +
      eLpNorm (fracLipKernel p s L (2 * M)) p μ * eLpNorm g p (μ.restrict Ω) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set k := fracLipKernel (E := E) p s L (2 * M)
  have hk : StronglyMeasurable k := (measurable_fracLipKernel _ _ _ _).stronglyMeasurable
  have hae : ∀ᵐ z ∂(μ.restrict Ω).prod (μ.restrict Ω), z.1 ∈ V ∧ z.2 ∈ V :=
    (Measure.quasiMeasurePreserving_fst.ae hΩV).and (Measure.quasiMeasurePreserving_snd.ae hΩV)
  have hpt : ∀ᵐ z ∂(μ.restrict Ω).prod (μ.restrict Ω),
      ‖fracDiffQuot p s (fun x ↦ φ x • g x) z‖ ≤
        ((M : ℝ) • fun z ↦ ‖fracDiffQuot p s g z‖) z + ‖g z.2‖ * ‖k (z.1 - z.2)‖ := by
    filter_upwards [hae] with z ⟨h₁, h₂⟩
    refine (norm_fracDiffQuot_smul_le φ g z).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (hφM _ h₁) (norm_nonneg _)
    · refine mul_le_mul_of_nonneg_left ((rpow_mul_le_fracLipKernel (hφL.norm_sub_le h₁ h₂)
        ?_).trans (Real.le_norm_self _)) (norm_nonneg _)
      calc ‖φ z.1 - φ z.2‖ ≤ ‖φ z.1‖ + ‖φ z.2‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hφM _ h₁) (hφM _ h₂)
        _ = ((2 * M : ℝ≥0) : ℝ) := by push_cast; ring
  have hφm : AEStronglyMeasurable φ (μ.restrict Ω) :=
    hφL.continuousOn.aestronglyMeasurable_of_ae_mem hΩV
  have hgm := hg.fracDiffQuot p s
  have h₁ : AEStronglyMeasurable ((M : ℝ) • fun z ↦ ‖fracDiffQuot p s g z‖)
      ((μ.restrict Ω).prod (μ.restrict Ω)) := hgm.norm.const_smul _
  have h₂ : AEStronglyMeasurable (fun z : E × E ↦ ‖g z.2‖ * ‖k (z.1 - z.2)‖)
      ((μ.restrict Ω).prod (μ.restrict Ω)) :=
    hg.comp_snd.norm.mul (hk.comp_measurable
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable.norm
  rw [fracDiffENorm, fracDiffENorm]
  refine (eLpNorm_mono_eNorm_ae (g := ((M : ℝ) • fun z ↦ ‖fracDiffQuot p s g z‖) +
    fun z : E × E ↦ ‖g z.2‖ * ‖k (z.1 - z.2)‖) ((hφm.smul hg).fracDiffQuot p s)
    (hpt.mono fun z hz ↦ ?_)).trans
    ((eLpNorm_add_le hp).trans (add_le_add ?_ ?_))
  · rw [← ofReal_norm, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hz.trans (le_abs_self _))
  · rw [eLpNorm_const_smul, eLpNorm_norm _ hgm, Real.eNorm_eq_ofReal M.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
  · rw [mul_comm]
    exact eLpNorm_prod_le_of_le_mul hp₀ hp' (ν₀ := μ) Measure.restrict_le_self (by fun_prop) hg hk
      (ae_of_all _ fun z ↦ by rw [norm_mul, norm_norm, norm_norm])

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
        eLpNorm g p (μ.restrict Ω) := by
  refine (fracDiffENorm_smul_le_aux hp hp' (ae_restrict_mem₀ hΩ) hφL hφM hg).trans ?_
  gcongr
  exact_mod_cast eLpNorm_fracLipKernel_le (zero_lt_one.trans_le hp).ne' hp' hs L.coe_nonneg
    (2 * M).coe_nonneg

/-- **Finiteness for Lipschitz multipliers on a set**: if `φ` is Lipschitz and bounded on a
null-measurable `Ω`, `1 ≤ p < ∞`, `0 < s < 1`, `[g]_{W^{s,p}(Ω)} < ∞` and `g ∈ Lᵖ(Ω)`, then
`[φ g]_{W^{s,p}(Ω)} < ∞`. -/
theorem fracDiffENorm_smul_lt_top_of_lipschitzOnWith (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hs₀ : 0 < s)
    (hs₁ : s < 1) {Ω : Set E} (hΩ : NullMeasurableSet Ω μ) {φ : E → 𝕜} {L M : ℝ≥0}
    (hφL : LipschitzOnWith L φ Ω) (hφM : ∀ x ∈ Ω, ‖φ x‖ ≤ M) {g : E → G}
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) (hgs : fracDiffENorm μ Ω p s g < ⊤)
    (hg₂ : eLpNorm g p (μ.restrict Ω) < ⊤) :
    fracDiffENorm μ Ω p s (fun x ↦ φ x • g x) < ⊤ := by
  refine (fracDiffENorm_smul_le_aux hp hp' (ae_restrict_mem₀ hΩ) hφL hφM hg).trans_lt ?_
  refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top hgs,
    ENNReal.mul_lt_top ?_ hg₂⟩
  exact eLpNorm_fracLipKernel_lt_top μ (zero_lt_one.trans_le hp).ne' hp' hs₀ hs₁ L.coe_nonneg
    (2 * M).coe_nonneg

/-- **Lipschitz multipliers**: if `φ` is `L`-Lipschitz with `‖φ‖ ≤ M`, then for every set `Ω`,
`1 ≤ p < ∞`, `s ≥ 0` and `g` a.e. strongly measurable on `Ω`,
`[φ g]_{W^{s,p}(Ω)} ≤ M [g]_{W^{s,p}(Ω)} + L^s (2M)^{1-s} c ‖g‖_{Lᵖ(Ω)}`,
`c = ‖κ_{1,1}‖_{Lᵖ}`. -/
theorem fracDiffENorm_smul_le_of_lipschitzWith (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hs : 0 ≤ s)
    (Ω : Set E) {φ : E → 𝕜} {L M : ℝ≥0} (hφL : LipschitzWith L φ) (hφM : ∀ x, ‖φ x‖ ≤ M)
    {g : E → G} (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    fracDiffENorm μ Ω p s (fun x ↦ φ x • g x) ≤ M * fracDiffENorm μ Ω p s g +
      ENNReal.ofReal (L ^ s * (2 * M) ^ (1 - s)) * eLpNorm (fracLipKernel p s 1 1) p μ *
        eLpNorm g p (μ.restrict Ω) := by
  refine (fracDiffENorm_smul_le_aux hp hp' (ae_of_all _ (mem_univ (α := E)))
    (hφL.lipschitzOnWith (s := univ)) (fun x _ ↦ hφM x) hg).trans ?_
  gcongr
  exact_mod_cast eLpNorm_fracLipKernel_le (zero_lt_one.trans_le hp).ne' hp' hs L.coe_nonneg
    (2 * M).coe_nonneg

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
  set Q := fracDiffQuot p s (fun x ↦ φ x • g x)
  set A := M * fracDiffENorm μ U p s g + ENNReal.ofReal (L ^ s * (2 * M) ^ (1 - s)) * c * N
  set B := M * N * (ENNReal.ofReal (δ ^ (-s)) * c)
  have hKU' : K ⊆ U := (self_subset_thickening hδ K).trans hKU
  have hφU : ∀ x ∉ U, φ x = 0 := fun x hx ↦ notMem_support.1 fun h ↦ hx (hKU' (hφK h))
  have hφgU : AEStronglyMeasurable (fun x ↦ φ x • g x) (μ.restrict U) :=
    (hφL.continuousOn.aestronglyMeasurable hU).smul hg
  have hφg : AEStronglyMeasurable (fun x ↦ φ x • g x) μ := by
    have e : (fun x ↦ φ x • g x) = U.indicator fun x ↦ φ x • g x := by
      refine (indicator_eq_self.2 fun x hx ↦ ?_).symm
      by_contra h
      exact hx (by simp [hφU x h])
    rw [e]
    exact (aestronglyMeasurable_indicator_iff hU).2 hφgU
  have hQm : AEStronglyMeasurable Q (μ.prod μ) := hφg.fracDiffQuot p s
  have hQm' : AEStronglyMeasurable Q ((μ.restrict Uᶜ).prod μ) :=
    hQm.mono_ac (Measure.restrict_le_self.absolutelyContinuous.prod
      Measure.AbsolutelyContinuous.rfl)
  -- on `U × U`: the multiplier bound on `U`
  have hUU : ∫⁻ z in U ×ˢ U, ‖Q z‖ₑ ^ p.toReal ∂μ.prod μ ≤ A ^ p.toReal := by
    rw [← Measure.prod_restrict,
      ← eLpNorm_rpow_toReal_eq_lintegral hp₀ hp' (hφgU.fracDiffQuot p s)]
    exact ENNReal.rpow_le_rpow (fracDiffENorm_smul_le_of_lipschitzOnWith hp hp' hs
      hU.nullMeasurableSet hφL hφM hg) hq.le
  -- on `Uᶜ × E`: only pairs at distance `≥ δ` contribute
  have hoff : ∫⁻ z, ‖Q z‖ₑ ^ p.toReal ∂(μ.restrict Uᶜ).prod μ ≤ B ^ p.toReal := by
    rw [← eLpNorm_rpow_toReal_eq_lintegral hp₀ hp' hQm']
    refine ENNReal.rpow_le_rpow ?_ hq.le
    have hk := measurable_fracLipKernel (E := E) p s δ⁻¹ 1
    refine (eLpNorm_prod_le_of_le_mul hp₀ hp' Measure.restrict_le_self hQm'
      (((aestronglyMeasurable_indicator_iff hU).2 hg).const_smul (M : ℝ)) hk.stronglyMeasurable
      ?_).trans ?_
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hU.compl)] with z hz
      obtain ⟨x, y⟩ := z
      simp only [mem_compl_iff] at hz
      have hr : 0 ≤ ‖x - y‖ ^ (-(s + Module.finrank ℝ E * p⁻¹.toReal)) :=
        Real.rpow_nonneg (norm_nonneg _) _
      by_cases hy : y ∈ K
      · have hxy : δ ≤ ‖x - y‖ := by
          by_contra h
          exact hz (hKU (mem_thickening_iff.2 ⟨y, hy, by rw [dist_eq_norm]; linarith⟩))
        have hmin : min (δ⁻¹ * ‖x - y‖) 1 = 1 :=
          min_eq_right ((one_le_inv_mul₀ hδ).2 hxy)
        simp only [Q, fracDiffQuot_apply, hφU x hz, zero_smul, zero_sub, norm_smul, norm_neg,
          Real.norm_of_nonneg hr, Pi.smul_apply, indicator_of_mem (hKU' hy),
          Real.norm_of_nonneg M.coe_nonneg, fracLipKernel, hmin, mul_one]
        have := hφM y (hKU' hy)
        calc ‖x - y‖ ^ (-(s + Module.finrank ℝ E * p⁻¹.toReal)) * (‖φ y‖ * ‖g y‖)
            ≤ ‖x - y‖ ^ (-(s + Module.finrank ℝ E * p⁻¹.toReal)) * (M * ‖g y‖) := by gcongr
          _ = _ := by ring
      · simp only [Q, fracDiffQuot_apply, hφU x hz, notMem_support.1 fun h ↦ hy (hφK h),
          zero_smul, sub_zero, smul_zero, norm_zero]
        positivity
    · have hk' := eLpNorm_fracLipKernel_le (μ := μ) hp₀ hp' hs (inv_nonneg.2 hδ.le) zero_le_one
      rw [Real.one_rpow, mul_one, Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le] at hk'
      rw [eLpNorm_const_smul, eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet,
        Real.eNorm_eq_ofReal M.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact mul_le_mul_right hk' _
  -- the symmetry `‖Q(y, x)‖ = ‖Q(x, y)‖`
  have hswap : ∀ z : E × E, ‖Q z.swap‖ₑ ^ p.toReal = ‖Q z‖ₑ ^ p.toReal := fun z ↦ by
    rw [← ofReal_norm, ← ofReal_norm, norm_fracDiffQuot_swap]
  -- assembly: `[φ g]ᵖ ≤ Aᵖ + Bᵖ + Bᵖ ≤ (A + B + B)ᵖ`
  have hsplit : ∫⁻ z, ‖Q z‖ₑ ^ p.toReal ∂μ.prod μ ≤ (A + B + B) ^ p.toReal := by
    rw [← lintegral_add_compl _ (hU.prod hU), compl_prod_eq_union]
    calc _ ≤ A ^ p.toReal + (B ^ p.toReal + B ^ p.toReal) :=
          add_le_add hUU ((lintegral_union_le _ _ _).trans (add_le_add ?_ ?_))
      _ ≤ (A + B + B) ^ p.toReal := by
          rw [← add_assoc]
          exact (add_le_add (ENNReal.add_rpow_le_rpow_add A B hq1) le_rfl).trans
            (ENNReal.add_rpow_le_rpow_add _ _ hq1)
    · rwa [← Measure.prod_restrict, Measure.restrict_univ]
    · rw [← Measure.prod_restrict, Measure.restrict_univ, ← lintegral_prod_swap]
      simp_rw [hswap]
      exact hoff
  have hfin : fracDiffENorm μ univ p s (fun x ↦ φ x • g x) ≤ A + B + B := by
    rw [fracDiffENorm_univ]
    refine (ENNReal.rpow_le_rpow_iff hq).1 ?_
    rw [eLpNorm_rpow_toReal_eq_lintegral hp₀ hp' hQm]
    exact hsplit
  refine hfin.trans_eq ?_
  simp only [A, B]
  ring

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
  set k : E → ℝ≥0∞ := fun h ↦ ‖fracLipKernel p s L (2 * M) h‖ₑ ^ p.toReal
  have hk : Measurable k := ((measurable_fracLipKernel _ _ _ _).eNorm).pow_const _
  set χ := K'.indicator (1 : E → ℝ≥0∞)
  have hχ : Measurable χ := measurable_one.indicator hK'
  have hpt : ∀ z : E × E, ‖fracDiffQuot p s g z‖ₑ ^ p.toReal ≤ (χ z.1 + χ z.2) * k (z.1 - z.2) := by
    intro z
    by_cases hz : z.1 ∈ K' ∨ z.2 ∈ K'
    · have h1 : 1 ≤ χ z.1 + χ z.2 := by
        rcases hz with hz | hz
        · exact (indicator_of_mem hz (1 : E → ℝ≥0∞)).symm.le.trans le_self_add
        · exact (indicator_of_mem hz (1 : E → ℝ≥0∞)).symm.le.trans le_add_self
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) h1)
      refine ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.2 ?_) hq.le
      refine (norm_fracDiffQuot_le_fracLipKernel (hgL.norm_sub_le _ _) ?_).trans
        (Real.le_norm_self _)
      calc ‖g z.1 - g z.2‖ ≤ ‖g z.1‖ + ‖g z.2‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hgM _) (hgM _)
        _ = ((2 * M : ℝ≥0) : ℝ) := by push_cast; ring
    · rw [not_or] at hz
      have h₁ : g z.1 = 0 := notMem_support.1 fun h ↦ hz.1 (subset_toMeasurable _ _ (hK h))
      have h₂ : g z.2 = 0 := notMem_support.1 fun h ↦ hz.2 (subset_toMeasurable _ _ (hK h))
      simp [fracDiffQuot_apply, h₁, h₂, ENNReal.zero_rpow_of_pos hq]
  have hI₁ : ∀ x, ∫⁻ y, k (x - y) ∂μ = ∫⁻ h, k h ∂μ := fun x ↦ by
    rw [← lintegral_sub_right_eq_self k x]
    congr 1
    ext y
    simp only [k]
    rw [← neg_sub y x, fracLipKernel_neg]
  have hm₁ : Measurable fun z : E × E ↦ χ z.1 * k (z.1 - z.2) :=
    (hχ.comp measurable_fst).mul (hk.comp (measurable_fst.sub measurable_snd))
  have hm₂ : Measurable fun z : E × E ↦ χ z.2 * k (z.1 - z.2) :=
    (hχ.comp measurable_snd).mul (hk.comp (measurable_fst.sub measurable_snd))
  have hA : ∫⁻ z, χ z.1 * k (z.1 - z.2) ∂μ.prod μ = μ K * ∫⁻ h, k h ∂μ := by
    have h : ∀ x, ∫⁻ y, χ x * k (x - y) ∂μ = χ x * ∫⁻ h, k h ∂μ := fun x ↦ by
      rw [lintegral_const_mul _ (show Measurable fun y ↦ k (x - y) from
        hk.comp (measurable_const.sub measurable_id)), hI₁]
    rw [lintegral_prod _ hm₁.aemeasurable]
    refine (lintegral_congr h).trans ?_
    rw [lintegral_mul_const _ hχ, lintegral_indicator_one hK', measure_toMeasurable]
  have hB : ∫⁻ z, χ z.2 * k (z.1 - z.2) ∂μ.prod μ = μ K * ∫⁻ h, k h ∂μ := by
    have h : ∀ y, ∫⁻ x, χ y * k (x - y) ∂μ = χ y * ∫⁻ h, k h ∂μ := fun y ↦ by
      rw [lintegral_const_mul _ (show Measurable fun x ↦ k (x - y) from
        hk.comp (measurable_id.sub_const _)), lintegral_sub_right_eq_self k]
    rw [lintegral_prod_symm _ hm₂.aemeasurable]
    refine (lintegral_congr h).trans ?_
    rw [lintegral_mul_const _ hχ, lintegral_indicator_one hK', measure_toMeasurable]
  calc fracDiffENorm μ univ p s g ^ p.toReal = ∫⁻ z, ‖fracDiffQuot p s g z‖ₑ ^ p.toReal ∂μ.prod μ :=
        by rw [fracDiffENorm_univ, eLpNorm_rpow_toReal_eq_lintegral hp₀ hp
          (hgL.continuous.aestronglyMeasurable.fracDiffQuot p s)]
    _ ≤ ∫⁻ z, (χ z.1 + χ z.2) * k (z.1 - z.2) ∂μ.prod μ := lintegral_mono hpt
    _ = 2 * μ K * eLpNorm (fracLipKernel p s L (2 * M)) p μ ^ p.toReal := by
        simp_rw [add_mul]
        have hkm : AEStronglyMeasurable (fracLipKernel (E := E) p s L (2 * M)) μ :=
          (measurable_fracLipKernel _ _ _ _).aestronglyMeasurable
        rw [lintegral_add_left hm₁, hA, hB,
          eLpNorm_rpow_toReal_eq_lintegral hp₀ hp (by fun_prop)]
        ring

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
    (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.coe_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.coe_ne_top)]
  exact lintegral_mono fun h ↦ by exact_mod_cast enorm_fracLipKernel_rpow_le hp₀ hp L (2 * M) h

/-- **Finiteness for Lipschitz functions with support of finite measure**: if `g` is Lipschitz
and bounded and vanishes outside a set of finite measure, then `[g]_{W^{s,p}(Ω)} < ∞` for every
set `Ω`, `0 < p < ∞` and `0 < s < 1`. -/
theorem fracDiffENorm_lt_top_of_lipschitzWith (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (hs₀ : 0 < s)
    (hs₁ : s < 1) (Ω : Set E) {g : E → G} {L M : ℝ≥0} (hgL : LipschitzWith L g)
    (hgM : ∀ x, ‖g x‖ ≤ M) {K : Set E} (hK : support g ⊆ K) (hKμ : μ K ≠ ⊤) :
    fracDiffENorm μ Ω p s g < ⊤ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  refine (fracDiffENorm_le_univ g).trans_lt ((ENNReal.rpow_lt_top_iff_of_pos hq).1 ?_)
  refine (fracDiffENorm_rpow_le_of_support_subset hp₀ hp hgL hgM hK).trans_lt ?_
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hKμ.lt_top) ?_
  exact ENNReal.rpow_lt_top_of_nonneg hq.le (eLpNorm_fracLipKernel_lt_top μ hp₀ hp hs₀ hs₁
    L.coe_nonneg (2 * M).coe_nonneg).ne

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
  have hae : ∀ᵐ x ∂μ.restrict Ω, x ∈ closure Ω := by
    refine ae_iff.2 ?_
    change μ.restrict Ω (closure Ω)ᶜ = 0
    rw [Measure.restrict_apply isClosed_closure.measurableSet.compl]
    exact measure_mono_null (fun x hx ↦ hx.1 (subset_closure hx.2)) measure_empty
  refine (fracDiffENorm_smul_le_aux hp hp' hae hL (fun x hx ↦ hM x hx) hg).trans_lt ?_
  refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top hgs,
    ENNReal.mul_lt_top ?_ hg₂⟩
  exact eLpNorm_fracLipKernel_lt_top μ (zero_lt_one.trans_le hp).ne' hp' hs₀ hs₁ L.coe_nonneg
    (2 * M).coe_nonneg

end Bounded

end PDEResLib
