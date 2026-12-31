import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex.RellichLq
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Truncation
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.SobolevInequality

/-!
# The Sobolev inequality `W^{1,p}(Ω) ⊆ L^{p*}(Ω)` on convex sets

Let `E` be a real normed space of finite dimension `n` with an additive Haar measure `μ`,
`1 < p < n` and `p* = np/(n - p)`. On a bounded convex open set `Ω`, every real-valued
`f ∈ W^{1,p}(Ω)` satisfies `‖f‖_{L^{p*}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})`, with `C` depending
on `Ω` only through bounds on its diameter and from below on its measure. No extension operator
is used.

## Main results

* `PDEResLib.exists_rpow_mul_measure_le_lintegral_rpow_mul`: **weak-type `(p, p*)` estimate for
  the Riesz potential of order `1`**, `t^{p*} |{I G ≥ t}| ≤ C ‖G‖_{Lᵖ}^{p*}`.
* `PDEResLib.exists_rpow_mul_measure_lt_enorm_le_of_convex`: **weak-type Sobolev–Poincaré
  inequality** on convex sets, `λ^{p*} |{x ∈ Ω : |Ω|^{-1/p} ‖f‖_{Lᵖ(Ω)} + λ < ‖f x‖}| ≤
  C ‖Df‖_{Lᵖ(Ω)}^{p*}`, for `f ∈ W^{1,p}(Ω; F)`, `F` any Banach space.
* `PDEResLib.exists_eLpNorm_sobolevConjugate_le_of_convex`: **the Sobolev inequality**, uniformly
  over convex sets of diameter `≤ D` and measure `≥ m`;
  `PDEResLib.exists_eLpNorm_sobolevConjugate_le_of_convex_of_isBounded` (one set),
  `PDEResLib.MemWkp.memLp_sobolevConjugate_of_convex` (membership) and
  `PDEResLib.exists_eLpNorm_sobolevConjugate_le_ball` (balls of a fixed radius, uniformly in the
  centre: the local Sobolev inequality on all translates of a cube or a ball).

## Implementation notes

* **Weak type.** The Riesz kernel is split at a radius `δ`: the near part has `L¹` norm `≍ δ`
  (Young's inequality into `Lᵖ` and Chebyshev), the far part has `L^{p'}` norm `≍ δ^{1-n/p}`
  (Hölder, a uniform bound), and `δ` is chosen in terms of `t / ‖G‖_{Lᵖ}`.
* **Sobolev functions.** The pointwise potential bound for smooth functions
  (`PDEResLib.enorm_le_of_contDiffOn_of_convex`) gives the weak-type inequality for test
  functions; it passes to `W^{1,p}(Ω)` along an a.e. convergent sequence of test functions
  (density up to the boundary on convex sets) by continuity of measure from below.
* **Truncation.** The strong inequality follows from the weak one applied to the dyadic slices
  `min ((|f| - a)⁺) a`, `a = τ 2ᵏ` (whose differentials live on the disjoint sets
  `{a < |f| < 2a}`), with the dyadic layer-cake bound `PDEResLib.lintegral_rpow_le_dyadic` and
  `ℓᵖ ⊂ ℓ^{p*}`. The level `τ ≍ |Ω|^{-1/p} ‖f‖_{Lᵖ}` makes the means of the slices negligible.
* `p = 1` is not covered (the far part of the kernel then needs `L^∞` instead of `L^{p'}`).
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### Auxiliary `Lᵖ` facts -/

section Aux

variable {α : Type*} [MeasurableSpace α]

/-- The mean `|Ω|⁻¹ ∫_Ω ‖ψ‖` is at most `|Ω|^{-1/p} ‖ψ‖_{Lᵖ(Ω)}`. -/
private theorem inv_mul_lintegral_le {F : Type*} [NormedAddCommGroup F] {ν : Measure α}
    {Ω : Set α} (hΩ0 : ν Ω ≠ 0) (hΩt : ν Ω ≠ ∞) {ψ : α → F}
    (hψ : AEStronglyMeasurable ψ (ν.restrict Ω)) {p : ℝ} (hp : 1 ≤ p) :
    (ν Ω)⁻¹ * ∫⁻ y in Ω, ‖ψ y‖ₑ ∂ν ≤
      (ν Ω ^ (1 / p))⁻¹ * eLpNorm ψ (ENNReal.ofReal p) (ν.restrict Ω) := by
  have hp0 : 0 < p := by linarith
  have hA : ∫⁻ y in Ω, ‖ψ y‖ₑ ∂ν ≤
      eLpNorm ψ (ENNReal.ofReal p) (ν.restrict Ω) * ν Ω ^ (1 - 1 / p) := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := ENNReal.ofReal p)
      (by simpa using hp) hψ
    rw [eLpNorm_one_eq_lintegral_eNorm (by fun_prop), Measure.restrict_apply_univ,
      ENNReal.toReal_ofReal hp0.le] at this
    simpa using this
  calc (ν Ω)⁻¹ * ∫⁻ y in Ω, ‖ψ y‖ₑ ∂ν
      ≤ (ν Ω)⁻¹ * (eLpNorm ψ (ENNReal.ofReal p) (ν.restrict Ω) * ν Ω ^ (1 - 1 / p)) := by gcongr
    _ = (ν Ω ^ (-1 : ℝ) * ν Ω ^ (1 - 1 / p)) * eLpNorm ψ (ENNReal.ofReal p) (ν.restrict Ω) := by
        rw [ENNReal.rpow_neg_one]; ring
    _ = _ := by
        rw [← ENNReal.rpow_add _ _ hΩ0 hΩt, ← ENNReal.rpow_neg]
        congr 2; ring

end Aux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### The weak-type estimate for the Riesz potential -/

section WeakType

variable [Nontrivial E]

/-- The integral of the `p'`-th power of the truncated kernel, computed in polar coordinates (step
in the proof of `exists_rpow_mul_measure_le_lintegral_rpow_mul`). -/
private theorem exists_rpow_mul_measure_le_lintegral_rpow_mul_h2 (p : ℝ) {n : ℝ}
    (hn_def : n = (finrank ℝ E : ℝ)) {p' : ℝ} (hp'_def : p' = p.conjExponent) (hp'0 : 0 < p')
    {b : ℝ} (hb : b = (1 - n) * p') (hnb : n + b < 0) {B₁ : ℝ≥0∞}
    (hB₁_def : B₁ = μ (ball (0 : E) 1)) {K₂ : ℝ}
    (hK₂_def : K₂ = (n / -(n + b) * B₁.toReal) ^ (1 / p')) (G : E → ℝ≥0∞) (t : ℝ≥0∞) {N : ℝ≥0∞}
    (hN_def : N = eLpNorm G (ENNReal.ofReal p) μ) {T : ℝ} (hT_def : T = t.toReal) {N' : ℝ}
    (hN'_def : N' = N.toReal) {u : ℝ} (hu_def : u = N' / T) {δ : ℝ}
    (hδ_def : δ = (2 * K₂ * u) ^ (p / (n - p))) (hδ0 : 0 < δ) {kf : E → ℝ≥0∞}
    (hkf : kf = (ball (0 : E) δ)ᶜ.indicator fun w ↦ ‖w‖ₑ ^ (1 - n)) :
    ∫⁻ w, kf w ^ p' ∂μ = ENNReal.ofReal (n * δ ^ (n + b) / -(n + b)) * B₁ := by
  subst hkf hδ_def hu_def hN'_def hT_def hN_def hK₂_def hB₁_def hb hp'_def hn_def
  set n : ℝ := (finrank ℝ E : ℝ) with hn_def
  set p' : ℝ := p.conjExponent with hp'_def
  set b : ℝ := (1 - n) * p' with hb
  set B₁ : ℝ≥0∞ := μ (ball (0 : E) 1) with hB₁_def
  set K₂ : ℝ := (n / -(n + b) * B₁.toReal) ^ (1 / p') with hK₂_def
  set N : ℝ≥0∞ := eLpNorm G (ENNReal.ofReal p) μ with hN_def
  set T : ℝ := t.toReal with hT_def
  set N' : ℝ := N.toReal with hN'_def
  set u : ℝ := N' / T with hu_def
  set δ : ℝ := (2 * K₂ * u) ^ (p / (n - p)) with hδ_def
  set kf : E → ℝ≥0∞ := (ball (0 : E) δ)ᶜ.indicator fun w ↦ ‖w‖ₑ ^ (1 - n) with hkf
  rw [← lintegral_compl_ball_norm_rpow μ (by rw [← hn_def]; linarith) hδ0,
    ← lintegral_indicator measurableSet_ball.compl]
  congr 1
  funext w
  by_cases hw : w ∈ (ball (0 : E) δ)ᶜ
  · simp [hkf, hw, ← ENNReal.rpow_mul, hb]
  · simp [hkf, hw, ENNReal.zero_rpow_of_pos hp'0]

include μ in
omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [Nontrivial E] in
/-- The powers of `δ`, `T` and `N'` combine to `C' N'^Q` for the chosen radius `δ` (step in the
proof of `exists_rpow_mul_measure_le_lintegral_rpow_mul`). -/
private theorem exists_rpow_mul_measure_le_lintegral_rpow_mul_hfinal {p n : ℝ}
    (hn_def : n = (finrank ℝ E : ℝ)) (hpn : p < finrank ℝ E) {Q : ℝ} (hQ : Q = n * p / (n - p))
    {p' : ℝ} (hp'_def : p' = p.conjExponent) {b : ℝ} (hb_def : b = (1 - n) * p') {B₁ : ℝ≥0∞}
    (hB₁_def : B₁ = μ (ball (0 : E) 1)) {K₁ : ℝ} (hK₁_def : K₁ = n * B₁.toReal) (hK₁0 : 0 < K₁)
    {K₂ : ℝ} (hK₂_def : K₂ = (n / -(n + b) * B₁.toReal) ^ (1 / p')) (hK₂0 : 0 < K₂) {C' : ℝ}
    (hC' : C' = (2 * K₁) ^ p * (2 * K₂) ^ (p * p / (n - p))) (G : E → ℝ≥0∞) (t : ℝ≥0∞) {N : ℝ≥0∞}
    (hN_def : N = eLpNorm G (ENNReal.ofReal p) μ) {T : ℝ} (hT_def : T = t.toReal) (hT0 : 0 < T)
    {N' : ℝ} (hN'_def : N' = N.toReal) (hN'0 : 0 < N') {u : ℝ} (hu : u = N' / T) (hu0 : 0 < u)
    {δ : ℝ} (hδ : δ = (2 * K₂ * u) ^ (p / (n - p))) :
    T ^ Q * (2 * K₁ * δ * N' / T) ^ p = C' * N' ^ Q := by
  subst hδ hu hN'_def hT_def hN_def hC' hK₂_def hK₁_def hB₁_def hb_def hp'_def hQ hn_def
  set n : ℝ := (finrank ℝ E : ℝ) with hn_def
  set Q : ℝ := n * p / (n - p) with hQ
  set p' : ℝ := p.conjExponent with hp'_def
  set b : ℝ := (1 - n) * p' with hb_def
  set B₁ : ℝ≥0∞ := μ (ball (0 : E) 1) with hB₁_def
  set K₁ : ℝ := n * B₁.toReal with hK₁_def
  set K₂ : ℝ := (n / -(n + b) * B₁.toReal) ^ (1 / p') with hK₂_def
  set C' : ℝ := (2 * K₁) ^ p * (2 * K₂) ^ (p * p / (n - p)) with hC'
  set N : ℝ≥0∞ := eLpNorm G (ENNReal.ofReal p) μ with hN_def
  set T : ℝ := t.toReal with hT_def
  set N' : ℝ := N.toReal with hN'_def
  set u : ℝ := N' / T with hu
  set δ : ℝ := (2 * K₂ * u) ^ (p / (n - p)) with hδ
  have e1 : 2 * K₁ * δ * N' / T = 2 * K₁ * (δ * u) := by rw [hu]; ring
  have e2 : δ * u = (2 * K₂) ^ (p / (n - p)) * u ^ (n / (n - p)) := by
    rw [hδ, Real.mul_rpow (by positivity) hu0.le]
    have : n / (n - p) = p / (n - p) + 1 := by field_simp; ring
    rw [this, Real.rpow_add hu0, Real.rpow_one]
    ring
  rw [e1, e2, Real.mul_rpow (x := 2 * K₁) (by positivity) (by positivity),
    Real.mul_rpow (x := (2 * K₂) ^ (p / (n - p))) (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul hu0.le, hC', hu, Real.div_rpow hN'0.le hT0.le]
  have : n / (n - p) * p = Q := by rw [hQ]; ring
  rw [this, show p / (n - p) * p = p * p / (n - p) by ring]
  field_simp

variable (μ) in
/-- **Weak-type `(p, p*)` estimate for the Riesz potential of order `1`**: for `1 < p < n`,
`n = dim E`, there is `C < ∞` with `t^{p*} μ{I G ≥ t} ≤ C ‖G‖_{Lᵖ}^{p*}` for every measurable
`G : E → ℝ≥0∞` and `0 < t < ∞`, where `I G(x) = ∫ ‖w‖^{1-n} G(x - w) dw` and
`p* = np/(n - p)`. -/
theorem exists_rpow_mul_measure_le_lintegral_rpow_mul {p : ℝ} (hp : 1 < p)
    (hpn : p < finrank ℝ E) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ G : E → ℝ≥0∞, Measurable G → ∀ t : ℝ≥0∞, t ≠ ∞ →
      t ^ (finrank ℝ E * p / (finrank ℝ E - p)) *
        μ {x | t ≤ ∫⁻ w, ‖w‖ₑ ^ (1 - (finrank ℝ E : ℝ)) * G (x - w) ∂μ} ≤
      C * eLpNorm G (ENNReal.ofReal p) μ ^ (finrank ℝ E * p / (finrank ℝ E - p)) := by
  set n : ℝ := (finrank ℝ E : ℝ) with hn_def
  have hn1 : 1 ≤ n := by rw [hn_def]; exact_mod_cast finrank_pos
  have hp0 : 0 < p := by linarith
  have hnp : 0 < n - p := by linarith
  set Q : ℝ := n * p / (n - p) with hQ
  have hQ0 : 0 < Q := by positivity
  set p' : ℝ := p.conjExponent with hp'
  have hpp' : p'.HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have hp'1 : 1 < p' := hpp'.lt
  have hp'0 : 0 < p' := by linarith
  have hp'e : 1 / p' = 1 - 1 / p := by
    have := hpp'.inv_add_inv_eq_one
    rw [one_div, one_div]; linarith
  set b : ℝ := (1 - n) * p' with hb
  -- `n + b < 0` since `p < n`
  have hnb : n + b < 0 := by
    have h1 : n * (1 / p') = n - n / p := by rw [hp'e]; ring
    have h2 : n / p > 1 := by rw [gt_iff_lt, one_lt_div hp0]; linarith
    have : (n + b) / p' = n * (1 / p') + 1 - n := by
      rw [hb]; field_simp; ring
    have h3 : (n + b) / p' < 0 := by rw [this, h1]; linarith
    exact (div_neg_iff.1 h3).elim (fun h ↦ absurd h.2 (by linarith)) fun h ↦ h.1
  set B₁ : ℝ≥0∞ := μ (ball (0 : E) 1) with hB₁
  have hB₁0 : B₁ ≠ 0 := (measure_ball_pos μ (0 : E) one_pos).ne'
  have hB₁t : B₁ ≠ ∞ := measure_ball_lt_top.ne
  set K₁ : ℝ := n * B₁.toReal with hK₁
  have hK₁0 : 0 < K₁ := mul_pos (by linarith) (ENNReal.toReal_pos hB₁0 hB₁t)
  set K₂ : ℝ := (n / -(n + b) * B₁.toReal) ^ (1 / p') with hK₂
  have hK₂0 : 0 < K₂ :=
    Real.rpow_pos_of_pos (mul_pos (div_pos (by linarith) (by linarith))
      (ENNReal.toReal_pos hB₁0 hB₁t)) _
  set C' : ℝ := (2 * K₁) ^ p * (2 * K₂) ^ (p * p / (n - p)) with hC'
  have hC'0 : 0 < C' := by positivity
  refine ⟨ENNReal.ofReal C', ENNReal.ofReal_ne_top, fun G hG t ht ↦ ?_⟩
  set N := eLpNorm G (ENNReal.ofReal p) μ with hN
  set Y : E → ℝ≥0∞ := fun x ↦ ∫⁻ w, ‖w‖ₑ ^ (1 - n) * G (x - w) ∂μ with hY
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [ENNReal.zero_rpow_of_pos hQ0]
  rcases eq_or_ne N ∞ with hNt | hNt
  · rw [hNt, ENNReal.top_rpow_of_pos hQ0, ENNReal.mul_top (by simpa using hC'0)]
    exact le_top
  rcases eq_or_ne N 0 with hN0 | hN0
  · -- `G = 0` a.e., so the potential vanishes
    have hG0 : G =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff (by simpa using hp0)).1
      hN0
    have hY0 : ∀ x, Y x = 0 := fun x ↦ by
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      have := (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae_eq_comp hG0
      filter_upwards [this] with w hw
      simp only [Function.comp_apply, Pi.zero_apply] at hw
      simp [hw]
    have : {x | t ≤ Y x} = ∅ := by
      ext x; simp [hY0 x, ht0]
    change t ^ Q * μ {x | t ≤ Y x} ≤ _
    rw [this]; simp
  -- the main case `0 < N < ∞`, `0 < t < ∞`
  set T := t.toReal with hT
  have hT0 : 0 < T := ENNReal.toReal_pos ht0 ht
  set N' := N.toReal with hN'
  have hN'0 : 0 < N' := ENNReal.toReal_pos hN0 hNt
  set u : ℝ := N' / T with hu
  have hu0 : 0 < u := div_pos hN'0 hT0
  set δ : ℝ := (2 * K₂ * u) ^ (p / (n - p)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hB₁e : B₁ = ENNReal.ofReal B₁.toReal := (ENNReal.ofReal_toReal hB₁t).symm
  have hNe : N = ENNReal.ofReal N' := (ENNReal.ofReal_toReal hNt).symm
  have hte : t = ENNReal.ofReal T := (ENNReal.ofReal_toReal ht).symm
  -- the near and far parts of the kernel
  set kn : E → ℝ≥0∞ := (ball (0 : E) δ).indicator fun w ↦ ‖w‖ₑ ^ (1 - n) with hkn
  set kf : E → ℝ≥0∞ := (ball (0 : E) δ)ᶜ.indicator fun w ↦ ‖w‖ₑ ^ (1 - n) with hkf
  have hk : ∀ w, ‖w‖ₑ ^ (1 - n) = kn w + kf w := fun w ↦ by
    rw [hkn, hkf, ← Pi.add_apply, indicator_self_add_compl]
  have hknm : Measurable kn := (measurable_id.eNorm.pow_const _).indicator measurableSet_ball
  have hkfm : Measurable kf :=
    (measurable_id.eNorm.pow_const _).indicator measurableSet_ball.compl
  set Yn : E → ℝ≥0∞ := fun x ↦ ∫⁻ w, kn w * G (x - w) ∂μ with hYn
  set Yf : E → ℝ≥0∞ := fun x ↦ ∫⁻ w, kf w * G (x - w) ∂μ with hYf
  have hsplit : ∀ x, Y x = Yn x + Yf x := fun x ↦ by
    have hm : Measurable fun w ↦ kn w * G (x - w) :=
      hknm.mul (hG.comp (measurable_const.sub measurable_id))
    simp only [hY, hYn, hYf]
    rw [← lintegral_add_left hm]
    exact lintegral_congr fun w ↦ by simp only [hk w, add_mul]
  have hGp : ∀ x, (∫⁻ w, G (x - w) ^ p ∂μ) ^ (1 / p) = N := fun x ↦ by
    rw [lintegral_sub_left_eq_self (fun w ↦ G w ^ p) x, hN,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      (by fun_prop),
      ENNReal.toReal_ofReal hp0.le]
    simp only [eNorm_eq_self]
  -- the far part is at most `t / 2`
  have hrel : p' * (p - 1) = p := by
    rw [hp', Real.conjExponent, div_mul_cancel₀ _ (by linarith : p - 1 ≠ 0)]
  have hexp : (n + b) * (1 / p') = 1 - n / p := by
    rw [hp'e, hb]; field_simp; linear_combination (1 - n) * hrel
  have hexp2 : p / (n - p) * (1 - n / p) = -1 := by field_simp; ring
  have hfar : ∀ x, Yf x ≤ t / 2 := fun x ↦ by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpp' hkfm.aemeasurable
      (hG.comp (measurable_const.sub measurable_id)).aemeasurable (f := kf)
      (g := fun w ↦ G (x - w))
    rw [hGp x] at h1
    have h2 : ∫⁻ w, kf w ^ p' ∂μ = ENNReal.ofReal (n * δ ^ (n + b) / -(n + b)) * B₁ :=
        exists_rpow_mul_measure_le_lintegral_rpow_mul_h2 p hn_def rfl hp'0 hb hnb rfl rfl G t rfl
        rfl rfl rfl rfl hδ0 hkf (p' := p') (B₁ := B₁) (K₂ := K₂) (N := N) (T := T) (N' := N') (u :=
        u) (δ := δ)
    have h3 : (ENNReal.ofReal (n * δ ^ (n + b) / -(n + b)) * B₁) ^ (1 / p') * N =
        ENNReal.ofReal (T / 2) := by
      have hnb' : 0 < -(n + b) := by linarith
      have hpos : 0 ≤ n / -(n + b) * B₁.toReal := by positivity
      rw [hB₁e, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg
        (by positivity) (by positivity), hNe, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show n * δ ^ (n + b) / -(n + b) * B₁.toReal = (n / -(n + b) * B₁.toReal) *
        δ ^ (n + b) by ring, Real.mul_rpow hpos (by positivity), ← Real.rpow_mul hδ0.le, hexp,
        hδ, ← Real.rpow_mul (by positivity), hexp2, Real.rpow_neg_one, ← hK₂, hu]
      field_simp
    calc Yf x ≤ (∫⁻ w, kf w ^ p' ∂μ) ^ (1 / p') * N := h1
      _ = ENNReal.ofReal (T / 2) := by rw [h2]; exact h3
      _ = t / 2 := by
          rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, hT,
            ENNReal.ofReal_toReal ht]
  -- the near part, by Young's inequality and Chebyshev's inequality
  have hkn1 : eLpNorm kn 1 μ = ENNReal.ofReal (K₁ * δ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (by fun_prop)]
    simp only [eNorm_eq_self]
    rw [hkn, lintegral_indicator measurableSet_ball,
      lintegral_ball_norm_rpow μ (by rw [← hn_def]; linarith) hδ0, ← hn_def,
      show n + (1 - n) = 1 by ring, Real.rpow_one, div_one, ← hB₁, hB₁e,
      ← ENNReal.ofReal_mul (by positivity), hK₁]
    congr 1; ring
  have hYn : eLpNorm Yn (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (K₁ * δ) * N := by
    have := eLpNorm_lintegral_mul_sub_le (μ := μ) hknm.aemeasurable hG.aemeasurable hp.le le_rfl
      hp0 (by ring)
    rwa [ENNReal.ofReal_one, hkn1] at this
  have hYnm : Measurable Yn :=
    ((hknm.comp measurable_snd).mul
      (hG.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right'
  have hcheb := mul_meas_ge_le_pow_eLpNorm' μ (p := ENNReal.ofReal p) (by simpa using hp0)
    ENNReal.ofReal_ne_top (f := Yn) (t / 2)
  simp only [eNorm_eq_self, ENNReal.toReal_ofReal hp0.le] at hcheb
  -- `{t ≤ Y} ⊆ {t/2 ≤ Yn}`
  have hsub : {x | t ≤ Y x} ⊆ {x | t / 2 ≤ Yn x} := fun x hx ↦ by
    simp only [mem_ofPred_eq] at hx ⊢
    by_contra hlt
    push Not at hlt
    have : Y x < t := by
      rw [hsplit x]
      calc Yn x + Yf x < t / 2 + t / 2 :=
            ENNReal.add_lt_add_of_lt_of_le
              (ne_top_of_le_ne_top (ENNReal.div_ne_top ht two_ne_zero) (hfar x)) hlt (hfar x)
        _ = t := ENNReal.add_halves t
    exact absurd hx (not_le.2 this)
  -- assembling the constants
  have hmeas : μ {x | t ≤ Y x} ≤ ENNReal.ofReal ((2 * K₁ * δ * N' / T) ^ p) := by
    have ht2 : (t / 2) ^ p ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, ht0, hp0.not_gt]
    have ht2' : (t / 2) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0.le
      (ENNReal.div_ne_top ht two_ne_zero)
    calc μ {x | t ≤ Y x} ≤ μ {x | t / 2 ≤ Yn x} := measure_mono hsub
      _ ≤ (ENNReal.ofReal (K₁ * δ) * N) ^ p / (t / 2) ^ p := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl ht2) (Or.inl ht2'), mul_comm]
          exact hcheb.trans (ENNReal.rpow_le_rpow hYn hp0.le)
      _ = _ := by
          have ht2e : t / 2 = ENNReal.ofReal (T / 2) := by
            rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, hT,
              ENNReal.ofReal_toReal ht]
          rw [hNe, ht2e, ← ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
            ← ENNReal.ofReal_div_of_pos (by positivity), ← Real.div_rpow (by positivity)
              (by positivity)]
          congr 2
          field_simp
  have hfinal : T ^ Q * (2 * K₁ * δ * N' / T) ^ p = C' * N' ^ Q :=
      exists_rpow_mul_measure_le_lintegral_rpow_mul_hfinal rfl hpn hQ rfl rfl rfl rfl hK₁0 rfl hK₂0
      hC' G t rfl rfl hT0 rfl hN'0 hu hu0 hδ (n := n) (p' := p') (b := b) (B₁ := B₁) (K₁ := K₁) (K₂
      := K₂) (N := N) (T := T) (N' := N')
  calc t ^ Q * μ {x | t ≤ Y x} ≤ ENNReal.ofReal T ^ Q *
        ENNReal.ofReal ((2 * K₁ * δ * N' / T) ^ p) := by rw [← hte]; gcongr
    _ = ENNReal.ofReal C' * N ^ Q := by
        rw [ENNReal.ofReal_rpow_of_nonneg hT0.le hQ0.le, ← ENNReal.ofReal_mul (by positivity),
          hfinal, ENNReal.ofReal_mul hC'0.le, hNe, ENNReal.ofReal_rpow_of_nonneg hN'0.le hQ0.le]

end WeakType

/-! ### Weak-type Sobolev–Poincaré inequality on convex sets -/

section WeakSobolev

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

variable [Nontrivial E]

/-- **Weak-type Sobolev–Poincaré inequality for `C¹` functions on convex sets**: with the
constant `C` of the weak-type estimate for the Riesz potential, for a convex open set `Ω` of
diameter at most `D`, `ψ ∈ C¹(Ω)` and `0 ≤ λ < ∞`,
`λ^{p*} |{x ∈ Ω : |Ω|^{-1/p} ‖ψ‖_{Lᵖ(Ω)} + λ < ‖ψ x‖}| ≤
((Dⁿ/n) |Ω|⁻¹)^{p*} C ‖Dψ‖_{Lᵖ(Ω)}^{p*}`. -/
private theorem rpow_mul_measure_lt_enorm_le_of_contDiffOn {p : ℝ} (hp : 1 ≤ p)
    {C : ℝ≥0∞}
    (hC : ∀ G : E → ℝ≥0∞, Measurable G → ∀ t : ℝ≥0∞, t ≠ ∞ →
      t ^ (finrank ℝ E * p / (finrank ℝ E - p)) *
        μ {x | t ≤ ∫⁻ w, ‖w‖ₑ ^ (1 - (finrank ℝ E : ℝ)) * G (x - w) ∂μ} ≤
      C * eLpNorm G (ENNReal.ofReal p) μ ^ (finrank ℝ E * p / (finrank ℝ E - p)))
    (hQ0 : 0 < (finrank ℝ E : ℝ) * p / (finrank ℝ E - p))
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) {D : ℝ} (hD : 0 < D)
    (hΩD : ∀ x ∈ Ω, Ω ⊆ closedBall x D) (hΩ0 : μ Ω ≠ 0) {ψ : E → F}
    (hψ : ContDiffOn ℝ 1 ψ Ω) {l : ℝ≥0∞} (hl : l ≠ ∞) :
    l ^ (finrank ℝ E * p / (finrank ℝ E - p)) * μ {x | x ∈ Ω ∧
      (μ Ω ^ (1 / p))⁻¹ * eLpNorm ψ (ENNReal.ofReal p) (μ.restrict Ω) + l < ‖ψ x‖ₑ} ≤
    (ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) * (μ Ω)⁻¹) ^
      (finrank ℝ E * p / (finrank ℝ E - p)) * C *
      eLpNorm (fderiv ℝ ψ) (ENNReal.ofReal p) (μ.restrict Ω) ^
        (finrank ℝ E * p / (finrank ℝ E - p)) := by
  set n := finrank ℝ E
  set Q : ℝ := n * p / (n - p) with hQ
  set m := μ Ω with hm
  obtain ⟨x₀, hx₀⟩ : Ω.Nonempty := nonempty_of_measure_ne_zero hΩ0
  have hmt : m ≠ ⊤ := ((measure_mono (hΩD x₀ hx₀)).trans_lt measure_closedBall_lt_top).ne
  have hn : 0 < n := finrank_pos
  set c := ENNReal.ofReal (D ^ n / n) with hc
  have hc0 : c ≠ 0 := by rw [hc]; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  set G : E → ℝ≥0∞ := Ω.indicator fun z ↦ ‖fderiv ℝ ψ z‖ₑ with hG
  have hGm : Measurable G := (measurable_fderiv ℝ ψ).eNorm.indicator hΩ.measurableSet
  have hGN : eLpNorm G (ENNReal.ofReal p) μ = eLpNorm (fderiv ℝ ψ) (ENNReal.ofReal p)
      (μ.restrict Ω) := by
    rw [hG, eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet.nullMeasurableSet,
      eLpNorm_eNorm _
        ((hψ.continuousOn_fderiv_of_isOpen hΩ le_rfl).aestronglyMeasurable hΩ.measurableSet)]
  set β := (m ^ (1 / p))⁻¹ * eLpNorm ψ (ENNReal.ofReal p) (μ.restrict Ω) with hβ
  have hψm : AEStronglyMeasurable ψ (μ.restrict Ω) :=
    hψ.continuousOn.aestronglyMeasurable hΩ.measurableSet
  have hmean := inv_mul_lintegral_le hΩ0 hmt hψm hp
  set t := l * m * c⁻¹ with ht
  have htt : t ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hl hmt) (ENNReal.inv_ne_top.2 hc0)
  -- the set is contained in a superlevel set of the Riesz potential
  have hsub : {x | x ∈ Ω ∧ β + l < ‖ψ x‖ₑ} ⊆
      {x | t ≤ ∫⁻ w, ‖w‖ₑ ^ (1 - (n : ℝ)) * G (x - w) ∂μ} := by
    rintro x ⟨hx, hlt⟩
    have hpt := enorm_le_of_contDiffOn_of_convex (μ := μ) hΩ hΩc hD hΩD hΩ0 hψ hx
    have hY : ∫⁻ w, (closedBall (0 : E) D).indicator (fun w ↦ ‖w‖ₑ ^ (1 - (n : ℝ))) w *
        Ω.indicator (fun z ↦ ‖fderiv ℝ ψ z‖ₑ) (x - w) ∂μ ≤
        ∫⁻ w, ‖w‖ₑ ^ (1 - (n : ℝ)) * G (x - w) ∂μ :=
      lintegral_mono fun w ↦ mul_le_mul' (indicator_le_self _ _ w) le_rfl
    have h1 : β + l < β + m⁻¹ * c * ∫⁻ w, ‖w‖ₑ ^ (1 - (n : ℝ)) * G (x - w) ∂μ :=
      hlt.trans_le (hpt.trans (add_le_add hmean (mul_le_mul' le_rfl hY)))
    have hβt : β ≠ ∞ := by
      intro hβ'
      rw [hβ', top_add] at hlt
      exact not_top_lt hlt
    have h2 := (ENNReal.add_lt_add_iff_left hβt).1 h1
    simp only [mem_ofPred_eq]
    calc t = l * m * c⁻¹ := rfl
      _ ≤ (m⁻¹ * c * ∫⁻ w, ‖w‖ₑ ^ (1 - (n : ℝ)) * G (x - w) ∂μ) * m * c⁻¹ := by gcongr
      _ = (m * m⁻¹) * (c * c⁻¹) * ∫⁻ w, ‖w‖ₑ ^ (1 - (n : ℝ)) * G (x - w) ∂μ := by ring
      _ = _ := by
          rw [ENNReal.mul_inv_cancel hΩ0 hmt, ENNReal.mul_inv_cancel hc0 hct, one_mul, one_mul]
  have hlt' : l = t * (c * m⁻¹) := by
    rw [ht, mul_assoc, mul_assoc, ← mul_assoc c⁻¹, ENNReal.inv_mul_cancel hc0 hct, one_mul,
      ENNReal.mul_inv_cancel hΩ0 hmt, mul_one]
  have hlQ : l ^ Q = (c * m⁻¹) ^ Q * t ^ Q := by
    rw [hlt', ENNReal.mul_rpow_of_nonneg _ _ hQ0.le, mul_comm]
  calc l ^ Q * μ {x | x ∈ Ω ∧ β + l < ‖ψ x‖ₑ}
      = (c * m⁻¹) ^ Q * (t ^ Q * μ {x | x ∈ Ω ∧ β + l < ‖ψ x‖ₑ}) := by rw [hlQ, mul_assoc]
    _ ≤ (c * m⁻¹) ^ Q * (t ^ Q * μ {x | t ≤ ∫⁻ w, ‖w‖ₑ ^ (1 - (n : ℝ)) * G (x - w) ∂μ}) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (measure_mono hsub))
    _ ≤ (c * m⁻¹) ^ Q * (C * eLpNorm G (ENNReal.ofReal p) μ ^ Q) :=
        mul_le_mul' le_rfl (hC G hGm t htt)
    _ = _ := by rw [hGN, mul_assoc]

omit [Nontrivial E] in
/-- **Weak-type Sobolev–Poincaré inequality on convex sets, uniform form**: for `1 < p < n`,
`n = dim E`, `p* = np/(n - p)`, `D` and `m > 0` there is `C < ∞` such that for every convex open
set `Ω` of diameter at most `D` and measure at least `m`, every `f ∈ W^{1,p}(Ω; F)` and every
`0 ≤ λ < ∞`,
`λ^{p*} |{x ∈ Ω : |Ω|^{-1/p} ‖f‖_{Lᵖ(Ω)} + λ < ‖f x‖}| ≤ C ‖Df‖_{Lᵖ(Ω)}^{p*}`. -/
theorem exists_rpow_mul_measure_lt_enorm_le_of_convex {p : ℝ≥0} (hp : 1 < p)
    (hpn : p < finrank ℝ E) (D : ℝ) {m : ℝ≥0∞} (hm : m ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ Ω : Opens E, Convex ℝ (Ω : Set E) →
      (∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ D) → m ≤ μ Ω → ∀ f : E → F, MemWkp μ Ω p 1 f →
      ∀ l : ℝ≥0∞, l ≠ ∞ →
        l ^ (sobolevConjugate (finrank ℝ E) p : ℝ) * μ {x | x ∈ Ω ∧
          (μ Ω ^ (1 / (p : ℝ)))⁻¹ * eLpNorm f p (μ.restrict Ω) + l < ‖f x‖ₑ} ≤
        C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ^
          (sobolevConjugate (finrank ℝ E) p : ℝ) := by
  set P : ℝ := (p : ℝ) with hPdef
  have hP : 1 < P := by exact_mod_cast hp
  have hP0 : 0 < P := by linarith
  have hpn' : P < finrank ℝ E := by exact_mod_cast hpn
  have hn : 0 < finrank ℝ E := by exact_mod_cast (zero_lt_one.trans hp).trans hpn
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  have hpe : (p : ℝ≥0∞) = ENNReal.ofReal P := by simp [hPdef]
  set Q : ℝ := (finrank ℝ E : ℝ) * P / (finrank ℝ E - P) with hQ
  have hQe : (sobolevConjugate (finrank ℝ E) p : ℝ) = Q := coe_sobolevConjugate hpn.le
  have hQ0 : 0 < Q := div_pos (mul_pos (by exact_mod_cast hn) hP0) (by linarith)
  obtain ⟨Cw, hCw, hw⟩ := exists_rpow_mul_measure_le_lintegral_rpow_mul μ hP hpn'
  set D' := max D 1 with hD'
  have hD'0 : 0 < D' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set c := ENNReal.ofReal (D' ^ finrank ℝ E / finrank ℝ E) with hc
  set K := (c * m⁻¹) ^ Q * Cw with hK
  have hKt : K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hQ0.le
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hm))) hCw
  refine ⟨2 ^ Q * K, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hQ0.le (by simp)) hKt,
    fun Ω hΩc hΩD hmΩ f hf l hl ↦ ?_⟩
  rw [hQe]
  have hΩ0 : μ Ω ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 hm) hmΩ).ne'
  have hΩb : Bornology.IsBounded (Ω : Set E) := isBounded_iff.2 ⟨D, fun x hx y hy ↦ hΩD x hx y hy⟩
  have hΩt : μ Ω ≠ ∞ := hΩb.measure_lt_top.ne
  have hΩD' : ∀ x ∈ (Ω : Set E), (Ω : Set E) ⊆ closedBall x D' := fun x hx y hy ↦ by
    rw [mem_closedBall]; exact (hΩD y hy x hx).trans (le_max_left _ _)
  rcases eq_or_ne l 0 with rfl | hl0
  · simp [ENNReal.zero_rpow_of_pos hQ0]
  set ν := μ.restrict (Ω : Set E) with hν
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp.le
  let : Fact ((1 : ℝ≥0∞) ≤ p) := ⟨hp1⟩
  have hp0' : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hfL : MemLp f p ν := memWkp_zero_iff.1 (hf.of_le zero_le_one)
  have hDf : MemLp (weakIteratedFDeriv μ Ω 1 f) p ν := hf.memLp_weakIteratedFDeriv le_rfl
  obtain ⟨φ, hφ⟩ := hf.exists_testFunction_tendsto_of_convex hp1 ENNReal.coe_ne_top hΩb hΩc
  have hφc : ∀ j, Continuous (φ j : E → F) := fun j ↦ (φ j).contDiff.continuous
  have h0 : Tendsto (fun j ↦ eLpNorm (fun x ↦ (φ j : E → F) x - f x) p ν) atTop (𝓝 0) := by
    refine (hφ 0 zero_le_one).congr fun j ↦ eLpNorm_congr_norm_ae
      ((aestronglyMeasurable_iteratedFDeriv_testFunction (φ j) 0 ν).sub
        (hf.memLp_weakIteratedFDeriv zero_le_one).aestronglyMeasurable)
      ((hφc j).aestronglyMeasurable.sub hfL.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Pi.sub_apply, weakIteratedFDeriv_zero_apply, iteratedFDeriv_zero_eq_comp,
      Function.comp_apply,
      ← map_sub, LinearIsometryEquiv.norm_map]
  -- the norms converge
  set a := (μ Ω ^ (1 / P))⁻¹ with ha
  have hat : a ≠ ∞ := ENNReal.inv_ne_top.2 (ENNReal.rpow_pos (pos_iff_ne_zero.2 hΩ0) hΩt).ne'
  have hβ : Tendsto (fun j ↦ a * eLpNorm (φ j : E → F) p ν) atTop
      (𝓝 (a * eLpNorm f p ν)) :=
    ENNReal.Tendsto.const_mul (tendsto_eLpNorm_of_tendsto_eLpNorm_sub hfL h0) (Or.inr hat)
  have hN : Tendsto (fun j ↦ eLpNorm (fderiv ℝ (φ j)) p ν) atTop
      (𝓝 (eLpNorm (weakIteratedFDeriv μ Ω 1 f) p ν)) := by
    refine (tendsto_eLpNorm_of_tendsto_eLpNorm_sub hDf
      (hφ 1 le_rfl)).congr fun j ↦ ?_
    exact eLpNorm_congr_norm_ae
      (aestronglyMeasurable_iteratedFDeriv_testFunction (φ j) 1 ν)
      (((φ j).contDiff.continuous_fderiv (by simp)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ norm_iteratedFDeriv_one _)
  -- an a.e. convergent subsequence
  have hTIM : TendstoInMeasure ν (fun j ↦ (φ j : E → F)) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0' h0
  obtain ⟨ns, hns, hae⟩ := hTIM.exists_seq_tendsto_ae
  -- the bound for the smooth approximations, at level `l / 2`
  set S : ℕ → Set E := fun j ↦ {x | x ∈ Ω ∧ a * eLpNorm (φ (ns j) : E → F) p ν + l / 2 <
    ‖(φ (ns j) : E → F) x‖ₑ} with hS
  have hl2 : l / 2 ≠ ∞ := ENNReal.div_ne_top hl two_ne_zero
  have hl2Q : (l / 2) ^ Q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hQ0.le hl2
  have hSj : ∀ j, (l / 2) ^ Q * μ (S j) ≤ K * eLpNorm (fderiv ℝ (φ (ns j))) p ν ^ Q := by
    intro j
    have := rpow_mul_measure_lt_enorm_le_of_contDiffOn (μ := μ) hP.le (fun G hG t ht ↦ hw G hG t ht)
      (by rwa [← hQ]) Ω.isOpen hΩc hD'0 hΩD' hΩ0
      (((φ (ns j)).contDiff.of_le (by exact_mod_cast le_top)).contDiffOn) hl2
    rw [← hpe, ← hQ] at this
    refine this.trans ?_
    rw [hK]
    gcongr
  set T : ℕ → Set E := fun N ↦ ⋂ j, ⋂ (_ : N ≤ j), S j with hT
  have hTmono : Monotone T := fun N N' hNN' x hx ↦ by
    simp only [hT, mem_iInter] at hx ⊢
    exact fun j hj ↦ hx j (hNN'.trans hj)
  have hKN : Tendsto (fun j ↦ K * eLpNorm (fderiv ℝ (φ (ns j))) p ν ^ Q) atTop
      (𝓝 (K * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p ν ^ Q)) :=
    ENNReal.Tendsto.const_mul (((ENNReal.continuous_rpow_const (y := Q)).tendsto _).comp
      (hN.comp hns.tendsto_atTop)) (Or.inr hKt)
  have hTN : ∀ N, (l / 2) ^ Q * μ (T N) ≤ K * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p ν ^ Q :=
    fun N ↦ ge_of_tendsto hKN (eventually_atTop.2 ⟨N, fun j hj ↦
      (mul_le_mul' le_rfl (measure_mono (iInter₂_subset j hj))).trans (hSj j)⟩)
  have hU : (l / 2) ^ Q * μ (⋃ N, T N) ≤ K * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p ν ^ Q :=
    le_of_tendsto' (ENNReal.Tendsto.const_mul (tendsto_measure_iUnion_atTop hTmono)
      (Or.inr hl2Q)) hTN
  -- the set for `f` is a.e. contained in `⋃ T`
  have hsub : {x | x ∈ Ω ∧ a * eLpNorm f p ν + l < ‖f x‖ₑ} ≤ᵐ[μ] ⋃ N, T N := by
    have hae' := (ae_restrict_iff' Ω.isOpen.measurableSet).1 hae
    filter_upwards [hae'] with x hx hxS
    obtain ⟨hxΩ, hlt⟩ := hxS
    have hβt : a * eLpNorm f p ν ≠ ∞ := ENNReal.mul_ne_top hat hfL.eLpNorm_ne_top
    have hlt' : a * eLpNorm f p ν + l / 2 < ‖f x‖ₑ :=
      (ENNReal.add_lt_add_left hβt (ENNReal.half_lt_self hl0 hl)).trans hlt
    have hev := Tendsto.eventually_lt ((hβ.comp hns.tendsto_atTop).add_const (l / 2))
      ((continuous_eNorm.tendsto (f x)).comp (hx hxΩ)) hlt'
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun j hj ↦ ⟨hxΩ, hN j hj⟩⟩
  have hl2e : l ^ Q = 2 ^ Q * (l / 2) ^ Q := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hQ0.le, ENNReal.mul_div_cancel two_ne_zero
      ENNReal.ofNat_ne_top]
  calc l ^ Q * μ {x | x ∈ Ω ∧ a * eLpNorm f p ν + l < ‖f x‖ₑ}
      ≤ 2 ^ Q * ((l / 2) ^ Q * μ (⋃ N, T N)) := by
        rw [hl2e, mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (measure_mono_ae hsub))
    _ ≤ 2 ^ Q * (K * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p ν ^ Q) := mul_le_mul' le_rfl hU
    _ = _ := by ring

end WeakSobolev

/-! ### The Sobolev inequality on convex sets -/

section Strong

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The superlevel set of `g` at height `2τ 2^k` is contained in a superlevel set of the truncation
`v_k` relative to its average (step in the proof of `exists_eLpNorm_sobolevConjugate_le_of_convex`).
-/
private theorem exists_eLpNorm_sobolevConjugate_le_of_convex_hlevel {p : ℝ≥0} (m : ℝ≥0∞) {P : ℝ}
    (hP_def : P = (p : ℝ)) {b : ℝ≥0∞} (hb_def : b = (m ^ (1 / P))⁻¹) {Ω : Opens E} {f : E → ℝ}
    {ν : Measure E} (hν_def : ν = μ.restrict (Ω : Set E)) (hΩm : MeasurableSet (Ω : Set E))
    (hfL : MemLp f p ν) {g : E → ℝ} (hg_def : g = hfL.aestronglyMeasurable.mk f) {X : ℝ≥0∞}
    (hX_def : X = eLpNorm g p ν) {β : ℝ≥0∞} (hβ_def : β = b * X) {τ : ℝ} (hτ_def : τ = 2 * β.toReal)
    {a : ℕ → ℝ} (ha_def : a = fun k ↦ τ * 2 ^ k) (ha0 : ∀ k, 0 < a k) {v : ℕ → E → ℝ}
    (hv : v = fun k x ↦ min (max (|g x| - a k) 0) (2 * a k - a k))
    (hmean : ∀ k, (μ Ω ^ (1 / P))⁻¹ * eLpNorm (v k) p ν ≤ ENNReal.ofReal (a k / 2)) :
    ∀ k, ν {x | τ * 2 ^ (k + 1) < |g x|} ≤ μ {x | x ∈ Ω ∧ (μ Ω ^ (1 / P))⁻¹ * eLpNorm (v k) p ν +
    ENNReal.ofReal (a k / 4) < ‖v k x‖ₑ} := by
  subst hv ha_def hτ_def hβ_def hX_def hg_def hν_def hb_def hP_def
  set P : ℝ := (p : ℝ) with hP_def
  set b : ℝ≥0∞ := (m ^ (1 / P))⁻¹ with hb_def
  set ν : Measure E := μ.restrict (Ω : Set E) with hν_def
  set g : E → ℝ := hfL.aestronglyMeasurable.mk f with hg_def
  set X : ℝ≥0∞ := eLpNorm g p ν with hX_def
  set β : ℝ≥0∞ := b * X with hβ_def
  set τ : ℝ := 2 * β.toReal with hτ_def
  set a : ℕ → ℝ := fun k ↦ τ * 2 ^ k with ha_def
  set v : ℕ → E → ℝ := fun k x ↦ min (max (|g x| - a k) 0) (2 * a k - a k) with hv
  intro k
  rw [Measure.restrict_apply' hΩm]
  refine measure_mono fun x hx ↦ ⟨hx.2, ?_⟩
  have hx' : 2 * a k < |g x| := by
    have h : τ * 2 ^ (k + 1) < |g x| := hx.1
    change 2 * (τ * 2 ^ k) < |g x|
    calc 2 * (τ * 2 ^ k) = τ * 2 ^ (k + 1) := by ring
      _ < |g x| := h
  have hvx : v k x = a k := by
    simp only [hv]
    rw [max_eq_left (by linarith [ha0 k]), min_eq_right (by linarith [ha0 k])]
    ring
  rw [hvx, Real.eNorm_of_nonneg (ha0 k).le]
  calc _ ≤ ENNReal.ofReal (a k / 2) + ENNReal.ofReal (a k / 4) := add_le_add (hmean k) le_rfl
    _ = ENNReal.ofReal (3 * a k / 4) := by
        rw [← ENNReal.ofReal_add (by linarith [ha0 k]) (by linarith [ha0 k])]; congr 1; ring
    _ < ENNReal.ofReal (a k) := (ENNReal.ofReal_lt_ofReal_iff (ha0 k)).2 (by linarith [ha0 k])

/-- The weak derivative of the truncation `v_k` is bounded by that of `g` on the layer
`a_k < |g| < 2a_k` (step in the proof of `exists_eLpNorm_sobolevConjugate_le_of_convex`). -/
private theorem exists_eLpNorm_sobolevConjugate_le_of_convex_hDv {p : ℝ≥0} (m : ℝ≥0∞) {P : ℝ}
    (hP_def : P = (p : ℝ)) {b : ℝ≥0∞} (hb_def : b = (m ^ (1 / P))⁻¹) {Ω : Opens E} {f : E → ℝ}
    {ν : Measure E} (hν_def : ν = μ.restrict (Ω : Set E)) (hfL : MemLp f p ν) {g : E → ℝ}
    (hg_def : g = hfL.aestronglyMeasurable.mk f) (hg : MemWkp μ Ω p 1 g) {X : ℝ≥0∞}
    (hX_def : X = eLpNorm g p ν) {β : ℝ≥0∞} (hβ_def : β = b * X) {τ : ℝ} (hτ_def : τ = 2 * β.toReal)
    {a : ℕ → ℝ} (ha_def : a = fun k ↦ τ * 2 ^ k) {v : ℕ → E → ℝ}
    (hv_def : v = fun k x ↦ min (max (|g x| - a k) 0) (2 * a k - a k)) :
    ∀ k, ∀ᵐ x ∂ν, ‖weakFDeriv μ Ω (v k) x‖ₑ ≤ {x | a k < |g x| ∧ |g x| < 2 * a k}.indicator (fun x ↦
    ‖weakFDeriv μ Ω g x‖ₑ) x := by
  subst hv_def ha_def hτ_def hβ_def hX_def hg_def hν_def hb_def hP_def
  set P : ℝ := (p : ℝ) with hP_def
  set b : ℝ≥0∞ := (m ^ (1 / P))⁻¹ with hb_def
  set ν : Measure E := μ.restrict (Ω : Set E) with hν_def
  set g : E → ℝ := hfL.aestronglyMeasurable.mk f with hg_def
  set X : ℝ≥0∞ := eLpNorm g p ν with hX_def
  set β : ℝ≥0∞ := b * X with hβ_def
  set τ : ℝ := 2 * β.toReal with hτ_def
  set a : ℕ → ℝ := fun k ↦ τ * 2 ^ k with ha_def
  set v : ℕ → E → ℝ := fun k x ↦ min (max (|g x| - a k) 0) (2 * a k - a k) with hv_def
  intro k
  filter_upwards [hg.abs.weakFDeriv_min_max_sub_const (a k) (2 * a k), hg.weakFDeriv_abs]
    with x h1 h2
  have h1' : weakFDeriv μ Ω (v k) x = {x | a k < |g x| ∧ |g x| < 2 * a k}.indicator
      (weakFDeriv μ Ω fun x ↦ |g x|) x := h1
  rw [h1']
  by_cases hx : x ∈ {x | a k < |g x| ∧ |g x| < 2 * a k}
  · rw [indicator_of_mem hx, indicator_of_mem hx, h2, eNorm_smul]
    refine mul_le_of_le_one_left zero_le ?_
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_one.2 ?_
    rcases lt_trichotomy (g x) 0 with h | h | h
    · simp [Real.sign_of_neg h]
    · simp [h]
    · simp [Real.sign_of_pos h]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    exact le_of_eq (eNorm_zero (E := E →L[ℝ] ℝ))

include μ in
omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The term `k = 0` of the layer sum is bounded by the `L^P` norm (step in the proof of
`exists_eLpNorm_sobolevConjugate_le_of_convex`). -/
private theorem exists_eLpNorm_sobolevConjugate_le_of_convex_hterm0 {p : ℝ≥0} (m : ℝ≥0∞) {P : ℝ}
    (hPdef : P = (p : ℝ)) (hp0' : (p : ℝ≥0∞) ≠ 0) {Q : ℝ}
    (hQ_def : Q = (sobolevConjugate (finrank ℝ E) p : ℝ)) (hQ0 : 0 < Q) {b : ℝ≥0∞}
    (hb_def : b = (m ^ (1 / P))⁻¹) (Ω : Opens E) {f : E → ℝ} {ν : Measure E}
    (hν_def : ν = μ.restrict (Ω : Set E)) (hfL : MemLp f p ν) {g : E → ℝ}
    (hg_def : g = hfL.aestronglyMeasurable.mk f) {X : ℝ≥0∞} (hX_def : X = eLpNorm g p ν) {β : ℝ≥0∞}
    (hβ_def : β = b * X) {τ : ℝ} (hτ_def : τ = 2 * β.toReal) (hτ0 : 0 < τ) : ENNReal.ofReal (τ * 2 ^
    (0 + 1)) ^ Q * ν {x | τ * 2 ^ 0 < |g x|} ≤ 2 ^ Q * (ENNReal.ofReal τ ^ (Q - P) * X ^ P) := by
  subst hτ_def hβ_def hX_def hg_def hν_def hb_def hQ_def hPdef
  set P : ℝ := (p : ℝ) with hPdef
  set Q : ℝ := (sobolevConjugate (finrank ℝ E) p : ℝ) with hQ_def
  set b : ℝ≥0∞ := (m ^ (1 / P))⁻¹ with hb_def
  set ν : Measure E := μ.restrict (Ω : Set E) with hν_def
  set g : E → ℝ := hfL.aestronglyMeasurable.mk f with hg_def
  set X : ℝ≥0∞ := eLpNorm g p ν with hX_def
  set β : ℝ≥0∞ := b * X with hβ_def
  set τ : ℝ := 2 * β.toReal with hτ_def
  have hcheb := mul_meas_ge_le_pow_eLpNorm' ν hp0' ENNReal.coe_ne_top (f := g) (ENNReal.ofReal τ)
  rw [ENNReal.coe_toReal, ← hPdef] at hcheb
  have hsub : {x | τ * 2 ^ 0 < |g x|} ⊆ {x | ENNReal.ofReal τ ≤ ‖g x‖ₑ} := fun x hx ↦ by
    simp only [mem_ofPred_eq, pow_zero, mul_one] at hx ⊢
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hx.le
  have hτQ : ENNReal.ofReal (τ * 2 ^ (0 + 1)) ^ Q =
      2 ^ Q * (ENNReal.ofReal τ ^ (Q - P) * ENNReal.ofReal τ ^ P) := by
    rw [← ENNReal.rpow_add _ _ (by simpa using hτ0) ENNReal.ofReal_ne_top, sub_add_cancel,
      ← ENNReal.mul_rpow_of_nonneg _ _ hQ0.le, zero_add, pow_one, ENNReal.ofReal_mul hτ0.le,
      ENNReal.ofReal_ofNat, mul_comm]
  rw [hτQ, mul_assoc, mul_assoc]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl ((mul_le_mul' le_rfl (measure_mono hsub)).trans
    hcheb))

/-- **Sobolev inequality on convex sets, uniform form**: for `1 < p < n`, `n = dim E`,
`p* = np/(n - p)`, `D` and `m > 0` there is `C < ∞` such that
`‖f‖_{L^{p*}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})` for every convex open set `Ω` of diameter at
most `D` and measure at least `m` and every real-valued `f ∈ W^{1,p}(Ω)`. No extension operator is
used. -/
theorem exists_eLpNorm_sobolevConjugate_le_of_convex {p : ℝ≥0} (hp : 1 < p)
    (hpn : p < finrank ℝ E) (D : ℝ) {m : ℝ≥0∞} (hm : m ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ Ω : Opens E, Convex ℝ (Ω : Set E) →
      (∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ D) → m ≤ μ Ω → ∀ f : E → ℝ, MemWkp μ Ω p 1 f →
        eLpNorm f (sobolevConjugate (finrank ℝ E) p) (μ.restrict Ω) ≤
          C * (eLpNorm f p (μ.restrict Ω) +
            eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω)) := by
  set P : ℝ := (p : ℝ) with hPdef
  have hP : 1 < P := by exact_mod_cast hp
  have hP0 : 0 < P := by linarith
  have hp0' : (p : ℝ≥0∞) ≠ 0 := by simpa using (zero_lt_one.trans hp).ne'
  have hpt : (p : ℝ≥0∞).toReal = P := rfl
  set Q : ℝ := (sobolevConjugate (finrank ℝ E) p : ℝ) with hQ
  have hPQ : P < Q := by
    have := lt_sobolevConjugate (zero_lt_one.trans hp) hpn; exact_mod_cast this
  have hQ0 : 0 < Q := hP0.trans hPQ
  have hQP1 : 1 ≤ Q / P := by rw [le_div_iff₀ hP0]; linarith
  obtain ⟨Cs, hCs, hS⟩ := exists_rpow_mul_measure_lt_enorm_le_of_convex (μ := μ) (F := ℝ) hp hpn
    D hm
  set b : ℝ≥0∞ := (m ^ (1 / P))⁻¹ with hb
  have hbt : b ≠ ∞ := ENNReal.inv_ne_top.2 (by simp [ENNReal.rpow_eq_zero_iff, hm, hP0.le])
  set A₁ : ℝ≥0∞ := (1 + 2 ^ Q) * (2 * b) ^ (Q - P) with hA₁
  set A₂ : ℝ≥0∞ := 16 ^ Q * Cs with hA₂
  have hA₁t : A₁ ≠ ∞ := ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.rpow_ne_top_of_nonneg hQ0.le (by simp)⟩)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.mul_ne_top (by simp) hbt))
  have hA₂t : A₂ ≠ ∞ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hQ0.le (by simp)) hCs
  refine ⟨max (A₁ ^ (1 / Q)) (A₂ ^ (1 / Q)), max_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA₁t)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA₂t), fun Ω hΩc hΩD hmΩ f hf ↦ ?_⟩
  set ν := μ.restrict (Ω : Set E) with hν
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  -- a measurable representative
  have hfL : MemLp f p ν := memWkp_zero_iff.1 (hf.of_le zero_le_one)
  set g := hfL.aestronglyMeasurable.mk f with hgdef
  have hfg : f =ᵐ[ν] g := hfL.aestronglyMeasurable.ae_eq_mk
  have hgm : Measurable g := hfL.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg : MemWkp μ Ω p 1 g := hf.congr_ae hfg
  rw [eLpNorm_congr_ae hfg, eLpNorm_congr_ae hfg,
    eLpNorm_congr_ae (weakIteratedFDeriv_congr_ae (j := 1) hfg)]
  have hgL : MemLp g p ν := memWkp_zero_iff.1 (hg.of_le zero_le_one)
  set X := eLpNorm g p ν with hX
  set Y := eLpNorm (weakIteratedFDeriv μ Ω 1 g) p ν with hY
  have hXt : X ≠ ∞ := hgL.eLpNorm_ne_top
  rcases eq_or_ne X 0 with hX0 | hX0
  · have : g =ᵐ[ν] 0 := (eLpNorm_eq_zero_iff hp0').1 hX0
    rw [eLpNorm_congr_ae this]
    simp
  -- the base level `τ = 2 |Ω|^{-1/p}`-bound of the means
  have hΩb : Bornology.IsBounded (Ω : Set E) := isBounded_iff.2 ⟨D, fun x hx y hy ↦ hΩD x hx y hy⟩
  have hΩt : μ Ω ≠ ∞ := hΩb.measure_lt_top.ne
  have hmt : m ≠ ∞ := ne_top_of_le_ne_top hΩt hmΩ
  set β := b * X with hβ
  have hb0 : b ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.rpow_ne_top_of_nonneg (by positivity) hmt)
  have hβ0 : β ≠ 0 := mul_ne_zero hb0 hX0
  have hβt : β ≠ ∞ := ENNReal.mul_ne_top hbt hXt
  set τ : ℝ := 2 * β.toReal with hτ
  have hτ0 : 0 < τ := by have := ENNReal.toReal_pos hβ0 hβt; linarith
  have hτe : ENNReal.ofReal τ = 2 * β := by
    rw [hτ, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hβt]
  set a : ℕ → ℝ := fun k ↦ τ * 2 ^ k with ha
  have ha0 : ∀ k, 0 < a k := fun k ↦ by positivity
  -- the dyadic slices `v k = min ((|g| - a k)⁺) (a k)`
  set v : ℕ → E → ℝ := fun k x ↦ min (max (|g x| - a k) 0) (2 * a k - a k) with hv
  have hvW : ∀ k, MemWkp μ Ω p 1 (v k) := fun k ↦
    hg.abs.min_max_sub_const (ha0 k).le (by linarith [ha0 k])
  have hvg : ∀ k x, ‖v k x‖ ≤ ‖g x‖ := fun k x ↦ by
    simp only [hv, Real.norm_eq_abs]
    have h1 : 0 ≤ min (max (|g x| - a k) 0) (2 * a k - a k) :=
      le_min (le_max_right _ _) (by linarith [ha0 k])
    rw [abs_of_nonneg h1]
    exact (min_le_left _ _).trans (max_le (by linarith [ha0 k]) (abs_nonneg _))
  have hvp : ∀ k, eLpNorm (v k) p ν ≤ X := fun k ↦ eLpNorm_mono (by fun_prop) fun x ↦ hvg k x
  have hmean : ∀ k, (μ Ω ^ (1 / P))⁻¹ * eLpNorm (v k) p ν ≤ ENNReal.ofReal (a k / 2) := by
    intro k
    calc (μ Ω ^ (1 / P))⁻¹ * eLpNorm (v k) p ν ≤ b * X :=
          mul_le_mul' (ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hmΩ (by positivity))) (hvp k)
      _ = ENNReal.ofReal (τ / 2) := by
          rw [hτ, mul_div_cancel_left₀ _ two_ne_zero, ENNReal.ofReal_toReal hβt]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          change τ / 2 ≤ τ * 2 ^ k / 2
          have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
          nlinarith)
  -- the superlevel sets of `g` are superlevel sets of the slices
  have hlevel : ∀ k, ν {x | τ * 2 ^ (k + 1) < |g x|} ≤ μ {x | x ∈ Ω ∧ (μ Ω ^ (1 / P))⁻¹ * eLpNorm (v
      k) p ν + ENNReal.ofReal (a k / 4) < ‖v k x‖ₑ} :=
      exists_eLpNorm_sobolevConjugate_le_of_convex_hlevel m rfl rfl rfl hΩm hfL rfl rfl rfl rfl rfl
      ha0 hv hmean
  have hterm : ∀ k, ENNReal.ofReal (τ * 2 ^ (k + 1 + 1)) ^ Q * ν {x | τ * 2 ^ (k + 1) < |g x|} ≤
      A₂ * eLpNorm (weakIteratedFDeriv μ Ω 1 (v k)) p ν ^ Q := by
    intro k
    have h16 : ENNReal.ofReal (τ * 2 ^ (k + 1 + 1)) ^ Q =
        16 ^ Q * ENNReal.ofReal (a k / 4) ^ Q := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hQ0.le, ← ENNReal.ofReal_ofNat 16,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 2
      simp only [ha]; ring
    have := hS Ω hΩc hΩD hmΩ (v k) (hvW k) (ENNReal.ofReal (a k / 4)) ENNReal.ofReal_ne_top
    rw [← hQ, ← hPdef] at this
    calc ENNReal.ofReal (τ * 2 ^ (k + 1 + 1)) ^ Q * ν {x | τ * 2 ^ (k + 1) < |g x|}
        = 16 ^ Q * (ENNReal.ofReal (a k / 4) ^ Q * ν {x | τ * 2 ^ (k + 1) < |g x|}) := by
          rw [h16, mul_assoc (16 ^ Q)]
      _ ≤ 16 ^ Q * (Cs * eLpNorm (weakIteratedFDeriv μ Ω 1 (v k)) p ν ^ Q) :=
          mul_le_mul' le_rfl ((mul_le_mul' le_rfl (hlevel k)).trans this)
      _ = _ := by rw [hA₂, mul_assoc (16 ^ Q)]
  -- the weak differentials of the slices
  have hDv : ∀ k, ∀ᵐ x ∂ν, ‖weakFDeriv μ Ω (v k) x‖ₑ ≤ {x | a k < |g x| ∧ |g x| < 2 * a k}.indicator
      (fun x ↦ ‖weakFDeriv μ Ω g x‖ₑ) x := exists_eLpNorm_sobolevConjugate_le_of_convex_hDv m rfl
      rfl rfl hfL rfl hg rfl rfl rfl rfl rfl
  have hrpow : ∀ (w : E → E [×1]→L[ℝ] ℝ), AEStronglyMeasurable w ν →
      eLpNorm w p ν ^ P = ∫⁻ x, ‖w x‖ₑ ^ P ∂ν := fun w hw ↦ by
    have := eLpNorm_rpow_toReal_eq_lintegral (ν := ν) (f := w) hp0' ENNReal.coe_ne_top hw
    rwa [ENNReal.coe_toReal, ← hPdef] at this
  have hsumP : ∑' k, eLpNorm (weakIteratedFDeriv μ Ω 1 (v k)) p ν ^ P ≤ Y ^ P := by
    simp_rw [fun k ↦ hrpow _ ((hvW k).memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable]
    rw [hY, hrpow _ (hg.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable]
    have e : ∀ (u : E → ℝ) x, ‖weakIteratedFDeriv μ Ω 1 u x‖ₑ = ‖weakFDeriv μ Ω u x‖ₑ :=
      fun u x ↦ by rw [← ofReal_norm, ← ofReal_norm, norm_weakFDeriv]
    simp_rw [e]
    rw [← lintegral_tsum fun k ↦
      ((hvW k).memLp_weakFDeriv le_rfl).aestronglyMeasurable.eNorm.pow_const P]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_all_iff.2 hDv] with x hx
    refine (tsum_le_tsum fun k ↦ ?_).trans (tsum_indicator_dyadic_le hτ0.le |g x|
      (‖weakFDeriv μ Ω g x‖ₑ ^ P))
    by_cases hk : a k < |g x| ∧ |g x| < 2 * a k
    · have h := hx k
      rw [indicator_of_mem (show x ∈ {x | a k < |g x| ∧ |g x| < 2 * a k} from hk)] at h
      rw [indicator_of_mem (show |g x| ∈ {s : ℝ | τ * 2 ^ k < s ∧ s < 2 * (τ * 2 ^ k)}
        from hk)]
      exact ENNReal.rpow_le_rpow h hP0.le
    · have h := hx k
      rw [indicator_of_notMem (show x ∉ {x | a k < |g x| ∧ |g x| < 2 * a k} from hk),
        nonpos_iff_eq_zero] at h
      rw [h, ENNReal.zero_rpow_of_pos hP0]
      exact zero_le
  have hsumQ : ∑' k, eLpNorm (weakIteratedFDeriv μ Ω 1 (v k)) p ν ^ Q ≤ Y ^ Q := by
    have e : ∀ z : ℝ≥0∞, z ^ Q = (z ^ P) ^ (Q / P) := fun z ↦ by
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hP0.ne']
    simp_rw [e]
    exact (ENNRealSequence.tsum_rpow_le_rpow_tsum _ hQP1).trans
      (ENNReal.rpow_le_rpow hsumP (by positivity))
  -- the dyadic layer-cake estimate
  have hdy := lintegral_rpow_le_dyadic (ν := ν) hP0.le hPQ.le hgm hτ0
  rw [tsum_eq_zero_add' CompleteLattice.summable] at hdy
  have hXP : ∫⁻ x, ‖g x‖ₑ ^ P ∂ν = X ^ P := by
    have := eLpNorm_rpow_toReal_eq_lintegral (ν := ν) (f := g) hp0' ENNReal.coe_ne_top
      hgm.aestronglyMeasurable
    rw [ENNReal.coe_toReal, ← hPdef] at this
    exact this.symm
  have hterm0 : ENNReal.ofReal (τ * 2 ^ (0 + 1)) ^ Q * ν {x | τ * 2 ^ 0 < |g x|} ≤ 2 ^ Q *
      (ENNReal.ofReal τ ^ (Q - P) * X ^ P) := exists_eLpNorm_sobolevConjugate_le_of_convex_hterm0 m
      hPdef hp0' rfl hQ0 rfl Ω rfl hfL rfl rfl rfl rfl hτ0
  have hrest : ∑' k, ENNReal.ofReal (τ * 2 ^ (k + 1 + 1)) ^ Q *
      ν {x | τ * 2 ^ (k + 1) < |g x|} ≤ A₂ * Y ^ Q :=
    (tsum_le_tsum hterm).trans (by rw [ENNReal.tsum_mul_left]; gcongr)
  have hτX : ENNReal.ofReal τ ^ (Q - P) * X ^ P = (2 * b) ^ (Q - P) * X ^ Q := by
    rw [hτe, hβ, ← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_assoc,
      ← ENNReal.rpow_add _ _ hX0 hXt, sub_add_cancel]
  have hint : ∫⁻ x, ‖g x‖ₑ ^ Q ∂ν ≤ A₁ * X ^ Q + A₂ * Y ^ Q := by
    refine hdy.trans ?_
    rw [hXP, ← add_assoc]
    refine add_le_add ?_ hrest
    calc ENNReal.ofReal τ ^ (Q - P) * X ^ P + ENNReal.ofReal (τ * 2 ^ (0 + 1)) ^ Q *
          ν {x | τ * 2 ^ 0 < |g x|}
        ≤ ENNReal.ofReal τ ^ (Q - P) * X ^ P + 2 ^ Q * (ENNReal.ofReal τ ^ (Q - P) * X ^ P) :=
          add_le_add le_rfl hterm0
      _ = A₁ * X ^ Q := by rw [hτX, hA₁]; ring
  -- taking `Q`-th roots
  have hs0 : (sobolevConjugate (finrank ℝ E) p : ℝ≥0∞) ≠ 0 := by
    simpa using (sobolevConjugate_pos (zero_lt_one.trans hp) hpn).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 ENNReal.coe_ne_top (by fun_prop),
    ENNReal.coe_toReal, ← hQ]
  have hQi : 0 < 1 / Q := by positivity
  calc (∫⁻ x, ‖g x‖ₑ ^ Q ∂ν) ^ (1 / Q) ≤ (A₁ * X ^ Q + A₂ * Y ^ Q) ^ (1 / Q) :=
        ENNReal.rpow_le_rpow hint hQi.le
    _ ≤ (A₁ * X ^ Q) ^ (1 / Q) + (A₂ * Y ^ Q) ^ (1 / Q) :=
        ENNReal.rpow_add_le_add_rpow _ _ hQi.le (by rw [div_le_one hQ0]; linarith)
    _ = A₁ ^ (1 / Q) * X + A₂ ^ (1 / Q) * Y := by
        rw [ENNReal.mul_rpow_of_nonneg A₁ _ hQi.le, ENNReal.mul_rpow_of_nonneg A₂ _ hQi.le,
          one_div, ENNReal.rpow_rpow_inv hQ0.ne', ENNReal.rpow_rpow_inv hQ0.ne']
    _ ≤ max (A₁ ^ (1 / Q)) (A₂ ^ (1 / Q)) * X + max (A₁ ^ (1 / Q)) (A₂ ^ (1 / Q)) * Y := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = _ := (mul_add _ _ _).symm

/-- **Sobolev inequality on a bounded convex set**: for `Ω` bounded, convex and open and
`1 < p < n = dim E`, there is `C < ∞` with `‖f‖_{L^{p*}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})`,
`p* = np/(n - p)`, for every real-valued `f ∈ W^{1,p}(Ω)`. -/
theorem exists_eLpNorm_sobolevConjugate_le_of_convex_of_isBounded {Ω : Opens E} {p : ℝ≥0}
    (hp : 1 < p) (hpn : p < finrank ℝ E) (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : E → ℝ, MemWkp μ Ω p 1 f →
      eLpNorm f (sobolevConjugate (finrank ℝ E) p) (μ.restrict Ω) ≤
        C * (eLpNorm f p (μ.restrict Ω) +
          eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω)) := by
  rcases eq_or_ne (μ Ω) 0 with hΩ0 | hΩ0
  · refine ⟨0, ENNReal.zero_ne_top, fun f _ ↦ ?_⟩
    rw [Measure.restrict_eq_zero.2 hΩ0]
    simp
  obtain ⟨D, hD⟩ := isBounded_iff.1 hΩb
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_sobolevConjugate_le_of_convex (μ := μ) hp hpn D hΩ0
  exact ⟨C, hC, h Ω hΩc (fun x hx y hy ↦ hD hx hy) le_rfl⟩

/-- **`W^{1,p}(Ω) ⊆ L^{p*}(Ω)` on bounded convex sets**: for `Ω` bounded, convex and open and
`1 < p < n = dim E`, every real-valued `f ∈ W^{1,p}(Ω)` lies in `L^{p*}(Ω)`,
`p* = np/(n - p)`. -/
theorem MemWkp.memLp_sobolevConjugate_of_convex {Ω : Opens E} {p : ℝ≥0} {f : E → ℝ}
    (hf : MemWkp μ Ω p 1 f) (hp : 1 < p) (hpn : p < finrank ℝ E)
    (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) :
    MemLp f (sobolevConjugate (finrank ℝ E) p) (μ.restrict Ω) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_sobolevConjugate_le_of_convex_of_isBounded (μ := μ) hp hpn
    hΩc hΩb
  have hfL : MemLp f p (μ.restrict Ω) := memWkp_zero_iff.1 (hf.of_le zero_le_one)
  refine (memLp_iff_eLpNorm_of_ne_zero (by
    exact_mod_cast (sobolevConjugate_pos (zero_lt_one.trans hp) hpn).ne')).2
    ((h f hf).trans_lt (ENNReal.mul_lt_top hC.lt_top ?_))
  exact ENNReal.add_lt_top.2
    ⟨hfL.eLpNorm_lt_top, (hf.memLp_weakIteratedFDeriv le_rfl).eLpNorm_lt_top⟩

/-- **Uniform Sobolev inequality on balls of a fixed radius**: for `1 < p < n = dim E` and
`r > 0` there is `C < ∞` with `‖f‖_{L^{p*}(B(y, r))} ≤ C (‖f‖_{Lᵖ(B(y, r))} + ‖Df‖_{Lᵖ(B(y, r))})`,
`p* = np/(n - p)`, for every centre `y` and every real-valued `f ∈ W^{1,p}(B(y, r))`. The balls
are those of the norm of `E` (cubes for the sup norm). -/
theorem exists_eLpNorm_sobolevConjugate_le_ball {p : ℝ≥0} (hp : 1 < p) (hpn : p < finrank ℝ E)
    {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (y : E) (f : E → ℝ), MemWkp μ ⟨ball y r, isOpen_ball⟩ p 1 f →
      eLpNorm f (sobolevConjugate (finrank ℝ E) p) (μ.restrict (ball y r)) ≤
        C * (eLpNorm f p (μ.restrict (ball y r)) +
          eLpNorm (weakIteratedFDeriv μ ⟨ball y r, isOpen_ball⟩ 1 f) p
            (μ.restrict (ball y r))) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_sobolevConjugate_le_of_convex (μ := μ) hp hpn (2 * r)
    (measure_ball_pos μ (0 : E) hr).ne'
  refine ⟨C, hC, fun y f hf ↦ h ⟨ball y r, isOpen_ball⟩ (convex_ball y r) (fun x hx z hz ↦ ?_)
    (Measure.addHaar_ball_center μ y r).ge f hf⟩
  have hx' : dist x y < r := hx
  have hz' : dist z y < r := hz
  linarith [dist_triangle_right x z y]

end Strong

end PDEResLib
