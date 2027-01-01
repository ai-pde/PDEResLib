import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.TranslationEstimate
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Calculus.DensityGeneral
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Calculus.Multiplier
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Interpolation.Translation
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Space

/-!
# Density of test functions in `W^{s,p}(E)`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space and `1 ≤ p < ∞`. For every real order `s = k + σ` (`k = ⌊s⌋₊`, `σ = Int.fract s`),
test functions `φ ∈ 𝓓(E, F)` (Mathlib's `TestFunction` on `⊤ : Opens E`) are dense in
`W^{s,p}(E; F)` (`PDEResLib.MemWsp μ ⊤ p s`): `D^j φ → D^j f` in `Lᵖ` for `j ≤ k` and, for
noninteger `s`, `[D^k φ - D^k f]_{W^{σ,p}(E)} → 0` (Gagliardo seminorm, `D^k` in the operator
norm).

## Main results

* `PDEResLib.tendsto_fracDiffENorm_normed_convolution_sub`: **mollification converges in the
  seminorm**, `[φ i.normed μ ⋆ g - g]_{W^{s,p}(E)} → 0` for `g ∈ Lᵖ` with `[g]_{W^{s,p}(E)} < ∞`,
  every real `s`.
* `PDEResLib.exists_eLpNorm_normed_convolution_comp_add_sub_le`: a mollification of `f ∈ Lᵖ` has a
  linear translation modulus `‖v(· + h) - v‖_{Lᵖ} ≤ A ‖h‖`.
* `PDEResLib.exists_fracDiffENorm_le_of_contDiff`: `[g]_{W^{s,p}(E)} ≤ C (‖g‖_{Lᵖ} + ‖Dg‖_{Lᵖ})`
  for `C¹` functions `g`, `0 < s < 1`, with `C` independent of `g`.
* `PDEResLib.tendsto_fracDiffENorm_iteratedFDeriv_cutoff_smul_sub`: cutting off a smooth `g` with
  `D^i g ∈ Lᵖ` (`i ≤ k + 1`) at infinity converges in the seminorm of `D^k`.
* `PDEResLib.tendsto_cutoff_smul_sub`: **truncation**, `χ(c i ·) v → v` in `Lᵖ` and in the
  seminorm for `v ∈ Lᵖ` with `[v]_{W^{s,p}(E)} < ∞`, `0 < s < 1`, `χ` Lipschitz and bounded,
  `χ 0 = 1`, `c i → 0`.
* `PDEResLib.memWsp_testFunction`: test functions are in `W^{s,p}(E)`.
* **Density**: `PDEResLib.MemWsp.exists_testFunction_le` (quantitative),
  `PDEResLib.MemWsp.exists_testFunction_tendsto` (every real `s`),
  `PDEResLib.exists_testFunction_tendsto_fracDiffENorm` (`0 < s < 1`, seminorm form: `φ n → f` in
  `Lᵖ` and `[φ n - f]_{W^{s,p}(E)} → 0` for `f ∈ Lᵖ` with `[f]_{W^{s,p}(E)} < ∞`), and the bundled
  `PDEResLib.WspSpace.dense_setOf_testFunction` (inner-product `E`).

## Implementation notes

* **Mollify, then cut off.** Convergence of mollifications in the seminorm is the case of normed
  bumps in `tendsto_fracDiffENorm_convolution_sub_of_support_subset` (`DensityGeneral.lean`). For
  `f ∈ W^{s,p}`, `D^k (ρ ⋆ f) = ρ ⋆ D^k f`.
* **The cutoff without a fractional Leibniz rule.** The mollification `v` is smooth with all
  derivatives in `Lᵖ`. Applying the `C¹` bound to `D^k (χ(·/R) v) - D^k v` reduces the seminorm
  to the `Lᵖ` convergence of the derivatives of orders `k` and `k + 1`, which is Core's
  `tendsto_eLpNorm_iteratedFDeriv_cutoff_smul_sub`. This treats all orders `s` uniformly.
* `tendsto_cutoff_smul_sub` (the truncation lemma of the old layer, with the translation-modulus
  hypothesis replaced by the weaker `[v]_{W^{s,p}(E)} < ∞`) is not needed for the density proof.
  Its kernel part is the Lipschitz kernel `fracLipKernel` of
  `Toolkit/MeasureTheory/Integrals/RadialIntegrals.lean`.
* The unbundled statements hold on any finite-dimensional normed `E` and measure `D^k` in the
  operator norm, as `MemWsp` does. The bundled `WspSpace` uses Frobenius norms, so its density
  statement assumes an inner product on `E`; the two norms are compared through
  `FrobeniusMultilinear.continuousLinearEquiv`.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set Metric Function
open scoped ContDiff Topology Convolution ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {p : ℝ≥0∞} {s : ℝ}

local notation "lsm" => ContinuousLinearMap.lsmul ℝ ℝ

/-! ### Mollification converges in the seminorm -/

section Mollification

omit [CompleteSpace G] in
/-- The increments of a mollification are the mollification of the increments:
`(ρ ⋆ g)(x + h) - (ρ ⋆ g)(x) = (ρ ⋆ (g(· + h) - g))(x)`. -/
theorem normed_convolution_comp_add_sub (φ : ContDiffBump (0 : E)) {g : E → G}
    (hg : LocallyIntegrable g μ) (h x : E) :
    (φ.normed μ ⋆[lsm, μ] g) (x + h) - (φ.normed μ ⋆[lsm, μ] g) x =
      (φ.normed μ ⋆[lsm, μ] fun y ↦ g (y + h) - g y) x := by
  have hex := (φ.hasCompactSupport_normed (μ := μ)).convolutionExists_left lsm
    φ.continuous_normed hg
  simp only [convolution_def]
  rw [← integral_sub (hex (x + h)) (hex x)]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_sub, add_sub_right_comm]

/-- **Mollification converges in the Gagliardo seminorm** on the whole space: for an additive Haar
measure `μ`, `1 ≤ p < ∞`, every real order `s` and `g ∈ Lᵖ(E; G)` with `[g]_{W^{s,p}(E)} < ∞`,
`[φ i.normed μ ⋆ g - g]_{W^{s,p}(E)} → 0` as the radii `(φ i).rOut` tend to `0`. -/
theorem tendsto_fracDiffENorm_normed_convolution_sub {ι : Type*} {φ : ι → ContDiffBump (0 : E)}
    {l : Filter ι} [l.IsCountablyGenerated] (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0))
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) {g : E → G} (hg : MemLp g p μ)
    (hgs : fracDiffENorm μ univ p s g ≠ ⊤) :
    Tendsto (fun i ↦ fracDiffENorm μ univ p s ((φ i).normed μ ⋆[lsm, μ] g - g)) l (𝓝 0) :=
  tendsto_fracDiffENorm_convolution_sub_of_support_subset
    (.of_forall fun i ↦ (φ i).integrable_normed)
    (.of_forall fun i ↦ .of_forall fun x ↦ (φ i).nonneg_normed x)
    (.of_forall fun i ↦ (φ i).integral_normed)
    (.of_forall fun i ↦ by rw [(φ i).support_normed_eq]; exact ball_subset_closedBall)
    hφ hp hp' hg hgs

/-- **Translation modulus of a mollification**: for `f ∈ Lᵖ(E; G)`, `1 ≤ p < ∞`, the mollification
`v = φ.normed μ ⋆ f` satisfies `‖v(· + h) - v‖_{Lᵖ} ≤ A ‖h‖` for all `h`, with
`A = ‖Dv‖_{Lᵖ} < ∞`. -/
theorem exists_eLpNorm_normed_convolution_comp_add_sub_le (φ : ContDiffBump (0 : E))
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) {f : E → G} (hf : MemLp f p μ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ h : E, eLpNorm (fun x ↦ (φ.normed μ ⋆[lsm, μ] f) (x + h) -
      (φ.normed μ ⋆[lsm, μ] f) x) p μ ≤ A * ‖h‖ₑ := by
  set v := φ.normed μ ⋆[lsm, μ] f
  have hv : ContDiff ℝ ∞ v := (φ.hasCompactSupport_normed (μ := μ)).contDiff_convolution_left _
    φ.contDiff_normed (hf.locallyIntegrable hp)
  refine ⟨eLpNorm (fderiv ℝ v) p μ, ?_, fun h ↦ ?_⟩
  · rw [← eLpNorm_congr_norm_ae
      (hv.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable
      (hv.continuous_fderiv (by simp)).aestronglyMeasurable (Eventually.of_forall fun x ↦
      norm_iteratedFDeriv_one (𝕜 := ℝ) (x := x) v)]
    exact (memLp_iteratedFDeriv_normed_convolution φ hp hf 1).eLpNorm_ne_top
  · have := eLpNorm_sub_comp_add_le_of_contDiffOn (μ := μ) isOpen_univ
      (hv.of_le (by exact_mod_cast le_top)).contDiffOn (A := univ) (h := h)
      (fun _ _ _ _ ↦ mem_univ _) hp hp'
    rw [Measure.restrict_univ, mul_comm] at this
    exact this

end Mollification

/-! ### Smooth functions: the seminorm is controlled by `‖g‖_p + ‖Dg‖_p` -/

section Smooth

/-- **`C¹` functions**: for `1 ≤ p < ∞` and `0 < s < 1` there is a constant `C < ∞` such that
`[g]_{W^{s,p}(E)} ≤ C (‖g‖_{Lᵖ} + ‖Dg‖_{Lᵖ})` for every `C¹` function `g : E → G` (by the
translation form, `‖g(· + h) - g‖_{Lᵖ} ≤ min(‖h‖ ‖Dg‖_{Lᵖ}, 2 ‖g‖_{Lᵖ})`). -/
theorem exists_fracDiffENorm_le_of_contDiff (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hs₀ : 0 < s)
    (hs₁ : s < 1) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : E → G, ContDiff ℝ 1 g →
      fracDiffENorm μ univ p s g ≤ C * (eLpNorm g p μ + eLpNorm (fderiv ℝ g) p μ) := by
  refine ⟨(ENNReal.ofReal (Module.finrank ℝ E / (p.toReal * s * (1 - s))) *
    μ (ball 0 1)) ^ p.toReal⁻¹ * 2, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (by positivity) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne))
      ENNReal.ofNat_ne_top, fun g hg ↦ ?_⟩
  set N := eLpNorm g p μ + eLpNorm (fderiv ℝ g) p μ with hN
  refine (fracDiffENorm_le_of_translation hp hp' hs₀ hs₁ hg.continuous.aestronglyMeasurable
    (A := eLpNorm (fderiv ℝ g) p μ) fun h ↦ ?_).trans ?_
  · simpa [mul_comm] using eLpNorm_sub_comp_add_le_of_contDiffOn (μ := μ) isOpen_univ
      hg.contDiffOn (A := univ) (h := h) (fun _ _ _ _ ↦ mem_univ _) hp hp'
  refine (mul_assoc _ _ _).trans_le ((mul_le_mul' le_rfl ?_).trans_eq (mul_assoc _ _ _).symm)
  calc _ ≤ (2 * N) ^ (1 - s) * (2 * N) ^ s := mul_le_mul'
        (ENNReal.rpow_le_rpow (by gcongr; exact le_self_add) (by linarith))
        (ENNReal.rpow_le_rpow (le_add_self.trans (le_mul_of_one_le_left' one_le_two)) hs₀.le)
    _ = 2 * N := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hs₀.le, sub_add_cancel, ENNReal.rpow_one]

end Smooth

/-! ### Cutting off at infinity -/

section Cutoff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- `‖D^{k+1} f x - D^{k+1} g x‖ = ‖D(D^k f) x - D(D^k g) x‖`: the currying isometry. -/
theorem norm_iteratedFDeriv_succ_sub (f g : E → F) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ (k + 1) f x - iteratedFDeriv ℝ (k + 1) g x‖ =
      ‖fderiv ℝ (iteratedFDeriv ℝ k f) x - fderiv ℝ (iteratedFDeriv ℝ k g) x‖ := by
  rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, comp_apply, comp_apply,
    ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]

/-- **Cutting off at infinity in the seminorm**: let `χ` be smooth, compactly supported, `= 1` on
the closed unit ball, and `g` smooth with `D^i g ∈ Lᵖ` for `i ≤ k + 1`, `1 ≤ p < ∞`. Then for
`0 < σ < 1`, `[D^k (χ(·/R) g) - D^k g]_{W^{σ,p}(E)} → 0` as `R = m + 1 → ∞`. -/
theorem tendsto_fracDiffENorm_iteratedFDeriv_cutoff_smul_sub {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχ1 : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    {g : E → F} (hg : ContDiff ℝ ∞ g) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {k : ℕ}
    (hgp : ∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i g) p μ) {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) :
    Tendsto (fun m : ℕ ↦ fracDiffENorm μ univ p σ (fun x ↦ iteratedFDeriv ℝ k
      (fun y ↦ χ (((m : ℝ) + 1)⁻¹ • y) • g y) x - iteratedFDeriv ℝ k g x)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hCle⟩ := exists_fracDiffENorm_le_of_contDiff (μ := μ)
    (G := E [×k]→L[ℝ] F) hp hp' hσ₀ hσ₁
  set ψ : ℕ → E → F := fun m y ↦ χ (((m : ℝ) + 1)⁻¹ • y) • g y
  have hψ : ∀ m, ContDiff ℝ ∞ (ψ m) := fun m ↦ (hχ.comp (contDiff_const_smul _)).smul hg
  have hd : ∀ (u : E → F), ContDiff ℝ ∞ u → ContDiff ℝ 1 (iteratedFDeriv ℝ k u) :=
    fun u hu ↦ hu.iteratedFDeriv_right (by exact_mod_cast le_top)
  have h0 := tendsto_eLpNorm_iteratedFDeriv_cutoff_smul_sub (μ := μ) hχ hχc hχ1 hg hp' hgp
    (Nat.le_succ k)
  have h1 := tendsto_eLpNorm_iteratedFDeriv_cutoff_smul_sub (μ := μ) hχ hχc hχ1 hg hp' hgp le_rfl
  have hlim := ENNReal.Tendsto.const_mul (h0.add h1) (Or.inr hC)
  rw [add_zero, mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun m ↦ (hCle _ ((hd _ (hψ m)).sub (hd _ hg))).trans_eq ?_
  congr 2
  refine eLpNorm_congr_norm_ae
    (((hd _ (hψ m)).sub (hd _ hg)).continuous_fderiv one_ne_zero).aestronglyMeasurable
    (((hψ m).continuous_iteratedFDeriv (by exact_mod_cast le_top)).sub
      (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top))).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [fderiv_fun_sub ((hd _ (hψ m)).differentiable one_ne_zero x)
    ((hd _ hg).differentiable one_ne_zero x),
    ← norm_iteratedFDeriv_succ_sub]

end Cutoff

/-! ### Truncation of a function with finite seminorm -/

section Truncation

omit [CompleteSpace G] in
/-- **Truncation in `W^{s,p}(E)`**, `0 < s < 1`, `1 ≤ p < ∞`: let `χ` be `L`-Lipschitz with
`χ 0 = 1` and `|χ| ≤ M`, and `c i → 0`. For `v ∈ Lᵖ(E; G)` with `[v]_{W^{s,p}(E)} < ∞`, the
truncations `χ(c i ·) v` converge to `v` in `Lᵖ` and in the seminorm. -/
theorem tendsto_cutoff_smul_sub {χ : E → ℝ} {L : ℝ≥0} (hχ : LipschitzWith L χ) (hχ0 : χ 0 = 1)
    {M : ℝ} (hχM : ∀ x, |χ x| ≤ M) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {c : ι → ℝ} (hc : Tendsto c l (𝓝 0)) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hs₀ : 0 < s)
    (hs₁ : s < 1) {v : E → G} (hv : MemLp v p μ) (hvs : fracDiffENorm μ univ p s v ≠ ⊤) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ χ (c i • x) • v x - v x) p μ) l (𝓝 0) ∧
      Tendsto (fun i ↦ fracDiffENorm μ univ p s (fun x ↦ χ (c i • x) • v x - v x)) l
        (𝓝 0) := by
  wlog hc1 : ∀ i, |c i| ≤ 1 generalizing c
  · have hc' : Tendsto (fun i ↦ max (-1) (min 1 (c i))) l (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (-1 : ℝ))).max
        ((tendsto_const_nhds (x := (1 : ℝ))).min hc)
      rwa [min_eq_right zero_le_one, max_eq_right (by norm_num)] at h
    have he : ∀ᶠ i in l, max (-1) (min 1 (c i)) = c i := by
      filter_upwards [hc.eventually (Ioo_mem_nhds neg_one_lt_zero one_pos)] with i hi
      rw [min_eq_right hi.2.le, max_eq_right hi.1.le]
    have h := this hc' fun i ↦ abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    exact ⟨h.1.congr' (he.mono fun i hi ↦ by simp only [hi]),
      h.2.congr' (he.mono fun i hi ↦ by simp only [hi])⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hM : 1 ≤ M := by simpa [hχ0] using hχM 0
  set ψ : ι → E → ℝ := fun i x ↦ χ (c i • x) - 1
  have hψc : ∀ i, Continuous (ψ i) := fun i ↦
    (hχ.continuous.comp (continuous_const_smul _)).sub continuous_const
  have hψ1 : ∀ i x, ‖ψ i x‖ ≤ M + 1 := fun i x ↦
    (abs_sub _ _).trans (by rw [abs_one]; linarith [hχM (c i • x)])
  have hψL : ∀ i x y, ‖ψ i x - ψ i y‖ ≤ L * ‖x - y‖ := fun i x y ↦ by
    have := hχ.norm_sub_le (c i • x) (c i • y)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs (c i)] at this
    rw [sub_sub_sub_cancel_right]
    exact this.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (hc1 i)) L.coe_nonneg)
  have hlim : ∀ x, Tendsto (fun i ↦ ψ i x • v x) l (𝓝 0) := fun x ↦ by
    have h := ((hχ.continuous.tendsto _).comp (hc.smul_const x)).sub_const 1
    simpa [hχ0] using h.smul_const (v x)
  have hw : ∀ i, (fun x ↦ χ (c i • x) • v x - v x) = fun x ↦ ψ i x • v x := fun i ↦ by
    funext x
    rw [sub_smul, one_smul]
  have hm : ∀ i, AEStronglyMeasurable (fun x ↦ ψ i x • v x) μ := fun i ↦
    (hψc i).aestronglyMeasurable.smul hv.aestronglyMeasurable
  simp only [hw, fracDiffENorm_univ]
  have hQ : MemLp (fracDiffQuot p s v) p (μ.prod μ) := by
    simpa using memLp_fracDiffQuot (Ω := univ) hp0 (by simpa using hvs.lt_top)
  set k := fracLipKernel (E := E) p s L (2 * (M + 1))
  have hk : StronglyMeasurable k := (measurable_fracLipKernel _ _ _ _).stronglyMeasurable
  have hK : MemLp (fun z : E × E ↦ ‖v z.2‖ * ‖k (z.1 - z.2)‖) p (μ.prod μ) := by
    have hKm : AEStronglyMeasurable (fun z : E × E ↦ ‖v z.2‖ * ‖k (z.1 - z.2)‖) (μ.prod μ) :=
      hv.aestronglyMeasurable.comp_snd.norm.mul (hk.comp_measurable
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable.norm
    exact (memLp_iff_eLpNorm_of_ne_zero hp0).2 ((eLpNorm_prod_le_of_le_mul hp0 hp' le_rfl hKm
      hv.aestronglyMeasurable hk (ae_of_all _ fun z ↦ by
        rw [norm_mul, norm_norm, norm_norm])).trans_lt (ENNReal.mul_lt_top hv.eLpNorm_lt_top
          (eLpNorm_fracLipKernel_lt_top μ hp0 hp' hs₀ hs₁ L.coe_nonneg (by linarith))))
  refine ⟨tendsto_eLpNorm_zero_of_dominated hp' hm (hv.norm.const_mul (M + 1))
      (fun i ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ hlim),
    tendsto_eLpNorm_zero_of_dominated hp' (fun i ↦ (hm i).fracDiffQuot p s)
      ((hQ.norm.const_mul (M + 1)).add hK) (fun i ↦ ae_of_all _ fun z ↦ ?_)
      (ae_of_all _ fun z ↦ ?_)⟩
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hψ1 i x) (norm_nonneg _)
  · refine (norm_fracDiffQuot_smul_le (ψ i) v z).trans (add_le_add
      (mul_le_mul_of_nonneg_right (hψ1 i z.1) (norm_nonneg _)) (mul_le_mul_of_nonneg_left
        ((rpow_mul_le_fracLipKernel (hψL i _ _) ?_).trans (Real.le_norm_self _)) (norm_nonneg _)))
    exact (norm_sub_le_of_le (hψ1 i _) (hψ1 i _)).trans_eq (two_mul _).symm
  · simpa [fracDiffQuot_apply] using ((hlim z.1).sub (hlim z.2)).const_smul
      (‖z.1 - z.2‖ ^ (-(s + Module.finrank ℝ E * p⁻¹.toReal)) : ℝ)

end Truncation

/-! ### Density of test functions -/

section Density

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}

/-- **Test functions are in `W^{s,p}(E)`** for every real `s` and `1 ≤ p < ∞`. -/
theorem memWsp_testFunction (hp : 1 ≤ p) (hp' : p ≠ ⊤) (φ : 𝓓((⊤ : Opens E), F)) :
    MemWsp μ ⊤ p s φ := by
  refine ⟨memWkp_testFunction φ, fun hσ ↦ ?_⟩
  obtain ⟨C, hC, hCle⟩ := exists_fracDiffENorm_le_of_contDiff (μ := μ)
    (G := E [×⌊s⌋₊]→L[ℝ] F) hp hp' ((Int.fract_nonneg s).lt_of_ne' hσ) (Int.fract_lt_one s)
  rw [Opens.coe_top, fracDiffENorm_congr_ae
    (by simpa using weakIteratedFDeriv_testFunction_ae_eq (μ := μ) φ ⌊s⌋₊)]
  refine (hCle _ (φ.contDiff.iteratedFDeriv_right (by exact_mod_cast le_top))).trans_lt
    (ENNReal.mul_lt_top hC.lt_top (ENNReal.add_lt_top.2
      ⟨(memLp_iteratedFDeriv_testFunction φ _).eLpNorm_lt_top, ?_⟩))
  rw [eLpNorm_congr_norm_ae
    ((φ.contDiff.iteratedFDeriv_right (m := 1)
      (by exact_mod_cast le_top)).continuous_fderiv one_ne_zero).aestronglyMeasurable
    (memLp_iteratedFDeriv_testFunction (p := p) φ _).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ norm_fderiv_iteratedFDeriv)]
  exact (memLp_iteratedFDeriv_testFunction φ _).eLpNorm_lt_top

/-- **Test functions are dense in `W^{s,p}(E)`**, quantitative form: for `f ∈ W^{s,p}(E; F)`,
`s = k + σ` (`k = ⌊s⌋₊`, `σ = Int.fract s`), `1 ≤ p < ∞` and `ε ≠ 0`, there is a test function
`ψ ∈ 𝓓(E, F)` with `‖D^j ψ - D^j f‖_{Lᵖ} ≤ ε` for all `j ≤ k` and, for noninteger `s`,
`[D^k ψ - D^k f]_{W^{σ,p}(E)} ≤ ε` (`D^k` in the operator norm, as in `MemWsp`). Mollify, then
cut off at infinity. -/
theorem MemWsp.exists_testFunction_le (hf : MemWsp μ ⊤ p s f) (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ ψ : 𝓓((⊤ : Opens E), F),
      (∀ j ≤ ⌊s⌋₊, eLpNorm (fun x ↦ iteratedFDeriv ℝ j ψ x - weakIteratedFDeriv μ ⊤ j f x) p μ
        ≤ ε) ∧
      (Int.fract s ≠ 0 → fracDiffENorm μ univ p (Int.fract s)
        (fun x ↦ iteratedFDeriv ℝ ⌊s⌋₊ ψ x - weakIteratedFDeriv μ ⊤ ⌊s⌋₊ f x) ≤ ε) := by
  set k := ⌊s⌋₊
  set σ := Int.fract s
  have hfk : MemWkp μ ⊤ p k f := hf.memWkp
  rcases eq_or_ne σ 0 with hσ | hσ
  · obtain ⟨ψ, hψ⟩ := hfk.exists_testFunction_eLpNorm_sub_le hp hp' hε
    exact ⟨ψ, hψ, fun h ↦ absurd hσ h⟩
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_contDiff_eq_one_of_norm_le_one E
  set v := fun i : ℕ ↦ (bumpOfRadius E (1 / ((i : ℝ) + 1))).normed μ ⋆[lsm, μ] f
  have hv : ∀ i, ContDiff ℝ ∞ (v i) := fun i ↦ hfk.contDiff_normed_convolution hp _
  have hvp : ∀ i j, MemLp (iteratedFDeriv ℝ j (v i)) p μ := fun i j ↦
    memLp_iteratedFDeriv_normed_convolution _ hp (by simpa using hf.memLp) j
  have hmol : Tendsto (fun i ↦ fracDiffENorm μ univ p σ fun x ↦ iteratedFDeriv ℝ k (v i) x -
      weakIteratedFDeriv μ ⊤ k f x) atTop (𝓝 0) := by
    refine (tendsto_fracDiffENorm_normed_convolution_sub (tendsto_bumpOfRadius_one_div_rOut E) hp
      hp' (hfk.memLp_weakIteratedFDeriv_top le_rfl) (by simpa using (hf.2 hσ).ne)).congr fun i ↦ ?_
    congr 1
    funext x
    rw [hfk.iteratedFDeriv_normed_convolution_top _ le_rfl x]
    rfl
  have hcut := fun i ↦ tendsto_fracDiffENorm_iteratedFDeriv_cutoff_smul_sub (k := k) hχ hχc hχ1
    (hv i) hp hp' (fun j _ ↦ hvp i j) ((Int.fract_nonneg s).lt_of_ne' hσ) (Int.fract_lt_one s)
  have hmol' : ∀ j ≤ k, Tendsto (fun i ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j (v i) x -
      weakIteratedFDeriv μ ⊤ j f x) p μ) atTop (𝓝 0) := fun j hj ↦
    hfk.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub hp hp'
      (tendsto_bumpOfRadius_one_div_rOut E) hj
  have hcut' : ∀ i, ∀ j ≤ k, Tendsto (fun m ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j
      (cutoffAtInfinity hχ hχc (hv i) m) x - iteratedFDeriv ℝ j (v i) x) p μ) atTop (𝓝 0) :=
    fun i j hj ↦ tendsto_eLpNorm_iteratedFDeriv_cutoff_smul_sub hχ hχc hχ1 (hv i) hp'
      (fun j _ ↦ hvp i j) hj
  obtain ⟨i, m, h⟩ := exists_add_le_of_tendsto_zero (finite_Iic k)
    (fun j hj ↦ add_zero (0 : ℝ≥0∞) ▸ (hmol' j hj).add hmol)
    (fun i j hj ↦ add_zero (0 : ℝ≥0∞) ▸ (hcut' i j hj).add (hcut i)) hε
  refine ⟨cutoffAtInfinity hχ hχc (hv i) m, fun j hj ↦ ?_, fun _ ↦ ?_⟩
  · exact (eLpNorm_sub_le_eLpNorm_sub_add_eLpNorm_sub hp _ (iteratedFDeriv ℝ j (v i)) _).trans
      ((add_comm _ _).trans_le ((add_le_add le_self_add le_self_add).trans (h j hj)))
  · refine le_trans ?_ ((add_le_add le_add_self le_add_self).trans (h k self_mem_Iic))
    rw [add_comm]
    refine le_of_eq_of_le ?_ (fracDiffENorm_add_le hp)
    simp only [Pi.add_def, sub_add_sub_cancel]
    rfl

/-- **Test functions are dense in `W^{s,p}(E)`** for `1 ≤ p < ∞` and every real `s`: for
`f ∈ W^{s,p}(E; F)`, `s = k + σ`, there are test functions `φ n ∈ 𝓓(E, F)` with `D^j φ n → D^j f`
in `Lᵖ` for `j ≤ k` and, for noninteger `s`, `[D^k φ n - D^k f]_{W^{σ,p}(E)} → 0`. -/
theorem MemWsp.exists_testFunction_tendsto (hf : MemWsp μ ⊤ p s f) (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F),
      (∀ j ≤ ⌊s⌋₊, Tendsto (fun n ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j (φ n) x -
        weakIteratedFDeriv μ ⊤ j f x) p μ) atTop (𝓝 0)) ∧
      (Int.fract s ≠ 0 → Tendsto (fun n ↦ fracDiffENorm μ univ p (Int.fract s)
        (fun x ↦ iteratedFDeriv ℝ ⌊s⌋₊ (φ n) x - weakIteratedFDeriv μ ⊤ ⌊s⌋₊ f x)) atTop
          (𝓝 0)) := by
  choose φ hφ using fun n : ℕ ↦ hf.exists_testFunction_le hp hp'
    (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := n) (α := ℝ))).ne'
  have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ⟨φ, fun j hj ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ ↦ zero_le) fun n ↦ (hφ n).1 j hj, fun hσ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds h0 (fun _ ↦ zero_le) fun n ↦ (hφ n).2 hσ⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- At order `0`, classical and weak derivatives are the values:
`D⁰φ x - D⁰f x = (φ x - f x)` under the identification `E [×0]→L[ℝ] F ≃ F`. -/
theorem iteratedFDeriv_zero_sub_weakIteratedFDeriv_zero (Ω : Opens E) (φ : E → F) (x : E) :
    iteratedFDeriv ℝ 0 φ x - weakIteratedFDeriv μ Ω 0 f x =
      (continuousMultilinearCurryFin0 ℝ E F).symm (φ x - f x) := by
  rw [iteratedFDeriv_zero_eq_comp, weakIteratedFDeriv_zero_apply, comp_apply,
    LinearIsometryEquiv.map_sub]

/-- **Test functions are dense in `W^{s,p}(E)`, `0 < s < 1`**, seminorm form: for `f ∈ Lᵖ(E; F)`
with `[f]_{W^{s,p}(E)} < ∞`, `1 ≤ p < ∞`, there are test functions `φ n ∈ 𝓓(E, F)` with
`‖φ n - f‖_{Lᵖ} → 0` and `[φ n - f]_{W^{s,p}(E)} → 0`. -/
theorem exists_testFunction_tendsto_fracDiffENorm (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hs₀ : 0 < s)
    (hs₁ : s < 1) (hf : MemLp f p μ) (hfs : fracDiffENorm μ univ p s f ≠ ⊤) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F),
      Tendsto (fun i ↦ eLpNorm (fun x ↦ φ i x - f x) p μ) atTop (𝓝 0) ∧
      Tendsto (fun i ↦ fracDiffENorm μ univ p s (fun x ↦ φ i x - f x)) atTop (𝓝 0) := by
  have hk : ⌊s⌋₊ = 0 := Nat.floor_eq_zero.2 hs₁
  have hσ : Int.fract s = s := Int.fract_eq_self.2 ⟨hs₀.le, hs₁⟩
  have hW : MemWsp μ ⊤ p s f := by
    refine ⟨by rw [hk]; exact memWkp_zero_iff.2 (by simpa using hf), fun _ ↦ ?_⟩
    rw [hk, hσ, weakIteratedFDeriv_zero, Opens.coe_top, fracDiffENorm_linearIsometryEquiv_comp
      (continuousMultilinearCurryFin0 ℝ E F).symm f]
    exact hfs.lt_top
  obtain ⟨φ, h1, h2⟩ := hW.exists_testFunction_tendsto hp hp'
  have h2 := h2 (by rw [hσ]; exact hs₀.ne')
  rw [hσ] at h2
  have h1 := h1 _ le_rfl
  revert h1 h2
  generalize ⌊s⌋₊ = k at hk ⊢
  subst hk
  intro h2 h1
  have e0 : ∀ i, (fun x ↦ iteratedFDeriv ℝ 0 (φ i) x - weakIteratedFDeriv μ ⊤ 0 f x) =
      fun x ↦ (continuousMultilinearCurryFin0 ℝ E F).symm (φ i x - f x) := fun i ↦
    funext fun x ↦ iteratedFDeriv_zero_sub_weakIteratedFDeriv_zero ..
  have e1 : ∀ i, eLpNorm (fun x ↦ iteratedFDeriv ℝ 0 (φ i) x - weakIteratedFDeriv μ ⊤ 0 f x) p μ =
      eLpNorm (fun x ↦ φ i x - f x) p μ := fun i ↦
    by rw [e0, eLpNorm_linearIsometryEquiv_comp]
  have e2 : ∀ i, fracDiffENorm μ univ p s
      (fun x ↦ iteratedFDeriv ℝ 0 (φ i) x - weakIteratedFDeriv μ ⊤ 0 f x) =
      fracDiffENorm μ univ p s (fun x ↦ φ i x - f x) := fun i ↦
    by
      rw [e0]
      exact fracDiffENorm_linearIsometryEquiv_comp
        (continuousMultilinearCurryFin0 ℝ E F).symm _
  simp only [e1, e2] at h1 h2
  exact ⟨φ, h1, h2⟩

end Density

/-! ### The bundled form -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}

/-- **Test functions are dense in `W^{s,p}(E; F)`**, bundled form: for `1 ≤ p < ∞` and every real
`s`, the elements of `W^{s,p}(E; F)` represented by a test function are dense. -/
theorem WspSpace.dense_setOf_testFunction (hp : p ≠ ⊤) :
    Dense {u : WspSpace μ ⊤ p s F | ∃ φ : 𝓓((⊤ : Opens E), F), (u : E → F) =ᵐ[μ] φ} := by
  intro u
  have hp1 : 1 ≤ p := Fact.out
  set k := ⌊s⌋₊
  obtain ⟨φ, h1, h2⟩ := u.memWsp.exists_testFunction_tendsto hp1 hp
  have hφ : ∀ n, MemWsp μ ⊤ p s (φ n) := fun n ↦ memWsp_testFunction hp1 hp (φ n)
  have hw : ∀ n, (WspSpace.ofMemWsp (hφ n) : E → F) =ᵐ[μ] φ n := fun n ↦ by
    simpa using WspSpace.coeFn_ofMemWsp (hφ n)
  refine mem_closure_of_tendsto (f := fun n ↦ WspSpace.ofMemWsp (hφ n)) (b := atTop) ?_
    (Eventually.of_forall fun n ↦ ⟨φ n, hw n⟩)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ WspSpace.norm_le_add _) ?_
  rw [← add_zero (0 : ℝ)]
  have hc : ∀ v : WspSpace μ ⊤ p s F, (v.toWkpSpace : E → F) = v := fun v ↦ rfl
  have hw' : ∀ n, (WspSpace.ofMemWsp (hφ n) : E → F) =ᵐ[μ.restrict (⊤ : Opens E)] φ n :=
    fun n ↦ WspSpace.coeFn_ofMemWsp (hφ n)
  refine Tendsto.add ?_ ?_
  · -- the `W^{k,p}` part
    simp only [WspSpace.toWkpSpace_sub]
    rw [← tendsto_iff_norm_sub_tendsto_zero, WkpSpace.tendsto_iff_eLpNorm]
    intro j hj
    have e : ∀ n, eLpNorm (fun x ↦ iteratedFDeriv ℝ j (φ n) x - weakIteratedFDeriv μ ⊤ j u x)
        p μ = eLpNorm (fun x ↦ weakIteratedFDeriv μ ⊤ j (WspSpace.ofMemWsp (hφ n)).toWkpSpace x -
          weakIteratedFDeriv μ ⊤ j u.toWkpSpace x) p (μ.restrict (⊤ : Opens E)) := fun n ↦ by
      rw [hc, hc]
      simp only [restrict_top_eq]
      refine eLpNorm_congr_ae ?_
      have h₁ := weakIteratedFDeriv_congr_ae (j := j) (hw' n)
      have h₂ := weakIteratedFDeriv_testFunction_ae_eq (μ := μ) (φ n) j
      simp only [restrict_top_eq] at h₁ h₂
      filter_upwards [h₁, h₂] with x hx₁ hx₂
      rw [hx₁, hx₂]
    exact (h1 j hj).congr e
  · -- the fractional part, through the homogeneous seminorm
    by_cases hσ : Int.fract s = 0
    · simp only [WspSpace.fracDiffQuotLp_of_fract_eq_zero hσ, norm_zero]
      exact tendsto_const_nhds
    set T : (E [×k]→L[ℝ] F) →L[ℝ] FrobeniusMultilinear E F k :=
      (FrobeniusMultilinear.continuousLinearEquiv E F k).symm.toContinuousLinearMap
    have hb : ∀ n, homogeneousWspENorm μ ⊤ p s ⇑(WspSpace.ofMemWsp (hφ n) - u) ≤
        ‖T‖ₑ * fracDiffENorm μ univ p (Int.fract s)
          (fun x ↦ iteratedFDeriv ℝ k (φ n) x - weakIteratedFDeriv μ ⊤ k u x) := by
      intro n
      have hae : (⇑(WspSpace.ofMemWsp (hφ n) - u) : E → F) =ᵐ[μ.restrict (⊤ : Opens E)]
          ⇑(φ n) - ⇑u := by
        filter_upwards [Lp.coeFn_sub (WspSpace.ofMemWsp (hφ n)).toLp u.toLp, hw' n] with x h₁ h₂
        rw [Pi.sub_apply, ← h₂, ← Pi.sub_apply, ← h₁]
        rfl
      have hg : MemWkp μ ⊤ p k (⇑(φ n) - ⇑u) :=
        (memWkp_testFunction (φ n)).sub u.memWsp.memWkp
      rw [homogeneousWspENorm_congr_ae hae,
        homogeneousWspENorm_of_fract_ne_zero hσ ⟨_, hg.hasWeakFTaylorSeriesUpTo⟩]
      refine (fracDiffENorm_continuousLinearMap_comp_le T _).trans_eq ?_
      congr 1
      have h₁ := (memWkp_testFunction (μ := μ) (p := p) (k := k) (φ n)).weakIteratedFDeriv_sub
        u.memWsp.memWkp le_rfl
      have h₂ := weakIteratedFDeriv_testFunction_ae_eq (μ := μ) (φ n) k
      simp only [Opens.coe_top] at h₁ h₂ ⊢
      refine fracDiffENorm_congr_ae ?_
      filter_upwards [h₁, h₂] with x hx₁ hx₂
      rw [hx₁, Pi.sub_apply, hx₂]
    have hlim : Tendsto (fun n ↦ homogeneousWspENorm μ ⊤ p s
        ⇑(WspSpace.ofMemWsp (hφ n) - u)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hb
      simpa using ENNReal.Tendsto.const_mul (h2 hσ) (Or.inr eNorm_ne_top)
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    refine this.congr fun n ↦ ?_
    simp only [comp_apply, ← WspSpace.enorm_fracDiffQuotLp hσ]
    rfl

end Bundled

end PDEResLib
