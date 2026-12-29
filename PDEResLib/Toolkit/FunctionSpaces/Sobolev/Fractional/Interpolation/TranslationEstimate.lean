import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.TranslationEstimate
import PDEResLib.Toolkit.MeasureTheory.Lp.LpInterpolation

/-!
# Translation estimates from the Gagliardo seminorm on sets

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `n = dim E`,
`G` a real normed space, `Ω ⊆ E` an arbitrary set and `1 ≤ p < ∞`. The Gagliardo seminorm
`[g]_{W^{s,p}(Ω)} = PDEResLib.fracDiffENorm μ Ω p s g` controls the translation differences
`g(· + h) - g` on the part of `Ω` that has "room" for a ball between `x` and `x + h`. This is the
fractional counterpart of the `W^{1,p}` translation estimate
`MemWkp.eLpNorm_sub_comp_add_le` (`Sobolev/Calculus/TranslationEstimate.lean`), and the input of the
cone-averaging embeddings on domains.

## Main results

* **Kernel bounds** `PDEResLib.enorm_sub_rpow_le_mul_enorm_fracDiffQuot_rpow` (near the diagonal,
  `‖g x - g y‖ᵖ ≤ R^{n+sp} ‖Q_g(x, y)‖ᵖ` for `‖x - y‖ ≤ R`) and
  `PDEResLib.div_enorm_sub_rpow_le` (away from it).
* **Ball-averaging translation estimate** `PDEResLib.lintegral_sub_comp_add_rpow_le_of_subset`:
  if `A ⊆ Ω`, `A + h ⊆ Ω` and `A + B ⊆ Ω` for a set `B` of positive finite measure all of whose
  points `ζ` satisfy `‖ζ‖ ≤ R` and `‖h - ζ‖ ≤ R`, then
  `∫_A ‖g(x + h) - g(x)‖ᵖ ≤ 2ᵖ R^{n+sp} μ(B)⁻¹ [g]_{W^{s,p}(Ω)}ᵖ`.
  Special cases: balls `PDEResLib.lintegral_sub_comp_add_rpow_le_of_closedBall_subset`, and the
  midpoint ball `PDEResLib.lintegral_sub_comp_add_rpow_le_of_midpoint_ball_subset`
  (`∫_A ‖g(x + h) - g(x)‖ᵖ ≤ 2^{p+n} μ(B(0,1))⁻¹ ‖h‖^{sp} [g]ᵖ`, a Hölder gain of order `s`).
* **The abstract translation estimate with ball room**
  `PDEResLib.HasBallTranslationEstimate μ U g p θ L M` (`Sobolev/Fractional/Defs.lean`):
  `∫_B ‖g(x + h) - g(x)‖ᵖ ≤ r^{θp} Mᵖ` whenever `B + h ⊆ U` and `B + closedBall c r ⊆ U` with
  `‖c‖, ‖h‖ ≤ L r`. It holds with `M = C [g]_{W^{θ,p}(U)}`
  (`PDEResLib.hasBallTranslationEstimate_fracDiffENorm`); `HasBallTranslationEstimate.mono`,
  `HasBallTranslationEstimate.congr_ae`.
* **Lyapunov interpolation of translation differences**
  `PDEResLib.eLpNorm_sub_comp_add_le_interp`: for `1/q = (1-l)/p + l/q₂`,
  `‖g(· + h) - g‖_{L^q(A)} ≤ ‖g(· + h) - g‖_{Lᵖ(A)}^{1-l} (2 ‖g‖_{L^{q₂}(Ω)})^l`; consequences
  `PDEResLib.HasBallTranslationEstimate.interp` (Hölder gain `θ(1-l)` at exponent `q`) and
  `PDEResLib.MemWkp.eLpNorm_sub_comp_add_le_interp` (the `W^{1,p}` translation estimate with
  Hölder gain `1 - l` at exponent `q`).

## Implementation notes

* Everything is basis-free: the balls and the kernel use the norm of `E`, and the volume of a ball
  is `r^n μ(B(0,1))`. On `EuclideanSpace ℝ (Fin d)` with the Euclidean norm the ball-averaging
  estimate contains the coordinate version with sup-norm cubes `B` (take `B` the cube; its points
  satisfy the Euclidean conditions `‖ζ‖ ≤ R`, `‖h - ζ‖ ≤ R`).
* Measurability: `g` is only assumed a.e. strongly measurable on `Ω`; it is replaced by a strongly
  measurable representative, using that translations preserve null sets
  (`PDEResLib.ae_eq_comp_add_right_restrict`, `Sobolev/Calculus/TranslationEstimate.lean`). No
  integrability of `g` is needed: all integrals are lower integrals.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### Pointwise kernel bounds -/

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G]

omit [NormedSpace ℝ E] in
/-- **Kernel bound near the diagonal**: if `‖x - y‖ ≤ R` and `e ≥ 0`, then
`‖g x - g y‖^q ≤ R^e (‖g x - g y‖^q / ‖x - y‖^e)` (`q > 0`). -/
theorem enorm_sub_rpow_le_mul_div_of_norm_le (g : E → G) {q e R : ℝ} (hq : 0 < q) (he : 0 ≤ e)
    {x y : E} (hxy : ‖x - y‖ ≤ R) :
    ‖g x - g y‖ₑ ^ q ≤ ENNReal.ofReal R ^ e * (‖g x - g y‖ₑ ^ q / ‖x - y‖ₑ ^ e) := by
  rcases eq_or_ne x y with rfl | hne
  · simp [ENNReal.zero_rpow_of_pos hq]
  have h0 : ‖x - y‖ₑ ^ e ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 (by simpa [sub_eq_zero] using hne)) eNorm_ne_top).ne'
  have ht : ‖x - y‖ₑ ^ e ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg he eNorm_ne_top
  calc ‖g x - g y‖ₑ ^ q = ‖x - y‖ₑ ^ e * (‖g x - g y‖ₑ ^ q / ‖x - y‖ₑ ^ e) :=
        (ENNReal.mul_div_cancel h0 ht).symm
    _ ≤ _ := by
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hxy

omit [NormedSpace ℝ E] in
/-- **Kernel bound away from the diagonal**: if `0 < r ≤ ‖x - y‖` and `e ≥ 0`, then
`a / ‖x - y‖^e ≤ r^{-e} a`. -/
theorem div_enorm_sub_rpow_le (a : ℝ≥0∞) {e r : ℝ} (he : 0 ≤ e) (hr : 0 < r) {x y : E}
    (hxy : r ≤ ‖x - y‖) : a / ‖x - y‖ₑ ^ e ≤ ENNReal.ofReal (r ^ (-e)) * a := by
  rw [div_eq_mul_inv, mul_comm, ← ENNReal.rpow_neg, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_pos (hr.trans_le hxy)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_nonpos hr hxy (neg_nonpos.2 he))) a

variable [NormedSpace ℝ G] {p : ℝ≥0∞} {s : ℝ}

local notation "n" => (Module.finrank ℝ E : ℝ)

/-- **Kernel lower bound near the diagonal**, in terms of the difference quotient: if
`‖x - y‖ ≤ R`, `0 < p < ∞` and `n + sp ≥ 0`, then `‖g x - g y‖ᵖ ≤ R^{n+sp} ‖Q_g(x, y)‖ᵖ`. -/
theorem enorm_sub_rpow_le_mul_enorm_fracDiffQuot_rpow (g : E → G) (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (he : 0 ≤ n + s * p.toReal) {R : ℝ} {z : E × E} (hz : ‖z.1 - z.2‖ ≤ R) :
    ‖g z.1 - g z.2‖ₑ ^ p.toReal ≤
      ENNReal.ofReal R ^ (n + s * p.toReal) * ‖fracDiffQuot p s g z‖ₑ ^ p.toReal := by
  rw [enorm_fracDiffQuot_rpow hp0 hp]
  exact enorm_sub_rpow_le_mul_div_of_norm_le g (ENNReal.toReal_pos hp0 hp) he hz

end Pointwise

/-! ### The ball-averaging translation estimate -/

section BallAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞} {s : ℝ}

local notation "n" => (Module.finrank ℝ E : ℝ)

omit [μ.IsAddHaarMeasure] in
/-- The ball-averaging estimate for a strongly measurable `g`. -/
private theorem lintegral_sub_comp_add_rpow_le_aux [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (he : 0 ≤ n + s * p.toReal) {g : E → G} (hg : StronglyMeasurable g) {Ω A B : Set E} {h : E}
    (hAΩ : A ⊆ Ω) (hAh : ∀ x ∈ A, x + h ∈ Ω) (hB0 : μ B ≠ 0) (hBt : μ B ≠ ⊤) {R : ℝ}
    (hR₁ : ∀ ζ ∈ B, ‖ζ‖ ≤ R) (hR₂ : ∀ ζ ∈ B, ‖h - ζ‖ ≤ R) (hball : ∀ x ∈ A, ∀ ζ ∈ B, x + ζ ∈ Ω) :
    ∫⁻ x in A, ‖g (x + h) - g x‖ₑ ^ p.toReal ∂μ ≤
      2 ^ p.toReal * ENNReal.ofReal R ^ (n + s * p.toReal) * (μ B)⁻¹ *
        fracDiffENorm μ Ω p s g ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  set q := p.toReal with hq_def
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  set e := n + s * q with he_def
  set K : E → E → ℝ≥0∞ := fun x y ↦ ‖g x - g y‖ₑ ^ q / ‖x - y‖ₑ ^ e with hK_def
  have hKm : ∀ {φ ψ : E × E → E}, Measurable φ → Measurable ψ →
      Measurable fun z ↦ K (φ z) (ψ z) := fun hφ hψ ↦
    (((hg.comp_measurable hφ).sub (hg.comp_measurable hψ)).eNorm.pow_const _).div
      ((hφ.sub hψ).eNorm.pow_const _)
  have hK₁ : ∀ {φ ψ : E → E}, Measurable φ → Measurable ψ →
      Measurable fun z ↦ K (φ z) (ψ z) := fun hφ hψ ↦
    (((hg.comp_measurable hφ).sub (hg.comp_measurable hψ)).eNorm.pow_const _).div
      ((hφ.sub hψ).eNorm.pow_const _)
  have hKs : ∀ x y, K x y = K y x := fun x y ↦ by
    simp only [hK_def, eNorm_sub_rev (g x), eNorm_sub_rev x]
  have hT : fracDiffENorm μ Ω p s g ^ q = ∫⁻ x in Ω, ∫⁻ y in Ω, K x y ∂μ ∂μ :=
    fracDiffENorm_rpow_eq_lintegral hp0 hp hg.aestronglyMeasurable
  set T := ∫⁻ x in Ω, ∫⁻ y in Ω, K x y ∂μ ∂μ
  set c : ℝ≥0∞ := 2 ^ (q - 1) * ENNReal.ofReal R ^ e with hc_def
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg he ENNReal.ofReal_ne_top)
  set I₁ : E → ℝ≥0∞ := fun x ↦ ∫⁻ ζ in B, K (x + h) (x + ζ) ∂μ
  set I₂ : E → ℝ≥0∞ := fun x ↦ ∫⁻ ζ in B, K (x + ζ) x ∂μ
  have hI₁m : Measurable I₁ :=
    (hKm (measurable_fst.add_const h) (measurable_fst.add measurable_snd)).lintegral_prod_right'
  have hI₂m : Measurable I₂ :=
    (hKm (measurable_fst.add measurable_snd) measurable_fst).lintegral_prod_right'
  -- the pointwise bound, by averaging over `ζ ∈ B`
  have hpt : ∀ x ∈ A, ‖g (x + h) - g x‖ₑ ^ q ≤ (μ B)⁻¹ * (c * (I₁ x + I₂ x)) := by
    intro x _
    have hm : Measurable fun ζ ↦ K (x + h) (x + ζ) :=
      hK₁ measurable_const (measurable_const.add measurable_id)
    have hm' : Measurable fun ζ ↦ K (x + ζ) x :=
      hK₁ (measurable_const.add measurable_id) measurable_const
    calc ‖g (x + h) - g x‖ₑ ^ q = (μ B)⁻¹ * (μ B * ‖g (x + h) - g x‖ₑ ^ q) :=
          (ENNReal.inv_mul_cancel_left hB0 hBt).symm
      _ ≤ (μ B)⁻¹ * (c * (I₁ x + I₂ x)) := by
          gcongr (μ B)⁻¹ * ?_
          rw [mul_comm, ← setLIntegral_const, ← lintegral_add_left hm,
            ← lintegral_const_mul' _ _ hct]
          refine setLIntegral_mono ((hm.add hm').const_mul c) fun ζ hζ ↦ ?_
          calc ‖g (x + h) - g x‖ₑ ^ q
              ≤ (‖g (x + h) - g (x + ζ)‖ₑ + ‖g (x + ζ) - g x‖ₑ) ^ q := by
                gcongr
                rw [← sub_add_sub_cancel (g (x + h)) (g (x + ζ)) (g x)]
                exact eNorm_add_le _ _
            _ ≤ 2 ^ (q - 1) * (‖g (x + h) - g (x + ζ)‖ₑ ^ q + ‖g (x + ζ) - g x‖ₑ ^ q) :=
                ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq1
            _ ≤ 2 ^ (q - 1) * (ENNReal.ofReal R ^ e * K (x + h) (x + ζ) +
                  ENNReal.ofReal R ^ e * K (x + ζ) x) := by
                gcongr
                · exact enorm_sub_rpow_le_mul_div_of_norm_le g hq0 he
                    (by rw [add_sub_add_left_eq_sub]; exact hR₂ ζ hζ)
                · exact enorm_sub_rpow_le_mul_div_of_norm_le g hq0 he
                    (by rw [add_sub_cancel_left]; exact hR₁ ζ hζ)
            _ = c * (K (x + h) (x + ζ) + K (x + ζ) x) := by rw [hc_def]; ring
  -- the two double integrals are bounded by `T`
  have hI₁ : ∫⁻ x in A, I₁ x ∂μ ≤ T := by
    have hm : Measurable fun x ↦ ∫⁻ y in Ω, K (x + h) y ∂μ :=
      (hKm (measurable_fst.add_const h) measurable_snd).lintegral_prod_right'
    calc ∫⁻ x in A, I₁ x ∂μ ≤ ∫⁻ x in A, ∫⁻ y in Ω, K (x + h) y ∂μ ∂μ :=
          setLIntegral_mono hm fun x hx ↦
            setLIntegral_comp_add_left_le (K (x + h)) x (hball x hx)
      _ ≤ T := setLIntegral_comp_add_right_le (fun x ↦ ∫⁻ y in Ω, K x y ∂μ) h hAh
  have hI₂ : ∫⁻ x in A, I₂ x ∂μ ≤ T := by
    have hm : Measurable fun x ↦ ∫⁻ y in Ω, K x y ∂μ :=
      (hKm measurable_fst measurable_snd).lintegral_prod_right'
    calc ∫⁻ x in A, I₂ x ∂μ ≤ ∫⁻ x in A, ∫⁻ y in Ω, K x y ∂μ ∂μ :=
          setLIntegral_mono hm fun x hx ↦ by
            simp only [I₂, hKs _ x]
            exact setLIntegral_comp_add_left_le (K x) x (hball x hx)
      _ ≤ T := lintegral_mono_set hAΩ
  have hBi : (μ B)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hB0
  calc ∫⁻ x in A, ‖g (x + h) - g x‖ₑ ^ q ∂μ
      ≤ ∫⁻ x in A, (μ B)⁻¹ * (c * (I₁ x + I₂ x)) ∂μ :=
        setLIntegral_mono (((hI₁m.add hI₂m).const_mul c).const_mul _) hpt
    _ = (μ B)⁻¹ * (c * (∫⁻ x in A, I₁ x ∂μ + ∫⁻ x in A, I₂ x ∂μ)) := by
        rw [lintegral_const_mul' _ _ hBi, lintegral_const_mul' _ _ hct, lintegral_add_left hI₁m]
    _ ≤ (μ B)⁻¹ * (c * (T + T)) := by gcongr
    _ = _ := by
        have h2 : (2 : ℝ≥0∞) ^ q = 2 ^ (q - 1) * 2 := by
          conv_lhs => rw [← sub_add_cancel q 1]
          rw [ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.rpow_one]
        rw [hT, h2, hc_def, ← two_mul]
        ring

omit [μ.IsAddHaarMeasure] in
/-- **Ball-averaging translation estimate.** Let `1 ≤ p < ∞`, `n + sp ≥ 0`, `g` a.e. strongly
measurable on `Ω`, `A ⊆ Ω` with `A + h ⊆ Ω`, and `B` a set of positive finite measure with
`A + B ⊆ Ω` such that every `ζ ∈ B` satisfies `‖ζ‖ ≤ R` and `‖h - ζ‖ ≤ R`. Then
`∫_A ‖g(x + h) - g(x)‖ᵖ ≤ 2ᵖ R^{n+sp} μ(B)⁻¹ [g]_{W^{s,p}(Ω)}ᵖ`.

Proof: `‖g(x + h) - g(x)‖ᵖ ≤ 2^{p-1}(‖g(x + h) - g(x + ζ)‖ᵖ + ‖g(x + ζ) - g(x)‖ᵖ)` for `ζ ∈ B`,
the kernel bound near the diagonal, averaging over `ζ ∈ B`, and two translations. Neither `A`,
`B` nor `Ω` need be measurable. -/
theorem lintegral_sub_comp_add_rpow_le_of_subset [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (he : 0 ≤ n + s * p.toReal) {Ω A B : Set E} {g : E → G}
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) {h : E} (hAΩ : A ⊆ Ω)
    (hAh : ∀ x ∈ A, x + h ∈ Ω) (hB0 : μ B ≠ 0) (hBt : μ B ≠ ⊤) {R : ℝ}
    (hR₁ : ∀ ζ ∈ B, ‖ζ‖ ≤ R) (hR₂ : ∀ ζ ∈ B, ‖h - ζ‖ ≤ R) (hball : ∀ x ∈ A, ∀ ζ ∈ B, x + ζ ∈ Ω) :
    ∫⁻ x in A, ‖g (x + h) - g x‖ₑ ^ p.toReal ∂μ ≤
      2 ^ p.toReal * ENNReal.ofReal R ^ (n + s * p.toReal) * (μ B)⁻¹ *
        fracDiffENorm μ Ω p s g ^ p.toReal := by
  rw [setLIntegral_enorm_sub_comp_add_congr hg.ae_eq_mk hAΩ hAh,
    fracDiffENorm_congr_ae hg.ae_eq_mk]
  exact lintegral_sub_comp_add_rpow_le_aux hp1 hp he hg.stronglyMeasurable_mk hAΩ hAh hB0 hBt
    hR₁ hR₂ hball

/-- **Ball-averaging translation estimate with a ball** `B = closedBall c r`, `r > 0`:
`∫_A ‖g(x + h) - g(x)‖ᵖ ≤ 2ᵖ R^{n+sp} μ(closedBall c r)⁻¹ [g]_{W^{s,p}(Ω)}ᵖ` if `A ⊆ Ω`,
`A + h ⊆ Ω`, `A + closedBall c r ⊆ Ω` and the points `ζ` of the ball satisfy `‖ζ‖ ≤ R` and
`‖h - ζ‖ ≤ R`. -/
theorem lintegral_sub_comp_add_rpow_le_of_closedBall_subset (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (he : 0 ≤ n + s * p.toReal) {Ω A : Set E} {g : E → G}
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) {h c : E} {r R : ℝ} (hr : 0 < r)
    (hAΩ : A ⊆ Ω) (hAh : ∀ x ∈ A, x + h ∈ Ω) (hR₁ : ∀ ζ ∈ closedBall c r, ‖ζ‖ ≤ R)
    (hR₂ : ∀ ζ ∈ closedBall c r, ‖h - ζ‖ ≤ R) (hball : ∀ x ∈ A, ∀ ζ ∈ closedBall c r, x + ζ ∈ Ω) :
    ∫⁻ x in A, ‖g (x + h) - g x‖ₑ ^ p.toReal ∂μ ≤
      2 ^ p.toReal * ENNReal.ofReal R ^ (n + s * p.toReal) * (μ (closedBall c r))⁻¹ *
        fracDiffENorm μ Ω p s g ^ p.toReal :=
  lintegral_sub_comp_add_rpow_le_of_subset hp1 hp he hg hAΩ hAh (measure_closedBall_pos μ c hr).ne'
    measure_closedBall_lt_top.ne hR₁ hR₂ hball

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The constant of the ball-averaging estimate on a ball of radius `t`:
`(a t)^{k + σ} (t^k m)⁻¹ = a^{k + σ} m⁻¹ t^σ` for `a ≥ 0`, `t > 0` and `k + σ ≥ 0`. -/
private theorem ofReal_mul_rpow_mul_inv {a t σ : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (k : ℕ)
    (he : 0 ≤ k + σ) (m : ℝ≥0∞) :
    ENNReal.ofReal (a * t) ^ ((k : ℝ) + σ) * (ENNReal.ofReal (t ^ k) * m)⁻¹ =
      ENNReal.ofReal a ^ ((k : ℝ) + σ) * m⁻¹ * ENNReal.ofReal t ^ σ := by
  have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
  have htk : ENNReal.ofReal (t ^ k) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos ht k)).ne'
  rw [ENNReal.ofReal_mul ha, ENNReal.mul_rpow_of_nonneg _ _ he,
    ENNReal.rpow_add _ _ ht0 ENNReal.ofReal_ne_top, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow ht.le, ENNReal.mul_inv (Or.inl htk) (Or.inl ENNReal.ofReal_ne_top)]
  calc ENNReal.ofReal a ^ ((k : ℝ) + σ) * (ENNReal.ofReal (t ^ k) * ENNReal.ofReal t ^ σ) *
        ((ENNReal.ofReal (t ^ k))⁻¹ * m⁻¹)
      = ENNReal.ofReal a ^ ((k : ℝ) + σ) * m⁻¹ * ENNReal.ofReal t ^ σ *
          (ENNReal.ofReal (t ^ k) * (ENNReal.ofReal (t ^ k))⁻¹) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel htk ENNReal.ofReal_ne_top, mul_one]

/-- **Translation estimate with Hölder gain (midpoint ball).** If the balls
`x + closedBall (h/2) (‖h‖/2)` lie in `Ω` for `x ∈ A`, `A ⊆ Ω`, `A + h ⊆ Ω`, then
`∫_A ‖g(x + h) - g(x)‖ᵖ ≤ 2^{p+n} μ(B(0,1))⁻¹ ‖h‖^{sp} [g]_{W^{s,p}(Ω)}ᵖ`
(`1 ≤ p < ∞`, `n + sp ≥ 0`). -/
theorem lintegral_sub_comp_add_rpow_le_of_midpoint_ball_subset (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (he : 0 ≤ n + s * p.toReal) {Ω A : Set E} {g : E → G}
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) {h : E} (hAΩ : A ⊆ Ω)
    (hAh : ∀ x ∈ A, x + h ∈ Ω)
    (hball : ∀ x ∈ A, ∀ ζ ∈ closedBall ((2 : ℝ)⁻¹ • h) (‖h‖ / 2), x + ζ ∈ Ω) :
    ∫⁻ x in A, ‖g (x + h) - g x‖ₑ ^ p.toReal ∂μ ≤
      2 ^ (p.toReal + n) * (μ (ball 0 1))⁻¹ * ‖h‖ₑ ^ (s * p.toReal) *
        fracDiffENorm μ Ω p s g ^ p.toReal := by
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  rcases eq_or_ne h 0 with rfl | hh
  · simp [ENNReal.zero_rpow_of_pos hq0]
  have ht : 0 < ‖h‖ := norm_pos_iff.2 hh
  have hhalf : ‖(2 : ℝ)⁻¹ • h‖ = ‖h‖ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
  have hhalf' : h - (2 : ℝ)⁻¹ • h = (2 : ℝ)⁻¹ • h := by
    rw [sub_eq_iff_eq_add, ← add_smul]; norm_num
  have hmain := lintegral_sub_comp_add_rpow_le_of_closedBall_subset (μ := μ) hp1 hp he hg
    (half_pos ht) hAΩ hAh (R := ‖h‖)
    (fun ζ hζ ↦ by
      rw [mem_closedBall, dist_eq_norm] at hζ
      calc ‖ζ‖ = ‖(ζ - (2 : ℝ)⁻¹ • h) + (2 : ℝ)⁻¹ • h‖ := by rw [sub_add_cancel]
        _ ≤ ‖h‖ / 2 + ‖h‖ / 2 := (norm_add_le _ _).trans (add_le_add hζ hhalf.le)
        _ = ‖h‖ := by ring)
    (fun ζ hζ ↦ by
      rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub] at hζ
      calc ‖h - ζ‖ = ‖(h - (2 : ℝ)⁻¹ • h) + ((2 : ℝ)⁻¹ • h - ζ)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ ‖h‖ / 2 + ‖h‖ / 2 :=
            (norm_add_le _ _).trans (add_le_add (by rw [hhalf', hhalf]) hζ)
        _ = ‖h‖ := by ring) hball
  refine hmain.trans_eq ?_
  have e1 : ENNReal.ofReal ‖h‖ = ENNReal.ofReal (2 * (‖h‖ / 2)) := by ring_nf
  have e2 : ENNReal.ofReal (‖h‖ / 2) ^ (s * p.toReal) =
      ‖h‖ₑ ^ (s * p.toReal) * 2 ^ (-(s * p.toReal)) := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
      ENNReal.mul_rpow_of_ne_zero (by simpa using hh)
        (ENNReal.ofReal_pos.2 (by norm_num)).ne', ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat, ENNReal.inv_rpow, ← ENNReal.rpow_neg]
  have h2 : (2 : ℝ≥0∞) ^ (p.toReal + n) = 2 ^ p.toReal * 2 ^ (n + s * p.toReal) *
      (2 : ℝ≥0∞) ^ (-(s * p.toReal)) := by
    rw [mul_assoc, ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
      ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
    congr 1
    ring
  rw [Measure.addHaar_closedBall μ _ (half_pos ht).le, e1, mul_assoc (2 ^ p.toReal),
    ofReal_mul_rpow_mul_inv zero_le_two (half_pos ht) _ he, e2, ENNReal.ofReal_ofNat, h2]
  ring

end BallAveraging

/-! ### The abstract translation estimate with ball room -/

section BallTranslation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {G : Type*} [NormedAddCommGroup G]

omit [NormedSpace ℝ E] in
/-- A translation estimate with ball room persists for a larger size `M'`. -/
theorem HasBallTranslationEstimate.mono {μ : Measure E} {U : Set E} {g : E → G} {p : ℝ≥0∞}
    {θ L : ℝ} {M M' : ℝ≥0∞} (hg : HasBallTranslationEstimate μ U g p θ L M) (hM : M ≤ M') :
    HasBallTranslationEstimate μ U g p θ L M' := fun B h c r hB hr hBU hBh hball hc hh ↦
  (hg B h c r hB hr hBU hBh hball hc hh).trans (by gcongr)

variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedSpace ℝ G] {p : ℝ≥0∞} {θ L : ℝ}

local notation "n" => (Module.finrank ℝ E : ℝ)

/-- **The Gagliardo seminorm gives a translation estimate with ball room**: for `1 ≤ p < ∞`,
`n + θp ≥ 0` and `g` a.e. strongly measurable on `U`,
`HasBallTranslationEstimate μ U g p θ L (C [g]_{W^{θ,p}(U)})` with
`Cᵖ = 2ᵖ (2L + 1)^{n+θp} μ(B(0,1))⁻¹`. -/
theorem hasBallTranslationEstimate_fracDiffENorm (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (he : 0 ≤ n + θ * p.toReal) {U : Set E} {g : E → G}
    (hg : AEStronglyMeasurable g (μ.restrict U)) :
    HasBallTranslationEstimate μ U g p θ L
      ((2 ^ p.toReal * ENNReal.ofReal (2 * L + 1) ^ (n + θ * p.toReal) * (μ (ball 0 1))⁻¹) ^
        p.toReal⁻¹ * fracDiffENorm μ U p θ g) := by
  intro B h c r _ hr hBU hBh hball hc hh
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_left ((norm_nonneg c).trans hc) hr
  have hζ : ∀ ζ ∈ closedBall c r, ‖ζ‖ ≤ (L + 1) * r := fun ζ hζ ↦ by
    rw [mem_closedBall, dist_eq_norm] at hζ
    calc ‖ζ‖ = ‖(ζ - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ r + L * r := (norm_add_le _ _).trans (add_le_add hζ hc)
      _ = (L + 1) * r := by ring
  have hmain := lintegral_sub_comp_add_rpow_le_of_closedBall_subset (μ := μ) hp1 hp he hg hr hBU
    hBh (R := (2 * L + 1) * r)
    (fun ζ hζ' ↦ (hζ ζ hζ').trans (by nlinarith))
    (fun ζ hζ' ↦ (norm_sub_le _ _).trans (by nlinarith [hζ ζ hζ'])) hball
  refine hmain.trans_eq ?_
  rw [Measure.addHaar_closedBall μ _ hr.le, mul_assoc (2 ^ p.toReal),
    ofReal_mul_rpow_mul_inv (by linarith) hr _ he, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
    ← ENNReal.rpow_mul, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos hr]
  ring

/-! ### Lyapunov interpolation of translation differences -/

omit [NormedSpace ℝ G] in
/-- **Lyapunov interpolation of translation differences.** Let `g` be a.e. strongly measurable on
`Ω`, `A ⊆ Ω` with `A + h ⊆ Ω`, `p ≠ 0`, `1 ≤ q₂`, `0 ≤ l ≤ 1` and `1/q = (1-l)/p + l/q₂`
(`1/∞ = 0`). Then
`‖g(· + h) - g‖_{L^q(A)} ≤ ‖g(· + h) - g‖_{Lᵖ(A)}^{1-l} (2 ‖g‖_{L^{q₂}(Ω)})^l`. -/
theorem eLpNorm_sub_comp_add_le_interp {Ω A : Set E} {g : E → G}
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) (hAΩ : A ⊆ Ω) {h : E}
    (hAh : ∀ x ∈ A, x + h ∈ Ω) {q q₂ : ℝ≥0∞} (hp0 : p ≠ 0) (hq₂ : 1 ≤ q₂) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) (hrel : q⁻¹ = ENNReal.ofReal (1 - l) * p⁻¹ + ENNReal.ofReal l * q₂⁻¹) :
    eLpNorm (fun x ↦ g (x + h) - g x) q (μ.restrict A) ≤
      eLpNorm (fun x ↦ g (x + h) - g x) p (μ.restrict A) ^ (1 - l) *
        (2 * eLpNorm g q₂ (μ.restrict Ω)) ^ l := by
  set g₀ := hg.mk g
  have hm := hg.stronglyMeasurable_mk
  have hgA : AEStronglyMeasurable g (μ.restrict A) :=
    (hg.mono_measure (Measure.restrict_mono hAΩ le_rfl))
  have hghA : AEStronglyMeasurable (fun x ↦ g (x + h)) (μ.restrict A) :=
    ⟨fun x ↦ g₀ (x + h), hm.comp_measurable (measurable_add_const h),
      ae_eq_comp_add_right_restrict hg.ae_eq_mk hAh⟩
  have hI := Inequalities.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (hghA.sub hgA) hp0
    (zero_lt_one.trans_le hq₂).ne' (sub_nonneg.2 hl1) (sub_le_self _ hl0)
    (by rwa [sub_sub_cancel])
  rw [sub_sub_cancel] at hI
  refine hI.trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow ?_ hl0) zero_le)
  calc eLpNorm (fun x ↦ g (x + h) - g x) q₂ (μ.restrict A)
      ≤ eLpNorm (fun x ↦ g (x + h)) q₂ (μ.restrict A) + eLpNorm g q₂ (μ.restrict A) :=
        eLpNorm_sub_le hq₂
    _ ≤ eLpNorm g q₂ (μ.restrict Ω) + eLpNorm g q₂ (μ.restrict Ω) :=
        add_le_add (eLpNorm_comp_add_right_restrict_le g hAh q₂)
          (eLpNorm_mono_measure _ (Measure.restrict_mono hAΩ le_rfl))
    _ = 2 * eLpNorm g q₂ (μ.restrict Ω) := (two_mul _).symm

omit [NormedSpace ℝ G] in
/-- **Lyapunov interpolation of the translation estimate with ball room**: from a translation
estimate of order `θ` at exponent `p` and size `M`, and `‖g‖_{L^{q₂}(U)} ≤ N`, the translation
estimate of order `θ(1-l)` at exponent `q`, `1/q = (1-l)/p + l/q₂`, with size
`M^{1-l} (2N)^l` (`0 < p, q < ∞`, `1 ≤ q₂ ≤ ∞`, `0 ≤ l ≤ 1`). -/
theorem HasBallTranslationEstimate.interp {U : Set E} {g : E → G} {M N : ℝ≥0∞}
    (hG : HasBallTranslationEstimate μ U g p θ L M) (hg : AEStronglyMeasurable g (μ.restrict U))
    {q q₂ : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) (hq0 : q ≠ 0) (hq : q ≠ ⊤) (hq₂ : 1 ≤ q₂)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hrel : q⁻¹ = ENNReal.ofReal (1 - l) * p⁻¹ + ENNReal.ofReal l * q₂⁻¹)
    (hN : eLpNorm g q₂ (μ.restrict U) ≤ N) :
    HasBallTranslationEstimate μ U g q (θ * (1 - l)) L (M ^ (1 - l) * (2 * N) ^ l) := by
  intro B h c r hB hr hBU hBh hball hc hh
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hl1' : 0 ≤ 1 - l := sub_nonneg.2 hl1
  have hgB : AEStronglyMeasurable g (μ.restrict B) :=
    hg.mono_measure (Measure.restrict_mono hBU le_rfl)
  have hghB : AEStronglyMeasurable (fun x ↦ g (x + h)) (μ.restrict B) :=
    ⟨fun x ↦ hg.mk g (x + h), hg.stronglyMeasurable_mk.comp_measurable (measurable_add_const h),
      ae_eq_comp_add_right_restrict hg.ae_eq_mk hBh⟩
  have hm : AEStronglyMeasurable (fun x ↦ g (x + h) - g x) (μ.restrict B) := hghB.sub hgB
  have h₁ : eLpNorm (fun x ↦ g (x + h) - g x) p (μ.restrict B) ≤
      ENNReal.ofReal (r ^ θ) * M := by
    have h₀ := hG B h c r hB hr hBU hBh hball hc hh
    rw [← eLpNorm_rpow_toReal_eq_lintegral hp0 hp (by fun_prop)] at h₀
    rwa [← ENNReal.rpow_le_rpow_iff hp', ENNReal.mul_rpow_of_nonneg _ _ hp'.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hr.le θ) hp'.le, ← Real.rpow_mul hr.le]
  have hmain : eLpNorm (fun x ↦ g (x + h) - g x) q (μ.restrict B) ≤
      ENNReal.ofReal (r ^ (θ * (1 - l))) * (M ^ (1 - l) * (2 * N) ^ l) := by
    refine (eLpNorm_sub_comp_add_le_interp hg hBU hBh hp0 hq₂ hl0 hl1 hrel).trans ?_
    calc eLpNorm (fun x ↦ g (x + h) - g x) p (μ.restrict B) ^ (1 - l) *
          (2 * eLpNorm g q₂ (μ.restrict U)) ^ l
        ≤ (ENNReal.ofReal (r ^ θ) * M) ^ (1 - l) * (2 * N) ^ l := by gcongr
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hl1',
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hr.le θ) hl1',
            ← Real.rpow_mul hr.le, mul_assoc]
  have h₃ := ENNReal.rpow_le_rpow hmain hq'.le
  rwa [eLpNorm_rpow_toReal_eq_lintegral hq0 hq (by fun_prop),
    ENNReal.mul_rpow_of_nonneg _ _ hq'.le,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hr.le _) hq'.le, ← Real.rpow_mul hr.le]
    at h₃

end BallTranslation

/-! ### Changing the function on a null set -/

/-- A translation estimate with ball room only depends on the values of `g` a.e. on `U`. -/
theorem HasBallTranslationEstimate.congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {G : Type*} [NormedAddCommGroup G] {p : ℝ≥0∞} {τ : ℝ} {U : Set E}
    {g g' : E → G} {L : ℝ} {M : ℝ≥0∞}
    (hT : HasBallTranslationEstimate μ U g p τ L M) (hgg' : g =ᵐ[μ.restrict U] g') :
    HasBallTranslationEstimate μ U g' p τ L M := fun B k c r hB hr hBU hBk hball hc hk ↦ by
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hT B k c r hB hr hBU hBk hball hc hk)
  filter_upwards [ae_eq_comp_add_right_restrict hgg'.symm hBk,
    ae_restrict_of_ae_restrict_of_subset hBU hgg'.symm] with z h₁ h₂
  rw [h₁, h₂]

/-! ### The `W^{1,p}` translation estimate with Hölder gain -/

section Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : TopologicalSpace.Opens E} {p : ℝ≥0∞} {f : E → F}

/-- **The `W^{1,p}` translation estimate with Hölder gain** (Lyapunov interpolation with an
`L^{q₂}` bound): let `f ∈ W^{1,p}(Ω; F)`, `1 ≤ p < ∞`, `1 ≤ q₂`, `0 ≤ l ≤ 1`,
`1/q = (1-l)/p + l/q₂`, and let the segment `[x, x + h]` lie in `Ω` for every `x ∈ A`. Then
`‖f(· + h) - f‖_{L^q(A)} ≤ (‖h‖ ‖Df‖_{Lᵖ(Ω)})^{1-l} (2 ‖f‖_{L^{q₂}(Ω)})^l`. -/
theorem MemWkp.eLpNorm_sub_comp_add_le_interp (hf : MemWkp μ Ω p 1 f) (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) {A : Set E} {h : E} (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω)
    {q q₂ : ℝ≥0∞} (hq₂ : 1 ≤ q₂) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hrel : q⁻¹ = ENNReal.ofReal (1 - l) * p⁻¹ + ENNReal.ofReal l * q₂⁻¹) :
    eLpNorm (fun x ↦ f (x + h) - f x) q (μ.restrict A) ≤
      (‖h‖ₑ * eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω)) ^ (1 - l) *
        (2 * eLpNorm f q₂ (μ.restrict Ω)) ^ l := by
  have hAΩ : A ⊆ Ω := fun x hx ↦ by simpa using hA x hx 0 ⟨le_rfl, zero_le_one⟩
  have hAh : ∀ x ∈ A, x + h ∈ Ω := fun x hx ↦ by simpa using hA x hx 1 ⟨zero_le_one, le_rfl⟩
  refine (PDEResLib.eLpNorm_sub_comp_add_le_interp hf.aestronglyMeasurable hAΩ hAh
    (zero_lt_one.trans_le hp1).ne' hq₂ hl0 hl1 hrel).trans ?_
  gcongr
  exact hf.eLpNorm_sub_comp_add_le hp1 hp hA

end Sobolev


end PDEResLib
