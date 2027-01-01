import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.TranslationEstimate
import PDEResLib.Toolkit.MeasureTheory.Lp.ENNRealEstimates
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

* **Kernel bound away from the diagonal** `PDEResLib.div_enorm_sub_rpow_le`; the bound near the
  diagonal is in `Sobolev/Fractional/Seminorm.lean`.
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
/-- **Kernel bound away from the diagonal**: if `0 < r ≤ ‖x - y‖` and `e ≥ 0`, then
`a / ‖x - y‖^e ≤ r^{-e} a`. -/
theorem div_enorm_sub_rpow_le (a : ℝ≥0∞) {e r : ℝ} (he : 0 ≤ e) (hr : 0 < r) {x y : E}
    (hxy : r ≤ ‖x - y‖) : a / ‖x - y‖ₑ ^ e ≤ ENNReal.ofReal (r ^ (-e)) * a := by
  rw [div_eq_mul_inv, mul_comm, ← ENNReal.rpow_neg, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_pos (hr.trans_le hxy)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_nonpos hr hxy (neg_nonpos.2 he))) a

end Pointwise

/-! ### The ball-averaging translation estimate -/

section BallAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞} {s : ℝ}

local notation "n" => (Module.finrank ℝ E : ℝ)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ G] [μ.IsAddHaarMeasure] in
/-- Translation differences are measurable: if `g` is a.e. strongly measurable on `Ω`, `A ⊆ Ω` and
`A + h ⊆ Ω`, then `g(· + h) - g` is a.e. strongly measurable on `A`. Neither `A` nor `Ω` need be
measurable. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.sub_comp_add_restrict [SFinite μ]
    [μ.IsAddLeftInvariant]
    {Ω A : Set E} {g : E → G} (hg : AEStronglyMeasurable g (μ.restrict Ω)) (hAΩ : A ⊆ Ω) {h : E}
    (hAh : ∀ x ∈ A, x + h ∈ Ω) :
    AEStronglyMeasurable (fun x ↦ g (x + h) - g x) (μ.restrict A) :=
  (show AEStronglyMeasurable (fun x ↦ g (x + h)) (μ.restrict A) from
    ⟨fun x ↦ hg.mk g (x + h), hg.stronglyMeasurable_mk.comp_measurable (measurable_add_const h),
      ae_eq_comp_add_right_restrict hg.ae_eq_mk hAh⟩).sub
    (hg.mono_measure (Measure.restrict_mono hAΩ le_rfl))

omit [μ.IsAddHaarMeasure] in
/-- **Ball-averaging translation estimate.** Let `1 ≤ p < ∞`, `n + sp ≥ 0`, `g` a.e. strongly
measurable on `Ω`, `A ⊆ Ω` with `A + h ⊆ Ω`, and `B` a set of positive finite measure with
`A + B ⊆ Ω` such that every `ζ ∈ B` satisfies `‖ζ‖ ≤ R` and `‖h - ζ‖ ≤ R`. Then
`∫_A ‖g(x + h) - g(x)‖ᵖ ≤ 2ᵖ R^{n+sp} μ(B)⁻¹ [g]_{W^{s,p}(Ω)}ᵖ`.
Neither `A`, `B` nor `Ω` need be measurable. -/
theorem lintegral_sub_comp_add_rpow_le_of_subset [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (he : 0 ≤ n + s * p.toReal) {Ω A B : Set E} {g : E → G}
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) {h : E} (hAΩ : A ⊆ Ω)
    (hAh : ∀ x ∈ A, x + h ∈ Ω) (hB0 : μ B ≠ 0) (hBt : μ B ≠ ⊤) {R : ℝ}
    (hR₁ : ∀ ζ ∈ B, ‖ζ‖ ≤ R) (hR₂ : ∀ ζ ∈ B, ‖h - ζ‖ ≤ R) (hball : ∀ x ∈ A, ∀ ζ ∈ B, x + ζ ∈ Ω) :
    ∫⁻ x in A, ‖g (x + h) - g x‖ₑ ^ p.toReal ∂μ ≤
      2 ^ p.toReal * ENNReal.ofReal R ^ (n + s * p.toReal) * (μ B)⁻¹ *
        fracDiffENorm μ Ω p s g ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set e := n + s * p.toReal
  have hm : AEStronglyMeasurable (fun z : E × E ↦ g z.1 - g z.2)
      ((μ.prod μ).restrict (Ω ×ˢ Ω)) := by
    rw [← Measure.prod_restrict]; exact hg.comp_fst.sub hg.comp_snd
  have key (φ : E × E ≃ᵐ E × E) (hφ : MeasurePreserving φ (μ.prod μ) (μ.prod μ))
      (hS : A ×ˢ B ⊆ φ ⁻¹' (Ω ×ˢ Ω)) (hR : ∀ z ∈ A ×ˢ B, ‖(φ z).1 - (φ z).2‖ ≤ R) :
      eLpNorm (fun z ↦ g (φ z).1 - g (φ z).2) p ((μ.restrict A).prod (μ.restrict B)) ≤
        ENNReal.ofReal R ^ (e / p.toReal) * fracDiffENorm μ Ω p s g := by
    have hm' : AEStronglyMeasurable (fun z ↦ g (φ z).1 - g (φ z).2)
        ((μ.prod μ).restrict (A ×ˢ B)) := (hm.comp_measurePreserving
      (hφ.restrict_preimage_emb φ.measurableEmbedding _)).mono_measure
      (Measure.restrict_mono hS le_rfl)
    rw [Measure.prod_restrict, eLpNorm_le_iff_lintegral_rpow_le hm' hp0 hp,
      ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hq0.ne',
      fracDiffENorm_rpow_eq_lintegral_prod hp0 hp (hg.fracDiffQuot p s), Measure.prod_restrict,
      ← hφ.setLIntegral_comp_preimage_emb φ.measurableEmbedding
        (fun z ↦ ‖g z.1 - g z.2‖ₑ ^ p.toReal / ‖z.1 - z.2‖ₑ ^ e),
      ← lintegral_const_mul' _ _ (by finiteness)]
    refine (lintegral_mono_ae ?_).trans (lintegral_mono_set hS)
    have hR' : ∀ᵐ z ∂(μ.prod μ).restrict (A ×ˢ B), ‖(φ z).1 - (φ z).2‖ ≤ R :=
      (ae_restrict_iff (measurableSet_le (by fun_prop) measurable_const)).2 (.of_forall hR)
    exact hR'.mono fun z hz ↦ enorm_sub_rpow_le_mul_div_of_norm_le g hq0 he hz
  have h₁ := key ((MeasurableEquiv.shearAddRight E).trans
    ((MeasurableEquiv.addRight h).prodCongr (.refl E)))
    (((measurePreserving_add_right μ h).prod (.id μ)).comp (measurePreserving_prod_add μ μ))
    (fun z hz ↦ ⟨hAh _ hz.1, hball _ hz.1 _ hz.2⟩)
    fun z hz ↦ (congrArg _ (add_sub_add_left_eq_sub h z.2 z.1)).trans_le (hR₂ _ hz.2)
  have h₂ := key ((MeasurableEquiv.shearAddRight E).trans .prodComm)
    (Measure.measurePreserving_swap.comp (measurePreserving_prod_add μ μ))
    (fun z hz ↦ ⟨hball _ hz.1 _ hz.2, hAΩ hz.1⟩)
    fun z hz ↦ (congrArg _ (add_sub_cancel_left z.1 z.2)).trans_le (hR₁ _ hz.2)
  have hgA := hg.sub_comp_add_restrict hAΩ hAh
  have h₃ := ENNReal.rpow_le_rpow ((eLpNorm_sub_le_eLpNorm_sub_add_eLpNorm_sub hp1
    (fun z : E × E ↦ g (z.1 + h)) (fun z ↦ g (z.1 + z.2)) fun z ↦ g z.1).trans
      ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)) hq0.le
  rw [eLpNorm_rpow_toReal_eq_lintegral hp0 hp hgA.comp_fst,
    lintegral_prod _ (hgA.comp_fst.eNorm.pow_const _)] at h₃
  simp only [lintegral_const, Measure.restrict_apply_univ] at h₃
  rw [lintegral_mul_const' _ _ hBt, ← ENNReal.le_div_iff_mul_le (.inl hB0) (.inl hBt)] at h₃
  refine h₃.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
    ← ENNReal.rpow_mul, div_mul_cancel₀ _ hq0.ne', div_eq_mul_inv]
  ring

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
  have hnorm (ζ : E) (hζ : ζ ∈ closedBall ((2 : ℝ)⁻¹ • h) (‖h‖ / 2)) : ‖ζ‖ ≤ ‖h‖ := by
    linarith [norm_le_of_mem_closedBall hζ]
  have hmain := lintegral_sub_comp_add_rpow_le_of_closedBall_subset (μ := μ) hp1 hp he hg
    (half_pos ht) hAΩ hAh (R := ‖h‖)
    hnorm (fun ζ hζ ↦ hnorm _ (by
      rwa [mem_closedBall_iff_norm, show h - ζ - (2 : ℝ)⁻¹ • h = (2 : ℝ)⁻¹ • h - ζ by module,
        ← mem_closedBall_iff_norm'])) hball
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
    simp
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

/-- The Gagliardo seminorm gives a translation estimate with ball room, with a factor `K < ∞`
independent of `U` and `g`. -/
theorem exists_hasBallTranslationEstimate_fracDiffENorm (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (he : 0 ≤ n + θ * p.toReal) (L : ℝ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (U : Set E) (g : E → G), AEStronglyMeasurable g (μ.restrict U) →
      HasBallTranslationEstimate μ U g p θ L (K * fracDiffENorm μ U p θ g) :=
  ⟨_, ENNReal.rpow_ne_top_of_nonneg (by positivity) (by
    have := (measure_ball_pos μ (0 : E) one_pos).ne'
    finiteness), fun _ _ hg ↦ hasBallTranslationEstimate_fracDiffENorm hp1 hp he hg⟩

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
  have hI := Inequalities.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow
    (hg.sub_comp_add_restrict hAΩ hAh) hp0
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
/-- The translation estimate with ball room as a bound of `Lᵖ` norms: if `B + h ⊆ U` and
`B + closedBall c r ⊆ U` with `‖c‖, ‖h‖ ≤ L r`, then `‖g(· + h) - g‖_{Lᵖ(B)} ≤ r^θ M`. -/
theorem HasBallTranslationEstimate.eLpNorm_sub_comp_add_le {U : Set E} {g : E → G} {M : ℝ≥0∞}
    (hG : HasBallTranslationEstimate μ U g p θ L M) (hg : AEStronglyMeasurable g (μ.restrict U))
    (hp0 : p ≠ 0) (hp : p ≠ ⊤) {B : Set E} {h c : E} {r : ℝ} (hB : MeasurableSet B) (hr : 0 < r)
    (hBU : B ⊆ U) (hBh : ∀ x ∈ B, x + h ∈ U) (hball : ∀ x ∈ B, ∀ b ∈ closedBall c r, x + b ∈ U)
    (hc : ‖c‖ ≤ L * r) (hh : ‖h‖ ≤ L * r) :
    eLpNorm (fun x ↦ g (x + h) - g x) p (μ.restrict B) ≤ ENNReal.ofReal (r ^ θ) * M := by
  rw [eLpNorm_le_iff_lintegral_rpow_le (hg.sub_comp_add_restrict hBU hBh) hp0 hp,
    ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, ENNReal.ofReal_rpow_of_nonneg
      (Real.rpow_nonneg hr.le θ) ENNReal.toReal_nonneg, ← Real.rpow_mul hr.le]
  exact hG B h c r hB hr hBU hBh hball hc hh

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
  have hl1' : 0 ≤ 1 - l := sub_nonneg.2 hl1
  have h₁ := hG.eLpNorm_sub_comp_add_le hg hp0 hp hB hr hBU hBh hball hc hh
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
  rwa [eLpNorm_le_iff_lintegral_rpow_le (hg.sub_comp_add_restrict hBU hBh) hq0 hq,
    ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, ENNReal.ofReal_rpow_of_nonneg
      (Real.rpow_nonneg hr.le _) ENNReal.toReal_nonneg, ← Real.rpow_mul hr.le] at hmain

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
