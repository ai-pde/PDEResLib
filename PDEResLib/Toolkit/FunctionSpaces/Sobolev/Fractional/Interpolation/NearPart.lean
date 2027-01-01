import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Interpolation.TranslationEstimate
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Interpolation.Basic

/-!
# Gagliardo seminorms from near-diagonal estimates

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `n = dim E`,
`G` a real normed space, `Ω ⊆ E` a set of finite measure and `1 ≤ p < ∞`. The Gagliardo seminorm
`[g]_{W^{σ,p}(Ω)} = PDEResLib.fracDiffENorm μ Ω p σ g` splits into a far part
`‖x - y‖ ≥ δ`, bounded by `‖g‖_{Lᵖ(Ω)}`, and a near part, cut into dyadic annuli. A bound on the
near-diagonal integrals of order `α > σ` makes the dyadic series converge. On domains, the
near-diagonal bound comes from a translation estimate along a *shift cover*: every pair `(x, y)`
of close points is joined by the polygonal path `x → x + v → y + v → y` inside the domain.

## Main results

* **Near-part theorem** `PDEResLib.exists_fracDiffENorm_rpow_le_of_near_bound`: if
  `∫∫_{x, y ∈ Ω, ‖x - y‖ ≤ ρ} ‖g x - g y‖ᵖ ≤ C μ(B_ρ) ρ^{αp} M` for all `0 < ρ < r₀`, then
  `[g]_{W^{σ,p}(Ω)}ᵖ ≤ K₁ ‖g‖_{Lᵖ(Ω)}ᵖ + K₂ M` for `0 ≤ σ < α`, with `K₁, K₂ < ∞` depending
  only on `μ, Ω, r₀, σ, α, p, C`.
* **Shift-cover near part** `PDEResLib.lintegral_enorm_sub_rpow_le_of_shift_cover`: if `U` is
  open and covered by measurable sets `R i` with shift vectors `v i` (`‖v i‖ ≤ Λ i ρ`) such that
  for `x ∈ U ∩ R i`, `y ∈ U`, `‖x - y‖ ≤ ρ` the three segments of `x → x + v i → y + v i → y` lie
  in `U`, and `g` satisfies the abstract segment translation estimate
  `∫_A ‖g(x + h) - g(x)‖ᵖ ≤ ‖h‖^{αp} M` (whenever `[x, x + h] ⊆ U` for `x ∈ A`), then the
  near-diagonal integral at scale `ρ` is at most `C μ(B_ρ) ρ^{αp} M`.
* Its two steps: `PDEResLib.lintegral_enorm_sub_rpow_le_of_segment` (pairs joined by a segment in
  `U`) and `PDEResLib.lintegral_enorm_sub_rpow_le_of_shift` (one piece with a single shift).
* **Combination** `PDEResLib.exists_fracDiffENorm_rpow_le_of_shift_cover`: a shift cover at all
  scales `ρ < r₀` and the segment translation estimate give `[g]ᵖ ≤ K₁ ‖g‖ᵖ + K₂ M`.

## Implementation notes

The near-part theorem needs no geometry; the shift cover is the abstract geometric input
(bounded Lipschitz domains have one; convex sets have the trivial one with `v = 0`, see
`Sobolev/Fractional/Embeddings/ConvexEmbedding.lean`). All bounds are in `ℝ≥0∞` and use lower
integrals; `g` is only assumed a.e. strongly measurable on the domain.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞}

local notation "n" => (Module.finrank ℝ E : ℝ)

/-! ### The near-part theorem -/

/-- The coefficient of the `k`-th dyadic annulus:
`(δ 2^{-k-1})^{-(N+σq)} (δ 2^{-k})^N (δ 2^{-k})^{αq} = 2^{N+σq} δ^{(α-σ)q} (2^{-(α-σ)q})^k`. -/
private theorem dyadic_coeff_eq {δ σ α q : ℝ} (hδ : 0 < δ) (N k : ℕ) :
    (δ * 2⁻¹ ^ (k + 1)) ^ (-((N : ℝ) + σ * q)) * (δ * 2⁻¹ ^ k) ^ N * (δ * 2⁻¹ ^ k) ^ (α * q) =
      2 ^ ((N : ℝ) + σ * q) * δ ^ ((α - σ) * q) * ((2 : ℝ)⁻¹ ^ ((α - σ) * q)) ^ k := by
  set ρ : ℝ := δ * 2⁻¹ ^ k with hρ
  have hρ0 : 0 < ρ := by positivity
  have e1 : δ * (2 : ℝ)⁻¹ ^ (k + 1) = ρ * 2⁻¹ := by rw [hρ, pow_succ, mul_assoc]
  have h2 : ((2 : ℝ)⁻¹) ^ (-((N : ℝ) + σ * q)) = 2 ^ ((N : ℝ) + σ * q) := by
    rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  have e2 : ρ ^ (-((N : ℝ) + σ * q)) * ρ ^ (N : ℝ) * ρ ^ (α * q) = ρ ^ ((α - σ) * q) := by
    rw [← Real.rpow_add hρ0, ← Real.rpow_add hρ0]; ring_nf
  have e3 : ρ ^ ((α - σ) * q) = δ ^ ((α - σ) * q) * ((2 : ℝ)⁻¹ ^ ((α - σ) * q)) ^ k := by
    rw [hρ, Real.mul_rpow hδ.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ)]
  rw [e1, Real.mul_rpow hρ0.le (by norm_num), h2, ← Real.rpow_natCast ρ N]
  calc ρ ^ (-((N : ℝ) + σ * q)) * 2 ^ ((N : ℝ) + σ * q) * ρ ^ (N : ℝ) * ρ ^ (α * q)
      = 2 ^ ((N : ℝ) + σ * q) * (ρ ^ (-((N : ℝ) + σ * q)) * ρ ^ (N : ℝ) * ρ ^ (α * q)) := by
        ring
    _ = _ := by rw [e2, e3]; ring

/-- **Gagliardo seminorm from a near-part estimate.** Let `μ(Ω) < ∞`, `r₀ > 0`, `0 ≤ σ < α`,
`1 ≤ p < ∞` and `C < ∞`. There are finite `K₁, K₂` such that for every `g` a.e. strongly
measurable on `Ω` and every `M`, if
`∫∫_{x, y ∈ Ω, ‖x - y‖ ≤ ρ} ‖g x - g y‖ᵖ ≤ C μ(closedBall 0 ρ) ρ^{αp} M` for all `0 < ρ < r₀`,
then `[g]_{W^{σ,p}(Ω)}ᵖ ≤ K₁ ‖g‖_{Lᵖ(Ω)}ᵖ + K₂ M`. -/
theorem exists_fracDiffENorm_rpow_le_of_near_bound {Ω : Set E} (hΩ : μ Ω ≠ ⊤) {r₀ : ℝ}
    (hr₀ : 0 < r₀) {σ α : ℝ} (hσ : 0 ≤ σ) (hσα : σ < α) (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (C : ℝ≥0∞) (hC : C ≠ ⊤) :
    ∃ K₁ K₂ : ℝ≥0∞, K₁ ≠ ⊤ ∧ K₂ ≠ ⊤ ∧ ∀ g : E → G, AEStronglyMeasurable g (μ.restrict Ω) →
      ∀ M : ℝ≥0∞, (∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
        ∫⁻ z in {z : E × E | ‖z.1 - z.2‖ ≤ ρ}, ‖g z.1 - g z.2‖ₑ ^ p.toReal
            ∂((μ.restrict Ω).prod (μ.restrict Ω)) ≤
          C * (μ (closedBall 0 ρ) * ENNReal.ofReal ρ ^ (α * p.toReal) * M)) →
      fracDiffENorm μ Ω p σ g ^ p.toReal ≤
        K₁ * eLpNorm g p (μ.restrict Ω) ^ p.toReal + K₂ * M := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  set q := p.toReal with hq_def
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  set e := n + σ * q with he_def
  have he : 0 ≤ e := by positivity
  set δ : ℝ := r₀ / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  have hδr : δ < r₀ := by rw [hδ_def]; linarith
  set θ : ℝ := (2 : ℝ)⁻¹ ^ ((α - σ) * q) with hθ_def
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : ENNReal.ofReal θ < 1 := ENNReal.ofReal_lt_one.2
    (Real.rpow_lt_one (by norm_num) (by norm_num) (mul_pos (sub_pos.2 hσα) hq0))
  set c₀ : ℝ := 2 ^ e * δ ^ ((α - σ) * q) with hc₀_def
  set B₁ := μ (ball (0 : E) 1)
  refine ⟨2 ^ q * (μ Ω * ENNReal.ofReal (δ ^ (-e))),
    C * B₁ * ENNReal.ofReal c₀ * (1 - ENNReal.ofReal θ)⁻¹,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofNat_ne_top)
      (ENNReal.mul_ne_top hΩ ENNReal.ofReal_ne_top),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC measure_ball_lt_top.ne)
      ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hθ1).ne'), ?_⟩
  intro g hg M hnear
  set ν := μ.restrict Ω
  set F : E × E → ℝ≥0∞ := fun z ↦ ‖g z.1 - g z.2‖ₑ ^ q / ‖z.1 - z.2‖ₑ ^ e with hF_def
  have hcont : Continuous fun z : E × E ↦ ‖z.1 - z.2‖ := (continuous_fst.sub continuous_snd).norm
  -- the pieces
  set Far : Set (E × E) := {z | δ ≤ ‖z.1 - z.2‖}
  set Diag : Set (E × E) := {z | ‖z.1 - z.2‖ = 0}
  set A : ℕ → Set (E × E) := fun k ↦
    {z | δ * 2⁻¹ ^ (k + 1) ≤ ‖z.1 - z.2‖ ∧ ‖z.1 - z.2‖ ≤ δ * 2⁻¹ ^ k}
  have hFarm : MeasurableSet Far := (isClosed_le continuous_const hcont).measurableSet
  have hDiagm : MeasurableSet Diag := (isClosed_eq hcont continuous_const).measurableSet
  have hAm : ∀ k, MeasurableSet (A k) := fun k ↦
    ((isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)).measurableSet
  have hcover : (univ : Set (E × E)) ⊆ Far ∪ (⋃ k, A k) ∪ Diag := by
    intro z _
    set t := ‖z.1 - z.2‖
    by_cases h1 : δ ≤ t
    · exact Or.inl (Or.inl h1)
    by_cases h2 : t = 0
    · exact Or.inr h2
    have ht : 0 < t := (norm_nonneg _).lt_of_ne (Ne.symm h2)
    have hx : 1 ≤ δ / t := by rw [le_div_iff₀ ht]; linarith
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
    refine Or.inl (Or.inr (mem_iUnion.2 ⟨k, ?_, ?_⟩))
    · rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ ht] at hk2
      linarith
    · rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ ht] at hk1
      linarith
  -- the diagonal contributes nothing
  have hDiag : ∫⁻ z in Diag, F z ∂(ν.prod ν) = 0 := by
    refine le_antisymm ((setLIntegral_mono' hDiagm fun z hz ↦ ?_).trans_eq lintegral_zero) zero_le
    have h12 : z.1 = z.2 := sub_eq_zero.1 (norm_eq_zero.1 hz)
    simp [hF_def, h12, ENNReal.zero_rpow_of_pos hq0]
  -- the far part
  have hG₁ : AEMeasurable (fun z : E × E ↦ ‖g z.1‖ₑ ^ q) (ν.prod ν) :=
    (hg.eNorm.pow_const q).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hG₂ : AEMeasurable (fun z : E × E ↦ ‖g z.2‖ₑ ^ q) (ν.prod ν) :=
    (hg.eNorm.pow_const q).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hLp : eLpNorm g p ν ^ q = ∫⁻ x, ‖g x‖ₑ ^ q ∂ν := by
    rw [eLpNorm_rpow_toReal_eq_lintegral hp0 hp hg]
  have hνu : ν univ = μ Ω := Measure.restrict_apply_univ Ω
  have hFar : ∫⁻ z in Far, F z ∂(ν.prod ν) ≤
      2 ^ q * (μ Ω * ENNReal.ofReal (δ ^ (-e))) * eLpNorm g p ν ^ q := by
    have h₁ : ∫⁻ z, ‖g z.1‖ₑ ^ q ∂(ν.prod ν) = (∫⁻ x, ‖g x‖ₑ ^ q ∂ν) * μ Ω := by
      rw [lintegral_prod _ hG₁]
      simp only [lintegral_const, hνu]
      exact lintegral_mul_const' _ _ hΩ
    have h₂ : ∫⁻ z, ‖g z.2‖ₑ ^ q ∂(ν.prod ν) = (∫⁻ x, ‖g x‖ₑ ^ q ∂ν) * μ Ω := by
      rw [lintegral_prod _ hG₂]
      simp only [lintegral_const, hνu]
    calc ∫⁻ z in Far, F z ∂(ν.prod ν)
        ≤ ∫⁻ z in Far, ENNReal.ofReal (δ ^ (-e)) *
            (2 ^ (q - 1) * (‖g z.1‖ₑ ^ q + ‖g z.2‖ₑ ^ q)) ∂(ν.prod ν) := by
          refine setLIntegral_mono' hFarm fun z hz ↦ ?_
          refine (div_enorm_sub_rpow_le _ he hδ hz).trans ?_
          gcongr
          calc ‖g z.1 - g z.2‖ₑ ^ q ≤ (‖g z.1‖ₑ + ‖g z.2‖ₑ) ^ q := by
                gcongr; exact eNorm_sub_le
            _ ≤ _ := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq1
      _ ≤ ∫⁻ z, ENNReal.ofReal (δ ^ (-e)) *
            (2 ^ (q - 1) * (‖g z.1‖ₑ ^ q + ‖g z.2‖ₑ ^ q)) ∂(ν.prod ν) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (δ ^ (-e)) * (2 ^ (q - 1) *
            (∫⁻ z, ‖g z.1‖ₑ ^ q ∂(ν.prod ν) + ∫⁻ z, ‖g z.2‖ₑ ^ q ∂(ν.prod ν))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top),
            lintegral_add_left' hG₁]
      _ = _ := by
          have h2 : (2 : ℝ≥0∞) ^ q = 2 ^ (q - 1) * 2 := by
            conv_lhs => rw [← sub_add_cancel q 1]
            rw [ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.rpow_one]
          rw [h₁, h₂, ← two_mul, hLp, h2]
          ring
  -- the dyadic annuli
  have hA : ∀ k : ℕ, ∫⁻ z in A k, F z ∂(ν.prod ν) ≤
      ENNReal.ofReal c₀ * ENNReal.ofReal θ ^ k * (C * B₁ * M) := by
    intro k
    set ρ : ℝ := δ * 2⁻¹ ^ k with hρ
    have hρ0 : 0 < ρ := by positivity
    have hρr : ρ < r₀ := lt_of_le_of_lt (mul_le_of_le_one_right hδ.le
      (pow_le_one₀ (by norm_num) (by norm_num))) hδr
    set r : ℝ := δ * 2⁻¹ ^ (k + 1) with hr
    have hr0 : 0 < r := by positivity
    calc ∫⁻ z in A k, F z ∂(ν.prod ν)
        ≤ ∫⁻ z in A k, ENNReal.ofReal (r ^ (-e)) * ‖g z.1 - g z.2‖ₑ ^ q ∂(ν.prod ν) :=
          setLIntegral_mono' (hAm k) fun z hz ↦ div_enorm_sub_rpow_le _ he hr0 hz.1
      _ = ENNReal.ofReal (r ^ (-e)) *
            ∫⁻ z in A k, ‖g z.1 - g z.2‖ₑ ^ q ∂(ν.prod ν) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (r ^ (-e)) *
            ∫⁻ z in {z : E × E | ‖z.1 - z.2‖ ≤ ρ}, ‖g z.1 - g z.2‖ₑ ^ q ∂(ν.prod ν) := by
          gcongr
          exact fun z hz ↦ hz.2
      _ ≤ ENNReal.ofReal (r ^ (-e)) *
            (C * (μ (closedBall 0 ρ) * ENNReal.ofReal ρ ^ (α * q) * M)) := by
          gcongr
          exact hnear ρ hρ0 hρr
      _ = ENNReal.ofReal (r ^ (-e) * ρ ^ Module.finrank ℝ E * ρ ^ (α * q)) * (C * B₁ * M) := by
          rw [ENNReal.ofReal_mul (p := r ^ (-e) * ρ ^ Module.finrank ℝ E) (by positivity),
            ENNReal.ofReal_mul (p := r ^ (-e)) (by positivity), ← ENNReal.ofReal_rpow_of_pos hρ0,
            Measure.addHaar_closedBall μ _ hρ0.le]
          ring
      _ = ENNReal.ofReal c₀ * ENNReal.ofReal θ ^ k * (C * B₁ * M) := by
          rw [hr, hρ, he_def, dyadic_coeff_eq hδ, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow hθ0]
  have hsum : ∑' k, ENNReal.ofReal c₀ * ENNReal.ofReal θ ^ k * (C * B₁ * M) =
      C * B₁ * ENNReal.ofReal c₀ * (1 - ENNReal.ofReal θ)⁻¹ * M := by
    simp_rw [mul_comm (ENNReal.ofReal c₀ * _) (C * B₁ * M), ← mul_assoc]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    ring
  -- assemble
  rw [fracDiffENorm_rpow_eq_lintegral_prod hp0 hp (hg.fracDiffQuot p _)]
  calc ∫⁻ z, F z ∂(ν.prod ν)
      = ∫⁻ z in univ, F z ∂(ν.prod ν) := by rw [Measure.restrict_univ]
    _ ≤ ∫⁻ z in Far ∪ (⋃ k, A k) ∪ Diag, F z ∂(ν.prod ν) := lintegral_mono_set hcover
    _ ≤ ∫⁻ z in Far, F z ∂(ν.prod ν) + ∑' k, ∫⁻ z in A k, F z ∂(ν.prod ν) + 0 := by
        refine (lintegral_union_le _ _ _).trans ?_
        rw [hDiag]
        gcongr
        exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_iUnion_le _ _))
    _ ≤ 2 ^ q * (μ Ω * ENNReal.ofReal (δ ^ (-e))) * eLpNorm g p ν ^ q +
          ∑' k, ENNReal.ofReal c₀ * ENNReal.ofReal θ ^ k * (C * B₁ * M) + 0 := by
        exact add_le_add (add_le_add hFar (tsum_le_tsum hA)) le_rfl
    _ = _ := by rw [hsum, add_zero]

/-! ### The shift cover -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `x + t h` lies on the segment `[x, x + h]` for `t ∈ [0, 1]`. -/
theorem add_smul_mem_segment (x h : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    x + t • h ∈ segment ℝ x (x + h) := by
  rw [segment_eq_image']
  exact ⟨t, ht, by rw [add_sub_cancel_left]⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ G] in
/-- `‖a - b‖^q ≤ 4^{q-1} (‖a - c‖^q + ‖c - d‖^q + ‖d - b‖^q)` for `q ≥ 1`, with
`4^{q-1} = 2^{q-1} 2^{q-1}`. -/
private theorem enorm_sub_rpow_le_three (a b c d : G) {q : ℝ} (hq : 1 ≤ q) :
    ‖a - b‖ₑ ^ q ≤ 2 ^ (q - 1) * 2 ^ (q - 1) * (‖a - c‖ₑ ^ q + ‖c - d‖ₑ ^ q + ‖d - b‖ₑ ^ q) := by
  set K : ℝ≥0∞ := 2 ^ (q - 1)
  have hK : 1 ≤ K := by
    calc (1 : ℝ≥0∞) = 2 ^ (0 : ℝ) := ENNReal.rpow_zero.symm
      _ ≤ K := ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h₁ : ‖a - b‖ₑ ≤ ‖a - c‖ₑ + (‖c - d‖ₑ + ‖d - b‖ₑ) := by
    calc ‖a - b‖ₑ = ‖(a - c) + ((c - d) + (d - b))‖ₑ := by congr 1; abel
      _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_add_le _ _))
  calc ‖a - b‖ₑ ^ q ≤ (‖a - c‖ₑ + (‖c - d‖ₑ + ‖d - b‖ₑ)) ^ q := by gcongr
    _ ≤ K * (‖a - c‖ₑ ^ q + (‖c - d‖ₑ + ‖d - b‖ₑ) ^ q) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
    _ ≤ K * (K * ‖a - c‖ₑ ^ q + K * (‖c - d‖ₑ ^ q + ‖d - b‖ₑ ^ q)) := by
        gcongr
        · exact le_mul_of_one_le_left zero_le hK
        · exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
    _ = _ := by ring

omit [NormedSpace ℝ G] in
/-- **Pairs joined by a segment**: if `∫_A ‖g(x + h) - g(x)‖^q ≤ ‖h‖^β M` whenever `[x, x + h] ⊆ U`
for `x ∈ A`, and `D` consists of pairs with `‖x - y‖ ≤ ρ` and `[x, y] ⊆ U`, then
`∫∫_D ‖g x - g y‖^q ≤ μ(B_ρ) ρ^β M`. -/
theorem lintegral_enorm_sub_rpow_le_of_segment {U : Set E} {g : E → G}
    (hg : StronglyMeasurable g) {q β : ℝ} (hβ : 0 ≤ β) {M : ℝ≥0∞}
    (hseg : ∀ A : Set E, MeasurableSet A → ∀ h : E,
      (∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ U) →
      ∫⁻ x in A, ‖g (x + h) - g x‖ₑ ^ q ∂μ ≤ ‖h‖ₑ ^ β * M)
    {D : Set (E × E)} (hD : MeasurableSet D) {ρ : ℝ}
    (hDρ : ∀ z ∈ D, ‖z.1 - z.2‖ ≤ ρ) (hDU : ∀ z ∈ D, segment ℝ z.1 z.2 ⊆ U) :
    ∫⁻ z in D, ‖g z.1 - g z.2‖ₑ ^ q ∂(μ.prod μ) ≤
      μ (closedBall 0 ρ) * (ENNReal.ofReal ρ ^ β * M) := by
  have hm : Measurable fun z : E × E ↦ ‖g z.1 - g z.2‖ₑ ^ q :=
    ((hg.comp_measurable measurable_fst).sub (hg.comp_measurable measurable_snd)).eNorm.pow_const _
  have hsh := measurePreserving_prod_add μ μ
  have hm' : Measurable fun z : E × E ↦
      D.indicator (fun z ↦ ‖g z.1 - g z.2‖ₑ ^ q) (z.1, z.1 + z.2) :=
    (hm.indicator hD).comp hsh.measurable
  rw [← lintegral_indicator hD, ← hsh.lintegral_comp (hm.indicator hD),
    lintegral_prod_symm' _ hm',
    ← mul_comm (ENNReal.ofReal ρ ^ β * M), ← lintegral_indicator_const measurableSet_closedBall]
  refine lintegral_mono fun h ↦ ?_
  have hDh : MeasurableSet {x | (x, x + h) ∈ D} :=
    hD.preimage (measurable_id.prodMk (measurable_add_const h))
  calc ∫⁻ x, D.indicator (fun z ↦ ‖g z.1 - g z.2‖ₑ ^ q) (x, x + h) ∂μ
      = ∫⁻ x in {x | (x, x + h) ∈ D}, ‖g (x + h) - g x‖ₑ ^ q ∂μ := by
        rw [← lintegral_indicator hDh]
        exact lintegral_congr fun x ↦ by
          by_cases hx : (x, x + h) ∈ D <;> simp [hx, eNorm_sub_rev (g x)]
    _ ≤ _ := by
        by_cases hh : ‖h‖ ≤ ρ
        · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hh)]
          refine (hseg _ hDh h fun x hx t ht ↦ hDU _ hx (add_smul_mem_segment x h ht)).trans ?_
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hh
        · have : {x | (x, x + h) ∈ D} = ∅ := eq_empty_of_forall_notMem fun x hx ↦
            hh (by simpa using hDρ _ hx)
          simp [this]

/-- A function of the first variable alone, integrated over the pairs `x ∈ C`, `y ∈ U` with
`‖x - y‖ ≤ ρ`: the integral is at most `μ(B_ρ) ∫_C f`. -/
theorem setLIntegral_prod_comp_fst_le (U C : Set E) {f : E → ℝ≥0∞} (hf : Measurable f) (ρ : ℝ) :
    ∫⁻ z in {z : E × E | ‖z.1 - z.2‖ ≤ ρ}, f z.1 ∂((μ.restrict C).prod (μ.restrict U)) ≤
      μ (closedBall 0 ρ) * ∫⁻ x in C, f x ∂μ := by
  have hS : MeasurableSet {z : E × E | ‖z.1 - z.2‖ ≤ ρ} :=
    (isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet
  rw [← lintegral_indicator hS,
    lintegral_prod (fun z ↦ {z : E × E | ‖z.1 - z.2‖ ≤ ρ}.indicator (fun z ↦ f z.1) z)
      ((hf.comp measurable_fst).indicator hS).aemeasurable,
    ← lintegral_const_mul _ hf]
  refine lintegral_mono fun x ↦ ?_
  have e : (fun y ↦ {z : E × E | ‖z.1 - z.2‖ ≤ ρ}.indicator (fun z ↦ f z.1) (x, y)) =
      (closedBall x ρ).indicator fun _ ↦ f x := by
    ext y
    have hy : y ∈ closedBall x ρ ↔ ‖x - y‖ ≤ ρ := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    by_cases h : ‖x - y‖ ≤ ρ <;> simp [hy, h]
  rw [e, lintegral_indicator_const measurableSet_closedBall, mul_comm]
  exact mul_le_mul' ((Measure.restrict_apply_le _ _).trans
    (Measure.addHaar_closedBall_center μ x ρ).le) le_rfl

omit [NormedSpace ℝ G] in
/-- The near-diagonal estimate for `x` in one piece `C` of `U`, with a single shift `w`: the path
`x → x + w → y + w → y` gives two legs of length `‖w‖` and one of length at most `ρ`. -/
theorem lintegral_enorm_sub_rpow_le_of_shift {U C : Set E} (hU : IsOpen U)
    (hC : MeasurableSet C) (hCU : C ⊆ U) {g : E → G} (hg : StronglyMeasurable g) {q β : ℝ}
    (hq : 1 ≤ q) (hβ : 0 ≤ β) {M : ℝ≥0∞}
    (hseg : ∀ A : Set E, MeasurableSet A → ∀ h : E,
      (∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ U) →
      ∫⁻ x in A, ‖g (x + h) - g x‖ₑ ^ q ∂μ ≤ ‖h‖ₑ ^ β * M) {ρ : ℝ} (hρ : 0 ≤ ρ) {w : E}
    (hpath : ∀ x ∈ C, ∀ y ∈ U, ‖x - y‖ ≤ ρ → segment ℝ x (x + w) ⊆ U ∧
      segment ℝ (x + w) (y + w) ⊆ U ∧ segment ℝ y (y + w) ⊆ U) :
    ∫⁻ z in {z : E × E | ‖z.1 - z.2‖ ≤ ρ}, ‖g z.1 - g z.2‖ₑ ^ q
        ∂((μ.restrict C).prod (μ.restrict U)) ≤
      2 ^ (q - 1) * 2 ^ (q - 1) *
        (μ (closedBall 0 ρ) * (2 * ‖w‖ₑ ^ β + ENNReal.ofReal ρ ^ β) * M) := by
  set S : Set (E × E) := {z | ‖z.1 - z.2‖ ≤ ρ}
  have hS : MeasurableSet S :=
    (isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet
  set V := μ (closedBall (0 : E) ρ)
  have hw : Measurable fun x ↦ ‖g (x + w) - g x‖ₑ ^ q :=
    ((hg.comp_measurable (measurable_add_const w)).sub hg).eNorm.pow_const _
  -- the first leg `x → x + w`
  have hT₁ : ∫⁻ z in S, ‖g (z.1 + w) - g z.1‖ₑ ^ q ∂((μ.restrict C).prod (μ.restrict U)) ≤
      V * (‖w‖ₑ ^ β * M) := by
    refine (setLIntegral_prod_comp_fst_le U C hw ρ).trans (mul_le_mul' le_rfl
      (hseg C hC w fun x hx t ht ↦ ?_))
    exact (hpath x hx x (hCU hx) (by simpa using hρ)).1 (add_smul_mem_segment x w ht)
  -- the middle leg `x + w → y + w`
  have hT₂ : ∫⁻ z in S, ‖g (z.1 + w) - g (z.2 + w)‖ₑ ^ q ∂((μ.restrict C).prod (μ.restrict U)) ≤
      V * (ENNReal.ofReal ρ ^ β * M) := by
    have hD : MeasurableSet (S ∩ C ×ˢ U) := hS.inter (hC.prod hU.measurableSet)
    have hT := measurePreserving_add_right (μ.prod μ) (-w, -w)
    refine le_trans (le_of_eq ?_) (lintegral_enorm_sub_rpow_le_of_segment (μ := μ) hg hβ hseg
      (hT.measurable hD) (ρ := ρ) (fun z hz ↦ by simpa [S] using hz.1) fun z hz ↦ by
        simpa using (hpath _ hz.2.1 _ hz.2.2 (by simpa [S] using hz.1)).2.1)
    rw [Measure.prod_restrict, Measure.restrict_restrict hS, ← hT.setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight _)]
    simp
  -- the last leg `y + w → y`
  have hT₃ : ∫⁻ z in S, ‖g (z.2 + w) - g z.2‖ₑ ^ q ∂((μ.restrict C).prod (μ.restrict U)) ≤
      V * (‖w‖ₑ ^ β * M) := by
    set B : Set E := {y | ∀ t ∈ Icc (0 : ℝ) 1, y + t • w ∈ U}
    have hB : MeasurableSet B := (isOpen_setOf_forall_add_smul_mem hU w).measurableSet
    have hsub : S ∩ C ×ˢ U ⊆ S ∩ C ×ˢ B := fun z hz ↦ ⟨hz.1, hz.2.1, fun t ht ↦
      (hpath _ hz.2.1 _ hz.2.2 hz.1).2.2 (add_smul_mem_segment z.2 w ht)⟩
    have hsw := (Measure.measurePreserving_swap (μ := μ.restrict B)
      (ν := μ.restrict C)).setLIntegral_comp_preimage hS (hw.comp measurable_snd)
    refine le_trans ?_ ((setLIntegral_prod_comp_fst_le C B hw ρ).trans (mul_le_mul' le_rfl
      (hseg B hB w fun y hy ↦ hy)))
    have hpre : Prod.swap ⁻¹' S = S := by ext z; simp [S, norm_sub_rev z.1 z.2]
    rw [hpre] at hsw
    refine le_trans ?_ hsw.ge
    rw [Measure.prod_restrict, Measure.prod_restrict, Measure.restrict_restrict hS,
      Measure.restrict_restrict hS]
    exact lintegral_mono_set hsub
  have h1 : Measurable fun z : E × E ↦ ‖g (z.1 + w) - g z.1‖ₑ ^ q := hw.comp measurable_fst
  have h3 : Measurable fun z : E × E ↦ ‖g (z.2 + w) - g z.2‖ₑ ^ q := hw.comp measurable_snd
  calc _ ≤ ∫⁻ z in S, 2 ^ (q - 1) * 2 ^ (q - 1) * (‖g (z.1 + w) - g z.1‖ₑ ^ q +
          ‖g (z.1 + w) - g (z.2 + w)‖ₑ ^ q + ‖g (z.2 + w) - g z.2‖ₑ ^ q)
          ∂((μ.restrict C).prod (μ.restrict U)) := lintegral_mono fun z ↦ by
        simpa only [eNorm_sub_rev (g (z.1 + w)) (g z.1)] using
          enorm_sub_rpow_le_three (g z.1) (g z.2) (g (z.1 + w)) (g (z.2 + w)) hq
    _ ≤ 2 ^ (q - 1) * 2 ^ (q - 1) * (V * (‖w‖ₑ ^ β * M) + V * (ENNReal.ofReal ρ ^ β * M) +
          V * (‖w‖ₑ ^ β * M)) := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_right _ h3,
          lintegral_add_left h1]
        gcongr
    _ = _ := by ring

omit [NormedSpace ℝ G] in
/-- The shift-cover estimate for a strongly measurable `g`. -/
private theorem lintegral_enorm_sub_rpow_le_of_shift_cover_aux {U : Set E} (hU : IsOpen U)
    {g : E → G} (hg : StronglyMeasurable g) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {α : ℝ} (hα : 0 ≤ α)
    {M : ℝ≥0∞}
    (hseg : ∀ A : Set E, MeasurableSet A → ∀ h : E,
      (∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ U) →
      ∫⁻ x in A, ‖g (x + h) - g x‖ₑ ^ p.toReal ∂μ ≤ ‖h‖ₑ ^ (α * p.toReal) * M)
    {ι : Type*} [Fintype ι] {R : ι → Set E} (hR : ∀ i, MeasurableSet (R i))
    (hcov : U ⊆ ⋃ i, R i) {ρ : ℝ} (hρ : 0 < ρ) {v : ι → E} {Λ : ι → ℝ}
    (hv : ∀ i, ‖v i‖ ≤ Λ i * ρ)
    (hpath : ∀ i, ∀ x ∈ U ∩ R i, ∀ y ∈ U, ‖x - y‖ ≤ ρ → segment ℝ x (x + v i) ⊆ U ∧
      segment ℝ (x + v i) (y + v i) ⊆ U ∧ segment ℝ y (y + v i) ⊆ U) :
    ∫⁻ z in {z : E × E | ‖z.1 - z.2‖ ≤ ρ}, ‖g z.1 - g z.2‖ₑ ^ p.toReal
        ∂((μ.restrict U).prod (μ.restrict U)) ≤
      (∑ i, 2 ^ (p.toReal - 1) * 2 ^ (p.toReal - 1) *
          (2 * ENNReal.ofReal (Λ i) ^ (α * p.toReal) + 1)) *
        (μ (closedBall 0 ρ) * ENNReal.ofReal ρ ^ (α * p.toReal) * M) := by
  classical
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hβ : 0 ≤ α * p.toReal := mul_nonneg hα (zero_le_one.trans hq1)
  have hS : MeasurableSet {z : E × E | ‖z.1 - z.2‖ ≤ ρ} :=
    (isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet
  calc _ ≤ ∑ i, ∫⁻ z in {z : E × E | ‖z.1 - z.2‖ ≤ ρ}, ‖g z.1 - g z.2‖ₑ ^ p.toReal
          ∂((μ.restrict (U ∩ R i)).prod (μ.restrict U)) := by
        simp_rw [Measure.prod_restrict, Measure.restrict_restrict hS]
        rw [← tsum_fintype (L := .unconditional _)]
        refine (lintegral_mono_set fun z hz ↦ ?_).trans (lintegral_iUnion_le _ _)
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hz.2.1)
        exact mem_iUnion.2 ⟨i, hz.1, ⟨hz.2.1, hi⟩, hz.2.2⟩
    _ ≤ _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ (lintegral_enorm_sub_rpow_le_of_shift hU
          (hU.measurableSet.inter (hR i)) inter_subset_left hg hq1 hβ hseg hρ.le (hpath i)).trans ?_
        have hw : ‖v i‖ₑ ^ (α * p.toReal) ≤
            ENNReal.ofReal (Λ i) ^ (α * p.toReal) * ENNReal.ofReal ρ ^ (α * p.toReal) := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hβ, ← ENNReal.ofReal_mul' hρ.le, ← ofReal_norm]
          gcongr
          exact hv i
        calc _ ≤ 2 ^ (p.toReal - 1) * 2 ^ (p.toReal - 1) * (μ (closedBall 0 ρ) *
              (2 * (ENNReal.ofReal (Λ i) ^ (α * p.toReal) * ENNReal.ofReal ρ ^ (α * p.toReal)) +
                ENNReal.ofReal ρ ^ (α * p.toReal)) * M) := by gcongr
          _ = _ := by ring

omit [NormedSpace ℝ G] in
/-- **Near-diagonal estimate from a shift cover.** Let `U` be open, covered by measurable sets
`R i` (finitely many), `ρ > 0`, and `v i` shift vectors with `‖v i‖ ≤ Λ i ρ` such that for
`x ∈ U ∩ R i`, `y ∈ U` with `‖x - y‖ ≤ ρ` the three segments of the path
`x → x + v i → y + v i → y` lie in `U`. If `g` (a.e. strongly measurable on `U`) satisfies the
segment translation estimate `∫_A ‖g(x + h) - g(x)‖ᵖ ≤ ‖h‖^{αp} M` whenever `A` is measurable
and `[x, x + h] ⊆ U` for `x ∈ A`, then
`∫∫_{x, y ∈ U, ‖x - y‖ ≤ ρ} ‖g x - g y‖ᵖ ≤ (∑ᵢ 4^{p-1} (2 Λᵢ^{αp} + 1)) μ(B_ρ) ρ^{αp} M`. -/
theorem lintegral_enorm_sub_rpow_le_of_shift_cover {U : Set E} (hU : IsOpen U) {g : E → G}
    (hg : AEStronglyMeasurable g (μ.restrict U)) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {α : ℝ}
    (hα : 0 ≤ α) {M : ℝ≥0∞}
    (hseg : ∀ A : Set E, MeasurableSet A → ∀ h : E,
      (∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ U) →
      ∫⁻ x in A, ‖g (x + h) - g x‖ₑ ^ p.toReal ∂μ ≤ ‖h‖ₑ ^ (α * p.toReal) * M)
    {ι : Type*} [Fintype ι] {R : ι → Set E} (hR : ∀ i, MeasurableSet (R i))
    (hcov : U ⊆ ⋃ i, R i) {ρ : ℝ} (hρ : 0 < ρ) {v : ι → E} {Λ : ι → ℝ}
    (hv : ∀ i, ‖v i‖ ≤ Λ i * ρ)
    (hpath : ∀ i, ∀ x ∈ U ∩ R i, ∀ y ∈ U, ‖x - y‖ ≤ ρ → segment ℝ x (x + v i) ⊆ U ∧
      segment ℝ (x + v i) (y + v i) ⊆ U ∧ segment ℝ y (y + v i) ⊆ U) :
    ∫⁻ z in {z : E × E | ‖z.1 - z.2‖ ≤ ρ}, ‖g z.1 - g z.2‖ₑ ^ p.toReal
        ∂((μ.restrict U).prod (μ.restrict U)) ≤
      (∑ i, 2 ^ (p.toReal - 1) * 2 ^ (p.toReal - 1) *
          (2 * ENNReal.ofReal (Λ i) ^ (α * p.toReal) + 1)) *
        (μ (closedBall 0 ρ) * ENNReal.ofReal ρ ^ (α * p.toReal) * M) := by
  have hseg₀ : ∀ A : Set E, MeasurableSet A → ∀ h : E,
      (∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ U) →
      ∫⁻ x in A, ‖hg.mk g (x + h) - hg.mk g x‖ₑ ^ p.toReal ∂μ ≤
        ‖h‖ₑ ^ (α * p.toReal) * M := fun A hA h hAh ↦ by
    have hAU : A ⊆ U := fun x hx ↦ by simpa using hAh x hx 0 ⟨le_rfl, zero_le_one⟩
    have hAh' : ∀ x ∈ A, x + h ∈ U := fun x hx ↦ by
      simpa using hAh x hx 1 ⟨zero_le_one, le_rfl⟩
    rw [← setLIntegral_enorm_sub_comp_add_congr hg.ae_eq_mk hAU hAh']
    exact hseg A hA h hAh
  have hcongr : ∫⁻ z in {z : E × E | ‖z.1 - z.2‖ ≤ ρ}, ‖g z.1 - g z.2‖ₑ ^ p.toReal
        ∂((μ.restrict U).prod (μ.restrict U)) =
      ∫⁻ z in {z : E × E | ‖z.1 - z.2‖ ≤ ρ}, ‖hg.mk g z.1 - hg.mk g z.2‖ₑ ^ p.toReal
        ∂((μ.restrict U).prod (μ.restrict U)) := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hg.ae_eq_mk,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hg.ae_eq_mk] with z h₁ h₂
    simp only [Function.comp_apply] at h₁ h₂
    rw [h₁, h₂]
  rw [hcongr]
  exact lintegral_enorm_sub_rpow_le_of_shift_cover_aux hU hg.stronglyMeasurable_mk hp1 hp hα
    hseg₀ hR hcov hρ hv hpath

/-- **Gagliardo seminorm from a shift cover.** Let `U` be open of finite measure, covered by
finitely many measurable sets `R i`, and suppose that at every scale `0 < ρ < r₀` there are shift
vectors `v i` with `‖v i‖ ≤ Λ i ρ` such that for `x ∈ U ∩ R i`, `y ∈ U`, `‖x - y‖ ≤ ρ` the path
`x → x + v i → y + v i → y` lies in `U`. Let `0 ≤ σ < α` and `1 ≤ p < ∞`. There are finite
`K₁, K₂` such that every `g` satisfying the segment translation estimate
`∫_A ‖g(x + h) - g(x)‖ᵖ ≤ ‖h‖^{αp} M` has `[g]_{W^{σ,p}(U)}ᵖ ≤ K₁ ‖g‖_{Lᵖ(U)}ᵖ + K₂ M`. -/
theorem exists_fracDiffENorm_rpow_le_of_shift_cover {U : Set E} (hU : IsOpen U) (hUf : μ U ≠ ⊤)
    {ι : Type*} [Finite ι] {R : ι → Set E} (hR : ∀ i, MeasurableSet (R i))
    (hcov : U ⊆ ⋃ i, R i) (Λ : ι → ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hshift : ∀ ρ : ℝ, 0 < ρ → ρ < r₀ → ∃ v : ι → E, (∀ i, ‖v i‖ ≤ Λ i * ρ) ∧
      ∀ i, ∀ x ∈ U ∩ R i, ∀ y ∈ U, ‖x - y‖ ≤ ρ → segment ℝ x (x + v i) ⊆ U ∧
        segment ℝ (x + v i) (y + v i) ⊆ U ∧ segment ℝ y (y + v i) ⊆ U)
    {σ α : ℝ} (hσ : 0 ≤ σ) (hσα : σ < α) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∃ K₁ K₂ : ℝ≥0∞, K₁ ≠ ⊤ ∧ K₂ ≠ ⊤ ∧ ∀ g : E → G, AEStronglyMeasurable g (μ.restrict U) →
      ∀ M : ℝ≥0∞, (∀ A : Set E, MeasurableSet A → ∀ h : E,
        (∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ U) →
        ∫⁻ x in A, ‖g (x + h) - g x‖ₑ ^ p.toReal ∂μ ≤ ‖h‖ₑ ^ (α * p.toReal) * M) →
      fracDiffENorm μ U p σ g ^ p.toReal ≤
        K₁ * eLpNorm g p (μ.restrict U) ^ p.toReal + K₂ * M := by
  have := Fintype.ofFinite ι
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hα : 0 ≤ α := hσ.trans hσα.le
  have h2 : (2 : ℝ≥0∞) ^ (p.toReal - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  obtain ⟨K₁, K₂, h₁, h₂, hK⟩ := exists_fracDiffENorm_rpow_le_of_near_bound (μ := μ) (G := G)
    hUf hr₀ hσ hσα hp1 hp (∑ i, 2 ^ (p.toReal - 1) * 2 ^ (p.toReal - 1) *
      (2 * ENNReal.ofReal (Λ i) ^ (α * p.toReal) + 1))
    (ENNReal.sum_ne_top.2 fun i _ ↦ ENNReal.mul_ne_top (ENNReal.mul_ne_top h2 h2)
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top),
        ENNReal.one_ne_top⟩))
  refine ⟨K₁, K₂, h₁, h₂, fun g hg M hseg ↦ hK g hg M fun ρ hρ hρr ↦ ?_⟩
  obtain ⟨v, hv, hpath⟩ := hshift ρ hρ hρr
  exact lintegral_enorm_sub_rpow_le_of_shift_cover hU hg hp1 hp hα hseg hR hcov hρ hv hpath

end PDEResLib
