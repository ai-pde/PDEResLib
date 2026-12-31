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

/-- Bound of the third term of the splitting on `U ∩ R i` (step in the proof of
`lintegral_enorm_sub_rpow_le_of_shift_cover_aux`). -/
private theorem lintegral_enorm_sub_rpow_le_of_shift_cover_aux_hT₃ {E : Type u_1}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {G : Type u_2} [NormedAddCommGroup G]
    (p : ℝ≥0∞) {U : Set E} (hU : IsOpen U) {g : E → G} {α : ℝ} {M : ℝ≥0∞} {ι : Type u_3}
    {R : ι → Set E} {ρ : ℝ} {v : ι → E} {Λ : ι → ℝ}
    (hpath : ∀ i, ∀ x ∈ U ∩ R i, ∀ y ∈ U, ‖x - y‖ ≤ ρ → segment ℝ x (x + v i) ⊆ U ∧ segment ℝ (x + v
    i) (y + v i) ⊆ U ∧ segment ℝ y (y + v i) ⊆ U) {q : ℝ} (hq_def : q = p.toReal)
    (hseg : ∀ A : Set E, MeasurableSet A → ∀ h : E, (∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ U) →
    ∫⁻ x in A, ‖g (x + h) - g x‖ₑ ^ p.toReal ∂μ ≤ ‖h‖ₑ ^ (α * p.toReal) * M) {V : ℝ≥0∞}
    (hV_def : V = μ (closedBall (0 : E) ρ)) (hVt : V ≠ ⊤) {ν : Measure E}
    (hν_def : ν = μ.restrict U) {S : Set (E × E)} (hS_def : S = {z | ‖z.1 - z.2‖ ≤ ρ})
    (hS : ∀ x y, (x, y) ∈ S ↔ y ∈ closedBall x ρ) (hUR : ∀ i, MeasurableSet (U ∩ R i)) {i : ι}
    {w : E} (hw_def : w = v i)
    (hw : ‖w‖ₑ ^ (α * q) ≤ ENNReal.ofReal (Λ i) ^ (α * q) * ENNReal.ofReal ρ ^ (α * q))
    {c : E × E → ℝ≥0∞} (hc_def : c = fun z ↦ ‖g (z.2 + w) - g z.2‖ₑ ^ q)
    (hSc : Measurable (S.indicator c)) : ∫⁻ x in U ∩ R i, ∫⁻ y, S.indicator c (x, y) ∂ν ∂μ ≤ V *
    (ENNReal.ofReal (Λ i) ^ (α * q) * ENNReal.ofReal ρ ^ (α * q) * M) := by
  subst hc_def hw_def hS_def hν_def hV_def hq_def
  set q : ℝ := p.toReal with hq_def
  set V : ℝ≥0∞ := μ (closedBall (0 : E) ρ) with hV_def
  set ν : Measure E := μ.restrict U with hν_def
  set S : Set (E × E) := {z | ‖z.1 - z.2‖ ≤ ρ} with hS_def
  set w : E := v i with hw_def
  set c : E × E → ℝ≥0∞ := fun z ↦ ‖g (z.2 + w) - g z.2‖ₑ ^ q with hc_def
  set B : Set E := {y | ∀ t ∈ Icc (0 : ℝ) 1, y + t • w ∈ U}
  have hBm : MeasurableSet B := (isOpen_setOf_forall_add_smul_mem hU w).measurableSet
  have hy : ∀ y ∈ U, ∫⁻ x in U ∩ R i, S.indicator c (x, y) ∂μ ≤
      V * B.indicator (fun y ↦ ‖g (y + w) - g y‖ₑ ^ q) y := by
    intro y hyU
    by_cases hyB : y ∈ B
    · rw [indicator_of_mem hyB]
      calc ∫⁻ x in U ∩ R i, S.indicator c (x, y) ∂μ
          ≤ ∫⁻ x, (closedBall y ρ).indicator (fun _ ↦ ‖g (y + w) - g y‖ₑ ^ q) x ∂μ := by
            refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x ↦ ?_)
            by_cases hx : (x, y) ∈ S
            · rw [indicator_of_mem hx, indicator_of_mem]
              rwa [hS, mem_closedBall_comm] at hx
            · rw [indicator_of_notMem hx]
              exact zero_le
        _ = V * ‖g (y + w) - g y‖ₑ ^ q := by
            rw [lintegral_indicator_const measurableSet_closedBall,
              Measure.addHaar_closedBall_center, mul_comm]
    · rw [indicator_of_notMem hyB, mul_zero]
      refine (setLIntegral_mono' (hUR i) fun x hx ↦ ?_).trans_eq lintegral_zero
      by_cases hxy : (x, y) ∈ S
      · exact absurd (fun t ht ↦ (hpath i x hx y hyU hxy).2.2
          (add_smul_mem_segment y w ht)) hyB
      · rw [indicator_of_notMem hxy]
  calc ∫⁻ x in U ∩ R i, ∫⁻ y, S.indicator c (x, y) ∂ν ∂μ
      = ∫⁻ y, ∫⁻ x in U ∩ R i, S.indicator c (x, y) ∂μ ∂ν :=
        lintegral_lintegral_swap hSc.aemeasurable
    _ ≤ ∫⁻ y in U, V * B.indicator (fun y ↦ ‖g (y + w) - g y‖ₑ ^ q) y ∂μ :=
        setLIntegral_mono' hU.measurableSet hy
    _ = V * ∫⁻ y in B ∩ U, ‖g (y + w) - g y‖ₑ ^ q ∂μ := by
        rw [lintegral_const_mul' _ _ hVt, lintegral_indicator hBm,
          Measure.restrict_restrict hBm]
    _ ≤ V * (‖w‖ₑ ^ (α * q) * M) := by
        gcongr
        exact hseg _ (hBm.inter hU.measurableSet) w fun y hy ↦ hy.1
    _ ≤ _ := by gcongr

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
  set q := p.toReal with hq_def
  have hαq : 0 ≤ α * q := mul_nonneg hα (zero_le_one.trans hq1)
  set c3 : ℝ≥0∞ := 2 ^ (q - 1) * 2 ^ (q - 1)
  have hc3 : c3 ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
  set V := μ (closedBall (0 : E) ρ)
  have hVt : V ≠ ⊤ := measure_closedBall_lt_top.ne
  set ν := μ.restrict U
  set S : Set (E × E) := {z | ‖z.1 - z.2‖ ≤ ρ}
  have hSm : MeasurableSet S :=
    (isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet
  have hS : ∀ x y, (x, y) ∈ S ↔ y ∈ closedBall x ρ := fun x y ↦ by
    simp only [S, mem_ofPred_eq, mem_closedBall, dist_eq_norm, norm_sub_rev y x]
  set F : E × E → ℝ≥0∞ := fun z ↦ ‖g z.1 - g z.2‖ₑ ^ q
  have hgm : ∀ {X : Type _} [MeasurableSpace X] {φ ψ : X → E}, Measurable φ → Measurable ψ →
      Measurable fun z ↦ ‖g (φ z) - g (ψ z)‖ₑ ^ q := fun hφ hψ ↦
    ((hg.comp_measurable hφ).sub (hg.comp_measurable hψ)).eNorm.pow_const _
  have hFm : Measurable F := hgm measurable_fst measurable_snd
  have hUR : ∀ i, MeasurableSet (U ∩ R i) := fun i ↦ hU.measurableSet.inter (hR i)
  -- Tonelli and the cover
  have hstep : ∫⁻ z in S, F z ∂(ν.prod ν) ≤
      ∑ i, ∫⁻ x in U ∩ R i, ∫⁻ y, S.indicator F (x, y) ∂ν ∂μ := by
    rw [← lintegral_indicator hSm, lintegral_prod _ (hFm.indicator hSm).aemeasurable]
    calc ∫⁻ x, ∫⁻ y, S.indicator F (x, y) ∂ν ∂ν
        ≤ ∫⁻ x in ⋃ i, U ∩ R i, ∫⁻ y, S.indicator F (x, y) ∂ν ∂μ :=
          lintegral_mono_set fun x hx ↦ mem_iUnion.2 (by
            obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
            exact ⟨i, hx, hi⟩)
      _ ≤ ∑' i, ∫⁻ x in U ∩ R i, ∫⁻ y, S.indicator F (x, y) ∂ν ∂μ := lintegral_iUnion_le _ _
      _ = _ := tsum_fintype _
  -- the estimate on each piece
  have hpiece : ∀ i, ∫⁻ x in U ∩ R i, ∫⁻ y, S.indicator F (x, y) ∂ν ∂μ ≤
      c3 * (2 * ENNReal.ofReal (Λ i) ^ (α * q) + 1) * (V * ENNReal.ofReal ρ ^ (α * q) * M) := by
    intro i
    set w := v i
    have hΛ : 0 ≤ Λ i := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hv i)) hρ
    have hw : ‖w‖ₑ ^ (α * q) ≤ ENNReal.ofReal (Λ i) ^ (α * q) * ENNReal.ofReal ρ ^ (α * q) := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hαq, ← ENNReal.ofReal_mul hΛ, ← ofReal_norm]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hv i)) hαq
    set a : E × E → ℝ≥0∞ := fun z ↦ ‖g z.1 - g (z.1 + w)‖ₑ ^ q
    set b : E × E → ℝ≥0∞ := fun z ↦ ‖g (z.1 + w) - g (z.2 + w)‖ₑ ^ q
    set c : E × E → ℝ≥0∞ := fun z ↦ ‖g (z.2 + w) - g z.2‖ₑ ^ q
    have ham : Measurable a := hgm measurable_fst (measurable_fst.add_const w)
    have hbm : Measurable b := hgm (measurable_fst.add_const w) (measurable_snd.add_const w)
    have hcm : Measurable c := hgm (measurable_snd.add_const w) measurable_snd
    have hSa := ham.indicator hSm
    have hSb := hbm.indicator hSm
    have hSc := hcm.indicator hSm
    have hpt : ∀ z, S.indicator F z ≤
        c3 * (S.indicator a z + S.indicator b z + S.indicator c z) := fun z ↦ by
      by_cases hz : z ∈ S
      · simp only [indicator_of_mem hz]
        exact enorm_sub_rpow_le_three _ _ _ _ hq1
      · simp [indicator_of_notMem hz]
    have hseg₀ : ∀ x ∈ U ∩ R i, ∀ t ∈ Icc (0 : ℝ) 1, x + t • w ∈ U := fun x hx t ht ↦
      (hpath i x hx x hx.1 (by simpa using hρ.le)).1 (add_smul_mem_segment x w ht)
    -- the first leg `x → x + w`
    have hT₁ : ∫⁻ x in U ∩ R i, ∫⁻ y, S.indicator a (x, y) ∂ν ∂μ ≤
        V * (ENNReal.ofReal (Λ i) ^ (α * q) * ENNReal.ofReal ρ ^ (α * q) * M) := by
      calc ∫⁻ x in U ∩ R i, ∫⁻ y, S.indicator a (x, y) ∂ν ∂μ
          ≤ ∫⁻ x in U ∩ R i, V * ‖g (x + w) - g x‖ₑ ^ q ∂μ := lintegral_mono fun x ↦ by
            have e : (fun y ↦ S.indicator a (x, y)) =
                (closedBall x ρ).indicator fun _ ↦ ‖g (x + w) - g x‖ₑ ^ q := by
              ext y
              simp only [indicator_apply, hS, a, eNorm_sub_rev (g x)]
            rw [e, lintegral_indicator_const measurableSet_closedBall, mul_comm]
            gcongr
            exact (Measure.restrict_apply_le _ _).trans
              (Measure.addHaar_closedBall_center μ x ρ).le
        _ = V * ∫⁻ x in U ∩ R i, ‖g (x + w) - g x‖ₑ ^ q ∂μ := lintegral_const_mul' _ _ hVt
        _ ≤ V * (‖w‖ₑ ^ (α * q) * M) := by gcongr; exact hseg _ (hUR i) w hseg₀
        _ ≤ _ := by gcongr
    -- the last leg `y + w → y`
    have hT₃ : ∫⁻ x in U ∩ R i, ∫⁻ y, S.indicator c (x, y) ∂ν ∂μ ≤ V * (ENNReal.ofReal (Λ i) ^ (α *
        q) * ENNReal.ofReal ρ ^ (α * q) * M) := lintegral_enorm_sub_rpow_le_of_shift_cover_aux_hT₃ p
        hU hpath rfl hseg rfl hVt rfl rfl hS hUR rfl hw rfl hSc
    -- the middle leg `x + w → y + w`
    have hT₂ : ∫⁻ x in U ∩ R i, ∫⁻ y, S.indicator b (x, y) ∂ν ∂μ ≤
        V * (ENNReal.ofReal ρ ^ (α * q) * M) := by
      set S₂ : Set (E × E) := {z | ‖z.2‖ ≤ ρ ∧ z.1 + z.2 ∈ U}
      have hS₂m : MeasurableSet S₂ :=
        ((isClosed_le continuous_snd.norm continuous_const).measurableSet).inter
          (hU.measurableSet.preimage (measurable_fst.add measurable_snd))
      set F₂ : E × E → ℝ≥0∞ := fun z ↦ ‖g (z.1 + w) - g (z.1 + z.2 + w)‖ₑ ^ q
      have hF₂m : Measurable F₂ :=
        hgm (measurable_fst.add_const w) ((measurable_fst.add measurable_snd).add_const w)
      have hinner : ∀ x, ∫⁻ y, S.indicator b (x, y) ∂ν = ∫⁻ h, S₂.indicator F₂ (x, h) ∂μ := by
        intro x
        rw [← lintegral_indicator hU.measurableSet,
          ← lintegral_add_left_eq_self _ x]
        refine lintegral_congr fun h ↦ ?_
        have hn : ‖x - (x + h)‖ = ‖h‖ := by rw [sub_add_cancel_left, norm_neg]
        simp only [indicator_apply, S, S₂, mem_ofPred_eq, hn, b, F₂]
        by_cases h₁ : x + h ∈ U <;> by_cases h₂ : ‖h‖ ≤ ρ <;> simp [h₁, h₂]
      have hfix : ∀ h : E, ∫⁻ x in U ∩ R i, S₂.indicator F₂ (x, h) ∂μ ≤
          (closedBall (0 : E) ρ).indicator (fun _ ↦ ENNReal.ofReal ρ ^ (α * q) * M) h := by
        intro h
        by_cases hh : h ∈ closedBall (0 : E) ρ
        · rw [indicator_of_mem hh]
          have hhρ : ‖h‖ ≤ ρ := mem_closedBall_zero_iff.1 hh
          set P : Set E := (· + h) ⁻¹' U
          have hPm : MeasurableSet P := hU.measurableSet.preimage (measurable_add_const h)
          have e₁ : (fun x ↦ S₂.indicator F₂ (x, h)) =
              P.indicator fun x ↦ ‖g (x + w) - g (x + h + w)‖ₑ ^ q := by
            ext x
            simp only [indicator_apply, S₂, P, mem_ofPred_eq, mem_preimage, hhρ, true_and, F₂]
          rw [e₁, lintegral_indicator hPm, Measure.restrict_restrict hPm]
          set A' : Set E := (· + w) '' (P ∩ (U ∩ R i))
          have hA'm : MeasurableSet A' :=
            (measurableEmbedding_addRight w).measurableSet_image.2 (hPm.inter (hUR i))
          calc ∫⁻ x in P ∩ (U ∩ R i), ‖g (x + w) - g (x + h + w)‖ₑ ^ q ∂μ
              = ∫⁻ x in A', ‖g (x + h) - g x‖ₑ ^ q ∂μ := by
                rw [← (measurePreserving_add_right μ w).setLIntegral_comp_emb
                  (measurableEmbedding_addRight w)]
                refine lintegral_congr fun x ↦ ?_
                rw [add_right_comm x h w, eNorm_sub_rev]
            _ ≤ ‖h‖ₑ ^ (α * q) * M := by
                refine hseg _ hA'm h ?_
                rintro _ ⟨x, ⟨hxP, hx⟩, rfl⟩ t ht
                have h₂ := (hpath i x hx (x + h) hxP (by
                  rw [sub_add_cancel_left, norm_neg]; exact hhρ)).2.1
                rw [add_right_comm x h w] at h₂
                exact h₂ (add_smul_mem_segment (x + w) h ht)
            _ ≤ _ := by
                gcongr
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal hhρ
        · rw [indicator_of_notMem hh]
          refine le_of_eq ((lintegral_congr fun x ↦ ?_).trans lintegral_zero)
          exact indicator_of_notMem (s := S₂)
            (fun (hx : (x, h) ∈ S₂) ↦ hh (mem_closedBall_zero_iff.2 hx.1)) _
      calc ∫⁻ x in U ∩ R i, ∫⁻ y, S.indicator b (x, y) ∂ν ∂μ
          = ∫⁻ x in U ∩ R i, ∫⁻ h, S₂.indicator F₂ (x, h) ∂μ ∂μ := lintegral_congr hinner
        _ = ∫⁻ h, ∫⁻ x in U ∩ R i, S₂.indicator F₂ (x, h) ∂μ ∂μ :=
            lintegral_lintegral_swap (hF₂m.indicator hS₂m).aemeasurable
        _ ≤ ∫⁻ h, (closedBall (0 : E) ρ).indicator
              (fun _ ↦ ENNReal.ofReal ρ ^ (α * q) * M) h ∂μ := lintegral_mono hfix
        _ = V * (ENNReal.ofReal ρ ^ (α * q) * M) := by
            rw [lintegral_indicator_const measurableSet_closedBall, mul_comm]
    -- assemble the piece
    have hmy : ∀ (f : E × E → ℝ≥0∞), Measurable f → ∀ x, Measurable fun y ↦ f (x, y) :=
      fun f hf x ↦ hf.comp measurable_prodMk_left
    have hmx : ∀ (f : E × E → ℝ≥0∞), Measurable f → Measurable fun x ↦ ∫⁻ y, f (x, y) ∂ν :=
      fun f hf ↦ hf.lintegral_prod_right'
    calc ∫⁻ x in U ∩ R i, ∫⁻ y, S.indicator F (x, y) ∂ν ∂μ
        ≤ ∫⁻ x in U ∩ R i, ∫⁻ y, c3 * (S.indicator a (x, y) + S.indicator b (x, y) +
            S.indicator c (x, y)) ∂ν ∂μ :=
          lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt (x, y)
      _ = c3 * (∫⁻ x in U ∩ R i, ∫⁻ y, S.indicator a (x, y) ∂ν ∂μ +
            ∫⁻ x in U ∩ R i, ∫⁻ y, S.indicator b (x, y) ∂ν ∂μ +
            ∫⁻ x in U ∩ R i, ∫⁻ y, S.indicator c (x, y) ∂ν ∂μ) := by
          have hin : ∀ x, ∫⁻ y, c3 * (S.indicator a (x, y) + S.indicator b (x, y) +
              S.indicator c (x, y)) ∂ν = c3 * (∫⁻ y, S.indicator a (x, y) ∂ν +
              ∫⁻ y, S.indicator b (x, y) ∂ν + ∫⁻ y, S.indicator c (x, y) ∂ν) := fun x ↦ by
            rw [lintegral_const_mul' _ _ hc3, lintegral_add_left
              (show Measurable fun y ↦ S.indicator a (x, y) + S.indicator b (x, y) from
                (hmy _ hSa x).add (hmy _ hSb x)), lintegral_add_left (hmy _ hSa x)]
          rw [lintegral_congr hin, lintegral_const_mul' _ _ hc3, lintegral_add_left
            (show Measurable fun x ↦ ∫⁻ y, S.indicator a (x, y) ∂ν +
              ∫⁻ y, S.indicator b (x, y) ∂ν from (hmx _ hSa).add (hmx _ hSb)),
            lintegral_add_left (hmx _ hSa)]
      _ ≤ c3 * (V * (ENNReal.ofReal (Λ i) ^ (α * q) * ENNReal.ofReal ρ ^ (α * q) * M) +
            V * (ENNReal.ofReal ρ ^ (α * q) * M) +
            V * (ENNReal.ofReal (Λ i) ^ (α * q) * ENNReal.ofReal ρ ^ (α * q) * M)) := by
          gcongr
      _ = _ := by ring
  calc ∫⁻ z in S, F z ∂(ν.prod ν) ≤ _ := hstep
    _ ≤ ∑ i, c3 * (2 * ENNReal.ofReal (Λ i) ^ (α * q) + 1) *
          (V * ENNReal.ofReal ρ ^ (α * q) * M) := Finset.sum_le_sum fun i _ ↦ hpiece i
    _ = _ := by rw [Finset.sum_mul]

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
