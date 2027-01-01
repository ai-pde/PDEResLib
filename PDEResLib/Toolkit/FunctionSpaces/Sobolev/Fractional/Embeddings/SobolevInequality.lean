import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.SobolevConjugate
import PDEResLib.Toolkit.MeasureTheory.Lp.LpInterpolation
import PDEResLib.Toolkit.FunctionalInequalities.Elementary
import PDEResLib.Toolkit.Calculus.Series.ENNRealTsumRpowLe

/-!
# The fractional Sobolev inequality

Let `E` be a real normed space of finite dimension `n`, `μ` an additive Haar measure on `E`,
`1 ≤ p < ∞`, `s > 0` with `s p < n`, and `p*_s = np/(n - sp)` the fractional Sobolev conjugate.
For every `u ∈ Lᵖ(E; F)`, `F` any real normed space,

  `‖u‖_{L^{p*_s}(E)} ≤ C [u]_{W^{s,p}(E)}`,

with `[u]_{W^{s,p}(E)} = fracDiffENorm μ univ p s u` the Gagliardo seminorm and `C` depending only
on `μ`, `s` and `p` (Di Nezza–Palatucci–Valdinoci, *Hitchhiker's guide to the fractional Sobolev
spaces*, Thm 6.5). By `Lᵖ`-interpolation, `‖u‖_{L^q} ≤ ‖u‖_{Lᵖ} + C [u]_{W^{s,p}}` for
`p ≤ q ≤ p*_s` (ibid., Cor 6.6).

## Main definitions

* `PDEResLib.fracSobolevConst μ s p`: the constant of the inequality.
* `PDEResLib.dyadicSlice`: the slice `min (max t a) (2a) - a` of `t` between the levels `a`, `2a`.

## Main results

* `PDEResLib.eLpNorm_le_fracSobolevConst_mul_fracDiffENorm`: the fractional Sobolev inequality.
* `PDEResLib.eLpNorm_le_eLpNorm_add_fracSobolevConst_mul_fracDiffENorm`: the embedding
  `W^{s,p}(E) ⊂ L^q(E)`, `p ≤ q ≤ p*_s`, in seminorm form.
* `PDEResLib.enorm_rpow_mul_div_le_fracDiffENorm_rpow` (level-set lemma, for a Haar measure) and
  `PDEResLib.tsum_fracDiffENorm_rpow_le` (superadditivity, on any set `Ω`), both vector-valued.
* `PDEResLib.lintegral_enorm_rpow_le_of_dyadic_weak_type`: weak-type bounds on dyadic levels give a
  strong bound.
* `PDEResLib.lintegral_rpow_le_dyadic` (dyadic layer cake), `PDEResLib.tsum_le_of_le_half` and
  `PDEResLib.rpow_one_sub_le` (the elementary inequalities of the dyadic lemma).

## Proof

Write `P = p`, `σ = sP/n`, `Q = p*_s`, so that `P + Qσ = Q`, and `N = ‖v‖_{L^Q}`.

* **Pointwise estimate**: for `v ∈ L^Q` and `v x ≠ 0` let `B` be the ball about `x` with
  `μ(B)^{1/Q} = 2N / ‖v x‖`. By Hölder's inequality `‖⨍_B v‖ ≤ ‖v x‖/2`, hence
  `‖v x‖ ≤ 2 ‖v x - ⨍_B v‖`, and the distance to the average is bounded by the inner integral of
  the seminorm. This gives
  `‖v x‖^Q ≤ 2^Q μ(B₁)^{-(1+σ)} N^{Qσ} ∫ ‖v x - v y‖^P / ‖x - y‖^{n+sP} dμ(y)`.
* **Integration in `x`** gives `N^Q ≤ 2^Q μ(B₁)^{-(1+σ)} N^{Qσ} [v]^P`; divide by
  `N^{Qσ} < ∞`.
* For `u ∈ Lᵖ` apply this to the truncations `min ‖u‖ k ∈ Lᵖ ∩ L^∞ ⊂ L^Q`, whose seminorms are at
  most `[u]`, and let `k → ∞`.

The dyadic estimates of this file (level-set lemma, superadditivity, dyadic recursion, layer cake)
are the tools of the proof by level sets (ibid., Lemmas 6.1–6.3); the proof above does not use them.

## Implementation notes

* The geometry enters only through the Haar measure of balls, `μ (ball x r) = rⁿ μ (ball 0 1)`;
  no coordinates and no Euclidean structure are used. The constant is
  `2 (2K)^{1/P}`, `K = 2^P δ^{-σ} (2/μ(ball 0 1))^{1+σ}` with `δ^{1−σ} = 2^{−(P+1)}`; the proof
  gives the smaller constant `(2^Q μ(ball 0 1)^{-(1+σ)})^{1/P}`.
* The exponent `p*_s = fracSobolevConjugate n s p`
  (`Sobolev/Fractional/Embeddings/SobolevConjugate.lean`) lives in `ℝ≥0`, like Core's
  `sobolevConjugate`, and is coerced to `ℝ≥0∞`.
* No upper bound `s < 1` is needed: the proof only uses `0 < s` and `sp < n`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### Elementary inequalities -/

section Elementary

/-- **Dyadic recursion**: if `B (k+1) ≤ K xₖ + B k / 2` for all `k`, then
`∑ Bₖ ≤ 2 B₀ + 2 K ∑ xₖ`. -/
theorem tsum_le_of_le_half {B x : ℕ → ℝ≥0∞} {K : ℝ≥0∞}
    (h : ∀ k, B (k + 1) ≤ K * x k + 2⁻¹ * B k) :
    ∑' k, B k ≤ 2 * B 0 + 2 * K * ∑' k, x k := by
  have key : ∀ n, ∑ k ∈ Finset.range n, B k + 2 * B n ≤
      2 * B 0 + 2 * K * ∑ k ∈ Finset.range n, x k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : 2 * B (n + 1) ≤ 2 * K * x n + B n := by
        calc 2 * B (n + 1) ≤ 2 * (K * x n + 2⁻¹ * B n) := by gcongr; exact h n
          _ = 2 * K * x n + B n := by
            rw [mul_add, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero
              ENNReal.ofNat_ne_top, one_mul]
      calc ∑ k ∈ Finset.range (n + 1), B k + 2 * B (n + 1)
          ≤ ∑ k ∈ Finset.range n, B k + B n + (2 * K * x n + B n) := by
            rw [Finset.sum_range_succ]; gcongr
        _ = (∑ k ∈ Finset.range n, B k + 2 * B n) + 2 * K * x n := by rw [two_mul]; ring
        _ ≤ 2 * B 0 + 2 * K * ∑ k ∈ Finset.range n, x k + 2 * K * x n := by gcongr
        _ = 2 * B 0 + 2 * K * ∑ k ∈ Finset.range (n + 1), x k := by
            rw [Finset.sum_range_succ, mul_add, add_assoc]
  refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
  calc ∑ k ∈ Finset.range n, B k ≤ ∑ k ∈ Finset.range n, B k + 2 * B n := le_self_add
    _ ≤ 2 * B 0 + 2 * K * ∑ k ∈ Finset.range n, x k := key n
    _ ≤ 2 * B 0 + 2 * K * ∑' k, x k := by gcongr; exact sum_le_tsum _

/-- The elementary inequality behind the dyadic lemma: for `b ≤ a < ∞`, `δ < ∞`, `0 ≤ σ < 1`,
`b^{1−σ} ≤ δ^{−σ} b / a^σ + δ^{1−σ} a^{1−σ}` (split according to `b ≤ δ a` or `b > δ a`). -/
theorem rpow_one_sub_le {a b δ : ℝ≥0∞} {σ : ℝ} (hba : b ≤ a) (ha : a ≠ ⊤) (hδ : δ ≠ ⊤)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    b ^ (1 - σ) ≤ (δ ^ σ)⁻¹ * (b / a ^ σ) + δ ^ (1 - σ) * a ^ (1 - σ) := by
  rcases le_or_gt b (δ * a) with hb | hb
  · refine le_add_left ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
    gcongr
  · refine le_add_right ?_
    have hbt : b ≠ ⊤ := ne_top_of_le_ne_top ha hba
    calc b ^ (1 - σ) = b / b ^ σ := by
          rw [ENNReal.rpow_sub _ _ (pos_of_gt hb).ne' hbt, ENNReal.rpow_one]
      _ ≤ b / (δ * a) ^ σ := ENNReal.div_le_div_left (ENNReal.rpow_le_rpow hb.le hσ0) _
      _ = (δ ^ σ)⁻¹ * (b / a ^ σ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hσ0, div_eq_mul_inv, div_eq_mul_inv,
            ENNReal.mul_inv (Or.inr (ENNReal.rpow_ne_top_of_nonneg hσ0 ha))
              (Or.inl (ENNReal.rpow_ne_top_of_nonneg hσ0 hδ))]
          ring

end Elementary

/-! ### Dyadic slices -/

section Slices

/-- The **dyadic slice** `min (max t a) (2a) − a` of `t` between the levels `a` and `2a`. -/
def dyadicSlice (a t : ℝ) : ℝ := min (max t a) (2 * a) - a

/-- The dyadic slices telescope: `∑_{k<n} φ_{τ2ᵏ}(t) = min (max t τ) (τ 2ⁿ) − τ`. -/
theorem sum_dyadicSlice (τ t : ℝ) (hτ : 0 ≤ τ) (n : ℕ) :
    ∑ k ∈ Finset.range n, dyadicSlice (τ * 2 ^ k) t = min (max t τ) (τ * 2 ^ n) - τ := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, mul_one]; simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, dyadicSlice, pow_succ]
    have h1 : τ ≤ τ * 2 ^ n := le_mul_of_one_le_right hτ (one_le_pow₀ one_le_two)
    simp only [min_def, max_def]
    split_ifs <;> nlinarith

/-- The dyadic slices of `t ≥ t'` increase by at most `t − t'` in total. -/
theorem sum_abs_dyadicSlice_sub_le (τ t t' : ℝ) (hτ : 0 ≤ τ) (n : ℕ) :
    ∑ k ∈ Finset.range n, |dyadicSlice (τ * 2 ^ k) t - dyadicSlice (τ * 2 ^ k) t'| ≤
      |t - t'| := by
  wlog h : t' ≤ t generalizing t t'
  · simpa only [abs_sub_comm] using this t' t (le_of_not_ge h)
  have hmono : ∀ a, dyadicSlice a t' ≤ dyadicSlice a t := fun a ↦ by unfold dyadicSlice; gcongr
  rw [Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (sub_nonneg.2 (hmono _)),
    Finset.sum_sub_distrib, sum_dyadicSlice τ t hτ, sum_dyadicSlice τ t' hτ,
    abs_of_nonneg (sub_nonneg.2 h)]
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- The `ℓ¹`-sum of the increments of the dyadic slices is at most the increment:
`∑ₖ |φₖ t − φₖ t'| ≤ |t − t'|`. -/
theorem tsum_enorm_dyadicSlice_sub_le (τ t t' : ℝ) (hτ : 0 ≤ τ) :
    ∑' k : ℕ, ‖dyadicSlice (τ * 2 ^ k) t - dyadicSlice (τ * 2 ^ k) t'‖ₑ ≤ ‖t - t'‖ₑ := by
  refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
  simp only [Real.eNorm_eq_ofReal_abs]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
  exact ENNReal.ofReal_le_ofReal (sum_abs_dyadicSlice_sub_le τ t t' hτ n)

end Slices

/-! ### Layer cake over dyadic levels -/

section LayerCake

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- Markov: `λ^P ν{|u| > λ} ≤ ∫ |u|^P`. -/
private theorem rpow_mul_meas_lt_le {P : ℝ} (hP : 0 ≤ P) {u : α → ℝ} (hu : Measurable u)
    (l : ℝ) : ENNReal.ofReal l ^ P * ν {x | l < |u x|} ≤ ∫⁻ x, ‖u x‖ₑ ^ P ∂ν := by
  have hsub : {x | l < |u x|} ⊆ {x | ENNReal.ofReal l ^ P ≤ ‖u x‖ₑ ^ P} := by
    intro x (hx : l < |u x|)
    change _ ≤ ‖u x‖ₑ ^ P
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx.le) hP
  calc ENNReal.ofReal l ^ P * ν {x | l < |u x|}
      ≤ ENNReal.ofReal l ^ P * ν {x | ENNReal.ofReal l ^ P ≤ ‖u x‖ₑ ^ P} := by
        gcongr
    _ ≤ _ := mul_meas_ge_le_lintegral₀ (hu.eNorm.pow_const P).aemeasurable (ENNReal.ofReal l ^ P)

/-- **Layer cake** over the dyadic levels `τ 2ᵏ`, on any measure space:
`∫ |u|^Q ≤ τ^{Q−P} ∫ |u|^P + ∑ₖ (τ 2^{k+1})^Q ν{|u| > τ 2ᵏ}`, `0 ≤ P ≤ Q`. -/
theorem lintegral_rpow_le_dyadic {P Q : ℝ} (hP : 0 ≤ P) (hPQ : P ≤ Q) {u : α → ℝ}
    (hu : Measurable u) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ x, ‖u x‖ₑ ^ Q ∂ν ≤ ENNReal.ofReal τ ^ (Q - P) * (∫⁻ x, ‖u x‖ₑ ^ P ∂ν) +
      ∑' k : ℕ, ENNReal.ofReal (τ * 2 ^ (k + 1)) ^ Q * ν {x | τ * 2 ^ k < |u x|} := by
  have hmeas : ∀ k : ℕ, MeasurableSet {x | τ * 2 ^ k < |u x|} := fun k ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hu)
  have hpt : ∀ x, ‖u x‖ₑ ^ Q ≤ ENNReal.ofReal τ ^ (Q - P) * ‖u x‖ₑ ^ P +
      ∑' k : ℕ, {x | τ * 2 ^ k < |u x|}.indicator
        (fun _ ↦ ENNReal.ofReal (τ * 2 ^ (k + 1)) ^ Q) x := by
    intro x
    rw [Real.eNorm_eq_ofReal_abs]
    by_cases hx : |u x| ≤ τ
    · refine le_add_right ?_
      rw [← sub_add_cancel Q P, ENNReal.rpow_add_of_nonneg _ _ (by linarith) hP,
        add_sub_cancel_right]
      gcongr
    · classical
      have hex : ∃ n : ℕ, |u x| ≤ τ * 2 ^ n := by
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|u x| / τ) one_lt_two
        exact ⟨n, ((div_lt_iff₀' hτ).1 hn).le⟩
      obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun h0 ↦ hx (by simpa [h0] using Nat.find_spec hex)
      have hup : |u x| ≤ τ * 2 ^ (k + 1) := hk ▸ Nat.find_spec hex
      have hlow : τ * 2 ^ k < |u x| := not_le.1 (Nat.find_min hex (by omega))
      refine le_add_left (le_trans ?_ (le_tsum _ k))
      rw [Set.indicator_of_mem (show x ∈ {x | τ * 2 ^ k < |u x|} from hlow)]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hup) (by linarith)
  calc ∫⁻ x, ‖u x‖ₑ ^ Q ∂ν ≤ ∫⁻ x, (ENNReal.ofReal τ ^ (Q - P) * ‖u x‖ₑ ^ P +
      ∑' k : ℕ, {x | τ * 2 ^ k < |u x|}.indicator
        (fun _ ↦ ENNReal.ofReal (τ * 2 ^ (k + 1)) ^ Q) x) ∂ν := lintegral_mono hpt
    _ = _ := by
      rw [lintegral_add_left ((hu.eNorm.pow_const P).const_mul _),
        lintegral_const_mul _ (hu.eNorm.pow_const P),
        lintegral_tsum fun k ↦ (measurable_const.indicator (hmeas k)).aemeasurable]
      simp_rw [lintegral_indicator_const (hmeas _)]

/-- **From weak-type bounds on dyadic levels to a strong bound**: if
`(τ 2ᵏ)^Q ν{|g| > τ 2^{k+1}} ≤ B Yₖ^Q` for all `k`, `Q ≥ 1`, then
`∫ |g|^Q ≤ (1 + 2^Q) τ^{Q-1} ∫ |g| + 4^Q B (∑ Yₖ)^Q`. -/
theorem lintegral_enorm_rpow_le_of_dyadic_weak_type {g : α → ℝ}
    (hg : Measurable g) {Q : ℝ} (hQ : 1 ≤ Q) {τ : ℝ} (hτ : 0 < τ) {B : ℝ≥0∞}
    {Y : ℕ → ℝ≥0∞} (hY : ∀ k, ENNReal.ofReal (τ * 2 ^ k) ^ Q * ν {x | τ * 2 ^ (k + 1) < |g x|} ≤
      B * Y k ^ Q) :
    ∫⁻ x, ‖g x‖ₑ ^ Q ∂ν ≤ (1 + 2 ^ Q) * (ENNReal.ofReal τ ^ (Q - 1) * ∫⁻ x, ‖g x‖ₑ ∂ν) +
      4 ^ Q * B * (∑' k, Y k) ^ Q := by
  have hQ0 : 0 < Q := by linarith
  have hdy := lintegral_rpow_le_dyadic (ν := ν) zero_le_one hQ hg hτ
  rw [tsum_eq_zero_add' CompleteLattice.summable] at hdy
  have h0 : ENNReal.ofReal (τ * 2 ^ (0 + 1)) ^ Q * ν {x | τ * 2 ^ 0 < |g x|} ≤
      2 ^ Q * (ENNReal.ofReal τ ^ (Q - 1) * ∫⁻ x, ‖g x‖ₑ ∂ν) := by
    have e : ENNReal.ofReal τ ^ Q = ENNReal.ofReal τ ^ (Q - 1) * ENNReal.ofReal τ ^ (1 : ℝ) := by
      rw [← ENNReal.rpow_add _ _ (by simpa using hτ) ENNReal.ofReal_ne_top, sub_add_cancel]
    rw [zero_add, pow_one, pow_zero, mul_one, mul_comm τ 2, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat, ENNReal.mul_rpow_of_nonneg _ _ hQ0.le, e, mul_assoc, mul_assoc]
    gcongr
    simpa using rpow_mul_meas_lt_le (ν := ν) zero_le_one hg τ
  have h1 (k : ℕ) : ENNReal.ofReal (τ * 2 ^ (k + 1 + 1)) ^ Q * ν {x | τ * 2 ^ (k + 1) < |g x|} ≤
      4 ^ Q * B * Y k ^ Q := by
    rw [show τ * 2 ^ (k + 1 + 1) = 4 * (τ * 2 ^ k) by ring, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.mul_rpow_of_nonneg _ _ hQ0.le, mul_assoc, mul_assoc]
    exact mul_le_mul' le_rfl (hY k)
  calc _ ≤ _ := hdy
    _ ≤ ENNReal.ofReal τ ^ (Q - 1) * ∫⁻ x, ‖g x‖ₑ ^ (1 : ℝ) ∂ν +
          (2 ^ Q * (ENNReal.ofReal τ ^ (Q - 1) * ∫⁻ x, ‖g x‖ₑ ∂ν) +
            ∑' k, 4 ^ Q * B * Y k ^ Q) :=
        add_le_add le_rfl (add_le_add h0 (tsum_le_tsum h1))
    _ ≤ ENNReal.ofReal τ ^ (Q - 1) * ∫⁻ x, ‖g x‖ₑ ∂ν +
          (2 ^ Q * (ENNReal.ofReal τ ^ (Q - 1) * ∫⁻ x, ‖g x‖ₑ ∂ν) +
            4 ^ Q * B * (∑' k, Y k) ^ Q) := by
        simp only [ENNReal.rpow_one, ENNReal.tsum_mul_left]
        gcongr
        exact ENNRealSequence.tsum_rpow_le_rpow_tsum _ hQ
    _ = _ := by ring

end LayerCake

/-! ### Superadditivity and the level-set lemma -/

section Level

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
  {μ : Measure E} {Ω : Set E} {p : ℝ≥0∞} {s : ℝ}

local notation "n" => (Module.finrank ℝ E : ℝ)

variable [OpensMeasurableSpace E] [SecondCountableTopology E]

/-- **Superadditivity of `[·]ᵖ`**: if the increments of the `wₖ` are dominated by those of `u` in
the sense `∑ₖ ‖wₖ x − wₖ y‖ᵖ ≤ ‖u x − u y‖ᵖ`, then
`∑ₖ [wₖ]ᵖ_{W^{s,p}(Ω)} ≤ [u]ᵖ_{W^{s,p}(Ω)}` (`0 < p < ∞`, `u` arbitrary). -/
theorem tsum_fracDiffENorm_rpow_le (hp0 : p ≠ 0) (hp : p ≠ ⊤) {w : ℕ → E → G}
    (hw : ∀ k, AEStronglyMeasurable (w k) (μ.restrict Ω)) {u : E → G'}
    (h : ∀ x y, ∑' k, ‖w k x - w k y‖ₑ ^ p.toReal ≤ ‖u x - u y‖ₑ ^ p.toReal) :
    ∑' k, fracDiffENorm μ Ω p s (w k) ^ p.toReal ≤ fracDiffENorm μ Ω p s u ^ p.toReal := by
  by_cases hu : AEStronglyMeasurable (fracDiffQuot p s u) ((μ.restrict Ω).prod (μ.restrict Ω))
  swap
  · rw [fracDiffENorm_def (g := u), eLpNorm_of_not_aestronglyMeasurable hu,
      ENNReal.top_rpow_of_pos (ENNReal.toReal_pos hp0 hp)]
    exact le_top
  simp only [fun k ↦ fracDiffENorm_rpow_eq_lintegral_prod hp0 hp ((hw k).fracDiffQuot p s),
    fracDiffENorm_rpow_eq_lintegral_prod hp0 hp hu]
  have hm : ∀ k, AEMeasurable (fun z : E × E ↦ ‖w k z.1 - w k z.2‖ₑ ^ p.toReal /
      ‖z.1 - z.2‖ₑ ^ (n + s * p.toReal)) ((μ.restrict Ω).prod (μ.restrict Ω)) := fun k ↦ by
    simpa only [enorm_fracDiffQuot_rpow hp0 hp] using
      ((hw k).fracDiffQuot p s).eNorm.pow_const p.toReal
  rw [← lintegral_tsum hm]
  refine lintegral_mono fun z ↦ ?_
  simp only [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  gcongr
  exact h z.1 z.2

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- **Level-set lemma** (Di Nezza–Palatucci–Valdinoci, Lemma 6.1), for a Haar measure on a
nontrivial finite-dimensional `E`: if `w = c` on `F`, `w = 0` off `S ⊇ F` and `μ S < ∞`, then
`‖c‖ᵖ μ(F) / μ(S)^{sp/n} ≤ (2/μ(B₁))^{1 + sp/n} [w]ᵖ_{W^{s,p}(E)}`, `B₁ = ball 0 1`.
For `x ∈ F` the ball `B(x, ρ)` of measure `2μ(S)` meets the complement of `S` in measure
`≥ μ(S)`, and `‖w x − w y‖ = ‖c‖`, `‖x − y‖ < ρ` there. -/
theorem enorm_rpow_mul_div_le_fracDiffENorm_rpow [Nontrivial E] (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (hs : 0 ≤ s) {w : E → G} {c : G} {F S : Set E} (hF : MeasurableSet F)
    (hS : MeasurableSet S) (hFS : F ⊆ S) (hSt : μ S ≠ ⊤) (hwF : ∀ x ∈ F, w x = c)
    (hwS : ∀ y ∉ S, w y = 0) :
    ‖c‖ₑ ^ p.toReal * (μ F / μ S ^ (s * p.toReal / n)) ≤
      (2 / μ (ball 0 1)) ^ (1 + s * p.toReal / n) * fracDiffENorm μ univ p s w ^ p.toReal := by
  by_cases hw : AEStronglyMeasurable (fracDiffQuot p s w)
      ((μ.restrict univ).prod (μ.restrict univ))
  swap
  · rw [fracDiffENorm_def (g := w), eLpNorm_of_not_aestronglyMeasurable hw,
      ENNReal.top_rpow_of_pos (ENNReal.toReal_pos hp0 hp), ENNReal.mul_top
        (ENNReal.rpow_pos (ENNReal.div_pos two_ne_zero measure_ball_lt_top.ne)
          (ENNReal.div_ne_top ENNReal.ofNat_ne_top (measure_ball_pos μ 0 one_pos).ne')).ne']
    exact le_top
  set P := p.toReal with hPdef
  set σ := s * P / n with hσ
  set g := μ S
  rcases eq_or_ne (μ F) 0 with hF0 | hF0
  · simp [hF0]
  have hP : 0 < P := ENNReal.toReal_pos hp0 hp
  have hg0 : g ≠ 0 := fun h0 ↦ hF0 (measure_mono_null hFS h0)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 Module.finrank_pos
  have hσ0 : 0 ≤ σ := by positivity
  set β := μ (ball (0 : E) 1)
  have hβ0 : β ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hβt : β ≠ ⊤ := measure_ball_lt_top.ne
  set R : ℝ≥0∞ := 2 / β * g with hR
  have hRt : R ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.ofNat_ne_top hβ0) hSt
  have hR0 : R ≠ 0 := mul_ne_zero (ENNReal.div_pos two_ne_zero hβt).ne' hg0
  set ρ : ℝ := R.toReal ^ (1 / n)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (ENNReal.toReal_pos hR0 hRt) _
  have hρn : ENNReal.ofReal (ρ ^ Module.finrank ℝ E) = R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hn.ne',
      Real.rpow_one, ENNReal.ofReal_toReal hRt]
  -- `μ(B(x, ρ) \ S) ≥ μ(S)`
  have hball : ∀ x, g ≤ μ (ball x ρ \ S) := fun x ↦ by
    have h2 : g + g ≤ μ (ball x ρ) := by
      rw [Measure.addHaar_ball_of_pos μ x hρ, hρn, hR, mul_comm (2 / β) g, mul_assoc,
        ENNReal.div_mul_cancel hβ0 hβt, ← two_mul, mul_comm]
    refine ENNReal.le_of_add_le_add_left hSt (h2.trans ?_)
    exact (measure_le_inter_add_sdiff _ _ S).trans
      (by gcongr; exact measure_mono Set.inter_subset_right)
  -- the set `T = {(x, y) : x ∈ F, y ∈ B(x, ρ) \ S}` has measure `≥ μ(S) μ(F)`
  set T : Set (E × E) := {z | z.1 ∈ F ∧ dist z.2 z.1 < ρ ∧ z.2 ∉ S} with hTdef
  have hT : MeasurableSet T :=
    (hF.preimage measurable_fst).inter ((measurableSet_lt (continuous_dist.measurable.comp
      (measurable_snd.prodMk measurable_fst)) measurable_const).inter
        (hS.compl.preimage measurable_snd))
  have hTμ : g * μ F ≤ (μ.prod μ) T := by
    rw [Measure.prod_apply hT, ← lintegral_indicator_const hF]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ F
    · rw [Set.indicator_of_mem hx]
      refine (hball x).trans (measure_mono fun y hy ↦ ?_)
      exact ⟨hx, Metric.mem_ball.1 hy.1, hy.2⟩
    · rw [Set.indicator_of_notMem hx]; exact bot_le
  -- pointwise lower bound of the integrand on `T`
  set c₀ := ‖c‖ₑ ^ P / ENNReal.ofReal ρ ^ (n + s * P) with hc₀
  have hα : 0 ≤ n + s * P := by positivity
  have hI : c₀ * (g * μ F) ≤ fracDiffENorm μ univ p s w ^ P := by
    rw [fracDiffENorm_rpow_eq_lintegral_prod hp0 hp hw, Measure.restrict_univ]
    calc c₀ * (g * μ F) ≤ c₀ * (μ.prod μ) T := by gcongr
      _ = ∫⁻ z, T.indicator (fun _ ↦ c₀) z ∂μ.prod μ := (lintegral_indicator_const hT _).symm
      _ ≤ _ := by
        refine lintegral_mono fun z ↦ ?_
        by_cases hz : z ∈ T
        · rw [Set.indicator_of_mem hz, hwF _ hz.1, hwS _ hz.2.2, sub_zero]
          refine ENNReal.div_le_div_left (ENNReal.rpow_le_rpow ?_ hα) _
          rw [← ofReal_norm, ← dist_eq_norm, dist_comm]
          exact ENNReal.ofReal_le_ofReal hz.2.1.le
        · rw [Set.indicator_of_notMem hz]; exact bot_le
  -- the algebra `c₀ g μ(F) = ‖c‖ᵖ μ(F) / (K g^σ)`, `K = (2/β)^{1+σ}`
  set K := (2 / β) ^ (1 + σ)
  set gσ := g ^ σ
  have hK0 : K ≠ 0 := (ENNReal.rpow_pos (ENNReal.div_pos two_ne_zero hβt)
    (ENNReal.div_ne_top ENNReal.ofNat_ne_top hβ0)).ne'
  have hKt : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.div_ne_top ENNReal.ofNat_ne_top hβ0)
  have hgσ0 : gσ ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hg0) hSt).ne'
  have hgσt : gσ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hσ0 hSt
  have hρα : ENNReal.ofReal ρ ^ (n + s * P) = K * (g * gσ) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hRt, ← ENNReal.rpow_mul,
      show 1 / n * (n + s * P) = 1 + σ by rw [hσ]; field_simp, hR,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.rpow_add _ _ hg0 hSt,
      ENNReal.rpow_one]
  calc ‖c‖ₑ ^ P * (μ F / gσ)
      = (K * K⁻¹) * (g * g⁻¹) * (‖c‖ₑ ^ P * (μ F * gσ⁻¹)) := by
        rw [ENNReal.mul_inv_cancel hK0 hKt, ENNReal.mul_inv_cancel hg0 hSt, div_eq_mul_inv]
        ring
    _ = K * (c₀ * (g * μ F)) := by
        rw [hc₀, hρα, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hK0) (Or.inl hKt),
          ENNReal.mul_inv (Or.inl hg0) (Or.inl hSt)]
        ring
    _ ≤ K * fracDiffENorm μ univ p s w ^ P := by gcongr

end Level

/-! ### The dyadic estimate and the fractional Sobolev inequality -/

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ} {p : ℝ≥0}

local notation "n" => (Module.finrank ℝ E : ℝ)

/-- The ratio `δ` of the dyadic lemma, normalised by `δ^{1−σ} = 2^{−(P+1)}`. -/
private def dyadicRatio (P σ : ℝ) : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (P + 1))⁻¹ ^ (1 - σ)⁻¹

/-- `(2 : ℝ≥0∞) ^ r` is nonzero. -/
private theorem two_rpow_ne_zero (r : ℝ) : (2 : ℝ≥0∞) ^ r ≠ 0 :=
  (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'

/-- `(2 : ℝ≥0∞) ^ r` is finite. -/
private theorem two_rpow_ne_top (r : ℝ) : (2 : ℝ≥0∞) ^ r ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_ne_zero two_ne_zero ENNReal.ofNat_ne_top

/-- `dyadicRatio P σ` is finite. -/
private theorem dyadicRatio_ne_top (P σ : ℝ) : dyadicRatio P σ ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_ne_zero (ENNReal.inv_ne_zero.2 (two_rpow_ne_top _))
    (ENNReal.inv_ne_top.2 (two_rpow_ne_zero _))

/-- `dyadicRatio P σ` is nonzero. -/
private theorem dyadicRatio_ne_zero (P σ : ℝ) : dyadicRatio P σ ≠ 0 :=
  (ENNReal.rpow_pos (ENNReal.inv_pos.2 (two_rpow_ne_top _))
    (ENNReal.inv_ne_top.2 (two_rpow_ne_zero _))).ne'

variable (μ) in
/-- The constant `K = 2^P δ^{−σ} (2/μ(B₁))^{1+σ}` of the dyadic recursion, `σ = sP/n`. -/
private def dyadicConst (s P : ℝ) : ℝ≥0∞ :=
  2 ^ P * (dyadicRatio P (s * P / n) ^ (s * P / n))⁻¹ * (2 / μ (ball 0 1)) ^ (1 + s * P / n)

omit [μ.IsAddHaarMeasure] in
/-- `2 / μ (ball (0 : E) 1)` is nonzero. -/
private theorem two_div_measure_ball_ne_zero [IsFiniteMeasureOnCompacts μ] :
    2 / μ (ball (0 : E) 1) ≠ 0 :=
  (ENNReal.div_pos two_ne_zero measure_ball_lt_top.ne).ne'

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- `2 / μ (ball (0 : E) 1)` is finite. -/
private theorem two_div_measure_ball_ne_top [μ.IsOpenPosMeasure] : 2 / μ (ball (0 : E) 1) ≠ ⊤ :=
  ENNReal.div_ne_top ENNReal.ofNat_ne_top (measure_ball_pos μ 0 one_pos).ne'

omit [μ.IsAddHaarMeasure] in
/-- `dyadicConst μ s P` is nonzero. -/
private theorem dyadicConst_ne_zero [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (s P : ℝ) : dyadicConst μ s P ≠ 0 :=
  mul_ne_zero (mul_ne_zero (two_rpow_ne_zero _) (ENNReal.inv_ne_zero.2
    (ENNReal.rpow_ne_top_of_ne_zero (dyadicRatio_ne_zero _ _) (dyadicRatio_ne_top _ _))))
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 two_div_measure_ball_ne_zero)
      two_div_measure_ball_ne_top).ne'

omit [μ.IsAddHaarMeasure] in
/-- `dyadicConst μ s P` is finite. -/
private theorem dyadicConst_ne_top [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (s P : ℝ) : dyadicConst μ s P ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (two_rpow_ne_top _) (ENNReal.inv_ne_top.2
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 (dyadicRatio_ne_zero _ _))
      (dyadicRatio_ne_top _ _)).ne'))
    (ENNReal.rpow_ne_top_of_ne_zero two_div_measure_ball_ne_zero two_div_measure_ball_ne_top)

variable (μ) in
/-- The **constant of the fractional Sobolev inequality**
(`eLpNorm_le_fracSobolevConst_mul_fracDiffENorm`): `C = 2 (2K)^{1/p}` with
`K = 2^p δ^{−σ} (2/μ(B₁))^{1+σ}`, `σ = sp/n`, `δ^{1−σ} = 2^{−(p+1)}` and `B₁ = ball 0 1`. It
depends only on the Haar measure `μ` (through `μ(B₁)` and `n = dim E`), on `s` and on `p`. -/
def fracSobolevConst (s : ℝ) (p : ℝ≥0) : ℝ≥0 :=
  (2 * (2 * dyadicConst μ s p) ^ (1 / (p : ℝ))).toNNReal

/-- `(fracSobolevConst μ s p : ℝ≥0∞)` equals `2 * (2 * dyadicConst μ s p) ^ (1 / (p : ℝ))`. -/
private theorem coe_fracSobolevConst :
    (fracSobolevConst μ s p : ℝ≥0∞) = 2 * (2 * dyadicConst μ s p) ^ (1 / (p : ℝ)) :=
  ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero (mul_ne_zero two_ne_zero (dyadicConst_ne_zero _ _))
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (dyadicConst_ne_top _ _))))

/-- The constant of the fractional Sobolev inequality is positive. -/
theorem fracSobolevConst_pos : 0 < fracSobolevConst μ s p := by
  rw [← ENNReal.coe_pos, coe_fracSobolevConst]
  exact pos_iff_ne_zero.2 (mul_ne_zero two_ne_zero (ENNReal.rpow_pos
    (pos_iff_ne_zero.2 (mul_ne_zero two_ne_zero (dyadicConst_ne_zero _ _)))
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (dyadicConst_ne_top _ _))).ne')

variable [BorelSpace E]

/-- **Pointwise estimate** behind the fractional Sobolev inequality: for `1 ≤ p < ∞`, `s > 0`,
`σ = sp/n`, `1 ≤ q < ∞` with `p + qσ = q`, a function `v ∈ L^q(E; F)` with `‖v‖_{L^q} ≠ 0` and
every `x`,
`‖v x‖^q ≤ 2^q μ(B₁)^{-(1+σ)} ‖v‖_{L^q}^{qσ} ∫ ‖v x - v y‖ᵖ / ‖x - y‖^{n+sp} dμ(y)`.
The average of `v` over the ball `B` about `x` with `μ(B)^{1/q} = 2 ‖v‖_{L^q} / ‖v x‖` is at most
`‖v x‖ / 2`. -/
private theorem enorm_rpow_le_mul_lintegral [Nontrivial E] [CompleteSpace F] {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hs : 0 < s) (hq : 1 ≤ q) (hq' : q ≠ ⊤) {σ : ℝ}
    (hσ : σ = s * p.toReal / n) (hpq : p.toReal + q.toReal * σ = q.toReal) {v : E → F}
    (hv : MemLp v q μ) (hN : eLpNorm v q μ ≠ 0) (x : E) :
    ‖v x‖ₑ ^ q.toReal ≤ 2 ^ q.toReal * (μ (ball 0 1))⁻¹ ^ (1 + σ) *
      eLpNorm v q μ ^ (q.toReal * σ) *
        ∫⁻ y, ‖v x - v y‖ₑ ^ p.toReal / ‖x - y‖ₑ ^ (n + s * p.toReal) ∂μ := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  have hQ : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq'
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 Module.finrank_pos
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  rcases eq_or_ne ‖v x‖ₑ 0 with ha | ha
  · simp [ha, ENNReal.zero_rpow_of_pos hQ]
  have ha' : ‖v x‖ₑ ≠ ⊤ := eNorm_ne_top
  set a := ‖v x‖ₑ
  set N := eLpNorm v q μ
  have hN' : N ≠ ⊤ := hv.eLpNorm_ne_top
  set β := μ (ball (0 : E) 1)
  have hβ : β ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hβ' : β ≠ ⊤ := measure_ball_lt_top.ne
  set t := 2 * N / a
  have ht : t ≠ 0 := (ENNReal.div_pos (mul_ne_zero two_ne_zero hN) ha').ne'
  have ht' : t ≠ ⊤ := ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hN') ha
  have hta : t * a = 2 * N := ENNReal.div_mul_cancel ha ha'
  set m := t ^ q.toReal
  have hm : m ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 ht) ht').ne'
  have hm' : m ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hQ.le ht'
  have hmβ : m / β ≠ ⊤ := ENNReal.div_ne_top hm' hβ
  -- the ball about `x` of measure `m`
  set R := (m / β).toReal ^ (1 / n)
  have hR : 0 < R :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos (ENNReal.div_pos hm hβ').ne' hmβ) _
  have hRm : ENNReal.ofReal R = (m / β) ^ (1 / n) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hmβ]
  have hB : μ (ball x R) = m := by
    rw [Measure.addHaar_ball_of_pos μ x hR, ENNReal.ofReal_pow hR.le, hRm,
      ← ENNReal.rpow_mul_natCast, one_div_mul_cancel hn.ne', ENNReal.rpow_one,
      ENNReal.div_mul_cancel hβ hβ']
  have hint : IntegrableOn v (ball x R) μ :=
    (hv.locallyIntegrable hq).integrableOn_isCompact (isCompact_closedBall x R) |>.mono_set
      ball_subset_closedBall
  have hav : ‖⨍ y in ball x R, v y ∂μ‖ₑ ≤ a / 2 := by
    refine (enorm_setAverage_le_eLpNorm (subset_univ _) (hB ▸ hm) (hB ▸ hm')
      hint hq hq').trans_eq ?_
    rw [hB, Measure.restrict_univ, ENNReal.inv_rpow, ENNReal.rpow_rpow_inv hQ.ne', mul_comm,
      ← div_eq_mul_inv, ENNReal.div_eq_div_iff two_ne_zero ENNReal.ofNat_ne_top ht ht', ← hta]
  have hA : a ≤ 2 * ‖v x - ⨍ y in ball x R, v y ∂μ‖ₑ := by
    rw [← ENNReal.div_le_iff' two_ne_zero ENNReal.ofNat_ne_top, ← ENNReal.sub_half ha',
      tsub_le_iff_right]
    exact (by simpa using eNorm_add_le (v x - ⨍ y in ball x R, v y ∂μ) (⨍ y in ball x R, v y ∂μ) :
      a ≤ _).trans
      (add_le_add le_rfl hav)
  have hA' := enorm_sub_setAverage_rpow_le_mul_lintegral (s := s) (Ω := univ) hp hp'
    (by positivity) measurableSet_ball (subset_univ _) (hB ▸ hm) (hB ▸ hm') hint (x := x) (R := R)
    fun z hz ↦ by rw [← dist_eq_norm, dist_comm]; exact (mem_ball.1 hz).le
  have hmσ : m⁻¹ * ENNReal.ofReal R ^ (n + s * p.toReal) = β⁻¹ ^ (1 + σ) * m ^ σ := by
    rw [hRm, ← ENNReal.rpow_mul, show 1 / n * (n + s * p.toReal) = 1 + σ by rw [hσ]; field_simp,
      div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.rpow_add _ _ hm hm',
      ENNReal.rpow_one, ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hm hm', one_mul, mul_comm]
  rw [hB, hmσ, Measure.restrict_univ] at hA'
  set U := ∫⁻ y, ‖v x - v y‖ₑ ^ p.toReal / ‖x - y‖ₑ ^ (n + s * p.toReal) ∂μ
  calc a ^ q.toReal = a ^ p.toReal * a ^ (q.toReal * σ) := by
        rw [← ENNReal.rpow_add _ _ ha ha', hpq]
    _ ≤ (2 ^ p.toReal * (β⁻¹ ^ (1 + σ) * m ^ σ * U)) * a ^ (q.toReal * σ) := by
        gcongr
        refine (ENNReal.rpow_le_rpow hA hP.le).trans ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le]
        gcongr
    _ = 2 ^ p.toReal * β⁻¹ ^ (1 + σ) * (t * a) ^ (q.toReal * σ) * U := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.rpow_mul t]
        ring
    _ = _ := by
        rw [hta, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← congrArg (2 ^ ·) hpq,
          ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
        ring

/-- The fractional Sobolev inequality for `v ∈ Lᵖ ∩ L^q`, in the notation of
`enorm_rpow_le_mul_lintegral`: `‖v‖_{L^q} ≤ (2^q μ(B₁)^{-(1+σ)})^{1/p} [v]_{W^{s,p}(E)}`. -/
private theorem eLpNorm_le_rpow_mul_fracDiffENorm [Nontrivial E] [CompleteSpace F]
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hs : 0 < s) (hq : 1 ≤ q) (hq' : q ≠ ⊤) {σ : ℝ}
    (hσ : σ = s * p.toReal / n) (hpq : p.toReal + q.toReal * σ = q.toReal) {v : E → F}
    (hv : MemLp v q μ) :
    eLpNorm v q μ ≤ (2 ^ q.toReal * (μ (ball 0 1))⁻¹ ^ (1 + σ)) ^ (1 / p.toReal) *
      fracDiffENorm μ univ p s v := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  rcases eq_or_ne (eLpNorm v q μ) 0 with hN | hN
  · simp [hN]
  have hm := hv.aestronglyMeasurable
  rw [← Measure.restrict_univ (μ := μ)] at hm
  have hm₂ := (hm.fracDiffQuot p s).eNorm.pow_const p.toReal
  simp only [enorm_fracDiffQuot_rpow hp0 hp'] at hm₂
  have hβ : (μ (ball (0 : E) 1))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (measure_ball_pos μ 0 one_pos).ne'
  have hNσ : eLpNorm v q μ ^ (q.toReal * σ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hv.eLpNorm_ne_top
  have h := lintegral_mono (μ := μ)
    (enorm_rpow_le_mul_lintegral hp hp' hs hq hq' hσ hpq hv hN)
  rw [← eLpNorm_rpow_toReal_eq_lintegral hq0 hq' hv.aestronglyMeasurable,
    lintegral_const_mul' _ _ (by finiteness), ← congrArg (eLpNorm v q μ ^ ·) hpq,
    ENNReal.rpow_add _ _ hN hv.eLpNorm_ne_top, mul_right_comm] at h
  rw [← ENNReal.rpow_le_rpow_iff hP, ENNReal.mul_rpow_of_nonneg _ _ hP.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hP.ne', ENNReal.rpow_one,
    fracDiffENorm_rpow_eq_lintegral_prod hp0 hp' (hm.fracDiffQuot _ _), lintegral_prod _ hm₂,
    Measure.restrict_univ]
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.2 hN)
    hv.eLpNorm_ne_top).ne' hNσ).1 h

omit [BorelSpace E] in
/-- Comparison with the constant of the fractional Sobolev inequality: for `p + qσ = q`,
`σ = sp/n`, `(2^q μ(B₁)^{-(1+σ)})^{1/p} ≤ fracSobolevConst μ s p`. -/
private theorem rpow_le_fracSobolevConst (hp : 1 ≤ p) (hs : 0 < s) {q σ : ℝ}
    (hσ : σ = s * p / n) (hσ1 : σ < 1) (hpq : p + q * σ = q) :
    (2 ^ q * (μ (ball 0 1))⁻¹ ^ (1 + σ)) ^ (1 / (p : ℝ)) ≤ fracSobolevConst μ s p := by
  have hP : (0 : ℝ) < p := zero_lt_one.trans_le (by exact_mod_cast hp)
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hδ : (dyadicRatio p σ ^ σ)⁻¹ = 2 ^ ((p + 1) * (1 - σ)⁻¹ * σ) := by
    rw [dyadicRatio, ← ENNReal.rpow_mul, ENNReal.inv_rpow, inv_inv, ← ENNReal.rpow_mul, mul_assoc]
  have hq : q = p + p * (1 - σ)⁻¹ * σ := by
    have : 1 - σ ≠ 0 := by linarith
    field_simp
    linear_combination -hpq
  rw [coe_fracSobolevConst, ← ENNReal.rpow_le_rpow_iff hP, ENNReal.mul_rpow_of_nonneg _ _ hP.le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hP.ne', ENNReal.rpow_one,
    ENNReal.rpow_one, dyadicConst, ← hσ, hδ, hq,
    ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, mul_assoc]
  have h1 : 0 ≤ (1 - σ)⁻¹ * σ := mul_nonneg (inv_nonneg.2 (by linarith)) hσ0
  refine mul_le_mul' le_rfl ?_
  calc _ ≤ 1 * (1 * 2 ^ ((p + 1) * (1 - σ)⁻¹ * σ) * (2 / μ (ball 0 1)) ^ (1 + σ)) := by
        rw [one_mul, one_mul]
        refine mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le one_le_two
          (by rw [mul_assoc, mul_assoc]; nlinarith)) (ENNReal.rpow_le_rpow ?_ (by linarith))
        rw [div_eq_mul_inv]
        exact le_mul_of_one_le_left' one_le_two
    _ ≤ _ := by
        gcongr
        · exact one_le_two
        · exact ENNReal.one_le_rpow one_le_two hP

/-- **Fractional Sobolev inequality** (Di Nezza–Palatucci–Valdinoci, Thm 6.5): for a Haar
measure `μ` on `E`, `n = dim E`, `1 ≤ p`, `0 < s` with `sp < n` and `p*_s = np/(n − sp)`,
`‖u‖_{L^{p*_s}(E)} ≤ C [u]_{W^{s,p}(E)}` for every `u ∈ Lᵖ(E; F)`, with
`C = fracSobolevConst μ s p` depending only on `μ`, `s` and `p`. -/
theorem eLpNorm_le_fracSobolevConst_mul_fracDiffENorm (hp : 1 ≤ p) (hs : 0 < s)
    (hsp : s * p < Module.finrank ℝ E) {u : E → F} (hu : MemLp u p μ) :
    eLpNorm u (fracSobolevConjugate (Module.finrank ℝ E) s p) μ ≤
      fracSobolevConst μ s p * fracDiffENorm μ univ p s u := by
  have hn : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hsp
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact_mod_cast hn)
  have hP : (0 : ℝ) < p := zero_lt_one.trans_le (by exact_mod_cast hp)
  have hp' : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  set q : ℝ≥0∞ := (fracSobolevConjugate (Module.finrank ℝ E) s p : ℝ≥0∞) with hq
  have hpq : (p : ℝ≥0∞) ≤ q := ENNReal.coe_le_coe.2 (le_fracSobolevConjugate hs.le hsp)
  have hσ1 : s * p / n < 1 := (div_lt_one hn).2 hsp
  have hσ : (p : ℝ) + q.toReal * (s * p / n) = q.toReal := by
    have e : q.toReal * (n - s * p) = n * p := by
      rw [hq, ENNReal.coe_toReal, coe_fracSobolevConjugate hsp, div_mul_cancel₀ _ (by linarith)]
    field_simp
    linear_combination -e
  -- the truncations `min ‖u‖ k` lie in `Lᵖ ∩ L^∞`
  set v : ℕ → E → ℝ := fun k x ↦ min ‖u x‖ k
  have hvm (k : ℕ) : AEStronglyMeasurable (v k) μ :=
    hu.aestronglyMeasurable.norm.inf aestronglyMeasurable_const
  have hvn (k : ℕ) (x : E) : ‖v k x‖ = min ‖u x‖ k := Real.norm_of_nonneg (by positivity)
  have hvq (k : ℕ) : MemLp (v k) q μ := by
    refine (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le (hp'.trans hpq))).2
      ((Inequalities.eLpNorm_le_add_of_le_of_le (hvm k) (zero_lt_one.trans_le hp').ne'
        hpq le_top).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))
    · exact (eLpNorm_mono (hvm k) fun x ↦ (hvn k x).trans_le (min_le_left _ _)).trans_lt
        hu.eLpNorm_lt_top
    · exact (memLp_top_of_bound (hvm k) k (ae_of_all _ fun x ↦
        (hvn k x).trans_le (min_le_right _ _))).eLpNorm_lt_top
  have hvs (k : ℕ) : fracDiffENorm μ univ p s (v k) ≤ fracDiffENorm μ univ p s u := by
    simpa using fracDiffENorm_le_mul_of_norm_sub_le (μ := μ) (Ω := univ) (p := p) (s := s) (C := 1)
      (f := v k) (g := u) ((by simpa using hvm k : AEStronglyMeasurable (v k)
        (μ.restrict univ)).fracDiffQuot p s) fun x y ↦ by
          rw [NNReal.coe_one, one_mul, Real.norm_eq_abs]
          exact (abs_min_sub_min_le_max _ _ _ _).trans (by simpa using abs_norm_sub_norm_le _ _)
  have hvk (k : ℕ) : eLpNorm (v k) q μ ≤ fracSobolevConst μ s p * fracDiffENorm μ univ p s u := by
    refine (eLpNorm_le_rpow_mul_fracDiffENorm hp' ENNReal.coe_ne_top hs (hp'.trans hpq)
      ENNReal.coe_ne_top rfl hσ (hvq k)).trans ?_
    exact mul_le_mul' (rpow_le_fracSobolevConst hp hs rfl hσ1 hσ) (hvs k)
  rw [← eLpNorm_norm _ hu.aestronglyMeasurable]
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hvm _ hu.aestronglyMeasurable.norm (ae_of_all _ fun x ↦
    ?_)).trans (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
  · obtain ⟨K, hK⟩ := exists_nat_ge ‖u x‖
    exact tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦
      min_eq_left (hK.trans (by exact_mod_cast hk))
  · obtain ⟨k, hk⟩ := hb.exists
    exact hk.trans (hvk k)

/-- **Embedding `W^{s,p}(E) ⊂ L^q(E)`, `p ≤ q ≤ p*_s`**, in seminorm form
(Di Nezza–Palatucci–Valdinoci, Cor 6.6): for `u ∈ Lᵖ(E; F)`,
`‖u‖_{L^q} ≤ ‖u‖_{Lᵖ} + C [u]_{W^{s,p}(E)}` with `C = fracSobolevConst μ s p`. -/
theorem eLpNorm_le_eLpNorm_add_fracSobolevConst_mul_fracDiffENorm (hp : 1 ≤ p) (hs : 0 < s)
    (hsp : s * p < Module.finrank ℝ E) {q : ℝ≥0∞} (hpq : (p : ℝ≥0∞) ≤ q)
    (hq : q ≤ fracSobolevConjugate (Module.finrank ℝ E) s p) {u : E → F} (hu : MemLp u p μ) :
    eLpNorm u q μ ≤ eLpNorm u p μ + fracSobolevConst μ s p * fracDiffENorm μ univ p s u := by
  exact (Inequalities.eLpNorm_le_add_of_le_of_le hu.aestronglyMeasurable
    (ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le hp).ne') hpq hq).trans
    (add_le_add le_rfl (eLpNorm_le_fracSobolevConst_mul_fracDiffENorm hp hs hsp hu))

end Main

end PDEResLib
