import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.CrossExponent
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Extension.Lipschitz
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.HigherOrder
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.ContDiff
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Extension.LipschitzDomainSpace

/-!
# Hölder continuity up to the boundary: `W^{k,p}(Ω) ⊂ C^{0,α}` on bounded Lipschitz domains

Let `E` be a finite-dimensional real inner-product space of dimension `n` with an additive Haar
measure `μ`, `F` a Banach space and `Ω ⊆ E` a bounded open set with Lipschitz boundary. This file
proves Morrey's embedding up to the boundary, with the sharp exponent:

* `W^{1,p}(Ω) ⊂ C^{0,1-n/p}`, `n < p < ∞`: every `u ∈ W^{1,p}(Ω; F)` agrees a.e. on `Ω` with a
  function `g : E → F` which is Hölder continuous of exponent `1 - n/p` on all of `E`, with Hölder
  constant and sup norm at most `C ‖u‖_{W^{1,p}(Ω)}`;
* `W^{k,p}(Ω) ⊂ C^{0,α}` for `0 < α < 1` with `α ≤ k - n/p` (the endpoint included), `1 ≤ p < ∞`;
* `W^{k,p}(Ω) ⊂ C^{i,γ}(Ω̄)` for `i < k`, `0 < γ < 1`, `γ ≤ k - i - n/p`: a `Cⁱ(Ω)` representative
  whose derivatives up to order `i` are bounded on `Ω` and `γ`-Hölder on `Ω`, with constants
  `C ‖u‖_{W^{k,p}(Ω)}` (the general Sobolev embedding `W^{k,p}(Ω) ⊂ C^{k-⌊n/p⌋-1,γ}(Ω̄)`);
* continuous representatives for `kp > n` (`H^k(Ω) ⊂ C⁰` for `2k > n`) and for the fractional
  spaces `W^{t,p}(Ω)`, `tp > n`.

## Main results

* `HolderWith.of_le_of_norm_le`: a bounded `r`-Hölder function is `s`-Hölder for `s ≤ r`.
* `HasLipschitzBoundary.exists_holderWith_ae_eq_enorm`: **Morrey's embedding up to the
  boundary**, sharp exponent `1 - n/p`.
* `HasLipschitzBoundary.exists_holderWith_ae_eq_enorm_higherOrder`: `W^{k,p}(Ω) ⊂ C^{0,α}`,
  `α ≤ k - n/p`; seminorm forms `HasLipschitzBoundary.exists_fracDiffENorm_top_le_enorm` and
  `HasLipschitzBoundary.exists_fracDiffENorm_top_le_enorm_of_lt` (`0 ≤ α < k - n/p`, `α < 1`);
  membership forms `MemWkp.exists_holderWith_ae_eq_of_hasLipschitzBoundary` and
  `MemWkp.exists_continuous_ae_eq_of_hasLipschitzBoundary` (`kp > n`).
* `HasLipschitzBoundary.exists_contDiffOn_holder`: the `C^{i,γ}(Ω̄)` representative.
* `MemWsp.exists_holderOnWith_closure_ae_eq_of_hasLipschitzBoundary`,
  `MemWsp.exists_holderWith_ae_eq_of_hasLipschitzBoundary` (real values): `W^{t,p}(Ω) ⊂ C^{0,α}`
  for `α < t - n/p`, `α < 1`.

## Implementation notes

* Domain hypothesis: Lipschitz boundary. The cone condition does not suffice (on a slit disk a
  `W^{1,p}` function may jump across the slit). The proofs go through the `W^{1,p}` extension
  operator (`WkpSpace.exists_extension_of_hasLipschitzBoundary`) and Morrey's inequality on `E`
  (`MemWkp.exists_holderWith_ae_eq`), so the representatives are Hölder on all of `E`.
* Higher order: `W^{k,p}(Ω) ⊂ W^{1,q}(Ω)` with `1 - n/q = α` (`q ≤ p`, or the subcritical or
  critical cone embedding of `Sobolev/Embeddings/Cone/HigherOrder.lean`); the endpoint
  `α = k - n/p > 1 - n/p` uses the critical embedding, which needs `p > 1` (automatic there).
* The constants come from closed graph theorems and are not explicit.
-/

open MeasureTheory Set Module TopologicalSpace Filter
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-- **Lowering the Hölder exponent of a bounded function**: if `f` is `HolderWith C r` and
`‖f x‖ ≤ M` for all `x`, then `f` is `HolderWith (max C (2 M)) s` for every `s ≤ r`. -/
theorem _root_.HolderWith.of_le_of_norm_le {X G : Type*} [PseudoEMetricSpace X]
    [SeminormedAddCommGroup G] {f : X → G} {C M r s : ℝ≥0} (hf : HolderWith C r f)
    (hM : ∀ x, ‖f x‖ ≤ M) (hsr : s ≤ r) : HolderWith (max C (2 * M)) s f := by
  intro x y
  have hM' : ∀ z, ‖f z‖ₑ ≤ M := fun z ↦ by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_of_le_toReal (by simpa using hM z)
  rcases le_or_gt (edist x y) 1 with h | h
  · calc edist (f x) (f y) ≤ C * edist x y ^ (r : ℝ) := hf x y
      _ ≤ max C (2 * M) * edist x y ^ (s : ℝ) :=
          mul_le_mul' (by exact_mod_cast le_max_left C (2 * M))
            (ENNReal.rpow_le_rpow_of_exponent_ge h (by exact_mod_cast hsr))
  · have h1 : 1 ≤ edist x y ^ (s : ℝ) := by
      rcases eq_or_ne s 0 with hs | hs
      · rw [hs, NNReal.coe_zero, ENNReal.rpow_zero]
      · exact ENNReal.one_le_rpow h.le (by exact_mod_cast pos_iff_ne_zero.2 hs)
    calc edist (f x) (f y) ≤ ↑(2 * M) := by
          rw [eDist_eq_eNorm_sub, two_mul, ENNReal.coe_add]
          exact eNorm_sub_le.trans (add_le_add (hM' x) (hM' y))
      _ ≤ max C (2 * M) * edist x y ^ (s : ℝ) := by
          rw [← mul_one (↑(2 * M) : ℝ≥0∞)]
          exact mul_le_mul' (by exact_mod_cast le_max_right C (2 * M)) h1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞}

local notation "n" => (finrank ℝ E : ℝ)

/-! ### Morrey's embedding up to the boundary -/

/-- **Morrey's embedding `W^{1,p}(Ω) ⊂ C^{0,1-n/p}` on bounded Lipschitz domains**, with the sharp
exponent: for `Ω` bounded and open with Lipschitz boundary and `n < p < ∞`, there is `C` such that
every `u ∈ W^{1,p}(Ω; F)` agrees a.e. on `Ω` with a function `g : E → F` which is Hölder of
exponent `1 - n/p` on all of `E` with constant `C ‖u‖_{W^{1,p}(Ω)}` and bounded by
`C ‖u‖_{W^{1,p}(Ω)}`. -/
theorem HasLipschitzBoundary.exists_holderWith_ae_eq_enorm (hL : HasLipschitzBoundary (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hnp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ C : ℝ≥0, ∀ u : WkpSpace μ Ω p 1 F, ∃ g : E → F, g =ᵐ[μ.restrict Ω] u ∧
      HolderWith (C * ‖u‖₊) (1 - n / p.toReal).toNNReal g ∧ ∀ x, ‖g x‖ ≤ C * ‖u‖ := by
  obtain ⟨T, K₀, -, -, hT⟩ := WkpSpace.exists_extension_of_hasLipschitzBoundary (μ := μ) (p := p)
    (F := F) hL hb isOpen_univ (subset_univ _)
  set B : ℝ≥0∞ := μ (Metric.ball (0 : E) 1) ^ (-(1 / p.toReal))
  set c : ℝ≥0∞ := ENNReal.ofReal (1 - n / p.toReal)⁻¹
  have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero (Metric.measure_ball_pos μ 0 one_pos).ne'
    measure_ball_lt_top.ne
  set K : ℝ≥0∞ := (3 * B * c + B * (1 + c)) * ‖T‖ₑ
  have hK : K ≠ ⊤ := by finiteness
  refine ⟨K.toNNReal, fun u ↦ ?_⟩
  set v := T u
  obtain ⟨g, hgv, hgH, hgB⟩ := v.memWkp.exists_holderWith_ae_eq Fact.out hp hnp
  have hv0 : eLpNorm (v : E → F) p μ ≤ ‖T‖ₑ * ‖u‖ₑ := by
    have h := WkpSpace.homogeneousWkpENorm_le_enorm v (Nat.zero_le 1)
    rw [homogeneousWkpENorm_zero_order] at h
    exact (eLpNorm_mono_measure _ (restrict_top_eq μ).ge).trans (h.trans (T.le_opENorm u))
  have hv1 : eLpNorm (weakIteratedFDeriv μ ⊤ 1 (v : E → F)) p μ ≤ ‖T‖ₑ * ‖u‖ₑ :=
    (eLpNorm_mono_measure _ (restrict_top_eq μ).ge).trans
      ((WkpSpace.eLpNorm_weakIteratedFDeriv_le_enorm v le_rfl).trans (T.le_opENorm u))
  have hKu : ((K.toNNReal * ‖u‖₊ : ℝ≥0) : ℝ≥0∞) = 3 * B * c * (‖T‖ₑ * ‖u‖ₑ) +
      B * (‖T‖ₑ * ‖u‖ₑ + c * (‖T‖ₑ * ‖u‖ₑ)) := by
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hK, ← eNorm_eq_nnNorm]
    ring
  refine ⟨g, ?_, hgH.mono (ENNReal.coe_le_coe.1 (ENNReal.coe_toNNReal_le_self.trans ?_)),
    fun x ↦ ?_⟩
  · have h1 := WkpSpace.coeFn_restrict (μ := μ) (p := p) (k := 1) (F := F)
      (le_top : Ω ≤ ⊤) v
    rw [(hT u).1] at h1
    exact EventuallyEq.trans (ae_restrict_of_ae hgv) h1.symm
  · rw [hKu]
    exact (mul_le_mul' le_rfl hv1).trans le_self_add
  · have h : ‖g x‖ₑ ≤ ((K.toNNReal * ‖u‖₊ : ℝ≥0) : ℝ≥0∞) := by
      rw [hKu]
      refine (hgB x).trans (le_trans ?_ le_add_self)
      gcongr
    exact_mod_cast (show ‖g x‖₊ ≤ K.toNNReal * ‖u‖₊ by exact_mod_cast h)

/-! ### Higher order -/

/-- **The exponent of the Morrey step**: on a bounded cone domain, for `1 ≤ p < ∞`, `k ≥ 1` and
`0 < α < 1` with `α ≤ k - n/p`, there is `n < q < ∞` with `α ≤ 1 - n/q` and
`W^{k,p}(Ω) ⊂ W^{1,q}(Ω)`. -/
private theorem exists_exponent_memWkp_one (hΩ : HasConeCondition (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ} (hk : 1 ≤ k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hαk : α ≤ k - n / p.toReal) :
    ∃ q : ℝ≥0∞, 1 ≤ q ∧ q ≠ ⊤ ∧ (finrank ℝ E : ℝ≥0∞) < q ∧ α ≤ 1 - n / q.toReal ∧
      ∀ ⦃f : E → F⦄, MemWkp μ Ω p k f → MemWkp μ Ω q 1 f := by
  lift p to ℝ≥0 using hp
  rw [ENNReal.coe_toReal] at hαk
  have hp1' : 1 ≤ p := by exact_mod_cast hp1
  have hp0 : (0 : ℝ) < p := by positivity
  rcases le_or_gt α (1 - n / p) with ha | ha
  · refine ⟨p, hp1, ENNReal.coe_ne_top, ?_, by simpa using ha, fun f hf ↦ hf.of_le hk⟩
    have h : n < p := (div_lt_one hp0).1 (by linarith)
    exact_mod_cast h
  have hn : (1 : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_div, sub_zero] at ha
      exact absurd hα1 ha.not_gt
    · exact_mod_cast h0
  have hn0 : (0 : ℝ) < n := by linarith
  -- the exponent `q = n / (1 - α)`
  set q : ℝ≥0 := (n / (1 - α)).toNNReal
  have hα : 0 < 1 - α := by linarith
  have hqn : (q : ℝ) = n / (1 - α) := Real.coe_toNNReal _ (by positivity)
  have hqx : (q : ℝ)⁻¹ = (1 - α) / n := by rw [hqn, inv_div]
  have hnq : n < q := by rw [hqn, lt_div_iff₀ hα]; nlinarith
  have hq1 : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast (show (1 : ℝ) ≤ q by linarith)
  refine ⟨q, hq1, ENNReal.coe_ne_top, by exact_mod_cast hnq, ?_, fun f hf ↦ ?_⟩
  · rw [ENNReal.coe_toReal, div_eq_mul_inv, hqx, mul_div_cancel₀ _ hn0.ne', sub_sub_cancel]
  rcases hαk.lt_or_eq with hlt | heq
  · refine hf.memWkp_of_hasConeCondition hΩ hb hp1 ENNReal.coe_ne_top hk hq1 (.inr ?_)
    rw [ENNReal.coe_toReal, ENNReal.coe_toReal, hqx, Nat.cast_one, lt_div_iff₀ hn0, sub_mul,
      div_mul_cancel₀ _ hn0.ne', inv_mul_eq_div]
    linarith
  -- the endpoint `α = k - n/p`: the critical embedding, `p > 1`
  have hp1'' : 1 < p := by
    refine hp1'.lt_of_ne' fun h1 ↦ ?_
    rw [h1, NNReal.coe_one, div_one] at heq
    have h₁ : (finrank ℝ E : ℝ) < k := by linarith
    have h₂ : (k : ℝ) < finrank ℝ E + 1 := by linarith
    norm_cast at h₁ h₂
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hcrit : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - m / n := by
    rw [hqx, heq]
    push_cast
    field_simp
    ring
  refine hf.memWkp_of_hasConeCondition_critical hΩ hp1'' ?_ hcrit
  have h1 : 0 < (q : ℝ)⁻¹ := by rw [hqx]; positivity
  rwa [hcrit, sub_pos, div_lt_iff₀ hn0, ← div_eq_inv_mul, lt_div_iff₀ hp0] at h1

/-- **`W^{k,p}(Ω) ⊂ C^{0,α}` on bounded Lipschitz domains**, `k ≥ 1`, `1 ≤ p < ∞`, `0 < α < 1`,
`α ≤ k - n/p` (the endpoint included): there is `C` such that every `u ∈ W^{k,p}(Ω; F)` agrees
a.e. on `Ω` with a function `g : E → F` which is `α`-Hölder on all of `E` with constant
`C ‖u‖_{W^{k,p}(Ω)}` and bounded by `C ‖u‖_{W^{k,p}(Ω)}`. -/
theorem HasLipschitzBoundary.exists_holderWith_ae_eq_enorm_higherOrder [Nontrivial E]
    (hL : HasLipschitzBoundary (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E))
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (hαk : (α : ℝ) ≤ k - n / p.toReal) :
    ∃ C : ℝ≥0, ∀ u : WkpSpace μ Ω p k F, ∃ g : E → F, g =ᵐ[μ.restrict Ω] u ∧
      HolderWith (C * ‖u‖₊) α g ∧ ∀ x, ‖g x‖ ≤ C * ‖u‖ := by
  obtain ⟨q, hq1, hqt, hnq, hαq, hinc⟩ := exists_exponent_memWkp_one (μ := μ) (F := F)
    (hL.hasConeCondition hb) hb Fact.out hp hk (by exact_mod_cast hα0) (by exact_mod_cast hα1)
    hαk
  have : Fact (1 ≤ q) := ⟨hq1⟩
  set T := WkpSpace.inclusionOfMemWkp μ Ω F hinc
  obtain ⟨C₁, hC₁⟩ := hL.exists_holderWith_ae_eq_enorm (μ := μ) (F := F) hb hqt hnq
  refine ⟨2 * C₁ * ‖T‖₊, fun u ↦ ?_⟩
  obtain ⟨g, hg, hH, hB⟩ := hC₁ (T u)
  have hTu : ‖T u‖₊ ≤ ‖T‖₊ * ‖u‖₊ := T.le_opNNNorm u
  have hB' : ∀ x, ‖g x‖ ≤ ((C₁ * ‖T u‖₊ : ℝ≥0) : ℝ) := fun x ↦ by
    rw [NNReal.coe_mul, coe_nnNorm]; exact hB x
  have hαq' : α ≤ (1 - n / q.toReal).toNNReal := by
    have : (0 : ℝ) ≤ α := α.coe_nonneg
    rw [Real.le_toNNReal_iff_coe_le (by linarith)]
    exact hαq
  refine ⟨g, hg.trans (WkpSpace.coeFn_inclusionOfMemWkp hinc u), (hH.of_le_of_norm_le hB'
    hαq').mono ?_, fun x ↦ ?_⟩
  · rw [max_eq_right (le_mul_of_one_le_left (by positivity) one_le_two)]
    calc 2 * (C₁ * ‖T u‖₊) ≤ 2 * (C₁ * (‖T‖₊ * ‖u‖₊)) := by gcongr
      _ = 2 * C₁ * ‖T‖₊ * ‖u‖₊ := by ring
  · calc ‖g x‖ ≤ C₁ * ‖T u‖ := hB x
      _ ≤ C₁ * (‖T‖ * ‖u‖) := by gcongr; exact T.le_opNorm u
      _ ≤ (2 * C₁ * ‖T‖₊ : ℝ≥0) * ‖u‖ := by
          push_cast
          nlinarith [norm_nonneg T, norm_nonneg u, C₁.coe_nonneg,
            mul_nonneg (mul_nonneg C₁.coe_nonneg (norm_nonneg T)) (norm_nonneg u)]

/-- **The Hölder seminorm bound up to the boundary**: under the hypotheses of
`HasLipschitzBoundary.exists_holderWith_ae_eq_enorm_higherOrder` (in particular `k = 1`,
`α = 1 - n/p`), there is `C < ∞` with `[u]_{C^{0,α}(Ω)} = [u]_{W^{α,∞}(Ω)} ≤ C ‖u‖_{W^{k,p}(Ω)}`
for all `u ∈ W^{k,p}(Ω; F)`. -/
theorem HasLipschitzBoundary.exists_fracDiffENorm_top_le_enorm [Nontrivial E]
    (hL : HasLipschitzBoundary (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E))
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (hαk : (α : ℝ) ≤ k - n / p.toReal) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω p k F,
      fracDiffENorm μ Ω ⊤ α (u : E → F) ≤ C * ‖u‖ₑ := by
  obtain ⟨C, hC⟩ := hL.exists_holderWith_ae_eq_enorm_higherOrder (μ := μ) (F := F) hb hp hk hα0
    hα1 hαk
  refine ⟨C, ENNReal.coe_lt_top, fun u ↦ ?_⟩
  obtain ⟨g, hg, hH, -⟩ := hC u
  rw [← fracDiffENorm_congr_ae hg]
  refine (fracDiffENorm_top_le_of_holderWith hH hα0).trans_eq ?_
  rw [ENNReal.coe_mul]
  rfl

/-- **The Hölder seminorm bound, all exponents `0 ≤ α < min 1 (k - n/p)`**: for `Ω` bounded and
open with Lipschitz boundary, `1 ≤ p < ∞`, `k ≥ 1` and `0 ≤ α < 1` with `α < k - n/p`, there is
`C < ∞` with `[u]_{W^{α,∞}(Ω)} ≤ C ‖u‖_{W^{k,p}(Ω)}` for all `u ∈ W^{k,p}(Ω; F)` (for `α = 0`,
the oscillation `ess sup_{Ω×Ω} ‖u x - u y‖`). -/
theorem HasLipschitzBoundary.exists_fracDiffENorm_top_le_enorm_of_lt [Nontrivial E]
    (hL : HasLipschitzBoundary (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E))
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hαk : α < k - n / p.toReal) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω p k F,
      fracDiffENorm μ Ω ⊤ α (u : E → F) ≤ C * ‖u‖ₑ := by
  obtain ⟨ε, hαε, hε⟩ := exists_between (lt_min hα1 hαk)
  lift ε to ℝ≥0 using hα0.trans hαε.le
  obtain ⟨C, hC, hle⟩ := hL.exists_fracDiffENorm_top_le_enorm (μ := μ) (F := F) hb hp hk
    (α := ε) (by exact_mod_cast hα0.trans_lt hαε) (by exact_mod_cast (lt_min_iff.1 hε).1)
    (lt_min_iff.1 hε).2.le
  obtain ⟨R₀, hR₀⟩ := hb.exists_norm_le
  refine ⟨ENNReal.ofReal ((R₀ + R₀) ^ (ε - α)) * C,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC, fun u ↦ ?_⟩
  refine (fracDiffENorm_le_of_le_of_norm_sub_le hαε.le (fun x hx y hy ↦ (norm_sub_le x y).trans
    (add_le_add (hR₀ x hx) (hR₀ y hy))) _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul' le_rfl (hle u)

/-- **Hölder representatives of `W^{k,p}(Ω)` functions up to the boundary**, membership form:
for `Ω` bounded and open with Lipschitz boundary, `1 ≤ p < ∞`, `k ≥ 1` and `0 < α < 1` with
`α ≤ k - n/p`, every `f ∈ W^{k,p}(Ω; F)` agrees a.e. on `Ω` with a bounded function `g : E → F`
which is `α`-Hölder on all of `E`. -/
theorem MemWkp.exists_holderWith_ae_eq_of_hasLipschitzBoundary [Nontrivial E]
    (hL : HasLipschitzBoundary (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E))
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (hαk : (α : ℝ) ≤ k - n / p.toReal) {f : E → F} (hf : MemWkp μ Ω p k f) :
    ∃ (g : E → F) (C : ℝ≥0), g =ᵐ[μ.restrict Ω] f ∧ HolderWith C α g ∧ ∀ x, ‖g x‖ ≤ C := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  obtain ⟨C, hC⟩ := hL.exists_holderWith_ae_eq_enorm_higherOrder (μ := μ) (F := F) hb hp hk hα0
    hα1 hαk
  obtain ⟨g, hg, hH, hB⟩ := hC (WkpSpace.ofMemWkp hf)
  exact ⟨g, C * ‖WkpSpace.ofMemWkp hf‖₊, hg.trans (WkpSpace.coeFn_ofMemWkp hf), hH,
    fun x ↦ by rw [NNReal.coe_mul, coe_nnNorm]; exact hB x⟩

/-- **Continuous representatives for `kp > n`** (`H^k(Ω) ⊂ C⁰` for `2k > n`): for `Ω` bounded and
open with Lipschitz boundary and `1 ≤ p < ∞` with `kp > n`, every `f ∈ W^{k,p}(Ω; F)` agrees a.e.
on `Ω` with a continuous (indeed Hölder) function `g : E → F`. -/
theorem MemWkp.exists_continuous_ae_eq_of_hasLipschitzBoundary [Nontrivial E]
    (hL : HasLipschitzBoundary (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E))
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ} (hkp : n < k * p.toReal) {f : E → F}
    (hf : MemWkp μ Ω p k f) : ∃ g : E → F, Continuous g ∧ g =ᵐ[μ.restrict Ω] f := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    rw [h, Nat.cast_zero, zero_mul] at hkp
    exact hkp.not_ge (Nat.cast_nonneg _)
  obtain ⟨a, ha0, ha⟩ := exists_between (lt_min one_pos (sub_pos.2 ((div_lt_iff₀ hP).2 hkp)))
  lift a to ℝ≥0 using ha0.le
  obtain ⟨g, C, hg, hH, -⟩ := hf.exists_holderWith_ae_eq_of_hasLipschitzBoundary hL hb hp1 hp hk
    (α := a) (by exact_mod_cast ha0) (by exact_mod_cast (lt_min_iff.1 ha).1) (lt_min_iff.1 ha).2.le
  exact ⟨g, hH.continuous (by exact_mod_cast ha0), hg⟩

/-! ### `C^{i,γ}` representatives -/

/-- **The general Sobolev embedding `W^{k,p}(Ω) ⊂ C^{i,γ}(Ω̄)` on bounded Lipschitz domains**: let
`Ω` be bounded and open with Lipschitz boundary, `1 ≤ p < ∞`, `i < k` and `0 < γ < 1` with
`γ ≤ (k - i) - n/p`. There is `C` such that every `u ∈ W^{k,p}(Ω; F)` agrees a.e. on `Ω` with a
function `g ∈ Cⁱ(Ω)` whose derivatives `Dʲg`, `j ≤ i`, satisfy `‖Dʲg x‖ ≤ C ‖u‖_{W^{k,p}(Ω)}` and
`‖Dʲg x - Dʲg y‖ ≤ C ‖u‖_{W^{k,p}(Ω)} ‖x - y‖^γ` for `x, y ∈ Ω`. For `i = k - ⌊n/p⌋ - 1` the
condition on `γ` is `γ ≤ ⌊n/p⌋ + 1 - n/p` (any `γ < 1` if `n/p ∈ ℕ`). -/
theorem HasLipschitzBoundary.exists_contDiffOn_holder [Nontrivial E]
    (hL : HasLipschitzBoundary (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E))
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {i k : ℕ} (hik : i < k) {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hγ : (γ : ℝ) ≤ ((k - i : ℕ) : ℝ) - n / p.toReal) :
    ∃ C : ℝ≥0, ∀ u : WkpSpace μ Ω p k F, ∃ g : E → F, g =ᵐ[μ.restrict Ω] u ∧
      ContDiffOn ℝ i g Ω ∧ ∀ j ≤ i, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j g x‖ ≤ C * ‖u‖ ∧
        ∀ y ∈ Ω, ‖iteratedFDeriv ℝ j g x - iteratedFDeriv ℝ j g y‖ ≤ C * ‖u‖ * ‖x - y‖ ^ (γ : ℝ)
    := by
  -- the Hölder representatives of the derivatives, with uniform constants
  have hC (j) (hj : j ≤ i) := hL.exists_holderWith_ae_eq_enorm_higherOrder (μ := μ)
    (F := E [×j]→L[ℝ] F) hb hp (k := k - j) (by omega) hγ0 hγ1 (hγ.trans (by gcongr))
  choose! C hC using hC
  set Ctot : ℝ≥0 := ∑ j ∈ Finset.range (i + 1), C j
  refine ⟨Ctot, fun u ↦ ?_⟩
  have hG (j) (hj : j ≤ i) : ∃ G : E → E [×j]→L[ℝ] F,
      G =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ Ω j u ∧ HolderWith (Ctot * ‖u‖₊) γ G ∧
        ∀ x, ‖G x‖ ≤ Ctot * ‖u‖ := by
    have hCj : C j ≤ Ctot :=
      Finset.single_le_sum (f := C) (fun _ _ ↦ bot_le) (Finset.mem_range.2 (by omega))
    have hv : MemWkp μ Ω p (k - j) (weakIteratedFDeriv μ Ω j u) :=
      u.memWkp.weakIteratedFDeriv_memWkp (by omega)
    have hvu : ‖WkpSpace.ofMemWkp hv‖ ≤ ‖u‖ :=
      WkpSpace.norm_ofMemWkp_weakIteratedFDeriv_le u (by omega)
    obtain ⟨G, hGv, hGH, hGB⟩ := hC j hj (WkpSpace.ofMemWkp hv)
    exact ⟨G, hGv.trans (WkpSpace.coeFn_ofMemWkp _), hGH.mono (mul_le_mul' hCj hvu),
      fun x ↦ (hGB x).trans (by gcongr)⟩
  choose! G hGu hGH hGB using hG
  have hGc (j) (hj : j ≤ i) : Continuous (G j) := (hGH j hj).continuous hγ0
  obtain ⟨g, hgu, hcd, hEq⟩ := (u.memWkp.of_le hik.le).hasWeakFTaylorSeriesUpTo
    |>.exists_contDiffOn_ae_eq hGu fun j hj ↦ (hGc j hj).continuousOn
  refine ⟨g, hgu, hcd, fun j hj x hx ↦ ⟨?_, fun y hy ↦ ?_⟩⟩
  · rw [hEq j hj x hx]
    exact hGB j hj x
  · rw [hEq j hj x hx, hEq j hj y hy, ← dist_eq_norm, ← dist_eq_norm]
    exact (hGH j hj).dist_le x y

/-! ### Fractional orders -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Hölder representatives of `W^{t,p}(Ω)` functions up to the boundary**: for `Ω` bounded and
open with Lipschitz boundary, `1 ≤ p < ∞`, real `t` and `0 < α < 1` with `α < t - n/p`, or
`t < 1` and `α = t - n/p`, every `f ∈ W^{t,p}(Ω; F)` agrees a.e. on `Ω` with a function which is
`α`-Hölder on `closure Ω`. -/
theorem MemWsp.exists_holderOnWith_closure_ae_eq_of_hasLipschitzBoundary [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    [Nontrivial E]
    (hL : HasLipschitzBoundary (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E))
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {t : ℝ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (hαt : (α : ℝ) < t - n / p.toReal ∨ t < 1 ∧ (α : ℝ) = t - n / p.toReal) {f : E → F}
    (hf : MemWsp μ Ω p t f) :
    ∃ (g : E → F) (C : ℝ≥0), g =ᵐ[μ.restrict Ω] f ∧ HolderOnWith C α g (closure Ω) := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  have hα0' : (0 : ℝ) < α := hα0
  have hnp : 0 ≤ n / p.toReal := by positivity
  have hfin : fracDiffENorm μ Ω ⊤ α f < ⊤ := by
    rcases hαt with hlt | ⟨ht1, heq⟩
    · refine ((memWsp_iff_of_mem_Ioo ⟨hα0', by exact_mod_cast hα1⟩).1
        (hf.of_hasLipschitzBoundary hL hb hp1 hp le_top α.coe_nonneg (by linarith) ?_)).2
      rwa [ENNReal.toReal_top, inv_zero, mul_zero, sub_zero, ← div_eq_mul_inv]
    · obtain ⟨hfp, hfs⟩ := (memWsp_iff_of_mem_Ioo ⟨by linarith, ht1⟩).1 hf
      obtain ⟨C, hC, hle⟩ := hL.exists_fracDiffENorm_top_le (μ := μ) (G := F) hb hp1 hp
        ((div_lt_iff₀ hP).1 (by linarith : n / p.toReal < t))
      rw [heq]
      exact (hle f hfp.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top hC.lt_top
        (ENNReal.add_lt_top.2 ⟨hfp.eLpNorm_lt_top, hfs⟩))
  obtain ⟨g, hg, hH⟩ := exists_holderOnWith_closure_ae_eq (C := (fracDiffENorm μ Ω ⊤ α f).toNNReal)
    Ω.isOpen hα0 (ENNReal.coe_toNNReal hfin.ne).ge
  exact ⟨g, _, hg, hH⟩

/-- **Hölder representatives of real `W^{t,p}(Ω)` functions on all of `E`** (`W^{r,2}(Ω) ⊂ C⁰` for
`r > n/2`): under the hypotheses of
`MemWsp.exists_holderOnWith_closure_ae_eq_of_hasLipschitzBoundary`, every real-valued
`f ∈ W^{t,p}(Ω)` agrees a.e. on `Ω` with a function which is `α`-Hölder on all of `E`. -/
theorem MemWsp.exists_holderWith_ae_eq_of_hasLipschitzBoundary [Nontrivial E]
    (hL : HasLipschitzBoundary (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E))
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {t : ℝ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (hαt : (α : ℝ) < t - n / p.toReal ∨ t < 1 ∧ (α : ℝ) = t - n / p.toReal) {f : E → ℝ}
    (hf : MemWsp μ Ω p t f) :
    ∃ (g : E → ℝ) (C : ℝ≥0), g =ᵐ[μ.restrict Ω] f ∧ HolderWith C α g := by
  obtain ⟨g, C, hg, hH⟩ := hf.exists_holderOnWith_closure_ae_eq_of_hasLipschitzBoundary hL hb hp1
    hp hα0 hα1 hαt
  have hgH : fracDiffENorm μ Ω ⊤ α g ≤ C :=
    fracDiffENorm_top_le_of_holderOnWith Ω.isOpen.measurableSet.nullMeasurableSet
      (hH.mono subset_closure) hα0
  obtain ⟨G, hG, hGg⟩ := exists_holderWith_ae_eq_of_fracDiffENorm_top_le hα0 hα1.le hgH
  exact ⟨G, C, hGg.trans hg, hG⟩

end PDEResLib
