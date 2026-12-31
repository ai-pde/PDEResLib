import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.CrossExponent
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
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by simp) hB) ENNReal.ofReal_ne_top, ENNReal.mul_ne_top hB
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)⟩) eNorm_ne_top
  refine ⟨K.toNNReal, fun u ↦ ?_⟩
  set v := T u
  obtain ⟨g, hgv, hgH, hgB⟩ := v.memWkp.exists_holderWith_ae_eq Fact.out hp hnp
  have hTu : ‖v‖ₑ ≤ ‖T‖ₑ * ‖u‖ₑ := T.le_opENorm u
  have hv0 : eLpNorm (v : E → F) p μ ≤ ‖T‖ₑ * ‖u‖ₑ := by
    refine le_trans ?_ hTu
    have h := WkpSpace.eLpNorm_weakIteratedFDeriv_le_enorm v (Nat.zero_le 1)
    rw [weakIteratedFDeriv_zero] at h
    calc eLpNorm (v : E → F) p μ ≤ eLpNorm (v : E → F) p (μ.restrict ((⊤ : Opens E) : Set E)) :=
          eLpNorm_mono_measure _ (restrict_top_eq μ).ge
      _ = _ := (eLpNorm_congr_norm_ae (by fun_prop) (by fun_prop) (Eventually.of_forall fun x ↦
          LinearIsometryEquiv.norm_map _ _)).symm
      _ ≤ ‖v‖ₑ := h
  have hv1 : eLpNorm (weakIteratedFDeriv μ ⊤ 1 (v : E → F)) p μ ≤ ‖T‖ₑ * ‖u‖ₑ :=
    (eLpNorm_mono_measure _ (restrict_top_eq μ).ge).trans
      ((WkpSpace.eLpNorm_weakIteratedFDeriv_le_enorm v le_rfl).trans hTu)
  have hKu : ((K.toNNReal * ‖u‖₊ : ℝ≥0) : ℝ≥0∞) = K * ‖u‖ₑ := by
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hK]
    rfl
  refine ⟨g, ?_, hgH.mono ?_, fun x ↦ ?_⟩
  · have h1 := WkpSpace.coeFn_restrict (μ := μ) (p := p) (k := 1) (F := F)
      (le_top : Ω ≤ ⊤) v
    rw [(hT u).1] at h1
    exact EventuallyEq.trans (ae_restrict_of_ae hgv) h1.symm
  · rw [← ENNReal.toNNReal_coe (K.toNNReal * ‖u‖₊)]
    refine ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_
    rw [hKu]
    calc 3 * B * c * eLpNorm (weakIteratedFDeriv μ ⊤ 1 (v : E → F)) p μ
        ≤ 3 * B * c * (‖T‖ₑ * ‖u‖ₑ) := by gcongr
      _ ≤ K * ‖u‖ₑ := by
          rw [← mul_assoc]
          exact mul_le_mul_left (mul_le_mul_left le_self_add _) _
  · have h : ‖g x‖ₑ ≤ ((K.toNNReal * ‖u‖₊ : ℝ≥0) : ℝ≥0∞) := by
      rw [hKu]
      refine (hgB x).trans ?_
      calc B * (eLpNorm (v : E → F) p μ + c * eLpNorm (weakIteratedFDeriv μ ⊤ 1 (v : E → F)) p μ)
          ≤ B * (‖T‖ₑ * ‖u‖ₑ + c * (‖T‖ₑ * ‖u‖ₑ)) := by gcongr
        _ = B * (1 + c) * ‖T‖ₑ * ‖u‖ₑ := by ring
        _ ≤ K * ‖u‖ₑ := mul_le_mul_left (mul_le_mul_left le_add_self _) _
    have h' : ‖g x‖₊ ≤ K.toNNReal * ‖u‖₊ := by exact_mod_cast h
    exact_mod_cast h'

/-! ### Higher order -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- `(n : ℝ≥0∞) < p` from `n < p` in `ℝ`, for finite `p`. -/
private theorem natCast_lt_of_toReal [NormedSpace ℝ E] (hp : p ≠ ⊤) (h : n < p.toReal) :
    (finrank ℝ E : ℝ≥0∞) < p := by
  rw [← ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_lt_iff_lt_toReal (Nat.cast_nonneg _) hp).2 h

/-- **The exponent of the Morrey step**: on a bounded cone domain, for `1 ≤ p < ∞`, `k ≥ 1` and
`0 < α < 1` with `α ≤ k - n/p`, there is `n < q < ∞` with `α ≤ 1 - n/q` and
`W^{k,p}(Ω) ⊂ W^{1,q}(Ω)`. -/
private theorem exists_exponent_memWkp_one (hΩ : HasConeCondition (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ} (hk : 1 ≤ k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hαk : α ≤ k - n / p.toReal) :
    ∃ q : ℝ≥0∞, 1 ≤ q ∧ q ≠ ⊤ ∧ (finrank ℝ E : ℝ≥0∞) < q ∧ α ≤ 1 - n / q.toReal ∧
      ∀ ⦃f : E → F⦄, MemWkp μ Ω p k f → MemWkp μ Ω q 1 f := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  have hP1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  by_cases ha : α ≤ 1 - n / p.toReal
  · refine ⟨p, hp1, hp, natCast_lt_of_toReal hp ?_, ha, fun f hf ↦ hf.of_le hk⟩
    rw [← div_lt_one hP]
    linarith
  push Not at ha
  have hn : (0 : ℝ) < n := by
    by_contra h0
    rw [le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _), zero_div, sub_zero] at ha
    linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < finrank ℝ E := by exact_mod_cast hn
    exact_mod_cast this
  set x := (1 - α) / n with hx
  have hx0 : 0 < x := div_pos (by linarith) hn
  set q := (ENNReal.ofReal x)⁻¹ with hqdef
  have hqx : q.toReal⁻¹ = x := ENNReal.toReal_inv_inv_ofReal hx0.le
  have hq1 : 1 ≤ q := ENNReal.one_le_inv_ofReal (by
    rw [hx, div_le_one hn]
    linarith)
  have hqt : q ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hx0).ne'
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hqt
  have hnq : n / q.toReal = 1 - α := by
    rw [div_eq_mul_inv, hqx, hx, mul_div_cancel₀ _ hn.ne']
  refine ⟨q, hq1, hqt, natCast_lt_of_toReal hqt ?_, by rw [hnq]; linarith, fun f hf ↦ ?_⟩
  · rw [← div_lt_one hq0, hnq]
    linarith
  rcases hαk.lt_or_eq with hlt | heq
  · refine hf.memWkp_of_hasConeCondition hΩ hb hp1 hp hk hq1 (Or.inr ?_)
    have key : p.toReal⁻¹ - ((k : ℝ) - 1) / n = (n / p.toReal - (k - 1)) / n := by
      field_simp
    rw [hqx, hx, Nat.cast_one, key, div_lt_div_iff_of_pos_right hn]
    linarith
  -- the endpoint `α = k - n/p`: the critical embedding, `p > 1`
  have hk2 : 2 ≤ k := by
    by_contra h2
    have hk1 : k = 1 := by omega
    rw [hk1, Nat.cast_one] at heq
    linarith
  have hp1' : 1 < p.toReal := by
    refine lt_of_le_of_ne hP1 fun h1 ↦ ?_
    rw [← h1, div_one] at heq
    have h₁ : (finrank ℝ E : ℝ) < k := by linarith
    have h₂ : (k : ℝ) < finrank ℝ E + 1 := by linarith
    have h₁' : finrank ℝ E < k := by exact_mod_cast h₁
    have h₂' : k < finrank ℝ E + 1 := by exact_mod_cast h₂
    omega
  have hpc : ((p.toNNReal : ℝ≥0) : ℝ≥0∞) = p := ENNReal.coe_toNNReal hp
  have hqc : ((q.toNNReal : ℝ≥0) : ℝ≥0∞) = q := ENNReal.coe_toNNReal hqt
  have hpk : (((k - 1 : ℕ) : ℝ)) = k - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcrit : ((q.toNNReal : ℝ≥0) : ℝ)⁻¹ = ((p.toNNReal : ℝ≥0) : ℝ)⁻¹ - ((k - 1 : ℕ) : ℝ) / n := by
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.coe_toNNReal_eq_toReal, hqx, hx, hpk, heq]
    field_simp
    ring
  have hmp : ((k - 1 : ℕ) : ℝ) * (p.toNNReal : ℝ) < n := by
    rw [ENNReal.coe_toNNReal_eq_toReal, hpk]
    have h1 : 0 < ((q.toNNReal : ℝ≥0) : ℝ)⁻¹ := by
      rw [ENNReal.coe_toNNReal_eq_toReal, hqx]; exact hx0
    rw [hcrit, ENNReal.coe_toNNReal_eq_toReal, hpk, sub_pos, div_lt_iff₀ hn, ← div_eq_inv_mul,
      lt_div_iff₀ hP] at h1
    exact h1
  have hf' : MemWkp μ Ω (p.toNNReal : ℝ≥0∞) (1 + (k - 1)) f := by
    rw [hpc, show 1 + (k - 1) = k by omega]
    exact hf
  have := MemWkp.memWkp_of_hasConeCondition_critical hΩ
    (by rw [← NNReal.coe_lt_coe, ENNReal.coe_toNNReal_eq_toReal]; exact hp1') hmp hcrit hf'
  rwa [hqc] at this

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
  set m := Min.min 1 (k - n / p.toReal) with hm
  have hαm : α < m := lt_min hα1 hαk
  set ε := (α + m) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨C, hC, hle⟩ := hL.exists_fracDiffENorm_top_le_enorm (μ := μ) (F := F) hb hp hk
    (α := ε.toNNReal) (Real.toNNReal_pos.2 hε0)
    (by rw [Real.toNNReal_lt_one]; linarith [min_le_left 1 (k - n / p.toReal)])
    (by rw [Real.coe_toNNReal _ hε0.le]; linarith [min_le_right 1 (k - n / p.toReal)])
  obtain ⟨R₀, hR₀⟩ := hb.exists_norm_le
  have hR : ∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ R₀ + R₀ := fun x hx y hy ↦
    (norm_sub_le x y).trans (add_le_add (hR₀ x hx) (hR₀ y hy))
  refine ⟨ENNReal.ofReal ((R₀ + R₀) ^ (ε - α)) * C,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC, fun u ↦ ?_⟩
  calc fracDiffENorm μ Ω ⊤ α (u : E → F)
      ≤ ENNReal.ofReal ((R₀ + R₀) ^ (ε - α)) * fracDiffENorm μ Ω ⊤ ε (u : E → F) :=
        fracDiffENorm_le_of_le_of_norm_sub_le (by rw [hε]; linarith) hR _
    _ ≤ ENNReal.ofReal ((R₀ + R₀) ^ (ε - α)) * (C * ‖u‖ₑ) := by
        gcongr
        have := hle u
        rwa [Real.coe_toNNReal _ hε0.le] at this
    _ = _ := (mul_assoc _ _ _).symm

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
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [Nat.cast_zero, zero_mul] at hkp
      exact absurd hkp (not_lt.2 (Nat.cast_nonneg _))
    · exact h
  have hkn : 0 < k - n / p.toReal := by
    rw [sub_pos, div_lt_iff₀ hP]
    exact hkp
  set a := Min.min (1 / 2 : ℝ) (k - n / p.toReal)
  have ha0 : 0 < a := lt_min (by norm_num) hkn
  obtain ⟨g, C, hg, hH, -⟩ := hf.exists_holderWith_ae_eq_of_hasLipschitzBoundary hL hb hp1 hp hk
    (α := a.toNNReal) (Real.toNNReal_pos.2 ha0)
    (by rw [Real.toNNReal_lt_one]; exact (min_le_left _ _).trans_lt (by norm_num))
    (by rw [Real.coe_toNNReal _ ha0.le]; exact min_le_right _ _)
  exact ⟨g, hH.continuous (Real.toNNReal_pos.2 ha0), hg⟩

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
  have hC : ∀ j, ∃ C : ℝ≥0, j ≤ i → ∀ v : WkpSpace μ Ω p (k - j) (E [×j]→L[ℝ] F),
      ∃ G : E → E [×j]→L[ℝ] F, G =ᵐ[μ.restrict Ω] v ∧ HolderWith (C * ‖v‖₊) γ G ∧
        ∀ x, ‖G x‖ ≤ C * ‖v‖ := fun j ↦ by
    by_cases hj : j ≤ i
    · obtain ⟨C, hC⟩ := hL.exists_holderWith_ae_eq_enorm_higherOrder (μ := μ)
        (F := E [×j]→L[ℝ] F) hb hp (k := k - j) (by omega) hγ0 hγ1 (hγ.trans (by gcongr))
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose C hC using hC
  set Ctot : ℝ≥0 := ∑ j ∈ Finset.range (i + 1), C j
  have hCj : ∀ j ≤ i, C j ≤ Ctot := fun j hj ↦
    Finset.single_le_sum (f := C) (fun _ _ ↦ bot_le) (Finset.mem_range.2 (by omega))
  refine ⟨Ctot, fun u ↦ ?_⟩
  set D : (j : ℕ) → E → E [×j]→L[ℝ] F := fun j ↦ weakIteratedFDeriv μ Ω j u
  have hv : ∀ j, j ≤ i → MemWkp μ Ω p (k - j) (D j) := fun j hj ↦
    u.memWkp.weakIteratedFDeriv_memWkp (by omega)
  have hG : ∀ j, ∃ G : E → E [×j]→L[ℝ] F, j ≤ i → G =ᵐ[μ.restrict Ω] D j ∧
      HolderWith (Ctot * ‖u‖₊) γ G ∧ ∀ x, ‖G x‖ ≤ Ctot * ‖u‖ := fun j ↦ by
    by_cases hj : j ≤ i
    · set v := WkpSpace.ofMemWkp (hv j hj)
      have hvu : ‖v‖ ≤ ‖u‖ := WkpSpace.norm_ofMemWkp_weakIteratedFDeriv_le u (by omega)
      have hvu' : ‖v‖₊ ≤ ‖u‖₊ := hvu
      obtain ⟨G, hGv, hGH, hGB⟩ := hC j hj v
      refine ⟨G, fun _ ↦ ⟨hGv.trans (WkpSpace.coeFn_ofMemWkp _), hGH.mono ?_, fun x ↦ ?_⟩⟩
      · exact mul_le_mul' (hCj j hj) hvu'
      · exact (hGB x).trans (mul_le_mul (by exact_mod_cast hCj j hj) hvu (norm_nonneg _)
          Ctot.coe_nonneg)
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose G hG using hG
  have hGc : ∀ j ≤ i, Continuous (G j) := fun j hj ↦ (hG j hj).2.1.continuous hγ0
  set g : E → F := fun x ↦ continuousMultilinearCurryFin0 ℝ E F (G 0 x) with hgdef
  have hG0 : ∀ x, G 0 x = (continuousMultilinearCurryFin0 ℝ E F).symm (g x) := fun x ↦ by
    simp [hgdef]
  have hgu : g =ᵐ[μ.restrict Ω] u := by
    filter_upwards [(hG 0 (Nat.zero_le i)).1] with x hx
    rw [hgdef]
    simp only [hx, D, weakIteratedFDeriv_zero_apply, LinearIsometryEquiv.apply_symm_apply]
  have hgc : Continuous g :=
    (continuousMultilinearCurryFin0 ℝ E F).continuous.comp (hGc 0 (Nat.zero_le i))
  obtain ⟨hcd, hder⟩ := (u.memWkp.of_le hik.le).hasWeakFTaylorSeriesUpTo.contDiffOn_of_ae_eq
    hgu hgc.continuousOn (G := G) (fun j hj1 hji ↦ (hG j hji).1)
    (fun j hj1 hji ↦ (hGc j hji).continuousOn)
  have hEq : ∀ j ≤ i, ∀ x ∈ Ω, iteratedFDeriv ℝ j g x = G j x := fun j hj x hx ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, hG0]
    · exact hder j hpos hj x hx
  refine ⟨g, hgu, hcd, fun j hj x hx ↦ ⟨?_, fun y hy ↦ ?_⟩⟩
  · rw [hEq j hj x hx]
    exact (hG j hj).2.2 x
  · rw [hEq j hj x hx, hEq j hj y hy, ← dist_eq_norm, ← dist_eq_norm]
    refine ((hG j hj).2.1.dist_le x y).trans_eq ?_
    rw [NNReal.coe_mul, coe_nnNorm]

/-! ### Fractional orders -/

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [InnerProductSpace ℝ E] in
/-- For `0 < s < 1`, `W^{s,∞}(Ω)` is the space of bounded `s`-Hölder functions: the Hölder
seminorm of `f ∈ W^{s,∞}(Ω)` is finite. -/
private theorem MemWsp.fracDiffENorm_top_lt_top [NormedSpace ℝ E]
    {f : E → F} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (h : MemWsp μ Ω ⊤ s f) : fracDiffENorm μ Ω ⊤ s f < ⊤ := by
  have hfl : ⌊s⌋₊ = 0 := Nat.floor_eq_zero.2 hs1
  have hfr : Int.fract s = s := by
    rw [Int.fract, Int.floor_eq_zero_iff.2 ⟨hs0.le, hs1⟩, Int.cast_zero, sub_zero]
  have h2 := h.2 (by rw [hfr]; exact hs0.ne')
  rw [hfl, hfr, weakIteratedFDeriv_zero] at h2
  rwa [fracDiffENorm_linearIsometryEquiv_comp
    (continuousMultilinearCurryFin0 ℝ E F).symm f] at h2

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
  have hfin : fracDiffENorm μ Ω ⊤ α f < ⊤ := by
    rcases hαt with hlt | ⟨ht1, heq⟩
    · have hst : (α : ℝ) < t := lt_of_lt_of_le hlt (by
        have : 0 ≤ n / p.toReal := by positivity
        linarith)
      refine MemWsp.fracDiffENorm_top_lt_top hα0' (by exact_mod_cast hα1)
        (hf.of_hasLipschitzBoundary hL hb hp1 hp le_top α.coe_nonneg hst ?_)
      rw [ENNReal.toReal_top, inv_zero, mul_zero, sub_zero, ← div_eq_mul_inv]
      exact hlt
    · have ht0 : 0 < t := by
        have : 0 ≤ n / p.toReal := by positivity
        linarith
      have hfl : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.2 ht1
      have hfr : Int.fract t = t := by
        rw [Int.fract, Int.floor_eq_zero_iff.2 ⟨ht0.le, ht1⟩, Int.cast_zero, sub_zero]
      have h2 := hf.2 (by rw [hfr]; exact ht0.ne')
      rw [hfl, hfr, weakIteratedFDeriv_zero, fracDiffENorm_linearIsometryEquiv_comp
        (continuousMultilinearCurryFin0 ℝ E F).symm f] at h2
      have htn : n < t * p.toReal := by
        rw [← div_lt_iff₀ hP]
        linarith
      obtain ⟨C, hC, hle⟩ := hL.exists_fracDiffENorm_top_le (μ := μ) (G := F) hb hp1 hp htn
      rw [heq]
      exact (hle f hf.1.memLp.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top hC.lt_top
        (ENNReal.add_lt_top.2 ⟨hf.1.memLp.eLpNorm_lt_top, h2⟩))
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
