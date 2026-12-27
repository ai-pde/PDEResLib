import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv

/-!
# Higher-order Sobolev embeddings on the whole space

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ` and `F` a finite-dimensional real normed space. Iterating the Gagliardo–Nirenberg–Sobolev
inequality (`Sobolev/Embeddings/SobolevInequality/Basic.lean`) and Morrey's inequality
(`Sobolev/Embeddings/Holder/Basic.lean`) gives the general Sobolev embedding on `E`:

* if `1 ≤ p`, `m p < n` and `1/q = 1/p - m/n`, then `W^{k+m,p}(E; F) ⊆ W^{k,q}(E; F)`, and
  `‖D^j f‖_{L^q} ≤ C ‖D^{j+m} f‖_{Lᵖ}` with `C` independent of `f`;
* if moreover `n < (m + 1) p`, then for `f ∈ W^{i+1+m,p}(E; F)` the weak differential `D^i f` has
  a representative which is Hölder continuous with exponent `m + 1 - n/p` and bounded.

## Main results

* `PDEResLib.MemWkp.memWkp_sobolevConjugate`: `W^{k+1,p}(E; F) ⊆ W^{k,p*}(E; F)`, `1 ≤ p < n`.
* `PDEResLib.MemWkp.memWkp_of_inv_eq`: `W^{k+m,p}(E; F) ⊆ W^{k,q}(E; F)`, `1/q = 1/p - m/n`,
  and the case `k = 0`, `PDEResLib.MemWkp.memLp_of_inv_eq`: `W^{m,p}(E; F) ⊆ L^q(E; F)`.
* `PDEResLib.exists_eLpNorm_weakIteratedFDeriv_le`: `‖D^j f‖_{L^q} ≤ C ‖D^{j+m} f‖_{Lᵖ}` for every
  `f ∈ W^{j+m,p}(E; F)`, and its case `j = 0`,
  `PDEResLib.exists_eLpNorm_le_eLpNorm_weakIteratedFDeriv`.
* `PDEResLib.MemWkp.exists_holderWith_weakIteratedFDeriv`: `W^{i+1+m,p}(E; F) ⊆ C^{i, m+1-n/p}`
  in the form: `D^i f` has a bounded representative which is `HolderWith` exponent `m + 1 - n/p`.

## Implementation notes

* The exponents are in `ℝ≥0`, as in the Gagliardo–Nirenberg–Sobolev inequality; the Sobolev
  conjugate is `PDEResLib.sobolevConjugate`.
* The value spaces `E [×j]→L[ℝ] F` of the weak differentials are finite-dimensional, so the
  inequality for finite-dimensional values applies to every `D^j f` at the fixed value space `F`
  (no change of universe).
* The case `n/p ∈ ℕ` of the classical theorem (all Hölder exponents `< 1`) needs
  `W^{1,n} ⊆ L^q_loc` for all `q < ∞` and is not covered.
-/

open MeasureTheory Set Filter Topology Metric Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : E → F}

/-- **`W^{k+1,p}(E; F) ⊆ W^{k,p*}(E; F)`** for `1 ≤ p < n` and `F` finite-dimensional, with the
Sobolev conjugate `p* = np/(n - p)`. -/
theorem MemWkp.memWkp_sobolevConjugate {p : ℝ≥0} {k : ℕ} (hf : MemWkp μ ⊤ p (k + 1) f)
    (hp : 1 ≤ p) (hpn : p < finrank ℝ E) :
    MemWkp μ ⊤ (sobolevConjugate (finrank ℝ E) p) k f := by
  have hn : 0 < finrank ℝ E := by
    have : (1 : ℝ≥0) < finrank ℝ E := hp.trans_lt hpn
    exact_mod_cast (zero_lt_one.trans this)
  refine memWkp_iff_weakIteratedFDeriv.2
    ⟨(memWkp_iff_weakIteratedFDeriv.1 (hf.of_le k.le_succ)).1, fun j hj => ?_⟩
  have hD : MemWkp μ ⊤ p 1 (weakIteratedFDeriv μ ⊤ j f) :=
    hf.weakIteratedFDeriv_memWkp (by omega)
  have hgns := hD.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_eq hp hn
    (inv_sobolevConjugate (zero_lt_one.trans_le hp) hpn)
  rw [restrict_top_eq]
  refine (memLp_iff_eLpNorm_of_ne_zero (ENNReal.coe_ne_zero.2
    (sobolevConjugate_pos (zero_lt_one.trans_le hp) hpn).ne')).2
    (hgns.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_))
  simpa only [restrict_top_eq] using (hD.memLp_weakIteratedFDeriv le_rfl).eLpNorm_lt_top

/-- Exponent bookkeeping for one Sobolev step: if `(m + 1) p < n` and `1/q = 1/p - (m+1)/n`, then
`p* = np/(n - p)` satisfies `m p* < n` and `1/q = 1/p* - m/n`. -/
theorem sobolevConjugate_step {n m : ℕ} {p q : ℝ≥0} (hp : 1 ≤ p)
    (hmp : ((m + 1 : ℕ) : ℝ) * p < n) (hq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (m + 1 : ℕ) / n) :
    p < n ∧ (m : ℝ) * sobolevConjugate n p < n ∧
      (q : ℝ)⁻¹ = (sobolevConjugate n p : ℝ)⁻¹ - m / n := by
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le (by exact_mod_cast hp)
  have hpn' : (p : ℝ) < n := by push_cast at hmp; nlinarith
  have hpn : p < n := by exact_mod_cast hpn'
  refine ⟨hpn, ?_, ?_⟩
  · rw [coe_sobolevConjugate hpn, mul_div_assoc', div_lt_iff₀ (sub_pos.2 hpn')]
    push_cast at hmp
    nlinarith
  · rw [inv_sobolevConjugate (zero_lt_one.trans_le hp) hpn, hq]
    push_cast
    ring

/-- **`W^{k+m,p}(E; F) ⊆ W^{k,q}(E; F)`** for `F` finite-dimensional, `1 ≤ p`, `m p < n` and
`1/q = 1/p - m/n`. -/
theorem MemWkp.memWkp_of_inv_eq {k : ℕ} : ∀ (m : ℕ) {p q : ℝ≥0},
    MemWkp μ ⊤ p (k + m) f → 1 ≤ p → (m : ℝ) * p < finrank ℝ E →
      (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - m / finrank ℝ E → MemWkp μ ⊤ q k f
  | 0, p, q, hf, _, _, hq => by
    have : q = p := by
      rw [Nat.cast_zero, zero_div, sub_zero, inv_inj] at hq
      exact_mod_cast hq
    simpa [this] using hf
  | m + 1, p, q, hf, hp, hmp, hq => by
    obtain ⟨hpn, hm', hq'⟩ := sobolevConjugate_step hp hmp hq
    have hf' : MemWkp μ ⊤ p (k + m + 1) f := by simpa [add_assoc] using hf
    exact MemWkp.memWkp_of_inv_eq m (hf'.memWkp_sobolevConjugate hp hpn)
      (hp.trans (lt_sobolevConjugate (zero_lt_one.trans_le hp) hpn).le) hm' hq'

/-- **`W^{m,p}(E; F) ⊆ L^q(E; F)`** for `F` finite-dimensional, `1 ≤ p`, `m p < n` and
`1/q = 1/p - m/n`. -/
theorem MemWkp.memLp_of_inv_eq {m : ℕ} {p q : ℝ≥0} (hf : MemWkp μ ⊤ p m f) (hp : 1 ≤ p)
    (hmp : (m : ℝ) * p < finrank ℝ E) (hq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - m / finrank ℝ E) :
    MemLp f q μ := by
  simpa only [restrict_top_eq] using
    (MemWkp.memWkp_of_inv_eq (k := 0) m (by simpa using hf) hp hmp hq).memLp

/-- **The iterated Gagliardo–Nirenberg–Sobolev inequality** for `F` finite-dimensional, `1 ≤ p`,
`m p < n` and `1/q = 1/p - m/n`: there is `C` with `‖D^j f‖_{L^q} ≤ C ‖D^{j+m} f‖_{Lᵖ}` for every
`f ∈ W^{j+m,p}(E; F)` (operator norms). -/
theorem exists_eLpNorm_weakIteratedFDeriv_le (j : ℕ) : ∀ (m : ℕ) {p q : ℝ≥0}, 1 ≤ p →
    (m : ℝ) * p < finrank ℝ E → (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - m / finrank ℝ E →
      ∃ C : ℝ≥0, ∀ f : E → F, MemWkp μ ⊤ p (j + m) f →
        eLpNorm (weakIteratedFDeriv μ ⊤ j f) q μ ≤
          C * eLpNorm (weakIteratedFDeriv μ ⊤ (j + m) f) p μ
  | 0, p, q, _, _, hq => by
    have : q = p := by
      rw [Nat.cast_zero, zero_div, sub_zero, inv_inj] at hq
      exact_mod_cast hq
    exact ⟨1, fun f _ => by simp [this]⟩
  | m + 1, p, q, hp, hmp, hq => by
    obtain ⟨hpn, hm', hq'⟩ := sobolevConjugate_step hp hmp hq
    have hn : 0 < finrank ℝ E := by
      have : (1 : ℝ≥0) < finrank ℝ E := hp.trans_lt hpn
      exact_mod_cast (zero_lt_one.trans this)
    obtain ⟨C, hC⟩ := exists_eLpNorm_weakIteratedFDeriv_le j m
      (hp.trans (lt_sobolevConjugate (zero_lt_one.trans_le hp) hpn).le) hm' hq'
    refine ⟨C * SNormLESNormFDerivOfEqConst (E [×(j + m)]→L[ℝ] F) μ p, fun f hf => ?_⟩
    have hf' : MemWkp μ ⊤ p (j + m + 1) f := by simpa [add_assoc] using hf
    have hD : MemWkp μ ⊤ p 1 (weakIteratedFDeriv μ ⊤ (j + m) f) :=
      hf'.weakIteratedFDeriv_memWkp le_rfl
    have hgns := hD.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_eq hp hn
      (inv_sobolevConjugate (zero_lt_one.trans_le hp) hpn)
    have hjm : eLpNorm (weakIteratedFDeriv μ ⊤ 1 (weakIteratedFDeriv μ ⊤ (j + m) f)) p μ =
        eLpNorm (weakIteratedFDeriv μ ⊤ (j + m + 1) f) p μ := by
      simpa only [restrict_top_eq] using
        hf'.eLpNorm_weakIteratedFDeriv_one_weakIteratedFDeriv (Nat.lt_succ_self _)
    calc eLpNorm (weakIteratedFDeriv μ ⊤ j f) q μ
        ≤ C * eLpNorm (weakIteratedFDeriv μ ⊤ (j + m) f) (sobolevConjugate (finrank ℝ E) p) μ :=
          hC f (hf'.memWkp_sobolevConjugate hp hpn)
      _ ≤ C * (SNormLESNormFDerivOfEqConst (E [×(j + m)]→L[ℝ] F) μ p *
            eLpNorm (weakIteratedFDeriv μ ⊤ (j + m + 1) f) p μ) := by
          rw [← hjm]; gcongr
      _ = _ := by rw [ENNReal.coe_mul, mul_assoc, add_assoc]

/-- **Sobolev inequality of order `m`**: for `F` finite-dimensional, `1 ≤ p`, `m p < n` and
`1/q = 1/p - m/n`, there is `C` with `‖f‖_{L^q} ≤ C ‖D^m f‖_{Lᵖ}` for every `f ∈ W^{m,p}(E; F)`. -/
theorem exists_eLpNorm_le_eLpNorm_weakIteratedFDeriv {m : ℕ} {p q : ℝ≥0} (hp : 1 ≤ p)
    (hmp : (m : ℝ) * p < finrank ℝ E) (hq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - m / finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ f : E → F, MemWkp μ ⊤ p m f →
      eLpNorm f q μ ≤ C * eLpNorm (weakIteratedFDeriv μ ⊤ m f) p μ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_weakIteratedFDeriv_le (μ := μ) (F := F) 0 m hp hmp hq
  refine ⟨C, fun f hf => ?_⟩
  have := hC f (by simpa using hf)
  rw [zero_add] at this
  refine le_of_eq_of_le ?_ this
  rw [weakIteratedFDeriv_zero]
  exact (eLpNorm_linearIsometryEquiv_comp (continuousMultilinearCurryFin0 ℝ E F).symm f).symm

/-- **Hölder continuity of the derivatives of `W^{i+1+m,p}(E; F)` functions**, `F`
finite-dimensional, `1 ≤ p`, `m p < n < (m + 1) p`: the weak differential `D^i f` has a
representative `g` which is Hölder continuous with exponent `m + 1 - n/p` and bounded. (For
`m = 0` and any Banach space `F` see `PDEResLib.MemWkp.exists_holderWith_ae_eq`.) -/
theorem MemWkp.exists_holderWith_weakIteratedFDeriv {i m : ℕ} {p : ℝ≥0}
    (hf : MemWkp μ ⊤ p (i + 1 + m) f) (hp : 1 ≤ p) (hmp : (m : ℝ) * p < finrank ℝ E)
    (hnp : (finrank ℝ E : ℝ) < (m + 1) * p) :
    ∃ g : E → E [×i]→L[ℝ] F, Continuous g ∧ g =ᵐ[μ] weakIteratedFDeriv μ ⊤ i f ∧
      MemHolder (m + 1 - finrank ℝ E / (p : ℝ)).toNNReal g ∧ ∃ M : ℝ≥0, ∀ x, ‖g x‖₊ ≤ M := by
  set n := finrank ℝ E
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le (by exact_mod_cast hp)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hmp
  set q : ℝ≥0 := ((p : ℝ)⁻¹ - m / n)⁻¹.toNNReal
  have hpos : 0 < (p : ℝ)⁻¹ - m / n := by
    rw [sub_pos, div_lt_iff₀ hn0, ← div_eq_inv_mul, lt_div_iff₀ hp0]; exact hmp
  have hqr : (q : ℝ) = ((p : ℝ)⁻¹ - m / n)⁻¹ := Real.coe_toNNReal _ (inv_pos.2 hpos).le
  have hq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - m / n := by rw [hqr, inv_inv]
  have hpq : (p : ℝ) ≤ q := by
    rw [hqr, le_inv_comm₀ hp0 hpos]
    have : (0 : ℝ) ≤ m / n := by positivity
    linarith
  have hq1 : 1 ≤ q := by
    have : (1 : ℝ) ≤ q := (by exact_mod_cast hp : (1 : ℝ) ≤ p).trans hpq
    exact_mod_cast this
  have hq0 : 0 < (q : ℝ) := by rw [hqr]; exact inv_pos.2 hpos
  have hnq : (n : ℝ) < q := by
    rw [← inv_lt_inv₀ hq0 hn0, hq]
    have h1 : (p : ℝ)⁻¹ < (m + 1) / n := by
      rw [lt_div_iff₀ hn0, inv_mul_eq_div, div_lt_iff₀ hp0]; exact hnp
    have h2 : (m : ℝ) / n + (n : ℝ)⁻¹ = (m + 1) / n := by field_simp
    linarith
  have hfq : MemWkp μ ⊤ q (i + 1) f := MemWkp.memWkp_of_inv_eq m (by simpa using hf) hp hmp hq
  have hD : MemWkp μ ⊤ q 1 (weakIteratedFDeriv μ ⊤ i f) := hfq.weakIteratedFDeriv_memWkp le_rfl
  have hnq' : (n : ℝ≥0∞) < (q : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hnq
  obtain ⟨g, hgf, hg, hsup⟩ := hD.exists_holderWith_ae_eq (by exact_mod_cast hq1)
    ENNReal.coe_ne_top hnq'
  have hexp : (1 - n / ((q : ℝ≥0∞).toReal)) = m + 1 - n / (p : ℝ) := by
    rw [ENNReal.coe_toReal, div_eq_mul_inv, hq]
    field_simp
    ring
  rw [hexp] at hg hsup
  have hr : 0 < (m + 1 - n / (p : ℝ)).toNNReal := by
    rw [Real.toNNReal_pos, sub_pos, div_lt_iff₀ hp0]; exact hnp
  refine ⟨g, hg.continuous hr, hgf, hg.memHolder, ?_⟩
  set K := μ (ball (0 : E) 1) ^ (-(1 / (q : ℝ≥0∞).toReal)) *
    (eLpNorm (weakIteratedFDeriv μ ⊤ i f) q μ + ENNReal.ofReal (m + 1 - n / (p : ℝ))⁻¹ *
      eLpNorm (weakIteratedFDeriv μ ⊤ 1 (weakIteratedFDeriv μ ⊤ i f)) q μ)
  have hK : K ≠ ⊤ := by
    have hB1 : 0 < μ (ball (0 : E) 1) := measure_ball_pos μ 0 one_pos
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero hB1.ne' measure_ball_lt_top.ne)
      (ENNReal.add_ne_top.2 ⟨?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_⟩)
    · simpa only [restrict_top_eq] using hD.memLp.eLpNorm_ne_top
    · simpa only [restrict_top_eq] using (hD.memLp_weakIteratedFDeriv le_rfl).eLpNorm_ne_top
  exact ⟨K.toNNReal, fun x => ENNReal.le_toNNReal_of_coe_le (hsup x) hK⟩

end PDEResLib
