import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Cone.HigherOrder
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Homogeneous
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.CriticalOne
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Integer-order Sobolev embeddings `W^{k,p}(Ω) ⊂ W^{j,q}(Ω)` on cone domains

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `F` a Banach space and `Ω ⊆ E` an open set with the cone condition. This file states the
integer-order Sobolev embeddings of all orders `k ≥ 1`:

* **subcritical**, `Ω` bounded: `W^{k,p}(Ω) ⊂ W^{j,q}(Ω)` for `j ≤ k`, `1 ≤ p < ∞`, `1 ≤ q ≤ ∞`
  with `q ≤ p` or `1/q > 1/p - (k - j)/n`; in particular `W^{k,p}(Ω) ⊂ L^∞(Ω)` for `kp > n` and
  `W^{2,2}(Ω) ⊂ L^∞(Ω)` for `n ≤ 3`;
* **critical** (the endpoint of the Sobolev condition), `Ω` not necessarily bounded:
  `W^{j+m,p}(Ω) ⊂ W^{j,q}(Ω)` for `mp < n` and `1/q = 1/p - m/n`, if `1 < p`, or `p = 1` and `F`
  is finite-dimensional.

## Main results

* `MemWkp.memWkp_of_hasConeCondition`, `MemWkp.memLp_of_hasConeCondition`,
  `MemWkp.memLp_top_of_hasConeCondition`: subcritical membership.
* `MemWkp.exists_memWkp_one_of_hasConeCondition`: the bootstrap `W^{k,p}(Ω) ⊂ W^{1,q}(Ω)` for
  some finite `q > n`, `q ≥ p`, when `kp > n`.
* `MemWkp.memWkp_of_hasConeCondition_critical` (`1 < p`) and
  `MemWkp.memWkp_of_hasConeCondition_critical_one` (`p = 1`, `F` finite-dimensional, through
  `MemWkp.memLp_sobolevConjugate_one_of_hasConeCondition_of_finiteDimensional`): critical
  membership.
* `WkpSpace.eLpNorm_weakIteratedFDeriv_le_enorm`: `‖D^i u‖_{L^q(Ω)} ≤ ‖u‖_{W^{j,q}(Ω)}`, `i ≤ j`.
* Norm bounds (inner-product `E`): `HasConeCondition.exists_eLpNorm_weakIteratedFDeriv_le_enorm`
  (`‖D^j u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{k,p}(Ω)}`), `HasConeCondition.exists_eLpNorm_le_enorm_higherOrder`
  (`j = 0`), `HasConeCondition.exists_eLpNorm_top_le_enorm_higherOrder` (`kp > n`),
  `HasConeCondition.exists_eLpNorm_top_le_enorm_two_two` (`W^{2,2} ⊂ L^∞`, `n ≤ 3`) and
  `HasConeCondition.exists_eLpNorm_le_enorm_critical`,
  `HasConeCondition.exists_eLpNorm_le_enorm_critical_one` (critical).

## Implementation notes

* The subcritical statements are the integer cases of `MemWsp.memWkp_of_hasConeCondition`
  (`Sobolev/Fractional/Cone/HigherOrder.lean`). The critical one iterates the critical cone
  embedding `W^{1,r}(Ω) ⊂ L^{r*}(Ω)` (`MemWkp.memLp_sobolevConjugate_of_hasConeCondition`) on the
  weak differentials. For `p = 1` the first step uses the real-valued critical embedding
  componentwise, so `F` must be finite-dimensional.
* The norm bounds use the inclusion `WkpSpace.inclusionOfMemWkp` (`Sobolev/Basic/Space.lean`); their
  constants come from the closed graph theorem and are not explicit.
* Exponents are compared through `q.toReal⁻¹` (`= 1/q`, with `1/∞ = 0`).
-/

open MeasureTheory Set Module TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

section Membership

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p q : ℝ≥0∞} {j k : ℕ} {f : E → F}

local notation "n" => (finrank ℝ E : ℝ)

/-- **`W^{k,p}(Ω) ⊂ W^{j,q}(Ω)` on bounded cone domains**: let `Ω` be bounded and open with the
cone condition, `1 ≤ p < ∞`, `j ≤ k` and `1 ≤ q ≤ ∞` with `q ≤ p` or `1/q > 1/p - (k - j)/n`.
Then every `f ∈ W^{k,p}(Ω; F)` lies in `W^{j,q}(Ω; F)`. -/
theorem MemWkp.memWkp_of_hasConeCondition (hΩ : HasConeCondition (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (h : MemWkp μ Ω p k f)
    (hjk : j ≤ k) (hq1 : 1 ≤ q) (hpq : q ≤ p ∨ p.toReal⁻¹ - ((k : ℝ) - j) / n < q.toReal⁻¹) :
    MemWkp μ Ω q j f :=
  (memWsp_natCast.2 h).memWkp_of_hasConeCondition hΩ hb hp1 hp (Nat.cast_nonneg k)
    (by exact_mod_cast hjk) hq1 hpq

/-- **`W^{k,p}(Ω) ⊂ L^q(Ω)` on bounded cone domains**: for `Ω` bounded and open with the cone
condition, `1 ≤ p < ∞` and `1 ≤ q ≤ ∞` with `q ≤ p` or `1/q > 1/p - k/n`, every
`f ∈ W^{k,p}(Ω; F)` lies in `L^q(Ω; F)`. -/
theorem MemWkp.memLp_of_hasConeCondition (hΩ : HasConeCondition (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (h : MemWkp μ Ω p k f)
    (hq1 : 1 ≤ q) (hpq : q ≤ p ∨ p.toReal⁻¹ - k / n < q.toReal⁻¹) :
    MemLp f q (μ.restrict Ω) :=
  (h.memWkp_of_hasConeCondition hΩ hb hp1 hp (Nat.zero_le k) hq1
    (by simpa only [Nat.cast_zero, sub_zero] using hpq)).memLp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On a nonempty open set with the cone condition, `E` is nontrivial. -/
private theorem nontrivial_of_hasConeCondition (hΩ : HasConeCondition (Ω : Set E)) {x : E}
    (hx : x ∈ Ω) : Nontrivial E := by
  obtain ⟨h, θ, -, -, hc⟩ := hΩ
  obtain ⟨d, hd, -⟩ := hc x hx
  exact ⟨⟨d, 0, fun h0 ↦ by simp [h0] at hd⟩⟩

/-- **`W^{k,p}(Ω) ⊂ L^∞(Ω)` for `kp > n`** on bounded cone domains, `1 ≤ p < ∞`. -/
theorem MemWkp.memLp_top_of_hasConeCondition (hΩ : HasConeCondition (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (h : MemWkp μ Ω p k f)
    (hkp : n < k * p.toReal) : MemLp f ⊤ (μ.restrict Ω) := by
  rcases (Ω : Set E).eq_empty_or_nonempty with hΩe | ⟨x, hx⟩
  · rw [hΩe, Measure.restrict_empty]
    exact memLp_measure_zero
  have := nontrivial_of_hasConeCondition hΩ hx
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 finrank_pos
  have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  refine h.memLp_of_hasConeCondition hΩ hb hp1 hp le_top (Or.inr ?_)
  rw [ENNReal.toReal_top, inv_zero, sub_neg, inv_lt_iff_one_lt_mul₀ hP, div_mul_eq_mul_div,
    one_lt_div hn]
  exact hkp

/-- **The bootstrap `W^{k,p}(Ω) ⊂ W^{1,q}(Ω)`, `q > n`**: on a bounded open set with the cone
condition, for `1 ≤ p < ∞`, `k ≥ 1` and `kp > n`, every `f ∈ W^{k,p}(Ω; F)` lies in
`W^{1,q}(Ω; F)` for some finite `q ≥ p` with `q > n`. -/
theorem MemWkp.exists_memWkp_one_of_hasConeCondition (hΩ : HasConeCondition (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (h : MemWkp μ Ω p k f)
    (hk : 1 ≤ k) (hkp : n < k * p.toReal) :
    ∃ q : ℝ≥0∞, p ≤ q ∧ q ≠ ⊤ ∧ n < q.toReal ∧ MemWkp μ Ω q 1 f := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  rcases lt_or_ge n p.toReal with hnp | hpn
  · exact ⟨p, le_rfl, hp, hnp, h.of_le hk⟩
  have hn : (0 : ℝ) < n := hP.trans_le hpn
  have hL : Max.max (p.toReal⁻¹ - ((k : ℝ) - (1 : ℕ)) / n) 0 < n⁻¹ := by
    refine max_lt ?_ (inv_pos.2 hn)
    have : p.toReal⁻¹ < k / n := by
      rwa [inv_lt_iff_one_lt_mul₀ hP, div_mul_eq_mul_div, one_lt_div hn]
    rw [Nat.cast_one, sub_div, one_div]
    linarith
  obtain ⟨q, hq1, hqt, hq, hqL⟩ := ENNReal.exists_le_or_lt_toReal_inv hp1 hp
    (p.toReal⁻¹ - ((k : ℝ) - (1 : ℕ)) / n) (half_pos (sub_pos.2 hL))
  have hnq : n < q.toReal :=
    (inv_lt_inv₀ (ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hqt) hn).1 (by linarith)
  exact ⟨q, (ENNReal.toReal_le_toReal hp hqt).1 (hpn.trans hnq.le), hqt, hnq,
    h.memWkp_of_hasConeCondition hΩ hb hp1 hp hk hq1 hq⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup E] in
/-- `mp < n` iff `m/n < 1/p`, for `p, n > 0`. -/
private theorem mul_lt_iff_div_lt_inv {m p N : ℝ} (hp : 0 < p) (hN : 0 < N) :
    m * p < N ↔ m / N < p⁻¹ := by
  rw [div_lt_iff₀ hN, ← div_eq_inv_mul, lt_div_iff₀ hp]

/-- If `1/q = 1/p - m/n` with `m ≥ 0`, `mp < n` and `p ≥ 1`, then `q ≥ 1`. -/
private theorem one_le_of_inv_eq_sub {p q : ℝ≥0} {m N : ℝ} (hp : 1 ≤ p) (hm : 0 ≤ m)
    (hmp : m * p < N) (hq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - m / N) : (1 : ℝ≥0∞) ≤ q := by
  have hN : 0 < N := (by positivity : 0 ≤ m * p).trans_lt hmp
  have hq0 : (0 : ℝ) < q := by
    rw [← inv_pos, hq, sub_pos]
    exact (mul_lt_iff_div_lt_inv (zero_lt_one.trans_le hp) hN).1 hmp
  have h1 : (q : ℝ)⁻¹ ≤ 1 := by
    linarith [inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ p from hp), div_nonneg hm hN.le]
  exact_mod_cast (inv_le_one₀ hq0).1 h1

/-- **The critical embedding `W^{j+m,p}(Ω) ⊂ W^{j,q}(Ω)`**, `1/q = 1/p - m/n`: let `Ω` be open
with the cone condition (not necessarily bounded), `1 < p`, `mp < n`. Then every
`f ∈ W^{j+m,p}(Ω; F)` lies in `W^{j,q}(Ω; F)`. -/
theorem MemWkp.memWkp_of_hasConeCondition_critical (hΩ : HasConeCondition (Ω : Set E))
    {p q : ℝ≥0} (hp : 1 < p) {m : ℕ} (hmp : (m : ℝ) * p < n)
    (hq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - m / n) (h : MemWkp μ Ω p (j + m) f) :
    MemWkp μ Ω q j f := by
  induction m generalizing p with
  | zero =>
    rw [Nat.cast_zero, zero_div, sub_zero, inv_inj] at hq
    rw [NNReal.coe_injective hq]
    exact h
  | succ m ih =>
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hn : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hmp
    have hpn : p < (finrank ℝ E : ℝ≥0) := by
      have : (p : ℝ) ≤ (m + 1 : ℕ) * p := le_mul_of_one_le_left p.2 (by simp)
      exact_mod_cast this.trans_lt hmp
    have hr := inv_sobolevConjugate hp0 hpn
    -- the first step: `W^{j+m+1,p} ⊂ W^{j+m,p*}`
    refine ih (hp.trans (lt_sobolevConjugate hp0 hpn)) ?_ ?_ (memWkp_iff_weakIteratedFDeriv.2
      ⟨(h.of_le (by omega)).hasWeakFTaylorSeriesUpTo, fun i hi ↦
        (h.weakIteratedFDeriv_memWkp (by omega)).memLp_sobolevConjugate_of_hasConeCondition μ _ hΩ
          hp (by exact_mod_cast hpn)⟩)
    · rw [mul_lt_iff_div_lt_inv (by exact_mod_cast hp0) hn, Nat.cast_succ, add_div, one_div] at hmp
      rw [mul_lt_iff_div_lt_inv (by exact_mod_cast sobolevConjugate_pos hp0 hpn) hn, hr]
      linarith
    · rw [hq, hr, Nat.cast_succ]
      ring

/-- **The critical embedding `W^{1,1}(Ω) ⊂ L^{n/(n-1)}(Ω)` for finite-dimensional values**: on an
open set with the cone condition, `n ≥ 2`, every `g ∈ W^{1,1}(Ω; V)` with `V` finite-dimensional
lies in `L^{1*}(Ω; V)` (componentwise, from the real-valued case
`MemWkp.memLp_sobolevConjugate_one_of_hasConeCondition`). -/
theorem MemWkp.memLp_sobolevConjugate_one_of_hasConeCondition_of_finiteDimensional
    (hΩ : HasConeCondition (Ω : Set E)) (hn : 2 ≤ finrank ℝ E) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {g : E → V} (hg : MemWkp μ Ω 1 1 g) :
    MemLp g (sobolevConjugate (finrank ℝ E) 1) (μ.restrict Ω) := by
  set e := (Module.finBasis ℝ V).equivFunL
  obtain ⟨hg1, Dg, hDg, hDg1⟩ := memWkp_one_iff.1 hg
  have hc : ∀ i, MemLp (fun x ↦ e (g x) i) (sobolevConjugate (finrank ℝ E) 1)
      (μ.restrict Ω) := fun i ↦ by
    set ℓ : V →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (e : V →L[ℝ] (Fin _ → ℝ))
    have hℓ : MemWkp μ Ω 1 1 (fun x ↦ ℓ (g x)) := memWkp_one_iff.2
      ⟨ℓ.lipschitzWith.comp_memLp (map_zero ℓ) hg1, _, hDg.continuousLinearMap_comp ℓ,
        (ContinuousLinearMap.compL ℝ E V ℝ ℓ).lipschitzWith.comp_memLp (map_zero _) hDg1⟩
    exact MemWkp.memLp_sobolevConjugate_one_of_hasConeCondition μ hΩ hn hℓ
  have he : MemLp (fun x ↦ e (g x)) (sobolevConjugate (finrank ℝ E) 1) (μ.restrict Ω) :=
    memLp_pi_iff.2 hc
  have := (e.symm : (Fin _ → ℝ) →L[ℝ] V).lipschitzWith.comp_memLp (map_zero _) he
  convert this using 1
  funext x
  simp

/-- **The critical embedding for `p = 1`**, `W^{j+m,1}(Ω) ⊂ W^{j,q}(Ω)` with `1/q = 1 - m/n`: let
`Ω` be open with the cone condition (not necessarily bounded), `F` finite-dimensional, `n ≥ 2`
and `1 ≤ m < n`. Then every `f ∈ W^{j+m,1}(Ω; F)` lies in `W^{j,q}(Ω; F)`. -/
theorem MemWkp.memWkp_of_hasConeCondition_critical_one [FiniteDimensional ℝ F]
    (hΩ : HasConeCondition (Ω : Set E)) (hn : 2 ≤ finrank ℝ E) {q : ℝ≥0} {m : ℕ} (hm : 1 ≤ m)
    (hmn : m < finrank ℝ E) (hq : (q : ℝ)⁻¹ = 1 - m / n) (h : MemWkp μ Ω 1 (j + m) f) :
    MemWkp μ Ω q j f := by
  obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast two_pos.trans_le hn
  have hn1 : ((1 : ℝ≥0)) < (finrank ℝ E : ℝ≥0) := by exact_mod_cast hn
  have hr := inv_sobolevConjugate one_pos hn1
  rw [NNReal.coe_one, inv_one] at hr
  -- the first step `W^{j+m+1,1} ⊂ W^{j+m,1*}`, then the critical embedding from `1* > 1`
  refine MemWkp.memWkp_of_hasConeCondition_critical hΩ (m := m)
    (lt_sobolevConjugate one_pos hn1) ?_ ?_ (memWkp_iff_weakIteratedFDeriv.2
      ⟨(h.of_le (by omega)).hasWeakFTaylorSeriesUpTo, fun i hi ↦
        (h.weakIteratedFDeriv_memWkp (by omega)
        ).memLp_sobolevConjugate_one_of_hasConeCondition_of_finiteDimensional hΩ hn⟩)
  · rw [mul_lt_iff_div_lt_inv (by exact_mod_cast sobolevConjugate_pos one_pos hn1) hn0, hr,
      lt_sub_iff_add_lt, ← one_div, ← add_div, div_lt_one hn0]
    exact_mod_cast hmn
  · rw [hq, hr, Nat.cast_succ]
    ring

end Membership

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p q : ℝ≥0∞} {j k : ℕ}

local notation "n" => (finrank ℝ E : ℝ)

omit [μ.IsAddHaarMeasure] in
/-- A bound `‖D^j u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{k,p}(Ω)}` from an inclusion of function spaces. -/
private theorem exists_eLpNorm_weakIteratedFDeriv_le_enorm_of_memWkp [IsFiniteMeasureOnCompacts μ]
    [Fact (1 ≤ p)]
    (hq1 : 1 ≤ q) (h : ∀ ⦃f : E → F⦄, MemWkp μ Ω p k f → MemWkp μ Ω q j f) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω p k F,
      eLpNorm (weakIteratedFDeriv μ Ω j u) q (μ.restrict Ω) ≤ C * ‖u‖ₑ := by
  have : Fact (1 ≤ q) := ⟨hq1⟩
  set T := WkpSpace.inclusionOfMemWkp μ Ω F h
  refine ⟨‖T‖ₑ, eNorm_lt_top, fun u ↦ ?_⟩
  calc eLpNorm (weakIteratedFDeriv μ Ω j u) q (μ.restrict Ω)
      = eLpNorm (weakIteratedFDeriv μ Ω j (T u)) q (μ.restrict Ω) :=
        eLpNorm_congr_ae (weakIteratedFDeriv_congr_ae (WkpSpace.coeFn_inclusionOfMemWkp h u)).symm
    _ ≤ ‖T u‖ₑ := WkpSpace.eLpNorm_weakIteratedFDeriv_le_enorm (T u) le_rfl
    _ ≤ ‖T‖ₑ * ‖u‖ₑ := T.le_opENorm u

omit [μ.IsAddHaarMeasure] in
/-- A bound `‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{k,p}(Ω)}` from an inclusion `W^{k,p}(Ω; F) ⊂ L^q(Ω; F)`. -/
private theorem exists_eLpNorm_le_enorm_of_memLp [IsFiniteMeasureOnCompacts μ] [Fact (1 ≤ p)]
    (hq1 : 1 ≤ q) (h : ∀ ⦃f : E → F⦄, MemWkp μ Ω p k f → MemLp f q (μ.restrict Ω)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω p k F, eLpNorm u q (μ.restrict Ω) ≤ C * ‖u‖ₑ := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_weakIteratedFDeriv_le_enorm_of_memWkp (j := 0) hq1
    fun f hf ↦ memWkp_zero_iff.2 (h hf)
  refine ⟨C, hC, fun u ↦ le_of_eq_of_le ?_ (hle u)⟩
  rw [weakIteratedFDeriv_zero]
  exact (eLpNorm_linearIsometryEquiv_comp (continuousMultilinearCurryFin0 ℝ E F).symm u).symm

/-- **`‖D^j u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{k,p}(Ω)}` on bounded cone domains**: let `Ω` be bounded and
open with the cone condition, `1 ≤ p < ∞`, `j ≤ k` and `1 ≤ q ≤ ∞` with `q ≤ p` or
`1/q > 1/p - (k - j)/n`. Then there is `C < ∞` with
`‖D^j u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{k,p}(Ω)}` for all `u ∈ W^{k,p}(Ω; F)`. -/
theorem HasConeCondition.exists_eLpNorm_weakIteratedFDeriv_le_enorm
    (hΩ : HasConeCondition (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E)) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (hjk : j ≤ k) (hq1 : 1 ≤ q)
    (hpq : q ≤ p ∨ p.toReal⁻¹ - ((k : ℝ) - j) / n < q.toReal⁻¹) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω p k F,
      eLpNorm (weakIteratedFDeriv μ Ω j u) q (μ.restrict Ω) ≤ C * ‖u‖ₑ :=
  exists_eLpNorm_weakIteratedFDeriv_le_enorm_of_memWkp hq1 fun _ hf ↦
    hf.memWkp_of_hasConeCondition hΩ hb Fact.out hp hjk hq1 hpq

/-- **`W^{k,p}(Ω) ↪ L^q(Ω)`, all orders `k`**, on bounded cone domains: for `1 ≤ p < ∞` and
`1 ≤ q ≤ ∞` with `q ≤ p` or `1/q > 1/p - k/n`, there is `C < ∞` with
`‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{k,p}(Ω)}` for all `u ∈ W^{k,p}(Ω; F)`. -/
theorem HasConeCondition.exists_eLpNorm_le_enorm_higherOrder (hΩ : HasConeCondition (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hq1 : 1 ≤ q)
    (hpq : q ≤ p ∨ p.toReal⁻¹ - k / n < q.toReal⁻¹) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω p k F, eLpNorm u q (μ.restrict Ω) ≤ C * ‖u‖ₑ :=
  exists_eLpNorm_le_enorm_of_memLp hq1 fun _ hf ↦
    hf.memLp_of_hasConeCondition hΩ hb Fact.out hp hq1 hpq

/-- **`W^{k,p}(Ω) ↪ L^∞(Ω)` for `kp > n`** on bounded cone domains, `1 ≤ p < ∞`: there is
`C < ∞` with `‖u‖_{L^∞(Ω)} ≤ C ‖u‖_{W^{k,p}(Ω)}` for all `u ∈ W^{k,p}(Ω; F)`. -/
theorem HasConeCondition.exists_eLpNorm_top_le_enorm_higherOrder
    (hΩ : HasConeCondition (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E)) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (hkp : n < k * p.toReal) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω p k F, eLpNorm u ⊤ (μ.restrict Ω) ≤ C * ‖u‖ₑ :=
  exists_eLpNorm_le_enorm_of_memLp le_top fun _ hf ↦
    hf.memLp_top_of_hasConeCondition hΩ hb Fact.out hp hkp

/-- **`W^{2,2}(Ω) ↪ L^∞(Ω)` in dimension `n ≤ 3`** on bounded cone domains: there is `C < ∞` with
`‖u‖_{L^∞(Ω)} ≤ C ‖u‖_{W^{2,2}(Ω)}` for all `u ∈ W^{2,2}(Ω; F)`. -/
theorem HasConeCondition.exists_eLpNorm_top_le_enorm_two_two (hΩ : HasConeCondition (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (hn : finrank ℝ E ≤ 3) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω 2 2 F, eLpNorm u ⊤ (μ.restrict Ω) ≤ C * ‖u‖ₑ :=
  hΩ.exists_eLpNorm_top_le_enorm_higherOrder hb ENNReal.ofNat_ne_top (by
    have : (finrank ℝ E : ℝ) ≤ 3 := by exact_mod_cast hn
    rw [ENNReal.toReal_ofNat]
    push_cast
    linarith)

/-- **The critical embedding `W^{k,p}(Ω) ↪ L^q(Ω)`, `1/q = 1/p - k/n`**, on open sets with the
cone condition (not necessarily bounded), `1 < p`, `kp < n`: there is `C < ∞` with
`‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{k,p}(Ω)}` for all `u ∈ W^{k,p}(Ω; F)`. -/
theorem HasConeCondition.exists_eLpNorm_le_enorm_critical (hΩ : HasConeCondition (Ω : Set E))
    {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) (hkp : (k : ℝ) * p < n)
    (hq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - k / n) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω p k F, eLpNorm u q (μ.restrict Ω) ≤ C * ‖u‖ₑ :=
  exists_eLpNorm_le_enorm_of_memLp (one_le_of_inv_eq_sub hp.le (Nat.cast_nonneg k) hkp hq)
    fun _ hf ↦ (MemWkp.memWkp_of_hasConeCondition_critical (j := 0) hΩ hp hkp hq
      (by rwa [zero_add])).memLp

/-- **The critical embedding `W^{k,1}(Ω) ↪ L^q(Ω)`, `1/q = 1 - k/n`**, on open sets with the cone
condition (not necessarily bounded), `F` finite-dimensional, `n ≥ 2`, `1 ≤ k < n`: there is
`C < ∞` with `‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{k,1}(Ω)}` for all `u ∈ W^{k,1}(Ω; F)`. -/
theorem HasConeCondition.exists_eLpNorm_le_enorm_critical_one [FiniteDimensional ℝ F]
    (hΩ : HasConeCondition (Ω : Set E)) (hn : 2 ≤ finrank ℝ E) {q : ℝ≥0} (hk : 1 ≤ k)
    (hkn : k < finrank ℝ E) (hq : (q : ℝ)⁻¹ = 1 - k / n) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω 1 k F, eLpNorm u q (μ.restrict Ω) ≤ C * ‖u‖ₑ :=
  exists_eLpNorm_le_enorm_of_memLp (one_le_of_inv_eq_sub (p := 1) (m := k) (N := n) le_rfl
    (Nat.cast_nonneg k) (by simpa using hkn) (by simpa using hq)) fun _ hf ↦
      (MemWkp.memWkp_of_hasConeCondition_critical_one (j := 0) hΩ hn hk hkn hq
        (by rwa [zero_add])).memLp

end Bundled

end PDEResLib
