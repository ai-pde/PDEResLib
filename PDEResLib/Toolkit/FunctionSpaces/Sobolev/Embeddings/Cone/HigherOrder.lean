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
  have hPi : n⁻¹ ≤ p.toReal⁻¹ := inv_anti₀ hP hpn
  set a := p.toReal⁻¹ - ((k : ℝ) - 1) / n with ha
  have hak : a < n⁻¹ := by
    have : p.toReal⁻¹ < k / n := by
      rw [inv_lt_iff_one_lt_mul₀ hP, div_mul_eq_mul_div, one_lt_div hn]
      exact hkp
    rw [ha, sub_div, div_eq_mul_inv 1 n, one_mul]
    linarith
  set x := (Max.max a 0 + n⁻¹) / 2 with hx
  have hn0 : 0 < n⁻¹ := inv_pos.2 hn
  have hxn : x < n⁻¹ := by rw [hx]; linarith [max_lt hak hn0]
  have hx0 : 0 < x := by rw [hx]; linarith [le_max_right a 0]
  have hxa : a < x := by rw [hx]; linarith [le_max_left a 0, max_lt hak hn0]
  set q := (ENNReal.ofReal x)⁻¹
  have hqx : q.toReal⁻¹ = x := ENNReal.toReal_inv_inv_ofReal hx0.le
  have hq1 : 1 ≤ q := ENNReal.one_le_inv_ofReal (hxn.le.trans (hPi.trans
    (inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp hp1))))
  have hqt : q ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hx0).ne'
  refine ⟨q, (ENNReal.le_iff_toReal_inv_le hp1 hq1).2 (hqx ▸ hxn.le.trans hPi), hqt, ?_,
    h.memWkp_of_hasConeCondition hΩ hb hp1 hp hk hq1
      (Or.inr (by rw [hqx, Nat.cast_one]; exact hxa))⟩
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hqt
  rw [← hqx] at hxn
  exact (inv_lt_inv₀ hq0 hn).1 hxn

/-- **The critical embedding `W^{j+m,p}(Ω) ⊂ W^{j,q}(Ω)`**, `1/q = 1/p - m/n`: let `Ω` be open
with the cone condition (not necessarily bounded), `1 < p`, `mp < n`. Then every
`f ∈ W^{j+m,p}(Ω; F)` lies in `W^{j,q}(Ω; F)`. -/
theorem MemWkp.memWkp_of_hasConeCondition_critical (hΩ : HasConeCondition (Ω : Set E))
    {p q : ℝ≥0} (hp : 1 < p) {m : ℕ} (hmp : (m : ℝ) * p < n)
    (hq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - m / n) (h : MemWkp μ Ω p (j + m) f) :
    MemWkp μ Ω q j f := by
  have hP : (1 : ℝ) < p := hp
  induction m generalizing j q with
  | zero =>
    have hqp : q = p := by
      rw [Nat.cast_zero, zero_div, sub_zero, inv_inj] at hq
      exact NNReal.coe_injective hq
    rw [hqp]
    exact h
  | succ m ih =>
    have hn : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hmp
    have hmp' : (m : ℝ) * p < n := by push_cast at hmp; linarith
    -- the intermediate exponent `r`, `1/r = x = 1/p - m/n`
    have hp0 : (0 : ℝ) < p := by linarith
    have hkey : ((m : ℝ) + 1) / n < (p : ℝ)⁻¹ := by
      rw [div_lt_iff₀ hn, ← div_eq_inv_mul, lt_div_iff₀ hp0]
      push_cast at hmp
      linarith
    set x := (p : ℝ)⁻¹ - m / n with hxdef
    have hxn : n⁻¹ < x := by
      have e : ((m : ℝ) + 1) / n - m / n = n⁻¹ := by rw [add_div, one_div]; ring
      rw [hxdef]
      linarith
    have hx : 0 < x := (inv_pos.2 hn).trans hxn
    have hx1 : x < 1 := by
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hP
      have : (0 : ℝ) ≤ m / n := by positivity
      rw [hxdef]
      linarith
    set r : ℝ≥0 := x⁻¹.toNNReal with hrdef
    have hrx : (r : ℝ) = x⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hx.le)
    have hr : (r : ℝ)⁻¹ = (p : ℝ)⁻¹ - m / n := by rw [hrx, inv_inv]
    have hf : MemWkp μ Ω r (j + 1) f := ih hmp' hr (by rwa [Nat.add_right_comm, add_assoc])
    have hr0 : (0 : ℝ) < r := by rw [hrx]; positivity
    have hr1 : 1 < r := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_one, hrx]
      exact one_lt_inv₀ hx |>.2 hx1
    have hrn : (r : ℝ) < n := by
      rw [hrx]
      exact (inv_lt_comm₀ hx hn).2 hxn
    have hqr : sobolevConjugate (finrank ℝ E) r = q := by
      refine NNReal.coe_injective (inv_injective ?_)
      rw [inv_sobolevConjugate (by exact_mod_cast hr0) (by exact_mod_cast hrn), hr, hq]
      push_cast
      ring
    refine memWkp_iff_weakIteratedFDeriv.2 ⟨(hf.of_le (by omega)).hasWeakFTaylorSeriesUpTo,
      fun i hi ↦ ?_⟩
    have hD : MemWkp μ Ω r 1 (weakIteratedFDeriv μ Ω i f) :=
      hf.weakIteratedFDeriv_memWkp (by omega)
    rw [← hqr]
    exact hD.memLp_sobolevConjugate_of_hasConeCondition μ _ hΩ hr1 hrn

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
  have hn0 : (0 : ℝ) < n := by
    have : (0 : ℝ) < 2 := two_pos
    exact this.trans_le (by exact_mod_cast hn)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  -- the first step: `W^{j+m,1} ⊂ W^{j+m-1,1*}`
  set r := sobolevConjugate (finrank ℝ E) 1
  have hr : (r : ℝ)⁻¹ = 1 - n⁻¹ := by
    rw [inv_sobolevConjugate one_pos (by exact_mod_cast hn1), NNReal.coe_one, inv_one]
  have hstep : MemWkp μ Ω r (j + (m - 1)) f := by
    have h' : MemWkp μ Ω 1 (j + (m - 1) + 1) f := by
      rwa [show j + (m - 1) + 1 = j + m by omega]
    refine memWkp_iff_weakIteratedFDeriv.2 ⟨(h'.of_le (by omega)).hasWeakFTaylorSeriesUpTo,
      fun i hi ↦ ?_⟩
    exact (h'.weakIteratedFDeriv_memWkp (k := 1) (by omega)
      ).memLp_sobolevConjugate_one_of_hasConeCondition_of_finiteDimensional hΩ hn
  -- the remaining steps: the critical embedding from `r > 1`
  have hr1 : 1 < r :=
    lt_sobolevConjugate one_pos (by exact_mod_cast (show 1 < finrank ℝ E by omega))
  refine MemWkp.memWkp_of_hasConeCondition_critical hΩ hr1 (m := m - 1) ?_ ?_ hstep
  · have hm' : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
    have hr0 : (0 : ℝ) < r := zero_lt_one.trans (by exact_mod_cast hr1)
    rw [hm', ← lt_div_iff₀ hr0, div_eq_mul_inv, hr, mul_sub, mul_one, mul_inv_cancel₀ hn0.ne']
    linarith
  · rw [hq, hr, Nat.cast_sub hm, Nat.cast_one]
    field_simp
    ring

end Membership

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p q : ℝ≥0∞} {j k : ℕ}

local notation "n" => (finrank ℝ E : ℝ)

omit [μ.IsAddHaarMeasure] in
/-- `‖D^i u‖_{L^q(Ω)} ≤ ‖u‖_{W^{j,q}(Ω)}` for `i ≤ j` (operator norms pointwise). -/
theorem WkpSpace.eLpNorm_weakIteratedFDeriv_le_enorm [Fact (1 ≤ q)] (u : WkpSpace μ Ω q j F)
    {i : ℕ} (hi : i ≤ j) :
    eLpNorm (weakIteratedFDeriv μ Ω i u) q (μ.restrict Ω) ≤ ‖u‖ₑ := by
  refine le_trans ?_ (WkpSpace.homogeneousWkpENorm_le_enorm u hi)
  rw [homogeneousWkpENorm_of_exists ⟨_, u.memWkp.hasWeakFTaylorSeriesUpTo.of_le hi⟩]
  exact eLpNorm_mono (u.memWkp.memLp_weakIteratedFDeriv hi).aestronglyMeasurable fun x ↦
      FrobeniusMultilinear.norm_le_norm_toFrobenius _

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
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω p k F, eLpNorm u q (μ.restrict Ω) ≤ C * ‖u‖ₑ := by
  obtain ⟨C, hC, hle⟩ := hΩ.exists_eLpNorm_weakIteratedFDeriv_le_enorm (μ := μ) (F := F) hb hp
    (Nat.zero_le k) hq1 (by simpa only [Nat.cast_zero, sub_zero] using hpq)
  refine ⟨C, hC, fun u ↦ le_of_eq_of_le ?_ (hle u)⟩
  rw [weakIteratedFDeriv_zero]
  exact (eLpNorm_congr_norm_ae (by fun_prop) (by fun_prop) (Filter.Eventually.of_forall fun x ↦
    LinearIsometryEquiv.norm_map _ _)).symm

/-- **`W^{k,p}(Ω) ↪ L^∞(Ω)` for `kp > n`** on bounded cone domains, `1 ≤ p < ∞`: there is
`C < ∞` with `‖u‖_{L^∞(Ω)} ≤ C ‖u‖_{W^{k,p}(Ω)}` for all `u ∈ W^{k,p}(Ω; F)`. -/
theorem HasConeCondition.exists_eLpNorm_top_le_enorm_higherOrder
    (hΩ : HasConeCondition (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E)) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (hkp : n < k * p.toReal) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω p k F, eLpNorm u ⊤ (μ.restrict Ω) ≤ C * ‖u‖ₑ := by
  have : Fact ((1 : ℝ≥0∞) ≤ ⊤) := ⟨le_top⟩
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_weakIteratedFDeriv_le_enorm_of_memWkp (μ := μ) (Ω := Ω)
    (F := F) (p := p) (k := k) (j := 0) le_top fun f hf ↦ memWkp_zero_iff.2
      (hf.memLp_top_of_hasConeCondition hΩ hb Fact.out hp hkp)
  refine ⟨C, hC, fun u ↦ le_of_eq_of_le ?_ (hle u)⟩
  rw [weakIteratedFDeriv_zero]
  exact (eLpNorm_congr_norm_ae (by fun_prop) (by fun_prop) (Filter.Eventually.of_forall fun x ↦
    LinearIsometryEquiv.norm_map _ _)).symm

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
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω p k F, eLpNorm u q (μ.restrict Ω) ≤ C * ‖u‖ₑ := by
  have hq1 : (1 : ℝ≥0∞) ≤ q := by
    have hn : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hkp
    have hP : (1 : ℝ) < p := hp
    have : (q : ℝ)⁻¹ < 1 := by
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hP
      have : (0 : ℝ) ≤ k / n := by positivity
      linarith
    have hq0 : (0 : ℝ) < q := by
      rw [← inv_pos, hq, sub_pos, div_lt_iff₀ hn, ← div_eq_inv_mul, lt_div_iff₀ (by linarith)]
      exact hkp
    have h1q : (1 : ℝ≥0) ≤ q := by exact_mod_cast ((inv_lt_one₀ hq0).1 this).le
    exact_mod_cast h1q
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_weakIteratedFDeriv_le_enorm_of_memWkp (μ := μ) (Ω := Ω)
    (F := F) (p := p) (k := k) (j := 0) hq1 fun f hf ↦
      MemWkp.memWkp_of_hasConeCondition_critical hΩ hp hkp hq (by rwa [zero_add])
  refine ⟨C, hC, fun u ↦ le_of_eq_of_le ?_ (hle u)⟩
  rw [weakIteratedFDeriv_zero]
  exact (eLpNorm_congr_norm_ae (by fun_prop) (by fun_prop) (Filter.Eventually.of_forall fun x ↦
    LinearIsometryEquiv.norm_map _ _)).symm

/-- **The critical embedding `W^{k,1}(Ω) ↪ L^q(Ω)`, `1/q = 1 - k/n`**, on open sets with the cone
condition (not necessarily bounded), `F` finite-dimensional, `n ≥ 2`, `1 ≤ k < n`: there is
`C < ∞` with `‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{k,1}(Ω)}` for all `u ∈ W^{k,1}(Ω; F)`. -/
theorem HasConeCondition.exists_eLpNorm_le_enorm_critical_one [FiniteDimensional ℝ F]
    (hΩ : HasConeCondition (Ω : Set E)) (hn : 2 ≤ finrank ℝ E) {q : ℝ≥0} (hk : 1 ≤ k)
    (hkn : k < finrank ℝ E) (hq : (q : ℝ)⁻¹ = 1 - k / n) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω 1 k F, eLpNorm u q (μ.restrict Ω) ≤ C * ‖u‖ₑ := by
  have hq1 : (1 : ℝ≥0∞) ≤ q := by
    have hn0 : (0 : ℝ) < n := by
      have : (0 : ℝ) < 2 := two_pos
      exact this.trans_le (by exact_mod_cast hn)
    have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
    have hqi : (q : ℝ)⁻¹ < 1 := by
      have : (0 : ℝ) < k / n := div_pos (by exact_mod_cast hk) hn0
      linarith
    have hq0 : (0 : ℝ) < q := by
      rw [← inv_pos, hq, sub_pos, div_lt_one hn0]
      exact hkn'
    have h1q : (1 : ℝ≥0) ≤ q := by exact_mod_cast ((inv_lt_one₀ hq0).1 hqi).le
    exact_mod_cast h1q
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_weakIteratedFDeriv_le_enorm_of_memWkp (μ := μ) (Ω := Ω)
    (F := F) (p := 1) (k := k) (j := 0) hq1 fun f hf ↦
      MemWkp.memWkp_of_hasConeCondition_critical_one hΩ hn hk hkn hq (by rwa [zero_add])
  refine ⟨C, hC, fun u ↦ le_of_eq_of_le ?_ (hle u)⟩
  rw [weakIteratedFDeriv_zero]
  exact (eLpNorm_congr_norm_ae (by fun_prop) (by fun_prop) (Filter.Eventually.of_forall fun x ↦
    LinearIsometryEquiv.norm_map _ _)).symm

end Bundled

end PDEResLib
