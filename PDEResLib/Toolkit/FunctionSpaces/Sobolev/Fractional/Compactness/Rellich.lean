import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv

/-!
# The fractional Rellich theorem `W^{σ,p}(Ω) ⋐ Lᵖ(Ω)`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a
finite-dimensional real normed space, `1 ≤ p < ∞` and `σ > 0`. This file proves that on a bounded
measurable set `Ω ⊆ E` with the **uniform interior shift property** (every point of `Ω` lies
within `R ρ` of the centre of a closed ball of radius `ρ` contained in `Ω`, for all small `ρ`), a
family of functions with uniformly bounded `‖u‖_{Lᵖ(Ω)}` and Gagliardo seminorm
`[u]_{W^{σ,p}(Ω)}` is totally bounded in `Lᵖ(Ω; F)`. Bounded convex sets with nonempty interior
have the property, so `W^{σ,p}(Ω) ⋐ Lᵖ(Ω)` on every bounded convex open set; combined with the
integer-order Rellich theorem this gives `W^{k+σ,p}(Ω) ⋐ W^{k,p}(Ω)` there. The bundled form
(`W^{s,p}(Ω; F) → W^{⌊s⌋₊,p}(Ω; F)` is a compact operator) is in
`Sobolev/Fractional/Compactness/RellichSpace.lean`.

## Main results

The uniform interior shift property `PDEResLib.HasUniformInteriorShift Ω` (there are `R` and
`ρ₀ > 0` such that for `0 < ρ ≤ ρ₀` every `x ∈ Ω` satisfies `‖x - y‖ ≤ R ρ` for some `y` with
`closedBall y ρ ⊆ Ω`) is defined in `Sobolev/Fractional/Defs.lean`.

* `PDEResLib.HasUniformInteriorShift.of_convex`,
  `PDEResLib.HasUniformInteriorShift.of_isOpen_convex`: bounded convex sets containing a ball,
  and bounded convex open sets, have the uniform interior shift property.
* `PDEResLib.eLpNorm_sub_rpow_le_fracDiffENorm`: **the approximation estimate**. If `a x` is the
  average of `g` over a ball `closedBall y ρ ⊆ Ω` with `‖x - y‖ ≤ R ρ`, for every `x ∈ Ω`, then
  `‖g - a‖ᵖ_{Lᵖ(Ω)} ≤ (R + 1)^{n + σp} ρ^{σp} μ(B(0, 1))⁻¹ [g]ᵖ_{W^{σ,p}(Ω)}`, `n = dim E`.
* `PDEResLib.exists_measurable_index`: a measurable choice of cells of a finite measurable cover.
* `PDEResLib.totallyBounded_setOf_fracDiffENorm_le`: **the fractional Rellich theorem** under the
  uniform interior shift property; sequence form
  `PDEResLib.exists_subseq_tendsto_eLpNorm_of_fracDiffENorm_le`.
* `PDEResLib.totallyBounded_setOf_fracDiffENorm_le_of_convex`,
  `PDEResLib.exists_subseq_tendsto_eLpNorm_of_fracDiffENorm_le_of_convex`:
  **`W^{σ,p}(Ω) ⋐ Lᵖ(Ω)` on bounded convex open sets**.
* `PDEResLib.totallyBounded_setOf_weakIteratedFDeriv_of_convex`,
  `MemWkp.exists_subseq_tendsto_of_fracDiffENorm_le_of_convex`: **`W^{k+σ,p}(Ω) ⋐ W^{k,p}(Ω)` on
  bounded convex open sets**: for `f` bounded in `W^{k,p}(Ω)` with `[D^k f]_{W^{σ,p}(Ω)}` bounded,
  every `D^j f`, `j ≤ k`, ranges in a totally bounded subset of `Lᵖ(Ω)`, and a sequence has a
  subsequence along which all `D^j fₙ` converge in `Lᵖ(Ω)`. They are instances of the
  domain-independent reductions
  `PDEResLib.totallyBounded_setOf_weakIteratedFDeriv_of_totallyBounded` (the `W^{1,p}` and
  order-`σ` Rellich theorems give the `W^{k+σ,p}` one) and
  `MemWkp.exists_subseq_tendsto_of_totallyBounded` (a common subsequence for all `D^j fₙ`); the
  cone-condition and Lipschitz instances are in `Sobolev/Fractional/Cone/Compactness.lean` and
  `Sobolev/Fractional/Cone/LipschitzDomain.lean`.

## Implementation notes

* **No mollification, no Arzelà–Ascoli.** Cover `Ω` by finitely many balls `B(xᵢ, ρ)`, `xᵢ ∈ Ω`,
  and shift each centre into a ball `B(yᵢ, ρ) ⊆ Ω`. The approximant of `u` is the step function
  equal to the average of `u` over `B(yᵢ, ρ)` on the `i`-th cell of a measurable partition
  subordinate to the cover. By Jensen's inequality its distance to `u` is `O(ρ^σ [u]_{σ,p})`; the
  step functions with bounded values on a fixed partition form the image of a ball of
  `Fin (N + 1) → F` under a Lipschitz map, hence a totally bounded set.
* The shift property is stated pointwise, with no measurable choice of the shifted centres: the
  measurable partition is built from the finite cover (`Nat.find` over the cells).
* `Ω` is an arbitrary bounded measurable set; no boundary regularity is assumed beyond the shift
  property. Bounded Lipschitz domains have the property as well (shift along the cone direction
  of a chart); that instance belongs to the Lipschitz-domain layer.
* For convex sets the shifted centre of `x` is `x + (ρ / r) (c - x)`, the image of `x` under the
  homothety of ratio `1 - ρ / r` centred at the centre `c` of a ball `B(c, r) ⊆ Ω`, as in the
  dilation argument of `Sobolev/Calculus/Approximation/Dilation/Convex.lean`.
* The higher-order statements measure `D^j f` in the operator norm, as `MemWkp` does; no inner
  product on `E` is needed. The integer-order part uses
  `PDEResLib.totallyBounded_setOf_memWkp_of_convex` for `D^j f ∈ W^{1,p}(Ω; E [×j]→L[ℝ] F)`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### The uniform interior shift property -/

section Shift

variable {E : Type*} [NormedAddCommGroup E]

/-- The empty set has the uniform interior shift property. -/
theorem hasUniformInteriorShift_empty : HasUniformInteriorShift (∅ : Set E) :=
  ⟨0, 1, one_pos, fun _ _ _ _ hx => hx.elim⟩

variable [NormedSpace ℝ E]

/-- **Convex sets containing a ball**: a bounded convex set `Ω ⊇ closedBall c r`, `r > 0`, has the
uniform interior shift property: for `x ∈ Ω` and `0 < ρ ≤ r`, the ball of radius `ρ` around
`x + (ρ / r) (c - x)` lies in `Ω`. -/
theorem HasUniformInteriorShift.of_convex {Ω : Set E} (hΩc : Convex ℝ Ω)
    (hΩb : Bornology.IsBounded Ω) {c : E} {r : ℝ} (hr : 0 < r) (hcr : closedBall c r ⊆ Ω) :
    HasUniformInteriorShift Ω := by
  obtain ⟨R₁, hR₁⟩ := (isBounded_iff_subset_closedBall c).1 hΩb
  refine ⟨R₁ / r, r, hr, fun ρ hρ hρr x hx => ⟨x + (ρ / r) • (c - x), fun z hz => ?_, ?_⟩⟩
  · set t := ρ / r with ht
    have ht0 : 0 < t := div_pos hρ hr
    have ht1 : t ≤ 1 := (div_le_one hr).2 hρr
    have hw : c + t⁻¹ • (z - (x + t • (c - x))) ∈ Ω := by
      refine hcr ?_
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 ht0), ht, inv_div]
      rw [mem_closedBall, dist_eq_norm] at hz
      calc r / ρ * ‖z - (x + t • (c - x))‖ ≤ r / ρ * ρ :=
            mul_le_mul_of_nonneg_left hz (div_nonneg hr.le hρ.le)
        _ = r := div_mul_cancel₀ r hρ.ne'
    have h := hΩc hx hw (sub_nonneg.2 ht1) ht0.le (sub_add_cancel 1 t)
    convert h using 1
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    module
  · rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le hr.le),
      div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm R₁ ρ]
    have hxc : ‖c - x‖ ≤ R₁ := by
      rw [← dist_eq_norm, dist_comm]
      exact hR₁ hx
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxc hρ.le) hr.le

/-- **Bounded convex open sets** have the uniform interior shift property. -/
theorem HasUniformInteriorShift.of_isOpen_convex {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω) : HasUniformInteriorShift Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact hasUniformInteriorShift_empty
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩo c hc
  exact .of_convex hΩc hΩb (half_pos hε) ((closedBall_subset_ball (half_lt_self hε)).trans hεΩ)

end Shift

/-! ### The approximation estimate -/

section Approximation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Set E} {p : ℝ≥0∞} {σ : ℝ}

local notation "n" => (Module.finrank ℝ E : ℝ)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ F] [CompleteSpace F] in
/-- Comparison with the difference quotient at distance at most `D`:
`‖v‖ₑᵖ ≤ D^{n + σp} ‖v‖ₑᵖ / ‖x - z‖ₑ^{n + σp}` if `‖x - z‖ ≤ D` (and `v = 0` if `x = z`). -/
private theorem rpow_le_mul_div_of_norm_le {q e D : ℝ} (hq : 0 < q) (he : 0 ≤ e) {x z : E}
    (hxz : ‖x - z‖ ≤ D) {v : F} (hv : x = z → v = 0) :
    ‖v‖ₑ ^ q ≤ ENNReal.ofReal (D ^ e) * (‖v‖ₑ ^ q / ‖x - z‖ₑ ^ e) := by
  rcases eq_or_ne x z with rfl | hne
  · simp [hv rfl, ENNReal.zero_rpow_of_pos hq]
  have hd0 : ‖x - z‖ₑ ^ e ≠ 0 :=
    (ENNReal.rpow_pos (enorm_pos.2 (sub_ne_zero.2 hne)) enorm_ne_top).ne'
  have hdt : ‖x - z‖ₑ ^ e ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg he enorm_ne_top
  calc ‖v‖ₑ ^ q = ‖v‖ₑ ^ q / ‖x - z‖ₑ ^ e * ‖x - z‖ₑ ^ e := (ENNReal.div_mul_cancel hd0 hdt).symm
    _ ≤ ‖v‖ₑ ^ q / ‖x - z‖ₑ ^ e * ENNReal.ofReal (D ^ e) := by
        gcongr
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) he]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hxz he)
    _ = _ := mul_comm _ _

/-- **The approximation estimate**: let `1 ≤ p < ∞`, `σ ≥ 0`, `g ∈ Lᵖ(Ω)`, `R ≥ 0` and `ρ > 0`, and
let `a x` be, for every `x ∈ Ω`, the average of `g` over a ball `closedBall y ρ ⊆ Ω` with
`‖x - y‖ ≤ R ρ`. Then
`‖g - a‖ᵖ_{Lᵖ(Ω)} ≤ (R + 1)^{n + σp} ρ^{σp} μ(B(0, 1))⁻¹ [g]ᵖ_{W^{σ,p}(Ω)}`, `n = dim E`. -/
theorem eLpNorm_sub_rpow_le_fracDiffENorm (hp : 1 ≤ p) (hp' : p ≠ ∞) (hΩ : MeasurableSet Ω)
    (hσ : 0 ≤ σ) {g a : E → F} (hg : MemLp g p (μ.restrict Ω))
    (ham : AEStronglyMeasurable a (μ.restrict Ω)) {R ρ : ℝ} (hR : 0 ≤ R)
    (hρ : 0 < ρ) (ha : ∀ x ∈ Ω, ∃ y, closedBall y ρ ⊆ Ω ∧ ‖x - y‖ ≤ R * ρ ∧
      a x = ⨍ z in closedBall y ρ, g z ∂μ) :
    eLpNorm (g - a) p (μ.restrict Ω) ^ p.toReal ≤
      ENNReal.ofReal ((R + 1) ^ (n + σ * p.toReal) * ρ ^ (σ * p.toReal)) /
        μ (closedBall 0 1) * fracDiffENorm μ Ω p σ g ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  set q := p.toReal with hqdef
  set e : ℝ := n + σ * q with he
  have he0 : 0 ≤ e := by positivity
  have hB1 : μ (closedBall (0 : E) 1) ≠ 0 := (measure_closedBall_pos μ 0 one_pos).ne'
  set K : ℝ≥0∞ := ENNReal.ofReal ((R + 1) ^ e * ρ ^ (σ * q)) / μ (closedBall 0 1) with hK
  have hKt : K ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top hB1
  -- the constant: `μ(B(y, ρ))⁻¹ ((R + 1) ρ)^{n + σp} = K`
  have hconst : ∀ y : E, (μ (closedBall y ρ))⁻¹ * ENNReal.ofReal (((R + 1) * ρ) ^ e) = K := by
    intro y
    have hρn : (0 : ℝ) < ρ ^ Module.finrank ℝ E := pow_pos hρ _
    have hD : ((R + 1) * ρ) ^ e = (R + 1) ^ e * ρ ^ (σ * q) * ρ ^ Module.finrank ℝ E := by
      rw [Real.mul_rpow (by linarith) hρ.le, he, Real.rpow_add hρ, Real.rpow_natCast]
      ring
    rw [← ENNReal.div_eq_inv_mul, hD, ENNReal.ofReal_mul (by positivity),
      Measure.addHaar_closedBall' μ y hρ.le, mul_comm (ENNReal.ofReal _) (μ (closedBall 0 1)),
      ENNReal.mul_div_mul_right _ _ (ENNReal.ofReal_pos.2 hρn).ne' ENNReal.ofReal_ne_top]
  -- the pointwise estimate
  have hpt : ∀ x ∈ Ω, ‖(g - a) x‖ₑ ^ q ≤
      K * ∫⁻ z in Ω, ‖g x - g z‖ₑ ^ q / ‖x - z‖ₑ ^ e ∂μ := by
    intro x hx
    obtain ⟨y, hyΩ, hxy, hax⟩ := ha x hx
    have hB0 : μ (closedBall y ρ) ≠ 0 := (measure_closedBall_pos μ y hρ).ne'
    have hBt : μ (closedBall y ρ) ≠ ∞ := measure_closedBall_lt_top.ne
    have hgB : IntegrableOn g (closedBall y ρ) μ := by
      haveI : IsFiniteMeasure (μ.restrict (closedBall y ρ)) := isFiniteMeasure_restrict.2 hBt
      exact ((hg.mono_measure (Measure.restrict_mono hyΩ le_rfl)).integrable hp)
    rw [Pi.sub_apply, hax]
    refine (enorm_const_sub_setAverage_rpow_le hB0 hBt hgB hp hp' (g x)).trans ?_
    rw [← hconst y, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_closedBall fun z hz => ?_).trans
      (lintegral_mono_set hyΩ)
    refine rpow_le_mul_div_of_norm_le hq he0 ?_ fun h => by rw [h, sub_self]
    rw [mem_closedBall, dist_eq_norm] at hz
    calc ‖x - z‖ = ‖(x - y) + (y - z)‖ := by rw [sub_add_sub_cancel]
      _ ≤ R * ρ + ρ := (norm_add_le _ _).trans (add_le_add hxy (by rwa [norm_sub_rev]))
      _ = (R + 1) * ρ := by ring
  -- integration
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' (hg.aestronglyMeasurable.sub ham), ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one,
    fracDiffENorm_rpow_eq_lintegral hp0 hp' hg.aestronglyMeasurable,
    ← lintegral_const_mul' _ _ hKt]
  exact lintegral_mono_ae ((ae_restrict_mem hΩ).mono hpt)

end Approximation

/-! ### A measurable partition subordinate to a finite cover -/

section Index

variable {α : Type*} [MeasurableSpace α]

/-- **A measurable choice of cells of a finite cover**: for measurable sets `A 0, …, A (N - 1)`
there is a measurable `j : α → Fin (N + 1)` such that every `x` in some `A i` satisfies
`x ∈ A i'` and `j x = i'` for some `i'` (the first such index); off the union `j x = N`. -/
theorem exists_measurable_index {N : ℕ} (A : Fin N → Set α) (hA : ∀ i, MeasurableSet (A i)) :
    ∃ j : α → Fin (N + 1), Measurable j ∧
      ∀ x, (∃ i, x ∈ A i) → ∃ i, x ∈ A i ∧ j x = Fin.castSucc i := by
  classical
  let P : α → ℕ → Prop := fun x k => N ≤ k ∨ ∃ h : k < N, x ∈ A ⟨k, h⟩
  have hP : ∀ x, ∃ k, P x k := fun x => ⟨N, Or.inl le_rfl⟩
  have hm : ∀ k, MeasurableSet {x | P x k} := by
    intro k
    by_cases hk : N ≤ k
    · simp [P, hk]
    · have h : {x | P x k} = A ⟨k, not_le.1 hk⟩ := by
        ext x
        simp [P, hk, not_le.1 hk]
      rw [h]
      exact hA _
  refine ⟨fun x => ⟨min (Nat.find (hP x)) N, by omega⟩,
    (measurable_from_nat (f := fun k : ℕ => (⟨min k N, by omega⟩ : Fin (N + 1)))).comp
      (measurable_find hP hm), ?_⟩
  rintro x ⟨i, hi⟩
  have hlt : Nat.find (hP x) < N := (Nat.find_min' (hP x) (Or.inr ⟨i.2, hi⟩)).trans_lt i.2
  obtain h | ⟨h, hx⟩ := Nat.find_spec (hP x)
  · omega
  · exact ⟨⟨_, h⟩, hx, Fin.ext (by simp [min_eq_left hlt.le])⟩

end Index

/-! ### The fractional Rellich theorem -/

section Rellich

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Set E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : ℝ}

/-- **The fractional Rellich theorem, total boundedness**: let `Ω` be bounded, measurable and have
the uniform interior shift property, `1 ≤ p < ∞`, `σ > 0`, `F` finite-dimensional and `M : ℝ`.
The `Lᵖ(Ω)`-classes of the functions `f` with `‖f‖_{Lᵖ(Ω)} ≤ M` and `[f]_{W^{σ,p}(Ω)} ≤ M` form a
totally bounded subset of `Lᵖ(Ω; F)`. -/
theorem totallyBounded_setOf_fracDiffENorm_le (hp : p ≠ ∞) (hΩm : MeasurableSet Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩ : HasUniformInteriorShift Ω) (hσ : 0 < σ) (M : ℝ) :
    TotallyBounded {u : Lp F p (μ.restrict Ω) | ∃ f : E → F,
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      fracDiffENorm μ Ω p σ f ≤ ENNReal.ofReal M ∧ u =ᵐ[μ.restrict Ω] f} := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  set q := p.toReal with hqdef
  obtain ⟨R₀, ρ₀, hρ₀, hsh⟩ := hΩ
  set R := max R₀ 0 with hRdef
  have hR : 0 ≤ R := le_max_right _ _
  set M' := max M 0 with hM'def
  have hM' : 0 ≤ M' := le_max_right _ _
  have hΩt : μ Ω ≠ ∞ := hΩb.measure_lt_top.ne
  haveI : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hΩt
  set S := {u : Lp F p (μ.restrict Ω) | ∃ f : E → F,
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      fracDiffENorm μ Ω p σ f ≤ ENNReal.ofReal M ∧ u =ᵐ[μ.restrict Ω] f} with hSdef
  have hS : ∀ u ∈ S, eLpNorm u p (μ.restrict Ω) ≤ ENNReal.ofReal M' ∧
      fracDiffENorm μ Ω p σ u ≤ ENNReal.ofReal M' := by
    rintro u ⟨f, hf, hfs, huf⟩
    have hM : ENNReal.ofReal M ≤ ENNReal.ofReal M' := ENNReal.ofReal_le_ofReal (le_max_left _ _)
    exact ⟨(eLpNorm_congr_ae huf).trans_le (hf.trans hM),
      (fracDiffENorm_congr_ae huf).trans_le (hfs.trans hM)⟩
  set m := μ (closedBall (0 : E) 1) with hmdef
  have hm0 : m ≠ 0 := (measure_closedBall_pos μ 0 one_pos).ne'
  have hmt : m ≠ ∞ := measure_closedBall_lt_top.ne
  set e : ℝ := Module.finrank ℝ E + σ * q with hedef
  set C : ℝ := (R + 1 + 1) ^ e / m.toReal * M' ^ q with hCdef
  refine totallyBounded_of_forall_exists_dist_lt fun ε hε => ?_
  -- the scale `ρ`
  have hlim : Tendsto (fun ρ : ℝ => C * ρ ^ (σ * q)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (σ * q)
      (Or.inr (by positivity))).tendsto).const_mul C
    rw [Real.zero_rpow (by positivity), mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨ρ, hρε, hρ, hρρ₀⟩ : ∃ ρ, C * ρ ^ (σ * q) < ε ^ q ∧ 0 < ρ ∧ ρ ≤ ρ₀ :=
    ((hlim.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hε q))).and
      (Ioc_mem_nhdsGT hρ₀)).exists
  -- a finite cover of `Ω` by balls of radius `ρ` centred in `Ω`, and the shifted centres
  obtain ⟨t, htΩ, htf, hcov⟩ := finite_approx_of_totallyBounded
    (hΩb.isCompact_closure.totallyBounded.subset subset_closure) ρ hρ
  obtain ⟨N, xs, -, hxs⟩ := htf.fin_param
  have hys : ∀ i, ∃ y, closedBall y ρ ⊆ Ω ∧ ‖xs i - y‖ ≤ R₀ * ρ := fun i =>
    hsh ρ hρ hρρ₀ (xs i) (htΩ (hxs ▸ mem_range_self i))
  choose ys hysΩ hxys using hys
  obtain ⟨j, hj, hjcov⟩ := exists_measurable_index (fun i => ball (xs i) ρ)
    fun _ => measurableSet_ball
  -- the step functions on the partition defined by `j`
  have hmem : ∀ c : Fin (N + 1) → F, MemLp (fun x => c (j x)) p (μ.restrict Ω) := fun c =>
    MemLp.of_bound (StronglyMeasurable.of_discrete.comp_measurable hj).aestronglyMeasurable ‖c‖
      (ae_of_all _ fun x => norm_le_pi_norm c (j x))
  set Φ : (Fin (N + 1) → F) → Lp F p (μ.restrict Ω) := fun c => (hmem c).toLp _ with hΦdef
  have hΦ : LipschitzWith (μ Ω ^ q⁻¹).toNNReal Φ := by
    refine LipschitzWith.of_dist_le_mul fun c c' => ?_
    rw [Lp.dist_def, dist_eq_norm, ENNReal.coe_toNNReal_eq_toReal]
    have hae : ⇑(Φ c) - ⇑(Φ c') =ᵐ[μ.restrict Ω] fun x => (c - c') (j x) := by
      filter_upwards [(hmem c).coeFn_toLp, (hmem c').coeFn_toLp] with x h1 h2
      simp only [Φ, Pi.sub_apply, h1, h2]
    rw [eLpNorm_congr_ae hae]
    have h := eLpNorm_le_of_ae_bound (p := p) (μ := μ.restrict Ω)
      (hmem (c - c')).aestronglyMeasurable (ae_of_all _ fun x => norm_le_pi_norm (c - c') (j x))
    rw [Measure.restrict_apply_univ] at h
    calc _ ≤ (μ Ω ^ q⁻¹ * ENNReal.ofReal ‖c - c'‖).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) hΩt) ENNReal.ofReal_ne_top) h
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]
  -- the averages over the shifted balls, and their uniform bound
  set B₀ : ℝ := ((μ (closedBall (0 : E) ρ))⁻¹ *
    (ENNReal.ofReal M' * μ Ω ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q))).toReal with hB₀def
  have hB₀ : 0 ≤ B₀ := ENNReal.toReal_nonneg
  set avg : Lp F p (μ.restrict Ω) → Fin (N + 1) → F := fun u =>
    Fin.snoc (fun i : Fin N => ⨍ z in closedBall (ys i) ρ, u z ∂μ) 0 with havgdef
  have havg : ∀ u ∈ S, avg u ∈ closedBall (0 : Fin (N + 1) → F) B₀ := by
    intro u hu
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB₀]
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [avg, hB₀]
    simp only [avg, Fin.snoc_castSucc]
    have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / q := by
      rw [ENNReal.toReal_one, div_one, sub_nonneg]
      exact div_le_one_of_le₀ hq1 hq.le
    have hne : (μ (closedBall (0 : E) ρ))⁻¹ *
        (ENNReal.ofReal M' * μ Ω ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q)) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (measure_closedBall_pos μ 0 hρ).ne')
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp hΩt))
    rw [← toReal_enorm]
    refine ENNReal.toReal_mono hne ((enorm_setAverage_le _ _).trans ?_)
    rw [Measure.addHaar_closedBall_center]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    calc ∫⁻ z in closedBall (ys i) ρ, ‖u z‖ₑ ∂μ ≤ ∫⁻ z in Ω, ‖u z‖ₑ ∂μ :=
          lintegral_mono_set (hysΩ i)
      _ = eLpNorm u 1 (μ.restrict Ω) := (eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)).symm
      _ ≤ eLpNorm u p (μ.restrict Ω) * (μ.restrict Ω) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 (Lp.aestronglyMeasurable u)
      _ ≤ _ := by
          rw [Measure.restrict_apply_univ]
          gcongr
          exact (hS u hu).1
  refine ⟨Φ '' closedBall 0 B₀, (isCompact_closedBall _ _).totallyBounded.image
    hΦ.uniformContinuous, fun u hu => ⟨Φ (avg u), mem_image_of_mem _ (havg u hu), ?_⟩⟩
  -- the distance from `u` to its step function
  have hae : ⇑u - ⇑(Φ (avg u)) =ᵐ[μ.restrict Ω] ⇑u - fun x => avg u (j x) :=
    EventuallyEq.rfl.sub (hmem _).coeFn_toLp
  have happ := eLpNorm_sub_rpow_le_fracDiffENorm (μ := μ) hp1 hp hΩm hσ.le (Lp.memLp u)
    (hmem _).aestronglyMeasurable (by positivity : 0 ≤ R + 1) hρ (a := fun x => avg u (j x)) fun x hx => by
      obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (hcov hx)
      obtain ⟨i, rfl⟩ : y ∈ range xs := hxs.symm ▸ hyt
      obtain ⟨i', hi', hji'⟩ := hjcov x ⟨i, hxy⟩
      refine ⟨ys i', hysΩ i', ?_, by simp only [avg, hji', Fin.snoc_castSucc]⟩
      rw [mem_ball, dist_eq_norm] at hi'
      calc ‖x - ys i'‖ = ‖(x - xs i') + (xs i' - ys i')‖ := by rw [sub_add_sub_cancel]
        _ ≤ ρ + R₀ * ρ := (norm_add_le _ _).trans (add_le_add hi'.le (hxys i'))
        _ ≤ (R + 1) * ρ := by nlinarith [le_max_left R₀ 0]
  have hm := (Lp.aestronglyMeasurable u).sub (hmem (avg u)).aestronglyMeasurable
  have hlt : eLpNorm (⇑u - fun x => avg u (j x)) p (μ.restrict Ω) ^ q < ENNReal.ofReal ε ^ q := by
    refine happ.trans_lt ?_
    calc ENNReal.ofReal ((R + 1 + 1) ^ e * ρ ^ (σ * q)) / m * fracDiffENorm μ Ω p σ u ^ q
        ≤ ENNReal.ofReal ((R + 1 + 1) ^ e * ρ ^ (σ * q)) / m * ENNReal.ofReal M' ^ q := by
          gcongr
          exact (hS u hu).2
      _ = ENNReal.ofReal (C * ρ ^ (σ * q)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hM' hq.le, ← ENNReal.ofReal_toReal hmt,
            ← ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hm0 hmt),
            ← ENNReal.ofReal_mul (by positivity), hCdef]
          ring_nf
      _ < ENNReal.ofReal (ε ^ q) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hρε
      _ = ENNReal.ofReal ε ^ q := (ENNReal.ofReal_rpow_of_nonneg hε.le hq.le).symm
  rw [Lp.dist_def, eLpNorm_congr_ae hae]
  exact ENNReal.toReal_lt_of_lt_ofReal ((ENNReal.rpow_lt_rpow_iff hq).1 hlt)

/-- **The fractional Rellich theorem, sequence form**: let `Ω` be bounded, measurable and have the
uniform interior shift property, `1 ≤ p < ∞`, `σ > 0` and `F` finite-dimensional. A sequence
`fₙ ∈ Lᵖ(Ω; F)` with `‖fₙ‖_{Lᵖ(Ω)} ≤ M` and `[fₙ]_{W^{σ,p}(Ω)} ≤ M` has a subsequence converging
in `Lᵖ(Ω; F)`. -/
theorem exists_subseq_tendsto_eLpNorm_of_fracDiffENorm_le (hp : p ≠ ∞) (hΩm : MeasurableSet Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩ : HasUniformInteriorShift Ω) (hσ : 0 < σ)
    {f : ℕ → E → F} (hf : ∀ n, MemLp (f n) p (μ.restrict Ω)) {M : ℝ}
    (hfM : ∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hsM : ∀ n, fracDiffENorm μ Ω p σ (f n) ≤ ENNReal.ofReal M) :
    ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0) :=
  exists_subseq_tendsto_eLpNorm_of_totallyBounded
    (totallyBounded_setOf_fracDiffENorm_le hp hΩm hΩb hΩ hσ M) hf
    fun n => ⟨f n, hfM n, hsM n, (hf n).coeFn_toLp⟩

/-- **`W^{σ,p}(Ω) ⋐ Lᵖ(Ω)` on bounded convex open sets, total boundedness**: for `Ω` bounded,
convex and open, `1 ≤ p < ∞`, `σ > 0`, `F` finite-dimensional and `M : ℝ`, the `Lᵖ(Ω)`-classes of
the functions `f` with `‖f‖_{Lᵖ(Ω)} ≤ M` and `[f]_{W^{σ,p}(Ω)} ≤ M` form a totally bounded subset
of `Lᵖ(Ω; F)`. -/
theorem totallyBounded_setOf_fracDiffENorm_le_of_convex (hp : p ≠ ∞) (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω) (hσ : 0 < σ) (M : ℝ) :
    TotallyBounded {u : Lp F p (μ.restrict Ω) | ∃ f : E → F,
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      fracDiffENorm μ Ω p σ f ≤ ENNReal.ofReal M ∧ u =ᵐ[μ.restrict Ω] f} :=
  totallyBounded_setOf_fracDiffENorm_le hp hΩo.measurableSet hΩb
    (.of_isOpen_convex hΩo hΩc hΩb) hσ M

/-- **`W^{σ,p}(Ω) ⋐ Lᵖ(Ω)` on bounded convex open sets, sequence form**: for `Ω` bounded, convex
and open, `1 ≤ p < ∞`, `σ > 0` and `F` finite-dimensional, a sequence `fₙ ∈ Lᵖ(Ω; F)` with
`‖fₙ‖_{Lᵖ(Ω)} ≤ M` and `[fₙ]_{W^{σ,p}(Ω)} ≤ M` has a subsequence converging in `Lᵖ(Ω; F)`. -/
theorem exists_subseq_tendsto_eLpNorm_of_fracDiffENorm_le_of_convex (hp : p ≠ ∞)
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω) (hσ : 0 < σ)
    {f : ℕ → E → F} (hf : ∀ n, MemLp (f n) p (μ.restrict Ω)) {M : ℝ}
    (hfM : ∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hsM : ∀ n, fracDiffENorm μ Ω p σ (f n) ≤ ENNReal.ofReal M) :
    ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0) :=
  exists_subseq_tendsto_eLpNorm_of_fracDiffENorm_le hp hΩo.measurableSet hΩb
    (.of_isOpen_convex hΩo hΩc hΩb) hσ hf hfM hsM

end Rellich

/-! ### Higher order: `W^{k+σ,p}(Ω) ⋐ W^{k,p}(Ω)` from the base cases -/

section HigherOrderGeneric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : TopologicalSpace.Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : ℝ} {k j : ℕ}

/-- **`W^{k+σ,p}(Ω) ⋐ W^{k,p}(Ω)` from the base cases, total boundedness**: let `M : ℝ` and
`j ≤ k`. Assume the `W^{1,p}` Rellich theorem at level `M` on `Ω` for the values
`E [×i]→L[ℝ] F`, `i < k` (`hlt`), and the fractional Rellich theorem of order `σ` at level `M`
for the values `E [×k]→L[ℝ] F` (`hk`). Then for the `f ∈ W^{k,p}(Ω; F)` with
`‖D^i f‖_{Lᵖ(Ω)} ≤ M` for `i ≤ k` and `[D^k f]_{W^{σ,p}(Ω)} ≤ M`, the `Lᵖ(Ω)`-classes of `D^j f`
form a totally bounded subset of `Lᵖ(Ω; E [×j]→L[ℝ] F)` (operator norms). -/
theorem totallyBounded_setOf_weakIteratedFDeriv_of_totallyBounded {M : ℝ}
    (hlt : ∀ i < k, TotallyBounded {u : Lp (E [×i]→L[ℝ] F) p (μ.restrict Ω) |
      ∃ g : E → E [×i]→L[ℝ] F, MemWkp μ Ω p 1 g ∧
        eLpNorm g p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
        eLpNorm (weakIteratedFDeriv μ Ω 1 g) p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
        u =ᵐ[μ.restrict Ω] g})
    (hk : TotallyBounded {u : Lp (E [×k]→L[ℝ] F) p (μ.restrict Ω) |
      ∃ g : E → E [×k]→L[ℝ] F, eLpNorm g p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
        fracDiffENorm μ Ω p σ g ≤ ENNReal.ofReal M ∧ u =ᵐ[μ.restrict Ω] g})
    (hj : j ≤ k) :
    TotallyBounded {u : Lp (E [×j]→L[ℝ] F) p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p k f ∧
      (∀ i ≤ k, eLpNorm (weakIteratedFDeriv μ Ω i f) p (μ.restrict Ω) ≤ ENNReal.ofReal M) ∧
      fracDiffENorm μ Ω p σ (weakIteratedFDeriv μ Ω k f) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ Ω j f} := by
  rcases hj.lt_or_eq with hjk | rfl
  · refine (hlt j hjk).subset ?_
    rintro u ⟨f, hf, hM, -, hu⟩
    exact ⟨_, hf.weakIteratedFDeriv_memWkp (k := 1) (by omega), hM j hjk.le,
      (hf.eLpNorm_weakIteratedFDeriv_one_weakIteratedFDeriv hjk).trans_le (hM (j + 1) hjk), hu⟩
  · refine hk.subset ?_
    rintro u ⟨f, -, hM, hs, hu⟩
    exact ⟨_, hM j le_rfl, hs, hu⟩

/-- **Simultaneous subsequence extraction for the differentials**: let `P` be a property of
functions such that, for every `j ≤ k`, the `Lᵖ(Ω)`-classes of the `D^j f`, `f ∈ W^{k,p}(Ω; F)`
with `P f`, form a totally bounded set. Then every sequence `fₙ ∈ W^{k,p}(Ω; F)` with `P fₙ` has
a subsequence along which every `D^j fₙ`, `j ≤ k`, converges in `Lᵖ(Ω)`. -/
theorem MemWkp.exists_subseq_tendsto_of_totallyBounded {P : (E → F) → Prop}
    (hT : ∀ j ≤ k, TotallyBounded {u : Lp (E [×j]→L[ℝ] F) p (μ.restrict Ω) |
      ∃ f : E → F, MemWkp μ Ω p k f ∧ P f ∧ u =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ Ω j f})
    {f : ℕ → E → F} (hf : ∀ n, MemWkp μ Ω p k (f n)) (hP : ∀ n, P (f n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j ≤ k, ∃ g : E → E [×j]→L[ℝ] F,
      MemLp g p (μ.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (weakIteratedFDeriv μ Ω j (f (φ n)) - g) p (μ.restrict Ω))
        atTop (𝓝 0) := by
  have hc : ∀ j : Fin (k + 1), IsCompact (closure {u : Lp (E [×j]→L[ℝ] F) p (μ.restrict Ω) |
      ∃ f : E → F, MemWkp μ Ω p k f ∧ P f ∧
        u =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ Ω j f}) := fun j =>
    (hT j (Nat.lt_succ_iff.1 j.2)).closure.isCompact_of_isClosed isClosed_closure
  set a : ℕ → ∀ j : Fin (k + 1), Lp (E [×j]→L[ℝ] F) p (μ.restrict Ω) := fun n j =>
    ((hf n).memLp_weakIteratedFDeriv (Nat.lt_succ_iff.1 j.2)).toLp _ with ha
  obtain ⟨b, -, φ, hφ, hlim⟩ := (isCompact_univ_pi hc).tendsto_subseq (x := a) fun n j _ =>
    subset_closure ⟨f n, hf n, hP n, MemLp.coeFn_toLp _⟩
  refine ⟨φ, hφ, fun j hj => ⟨b ⟨j, Nat.lt_succ_of_le hj⟩, Lp.memLp _, ?_⟩⟩
  have h := tendsto_pi_nhds.1 hlim ⟨j, Nat.lt_succ_of_le hj⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h
  refine h.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp ((hf (φ n)).memLp_weakIteratedFDeriv hj)] with x hx
  simp [a, Function.comp_apply, hx]

end HigherOrderGeneric

/-! ### Higher order on bounded convex open sets -/

section HigherOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : TopologicalSpace.Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : ℝ} {k j : ℕ} {f : E → F}

/-- **`W^{k+σ,p}(Ω) ⋐ W^{k,p}(Ω)` on bounded convex open sets, total boundedness**: let `Ω` be
bounded, convex and open, `1 ≤ p < ∞`, `σ > 0`, `F` finite-dimensional, `M : ℝ` and `j ≤ k`. For
the `f ∈ W^{k,p}(Ω; F)` with `‖D^i f‖_{Lᵖ(Ω)} ≤ M` for `i ≤ k` and `[D^k f]_{W^{σ,p}(Ω)} ≤ M`,
the `Lᵖ(Ω)`-classes of `D^j f` form a totally bounded subset of `Lᵖ(Ω; E [×j]→L[ℝ] F)`
(operator norms). For `j < k` this is the integer-order Rellich theorem applied to `D^j f`, for
`j = k` the fractional one. -/
theorem totallyBounded_setOf_weakIteratedFDeriv_of_convex (hp : p ≠ ∞)
    (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (hσ : 0 < σ) (M : ℝ)
    (hj : j ≤ k) :
    TotallyBounded {u : Lp (E [×j]→L[ℝ] F) p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p k f ∧
      (∀ i ≤ k, eLpNorm (weakIteratedFDeriv μ Ω i f) p (μ.restrict Ω) ≤ ENNReal.ofReal M) ∧
      fracDiffENorm μ Ω p σ (weakIteratedFDeriv μ Ω k f) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ Ω j f} :=
  totallyBounded_setOf_weakIteratedFDeriv_of_totallyBounded
    (fun _ _ => totallyBounded_setOf_memWkp_of_convex hp hΩc hΩb M)
    (totallyBounded_setOf_fracDiffENorm_le_of_convex hp Ω.isOpen hΩc hΩb hσ M) hj

/-- **`W^{k+σ,p}(Ω) ⋐ W^{k,p}(Ω)` on bounded convex open sets, sequence form**: let `Ω` be
bounded, convex and open, `1 ≤ p < ∞`, `σ > 0` and `F` finite-dimensional. A sequence
`fₙ ∈ W^{k,p}(Ω; F)` with `‖D^i fₙ‖_{Lᵖ(Ω)} ≤ M` for `i ≤ k` and `[D^k fₙ]_{W^{σ,p}(Ω)} ≤ M` has a
subsequence along which every `D^j fₙ`, `j ≤ k`, converges in `Lᵖ(Ω)`. -/
theorem MemWkp.exists_subseq_tendsto_of_fracDiffENorm_le_of_convex (hp : p ≠ ∞)
    (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (hσ : 0 < σ)
    {f : ℕ → E → F} (hf : ∀ n, MemWkp μ Ω p k (f n)) {M : ℝ}
    (hfM : ∀ n, ∀ i ≤ k, eLpNorm (weakIteratedFDeriv μ Ω i (f n)) p (μ.restrict Ω) ≤
      ENNReal.ofReal M)
    (hsM : ∀ n, fracDiffENorm μ Ω p σ (weakIteratedFDeriv μ Ω k (f n)) ≤ ENNReal.ofReal M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j ≤ k, ∃ g : E → E [×j]→L[ℝ] F,
      MemLp g p (μ.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (weakIteratedFDeriv μ Ω j (f (φ n)) - g) p (μ.restrict Ω))
        atTop (𝓝 0) :=
  MemWkp.exists_subseq_tendsto_of_totallyBounded (P := fun f =>
    (∀ i ≤ k, eLpNorm (weakIteratedFDeriv μ Ω i f) p (μ.restrict Ω) ≤ ENNReal.ofReal M) ∧
      fracDiffENorm μ Ω p σ (weakIteratedFDeriv μ Ω k f) ≤ ENNReal.ofReal M) (fun _ hj =>
    (totallyBounded_setOf_weakIteratedFDeriv_of_convex hp hΩc hΩb hσ M hj).subset
      fun _ ⟨f, hf, hP, hu⟩ => ⟨f, hf, hP.1, hP.2, hu⟩) hf fun n => ⟨hfM n, hsM n⟩

end HigherOrder

end PDEResLib
