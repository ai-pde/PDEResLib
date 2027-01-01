import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex.Rellich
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
  `Fin (N + 1) → F` under a linear map, hence a compact set.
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
  ⟨0, 1, one_pos, fun _ _ _ _ hx ↦ hx.elim⟩

variable [NormedSpace ℝ E]

/-- **Convex sets containing a ball**: a bounded convex set `Ω ⊇ closedBall c r`, `r > 0`, has the
uniform interior shift property: for `x ∈ Ω` and `0 < ρ ≤ r`, the ball of radius `ρ` around
`x + (ρ / r) (c - x)` lies in `Ω`. -/
theorem HasUniformInteriorShift.of_convex {Ω : Set E} (hΩc : Convex ℝ Ω)
    (hΩb : Bornology.IsBounded Ω) {c : E} {r : ℝ} (hr : 0 < r) (hcr : closedBall c r ⊆ Ω) :
    HasUniformInteriorShift Ω := by
  obtain ⟨R₁, hR₁⟩ := (isBounded_iff_subset_closedBall c).1 hΩb
  refine ⟨R₁ / r, r, hr, fun ρ hρ hρr x hx ↦ ⟨x + (ρ / r) • (c - x), fun z hz ↦ ?_, ?_⟩⟩
  · set t := ρ / r
    have ht0 : 0 < t := div_pos hρ hr
    have hw : c + t⁻¹ • (z - (x + t • (c - x))) ∈ Ω := by
      refine hcr ?_
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
        Real.norm_of_nonneg ht0.le, inv_mul_le_iff₀ ht0, div_mul_cancel₀ ρ hr.ne']
      exact mem_closedBall_iff_norm.1 hz
    convert hΩc hx hw (sub_nonneg.2 ((div_le_one hr).2 hρr)) ht0.le (sub_add_cancel 1 t) using 1
    rw [smul_add, smul_inv_smul₀ ht0.ne']
    module
  · rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ρ / r * ‖c - x‖ ≤ ρ / r * R₁ := by
          gcongr
          exact mem_closedBall_iff_norm'.1 (hR₁ hx)
      _ = R₁ / r * ρ := by ring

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
theorem rpow_le_mul_div_of_norm_le {q e D : ℝ} (hq : 0 < q) (he : 0 ≤ e) {x z : E}
    (hxz : ‖x - z‖ ≤ D) {v : F} (hv : x = z → v = 0) :
    ‖v‖ₑ ^ q ≤ ENNReal.ofReal (D ^ e) * (‖v‖ₑ ^ q / ‖x - z‖ₑ ^ e) := by
  classical
  have h := enorm_sub_rpow_le_mul_div_of_norm_le (fun y ↦ if y = x then v else 0) hq he hxz
  rw [ENNReal.ofReal_rpow_of_nonneg ((norm_nonneg _).trans hxz) he] at h
  by_cases hzx : z = x
  · simp [hv hzx.symm, ENNReal.zero_rpow_of_pos hq]
  · simpa [hzx] using h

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
  have hB1 : μ (closedBall (0 : E) 1) ≠ 0 := (measure_closedBall_pos μ 0 one_pos).ne'
  rw [eLpNorm_rpow_toReal_eq_lintegral hp0 hp' (hg.aestronglyMeasurable.sub ham),
    fracDiffENorm_rpow_eq_lintegral hp0 hp' hg.aestronglyMeasurable,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine setLIntegral_mono' hΩ fun x hx ↦ ?_
  obtain ⟨y, hyΩ, hxy, hax⟩ := ha x hx
  have hBt : μ (closedBall y ρ) ≠ ∞ := measure_closedBall_lt_top.ne
  rw [Pi.sub_apply, hax]
  refine (enorm_sub_setAverage_rpow_le_mul_lintegral (s := σ) (R := (R + 1) * ρ) hp hp'
    (by positivity) measurableSet_closedBall hyΩ (measure_closedBall_pos μ y hρ).ne' hBt
    (hg.integrableOn_of_subset hp hyΩ hBt) fun z hz ↦ ?_).trans_eq ?_
  · rw [mem_closedBall'] at hz
    linarith [norm_sub_le_norm_sub_add_norm_sub x y z, dist_eq_norm y z]
  · have hρn : ENNReal.ofReal (ρ ^ Module.finrank ℝ E) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (pow_pos hρ _)).ne'
    have hD : ((R + 1) * ρ) ^ (n + σ * p.toReal) =
        (R + 1) ^ (n + σ * p.toReal) * ρ ^ (σ * p.toReal) * ρ ^ Module.finrank ℝ E := by
      rw [Real.mul_rpow (by linarith) hρ.le, Real.rpow_add hρ, Real.rpow_natCast]
      ring
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.div_eq_inv_mul,
      hD, ENNReal.ofReal_mul (by positivity), Measure.addHaar_closedBall' μ y hρ.le,
      mul_comm (ENNReal.ofReal _) (μ _), ENNReal.mul_div_mul_right _ _ hρn ENNReal.ofReal_ne_top]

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
  let P : α → ℕ → Prop := fun x k ↦ ∀ h : k < N, x ∈ A ⟨k, h⟩
  have hP : ∀ x, ∃ k, P x k := fun x ↦ ⟨N, fun h ↦ absurd h (lt_irrefl N)⟩
  have hm : ∀ k, MeasurableSet {x | P x k} := fun k ↦ by
    by_cases hk : k < N
    · simpa [P, hk] using hA ⟨k, hk⟩
    · simp [P, hk]
  refine ⟨fun x ↦ ⟨min (Nat.find (hP x)) N, by omega⟩,
    (measurable_from_nat (f := fun k : ℕ ↦ (⟨min k N, by omega⟩ : Fin (N + 1)))).comp
      (measurable_find hP hm), ?_⟩
  rintro x ⟨i, hi⟩
  have hlt : Nat.find (hP x) < N := (Nat.find_min' (hP x) fun _ ↦ hi).trans_lt i.isLt
  exact ⟨⟨_, hlt⟩, Nat.find_spec (hP x) hlt, Fin.ext (by simp [min_eq_left hlt.le])⟩

end Index

/-! ### The fractional Rellich theorem -/

section Rellich

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Set E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : ℝ}

/-- If every point of a bounded set `Ω` has distance at most `R ρ` from the centre of a ball of
radius `ρ` in `Ω`, then there is a totally bounded set `T` of `Lᵖ(Ω)` such that each `u` with
`‖u‖_{Lᵖ(Ω)} ≤ M` has some `a ∈ T` with
`‖u - a‖ᵖ ≤ (R + 2) ^ (n + σ p) ρ ^ (σ p) / μ(B₁) [u]_{σ, p}ᵖ`. -/
private theorem exists_totallyBounded_forall_exists_eLpNorm_sub_rpow_le (hp : p ≠ ∞)
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (hσ : 0 ≤ σ) (M : ℝ) {R ρ : ℝ}
    (hR : 0 ≤ R) (hρ : 0 < ρ) (hΩ : ∀ x ∈ Ω, ∃ y, closedBall y ρ ⊆ Ω ∧ ‖x - y‖ ≤ R * ρ) :
    ∃ T : Set (Lp F p (μ.restrict Ω)), TotallyBounded T ∧ ∀ u : Lp F p (μ.restrict Ω),
      eLpNorm u p (μ.restrict Ω) ≤ ENNReal.ofReal M → ∃ a ∈ T,
        eLpNorm (⇑u - ⇑a) p (μ.restrict Ω) ^ p.toReal ≤
          ENNReal.ofReal ((R + 1 + 1) ^ (Module.finrank ℝ E + σ * p.toReal) *
            ρ ^ (σ * p.toReal)) / μ (closedBall (0 : E) 1) *
              fracDiffENorm μ Ω p σ u ^ p.toReal := by
  have hp1 : 1 ≤ p := Fact.out
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨t, htΩ, htf, hcov⟩ := finite_approx_of_totallyBounded
    (hΩb.isCompact_closure.totallyBounded.subset subset_closure) ρ hρ
  obtain ⟨N, xs, -, rfl⟩ := htf.fin_param
  choose ys hysΩ hxys using fun i ↦ hΩ (xs i) (htΩ (mem_range_self i))
  obtain ⟨j, hj, hjcov⟩ := exists_measurable_index (fun i ↦ ball (xs i) ρ)
    fun _ ↦ measurableSet_ball
  -- the functions which are constant on each level set of the index `j`
  have hmem : ∀ c : Fin (N + 1) → F, MemLp (fun x ↦ c (j x)) p (μ.restrict Ω) := fun c ↦
    MemLp.of_bound (StronglyMeasurable.of_discrete.comp_measurable hj).aestronglyMeasurable ‖c‖
      (ae_of_all _ fun x ↦ norm_le_pi_norm c (j x))
  let Φ : (Fin (N + 1) → F) →ₗ[ℝ] Lp F p (μ.restrict Ω) :=
    { toFun := fun c ↦ (hmem c).toLp _, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  set K : ℝ≥0∞ := (μ (closedBall (0 : E) ρ))⁻¹ ^ p.toReal⁻¹ * ENNReal.ofReal M
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.inv_ne_top.2 (measure_closedBall_pos μ 0 hρ).ne')) ENNReal.ofReal_ne_top
  refine ⟨Φ '' closedBall 0 K.toReal, ((isCompact_closedBall _ _).image
    Φ.continuous_of_finiteDimensional).totallyBounded, fun u hu ↦ ?_⟩
  -- `u` is approximated by its averages over the balls of radius `ρ` around the points `ys i`
  set a : Fin (N + 1) → F := Fin.snoc (fun i : Fin N ↦ ⨍ z in closedBall (ys i) ρ, u z ∂μ) 0
    with ha
  refine ⟨Φ a, mem_image_of_mem _ ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg]
    refine Fin.lastCases (by simp [ha]) fun i ↦ ?_
    rw [ha, Fin.snoc_castSucc, ← toReal_eNorm]
    refine ENNReal.toReal_mono hK ((enorm_setAverage_le_eLpNorm (hysΩ i)
      (measure_closedBall_pos μ _ hρ).ne' measure_closedBall_lt_top.ne
      ((Lp.memLp u).integrableOn_of_subset hp1 (hysΩ i) measure_closedBall_lt_top.ne)
      hp1 hp).trans ?_)
    simpa [Measure.addHaar_closedBall_center] using mul_le_mul' le_rfl hu
  rw [show Φ a = (hmem a).toLp _ from rfl,
    eLpNorm_congr_ae (EventuallyEq.rfl.sub (hmem a).coeFn_toLp)]
  refine eLpNorm_sub_rpow_le_fracDiffENorm hp1 hp hΩm hσ (Lp.memLp u)
    (hmem a).aestronglyMeasurable (by positivity) hρ fun x hx ↦ ?_
  obtain ⟨_, ⟨i, rfl⟩, hxy⟩ := mem_iUnion₂.1 (hcov hx)
  obtain ⟨i', hi', hji'⟩ := hjcov x ⟨i, hxy⟩
  refine ⟨ys i', hysΩ i', ?_, by simp only [ha, hji', Fin.snoc_castSucc]⟩
  linarith [norm_sub_le_norm_sub_add_norm_sub x (xs i') (ys i'), hxys i', mem_ball_iff_norm.1 hi']

/-- **The fractional Rellich theorem, total boundedness**: let `Ω` be bounded, measurable and have
the uniform interior shift property, `1 ≤ p < ∞`, `σ > 0`, `F` finite-dimensional and `M : ℝ`.
The `Lᵖ(Ω)`-classes of the functions `f` with `‖f‖_{Lᵖ(Ω)} ≤ M` and `[f]_{W^{σ,p}(Ω)} ≤ M` form a
totally bounded subset of `Lᵖ(Ω; F)`. -/
theorem totallyBounded_setOf_fracDiffENorm_le (hp : p ≠ ∞) (hΩm : MeasurableSet Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩ : HasUniformInteriorShift Ω) (hσ : 0 < σ) (M : ℝ) :
    TotallyBounded {u : Lp F p (μ.restrict Ω) | ∃ f : E → F,
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      fracDiffENorm μ Ω p σ f ≤ ENNReal.ofReal M ∧ u =ᵐ[μ.restrict Ω] f} := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hσq : 0 < σ * p.toReal := by positivity
  obtain ⟨R₀, ρ₀, hρ₀, hsh⟩ := hΩ
  set R := max R₀ 0
  refine totallyBounded_of_forall_exists_dist_lt fun ε hε ↦ ?_
  have hlim : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal ((R + 1 + 1) ^ (Module.finrank ℝ E +
      σ * p.toReal) * ρ ^ (σ * p.toReal)) / μ (closedBall (0 : E) 1) *
        ENNReal.ofReal M ^ p.toReal) (𝓝[>] 0) (𝓝 0) := by
    have h := (ENNReal.tendsto_ofReal (((Real.continuousAt_rpow_const 0 (σ * p.toReal)
      (Or.inr hσq.le)).tendsto).const_mul ((R + 1 + 1) ^ (Module.finrank ℝ E +
        σ * p.toReal)))).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [Real.zero_rpow hσq.ne', mul_zero, ENNReal.ofReal_zero] at h
    simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.div_const h
      (Or.inr (measure_closedBall_pos μ 0 one_pos).ne'))
      (Or.inr (by finiteness : ENNReal.ofReal M ^ p.toReal ≠ ⊤))
  obtain ⟨ρ, hρε, hρ, hρρ₀⟩ := ((hlim.eventually (gt_mem_nhds (ENNReal.rpow_pos
    (ENNReal.ofReal_pos.2 hε) ENNReal.ofReal_ne_top : 0 < ENNReal.ofReal ε ^ p.toReal))).and
      (Ioc_mem_nhdsGT hρ₀)).exists
  obtain ⟨T, hT, hTu⟩ := exists_totallyBounded_forall_exists_eLpNorm_sub_rpow_le (μ := μ) (F := F)
    hp hΩm hΩb hσ.le M (le_max_right R₀ 0) hρ fun x hx ↦ (hsh ρ hρ hρρ₀ x hx).imp fun y hy ↦
      ⟨hy.1, hy.2.trans (by gcongr; exact le_max_left _ _)⟩
  refine ⟨T, hT, fun u ⟨f, hf, hfs, huf⟩ ↦ ?_⟩
  rw [← eLpNorm_congr_ae huf] at hf
  rw [← fracDiffENorm_congr_ae huf] at hfs
  obtain ⟨a, haT, ha⟩ := hTu u hf
  have hlt := (ha.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hfs hq.le))).trans_lt hρε
  rw [ENNReal.rpow_lt_rpow_iff hq] at hlt
  exact ⟨a, haT, by rw [Lp.dist_def]; exact ENNReal.toReal_lt_of_lt_ofReal hlt⟩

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
      Tendsto (fun n ↦ eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0) :=
  exists_subseq_tendsto_eLpNorm_of_totallyBounded
    (totallyBounded_setOf_fracDiffENorm_le hp hΩm hΩb hΩ hσ M) hf
    fun n ↦ ⟨f n, hfM n, hsM n, (hf n).coeFn_toLp⟩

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
      Tendsto (fun n ↦ eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0) :=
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
      Tendsto (fun n ↦ eLpNorm (weakIteratedFDeriv μ Ω j (f (φ n)) - g) p (μ.restrict Ω))
        atTop (𝓝 0) := by
  have hc : ∀ j : Fin (k + 1), IsCompact (closure {u : Lp (E [×j]→L[ℝ] F) p (μ.restrict Ω) |
      ∃ f : E → F, MemWkp μ Ω p k f ∧ P f ∧
        u =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ Ω j f}) := fun j ↦
    (hT j (Nat.lt_succ_iff.1 j.isLt)).closure.isCompact_of_isClosed isClosed_closure
  set a : ℕ → ∀ j : Fin (k + 1), Lp (E [×j]→L[ℝ] F) p (μ.restrict Ω) := fun n j ↦
    ((hf n).memLp_weakIteratedFDeriv (Nat.lt_succ_iff.1 j.isLt)).toLp _ with ha
  obtain ⟨b, -, φ, hφ, hlim⟩ := (isCompact_univ_pi hc).tendsto_subseq (x := a) fun n j _ ↦
    subset_closure ⟨f n, hf n, hP n, MemLp.coeFn_toLp _⟩
  refine ⟨φ, hφ, fun j hj ↦ ⟨b ⟨j, Nat.lt_succ_of_le hj⟩, Lp.memLp _, ?_⟩⟩
  have h := tendsto_pi_nhds.1 hlim ⟨j, Nat.lt_succ_of_le hj⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h
  refine h.congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp ((hf (φ n)).memLp_weakIteratedFDeriv hj)] with x hx
  simp [a, Function.comp_apply, hx]

/-- **Subsequences under a bound of the top-order seminorm**: if for every `j ≤ k` the
`Lᵖ(Ω)`-classes of the `D^j f`, `f ∈ W^{k,p}(Ω; F)` with `‖D^i f‖_{Lᵖ(Ω)} ≤ M` for `i ≤ k` and
`[D^k f]_{W^{σ,p}(Ω)} ≤ M`, form a totally bounded set, then a sequence of such functions has a
subsequence along which every `D^j fₙ`, `j ≤ k`, converges in `Lᵖ(Ω)`. -/
theorem MemWkp.exists_subseq_tendsto_of_fracDiffENorm_le_of_totallyBounded {M : ℝ}
    (hT : ∀ j ≤ k, TotallyBounded {u : Lp (E [×j]→L[ℝ] F) p (μ.restrict Ω) |
      ∃ f : E → F, MemWkp μ Ω p k f ∧
      (∀ i ≤ k, eLpNorm (weakIteratedFDeriv μ Ω i f) p (μ.restrict Ω) ≤ ENNReal.ofReal M) ∧
      fracDiffENorm μ Ω p σ (weakIteratedFDeriv μ Ω k f) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ Ω j f})
    {f : ℕ → E → F} (hf : ∀ n, MemWkp μ Ω p k (f n))
    (hfM : ∀ n, ∀ i ≤ k, eLpNorm (weakIteratedFDeriv μ Ω i (f n)) p (μ.restrict Ω) ≤
      ENNReal.ofReal M)
    (hsM : ∀ n, fracDiffENorm μ Ω p σ (weakIteratedFDeriv μ Ω k (f n)) ≤ ENNReal.ofReal M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j ≤ k, ∃ g : E → E [×j]→L[ℝ] F,
      MemLp g p (μ.restrict Ω) ∧
      Tendsto (fun n ↦ eLpNorm (weakIteratedFDeriv μ Ω j (f (φ n)) - g) p (μ.restrict Ω))
        atTop (𝓝 0) :=
  exists_subseq_tendsto_of_totallyBounded (P := fun f ↦
    (∀ i ≤ k, eLpNorm (weakIteratedFDeriv μ Ω i f) p (μ.restrict Ω) ≤ ENNReal.ofReal M) ∧
      fracDiffENorm μ Ω p σ (weakIteratedFDeriv μ Ω k f) ≤ ENNReal.ofReal M) (fun j hj ↦
    (hT j hj).subset fun _ ⟨f, hf, hP, hu⟩ ↦ ⟨f, hf, hP.1, hP.2, hu⟩) hf fun n ↦ ⟨hfM n, hsM n⟩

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
    (fun _ _ ↦ totallyBounded_setOf_memWkp_of_convex hp hΩc hΩb M)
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
      Tendsto (fun n ↦ eLpNorm (weakIteratedFDeriv μ Ω j (f (φ n)) - g) p (μ.restrict Ω))
        atTop (𝓝 0) :=
  exists_subseq_tendsto_of_fracDiffENorm_le_of_totallyBounded
    (fun _ hj ↦ totallyBounded_setOf_weakIteratedFDeriv_of_convex hp hΩc hΩb hσ M hj) hf hfM hsM

end HigherOrder

end PDEResLib
