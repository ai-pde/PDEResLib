import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Cone.RellichLq
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.HigherOrder
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Compactness.RellichSpace

/-!
# Compactness of `W^{k,p}(Ω) → W^{j,q}(Ω)` on domains with the cone condition

Let `E` be a finite-dimensional real inner-product space of dimension `n` with an additive Haar
measure `μ`, `Ω ⊆ E` a bounded open set with the cone condition, `F` a finite-dimensional real
normed space, `1 ≤ p < ∞` and `1 ≤ q < ∞`. For `j < k` with `1/q > 1/p - (k - j)/n`, the inclusion
`W^{k,p}(Ω; F) → W^{j,q}(Ω; F)` is a compact operator (Rellich–Kondrachov across exponents with
integer orders; the real-order version
`WspSpace.isCompactOperator_inclusionOfMemWsp_of_hasLipschitzBoundary` needs a Lipschitz
boundary).

## Main results

* `WkpSpace.totallyBounded_inclusionOfMemWkp_image_of_hasConeCondition`: for
  `1/a - 1/n < 1/q`, the image of a ball of `W^{m+1,a}(Ω; F)` in `W^{m,q}(Ω; F)` is totally
  bounded (the `L^q` Rellich theorem `totallyBounded_setOf_memWkp_of_hasConeCondition_of_lt`
  applied to each `D^i u`, `i ≤ m`).
* **`WkpSpace.isCompactOperator_inclusionOfMemWkp_of_hasConeCondition`**: the compact embedding
  `W^{k,p}(Ω) ⋐ W^{j,q}(Ω)`; existence form
  `WkpSpace.exists_isCompactOperator_of_hasConeCondition_higherOrder` and sequence form
  `WkpSpace.exists_subseq_tendsto_inclusionOfMemWkp_of_hasConeCondition`.

## Implementation notes

The inclusion factors as `W^{k,p} → W^{j+1,a} ⋐ W^{j,q}` with an intermediate exponent `a`
(`1/p - (k-j-1)/n < 1/a` or `a = p`, and `1/a - 1/n < 1/q`); the first map is bounded
(`WkpSpace.inclusionOfMemWkp`), the second compact. The case `q = ∞` is not covered (the `L^q`
Rellich theorem is proved by interpolation, which does not reach `q = ∞`).
-/

open MeasureTheory Set Module TopologicalSpace Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {p q : ℝ≥0∞} {j k : ℕ}

local notation "n" => (finrank ℝ E : ℝ)

namespace WkpSpace

/-- **`W^{m+1,a}(Ω) ⋐ W^{m,q}(Ω)` on bounded cone domains, total boundedness**: for `Ω` bounded and
open with the cone condition, `1 ≤ a < ∞`, `1 ≤ q < ∞` with `1/a - 1/n < 1/q`, `F`
finite-dimensional and any proof `h` of the inclusion of the function spaces, the image of the
ball of radius `R` of `W^{m+1,a}(Ω; F)` in `W^{m,q}(Ω; F)` is totally bounded. -/
theorem totallyBounded_inclusionOfMemWkp_image_of_hasConeCondition {a : ℝ≥0∞} [Fact (1 ≤ a)]
    [Fact (1 ≤ q)] (hΩ : HasConeCondition (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E))
    (ha : a ≠ ⊤) (hq : q ≠ ⊤) (haq : a.toReal⁻¹ - n⁻¹ < q.toReal⁻¹) {m : ℕ}
    (h : ∀ ⦃f : E → F⦄, MemWkp μ Ω a (m + 1) f → MemWkp μ Ω q m f) (R : ℝ) :
    TotallyBounded (inclusionOfMemWkp μ Ω F h '' closedBall (0 : WkpSpace μ Ω a (m + 1) F) R) := by
  refine totallyBounded_of_forall_derivLp fun i hi ↦ ?_
  set L : (E [×i]→L[ℝ] F) →L[ℝ] FrobeniusMultilinear E F i :=
    ((FrobeniusMultilinear.continuousLinearEquiv E F i).symm :
      (E [×i]→L[ℝ] F) →L[ℝ] FrobeniusMultilinear E F i) with hL
  refine ((totallyBounded_setOf_memWkp_of_hasConeCondition_of_lt (F := E [×i]→L[ℝ] F) ha hΩ hb hq
    haq R).image (L.compLpL q (μ.restrict Ω)).uniformContinuous).subset ?_
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  rw [mem_closedBall_zero_iff] at hu
  have hR : ‖u‖ₑ ≤ ENNReal.ofReal R := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hu
  set v := inclusionOfMemWkp μ Ω F h u
  have hvu : weakIteratedFDeriv μ Ω i (v : E → F) =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ Ω i u :=
    weakIteratedFDeriv_congr_ae (coeFn_inclusionOfMemWkp h u)
  have hmem : MemLp (weakIteratedFDeriv μ Ω i (u : E → F)) q (μ.restrict Ω) :=
    (v.memWkp.memLp_weakIteratedFDeriv hi).ae_eq hvu
  refine ⟨hmem.toLp _, ⟨_, u.memWkp.weakIteratedFDeriv_memWkp (k := 1) (by omega),
    (eLpNorm_weakIteratedFDeriv_le_enorm u (by omega)).trans hR, ?_, MemLp.coeFn_toLp _⟩, ?_⟩
  · rw [u.memWkp.eLpNorm_weakIteratedFDeriv_one_weakIteratedFDeriv (by omega)]
    exact (eLpNorm_weakIteratedFDeriv_le_enorm u (show i + 1 ≤ m + 1 by omega)).trans hR
  · refine Lp.ext ?_
    filter_upwards [L.coeFn_compLpL (p := q) (μ := μ.restrict Ω) (hmem.toLp _),
      MemLp.coeFn_toLp hmem, coeFn_derivLp i hi v, hvu] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, hL]
    rfl

/-- **`W^{m+1,a}(Ω) ⋐ W^{m,q}(Ω)` on bounded cone domains**: under the hypotheses of
`WkpSpace.totallyBounded_inclusionOfMemWkp_image_of_hasConeCondition`, the inclusion is a compact
operator. -/
theorem isCompactOperator_inclusionOfMemWkp_succ_of_hasConeCondition {a : ℝ≥0∞} [Fact (1 ≤ a)]
    [Fact (1 ≤ q)] (hΩ : HasConeCondition (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E))
    (ha : a ≠ ⊤) (hq : q ≠ ⊤) (haq : a.toReal⁻¹ - n⁻¹ < q.toReal⁻¹) {m : ℕ}
    (h : ∀ ⦃f : E → F⦄, MemWkp μ Ω a (m + 1) f → MemWkp μ Ω q m f) :
    IsCompactOperator (inclusionOfMemWkp μ Ω F h) :=
  (isCompactOperator_iff_isCompact_closure_image_closedBall
    (inclusionOfMemWkp μ Ω F h).toLinearMap one_pos).2
    ((totallyBounded_inclusionOfMemWkp_image_of_hasConeCondition hΩ hb ha hq haq h 1
      ).closure.isCompact_of_isClosed isClosed_closure)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- The intermediate exponent: for `1 ≤ p < ∞` and `1/q > 1/p - (k - j)/n`, there is
`1 ≤ a < ∞` with `W^{k,p}(Ω) ⊂ W^{j+1,a}(Ω)` (`a = p` or `1/a > 1/p - (k - j - 1)/n`) and
`1/a - 1/n < 1/q`. -/
private theorem exists_intermediate_exponent [NormedSpace ℝ E] (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hpq : p.toReal⁻¹ - ((k : ℝ) - j) / n < q.toReal⁻¹) :
    ∃ a : ℝ≥0∞, 1 ≤ a ∧ a ≠ ⊤ ∧
      (a ≤ p ∨ p.toReal⁻¹ - ((k : ℝ) - (j + 1 : ℕ)) / n < a.toReal⁻¹) ∧
      a.toReal⁻¹ - n⁻¹ < q.toReal⁻¹ := by
  rcases (Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ n).eq_or_lt with hn | hn
  · -- `n = 0`: take `a = p`
    exact ⟨p, hp1, hp, Or.inl le_rfl, by simpa [← hn] using hpq⟩
  have hQ : 0 ≤ q.toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have hn0 : 0 < n⁻¹ := inv_pos.2 hn
  have e : p.toReal⁻¹ - ((k : ℝ) - (j + 1 : ℕ)) / n - n⁻¹ = p.toReal⁻¹ - ((k : ℝ) - j) / n := by
    push_cast
    field_simp
    ring
  obtain ⟨δ, hδ0, hδ⟩ := exists_between (lt_min (sub_pos.2 hpq) hn0)
  obtain ⟨a, ha1, ha, h, hle⟩ := ENNReal.exists_le_or_lt_toReal_inv hp1 hp
    (p.toReal⁻¹ - ((k : ℝ) - (j + 1 : ℕ)) / n) hδ0
  refine ⟨a, ha1, ha, h, ?_⟩
  have h1 := hδ.trans_le (min_le_left _ _)
  have h2 := hδ.trans_le (min_le_right _ _)
  rcases max_cases (p.toReal⁻¹ - ((k : ℝ) - (j + 1 : ℕ)) / n) 0 with h3 | h3 <;> linarith

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **Compact Sobolev embedding `W^{k,p}(Ω) ⋐ W^{j,q}(Ω)` on bounded cone domains**: let `Ω` be
bounded and open with the cone condition, `1 ≤ p < ∞`, `1 ≤ q < ∞`, `j < k` with
`1/q > 1/p - (k - j)/n` and `F` finite-dimensional. Then the inclusion
`W^{k,p}(Ω; F) → W^{j,q}(Ω; F)` is a compact operator (for any proof `h` of the inclusion of the
function spaces, e.g. `MemWkp.memWkp_of_hasConeCondition`). -/
theorem isCompactOperator_inclusionOfMemWkp_of_hasConeCondition
    (hΩ : HasConeCondition (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E)) (hp : p ≠ ⊤)
    (hq : q ≠ ⊤) (hjk : j < k) (hpq : p.toReal⁻¹ - ((k : ℝ) - j) / n < q.toReal⁻¹)
    (h : ∀ ⦃f : E → F⦄, MemWkp μ Ω p k f → MemWkp μ Ω q j f) :
    IsCompactOperator (inclusionOfMemWkp μ Ω F h) := by
  obtain ⟨a, ha1, ha, hpa, haq⟩ := exists_intermediate_exponent (E := E) (q := q) Fact.out hp hpq
  have : Fact (1 ≤ a) := ⟨ha1⟩
  have h₁ : ∀ ⦃f : E → F⦄, MemWkp μ Ω p k f → MemWkp μ Ω a (j + 1) f := fun f hf ↦
    hf.memWkp_of_hasConeCondition hΩ hb Fact.out hp hjk ha1 hpa
  have h₂ : ∀ ⦃f : E → F⦄, MemWkp μ Ω a (j + 1) f → MemWkp μ Ω q j f := fun f hf ↦
    hf.memWkp_of_hasConeCondition hΩ hb ha1 ha (Nat.le_succ j) Fact.out (Or.inr (by
      push_cast
      (rw [add_sub_cancel_left, one_div] at *; assumption)))
  have hK := (isCompactOperator_inclusionOfMemWkp_succ_of_hasConeCondition hΩ hb ha hq haq
    h₂).comp_clm (inclusionOfMemWkp μ Ω F h₁)
  have heq : ⇑(inclusionOfMemWkp μ Ω F h) =
      ⇑(inclusionOfMemWkp μ Ω F h₂) ∘ ⇑(inclusionOfMemWkp μ Ω F h₁) := by
    funext u
    refine toLp_injective (Lp.ext ?_)
    have e₁ := coeFn_inclusionOfMemWkp h u
    have e₂ := coeFn_inclusionOfMemWkp h₂ (inclusionOfMemWkp μ Ω F h₁ u)
    have e₃ := coeFn_inclusionOfMemWkp h₁ u
    exact e₁.trans (e₂.trans e₃).symm
  rw [heq]
  exact hK

/-- **Compact Sobolev embedding `W^{k,p}(Ω) ⋐ W^{j,q}(Ω)`, existence form**: under the hypotheses
of `WkpSpace.isCompactOperator_inclusionOfMemWkp_of_hasConeCondition` (without `h`), there is a
compact operator `T : W^{k,p}(Ω; F) → W^{j,q}(Ω; F)` with `T u = u` a.e. on `Ω`. -/
theorem exists_isCompactOperator_of_hasConeCondition_higherOrder
    (hΩ : HasConeCondition (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E)) (hp : p ≠ ⊤)
    (hq : q ≠ ⊤) (hjk : j < k) (hpq : p.toReal⁻¹ - ((k : ℝ) - j) / n < q.toReal⁻¹) :
    ∃ T : WkpSpace μ Ω p k F →L[ℝ] WkpSpace μ Ω q j F,
      (∀ u, (T u : E → F) =ᵐ[μ.restrict Ω] u) ∧ IsCompactOperator T := by
  have h : ∀ ⦃f : E → F⦄, MemWkp μ Ω p k f → MemWkp μ Ω q j f := fun f hf ↦
    hf.memWkp_of_hasConeCondition hΩ hb Fact.out hp hjk.le Fact.out (Or.inr hpq)
  exact ⟨_, coeFn_inclusionOfMemWkp h,
    isCompactOperator_inclusionOfMemWkp_of_hasConeCondition hΩ hb hp hq hjk hpq h⟩

/-- **Compact Sobolev embedding `W^{k,p}(Ω) ⋐ W^{j,q}(Ω)`, sequence form**: under the hypotheses
of `WkpSpace.isCompactOperator_inclusionOfMemWkp_of_hasConeCondition`, every bounded sequence of
`W^{k,p}(Ω; F)` has a subsequence converging in `W^{j,q}(Ω; F)`. -/
theorem exists_subseq_tendsto_inclusionOfMemWkp_of_hasConeCondition
    (hΩ : HasConeCondition (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E)) (hp : p ≠ ⊤)
    (hq : q ≠ ⊤) (hjk : j < k) (hpq : p.toReal⁻¹ - ((k : ℝ) - j) / n < q.toReal⁻¹)
    (h : ∀ ⦃f : E → F⦄, MemWkp μ Ω p k f → MemWkp μ Ω q j f) (u : ℕ → WkpSpace μ Ω p k F)
    {C : ℝ} (hC : ∀ i, ‖u i‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (w : WkpSpace μ Ω q j F), StrictMono φ ∧
      Tendsto (fun i ↦ inclusionOfMemWkp μ Ω F h (u (φ i))) atTop (𝓝 w) := by
  have hT := isCompactOperator_inclusionOfMemWkp_of_hasConeCondition hΩ hb hp hq hjk hpq h
  obtain ⟨K, hK, hsub⟩ := (isCompactOperator_iff_image_closedBall_subset_compact
    (inclusionOfMemWkp μ Ω F h).toLinearMap (r := max C 1) (by positivity)).1 hT
  obtain ⟨w, -, φ, hφ, hw⟩ := hK.tendsto_subseq fun i ↦
    hsub ⟨u i, mem_closedBall_zero_iff.2 ((hC i).trans (le_max_left _ _)), rfl⟩
  exact ⟨φ, w, hφ, hw⟩

end WkpSpace

end PDEResLib
