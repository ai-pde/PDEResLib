import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.CrossExponent
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Convergence

/-!
# Compactness of `W^{t,p}(Ω) → W^{s,q}(Ω)` across exponents

Let `E` be a finite-dimensional real inner-product space of dimension `n ≥ 1` with an additive Haar
measure `μ`, and `Ω` a bounded open set with Lipschitz boundary. For real orders `0 ≤ s < t`,
`1 ≤ p < ∞`, `1 ≤ q ≤ ∞` with `s - n/q < t - n/p` (`1/∞ = 0`) and `F` finite-dimensional, the
inclusion `W^{t,p}(Ω; F) → W^{s,q}(Ω; F)` is a compact operator. For `p = 2`, `t = 2 + ε`: the
compact embedding `H^{2+ε}(Ω) ⋐ W^{s,q}(Ω)` for `s < 2 + ε`, `s - n/q < 2 + ε - n/2`.

## Main results

* `WspSpace.inclusionOfMemWsp`: the inclusion `W^{t,p}(Ω) → W^{s,q}(Ω)` for any exponents and
  any `Ω`, as a continuous linear map, given the inclusion of the function spaces (closed graph
  theorem; for instance `MemWsp.of_hasLipschitzBoundary`).
* `IsCompactOperator.of_forall_exists_subseq_tendsto`: a continuous linear map is
  compact when the images of bounded sequences have convergent subsequences.
* **`WspSpace.isCompactOperator_inclusionOfMemWsp_of_hasLipschitzBoundary`**: the compact
  embedding; sequence forms
  `WspSpace.exists_subseq_tendsto_inclusionOfMemWsp_of_hasLipschitzBoundary` and, when the
  sequence converges in `Lᵖ(Ω)`, convergence of the whole sequence in `W^{s,q}(Ω)`
  to the same limit (`WspSpace.tendsto_inclusionOfMemWsp_of_tendsto_toLp`);
  `WspSpace.exists_isCompactOperator_two_add_of_hasLipschitzBoundary`: `H^{2+ε}(Ω) ⋐ W^{s,q}(Ω)`.

## Proof

Choose `s < t' < t₁ ≤ t` with `⌊t'⌋ = ⌊t₁⌋`, `t₁ ∉ ℕ` and the Sobolev condition at `t'`. The
inclusion factors as `W^{t,p} → W^{t₁,p} → W^{t',p} → W^{s,q}`; the outer maps are continuous
(`MemWsp.of_hasLipschitzBoundary`), the middle one is compact (`W^{t₁,p} ⋐ W^{⌊t₁⌋,p}` and
interpolation of the top-order seminorm, `WkpSpace.exists_tendsto_ofWkpSpace`).
-/

open MeasureTheory Set Module TopologicalSpace Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace PDEResLib

/-- **A sequential criterion for compact operators**: a continuous linear map `T` between normed
spaces is compact if for every bounded sequence `u` some subsequence of `T ∘ u` converges. -/
theorem _root_.IsCompactOperator.of_forall_exists_subseq_tendsto {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y}
    (h : ∀ u : ℕ → X, (∀ n, ‖u n‖ ≤ 1) →
      ∃ (φ : ℕ → ℕ) (y : Y), StrictMono φ ∧ Tendsto (fun n ↦ T (u (φ n))) atTop (𝓝 y)) :
    IsCompactOperator T := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap one_pos).2 ?_
  rw [isCompact_iff_isSeqCompact]
  intro x hx
  have hb : ∀ n, ∃ b ∈ closedBall (0 : X) 1, dist (x n) (T b) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨b, hb, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 (hx n) _ Nat.one_div_pos_of_nat
    exact ⟨b, hb, hd⟩
  choose b hbB hbd using hb
  obtain ⟨φ, y, hφ, hy⟩ := h b fun n ↦ mem_closedBall_zero_iff.1 (hbB n)
  refine ⟨y, isClosed_closure.mem_of_tendsto hy (Eventually.of_forall fun k ↦
    subset_closure (mem_image_of_mem _ (hbB (φ k)))), φ, hφ, ?_⟩
  exact tendsto_of_tendsto_of_dist hy (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ (dist_comm _ _).trans_le (hbd (φ n)).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p q : ℝ≥0∞} {s t : ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

local notation "n" => (finrank ℝ E : ℝ)

namespace WspSpace

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)]

variable [IsLocallyFiniteMeasure μ]

variable (μ Ω F) in
/-- **The inclusion `W^{t,p}(Ω; F) → W^{s,q}(Ω; F)`** for arbitrary exponents, as a continuous
linear map, given the inclusion `h` of the function spaces (for instance
`MemWsp.of_hasLipschitzBoundary`). Continuity follows from the closed graph theorem
(`PDEResLib.continuousLinearMapOfAEEq`: limits in `Lᵖ` and in `L^q` agree a.e., both being
limits in measure). -/
def inclusionOfMemWsp (h : ∀ ⦃f : E → F⦄, MemWsp μ Ω p t f → MemWsp μ Ω q s f) :
    WspSpace μ Ω p t F →L[ℝ] WspSpace μ Ω q s F :=
  continuousLinearMapOfAEEq (toLpCLM ℝ μ Ω p t F) (toLpCLM ℝ μ Ω q s F) (fun _ _ e ↦ ext e)
    (fun u ↦ ofMemWsp (h u.memWsp)) fun u ↦ coeFn_ofMemWsp (h u.memWsp)

/-- The inclusion is the identity on the underlying functions. -/
theorem coeFn_inclusionOfMemWsp (h : ∀ ⦃f : E → F⦄, MemWsp μ Ω p t f → MemWsp μ Ω q s f)
    (u : WspSpace μ Ω p t F) :
    (inclusionOfMemWsp μ Ω F h u : E → F) =ᵐ[μ.restrict Ω] u :=
  coeFn_ofMemWsp (h u.memWsp)

/-- A limit in `W^{s,q}(Ω)` of the images of a sequence converging in `Lᵖ(Ω)` is the `Lᵖ` limit. -/
private theorem ae_eq_of_tendsto_inclusion
    (h : ∀ ⦃f : E → F⦄, MemWsp μ Ω p t f → MemWsp μ Ω q s f) {u : ℕ → WspSpace μ Ω p t F}
    {v : Lp F p (μ.restrict Ω)} (hv : Tendsto (fun k ↦ (u k).toLp) atTop (𝓝 v))
    {w : WspSpace μ Ω q s F}
    (hw : Tendsto (fun k ↦ inclusionOfMemWsp μ Ω F h (u k)) atTop (𝓝 w)) :
    (v : E → F) =ᵐ[μ.restrict Ω] w :=
  ae_eq_of_tendsto_of_ae_eq hv (((toLpCLM ℝ μ Ω q s F).continuous.tendsto w).comp hw)
    fun k ↦ (coeFn_inclusionOfMemWsp h (u k)).symm

end WspSpace

/-- Intermediate orders for the factorization `W^{t,p} → W^{t₁,p} ⋐ W^{t',p} → W^{s,q}`. -/
private theorem exists_intermediate_orders {s t D : ℝ} (hst : s < t) (hD : 0 < D) :
    ∃ t₁ t' : ℝ, s < t' ∧ t' < t₁ ∧ t₁ ≤ t ∧ t - t' < D ∧ ⌊t'⌋₊ = ⌊t₁⌋₊ ∧
      Int.fract t₁ ≠ 0 := by
  -- both orders are chosen below `t` in the interval `(⌈t⌉ - 1, t)`, where the floor is constant
  have hfl : ∀ x : ℝ, ⌈t⌉ - 1 < x → x < t → ⌊x⌋ = ⌈t⌉ - 1 := fun x h₁ h₂ ↦
    Int.floor_eq_iff.2 ⟨by push_cast; exact h₁.le, by push_cast; linarith [Int.le_ceil t]⟩
  obtain ⟨t', ht', ht't⟩ := exists_between (a₁ := max (max s (t - D)) (⌈t⌉ - 1)) (a₂ := t)
    (max_lt (max_lt hst (by linarith)) (by linarith [Int.ceil_lt_add_one t]))
  obtain ⟨⟨hst', hDt'⟩, hct'⟩ := (max_lt_iff.1 ht').imp_left max_lt_iff.1
  obtain ⟨t₁, ht't₁, ht₁t⟩ := exists_between ht't
  refine ⟨t₁, t', hst', ht't₁, ht₁t.le, by linarith, ?_, ?_⟩
  · rw [← Int.floor_toNat, ← Int.floor_toNat, hfl t' hct' ht't, hfl t₁ (hct'.trans ht't₁) ht₁t]
  · rw [← Int.self_sub_floor, hfl t₁ (hct'.trans ht't₁) ht₁t]
    push_cast
    linarith

section Compact

variable [μ.IsAddHaarMeasure] [Fact (1 ≤ p)] [Fact (1 ≤ q)]

namespace WspSpace

/-- **Same-band compactness `W^{t₁,p}(Ω) ⋐ W^{t',p}(Ω)`** for `t' < t₁`, `⌊t'⌋ = ⌊t₁⌋`,
`t₁ ∉ ℕ`, on bounded Lipschitz domains (`F` finite-dimensional), sequence form. -/
theorem exists_subseq_tendsto_inclusionOfMemWsp_of_floor_eq [FiniteDimensional ℝ F]
    (hp : p ≠ ⊤) (hL : HasLipschitzBoundary (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E))
    {t₁ t' : ℝ} (ht' : 0 ≤ t') (hfl : ⌊t'⌋₊ = ⌊t₁⌋₊) (hlt : t' < t₁)
    (hfr : Int.fract t₁ ≠ 0) (h : ∀ ⦃f : E → F⦄, MemWsp μ Ω p t₁ f → MemWsp μ Ω p t' f)
    (u : ℕ → WspSpace μ Ω p t₁ F) {C : ℝ} (hC : ∀ k, ‖u k‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (w : WspSpace μ Ω p t' F), StrictMono φ ∧
      Tendsto (fun k ↦ inclusionOfMemWsp μ Ω F h (u (φ k))) atTop (𝓝 w) := by
  have hΩ : μ Ω ≠ ⊤ := hb.measure_lt_top.ne
  obtain ⟨φ, a, hφ, ha⟩ := exists_subseq_tendsto_inclusion_toWkpSpace_of_hasLipschitzBoundary
    hp hfr hL hb hfl.le u hC
  have hσ' : Int.fract t' < Int.fract t₁ := by
    rw [← Int.self_sub_floor, ← Int.self_sub_floor, ← natCast_floor_eq_intCast_floor ht',
      ← natCast_floor_eq_intCast_floor (ht'.trans hlt.le), hfl]
    linarith
  set v : ℕ → WkpSpace μ Ω p ⌊t'⌋₊ F :=
    fun k ↦ WkpSpace.inclusion ℝ μ Ω p F hfl.le (u (φ k)).toWkpSpace
  have hbd : ∀ k, fracDiffENorm μ Ω p (Int.fract t₁) ((v k).derivLp ⌊t'⌋₊ le_rfl) ≤
      ENNReal.ofReal C := fun k ↦ by
    have e : ((v k).derivLp ⌊t'⌋₊ le_rfl : E → FrobeniusMultilinear E F ⌊t'⌋₊) =ᵐ[μ.restrict Ω]
        fun x ↦ FrobeniusMultilinear.toFrobenius
          (weakIteratedFDeriv μ Ω ⌊t'⌋₊ (u (φ k) : E → F) x) :=
      WkpSpace.coeFn_derivLp _ _ _
    have e' := homogeneousWspENorm_of_fract_ne_zero (p := p) hfr
      ⟨_, (u (φ k)).memWsp.1.hasWeakFTaylorSeriesUpTo⟩
    rw [← hfl] at e'
    rw [fracDiffENorm_congr_ae e, ← e']
    refine (homogeneousWspENorm_le_enorm hfr _).trans ?_
    simpa using ENNReal.ofReal_le_ofReal (hC _)
  obtain ⟨hu', hv, hconv⟩ := WkpSpace.exists_tendsto_ofWkpSpace (s := t') hp hΩ hσ' ha
    ENNReal.ofReal_ne_top hbd
  refine ⟨φ, _, hφ, hconv.congr fun k ↦ ext (Lp.ext ?_)⟩
  exact (coeFn_inclusionOfMemWsp h (u (φ k))).symm

variable [Nontrivial E] [FiniteDimensional ℝ F]

/-- **Compact Sobolev embedding `W^{t,p}(Ω) ⋐ W^{s,q}(Ω)` across exponents**: let `Ω` be bounded
and open with Lipschitz boundary (`n = dim E ≥ 1`), `1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, `0 ≤ s < t` with
`s - n/q < t - n/p` (`1/∞ = 0`), and `F` finite-dimensional. Then the inclusion
`W^{t,p}(Ω; F) → W^{s,q}(Ω; F)` is a compact operator (for any proof `h` of the inclusion of
the function spaces, e.g. `MemWsp.of_hasLipschitzBoundary`). -/
theorem isCompactOperator_inclusionOfMemWsp_of_hasLipschitzBoundary (hp : p ≠ ⊤)
    (hL : HasLipschitzBoundary (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E)) (hs : 0 ≤ s)
    (hst : s < t) (hsob : s - n * q.toReal⁻¹ < t - n * p.toReal⁻¹)
    (h : ∀ ⦃f : E → F⦄, MemWsp μ Ω p t f → MemWsp μ Ω q s f) :
    IsCompactOperator (inclusionOfMemWsp μ Ω F h) := by
  have hp1 : 1 ≤ p := Fact.out
  have hq1 : 1 ≤ q := Fact.out
  obtain ⟨t₁, t', hst', ht't₁, ht₁t, hD, hfl, hfr⟩ := exists_intermediate_orders hst
    (D := (t - n * p.toReal⁻¹) - (s - n * q.toReal⁻¹)) (by linarith)
  have h₁ : ∀ ⦃f : E → F⦄, MemWsp μ Ω p t f → MemWsp μ Ω p t₁ f := fun f hf ↦ by
    rcases ht₁t.eq_or_lt with rfl | hlt
    · exact hf
    · exact hf.of_hasLipschitzBoundary hL hb hp1 hp hp1 (by linarith) hlt (by linarith)
  have h₂ : ∀ ⦃f : E → F⦄, MemWsp μ Ω p t₁ f → MemWsp μ Ω p t' f := fun f hf ↦
    hf.mono_order hp1 hp hb.measure_lt_top.ne (by linarith) hfl ht't₁.le
  have h₃ : ∀ ⦃f : E → F⦄, MemWsp μ Ω p t' f → MemWsp μ Ω q s f := fun f hf ↦
    hf.of_hasLipschitzBoundary hL hb hp1 hp hq1 hs hst' (by linarith)
  set A := inclusionOfMemWsp μ Ω F h₁
  set B := inclusionOfMemWsp μ Ω F h₃
  refine IsCompactOperator.of_forall_exists_subseq_tendsto fun u hu ↦ ?_
  obtain ⟨φ, w, hφ, hw⟩ := exists_subseq_tendsto_inclusionOfMemWsp_of_floor_eq hp hL hb
    (by linarith) hfl ht't₁ hfr h₂ (fun k ↦ A (u k)) (C := ‖A‖ * 1) fun k ↦
      A.le_opNorm_of_le (hu k)
  refine ⟨φ, B w, hφ, ((B.continuous.tendsto w).comp hw).congr fun k ↦ ext (Lp.ext ?_)⟩
  filter_upwards [coeFn_inclusionOfMemWsp h₃ (inclusionOfMemWsp μ Ω F h₂ (A (u (φ k)))),
    coeFn_inclusionOfMemWsp h₂ (A (u (φ k))), coeFn_inclusionOfMemWsp h₁ (u (φ k)),
    coeFn_inclusionOfMemWsp h (u (φ k))] with x e₁ e₂ e₃ e₄
  exact e₁.trans (e₂.trans (e₃.trans e₄.symm))

/-- **Compact Sobolev embedding across exponents, existence form**: under the hypotheses of
`WspSpace.isCompactOperator_inclusionOfMemWsp_of_hasLipschitzBoundary` there is a compact operator
`T : W^{t,p}(Ω; F) → W^{s,q}(Ω; F)` with `T u = u` a.e. on `Ω`. -/
theorem exists_isCompactOperator_of_hasLipschitzBoundary (hp : p ≠ ⊤)
    (hL : HasLipschitzBoundary (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E)) (hs : 0 ≤ s)
    (hst : s < t) (hsob : s - n * q.toReal⁻¹ < t - n * p.toReal⁻¹) :
    ∃ T : WspSpace μ Ω p t F →L[ℝ] WspSpace μ Ω q s F,
      (∀ u, (T u : E → F) =ᵐ[μ.restrict Ω] u) ∧ IsCompactOperator T := by
  have h : ∀ ⦃f : E → F⦄, MemWsp μ Ω p t f → MemWsp μ Ω q s f := fun f hf ↦
    hf.of_hasLipschitzBoundary hL hb Fact.out hp Fact.out hs hst hsob
  exact ⟨_, coeFn_inclusionOfMemWsp h,
    isCompactOperator_inclusionOfMemWsp_of_hasLipschitzBoundary hp hL hb hs hst hsob h⟩

/-- **Compact Sobolev embedding across exponents, sequence form**: every bounded sequence of
`W^{t,p}(Ω; F)` has a subsequence converging in `W^{s,q}(Ω; F)` (hypotheses of
`WspSpace.isCompactOperator_inclusionOfMemWsp_of_hasLipschitzBoundary`). -/
theorem exists_subseq_tendsto_inclusionOfMemWsp_of_hasLipschitzBoundary (hp : p ≠ ⊤)
    (hL : HasLipschitzBoundary (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E)) (hs : 0 ≤ s)
    (hst : s < t) (hsob : s - n * q.toReal⁻¹ < t - n * p.toReal⁻¹)
    (h : ∀ ⦃f : E → F⦄, MemWsp μ Ω p t f → MemWsp μ Ω q s f) (u : ℕ → WspSpace μ Ω p t F)
    {C : ℝ} (hC : ∀ k, ‖u k‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (w : WspSpace μ Ω q s F), StrictMono φ ∧
      Tendsto (fun k ↦ inclusionOfMemWsp μ Ω F h (u (φ k))) atTop (𝓝 w) := by
  have hT := isCompactOperator_inclusionOfMemWsp_of_hasLipschitzBoundary hp hL hb hs hst hsob h
  obtain ⟨K, hK, hsub⟩ := (isCompactOperator_iff_image_closedBall_subset_compact
    (inclusionOfMemWsp μ Ω F h).toLinearMap (r := max C 1) (by positivity)).1 hT
  obtain ⟨w, -, φ, hφ, hw⟩ := hK.tendsto_subseq fun k ↦
    hsub ⟨u k, mem_closedBall_zero_iff.2 ((hC k).trans (le_max_left _ _)), rfl⟩
  exact ⟨φ, w, hφ, hw⟩

/-- **Convergence of the whole sequence**: if `u` is bounded in `W^{t,p}(Ω; F)` and `u k → v` in
`Lᵖ(Ω)`, then `u k → w` in `W^{s,q}(Ω; F)` for an element `w` with `w = v` a.e. on `Ω`
(hypotheses of `WspSpace.isCompactOperator_inclusionOfMemWsp_of_hasLipschitzBoundary`). For
`p = 2`, `t = 2 + ε`: a bounded sequence of `H^{2+ε}(Ω)` converging in `H²(Ω)` (hence in `L²(Ω)`)
converges to the same limit in `W^{s,q}(Ω)`. -/
theorem tendsto_inclusionOfMemWsp_of_tendsto_toLp (hp : p ≠ ⊤)
    (hL : HasLipschitzBoundary (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E)) (hs : 0 ≤ s)
    (hst : s < t) (hsob : s - n * q.toReal⁻¹ < t - n * p.toReal⁻¹)
    (h : ∀ ⦃f : E → F⦄, MemWsp μ Ω p t f → MemWsp μ Ω q s f) {u : ℕ → WspSpace μ Ω p t F}
    {C : ℝ} (hC : ∀ k, ‖u k‖ ≤ C) {v : Lp F p (μ.restrict Ω)}
    (hv : Tendsto (fun k ↦ (u k).toLp) atTop (𝓝 v)) :
    ∃ w : WspSpace μ Ω q s F, (w : E → F) =ᵐ[μ.restrict Ω] v ∧
      Tendsto (fun k ↦ inclusionOfMemWsp μ Ω F h (u k)) atTop (𝓝 w) := by
  have key : ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop → ∃ (φ : ℕ → ℕ) (w : WspSpace μ Ω q s F),
      (w : E → F) =ᵐ[μ.restrict Ω] v ∧
        Tendsto (fun k ↦ inclusionOfMemWsp μ Ω F h (u (ψ (φ k)))) atTop (𝓝 w) := fun ψ hψ ↦ by
    obtain ⟨φ, w, hφ, hw⟩ := exists_subseq_tendsto_inclusionOfMemWsp_of_hasLipschitzBoundary hp
      hL hb hs hst hsob h (fun k ↦ u (ψ k)) fun k ↦ hC _
    exact ⟨φ, w, (ae_eq_of_tendsto_inclusion h (hv.comp (hψ.comp hφ.tendsto_atTop)) hw).symm,
      hw⟩
  obtain ⟨φ₀, w, hw, -⟩ := key id tendsto_id
  refine ⟨w, hw, tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_⟩
  obtain ⟨φ, w', hw', hlim⟩ := key ψ hψ
  exact ⟨φ, (ext (Lp.ext (hw'.trans hw.symm)) : w' = w) ▸ hlim⟩

/-- **`H^{2+ε}(Ω) ⋐ W^{s,q}(Ω)`** on bounded Lipschitz domains: for `0 ≤ s < 2 + ε`,
`1 ≤ q ≤ ∞` and `s - n/q < 2 + ε - n/2` there is a compact operator
`T : W^{2+ε,2}(Ω; F) → W^{s,q}(Ω; F)` with `T u = u` a.e. on `Ω` (the special case `p = 2`,
`t = 2 + ε` of `WspSpace.exists_isCompactOperator_of_hasLipschitzBoundary`). -/
theorem exists_isCompactOperator_two_add_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E)) {ε : ℝ}
    (hs : 0 ≤ s) (hst : s < 2 + ε) (hsob : s - n * q.toReal⁻¹ < 2 + ε - n / 2) :
    ∃ T : WspSpace μ Ω 2 (2 + ε) F →L[ℝ] WspSpace μ Ω q s F,
      (∀ u, (T u : E → F) =ᵐ[μ.restrict Ω] u) ∧ IsCompactOperator T :=
  exists_isCompactOperator_of_hasLipschitzBoundary ENNReal.ofNat_ne_top hL hb hs hst (by
    exact hsob)

end WspSpace

end Compact

end PDEResLib
