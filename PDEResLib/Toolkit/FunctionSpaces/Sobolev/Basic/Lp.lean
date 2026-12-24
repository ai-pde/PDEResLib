import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.MeanInequalities
import PDEResLib.Toolkit.MeasureTheory.Lp.NormWithoutMeasurability

/-!
# Auxiliary facts on `Lᵖ` norms

General facts on Mathlib's `Lᵖ` seminorm `MeasureTheory.eLpNorm`, real-valued `Lᵖ` norm
`MeasureTheory.lpNorm` and `Lᵖ` spaces, used throughout the Sobolev core. Nothing here involves
derivatives.

## Main definitions

* `PDEResLib.lpOfLE`: the identity of functions as a linear map `Lᵖ(ν) → Lᵖ(ν')` for `ν' ≤ ν`
  (`PDEResLib.coeFn_lpOfLE`).
* `PDEResLib.continuousLinearMapOfAEEq i j hj T hT`: a map `T : X → Y` between Banach spaces
  with continuous linear maps `i : X → Lᵖ(ν)`, `j : Y → L^q(ν)` (`j` injective) which is the
  identity on the underlying functions, as a continuous linear map (closed graph theorem). It
  builds the inclusions `WkpSpace.inclusionOfMemWkp` and `WspSpace.inclusionOfMemWsp`.

## Main results

* `PDEResLib.lpNorm_congr_ae`: `lpNorm` only depends on the a.e. class of the function.
* `PDEResLib.lpNorm_rpow_eq_integral`: `‖f‖ₚᵖ = ∫ ‖f‖ᵖ` for `0 < p < ∞`, and its extended form
  `PDEResLib.eLpNorm_rpow_toReal_eq_lintegral` (`‖f‖ₚᵖ = ∫⁻ ‖f‖ₑᵖ`, no measurability).
* `PDEResLib.eLpNorm_two_sq`, `PDEResLib.lintegral_enorm_sq_eq_enorm_sq`,
  `PDEResLib.lintegral_enorm_sq_lt_top_of_memLp`: squared `L²` norms as lower integrals.
* `PDEResLib.eLpNorm_restrict_iUnion_le`: an `Lᵖ` bound on every set of an increasing sequence
  passes to the union (`p < ∞`).
* `PDEResLib.tendsto_eLpNorm_zero_of_dominated`: **dominated convergence in `Lᵖ`** (`p < ∞`,
  along a countably generated filter); `ENNReal.tendsto_zero_of_tendsto_rpow`.
* `PDEResLib.eLpNorm_le_of_norm_le_of_support_subset`: `‖f‖_{Lᵖ} ≤ ν(K)^{1/p} C` for `‖f‖ ≤ C`
  vanishing off `K`, and the superadditivity `PDEResLib.sum_eLpNorm_rpow_restrict_le` of
  `S ↦ ‖f‖_{Lᵖ(S)}ᵖ` over a.e.-disjoint pieces.
* `MeasureTheory.MemLp.integrableOn_of_subset`: a function in `Lᵖ(U)`, `p ≥ 1`, is integrable on
  every `K ⊆ U` of finite measure.
* `PDEResLib.enorm_setAverage_le`: `‖⨍_B g‖ₑ ≤ μ(B)⁻¹ ∫_B ‖g‖ₑ`, and Jensen's inequality
  `PDEResLib.enorm_setAverage_sub_rpow_le` (`‖⨍_S φ - v‖ᴾ ≤ μ(S)⁻¹ ∫_S ‖φ - v‖ᴾ`, `1 ≤ P`), with
  the constant-first form `PDEResLib.enorm_const_sub_setAverage_rpow_le`.
* `PDEResLib.eLpNorm_rpow_smul`: `‖w^{1/p} g‖_{Lᵖ(μ)} = ‖g‖_{Lᵖ(w μ)}` for an a.e.-measurable
  weight `w ≥ 0`, every `g` and `0 < p < ∞` (`w μ = μ.withDensity (ofReal ∘ w)`).
* `PDEResLib.eLpNorm_comp_add_sub_le`: `‖g(· + h) - g‖_{Lᵖ} ≤ 2 ‖g‖_{Lᵖ}` for a
  right-invariant measure (`1 ≤ p`).
* `PDEResLib.eLpNorm_const_mul_ennreal`: `‖c f‖_{Lᵖ} = c ‖f‖_{Lᵖ}` for `ℝ≥0∞`-valued `f`.
* `PDEResLib.ae_eq_of_tendsto_of_ae_eq`: limits in `Lᵖ` and in `L^q` of a.e. equal sequences
  agree a.e.
* `PDEResLib.tsum_indicator_dyadic_le`: the dyadic intervals `(τ 2ᵏ, τ 2ᵏ⁺¹)` are disjoint, so
  `∑ₖ 1_{(τ2ᵏ, τ2ᵏ⁺¹)}(t) c ≤ c`.
* Exponents through their reciprocals (`1/∞ = 0`): `ENNReal.le_iff_toReal_inv_le`
  (`u ≤ v ↔ 1/v ≤ 1/u` for `1 ≤ u, v`), and for the exponent `(ofReal x)⁻¹`:
  `ENNReal.toReal_inv_inv_ofReal`, `ENNReal.one_le_inv_ofReal`.
-/

open MeasureTheory Filter Set Topology Function
open scoped ENNReal

noncomputable section

namespace PDEResLib

/-! ### The real-valued `Lᵖ` norm -/

section LpNorm

variable {α : Type*} {m : MeasurableSpace α} {ν : Measure α} {G : Type*} [NormedAddCommGroup G]
  {p : ℝ≥0∞}

/-- `‖f‖ₚᵖ = ∫ ‖f‖ᵖ` for an a.e. strongly measurable `f` and `0 < p < ∞`. -/
theorem lpNorm_rpow_eq_integral {f : α → G} (hf : AEStronglyMeasurable f ν) (hp₀ : p ≠ 0)
    (hp : p ≠ ∞) : lpNorm f p ν ^ p.toReal = ∫ x, ‖f x‖ ^ p.toReal ∂ν := by
  rw [lpNorm_eq_integral_norm_rpow_toReal hp₀ hp hf, Real.rpow_inv_rpow
    (integral_nonneg fun x => by positivity) (ENNReal.toReal_ne_zero.2 ⟨hp₀, hp⟩)]

/-- The `Lᵖ` norm only depends on the a.e. class of the function. -/
theorem lpNorm_congr_ae {f g : α → G} (hfg : f =ᵐ[ν] g) : lpNorm f p ν = lpNorm g p ν := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae hfg]

end LpNorm

/-! ### The `Lᵖ` seminorm as an integral -/

/-- `‖f‖_{Lᵖ(ν)}ᵖ = ∫ ‖f‖ᵖ dν` for `0 < p < ∞`. -/
theorem eLpNorm_rpow_toReal_eq_lintegral {α ε : Type*} [MeasurableSpace α] [NormedAddCommGroup ε]
    {ν : Measure α} {f : α → ε} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) :
    eLpNormWithoutMeasurability f p ν ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂ν := by
  rw [eLpNormWithoutMeasurability_eq_lintegral hp0 hp, ← ENNReal.rpow_mul,
    one_div_mul_cancel (ENNReal.toReal_pos hp0 hp).ne', ENNReal.rpow_one]

/-! ### Squared `L²` norms as lower integrals -/

section L2

variable {α G : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup G]

/-- `‖g‖²_{L²} = ∫ ‖g‖²`, for any `g`. -/
theorem eLpNorm_two_sq (g : α → G) : eLpNormWithoutMeasurability g 2 ν ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν := by
  simpa using eLpNorm_rpow_toReal_eq_lintegral (f := g) (ν := ν)
    (p := 2) two_ne_zero ENNReal.ofNat_ne_top

/-- The square of the `L²` norm as a lower integral. -/
theorem lintegral_enorm_sq_eq_enorm_sq (u : Lp G 2 ν) : ∫⁻ x, ‖u x‖ₑ ^ 2 ∂ν = ‖u‖ₑ ^ 2 := by
  rw [Lp.eNorm_def, ← eLpNormWithoutMeasurability_eq (Lp.memLp u).aestronglyMeasurable,
    eLpNorm_two_sq]

/-- The `L²` norm of `x ↦ ‖g x‖` as a lower integral is finite for `g ∈ L²`. -/
theorem lintegral_enorm_sq_lt_top_of_memLp {g : α → G} (hg : MemLp g 2 ν) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν < ⊤ := by
  rw [← eLpNorm_two_sq, eLpNormWithoutMeasurability_eq hg.aestronglyMeasurable]
  exact ENNReal.pow_lt_top hg.eLpNorm_lt_top

end L2

/-! ### Monotone exhaustion -/

/-- **`Lᵖ` bounds pass to increasing unions** (`0 < p < ∞`): if `‖g‖_{Lᵖ(A k)} ≤ C` for an
increasing sequence of measurable sets `A k`, then `‖g‖_{Lᵖ(⋃ A k)} ≤ C`. -/
theorem eLpNorm_restrict_iUnion_le {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    {ν : Measure α} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {A : ℕ → Set α}
    (hA : ∀ k, MeasurableSet (A k)) (hmono : Monotone A) {g : α → G} {C : ℝ≥0∞}
    (h : ∀ k, eLpNormWithoutMeasurability g p (ν.restrict (A k)) ≤ C) :
    eLpNormWithoutMeasurability g p (ν.restrict (⋃ k, A k)) ≤ C := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set w : α → ℝ≥0∞ := fun x => ‖g x‖ₑ ^ p.toReal
  have hS : ∀ S, MeasurableSet S →
      eLpNormWithoutMeasurability g p (ν.restrict S) = (ν.withDensity w S) ^ (1 / p.toReal) := by
    intro S hS
    rw [eLpNormWithoutMeasurability_eq_lintegral hp0 hp, withDensity_apply _ hS]
  rw [hS _ (MeasurableSet.iUnion hA), hmono.measure_iUnion]
  have hk : ∀ k, ν.withDensity w (A k) ≤ C ^ p.toReal := fun k => by
    have := h k
    rw [hS _ (hA k)] at this
    calc ν.withDensity w (A k) = ((ν.withDensity w (A k)) ^ (1 / p.toReal)) ^ p.toReal := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
      _ ≤ C ^ p.toReal := ENNReal.rpow_le_rpow this hq.le
  calc (⨆ k, ν.withDensity w (A k)) ^ (1 / p.toReal) ≤ (C ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (iSup_le hk) (by positivity)
    _ = C := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- Convergence in the Lᵖ norm implies convergence of the extended norms. -/
theorem tendsto_eLpNorm_of_tendsto_eLpNorm_sub
    {ι α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    {ν : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] {l : Filter ι}
    {F : ι → α → G} {g : α → G} (hF : ∀ i, AEStronglyMeasurable (F i) ν)
    (hg : MemLp g p ν)
    (hlim : Tendsto (fun i => eLpNorm (F i - g) p ν) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (F i) p ν) l (𝓝 (eLpNorm g p ν)) := by
  have hu : Tendsto (fun i => eLpNorm (F i - g) p ν + eLpNorm g p ν) l
      (𝓝 (eLpNorm g p ν)) := by simpa using hlim.add_const (eLpNorm g p ν)
  have hl : Tendsto (fun i => eLpNorm g p ν - eLpNorm (F i - g) p ν) l
      (𝓝 (eLpNorm g p ν)) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := eLpNorm g p ν)) hlim
      (Or.inl hg.eLpNorm_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun i => ?_) fun i => ?_
  · rw [tsub_le_iff_right, ← eLpNorm_congr_ae (ae_of_all ν (fun x =>
      show (F i - (F i - g)) x = g x by simp))]
    exact eLpNorm_sub_le Fact.out
  · rw [← eLpNorm_congr_ae (ae_of_all ν (fun x => show (F i - g + g) x = F i x by simp))]
    exact eLpNorm_add_le Fact.out

/-! ### Dominated convergence in `Lᵖ` -/

section Dominated

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {G : Type*} [NormedAddCommGroup G]
  {p : ℝ≥0∞}

/-- **Dominated convergence in `Lᵖ`**, `p < ∞`: if `f i → 0` a.e. along a countably generated
filter and `‖f i‖ ≤ g` a.e. with `g ∈ Lᵖ`, then `‖f i‖_{Lᵖ} → 0`. -/
theorem tendsto_eLpNorm_zero_of_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → α → G} {g : α → ℝ} (hp : p ≠ ⊤) (hf : ∀ i, AEStronglyMeasurable (f i) ν)
    (hg : MemLp g p ν) (hfg : ∀ i, ∀ᵐ x ∂ν, ‖f i x‖ ≤ g x)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun i => f i x) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) p ν) l (𝓝 0) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · have hzero : (fun i => eLpNorm (f i) 0 ν) = fun _ => 0 := by
      funext i
      exact eLpNorm_exponent_zero (hf i)
    rw [hzero]
    exact tendsto_const_nhds
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have key : Tendsto (fun i => ∫⁻ x, ‖f i x‖ₑ ^ p.toReal ∂ν) l (𝓝 (∫⁻ _, 0 ∂ν)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun x => ‖g x‖ₑ ^ p.toReal)
      (Eventually.of_forall fun i => (hf i).enorm.pow_const _)
      (Eventually.of_forall fun i => (hfg i).mono fun x hx => ?_)
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp hg.eLpNorm_lt_top).ne
      (hlim.mono fun x hx => ?_)
    · refine ENNReal.rpow_le_rpow ?_ hq.le
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hx.trans (le_abs_self _))
    · have := (hx.enorm.ennrpow_const p.toReal)
      rwa [enorm_zero, ENNReal.zero_rpow_of_pos hq] at this
  rw [lintegral_zero] at key
  have := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0 |>.comp key
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at this
  refine this.congr fun i => ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hf i)]
  rfl

/-- `a i ^ q → 0` implies `a i → 0` in `[0, ∞]`, for `q > 0`. -/
theorem _root_.ENNReal.tendsto_zero_of_tendsto_rpow {ι : Type*} {l : Filter ι} {a : ι → ℝ≥0∞}
    {q : ℝ} (hq : 0 < q) (h : Tendsto (fun i => a i ^ q) l (𝓝 0)) : Tendsto a l (𝓝 0) := by
  have := (ENNReal.continuous_rpow_const (y := q⁻¹)).tendsto 0 |>.comp h
  simpa [Function.comp_def, ENNReal.rpow_rpow_inv hq.ne',
    ENNReal.zero_rpow_of_pos (inv_pos.2 hq)] using this

end Dominated

/-! ### Bounded functions and pieces -/

section Pieces

variable {α ε : Type*} [MeasurableSpace α] [NormedAddCommGroup ε]

/-- `‖f‖_{Lᵖ(ν)} ≤ ν(K)^{1/p} C` when `‖f‖ ≤ C` a.e. and `f = 0` outside `K` (any set). -/
theorem eLpNorm_le_of_norm_le_of_support_subset {ν : Measure α} {f : α → ε} {K : Set α}
    (hK : support f ⊆ K) {C : ℝ} (hC : ∀ᵐ x ∂ν, ‖f x‖ ≤ C) (p : ℝ≥0∞) :
    eLpNormWithoutMeasurability f p ν ≤ ν K ^ p.toReal⁻¹ * ENNReal.ofReal C := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNormWithoutMeasurability]
  rcases eq_or_ne p ∞ with rfl | hp
  · simpa [eLpNormWithoutMeasurability] using eLpNormEssSup_le_of_ae_bound hC
  have hq := ENNReal.toReal_pos hp0 hp
  rw [eLpNormWithoutMeasurability_eq_lintegral hp0 hp, one_div]
  have hsupp : support (fun x => ‖f x‖ₑ ^ p.toReal) ⊆ K := by
    intro x hx
    apply hK
    contrapose! hx
    simp [notMem_support.mp hx, ENNReal.zero_rpow_of_pos hq]
  rw [← setLIntegral_eq_of_support_subset hsupp]
  calc
    _ ≤ (∫⁻ _ in K, ENNReal.ofReal C ^ p.toReal ∂ν) ^ p.toReal⁻¹ :=
      ENNReal.rpow_le_rpow (lintegral_mono_ae ((ae_restrict_of_ae hC).mono fun x hx => by
        rw [← ofReal_norm]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) hq.le)) (by positivity)
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.mul_rpow_of_nonneg _ _
        (by positivity), ← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one, mul_comm]

/-- **Superadditivity of `‖f‖ᵖ` over pieces**: for finitely many a.e.-disjoint null-measurable
`S i ⊆ T` and `0 < p < ∞`, `∑ᵢ ‖f‖_{Lᵖ(S i)}ᵖ ≤ ‖f‖_{Lᵖ(T)}ᵖ`. -/
theorem sum_eLpNorm_rpow_restrict_le (ν : Measure α) {ι : Type*} [Fintype ι] {S : ι → Set α}
    (hS : ∀ i, NullMeasurableSet (S i) ν) (hd : Pairwise (AEDisjoint ν on S)) {T : Set α}
    (hST : ∀ i, S i ⊆ T) {f : α → ε} {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ⊤) :
    ∑ i, eLpNormWithoutMeasurability f p (ν.restrict (S i)) ^ p.toReal ≤ eLpNormWithoutMeasurability f p (ν.restrict T) ^ p.toReal := by
  simp_rw [eLpNorm_rpow_toReal_eq_lintegral hp₀ hp]
  rw [← tsum_fintype (L := SummationFilter.unconditional ι), ← lintegral_iUnion₀ hS hd]
  exact lintegral_mono_set (iUnion_subset hST)

end Pieces

/-! ### Integrability on subsets -/

/-! ### Averages -/

/-- The average over `B` is bounded by the average of the norm: `‖⨍_B g‖ₑ ≤ μ(B)⁻¹ ∫_B ‖g‖ₑ`. -/
theorem enorm_setAverage_le {E : Type*} [MeasurableSpace E] {μ : Measure E} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (B : Set E) :
    ‖⨍ z in B, g z ∂μ‖ₑ ≤ (μ B)⁻¹ * ∫⁻ z in B, ‖g z‖ₑ ∂μ := by
  rw [average_eq', Measure.restrict_apply_univ]
  refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
  rw [lintegral_smul_measure, smul_eq_mul]

/-- **Jensen's inequality for averages**: for `1 ≤ P`, a set `S` of finite positive measure, `φ`
integrable on `S` and any `v`, `‖⨍_S φ - v‖ᴾ ≤ μ(S)⁻¹ ∫_S ‖φ - v‖ᴾ`. -/
theorem enorm_setAverage_sub_rpow_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {S : Set α}
    (hS0 : ν S ≠ 0) (hSt : ν S ≠ ⊤) {φ : α → F} (hφ : IntegrableOn φ S ν) (v : F) {P : ℝ}
    (hP : 1 ≤ P) :
    ‖(⨍ y in S, φ y ∂ν) - v‖ₑ ^ P ≤ (ν S)⁻¹ * ∫⁻ y in S, ‖φ y - v‖ₑ ^ P ∂ν := by
  have hP0 : 0 < P := by linarith
  haveI : IsFiniteMeasure (ν.restrict S) := isFiniteMeasure_restrict.2 hSt
  have hreal : ν.real S ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hS0, hSt⟩
  have h1 : (⨍ y in S, φ y ∂ν) - v = (ν.real S)⁻¹ • ∫ y in S, (φ y - v) ∂ν := by
    rw [setAverage_eq, integral_sub hφ (integrable_const v), setIntegral_const, smul_sub,
      smul_smul, inv_mul_cancel₀ hreal, one_smul]
  have hinv : ‖(ν.real S)⁻¹‖ₑ = (ν S)⁻¹ := by
    rw [Real.enorm_of_nonneg (inv_nonneg.2 measureReal_nonneg),
      ENNReal.ofReal_inv_of_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm hreal)),
      ofReal_measureReal hSt]
  have hm : AEMeasurable (fun y => ‖φ y - v‖ₑ) (ν.restrict S) :=
    (hφ.aestronglyMeasurable.sub aestronglyMeasurable_const).enorm
  -- Hölder: `(∫_S f)^P ≤ ν(S)^(P - 1) ∫_S f^P`
  have hHolder : (∫⁻ y in S, ‖φ y - v‖ₑ ∂ν) ^ P ≤
      ν S ^ (P - 1) * ∫⁻ y in S, ‖φ y - v‖ₑ ^ P ∂ν := by
    rcases hP.eq_or_lt with rfl | hP1
    · simp
    have hconj := Real.HolderConjugate.conjExponent hP1
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.restrict S) hconj hm
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ, one_mul] at h
    have e : 1 / Real.conjExponent P * P = P - 1 := by
      rw [one_div, ← hconj.one_sub_inv, sub_mul, one_mul, inv_mul_cancel₀ hP0.ne']
    calc (∫⁻ y in S, ‖φ y - v‖ₑ ∂ν) ^ P
        ≤ ((∫⁻ y in S, ‖φ y - v‖ₑ ^ P ∂ν) ^ (1 / P) *
            ν S ^ (1 / Real.conjExponent P)) ^ P := ENNReal.rpow_le_rpow h hP0.le
      _ = ν S ^ (P - 1) * ∫⁻ y in S, ‖φ y - v‖ₑ ^ P ∂ν := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hP0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hP0.ne', ENNReal.rpow_one, e, mul_comm]
  calc ‖(⨍ y in S, φ y ∂ν) - v‖ₑ ^ P
      ≤ ((ν S)⁻¹ * ∫⁻ y in S, ‖φ y - v‖ₑ ∂ν) ^ P := by
        rw [h1, enorm_smul, hinv]
        gcongr
        exact enorm_integral_le_lintegral_enorm _
    _ ≤ (ν S)⁻¹ ^ P * (ν S ^ (P - 1) * ∫⁻ y in S, ‖φ y - v‖ₑ ^ P ∂ν) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hP0.le]
        gcongr
    _ = (ν S)⁻¹ * ∫⁻ y in S, ‖φ y - v‖ₑ ^ P ∂ν := by
        rw [← mul_assoc, ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ hS0 hSt,
          show -P + (P - 1) = -1 by ring, ENNReal.rpow_neg_one]

/-- **Jensen's inequality for averages, constant form**: for `0 < μ(B) < ∞`, `g` integrable on
`B`, `1 ≤ p < ∞` and a constant `c`, `‖c - ⨍_B g‖ₑᵖ ≤ μ(B)⁻¹ ∫_B ‖c - g z‖ₑᵖ dz`. -/
theorem enorm_const_sub_setAverage_rpow_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {p : ℝ≥0∞}
    {g : E → G} {B : Set E}
    (hB0 : μ B ≠ 0) (hB : μ B ≠ ∞) (hg : IntegrableOn g B μ) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (c : G) :
    ‖c - ⨍ z in B, g z ∂μ‖ₑ ^ p.toReal ≤ (μ B)⁻¹ * ∫⁻ z in B, ‖c - g z‖ₑ ^ p.toReal ∂μ := by
  simp_rw [enorm_sub_rev c]
  exact enorm_setAverage_sub_rpow_le hB0 hB hg c (by simpa using ENNReal.toReal_mono hp' hp)

/-! ### Weighted `Lᵖ` norms -/

/-- **Weighted `Lᵖ` norms**: `‖w^{1/p} g‖_{Lᵖ(μ)} = ‖g‖_{Lᵖ(w μ)}` for an a.e.-measurable weight
`w ≥ 0`, every `g` and `0 < p < ∞`. -/
theorem eLpNorm_rpow_smul {α : Type*} [MeasurableSpace α] {μ : Measure α} {w : α → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hw : AEMeasurable w μ)
    (hnn : ∀ᵐ x ∂μ, 0 ≤ w x) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (g : α → E) :
    eLpNormWithoutMeasurability (fun x => w x ^ (1 / p.toReal) • g x) p μ =
      eLpNormWithoutMeasurability g p (μ.withDensity fun x => ENNReal.ofReal (w x)) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNormWithoutMeasurability_eq_lintegral hp0 hp, eLpNormWithoutMeasurability_eq_lintegral hp0 hp,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hw.ennreal_ofReal
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  congr 1
  refine lintegral_congr_ae (hnn.mono fun x hx => ?_)
  simp only [Pi.mul_apply, enorm_smul]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpr.le, Real.enorm_of_nonneg (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hpr.le, ← Real.rpow_mul hx,
    one_div_mul_cancel hpr.ne', Real.rpow_one]

/-! ### Translation differences -/

/-! ### Comparing `Lᵖ` spaces of comparable measures -/

section LpOfLE

variable {X : Type*} [MeasurableSpace X] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {p : ℝ≥0∞} {ν ν' : Measure X}

/-- The identity of functions as a linear map `Lᵖ(ν) → Lᵖ(ν')` for `ν' ≤ ν`. Mathlib's
`LpToLpRestrictCLM` lands in `Lᵖ((μ.restrict Ω).restrict Ω')`, which is not syntactically
`Lᵖ(μ.restrict Ω')`. -/
def lpOfLE (h : ν' ≤ ν) : Lp G p ν →ₗ[ℝ] Lp G p ν' where
  toFun u := ((Lp.memLp u).mono_measure h).toLp u
  map_add' u v := by
    rw [← MemLp.toLp_add]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (ae_mono h (Lp.coeFn_add u v))
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (ae_mono h (Lp.coeFn_smul c u))

/-- `lpOfLE h u` is a.e. equal to `u` for `ν'`. -/
theorem coeFn_lpOfLE (h : ν' ≤ ν) (u : Lp G p ν) : (lpOfLE h u : X → G) =ᵐ[ν'] u :=
  MemLp.coeFn_toLp ((Lp.memLp u).mono_measure h)

end LpOfLE

/-- `‖c f‖_{Lᵖ} = c ‖f‖_{Lᵖ}` for `ℝ≥0∞`-valued `f` and `0 < p < ∞`. -/
theorem eLpNorm_const_mul_ennreal {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : α → ℝ≥0∞) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) :
    eLpNormWithoutMeasurability (fun x => c * f x) p ν = c * eLpNormWithoutMeasurability f p ν := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNormWithoutMeasurability_eq_lintegral hp0 hp, eLpNormWithoutMeasurability_eq_lintegral hp0 hp]
  simp only [enorm_eq_self]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hP.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hP.ne', ENNReal.rpow_one]

/-! ### Limits in different `Lᵖ` spaces and a closed graph construction -/

section ClosedGraph

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {G : Type*} [NormedAddCommGroup G]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

variable [NormedSpace ℝ G] {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (i : X →L[ℝ] Lp G p ν) (j : Y →L[ℝ] Lp G q ν)
  (hj : Function.Injective j) (T : X → Y) (hT : ∀ x, (j (T x) : α → G) =ᵐ[ν] i x)

section Linear

include hj hT

end Linear

variable [CompleteSpace X] [CompleteSpace Y]

end ClosedGraph

/-! ### Exponents through their reciprocals -/

end PDEResLib
