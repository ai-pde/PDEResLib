import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm

/-!
# The Gagliardo seminorm under changes of variables

Behaviour of the Gagliardo seminorm `PDEResLib.fracDiffENorm μ Ω p s g` under changes of variables
`g ↦ g ∘ T`, on arbitrary sets `Ω` and for every exponent `p` (including `p = ∞`); `n = dim E`.

## Main results

* `PDEResLib.fracDiffENorm_comp_measurableEquiv`: for a measurable equivalence `T` scaling distances
  by `r > 0` and pushing `μ` forward to `c • μ`,
  `[g ∘ T]_{W^{s,p}(T⁻¹ Ω)} = r^{s + n/p} (c²)^{1/p} [g]_{W^{s,p}(Ω)}`, for every `g`. Its special
  cases, all without measurability hypotheses on `g`:
  * translations (`fracDiffENorm_comp_add_right`, `fracDiffENorm_univ_comp_add_right`), for any
    right-invariant measure;
  * dilations and affine maps `x ↦ b + t x` for an additive Haar measure, with the factor
    `|t|^{s - n/p}` (`fracDiffENorm_comp_smul`, `fracDiffENorm_univ_comp_smul`,
    `fracDiffENorm_comp_add_smul`);
  * linear isometries of a finite-dimensional normed space
    (`fracDiffENorm_comp_linearIsometryEquiv`; no inner product is needed).
* `Lᵖ` norms: `eLpNorm_comp_measurableEquiv_of_map_eq` (`‖g ∘ T‖_{Lᵖ(T⁻¹ Ω)} = c^{1/p} ‖g‖_{Lᵖ(Ω)}`)
  and `eLpNorm_comp_add_smul` (factor `|t|^{-n/p}`).
* **Lipschitz pullbacks**: `fracDiffENorm_comp_le_of_map_le`: if `Φ` pushes `μ|_N` forward to at
  most `C μ|_U` and is `L`-Lipschitz on `N`, then
  `[g ∘ Φ]_{W^{s,p}(N)} ≤ (C²)^{1/p} L^{s + n/p} [g]_{W^{s,p}(U)}` (`s ≥ 0`), with the
  measure-preserving case `fracDiffENorm_comp_le_of_measurePreserving`; the two-sheeted maps of
  reflections across a boundary satisfy its hypothesis (`map_ite_le_two_smul`,
  `Sobolev/Calculus/ChangeOfVariables/Lp.lean`).
-/

open MeasureTheory TopologicalSpace Filter Set Topology
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-- **`Lᵖ` norms under a measure-scaling measurable equivalence**: if `T` pushes `μ` forward to
`c • ν`, `c ≠ 0`, then `‖g ∘ T‖_{Lᵖ(T⁻¹ Ω, μ)} = c^{1/p} ‖g‖_{Lᵖ(Ω, ν)}`, for every `g`, every set
`Ω` and every `p`. -/
theorem eLpNorm_comp_measurableEquiv_of_map_eq {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {G : Type*} [NormedAddCommGroup G]
    (T : α ≃ᵐ β) {c : ℝ≥0∞} (hc : c ≠ 0) (hμ : μ.map T = c • ν) (p : ℝ≥0∞) (Ω : Set β)
    (g : β → G) :
    eLpNorm (g ∘ T) p (μ.restrict (T ⁻¹' Ω)) = c ^ (1 / p).toReal * eLpNorm g p (ν.restrict Ω) := by
  rw [← T.measurableEmbedding.eLpNorm_map_measure, ← T.restrict_map, hμ, Measure.restrict_smul,
    eLpNorm_smul_measure_of_ne_zero hc, smul_eq_mul]

/-! ### Changes of variables -/

section ChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ : Measure E} [SFinite μ] {p : ℝ≥0∞} {s : ℝ} {g : E → G}

local notation "n" => (Module.finrank ℝ E : ℝ)

/-- **Change of variables under a similarity**: if the measurable equivalence `T` scales distances
by `r > 0` (`‖T x - T y‖ = r ‖x - y‖`) and pushes `μ` forward to `c • μ`, `c ≠ 0`, then
`[g ∘ T]_{W^{s,p}(T⁻¹ Ω)} = r^{s + n/p} (c²)^{1/p} [g]_{W^{s,p}(Ω)}`, for every `g` and every set
`Ω`. -/
theorem fracDiffENorm_comp_measurableEquiv (T : E ≃ᵐ E) {c : ℝ≥0∞} (hc : c ≠ 0)
    (hμ : μ.map T = c • μ) {r : ℝ} (hr : 0 < r) (hT : ∀ x y, ‖T x - T y‖ = r * ‖x - y‖)
    (Ω : Set E) (g : E → G) :
    fracDiffENorm μ (T ⁻¹' Ω) p s (g ∘ T) =
      ENNReal.ofReal (r ^ (s + n * p⁻¹.toReal)) * (c * c) ^ (1 / p).toReal *
        fracDiffENorm μ Ω p s g := by
  set e := s + n * p⁻¹.toReal
  have hker : fracDiffQuot p s (g ∘ T) = r ^ e • (fracDiffQuot p s g ∘ Prod.map T T) := by
    ext z
    simp only [fracDiffQuot, Function.comp_apply, Prod.map_fst, Prod.map_snd, Pi.smul_apply,
      smul_smul, hT]
    congr 1
    rw [Real.mul_rpow hr.le (norm_nonneg _), ← mul_assoc, ← Real.rpow_add hr, add_neg_cancel,
      Real.rpow_zero, one_mul]
  have hemb : MeasurableEmbedding (Prod.map T T) := (T.prodCongr T).measurableEmbedding
  have hmap : ((μ.restrict (T ⁻¹' Ω)).prod (μ.restrict (T ⁻¹' Ω))).map (Prod.map T T) =
      (c * c) • ((μ.restrict Ω).prod (μ.restrict Ω)) := by
    rw [← Measure.map_prod_map _ _ T.measurable T.measurable, ← T.restrict_map, hμ,
      Measure.restrict_smul, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  rw [fracDiffENorm, hker, eLpNorm_const_smul, ← hemb.eLpNorm_map_measure, hmap,
    eLpNorm_smul_measure_of_ne_zero (mul_ne_zero hc hc),
    Real.enorm_eq_ofReal (Real.rpow_nonneg hr.le _), smul_eq_mul, mul_assoc, fracDiffENorm]

/-- **Translation invariance** for a right-invariant measure, for every `g` and every set `Ω`:
`[g(· + a)]_{W^{s,p}(Ω - a)} = [g]_{W^{s,p}(Ω)}`. -/
theorem fracDiffENorm_comp_add_right [MeasurableAdd E] [μ.IsAddRightInvariant] (a : E)
    (Ω : Set E) (g : E → G) :
    fracDiffENorm μ ((· + a) ⁻¹' Ω) p s (fun x => g (x + a)) = fracDiffENorm μ Ω p s g := by
  have h := fracDiffENorm_comp_measurableEquiv (p := p) (s := s) (MeasurableEquiv.addRight a)
    one_ne_zero (by rw [MeasurableEquiv.coe_addRight, one_smul]; exact map_add_right_eq_self μ a)
    one_pos (fun x y => by simp) Ω g
  exact h.trans (by simp)

/-- Translation invariance of the seminorm on the whole space. -/
theorem fracDiffENorm_univ_comp_add_right [MeasurableAdd E] [μ.IsAddRightInvariant] (a : E)
    (g : E → G) :
    fracDiffENorm μ univ p s (fun x => g (x + a)) = fracDiffENorm μ univ p s g := by
  simpa using fracDiffENorm_comp_add_right (μ := μ) (p := p) (s := s) a univ g

/-- **Pullback by a two-sheeted Lipschitz map**: if `Φ` pushes `μ` restricted to the measurable
set `N` forward to at most `C` times `μ` restricted to `U`, and `Φ` is `L`-Lipschitz on `N`, then
`[g ∘ Φ]_{W^{s,p}(N)} ≤ (C²)^{1/p} L^{s + n/p} [g]_{W^{s,p}(U)}` (`s ≥ 0`, `g` a.e. strongly
measurable on `U`). -/
theorem fracDiffENorm_comp_le_of_map_le [OpensMeasurableSpace E] [SecondCountableTopology E]
    {Φ : E → E} {N U : Set E} {C : ℝ≥0∞} {L : ℝ≥0} (hN : MeasurableSet N) (hΦ : Measurable Φ)
    (hdom : (μ.restrict N).map Φ ≤ C • μ.restrict U) (hlip : LipschitzOnWith L Φ N)
    (hs : 0 ≤ s) (hg : AEStronglyMeasurable g (μ.restrict U)) :
    fracDiffENorm μ N p s (g ∘ Φ) ≤
      (C * C) ^ (1 / p).toReal * (L : ℝ≥0∞) ^ (s + n * p⁻¹.toReal) * fracDiffENorm μ U p s g := by
  set e := s + n * p⁻¹.toReal
  have he : 0 ≤ e := add_nonneg hs (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
  have hqmp : QuasiMeasurePreserving Φ (μ.restrict N) (μ.restrict U) :=
    ⟨hΦ.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdom⟩
  have hcomp : g ∘ Φ =ᵐ[μ.restrict N] hg.mk g ∘ Φ := hqmp.ae hg.ae_eq_mk
  rw [fracDiffENorm_congr_ae hcomp, fracDiffENorm_congr_ae hg.ae_eq_mk]
  have hm := hg.stronglyMeasurable_mk
  set g₀ := hg.mk g
  have hNN : ∀ᵐ z ∂(μ.restrict N).prod (μ.restrict N), z ∈ N ×ˢ N := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hN.prod hN)
  have h₁ : fracDiffENorm μ N p s (g₀ ∘ Φ) ≤ ((L ^ e : ℝ≥0) : ℝ≥0∞) *
      eLpNorm (fracDiffQuot p s g₀ ∘ Prod.map Φ Φ) p ((μ.restrict N).prod (μ.restrict N)) := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      ((hm.comp_measurable hΦ).aestronglyMeasurable.fracDiffQuot p s) ?_ p
    filter_upwards [hNN] with z hz
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm, NNReal.coe_rpow]
    exact norm_fracDiffQuot_comp_le he g₀ z (hlip.norm_sub_le hz.1 hz.2)
  have hmap : ((μ.restrict N).prod (μ.restrict N)).map (Prod.map Φ Φ) ≤
      (C * C) • ((μ.restrict U).prod (μ.restrict U)) := by
    rw [← Measure.map_prod_map _ _ hΦ hΦ, mul_smul, ← Measure.prod_smul_left,
      ← Measure.prod_smul_right]
    exact Measure.prod_mono hdom hdom
  have h₂ : eLpNorm (fracDiffQuot p s g₀ ∘ Prod.map Φ Φ) p ((μ.restrict N).prod (μ.restrict N)) ≤
      (C * C) ^ (1 / p).toReal * fracDiffENorm μ U p s g₀ := by
    rw [← eLpNorm_map_measure (hm.fracDiffQuot p s).aestronglyMeasurable
      (hΦ.prodMap hΦ).aemeasurable]
    refine (eLpNorm_mono_measure _ hmap).trans ?_
    rcases eq_or_ne C 0 with rfl | hC
    · simp
    · rw [eLpNorm_smul_measure_of_ne_zero (mul_ne_zero hC hC), smul_eq_mul, fracDiffENorm]
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (zero_le)).trans_eq ?_)
  rw [ENNReal.coe_rpow_of_nonneg _ he]
  ring

/-- **Pullback by a measure-preserving Lipschitz map**: if `Φ` preserves `μ` and is `L`-Lipschitz
on `Φ⁻¹ U` (`U` measurable), then `[g ∘ Φ]_{W^{s,p}(Φ⁻¹ U)} ≤ L^{s + n/p} [g]_{W^{s,p}(U)}`
(`s ≥ 0`, `g` a.e. strongly measurable on `U`). -/
theorem fracDiffENorm_comp_le_of_measurePreserving [OpensMeasurableSpace E]
    [SecondCountableTopology E] {Φ : E → E} {U : Set E} {L : ℝ≥0}
    (hΦ : MeasurePreserving Φ μ μ) (hU : MeasurableSet U) (hlip : LipschitzOnWith L Φ (Φ ⁻¹' U))
    (hs : 0 ≤ s) (hg : AEStronglyMeasurable g (μ.restrict U)) :
    fracDiffENorm μ (Φ ⁻¹' U) p s (g ∘ Φ) ≤
      (L : ℝ≥0∞) ^ (s + n * p⁻¹.toReal) * fracDiffENorm μ U p s g := by
  have h := fracDiffENorm_comp_le_of_map_le (p := p) (C := 1) (hU.preimage hΦ.measurable)
    hΦ.measurable (by rw [(hΦ.restrict_preimage hU).map_eq, one_smul]) hlip hs hg
  simpa using h

end ChangeOfVariables

/-! ### Linear changes of variables for additive Haar measures -/

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞} {s : ℝ}

local notation "n" => (Module.finrank ℝ E : ℝ)

/-- **Scaling under dilations**: for `t ≠ 0`, every `g` and every set `Ω`,
`[g(t ·)]_{W^{s,p}(t⁻¹ Ω)} = |t|^{s - n/p} [g]_{W^{s,p}(Ω)}`. -/
theorem fracDiffENorm_comp_smul {t : ℝ} (ht : t ≠ 0) (Ω : Set E) (g : E → G) :
    fracDiffENorm μ ((t • ·) ⁻¹' Ω) p s (fun x => g (t • x)) =
      ENNReal.ofReal (|t| ^ (s - n * p⁻¹.toReal)) * fracDiffENorm μ Ω p s g := by
  have htt : 0 < |t| := abs_pos.2 ht
  have hc : ENNReal.ofReal |(t ^ Module.finrank ℝ E)⁻¹| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have h := fracDiffENorm_comp_measurableEquiv (μ := μ) (p := p) (s := s)
    (Homeomorph.smulOfNeZero t ht).toMeasurableEquiv hc
    (by rw [Homeomorph.toMeasurableEquiv_coe]; exact Measure.map_addHaar_smul μ ht) htt
    (fun x y => by simp [← smul_sub, norm_smul]) Ω g
  refine h.trans ?_
  congr 1
  rw [← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_inv, abs_pow, ← Real.rpow_natCast, ← Real.rpow_neg htt.le, ← Real.rpow_add htt,
    ← Real.rpow_mul htt.le, ← Real.rpow_add htt, one_div]
  congr 1
  ring

/-- Scaling of the seminorm on the whole space: `[g(t ·)]_{W^{s,p}(E)} = |t|^{s - n/p} [g]`. -/
theorem fracDiffENorm_univ_comp_smul {t : ℝ} (ht : t ≠ 0) (g : E → G) :
    fracDiffENorm μ univ p s (fun x => g (t • x)) =
      ENNReal.ofReal (|t| ^ (s - n * p⁻¹.toReal)) * fracDiffENorm μ univ p s g := by
  simpa using fracDiffENorm_comp_smul (μ := μ) (p := p) (s := s) ht univ g

/-- **Scaling under affine maps** `x ↦ b + t x`, `t ≠ 0`, for every `g` and every set `Ω`:
`[g(b + t ·)]_{W^{s,p}(T⁻¹ Ω)} = |t|^{s - n/p} [g]_{W^{s,p}(Ω)}`. -/
theorem fracDiffENorm_comp_add_smul (b : E) {t : ℝ} (ht : t ≠ 0) (Ω : Set E) (g : E → G) :
    fracDiffENorm μ ((fun x => b + t • x) ⁻¹' Ω) p s (fun x => g (b + t • x)) =
      ENNReal.ofReal (|t| ^ (s - n * p⁻¹.toReal)) * fracDiffENorm μ Ω p s g := by
  have e₁ : (fun x : E => b + t • x) ⁻¹' Ω = (t • ·) ⁻¹' ((· + b) ⁻¹' Ω) := by
    ext x
    simp [add_comm]
  have e₂ : (fun x => g (b + t • x)) = fun x => (fun y => g (y + b)) (t • x) := by
    ext x
    simp [add_comm]
  rw [e₁, e₂]
  exact (fracDiffENorm_comp_smul ht _ fun y => g (y + b)).trans
    (by rw [fracDiffENorm_comp_add_right])

omit [NormedSpace ℝ G] in
/-- **`Lᵖ` norms under affine maps** `x ↦ b + t x`, `t ≠ 0`, for every `g`, every set `Ω` and every
`p`: `‖g(b + t ·)‖_{Lᵖ(T⁻¹ Ω)} = |t|^{-n/p} ‖g‖_{Lᵖ(Ω)}`. -/
theorem eLpNorm_comp_add_smul (b : E) {t : ℝ} (ht : t ≠ 0) (Ω : Set E) (g : E → G) :
    eLpNorm (fun x => g (b + t • x)) p (μ.restrict ((fun x => b + t • x) ⁻¹' Ω)) =
      ENNReal.ofReal (|t| ^ (-(n * p⁻¹.toReal))) * eLpNorm g p (μ.restrict Ω) := by
  have htt : 0 < |t| := abs_pos.2 ht
  have hc : ENNReal.ofReal |(t ^ Module.finrank ℝ E)⁻¹| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have e₁ : (fun x : E => b + t • x) ⁻¹' Ω = (t • ·) ⁻¹' ((· + b) ⁻¹' Ω) := by
    ext x
    simp [add_comm]
  have e₂ : (fun x => g (b + t • x)) = (fun y => g (y + b)) ∘ fun x => t • x := by
    ext x
    simp [add_comm]
  have h₁ := eLpNorm_comp_measurableEquiv_of_map_eq (μ := μ) (ν := μ)
    (Homeomorph.smulOfNeZero t ht).toMeasurableEquiv hc
    (by rw [Homeomorph.toMeasurableEquiv_coe]; exact Measure.map_addHaar_smul μ ht) p
    ((· + b) ⁻¹' Ω) fun y => g (y + b)
  have h₂ : eLpNorm (fun y => g (y + b)) p (μ.restrict ((· + b) ⁻¹' Ω)) =
      eLpNorm g p (μ.restrict Ω) := by
    have h := eLpNorm_comp_measurableEquiv_of_map_eq (μ := μ) (ν := μ)
      (MeasurableEquiv.addRight b) one_ne_zero
      (by rw [MeasurableEquiv.coe_addRight, one_smul]; exact map_add_right_eq_self μ b) p Ω g
    rw [MeasurableEquiv.coe_addRight, ENNReal.one_rpow, one_mul] at h
    exact h
  rw [e₁, e₂]
  refine h₁.trans ?_
  rw [h₂, ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg, abs_inv,
    abs_pow, ← Real.rpow_natCast, ← Real.rpow_neg htt.le, ← Real.rpow_mul htt.le, one_div]
  congr 3
  ring

/-- A linear isometry equivalence of a finite-dimensional normed space preserves every additive
Haar measure (no inner product is needed: it maps the unit ball onto itself). -/
private theorem map_linearIsometryEquiv_eq_self_of_normed (L : E ≃ₗᵢ[ℝ] E) : μ.map L = μ := by
  set f : E →ₗ[ℝ] E := (L.toLinearEquiv : E →ₗ[ℝ] E)
  have hdet : LinearMap.det f ≠ 0 := (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  have hball := Measure.addHaar_image_linearMap μ f (Metric.ball 0 1)
  have himg : ⇑f '' Metric.ball 0 1 = Metric.ball 0 1 := by
    simp [f]
  rw [himg] at hball
  have h₁ : ENNReal.ofReal |LinearMap.det f| = 1 :=
    (ENNReal.mul_eq_right (Metric.measure_ball_pos μ 0 one_pos).ne'
      measure_ball_lt_top.ne).1 hball.symm
  rw [ENNReal.ofReal_eq_one] at h₁
  have h₂ := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  rw [abs_inv, h₁, inv_one, ENNReal.ofReal_one, one_smul] at h₂
  exact h₂

/-- **Invariance under linear isometries**, for every `g` and every set `Ω`:
`[g ∘ L]_{W^{s,p}(L⁻¹ Ω)} = [g]_{W^{s,p}(Ω)}`. -/
theorem fracDiffENorm_comp_linearIsometryEquiv (L : E ≃ₗᵢ[ℝ] E) (Ω : Set E) (g : E → G) :
    fracDiffENorm μ (L ⁻¹' Ω) p s (g ∘ L) = fracDiffENorm μ Ω p s g := by
  have h := fracDiffENorm_comp_measurableEquiv (μ := μ) (p := p) (s := s)
    L.toHomeomorph.toMeasurableEquiv one_ne_zero
    (by rw [Homeomorph.toMeasurableEquiv_coe, one_smul]
        exact map_linearIsometryEquiv_eq_self_of_normed L) one_pos
    (fun x y => by
      simp only [Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph]
      rw [← map_sub, L.norm_map, one_mul]) Ω g
  exact h.trans (by simp)

end Haar

end PDEResLib
