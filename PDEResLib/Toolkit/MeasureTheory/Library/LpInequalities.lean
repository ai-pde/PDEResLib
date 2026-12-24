import PDEResLib.Toolkit.MeasureTheory.Lp.NormWithoutMeasurability
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Complex.Hadamard

/-! ## L113: Lᵖ tools: Minkowski's integral inequality, approximate identities, convolution with smooth factors, Marcinkiewicz interpolation -/

/-! ### Minkowski's integral inequality

Ported from `PDE/MeasureTheory/MinkowskiIntegralInequality.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory ENNReal
open scoped ENNReal
namespace MinkowskiIntegral
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
section Truncation
variable [SigmaFinite μ]
/-- The truncation `H_N = min(H, N) 𝟙_{S_N}` of `H`, with `S_N` the spanning sets of `μ`. -/
noncomputable def trunc (μ : Measure α) [SigmaFinite μ] (H : α → ℝ≥0∞) (N : ℕ) : α → ℝ≥0∞ :=
  (spanningSets μ N).indicator fun x => min (H x) N

/-- `trunc μ H N x` is bounded above by `H x`. -/
theorem trunc_le (H : α → ℝ≥0∞) (N : ℕ) (x : α) : trunc μ H N x ≤ H x := by
  unfold trunc
  by_cases hx : x ∈ spanningSets μ N
  · rw [Set.indicator_of_mem hx]; exact min_le_left _ _
  · rw [Set.indicator_of_notMem hx]; exact zero_le

/-- `trunc μ H N x` is bounded above by `N`. -/
theorem trunc_le_nat (H : α → ℝ≥0∞) (N : ℕ) (x : α) : trunc μ H N x ≤ N := by
  unfold trunc
  by_cases hx : x ∈ spanningSets μ N
  · rw [Set.indicator_of_mem hx]; exact min_le_right _ _
  · rw [Set.indicator_of_notMem hx]; exact zero_le

/-- If `H` is measurable, then `trunc μ H N` is measurable. -/
theorem measurable_trunc {H : α → ℝ≥0∞} (hH : Measurable H) (N : ℕ) :
    Measurable (trunc μ H N) :=
  (hH.min measurable_const).indicator (measurableSet_spanningSets μ N)

/-- If `N ≤ M`, then `trunc μ H N x` is bounded above by `trunc μ H M x`. -/
theorem trunc_mono (H : α → ℝ≥0∞) {N M : ℕ} (hNM : N ≤ M) (x : α) :
    trunc μ H N x ≤ trunc μ H M x := by
  unfold trunc
  by_cases hx : x ∈ spanningSets μ N
  · have hxM : x ∈ spanningSets μ M := monotone_spanningSets μ hNM hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxM]
    exact min_le_min le_rfl (by exact_mod_cast hNM)
  · rw [Set.indicator_of_notMem hx]; exact zero_le

/-- `∫ H_N^p ≤ N^p μ(S_N) < ∞`. -/
theorem lintegral_trunc_rpow_lt_top (H : α → ℝ≥0∞) (N : ℕ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, trunc μ H N x ^ p ∂μ < ∞ := by
  have hle : ∀ x, trunc μ H N x ^ p ≤ (spanningSets μ N).indicator (fun _ => (N : ℝ≥0∞) ^ p) x := by
    intro x
    by_cases hx : x ∈ spanningSets μ N
    · rw [Set.indicator_of_mem hx]
      exact ENNReal.rpow_le_rpow (trunc_le_nat H N x) hp.le
    · rw [Set.indicator_of_notMem hx]
      have : trunc μ H N x = 0 := by
        unfold trunc; rw [Set.indicator_of_notMem hx]
      rw [this, ENNReal.zero_rpow_of_pos hp]
  calc ∫⁻ x, trunc μ H N x ^ p ∂μ
      ≤ ∫⁻ x, (spanningSets μ N).indicator (fun _ => (N : ℝ≥0∞) ^ p) x ∂μ := lintegral_mono hle
    _ = (N : ℝ≥0∞) ^ p * μ (spanningSets μ N) := by
        rw [lintegral_indicator (measurableSet_spanningSets μ N), setLIntegral_const]
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le (by simp))
        (measure_spanningSets_lt_top μ N)

/-- Pointwise, `H^p ≤ ⨆ N, H_N^p` (for `p ≥ 1`). -/
theorem rpow_le_iSup_trunc_rpow (H : α → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) (x : α) :
    H x ^ p ≤ ⨆ N, trunc μ H N x ^ p := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, x ∈ spanningSets μ N₀ := by
    have : x ∈ ⋃ i, spanningSets μ i := by rw [iUnion_spanningSets]; trivial
    exact Set.mem_iUnion.mp this
  by_cases htop : H x = ∞
  · -- the truncations equal `N` for large `N`, whose `p`-th powers are unbounded
    have key : ∀ r : NNReal, (r : ℝ≥0∞) ≤ ⨆ N, trunc μ H N x ^ p := by
      intro r
      obtain ⟨n, hn⟩ := exists_nat_ge (r : ℝ)
      set N := max (max n N₀) 1 with hN
      have hxN : x ∈ spanningSets μ N :=
        monotone_spanningSets μ ((le_max_right n N₀).trans (le_max_left _ 1)) hN₀
      have hval : trunc μ H N x = N := by
        unfold trunc
        rw [Set.indicator_of_mem hxN, htop, min_eq_right le_top]
      refine le_iSup_of_le N ?_
      rw [hval]
      have h1N : (1 : ℝ≥0∞) ≤ N := by exact_mod_cast le_max_right _ 1
      calc (r : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
        _ ≤ (N : ℝ≥0∞) := by exact_mod_cast (le_max_left n N₀).trans (le_max_left _ 1)
        _ = (N : ℝ≥0∞) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
        _ ≤ (N : ℝ≥0∞) ^ p := ENNReal.rpow_le_rpow_of_exponent_le h1N hp
    have : (⨆ N, trunc μ H N x ^ p) = ∞ := ENNReal.eq_top_of_forall_nnreal_le key
    rw [this]; exact le_top
  · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt htop
    set N := max n N₀ with hN
    have hxN : x ∈ spanningSets μ N := monotone_spanningSets μ (le_max_right n N₀) hN₀
    have hval : trunc μ H N x = H x := by
      unfold trunc
      rw [Set.indicator_of_mem hxN]
      refine min_eq_left ?_
      calc H x ≤ n := hn.le
        _ ≤ N := by exact_mod_cast le_max_left n N₀
    exact le_iSup_of_le N (le_of_eq (by rw [hval]))

end Truncation
section Main
variable [SigmaFinite μ] [SFinite ν]
/-- The core estimate: with `T = H_N` a truncation of `H(x) = ∫ F(x,y) dν`,
`∫ T^p ≤ (∫ T^p)^{1/q} · ∫ (∫ F(·,y)^p dμ)^{1/p} dν`. -/
theorem lintegral_trunc_rpow_le {F : α × β → ℝ≥0∞} (hF : Measurable F) {p q : ℝ}
    (hpq : p.HolderConjugate q) (N : ℕ) :
    ∫⁻ x, trunc μ (fun x => ∫⁻ y, F (x, y) ∂ν) N x ^ p ∂μ ≤
      (∫⁻ x, trunc μ (fun x => ∫⁻ y, F (x, y) ∂ν) N x ^ p ∂μ) ^ (1 / q) *
        ∫⁻ y, (∫⁻ x, F (x, y) ^ p ∂μ) ^ (1 / p) ∂ν := by
  set H : α → ℝ≥0∞ := fun x => ∫⁻ y, F (x, y) ∂ν with hHdef
  have hH : Measurable H := hF.lintegral_prod_right'
  set T := trunc μ H N with hTdef
  have hT : Measurable T := measurable_trunc hH N
  have hp1 : 1 < p := hpq.lt
  have hp0 : 0 ≤ p - 1 := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  -- Step 1: `T^p ≤ T^{p-1} H`
  have h1 : ∫⁻ x, T x ^ p ∂μ ≤ ∫⁻ x, T x ^ (p - 1) * H x ∂μ := by
    refine lintegral_mono fun x => ?_
    have : T x ^ p = T x ^ (p - 1) * T x ^ (1 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hp0 zero_le_one]; congr 1; ring
    rw [this, ENNReal.rpow_one]
    gcongr
    exact trunc_le H N x
  -- Step 2: Tonelli
  have h2 : ∫⁻ x, T x ^ (p - 1) * H x ∂μ = ∫⁻ y, ∫⁻ x, T x ^ (p - 1) * F (x, y) ∂μ ∂ν := by
    have hmeas : Measurable fun z : α × β => T z.1 ^ (p - 1) * F z := by
      exact ((hT.comp measurable_fst).pow_const _).mul hF
    calc ∫⁻ x, T x ^ (p - 1) * H x ∂μ
        = ∫⁻ x, ∫⁻ y, T x ^ (p - 1) * F (x, y) ∂ν ∂μ := by
          refine lintegral_congr fun x => ?_
          simp only [hHdef]
          have hm : Measurable fun y => F (x, y) := hF.comp measurable_prodMk_left
          rw [lintegral_const_mul _ hm]
      _ = ∫⁻ y, ∫⁻ x, T x ^ (p - 1) * F (x, y) ∂μ ∂ν :=
          lintegral_lintegral_swap hmeas.aemeasurable
  -- Step 3: Hölder in `x` for each `y`
  have h3 : ∀ y, ∫⁻ x, T x ^ (p - 1) * F (x, y) ∂μ ≤
      (∫⁻ x, T x ^ p ∂μ) ^ (1 / q) * (∫⁻ x, F (x, y) ^ p ∂μ) ^ (1 / p) := by
    intro y
    have hFy : Measurable fun x => F (x, y) := hF.comp measurable_prodMk_right
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq.symm
      (f := fun x => T x ^ (p - 1)) (g := fun x => F (x, y))
      ((hT.pow_const (p - 1)).aemeasurable) hFy.aemeasurable
    simp only [Pi.mul_apply] at hH
    refine hH.trans (le_of_eq ?_)
    congr 2
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.rpow_mul, hpq.sub_one_mul_conj]
  -- Step 4: assemble
  calc ∫⁻ x, T x ^ p ∂μ ≤ ∫⁻ x, T x ^ (p - 1) * H x ∂μ := h1
    _ = ∫⁻ y, ∫⁻ x, T x ^ (p - 1) * F (x, y) ∂μ ∂ν := h2
    _ ≤ ∫⁻ y, (∫⁻ x, T x ^ p ∂μ) ^ (1 / q) * (∫⁻ x, F (x, y) ^ p ∂μ) ^ (1 / p) ∂ν :=
        lintegral_mono h3
    _ = (∫⁻ x, T x ^ p ∂μ) ^ (1 / q) * ∫⁻ y, (∫⁻ x, F (x, y) ^ p ∂μ) ^ (1 / p) ∂ν := by
        rw [lintegral_const_mul]
        exact (hF.pow_const p).lintegral_prod_left'.pow_const _

/-- **Minkowski's integral inequality** (`ℝ≥0∞` version, `1 ≤ p < ∞`): for measurable
`F : α × β → ℝ≥0∞`,
`(∫ (∫ F(x,y) dν)^p dμ)^{1/p} ≤ ∫ (∫ F(x,y)^p dμ)^{1/p} dν`. -/
theorem lintegral_rpow_lintegral_le {F : α × β → ℝ≥0∞} (hF : Measurable F) {p : ℝ}
    (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, F (x, y) ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, F (x, y) ^ p ∂μ) ^ (1 / p) ∂ν := by
  rcases eq_or_lt_of_le hp with hp1 | hp1
  · -- `p = 1`: Tonelli
    subst hp1
    simp only [ENNReal.rpow_one, one_div, inv_one]
    exact le_of_eq (lintegral_lintegral_swap hF.aemeasurable)
  set R := ∫⁻ y, (∫⁻ x, F (x, y) ^ p ∂μ) ^ (1 / p) ∂ν with hR
  set H : α → ℝ≥0∞ := fun x => ∫⁻ y, F (x, y) ∂ν with hHdef
  have hH : Measurable H := hF.lintegral_prod_right'
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp1
  set q := p.conjExponent with hq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  have hp0' : (0 : ℝ) ≤ 1 / p := by positivity
  have hq0' : (0 : ℝ) ≤ 1 / q := by positivity
  have hsum : 1 / p + 1 / q = 1 := by
    have := hpq.inv_add_inv_eq_one
    simpa [one_div] using this
  -- each truncation satisfies the bound
  have hN : ∀ N : ℕ, ∫⁻ x, trunc μ H N x ^ p ∂μ ≤ R ^ p := by
    intro N
    set I := ∫⁻ x, trunc μ H N x ^ p ∂μ with hI
    have hIlt : I < ∞ := lintegral_trunc_rpow_lt_top H N hp0
    have hkey : I ≤ I ^ (1 / q) * R := lintegral_trunc_rpow_le hF hpq N
    have hIp : I ^ (1 / p) ≤ R := by
      by_cases hI0 : I = 0
      · rw [hI0, ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
      have hIq0 : I ^ (1 / q) ≠ 0 := by
        rw [Ne, ENNReal.rpow_eq_zero_iff]
        push Not
        exact ⟨fun h => absurd h hI0, fun h => absurd h hIlt.ne⟩
      have hIqt : I ^ (1 / q) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq0' hIlt.ne
      have hsplit : I = I ^ (1 / p) * I ^ (1 / q) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hp0' hq0', hsum, ENNReal.rpow_one]
      have hkey' : I ^ (1 / p) * I ^ (1 / q) ≤ R * I ^ (1 / q) :=
        calc I ^ (1 / p) * I ^ (1 / q) = I := hsplit.symm
          _ ≤ I ^ (1 / q) * R := hkey
          _ = R * I ^ (1 / q) := mul_comm _ _
      exact (ENNReal.mul_le_mul_iff_left hIq0 hIqt).mp hkey'
    calc I = (I ^ (1 / p)) ^ p := by rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
      _ ≤ R ^ p := ENNReal.rpow_le_rpow hIp hp0.le
  -- monotone convergence
  have hmono : Monotone fun N : ℕ => fun x => trunc μ H N x ^ p := fun N M hNM x =>
    ENNReal.rpow_le_rpow (trunc_mono H hNM x) hp0.le
  have hint : ∫⁻ x, H x ^ p ∂μ ≤ R ^ p := by
    calc ∫⁻ x, H x ^ p ∂μ ≤ ∫⁻ x, ⨆ N, trunc μ H N x ^ p ∂μ :=
          lintegral_mono fun x => rpow_le_iSup_trunc_rpow H hp x
      _ = ⨆ N, ∫⁻ x, trunc μ H N x ^ p ∂μ :=
          lintegral_iSup (fun N => (measurable_trunc hH N).pow_const p) hmono
      _ ≤ R ^ p := iSup_le hN
  calc (∫⁻ x, H x ^ p ∂μ) ^ (1 / p) ≤ (R ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hint hp0'
    _ = R := by rw [one_div, ENNReal.rpow_rpow_inv hp0.ne']

end Main
section Top
variable [SFinite μ] [SFinite ν]
/-- The value `(q : ℝ).toNNReal` of a rational, as an element of `ℝ≥0∞`. -/
noncomputable def ratVal (q : ℚ) : ℝ≥0∞ := ((q : ℝ).toNNReal : ℝ≥0∞)

open Classical in
/-- An upward-closed set of `ℝ≥0∞` has the same infimum as its rational members. -/
theorem sInf_eq_iInf_ratVal {S : Set ℝ≥0∞} (hS : ∀ a ∈ S, ∀ b, a ≤ b → b ∈ S) :
    sInf S = ⨅ q : ℚ, (if ratVal q ∈ S then ratVal q else ⊤) := by
  apply le_antisymm
  · refine le_iInf fun q => ?_
    split_ifs with h
    · exact sInf_le h
    · exact le_top
  · refine le_sInf fun a ha => ?_
    refine le_of_forall_gt_imp_ge_of_dense fun b hab => ?_
    obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hab
    have hqS : ratVal q ∈ S := hS a ha _ hq1.le
    refine (iInf_le _ q).trans ?_
    rw [if_pos hqS]
    exact hq2.le

omit [SFinite ν] in
open Classical in
/-- `y ↦ ess sup_x F(x, y)` is measurable for measurable `F` (σ-finite `μ`). -/
theorem measurable_essSup_section {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun y => essSup (fun x => F (x, y)) μ := by
  have hrepr : ∀ y, essSup (fun x => F (x, y)) μ =
      ⨅ q : ℚ, (if μ {x | ratVal q < F (x, y)} = 0 then ratVal q else ⊤) := by
    intro y
    rw [essSup_eq_sInf]
    have hup : ∀ a ∈ {a : ℝ≥0∞ | μ {x | a < F (x, y)} = 0}, ∀ b, a ≤ b →
        b ∈ {a : ℝ≥0∞ | μ {x | a < F (x, y)} = 0} := by
      intro a ha b hab
      have hsub : {x | b < F (x, y)} ⊆ {x | a < F (x, y)} := fun x hx => lt_of_le_of_lt hab hx
      exact measure_mono_null hsub ha
    convert sInf_eq_iInf_ratVal hup using 4
  simp_rw [hrepr]
  refine Measurable.iInf fun q => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  have hs : MeasurableSet {z : α × β | ratVal q < F z} := measurableSet_lt measurable_const hF
  exact measurable_measure_prodMk_right hs (measurableSet_singleton 0)

/-- **Minkowski's integral inequality for `p = ∞`**: `ess sup_x ∫ F(x,y) dν ≤ ∫ ess sup_x F(x,y) dν`. -/
theorem essSup_lintegral_le {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    essSup (fun x => ∫⁻ y, F (x, y) ∂ν) μ ≤ ∫⁻ y, essSup (fun x => F (x, y)) μ ∂ν := by
  set M : β → ℝ≥0∞ := fun y => essSup (fun x => F (x, y)) μ with hM
  have hMm : Measurable M := measurable_essSup_section hF
  have h1 : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, F (x, y) ≤ M y :=
    Filter.Eventually.of_forall fun y => ENNReal.ae_le_essSup _
  have hset : MeasurableSet {z : α × β | F (z.1, z.2) ≤ M z.2} :=
    measurableSet_le hF (hMm.comp measurable_snd)
  have h2 : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, F (x, y) ≤ M y :=
    (Measure.ae_ae_comm (p := fun x y => F (x, y) ≤ M y) hset).mpr h1
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [h2] with x hx
  exact lintegral_mono_ae hx

end Top
section Lp
variable [SigmaFinite μ] [SFinite ν]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- [tbnode: ref:28e5d8873ddce67c147d6aef] **Minkowski's integral inequality** for vector-valued
functions, `1 ≤ p < ∞`: for σ-finite `μ`, s-finite `ν` and strongly measurable `f : α × β → E`,
`‖x ↦ ∫ f(x,y) dν‖_{L^p(μ)} ≤ ∫⁻ ‖f(·,y)‖_{L^p(μ)} dν` (the Bochner integral is `0` where
`f(x, ·)` is not integrable). -/
theorem eLpNorm_integral_le_of_ne_top {f : α × β → E} (hf : StronglyMeasurable f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (fun x => ∫ y, f (x, y) ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x => f (x, y)) p μ ∂ν := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hp1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp_top hp
  have hpr : (0 : ℝ) ≤ 1 / p.toReal := by positivity
  have hFm : Measurable fun z : α × β => ‖f z‖ₑ := hf.enorm
  have hmain := lintegral_rpow_lintegral_le (μ := μ) (ν := ν) (F := fun z => ‖f z‖ₑ) hFm hp1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.integral_prod_right'.aestronglyMeasurable]
  calc (∫⁻ x, ‖∫ y, f (x, y) ∂ν‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (∫⁻ x, (∫⁻ y, ‖f (x, y)‖ₑ ∂ν) ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) hpr
        exact ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) (by linarith)
    _ ≤ ∫⁻ y, (∫⁻ x, ‖f (x, y)‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) ∂ν := hmain
    _ = ∫⁻ y, eLpNorm (fun x => f (x, y)) p μ ∂ν := by
        refine lintegral_congr fun y => ?_
        exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
          (hf.comp_measurable (measurable_prodMk_right (y := y))).aestronglyMeasurable).symm

/-- [tbnode: ref:caa7fd408898a51d54c97832] **Minkowski's integral inequality** for vector-valued
functions, `p = ∞`: for σ-finite `μ`, s-finite `ν` and strongly measurable `f : α × β → E`,
`‖x ↦ ∫ f(x,y) dν‖_{L^∞(μ)} ≤ ∫⁻ ‖f(·,y)‖_{L^∞(μ)} dν`. -/
theorem eLpNorm_integral_le_top {f : α × β → E} (hf : StronglyMeasurable f) :
    eLpNorm (fun x => ∫ y, f (x, y) ∂ν) ∞ μ ≤ ∫⁻ y, eLpNorm (fun x => f (x, y)) ∞ μ ∂ν := by
  have hFm : Measurable fun z : α × β => ‖f z‖ₑ := hf.enorm
  have h1 : (fun x => ‖∫ y, f (x, y) ∂ν‖ₑ) ≤ᵐ[μ] fun x => ∫⁻ y, ‖f (x, y)‖ₑ ∂ν :=
    Filter.Eventually.of_forall fun x => enorm_integral_le_lintegral_enorm _
  have h2 : essSup (fun x => ‖∫ y, f (x, y) ∂ν‖ₑ) μ ≤
      essSup (fun x => ∫⁻ y, ‖f (x, y)‖ₑ ∂ν) μ := essSup_mono_ae h1
  have h3 : essSup (fun x => ∫⁻ y, ‖f (x, y)‖ₑ ∂ν) μ ≤
      ∫⁻ y, essSup (fun x => ‖f (x, y)‖ₑ) μ ∂ν :=
    essSup_lintegral_le (F := fun z => ‖f z‖ₑ) hFm
  have hL : eLpNorm (fun x => ∫ y, f (x, y) ∂ν) ∞ μ = essSup (fun x => ‖∫ y, f (x, y) ∂ν‖ₑ) μ :=
    eLpNorm_exponent_top hf.integral_prod_right'.aestronglyMeasurable
  have hR : ∀ y, eLpNorm (fun x => f (x, y)) ∞ μ = essSup (fun x => ‖f (x, y)‖ₑ) μ := fun y =>
    eLpNorm_exponent_top (hf.comp_measurable measurable_prodMk_right).aestronglyMeasurable
  have hR' : ∫⁻ y, eLpNorm (fun x => f (x, y)) ∞ μ ∂ν = ∫⁻ y, essSup (fun x => ‖f (x, y)‖ₑ) μ ∂ν :=
    lintegral_congr fun y => hR y
  rw [hL, hR']
  exact h2.trans h3

/-- **Minkowski's integral inequality**, all `1 ≤ p ≤ ∞`:
`‖x ↦ ∫ f(x,y) dν‖_{L^p(μ)} ≤ ∫⁻ ‖f(·,y)‖_{L^p(μ)} dν`. -/
theorem eLpNorm_integral_le {f : α × β → E} (hf : StronglyMeasurable f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (fun x => ∫ y, f (x, y) ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x => f (x, y)) p μ ∂ν := by
  by_cases hp_top : p = ∞
  · subst hp_top; exact eLpNorm_integral_le_top hf
  · exact eLpNorm_integral_le_of_ne_top hf hp hp_top

end Lp
section Consequences
variable [SigmaFinite μ] [SFinite ν]
variable {E : Type*} [NormedAddCommGroup E]
omit [SigmaFinite μ] in
/-- Sections of `μ.prod ν`-a.e. equal functions agree `ν`-a.e. in `y`, for `μ`-a.e. `x`. -/
theorem ae_ae_eq_section_left {γ : Type*} {f g : α × β → γ} (h : f =ᵐ[μ.prod ν] g) :
    ∀ᵐ x ∂μ, (fun y => f (x, y)) =ᵐ[ν] fun y => g (x, y) :=
  Measure.ae_ae_eq_curry_of_prod h

/-- Sections of `μ.prod ν`-a.e. equal functions agree `μ`-a.e. in `x`, for `ν`-a.e. `y`. -/
theorem ae_ae_eq_section_right {γ : Type*} {f g : α × β → γ} (h : f =ᵐ[μ.prod ν] g) :
    ∀ᵐ y ∂ν, (fun x => f (x, y)) =ᵐ[μ] fun x => g (x, y) := by
  have h' : (fun z : β × α => f z.swap) =ᵐ[ν.prod μ] fun z => g z.swap :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_eq_curry_of_prod h'

/-- The right side of Minkowski's inequality only depends on the `μ.prod ν`-a.e. class of `f`. -/
theorem lintegral_eLpNorm_section_congr_ae {f g : α × β → E} (hfg : f =ᵐ[μ.prod ν] g)
    (p : ℝ≥0∞) :
    ∫⁻ y, eLpNorm (fun x => f (x, y)) p μ ∂ν = ∫⁻ y, eLpNorm (fun x => g (x, y)) p μ ∂ν := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ae_eq_section_right hfg] with y hy
  exact eLpNorm_congr_ae hy

/-- [tbnode: ref:6e53d3bb24db45d8ef84e948]
**Minkowski's integral inequality** for `f` merely a.e.-strongly measurable with respect to
the product measure (e.g. a Lebesgue measurable function on `Ω₁ × Ω₂`), all `1 ≤ p ≤ ∞`:
`‖x ↦ ∫ f(x,y) dν‖_{L^p(μ)} ≤ ∫⁻ ‖f(·,y)‖_{L^p(μ)} dν`. -/
theorem eLpNorm_integral_le_of_aestronglyMeasurable [NormedSpace ℝ E] {f : α × β → E}
    (hf : AEStronglyMeasurable f (μ.prod ν)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => ∫ y, f (x, y) ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x => f (x, y)) p μ ∂ν := by
  obtain ⟨g, hg, hfg⟩ := hf
  have hL : eLpNorm (fun x => ∫ y, f (x, y) ∂ν) p μ =
      eLpNorm (fun x => ∫ y, g (x, y) ∂ν) p μ := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_ae_eq_section_left hfg] with x hx
    exact integral_congr_ae hx
  rw [hL, lintegral_eLpNorm_section_congr_ae hfg p]
  exact eLpNorm_integral_le hg hp

end Consequences
end MinkowskiIntegral

end Library

/-! ### Approximate identities in Lᵖ and continuity of translations

Ported from `PDE/MeasureTheory/ApproximateIdentityLp.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory ENNReal Filter Topology Metric Set Function
open scoped Convolution
namespace ApproximateIdentity
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] {μ : Measure G} [μ.IsAddHaarMeasure]

/-- A **mollification kernel of radius `r`**: continuous, nonnegative, of integral one, supported
in `closedBall 0 r`. (Examples: `η_ε = dilate η ε` with `r = ε`; a normalised `ContDiffBump`.) -/
structure IsKernel (μ : Measure G) (K : G → ℝ) (r : ℝ) : Prop where
  /-- `K` is continuous. -/
  continuous : Continuous K
  /-- For every `y`, `K y` is nonnegative. -/
  nonneg : ∀ y, 0 ≤ K y
  /-- `∫ y, K y ∂μ` equals one. -/
  integral_eq_one : ∫ y, K y ∂μ = 1
  /-- The support of `K` is contained in `closedBall 0 r`. -/
  support_subset : support K ⊆ closedBall 0 r

namespace IsKernel
variable {K : G → ℝ} {r : ℝ}
omit [NormedSpace ℝ G] [BorelSpace G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
/-- If `IsKernel μ K r`, then the topological support of `K` is contained in `closedBall 0 r`. -/
theorem tsupport_subset (hK : IsKernel μ K r) : tsupport K ⊆ closedBall 0 r :=
  closure_minimal hK.support_subset isClosed_closedBall

omit [BorelSpace G] [μ.IsAddHaarMeasure] in
/-- If `IsKernel μ K r`, then `K` has compact support. -/
theorem hasCompactSupport (hK : IsKernel μ K r) : HasCompactSupport K :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hK.tsupport_subset

/-- If `IsKernel μ K r`, then `K` is integrable with respect to `μ`. -/
theorem integrable (hK : IsKernel μ K r) : Integrable K μ :=
  hK.continuous.integrable_of_hasCompactSupport hK.hasCompactSupport

end IsKernel

end ApproximateIdentity

end Library

/-! ### Convolution with a smooth factor

Ported from `PDE/CalculusMeasureTheory/ConvolutionSmoothFactor.lean` (reference snapshot).
Integral-form regularity and derivative of `x ↦ ∫ u(y) ψ(x − y) dμ(y)` for `ψ ∈ Cⁿ_c`:
`contDiff_integral_mul_sub`, `hasFDerivAt_integral_mul_sub`. -/

namespace Library
open RefRoot

open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff Convolution Laplacian
namespace ConvolutionSmoothFactor
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
example : (volume : Measure (EuclideanSpace ℝ (Fin 2))).IsNegInvariant := inferInstance
example : (volume : Measure (EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure := inferInstance
example : (μ : Measure V).IsNegInvariant := inferInstance
/-- Commutativity of the scalar convolution. -/
theorem convolution_comm (f g : V → ℝ) : f ⋆[lsmul ℝ ℝ, μ] g = g ⋆[lsmul ℝ ℝ, μ] f := by
  have h : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by
    ext
    simp
  conv_lhs => rw [← convolution_flip, h]

end ConvolutionSmoothFactor

end Library

namespace Library

section
open MeasureTheory
open scoped Convolution ContDiff

namespace ConvolutionSmoothFactor

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} {u ψ : G → ℝ}

end ConvolutionSmoothFactor

end

end Library

namespace Library

section
open MeasureTheory
open scoped Convolution ContDiff Laplacian RealInnerProductSpace

namespace ConvolutionSmoothFactor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

end ConvolutionSmoothFactor

end

end Library

/-! ### Marcinkiewicz interpolation between weak (1,1) and strong (2,2)

Ported from `PDE/HarmonicAnalysis/MarcinkiewiczWeak11Strong22.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace MarcinkiewiczWeak11
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
/-- Hypotheses on an operator `T` defined on integrable functions: a.e.-strong measurability of
`T f`, a.e. additivity, the weak type `(1,1)` bound `μ{|Tf| > λ} ≤ (C₁/λ) ‖f‖₁` and the strong type
`(2,2)` bound `∫ |Tf|² ≤ C₂ ∫ |f|²` (both sides possibly `∞`). -/
structure Hyp (T : (α → ℂ) → (α → ℂ)) (μ : Measure α) (C₁ C₂ : ℝ) : Prop where
  /-- For every `f : α → ℂ`, if `f` is integrable with respect to `μ`, then `T f` is almost
  everywhere strongly measurable with respect to `μ`. -/
  aestronglyMeasurable : ∀ f : α → ℂ, Integrable f μ → AEStronglyMeasurable (T f) μ
  /-- On integrable functions, `T` preserves addition almost everywhere with respect to `μ`. -/
  add : ∀ f g : α → ℂ, Integrable f μ → Integrable g μ → T (f + g) =ᵐ[μ] T f + T g
  /-- For every `f : α → ℂ`, if `f` is integrable with respect to `μ`, then for every `l : ℝ`, if
  `l` is positive, then `μ {x | ENNReal.ofReal l < ‖T f x‖ₑ}` is bounded above by `ENNReal.ofReal
  (C₁ / l) * ∫⁻ x, ‖f x‖ₑ ∂μ`. -/
  weak : ∀ f : α → ℂ, Integrable f μ → ∀ l : ℝ, 0 < l →
    μ {x | ENNReal.ofReal l < ‖T f x‖ₑ} ≤ ENNReal.ofReal (C₁ / l) * ∫⁻ x, ‖f x‖ₑ ∂μ
  /-- For every `f : α → ℂ`, if `f` is integrable with respect to `μ`, then `∫⁻ x, ‖T f x‖ₑ ^ 2
  ∂μ` is bounded above by `ENNReal.ofReal C₂ * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ`. -/
  strong : ∀ f : α → ℂ, Integrable f μ →
    ∫⁻ x, ‖T f x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal C₂ * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ

/-- The hypotheses with constants `C₁, C₂` imply those with constants `|C₁|, |C₂|`. -/
theorem Hyp.abs {T : (α → ℂ) → (α → ℂ)} {C₁ C₂ : ℝ} (hT : Hyp T μ C₁ C₂) : Hyp T μ |C₁| |C₂| where
  aestronglyMeasurable := hT.aestronglyMeasurable
  add := hT.add
  weak := fun f hf l hl =>
    (hT.weak f hf l hl).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_abs_self C₁) hl.le)) le_rfl)
  strong := fun f hf =>
    (hT.strong f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self C₂)) le_rfl)

section Splitting
variable {T : (α → ℂ) → (α → ℂ)} {C₁ C₂ : ℝ} {f : α → ℂ}
/-- If `a ≤ b + c` and `λ < a` then `λ/2 < b` or `λ/2 < c` (in `ℝ≥0∞`). -/
theorem lt_half_or_lt_half {a b c : ℝ≥0∞} {l : ℝ} (hl : 0 < l) (hab : a ≤ b + c)
    (h : ENNReal.ofReal l < a) : ENNReal.ofReal (l / 2) < b ∨ ENNReal.ofReal (l / 2) < c := by
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  have : b + c ≤ ENNReal.ofReal l := by
    calc b + c ≤ ENNReal.ofReal (l / 2) + ENNReal.ofReal (l / 2) := add_le_add hcon.1 hcon.2
      _ = ENNReal.ofReal l := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  exact absurd (h.trans_le hab) (not_lt.mpr this)

/-- **The splitting estimate**: for `λ > 0`,
`μ{|Tf| > λ} ≤ 2C₁ λ⁻¹ ∫_{|f|>λ} |f| + 4C₂ λ⁻² ∫_{|f|≤λ} |f|²` (constants `C₁, C₂ ≥ 0`). -/
theorem meas_lt_le (hT : Hyp T μ C₁ C₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hf : Integrable f μ)
    {l : ℝ} (hl : 0 < l) :
    μ {x | ENNReal.ofReal l < ‖T f x‖ₑ} ≤
      ENNReal.ofReal (2 * C₁) * ENNReal.ofReal (l ^ (-1 : ℝ)) *
          ∫⁻ x, {x | l < ‖f x‖}.indicator (fun x => ‖f x‖ₑ) x ∂μ +
        ENNReal.ofReal (4 * C₂) * ENNReal.ofReal (l ^ (-2 : ℝ)) *
          ∫⁻ x, {x | ‖f x‖ ≤ l}.indicator (fun x => ‖f x‖ₑ ^ 2) x ∂μ := by
  have hl2 : 0 < l / 2 := by positivity
  set S : Set α := {x | l < ‖f x‖} with hS
  have hSc : Sᶜ = {x | ‖f x‖ ≤ l} := by ext x; simp [hS]
  have hSm : NullMeasurableSet S μ :=
    nullMeasurableSet_lt aemeasurable_const hf.aestronglyMeasurable.norm.aemeasurable
  set f₁ : α → ℂ := S.indicator f with hf₁
  set f₂ : α → ℂ := Sᶜ.indicator f with hf₂
  have hf₁i : Integrable f₁ μ := hf.indicator₀ hSm
  have hf₂i : Integrable f₂ μ := hf.indicator₀ hSm.compl
  have hsum : f = f₁ + f₂ := by
    funext x; simp only [hf₁, hf₂, Pi.add_apply, indicator_self_add_compl_apply]
  -- `{|Tf| > λ} ⊆ {|Tf₁| > λ/2} ∪ {|Tf₂| > λ/2}` a.e.
  have hsub : μ {x | ENNReal.ofReal l < ‖T f x‖ₑ} ≤
      μ {x | ENNReal.ofReal (l / 2) < ‖T f₁ x‖ₑ} + μ {x | ENNReal.ofReal (l / 2) < ‖T f₂ x‖ₑ} := by
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    have hadd := hT.add f₁ f₂ hf₁i hf₂i
    rw [← hsum] at hadd
    filter_upwards [hadd] with x hx hlx
    have hle : ‖T f x‖ₑ ≤ ‖T f₁ x‖ₑ + ‖T f₂ x‖ₑ := by
      rw [hx]; exact enorm_add_le _ _
    exact lt_half_or_lt_half hl hle hlx
  -- the weak bound for `f₁`
  have h₁ : μ {x | ENNReal.ofReal (l / 2) < ‖T f₁ x‖ₑ} ≤
      ENNReal.ofReal (2 * C₁) * ENNReal.ofReal (l ^ (-1 : ℝ)) *
        ∫⁻ x, S.indicator (fun x => ‖f x‖ₑ) x ∂μ := by
    refine (hT.weak f₁ hf₁i (l / 2) hl2).trans (le_of_eq ?_)
    have e1 : ∫⁻ x, ‖f₁ x‖ₑ ∂μ = ∫⁻ x, S.indicator (fun x => ‖f x‖ₑ) x ∂μ := by
      refine lintegral_congr fun x => ?_
      simp only [hf₁, enorm_indicator_eq_indicator_enorm]
    have e2 : ENNReal.ofReal (C₁ / (l / 2)) =
        ENNReal.ofReal (2 * C₁) * ENNReal.ofReal (l ^ (-1 : ℝ)) := by
      rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg_one]
      congr 1; field_simp
    rw [e1, e2]
  -- Chebyshev and the strong bound for `f₂`
  have h₂ : μ {x | ENNReal.ofReal (l / 2) < ‖T f₂ x‖ₑ} ≤
      ENNReal.ofReal (4 * C₂) * ENNReal.ofReal (l ^ (-2 : ℝ)) *
        ∫⁻ x, Sᶜ.indicator (fun x => ‖f x‖ₑ ^ 2) x ∂μ := by
    have hTf₂ : AEMeasurable (fun x => ‖T f₂ x‖ₑ ^ 2) μ :=
      (hT.aestronglyMeasurable f₂ hf₂i).enorm.pow_const _
    have hε0 : ENNReal.ofReal (l / 2) ^ 2 ≠ 0 :=
      pow_ne_zero _ (ENNReal.ofReal_pos.2 hl2).ne'
    have hεt : ENNReal.ofReal (l / 2) ^ 2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hcheb := meas_ge_le_lintegral_div hTf₂ hε0 hεt
    have hmono : μ {x | ENNReal.ofReal (l / 2) < ‖T f₂ x‖ₑ} ≤
        μ {x | ENNReal.ofReal (l / 2) ^ 2 ≤ ‖T f₂ x‖ₑ ^ 2} := by
      refine measure_mono fun x hx => ?_
      simp only [mem_setOf_eq] at hx ⊢
      exact pow_le_pow_left' hx.le 2
    have e1 : ∫⁻ x, ‖f₂ x‖ₑ ^ 2 ∂μ = ∫⁻ x, Sᶜ.indicator (fun x => ‖f x‖ₑ ^ 2) x ∂μ := by
      refine lintegral_congr fun x => ?_
      simp only [hf₂, enorm_indicator_eq_indicator_enorm]
      by_cases hx : x ∈ Sᶜ
      · simp [hx]
      · simp [hx]
    have e2 : (ENNReal.ofReal (l / 2) ^ 2)⁻¹ * ENNReal.ofReal C₂ =
        ENNReal.ofReal (4 * C₂) * ENNReal.ofReal (l ^ (-2 : ℝ)) := by
      rw [← ENNReal.ofReal_pow hl2.le, ← ENNReal.ofReal_inv_of_pos (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hl.le, Real.rpow_natCast]
      field_simp
      ring
    calc μ {x | ENNReal.ofReal (l / 2) < ‖T f₂ x‖ₑ}
        ≤ μ {x | ENNReal.ofReal (l / 2) ^ 2 ≤ ‖T f₂ x‖ₑ ^ 2} := hmono
      _ ≤ (∫⁻ x, ‖T f₂ x‖ₑ ^ 2 ∂μ) / ENNReal.ofReal (l / 2) ^ 2 := hcheb
      _ ≤ (ENNReal.ofReal C₂ * ∫⁻ x, ‖f₂ x‖ₑ ^ 2 ∂μ) / ENNReal.ofReal (l / 2) ^ 2 :=
          ENNReal.div_le_div_right (hT.strong f₂ hf₂i) _
      _ = ENNReal.ofReal (4 * C₂) * ENNReal.ofReal (l ^ (-2 : ℝ)) *
            ∫⁻ x, Sᶜ.indicator (fun x => ‖f x‖ₑ ^ 2) x ∂μ := by
          rw [ENNReal.div_eq_inv_mul, ← mul_assoc, e2, e1]
  rw [← hSc]
  exact hsub.trans (add_le_add h₁ h₂)

end Splitting
section Inner
variable {p : ℝ}
/-- `∫₀^u t^{p−2} dt = u^{p−1}/(p−1)` in `ℝ≥0∞` form (`p > 1`, `u > 0`). -/
theorem lintegral_Ioo_rpow (hp : 1 < p) {u : ℝ} (hu : 0 < u) :
    ∫⁻ t in Ioo (0 : ℝ) u, ENNReal.ofReal (t ^ (p - 2)) =
      ENNReal.ofReal (u ^ (p - 1) / (p - 1)) := by
  have hp2 : -1 < p - 2 := by linarith
  have hint : IntegrableOn (fun t : ℝ => t ^ (p - 2)) (Ioo 0 u) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.le).1
      (intervalIntegral.intervalIntegrable_rpow' hp2)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => Real.rpow_nonneg ht.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le,
    integral_rpow (Or.inl hp2), Real.zero_rpow (by linarith), sub_zero,
    show p - 2 + 1 = p - 1 by ring]

/-- `∫_u^∞ t^{p−3} dt = u^{p−2}/(2−p)` in `ℝ≥0∞` form (`p < 2`, `u > 0`). -/
theorem lintegral_Ioi_rpow (hp : p < 2) {u : ℝ} (hu : 0 < u) :
    ∫⁻ t in Ioi u, ENNReal.ofReal (t ^ (p - 3)) = ENNReal.ofReal (u ^ (p - 2) / (2 - p)) := by
  have hp3 : p - 3 < -1 := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hp3 hu)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        Real.rpow_nonneg (hu.trans ht).le _),
    integral_Ioi_rpow_of_lt hp3 hu, show p - 3 + 1 = p - 2 by ring]
  congr 1
  have : 2 - p ≠ 0 := by linarith
  have : p - 2 ≠ 0 := by linarith
  field_simp
  ring

/-- The inner integral of the first (weak-type) term:
`∫₀^∞ 𝟙_{t < u} u t^{p−2} dt = u^p/(p−1)` for `u ≥ 0`. -/
theorem lintegral_Ioi_lt_rpow (hp : 1 < p) {u : ℝ} (hu : 0 ≤ u) :
    ∫⁻ t in Ioi (0 : ℝ), (if t < u then ENNReal.ofReal u else 0) * ENNReal.ofReal (t ^ (p - 2)) =
      ENNReal.ofReal (1 / (p - 1)) * ENNReal.ofReal u ^ p := by
  have hp0 : 0 < p := by linarith
  rcases hu.eq_or_lt with rfl | hu
  · rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp0, mul_zero]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [if_neg (not_lt.2 (le_of_lt ht)), zero_mul]
  have e : ∀ t ∈ Ioi (0 : ℝ),
      (if t < u then ENNReal.ofReal u else 0) * ENNReal.ofReal (t ^ (p - 2)) =
        ENNReal.ofReal u * (Iio u).indicator (fun t => ENNReal.ofReal (t ^ (p - 2))) t := by
    intro t _
    by_cases h : t < u
    · rw [if_pos h, indicator_of_mem (mem_Iio.2 h)]
    · rw [if_neg h, indicator_of_notMem (fun h' => h (mem_Iio.1 h')), zero_mul, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi, lintegral_Ioo_rpow hp hu, ENNReal.ofReal_rpow_of_pos hu,
    ← ENNReal.ofReal_mul hu.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show p = 1 + (p - 1) by ring, Real.rpow_add hu, Real.rpow_one,
    show 1 + (p - 1) - 1 = p - 1 by ring]
  ring

/-- The inner integral of the second (strong-type) term:
`∫₀^∞ 𝟙_{u ≤ t} u² t^{p−3} dt = u^p/(2−p)` for `u ≥ 0`, `1 < p < 2`. -/
theorem lintegral_Ioi_le_rpow (hp1 : 1 < p) (hp2 : p < 2) {u : ℝ} (hu : 0 ≤ u) :
    ∫⁻ t in Ioi (0 : ℝ),
        (if u ≤ t then ENNReal.ofReal u ^ 2 else 0) * ENNReal.ofReal (t ^ (p - 3)) =
      ENNReal.ofReal (1 / (2 - p)) * ENNReal.ofReal u ^ p := by
  have hp0 : 0 < p := by linarith
  rcases hu.eq_or_lt with rfl | hu
  · simp [ENNReal.zero_rpow_of_pos hp0]
  have e : ∀ t ∈ Ioi (0 : ℝ),
      (if u ≤ t then ENNReal.ofReal u ^ 2 else 0) * ENNReal.ofReal (t ^ (p - 3)) =
        ENNReal.ofReal u ^ 2 * (Ici u).indicator (fun t => ENNReal.ofReal (t ^ (p - 3))) t := by
    intro t _
    by_cases h : u ≤ t
    · rw [if_pos h, indicator_of_mem (mem_Ici.2 h)]
    · rw [if_neg h, indicator_of_notMem (fun h' => h (mem_Ici.1 h')), zero_mul, mul_zero]
  have hIci : Ici u ∩ Ioi (0 : ℝ) = Ici u := inter_eq_left.2 fun t ht => hu.trans_le ht
  rw [setLIntegral_congr_fun measurableSet_Ioi e,
    lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hIci,
    ← restrict_Ioi_eq_restrict_Ici, lintegral_Ioi_rpow hp2 hu, ← ENNReal.ofReal_pow hu.le,
    ENNReal.ofReal_rpow_of_pos hu, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show p = 2 + (p - 2) by ring, Real.rpow_add hu, show 2 + (p - 2) - 2 = p - 2 by ring,
    Real.rpow_two]
  ring

end Inner
section Main
variable {T : (α → ℂ) → (α → ℂ)} {C₁ C₂ : ℝ} {f : α → ℂ} {p : ℝ}
/-- **Marcinkiewicz interpolation, explicit constant** (`C₁, C₂ ≥ 0`): for `1 < p < 2` and
integrable `f`, `∫ |Tf|^p ≤ p (2C₁/(p−1) + 4C₂/(2−p)) ∫ |f|^p`. -/
theorem lintegral_rpow_le [SFinite μ] (hT : Hyp T μ C₁ C₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hp1 : 1 < p) (hp2 : p < 2) (hf : Integrable f μ) :
    ∫⁻ x, ‖T f x‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (p * (2 * C₁ / (p - 1) + 4 * C₂ / (2 - p))) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hp1' : 0 < p - 1 := by linarith
  have hp2' : 0 < 2 - p := by linarith
  have hTf : AEStronglyMeasurable (T f) μ := hT.aestronglyMeasurable f hf
  -- the layer-cake formula
  have hlc : ∫⁻ x, ‖T f x‖ₑ ^ p ∂μ =
      ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), μ {x | t < ‖T f x‖} * ENNReal.ofReal (t ^ (p - 1)) := by
    rw [← lintegral_rpow_eq_lintegral_meas_lt_mul μ (f := fun x => ‖T f x‖)
      (Filter.Eventually.of_forall fun x => norm_nonneg _) hTf.norm.aemeasurable hp0]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  -- the integrand `F t x` of the double integral
  set F : ℝ → α → ℝ≥0∞ := fun t x =>
    ENNReal.ofReal (2 * C₁) *
        ({x | t < ‖f x‖}.indicator (fun x => ‖f x‖ₑ) x * ENNReal.ofReal (t ^ (p - 2))) +
      ENNReal.ofReal (4 * C₂) *
        ({x | ‖f x‖ ≤ t}.indicator (fun x => ‖f x‖ₑ ^ 2) x * ENNReal.ofReal (t ^ (p - 3))) with hF
  -- Step 1: the splitting bound, in integrated form
  have hbound : ∀ t ∈ Ioi (0 : ℝ),
      μ {x | t < ‖T f x‖} * ENNReal.ofReal (t ^ (p - 1)) ≤ ∫⁻ x, F t x ∂μ := by
    intro t ht
    have ht : 0 < t := ht
    have hset : {x | t < ‖T f x‖} = {x | ENNReal.ofReal t < ‖T f x‖ₑ} := by
      ext x
      simp only [mem_setOf_eq, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
    have e1 : ENNReal.ofReal (t ^ (-1 : ℝ)) * ENNReal.ofReal (t ^ (p - 1)) =
        ENNReal.ofReal (t ^ (p - 2)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht]
      congr 2; ring
    have e2 : ENNReal.ofReal (t ^ (-2 : ℝ)) * ENNReal.ofReal (t ^ (p - 1)) =
        ENNReal.ofReal (t ^ (p - 3)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht]
      congr 2; ring
    rw [hset]
    calc μ {x | ENNReal.ofReal t < ‖T f x‖ₑ} * ENNReal.ofReal (t ^ (p - 1))
        ≤ (ENNReal.ofReal (2 * C₁) * ENNReal.ofReal (t ^ (-1 : ℝ)) *
              ∫⁻ x, {x | t < ‖f x‖}.indicator (fun x => ‖f x‖ₑ) x ∂μ +
            ENNReal.ofReal (4 * C₂) * ENNReal.ofReal (t ^ (-2 : ℝ)) *
              ∫⁻ x, {x | ‖f x‖ ≤ t}.indicator (fun x => ‖f x‖ₑ ^ 2) x ∂μ) *
            ENNReal.ofReal (t ^ (p - 1)) := mul_le_mul' (meas_lt_le hT hC₁ hC₂ hf ht) le_rfl
      _ = ENNReal.ofReal (2 * C₁) *
            ∫⁻ x, {x | t < ‖f x‖}.indicator (fun x => ‖f x‖ₑ) x * ENNReal.ofReal (t ^ (p - 2)) ∂μ +
          ENNReal.ofReal (4 * C₂) *
            ∫⁻ x, {x | ‖f x‖ ≤ t}.indicator (fun x => ‖f x‖ₑ ^ 2) x *
              ENNReal.ofReal (t ^ (p - 3)) ∂μ := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← e1, ← e2]
          ring
      _ ≤ ∫⁻ x, F t x ∂μ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact le_lintegral_add _ _
  -- Step 2: measurability of the integrand on the product space, and Tonelli
  have hFmeas : AEMeasurable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
    have h1 : AEMeasurable (fun z : ℝ × α => ‖f z.2‖) ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
      hf.aestronglyMeasurable.norm.aemeasurable.comp_snd
    have h1e : AEMeasurable (fun z : ℝ × α => ‖f z.2‖ₑ) ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
      hf.aestronglyMeasurable.enorm.comp_snd
    have hS₁ : NullMeasurableSet {z : ℝ × α | z.1 < ‖f z.2‖}
        ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
      nullMeasurableSet_lt measurable_fst.aemeasurable h1
    have hS₂ : NullMeasurableSet {z : ℝ × α | ‖f z.2‖ ≤ z.1}
        ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
      nullMeasurableSet_le h1 measurable_fst.aemeasurable
    have h3 : Measurable (fun z : ℝ × α => ENNReal.ofReal (z.1 ^ (p - 2))) :=
      (measurable_fst.pow_const _).ennreal_ofReal
    have h4 : Measurable (fun z : ℝ × α => ENNReal.ofReal (z.1 ^ (p - 3))) :=
      (measurable_fst.pow_const _).ennreal_ofReal
    have : Function.uncurry F = fun z : ℝ × α =>
        ENNReal.ofReal (2 * C₁) *
            ({z : ℝ × α | z.1 < ‖f z.2‖}.indicator (fun z => ‖f z.2‖ₑ) z *
              ENNReal.ofReal (z.1 ^ (p - 2))) +
          ENNReal.ofReal (4 * C₂) *
            ({z : ℝ × α | ‖f z.2‖ ≤ z.1}.indicator (fun z => ‖f z.2‖ₑ ^ 2) z *
              ENNReal.ofReal (z.1 ^ (p - 3))) := by
      funext ⟨t, x⟩
      simp only [Function.uncurry_apply_pair, hF, indicator_apply, mem_setOf_eq]
    rw [this]
    exact (((h1e.indicator₀ hS₁).mul h3.aemeasurable).const_mul _).add
      ((((h1e.pow_const 2).indicator₀ hS₂).mul h4.aemeasurable).const_mul _)
  have hswap : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F t x ∂μ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F t x) ∂μ :=
    lintegral_lintegral_swap hFmeas
  -- Step 3: the inner integral
  set K : ℝ≥0∞ := ENNReal.ofReal (2 * C₁) * ENNReal.ofReal (1 / (p - 1)) +
    ENNReal.ofReal (4 * C₂) * ENNReal.ofReal (1 / (2 - p)) with hK
  have hKt : K ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have hinner : ∀ x, ∫⁻ t in Ioi (0 : ℝ), F t x = K * ‖f x‖ₑ ^ p := by
    intro x
    simp only [hF, indicator_apply, mem_setOf_eq]
    rw [← ofReal_norm (f x)]
    have hm : Measurable fun t : ℝ => ENNReal.ofReal (2 * C₁) *
        ((if t < ‖f x‖ then ENNReal.ofReal ‖f x‖ else 0) * ENNReal.ofReal (t ^ (p - 2))) :=
      ((Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        measurable_const).mul (measurable_id.pow_const _).ennreal_ofReal).const_mul _
    rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_lt_rpow hp1 (norm_nonneg _),
      lintegral_Ioi_le_rpow hp1 hp2 (norm_nonneg _), hK]
    ring
  -- Step 4: the constant
  have eK : ENNReal.ofReal (p * (2 * C₁ / (p - 1) + 4 * C₂ / (2 - p))) = ENNReal.ofReal p * K := by
    rw [hK, ENNReal.ofReal_mul hp0.le, ENNReal.ofReal_add (by positivity) (by positivity),
      div_eq_mul_one_div (2 * C₁), div_eq_mul_one_div (4 * C₂),
      ENNReal.ofReal_mul (p := 2 * C₁) (by positivity),
      ENNReal.ofReal_mul (p := 4 * C₂) (by positivity)]
  calc ∫⁻ x, ‖T f x‖ₑ ^ p ∂μ
      = ENNReal.ofReal p *
          ∫⁻ t in Ioi (0 : ℝ), μ {x | t < ‖T f x‖} * ENNReal.ofReal (t ^ (p - 1)) := hlc
    _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F t x ∂μ := by
        gcongr ENNReal.ofReal p * ?_
        exact setLIntegral_mono' measurableSet_Ioi hbound
    _ = ENNReal.ofReal p * ∫⁻ x, K * ‖f x‖ₑ ^ p ∂μ := by
        rw [hswap]; congr 1; exact lintegral_congr hinner
    _ = ENNReal.ofReal (p * (2 * C₁ / (p - 1) + 4 * C₂ / (2 - p))) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
        rw [lintegral_const_mul' _ _ hKt, eK, mul_assoc]

end Main
/-- **Marcinkiewicz interpolation**: for `1 < p < 2` there is `C = C(p, C₁, C₂)` with
`∫ |Tf|^p ≤ C ∫ |f|^p` for every integrable `f` (both sides possibly `∞`). -/
theorem exists_lintegral_rpow_le [SFinite μ] (C₁ C₂ : ℝ) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : (α → ℂ) → (α → ℂ), Hyp T μ C₁ C₂ → ∀ f : α → ℂ, Integrable f μ →
      ∫⁻ x, ‖T f x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hp1' : 0 < p - 1 := by linarith
  have hp2' : 0 < 2 - p := by linarith
  refine ⟨p * (2 * |C₁| / (p - 1) + 4 * |C₂| / (2 - p)), ?_, fun T hT f hf =>
    lintegral_rpow_le hT.abs (abs_nonneg _) (abs_nonneg _) hp1 hp2 hf⟩
  exact mul_nonneg (by linarith) (add_nonneg (div_nonneg (by positivity) hp1'.le)
    (div_nonneg (by positivity) hp2'.le))

end MarcinkiewiczWeak11
end

end Library

/-! ### The Cauchy–Schwarz inequality for real integrals -/

section

open MeasureTheory

namespace Library

/-- [tbnode: ref:047f69946e9464d86ea36bd4] **Cauchy–Schwarz inequality for integrals**: on any
measure space `(X, μ)`, if `f²` and `g²` are integrable real functions, then
`(∫ f g dμ)² ≤ (∫ f² dμ)(∫ g² dμ)` (no integrability of `f g` is assumed; Mathlib states
Cauchy–Schwarz for the inner product of `Lp ℝ 2 μ` and Hölder for nonnegative functions).
Set-integral callers take `μ := volume.restrict Ω`.
Source: `FrequencyND.sq_integral_mul_le` (`PDE/Basics/Laplace/AlmgrenFrequencyND.lean`). -/
theorem sq_integral_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  by_cases hfg : Integrable (fun x => f x * g x) μ
  swap
  · rw [integral_undef hfg]
    have h1 : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have h2 : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    simpa using mul_nonneg h1 h2
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, f x * g x ∂μ
  set C := ∫ x, g x ^ 2 ∂μ
  have h : ∀ t : ℝ, 0 ≤ A * (t * t) + (-2 * B) * t + C := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have heq : (fun x => (t * f x - g x) ^ 2)
        = fun x => (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2 :=
      funext fun x => by ring
    have hi1 : Integrable (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) μ :=
      (hf.const_mul _).sub (hfg.const_mul _)
    have e1 : ∫ x, ((t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2) ∂μ
        = (∫ x, (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) ∂μ) + ∫ x, g x ^ 2 ∂μ :=
      integral_add hi1 hg
    have e2 : ∫ x, (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) ∂μ
        = (∫ x, t ^ 2 * f x ^ 2 ∂μ) - ∫ x, 2 * t * (f x * g x) ∂μ :=
      integral_sub (hf.const_mul _) (hfg.const_mul _)
    have e3 : ∫ x, t ^ 2 * f x ^ 2 ∂μ = t ^ 2 * A := integral_const_mul _ _
    have e4 : ∫ x, 2 * t * (f x * g x) ∂μ = 2 * t * B := integral_const_mul _ _
    rw [heq, e1, e2, e3, e4] at hnn
    nlinarith
  have hd := discrim_le_zero h
  rw [discrim] at hd
  nlinarith

section
open MeasureTheory

end

end Library

end

/-! ### Hölder inequalities with real exponents, `L^∞` bounds, `L²`-continuity of `∫ f²` -/

namespace Library

open MeasureTheory Filter Topology
open scoped ENNReal Convolution

section Holder

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

end Holder

end Library

/-! ### Young's convolution inequality; translation invariance of `Lᵖ` norms -/

namespace Library

open MeasureTheory Filter Topology
open scoped ENNReal Convolution

section YoungApparatus

namespace YoungConvolution

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] (μ : Measure G) [μ.IsAddHaarMeasure]


omit [NormedSpace ℝ G] [BorelSpace G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
/-- `‖(k ⋆ f)(x)‖ₑ ≤ ∫⁻ ‖k(t)‖ₑ ‖f(x − t)‖ₑ dt` for real `k, f` (Mathlib's `convolution` with
`lsmul`).
Reference: `PDE/Background/MeasureTheory/YoungConvolutionInequality.lean`. -/
theorem enorm_convolution_le (k f : G → ℝ) (x : G) :
    ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x‖ₑ ≤ ∫⁻ t, ‖k t‖ₑ * ‖f (x - t)‖ₑ ∂μ := by
  rw [convolution_def]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  refine lintegral_congr fun t => ?_
  simp [enorm_mul]

/-! ### Young's inequality, finite exponents -/

section Finite

variable {K F : G → ℝ≥0∞}

/-- The pointwise three-exponent Hölder bound behind Young's inequality: for `1 ≤ p, r`, `0 < q`
with `1/p + 1/r = 1 + 1/q` and `ℝ≥0∞`-valued `K, F`,
`∫⁻ K(t) F(x − t) ≤ (∫⁻ K(t)^r F(x − t)^p)^{1/q} (∫⁻ K^r)^{1/r − 1/q} (∫⁻ F^p)^{1/p − 1/q}`.
Reference: `PDE/Background/MeasureTheory/YoungConvolutionInequality.lean`. -/
theorem lintegral_mul_le_rpow (hK : AEMeasurable K μ) (hF : AEMeasurable F μ) {p r q : ℝ}
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q) (hpqr : 1 / p + 1 / r = 1 + 1 / q) (x : G) :
    ∫⁻ t, K t * F (x - t) ∂μ ≤
      (∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ) ^ (1 / q) * (∫⁻ t, K t ^ r ∂μ) ^ (1 / r - 1 / q) *
        (∫⁻ t, F t ^ p ∂μ) ^ (1 / p - 1 / q) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hp1 : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
  have hr1 : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr
  have hw1 : 0 ≤ 1 / q := by positivity
  have hw2 : 0 ≤ 1 / r - 1 / q := by linarith
  have hw3 : 0 ≤ 1 / p - 1 / q := by linarith
  have hFx : AEMeasurable (fun t => F (x - t)) μ :=
    hF.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving
  -- the pointwise factorization
  have hfac : ∀ t, K t * F (x - t) =
      (K t ^ r * F (x - t) ^ p) ^ (1 / q) * (K t ^ r) ^ (1 / r - 1 / q) *
        (F (x - t) ^ p) ^ (1 / p - 1 / q) := by
    intro t
    rw [ENNReal.mul_rpow_of_nonneg _ _ hw1, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    have e1 : K t ^ (r * (1 / q)) * F (x - t) ^ (p * (1 / q)) * K t ^ (r * (1 / r - 1 / q)) *
        F (x - t) ^ (p * (1 / p - 1 / q)) =
        (K t ^ (r * (1 / q)) * K t ^ (r * (1 / r - 1 / q))) *
          (F (x - t) ^ (p * (1 / q)) * F (x - t) ^ (p * (1 / p - 1 / q))) := by ring
    rw [e1, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    have e2 : r * (1 / q) + r * (1 / r - 1 / q) = 1 := by field_simp; ring
    have e3 : p * (1 / q) + p * (1 / p - 1 / q) = 1 := by field_simp; ring
    rw [e2, e3, ENNReal.rpow_one, ENNReal.rpow_one]
  -- generalized Hölder with three factors
  set f3 : Fin 3 → G → ℝ≥0∞ :=
    ![fun t => K t ^ r * F (x - t) ^ p, fun t => K t ^ r, fun t => F (x - t) ^ p] with hf3
  set w3 : Fin 3 → ℝ := ![1 / q, 1 / r - 1 / q, 1 / p - 1 / q] with hw3def
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin 3)), AEMeasurable (f3 i) μ := by
    intro i _
    fin_cases i
    · exact (hK.pow_const r).mul (hFx.pow_const p)
    · exact hK.pow_const r
    · exact hFx.pow_const p
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w3 i = 1 := by
    rw [Fin.sum_univ_three]
    simp only [hw3def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linarith
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w3 i := by
    intro i _
    fin_cases i
    · exact hw1
    · exact hw2
    · exact hw3
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := μ) Finset.univ hmeas hsum hnn
  rw [Fin.prod_univ_three] at h
  simp only [hf3, hw3def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h
  have hFint : ∫⁻ t, F (x - t) ^ p ∂μ = ∫⁻ t, F t ^ p ∂μ :=
    lintegral_sub_left_eq_self (fun t => F t ^ p) x
  rw [hFint] at h
  calc ∫⁻ t, K t * F (x - t) ∂μ
      = ∫⁻ t, (K t ^ r * F (x - t) ^ p) ^ (1 / q) * (K t ^ r) ^ (1 / r - 1 / q) *
          (F (x - t) ^ p) ^ (1 / p - 1 / q) ∂μ := lintegral_congr hfac
    _ ≤ _ := by
        refine le_trans (le_of_eq ?_) h
        refine lintegral_congr fun t => ?_
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- **Young's convolution inequality, finite real exponents**: for `1 ≤ p, r`, `0 < q` with
`1/p + 1/r = 1 + 1/q`, `‖k ⋆ f‖_{L^q} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`.
Reference: `PDE/Background/MeasureTheory/YoungConvolutionInequality.lean`. -/
theorem eLpNorm_convolution_le {k f : G → ℝ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 + 1 / q) :
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) (ENNReal.ofReal q) μ ≤
      eLpNorm k (ENNReal.ofReal r) μ * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hp1 : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
  have hr1 : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr
  have hw2 : 0 ≤ 1 / r - 1 / q := by linarith
  have hw3 : 0 ≤ 1 / p - 1 / q := by linarith
  set K : G → ℝ≥0∞ := fun t => ‖k t‖ₑ with hKdef
  set F : G → ℝ≥0∞ := fun t => ‖f t‖ₑ with hFdef
  have hK : AEMeasurable K μ := hk.enorm
  have hF : AEMeasurable F μ := hf.enorm
  set A := ∫⁻ t, K t ^ r ∂μ with hA
  set B := ∫⁻ t, F t ^ p ∂μ with hB
  -- the norms in terms of `A`, `B`
  have hkA : eLpNorm k (ENNReal.ofReal r) μ = A ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top hk,
      ENNReal.toReal_ofReal hr0.le]
  have hfB : eLpNorm f (ENNReal.ofReal p) μ = B ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hp0.le]
  rw [hkA, hfB, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top
      (hk.convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) hf),
    ENNReal.toReal_ofReal hq.le]
  -- pointwise bound raised to the power `q`
  set C := A ^ ((1 / r - 1 / q) * q) * B ^ ((1 / p - 1 / q) * q) with hC
  have hpt : ∀ x, ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x‖ₑ ^ q ≤
      (∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ) * C := by
    intro x
    have h1 := (enorm_convolution_le μ k f x).trans (lintegral_mul_le_rpow μ hK hF hp hr hq hpqr x)
    have h2 := ENNReal.rpow_le_rpow h1 hq.le
    refine h2.trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
      ENNReal.rpow_one, hC, mul_assoc]
  -- the double integral by Tonelli and translation invariance
  have hprod : AEMeasurable (fun z : G × G => K z.2 ^ r * F (z.1 - z.2) ^ p) (μ.prod μ) :=
    (hK.comp_snd.pow_const r).mul
      ((hF.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)).pow_const p)
  have hdouble : ∫⁻ x, ∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ ∂μ = A * B := by
    rw [lintegral_lintegral_swap hprod]
    have : ∀ t, ∫⁻ x, K t ^ r * F (x - t) ^ p ∂μ = K t ^ r * B := by
      intro t
      have hm : AEMeasurable (fun x => F (x - t) ^ p) μ :=
        (hF.comp_quasiMeasurePreserving
          (measurePreserving_sub_right μ t).quasiMeasurePreserving).pow_const p
      rw [lintegral_const_mul'' _ hm, hB, lintegral_sub_right_eq_self (fun x => F x ^ p) t]
    simp_rw [this]
    rw [lintegral_mul_const'' _ (hK.pow_const r)]
  have hint : ∫⁻ x, ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x‖ₑ ^ q ∂μ ≤
      A ^ (q / r) * B ^ (q / p) := by
    calc ∫⁻ x, ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x‖ₑ ^ q ∂μ
        ≤ ∫⁻ x, (∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ) * C ∂μ := lintegral_mono hpt
      _ = (∫⁻ x, ∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ ∂μ) * C :=
          lintegral_mul_const'' _ hprod.lintegral_prod_right'
      _ = A * B * C := by rw [hdouble]
      _ = A ^ (q / r) * B ^ (q / p) := by
          rw [hC]
          have e1 : A * B * (A ^ ((1 / r - 1 / q) * q) * B ^ ((1 / p - 1 / q) * q)) =
              (A ^ (1 : ℝ) * A ^ ((1 / r - 1 / q) * q)) *
                (B ^ (1 : ℝ) * B ^ ((1 / p - 1 / q) * q)) := by
            rw [ENNReal.rpow_one, ENNReal.rpow_one]; ring
          rw [e1, ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity),
            ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity)]
          congr 2 <;> (field_simp; ring)
  calc (∫⁻ x, ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x‖ₑ ^ q ∂μ) ^ (1 / q)
      ≤ (A ^ (q / r) * B ^ (q / p)) ^ (1 / q) := ENNReal.rpow_le_rpow hint (by positivity)
    _ = A ^ (1 / r) * B ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        congr 2 <;> field_simp

end Finite

/-! ### The endpoint cases -/

section Endpoints

/-- **Young's inequality, `q = ∞`**: for Hölder-conjugate `p, r`,
`‖k ⋆ f‖_{L^∞} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`.
Reference: `PDE/Background/MeasureTheory/YoungConvolutionInequality.lean`. -/
theorem eLpNorm_convolution_le_top {k f : G → ℝ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r : ℝ} (hpr : p.HolderConjugate r) :
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) ∞ μ ≤
      eLpNorm k (ENNReal.ofReal r) μ * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := hpr.pos
  have hr0 : 0 < r := hpr.symm.pos
  have hK : AEMeasurable (fun t => ‖k t‖ₑ) μ := hk.enorm
  have hF : AEMeasurable (fun t => ‖f t‖ₑ) μ := hf.enorm
  have hkA : eLpNorm k (ENNReal.ofReal r) μ = (∫⁻ t, ‖k t‖ₑ ^ r ∂μ) ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top hk,
      ENNReal.toReal_ofReal hr0.le]
  have hfB : eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ t, ‖f t‖ₑ ^ p ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hp0.le]
  rw [hkA, hfB, eLpNorm_exponent_top (hk.convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) hf)]
  refine eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun x => ?_)
  refine (enorm_convolution_le μ k f x).trans ?_
  have hFx : AEMeasurable (fun t => ‖f (x - t)‖ₑ) μ :=
    hF.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpr.symm (f := fun t => ‖k t‖ₑ)
    (g := fun t => ‖f (x - t)‖ₑ) hK hFx
  simp only [Pi.mul_apply] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  exact lintegral_sub_left_eq_self (fun t => ‖f t‖ₑ ^ p) x

/-- **Young's inequality, `r = ∞`, `p = 1`**: `‖k ⋆ f‖_{L^∞} ≤ ‖k‖_{L^∞} ‖f‖_{L^1}`.
Reference: `PDE/Background/MeasureTheory/YoungConvolutionInequality.lean`. -/
theorem eLpNorm_convolution_le_top_left {k f : G → ℝ} (hf : AEStronglyMeasurable f μ) :
    PDEResLib.eLpNormWithoutMeasurability (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) ∞ μ ≤
      PDEResLib.eLpNormWithoutMeasurability k ∞ μ * PDEResLib.eLpNormWithoutMeasurability f 1 μ := by
  rw [PDEResLib.eLpNormWithoutMeasurability_top, PDEResLib.eLpNormWithoutMeasurability_top,
    PDEResLib.eLpNormWithoutMeasurability_eq hf, eLpNorm_one_eq_lintegral_eNorm hf]
  have hF : AEMeasurable (fun t => ‖f t‖ₑ) μ := hf.enorm
  refine eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun x => ?_)
  refine (enorm_convolution_le μ k f x).trans ?_
  have hFx : AEMeasurable (fun t => ‖f (x - t)‖ₑ) μ :=
    hF.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving
  calc ∫⁻ t, ‖k t‖ₑ * ‖f (x - t)‖ₑ ∂μ ≤ ∫⁻ t, eLpNormEssSup k μ * ‖f (x - t)‖ₑ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_le_eLpNormEssSup (f := k) (μ := μ)] with t ht
        gcongr
    _ = eLpNormEssSup k μ * ∫⁻ t, ‖f t‖ₑ ∂μ := by
        rw [lintegral_const_mul'' _ hFx, lintegral_sub_left_eq_self (fun t => ‖f t‖ₑ) x]

/-- **Young's inequality, `p = ∞`, `r = 1`**: `‖k ⋆ f‖_{L^∞} ≤ ‖k‖_{L^1} ‖f‖_{L^∞}`.
Reference: `PDE/Background/MeasureTheory/YoungConvolutionInequality.lean`. -/
theorem eLpNorm_convolution_le_top_right {k f : G → ℝ} (hk : AEStronglyMeasurable k μ) :
    PDEResLib.eLpNormWithoutMeasurability (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) ∞ μ ≤
      PDEResLib.eLpNormWithoutMeasurability k 1 μ * PDEResLib.eLpNormWithoutMeasurability f ∞ μ := by
  rw [PDEResLib.eLpNormWithoutMeasurability_top, PDEResLib.eLpNormWithoutMeasurability_top,
    PDEResLib.eLpNormWithoutMeasurability_eq hk, eLpNorm_one_eq_lintegral_eNorm hk]
  have hK : AEMeasurable (fun t => ‖k t‖ₑ) μ := hk.enorm
  refine eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun x => ?_)
  refine (enorm_convolution_le μ k f x).trans ?_
  have hae : ∀ᵐ t ∂μ, ‖f (x - t)‖ₑ ≤ eLpNormEssSup f μ :=
    (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae
      (ae_le_eLpNormEssSup (f := f) (μ := μ))
  calc ∫⁻ t, ‖k t‖ₑ * ‖f (x - t)‖ₑ ∂μ ≤ ∫⁻ t, ‖k t‖ₑ * eLpNormEssSup f μ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with t ht
        gcongr
    _ = (∫⁻ t, ‖k t‖ₑ ∂μ) * eLpNormEssSup f μ := lintegral_mul_const'' _ hK

end Endpoints

end YoungConvolution

end YoungApparatus

section Young

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] {μ : Measure G} [μ.IsAddHaarMeasure]

/-- [tbnode: ref:66f14312ffc5e45e99a3364a] **Young's convolution inequality**: on a
finite-dimensional real normed space `G` (e.g. `ℝⁿ`) with an additive Haar measure `μ`, for
a.e.-strongly measurable real `k, f` and exponents `p, r, q ∈ [1, ∞]` with
`1/p + 1/r = 1 + 1/q` (in `ℝ≥0∞`, `1/∞ = 0`):
`‖k ⋆ f‖_{L^q} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`, `(k ⋆ f)(x) = ∫ k(t) f(x − t) dμ(t)` (Mathlib's
`convolution` with `lsmul`, i.e. ordinary multiplication).
The Library's `Library.ConvolutionMultiplier.eLpNorm_conv_le` is the case `r = 1`, `p = q = 2`
written with `∫ K(x − y) g(y)`.
Reference: `YoungConvolution.eLpNorm_convolution_le_of_inv_add_inv`
(`PDE/Background/MeasureTheory/YoungConvolutionInequality.lean`). -/
theorem YoungConvolution.eLpNorm_convolution_le_of_inv_add_inv {k f : G → ℝ}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) {p r q : ℝ≥0∞}
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) q μ ≤ eLpNorm k r μ * eLpNorm f p μ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr).ne'
  have hpinv : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
  have hrinv : r⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hr
  -- a helper: if `1 + q⁻¹ ≤ 1` then `q = ∞`
  have hqtop : 1 + q⁻¹ ≤ 1 → q = ∞ := by
    intro h
    have h1 : q⁻¹ ≤ 0 := by
      have := (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (h.trans (le_of_eq (add_zero _).symm))
      exact this
    exact ENNReal.inv_eq_zero.mp (le_antisymm h1 zero_le)
  by_cases hpt : p = ∞
  · -- `p = ∞` forces `r = 1`, `q = ∞`
    subst hpt
    rw [ENNReal.inv_top, zero_add] at hpqr
    have hq : q = ∞ := hqtop (hpqr ▸ hrinv)
    have hr1 : r = 1 := by
      rw [hq, ENNReal.inv_top, add_zero] at hpqr
      exact ENNReal.inv_eq_one.mp hpqr
    subst hq; subst hr1
    have h := YoungConvolution.eLpNorm_convolution_le_top_right μ (f := f) hk
    rwa [PDEResLib.eLpNormWithoutMeasurability_eq (hk.convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) hf),
      PDEResLib.eLpNormWithoutMeasurability_eq hf, PDEResLib.eLpNormWithoutMeasurability_eq hk] at h
  by_cases hrt : r = ∞
  · -- `r = ∞` forces `p = 1`, `q = ∞`
    subst hrt
    rw [ENNReal.inv_top, add_zero] at hpqr
    have hq : q = ∞ := hqtop (hpqr ▸ hpinv)
    have hp1 : p = 1 := by
      rw [hq, ENNReal.inv_top, add_zero] at hpqr
      exact ENNReal.inv_eq_one.mp hpqr
    subst hq; subst hp1
    have h := YoungConvolution.eLpNorm_convolution_le_top_left μ (k := k) hf
    rwa [PDEResLib.eLpNormWithoutMeasurability_eq (hk.convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) hf),
      PDEResLib.eLpNormWithoutMeasurability_eq hk, PDEResLib.eLpNormWithoutMeasurability_eq hf] at h
  -- both `p`, `r` finite
  have hpR : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp
  have hrR : 1 ≤ r.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hrt hr
  have hpR0 : 0 < p.toReal := by linarith
  have hrR0 : 0 < r.toReal := by linarith
  have hsum : (p⁻¹ + r⁻¹).toReal = 1 / p.toReal + 1 / r.toReal := by
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hr0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, one_div, one_div]
  by_cases hqt : q = ∞
  · -- `q = ∞`: conjugate exponents
    subst hqt
    rw [ENNReal.inv_top, add_zero] at hpqr
    have hsum1 : 1 / p.toReal + 1 / r.toReal = 1 := by
      rw [← hsum, hpqr, ENNReal.toReal_one]
    have hp1 : 1 < p.toReal := by
      rcases eq_or_lt_of_le hpR with h | h
      · exfalso
        rw [← h, div_one] at hsum1
        have : 1 / r.toReal = 0 := by linarith
        rw [one_div, inv_eq_zero] at this
        exact hrR0.ne' this
      · exact h
    have hconj : p.toReal.HolderConjugate r.toReal := by
      rw [Real.holderConjugate_iff]
      exact ⟨hp1, by rw [← one_div, ← one_div]; exact hsum1⟩
    have h := YoungConvolution.eLpNorm_convolution_le_top μ hk hf hconj
    rwa [ENNReal.ofReal_toReal hrt, ENNReal.ofReal_toReal hpt] at h
  · -- all exponents finite
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, ENNReal.inv_zero, add_top] at hpqr
      exact absurd hpqr (ne_of_lt (lt_of_le_of_lt (add_le_add hpinv hrinv) (by simp)))
    have hqR0 : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
    have hrel : 1 / p.toReal + 1 / r.toReal = 1 + 1 / q.toReal := by
      rw [← hsum, hpqr, ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.inv_ne_top.mpr hq0),
        ENNReal.toReal_one, ENNReal.toReal_inv, one_div]
    have h := YoungConvolution.eLpNorm_convolution_le μ hk hf hpR hrR hqR0 hrel
    rwa [ENNReal.ofReal_toReal hrt, ENNReal.ofReal_toReal hpt, ENNReal.ofReal_toReal hqt] at h

end Young

section Translation

variable {G : Type*} [MeasurableSpace G] [AddGroup G] [MeasurableAdd G] {μ : Measure G}
  [μ.IsAddRightInvariant]

end Translation

end Library

namespace Library

/-! ### Interpolation of `Lᵖ` norms, continuity of norms and pairings, uniform limits -/

section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace Inequalities

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- [tbnode: ref:d6c5fab9c92054273bb49b9c] **Interpolation of `Lᵖ` norms**: for an
a.e.-strongly measurable `f` with values in a normed group, exponents `p, q, r ∈ (0, ∞]`
(`p, q ≠ 0`) and `0 ≤ a ≤ 1` with `1/r = a/p + (1 − a)/q` (convention `1/∞ = 0`),
`‖f‖_{L^r} ≤ ‖f‖_{L^p}^a ‖f‖_{L^q}^{1−a}` in `[0, ∞]` (the endpoints `p = ∞`, `q = ∞` included).
Reference: `Inequalities.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow`
(`PDE/Inequalities/LpInterpolation.lean`, lines 50–129). -/
theorem eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow {E : Type*} [NormedAddCommGroup E] {f : α → E}
    (hf : AEStronglyMeasurable f μ) {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr : r⁻¹ = ENNReal.ofReal a * p⁻¹ + ENNReal.ofReal (1 - a) * q⁻¹) :
    eLpNorm f r μ ≤ eLpNorm f p μ ^ a * eLpNorm f q μ ^ (1 - a) := by
  -- endpoint `a = 0`: `r = q`
  rcases ha0.eq_or_lt with rfl | ha0'
  · have hrq : r = q := by
      rw [← inv_inj]; rw [hr]; simp
    subst hrq; simp
  -- endpoint `a = 1`: `r = p`
  rcases ha1.eq_or_lt with rfl | ha1'
  · have hrp : r = p := by
      rw [← inv_inj]; rw [hr]; simp
    subst hrp; simp
  have h1a : 0 < 1 - a := by linarith
  have hoa : ENNReal.ofReal a ≠ 0 := by simpa using ha0'
  have ho1a : ENNReal.ofReal (1 - a) ≠ 0 := by simpa using h1a
  -- case `r = ∞`: then `p = q = ∞` and the bound is an identity
  by_cases hrT : r = ⊤
  · subst hrT
    rw [ENNReal.inv_top, eq_comm, add_eq_zero, mul_eq_zero, mul_eq_zero] at hr
    have hpT : p = ⊤ := ENNReal.inv_eq_zero.mp (hr.1.resolve_left hoa)
    have hqT : q = ⊤ := ENNReal.inv_eq_zero.mp (hr.2.resolve_left ho1a)
    subst hpT; subst hqT
    rw [← ENNReal.rpow_add_of_nonneg a (1 - a) ha0'.le h1a.le, add_sub_cancel, ENNReal.rpow_one]
  -- main case: `0 < a < 1`, `r < ∞`
  have hr0 : r ≠ 0 := by
    intro h0; subst h0
    rw [ENNReal.inv_zero, eq_comm, ENNReal.add_eq_top] at hr
    rcases hr with h | h
    · rw [ENNReal.mul_eq_top] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact hp (ENNReal.inv_eq_top.mp h)
      · exact ENNReal.ofReal_ne_top h
    · rw [ENNReal.mul_eq_top] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact hq (ENNReal.inv_eq_top.mp h)
      · exact ENNReal.ofReal_ne_top h
  set R : ℝ := r.toReal with hRdef
  have hRpos : 0 < R := ENNReal.toReal_pos hr0 hrT
  have hoR : ENNReal.ofReal R = r := ENNReal.ofReal_toReal hrT
  set A : ℝ := a * R with hAdef
  set B : ℝ := (1 - a) * R with hBdef
  have hApos : 0 < A := mul_pos ha0' hRpos
  have hBpos : 0 < B := mul_pos h1a hRpos
  have hoA0 : ENNReal.ofReal A ≠ 0 := by simpa using hApos
  have hoB0 : ENNReal.ofReal B ≠ 0 := by simpa using hBpos
  -- conjugate exponents `p' = p/A`, `q' = q/B`
  have htriple : (p / ENNReal.ofReal A).HolderTriple (q / ENNReal.ofReal B) 1 := by
    refine ⟨?_⟩
    rw [ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl hoA0),
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl hoB0), inv_one,
      div_eq_mul_inv, div_eq_mul_inv, hAdef, hBdef, ENNReal.ofReal_mul ha0'.le,
      ENNReal.ofReal_mul h1a.le, hoR, mul_assoc, mul_assoc, mul_comm r, mul_comm r, ← mul_assoc,
      ← mul_assoc, ← add_mul, ← hr]
    exact ENNReal.inv_mul_cancel hr0 hrT
  -- measurability of the two factors
  have hmA : AEStronglyMeasurable (fun x => ‖f x‖ ^ A) μ :=
    (Real.continuous_rpow_const hApos.le).comp_aestronglyMeasurable hf.norm
  have hmB : AEStronglyMeasurable (fun x => ‖f x‖ ^ B) μ :=
    (Real.continuous_rpow_const hBpos.le).comp_aestronglyMeasurable hf.norm
  -- Hölder for the product `|f|^A * |f|^B`
  have hH := eLpNorm_le_eLpNorm_mul_eLpNorm (μ := μ) (p := p / ENNReal.ofReal A)
    (q := q / ENNReal.ofReal B) (r := 1) (fun s t : ℝ => s * t) 1 (by fun_prop) hmA hmB
    (Filter.Eventually.of_forall fun x => by simp [nnnorm_mul]) (hpqr := htriple)
  -- rewrite the three norms
  have hprod : (fun x => ‖f x‖ ^ A * ‖f x‖ ^ B) = fun x => ‖f x‖ ^ R := by
    funext x
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) hApos.le hBpos.le]
    congr 1; rw [hAdef, hBdef]; ring
  rw [hprod, eLpNorm_norm_rpow f hf hRpos, eLpNorm_norm_rpow f hf hApos, eLpNorm_norm_rpow f hf hBpos,
    one_mul, hoR, ENNReal.div_mul_cancel hoA0 ENNReal.ofReal_ne_top,
    ENNReal.div_mul_cancel hoB0 ENNReal.ofReal_ne_top, ENNReal.coe_one, one_mul] at hH
  -- take `R`-th roots
  have hroot := ENNReal.rpow_le_rpow hH (le_of_lt (one_div_pos.mpr hRpos))
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hRpos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt (one_div_pos.mpr hRpos)), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, hAdef, hBdef, mul_one_div, mul_one_div, mul_div_assoc,
    div_self hRpos.ne', mul_one, mul_div_assoc, div_self hRpos.ne', mul_one] at hroot
  exact hroot

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

end Inequalities

end

end Library

namespace Library


open MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### `Lᵖ` norms by duality against `L²` test functions; Minkowski for `L²`-valued curves

Ported from `PDE/Background/MeasureTheory/LpNormDualityL2.lean` (reference snapshot). -/

namespace LpDualityL2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

end LpDualityL2

section
open MeasureTheory Set
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end

end Library

namespace Library

open MeasureTheory Filter Topology
open scoped ENNReal

/-- [tbnode: ref:57551a6426739e0a3a22f351] **A.e. norm bounds are closed in `Lᵖ`**: for
`1 ≤ p ≤ ∞`, any measure `μ`, any normed group `E` and `C ∈ ℝ`, the set
`{w ∈ Lᵖ(μ; E) : ‖w(t)‖ ≤ C for μ-a.e. t}` is closed in `Lᵖ(μ; E)` (so `IsClosed.mem_of_tendsto`
passes such a bound to `Lᵖ` limits).
Reference: `WeakConv.isClosed_aeBoundedSet`
(`PDE/Background/FunctionalAnalysis/WeakLimitClosedConvex.lean`). -/
theorem isClosed_setOf_ae_norm_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (C : ℝ) :
    IsClosed {w : Lp E p μ | ∀ᵐ t ∂μ, ‖w t‖ ≤ C} := by
  rw [← isSeqClosed_iff_isClosed]
  intro w wlim hw hlim
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have hsn : Tendsto (fun n => eLpNorm (⇑(w n) - ⇑wlim) p μ) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' w wlim).mp hlim
  have hmeas : TendstoInMeasure μ (fun n => ⇑(w n)) atTop ⇑wlim :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 hsn
  obtain ⟨ns, -, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hall : ∀ᵐ t ∂μ, ∀ i, ‖w (ns i) t‖ ≤ C := ae_all_iff.mpr fun i => hw (ns i)
  show ∀ᵐ t ∂μ, ‖wlim t‖ ≤ C
  filter_upwards [hae, hall] with t ht hbd
  exact le_of_tendsto' ht.norm hbd

end Library

namespace Library

section
open MeasureTheory
open scoped ENNReal

namespace Inequalities

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

end Inequalities

end

section

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

end

section

open MeasureTheory Filter Topology
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

end

section

open MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

end

section
open MeasureTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

end

section
open MeasureTheory Set
open scoped ENNReal

end

/-! ### The uncontracted Minkowski bound; derivatives of convolutions on a general space -/

section
open MeasureTheory Filter Topology Metric Set Function
open scoped ENNReal Convolution ContDiff

namespace ApproximateIdentity

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] {μ : Measure G} [μ.IsAddHaarMeasure]

end ApproximateIdentity

namespace ConvolutionSmoothFactor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

end ConvolutionSmoothFactor

end

/-! ### The sum space `L^{p₀} + L^{p₁}`; the Riesz–Thorin theorem as a predicate

`MemLpSum f p₀ p₁ μ` is `f ∈ L^{p₀}(μ) + L^{p₁}(μ)`. The Riesz–Thorin theorem (Thorin's
three-lines argument; Folland 6.27, Grafakos 1.3.4) is not proved in the Library;
`RieszThorinOperator` records its conclusion for one operator, so that a source's "by the
Riesz–Thorin theorem" is taken as a hypothesis in one fixed form. -/

section
open MeasureTheory
open scoped ENNReal

namespace Interpolation

variable {X : Type*} [MeasurableSpace X]

/-- `f ∈ L^{p₀}(μ) + L^{p₁}(μ)`: `f = f₀ + f₁` with `f₀ ∈ L^{p₀}`, `f₁ ∈ L^{p₁}` (complex-valued).
An existential over Mathlib's `MemLp` on plain functions: a caller enters with
`⟨f₀, f₁, h₀, h₁, rfl⟩`, no `Lp` quotient or sum-space structure is needed. -/
def MemLpSum (f : X → ℂ) (p₀ p₁ : ℝ≥0∞) (μ : Measure X) : Prop :=
  ∃ f₀ f₁ : X → ℂ, MemLp f₀ p₀ μ ∧ MemLp f₁ p₁ μ ∧ f = f₀ + f₁

/-- Elements of `L^{p₀} + L^{p₁}` are a.e. strongly measurable. -/
theorem MemLpSum.aestronglyMeasurable {f : X → ℂ} {p₀ p₁ : ℝ≥0∞} {μ : Measure X}
    (hf : MemLpSum f p₀ p₁ μ) : AEStronglyMeasurable f μ := by
  obtain ⟨f₀, f₁, h₀, h₁, rfl⟩ := hf
  exact h₀.aestronglyMeasurable.add h₁.aestronglyMeasurable

end Interpolation

end

/-! ### Complex-valued convolutions: Young's inequality and the operator `T_g f = f ∗ g`

`(f ∗ g)(x) = ∫ f(t) g(x − t) dμ(t)` is Mathlib's `f ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g`. The
pointwise domination `norm_convolution_mulC_le` transfers the real Young/Minkowski bounds above
(stated with `lsmul ℝ ℝ`) to complex-valued convolutions. -/

section
open MeasureTheory Filter
open scoped ENNReal Convolution

namespace YoungConvolution

section Linearity

variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] {ν : Measure G}
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁]
  [NormedAddCommGroup E₂] [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₁] [NormedSpace 𝕜 E₂]
  [NormedSpace 𝕜 E₃] [NormedSpace ℝ E₃] (L' : E₁ →L[𝕜] E₂ →L[𝕜] E₃)

end Linearity

section Complex

variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G]

/-- **Complex convolutions are dominated by the real convolution of the moduli**: at every point,
`|(f ∗ g)(x)| ≤ (|f| ∗ |g|)(x)` for complex `f, g`, with `|f| ∗ |g| = ‖f‖ ⋆[lsmul ℝ ℝ] ‖g‖` the
real convolution. Transfers every real-valued Young/Minkowski convolution bound to
complex-valued convolutions. -/
theorem norm_convolution_mulC_le (μ : Measure G) (f g : G → ℂ) (x : G) :
    ‖(f ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g) x‖ ≤
      ((fun t => ‖f t‖) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fun t => ‖g t‖) x := by
  rw [convolution_def, convolution_def]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  funext t
  simp

variable [NormedSpace ℝ G] [BorelSpace G] [FiniteDimensional ℝ G] {μ : Measure G}
  [μ.IsAddHaarMeasure]

/-- **Young's convolution inequality for complex-valued functions**: on a finite-dimensional real
normed space with an additive Haar measure `μ`, for a.e.-strongly measurable complex `f, g` and
`1 ≤ p, q ≤ ∞` with `1/p + 1/q = 1/r + 1`: `‖f ∗ g‖_{L^r} ≤ ‖f‖_{L^p} ‖g‖_{L^q}`.
(The real-valued form is `YoungConvolution.eLpNorm_convolution_le_of_inv_add_inv`.)
[uses: norm_convolution_mulC_le, Library.YoungConvolution.eLpNorm_convolution_le_of_inv_add_inv] -/
theorem eLpNorm_convolution_mulC_le {f g : G → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1) :
    eLpNorm (f ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  refine (eLpNorm_mono_real (hf.convolution (L := ContinuousLinearMap.mul ℂ ℂ) hg)
    (fun x => norm_convolution_mulC_le μ f g x)).trans ?_
  have h := YoungConvolution.eLpNorm_convolution_le_of_inv_add_inv (μ := μ) hf.norm hg.norm hq hp
    (by rw [add_comm, hpqr, add_comm])
  simpa only [eLpNorm_norm _ hf, eLpNorm_norm _ hg] using h

/-- [tbnode: ref:ac43970396475ca9c9fb2fac] **Minkowski endpoint for `T_g f = f ∗ g`**: on a
finite-dimensional real normed space with additive Haar measure, for a.e.-strongly measurable
complex `f, g` and `1 ≤ q ≤ ∞`: `‖f ∗ g‖_{L^q} ≤ ‖g‖_{L^q} ‖f‖_{L¹}`, i.e. `T_g : L¹ → L^q` has norm
at most `‖g‖_q`.
[uses: eLpNorm_convolution_mulC_le] -/
theorem eLpNorm_convolution_mulC_le_one_left {f g : G → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (f ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g) q μ ≤ eLpNorm g q μ * eLpNorm f 1 μ := by
  have h := eLpNorm_convolution_mulC_le hf hg (p := 1) (r := q) le_rfl hq
    (by rw [inv_one, add_comm])
  rwa [mul_comm] at h

end Complex

end YoungConvolution

end

/-! ### Convolution of `Lᵖ` with `Lᵖ'`, continuity of translations in vector-valued `Lᵖ`, real-exponent interpolation

Convolutions are Mathlib's `f ⋆[L, μ] g` for an arbitrary continuous bilinear `L` on a
finite-dimensional real normed group with an additive Haar measure. -/

section
open MeasureTheory Filter Topology
open scoped ENNReal Convolution

namespace ApproximateIdentity

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] {μ : Measure G} [μ.IsAddHaarMeasure]

end ApproximateIdentity

namespace YoungConvolution

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 E'] [NormedSpace 𝕜 F] [NormedSpace ℝ F]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] {μ : Measure G} [μ.IsAddHaarMeasure]

end YoungConvolution

namespace Inequalities

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

end Inequalities

end

/-!
### `L^∞` norms of continuous functions are pointwise bounds

For a measure charging every nonempty open set (`IsOpenPosMeasure`: Lebesgue measure on `ℝⁿ`, on
`ℝ`, on products), `‖g‖_{L^∞(U)}` bounds a function continuous on the open set `U` at **every**
point of `U`: the exceptional set `U ∩ {g > C}` is open and null, hence empty. This is how an
exercise hypothesis `‖f₁ − f₂‖_{L^∞(U)} < ε` on continuous data becomes a pointwise bound.
-/

section
open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [μ.IsOpenPosMeasure]

end

section
open MeasureTheory Set Bornology
open scoped ENNReal

end

section
open MeasureTheory Filter
open scoped ENNReal

namespace Inequalities

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

end Inequalities

end

section
open MeasureTheory Set Bornology

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X] {μ : Measure X}
  {Ω : Set X}

end
section
open MeasureTheory Filter Topology
open scoped ENNReal

end


section
open MeasureTheory Filter Topology
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

end


section HolderFiniteMeasure

open MeasureTheory ENNReal Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

end HolderFiniteMeasure

/-! ### Convolutions of translates and of finite sums; `L¹` norms of disjointly supported sums

Adapted from the reference snapshot `PDE/Background/MeasureTheory/ConvolutionTranslatesL1.lean`. -/

section ConvolutionAlgebra

open MeasureTheory
open scoped Convolution

variable {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedAddCommGroup E'] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 E']
  [NormedSpace 𝕜 F] [NormedSpace ℝ F] [SMulCommClass ℝ 𝕜 F] [MeasurableSpace G]
  (L : E →L[𝕜] E' →L[𝕜] F)

end ConvolutionAlgebra

section DisjointSums

open MeasureTheory

end DisjointSums


/-! ### Hölder for real products, isotropic dilations and the Young exponent relation -/

section HolderDilationYoung

open MeasureTheory Filter Topology
open scoped ENNReal Convolution

section HolderProduct

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

end HolderProduct

/-! #### Scaling arguments: dilation of `Lˢ` norms and exponent rigidity -/

section IsotropicDilation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F]

end IsotropicDilation

section YoungNecessity

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] {μ : Measure G} [μ.IsAddHaarMeasure]

end YoungNecessity

end HolderDilationYoung

section SetCauchySchwarz

open MeasureTheory Set
open scoped ENNReal

end SetCauchySchwarz


section FourierScalingTools

open MeasureTheory
open scoped ENNReal

section NonvanishingNorms

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [μ.IsOpenPosMeasure] {F : Type*} [NormedAddCommGroup F]
  [SecondCountableTopologyEither X F]

end NonvanishingNorms

section UnimodularMultipliers

variable {α : Type*} [MeasurableSpace α]

end UnimodularMultipliers

section IsotropicDilation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F]

end IsotropicDilation

section SimpleFuncDuality

open Filter Topology ComplexConjugate

end SimpleFuncDuality

namespace Interpolation

open Filter Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

end Interpolation

end FourierScalingTools

section MassLowerBoundHolder

open MeasureTheory Set
open scoped ENNReal

end MassLowerBoundHolder


namespace Inequalities

open scoped ENNReal

end Inequalities


/-! ## L164: Elementary inequalities for real powers: convexity and subadditivity of `t ↦ tᵖ` -/

namespace Inequalities

end Inequalities

end Library

namespace Library

namespace Inequalities

end Inequalities

end Library

namespace Library

section
open Finset

namespace Inequalities

variable {ι : Type*} {s : Finset ι} {a : ι → ℝ} {p : ℝ}

end Inequalities

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff Convolution

namespace ConvolutionSmoothFactor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

end ConvolutionSmoothFactor

end

end Library

/-! ### Young's inequality for bilinear pairings, a.e. existence and `Lᵖ` membership of
convolutions, associativity of `L¹ ⋆ Lʳ ⋆ Lᵖ`

Ported from `PDE/Background/MeasureTheory/YoungConvolutionInequality.lean`,
`YoungConvolutionBilinear.lean`, `YoungConvolutionInterpolation.lean`, `ConvolutionAssocLp.lean`
(reference snapshot). The pointwise domination `‖(k ⋆[L] f)(x)‖ₑ ≤ ‖L‖ₑ ∫⁻ ‖k(t)‖ₑ ‖f(x − t)‖ₑ dt`
for a continuous bilinear `L` (`YoungConvolution.enorm_convolution_le_bilin`) carries every
real-valued Young bound to vector-valued convolutions; `YoungConvolution.eLpNorm_convolution_mulC_le_ref`
is `YoungConvolution.eLpNorm_convolution_mulC_le` with the kernel exponent first. -/

noncomputable section

namespace Library
open MeasureTheory ENNReal Filter
open scoped ENNReal Convolution
namespace YoungConvolution
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] (μ : Measure G) [μ.IsAddHaarMeasure]
/-- The `L^q` bound for the positive convolution `x ↦ ∫⁻ K(t) F(x − t) dt` of two nonnegative
functions (the integrated form of Young's inequality):
`∫⁻ (∫⁻ K(t) F(x−t) dt)^q dx ≤ (∫⁻ K^r)^{q/r} (∫⁻ F^p)^{q/p}`. -/
theorem lintegral_rpow_lintegral_mul_le {K F : G → ℝ≥0∞} (hK : AEMeasurable K μ)
    (hF : AEMeasurable F μ) {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 + 1 / q) :
    ∫⁻ x, (∫⁻ t, K t * F (x - t) ∂μ) ^ q ∂μ ≤
      (∫⁻ t, K t ^ r ∂μ) ^ (q / r) * (∫⁻ t, F t ^ p ∂μ) ^ (q / p) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hp1 : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
  have hr1 : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr
  have hw2 : 0 ≤ 1 / r - 1 / q := by linarith
  have hw3 : 0 ≤ 1 / p - 1 / q := by linarith
  set A := ∫⁻ t, K t ^ r ∂μ with hA
  set B := ∫⁻ t, F t ^ p ∂μ with hB
  set C := A ^ ((1 / r - 1 / q) * q) * B ^ ((1 / p - 1 / q) * q) with hC
  have hpt : ∀ x, (∫⁻ t, K t * F (x - t) ∂μ) ^ q ≤ (∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ) * C := by
    intro x
    have h1 := lintegral_mul_le_rpow μ hK hF hp hr hq hpqr x
    have h2 := ENNReal.rpow_le_rpow h1 hq.le
    refine h2.trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
      ENNReal.rpow_one, hC, mul_assoc]
  have hprod : AEMeasurable (fun z : G × G => K z.2 ^ r * F (z.1 - z.2) ^ p) (μ.prod μ) :=
    (hK.comp_snd.pow_const r).mul
      ((hF.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)).pow_const p)
  have hdouble : ∫⁻ x, ∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ ∂μ = A * B := by
    rw [lintegral_lintegral_swap hprod]
    have : ∀ t, ∫⁻ x, K t ^ r * F (x - t) ^ p ∂μ = K t ^ r * B := by
      intro t
      have hm : AEMeasurable (fun x => F (x - t) ^ p) μ :=
        (hF.comp_quasiMeasurePreserving
          (measurePreserving_sub_right μ t).quasiMeasurePreserving).pow_const p
      rw [lintegral_const_mul'' _ hm, hB, lintegral_sub_right_eq_self (fun x => F x ^ p) t]
    simp_rw [this]
    rw [lintegral_mul_const'' _ (hK.pow_const r)]
  calc ∫⁻ x, (∫⁻ t, K t * F (x - t) ∂μ) ^ q ∂μ
      ≤ ∫⁻ x, (∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ) * C ∂μ := lintegral_mono hpt
    _ = (∫⁻ x, ∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ ∂μ) * C :=
        lintegral_mul_const'' _ hprod.lintegral_prod_right'
    _ = A * B * C := by rw [hdouble]
    _ = A ^ (q / r) * B ^ (q / p) := by
        rw [hC]
        have e1 : A * B * (A ^ ((1 / r - 1 / q) * q) * B ^ ((1 / p - 1 / q) * q)) =
            (A ^ (1 : ℝ) * A ^ ((1 / r - 1 / q) * q)) *
              (B ^ (1 : ℝ) * B ^ ((1 / p - 1 / q) * q)) := by
          rw [ENNReal.rpow_one, ENNReal.rpow_one]; ring
        rw [e1, ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity),
          ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity)]
        congr 2 <;> (field_simp; ring)

/-- The positive convolution `x ↦ ∫⁻ K(t) F(x − t) dt` is a.e.-measurable. -/
theorem aemeasurable_lintegral_mul_sub {K F : G → ℝ≥0∞} (hK : AEMeasurable K μ)
    (hF : AEMeasurable F μ) :
    AEMeasurable (fun x => ∫⁻ t, K t * F (x - t) ∂μ) μ := by
  have hprod : AEMeasurable (fun z : G × G => K z.2 * F (z.1 - z.2)) (μ.prod μ) :=
    hK.comp_snd.mul (hF.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ))
  exact hprod.lintegral_prod_right'

/-- For `k ∈ L^r`, `f ∈ L^p` with `1/p + 1/r = 1 + 1/q` (`q < ∞`), the convolution integral
`∫ k(t) f(x − t) dt` converges for a.e. `x`. -/
theorem ae_convolutionExistsAt {k f : G → ℝ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 + 1 / q) (hkr : ∫⁻ t, ‖k t‖ₑ ^ r ∂μ ≠ ∞)
    (hfp : ∫⁻ t, ‖f t‖ₑ ^ p ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt k f x (ContinuousLinearMap.lsmul ℝ ℝ) μ := by
  have hK : AEMeasurable (fun t => ‖k t‖ₑ) μ := hk.enorm
  have hF : AEMeasurable (fun t => ‖f t‖ₑ) μ := hf.enorm
  have hmeas := aemeasurable_lintegral_mul_sub μ hK hF
  have hfin : ∫⁻ x, (∫⁻ t, ‖k t‖ₑ * ‖f (x - t)‖ₑ ∂μ) ^ q ∂μ ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_rpow_lintegral_mul_le μ hK hF hp hr hq hpqr) ?_)
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hkr)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfp)
  have hae := ae_lt_top' (hmeas.pow_const q) hfin
  filter_upwards [hae] with x hx
  refine ⟨hk.convolution_integrand_snd _ hf x, ?_⟩
  rw [HasFiniteIntegral]
  have hlt : ∫⁻ t, ‖k t‖ₑ * ‖f (x - t)‖ₑ ∂μ < ∞ := by
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h, ENNReal.top_rpow_of_pos hq] at hx
    exact lt_irrefl _ hx
  refine lt_of_le_of_lt (le_of_eq ?_) hlt
  refine lintegral_congr fun t => ?_
  simp [enorm_mul]
end YoungConvolution
end Library

/-! ### From `PDE/Background/MeasureTheory/YoungConvolutionBilinear.lean` -/
namespace Library
open MeasureTheory ENNReal Filter
open scoped ENNReal Convolution
namespace YoungConvolution
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] (μ : Measure G) [μ.IsAddHaarMeasure]
variable {E F E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : E →L[ℝ] F →L[ℝ] E')
omit [NormedSpace ℝ G] [BorelSpace G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
/-- `‖L a b‖ₑ ≤ ‖L‖ₑ ‖a‖ₑ ‖b‖ₑ`. -/
theorem enorm_bilin_apply_le (a : E) (b : F) : ‖L a b‖ₑ ≤ ‖L‖ₑ * (‖a‖ₑ * ‖b‖ₑ) := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_assoc]
  exact L.le_opNorm₂ a b
omit [NormedSpace ℝ G] [BorelSpace G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
/-- `‖(k ⋆[L] f)(x)‖ₑ ≤ ‖L‖ₑ ∫⁻ ‖k(t)‖ₑ ‖f(x − t)‖ₑ dt`. -/
theorem enorm_convolution_le_bilin (k : G → E) (f : G → F) (x : G) :
    ‖(k ⋆[L, μ] f) x‖ₑ ≤ ‖L‖ₑ * ∫⁻ t, ‖k t‖ₑ * ‖f (x - t)‖ₑ ∂μ := by
  rw [convolution_def]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul' _ _ enorm_ne_top]
  exact lintegral_mono fun t => enorm_bilin_apply_le L _ _
/-- **Young's inequality for bilinear pairings, finite exponents**: for `1 ≤ p, r`, `0 < q` with
`1/p + 1/r = 1 + 1/q`, `‖k ⋆[L] f‖_{L^q} ≤ ‖L‖ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_convolution_le_bilin_of_real {k : G → E} {f : G → F}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) {p r q : ℝ} (hp : 1 ≤ p)
    (hr : 1 ≤ r) (hq : 0 < q) (hpqr : 1 / p + 1 / r = 1 + 1 / q) :
    eLpNorm (k ⋆[L, μ] f) (ENNReal.ofReal q) μ ≤
      ‖L‖ₑ * (eLpNorm k (ENNReal.ofReal r) μ * eLpNorm f (ENNReal.ofReal p) μ) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  set K : G → ℝ≥0∞ := fun t => ‖k t‖ₑ with hKdef
  set F : G → ℝ≥0∞ := fun t => ‖f t‖ₑ with hFdef
  have hK : AEMeasurable K μ := hk.enorm
  have hF : AEMeasurable F μ := hf.enorm
  set A := ∫⁻ t, K t ^ r ∂μ with hA
  set B := ∫⁻ t, F t ^ p ∂μ with hB
  have hkA : eLpNorm k (ENNReal.ofReal r) μ = A ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top hk,
      ENNReal.toReal_ofReal hr0.le]
  have hfB : eLpNorm f (ENNReal.ofReal p) μ = B ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hp0.le]
  rw [hkA, hfB, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top
      (hk.convolution (L := L) hf),
    ENNReal.toReal_ofReal hq.le]
  have hpt : ∀ x, ‖(k ⋆[L, μ] f) x‖ₑ ^ q ≤ ‖L‖ₑ ^ q * (∫⁻ t, K t * F (x - t) ∂μ) ^ q := by
    intro x
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    exact ENNReal.rpow_le_rpow (enorm_convolution_le_bilin μ L k f x) hq.le
  have hint : ∫⁻ x, ‖(k ⋆[L, μ] f) x‖ₑ ^ q ∂μ ≤ ‖L‖ₑ ^ q * (A ^ (q / r) * B ^ (q / p)) := by
    calc ∫⁻ x, ‖(k ⋆[L, μ] f) x‖ₑ ^ q ∂μ
        ≤ ∫⁻ x, ‖L‖ₑ ^ q * (∫⁻ t, K t * F (x - t) ∂μ) ^ q ∂μ := lintegral_mono hpt
      _ = ‖L‖ₑ ^ q * ∫⁻ x, (∫⁻ t, K t * F (x - t) ∂μ) ^ q ∂μ := lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hq.le enorm_ne_top)
      _ ≤ ‖L‖ₑ ^ q * (A ^ (q / r) * B ^ (q / p)) := by
          gcongr
          exact lintegral_rpow_lintegral_mul_le μ hK hF hp hr hq hpqr
  calc (∫⁻ x, ‖(k ⋆[L, μ] f) x‖ₑ ^ q ∂μ) ^ (1 / q)
      ≤ (‖L‖ₑ ^ q * (A ^ (q / r) * B ^ (q / p))) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ‖L‖ₑ * (A ^ (1 / r) * B ^ (1 / p)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
        congr 3 <;> field_simp
/-- **`q = ∞`** (Hölder): for conjugate exponents `1/p + 1/r = 1`,
`‖k ⋆[L] f‖_{L^∞} ≤ ‖L‖ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_convolution_le_bilin_top {k : G → E} {f : G → F} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r : ℝ} (hpr : p.HolderConjugate r) :
    eLpNorm (k ⋆[L, μ] f) ∞ μ ≤
      ‖L‖ₑ * (eLpNorm k (ENNReal.ofReal r) μ * eLpNorm f (ENNReal.ofReal p) μ) := by
  have hp0 : 0 < p := hpr.pos
  have hr0 : 0 < r := hpr.symm.pos
  have hK : AEMeasurable (fun t => ‖k t‖ₑ) μ := hk.enorm
  have hF : AEMeasurable (fun t => ‖f t‖ₑ) μ := hf.enorm
  have hkA : eLpNorm k (ENNReal.ofReal r) μ = (∫⁻ t, ‖k t‖ₑ ^ r ∂μ) ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top hk,
      ENNReal.toReal_ofReal hr0.le]
  have hfB : eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ t, ‖f t‖ₑ ^ p ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hp0.le]
  rw [hkA, hfB, eLpNorm_exponent_top (hk.convolution (L := L) hf)]
  refine eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall fun x => ?_)
  refine (enorm_convolution_le_bilin μ L k f x).trans ?_
  gcongr
  have hFx : AEMeasurable (fun t => ‖f (x - t)‖ₑ) μ :=
    hF.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpr.symm (f := fun t => ‖k t‖ₑ)
    (g := fun t => ‖f (x - t)‖ₑ) hK hFx
  simp only [Pi.mul_apply] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  exact lintegral_sub_left_eq_self (fun t => ‖f t‖ₑ ^ p) x
/-- **`r = ∞`, `p = 1`**: `‖k ⋆[L] f‖_{L^∞} ≤ ‖L‖ ‖k‖_{L^∞} ‖f‖_{L¹}`. -/
theorem eLpNorm_convolution_le_bilin_top_left {k : G → E} {f : G → F}
    (hf : AEStronglyMeasurable f μ) :
    PDEResLib.eLpNormWithoutMeasurability (k ⋆[L, μ] f) ∞ μ ≤
      ‖L‖ₑ * (PDEResLib.eLpNormWithoutMeasurability k ∞ μ * PDEResLib.eLpNormWithoutMeasurability f 1 μ) := by
  rw [PDEResLib.eLpNormWithoutMeasurability_top, PDEResLib.eLpNormWithoutMeasurability_top,
    PDEResLib.eLpNormWithoutMeasurability_eq hf, eLpNorm_one_eq_lintegral_eNorm hf]
  have hF : AEMeasurable (fun t => ‖f t‖ₑ) μ := hf.enorm
  refine eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall fun x => ?_)
  refine (enorm_convolution_le_bilin μ L k f x).trans ?_
  gcongr
  have hFx : AEMeasurable (fun t => ‖f (x - t)‖ₑ) μ :=
    hF.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving
  calc ∫⁻ t, ‖k t‖ₑ * ‖f (x - t)‖ₑ ∂μ ≤ ∫⁻ t, eLpNormEssSup k μ * ‖f (x - t)‖ₑ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_le_eLpNormEssSup (f := k) (μ := μ)] with t ht
        gcongr
    _ = eLpNormEssSup k μ * ∫⁻ t, ‖f t‖ₑ ∂μ := by
        rw [lintegral_const_mul'' _ hFx, lintegral_sub_left_eq_self (fun t => ‖f t‖ₑ) x]
/-- **`p = ∞`, `r = 1`**: `‖k ⋆[L] f‖_{L^∞} ≤ ‖L‖ ‖k‖_{L¹} ‖f‖_{L^∞}`. -/
theorem eLpNorm_convolution_le_bilin_top_right {k : G → E} {f : G → F}
    (hk : AEStronglyMeasurable k μ) :
    PDEResLib.eLpNormWithoutMeasurability (k ⋆[L, μ] f) ∞ μ ≤
      ‖L‖ₑ * (PDEResLib.eLpNormWithoutMeasurability k 1 μ * PDEResLib.eLpNormWithoutMeasurability f ∞ μ) := by
  rw [PDEResLib.eLpNormWithoutMeasurability_top, PDEResLib.eLpNormWithoutMeasurability_top,
    PDEResLib.eLpNormWithoutMeasurability_eq hk, eLpNorm_one_eq_lintegral_eNorm hk]
  have hK : AEMeasurable (fun t => ‖k t‖ₑ) μ := hk.enorm
  refine eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall fun x => ?_)
  refine (enorm_convolution_le_bilin μ L k f x).trans ?_
  gcongr
  have hae : ∀ᵐ t ∂μ, ‖f (x - t)‖ₑ ≤ eLpNormEssSup f μ :=
    (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae
      (ae_le_eLpNormEssSup (f := f) (μ := μ))
  calc ∫⁻ t, ‖k t‖ₑ * ‖f (x - t)‖ₑ ∂μ ≤ ∫⁻ t, ‖k t‖ₑ * eLpNormEssSup f μ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with t ht
        gcongr
    _ = (∫⁻ t, ‖k t‖ₑ ∂μ) * eLpNormEssSup f μ := lintegral_mul_const'' _ hK
/-- **Young's convolution inequality for bilinear pairings**, exponents `p, r, q ∈ [1, ∞]` with
`1/p + 1/r = 1 + 1/q`: `‖k ⋆[L] f‖_{L^q} ≤ ‖L‖ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_convolution_le_bilin {k : G → E} {f : G → F} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    eLpNorm (k ⋆[L, μ] f) q μ ≤ ‖L‖ₑ * (eLpNorm k r μ * eLpNorm f p μ) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr).ne'
  have hpinv : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
  have hrinv : r⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hr
  have hqtop : 1 + q⁻¹ ≤ 1 → q = ∞ := by
    intro h
    have h1 : q⁻¹ ≤ 0 := by
      have := (ENNReal.add_le_add_iff_left one_ne_top).mp (h.trans (le_of_eq (add_zero _).symm))
      exact this
    exact ENNReal.inv_eq_zero.mp (le_antisymm h1 zero_le)
  by_cases hpt : p = ∞
  · subst hpt
    rw [ENNReal.inv_top, zero_add] at hpqr
    have hq : q = ∞ := hqtop (hpqr ▸ hrinv)
    have hr1 : r = 1 := by
      rw [hq, ENNReal.inv_top, add_zero] at hpqr
      exact ENNReal.inv_eq_one.mp hpqr
    subst hq; subst hr1
    have h := eLpNorm_convolution_le_bilin_top_right μ L (f := f) hk
    rwa [PDEResLib.eLpNormWithoutMeasurability_eq (hk.convolution (L := L) hf),
      PDEResLib.eLpNormWithoutMeasurability_eq hf, PDEResLib.eLpNormWithoutMeasurability_eq hk] at h
  by_cases hrt : r = ∞
  · subst hrt
    rw [ENNReal.inv_top, add_zero] at hpqr
    have hq : q = ∞ := hqtop (hpqr ▸ hpinv)
    have hp1 : p = 1 := by
      rw [hq, ENNReal.inv_top, add_zero] at hpqr
      exact ENNReal.inv_eq_one.mp hpqr
    subst hq; subst hp1
    have h := eLpNorm_convolution_le_bilin_top_left μ L (k := k) hf
    rwa [PDEResLib.eLpNormWithoutMeasurability_eq (hk.convolution (L := L) hf),
      PDEResLib.eLpNormWithoutMeasurability_eq hk, PDEResLib.eLpNormWithoutMeasurability_eq hf] at h
  have hpR : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp
  have hrR : 1 ≤ r.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hrt hr
  have hpR0 : 0 < p.toReal := by linarith
  have hrR0 : 0 < r.toReal := by linarith
  have hsum : (p⁻¹ + r⁻¹).toReal = 1 / p.toReal + 1 / r.toReal := by
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hr0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, one_div, one_div]
  by_cases hqt : q = ∞
  · subst hqt
    rw [ENNReal.inv_top, add_zero] at hpqr
    have hsum1 : 1 / p.toReal + 1 / r.toReal = 1 := by
      rw [← hsum, hpqr, ENNReal.toReal_one]
    have hp1 : 1 < p.toReal := by
      rcases eq_or_lt_of_le hpR with h | h
      · exfalso
        rw [← h, div_one] at hsum1
        have : 1 / r.toReal = 0 := by linarith
        rw [one_div, inv_eq_zero] at this
        exact hrR0.ne' this
      · exact h
    have hconj : p.toReal.HolderConjugate r.toReal := by
      rw [Real.holderConjugate_iff]
      exact ⟨hp1, by rw [← one_div, ← one_div]; exact hsum1⟩
    have h := eLpNorm_convolution_le_bilin_top μ L hk hf hconj
    rwa [ENNReal.ofReal_toReal hrt, ENNReal.ofReal_toReal hpt] at h
  · have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, ENNReal.inv_zero, add_top] at hpqr
      exact absurd hpqr (ne_of_lt (lt_of_le_of_lt (add_le_add hpinv hrinv) (by simp)))
    have hqR0 : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
    have hrel : 1 / p.toReal + 1 / r.toReal = 1 + 1 / q.toReal := by
      rw [← hsum, hpqr, ENNReal.toReal_add one_ne_top (ENNReal.inv_ne_top.mpr hq0),
        ENNReal.toReal_one, ENNReal.toReal_inv, one_div]
    have h := eLpNorm_convolution_le_bilin_of_real μ L hk hf hpR hrR hqR0 hrel
    rwa [ENNReal.ofReal_toReal hrt, ENNReal.ofReal_toReal hpt, ENNReal.ofReal_toReal hqt] at h
/-- **Young's inequality for complex-valued functions**: for `k, f : G → ℂ` and exponents
`p, r, q ∈ [1, ∞]` with `1/p + 1/r = 1 + 1/q`,
`‖k ⋆ f‖_{L^q} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`, where `(k ⋆ f)(x) = ∫ k(t) f(x − t) dt`. -/
theorem eLpNorm_convolution_mul_le {k f : G → ℂ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    eLpNorm (k ⋆[ContinuousLinearMap.mul ℝ ℂ, μ] f) q μ ≤ eLpNorm k r μ * eLpNorm f p μ := by
  refine (eLpNorm_convolution_le_bilin μ (ContinuousLinearMap.mul ℝ ℂ) hk hf hp hr hpqr).trans ?_
  have h1 : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ ENNReal.ofReal 1 :=
          ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
      _ = 1 := ENNReal.ofReal_one
  calc ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ * (eLpNorm k r μ * eLpNorm f p μ)
      ≤ 1 * (eLpNorm k r μ * eLpNorm f p μ) := by gcongr
    _ = eLpNorm k r μ * eLpNorm f p μ := one_mul _
/-- The complex convolution `∫ k(x − y) f(y) dy` in the "`x − y` in the kernel" form equals
Mathlib's `k ⋆[mul ℝ ℂ] f`. -/
theorem convolution_mul_apply (k f : G → ℂ) (x : G) :
    (k ⋆[ContinuousLinearMap.mul ℝ ℂ, μ] f) x = ∫ y, k (x - y) * f y ∂μ := by
  rw [convolution_def]
  show ∫ t, k t * f (x - t) ∂μ = _
  rw [← integral_sub_left_eq_self (fun t => k t * f (x - t)) μ x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show k (x - y) * f (x - (x - y)) = k (x - y) * f y
  rw [_root_.sub_sub_cancel]
/-- The `ℂ`-bilinear and `ℝ`-bilinear multiplication pairings define the same convolution. -/
theorem convolution_mulC_eq (k f : G → ℂ) :
    k ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] f = k ⋆[ContinuousLinearMap.mul ℝ ℂ, μ] f := by
  funext x
  rw [convolution_def, convolution_def]
  rfl
end YoungConvolution
end Library

/-! ### From `PDE/Background/MeasureTheory/YoungConvolutionInterpolation.lean` -/
namespace Library
open MeasureTheory ENNReal Filter
open scoped ENNReal Convolution
namespace YoungConvolution
section Linearity
variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] {ν : Measure G}
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁]
  [NormedAddCommGroup E₂] [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₁] [NormedSpace 𝕜 E₂]
  [NormedSpace 𝕜 E₃] [NormedSpace ℝ E₃] (L' : E₁ →L[𝕜] E₂ →L[𝕜] E₃)
end Linearity
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] (μ : Measure G) [μ.IsAddHaarMeasure]
variable {E F E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : E →L[ℝ] F →L[ℝ] E')
/-- `k ⋆[L] f` is a.e. strongly measurable for a.e. strongly measurable `k`, `f`. -/
theorem aestronglyMeasurable_convolution {k : G → E} {f : G → F} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (k ⋆[L, μ] f) μ := by
  have h := (hk.convolution_integrand L hf).integral_prod_right'
  refine h.congr (Eventually.of_forall fun x => ?_)
  rw [convolution_def]
/-- If `t ↦ ‖k t‖ ‖f (x − t)‖` is integrable, the convolution integral `∫ L (k t) (f (x − t)) dt`
converges. -/
theorem convolutionExistsAt_of_integrable_norm_mul {k : G → E} {f : G → F}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) {x : G}
    (h : Integrable (fun t => ‖k t‖ * ‖f (x - t)‖) μ) : ConvolutionExistsAt k f x L μ := by
  refine (h.const_mul ‖L‖).mono' (hk.convolution_integrand_snd L hf x)
    (Eventually.of_forall fun t => ?_)
  rw [← mul_assoc]
  exact L.le_opNorm₂ _ _
/-- For `k ∈ L^r`, `f ∈ L^p` with `1/p + 1/r = 1` (Hölder), the convolution integral converges at
*every* point. -/
theorem convolutionExistsAt_bilin_of_conjugate {k : G → E} {f : G → F} {p r : ℝ≥0∞}
    (hpr : p⁻¹ + r⁻¹ = 1) (hk : MemLp k r μ) (hf : MemLp f p μ) (x : G) :
    ConvolutionExistsAt k f x L μ := by
  refine convolutionExistsAt_of_integrable_norm_mul μ L hk.aestronglyMeasurable hf.aestronglyMeasurable ?_
  haveI : ENNReal.HolderTriple r p 1 := ⟨by rw [add_comm, hpr, inv_one]⟩
  have hfx : MemLp (fun t => ‖f (x - t)‖) p μ :=
    (hf.comp_measurePreserving (Measure.measurePreserving_sub_left μ x)).norm
  exact memLp_one_iff_integrable.mp (hk.norm.fun_mul hfx)
/-- For `k ∈ L^r`, `f ∈ L^p` with `p, r ∈ [1, ∞]`, `1/p + 1/r = 1 + 1/q`, the convolution integral
`∫ L (k t) (f (x − t)) dt` converges for a.e. `x`. -/
theorem ae_convolutionExistsAt_bilin {k : G → E} {f : G → F} {p r q : ℝ≥0∞} (hp : 1 ≤ p)
    (hr : 1 ≤ r) (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) (hk : MemLp k r μ) (hf : MemLp f p μ) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt k f x L μ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr).ne'
  have hpinv : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
  have hrinv : r⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hr
  by_cases hqt : q = ∞
  · -- conjugate exponents: the integral converges everywhere
    subst hqt
    rw [ENNReal.inv_top, add_zero] at hpqr
    exact Eventually.of_forall (convolutionExistsAt_bilin_of_conjugate μ L hpqr hk hf)
  -- `q < ∞` forces `p, r < ∞`
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, ENNReal.inv_zero, add_top] at hpqr
    exact absurd hpqr (ne_of_lt (lt_of_le_of_lt (add_le_add hpinv hrinv) (by simp)))
  have hpt : p ≠ ∞ := by
    intro h; rw [h, ENNReal.inv_top, zero_add] at hpqr
    have : 1 + q⁻¹ ≤ 1 := hpqr ▸ hrinv
    have h1 : q⁻¹ = 0 := by
      have := (ENNReal.add_le_add_iff_left one_ne_top).mp (this.trans (le_of_eq (add_zero _).symm))
      exact le_antisymm this zero_le
    exact hqt (ENNReal.inv_eq_zero.mp h1)
  have hrt : r ≠ ∞ := by
    intro h; rw [h, ENNReal.inv_top, add_zero] at hpqr
    have : 1 + q⁻¹ ≤ 1 := hpqr ▸ hpinv
    have h1 : q⁻¹ = 0 := by
      have := (ENNReal.add_le_add_iff_left one_ne_top).mp (this.trans (le_of_eq (add_zero _).symm))
      exact le_antisymm this zero_le
    exact hqt (ENNReal.inv_eq_zero.mp h1)
  have hpR : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp
  have hrR : 1 ≤ r.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hrt hr
  have hqR0 : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have hsum : (p⁻¹ + r⁻¹).toReal = 1 / p.toReal + 1 / r.toReal := by
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hr0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, one_div, one_div]
  have hrel : 1 / p.toReal + 1 / r.toReal = 1 + 1 / q.toReal := by
    rw [← hsum, hpqr, ENNReal.toReal_add one_ne_top (ENNReal.inv_ne_top.mpr hq0),
      ENNReal.toReal_one, ENNReal.toReal_inv, one_div]
  have hkr : ∫⁻ t, ‖k t‖ₑ ^ r.toReal ∂μ ≠ ∞ := by
    have := hk.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt hk.aestronglyMeasurable,
      ENNReal.rpow_lt_top_iff_of_pos (by positivity)] at this
    exact this.ne
  have hfp : ∫⁻ t, ‖f t‖ₑ ^ p.toReal ∂μ ≠ ∞ := by
    have := hf.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf.aestronglyMeasurable,
      ENNReal.rpow_lt_top_iff_of_pos (by positivity)] at this
    exact this.ne
  -- the real-valued statement for `‖k‖`, `‖f‖`
  have hae := ae_convolutionExistsAt μ (k := fun t => ‖k t‖) (f := fun t => ‖f t‖) hk.aestronglyMeasurable.norm
    hf.aestronglyMeasurable.norm hpR hrR hqR0 hrel (by simpa using hkr) (by simpa using hfp)
  filter_upwards [hae] with x hx
  refine convolutionExistsAt_of_integrable_norm_mul μ L hk.aestronglyMeasurable hf.aestronglyMeasurable ?_
  simpa [ConvolutionExistsAt, smul_eq_mul] using hx
/-- For `k ∈ L^r`, `f ∈ L^p` with `1/p + 1/r = 1 + 1/q`: `k ⋆[L] f ∈ L^q`. -/
theorem memLp_convolution_bilin {k : G → E} {f : G → F} {p r q : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) (hk : MemLp k r μ) (hf : MemLp f p μ) :
    MemLp (k ⋆[L, μ] f) q μ :=
  (eLpNorm_convolution_le_bilin μ L hk.aestronglyMeasurable hf.aestronglyMeasurable hp hr hpqr).trans_lt
    (ENNReal.mul_lt_top enorm_lt_top (ENNReal.mul_lt_top hk.eLpNorm_lt_top hf.eLpNorm_lt_top))

section Complex
end Complex
end YoungConvolution
end Library

/-! ### From `PDE/Background/MeasureTheory/ConvolutionAssocLp.lean` -/
namespace Library
open MeasureTheory ENNReal Filter
open scoped Convolution
namespace YoungConvolution
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] (μ : Measure G) [μ.IsAddHaarMeasure]
/-- For `k₂ ∈ L^r`, `f ∈ L^p` with `1/p + 1/r = 1`, the function `‖k₂‖ ⋆ ‖f‖` is essentially
bounded (Hölder's inequality). -/
theorem memLp_top_convolution_norm_of_conjugate {k₂ f : G → ℂ} {p r : ℝ≥0∞}
    (hpr : p⁻¹ + r⁻¹ = 1) (hk₂ : MemLp k₂ r μ) (hf : MemLp f p μ) :
    MemLp ((fun x => ‖k₂ x‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] fun x => ‖f x‖) ∞ μ := by
  have hp : 1 ≤ p := ENNReal.inv_le_one.mp (hpr ▸ le_self_add)
  have hr : 1 ≤ r := ENNReal.inv_le_one.mp (hpr ▸ le_add_self)
  exact memLp_convolution_bilin μ (ContinuousLinearMap.mul ℝ ℝ) hp hr
    (by rw [hpr, ENNReal.inv_top, add_zero]) hk₂.norm hf.norm
/-- The integrability condition of `convolution_assoc` for `k₁ ∈ L¹`, `k₂ ∈ L^r`, `f ∈ L^p`,
`1/p + 1/r = 1`: `‖k₁‖ ⋆ (‖k₂‖ ⋆ ‖f‖)` exists at every point. -/
theorem convolutionExistsAt_norm_convolution_norm {k₁ k₂ f : G → ℂ} {p r : ℝ≥0∞}
    (hpr : p⁻¹ + r⁻¹ = 1) (hk₁ : Integrable k₁ μ) (hk₂ : MemLp k₂ r μ) (hf : MemLp f p μ)
    (x₀ : G) :
    ConvolutionExistsAt (fun x => ‖k₁ x‖)
      ((fun x => ‖k₂ x‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] fun x => ‖f x‖) x₀
      (ContinuousLinearMap.mul ℝ ℝ) μ := by
  have hh := memLp_top_convolution_norm_of_conjugate μ hpr hk₂ hf
  have hh' := hh.comp_measurePreserving (Measure.measurePreserving_sub_left μ x₀)
  exact hk₁.norm.mul_of_top_left hh'
/-- **Associativity of the convolution** for `k₁ ∈ L¹`, `k₂ ∈ L^r`, `f ∈ L^p` with
`1/p + 1/r = 1` (`p, r ∈ [1, ∞]`): `((k₁ ⋆ k₂) ⋆ f)(x₀) = (k₁ ⋆ (k₂ ⋆ f))(x₀)` for every `x₀`,
with the `ℝ`-bilinear multiplication pairing. -/
theorem convolution_assoc_of_memLp {k₁ k₂ f : G → ℂ} {p r : ℝ≥0∞} (hpr : p⁻¹ + r⁻¹ = 1)
    (hk₁ : Integrable k₁ μ) (hk₂ : MemLp k₂ r μ) (hf : MemLp f p μ) (x₀ : G) :
    ((k₁ ⋆[ContinuousLinearMap.mul ℝ ℂ, μ] k₂) ⋆[ContinuousLinearMap.mul ℝ ℂ, μ] f) x₀ =
      (k₁ ⋆[ContinuousLinearMap.mul ℝ ℂ, μ]
        (k₂ ⋆[ContinuousLinearMap.mul ℝ ℂ, μ] f)) x₀ := by
  have hr : 1 ≤ r := ENNReal.inv_le_one.mp (hpr ▸ le_add_self)
  refine convolution_assoc (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ)
    (fun x y z => mul_assoc x y z) hk₁.aestronglyMeasurable hk₂.aestronglyMeasurable hf.aestronglyMeasurable ?_ ?_
    (convolutionExistsAt_norm_convolution_norm μ hpr hk₁ hk₂ hf x₀)
  · exact ae_convolutionExistsAt_bilin μ (ContinuousLinearMap.mul ℝ ℂ) (p := r) (r := 1) (q := r)
      hr le_rfl (by rw [inv_one, add_comm]) (memLp_one_iff_integrable.mpr hk₁) hk₂
  · exact Eventually.of_forall fun x =>
      convolutionExistsAt_bilin_of_conjugate μ (ContinuousLinearMap.mul ℝ ℝ) hpr hk₂.norm hf.norm x
/-- **Associativity of the convolution** for `k₁ ∈ L¹`, `k₂ ∈ L^r`, `f ∈ L^p` with
`1/p + 1/r = 1`, with Mathlib's `ℂ`-bilinear pairing `mul ℂ ℂ`. -/
theorem convolution_assoc_mulC_of_memLp {k₁ k₂ f : G → ℂ} {p r : ℝ≥0∞} (hpr : p⁻¹ + r⁻¹ = 1)
    (hk₁ : Integrable k₁ μ) (hk₂ : MemLp k₂ r μ) (hf : MemLp f p μ) :
    (k₁ ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] k₂) ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] f =
      k₁ ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] (k₂ ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] f) := by
  funext x₀
  rw [convolution_mulC_eq, convolution_mulC_eq, convolution_mulC_eq, convolution_mulC_eq]
  exact convolution_assoc_of_memLp μ hpr hk₁ hk₂ hf x₀
end YoungConvolution
end Library

end

namespace Library

namespace Inequalities

end Inequalities

end Library

namespace Library

open MeasureTheory

namespace Inequalities

end Inequalities

end Library
