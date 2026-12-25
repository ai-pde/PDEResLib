import PDE.FunctionSpaces.SobolevSpace.HkSpaces

/-!
# Weak derivatives as continuous linear maps `W^{k,p}(U) →L[ℝ] Lᵖ(U)`

For `n ≤ k` and a multi-index `s : Fin n → Fin d`, the map `f ↦ Dˢf ∈ Lᵖ(U)`
(`WkpU.derivtoLp f n hn s`) is linear (`WkpU.derivtoLp_add`, `WkpU.derivtoLp_const_smul`) and
non-expansive (`WkpU.norm_derivtoLp_le`); we package it as the continuous linear map
`WkpU.derivtoLpCLM n hn s` (operator norm `≤ 1`). This is the natural interface for
differential operators `W^{k,p}(U) → Lᵖ(U)` such as `w ↦ w'' − w`.
-/

open MeasureTheory
open scoped ENNReal

namespace Sobolev

/-- `((1 : ℕ+) : ℕ) ≤ 1`, as a term of exactly this type (so that `WkpU.weakDeriv u 1 pnat_one_le_one s`
is type-correct at reducible transparency; `le_rfl` elaborates to the type `↑1 ≤ ↑1`, which
breaks `rw`/`simp` keyed matching in downstream goals). -/
theorem pnat_one_le_one : ((1 : ℕ+) : ℕ) ≤ 1 := le_rfl

/-- `((2 : ℕ+) : ℕ) ≤ 2`, as a term of exactly this type (see `pnat_one_le_one`). -/
theorem pnat_two_le_two : ((2 : ℕ+) : ℕ) ≤ 2 := le_rfl

/-- `((1 : ℕ+) : ℕ) ≤ 2`, as a term of exactly this type (see `pnat_one_le_one`). -/
theorem pnat_one_le_two : ((1 : ℕ+) : ℕ) ≤ 2 := by norm_num

variable {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- The `Lᵖ` class of the weak derivative is a.e. the weak derivative. -/
theorem WkpU.coeFn_derivtoLp (f : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    (WkpU.derivtoLp f n hn s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (WkpU.weakDeriv f n hn s : (Fin d → ℝ) → ℝ) :=
  (WkpU.weakDeriv_memLp f n hn s).coeFn_toLp

/-- The `Lᵖ` class of the underlying function is a.e. the underlying function. -/
theorem WkpU.coeFn_toLp (f : WkpU d k p U hU) :
    (WkpU.toLp f : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] (f : (Fin d → ℝ) → ℝ) :=
  (WkpU.memLp f).coeFn_toLp

theorem WkpU.derivtoLp_const_smul (c : ℝ) (f : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k)
    (s : Fin n → Fin d) :
    WkpU.derivtoLp (c • f) n hn s = c • WkpU.derivtoLp f n hn s := by
  apply Lp.ext
  refine (WkpU.coeFn_derivtoLp (c • f) n hn s).trans ?_
  refine (WkpU.weakDeriv_smul c f n hn s).trans ?_
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c (WkpU.derivtoLp f n hn s)).symm
  filter_upwards [WkpU.coeFn_derivtoLp f n hn s] with x hx
  simp only [Pi.smul_apply, hx]

variable [Fact (1 ≤ p)]

theorem WkpU.derivtoLp_add (f g : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    WkpU.derivtoLp (f + g) n hn s = WkpU.derivtoLp f n hn s + WkpU.derivtoLp g n hn s := by
  have h := WkpU.derivToLp_sub (f + g) g n hn s
  rw [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

/-- `f ↦ Dˢf ∈ Lᵖ(U)` as a linear map. -/
noncomputable def WkpU.derivtoLpₗ (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    WkpU d k p U hU →ₗ[ℝ] Lp ℝ p (μU d U) where
  toFun f := WkpU.derivtoLp f n hn s
  map_add' f g := WkpU.derivtoLp_add f g n hn s
  map_smul' c f := WkpU.derivtoLp_const_smul c f n hn s

/-- `f ↦ Dˢf ∈ Lᵖ(U)` as a continuous linear map of operator norm `≤ 1`. -/
noncomputable def WkpU.derivtoLpCLM (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    WkpU d k p U hU →L[ℝ] Lp ℝ p (μU d U) :=
  LinearMap.mkContinuous (WkpU.derivtoLpₗ n hn s) 1 fun f => by
    rw [one_mul]; exact WkpU.norm_derivtoLp_le f n hn s

@[simp] theorem WkpU.derivtoLpCLM_apply (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d)
    (f : WkpU d k p U hU) :
    WkpU.derivtoLpCLM n hn s f = WkpU.derivtoLp f n hn s := rfl

theorem WkpU.norm_derivtoLpCLM_le (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    ‖(WkpU.derivtoLpCLM n hn s : WkpU d k p U hU →L[ℝ] Lp ℝ p (μU d U))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end Sobolev
