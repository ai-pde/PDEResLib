import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Symbols.Examples
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# Smoothing symbols and asymptotic sums

A symbol is smoothing if it has every order. For symbols `aⱼ` whose orders `mⱼ` decrease to `−∞`
this file constructs a symbol `a` with `a − ∑_{j < N} aⱼ` of order `m_N` for every `N`. The symbol
`a` is unique up to smoothing symbols.

## Main definitions

* `IsSmoothingSymbol a`: `a` is a symbol of type `(1, 0)` of every order, `a ∈ S^{−∞}`.
* `IsAsymptoticSum ρ δ m a b`: `b ∼ ∑ⱼ aⱼ`, that is `b − ∑_{j < N} aⱼ` has order `m_N` for every
  `N`.
* `highFreqCutoff ε`: a smooth function of `ξ` that vanishes for `ε ‖ξ‖ ≤ 1` and is `1` for
  `ε ‖ξ‖ ≥ 2`.

## Main results

* `exists_isAsymptoticSum`: **asymptotic summation**.
* `IsAsymptoticSum.isSmoothingSymbol_sub`: two asymptotic sums of the same symbols differ by a
  smoothing symbol.

## Implementation notes

The sum is `∑ⱼ φ(εⱼ ξ) aⱼ(x, ξ)` with the cutoff `φ` and numbers `εⱼ` that tend to `0` fast. The
functions `ε⁻¹ φ(ε ξ)` are uniformly bounded in the symbols of order `1`, so that the derivatives up
to the order `j` of `φ(εⱼ ξ) aⱼ` are at most `2^{−j}` in the symbols of order `mⱼ + 1`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Proposition 18.1.3.
-/

open Filter
open scoped ContDiff SchwartzMap Topology

noncomputable section

namespace PDEResLib

/-! ### Two lemmas on symbol bounds -/

section Bounds

variable {ι X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {w : X → ℝ} {p : X → Seminorm ℝ X}

/-- A function that agrees near every point with a member of a family with symbol bounds has the
same symbol bounds. -/
theorem HasSymbolBounds.of_eventuallyEq {f : ι → X → F} (hf : HasSymbolBounds w p f) {g : X → F}
    (hg : ∀ x, ∃ i, g =ᶠ[𝓝 x] f i) : HasSymbolBounds w p fun _ : Unit ↦ g := by
  refine ⟨fun _ ↦ contDiff_iff_contDiffAt.2 fun x ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hg x
    exact (hf.contDiff i).contDiffAt.congr_of_eventuallyEq hi
  · obtain ⟨C, hC⟩ := hf.bound n
    refine ⟨C, fun _ x v ↦ ?_⟩
    obtain ⟨i, hi⟩ := hg x
    rw [(hi.iteratedFDeriv ℝ n).eq_of_nhds]
    exact hC i x v

/-- The partial sums of functions `bⱼ` have uniform symbol bounds, if the constants for the
derivatives up to the order `j` of `bⱼ` are at most `2^{−j}`. -/
theorem HasSymbolBounds.partialSums {b : ℕ → X → F} (hw : ∀ x, 0 ≤ w x)
    (hb : ∀ j, HasSymbolBounds w p fun _ : Unit ↦ b j)
    (hsmall : ∀ j, ∀ n ≤ j, ∀ x, ∀ v : Fin n → X,
      ‖iteratedFDeriv ℝ n (b j) x v‖ ≤ (1 / 2 : ℝ) ^ j * w x * ∏ i, p x (v i)) :
    HasSymbolBounds w p fun K : ℕ ↦ fun x ↦ ∑ j ∈ Finset.range K, b j x := by
  refine ⟨fun K ↦ ContDiff.sum fun j _ ↦ (hb j).contDiff (), fun n ↦ ?_⟩
  choose C hC using fun j ↦ (hb j).bound n
  have hs : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j := summable_geometric_two
  refine ⟨∑ j ∈ Finset.range n, |C j| + ∑' j : ℕ, (1 / 2 : ℝ) ^ j, fun K x v ↦ ?_⟩
  have hP : 0 ≤ w x * ∏ i, p x (v i) :=
    mul_nonneg (hw x) (Finset.prod_nonneg fun i _ ↦ apply_nonneg _ _)
  let c : ℕ → ℝ := fun j ↦ (if j < n then |C j| else 0) + (1 / 2 : ℝ) ^ j
  have hc (j) : ‖iteratedFDeriv ℝ n (b j) x v‖ ≤ c j * (w x * ∏ i, p x (v i)) := by
    by_cases hj : j < n
    · refine (hC j () x v).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hP
      simp only [c, hj, ite_true]
      linarith [le_abs_self (C j), show (0 : ℝ) ≤ (1 / 2) ^ j by positivity]
    · refine (hsmall j n (not_lt.1 hj) x v).trans_eq ?_
      simp only [c, hj, ite_false, zero_add, mul_assoc]
  rw [iteratedFDeriv_fun_sum_apply fun j _ ↦
    ((hb j).contDiff ()).contDiffAt.of_le (by exact_mod_cast le_top), sum_apply]
  calc ‖∑ j ∈ Finset.range K, iteratedFDeriv ℝ n (b j) x v‖
      ≤ ∑ j ∈ Finset.range K, c j * (w x * ∏ i, p x (v i)) :=
        norm_sum_le_of_le _ fun j _ ↦ hc j
    _ = (∑ j ∈ Finset.range K, c j) * (w x * ∏ i, p x (v i)) := (Finset.sum_mul ..).symm
    _ ≤ (∑ j ∈ Finset.range n, |C j| + ∑' j : ℕ, (1 / 2 : ℝ) ^ j)
        * (w x * ∏ i, p x (v i)) := by
      refine mul_le_mul_of_nonneg_right ?_ hP
      rw [Finset.sum_add_distrib]
      refine add_le_add ?_ (hs.sum_le_tsum _ fun j _ ↦ by positivity)
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ abs_nonneg _
      exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
    _ = _ := (mul_assoc _ _ _).symm

end Bounds

/-! ### Cutoffs to high frequencies -/

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth function that is `1` on the ball of radius `1` and vanishes outside the ball of radius
`2`. -/
private def lowBump (E : Type*) [NormedAddCommGroup E] : ContDiffBump (0 : E) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- **The cutoff to high frequencies**: a smooth function of `ξ` that vanishes for `ε ‖ξ‖ ≤ 1` and
is `1` for `ε ‖ξ‖ ≥ 2`. -/
def highFreqCutoff (ε : ℝ) (ξ : E) : ℝ := 1 - lowBump E (ε • ξ)

/-- The cutoff vanishes at low frequencies. -/
theorem highFreqCutoff_eq_zero {ε : ℝ} {ξ : E} (h : ‖ε • ξ‖ ≤ 1) : highFreqCutoff ε ξ = 0 := by
  rw [highFreqCutoff, (lowBump E).one_of_mem_closedBall (mem_closedBall_zero_iff.2 h), sub_self]

/-- The cutoff is `1` at high frequencies. -/
theorem highFreqCutoff_eq_one {ε : ℝ} {ξ : E} (h : 2 ≤ ‖ε • ξ‖) : highFreqCutoff ε ξ = 1 := by
  rw [highFreqCutoff, (lowBump E).zero_of_le_dist (by rwa [dist_zero_right]), sub_zero]

/-- The cutoff is at most `1`. -/
theorem highFreqCutoff_le_one (ε : ℝ) (ξ : E) : highFreqCutoff ε ξ ≤ 1 :=
  sub_le_self _ (lowBump E).nonneg

/-- The functions `ε⁻¹ φ(ε ξ)` with `0 < ε ≤ 1` are uniformly bounded in the symbols of order
`1`. -/
theorem hasSymbolBounds_highFreqCutoff :
    HasSymbolBounds (fun ξ : E ↦ bracket ξ) bracketSeminorm
      fun (ε : Set.Ioc (0 : ℝ) 1) ξ ↦ ε.val⁻¹ * highFreqCutoff ε.val ξ := by
  let φ : E → ℝ := fun η ↦ 1 - lowBump E η
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.sub (lowBump E).contDiff
  have hcut (ε : ℝ) : (fun ξ : E ↦ highFreqCutoff ε ξ)
      = φ ∘ (ε • ContinuousLinearMap.id ℝ E) := rfl
  have hsm (ε : ℝ) : ContDiff ℝ ∞ fun ξ : E ↦ highFreqCutoff ε ξ :=
    hφ.comp (ε • ContinuousLinearMap.id ℝ E).contDiff
  refine ⟨fun ε ↦ contDiff_const.mul (hsm _), fun n ↦ ?_⟩
  -- The derivatives of `φ` are bounded.
  obtain ⟨C, hC⟩ : ∃ C, ∀ η, ‖iteratedFDeriv ℝ n φ η‖ ≤ C := by
    obtain ⟨C, hC⟩ := ((lowBump E).hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) n
      ).exists_bound_of_continuous ((lowBump E).contDiff.continuous_iteratedFDeriv (m := n)
        (n := ∞) (by exact_mod_cast le_top))
    refine ⟨1 + C, fun η ↦ ?_⟩
    have h1 : iteratedFDeriv ℝ n φ η
        = iteratedFDeriv ℝ n (fun _ ↦ (1 : ℝ)) η - iteratedFDeriv ℝ n (lowBump E) η :=
      iteratedFDeriv_sub_apply contDiffAt_const (lowBump E).contDiffAt
    have h2 : ‖iteratedFDeriv ℝ n (fun _ : E ↦ (1 : ℝ)) η‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · simp [iteratedFDeriv_const_of_ne hn.ne']
    rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add h2 (hC η))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C * 4 ^ n, fun ε ξ v ↦ ?_⟩
  obtain ⟨ε, hε0, hε1⟩ := ε
  have hb := bracket_pos ξ
  have hP : 0 ≤ C * 4 ^ n * bracket ξ * ∏ i, bracketSeminorm ξ (v i) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ apply_nonneg _ _)
  -- The derivative in terms of the derivative of `φ`.
  have h1 : iteratedFDeriv ℝ n (fun ξ : E ↦ ε⁻¹ * highFreqCutoff ε ξ) ξ v
      = ε⁻¹ * iteratedFDeriv ℝ n φ (ε • ξ) fun i ↦ ε • v i := by
    have h2 := congrArg (fun T ↦ T v) (iteratedFDeriv_const_smul_apply' (a := ε⁻¹)
      ((hsm ε).contDiffAt (x := ξ).of_le (m := n) (by exact_mod_cast le_top)))
    have h3 := congrArg (fun T ↦ T v) ((ε • ContinuousLinearMap.id ℝ E).iteratedFDeriv_comp_right
      hφ ξ (i := n) (by exact_mod_cast le_top))
    refine h2.trans ?_
    rw [hcut, smul_apply, smul_eq_mul]
    exact congrArg (ε⁻¹ * ·) h3
  change ‖iteratedFDeriv ℝ n (fun ξ : E ↦ ε⁻¹ * highFreqCutoff ε ξ) ξ v‖ ≤ _
  rw [h1]
  have hεξ : ‖ε • ξ‖ = ε * ‖ξ‖ := by rw [norm_smul, Real.norm_of_nonneg hε0.le]
  rcases lt_or_ge ‖ε • ξ‖ 1 with hlow | hlow
  · -- At low frequencies the function vanishes.
    have h2 : φ =ᶠ[𝓝 (ε • ξ)] fun _ ↦ 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlow)] with η hη
      have h3 := (lowBump E).one_of_mem_closedBall (Metric.ball_subset_closedBall hη)
      simp only [φ, h3, sub_self]
    rw [(h2.iteratedFDeriv ℝ n).eq_of_nhds]
    simpa [show (fun _ : E ↦ (0 : ℝ)) = 0 from rfl] using hP
  have hξ1 : 1 ≤ ‖ξ‖ := by
    rw [hεξ] at hlow
    nlinarith [norm_nonneg ξ]
  have hinv : ε⁻¹ ≤ bracket ξ := by
    refine le_trans ?_ (norm_le_bracket ξ)
    rw [inv_le_iff_one_le_mul₀ hε0, mul_comm]
    exact hεξ ▸ hlow
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h2 := (iteratedFDeriv ℝ 0 φ (ε • ξ)).le_opNorm fun i ↦ ε • v i
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hε0.le)]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero] at h2 ⊢
    rw [mul_comm C]
    exact mul_le_mul hinv (h2.trans (hC _)) (norm_nonneg _) hb.le
  rcases lt_or_ge 2 ‖ε • ξ‖ with hhigh | hhigh
  · -- At high frequencies the function is constant.
    have h2 : φ =ᶠ[𝓝 (ε • ξ)] fun _ ↦ 1 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hhigh)] with η hη
      have h3 := (lowBump E).zero_of_le_dist (x := η) (by rw [dist_zero_right]; exact hη.le)
      simp only [φ, h3, sub_zero]
    rw [(h2.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_const_of_ne hn.ne']
    simpa using hP
  · have h4 : ε ≤ 4 * (bracket ξ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hb]
      have h5 := bracket_le_one_add ξ
      rw [hεξ] at hhigh
      nlinarith
    have h5 (i) : ‖ε • v i‖ ≤ 4 * bracketSeminorm ξ (v i) := by
      rw [norm_smul, Real.norm_of_nonneg hε0.le, bracketSeminorm_apply, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hε0.le)]
    calc ε⁻¹ * ‖iteratedFDeriv ℝ n φ (ε • ξ) fun i ↦ ε • v i‖
        ≤ bracket ξ * (C * ∏ i, 4 * bracketSeminorm ξ (v i)) := by
          refine mul_le_mul hinv (((iteratedFDeriv ℝ n φ (ε • ξ)).le_opNorm _).trans ?_)
            (norm_nonneg _) hb.le
          exact mul_le_mul (hC _) (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ h5 i)
            (Finset.prod_nonneg fun i _ ↦ norm_nonneg _) hC0
      _ = C * 4 ^ n * bracket ξ * ∏ i, bracketSeminorm ξ (v i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ δ m : ℝ} {a : E × E → F}

/-- The functions `ε⁻¹ φ(ε ξ) a(x, ξ)` with `0 < ε ≤ 1` are uniformly bounded in the symbols of
order `m + 1`, if `a` has order `m`. -/
theorem IsSymbol.isSymbolFamily_highFreqCutoff (ha : IsSymbol ρ δ m a) (hρ : ρ ≤ 1) :
    IsSymbolFamily ρ δ (m + 1)
      fun (ε : Set.Ioc (0 : ℝ) 1) z ↦ (ε.val⁻¹ * highFreqCutoff ε.val z.2) • a z := by
  have h1 : IsSymbolFamily ρ δ 1
      fun (ε : Set.Ioc (0 : ℝ) 1) (z : E × E) ↦ ε.val⁻¹ * highFreqCutoff ε.val z.2 := by
    refine hasSymbolBounds_highFreqCutoff.comp_clm (fun ξ ↦ (bracket_pos ξ).le)
      (fun _ ↦ ContinuousLinearMap.snd ℝ E E) (A := 1) (fun _ z ↦ by simp) zero_le_one
      fun _ z v ↦ ?_
    rw [one_mul, symbolSeminorm_apply, bracketSeminorm_apply, ContinuousLinearMap.coe_snd']
    have h2 : (bracket z.2)⁻¹ ≤ bracket z.2 ^ (-ρ) := by
      rw [← Real.rpow_neg_one]
      exact bracket_rpow_mono (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg v.2)
    have h4 := mul_nonneg (bracket_rpow_nonneg z.2 δ) (norm_nonneg v.1)
    linarith
  refine (h1.bilinear (ContinuousLinearMap.lsmul ℝ ℝ)
    ((isSymbol_iff_family.1 ha).reindex fun _ ↦ ()) (fun z ↦ bracket_rpow_nonneg _ _)
    fun z ↦ bracket_rpow_nonneg _ _).mono_weight (fun z ↦ mul_nonneg (bracket_rpow_nonneg _ _)
      (bracket_rpow_nonneg _ _)) (A := 1) fun z ↦ ?_
  rw [one_mul, ← Real.rpow_add (bracket_pos _), add_comm]

/-- The function `(1 − φ(ε ξ)) a(x, ξ)` is a symbol of every order. -/
theorem IsSymbol.sub_highFreqCutoff (ha : IsSymbol ρ δ m a) (hρ : ρ ≤ 1) (hδ : 0 ≤ δ) {ε : ℝ}
    (hε : 0 < ε) (r : ℝ) :
    IsSymbol ρ δ r fun z ↦ a z - highFreqCutoff ε z.2 • a z := by
  have h1 : HasCompactSupport fun ξ : E ↦ lowBump E (ε • ξ) :=
    (lowBump E).hasCompactSupport.comp_smul hε.ne'
  have h2 : ContDiff ℝ ∞ fun ξ : E ↦ lowBump E (ε • ξ) :=
    (lowBump E).contDiff.comp (contDiff_const_smul ε)
  have h3 := (((h1.toSchwartzMap h2).isSymbol_snd (r - m)).of_type_le hρ hδ).bilinear
    (ContinuousLinearMap.lsmul ℝ ℝ) ha
  rw [sub_add_cancel] at h3
  convert h3 using 2 with z
  change _ = lowBump E (ε • z.2) • a z
  rw [highFreqCutoff, sub_smul, one_smul, sub_sub_cancel]

/-- The function `φ(ε ξ) a(x, ξ)` is a symbol of the same order. -/
theorem IsSymbol.highFreqCutoff_smul (ha : IsSymbol ρ δ m a) (hρ : ρ ≤ 1) (hδ : 0 ≤ δ) {ε : ℝ}
    (hε : 0 < ε) : IsSymbol ρ δ m fun z ↦ highFreqCutoff ε z.2 • a z := by
  simpa using ha.sub (ha.sub_highFreqCutoff hρ hδ hε m)

end Cutoff

/-! ### Smoothing symbols and asymptotic sums -/

section Sum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ δ : ℝ} {m : ℕ → ℝ} {a : ℕ → E × E → F}

/-- **Smoothing symbols**: `a ∈ S^{−∞}` if `a` is a symbol of type `(1, 0)` of every order. -/
def IsSmoothingSymbol (a : E × E → F) : Prop := ∀ r : ℝ, IsSymbol 1 0 r a

/-- `b` is an **asymptotic sum** of the symbols `aⱼ` of the orders `mⱼ`: the difference
`b − ∑_{j < N} aⱼ` has order `m_N` for every `N`. -/
def IsAsymptoticSum (ρ δ : ℝ) (m : ℕ → ℝ) (a : ℕ → E × E → F) (b : E × E → F) : Prop :=
  ∀ N, IsSymbol ρ δ (m N) fun z ↦ b z - ∑ j ∈ Finset.range N, a j z

/-- An asymptotic sum has the order of the first term. -/
theorem IsAsymptoticSum.isSymbol {b : E × E → F} (h : IsAsymptoticSum ρ δ m a b) :
    IsSymbol ρ δ (m 0) b := by
  simpa using h 0

/-- Two asymptotic sums of the same symbols differ by a smoothing symbol. -/
theorem IsAsymptoticSum.isSmoothingSymbol_sub {b b' : E × E → F} (h : IsAsymptoticSum 1 0 m a b)
    (h' : IsAsymptoticSum 1 0 m a b') (hm : Tendsto m atTop atBot) :
    IsSmoothingSymbol fun z ↦ b z - b' z := by
  intro r
  obtain ⟨N, hN⟩ := (hm.eventually (eventually_le_atBot r)).exists
  simpa using ((h N).sub (h' N)).mono hN

variable [FiniteDimensional ℝ E]

/-- **Asymptotic summation**: for symbols `aⱼ` whose orders `mⱼ` decrease to `−∞` there is a symbol
`b ∼ ∑ⱼ aⱼ`. -/
theorem exists_isAsymptoticSum (hρ : ρ ≤ 1) (hδ : 0 ≤ δ) (hm : Antitone m)
    (hm' : Tendsto m atTop atBot) (ha : ∀ j, IsSymbol ρ δ (m j) (a j)) :
    ∃ b : E × E → F, IsAsymptoticSum ρ δ m a b := by
  -- The choice of the numbers `εⱼ`.
  choose C hC1 hC using fun j ↦ ((ha j).isSymbolFamily_highFreqCutoff hρ).exists_bound
    (fun z ↦ bracket_rpow_nonneg _ _) j
  let ε : ℕ → ℝ := fun j ↦ (1 / 2) ^ j * (C j)⁻¹
  have hC0 (j) : 0 < C j := zero_lt_one.trans_le (hC1 j)
  have hε0 (j) : 0 < ε j := mul_pos (by positivity) (inv_pos.2 (hC0 j))
  have hε (j) : ε j ≤ (1 / 2) ^ j :=
    mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (hC1 j))
  have hε1 (j) : ε j ≤ 1 := (hε j).trans (pow_le_one₀ (by norm_num) (by norm_num))
  let b : ℕ → E × E → F := fun j z ↦ highFreqCutoff (ε j) z.2 • a j z
  have hb (j) : IsSymbol ρ δ (m j) (b j) := (ha j).highFreqCutoff_smul hρ hδ (hε0 j)
  have hsmall (j n) (hn : n ≤ j) (z : E × E) (v : Fin n → E × E) :
      ‖iteratedFDeriv ℝ n (b j) z v‖
        ≤ (1 / 2 : ℝ) ^ j * bracket z.2 ^ (m j + 1) * ∏ i, symbolSeminorm ρ δ z (v i) := by
    let ε' : Set.Ioc (0 : ℝ) 1 := ⟨ε j, hε0 j, hε1 j⟩
    have h1 : b j = fun y ↦ ε j • ((ε'.val⁻¹ * highFreqCutoff ε'.val y.2) • a j y) := by
      ext y
      change highFreqCutoff (ε j) y.2 • a j y
        = ε j • (((ε j)⁻¹ * highFreqCutoff (ε j) y.2) • a j y)
      rw [smul_smul, mul_inv_cancel_left₀ (hε0 j).ne']
    have h2 := ((ha j).isSymbolFamily_highFreqCutoff hρ).contDiff ε'
    have h3 := congrArg (fun T ↦ T v) (iteratedFDeriv_const_smul_apply' (a := ε j)
      ((h2.contDiffAt (x := z)).of_le (m := n) (by exact_mod_cast le_top)))
    rw [h1, h3, smul_apply, norm_smul, Real.norm_of_nonneg (hε0 j).le]
    refine (mul_le_mul_of_nonneg_left (hC j n hn ε' z v) (hε0 j).le).trans_eq ?_
    simp only [ε]
    field_simp [(hC0 j).ne']
  -- Near every point only finitely many terms are nonzero.
  have hfin (z : E × E) : ∃ J, ∀ᶠ y in 𝓝 z, ∀ j ≥ J, b j y = 0 := by
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < (‖z.2‖ + 1)⁻¹ by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨J, ?_⟩
    have h1 : ∀ᶠ y : E × E in 𝓝 z, ‖y.2‖ < ‖z.2‖ + 1 :=
      (continuous_norm.comp continuous_snd).continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [h1] with y hy j hj
    have h2 : ‖ε j • y.2‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (hε0 j).le]
      calc ε j * ‖y.2‖ ≤ (‖z.2‖ + 1)⁻¹ * (‖z.2‖ + 1) := by
            refine mul_le_mul (((hε j).trans ?_).trans hJ.le) hy.le (norm_nonneg _) (by positivity)
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
        _ = 1 := inv_mul_cancel₀ (by positivity)
    simp only [b, highFreqCutoff_eq_zero h2, zero_smul]
  have hsum (z : E × E) : Summable fun j ↦ b j z := by
    obtain ⟨J, hJ⟩ := hfin z
    refine summable_of_ne_finset_zero (s := Finset.range J) fun j hj ↦ ?_
    exact hJ.self_of_nhds j (not_lt.1 fun h ↦ hj (Finset.mem_range.2 h))
  -- The tails of the sum.
  have htail (M : ℕ) : IsSymbol ρ δ (m M + 1) fun z ↦ ∑' j, b (j + M) z := by
    have hw (z : E × E) : 0 ≤ bracket z.2 ^ (m M + 1) := bracket_rpow_nonneg _ _
    have h1 := HasSymbolBounds.partialSums (b := fun j ↦ b (j + M)) (p := symbolSeminorm ρ δ) hw
      (fun j ↦ isSymbol_iff_family.1 ((hb (j + M)).mono
        ((hm (Nat.le_add_left M j)).trans (by linarith)))) fun j n hn z v ↦ by
          refine (hsmall (j + M) n (hn.trans (Nat.le_add_right j M)) z v).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ ↦ apply_nonneg _ _)
          refine mul_le_mul ?_ (bracket_rpow_mono ?_) (bracket_rpow_nonneg _ _) (by positivity)
          · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right j M)
          · linarith [hm (Nat.le_add_left M j)]
    refine isSymbol_iff_family.2 (h1.of_eventuallyEq fun z ↦ ?_)
    obtain ⟨J, hJ⟩ := hfin z
    refine ⟨J, hJ.mono fun y hy ↦ ?_⟩
    exact tsum_eq_sum fun j hj ↦
      hy (j + M) ((not_lt.1 fun h ↦ hj (Finset.mem_range.2 h)).trans (Nat.le_add_right j M))
  refine ⟨fun z ↦ ∑' j, b j z, fun N ↦ ?_⟩
  obtain ⟨M, hMN, hM⟩ : ∃ M, N ≤ M ∧ m M + 1 ≤ m N := by
    obtain ⟨M, h1, h2⟩ := ((eventually_ge_atTop N).and
      (hm'.eventually (eventually_le_atBot (m N - 1)))).exists
    exact ⟨M, h1, by linarith⟩
  have h1 : IsSymbol ρ δ (m N) fun z ↦ ∑ j ∈ Finset.range M, (a j z - b j z) :=
    IsSymbol.sum fun j _ ↦ (ha j).sub_highFreqCutoff hρ hδ (hε0 j) (m N)
  have h2 : IsSymbol ρ δ (m N) fun z ↦ ∑ j ∈ Finset.Ico N M, a j z :=
    IsSymbol.sum fun j hj ↦ (ha j).mono (hm (Finset.mem_Ico.1 hj).1)
  convert (((htail M).mono hM).sub h1).add h2 using 2 with z
  change ∑' j, b j z - _ = _
  rw [← (hsum z).sum_add_tsum_nat_add M, Finset.sum_sub_distrib,
    ← Finset.sum_range_add_sum_Ico (fun j ↦ a j z) hMN]
  generalize ∑' j, b (j + M) z = t
  abel

end Sum

end PDEResLib
