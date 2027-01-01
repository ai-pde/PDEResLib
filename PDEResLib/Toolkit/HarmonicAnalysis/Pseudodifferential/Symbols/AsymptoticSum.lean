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
  let c : ℕ → ℝ := fun j ↦ (if j < n then |C j| else 0) + (1 / 2 : ℝ) ^ j
  have hc0 (j) : 0 ≤ c j := by positivity
  have hcs : Summable c := (summable_of_ne_finset_zero (s := Finset.range n)
    (by simp +contextual)).add summable_geometric_two
  refine ⟨∑' j, c j, fun K x v ↦ ?_⟩
  have hP : 0 ≤ w x * ∏ i, p x (v i) :=
    mul_nonneg (hw x) (Finset.prod_nonneg fun i _ ↦ apply_nonneg _ _)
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
    _ ≤ (∑' j, c j) * (w x * ∏ i, p x (v i)) :=
        mul_le_mul_of_nonneg_right (hcs.sum_le_tsum _ fun j _ ↦ hc0 j) hP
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

/-- For every `R` there is a cutoff at high frequencies that vanishes on the closed ball of
radius `R`. -/
theorem exists_highFreqCutoff_eq_zero (R : ℝ) :
    ∃ ε > 0, ∀ ξ : E, ‖ξ‖ ≤ R → highFreqCutoff ε ξ = 0 := by
  have hR : 0 < max R 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨(max R 1)⁻¹, inv_pos.2 hR, fun ξ hξ ↦ highFreqCutoff_eq_zero ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hR).le, inv_mul_le_iff₀ hR, mul_one]
  exact hξ.trans (le_max_left _ _)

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
  have h0 := ((lowBump E).hasCompactSupport.toSchwartzMap (lowBump E).contDiff).hasSymbolBounds 0
  simp only [Real.rpow_zero] at h0
  have h1 : HasSymbolBounds (fun _ : E ↦ (1 : ℝ)) bracketSeminorm
      fun (_ : Unit) η ↦ 1 - lowBump E η :=
    (hasSymbolBounds_const bracketSeminorm (C := 1) (by simp)).sub h0 fun _ ↦ zero_le_one
  -- The bounds for `ε ≤ 1` follow by scaling, since `ε ⟨ξ⟩ ≤ ⟨ε ξ⟩`.
  have h2 : HasSymbolBounds (fun _ : E ↦ (1 : ℝ)) bracketSeminorm
      fun (ε : Set.Ioc (0 : ℝ) 1) ξ ↦ highFreqCutoff ε.val ξ := by
    refine (h1.reindex fun _ ↦ ()).comp_clm (w' := fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun ε : Set.Ioc (0 : ℝ) 1 ↦ ε.val • .id ℝ E) (A := 1) (by simp) zero_le_one fun ε ξ v ↦ ?_
    obtain ⟨ε, hε0, hε1⟩ := ε
    have h3 : ε * bracket ξ ≤ bracket (ε • ξ) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, bracket_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      nlinarith
    simp only [bracketSeminorm_apply, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg hε0.le, one_mul, ← mul_assoc]
    gcongr
    rwa [inv_mul_le_iff₀ (bracket_pos _), ← div_eq_mul_inv, le_div_iff₀ (bracket_pos _)]
  refine ⟨fun ε ↦ contDiff_const.mul (h2.contDiff ε), fun n ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := h2.exists_bound (fun _ ↦ zero_le_one) n
  refine ⟨C, fun ε ξ v ↦ ?_⟩
  have hP : 0 ≤ ∏ i, bracketSeminorm ξ (v i) := Finset.prod_nonneg fun i _ ↦ apply_nonneg _ _
  have hb := bracket_pos ξ
  have hε := ε.2.1
  rcases lt_or_ge ‖ε.val • ξ‖ 1 with hlow | hlow
  · have h3 : (fun ξ : E ↦ ε.val⁻¹ * highFreqCutoff ε.val ξ) =ᶠ[𝓝 ξ] 0 := by
      filter_upwards [(continuous_const_smul ε.val).norm.continuousAt.eventually
        (gt_mem_nhds hlow)] with y hy
      rw [highFreqCutoff_eq_zero hy.le, mul_zero, Pi.zero_apply]
    rw [(h3.iteratedFDeriv ℝ n).eq_of_nhds]
    simpa using by positivity
  · have h3 : iteratedFDeriv ℝ n (fun ξ : E ↦ ε.val⁻¹ * highFreqCutoff ε.val ξ) ξ
        = ε.val⁻¹ • iteratedFDeriv ℝ n (highFreqCutoff ε.val) ξ :=
      iteratedFDeriv_const_smul_apply' (i := n) (a := ε.val⁻¹)
        ((h2.contDiff ε).contDiffAt.of_le (by exact_mod_cast le_top))
    have h4 : ε.val⁻¹ ≤ bracket ξ := by
      refine le_trans ?_ (norm_le_bracket ξ)
      rwa [inv_le_iff_one_le_mul₀' hε, ← Real.norm_of_nonneg hε.le, ← norm_smul]
    rw [h3, smul_apply, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm C, mul_assoc]
    gcongr
    simpa using hC n le_rfl ε ξ v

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

/-- The high-frequency cutoffs of a symbol `a` of order `m` become small in the class of order
`m + 1`: for every `j` and `η > 0` there is `ε ∈ (0, η]` such that the derivatives of order `n ≤ j`
of `χ(εξ) a(x, ξ)` are bounded with the constant `2⁻ʲ`. -/
theorem IsSymbol.exists_highFreqCutoff_smul_le {m : ℝ} {a : E × E → F} (ha : IsSymbol ρ δ m a)
    (hρ : ρ ≤ 1) (j : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ε, 0 < ε ∧ ε ≤ η ∧ ∀ n ≤ j, ∀ z : E × E, ∀ v : Fin n → E × E,
      ‖iteratedFDeriv ℝ n (fun z ↦ highFreqCutoff ε z.2 • a z) z v‖
        ≤ (1 / 2 : ℝ) ^ j * bracket z.2 ^ (m + 1) * ∏ i, symbolSeminorm ρ δ z (v i) := by
  have hs := ha.isSymbolFamily_highFreqCutoff hρ
  obtain ⟨C, hC1, hC⟩ := hs.exists_bound (fun z ↦ bracket_rpow_nonneg _ _) j
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  obtain ⟨ε, hε0, hε⟩ := exists_between (show 0 < min (min η 1) ((1 / 2) ^ j * C⁻¹) by positivity)
  simp only [lt_min_iff] at hε
  refine ⟨ε, hε0, hε.1.1.le, fun n hn z v ↦ ?_⟩
  let ε' : Set.Ioc (0 : ℝ) 1 := ⟨ε, hε0, hε.1.2.le⟩
  have h1 : (fun z ↦ highFreqCutoff ε z.2 • a z)
      = fun z ↦ ε • ((ε'.val⁻¹ * highFreqCutoff ε'.val z.2) • a z) := by
    ext z
    rw [smul_smul, mul_inv_cancel_left₀ hε0.ne']
  rw [h1, iteratedFDeriv_const_smul_apply' ((hs.contDiff ε').contDiffAt.of_le
    (by exact_mod_cast le_top)), smul_apply, norm_smul, Real.norm_of_nonneg hε0.le]
  refine (mul_le_mul hε.2.le (hC n hn ε' z v) (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp

/-- **Asymptotic summation**: for symbols `aⱼ` whose orders `mⱼ` decrease to `−∞` there is a symbol
`b ∼ ∑ⱼ aⱼ`. -/
theorem exists_isAsymptoticSum (hρ : ρ ≤ 1) (hδ : 0 ≤ δ) (hm : Antitone m)
    (hm' : Tendsto m atTop atBot) (ha : ∀ j, IsSymbol ρ δ (m j) (a j)) :
    ∃ b : E × E → F, IsAsymptoticSum ρ δ m a b := by
  choose ε hε0 hε hsmall using fun j ↦
    (ha j).exists_highFreqCutoff_smul_le hρ j (show (0 : ℝ) < (j + 1 : ℝ)⁻¹ by positivity)
  let b : ℕ → E × E → F := fun j z ↦ highFreqCutoff (ε j) z.2 • a j z
  have hb (j) : IsSymbol ρ δ (m j) (b j) := (ha j).highFreqCutoff_smul hρ hδ (hε0 j)
  -- Near every point only finitely many terms are nonzero.
  have hfin (z : E × E) : ∃ J, ∀ᶠ y in 𝓝 z, ∀ j ≥ J, b j y = 0 := by
    obtain ⟨J, hJ⟩ := exists_nat_ge (‖z.2‖ + 1)
    refine ⟨J, ?_⟩
    filter_upwards [(continuous_norm.comp continuous_snd).continuousAt.eventually
      (gt_mem_nhds (lt_add_one ‖z.2‖))] with y hy j hj
    have h1 : ‖y.2‖ ≤ j + 1 := by
      have : (J : ℝ) ≤ j := by exact_mod_cast hj
      linarith [show ‖y.2‖ < _ from hy]
    have h2 : ‖ε j • y.2‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (hε0 j).le]
      exact (mul_le_mul (hε j) h1 (norm_nonneg _) (by positivity)).trans_eq
        (inv_mul_cancel₀ (by positivity))
    simp only [b, highFreqCutoff_eq_zero h2, zero_smul]
  have hsum (z : E × E) : Summable fun j ↦ b j z := by
    obtain ⟨J, hJ⟩ := hfin z
    exact summable_of_ne_finset_zero (s := Finset.range J) fun j hj ↦
      hJ.self_of_nhds j (by simpa using hj)
  -- The tails of the sum.
  have htail (M : ℕ) : IsSymbol ρ δ (m M + 1) fun z ↦ ∑' j, b (j + M) z := by
    have h1 := HasSymbolBounds.partialSums (b := fun j ↦ b (j + M)) (p := symbolSeminorm ρ δ)
      (w := fun z ↦ bracket z.2 ^ (m M + 1)) (fun z ↦ bracket_rpow_nonneg _ _)
      (fun j ↦ isSymbol_iff_family.1 ((hb (j + M)).mono
        ((hm (Nat.le_add_left M j)).trans (by linarith)))) fun j n hn z v ↦ by
          refine (hsmall (j + M) n (hn.trans (Nat.le_add_right j M)) z v).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ ↦ apply_nonneg _ _)
          refine mul_le_mul ?_ (bracket_rpow_mono ?_) (bracket_rpow_nonneg _ _) (by positivity)
          · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right j M)
          · linarith [hm (Nat.le_add_left M j)]
    refine isSymbol_iff_family.2 (h1.of_eventuallyEq fun z ↦ ?_)
    obtain ⟨J, hJ⟩ := hfin z
    exact ⟨J, hJ.mono fun y hy ↦ tsum_eq_sum fun j hj ↦
      hy (j + M) (le_add_right (by simpa using hj))⟩
  refine ⟨fun z ↦ ∑' j, b j z, fun N ↦ ?_⟩
  obtain ⟨M, hMN, hM⟩ := ((eventually_ge_atTop N).and
    (hm'.eventually (eventually_le_atBot (m N - 1)))).exists
  have h1 : IsSymbol ρ δ (m N) fun z ↦ ∑ j ∈ Finset.range M, (a j z - b j z) :=
    IsSymbol.sum fun j _ ↦ (ha j).sub_highFreqCutoff hρ hδ (hε0 j) (m N)
  have h2 : IsSymbol ρ δ (m N) fun z ↦ ∑ j ∈ Finset.Ico N M, a j z :=
    IsSymbol.sum fun j hj ↦ (ha j).mono (hm (Finset.mem_Ico.1 hj).1)
  convert (((htail M).mono (by linarith)).sub h1).add h2 using 2 with z
  change ∑' j, b j z - _ = _
  rw [← (hsum z).sum_add_tsum_nat_add M, Finset.sum_sub_distrib,
    ← Finset.sum_range_add_sum_Ico (fun j ↦ a j z) hMN]
  generalize ∑' j, b (j + M) z = t
  abel

end Sum

end PDEResLib
