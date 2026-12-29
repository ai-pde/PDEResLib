import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import PDEResLib.Toolkit.Calculus.Integration.IteratedFDerivIntegral

/-!
# Functions with weighted derivative bounds

Let `w : X → ℝ` be a weight and let `p x` be a seminorm on `X` for every point `x`. This file
studies smooth functions `f` with

`‖Dⁿf(x)[v₁, …, vₙ]‖ ≤ Cₙ w(x) p_x(v₁) ⋯ p_x(vₙ)`  for all `n`, `x` and `v`.

This is the class `S(w, p)` of the Weyl–Hörmander calculus. The symbol classes `S^m_{ρ,δ}` and the
amplitudes in the formulas for adjoints and products of pseudodifferential operators are special
cases, so that the rules of calculus have to be proved only once. All statements are for families
of functions, with constants that do not depend on the index.

## Main definitions

* `HasSymbolBounds w p f`: the functions `f i` satisfy the bounds above, uniformly in `i`.

## Main results

* `HasSymbolBounds.mono`: comparison of weights and seminorms.
* `HasSymbolBounds.bilinear`: products; the weights multiply.
* `HasSymbolBounds.comp_clm`: composition with linear maps of the variable.
* `HasSymbolBounds.fderiv_apply`: directional derivatives.
* `HasSymbolBounds.comp_contDiffOn`: composition with a smooth function on a compact range.
* `HasSymbolBounds.integral`: integrals over an additional parameter.

## Implementation notes

The product and chain rules are reduced to the bounds in Mathlib for the usual operator norm. At a
point `x` and for vectors `v₁, …, vₙ`, one composes with the linear map `t ↦ ∑ tᵢ vᵢ / p_x(vᵢ)` from
`ℝⁿ`, for which the operator norm is comparable to the bounds in terms of `p_x`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Section 18.4.
-/

open MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace PDEResLib

variable {ι X Y F G H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-! ### Bounds at one point -/

section Pointwise

/-- The derivatives of `t ↦ f (x + L t)` at `0` are those of `f` at `x`, composed with `L`. -/
theorem iteratedFDeriv_comp_add_clm_zero {f : X → F} (hf : ContDiff ℝ ∞ f) (x : X) (L : Y →L[ℝ] X)
    (n : ℕ) (v : Fin n → Y) :
    iteratedFDeriv ℝ n (fun t ↦ f (x + L t)) 0 v = iteratedFDeriv ℝ n f x (fun i ↦ L (v i)) := by
  have h := L.iteratedFDeriv_comp_right (f := fun y ↦ f (x + y)) (i := n) (n := ∞)
    (hf.comp (contDiff_const.add contDiff_id)) 0 (by exact_mod_cast le_top)
  have h' : (fun y ↦ f (x + y)) ∘ L = fun t ↦ f (x + L t) := rfl
  rw [← h', h, iteratedFDeriv_comp_add_left]
  simp

/-- The operator norm of the derivatives of `t ↦ f (x + L t)` at `0`, when `f` is bounded at `x` in
terms of the seminorm `p` and `p (L t) ≤ c ‖t‖`. -/
private theorem norm_iteratedFDeriv_comp_add_clm_zero_le {f : X → F} (hf : ContDiff ℝ ∞ f) {x : X}
    {p : Seminorm ℝ X} {L : Y →L[ℝ] X} {c : ℝ} (hc : 0 ≤ c) (hL : ∀ t, p (L t) ≤ c * ‖t‖)
    {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : Fin n → X, ‖iteratedFDeriv ℝ n f x v‖ ≤ C * ∏ i, p (v i)) :
    ‖iteratedFDeriv ℝ n (fun t ↦ f (x + L t)) 0‖ ≤ C * c ^ n := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [iteratedFDeriv_comp_add_clm_zero hf]
  calc _ ≤ C * ∏ i, p (L (v i)) := h _
    _ ≤ C * ∏ i, c * ‖v i‖ := by
        gcongr with i
        exact hL _
    _ = C * c ^ n * ∏ i, ‖v i‖ := by simp [Finset.prod_mul_distrib, mul_assoc]

/-- To bound `Dⁿf(x)[v₁, …, vₙ]` in terms of a seminorm `p`, it is enough to bound the operator norm
of the derivatives of `f` along all linear maps `L : ℝⁿ → X` with `p (L t) ≤ n ‖t‖`. -/
private theorem norm_iteratedFDeriv_apply_le_of_comp {f : X → F} (hf : ContDiff ℝ ∞ f) {x : X}
    {p : Seminorm ℝ X} {n : ℕ} {C : ℝ}
    (h : ∀ L : (Fin n → ℝ) →L[ℝ] X, (∀ t, p (L t) ≤ n * ‖t‖) →
      ‖iteratedFDeriv ℝ n (fun t ↦ f (x + L t)) 0‖ ≤ C) (v : Fin n → X) :
    ‖iteratedFDeriv ℝ n f x v‖ ≤ C * ∏ i, p (v i) := by
  have key : ∀ ε > (0 : ℝ), ‖iteratedFDeriv ℝ n f x v‖ ≤ C * ∏ i, (p (v i) + ε) := by
    intro ε hε
    have hr (i : Fin n) : 0 < p (v i) + ε := add_pos_of_nonneg_of_pos (apply_nonneg p _) hε
    let L : (Fin n → ℝ) →L[ℝ] X :=
      ∑ i, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight ((p (v i) + ε)⁻¹ • v i)
    have hL (t : Fin n → ℝ) : L t = ∑ i, t i • (p (v i) + ε)⁻¹ • v i := by simp [L]
    have hp (t : Fin n → ℝ) : p (L t) ≤ n * ‖t‖ := by
      rw [hL]
      calc p (∑ i, t i • (p (v i) + ε)⁻¹ • v i)
          ≤ ∑ i, p (t i • (p (v i) + ε)⁻¹ • v i) :=
            Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
        _ ≤ ∑ _i : Fin n, ‖t‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [map_smul_eq_mul, map_smul_eq_mul, norm_inv, Real.norm_of_nonneg (hr i).le]
            have h1 : (p (v i) + ε)⁻¹ * p (v i) ≤ 1 := by
              rw [inv_mul_le_iff₀ (hr i)]
              linarith
            exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (norm_le_pi_norm t i)
        _ = n * ‖t‖ := by simp
    have he (i : Fin n) : v i = (p (v i) + ε) • L (Pi.single i 1) := by
      rw [hL, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
      simp [smul_smul, (hr i).ne']
    have h1 : iteratedFDeriv ℝ n f x v = (∏ i, (p (v i) + ε)) •
        iteratedFDeriv ℝ n (fun t ↦ f (x + L t)) 0 (fun i ↦ Pi.single i 1) := by
      rw [iteratedFDeriv_comp_add_clm_zero hf, ← ContinuousMultilinearMap.map_smul_univ]
      exact congrArg _ (funext he)
    have h0 : 0 ≤ ∏ i, (p (v i) + ε) := Finset.prod_nonneg fun i _ ↦ (hr i).le
    rw [h1, norm_smul, Real.norm_of_nonneg h0, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ h0
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simpa [Pi.norm_single] using h L hp
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ C * ∏ i, (p (v i) + ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (C * ∏ i, p (v i))) := by
    have : Continuous fun ε : ℝ ↦ C * ∏ i, (p (v i) + ε) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

/-- The product rule for bounds at one point in terms of a seminorm. -/
theorem norm_iteratedFDeriv_bilinear_apply_le (B : F →L[ℝ] G →L[ℝ] H) {f : X → F} {g : X → G}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {x : X} {p : Seminorm ℝ X} {n : ℕ} {C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf' : ∀ k ≤ n, ∀ v : Fin k → X, ‖iteratedFDeriv ℝ k f x v‖ ≤ C * ∏ i, p (v i))
    (hg' : ∀ k ≤ n, ∀ v : Fin k → X, ‖iteratedFDeriv ℝ k g x v‖ ≤ D * ∏ i, p (v i))
    (v : Fin n → X) :
    ‖iteratedFDeriv ℝ n (fun y ↦ B (f y) (g y)) x v‖
      ≤ ‖B‖ * (2 * n) ^ n * C * D * ∏ i, p (v i) := by
  refine norm_iteratedFDeriv_apply_le_of_comp ((B.contDiff.comp hf).clm_apply hg) (fun L hL ↦ ?_) v
  have hx : ContDiff ℝ ∞ fun t ↦ x + L t := contDiff_const.add L.contDiff
  refine (B.norm_iteratedFDeriv_le_of_bilinear (f := fun t ↦ f (x + L t)) (g := fun t ↦ g (x + L t))
    (hf.comp hx) (hg.comp hx) 0 (n := n) (by exact_mod_cast le_top)).trans ?_
  calc _ ≤ ‖B‖ * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (C * n ^ i) * (D * n ^ (n - i)) := by
        gcongr with i hi
        · exact norm_iteratedFDeriv_comp_add_clm_zero_le hf (by positivity) hL hC
            (hf' i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
        · exact norm_iteratedFDeriv_comp_add_clm_zero_le hg (by positivity) hL hD
            (hg' _ (Nat.sub_le _ _))
    _ = ‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (n ^ n * C * D) := by
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), pow_add]
        simp only [Nat.add_sub_cancel_left]
        ring
    _ = ‖B‖ * (2 * n) ^ n * C * D := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, mul_pow]
        push_cast
        ring

/-- The chain rule for bounds at one point in terms of a seminorm. Only the derivatives of positive
order of the inner function enter. -/
theorem norm_iteratedFDeriv_comp_apply_le {φ : F → G} {f : X → F} {U : Set F} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ ∞ φ U) (hf : ContDiff ℝ ∞ f) (hfU : ∀ x, f x ∈ U) {x : X}
    {p : Seminorm ℝ X} {n : ℕ} {C D : ℝ} (hC : 1 ≤ C)
    (hφ' : ∀ k ≤ n, ‖iteratedFDeriv ℝ k φ (f x)‖ ≤ D)
    (hf' : ∀ k, 1 ≤ k → k ≤ n → ∀ v : Fin k → X,
      ‖iteratedFDeriv ℝ k f x v‖ ≤ C * ∏ i, p (v i)) (v : Fin n → X) :
    ‖iteratedFDeriv ℝ n (fun y ↦ φ (f y)) x v‖
      ≤ n.factorial * D * (C * n) ^ n * ∏ i, p (v i) := by
  have hφf : ContDiff ℝ ∞ fun y ↦ φ (f y) := hφ.comp_contDiff hf hfU
  refine norm_iteratedFDeriv_apply_le_of_comp hφf (fun L hL ↦ ?_) v
  have hx : ContDiff ℝ ∞ fun t ↦ f (x + L t) := hf.comp (contDiff_const.add L.contDiff)
  refine norm_iteratedFDeriv_comp_le' (g := φ) (f := fun t ↦ f (x + L t)) (t := U)
    (by rintro _ ⟨t, rfl⟩; exact hfU _) hU.uniqueDiffOn hφ hx (by exact_mod_cast le_top) 0
    (fun k hk ↦ ?_) fun k hk hkn ↦ ?_
  · rw [iteratedFDerivWithin_of_isOpen k hU (hfU _)]
    simpa using hφ' k hk
  · refine (norm_iteratedFDeriv_comp_add_clm_zero_le hf (by positivity) hL (by positivity)
      (hf' k hk hkn)).trans ?_
    rw [mul_pow]
    gcongr
    exact le_self_pow₀ hC (by omega)

end Pointwise

/-! ### The class of functions -/

/-- The functions `f i` are smooth and satisfy `‖Dⁿfᵢ(x)[v₁, …, vₙ]‖ ≤ Cₙ w(x) p_x(v₁) ⋯ p_x(vₙ)`
with constants `Cₙ` that do not depend on `i`. -/
structure HasSymbolBounds (w : X → ℝ) (p : X → Seminorm ℝ X) (f : ι → X → F) : Prop where
  /-- Every function of the family is smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (f i)
  /-- The derivatives of order `n` are bounded by the weight and the seminorms. -/
  bound : ∀ n : ℕ, ∃ C : ℝ, ∀ i x, ∀ v : Fin n → X,
    ‖iteratedFDeriv ℝ n (f i) x v‖ ≤ C * w x * ∏ j, p x (v j)

namespace HasSymbolBounds

variable {w w₁ w₂ : X → ℝ} {p q : X → Seminorm ℝ X} {f : ι → X → F} {g : ι → X → G}

/-- One constant bounds all derivatives up to order `n`, and it may be taken at least `1`. -/
theorem exists_bound (hf : HasSymbolBounds w p f) (hw : ∀ x, 0 ≤ w x) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k ≤ n, ∀ i x, ∀ v : Fin k → X,
      ‖iteratedFDeriv ℝ k (f i) x v‖ ≤ C * w x * ∏ j, p x (v j) := by
  choose C hC using hf.bound
  refine ⟨1 + ∑ k ∈ Finset.range (n + 1), |C k|, ?_, fun k hk i x v ↦ (hC k i x v).trans ?_⟩
  · linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (n + 1)) ↦ abs_nonneg (C k)]
  · have h1 : C k ≤ 1 + ∑ k ∈ Finset.range (n + 1), |C k| := by
      have := Finset.single_le_sum (f := fun k ↦ |C k|) (fun k _ ↦ abs_nonneg (C k))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
      linarith [le_abs_self (C k)]
    have := hw x
    have : 0 ≤ ∏ j, p x (v j) := Finset.prod_nonneg fun j _ ↦ apply_nonneg _ _
    gcongr

/-- The values are bounded by the weight. -/
theorem norm_le (hf : HasSymbolBounds w p f) : ∃ C : ℝ, ∀ i x, ‖f i x‖ ≤ C * w x := by
  obtain ⟨C, hC⟩ := hf.bound 0
  exact ⟨C, fun i x ↦ by simpa using hC i x ![]⟩

/-- Passing to a subfamily, or more generally reindexing. -/
theorem reindex {κ : Type*} (hf : HasSymbolBounds w p f) (e : κ → ι) :
    HasSymbolBounds w p fun k ↦ f (e k) :=
  ⟨fun _ ↦ hf.contDiff _, fun n ↦ (hf.bound n).imp fun _ h k ↦ h (e k)⟩

/-- Comparison of weights and of seminorms, up to constants. -/
theorem mono (hf : HasSymbolBounds w p f) (hw : ∀ x, 0 ≤ w x) {A B : ℝ}
    (hA : ∀ x, w x ≤ A * w₁ x) (hB : 0 ≤ B) (hpq : ∀ x v, p x v ≤ B * q x v) :
    HasSymbolBounds w₁ q f := by
  refine ⟨hf.contDiff, fun n ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := hf.exists_bound hw n
  refine ⟨C * A * B ^ n, fun i x v ↦ (hC n le_rfl i x v).trans ?_⟩
  calc C * w x * ∏ j, p x (v j) ≤ C * w x * ∏ j, B * q x (v j) := by
        have := hw x
        gcongr with j
        exact hpq _ _
    _ = C * w x * (B ^ n * ∏ j, q x (v j)) := by simp [Finset.prod_mul_distrib]
    _ ≤ C * (A * w₁ x) * (B ^ n * ∏ j, q x (v j)) := by
        have : 0 ≤ ∏ j, q x (v j) := Finset.prod_nonneg fun j _ ↦ apply_nonneg _ _
        gcongr
        exact hA x
    _ = C * A * B ^ n * w₁ x * ∏ j, q x (v j) := by ring

/-- Comparison of weights. -/
theorem mono_weight (hf : HasSymbolBounds w p f) (hw : ∀ x, 0 ≤ w x) {A : ℝ}
    (hA : ∀ x, w x ≤ A * w₁ x) : HasSymbolBounds w₁ p f :=
  hf.mono hw hA zero_le_one fun x v ↦ by simp

/-- Comparison of seminorms. -/
theorem mono_seminorm (hf : HasSymbolBounds w p f) (hw : ∀ x, 0 ≤ w x) {B : ℝ} (hB : 0 ≤ B)
    (hpq : ∀ x v, p x v ≤ B * q x v) : HasSymbolBounds w q f :=
  hf.mono hw (A := 1) (by simp) hB hpq

/-- The zero functions. -/
theorem zero : HasSymbolBounds w p fun (_ : ι) (_ : X) ↦ (0 : F) :=
  ⟨fun _ ↦ contDiff_const, fun n ↦ ⟨0, fun i x v ↦ by
    simp [show (fun _ : X ↦ (0 : F)) = 0 from rfl]⟩⟩

/-- Sums. -/
theorem add {f' : ι → X → F} (hf : HasSymbolBounds w p f) (hf' : HasSymbolBounds w p f') :
    HasSymbolBounds w p fun i x ↦ f i x + f' i x := by
  refine ⟨fun i ↦ (hf.contDiff i).add (hf'.contDiff i), fun n ↦ ?_⟩
  obtain ⟨C, hC⟩ := hf.bound n
  obtain ⟨D, hD⟩ := hf'.bound n
  refine ⟨C + D, fun i x v ↦ ?_⟩
  rw [fun_iteratedFDeriv_add_apply ((hf.contDiff i).of_le (by exact_mod_cast le_top)).contDiffAt
    ((hf'.contDiff i).of_le (by exact_mod_cast le_top)).contDiffAt]
  refine (norm_add_le _ _).trans ((add_le_add (hC i x v) (hD i x v)).trans_eq (by ring))

/-- Finite sums. -/
theorem sum {κ : Type*} {s : Finset κ} {f : κ → ι → X → F}
    (hf : ∀ k ∈ s, HasSymbolBounds w p (f k)) :
    HasSymbolBounds w p fun i x ↦ ∑ k ∈ s, f k i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (by simp)).add (ih fun j hj ↦ hf j (by simp [hj]))

/-- Composition with a continuous linear map of the values. -/
theorem clm_comp (L : F →L[ℝ] G) (hf : HasSymbolBounds w p f) (hw : ∀ x, 0 ≤ w x) :
    HasSymbolBounds w p fun i x ↦ L (f i x) := by
  refine ⟨fun i ↦ L.contDiff.comp (hf.contDiff i), fun n ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := hf.exists_bound hw n
  refine ⟨‖L‖ * C, fun i x v ↦ ?_⟩
  have h := L.iteratedFDeriv_comp_left (f := f i) (x := x) (i := n) (hf.contDiff i).contDiffAt
    (by exact_mod_cast le_top)
  have h' : L ∘ f i = fun x ↦ L (f i x) := rfl
  rw [← h', h]
  exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hC n le_rfl i x v)
    (norm_nonneg _)).trans_eq (by ring))

/-- Negatives. -/
theorem neg (hf : HasSymbolBounds w p f) (hw : ∀ x, 0 ≤ w x) :
    HasSymbolBounds w p fun i x ↦ -f i x :=
  hf.clm_comp (-ContinuousLinearMap.id ℝ F) hw

/-- Differences. -/
theorem sub {f' : ι → X → F} (hf : HasSymbolBounds w p f) (hf' : HasSymbolBounds w p f')
    (hw : ∀ x, 0 ≤ w x) : HasSymbolBounds w p fun i x ↦ f i x - f' i x := by
  simpa only [sub_eq_add_neg] using hf.add (hf'.neg hw)

/-- **Product rule.** A bilinear expression in two functions with symbol bounds has symbol bounds,
and the weights multiply. -/
theorem bilinear (B : F →L[ℝ] G →L[ℝ] H) (hf : HasSymbolBounds w₁ p f)
    (hg : HasSymbolBounds w₂ p g) (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x) :
    HasSymbolBounds (fun x ↦ w₁ x * w₂ x) p fun i x ↦ B (f i x) (g i x) := by
  refine ⟨fun i ↦ (B.contDiff.comp (hf.contDiff i)).clm_apply (hg.contDiff i), fun n ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := hf.exists_bound hw₁ n
  obtain ⟨D, hD1, hD⟩ := hg.exists_bound hw₂ n
  refine ⟨‖B‖ * (2 * n) ^ n * C * D, fun i x v ↦ ?_⟩
  have h1 := hw₁ x
  have h2 := hw₂ x
  refine (norm_iteratedFDeriv_bilinear_apply_le B (hf.contDiff i) (hg.contDiff i) (by positivity)
    (by positivity) (fun k hk ↦ hC k hk i x) (fun k hk ↦ hD k hk i x) v).trans_eq (by ring)

/-- Composition with affine maps `y ↦ c i + L i y` of the variable. The weight and the seminorms are
pulled back. -/
theorem comp_add_clm {w' : Y → ℝ} {q : Y → Seminorm ℝ Y} (hf : HasSymbolBounds w p f)
    (hw : ∀ x, 0 ≤ w x) (c : ι → X) (L : ι → Y →L[ℝ] X) {A B : ℝ}
    (hA : ∀ i y, w (c i + L i y) ≤ A * w' y) (hB : 0 ≤ B)
    (hpq : ∀ i y v, p (c i + L i y) (L i v) ≤ B * q y v) :
    HasSymbolBounds w' q fun i y ↦ f i (c i + L i y) := by
  have hs (i : ι) : ContDiff ℝ ∞ fun x ↦ f i (c i + x) :=
    (hf.contDiff i).comp (contDiff_const.add contDiff_id)
  refine ⟨fun i ↦ (hs i).comp (L i).contDiff, fun n ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := hf.exists_bound hw n
  refine ⟨C * A * B ^ n, fun i y v ↦ ?_⟩
  have h := (L i).iteratedFDeriv_comp_right (f := fun x ↦ f i (c i + x)) (i := n) (hs i) y
    (by exact_mod_cast le_top)
  have h' : (fun x ↦ f i (c i + x)) ∘ L i = fun y ↦ f i (c i + L i y) := rfl
  rw [← h', h, ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  refine (hC n le_rfl i _ _).trans ?_
  calc C * w (c i + L i y) * ∏ j, p (c i + L i y) (L i (v j))
      ≤ C * w (c i + L i y) * ∏ j, B * q y (v j) := by
        have := hw (c i + L i y)
        gcongr with j
        exact hpq _ _ _
    _ = C * w (c i + L i y) * (B ^ n * ∏ j, q y (v j)) := by simp [Finset.prod_mul_distrib]
    _ ≤ C * (A * w' y) * (B ^ n * ∏ j, q y (v j)) := by
        have : 0 ≤ ∏ j, q y (v j) := Finset.prod_nonneg fun j _ ↦ apply_nonneg _ _
        gcongr
        exact hA i y
    _ = C * A * B ^ n * w' y * ∏ j, q y (v j) := by ring

/-- Composition with continuous linear maps `L i` of the variable. The weight and the seminorms are
pulled back. -/
theorem comp_clm {w' : Y → ℝ} {q : Y → Seminorm ℝ Y} (hf : HasSymbolBounds w p f)
    (hw : ∀ x, 0 ≤ w x) (L : ι → Y →L[ℝ] X) {A B : ℝ} (hA : ∀ i y, w (L i y) ≤ A * w' y)
    (hB : 0 ≤ B) (hpq : ∀ i y v, p (L i y) (L i v) ≤ B * q y v) :
    HasSymbolBounds w' q fun i y ↦ f i (L i y) := by
  simpa using hf.comp_add_clm hw (fun _ ↦ 0) L (by simpa using hA) hB (by simpa using hpq)

/-- Directional derivatives in directions `u i`. The weight is multiplied by a bound for the
seminorms of the directions. -/
theorem fderiv_apply (hf : HasSymbolBounds w p f) (hw : ∀ x, 0 ≤ w x) (u : ι → X) {r : X → ℝ}
    (hr : ∀ i x, p x (u i) ≤ r x) :
    HasSymbolBounds (fun x ↦ w x * r x) p fun i x ↦ fderiv ℝ (f i) x (u i) := by
  have hd (i : ι) : ContDiff ℝ ∞ (fderiv ℝ (f i)) := (hf.contDiff i).fderiv_right (by simp)
  refine ⟨fun i ↦ (hd i).clm_apply contDiff_const, fun n ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := hf.exists_bound hw (n + 1)
  refine ⟨C, fun i x v ↦ ?_⟩
  let A : (X →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (u i)
  have h := A.iteratedFDeriv_comp_left (f := fderiv ℝ (f i)) (x := x) (i := n) (hd i).contDiffAt
    (by exact_mod_cast le_top)
  have h' : A ∘ fderiv ℝ (f i) = fun x ↦ fderiv ℝ (f i) x (u i) := rfl
  have h2 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := f i) (x := x)
    (Fin.snoc v (u i) : Fin (n + 1) → X)
  simp only [Fin.init_snoc, Fin.snoc_last] at h2
  rw [← h', h, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  change ‖iteratedFDeriv ℝ n (fderiv ℝ (f i)) x v (u i)‖ ≤ _
  rw [← h2]
  refine (hC (n + 1) le_rfl i x _).trans ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have h3 : 0 ≤ ∏ j, p x (v j) := Finset.prod_nonneg fun j _ ↦ apply_nonneg _ _
  have h4 := hw x
  calc C * w x * ((∏ j, p x (v j)) * p x (u i)) ≤ C * w x * ((∏ j, p x (v j)) * r x) := by
        gcongr
        exact hr i x
    _ = C * (w x * r x) * ∏ j, p x (v j) := by ring

/-- The partial derivatives `Df_i(x) ∘ j`, as functions with values in the continuous linear maps,
for a continuous linear map `j : Y → X`. The weight is multiplied by a bound for `p_x ∘ j`. -/
theorem fderiv_comp_clm (hf : HasSymbolBounds w p f) (hw : ∀ x, 0 ≤ w x) (j : Y →L[ℝ] X)
    {s : X → ℝ} (hs : ∀ x, 0 ≤ s x) (hj : ∀ x u, p x (j u) ≤ s x * ‖u‖) :
    HasSymbolBounds (fun x ↦ w x * s x) p fun i x ↦ (fderiv ℝ (f i) x).comp j := by
  have hd (i : ι) : ContDiff ℝ ∞ (fderiv ℝ (f i)) := (hf.contDiff i).fderiv_right (by simp)
  refine ⟨fun i ↦ (hd i).clm_comp contDiff_const, fun n ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := hf.exists_bound hw (n + 1)
  refine ⟨C, fun i x v ↦ ?_⟩
  let A : (X →L[ℝ] F) →L[ℝ] Y →L[ℝ] F := (ContinuousLinearMap.compL ℝ Y X F).flip j
  have h := A.iteratedFDeriv_comp_left (f := fderiv ℝ (f i)) (x := x) (i := n) (hd i).contDiffAt
    (by exact_mod_cast le_top)
  have h' : A ∘ fderiv ℝ (f i) = fun x ↦ (fderiv ℝ (f i) x).comp j := rfl
  have h3 : 0 ≤ ∏ k, p x (v k) := Finset.prod_nonneg fun k _ ↦ apply_nonneg _ _
  have h4 := hw x
  have h5 := hs x
  rw [← h', h, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have h2 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := f i) (x := x)
    (Fin.snoc v (j u) : Fin (n + 1) → X)
  simp only [Fin.init_snoc, Fin.snoc_last] at h2
  change ‖iteratedFDeriv ℝ n (fderiv ℝ (f i)) x v (j u)‖ ≤ _
  rw [← h2]
  refine (hC (n + 1) le_rfl i x _).trans ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  calc C * w x * ((∏ k, p x (v k)) * p x (j u))
      ≤ C * w x * ((∏ k, p x (v k)) * (s x * ‖u‖)) := by
        gcongr
        exact hj x u
    _ = C * (w x * s x) * (∏ k, p x (v k)) * ‖u‖ := by ring

/-- **Chain rule.** Let `φ` be smooth on an open set `U`, and let the functions `f i` have symbol
bounds of weight `1` and values in a compact subset of `U`. Then the functions `φ ∘ f i` have symbol
bounds of weight `1`. -/
theorem comp_contDiffOn {φ : F → G} {U K : Set F} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hφ : ContDiffOn ℝ ∞ φ U) (hf : HasSymbolBounds (fun _ ↦ 1) p f) (hfK : ∀ i x, f i x ∈ K) :
    HasSymbolBounds (fun _ ↦ 1) p fun i x ↦ φ (f i x) := by
  refine ⟨fun i ↦ hφ.comp_contDiff (hf.contDiff i) fun x ↦ hKU (hfK i x), fun n ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := hf.exists_bound (fun _ ↦ zero_le_one) n
  have hD (k : ℕ) : ∃ D, ∀ y ∈ K, ‖iteratedFDeriv ℝ k φ y‖ ≤ D := by
    refine hK.exists_bound_of_continuousOn (ContinuousOn.congr
      ((hφ.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
        hU.uniqueDiffOn).mono hKU) fun y hy ↦ ?_)
    exact (iteratedFDerivWithin_of_isOpen k hU (hKU hy)).symm
  choose D hD using hD
  refine ⟨n.factorial * (∑ k ∈ Finset.range (n + 1), |D k|) * (C * n) ^ n, fun i x v ↦ ?_⟩
  rw [mul_one]
  refine norm_iteratedFDeriv_comp_apply_le hU hφ (hf.contDiff i) (fun x ↦ hKU (hfK i x)) hC1
    (fun k hk ↦ ?_) (fun k _ hk v ↦ by simpa using hC k hk i x v) v
  exact (hD k _ (hfK i x)).trans ((le_abs_self _).trans (Finset.single_le_sum
    (f := fun k ↦ |D k|) (fun k _ ↦ abs_nonneg (D k)) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))))

/-- **Integrals over a parameter.** Let the functions `f (i, t)` have symbol bounds that are uniform
in `i` and `t`, and let `h` be integrable. Then the integrals of `h t • f (i, t)` over `t` have
symbol bounds uniform in `i`. -/
theorem integral {T : Type*} [MeasurableSpace T] {μ : Measure T} [CompleteSpace F]
    {f : ι × T → X → F} (hf : HasSymbolBounds w p f) (hw : ∀ x, 0 ≤ w x) (hwc : Continuous w)
    {r : X → ℝ} (hr : Continuous r) (hpr : ∀ x v, p x v ≤ r x * ‖v‖) {h : T → ℝ}
    (hh : Integrable h μ) (hmeas : ∀ i (n : ℕ) x,
      AEStronglyMeasurable (fun t ↦ iteratedFDeriv ℝ n (f (i, t)) x) μ) :
    HasSymbolBounds w p fun i x ↦ ∫ t, h t • f (i, t) x ∂μ := by
  have hd (i : ι) (n : ℕ) (x : X) (t : T) : iteratedFDeriv ℝ n (fun x ↦ h t • f (i, t) x) x
      = h t • iteratedFDeriv ℝ n (f (i, t)) x :=
    iteratedFDeriv_const_smul_apply' ((hf.contDiff _).contDiffAt.of_le (by exact_mod_cast le_top))
  have h1 (i : ι) (t : T) : ContDiff ℝ ∞ fun x ↦ h t • f (i, t) x :=
    contDiff_const.smul (hf.contDiff _)
  have h2 (i : ι) (n : ℕ) (x : X) :
      AEStronglyMeasurable (fun t ↦ iteratedFDeriv ℝ n (fun x ↦ h t • f (i, t) x) x) μ := by
    simp only [hd]
    exact hh.aestronglyMeasurable.smul (hmeas i n x)
  have h3 (i : ι) (n : ℕ) (x₀ : X) : ∃ s ∈ 𝓝 x₀, ∃ b : T → ℝ, Integrable b μ ∧
      ∀ t, ∀ x ∈ s, ‖iteratedFDeriv ℝ n (fun x ↦ h t • f (i, t) x) x‖ ≤ b t := by
    obtain ⟨C, hC1, hC⟩ := hf.exists_bound hw n
    let W := fun x ↦ C * w x * (max (r x) 0) ^ n
    have hW : Continuous W := by fun_prop
    refine ⟨{x | W x < W x₀ + 1}, (isOpen_lt hW continuous_const).mem_nhds (by simp),
      fun t ↦ ‖h t‖ * (W x₀ + 1), hh.norm.mul_const _, fun t x hx ↦ ?_⟩
    rw [hd, norm_smul]
    have h0 := hw x
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_of_lt hx)) (norm_nonneg _)
    have hW0 : 0 ≤ W x := mul_nonneg (by positivity) (pow_nonneg (le_max_right _ _) n)
    refine ContinuousMultilinearMap.opNorm_le_bound hW0 fun v ↦ ?_
    refine (hC n le_rfl (i, t) x v).trans ?_
    calc C * w x * ∏ j, p x (v j) ≤ C * w x * ∏ j, max (r x) 0 * ‖v j‖ := by
          gcongr with j
          exact (hpr x _).trans (by gcongr; exact le_max_left _ _)
      _ = W x * ∏ j, ‖v j‖ := by simp [W, Finset.prod_mul_distrib, mul_assoc]
  refine ⟨fun i ↦ contDiff_integral_of_dominated (h1 i) (h2 i) (h3 i), fun n ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := hf.exists_bound hw n
  refine ⟨C * ∫ t, ‖h t‖ ∂μ, fun i x v ↦ ?_⟩
  rw [iteratedFDeriv_integral_of_dominated (h1 i) (h2 i) (h3 i)]
  have hi : Integrable (fun t ↦ iteratedFDeriv ℝ n (fun x ↦ h t • f (i, t) x) x) μ := by
    obtain ⟨s, hs, b, hb, hsb⟩ := h3 i n x
    exact hb.mono' (h2 i n x) (.of_forall fun t ↦ hsb t x (mem_of_mem_nhds hs))
  have h4 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ X) F v).integral_comp_comm hi
  simp only [ContinuousMultilinearMap.apply_apply] at h4
  rw [← h4]
  refine (norm_integral_le_of_norm_le (hh.norm.mul_const (C * w x * ∏ j, p x (v j)))
    (.of_forall fun t ↦ ?_)).trans_eq (by rw [integral_mul_const]; ring)
  rw [hd, smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hC n le_rfl (i, t) x v) (norm_nonneg _)

end HasSymbolBounds

end PDEResLib
