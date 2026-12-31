import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.AnnularCutoff.AnnularCutoffMultiplier

/-!
# Symbols of order `0`: `‖w‖^j ‖D^j a(w)‖ ≤ A_j`

A function `a : V → F` on a normed space is a **symbol of order `0`** up to order `N`, with
constants `A : ℕ → ℝ` (`SymbolClassZero.IsSymbolZero N A a`), if it is `C^N` on the punctured space
`{0}ᶜ` and `‖w‖^j ‖D^j a(w)‖ ≤ A j` for all `j ≤ N` and `w ≠ 0` (derivatives taken within `{0}ᶜ`,
which coincide with the ordinary ones there, `IsSymbolZero.norm_iteratedFDeriv_le`).

The elementary calculus of this class:
* `IsSymbolZero.mul` — closure under products (Leibniz rule), with explicit constants `mulConst`;
* `IsSymbolZero.ofReal` — real symbols are complex symbols with the same constants;
* `IsSymbolZero.sub_const` — subtraction of a constant;
* `isSymbolZero_of_homogeneous` — a function `C^N` away from `0` and homogeneous of degree `0` is a
  symbol of order `0` (its derivatives on the unit sphere are bounded by compactness);
* `exists_isSymbolZero_dilation` — a **dilation family** `w ↦ f(tw)`, `t > 0`, built from a function
  `f` which is `C^N` away from `0`, bounded, and constant near `0` and near `∞`, is a symbol of
  order `0` with constants **independent of `t`**;
* `isSymbolZero_schwartz` — Schwartz functions are symbols of order `0` (constants: Schwartz
  seminorms).

Applications (used for the truncated Calderón–Zygmund multipliers `Ψ_ε w^I/Σwᵢ⁴`):
* `exists_isSymbolZero_cutoff` — the annular cutoffs `Ψ_ε = η(|w|/ε) η(1/(ε|w|))` of
  `AnnularCutoff` are symbols of order `0` **uniformly in `ε > 0`**;
* `exists_isSymbolZero_profileLow` — likewise the low-frequency pieces `w ↦ η(|w| t)`;
* `exists_isSymbolZero_quarticSymbol` — `m_I(w) = w^I/Σwᵢ⁴`, `|I| = 4`, is a symbol of order `0`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace SymbolClassZero

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A **symbol of order `0`** up to order `N` with constants `A`: `C^N` away from the origin with
`‖w‖^j ‖D^j a(w)‖ ≤ A j` for `j ≤ N`, `w ≠ 0` (derivatives within `{0}ᶜ`). -/
structure IsSymbolZero (N : ℕ) (A : ℕ → ℝ) (a : V → F) : Prop where
  /-- The symbol is `C^N` away from the origin. -/
  contDiffOn : ContDiffOn ℝ N a {0}ᶜ
  /-- The derivatives satisfy `‖w‖^j ‖D^j a(w)‖ ≤ A j` for `j ≤ N` and `w ≠ 0`. -/
  bound : ∀ j : ℕ, j ≤ N → ∀ w : V, w ≠ 0 →
    ‖w‖ ^ j * ‖iteratedFDerivWithin ℝ j a {0}ᶜ w‖ ≤ A j

/-- Derivatives over `ℝ` within `({0}ᶜ : Set V)` are unique. -/
theorem uniqueDiffOn_punctured : UniqueDiffOn ℝ ({0}ᶜ : Set V) :=
  isOpen_compl_singleton.uniqueDiffOn

omit [NormedSpace ℝ V] in
/-- If `w ≠ 0`, then `w` belongs to `({0}ᶜ : Set V)`. -/
theorem mem_punctured {w : V} (hw : w ≠ 0) : w ∈ ({0}ᶜ : Set V) :=
  Set.mem_compl_singleton_iff.mpr hw

variable {N : ℕ} {A : ℕ → ℝ}

/-- Assume `IsSymbolZero N A a`, `j ≤ N`, and `w ≠ 0`. Then `A j` is nonnegative. -/
theorem IsSymbolZero.nonneg {a : V → F} (h : IsSymbolZero N A a) {j : ℕ} (hj : j ≤ N) {w : V}
    (hw : w ≠ 0) : 0 ≤ A j :=
  le_trans (by positivity) (h.bound j hj w hw)

/-- Away from the origin the derivatives within `{0}ᶜ` are the ordinary ones. -/
theorem IsSymbolZero.norm_iteratedFDeriv_le {a : V → F} (h : IsSymbolZero N A a) {j : ℕ}
    (hj : j ≤ N) {w : V} (hw : w ≠ 0) : ‖w‖ ^ j * ‖iteratedFDeriv ℝ j a w‖ ≤ A j := by
  rw [← iteratedFDerivWithin_of_isOpen j isOpen_compl_singleton (mem_punctured hw)]
  exact h.bound j hj w hw

/-- The order-zero symbol estimates remain valid through any smaller derivative order. -/
theorem IsSymbolZero.of_le {a : V → F} (h : IsSymbolZero N A a) {M : ℕ} (hM : M ≤ N) :
    IsSymbolZero M A a :=
  ⟨h.contDiffOn.of_le (by exact_mod_cast hM), fun j hj w hw ↦ h.bound j (hj.trans hM) w hw⟩

/-- Pointwise equal functions satisfy the same order-zero symbol estimates. -/
theorem IsSymbolZero.congr {a b : V → F} (h : IsSymbolZero N A a) (hab : ∀ w, a w = b w) :
    IsSymbolZero N A b := by
  have : a = b := funext hab
  exact this ▸ h

/-! ### Products -/

/-- The Leibniz constants `Σ_i C(n,i) A_i B_{n−i}`. -/
def mulConst (A B : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * B (n - i)

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- **Leibniz**: products of symbols of order `0` are symbols of order `0`. -/
theorem IsSymbolZero.mul {a b : V → 𝔸} {B : ℕ → ℝ} (ha : IsSymbolZero N A a)
    (hb : IsSymbolZero N B b) : IsSymbolZero N (mulConst A B) (fun w ↦ a w * b w) where
  contDiffOn := ha.contDiffOn.mul hb.contDiffOn
  bound := by
    intro n hn w hw
    have hL := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) ha.contDiffOn hb.contDiffOn
      uniqueDiffOn_punctured (mem_punctured hw) (n := n) (by exact_mod_cast hn)
    calc ‖w‖ ^ n * ‖iteratedFDerivWithin ℝ n (fun y ↦ a y * b y) {0}ᶜ w‖
        ≤ ‖w‖ ^ n * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDerivWithin ℝ i a {0}ᶜ w‖ * ‖iteratedFDerivWithin ℝ (n - i) b {0}ᶜ w‖ := by
          gcongr
      _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ((‖w‖ ^ i * ‖iteratedFDerivWithin ℝ i a {0}ᶜ w‖) *
              (‖w‖ ^ (n - i) * ‖iteratedFDerivWithin ℝ (n - i) b {0}ᶜ w‖)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' : i ≤ n := Finset.mem_range_succ_iff.mp hi
          have : ‖w‖ ^ n = ‖w‖ ^ i * ‖w‖ ^ (n - i) := by
            rw [← pow_add, Nat.add_sub_cancel' hi']
          rw [this]; ring
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * B (n - i) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' : i ≤ n := Finset.mem_range_succ_iff.mp hi
          have h1 := ha.bound i (hi'.trans hn) w hw
          have h2 := hb.bound (n - i) ((Nat.sub_le n i).trans hn) w hw
          have h12 := mul_le_mul h1 h2 (by positivity) (ha.nonneg (hi'.trans hn) hw)
          rw [mul_assoc ((n.choose i : ℝ)) (A i)]
          exact mul_le_mul_of_nonneg_left h12 (by positivity)

/-! ### Real symbols as complex symbols, constants -/

/-- A real symbol of order `0` is a complex one with the same constants. -/
theorem IsSymbolZero.ofReal {a : V → ℝ} (ha : IsSymbolZero N A a) :
    IsSymbolZero N A (fun w ↦ ((a w : ℝ) : ℂ)) where
  contDiffOn := Complex.ofRealCLM.contDiff.comp_contDiffOn ha.contDiffOn
  bound := by
    intro j hj w hw
    have hfun : (fun w ↦ ((a w : ℝ) : ℂ)) = Complex.ofRealLI ∘ a := rfl
    rw [hfun, Complex.ofRealLI.norm_iteratedFDerivWithin_comp_left
      (ha.contDiffOn.contDiffWithinAt (mem_punctured hw)) uniqueDiffOn_punctured
      (mem_punctured hw) (by exact_mod_cast hj)]
    exact ha.bound j hj w hw

/-- Subtracting a constant. -/
theorem IsSymbolZero.sub_const {a : V → F} (ha : IsSymbolZero N A a) (c : F) :
    IsSymbolZero N (fun j ↦ A j + ‖c‖) (fun w ↦ a w - c) where
  contDiffOn := ha.contDiffOn.sub contDiffOn_const
  bound := by
    intro j hj w hw
    have hfun : (fun w ↦ a w - c) = a - fun _ ↦ c := rfl
    rw [hfun, iteratedFDerivWithin_sub_apply
      ((ha.contDiffOn.contDiffWithinAt (mem_punctured hw)).of_le (by exact_mod_cast hj))
      contDiffWithinAt_const uniqueDiffOn_punctured (mem_punctured hw)]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [pow_zero, one_mul]
      have h0 := ha.bound 0 (Nat.zero_le _) w hw
      simp only [pow_zero, one_mul, norm_iteratedFDerivWithin_zero] at h0
      calc ‖iteratedFDerivWithin ℝ 0 a {0}ᶜ w - iteratedFDerivWithin ℝ 0 (fun _ ↦ c) {0}ᶜ w‖
          ≤ ‖iteratedFDerivWithin ℝ 0 a {0}ᶜ w‖ +
              ‖iteratedFDerivWithin ℝ 0 (fun _ ↦ c) {0}ᶜ w‖ := norm_sub_le _ _
        _ ≤ A 0 + ‖c‖ := by
            rw [norm_iteratedFDerivWithin_zero, norm_iteratedFDerivWithin_zero]
            exact add_le_add h0 le_rfl
    · rw [iteratedFDerivWithin_const_of_ne hj0.ne' c, Pi.zero_apply, sub_zero]
      exact le_add_of_le_of_nonneg (ha.bound j hj w hw) (norm_nonneg c)

/-- Differences of symbols of order `0`. -/
theorem IsSymbolZero.sub {a b : V → F} {B : ℕ → ℝ} (ha : IsSymbolZero N A a)
    (hb : IsSymbolZero N B b) : IsSymbolZero N (fun j ↦ A j + B j) (fun w ↦ a w - b w) where
  contDiffOn := ha.contDiffOn.sub hb.contDiffOn
  bound := by
    intro j hj w hw
    have hfun : (fun w ↦ a w - b w) = a - b := rfl
    rw [hfun, iteratedFDerivWithin_sub_apply
      ((ha.contDiffOn.contDiffWithinAt (mem_punctured hw)).of_le (by exact_mod_cast hj))
      ((hb.contDiffOn.contDiffWithinAt (mem_punctured hw)).of_le (by exact_mod_cast hj))
      uniqueDiffOn_punctured (mem_punctured hw)]
    calc ‖w‖ ^ j * ‖iteratedFDerivWithin ℝ j a {0}ᶜ w - iteratedFDerivWithin ℝ j b {0}ᶜ w‖
        ≤ ‖w‖ ^ j * (‖iteratedFDerivWithin ℝ j a {0}ᶜ w‖ +
            ‖iteratedFDerivWithin ℝ j b {0}ᶜ w‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ = ‖w‖ ^ j * ‖iteratedFDerivWithin ℝ j a {0}ᶜ w‖ +
          ‖w‖ ^ j * ‖iteratedFDerivWithin ℝ j b {0}ᶜ w‖ := mul_add _ _ _
      _ ≤ A j + B j := add_le_add (ha.bound j hj w hw) (hb.bound j hj w hw)

/-! ### Homogeneous functions -/

variable [FiniteDimensional ℝ V]

/-- A function which is `C^N` away from the origin and homogeneous of degree `0` is a symbol of
order `0`. -/
theorem isSymbolZero_of_homogeneous {a : V → F} (N : ℕ) (ha : ContDiffOn ℝ N a {0}ᶜ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ w : V, a (t • w) = a w) :
    ∃ A : ℕ → ℝ, IsSymbolZero N A a := by
  have hC : ∀ j : ℕ, ∃ C : ℝ, j ≤ N → ∀ θ ∈ Metric.sphere (0 : V) 1,
      ‖iteratedFDerivWithin ℝ j a {0}ᶜ θ‖ ≤ C := by
    intro j
    by_cases hj : j ≤ N
    · have hsub : Metric.sphere (0 : V) 1 ⊆ {0}ᶜ := fun θ hθ h0 ↦ by
        rw [mem_sphere_zero_iff_norm] at hθ
        rw [h0, norm_zero] at hθ
        exact zero_ne_one hθ
      obtain ⟨C, hC⟩ := (isCompact_sphere (0 : V) 1).exists_bound_of_continuousOn
        ((ha.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj)
          uniqueDiffOn_punctured).mono hsub)
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose C hC using hC
  refine ⟨C, ha, fun j hj w hw ↦ ?_⟩
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set t : ℝ := ‖w‖⁻¹ with ht_def
  have ht : 0 < t := inv_pos.mpr hw0
  set g : V →L[ℝ] V := t • ContinuousLinearMap.id ℝ V with hg_def
  have hgapp : ∀ v, g v = t • v := fun v ↦ by simp [hg_def]
  have hcomp : a = a ∘ g := by
    funext v
    simp only [Function.comp_apply, hgapp]
    exact (hhom t ht v).symm
  have hpre : g ⁻¹' ({0}ᶜ : Set V) = {0}ᶜ := by
    ext v
    simp [hgapp, ht.ne']
  have hθ : g w ∈ Metric.sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, hgapp, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ht_def,
      inv_mul_cancel₀ hw0.ne']
  have hθ' : g w ∈ ({0}ᶜ : Set V) := by
    change g w ≠ 0
    rw [hgapp]
    exact smul_ne_zero ht.ne' hw
  have key := g.iteratedFDerivWithin_comp_right ha uniqueDiffOn_punctured
    (by rw [hpre]; exact uniqueDiffOn_punctured) hθ' (i := j) (by exact_mod_cast hj)
  rw [hpre, ← hcomp] at key
  rw [key]
  have hgnorm : ‖g‖ ≤ t := ContinuousLinearMap.opNorm_le_bound g ht.le fun v ↦ by
    rw [hgapp, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have h1 := hC j hj (g w) hθ
  have hCnn : 0 ≤ C j := le_trans (norm_nonneg _) h1
  calc ‖w‖ ^ j * ‖(iteratedFDerivWithin ℝ j a {0}ᶜ (g w)).compContinuousLinearMap fun _ ↦ g‖
      ≤ ‖w‖ ^ j * (‖iteratedFDerivWithin ℝ j a {0}ᶜ (g w)‖ * ∏ _i : Fin j, ‖g‖) := by
        gcongr
        exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖w‖ ^ j * (C j * t ^ j) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hgnorm j) (by positivity) hCnn
    _ = C j := by
        rw [ht_def, inv_pow, mul_comm (C j), ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hw0.ne'), one_mul]

/-! ### Dilation families -/

/-- **Dilation families.** If `f` is `C^N` away from `0`, bounded by `M`, equal to `c₁` on
`{0 < ‖w‖ < r₁}` and to `c₂` on `{r₂ < ‖w‖}`, then `w ↦ f(tw)` is a symbol of order `0` with
constants independent of `t > 0`. -/
theorem exists_isSymbolZero_dilation {f : V → F} (N : ℕ) (hf : ContDiffOn ℝ N f {0}ᶜ)
    {M : ℝ} (hM : ∀ w, ‖f w‖ ≤ M) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) {c₁ c₂ : F}
    (hlow : ∀ w : V, w ≠ 0 → ‖w‖ < r₁ → f w = c₁) (hhigh : ∀ w : V, r₂ < ‖w‖ → f w = c₂) :
    ∃ A : ℕ → ℝ, ∀ t : ℝ, 0 < t → IsSymbolZero N A (fun w ↦ f (t • w)) := by
  set K : Set V := {w | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂} with hK_def
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · exact (Metric.isBounded_closedBall (x := (0 : V)) (r := r₂)).subset fun w hw ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hw.2
  have hKs : K ⊆ {0}ᶜ := fun w hw h0 ↦ by
    have := hw.1
    rw [h0, norm_zero] at this
    linarith
  have hC : ∀ j : ℕ, ∃ C : ℝ, j ≤ N → ∀ w ∈ K, ‖iteratedFDerivWithin ℝ j f {0}ᶜ w‖ ≤ C := by
    intro j
    by_cases hj : j ≤ N
    · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
        ((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj)
          uniqueDiffOn_punctured).mono hKs)
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose C hC using hC
  refine ⟨fun j ↦ if j = 0 then M else r₂ ^ j * |C j|, fun t ht ↦ ?_⟩
  set g : V →L[ℝ] V := t • ContinuousLinearMap.id ℝ V with hg_def
  have hgapp : ∀ v, g v = t • v := fun v ↦ by simp [hg_def]
  have hpre : g ⁻¹' ({0}ᶜ : Set V) = {0}ᶜ := by
    ext v
    simp [hgapp, ht.ne']
  have hcomp : (fun w ↦ f (t • w)) = f ∘ g := by
    funext v
    simp [hgapp]
  refine ⟨?_, ?_⟩
  · rw [hcomp]
    exact hf.comp g.contDiff.contDiffOn (fun v hv ↦ by
      change g v ≠ 0
      rw [hgapp]
      exact smul_ne_zero ht.ne' (Set.mem_compl_singleton_iff.mp hv))
  · intro j hj w hw
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [ite_true, pow_zero, one_mul, norm_iteratedFDerivWithin_zero]
      exact hM _
    · rw [ite_eq_right hj0.ne']
      have hgw : g w ∈ ({0}ᶜ : Set V) := by
        change g w ≠ 0
        rw [hgapp]
        exact smul_ne_zero ht.ne' hw
      have key := g.iteratedFDerivWithin_comp_right hf uniqueDiffOn_punctured
        (by rw [hpre]; exact uniqueDiffOn_punctured) hgw (i := j) (by exact_mod_cast hj)
      rw [hpre] at key
      rw [hcomp, key]
      have hnorm : ‖g w‖ = t * ‖w‖ := by
        rw [hgapp, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      have hgnorm : ‖g‖ ≤ t := ContinuousLinearMap.opNorm_le_bound g ht.le fun v ↦ by
        rw [hgapp, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      by_cases hmid : g w ∈ K
      · have h1 := hC j hj (g w) hmid
        have h1' : ‖iteratedFDerivWithin ℝ j f {0}ᶜ (g w)‖ ≤ |C j| := h1.trans (le_abs_self _)
        calc ‖w‖ ^ j * ‖(iteratedFDerivWithin ℝ j f {0}ᶜ (g w)).compContinuousLinearMap
              fun _ ↦ g‖
            ≤ ‖w‖ ^ j * (‖iteratedFDerivWithin ℝ j f {0}ᶜ (g w)‖ * ∏ _i : Fin j, ‖g‖) := by
              gcongr
              exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ ‖w‖ ^ j * (|C j| * t ^ j) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact mul_le_mul h1' (pow_le_pow_left₀ (norm_nonneg _) hgnorm j) (by positivity)
                (abs_nonneg _)
          _ = (t * ‖w‖) ^ j * |C j| := by ring
          _ ≤ r₂ ^ j * |C j| := by
              have h2 : t * ‖w‖ ≤ r₂ := by rw [← hnorm]; exact hmid.2
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 j)
                (abs_nonneg _)
      · -- `f` is locally constant near `g w`, so the derivative vanishes
        have hzero : iteratedFDerivWithin ℝ j f {0}ᶜ (g w) = 0 := by
          have hmid' : ‖g w‖ < r₁ ∨ r₂ < ‖g w‖ := by
            by_contra hcon
            exact hmid ⟨le_of_not_gt fun h ↦ hcon (Or.inl h), le_of_not_gt fun h ↦ hcon (Or.inr h)⟩
          have hgw0 : g w ≠ 0 := hgw
          rcases hmid' with h | h
          · have hev : f =ᶠ[𝓝[({0}ᶜ : Set V)] (g w)] fun _ ↦ c₁ := by
              have hopen : {v : V | ‖v‖ < r₁} ∈ 𝓝 (g w) :=
                (isOpen_lt continuous_norm continuous_const).mem_nhds h
              filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with v hv hv0
              exact hlow v hv0 hv
            rw [hev.iteratedFDerivWithin_eq (hlow _ hgw0 h) j,
              iteratedFDerivWithin_const_of_ne hj0.ne']
            rfl
          · have hev : f =ᶠ[𝓝[({0}ᶜ : Set V)] (g w)] fun _ ↦ c₂ := by
              have hopen : {v : V | r₂ < ‖v‖} ∈ 𝓝 (g w) :=
                (isOpen_lt continuous_const continuous_norm).mem_nhds h
              filter_upwards [nhdsWithin_le_nhds hopen] with v hv
              exact hhigh v hv
            rw [hev.iteratedFDerivWithin_eq (hhigh _ h) j,
              iteratedFDerivWithin_const_of_ne hj0.ne']
            rfl
        rw [hzero]
        have h0 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (0 : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ V) F) (fun _ ↦ g)
        rw [norm_zero, zero_mul] at h0
        have h0' : ‖(0 : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ V) F).compContinuousLinearMap
            fun _ ↦ g‖ = 0 := le_antisymm h0 (norm_nonneg _)
        rw [h0', mul_zero]
        exact mul_nonneg (pow_nonneg (by linarith) j) (abs_nonneg _)

/-! ### Schwartz functions -/

omit [FiniteDimensional ℝ V] in
/-- Schwartz functions are symbols of order `0`, with the seminorms `‖w‖^j ‖D^j g‖ ≤ p_{j,j}(g)`
as constants. -/
theorem isSymbolZero_schwartz (g : SchwartzMap V F) (N : ℕ) :
    IsSymbolZero N (fun j ↦ SchwartzMap.seminorm ℝ j j g) (g : V → F) where
  contDiffOn := (g.smooth N).contDiffOn
  bound := fun j _ w hw ↦ by
    rw [iteratedFDerivWithin_of_isOpen j isOpen_compl_singleton (mem_punctured hw)]
    exact g.le_seminorm ℝ j j w

end General

/-! ### Application: the annular cutoffs `Ψ_ε` -/

section Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
open AnnularCutoff

omit [FiniteDimensional ℝ V] in
/-- `w ↦ η(‖w‖)` is `C^∞` away from the origin. -/
theorem contDiffOn_profile_norm {η : ℝ → ℝ} (hη : IsProfile η) :
    ContDiffOn ℝ ∞ (fun w : V ↦ η ‖w‖) {0}ᶜ := fun w hw ↦
  (hη.smooth.contDiffAt.comp w
    (contDiffAt_norm ℝ (Set.mem_compl_singleton_iff.mp hw))).contDiffWithinAt

omit [FiniteDimensional ℝ V] in
/-- `w ↦ η(1/‖w‖)` is `C^∞` away from the origin. -/
theorem contDiffOn_profile_inv_norm {η : ℝ → ℝ} (hη : IsProfile η) :
    ContDiffOn ℝ ∞ (fun w : V ↦ η (1 / ‖w‖)) {0}ᶜ := fun w hw ↦ by
  have hw0 : w ≠ 0 := Set.mem_compl_singleton_iff.mp hw
  refine (hη.smooth.contDiffAt.comp w ?_).contDiffWithinAt
  exact (contDiffAt_const (c := (1 : ℝ))).div (contDiffAt_norm ℝ hw0) (norm_ne_zero_iff.mpr hw0)

/-- The dilation family `w ↦ η(t‖w‖)` (`= η(‖w‖/ε)` for `t = ε⁻¹`) is a symbol of order `0`
uniformly in `t > 0`. -/
theorem exists_isSymbolZero_profileLow {η : ℝ → ℝ} (hη : IsProfile η) (N : ℕ) :
    ∃ A : ℕ → ℝ, ∀ t : ℝ, 0 < t → IsSymbolZero N A (fun w : V ↦ η (t * ‖w‖)) := by
  obtain ⟨B, -, hB⟩ := exists_bound hη
  obtain ⟨A, hA⟩ := exists_isSymbolZero_dilation (f := fun w : V ↦ η ‖w‖) N
    ((contDiffOn_profile_norm hη).of_le (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤))) (M := B)
    (fun w ↦ by rw [Real.norm_eq_abs]; exact hB _) (r₁ := 1 / 2) (r₂ := 1) (by norm_num)
    (by norm_num) (c₁ := 0) (c₂ := 1)
    (fun w _ hw ↦ hη.eq_zero _ hw.le) (fun w hw ↦ hη.eq_one _ hw.le)
  refine ⟨A, fun t ht ↦ (hA t ht).congr fun w ↦ ?_⟩
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht]

/-- The dilation family `w ↦ η(1/(t‖w‖))` is a symbol of order `0` uniformly in `t > 0`. -/
theorem exists_isSymbolZero_profileHigh {η : ℝ → ℝ} (hη : IsProfile η) (N : ℕ) :
    ∃ A : ℕ → ℝ, ∀ t : ℝ, 0 < t → IsSymbolZero N A (fun w : V ↦ η (1 / (t * ‖w‖))) := by
  obtain ⟨B, -, hB⟩ := exists_bound hη
  obtain ⟨A, hA⟩ := exists_isSymbolZero_dilation (f := fun w : V ↦ η (1 / ‖w‖)) N
    ((contDiffOn_profile_inv_norm hη).of_le (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤))) (M := B)
    (fun w ↦ by rw [Real.norm_eq_abs]; exact hB _) (r₁ := 1) (r₂ := 2) (by norm_num) (by norm_num)
    (c₁ := 1) (c₂ := 0)
    (fun w hw0 hw ↦ hη.eq_one _ (by
      rw [le_div_iff₀ (norm_pos_iff.mpr hw0), one_mul]; exact hw.le))
    (fun w hw ↦ hη.eq_zero _ (by
      have : 0 < ‖w‖ := by linarith
      rw [div_le_iff₀ this]; linarith))
  refine ⟨A, fun t ht ↦ (hA t ht).congr fun w ↦ ?_⟩
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht]

/-- **The annular cutoffs `Ψ_ε` are symbols of order `0` uniformly in `ε > 0`.** -/
theorem exists_isSymbolZero_cutoff {η : ℝ → ℝ} (hη : IsProfile η) (N : ℕ) :
    ∃ A : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → IsSymbolZero N A (cutoff η ε : V → ℝ) := by
  obtain ⟨A₁, hA₁⟩ := exists_isSymbolZero_profileLow (V := V) hη N
  obtain ⟨A₂, hA₂⟩ := exists_isSymbolZero_profileHigh (V := V) hη N
  refine ⟨mulConst A₁ A₂, fun ε hε ↦ ((hA₁ ε⁻¹ (inv_pos.mpr hε)).mul (hA₂ ε hε)).congr
    fun w ↦ ?_⟩
  simp only [cutoff, div_eq_inv_mul]

end Cutoff

/-! ### Application: the quartic symbol `m_I = w^I / Σ wᵢ⁴` -/

section Quartic

open QuarticSymbol

variable {n : ℕ}

/-- Homogeneity of degree `0`: `m_I(tw) = m_I(w)` for `t ≠ 0`, `|I| = 4`. -/
theorem quarticSymbol_smul {I : Fin n → ℕ} (hI : ∑ i, I i = 4) {t : ℝ} (ht : t ≠ 0)
    (w : EuclideanSpace ℝ (Fin n)) : symbol I (t • w) = symbol I w := by
  unfold symbol
  have h1 : ∏ i, (t • w) i ^ I i = t ^ 4 * ∏ i, w i ^ I i := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hI]
  have h2 : ∑ i, (t • w) i ^ 4 = t ^ 4 * ∑ i, w i ^ 4 := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [h1, h2, mul_div_mul_left _ _ (pow_ne_zero 4 ht)]

/-- `m_I` is `C^∞` away from the origin. -/
theorem contDiffOn_quarticSymbol (I : Fin n → ℕ) :
    ContDiffOn ℝ ∞ (symbol I) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := fun _ hw ↦
  (contDiffAt_symbol I (Set.mem_compl_singleton_iff.mp hw)).contDiffWithinAt

/-- **`m_I = w^I/Σwᵢ⁴` (`|I| = 4`) is a symbol of order `0`.** -/
theorem exists_isSymbolZero_quarticSymbol {I : Fin n → ℕ} (hI : ∑ i, I i = 4) (N : ℕ) :
    ∃ A : ℕ → ℝ, IsSymbolZero N A (symbol I) :=
  isSymbolZero_of_homogeneous N
    ((contDiffOn_quarticSymbol I).of_le (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤)))
    fun t ht w ↦ quarticSymbol_smul hI ht.ne' w

end Quartic

end SymbolClassZero

end
