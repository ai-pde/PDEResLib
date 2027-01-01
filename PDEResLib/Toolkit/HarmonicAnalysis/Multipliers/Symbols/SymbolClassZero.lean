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

/-! ### Dilations -/

/-- Scaling: `‖w‖^j ‖D^j(f(t·))(w)‖ ≤ ‖tw‖^j ‖D^j f(tw)‖` for `t > 0`, `w ≠ 0`. -/
theorem pow_mul_norm_iteratedFDerivWithin_comp_smul_le {f : V → F} (hf : ContDiffOn ℝ N f {0}ᶜ)
    {t : ℝ} (ht : 0 < t) {j : ℕ} (hj : j ≤ N) {w : V} (hw : w ≠ 0) :
    ‖w‖ ^ j * ‖iteratedFDerivWithin ℝ j (fun v ↦ f (t • v)) {0}ᶜ w‖ ≤
      ‖t • w‖ ^ j * ‖iteratedFDerivWithin ℝ j f {0}ᶜ (t • w)‖ := by
  set g : V →L[ℝ] V := t • ContinuousLinearMap.id ℝ V
  have hpre : g ⁻¹' ({0}ᶜ : Set V) = {0}ᶜ := by
    ext v
    simp [g, ht.ne']
  have key := g.iteratedFDerivWithin_comp_right hf uniqueDiffOn_punctured
    (by rw [hpre]; exact uniqueDiffOn_punctured) (mem_punctured (smul_ne_zero ht.ne' hw)) (i := j)
    (by exact_mod_cast hj)
  rw [hpre] at key
  have hg : ‖g‖ ≤ t := by
    refine (norm_smul_le t (ContinuousLinearMap.id ℝ V)).trans ?_
    rw [Real.norm_of_nonneg ht.le]
    exact mul_le_of_le_one_right ht.le ContinuousLinearMap.norm_id_le
  change ‖w‖ ^ j * ‖iteratedFDerivWithin ℝ j (f ∘ g) {0}ᶜ w‖ ≤ _
  rw [key, norm_smul, Real.norm_of_nonneg ht.le]
  calc _ ≤ ‖w‖ ^ j * (‖iteratedFDerivWithin ℝ j f {0}ᶜ (t • w)‖ * ∏ _i : Fin j, t) := by
        gcongr
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        gcongr
        rfl
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

/-- Dilations preserve symbols of order `0`, with the same constants. -/
theorem IsSymbolZero.comp_smul {f : V → F} (hf : IsSymbolZero N A f) {t : ℝ} (ht : 0 < t) :
    IsSymbolZero N A (fun w ↦ f (t • w)) where
  contDiffOn := hf.contDiffOn.comp (contDiff_const_smul t).contDiffOn
    fun _ hw ↦ mem_punctured (smul_ne_zero ht.ne' hw)
  bound := fun j hj _ hw ↦ (pow_mul_norm_iteratedFDerivWithin_comp_smul_le hf.contDiffOn ht hj
    hw).trans (hf.bound j hj _ (smul_ne_zero ht.ne' hw))

/-- The quantities `‖w‖^j ‖D^j f(w)‖`, `j ≤ N`, are bounded on compact subsets of `{0}ᶜ`. -/
theorem exists_pow_mul_norm_iteratedFDerivWithin_le {f : V → F} (hf : ContDiffOn ℝ N f {0}ᶜ)
    {K : Set V} (hK : IsCompact K) (hK0 : K ⊆ {0}ᶜ) :
    ∃ C : ℕ → ℝ, ∀ j ≤ N, ∀ w ∈ K, ‖w‖ ^ j * ‖iteratedFDerivWithin ℝ j f {0}ᶜ w‖ ≤ C j := by
  have h (j : ℕ) (hj : j ≤ N) :
      ∃ C, ∀ w ∈ K, ‖w‖ ^ j * ‖iteratedFDerivWithin ℝ j f {0}ᶜ w‖ ≤ C := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun w ↦
      ‖w‖ ^ j * ‖iteratedFDerivWithin ℝ j f {0}ᶜ w‖) ((continuous_norm.pow j).continuousOn.mul
        ((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj)
          uniqueDiffOn_punctured).mono hK0).norm)
    exact ⟨C, fun w hw ↦ (Real.le_norm_self _).trans (hC w hw)⟩
  choose! C hC using h
  exact ⟨C, hC⟩

/-! ### Homogeneous functions -/

variable [FiniteDimensional ℝ V]

/-- A function which is `C^N` away from the origin and homogeneous of degree `0` is a symbol of
order `0`. -/
theorem isSymbolZero_of_homogeneous {a : V → F} (N : ℕ) (ha : ContDiffOn ℝ N a {0}ᶜ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ w : V, a (t • w) = a w) :
    ∃ A : ℕ → ℝ, IsSymbolZero N A a := by
  obtain ⟨C, hC⟩ := exists_pow_mul_norm_iteratedFDerivWithin_le ha (isCompact_sphere (0 : V) 1)
    fun θ hθ ↦ mem_punctured (ne_zero_of_mem_unit_sphere ⟨θ, hθ⟩)
  refine ⟨C, ha, fun j hj w hw ↦ ?_⟩
  have ht : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw)
  have h := pow_mul_norm_iteratedFDerivWithin_comp_smul_le ha ht hj hw
  rw [funext (hhom _ ht)] at h
  exact h.trans (hC j hj _ (by simp [norm_smul, hw]))

/-! ### Dilation families -/

/-- **Dilation families.** If `f` is `C^N` away from `0`, bounded by `M`, equal to `c₁` on
`{0 < ‖w‖ < r₁}` and to `c₂` on `{r₂ < ‖w‖}`, then `w ↦ f(tw)` is a symbol of order `0` with
constants independent of `t > 0`. -/
theorem exists_isSymbolZero_dilation {f : V → F} (N : ℕ) (hf : ContDiffOn ℝ N f {0}ᶜ)
    {M : ℝ} (hM : ∀ w, ‖f w‖ ≤ M) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) {c₁ c₂ : F}
    (hlow : ∀ w : V, w ≠ 0 → ‖w‖ < r₁ → f w = c₁) (hhigh : ∀ w : V, r₂ < ‖w‖ → f w = c₂) :
    ∃ A : ℕ → ℝ, ∀ t : ℝ, 0 < t → IsSymbolZero N A (fun w ↦ f (t • w)) := by
  have _ := hr₁₂
  have hK : IsCompact {w : V | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂} :=
    (isCompact_closedBall (0 : V) r₂).of_isClosed_subset ((isClosed_le continuous_const
      continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun w hw ↦ mem_closedBall_zero_iff.mpr hw.2
  obtain ⟨C, hC⟩ := exists_pow_mul_norm_iteratedFDerivWithin_le hf hK
    fun w hw ↦ mem_punctured (norm_pos_iff.mp (hr₁.trans_le hw.1))
  refine ⟨fun j ↦ if j = 0 then M else |C j|, fun t ht ↦ IsSymbolZero.comp_smul ⟨hf,
    fun j hj w hw ↦ ?_⟩ ht⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · simpa using hM w
  rw [ite_eq_right hj0]
  by_cases hwK : r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂
  · exact (hC j hj w hwK).trans (le_abs_self _)
  -- outside the annulus `f` is locally constant
  have hev : ∃ c, f =ᶠ[𝓝 w] fun _ ↦ c := by
    rcases lt_or_ge ‖w‖ r₁ with h | h
    · refine ⟨c₁, ?_⟩
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h,
        isOpen_compl_singleton.mem_nhds hw] with v hv hv0 using hlow v hv0 hv
    · refine ⟨c₂, ?_⟩
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (not_le.mp fun h' ↦ hwK ⟨h, h'⟩)] with v hv using hhigh v hv
  obtain ⟨c, hc⟩ := hev
  rw [iteratedFDerivWithin_of_isOpen j isOpen_compl_singleton (mem_punctured hw),
    (hc.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_of_ne hj0]
  simp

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
