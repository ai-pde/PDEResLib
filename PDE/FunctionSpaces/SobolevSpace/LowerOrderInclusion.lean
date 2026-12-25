import PDE.FunctionSpaces.SobolevSpace.HkSpaces
import PDE.FunctionSpaces.SobolevSpace.ChainRuleLipschitz
import PDE.FunctionSpaces.SobolevSpace.IteratedWeakDerivative
import PDE.FunctionSpaces.SobolevSpace.GradientInterpolationH2

/-!
# The inclusions `W^{k+1,p}(U) → W^{k,p}(U)` and `u ↦ ∂ᵢu : W^{k+1,p}(U) → W^{k,p}(U)`

For `u ∈ W^{k+1,p}(U)`:

* `Sobolev.WkpU.toLower h u` is `u` viewed in `W^{k₁,p}(U)` for `k₁ ≤ k₂` (same underlying class
  and the same weak derivatives: `toLp_toLower`, `derivtoLp_toLower`, `componentToLp_toLower`);
* `Sobolev.WkpU.derivElem u i` is the first weak partial `∂ᵢu` as an element of `W^{k,p}(U)`: its
  weak derivative along a tuple `s` of length `n ≤ k` is the weak derivative of `u` along
  `Fin.cons i s` (`derivtoLp_derivElem`), by the peeling lemma `isWeakMultiDerivU_tail`.

For `p = 2` the `W^{k,2}` norm is the `ℓ²` sum of the `L²` norms of all tuple derivatives
(`WkpU.norm_sq_eq_sum_components`), which gives the exact splitting

  `‖u‖²_{W^{k+1,2}} = Σ_{|s| = k+1} ‖D^s u‖²_{L²} + ‖u‖²_{W^{k,2}}`   (`norm_sq_eq_top_add_toLower_sq`),

the bounds `‖toLower u‖ ≤ ‖u‖`, `‖∂ᵢu‖_{W^{k,2}} ≤ ‖u‖_{W^{k+1,2}}` (`norm_toLower_le`,
`norm_derivElem_le`), the continuous linear inclusion `WkpU.toLowerCLM`, and the control of the
`W^{k+1,2}` norm by the `W^{k,2}` norms of `u` and of its first partials
(`norm_sq_le_toLower_add_derivElem`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ## The inclusion `W^{k₂,p} → W^{k₁,p}` -/

/-- `u ∈ W^{k₂,p}(U)` viewed as an element of `W^{k₁,p}(U)`, `k₁ ≤ k₂`. -/
noncomputable def WkpU.toLower {k₁ k₂ : ℕ} {p : ℝ≥0∞} (h : k₁ ≤ k₂) (u : WkpU d k₂ p U hU) :
    WkpU d k₁ p U hU :=
  ⟨u.val, WkpU.val_mem_of_order_le h u⟩

section toLower

variable {k₁ k₂ : ℕ} {p : ℝ≥0∞} (h : k₁ ≤ k₂)

theorem WkpU.toLower_val (u : WkpU d k₂ p U hU) : (WkpU.toLower h u).val = u.val := rfl

theorem WkpU.coe_toLower (u : WkpU d k₂ p U hU) :
    ((WkpU.toLower h u : WkpU d k₁ p U hU) : (Fin d → ℝ) → ℝ) = (u : (Fin d → ℝ) → ℝ) := rfl

theorem WkpU.toLower_add (u v : WkpU d k₂ p U hU) :
    WkpU.toLower h (u + v) = WkpU.toLower h u + WkpU.toLower h v := rfl

theorem WkpU.toLower_sub (u v : WkpU d k₂ p U hU) :
    WkpU.toLower h (u - v) = WkpU.toLower h u - WkpU.toLower h v := rfl

theorem WkpU.toLower_smul (c : ℝ) (u : WkpU d k₂ p U hU) :
    WkpU.toLower h (c • u) = c • WkpU.toLower h u := rfl

theorem WkpU.toLower_toLower {k₀ : ℕ} (h₀ : k₀ ≤ k₁) (u : WkpU d k₂ p U hU) :
    WkpU.toLower h₀ (WkpU.toLower h u) = WkpU.toLower (h₀.trans h) u := rfl

theorem WkpU.toLp_toLower [Fact (1 ≤ p)] (u : WkpU d k₂ p U hU) :
    WkpU.toLp (WkpU.toLower h u) = WkpU.toLp u := rfl

theorem WkpU.weakDeriv_toLower (u : WkpU d k₂ p U hU) (n : ℕ+) (hn : n ≤ k₁)
    (s : Fin n → Fin d) :
    WkpU.weakDeriv (WkpU.toLower h u) n hn s = WkpU.weakDeriv u n (hn.trans h) s := rfl

theorem WkpU.derivtoLp_toLower [Fact (1 ≤ p)] (u : WkpU d k₂ p U hU) (n : ℕ+) (hn : n ≤ k₁)
    (s : Fin n → Fin d) :
    WkpU.derivtoLp (WkpU.toLower h u) n hn s = WkpU.derivtoLp u n (hn.trans h) s := rfl

theorem WkpU.derivELpNorm_toLower (u : WkpU d k₂ p U hU) (n : ℕ) (hn : n ≤ k₁)
    (s : Fin n → Fin d) :
    WkpU.derivELpNorm (WkpU.toLower h u) n s = WkpU.derivELpNorm u n s := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [WkpU.derivELpNorm]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hn.trans h) h2
    · exact absurd hn h1
    · rfl

/-- The components (in `W^{k₁,2}`) of `toLower u` are components of `u`. -/
theorem WkpU.componentToLp_toLower (u : WkpU d k₂ 2 U hU) (n : Fin (k₁ + 1))
    (s : Fin n.val → Fin d) :
    WkpU.componentToLp (WkpU.toLower h u) ⟨n, s⟩ =
      WkpU.componentToLp u ⟨Fin.castLE (Nat.succ_le_succ h) n, s⟩ := by
  rcases n with ⟨_ | m, hn⟩
  · rfl
  · rfl

/-- One-step version of `componentToLp_toLower`. -/
theorem WkpU.componentToLp_toLower_succ {k : ℕ} (u : WkpU d (k + 1) 2 U hU) (n : Fin (k + 1))
    (s : Fin n.val → Fin d) :
    WkpU.componentToLp (WkpU.toLower (Nat.le_succ k) u) ⟨n, s⟩ =
      WkpU.componentToLp u ⟨Fin.castSucc n, s⟩ := by
  rcases n with ⟨_ | m, hn⟩
  · rfl
  · rfl

end toLower

/-! ## `‖u‖²_{W^{k,2}} = Σ_s ‖D^s u‖²` -/

/-- The `W^{k,2}(U)` norm squared is the sum of the squared `L²` norms of all components. -/
theorem WkpU.norm_sq_eq_sum_components {k : ℕ} (u : WkpU d k 2 U hU) :
    ‖u‖ ^ 2 = ∑ x : Σ n : Fin (k + 1), Fin n.val → Fin d, ‖WkpU.componentToLp u x‖ ^ 2 := by
  rw [← WkpU.norm_toPiLp_eq u, PiLp.norm_sq_eq_of_L2]

/-- **Top-order splitting**: `‖u‖²_{W^{k+1,2}} = Σ_{|s|=k+1} ‖D^s u‖² + ‖u‖²_{W^{k,2}}`. -/
theorem WkpU.norm_sq_eq_top_add_toLower_sq {k : ℕ} (u : WkpU d (k + 1) 2 U hU) :
    ‖u‖ ^ 2 = (∑ s : Fin (k + 1) → Fin d,
        ‖WkpU.derivtoLp u ⟨k + 1, Nat.succ_pos k⟩ le_rfl s‖ ^ 2)
      + ‖WkpU.toLower (Nat.le_succ k) u‖ ^ 2 := by
  rw [WkpU.norm_sq_eq_sum_components, WkpU.norm_sq_eq_sum_components,
    ← Finset.univ_sigma_univ, Finset.sum_sigma, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    Fin.sum_univ_castSucc, add_comm]
  congr 1
  all_goals first
    | rfl
    | (refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
       rw [WkpU.componentToLp_toLower_succ])

theorem WkpU.norm_toLower_le {k : ℕ} (u : WkpU d (k + 1) 2 U hU) :
    ‖WkpU.toLower (Nat.le_succ k) u‖ ≤ ‖u‖ := by
  obtain ⟨S, hS0, hu⟩ : ∃ S : ℝ, 0 ≤ S ∧ ‖u‖ ^ 2 = S + ‖WkpU.toLower (Nat.le_succ k) u‖ ^ 2 :=
    ⟨_, Finset.sum_nonneg fun _ _ => sq_nonneg _, WkpU.norm_sq_eq_top_add_toLower_sq u⟩
  have h2 : ‖WkpU.toLower (Nat.le_succ k) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by rw [hu]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- `‖u‖_{W^{k+1,2}} ≤ (Σ_{|s|=k+1} ‖D^s u‖²)^{1/2} + ‖u‖_{W^{k,2}}`. -/
theorem WkpU.norm_le_sqrt_top_add_toLower {k : ℕ} (u : WkpU d (k + 1) 2 U hU) :
    ‖u‖ ≤ Real.sqrt (∑ s : Fin (k + 1) → Fin d,
        ‖WkpU.derivtoLp u ⟨k + 1, Nat.succ_pos k⟩ le_rfl s‖ ^ 2)
      + ‖WkpU.toLower (Nat.le_succ k) u‖ := by
  set A := Real.sqrt (∑ s : Fin (k + 1) → Fin d,
    ‖WkpU.derivtoLp u ⟨k + 1, Nat.succ_pos k⟩ le_rfl s‖ ^ 2) with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = ∑ s : Fin (k + 1) → Fin d,
      ‖WkpU.derivtoLp u ⟨k + 1, Nat.succ_pos k⟩ le_rfl s‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h := WkpU.norm_sq_eq_top_add_toLower_sq u
  rw [← hA2] at h
  have hB0 : 0 ≤ ‖WkpU.toLower (Nat.le_succ k) u‖ := norm_nonneg _
  nlinarith [norm_nonneg u, mul_nonneg hA0 hB0]

/-- The inclusion `W^{k+1,2}(U) → W^{k,2}(U)` as a continuous linear map (norm `≤ 1`). -/
noncomputable def WkpU.toLowerCLM (k : ℕ) : WkpU d (k + 1) 2 U hU →L[ℝ] WkpU d k 2 U hU :=
  LinearMap.mkContinuous
    { toFun := WkpU.toLower (Nat.le_succ k)
      map_add' := WkpU.toLower_add _
      map_smul' := WkpU.toLower_smul _ } 1 (fun u => by
        rw [one_mul]; exact WkpU.norm_toLower_le u)

@[simp] theorem WkpU.toLowerCLM_apply {k : ℕ} (u : WkpU d (k + 1) 2 U hU) :
    WkpU.toLowerCLM k u = WkpU.toLower (Nat.le_succ k) u := rfl

/-! ## The first partial `∂ᵢu` as an element of `W^{k,p}(U)` -/

section derivElem

variable {k : ℕ} {p : ℝ≥0∞}

theorem one_le_succ_pnat (k : ℕ) : ((1 : ℕ+) : ℕ) ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)

/-- The weak derivative of `∂ᵢu` along `s` is the weak derivative of `u` along `Fin.cons i s`. -/
theorem WkpU.isWeakMultiDerivU_weakDerivClass_cons (u : WkpU d (k + 1) p U hU) (i : Fin d)
    {n : ℕ} (hn : n + 1 ≤ k + 1) (s : Fin n → Fin d) :
    IsWeakMultiDerivU U s (WkpU.weakDerivClass u 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i))
      (WkpU.weakDerivClass u ⟨n + 1, Nat.succ_pos n⟩ hn (Fin.cons i s)) := by
  have hg : IsWeakMultiDerivU U (fun _ : Fin 1 => (Fin.cons i s : Fin (n + 1) → Fin d) 0) u.val
      (WkpU.weakDerivClass u 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i)) := by
    rw [Fin.cons_zero]
    exact WeakmultiderivU_spec U u.val (fun _ : Fin 1 => i)
      (WkpU.hasWeakDeriv u 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i))
  have hh : IsWeakMultiDerivU U (Fin.cons i s : Fin (n + 1) → Fin d) u.val
      (WkpU.weakDerivClass u ⟨n + 1, Nat.succ_pos n⟩ hn (Fin.cons i s)) :=
    WeakmultiderivU_spec U u.val (Fin.cons i s)
      (WkpU.hasWeakDeriv u ⟨n + 1, Nat.succ_pos n⟩ hn (Fin.cons i s))
  have h := isWeakMultiDerivU_tail (Fin.cons i s : Fin (n + 1) → Fin d) hg hh
  rw [Fin.tail_cons] at h
  exact h

/-- `∂ᵢu ∈ W^{k,p}(U)` for `u ∈ W^{k+1,p}(U)`. -/
theorem WkpU.weakDerivClass_one_mem (u : WkpU d (k + 1) p U hU) (i : Fin d) :
    WkpU.weakDerivClass u 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i) ∈ WkpU d k p U hU := by
  refine ⟨WkpU.weakDeriv_memLp u 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i), ?_⟩
  rintro ⟨n, hpos⟩ hn s
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hn' : n + 1 + 1 ≤ k + 1 := by
    have : n + 1 ≤ k := hn
    omega
  have hw := WkpU.isWeakMultiDerivU_weakDerivClass_cons u i hn' (s : Fin (n + 1) → Fin d)
  refine ⟨⟨_, hw⟩, ?_⟩
  have huniq := WeakmultiderivU_unique hU (s : Fin (n + 1) → Fin d) _ ⟨_, hw⟩ _ hw
  exact (memLp_congr_ae huniq).mpr
    (WkpU.weakDeriv_memLp u ⟨n + 1 + 1, Nat.succ_pos _⟩ hn' (Fin.cons i s))

/-- The first weak partial `∂ᵢu` of `u ∈ W^{k+1,p}(U)`, as an element of `W^{k,p}(U)`. -/
noncomputable def WkpU.derivElem (u : WkpU d (k + 1) p U hU) (i : Fin d) : WkpU d k p U hU :=
  ⟨WkpU.weakDerivClass u 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i),
    WkpU.weakDerivClass_one_mem u i⟩

theorem WkpU.derivElem_val (u : WkpU d (k + 1) p U hU) (i : Fin d) :
    (WkpU.derivElem u i).val = WkpU.weakDerivClass u 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i) :=
  rfl

/-- The underlying function of `∂ᵢu ∈ W^{k,p}` is the weak derivative `∂ᵢu`. -/
theorem WkpU.coe_derivElem (u : WkpU d (k + 1) p U hU) (i : Fin d) :
    ((WkpU.derivElem u i : WkpU d k p U hU) : (Fin d → ℝ) → ℝ) =
      (WkpU.weakDeriv u 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i) : (Fin d → ℝ) → ℝ) := rfl

theorem WkpU.derivElem_toLower (u : WkpU d (k + 2) p U hU) (i : Fin d) :
    WkpU.derivElem (WkpU.toLower (Nat.le_succ (k + 1)) u) i =
      WkpU.toLower (Nat.le_succ k) (WkpU.derivElem u i) := rfl

theorem WkpU.derivElem_sub [Fact (1 ≤ p)] (u v : WkpU d (k + 1) p U hU) (i : Fin d) :
    WkpU.derivElem (u - v) i = WkpU.derivElem u i - WkpU.derivElem v i := by
  apply Subtype.ext
  apply Subtype.ext
  apply AEEqFun.ext
  have h1 := WkpU.weakDeriv_add (u - v) v 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i)
  rw [sub_add_cancel] at h1
  have h2 : ((WkpU.derivElem u i - WkpU.derivElem v i : WkpU d k p U hU) :
      (Fin d → ℝ) → ℝ) =ᵐ[μU d U] fun x =>
        (WkpU.weakDeriv u 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i) : (Fin d → ℝ) → ℝ) x -
        (WkpU.weakDeriv v 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i) : (Fin d → ℝ) → ℝ) x :=
    AEEqFun.coeFn_sub _ _
  refine EventuallyEq.trans ?_ h2.symm
  filter_upwards [h1] with x hx
  show (WkpU.weakDeriv (u - v) 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i) :
    (Fin d → ℝ) → ℝ) x = _
  linarith

theorem WkpU.derivElem_add [Fact (1 ≤ p)] (u v : WkpU d (k + 1) p U hU) (i : Fin d) :
    WkpU.derivElem (u + v) i = WkpU.derivElem u i + WkpU.derivElem v i := by
  have h := WkpU.derivElem_sub (u + v) v i
  rw [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

theorem WkpU.derivElem_smul [Fact (1 ≤ p)] (c : ℝ) (u : WkpU d (k + 1) p U hU) (i : Fin d) :
    WkpU.derivElem (c • u) i = c • WkpU.derivElem u i := by
  apply Subtype.ext
  apply Subtype.ext
  apply AEEqFun.ext
  have h1 := WkpU.weakDeriv_smul c u 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i)
  have h2 : ((c • WkpU.derivElem u i : WkpU d k p U hU) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => c • (WkpU.weakDeriv u 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i) :
        (Fin d → ℝ) → ℝ) x :=
    AEEqFun.coeFn_smul _ _
  exact h1.trans h2.symm

theorem WkpU.toLp_derivElem [Fact (1 ≤ p)] (u : WkpU d (k + 1) p U hU) (i : Fin d) :
    WkpU.toLp (WkpU.derivElem u i) = WkpU.derivtoLp u 1 (one_le_succ_pnat k) (fun _ => i) := by
  apply Lp.ext
  refine (WkpU.memLp (WkpU.derivElem u i)).coeFn_toLp.trans ?_
  exact (WkpU.weakDeriv_memLp u 1 (one_le_succ_pnat k) (fun _ => i)).coeFn_toLp.symm

theorem WkpU.weakDeriv_derivElem_ae (u : WkpU d (k + 1) p U hU) (i : Fin d) (n : ℕ+)
    (hn : n ≤ k) (s : Fin n → Fin d) :
    (WkpU.weakDeriv (WkpU.derivElem u i) n hn s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (WkpU.weakDeriv u ⟨n + 1, Nat.succ_pos n⟩ (Nat.succ_le_succ hn) (Fin.cons i s) :
        (Fin d → ℝ) → ℝ) :=
  WeakmultiderivU_unique hU s (WkpU.derivElem u i).val (WkpU.hasWeakDeriv _ n hn s) _
    (WkpU.isWeakMultiDerivU_weakDerivClass_cons u i (Nat.succ_le_succ hn) s)

theorem WkpU.derivtoLp_derivElem [Fact (1 ≤ p)] (u : WkpU d (k + 1) p U hU) (i : Fin d) (n : ℕ+)
    (hn : n ≤ k) (s : Fin n → Fin d) :
    WkpU.derivtoLp (WkpU.derivElem u i) n hn s =
      WkpU.derivtoLp u ⟨n + 1, Nat.succ_pos n⟩ (Nat.succ_le_succ hn) (Fin.cons i s) := by
  apply Lp.ext
  refine (WkpU.weakDeriv_memLp (WkpU.derivElem u i) n hn s).coeFn_toLp.trans ?_
  refine (WkpU.weakDeriv_derivElem_ae u i n hn s).trans ?_
  exact (WkpU.weakDeriv_memLp u _ _ _).coeFn_toLp.symm

end derivElem

/-! ## Norm bounds for `∂ᵢu` (`p = 2`) -/

/-- The index map `⟨n, s⟩ ↦ ⟨n + 1, Fin.cons i s⟩` from the components of `W^{k,2}` to those of
`W^{k+1,2}`. -/
def consIndex {k : ℕ} (i : Fin d) (x : Σ n : Fin (k + 1), Fin n.val → Fin d) :
    Σ n : Fin (k + 2), Fin n.val → Fin d :=
  ⟨x.1.succ, Fin.cons i x.2⟩

theorem consIndex_injective {k : ℕ} (i : Fin d) :
    Function.Injective (consIndex (d := d) (k := k) i) := by
  rintro ⟨n, s⟩ ⟨n', s'⟩ h
  simp only [consIndex, Sigma.mk.injEq] at h
  obtain ⟨hn, hs⟩ := h
  have hn' : n = n' := Fin.succ_injective _ hn
  subst hn'
  simp only [heq_eq_eq] at hs
  have := congrArg Fin.tail hs
  simp only [Fin.tail_cons] at this
  rw [this]

/-- The components of `∂ᵢu` are components of `u`. -/
theorem WkpU.componentToLp_derivElem {k : ℕ} (u : WkpU d (k + 1) 2 U hU) (i : Fin d)
    (x : Σ n : Fin (k + 1), Fin n.val → Fin d) :
    WkpU.componentToLp (WkpU.derivElem u i) x = WkpU.componentToLp u (consIndex i x) := by
  rcases x with ⟨⟨_ | m, hn⟩, s⟩
  · show WkpU.toLp (WkpU.derivElem u i) =
      WkpU.derivtoLp u (⟨0 + 1, Nat.succ_pos 0⟩ : ℕ+) _ (Fin.cons i s)
    rw [WkpU.toLp_derivElem]
    have hs : (fun _ : Fin 1 => i) = Fin.cons i s := by
      funext j
      rw [Fin.fin_one_eq_zero j, Fin.cons_zero]
    exact congrArg _ hs
  · show WkpU.derivtoLp (WkpU.derivElem u i) (⟨m + 1, Nat.succ_pos m⟩ : ℕ+) _ s =
      WkpU.derivtoLp u (⟨m + 1 + 1, Nat.succ_pos _⟩ : ℕ+) _ (Fin.cons i s)
    exact WkpU.derivtoLp_derivElem u i ⟨m + 1, Nat.succ_pos m⟩ _ s

/-- `‖∂ᵢu‖_{W^{k,2}} ≤ ‖u‖_{W^{k+1,2}}`. -/
theorem WkpU.norm_derivElem_le {k : ℕ} (u : WkpU d (k + 1) 2 U hU) (i : Fin d) :
    ‖WkpU.derivElem u i‖ ≤ ‖u‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  calc ‖WkpU.derivElem u i‖ ^ 2
      = ∑ x : Σ n : Fin (k + 1), Fin n.val → Fin d,
          ‖WkpU.componentToLp (WkpU.derivElem u i) x‖ ^ 2 := WkpU.norm_sq_eq_sum_components _
    _ = ∑ x : Σ n : Fin (k + 1), Fin n.val → Fin d,
          ‖WkpU.componentToLp u (consIndex i x)‖ ^ 2 := by
        simp only [WkpU.componentToLp_derivElem]
    _ = ∑ y ∈ Finset.univ.image (consIndex (k := k) i), ‖WkpU.componentToLp u y‖ ^ 2 := by
        rw [Finset.sum_image (fun x _ y _ h => consIndex_injective i h)]
    _ ≤ ∑ y : Σ n : Fin (k + 2), Fin n.val → Fin d, ‖WkpU.componentToLp u y‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    _ = ‖u‖ ^ 2 := (WkpU.norm_sq_eq_sum_components u).symm

/-- **Control of the `W^{k+1,2}` norm by lower-order norms**:
`‖u‖²_{W^{k+1,2}} ≤ ‖u‖²_{W^{k,2}} + d^{k+1} Σᵢ ‖∂ᵢu‖²_{W^{k,2}}`. -/
theorem WkpU.norm_sq_le_toLower_add_derivElem {k : ℕ} (u : WkpU d (k + 1) 2 U hU) :
    ‖u‖ ^ 2 ≤ ‖WkpU.toLower (Nat.le_succ k) u‖ ^ 2 +
      (d : ℝ) ^ (k + 1) * ∑ i, ‖WkpU.derivElem u i‖ ^ 2 := by
  rw [WkpU.norm_sq_eq_top_add_toLower_sq, add_comm]
  gcongr
  -- each top-order component `D^s u` is a component of `∂_{s 0} u`
  have hcomp : ∀ s : Fin (k + 1) → Fin d,
      ‖WkpU.derivtoLp u ⟨k + 1, Nat.succ_pos k⟩ le_rfl s‖ ^ 2 ≤
        ∑ i, ‖WkpU.derivElem u i‖ ^ 2 := by
    intro s
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ‖WkpU.derivElem u i‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ (s 0)))
    have hs : s = Fin.cons (s 0) (Fin.tail s) := (Fin.cons_self_tail s).symm
    have hle : ‖WkpU.derivtoLp u ⟨k + 1, Nat.succ_pos k⟩ le_rfl s‖ ≤
        ‖WkpU.derivElem u (s 0)‖ := by
      cases k with
      | zero =>
        have hs1 : (fun _ : Fin 1 => s 0) = s := by
          funext j
          rw [Fin.fin_one_eq_zero j]
        have e : WkpU.derivtoLp u 1 (one_le_succ_pnat 0) (fun _ => s 0) =
            WkpU.derivtoLp u ⟨0 + 1, Nat.succ_pos 0⟩ le_rfl s := congrArg _ hs1
        rw [← e, ← WkpU.toLp_derivElem]
        exact WkpU.norm_toLp_le _
      | succ k =>
        have e : WkpU.derivtoLp u (⟨k + 1 + 1, Nat.succ_pos _⟩ : ℕ+) le_rfl s =
            WkpU.derivtoLp (WkpU.derivElem u (s 0)) (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) le_rfl
              (Fin.tail s) :=
          (congrArg (WkpU.derivtoLp u (⟨k + 1 + 1, Nat.succ_pos _⟩ : ℕ+) le_rfl) hs).trans
            (WkpU.derivtoLp_derivElem u (s 0) (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) le_rfl
              (Fin.tail s)).symm
        rw [e]
        exact WkpU.norm_derivtoLp_le _ _ _ _
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  calc ∑ s : Fin (k + 1) → Fin d, ‖WkpU.derivtoLp u ⟨k + 1, Nat.succ_pos k⟩ le_rfl s‖ ^ 2
      ≤ ∑ _s : Fin (k + 1) → Fin d, ∑ i, ‖WkpU.derivElem u i‖ ^ 2 :=
        Finset.sum_le_sum fun s _ => hcomp s
    _ = (d : ℝ) ^ (k + 1) * ∑ i, ‖WkpU.derivElem u i‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end Sobolev
