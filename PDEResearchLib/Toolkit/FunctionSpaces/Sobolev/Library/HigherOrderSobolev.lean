import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevCalculus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces
import Mathlib.Data.Sym.Card
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities

/-!
# `W^{k,p}(U)` and `Hᵏ(U)` in multi-index form; classical elements; `Lᵖ` limits of products

The Library's `WkpU d k p U hU` indexes weak derivatives by **ordered tuples** `s : Fin n → Fin d`
and its norm is the tuple-indexed one (`WkpU.eNorm`); for `p = 2` its inner product
`HkU.innerFormula` counts a mixed derivative once per ordering of its directions. The textbook
(Evans §5.2) objects are indexed by **multi-indices** `α : Fin d → ℕ`, `|α| = Σᵢ αᵢ`. This file
adds them on top of the Library encoding:

* `Sobolev.WkpU.multiWeakDeriv u α = Dᵅu` — the weak derivative along the tuple
  `MultiIndex.toTuple α` (`u` itself for `α = 0`, `0` for `|α| > k`), with its exit
  `WkpU.isWeakMultiDerivU_multiWeakDeriv`;
* `Sobolev.WkpU.norm_eq_sup_multi_top` — `‖u‖_{W^{k,∞}(U)} = max_{|α| ≤ k} ‖Dᵅu‖_{L^∞(U)}`, and
  `WkpU.exists_limit_of_cauchy_top` — completeness of `W^{k,∞}(U)` in sequential form;
* `Sobolev.HkU.multiInner u v = Σ_{|α| ≤ k} ∫_U Dᵅu Dᵅv`, packaged as `HkU.multiInnerCore`
  (`InnerProductSpace.Core`), its norm `HkU.multiNorm`, the comparisons with the Library norm
  (`HkU.norm_le_multiNorm`, `HkU.multiNorm_le_norm`) and completeness
  (`HkU.exists_limit_of_cauchy_multiNorm`);
* classical elements: `Sobolev.isWeakMultiDerivU_contClass_of_le` (weak = classical derivatives of
  `C^k` functions), `contClass_mem_WkpU_of_hasCompactSupport`, and the density
  `Sobolev.WkpU0_univ_eq_top` of `C_c^∞(ℝᵈ)` in `W^{k,p}(ℝᵈ)`;
* component bookkeeping: `WkpU.derivELpNorm_le_enorm`,
  `WkpU.exists_ae_eq_weakDeriv_toLower_of_derivELpNorm_le`, `WkpU.tendsto_eLpNorm_sub_of_tendsto_norm`
  and its converse `WkpU.tendsto_norm_zero_of_derivELpNorm` (componentwise criterion, any order);
* multi-index derivatives determine the iterated derivative of a `C^ω` function:
  `MultiIndex.iteratedFDeriv_eq_of_toTuple_eq` (any basis), `iteratedFDeriv_eq_of_multiDeriv_eq`
  (`ℝⁿ`, Evans' `Dᵅ = HolderSpace.multiDeriv α`);
* the defining equation of `W₀^{k,p}(U)` as a closure of test functions:
  `Sobolev.mem_WkpU0_iff_mem_closure`;
* injectivity of `W^{k,p}(U) → L¹(U)` in `eLpNorm` form: `Sobolev.WkpU.eq_zero_of_eLpNorm_one_eq_zero`;
* measure-theoretic tools on a general measure space: `ae_eq_of_tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub`
  (uniqueness of `Lᵖ`/`L^q` limits) and `tendsto_eLpNorm_mul_sub` (`fₙgₙ → fg` in `L¹`).

Encoding decision: `Dᵅu` is an `Lp_locU d 1 U` class, the type of the Library's weak derivatives
(`WeakmultiderivU`, `WkpU.weakDerivClass`), and all multi-index norms are written as `eLpNorm` of it
(no separate norm definitions); multi-index sums run over `MultiIndex.ofOrderLE d k`.

Adapted from the reference snapshot: `PDE/FunctionSpaces/SobolevSpace/{WkinftyMultiIndexNorm,
HkMultiIndexInner,WeakDerivativePermutation,ClassicalWeakDerivatives,ContDiffCompactSupportWkpU,
WkpLqLipschitz,FractionalEmbeddingSharpnessConcentration,TraceIntegrationByPartsLp,
L1EmbeddingFiniteMeasure,ProductRuleSobolev,TestFunctionsDenseWkp}.lean`,
`PDE/Background/CalculusMeasureTheory/LpLimitUniqueness.lean`.
-/

namespace Library

/-! ## L82: Higher-order Sobolev spaces in multi-index form: `Dᵅu`, the textbook `Hᵏ(U)` inner product and norm, classical elements, density of test functions in `W^{k,p}(ℝᵈ)` -/

section
open MeasureTheory Filter Topology
open scoped ENNReal

end

section
open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-! ### Measure and norm bookkeeping -/

/-- [tbnode: ref:cd6da188cb0623759c50c013] If `U ⊆ ℝᵈ` is bounded, Lebesgue measure restricted
to `U` is a finite measure.
Reference: `Sobolev.isFiniteMeasure_μU_of_isBounded`
(`PDE/FunctionSpaces/SobolevSpace/L1EmbeddingFiniteMeasure.lean`); this is
`Library.Sobolev.measure_lt_top_of_isBounded` in `IsFiniteMeasure` form. -/
theorem isFiniteMeasure_μU_of_isBounded (hb : Bornology.IsBounded U) : IsFiniteMeasure (μU d U) :=
  ⟨measure_lt_top_of_isBounded hb⟩

/-! ### Bounded functions in `Lᵖ(U)` -/

variable {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞}

/-! ### Classical elements -/

/-- [tbnode: ref:6c17bd493f5b18de76561e88] **Schwarz's theorem for tuples**: `∂^{s ∘ σ} φ = ∂^s φ` for smooth `φ : ℝᵈ → ℝ` and every
permutation `σ` of the positions of the tuple `s`. -/
theorem iterDerivAlong_comp_perm {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) {n : ℕ} (s : Fin n → Fin d)
    (σ : Equiv.Perm (Fin n)) : iterDerivAlong φ (s ∘ σ) = iterDerivAlong φ s := by
  have hsucc : ∀ m : ℕ, ContDiff ℝ (m + 1) φ := fun m => hφ.of_le (by exact_mod_cast le_top)
  have hsmooth : ∀ {m : ℕ} (r : Fin m → Fin d),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iterDerivAlong φ r) := by
    intro m r
    refine contDiff_infty.2 fun j => ?_
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Fin d → ℝ) ℝ (unitSeq r)).contDiff.comp
      ((hφ.of_le (by exact_mod_cast le_top) : ContDiff ℝ (j + m) φ).iteratedFDeriv_right
        (by exact_mod_cast le_rfl))
  -- symmetry of mixed second derivatives
  have hsymm : ∀ {ψ : (Fin d → ℝ) → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      ∀ (a b : Fin d) (x : Fin d → ℝ),
      fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single b 1)) x (Pi.single a 1) =
        fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single a 1)) x (Pi.single b 1) := by
    intro ψ hψ a b x
    have hx : ContDiffAt ℝ 2 ψ x := (hψ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have h1 : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
      (hx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [fderiv_clm_apply h1 (differentiableAt_const _),
      fderiv_clm_apply h1 (differentiableAt_const _)]
    simp
    exact hx.isSymmSndFDerivAt (by simp) _ _
  have hss : ∀ {m : ℕ} (s : Fin (m + 2) → Fin d) (x : Fin d → ℝ),
      iterDerivAlong φ s x =
        fderiv ℝ (fun y => fderiv ℝ (iterDerivAlong φ (Fin.tail (Fin.tail s))) y
          (Pi.single (s (Fin.succ 0)) 1)) x (Pi.single (s 0) 1) := by
    intro m s x
    rw [iterDerivAlong_succ_left (hsucc (m + 1)) s x]
    congr 2
    funext y
    rw [iterDerivAlong_succ_left (hsucc m) (Fin.tail s) y]
    rfl
  have hswap2 : ∀ {m : ℕ} (a b : Fin d) (r : Fin m → Fin d),
      iterDerivAlong φ (Fin.cons a (Fin.cons b r)) =
        iterDerivAlong φ (Fin.cons b (Fin.cons a r)) := by
    intro m a b r
    funext x
    rw [hss, hss]
    simp only [Fin.tail_cons, Fin.cons_zero, Fin.cons_succ]
    exact hsymm (hsmooth r) a b x
  have hcz : ∀ {m : ℕ} (a : Fin d) (t : Fin (m + 1) → Fin d),
      (Fin.cons a t : Fin (m + 2) → Fin d) ∘
          Equiv.swap (Fin.castSucc (0 : Fin (m + 1))) (Fin.succ (0 : Fin (m + 1))) =
        Fin.cons (t 0) (Fin.cons a (Fin.tail t)) := by
    intro m a t
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Function.comp_apply, Fin.castSucc_zero, Equiv.swap_apply_left, Fin.cons_succ,
        Fin.cons_zero]
    · refine Fin.cases ?_ (fun i => ?_) i
      · rw [Function.comp_apply, Equiv.swap_apply_right, Fin.castSucc_zero, Fin.cons_zero,
          Fin.cons_succ, Fin.cons_zero]
      · have h1 : (i.succ.succ : Fin (m + 2)) ≠ Fin.castSucc (0 : Fin (m + 1)) := by
          rw [Fin.castSucc_zero]; exact Fin.succ_ne_zero _
        have h2 : (i.succ.succ : Fin (m + 2)) ≠ Fin.succ (0 : Fin (m + 1)) := fun h =>
          Fin.succ_ne_zero i (Fin.succ_injective _ h)
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.cons_succ, Fin.cons_succ,
          Fin.cons_succ]
        rfl
  have hcs : ∀ {m : ℕ} (a : Fin d) (t : Fin (m + 2) → Fin d) (j : Fin (m + 1)),
      (Fin.cons a t : Fin (m + 3) → Fin d) ∘
          Equiv.swap (Fin.castSucc (Fin.succ j)) (Fin.succ (Fin.succ j)) =
        Fin.cons a (t ∘ Equiv.swap (Fin.castSucc j) (Fin.succ j)) := by
    intro m a t j
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · have h1 : (0 : Fin (m + 3)) ≠ Fin.castSucc (Fin.succ j) := by
        rw [Fin.castSucc_succ]; exact (Fin.succ_ne_zero _).symm
      have h2 : (0 : Fin (m + 3)) ≠ Fin.succ (Fin.succ j) := (Fin.succ_ne_zero _).symm
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.cons_zero, Fin.cons_zero]
    · rw [Function.comp_apply, Fin.castSucc_succ, (Fin.succ_injective _).swap_apply, Fin.cons_succ,
        Fin.cons_succ, Function.comp_apply]
  have hadj : ∀ (m : ℕ) (s : Fin (m + 2) → Fin d) (j : Fin (m + 1)),
      iterDerivAlong φ (s ∘ Equiv.swap (Fin.castSucc j) (Fin.succ j)) = iterDerivAlong φ s := by
    intro m
    induction m with
    | zero =>
      intro s j
      rw [Fin.fin_one_eq_zero j, ← Fin.cons_self_tail s, hcz, ← Fin.cons_self_tail (Fin.tail s)]
      exact hswap2 _ _ _
    | succ m ih =>
      intro s j
      rw [← Fin.cons_self_tail s]
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [hcz, ← Fin.cons_self_tail (Fin.tail s)]
        exact hswap2 _ _ _
      · rw [hcs]
        funext x
        rw [iterDerivAlong_succ_left (hsucc (m + 2)) _ x,
          iterDerivAlong_succ_left (hsucc (m + 2)) _ x]
        simp only [Fin.tail_cons, Fin.cons_zero]
        rw [ih (Fin.tail s) j]
  rcases n with _ | _ | m
  · congr 1
    funext i
    exact i.elim0
  · congr 1
    funext i
    rw [Function.comp_apply, Fin.fin_one_eq_zero (σ i), Fin.fin_one_eq_zero i]
  · have hσ : σ ∈ Submonoid.closure
        (Set.range fun i : Fin (m + 1) => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; exact Submonoid.mem_top σ
    revert s
    refine Submonoid.closure_induction (motive := fun (τ : Equiv.Perm (Fin (m + 2))) _ =>
      ∀ s : Fin (m + 2) → Fin d, iterDerivAlong φ (s ∘ ⇑τ) = iterDerivAlong φ s) ?_ ?_ ?_ hσ
    · rintro _ ⟨j, rfl⟩ s
      exact hadj m s j
    · intro s
      rfl
    · intro τ₁ τ₂ _ _ h₁ h₂ s
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, h₂ (s ∘ τ₁), h₁ s]

/-- **Weak derivatives do not depend on the order of the directions**: if `g` is the weak
derivative of `u` along the tuple `s`, it is also the weak derivative along `s ∘ σ` for every
permutation `σ` of the positions. -/
theorem isWeakMultiDerivU_comp_perm {n : ℕ} (s : Fin n → Fin d) (σ : Equiv.Perm (Fin n))
    {u g : Lp_locU d 1 U} (h : IsWeakMultiDerivU U s u g) :
    IsWeakMultiDerivU U (s ∘ σ) u g := by
  intro ψ hψ
  have key : ∀ x, iteratedFDeriv ℝ n ψ x (unitSeq (s ∘ σ)) = iteratedFDeriv ℝ n ψ x (unitSeq s) :=
    fun x => congrFun (iterDerivAlong_comp_perm hψ.2.2 s σ) x
  simp only [key]
  exact h ψ hψ

/-! ### Multi-index weak derivatives -/

/-- **The multi-index weak derivative** `Dᵅu` of `u ∈ W^{k,p}(U)`, for `α : Fin d → ℕ`: `u` itself
if `|α| = 0`, the Library's weak derivative `WkpU.weakDerivClass` along the tuple
`MultiIndex.toTuple α` if `1 ≤ |α| ≤ k`, and `0` if `|α| > k`.
Encoding: an `Lp_locU d 1 U` class, the type of all Library weak derivatives; `D⁰u = u` holds by
definition. Since weak derivatives do not depend on the order of the directions, `Dᵅu` is Evans'
`Dᵅu` (`WkpU.isWeakMultiDerivU_multiWeakDeriv`). It is the single vocabulary item behind the
textbook norms `max_{|α|≤k} ‖Dᵅu‖_{L^∞}` and `(Σ_{|α|≤k} ‖Dᵅu‖²_{L²})^{1/2}`.
Reference: `Sobolev.WkpU.multiWeakDeriv` (`PDE/FunctionSpaces/SobolevSpace/WkinftyMultiIndexNorm.lean`). -/
noncomputable def WkpU.multiWeakDeriv (u : WkpU d k p U hU) (α : Fin d → ℕ) : Lp_locU d 1 U :=
  if h0 : ∑ i, α i = 0 then u.val
  else if hk : ∑ i, α i ≤ k then
    WkpU.weakDerivClass u ⟨∑ i, α i, Nat.pos_of_ne_zero h0⟩ hk (MultiIndex.toTuple α)
  else 0

/-- `Dᵅu` is a weak derivative of `u` along `MultiIndex.toTuple α` (`|α| ≤ k`; for `|α| = 0` the
weak derivative along the empty tuple is `u` itself).
Basic fact of `WkpU.multiWeakDeriv` (its exit: the weak-derivative identity
`∫_U u ∂ᵅψ = (−1)^{|α|} ∫_U ψ Dᵅu`).
[uses: WkpU.multiWeakDeriv, Library.WeakmultiderivU_spec] -/
theorem WkpU.isWeakMultiDerivU_multiWeakDeriv (u : WkpU d k p U hU) {α : Fin d → ℕ}
    (hα : ∑ i, α i ≤ k) :
    IsWeakMultiDerivU U (MultiIndex.toTuple α) u.val (WkpU.multiWeakDeriv u α) := by
  unfold WkpU.multiWeakDeriv
  split_ifs with h0
  · have key : ∀ m : ℕ, m = 0 → ∀ s : Fin m → Fin d, IsWeakMultiDerivU U s u.val u.val := by
      intro m hm s ψ hψ
      subst hm
      simp [iteratedFDeriv_zero_apply, smul_eq_mul, mul_comm]
    exact key _ h0 _
  · exact WeakmultiderivU_spec U u.val _ _

/-- `Dᵅu ∈ Lᵖ(U)` for `u ∈ W^{k,p}(U)` and `|α| ≤ k`. -/
theorem WkpU.memLp_multiWeakDeriv (u : WkpU d k p U hU) {α : Fin d → ℕ} (hα : ∑ i, α i ≤ k) :
    MemLp (WkpU.multiWeakDeriv u α : (Fin d → ℝ) → ℝ) p (μU d U) := by
  unfold WkpU.multiWeakDeriv
  split_ifs with h0
  · exact WkpU.memLp u
  · exact WkpU.weakDeriv_memLp u ⟨∑ i, α i, Nat.pos_of_ne_zero h0⟩ hα _

/-! ### `Hᵏ(U)` with the textbook inner product -/

/-- **The `Hᵏ(U)` inner product** `⟨u, v⟩_{Hᵏ(U)} = Σ_{|α| ≤ k} ∫_U Dᵅu Dᵅv dx`, each multi-index
`α ∈ ℕ₀ᵈ` of order `≤ k` counted once (`Dᵅu = WkpU.multiWeakDeriv u α`).
Encoding: a real-valued function on the Library's `WkpU d k 2 U hU` (`= HkU d k U hU`); it differs
from the Library's `HkU.innerFormula`, which counts a mixed derivative once per ordering of its
directions.
Reference: `Sobolev.HkU.multiInner` (`PDE/FunctionSpaces/SobolevSpace/HkMultiIndexInner.lean`). -/
noncomputable def HkU.multiInner (u v : WkpU d k 2 U hU) : ℝ :=
  ∑ α ∈ MultiIndex.ofOrderLE d k,
    ∫ x, (WkpU.multiWeakDeriv u α : (Fin d → ℝ) → ℝ) x *
      (WkpU.multiWeakDeriv v α : (Fin d → ℝ) → ℝ) x ∂μU d U

/-- Symmetry `⟨u, v⟩_{Hᵏ} = ⟨v, u⟩_{Hᵏ}`.
Basic fact of `HkU.multiInner` (a field of `HkU.multiInnerCore`). -/
theorem HkU.multiInner_comm (u v : WkpU d k 2 U hU) :
    HkU.multiInner u v = HkU.multiInner v u := by
  unfold HkU.multiInner
  exact Finset.sum_congr rfl fun α _ =>
    integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

/-- Additivity `⟨u + v, w⟩_{Hᵏ} = ⟨u, w⟩_{Hᵏ} + ⟨v, w⟩_{Hᵏ}`.
Basic fact of `HkU.multiInner` (a field of `HkU.multiInnerCore`).
[uses: HkU.multiInner, WkpU.isWeakMultiDerivU_multiWeakDeriv, WkpU.memLp_multiWeakDeriv, Library.WeakmultiDerivU_add, Library.WeakDerivUniqU, Library.WeakmultiderivU_unique] -/
theorem HkU.multiInner_add_left (u v w : WkpU d k 2 U hU) :
    HkU.multiInner (u + v) w = HkU.multiInner u w + HkU.multiInner v w := by
  unfold HkU.multiInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hα' := MultiIndex.mem_ofOrderLE.mp hα
  have h1 := WkpU.isWeakMultiDerivU_multiWeakDeriv u hα'
  have h2 := WkpU.isWeakMultiDerivU_multiWeakDeriv v hα'
  have h3 := WkpU.isWeakMultiDerivU_multiWeakDeriv (u + v) hα'
  obtain ⟨hadd, hae⟩ := WeakmultiDerivU_add U hU (MultiIndex.toTuple α) u.val v.val ⟨_, h1⟩ ⟨_, h2⟩
  have e1 := WeakmultiderivU_unique hU (MultiIndex.toTuple α) u.val ⟨_, h1⟩ _ h1
  have e2 := WeakmultiderivU_unique hU (MultiIndex.toTuple α) v.val ⟨_, h2⟩ _ h2
  have e3 := WeakDerivUniqU hU h3 (WeakmultiderivU_spec U (u.val + v.val) _ hadd)
  have hsum : (WkpU.multiWeakDeriv (u + v) α : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => (WkpU.multiWeakDeriv u α : (Fin d → ℝ) → ℝ) x +
        (WkpU.multiWeakDeriv v α : (Fin d → ℝ) → ℝ) x := by
    refine e3.trans (hae.trans ?_)
    filter_upwards [AEEqFun.coeFn_add
      (WeakmultiderivU U u.val (MultiIndex.toTuple α) ⟨_, h1⟩ : (Fin d → ℝ) →ₘ[μU d U] ℝ)
      (WeakmultiderivU U v.val (MultiIndex.toTuple α) ⟨_, h2⟩), e1, e2] with x hx h1x h2x
    rw [hx, Pi.add_apply, h1x, h2x]
  have hw := WkpU.memLp_multiWeakDeriv w hα'
  have i1 : Integrable (fun x => (WkpU.multiWeakDeriv u α : (Fin d → ℝ) → ℝ) x *
      (WkpU.multiWeakDeriv w α : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    (WkpU.memLp_multiWeakDeriv u hα').integrable_mul hw
  have i2 : Integrable (fun x => (WkpU.multiWeakDeriv v α : (Fin d → ℝ) → ℝ) x *
      (WkpU.multiWeakDeriv w α : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    (WkpU.memLp_multiWeakDeriv v hα').integrable_mul hw
  rw [← integral_add i1 i2]
  refine integral_congr_ae ?_
  filter_upwards [hsum] with x hx
  rw [hx]
  ring

/-- Homogeneity `⟨c u, v⟩_{Hᵏ} = c ⟨u, v⟩_{Hᵏ}`.
Basic fact of `HkU.multiInner` (a field of `HkU.multiInnerCore`).
[uses: HkU.multiInner, WkpU.isWeakMultiDerivU_multiWeakDeriv, Library.WeakmultiDerivU_smul, Library.WeakDerivUniqU, Library.WeakmultiderivU_unique] -/
theorem HkU.multiInner_smul_left (c : ℝ) (u v : WkpU d k 2 U hU) :
    HkU.multiInner (c • u) v = c * HkU.multiInner u v := by
  unfold HkU.multiInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hα' := MultiIndex.mem_ofOrderLE.mp hα
  have h1 := WkpU.isWeakMultiDerivU_multiWeakDeriv u hα'
  have h3 := WkpU.isWeakMultiDerivU_multiWeakDeriv (c • u) hα'
  obtain ⟨hsm, hae⟩ := WeakmultiDerivU_smul U hU (MultiIndex.toTuple α) u.val c ⟨_, h1⟩
  have e1 := WeakmultiderivU_unique hU (MultiIndex.toTuple α) u.val ⟨_, h1⟩ _ h1
  have e3 := WeakDerivUniqU hU h3 (WeakmultiderivU_spec U (c • u.val) _ hsm)
  have hsc : (WkpU.multiWeakDeriv (c • u) α : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => c * (WkpU.multiWeakDeriv u α : (Fin d → ℝ) → ℝ) x := by
    refine e3.trans (hae.trans ?_)
    filter_upwards [AEEqFun.coeFn_smul c
      (WeakmultiderivU U u.val (MultiIndex.toTuple α) ⟨_, h1⟩ : (Fin d → ℝ) →ₘ[μU d U] ℝ), e1]
      with x hx h1x
    rw [hx, Pi.smul_apply, h1x, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hsc] with x hx
  rw [hx]
  ring

/-- [tbnode: ref:2c55acf50142f331be944b3f] **The induced norm**: for `U ⊆ ℝᵈ` open and
`u ∈ Hᵏ(U)`, `⟨u, u⟩_{Hᵏ(U)} = Σ_{|α| ≤ k} ‖Dᵅu‖²_{L²(U)}`.
Reference: `Sobolev.HkU.multiInner_self_eq_sum_sq`
(`PDE/FunctionSpaces/SobolevSpace/HkMultiIndexInner.lean`).
[uses: HkU.multiInner, WkpU.memLp_multiWeakDeriv, Library.eLpNorm_sq_toReal_mul, Library.MultiIndex.mem_ofOrderLE] -/
theorem HkU.multiInner_self_eq_sum_sq (u : WkpU d k 2 U hU) :
    HkU.multiInner u u = ∑ α ∈ MultiIndex.ofOrderLE d k,
      (eLpNorm (WkpU.multiWeakDeriv u α : (Fin d → ℝ) → ℝ) 2 (μU d U)).toReal ^ 2 := by
  unfold HkU.multiInner
  refine Finset.sum_congr rfl fun α hα => ?_
  have hm := WkpU.memLp_multiWeakDeriv u (MultiIndex.mem_ofOrderLE.mp hα)
  rw [← eLpNorm_sq_toReal_mul _ hm, ← ENNReal.toReal_rpow, Real.rpow_two]

/-- Positivity `0 ≤ ⟨u, u⟩_{Hᵏ}`.
Basic fact of `HkU.multiInner` (a field of `HkU.multiInnerCore`).
[uses: HkU.multiInner_self_eq_sum_sq] -/
theorem HkU.multiInner_self_nonneg (u : WkpU d k 2 U hU) : 0 ≤ HkU.multiInner u u := by
  rw [HkU.multiInner_self_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Positive definiteness**: `⟨u, u⟩_{Hᵏ} = 0` forces `u = 0` in `Hᵏ(U)`.
Basic fact of `HkU.multiInner` (a field of `HkU.multiInnerCore`).
[uses: HkU.multiInner_self_eq_sum_sq, Library.Sobolev.WkpU.ext_ae] -/
theorem HkU.eq_zero_of_multiInner_self_eq_zero (u : WkpU d k 2 U hU)
    (h : HkU.multiInner u u = 0) : u = 0 := by
  rw [HkU.multiInner_self_eq_sum_sq] at h
  have h0 : (0 : Fin d → ℕ) ∈ MultiIndex.ofOrderLE d k := MultiIndex.mem_ofOrderLE.mpr (by simp)
  have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h 0 h0
  have hmd : WkpU.multiWeakDeriv u 0 = u.val := by
    unfold WkpU.multiWeakDeriv
    rw [dif_pos (by simp)]
  rw [hmd] at ht
  have hm := WkpU.memLp u
  have hz : eLpNorm (u.val : (Fin d → ℝ) → ℝ) 2 (μU d U) = 0 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ht
    rcases (ENNReal.toReal_eq_zero_iff _).mp this with h' | h'
    · exact h'
    · exact absurd h' hm.eLpNorm_lt_top.ne
  have hae := (eLpNorm_eq_zero_iff hm.1 (by norm_num)).mp hz
  refine WkpU.ext_ae (hae.trans ?_)
  exact (AEEqFun.coeFn_zero (μ := μU d U) (β := ℝ)).symm

/-- [tbnode: ref:954138e478511382e7714d13] **`⟨·,·⟩_{Hᵏ(U)}` is an inner product**: the textbook
form `⟨u, v⟩ = Σ_{|α| ≤ k} ∫_U Dᵅu Dᵅv` (`HkU.multiInner`) packaged as a real
`InnerProductSpace.Core` (symmetric, bilinear, positive definite) on `Hᵏ(U) = W^{k,2}(U)`,
`U ⊆ ℝᵈ` open.
Encoding: a `def`, not an instance — `WkpU d k 2 U hU` already carries the Library's (tuple-indexed)
Hilbert structure; a caller wanting the textbook structure uses `letI := HkU.multiInnerCore` on a
type synonym, or the sequential form `HkU.exists_limit_of_cauchy_multiNorm`.
Reference: `Sobolev.HkU.multiInnerCore` (`PDE/FunctionSpaces/SobolevSpace/HkMultiIndexInner.lean`). -/
@[instance_reducible]
noncomputable def HkU.multiInnerCore : InnerProductSpace.Core ℝ (WkpU d k 2 U hU) where
  inner := HkU.multiInner
  conj_inner_symm u v := by
    simp only [RCLike.conj_to_real]
    exact HkU.multiInner_comm v u
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact HkU.multiInner_self_nonneg u
  add_left := HkU.multiInner_add_left
  smul_left u v c := by
    simp only [RCLike.conj_to_real]
    exact HkU.multiInner_smul_left c u v
  definite := HkU.eq_zero_of_multiInner_self_eq_zero

end Sobolev
end

end Library

namespace Library

section
open MeasureTheory Set
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev
end

end Library

namespace Library

section
open MeasureTheory Filter Topology
open scoped ENNReal

end

namespace MultiIndex

/-- [tbnode: ref:99f142f8d3d0634911c953a4] **Pascal's rule for multi-index binomial coefficients**:
`C(α + eᵢ, γ) = C(α, γ − eᵢ) + C(α, γ)`, the first term read as `0` when `γᵢ = 0`.
Reference: `MultiIndex.multiChoose_add_single`
(`PDE/Background/CalculusMeasureTheory/MultiIndexLeibniz.lean`).
Reuse rationale: the recursion of the Library's `MultiIndex.multiChoose`, behind every inductive
proof of a multi-index Leibniz or multinomial formula. -/
theorem multiChoose_add_single {n : ℕ} (α γ : Fin n → ℕ) (i : Fin n) :
    multiChoose (α + Pi.single i 1) γ =
      (if γ i = 0 then 0 else multiChoose α (γ - Pi.single i 1)) + multiChoose α γ := by
  unfold multiChoose
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i,
    Fintype.prod_eq_mul_prod_compl i]
  have h1 : ∏ j ∈ ({i}ᶜ : Finset (Fin n)), ((α + Pi.single i 1 : Fin n → ℕ) j).choose (γ j) =
      ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (α j).choose (γ j) :=
    Finset.prod_congr rfl fun j hj => by
      have hji : j ≠ i := by simpa using hj
      simp [hji]
  have h2 : ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (α j).choose ((γ - Pi.single i 1 : Fin n → ℕ) j) =
      ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (α j).choose (γ j) :=
    Finset.prod_congr rfl fun j hj => by
      have hji : j ≠ i := by simpa using hj
      simp [hji]
  rw [h1, h2]
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]
  split_ifs with h
  · rw [h, Nat.choose_zero_right, Nat.choose_zero_right]
    simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [hm, Nat.choose_succ_succ', Nat.succ_sub_one]
    ring

end MultiIndex

section
open MeasureTheory Set
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

variable {hU : IsOpen U} {p : ℝ≥0∞}

end Sobolev

end

end Library

namespace Library

section

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal

namespace Inequalities

end Inequalities

end

end Library

namespace Library

section
open MeasureTheory
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞}

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

end Library

namespace Library

/-! ### Multi-index derivatives determine the iterated derivative -/

section
open Set Filter Topology
open scoped ContDiff

namespace MultiIndex

variable {n : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

end MultiIndex

variable {n : ℕ}

end

end Library

namespace Library

section
open Finset

namespace MultiIndex

end MultiIndex

end

end Library

namespace Library

section
open MeasureTheory Finset
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞}

end Sobolev

end

end Library

namespace Library

section

open MeasureTheory
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

end Library
