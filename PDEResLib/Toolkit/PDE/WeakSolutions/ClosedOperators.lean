import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.MeasureTheory.Function.L2Space
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDeriv

/-!
# Closed operators through time primitives

Energy and moment arguments apply unbounded operators, typically spatial derivatives, to an
evolution equation written in integrated form `q(t) = q₀ + ∫ₐᵗ w`. For a **closed** operator `A`
this is justified by Hille's theorem: a closed operator commutes with the Bochner integral. This
file states that theorem for Mathlib's partially defined linear maps (`LinearPMap`) and derives
the time-primitive form; the standard instance is the weak derivative along a direction on
`L²(μ)`, which is a closed operator.

## Main results

* `MeasureTheory.integral_mem_of_ae_mem`: the integral of an integrable function with values
  a.e. in a closed subspace lies in that subspace.
* `LinearPMap.IsClosed.integral_mem_graph`, `LinearPMap.IsClosed.intervalIntegral_mem_graph`:
  **Hille's theorem**: if `(f t, g t) ∈ graph A` a.e., then `(∫ f, ∫ g) ∈ graph A`.
* `LinearPMap.IsClosed.ae_eq_add_intervalIntegral`: if `q = q₀ + ∫ₐᵗ w`, `A q = r`, `A w = z` and
  `A q₀ = r₀` (all as graph memberships), then `r = r₀ + ∫ₐᵗ z`.
* `PDEResLib.weakLineDerivL2`: the weak derivative along `v` as a partially defined operator on
  `L²(μ)`, with `PDEResLib.mem_graph_weakLineDerivL2` (its graph is `HasWeakLineDeriv`) and
  `PDEResLib.isClosed_weakLineDerivL2` (it is closed).

## Implementation notes

Statements use graph membership `(x, y) ∈ A.graph` rather than `A ⟨x, h⟩ = y`, so that no proof
terms appear. The library's `ClosedOperator.integral_mem_and_map_eq`
(`Toolkit/FunctionalAnalysis/Semigroup/ClosedOperatorIntegral`) is the special case of an operator
on one space with its own graph notion; it is left in place while files importing it are in use
and should be derived from this file later.

## References

* E. Hille, R. S. Phillips, *Functional Analysis and Semi-Groups*, AMS 1957, Theorem 3.7.12.
* K.-J. Engel, R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Springer 2000,
  §C.1.
-/

open MeasureTheory Set Filter

noncomputable section

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Integrals stay in closed subspaces**: if `f` is integrable and `f t ∈ S` for a.e. `t`, with
`S` a closed subspace, then `∫ f ∈ S`. -/
theorem integral_mem_of_ae_mem {S : Submodule ℝ E} (hS : IsClosed (S : Set E)) {f : α → E}
    (hf : Integrable f μ) (hmem : ∀ᵐ t ∂μ, f t ∈ S) : ∫ t, f t ∂μ ∈ S := by
  have : IsClosed (S : Set E) := hS
  let π : E →L[ℝ] E ⧸ S := ⟨S.mkQ, Submodule.continuous_mkQ S⟩
  have h1 : ∫ t, π (f t) ∂μ = π (∫ t, f t ∂μ) := π.integral_comp_comm hf
  have h2 : ∫ t, π (f t) ∂μ = 0 := by
    rw [← integral_zero]
    refine integral_congr_ae ?_
    filter_upwards [hmem] with t ht
    change S.mkQ (f t) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ht
  rw [h2] at h1
  exact (Submodule.Quotient.mk_eq_zero S).mp h1.symm

end MeasureTheory

namespace LinearPMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {A : E →ₗ.[ℝ] F}
  {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Hille's theorem**: a closed operator commutes with the Bochner integral. If `f`, `g` are
integrable and `(f t, g t) ∈ graph A` for a.e. `t`, then `(∫ f, ∫ g) ∈ graph A`. -/
theorem IsClosed.integral_mem_graph (hA : A.IsClosed) {f : α → E} {g : α → F}
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : ∀ᵐ t ∂μ, (f t, g t) ∈ A.graph) :
    (∫ t, f t ∂μ, ∫ t, g t ∂μ) ∈ A.graph := by
  have h := integral_mem_of_ae_mem hA (hf.prodMk hg) hfg
  rwa [integral_pair hf hg] at h

/-- **Hille's theorem for interval integrals**: if `f`, `g` are interval integrable on `[a, b]`
and `(f t, g t) ∈ graph A` for a.e. `t` in `[a, b]`, then `(∫ₐᵇ f, ∫ₐᵇ g) ∈ graph A`. -/
theorem IsClosed.intervalIntegral_mem_graph (hA : A.IsClosed) {f : ℝ → E} {g : ℝ → F} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hfg : ∀ᵐ t ∂volume.restrict (uIcc a b), (f t, g t) ∈ A.graph) :
    (∫ t in a..b, f t, ∫ t in a..b, g t) ∈ A.graph := by
  have hpart {s : Set ℝ} (hs : s ⊆ uIcc a b) (hfs : IntegrableOn f s volume)
      (hgs : IntegrableOn g s volume) :
      (∫ t in s, f t, ∫ t in s, g t) ∈ A.graph :=
    hA.integral_mem_graph hfs hgs (ae_mono (Measure.restrict_mono hs le_rfl) hfg)
  have h₁ := hpart (Ioc_subset_Icc_self.trans Icc_subset_uIcc) hf.1 hg.1
  have h₂ := hpart (Ioc_subset_Icc_self.trans Icc_subset_uIcc') hf.2 hg.2
  simpa only [intervalIntegral, Prod.mk_sub_mk] using A.graph.sub_mem h₁ h₂

/-- **Closed operators pass through time primitives**: if `q(t) = q₀ + ∫ₐᵗ w` for a.e.
`t ∈ (a, b)`, and `A q(t) = r(t)`, `A w(s) = z(s)` (a.e.), `A q₀ = r₀`, with `w`, `z` integrable,
then `r(t) = r₀ + ∫ₐᵗ z` for a.e. `t ∈ (a, b)`. All relations are graph memberships. -/
theorem IsClosed.ae_eq_add_intervalIntegral (hA : A.IsClosed) {a b : ℝ} {q w : ℝ → E}
    {r z : ℝ → F} {q₀ : E} {r₀ : F} (hw : IntegrableOn w (Ioo a b) volume)
    (hz : IntegrableOn z (Ioo a b) volume)
    (he : ∀ᵐ t ∂volume.restrict (Ioo a b), q t = q₀ + ∫ s in a..t, w s)
    (hq : ∀ᵐ t ∂volume.restrict (Ioo a b), (q t, r t) ∈ A.graph)
    (hwz : ∀ᵐ s ∂volume.restrict (Ioo a b), (w s, z s) ∈ A.graph) (h₀ : (q₀, r₀) ∈ A.graph) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), r t = r₀ + ∫ s in a..t, z s := by
  filter_upwards [he, hq, ae_restrict_mem measurableSet_Ioo] with t ht hqt htI
  have hsub : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le htI.1.le]; exact Icc_subset_Icc_right htI.2.le
  have hII (f : ℝ → E) (hf : IntegrableOn f (Ioo a b) volume) :
      IntervalIntegrable f volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le htI.1.le).mpr
      (hf.mono_set (Ioo_subset_Ioo_right htI.2.le))
  have hIIF (f : ℝ → F) (hf : IntegrableOn f (Ioo a b) volume) :
      IntervalIntegrable f volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le htI.1.le).mpr
      (hf.mono_set (Ioo_subset_Ioo_right htI.2.le))
  have hwz' : ∀ᵐ s ∂volume.restrict (uIcc a t), (w s, z s) ∈ A.graph := by
    have hIcc : volume.restrict (uIcc a t) ≤ volume.restrict (Ioo a b) := by
      rw [restrict_Ioo_eq_restrict_Icc]
      exact Measure.restrict_mono hsub le_rfl
    exact ae_mono hIcc hwz
  have hint := hA.intervalIntegral_mem_graph (hII w hw) (hIIF z hz) hwz'
  have hsum := A.graph.add_mem h₀ hint
  have hdiff := A.graph.sub_mem hqt hsum
  rw [Prod.mk_add_mk, Prod.mk_sub_mk, ht, sub_self] at hdiff
  exact (sub_eq_zero.1 (A.graph_fst_eq_zero_snd hdiff rfl))

end LinearPMap

namespace PDEResLib

open Distributions

/-! ### The weak derivative on `L²` as a closed operator -/

section WeakDerivL2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

local notation "L" => Lp ℝ 2 μ

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- An `L²` function is locally integrable on the whole space. -/
private theorem locallyIntegrableOn_top [IsLocallyFiniteMeasure μ] (f : L) :
    LocallyIntegrableOn (f : E → ℝ) (⊤ : TopologicalSpace.Opens E) μ :=
  ((Lp.memLp f).locallyIntegrable (by norm_num)).locallyIntegrableOn _

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Equality almost everywhere gives equality almost everywhere on the open set `⊤`. -/
private theorem ae_restrict_top {f g : E → ℝ} (h : f =ᵐ[μ] g) :
    f =ᵐ[μ.restrict ((⊤ : TopologicalSpace.Opens E) : Set E)] g :=
  ae_restrict_of_ae h

variable (μ) in
/-- The graph of the weak derivative along `v` in `L²(μ) × L²(μ)`: the pairs `(f, g)` such that
`g` is a weak derivative of `f` along `v` on the whole space. -/
def weakLineDerivGraphL2 (v : E) : Submodule ℝ (L × L) where
  carrier := {p | HasWeakLineDeriv μ ⊤ (p.1 : E → ℝ) v (p.2 : E → ℝ)}
  add_mem' {p₁ p₂} h₁ h₂ :=
    (HasWeakLineDeriv.add h₁ h₂).congr_ae (ae_restrict_top (Lp.coeFn_add p₁.1 p₂.1).symm)
      (ae_restrict_top (Lp.coeFn_add p₁.2 p₂.2).symm)
  zero_mem' :=
    (hasWeakLineDeriv_zero (μ := μ) (Ω := ⊤) (F := ℝ) (v := v)).congr_ae
      (ae_restrict_top (Lp.coeFn_zero ℝ 2 μ).symm) (ae_restrict_top (Lp.coeFn_zero ℝ 2 μ).symm)
  smul_mem' c p h :=
    (HasWeakLineDeriv.const_smul c h).congr_ae (ae_restrict_top (Lp.coeFn_smul c p.1).symm)
      (ae_restrict_top (Lp.coeFn_smul c p.2).symm)

omit [FiniteDimensional ℝ E] in
/-- A pair is in the graph exactly when the second function is the weak derivative of the first. -/
theorem mem_weakLineDerivGraphL2 {v : E} {p : L × L} :
    p ∈ weakLineDerivGraphL2 μ v ↔ HasWeakLineDeriv μ ⊤ (p.1 : E → ℝ) v (p.2 : E → ℝ) :=
  Iff.rfl

/-- The weak derivative of the zero class is zero: the graph of the weak derivative is the graph
of a (partially defined) operator. -/
theorem weakLineDerivGraphL2_snd_eq_zero {v : E} (p : L × L) (hp : p ∈ weakLineDerivGraphL2 μ v)
    (h0 : p.1 = 0) : p.2 = 0 := by
  have h0' : HasWeakLineDeriv μ ⊤ (p.1 : E → ℝ) v 0 :=
    (hasWeakLineDeriv_zero (μ := μ) (Ω := ⊤) (F := ℝ) (v := v)).congr_ae
      (ae_restrict_top (by rw [h0]; exact (Lp.coeFn_zero ℝ 2 μ).symm)) EventuallyEq.rfl
  have h := (mem_weakLineDerivGraphL2.1 hp).ae_eq h0'
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h
  exact Lp.ext (h.trans (Lp.coeFn_zero ℝ 2 μ).symm)

variable (μ) in
/-- **The weak derivative along `v` on `L²(μ)`** as a partially defined operator: its domain is
the set of `f ∈ L²` with a weak derivative along `v` in `L²`. -/
def weakLineDerivL2 (v : E) : L →ₗ.[ℝ] L :=
  (weakLineDerivGraphL2 μ v).toLinearPMap

/-- The graph of the weak derivative on `L²`. -/
theorem graph_weakLineDerivL2 (v : E) :
    (weakLineDerivL2 μ v).graph = weakLineDerivGraphL2 μ v :=
  Submodule.toLinearPMap_graph_eq _ weakLineDerivGraphL2_snd_eq_zero

/-- The graph of the weak derivative on `L²`: `(f, g) ∈ graph` iff `g` is a weak derivative of `f`
along `v`. -/
theorem mem_graph_weakLineDerivL2 {v : E} {f g : L} :
    (f, g) ∈ (weakLineDerivL2 μ v).graph ↔ HasWeakLineDeriv μ ⊤ (f : E → ℝ) v (g : E → ℝ) := by
  rw [graph_weakLineDerivL2]; exact Iff.rfl

/-- `f ↦ ∫ h • f` is continuous on `L²(μ)` for `h` continuous with compact support. -/
private theorem continuous_integral_smul [IsLocallyFiniteMeasure μ] {h : E → ℝ} (hh : Continuous h)
    (hc : HasCompactSupport h) : Continuous fun f : L ↦ ∫ x, h x • (f : E → ℝ) x ∂μ := by
  have hm : MemLp h 2 μ := hh.memLp_of_hasCompactSupport hc
  have e : (fun f : L ↦ ∫ x, h x • (f : E → ℝ) x ∂μ) = fun f ↦ inner ℝ (hm.toLp h) f := by
    funext f
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx, smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [e]
  exact continuous_const.inner continuous_id

/-- **The weak derivative on `L²` is a closed operator.** -/
theorem isClosed_weakLineDerivL2 [IsLocallyFiniteMeasure μ] (v : E) :
    (weakLineDerivL2 μ v).IsClosed := by
  change IsClosed ((weakLineDerivL2 μ v).graph : Set (L × L))
  rw [graph_weakLineDerivL2]
  have e : (weakLineDerivGraphL2 μ v : Set (L × L)) = ⋂ φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ),
      {p | ∫ x, fderiv ℝ φ x v • (p.1 : E → ℝ) x ∂μ = -∫ x, φ x • (p.2 : E → ℝ) x ∂μ} := by
    ext p
    simp only [SetLike.mem_coe, mem_weakLineDerivGraphL2, mem_iInter, mem_ofPred_eq,
      hasWeakLineDeriv_iff_integral]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨locallyIntegrableOn_top _, locallyIntegrableOn_top _, h⟩⟩
  rw [e]
  refine isClosed_iInter fun φ ↦ isClosed_eq ?_ ?_
  · exact (continuous_integral_smul
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
      (φ.hasCompactSupport.fderiv_apply ℝ v)).comp continuous_fst
  · exact ((continuous_integral_smul φ.continuous φ.hasCompactSupport).comp continuous_snd).neg

/-- **Weak spatial derivatives pass through time primitives.** If `q(t) = q₀ + ∫ₐᵗ w` in `L²(μ)`
for a.e. `t`, and `q(t)`, `w(t)`, `q₀` have weak derivatives `qD(t)`, `wD(t)`, `qD₀` along `v` in
`L²`, with `w`, `wD` integrable, then `qD(t) = qD₀ + ∫ₐᵗ wD` for a.e. `t`. -/
theorem ae_eq_add_intervalIntegral_of_hasWeakLineDeriv [IsLocallyFiniteMeasure μ] {a b : ℝ}
    {q w qD wD : ℝ → L} {q₀ qD₀ : L} {v : E} (hw : IntegrableOn w (Ioo a b))
    (hwD : IntegrableOn wD (Ioo a b))
    (he : ∀ᵐ t ∂volume.restrict (Ioo a b), q t = q₀ + ∫ s in a..t, w s)
    (hq : ∀ᵐ t ∂volume.restrict (Ioo a b), HasWeakLineDeriv μ ⊤ (q t : E → ℝ) v (qD t))
    (hW : ∀ᵐ t ∂volume.restrict (Ioo a b), HasWeakLineDeriv μ ⊤ (w t : E → ℝ) v (wD t))
    (h₀ : HasWeakLineDeriv μ ⊤ (q₀ : E → ℝ) v qD₀) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), qD t = qD₀ + ∫ s in a..t, wD s :=
  (isClosed_weakLineDerivL2 v).ae_eq_add_intervalIntegral hw hwD he
    (hq.mono fun _ h ↦ mem_graph_weakLineDerivL2.2 h)
    (hW.mono fun _ h ↦ mem_graph_weakLineDerivL2.2 h) (mem_graph_weakLineDerivL2.2 h₀)

/-- **Iterated weak derivatives pass through time primitives** (`∂^α` for `|α| ≤ k`, taken along
the successive directions `v 0, …, v (k - 1)`, e.g. coordinate vectors). If `q 0 = q₀ 0 + ∫ₐᵗ w 0`
and, for each `i < k`, `q (i + 1)`, `w (i + 1)`, `q₀ (i + 1)` are weak derivatives along `v i` of
`q i`, `w i`, `q₀ i` in `L²`, then `q i = q₀ i + ∫ₐᵗ w i` for every `i ≤ k`. -/
theorem ae_eq_add_intervalIntegral_of_iterated_hasWeakLineDeriv [IsLocallyFiniteMeasure μ]
    {a b : ℝ} {k : ℕ} (v : Fin k → E) {q w : Fin (k + 1) → ℝ → L} {q₀ : Fin (k + 1) → L}
    (hw : ∀ i, IntegrableOn (w i) (Ioo a b))
    (he : ∀ᵐ t ∂volume.restrict (Ioo a b), q 0 t = q₀ 0 + ∫ s in a..t, w 0 s)
    (hq : ∀ i : Fin k, ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasWeakLineDeriv μ ⊤ (q i.castSucc t : E → ℝ) (v i) (q i.succ t))
    (hW : ∀ i : Fin k, ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasWeakLineDeriv μ ⊤ (w i.castSucc t : E → ℝ) (v i) (w i.succ t))
    (h₀ : ∀ i : Fin k, HasWeakLineDeriv μ ⊤ (q₀ i.castSucc : E → ℝ) (v i) (q₀ i.succ)) :
    ∀ i, ∀ᵐ t ∂volume.restrict (Ioo a b), q i t = q₀ i + ∫ s in a..t, w i s := by
  intro i
  induction i using Fin.induction with
  | zero => exact he
  | succ i ih =>
    exact ae_eq_add_intervalIntegral_of_hasWeakLineDeriv (hw _) (hw _) ih (hq i) (hW i) (h₀ i)

end WeakDerivL2

end PDEResLib
