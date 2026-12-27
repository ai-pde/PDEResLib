import PDEResLib.Toolkit.Calculus.Differentiation.IteratedFDerivSymmetry
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Smooth gluing at `s = 0` in the variables `(s, X)`

Joint versions, for functions `f : ℝ × E → V` of a time `s` and a space variable `X`, of
`Toolkit/Calculus/SmoothGluing.lean` (which treats curves `ℝ → E`). The hypotheses are stated on
the **pure time jets** `∂ₛʲ f(0, X) = iteratedDeriv j (t ↦ f (t, X)) 0`, for every `X`:

* `iteratedDeriv_slice_eq`: `∂ₛʲ f(s, X) = Dʲ f(s, X)(e, …, e)`, `e = (1, 0)` (`sDir`);
* `iteratedFDeriv_eq_zero_of_sJets`: if all pure time jets vanish on the whole slice `{0} × E`,
  then **all** derivatives (mixed ones included) vanish there (the jets propagate to
  `X`-derivatives: `∂_X` of `X ↦ ∂ₛʲ f(0, X) ≡ 0` is `0`, and mixed partials commute,
  `PDEResLib.iteratedFDeriv_comp_perm_of_contDiff`);
* `contDiff_indicator_of_sJets`: then `f · 1_{s ≥ 0}` is `C^∞`;
* `contDiff_piecewise_of_sJets`: for smooth `f`, `F` with equal pure time jets on `{0} × E`, the
  function equal to `f` for `s ≥ 0` and to `F` for `s < 0` is `C^∞`;
* `iteratedFDeriv_piecewise_of_nonneg`, `iteratedFDeriv_piecewise_of_neg` (and the slice forms
  `iteratedDeriv_slice_piecewise_of_nonneg`, `…_of_neg`): its derivatives are those of `f` on the
  closed half-space `s ≥ 0` and those of `F` for `s < 0`
  (`iteratedFDeriv_eq_of_eqOn_nonneg`: smooth functions equal on `s ≥ 0` have equal derivatives
  there, `s = 0` included).

Used for the fixed point of BCGJVY Theorem 9.2 (`KineticTheory/Implosion/Bootstrap`): each
increment `Ŵⁿ⁺¹ − Ŵⁿ` of the iteration (smooth on `ℝ × ℝ³`, controlled only for `s ≥ 0`) is
replaced for `s < 0` by the Borel series of its time jets at `s = 0`.
-/

open Set Filter Topology Asymptotics
open scoped ContDiff

noncomputable section

namespace Toolkit.Calculus

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (E) in
/-- The time direction `e = (1, 0)` of `ℝ × E`. -/
def sDir : ℝ × E := (1, 0)

/-! ### Time derivatives along slices -/

/-- `∂ₛʲ f(s, X) = Dʲ f(s, X)(e, …, e)`. -/
theorem iteratedDeriv_slice_eq {f : ℝ × E → V} (hf : ContDiff ℝ ∞ f) (j : ℕ) (s : ℝ) (X : E) :
    iteratedDeriv j (fun t => f (t, X)) s =
      iteratedFDeriv ℝ j f (s, X) (fun _ => sDir E) := by
  have hg : ContDiff ℝ ∞ fun q : ℝ × E => f ((0, X) + q) := hf.comp (contDiff_const.add contDiff_id)
  have e : (fun t : ℝ => f (t, X)) =
      (fun q : ℝ × E => f ((0, X) + q)) ∘ ContinuousLinearMap.inl ℝ ℝ E := by
    funext t; simp
  rw [iteratedDeriv_eq_iteratedFDeriv, e,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hg _ (by exact_mod_cast le_top),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  simp [sDir]

/-! ### Vanishing time jets propagate to all derivatives -/

/-- `D^{k+1} f(x)(w, v) = Dᵏ (∂ᵥ f)(x)(w)`. -/
private theorem iteratedFDeriv_succ_apply_snoc {f : ℝ × E → V} (hf : ContDiff ℝ ∞ f) (k : ℕ)
    (x v : ℝ × E) (w : Fin k → ℝ × E) :
    iteratedFDeriv ℝ (k + 1) f x (Fin.snoc w v) =
      iteratedFDeriv ℝ k (fun y => fderiv ℝ f y v) x w := by
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  have e : (fun y => fderiv ℝ f y v) = ContinuousLinearMap.apply ℝ V v ∘ fderiv ℝ f := rfl
  rw [e, (ContinuousLinearMap.apply ℝ V v).iteratedFDeriv_comp_left
    (hf.fderiv_right (m := ∞) le_rfl).contDiffAt (by exact_mod_cast le_top)]
  rfl

/-- `∂ₑʲ ∂ᵥ f = ∂ᵥ ∂ₑʲ f`. -/
theorem iteratedFDeriv_sDir_fderiv_comm {f : ℝ × E → V} (hf : ContDiff ℝ ∞ f) (j : ℕ) (v : ℝ × E) :
    (fun p => iteratedFDeriv ℝ j (fun q => fderiv ℝ f q v) p fun _ => sDir E) =
      fun p => fderiv ℝ (fun q => iteratedFDeriv ℝ j f q fun _ => sDir E) p v := by
  funext p
  rw [← iteratedFDeriv_succ_apply_snoc hf, ← PDEResLib.iteratedFDeriv_succ_apply_cons
    (hf.differentiable_iteratedFDeriv (mod_cast WithTop.coe_lt_top _) _), Fin.snoc_eq_cons_rotate]
  exact PDEResLib.iteratedFDeriv_comp_perm_of_contDiff (hf.contDiffAt.of_le (mod_cast le_top)) _
    (finRotate (j + 1))

/-- One step: if all time jets of `f` vanish on `{0} × E`, so do those of `∂ᵥ f`. -/
theorem iteratedFDeriv_sDir_fderiv_eq_zero {f : ℝ × E → V} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ j X, iteratedFDeriv ℝ j f (0, X) (fun _ => sDir E) = 0) (v : ℝ × E) (j : ℕ)
    (X : E) : iteratedFDeriv ℝ j (fun q => fderiv ℝ f q v) (0, X) (fun _ => sDir E) = 0 := by
  rw [congrFun (iteratedFDeriv_sDir_fderiv_comm hf j v)]
  set g := fun q => iteratedFDeriv ℝ j f q fun _ => sDir E with hg
  have hgc : ContDiff ℝ ∞ g := PDEResLib.contDiff_iteratedFDeriv_apply hf j _
  have hv : v = v.1 • sDir E + ContinuousLinearMap.inr ℝ ℝ E v.2 := by
    ext <;> simp [sDir]
  rw [hv, map_add, map_smul]
  have h1 : fderiv ℝ g (0, X) (sDir E) = 0 := by
    have := h0 (j + 1) X
    rwa [← Fin.cons_self_tail (fun _ => sDir E), PDEResLib.iteratedFDeriv_succ_apply_cons
      (hf.differentiable_iteratedFDeriv (mod_cast WithTop.coe_lt_top _) _)] at this
  have h2 : fderiv ℝ g (0, X) (ContinuousLinearMap.inr ℝ ℝ E v.2) = 0 := by
    have hd : HasFDerivAt (fun y : E => g (0, y))
        ((fderiv ℝ g (0, X)).comp (ContinuousLinearMap.inr ℝ ℝ E)) X :=
      ((hgc.differentiable (by simp)) (0, X)).hasFDerivAt.comp X (hasFDerivAt_prodMk_right 0 X)
    have hz : (fun y : E => g (0, y)) = fun _ => 0 := funext fun y => h0 j y
    rw [hz] at hd
    simpa using congrArg (fun L => L v.2) (hd.unique (hasFDerivAt_const 0 X))
  rw [h1, h2, smul_zero, add_zero]

/-- **Flatness**: if all pure time jets `∂ₑʲ f(0, X)` vanish on the slice, then every iterated
directional derivative of `f` vanishes on the slice. -/
theorem iteratedFDeriv_apply_eq_zero_of_sDir {f : ℝ × E → V} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ j X, iteratedFDeriv ℝ j f (0, X) (fun _ => sDir E) = 0) (k : ℕ)
    (v : Fin k → ℝ × E) (X : E) : iteratedFDeriv ℝ k f (0, X) v = 0 := by
  induction k generalizing f with
  | zero => simpa using h0 0 X
  | succ k ih =>
    rw [← Fin.snoc_init_self v, iteratedFDeriv_succ_apply_snoc hf]
    exact ih ((hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const)
      (iteratedFDeriv_sDir_fderiv_eq_zero hf h0 _) _

/-- The pure-time-jet hypothesis in the form of the slice derivatives. -/
theorem iteratedFDeriv_sDir_eq_zero_of_sJets {f : ℝ × E → V} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ j X, iteratedDeriv j (fun t => f (t, X)) 0 = 0) (j : ℕ) (X : E) :
    iteratedFDeriv ℝ j f (0, X) (fun _ => sDir E) = 0 := by
  rw [← iteratedDeriv_slice_eq hf]; exact h0 j X

/-- **Vanishing time jets propagate to all derivatives**: `Dᵏ f(0, X) = 0` for all `k`, `X`. -/
theorem iteratedFDeriv_eq_zero_of_sJets {f : ℝ × E → V} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ j X, iteratedDeriv j (fun t => f (t, X)) 0 = 0) (k : ℕ) (X : E) :
    iteratedFDeriv ℝ k f (0, X) = 0 := by
  ext m
  exact iteratedFDeriv_apply_eq_zero_of_sDir hf (iteratedFDeriv_sDir_eq_zero_of_sJets hf h0) k m X

/-! ### Extension by zero of flat functions -/

/-- The derivative of `G · 1_{s ≥ 0}` when `G` and `DG` vanish on `{0} × E`. -/
theorem hasFDerivAt_ite_jg {G : ℝ × E → W} (hG : Differentiable ℝ G)
    (h0 : ∀ X, G (0, X) = 0) (h1 : ∀ X, fderiv ℝ G (0, X) = 0) (p : ℝ × E) :
    HasFDerivAt (fun q : ℝ × E => if 0 ≤ q.1 then G q else 0)
      (if 0 ≤ p.1 then fderiv ℝ G p else 0) p := by
  rcases lt_trichotomy p.1 0 with hp | hp | hp
  · rw [if_neg (not_le.2 hp)]
    refine (hasFDerivAt_const (0 : W) p).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_fst (continuous_const (y := (0 : ℝ)))).mem_nhds hp] with q hq
    rw [if_neg (not_le.2 hq)]
  · have hp' : p = (0, p.2) := Prod.ext hp rfl
    rw [if_pos hp.ge, hp', h1]
    have hd : HasFDerivAt G (0 : ℝ × E →L[ℝ] W) (0, p.2) := by
      have := (hG (0, p.2)).hasFDerivAt
      rwa [h1] at this
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hd ⊢
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)) hd
    simp only [h0, le_refl, if_true, sub_zero, zero_apply, one_mul]
    split_ifs <;> simp
  · rw [if_pos hp.le]
    refine (hG p).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_fst).mem_nhds hp] with q hq
    rw [if_pos hq.le]

/-- **Flat functions extend by zero** (joint form): if all derivatives of the smooth `f` vanish
on `{0} × E`, then `f · 1_{s ≥ 0}` is `C^∞`, with derivatives `Dᵏ f · 1_{s ≥ 0}`. -/
theorem contDiff_indicator_of_flat_jg {f : ℝ × E → V} (hf : ContDiff ℝ ∞ f)
    (hflat : ∀ k X, iteratedFDeriv ℝ k f (0, X) = 0) :
    ContDiff ℝ ∞ (fun p : ℝ × E => if 0 ≤ p.1 then f p else 0) ∧
      ∀ k, iteratedFDeriv ℝ k (fun p : ℝ × E => if 0 ≤ p.1 then f p else 0) =
        fun p => if 0 ≤ p.1 then iteratedFDeriv ℝ k f p else 0 := by
  have hD : ∀ k, Differentiable ℝ (iteratedFDeriv ℝ k f) := fun k =>
    hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
  have h1 : ∀ k X, fderiv ℝ (iteratedFDeriv ℝ k f) (0, X) = 0 := by
    intro k X
    have h := hflat (k + 1) X
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply] at h
    exact (LinearIsometryEquiv.map_eq_zero_iff _).1 h
  have hA : ∀ k p, HasFDerivAt (fun q : ℝ × E => if 0 ≤ q.1 then iteratedFDeriv ℝ k f q else 0)
      (if 0 ≤ p.1 then fderiv ℝ (iteratedFDeriv ℝ k f) p else 0) p := fun k =>
    hasFDerivAt_ite_jg (hD k) (fun X => hflat k X) (h1 k)
  have hit : ∀ k, iteratedFDeriv ℝ k (fun p : ℝ × E => if 0 ≤ p.1 then f p else 0) =
      fun p => if 0 ≤ p.1 then iteratedFDeriv ℝ k f p else 0 := by
    intro k
    induction k with
    | zero =>
      funext p
      ext m
      simp only [iteratedFDeriv_zero_apply]
      split_ifs <;> simp
    | succ k ih =>
      funext p
      rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, ih,
        Function.comp_apply, Function.comp_apply, (hA k p).fderiv]
      split_ifs
      · rfl
      · exact LinearIsometryEquiv.map_zero _
  refine ⟨contDiff_iff_continuous_differentiable.2 ⟨fun m _ => ?_, fun m _ => ?_⟩, hit⟩
  · rw [hit m]
    exact continuous_iff_continuousAt.2 fun p => (hA m p).continuousAt
  · rw [hit m]
    exact fun p => (hA m p).differentiableAt

/-- **Extension by zero under vanishing time jets**: if `∂ₛʲ f(0, X) = 0` for all `j`, `X`, then
`f · 1_{s ≥ 0}` is `C^∞`. -/
theorem contDiff_indicator_of_sJets {f : ℝ × E → V} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ j X, iteratedDeriv j (fun t => f (t, X)) 0 = 0) :
    ContDiff ℝ ∞ (fun p : ℝ × E => if 0 ≤ p.1 then f p else 0) :=
  (contDiff_indicator_of_flat_jg hf (iteratedFDeriv_eq_zero_of_sJets hf h0)).1

/-! ### Gluing with matching time jets -/

/-- **Gluing with matching time jets** (joint form): `f`, `F` smooth on `ℝ × E` with
`∂ₛʲ f(0, X) = ∂ₛʲ F(0, X)` for all `j`, `X`; the function equal to `f` for `s ≥ 0` and to `F`
for `s < 0` is `C^∞`. -/
theorem contDiff_piecewise_of_sJets {f F : ℝ × E → V} (hf : ContDiff ℝ ∞ f)
    (hF : ContDiff ℝ ∞ F)
    (hj : ∀ j X, iteratedDeriv j (fun t => f (t, X)) 0 = iteratedDeriv j (fun t => F (t, X)) 0) :
    ContDiff ℝ ∞ (fun p : ℝ × E => if 0 ≤ p.1 then f p else F p) := by
  have hd : ContDiff ℝ ∞ (fun p => f p - F p) := hf.sub hF
  have h0 : ∀ j X, iteratedDeriv j (fun t => f (t, X) - F (t, X)) 0 = 0 := by
    intro j X
    have e := iteratedDeriv_slice_eq hd j 0 X
    rw [e, show (fun p => f p - F p) = f - F from rfl,
      iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
      (hF.contDiffAt.of_le (by exact_mod_cast le_top)), sub_apply,
      ← iteratedDeriv_slice_eq hf, ← iteratedDeriv_slice_eq hF, hj, sub_self]
  have hI := contDiff_indicator_of_sJets hd h0
  have e : (fun p : ℝ × E => if 0 ≤ p.1 then f p else F p) =
      fun p => F p + (if 0 ≤ p.1 then f p - F p else 0) := by
    funext p
    split_ifs <;> abel
  rw [e]
  exact hF.add hI

/-! ### Derivatives of the glued function -/

/-- The closed half-space `s ≥ 0` has unique derivatives. -/
theorem uniqueDiffOn_halfSpace_jg : UniqueDiffOn ℝ {p : ℝ × E | 0 ≤ p.1} := by
  refine uniqueDiffOn_convex (convex_halfSpace_ge (f := fun p : ℝ × E => p.1)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0) ⟨(1, 0), ?_⟩
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_fst).mem_nhds
    (show (0 : ℝ) < ((1, 0) : ℝ × E).1 from one_pos)] with q hq
  exact hq.le

/-- **Smooth functions equal on the closed half-space `s ≥ 0` have equal derivatives there**
(`s = 0` included). -/
theorem iteratedFDeriv_eq_of_eqOn_nonneg {f g : ℝ × E → V} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (h : ∀ p : ℝ × E, 0 ≤ p.1 → f p = g p) (k : ℕ) {p : ℝ × E}
    (hp : 0 ≤ p.1) : iteratedFDeriv ℝ k f p = iteratedFDeriv ℝ k g p := by
  have hU := uniqueDiffOn_halfSpace_jg (E := E)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hU
      (hf.contDiffAt.of_le (by exact_mod_cast le_top)) hp,
    ← iteratedFDerivWithin_eq_iteratedFDeriv hU
      (hg.contDiffAt.of_le (by exact_mod_cast le_top)) hp]
  exact iteratedFDerivWithin_congr (fun q hq => h q hq) hp k

/-- Smooth functions equal on `s ≥ 0` have equal time derivatives there. -/
theorem iteratedDeriv_slice_eq_of_eqOn_nonneg {f g : ℝ × E → V} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (h : ∀ p : ℝ × E, 0 ≤ p.1 → f p = g p) (j : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (X : E) : iteratedDeriv j (fun t => f (t, X)) s = iteratedDeriv j (fun t => g (t, X)) s := by
  rw [iteratedDeriv_slice_eq hf, iteratedDeriv_slice_eq hg,
    iteratedFDeriv_eq_of_eqOn_nonneg hf hg h j (p := (s, X)) hs]

variable {f F : ℝ × E → V}

/-- The derivatives of the glued function on `s ≥ 0` are those of `f`. -/
theorem iteratedFDeriv_piecewise_of_nonneg (hf : ContDiff ℝ ∞ f) (hF : ContDiff ℝ ∞ F)
    (hj : ∀ j X, iteratedDeriv j (fun t => f (t, X)) 0 = iteratedDeriv j (fun t => F (t, X)) 0)
    (k : ℕ) {p : ℝ × E} (hp : 0 ≤ p.1) :
    iteratedFDeriv ℝ k (fun q : ℝ × E => if 0 ≤ q.1 then f q else F q) p =
      iteratedFDeriv ℝ k f p :=
  iteratedFDeriv_eq_of_eqOn_nonneg (contDiff_piecewise_of_sJets hf hF hj) hf
    (fun _ hq => if_pos hq) k hp

/-- The derivatives of the glued function on `s < 0` are those of `F`. -/
theorem iteratedFDeriv_piecewise_of_neg (k : ℕ) {p : ℝ × E} (hp : p.1 < 0) :
    iteratedFDeriv ℝ k (fun q : ℝ × E => if 0 ≤ q.1 then f q else F q) p =
      iteratedFDeriv ℝ k F p := by
  refine (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) ?_ k).eq_of_nhds
  filter_upwards [(isOpen_lt continuous_fst (continuous_const (y := (0 : ℝ)))).mem_nhds hp] with _q hq
  exact if_neg (not_le.2 hq)

/-- The time derivatives of the glued function on `s ≥ 0` are those of `f`. -/
theorem iteratedDeriv_slice_piecewise_of_nonneg (hf : ContDiff ℝ ∞ f) (hF : ContDiff ℝ ∞ F)
    (hj : ∀ j X, iteratedDeriv j (fun t => f (t, X)) 0 = iteratedDeriv j (fun t => F (t, X)) 0)
    (j : ℕ) {s : ℝ} (hs : 0 ≤ s) (X : E) :
    iteratedDeriv j (fun t => if 0 ≤ t then f (t, X) else F (t, X)) s =
      iteratedDeriv j (fun t => f (t, X)) s :=
  iteratedDeriv_slice_eq_of_eqOn_nonneg (g := f) (contDiff_piecewise_of_sJets hf hF hj) hf
    (fun _ hq => if_pos hq) j hs X

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The time derivatives of the glued function on `s < 0` are those of `F`. -/
theorem iteratedDeriv_slice_piecewise_of_neg (j : ℕ) {s : ℝ} (hs : s < 0) (X : E) :
    iteratedDeriv j (fun t => if 0 ≤ t then f (t, X) else F (t, X)) s =
      iteratedDeriv j (fun t => F (t, X)) s := by
  refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
  filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hs] with t ht
  exact if_neg (not_le.2 ht)

end Toolkit.Calculus
