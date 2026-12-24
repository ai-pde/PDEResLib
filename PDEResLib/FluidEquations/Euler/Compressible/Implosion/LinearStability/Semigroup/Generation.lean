import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Compact
import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.FiniteSpeedLE
import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.RangeLE
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Stability.CompactPerturbation
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Stability.DissipativeCompact
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Spectral.Bridge
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Perturbation.Bounded
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Generation.LumerPhillips
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Spectral.Inclusion
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import PDEResLib.Toolkit.ODE.Inequalities.GronwallInequalities
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Semigroup of `L_E`: conjugation and generation (BCGJVY §4.3, Proposition 4.7)

Part of `LinearStability/Semigroup.lean` (see there for the overview). The conjugation
`J = cjX` of `X^n_{ℂ,η}` and antilinear conjugations commuting with semigroups
(`antiConj_commute`), generation `exists_c0Semigroup_LE` by Lumer–Phillips and the reality
`c0Semigroup_LE_real`.
-/

open Real Set MeasureTheory Filter Topology
open PDEResLib (bracket bracket_pos continuous_bracket_rpow one_le_bracket)
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

variable (P : ImplodingProfile)

local instance (p : XPar) (n : ℕ) : ContinuousSMul ℂ (XC p n) :=
  IsBoundedSMul.continuousSMul

/-- An inequality on the graph of `P` that is closed in the graph topology extends to the graph of
its closure. -/
theorem forall_closure_graph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →ₗ.[ℂ] E} {S : Set (E × E)} (hS : IsClosed S) (h : ∀ x : A.domain, ((x : E), A x) ∈ S)
    (x : A.closure.domain) : ((x : E), A.closure x) ∈ S := by
  by_cases hA : A.IsClosable
  · have hx := A.closure.mem_graph x
    rw [← hA.graph_closure_eq_closure_graph, ← SetLike.mem_coe,
      Submodule.topologicalClosure_coe] at hx
    refine closure_minimal (fun q hq => ?_) hS hx
    obtain ⟨y, hy1, hy2⟩ := (A.mem_graph_iff).1 hq
    have := h y
    rwa [hy1, hy2, Prod.mk.eta] at this
  · revert x
    rw [LinearPMap.closure_def' hA]
    exact h

/-- `C0Semigroup.addBounded (C0Semigroup.addBounded A (-K)) K` equals `A`. -/
theorem addBounded_addBounded_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →ₗ.[ℂ] E) (K : E →L[ℂ] E) :
    C0Semigroup.addBounded (C0Semigroup.addBounded A (-K)) K = A := by
  refine LinearPMap.ext rfl fun x hx hx' => ?_
  show A ⟨x, hx'⟩ + (-K) x + K x = A ⟨x, hx'⟩
  simp

/-- If `A = B`, then there exists `y : B.domain` such that `(y : E)` equals `x` and `B y` equals
`A x`. -/
theorem exists_apply_eq_of_eq {E : Type*} [AddCommGroup E] [Module ℂ E] {A B : E →ₗ.[ℂ] E}
    (h : A = B) (x : A.domain) : ∃ y : B.domain, (y : E) = x ∧ B y = A x := by
  subst h
  exact ⟨x, rfl, rfl⟩

/-! ### The conjugation `J` of `X^n_{ℂ,η}` (reality of `e^{sL_E}`) -/

section Conjugation

open HyperbolicEquations (pd)

/-- `matOf M (cjL v)` equals `cjL (matOf M v)`. -/
theorem matOf_cjL (M : Fin 5 → Fin 5 → ℝ) (v : St5) : matOf M (cjL v) = cjL (matOf M v) := by
  ext i
  simp [matOf_apply, map_sum]

/-- `wInner (cjL v) (cjL u)` equals the complex conjugate of `wInner v u`. -/
theorem wInner_cjL (v u : St5) : wInner (cjL v) (cjL u) = conj (wInner v u) := by
  simp [wInner, map_sum]

/-- `cjF` preserves addition. -/
theorem cjF_add (V W : R3 → St5) : cjF (V + W) = cjF V + cjF W := by
  funext X; simp [cjF]

/-- `cjF (∑ i ∈ s, F i)` expands as the sum `∑ i ∈ s, cjF (F i)`. -/
theorem cjF_sum {ι : Type*} (s : Finset ι) (F : ι → R3 → St5) :
    cjF (∑ i ∈ s, F i) = ∑ i ∈ s, cjF (F i) := by
  funext X; simp [cjF, Finset.sum_apply, map_sum]

/-- If `W` is differentiable, then the partial derivative of `cjF W` in direction `i` equals `cjF
(pd i W)`. -/
theorem pd_cjF {W : R3 → St5} (hW : Differentiable ℝ W) (i : Fin 3) :
    pd i (cjF W) = cjF (pd i W) := by
  funext X
  have h := ((cjL.toContinuousLinearEquiv : St5 →L[ℝ] St5).hasFDerivAt (x := W X)).comp X
    (hW X).hasFDerivAt
  simp only [pd]
  rw [show cjF W = (cjL.toContinuousLinearEquiv : St5 →L[ℝ] St5) ∘ W from rfl, h.fderiv]
  rfl

/-- If `W` is smooth, then the Laplacian of `cjF W` equals `cjF (lap W)`. -/
theorem lap_cjF {W : R3 → St5} (hW : ContDiff ℝ ∞ W) : lap (cjF W) = cjF (lap W) := by
  have h1 : Differentiable ℝ W := hW.differentiable (by simp)
  simp only [lap, cjF_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_cjF h1, pd_cjF ((contDiff_pd hW i).differentiable (by simp))]

/-- If `W` is smooth, then the iterated Laplacian of `cjF W` at order `k` equals `cjF (lapIter k
W)`. -/
theorem lapIter_cjF (k : ℕ) {W : R3 → St5} (hW : ContDiff ℝ ∞ W) :
    lapIter k (cjF W) = cjF (lapIter k W) := by
  induction k generalizing W with
  | zero => rfl
  | succ k ih =>
    change lapIter k (lap (cjF W)) = cjF (lapIter k (lap W))
    rw [lap_cjF hW, ih (contDiff_lap hW)]

/-- `∫ X, (c X : ℂ) * wInner (cjF F X) (cjF G X)` equals the complex conjugate of `(∫ X, (c X : ℂ)
* wInner (F X) (G X))`. -/
theorem integral_cj (c : R3 → ℝ) (F G : R3 → St5) :
    ∫ X, (c X : ℂ) * wInner (cjF F X) (cjF G X) = conj (∫ X, (c X : ℂ) * wInner (F X) (G X)) := by
  rw [← integral_conj]
  congr 1; funext X
  rw [map_mul, Complex.conj_ofReal, cjF, cjF, wInner_cjL]

/-- If `V` is smooth and `W` is smooth, then `xInner φ1 η ϖ n (cjF V) (cjF W)` equals the complex
conjugate of `xInner φ1 η ϖ n V W`. -/
theorem xInner_cjF (φ1 : R3 → ℝ) (η ϖ : ℝ) (n : ℕ) {V W : R3 → St5} (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) :
    xInner φ1 η ϖ n (cjF V) (cjF W) = conj (xInner φ1 η ϖ n V W) := by
  have hl : l2Inner η (cjF V) (cjF W) = conj (l2Inner η V W) := integral_cj _ V W
  cases n with
  | zero => exact hl
  | succ n =>
    have htop : topInner φ1 η (n + 1) (cjF V) (cjF W) =
        conj (topInner φ1 η (n + 1) V W) := by
      unfold topInner
      rw [lapIter_cjF _ hV, lapIter_cjF _ hW]
      split_ifs
      · exact integral_cj _ _ _
      · rw [← integral_conj]
        refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
        have cV := contDiff_lapIter ((n + 1) / 2) hV
        have cW := contDiff_lapIter ((n + 1) / 2) hW
        simp only [pd_cjF (cV.differentiable (by simp)), pd_cjF (cW.differentiable (by simp)),
          map_mul, Complex.conj_ofReal, map_sum, cjF, wInner_cjL]
    simp only [xInner, htop, hl, map_add, map_mul, Complex.conj_ofReal]

/-- If `W` is differentiable, then `opE bg s (cjF W)` equals `cjF (opE bg s W)`. -/
theorem opE_cjF (bg : Background) (s : ℝ) {W : R3 → St5} (hW : Differentiable ℝ W) :
    opE bg s (cjF W) = cjF (opE bg s W) := by
  funext X
  change opE bg s (cjF W) X = cjL (opE bg s W X)
  simp only [opE, pd_cjF hW]
  simp only [cjF, Acoef, Zcoef, matOf_cjL, map_add, map_neg, map_sum]

/-- If `W` is differentiable, then `LE P (cjF W)` equals `cjF (LE P W)`. -/
theorem LE_cjF {W : R3 → St5} (hW : Differentiable ℝ W) : LE P (cjF W) = cjF (LE P W) :=
  opE_cjF _ _ hW

/-- `cjRad` preserves addition. -/
theorem cjRad_add (V W : radialTest) : cjRad (V + W) = cjRad V + cjRad W :=
  Subtype.ext (cjF_add V W)

/-- `cjRad` preserves scalar multiplication. -/
theorem cjRad_smul (c : ℂ) (W : radialTest) : cjRad (c • W) = conj c • cjRad W :=
  Subtype.ext (funext fun _ => cjL_smul c _)

/-- `cjRad` is an involution. -/
theorem cjRad_cjRad (W : radialTest) : cjRad (cjRad W) = W :=
  Subtype.ext (funext fun _ => cjL_cjL _)

/-- `cjRad (LERad P W)` equals `LERad P (cjRad W)`. -/
theorem cjRad_LERad (W : radialTest) : cjRad (LERad P W) = LERad P (cjRad W) :=
  Subtype.ext (LE_cjF P (W.2.1.differentiable (by simp))).symm

/-- Conjugation on the pre-Hilbert space of radial test fields (an additive isometry). -/
def cjPre (p : XPar) (n : ℕ) : PreX p n →+ PreX p n where
  toFun W := (cjRad (show radialTest from W) : PreX p n)
  map_zero' := Subtype.ext (funext fun _ => by change cjL (0 : St5) = 0; simp)
  map_add' V W := cjRad_add _ _

/-- The norm of `cjPre p n W` equals the norm of `W`. -/
theorem norm_cjPre {p : XPar} {n : ℕ} (W : PreX p n) : ‖cjPre p n W‖ = ‖W‖ := by
  have h : ∀ V : PreX p n, ‖V‖ ^ 2 = xNormSq p.φ1 p.η p.ϖ n (show radialTest from V) := by
    intro V
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  have h2 : ‖cjPre p n W‖ ^ 2 = ‖W‖ ^ 2 := by
    rw [h, h]
    change RCLike.re (xInner p.φ1 p.η p.ϖ n (cjF _) (cjF _)) = _
    rw [xInner_cjF _ _ _ _ (show radialTest from W).2.1 (show radialTest from W).2.1]
    simp [xNormSq]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- `cjPre p n` is uniformly continuous. -/
theorem uniformContinuous_cjPre (p : XPar) (n : ℕ) : UniformContinuous (cjPre p n) :=
  (AddMonoidHomClass.isometry_of_norm (cjPre p n) norm_cjPre).uniformContinuous

/-- The map `Completion.map (cjPre)` on `X^n_{ℂ,η}`. -/
def cjXfun (p : XPar) (n : ℕ) : XC p n → XC p n := UniformSpace.Completion.map (cjPre p n)

/-- `cjXfun p n (W : XC p n)` equals `((cjPre p n W : PreX p n) : XC p n)`. -/
theorem cjXfun_coe {p : XPar} {n : ℕ} (W : PreX p n) :
    cjXfun p n (W : XC p n) = ((cjPre p n W : PreX p n) : XC p n) :=
  UniformSpace.Completion.map_coe (uniformContinuous_cjPre p n) W

/-- `cjXfun p n` is continuous. -/
theorem continuous_cjXfun (p : XPar) (n : ℕ) : Continuous (cjXfun p n) :=
  UniformSpace.Completion.continuous_map

/-- `cjXfun p n` preserves addition. -/
theorem cjXfun_add {p : XPar} {n : ℕ} (x y : XC p n) :
    cjXfun p n (x + y) = cjXfun p n x + cjXfun p n y := by
  refine UniformSpace.Completion.induction_on₂ x y
    (isClosed_eq ((continuous_cjXfun p n).comp (continuous_fst.add continuous_snd))
      (((continuous_cjXfun p n).comp continuous_fst).add
        ((continuous_cjXfun p n).comp continuous_snd))) fun V W => ?_
  rw [← UniformSpace.Completion.coe_add, cjXfun_coe, cjXfun_coe, cjXfun_coe, map_add,
    UniformSpace.Completion.coe_add]

/-- `cjXfun p n` preserves scalar multiplication. -/
theorem cjXfun_smul {p : XPar} {n : ℕ} (c : ℂ) (x : XC p n) :
    cjXfun p n (c • x) = conj c • cjXfun p n x := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (f := fun y => cjXfun p n (c • y)) (g := fun y => conj c • cjXfun p n y)
      ((continuous_cjXfun p n).comp (continuous_const_smul c))
      ((continuous_cjXfun p n).const_smul (conj c))) fun W => ?_
  rw [← UniformSpace.Completion.coe_smul, cjXfun_coe, cjXfun_coe,
    ← UniformSpace.Completion.coe_smul]
  exact congrArg _ (cjRad_smul c (show radialTest from W))

/-- `cjXfun p n (cjXfun p n x)` equals `x`. -/
theorem cjXfun_cjXfun {p : XPar} {n : ℕ} (x : XC p n) : cjXfun p n (cjXfun p n x) = x := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq ((continuous_cjXfun p n).comp (continuous_cjXfun p n)) continuous_id)
    fun W => ?_
  rw [cjXfun_coe, cjXfun_coe]
  exact congrArg _ (cjRad_cjRad (show radialTest from W))

/-- **The conjugation `J` of `X^n_{ℂ,η}`**: the continuous extension of `W ↦ W̄`. -/
def cjX (p : XPar) (n : ℕ) : XC p n →L[ℝ] XC p n where
  toFun := cjXfun p n
  map_add' := cjXfun_add
  map_smul' r x := by
    rw [RingHom.id_apply, ← Complex.coe_smul, cjXfun_smul, Complex.conj_ofReal,
      Complex.coe_smul]
  cont := continuous_cjXfun p n

/-- `cjX p n (ofRad W)` equals `ofRad (cjRad W)`. -/
theorem cjX_ofRad {p : XPar} {n : ℕ} (W : radialTest) :
    cjX p n (ofRad W) = ofRad (cjRad W) :=
  cjXfun_coe (show PreX p n from W)

section AntiConj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The semigroup `J T(t) J` for a conjugation `J` (a real-linear, conjugate-linear involution). -/
def antiConjSG (J : E →L[ℝ] E) (hJc : ∀ (c : ℂ) x, J (c • x) = conj c • J x)
    (hJJ : ∀ x, J (J x) = x) (T : C0Semigroup ℂ E) : C0Semigroup ℂ E where
  toFun t :=
    { toFun := fun x => J (T t (J x))
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp [hJc]
      cont := J.continuous.comp ((T t).continuous.comp J.continuous) }
  map_zero' := by
    ext x
    simp [hJJ]
  map_add' s t hs ht := by
    ext x
    simp [T.map_add_apply hs ht, hJJ]
  continuousOn_apply' x := J.continuous.comp_continuousOn (T.continuousOn_apply (J x))

/-- If `∀ (c : ℂ) x, J (c • x) = conj c • J x` and `∀ x, J (J x) = x`, then `antiConjSG J hJc hJJ
T t x` equals `J (T t (J x))`. -/
theorem antiConjSG_apply (J : E →L[ℝ] E) (hJc : ∀ (c : ℂ) x, J (c • x) = conj c • J x)
    (hJJ : ∀ x, J (J x) = x) (T : C0Semigroup ℂ E) (t : ℝ) (x : E) :
    antiConjSG J hJc hJJ T t x = J (T t (J x)) := rfl

/-- If `∀ (c : ℂ) x, J (c • x) = conj c • J x` and `∀ x, J (J x) = x`, then the infinitesimal
generator takes `x` to `y` if and only if the infinitesimal generator takes `J x` to `J y`. -/
theorem hasGenAt_antiConjSG (J : E →L[ℝ] E) (hJc : ∀ (c : ℂ) x, J (c • x) = conj c • J x)
    (hJJ : ∀ x, J (J x) = x) (T : C0Semigroup ℂ E) {x y : E} :
    (antiConjSG J hJc hJJ T).HasGenAt x y ↔ T.HasGenAt (J x) (J y) := by
  have hf : (fun h : ℝ => h⁻¹ • (antiConjSG J hJc hJJ T h x - x)) =
      J ∘ fun h : ℝ => h⁻¹ • (T h (J x) - J x) := by
    funext h
    rw [Function.comp_apply, J.map_smul, map_sub, hJJ, antiConjSG_apply]
  constructor
  · intro h
    have := (J.continuous.tendsto y).comp h
    rw [hf] at this
    simp only [Function.comp_def, hJJ] at this
    exact this
  · intro h
    rw [C0Semigroup.HasGenAt, hf]
    have := (J.continuous.tendsto (J y)).comp h
    rwa [hJJ] at this

/-- If the generator commutes with a conjugation `J`, so does the semigroup. -/
theorem antiConj_commute [CompleteSpace E] (J : E →L[ℝ] E)
    (hJc : ∀ (c : ℂ) x, J (c • x) = conj c • J x) (hJJ : ∀ x, J (J x) = x) (T : C0Semigroup ℂ E)
    (hA : ∀ x : T.generator.domain, ∃ hx : J x ∈ T.generator.domain,
      T.generator ⟨J x, hx⟩ = J (T.generator x)) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    T t (J x) = J (T t x) := by
  have hdom : ∀ x, x ∈ T.generator.domain ↔ J x ∈ T.generator.domain := fun x =>
    ⟨fun h => (hA ⟨x, h⟩).1, fun h => by simpa [hJJ] using (hA ⟨J x, h⟩).1⟩
  have hgen : (antiConjSG J hJc hJJ T).generator = T.generator := by
    have hd : (antiConjSG J hJc hJJ T).generator.domain = T.generator.domain := by
      ext x
      rw [C0Semigroup.mem_domain_iff, hdom x, C0Semigroup.mem_domain_iff]
      constructor
      · rintro ⟨y, hy⟩; exact ⟨J y, (hasGenAt_antiConjSG J hJc hJJ T).1 hy⟩
      · rintro ⟨y, hy⟩
        exact ⟨J y, (hasGenAt_antiConjSG J hJc hJJ T).2 (by rwa [hJJ])⟩
    refine LinearPMap.ext hd fun x hx1 hx2 => ?_
    refine C0Semigroup.generator_eq_of_hasGenAt _ _ ((hasGenAt_antiConjSG J hJc hJJ T).2 ?_)
    obtain ⟨hx, hAx⟩ := hA ⟨x, hx2⟩
    have := T.hasGenAt_generator ⟨J x, hx⟩
    rwa [hAx] at this
  have := congrArg (fun S : E →L[ℂ] E => S (J x))
    (C0Semigroup.eq_of_generator_eq _ _ hgen ht)
  simp only [antiConjSG_apply, hJJ] at this
  exact this.symm

end AntiConj

/-- Real elements are fixed by `J`. -/
theorem cjX_eq_of_mem_XReal {p : XPar} {n : ℕ} {f : XC p n} (hf : f ∈ XReal p n) :
    cjX p n f = f := by
  have hmem : XReal p n ≤ LinearMap.ker ((cjX p n - ContinuousLinearMap.id ℝ _ :
      XC p n →L[ℝ] XC p n) : XC p n →ₗ[ℝ] XC p n) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (ContinuousLinearMap.isClosed_ker _)
    rintro _ ⟨W, hW, rfl⟩
    change cjX p n (ofRad W) - ofRad W = 0
    rw [cjX_ofRad, sub_eq_zero]
    congr 1
    refine Subtype.ext (funext fun X => ?_)
    ext c
    change conj ((W : R3 → St5) X c) = _
    exact Complex.conj_eq_iff_im.2 (hW X c)
  have := hmem hf
  simpa [sub_eq_zero] using this

/-- Fixed points of `J` are real. -/
theorem mem_XReal_of_cjX_eq {p : XPar} {n : ℕ} {f : XC p n} (hf : cjX p n f = f) :
    f ∈ XReal p n := by
  set Pr : XC p n →L[ℝ] XC p n := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + cjX p n)
  have hPr : Pr f = f := by
    change (1 / 2 : ℝ) • (f + cjX p n f) = f
    rw [hf, ← two_smul ℝ f, smul_smul]; norm_num
  rw [← hPr]
  refine (denseRange_ofRad p n).induction_on (p := fun y => Pr y ∈ XReal p n) f
    ((Submodule.isClosed_topologicalClosure _).preimage Pr.continuous) fun W => ?_
  have hreal : IsRealField (((1 / 2 : ℂ) • (W + cjRad W) : radialTest) : R3 → St5) := by
    intro X c
    change (((1 / 2 : ℂ) • ((W : R3 → St5) X + cjL ((W : R3 → St5) X))) c).im = 0
    simp [Complex.add_im]
  have he : Pr (ofRad W) = ofRad ((1 / 2 : ℂ) • (W + cjRad W)) := by
    change (1 / 2 : ℝ) • (ofRad W + cjX p n (ofRad W)) = _
    rw [cjX_ofRad, show (ofRad ((1 / 2 : ℂ) • (W + cjRad W)) : XC p n) =
      ofRadL p n ((1 / 2 : ℂ) • (W + cjRad W)) from rfl, map_smul, map_add]
    rw [← Complex.coe_smul]
    norm_num
    rfl
  change Pr (ofRad W) ∈ XReal p n
  rw [he]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, hreal, rfl⟩)

end Conjugation

/-! ### Generation (Proposition 4.7, first part) -/

/-- **Range condition** for `L_E` in `X^{2k}_{ℂ,η}` (the existence part of the hyperbolic theory,
[23, §3.4]): for all large real `λ`, `λ − L̄_E` is onto, `L̄_E` the closure of `L_E` on radial test
fields. (Equivalently, by the dissipativity `re_xInner_LE_le`, `(λ − L_E)(radial test fields)` is
dense; proved in [23] by solving the resolvent equation with the weighted energy estimates and a
duality argument.) The quasi-dissipativity `hdiss` (from `re_xInner_LE_le`, which needs a radial
cutoff, `r ≤ 2` and `k ≥ k₀`) is a hypothesis: without an a priori estimate in the `X^{2k}_η`
norm the range condition cannot be derived. -/
theorem range_closure_LE {χ : R3 → ℝ} (w : Phi1Weight P χ) {η : ℝ}
    (hη : η ∈ Ico (-6) (etaBar P)) {k : ℕ} (hk : 1 ≤ k) {ϖ : ℝ} (hϖ : 0 < ϖ)
    (hdiss : ∃ om : ℝ, ∀ x : (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).domain,
      RCLike.re ⟪preOpX (w.par η ϖ hϖ) (2 * k) (LERad P) x,
        (x : XC (w.par η ϖ hϖ) (2 * k))⟫_ℂ ≤ om * ‖(x : XC (w.par η ϖ hϖ) (2 * k))‖ ^ 2) :
    ∃ Λ : ℝ, ∀ lam : ℝ, Λ ≤ lam → ∀ y : XC (w.par η ϖ hϖ) (2 * k),
      ∃ x : (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).closure.domain,
        lam • (x : XC (w.par η ϖ hϖ) (2 * k)) -
          (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).closure x = y := by
  have _ := hη
  obtain ⟨om, hd⟩ := hdiss
  obtain ⟨Λ, hΛ⟩ := denseRange_smul_sub_LE P w η hϖ hk
  have hdense : Dense ((preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).domain :
      Set (XC (w.par η ϖ hϖ) (2 * k))) := by
    have e : ((preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).domain :
        Set (XC (w.par η ϖ hϖ) (2 * k))) = Set.range (ofRad : radialTest → _) :=
      LinearMap.coe_range _
    rw [e]
    exact denseRange_ofRad _ _
  refine ⟨max Λ (om + 1), fun lam hlam y => ?_⟩
  exact exists_closure_smul_sub_eq _ hdense hd
    (lt_of_lt_of_le (lt_add_one om) ((le_max_right _ _).trans hlam))
    (hΛ lam ((le_max_left _ _).trans hlam)) y

/-- **Reality of `e^{sL_E}`**: a `C₀`-semigroup generated by the closure of `L_E` on radial test
fields preserves the real space `X^{2k}_η`. (`L_E` has real coefficients, so `L̄_E` commutes with
the conjugation `J` of `X^{2k}_{ℂ,η}`, the extension of `W ↦ W̄`; `J e^{sL_E} J` is a
`C₀`-semigroup with the same generator, hence equal to `e^{sL_E}` (`eq_of_generator_eq`), and
`X^{2k}_η` is the fixed space of `J`.) -/
theorem c0Semigroup_LE_real {p : XPar} {k : ℕ} (T : C0Semigroup ℂ (XC p (2 * k)))
    (hT : T.generator = (preOpX p (2 * k) (LERad P)).closure) :
    ∀ t : ℝ, 0 ≤ t → ∀ f ∈ XReal p (2 * k), T t f ∈ XReal p (2 * k) := by
  intro t ht f hf
  set J := cjX p (2 * k)
  set A := preOpX p (2 * k) (LERad P)
  have hcl : A.closure.IsClosed := hT ▸ T.isClosed_generator
  have hS : IsClosed {q : XC p (2 * k) × XC p (2 * k) | (J q.1, J q.2) ∈ A.closure.graph} :=
    hcl.preimage (J.continuous.prodMap J.continuous)
  have hAJ : ∀ x : A.domain, ((x : XC p (2 * k)), A x) ∈
      {q : XC p (2 * k) × XC p (2 * k) | (J q.1, J q.2) ∈ A.closure.graph} := by
    rintro ⟨x, W, rfl⟩
    have hle := LinearPMap.le_closure A
    have hd : (ofRad (cjRad W) : XC p (2 * k)) ∈ A.domain := ⟨cjRad W, rfl⟩
    simp only [Set.mem_setOf_eq]
    rw [show A ⟨ofRadL p (2 * k) W, ⟨W, rfl⟩⟩ = ofRad (LERad P W) from
      preOpX_apply p (2 * k) (LERad P) W]
    refine (A.closure.mem_graph_iff).2 ⟨⟨_, hle.1 hd⟩, (cjX_ofRad W).symm, ?_⟩
    rw [← hle.2 (x := ⟨_, hd⟩) rfl, cjX_ofRad, cjRad_LERad]
    exact preOpX_apply p (2 * k) (LERad P) (cjRad W)
  have hcomm : ∀ x : T.generator.domain, ∃ hx : J x ∈ T.generator.domain,
      T.generator ⟨J x, hx⟩ = J (T.generator x) := by
    rw [hT]
    intro x
    obtain ⟨y, hy1, hy2⟩ := (A.closure.mem_graph_iff).1 (forall_closure_graph hS hAJ x)
    have hy1' : (y : XC p (2 * k)) = J x := hy1
    refine ⟨hy1' ▸ y.2, ?_⟩
    have hy2' : A.closure y = J (A.closure x) := hy2
    rw [← hy2']
    congr 1
    exact Subtype.ext hy1'.symm
  have hJc : ∀ (c : ℂ) x, J (c • x) = conj c • J x := cjXfun_smul
  have hJJ : ∀ x, J (J x) = x := cjXfun_cjXfun
  refine mem_XReal_of_cjX_eq ?_
  rw [← antiConj_commute J hJc hJJ T hcomm ht, cjX_eq_of_mem_XReal hf]

/-- The quasi-dissipativity of `L_E` in `X^{2k}_η` for every `ϖ > 0`, from (4.15) and (4.16). -/
theorem re_xInner_LE_le {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (w : Phi1Weight P χ)
    (hr : P.r ≤ 2) :
    ∃ k0 : ℕ, 6 ≤ k0 ∧ ∀ η ∈ Ico (-6) (etaBar P), ∀ k : ℕ, k0 ≤ k → ∀ ϖ : ℝ, 0 < ϖ →
      ∃ om : ℝ, ∀ W ∈ radialTest,
        RCLike.re (xInner w.field η ϖ (2 * k) (LE P W) W) ≤
          om * xNormSq w.field η ϖ (2 * k) W := by
  obtain ⟨k0, hk0, htop⟩ := coercivity_top P hχ w hr
  obtain ⟨C', hC'⟩ := coercivity_l2_LE P hr
  refine ⟨k0, hk0, fun η hη k hk ϖ hϖ => ?_⟩
  obtain ⟨C, hC⟩ := htop η ⟨hη.1, hη.2.le⟩ k hk
  have hlam := lamEta_pos P hη.2
  refine ⟨|C| / ϖ + |C'|, fun W hW => ?_⟩
  have hk1 : 1 ≤ k := by omega
  -- top order for `L_E`, via `L_{E,s}W = L_E W` for large `s`
  have hT : RCLike.re (topInner w.field η (2 * k) (LE P W) W) ≤
      -(2 * lamEta P η) * RCLike.re (topInner w.field η (2 * k) W W) +
        C * ∫ X, bracket X ^ (η - P.r) * ‖W X‖ ^ 2 := by
    obtain ⟨ρ, hρ⟩ := hW.2.1.isCompact.isBounded.subset_ball (0 : R3)
    set R0 := max w.R01 1
    have hR0 : 1 ≤ R0 := le_max_right _ _
    have hcx := cx_pos P
    set s := |ρ| / P.cx
    have hs : 0 ≤ s := by positivity
    have hRs : ρ < Rs R0 P.cx s := by
      unfold Rs
      have he : P.cx * s = |ρ| := by simp only [s]; field_simp
      rw [he]
      have h1 := Real.add_one_le_exp |ρ|
      have h2 : Real.exp |ρ| ≤ R0 * Real.exp |ρ| :=
        le_mul_of_one_le_left (Real.exp_pos _).le hR0
      linarith [le_abs_self ρ]
    have hsupp : tsupport W ⊆ Metric.ball 0 (Rs R0 P.cx s) :=
      hρ.trans (Metric.ball_subset_ball hRs.le)
    have := hC R0 s (le_max_left _ _) hR0 hs W hW
    rwa [LEs_eq_LE P hχ (by linarith) hsupp] at this
  have hL := hC' η ⟨hη.1, hη.2.le⟩ W ⟨hW.1, hW.2.1⟩
  have hc := hW.1.continuous
  have hL2 : ∫ X, (3 * P.cv + P.cx / 2 * (η + 3) + C' * bracket X ^ (-P.r)) * bracket X ^ η *
      wNormSq (W X) ≤ |C'| * RCLike.re (l2Inner η W W) := by
    rw [re_l2Inner_self, ← integral_const_mul]
    have hm : 3 * P.cv + P.cx / 2 * (η + 3) = -2 * lamEta P η := by
      simp only [lamEta]; ring
    refine integral_mono (integrable_of_test (((continuous_const.add (continuous_const.mul
      (continuous_bracket_rpow
          _))).mul (continuous_bracket_rpow _)).mul (LinearStability.continuous_wNormSq' hc))
      hW.2.1 fun X h0 => by simp [h0,
          wNormSq]) ((integrable_of_test ((continuous_bracket_rpow _).mul
      (LinearStability.continuous_wNormSq'
          hc)) hW.2.1 fun X h0 => by simp [h0, wNormSq]).const_mul _)
      fun X => ?_
    rw [hm]
    have hj1 := one_le_bracket X
    have hg : bracket X ^ (-P.r) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hj1 (by linarith [P.one_lt_r])
    have hg0 : 0 ≤ bracket X ^ (-P.r) := (Real.rpow_pos_of_pos (bracket_pos X) _).le
    have hp : 0 ≤ bracket X ^ η * wNormSq (W X) :=
      mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le (wNormSq_nonneg _)
    have h1 : C' * bracket X ^ (-P.r) ≤ |C'| :=
        (mul_le_mul_of_nonneg_right (le_abs_self C') hg0).trans
      (mul_le_of_le_one_right (abs_nonneg _) hg)
    have h2 := mul_le_mul_of_nonneg_right (show -2 * lamEta P η + C' * bracket X ^ (-P.r) ≤ |C'| by
      linarith) hp
    calc (-2 * lamEta P η + C' * bracket X ^ (-P.r)) * bracket X ^ η * wNormSq (W X)
        = (-2 * lamEta P η + C' * bracket X ^ (-P.r)) * (bracket X ^ η * wNormSq (W X)) := by ring
      _ ≤ |C'| * (bracket X ^ η * wNormSq (W X)) := h2
  rw [re_xInner_two_mul _ _ _ hk1, xNormSq, re_xInner_two_mul _ _ _ hk1]
  have hT0 := re_topInner_self_nonneg w.field η (2 * k) W
  have hI := integral_bracket_sub_le P η (W := W) ⟨hW.1, hW.2.1⟩
  have hI0 := integral_bracket_sub_nonneg (η - P.r) W
  have hL0 : 0 ≤ RCLike.re (l2Inner η W W) := hI0.trans hI
  have e1 : C * ∫ X, bracket X ^ (η - P.r) * ‖W X‖ ^ 2 ≤ |C| * RCLike.re (l2Inner η W W) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hI0).trans
      (mul_le_mul_of_nonneg_left hI (abs_nonneg C))
  have e2 := mul_le_mul_of_nonneg_left (hL.trans hL2) hϖ.le
  have e3 : |C| / ϖ * (RCLike.re (topInner w.field η (2 * k) W W) +
      ϖ * RCLike.re (l2Inner η W W)) ≥ |C| * RCLike.re (l2Inner η W W) := by
    have h1 : |C| / ϖ * (ϖ * RCLike.re (l2Inner η W W)) = |C| * RCLike.re (l2Inner η W W) := by
      field_simp
    have : 0 ≤ |C| / ϖ * RCLike.re (topInner w.field η (2 * k) W W) := by positivity
    rw [mul_add, h1]
    linarith
  have e4 : 0 ≤ |C'| * RCLike.re (topInner w.field η (2 * k) W W) := by positivity
  have e5 : 0 ≤ lamEta P η * RCLike.re (topInner w.field η (2 * k) W W) := by positivity
  nlinarith

/-- **Proposition 4.7 (generation)**: for `k ≥ k₀`, `η ∈ [−6, η̄)` and any `ϖ > 0`, the closure of
`L_E` on radial test fields generates a `C₀`-semigroup on `X^{2k}_{ℂ,η}` that preserves the real
space `X^{2k}_η`. -/
theorem exists_c0Semigroup_LE {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (w : Phi1Weight P χ)
    (hr : P.r ≤ 2) :
    ∃ k0 : ℕ, 6 ≤ k0 ∧ ∀ η ∈ Ico (-6) (etaBar P), ∀ k : ℕ, k0 ≤ k → ∀ (ϖ : ℝ) (hϖ : 0 < ϖ),
      ∃ T : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k)),
        T.generator = (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).closure ∧
        ∀ t : ℝ, 0 ≤ t → ∀ f ∈ XReal (w.par η ϖ hϖ) (2 * k),
          T t f ∈ XReal (w.par η ϖ hϖ) (2 * k) := by
  obtain ⟨k0, hk0, hcore⟩ := re_xInner_LE_le P hχ w hr
  refine ⟨k0, hk0, fun η hη k hk ϖ hϖ => ?_⟩
  obtain ⟨om, hom⟩ := hcore η hη k hk ϖ hϖ
  set p := w.par η ϖ hϖ
  set A := preOpX p (2 * k) (LERad P)
  have hd : ∀ x : A.domain, RCLike.re ⟪A x, (x : XC p (2 * k))⟫_ℂ ≤
      om * ‖(x : XC p (2 * k))‖ ^ 2 := by
    rintro ⟨x, W, rfl⟩
    rw [show A ⟨ofRadL p (2 * k) W, ⟨W, rfl⟩⟩ = ofRad (LERad P W) from
      preOpX_apply p (2 * k) (LERad P) W]
    change RCLike.re ⟪(ofRad (LERad P W) : XC p (2 * k)), ofRad W⟫_ℂ ≤
      om * ‖(ofRad W : XC p (2 * k))‖ ^ 2
    rw [inner_ofRad, norm_ofRad_sq]
    exact hom W W.2
  have hS : IsClosed {q : XC p (2 * k) × XC p (2 * k) |
      RCLike.re ⟪q.2, q.1⟫_ℂ ≤ om * ‖q.1‖ ^ 2} :=
    isClosed_le (RCLike.continuous_re.comp (continuous_snd.inner continuous_fst))
      (continuous_const.mul (continuous_fst.norm.pow 2))
  have hcl := forall_closure_graph hS hd
  obtain ⟨Λ, hΛ⟩ := range_closure_LE P w hη (k := k) (by omega) hϖ ⟨om, hd⟩
  obtain ⟨T, hT, -⟩ := C0Semigroup.exists_generator_eq_of_re_inner_le A.closure om (fun x => hcl x)
    (lt_of_lt_of_le (lt_add_one om) (le_max_right Λ (om + 1))) (hΛ _ (le_max_left _ _))
  exact ⟨T, hT, c0Semigroup_LE_real P T hT⟩

end LinearStability

end FluidEquations.CompressibleEuler.Implosion

end
