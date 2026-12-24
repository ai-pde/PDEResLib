import Mathlib
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevCalculus
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.HigherOrderSobolev
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.DifferenceQuotients.Library.DifferenceQuotients

/-! ## L154: Integration by parts in `H²(U)` and gradient interpolation `‖Du‖²_{L²} ≤ √d ‖u‖_{L²} ‖D²u‖_{L²}` on `C_c^∞(U)`, `H²(U) ∩ H¹₀(U)` and `H²(ℝᵈ)` -/

/-!
Integration by parts for test functions and for `u ∈ H²(U)` against `C_c^∞(U)` and `H¹₀(U)`, the
bound of the weak Laplacian by the Hessian, and the gradient interpolation inequality
(Evans §5.10, Problem 9) in integral and square-root form, on an arbitrary open `U ⊆ ℝᵈ`.

Encoding: the Library's `W^{k,p}(U)` vocabulary (L2). First and second weak partials of
`u ∈ H²(U) = WkpU d 2 2 U hU` are `WkpU.weakDeriv u 1 _ (fun _ => i)`, `WkpU.weakDeriv u 2 le_rfl ![i, j]`
(as `L²(U)` elements `WkpU.derivtoLp …`); the weak Laplacian is the sum
`∑ i, WkpU.derivtoLp u 2 le_rfl ![i, i]`; `H²(U) ∩ H¹₀(U)` is `Sobolev.H2H10 d U hU`. Classical
partials of a test function are `fderiv ℝ φ x (Pi.single i 1)` and
`iteratedFDeriv ℝ 2 φ x ![Pi.single i 1, Pi.single j 1]`.
-/

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- [tbnode: ref:456056c40966702a8638ce63] **First weak derivatives of a test-function
representative are classical**: for `U ⊆ ℝᵈ` open, `k ≥ 1`, `p ∈ [1, ∞]` and `u ∈ W^{k,p}(U)`
agreeing a.e. on `U` with `φ ∈ C_c^∞(U)`, the first weak partial `∂ᵢu` equals the classical
partial `∂ᵢφ = Dφ(·)[eᵢ]` a.e. on `U` (the `W^{k,p}` form of
`Library.Sobolev.weakDeriv_ae_eq_of_ae_eq_contDiff`).
Reference: `Sobolev.weakDeriv_one_ae_eq_classical_of_repr'`
(`PDE/FunctionSpaces/SobolevSpace/GradientInterpolationH2.lean`).
[uses: Library.Sobolev.weakDeriv_ae_eq_of_ae_eq_contDiff, Library.Sobolev.WkpU.toLower] -/
theorem weakDeriv_one_ae_eq_classical_of_repr' {k : ℕ} {p : ℝ≥0∞} (hU : IsOpen U)
    {u : WkpU d k p U hU} (hk : ((1 : ℕ+) : ℕ) ≤ k) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) (hrep : ⇑u =ᵐ[μU d U] φ) (i : Fin d) :
    (WkpU.weakDeriv u 1 hk (fun _ => i) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => fderiv ℝ φ x (Pi.single i 1) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.2.2.of_le (WithTop.coe_le_coe.mpr le_top)
  exact weakDeriv_ae_eq_of_ae_eq_contDiff (WkpU.toLower (k₁ := 1) hk u) hφ1 hrep i

end Sobolev

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library


/-!
### The clamped space `H²₀(U)` and its comparison with `H¹₀(U)`

* `WkpU.toLower_mem_WkpU0`: `W^{k+1,2}_0(U) ⊆ W^{k,2}_0(U)`; `WkpU.derivElem_mem_WkpU0`:
  `∂ᵢu ∈ H¹₀(U)` for `u ∈ H²₀(U)`; `HkU0.toH1U0` the inclusion `H²₀(U) ⊆ H¹₀(U)`, with dense
  range (`HkU0.exists_norm_sub_toH1U0_lt`);
* classical `C¹(U) ∩ C(Ū)` functions vanishing on `∂U` are `H¹₀(U)` elements
  (`exists_mem_H1U0_of_contDiffOn_of_frontier_eq_zero`), and the weak Green identity
  `∫ Δw V = −Σᵢ ∫ ∂ᵢw ∂ᵢV` for `w ∈ C²(U)`, `V ∈ H¹₀(U)`
  (`integral_laplacian_mul_eq_neg_sum_integral_fderiv_mul_weakDeriv`);
* the clamped estimate `‖u‖_{H²} ≤ C ‖Δu‖_{L²}` on `H²₀(U)` for bounded `U`
  (`exists_norm_le_norm_weakLaplacian`);
* test functions as `H²` elements (`testElemTwo`), the component bound
  `WkpU.norm_le_eLpNorm_add_sum_two`, and `H²` functions vanishing outside a compact subset lie in
  `H²₀(U)` (`mem_WkpU0_two_of_ae_zero_outside_compact`);
* bounded sequences of `H²₀(U)` converging in `H¹₀(U)` have a weak `H²₀` limit identified with the
  `H¹₀` limit (`Elliptic.exists_toH1U0_eq_of_bounded_of_tendsto`).
-/

namespace Library

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal InnerProductSpace

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- **`W^{k+1,2}_0(U) ⊆ W^{k,2}_0(U)`**: lowering the order (`WkpU.toLower`) maps the closure of
the test-function classes in `W^{k+1,2}(U)` into the closure of the test-function classes in
`W^{k,2}(U)`; in particular `H²₀(U) ⊆ H¹₀(U)`.
Reference: `Sobolev.toH1_mem_WkpU0` (`PDE/FunctionSpaces/SobolevSpace/ZeroTraceGradientH2.lean`).
[uses: Library.Sobolev.WkpU.toLowerCLM, Library.Sobolev.WkpU.coe_toLower] -/
theorem WkpU.toLower_mem_WkpU0 {k : ℕ} {u : WkpU d (k + 1) 2 U hU}
    (hu : u ∈ WkpU0 d (k + 1) 2 U hU) :
    WkpU.toLower (Nat.le_succ k) u ∈ WkpU0 d k 2 U hU := by
  have hu' : u ∈ closure (WkpU0.baseSet d (k + 1) 2 U hU) := hu
  show (WkpU.toLowerCLM k u : WkpU d k 2 U hU) ∈ closure (WkpU0.baseSet d k 2 U hU)
  exact map_mem_closure (WkpU.toLowerCLM (d := d) (U := U) (hU := hU) k).continuous hu'
    (fun v ⟨φ, hφ, hv⟩ => ⟨φ, hφ, hv⟩)

/-- **`∂ᵢu ∈ H¹₀(U)` for `u ∈ H²₀(U)`**: the first weak partial `WkpU.derivElem u i ∈ H¹(U)` of
an element of the `H²`-closure of `C_c^∞(U)` lies in the `H¹`-closure of `C_c^∞(U)`.
Reference: `Sobolev.gradElem_mem_WkpU0` (`PDE/FunctionSpaces/SobolevSpace/ZeroTraceGradientH2.lean`,
lines 117–127; there for the reference's `gradElem`). -/
theorem WkpU.derivElem_mem_WkpU0 {u : WkpU d 2 2 U hU} (hu : u ∈ WkpU0 d 2 2 U hU) (i : Fin d) :
    WkpU.derivElem u i ∈ WkpU0 d 1 2 U hU := by
  -- weak derivatives commute with subtraction, a.e.
  have hsubfn : ∀ {k : ℕ} (a b : WkpU d k 2 U hU) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d),
      (WkpU.weakDeriv (a - b) n hn s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
        fun x => (WkpU.weakDeriv a n hn s : (Fin d → ℝ) → ℝ) x -
          (WkpU.weakDeriv b n hn s : (Fin d → ℝ) → ℝ) x := by
    intro k a b n hn s
    have h := WkpU.derivToLp_sub a b n hn s
    have e1 : (WkpU.derivtoLp (a - b) n hn s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
        (WkpU.weakDeriv (a - b) n hn s : (Fin d → ℝ) → ℝ) :=
      (WkpU.weakDeriv_memLp (a - b) n hn s).coeFn_toLp
    have e2 : (WkpU.derivtoLp a n hn s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
        (WkpU.weakDeriv a n hn s : (Fin d → ℝ) → ℝ) :=
      (WkpU.weakDeriv_memLp a n hn s).coeFn_toLp
    have e3 : (WkpU.derivtoLp b n hn s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
        (WkpU.weakDeriv b n hn s : (Fin d → ℝ) → ℝ) :=
      (WkpU.weakDeriv_memLp b n hn s).coeFn_toLp
    have e4 := Lp.coeFn_sub (WkpU.derivtoLp a n hn s) (WkpU.derivtoLp b n hn s)
    rw [← h] at e4
    filter_upwards [e1, e2, e3, e4] with x h1 h2 h3 h4
    rw [← h1, h4, Pi.sub_apply, h2, h3]
  have hsubval : ∀ {k : ℕ} (a b : WkpU d k 2 U hU),
      ((a - b : WkpU d k 2 U hU) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
        fun x => (a : (Fin d → ℝ) → ℝ) x - (b : (Fin d → ℝ) → ℝ) x := by
    intro k a b
    exact AEEqFun.coeFn_sub a.val.1 b.val.1
  have hcoe : ∀ a : WkpU d 2 2 U hU,
      ((WkpU.derivElem a i : WkpU d 1 2 U hU) : (Fin d → ℝ) → ℝ) =
        (WkpU.weakDeriv a 1 (one_le_succ_pnat 1) (fun _ => i) : (Fin d → ℝ) → ℝ) := fun a => rfl
  have hu' : u ∈ closure (WkpU0.baseSet d 2 2 U hU) := hu
  obtain ⟨φ, hφ, hlim⟩ := mem_closure_iff_seq_limit.mp hu'
  have hlim' : Tendsto (fun j => WkpU.derivElem (φ j) i) atTop (𝓝 (WkpU.derivElem u i)) := by
    rw [WkpU.tendsto_iff_all_derivELpNorm] at hlim ⊢
    rintro ⟨n, hn⟩ s
    interval_cases n
    · have h1 := hlim ⟨1, by omega⟩ (fun _ => i)
      refine h1.congr fun j => ?_
      simp only [WkpU.derivELpNorm]
      refine eLpNorm_congr_ae ?_
      refine (hsubfn (φ j) u 1 _ (fun _ => i)).trans ?_
      refine EventuallyEq.trans ?_ (hsubval _ _).symm
      exact ae_of_all _ fun x => rfl
    · have hs : s = fun _ => s 0 := funext fun a => by rw [Subsingleton.elim a 0]
      have h2 := hlim ⟨2, by omega⟩ ![i, s 0]
      refine h2.congr fun j => ?_
      simp only [WkpU.derivELpNorm]
      refine eLpNorm_congr_ae ?_
      refine (hsubfn (φ j) u 2 le_rfl ![i, s 0]).trans ?_
      have hd1 := WkpU.weakDeriv_derivElem_ae (φ j) i (s 0)
      have hd2 := WkpU.weakDeriv_derivElem_ae u i (s 0)
      have hX := hsubfn (WkpU.derivElem (φ j) i) (WkpU.derivElem u i) 1 le_rfl (fun _ => s 0)
      rw [hs]
      filter_upwards [hd1, hd2, hX] with x h1 h2 h3
      rw [h1, h2] at h3
      exact h3.symm
  show WkpU.derivElem u i ∈ closure (WkpU0.baseSet d 1 2 U hU)
  refine mem_closure_of_tendsto hlim' (Eventually.of_forall fun j => ?_)
  obtain ⟨ψ, hψ, hrep⟩ := hφ j
  refine ⟨fun x => fderiv ℝ ψ x (Pi.single i 1), fderiv_single_mem_Cc_inftyU hψ i, ?_⟩
  rw [hcoe]
  exact weakDeriv_one_ae_eq_classical_of_repr' hU _ hψ hrep i

/-- **The element of `H¹₀(U)` of `u ∈ H²₀(U)`** (the inclusion `H²₀(U) ⊆ H¹₀(U)`): the same
function, viewed with its first-order weak derivatives only.
Encoding: a plain function on the subtype, so that statements about the singular perturbation
`εΔ²u − Δu = f` can compare `u ∈ H²₀(U)` with the `H¹₀(U)` solution of the limit problem
(`Library.Elliptic.poissonSolOp`); `(HkU0.toH1U0 u).val = WkpU.toLower (Nat.le_succ 1) u.val`
holds by `rfl`, the form used by `Library.Sobolev.H2H10.toH1U0`. -/
noncomputable def HkU0.toH1U0 (u : HkU0 d 2 U hU) : H1U0 d U hU :=
  ⟨WkpU.toLower (Nat.le_succ 1) u.val, WkpU.toLower_mem_WkpU0 u.property⟩

/-- **`H²₀(U)` is dense in `H¹₀(U)`**: every `v ∈ H¹₀(U)` is within any `η > 0` (in `H¹`) of
the `H¹₀` element `HkU0.toH1U0 ψ` of some `ψ ∈ H²₀(U)` — both spaces are closures of
`C_c^∞(U)`, and a test function is an element of `H²₀(U)`.
Reference: `Elliptic.SingularPerturbation.exists_H20_approx`
(`PDE/Equations/Elliptic/SingularPerturbationBiharmonic.lean`). -/
theorem HkU0.exists_norm_sub_toH1U0_lt (v : H1U0 d U hU) {η : ℝ} (hη : 0 < η) :
    ∃ ψ : HkU0 d 2 U hU, ‖v - HkU0.toH1U0 ψ‖ < η := by
  have hv : v.val ∈ closure (WkpU0.baseSet d 1 2 U hU) := v.property
  obtain ⟨b, hbm, hdist⟩ := Metric.mem_closure_iff.mp hv η hη
  obtain ⟨φ, hφ, hrep⟩ := hbm
  have hmem2 : testClass (U := U) hφ.2.2.continuous hφ.1 ∈ WkpU d 2 2 U hU := by
    refine mem_WkpU_succ_of_forall (testClass_memLp _ _) fun i => ?_
    have hDφ := FderivCcinfty (fun _ : Fin 1 => i) hφ
    refine ⟨testClass (U := U) hDφ.2.2.continuous hDφ.1, testClass_mem_WkpU hDφ, ?_⟩
    exact isWeakMultiDerivU_one_of_Cc hU hφ _ (testClass_coe _ _) (testClass_coe _ _)
  obtain ⟨ψv, hψv⟩ : ∃ ψv : WkpU d 2 2 U hU, (ψv : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] φ :=
    ⟨⟨_, hmem2⟩, testClass_coe hφ.2.2.continuous hφ.1⟩
  have hψ0 : ψv ∈ WkpU0 d 2 2 U hU := subset_closure ⟨φ, hφ, hψv⟩
  refine ⟨⟨ψv, hψ0⟩, ?_⟩
  have hbeq : (HkU0.toH1U0 (⟨ψv, hψ0⟩ : HkU0 d 2 U hU)).val = b :=
    WkpU.ext_ae (hψv.trans hrep.symm)
  have : ‖v - HkU0.toH1U0 (⟨ψv, hψ0⟩ : HkU0 d 2 U hU)‖ =
      dist v.val (HkU0.toH1U0 (⟨ψv, hψ0⟩ : HkU0 d 2 U hU)).val := by
    rw [dist_eq_norm]; rfl
  rw [this, hbeq]
  exact hdist

/-- [tbnode: ref:11f50d3770d3a9543fa0fe09] **`C¹(U) ∩ C(Ū)`, zero on `∂U`, gradient in `L²`
⇒ `H¹₀(U)`**: let `U ⊆ ℝᵈ` be bounded and open and `w ∈ C¹(U) ∩ C(Ū)` with `w = 0` on `∂U`
and classical partials `∂ᵢw ∈ L²(U)`. Then there is `W ∈ H¹₀(U)` with `W = w` and
`∂ᵢW = ∂ᵢw` a.e. on `U`.
Reference: `Sobolev.exists_mem_H1U0_of_contDiffOn_of_frontier_eq_zero`
(`PDE/FunctionSpaces/SobolevSpace/ClassicalC2ZeroBoundaryH1U0.lean`, lines 66–76).
[uses: Library.Sobolev.isWeakPartialDerivOn_of_contDiffOn, Library.Sobolev.IsW1pOn.exists_WkpU,
Library.Sobolev.mem_WkpU0_of_continuousOn_closure_of_frontier_eq_zero] -/
theorem exists_mem_H1U0_of_contDiffOn_of_frontier_eq_zero (hb : IsBounded U)
    {w : (Fin d → ℝ) → ℝ} (hw : ContDiffOn ℝ 1 w U) (hwc : ContinuousOn w (closure U))
    (h0 : ∀ x ∈ frontier U, w x = 0)
    (hgrad : ∀ i, MemLp (fun y => fderiv ℝ w y (Pi.single i 1)) 2 (μU d U)) :
    ∃ W : HkU d 1 U hU, W ∈ H1U0 d U hU ∧ (W : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] w ∧
      ∀ i, (WkpU.weakDeriv W 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
        fun y => fderiv ℝ w y (Pi.single i 1) := by
  haveI := isFiniteMeasure_μU_of_isBounded (d := d) hb
  have hwL2 : MemLp w 2 (μU d U) := by
    obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hwc
    refine MemLp.of_bound ((hwc.mono subset_closure).aestronglyMeasurable hU.measurableSet) C ?_
    rw [μU, ae_restrict_iff' hU.measurableSet]
    exact ae_of_all _ fun x hx => hC x (subset_closure hx)
  have hW1 : IsW1pOn 2 U w (fun i y => fderiv ℝ w y (Pi.single i 1)) :=
    ⟨hwL2, hgrad, fun i => isWeakPartialDerivOn_of_contDiffOn hU hw i⟩
  obtain ⟨W, hWw, hWd⟩ := hW1.exists_WkpU (hU := hU)
  exact ⟨W, mem_WkpU0_of_continuousOn_closure_of_frontier_eq_zero (by norm_num) hb W hwc hWw h0,
    hWw, hWd⟩

/-- [tbnode: ref:3c31d7a844293094b768a9a6] **Weak Green identity against `H¹₀(U)`**: for an open
`U ⊆ ℝᵈ`, `w ∈ C²(U)` with classical partials `∂ᵢw ∈ L²(U)` and classical Laplacian
`Δw = Σᵢ ∂ᵢᵢw ∈ L²(U)`, and every `V ∈ H¹₀(U)`,
`∫_U (Δw) V = −Σᵢ ∫_U ∂ᵢw ∂ᵢV`, i.e. `∫_U (−Δw) V = ∫_U ∇w · ∇V`.
No regularity of `w` across `∂U` is needed.
Reference: `Sobolev.integral_coordLap_mul_eq_neg_sum_integral_fderiv_mul_weakDeriv`
(`PDE/FunctionSpaces/SobolevSpace/ClassicalC2ZeroBoundaryH1U0.lean`, lines 111–170).
[uses: Library.Sobolev.integral_mul_fderiv_eq_neg_of_contDiffOn, Library.weakDeriv_eq_classical_of_rep] -/
theorem integral_laplacian_mul_eq_neg_sum_integral_fderiv_mul_weakDeriv
    {w : (Fin d → ℝ) → ℝ} (hw : ContDiffOn ℝ 2 w U)
    (hgrad : ∀ i, MemLp (fun y => fderiv ℝ w y (Pi.single i 1)) 2 (μU d U))
    (hlap : MemLp (fun y => ∑ i, iterDerivAlong w (fun _ : Fin 2 => i) y) 2 (μU d U))
    {V : HkU d 1 U hU} (hV : V ∈ H1U0 d U hU) :
    ∫ y, (∑ i, iterDerivAlong w (fun _ : Fin 2 => i) y) * (V : (Fin d → ℝ) → ℝ) y ∂(μU d U) =
      -∑ i, ∫ y, fderiv ℝ w y (Pi.single i 1) *
        (WkpU.weakDeriv V 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) y ∂(μU d U) := by
  set L : (Fin d → ℝ) → ℝ := fun y => ∑ i, iterDerivAlong w (fun _ : Fin 2 => i) y with hLdef
  set G : Lp ℝ 2 (μU d U) := hlap.toLp _ with hG
  set g : Fin d → Lp ℝ 2 (μU d U) := fun i => (hgrad i).toLp _ with hg
  -- the derivative maps are `1`-Lipschitz on `H¹(U)`
  have hDcont : ∀ i : Fin d, Continuous fun v : HkU d 1 U hU =>
      WkpU.derivtoLp v 1 le_rfl (fun _ => i) := by
    intro i
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun v v' => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    calc ‖WkpU.derivtoLp v 1 le_rfl (fun _ => i) - WkpU.derivtoLp v' 1 le_rfl (fun _ => i)‖
        = ‖WkpU.derivtoLp (v - v') 1 le_rfl (fun _ => i)‖ :=
          congrArg norm (WkpU.derivToLp_sub v v' 1 le_rfl _).symm
      _ ≤ ‖v - v'‖ := WkpU.norm_derivtoLp_le _ 1 le_rfl _
  set S : Set (HkU d 1 U hU) := {v | ⟪G, WkpU.toLpCLM v⟫_ℝ =
    -∑ i, ⟪g i, WkpU.derivtoLp v 1 le_rfl (fun _ => i)⟫_ℝ} with hS
  have hclosed : IsClosed S :=
    isClosed_eq (continuous_const.inner WkpU.toLpCLM.continuous)
      (continuous_finsetSum Finset.univ (f := fun i (v : HkU d 1 U hU) =>
        ⟪g i, WkpU.derivtoLp v 1 le_rfl (fun _ => i)⟫_ℝ)
        fun i _ => continuous_const.inner (𝕜 := ℝ) (hDcont i)).neg
  have hL : ∀ v : HkU d 1 U hU, ⟪G, WkpU.toLpCLM v⟫_ℝ =
      ∫ y, L y * (v : (Fin d → ℝ) → ℝ) y ∂(μU d U) := by
    intro v
    rw [WkpU.toLpCLM_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hlap.coeFn_toLp, WkpU.coeFn_toLp v] with y h1 h2
    rw [h1, h2, Real.inner_apply]
  have hR : ∀ (v : HkU d 1 U hU) (i : Fin d),
      ⟪g i, WkpU.derivtoLp v 1 le_rfl (fun _ => i)⟫_ℝ =
      ∫ y, fderiv ℝ w y (Pi.single i 1) *
        (WkpU.weakDeriv v 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) y ∂(μU d U) := by
    intro v i
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hgrad i).coeFn_toLp,
      (WkpU.weakDeriv_memLp v 1 le_rfl (fun _ => i)).coeFn_toLp] with y h1 h2
    have h2' : (WkpU.derivtoLp v 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) y =
        (WkpU.weakDeriv v 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) y := h2
    rw [h1, Real.inner_apply, h2']
  -- the test-function case
  have hdi : ∀ i : Fin d, ContDiffOn ℝ 1 (fun z => fderiv ℝ w z (Pi.single i 1)) U := fun i =>
    (hw.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have hpt : ∀ y ∈ U, L y =
      ∑ i, fderiv ℝ (fun z => fderiv ℝ w z (Pi.single i 1)) y (Pi.single i 1) := by
    intro y hy
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd2 : DifferentiableAt ℝ (fderiv ℝ w) y :=
      ((hw.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn one_ne_zero y
        hy).differentiableAt (hU.mem_nhds hy)
    have h := (hd2.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i 1 : Fin d → ℝ) y)).fderiv
    simp only [iterDerivAlong, iteratedFDeriv_two_apply]
    rw [h]
    simp [unitSeq]
  have htest : ∀ {φ : (Fin d → ℝ) → ℝ}, φ ∈ Cc_inftyU d U →
      ∫ y in U, L y * φ y =
        -∑ i, ∫ y in U, fderiv ℝ w y (Pi.single i 1) * fderiv ℝ φ y (Pi.single i 1) := by
    intro φ hφ
    have hint : ∀ i, Integrable
        (fun y => fderiv ℝ (fun z => fderiv ℝ w z (Pi.single i 1)) y (Pi.single i 1) * φ y)
        (volume.restrict U) := by
      intro i
      have hc : ContinuousOn
          (fun y => fderiv ℝ (fun z => fderiv ℝ w z (Pi.single i 1)) y (Pi.single i 1)) U :=
        ((hdi i).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
      exact (Background.FunctionalAnalysis.TestFunctionPairingND.integrable_mul_of_continuousOn_of_tsupport_subset (μ := volume) hU hc
        hφ.2.2.continuous hφ.1 hφ.2.1).integrableOn
    have e0 : ∫ y in U, L y * φ y = ∫ y in U,
        (∑ i, fderiv ℝ (fun z => fderiv ℝ w z (Pi.single i 1)) y (Pi.single i 1)) * φ y :=
      setIntegral_congr_fun hU.measurableSet fun y hy => by simp only [hpt y hy]
    rw [e0]
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => hint i), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_fderiv_eq_neg_of_contDiffOn hU (hdi i) hφ (Pi.single i 1), neg_neg]
  have hbase : WkpU0.baseSet d 1 2 U hU ⊆ S := by
    rintro v ⟨φ, hφ, hrepr⟩
    show ⟪G, WkpU.toLpCLM v⟫_ℝ = -∑ i, ⟪g i, WkpU.derivtoLp v 1 le_rfl (fun _ => i)⟫_ℝ
    rw [hL]
    simp only [hR]
    have e1 : ∫ y, L y * (v : (Fin d → ℝ) → ℝ) y ∂(μU d U) = ∫ y in U, L y * φ y := by
      refine integral_congr_ae ?_
      filter_upwards [hrepr] with y hy
      rw [hy]
    have hvt : v = testElem (hU := hU) 2 hφ := by
      apply Subtype.ext
      apply Subtype.ext
      exact AEEqFun.ext (hrepr.trans (testElem_coe (hU := hU) 2 hφ).symm)
    have e2 : ∀ i, ∫ y, fderiv ℝ w y (Pi.single i 1) *
        (WkpU.weakDeriv v 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) y
          ∂(μU d U) = ∫ y in U, fderiv ℝ w y (Pi.single i 1) * fderiv ℝ φ y (Pi.single i 1) := by
      intro i
      rw [hvt]
      refine integral_congr_ae ?_
      filter_upwards [weakDeriv_testElem_ae (hU := hU) 2 hφ i] with y hy
      rw [hy]
    rw [e1]
    simp only [e2]
    exact htest hφ
  have hmem : V ∈ S := closure_minimal hbase hclosed hV
  have := hmem
  simp only [hS, mem_setOf_eq, hL, hR] at this
  exact this

end Sobolev

end Library

namespace Library

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- [tbnode: ref:42b10a29855f91b1000dade4] **Clamped elliptic estimate**: for a bounded open
`U ⊆ ℝᵈ` there is `C > 0` such that every `u ∈ H²₀(U)` (the `H²`-closure of `C_c^∞(U)`)
satisfies `‖u‖_{H²(U)} ≤ C ‖Δu‖_{L²(U)}`, `Δu = Σᵢ ∂ᵢᵢu` the weak Laplacian.
Reference: `Sobolev.exists_norm_le_norm_weakLaplacian`
(`PDE/FunctionSpaces/SobolevSpace/ZeroTraceGradientH2.lean`, lines 216–263).
[uses: Library.Sobolev.WkpU.toLower_mem_WkpU0, Library.Elliptic.exists_poincare_dirichletEnergy,
Library.Sobolev.WkpU.norm_sq_eq_top_add_toLower_sq, Library.Sobolev.integral_sq_fderiv_eq_neg] -/
theorem exists_norm_le_norm_weakLaplacian (hb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WkpU d 2 2 U hU, u ∈ WkpU0 d 2 2 U hU →
      ‖u‖ ≤ C * ‖∑ i, WkpU.derivtoLp u 2 le_rfl ![i, i]‖ := by
  have hDcont : ∀ s : Fin 2 → Fin d,
      Continuous fun v : WkpU d 2 2 U hU => WkpU.derivtoLp v 2 le_rfl s := by
    intro s
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun v v' => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    calc ‖WkpU.derivtoLp v 2 le_rfl s - WkpU.derivtoLp v' 2 le_rfl s‖
        = ‖WkpU.derivtoLp (v - v') 2 le_rfl s‖ :=
          congrArg norm (WkpU.derivToLp_sub v v' 2 le_rfl s).symm
      _ ≤ ‖v - v'‖ := WkpU.norm_derivtoLp_le _ 2 le_rfl _
  -- Step 1: `‖Δv‖² = Σᵢⱼ ‖∂ᵢⱼv‖²` for test classes (two integrations by parts)
  have hbase : ∀ v ∈ WkpU0.baseSet d 2 2 U hU,
      ‖∑ i, WkpU.derivtoLp v 2 le_rfl ![i, i]‖ ^ 2 =
        ∑ i, ∑ j, ‖WkpU.derivtoLp v 2 le_rfl ![i, j]‖ ^ 2 := by
    rintro v ⟨φ, hφ, hrep⟩
    set e : Fin d → (Fin d → ℝ) := fun a => Pi.single a 1 with he
    set D : Fin d → Fin d → (Fin d → ℝ) → ℝ :=
      fun a b x => fderiv ℝ (fun y => fderiv ℝ φ y (e a)) x (e b) with hD
    have hφa : ∀ a, (fun x => fderiv ℝ φ x (e a)) ∈ Cc_inftyU d U := fun a =>
      fderiv_single_mem_Cc_inftyU hφ a
    have hDmem : ∀ a b, D a b ∈ Cc_inftyU d U := fun a b =>
      fderiv_single_mem_Cc_inftyU (hφa a) b
    have hDae : ∀ a b, (WkpU.derivtoLp v 2 le_rfl ![a, b] : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
        D a b := by
      intro a b
      have h1 : (WkpU.derivtoLp v 2 le_rfl ![a, b] : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
          (WkpU.weakDeriv v 2 le_rfl ![a, b] : (Fin d → ℝ) → ℝ) :=
        (WkpU.weakDeriv_memLp v 2 le_rfl ![a, b]).coeFn_toLp
      have h2 := (WkpU.weakDeriv_derivElem_ae v a b).symm
      have hrepa : ((WkpU.derivElem v a : WkpU d 1 2 U hU) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
          fun x => fderiv ℝ φ x (e a) :=
        weakDeriv_one_ae_eq_classical_of_repr' hU (one_le_succ_pnat 1) hφ hrep a
      have h3 := weakDeriv_one_ae_eq_classical_of_repr' hU le_rfl (hφa a) hrepa b
      exact h1.trans (h2.trans h3)
    have hvol : ∀ {f g : (Fin d → ℝ) → ℝ}, tsupport f ⊆ U →
        ∫ x, f x * g x ∂μU d U = ∫ x, f x * g x := by
      intro f g hf
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hf h)), zero_mul]
    have hinner : ∀ a b a' b', ⟪WkpU.derivtoLp v 2 le_rfl ![a, b],
        WkpU.derivtoLp v 2 le_rfl ![a', b']⟫_ℝ = ∫ x, D a b x * D a' b' x := by
      intro a b a' b'
      rw [L2.inner_def, ← hvol (hDmem a b).2.1]
      refine integral_congr_ae ?_
      filter_upwards [hDae a b, hDae a' b'] with x h1 h2
      rw [Real.inner_apply, h1, h2, mul_comm]
    have hω : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have hcomm : ∀ {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}, ContDiffAt ℝ 2 f x → ∀ v w,
        fderiv ℝ (fun y => fderiv ℝ f y v) x w = fderiv ℝ (fun y => fderiv ℝ f y w) x v := by
      intro f x hf v w
      have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
        (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      rw [fderiv_clm_apply hd (differentiableAt_const _),
        fderiv_clm_apply hd (differentiableAt_const _)]
      simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply]
      exact (hf.isSymmSndFDerivAt (by simp)).eq w v
    have hkey : ∀ a b, ∫ x, D a a x * D b b x = ∫ x, D a b x * D a b x := by
      intro a b
      set φa : (Fin d → ℝ) → ℝ := fun x => fderiv ℝ φ x (e a) with hφadef
      set φb : (Fin d → ℝ) → ℝ := fun x => fderiv ℝ φ x (e b) with hφbdef
      have hφas := (hφa a).2.2
      have hφbs := (hφa b).2.2
      have hDbb : ContDiff ℝ 1 (D b b) := (hDmem b b).2.2.of_le h1
      have hDba : ContDiff ℝ 1 (D b a) := (hDmem b a).2.2.of_le h1
      have ibp1 := Background.FunctionalAnalysis.TestFunctionPairingND.integral_mul_dirDeriv_eq_neg (μ := volume) isOpen_univ hDbb.contDiffOn
        (hφas.of_le h1) (hφa a).1 (subset_univ _) (e a)
      have ibp2 := Background.FunctionalAnalysis.TestFunctionPairingND.integral_mul_dirDeriv_eq_neg (μ := volume) isOpen_univ
        (hφas.of_le h1).contDiffOn hDba (hDmem b a).1 (subset_univ _) (e b)
      have sch1 : ∀ x, fderiv ℝ (D b b) x (e a) = fderiv ℝ (D b a) x (e b) := fun x =>
        hcomm (hφbs.of_le h2).contDiffAt (e b) (e a)
      have sch2 : ∀ x, D b a x = D a b x := fun x =>
        hcomm (hφ.2.2.of_le h2).contDiffAt (e b) (e a)
      calc ∫ x, D a a x * D b b x = ∫ x, D b b x * fderiv ℝ φa x (e a) := by
            congr 1; ext x; rw [mul_comm]
        _ = -∫ x, fderiv ℝ (D b b) x (e a) * φa x := ibp1
        _ = -∫ x, φa x * fderiv ℝ (D b a) x (e b) := by
            congr 2; ext x; rw [sch1 x, mul_comm]
        _ = ∫ x, fderiv ℝ φa x (e b) * D b a x := by rw [ibp2, neg_neg]
        _ = ∫ x, D a b x * D a b x := by
            congr 1; ext x; rw [sch2 x]
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← real_inner_self_eq_norm_sq, hinner, hinner, hkey]
  -- Step 2: closure
  have hclosed : IsClosed {v : WkpU d 2 2 U hU |
      ‖∑ i, WkpU.derivtoLp v 2 le_rfl ![i, i]‖ ^ 2 =
        ∑ i, ∑ j, ‖WkpU.derivtoLp v 2 le_rfl ![i, j]‖ ^ 2} :=
    isClosed_eq ((continuous_norm.comp (continuous_finsetSum _ fun i _ => hDcont _)).pow 2)
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (continuous_norm.comp (hDcont _)).pow 2)
  have hlapId : ∀ u : WkpU d 2 2 U hU, u ∈ WkpU0 d 2 2 U hU →
      ‖∑ i, WkpU.derivtoLp u 2 le_rfl ![i, i]‖ ^ 2 =
        ∑ i, ∑ j, ‖WkpU.derivtoLp u 2 le_rfl ![i, j]‖ ^ 2 := fun u hu =>
    closure_minimal (by intro v hv; exact hbase v hv) hclosed hu
  -- Step 3: Poincaré for `u` and `∂ᵢu`, and assembly
  obtain ⟨Cp, hCp, hP⟩ := Elliptic.exists_poincare_dirichletEnergy (hU := hU) hb
  refine ⟨Real.sqrt (1 + Cp + Cp ^ 2), Real.sqrt_pos.mpr (by positivity), fun u hu => ?_⟩
  set L := ‖∑ i, WkpU.derivtoLp u 2 le_rfl ![i, i]‖ with hL
  set H := ∑ i, ∑ j, ‖WkpU.derivtoLp u 2 le_rfl ![i, j]‖ ^ 2 with hH
  set G := ∑ i, ‖WkpU.derivtoLp u 1 (one_le_succ_pnat 1) (fun _ => i)‖ ^ 2 with hG
  have hHL : H = L ^ 2 := (hlapId u hu).symm
  have hT : ‖WkpU.toLp u‖ ^ 2 ≤ Cp * G := by
    have h := hP ⟨WkpU.toLower (Nat.le_succ 1) u, WkpU.toLower_mem_WkpU0 hu⟩
    exact h
  have hGH : G ≤ Cp * H := by
    have hi : ∀ i, ‖WkpU.derivtoLp u 1 (one_le_succ_pnat 1) (fun _ => i)‖ ^ 2 ≤
        Cp * ∑ j, ‖WkpU.derivtoLp u 2 le_rfl ![i, j]‖ ^ 2 := by
      intro i
      have h := hP ⟨WkpU.derivElem u i, WkpU.derivElem_mem_WkpU0 hu i⟩
      have e1 : WkpU.toLp (WkpU.derivElem u i) =
          WkpU.derivtoLp u 1 (one_le_succ_pnat 1) (fun _ => i) := rfl
      have e2 : ∀ j, Elliptic.gradComp (WkpU.derivElem u i) j =
          WkpU.derivtoLp u 2 le_rfl ![i, j] := by
        intro j
        apply Lp.ext
        have g1 : (Elliptic.gradComp (WkpU.derivElem u i) j : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
            (WkpU.weakDeriv (WkpU.derivElem u i) 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) :=
          (WkpU.weakDeriv_memLp (WkpU.derivElem u i) 1 le_rfl (fun _ => j)).coeFn_toLp
        have g2 : (WkpU.derivtoLp u 2 le_rfl ![i, j] : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
            (WkpU.weakDeriv u 2 le_rfl ![i, j] : (Fin d → ℝ) → ℝ) :=
          (WkpU.weakDeriv_memLp u 2 le_rfl ![i, j]).coeFn_toLp
        exact g1.trans ((WkpU.weakDeriv_derivElem_ae u i j).trans g2.symm)
      have h' : ‖WkpU.toLp (WkpU.derivElem u i)‖ ^ 2 ≤
          Cp * Elliptic.dirichletEnergy (WkpU.derivElem u i) := h
      rw [e1] at h'
      refine h'.trans (le_of_eq ?_)
      unfold Elliptic.dirichletEnergy
      simp only [e2]
    calc G ≤ ∑ i, Cp * ∑ j, ‖WkpU.derivtoLp u 2 le_rfl ![i, j]‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hi i
      _ = Cp * H := by rw [Finset.mul_sum]
  have hnorm : ‖u‖ ^ 2 = H + (‖WkpU.toLp u‖ ^ 2 + G) := by
    have e1 := WkpU.norm_sq_eq_top_add_toLower_sq (k := 1) u
    have e2 := Elliptic.norm_sq_eq_toLp_add_dirichletEnergy (WkpU.toLower (Nat.le_succ 1) u)
    rw [e1, e2]
    congr 1
    · refine (Fintype.sum_equiv (finTwoArrowEquiv (Fin d)) _
        (fun p => ‖WkpU.derivtoLp u 2 le_rfl ![p.1, p.2]‖ ^ 2) fun s => ?_).trans ?_
      · have hs : ![(finTwoArrowEquiv (Fin d) s).1, (finTwoArrowEquiv (Fin d) s).2] = s := by
          funext j; fin_cases j <;> rfl
        show _ = ‖WkpU.derivtoLp u 2 le_rfl
          ![(finTwoArrowEquiv (Fin d) s).1, (finTwoArrowEquiv (Fin d) s).2]‖ ^ 2
        rw [hs]
        rfl
      · rw [hH]
        exact Fintype.sum_prod_type' (fun i j => ‖WkpU.derivtoLp u 2 le_rfl ![i, j]‖ ^ 2)
  have hfin : ‖u‖ ^ 2 ≤ (1 + Cp + Cp ^ 2) * L ^ 2 := by
    rw [hnorm, ← hHL]
    have hH0 : 0 ≤ H := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hGH hCp]
  calc ‖u‖ = Real.sqrt (‖u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((1 + Cp + Cp ^ 2) * L ^ 2) := Real.sqrt_le_sqrt hfin
    _ = Real.sqrt (1 + Cp + Cp ^ 2) * L := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

end Sobolev

end Library

namespace Library

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-- **`H²` norm bound by components**: for `v ∈ H²(U)`,
`‖v‖_{H²} ≤ ‖v‖_{L²} + Σᵢ ‖∂ᵢv‖_{L²} + Σᵢ Σⱼ ‖∂ⱼ(∂ᵢv)‖_{L²}`, the first partials being the
`H¹` elements `WkpU.derivElem v i`.
Reference: `Sobolev.norm_le_toLp_add_grad_add_hess`
(`PDE/FunctionSpaces/SobolevSpace/ZeroTraceGradientH2.lean`). -/
theorem WkpU.norm_le_eLpNorm_add_sum_two {hU : IsOpen U} (v : WkpU d 2 2 U hU) :
    ‖v‖ ≤ (eLpNorm (v : (Fin d → ℝ) → ℝ) 2 (μU d U)).toReal +
      ∑ i, (eLpNorm (WkpU.derivElem v i : (Fin d → ℝ) → ℝ) 2 (μU d U)).toReal +
      ∑ i, ∑ j, (eLpNorm (WkpU.weakDeriv (WkpU.derivElem v i) 1 le_rfl (fun _ => j) :
        (Fin d → ℝ) → ℝ) 2 (μU d U)).toReal := by
  refine (WkpU.norm_le_sum_derivELpNorm v).trans (le_of_eq ?_)
  rw [Fin.sum_univ_three]
  congr 1
  congr 1
  · simp only [Fin.val_zero]
    rw [Fintype.sum_unique]
    rfl
  · simp only [Fin.val_one]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun s => ?_
    have hs : s = fun _ => s 0 := funext fun j => by rw [Fin.fin_one_eq_zero j]
    have h := WkpU.eLpNorm_weakDeriv_eq v 1 (one_le_succ_pnat 1) s
    show (WkpU.derivELpNorm v ((1 : ℕ+) : ℕ) s).toReal = _
    rw [← h, hs]
    rfl
  · simp only [Fin.val_two]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin d) _ _ fun s => ?_
    have h2 := WkpU.eLpNorm_weakDeriv_eq v 2 le_rfl s
    show (WkpU.derivELpNorm v ((2 : ℕ+) : ℕ) s).toReal = _
    rw [← h2]
    have hs : s = ![s 0, s 1] := by funext a; fin_cases a <;> rfl
    congr 1
    refine (eLpNorm_congr_ae ?_)
    have h := WkpU.weakDeriv_derivElem_ae v (s 0) (s 1)
    rw [← hs] at h
    exact h.symm

/-- A test function `φ ∈ C_c^∞(U)` is (the class of) an element of `H²(U)`.
Reference: `Sobolev.testElemH2` (`PDE/FunctionSpaces/SobolevSpace/ZeroTraceGradientH2.lean`). -/
theorem testClass_mem_WkpU_two {hU : IsOpen U} {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    testClass (U := U) hφ.2.2.continuous hφ.1 ∈ WkpU d 2 2 U hU := by
  refine mem_WkpU_succ_of_forall (testClass_memLp _ _) fun i => ?_
  have hDφ := FderivCcinfty (fun _ : Fin 1 => i) hφ
  refine ⟨testClass (U := U) hDφ.2.2.continuous hDφ.1, testClass_mem_WkpU hDφ, ?_⟩
  exact isWeakMultiDerivU_one_of_Cc hU hφ _ (testClass_coe _ _) (testClass_coe _ _)

/-- The element of `H²(U)` of a test function `φ ∈ C_c^∞(U)`.
Reference: `Sobolev.testElemH2` (`PDE/FunctionSpaces/SobolevSpace/ZeroTraceGradientH2.lean`). -/
noncomputable def testElemTwo {hU : IsOpen U} {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    WkpU d 2 2 U hU :=
  ⟨testClass (U := U) hφ.2.2.continuous hφ.1, testClass_mem_WkpU_two hφ⟩

/-- `testElemTwo hφ = φ` a.e. on `U`.
Reference: `Sobolev.testElemH2_coe` (`PDE/FunctionSpaces/SobolevSpace/ZeroTraceGradientH2.lean`). -/
theorem testElemTwo_coe {hU : IsOpen U} {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    ((testElemTwo (hU := hU) hφ : WkpU d 2 2 U hU) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] φ :=
  testClass_coe hφ.2.2.continuous hφ.1

/-- `testElemTwo hφ` lies in the base set of `H²₀(U)`.
Reference: `Sobolev.testElemH2_mem_baseSet` (`PDE/FunctionSpaces/SobolevSpace/ZeroTraceGradientH2.lean`). -/
theorem testElemTwo_mem_baseSet {hU : IsOpen U} {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    testElemTwo (hU := hU) hφ ∈ WkpU0.baseSet d 2 2 U hU :=
  ⟨φ, hφ, testElemTwo_coe hφ⟩

/-- The first partial of `testElemTwo hφ` is the test element of `∂ᵢφ`.
Reference: `Sobolev.weakDeriv_two_testElemH2_mollify_ae` (first step;
`PDE/FunctionSpaces/SobolevSpace/CompactSupportInW0Order2.lean`). -/
theorem derivElem_testElemTwo {hU : IsOpen U} {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U)
    (i : Fin d) :
    WkpU.derivElem (testElemTwo (hU := hU) hφ) i = testElem 2 (fderiv_single_mem_Cc_inftyU hφ i) := by
  apply WkpU.ext_ae
  have h1 := weakDeriv_one_ae_eq_classical_of_repr' hU (u := testElemTwo (hU := hU) hφ)
    (one_le_succ_pnat 1) hφ (testElemTwo_coe hφ) i
  filter_upwards [h1, testElem_coe (hU := hU) 2 (fderiv_single_mem_Cc_inftyU hφ i)] with x hx1 hx2
  exact hx1.trans hx2.symm

/-- **Compactly supported `H²(U)` functions lie in `H²₀(U)`**: if `v ∈ H²(U)` vanishes a.e.
outside a compact `K ⊆ U`, then `v ∈ H²₀(U)`.
Reference: `Sobolev.mem_WkpU0_two_of_ae_zero_outside_compact`
(`PDE/FunctionSpaces/SobolevSpace/CompactSupportInW0Order2.lean`). -/
theorem mem_WkpU0_two_of_ae_zero_outside_compact {hU : IsOpen U} (v : WkpU d 2 2 U hU)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hv : ∀ᵐ x ∂(μU d U), x ∉ K → v x = 0) :
    v ∈ WkpU0 d 2 2 U hU := by
  have hp1 : (1 : ℝ≥0∞) ≤ 2 := one_le_two
  have hpt : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (half_pos hδ)
  set φ : ℕ → ContDiffBump (0 : Fin d → ℝ) := fun n => Mollifier.stdBumpSeq (n + n₀) with hφ
  have hr : ∀ n, (φ n).rOut ≤ δ / 2 := by
    intro n
    rw [hφ]; dsimp only
    rw [Mollifier.stdBumpSeq_rOut]
    refine le_trans ?_ hn₀.le
    have : ((n₀ : ℝ) + 1) ≤ ((n + n₀ : ℕ) : ℝ) + 1 := by
      push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact one_div_le_one_div_of_le (by positivity) this
  have hKn : ∀ n, cthickening ((φ n).rOut + (φ n).rOut) K ⊆ U := fun n =>
    (cthickening_mono (by linarith [hr n]) K).trans hδK
  have hKn' : ∀ n, cthickening (φ n).rOut K ⊆ U := fun n =>
    (cthickening_mono (by linarith [hr n, (φ n).rOut_pos]) K).trans hδK
  -- the first-order element and the gradient elements
  set v1 : WkpU d 1 2 U hU := WkpU.toLower (Nat.le_succ 1) v with hv1
  have hv1z : ∀ᵐ x ∂(μU d U), x ∉ K → v1 x = 0 := hv
  have hgz : ∀ i, ∀ᵐ x ∂(μU d U), x ∉ K → (WkpU.derivElem v i) x = 0 := fun i =>
    weakDeriv_ae_zero_outside v1 hK.isClosed hv1z i
  have hmem : ∀ n, mollify (φ n) U v.val.val ∈ Cc_inftyU d U := fun n =>
    mollify_mem_Cc_inftyU_of_compact hU (φ n) (WkpU.memLp v) hK hv (hKn' n)
  set w : ℕ → WkpU d 2 2 U hU := fun n => testElemTwo (hmem n) with hw
  have hwbase : ∀ n, w n ∈ WkpU0.baseSet d 2 2 U hU := fun n => testElemTwo_mem_baseSet (hmem n)
  -- `∂ᵢ(η ⋆ v) = η ⋆ ∂ᵢv` as functions
  have hfun : ∀ n i, (fun x => fderiv ℝ (mollify (φ n) U v.val.val) x (Pi.single i 1))
      = mollify (φ n) U (WkpU.derivElem v i).val.val := by
    intro n i
    funext x
    exact fderiv_mollify_eq_mollify_weakDeriv_of_compact (φ n) v1 hK hv1z (hKn n) i x
  have hA : Tendsto (fun n => eLpNorm ((w n - v : WkpU d 2 2 U hU) : (Fin d → ℝ) → ℝ) 2 (μU d U))
      atTop (𝓝 0) := by
    have h := (tendsto_eLpNorm_mollify_sub hU hp1 hpt (WkpU.memLp v)).comp
      (tendsto_add_atTop_nat n₀)
    refine h.congr fun n => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [WkpU.coeFn_sub' (w n) v, testElemTwo_coe (hU := hU) (hmem n)] with x hx1 hx2
    rw [hx1, hx2]
  have hB : ∀ i : Fin d, Tendsto (fun n => eLpNorm
      (WkpU.derivElem (w n - v) i : (Fin d → ℝ) → ℝ) 2 (μU d U)) atTop (𝓝 0) := by
    intro i
    have h := (tendsto_eLpNorm_mollify_sub hU hp1 hpt (WkpU.memLp (WkpU.derivElem v i))).comp
      (tendsto_add_atTop_nat n₀)
    refine h.congr fun n => ?_
    refine eLpNorm_congr_ae ?_
    have hd := WkpU.weakDeriv_sub (w n) v 1 (one_le_succ_pnat 1) (fun _ => i)
    filter_upwards [hd, testElem_coe (hU := hU) 2 (fderiv_single_mem_Cc_inftyU (hmem n) i)]
      with x hx1 hx2
    have hx1' : (WkpU.derivElem (w n - v) i : (Fin d → ℝ) → ℝ) x =
        (WkpU.derivElem (w n) i : (Fin d → ℝ) → ℝ) x - (WkpU.derivElem v i : (Fin d → ℝ) → ℝ) x :=
      hx1
    rw [hx1', derivElem_testElemTwo (hmem n) i, hx2]
    show _ = fderiv ℝ (mollify (φ n) U v.val.val) x (Pi.single i 1) - _
    rw [congrFun (hfun n i) x]
  have hC : ∀ i j : Fin d, Tendsto (fun n => eLpNorm
      (WkpU.weakDeriv (WkpU.derivElem (w n - v) i) 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) 2
        (μU d U)) atTop (𝓝 0) := by
    intro i j
    have h := (tendsto_eLpNorm_mollify_sub hU hp1 hpt
      (WkpU.weakDeriv_memLp (WkpU.derivElem v i) 1 le_rfl (fun _ => j))).comp
      (tendsto_add_atTop_nat n₀)
    refine h.congr fun n => ?_
    refine eLpNorm_congr_ae ?_
    have hsub : WkpU.derivElem (w n - v) i = WkpU.derivElem (w n) i - WkpU.derivElem v i := by
      apply WkpU.ext_ae
      filter_upwards [WkpU.weakDeriv_sub (w n) v 1 (one_le_succ_pnat 1) (fun _ => i),
        WkpU.coeFn_sub' (WkpU.derivElem (w n) i) (WkpU.derivElem v i)] with x hx1 hx2
      exact hx1.trans hx2.symm
    have hψ := fderiv_single_mem_Cc_inftyU (hmem n) i
    have hgz' : ∀ᵐ x ∂(μU d U), x ∉ K → (WkpU.derivElem v i) x = 0 := hgz i
    rw [hsub, derivElem_testElemTwo (hmem n) i]
    filter_upwards [WkpU.weakDeriv_sub (testElem 2 hψ) (WkpU.derivElem v i) 1 le_rfl (fun _ => j),
      weakDeriv_testElem_ae (hU := hU) 2 hψ j] with x hx1 hx2
    rw [hx1, hx2]
    congr 1
    have h3 := fderiv_mollify_eq_mollify_weakDeriv_of_compact (φ n) (WkpU.derivElem v i) hK hgz'
      (hKn n) j x
    rw [← h3, hfun n i]
  have hconv : Tendsto (fun n => ‖w n - v‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => norm_nonneg _)
      (fun n => WkpU.norm_le_eLpNorm_add_sum_two (w n - v)) ?_
    have hA' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hA
    have hB' := tendsto_finsetSum Finset.univ fun i _ =>
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hB i)
    have hC' := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hC i j)
    have := (hA'.add hB').add hC'
    simp only [ENNReal.toReal_zero, Finset.sum_const_zero, add_zero] at this
    exact this
  have hlim : Tendsto w atTop (𝓝 v) := tendsto_iff_norm_sub_tendsto_zero.mpr hconv
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hwbase)

end Sobolev

end Library

namespace Library

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- **Weak limits of bounded `H²₀` sequences converging in `H¹₀`**: if `(xₙ) ⊆ H²₀(U)` is bounded
and `xₙ → u₀` in `H¹₀(U)`, there is `a ∈ H²₀(U)` with `a = u₀` in `H¹₀(U)`, and a subsequence of
`(xₙ)` converges weakly in `H²₀(U)` to `a`.
Reference: `Elliptic.SingularPerturbation.exists_toH10_eq_of_bounded_of_tendsto`
(`PDE/Equations/Elliptic/SingularPerturbationBiharmonicH2.lean`; via
`WeakLimitInjective.exists_clm_eq_of_bounded_of_tendsto`). -/
theorem exists_toH1U0_eq_of_bounded_of_tendsto {x : ℕ → HkU0 d 2 U hU} {M : ℝ}
    (hx : ∀ n, ‖x n‖ ≤ M) {u₀ : H1U0 d U hU}
    (hlim : Tendsto (fun n => Sobolev.HkU0.toH1U0 (x n)) atTop (𝓝 u₀)) :
    ∃ a : HkU0 d 2 U hU, Sobolev.HkU0.toH1U0 a = u₀ ∧ ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ v : HkU0 d 2 U hU, Tendsto (fun k => ⟪x (s k), v⟫_ℝ) atTop (𝓝 ⟪a, v⟫_ℝ) := by
  haveI : TopologicalSpace.SeparableSpace (HkU0 d 2 U hU) := by
    haveI := WkpU.secondCountableTopology (d := d) (k := 2) (U := U) (hU := hU)
    exact TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨T, hT⟩ : ∃ T : HkU0 d 2 U hU →L[ℝ] H1U0 d U hU, ∀ u, T u = Sobolev.HkU0.toH1U0 u :=
    ⟨((Sobolev.WkpU.toLowerCLM (d := d) (U := U) (hU := hU) 1).comp
      (HkU0 d 2 U hU).subtypeL).codRestrict (H1U0 d U hU)
        (fun u => Sobolev.WkpU.toLower_mem_WkpU0 u.property), fun u => rfl⟩
  obtain ⟨s, a, hs, hw⟩ := exists_weak_subseq_of_bounded hx
  refine ⟨a, ?_, s, hs, hw⟩
  rw [← hT]
  refine ext_inner_right ℝ fun g => ?_
  have h1 : Tendsto (fun k => ⟪T (x (s k)), g⟫_ℝ) atTop (𝓝 ⟪T a, g⟫_ℝ) := by
    have h := hw (ContinuousLinearMap.adjoint T g)
    simpa only [ContinuousLinearMap.adjoint_inner_right] using h
  have h2 : Tendsto (fun k => ⟪T (x (s k)), g⟫_ℝ) atTop (𝓝 ⟪u₀, g⟫_ℝ) := by
    have h3 : Tendsto (fun k => T (x (s k))) atTop (𝓝 u₀) := by
      simp only [hT]; exact hlim.comp hs.tendsto_atTop
    exact ((continuous_id.inner continuous_const).tendsto u₀).comp h3
  exact tendsto_nhds_unique h1 h2

end Elliptic

end Library

/-!
`H²(U)` and `H²₀(U)` facts behind the clamped biharmonic problem, in the Library's `W^{k,p}`
vocabulary (L2): the `H²` norm split by order, the Laplacian–Hessian identity on `H²₀(U)`, the
two Poincaré inequalities on `H²₀(U)` and the coercivity `α ‖u‖²_{H²} ≤ ‖Δu‖²_{L²}`.
The three facts on `H²₀(U)` are the steps of the Library's clamped estimate
`Library.Sobolev.exists_norm_le_norm_weakLaplacian` (`‖u‖_{H²} ≤ C ‖Δu‖_{L²}`), lifted to
top-level statements.

Encoding: first partials `WkpU.derivtoLp u 1 (one_le_succ_pnat 1) (fun _ => i)`, second partials
`WkpU.derivtoLp u 2 le_rfl ![i, j]`, the weak Laplacian `Σᵢ WkpU.derivtoLp u 2 le_rfl ![i, i]`.
-/

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

section TestFunctionIBP

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end TestFunctionIBP

end Sobolev

end Library

/-!
Integral forms of the `H²` norm and of the `ε`-interpolation inequality on `H²(U) ∩ H¹₀(U)`, in
the L154 encoding: weak partials of `u ∈ H²(U) = HkU d 2 U hU` as functions
`(WkpU.weakDeriv u 1 _ (fun _ => i) : (Fin d → ℝ) → ℝ)`,
`(WkpU.weakDeriv u 2 le_rfl ![i, j] : (Fin d → ℝ) → ℝ)`, integrals against `μU d U`.

Adapted from `PDE/Regularity/Elliptic/DivergenceForm/H2GardingLaplacianPairing.lean` and
`GlobalH2EstimateFromGarding.lean`.
-/

namespace Library

open MeasureTheory Set Filter Topology

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library

/-! ### Gradient interpolation on `H²(ℝᵈ)` with constant `1`

Adapted from the reference snapshot
`PDE/FunctionSpaces/SobolevSpace/GradientInterpolationH2WholeSpace.lean`. -/

namespace Library

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end Library

namespace Library

open MeasureTheory

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev


section

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev

end

end Library
