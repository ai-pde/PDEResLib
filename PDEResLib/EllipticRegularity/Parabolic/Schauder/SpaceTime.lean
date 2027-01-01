import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Derivatives in time and in space

For a function `u` on the space-time `ℝ × E`, the derivative `∂ₜu` in time and the differential `Du`
in the space variables. The class of functions with continuous `u`, `Du`, `D²u` and `∂ₜu` is the
natural class of classical solutions of parabolic equations of the second order.

## Main definitions

* `timeDeriv u`, `spaceFDeriv u`: the derivatives.
* `IsC21On u U`: the class `C^{2,1}` on a set `U`, two derivatives in space and one in time.

## Main results

* `timeDeriv_eq_fderiv`, `spaceFDeriv_eq_fderiv`, `spaceFDeriv_spaceFDeriv_apply`: the derivatives
  of functions which are differentiable in both variables together.
* `IsC21On.add_smul`: linear combinations and their derivatives.
* `ContDiffOn.isC21On`: functions of class `C²` in space-time are of class `C^{2,1}`.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {u v : ℝ × E → F} {U V : Set (ℝ × E)} {z : ℝ × E}

/-- The derivative `∂ₜu` in time. -/
def timeDeriv (u : ℝ × E → F) (z : ℝ × E) : F := deriv (fun s ↦ u (s, z.2)) z.1

/-- The differential `Du` in the space variables. -/
def spaceFDeriv (u : ℝ × E → F) (z : ℝ × E) : E →L[ℝ] F := fderiv ℝ (fun y ↦ u (z.1, y)) z.2

/-- The class **`C^{2,1}`** on a set `U` of the space-time: `u`, `Du`, `D²u` and `∂ₜu` exist and are
continuous on `U`. -/
structure IsC21On (u : ℝ × E → F) (U : Set (ℝ × E)) : Prop where
  /-- The function is differentiable in time. -/
  differentiableAt_time : ∀ z ∈ U, DifferentiableAt ℝ (fun s ↦ u (s, z.2)) z.1
  /-- The function is differentiable in space. -/
  differentiableAt_space : ∀ z ∈ U, DifferentiableAt ℝ (fun y ↦ u (z.1, y)) z.2
  /-- The spatial differential is differentiable in space. -/
  differentiableAt_spaceFDeriv : ∀ z ∈ U, DifferentiableAt ℝ (fun y ↦ spaceFDeriv u (z.1, y)) z.2
  /-- The function is continuous. -/
  continuousOn : ContinuousOn u U
  /-- The time derivative is continuous. -/
  continuousOn_timeDeriv : ContinuousOn (timeDeriv u) U
  /-- The spatial differential is continuous. -/
  continuousOn_spaceFDeriv : ContinuousOn (spaceFDeriv u) U
  /-- The second spatial differential is continuous. -/
  continuousOn_spaceFDeriv_two : ContinuousOn (spaceFDeriv (spaceFDeriv u)) U

/-- Restriction to a smaller set. -/
theorem IsC21On.mono (h : IsC21On u U) (hVU : V ⊆ U) : IsC21On u V :=
  ⟨fun z hz ↦ h.1 z (hVU hz), fun z hz ↦ h.2 z (hVU hz), fun z hz ↦ h.3 z (hVU hz), h.4.mono hVU,
    h.5.mono hVU, h.6.mono hVU, h.7.mono hVU⟩

/-- The time derivative in terms of the differential in space-time. -/
theorem timeDeriv_eq_fderiv (h : DifferentiableAt ℝ u z) : timeDeriv u z = fderiv ℝ u z (1, 0) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s, z.2)) (1, 0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  exact (h.hasFDerivAt.comp_hasDerivAt z.1 h1).deriv

/-- The spatial differential in terms of the differential in space-time. -/
theorem spaceFDeriv_eq_fderiv (h : DifferentiableAt ℝ u z) :
    spaceFDeriv u z = (fderiv ℝ u z).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have h1 : HasFDerivAt (fun y : E ↦ (z.1, y)) (ContinuousLinearMap.inr ℝ ℝ E) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  exact (h.hasFDerivAt.comp z.2 h1).fderiv

/-- The second spatial differential in terms of the second differential in space-time. -/
theorem spaceFDeriv_spaceFDeriv_apply (h : ContDiffAt ℝ 2 u z) (a b : E) :
    spaceFDeriv (spaceFDeriv u) z a b = fderiv ℝ (fderiv ℝ u) z (0, a) (0, b) := by
  have h1 : spaceFDeriv u =ᶠ[𝓝 z] fun w ↦ (fderiv ℝ u w).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    filter_upwards [h.eventually (by simp)] with w hw
    exact spaceFDeriv_eq_fderiv (hw.differentiableAt two_ne_zero)
  have h2 : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h3 : HasFDerivAt (spaceFDeriv u)
      ((ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip (ContinuousLinearMap.inr ℝ ℝ E) ∘L
        fderiv ℝ (fderiv ℝ u) z) z :=
    (((ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip
      (ContinuousLinearMap.inr ℝ ℝ E)).hasFDerivAt.comp z h2.hasFDerivAt).congr_of_eventuallyEq h1
  rw [spaceFDeriv_eq_fderiv h3.differentiableAt, h3.fderiv]
  rfl

/-- The second spatial differential as an iterated directional derivative in space-time. -/
theorem spaceFDeriv_spaceFDeriv_eq_fderiv (h : ContDiffAt ℝ 2 u z) (a b : E) :
    spaceFDeriv (spaceFDeriv u) z a b = fderiv ℝ (fun w ↦ fderiv ℝ u w (0, b)) z (0, a) := by
  rw [spaceFDeriv_spaceFDeriv_apply h, fderiv_clm_apply ((h.fderiv_right (m := 1)
    (by norm_num)).differentiableAt one_ne_zero) (differentiableAt_const _)]
  simp

/-- The second spatial differential of a function of class `C²` in space-time is symmetric. -/
theorem spaceFDeriv_spaceFDeriv_symm (h : ContDiffAt ℝ 2 u z) (a b : E) :
    spaceFDeriv (spaceFDeriv u) z a b = spaceFDeriv (spaceFDeriv u) z b a := by
  rw [spaceFDeriv_spaceFDeriv_apply h, spaceFDeriv_spaceFDeriv_apply h]
  exact (h.isSymmSndFDerivAt (by simp)) _ _

/-- The spatial differential of a function of class `C^{n+1}` in space-time is of class `C^n`. -/
theorem contDiffAt_spaceFDeriv {m n : WithTop ℕ∞} (h : ContDiffAt ℝ n u z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (spaceFDeriv u) z := by
  have h0 : 1 ≤ n := le_add_self.trans hmn
  have h1 : spaceFDeriv u =ᶠ[𝓝 z] fun w ↦ (fderiv ℝ u w).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    filter_upwards [(h.of_le h0).eventually (by simp)] with w hw
    exact spaceFDeriv_eq_fderiv (hw.differentiableAt one_ne_zero)
  exact ((h.fderiv_right hmn).clm_comp contDiffAt_const).congr_of_eventuallyEq h1

/-- The time derivative of a function of class `C^{n+1}` in space-time is of class `C^n`. -/
theorem contDiffAt_timeDeriv {m n : WithTop ℕ∞} (h : ContDiffAt ℝ n u z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (timeDeriv u) z := by
  have h0 : 1 ≤ n := le_add_self.trans hmn
  have h1 : timeDeriv u =ᶠ[𝓝 z] fun w ↦ fderiv ℝ u w (1, 0) := by
    filter_upwards [(h.of_le h0).eventually (by simp)] with w hw
    exact timeDeriv_eq_fderiv (hw.differentiableAt one_ne_zero)
  exact ((h.fderiv_right hmn).clm_apply contDiffAt_const).congr_of_eventuallyEq h1

/-- The slices in space of a function of class `C^n` in space-time are of class `C^n`. -/
theorem contDiffAt_slice {n : WithTop ℕ∞} (h : ContDiffAt ℝ n u z) :
    ContDiffAt ℝ n (fun y ↦ u (z.1, y)) z.2 :=
  ContDiffAt.comp z.2 (g := u) (f := fun y ↦ (z.1, y)) h (contDiffAt_const.prodMk contDiffAt_id)

/-- The slices in time of a function of class `C^n` in space-time are of class `C^n`. -/
theorem contDiffAt_slice_time {n : WithTop ℕ∞} (h : ContDiffAt ℝ n u z) :
    ContDiffAt ℝ n (fun s ↦ u (s, z.2)) z.1 :=
  ContDiffAt.comp z.1 (g := u) (f := fun s ↦ (s, z.2)) h (contDiffAt_id.prodMk contDiffAt_const)

/-- **Functions of class `C²` in space-time are of class `C^{2,1}`.** -/
theorem _root_.ContDiffOn.isC21On (hU : IsOpen U) (h : ContDiffOn ℝ 2 u U) : IsC21On u U := by
  have h2 : ∀ z ∈ U, ContDiffAt ℝ 2 u z := fun z hz ↦ h.contDiffAt (hU.mem_nhds hz)
  have h3 : ∀ z ∈ U, ContDiffAt ℝ 1 (spaceFDeriv u) z := fun z hz ↦
    contDiffAt_spaceFDeriv (h2 z hz) (by norm_num)
  exact ⟨fun z hz ↦ (contDiffAt_slice_time (h2 z hz)).differentiableAt two_ne_zero,
    fun z hz ↦ (contDiffAt_slice (h2 z hz)).differentiableAt two_ne_zero,
    fun z hz ↦ (contDiffAt_slice (h3 z hz)).differentiableAt one_ne_zero, h.continuousOn,
    fun z hz ↦ (contDiffAt_timeDeriv (m := 0) (h2 z hz)
      (by norm_num)).continuousAt.continuousWithinAt,
    fun z hz ↦ (h3 z hz).continuousAt.continuousWithinAt,
    fun z hz ↦ (contDiffAt_spaceFDeriv (m := 0) (h3 z hz)
      (by norm_num)).continuousAt.continuousWithinAt⟩

/-- **Linear combinations of functions of class `C^{2,1}`**, with the formulas for the
derivatives. -/
theorem IsC21On.add_smul (hU : IsOpen U) (hu : IsC21On u U) (hv : IsC21On v U) (k : ℝ) :
    IsC21On (fun z ↦ u z + k • v z) U ∧
      EqOn (timeDeriv fun z ↦ u z + k • v z) (fun z ↦ timeDeriv u z + k • timeDeriv v z) U ∧
      EqOn (spaceFDeriv fun z ↦ u z + k • v z) (fun z ↦ spaceFDeriv u z + k • spaceFDeriv v z) U ∧
      EqOn (spaceFDeriv (spaceFDeriv fun z ↦ u z + k • v z))
        (fun z ↦ spaceFDeriv (spaceFDeriv u) z + k • spaceFDeriv (spaceFDeriv v) z) U := by
  have ht : ∀ z ∈ U, HasDerivAt (fun s ↦ u (s, z.2) + k • v (s, z.2))
      (timeDeriv u z + k • timeDeriv v z) z.1 := fun z hz ↦
    (hu.differentiableAt_time z hz).hasDerivAt.add
      ((hv.differentiableAt_time z hz).hasDerivAt.const_smul k)
  have hx : ∀ z ∈ U, HasFDerivAt (fun y ↦ u (z.1, y) + k • v (z.1, y))
      (spaceFDeriv u z + k • spaceFDeriv v z) z.2 := fun z hz ↦
    (hu.differentiableAt_space z hz).hasFDerivAt.add
      ((hv.differentiableAt_space z hz).hasFDerivAt.const_smul k)
  have e1 : EqOn (spaceFDeriv fun z ↦ u z + k • v z)
      (fun z ↦ spaceFDeriv u z + k • spaceFDeriv v z) U := fun z hz ↦ (hx z hz).fderiv
  have hxx : ∀ z ∈ U, HasFDerivAt (fun y ↦ spaceFDeriv (fun z ↦ u z + k • v z) (z.1, y))
      (spaceFDeriv (spaceFDeriv u) z + k • spaceFDeriv (spaceFDeriv v) z) z.2 := fun z hz ↦ by
    have h1 : ∀ᶠ y in 𝓝 z.2, (z.1, y) ∈ U :=
      (hU.preimage (by fun_prop : Continuous fun y : E ↦ (z.1, y))).mem_nhds hz
    exact ((hu.differentiableAt_spaceFDeriv z hz).hasFDerivAt.add
      ((hv.differentiableAt_spaceFDeriv z hz).hasFDerivAt.const_smul k)).congr_of_eventuallyEq
        (h1.mono fun y hy ↦ e1 hy)
  have e2 : EqOn (timeDeriv fun z ↦ u z + k • v z) (fun z ↦ timeDeriv u z + k • timeDeriv v z) U :=
    fun z hz ↦ (ht z hz).deriv
  have e3 : EqOn (spaceFDeriv (spaceFDeriv fun z ↦ u z + k • v z))
      (fun z ↦ spaceFDeriv (spaceFDeriv u) z + k • spaceFDeriv (spaceFDeriv v) z) U := fun z hz ↦
    (hxx z hz).fderiv
  exact ⟨⟨fun z hz ↦ (ht z hz).differentiableAt, fun z hz ↦ (hx z hz).differentiableAt,
    fun z hz ↦ (hxx z hz).differentiableAt, hu.continuousOn.add (hv.continuousOn.const_smul k),
    (hu.continuousOn_timeDeriv.add (hv.continuousOn_timeDeriv.const_smul k)).congr e2,
    (hu.continuousOn_spaceFDeriv.add (hv.continuousOn_spaceFDeriv.const_smul k)).congr e1,
    (hu.continuousOn_spaceFDeriv_two.add (hv.continuousOn_spaceFDeriv_two.const_smul k)).congr e3⟩,
    e2, e1, e3⟩

end EllipticRegularity.Parabolic
