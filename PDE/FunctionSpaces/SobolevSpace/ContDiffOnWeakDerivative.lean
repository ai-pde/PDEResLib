import PDE.FunctionSpaces.SobolevSpace.SobolevSpaces
import PDE.Background.FunctionalAnalysis.TestFunctionPairingND
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Functions that are `C¹` on an open set `U` belong to `W^{1,∞}(U)` when bounded

For a measurable `u : ℝᵈ → ℝ` which is `C¹` **on the open set `U` only** (it may be
discontinuous outside `U`), bounded on `U` together with its partial derivatives, the weak
partial derivatives on `U` are the classical ones (`Sobolev.isWeakMultiDerivU_boundedClass`,
via the integration by parts `∫_U u ∂ᵢφ = −∫_U ∂ᵢu φ` for `φ ∈ C_c^∞(U)`), and `u` defines an
element `Sobolev.contDiffOnElem` of `W^{1,∞}(U)` whose weak derivatives are the classical ones
(`Sobolev.weakDeriv_contDiffOnElem_ae`).

The point of this module is that no regularity of `u` across `∂U` is needed; this is the setting
of Evans' example of a `W^{1,∞}` function which is not Lipschitz (the angle on a slit annulus).
-/

open MeasureTheory Set
open scoped ENNReal
open PDE.Background.FunctionalAnalysis.TestFunctionPairingND

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-- The `L¹_loc(U)` class of a measurable function bounded on `U`. -/
noncomputable def boundedClass (_hU : IsOpen U) {u : (Fin d → ℝ) → ℝ} (hm : Measurable u) {M : ℝ}
    (hM : ∀ x ∈ U, |u x| ≤ M) : Lp_locU d 1 U :=
  ⟨AEEqFun.mk u hm.aestronglyMeasurable, fun C hC hCU => by
    haveI : IsFiniteMeasure (volume.restrict C) := ⟨by simpa using hC.measure_lt_top⟩
    refine (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
      (AEEqFun.coeFn_mk u _))).mpr ?_
    refine MemLp.of_bound hm.aestronglyMeasurable M ?_
    rw [ae_restrict_iff' hC.measurableSet]
    exact ae_of_all _ fun x hx => by rw [Real.norm_eq_abs]; exact hM x (hCU hx)⟩

theorem boundedClass_coe (hU : IsOpen U) {u : (Fin d → ℝ) → ℝ} (hm : Measurable u) {M : ℝ}
    (hM : ∀ x ∈ U, |u x| ≤ M) :
    ((boundedClass hU hm hM : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] u :=
  AEEqFun.coeFn_mk u _

theorem boundedClass_memLp_top (hU : IsOpen U) {u : (Fin d → ℝ) → ℝ} (hm : Measurable u) {M : ℝ}
    (hM : ∀ x ∈ U, |u x| ≤ M) :
    MemLp ((boundedClass hU hm hM : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) ⊤ (μU d U) := by
  refine (memLp_congr_ae (boundedClass_coe hU hm hM)).mpr ?_
  refine memLp_top_of_bound hm.aestronglyMeasurable M ?_
  unfold μU
  rw [ae_restrict_iff' hU.measurableSet]
  exact ae_of_all _ fun x hx => by rw [Real.norm_eq_abs]; exact hM x hx

/-- **Integration by parts on `U`** for `u ∈ C¹(U)` against `φ ∈ C_c^∞(U)`:
`∫_U u ∂ᵢφ = −∫_U ∂ᵢu φ`. -/
theorem integral_mul_fderiv_eq_neg_of_contDiffOn (hU : IsOpen U) {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u U) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) (v : Fin d → ℝ) :
    ∫ x in U, u x * fderiv ℝ φ x v = -∫ x in U, fderiv ℝ u x v * φ x := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.2.2.of_le (WithTop.coe_le_coe.mpr le_top)
  have h1 : ∫ x in U, u x * fderiv ℝ φ x v = ∫ x, u x * fderiv ℝ φ x v := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have : x ∉ tsupport φ := fun h => hx (hφ.2.1 h)
    rw [fderiv_of_notMem_tsupport ℝ this, ContinuousLinearMap.zero_apply, mul_zero]
  have h2 : ∫ x in U, fderiv ℝ u x v * φ x = ∫ x, fderiv ℝ u x v * φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have : x ∉ tsupport φ := fun h => hx (hφ.2.1 h)
    rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
  rw [h1, h2]
  exact integral_mul_dirDeriv_eq_neg hU hu hφ1 hφ.1 hφ.2.1 v

/-- **The weak derivative of a bounded `C¹(U)` function is classical.** -/
theorem isWeakMultiDerivU_boundedClass (hU : IsOpen U) {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u U) (hm : Measurable u) {M : ℝ} (hM : ∀ x ∈ U, |u x| ≤ M)
    (i : Fin d) {M' : ℝ} (hM' : ∀ x ∈ U, |fderiv ℝ u x (Pi.single i 1)| ≤ M') :
    IsWeakMultiDerivU U (fun _ : Fin 1 => i) (boundedClass hU hm hM)
      (boundedClass hU (measurable_fderiv_apply_const ℝ u (Pi.single i 1)) hM') := by
  rw [isWeakMultiDerivU_fin_one_iff]
  intro φ hφ
  have e1 : ∫ x in U, ((boundedClass hU hm hM : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x *
      fderiv ℝ φ x (Pi.single i 1) = ∫ x in U, u x * fderiv ℝ φ x (Pi.single i 1) := by
    refine integral_congr_ae ?_
    filter_upwards [boundedClass_coe hU hm hM] with x hx
    rw [hx]
  have e2 : ∫ x in U, ((boundedClass hU (measurable_fderiv_apply_const ℝ u (Pi.single i 1)) hM' :
      Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x * φ x
      = ∫ x in U, fderiv ℝ u x (Pi.single i 1) * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [boundedClass_coe hU (measurable_fderiv_apply_const ℝ u (Pi.single i 1)) hM']
      with x hx
    rw [hx]
  rw [e1, e2]
  exact integral_mul_fderiv_eq_neg_of_contDiffOn hU hu hφ _

/-- A measurable function, `C¹` on `U`, bounded on `U` with bounded partial derivatives, as an
element of `W^{1,∞}(U)`. -/
noncomputable def contDiffOnElem (hU : IsOpen U) {u : (Fin d → ℝ) → ℝ} (hu : ContDiffOn ℝ 1 u U)
    (hm : Measurable u) {M : ℝ} (hM : ∀ x ∈ U, |u x| ≤ M) {M' : ℝ}
    (hM' : ∀ x ∈ U, ∀ i, |fderiv ℝ u x (Pi.single i 1)| ≤ M') : WkpU d 1 ⊤ U hU :=
  ⟨boundedClass hU hm hM, by
    refine ⟨boundedClass_memLp_top hU hm hM, ?_⟩
    intro n hn s
    have h1 : n = 1 := PNat.eq (le_antisymm hn n.pos)
    subst h1
    have hs : s = fun _ => s 0 := by
      funext j
      have : j = 0 := Fin.ext (by omega)
      rw [this]
    rw [hs]
    have hIs := isWeakMultiDerivU_boundedClass hU hu hm hM (s 0) (fun x hx => hM' x hx (s 0))
    refine ⟨⟨_, hIs⟩, ?_⟩
    have huniq := WeakmultiderivU_unique hU (fun _ : Fin 1 => s 0) (boundedClass hU hm hM)
      ⟨_, hIs⟩ _ hIs
    exact (memLp_congr_ae huniq).mpr (boundedClass_memLp_top hU _ _)⟩

theorem contDiffOnElem_coe (hU : IsOpen U) {u : (Fin d → ℝ) → ℝ} (hu : ContDiffOn ℝ 1 u U)
    (hm : Measurable u) {M : ℝ} (hM : ∀ x ∈ U, |u x| ≤ M) {M' : ℝ}
    (hM' : ∀ x ∈ U, ∀ i, |fderiv ℝ u x (Pi.single i 1)| ≤ M') :
    ((contDiffOnElem hU hu hm hM hM' : WkpU d 1 ⊤ U hU) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] u :=
  boundedClass_coe hU hm hM

/-- The weak partial derivatives of `contDiffOnElem` are the classical ones. -/
theorem weakDeriv_contDiffOnElem_ae (hU : IsOpen U) {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u U) (hm : Measurable u) {M : ℝ} (hM : ∀ x ∈ U, |u x| ≤ M) {M' : ℝ}
    (hM' : ∀ x ∈ U, ∀ i, |fderiv ℝ u x (Pi.single i 1)| ≤ M') (i : Fin d) :
    (WkpU.weakDeriv (contDiffOnElem hU hu hm hM hM') 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => fderiv ℝ u x (Pi.single i 1) := by
  have hIs := isWeakMultiDerivU_boundedClass hU hu hm hM i (fun x hx => hM' x hx i)
  have huniq := WeakmultiderivU_unique hU (fun _ : Fin 1 => i)
    (contDiffOnElem hU hu hm hM hM').val
    (WkpU.hasWeakDeriv (contDiffOnElem hU hu hm hM hM') 1 le_rfl (fun _ => i)) _ hIs
  exact huniq.trans (boundedClass_coe hU _ _)

end Sobolev
