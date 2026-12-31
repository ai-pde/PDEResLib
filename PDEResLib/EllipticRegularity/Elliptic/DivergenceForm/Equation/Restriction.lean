import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.Basic

/-!
# Restriction and change of sign for weak solutions

Weak subsolutions, supersolutions and solutions restrict to smaller open sets, and the change of
sign `u ↦ −u` exchanges subsolutions and supersolutions.

## Main results

* `IsWeakSubsolution.mono`, `IsWeakSupersolution.mono`, `IsWeakSolution.mono`: restriction to an
  open set `Ω' ⊆ Ω`.
* `IsWeakSupersolution.neg`: if `u` is a supersolution for the data `f`, `F`, then `−u` is a
  subsolution for the data `−f`, `−F`; `IsWeakSubsolution.neg` is the converse.
* `IsWeakSolution.congr_ae`: independence of the values on a null set.
* `IsWeakSubsolution.sub_const`, `IsWeakSupersolution.sub_const`, `IsWeakSolution.sub_const`:
  constants can be subtracted on a set of finite measure.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 8.
-/

open MeasureTheory TopologicalSpace Set
open scoped Distributions ENNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω Ω' : Opens E} {A : E → E →L[ℝ] E} {b : E → E} {f : E → ℝ}
  {F : E → E} {u : E → ℝ} {lam Lam : ℝ}

/-- Elliptic coefficients restrict to smaller open sets. -/
theorem IsEllipticCoeff.mono (hA : IsEllipticCoeff Ω lam Lam A) (hΩ : Ω' ≤ Ω) :
    IsEllipticCoeff Ω' lam Lam A where
  lam_pos := hA.lam_pos
  aestronglyMeasurable := hA.aestronglyMeasurable.mono_measure (Measure.restrict_mono hΩ le_rfl)
  lower := ae_restrict_of_ae_restrict_of_subset hΩ hA.lower
  upper := ae_restrict_of_ae_restrict_of_subset hΩ hA.upper

/-- The weak differentials on `Ω` and on a smaller open set `Ω'` agree a.e. on `Ω'`. -/
theorem weakFDeriv_ae_eq_of_le (hu : MemWkp volume Ω 2 1 u) (hΩ : Ω' ≤ Ω) :
    weakFDeriv volume Ω' u =ᵐ[volume.restrict (Ω' : Set E)] weakFDeriv volume Ω u :=
  ((hu.hasWeakFDeriv_weakFDeriv le_rfl).mono hΩ).weakFDeriv_ae_eq

/-- An integral over `Ω` of an expression vanishing where `φ` and `Dφ` do is an integral over any
smaller set containing the support of `φ`. -/
private theorem setIntegral_eq_of_tsupport_subset {φ : E → ℝ} {G : E → ℝ} (hΩ : Ω' ≤ Ω)
    (hφ : tsupport φ ⊆ Ω') (hG : ∀ x, φ x = 0 → fderiv ℝ φ x = 0 → G x = 0) :
    ∫ x in Ω', G x = ∫ x in Ω, G x := by
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hΩ
    fun x hx ↦ ?_).symm
  have hxφ : x ∉ tsupport φ := fun h ↦ hx.2 (hφ h)
  exact hG x (image_eq_zero_of_notMem_tsupport hxφ)
    (Function.notMem_support.1 fun h ↦ hxφ (support_fderiv_subset ℝ h))

/-- The left side of the weak formulation does not change when `Ω` shrinks around the support of
the test function. -/
theorem weakForm_eq_of_tsupport_subset (hu : MemWkp volume Ω 2 1 u) (hΩ : Ω' ≤ Ω) {φ : E → ℝ}
    (hφ : tsupport φ ⊆ Ω') : weakForm Ω' A b u φ = weakForm Ω A b u φ := by
  refine Eq.trans ?_ (setIntegral_eq_of_tsupport_subset hΩ hφ fun x h h' ↦ by simp [h, h'])
  refine integral_congr_ae ?_
  filter_upwards [weakFDeriv_ae_eq_of_le hu hΩ] with x hx
  simp only [weakGrad, hx]

/-- The right side of the weak formulation does not change when `Ω` shrinks around the support of
the test function. -/
theorem dataForm_eq_of_tsupport_subset (hΩ : Ω' ≤ Ω) {φ : E → ℝ} (hφ : tsupport φ ⊆ Ω') :
    dataForm Ω' f F φ = dataForm Ω f F φ :=
  setIntegral_eq_of_tsupport_subset hΩ hφ fun x h h' ↦ by simp [h, h']

/-- A test function on `Ω'`, seen as a test function on a larger open set. -/
private def enlarge (hΩ : Ω' ≤ Ω) (φ : 𝓓(Ω', ℝ)) : 𝓓(Ω, ℝ) :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩

/-- Weak subsolutions restrict to smaller open sets. -/
theorem IsWeakSubsolution.mono (h : IsWeakSubsolution Ω A b f F u) (hΩ : Ω' ≤ Ω) :
    IsWeakSubsolution Ω' A b f F u := by
  refine ⟨h.1.mono_set hΩ, fun φ hφ ↦ ?_⟩
  rw [weakForm_eq_of_tsupport_subset h.1 hΩ φ.tsupport_subset,
    dataForm_eq_of_tsupport_subset hΩ φ.tsupport_subset]
  exact h.2 (enlarge hΩ φ) hφ

/-- Weak supersolutions restrict to smaller open sets. -/
theorem IsWeakSupersolution.mono (h : IsWeakSupersolution Ω A b f F u) (hΩ : Ω' ≤ Ω) :
    IsWeakSupersolution Ω' A b f F u := by
  refine ⟨h.1.mono_set hΩ, fun φ hφ ↦ ?_⟩
  rw [weakForm_eq_of_tsupport_subset h.1 hΩ φ.tsupport_subset,
    dataForm_eq_of_tsupport_subset hΩ φ.tsupport_subset]
  exact h.2 (enlarge hΩ φ) hφ

/-- Weak solutions restrict to smaller open sets. -/
theorem IsWeakSolution.mono (h : IsWeakSolution Ω A b f F u) (hΩ : Ω' ≤ Ω) :
    IsWeakSolution Ω' A b f F u := by
  refine ⟨h.1.mono_set hΩ, fun φ ↦ ?_⟩
  rw [weakForm_eq_of_tsupport_subset h.1 hΩ φ.tsupport_subset,
    dataForm_eq_of_tsupport_subset hΩ φ.tsupport_subset]
  exact h.2 (enlarge hΩ φ)

/-- Being a weak solution does not depend on the values on a null set. -/
theorem IsWeakSolution.congr_ae {v : E → ℝ} (h : IsWeakSolution Ω A b f F u)
    (huv : u =ᵐ[volume.restrict (Ω : Set E)] v) : IsWeakSolution Ω A b f F v := by
  refine ⟨h.1.congr_ae huv, fun φ ↦ Eq.trans (integral_congr_ae ?_) (h.2 φ)⟩
  filter_upwards [weakFDeriv_congr_ae (μ := volume) (Ω := Ω) huv] with x hx
  simp only [weakGrad, hx]

/-- The left side of the weak formulation is odd in `u`. -/
private theorem weakForm_neg (hu : MemWkp volume Ω 2 1 u) (φ : E → ℝ) :
    weakForm Ω A b (-u) φ = -weakForm Ω A b u φ := by
  rw [weakForm, weakForm, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [(hu.hasWeakFDeriv_weakFDeriv le_rfl).neg.weakFDeriv_ae_eq] with x hx
  have hx' : weakFDeriv volume Ω (-u) x = -weakFDeriv volume Ω u x := hx
  simp only [weakGrad, hx', map_neg, neg_apply]
  ring

/-- The right side of the weak formulation is odd in the data. -/
private theorem dataForm_neg (φ : E → ℝ) : dataForm Ω (-f) (-F) φ = -dataForm Ω f F φ := by
  rw [dataForm, dataForm, ← integral_neg]
  congr 1
  funext x
  simp only [Pi.neg_apply, map_neg]
  ring

/-- **Change of sign**: if `u` is a supersolution for `f`, `F`, then `−u` is a subsolution for `−f`,
`−F`. -/
theorem IsWeakSupersolution.neg (h : IsWeakSupersolution Ω A b f F u) :
    IsWeakSubsolution Ω A b (-f) (-F) (-u) := by
  refine ⟨h.1.neg, fun φ hφ ↦ ?_⟩
  rw [weakForm_neg h.1, dataForm_neg]
  exact neg_le_neg (h.2 φ hφ)

/-- **Change of sign**: if `u` is a subsolution for `f`, `F`, then `−u` is a supersolution for `−f`,
`−F`. -/
theorem IsWeakSubsolution.neg (h : IsWeakSubsolution Ω A b f F u) :
    IsWeakSupersolution Ω A b (-f) (-F) (-u) := by
  refine ⟨h.1.neg, fun φ hφ ↦ ?_⟩
  rw [weakForm_neg h.1, dataForm_neg]
  exact neg_le_neg (h.2 φ hφ)

/-- **Change of sign** for weak solutions. -/
theorem IsWeakSolution.neg (h : IsWeakSolution Ω A b f F u) :
    IsWeakSolution Ω A b (-f) (-F) (-u) :=
  ⟨h.1.neg, fun φ ↦ by rw [weakForm_neg h.1, dataForm_neg, h.2 φ]⟩

/-- Subtracting a constant does not change the left side of the weak formulation. -/
private theorem weakForm_sub_const (hΩ : volume (Ω : Set E) ≠ ⊤) (hu : MemWkp volume Ω 2 1 u)
    (c : ℝ) (φ : E → ℝ) :
    MemWkp volume Ω 2 1 (fun x ↦ u x - c) ∧
      weakForm Ω A b (fun x ↦ u x - c) φ = weakForm Ω A b u φ := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hΩ
  have h0 : MemLp (0 : E → E →L[ℝ] ℝ) 2 (volume.restrict (Ω : Set E)) :=
    memLp_const (0 : E →L[ℝ] ℝ)
  have hc : MemWkp volume Ω 2 1 (fun _ : E ↦ c) :=
    memWkp_one_iff.2 ⟨memLp_const c, 0, hasWeakFDeriv_const c, h0⟩
  refine ⟨hu.sub hc, integral_congr_ae ?_⟩
  filter_upwards [((hu.hasWeakFDeriv_weakFDeriv le_rfl).sub
    (hasWeakFDeriv_const c)).weakFDeriv_ae_eq] with x hx
  have hx' : weakFDeriv volume Ω (fun x ↦ u x - c) x = weakFDeriv volume Ω u x := by
    refine Eq.trans hx ?_
    simp
  simp only [weakGrad, hx']

/-- A constant can be subtracted from a weak subsolution. -/
theorem IsWeakSubsolution.sub_const (h : IsWeakSubsolution Ω A b f F u)
    (hΩ : volume (Ω : Set E) ≠ ⊤) (c : ℝ) : IsWeakSubsolution Ω A b f F (fun x ↦ u x - c) :=
  ⟨(weakForm_sub_const (A := A) (b := b) hΩ h.1 c 0).1, fun φ hφ ↦
    (weakForm_sub_const hΩ h.1 c φ).2.trans_le (h.2 φ hφ)⟩

/-- A constant can be subtracted from a weak supersolution. -/
theorem IsWeakSupersolution.sub_const (h : IsWeakSupersolution Ω A b f F u)
    (hΩ : volume (Ω : Set E) ≠ ⊤) (c : ℝ) : IsWeakSupersolution Ω A b f F (fun x ↦ u x - c) :=
  ⟨(weakForm_sub_const (A := A) (b := b) hΩ h.1 c 0).1, fun φ hφ ↦
    (h.2 φ hφ).trans_eq (weakForm_sub_const hΩ h.1 c φ).2.symm⟩

/-- A constant can be subtracted from a weak solution. -/
theorem IsWeakSolution.sub_const (h : IsWeakSolution Ω A b f F u)
    (hΩ : volume (Ω : Set E) ≠ ⊤) (c : ℝ) : IsWeakSolution Ω A b f F (fun x ↦ u x - c) :=
  ⟨(weakForm_sub_const (A := A) (b := b) hΩ h.1 c 0).1, fun φ ↦
    (weakForm_sub_const hΩ h.1 c φ).2.trans (h.2 φ)⟩

end EllipticRegularity
