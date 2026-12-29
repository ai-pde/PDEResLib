import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.Basic

/-!
# Restriction and change of sign for weak solutions

Weak subsolutions, supersolutions and solutions restrict to smaller open sets, and the change of
sign `u ↦ −u` exchanges subsolutions and supersolutions.

## Main results

* `IsWeakSubsolution.mono`, `IsWeakSupersolution.mono`, `IsWeakSolution.mono`: restriction to an
  open set `Ω' ⊆ Ω`.
* `IsWeakSupersolution.neg`: if `u` is a supersolution for the data `f`, `F`, then `−u` is a
  subsolution for the data `−f`, `−F`.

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

/-- **Change of sign**: if `u` is a supersolution for `f`, `F`, then `−u` is a subsolution for `−f`,
`−F`. -/
theorem IsWeakSupersolution.neg (h : IsWeakSupersolution Ω A b f F u) :
    IsWeakSubsolution Ω A b (-f) (-F) (-u) := by
  refine ⟨h.1.neg, fun φ hφ ↦ ?_⟩
  have h1 : weakForm Ω A b (-u) φ = -weakForm Ω A b u φ := by
    rw [weakForm, weakForm, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [(h.1.hasWeakFDeriv_weakFDeriv le_rfl).neg.weakFDeriv_ae_eq] with x hx
    have hx' : weakFDeriv volume Ω (-u) x = -weakFDeriv volume Ω u x := hx
    simp only [weakGrad, hx', map_neg, neg_apply]
    ring
  have h2 : dataForm Ω (-f) (-F) φ = -dataForm Ω f F φ := by
    rw [dataForm, dataForm, ← integral_neg]
    congr 1
    funext x
    simp only [Pi.neg_apply, map_neg]
    ring
  rw [h1, h2]
  exact neg_le_neg (h.2 φ hφ)

end EllipticRegularity
