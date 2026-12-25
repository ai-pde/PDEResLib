import PDEResLib.KineticTheory.Equations.Boltzmann.PhaseSobolev.WeakDerivatives
import PDEResLib.KineticTheory.Equations.Boltzmann.MacroMicro.MomentWeakForm

/-! # Compact tests and separated velocity moments for the Boltzmann weak equation -/

open Set
open scoped ContDiff SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.WeakSolutions

/-- A smooth phase test with compact support separated from the terminal time. -/
structure PhaseTest (d : ℕ) (T : ℝ) where
  /-- Real spacetime test, extended smoothly across the initial time. -/
  toFun : ℝ × PhaseSpace d d → ℝ
  /-- Smoothness on the full spacetime product. -/
  smooth : ContDiff ℝ ∞ toFun
  /-- Compact spacetime support. -/
  compact : HasCompactSupport toFun
  /-- The test vanishes on a neighborhood of the terminal time and thereafter. -/
  vanishesBeforeEnd : ∃ τ < T, ∀ t ≥ τ, ∀ z, toFun (t, z) = 0

/-- The sum of the time derivative and free spatial transport. -/
def PhaseTest.freeDerivative {d : ℕ} {T : ℝ} (φ : PhaseTest d T)
    (t : ℝ) (z : PhaseSpace d d) : ℝ :=
  fderiv ℝ φ.toFun (t, z) (1, 0) +
    ∑ j : Fin d, z.2 j * fderiv ℝ φ.toFun (t, z) (0, phaseDirection (.inl j))

/-- The transport derivative of a smooth phase test is continuous. -/
theorem PhaseTest.continuous_freeDerivative {d : ℕ} {T : ℝ} (φ : PhaseTest d T) :
    Continuous (fun y : ℝ × PhaseSpace d d => φ.freeDerivative y.1 y.2) := by
  have hD : Continuous (fderiv ℝ φ.toFun) := φ.smooth.continuous_fderiv (by simp)
  unfold PhaseTest.freeDerivative
  exact (hD.clm_apply continuous_const).add (continuous_finsetSum _ fun j _ =>
    (by fun_prop : Continuous fun y : ℝ × PhaseSpace d d => y.2.2 j).mul
      (hD.clm_apply continuous_const))

/-- Free transport differentiation preserves compact support of a phase test. -/
theorem PhaseTest.hasCompactSupport_freeDerivative {d : ℕ} {T : ℝ} (φ : PhaseTest d T) :
    HasCompactSupport (fun y : ℝ × PhaseSpace d d => φ.freeDerivative y.1 y.2) := by
  unfold PhaseTest.freeDerivative
  apply (φ.compact.fderiv_apply (𝕜 := ℝ) (1, 0)).add
  suffices ∀ J : Finset (Fin d), HasCompactSupport (fun y : ℝ × PhaseSpace d d =>
      ∑ j ∈ J, y.2.2 j * fderiv ℝ φ.toFun y (0, phaseDirection (.inl j))) from
    this Finset.univ
  intro J
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change HasCompactSupport (0 : ℝ × PhaseSpace d d → ℝ)
    exact HasCompactSupport.zero
  | insert j J hj ih =>
    simp only [Finset.sum_insert hj]
    exact ((φ.compact.fderiv_apply (𝕜 := ℝ) (0, phaseDirection (.inl j))).mul_left).add ih

/-- The tensor of a compact spacetime test and a compact velocity test. It reuses the
Schwartz tensor so its transport derivatives can be evaluated using the existing product rule. -/
def PhaseTest.moment {d : ℕ} {T : ℝ} (η : 𝓢(ℝ × Vel d, ℝ)) (ψ : 𝓢(Vel d, ℝ))
    (hη : HasCompactSupport η) (hψ : HasCompactSupport ψ)
    (hEnd : ∃ τ < T, ∀ t ≥ τ, ∀ x, η (t, x) = 0) : PhaseTest d T where
  toFun := schwartzMomentTest η ψ
  smooth := (schwartzMomentTest η ψ).smooth'
  compact := by
    let e : ℝ × PhaseSpace d d ≃ₜ (ℝ × Vel d) × Vel d := (Homeomorph.prodAssoc ..).symm
    have hK : IsCompact (e ⁻¹' (tsupport (η : ℝ × Vel d → ℝ) ×ˢ tsupport (ψ : Vel d → ℝ))) :=
      e.isCompact_preimage.mpr (hη.prod hψ)
    apply hK.of_isClosed_subset isClosed_closure
    refine closure_minimal ?_ hK.isClosed
    intro y hy
    rcases y with ⟨t, x, v⟩
    have h : η (t, x) * ψ v ≠ 0 := hy
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩
  vanishesBeforeEnd := by
    obtain ⟨τ, hτ, h⟩ := hEnd
    exact ⟨τ, hτ, fun t ht z => by rw [schwartzMomentTest_apply, h t ht z.1, zero_mul]⟩

/-- Free transport of a separated test differentiates only the spacetime factor. -/
theorem PhaseTest.freeDerivative_moment {d : ℕ} {T : ℝ}
    (η : 𝓢(ℝ × Vel d, ℝ)) (ψ : 𝓢(Vel d, ℝ))
    (hη : HasCompactSupport η) (hψ : HasCompactSupport ψ)
    (hEnd : ∃ τ < T, ∀ t ≥ τ, ∀ x, η (t, x) = 0) (t : ℝ) (x v : Vel d) :
    (PhaseTest.moment η ψ hη hψ hEnd).freeDerivative t (x, v) =
      fderiv ℝ η (t, x) (1, 0) * ψ v +
        ∑ j : Fin d, fderiv ℝ η (t, x) (0, EuclideanSpace.single j 1) * (v j * ψ v) := by
  unfold PhaseTest.freeDerivative
  change fderiv ℝ (schwartzMomentTest η ψ) (t, (x, v)) (1, (0, 0)) +
    ∑ j : Fin d, v j * fderiv ℝ (schwartzMomentTest η ψ) (t, (x, v))
      (0, (EuclideanSpace.single j 1, 0)) = _
  simp only [fderiv_schwartzMomentTest_spacetime]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

end KineticTheory.Boltzmann.WeakSolutions
