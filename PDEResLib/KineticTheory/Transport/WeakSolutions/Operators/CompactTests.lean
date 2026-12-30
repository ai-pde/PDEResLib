import PDEResLib.KineticTheory.Foundations.Basic.Basic
import PDEResLib.Toolkit.PDE.WeakSolutions.SpatialPrinciple

/-!
# Compact phase tests and the separated weak transport equation

The compactly supported smooth functions on phase space `ℝᵈₓ × ℝᵈᵥ` form the test space of the
kinetic weak formulations. This file collects their structure: the embedding into phase `L²`
(dense), multiplication by smooth weights, and free transport `v·∇ₓ`. It then states the weak
form of `∂ₜf + v·∇ₓf = source` on `(0, T)` tested by separated tests `η(t) φ(x, v)`, with `η`
smooth, compactly supported and vanishing before `T`.

## Main definitions and results

* `phaseTestFunctions d`: the compactly supported smooth phase functions, a submodule.
* `phaseTestL2`, `inner_phaseTestL2`, `denseRange_phaseTestL2`.
* `phaseTestMul`, `phaseTestTransport`, `transportDeriv_mul`.
* `HasWeakTransportEquation`: the separated weak transport equation, for function-valued curves.

## Implementation notes

`HasWeakTransportEquation` is stated for functions, not `L²` elements, so that it applies to
unknowns that are only locally integrable (for instance bounded in position) before a weight is
applied. The source is tested pointwise in time.
-/

open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KineticTheory

variable {d : ℕ}

variable (d) in
/-- The compactly supported smooth phase functions, as a submodule of all phase functions. -/
def phaseTestFunctions : Submodule ℝ (Vel d × Vel d → ℝ) where
  carrier := {ψ | IsTestFunction ψ}
  add_mem' h₁ h₂ := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, h.2.smul_left (f := fun _ ↦ c)⟩

/-- Membership in the space of phase-space test functions. -/
theorem mem_phaseTestFunctions {ψ : Vel d × Vel d → ℝ} :
    ψ ∈ phaseTestFunctions d ↔ IsTestFunction ψ :=
  Iff.rfl

local notation "L²" => Lp ℝ 2 (volume : Measure (Vel d × Vel d))

/-- A test function is in every `Lᵖ`. -/
theorem memLp_phaseTest (φ : phaseTestFunctions d) (p : ENNReal) : MemLp φ.val p volume :=
  φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2

/-- The embedding of the tests into phase `L²`. -/
def phaseTestL2 : phaseTestFunctions d →ₗ[ℝ] L² where
  toFun φ := (memLp_phaseTest φ 2).toLp φ.val
  map_add' φ ψ := by
    simp only [Submodule.coe_add]
    exact MemLp.toLp_add _ _
  map_smul' c φ := by
    simp only [Submodule.coe_smul, RingHom.id_apply]
    exact MemLp.toLp_const_smul _ _

/-- A test function in `L²` is represented by itself. -/
theorem coeFn_phaseTestL2 (φ : phaseTestFunctions d) :
    (phaseTestL2 φ : Vel d × Vel d → ℝ) =ᵐ[volume] φ.val :=
  (memLp_phaseTest φ 2).coeFn_toLp

/-- Pairing with a test is integration against it. -/
theorem inner_phaseTestL2 (f : L²) (φ : phaseTestFunctions d) :
    ⟪f, phaseTestL2 φ⟫ = ∫ z, f z * φ.val z := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_phaseTestL2 φ] with z hz
  rw [Real.inner_apply, hz, mul_comm]

/-- `z ↦ f(z) φ(z)` is integrable for `f ∈ L²` and a test `φ`. -/
theorem integrable_mul_phaseTest (f : L²) (φ : phaseTestFunctions d) :
    Integrable (fun z ↦ f z * φ.val z) volume :=
  (Lp.memLp f).integrable_mul (memLp_phaseTest φ 2)

/-- The tests are dense in phase `L²`. -/
theorem denseRange_phaseTestL2 : DenseRange (phaseTestL2 (d := d)) := by
  refine (PDEResLib.dense_range_toLp_of_hasCompactSupport (X := Vel d × Vel d)
    (μ := volume) (p := 2) (by norm_num)).mono ?_
  rintro _ ⟨φ, rfl⟩
  exact ⟨⟨φ.val, φ.property.2, φ.property.1⟩, rfl⟩

/-! ### Weights and transport on tests -/

/-- Multiplication by a smooth phase weight preserves the tests. -/
def phaseTestMul {w : Vel d × Vel d → ℝ} (hw : ContDiff ℝ ∞ w) :
    phaseTestFunctions d →ₗ[ℝ] phaseTestFunctions d where
  toFun φ := ⟨w * φ.val, hw.mul φ.property.1, φ.property.2.mul_left⟩
  map_add' φ ψ := Subtype.ext (mul_add w φ.val ψ.val)
  map_smul' c φ := Subtype.ext (by
    simp only [Submodule.coe_smul, RingHom.id_apply]
    exact mul_smul_comm c w φ.val)

/-- Multiplication of a test function by a smooth weight. -/
@[simp] theorem phaseTestMul_apply {w : Vel d × Vel d → ℝ} (hw : ContDiff ℝ ∞ w)
    (φ : phaseTestFunctions d) (z : Vel d × Vel d) : (phaseTestMul hw φ).val z = w z * φ.val z :=
  rfl

/-- Free transport is the phase derivative in the direction `(v, 0)`. -/
theorem transportDeriv_eq_fderiv {ψ : Vel d × Vel d → ℝ} (hψ : Differentiable ℝ ψ)
    (p : Vel d × Vel d) : transportDeriv ψ p = fderiv ℝ ψ p (p.2, 0) := by
  have h : HasFDerivAt (fun y ↦ ψ (y, p.2))
      ((fderiv ℝ ψ (p.1, p.2)).comp (ContinuousLinearMap.inl ℝ (Vel d) (Vel d))) p.1 :=
    (hψ (p.1, p.2)).hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
  rw [transportDeriv, h.fderiv]
  rfl

/-- Free transport preserves the tests. -/
theorem IsTestFunction.transportDeriv {ψ : Vel d × Vel d → ℝ} (hψ : IsTestFunction ψ) :
    IsTestFunction (KineticTheory.transportDeriv ψ) := by
  have hd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  rw [show KineticTheory.transportDeriv ψ = fun p ↦ fderiv ℝ ψ p (p.2, 0) from
    funext (transportDeriv_eq_fderiv hd)]
  refine ⟨(hψ.1.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_snd.prodMk contDiff_const), (hψ.2.fderiv (𝕜 := ℝ)).mono fun p hp ↦ ?_⟩
  intro h
  exact hp (by simp [h])

/-- Free transport `v·∇ₓ` on tests. -/
def phaseTestTransport : phaseTestFunctions d →ₗ[ℝ] phaseTestFunctions d where
  toFun φ := ⟨transportDeriv φ.val, φ.property.transportDeriv⟩
  map_add' φ ψ := Subtype.ext (funext fun p ↦ by
    have hφ : Differentiable ℝ φ.val := φ.property.1.differentiable (by simp)
    have hψ : Differentiable ℝ ψ.val := ψ.property.1.differentiable (by simp)
    have hs : Differentiable ℝ (φ.val + ψ.val) := hφ.add hψ
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [transportDeriv_eq_fderiv hs, transportDeriv_eq_fderiv hφ, transportDeriv_eq_fderiv hψ,
      fderiv_add (hφ p) (hψ p)]
    rfl)
  map_smul' c φ := Subtype.ext (funext fun p ↦ by
    have hφ : Differentiable ℝ φ.val := φ.property.1.differentiable (by simp)
    have hs : Differentiable ℝ (c • φ.val) := hφ.const_smul c
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [transportDeriv_eq_fderiv hs, transportDeriv_eq_fderiv hφ, fderiv_const_smul (hφ p)]
    rfl)

/-- The transport operator on test functions is the transport derivative. -/
@[simp] theorem phaseTestTransport_apply (φ : phaseTestFunctions d) :
    (phaseTestTransport φ).val = transportDeriv φ.val :=
  rfl

/-- The product rule for free transport. -/
theorem transportDeriv_mul {w ψ : Vel d × Vel d → ℝ} (hw : Differentiable ℝ w)
    (hψ : Differentiable ℝ ψ) (p : Vel d × Vel d) :
    transportDeriv (w * ψ) p = w p * transportDeriv ψ p + transportDeriv w p * ψ p := by
  rw [transportDeriv_eq_fderiv (hw.mul hψ), transportDeriv_eq_fderiv hw,
    transportDeriv_eq_fderiv hψ, fderiv_mul (hw p) (hψ p)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-! ### The separated weak transport equation -/

/-- `f` solves `∂ₜf + v·∇ₓf = source` weakly on `(0, T)` with initial datum `f₀`: for every test
`φ` and every smooth compactly supported `η` vanishing before `T`,
`-∫₀ᵀ ⟨f, φ⟩ η' = η(0) ⟨f₀, φ⟩ + ∫₀ᵀ (source(t, φ) + ⟨f, v·∇ₓφ⟩) η`. -/
def HasWeakTransportEquation (T : ℝ) (f₀ : Vel d × Vel d → ℝ) (f : ℝ → Vel d × Vel d → ℝ)
    (source : ℝ → phaseTestFunctions d → ℝ) : Prop :=
  ∀ φ : phaseTestFunctions d, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
    (∃ τ < T, ∀ t ≥ τ, η t = 0) →
    -(∫ t in Ioo 0 T, (∫ z, f t z * φ.val z) * deriv η t) =
      η 0 * (∫ z, f₀ z * φ.val z) +
        ∫ t in Ioo 0 T, (source t φ + ∫ z, f t z * transportDeriv φ.val z) * η t

end KineticTheory
