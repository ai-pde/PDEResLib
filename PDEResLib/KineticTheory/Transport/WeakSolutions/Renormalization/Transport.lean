import PDEResLib.KineticTheory.Transport.WeakSolutions.Energy.Regularization
import PDEResLib.KineticTheory.Transport.WeakSolutions.Renormalization.Convex
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Identification.IntegrationByParts

/-! # Free transport does no work against a renormalization

For a renormalizing function `β` and a regularized field `g`,
`⟨v·∇ₓ g, β'(g)⟩ = ∫ v·∇ₓ β(g) = 0`. This is proved for test functions, where `β ∘ g(·, v)` is a
compactly supported `C¹` primitive in `x`, and extended to the regularized commutator by density.

## Main results

* `RenormalizingFunction.integral_transportDeriv_mul_derivFun`: `∫ (v·∇ₓ φ) β'(φ) = 0`.
* `TransportEnergySpace.inner_commutatorL2_compL2_regularizeL2`:
  `⟪[v·∇ₓ, A_n] f, β'(A_n f)⟫ = 0`.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory

variable {d : ℕ}

namespace RenormalizingFunction

variable (R : RenormalizingFunction)

/-- A renormalizing function is `C¹`. -/
theorem contDiff_one : ContDiff ℝ 1 R.toFun := by
  refine contDiff_one_iff_deriv.2 ⟨fun x ↦ (R.hasDerivAt x).differentiableAt, ?_⟩
  rw [show deriv R.toFun = R.derivFun from funext fun x ↦ (R.hasDerivAt x).deriv]
  exact R.lipschitzWith.continuous

/-- **Transport cancellation on tests**: `∫ (v·∇ₓ φ) β'(φ) = ∫ v·∇ₓ β(φ) = 0`. -/
theorem integral_transportDeriv_mul_derivFun (φ : phaseTestFunctions d) :
    ∫ z, transportDeriv φ.val z * R.derivFun (φ.val z) = 0 := by
  have hm : Continuous (fun z ↦ transportDeriv φ.val z * R.derivFun (φ.val z)) :=
    φ.property.transportDeriv.1.continuous.mul
      (R.lipschitzWith.continuous.comp φ.property.1.continuous)
  have hI : Integrable (fun z ↦ transportDeriv φ.val z * R.derivFun (φ.val z))
      ((volume : Measure (Vel d)).prod volume) :=
    hm.integrable_of_hasCompactSupport φ.property.transportDeriv.2.mul_right
  change ∫ z, transportDeriv φ.val z * R.derivFun (φ.val z)
    ∂((volume : Measure (Vel d)).prod volume) = 0
  rw [integral_prod_symm _ hI]
  refine integral_eq_zero_of_ae (ae_of_all _ fun v ↦ ?_)
  let f (x : Vel d) := φ.val (x, v)
  let u := R.toFun ∘ f
  have hf : ContDiff ℝ 1 f :=
    (φ.property.1.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hu : ContDiff ℝ 1 u := R.contDiff_one.comp hf
  have hc : HasCompactSupport u := by
    refine HasCompactSupport.intro (φ.property.2.isCompact.image continuous_fst) fun x hx ↦ ?_
    have hw : φ.val (x, v) = 0 := by
      apply Function.notMem_support.mp
      exact fun hz ↦ hx ⟨(x, v), subset_tsupport _ hz, rfl⟩
    simp only [u, Function.comp_apply, f, hw, R.toFun_zero]
  have hDeriv (x : Vel d) :
      fderiv ℝ u x v = transportDeriv φ.val (x, v) * R.derivFun (φ.val (x, v)) := by
    rw [((R.hasDerivAt (f x)).comp_hasFDerivAt x
      ((hf.differentiable (by norm_num)) x).hasFDerivAt).fderiv]
    simp only [smul_apply, smul_eq_mul, transportDeriv, f]
    ring
  have hD := hasWeakLineDeriv_of_contDiffOn (μ := (volume : Measure (Vel d)))
    (Ω := ⊤) hu.contDiffOn v
  have hDint : Integrable (fun x ↦ fderiv ℝ u x v) volume :=
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hc.fderiv (𝕜 := ℝ)).mono fun _ hx h ↦ hx (by simp [h]))
  simpa only [hDeriv, Pi.zero_apply] using
    hD.integral_eq_zero (hu.continuous.integrable_of_hasCompactSupport hc) hDint

end RenormalizingFunction

/-- **Transport cancellation**: the regularized transport commutator does no work against
`β'(A_n f)`, i.e. `⟪[v·∇ₓ, A_n] f, β'(A_n f)⟫ = 0`. -/
theorem TransportEnergySpace.inner_commutatorL2_compL2_regularizeL2 {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (E : TransportEnergySpace d W)
    (R : RenormalizingFunction) (n : ℕ) (f : Lp ℝ 2 (volume : Measure (Vel d × Vel d))) :
    ⟪E.commutatorL2 n f, R.compL2 (E.regularizeL2 n f)⟫ = 0 := by
  have h : Continuous (fun f ↦ ⟪E.commutatorL2 n f, R.compL2 (E.regularizeL2 n f)⟫) :=
    (E.commutatorL2 n).continuous.inner (R.continuous_compL2.comp (E.regularizeL2 n).continuous)
  refine denseRange_phaseTestL2.induction_on f (isClosed_eq h continuous_const) fun φ ↦ ?_
  rw [← E.phaseTestL2_transport_regularizeTest, ← E.toL2_ofTest φ, ← E.toL2_regularize,
    E.regularize_ofTest, E.toL2_ofTest, L2.inner_def]
  let ψ := E.regularizeTest n φ
  refine (integral_congr_ae ?_).trans (R.integral_transportDeriv_mul_derivFun ψ)
  filter_upwards [coeFn_phaseTestL2 (phaseTestTransport ψ), coeFn_phaseTestL2 ψ,
    R.coeFn_compL2 (phaseTestL2 ψ)] with z hz hψ hc
  change ⟪phaseTestL2 (phaseTestTransport ψ) z, R.compL2 (phaseTestL2 ψ) z⟫ = _
  rw [Real.inner_apply, hz, hc, hψ, phaseTestTransport_apply, mul_comm]

end KineticTheory
