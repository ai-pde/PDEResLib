import PDEResLib.KineticTheory.Transport.WeakSolutions.Renormalization.Damped
import PDEResLib.Toolkit.PDE.LinearEvolution.Positivity.Stampacchia

/-! # Energy inequalities for the sign parts

The renormalizations `β(x) = ½ (x⁻)²` and `β(x) = ½ (x⁺)²`, whose superposition operators on `L²`
are `g ↦ g ⊓ 0` and `g ↦ g ⊔ 0`.

## Main results

* `TransportEnergySpace.RenormalizedDerivative.ofNegPart`: a `NegPart` structure on `W` realizes
  `β'(x) = min(x, 0)`.
* `TransportEnergySpace.IsWeakSolution.ae_norm_inf_zero_sq_le`: `‖f(t)⁻‖² ≤ ‖f₀⁻‖² + 2∫₀ᵗ ⟨F, f⁻⟩`.
* `TransportEnergySpace.IsWeakSolution.ae_norm_inf_zero_sq_le_of_damping`: the same with a phase
  potential, `+ 2∫₀ᵗ ∫ c (f⁻)²`.
* `TransportEnergySpace.IsWeakSolution.ae_norm_sup_zero_sq_le_of_damping`: the positive part.
-/

open MeasureTheory PDEResLib Set
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory

namespace RenormalizingFunction

/-- The fundamental theorem of calculus for a continuous function. -/
private theorem hasDerivAt_integral {b : ℝ → ℝ} (hb : Continuous b) (x : ℝ) :
    HasDerivAt (fun y ↦ ∫ t in 0..y, b t) (b x) x :=
  intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable _ _)
    (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt

/-- The renormalizing function `x ↦ ∫₀ˣ b` of a monotone Lipschitz `b` with `b(0) = 0`. -/
def ofMonotone (b : ℝ → ℝ) (hb : Monotone b) (L : ℝ≥0) (hbL : LipschitzWith L b)
    (hb0 : b 0 = 0) : RenormalizingFunction where
  toFun x := ∫ t in 0..x, b t
  derivFun := b
  convexOn := by
    refine Monotone.convexOn_univ_of_deriv (fun x ↦
      (hasDerivAt_integral hbL.continuous x).differentiableAt) ?_
    rwa [show deriv (fun y ↦ ∫ t in 0..y, b t) = b from
      funext fun x ↦ (hasDerivAt_integral hbL.continuous x).deriv]
  hasDerivAt := hasDerivAt_integral hbL.continuous
  lipConst := L
  lipschitzWith := hbL
  toFun_zero := intervalIntegral.integral_same
  derivFun_zero := hb0

/-- `β(x) = ½ (x⁻)²`, with `β'(x) = min(x, 0)`. -/
def negPartSq : RenormalizingFunction :=
  ofMonotone (fun x ↦ min x 0) (monotone_id.min monotone_const) 1
    (LipschitzWith.id.min_const 0) (min_self 0)

/-- `β(x) = ½ (x⁺)²`, with `β'(x) = max(x, 0)`. -/
def posPartSq : RenormalizingFunction :=
  ofMonotone (fun x ↦ max x 0) (monotone_id.max monotone_const) 1
    (LipschitzWith.id.max_const 0) (max_self 0)

/-- The function `negPartSq` is half the square of the negative part. -/
theorem negPartSq_apply (x : ℝ) : negPartSq x = min x 0 ^ 2 / 2 := by
  change ∫ t in 0..x, min t 0 = _
  rcases le_total x 0 with h | h
  · rw [intervalIntegral.integral_congr (g := fun t ↦ t) fun t ht ↦ ?_, integral_id,
      min_eq_left h]
    · ring
    · rw [uIcc_of_ge h] at ht
      exact min_eq_left ht.2
  · rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_,
      intervalIntegral.integral_zero, min_eq_right h]
    · ring
    · rw [uIcc_of_le h] at ht
      exact min_eq_right ht.1

/-- The function `posPartSq` is half the square of the positive part. -/
theorem posPartSq_apply (x : ℝ) : posPartSq x = max x 0 ^ 2 / 2 := by
  change ∫ t in 0..x, max t 0 = _
  rcases le_total x 0 with h | h
  · rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_,
      intervalIntegral.integral_zero, max_eq_right h]
    · ring
    · rw [uIcc_of_ge h] at ht
      exact max_eq_right ht.2
  · rw [intervalIntegral.integral_congr (g := fun t ↦ t) fun t ht ↦ ?_, integral_id,
      max_eq_left h]
    · ring
    · rw [uIcc_of_le h] at ht
      exact max_eq_left ht.1

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Composition with the derivative of `negPartSq` is the infimum with `0`. -/
theorem compL2_negPartSq (g : Lp ℝ 2 μ) : negPartSq.compL2 g = g ⊓ 0 := by
  refine Lp.ext ((negPartSq.coeFn_compL2 g).trans ?_)
  filter_upwards [Lp.coeFn_inf g 0, Lp.coeFn_zero ℝ 2 μ] with z h₁ h₂
  rw [h₁, Pi.inf_apply, h₂]
  rfl

/-- Composition with the derivative of `posPartSq` is the supremum with `0`. -/
theorem compL2_posPartSq (g : Lp ℝ 2 μ) : posPartSq.compL2 g = g ⊔ 0 := by
  refine Lp.ext ((posPartSq.coeFn_compL2 g).trans ?_)
  filter_upwards [Lp.coeFn_sup g 0, Lp.coeFn_zero ℝ 2 μ] with z h₁ h₂
  rw [h₁, Pi.sup_apply, h₂]
  rfl

/-- If `R ∘ g = h² / 2`, the integral of `R ∘ g` is half the squared norm of `h`. -/
private theorem integralL2_eq_norm_sq {R : RenormalizingFunction} {g h : Lp ℝ 2 μ}
    (e : ∀ᵐ z ∂μ, R (g z) = h z ^ 2 / 2) : R.integralL2 g = ‖h‖ ^ 2 / 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, integralL2, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [e] with z hz
  rw [hz, Real.inner_apply, sq]

/-- The integral of `negPartSq` is half the squared norm of `g ⊓ 0`. -/
theorem integralL2_negPartSq (g : Lp ℝ 2 μ) : negPartSq.integralL2 g = ‖g ⊓ 0‖ ^ 2 / 2 := by
  refine integralL2_eq_norm_sq ?_
  filter_upwards [Lp.coeFn_inf g 0, Lp.coeFn_zero ℝ 2 μ] with z h₁ h₂
  rw [negPartSq_apply, h₁, Pi.inf_apply, h₂, Pi.zero_apply]

/-- The integral of `posPartSq` is half the squared norm of `g ⊔ 0`. -/
theorem integralL2_posPartSq (g : Lp ℝ 2 μ) : posPartSq.integralL2 g = ‖g ⊔ 0‖ ^ 2 / 2 := by
  refine integralL2_eq_norm_sq ?_
  filter_upwards [Lp.coeFn_sup g 0, Lp.coeFn_zero ℝ 2 μ] with z h₁ h₂
  rw [posPartSq_apply, h₁, Pi.sup_apply, h₂, Pi.zero_apply]

end RenormalizingFunction

open RenormalizingFunction

namespace TransportEnergySpace

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  (E : TransportEnergySpace d W) {T : ℝ} {c : Vel d × Vel d → ℝ}
  (hc : AEStronglyMeasurable c volume) {m : Vel d → ℝ} (hm : Continuous m)
  (hcm : ∀ z, |c z| ≤ m z.2)

local notation "L²" => Lp ℝ 2 (volume : Measure (Vel d × Vel d))

/-- A negative part on `W` compatible with the pivot embedding realizes `β'(x) = min(x, 0)`. -/
def RenormalizedDerivative.ofNegPart {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] {E : TransportEnergySpace d W} (N : NegPart E.toL2) :
    E.RenormalizedDerivative negPartSq :=
  ⟨N.negPart, N.continuous_negPart, N.negPartConst, N.norm_negPart_le,
    fun w ↦ by rw [N.ι_negPart, compL2_negPartSq]⟩

/-- **Negative-part inequality**: `‖f(t)⁻‖² ≤ ‖f₀⁻‖² + 2∫₀ᵗ ⟨F, f⁻⟩` for a.e. `t ∈ (0, T)`. -/
theorem IsWeakSolution.ae_norm_inf_zero_sq_le (N : E.RenormalizedDerivative negPartSq)
    {F : ℝ → StrongDual ℝ W} {u₀ : L²} {u : ℝ → W} (hT : 0 < T)
    (h : E.IsWeakSolution T 0 F u₀ u) (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ‖E.toL2 (u t) ⊓ 0‖ ^ 2 ≤ ‖u₀ ⊓ 0‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (N.op (u τ)) := by
  filter_upwards [h.ae_integralL2_le E N hT hu hF] with t ht
  rw [integralL2_negPartSq, integralL2_negPartSq] at ht
  linarith

/-- The potential term of a renormalizing function with `a R'(a) = k(a)²`. -/
private theorem integral_mul_derivFun_eq {R : RenormalizingFunction} {k : ℝ → ℝ}
    (hk : ∀ a, a * R.derivFun a = k a ^ 2) (g : Vel d × Vel d → ℝ) :
    ∫ z, c z * g z * R.derivFun (g z) = ∫ z, c z * k (g z) ^ 2 := by
  simp only [mul_assoc, hk]

include hc hm hcm in
/-- **Negative-part inequality with a phase potential** `|c| ≤ m(v)`: for a.e. `t ∈ (0, T)`,
`‖f(t)⁻‖² ≤ ‖f₀⁻‖² + 2∫₀ᵗ ⟨F, f⁻⟩ + 2∫₀ᵗ ∫ c (f⁻)²`. -/
theorem IsWeakSolution.ae_norm_inf_zero_sq_le_of_damping (N : E.RenormalizedDerivative negPartSq)
    {F : ℝ → StrongDual ℝ W} {u₀ : L²} {u : ℝ → W} (h : E.IsWeakSolution T c F u₀ u)
    (hT : 0 < T) (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hDt : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun z ↦ m z.2 * E.toL2 (u t) z ^ 2) volume)
    (hD : IntegrableOn (fun t ↦ ∫ z, m z.2 * E.toL2 (u t) z ^ 2) (Ioo 0 T)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖E.toL2 (u t) ⊓ 0‖ ^ 2 ≤ ‖u₀ ⊓ 0‖ ^ 2 +
      2 * (∫ τ in 0..t, F τ (N.op (u τ))) +
      2 * ∫ τ in 0..t, ∫ z, c z * min (E.toL2 (u τ) z) 0 ^ 2 := by
  have hk (a : ℝ) : a * negPartSq.derivFun a = min a 0 ^ 2 := by
    change a * min a 0 = _
    rcases le_total a 0 with ha | ha <;> simp [ha, sq]
  filter_upwards [h.ae_integralL2_le_of_damping E hc hm hcm N hT hu hF hDt hD] with t ht
  simp only [integralL2_negPartSq, integral_mul_derivFun_eq hk] at ht
  linarith

include hc hm hcm in
/-- **Positive-part inequality with a phase potential** `|c| ≤ m(v)`: for a.e. `t ∈ (0, T)`,
`‖f(t)⁺‖² ≤ ‖f₀⁺‖² + 2∫₀ᵗ ⟨F, f⁺⟩ + 2∫₀ᵗ ∫ c (f⁺)²`. -/
theorem IsWeakSolution.ae_norm_sup_zero_sq_le_of_damping (P : E.RenormalizedDerivative posPartSq)
    {F : ℝ → StrongDual ℝ W} {u₀ : L²} {u : ℝ → W} (h : E.IsWeakSolution T c F u₀ u)
    (hT : 0 < T) (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hDt : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun z ↦ m z.2 * E.toL2 (u t) z ^ 2) volume)
    (hD : IntegrableOn (fun t ↦ ∫ z, m z.2 * E.toL2 (u t) z ^ 2) (Ioo 0 T)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖E.toL2 (u t) ⊔ 0‖ ^ 2 ≤ ‖u₀ ⊔ 0‖ ^ 2 +
      2 * (∫ τ in 0..t, F τ (P.op (u τ))) +
      2 * ∫ τ in 0..t, ∫ z, c z * max (E.toL2 (u τ) z) 0 ^ 2 := by
  have hk (a : ℝ) : a * posPartSq.derivFun a = max a 0 ^ 2 := by
    change a * max a 0 = _
    rcases le_total a 0 with ha | ha <;> simp [ha, sq]
  filter_upwards [h.ae_integralL2_le_of_damping E hc hm hcm P hT hu hF hDt hD] with t ht
  simp only [integralL2_posPartSq, integral_mul_derivFun_eq hk] at ht
  linarith

end TransportEnergySpace

end KineticTheory
