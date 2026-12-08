import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GaussianEnergy

/-! # Spatial integration of the uniqueness energy estimates -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "H" => PhaseL2 3 3
local notation "W" => PlainCollisionGraph

private theorem velocityEnergy_toReal_eq_integral (p : ℝ) {g : V → ℝ} (hg : Measurable g) :
    (weightedVelocityEnergy p g).toReal = ∫ v : V, bracket v ^ p * g v ^ 2 := by
  symm
  exact integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun v => mul_nonneg (bracket_rpow_nonneg v p) (sq_nonneg _))
    (((continuous_bracket_rpow p).measurable.mul (hg.pow_const 2)).aestronglyMeasurable)

theorem integrable_spatial_velocityEnergy (p : ℝ) {f : Phase → ℝ} (hf : Measurable f)
    (h : Integrable (fun z : Phase => bracket z.2 ^ p * f z ^ 2) volume) :
    Integrable (fun x : V => (weightedVelocityEnergy p (fun v => f (x, v))).toReal) volume ∧
      (∫ x : V, (weightedVelocityEnergy p (fun v => f (x, v))).toReal) =
        ∫ z : Phase, bracket z.2 ^ p * f z ^ 2 := by
  have he (x : V) : (weightedVelocityEnergy p (fun v => f (x, v))).toReal =
      ∫ v : V, bracket v ^ p * f (x, v) ^ 2 :=
    velocityEnergy_toReal_eq_integral p
      (hf.comp (measurable_const.prodMk measurable_id) : Measurable (fun v => f (x, v)))
  simp_rw [he]
  exact ⟨h.integral_prod_left, (integral_prod _ h).symm⟩

private theorem integral_le_of_ae_le_nonnegative {f g : V → ℝ}
    (hg : Integrable g volume) (h₀ : 0 ≤ᵐ[volume] g) (h : f ≤ᵐ[volume] g) :
    (∫ x, f x) ≤ ∫ x, g x := by
  by_cases hf : Integrable f volume
  · exact integral_mono_ae hf hg h
  · rw [integral_undef hf]
    exact integral_nonneg_of_ae h₀

/-- A pair of velocity-slice upper bounds with nonnegative majorants gives the phase
work inequality. The phase damping absorbs their total velocity-moment coefficient. -/
theorem gaussianGraphWork_le_of_spatialBounds {K : CollisionKernel 3}
    {s γ α ℓ κ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hκ : 0 < κ)
    (C : ℝ) (htr : ∀ (u p : H) {g : Phase → ℝ},
      (u : Phase → ℝ) =ᵐ[volume] (fun z => phaseVelocityWeight α ℓ z * g z) →
      (p : Phase → ℝ) =ᵐ[volume] (fun z => transportWeight (phaseVelocityWeight α ℓ) z * g z) →
      ⟪p, u⟫ ≤ C * ‖u‖ ^ 2)
    (u : W K) (p q : H) (Q : StrongDual ℝ (W K)) {g : Phase → ℝ}
    (hu : (plainFieldL2 K u : Phase → ℝ) =ᵐ[volume]
      (fun z => phaseVelocityWeight α ℓ z * g z))
    (hp : (p : Phase → ℝ) =ᵐ[volume] (fun z => transportWeight (phaseVelocityWeight α ℓ) z * g z))
    (hq : (q : Phase → ℝ) =ᵐ[volume] (fun z => κ * (1 + ‖z.2‖ ^ 2) * plainFieldL2 K u z))
    {B₁ B₂ : V → ℝ} (hQ : Q u = (∫ x, B₁ x) + ∫ x, B₂ x)
    {A₁ A₂ δ₁ δ₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hδ : δ₁ + δ₂ ≤ κ)
    (hB₁ : ∀ᵐ x : V, let v := ((plainGraphSections K u) x).toL2
      B₁ x ≤ A₁ * (weightedVelocityEnergy 0 v).toReal + δ₁ * (weightedVelocityEnergy 2 v).toReal)
    (hB₂ : ∀ᵐ x : V, let v := ((plainGraphSections K u) x).toL2
      B₂ x ≤ A₂ * (weightedVelocityEnergy 0 v).toReal + δ₂ * (weightedVelocityEnergy 2 v).toReal) :
    gaussianGraphWork hK Q p q u ≤ (C + A₁ + A₂) * ‖plainFieldL2 K u‖ ^ 2 := by
  let f := plainFieldL2 K u
  let E (m : ℝ) (x : V) := (weightedVelocityEnergy m (fun v => f (x, v))).toReal
  let D := ∫ z : Phase, bracket z.2 ^ (2 : ℝ) * f z ^ 2
  have hf : Measurable (f : Phase → ℝ) := (Lp.stronglyMeasurable f).measurable
  have hInt₀ : Integrable (fun z : Phase => bracket z.2 ^ (0 : ℝ) * f z ^ 2) volume := by
    simpa only [Real.rpow_zero, one_mul] using (Lp.memLp f).integrable_sq
  have hInt₂ : Integrable (fun z : Phase => bracket z.2 ^ (2 : ℝ) * f z ^ 2) volume := by
    have hI := ((Lp.memLp q).integrable_mul (Lp.memLp f)).const_mul κ⁻¹
    refine hI.congr ?_
    filter_upwards [hq] with z hz
    rw [Pi.mul_apply, hz, Real.rpow_two, bracket_sq]
    field_simp
    <;> ring
  obtain ⟨hE₀, he₀⟩ := integrable_spatial_velocityEnergy 0 hf hInt₀
  obtain ⟨hE₂, he₂⟩ := integrable_spatial_velocityEnergy 2 hf hInt₂
  have hNorm : (∫ x, E 0 x) = ‖f‖ ^ 2 := by
    rw [he₀, ← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Real.rpow_zero, one_mul, pow_two, Real.inner_apply]
  have hEn (m : ℝ) : ∀ᵐ x : V, (weightedVelocityEnergy m ((plainGraphSections K u) x).toL2).toReal
      = E m x := by
    filter_upwards [ae_plainGraphSections_toL2 u] with x hx
    apply congrArg ENNReal.toReal
    exact lintegral_congr_ae (hx.mono fun v hv => by dsimp only [f]; rw [hv])
  have hB {B : V → ℝ} {A δ : ℝ} (hA : 0 ≤ A) (hδ₀ : 0 ≤ δ)
      (h : ∀ᵐ x : V, B x ≤ A * E 0 x + δ * E 2 x) :
      (∫ x, B x) ≤ A * ‖f‖ ^ 2 + δ * D := by
    refine (integral_le_of_ae_le_nonnegative ((hE₀.const_mul A).add (hE₂.const_mul δ))
      (ae_of_all _ fun x => add_nonneg (mul_nonneg hA ENNReal.toReal_nonneg)
        (mul_nonneg hδ₀ ENNReal.toReal_nonneg)) h).trans_eq ?_
    change (∫ x, A * E 0 x + δ * E 2 x) = _
    rw [integral_add (hE₀.const_mul A) (hE₂.const_mul δ), integral_const_mul, integral_const_mul,
      hNorm, show (∫ x, E 2 x) = D from he₂]
  have he₁ := hB hA₁ hδ₁ (by
    filter_upwards [hB₁, hEn 0, hEn 2] with x hx hx₀ hx₂
    simpa only [hx₀, hx₂] using hx)
  have he₂' := hB hA₂ hδ₂ (by
    filter_upwards [hB₂, hEn 0, hEn 2] with x hx hx₀ hx₂
    simpa only [hx₀, hx₂] using hx)
  have hD : ⟪q, f⟫ = κ * D := by
    rw [inner_weightedDamping_eq f q hq, ← integral_const_mul]
    congr with z
    rw [Real.rpow_two, bracket_sq, mul_assoc]
  have hD₀ : 0 ≤ D :=
    integral_nonneg fun z => mul_nonneg (bracket_rpow_nonneg z.2 _) (sq_nonneg _)
  rw [gaussianGraphWork_eq, inner_sub_left, hD, hQ]
  have ht := htr f p hu hp
  have hm := mul_le_mul_of_nonneg_right hδ hD₀
  linarith only [he₁, he₂', ht, hm]

end KineticTheory.Boltzmann.AMUXY.ARMA
