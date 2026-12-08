import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.VelocityForms
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.LowerWeight.Coercivity
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.LowerWeight.CollisionForms

/-! # Spatial integration of the lower-weight diagonal and source estimates -/

open Filter MeasureTheory PDEResLib
open scoped NNReal ENNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- Local notation for `fun s w => Lp (Hᵣ s w) 2 μ`. -/
local notation "F₂" => fun s w => Lp (Hᵣ s w) 2 μ
/-- Local notation for `fun s w => Lp (Hᵣ s w) ⊤ μ`. -/
local notation "F∞" => fun s w => Lp (Hᵣ s w) ⊤ μ

/-- `(∫ x, ‖A (u x)‖ ^ 2 ∂μ)` equals the squared norm of `A.compLpL 2 μ u`. -/
private theorem integral_norm_sq_compLpL {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (u : Lp E 2 μ) :
    (∫ x, ‖A (u x)‖ ^ 2 ∂μ) = ‖A.compLpL 2 μ u‖ ^ 2 := by
  rw [Lp.norm_def, ← L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two
    (Lp.memLp (A.compLpL 2 μ u))]
  exact integral_congr_ae ((A.coeFn_compLpL u).mono fun _ hx => congrArg (‖·‖ ^ (2 : ℕ)) hx.symm)

/-- `fun x => ‖A (u x)‖ ^ 2` is integrable with respect to `μ`. -/
private theorem integrable_phase_norm_sq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (u : Lp E 2 μ) : Integrable (fun x => ‖A (u x)‖ ^ 2) μ := by
  have h : MemLp (fun x => A (u x)) 2 μ := A.comp_memLp' (Lp.memLp u)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    h.integrable_norm_rpow (by norm_num) (by norm_num)

/-- The pointwise diagonal velocity estimate gives the coercive part of
the lower-weight phase energy. -/
theorem exists_phaseVelocityCoercivity_integral {K : CollisionKernel 3} {s γ w : ℝ}
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ)
    (hw : 3 / 2 + (3 + γ + 2 * s) < w)
    (Q : WeightedL2DiagonalCoercivity K s γ w hs₀.le hγ.le) :
    let d := w + γ / 2
    let e := d + 2 * s
    let D := realVelocityInclusion (s := s) le_rfl (show d ≤ e by dsimp [e]; linarith)
    let Z := realVelocityInclusion (t := s) (v := e) (w := d)
      hs₀.le (show d ≤ e by dsimp [e]; linarith)
    let Y := realVelocityInclusion (t := s) (v := e) (w := w)
      hs₀.le (show w ≤ e by dsimp [d, e]; linarith)
    let M := WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V) 0 d
      (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    ∃ ε > (0 : ℝ), ∃ b ≥ (0 : ℝ), ∀ (g G : F∞ 0 d) (U : F₂ s e),
      (∀ᵐ x ∂μ, G x = M + g x) →
      (∀ᵐ x ∂μ, ‖g x‖ ≤ ε) →
      (∀ᵐ x ∂μ, ∀ᵐ v : V ∂volume, 0 ≤ velocitySignPivot 0 d le_rfl (G x) v) →
      integrateVelocityForm μ Q.Q.pairing G U (D.compLpL 2 μ U) +
        (Q.α / 2) * ‖Z.compLpL 2 μ U‖ ^ 2 + Q.β * ‖D.compLpL 2 μ U‖ ^ 2 ≤
          b * ‖Y.compLpL 2 μ U‖ ^ 2 := by
  intro d e D Z Y M
  have hex := exists_phaseVelocityCoercivity (K := K) (s := s) (γ := γ) (w := w) hs₀ hs hγ hw Q
  dsimp only at hex
  obtain ⟨ε, hε, b, hb, h⟩ := hex
  refine ⟨ε, hε, b, hb, fun g G U hG hg hp => ?_⟩
  let L := D.compLpL 2 μ U
  let C (x : Position) := (Q.Q.pairing (G x) (U x) (L x)).re
  have hC : Integrable C μ := (integrable_velocityForm μ Q.Q.pairing G U L).re
  have hZ := (integrable_phase_norm_sq Z U).const_mul (Q.α / 2)
  have hD := (integrable_phase_norm_sq D U).const_mul Q.β
  have hY := (integrable_phase_norm_sq Y U).const_mul b
  have hpt : ∀ᵐ x ∂μ, C x + (Q.α / 2) * ‖Z (U x)‖ ^ 2 + Q.β * ‖D (U x)‖ ^ 2 ≤
      b * ‖Y (U x)‖ ^ 2 := by
    filter_upwards [hG, hg, hp, D.coeFn_compLpL U] with x hx hsmall hpos hl
    have hl' : L x = D (U x) := hl
    have hpos' : ∀ᵐ v : V ∂volume, 0 ≤ velocitySignPivot 0 d le_rfl (M + g x) v := hx ▸ hpos
    exact (congrArg (fun z => z + (Q.α / 2) * ‖Z (U x)‖ ^ 2 + Q.β * ‖D (U x)‖ ^ 2)
      (congrArg₂ (fun a c => (Q.Q.pairing a (U x) c).re) hx hl')).trans_le
        (h (g x) hsmall hpos' (U x))
  have hi : (∫ x, C x + (Q.α / 2) * ‖Z (U x)‖ ^ 2 + Q.β * ‖D (U x)‖ ^ 2 ∂μ) ≤
      ∫ x, b * ‖Y (U x)‖ ^ 2 ∂μ := integral_mono_ae ((hC.add hZ).add hD) hY hpt
  have hLeft :
      (∫ x, C x + (Q.α / 2) * ‖Z (U x)‖ ^ 2 + Q.β * ‖D (U x)‖ ^ 2 ∂μ) =
        ((∫ x, C x ∂μ) + ∫ x, (Q.α / 2) * ‖Z (U x)‖ ^ 2 ∂μ) +
          ∫ x, Q.β * ‖D (U x)‖ ^ 2 ∂μ :=
    (integral_add (hC.add hZ) hD).trans
      (congrArg (· + ∫ x, Q.β * ‖D (U x)‖ ^ 2 ∂μ) (integral_add hC hZ))
  have hz : (∫ x, (Q.α / 2) * ‖Z (U x)‖ ^ 2 ∂μ) =
      (Q.α / 2) * ‖Z.compLpL 2 μ U‖ ^ 2 :=
    (integral_const_mul _ _).trans (congrArg ((Q.α / 2) * ·) (integral_norm_sq_compLpL Z U))
  have hd : (∫ x, Q.β * ‖D (U x)‖ ^ 2 ∂μ) = Q.β * ‖D.compLpL 2 μ U‖ ^ 2 :=
    (integral_const_mul _ _).trans (congrArg (Q.β * ·) (integral_norm_sq_compLpL D U))
  have hy : (∫ x, b * ‖Y (U x)‖ ^ 2 ∂μ) = b * ‖Y.compLpL 2 μ U‖ ^ 2 :=
    (integral_const_mul _ _).trans (congrArg (b * ·) (integral_norm_sq_compLpL Y U))
  have hc := integrateVelocityForm_eq_integral_re μ Q.Q.pairing G U L
  exact ((congrArg₂ (· + ·) (congrArg₂ (· + ·) hc hz.symm) hd.symm).trans
    hLeft.symm).le.trans (hi.trans_eq hy)

/-- Spatial integration of the source estimate keeps the angular
coefficient of the previous iterate in (7.21). -/
theorem exists_iteration_phase_source_bound {K : CollisionKernel 3}
    {s γ w α : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w)
    (hweight : (24 : ℝ) ≤ w - (3 + γ) / 2)
    (Q : RealWeightedCollisionForm K s γ w) (hα : 0 < α)
    (hαeq : α = angularCosineLoss K 2 / 32) :
    let d := w + γ / 2
    let e := d + 2 * s
    let I := realVelocityInclusion (t := s) (w := d) (v := d) hs₀.le le_rfl
    let Y := realVelocityInclusion (t := s) (w := w) (v := d) hs₀.le
      (show w ≤ d by dsimp [d]; linarith)
    let M := WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V) s e
      (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    ∃ A ≥ (0 : ℝ), ∀ (F : F∞ 0 d) (U V₀ : F₂ s d) (M₀ : F₂ s e),
      (∀ᵐ x ∂μ, F x = I (U x)) → (∀ᵐ x ∂μ, M₀ x = M) →
      integrateVelocityForm μ Q.pairing F M₀ V₀ ≤
        α / 2 * ‖I.compLpL 2 μ V₀‖ ^ 2 + α / 256 * ‖I.compLpL 2 μ U‖ ^ 2 +
          A * ‖Y.compLpL 2 μ U‖ ^ 2 := by
  intro d e I Y M
  have hSource := exists_iteration_velocity_source_bound (K := K) (s := s) (γ := γ)
    (w := w) hK hfwd hk hkin hs₀ hs hγ hγ₁ hw hweight Q hα hαeq
  dsimp only at hSource
  obtain ⟨A, hA, h⟩ := hSource
  refine ⟨A, hA, fun F U V₀ M₀ hF hM => ?_⟩
  let C (x : Position) := (Q.pairing (F x) (M₀ x) (V₀ x)).re
  have hC : Integrable C μ := (integrable_velocityForm μ Q.pairing F M₀ V₀).re
  have h₁ := (integrable_phase_norm_sq I V₀).const_mul (α / 2)
  have h₂ := (integrable_phase_norm_sq I U).const_mul (α / 256)
  have h₃ := (integrable_phase_norm_sq Y U).const_mul A
  have hpt : ∀ᵐ x ∂μ, C x ≤
      α / 2 * ‖I (V₀ x)‖ ^ 2 + α / 256 * ‖I (U x)‖ ^ 2 + A * ‖Y (U x)‖ ^ 2 := by
    filter_upwards [hF, hM] with x hx hm
    exact (congrArg₂ (fun a b => (Q.pairing a b (V₀ x)).re) hx hm).trans_le (h (U x) (V₀ x))
  have hi : (∫ x, C x ∂μ) ≤ ∫ x,
      α / 2 * ‖I (V₀ x)‖ ^ 2 + α / 256 * ‖I (U x)‖ ^ 2 + A * ‖Y (U x)‖ ^ 2 ∂μ :=
    integral_mono_ae hC ((h₁.add h₂).add h₃) hpt
  have hRight :
      (∫ x, α / 2 * ‖I (V₀ x)‖ ^ 2 + α / 256 * ‖I (U x)‖ ^ 2 + A * ‖Y (U x)‖ ^ 2 ∂μ) =
        ((∫ x, α / 2 * ‖I (V₀ x)‖ ^ 2 ∂μ) + ∫ x, α / 256 * ‖I (U x)‖ ^ 2 ∂μ) +
          ∫ x, A * ‖Y (U x)‖ ^ 2 ∂μ :=
    (integral_add (h₁.add h₂) h₃).trans
      (congrArg (· + ∫ x, A * ‖Y (U x)‖ ^ 2 ∂μ) (integral_add h₁ h₂))
  have hk₁ : (∫ x, α / 2 * ‖I (V₀ x)‖ ^ 2 ∂μ) = α / 2 * ‖I.compLpL 2 μ V₀‖ ^ 2 :=
    (integral_const_mul _ _).trans (congrArg (α / 2 * ·) (integral_norm_sq_compLpL I V₀))
  have hk₂ : (∫ x, α / 256 * ‖I (U x)‖ ^ 2 ∂μ) = α / 256 * ‖I.compLpL 2 μ U‖ ^ 2 :=
    (integral_const_mul _ _).trans (congrArg (α / 256 * ·) (integral_norm_sq_compLpL I U))
  have hk₃ : (∫ x, A * ‖Y (U x)‖ ^ 2 ∂μ) = A * ‖Y.compLpL 2 μ U‖ ^ 2 :=
    (integral_const_mul _ _).trans (congrArg (A * ·) (integral_norm_sq_compLpL Y U))
  exact (integrateVelocityForm_eq_integral_re μ Q.pairing F M₀ V₀).trans_le
    (hi.trans_eq (hRight.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) hk₁ hk₂) hk₃)))

end KineticTheory.Boltzmann.AMSY
