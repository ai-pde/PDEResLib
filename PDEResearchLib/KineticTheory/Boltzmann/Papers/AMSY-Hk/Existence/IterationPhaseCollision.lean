import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationVelocityForms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LowerWeightCollisionForms

import PDEResearchLib.Toolkit.MeasureTheory.L2NormSqIntegral

/-! # The mixed collision term in the lower-weight iteration -/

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

set_option maxHeartbeats 500000 in
/-- If `∀ x, ‖L x‖ = ‖R x‖`, then the norm of `L.compLpL 2 μ u` equals the norm of `R.compLpL 2 μ
u`. -/
private theorem norm_phase_map_eq {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F) (R : E →L[ℝ] G)
    (h : ∀ x, ‖L x‖ = ‖R x‖) (u : Lp E 2 μ) :
    ‖L.compLpL 2 μ u‖ = ‖R.compLpL 2 μ u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [L2NormSq.norm_sq_eq_integral, L2NormSq.norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLpL u, R.coeFn_compLpL u] with x hx hy
  rw [hx, hy, h]

set_option maxHeartbeats 500000 in
/-- If `∀ x, ‖L (A x)‖ = ‖R x‖`, then the norm of `L.compLpL 2 μ (A.compLpL 2 μ u)` equals the
norm of `R.compLpL 2 μ u`. -/
private theorem norm_phase_map_comp_eq {E F G J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    (A : E →L[ℝ] F) (L : F →L[ℝ] G) (R : E →L[ℝ] J)
    (h : ∀ x, ‖L (A x)‖ = ‖R x‖) (u : Lp E 2 μ) :
    ‖L.compLpL 2 μ (A.compLpL 2 μ u)‖ = ‖R.compLpL 2 μ u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [L2NormSq.norm_sq_eq_integral, L2NormSq.norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLpL (A.compLpL 2 μ u), A.coeFn_compLpL u, R.coeFn_compLpL u]
    with x hx hy hz
  rw [hx, hy, hz, h]

set_option maxHeartbeats 500000 in
/-- A complex mixed form estimate gives the corresponding bound on the real part of the integrated
phase-space pairing. -/
private theorem real_mixed_phase_bound_of_complex {E F E₁ F₁ L L₁ L₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁]
    [NormedAddCommGroup L₂] [NormedSpace ℝ L₂]
    (A : E →L[ℝ] E₁) (B : F →L[ℝ] F₁) (Y : E →L[ℝ] L) (Y₁ : E₁ →L[ℝ] L₁)
    (Z : F₁ →L[ℝ] L₂) (q : E → F → E → ℂ) (r : E₁ →L[ℝ] F₁ →L[ℝ] E₁ →L[ℝ] ℂ)
    (hq : ∀ f g h, q f g h = r (A f) (B g) (A h))
    (hA : ∀ f, ‖A f‖ = ‖f‖) (hB : ∀ g, ‖B g‖ = ‖g‖)
    (hY : ∀ f, ‖Y₁ (A f)‖ = ‖Y f‖) {C : ℝ}
    (hb : ∀ (f h : Lp E₁ 2 μ) (g : Position → F₁) (M N : ℝ),
      0 ≤ M → 0 ≤ N → AEStronglyMeasurable g μ →
      (∀ᵐ x ∂μ, ‖g x‖ ≤ M) → (∀ᵐ x ∂μ, ‖Z (g x)‖ ≤ N) →
      ‖∫ x, r (f x) (g x) (h x) ∂μ‖ ≤
        C * (M * ‖Y₁.compLpL 2 μ f‖ + N * ‖f‖) * ‖h‖)
    (f h : Lp E 2 μ) (g : Lp F 2 μ) (M N : ℝ)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hg : ∀ᵐ x ∂μ, ‖g x‖ ≤ M)
    (hZ : ∀ᵐ x ∂μ, ‖Z (B (g x))‖ ≤ N) :
    |(∫ x, q (f x) (g x) (h x) ∂μ).re| ≤ C * (M * ‖Y.compLpL 2 μ f‖ + N * ‖f‖) * ‖h‖ := by
  let f₁ := A.compLpL 2 μ f
  let h₁ := A.compLpL 2 μ h
  have hn (u : Lp E 2 μ) : ‖A.compLpL 2 μ u‖ = ‖u‖ := by
    have hu := norm_phase_map_eq A (ContinuousLinearMap.id ℝ E) hA u
    have hid : (ContinuousLinearMap.id ℝ E).compLpL 2 μ u = u :=
      Lp.ext ((ContinuousLinearMap.id ℝ E).coeFn_compLpL u)
    rwa [hid] at hu
  have he : (fun x => q (f x) (g x) (h x)) =ᵐ[μ] fun x => r (f₁ x) (B (g x)) (h₁ x) := by
    filter_upwards [A.coeFn_compLpL f, A.coeFn_compLpL h] with x hx hy
    change f₁ x = A (f x) at hx
    change h₁ x = A (h x) at hy
    rw [hx, hy, hq]
  have hUpper := hb f₁ h₁ (fun x => B (g x)) M N hM hN
    (B.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
    (hg.mono fun x hx => (hB (g x)).trans_le hx) hZ
  rw [norm_phase_map_comp_eq A Y₁ Y hY f, hn f, hn h] at hUpper
  rw [integral_congr_ae he]
  exact (Complex.abs_re_le_norm _).trans hUpper

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The mixed collision estimate with the first and test inputs in spatial `L²`.
This permits the full spatial derivative to fall on the polynomial input in (E1). -/
theorem exists_iteration_phase_mixed_collision_integral_bound {K : CollisionKernel 3}
    {s γ w : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w)
    (Q : RealWeightedCollisionForm K s γ w) :
    let d := w + γ / 2
    let e := d + 2 * s
    let Y := realVelocityInclusion (t := s) (v := d) (w := w) hs₀.le (by dsimp [d]; linarith)
    let Z : H s e 2 →L[ℂ] H 0 w 2 :=
      spatialCollisionWeakInclusion hs₀.le (by dsimp [d, e]; linarith)
    let I := realVelocityInclusion (t := s) (w := d) (v := d) hs₀.le le_rfl
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (G : Lp (Hᵣ s d) 2 μ)
        (U : Lp (Hᵣ s e) 2 μ) (V₀ : Lp (Hᵣ s d) 2 μ),
        ∀ M N : ℝ, 0 ≤ M → 0 ≤ N →
        (∀ᵐ x ∂μ, ‖U x‖ ≤ M) → (∀ᵐ x ∂μ, ‖Z (U x).val‖ ≤ N) →
        |(∫ x, Q.pairing (I (G x)) (U x) (V₀ x) ∂μ).re| ≤
          C * (M * ‖Y.compLpL 2 μ G‖ + N * ‖G‖) * ‖V₀‖ := by
  intro d e Y Z I
  have hEstimate := exists_iteration_top_collision_bound (K := K) (s := s) (γ := γ) (w := w)
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  dsimp only at hEstimate
  obtain ⟨C, hC, R, hR, hB⟩ := hEstimate
  have hw₀ : 0 ≤ w := by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  refine ⟨C, hC, ?_⟩
  let A : Hᵣ s d →L[ℝ] H s d 2 := Submodule.subtypeL _
  let B₁ : Hᵣ s e →L[ℝ] H s e 2 := Submodule.subtypeL _
  let Y₁ : H s d 2 →L[ℂ] H 0 w 2 :=
    spatialCollisionWeakInclusion hs₀.le (show w ≤ d by dsimp [d]; linarith)
  have hpoint (f h : Hᵣ s d) (g : Hᵣ s e) : Q.pairing (I f) g h = R (A f) (B₁ g) (A h) :=
    realWeightedCollisionForm_agrees_complex hK hfwd hs₀ hs hγ hkin hw₀ Q R hR f g h
  intro f g h M N hM hN hg hZ
  exact real_mixed_phase_bound_of_complex A B₁ Y (Y₁.restrictScalars ℝ) (Z.restrictScalars ℝ)
    (fun u v z => Q.pairing (I u) v z) R (fun u v z => hpoint u z v)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun u v z m n hm hn hme hgh hgl => (hB u v z m n hm hn hme hgh hgl).2)
    f h g M N hM hN hg hZ

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The mixed term (7.22) for the real continuous collision form. The
varying background contributes either its energy norm at the lower weight
or its square-integrable dissipation norm. -/
theorem exists_iteration_phase_mixed_collision_bound {K : CollisionKernel 3}
    {s γ w : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w)
    (Q : RealWeightedCollisionForm K s γ w) :
    let d := w + γ / 2
    let e := d + 2 * s
    let Y := realVelocityInclusion (t := s) (v := d) (w := w) hs₀.le (by dsimp [d]; linarith)
    let Z : H s e 2 →L[ℂ] H 0 w 2 :=
      spatialCollisionWeakInclusion hs₀.le (by dsimp [d, e]; linarith)
    let I := realVelocityInclusion (t := s) (w := d) (v := d) hs₀.le le_rfl
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Lp (Hᵣ 0 d) ⊤ μ) (G : Lp (Hᵣ s d) 2 μ)
        (U : Lp (Hᵣ s e) 2 μ) (V₀ : Lp (Hᵣ s d) 2 μ),
        (∀ᵐ x ∂μ, F x = I (G x)) →
        ∀ M N : ℝ, 0 ≤ M → 0 ≤ N →
        (∀ᵐ x ∂μ, ‖U x‖ ≤ M) → (∀ᵐ x ∂μ, ‖Z (U x).val‖ ≤ N) →
        |integrateVelocityForm μ Q.pairing F U V₀| ≤
          C * (M * ‖Y.compLpL 2 μ G‖ + N * ‖G‖) * ‖V₀‖ := by
  intro d e Y Z I
  have hEstimate := exists_iteration_phase_mixed_collision_integral_bound
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw Q
  obtain ⟨C, hC, hBound⟩ := hEstimate
  refine ⟨C, hC, fun F G U V₀ hI M N hM hN hU hZ => ?_⟩
  have hPairing : (fun x => Q.pairing (F x) (U x) (V₀ x)) =ᵐ[μ]
      fun x => Q.pairing (I (G x)) (U x) (V₀ x) :=
    hI.mono fun x hx => congrArg (fun f => Q.pairing f (U x) (V₀ x)) hx
  rw [integrateVelocityForm_apply, integral_congr_ae hPairing]
  exact hBound G U V₀ M N hM hN hU hZ

end KineticTheory.Boltzmann.AMSY
