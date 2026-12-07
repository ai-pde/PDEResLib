import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.SpatialWeakForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationPhaseCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.WeakEquationWeights

/-! # The zeroth spatial component of the mixed source in (E1) -/

open Filter MeasureTheory PDEResLib
open scoped NNReal ENNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal ProjectedSpace

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V s w`. -/
local notation "R[" s "," w "]" => WeightedBesselPotentialSpace.realSubmodule V s w
/-- The real weighted jet space `WeightedJet.realSubmodule s m k`. -/
local notation "Y[" s "," m "," k "]" => WeightedJet.realSubmodule s m k
/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)

/-- For almost every `x` with respect to `μ`, the norm of `u x` is bounded above by the norm of
`u`. -/
private theorem ae_forward_lp_norm_le {E : Type*} [NormedAddCommGroup E] (u : Lp E ⊤ μ) :
    ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖u‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (u : Position → E))] with x hx
  rw [Lp.norm_def, eLpNorm_exponent_top]
  exact ENNReal.toReal_mono (by simpa only [eLpNorm_exponent_top] using Lp.eLpNorm_ne_top u) hx

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The lower Gaussian input norm is the spatial supremum of the same underlying field. -/
theorem ae_mixedGaussian_low_velocity_norm {s e k l L : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hke : k ≤ e) (he : e ≤ L - 2 * m₀) (hk : k ≤ l - 2 * m₀)
    (G : Y[s, m₀, L]) (g : Y[0, m₀, l]) (hG : g.val.SameTopCoeffs G.val) :
    let U := forwardBoundedComponent le_rfl he G
    let Z : WeightedBesselPotentialSpace V ℂ s e 2 →L[ℂ]
      WeightedBesselPotentialSpace V ℂ 0 k 2 := spatialCollisionWeakInclusion hs hke
    ∀ᵐ x ∂μ, ‖Z (U x).val‖ ≤ lowerBackgroundBound 0 hk * ‖g.val‖ := by
  intro U Z
  let u := lowerBackgroundComponent hk g.val
  have hU := ae_forwardBoundedComponent_distribution le_rfl he G
  have hu := ae_lowerBackgroundComponent hk g.property
  have h := hG.ae_component_toDistribution_eq none
  filter_upwards [hU, hu, h, ae_forward_lp_norm_le u] with x hUx hux hx hn
  have heq : Z (U x).val = (u x).val := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    exact (toDistribution_spatialCollisionWeakInclusion hs hke _).trans
      (hUx.trans (hx.symm.trans hux.symm))
  rw [heq]
  exact hn.trans (lowerBackgroundComponent_norm_le hk g.val)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Coercing the top component before or after lowering the velocity weight gives the same
spatial square norm. -/
theorem mixedPolynomial_low_squareComponent {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (F : Y[s, m₀, k + γ / 2]) :
    let d := k + γ / 2
    let hkd : k ≤ d := by dsimp [d]; linarith
    let Y := realVelocityInclusion (t := s) (v := d) (w := k) hs hkd
    let I := forwardRealInclusion (m₀ := m₀) hs hkd
    let hd : d ≤ derivativeWeight m₀ d none := by simp [derivativeWeight, SpatialDerivative.order]
    let hk : k ≤ derivativeWeight m₀ k none := by simp [derivativeWeight, SpatialDerivative.order]
    Y.compLpL 2 μ (forwardSquareComponent le_rfl none hd F) =
      forwardSquareComponent le_rfl none hk (I F) := by
  intro d hkd Y I hd hk
  let U := forwardSquareComponent (t := s) (b := d) le_rfl none hd F
  change Y.compLpL 2 μ U = _
  apply Lp.ext
  have hU := ae_forwardSquareComponent_distribution (t := s) le_rfl none hd F
  have hI := F.val.toDistribution_component_inclusion hs hkd none
  filter_upwards [Y.coeFn_compLpL U, hU, hI,
    ae_forwardSquareComponent_distribution le_rfl none hk (I F)] with x hx hu hi hlow
  rw [hx]
  apply Subtype.ext
  apply WeightedBesselPotentialSpace.toDistribution_injective
  exact (toDistribution_spatialCollisionWeakInclusion hs hkd _).trans
    (hu.trans (hi.symm.trans hlow.symm))

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The mixed velocity estimate with the Gaussian input spatially bounded. -/
theorem exists_mixedCollision_bounded_partner {K : CollisionKernel 3} {s γ k : ℝ}
    {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k)
    (Q : RealWeightedCollisionForm K s γ k) :
    let d := k + γ / 2
    let e := d + 2 * s
    let Y := realVelocityInclusion (t := s) (v := d) (w := k) hs₀.le (by dsimp [d]; linarith)
    let Z : WeightedBesselPotentialSpace V ℂ s e 2 →L[ℂ]
      WeightedBesselPotentialSpace V ℂ 0 k 2 :=
      spatialCollisionWeakInclusion hs₀.le (by dsimp [d, e]; linarith)
    let I := realVelocityInclusion (t := s) (w := d) (v := d) hs₀.le le_rfl
    ∃ C ≥ (0 : ℝ), ∀ (f h : Lp R[s, d] 2 μ) (u : Lp R[s, e] ⊤ μ) {N : ℝ},
      0 ≤ N → (∀ᵐ x ∂μ, ‖Z (u x).val‖ ≤ N) →
      |(∫ x, Q.pairing (I (f x)) (u x) (h x) ∂μ).re| ≤
        C * (‖u‖ * ‖Y.compLpL 2 μ f‖ + N * ‖f‖) * ‖h‖ := by
  intro d e Y Z I
  have hBound := exists_iteration_phase_mixed_collision_integral_bound
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw Q
  dsimp only at hBound
  obtain ⟨C, hC, hBound⟩ := hBound
  refine ⟨C, hC, ?_⟩
  intro f h u N hN hlow
  have hu : MemLp (u : Position → R[s, e]) 2 μ := (Lp.memLp u).mono_exponent le_top
  let u₂ := hu.toLp u
  have heq : (u₂ : Position → R[s, e]) =ᵐ[μ] u := hu.coeFn_toLp
  have hup : ∀ᵐ x ∂μ, ‖u₂ x‖ ≤ ‖u‖ := by
    filter_upwards [heq, ae_forward_lp_norm_le u] with x hx hnorm
    exact hx ▸ hnorm
  have hlo : ∀ᵐ x ∂μ, ‖Z (u₂ x).val‖ ≤ N := by
    filter_upwards [heq, hlow] with x hx hnorm
    exact hx ▸ hnorm
  have hInt : (∫ x, Q.pairing (I (f x)) (u x) (h x) ∂μ) =
      ∫ x, Q.pairing (I (f x)) (u₂ x) (h x) ∂μ :=
    integral_congr_ae (heq.mono fun x hx => congrArg (fun z => Q.pairing (I (f x)) z (h x)) hx.symm)
  rw [hInt]
  exact hBound f u₂ h ‖u‖ N (norm_nonneg u) hN hup hlo

set_option maxHeartbeats 975000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The zeroth mixed pairing uses the low polynomial square norm in the first term
and the low Gaussian background norm in the second term. -/
theorem exists_mixedCollision_zeroth_component_bound {K : CollisionKernel 3} {s γ k : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k)
    (Q : RealWeightedCollisionForm K s γ k) :
    let d := k + γ / 2
    let e := d + 2 * s
    let hd : d ≤ derivativeWeight m₀ d none := by simp [derivativeWeight, SpatialDerivative.order]
    let hk₀ : k ≤ derivativeWeight m₀ k none := by
      simp [derivativeWeight, SpatialDerivative.order]
    let he : e ≤ e + 2 * (m₀ : ℝ) - 2 * m₀ := by linarith
    let J := realVelocityInclusion (t := s) (v := d) (w := d) hs₀.le le_rfl
    let I := forwardRealInclusion (m₀ := m₀) hs₀.le (show k ≤ d by dsimp [d]; linarith)
    ∃ C ≥ (0 : ℝ), ∀ (F H : Y[s, m₀, d]) (G : Y[s, m₀, e + 2 * m₀])
      (g : Y[0, m₀, k + 2 * m₀]), g.val.SameTopCoeffs G.val →
      let f := forwardSquareComponent le_rfl none hd F
      let h := forwardSquareComponent le_rfl none hd H
      let u := forwardBoundedComponent le_rfl he G
      let f₀ := forwardSquareComponent le_rfl none hk₀ (I F)
      |(∫ x, Q.pairing (J (f x)) (u x) (h x) ∂μ).re| ≤
        C * (‖u‖ * ‖f₀‖ + lowerBackgroundBound 0
          (show k ≤ k + 2 * (m₀ : ℝ) - 2 * m₀ by linarith) * ‖g.val‖ * ‖f‖) * ‖h‖ := by
  intro d e hd hk₀ he J I
  obtain ⟨C, hC, hb⟩ := exists_mixedCollision_bounded_partner
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw Q
  refine ⟨C, hC, ?_⟩
  intro F H G g hG f h u f₀
  let hk₁ : k ≤ k + 2 * (m₀ : ℝ) - 2 * m₀ := by linarith
  have hU := @ae_mixedGaussian_low_velocity_norm s e k (k + 2 * m₀) (e + 2 * m₀) m₀
    hs₀.le (show k ≤ e by dsimp [e, d]; linarith) he hk₁ G g hG
  have hEq := @mixedPolynomial_low_squareComponent s γ k m₀ hs₀.le hγ.le F
  have hNg : 0 ≤ lowerBackgroundBound 0 hk₁ * ‖g.val‖ :=
    mul_nonneg (lowerBackgroundBound_pos 0 hk₁).le (norm_nonneg _)
  let Y := realVelocityInclusion (t := s) (v := d) (w := k) hs₀.le
    (show k ≤ d by dsimp [d]; linarith)
  have hNorm : ‖Y.compLpL 2 μ f‖ = ‖f₀‖ :=
    congrArg norm hEq
  have hBound := hb f h u hNg hU
  let b : ℝ := lowerBackgroundBound 0 hk₁ * ‖g.val‖ * ‖f‖
  have hRight := congrArg (fun z : ℝ => C * (‖u‖ * z + b) * ‖h‖) hNorm
  exact hBound.trans_eq hRight

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Identify the zeroth mixed pairing with the Fourier expression used in
the forward collision form. -/
theorem mixedCollision_zeroth_component_eq_fourier {K : CollisionKernel 3}
    {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hk : 0 ≤ k)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (Q : RealWeightedCollisionForm K s γ k) :
    let d := k + γ / 2
    let e := d + 2 * s
    let hd : d ≤ derivativeWeight m₀ d none := by simp [derivativeWeight, SpatialDerivative.order]
    let he : e ≤ e + 2 * (m₀ : ℝ) - 2 * m₀ := by linarith
    let J := realVelocityInclusion (t := s) (v := d) (w := d) hs₀.le le_rfl
    ∀ (F H : Y[s, m₀, d]) (G : Y[s, m₀, e + 2 * m₀])
      (A C D : Finset Modes) (f g h : Modes → S),
      HasSchwartzTopCoeffs F.val f → HasSchwartzTopCoeffs G.val g →
      HasSchwartzTopCoeffs H.val h →
      (∀ n ∉ A, f n = 0) → (∀ n ∉ C, g n = 0) → (∀ n ∉ D, h n = 0) →
      let F₀ := forwardSquareComponent le_rfl none hd F
      let H₀ := forwardSquareComponent le_rfl none hd H
      let G₀ := forwardBoundedComponent le_rfl he G
      (∫ x, Q.pairing (J (F₀ x)) (G₀ x) (H₀ x) ∂μ) =
        ∑ n ∈ A, ∑ m ∈ C with n + m ∈ D,
          weightedCollisionFourierTest K k (f n) (g m) (h (n + m)) := by
  intro d e hd he J F H G A C D f g h hF hG hH hf hg hh F₀ H₀ G₀
  let F₁ := forwardSquareComponent hs₀.le none hd F
  let R (A : Finset Modes) (φ : Modes → S) (x : Position) :=
    (finiteSchwartzField A φ x).postcompCLM Complex.reCLM
  have hf₀ : ∀ᵐ x ∂μ, F₀ x = WeightedBesselPotentialSpace.ofRealSchwartzₗ s d (R A f x) := by
    simpa only [F₀, R, SpatialDerivative.symbol, one_smul] using
      ae_forwardSquareComponent_ofSchwartz le_rfl none hd F A hF hf
  have hf₁ : ∀ᵐ x ∂μ, F₁ x = WeightedBesselPotentialSpace.ofRealSchwartzₗ 0 d (R A f x) := by
    simpa only [F₁, R, SpatialDerivative.symbol, one_smul] using
      ae_forwardSquareComponent_ofSchwartz hs₀.le none hd F A hF hf
  have hh₀ : ∀ᵐ x ∂μ, H₀ x = WeightedBesselPotentialSpace.ofRealSchwartzₗ s d (R D h x) := by
    simpa only [H₀, R, SpatialDerivative.symbol, one_smul] using
      ae_forwardSquareComponent_ofSchwartz le_rfl none hd H D hH hh
  have hg₀ := ae_forwardBoundedComponent_ofSchwartz le_rfl he G C hG hg
  have hReal := (F.val.ae_real_finiteSchwartzField F.property none A hF hf).and
    ((G.val.ae_real_finiteSchwartzField G.property none C hG hg).and
      (H.val.ae_real_finiteSchwartzField H.property none D hH hh))
  have heq : ∀ᵐ x ∂μ, J (F₀ x) = F₁ x := by
    filter_upwards [hf₀, hf₁] with x hx hy
    exact (congrArg J hx).trans ((realVelocityInclusion_of_schwartz hs₀.le le_rfl _).trans hy.symm)
  have hConv := integral_realWeightedCollision_finite_modes
    hK hfwd hs₀ hs hγ hk hkin Q F₁ G₀ H₀ A C D f g h hf₁ hg₀ hh₀
      (by simpa only [SpatialDerivative.symbol, one_smul] using hReal)
  exact (integral_congr_ae (heq.mono fun x hx =>
    congrArg (fun u => Q.pairing u (G₀ x) (H₀ x)) hx)).trans hConv

end KineticTheory.Boltzmann.AMSY

