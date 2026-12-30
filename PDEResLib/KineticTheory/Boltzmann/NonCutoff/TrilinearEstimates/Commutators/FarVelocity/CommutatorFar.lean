import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.Estimate.CommutatorAngularCancellation
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.FarVelocity.CommutatorGaussianDifference
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.FarVelocity.CommutatorTestDifference

/-! # AMUXY JFA 2012 §3.4, assembly of the far-velocity gain commutator -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal SchwartzMap RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Ω" => sphere (0 : V) 1
local notation "Z" => (V × V) × Ω
local notation "M" => stdMaxwellian 3

/-- The collisions with relative speed larger than `1`. -/
private def AMUXY.JFA.farVelocities : Set Z := {x | 1 < ‖x.1.1 - x.1.2‖}

/-- The set of collisions with large relative speed is measurable. -/
private theorem AMUXY.JFA.farVelocities_measurable : MeasurableSet farVelocities :=
  measurableSet_lt measurable_const (by fun_prop)

/-- The root of the weighted velocity energy is a weighted `L²` norm. -/
private theorem AMUXY.JFA.root_weightedVelocityEnergy (p : ℝ) {f : V → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    weightedVelocityEnergy (2 * p) f ^ (1 / 2 : ℝ) =
      eLpNorm (fun v ↦ bracket v ^ p * f v) 2 volume :=
  (eLpNorm_two_bracket_mul_eq p hf).symm

/-- The root of the weighted velocity energy increases with the weight. -/
private theorem AMUXY.JFA.root_weightedVelocityEnergy_mono (f : V → ℝ) {a b : ℝ} (hab : a ≤ b) :
    weightedVelocityEnergy a f ^ (1 / 2 : ℝ) ≤ weightedVelocityEnergy b f ^ (1 / 2 : ℝ) := by
  refine ENNReal.rpow_le_rpow (lintegral_mono fun v ↦ ENNReal.ofReal_le_ofReal ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_right (bracket_rpow_mono hab) (sq_nonneg _)

/-- The angular term for large relative velocities, with the angular integral carried out first. -/
private theorem AMUXY.JFA.integral_far_angularTerm {J : CollisionKernel 3} {γ ℓ ρ : ℝ}
    (hk : Measurable J.kin) (hb : Measurable J.ang) (hkin : ∀ r ≥ 0, J.kin r = r ^ γ)
    (f g h : V → ℝ)
    (hi : IntegrableOn (fun x : Z ↦ M x.1.2 ^ ρ *
      (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) *
      f x.1.2 * g x.1.1 * h x.1.1) farVelocities J.collisionMeasure) :
    (∫ x : Z in farVelocities, M x.1.2 ^ ρ *
      (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) *
      f x.1.2 * g x.1.1 * h x.1.1 ∂J.collisionMeasure) =
    ∫ v : V, ∫ u in {u : V | 1 < ‖v - u‖}, ‖v - u‖ ^ γ * M u ^ ρ * f u * g v * h v *
      (∫ σ : Ω, J.ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) *
        (bracket (postVel v u σ) ^ ℓ - bracket v ^ ℓ) ∂sphereMeasure 3) := by
  let Y (x : Z) := M x.1.2 ^ ρ *
    (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) *
    f x.1.2 * g x.1.1 * h x.1.1
  let F (x : Z) := J.B (x.1.1 - x.1.2) x.2 • farVelocities.indicator Y x
  have hF : Integrable F (((volume : Measure V).prod volume).prod (sphereMeasure 3)) :=
    (integrable_collisionMeasure_iff J hk hb).mp (hi.integrable_indicator farVelocities_measurable)
  change (∫ x in farVelocities, Y x ∂J.collisionMeasure) = _
  rw [← integral_indicator farVelocities_measurable, integral_collisionMeasure J hk hb]
  change (∫ x, F x ∂_) = _
  rw [integral_prod _ hF, integral_prod _ hF.integral_prod_left]
  congr with v
  rw [← integral_indicator (measurableSet_lt measurable_const (by fun_prop))]
  congr with u
  by_cases hu : 1 < ‖v - u‖
  · rw [indicator_of_mem (show u ∈ {u : V | 1 < ‖v - u‖} from hu), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
    simp only [F, Y, CollisionKernel.B, hkin _ (norm_nonneg _), smul_eq_mul,
      indicator_of_mem (show ((v, u), σ) ∈ farVelocities from hu)]
    ring
  · rw [indicator_of_notMem (show u ∉ {u : V | 1 < ‖v - u‖} from hu)]
    have hz (σ : Ω) : F ((v, u), σ) = 0 := by
      simp only [F, indicator_of_notMem (show ((v, u), σ) ∉ farVelocities from hu), smul_zero]
    simp_rw [hz, integral_zero]

/-- The commutator for large relative velocities splits into a test difference, a Gaussian
difference and an angular term. -/
private theorem AMUXY.JFA.cutoff_far_commutator_components {J : CollisionKernel 3}
    (ℓ : ℝ) (m₀ f g h : V → ℝ) :
    let m := J.collisionMeasure.restrict farVelocities
    let Δ (x : Z) := bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ
    let q (x : Z) := m₀ (postVelStar x.1.1 x.1.2 x.2)
    let q₀ (x : Z) := m₀ x.1.2
    let X (x : Z) := q x * Δ x * f x.1.2 * g x.1.1 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1)
    let Y (x : Z) := (q x - q₀ x) * Δ x * f x.1.2 * g x.1.1 * h x.1.1
    let Z₀ (x : Z) := q₀ x * Δ x * f x.1.2 * g x.1.1 * h x.1.1
    let W (x : Z) := f x.1.2 * g x.1.1 * m₀ (collisionPair x).2.2 * h (collisionPair x).2.1 * Δ x
    Integrable W m → Integrable X m → Integrable Y m →
      Integrable Z₀ m ∧
        (∫ x, W x ∂m) = (∫ x, X x ∂m) + (∫ x, Y x ∂m) + ∫ x, Z₀ x ∂m := by
  intro m Δ q q₀ X Y Z₀ W hW hX hY
  have he (x : Z) : W x = X x + Y x + Z₀ x := by
    simp only [W, X, Y, Z₀, q, q₀, collisionPair]
    ring
  have hZ : Integrable Z₀ m := by
    refine ((hW.sub hX).sub hY).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply, he]
    ring
  refine ⟨hZ, ?_⟩
  simp_rw [he]
  rw [show (∫ x, (X x + Y x) + Z₀ x ∂m) =
      (∫ x, X x + Y x ∂m) + ∫ x, Z₀ x ∂m by
    simpa only [Pi.add_apply] using integral_add (hX.add hY) hZ, integral_add hX hY]

/-- Weighted bound for the angular term, from the bound for the iterated integral. -/
private theorem AMUXY.JFA.enorm_far_angularTerm_weighted_le {J : CollisionKernel 3} {s γ ℓ ρ : ℝ}
    (hk : Measurable J.kin) (hb : Measurable J.ang) (hkin : ∀ r ≥ 0, J.kin r = r ^ γ)
    {f g h : V → ℝ} (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hh : AEStronglyMeasurable h volume) (E : ℝ≥0∞)
    (hZ : IntegrableOn (fun x : Z ↦ M x.1.2 ^ ρ *
      (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) *
      f x.1.2 * g x.1.1 * h x.1.1) farVelocities J.collisionMeasure)
    (hCest : let β := γ + 2 * s
      let a := 2 * (ℓ - s)
      ‖∫ v : V, ∫ u in {u : V | 1 < ‖v - u‖}, ‖v - u‖ ^ γ * M u ^ ρ *
        f u * g v * h v * (∫ σ : Ω, J.ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) *
          (bracket (postVel v u σ) ^ ℓ - bracket v ^ ℓ) ∂sphereMeasure 3)‖ₑ ≤
        E * eLpNorm (fun v ↦ bracket v ^ (β / 2) * f v) 2 volume *
        eLpNorm (fun v ↦ bracket v ^ ((a + β) / 2) * g v) 2 volume *
        eLpNorm (fun v ↦ bracket v ^ (ℓ + γ - (a + β) / 2) * h v) 2 volume) :
    let β := γ + 2 * s
    let a := 2 * (ℓ - s)
    let L (b : ℝ) (f : V → ℝ) := weightedVelocityEnergy b f ^ (1 / 2 : ℝ)
    ‖∫ x : Z in farVelocities, M x.1.2 ^ ρ *
      (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) *
      f x.1.2 * g x.1.1 * h x.1.1 ∂J.collisionMeasure‖ₑ ≤
        E * L β f * L (a + β) g * L γ h := by
  intro β a L
  rw [integral_far_angularTerm (J := J) hk hb hkin f g h hZ]
  have hn (b : ℝ) {u : V → ℝ} (hu : AEStronglyMeasurable u volume) :=
    root_weightedVelocityEnergy (b / 2) hu
  simp only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hn
  simp only [L]
  rw [hn _ hf, hn _ hg, hn _ hh]
  have heq : ℓ + γ - (a + β) / 2 = γ / 2 := by unfold a β; ring
  dsimp only [a, β] at heq
  simpa only [heq] using hCest

/-- Removing a Gaussian envelope from the background in the angular
term leaves a bounded multiplier on the first input. -/
private theorem AMUXY.JFA.enorm_far_angularTerm_background_le {J : CollisionKernel 3} {s γ ℓ ρ : ℝ}
    (hk : Measurable J.kin) (hb : Measurable J.ang) (hkin : ∀ r ≥ 0, J.kin r = r ^ γ)
    {m₀ f g h : V → ℝ} (hm : Measurable m₀) (hf : Measurable f) (hg : AEStronglyMeasurable g)
    (hh : AEStronglyMeasurable h)
    {A : ℝ} (hAmp : ∀ w, |m₀ w| ≤ A * M w ^ ρ) (E : ℝ≥0∞)
    (hZ : IntegrableOn (fun x : Z ↦ m₀ x.1.2 *
      (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) *
      f x.1.2 * g x.1.1 * h x.1.1) farVelocities J.collisionMeasure)
    (hCest : ∀ {F : V → ℝ}, Measurable F →
      let β := γ + 2 * s
      let a := 2 * (ℓ - s)
      ‖∫ v : V, ∫ u in {u : V | 1 < ‖v - u‖}, ‖v - u‖ ^ γ * M u ^ ρ *
        F u * g v * h v *
        (∫ σ : Ω, J.ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) *
          (bracket (postVel v u σ) ^ ℓ - bracket v ^ ℓ) ∂sphereMeasure 3)‖ₑ ≤
        E * eLpNorm (fun v ↦ bracket v ^ (β / 2) * F v) 2 volume *
        eLpNorm (fun v ↦ bracket v ^ ((a + β) / 2) * g v) 2 volume *
        eLpNorm (fun v ↦ bracket v ^ (ℓ + γ - (a + β) / 2) * h v) 2 volume) :
    let β := γ + 2 * s
    let a := 2 * (ℓ - s)
    let L (b : ℝ) (f : V → ℝ) := weightedVelocityEnergy b f ^ (1 / 2 : ℝ)
    ‖∫ x : Z in farVelocities, m₀ x.1.2 *
      (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) *
      f x.1.2 * g x.1.1 * h x.1.1 ∂J.collisionMeasure‖ₑ ≤
        (E * ENNReal.ofReal A) * L β f * L (a + β) g * L γ h := by
  intro β a L
  let F (v : V) := (m₀ v / M v ^ ρ) * f v
  have hMp : ∀ v : V, 0 < M v ^ ρ := fun v ↦ Real.rpow_pos_of_pos (stdMaxwellian_pos v) _
  have hmeas : Measurable F := (hm.div (continuous_maxwellian.measurable.pow_const ρ)).mul hf
  have he (x : Z) : M x.1.2 ^ ρ *
      (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) *
      F x.1.2 * g x.1.1 * h x.1.1 =
        m₀ x.1.2 * (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) *
          f x.1.2 * g x.1.1 * h x.1.1 := by
    unfold F
    field_simp [(hMp x.1.2).ne']
  have hZ' := hZ.congr (ae_of_all _ fun x ↦ (he x).symm)
  simp_rw [← he]
  refine (enorm_far_angularTerm_weighted_le (s := s) (ρ := ρ) hk hb hkin
    hmeas.aestronglyMeasurable hg hh E hZ'
    (hCest hmeas)).trans ?_
  have hF : L β F ≤ ENNReal.ofReal A * L β f := by
    have hn {u : V → ℝ} (hu : AEStronglyMeasurable u volume) :=
      root_weightedVelocityEnergy (β / 2) hu
    simp only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hn
    unfold L
    rw [hn hmeas.aestronglyMeasurable, hn hf.aestronglyMeasurable]
    have hb (v : V) : |m₀ v / M v ^ ρ| ≤ A := by
      rw [abs_div, abs_of_pos (hMp v), div_le_iff₀ (hMp v)]
      exact hAmp v
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((continuous_bracket_rpow _).measurable.mul hmeas).aestronglyMeasurable
      (ae_of_all _ fun v ↦ ?_) 2
    · simp only [F, Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      rw [mul_left_comm A]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb v) (abs_nonneg _))
        (abs_nonneg _)
  change E * L β F * L (a + β) g * L γ h ≤
    (E * ENNReal.ofReal A) * L β f * L (a + β) g * L γ h
  exact (mul_le_mul_left (mul_le_mul_left (mul_le_mul_right hF E) _) _).trans_eq (by ac_rfl)

/-- The sign-dependent input bound is finite and is dominated by the sum of both branches. -/
private theorem AMUXY.JFA.far_inputBound_le_and_ne_top (β : ℝ) {a b c : ℝ≥0∞}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    let d := if 0 ≤ β then a else min b c
    d ≤ a + min b c ∧ d ≠ ⊤ := by
  intro d
  unfold d
  split_ifs
  · exact ⟨le_self_add, ha⟩
  · exact ⟨le_add_self, ne_top_of_le_ne_top hb (min_le_left _ _)⟩

/-- Bound the far-commutator input contribution in the collision measure. -/
private theorem AMUXY.JFA.farCommutator_input_square_le :
    ∀ {K : CollisionKernel 3} {s γ : ℝ},
      IsPowerLawNonCutoff K s γ →
        ∀ (ℓ : ℝ) (m₀ : V → ℝ) {ρ A₀ : ℝ},
          0 ≤ A₀ →
            (∀ (v : V), |m₀ v| ≤ A₀ * M v ^ ρ) →
              let β := γ + 2 * s;
              let a := 2 * (ℓ - s);
              let L := fun b f ↦ weightedVelocityEnergy b f ^ (1 / 2 : ℝ);
              ∀ (A : ℝ≥0∞),
                (∀ (f g h : 𝓢(V, ℝ)),
                    ∫⁻ (x : (V × V) × ↑(sphere 0 1)),
                        ‖M (postVelStar x.1.1 x.1.2 ↑x.2) ^ ρ *
                                  (bracket (postVel x.1.1 x.1.2 ↑x.2) ^ ℓ - bracket x.1.1 ^ ℓ) *
                                f x.1.2 *
                              g x.1.1 *
                            (h (postVel x.1.1 x.1.2 ↑x.2) - h x.1.1)‖ₑ ∂(K.regularizedPower
                              γ).collisionMeasure ≤
                      (A *
                          if 0 ≤ γ + 2 * s then
                            (fun b f ↦ weightedVelocityEnergy b f ^ (1 / 2 : ℝ)) (γ + 2 * s) ⇑f *
                              (fun b f ↦ weightedVelocityEnergy b f ^ (1 / 2 :
                                ℝ)) (2 * (ℓ - s) + (γ
                                + 2 * s)) ⇑g
                          else
                            min
                              ((fun b f ↦ weightedVelocityEnergy b f ^ (1 / 2 : ℝ)) 0 ⇑f *
                                (fun b f ↦ weightedVelocityEnergy b f ^ (1 / 2 : ℝ)) (2 * (ℓ - s) +
                                  (γ + 2 * s)) ⇑g)
                              ((fun b f ↦ weightedVelocityEnergy b f ^ (1 / 2 :
                                ℝ)) (γ + 2 * s) ⇑f *
                                (fun b f ↦ weightedVelocityEnergy b f ^ (1 / 2 : ℝ)) (2 * (ℓ - s))
                                  ⇑g)) *
                        nonIsotropicEnergy K (h : V → ℝ) ^ (1 / 2 : ℝ)) →
                  let U := ENNReal.ofReal (2 ^ |γ|) * ENNReal.ofReal A₀ * A;
                  ∀ {ε : ℝ} (f g h : 𝓢(V, ℝ)),
                    let J := K.angularTruncation ε;
                    let m := J.collisionMeasure.restrict farVelocities;
                    let Δ := fun x ↦ bracket (postVel x.1.1 x.1.2 ↑x.2) ^ ℓ - bracket x.1.1 ^ ℓ;
                    let q := fun x ↦ m₀ (postVelStar x.1.1 x.1.2 ↑x.2);
                    let X := fun x ↦ q x * Δ x * f x.1.2 * g x.1.1 * (h (postVel x.1.1 x.1.2
                      ↑x.2) - h x.1.1);
                    let G := if 0 ≤ β then L β ⇑f * L (a + β) ⇑g else min (L 0 ⇑f * L (a + β) ⇑g)
                      (L β ⇑f * L a ⇑g);
                    let H := nonIsotropicEnergy K (h : V → ℝ) ^ (1 / 2 : ℝ);
                    m ≤ K.collisionMeasure.restrict farVelocities →
                      Measurable X → ∫⁻ (x : (V × V) × ↑(sphere 0 1)), ‖X x‖ₑ ∂m ≤ U * G * H := by
  intro K s γ hK ℓ m₀ ρ A₀ hA₀ hAmp β a L A hAest U ε f g h J m Δ q X G H hm hXmeas
  refine (lintegral_mono' hm le_rfl).trans
    ((hK.lintegral_far_le_regularized hXmeas.eNorm).trans ?_)
  let J₀ := K.regularizedPower γ
  let P (x : Z) := M (postVelStar x.1.1 x.1.2 x.2) ^ ρ * Δ x *
    f x.1.2 * g x.1.1 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1)
  have hP (x : Z) : ‖X x‖ₑ ≤ ENNReal.ofReal A₀ * ‖P x‖ₑ := by
    simp only [X, q, P, eNorm_mul]
    have ha := ENNReal.ofReal_le_ofReal (hAmp (postVelStar x.1.1 x.1.2 x.2))
    rw [← Real.norm_eq_abs, ofReal_norm, ENNReal.ofReal_mul hA₀] at ha
    rw [Real.eNorm_of_nonneg
      (Real.rpow_nonneg (stdMaxwellian_pos (postVelStar x.1.1 x.1.2 x.2)).le ρ)]
    exact (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left ha _) _) _) _)
      |>.trans_eq (by ac_rfl)
  have hP' : (∫⁻ x, ‖P x‖ₑ ∂J₀.collisionMeasure) ≤ A * G * H := hAest f g h
  have ht : (∫⁻ x, ‖X x‖ₑ ∂J₀.collisionMeasure) ≤ ENNReal.ofReal A₀ * (A * G * H) := by
    refine (lintegral_mono hP).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right hP' _
  exact (mul_le_mul_right ht _).trans_eq (by unfold U; ac_rfl)

/-- The far cutoff weight commutator for a background with a Gaussian
bound and a Gaussian-localized increment. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_far_cutoff_background_commutator_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (m₀ : V → ℝ) (hm₀ : Measurable m₀)
    {ρ A₀ B₀ : ℝ} (hρ : 0 < ρ) (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀)
    (hAmp : ∀ v : V, |m₀ v| ≤ A₀ * M v ^ ρ)
    (hDiff : ∀ v w : V, (m₀ v - m₀ w) ^ 2 ≤
      B₀ * min (‖v - w‖ ^ 2) 1 * (M v ^ (1 / 2 : ℝ) + M w ^ (1 / 2 : ℝ)))
    (hIntegrable : ∀ {ε : ℝ}, 0 < ε → ∀ f g h : S,
      IntegrableOn (fun x : Z ↦ f x.1.2 * g x.1.1 * m₀ (collisionPair x).2.2 *
        h (collisionPair x).2.1 * (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ))
        farVelocities (K.angularTruncation ε).collisionMeasure) :
    let β := γ + 2 * s
    let a := 2 * (ℓ - s)
    let L (b : ℝ) (f : V → ℝ) := weightedVelocityEnergy b f ^ (1 / 2 : ℝ)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ (f g h : S), nonIsotropicEnergy K h ≠ ⊤ →
      ‖∫ x : Z in {x | 1 < ‖x.1.1 - x.1.2‖},
        f x.1.2 * g x.1.1 * m₀ (collisionPair x).2.2 * h (collisionPair x).2.1 *
        (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ)
        ∂(K.angularTruncation ε).collisionMeasure‖ₑ ≤
      D * (L β f * L (a + β) g + min (L 0 f * L (a + β) g) (L β f * L a g)) *
        nonIsotropicEnergy K h ^ (1 / 2 : ℝ) := by
  intro β a L
  obtain ⟨R, hR, hk, hkin, _, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨A, hA, hAest⟩ :=
    hK.exists_lintegral_regularized_commutator_testDifference_le_of_power ℓ hℓ hρ
  obtain ⟨B, hB, hBest⟩ :=
    hK.exists_lintegral_far_background_commutatorDifference_le ℓ hℓ m₀ hB₀ hDiff
  obtain ⟨C, hC⟩ := hR.exists_angular_tail_bound
  obtain ⟨E, hE, hCest⟩ := exists_enorm_far_cutoff_commutator_angularTerm_le
    hC hR.forward_supported hR.s_lt_one γ ℓ (β / 2) ((a + β) / 2) hρ
  obtain ⟨F, hF, htest⟩ := hK.exists_weightedVelocityEnergy_le
  let U := ENNReal.ofReal ((2 : ℝ) ^ |γ|) * ENNReal.ofReal A₀ * A
  let D := U + B * F ^ (1 / 2 : ℝ) + E * ENNReal.ofReal A₀ * F ^ (1 / 2 : ℝ)
  refine ⟨D, by unfold D U; finiteness, fun {ε} hε f g h hhE ↦ ?_⟩
  let J := K.angularTruncation ε
  let Q := R.angularTruncation ε
  have hQJ : Q.collisionMeasure = J.collisionMeasure :=
    collisionMeasure_congr_kin_of_pos
      (fun r hr ↦ (hkin r hr.le).trans (hK.kinetic_power r hr).symm)
      (by simp only [Q, J, CollisionKernel.angularTruncation, hAng])
  let m := J.collisionMeasure.restrict farVelocities
  let Δ (x : Z) := bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ
  let q (x : Z) := m₀ (postVelStar x.1.1 x.1.2 x.2)
  let q₀ (x : Z) := m₀ x.1.2
  let X (x : Z) := q x * Δ x * f x.1.2 * g x.1.1 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1)
  let Y (x : Z) := (q x - q₀ x) * Δ x * f x.1.2 * g x.1.1 * h x.1.1
  let Z₀ (x : Z) := q₀ x * Δ x * f x.1.2 * g x.1.1 * h x.1.1
  let W (x : Z) := f x.1.2 * g x.1.1 * m₀ (collisionPair x).2.2 * h (collisionPair x).2.1 * Δ x
  let G := if 0 ≤ β then L β f * L (a + β) g else min (L 0 f * L (a + β) g) (L β f * L a g)
  let H := nonIsotropicEnergy K h ^ (1 / 2 : ℝ)
  let T := L β f * L (a + β) g + min (L 0 f * L (a + β) g) (L β f * L a g)
  have hHr : H ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hhE
  have hL (u : S) (p : ℝ) : L p u ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (weightedVelocityEnergy_ne_top_ofSchwartz p u)
  have ⟨hGT, hG⟩ : G ≤ T ∧ G ≠ ⊤ :=
    far_inputBound_le_and_ne_top β (ENNReal.mul_ne_top (hL _ _) (hL _ _))
      (ENNReal.mul_ne_top (hL _ _) (hL _ _))
  have hm : m ≤ K.collisionMeasure.restrict farVelocities :=
    Measure.restrict_mono (subset_refl _) (collisionMeasure_angularTruncation_le K ε)
  have hΔ : Measurable Δ := by unfold Δ; simp_rw [bracket_rpow_eq]; fun_prop
  have hq : Measurable q := hm₀.comp (by fun_prop)
  have hq₀ : Measurable q₀ := hm₀.comp measurable_fst.snd
  have hf : Measurable (fun x : Z ↦ f x.1.2) := f.continuous.measurable.comp measurable_fst.snd
  have hg : Measurable (fun x : Z ↦ g x.1.1) := g.continuous.measurable.comp measurable_fst.fst
  have hh : Measurable (fun x : Z ↦ h x.1.1) := h.continuous.measurable.comp measurable_fst.fst
  have hh' : Measurable (fun x : Z ↦ h (postVel x.1.1 x.1.2 x.2)) :=
    h.continuous.measurable.comp (by fun_prop)
  have hXmeas : Measurable X := ((((hq.mul hΔ).mul hf).mul hg).mul (hh'.sub hh))
  have hYmeas : Measurable Y := ((((hq.sub hq₀).mul hΔ).mul hf).mul hg).mul hh
  have hXest : (∫⁻ x, ‖X x‖ₑ ∂m) ≤ U * G * H := by
    exact @farCommutator_input_square_le K s γ hK ℓ m₀ ρ A₀ hA₀ hAmp A hAest ε f g h hm hXmeas
  have hYest : (∫⁻ x, ‖Y x‖ₑ ∂m) ≤ B * G * L β h :=
    (lintegral_mono' hm le_rfl).trans (hBest f.continuous.measurable
      g.continuous.measurable h.continuous.measurable)
  have hX : Integrable X m := ⟨hXmeas.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2
    (hXest.trans_lt (lt_top_iff_ne_top.2 (by unfold U; finiteness)))⟩
  have hY : Integrable Y m := ⟨hYmeas.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2
    (hYest.trans_lt (lt_top_iff_ne_top.2
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hG) (hL h β))))⟩
  obtain ⟨hZ, he⟩ := cutoff_far_commutator_components (J := J) ℓ m₀ f g h
    (hIntegrable hε f g h) hX hY
  have hCbound : ‖∫ x, Z₀ x ∂m‖ₑ ≤ (E * ENNReal.ofReal A₀) * L β f * L (a + β) g * L γ h := by
    have hZ' : IntegrableOn Z₀ farVelocities Q.collisionMeasure := by
      simpa only [hQJ, IntegrableOn, m] using hZ
    change ‖∫ x in farVelocities, Z₀ x ∂J.collisionMeasure‖ₑ ≤ _
    rw [← hQJ]
    exact enorm_far_angularTerm_background_le (J := Q) (s := s) (ρ := ρ) hk
      (R.measurable_angularTruncation_ang hR.measurable_angular ε) hkin hm₀ f.continuous.measurable
      g.continuous.measurable.aestronglyMeasurable h.continuous.measurable.aestronglyMeasurable hAmp
          E hZ' (fun {F'} hF' ↦ by
        have hweight (p : ℝ) {v : V → ℝ} (hv : Measurable v) :
            AEStronglyMeasurable (fun x ↦ bracket x ^ p * v x) volume :=
          ((contDiff_bracket_rpow (E := V) p).continuous.measurable.mul hv).aestronglyMeasurable
        dsimp only
        exact hCest hε hF' g.continuous.measurable h.continuous.measurable)
  have hH : L β h ≤ F ^ (1 / 2 : ℝ) * H := by
    simpa only [L, H, β, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      using ENNReal.rpow_le_rpow (htest h.continuous.measurable) (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hbX := (eNorm_integral_le_lintegral_eNorm _).trans
    (hXest.trans (mul_le_mul' (mul_le_mul' le_rfl hGT) le_rfl))
  have hbY := (eNorm_integral_le_lintegral_eNorm _).trans
    (hYest.trans (mul_le_mul' (mul_le_mul' le_rfl hGT) hH))
  have hbZ := hCbound.trans (mul_le_mul'
    (show (E * ENNReal.ofReal A₀) * L β f * L (a + β) g ≤ (E * ENNReal.ofReal A₀) * T from by
      rw [mul_assoc]
      exact mul_le_mul' le_rfl le_self_add)
    ((root_weightedVelocityEnergy_mono h (by unfold β; linarith [hK.s_pos])).trans hH))
  change ‖∫ x, W x ∂m‖ₑ ≤ D * T * H
  rw [he]
  refine ((eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans
    (add_le_add hbX hbY)) hbZ)).trans_eq ?_
  unfold D T
  simp only [add_mul]
  ac_rfl

/-- AMUXY JFA 2012, Proposition 3.13 and Corollary 3.15, the far
contribution to the cutoff commutator, uniformly in the angular cutoff. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_far_cutoff_weightCommutator_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    let β := γ + 2 * s
    let a := 2 * (ℓ - s)
    let L (b : ℝ) (f : V → ℝ) := weightedVelocityEnergy b f ^ (1 / 2 : ℝ)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ (f g h : S), nonIsotropicEnergy K h ≠ ⊤ →
      ‖∫ x : Z in {x | 1 < ‖x.1.1 - x.1.2‖},
        f x.1.2 * g x.1.1 * perturbationTest h (collisionPair x).2 *
        (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ)
        ∂(K.angularTruncation ε).collisionMeasure‖ₑ ≤
      D * (L β f * L (a + β) g + min (L 0 f * L (a + β) g) (L β f * L a g)) *
        nonIsotropicEnergy K h ^ (1 / 2 : ℝ) := by
  obtain ⟨B, hB, hDiff⟩ := exists_stdMaxwellian_rpow_sub_sq_le_min (d := 3)
    (a := 1 / 2) (by norm_num)
  let m₀ (v : V) := M v ^ (1 / 2 : ℝ)
  have hm : Measurable m₀ := continuous_maxwellian.measurable.pow_const _
  have hAmp (v : V) : |m₀ v| ≤ 1 * M v ^ (1 / 2 : ℝ) := by
    rw [abs_of_nonneg (Real.rpow_nonneg (stdMaxwellian_pos v).le _), one_mul]
  obtain ⟨D, hD, hD'⟩ := hK.exists_enorm_far_cutoff_background_commutator_le ℓ hℓ m₀ hm
    (by norm_num) zero_le_one hB hAmp (fun a b ↦ hDiff b a) (fun {ε} hε f g h ↦ by
      simpa only [m₀, perturbationTest, Real.sqrt_eq_rpow, mul_assoc] using
        (hK.integrable_and_eq_cutoff_weightCommutator hε ℓ f g h).1.integrableOn (s :=
          farVelocities))
  refine ⟨D, hD, fun {ε} hε f g h hhE ↦ ?_⟩
  simpa only [m₀, perturbationTest, Real.sqrt_eq_rpow, mul_assoc] using hD' hε f g h hhE

end KineticTheory.Boltzmann
