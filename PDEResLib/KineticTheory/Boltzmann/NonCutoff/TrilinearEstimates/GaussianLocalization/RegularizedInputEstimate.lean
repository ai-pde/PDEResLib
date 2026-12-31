import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.GaussianRedistribution
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicSobolev
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.ScaledGaussianMoment

/-!
# Regularized input estimate for the perturbative collision pairing

The input-side energy estimate in AMUXY JFA (2012), §3.1–§3.3.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal FourierTransform SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- Local notation for `((V × V) × sphere (0 : V) 1)`. -/
local notation "Z" => ((V × V) × sphere (0 : V) 1)

/-- The standard Maxwellian in dimension three. -/
local notation "M" => stdMaxwellian 3

/-- `fun v ↦ f v ^ 2` is integrable. -/
private theorem integrable_sq_schwartz (f : 𝓢(V, ℝ)) : Integrable (fun v ↦ f v ^ 2) := by
  simpa only [Real.norm_eq_abs, sq_abs] using (f.memLp 2 two_ne_zero volume).integrable_norm_pow
    two_ne_zero

/-- `𝓕 (fun v ↦ (f v : ℂ))` is integrable. -/
private theorem integrable_fourier_ofReal_schwartz (f : 𝓢(V, ℝ)) :
    Integrable (𝓕 (fun v ↦ (f v : ℂ))) := by
  let F := f.postcompCLM Complex.ofRealCLM
  rw [show (fun v ↦ (f v : ℂ)) = (F : V → ℂ) from rfl, ← SchwartzMap.fourier_coe]
  exact (𝓕 F : 𝓢(V, ℂ)).integrable

/-- The squared input difference splits into a difference of `f`, a difference of `g` and a Gaussian
remainder. -/
private theorem regularizedInput_decomposition (R : CollisionKernel 3) {τ : ℝ}
    (f g : 𝓢(V, ℝ)) :
    let F (v : V) := M v ^ (τ / 4) * f v
    (∫⁻ x : Z, ENNReal.ofReal (M x.1.2 ^ τ *
      perturbationInputDifference f g (collisionPair x) ^ 2) ∂ R.collisionMeasure) ≤
      3 * ((∫⁻ x : Z, ENNReal.ofReal (M x.1.2 ^ (τ / 2) *
        ((F (postVelStar x.1.1 x.1.2 x.2) - F x.1.2) * g x.1.1) ^ 2) ∂ R.collisionMeasure) +
      (∫⁻ x : Z, ENNReal.ofReal (M x.1.2 ^ (τ / 2) *
        (F (postVelStar x.1.1 x.1.2 x.2) * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1)) ^ 2)
        ∂ R.collisionMeasure) +
      (∫⁻ x : Z, ENNReal.ofReal (M x.1.2 ^ (τ / 2) *
        ((M x.1.2 ^ (τ / 4) - M (postVelStar x.1.1 x.1.2 x.2) ^ (τ / 4)) *
          f (postVelStar x.1.1 x.1.2 x.2) * g (postVel x.1.1 x.1.2 x.2)) ^ 2)
        ∂ R.collisionMeasure)) := by
  dsimp only
  let m (v : V) := M v ^ (τ / 2)
  let q (v : V) := M v ^ (τ / 4)
  have hm : Measurable m :=
    (continuous_maxwellian.rpow_const (fun v ↦ Or.inl (stdMaxwellian_pos v).ne')).measurable
  have hq : Measurable q :=
    (continuous_maxwellian.rpow_const (fun v ↦ Or.inl (stdMaxwellian_pos v).ne')).measurable
  have hq₂ (v : V) : q v ^ 2 = m v := by
    unfold q m
    rw [← Real.rpow_natCast, ← Real.rpow_mul (stdMaxwellian_pos _).le]
    congr 1
    norm_num
    ring
  have hm₂ (v : V) : m v ^ 2 = M v ^ τ := by
    unfold m
    rw [← Real.rpow_natCast, ← Real.rpow_mul (stdMaxwellian_pos _).le]
    congr 1
    norm_num
  have hsplit := lintegral_weighted_perturbationInputDifference_sq_le R
    (w := fun _ ↦ 1) measurable_const (fun _ _ ↦ zero_le_one) hq hm hq₂
    f.continuous.measurable g.continuous.measurable
  dsimp only at hsplit
  simp only [one_mul, hm₂] at hsplit
  dsimp only [q, m] at hsplit
  exact hsplit

/-- Bound for the Gaussian remainder of the input difference. -/
private theorem exists_regularizedInput_gaussian_remainder {K : CollisionKernel 3}
    {s γ τ : ℝ} {C : ℝ≥0} (hC : HasAngularTailBound K s C) (hs : 0 ≤ s) (hs' : s < 1)
    (hτ : 0 < τ) (weighted : Bool) (hrange : weighted = true → -3 * s ≤ γ) :
    let β := γ + 2 * s
    let R := K.regularizedPower γ
    let L (b : ℝ) (f : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    let Extra (f g : V → ℝ) :=
      if weighted then 0 else min (L 0 f * L β g) (L β f * L 0 g)
    let Third (f g : V → ℝ) :=
      if weighted = true ∨ 0 ≤ β then L β f * L β g else Extra f g
    ∃ J : ℝ≥0∞, J ≠ ⊤ ∧ ∀ {f g : V → ℝ}, Measurable f → Measurable g →
      (∫⁻ x : Z, ENNReal.ofReal (M x.1.2 ^ (τ / 2) *
        ((M x.1.2 ^ (τ / 4) - M (postVelStar x.1.1 x.1.2 x.2) ^ (τ / 4)) *
          f (postVelStar x.1.1 x.1.2 x.2) * g (postVel x.1.1 x.1.2 x.2)) ^ 2)
          ∂ R.collisionMeasure) ≤ J * Third f g := by
  intro β R L Extra Third
  cases hw : weighted
  · simpa only [Third, Extra, hw, Bool.false_eq_true, false_or, Bool.false_eq_true,
      ite_false] using hC.exists_lintegral_regularized_maxwellian_rpow_difference_le
        (by decide) hs hs' γ (ρ := τ / 2) (a := τ / 4) (by positivity) (by positivity)
  · simpa only [Third, hw, true_or, ite_true] using
      hC.exists_lintegral_regularized_maxwellian_rpow_difference_le_weighted
        (by decide) hs hs' (hrange hw) (ρ := τ / 2) (a := τ / 4)
        (by positivity) (by positivity)

/-- The bound for the Gaussian remainder is absorbed by the non-isotropic energies. -/
private theorem regularizedInput_absorb_gaussian_remainder {s γ : ℝ}
    {f g : V → ℝ} {K : CollisionKernel 3} {E J : ℝ≥0∞} {weighted : Bool}
    (hg : (∫⁻ v, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)) ≤ E * nonIsotropicEnergy K g) :
    let β := γ + 2 * s
    let L (b : ℝ) (f : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    let Min := if weighted then 0 else min (L 0 f * L β g) (L β f * L 0 g)
    let Third := if weighted = true ∨ 0 ≤ β then L β f * L β g else Min
    J * Third ≤ (J * (1 + E)) * (L β f * nonIsotropicEnergy K g + L β g *
      nonIsotropicEnergy K f + Min) := by
  intro β L Min Third
  have hle : Third ≤ (1 + E) * (L β f * nonIsotropicEnergy K g +
      L β g * nonIsotropicEnergy K f + Min) := by
    unfold Third
    split_ifs
    · refine (mul_le_mul_right hg (L β f)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul' le_add_self (le_add_right (le_add_right le_rfl))
    · exact le_mul_of_one_le_of_le le_self_add le_add_self
  exact (mul_le_mul_right hle J).trans_eq (by rw [mul_assoc])

/-- Prove the common squared input bound with the two-weight option when `γ ≥ -3 * s`. -/
private theorem exists_regularizedInput_first_bound
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hkm : Measurable K.kin) (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ ↦ θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) {τ : ℝ} (hτ : 0 < τ) :
    let β := γ + 2 * s
    let L (b : ℝ) (f : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f g : 𝓢(V, ℝ),
      let F (v : V) := M v ^ (τ / 4) * f v
      (∫⁻ x : Z, ENNReal.ofReal (M x.1.2 ^ (τ / 2) *
        ((F (postVelStar x.1.1 x.1.2 x.2) - F x.1.2) * g x.1.1) ^ 2)
        ∂(K.regularizedPower γ).collisionMeasure) ≤ D * (L β g * nonIsotropicEnergy K f) := by
  let β := γ + 2 * s
  let L (b : ℝ) (f : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
  let T := K.regularizedPower 0
  obtain ⟨C, hC, a, ha, haπ, c, hc, hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  let t := min a (Real.pi / 2)
  have ht : 0 < t := lt_min ha (by positivity)
  have htπ : t ≤ Real.pi / 2 := min_le_right _ _
  have hlow (θ : ℝ) (hθ : θ ∈ Ioc 0 t) :
      c * θ ^ (-1 - 2 * s) ≤ Real.sin θ ^ (3 - 2 : ℕ) * K.ang (Real.cos θ) :=
    hlo θ ⟨hθ.1, hθ.2.trans (min_le_left _ _)⟩
  obtain ⟨A, hA, hfirst⟩ := hC.exists_lintegral_regularized_postVelStar_difference_le
    (by decide) hs hs' hfwd ht htπ hc hlow γ (ρ := τ / 2) (by positivity)
  obtain ⟨Q, hQ, hloc⟩ := exists_nonIsotropicEnergy_regularizedZero_mul_maxwellianPower_le
    K hs hs' hγ hb₀ hfwd hb hmass hkm hk hasymp (τ / 4) (by positivity)
  let D₁ := A * Q
  refine ⟨D₁, by unfold D₁; finiteness, fun f g ↦ ?_⟩
  let F₀ := stdMaxwellianPowerSchwartz 3 (τ / 4) (by positivity)
  let F := (SchwartzMap.smulLeftCLM ℂ (F₀ : V → ℂ)
    (f.postcompCLM Complex.ofRealCLM)).postcompCLM Complex.reCLM
  have hF (v : V) : F v = M v ^ (τ / 4) * f v := by
    unfold F F₀
    rw [SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
      SchwartzMap.smulLeftCLM_apply_apply (stdMaxwellianPowerSchwartz 3 (τ / 4)
        (by positivity)).hasTemperateGrowth, stdMaxwellianPowerSchwartz_apply, smul_eq_mul]
    change (((M v ^ (τ / 4) : ℝ) : ℂ) * (f v : ℂ)).re = _
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  let w (v : V) := bracket v ^ (γ / 2)
  let G : 𝓢(V, ℝ) := SchwartzMap.smulLeftCLM ℝ w g
  have hw : w.HasTemperateGrowth := by unfold w; simp_rw [bracket_rpow_eq]; fun_prop
  have hG (v : V) : G v = bracket v ^ (γ / 2) * g v :=
    SchwartzMap.smulLeftCLM_apply_apply hw g v
  let Ef := nonIsotropicEnergy K f
  let Gw := L β g
  have h₁ := hfirst F.continuous F.integrable (integrable_sq_schwartz F)
    (integrable_fourier_ofReal_schwartz F) g.continuous.measurable
    (by simp_rw [← hG]; exact integrable_sq_schwartz G)
  have hEf : nonIsotropicEnergy T F ≤ Q * Ef := by
    simpa only [T, Ef, funext hF] using hloc f
  have hx : (A * Gw) * (Q * Ef) = D₁ * (Gw * Ef) := by unfold D₁; ac_rfl
  have h₁' := h₁.trans ((mul_le_mul_right hEf (A * Gw)).trans_eq hx)
  simpa only [← hF, Ef, Gw, L, β, mul_pow, mul_comm, mul_left_comm, mul_assoc] using h₁'

/-- Bound for the part of the input difference with the difference of `g`. -/
private theorem exists_regularizedInput_second_bound
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ ↦ θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) {τ : ℝ} (hτ : 0 < τ) :
    let β := γ + 2 * s
    let L (b : ℝ) (f : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f g : 𝓢(V, ℝ),
      let F (v : V) := M v ^ (τ / 4) * f v
      (∫⁻ x : Z, ENNReal.ofReal (M x.1.2 ^ (τ / 2) *
        (F (postVelStar x.1.1 x.1.2 x.2) * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1)) ^ 2)
        ∂(K.regularizedPower γ).collisionMeasure) ≤ D * (L β f * nonIsotropicEnergy K g) := by
  let β := γ + 2 * s
  let L (b : ℝ) (f : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
  let T := K.regularizedPower 0
  have hkT (r : ℝ) : T.kin r = 1 := by simp [T, CollisionKernel.regularizedPower]
  obtain ⟨C, hC, a, ha, haπ, c, hc, hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  let t := min a (Real.pi / 2)
  have ht : 0 < t := lt_min ha (by positivity)
  have htπ : t ≤ Real.pi / 2 := min_le_right _ _
  have hlow (θ : ℝ) (hθ : θ ∈ Ioc 0 t) :
      c * θ ^ (-1 - 2 * s) ≤ Real.sin θ ^ (3 - 2 : ℕ) * K.ang (Real.cos θ) :=
    hlo θ ⟨hθ.1, hθ.2.trans (min_le_left _ _)⟩
  have hT : HasAngularTailBound T s C := ⟨hC.measurable_ang, hC.lintegral_Ioc_le⟩
  obtain ⟨B, hB, hsecond⟩ := exists_lintegral_regularized_postVel_difference_le
    K hb γ (ρ := τ / 2) (by positivity)
  obtain ⟨C₁, hC₁, hmove⟩ := hT.exists_lintegral_postVel_bracket_mul_difference_le
    (by decide) hs' hfwd hkT (γ / 2)
  obtain ⟨C₂, hC₂, hcor⟩ := hT.exists_collisionDifferenceEnergyWith_sq_le_nonIsotropicEnergy
    (by decide) hs hs' hfwd hkT ht htπ hc hlow
  obtain ⟨P, hP, htransfer⟩ := exists_nonIsotropicEnergy_bracket_rpow_le
    K T hs hs' hγ (by norm_num) hb₀ hfwd hb rfl hmass
    (fun r hr ↦ hk r hr.le) (fun r _ ↦ (hkT r).trans (Real.rpow_zero _).symm) hasymp
  obtain ⟨U, hU, hloc₁⟩ := exists_lintegral_weighted_maxwellian_rpow_mul_sq_le
    3 (2 * s) β (ρ := τ / 4) (by positivity)
  obtain ⟨W, hW, hloc₂⟩ := exists_lintegral_weighted_maxwellian_rpow_mul_sq_le
    3 (2 * |γ / 2 - 1| + 2) β (ρ := τ / 4) (by positivity)
  obtain ⟨E, hE, hweight⟩ := exists_lintegral_weighted_sq_le_nonIsotropicEnergy
    hb (by decide) hs.le ha haπ hc hlo hk
  let D₂ := (2 * B) * (C₂ * U * P + C₁ * E * W)
  refine ⟨D₂, by unfold D₂; finiteness, fun f g ↦ ?_⟩
  let F₀ := stdMaxwellianPowerSchwartz 3 (τ / 4) (by positivity)
  let F := (SchwartzMap.smulLeftCLM ℂ (F₀ : V → ℂ)
    (f.postcompCLM Complex.ofRealCLM)).postcompCLM Complex.reCLM
  have hF (v : V) : F v = M v ^ (τ / 4) * f v := by
    unfold F F₀
    rw [SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
      SchwartzMap.smulLeftCLM_apply_apply (stdMaxwellianPowerSchwartz 3 (τ / 4)
        (by positivity)).hasTemperateGrowth, stdMaxwellianPowerSchwartz_apply, smul_eq_mul]
    change (((M v ^ (τ / 4) : ℝ) : ℂ) * (f v : ℂ)).re = _
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  let w (v : V) := bracket v ^ (γ / 2)
  let G : 𝓢(V, ℝ) := SchwartzMap.smulLeftCLM ℝ w g
  have hw : w.HasTemperateGrowth := by unfold w; simp_rw [bracket_rpow_eq]; fun_prop
  have hG (v : V) : G v = bracket v ^ (γ / 2) * g v :=
    SchwartzMap.smulLeftCLM_apply_apply hw g v
  let Eg := nonIsotropicEnergy K g
  let Fw := L β f
  have hEg : nonIsotropicEnergy T G ≤ P * Eg := by
    have he : (G : V → ℝ) = fun v ↦ bracket v ^ ((γ - 0) / 2) * g v := by
      simpa only [sub_zero] using funext hG
    rw [he]
    exact htransfer g
  have hLF₁ : L (2 * s) F ≤ U * Fw := by
    have h := hloc₁ f
    simp_rw [← hF] at h
    exact h
  have hLF₂ : L (2 * |γ / 2 - 1| + 2) F ≤ W * Fw := by
    have h := hloc₂ f
    simp_rw [← hF] at h
    exact h
  have hLG : L (2 * (γ / 2)) g ≤ E * Eg := by
    refine (lintegral_mono (g := fun v : V ↦ ENNReal.ofReal (bracket v ^ β * g v ^ 2))
      (fun v ↦ ?_)).trans (hweight g g.continuous.measurable)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (bracket_rpow_mono (by unfold β; linarith [hs.le])) (sq_nonneg _))
  have h₂ := hsecond F.continuous.measurable g.continuous.measurable
  have hmoveG := hmove F.continuous.measurable g.continuous.measurable
  rw [← funext hG, show 2 * (γ / 2) = γ by ring] at hmoveG
  have hLG' : L γ g ≤ E * Eg := by
    convert hLG using 2
    ring
  have hCG := hcor F.continuous.measurable (integrable_sq_schwartz F)
    G.continuous G.integrable (integrable_sq_schwartz G) (integrable_fourier_ofReal_schwartz G)
  have h₂' := h₂.trans (mul_le_mul_right hmoveG B)
  have h₂bound : B * (2 * (collisionDifferenceEnergyWith T (fun v ↦ F v ^ 2) G +
      C₁ * L γ g * L (2 * |γ / 2 - 1| + 2) F)) ≤ D₂ * (Fw * Eg) := by
    refine (mul_le_mul_right (mul_le_mul_right
      (add_le_add (hCG.trans (mul_le_mul' (mul_le_mul_right hLF₁ C₂) hEg))
        (mul_le_mul' (mul_le_mul_right hLG' C₁) hLF₂)) 2) B).trans_eq ?_
    unfold D₂
    simp only [mul_assoc, mul_add, add_mul]
    ac_rfl
  have h₂'' := h₂'.trans h₂bound
  simpa only [← hF, Eg, Fw, L, β, mul_pow, mul_comm, mul_left_comm, mul_assoc] using h₂''

/-- Bound for the squared input difference with the regularized kernel. -/
private theorem regularized_input_sq_bound
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hkm : Measurable K.kin) (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ ↦ θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) {τ : ℝ} (hτ : 0 < τ)
    (weighted : Bool) (hrange : weighted = true → -3 * s ≤ γ) :
    let L (b : ℝ) (f : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    let β := γ + 2 * s
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f g : 𝓢(V, ℝ),
      (∫⁻ x : Z, ENNReal.ofReal (M x.1.2 ^ τ *
        perturbationInputDifference f g (collisionPair x) ^ 2)
        ∂(K.regularizedPower γ).collisionMeasure) ≤
        D * (L β f * nonIsotropicEnergy K g + L β g * nonIsotropicEnergy K f +
          (if weighted then 0 else min (L 0 f * L β g) (L β f * L 0 g))) := by
  let β := γ + 2 * s
  let L (b : ℝ) (f : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
  let R := K.regularizedPower γ
  obtain ⟨D₁, hD₁, hfirst⟩ :=
    exists_regularizedInput_first_bound K hs hs' hγ hb₀ hfwd hb hmass hkm hk hasymp hτ
  obtain ⟨D₂, hD₂, hsecond⟩ :=
    exists_regularizedInput_second_bound K hs hs' hγ hb₀ hfwd hb hmass hk hasymp hτ
  obtain ⟨C, hC, a, ha, haπ, c, hc, hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  let Extra (f g : V → ℝ) :=
    if weighted then 0 else min (L 0 f * L β g) (L β f * L 0 g)
  let Third (f g : V → ℝ) :=
    if weighted = true ∨ 0 ≤ β then L β f * L β g else Extra f g
  have hthird := exists_regularizedInput_gaussian_remainder hC hs.le hs' hτ weighted hrange
  obtain ⟨J, hJ, hthird⟩ := hthird
  obtain ⟨E, hE, hweight⟩ := exists_lintegral_weighted_sq_le_nonIsotropicEnergy
    hb (by decide) hs.le ha haπ hc hlo hk
  let D₃ := J * (1 + E)
  dsimp only
  refine ⟨3 * (D₁ + D₂ + D₃), by unfold D₃; finiteness, fun f g ↦ ?_⟩
  let Ef := nonIsotropicEnergy K f
  let Eg := nonIsotropicEnergy K g
  let Fw := L β f
  let Gw := L β g
  let Min := Extra f g
  have h₁' := hfirst f g
  have h₂'' := hsecond f g
  have h₃ := hthird f.continuous.measurable g.continuous.measurable
  have h₃bound : J * Third f g ≤ D₃ * (Fw * Eg + Gw * Ef + Min) :=
    regularizedInput_absorb_gaussian_remainder (weighted := weighted)
      (hweight g g.continuous.measurable)
  have h₃' := h₃.trans h₃bound
  have hsplit := regularizedInput_decomposition (τ := τ) R f g
  refine hsplit.trans ((mul_le_mul_right (add_le_add (add_le_add h₁' h₂'') h₃') 3).trans ?_)
  let P := Fw * Eg + Gw * Ef + Min
  change 3 * (D₁ * (Gw * Ef) + D₂ * (Fw * Eg) + D₃ * P) ≤ 3 * (D₁ + D₂ + D₃) * P
  rw [mul_assoc (3 : ℝ≥0∞), add_mul, add_mul]
  exact mul_le_mul_right (add_le_add (add_le_add (mul_le_mul_right
    (le_add_right (le_add_left le_rfl)) D₁) (mul_le_mul_right
      (le_add_right (le_add_right le_rfl)) D₂)) le_rfl) 3

/-- The Gaussian-weighted input square for the regularized kinetic power.
This is the input estimate shared by the regular arguments of §3.3. -/
theorem exists_lintegral_regularizedPower_maxwellian_mul_perturbationInputDifference_sq_le
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hkm : Measurable K.kin) (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ ↦ θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) {τ : ℝ} (hτ : 0 < τ) :
    let L (b : ℝ) (f : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    let β := γ + 2 * s
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f g : 𝓢(V, ℝ),
      (∫⁻ x : Z, ENNReal.ofReal (M x.1.2 ^ τ *
        perturbationInputDifference f g (collisionPair x) ^ 2)
        ∂(K.regularizedPower γ).collisionMeasure) ≤
        D * (L β f * nonIsotropicEnergy K g + L β g * nonIsotropicEnergy K f +
          min (L 0 f * L β g) (L β f * L 0 g)) := by
  simpa only [Bool.false_eq_true, ite_false] using
    regularized_input_sq_bound K hs hs' hγ hb₀ hfwd hb hmass hkm hk hasymp hτ false (by simp)

/-- The two weighted terms of the regularized input estimate
suffice when the kinetic exponent is at least `-3s`. -/
theorem exists_lintegral_regularizedPower_maxwellian_mul_perturbationInputDifference_sq_le_weighted
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hkm : Measurable K.kin) (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ ↦ θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) {τ : ℝ} (hτ : 0 < τ) (hstrong : -3 * s ≤ γ) :
    let L (b : ℝ) (f : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    let β := γ + 2 * s
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f g : 𝓢(V, ℝ),
      (∫⁻ x : Z, ENNReal.ofReal (M x.1.2 ^ τ *
        perturbationInputDifference f g (collisionPair x) ^ 2)
        ∂(K.regularizedPower γ).collisionMeasure) ≤
        D * (L β f * nonIsotropicEnergy K g + L β g * nonIsotropicEnergy K f) := by
  simpa only [ite_true, add_zero] using
    regularized_input_sq_bound K hs hs' hγ hb₀ hfwd hb hmass hkm hk hasymp hτ true
      (fun _ ↦ hstrong)

/-- The Gaussian-weighted input square for the regularized kinetic power.
This is the input estimate shared by the regular arguments of §3.3. -/
theorem exists_gaussianWeightedInputEnergy_regularizedPower_le
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hkm : Measurable K.kin) (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ ↦ θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    let L (b : ℝ) (f : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    let β := γ + 2 * s
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f g : 𝓢(V, ℝ),
      gaussianWeightedInputEnergy (K.regularizedPower γ) (fun _ ↦ 1) f g ≤
        D * (L β f * nonIsotropicEnergy K g + L β g * nonIsotropicEnergy K f +
          min (L 0 f * L β g) (L β f * L 0 g)) := by
  obtain ⟨D, hD, hinput⟩ :=
    exists_lintegral_regularizedPower_maxwellian_mul_perturbationInputDifference_sq_le
      K hs hs' hγ hb₀ hfwd hb hmass hkm hk hasymp (τ := 1 / 2) (by norm_num)
  refine ⟨D, hD, fun f g ↦ ?_⟩
  simpa only [gaussianWeightedInputEnergy, one_mul, Real.sqrt_eq_rpow] using hinput f g

/-- The regular part of the Gaussian-localized collision pairing is
controlled by the regularized input energy and the first test energy. -/
theorem exists_lintegral_regularizedPower_maxwellian_mul_perturbationInputDifference_le
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hkm : Measurable K.kin) (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ ↦ θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) {τ : ℝ} (hτ : 0 < τ) :
    let L (b : ℝ) (f : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    let β := γ + 2 * s
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f g h : 𝓢(V, ℝ),
      (∫⁻ x : Z, ENNReal.ofReal (M x.1.1 ^ τ * M x.1.2 ^ τ) *
        ‖perturbationInputDifference f g (collisionPair x) *
          (h (postVel x.1.1 x.1.2 x.2) - h x.1.1)‖ₑ
          ∂(K.regularizedPower γ).collisionMeasure) ≤
        D * (L β f * nonIsotropicEnergy K g + L β g * nonIsotropicEnergy K f +
          min (L 0 f * L β g) (L β f * L 0 g)) ^ (1 / 2 : ℝ) *
          (nonIsotropicEnergy K h) ^ (1 / 2 : ℝ) := by
  obtain ⟨A, hA, hinput⟩ :=
    exists_lintegral_regularizedPower_maxwellian_mul_perturbationInputDifference_sq_le
      K hs hs' hγ hb₀ hfwd hb hmass hkm hk hasymp hτ
  obtain ⟨B, hB, htest⟩ :=
    exists_collisionDifferenceEnergyWith_regularized_maxwellian_rpow_le_nonIsotropicEnergy
      K hs hs' hγ hb₀ hfwd hb hmass hk hasymp hτ
  obtain ⟨D, hD, hm⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le 3 0 hτ
  have hM (v : V) : M v ^ τ ≤ D := by simpa using hm 0 v
  have hAt : A ^ (1 / 2 : ℝ) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA).ne
  have hBt : B ^ (1 / 2 : ℝ) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB).ne
  refine ⟨ENNReal.ofReal D * A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ), by finiteness,
    fun f g h ↦ ?_⟩
  let R := K.regularizedPower γ
  let μ := R.collisionMeasure
  let m (v : V) := M v ^ τ
  let w (x : Z) := ENNReal.ofReal (m x.1.2)
  let F (x : Z) := ‖perturbationInputDifference f g (collisionPair x)‖ₑ
  let G (x : Z) := ‖h (postVel x.1.1 x.1.2 x.2) - h x.1.1‖ₑ
  have hmc : Continuous m :=
    continuous_maxwellian.rpow_const (fun v ↦ Or.inl (stdMaxwellian_pos v).ne')
  have hw : Measurable w := (hmc.measurable.comp (by fun_prop)).ennreal_ofReal
  have hF : Measurable F := by unfold F perturbationInputDifference collisionPair; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hm₀ (v : V) : 0 ≤ m v := Real.rpow_nonneg (stdMaxwellian_pos _).le _
  have hsquare (a : ℝ) : ‖a‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (a ^ 2) := by
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_eq_abs, sq_abs]
  have hF₂ (x : Z) : w x * F x ^ (2 : ℝ) =
      ENNReal.ofReal (m x.1.2 * perturbationInputDifference f g (collisionPair x) ^ 2) := by
    dsimp only [w, F]
    rw [hsquare, ← ENNReal.ofReal_mul (hm₀ _)]
  have hG₂ (x : Z) : w x * G x ^ (2 : ℝ) =
      ENNReal.ofReal (m x.1.2 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2) := by
    dsimp only [w, G]
    rw [hsquare, ← ENNReal.ofReal_mul (hm₀ _)]
  have hbound := Inequalities.lintegral_mul_mul_le (μ := μ)
    hw.aemeasurable hF.aemeasurable hG.aemeasurable
  simp_rw [hF₂, hG₂] at hbound
  have he := mul_le_mul'
    (ENNReal.rpow_le_rpow (hinput f g) (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (ENNReal.rpow_le_rpow (htest h) (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have H (x : Z) : ENNReal.ofReal (M x.1.1 ^ τ * M x.1.2 ^ τ) *
      ‖perturbationInputDifference f g (collisionPair x) *
        (h (postVel x.1.1 x.1.2 x.2) - h x.1.1)‖ₑ ≤
      ENNReal.ofReal D * (w x * (F x * G x)) := by
    rw [ENNReal.ofReal_mul (hm₀ _), eNorm_mul, mul_assoc]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hM _)) _
  refine (lintegral_mono H).trans ?_
  have hFG : Measurable (fun x : Z ↦ w x * (F x * G x)) := hw.mul (hF.mul hG)
  rw [lintegral_const_mul _ hFG]
  refine (mul_le_mul_right (hbound.trans he) _).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ac_rfl

end KineticTheory.Boltzmann.NonCutoff
