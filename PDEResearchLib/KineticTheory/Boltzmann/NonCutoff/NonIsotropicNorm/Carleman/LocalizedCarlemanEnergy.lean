import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Carleman.CarlemanDensity
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Carleman.CarlemanPlaneEnergy
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.CollisionDifferenceEnergy

/-!
# The model energy for a localized angular kernel

This is the grazing-angle comparison in AMUXY JFA (2012),
Proposition 2.10. The contribution outside the angular cutoff
can be estimated separately.
-/

open MeasureTheory Set Metric PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The unit sphere centered at the origin of `V`. -/
local notation "S" => sphere (0 : V) 1

/-- For a kernel supported below the angular cutoff, the collision-difference
energy and the model energy on the corresponding cone are comparable. -/
theorem exists_collisionDifferenceEnergyWith_gaussian_comparable_cone (K : CollisionKernel 3)
    {ρ : ℝ} {s α β θ₀ c C : ℝ} (hs : 0 ≤ s) (hθ₀ : θ₀ ∈ Ioc 0 (Real.pi / 2))
    (hc : 0 < c) (hC : 0 < C) (hk : Measurable K.kin) (hb : Measurable K.ang)
    (hkin : ∀ r > 0, K.kin r = r ^ α * bracket r ^ β)
    (hang : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hsupp : ∀ θ ∈ Ioc θ₀ Real.pi, K.ang (Real.cos θ) = 0) :
    let L := Real.sqrt ((1 + Real.cos θ₀) / (1 - Real.cos θ₀))
    ∃ A B : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ g : V → ℝ, Measurable g →
      A * conePlaneEnergy (α + 1 + 2 * s) β s ρ L g ≤
        collisionDifferenceEnergyWith K (collisionGaussian 3 ρ) g ∧
      collisionDifferenceEnergyWith K (collisionGaussian 3 ρ) g ≤
        B * conePlaneEnergy (α + 1 + 2 * s) β s ρ L g := by
  let L := Real.sqrt ((1 + Real.cos θ₀) / (1 - Real.cos θ₀))
  let p := α + 1 + 2 * s
  let M : ℝ := (2 * Real.pi) ^ (- (3 : ℝ) / 2)
  have hM : 0 < M := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨A, B, hA, hB, hd⟩ :=
    exists_carlemanDensity_comparable_on_cone K hs hθ₀ hc hC hkin hang
  let a := ENNReal.ofReal (A * M)
  let b := ENNReal.ofReal (B * M)
  refine ⟨a, b, ENNReal.ofReal_pos.mpr (mul_pos hA hM), ENNReal.ofReal_ne_top,
    ENNReal.ofReal_ne_top, fun g hg => ?_⟩
  let W (v : V) (e : S) (t : ℝ) :=
    ENNReal.ofReal (t ^ (-1 - 2 * s) * (g (v + t • (e : V)) - g v) ^ 2)
  let U (v : V) (e : S) (y : (ℝ ∙ (e : V))ᗮ) :=
    ENNReal.ofReal (‖y‖ ^ p * bracket y ^ β * Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)))
  let D (v : V) (e : S) (t : ℝ) (y : (ℝ ∙ (e : V))ᗮ) :=
    let r := ‖t • (e : V) + ↑y‖
    ENNReal.ofReal (4 * (t / r)) *
      (ENNReal.ofReal (K.kin r * K.ang ((‖(y : V)‖ ^ 2 - ‖t • (e : V)‖ ^ 2) / r ^ 2)) *
        ENNReal.ofReal (collisionGaussian 3 ρ (v + ↑y) * (g (v + t • (e : V)) - g v) ^ 2))
  have hpoint (v : V) (e : S) (t : ℝ) (ht : 0 < t) (y : (ℝ ∙ (e : V))ᗮ) :
      let I := {y : (ℝ ∙ (e : V))ᗮ | L * t ≤ ‖y‖}
      a * (I.indicator (fun y => U v e y * W v e t) y) ≤ D v e t y ∧
      D v e t y ≤ b * (I.indicator (fun y => U v e y * W v e t) y) := by
    let I := {y : (ℝ ∙ (e : V))ᗮ | L * t ≤ ‖y‖}
    have he := norm_eq_of_mem_sphere e
    let r := ‖t • (e : V) + ↑y‖
    have hr : 0 < r := by
      dsimp only [r]
      rw [norm_smul_add_eq_sqrt_of_mem_orthogonal he y.property]
      exact Real.sqrt_pos.2 (by positivity)
    by_cases h : L * t ≤ ‖y‖
    · have h₀ : y ∈ I := h
      change a * I.indicator _ y ≤ D v e t y ∧ D v e t y ≤ b * I.indicator _ y
      rw [indicator_of_mem h₀]
      let z := (‖(y : V)‖ ^ 2 - ‖t • (e : V)‖ ^ 2) / r ^ 2
      let Sg := (g (v + t • (e : V)) - g v) ^ 2
      let E := Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2))
      let P := t ^ (-1 - 2 * s) * ‖y‖ ^ p * bracket y ^ β
      let Q := 4 * (t / r) * K.kin r * K.ang z
      have hcomparison : A * P ≤ Q ∧ Q ≤ B * P := hd e y t he y.property ht h
      have hE : 0 ≤ E := Real.exp_nonneg _
      have hSg : 0 ≤ Sg := sq_nonneg _
      have hME : 0 ≤ M * E * Sg := mul_nonneg (mul_nonneg hM.le hE) hSg
      have hUW : U v e y * W v e t = ENNReal.ofReal (P * (E * Sg)) := by
        change ENNReal.ofReal (‖y‖ ^ p * bracket y ^ β * E) *
          ENNReal.ofReal (t ^ (-1 - 2 * s) * Sg) = _
        rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg
          (norm_nonneg _) _) (bracket_rpow_nonneg _ _)) hE)]
        congr 1
        dsimp only [P]
        ring
      have hD : D v e t y = ENNReal.ofReal (Q * (M * E * Sg)) := by
        change ENNReal.ofReal (4 * (t / r)) *
          (ENNReal.ofReal (K.kin r * K.ang z) *
            ENNReal.ofReal (collisionGaussian 3 ρ (v + ↑y) * Sg)) = _
        rw [collisionGaussian, ← ENNReal.ofReal_mul
          (mul_nonneg (K.kin_nonneg _) (K.ang_nonneg _)),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * (t / r))]
        congr 1
        dsimp only [Q, M, E]
        ac_rfl
      rw [hUW, hD]
      dsimp only [a, b]
      rw [← ENNReal.ofReal_mul (mul_nonneg hA.le hM.le),
        ← ENNReal.ofReal_mul (mul_nonneg hB.le hM.le)]
      have hAeq : (A * M) * (P * (E * Sg)) = (A * P) * (M * E * Sg) := by ring
      have hBeq : (B * M) * (P * (E * Sg)) = (B * P) * (M * E * Sg) := by ring
      rw [hAeq, hBeq]
      exact ⟨ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcomparison.1 hME),
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcomparison.2 hME)⟩
    · have hx : y ∉ I := h
      have hnorm := norm_smul_add_eq_sqrt_of_mem_orthogonal he y.property t
      have hsq : r ^ 2 = t ^ 2 + ‖(y : V)‖ ^ 2 := by
        dsimp only [r]
        rw [hnorm, Real.sq_sqrt (by positivity)]
      have htsq : ‖t • (e : V)‖ ^ 2 = t ^ 2 := by
        rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
      let z := (‖(y : V)‖ ^ 2 - t ^ 2) / r ^ 2
      have hz : z ∈ Icc (-1 : ℝ) 1 := by
        dsimp only [z]
        constructor
        · rw [le_div_iff₀ (sq_pos_of_pos hr), hsq]
          nlinarith [sq_nonneg ‖(y : V)‖]
        · rw [div_le_iff₀ (sq_pos_of_pos hr), hsq]
          nlinarith [sq_nonneg t]
      have hcone := carlemanAngle_le_iff_mul_le ht (norm_nonneg (y : V)) hθ₀.1 hθ₀.2
      have hθ : Real.arccos z ∈ Ioc θ₀ Real.pi := by
        refine ⟨lt_of_not_ge ?_, Real.arccos_le_pi _⟩
        intro hh
        apply h
        exact hcone.2.mp (by
          have hr' : (Real.sqrt (t ^ 2 + ‖(y : V)‖ ^ 2)) ^ 2 =
              t ^ 2 + ‖(y : V)‖ ^ 2 := Real.sq_sqrt (by positivity)
          simpa only [hsq, hr', z] using hh)
      have hzero : K.ang z = 0 := by
        have hz' := hsupp _ hθ
        rw [Real.cos_arccos hz.1 hz.2] at hz'
        exact hz'
      change a * I.indicator _ y ≤ D v e t y ∧ D v e t y ≤ b * I.indicator _ y
      rw [indicator_of_notMem hx]
      have hDz : D v e t y = 0 := by
        change ENNReal.ofReal (4 * (t / r)) *
          (ENNReal.ofReal (K.kin r * K.ang ((‖(y : V)‖ ^ 2 - ‖t • (e : V)‖ ^ 2) / r ^ 2)) *
            _) = 0
        rw [htsq, show (‖(y : V)‖ ^ 2 - t ^ 2) / r ^ 2 = z from rfl, hzero]
        simp
      simp only [hDz, mul_zero, le_refl, and_self]
  -- Integrate the pointwise comparison using the finiteness of the two constants.
  rw [collisionDifferenceEnergyWith_eq_lintegral_orthogonal_post (by omega) hk hb
    (show Measurable (collisionGaussian 3 ρ) by unfold collisionGaussian; fun_prop) hg]
  norm_num only [Nat.reduceSub, pow_one, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
  change a * conePlaneEnergy p β s ρ L g ≤
      (∫⁻ v : V, ∫⁻ e : S, (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, D v e t y) ∂sphereMeasure 3) ∧ _
  have heq (v : V) (e : S) (t : ℝ) :
      (∫⁻ y : (ℝ ∙ (e : V))ᗮ in {y | L * t ≤ ‖y‖}, U v e y) * W v e t =
        ∫⁻ y : (ℝ ∙ (e : V))ᗮ, ({y | L * t ≤ ‖y‖} : Set ((ℝ ∙ (e : V))ᗮ)).indicator
          (fun y => U v e y * W v e t) y := by
    rw [lintegral_indicator (measurableSet_le measurable_const measurable_norm)]
    exact (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
  have hmodel : conePlaneEnergy p β s ρ L g =
      ∫⁻ v : V, ∫⁻ e : S, (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : (ℝ ∙ (e : V))ᗮ,
        ({y | L * t ≤ ‖y‖} : Set ((ℝ ∙ (e : V))ᗮ)).indicator
          (fun y => U v e y * W v e t) y) ∂sphereMeasure 3 := by
    unfold conePlaneEnergy
    apply lintegral_congr
    intro v
    apply lintegral_congr
    intro e
    apply lintegral_congr
    intro t
    rw [← heq]
  rw [hmodel]
  constructor
  · simp_rw [← lintegral_const_mul' a _ (show a ≠ ⊤ from ENNReal.ofReal_ne_top)]
    exact lintegral_mono fun v => lintegral_mono fun e => setLIntegral_mono' measurableSet_Ioi
      fun t ht => lintegral_mono fun y => (hpoint v e t ht y).1
  · simp_rw [← lintegral_const_mul' b _ (show b ≠ ⊤ from ENNReal.ofReal_ne_top)]
    exact lintegral_mono fun v => lintegral_mono fun e => setLIntegral_mono' measurableSet_Ioi
      fun t ht => lintegral_mono fun y => (hpoint v e t ht y).2

/-- For a kernel supported below the angular cutoff, the collision-difference
energy and the model energy on the corresponding cone are comparable. -/
theorem exists_collisionDifferenceEnergy_comparable_cone (K : CollisionKernel 3)
    {s α β θ₀ c C : ℝ} (hs : 0 ≤ s) (hθ₀ : θ₀ ∈ Ioc 0 (Real.pi / 2))
    (hc : 0 < c) (hC : 0 < C) (hk : Measurable K.kin) (hb : Measurable K.ang)
    (hkin : ∀ r > 0, K.kin r = r ^ α * bracket r ^ β)
    (hang : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hsupp : ∀ θ ∈ Ioc θ₀ Real.pi, K.ang (Real.cos θ) = 0) :
    let L := Real.sqrt ((1 + Real.cos θ₀) / (1 - Real.cos θ₀))
    ∃ A B : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ g : V → ℝ, Measurable g →
      A * conePlaneEnergy (α + 1 + 2 * s) β s (1 / 2) L g ≤ collisionDifferenceEnergy K g ∧
      collisionDifferenceEnergy K g ≤ B * conePlaneEnergy (α + 1 + 2 * s) β s (1 / 2) L g := by
  simpa only [collisionGaussian_half, collisionDifferenceEnergyWith_stdMaxwellian] using
    exists_collisionDifferenceEnergyWith_gaussian_comparable_cone K (ρ := 1 / 2)
      hs hθ₀ hc hC hk hb hkin hang hsupp

/-- The grazing-angle part of Proposition 2.10. For two kinetic profiles
with the same total exponent, the localized first energy plus the weighted
squared (L^2) norm is comparable in both directions. -/
theorem exists_collisionDifferenceEnergyWith_gaussian_add_weighted_comparable_localized
    (K K' : CollisionKernel 3) {ρ : ℝ} (hρ : 0 < ρ) {s α β α' β' θ₀ c C : ℝ}
    (hs : 0 < s) (hθ₀ : θ₀ ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hα : -3 < α) (hα' : -3 < α') (hp : -3 < α + β) (hSum : α + β = α' + β')
    (hk : Measurable K.kin) (hk' : Measurable K'.kin) (hb : Measurable K.ang)
    (hkin : ∀ r > 0, K.kin r = r ^ α * bracket r ^ β)
    (hkin' : ∀ r > 0, K'.kin r = r ^ α' * bracket r ^ β')
    (hAngEq : K'.ang = K.ang)
    (hang : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hsupp : ∀ θ ∈ Ioc θ₀ Real.pi, K.ang (Real.cos θ) = 0) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : V → ℝ, Measurable g →
      let W := ∫⁻ v : V, ENNReal.ofReal (bracket v ^ (α + β + 2 * s) * g v ^ 2)
      collisionDifferenceEnergyWith K (collisionGaussian 3 ρ) g + W ≤
        D * (collisionDifferenceEnergyWith K' (collisionGaussian 3 ρ) g + W) ∧
      collisionDifferenceEnergyWith K' (collisionGaussian 3 ρ) g + W ≤
        D * (collisionDifferenceEnergyWith K (collisionGaussian 3 ρ) g + W) := by
  let L := Real.sqrt ((1 + Real.cos θ₀) / (1 - Real.cos θ₀))
  let p := α + 1 + 2 * s
  let p' := α' + 1 + 2 * s
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hps : p + β = p' + β' := by dsimp [p, p']; linarith
  obtain ⟨a, b, ha, hat, hbt, hcone⟩ :=
    exists_collisionDifferenceEnergyWith_gaussian_comparable_cone K (ρ := ρ)
      hs.le hθ₀ hc hC hk hb hkin hang hsupp
  obtain ⟨a', b', ha', hat', hbt', hcone'⟩ :=
    exists_collisionDifferenceEnergyWith_gaussian_comparable_cone K' (ρ := ρ) hs.le hθ₀ hc hC hk'
      (hAngEq ▸ hb) hkin' (hAngEq ▸ hang) (hAngEq ▸ hsupp)
  obtain ⟨F, hF, hf⟩ := fullPlaneEnergy_comparable (α := p) (β := β) (α' := p') (β' := β')
    (s := s) (by dsimp [p]; linarith) (by dsimp [p']; linarith) hps hρ
  obtain ⟨E, hE, hmodel⟩ := conePlaneEnergy_le_and_fullPlaneEnergy_le (α := p)
    (β := β) hs hρ hL (by dsimp [p]; linarith) (by dsimp [p]; linarith)
  obtain ⟨E', hE', hmodel'⟩ := conePlaneEnergy_le_and_fullPlaneEnergy_le (α := p')
    (β := β') hs hρ hL (by dsimp [p']; linarith) (by dsimp [p']; linarith)
  let R := b * F * max a'⁻¹ E'
  let R' := b' * F * max a⁻¹ E
  have hR : R ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hbt hF)
    (max_lt (ENNReal.inv_ne_top.mpr ha'.ne').lt_top hE'.lt_top).ne
  have hR' : R' ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hbt' hF)
    (max_lt (ENNReal.inv_ne_top.mpr ha.ne').lt_top hE.lt_top).ne
  refine ⟨max (R + 1) (R' + 1), (max_lt (ENNReal.add_ne_top.mpr ⟨hR, by simp⟩).lt_top
    (ENNReal.add_ne_top.mpr ⟨hR', by simp⟩).lt_top).ne, fun g hg => ?_⟩
  let W := ∫⁻ v : V, ENNReal.ofReal (bracket v ^ (α + β + 2 * s) * g v ^ 2)
  have hW : p + β - 1 = α + β + 2 * s := by dsimp [p]; ring
  have hW' : p' + β' - 1 = α + β + 2 * s := by rw [← hps, hW]
  have hC₁ := hcone g hg
  have hC₂ := hcone' g hg
  have hF₁ := hmodel g hg
  have hF₂ := hmodel' g hg
  rw [hW] at hF₁
  rw [hW'] at hF₂
  have hchain {J J' U U' M₁ M₂ a b e : ℝ≥0∞} (ha : 0 < a) (hat : a ≠ ⊤)
      (hJU : J ≤ b * U) (hUV : U ≤ M₁) (hVV : M₁ ≤ F * M₂)
      (hVU : M₂ ≤ U' + e * W) (hUJ : a * U' ≤ J') :
      J + W ≤ (b * F * max a⁻¹ e + 1) * (J' + W) := by
    have hU' : U' ≤ a⁻¹ * J' := by
      have hle := mul_le_mul_right hUJ a⁻¹
      rwa [← mul_assoc, ENNReal.inv_mul_cancel ha.ne' hat, one_mul] at hle
    have hV' : M₂ ≤ max a⁻¹ e * (J' + W) := by
      rw [mul_add]
      exact hVU.trans (add_le_add (hU'.trans (mul_le_mul_left (le_max_left _ _) _))
        (mul_le_mul_left (le_max_right _ _) _))
    have hJ : J ≤ (b * F * max a⁻¹ e) * (J' + W) := by
      calc
        J ≤ b * U := hJU
        _ ≤ b * (F * M₂) := mul_le_mul_right (hUV.trans hVV) _
        _ ≤ _ := by
          simp only [mul_assoc]
          exact mul_le_mul_right (mul_le_mul_right hV' F) b
    rw [add_mul, one_mul]
    exact add_le_add hJ le_add_self
  exact ⟨(hchain ha' hat' hC₁.2 hF₁.1 (hf g).1 hF₂.2 hC₂.1).trans
    (mul_le_mul_left (le_max_left _ _) _),
    (hchain ha hat hC₂.2 hF₂.1 (hf g).2 hF₁.2 hC₁.1).trans
      (mul_le_mul_left (le_max_right _ _) _)⟩

/-- The grazing-angle part of Proposition 2.10. For two kinetic profiles
with the same total exponent, the localized first energy plus the weighted
squared (L^2) norm is comparable in both directions. -/
theorem exists_collisionDifferenceEnergy_add_weighted_comparable_localized
    (K K' : CollisionKernel 3) {s α β α' β' θ₀ c C : ℝ}
    (hs : 0 < s) (hθ₀ : θ₀ ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hα : -3 < α) (hα' : -3 < α') (hp : -3 < α + β) (hSum : α + β = α' + β')
    (hk : Measurable K.kin) (hk' : Measurable K'.kin) (hb : Measurable K.ang)
    (hkin : ∀ r > 0, K.kin r = r ^ α * bracket r ^ β)
    (hkin' : ∀ r > 0, K'.kin r = r ^ α' * bracket r ^ β')
    (hAngEq : K'.ang = K.ang)
    (hang : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hsupp : ∀ θ ∈ Ioc θ₀ Real.pi, K.ang (Real.cos θ) = 0) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : V → ℝ, Measurable g →
      let W := ∫⁻ v : V, ENNReal.ofReal (bracket v ^ (α + β + 2 * s) * g v ^ 2)
      collisionDifferenceEnergy K g + W ≤ D * (collisionDifferenceEnergy K' g + W) ∧
      collisionDifferenceEnergy K' g + W ≤ D * (collisionDifferenceEnergy K g + W) := by
  simpa only [collisionGaussian_half, collisionDifferenceEnergyWith_stdMaxwellian] using
    exists_collisionDifferenceEnergyWith_gaussian_add_weighted_comparable_localized K K'
      (ρ := 1 / 2) (by norm_num) hs hθ₀ hc hC hα hα' hp hSum hk hk' hb hkin hkin'
      hAngEq hang hsupp

/-- Grazing-angle comparison for the original kinetic power and its
Japanese-bracket regularization, in the range needed by Proposition 2.10. -/
theorem exists_collisionDifferenceEnergy_add_weighted_regularized_comparable_localized
    (K : CollisionKernel 3) {s γ θ₀ c C : ℝ}
    (hs : 0 < s) (hγ : -3 < γ) (hθ₀ : θ₀ ∈ Ioc 0 (Real.pi / 2))
    (hc : 0 < c) (hC : 0 < C) (hk : Measurable K.kin) (hb : Measurable K.ang)
    (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hsupp : ∀ θ ∈ Ioc θ₀ Real.pi, K.ang (Real.cos θ) = 0) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : V → ℝ, Measurable g →
      let W := ∫⁻ v : V, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)
      collisionDifferenceEnergy K g + W ≤
        D * (collisionDifferenceEnergy (K.regularizedPower γ) g + W) ∧
      collisionDifferenceEnergy (K.regularizedPower γ) g + W ≤
        D * (collisionDifferenceEnergy K g + W) := by
  have hk' : Measurable (K.regularizedPower γ).kin := by
    change Measurable fun r : ℝ => (1 + r ^ 2) ^ (γ / 2)
    fun_prop
  have hkin₀ (r : ℝ) (hr : 0 < r) : K.kin r = r ^ γ * bracket r ^ (0 : ℝ) := by
    simpa only [Real.rpow_zero, mul_one] using hkin r hr
  have hkin₁ (r : ℝ) (_ : 0 < r) : (K.regularizedPower γ).kin r = r ^ (0 : ℝ) *
      bracket r ^ γ := by
    change (1 + r ^ 2) ^ (γ / 2) = _
    rw [Real.rpow_zero, one_mul, bracket_rpow_eq, Real.norm_eq_abs, sq_abs]
  simpa only [add_zero] using
    exists_collisionDifferenceEnergy_add_weighted_comparable_localized K (K.regularizedPower γ)
      hs hθ₀ hc hC hγ (by norm_num) (by linarith) (by ring)
      hk hk' hb hkin₀ hkin₁ rfl hang hsupp

end KineticTheory.Boltzmann
