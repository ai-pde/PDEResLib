import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.GaussianRemainder
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Defs

/-! # The integrated even Gaussian remainder -/

open MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- An ordered pair of velocities. -/
local notation "P" => Vel d × Vel d
/-- The unit sphere centered at the origin of `Vel d`. -/
local notation "S" => sphere (0 : Vel d) 1
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1
/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : Vel d => Real.sqrt (stdMaxwellian d v)

/-- If `‖σ‖ = 1`, then `⟪postVel v w σ - w, v - postVel v w σ⟫` vanishes. -/
private theorem postVel_sub_orthogonal_displacement (v w σ : Vel d) (hσ : ‖σ‖ = 1) :
    ⟪postVel v w σ - w, v - postVel v w σ⟫ = 0 := by
  have hA : postVel v w σ - w = (1 / 2 : ℝ) • ((v - w) + ‖v - w‖ • σ) := by
    rw [postVel_sub, postVel_zero]
  have hB : v - postVel v w σ = (1 / 2 : ℝ) • ((v - w) - ‖v - w‖ • σ) := by
    simp only [postVel]
    module
  rw [hA, hB, real_inner_smul_left, real_inner_smul_right,
    inner_sub_right, inner_add_left, inner_add_left, real_inner_comm (‖v - w‖ • σ) (v - w),
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg
      (norm_nonneg _), hσ, mul_one]
  ring

/-- If `0 ≤ ⟪v - w, σ⟫`, then the norm of `v - postVel v w σ` is bounded above by the norm of
`postVel v w σ - w`. -/
private theorem norm_displacement_le_postVel_sub (v w σ : Vel d)
    (h : 0 ≤ ⟪v - w, σ⟫) : ‖v - postVel v w σ‖ ≤ ‖postVel v w σ - w‖ := by
  let z := v - w
  have hA : postVel v w σ - w = (1 / 2 : ℝ) • (z + ‖z‖ • σ) := by
    rw [postVel_sub, postVel_zero]
  have hB : v - postVel v w σ = (1 / 2 : ℝ) • (z - ‖z‖ • σ) := by
    simp only [postVel, z]
    module
  rw [hA, hB, norm_smul, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right]
  linarith [mul_nonneg (norm_nonneg z) h]

/-- In the mixed collision pairing, reflect the displacement while fixing
the outgoing first velocity and incoming partner. This is the even
Gaussian factor with its zero-displacement value removed. -/
def evenMixedGaussianRemainder (p : P × P) : ℝ :=
  let x := p.2.1
  let y := p.1.2
  let h := p.1.1 - p.2.1
  (q (x + h) * q (y + h) + q (x - h) * q (y - h)) / 2 - q x * q y

/-- On the forward scattering hemisphere, the even mixed Gaussian remainder has a quadratic
small-displacement bound with Gaussian decay in the relevant velocities. -/
private theorem exists_evenMixedGaussianRemainder_bound (dim : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v w σ : Vel dim), ‖σ‖ = 1 → 0 ≤ ⟪v - w, σ⟫ →
      |evenMixedGaussianRemainder ((v, w), (postVel v w σ, postVelStar v w σ))| ≤
        C * min (‖v - postVel v w σ‖ ^ 2) 1 *
          Real.exp (-(‖postVel v w σ‖ ^ 2 + ‖w‖ ^ 2) / 80) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_even_maxwellian_cross_sub_le dim
  refine ⟨C, hC, fun v w σ hσ hf => ?_⟩
  simpa only [evenMixedGaussianRemainder, Real.sqrt_eq_rpow] using hbound
    (postVel v w σ) w (v - postVel v w σ) (postVel_sub_orthogonal_displacement v w σ hσ)
    (norm_displacement_le_postVel_sub v w σ hf)

/-- Assume `K.kin` is measurable, `K.ang` is measurable, and `K` is forward supported. Then for
almost every `x : Z` with respect to `K.collisionMeasure`, `⟪x.1.1 - x.1.2, (x.2 : Vel d)⟫` is
nonnegative. -/
private theorem collisionMeasure_ae_forward (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang) (hf : NonCutoff.IsForwardSupported K) :
    ∀ᵐ x : Z ∂K.collisionMeasure, 0 ≤ ⟪x.1.1 - x.1.2, (x.2 : Vel d)⟫ := by
  let U (x : Z) := ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)
  have hU : Measurable U := (K.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  let ν : Measure Z := (volume.prod volume).prod (sphereMeasure d)
  have hbase : ∀ᵐ x ∂ν, U x ≠ 0 → 0 ≤ ⟪x.1.1 - x.1.2, (x.2 : Vel d)⟫ := by
    refine Filter.Eventually.of_forall fun x hx => le_of_not_gt fun hneg => hx ?_
    have hh : K.ang (⟪x.1.1 - x.1.2, (x.2 : Vel d)⟫ / ‖x.1.1 - x.1.2‖) = 0 :=
      hf.ang_div_norm_eq_zero_of_inner_neg (norm_eq_of_mem_sphere x.2) hneg
    simp only [U, CollisionKernel.B, hh, mul_zero, ENNReal.ofReal_zero]
  exact (ae_withDensity_iff (μ := ν) hU).mpr hbase

/-- The norm of `postVelStar v w σ - w` equals the norm of `postVel v w σ - v`. -/
private theorem postVelStar_displacement_norm (v w σ : Vel d) :
    ‖postVelStar v w σ - w‖ = ‖postVel v w σ - v‖ := by
  rw [postVelStar_sub_self, norm_neg]

/-- Exchanging the particle labels together with the incoming and outgoing
pairs preserves collision-pair integrals. -/
theorem lintegral_collisionPair_reverse_eq (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang) {H : P × P → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x : Z, H ((collisionPair x).2.swap, (collisionPair x).1.swap) ∂K.collisionMeasure) =
      ∫⁻ x : Z, H (collisionPair x) ∂K.collisionMeasure := by
  rw [lintegral_collisionPair_swap_labels K hk hb hH]
  let F (p : P × P) := H (p.1.swap, p.2.swap)
  have hF : Measurable F := hH.comp (by fun_prop)
  change (∫⁻ x : Z, F ((Prod.swap ∘ collisionPair) x) ∂K.collisionMeasure) =
    ∫⁻ x : Z, F (collisionPair x) ∂K.collisionMeasure
  rw [← lintegral_map hF (continuous_swap.comp continuous_collisionPair).measurable,
    ← map_collisionPair_eq K hk hb, lintegral_map hF continuous_collisionPair.measurable]

/-- The squared partner test weighted by the outgoing Gaussian and by the squared displacement
truncated at one. -/
private def mixedGaussianSquare (ρ : ℝ) (g : Vel d → ℝ) (p : P × P) : ℝ≥0∞ :=
  ENNReal.ofReal (min (‖p.2.1 - p.1.1‖ ^ 2) 1 *
    Real.exp (-(ρ * ‖p.2.1‖ ^ 2)) * g p.1.2 ^ 2)

/-- If `g` is measurable, then `mixedGaussianSquare ρ g` is measurable. -/
private theorem measurable_mixedGaussianSquare (ρ : ℝ) {g : Vel d → ℝ} (hg : Measurable g) :
    Measurable (mixedGaussianSquare ρ g) := by unfold mixedGaussianSquare; fun_prop

/-- The angular tail estimate bounds the integral of the mixed Gaussian square by the weighted
velocity energy of order $γ+2s$. -/
private theorem NonCutoff.HasAngularTailBound.exists_lintegral_mixedGaussianSquare_le
    [NeZero d] {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K) (hd : 2 ≤ d)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : -(d : ℝ) < γ + 2 * s)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {g : Vel d → ℝ}, Measurable g →
      (∫⁻ x : Z, mixedGaussianSquare ρ g (collisionPair x) ∂K.collisionMeasure) ≤
        B * weightedVelocityEnergy (γ + 2 * s) g := by
  obtain ⟨B, hB, hest⟩ := h.exists_lintegral_min_mul_postGaussian_le
    hfwd hd hs₀ hs hγ hkin hρ
  refine ⟨B, hB, fun {g} hg => ?_⟩
  let U (x : Z) := ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)
  let G (x : Z) := mixedGaussianSquare ρ g (collisionPair x)
  have hU : Measurable U :=
    (K.measurable_B_comp hk h.measurable_ang (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hG : Measurable G := (measurable_mixedGaussianSquare ρ hg).comp
    continuous_collisionPair.measurable
  change (∫⁻ x : Z, G x ∂((volume.prod volume).prod (sphereMeasure d)).withDensity U) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ hU hG]
  simp only [Pi.mul_apply]
  have hUG : Measurable (fun x : Z => U x * G x) := hU.mul hG
  rw [lintegral_prod _ hUG.aemeasurable, lintegral_prod_symm' _ hUG.lintegral_prod_right']
  unfold weightedVelocityEnergy
  have hW : Measurable (fun v : Vel d => ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)) :=
    ((continuous_bracket_rpow _).measurable.mul (hg.pow_const _)).ennreal_ofReal
  rw [← lintegral_const_mul _ hW]
  apply lintegral_mono
  intro vs
  let F (v : Vel d) (σ : S) := ENNReal.ofReal (K.B (v - vs) σ *
    min (‖postVel v vs σ - v‖ ^ 2) 1 * Real.exp (-(ρ * ‖postVel v vs σ‖ ^ 2)))
  have hF : Measurable (Function.uncurry F) := by
    have hK := K.measurable_B_comp hk h.measurable_ang
      (measurable_fst.sub_const vs : Measurable (fun p : Vel d × S => p.1 - vs))
      (measurable_subtype_coe.comp measurable_snd)
    exact (hK.mul (by fun_prop) |>.mul (by fun_prop)).ennreal_ofReal
  have he (v : Vel d) (σ : S) : U ((v, vs), σ) * G ((v, vs), σ) =
      F v σ * ENNReal.ofReal (g vs ^ 2) := by
    dsimp [G, U, F, mixedGaussianSquare, collisionPair]
    rw [← ENNReal.ofReal_mul (K.B_nonneg _ _), ← ENNReal.ofReal_mul
      (mul_nonneg (mul_nonneg (K.B_nonneg _ _) (le_min (sq_nonneg _) zero_le_one))
        (Real.exp_nonneg _))]
    congr 1
    ring
  simp_rw [he, lintegral_mul_const _ hF.of_uncurry_left]
  have hFo : Measurable (fun v => ∫⁻ σ, F v σ ∂sphereMeasure d) :=
    hF.lintegral_prod_right'
  rw [lintegral_mul_const _ hFo,
    ENNReal.ofReal_mul (bracket_rpow_nonneg _ _), ← mul_assoc]
  exact mul_le_mul_left (hest vs) _

/-- The even mixed Gaussian remainder costs only the squared weighted
velocity norm of order `γ + 2s`. The collision symmetries interchange
the two velocity squares produced by the scalar product. -/
theorem NonCutoff.HasAngularTailBound.exists_lintegral_abs_evenMixedGaussianRemainder_le
    [NeZero d] {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K) (hd : 2 ≤ d)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : -(d : ℝ) < γ + 2 * s)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {g : Vel d → ℝ}, Measurable g →
      (∫⁻ x : Z, ENNReal.ofReal (|evenMixedGaussianRemainder (collisionPair x)| *
        |g (postVel x.1.1 x.1.2 x.2) * g x.1.2|) ∂K.collisionMeasure) ≤
        D * weightedVelocityEnergy (γ + 2 * s) g := by
  obtain ⟨B, hB, hest⟩ := h.exists_lintegral_mixedGaussianSquare_le
    hfwd hd hs₀ hs hγ hk hkin (ρ := 1 / 80) (by norm_num)
  obtain ⟨A, hA, hgauss⟩ := exists_evenMixedGaussianRemainder_bound d
  refine ⟨ENNReal.ofReal A * (2 * B), by finiteness, fun {g} hg => ?_⟩
  let H := mixedGaussianSquare (1 / 80) g
  let T (p : P × P) := (p.2.swap, p.1.swap)
  have hH : Measurable H := measurable_mixedGaussianSquare _ hg
  have hsym : (∫⁻ x : Z, H (T (collisionPair x)) ∂K.collisionMeasure) =
      ∫⁻ x : Z, H (collisionPair x) ∂K.collisionMeasure :=
    lintegral_collisionPair_reverse_eq K hk h.measurable_ang hH
  have hpoint : ∀ᵐ x : Z ∂K.collisionMeasure,
      ENNReal.ofReal (|evenMixedGaussianRemainder (collisionPair x)| *
        |g (postVel x.1.1 x.1.2 x.2) * g x.1.2|) ≤
      ENNReal.ofReal A * (H (collisionPair x) + H (T (collisionPair x))) := by
    filter_upwards [collisionMeasure_ae_forward K hk h.measurable_ang hfwd] with x hx
    rcases x with ⟨⟨v, w⟩, σ⟩
    let u := postVel v w σ
    let M := min (‖u - v‖ ^ 2) 1
    let U := Real.exp (-(1 / 80 * ‖u‖ ^ 2))
    let W := Real.exp (-(1 / 80 * ‖w‖ ^ 2))
    have hM : 0 ≤ M := le_min (sq_nonneg _) zero_le_one
    have hU : 0 ≤ U := Real.exp_nonneg _
    have hW : 0 ≤ W := Real.exp_nonneg _
    have hU1 : U ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hW1 : W ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hG := hgauss v w σ (norm_eq_of_mem_sphere σ) hx
    change |evenMixedGaussianRemainder ((v, w), (u, postVelStar v w σ))| ≤ _ at hG
    rw [norm_sub_rev v u, show -(‖u‖ ^ 2 + ‖w‖ ^ 2) / 80 =
      -(1 / 80 * ‖u‖ ^ 2) + -(1 / 80 * ‖w‖ ^ 2) by ring, Real.exp_add] at hG
    have hsq : |g u * g w| ≤ g u ^ 2 + g w ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|g u| - |g w|), sq_abs (g u), sq_abs (g w)]
    have hb : U * W * |g u * g w| ≤ U * g w ^ 2 + W * g u ^ 2 := by
      calc
        _ ≤ U * W * (g u ^ 2 + g w ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (U * W) * g w ^ 2 + (W * U) * g u ^ 2 := by ring
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hU hW1) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hW hU1) (sq_nonneg _))
    have hmain : |evenMixedGaussianRemainder ((v, w), (u, postVelStar v w σ))| *
        |g u * g w| ≤ A * (M * U * g w ^ 2 + M * W * g u ^ 2) := by
      calc
        _ ≤ (A * M * (U * W)) * |g u * g w| :=
          mul_le_mul_of_nonneg_right hG (abs_nonneg _)
        _ = (A * M) * (U * W * |g u * g w|) := by ring
        _ ≤ (A * M) * (U * g w ^ 2 + W * g u ^ 2) :=
          mul_le_mul_of_nonneg_left hb (mul_nonneg hA hM)
        _ = _ := by ring
    change _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (M * U * g w ^ 2) +
      ENNReal.ofReal (min (‖w - postVelStar v w σ‖ ^ 2) 1 * W * g u ^ 2))
    rw [norm_sub_rev w (postVelStar v w σ), postVelStar_displacement_norm,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal hmain
  refine (lintegral_mono_ae hpoint).trans ?_
  have hm : Measurable (fun x : Z => H (collisionPair x)) := hH.comp
    continuous_collisionPair.measurable
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm, hsym,
    ← two_mul, mul_assoc, mul_assoc 2]
  exact mul_le_mul_right (mul_le_mul_right (hest hg) _) _

end KineticTheory.Boltzmann
