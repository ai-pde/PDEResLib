import PDEResLib.KineticTheory.Equations.Boltzmann.CollisionGeometry.Geometry
import PDEResLib.KineticTheory.Equations.Boltzmann.Cutoff.Basic
import PDEResLib.Toolkit.MeasureTheory.Integrals.SphereIntegrals

/-!
# Bobylev's formula: the exchange step

The Fourier transform of the Boltzmann operator, `⟨Q(f, g), e_ξ⟩` with the character
`e_ξ(v) = e^{−2πi⟪v, ξ⟫}`, is computed by Bobylev's remark (Bobylev 1975, (4); ADVW 2000,
appendix): for fixed `v, v⋆` and `u = v − v⋆`, the phase `⟪v′, ξ⟫ = (⟪v + v⋆, ξ⟫ + |u||ξ|⟪ξ̂, σ⟫)/2`
depends on `σ` only through `⟪ξ̂, σ⟫`, the kernel only through `⟪û, σ⟫`, and the exchange identity
`∫ F(⟪û, σ⟫, ⟪ξ̂, σ⟫) dσ = ∫ F(⟪ξ̂, σ⟫, ⟪û, σ⟫) dσ` (`PDEResLib.integral_toSphere_inner_inner_swap`)
moves the kernel onto `ξ̂`. The phase becomes `⟪v, ξ⁺⟫ + ⟪v⋆, ξ⁻⟫`
(`inner_postVel_zero_add_inner_postVelStar_zero`), with `ξ⁺ = postVel ξ 0 σ = (ξ + |ξ|σ)/2` and
`ξ⁻ = postVelStar ξ 0 σ = (ξ − |ξ|σ)/2`.

This file proves the exchange for every `v, v⋆, ξ` (`integral_B_smul_fourierChar_postVel_sub`,
no integrability needed) and, by Fubini, the common first step of the two Bobylev formulas
(`Bobylev/Maxwellian`, `Bobylev/KineticFactor`):

  `⟨Q(f, g), e_ξ⟩ = ∫_σ b(⟪ξ̂, σ⟫) ∫∫ f(v⋆) g(v) Φ(|v − v⋆|)
      (e^{−2πi(⟪v, ξ⁺⟫ + ⟪v⋆, ξ⁻⟫)} − e^{−2πi⟪v, ξ⟫}) dv⋆ dv dσ`

(`Cutoff.weakCollision_fourierChar_eq_integral_sphere`) under Grad's cutoff and absolute
convergence of `∫∫ |f(v⋆)| |g(v)| Φ(|v − v⋆|)`. No measurability of `Φ` or `b` is assumed: after
the exchange the angular factor depends on `σ` alone, and its measurability comes from Grad's
cutoff.

## Main statements

* `Cutoff.IsGradCutoff.integrable_ang`: `σ ↦ b(⟪ẑ, σ⟫)` is integrable for every `z`;
* `integral_B_smul_fourierChar_postVel_sub`: the exchange at fixed `v, v⋆`;
* `Cutoff.weakCollision_fourierChar_eq_integral_sphere`: the exchanged weak form.
-/

open MeasureTheory Metric FourierTransform
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- Under Grad's cutoff, `σ ↦ b(⟪ẑ, σ⟫)` is integrable on the sphere for every `z` (for `z = 0`
it is the constant `b(0)`). -/
theorem Cutoff.IsGradCutoff.integrable_ang {K : CollisionKernel d} (hK : Cutoff.IsGradCutoff K)
    (z : Vel d) :
    Integrable (fun σ : sphere (0 : Vel d) 1 => K.ang (⟪z, σ⟫ / ‖z‖)) (sphereMeasure d) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [inner_zero_left, zero_div]
    exact integrable_const _
  · simp only [inner_div_norm_eq_inner_inv_smul z]
    exact hK _ (norm_smul_inv_norm (𝕜 := ℝ) hz)

/-- `⟪v, ξ⁺⟫ + ⟪v, ξ⁻⟫ = ⟪v, ξ⟫`. -/
theorem inner_postVel_zero_add_inner_postVelStar_zero_self (v ξ σ : Vel d) :
    ⟪v, postVel ξ 0 σ⟫ + ⟪v, postVelStar ξ 0 σ⟫ = ⟪v, ξ⟫ := by
  rw [← inner_add_right, postVel_add_postVelStar, add_zero]

/-- **Bobylev's exchange** at fixed `v, v⋆` (Bobylev 1975, (4)): with `u = v − v⋆`,
`∫ B(u, σ) (e_ξ(v′) − e_ξ(v)) dσ =
  Φ(|u|) ∫ b(⟪ξ̂, σ⟫) (e^{−2πi(⟪v, ξ⁺⟫ + ⟪v⋆, ξ⁻⟫)} − e_ξ(v)) dσ`, `e_ξ(w) = e^{−2πi⟪w, ξ⟫}`.
It holds for every `v, v⋆, ξ` (both sides vanish when `u = 0` or `ξ = 0`) and every kernel; no
integrability is needed (it is an identity between Bochner integrals, both junk `0` together). -/
theorem integral_B_smul_fourierChar_postVel_sub (K : CollisionKernel d) (v vs ξ : Vel d) :
    ∫ σ : sphere (0 : Vel d) 1, K.B (v - vs) σ •
        ((𝐞 (-⟪postVel v vs σ, ξ⟫) : ℂ) - 𝐞 (-⟪v, ξ⟫)) ∂(sphereMeasure d) =
      K.kin ‖v - vs‖ • ∫ σ : sphere (0 : Vel d) 1, K.ang (⟪ξ, σ⟫ / ‖ξ‖) •
        ((𝐞 (-(⟪v, postVel ξ 0 σ⟫ + ⟪vs, postVelStar ξ 0 σ⟫)) : ℂ) - 𝐞 (-⟪v, ξ⟫))
        ∂(sphereMeasure d) := by
  rcases eq_or_ne v vs with rfl | huv
  · have h : ∀ σ : Vel d, postVel v v σ = v := fun σ => by
      rw [postVel, sub_self, norm_zero, zero_div, zero_smul, add_zero, ← two_smul ℝ v, smul_smul]
      norm_num
    simp [h, inner_postVel_zero_add_inner_postVelStar_zero_self]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [postVel, postVelStar]
  set u := v - vs with hu
  have hu0 : u ≠ 0 := sub_ne_zero.2 huv
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
  have hξn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  set F : ℝ → ℝ → ℂ := fun s t => (K.kin ‖u‖ * K.ang s) •
    ((𝐞 (-((⟪v + vs, ξ⟫ + ‖u‖ * ‖ξ‖ * t) / 2)) : ℂ) - 𝐞 (-⟪v, ξ⟫)) with hF
  have hl : ∀ σ : Vel d, ‖ξ‖ * ⟪‖ξ‖⁻¹ • ξ, σ⟫ = ⟪σ, ξ⟫ := fun σ => by
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hξn, one_mul, real_inner_comm]
  have hk : ∀ σ : Vel d, ‖u‖ * ⟪‖u‖⁻¹ • u, σ⟫ = ⟪σ, v - vs⟫ := fun σ => by
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hun, one_mul, real_inner_comm]
  calc ∫ σ : sphere (0 : Vel d) 1, K.B u σ •
        ((𝐞 (-⟪postVel v vs σ, ξ⟫) : ℂ) - 𝐞 (-⟪v, ξ⟫)) ∂(sphereMeasure d)
      = ∫ σ : sphere (0 : Vel d) 1, F ⟪‖u‖⁻¹ • u, σ⟫ ⟪‖ξ‖⁻¹ • ξ, σ⟫ ∂(sphereMeasure d) := by
        refine integral_congr_ae (ae_of_all _ fun σ => ?_)
        simp only [hF, CollisionKernel.B, inner_div_norm_eq_inner_inv_smul, inner_postVel,
          mul_assoc, hl]
        rw [← hu]
    _ = ∫ σ : sphere (0 : Vel d) 1, F ⟪‖ξ‖⁻¹ • ξ, σ⟫ ⟪‖u‖⁻¹ • u, σ⟫ ∂(sphereMeasure d) :=
        PDEResLib.integral_toSphere_inner_inner_swap
          (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hun, norm_smul, norm_inv,
            norm_norm, inv_mul_cancel₀ hξn]) F
    _ = _ := by
        rw [← integral_smul]
        refine integral_congr_ae (ae_of_all _ fun σ => ?_)
        simp only [hF, inner_div_norm_eq_inner_inv_smul, smul_smul,
          inner_postVel_zero_add_inner_postVelStar_zero, mul_comm ‖u‖ ‖ξ‖, mul_assoc, hk]

/-- **The exchanged weak form** (first step of Bobylev's formula): under Grad's cutoff and absolute
convergence of `∫∫ |f(v⋆)| |g(v)| Φ(|v − v⋆|)`,
`⟨Q(f, g), e_ξ⟩ = ∫_σ b(⟪ξ̂, σ⟫) ∫∫ f(v⋆) g(v) Φ(|v − v⋆|)
  (e^{−2πi(⟪v, ξ⁺⟫ + ⟪v⋆, ξ⁻⟫)} − e^{−2πi⟪v, ξ⟫}) dv⋆ dv dσ`, for every `ξ`. -/
theorem Cutoff.weakCollision_fourierChar_eq_integral_sphere {K : CollisionKernel d}
    (hK : Cutoff.IsGradCutoff K) {f g : Vel d → ℝ}
    (hfg : Integrable (fun p : Vel d × Vel d => f p.2 * g p.1 * K.kin ‖p.1 - p.2‖)
      ((volume : Measure (Vel d)).prod volume)) (ξ : Vel d) :
    Cutoff.weakCollision K f g (fun v => (𝐞 (-⟪v, ξ⟫) : ℂ)) =
      ∫ σ : sphere (0 : Vel d) 1, K.ang (⟪ξ, σ⟫ / ‖ξ‖) •
        ∫ p : Vel d × Vel d, ((f p.2 * g p.1 * K.kin ‖p.1 - p.2‖ : ℝ) : ℂ) *
          ((𝐞 (-(⟪p.1, postVel ξ 0 σ⟫ + ⟪p.2, postVelStar ξ 0 σ⟫)) : ℂ) - 𝐞 (-⟪p.1, ξ⟫))
          ∂((volume : Measure (Vel d)).prod volume) ∂(sphereMeasure d) := by
  set μ : Measure (Vel d × Vel d) := (volume : Measure (Vel d)).prod volume with hμ
  set w : Vel d × Vel d → ℂ := fun p => ((f p.2 * g p.1 * K.kin ‖p.1 - p.2‖ : ℝ) : ℂ) with hw
  set a : sphere (0 : Vel d) 1 → ℝ := fun σ => K.ang (⟪ξ, σ⟫ / ‖ξ‖) with ha
  set P : (Vel d × Vel d) × sphere (0 : Vel d) 1 → ℂ := fun q =>
    (𝐞 (-(⟪q.1.1, postVel ξ 0 q.2⟫ + ⟪q.1.2, postVelStar ξ 0 q.2⟫)) : ℂ) - 𝐞 (-⟪q.1.1, ξ⟫)
    with hP
  set G : (Vel d × Vel d) × sphere (0 : Vel d) 1 → ℂ := fun q => a q.2 • (w q.1 * P q) with hG
  have hPc : Continuous P := by
    simp only [hP]
    fun_prop
  have hPb : ∀ q, ‖P q‖ ≤ 2 := fun q => (norm_sub_le _ _).trans
    (by rw [Circle.norm_coe, Circle.norm_coe]; norm_num)
  have hGint : Integrable G (μ.prod (sphereMeasure d)) := by
    have h1 := (hfg.ofReal (𝕜 := ℂ)).mul_prod ((hK.integrable_ang ξ).ofReal (𝕜 := ℂ))
    refine (h1.mul_bdd hPc.aestronglyMeasurable (ae_of_all _ fun q => hPb q)).congr
      (ae_of_all _ fun q => ?_)
    simp only [hG, hw, ha, Complex.real_smul]
    ac_rfl
  have hin : ∀ v vs, ∫ σ, (K.B (v - vs) σ * f vs * g v) •
      ((𝐞 (-⟪postVel v vs σ, ξ⟫) : ℂ) - 𝐞 (-⟪v, ξ⟫)) ∂(sphereMeasure d) =
      ∫ σ, G ((v, vs), σ) ∂(sphereMeasure d) := fun v vs => by
    have h : ∀ σ : sphere (0 : Vel d) 1, (K.B (v - vs) σ * f vs * g v) •
        ((𝐞 (-⟪postVel v vs σ, ξ⟫) : ℂ) - 𝐞 (-⟪v, ξ⟫)) = (f vs * g v) •
          (K.B (v - vs) σ • ((𝐞 (-⟪postVel v vs σ, ξ⟫) : ℂ) - 𝐞 (-⟪v, ξ⟫))) :=
      fun σ => by rw [smul_smul]; ring_nf
    rw [integral_congr_ae (ae_of_all _ h), integral_smul, integral_B_smul_fourierChar_postVel_sub,
      smul_smul, Complex.real_smul]
    simp only [hG, ← mul_smul_comm]
    rw [integral_const_mul]
  have hsplit : ∀ σ, ∫ p, G (p, σ) ∂μ = a σ • ∫ p, w p * P (p, σ) ∂μ := fun σ => by
    simp only [hG]
    rw [integral_smul]
  unfold Cutoff.weakCollision
  simp only [hin]
  rw [← integral_prod _ hGint.integral_prod_left, ← integral_prod G hGint,
    integral_prod_symm G hGint]
  simp only [hsplit]
  rfl

end KineticTheory.Boltzmann
