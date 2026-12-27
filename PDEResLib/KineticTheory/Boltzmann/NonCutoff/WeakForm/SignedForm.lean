import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Group.Prod
import PDEResLib.KineticTheory.Boltzmann.WeakForm

/-!
# The weak form with a signed kinetic factor

He's proof of the sharp upper bounds (He 2018, §2, the terms `W¹`, `W⁴` of (2.3) and Lemmas 2.1,
2.2) works with collision kernels `Φ̃(|v − v⋆|) b(cos θ)` whose kinetic factor `Φ̃ = F̃_p Φ_k` (a
Littlewood–Paley piece of a localized `Φ`) takes both signs, whereas `CollisionKernel` requires
`Φ ≥ 0`. Since `Φ(|v − v⋆|)` does not depend on `σ`, it factors out of the angular integrals of the
cancellation form, so the weak form extends to every real kinetic factor `Φ`:

  `⟨Q_Φ(f, g), φ⟩ = ∫∫ Φ(|v − v⋆|) f(v⋆) g(v)
      [∫_σ b (φ(v′) − φ(v) − Dφ(v)(v′ − v) 1_{|v′−v| ≤ 1}) dσ + Dφ(v)(M_b(v − v⋆))] dv⋆ dv`,

where the angular integrals are those of the kernel `b(cos θ)` with unit kinetic factor
(`CollisionKernel.angularKernel`). Following decision H-5 of the design note, estimates are proved
for the angular truncations `b 1_{θ > ε}` (where the naive form `Cutoff.signedWeakCollision`
converges absolutely) and passed to the limit.

## Main definitions

* `CollisionKernel.angularKernel K`: the kernel with the angular part of `K` and `Φ ≡ 1`;
* `signedWeakCollision K Φ f g φ`: the weak form for the kernel `Φ(|z|) b(cos θ)`, `b = K.ang`,
  `Φ : ℝ → ℝ` (the kinetic part `K.kin` is not used);
* `Cutoff.signedWeakCollision K Φ f g φ`: the naive form `∫∫∫ Φ b f⋆ g (φ′ − φ)`.

## Main statements

* Consistency with `CollisionKernel`: `weakCollision_eq_signedWeakCollision` (`Φ = K.kin`; no
  hypotheses), `weakCollision_eq_signedWeakCollision_of_ang_eq`, and the cutoff version
  `Cutoff.weakCollision_eq_signedWeakCollision`;
* `signedWeakCollision_eq_cutoff_signedWeakCollision`: the two forms agree under Grad's cutoff, for
  every continuous `φ`, every `Φ` and every `f, g`;
* `norm_signedWeakCollision_le`, linearity in `Φ` (`signedWeakCollision_add`, `_neg`, `_sub`);
* `tendsto_signedWeakCollision_angularTruncation`: the truncation theorem for signed factors;
* the **assembly lemmas** `norm_signedWeakCollision_le_of_angularTruncation` and
  `norm_weakCollision_le_of_angularTruncation`: a bound proved for every truncated kernel passes
  to the limit.

## Hypotheses

Kernel: finite momentum transfer (ADVW (10)) and measurability of `Φ`; no sign, growth or
smoothness condition on `Φ` and no forward support. Moments: integrability of
`f(v⋆) g(v) Φ(|v − v⋆|)(1 + |v − v⋆|⁻¹) w_b(v − v⋆)`, `w_b` the remainder weight of the angular
kernel (`remainderWeight K = Φ · w_b`); the same hypothesis as the truncation theorem of
`Boltzmann/WeakForm` with `Φ` replaced by `|Φ|`.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-! ### The angular kernel -/

/-- The kernel `b(⟪ẑ, σ⟫)` with the angular part of `K` and kinetic factor `Φ ≡ 1`. -/
def CollisionKernel.angularKernel (K : CollisionKernel d) : CollisionKernel d where
  kin _ := 1
  ang := K.ang
  kin_nonneg _ := zero_le_one
  ang_nonneg := K.ang_nonneg

namespace CollisionKernel

variable (K : CollisionKernel d)

/-- `K.angularKernel.kin r` equals one. -/
@[simp] theorem angularKernel_kin (r : ℝ) : K.angularKernel.kin r = 1 := rfl

/-- `K.angularKernel.ang` equals `K.ang`. -/
@[simp] theorem angularKernel_ang : K.angularKernel.ang = K.ang := rfl

/-- `K.angularKernel.B z σ` equals `K.ang (⟪z, σ⟫ / ‖z‖)`. -/
theorem angularKernel_B (z σ : Vel d) : K.angularKernel.B z σ = K.ang (⟪z, σ⟫ / ‖z‖) :=
  one_mul _

/-- `K.B z σ` equals `K.kin ‖z‖ * K.angularKernel.B z σ`. -/
theorem B_eq_kin_mul_angularKernel_B (z σ : Vel d) :
    K.B z σ = K.kin ‖z‖ * K.angularKernel.B z σ := by
  rw [angularKernel_B]
  rfl

/-- If `K.ang = K'.ang`, then `K.angularKernel` equals `K'.angularKernel`. -/
theorem angularKernel_congr {K K' : CollisionKernel d} (h : K.ang = K'.ang) :
    K.angularKernel = K'.angularKernel := by
  cases K
  cases K'
  cases h
  rfl

/-- `(K.angularTruncation ε).angularKernel` equals `K.angularKernel.angularTruncation ε`. -/
theorem angularKernel_angularTruncation (ε : ℝ) :
    (K.angularTruncation ε).angularKernel = K.angularKernel.angularTruncation ε := rfl

end CollisionKernel

/-- The angular part of a collision kernel with finite momentum transfer also has finite momentum
transfer. -/
theorem HasFiniteMomentumTransfer.angularKernel {K : CollisionKernel d}
    (hK : HasFiniteMomentumTransfer K) : HasFiniteMomentumTransfer K.angularKernel :=
  ⟨hK.measurable_ang, hK.integrable⟩

/-- If `K` satisfies the Grad angular cutoff condition, then `K.angularKernel` satisfies the Grad
angular cutoff condition. -/
theorem Cutoff.IsGradCutoff.angularKernel {K : CollisionKernel d} (hK : Cutoff.IsGradCutoff K) :
    Cutoff.IsGradCutoff K.angularKernel :=
  hK

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The kinetic factor factors out of the angular remainder. -/
theorem angularRemainder_eq_kin_smul (K : CollisionKernel d) (φ : Vel d → E) (v vs : Vel d)
    (σ : sphere (0 : Vel d) 1) :
    angularRemainder K φ v vs σ = K.kin ‖v - vs‖ • angularRemainder K.angularKernel φ v vs σ := by
  simp only [angularRemainder, K.B_eq_kin_mul_angularKernel_B, mul_smul]

/-- The kinetic factor factors out of the momentum transfer. -/
theorem momentumTransfer_eq_kin_smul (K : CollisionKernel d) (z : Vel d) :
    momentumTransfer K z = K.kin ‖z‖ • momentumTransfer K.angularKernel z := by
  have h : ∀ σ : sphere (0 : Vel d) 1,
      (if ‖postVelStar z 0 σ‖ ≤ 1 then K.B z σ * (1 - ⟪z, σ⟫ / ‖z‖) else 0) =
        K.kin ‖z‖ * if ‖postVelStar z 0 σ‖ ≤ 1 then
          K.angularKernel.B z σ * (1 - ⟪z, σ⟫ / ‖z‖) else 0 := fun σ => by
    split_ifs
    · rw [K.B_eq_kin_mul_angularKernel_B, mul_assoc]
    · rw [mul_zero]
  rw [momentumTransfer, momentumTransfer, smul_smul, integral_congr_ae (ae_of_all _ h),
    integral_const_mul]
  congr 1
  ring

/-- The kinetic factor factors out of the remainder weight: `w = Φ(|z|) w_b`. -/
theorem remainderWeight_eq_kin_mul (K : CollisionKernel d) (z : Vel d) :
    remainderWeight K z = K.kin ‖z‖ * remainderWeight K.angularKernel z := by
  simp only [remainderWeight, K.B_eq_kin_mul_angularKernel_B, mul_assoc, integral_const_mul]

/-! ### Definitions -/

/-- The **weak form with a signed kinetic factor** `Φ : ℝ → ℝ` and the angular part `b = K.ang`
of `K` (the kinetic part `K.kin` is not used), in cancellation form:
`∫∫ Φ(|v − v⋆|) f(v⋆) g(v) [∫_σ b (φ(v′) − φ(v) − Dφ(v)(v′ − v) 1_{|v′−v| ≤ 1}) dσ
  + Dφ(v)(M_b(v − v⋆))] dv⋆ dv`. For `Φ = K.kin` it is `weakCollision K`
(`weakCollision_eq_signedWeakCollision`). -/
def signedWeakCollision (K : CollisionKernel d) (Φ : ℝ → ℝ) (f g : Vel d → ℝ) (φ : Vel d → E) :
    E :=
  ∫ v, ∫ vs, (Φ ‖v - vs‖ * (f vs * g v)) •
    ((∫ σ, angularRemainder K.angularKernel φ v vs σ ∂(sphereMeasure d)) +
      fderiv ℝ φ v (momentumTransfer K.angularKernel (v - vs)))

/-- The **naive weak form with a signed kinetic factor**
`∫∫∫ Φ(|v − v⋆|) b(cos θ) f(v⋆) g(v) (φ(v′) − φ(v)) dσ dv⋆ dv` (He 2018, (2.3)), absolutely
convergent for cutoff angular parts. -/
def Cutoff.signedWeakCollision (K : CollisionKernel d) (Φ : ℝ → ℝ) (f g : Vel d → ℝ)
    (φ : Vel d → E) : E :=
  ∫ v, ∫ vs, ∫ σ, (Φ ‖v - vs‖ * K.angularKernel.B (v - vs) σ * f vs * g v) •
    (φ (postVel v vs σ) - φ v) ∂(sphereMeasure d)

/-! ### Consistency -/

variable {K K' : CollisionKernel d} {Φ Ψ : ℝ → ℝ} {f g : Vel d → ℝ} {φ : Vel d → E}

/-- The signed weak form depends only on the angular part. -/
theorem signedWeakCollision_congr_ang (h : K.ang = K'.ang) :
    signedWeakCollision K Φ f g φ = signedWeakCollision K' Φ f g φ := by
  rw [signedWeakCollision, signedWeakCollision, CollisionKernel.angularKernel_congr h]

/-- For `Φ = K.kin` the signed weak form is `weakCollision K` (no hypotheses). -/
theorem weakCollision_eq_signedWeakCollision (K : CollisionKernel d) (f g : Vel d → ℝ)
    (φ : Vel d → E) : weakCollision K f g φ = signedWeakCollision K K.kin f g φ := by
  refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun vs => ?_))
  simp only [angularRemainder_eq_kin_smul K φ v vs, momentumTransfer_eq_kin_smul K (v - vs),
    integral_smul, map_smul, ← smul_add, smul_smul]
  ring_nf

/-- A collision kernel `K'` with the angular part of `K`: `⟨Q_{K'}(f, g), φ⟩` is the signed weak
form of `K` with `Φ = K'.kin`. -/
theorem weakCollision_eq_signedWeakCollision_of_ang_eq (h : K'.ang = K.ang) (f g : Vel d → ℝ)
    (φ : Vel d → E) : weakCollision K' f g φ = signedWeakCollision K K'.kin f g φ :=
  (weakCollision_eq_signedWeakCollision K' f g φ).trans (signedWeakCollision_congr_ang h)

/-- `Cutoff.weakCollision K f g φ` equals `Cutoff.signedWeakCollision K K.kin f g φ`. -/
theorem Cutoff.weakCollision_eq_signedWeakCollision (K : CollisionKernel d) (f g : Vel d → ℝ)
    (φ : Vel d → E) : Cutoff.weakCollision K f g φ = Cutoff.signedWeakCollision K K.kin f g φ := by
  simp only [Cutoff.weakCollision, Cutoff.signedWeakCollision, K.B_eq_kin_mul_angularKernel_B]

/-- **Cutoff consistency**: under Grad's cutoff the signed weak form is the naive one, for every
continuous `φ`, every `Φ` and every `f, g` (the inner integrals agree for every `v, v⋆`). -/
theorem signedWeakCollision_eq_cutoff_signedWeakCollision [CompleteSpace E]
    (hK : Cutoff.IsGradCutoff K) (hφ : Continuous φ) (Φ : ℝ → ℝ) (f g : Vel d → ℝ) :
    signedWeakCollision K Φ f g φ = Cutoff.signedWeakCollision K Φ f g φ := by
  refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun vs => ?_))
  have h : ∀ σ : sphere (0 : Vel d) 1,
      (Φ ‖v - vs‖ * K.angularKernel.B (v - vs) σ * f vs * g v) • (φ (postVel v vs σ) - φ v) =
        (Φ ‖v - vs‖ * (f vs * g v)) •
          (K.angularKernel.B (v - vs) σ • (φ (postVel v vs σ) - φ v)) :=
    fun σ => by rw [smul_smul]; ring_nf
  simp only
  rw [integral_congr_ae (ae_of_all _ h), integral_smul,
    integral_B_smul_sub_eq K.angularKernel hφ (fderiv ℝ φ v) v vs
      (hK.angularKernel.integrable_B _)]
  rfl

/-! ### Absolute convergence and linearity -/

section Bounds

variable {C₀ C₁ : ℝ} {L : ℝ≥0}

/-- The integrand `(v, v⋆) ↦ Φ f(v⋆) g(v) [∫ R_b dσ + Dφ(v) M_b(v − v⋆)]`. -/
private def signedIntegrand (K : CollisionKernel d) (Φ : ℝ → ℝ) (f g : Vel d → ℝ)
    (φ : Vel d → E) (p : Vel d × Vel d) : E :=
  (Φ ‖p.1 - p.2‖ * (f p.2 * g p.1)) •
    ((∫ σ, angularRemainder K.angularKernel φ p.1 p.2 σ ∂(sphereMeasure d)) +
      fderiv ℝ φ p.1 (momentumTransfer K.angularKernel (p.1 - p.2)))

/-- The moment weight `f(v⋆) g(v) Φ(|z|) (1 + |z|⁻¹) w_b(z)`, `z = v − v⋆`. -/
private def signedWeight (K : CollisionKernel d) (Φ : ℝ → ℝ) (f g : Vel d → ℝ)
    (p : Vel d × Vel d) : ℝ :=
  f p.2 * g p.1 * (Φ ‖p.1 - p.2‖ *
    ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K.angularKernel (p.1 - p.2)))

/-- Assume `K.ang` is measurable, `Φ` is measurable, `f` is almost everywhere measurable, `g` is
almost everywhere measurable, `φ` is continuous, and the Fréchet derivative of `φ` is continuous.
Then `signedIntegrand K Φ f g φ` is almost everywhere strongly measurable with respect to `(volume
: Measure (Vel d)).prod volume`. -/
private theorem aestronglyMeasurable_signedIntegrand (hb : Measurable K.ang) (hΦ : Measurable Φ)
    (hf : AEMeasurable f) (hg : AEMeasurable g) (hφ : Continuous φ)
    (hφ' : Continuous (fderiv ℝ φ)) :
    AEStronglyMeasurable (signedIntegrand K Φ f g φ) ((volume : Measure (Vel d)).prod volume) :=
  ((hΦ.comp (measurable_fst.sub measurable_snd).norm).aemeasurable.mul
    (hf.comp_snd.mul hg.comp_fst)).aestronglyMeasurable.smul
    (((stronglyMeasurable_angularRemainder K.angularKernel measurable_const hb hφ
      hφ').integral_prod_right').add
      ((continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
        ((hφ'.comp continuous_fst).stronglyMeasurable.prodMk
          ((measurable_momentumTransfer K.angularKernel measurable_const hb).comp
            (measurable_fst.sub measurable_snd)).stronglyMeasurable))).aestronglyMeasurable

/-- The norm of the signed collision integrand is controlled pointwise by the signed weight and
the test regularity constants. -/
private theorem norm_signedIntegrand_le (hK : HasFiniteMomentumTransfer K)
    (hK' : HasFiniteMomentumTransfer K') (hle : ∀ t, K'.ang t ≤ K.ang t)
    (hφ : Differentiable ℝ φ) (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀) (hφ₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ C₁)
    (hφ₂ : LipschitzWith L (fderiv ℝ φ)) (p : Vel d × Vel d) :
    ‖signedIntegrand K' Φ f g φ p‖ ≤ max (max (L : ℝ) (2 * C₀)) C₁ * ‖signedWeight K Φ f g p‖ := by
  have hleB : ∀ z σ, K'.angularKernel.B z σ ≤ K.angularKernel.B z σ := fun z σ => by
    simp only [CollisionKernel.angularKernel_B, hle]
  set w := remainderWeight K.angularKernel (p.1 - p.2)
  set ρ := ‖p.1 - p.2‖⁻¹
  have hw : 0 ≤ w := remainderWeight_nonneg _ _
  have hρ : 0 ≤ ρ := inv_nonneg.2 (norm_nonneg _)
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (hφ₁ 0)
  have hA := norm_integral_angularRemainder_le hK.angularKernel hleB hφ hφ₀ hφ₂ p.1 p.2
  have hB : ‖fderiv ℝ φ p.1 (momentumTransfer K'.angularKernel (p.1 - p.2))‖ ≤ C₁ * (ρ * w) :=
    ((fderiv ℝ φ p.1).le_opNorm _).trans (mul_le_mul (hφ₁ _)
      (norm_momentumTransfer_le hK.angularKernel hK'.angularKernel hleB _) (norm_nonneg _) hC₁)
  have hsum : max (L : ℝ) (2 * C₀) * w + C₁ * (ρ * w) ≤
      max (max (L : ℝ) (2 * C₀)) C₁ * ((1 + ρ) * w) := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left (max (L : ℝ) (2 * C₀)) C₁) hw
    have h2 := mul_le_mul_of_nonneg_right (le_max_right (max (L : ℝ) (2 * C₀)) C₁)
      (mul_nonneg hρ hw)
    nlinarith
  rw [signedIntegrand, signedWeight, norm_smul, norm_mul (f p.2 * g p.1), norm_mul (Φ _),
    norm_mul (Φ _), Real.norm_of_nonneg (mul_nonneg (by positivity) hw)]
  calc ‖Φ ‖p.1 - p.2‖‖ * ‖f p.2 * g p.1‖ *
        ‖(∫ σ, angularRemainder K'.angularKernel φ p.1 p.2 σ ∂(sphereMeasure d)) +
          fderiv ℝ φ p.1 (momentumTransfer K'.angularKernel (p.1 - p.2))‖
      ≤ ‖Φ ‖p.1 - p.2‖‖ * ‖f p.2 * g p.1‖ * (max (L : ℝ) (2 * C₀) * w + C₁ * (ρ * w)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hA hB)) (by positivity)
    _ ≤ ‖Φ ‖p.1 - p.2‖‖ * ‖f p.2 * g p.1‖ * (max (max (L : ℝ) (2 * C₀)) C₁ * ((1 + ρ) * w)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- The signed collision integrand is integrable under the stated bounds on the kernel, inputs,
and test. -/
private theorem integrable_signedIntegrand (hK : HasFiniteMomentumTransfer K)
    (hK' : HasFiniteMomentumTransfer K') (hle : ∀ t, K'.ang t ≤ K.ang t) (hΦ : Measurable Φ)
    (hf : AEMeasurable f) (hg : AEMeasurable g) (hφ : Differentiable ℝ φ)
    (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀) (hφ₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ C₁) (hφ₂ : LipschitzWith L (fderiv ℝ φ))
    (hfg : Integrable (signedWeight K Φ f g)) :
    Integrable (signedIntegrand K' Φ f g φ) ((volume : Measure (Vel d)).prod volume) :=
  (hfg.norm.const_mul _).mono' (aestronglyMeasurable_signedIntegrand hK'.measurable_ang hΦ hf hg
    hφ.continuous hφ₂.continuous) (ae_of_all _ (norm_signedIntegrand_le hK hK' hle hφ hφ₀ hφ₁ hφ₂))

/-- If `signedIntegrand K Φ f g φ` is integrable with respect to `(volume : Measure (Vel d)).prod
volume`, then `signedWeakCollision K Φ f g φ` is the integral `∫ p, signedIntegrand K Φ f g φ p
∂(volume : Measure (Vel d)).prod volume`. -/
private theorem signedWeakCollision_eq_integral
    (hint : Integrable (signedIntegrand K Φ f g φ) ((volume : Measure (Vel d)).prod volume)) :
    signedWeakCollision K Φ f g φ =
      ∫ p, signedIntegrand K Φ f g φ p ∂(volume : Measure (Vel d)).prod volume := by
  rw [integral_prod _ hint]
  rfl

/-- **Absolute convergence**: under finite momentum transfer, for `φ ∈ W^{2,∞}` and the moment
`f(v⋆) g(v) Φ(|z|)(1 + |z|⁻¹) w_b(z) ∈ L¹`,
`|⟨Q_Φ(f, g), φ⟩| ≤ max(L, 2|φ|_∞, |Dφ|_∞) ∫∫ |f(v⋆) g(v) Φ(|z|)| (1 + |z|⁻¹) w_b(z)`. -/
theorem norm_signedWeakCollision_le (hK : HasFiniteMomentumTransfer K) (hΦ : Measurable Φ)
    (hf : AEMeasurable f) (hg : AEMeasurable g) (hφ : Differentiable ℝ φ)
    (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀) (hφ₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ C₁) (hφ₂ : LipschitzWith L (fderiv ℝ φ))
    (hfg : Integrable (fun p : Vel d × Vel d => f p.2 * g p.1 * (Φ ‖p.1 - p.2‖ *
      ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K.angularKernel (p.1 - p.2))))) :
    ‖signedWeakCollision K Φ f g φ‖ ≤ max (max (L : ℝ) (2 * C₀)) C₁ *
      ∫ p : Vel d × Vel d, ‖f p.2 * g p.1 * (Φ ‖p.1 - p.2‖ *
        ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K.angularKernel (p.1 - p.2)))‖ := by
  have hint := integrable_signedIntegrand hK hK (fun _ => le_rfl) hΦ hf hg hφ hφ₀ hφ₁ hφ₂ hfg
  rw [signedWeakCollision_eq_integral hint, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hfg.norm.const_mul _)
    (ae_of_all _ (norm_signedIntegrand_le hK hK (fun _ => le_rfl) hφ hφ₀ hφ₁ hφ₂))

/-- `Φ ↦ ⟨Q_Φ(f, g), φ⟩` is additive on kinetic factors with the moment of
`norm_signedWeakCollision_le`. -/
theorem signedWeakCollision_add (hK : HasFiniteMomentumTransfer K) (hΦ : Measurable Φ)
    (hΨ : Measurable Ψ) (hf : AEMeasurable f) (hg : AEMeasurable g) (hφ : Differentiable ℝ φ)
    (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀) (hφ₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ C₁) (hφ₂ : LipschitzWith L (fderiv ℝ φ))
    (hfgΦ : Integrable (fun p : Vel d × Vel d => f p.2 * g p.1 * (Φ ‖p.1 - p.2‖ *
      ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K.angularKernel (p.1 - p.2)))))
    (hfgΨ : Integrable (fun p : Vel d × Vel d => f p.2 * g p.1 * (Ψ ‖p.1 - p.2‖ *
      ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K.angularKernel (p.1 - p.2))))) :
    signedWeakCollision K (Φ + Ψ) f g φ =
      signedWeakCollision K Φ f g φ + signedWeakCollision K Ψ f g φ := by
  have h1 := integrable_signedIntegrand hK hK (fun _ => le_rfl) hΦ hf hg hφ hφ₀ hφ₁ hφ₂ hfgΦ
  have h2 := integrable_signedIntegrand hK hK (fun _ => le_rfl) hΨ hf hg hφ hφ₀ hφ₁ hφ₂ hfgΨ
  have h12 : signedIntegrand K (Φ + Ψ) f g φ =
      signedIntegrand K Φ f g φ + signedIntegrand K Ψ f g φ := by
    ext p
    simp only [signedIntegrand, Pi.add_apply, add_mul, add_smul]
  rw [signedWeakCollision_eq_integral h1, signedWeakCollision_eq_integral h2,
    signedWeakCollision_eq_integral (h12 ▸ h1.add h2), h12]
  exact integral_add h1 h2

/-- `signedWeakCollision` commutes with negation. -/
theorem signedWeakCollision_neg (K : CollisionKernel d) (Φ : ℝ → ℝ) (f g : Vel d → ℝ)
    (φ : Vel d → E) : signedWeakCollision K (-Φ) f g φ = -signedWeakCollision K Φ f g φ := by
  simp only [signedWeakCollision, Pi.neg_apply, neg_mul, neg_smul, integral_neg]

/-- The signed weak collision pairing is additive under subtraction in its kinetic weight. -/
theorem signedWeakCollision_sub (hK : HasFiniteMomentumTransfer K) (hΦ : Measurable Φ)
    (hΨ : Measurable Ψ) (hf : AEMeasurable f) (hg : AEMeasurable g) (hφ : Differentiable ℝ φ)
    (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀) (hφ₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ C₁) (hφ₂ : LipschitzWith L (fderiv ℝ φ))
    (hfgΦ : Integrable (fun p : Vel d × Vel d => f p.2 * g p.1 * (Φ ‖p.1 - p.2‖ *
      ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K.angularKernel (p.1 - p.2)))))
    (hfgΨ : Integrable (fun p : Vel d × Vel d => f p.2 * g p.1 * (Ψ ‖p.1 - p.2‖ *
      ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K.angularKernel (p.1 - p.2))))) :
    signedWeakCollision K (Φ - Ψ) f g φ =
      signedWeakCollision K Φ f g φ - signedWeakCollision K Ψ f g φ := by
  have hfgΨ' : Integrable (fun p : Vel d × Vel d => f p.2 * g p.1 * ((-Ψ) ‖p.1 - p.2‖ *
      ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K.angularKernel (p.1 - p.2)))) :=
    hfgΨ.neg.congr (ae_of_all _ fun p => by simp only [Pi.neg_apply]; ring)
  rw [sub_eq_add_neg, signedWeakCollision_add hK hΦ hΨ.neg hf hg hφ hφ₀ hφ₁ hφ₂ hfgΦ hfgΨ',
    signedWeakCollision_neg, ← sub_eq_add_neg]

end Bounds

/-! ### The truncation theorem and the assembly lemmas -/

section Truncation

variable [CompleteSpace E] {C₀ C₁ : ℝ} {L : ℝ≥0}

/-- **Truncation theorem for signed kinetic factors**: the naive signed weak forms of the angular
truncations `b 1_{θ > ε}` converge to the signed weak form as `ε → 0⁺`. -/
theorem tendsto_signedWeakCollision_angularTruncation (hK : HasFiniteMomentumTransfer K)
    (hΦ : Measurable Φ) (hf : AEMeasurable f) (hg : AEMeasurable g) (hφ : Differentiable ℝ φ)
    (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀) (hφ₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ C₁) (hφ₂ : LipschitzWith L (fderiv ℝ φ))
    (hfg : Integrable (fun p : Vel d × Vel d => f p.2 * g p.1 * (Φ ‖p.1 - p.2‖ *
      ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K.angularKernel (p.1 - p.2))))) :
    Tendsto (fun ε => Cutoff.signedWeakCollision (K.angularTruncation ε) Φ f g φ) (𝓝[>] 0)
      (𝓝 (signedWeakCollision K Φ f g φ)) := by
  have hint : ∀ ε, Integrable (signedIntegrand (K.angularTruncation ε) Φ f g φ)
      ((volume : Measure (Vel d)).prod volume) := fun ε =>
    integrable_signedIntegrand hK (hK.angularTruncation ε) (K.angularTruncation_ang_le ε) hΦ hf
      hg hφ hφ₀ hφ₁ hφ₂ hfg
  rw [signedWeakCollision_eq_integral
    (integrable_signedIntegrand hK hK (fun _ => le_rfl) hΦ hf hg hφ hφ₀ hφ₁ hφ₂ hfg)]
  have heq : (fun ε => ∫ p, signedIntegrand (K.angularTruncation ε) Φ f g φ p
      ∂(volume : Measure (Vel d)).prod volume) =ᶠ[𝓝[>] 0]
      fun ε => Cutoff.signedWeakCollision (K.angularTruncation ε) Φ f g φ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← signedWeakCollision_eq_cutoff_signedWeakCollision
      (K.isGradCutoff_angularTruncation hK hε) hφ.continuous,
      signedWeakCollision_eq_integral (hint ε)]
  refine Tendsto.congr' heq (tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun ε => (hint ε).aestronglyMeasurable)
    (Eventually.of_forall fun ε => ae_of_all _ (norm_signedIntegrand_le hK
      (hK.angularTruncation ε) (K.angularTruncation_ang_le ε) hφ hφ₀ hφ₁ hφ₂))
    (hfg.norm.const_mul _) (ae_of_all _ fun p => ?_))
  simp only [signedIntegrand, CollisionKernel.angularKernel_angularTruncation]
  exact ((tendsto_integral_angularRemainder_angularTruncation hK.angularKernel hφ hφ₀ hφ₂ p.1
    p.2).add (((fderiv ℝ φ p.1).continuous.tendsto _).comp
      (tendsto_momentumTransfer_angularTruncation hK.angularKernel _))).const_smul _

/-- **Assembly lemma, signed form** (decision H-5): a bound proved for the naive forms of all
angular truncations `b 1_{θ > ε}` holds for the signed weak form. -/
theorem norm_signedWeakCollision_le_of_angularTruncation (hK : HasFiniteMomentumTransfer K)
    (hΦ : Measurable Φ) (hf : AEMeasurable f) (hg : AEMeasurable g) (hφ : Differentiable ℝ φ)
    (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀) (hφ₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ C₁) (hφ₂ : LipschitzWith L (fderiv ℝ φ))
    (hfg : Integrable (fun p : Vel d × Vel d => f p.2 * g p.1 * (Φ ‖p.1 - p.2‖ *
      ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K.angularKernel (p.1 - p.2)))))
    {M : ℝ} (hM : ∀ ε > 0, ‖Cutoff.signedWeakCollision (K.angularTruncation ε) Φ f g φ‖ ≤ M) :
    ‖signedWeakCollision K Φ f g φ‖ ≤ M :=
  le_of_tendsto (tendsto_signedWeakCollision_angularTruncation hK hΦ hf hg hφ hφ₀ hφ₁ hφ₂
    hfg).norm (eventually_nhdsWithin_of_forall hM)

/-- **Assembly lemma** (decision H-5): a bound proved for the naive weak forms of all angular
truncations `b 1_{θ > ε}` holds for `weakCollision`. -/
theorem norm_weakCollision_le_of_angularTruncation (hK : HasFiniteMomentumTransfer K)
    (hk : Measurable K.kin) (hf : AEMeasurable f) (hg : AEMeasurable g) (hφ : Differentiable ℝ φ)
    (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀) (hφ₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ C₁) (hφ₂ : LipschitzWith L (fderiv ℝ φ))
    (hfg : Integrable (fun p : Vel d × Vel d =>
      f p.2 * g p.1 * ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K (p.1 - p.2))))
    {M : ℝ} (hM : ∀ ε > 0, ‖Cutoff.weakCollision (K.angularTruncation ε) f g φ‖ ≤ M) :
    ‖weakCollision K f g φ‖ ≤ M :=
  le_of_tendsto (tendsto_weakCollision_angularTruncation hK hk hf hg hφ hφ₀ hφ₁ hφ₂ hfg).norm
    (eventually_nhdsWithin_of_forall hM)

end Truncation

section SchwartzContinuity

variable {K : CollisionKernel d} {Φ : ℝ → ℝ}

private theorem schwartz_seminorm_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d k n : ℕ) : SchwartzMap.seminorm ℝ k n (0 : 𝓢(Vel d, F)) = 0 :=
  map_zero (SchwartzMap.seminorm ℝ k n : Seminorm ℝ 𝓢(Vel d, F))

/-- Schwartz seminorms controlling the test and its first two derivatives. -/
private def collisionTestSeminorms (T : 𝓢(Vel d, ℂ)) : ℝ :=
  SchwartzMap.seminorm ℝ 2 0 T + 2 * SchwartzMap.seminorm ℝ 0 0 T +
    SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.fderivCLM ℝ (Vel d) ℂ T) +
    SchwartzMap.seminorm ℝ 0 0
      (SchwartzMap.fderivCLM ℝ (Vel d) (Vel d →L[ℝ] ℂ)
        (SchwartzMap.fderivCLM ℝ (Vel d) ℂ T))

/-- `(collisionTestSeminorms : 𝓢(Vel d, ℂ) → ℝ)` is continuous. -/
private theorem continuous_collisionTestSeminorms :
    Continuous (collisionTestSeminorms : 𝓢(Vel d, ℂ) → ℝ) := by
  unfold collisionTestSeminorms
  let D := SchwartzMap.fderivCLM ℝ (Vel d) ℂ
  let D₂ := SchwartzMap.fderivCLM ℝ (Vel d) (Vel d →L[ℝ] ℂ)
  have hc (k n : ℕ) : Continuous (SchwartzMap.seminorm ℝ k n : 𝓢(Vel d, ℂ) → ℝ) :=
    (schwartz_withSeminorms ℝ (Vel d) ℂ).continuous_seminorm (k, n)
  have hD : Continuous (SchwartzMap.seminorm ℝ 0 0 : 𝓢(Vel d, Vel d →L[ℝ] ℂ) → ℝ) :=
    (schwartz_withSeminorms ℝ (Vel d) (Vel d →L[ℝ] ℂ)).continuous_seminorm (0, 0)
  have hD₂ : Continuous (SchwartzMap.seminorm ℝ 0 0 :
      𝓢(Vel d, Vel d →L[ℝ] Vel d →L[ℝ] ℂ) → ℝ) :=
    (schwartz_withSeminorms ℝ (Vel d)
      (Vel d →L[ℝ] Vel d →L[ℝ] ℂ)).continuous_seminorm (0, 0)
  exact (((hc 2 0).add ((hc 0 0).const_mul 2)).add (hD.comp D.continuous)).add
    (hD₂.comp (D₂.continuous.comp D.continuous))

/-- The collision test seminorms control the test, its first derivative, and the Lipschitz
constant of that derivative. -/
private theorem collisionTestSeminorms_controls (T : 𝓢(Vel d, ℂ)) :
    let S := collisionTestSeminorms T
    (∀ v, ‖T v‖ ≤ S / 2) ∧ (∀ v, ‖fderiv ℝ T v‖ ≤ S) ∧
      LipschitzWith ⟨S, by dsimp [S, collisionTestSeminorms]; positivity⟩ (fderiv ℝ T) := by
  intro S
  let D := SchwartzMap.fderivCLM ℝ (Vel d) ℂ T
  let D₂ := SchwartzMap.fderivCLM ℝ (Vel d) (Vel d →L[ℝ] ℂ) D
  have h0 : 0 ≤ SchwartzMap.seminorm ℝ 2 0 T := apply_nonneg _ _
  have h1 : 0 ≤ SchwartzMap.seminorm ℝ 0 0 T := apply_nonneg _ _
  have hD : 0 ≤ SchwartzMap.seminorm ℝ 0 0 D := apply_nonneg _ _
  have hD₂ : 0 ≤ SchwartzMap.seminorm ℝ 0 0 D₂ := apply_nonneg _ _
  refine ⟨fun v => ?_, fun v => ?_, ?_⟩
  · have hb := SchwartzMap.norm_le_seminorm ℝ T v
    change ‖T v‖ ≤ (SchwartzMap.seminorm ℝ 2 0 T + 2 * SchwartzMap.seminorm ℝ 0 0 T +
      SchwartzMap.seminorm ℝ 0 0 D + SchwartzMap.seminorm ℝ 0 0 D₂) / 2
    linarith
  · have hb := SchwartzMap.norm_le_seminorm ℝ D v
    change ‖D v‖ ≤ SchwartzMap.seminorm ℝ 2 0 T + 2 * SchwartzMap.seminorm ℝ 0 0 T +
      SchwartzMap.seminorm ℝ 0 0 D + SchwartzMap.seminorm ℝ 0 0 D₂
    linarith
  · apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) D.differentiable
    intro v
    change ‖D₂ v‖₊ ≤ ⟨S, _⟩
    have hb := SchwartzMap.norm_le_seminorm ℝ D₂ v
    change ‖D₂ v‖ ≤ SchwartzMap.seminorm ℝ 2 0 T + 2 * SchwartzMap.seminorm ℝ 0 0 T +
      SchwartzMap.seminorm ℝ 0 0 D + SchwartzMap.seminorm ℝ 0 0 D₂
    linarith

/-- The weighted velocity remainder has an integral estimate in terms of the input norms and the
radial integral of the kernel weight. -/
private theorem signedWeight_integrable_bound {g H : Vel d → ℝ}
    (hg : Integrable g) (hH : Measurable H) {M : ℝ} (hM : ∀ v, ‖H v‖ ≤ M)
    (hI : Integrable (fun z : Vel d => Φ ‖z‖ *
      ((1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z))) :
    Integrable (signedWeight K Φ g H) ((volume : Measure (Vel d)).prod volume) ∧
      (∫ p, ‖signedWeight K Φ g H p‖ ∂((volume : Measure (Vel d)).prod volume)) ≤
        M * (∫ v, ‖g v‖) * ∫ z : Vel d, ‖Φ ‖z‖ *
          ((1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z)‖ := by
  let W (z : Vel d) := Φ ‖z‖ * ((1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z)
  let e (p : Vel d × Vel d) := (p.2, p.1 - p.2)
  have he : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    measurePreserving_prod_sub_swap _ _
  have hA := he.integrable_comp_of_integrable (hg.mul_prod hI)
  have hAm := ((hA.mul_bdd (hH.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun p => hM p.1))).congr (ae_of_all _ fun p => by
      change g p.2 * W (p.1 - p.2) * H p.1 = g p.2 * H p.1 * W (p.1 - p.2)
      ring)
  refine ⟨hAm, ?_⟩
  have hdom : ∀ p : Vel d × Vel d,
      ‖signedWeight K Φ g H p‖ ≤ M * (‖g (e p).1‖ * ‖W (e p).2‖) := by
    intro p
    change ‖g p.2 * H p.1 * W (p.1 - p.2)‖ ≤ M * (‖g p.2‖ * ‖W (p.1 - p.2)‖)
    rw [norm_mul (g p.2 * H p.1), norm_mul (g p.2), mul_comm ‖g p.2‖, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hM p.1) (by positivity)
  refine (integral_mono_ae hAm.norm
    ((he.integrable_comp_of_integrable (hg.norm.mul_prod hI.norm)).const_mul M)
    (ae_of_all _ hdom)).trans_eq ?_
  rw [integral_const_mul]
  have hb := (hg.norm.mul_prod hI.norm).aestronglyMeasurable
  have hm := integral_map he.measurable.aemeasurable (he.map_eq.symm ▸ hb)
  rw [he.map_eq] at hm
  change (∫ z, ‖g z.1‖ * ‖W z.2‖ ∂volume.prod volume) =
    ∫ p, ‖g (e p).1‖ * ‖W (e p).2‖ ∂volume.prod volume at hm
  change M * (∫ p, ‖g (e p).1‖ * ‖W (e p).2‖ ∂volume.prod volume) =
    M * (∫ v, ‖g v‖) * ∫ z, ‖W z‖
  rw [← hm, integral_prod_mul (fun v => ‖g v‖) (fun z => ‖W z‖), mul_assoc]

/-- A coarse estimate for a signed block with an integrable velocity moment.
It controls convergence in the Schwartz topology before any sharp estimate. -/
private theorem norm_signedWeakCollision_le_integrable_radial_moment
    (hK : HasFiniteMomentumTransfer K) (hΦ : Measurable Φ)
    (hI : Integrable (fun z : Vel d => Φ ‖z‖ *
      ((1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z)))
    {g H : Vel d → ℝ} (hg : Integrable g) (hH : Measurable H) {M : ℝ}
    (hM : ∀ v, ‖H v‖ ≤ M) (T : 𝓢(Vel d, ℂ)) :
    ‖signedWeakCollision K Φ g H T‖ ≤
      collisionTestSeminorms T *
        (M * (∫ v, ‖g v‖) * ∫ z : Vel d, ‖Φ ‖z‖ *
          ((1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z)‖) := by
  obtain ⟨h0, h1, h2⟩ := collisionTestSeminorms_controls T
  obtain ⟨hint, hb⟩ := signedWeight_integrable_bound hg hH hM hI
  have h := norm_signedWeakCollision_le hK hΦ hg.aemeasurable hH.aemeasurable
    T.differentiable h0 h1 h2 hint
  have he : 2 * (collisionTestSeminorms T / 2) = collisionTestSeminorms T := by ring
  change ‖signedWeakCollision K Φ g H T‖ ≤
    max (max (collisionTestSeminorms T) (2 * (collisionTestSeminorms T / 2)))
      (collisionTestSeminorms T) *
        ∫ p, ‖signedWeight K Φ g H p‖ ∂volume.prod volume at h
  simp only [he, max_self] at h
  exact h.trans (mul_le_mul_of_nonneg_left hb ((norm_nonneg _).trans (h1 0)))

/-- Subtracting two signed weak collision pairings on Schwartz inputs gives the sum of three
pairings with the difference taken in one slot at a time. -/
private theorem signedWeakCollision_schwartz_sub
    (hK : HasFiniteMomentumTransfer K) (hΦ : Measurable Φ)
    (hI : Integrable (fun z : Vel d => Φ ‖z‖ *
      ((1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z)))
    (g g' H H' : 𝓢(Vel d, ℝ)) (T T' : 𝓢(Vel d, ℂ)) :
    signedWeakCollision K Φ g H T - signedWeakCollision K Φ g' H' T' =
      signedWeakCollision K Φ (g - g') H T +
        signedWeakCollision K Φ g' (H - H') T +
        signedWeakCollision K Φ g' H' (T - T') := by
  have hi (a b : 𝓢(Vel d, ℝ)) (c : 𝓢(Vel d, ℂ)) :
      Integrable (signedIntegrand K Φ a b c) (volume.prod volume) := by
    obtain ⟨h0, h1, h2⟩ := collisionTestSeminorms_controls c
    exact integrable_signedIntegrand hK hK (fun _ => le_rfl) hΦ
      a.continuous.measurable.aemeasurable b.continuous.measurable.aemeasurable
      c.differentiable h0 h1 h2
      (signedWeight_integrable_bound a.integrable b.continuous.measurable
        (SchwartzMap.norm_le_seminorm ℝ b) hI).1
  change signedWeakCollision K Φ g H T - signedWeakCollision K Φ g' H' T' =
    signedWeakCollision K Φ (⇑(g - g')) H T +
      signedWeakCollision K Φ g' (⇑(H - H')) T +
      signedWeakCollision K Φ g' H' (⇑(T - T'))
  rw [signedWeakCollision_eq_integral (hi g H T), signedWeakCollision_eq_integral (hi g' H' T'),
    signedWeakCollision_eq_integral (hi (g - g') H T),
    signedWeakCollision_eq_integral (hi g' (H - H') T),
    signedWeakCollision_eq_integral (hi g' H' (T - T')),
    ← integral_sub (hi g H T) (hi g' H' T'), ← integral_add (hi (g - g') H T) (hi g' (H - H') T)]
  change _ = (∫ p, (signedIntegrand K Φ (⇑(g - g')) H T +
    signedIntegrand K Φ g' (⇑(H - H')) T) p ∂volume.prod volume) + _
  rw [← integral_add ((hi (g - g') H T).add (hi g' (H - H') T)) (hi g' H' (T - T'))]
  apply integral_congr_ae
  filter_upwards with p
  have hd (v : Vel d) : fderiv ℝ (⇑(T - T')) v = fderiv ℝ T v - fderiv ℝ T' v := by
    exact fderiv_sub T.differentiable.differentiableAt T'.differentiable.differentiableAt
  have hr : ∀ σ,
      angularRemainder K.angularKernel (T - T') p.1 p.2 σ =
        angularRemainder K.angularKernel T p.1 p.2 σ -
          angularRemainder K.angularKernel T' p.1 p.2 σ := by
    intro σ
    unfold angularRemainder
    rw [← smul_sub, hd]
    simp only [sub_apply]
    split_ifs <;> abel_nf
  have hrem (c : 𝓢(Vel d, ℂ)) :
      Integrable (fun σ => angularRemainder K.angularKernel c p.1 p.2 σ) (sphereMeasure d) := by
    obtain ⟨h0, _, h2⟩ := collisionTestSeminorms_controls c
    exact hK.angularKernel.integrable_angularRemainder c.differentiable h0 h2 p.1 p.2
  change signedIntegrand K Φ g H T p - signedIntegrand K Φ g' H' T' p =
    signedIntegrand K Φ (g - g') H T p + signedIntegrand K Φ g' (H - H') T p +
      signedIntegrand K Φ g' H' (T - T') p
  simp only [signedIntegrand, sub_apply, Pi.sub_apply, hr, integral_sub (hrem T) (hrem T'),
    hd, sub_mul, mul_sub, sub_smul, smul_sub, smul_add]
  abel

/-- The signed collision form is real trilinear on Schwartz functions when
the signed angular moment is integrable for each pair of inputs. -/
theorem exists_signedWeakCollision_schwartz_trilinear
    (hK : HasFiniteMomentumTransfer K) (hΦ : Measurable Φ)
    (hI : ∀ g H : 𝓢(Vel d, ℝ), Integrable (fun p : Vel d × Vel d => g p.2 * H p.1 *
      (Φ ‖p.1 - p.2‖ * ((1 + ‖p.1 - p.2‖⁻¹) *
        remainderWeight K.angularKernel (p.1 - p.2)))) (volume.prod volume)) :
    ∃ A : 𝓢(Vel d, ℝ) →ₗ[ℝ] 𝓢(Vel d, ℝ) →ₗ[ℝ] 𝓢(Vel d, ℂ) →ₗ[ℝ] ℂ,
      ∀ g H T, A g H T = signedWeakCollision K Φ g H T := by
  let R (T : 𝓢(Vel d, ℂ)) (p : Vel d × Vel d) :=
    (∫ σ, angularRemainder K.angularKernel T p.1 p.2 σ ∂(sphereMeasure d)) +
      fderiv ℝ T p.1 (momentumTransfer K.angularKernel (p.1 - p.2))
  let I (g H : 𝓢(Vel d, ℝ)) (T : 𝓢(Vel d, ℂ)) := signedIntegrand K Φ g H T
  let A (g H : 𝓢(Vel d, ℝ)) (T : 𝓢(Vel d, ℂ)) := ∫ p, I g H T p ∂(volume.prod volume)
  have hi (g H : 𝓢(Vel d, ℝ)) (T : 𝓢(Vel d, ℂ)) :
      Integrable (I g H T) (volume.prod volume) := by
    obtain ⟨h0, h1, h2⟩ := collisionTestSeminorms_controls T
    exact integrable_signedIntegrand hK hK (fun _ => le_rfl) hΦ
      g.continuous.measurable.aemeasurable H.continuous.measurable.aemeasurable
      T.differentiable h0 h1 h2 (hI g H)
  have hrem (T : 𝓢(Vel d, ℂ)) (p : Vel d × Vel d) :
      Integrable (fun σ => angularRemainder K.angularKernel T p.1 p.2 σ) (sphereMeasure d) := by
    obtain ⟨h0, _, h2⟩ := collisionTestSeminorms_controls T
    exact hK.angularKernel.integrable_angularRemainder T.differentiable h0 h2 p.1 p.2
  have ha (T U : 𝓢(Vel d, ℂ)) (p : Vel d × Vel d) : R (T + U) p = R T p + R U p := by
    have hd : fderiv ℝ (⇑(T + U)) p.1 = fderiv ℝ T p.1 + fderiv ℝ U p.1 :=
      fderiv_add T.differentiable.differentiableAt U.differentiable.differentiableAt
    have hr (σ : Metric.sphere (0 : Vel d) 1) :
        angularRemainder K.angularKernel (T + U) p.1 p.2 σ =
          angularRemainder K.angularKernel T p.1 p.2 σ +
            angularRemainder K.angularKernel U p.1 p.2 σ := by
      unfold angularRemainder
      rw [← smul_add, hd]
      simp only [add_apply]
      split_ifs <;> abel
    simp only [R, hr, integral_add (hrem T p) (hrem U p), hd, add_apply]
    abel
  have hs (r : ℝ) (T : 𝓢(Vel d, ℂ)) (p : Vel d × Vel d) : R (r • T) p = r • R T p := by
    have hd : fderiv ℝ (⇑(r • T)) p.1 = r • fderiv ℝ T p.1 :=
      fderiv_const_smul T.differentiable.differentiableAt r
    have hr (σ : Metric.sphere (0 : Vel d) 1) :
        angularRemainder K.angularKernel (r • T) p.1 p.2 σ =
          r • angularRemainder K.angularKernel T p.1 p.2 σ := by
      unfold angularRemainder
      rw [smul_comm r]
      simp only [hd, smul_apply, smul_sub]
      split_ifs <;> simp
    simp only [R, hr, integral_smul, hd, smul_apply, smul_add]
  let L (g H : 𝓢(Vel d, ℝ)) : 𝓢(Vel d, ℂ) →ₗ[ℝ] ℂ :=
    { toFun := A g H
      map_add' := fun T U => by
        unfold A
        rw [← integral_add (hi g H T) (hi g H U)]
        apply integral_congr_ae (ae_of_all _ fun p => ?_)
        change (_ : ℝ) • R (T + U) p = (_ : ℝ) • R T p + (_ : ℝ) • R U p
        rw [ha, smul_add]
      map_smul' := fun r T => by
        unfold A
        rw [RingHom.id_apply, ← integral_smul]
        apply integral_congr_ae (ae_of_all _ fun p => ?_)
        change (_ : ℝ) • R (r • T) p = r • ((_ : ℝ) • R T p)
        rw [hs, smul_comm r] }
  let M : 𝓢(Vel d, ℝ) →ₗ[ℝ] 𝓢(Vel d, ℝ) →ₗ[ℝ] 𝓢(Vel d, ℂ) →ₗ[ℝ] ℂ :=
    LinearMap.mk₂ ℝ L
      (fun g g' H => by
        ext T
        change A (g + g') H T = A g H T + A g' H T
        unfold A
        rw [← integral_add (hi g H T) (hi g' H T)]
        exact integral_congr_ae (ae_of_all _ fun p => by
          simp only [I, signedIntegrand, add_apply, add_mul, mul_add, add_smul]))
      (fun r g H => by
        ext T
        change A (r • g) H T = r • A g H T
        unfold A
        rw [← integral_smul]
        exact integral_congr_ae (ae_of_all _ fun p => by
          simp only [I, signedIntegrand, smul_apply, smul_eq_mul]
          rw [← mul_smul]
          congr 1
          ring))
      (fun g H H' => by
        ext T
        change A g (H + H') T = A g H T + A g H' T
        unfold A
        rw [← integral_add (hi g H T) (hi g H' T)]
        exact integral_congr_ae (ae_of_all _ fun p => by
          simp only [I, signedIntegrand, add_apply, mul_add, add_smul]))
      (fun r g H => by
        ext T
        change A g (r • H) T = r • A g H T
        unfold A
        rw [← integral_smul]
        exact integral_congr_ae (ae_of_all _ fun p => by
          simp only [I, signedIntegrand, smul_apply, smul_eq_mul]
          rw [← mul_smul]
          congr 1
          ring))
  exact ⟨M, fun g H T => (signedWeakCollision_eq_integral (hi g H T)).symm⟩

/-- The signed block form is continuous on Schwartz inputs whenever its
radial angular moment is integrable. This lets angular cutoff removal
precede a Schwartz approximation by low frequency projections. -/
theorem tendsto_signedWeakCollision_of_schwartz
    {ι : Type*} {l : Filter ι} {g H : ι → 𝓢(Vel d, ℝ)} {T : ι → 𝓢(Vel d, ℂ)}
    {g₀ H₀ : 𝓢(Vel d, ℝ)} {T₀ : 𝓢(Vel d, ℂ)}
    (hK : HasFiniteMomentumTransfer K) (hΦ : Measurable Φ)
    (hI : Integrable (fun z : Vel d => Φ ‖z‖ *
      ((1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z)))
    (hg : Tendsto g l (𝓝 g₀)) (hH : Tendsto H l (𝓝 H₀)) (hT : Tendsto T l (𝓝 T₀)) :
    Tendsto (fun i => signedWeakCollision K Φ (g i) (H i) (T i)) l
      (𝓝 (signedWeakCollision K Φ g₀ H₀ T₀)) := by
  let I := ∫ z : Vel d, ‖Φ ‖z‖ * ((1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z)‖
  let L (u : 𝓢(Vel d, ℝ)) := ∫ v, ‖u v‖
  let M (u : 𝓢(Vel d, ℝ)) := SchwartzMap.seminorm ℝ 0 0 u
  let S := collisionTestSeminorms (d := d)
  have hL : Continuous L := by
    have hb : L = fun u => ‖u.toLp 1 (volume : Measure (Vel d))‖ := by
      funext u
      change (∫ v, ‖u v‖) = ‖u.toLp 1 (volume : Measure (Vel d))‖
      rw [Lp.norm_def, eLpNorm_congr_ae (u.coeFn_toLp one_ne_zero volume),
        eLpNorm_one_eq_lintegral_eNorm u.continuous.aestronglyMeasurable, integral_norm_eq_lintegral_enorm
          u.continuous.measurable.aestronglyMeasurable]
    rw [hb]
    exact (SchwartzMap.continuous_toLp (p := 1)).norm
  have hM : Continuous M :=
    (schwartz_withSeminorms ℝ (Vel d) ℝ).continuous_seminorm (0, 0)
  have hS : Continuous S := continuous_collisionTestSeminorms
  have hb (a b : 𝓢(Vel d, ℝ)) (c : 𝓢(Vel d, ℂ)) :
      ‖signedWeakCollision K Φ a b c‖ ≤ S c * (M b * L a * I) :=
    norm_signedWeakCollision_le_integrable_radial_moment hK hΦ hI
      a.integrable b.continuous.measurable (SchwartzMap.norm_le_seminorm ℝ b) c
  have hL0 : L 0 = 0 := by simp [L]
  have hM0 : M 0 = 0 := map_zero _
  have hS0 : S 0 = 0 := by
    change collisionTestSeminorms (0 : 𝓢(Vel d, ℂ)) = 0
    rw [collisionTestSeminorms,
      (SchwartzMap.fderivCLM ℝ (Vel d) ℂ).map_zero,
      (SchwartzMap.fderivCLM ℝ (Vel d) (Vel d →L[ℝ] ℂ)).map_zero]
    simp only [schwartz_seminorm_zero, mul_zero, add_zero]
  have hg' := (hL.tendsto _).comp (hg.sub (tendsto_const_nhds (x := g₀)))
  have hH' := (hM.tendsto _).comp (hH.sub (tendsto_const_nhds (x := H₀)))
  have hT' := (hS.tendsto _).comp (hT.sub (tendsto_const_nhds (x := T₀)))
  rw [sub_self, hL0] at hg'
  rw [sub_self, hM0] at hH'
  rw [sub_self, hS0] at hT'
  have hi₁ := ((hS.tendsto _).comp hT).mul ((((hM.tendsto _).comp hH).mul hg').mul_const I)
  have hi₂ := ((hS.tendsto _).comp hT).mul ((hH'.mul_const (L g₀)).mul_const I)
  have hi₃ := hT'.mul_const (M H₀ * L g₀ * I)
  have hlim : Tendsto (fun i => S (T i) * (M (H i) * L (g i - g₀) * I) +
      S (T i) * (M (H i - H₀) * L g₀ * I) + S (T i - T₀) * (M H₀ * L g₀ * I))
      l (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, zero_mul, add_zero] using
      (hi₁.add hi₂).add hi₃
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hlim
  rw [signedWeakCollision_schwartz_sub hK hΦ hI]
  let x := signedWeakCollision K Φ (⇑(g i - g₀)) (H i) (T i)
  let y := signedWeakCollision K Φ g₀ (⇑(H i - H₀)) (T i)
  let z := signedWeakCollision K Φ g₀ H₀ (⇑(T i - T₀))
  change ‖x + y + z‖ ≤ _
  calc
    _ ≤ ‖x + y‖ + ‖z‖ := norm_add_le _ _
    _ ≤ ‖x‖ + ‖y‖ + ‖z‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (hb (g i - g₀) (H i) (T i))
      (hb g₀ (H i - H₀) (T i))) (hb g₀ H₀ (T i - T₀))

/-- Angular cutoff removal with a Schwartz test uses just the weighted
product moment in the signed truncation theorem. -/
theorem tendsto_signedWeakCollision_angularTruncation_with_schwartz_test
    (hK : HasFiniteMomentumTransfer K) (hΦ : Measurable Φ)
    {g H : Vel d → ℝ} (hg : AEMeasurable g) (hH : AEMeasurable H)
    (T : 𝓢(Vel d, ℂ))
    (hI : Integrable (fun p : Vel d × Vel d => g p.2 * H p.1 *
      (Φ ‖p.1 - p.2‖ * ((1 + ‖p.1 - p.2‖⁻¹) *
        remainderWeight K.angularKernel (p.1 - p.2))))) :
    Tendsto (fun ε => Cutoff.signedWeakCollision (K.angularTruncation ε) Φ g H T)
      (𝓝[>] 0) (𝓝 (signedWeakCollision K Φ g H T)) := by
  obtain ⟨h0, h1, h2⟩ := collisionTestSeminorms_controls T
  exact tendsto_signedWeakCollision_angularTruncation hK hΦ hg hH T.differentiable h0 h1 h2 hI

/-- Angular cutoff removal for a block with an integrable radial moment. -/
theorem tendsto_signedWeakCollision_angularTruncation_of_integrable_radial_moment
    (hK : HasFiniteMomentumTransfer K) (hΦ : Measurable Φ)
    (hI : Integrable (fun z : Vel d => Φ ‖z‖ *
      ((1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z)))
    (g H : 𝓢(Vel d, ℝ)) (T : 𝓢(Vel d, ℂ)) :
    Tendsto (fun ε => Cutoff.signedWeakCollision (K.angularTruncation ε) Φ g H T)
      (𝓝[>] 0) (𝓝 (signedWeakCollision K Φ g H T)) := by
  exact tendsto_signedWeakCollision_angularTruncation_with_schwartz_test hK hΦ
    g.continuous.measurable.aemeasurable H.continuous.measurable.aemeasurable T
    (signedWeight_integrable_bound g.integrable H.continuous.measurable
      (SchwartzMap.norm_le_seminorm ℝ H) hI).1

end SchwartzContinuity

/-- Bounded multipliers converging to one may be removed from the kinetic
factor and first input in the signed weak form by dominated convergence. -/
theorem tendsto_signedWeakCollision_mul_of_tendsto_one
    {K : CollisionKernel d} {Φ : ℝ → ℝ} (hK : HasFiniteMomentumTransfer K)
    (hΦ : Measurable Φ) {g H : Vel d → ℝ} (hg : AEMeasurable g) (hH : AEMeasurable H)
    (T : 𝓢(Vel d, ℂ))
    (hI : Integrable (fun p : Vel d × Vel d => g p.2 * H p.1 *
      (Φ ‖p.1 - p.2‖ * ((1 + ‖p.1 - p.2‖⁻¹) *
        remainderWeight K.angularKernel (p.1 - p.2)))))
    {A : ℕ → ℝ → ℝ} {B : ℕ → Vel d → ℝ} (hA : ∀ n, Measurable (A n))
    (hB : ∀ n, Measurable (B n)) {M : ℝ} (hM₁ : ∀ n r, ‖A n r‖ ≤ M)
    (hM₂ : ∀ n x, ‖B n x‖ ≤ M)
    (h₁ : ∀ r, Tendsto (fun n => A n r) atTop (𝓝 1))
    (h₂ : ∀ x, Tendsto (fun n => B n x) atTop (𝓝 1)) :
    Tendsto (fun n => signedWeakCollision K (A n * Φ) (B n * g) H T) atTop
      (𝓝 (signedWeakCollision K Φ g H T)) := by
  obtain ⟨h0, h1, h2⟩ := collisionTestSeminorms_controls T
  let S := signedIntegrand K Φ g H (T : Vel d → ℂ)
  have hS : Integrable S (volume.prod volume) :=
    integrable_signedIntegrand hK hK (fun _ => le_rfl) hΦ hg hH T.differentiable h0 h1 h2 hI
  let P (n : ℕ) (p : Vel d × Vel d) := A n ‖p.1 - p.2‖ * B n p.2
  have hP (n : ℕ) : Measurable (P n) :=
    ((hA n).comp (measurable_fst.sub measurable_snd).norm).mul ((hB n).comp measurable_snd)
  have hb (n : ℕ) (p : Vel d × Vel d) : ‖P n p‖ ≤ M ^ 2 := by
    change ‖A n ‖p.1 - p.2‖ * B n p.2‖ ≤ M ^ 2
    rw [norm_mul, pow_two]
    exact mul_le_mul (hM₁ n _) (hM₂ n _) (norm_nonneg _)
      ((norm_nonneg _).trans (hM₁ n 0))
  have hSP (n : ℕ) : Integrable (fun p => P n p • S p) (volume.prod volume) := by
    refine (hS.norm.const_mul (M ^ 2)).mono'
      ((hP n).aestronglyMeasurable.smul hS.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hb n p) (norm_nonneg _)
  have he (n : ℕ) : signedIntegrand K (A n * Φ) (B n * g) H (T : Vel d → ℂ) =
      fun p => P n p • S p := by
    funext p
    simp only [signedIntegrand, Pi.mul_apply, P, S, smul_smul]
    congr 1
    ring
  have hq (n : ℕ) :
      signedWeakCollision K (A n * Φ) (B n * g) H T =
        ∫ p, P n p • S p ∂volume.prod volume := by
    rw [signedWeakCollision_eq_integral (he n ▸ hSP n), he]
  simp_rw [hq, signedWeakCollision_eq_integral hS]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p => M ^ 2 * ‖S p‖)
  · exact Eventually.of_forall fun n => (hSP n).aestronglyMeasurable
  · exact Eventually.of_forall fun n => ae_of_all _ fun p => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hb n p) (norm_nonneg _)
  · exact hS.norm.const_mul _
  · exact ae_of_all _ fun p => by
      simpa only [P, one_mul, one_smul] using
        ((h₁ ‖p.1 - p.2‖).mul (h₂ p.2)).smul
          (tendsto_const_nhds (x := S p))

/-- Finite linearity in the signed kinetic factor for a fixed Schwartz test. -/
theorem signedWeakCollision_finsetSum_schwartz
    {K : CollisionKernel d} (hK : HasFiniteMomentumTransfer K)
    {ι : Type*} (I : Finset ι) (φ : ι → ℝ → ℝ)
    (hφ : ∀ i ∈ I, Measurable (φ i)) {g H : Vel d → ℝ}
    (hg : AEMeasurable g) (hH : AEMeasurable H) (T : 𝓢(Vel d, ℂ))
    (hI : ∀ i ∈ I, Integrable (fun p : Vel d × Vel d => g p.2 * H p.1 *
      (φ i ‖p.1 - p.2‖ * ((1 + ‖p.1 - p.2‖⁻¹) *
        remainderWeight K.angularKernel (p.1 - p.2))))) :
    signedWeakCollision K (∑ i ∈ I, φ i) g H T =
      ∑ i ∈ I, signedWeakCollision K (φ i) g H T := by
  obtain ⟨h0, h1, h2⟩ := collisionTestSeminorms_controls T
  have hi (i : ι) (hi : i ∈ I) : Integrable (signedIntegrand K (φ i) g H T)
      (volume.prod volume) :=
    integrable_signedIntegrand hK hK (fun _ => le_rfl) (hφ i hi) hg hH
      T.differentiable h0 h1 h2 (hI i hi)
  have he : signedIntegrand K (∑ i ∈ I, φ i) g H T =
      fun p => ∑ i ∈ I, signedIntegrand K (φ i) g H T p := by
    funext p
    simp only [signedIntegrand, Finset.sum_apply, Finset.sum_mul, Finset.sum_smul]
  rw [signedWeakCollision_eq_integral (he ▸ integrable_finsetSum I hi), he,
    integral_finsetSum I hi]
  exact Finset.sum_congr rfl fun i h => (signedWeakCollision_eq_integral (hi i h)).symm

end KineticTheory.Boltzmann
