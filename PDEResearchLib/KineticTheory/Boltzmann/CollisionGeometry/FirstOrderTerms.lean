import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.Geometry
import PDEResearchLib.Toolkit.MeasureTheory.Integrals.SphereIntegrals

/-!
# The first-order term `v − v′`: exchange symmetry and azimuthal symmetry

Taylor expansion of a test function around `v′` (or `v`) produces the first-order term `v − v′`,
weighted by the kernel. Two symmetries dispose of it (He, *Sharp bounds for Boltzmann and Landau
collision operators*, Ann. Sci. ÉNS 2018, (2.7) and (2.13)).

* **Fixed `v⋆`, integrated over `v` and `σ`** (He (2.7)). With `u = v − v⋆`, the exchange
  `(u, σ) ↦ (|u|σ, û)` of `σ` and the direction of `u` preserves `du dσ`
  (`PDEResLib.integral_prod_toSphere_swap`), `|u|`, the angle `⟪û, σ⟫` and
  `v′ = v⋆ + (u + |u|σ)/2`, and reverses `v − v′ = (u − |u|σ)/2`. Hence every integrand that
  depends on `v` only through `v′`, `|v − v⋆|`, `⟪(v − v⋆)^, σ⟫` and `v − v′`, and is odd in
  `v − v′`, integrates to zero (`integral_prod_eq_zero_of_odd`).
* **Fixed `v, v⋆`, integrated over `σ`** (He (2.13)). By azimuthal symmetry around `ẑ`,
  `z = v − v⋆`, `∫ G(⟪ẑ, σ⟫)(v − v′) dσ = (∫ G(⟪ẑ, σ⟫)(1 − ⟪ẑ, σ⟫)/2 dσ) z` for every `G` for which
  the left side converges absolutely (`integral_smul_postVelStar_zero_eq`), in particular for
  `G = b ψ(|v − v′|)` with any weight `ψ` (`integral_mul_smul_postVelStar_zero_eq`).

## Main statements

* `integral_prod_eq_zero_of_odd`, `integral_integral_eq_zero_of_odd`: the general (2.7);
* `integral_integral_smul_sub_postVel_eq_zero`: He (2.7) as stated;
* `integral_integral_sub_postVel_eq_zero_of_clm`: the first-order Taylor term `L(v′)(v − v′)`
  (He, Lemma 2.1, Step 1: `L = ∇h`, weights `ψ(2^l ·)` and `1 − ψ(2^l ·)`);
* `integral_smul_postVelStar_zero_eq`, `integral_mul_smul_postVelStar_zero_eq`: He (2.13).

## Hypotheses compared with He 2018

(2.7): He states it for smooth `w, ρ` (`d = 3`) and proves it by the change of variables
`v ↦ v′`, which is injective only on the forward hemisphere. The exchange argument needs **no
forward support, no smoothness and no measurability** beyond the absolute convergence of the
`(v, σ)`-integral, any `d`. The convergence hypothesis cannot be dropped: for `s ≥ 1/2` and
`w = ψ(2^l ·)` the integral does not converge absolutely (it is used for truncated kernels).
(2.13): only the absolute convergence of the left side, any `d`, any `b` and `ψ`.
-/

open MeasureTheory Real Set Metric
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- `v − v′ = (v − v⋆)⁻ = ((v − v⋆) − |v − v⋆|σ)/2`. -/
theorem sub_postVel_eq_postVelStar_zero (v vs σ : Vel d) :
    v - postVel v vs σ = postVelStar (v - vs) 0 σ := by
  rw [← neg_sub, postVel_sub_self_eq_neg, neg_neg]

/-! ### Exchange symmetry at fixed `v⋆` (He (2.7)) -/

section Exchange

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- If `x = -x`, then `x` vanishes. -/
private theorem eq_zero_of_eq_neg {x : G} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    nth_rw 2 [h]
    exact add_neg_cancel x
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The exchange `(u, σ) ↦ (|u|σ, û)` fixes `v′ = v⋆ + (u + |u|σ)/2`. -/
private theorem postVel_exchange (vs : Vel d) {u σ : Vel d} (hσ : ‖σ‖ = 1) (hu : u ≠ 0) :
    postVel (vs + ‖u‖ • σ) vs (‖u‖⁻¹ • u) = postVel (vs + u) vs σ := by
  have hr : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  simp only [postVel, add_sub_cancel_left, norm_smul, norm_norm, hσ, mul_one, smul_smul]
  rw [div_mul_eq_mul_div, mul_inv_cancel₀ hr]
  module

/-- **Exchange symmetry** (He 2018, (2.7), general form): at fixed `v⋆`, for
`F(x, r, t, y)` odd in `y` such that `(v, σ) ↦ F(v′, |v − v⋆|, ⟪(v − v⋆)^, σ⟫, v − v′)` is
integrable,
`∫∫ F(v′, |v − v⋆|, ⟪(v − v⋆)^, σ⟫, v − v′) dv dσ = 0`.
No forward support, no measurability beyond the integrability, any dimension. -/
theorem integral_prod_eq_zero_of_odd [CompleteSpace G] (vs : Vel d)
    {F : Vel d → ℝ → ℝ → Vel d → G} (hF : ∀ x r t y, F x r t (-y) = -F x r t y)
    (hint : Integrable (fun p : Vel d × sphere (0 : Vel d) 1 =>
      F (postVel p.1 vs p.2) ‖p.1 - vs‖ (⟪p.1 - vs, p.2⟫ / ‖p.1 - vs‖) (p.1 - postVel p.1 vs p.2))
      ((volume : Measure (Vel d)).prod (sphereMeasure d))) :
    ∫ p : Vel d × sphere (0 : Vel d) 1,
        F (postVel p.1 vs p.2) ‖p.1 - vs‖ (⟪p.1 - vs, p.2⟫ / ‖p.1 - vs‖) (p.1 - postVel p.1 vs p.2)
        ∂(volume : Measure (Vel d)).prod (sphereMeasure d) = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- `Vel 0 = {0}`: the integrand is odd in `y = 0`
    refine integral_eq_zero_of_ae (ae_of_all _ fun p => ?_)
    have h := hF (postVel p.1 vs p.2) ‖p.1 - vs‖ (⟪p.1 - vs, p.2⟫ / ‖p.1 - vs‖)
      (p.1 - postVel p.1 vs p.2)
    rw [Subsingleton.elim (-(p.1 - postVel p.1 vs p.2)) (p.1 - postVel p.1 vs p.2)] at h
    exact eq_zero_of_eq_neg h
  haveI : Nontrivial (Vel d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact hd)
  set μ := (volume : Measure (Vel d)).prod (sphereMeasure d)
  -- the integrand in the relative variable `u = v − v⋆`, for `x` not necessarily a unit vector
  set H : Vel d → Vel d → G := fun u x =>
    F (postVel (vs + u) vs x) ‖u‖ (⟪u, x⟫ / ‖u‖) (vs + u - postVel (vs + u) vs x)
  set Φ : Vel d × sphere (0 : Vel d) 1 ≃ᵐ Vel d × sphere (0 : Vel d) 1 :=
    (MeasurableEquiv.subRight vs).prodCongr (MeasurableEquiv.refl _)
  have hΦ : MeasurePreserving Φ μ μ :=
    (measurePreserving_sub_right volume vs).prod (MeasurePreserving.id _)
  have hcomp : ∀ p : Vel d × sphere (0 : Vel d) 1, H (Φ p).1 (Φ p).2 =
      F (postVel p.1 vs p.2) ‖p.1 - vs‖ (⟪p.1 - vs, p.2⟫ / ‖p.1 - vs‖)
        (p.1 - postVel p.1 vs p.2) := fun p => by
    simp only [H, Φ, MeasurableEquiv.prodCongr, MeasurableEquiv.coe_mk, Equiv.prodCongr_apply,
      Prod.map, MeasurableEquiv.subRight, MeasurableEquiv.refl, Equiv.subRight_apply]
    rw [add_sub_cancel]
    rfl
  have hH : Integrable (fun p : Vel d × sphere (0 : Vel d) 1 => H p.1 p.2) μ := by
    rw [← hΦ.integrable_comp_emb Φ.measurableEmbedding]
    exact hint.congr (ae_of_all _ fun p => (hcomp p).symm)
  -- the exchange reverses the sign of `H`
  have hodd : ∀ᵐ p ∂μ, H (‖p.1‖ • (p.2 : Vel d)) (‖p.1‖⁻¹ • p.1) = -H p.1 p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0 : Vel d))]
      with p hp
    have hσ := norm_eq_of_mem_sphere p.2
    have hr : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.2 hp
    simp only [H, postVel_exchange vs hσ hp, norm_smul, norm_norm, hσ, mul_one,
      real_inner_smul_right, real_inner_comm (p.1 : Vel d)]
    rw [← hF]
    congr 2
    · field_simp
    · simp only [postVel, add_sub_cancel_left]
      module
  have hswap := PDEResLib.integral_prod_toSphere_swap (F := H) hH
  change ∫ p, H (‖p.1‖ • (p.2 : Vel d)) (‖p.1‖⁻¹ • p.1) ∂μ = ∫ p, H p.1 p.2 ∂μ at hswap
  rw [integral_congr_ae hodd, integral_neg] at hswap
  have h0 : ∫ p, H p.1 p.2 ∂μ = 0 := eq_zero_of_eq_neg hswap.symm
  rw [← h0, ← hΦ.integral_comp' (fun p => H p.1 p.2)]
  exact integral_congr_ae (ae_of_all _ fun p => (hcomp p).symm)

/-- **Exchange symmetry** (He 2018, (2.7)), iterated form in He's order `∫_σ ∫_v`. -/
theorem integral_integral_eq_zero_of_odd [CompleteSpace G] (vs : Vel d)
    {F : Vel d → ℝ → ℝ → Vel d → G} (hF : ∀ x r t y, F x r t (-y) = -F x r t y)
    (hint : Integrable (fun p : Vel d × sphere (0 : Vel d) 1 =>
      F (postVel p.1 vs p.2) ‖p.1 - vs‖ (⟪p.1 - vs, p.2⟫ / ‖p.1 - vs‖) (p.1 - postVel p.1 vs p.2))
      ((volume : Measure (Vel d)).prod (sphereMeasure d))) :
    ∫ σ : sphere (0 : Vel d) 1, (∫ v : Vel d, F (postVel v vs σ) ‖v - vs‖
        (⟪v - vs, σ⟫ / ‖v - vs‖) (v - postVel v vs σ)) ∂sphereMeasure d = 0 :=
  (integral_prod_symm _ hint).symm.trans (integral_prod_eq_zero_of_odd vs hF hint)

/-- **He 2018, (2.7)**: at fixed `v⋆`, for any `Γ, b, w : ℝ → ℝ` and `ρ : Vel d → ℝ` such that
the integrand is integrable in `(v, σ)`,
`∫_σ ∫_v Γ(|v − v⋆|) b(⟪(v − v⋆)^, σ⟫) w(|v′ − v|) (v − v′) ρ(v′) dv dσ = 0`.
He assumes `w, ρ` smooth and `b` forward-supported (`d = 3`); neither is needed. -/
theorem integral_integral_smul_sub_postVel_eq_zero (vs : Vel d) (Γ b w : ℝ → ℝ)
    (ρ : Vel d → ℝ) (hint : Integrable (fun p : Vel d × sphere (0 : Vel d) 1 =>
      (Γ ‖p.1 - vs‖ * b (⟪p.1 - vs, p.2⟫ / ‖p.1 - vs‖) * w ‖postVel p.1 vs p.2 - p.1‖ *
        ρ (postVel p.1 vs p.2)) • (p.1 - postVel p.1 vs p.2))
      ((volume : Measure (Vel d)).prod (sphereMeasure d))) :
    ∫ σ : sphere (0 : Vel d) 1, (∫ v : Vel d, (Γ ‖v - vs‖ * b (⟪v - vs, σ⟫ / ‖v - vs‖) *
        w ‖postVel v vs σ - v‖ * ρ (postVel v vs σ)) • (v - postVel v vs σ)) ∂sphereMeasure d =
      0 := by
  have h := integral_integral_eq_zero_of_odd vs (F := fun x r t y => (Γ r * b t * w ‖y‖ * ρ x) • y)
    (fun x r t y => by simp only [norm_neg, smul_neg]) (by simpa only [norm_sub_rev] using hint)
  simpa only [norm_sub_rev] using h

/-- **The first-order Taylor term** (He 2018, Lemma 2.1, Step 1): at fixed `v⋆`, for any
`Γ, b, w : ℝ → ℝ` and any field of linear maps `L : Vel d → (Vel d →L[ℝ] G)` (He:
`L(v′) = (F̃_p f)(v′) ∇(F_l h)(v′)`, `w = ψ(2^l ·)` or `1 − ψ(2^l ·)`),
`∫_σ ∫_v Γ(|v − v⋆|) b(⟪(v − v⋆)^, σ⟫) w(|v′ − v|) L(v′)(v − v′) dv dσ = 0`
when the integrand is integrable in `(v, σ)`. -/
theorem integral_integral_sub_postVel_eq_zero_of_clm [CompleteSpace G] (vs : Vel d)
    (Γ b w : ℝ → ℝ) (L : Vel d → Vel d →L[ℝ] G) (hint : Integrable
      (fun p : Vel d × sphere (0 : Vel d) 1 =>
        (Γ ‖p.1 - vs‖ * b (⟪p.1 - vs, p.2⟫ / ‖p.1 - vs‖) * w ‖postVel p.1 vs p.2 - p.1‖) •
          L (postVel p.1 vs p.2) (p.1 - postVel p.1 vs p.2))
      ((volume : Measure (Vel d)).prod (sphereMeasure d))) :
    ∫ σ : sphere (0 : Vel d) 1, (∫ v : Vel d, (Γ ‖v - vs‖ * b (⟪v - vs, σ⟫ / ‖v - vs‖) *
        w ‖postVel v vs σ - v‖) • L (postVel v vs σ) (v - postVel v vs σ)) ∂sphereMeasure d =
      0 := by
  have h := integral_integral_eq_zero_of_odd vs (F := fun x r t y => (Γ r * b t * w ‖y‖) • L x y)
    (fun x r t y => by simp only [norm_neg, map_neg, smul_neg])
    (by simpa only [norm_sub_rev] using hint)
  simpa only [norm_sub_rev] using h

end Exchange

/-! ### Azimuthal symmetry at fixed `v, v⋆` (He (2.13)) -/

/-- **Azimuthal symmetry** (He 2018, (2.13), general form): for `z = v − v⋆` and any `g` such
that `σ ↦ g(⟪ẑ, σ⟫)(v − v′)` is integrable (`v − v′ = z⁻`),
`∫ g(⟪ẑ, σ⟫) (v − v′) dσ = (∫ g(⟪ẑ, σ⟫)(1 − ⟪ẑ, σ⟫)/2 dσ) z`. -/
theorem integral_smul_postVelStar_zero_eq (z : Vel d) {g : ℝ → ℝ}
    (hint : Integrable (fun σ : sphere (0 : Vel d) 1 => g (⟪z, σ⟫ / ‖z‖) • postVelStar z 0 σ)
      (sphereMeasure d)) :
    ∫ σ : sphere (0 : Vel d) 1, g (⟪z, σ⟫ / ‖z‖) • postVelStar z 0 σ ∂sphereMeasure d =
      (∫ σ : sphere (0 : Vel d) 1, g (⟪z, σ⟫ / ‖z‖) * ((1 - ⟪z, σ⟫ / ‖z‖) / 2)
        ∂sphereMeasure d) • z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [postVelStar]
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  simp only [inner_div_norm_eq_inner_inv_smul] at hint ⊢
  set e := ‖z‖⁻¹ • z
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hz
  have hze : z = ‖z‖ • e := by rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
  have hpt : ∀ σ : Vel d, postVelStar z 0 σ = (‖z‖ / 2) • (e - σ) := fun σ => by
    rw [postVelStar_zero]
    nth_rw 1 [hze]
    module
  simp only [hpt, smul_comm _ (‖z‖ / 2)] at hint ⊢
  have hint' : Integrable (fun σ : sphere (0 : Vel d) 1 => g ⟪e, σ⟫ • (e - σ))
      (sphereMeasure d) := by
    refine (hint.smul (‖z‖ / 2)⁻¹).congr (ae_of_all _ fun σ => ?_)
    simp only [Pi.smul_apply]
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  unfold sphereMeasure at hint' ⊢
  rw [integral_smul, PDEResLib.integral_toSphere_smul_sub_eq he hint', smul_smul]
  conv_rhs => rw [hze, smul_smul]
  congr 1
  rw [← integral_const_mul, ← integral_mul_const]
  congr 1
  ext σ
  ring

/-- **He 2018, (2.13)**: for `z = v − v⋆`, an angular function `b` and any radial weight `ψ`,
`∫ b(⟪ẑ, σ⟫) ψ(|v − v′|) (v − v′) dσ = (∫ b(⟪ẑ, σ⟫) (1 − ⟪ẑ, σ⟫)/2 ψ(|v − v′|) dσ) z`
(`v − v′ = z⁻`), whenever the left side converges absolutely. -/
theorem integral_mul_smul_postVelStar_zero_eq (z : Vel d) (b ψ : ℝ → ℝ)
    (hint : Integrable (fun σ : sphere (0 : Vel d) 1 =>
      (b (⟪z, σ⟫ / ‖z‖) * ψ ‖postVelStar z 0 σ‖) • postVelStar z 0 σ) (sphereMeasure d)) :
    ∫ σ : sphere (0 : Vel d) 1,
        (b (⟪z, σ⟫ / ‖z‖) * ψ ‖postVelStar z 0 σ‖) • postVelStar z 0 σ ∂sphereMeasure d =
      (∫ σ : sphere (0 : Vel d) 1, b (⟪z, σ⟫ / ‖z‖) * ((1 - ⟪z, σ⟫ / ‖z‖) / 2) *
        ψ ‖postVelStar z 0 σ‖ ∂sphereMeasure d) • z := by
  have hn : ∀ σ : sphere (0 : Vel d) 1,
      ‖postVelStar z 0 σ‖ = √(‖z‖ ^ 2 * (1 - ⟪z, σ⟫ / ‖z‖) / 2) := fun σ => by
    rw [← norm_postVelStar_zero_sq_eq z (norm_eq_of_mem_sphere σ), Real.sqrt_sq (norm_nonneg _)]
  simp only [hn] at hint ⊢
  have h := integral_smul_postVelStar_zero_eq z
    (g := fun t => b t * ψ √(‖z‖ ^ 2 * (1 - t) / 2)) hint
  rw [h]
  congr 2
  ext σ
  ring

end KineticTheory.Boltzmann
