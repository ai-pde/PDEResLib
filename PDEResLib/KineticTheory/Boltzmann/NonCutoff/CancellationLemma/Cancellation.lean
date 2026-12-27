import PDEResLib.KineticTheory.Boltzmann.CollisionGeometry.Geometry
import PDEResLib.Toolkit.MeasureTheory.Integrals.SphereIntegrals

/-!
# The cancellation lemma

Alexandre–Desvillettes–Villani–Wennberg (ADVW), *Entropy dissipation and long-range interactions*,
ARMA 152 (2000), §3, pp. 336–339. For a kernel `B(|z|, cos θ)`, `cos θ = ⟪ẑ, σ⟫`, vanishing for
`cos θ < 0`, ADVW Lemma 1 states, for a.e. `v⋆ ∈ ℝᵈ`,

  (27) `∫_{ℝᵈ × S^{d−1}} B(v − v⋆, σ) (f(v') − f(v)) dv dσ = (f ∗ S)(v⋆)`, where
  (28) `S(z) = |S^{d−2}| ∫_0^{π/2} sin^{d−2}θ [cos^{−d}(θ/2) B(|z|/cos(θ/2), cos θ)
          − B(|z|, cos θ)] dθ`.

For non-cutoff kernels the left side of (27) does not converge absolutely; ADVW compute "as if `B`
were integrable" and take the right side as the definition of the left side. Here the left side is
the limit of the angular truncations `B_ε = B 1_{θ > ε}`, for which gain and loss terms converge
separately.

## Main definitions

* `angularTruncation B ε`: the truncated kernel `B_ε(r, t) = B(r, t) 1_{arccos t > ε}`;
* `cancellationIntegrand d B r θ` (`= cancellationGain − cancellationLoss`): the integrand of (28);
* `cancellationKernel d B ε r`: `S_ε(r) = |S^{d−2}| ∫_ε^{π/2} (integrand of (28)) dθ`; ADVW's
  `S(z)` is `cancellationKernel d B 0 |z|`;
* `cancellationConst d γ b`: the constant of ADVW Remark 6.

## Main statements

* `integral_angularTruncation_postVel_sub_eq`: the exact identity
  `∫∫ B_ε (f(v') − f(v)) dσ dv = ∫ f(v) S_ε(|v − v⋆|) dv` for every `ε ≥ 0`, when the gain and
  loss terms converge absolutely;
* `tendsto_integral_angularTruncation_postVel_sub`: **ADVW (27)** as the limit `ε → 0⁺`;
* `integral_angularTruncation_postVelStar_sub_eq`,
  `tendsto_integral_angularTruncation_postVelStar_sub`: the form at fixed `v`,
  `∫∫ B (f(v⋆') − f(v⋆)) dσ dv⋆ = (f ∗ S)(v)` (Alexandre–Morimoto–Ukai–Xu–Yang);
* `integrable_angularTruncation_mul_iff`, `integrable_angularTruncation_mul_postVel_iff`: the loss
  and gain terms are integrable on `ℝᵈ × S^{d−1}` iff their `θ`-forms are integrable on
  `ℝᵈ × (ε, π/2]`;
* `cancellationKernel_rpow_mul`, `cancellationConst_nonneg`: **ADVW Remark 6**, `S(z) = c|z|^γ`
  for `B = r^γ b(cos θ)`, with `c ≥ 0` for `γ ≥ −d`;
* `tendsto_integral_angularTruncation_postVel_sub_of_le`,
  `abs_integral_mul_integral_mul_cancellationKernel_le`: **ADVW Corollary 2(1)** for `f ∈ L¹₂`.

## Comparison with ADVW

* Hypotheses: `d ≥ 2`, `B : ℝ → ℝ → ℝ` measurable (no sign, continuity or product structure) and
  forward-supported (ADVW integrate over `k·σ ≥ 0`), `f` measurable. ADVW's "right-hand side taken
  as definition" is replaced by explicit integrability: absolute convergence of the truncated loss
  terms and integrability of `f(v)` times the integrand of (28). The conclusion holds for every
  `v⋆` satisfying them (ADVW: a.e. `v⋆`).
* ADVW Remark 6 writes the kernel as `|v − v⋆|^γ cos θ`; `|v − v⋆|^γ b(cos θ)` is meant.
  Nonnegativity of the constant holds for `γ ≥ −d` (ADVW: `γ > −d`).
* ADVW Corollary 2 assumes `Λ + Λ' ≤ C(|z|^γ + |z|²)`, but the bound of Lemma 1 involves `|z|Λ'`
  (as in Theorem 1's `Λ + |z|Λ' ≤ C₀(1 + |z|)²`); with `Λ'` alone the corollary does not follow
  (`Λ' ~ |z|^{γ−1}` for `B = |z|^γ b`). The bound `|S| ≤ C(Λ + |z|Λ')` (ADVW (14)–(15)) is not
  formalized; Corollary 2(1) is stated with the bound on the integrand of (28) as hypothesis.
  Corollary 2(2) (Hardy–Littlewood–Sobolev, `−d < γ < 0`) is not formalized.

## Implementation notes

The proof follows ADVW: for each `σ`, the change of variables `v ↦ v'` on `{cos θ > 0}`
(`setIntegral_kernel_smul_comp_postVel`, Jacobian `(k'·σ)²/2^{d−1}`), Fubini, and the zonal
formula in the variable `t = k'·σ = cos(θ/2)` for the gain term and `t = k·σ = cos θ` for the loss
term. The limit `ε → 0⁺` is dominated convergence.
-/

open MeasureTheory Real Set Filter Topology Metric Module Function
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-! ### Definitions -/

/-- The **angular truncation** `B_ε(r, cos θ) = B(r, cos θ) 1_{θ > ε}` of a kernel `B(r, t)`
(`r = |v − v⋆|`, `t = cos θ`), with `θ = arccos t ∈ [0, π]` the deviation angle. -/
def angularTruncation (B : ℝ → ℝ → ℝ) (ε r t : ℝ) : ℝ := if ε < arccos t then B r t else 0

/-- The gain part `sin^{d−2}θ cos^{−d}(θ/2) B(r/cos(θ/2), cos θ)` of the integrand of ADVW (28). -/
def cancellationGain (d : ℕ) (B : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  sin θ ^ (d - 2) * ((cos (θ / 2))⁻¹ ^ d * B (r / cos (θ / 2)) (cos θ))

/-- The loss part `sin^{d−2}θ B(r, cos θ)` of the integrand of ADVW (28). -/
def cancellationLoss (d : ℕ) (B : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ := sin θ ^ (d - 2) * B r (cos θ)

/-- The integrand of ADVW (28):
`sin^{d−2}θ [cos^{−d}(θ/2) B(r/cos(θ/2), cos θ) − B(r, cos θ)]`. -/
def cancellationIntegrand (d : ℕ) (B : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  sin θ ^ (d - 2) * ((cos (θ / 2))⁻¹ ^ d * B (r / cos (θ / 2)) (cos θ) - B r (cos θ))

/-- The **cancellation kernel** of ADVW (28), truncated at `θ > ε`:
`S_ε(r) = |S^{d−2}| ∫_ε^{π/2} sin^{d−2}θ [cos^{−d}(θ/2) B(r/cos(θ/2), cos θ) − B(r, cos θ)] dθ`.
ADVW's `S(z)` is `cancellationKernel d B 0 |z|`. Here `|S^{d−2}| = unitSphereArea (d − 1)` is
the area of the unit sphere of `ℝ^{d−1}`. -/
def cancellationKernel (d : ℕ) (B : ℝ → ℝ → ℝ) (ε r : ℝ) : ℝ :=
  UnitSphereArea.unitSphereArea (d - 1) * ∫ θ in Ioc ε (π / 2), cancellationIntegrand d B r θ

/-- The constant of ADVW Remark 6:
`c_{γ,b} = |S^{d−2}| ∫_0^{π/2} sin^{d−2}θ (cos^{−(γ+d)}(θ/2) − 1) b(cos θ) dθ`. -/
def cancellationConst (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) : ℝ :=
  UnitSphereArea.unitSphereArea (d - 1) *
    ∫ θ in Ioc 0 (π / 2), sin θ ^ (d - 2) * (cos (θ / 2) ^ (-(γ + d)) - 1) * b (cos θ)

/-- `cancellationIntegrand d B r θ` equals `cancellationGain d B r θ - cancellationLoss d B r θ`.
-/
theorem cancellationIntegrand_eq_sub (d : ℕ) (B : ℝ → ℝ → ℝ) (r θ : ℝ) :
    cancellationIntegrand d B r θ = cancellationGain d B r θ - cancellationLoss d B r θ := by
  simp only [cancellationIntegrand, cancellationGain, cancellationLoss]
  ring

variable {B : ℝ → ℝ → ℝ} {ε : ℝ}

/-- If `uncurry B` is measurable, then `uncurry (angularTruncation B ε)` is measurable. -/
theorem measurable_angularTruncation (hB : Measurable (uncurry B)) (ε : ℝ) :
    Measurable (uncurry (angularTruncation B ε)) :=
  Measurable.ite (measurableSet_lt measurable_const (continuous_arccos.measurable.comp
    measurable_snd)) hB measurable_const

/-- If `uncurry B` is measurable, then `uncurry (cancellationLoss d B)` is measurable. -/
theorem measurable_cancellationLoss (hB : Measurable (uncurry B)) :
    Measurable (uncurry (cancellationLoss d B)) :=
  (continuous_sin.measurable.comp measurable_snd).pow_const _ |>.mul
    (hB.comp (measurable_fst.prodMk (continuous_cos.measurable.comp measurable_snd)))

/-- `fun p : ℝ × ℝ => cos (p.2 / 2)` is measurable. -/
private theorem measurable_cos_half : Measurable fun p : ℝ × ℝ => cos (p.2 / 2) :=
  continuous_cos.measurable.comp (measurable_snd.div_const 2)

/-- If `uncurry B` is measurable, then `uncurry (cancellationGain d B)` is measurable. -/
theorem measurable_cancellationGain (hB : Measurable (uncurry B)) :
    Measurable (uncurry (cancellationGain d B)) :=
  (continuous_sin.measurable.comp measurable_snd).pow_const _ |>.mul
    ((measurable_cos_half.inv.pow_const _).mul (hB.comp ((measurable_fst.div
      measurable_cos_half).prodMk (continuous_cos.measurable.comp measurable_snd))))

/-- If `uncurry B` is measurable, then `uncurry (cancellationIntegrand d B)` is measurable. -/
theorem measurable_cancellationIntegrand (hB : Measurable (uncurry B)) :
    Measurable (uncurry (cancellationIntegrand d B)) := by
  have h : uncurry (cancellationIntegrand d B) =
      uncurry (cancellationGain d B) - uncurry (cancellationLoss d B) := by
    ext p
    exact cancellationIntegrand_eq_sub d B p.1 p.2
  rw [h]
  exact (measurable_cancellationGain hB).sub (measurable_cancellationLoss hB)

/-! ### Zonal integrals of the gain and loss parts -/

/-- The gain part on the sphere after the change of variables `v ↦ v'`: with `t = k'·σ`,
`1_{t > 1/√2} 2^{d−1} t^{−2} B_ε(r/t, 2t² − 1)`. -/
private def gainFun (d : ℕ) (B : ℝ → ℝ → ℝ) (ε r t : ℝ) : ℝ :=
  (Ioi (1 / √2)).indicator
    (fun t => 2 ^ (d - 1) / t ^ 2 * angularTruncation B ε (r / t) (2 * t ^ 2 - 1)) t

/-- If `uncurry B` is measurable, then `uncurry (gainFun d B ε)` is measurable. -/
private theorem measurable_gainFun (hB : Measurable (uncurry B)) (ε : ℝ) :
    Measurable (uncurry (gainFun d B ε)) := by
  have h : uncurry (gainFun d B ε) = (univ ×ˢ Ioi (1 / √2)).indicator (fun p : ℝ × ℝ =>
      2 ^ (d - 1) / p.2 ^ 2 * if ε < arccos (2 * p.2 ^ 2 - 1) then
        B (p.1 / p.2) (2 * p.2 ^ 2 - 1) else 0) := by
    ext ⟨r, t⟩
    simp [gainFun, indicator, angularTruncation]
  rw [h]
  have hg : Measurable fun p : ℝ × ℝ => (p.1 / p.2, 2 * p.2 ^ 2 - 1) :=
    (measurable_fst.div measurable_snd).prodMk
      ((measurable_const.mul (measurable_snd.pow_const 2)).sub measurable_const)
  refine Measurable.indicator ((measurable_const.div (measurable_snd.pow_const 2)).mul
    (Measurable.ite ?_ (hB.comp hg) measurable_const))
    (MeasurableSet.univ.prod measurableSet_Ioi)
  exact measurableSet_lt measurable_const (continuous_arccos.measurable.comp
    ((measurable_const.mul (measurable_snd.pow_const 2)).sub measurable_const))

/-- If `uncurry B` is measurable, then `angularTruncation B ε r` is measurable. -/
private theorem measurable_angularTruncation_apply (hB : Measurable (uncurry B)) (ε r : ℝ) :
    Measurable (angularTruncation B ε r) :=
  (measurable_angularTruncation hB ε).of_uncurry_left

/-- If `uncurry B` is measurable, then `gainFun d B ε r` is measurable. -/
private theorem measurable_gainFun_apply (hB : Measurable (uncurry B)) (ε r : ℝ) :
    Measurable (gainFun d B ε r) :=
  (measurable_gainFun hB ε).of_uncurry_left

/-- If `2 ≤ d`, then `UnitSphereArea.unitSphereArea (d - 1)` is positive. -/
private theorem unitSphereArea_pos (hd : 2 ≤ d) : 0 < UnitSphereArea.unitSphereArea (d - 1) := by
  rw [UnitSphereArea.unitSphereArea_eq _ (by omega)]
  exact div_pos (mul_pos two_pos (rpow_pos_of_pos pi_pos _)) (Gamma_pos_of_pos
    (div_pos (Nat.cast_pos.2 (by omega)) two_pos))

/-- `fun σ : sphere (0 : Vel d) 1 => ⟪e, (σ : Vel d)⟫` is measurable. -/
private theorem measurable_inner_sphere (e : Vel d) :
    Measurable fun σ : sphere (0 : Vel d) 1 => ⟪e, (σ : Vel d)⟫ :=
  (continuous_const.inner continuous_subtype_val).measurable

/-- Zonal formula on `Vel d`, over `(0, π)`. -/
private theorem integral_sphere_comp_inner (hd : 2 ≤ d) {e : Vel d} (he : ‖e‖ = 1) {G : ℝ → ℝ}
    (hG : Measurable G) :
    ∫ σ, G ⟪e, (σ : Vel d)⟫ ∂sphereMeasure d =
      UnitSphereArea.unitSphereArea (d - 1) * ∫ θ in Ioo 0 π, sin θ ^ (d - 2) * G (cos θ) := by
  have h := PDEResLib.integral_toSphere_comp_inner (E := Vel d) (by simpa using hd) he
    hG.stronglyMeasurable
  rw [finrank_euclideanSpace_fin, intervalIntegral.integral_of_le pi_pos.le,
    integral_Ioc_eq_integral_Ioo] at h
  simpa [sphereMeasure] using h

/-- Integrability transfer of the zonal formula. -/
private theorem integrable_sphere_comp_inner_iff (hd : 2 ≤ d) {e : Vel d} (he : ‖e‖ = 1)
    {G : ℝ → ℝ} (hG : Measurable G) :
    Integrable (fun σ : sphere (0 : Vel d) 1 => G ⟪e, (σ : Vel d)⟫) (sphereMeasure d) ↔
      IntegrableOn (fun θ => sin θ ^ (d - 2) * G (cos θ)) (Ioo 0 π) := by
  have hl := PDEResLib.lintegral_toSphere_comp_inner (E := Vel d) (by simpa using hd) he
    hG.enorm
  rw [finrank_euclideanSpace_fin] at hl
  have hc : ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (unitSphereArea_pos hd)).ne'
  have heq : ∫⁻ θ in Ioo 0 π, ‖sin θ ^ (d - 2) * G (cos θ)‖ₑ =
      ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (d - 2)) * ‖G (cos θ)‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    rw [enorm_mul, Real.enorm_of_nonneg (pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1.le
      hθ.2.le) _)]
  have hm1 : AEStronglyMeasurable (fun σ : sphere (0 : Vel d) 1 => G ⟪e, (σ : Vel d)⟫)
      (sphereMeasure d) := (hG.comp (measurable_inner_sphere e)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun θ => sin θ ^ (d - 2) * G (cos θ))
      (volume.restrict (Ioo 0 π)) :=
    ((continuous_sin.measurable.pow_const _).mul (hG.comp continuous_cos.measurable))
      |>.aestronglyMeasurable
  simp only [IntegrableOn, Integrable, hm1, hm2, true_and, hasFiniteIntegral_iff_enorm, heq]
  unfold sphereMeasure
  rw [hl]
  exact ⟨fun h => ENNReal.lt_top_of_mul_ne_top_right h.ne hc,
    fun h => ENNReal.mul_lt_top ENNReal.ofReal_lt_top h⟩

/-- If `t` is measurable, then `t.indicator g` is integrable on `s` if and only if `g` is
integrable on `s ∩ t`. -/
private theorem integrableOn_indicator_iff' {s t : Set ℝ} (ht : MeasurableSet t) (g : ℝ → ℝ) :
    IntegrableOn (t.indicator g) s ↔ IntegrableOn g (s ∩ t) := by
  rw [IntegrableOn, integrable_indicator_iff ht, IntegrableOn, Measure.restrict_restrict ht,
    inter_comm]
  exact Iff.rfl

/-- On `(0, π)`, the loss part is `1_{(ε, π/2]}(θ) sin^{d−2}θ B(r, cos θ)` (forward support). -/
private theorem sin_pow_mul_angularTruncation (hfwd : ∀ r t, t < 0 → B r t = 0) (hε : 0 ≤ ε)
    (r : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    sin θ ^ (d - 2) * angularTruncation B ε r (cos θ) =
      (Ioc ε (π / 2)).indicator (cancellationLoss d B r) θ := by
  rw [angularTruncation, arccos_cos hθ.1.le hθ.2.le]
  by_cases h1 : ε < θ
  · by_cases h2 : θ ≤ π / 2
    · simp [indicator, h1, h2, cancellationLoss]
    · have : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt (not_le.1 h2) (by linarith [hθ.2])
      simp [indicator, h1, h2, hfwd _ _ this]
  · simp [indicator, h1]

/-- If `0 ≤ ε`, then `Ioo 0 π ∩ Ioc ε (π / 2)` equals `Ioc ε (π / 2)`. -/
private theorem Ioo_inter_Ioc (hε : 0 ≤ ε) : Ioo 0 π ∩ Ioc ε (π / 2) = Ioc ε (π / 2) :=
  inter_eq_right.2 fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2, pi_pos]⟩

/-- **Loss part, zonal form**: `∫_σ B_ε(r, k·σ) dσ = |S^{d−2}| ∫_ε^{π/2} sin^{d−2}θ B(r, cos θ)`. -/
private theorem integral_angularTruncation (hd : 2 ≤ d) {e : Vel d} (he : ‖e‖ = 1)
    (hB : Measurable (uncurry B)) (hfwd : ∀ r t, t < 0 → B r t = 0) (hε : 0 ≤ ε) (r : ℝ) :
    ∫ σ, angularTruncation B ε r ⟪e, (σ : Vel d)⟫ ∂sphereMeasure d =
      UnitSphereArea.unitSphereArea (d - 1) * ∫ θ in Ioc ε (π / 2), cancellationLoss d B r θ := by
  rw [integral_sphere_comp_inner hd he (measurable_angularTruncation_apply hB ε r),
    setIntegral_congr_fun measurableSet_Ioo
    fun θ hθ => sin_pow_mul_angularTruncation hfwd hε r hθ, setIntegral_indicator
    measurableSet_Ioc, Ioo_inter_Ioc hε]

/-- Assume `2 ≤ d`, `‖e‖ = 1`, `uncurry B` is measurable, `∀ r t, t < 0 → B r t = 0`, and `0 ≤ ε`.
Then `(fun σ : sphere (0 : Vel d) 1 => angularTruncation B ε r ⟪e, (σ : Vel d)⟫)` is integrable
with respect to `sphereMeasure d` if and only if `cancellationLoss d B r` is integrable on `Ioc ε
(π / 2)`. -/
private theorem integrable_angularTruncation_iff (hd : 2 ≤ d) {e : Vel d} (he : ‖e‖ = 1)
    (hB : Measurable (uncurry B)) (hfwd : ∀ r t, t < 0 → B r t = 0) (hε : 0 ≤ ε) (r : ℝ) :
    Integrable (fun σ : sphere (0 : Vel d) 1 => angularTruncation B ε r ⟪e, (σ : Vel d)⟫)
      (sphereMeasure d) ↔ IntegrableOn (cancellationLoss d B r) (Ioc ε (π / 2)) := by
  rw [integrable_sphere_comp_inner_iff hd he (measurable_angularTruncation_apply hB ε r),
    integrableOn_congr_fun
    (fun θ hθ => sin_pow_mul_angularTruncation hfwd hε r hθ) measurableSet_Ioo,
    integrableOn_indicator_iff' measurableSet_Ioc, Ioo_inter_Ioc hε]

/-- On `(0, π)`, the gain part in the variable `φ = θ/2` is `1_{(ε/2, π/4)}(φ) 2 g(2φ)`, where `g`
is the gain integrand of ADVW (28). -/
private theorem sin_pow_mul_gainFun (hd : 2 ≤ d) (r : ℝ) {φ : ℝ} (hφ : φ ∈ Ioo 0 π) :
    sin φ ^ (d - 2) * gainFun d B ε r (cos φ) =
      (Ioo (ε / 2) (π / 4)).indicator (fun φ => 2 * cancellationGain d B r (2 * φ)) φ := by
  have hkey : 1 / √2 < cos φ ↔ φ < π / 4 := by
    rw [show 1 / √2 = cos (π / 4) by rw [cos_pi_div_four]; field_simp; rw [sq_sqrt zero_le_two]]
    exact strictAntiOn_cos.lt_iff_gt (show π / 4 ∈ Icc 0 π from
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩) (show φ ∈ Icc 0 π from ⟨hφ.1.le, hφ.2.le⟩)
  rw [gainFun]
  by_cases h : φ < π / 4
  · have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], by linarith [pi_pos]⟩
    have h2 : 2 * cos φ ^ 2 - 1 = cos (2 * φ) := (cos_two_mul φ).symm
    rw [indicator_of_mem (show cos φ ∈ Ioi (1 / √2) from hkey.2 h), h2, angularTruncation,
      arccos_cos (by linarith [hφ.1]) (by linarith [pi_pos])]
    by_cases h' : ε < 2 * φ
    · rw [if_pos h', indicator_of_mem (show φ ∈ Ioo (ε / 2) (π / 4) from ⟨by linarith, h⟩),
        cancellationGain,
        mul_div_cancel_left₀ φ two_ne_zero, sin_two_mul]
      obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
      simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega]
      have hc' := hc.ne'
      simp only [inv_pow, mul_pow, pow_succ]
      field_simp
    · rw [if_neg h', indicator_of_notMem (show φ ∉ Ioo (ε / 2) (π / 4) from
        fun hm => h' (by linarith [hm.1])), mul_zero, mul_zero]
  · rw [indicator_of_notMem (show cos φ ∉ Ioi (1 / √2) from fun hm => h (hkey.1 hm)),
      indicator_of_notMem (show φ ∉ Ioo (ε / 2) (π / 4) from fun hm => h hm.2), mul_zero]

/-- `(Ioo (ε / 2) (π / 4)).indicator (fun φ => 2 * g (2 * φ))` is given pointwise by `fun φ => 2 *
(Ioo ε (π / 2)).indicator g (2 * φ)`. -/
private theorem indicator_two_mul (g : ℝ → ℝ) (ε : ℝ) :
    (Ioo (ε / 2) (π / 4)).indicator (fun φ => 2 * g (2 * φ)) =
      fun φ => 2 * (Ioo ε (π / 2)).indicator g (2 * φ) := by
  ext φ
  have hiff : 2 * φ ∈ Ioo ε (π / 2) ↔ φ ∈ Ioo (ε / 2) (π / 4) := by
    simp only [mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp only [indicator_apply, hiff]
  split_ifs <;> simp

/-- If `0 ≤ ε`, then `Ioo 0 π ∩ Ioo (ε / 2) (π / 4)` equals `Ioo (ε / 2) (π / 4)`. -/
private theorem Ioo_inter_Ioo_half (hε : 0 ≤ ε) :
    Ioo 0 π ∩ Ioo (ε / 2) (π / 4) = Ioo (ε / 2) (π / 4) :=
  inter_eq_right.2 fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2, pi_pos]⟩

/-- **Gain part, zonal form** (ADVW p. 338): after the change of variables `v ↦ v'`, the gain part
integrated over the sphere is `|S^{d−2}| ∫_ε^{π/2} sin^{d−2}θ cos^{−d}(θ/2) B(r/cos(θ/2), cos θ)`;
the substitution is `k'·σ = cos(θ/2)`. -/
private theorem integral_gainFun (hd : 2 ≤ d) {e : Vel d} (he : ‖e‖ = 1)
    (hB : Measurable (uncurry B)) (hε : 0 ≤ ε) (r : ℝ) :
    ∫ σ, gainFun d B ε r ⟪e, (σ : Vel d)⟫ ∂sphereMeasure d =
      UnitSphereArea.unitSphereArea (d - 1) * ∫ θ in Ioc ε (π / 2), cancellationGain d B r θ := by
  rw [integral_sphere_comp_inner hd he (measurable_gainFun_apply hB ε r),
    setIntegral_congr_fun measurableSet_Ioo fun θ hθ => sin_pow_mul_gainFun hd r hθ,
    setIntegral_indicator measurableSet_Ioo, Ioo_inter_Ioo_half hε,
    ← integral_indicator measurableSet_Ioo, indicator_two_mul, integral_const_mul,
    Measure.integral_comp_mul_left, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  simp only [smul_eq_mul, abs_inv, abs_two]
  ring

/-- Assume `2 ≤ d`, `‖e‖ = 1`, `uncurry B` is measurable, and `0 ≤ ε`. Then `(fun σ : sphere (0 :
Vel d) 1 => gainFun d B ε r ⟪e, (σ : Vel d)⟫)` is integrable with respect to `sphereMeasure d` if
and only if `cancellationGain d B r` is integrable on `Ioc ε (π / 2)`. -/
private theorem integrable_gainFun_iff (hd : 2 ≤ d) {e : Vel d} (he : ‖e‖ = 1)
    (hB : Measurable (uncurry B)) (hε : 0 ≤ ε) (r : ℝ) :
    Integrable (fun σ : sphere (0 : Vel d) 1 => gainFun d B ε r ⟪e, (σ : Vel d)⟫)
      (sphereMeasure d) ↔ IntegrableOn (cancellationGain d B r) (Ioc ε (π / 2)) := by
  rw [integrable_sphere_comp_inner_iff hd he (measurable_gainFun_apply hB ε r),
    integrableOn_congr_fun (fun θ hθ => sin_pow_mul_gainFun hd r hθ)
    measurableSet_Ioo, integrableOn_indicator_iff' measurableSet_Ioo, Ioo_inter_Ioo_half hε,
    integrableOn_Ioc_iff_integrableOn_Ioo, ← integrable_indicator_iff measurableSet_Ioo,
    ← integrable_indicator_iff measurableSet_Ioo, indicator_two_mul,
    integrable_const_mul_iff (isUnit_iff_ne_zero.2 two_ne_zero),
    integrable_comp_mul_left_iff _ two_ne_zero]

/-! ### The change of variables `v ↦ v'` in the gain term -/

/-- Assume `uncurry B` is measurable, `g₁` is measurable, and `g₂` is measurable. Then the map
`fun p => angularTruncation B ε (g₁ p) (g₂ p)` is measurable. -/
private theorem measurable_angularTruncation_comp {α : Type*} [MeasurableSpace α]
    (hB : Measurable (uncurry B)) (ε : ℝ) {g₁ g₂ : α → ℝ} (h₁ : Measurable g₁)
    (h₂ : Measurable g₂) : Measurable fun p => angularTruncation B ε (g₁ p) (g₂ p) := by
  simp only [angularTruncation]
  exact Measurable.ite (measurableSet_lt measurable_const (continuous_arccos.measurable.comp h₂))
    (hB.comp (h₁.prodMk h₂)) measurable_const

/-- Assume `uncurry B` is measurable, `g₁` is measurable, and `g₂` is measurable. Then the map
`fun p => gainFun d B ε (g₁ p) (g₂ p)` is measurable. -/
private theorem measurable_gainFun_comp {α : Type*} [MeasurableSpace α]
    (hB : Measurable (uncurry B)) (ε : ℝ) {g₁ g₂ : α → ℝ} (h₁ : Measurable g₁)
    (h₂ : Measurable g₂) : Measurable fun p => gainFun d B ε (g₁ p) (g₂ p) :=
  (measurable_gainFun hB ε).comp (h₁.prodMk h₂)

/-- `fun p : Vel d × α => ‖p.1 - vs‖` is measurable. -/
private theorem measurable_norm_sub_fst (vs : Vel d) {α : Type*} [MeasurableSpace α] :
    Measurable fun p : Vel d × α => ‖p.1 - vs‖ :=
  (measurable_fst.sub_const vs).norm

/-- `fun p : Vel d × sphere (0 : Vel d) 1 => ⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖` is
measurable. -/
private theorem measurable_cosAngle (vs : Vel d) :
    Measurable fun p : Vel d × sphere (0 : Vel d) 1 =>
      ⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖ :=
  ((by fun_prop : Continuous fun p : Vel d × sphere (0 : Vel d) 1 =>
    ⟪p.1 - vs, (p.2 : Vel d)⟫).measurable).div (measurable_norm_sub_fst vs)

/-- `fun p : Vel d × sphere (0 : Vel d) 1 => postVel p.1 vs p.2` is measurable. -/
private theorem measurable_postVel (vs : Vel d) :
    Measurable fun p : Vel d × sphere (0 : Vel d) 1 => postVel p.1 vs p.2 := by
  simp only [postVel]
  exact (by fun_prop : Continuous fun p : Vel d × sphere (0 : Vel d) 1 =>
    (1 / 2 : ℝ) • (p.1 + vs) + (‖p.1 - vs‖ / 2) • (p.2 : Vel d)).measurable

/-- If `2 ≤ d`, then for almost every `v` with respect to `(volume : Measure (Vel d))`, `v`
differs from `vs`. -/
private theorem ae_ne (hd : 2 ≤ d) (vs : Vel d) : ∀ᵐ v ∂(volume : Measure (Vel d)), v ≠ vs := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  exact ae_iff.2 (by simp [measure_singleton])

/-- If `σ ≠ 0`, then for almost every `v` with respect to `(volume : Measure (Vel d))`, `⟪v - vs,
σ⟫` is nonzero. -/
private theorem ae_inner_sub_ne_zero (vs : Vel d) {σ : Vel d} (hσ : σ ≠ 0) :
    ∀ᵐ v ∂(volume : Measure (Vel d)), ⟪v - vs, σ⟫ ≠ 0 := by
  have h0 : volume ((ℝ ∙ σ)ᗮ : Set (Vel d)) = 0 :=
    Measure.addHaar_submodule _ _ (by
      rw [Ne, Submodule.orthogonal_eq_top_iff, Submodule.span_singleton_eq_bot]
      exact hσ)
  have hpre : {v : Vel d | ¬⟪v - vs, σ⟫ ≠ 0} =
      (fun v => v + -vs) ⁻¹' ((ℝ ∙ σ)ᗮ : Set (Vel d)) := by
    ext v
    simp [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm, sub_eq_add_neg]
  rw [ae_iff, hpre, measure_preimage_add_right]
  exact h0

/-- Off the forward hemisphere `⟪v − v⋆, σ⟫ > 0`, the kernel vanishes a.e. (forward support). -/
private theorem angularTruncation_mul_ae_eq_indicator (hfwd : ∀ r t, t < 0 → B r t = 0)
    (vs : Vel d) {σ : Vel d} (hσ : σ ≠ 0) (F : Vel d → ℝ) :
    (fun v => angularTruncation B ε ‖v - vs‖ (⟪v - vs, σ⟫ / ‖v - vs‖) * F v) =ᵐ[volume]
      {v | 0 < ⟪v - vs, σ⟫}.indicator
        (fun v => angularTruncation B ε ‖v - vs‖ (⟪v - vs, σ⟫ / ‖v - vs‖) * F v) := by
  filter_upwards [ae_inner_sub_ne_zero vs hσ] with v hv
  by_cases h : 0 < ⟪v - vs, σ⟫
  · rw [indicator_of_mem (show v ∈ {v | 0 < ⟪v - vs, σ⟫} from h)]
  · have hne : v - vs ≠ 0 := fun h0 => hv (by rw [h0, inner_zero_left])
    have hc : ⟪v - vs, σ⟫ / ‖v - vs‖ < 0 :=
      div_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.1 h) hv) (norm_pos_iff.2 hne)
    rw [indicator_of_notMem (show v ∉ {v | 0 < ⟪v - vs, σ⟫} from h), angularTruncation,
      hfwd _ _ hc]
    simp

/-- `{v : Vel d | 0 < ⟪v - vs, σ⟫}` is measurable. -/
private theorem measurableSet_inner_sub_pos (vs σ : Vel d) :
    MeasurableSet {v : Vel d | 0 < ⟪v - vs, σ⟫} :=
  measurableSet_lt measurable_const
    ((continuous_id.sub continuous_const).inner continuous_const).measurable

/-- `{v : Vel d | 1 / √2 < ⟪v - vs, σ⟫ / ‖v - vs‖}` is measurable. -/
private theorem measurableSet_cosAngle_gt (vs σ : Vel d) :
    MeasurableSet {v : Vel d | 1 / √2 < ⟪v - vs, σ⟫ / ‖v - vs‖} :=
  measurableSet_lt measurable_const
    ((((continuous_id.sub continuous_const).inner continuous_const).measurable).div
      (continuous_id.sub continuous_const).norm.measurable)

/-- The change of variables `v ↦ v'` in the gain term at fixed `v⋆, σ` (ADVW p. 337). -/
private theorem integral_angularTruncation_mul_postVel (hfwd : ∀ r t, t < 0 → B r t = 0)
    (vs : Vel d) {σ : Vel d} (hσ : ‖σ‖ = 1) (F : Vel d → ℝ) :
    ∫ v, angularTruncation B ε ‖v - vs‖ (⟪v - vs, σ⟫ / ‖v - vs‖) * F (postVel v vs σ) =
      ∫ v, gainFun d B ε ‖v - vs‖ (⟪v - vs, σ⟫ / ‖v - vs‖) * F v := by
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
  rw [integral_congr_ae (angularTruncation_mul_ae_eq_indicator hfwd vs hσ0 _),
    integral_indicator (measurableSet_inner_sub_pos vs σ)]
  have h := setIntegral_kernel_smul_comp_postVel hσ vs (angularTruncation B ε) F
  simp only [smul_eq_mul] at h
  rw [h, ← integral_indicator (measurableSet_cosAngle_gt vs σ)]
  congr 1
  ext v
  simp only [gainFun, indicator, mem_setOf_eq, mem_Ioi]
  split_ifs <;> ring

/-- If `∀ r t, t < 0 → B r t = 0` and `‖σ‖ = 1`, then `∫⁻ v, ‖angularTruncation B ε ‖v - vs‖ (⟪v -
vs, σ⟫ / ‖v - vs‖) * F (postVel v vs σ)‖ₑ` is the integral `∫⁻ v, ‖gainFun d B ε ‖v - vs‖ (⟪v -
vs, σ⟫ / ‖v - vs‖) * F v‖ₑ`. -/
private theorem lintegral_angularTruncation_mul_postVel (hfwd : ∀ r t, t < 0 → B r t = 0)
    (vs : Vel d) {σ : Vel d} (hσ : ‖σ‖ = 1) (F : Vel d → ℝ) :
    ∫⁻ v, ‖angularTruncation B ε ‖v - vs‖ (⟪v - vs, σ⟫ / ‖v - vs‖) * F (postVel v vs σ)‖ₑ =
      ∫⁻ v, ‖gainFun d B ε ‖v - vs‖ (⟪v - vs, σ⟫ / ‖v - vs‖) * F v‖ₑ := by
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
  have hae := angularTruncation_mul_ae_eq_indicator (ε := ε) hfwd vs hσ0
    (fun v => F (postVel v vs σ))
  refine (lintegral_congr_ae (hae.fun_comp (‖·‖ₑ))).trans ?_
  simp only [comp_apply, enorm_indicator_eq_indicator_enorm]
  rw [lintegral_indicator (measurableSet_inner_sub_pos vs σ)]
  have h := setLIntegral_kernel_mul_comp_postVel hσ vs
    (fun r t => ‖angularTruncation B ε r t‖ₑ) (fun v => ‖F v‖ₑ)
  simp only [← enorm_mul] at h
  rw [h, ← lintegral_indicator (measurableSet_cosAngle_gt vs σ)]
  congr 1
  ext v
  simp only [gainFun, indicator, mem_setOf_eq, mem_Ioi]
  split_ifs with h1
  · have hJ : (0 : ℝ) ≤ 2 ^ (d - 1) / (⟪v - vs, σ⟫ / ‖v - vs‖) ^ 2 := by positivity
    simp only [enorm_mul, Real.enorm_of_nonneg hJ, mul_assoc]
  · simp

/-- The gain term before and after the change of variables `v ↦ v'` is integrable at the same
time. -/
private theorem integrable_gain_iff_gainFun (hB : Measurable (uncurry B))
    (hfwd : ∀ r t, t < 0 → B r t = 0) {f : Vel d → ℝ} (hf : Measurable f) (vs : Vel d) :
    Integrable (fun p : Vel d × sphere (0 : Vel d) 1 => angularTruncation B ε ‖p.1 - vs‖
        (⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖) * f (postVel p.1 vs p.2))
      (volume.prod (sphereMeasure d)) ↔
    Integrable (fun p : Vel d × sphere (0 : Vel d) 1 =>
        gainFun d B ε ‖p.1 - vs‖ (⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖) * f p.1)
      (volume.prod (sphereMeasure d)) := by
  have hm1 : Measurable fun p : Vel d × sphere (0 : Vel d) 1 => angularTruncation B ε
      ‖p.1 - vs‖ (⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖) * f (postVel p.1 vs p.2) :=
    (measurable_angularTruncation_comp hB ε (measurable_norm_sub_fst vs)
      (measurable_cosAngle vs)).mul (hf.comp (measurable_postVel vs))
  have hm2 : Measurable fun p : Vel d × sphere (0 : Vel d) 1 =>
      gainFun d B ε ‖p.1 - vs‖ (⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖) * f p.1 :=
    (measurable_gainFun_comp hB ε (measurable_norm_sub_fst vs) (measurable_cosAngle vs)).mul
      (hf.comp measurable_fst)
  have hl : ∫⁻ p, ‖angularTruncation B ε ‖p.1 - vs‖ (⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖) *
      f (postVel p.1 vs p.2)‖ₑ ∂(volume.prod (sphereMeasure d)) =
      ∫⁻ p, ‖gainFun d B ε ‖p.1 - vs‖ (⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖) * f p.1‖ₑ
        ∂(volume.prod (sphereMeasure d)) := by
    rw [lintegral_prod_symm _ hm1.enorm.aemeasurable, lintegral_prod_symm _ hm2.enorm.aemeasurable]
    exact lintegral_congr fun σ =>
      lintegral_angularTruncation_mul_postVel hfwd vs (norm_eq_of_mem_sphere σ) f
  simp only [Integrable, hm1.aestronglyMeasurable, hm2.aestronglyMeasurable, true_and,
    hasFiniteIntegral_iff_enorm, hl]

/-! ### Transfer of integrability between the `(v, σ)` and `(v, θ)` variables -/

/-- `⟪v - vs, σ⟫ / ‖v - vs‖` equals `⟪‖v - vs‖⁻¹ • (v - vs), σ⟫`. -/
private theorem cosAngle_eq_inner {v vs : Vel d} (σ : Vel d) :
    ⟪v - vs, σ⟫ / ‖v - vs‖ = ⟪‖v - vs‖⁻¹ • (v - vs), σ⟫ := by
  rw [real_inner_smul_left, div_eq_inv_mul]

/-- Integrability of the rotationally reduced collision integrand is equivalent to integrability
of the corresponding velocity and scattering-cosine integral. -/
private theorem integrable_prod_sphere_iff (hd : 2 ≤ d) {G K : ℝ → ℝ → ℝ}
    (hG : Measurable (uncurry G)) (hK : Measurable (uncurry K)) {s : Set ℝ}
    (hint : ∀ r (e : Vel d), ‖e‖ = 1 → (Integrable (fun σ : sphere (0 : Vel d) 1 =>
      G r ⟪e, (σ : Vel d)⟫) (sphereMeasure d) ↔ IntegrableOn (K r) s))
    (hnorm : ∀ r (e : Vel d), ‖e‖ = 1 → ∫ σ, ‖G r ⟪e, (σ : Vel d)⟫‖ ∂sphereMeasure d =
      UnitSphereArea.unitSphereArea (d - 1) * ∫ θ in s, ‖K r θ‖)
    {f : Vel d → ℝ} (hf : Measurable f) (vs : Vel d) :
    Integrable (fun p : Vel d × sphere (0 : Vel d) 1 =>
        G ‖p.1 - vs‖ (⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖) * f p.1)
      (volume.prod (sphereMeasure d)) ↔
    Integrable (fun p : Vel d × ℝ => f p.1 * K ‖p.1 - vs‖ p.2)
      (volume.prod (volume.restrict s)) := by
  have hm1 : Measurable fun p : Vel d × sphere (0 : Vel d) 1 =>
      G ‖p.1 - vs‖ (⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖) * f p.1 :=
    (hG.comp ((measurable_norm_sub_fst vs).prodMk (measurable_cosAngle vs))).mul
      (hf.comp measurable_fst)
  have hm2 : Measurable fun p : Vel d × ℝ => f p.1 * K ‖p.1 - vs‖ p.2 :=
    (hf.comp measurable_fst).mul (hK.comp ((measurable_norm_sub_fst vs).prodMk measurable_snd))
  have hS := unitSphereArea_pos hd
  have key : ∀ v, v ≠ vs →
      ((Integrable (fun σ : sphere (0 : Vel d) 1 =>
          G ‖v - vs‖ (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) * f v) (sphereMeasure d) ↔
        Integrable (fun θ => f v * K ‖v - vs‖ θ) (volume.restrict s)) ∧
      ∫ σ, ‖G ‖v - vs‖ (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) * f v‖ ∂sphereMeasure d =
        UnitSphereArea.unitSphereArea (d - 1) * ∫ θ in s, ‖f v * K ‖v - vs‖ θ‖) := by
    intro v hv
    have he : ‖‖v - vs‖⁻¹ • (v - vs)‖ = 1 := norm_smul_inv_norm (sub_ne_zero.2 hv)
    simp only [cosAngle_eq_inner]
    refine ⟨?_, ?_⟩
    · by_cases hfv : f v = 0
      · simp [hfv]
      · rw [integrable_mul_const_iff (isUnit_iff_ne_zero.2 hfv),
          integrable_const_mul_iff (isUnit_iff_ne_zero.2 hfv), hint _ _ he]
        exact Iff.rfl
    · simp only [norm_mul]
      rw [integral_mul_const, integral_const_mul, hnorm _ _ he]
      ring
  rw [integrable_prod_iff hm1.aestronglyMeasurable, integrable_prod_iff hm2.aestronglyMeasurable]
  refine and_congr (eventually_congr ?_) ?_
  · filter_upwards [ae_ne hd vs] with v hv
    exact (key v hv).1
  · refine integrable_congr ?_ |>.trans (integrable_const_mul_iff
      (isUnit_iff_ne_zero.2 hS.ne') _)
    filter_upwards [ae_ne hd vs] with v hv
    exact (key v hv).2

/-- The norm of `angularTruncation B ε r t` equals `angularTruncation (fun r t => |B r t|) ε r t`.
-/
private theorem norm_angularTruncation (r t : ℝ) :
    ‖angularTruncation B ε r t‖ = angularTruncation (fun r t => |B r t|) ε r t := by
  simp only [angularTruncation]
  split_ifs <;> simp

/-- The norm of `gainFun d B ε r t` equals `gainFun d (fun r t => |B r t|) ε r t`. -/
private theorem norm_gainFun (r t : ℝ) :
    ‖gainFun d B ε r t‖ = gainFun d (fun r t => |B r t|) ε r t := by
  simp only [gainFun, indicator, mem_Ioi]
  split_ifs with h
  · rw [norm_mul, norm_angularTruncation, Real.norm_of_nonneg (by positivity)]
  · simp

/-- If `uncurry B` is measurable, then `uncurry fun r t => |B r t|` is measurable. -/
private theorem abs_measurable (hB : Measurable (uncurry B)) :
    Measurable (uncurry fun r t => |B r t|) :=
  continuous_abs.measurable.comp hB

/-- If `0 ≤ ε` and `θ ∈ Ioc ε (π / 2)`, then `sin θ ^ (d - 2)` is nonnegative. -/
private theorem sin_pow_nonneg_of_mem {θ : ℝ} (hε : 0 ≤ ε) (hθ : θ ∈ Ioc ε (π / 2)) :
    0 ≤ sin θ ^ (d - 2) :=
  pow_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, pi_pos])) _

/-- **Loss term, integrability transfer**: the truncated loss term `B_ε(|v − v⋆|, k·σ) f(v)` is
integrable on `ℝᵈ × S^{d−1}` iff `f(v) sin^{d−2}θ B(|v − v⋆|, cos θ)` is integrable on
`ℝᵈ × (ε, π/2]`. -/
theorem integrable_angularTruncation_mul_iff (hd : 2 ≤ d) (hB : Measurable (uncurry B))
    (hfwd : ∀ r t, t < 0 → B r t = 0) (hε : 0 ≤ ε) {f : Vel d → ℝ} (hf : Measurable f)
    (vs : Vel d) :
    Integrable (fun p : Vel d × sphere (0 : Vel d) 1 => angularTruncation B ε ‖p.1 - vs‖
        (⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖) * f p.1) (volume.prod (sphereMeasure d)) ↔
    Integrable (fun p : Vel d × ℝ => f p.1 * cancellationLoss d B ‖p.1 - vs‖ p.2)
      (volume.prod (volume.restrict (Ioc ε (π / 2)))) := by
  refine integrable_prod_sphere_iff hd (measurable_angularTruncation hB ε)
    (measurable_cancellationLoss hB)
    (fun r e he => integrable_angularTruncation_iff hd he hB hfwd hε r)
    (fun r e he => ?_) hf vs
  simp only [norm_angularTruncation]
  rw [integral_angularTruncation hd he (abs_measurable hB)
    (fun r t ht => by simp [hfwd r t ht]) hε r]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
  simp only [cancellationLoss, norm_mul, Real.norm_of_nonneg (sin_pow_nonneg_of_mem hε hθ),
    Real.norm_eq_abs]

/-- **Gain term, integrability transfer**: the truncated gain term `B_ε(|v − v⋆|, k·σ) f(v')` is
integrable on `ℝᵈ × S^{d−1}` iff `f(v) sin^{d−2}θ cos^{−d}(θ/2) B(|v − v⋆|/cos(θ/2), cos θ)` is
integrable on `ℝᵈ × (ε, π/2]` (change of variables `v ↦ v'`, then `k'·σ = cos(θ/2)`). -/
theorem integrable_angularTruncation_mul_postVel_iff (hd : 2 ≤ d) (hB : Measurable (uncurry B))
    (hfwd : ∀ r t, t < 0 → B r t = 0) (hε : 0 ≤ ε) {f : Vel d → ℝ} (hf : Measurable f)
    (vs : Vel d) :
    Integrable (fun p : Vel d × sphere (0 : Vel d) 1 => angularTruncation B ε ‖p.1 - vs‖
        (⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖) * f (postVel p.1 vs p.2))
      (volume.prod (sphereMeasure d)) ↔
    Integrable (fun p : Vel d × ℝ => f p.1 * cancellationGain d B ‖p.1 - vs‖ p.2)
      (volume.prod (volume.restrict (Ioc ε (π / 2)))) := by
  rw [integrable_gain_iff_gainFun hB hfwd hf vs]
  refine integrable_prod_sphere_iff hd (measurable_gainFun hB ε) (measurable_cancellationGain hB)
    (fun r e he => integrable_gainFun_iff hd he hB hε r) (fun r e he => ?_) hf vs
  simp only [norm_gainFun]
  rw [integral_gainFun hd he (abs_measurable hB) hε r]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
  have hc : 0 < cos (θ / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_pos]⟩
  simp only [cancellationGain, norm_mul, Real.norm_of_nonneg (sin_pow_nonneg_of_mem hε hθ),
    norm_pow, norm_inv, Real.norm_of_nonneg hc.le, Real.norm_eq_abs]

/-- For a constant kinetic factor, the cutoff gain square at a fixed partner
velocity is the test mass times an angular coefficient. The coefficient is
independent of the partner velocity and of the test. -/
theorem integral_angularTruncation_maxwell_gain_eq
    (hd : 2 ≤ d) {b : ℝ → ℝ} (hb : Measurable b) (hfwd : ∀ t < 0, b t = 0)
    {ε : ℝ} (hε : 0 ≤ ε) (vs : Vel d) {f : Vel d → ℝ} (hf : Measurable f)
    (hgain : Integrable (fun p : Vel d × sphere (0 : Vel d) 1 =>
      angularTruncation (fun _ t => b t) ε ‖p.1 - vs‖
        (⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖) * f (postVel p.1 vs p.2))
      (volume.prod (sphereMeasure d))) :
    (∫ v : Vel d, ∫ σ : sphere (0 : Vel d) 1,
      angularTruncation (fun _ t => b t) ε ‖v - vs‖
        (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) * f (postVel v vs σ)
        ∂sphereMeasure d) =
      (UnitSphereArea.unitSphereArea (d - 1) *
        ∫ θ in Ioc ε (π / 2), cancellationGain d (fun _ t => b t) 0 θ) *
        ∫ v : Vel d, f v := by
  let B : ℝ → ℝ → ℝ := fun _ t => b t
  have hB : Measurable (uncurry B) := hb.comp measurable_snd
  have hfwdB : ∀ r t, t < 0 → B r t = 0 := fun _ t ht => hfwd t ht
  have hT := (integrable_gain_iff_gainFun hB hfwdB hf vs).1 hgain
  rw [integral_integral_swap hgain]
  have he : (∫ σ : sphere (0 : Vel d) 1, (∫ v : Vel d,
      angularTruncation B ε ‖v - vs‖ (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
        f (postVel v vs σ)) ∂sphereMeasure d) =
      ∫ σ : sphere (0 : Vel d) 1, (∫ v : Vel d,
        gainFun d B ε ‖v - vs‖ (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) * f v)
        ∂sphereMeasure d :=
    integral_congr_ae (ae_of_all _ fun σ =>
      integral_angularTruncation_mul_postVel hfwdB vs (norm_eq_of_mem_sphere σ) f)
  change (∫ σ : sphere (0 : Vel d) 1, (∫ v : Vel d,
      angularTruncation B ε ‖v - vs‖ (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
        f (postVel v vs σ)) ∂sphereMeasure d) = _
  rw [he, ← integral_integral_swap hT, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne hd vs] with v hv
  have hunit : ‖‖v - vs‖⁻¹ • (v - vs)‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hv)
  rw [integral_mul_const]
  simp only [cosAngle_eq_inner]
  rw [integral_gainFun hd hunit hB hε]
  rfl

/-- The cutoff loss term at Maxwell kinetic exponent factors into the
angular mass and the test mass, independently of the partner velocity. -/
theorem integral_angularTruncation_maxwell_loss_eq
    (hd : 2 ≤ d) {b : ℝ → ℝ} (hb : Measurable b) (hfwd : ∀ t < 0, b t = 0)
    {ε : ℝ} (hε : 0 ≤ ε) (vs : Vel d) (f : Vel d → ℝ) :
    (∫ v : Vel d, ∫ σ : sphere (0 : Vel d) 1,
      angularTruncation (fun _ t => b t) ε ‖v - vs‖
        (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) * f v ∂sphereMeasure d) =
      (UnitSphereArea.unitSphereArea (d - 1) *
        ∫ θ in Ioc ε (π / 2), cancellationLoss d (fun _ t => b t) 0 θ) *
        ∫ v : Vel d, f v := by
  let B : ℝ → ℝ → ℝ := fun _ t => b t
  have hB : Measurable (uncurry B) := hb.comp measurable_snd
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne hd vs] with v hv
  have hunit : ‖‖v - vs‖⁻¹ • (v - vs)‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hv)
  rw [integral_mul_const]
  simp only [cosAngle_eq_inner]
  rw [integral_angularTruncation hd hunit hB (fun _ t ht => hfwd t ht) hε]
  rfl

/-- Integrability of both cutoff terms at Maxwell kinetic exponent follows
from integrable gain and loss angular profiles and an integrable velocity test. -/
theorem integrable_angularTruncation_maxwell_gain_loss
    (hd : 2 ≤ d) {b : ℝ → ℝ} (hb : Measurable b) (hfwd : ∀ t < 0, b t = 0)
    {ε : ℝ} (hε : 0 ≤ ε) (vs : Vel d) {f : Vel d → ℝ}
    (hf : Measurable f) (hfi : Integrable f)
    (hG : IntegrableOn (cancellationGain d (fun _ t => b t) 0) (Ioc ε (π / 2)))
    (hL : IntegrableOn (cancellationLoss d (fun _ t => b t) 0) (Ioc ε (π / 2))) :
    Integrable (fun p : Vel d × sphere (0 : Vel d) 1 =>
      angularTruncation (fun _ t => b t) ε ‖p.1 - vs‖
        (⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖) * f (postVel p.1 vs p.2))
      (volume.prod (sphereMeasure d)) ∧
    Integrable (fun p : Vel d × sphere (0 : Vel d) 1 =>
      angularTruncation (fun _ t => b t) ε ‖p.1 - vs‖
        (⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖) * f p.1)
      (volume.prod (sphereMeasure d)) := by
  have hB : Measurable (uncurry fun (_ : ℝ) t => b t) := hb.comp measurable_snd
  have hdB : ∀ (_ : ℝ) t, t < 0 → b t = 0 := fun _ _ ht => hfwd _ ht
  exact ⟨(integrable_angularTruncation_mul_postVel_iff hd hB hdB hε hf vs).2
    (hfi.mul_prod hG), (integrable_angularTruncation_mul_iff hd hB hdB hε hf vs).2
    (hfi.mul_prod hL)⟩

/-! ### The cancellation lemma -/

/-- **Cancellation lemma, truncated** (ADVW Lemma 1, (27)–(28), for the truncated kernel
`B_ε = B 1_{θ > ε}`; `ε = 0` is the integrable case): for `d ≥ 2`, a measurable kernel
`B(|z|, cos θ)` vanishing for `cos θ < 0`, a measurable `f` and fixed `v⋆`,
`∫_{ℝᵈ} ∫_{S^{d−1}} B_ε(|v − v⋆|, cos θ) (f(v') − f(v)) dσ dv = ∫ f(v) S_ε(|v − v⋆|) dv`,
with `S_ε` the cancellation kernel (ADVW (28) truncated at `ε`). The hypotheses `hgain`, `hloss`
(absolute convergence of the gain and loss terms) are explicit integrability conditions where ADVW
take "the right-hand side of (27) as a definition of the left-hand side" (p. 336). -/
theorem integral_angularTruncation_postVel_sub_eq (hd : 2 ≤ d) (hB : Measurable (uncurry B))
    (hfwd : ∀ r t, t < 0 → B r t = 0) (hε : 0 ≤ ε) {f : Vel d → ℝ} (hf : Measurable f)
    (vs : Vel d)
    (hgain : Integrable (fun p : Vel d × sphere (0 : Vel d) 1 => angularTruncation B ε
      ‖p.1 - vs‖ (⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖) * f (postVel p.1 vs p.2))
      (volume.prod (sphereMeasure d)))
    (hloss : Integrable (fun p : Vel d × sphere (0 : Vel d) 1 => angularTruncation B ε
      ‖p.1 - vs‖ (⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖) * f p.1)
      (volume.prod (sphereMeasure d))) :
    ∫ v, ∫ σ, angularTruncation B ε ‖v - vs‖ (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
        (f (postVel v vs σ) - f v) ∂sphereMeasure d =
      ∫ v, f v * cancellationKernel d B ε ‖v - vs‖ := by
  have hT := (integrable_gain_iff_gainFun hB hfwd hf vs).1 hgain
  have h1 : ∫ v, ∫ σ, angularTruncation B ε ‖v - vs‖ (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
      (f (postVel v vs σ) - f v) ∂sphereMeasure d =
      ∫ v, ((∫ σ, angularTruncation B ε ‖v - vs‖ (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
        f (postVel v vs σ) ∂sphereMeasure d) - ∫ σ, angularTruncation B ε ‖v - vs‖
          (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) * f v ∂sphereMeasure d) := by
    refine integral_congr_ae ?_
    filter_upwards [hgain.prod_right_ae, hloss.prod_right_ae] with v h1 h2
    rw [← integral_sub h1 h2]
    simp only [mul_sub]
  have h2 : ∫ v, ∫ σ, angularTruncation B ε ‖v - vs‖ (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
      f (postVel v vs σ) ∂sphereMeasure d =
      ∫ v, ∫ σ, gainFun d B ε ‖v - vs‖ (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) * f v
        ∂sphereMeasure d := by
    refine (integral_integral_swap hgain).trans (Eq.trans ?_ (integral_integral_swap
      (f := fun v (σ : sphere (0 : Vel d) 1) =>
        gainFun d B ε ‖v - vs‖ (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) * f v) hT).symm)
    exact integral_congr_ae (ae_of_all _ fun σ =>
      integral_angularTruncation_mul_postVel hfwd vs (norm_eq_of_mem_sphere σ) f)
  rw [h1, integral_sub hgain.integral_prod_left hloss.integral_prod_left, h2,
    ← integral_sub hT.integral_prod_left hloss.integral_prod_left]
  refine integral_congr_ae ?_
  filter_upwards [hT.prod_right_ae, hloss.prod_right_ae, ae_ne hd vs] with v h1 h2 hv
  have he : ‖‖v - vs‖⁻¹ • (v - vs)‖ = 1 := norm_smul_inv_norm (sub_ne_zero.2 hv)
  simp only [cosAngle_eq_inner] at h1 h2 ⊢
  rw [integral_mul_const, integral_mul_const]
  by_cases hfv : f v = 0
  · simp [hfv]
  rw [integrable_mul_const_iff (isUnit_iff_ne_zero.2 hfv)] at h1 h2
  rw [integral_gainFun hd he hB hε, integral_angularTruncation hd he hB hfwd hε, cancellationKernel,
    setIntegral_congr_fun measurableSet_Ioc fun θ _ => cancellationIntegrand_eq_sub d B _ θ,
    integral_sub ((integrable_gainFun_iff hd he hB hε _).1 h1)
      ((integrable_angularTruncation_iff hd he hB hfwd hε _).1 h2)]
  ring

/-- `∫_ε^{π/2} g → ∫_0^{π/2} g` as `ε → 0⁺` for `g` integrable on `(0, π/2]`. -/
private theorem tendsto_setIntegral_Ioc {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 (π / 2))) :
    Tendsto (fun ε => ∫ θ in Ioc ε (π / 2), g θ) (𝓝[>] 0) (𝓝 (∫ θ in Ioc 0 (π / 2), g θ)) := by
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ θ in Ioc 0 (π / 2), (Ioc ε (π / 2)).indicator g θ =
      ∫ θ in Ioc ε (π / 2), g θ := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 (Ioc_subset_Ioc_left hε.le)]
  refine Tendsto.congr' heq (tendsto_integral_filter_of_dominated_convergence (fun θ => ‖g θ‖)
    (Eventually.of_forall fun ε => (hg.aestronglyMeasurable.indicator measurableSet_Ioc))
    (Eventually.of_forall fun ε => ae_of_all _ fun θ => norm_indicator_le_norm_self _ _)
    hg.norm ?_)
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun θ hθ => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hθ.1] with ε hε
  rw [indicator_of_mem (show θ ∈ Ioc ε (π / 2) from ⟨hε.2, hθ.2⟩)]

/-- **Cancellation lemma** (ADVW Lemma 1, (27)–(28)): for `d ≥ 2`, a measurable kernel
`B(|z|, cos θ)` vanishing for `cos θ < 0`, a measurable `f` and fixed `v⋆`,
`∫∫ B_ε(|v − v⋆|, cos θ) (f(v') − f(v)) dσ dv → ∫ f(v) S(|v − v⋆|) dv = (f ∗ S)(v⋆)` as `ε → 0⁺`,
with `S` given by ADVW (28) (`cancellationKernel d B 0`). The left side of ADVW (27) is understood
as the limit of the angular truncations `B_ε = B 1_{θ > ε}` (ADVW's "limiting procedure", p. 336).
Hypotheses, in place of ADVW's "right-hand side taken as definition": the truncated loss terms
converge absolutely (`hloss`; then so do the gain terms), and `f(v)` times the integrand of (28)
is integrable on `ℝᵈ × (0, π/2]` (`hS`). -/
theorem tendsto_integral_angularTruncation_postVel_sub (hd : 2 ≤ d)
    (hB : Measurable (uncurry B)) (hfwd : ∀ r t, t < 0 → B r t = 0) {f : Vel d → ℝ}
    (hf : Measurable f) (vs : Vel d)
    (hloss : ∀ ε > 0, Integrable (fun p : Vel d × sphere (0 : Vel d) 1 => angularTruncation B ε
      ‖p.1 - vs‖ (⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖) * f p.1)
      (volume.prod (sphereMeasure d)))
    (hS : Integrable (fun p : Vel d × ℝ => f p.1 * cancellationIntegrand d B ‖p.1 - vs‖ p.2)
      (volume.prod (volume.restrict (Ioc 0 (π / 2))))) :
    Tendsto (fun ε => ∫ v, ∫ σ, angularTruncation B ε ‖v - vs‖
        (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) * (f (postVel v vs σ) - f v) ∂sphereMeasure d)
      (𝓝[>] 0) (𝓝 (∫ v, f v * cancellationKernel d B 0 ‖v - vs‖)) := by
  have hgain : ∀ ε > 0, Integrable (fun p : Vel d × sphere (0 : Vel d) 1 => angularTruncation B ε
      ‖p.1 - vs‖ (⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖) * f (postVel p.1 vs p.2))
      (volume.prod (sphereMeasure d)) := by
    intro ε hε
    refine (integrable_angularTruncation_mul_postVel_iff hd hB hfwd hε.le hf vs).2 ?_
    have hS' := hS.mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono (Ioc_subset_Ioc_left hε.le) le_rfl))
    refine (hS'.add ((integrable_angularTruncation_mul_iff hd hB hfwd hε.le hf vs).1
      (hloss ε hε))).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, cancellationIntegrand_eq_sub]
    ring
  have hK : ∀ ε, StronglyMeasurable fun v : Vel d => ∫ θ in Ioc ε (π / 2),
      cancellationIntegrand d B ‖v - vs‖ θ := by
    intro ε
    have hm := (measurable_cancellationIntegrand (d := d) hB).comp
      ((measurable_norm_sub_fst vs).prodMk (measurable_snd (α := Vel d) (β := ℝ)))
    exact StronglyMeasurable.integral_prod_right
      (f := fun (v : Vel d) θ => cancellationIntegrand d B ‖v - vs‖ θ) hm.stronglyMeasurable
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) =>
    (integral_angularTruncation_postVel_sub_eq hd hB hfwd hε.le hf vs (hgain ε hε)
      (hloss ε hε)).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun v => UnitSphereArea.unitSphereArea (d - 1) *
      ∫ θ in Ioc 0 (π / 2), ‖f v * cancellationIntegrand d B ‖v - vs‖ θ‖)
    (Eventually.of_forall fun ε => (hf.stronglyMeasurable.mul
      ((hK ε).const_mul _)).aestronglyMeasurable) ?_
    (hS.integral_norm_prod_left.const_mul _) ?_
  · refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_
    filter_upwards [hS.prod_right_ae] with v hv
    rw [cancellationKernel, mul_left_comm, ← integral_const_mul, norm_mul,
      Real.norm_of_nonneg (UnitSphereArea.unitSphereArea_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_)
      (UnitSphereArea.unitSphereArea_nonneg _)
    exact setIntegral_mono_set hv.norm (ae_of_all _ fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall (Ioc_subset_Ioc_left hε.le))
  · filter_upwards [hS.prod_right_ae] with v hv
    by_cases hfv : f v = 0
    · simp [hfv]
    have hg : IntegrableOn (cancellationIntegrand d B ‖v - vs‖) (Ioc 0 (π / 2)) :=
      (integrable_const_mul_iff (isUnit_iff_ne_zero.2 hfv) _).1 hv
    exact ((tendsto_setIntegral_Ioc hg).const_mul _).const_mul _

/-! ### The form at fixed `v` (change `v⋆ ↦ v⋆'`) -/

/-- `v - ((2 : ℝ) • v - x)` equals `x - v`. -/
private theorem sub_two_smul_sub (v x : Vel d) : v - ((2 : ℝ) • v - x) = x - v := by module

/-- `postVelStar v ((2 : ℝ) • v - x) σ` equals `(2 : ℝ) • v - postVel x v σ`. -/
private theorem postVelStar_two_smul_sub (v x σ : Vel d) :
    postVelStar v ((2 : ℝ) • v - x) σ = (2 : ℝ) • v - postVel x v σ := by
  simp only [postVelStar, postVel, sub_two_smul_sub]
  module

/-- The reflection `v⋆ = 2v − x` turns the form at fixed `v` into ADVW's form at fixed `v⋆ = v`
for `x ↦ f(2v − x)`. -/
private theorem integral_angularTruncation_postVelStar_sub_eq_reflect (f : Vel d → ℝ)
    (v : Vel d) :
    ∫ vs, ∫ σ, angularTruncation B ε ‖v - vs‖ (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
        (f (postVelStar v vs σ) - f vs) ∂sphereMeasure d =
      ∫ x, ∫ σ, angularTruncation B ε ‖x - v‖ (⟪x - v, (σ : Vel d)⟫ / ‖x - v‖) *
        (f ((2 : ℝ) • v - postVel x v σ) - f ((2 : ℝ) • v - x)) ∂sphereMeasure d := by
  rw [← integral_sub_left_eq_self _ volume ((2 : ℝ) • v)]
  simp only [sub_two_smul_sub, postVelStar_two_smul_sub]

/-- `∫ vs, f vs * K ‖v - vs‖` is the integral `∫ x, f ((2 : ℝ) • v - x) * K ‖x - v‖`. -/
private theorem integral_mul_reflect (f : Vel d → ℝ) (K : ℝ → ℝ) (v : Vel d) :
    ∫ vs, f vs * K ‖v - vs‖ = ∫ x, f ((2 : ℝ) • v - x) * K ‖x - v‖ := by
  rw [← integral_sub_left_eq_self _ volume ((2 : ℝ) • v)]
  simp only [sub_two_smul_sub]

/-- If `F` is integrable with respect to `volume.prod μ`, then `fun p => F ((2 : ℝ) • v - p.1,
p.2)` is integrable with respect to `volume.prod μ`. -/
private theorem integrable_comp_reflect {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] (v : Vel d) {F : Vel d × α → ℝ} (hF : Integrable F (volume.prod μ)) :
    Integrable (fun p => F ((2 : ℝ) • v - p.1, p.2)) (volume.prod μ) :=
  (((Measure.measurePreserving_sub_left volume ((2 : ℝ) • v)).prod
    (MeasurePreserving.id μ)).integrable_comp hF.aestronglyMeasurable).2 hF

/-- **Cancellation lemma at fixed `v`, truncated** (the form used by Alexandre–Morimoto–Ukai–Xu–
Yang): `∫∫ B_ε(|v − v⋆|, cos θ) (f(v⋆') − f(v⋆)) dσ dv⋆ = ∫ f(v⋆) S_ε(|v − v⋆|) dv⋆`. It follows
from `integral_angularTruncation_postVel_sub_eq` by the reflection `v⋆ ↦ 2v − v⋆`. -/
theorem integral_angularTruncation_postVelStar_sub_eq (hd : 2 ≤ d)
    (hB : Measurable (uncurry B)) (hfwd : ∀ r t, t < 0 → B r t = 0) (hε : 0 ≤ ε)
    {f : Vel d → ℝ} (hf : Measurable f) (v : Vel d)
    (hgain : Integrable (fun p : Vel d × sphere (0 : Vel d) 1 => angularTruncation B ε
      ‖v - p.1‖ (⟪v - p.1, (p.2 : Vel d)⟫ / ‖v - p.1‖) * f (postVelStar v p.1 p.2))
      (volume.prod (sphereMeasure d)))
    (hloss : Integrable (fun p : Vel d × sphere (0 : Vel d) 1 => angularTruncation B ε
      ‖v - p.1‖ (⟪v - p.1, (p.2 : Vel d)⟫ / ‖v - p.1‖) * f p.1)
      (volume.prod (sphereMeasure d))) :
    ∫ vs, ∫ σ, angularTruncation B ε ‖v - vs‖ (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
        (f (postVelStar v vs σ) - f vs) ∂sphereMeasure d =
      ∫ vs, f vs * cancellationKernel d B ε ‖v - vs‖ := by
  rw [integral_angularTruncation_postVelStar_sub_eq_reflect, integral_mul_reflect]
  refine integral_angularTruncation_postVel_sub_eq hd hB hfwd hε
    (f := fun x => f ((2 : ℝ) • v - x)) (hf.comp (measurable_const.sub measurable_id)) v ?_ ?_
  · simpa only [sub_two_smul_sub, postVelStar_two_smul_sub] using integrable_comp_reflect v hgain
  · simpa only [sub_two_smul_sub] using integrable_comp_reflect v hloss

/-- **Cancellation lemma at fixed `v`** (the form used by Alexandre–Morimoto–Ukai–Xu–Yang):
`∫∫ B_ε(|v − v⋆|, cos θ) (f(v⋆') − f(v⋆)) dσ dv⋆ → ∫ f(v⋆) S(|v − v⋆|) dv⋆` as `ε → 0⁺`, under
the hypotheses of `tendsto_integral_angularTruncation_postVel_sub` in the variable `v⋆`. -/
theorem tendsto_integral_angularTruncation_postVelStar_sub (hd : 2 ≤ d)
    (hB : Measurable (uncurry B)) (hfwd : ∀ r t, t < 0 → B r t = 0) {f : Vel d → ℝ}
    (hf : Measurable f) (v : Vel d)
    (hloss : ∀ ε > 0, Integrable (fun p : Vel d × sphere (0 : Vel d) 1 => angularTruncation B ε
      ‖v - p.1‖ (⟪v - p.1, (p.2 : Vel d)⟫ / ‖v - p.1‖) * f p.1)
      (volume.prod (sphereMeasure d)))
    (hS : Integrable (fun p : Vel d × ℝ => f p.1 * cancellationIntegrand d B ‖v - p.1‖ p.2)
      (volume.prod (volume.restrict (Ioc 0 (π / 2))))) :
    Tendsto (fun ε => ∫ vs, ∫ σ, angularTruncation B ε ‖v - vs‖
        (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) * (f (postVelStar v vs σ) - f vs) ∂sphereMeasure d)
      (𝓝[>] 0) (𝓝 (∫ vs, f vs * cancellationKernel d B 0 ‖v - vs‖)) := by
  simp only [integral_angularTruncation_postVelStar_sub_eq_reflect, integral_mul_reflect]
  refine tendsto_integral_angularTruncation_postVel_sub hd hB hfwd
    (f := fun x => f ((2 : ℝ) • v - x)) (hf.comp (measurable_const.sub measurable_id)) v
    (fun ε hε => ?_) ?_
  · simpa only [sub_two_smul_sub] using integrable_comp_reflect v (hloss ε hε)
  · simpa only [sub_two_smul_sub] using integrable_comp_reflect v hS

/-! ### Power-law kernels (ADVW Remark 6) -/

/-- **ADVW Remark 6**: for `B(r, cos θ) = r^γ b(cos θ)`, `S(z) = c_{γ,b} |z|^γ` with
`c_{γ,b} = |S^{d−2}| ∫_0^{π/2} sin^{d−2}θ (cos^{−(γ+d)}(θ/2) − 1) b(cos θ) dθ`. (ADVW write the
kernel as `|v − v⋆|^γ cos θ`; `b(cos θ)` is meant.) -/
theorem cancellationKernel_rpow_mul (γ : ℝ) (b : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    cancellationKernel d (fun r t => r ^ γ * b t) 0 r = cancellationConst d γ b * r ^ γ := by
  rw [cancellationKernel, cancellationConst, setIntegral_congr_fun measurableSet_Ioc
    (g := fun θ => r ^ γ * (sin θ ^ (d - 2) * (cos (θ / 2) ^ (-(γ + d)) - 1) * b (cos θ)))
    fun θ hθ => ?_, integral_const_mul]
  · ring
  have hc : 0 < cos (θ / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_pos]⟩
  simp only [cancellationIntegrand]
  have hc' := hc.ne'
  rw [div_rpow hr hc.le, rpow_neg hc.le, rpow_add hc, rpow_natCast, inv_pow]
  field_simp

/-- **ADVW Remark 6**: the constant `c_{γ,b}` is nonnegative for `γ ≥ −d` and `b ≥ 0` on
`[0, 1]` (ADVW state `γ > −d`). -/
theorem cancellationConst_nonneg {γ : ℝ} (hγ : -(d : ℝ) ≤ γ) {b : ℝ → ℝ}
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) : 0 ≤ cancellationConst d γ b := by
  refine mul_nonneg (UnitSphereArea.unitSphereArea_nonneg _)
    (setIntegral_nonneg measurableSet_Ioc fun θ hθ => ?_)
  have hc : 0 < cos (θ / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_pos]⟩
  refine mul_nonneg (mul_nonneg (sin_pow_nonneg_of_mem le_rfl hθ) (sub_nonneg.2
    (one_le_rpow_of_pos_of_le_one_of_nonpos hc (cos_le_one _) (by linarith)))) (hb _ ⟨?_, ?_⟩)
  · exact cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  · exact cos_le_one _

/-! ### Kernels with quadratic growth (ADVW Corollary 2(1)) -/

/-- `(1 + ‖v - vs‖) ^ 2` is bounded above by `(1 + ‖v‖) ^ 2 * (1 + ‖vs‖) ^ 2`. -/
private theorem one_add_norm_sub_sq_le (v vs : Vel d) :
    (1 + ‖v - vs‖) ^ 2 ≤ (1 + ‖v‖) ^ 2 * (1 + ‖vs‖) ^ 2 := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  nlinarith [norm_sub_le v vs, norm_nonneg v, norm_nonneg vs]

/-- If `fun v => f v * (1 + ‖v‖) ^ 2` is integrable, then `fun v => |f v| * (1 + ‖v‖) ^ 2` is
integrable. -/
private theorem integrable_abs_mul_sq {f : Vel d → ℝ}
    (hf2 : Integrable fun v => f v * (1 + ‖v‖) ^ 2) :
    Integrable fun v => |f v| * (1 + ‖v‖) ^ 2 :=
  hf2.norm.congr (ae_of_all _ fun v => by
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (1 + ‖v‖))])

/-- If `∫_s |K(r, θ)| dθ ≤ C(1 + r)²` and `f ∈ L¹₂`, then `f(v) K(|v − v⋆|, θ)` is integrable on
`ℝᵈ × s` for every `v⋆`. -/
private theorem integrable_mul_of_le {K : ℝ → ℝ → ℝ} (hK : Measurable (uncurry K)) {s : Set ℝ}
    {C : ℝ} (h : ∀ r, 0 ≤ r → IntegrableOn (K r) s ∧ ∫ θ in s, |K r θ| ≤ C * (1 + r) ^ 2)
    {f : Vel d → ℝ} (hf : Measurable f) (hf2 : Integrable fun v => f v * (1 + ‖v‖) ^ 2)
    (vs : Vel d) :
    Integrable (fun p : Vel d × ℝ => f p.1 * K ‖p.1 - vs‖ p.2)
      (volume.prod (volume.restrict s)) := by
  have hm : Measurable fun p : Vel d × ℝ => f p.1 * K ‖p.1 - vs‖ p.2 :=
    (hf.comp measurable_fst).mul (hK.comp ((measurable_norm_sub_fst vs).prodMk measurable_snd))
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun v => (h _ (norm_nonneg (v - vs))).1.const_mul (f v), ?_⟩
  refine ((integrable_abs_mul_sq hf2).const_mul (|C| * (1 + ‖vs‖) ^ 2)).mono'
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  have hI : ∫ θ in s, ‖f v * K ‖v - vs‖ θ‖ = |f v| * ∫ θ in s, |K ‖v - vs‖ θ| := by
    simp only [norm_mul, Real.norm_eq_abs, integral_const_mul]
  rw [hI, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _))]
  calc |f v| * ∫ θ in s, |K ‖v - vs‖ θ|
      ≤ |f v| * (|C| * ((1 + ‖v‖) ^ 2 * (1 + ‖vs‖) ^ 2)) :=
        mul_le_mul_of_nonneg_left ((h _ (norm_nonneg _)).2.trans
          ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
            (mul_le_mul_of_nonneg_left (one_add_norm_sub_sq_le v vs) (abs_nonneg C))))
          (abs_nonneg _)
    _ = _ := by ring

/-- **Cancellation lemma for `f ∈ L¹₂`** (ADVW Lemma 1 in the setting of Corollary 2(1)): if the
integrand of (28) satisfies `∫_0^{π/2} |·| dθ ≤ C(1 + r)²` (the bound that Lemma 1's
`|S| ≤ C(Λ + |z|Λ′)` gives under Corollary 2's growth assumption with `0 ≤ γ ≤ 2`), the truncated
loss parts satisfy similar bounds, and `∫ |f| (1 + |v|)² < ∞`, then the limit of ADVW (27) holds
for **every** `v⋆` (ADVW: almost every `v⋆`). -/
theorem tendsto_integral_angularTruncation_postVel_sub_of_le (hd : 2 ≤ d)
    (hB : Measurable (uncurry B)) (hfwd : ∀ r t, t < 0 → B r t = 0) {f : Vel d → ℝ}
    (hf : Measurable f) (hf2 : Integrable fun v => f v * (1 + ‖v‖) ^ 2) {C : ℝ}
    (hS : ∀ r, 0 ≤ r → IntegrableOn (cancellationIntegrand d B r) (Ioc 0 (π / 2)) ∧
      ∫ θ in Ioc 0 (π / 2), |cancellationIntegrand d B r θ| ≤ C * (1 + r) ^ 2)
    (hL : ∀ ε > 0, ∃ C', ∀ r, 0 ≤ r → IntegrableOn (cancellationLoss d B r) (Ioc ε (π / 2)) ∧
      ∫ θ in Ioc ε (π / 2), |cancellationLoss d B r θ| ≤ C' * (1 + r) ^ 2)
    (vs : Vel d) :
    Tendsto (fun ε => ∫ v, ∫ σ, angularTruncation B ε ‖v - vs‖
        (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) * (f (postVel v vs σ) - f v) ∂sphereMeasure d)
      (𝓝[>] 0) (𝓝 (∫ v, f v * cancellationKernel d B 0 ‖v - vs‖)) := by
  refine tendsto_integral_angularTruncation_postVel_sub hd hB hfwd hf vs (fun ε hε => ?_)
    (integrable_mul_of_le (measurable_cancellationIntegrand hB) hS hf hf2 vs)
  obtain ⟨C', hC'⟩ := hL ε hε
  exact (integrable_angularTruncation_mul_iff hd hB hfwd hε.le hf vs).2
    (integrable_mul_of_le (measurable_cancellationLoss hB) hC' hf hf2 vs)

/-- **ADVW Corollary 2(1)**, the bound: if `∫_0^{π/2} |integrand of (28)| dθ ≤ C(1 + r)²`, then
`|∫ g(v⋆) (f ∗ S)(v⋆) dv⋆| ≤ |S^{d−2}| C ‖g‖_{L¹₂} ‖f‖_{L¹₂}` with `‖f‖_{L¹₂} = ∫ |f| (1 + |v|)²`.
By `tendsto_integral_angularTruncation_postVel_sub_of_le`, `(f ∗ S)(v⋆)` is the left side of
ADVW (27). -/
theorem abs_integral_mul_integral_mul_cancellationKernel_le {C : ℝ}
    (hS : ∀ r, 0 ≤ r → IntegrableOn (cancellationIntegrand d B r) (Ioc 0 (π / 2)) ∧
      ∫ θ in Ioc 0 (π / 2), |cancellationIntegrand d B r θ| ≤ C * (1 + r) ^ 2)
    {f g : Vel d → ℝ} (hf2 : Integrable fun v => f v * (1 + ‖v‖) ^ 2)
    (hg2 : Integrable fun v => g v * (1 + ‖v‖) ^ 2) :
    |∫ vs, g vs * ∫ v, f v * cancellationKernel d B 0 ‖v - vs‖| ≤
      UnitSphereArea.unitSphereArea (d - 1) * C * (∫ v, |g v| * (1 + ‖v‖) ^ 2) *
        ∫ v, |f v| * (1 + ‖v‖) ^ 2 := by
  set A := UnitSphereArea.unitSphereArea (d - 1)
  have hA : 0 ≤ A := UnitSphereArea.unitSphereArea_nonneg _
  have hC : 0 ≤ C := by
    have h0 := (hS 0 le_rfl).2
    have : 0 ≤ ∫ θ in Ioc 0 (π / 2), |cancellationIntegrand d B 0 θ| :=
      integral_nonneg fun θ => abs_nonneg _
    nlinarith
  set F := ∫ v, |f v| * (1 + ‖v‖) ^ 2
  have hK : ∀ r, 0 ≤ r → |cancellationKernel d B 0 r| ≤ A * C * (1 + r) ^ 2 := by
    intro r hr
    rw [cancellationKernel, abs_mul, abs_of_nonneg hA, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (hS r hr).2) hA
  have hin : ∀ vs, |∫ v, f v * cancellationKernel d B 0 ‖v - vs‖| ≤
      A * C * (1 + ‖vs‖) ^ 2 * F := by
    intro vs
    rw [← Real.norm_eq_abs, show A * C * (1 + ‖vs‖) ^ 2 * F =
      ∫ v, A * C * (1 + ‖vs‖) ^ 2 * (|f v| * (1 + ‖v‖) ^ 2) from (integral_const_mul _ _).symm]
    refine norm_integral_le_of_norm_le ((integrable_abs_mul_sq hf2).const_mul _)
      (ae_of_all _ fun v => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |f v| * |cancellationKernel d B 0 ‖v - vs‖|
        ≤ |f v| * (A * C * ((1 + ‖v‖) ^ 2 * (1 + ‖vs‖) ^ 2)) :=
          mul_le_mul_of_nonneg_left ((hK _ (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (one_add_norm_sub_sq_le v vs) (by positivity)))
            (abs_nonneg _)
      _ = _ := by ring
  rw [← Real.norm_eq_abs, show A * C * (∫ v, |g v| * (1 + ‖v‖) ^ 2) * F =
    ∫ vs, A * C * F * (|g vs| * (1 + ‖vs‖) ^ 2) by rw [integral_const_mul]; ring]
  refine norm_integral_le_of_norm_le ((integrable_abs_mul_sq hg2).const_mul _)
    (ae_of_all _ fun vs => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |g vs| * |∫ v, f v * cancellationKernel d B 0 ‖v - vs‖|
      ≤ |g vs| * (A * C * (1 + ‖vs‖) ^ 2 * F) := mul_le_mul_of_nonneg_left (hin vs) (abs_nonneg _)
    _ = _ := by ring

end KineticTheory.Boltzmann
