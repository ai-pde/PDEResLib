import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.Splitting
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.AngularMoments

/-!
# The bounded part `A_{δ,ε}` of the splitting (Proposition 4.8 of AMSY)

AMSY §4.2 writes `L f = Q(µ, f) + Q(f, µ)` in the perturbation variable `f` and splits off

  `A_{δ,ε} f = Q_{Φ₁,b₁}(f, µ) + Q⁺_{Φ₁,b₁}(µ, f)`
    `= ∫∫ Φ₁ b₁ (µ(v′) f(v⋆′) + µ(v⋆′) f(v′) - µ(v) f(v⋆)) dσ dv⋆`,

with `Φ₁ b₁` the bounded kernel of (4.1)–(4.2) (`cutoffKernel`). Proposition 4.8 states that
`A_{δ,ε}` is bounded from `L²(⟨v⟩^k)` into the Gaussian space `L²(µ^{-1/2})` for `k > 3/2`. Its
proof uses a "Young inequality for `Q⁺`" that AMSY do not cite.

Here the output is written in the conjugated variable of the Gaussian space,
`h = µ^{-1/2} A_{δ,ε} f ∈ L²(dv)` (`GaussianVelocitySpace`), and the operator is defined on all
of `L²(dv)` by its matrix elements:

  `⟪A f, φ⟫ = ∫ conj(µ^{-1/2}(v)(µ(v′) f(v⋆′) + µ(v⋆′) f(v′) - µ(v) f(v⋆))) φ(v) dµ_{Φ₁b₁}`

(`inner_boundedPartOp`), the integral running over the collision measure. The bound needs no
Young inequality and no moment: on the support of `Φ₁` the relative speed is at most `R`, so all
four velocities of a collision lie within `R` of `v` and `µ(w) ≤ e^{R²/2} µ(v)^{1/2}` for each
of them; Cauchy–Schwarz on the collision measure and the pre/post-collisional exchange then
reduce everything to the total cross-section `∫∫ Φ₁ b₁ dσ du` (`norm_boundedPartOp_le`).

## Main definitions

* `totalCrossSection J`: `∫_{ℝᵈ} ∫_{S^{d-1}} B(u, σ) dσ du`;
* `IsBoundedCutoff J R`: `J` is measurable, vanishes for relative speeds above `R`, and has
  finite total cross-section;
* `boundedPartPairing J f φ`: the matrix elements above;
* `boundedPartOp J`: the operator `f ↦ µ^{-1/2}(Q_J(f, µ) + Q⁺_J(µ, f))` on `L²(dv)`;
* `boundedPart K χ ε`: AMSY's `A_{δ,ε}`, i.e. `boundedPartOp (cutoffKernel K χ ε)`.

## Main results

* `lintegral_collisionMeasure_comp_fst` (and `_snd`, `_postVel`, `_postVelStar`): each of the
  four velocities of the collision measure has law `totalCrossSection J • dv`;
* `inner_boundedPartOp`, `norm_boundedPartOp_le`: the operator and its bound
  `‖A‖ ≤ 3 e^{R²/2} ∫∫ B`;
* `isBoundedCutoff_cutoffKernel`, `totalCrossSection_cutoffKernel_le`: the hypotheses hold for
  `Φ₁ b₁` under AMSY's kernel assumptions;
* `norm_boundedPart_le`: **Proposition 4.8** (on `L²(dv)`; the weighted version is in
  `WeightedEmbedding`).

## Hypotheses compared with AMSY

Proposition 4.8 assumes `k > 3/2`; the bound here holds from `L²(dv)`, hence from
`L²(⟨v⟩^k)` for every `k ≥ 0`. The kernel enters only through `Φ(r) = r^γ` for `r > 0` with
`γ ≥ 0` (AMSY: `0 < γ ≤ 1`), measurability of `Φ` and `b`, the angular tail bound of any order
`2s` (implied by AMSY (1.3)), `d ≥ 2`, `ε > 0`, and `χ = 0` beyond a radius `R` (AMSY: `R = δ⁻¹`).
-/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : ℕ}

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1

/-! ### The total cross-section and the marginals of the collision measure -/

/-- The **total cross-section** `∫_{ℝᵈ} ∫_{S^{d-1}} B(u, σ) dσ du` of a collision kernel. -/
def totalCrossSection (J : CollisionKernel d) : ℝ≥0∞ :=
  ∫⁻ u, ∫⁻ σ, ENNReal.ofReal (J.B u σ) ∂sphereMeasure d

section Marginals

variable {J : CollisionKernel d} (hk : Measurable J.kin) (hb : Measurable J.ang)
include hk hb

/-- `fun x : Z => ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2)` is measurable. -/
theorem measurable_collisionDensity :
    Measurable fun x : Z => ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2) :=
  (J.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal

/-- `∫ F dµ_B = ∫∫∫ B(v - v⋆, σ) F dσ dv⋆ dv`. -/
theorem lintegral_collisionMeasure_eq_iterated {F : Z → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂J.collisionMeasure =
      ∫⁻ v, ∫⁻ vs, ∫⁻ σ, ENNReal.ofReal (J.B (v - vs) σ) * F ((v, vs), σ) ∂sphereMeasure d := by
  have hm := (measurable_collisionDensity hk hb).mul hF
  rw [CollisionKernel.collisionMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_collisionDensity hk hb) hF,
    lintegral_prod _ hm.aemeasurable, lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
  rfl

/-- `fun u : Vel d => ∫⁻ σ, ENNReal.ofReal (J.B u σ) ∂sphereMeasure d` is measurable. -/
theorem measurable_lintegral_sphere_B :
    Measurable fun u : Vel d => ∫⁻ σ, ENNReal.ofReal (J.B u σ) ∂sphereMeasure d :=
  ((J.measurable_B_comp hk hb measurable_fst
    (measurable_subtype_coe.comp measurable_snd)).ennreal_ofReal).lintegral_prod_right'

/-- The incoming velocity `v` of the collision measure has law `(∫∫ B) dv`. -/
theorem lintegral_collisionMeasure_comp_fst {G : Vel d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x.1.1 ∂J.collisionMeasure = totalCrossSection J * ∫⁻ v, G v := by
  rw [lintegral_collisionMeasure_eq_iterated hk hb (F := fun x => G x.1.1) (hG.comp (by fun_prop)),
    ← lintegral_const_mul _ hG]
  refine lintegral_congr fun v => ?_
  simp_rw [lintegral_mul_const _ (measurable_B_sphere J hb _).ennreal_ofReal]
  rw [lintegral_mul_const (f := fun vs => ∫⁻ σ, ENNReal.ofReal (J.B (v - vs) σ) ∂sphereMeasure d)
    _ ((measurable_lintegral_sphere_B hk hb).comp (measurable_const.sub measurable_id)),
    totalCrossSection,
    lintegral_sub_left_eq_self (fun u => ∫⁻ σ, ENNReal.ofReal (J.B u σ) ∂sphereMeasure d) v]

/-- The incoming velocity `v⋆` of the collision measure has law `(∫∫ B) dv`. -/
theorem lintegral_collisionMeasure_comp_snd {G : Vel d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x.1.2 ∂J.collisionMeasure = totalCrossSection J * ∫⁻ v, G v := by
  rw [lintegral_collisionMeasure_eq_iterated hk hb (F := fun x => G x.1.2) (hG.comp (by fun_prop)),
    ← lintegral_const_mul _ hG]
  simp_rw [lintegral_mul_const _ (measurable_B_sphere J hb _).ennreal_ofReal]
  rw [lintegral_lintegral_swap (((measurable_lintegral_sphere_B hk hb).comp
    (measurable_fst.sub measurable_snd)).mul (hG.comp measurable_snd)).aemeasurable]
  refine lintegral_congr fun vs => ?_
  rw [lintegral_mul_const (f := fun v => ∫⁻ σ, ENNReal.ofReal (J.B (v - vs) σ) ∂sphereMeasure d)
    _ ((measurable_lintegral_sphere_B hk hb).comp (measurable_id.sub measurable_const)),
    totalCrossSection,
    lintegral_sub_right_eq_self (fun u => ∫⁻ σ, ENNReal.ofReal (J.B u σ) ∂sphereMeasure d) vs]

/-- The outgoing velocity `v′` has the law of `v` (pre/post-collisional exchange). -/
theorem lintegral_collisionMeasure_comp_postVel {G : Vel d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G (postVel x.1.1 x.1.2 x.2) ∂J.collisionMeasure = totalCrossSection J * ∫⁻ v, G v := by
  have h₁ : ∫⁻ x, G (postVel x.1.1 x.1.2 x.2) ∂J.collisionMeasure =
      ∫⁻ y, G y.2.1 ∂J.collisionMeasure.map collisionPair :=
    (lintegral_map (f := fun y : (Vel d × Vel d) × (Vel d × Vel d) => G y.2.1)
      (hG.comp measurable_snd.fst) continuous_collisionPair.measurable).symm
  rw [h₁, map_collisionPair_eq J hk hb,
    lintegral_map (f := fun y : (Vel d × Vel d) × (Vel d × Vel d) => G y.2.1)
      (hG.comp measurable_snd.fst) (continuous_swap.comp continuous_collisionPair).measurable]
  exact lintegral_collisionMeasure_comp_fst hk hb hG

/-- The outgoing velocity `v⋆′` has the law of `v⋆` (pre/post-collisional exchange). -/
theorem lintegral_collisionMeasure_comp_postVelStar {G : Vel d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G (postVelStar x.1.1 x.1.2 x.2) ∂J.collisionMeasure =
      totalCrossSection J * ∫⁻ v, G v := by
  have h₁ : ∫⁻ x, G (postVelStar x.1.1 x.1.2 x.2) ∂J.collisionMeasure =
      ∫⁻ y, G y.2.2 ∂J.collisionMeasure.map collisionPair :=
    (lintegral_map (f := fun y : (Vel d × Vel d) × (Vel d × Vel d) => G y.2.2)
      (hG.comp measurable_snd.snd) continuous_collisionPair.measurable).symm
  rw [h₁, map_collisionPair_eq J hk hb,
    lintegral_map (f := fun y : (Vel d × Vel d) × (Vel d × Vel d) => G y.2.2)
      (hG.comp measurable_snd.snd) (continuous_swap.comp continuous_collisionPair).measurable]
  exact lintegral_collisionMeasure_comp_snd hk hb hG

omit hk hb in
/-- **Cauchy–Schwarz on the collision measure**: for two velocities `p, q` of the collision
whose laws are `(∫∫ B) dv`, `∫ |f(p)| |g(q)| dµ_B ≤ (∫∫ B) ‖f‖₂ ‖g‖₂`. -/
theorem lintegral_enorm_mul_le {p q : Z → Vel d}
    (hp : ∀ G : Vel d → ℝ≥0∞, Measurable G →
      ∫⁻ x, G (p x) ∂J.collisionMeasure = totalCrossSection J * ∫⁻ v, G v)
    (hq : ∀ G : Vel d → ℝ≥0∞, Measurable G →
      ∫⁻ x, G (q x) ∂J.collisionMeasure = totalCrossSection J * ∫⁻ v, G v)
    (hpm : Measurable p) (hqm : Measurable q) {f g : Vel d → ℂ} (hf : Measurable f)
    (hg : Measurable g) :
    ∫⁻ x, ‖f (p x)‖ₑ * ‖g (q x)‖ₑ ∂J.collisionMeasure ≤
      totalCrossSection J * eLpNorm f 2 volume * eLpNorm g 2 volume := by
  have hfe : Measurable fun v => ‖f v‖ₑ ^ (2 : ℝ) := hf.enorm.pow_const _
  have hge : Measurable fun v => ‖g v‖ₑ ^ (2 : ℝ) := hg.enorm.pow_const _
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
    (f := fun x => ‖f (p x)‖ₑ) (g := fun x => ‖g (q x)‖ₑ)
    (hf.comp hpm).enorm.aemeasurable (hg.comp hqm).enorm.aemeasurable).trans (le_of_eq ?_)
  rw [hp (fun v => ‖f v‖ₑ ^ (2 : ℝ)) hfe, hq (fun v => ‖g v‖ₑ ^ (2 : ℝ)) hge,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have hN : totalCrossSection J ^ (1 / 2 : ℝ) * totalCrossSection J ^ (1 / 2 : ℝ) =
      totalCrossSection J := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  simp only [ENNReal.toReal_ofNat]
  rw [mul_mul_mul_comm, hN, ← mul_assoc]

end Marginals

/-! ### Collision geometry and Gaussian ratios -/

/-- If `‖σ‖ = 1`, then the norm of `v - postVel v vs σ` is bounded above by the norm of `v - vs`.
-/
theorem norm_sub_postVel_le (v vs : Vel d) {σ : Vel d} (hσ : ‖σ‖ = 1) :
    ‖v - postVel v vs σ‖ ≤ ‖v - vs‖ := by
  rw [norm_sub_rev, postVel_sub_self_eq_neg, norm_neg]
  exact norm_postVelStar_zero_le _ hσ

/-- If `‖σ‖ = 1`, then the norm of `v - postVelStar v vs σ` is bounded above by the norm of `v -
vs`. -/
theorem norm_sub_postVelStar_le (v vs : Vel d) {σ : Vel d} (hσ : ‖σ‖ = 1) :
    ‖v - postVelStar v vs σ‖ ≤ ‖v - vs‖ := by
  rw [sub_postVelStar]
  exact norm_postVel_zero_le hσ

/-- `stdMaxwellian d v` is bounded above by `1`. -/
theorem stdMaxwellian_le_one (v : Vel d) : stdMaxwellian d v ≤ 1 := by
  rw [stdMaxwellian_def]
  have h₁ : (2 * Real.pi) ^ (-(d : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi])
      (by have := d.cast_nonneg (α := ℝ); linarith)
  have h₂ : Real.exp (-‖v‖ ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg v])
  exact mul_le_one₀ h₁ (Real.exp_pos _).le h₂

/-- **Gaussian ratio** near the diagonal: `|a - b| ≤ R` gives `µ(a) ≤ e^{R²/2} µ(b)^{1/2}`. -/
theorem stdMaxwellian_le_exp_mul_sqrt {a b : Vel d} {R : ℝ} (h : ‖a - b‖ ≤ R) :
    stdMaxwellian d a ≤ Real.exp (R ^ 2 / 2) * Real.sqrt (stdMaxwellian d b) := by
  set c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi])
    (by have := d.cast_nonneg (α := ℝ); linarith)
  have hcs : c ≤ Real.sqrt c := by
    have h := Real.sqrt_le_sqrt hc1
    rw [Real.sqrt_one] at h
    calc c = Real.sqrt c * Real.sqrt c := (Real.mul_self_sqrt hc0).symm
      _ ≤ Real.sqrt c * 1 := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg c)
      _ = Real.sqrt c := mul_one _
  have hb : ‖b‖ ≤ ‖a‖ + R := by
    calc ‖b‖ = ‖a - (a - b)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a‖ + ‖a - b‖ := norm_sub_le _ _
      _ ≤ ‖a‖ + R := by linarith
  have hR : 0 ≤ R := (norm_nonneg _).trans h
  have he : Real.exp (-‖a‖ ^ 2 / 2) ≤ Real.exp (R ^ 2 / 2) * Real.exp (-‖b‖ ^ 2 / 2 / 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : ‖b‖ ^ 2 ≤ (‖a‖ + R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    nlinarith [sq_nonneg (‖a‖ - R)]
  rw [stdMaxwellian_def, stdMaxwellian_def, Real.sqrt_mul hc0, ← Real.exp_half]
  calc c * Real.exp (-‖a‖ ^ 2 / 2) ≤ Real.sqrt c * (Real.exp (R ^ 2 / 2) *
        Real.exp (-‖b‖ ^ 2 / 2 / 2)) :=
      mul_le_mul hcs he (Real.exp_pos _).le (Real.sqrt_nonneg c)
    _ = _ := by ring

/-! ### The integrand and the matrix elements of `A` -/

/-- The integrand `µ^{-1/2}(v) (µ(v′) f(v⋆′) + µ(v⋆′) f(v′) - µ(v) f(v⋆))` of
`µ^{-1/2}(Q(f, µ) + Q⁺(µ, f))`. -/
def boundedPartIntegrand (f : Vel d → ℂ) (x : Z) : ℂ :=
  ((Real.sqrt (stdMaxwellian d x.1.1))⁻¹ : ℂ) *
    ((stdMaxwellian d (postVel x.1.1 x.1.2 x.2) : ℂ) * f (postVelStar x.1.1 x.1.2 x.2) +
      (stdMaxwellian d (postVelStar x.1.1 x.1.2 x.2) : ℂ) * f (postVel x.1.1 x.1.2 x.2) -
      (stdMaxwellian d x.1.1 : ℂ) * f x.1.2)

/-- `boundedPartIntegrand` preserves addition. -/
theorem boundedPartIntegrand_add (f g : Vel d → ℂ) :
    boundedPartIntegrand (f + g) = boundedPartIntegrand f + boundedPartIntegrand g := by
  funext x
  simp only [boundedPartIntegrand, Pi.add_apply]
  ring

/-- `boundedPartIntegrand` preserves scalar multiplication. -/
theorem boundedPartIntegrand_smul (c : ℂ) (f : Vel d → ℂ) :
    boundedPartIntegrand (c • f) = c • boundedPartIntegrand f := by
  funext x
  simp only [boundedPartIntegrand, Pi.smul_apply, smul_eq_mul]
  ring

/-- `stdMaxwellian d` is continuous. -/
theorem continuous_stdMaxwellian : Continuous (stdMaxwellian d) :=
  continuous_maxwellian (ρ := 1) (u := 0) (θ := 1)

/-- If `f` is measurable, then `boundedPartIntegrand f` is measurable. -/
theorem measurable_boundedPartIntegrand {f : Vel d → ℂ} (hf : Measurable f) :
    Measurable (boundedPartIntegrand f) := by
  have hμ : Measurable fun w : Vel d => (stdMaxwellian d w : ℂ) :=
    Complex.measurable_ofReal.comp continuous_stdMaxwellian.measurable
  have hp : Measurable fun x : Z => postVel x.1.1 x.1.2 x.2 := by fun_prop
  have hs : Measurable fun x : Z => postVelStar x.1.1 x.1.2 x.2 := by fun_prop
  have hv : Measurable fun x : Z => x.1.1 := by fun_prop
  have hw : Measurable fun x : Z => x.1.2 := by fun_prop
  have hq : Measurable fun x : Z => ((Real.sqrt (stdMaxwellian d x.1.1))⁻¹ : ℂ) :=
    (Complex.measurable_ofReal.comp (continuous_stdMaxwellian.sqrt.measurable.comp hv)).inv
  unfold boundedPartIntegrand
  exact hq.mul ((((hμ.comp hp).mul (hf.comp hs)).add ((hμ.comp hs).mul (hf.comp hp))).sub
    ((hμ.comp hv).mul (hf.comp hw)))

/-- The integrand respects equality almost everywhere. -/
theorem boundedPartIntegrand_congr (J : CollisionKernel d) {f g : Vel d → ℂ}
    (he : f =ᵐ[volume] g) :
    boundedPartIntegrand f =ᵐ[J.collisionMeasure] boundedPartIntegrand g := by
  filter_upwards [ae_collisionMeasure_of_ae J he] with x hx
  simp only [boundedPartIntegrand, hx.2.1, hx.2.2.1, hx.2.2.2]

/-- On collisions with relative speed at most `R`, every Gaussian ratio in the integrand is at
most `e^{R²/2}`. -/
theorem enorm_boundedPartIntegrand_le {R : ℝ} (f : Vel d → ℂ) (x : Z)
    (hx : ‖x.1.1 - x.1.2‖ ≤ R) :
    ‖boundedPartIntegrand f x‖ₑ ≤ ENNReal.ofReal (Real.exp (R ^ 2 / 2)) *
      (‖f (postVelStar x.1.1 x.1.2 x.2)‖ₑ + ‖f (postVel x.1.1 x.1.2 x.2)‖ₑ + ‖f x.1.2‖ₑ) := by
  set v := x.1.1
  have hσ : ‖(x.2 : Vel d)‖ = 1 := norm_eq_of_mem_sphere x.2
  have hq : 0 < Real.sqrt (stdMaxwellian d v) := Real.sqrt_pos.2 (stdMaxwellian_pos v)
  have hratio (w : Vel d) (hw : ‖w - v‖ ≤ R) :
      (Real.sqrt (stdMaxwellian d v))⁻¹ * stdMaxwellian d w ≤ Real.exp (R ^ 2 / 2) := by
    rw [inv_mul_le_iff₀ hq, mul_comm]
    exact stdMaxwellian_le_exp_mul_sqrt hw
  have h₁ := hratio _ ((norm_sub_rev _ _).trans_le ((norm_sub_postVel_le _ _ hσ).trans hx))
  have h₂ := hratio _ ((norm_sub_rev _ _).trans_le ((norm_sub_postVelStar_le _ _ hσ).trans hx))
  have h₃ := hratio v (by rw [sub_self, norm_zero]; exact (norm_nonneg _).trans hx)
  set e := Real.exp (R ^ 2 / 2)
  have hbound : ‖boundedPartIntegrand f x‖ ≤ e * (‖f (postVelStar x.1.1 x.1.2 x.2)‖ +
      ‖f (postVel x.1.1 x.1.2 x.2)‖ + ‖f x.1.2‖) := by
    have hn (w : Vel d) : ‖(stdMaxwellian d w : ℂ)‖ = stdMaxwellian d w := by
      rw [Complex.norm_real, Real.norm_of_nonneg (stdMaxwellian_pos w).le]
    have hi : ‖((Real.sqrt (stdMaxwellian d v))⁻¹ : ℂ)‖ = (Real.sqrt (stdMaxwellian d v))⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hq).le]
    unfold boundedPartIntegrand
    rw [norm_mul, hi]
    calc (Real.sqrt (stdMaxwellian d v))⁻¹ * ‖_‖
        ≤ (Real.sqrt (stdMaxwellian d v))⁻¹ *
          (stdMaxwellian d (postVel x.1.1 x.1.2 x.2) * ‖f (postVelStar x.1.1 x.1.2 x.2)‖ +
            stdMaxwellian d (postVelStar x.1.1 x.1.2 x.2) * ‖f (postVel x.1.1 x.1.2 x.2)‖ +
            stdMaxwellian d v * ‖f x.1.2‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hq).le
          refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (le_of_eq ?_) (le_of_eq ?_))) (le_of_eq ?_)) <;>
            rw [norm_mul, hn]
      _ = ((Real.sqrt (stdMaxwellian d v))⁻¹ * stdMaxwellian d (postVel x.1.1 x.1.2 x.2)) *
            ‖f (postVelStar x.1.1 x.1.2 x.2)‖ +
          ((Real.sqrt (stdMaxwellian d v))⁻¹ * stdMaxwellian d (postVelStar x.1.1 x.1.2 x.2)) *
            ‖f (postVel x.1.1 x.1.2 x.2)‖ +
          ((Real.sqrt (stdMaxwellian d v))⁻¹ * stdMaxwellian d v) * ‖f x.1.2‖ := by ring
      _ ≤ e * ‖f (postVelStar x.1.1 x.1.2 x.2)‖ + e * ‖f (postVel x.1.1 x.1.2 x.2)‖ +
          e * ‖f x.1.2‖ := by gcongr
      _ = _ := by ring
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hbound

/-- The extended norm of `conj z * w` equals `‖z‖ₑ * ‖w‖ₑ`. -/
theorem enorm_conj_mul (z w : ℂ) : ‖conj z * w‖ₑ = ‖z‖ₑ * ‖w‖ₑ := by
  rw [enorm_mul, ← ofReal_norm, Complex.norm_conj, ofReal_norm]

/-- A **bounded cutoff kernel**: measurable, vanishing for relative speeds above `R`, with
finite total cross-section. `Φ₁ b₁` is one (`isBoundedCutoff_cutoffKernel`). -/
structure IsBoundedCutoff (J : CollisionKernel d) (R : ℝ) : Prop where
  /-- `J.kin` is measurable. -/
  measurable_kin : Measurable J.kin
  /-- `J.ang` is measurable. -/
  measurable_ang : Measurable J.ang
  /-- For every `r`, if `R` is strictly less than `r`, then `J.kin r` vanishes. -/
  kin_eq_zero : ∀ r, R < r → J.kin r = 0
  /-- `totalCrossSection J` is finite. -/
  totalCrossSection_ne_top : totalCrossSection J ≠ ∞

namespace IsBoundedCutoff

variable {J : CollisionKernel d} {R : ℝ} (hJ : IsBoundedCutoff J R)
include hJ

/-- Almost every collision of the collision measure has relative speed at most `R`. -/
theorem ae_norm_sub_le : ∀ᵐ x ∂J.collisionMeasure, ‖x.1.1 - x.1.2‖ ≤ R := by
  rw [CollisionKernel.collisionMeasure,
    ae_withDensity_iff (measurable_collisionDensity hJ.measurable_kin hJ.measurable_ang)]
  refine ae_of_all _ fun x hx => ?_
  by_contra hlt
  push Not at hlt
  apply hx
  simp [CollisionKernel.B, hJ.kin_eq_zero _ hlt]

/-- `∫ |A-integrand(f)| |φ(v)| dµ_B ≤ 3 e^{R²/2} (∫∫ B) ‖f‖₂ ‖φ‖₂`. -/
theorem lintegral_enorm_boundedPartIntegrand_mul_le {f φ : Vel d → ℂ} (hf : Measurable f)
    (hφ : Measurable φ) :
    ∫⁻ x, ‖boundedPartIntegrand f x‖ₑ * ‖φ x.1.1‖ₑ ∂J.collisionMeasure ≤
      ENNReal.ofReal (3 * Real.exp (R ^ 2 / 2)) * totalCrossSection J *
        eLpNorm f 2 volume * eLpNorm φ 2 volume := by
  have hk := hJ.measurable_kin
  have hb := hJ.measurable_ang
  have hp : Measurable fun x : Z => postVel x.1.1 x.1.2 x.2 := by fun_prop
  have hs : Measurable fun x : Z => postVelStar x.1.1 x.1.2 x.2 := by fun_prop
  have hv : Measurable fun x : Z => x.1.1 := by fun_prop
  have hw : Measurable fun x : Z => x.1.2 := by fun_prop
  have hfst := fun G hG => lintegral_collisionMeasure_comp_fst (J := J) hk hb (G := G) hG
  set e := ENNReal.ofReal (Real.exp (R ^ 2 / 2))
  set P := totalCrossSection J * eLpNorm f 2 volume * eLpNorm φ 2 volume
  let A : Z → ℝ≥0∞ := fun x => ‖f (postVelStar x.1.1 x.1.2 x.2)‖ₑ * ‖φ x.1.1‖ₑ
  let B : Z → ℝ≥0∞ := fun x => ‖f (postVel x.1.1 x.1.2 x.2)‖ₑ * ‖φ x.1.1‖ₑ
  let C : Z → ℝ≥0∞ := fun x => ‖f x.1.2‖ₑ * ‖φ x.1.1‖ₑ
  have hA : Measurable A := (hf.comp hs).enorm.mul (hφ.comp hv).enorm
  have hB : Measurable B := (hf.comp hp).enorm.mul (hφ.comp hv).enorm
  have hIA : ∫⁻ x, A x ∂J.collisionMeasure ≤ P :=
    lintegral_enorm_mul_le (p := fun x : Z => postVelStar x.1.1 x.1.2 x.2)
      (q := fun x : Z => x.1.1)
      (fun G hG => lintegral_collisionMeasure_comp_postVelStar hk hb hG) hfst hs hv hf hφ
  have hIB : ∫⁻ x, B x ∂J.collisionMeasure ≤ P :=
    lintegral_enorm_mul_le (p := fun x : Z => postVel x.1.1 x.1.2 x.2)
      (q := fun x : Z => x.1.1)
      (fun G hG => lintegral_collisionMeasure_comp_postVel hk hb hG) hfst hp hv hf hφ
  have hIC : ∫⁻ x, C x ∂J.collisionMeasure ≤ P :=
    lintegral_enorm_mul_le (p := fun x : Z => x.1.2) (q := fun x : Z => x.1.1)
      (fun G hG => lintegral_collisionMeasure_comp_snd hk hb hG) hfst hw hv hf hφ
  calc ∫⁻ x, ‖boundedPartIntegrand f x‖ₑ * ‖φ x.1.1‖ₑ ∂J.collisionMeasure
      ≤ ∫⁻ x, e * (A x + B x + C x) ∂J.collisionMeasure := by
        refine lintegral_mono_ae (hJ.ae_norm_sub_le.mono fun x hx => ?_)
        calc ‖boundedPartIntegrand f x‖ₑ * ‖φ x.1.1‖ₑ ≤ (e * (‖f (postVelStar x.1.1 x.1.2 x.2)‖ₑ +
              ‖f (postVel x.1.1 x.1.2 x.2)‖ₑ + ‖f x.1.2‖ₑ)) * ‖φ x.1.1‖ₑ :=
            mul_le_mul_left (enorm_boundedPartIntegrand_le f x hx) _
          _ = _ := by simp only [A, B, C]; ring
    _ = e * (∫⁻ x, A x ∂J.collisionMeasure + ∫⁻ x, B x ∂J.collisionMeasure +
          ∫⁻ x, C x ∂J.collisionMeasure) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left (f := fun x => A x + B x) (hA.add hB), lintegral_add_left hA]
    _ ≤ e * (P + P + P) := by gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
        simp only [P]
        ring

/-- `fun x => conj (boundedPartIntegrand (f : Vel d → ℂ) x) * φ x.1.1` is integrable with respect
to `J.collisionMeasure`. -/
theorem integrable_boundedPartPairing (f φ : GaussianVelocitySpace d) :
    Integrable (fun x => conj (boundedPartIntegrand (f : Vel d → ℂ) x) * φ x.1.1)
      J.collisionMeasure := by
  have hf := (Lp.stronglyMeasurable f).measurable
  have hφ := (Lp.stronglyMeasurable φ).measurable
  refine ⟨((Complex.continuous_conj.measurable.comp (measurable_boundedPartIntegrand hf)).mul
    (hφ.comp (by fun_prop))).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (hJ.lintegral_enorm_boundedPartIntegrand_mul_le hf hφ)
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      hJ.totalCrossSection_ne_top.lt_top) (Lp.eLpNorm_lt_top f)) (Lp.eLpNorm_lt_top φ)))
  exact le_of_eq (lintegral_congr fun x => enorm_conj_mul _ _)

end IsBoundedCutoff

/-- The **matrix elements** of `A`:
`⟪A f, φ⟫ = ∫ conj(µ^{-1/2}(v)(µ(v′) f(v⋆′) + µ(v⋆′) f(v′) - µ(v) f(v⋆))) φ(v) dµ_B`. -/
def boundedPartPairing (J : CollisionKernel d) (f φ : GaussianVelocitySpace d) : ℂ :=
  ∫ x, conj (boundedPartIntegrand (f : Vel d → ℂ) x) * φ x.1.1 ∂J.collisionMeasure

/-- `boundedPartPairing` preserves scalar multiplication in the first argument. -/
theorem boundedPartPairing_smul_left (J : CollisionKernel d) (c : ℂ)
    (f φ : GaussianVelocitySpace d) :
    boundedPartPairing J (c • f) φ = (starRingEnd ℂ) c • boundedPartPairing J f φ := by
  unfold boundedPartPairing
  rw [smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [boundedPartIntegrand_congr J (Lp.coeFn_smul c f)] with x hx
  rw [hx, boundedPartIntegrand_smul]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  ring

/-- `boundedPartPairing` preserves scalar multiplication in the second argument. -/
theorem boundedPartPairing_smul_right (J : CollisionKernel d) (c : ℂ)
    (f φ : GaussianVelocitySpace d) :
    boundedPartPairing J f (c • φ) = c • boundedPartPairing J f φ := by
  unfold boundedPartPairing
  rw [smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_collisionMeasure_of_ae J (Lp.coeFn_smul c φ)] with x hx
  rw [hx.1, Pi.smul_apply, smul_eq_mul]
  ring

namespace IsBoundedCutoff

variable {J : CollisionKernel d} {R : ℝ} (hJ : IsBoundedCutoff J R)
include hJ

/-- `boundedPartPairing` preserves addition in the first argument. -/
theorem boundedPartPairing_add_left (f g φ : GaussianVelocitySpace d) :
    boundedPartPairing J (f + g) φ = boundedPartPairing J f φ + boundedPartPairing J g φ := by
  unfold boundedPartPairing
  rw [← integral_add (hJ.integrable_boundedPartPairing f φ)
    (hJ.integrable_boundedPartPairing g φ)]
  refine integral_congr_ae ?_
  filter_upwards [boundedPartIntegrand_congr J (Lp.coeFn_add f g)] with x hx
  rw [hx, boundedPartIntegrand_add]
  simp only [Pi.add_apply, map_add]
  ring

/-- `boundedPartPairing` preserves addition in the second argument. -/
theorem boundedPartPairing_add_right (f φ ψ : GaussianVelocitySpace d) :
    boundedPartPairing J f (φ + ψ) = boundedPartPairing J f φ + boundedPartPairing J f ψ := by
  unfold boundedPartPairing
  rw [← integral_add (hJ.integrable_boundedPartPairing f φ)
    (hJ.integrable_boundedPartPairing f ψ)]
  refine integral_congr_ae ?_
  filter_upwards [ae_collisionMeasure_of_ae J (Lp.coeFn_add φ ψ)] with x hx
  rw [hx.1, Pi.add_apply, mul_add]

/-- The norm of `boundedPartPairing J f φ` is bounded above by `3 * Real.exp (R ^ 2 / 2) *
(totalCrossSection J).toReal * ‖f‖ * ‖φ‖`. -/
theorem norm_boundedPartPairing_le (f φ : GaussianVelocitySpace d) :
    ‖boundedPartPairing J f φ‖ ≤
      3 * Real.exp (R ^ 2 / 2) * (totalCrossSection J).toReal * ‖f‖ * ‖φ‖ := by
  have hf := (Lp.stronglyMeasurable f).measurable
  have hφ := (Lp.stronglyMeasurable φ).measurable
  have hle := (enorm_integral_le_lintegral_enorm _).trans
    ((lintegral_congr fun x => enorm_conj_mul _ _).trans_le
      (hJ.lintegral_enorm_boundedPartIntegrand_mul_le hf hφ))
  have hne : ENNReal.ofReal (3 * Real.exp (R ^ 2 / 2)) * totalCrossSection J *
      eLpNorm (f : Vel d → ℂ) 2 volume * eLpNorm (φ : Vel d → ℂ) 2 volume ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hJ.totalCrossSection_ne_top) (Lp.eLpNorm_ne_top f)) (Lp.eLpNorm_ne_top φ)
  have h := ENNReal.toReal_mono hne hle
  rw [toReal_enorm] at h
  refine h.trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), Lp.norm_def, Lp.norm_def]

/-- The matrix elements as a bounded sesquilinear form on `L²(dv)`. -/
def boundedPartSesq : GaussianVelocitySpace d →L⋆[ℂ] GaussianVelocitySpace d →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (boundedPartPairing J)
      hJ.boundedPartPairing_add_left (boundedPartPairing_smul_left J)
      hJ.boundedPartPairing_add_right (boundedPartPairing_smul_right J))
    (3 * Real.exp (R ^ 2 / 2) * (totalCrossSection J).toReal) fun f φ => by
      simpa using hJ.norm_boundedPartPairing_le f φ

end IsBoundedCutoff

open Classical in
/-- **The bounded part** `f ↦ µ^{-1/2}(Q_J(f, µ) + Q⁺_J(µ, f))` of the linearized operator for a
bounded cutoff kernel `J`, from `L²(dv)` (the perturbation `f`) into the Gaussian space in the
conjugated variable. It is the operator with the matrix elements `boundedPartPairing J`
(`inner_boundedPartOp`); for kernels that are not bounded cutoffs it is `0`. -/
def boundedPartOp (J : CollisionKernel d) :
    GaussianVelocitySpace d →L[ℂ] GaussianVelocitySpace d :=
  if h : ∃ R, IsBoundedCutoff J R then
    InnerProductSpace.continuousLinearMapOfBilin h.choose_spec.boundedPartSesq
  else 0

/-- If `IsBoundedCutoff J R`, then `⟪boundedPartOp J f, φ⟫_ℂ` equals `boundedPartPairing J f φ`.
-/
theorem inner_boundedPartOp {J : CollisionKernel d} {R : ℝ} (hJ : IsBoundedCutoff J R)
    (f φ : GaussianVelocitySpace d) :
    ⟪boundedPartOp J f, φ⟫_ℂ = boundedPartPairing J f φ := by
  have h : ∃ R, IsBoundedCutoff J R := ⟨R, hJ⟩
  rw [boundedPartOp, dif_pos h, InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

/-- `‖A‖ ≤ 3 e^{R²/2} ∫∫ B` for a bounded cutoff kernel of radius `R`. -/
theorem norm_boundedPartOp_le {J : CollisionKernel d} {R : ℝ} (hJ : IsBoundedCutoff J R) :
    ‖boundedPartOp J‖ ≤ 3 * Real.exp (R ^ 2 / 2) * (totalCrossSection J).toReal := by
  set C := 3 * Real.exp (R ^ 2 / 2) * (totalCrossSection J).toReal
  have hC : 0 ≤ C := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f => ?_
  set y := boundedPartOp J f
  have h := hJ.norm_boundedPartPairing_le f y
  rw [← inner_boundedPartOp hJ] at h
  have h' : ‖y‖ * ‖y‖ ≤ C * ‖f‖ * ‖y‖ := by
    rw [← sq, norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact (RCLike.re_le_norm _).trans h
  rcases (norm_nonneg y).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_right h' hpos

/-! ### `A_{δ,ε}`: Proposition 4.8 -/

/-- **AMSY's `A_{δ,ε}`** (§4.2): `f ↦ µ^{-1/2}(Q_{Φ₁,b₁}(f, µ) + Q⁺_{Φ₁,b₁}(µ, f))` on `L²(dv)`,
with values in the Gaussian space in the conjugated variable. -/
def boundedPart (K : CollisionKernel d) (χ : SpeedCutoff) (ε : ℝ) :
    GaussianVelocitySpace d →L[ℂ] GaussianVelocitySpace d :=
  boundedPartOp (cutoffKernel K χ ε)

section CutoffKernel

variable {K : CollisionKernel d} {χ : SpeedCutoff} {ε s γ R : ℝ} {C : ℝ≥0}

/-- The total cross-section of `Φ₁ b₁`: `∫∫ Φ₁ b₁ ≤ |B_R| R^γ |S^{d-2}| C ε^{-2s}`. -/
theorem totalCrossSection_cutoffKernel_le (h : NonCutoff.HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hγ : 0 ≤ γ) (hk : ∀ r > 0, K.kin r = r ^ γ) (hε : 0 < ε)
    (hR : ∀ r, R < r → χ r = 0) :
    totalCrossSection (cutoffKernel K χ ε) ≤ volume (closedBall (0 : Vel d) R) *
      (ENNReal.ofReal (R ^ γ) *
        (C * ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1) * ε ^ (-2 * s)))) := by
  haveI : Nontrivial (Vel d) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, by simp⟩⟩
  set M := ENNReal.ofReal (R ^ γ) *
    (C * ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1) * ε ^ (-2 * s)))
  have hpt : ∀ᵐ u : Vel d, ∫⁻ σ, ENNReal.ofReal ((cutoffKernel K χ ε).B u σ) ∂sphereMeasure d ≤
      (closedBall (0 : Vel d) R).indicator (fun _ => M) u := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : Vel d))] with u hu
    have hu0 : u ≠ 0 := hu
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have he : ‖‖u‖⁻¹ • u‖ = 1 := norm_smul_inv_norm hu0
    have hsph : ∫⁻ σ, ENNReal.ofReal ((cutoffKernel K χ ε).B u σ) ∂sphereMeasure d =
        ENNReal.ofReal (K.kin ‖u‖ * χ ‖u‖) * ∫⁻ σ, ENNReal.ofReal
          ((K.angularTruncation ε).ang ⟪‖u‖⁻¹ • u, (σ : Vel d)⟫) ∂sphereMeasure d := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun σ => ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (K.kin_nonneg _) (χ.nonneg _))]
      simp only [CollisionKernel.B, cutoffKernel, inner_div_norm_eq_inner_inv_smul u]
    have hang := h.lintegral_sphere_angularTruncation_le hd he hε
    by_cases huR : ‖u‖ ≤ R
    · rw [indicator_of_mem (mem_closedBall_zero_iff.2 huR), hsph]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hang
      rw [hk _ hn]
      calc ‖u‖ ^ γ * χ ‖u‖ ≤ ‖u‖ ^ γ * 1 :=
            mul_le_mul_of_nonneg_left (χ.le_one _) (Real.rpow_nonneg hn.le _)
        _ ≤ R ^ γ := by rw [mul_one]; exact Real.rpow_le_rpow hn.le huR hγ
    · push Not at huR
      rw [hsph, hR _ huR, mul_zero, ENNReal.ofReal_zero, zero_mul]
      exact bot_le
  calc totalCrossSection (cutoffKernel K χ ε)
      ≤ ∫⁻ u, (closedBall (0 : Vel d) R).indicator (fun _ => M) u := lintegral_mono_ae hpt
    _ = _ := by
      rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const, mul_comm]

/-- `Φ₁ b₁` is a bounded cutoff kernel. -/
theorem isBoundedCutoff_cutoffKernel (hkm : Measurable K.kin)
    (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hγ : 0 ≤ γ)
    (hk : ∀ r > 0, K.kin r = r ^ γ) (hε : 0 < ε) (hR : ∀ r, R < r → χ r = 0) :
    IsBoundedCutoff (cutoffKernel K χ ε) R where
  measurable_kin := measurable_cutoffKernel_kin χ ε hkm
  measurable_ang := K.measurable_angularTruncation_ang h.measurable_ang ε
  kin_eq_zero r hr := by simp [cutoffKernel, hR r hr]
  totalCrossSection_ne_top := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top measure_closedBall_lt_top.ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)))
    (totalCrossSection_cutoffKernel_le h hd hγ hk hε hR)

/-- The matrix elements of `A_{δ,ε}`. -/
theorem inner_boundedPart (hkm : Measurable K.kin) (h : NonCutoff.HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hγ : 0 ≤ γ) (hk : ∀ r > 0, K.kin r = r ^ γ) (hε : 0 < ε)
    (hR : ∀ r, R < r → χ r = 0) (f φ : GaussianVelocitySpace d) :
    ⟪boundedPart K χ ε f, φ⟫_ℂ = boundedPartPairing (cutoffKernel K χ ε) f φ :=
  inner_boundedPartOp (isBoundedCutoff_cutoffKernel hkm h hd hγ hk hε hR) f φ

/-- **AMSY Proposition 4.8** on `L²(dv)`: for a speed cutoff vanishing beyond `R`,
`f ↦ µ^{-1/2} A_{δ,ε} f` is bounded on `L²(dv)` with
`‖A_{δ,ε}‖ ≤ 3 e^{R²/2} |B_R| R^γ |S^{d-2}| C ε^{-2s}`, `C` the angular tail constant. AMSY's
bound is `3 δ^{-γ} e^{3δ^{-2}/4} ‖b₁‖_{L¹} max(‖µ^{1/4}‖_{L¹}, ‖µ^{1/4}‖_{L²})` for `R = δ⁻¹`,
from `L²(⟨v⟩^k)`, `k > 3/2`; no moment is needed here. -/
theorem norm_boundedPart_le (hkm : Measurable K.kin) (h : NonCutoff.HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hγ : 0 ≤ γ) (hk : ∀ r > 0, K.kin r = r ^ γ) (hε : 0 < ε) (hR0 : 0 ≤ R)
    (hR : ∀ r, R < r → χ r = 0) :
    ‖boundedPart K χ ε‖ ≤ 3 * Real.exp (R ^ 2 / 2) * ((volume (closedBall (0 : Vel d) R)).toReal *
      (R ^ γ * (C * (UnitSphereArea.unitSphereArea (d - 1) * ε ^ (-2 * s))))) := by
  refine (norm_boundedPartOp_le (isBoundedCutoff_cutoffKernel hkm h hd hγ hk hε hR)).trans ?_
  gcongr
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top measure_closedBall_lt_top.ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)))
    (totalCrossSection_cutoffKernel_le h hd hγ hk hε hR)).trans (le_of_eq ?_)
  have hS := UnitSphereArea.unitSphereArea_nonneg (d - 1)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (by positivity), ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal]

end CutoffKernel

end KineticTheory.Boltzmann.AMSY
