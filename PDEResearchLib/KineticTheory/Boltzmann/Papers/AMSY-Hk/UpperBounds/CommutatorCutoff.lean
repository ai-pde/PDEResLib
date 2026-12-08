import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorCauchy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorRemainder

import PDEResearchLib.Toolkit.MeasureTheory.Lp.WeightedLpIntersection

/-! # Identifying the cutoff commutator with the tested non-cutoff pairing -/

open MeasureTheory Filter Metric PDEResLib
open scoped ENNReal
open scoped NNReal SchwartzMap Topology RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- `(weightedSchwartzCLM k g : V → ℝ)` is given pointwise by `fun v => bracket v ^ k * g v`. -/
private theorem weightedSchwartz_coe (k : ℝ) (g : S) :
    (weightedSchwartzCLM k g : V → ℝ) = fun v => bracket v ^ k * g v :=
  funext (weightedSchwartzCLM_apply k g)

/-- `fun v => bracket v ^ p * |f v|` is integrable. -/
private theorem integrable_abs_weightedSchwartz (p : ℝ) (f : S) :
    Integrable (fun v => bracket v ^ p * |f v|) := by
  have h : Integrable (fun v => |weightedSchwartzCLM p f v|) :=
    (weightedSchwartzCLM p f).integrable.abs
  simpa only [weightedSchwartzCLM_apply, abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _)]
    using h

/-- `fun v => bracket v ^ p * f v ^ 2` is integrable. -/
private theorem integrable_sq_weightedSchwartz (p : ℝ) (f : S) :
    Integrable (fun v => bracket v ^ p * f v ^ 2) := by
  let q := SchwartzMap.smulLeftCLM ℝ f f
  have hq (v : V) : q v = f v ^ 2 := by
    exact (SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth f v).trans (pow_two _).symm
  exact (weightedSchwartzCLM p q).integrable.congr (ae_of_all _ fun v => by
    rw [weightedSchwartzCLM_apply, hq])

/-- An absolutely integrable cutoff integrand gives the corresponding
Bochner integral over the collision measure. -/
theorem cutoff_weakCollision_eq_integral_of_integrable {J : CollisionKernel 3}
    (hk : Measurable J.kin) (hJ : Measurable J.ang) {f g h : V → ℝ} :
    let R (x : Z) := f x.1.2 * g x.1.1 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1)
    Integrable R J.collisionMeasure →
      Cutoff.weakCollision J f g h = ∫ x, R x ∂J.collisionMeasure := by
  intro R hR
  have hden := (integrable_collisionMeasure_iff J hk hJ).mp hR
  rw [integral_collisionMeasure J hk hJ, integral_prod _ hden, integral_prod _
    hden.integral_prod_left]
  unfold Cutoff.weakCollision
  refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun w => ?_))
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [smul_eq_mul, R]
  ring

/-- The cutoff pairing is a Bochner collision integral on real Schwartz inputs. -/
theorem integral_cutoff_pairing_schwartz {K : CollisionKernel 3} {s γ ε : ℝ}
    {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ)
    (hε : 0 < ε) (f g h : S) :
    let J := K.angularTruncation ε
    let R (x : Z) := f x.1.2 * g x.1.1 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1)
    Integrable R J.collisionMeasure ∧
      Cutoff.weakCollision J f g h = ∫ x, R x ∂J.collisionMeasure := by
  intro J R
  have hf := f.continuous.measurable
  have hg := g.continuous.measurable
  have hh := h.continuous.measurable
  let p (x : Z) := postVel x.1.1 x.1.2 x.2
  have hp : Measurable p := by unfold p; fun_prop
  have hF := continuous_abs.measurable.comp hf
  have hFi := integrable_abs_weightedSchwartz γ f
  have hFi' : Integrable (fun v => bracket v ^ γ * |(|f v|)|) := by
    simpa only [abs_abs] using hFi
  have hN := integrable_incoming_sq_angularTruncation hK (by norm_num) hk hkin hγ hε hF hg
    hFi' (integrable_sq_weightedSchwartz γ g)
  have hW := integrable_incoming_sq_angularTruncation hK (by norm_num) hk hkin hγ hε hF hh
    hFi' (integrable_sq_weightedSchwartz γ h)
  have hY := integrable_outgoing_sq_angularTruncation hK hfwd hk hkin hγ hε hF hh
    hFi' (integrable_sq_weightedSchwartz γ h)
  let a (x : Z) := f x.1.2 * g x.1.1 * h (p x)
  let b (x : Z) := f x.1.2 * g x.1.1 * h x.1.1
  have hmeas (u : Z → ℝ) (hu : Measurable u) :
      Measurable (fun x : Z => f x.1.2 * g x.1.1 * u x) :=
    ((hf.comp (by fun_prop)).mul (hg.comp (by fun_prop))).mul hu
  have hpt (x : Z) (u : ℝ) :
      ‖f x.1.2 * g x.1.1 * u‖ ≤ |f x.1.2| * g x.1.1 ^ 2 + |f x.1.2| * u ^ 2 := by
    simp only [norm_mul, Real.norm_eq_abs]
    rw [mul_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    nlinarith [sq_nonneg (|g x.1.1| - |u|), sq_abs (g x.1.1), sq_abs u]
  have ha : Integrable a J.collisionMeasure :=
    (hN.add hY).mono' (hmeas (h ∘ p) (hh.comp hp)).aestronglyMeasurable (ae_of_all _ fun x =>
      hpt x (h (p x)))
  have hb : Integrable b J.collisionMeasure :=
    (hN.add hW).mono' (hmeas (fun x => h x.1.1) (hh.comp (by fun_prop))).aestronglyMeasurable
      (ae_of_all _ fun x => hpt x (h x.1.1))
  have hR : Integrable R J.collisionMeasure := (ha.sub hb).congr (ae_of_all _ fun x => by
    unfold a b R p
    rw [Pi.sub_apply, mul_sub])
  exact ⟨hR, cutoff_weakCollision_eq_integral_of_integrable (J := J) hk
    (K.measurable_angularTruncation_ang hK.measurable_ang ε) hR⟩

/-- The tested cutoff commutator equals the integral of the polynomial weight
difference under the cutoff collision measure. -/
theorem cutoff_weight_commutator_eq_integral {K : CollisionKernel 3} {s γ ε k : ℝ}
    {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ)
    (hε : 0 < ε) (f g h : S) :
    let J := K.angularTruncation ε
    Cutoff.weakCollision J f g (fun v => bracket v ^ k * h v) -
        Cutoff.weakCollision J f (fun v => bracket v ^ k * g v) h =
      ∫ x : Z, f x.1.2 * g x.1.1 * h (postVel x.1.1 x.1.2 x.2) *
        (bracket (postVel x.1.1 x.1.2 x.2) ^ k - bracket x.1.1 ^ k) ∂J.collisionMeasure := by
  intro J
  have ⟨hA, hEqA⟩ := integral_cutoff_pairing_schwartz hK hfwd hk hkin hγ hε f g
    (weightedSchwartzCLM k h)
  have ⟨hB, hEqB⟩ := integral_cutoff_pairing_schwartz hK hfwd hk hkin hγ hε f
    (weightedSchwartzCLM k g) h
  dsimp only at hA hEqA hB hEqB
  rw [weightedSchwartz_coe] at hEqA hEqB
  simp_rw [weightedSchwartzCLM_apply] at hA hEqA hB hEqB
  dsimp only [J]
  rw [hEqA, hEqB, ← integral_sub hA hB]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  ring

/-- Pass from the cutoff polynomial-weight commutator to the tested
non-cutoff pairing. Each term uses the Schwartz truncation theorem on its
own test, so no absolute integrability of the unsplit non-cutoff angular
commutator is required. -/
theorem tendsto_cutoff_weight_commutator {K : CollisionKernel 3} {s γ k : ℝ}
    {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (f g h : S) :
    Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε) f g
        (fun v => bracket v ^ k * h v) - Cutoff.weakCollision (K.angularTruncation ε) f
          (fun v => bracket v ^ k * g v) h) (𝓝[>] 0)
      (𝓝 (weakCollision K f g (fun v => bracket v ^ k * h v) -
        weakCollision K f (fun v => bracket v ^ k * g v) h)) := by
  have h₁ := tendsto_cutoff_pairing_schwartz hK hs₀ hs hγ hk hkin f g (weightedSchwartzCLM k h)
  have h₂ := tendsto_cutoff_pairing_schwartz hK hs₀ hs hγ hk hkin f (weightedSchwartzCLM k g) h
  simpa only [weightedSchwartz_coe] using h₁.sub h₂

/-- Measurable rearrangement of collision variables with the partner velocity first. -/
private def partnerFirst : Z ≃ᵐ V × (V × sphere (0 : V) 1) :=
  (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _)).trans
    MeasurableEquiv.prodAssoc

/-- `partnerFirst` pushes `((volume : Measure V).prod volume).prod (sphereMeasure 3)` forward to
`volume.prod (volume.prod (sphereMeasure 3))`. -/
private theorem measurePreserving_partnerFirst :
    MeasurePreserving partnerFirst
      (((volume : Measure V).prod volume).prod (sphereMeasure 3))
      (volume.prod (volume.prod (sphereMeasure 3))) := by
  let μ : Measure V := volume
  let ν := sphereMeasure 3
  have hs : MeasurePreserving (Prod.map Prod.swap id) ((μ.prod μ).prod ν) ((μ.prod μ).prod ν) := by
    refine ⟨measurable_swap.prodMap measurable_id, ?_⟩
    rw [← Measure.map_prod_map _ _ measurable_swap measurable_id,
      Measure.prod_swap, Measure.map_id]
  exact (measurePreserving_prodAssoc μ μ ν).comp hs

/-- The collision integral can be evaluated by integrating in the partner velocity first in the
outer integral. -/
theorem integral_collisionMeasure_eq_partner_first {J : CollisionKernel 3}
    (hk : Measurable J.kin) (hb : Measurable J.ang) {F : Z → ℝ}
    (hF : Integrable F J.collisionMeasure) :
    let D (x : Z) := J.B (x.1.1 - x.1.2) x.2 * F x
    (∫ x, F x ∂J.collisionMeasure) =
      ∫ w : V, ∫ q : V × sphere (0 : V) 1, D ((q.1, w), q.2) ∂volume.prod (sphereMeasure 3) := by
  intro D
  have hd := (integrable_collisionMeasure_iff J hk hb).mp hF
  have hT := measurePreserving_partnerFirst.symm partnerFirst
  have hDs := (hT.integrable_comp_emb partnerFirst.symm.measurableEmbedding).2 hd
  rw [integral_collisionMeasure J hk hb]
  change (∫ x, D x ∂(((volume : Measure V).prod volume).prod (sphereMeasure 3))) = _
  rw [← hT.integral_comp' D]
  change (∫ x, (D ∘ partnerFirst.symm) x ∂volume.prod (volume.prod (sphereMeasure 3))) = _
  exact integral_prod _ hDs

/-- Integrability in the cutoff collision measure permits integration at fixed partner. -/
theorem integrable_collisionMeasure_partner_first_ae {J : CollisionKernel 3}
    (hk : Measurable J.kin) (hb : Measurable J.ang) {F : Z → ℝ}
    (hF : Integrable F J.collisionMeasure) :
    ∀ᵐ w : V, Integrable
      (fun q : V × sphere (0 : V) 1 => J.B (q.1 - w) q.2 * F ((q.1, w), q.2))
      (volume.prod (sphereMeasure 3)) := by
  have hT := measurePreserving_partnerFirst.symm partnerFirst
  have hd := (integrable_collisionMeasure_iff J hk hb).mp hF
  have hDs := (hT.integrable_comp_emb partnerFirst.symm.measurableEmbedding).2 hd
  exact hDs.prod_right_ae

/-- The odd term can be canceled inside the full collision pairing by
applying (3.10) to almost every partner velocity. -/
theorem integral_collision_displacement_eq_integral_difference {J : CollisionKernel 3}
    (hk : Measurable J.kin) (hb : Measurable J.ang) (A : ℝ → ℝ → ℝ) (F G H : V → ℝ) :
    let p (x : Z) := postVel x.1.1 x.1.2 x.2
    let d (x : Z) := A ‖x.1.1 - x.1.2‖
      (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖) *
      ⟪x.1.2, p x - x.1.1⟫ * H (p x) * F x.1.2
    Integrable (fun x => d x * G x.1.1) J.collisionMeasure →
    Integrable (fun x => d x * G (p x)) J.collisionMeasure →
    (∫ x, d x * G x.1.1 ∂J.collisionMeasure) =
      ∫ x, d x * (G x.1.1 - G (p x)) ∂J.collisionMeasure := by
  intro p d hIn hOut
  simp_rw [mul_sub]
  rw [integral_sub hIn hOut]
  suffices h : (∫ x, d x * G (p x) ∂J.collisionMeasure) = 0 by rw [h, sub_zero]
  rw [integral_collisionMeasure_eq_partner_first hk hb hOut]
  apply integral_eq_zero_of_ae
  filter_upwards [integrable_collisionMeasure_partner_first_ae hk hb hOut] with w hw
  let a (r t : ℝ) := J.kin r * J.ang t * A r t * F w
  let h (v : V) := H v * G v
  have he (q : V × sphere (0 : V) 1) :
      J.B (q.1 - w) q.2 * (d ((q.1, w), q.2) * G (p ((q.1, w), q.2))) =
      a ‖q.1 - w‖ (⟪q.1 - w, (q.2 : V)⟫ / ‖q.1 - w‖) *
        ⟪w, postVel q.1 w q.2 - q.1⟫ * h (postVel q.1 w q.2) := by
    unfold CollisionKernel.B a h d p
    dsimp only
    ring
  simp_rw [he]
  exact integral_outgoing_displacement_eq_zero w a h (hw.congr (ae_of_all _ he))

/-- Both placements of the incoming factor are integrable at a positive angular cutoff. -/
theorem integrable_cutoff_weighted_displacement {K : CollisionKernel 3}
    {s γ ε : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ)
    (hε : 0 < ε) {a : ℝ → ℝ} (ha : Measurable a) (ha₁ : ∀ t, |a t| ≤ 1) (f g h : S) :
    let p (x : Z) := postVel x.1.1 x.1.2 x.2
    let t (x : Z) := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
    let W (x : Z) := a (t x) * ⟪x.1.2, p x - x.1.1⟫ * h (p x) * f x.1.2
    Integrable (fun x => W x * g x.1.1) (K.angularTruncation ε).collisionMeasure ∧
      Integrable (fun x => W x * g (p x)) (K.angularTruncation ε).collisionMeasure := by
  intro p t W
  let L : CollisionKernel 3 :=
    ⟨fun r => |r| ^ (γ + 1), K.ang, fun r => Real.rpow_nonneg (abs_nonneg r) _, K.ang_nonneg⟩
  let J := K.angularTruncation ε
  let M := L.angularTruncation ε
  let F := weightedSchwartzCLM 1 f
  have hF : Measurable (fun v => |F v|) :=
    continuous_abs.measurable.comp F.continuous.measurable
  have hFi : Integrable (fun v => bracket v ^ (γ + 1) * |(|F v|)|) := by
    simpa only [abs_abs] using integrable_abs_weightedSchwartz (γ + 1) F
  have hL : HasAngularTailBound L s C := ⟨hK.measurable_ang, hK.lintegral_Ioc_le⟩
  have hLm : Measurable L.kin := continuous_abs.measurable.pow_const _
  have hLkin (r : ℝ) (hr : 0 ≤ r) : L.kin r = r ^ (γ + 1) := by
    change |r| ^ (γ + 1) = _
    rw [abs_of_nonneg hr]
  have hβ := K.measurable_angularTruncation_ang hK.measurable_ang ε
  have hβ' := L.measurable_angularTruncation_ang hL.measurable_ang ε
  have hρ (x : Z) : M.B (x.1.1 - x.1.2) x.2 =
      J.B (x.1.1 - x.1.2) x.2 * ‖x.1.1 - x.1.2‖ := by
    change L.kin ‖x.1.1 - x.1.2‖ * M.ang (t x) =
      K.kin ‖x.1.1 - x.1.2‖ * J.ang (t x) * ‖x.1.1 - x.1.2‖
    rw [hLkin _ (norm_nonneg _), hkin _ (norm_nonneg _),
      Real.rpow_add_of_nonneg (norm_nonneg _) hγ (by norm_num), Real.rpow_one]
    change _ * J.ang (t x) = _
    ring
  have hp : Measurable p := by unfold p; fun_prop
  have ht : Measurable t := by unfold t; fun_prop
  have hinner : Measurable (fun x : Z => ⟪x.1.2, p x - x.1.1⟫) := by fun_prop
  have hW : Measurable W := (((ha.comp ht).mul hinner).mul
    (h.continuous.measurable.comp hp)).mul (f.continuous.measurable.comp (by fun_prop))
  have hY := integrable_outgoing_sq_angularTruncation hL hfwd hLm hLkin
    (show 0 ≤ γ + 1 by linarith) hε hF h.continuous.measurable hFi
      (integrable_sq_weightedSchwartz (γ + 1) h)
  have hN := integrable_incoming_sq_angularTruncation hL (by norm_num) hLm hLkin
    (show 0 ≤ γ + 1 by linarith) hε hF g.continuous.measurable hFi
      (integrable_sq_weightedSchwartz (γ + 1) g)
  have hO := integrable_outgoing_sq_angularTruncation hL hfwd hLm hLkin
    (show 0 ≤ γ + 1 by linarith) hε hF g.continuous.measurable hFi
      (integrable_sq_weightedSchwartz (γ + 1) g)
  suffices hi : ∀ (u : Z → ℝ), Measurable u →
      Integrable (fun x => |F x.1.2| * u x ^ 2) M.collisionMeasure →
      Integrable (fun x => W x * u x) J.collisionMeasure from
    ⟨hi _ (g.continuous.measurable.comp (by fun_prop)) hN,
      hi _ (g.continuous.measurable.comp hp) hO⟩
  intro u hu hU
  have hdom := (integrable_collisionMeasure_iff M hLm hβ').mp (hY.add hU)
  apply (integrable_collisionMeasure_iff J hk hβ).mpr
  refine hdom.mono' (((J.measurable_B_comp hk hβ (by fun_prop) (by fun_prop)).mul
    (hW.mul hu)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (J.B_nonneg _ _), Pi.add_apply]
  rw [hρ]
  have hdist : ‖p x - x.1.1‖ ≤ ‖x.1.1 - x.1.2‖ := by
    rw [norm_postVel_sub_eq_mul_sin_half _ _ _ (norm_eq_of_mem_sphere x.2)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.sin_le_one _)
  have hd := (abs_real_inner_le_norm x.1.2 (p x - x.1.1)).trans
    (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
  have hb := norm_le_bracket x.1.2
  have hv : |h (p x)| * |u x| ≤ h (p x) ^ 2 + u x ^ 2 := by
    nlinarith [sq_nonneg (|h (p x)| - |u x|), sq_abs (h (p x)), sq_abs (u x)]
  have hF' : |F x.1.2| = bracket x.1.2 * |f x.1.2| := by
    rw [weightedSchwartzCLM_apply, Real.rpow_one, abs_mul, abs_of_nonneg (bracket_pos _).le]
  have hW' : |W x| ≤ bracket x.1.2 * ‖x.1.1 - x.1.2‖ * |h (p x)| * |f x.1.2| := by
    simp only [W, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) (ha₁ (t x))).trans
        (hd.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))) (abs_nonneg _)) (abs_nonneg _)
  rw [← mul_add, hF', mul_assoc (J.B _ _) ‖x.1.1 - x.1.2‖]
  apply mul_le_mul_of_nonneg_left _ (J.B_nonneg _ _)
  refine (mul_le_mul_of_nonneg_right hW' (abs_nonneg _)).trans ?_
  calc
    _ = ‖x.1.1 - x.1.2‖ * (bracket x.1.2 * |f x.1.2|) * (|h (p x)| * |u x|) := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hv (mul_nonneg (bracket_pos _).le (abs_nonneg _)))
        (norm_nonneg _)

/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ

/-- The signed odd term of (3.13) has a uniform bound at every
positive angular cutoff, with the corrected first-input weight. -/
theorem exists_enorm_integral_odd_commutator_cutoff_le {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 1 / 2 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) :
    let t := (3 * s - 1) / 2
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ {a : ℝ → ℝ}, Measurable a →
      (∀ y, |a y| ≤ 1) → ∀ f g h : S,
      let G (v : V) := bracket v ^ (-2 : ℝ) * g v
      ‖∫ x : Z,
          let p := postVel x.1.1 x.1.2 x.2
          a (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖) *
            ⟪x.1.2, p - x.1.1⟫ * h p * f x.1.2 * G x.1.1
          ∂(K.angularTruncation ε).collisionMeasure‖ₑ ≤
        A * (eLpNorm (fun v => bracket v ^ (3 + γ + 2 * s) * f v) 1 volume +
          eLpNorm (fun v => bracket v * f v) 2 volume) *
          ‖(WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) :
            H t (γ / 2 + t - 1) 2)‖ₑ *
          eLpNorm (fun v => bracket v ^ (γ / 2) * h v) 2 volume := by
  intro t
  obtain ⟨A, hA, hbound⟩ := exists_lintegral_odd_commutator_le hK hfwd hk hkin hs₀ hs hγ
  refine ⟨A, hA, ?_⟩
  intro ε hε a ha ha₁ f g h G
  have hI := integrable_cutoff_weighted_displacement hK hfwd hk hkin hγ hε ha ha₁ f
    (weightedSchwartzCLM (-2) g) h
  simp only [weightedSchwartzCLM_apply] at hI
  have he := integral_collision_displacement_eq_integral_difference
    (J := K.angularTruncation ε) hk (K.measurable_angularTruncation_ang hK.measurable_ang ε)
    (fun _ y => a y) f G h hI.1 hI.2
  dsimp only at he ⊢
  rw [he]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hb := hbound (f.postcompCLM Complex.ofRealCLM) (g.postcompCLM Complex.ofRealCLM)
    (fun v => by simp) h.continuous.measurable
  simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] at hb
  refine le_trans ?_ (le_trans (lintegral_mono' (collisionMeasure_angularTruncation_le K ε)
    (le_refl _)) hb)
  refine lintegral_mono fun x => ?_
  rw [← ofReal_norm]
  simp only [norm_mul, Real.norm_eq_abs]
  apply ENNReal.ofReal_le_ofReal
  rw [abs_sub_comm (G x.1.1)]
  calc
    _ ≤ 1 * |⟪x.1.2, postVel x.1.1 x.1.2 x.2 - x.1.1⟫| *
        |h (postVel x.1.1 x.1.2 x.2)| * |f x.1.2| *
        |G (postVel x.1.1 x.1.2 x.2) - G x.1.1| := by
      gcongr
      exact ha₁ _
    _ = _ := by
      let p := postVel x.1.1 x.1.2 x.2
      change 1 * |⟪x.1.2, p - x.1.1⟫| * |h p| * |f x.1.2| * |G p - G x.1.1| =
        |⟪x.1.2, p - x.1.1⟫| * |f x.1.2| * |G p - G x.1.1| * |h p|
      rw [one_mul]
      ac_rfl

/-- Write an absolute collision integral as iterated velocity and sphere integrals. -/
theorem lintegral_enorm_collisionMeasure_eq {K : CollisionKernel 3}
    (hk : Measurable K.kin) (hb : Measurable K.ang) {γ : ℝ}
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) {F : Z → ℝ} (hF : Measurable F) :
    (∫⁻ x, ‖F x‖ₑ ∂K.collisionMeasure) =
      ∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : sphere (0 : V) 1,
        let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
        ENNReal.ofReal (‖v - w‖ ^ γ * K.ang t * |F ((v, w), σ)|) ∂sphereMeasure 3 := by
  let ν := sphereMeasure 3
  let μ : Measure Z := ((volume : Measure V).prod volume).prod ν
  let B (x : Z) := K.B (x.1.1 - x.1.2) x.2
  have hB : Measurable B := K.measurable_B_comp hk hb (by fun_prop) (by fun_prop)
  let U (x : Z) := ENNReal.ofReal (B x * |F x|)
  have hU : Measurable U := (hB.mul (continuous_abs.measurable.comp hF)).ennreal_ofReal
  calc
    _ = ∫⁻ x, U x ∂μ := by
      change (∫⁻ x, ‖F x‖ₑ ∂μ.withDensity (fun x => ENNReal.ofReal (B x))) = _
      rw [lintegral_withDensity_eq_lintegral_mul μ hB.ennreal_ofReal hF.enorm]
      refine lintegral_congr fun x => ?_
      change ENNReal.ofReal (B x) * ‖F x‖ₑ = U x
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul (K.B_nonneg _ _)]
    _ = _ := by
      rw [lintegral_prod _ hU.aemeasurable,
        lintegral_prod _ (hU.lintegral_prod_right' (ν := ν)).aemeasurable]
      refine lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => ?_
      simp only [U, B, CollisionKernel.B, hkin _ (norm_nonneg _)]

/-- The $L^{q}$ seminorm of `fun v => bracket v ^ p * f v` for `volume` is finite. -/
theorem weightedSchwartz_eLpNorm_ne_top (p : ℝ) (q : ℝ≥0∞) (f : S) :
    eLpNorm (fun v => bracket v ^ p * f v) q volume ≠ ⊤ := by
  simpa only [weightedSchwartz_coe] using (weightedSchwartzCLM p f).memLp q volume |>.eLpNorm_ne_top

/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume`. -/
local notation "N[" p "," q "," f "]" => eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume

/-- Increasing the velocity weight increases the weighted Lebesgue norm. -/
theorem weightedNorm_mono {p q : ℝ} (hpq : p ≤ q) (r : ℝ≥0∞) (f : V → ℝ) :
    N[p,r,f] ≤ N[q,r,f] := by
  apply eLpNorm_mono
  intro v
  simp only [norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (bracket_rpow_mono hpq) (norm_nonneg _)

/-- The Sobolev contribution of the strongly singular part of Proposition 3.1.
The mild case is covered by the (L^1_{4+γ}) term in (3.1). -/
def weightCommutatorSobolevError (s γ k : ℝ) (f g h : S) : ℝ≥0∞ :=
  if s < 1 / 2 then 0 else
    let t := (3 * s - 1) / 2
    (N[3 + γ + 2 * s,1,f] + N[1,2,f]) *
      ‖(WeightedBesselPotentialSpace.ofSchwartz
        ((weightedSchwartzCLM k g).postcompCLM Complex.ofRealCLM) : H t (γ / 2 + t - 1) 2)‖ₑ *
      N[γ / 2,2,h]

/-- Assume `F` is measurable, `A ≠ ⊤`, and `(∫⁻ x, ‖F x‖ₑ ∂μ) ≤ A`. Then `F` is integrable with
respect to `μ` and the extended norm of `∫ x, F x ∂μ` is bounded above by `A`. -/
private theorem enorm_integral_le_of_lintegral_bound {μ : Measure Z} {F : Z → ℝ}
    (hF : Measurable F) {A : ℝ≥0∞} (hA : A ≠ ⊤) (h : (∫⁻ x, ‖F x‖ₑ ∂μ) ≤ A) :
    Integrable F μ ∧ ‖∫ x, F x ∂μ‖ₑ ≤ A :=
  ⟨⟨hF.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr (h.trans_lt hA.lt_top)⟩,
    (enorm_integral_le_lintegral_enorm _).trans h⟩

/-- The cosine power multiplying the first-order displacement. -/
def commutatorCosine (k y : ℝ) : ℝ :=
  Real.cos (Real.arccos y / 2) ^ k

/-- `commutatorCosine k` is measurable. -/
theorem measurable_commutatorCosine (k : ℝ) : Measurable (commutatorCosine k) := by
  unfold commutatorCosine
  fun_prop

/-- If `0 ≤ k`, then the absolute value of `commutatorCosine k y` is bounded above by `1`. -/
theorem abs_commutatorCosine_le_one {k : ℝ} (hk : 0 ≤ k) (y : ℝ) :
    |commutatorCosine k y| ≤ 1 := by
  have hθ₀ := Real.arccos_nonneg y
  have hθπ := Real.arccos_le_pi y
  have hc : 0 ≤ Real.cos (Real.arccos y / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  unfold commutatorCosine
  rw [abs_of_nonneg (Real.rpow_nonneg hc _)]
  exact Real.rpow_le_one hc (Real.cos_le_one _) hk

/-- The part of the weight commutator estimated directly in weighted Lebesgue norms. -/
def regularCommutatorIntegrand (k : ℝ) (f g h : V → ℝ) (x : Z) : ℝ :=
  let v := x.1.1
  let w := x.1.2
  let p := postVel v w x.2
  let t := ⟪v - w, (x.2 : V)⟫ / ‖v - w‖
  f w * g v * h p * (bracket p ^ k - bracket v ^ k -
    k * bracket v ^ (k - 2) * Real.cos (Real.arccos t / 2) ^ k * ⟪w, p - v⟫)

/-- Assume `f` is measurable, `g` is measurable, and `h` is measurable. Then
`regularCommutatorIntegrand k f g h` is measurable. -/
theorem measurable_regularCommutatorIntegrand (k : ℝ) {f g h : V → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (regularCommutatorIntegrand k f g h) := by
  have hbr : Measurable (fun v : V => bracket v) := continuous_bracket.measurable
  unfold regularCommutatorIntegrand
  dsimp only
  fun_prop

/-- The regular part of (3.15), with the incoming cosine weight included in the loss. -/
def regularCosineCommutatorIntegrand (k : ℝ) (f g h : V → ℝ) (x : Z) : ℝ :=
  let t := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
  regularCommutatorIntegrand k f g h x -
    f x.1.2 * g x.1.1 * h (postVel x.1.1 x.1.2 x.2) *
      ((bracket x.1.1 * Real.cos (Real.arccos t / 2)) ^ k - bracket x.1.1 ^ k)

/-- Assume `f` is measurable, `g` is measurable, and `h` is measurable. Then
`regularCosineCommutatorIntegrand k f g h` is measurable. -/
theorem measurable_regularCosineCommutatorIntegrand (k : ℝ) {f g h : V → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (regularCosineCommutatorIntegrand k f g h) := by
  have hbr : Measurable (fun v : V => bracket v) := continuous_bracket.measurable
  have hreg := measurable_regularCommutatorIntegrand k hf hg hh
  unfold regularCosineCommutatorIntegrand
  dsimp only
  fun_prop

/-- The partner velocity estimate gives a weighted integral bound for the regular commutator term.
-/
private theorem exists_lintegral_regular_cosine_commutator_of_partner_bound {γ k : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hweight : 9 / 2 ≤ k)
    (lead : CollisionKernel 3 → (V → ℝ) → (V → ℝ) → (V → ℝ) → ℝ≥0∞)
    (hlead : ∀ {K : CollisionKernel 3}, Measurable K.ang →
      ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
        (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : sphere (0 : V) 1,
          let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
          ENNReal.ofReal (‖v - w‖ ^ γ * K.ang t * Real.sin (Real.arccos t / 2) ^ k *
            |g v| * |(bracket w ^ k * f w)| * |h (postVel v w σ)|) ∂sphereMeasure 3) ≤
          lead K f g h) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {K : CollisionKernel 3},
      Measurable K.ang → IsForwardSupported K → Measurable K.kin →
        (∀ r ≥ 0, K.kin r = r ^ γ) → ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      (∫⁻ x, ‖regularCosineCommutatorIntegrand k f g h x‖ₑ ∂K.collisionMeasure) ≤
        lead K f g h +
        A * commutatorAngularMoment K 2 * (N[1 + γ,1,g] * N[k,2,f] * N[0,2,h] +
          N[2 + γ,1,f] * N[k,2,g] * N[0,2,h]) := by
  obtain ⟨R₀, hR, hr₀⟩ := exists_lintegral_kinetic_commutator_remainder_moment_le hγ₀ hγ₁ hweight
  refine ⟨R₀, hR, fun {K} hKm hfwd hk hkin {f g h} hf hg hh => ?_⟩
  let M := commutatorAngularMoment K 2
  let R := R₀ * M
  have hr := hr₀ hKm hfwd hf hg hh
  let a (y : ℝ) := Real.cos (Real.arccos y / 2) ^ k
  have ha : Measurable a := by unfold a; fun_prop
  let t (x : Z) := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
  let p (x : Z) := postVel x.1.1 x.1.2 x.2
  have ht : Measurable t := by unfold t; fun_prop
  have hp : Measurable p := by unfold p; fun_prop
  have hbr : Measurable (fun v : V => bracket v) := continuous_bracket.measurable
  let W (x : Z) := f x.1.2 * g x.1.1 * h (p x)
  let U (x : Z) := (bracket x.1.2 * Real.sin (Real.arccos (t x) / 2)) ^ k
  let Q (x : Z) := (bracket x.1.1 * Real.cos (Real.arccos (t x) / 2)) ^ k
  let L (x : Z) := k * bracket x.1.1 ^ (k - 2) * a (t x) * ⟪x.1.2, p x - x.1.1⟫
  let F₁ (x : Z) := W x * U x
  let F₂ (x : Z) := W x * (bracket (p x) ^ k - Q x - U x - L x)
  have hW : Measurable W := by unfold W; fun_prop
  have hU : Measurable U := by unfold U; fun_prop
  have hQ : Measurable Q := by unfold Q; fun_prop
  have hδ : Measurable fun x : Z => ⟪x.1.2, p x - x.1.1⟫ := by fun_prop
  have hL : Measurable L := by unfold L; fun_prop
  have hm₁ : Measurable F₁ := hW.mul hU
  have hm₂ : Measurable F₂ := by unfold F₂; fun_prop
  let fW (v : V) := bracket v ^ k * f v
  have hfW : Measurable fW := (continuous_bracket_rpow k).measurable.mul hf
  have h₁ : (∫⁻ x, ‖F₁ x‖ₑ ∂K.collisionMeasure) ≤ lead K f g h := by
    rw [lintegral_enorm_collisionMeasure_eq hk hKm hkin hm₁]
    have hb := hlead hKm (f := f) hf hg hh
    refine (le_of_eq ?_).trans hb
    refine lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => ?_
    let θ := Real.arccos (t ((v, w), σ))
    have hb₀ : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [Real.arccos_nonneg (t ((v, w), σ))])
      (by linarith [Real.arccos_le_pi (t ((v, w), σ)), Real.pi_pos])
    have hU' : |U ((v, w), σ)| = bracket w ^ k * Real.sin (θ / 2) ^ k := by
      change |(bracket w * Real.sin (θ / 2)) ^ k| = _
      rw [Real.mul_rpow (bracket_pos w).le hb₀, abs_of_nonneg
        (mul_nonneg (bracket_rpow_nonneg _ _) (Real.rpow_nonneg hb₀ _))]
    simp only [F₁, W, abs_mul, hU', abs_of_nonneg (bracket_rpow_nonneg _ _)]
    congr 1
    dsimp [θ, p, t]
    ring
  have h₂ : (∫⁻ x, ‖F₂ x‖ₑ ∂K.collisionMeasure) ≤
      R * (N[k,2,g] * eLpNorm h 2 volume * N[2 + γ,1,f] +
        N[1 + γ,1,g] * N[k,2,f] * eLpNorm h 2 volume) := by
    rw [lintegral_enorm_collisionMeasure_eq hk hKm hkin hm₂]
    refine (le_of_eq ?_).trans hr
    refine lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => ?_
    simp only [F₂, W, U, Q, L, a, p, t, abs_mul]
    congr 1
    ring
  have hex (x : Z) : regularCosineCommutatorIntegrand k f g h x = F₁ x + F₂ x := by
    simp only [regularCosineCommutatorIntegrand, regularCommutatorIntegrand,
      F₁, F₂, W, Q, L, a, t, p]
    ring
  calc
    _ ≤ ∫⁻ x, ‖F₁ x‖ₑ + ‖F₂ x‖ₑ ∂K.collisionMeasure :=
      lintegral_mono fun x => by rw [hex]; exact enorm_add_le _ _
    _ ≤ _ := by
      rw [lintegral_add_left hm₁.enorm]
      apply add_le_add h₁
      simp only [Real.rpow_zero, one_mul]
      refine h₂.trans_eq ?_
      change R * (_ + _) = R * (_ + _)
      congr 1
      ac_rfl

/-- The regular part of (3.15) uses the second angular moment and a partner moment
of order (2 + gamma) in the mixed remainder. -/
theorem exists_lintegral_regular_cosine_commutator_moment_le {γ k : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hweight : 9 / 2 ≤ k) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {K : CollisionKernel 3},
      Measurable K.ang → IsForwardSupported K → Measurable K.kin →
        (∀ r ≥ 0, K.kin r = r ^ γ) → ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      (∫⁻ x, ‖regularCosineCommutatorIntegrand k f g h x‖ₑ ∂K.collisionMeasure) ≤
        partnerAngularMoment K γ k * N[γ,1,g] * N[k + γ / 2,2,f] * N[γ / 2,2,h] +
        A * commutatorAngularMoment K 2 * (N[1 + γ,1,g] * N[k,2,f] * N[0,2,h] +
          N[2 + γ,1,f] * N[k,2,g] * N[0,2,h]) := by
  refine exists_lintegral_regular_cosine_commutator_of_partner_bound hγ₀ hγ₁ hweight
    (fun K f g h => partnerAngularMoment K γ k * N[γ,1,g] * N[k + γ / 2,2,f] * N[γ / 2,2,h]) ?_
  intro K hKm f g h hf hg hh
  have hb := lintegral_commutator_partner_weight_abs_le hKm hγ₀ (by linarith : 0 < k)
    ((continuous_bracket_rpow k).measurable.mul hf) hg hh
  have hF (v : V) : bracket v ^ (γ / 2) * (bracket v ^ k * f v) =
      bracket v ^ (k + γ / 2) * f v := by
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos v), add_comm (γ / 2)]
  simpa only [Pi.mul_apply, hF] using hb

/-- The partner velocity estimate gives a weighted integral bound for the regular commutator term.
-/
private theorem exists_lintegral_regular_commutator_of_partner_bound {γ k : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hweight : 9 / 2 ≤ k)
    (lead : CollisionKernel 3 → (V → ℝ) → (V → ℝ) → (V → ℝ) → ℝ≥0∞)
    (hlead : ∀ {K : CollisionKernel 3}, Measurable K.ang →
      ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
        (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : sphere (0 : V) 1,
          let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
          ENNReal.ofReal (‖v - w‖ ^ γ * K.ang t * Real.sin (Real.arccos t / 2) ^ k *
            |g v| * |(bracket w ^ k * f w)| * |h (postVel v w σ)|) ∂sphereMeasure 3) ≤
          lead K f g h) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {K : CollisionKernel 3},
      Measurable K.ang → IsForwardSupported K → Measurable K.kin →
        (∀ r ≥ 0, K.kin r = r ^ γ) → ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      (∫⁻ x, ‖regularCommutatorIntegrand k f g h x‖ₑ ∂K.collisionMeasure) ≤
        lead K f g h +
        A * commutatorAngularMoment K 2 * (N[1 + γ,1,g] * N[k,2,f] * N[0,2,h] +
          N[2 + γ,1,f] * N[k,2,g] * N[0,2,h] +
          N[γ,1,f] * N[k + γ / 2,2,g] * N[γ / 2,2,h]) := by
  obtain ⟨R₀, hR, hr₀⟩ := exists_lintegral_regular_cosine_commutator_of_partner_bound
    hγ₀ hγ₁ hweight lead hlead
  let D₀ := ENNReal.ofReal (k / 8) *
    (ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3))) ^ (1 / 2 : ℝ)
  refine ⟨R₀ + D₀, by unfold D₀; finiteness,
    fun {K} hKm hfwd hk hkin {f g h} hf hg hh => ?_⟩
  let M := commutatorAngularMoment K 2
  let R := R₀ * M
  let D := D₀ * M
  have hr := hr₀ hKm hfwd hk hkin hf hg hh
  have hd := lintegral_diagonal_commutator_moment_le hKm hfwd hγ₀ (k := k) (by linarith) hf hg hh
  let t (x : Z) := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
  let p (x : Z) := postVel x.1.1 x.1.2 x.2
  have ht : Measurable t := by unfold t; fun_prop
  have hp : Measurable p := by unfold p; fun_prop
  have hbr : Measurable (fun v : V => bracket v) := continuous_bracket.measurable
  let W (x : Z) := f x.1.2 * g x.1.1 * h (p x)
  let Q (x : Z) := (bracket x.1.1 * Real.cos (Real.arccos (t x) / 2)) ^ k
  let I (x : Z) := bracket x.1.1 ^ k
  let F₃ (x : Z) := W x * (Q x - I x)
  have hm₃ : Measurable F₃ := by unfold F₃ W Q I p t; fun_prop
  have h₃ : (∫⁻ x, ‖F₃ x‖ₑ ∂K.collisionMeasure) ≤
      D * N[k + γ / 2,2,g] * N[γ / 2,2,h] * N[γ,1,f] := by
    rw [lintegral_enorm_collisionMeasure_eq hk hKm hkin hm₃]
    refine (le_of_eq ?_).trans
      hd
    refine lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => ?_
    simp only [F₃, W, Q, I, p, t, abs_mul]
    congr 1
    ring
  have hex (x : Z) : regularCommutatorIntegrand k f g h x =
      regularCosineCommutatorIntegrand k f g h x + F₃ x := by
    simp only [regularCosineCommutatorIntegrand, F₃, W, Q, I, t, p, sub_add_cancel]
  have hm := measurable_regularCosineCommutatorIntegrand k hf hg hh
  have hb := lintegral_mono (μ := K.collisionMeasure)
    (f := fun x => ‖regularCommutatorIntegrand k f g h x‖ₑ) (g := fun x =>
    ‖regularCosineCommutatorIntegrand k f g h x‖ₑ + ‖F₃ x‖ₑ)
    (fun x => by
      dsimp only
      rw [hex]
      exact enorm_add_le _ _)
  rw [lintegral_add_left hm.enorm] at hb
  refine (hb.trans (add_le_add hr h₃)).trans ?_
  let X := N[1 + γ,1,g] * N[k,2,f] * N[0,2,h]
  let Y := N[2 + γ,1,f] * N[k,2,g] * N[0,2,h]
  let T := N[γ,1,f] * N[k + γ / 2,2,g] * N[γ / 2,2,h]
  let B := lead K f g h
  have hT : D * N[k + γ / 2,2,g] * N[γ / 2,2,h] * N[γ,1,f] = D * T := by
    unfold T
    ac_rfl
  rw [hT]
  change B + R * (X + Y) + D * T ≤ B + ((R₀ + D₀) * M) * (X + Y + T)
  rw [show (R₀ + D₀) * M = R + D from add_mul _ _ _]
  rw [add_mul, ← add_assoc]
  exact add_le_add (add_le_add_right (mul_le_mul_right
    (le_add_right le_rfl) R) B)
    (mul_le_mul_right (le_add_left le_rfl) D)

/-- The regular terms of Proposition 3.1 with the second angular moment
factored explicitly and the mixed remainder using only the (2 + gamma) partner moment. -/
theorem exists_lintegral_regular_commutator_second_moment_le {γ k : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hweight : 9 / 2 ≤ k) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {K : CollisionKernel 3},
      Measurable K.ang → IsForwardSupported K → Measurable K.kin →
        (∀ r ≥ 0, K.kin r = r ^ γ) → ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      (∫⁻ x, ‖regularCommutatorIntegrand k f g h x‖ₑ ∂K.collisionMeasure) ≤
        partnerAngularMoment K γ k * N[γ,1,g] * N[k + γ / 2,2,f] * N[γ / 2,2,h] +
        A * commutatorAngularMoment K 2 * (N[1 + γ,1,g] * N[k,2,f] * N[0,2,h] +
          N[2 + γ,1,f] * N[k,2,g] * N[0,2,h] +
          N[γ,1,f] * N[k + γ / 2,2,g] * N[γ / 2,2,h]) := by
  refine exists_lintegral_regular_commutator_of_partner_bound hγ₀ hγ₁ hweight
    (fun K f g h => partnerAngularMoment K γ k * N[γ,1,g] * N[k + γ / 2,2,f] * N[γ / 2,2,h]) ?_
  intro K hKm f g h hf hg hh
  have hb := lintegral_commutator_partner_weight_abs_le hKm hγ₀ (by linarith : 0 < k)
    ((continuous_bracket_rpow k).measurable.mul hf) hg hh
  have hF (v : V) : bracket v ^ (γ / 2) * (bracket v ^ k * f v) =
      bracket v ^ (k + γ / 2) * f v := by
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos v), add_comm (γ / 2)]
  simpa only [Pi.mul_apply, hF] using hb

/-- Regular commutator bound with the leading coefficient times the unweighted
mass of the second input. The additional partner term uses lower weights. -/
theorem exists_lintegral_regular_commutator_split_le {γ k : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hweight : 9 / 2 ≤ k) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {K : CollisionKernel 3},
      Measurable K.ang → IsForwardSupported K → Measurable K.kin →
        (∀ r ≥ 0, K.kin r = r ^ γ) → ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      (∫⁻ x, ‖regularCommutatorIntegrand k f g h x‖ₑ ∂K.collisionMeasure) ≤
        partnerAngularMoment K γ k * N[0,1,g] * N[k + γ / 2,2,f] * N[γ / 2,2,h] +
        partnerAngularMoment K 0 (k - γ) * N[γ,1,g] * N[k,2,f] * N[0,2,h] +
        A * commutatorAngularMoment K 2 * (N[1 + γ,1,g] * N[k,2,f] * N[0,2,h] +
          N[2 + γ,1,f] * N[k,2,g] * N[0,2,h] +
          N[γ,1,f] * N[k + γ / 2,2,g] * N[γ / 2,2,h]) := by
  refine exists_lintegral_regular_commutator_of_partner_bound hγ₀ hγ₁ hweight
    (fun K f g h =>
      partnerAngularMoment K γ k * N[0,1,g] * N[k + γ / 2,2,f] * N[γ / 2,2,h] +
      partnerAngularMoment K 0 (k - γ) * N[γ,1,g] * N[k,2,f] * N[0,2,h]) ?_
  intro K hKm f g h hf hg hh
  have hb := lintegral_commutator_partner_weight_split_le hKm hγ₀ hγ₁
    (by linarith : 0 < k) (by linarith : γ < k) ((continuous_bracket_rpow k).measurable.mul hf)
    hg hh
  have hF (v : V) : bracket v ^ (γ / 2) * (bracket v ^ k * f v) =
      bracket v ^ (k + γ / 2) * f v := by
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos v), add_comm (γ / 2)]
  rw [show (fun ξ : V => bracket ξ ^ k) * f = (fun ξ : V => bracket ξ ^ k * f ξ) from rfl]
    at hb
  simpa only [hF, Real.rpow_zero, one_mul] using hb

/-- The regular terms of Proposition 3.1 with the second angular moment
factored explicitly and the leading partner coefficient preserved exactly. -/
theorem exists_lintegral_regular_commutator_moment_le {γ k : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hweight : 9 / 2 ≤ k) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {K : CollisionKernel 3},
      Measurable K.ang → IsForwardSupported K → Measurable K.kin →
        (∀ r ≥ 0, K.kin r = r ^ γ) → ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      (∫⁻ x, ‖regularCommutatorIntegrand k f g h x‖ₑ ∂K.collisionMeasure) ≤
        partnerAngularMoment K γ k * N[γ,1,g] * N[k + γ / 2,2,f] * N[γ / 2,2,h] +
        A * commutatorAngularMoment K 2 * (N[1 + γ,1,g] * N[k,2,f] * N[0,2,h] +
          N[4 + γ,1,f] * N[k,2,g] * N[0,2,h] +
          N[γ,1,f] * N[k + γ / 2,2,g] * N[γ / 2,2,h]) := by
  obtain ⟨A, hA, he⟩ := exists_lintegral_regular_commutator_second_moment_le hγ₀ hγ₁ hweight
  refine ⟨A, hA, fun {K} hKm hfwd hk hkin {f g h} hf hg hh => ?_⟩
  refine (he hKm hfwd hk hkin hf hg hh).trans ?_
  gcongr
  exact weightedNorm_mono (by linarith : 2 + γ ≤ 4 + γ) 1 f

/-- The regular terms of Proposition 3.1 on measurable velocity inputs.
The angular coefficient of the leading partner term is preserved. -/
theorem exists_lintegral_regular_commutator_le {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hweight : 9 / 2 + γ / 2 + 2 * s < k) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      (∫⁻ x, ‖regularCommutatorIntegrand k f g h x‖ₑ ∂K.collisionMeasure) ≤
        partnerAngularMoment K γ k * N[γ,1,g] * N[k + γ / 2,2,f] * N[γ / 2,2,h] +
        A * (N[1 + γ,1,g] * N[k,2,f] * N[0,2,h] +
          N[4 + γ,1,f] * N[k,2,g] * N[0,2,h] +
          N[γ,1,f] * N[k + γ / 2,2,g] * N[γ / 2,2,h]) := by
  obtain ⟨A, hA, he⟩ := exists_lintegral_regular_commutator_moment_le hγ₀.le hγ₁
    (by linarith : 9 / 2 ≤ k)
  have hm := commutatorAngularMoment_ne_top hK hfwd (by norm_num : 0 < (2 : ℝ))
    (by linarith : 2 * s < 2)
  exact ⟨A * commutatorAngularMoment K 2, ENNReal.mul_ne_top hA hm,
    he hK.measurable_ang hfwd hk hkin⟩

/-- Proposition 3.1 on real Schwartz velocity tests, in cancellation-form
weak pairings. The leading angular coefficient is the exact moment in (3.3). -/
theorem exists_enorm_weight_commutator_le {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hweight : 9 / 2 + γ / 2 + 2 * s < k) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ f g h : S,
      ‖weakCollision K f g (fun v => bracket v ^ k * h v) -
        weakCollision K f (fun v => bracket v ^ k * g v) h‖ₑ ≤
        partnerAngularMoment K γ k * N[γ,1,g] * N[k + γ / 2,2,f] * N[γ / 2,2,h] +
        A * (N[1 + γ,1,g] * N[k,2,f] * N[0,2,h] +
          N[4 + γ,1,f] * N[k,2,g] * N[0,2,h] +
          N[γ,1,f] * N[k + γ / 2,2,g] * N[γ / 2,2,h] +
          weightCommutatorSobolevError s γ k f g h) := by
  have hk₀ : 0 < k := by linarith
  let P := partnerAngularMoment K γ k
  have hP : P ≠ ⊤ := partnerAngularMoment_ne_top hK hfwd hs₀ (by linarith)
  obtain ⟨R, hR, hr⟩ := exists_lintegral_regular_commutator_le hK hfwd hk hkin
    hs₀ hs hγ₀ hγ₁ hweight
  let a := commutatorCosine k
  have ha : Measurable a := measurable_commutatorCosine k
  have ha₁ := abs_commutatorCosine_le_one hk₀.le
  let t (x : Z) := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
  let p (x : Z) := postVel x.1.1 x.1.2 x.2
  have ht : Measurable t := by unfold t; fun_prop
  have hp : Measurable p := by unfold p; fun_prop
  have hbr : Measurable (fun v : V => bracket v) := continuous_bracket.measurable
  let O (f g h : S) (x : Z) :=
    a (t x) * ⟪x.1.2, p x - x.1.1⟫ * h (p x) * f x.1.2 *
      (bracket x.1.1 ^ (k - 2) * g x.1.1)
  have hO : ∃ E : ℝ≥0∞, E ≠ ⊤ ∧ ∀ (f g h : S) {ε : ℝ}, 0 < ε →
      ‖∫ x, O f g h x ∂(K.angularTruncation ε).collisionMeasure‖ₑ ≤
        E * (N[4 + γ,1,f] * N[k,2,g] * N[0,2,h] + weightCommutatorSobolevError s γ k f g h) := by
    by_cases hsm : s < 1 / 2
    · obtain ⟨E, hE, he⟩ := exists_lintegral_mild_odd_commutator_le hK hfwd hsm hγ₀.le hγ₁
        (k := k)
      refine ⟨E, hE, fun f g h ε _ => ?_⟩
      have hm : Measurable (O f g h) := by
        have hδ : Measurable fun x : Z => ⟪x.1.2, p x - x.1.1⟫ := by fun_prop
        unfold O
        fun_prop
      calc
        _ ≤ ∫⁻ x, ‖O f g h x‖ₑ ∂K.collisionMeasure :=
          (enorm_integral_le_lintegral_enorm _).trans
            (lintegral_mono' (collisionMeasure_angularTruncation_le K ε) le_rfl)
        _ ≤ E * N[k,2,g] * eLpNorm h 2 volume * N[2 + γ,1,f] := by
          rw [lintegral_enorm_collisionMeasure_eq hk hK.measurable_ang hkin hm]
          exact he ha₁ f.continuous.measurable g.continuous.measurable h.continuous.measurable
        _ ≤ _ := by
          rw [weightCommutatorSobolevError, if_pos hsm, add_zero]
          simp only [Real.rpow_zero, one_mul]
          calc
            _ = E * (N[2 + γ,1,f] * (N[k,2,g] * eLpNorm h 2 volume)) := by ac_rfl
            _ ≤ E * (N[4 + γ,1,f] * (N[k,2,g] * eLpNorm h 2 volume)) :=
              mul_le_mul_right (mul_le_mul_left
                (weightedNorm_mono (show 2 + γ ≤ 4 + γ by linarith) 1 f) _) E
            _ = _ := by ac_rfl
    · obtain ⟨E, hE, he⟩ := exists_enorm_integral_odd_commutator_cutoff_le hK hfwd hk hkin
        (le_of_not_gt hsm) hs hγ₀.le
      refine ⟨E, hE, fun f g h ε hε => ?_⟩
      have he' := he hε ha ha₁ f (weightedSchwartzCLM k g) h
      have hW (v : V) : bracket v ^ (-2 : ℝ) * weightedSchwartzCLM k g v =
          bracket v ^ (k - 2) * g v := by
        rw [weightedSchwartzCLM_apply, ← mul_assoc, ← Real.rpow_add (bracket_pos v)]
        congr 2
        ring
      simp_rw [hW] at he'
      rw [weightCommutatorSobolevError, if_neg hsm, mul_add]
      exact le_add_left (by simpa only [O, p, t, mul_assoc, Real.rpow_one] using he')
  obtain ⟨E, hE, he⟩ := hO
  let A := R + ENNReal.ofReal k * E
  refine ⟨A, by unfold A; finiteness, fun f g h => ?_⟩
  have hlim := tendsto_cutoff_weight_commutator (k := k) hK hs₀ hs hγ₀ hk hkin f g h
  apply le_of_tendsto (continuous_enorm.continuousAt.tendsto.comp hlim)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  simp only [Function.comp_apply]
  rw [cutoff_weight_commutator_eq_integral hK hfwd hk hkin hγ₀.le hε']
  let J := K.angularTruncation ε
  let F := regularCommutatorIntegrand k f g h
  let B := P * N[γ,1,g] * N[k + γ / 2,2,f] * N[γ / 2,2,h]
  let X := N[1 + γ,1,g] * N[k,2,f] * N[0,2,h]
  let Y := N[4 + γ,1,f] * N[k,2,g] * N[0,2,h]
  let Z' := N[γ,1,f] * N[k + γ / 2,2,g] * N[γ / 2,2,h]
  let T := weightCommutatorSobolevError s γ k f g h
  have hfinite (u : S) (r : ℝ) (q : ℝ≥0∞) : N[r,q,u] ≠ ⊤ :=
    weightedSchwartz_eLpNorm_ne_top r q u
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hP (hfinite g _ 1)) (hfinite f _ 2))
    (hfinite h _ 2)
  have hX : X ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (hfinite g _ 1) (hfinite f _ 2)) (hfinite h _ 2)
  have hY : Y ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (hfinite f _ 1) (hfinite g _ 2)) (hfinite h _ 2)
  have hZ : Z' ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (hfinite f _ 1) (hfinite g _ 2)) (hfinite h _ 2)
  have hb : B + R * (X + Y + Z') ≠ ⊤ := by finiteness
  have hreg := hr f.continuous.measurable g.continuous.measurable h.continuous.measurable
  have hm := measurable_regularCommutatorIntegrand k f.continuous.measurable
    g.continuous.measurable h.continuous.measurable
  obtain ⟨hi, hi_le⟩ := enorm_integral_le_of_lintegral_bound hm hb
    ((lintegral_mono' (collisionMeasure_angularTruncation_le K ε) le_rfl).trans hreg)
  have ho : Integrable (O f g h) J.collisionMeasure := by
    have h := (integrable_cutoff_weighted_displacement hK hfwd hk hkin hγ₀.le hε' ha ha₁ f
      (weightedSchwartzCLM (k - 2) g) h).1
    simpa only [O, p, t, weightedSchwartzCLM_apply] using h
  have hex (x : Z) :
      f x.1.2 * g x.1.1 * h (postVel x.1.1 x.1.2 x.2) *
          (bracket (postVel x.1.1 x.1.2 x.2) ^ k - bracket x.1.1 ^ k) =
        (F + k • O f g h) x := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, F, regularCommutatorIntegrand,
      O, a, p, t, commutatorCosine]
    ring
  change Integrable F J.collisionMeasure at hi
  simp only [hex]
  rw [integral_add' hi (ho.smul k)]
  simp only [Pi.smul_apply, integral_smul]
  have ho_le : ‖k • ∫ x, O f g h x ∂J.collisionMeasure‖ₑ ≤
      ENNReal.ofReal k * E * (Y + T) := by
    rw [smul_eq_mul, enorm_mul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hk₀.le, mul_assoc]
    exact mul_le_mul_right (he f g h hε') _
  refine ((enorm_add_le _ _).trans (add_le_add hi_le ho_le)).trans ?_
  change B + R * (X + Y + Z') + ENNReal.ofReal k * E * (Y + T) ≤
    B + A * (X + Y + Z' + T)
  rw [show A = R + ENNReal.ofReal k * E by rfl, add_mul, ← add_assoc]
  exact add_le_add (add_le_add_right (mul_le_mul_right (le_add_right le_rfl) R) B)
    (mul_le_mul_right (add_le_add (le_add_left le_rfl |>.trans (le_add_right le_rfl)) le_rfl) _)

end KineticTheory.Boltzmann.AMSY
