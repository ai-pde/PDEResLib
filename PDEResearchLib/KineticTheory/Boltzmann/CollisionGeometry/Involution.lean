import PDEResearchLib.KineticTheory.Boltzmann.Basic
import PDEResearchLib.Toolkit.MeasureTheory.Integrals.SphereIntegrals

/-!
# The pre/post-collisional exchange

For a collision kernel `B(z, σ) = Φ(|z|) b(⟪ẑ, σ⟫)` the measure `B(v − v⋆, σ) dσ dv⋆ dv` is
invariant under the exchange of pre- and post-collisional velocities
`(v, v⋆) ↔ (v′, v⋆′)`: for every measurable `H ≥ 0`,

  `∫∫∫ B H(v, v⋆, v′, v⋆′) dσ dv⋆ dv = ∫∫∫ B H(v′, v⋆′, v, v⋆) dσ dv⋆ dv`.

In the center-of-mass variables `v = c + u/2`, `v⋆ = c − u/2` one has `v′ = c + |u|σ/2`,
`v⋆′ = c − |u|σ/2`, and the exchange is the substitution `(u, σ) ↦ (|u|σ, û)`, which preserves
`du dσ` (`PDEResLib.lintegral_lintegral_toSphere_swap`) and `B` (since `⟪û, σ⟫` is symmetric).
This is the standard pre/post-collisional change of variables `(v, v⋆, σ) ↦ (v′, v⋆′, k)`,
`k = (v − v⋆)/|v − v⋆|`, of the σ-representation (unit Jacobian), stated as an identity of
integrals so that no choice of `k` at `v = v⋆` is needed.

## Main statements

* `lintegral_lintegral_eq_center`: `∫∫ G(v, v⋆) = ∫∫ G(c + u/2, c − u/2) du dc`;
* `lintegral_kernel_mul_exchange`: the exchange identity for measurable `H ≥ 0`;
* `map_collisionPair_eq`: the same as an equality of image measures;
* `integral_kernel_smul_exchange`, `integrable_kernel_smul_exchange_iff`: the Bochner form, for
  strongly measurable `Ψ` valued in a Banach space, and the transfer of integrability.
-/

open MeasureTheory Real Set Metric Function
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- **Center-of-mass variables**: `∫∫ G(v, v⋆) dv⋆ dv = ∫∫ G(c + u/2, c − u/2) du dc`. -/
theorem lintegral_lintegral_eq_center {G : Vel d → Vel d → ℝ≥0∞} (hG : Measurable (uncurry G)) :
    ∫⁻ v, ∫⁻ vs, G v vs = ∫⁻ c, ∫⁻ u, G (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u) := by
  have h1 : Measurable fun p : Vel d × Vel d => G p.1 (p.1 - p.2) :=
    hG.comp (measurable_fst.prodMk (measurable_fst.sub measurable_snd))
  have h2 : Measurable fun p : Vel d × Vel d =>
      G (p.2 + (1 / 2 : ℝ) • p.1) (p.2 + (1 / 2 : ℝ) • p.1 - p.1) :=
    hG.comp ((by fun_prop : Continuous fun p : Vel d × Vel d =>
      (p.2 + (1 / 2 : ℝ) • p.1, p.2 + (1 / 2 : ℝ) • p.1 - p.1)).measurable)
  calc ∫⁻ v, ∫⁻ vs, G v vs = ∫⁻ v, ∫⁻ u, G v (v - u) :=
        lintegral_congr fun v => (lintegral_sub_left_eq_self (G v) v).symm
    _ = ∫⁻ u, ∫⁻ v, G v (v - u) := lintegral_lintegral_swap h1.aemeasurable
    _ = ∫⁻ u, ∫⁻ c, G (c + (1 / 2 : ℝ) • u) (c + (1 / 2 : ℝ) • u - u) :=
        lintegral_congr fun u =>
          (lintegral_add_right_eq_self (fun v => G v (v - u)) ((1 / 2 : ℝ) • u)).symm
    _ = ∫⁻ c, ∫⁻ u, G (c + (1 / 2 : ℝ) • u) (c + (1 / 2 : ℝ) • u - u) :=
        lintegral_lintegral_swap h2.aemeasurable
    _ = _ := by
        refine lintegral_congr fun c => lintegral_congr fun u => ?_
        congr 1
        module

/-- `postVel (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u) σ` equals `c + (‖u‖ / 2) • σ`. -/
private theorem postVel_center (c u σ : Vel d) :
    postVel (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u) σ = c + (‖u‖ / 2) • σ := by
  have h : c + (1 / 2 : ℝ) • u - (c - (1 / 2 : ℝ) • u) = u := by module
  rw [postVel, h]
  module

/-- `postVelStar (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u) σ` equals `c - (‖u‖ / 2) • σ`. -/
private theorem postVelStar_center (c u σ : Vel d) :
    postVelStar (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u) σ = c - (‖u‖ / 2) • σ := by
  have h : c + (1 / 2 : ℝ) • u - (c - (1 / 2 : ℝ) • u) = u := by module
  rw [postVelStar, h]
  module

/-- `c + (1 / 2 : ℝ) • u - (c - (1 / 2 : ℝ) • u)` equals `u`. -/
private theorem sub_center (c u : Vel d) : c + (1 / 2 : ℝ) • u - (c - (1 / 2 : ℝ) • u) = u := by
  module

/-- `B(|u|σ, û) = B(u, σ)` for `u ≠ 0`, `|σ| = 1`. -/
private theorem B_smul_swap (K : CollisionKernel d) {u σ : Vel d} (hu : u ≠ 0) (hσ : ‖σ‖ = 1) :
    K.B (‖u‖ • σ) (‖u‖⁻¹ • u) = K.B u σ := by
  have hr : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hn : ‖‖u‖ • σ‖ = ‖u‖ := by rw [norm_smul, norm_norm, hσ, mul_one]
  simp only [CollisionKernel.B, hn]
  congr 2
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
  field_simp

/-- The collision integrand obtained by evaluating a measurable function at the four velocity
arguments and multiplying by the kernel is measurable. -/
private theorem measurable_collisionIntegrand (K : CollisionKernel d) (hk : Measurable K.kin)
    (hb : Measurable K.ang) {H : Vel d → Vel d → Vel d → Vel d → ℝ≥0∞}
    (hH : Measurable fun p : (Vel d × Vel d) × (Vel d × Vel d) => H p.1.1 p.1.2 p.2.1 p.2.2)
    {a b c e : (Vel d × Vel d) × sphere (0 : Vel d) 1 → Vel d} (ha : Continuous a)
    (hb' : Continuous b) (hc : Continuous c) (he : Continuous e) :
    Measurable fun x : (Vel d × Vel d) × sphere (0 : Vel d) 1 =>
      ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2) * H (a x) (b x) (c x) (e x) :=
  (ENNReal.measurable_ofReal.comp (K.measurable_B_comp hk hb
    ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))
    (measurable_subtype_coe.comp measurable_snd))).mul
    (hH.comp ((ha.prodMk hb').prodMk (hc.prodMk he)).measurable)

/-- **The pre/post-collisional exchange** for lower integrals:
`∫∫∫ B H(v, v⋆, v′, v⋆′) dσ dv⋆ dv = ∫∫∫ B H(v′, v⋆′, v, v⋆) dσ dv⋆ dv` for measurable `H ≥ 0`. -/
theorem lintegral_kernel_mul_exchange (K : CollisionKernel d) (hk : Measurable K.kin)
    (hb : Measurable K.ang) {H : Vel d → Vel d → Vel d → Vel d → ℝ≥0∞}
    (hH : Measurable fun p : (Vel d × Vel d) × (Vel d × Vel d) => H p.1.1 p.1.2 p.2.1 p.2.2) :
    ∫⁻ v, ∫⁻ vs, ∫⁻ σ, ENNReal.ofReal (K.B (v - vs) σ) *
        H v vs (postVel v vs σ) (postVelStar v vs σ) ∂(sphereMeasure d) =
      ∫⁻ v, ∫⁻ vs, ∫⁻ σ, ENNReal.ofReal (K.B (v - vs) σ) *
        H (postVel v vs σ) (postVelStar v vs σ) v vs ∂(sphereMeasure d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · haveI : IsEmpty (sphere (0 : Vel 0) 1) := ⟨fun σ => by
      have h := norm_eq_of_mem_sphere σ
      rw [Subsingleton.elim (σ : Vel 0) 0, norm_zero] at h
      exact zero_ne_one h⟩
    simp [lintegral_of_isEmpty]
  haveI : Nontrivial (Vel d) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, by simp⟩⟩
  have hm : ∀ {a b c e : (Vel d × Vel d) × sphere (0 : Vel d) 1 → Vel d}, Continuous a →
      Continuous b → Continuous c → Continuous e → Measurable fun p : Vel d × Vel d =>
        ∫⁻ σ, ENNReal.ofReal (K.B (p.1 - p.2) σ) * H (a (p, σ)) (b (p, σ)) (c (p, σ))
          (e (p, σ)) ∂(sphereMeasure d) := fun ha hb' hc he =>
    (measurable_collisionIntegrand K hk hb hH ha hb' hc he).lintegral_prod_right'
  rw [lintegral_lintegral_eq_center (G := fun v vs => ∫⁻ σ, ENNReal.ofReal (K.B (v - vs) σ) *
      H v vs (postVel v vs σ) (postVelStar v vs σ) ∂(sphereMeasure d))
      (hm (a := fun x => x.1.1) (b := fun x => x.1.2) (c := fun x => postVel x.1.1 x.1.2 x.2)
        (e := fun x => postVelStar x.1.1 x.1.2 x.2) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop)),
    lintegral_lintegral_eq_center (G := fun v vs => ∫⁻ σ, ENNReal.ofReal (K.B (v - vs) σ) *
      H (postVel v vs σ) (postVelStar v vs σ) v vs ∂(sphereMeasure d))
      (hm (c := fun x => x.1.1) (e := fun x => x.1.2) (a := fun x => postVel x.1.1 x.1.2 x.2)
        (b := fun x => postVelStar x.1.1 x.1.2 x.2) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop))]
  refine lintegral_congr fun c => ?_
  simp only [postVel_center, postVelStar_center, sub_center]
  rw [show sphereMeasure d = (volume : Measure (Vel d)).toSphere from rfl,
    PDEResLib.lintegral_lintegral_toSphere_swap (F := fun u w => ENNReal.ofReal (K.B u w) *
    H (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u) (c + (‖u‖ / 2) • w) (c - (‖u‖ / 2) • w))
    ((ENNReal.measurable_ofReal.comp (K.measurable_B_comp hk hb measurable_fst
      measurable_snd)).mul (hH.comp (by fun_prop : Continuous fun p : Vel d × Vel d =>
        ((c + (1 / 2 : ℝ) • p.1, c - (1 / 2 : ℝ) • p.1),
          (c + (‖p.1‖ / 2) • p.2, c - (‖p.1‖ / 2) • p.2))).measurable))]
  refine lintegral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : Vel d))] with u hu
  refine lintegral_congr fun σ => ?_
  have hu' : u ≠ 0 := hu
  have hσ := norm_eq_of_mem_sphere σ
  have hr : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu'
  have hn : ‖‖u‖ • (σ : Vel d)‖ = ‖u‖ := by rw [norm_smul, norm_norm, hσ, mul_one]
  have h1 : (‖‖u‖ • (σ : Vel d)‖ / 2) • (‖u‖⁻¹ • u) = (1 / 2 : ℝ) • u := by
    rw [hn, smul_smul]
    congr 1
    field_simp
  have h2 : (1 / 2 : ℝ) • (‖u‖ • (σ : Vel d)) = (‖u‖ / 2) • (σ : Vel d) := by
    rw [smul_smul]
    congr 1
    ring
  rw [B_smul_swap K hu' hσ, h1, h2]

/-! ### The exchange as an identity of image measures -/

/-- The **collision measure** `B(v − v⋆, σ) dσ dv⋆ dv` on `(ℝᵈ × ℝᵈ) × S^{d−1}`. -/
def CollisionKernel.collisionMeasure (K : CollisionKernel d) :
    Measure ((Vel d × Vel d) × sphere (0 : Vel d) 1) :=
  (((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d)).withDensity
    fun x => ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)

/-- The product reference measure for a collision is σ-finite. -/
instance instSigmaFiniteCollisionReference (d : ℕ) :
    SigmaFinite (((volume : Measure (Vel d)).prod (volume : Measure (Vel d))).prod (sphereMeasure d)) := by
  haveI : SigmaFinite ((volume : Measure (Vel d)).prod (volume : Measure (Vel d))) := inferInstance
  haveI : SigmaFinite (sphereMeasure d) := inferInstance
  exact Measure.prod.instSigmaFinite

/-- The collision measure has finite density almost everywhere over the sigma-finite
product of Lebesgue and sphere measures. -/
instance CollisionKernel.instSigmaFiniteCollisionMeasure (K : CollisionKernel d) :
    SigmaFinite K.collisionMeasure := by
  unfold CollisionKernel.collisionMeasure
  infer_instance

/-- `(v, v⋆, σ) ↦ ((v, v⋆), (v′, v⋆′))`. -/
def collisionPair (x : (Vel d × Vel d) × sphere (0 : Vel d) 1) :
    (Vel d × Vel d) × (Vel d × Vel d) :=
  ((x.1.1, x.1.2), (postVel x.1.1 x.1.2 x.2, postVelStar x.1.1 x.1.2 x.2))

/-- `collisionPair (d := d)` is continuous. -/
theorem continuous_collisionPair : Continuous (collisionPair (d := d)) := by
  unfold collisionPair
  fun_prop

/-- Assume `K.kin` is measurable, `K.ang` is measurable, `T` is continuous, and `A` is measurable.
Then `K.collisionMeasure (T ⁻¹' A)` is the integral `∫⁻ v, ∫⁻ vs, ∫⁻ σ, ENNReal.ofReal (K.B (v -
vs) σ) * A.indicator 1 (T ((v, vs), σ)) ∂(sphereMeasure d)`. -/
private theorem setLIntegral_preimage_eq (K : CollisionKernel d) (hk : Measurable K.kin)
    (hb : Measurable K.ang) {T : (Vel d × Vel d) × sphere (0 : Vel d) 1 →
      (Vel d × Vel d) × (Vel d × Vel d)} (hT : Continuous T)
    {A : Set ((Vel d × Vel d) × (Vel d × Vel d))} (hA : MeasurableSet A) :
    K.collisionMeasure (T ⁻¹' A) = ∫⁻ v, ∫⁻ vs, ∫⁻ σ, ENNReal.ofReal (K.B (v - vs) σ) *
      A.indicator 1 (T ((v, vs), σ)) ∂(sphereMeasure d) := by
  have hm : Measurable fun x : (Vel d × Vel d) × sphere (0 : Vel d) 1 =>
      ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2) * A.indicator 1 (T x) :=
    (ENNReal.measurable_ofReal.comp (K.measurable_B_comp hk hb
      ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))
      (measurable_subtype_coe.comp measurable_snd))).mul
      ((measurable_one.indicator hA).comp hT.measurable)
  rw [CollisionKernel.collisionMeasure, withDensity_apply _ (hT.measurable hA),
    ← lintegral_indicator (hT.measurable hA)]
  rw [lintegral_congr fun x => (show (T ⁻¹' A).indicator
      (fun x => ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)) x =
      ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2) * A.indicator 1 (T x) by
    by_cases h : T x ∈ A <;> simp [h]),
    lintegral_prod _ hm.aemeasurable, lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]

/-- **The pre/post-collisional exchange** as an identity of measures: the image of the collision
measure under `(v, v⋆, σ) ↦ ((v, v⋆), (v′, v⋆′))` is invariant under swapping the two pairs. -/
theorem map_collisionPair_eq (K : CollisionKernel d) (hk : Measurable K.kin)
    (hb : Measurable K.ang) :
    K.collisionMeasure.map collisionPair = K.collisionMeasure.map (Prod.swap ∘ collisionPair) := by
  ext A hA
  rw [Measure.map_apply continuous_collisionPair.measurable hA,
    Measure.map_apply (continuous_swap.comp continuous_collisionPair).measurable hA,
    setLIntegral_preimage_eq K hk hb continuous_collisionPair hA,
    setLIntegral_preimage_eq K hk hb (continuous_swap.comp continuous_collisionPair) hA]
  exact lintegral_kernel_mul_exchange K hk hb (H := fun a b c e => A.indicator 1 ((a, b), (c, e)))
    ((measurable_one.indicator hA).comp (by fun_prop))

/-- A relative kinetic factor may be transferred to any nonnegative
measurable integrand when the two collision measures have the same angular factor. -/
theorem lintegral_collisionMeasure_eq_of_kinetic_mul {K J : CollisionKernel d}
    (hk : Measurable K.kin) (hj : Measurable J.kin) (hb : Measurable K.ang)
    (hang : J.ang = K.ang) {ρ : ℝ → ℝ} (hm : Measurable ρ)
    (hkin : ∀ r ≥ 0, K.kin r = J.kin r * ρ r)
    {F : (Vel d × Vel d) × sphere (0 : Vel d) 1 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂K.collisionMeasure) =
      ∫⁻ x, ENNReal.ofReal (ρ ‖x.1.1 - x.1.2‖) * F x ∂J.collisionMeasure := by
  let Z := (Vel d × Vel d) × sphere (0 : Vel d) 1
  let W (L : CollisionKernel d) (x : Z) := ENNReal.ofReal (L.B (x.1.1 - x.1.2) x.2)
  let V (x : Z) := ENNReal.ofReal (ρ ‖x.1.1 - x.1.2‖)
  have hW (L : CollisionKernel d) (hk : Measurable L.kin) (hb : Measurable L.ang) :
      Measurable (W L) := (L.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hV : Measurable V := (hm.comp (by fun_prop)).ennreal_ofReal
  let μ : Measure Z := ((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d)
  change (∫⁻ x, F x ∂μ.withDensity (W K)) = ∫⁻ x, (V * F) x ∂μ.withDensity (W J)
  rw [lintegral_withDensity_eq_lintegral_mul _ (hW K hk hb) hF,
    lintegral_withDensity_eq_lintegral_mul _ (hW J hj (hang.symm ▸ hb)) (hV.mul hF)]
  apply lintegral_congr
  intro x
  change W K x * F x = W J x * (V x * F x)
  rw [← mul_assoc]
  congr 1
  dsimp only [W, V]
  rw [← ENNReal.ofReal_mul (J.B_nonneg _ _)]
  unfold CollisionKernel.B
  rw [hang, hkin _ (norm_nonneg _), mul_right_comm]

section Bochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The pre/post-collisional exchange**, Bochner form: for strongly measurable `Ψ`,
`∫ Ψ(v, v⋆, v′, v⋆′) dμ_B = ∫ Ψ(v′, v⋆′, v, v⋆) dμ_B` (`μ_B` the collision measure; both sides
are `0` together when not integrable, see `integrable_comp_collisionPair_iff`). -/
theorem integral_comp_collisionPair_eq (K : CollisionKernel d) (hk : Measurable K.kin)
    (hb : Measurable K.ang) {Ψ : (Vel d × Vel d) × (Vel d × Vel d) → E}
    (hΨ : StronglyMeasurable Ψ) :
    ∫ x, Ψ (collisionPair x) ∂K.collisionMeasure =
      ∫ x, Ψ (collisionPair x).swap ∂K.collisionMeasure := by
  rw [← integral_map continuous_collisionPair.aemeasurable hΨ.aestronglyMeasurable,
    map_collisionPair_eq K hk hb,
    integral_map (continuous_swap.comp continuous_collisionPair).aemeasurable
      hΨ.aestronglyMeasurable]
  rfl

omit [NormedSpace ℝ E] in
/-- Assume `K.kin` is measurable, `K.ang` is measurable, and `Ψ` is strongly measurable. Then `fun
x => Ψ (collisionPair x)` is integrable with respect to `K.collisionMeasure` if and only if `fun x
=> Ψ (collisionPair x).swap` is integrable with respect to `K.collisionMeasure`. -/
theorem integrable_comp_collisionPair_iff (K : CollisionKernel d) (hk : Measurable K.kin)
    (hb : Measurable K.ang) {Ψ : (Vel d × Vel d) × (Vel d × Vel d) → E}
    (hΨ : StronglyMeasurable Ψ) :
    Integrable (fun x => Ψ (collisionPair x)) K.collisionMeasure ↔
      Integrable (fun x => Ψ (collisionPair x).swap) K.collisionMeasure := by
  change Integrable (Ψ ∘ collisionPair) _ ↔ Integrable (Ψ ∘ (Prod.swap ∘ collisionPair)) _
  rw [← integrable_map_measure hΨ.aestronglyMeasurable
      continuous_collisionPair.aemeasurable, map_collisionPair_eq K hk hb,
    integrable_map_measure hΨ.aestronglyMeasurable
      (continuous_swap.comp continuous_collisionPair).aemeasurable]

/-- Integrals against the collision measure: `∫ F dμ_B = ∫∫∫ B(v − v⋆, σ) F dσ dv⋆ dv` on the
product measure. -/
theorem integral_collisionMeasure (K : CollisionKernel d) (hk : Measurable K.kin)
    (hb : Measurable K.ang) (F : (Vel d × Vel d) × sphere (0 : Vel d) 1 → E) :
    ∫ x, F x ∂K.collisionMeasure = ∫ x, K.B (x.1.1 - x.1.2) x.2 • F x
      ∂((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d) := by
  have hρ : Measurable fun x : (Vel d × Vel d) × sphere (0 : Vel d) 1 =>
      (K.B (x.1.1 - x.1.2) x.2).toNNReal :=
    (K.measurable_B_comp hk hb ((measurable_fst.comp measurable_fst).sub
      (measurable_snd.comp measurable_fst))
      (measurable_subtype_coe.comp measurable_snd)).real_toNNReal
  refine (integral_withDensity_eq_integral_smul hρ F).trans
    (integral_congr_ae (ae_of_all _ fun x => ?_))
  simp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (K.B_nonneg _ _)]

/-- A change of kinetic factor transfers to a relative-velocity multiplier
on the integrand when the angular factors agree. -/
theorem integral_collisionMeasure_eq_of_kinetic_mul {K J : CollisionKernel d}
    (hk : Measurable K.kin) (hj : Measurable J.kin) (hb : Measurable K.ang)
    (hang : J.ang = K.ang) {ρ : ℝ → ℝ} (hkin : ∀ r ≥ 0, K.kin r = J.kin r * ρ r)
    (F : (Vel d × Vel d) × sphere (0 : Vel d) 1 → E) :
    (∫ x, F x ∂K.collisionMeasure) =
      ∫ x, ρ ‖x.1.1 - x.1.2‖ • F x ∂J.collisionMeasure := by
  rw [integral_collisionMeasure K hk hb, integral_collisionMeasure J hj (hang.symm ▸ hb)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [smul_smul]
  congr 1
  unfold CollisionKernel.B
  rw [hang, hkin _ (norm_nonneg _), mul_right_comm]

/-- If `K.kin` is measurable and `K.ang` is measurable, then `F` is integrable with respect to
`K.collisionMeasure` if and only if `fun x => K.B (x.1.1 - x.1.2) x.2 • F x` is integrable with
respect to `((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d)`. -/
theorem integrable_collisionMeasure_iff (K : CollisionKernel d) (hk : Measurable K.kin)
    (hb : Measurable K.ang) {F : (Vel d × Vel d) × sphere (0 : Vel d) 1 → E} :
    Integrable F K.collisionMeasure ↔ Integrable (fun x => K.B (x.1.1 - x.1.2) x.2 • F x)
      (((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d)) := by
  have hρ : Measurable fun x : (Vel d × Vel d) × sphere (0 : Vel d) 1 =>
      (K.B (x.1.1 - x.1.2) x.2).toNNReal :=
    (K.measurable_B_comp hk hb ((measurable_fst.comp measurable_fst).sub
      (measurable_snd.comp measurable_fst))
      (measurable_subtype_coe.comp measurable_snd)).real_toNNReal
  refine (integrable_withDensity_iff_integrable_smul hρ).trans (integrable_congr
    (ae_of_all _ fun x => ?_))
  simp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (K.B_nonneg _ _)]

end Bochner

/-- Pre/post exchange symmetrizes the product of a collision difference
with any measurable incoming test. -/
theorem integral_collisionPair_sub_mul_eq_half (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang) {P H : Vel d × Vel d → ℝ}
    (hP : Measurable P) (hH : Measurable H)
    (hi : Integrable (fun x => (P (collisionPair x).2 - P (collisionPair x).1) *
      H (collisionPair x).1) K.collisionMeasure) :
    (∫ x, (P (collisionPair x).2 - P (collisionPair x).1) * H (collisionPair x).1
      ∂K.collisionMeasure) =
      (1 / 2 : ℝ) * ∫ x, (P (collisionPair x).2 - P (collisionPair x).1) *
        (H (collisionPair x).1 - H (collisionPair x).2) ∂K.collisionMeasure := by
  let F (p : (Vel d × Vel d) × (Vel d × Vel d)) := (P p.2 - P p.1) * H p.1
  have hF : Measurable F := by unfold F; fun_prop
  have h₁ : Integrable (fun x => F (collisionPair x)) K.collisionMeasure := hi
  have h₂ : Integrable (fun x => F (collisionPair x).swap) K.collisionMeasure :=
    (integrable_comp_collisionPair_iff K hk hb hF.stronglyMeasurable).mp h₁
  have hsum (x : (Vel d × Vel d) × sphere (0 : Vel d) 1) :
      (P (collisionPair x).2 - P (collisionPair x).1) *
        (H (collisionPair x).1 - H (collisionPair x).2) =
        F (collisionPair x) + F (collisionPair x).swap := by
    dsimp only [F, Prod.fst_swap, Prod.snd_swap]
    ring
  simp_rw [hsum]
  rw [integral_add h₁ h₂, ← integral_comp_collisionPair_eq K hk hb hF.stronglyMeasurable]
  change (∫ x, F (collisionPair x) ∂K.collisionMeasure) = _
  ring

end KineticTheory.Boltzmann

-- Generate the equation lemma in its defining module for independent importers.
attribute [local simp] KineticTheory.Boltzmann.collisionPair.eq_1
