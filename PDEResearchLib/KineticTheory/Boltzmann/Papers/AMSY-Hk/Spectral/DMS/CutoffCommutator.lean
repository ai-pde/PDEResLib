import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.AngularLimit
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.CancellationEstimate
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.CutoffIntegrability
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.MixedCancellation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.BoundedPart

/-!
# The Dirichlet form under multiplication by a velocity cutoff

For a real multiplier `χ` with `|χ| ≤ 1` and Lipschitz constant `L`, the linearized Dirichlet
form of `χ g` is controlled by that of `g` and a weighted velocity norm:

  `D(χ g) ≤ A D(g) + B ∫ ⟨v⟩^{γ+2s} g²`,

with `A`, `B` depending on `L` but not on `χ`. This is the estimate behind the stability of the
form domain of `L(µ)` under velocity cutoffs (`CutoffStability`), which AMSY's Prop. 4.3 uses
implicitly (audit issue I5).

The collision difference `Δg` is the sum of two single-particle differences (AMUXY JFA (2012),
§2.2), and `χ` commutes with each of them up to `(χ(v′) - χ(v)) µ^{1/2}(v⋆) g(v)`, whose energy is
an angular moment of order `2s` (`HasAngularTailBound.lintegral_sphere_min_postVelStar_le`)
times `∫ |v - v⋆|^{γ+2s} µ(v⋆) dv⋆ ≲ ⟨v⟩^{γ+2s}`. The single-particle form is bounded by the full
form plus the weighted norm (the mixed-pairing cancellation of AMUXY, which needs forward
support); the full form is bounded by twice the single-particle form.

Forward support is not assumed: the Dirichlet form does not change, up to a factor `2`, when
`b(t)` is replaced by its forward symmetrization `b̃(t) = (b(t) + b(-t)) 1_{t ≥ 0}`, since the
collision difference is symmetric in the incoming velocities and exchanging them reverses the
deviation angle. The tail bound passes to `b̃` with constant `5 C`.

## Main definitions

* `forwardPowerKernel K γ`: kinetic factor `|r|^γ`, angular part `b̃`;
* `cutoffCommutatorEnergy K χ g = ∫ (χ(v′) - χ(v))² µ(v⋆) g(v)² dµ_B`.

## Main results

* `linearizedDirichletForm_le_two_mul_forwardPowerKernel`: the two forms are comparable;
* `hasAngularTailBound_forwardPowerKernel`: the tail bound of `b̃`;
* `exists_particleDirichletForm_le_of_power`: single-particle form by the
  full form plus the weighted norm (forward-supported kernels);
* `exists_linearizedDirichletForm_mul_le`: the cutoff estimate above.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel 3 × Vel 3) × sphere (0 : Vel 3) 1
/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : Vel 3 => Real.sqrt (stdMaxwellian 3 v)

/-! ### The forward symmetrization -/

/-- The forward symmetrization of a kernel with power kinetic factor: `Φ(r) = |r|^γ` and
`b̃(t) = (b(t) + b(-t)) 1_{t ≥ 0}`. -/
def forwardPowerKernel (K : CollisionKernel 3) (γ : ℝ) : CollisionKernel 3 where
  kin r := |r| ^ γ
  ang := (Ici (0 : ℝ)).indicator fun t => K.ang t + K.ang (-t)
  kin_nonneg r := Real.rpow_nonneg (abs_nonneg r) _
  ang_nonneg t :=
    Set.indicator_nonneg (fun t _ => add_nonneg (K.ang_nonneg t) (K.ang_nonneg _)) t

/-- `(forwardPowerKernel K γ).ang t` is bounded above by `K.ang t + K.ang (-t)`. -/
theorem forwardPowerKernel_ang_le (K : CollisionKernel 3) (γ t : ℝ) :
    (forwardPowerKernel K γ).ang t ≤ K.ang t + K.ang (-t) :=
  Set.indicator_le_self' (fun t _ => add_nonneg (K.ang_nonneg t) (K.ang_nonneg _)) t

/-- `K.ang t` is bounded above by `(forwardPowerKernel K γ).ang t + (forwardPowerKernel K γ).ang
(-t)`. -/
theorem ang_le_forwardPowerKernel (K : CollisionKernel 3) (γ t : ℝ) :
    K.ang t ≤ (forwardPowerKernel K γ).ang t + (forwardPowerKernel K γ).ang (-t) := by
  change K.ang t ≤ (Ici (0 : ℝ)).indicator (fun t => K.ang t + K.ang (-t)) t +
    (Ici (0 : ℝ)).indicator (fun t => K.ang t + K.ang (-t)) (-t)
  rcases le_or_gt 0 t with ht | ht
  · rw [indicator_of_mem (mem_Ici.2 ht)]
    linarith [Set.indicator_nonneg (s := Ici (0 : ℝ))
      (fun t _ => add_nonneg (K.ang_nonneg t) (K.ang_nonneg (-t))) (-t), K.ang_nonneg (-t)]
  · rw [indicator_of_notMem (fun h => (not_le.2 ht) (mem_Ici.1 h)),
      indicator_of_mem (mem_Ici.2 (by linarith)), neg_neg]
    linarith [K.ang_nonneg (-t)]

/-- If `K.ang` is measurable, then `(forwardPowerKernel K γ).ang` is measurable. -/
theorem measurable_forwardPowerKernel_ang {K : CollisionKernel 3} (hb : Measurable K.ang)
    (γ : ℝ) : Measurable (forwardPowerKernel K γ).ang :=
  (hb.add (hb.comp measurable_neg)).indicator measurableSet_Ici

/-- `(forwardPowerKernel K γ).kin` is measurable. -/
theorem measurable_forwardPowerKernel_kin (K : CollisionKernel 3) (γ : ℝ) :
    Measurable (forwardPowerKernel K γ).kin :=
  (continuous_abs : Continuous fun r : ℝ => |r|).measurable.pow_const γ

/-- `forwardPowerKernel K γ` is forward supported. -/
theorem isForwardSupported_forwardPowerKernel (K : CollisionKernel 3) (γ : ℝ) :
    IsForwardSupported (forwardPowerKernel K γ) := by
  intro θ hθ
  have hc : Real.cos θ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθ.2, Real.pi_pos])
  change (Ici (0 : ℝ)).indicator (fun t => K.ang t + K.ang (-t)) (Real.cos θ) = 0
  exact indicator_of_notMem (fun h => (not_le.2 hc) (mem_Ici.1 h)) _

/-- **The tail bound of the forward symmetrization**, with constant `5 C`. The reflected half
`b(-cos θ) = b(cos (π - θ))` is a tail of `b` beyond `π/2 > x/2`. -/
theorem hasAngularTailBound_forwardPowerKernel {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hs' : s < 1) :
    HasAngularTailBound (forwardPowerKernel K γ) s (5 * C) := by
  refine ⟨measurable_forwardPowerKernel_ang h.measurable_ang γ, fun x hx => ?_⟩
  have h31 : (3 - 2 : ℕ) = 1 := by norm_num
  let f : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (Real.sin u ^ (3 - 2) * K.ang (Real.cos u))
  have hf : Measurable f := by
    unfold f
    exact (Real.continuous_sin.measurable.pow_const _ |>.mul
      (h.measurable_ang.comp Real.continuous_cos.measurable)).ennreal_ofReal
  have hx2 : x / 2 ∈ Ioc (0 : ℝ) Real.pi := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
  have hpt : ∀ θ ∈ Ioc x Real.pi, ENNReal.ofReal (Real.sin θ ^ (3 - 2) *
      (forwardPowerKernel K γ).ang (Real.cos θ)) ≤
        f θ + (Ioc (x / 2) Real.pi).indicator f (Real.pi - θ) := by
    intro θ hθ
    have hθ0 : 0 < θ := hx.1.trans hθ.1
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le hθ.2
    rcases le_or_gt 0 (Real.cos θ) with hc | hc
    · have hθ2 : θ ≤ Real.pi / 2 := by
        by_contra hθ2
        exact (not_le.2 (Real.cos_neg_of_pi_div_two_lt_of_lt (not_le.1 hθ2)
          (by linarith [hθ.2, Real.pi_pos]))) hc
      have hmem : Real.pi - θ ∈ Ioc (x / 2) Real.pi :=
        ⟨by linarith [hθ.1], by linarith⟩
      change ENNReal.ofReal (Real.sin θ ^ (3 - 2) * (Ici (0 : ℝ)).indicator
        (fun t => K.ang t + K.ang (-t)) (Real.cos θ)) ≤ _
      rw [indicator_of_mem (mem_Ici.2 hc), indicator_of_mem hmem, mul_add,
        ENNReal.ofReal_add (mul_nonneg (pow_nonneg hsin _) (K.ang_nonneg _))
          (mul_nonneg (pow_nonneg hsin _) (K.ang_nonneg _))]
      simp only [f, Real.sin_pi_sub, Real.cos_pi_sub, le_refl]
    · change ENNReal.ofReal (Real.sin θ ^ (3 - 2) * (Ici (0 : ℝ)).indicator
        (fun t => K.ang t + K.ang (-t)) (Real.cos θ)) ≤ _
      rw [indicator_of_notMem (fun h => (not_le.2 hc) (mem_Ici.1 h)), mul_zero,
        ENNReal.ofReal_zero]
      exact bot_le
  have hrefl : ∫⁻ θ in Ioc x Real.pi, (Ioc (x / 2) Real.pi).indicator f (Real.pi - θ) ≤
      C * ENNReal.ofReal ((x / 2) ^ (-2 * s)) := by
    calc ∫⁻ θ in Ioc x Real.pi, (Ioc (x / 2) Real.pi).indicator f (Real.pi - θ)
        ≤ ∫⁻ θ, (Ioc (x / 2) Real.pi).indicator f (Real.pi - θ) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ u, (Ioc (x / 2) Real.pi).indicator f u :=
          (Measure.measurePreserving_sub_left volume Real.pi).lintegral_comp
            (hf.indicator measurableSet_Ioc)
      _ = ∫⁻ u in Ioc (x / 2) Real.pi, f u := lintegral_indicator measurableSet_Ioc _
      _ ≤ C * ENNReal.ofReal ((x / 2) ^ (-2 * s)) := h.lintegral_Ioc_le _ hx2
  have hpow : (x / 2) ^ (-2 * s) ≤ 4 * x ^ (-2 * s) := by
    rw [Real.div_rpow hx.1.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx.1.le _)
    calc (2 : ℝ) ^ (-(-2 * s)) = 2 ^ (2 * s) := by ring_nf
      _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 4 := by norm_num
  calc ∫⁻ θ in Ioc x Real.pi, ENNReal.ofReal (Real.sin θ ^ (3 - 2) *
        (forwardPowerKernel K γ).ang (Real.cos θ))
      ≤ ∫⁻ θ in Ioc x Real.pi, (f θ + (Ioc (x / 2) Real.pi).indicator f (Real.pi - θ)) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = (∫⁻ θ in Ioc x Real.pi, f θ) +
          ∫⁻ θ in Ioc x Real.pi, (Ioc (x / 2) Real.pi).indicator f (Real.pi - θ) :=
        lintegral_add_left hf _
    _ ≤ C * ENNReal.ofReal (x ^ (-2 * s)) + C * ENNReal.ofReal (4 * x ^ (-2 * s)) :=
        add_le_add (h.lintegral_Ioc_le x hx)
          (hrefl.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hpow) _))
    _ = ((5 * C : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (x ^ (-2 * s)) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        push_cast
        rw [ENNReal.ofReal_ofNat]
        ring

/-! ### Comparison of the Dirichlet forms -/

/-- Exchange of the incoming velocities at fixed `σ`. -/
private def swapIncoming : Z → Z := Prod.map Prod.swap id

/-- `swapIncoming` pushes `((volume : Measure (Vel 3)).prod volume).prod (sphereMeasure 3)`
forward to `((volume : Measure (Vel 3)).prod volume).prod (sphereMeasure 3)`. -/
private theorem measurePreserving_swapIncoming :
    MeasurePreserving swapIncoming
      (((volume : Measure (Vel 3)).prod volume).prod (sphereMeasure 3))
      (((volume : Measure (Vel 3)).prod volume).prod (sphereMeasure 3)) :=
  (Measure.measurePreserving_swap (μ := (volume : Measure (Vel 3))) (ν := volume)).prod
    (MeasurePreserving.id (sphereMeasure 3))

/-- Two kernels with the same measurable kinetic factor and `b_J(t) ≤ b_K(t) + b_K(-t)`: on
integrands symmetric in the incoming velocities, `∫ F dµ_J ≤ 2 ∫ F dµ_K`. -/
private theorem lintegral_collisionMeasure_le_two_mul_of_ang_le {K J : CollisionKernel 3}
    (hkin : J.kin = K.kin) (hk : Measurable K.kin) (hbK : Measurable K.ang)
    (hbJ : Measurable J.ang) (hang : ∀ t, J.ang t ≤ K.ang t + K.ang (-t))
    {F : Z → ℝ≥0∞} (hF : Measurable F) (hFs : ∀ x : Z, F (swapIncoming x) = F x) :
    ∫⁻ x, F x ∂J.collisionMeasure ≤ 2 * ∫⁻ x, F x ∂K.collisionMeasure := by
  set μ₀ := ((volume : Measure (Vel 3)).prod (volume : Measure (Vel 3))).prod (sphereMeasure 3)
  let ρ (L : CollisionKernel 3) (x : Z) : ℝ≥0∞ := ENNReal.ofReal (L.B (x.1.1 - x.1.2) x.2)
  have hρ (L : CollisionKernel 3) (hk : Measurable L.kin) (hb : Measurable L.ang) :
      Measurable (ρ L) :=
    (L.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hKm := hρ K hk hbK
  have hJm := hρ J (hkin ▸ hk) hbJ
  have hpt (x : Z) : ρ J x ≤ ρ K x + ρ K (swapIncoming x) := by
    obtain ⟨⟨v, w⟩, σ⟩ := x
    change ENNReal.ofReal (J.B (v - w) σ) ≤
      ENNReal.ofReal (K.B (v - w) σ) + ENNReal.ofReal (K.B (w - v) σ)
    rw [← ENNReal.ofReal_add (K.B_nonneg _ _) (K.B_nonneg _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : ‖w - v‖ = ‖v - w‖ := norm_sub_rev w v
    have e2 : ⟪w - v, (σ : Vel 3)⟫ / ‖w - v‖ = -(⟪v - w, (σ : Vel 3)⟫ / ‖v - w‖) := by
      rw [e1, ← neg_sub v w, inner_neg_left, neg_div]
    unfold CollisionKernel.B
    rw [e2, e1, hkin, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hang _) (K.kin_nonneg _)
  change ∫⁻ x, F x ∂(μ₀.withDensity (ρ J)) ≤ 2 * ∫⁻ x, F x ∂(μ₀.withDensity (ρ K))
  rw [lintegral_withDensity_eq_lintegral_mul _ hJm hF,
    lintegral_withDensity_eq_lintegral_mul _ hKm hF]
  calc ∫⁻ x, (ρ J * F) x ∂μ₀
      ≤ ∫⁻ x, ((ρ K * F) x + (ρ K * F) (swapIncoming x)) ∂μ₀ := by
        refine lintegral_mono fun x => ?_
        simp only [Pi.mul_apply, hFs, ← add_mul]
        exact mul_le_mul_left (hpt x) _
    _ = ∫⁻ x, (ρ K * F) x ∂μ₀ + ∫⁻ x, (ρ K * F) (swapIncoming x) ∂μ₀ :=
        lintegral_add_left (hKm.mul hF) _
    _ = 2 * ∫⁻ x, (ρ K * F) x ∂μ₀ := by
        rw [measurePreserving_swapIncoming.lintegral_comp (hKm.mul hF), two_mul]

/-- `linearizedDifference g (swapIncoming x)` equals `linearizedDifference g x`. -/
private theorem linearizedDifference_swapIncoming (g : Vel 3 → ℝ) (x : Z) :
    linearizedDifference g (swapIncoming x) = linearizedDifference g x := by
  obtain ⟨⟨v, w⟩, σ⟩ := x
  have e1 : postVel w v σ = postVel v w σ := by
    simp only [postVel, add_comm w v, norm_sub_rev w v]
  have e2 : postVelStar w v σ = postVelStar v w σ := by
    simp only [postVelStar, add_comm w v, norm_sub_rev w v]
  simp only [linearizedDifference, collisionPair, swapIncoming, Prod.map, Prod.swap, id, e1, e2]
  ring

/-- If `g` is measurable, then `linearizedDifference g` is measurable. -/
private theorem measurable_linearizedDifference {g : Vel 3 → ℝ} (hg : Measurable g) :
    Measurable (linearizedDifference g) := by
  have hP := (continuous_collisionPair (d := 3)).measurable
  have hT := measurable_perturbationTest hg
  unfold linearizedDifference
  exact ((hT.comp (measurable_snd.comp hP)).add (hT.comp (measurable_swap.comp
    (measurable_snd.comp hP)))).sub ((hT.comp (measurable_fst.comp hP)).add
      (hT.comp (measurable_swap.comp (measurable_fst.comp hP))))

/-- **Comparison with the forward symmetrization**: `D_K ≤ 2 D_{K̃}` and `D_{K̃} ≤ 2 D_K`. -/
theorem linearizedDirichletForm_le_two_mul_forwardPowerKernel {K : CollisionKernel 3} {γ : ℝ}
    (hb : Measurable K.ang) (hk : ∀ r > 0, K.kin r = r ^ γ) {g : Vel 3 → ℝ}
    (hg : Measurable g) :
    linearizedDirichletForm K g ≤ 2 * linearizedDirichletForm (forwardPowerKernel K γ) g ∧
      linearizedDirichletForm (forwardPowerKernel K γ) g ≤ 2 * linearizedDirichletForm K g := by
  let K' : CollisionKernel 3 := ⟨fun r => |r| ^ γ, K.ang,
    fun r => Real.rpow_nonneg (abs_nonneg r) _, K.ang_nonneg⟩
  have he : K.collisionMeasure = K'.collisionMeasure :=
    collisionMeasure_congr_kin_of_pos (fun r hr => (hk r hr).trans (by simp [K', abs_of_pos hr]))
      rfl
  have hkM : Measurable K'.kin := by unfold K'; fun_prop
  let F : Z → ℝ≥0∞ := fun x => ENNReal.ofReal (linearizedDifference g x ^ 2)
  have hF : Measurable F := ((measurable_linearizedDifference hg).pow_const 2).ennreal_ofReal
  have hFs (x : Z) : F (swapIncoming x) = F x := by
    simp only [F, linearizedDifference_swapIncoming]
  have hbJ := measurable_forwardPowerKernel_ang hb γ
  have h1 := lintegral_collisionMeasure_le_two_mul_of_ang_le (K := forwardPowerKernel K γ)
    (J := K') rfl hkM hbJ hb (ang_le_forwardPowerKernel K γ) hF hFs
  have h2 := lintegral_collisionMeasure_le_two_mul_of_ang_le (K := K')
    (J := forwardPowerKernel K γ) rfl hkM hb hbJ (forwardPowerKernel_ang_le K γ) hF hFs
  unfold linearizedDirichletForm
  rw [he]
  constructor
  · calc (1 / 4 : ℝ≥0∞) * ∫⁻ x, F x ∂K'.collisionMeasure
        ≤ (1 / 4 : ℝ≥0∞) * (2 * ∫⁻ x, F x ∂(forwardPowerKernel K γ).collisionMeasure) :=
          mul_le_mul_right h1 _
      _ = _ := by ring
  · calc (1 / 4 : ℝ≥0∞) * ∫⁻ x, F x ∂(forwardPowerKernel K γ).collisionMeasure
        ≤ (1 / 4 : ℝ≥0∞) * (2 * ∫⁻ x, F x ∂K'.collisionMeasure) := mul_le_mul_right h2 _
      _ = _ := by ring

/-! ### The single-particle form -/

/-- **The single-particle form is controlled by the full form** plus the weighted norm of order
`γ + 2s` (AMUXY JFA (2012), (2.13) and Lemma 2.15), for forward-supported kernels with the power
kinetic factor. The angular tail bound gives the finite mass away from grazing. -/
theorem exists_particleDirichletForm_le_of_power
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : -3 < γ)
    (hf : IsForwardSupported K) (hk : K.kin = fun r => |r| ^ γ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {g : Vel 3 → ℝ}, Measurable g →
      particleDirichletForm K g ≤ linearizedDirichletForm K g +
        B * weightedVelocityEnergy (γ + 2 * s) g := by
  have hkM : Measurable K.kin := hk ▸ (by fun_prop)
  have hkE (r : ℝ) (hr : 0 ≤ r) : K.kin r = r ^ γ := by simp only [hk, abs_of_nonneg hr]
  have hγs : -((3 : ℕ) : ℝ) < γ + 2 * s := by push_cast; linarith
  have hmass (ε : ℝ) (hε : 0 < ε) : (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ ^ (3 - 2 : ℕ) * K.ang (Real.cos θ))) ≠ ⊤ := by
    rcases le_or_gt ε Real.pi with hε' | hε'
    · exact ne_top_of_le_ne_top (by finiteness) (h.lintegral_Ioc_le ε ⟨hε, hε'⟩)
    · rw [Ioc_eq_empty (not_lt.2 hε'.le), Measure.restrict_empty, lintegral_zero_measure]
      exact ENNReal.zero_ne_top
  obtain ⟨E, hE, hev⟩ := h.exists_lintegral_abs_evenMixedGaussianRemainder_le
    hf (by decide) hs₀ hs hγs hkM hkE
  obtain ⟨L, hL, hcancel⟩ := h.exists_enorm_mixedCancellation_le hs₀ hs
    (by simpa only [Nat.cast_ofNat] using hγ)
  refine ⟨E + L + 1, by finiteness, fun {g} hg => ?_⟩
  let W := weightedVelocityEnergy (γ + 2 * s) g
  by_cases hW : W = ⊤
  · change _ ≤ _ + _ * W
    rw [hW, ENNReal.mul_top (by positivity), add_top]
    exact le_top
  have hWγ : weightedVelocityEnergy γ g ≠ ⊤ := ne_top_of_le_ne_top hW (lintegral_mono fun v =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (bracket_rpow_mono (by linarith)) (sq_nonneg _)))
  let R (x : Z) := evenMixedGaussianRemainder (collisionPair x) *
    (g (postVel x.1.1 x.1.2 x.2) * g x.1.2)
  have hEven : Measurable (evenMixedGaussianRemainder (d := 3)) := by
    unfold evenMixedGaussianRemainder
    simp_rw [stdMaxwellian_def]
    fun_prop
  have hp := (continuous_collisionPair (d := 3)).measurable
  have hpost : Measurable (fun x : Z => postVel x.1.1 x.1.2 x.2) :=
    measurable_fst.comp (measurable_snd.comp hp)
  have hpre : Measurable (fun x : Z => x.1.2) := measurable_snd.comp measurable_fst
  have hR : Measurable R := (hEven.comp hp).mul ((hg.comp hpost).mul (hg.comp hpre))
  have hRest (x : Z) : ‖R x‖ₑ =
      ENNReal.ofReal (|evenMixedGaussianRemainder (collisionPair x)| *
        |g (postVel x.1.1 x.1.2 x.2) * g x.1.2|) := by
    rw [← ofReal_norm, Real.norm_eq_abs]
    dsimp only [R]
    rw [abs_mul]
  apply particleDirichletForm_le_of_angularTruncation_le K hkM h.measurable_ang hg
  intro ε hε
  let J := K.angularTruncation ε
  have hJK : J.collisionMeasure ≤ K.collisionMeasure :=
    collisionMeasure_angularTruncation_le K ε
  have hJb : Measurable J.ang := K.measurable_angularTruncation_ang h.measurable_ang ε
  have hRcut : (∫⁻ x : Z, ‖R x‖ₑ ∂J.collisionMeasure) ≤ E * W := by
    simp_rw [hRest]
    exact (lintegral_mono' hJK le_rfl).trans (hev hg)
  have hRI : Integrable R J.collisionMeasure :=
    ⟨hR.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr
      (hRcut.trans_lt (ENNReal.mul_lt_top hE.lt_top (lt_top_iff_ne_top.mpr hW)))⟩
  have hd : 2 ≤ (3 : ℕ) := by decide
  obtain ⟨hLi, hGi, hFi⟩ := h.integrable_mixed_gain_loss_angularTruncation hd
    (by simpa only [Nat.cast_ofNat] using hγ) hkM hkE hε hg hWγ
  have hPi := integrable_referenceMixedGain_angularTruncation hd
    (by simpa only [Nat.cast_ofNat] using hγ) hkM
    (fun r hr => hkE r hr.le) h.measurable_ang hf hε (hmass ε hε) hg hWγ
  have hsplit := symmetricPerturbationPairing_mixed_eq_even_add_cancellation hd hf
    h.measurable_ang hε.le (φ := fun r => r ^ γ) (by fun_prop) hkM hkE hg hLi hGi hPi hRI
  have hbnd : ENNReal.ofReal (symmetricPerturbationPairing J g q g) ≤ (E + L) * W := by
    refine (le_trans ?_ (b := ‖symmetricPerturbationPairing J g q g‖ₑ)) ?_
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    rw [hsplit, add_mul]
    exact (enorm_add_le _ _).trans (add_le_add
      ((enorm_integral_le_lintegral_enorm _).trans hRcut) (hcancel ε hε.le hg))
  refine (particleDirichletForm_le_linearizedDirichletForm_add_of_mixed_le J hkM hJb
    hg hFi hbnd).trans (add_le_add ?_ (mul_le_mul_left le_self_add W))
  unfold linearizedDirichletForm
  exact mul_le_mul_right (lintegral_mono' hJK le_rfl) _

/-! ### The cutoff commutator -/

/-- The energy `∫ (χ(v′) - χ(v))² µ(v⋆) g(v)² dµ_B` of the commutator of a multiplier `χ` with
the single-particle difference. -/
def cutoffCommutatorEnergy (K : CollisionKernel 3) (χ g : Vel 3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Z, ENNReal.ofReal ((χ (postVel x.1.1 x.1.2 x.2) - χ x.1.1) ^ 2 *
    (stdMaxwellian 3 x.1.2 * g x.1.1 ^ 2)) ∂K.collisionMeasure

/-- The single-particle form of `χ g`: `P(χ g) ≤ 2 P(g) + ∫ (χ(v′) - χ(v))² µ(v⋆) g(v)²`. -/
theorem particleDirichletForm_mul_le (K : CollisionKernel 3) {χ g : Vel 3 → ℝ}
    (hg : Measurable g) (hχ1 : ∀ v, |χ v| ≤ 1) :
    particleDirichletForm K (fun v => χ v * g v) ≤
      2 * particleDirichletForm K g + cutoffCommutatorEnergy K χ g := by
  have hP := (continuous_collisionPair (d := 3)).measurable
  let A (x : Z) := ENNReal.ofReal (particleTestDifference g (collisionPair x) ^ 2)
  let E (x : Z) := ENNReal.ofReal ((χ (postVel x.1.1 x.1.2 x.2) - χ x.1.1) ^ 2 *
    (stdMaxwellian 3 x.1.2 * g x.1.1 ^ 2))
  have hA : Measurable A :=
    (((measurable_particleTestDifference hg).comp hP).pow_const 2).ennreal_ofReal
  have hpt (x : Z) : ENNReal.ofReal (particleTestDifference (fun v => χ v * g v)
      (collisionPair x) ^ 2) ≤ 2 * A x + 2 * E x := by
    obtain ⟨⟨v, w⟩, σ⟩ := x
    set v' := postVel v w σ
    set w' := postVelStar v w σ
    have hid : particleTestDifference (fun v => χ v * g v) (collisionPair ((v, w), σ)) =
        χ v' * particleTestDifference g (collisionPair ((v, w), σ)) +
          (χ v' - χ v) * (q w * g v) := by
      simp only [particleTestDifference, perturbationTest, collisionPair]
      ring
    have hq : q w ^ 2 = stdMaxwellian 3 w := Real.sq_sqrt (stdMaxwellian_pos _).le
    have hχ2 : χ v' ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]
      exact hχ1 v'
    set P := particleTestDifference g (collisionPair ((v, w), σ))
    have hreal : (χ v' * P + (χ v' - χ v) * (q w * g v)) ^ 2 ≤
        2 * P ^ 2 + 2 * ((χ v' - χ v) ^ 2 * (stdMaxwellian 3 w * g v ^ 2)) := by
      have h1 : (χ v' * P + (χ v' - χ v) * (q w * g v)) ^ 2 ≤
          2 * (χ v' ^ 2 * P ^ 2) + 2 * ((χ v' - χ v) ^ 2 * (q w ^ 2 * g v ^ 2)) := by
        nlinarith [sq_nonneg (χ v' * P - (χ v' - χ v) * (q w * g v))]
      have h2 : χ v' ^ 2 * P ^ 2 ≤ P ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hχ2
      rw [hq] at h1
      linarith
    rw [hid]
    calc ENNReal.ofReal ((χ v' * P + (χ v' - χ v) * (q w * g v)) ^ 2)
        ≤ ENNReal.ofReal (2 * P ^ 2 + 2 * ((χ v' - χ v) ^ 2 *
            (stdMaxwellian 3 w * g v ^ 2))) := ENNReal.ofReal_le_ofReal hreal
      _ = 2 * A ((v, w), σ) + 2 * E ((v, w), σ) := by
          rw [ENNReal.ofReal_add (by positivity) (mul_nonneg zero_le_two (mul_nonneg
              (sq_nonneg _) (mul_nonneg (stdMaxwellian_pos _).le (sq_nonneg _)))),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat]
  have hhalf : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
    rw [one_div, ENNReal.inv_mul_cancel] <;> norm_num
  unfold particleDirichletForm cutoffCommutatorEnergy
  calc (1 / 2 : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (particleTestDifference (fun v => χ v * g v)
        (collisionPair x) ^ 2) ∂K.collisionMeasure
      ≤ (1 / 2 : ℝ≥0∞) * ∫⁻ x, (2 * A x + 2 * E x) ∂K.collisionMeasure :=
        mul_le_mul_right (lintegral_mono hpt) _
    _ = (1 / 2 : ℝ≥0∞) * 2 * ∫⁻ x, A x ∂K.collisionMeasure +
          (1 / 2 : ℝ≥0∞) * 2 * ∫⁻ x, E x ∂K.collisionMeasure := by
        rw [lintegral_add_left (hA.const_mul 2), lintegral_const_mul' _ _ (by norm_num),
          lintegral_const_mul' _ _ (by norm_num), mul_add, mul_assoc, mul_assoc]
    _ = 2 * ((1 / 2 : ℝ≥0∞) * ∫⁻ x, A x ∂K.collisionMeasure) +
          ∫⁻ x, E x ∂K.collisionMeasure := by
        rw [hhalf, one_mul, one_mul, ← mul_assoc, mul_comm 2, hhalf, one_mul]

/-- If `0 ≤ t` and `0 < b`, then `t ^ a * t ^ b` is bounded above by `t ^ (a + b)`. -/
private theorem rpow_mul_rpow_le_rpow_add {t a b : ℝ} (ht : 0 ≤ t) (hb : 0 < b) :
    t ^ a * t ^ b ≤ t ^ (a + b) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [Real.zero_rpow hb.ne', mul_zero]
    exact Real.rpow_nonneg le_rfl _
  · rw [Real.rpow_add ht]

/-- The norm of `postVel v w σ - v` equals the norm of `postVelStar (v - w) 0 σ`. -/
private theorem norm_postVel_sub (v w σ : Vel 3) :
    ‖postVel v w σ - v‖ = ‖postVelStar (v - w) 0 σ‖ := by
  have : postVel v w σ - v = -postVelStar (v - w) 0 σ := by
    simp only [postVel, postVelStar, sub_zero, add_zero]
    module
  rw [this, norm_neg]

/-- **The commutator energy** is a weighted velocity norm: for `|χ| ≤ 1` with Lipschitz
constant `L`, `∫ (χ(v′) - χ(v))² µ(v⋆) g(v)² dµ_B ≤ B ∫ ⟨v⟩^{γ+2s} g²`. The angular moment of
`min(|v′ - v|², (2/L)²)` is `≲ |v - v⋆|^{2s}`, and `∫ |v - v⋆|^{γ+2s} µ(v⋆) dv⋆ ≲ ⟨v⟩^{γ+2s}`. -/
theorem exists_cutoffCommutatorEnergy_le {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1)
    (hγs : -3 < γ + 2 * s) (hk : K.kin = fun r => |r| ^ γ) {L : ℝ} (hL : 0 < L) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {χ g : Vel 3 → ℝ}, Measurable χ → Measurable g →
      (∀ v, |χ v| ≤ 1) → (∀ v w, |χ v - χ w| ≤ L * ‖v - w‖) →
      cutoffCommutatorEnergy K χ g ≤ B * weightedVelocityEnergy (γ + 2 * s) g := by
  set p := γ + 2 * s
  obtain ⟨Cμ, hCμ, hconv⟩ := exists_lintegral_norm_sub_rpow_mul_stdMaxwellian_le (d := 3) p
    (by push_cast; linarith)
  set r := 2 / L with hr_def
  have hr : 0 < r := by positivity
  set A := angularMomentConst 3 s
  have hA : 0 ≤ A := angularMomentConst_nonneg hs'
  set κ : ℝ≥0∞ := C * ENNReal.ofReal (L ^ 2 * (A * r ^ (2 - 2 * s))) with hκ
  refine ⟨κ * Cμ, by finiteness, fun {χ g} hχ hg hχ1 hχL => ?_⟩
  have hkM : Measurable K.kin := hk ▸ (by fun_prop)
  have hμ : Continuous (stdMaxwellian 3) := continuous_maxwellian (ρ := 1) (u := 0) (θ := 1)
  have hF : Measurable fun x : Z => ENNReal.ofReal ((χ (postVel x.1.1 x.1.2 x.2) - χ x.1.1) ^ 2 *
      (stdMaxwellian 3 x.1.2 * g x.1.1 ^ 2)) := by
    have hpost : Measurable fun x : Z => postVel x.1.1 x.1.2 x.2 :=
      (Continuous.postVel (by fun_prop) (by fun_prop) (by fun_prop)).measurable
    exact ((((hχ.comp hpost).sub (hχ.comp (measurable_fst.comp measurable_fst))).pow_const 2).mul
      ((hμ.measurable.comp (measurable_snd.comp measurable_fst)).mul
        ((hg.comp (measurable_fst.comp measurable_fst)).pow_const 2))).ennreal_ofReal
  -- the angular integral at fixed velocities
  have hσ (v w : Vel 3) : ∫⁻ σ, ENNReal.ofReal (K.B (v - w) σ) *
      ENNReal.ofReal ((χ (postVel v w σ) - χ v) ^ 2 * (stdMaxwellian 3 w * g v ^ 2))
        ∂sphereMeasure 3 ≤
      κ * (ENNReal.ofReal (g v ^ 2) * ENNReal.ofReal (‖w - v‖ ^ p * stdMaxwellian 3 w)) := by
    set z := v - w
    set m := stdMaxwellian 3 w * g v ^ 2 with hm_def
    have hm : 0 ≤ m := mul_nonneg (stdMaxwellian_pos _).le (sq_nonneg _)
    have hpt (σ : sphere (0 : Vel 3) 1) : ENNReal.ofReal (K.B z σ) *
        ENNReal.ofReal ((χ (postVel v w σ) - χ v) ^ 2 * m) ≤
          ENNReal.ofReal (L ^ 2 * (‖z‖ ^ γ * m)) *
            ENNReal.ofReal (K.ang (⟪z, (σ : Vel 3)⟫ / ‖z‖) *
              min (‖postVelStar z 0 σ‖ ^ 2) (r ^ 2)) := by
      have hd : |χ (postVel v w σ) - χ v| ≤ L * ‖postVelStar z 0 σ‖ := by
        rw [← norm_postVel_sub]; exact hχL _ _
      have hd2 : |χ (postVel v w σ) - χ v| ≤ L * r := by
        rw [hr_def, mul_div_cancel₀ _ hL.ne']
        exact (abs_sub _ _).trans (by linarith [hχ1 (postVel v w σ), hχ1 v])
      have hsq : (χ (postVel v w σ) - χ v) ^ 2 ≤
          L ^ 2 * min (‖postVelStar z 0 σ‖ ^ 2) (r ^ 2) := by
        rw [mul_min_of_nonneg _ _ (sq_nonneg L), le_min_iff, ← mul_pow, ← mul_pow, ← sq_abs]
        exact ⟨pow_le_pow_left₀ (abs_nonneg _) hd 2, pow_le_pow_left₀ (abs_nonneg _) hd2 2⟩
      have hB : K.B z σ = ‖z‖ ^ γ * K.ang (⟪z, (σ : Vel 3)⟫ / ‖z‖) := by
        simp only [CollisionKernel.B, hk, abs_norm]
      have hang := K.ang_nonneg (⟪z, (σ : Vel 3)⟫ / ‖z‖)
      have hzγ : 0 ≤ ‖z‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
      rw [← ENNReal.ofReal_mul (K.B_nonneg _ _), ← ENNReal.ofReal_mul (by positivity), hB]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖z‖ ^ γ * K.ang (⟪z, (σ : Vel 3)⟫ / ‖z‖) * ((χ (postVel v w σ) - χ v) ^ 2 * m)
          ≤ ‖z‖ ^ γ * K.ang (⟪z, (σ : Vel 3)⟫ / ‖z‖) *
              (L ^ 2 * min (‖postVelStar z 0 σ‖ ^ 2) (r ^ 2) * m) := by
            gcongr
        _ = _ := by ring
    have hmom := h.lintegral_sphere_min_postVelStar_le (by norm_num) hs' z hr
    calc ∫⁻ σ, ENNReal.ofReal (K.B z σ) *
          ENNReal.ofReal ((χ (postVel v w σ) - χ v) ^ 2 * m) ∂sphereMeasure 3
        ≤ ∫⁻ σ, ENNReal.ofReal (L ^ 2 * (‖z‖ ^ γ * m)) *
            ENNReal.ofReal (K.ang (⟪z, (σ : Vel 3)⟫ / ‖z‖) *
              min (‖postVelStar z 0 σ‖ ^ 2) (r ^ 2)) ∂sphereMeasure 3 := lintegral_mono hpt
      _ = ENNReal.ofReal (L ^ 2 * (‖z‖ ^ γ * m)) *
            ∫⁻ σ, ENNReal.ofReal (K.ang (⟪z, (σ : Vel 3)⟫ / ‖z‖) *
              min (‖postVelStar z 0 σ‖ ^ 2) (r ^ 2)) ∂sphereMeasure 3 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (L ^ 2 * (‖z‖ ^ γ * m)) *
            (C * ENNReal.ofReal (A * r ^ (2 - 2 * s) * ‖z‖ ^ (2 * s))) :=
          mul_le_mul_right hmom _
      _ ≤ κ * (ENNReal.ofReal (g v ^ 2) * ENNReal.ofReal (‖w - v‖ ^ p * stdMaxwellian 3 w)) := by
          have hz : ‖w - v‖ = ‖z‖ := norm_sub_rev w v
          have hzs : ‖z‖ ^ γ * ‖z‖ ^ (2 * s) ≤ ‖z‖ ^ p :=
            rpow_mul_rpow_le_rpow_add (norm_nonneg _) (by positivity)
          have hrs : 0 ≤ r ^ (2 - 2 * s) := Real.rpow_nonneg hr.le _
          have hμw := (stdMaxwellian_pos w).le
          have hzγ : 0 ≤ ‖z‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
          have hz2 : 0 ≤ ‖z‖ ^ (2 * s) := Real.rpow_nonneg (norm_nonneg _) _
          have hzp : 0 ≤ ‖z‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
          have e1 : ENNReal.ofReal (L ^ 2 * (‖z‖ ^ γ * m)) *
              (C * ENNReal.ofReal (A * r ^ (2 - 2 * s) * ‖z‖ ^ (2 * s))) =
              C * ENNReal.ofReal (L ^ 2 * (‖z‖ ^ γ * m) *
                (A * r ^ (2 - 2 * s) * ‖z‖ ^ (2 * s))) := by
            rw [mul_left_comm,
              ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg L) (mul_nonneg hzγ hm))]
          have e2 : κ * (ENNReal.ofReal (g v ^ 2) *
              ENNReal.ofReal (‖w - v‖ ^ p * stdMaxwellian 3 w)) =
              C * ENNReal.ofReal (L ^ 2 * (A * r ^ (2 - 2 * s)) *
                (g v ^ 2 * (‖z‖ ^ p * stdMaxwellian 3 w))) := by
            rw [hκ, hz, mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
              ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg L) (mul_nonneg hA hrs))]
          rw [e1, e2]
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          calc L ^ 2 * (‖z‖ ^ γ * m) * (A * r ^ (2 - 2 * s) * ‖z‖ ^ (2 * s))
              = L ^ 2 * (A * r ^ (2 - 2 * s)) *
                  (g v ^ 2 * ((‖z‖ ^ γ * ‖z‖ ^ (2 * s)) * stdMaxwellian 3 w)) := by
                rw [hm_def]; ring
            _ ≤ L ^ 2 * (A * r ^ (2 - 2 * s)) * (g v ^ 2 * (‖z‖ ^ p * stdMaxwellian 3 w)) := by
                gcongr
  unfold cutoffCommutatorEnergy
  rw [lintegral_collisionMeasure_eq_iterated hkM h.measurable_ang hF]
  calc ∫⁻ v, ∫⁻ w, ∫⁻ σ, ENNReal.ofReal (K.B (v - w) σ) *
        ENNReal.ofReal ((χ (postVel v w σ) - χ v) ^ 2 * (stdMaxwellian 3 w * g v ^ 2))
          ∂sphereMeasure 3
      ≤ ∫⁻ v, ∫⁻ w, κ * (ENNReal.ofReal (g v ^ 2) *
          ENNReal.ofReal (‖w - v‖ ^ p * stdMaxwellian 3 w)) :=
        lintegral_mono fun v => lintegral_mono fun w => hσ v w
    _ = ∫⁻ v, κ * ENNReal.ofReal (g v ^ 2) *
          ∫⁻ w, ENNReal.ofReal (‖w - v‖ ^ p * stdMaxwellian 3 w) := by
        refine lintegral_congr fun v => ?_
        rw [← lintegral_const_mul' _ _ (by finiteness)]
        simp only [mul_assoc]
    _ ≤ ∫⁻ v, κ * ENNReal.ofReal (g v ^ 2) * (Cμ * ENNReal.ofReal (bracket v ^ p)) :=
        lintegral_mono fun v => mul_le_mul_right (hconv v) _
    _ = κ * Cμ * weightedVelocityEnergy p g := by
        unfold weightedVelocityEnergy
        rw [← lintegral_const_mul' _ _ (by finiteness)]
        refine lintegral_congr fun v => ?_
        rw [mul_comm (bracket v ^ p), ENNReal.ofReal_mul (sq_nonneg _)]
        ring

/-! ### The cutoff estimate -/

/-- **The Dirichlet form under a velocity cutoff.** For `|χ| ≤ 1` with Lipschitz constant `L`,
`D(χ g) ≤ A D(g) + B ∫ ⟨v⟩^{γ+2s} g²`, uniformly in `χ`. Only the angular tail bound and the
power kinetic factor are used; forward support is not assumed. -/
theorem exists_linearizedDirichletForm_mul_le {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1) (hγ : -3 < γ)
    (hk : ∀ r > 0, K.kin r = r ^ γ) {L : ℝ} (hL : 0 < L) :
    ∃ A B : ℝ≥0∞, A ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ {χ g : Vel 3 → ℝ}, Measurable χ → Measurable g →
      (∀ v, |χ v| ≤ 1) → (∀ v w, |χ v - χ w| ≤ L * ‖v - w‖) →
      linearizedDirichletForm K (fun v => χ v * g v) ≤
        A * linearizedDirichletForm K g + B * weightedVelocityEnergy (γ + 2 * s) g := by
  set J := forwardPowerKernel K γ
  have hJ : HasAngularTailBound J s (5 * C) := hasAngularTailBound_forwardPowerKernel h hs'
  obtain ⟨B₁, hB₁, hpart⟩ := exists_particleDirichletForm_le_of_power hJ hs.le hs' hγ
    (isForwardSupported_forwardPowerKernel K γ) rfl
  obtain ⟨B₂, hB₂, hcomm⟩ := exists_cutoffCommutatorEnergy_le hJ hs hs' (by linarith) rfl hL
  refine ⟨16, 8 * B₁ + 4 * B₂, by norm_num, by finiteness, fun {χ g} hχ hg hχ1 hχL => ?_⟩
  have hχg : Measurable fun v => χ v * g v := hχ.mul hg
  have h1 := (linearizedDirichletForm_le_two_mul_forwardPowerKernel h.measurable_ang hk hχg).1
  have h2 := (linearizedDirichletForm_le_two_mul_forwardPowerKernel h.measurable_ang hk hg).2
  have h3 := linearizedDirichletForm_le_two_mul_particleDirichletForm J
    (measurable_forwardPowerKernel_kin K γ) hJ.measurable_ang hχg
  have h4 := particleDirichletForm_mul_le J hg hχ1
  have h5 := hpart hg
  have h6 := hcomm hχ hg hχ1 hχL
  set W := weightedVelocityEnergy (γ + 2 * s) g
  calc linearizedDirichletForm K (fun v => χ v * g v)
      ≤ 2 * (2 * (2 * (linearizedDirichletForm J g + B₁ * W) + B₂ * W)) := by
        refine h1.trans (mul_le_mul_right (h3.trans (mul_le_mul_right (h4.trans ?_) _)) _)
        exact add_le_add (mul_le_mul_right h5 _) h6
    _ ≤ 2 * (2 * (2 * (2 * linearizedDirichletForm K g + B₁ * W) + B₂ * W)) := by
        gcongr
    _ = 16 * linearizedDirichletForm K g + (8 * B₁ + 4 * B₂) * W := by ring

end KineticTheory.Boltzmann.AMSY
