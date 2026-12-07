import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorCutoff
import PDEResearchLib.Toolkit.FunctionalAnalysis.TrilinearExtension
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Real

/-! # Weighted-space extension of the singular contribution in AMSY (3.13) -/

open MeasureTheory PDEResLib Metric Filter
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM

/-- The angularly cancelled displacement integrand on velocity functions. -/
def oddCommutatorIntegrandOnFunctions (a : ℝ → ℝ) (f g h : V → ℝ) (x : Z) : ℝ :=
  let v := x.1.1
  let w := x.1.2
  let p := postVel v w x.2
  let t := ⟪v - w, (x.2 : V)⟫ / ‖v - w‖
  let G (y : V) := bracket y ^ (-2 : ℝ) * g y
  a t * ⟪w, p - v⟫ * f w * (G v - G p) * h p

/-- The contribution left by the angular cancellation in (3.10). -/
def oddCommutatorIntegrand (a : ℝ → ℝ) (f g h : S) (x : Z) : ℝ :=
  let v := x.1.1
  let w := x.1.2
  let p := postVel v w x.2
  let t := ⟪v - w, (x.2 : V)⟫ / ‖v - w‖
  let G (y : V) := bracket y ^ (-2 : ℝ) * g y
  a t * ⟪w, p - v⟫ * f w * (G v - G p) * h p

/-- If `a` is measurable, then `oddCommutatorIntegrand a f g h` is measurable. -/
private theorem measurable_oddCommutatorIntegrand {a : ℝ → ℝ} (ha : Measurable a) (f g h : S) :
    Measurable (oddCommutatorIntegrand a f g h) := by
  have hbr : Measurable (fun v : V => bracket v) := continuous_bracket.measurable
  unfold oddCommutatorIntegrand
  dsimp only
  fun_prop

/-- The odd commutator integrand is integrable with a bound in terms of the weighted test norms.
-/
private theorem exists_integrable_oddCommutatorIntegrand {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 1 / 2 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ)
    {a : ℝ → ℝ} (ha : Measurable a) (ha₁ : ∀ y, |a y| ≤ 1) :
    let t := (3 * s - 1) / 2
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f g h : S, Integrable (oddCommutatorIntegrand a f g h) K.collisionMeasure ∧
      ‖∫ x, oddCommutatorIntegrand a f g h x ∂K.collisionMeasure‖ ≤
        B * ‖weightedSchwartzToIntersection (3 + γ + 2 * s) 1 f‖ *
          ‖jH t (γ / 2 + t - 1) g‖ * ‖weightedSchwartzToLp (γ / 2) 2 h‖ := by
  intro t
  obtain ⟨A, hA, hb⟩ := exists_lintegral_odd_commutator_le hK hfwd hk hkin hs₀ hs hγ
  refine ⟨A.toReal, ENNReal.toReal_nonneg, fun f g h => ?_⟩
  have htr := hb (cS f) (cS g) (fun x => by simp) h.continuous.measurable
  simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] at htr
  let F := eLpNorm (fun v => bracket v ^ (3 + γ + 2 * s) * f v) 1 volume +
    eLpNorm (fun v => bracket v * f v) 2 volume
  let G := ‖(WeightedBesselPotentialSpace.ofSchwartz (cS g) :
    WeightedBesselPotentialSpace V ℂ t (γ / 2 + t - 1) 2)‖ₑ
  let H := eLpNorm (fun v => bracket v ^ (γ / 2) * h v) 2 volume
  have hfinF : F ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨weightedSchwartz_eLpNorm_ne_top _ _ _,
    by simpa only [Real.rpow_one] using weightedSchwartz_eLpNorm_ne_top 1 2 f⟩
  have hfin : A * F * G * H ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hA hfinF) (by simp [G])) (weightedSchwartz_eLpNorm_ne_top _ _ _)
  have hnorm : (∫⁻ x, ‖oddCommutatorIntegrand a f g h x‖ₑ ∂K.collisionMeasure) ≤ A * F * G * H := by
    refine le_trans ?_ htr
    refine lintegral_mono fun x => ?_
    let v := x.1.1
    let w := x.1.2
    let p := postVel v w x.2
    let y := ⟪v - w, (x.2 : V)⟫ / ‖v - w‖
    let g₂ (z : V) := bracket z ^ (-2 : ℝ) * g z
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    change ‖a y * ⟪w, p - v⟫ * f w * (g₂ v - g₂ p) * h p‖ ≤
      |⟪w, p - v⟫| * |f w| * |g₂ p - g₂ v| * |h p|
    simp only [Real.norm_eq_abs, abs_mul, abs_sub_comm (g₂ v) (g₂ p)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (abs_nonneg _) (ha₁ y)) (abs_nonneg _)) (abs_nonneg _))
      (abs_nonneg _)
  refine ⟨⟨(measurable_oddCommutatorIntegrand ha f g h).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr (hnorm.trans_lt hfin.lt_top)⟩, ?_⟩
  have hi := ENNReal.toReal_mono hfin ((enorm_integral_le_lintegral_enorm _).trans hnorm)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_enorm] at hi
  rw [norm_weightedSchwartzToIntersection, norm_weightedSchwartzToLp,
    WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ]
  have hFe : F.toReal = (eLpNorm (fun v => bracket v ^ (3 + γ + 2 * s) * f v) 1 volume).toReal +
      (eLpNorm (fun v => bracket v ^ (1 : ℝ) * f v) 2 volume).toReal := by
    unfold F
    rw [ENNReal.toReal_add (weightedSchwartz_eLpNorm_ne_top _ _ _)
      (by simpa only [Real.rpow_one] using weightedSchwartz_eLpNorm_ne_top 1 2 f)]
    simp only [Real.rpow_one]
  simpa only [hFe, G, H, toReal_enorm] using hi

set_option synthInstance.maxHeartbeats 320000 in
set_option maxHeartbeats 3200000 in
/-- Extend the integrable first-difference contribution of (3.13) to the full
spaces. The leading velocity input has the corrected (L^2_1) weight. -/
theorem exists_odd_commutator_weighted_extension {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 1 / 2 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ)
    {a : ℝ → ℝ} (ha : Measurable a) (ha₁ : ∀ y, |a y| ≤ 1) :
    let t := (3 * s - 1) / 2
    let p := 3 + γ + 2 * s
    let q := γ / 2 + t - 1
    ∃ B : ℝ, 0 ≤ B ∧
      ∃ T : weightedLpIntersection V volume p 1 →L[ℝ] Hᵣ t q →L[ℝ] Lp ℝ 2 volume →L[ℝ] ℝ,
        (∀ f g h, ‖T f g h‖ ≤ B * ‖f‖ * ‖g‖ * ‖h‖) ∧
        ∀ f g h : S, T (weightedSchwartzToIntersection p 1 f) (jH t q g)
          (weightedSchwartzToLp (γ / 2) 2 h) =
            ∫ x, oddCommutatorIntegrand a f g h x ∂K.collisionMeasure := by
  intro t p q
  obtain ⟨B, hB, hbound⟩ := exists_integrable_oddCommutatorIntegrand hK hfwd hk hkin
    hs₀ hs hγ ha ha₁
  let J (f g h : S) := ∫ x, oddCommutatorIntegrand a f g h x ∂K.collisionMeasure
  have hI (f g h : S) := (hbound f g h).1
  let L (f g : S) : S →ₗ[ℝ] ℝ :=
    { toFun := J f g
      map_add' := fun h₁ h₂ => by
        change J f g (h₁ + h₂) = J f g h₁ + J f g h₂
        unfold J
        rw [← integral_add (hI f g h₁) (hI f g h₂)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [oddCommutatorIntegrand, add_apply, mul_add]
      map_smul' := fun r h => by
        change J f g (r • h) = r • J f g h
        unfold J
        rw [← integral_smul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [oddCommutatorIntegrand, smul_apply, smul_eq_mul]
        ring }
  let M : S →ₗ[ℝ] S →ₗ[ℝ] S →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ L
    (fun f₁ f₂ g => by
      ext h
      change J (f₁ + f₂) g h = J f₁ g h + J f₂ g h
      unfold J
      rw [← integral_add (hI f₁ g h) (hI f₂ g h)]
      exact integral_congr_ae (ae_of_all _ fun x => by
        simp only [oddCommutatorIntegrand, add_apply]; ring))
    (fun r f g => by
      ext h
      change J (r • f) g h = r • J f g h
      unfold J
      rw [← integral_smul]
      exact integral_congr_ae (ae_of_all _ fun x => by
        simp only [oddCommutatorIntegrand, smul_apply, smul_eq_mul]; ring))
    (fun f g₁ g₂ => by
      ext h
      change J f (g₁ + g₂) h = J f g₁ h + J f g₂ h
      unfold J
      rw [← integral_add (hI f g₁ h) (hI f g₂ h)]
      exact integral_congr_ae (ae_of_all _ fun x => by
        simp only [oddCommutatorIntegrand, add_apply]; ring))
    (fun r f g => by
      ext h
      change J f (r • g) h = r • J f g h
      unfold J
      rw [← integral_smul]
      exact integral_congr_ae (ae_of_all _ fun x => by
        simp only [oddCommutatorIntegrand, smul_apply, smul_eq_mul]; ring))
  refine ⟨B, hB, ?_⟩
  exact exists_extend_trilinear_of_bound M
    (weightedSchwartzToIntersection p 1) (jH t q) (weightedSchwartzToLp (γ / 2) 2)
    (denseRange_weightedSchwartzToIntersection p 1)
    (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ t q)
    (denseRange_weightedSchwartzToLp _ _ (by norm_num)) hB (fun f g h => (hbound f g h).2)

/-- If `x.1.1 ≠ x.1.2`, then `1 - 2 * (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ / ‖x.1.1 - x.1.2‖) ^ 2`
equals `⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖`. -/
private theorem angular_ratio_eq_of_ne (x : Z) (hz : x.1.1 ≠ x.1.2) :
    1 - 2 * (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ / ‖x.1.1 - x.1.2‖) ^ 2 =
      ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖ := by
  let v := x.1.1
  let w := x.1.2
  let p := postVel v w x.2
  let t := ⟪v - w, (x.2 : V)⟫ / ‖v - w‖
  change 1 - 2 * (‖p - v‖ / ‖v - w‖) ^ 2 = t
  have hr : ‖v - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
  have ht := abs_le.mp (abs_inner_div_norm_le_one (v - w) (norm_eq_of_mem_sphere x.2))
  have hsine : Real.sin (Real.arccos t / 2) ^ 2 = (1 - t) / 2 := by
    have hc := Real.cos_two_mul (Real.arccos t / 2)
    rw [show 2 * (Real.arccos t / 2) = Real.arccos t by ring,
      Real.cos_arccos ht.1 ht.2] at hc
    linarith [Real.sin_sq_add_cos_sq (Real.arccos t / 2)]
  have hratio : ‖p - v‖ / ‖v - w‖ = Real.sin (Real.arccos t / 2) := by
    rw [norm_postVel_sub_eq_mul_sin_half _ _ _ (norm_eq_of_mem_sphere x.2)]
    exact mul_div_cancel_left₀ _ hr
  rw [hratio, hsine]
  ring

/-- If `x.1.1 = x.1.2`, then `postVel x.1.1 x.1.2 x.2` equals `x.1.1`. -/
private theorem postVel_eq_of_coincident (x : Z) (hz : x.1.1 = x.1.2) :
    postVel x.1.1 x.1.2 x.2 = x.1.1 := by
  simp [hz, postVel, ← add_smul]
  norm_num

/-- Pass the regular part of (3.1) to the full collision measure. -/
theorem tendsto_integral_regular_commutator_cutoff {K : CollisionKernel 3}
    (hk : Measurable K.kin) (hb : Measurable K.ang) (k : ℝ) (f g h : V → ℝ)
    (hI : Integrable (regularCommutatorIntegrand k f g h) K.collisionMeasure) :
    Tendsto (fun ε => ∫ x, regularCommutatorIntegrand k f g h x
        ∂(K.angularTruncation ε).collisionMeasure)
      (𝓝[>] 0) (𝓝 (∫ x, regularCommutatorIntegrand k f g h x ∂K.collisionMeasure)) := by
  let D (y : (V × V) × (V × V)) :=
    let v := y.1.1
    let w := y.1.2
    let p := y.2.1
    let t := 1 - 2 * (‖p - v‖ / ‖v - w‖) ^ 2
    f w * g v * h p * (bracket p ^ k - bracket v ^ k -
      k * bracket v ^ (k - 2) * Real.cos (Real.arccos t / 2) ^ k * ⟪w, p - v⟫)
  have hD (y : V × V) : D (y, y) = 0 := by simp [D]
  have he (x : Z) : D (collisionPair x) = regularCommutatorIntegrand k f g h x := by
    by_cases hz : x.1.1 = x.1.2
    · simp [D, collisionPair, regularCommutatorIntegrand, postVel_eq_of_coincident x hz]
    · simp only [D, collisionPair, regularCommutatorIntegrand, angular_ratio_eq_of_ne x hz]
  have hDI : Integrable (fun x : Z => D (collisionPair x)) K.collisionMeasure :=
    hI.congr (ae_of_all _ fun x => (he x).symm)
  simpa only [he] using tendsto_integral_collisionPair_angularTruncation K hk hb hD hDI

/-- Coincident incoming velocities have zero collision measure for a positive
kinetic power. -/
theorem ae_ne_velocity_of_kinetic_power {K : CollisionKernel 3} {γ : ℝ}
    (hk : Measurable K.kin) (hb : Measurable K.ang)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) :
    ∀ᵐ x : Z ∂K.collisionMeasure, x.1.1 ≠ x.1.2 := by
  let B (x : Z) := ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)
  have hB : Measurable B :=
    (K.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  apply (ae_withDensity_iff hB).mpr
  refine ae_of_all _ fun x hx he => hx ?_
  simp [B, CollisionKernel.B, he, hkin 0 le_rfl, Real.zero_rpow hγ.ne']

/-- Pass a reconstructed collision-pair integrand to the full measure.
The reconstruction only needs to hold off the coincident velocity set. -/
theorem tendsto_integral_angularTruncation_of_collisionPair_eq {K : CollisionKernel 3} {γ : ℝ}
    (hk : Measurable K.kin) (hb : Measurable K.ang)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ)
    {R : Z → ℝ} {D : (V × V) × (V × V) → ℝ}
    (hD : ∀ y, D (y, y) = 0)
    (he : ∀ x : Z, x.1.1 ≠ x.1.2 → D (collisionPair x) = R x)
    (hI : Integrable R K.collisionMeasure) :
    Tendsto (fun ε => ∫ x, R x ∂(K.angularTruncation ε).collisionMeasure)
      (𝓝[>] 0) (𝓝 (∫ x, R x ∂K.collisionMeasure)) := by
  have hEq : (fun x => D (collisionPair x)) =ᵐ[K.collisionMeasure] R :=
    (ae_ne_velocity_of_kinetic_power hk hb hkin hγ).mono he
  have hDI := hI.congr hEq.symm
  have ht := tendsto_integral_collisionPair_angularTruncation K hk hb hD hDI
  rw [integral_congr_ae hEq] at ht
  apply ht.congr
  intro ε
  exact integral_congr_ae (ae_mono (collisionMeasure_angularTruncation_le K ε) hEq)

/-- The regular part of the cosine-adjusted commutator converges as the cutoff is removed.
At coincident velocities the hard kinetic factor vanishes. -/
theorem tendsto_integral_regular_cosine_commutator_cutoff {K : CollisionKernel 3} {γ : ℝ}
    (hk : Measurable K.kin) (hb : Measurable K.ang)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (k : ℝ) (f g h : V → ℝ)
    (hI : Integrable (regularCosineCommutatorIntegrand k f g h) K.collisionMeasure) :
    Tendsto (fun ε => ∫ x, regularCosineCommutatorIntegrand k f g h x
        ∂(K.angularTruncation ε).collisionMeasure)
      (𝓝[>] 0) (𝓝 (∫ x, regularCosineCommutatorIntegrand k f g h x ∂K.collisionMeasure)) := by
  let R := regularCosineCommutatorIntegrand k f g h
  let D (y : (V × V) × (V × V)) :=
    let v := y.1.1
    let w := y.1.2
    let p := y.2.1
    let t := 1 - 2 * (‖p - v‖ / ‖v - w‖) ^ 2
    let a := Real.cos (Real.arccos t / 2)
    f w * g v * h p * (bracket p ^ k - (bracket v * a) ^ k -
      k * bracket v ^ (k - 2) * a ^ k * ⟪w, p - v⟫)
  have hD (y : V × V) : D (y, y) = 0 := by simp [D]
  refine tendsto_integral_angularTruncation_of_collisionPair_eq hk hb hkin hγ hD ?_ hI
  intro x hx
  simp only [D, collisionPair, regularCosineCommutatorIntegrand,
    regularCommutatorIntegrand, angular_ratio_eq_of_ne x hx]
  ring

/-- The dissipative square in (3.15) on measurable velocity inputs. -/
def cosineCollisionSquare (k : ℝ) (F u : V → ℝ) (x : Z) : ℝ :=
  let t := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
  let p := postVel x.1.1 x.1.2 x.2
  F x.1.2 * (commutatorCosine k t * u p - u x.1.1) ^ 2

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 320000 in
/-- The integrable dissipative square survives removal of the angular cutoff. -/
theorem tendsto_integral_cosineCollisionSquare_cutoff {K : CollisionKernel 3} {γ : ℝ}
    (hk : Measurable K.kin) (hb : Measurable K.ang)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (k : ℝ) (F u : V → ℝ)
    (hI : Integrable (cosineCollisionSquare k F u) K.collisionMeasure) :
    Tendsto (fun ε => ∫ x, cosineCollisionSquare k F u x
        ∂(K.angularTruncation ε).collisionMeasure)
      (𝓝[>] 0) (𝓝 (∫ x, cosineCollisionSquare k F u x ∂K.collisionMeasure)) := by
  let D (y : (V × V) × (V × V)) :=
    let v := y.1.1
    let w := y.1.2
    let p := y.2.1
    let t := 1 - 2 * (‖p - v‖ / ‖v - w‖) ^ 2
    F w * (commutatorCosine k t * u p - u v) ^ 2
  have hD (y : V × V) : D (y, y) = 0 := by
    simp only [D, sub_self, norm_zero, zero_div, zero_pow (by decide : 2 ≠ 0), mul_zero,
      sub_zero, commutatorCosine, Real.arccos_one, Real.cos_zero, Real.one_rpow, one_mul]
  refine tendsto_integral_angularTruncation_of_collisionPair_eq hk hb hkin hγ hD ?_ hI
  intro x hx
  simp only [D, collisionPair, cosineCollisionSquare, angular_ratio_eq_of_ne x hx]

/-- The angular cancellation and cutoff limit of the displacement on integrable
velocity functions. At each positive cutoff both placements are Bochner integrable. -/
theorem tendsto_integral_odd_commutator_cutoff_of_integrable {K : CollisionKernel 3}
    (hk : Measurable K.kin) (hb : Measurable K.ang) (a : ℝ → ℝ) (f g h : V → ℝ) :
    let G (v : V) := bracket v ^ (-2 : ℝ) * g v
    let p (x : Z) := postVel x.1.1 x.1.2 x.2
    let W (x : Z) :=
      a (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖) *
        ⟪x.1.2, p x - x.1.1⟫ * h (p x) * f x.1.2
    Integrable (oddCommutatorIntegrandOnFunctions a f g h) K.collisionMeasure →
    (∀ ε > 0, Integrable (fun x => W x * G x.1.1) (K.angularTruncation ε).collisionMeasure ∧
      Integrable (fun x => W x * G (p x)) (K.angularTruncation ε).collisionMeasure) →
    Tendsto (fun ε => ∫ x, W x * G x.1.1 ∂(K.angularTruncation ε).collisionMeasure)
      (𝓝[>] 0) (𝓝 (∫ x, oddCommutatorIntegrandOnFunctions a f g h x ∂K.collisionMeasure)) := by
  intro G p W hI₀ hraw
  let D (y : (V × V) × (V × V)) :=
    let v := y.1.1
    let w := y.1.2
    let p := y.2.1
    a (1 - 2 * (‖p - v‖ / ‖v - w‖) ^ 2) * ⟪w, p - v⟫ * f w * (G v - G p) * h p
  have hD (y : V × V) : D (y, y) = 0 := by simp [D]
  have he (x : Z) : D (collisionPair x) = oddCommutatorIntegrandOnFunctions a f g h x := by
    let v := x.1.1
    let w := x.1.2
    let p := postVel v w x.2
    let t := ⟪v - w, (x.2 : V)⟫ / ‖v - w‖
    change a (1 - 2 * (‖p - v‖ / ‖v - w‖) ^ 2) * ⟪w, p - v⟫ * f w *
        (G v - G p) * h p =
      a t * ⟪w, p - v⟫ * f w * (G v - G p) * h p
    by_cases hz : x.1.1 = x.1.2
    · have hp : p = v := postVel_eq_of_coincident x hz
      simp [hp]
    · rw [angular_ratio_eq_of_ne x hz]
  have hI : Integrable (fun x : Z => D (collisionPair x)) K.collisionMeasure :=
    hI₀.congr (ae_of_all _ fun x => (he x).symm)
  have hlim := tendsto_integral_collisionPair_angularTruncation K hk hb hD hI
  simp only [he] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  have hIε := hraw ε hε'
  have hc := integral_collision_displacement_eq_integral_difference
    (J := K.angularTruncation ε) hk (K.measurable_angularTruncation_ang hb ε)
    (fun _ y => a y) f G h hIε.1 hIε.2
  refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans hc.symm
  simp only [oddCommutatorIntegrandOnFunctions, G]
  ring

/-- The full first-difference integral is the limit of the signed odd term.
This uses the collision-pair truncation lemma after expressing the angle
through the relative speed and displacement. -/
theorem tendsto_integral_odd_commutator_cutoff {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 1 / 2 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ)
    {a : ℝ → ℝ} (ha : Measurable a) (ha₁ : ∀ y, |a y| ≤ 1) (f g h : S) :
    Tendsto (fun ε => ∫ x : Z,
        let p := postVel x.1.1 x.1.2 x.2
        a (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖) *
          ⟪x.1.2, p - x.1.1⟫ * h p * f x.1.2 * (bracket x.1.1 ^ (-2 : ℝ) * g x.1.1)
        ∂(K.angularTruncation ε).collisionMeasure)
      (𝓝[>] 0) (𝓝 (∫ x, oddCommutatorIntegrand a f g h x ∂K.collisionMeasure)) := by
  obtain ⟨_, _, hbound⟩ := exists_integrable_oddCommutatorIntegrand hK hfwd hk hkin
    hs₀ hs hγ ha ha₁
  refine tendsto_integral_odd_commutator_cutoff_of_integrable hk hK.measurable_ang a f g h
    (hbound f g h).1 ?_
  intro ε hε
  have hIε := integrable_cutoff_weighted_displacement hK hfwd hk hkin hγ hε ha ha₁ f
    (weightedSchwartzCLM (-2) g) h
  simpa only [weightedSchwartzCLM_apply] using hIε

/-- Below the first angular moment threshold, the signed odd term
uses only a weighted first moment and two (L^2) inputs. -/
theorem exists_enorm_integral_mild_odd_commutator_two_inputs_le {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs : s < 1 / 2) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {a : ℝ → ℝ}, Measurable a → (∀ y, |a y| ≤ 1) →
      ∀ (F u h : S),
        ‖∫ x, oddCommutatorIntegrand a F u h x ∂K.collisionMeasure‖ₑ ≤
          A * eLpNorm u 2 volume * eLpNorm h 2 volume *
            eLpNorm (fun w => bracket w ^ (2 + γ) * F w) 1 volume := by
  obtain ⟨A, hA, hb⟩ := exists_lintegral_mild_odd_commutator_le
    (k := 0) hK hfwd hs hγ hγ₁
  refine ⟨A, hA, fun {a} hma ha F u h => ?_⟩
  have hK' := hK.of_order_le hs.le
  have hlim := tendsto_integral_odd_commutator_cutoff hK' hfwd hk hkin
    le_rfl (by norm_num) hγ hma ha F u h
  apply le_of_tendsto hlim.enorm
  let O (x : Z) := a (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖) *
    ⟪x.1.2, postVel x.1.1 x.1.2 x.2 - x.1.1⟫ * h (postVel x.1.1 x.1.2 x.2) *
      F x.1.2 * (bracket x.1.1 ^ (-2 : ℝ) * u x.1.1)
  have hm : Measurable O := by
    let p (x : Z) := postVel x.1.1 x.1.2 x.2
    let v (x : Z) := x.1.1
    let w (x : Z) := x.1.2
    have hp : Measurable p := by unfold p; fun_prop
    have hv : Measurable v := measurable_fst.comp measurable_fst
    have hw : Measurable w := measurable_snd.comp measurable_fst
    have ha' : Measurable fun x : Z =>
        a (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖) := hma.comp (by fun_prop)
    have hbr : Measurable (fun x => bracket (v x) ^ (-2 : ℝ)) :=
      (continuous_bracket_rpow _).measurable.comp hv
    exact ((ha'.mul (hw.inner (hp.sub hv))).mul (h.continuous.measurable.comp hp)).mul
      (F.continuous.measurable.comp hw) |>.mul (hbr.mul (u.continuous.measurable.comp hv))
  refine Eventually.of_forall fun ε => ?_
  change ‖∫ x, O x ∂(K.angularTruncation ε).collisionMeasure‖ₑ ≤ _
  refine (enorm_integral_le_lintegral_enorm _).trans
    ((lintegral_mono' (collisionMeasure_angularTruncation_le K ε) le_rfl).trans ?_)
  rw [lintegral_enorm_collisionMeasure_eq hk hK.measurable_ang hkin hm]
  simpa only [O, zero_sub, Real.rpow_zero, one_mul, mul_assoc] using
    hb ha F.continuous.measurable u.continuous.measurable h.continuous.measurable

/-- The strongly singular tested commutator is the sum of its regular
integral and the signed first-difference term. -/
theorem weak_weight_commutator_eq_regular_add_odd {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 1 / 2 ≤ s) (hs : s < 1) (hγ : 0 < γ) (hk₀ : 0 ≤ k)
    (f g h : S) (hI : Integrable (regularCommutatorIntegrand k f g h) K.collisionMeasure) :
    weakCollision K f g (fun v => bracket v ^ k * h v) -
        weakCollision K f (fun v => bracket v ^ k * g v) h =
      (∫ x, regularCommutatorIntegrand k f g h x ∂K.collisionMeasure) +
        k * ∫ x, oddCommutatorIntegrand (commutatorCosine k) f
          (weightedSchwartzCLM k g) h x ∂K.collisionMeasure := by
  let a := commutatorCosine k
  have ha := measurable_commutatorCosine k
  have ha₁ := abs_commutatorCosine_le_one hk₀
  have hR := tendsto_integral_regular_commutator_cutoff hk hK.measurable_ang k f g h hI
  have hO := tendsto_integral_odd_commutator_cutoff hK hfwd hk hkin hs₀ hs hγ.le
    ha ha₁ f (weightedSchwartzCLM k g) h
  have hC := tendsto_cutoff_weight_commutator (k := k) hK (by linarith) hs hγ hk hkin f g h
  apply tendsto_nhds_unique hC
  refine (hR.add (hO.const_mul k)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  let J := K.angularTruncation ε
  let R := regularCommutatorIntegrand k f g h
  let O (x : Z) :=
    let p := postVel x.1.1 x.1.2 x.2
    a (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖) *
      ⟪x.1.2, p - x.1.1⟫ * h p * f x.1.2 * (bracket x.1.1 ^ (k - 2) * g x.1.1)
  have hG (v : V) : bracket v ^ (-2 : ℝ) * weightedSchwartzCLM k g v =
      bracket v ^ (k - 2) * g v := by
    rw [weightedSchwartzCLM_apply, ← mul_assoc, ← Real.rpow_add (bracket_pos v)]
    congr 2
    ring
  dsimp only
  rw [cutoff_weight_commutator_eq_integral hK hfwd hk hkin hγ.le hε', ← integral_const_mul]
  simp only [hG]
  change (∫ x, R x ∂J.collisionMeasure) + (∫ x, k * O x ∂J.collisionMeasure) = _
  have hOε : Integrable O J.collisionMeasure := by
    have hh := (integrable_cutoff_weighted_displacement hK hfwd hk hkin hγ.le hε' ha ha₁ f
      (weightedSchwartzCLM (k - 2) g) h).1
    simpa only [O, weightedSchwartzCLM_apply] using hh
  have hRε : Integrable R J.collisionMeasure :=
    hI.mono_measure (collisionMeasure_angularTruncation_le K ε)
  rw [← integral_add hRε (hOε.const_mul k)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [R, regularCommutatorIntegrand, O, a, commutatorCosine]
  ring

/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume`. -/
local notation "N[" p "," q "," f "]" => eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume
/-- Local notation for `MemLp (fun v : V => bracket v ^ (p : ℝ) * f v) q volume`. -/
local notation "WN[" p "," q "," f "]" => MemLp (fun v : V => bracket v ^ (p : ℝ) * f v) q volume

end KineticTheory.Boltzmann.AMSY
