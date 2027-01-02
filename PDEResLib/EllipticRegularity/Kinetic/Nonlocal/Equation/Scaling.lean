import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Equation.Subsolutions
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Geometry.Scaling
import PDEResLib.Toolkit.Calculus.Cutoffs.SmoothCutoffGlobalExtension

/-!
# Scaling of jump kernels and subsolutions

## Main definitions

* `scaledKernel s z r K`: the kernel `r^{d+2s} K(z ∘ δ_r y, r w)`.

## Main results

* `velocityNorm_comp_scaleMap_le`, `velocityNorm_le_comp_scaleMap`: the norms in the new variables.
* `jumpOperator_scaledKernel`, `jumpForm_scaledKernel`: the operator and the form.
* `IsJumpKernel.scaledKernel`: the assumptions are preserved, on a larger ball of velocities.
* `IsJumpSub.comp_scaleMap`: subsolutions are mapped to subsolutions.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal ContDiff Convolution

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s lam Lam R : ℝ} {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ}
  {U V : Set (Phase d)} {f h F φ ψ χ : Phase d → ℝ} {z : Phase d} {r : ℝ}

/-- The kernel in the new variables. -/
def scaledKernel (s : ℝ) (z : Phase d) (r : ℝ) (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Phase d) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  r ^ (d + 2 * s) * K (scaleMap s z r y) (r • w)

/-! ### Change of variables -/

/-- The exponent `2s + 2d(1 + s)` of the Jacobian. -/
private abbrev homDim (d : ℕ) (s : ℝ) : ℝ := 2 * s + 2 * d * (1 + s)

/-- The scaling is a measurable embedding. -/
private theorem measurableEmbedding_scaleMap (z : Phase d) (hr : 0 < r) :
    MeasurableEmbedding (scaleMap s z r) :=
  (isHomeomorph_scaleMap z hr).homeomorph.measurableEmbedding

/-- Integrals of functions composed with the scaling. -/
theorem integral_comp_scaleMap (z : Phase d) (hr : 0 < r) (g : Phase d → ℝ) :
    ∫ y, g (scaleMap s z r y) = r ^ (-(2 * s + 2 * d * (1 + s))) * ∫ y, g y := by
  rw [← (measurableEmbedding_scaleMap z hr).integral_map, map_scaleMap_volume z hr,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- Increments in the velocity are multiplied by `r`. -/
theorem scaleMap_add_jump (z : Phase d) (r : ℝ) (y : Phase d) (w : EuclideanSpace ℝ (Fin d)) :
    scaleMap s z r (y + jump w) = scaleMap s z r y + jump (r • w) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [scaleMap, kmul, jump, add_assoc]

/-- The `L²` norm of a composition with a map of constant Jacobian. -/
private theorem eLpNorm_comp_of_map_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {S : X → Y} (hS : MeasurableEmbedding S) {a : ℝ}
    (ha : 0 < a) (h : μ.map S = ENNReal.ofReal a • ν) {g : Y → ℝ}
    (hg : AEStronglyMeasurable g ν) :
    eLpNorm (g ∘ S) 2 μ = ENNReal.ofReal (a ^ (1 / 2 : ℝ)) * eLpNorm g 2 ν := by
  rw [← hS.eLpNorm_map_measure, h, eLpNorm_smul_measure_of_ne_top (by simp) _ _ hg, smul_eq_mul,
    ENNReal.ofReal_rpow_of_pos ha]
  simp

/-- The `L²` norm of a function composed with the scaling. -/
private theorem eLpNorm_comp_scaleMap (z : Phase d) (hr : 0 < r)
    (hF : AEStronglyMeasurable F volume) : eLpNorm (F ∘ scaleMap s z r) 2 volume =
      ENNReal.ofReal (r ^ (-homDim d s / 2)) * eLpNorm F 2 volume := by
  rw [eLpNorm_comp_of_map_eq (measurableEmbedding_scaleMap z hr) (by positivity)
    (map_scaleMap_volume z hr) hF, ← Real.rpow_mul hr.le]
  ring_nf

/-- The Jacobian of the scaling of points and jumps. -/
private theorem map_prodMap_scaleMap_volume (z : Phase d) (hr : 0 < r) :
    Measure.map (Prod.map (scaleMap s z r) fun w : EuclideanSpace ℝ (Fin d) ↦ r • w) volume =
      ENNReal.ofReal (r ^ (-(homDim d s + d))) • volume := by
  rw [Measure.volume_eq_prod, ← Measure.map_prod_map _ _ (measurableEmbedding_scaleMap z
    hr).measurable (measurable_const_smul r), map_scaleMap_volume z hr,
    Measure.map_addHaar_smul _ hr.ne', Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (by positivity), finrank_euclideanSpace_fin, abs_of_pos (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_add hr, ← neg_add]

/-- The difference quotients of a function composed with the scaling. -/
private theorem velocityQuotient_comp_scaleMap (z : Phase d) (hr : 0 < r) (F : Phase d → ℝ) :
    velocityQuotient s (F ∘ scaleMap s z r) =
      (r ^ (d / 2 + s : ℝ)) • (velocityQuotient s F ∘ Prod.map (scaleMap s z r) (r • ·)) := by
  funext q
  simp only [velocityQuotient, comp_apply, Pi.smul_apply, smul_eq_mul, Prod.map,
    scaleMap_add_jump, norm_smul, Real.norm_of_nonneg hr.le]
  rw [Real.mul_rpow hr.le (norm_nonneg _), Real.rpow_neg hr.le, mul_assoc,
    mul_inv_cancel_left₀ (by positivity)]

/-- The `L²` norm of the difference quotients of a function composed with the scaling. -/
private theorem eLpNorm_velocityQuotient_comp_scaleMap (z : Phase d) (hr : 0 < r)
    (hF : AEStronglyMeasurable F volume) :
    eLpNorm (velocityQuotient s (F ∘ scaleMap s z r)) 2 volume =
      ENNReal.ofReal (r ^ (s - homDim d s / 2)) * eLpNorm (velocityQuotient s F) 2 volume := by
  rw [velocityQuotient_comp_scaleMap z hr, eLpNorm_const_smul, eLpNorm_comp_of_map_eq
    ((measurableEmbedding_scaleMap z hr).prodMap (measurableEmbedding_const_smul₀ hr.ne'))
    (by positivity) (map_prodMap_scaleMap_volume z hr) (aestronglyMeasurable_velocityQuotient hF),
    ← mul_assoc, Real.eNorm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
  ring_nf

/-- The norm of a function composed with the scaling. -/
theorem velocityNorm_comp_scaleMap_le (hs : 0 < s) (z : Phase d) (hr : 0 < r) (hr1 : r ≤ 1)
    (hF : AEStronglyMeasurable F volume) : velocityNorm s (F ∘ scaleMap s z r) ≤
      ENNReal.ofReal (r ^ (-(2 * s + 2 * d * (1 + s)) / 2)) * velocityNorm s F := by
  rw [velocityNorm, eLpNorm_comp_scaleMap z hr hF, eLpNorm_velocityQuotient_comp_scaleMap z hr hF,
    velocityNorm, mul_add]
  gcongr _ + ENNReal.ofReal ?_ * _
  exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)

/-- The norm of a function in terms of its composition with the scaling. -/
theorem velocityNorm_le_comp_scaleMap (hs : 0 < s) (z : Phase d) (hr : 0 < r) (hr1 : r ≤ 1)
    (hF : AEStronglyMeasurable F volume) : velocityNorm s F ≤
      ENNReal.ofReal (r ^ ((2 * s + 2 * d * (1 + s)) / 2 - s)) *
        velocityNorm s (F ∘ scaleMap s z r) := by
  rw [velocityNorm, velocityNorm, eLpNorm_comp_scaleMap z hr hF,
    eLpNorm_velocityQuotient_comp_scaleMap z hr hF, mul_add, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add hr, ← Real.rpow_add hr]
  refine add_le_add (le_mul_of_one_le_left' ?_) (le_mul_of_one_le_left' ?_) <;>
    rw [ENNReal.one_le_ofReal]
  · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by linarith)
  · exact (Real.rpow_zero r).symm.trans_le (by ring_nf; rfl)

/-- **The operator scales like `r²ˢ`.** -/
theorem jumpOperator_scaledKernel (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (F : Phase d → ℝ)
    (z : Phase d) (hr : 0 < r) (y : Phase d) :
    jumpOperator (Nonlocal.scaledKernel s z r K) (F ∘ scaleMap s z r) y =
      r ^ (2 * s) * jumpOperator K F (scaleMap s z r y) := by
  have e (w : EuclideanSpace ℝ (Fin d)) : velocitySecondDiff (F ∘ scaleMap s z r) y w *
      Nonlocal.scaledKernel s z r K y w = r ^ (d + 2 * s) *
        (velocitySecondDiff F (scaleMap s z r y) (r • w) * K (scaleMap s z r y) (r • w)) := by
    have h' := scaleMap_add_jump (s := s) z r y (-w)
    rw [jump_neg, smul_neg, jump_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h'
    simp only [velocitySecondDiff, Nonlocal.scaledKernel, comp_apply, scaleMap_add_jump, h']
    ring
  simp_rw [jumpOperator, e, integral_const_mul]
  rw [Measure.integral_comp_smul volume (fun w ↦ velocitySecondDiff F (scaleMap s z r y) w *
    K (scaleMap s z r y) w), finrank_euclideanSpace_fin, abs_of_pos (by positivity),
    Real.rpow_add hr, Real.rpow_natCast, smul_eq_mul]
  field_simp

/-- The pairing with the operator in the new variables. -/
theorem integral_jumpOperator_scaledKernel (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ)
    (F ψ : Phase d → ℝ) (z : Phase d) (hr : 0 < r) :
    ∫ y, jumpOperator (Nonlocal.scaledKernel s z r K) (F ∘ scaleMap s z r) y *
      ψ (scaleMap s z r y) = r ^ (2 * s) * r ^ (-(2 * s + 2 * d * (1 + s))) *
        ∫ y, jumpOperator K F y * ψ y := by
  simp_rw [jumpOperator_scaledKernel K F z hr, mul_assoc (r ^ (2 * s)), integral_const_mul]
  rw [integral_comp_scaleMap z hr fun y ↦ jumpOperator K F y * ψ y]

/-! ### Test functions -/

/-- The scaling has a smooth inverse. -/
private theorem exists_inverse_scaleMap (s : ℝ) (z : Phase d) (hr : 0 < r) :
    ∃ S : Phase d → Phase d, ContDiff ℝ ∞ S ∧ LeftInverse S (scaleMap s z r) ∧
      Function.RightInverse S (scaleMap s z r) := by
  have h (q) : scaleMap s z r (scaleMap s 0 r⁻¹ (kmul (kinv z) q)) = q := by
    rw [scaleMap_scaleMap_zero z hr.le (inv_nonneg.2 hr.le), mul_inv_cancel₀ hr.ne']
    simp [scaleMap, ← kmul_assoc]
  exact ⟨_, (contDiff_scaleMap 0 r⁻¹).comp (by fun_prop),
    fun y ↦ (isHomeomorph_scaleMap z hr).injective (h _), h⟩

/-- Test functions composed with the scaling are test functions. -/
theorem _root_.EllipticRegularity.Kinetic.IsTest.comp_scaleMap (hψ : IsTest U ψ) (z : Phase d)
    (hr : 0 < r) : IsTest (scaleMap s z r ⁻¹' U) (ψ ∘ scaleMap s z r) :=
  ⟨hψ.contDiff.comp (contDiff_scaleMap z r),
    hψ.hasCompactSupport.comp_homeomorph (isHomeomorph_scaleMap z hr).homeomorph,
    (tsupport_comp_subset_preimage ψ (contDiff_scaleMap z r).continuous).trans
      (preimage_mono hψ.tsupport_subset)⟩

/-- Every test function in `V` is the composition of a test function in `U ⊇ T(V)` with the
scaling `T`. -/
theorem _root_.EllipticRegularity.Kinetic.IsTest.exists_comp_scaleMap (hφ : IsTest V φ)
    (hr : 0 < r) (hV : MapsTo (scaleMap s z r) V U) :
    ∃ ψ, IsTest U ψ ∧ φ = ψ ∘ scaleMap s z r := by
  obtain ⟨S, hS, hl, hi⟩ := exists_inverse_scaleMap s z hr
  let e : Phase d ≃ₜ Phase d :=
    ⟨⟨S, scaleMap s z r, hi, hl⟩, hS.continuous, (contDiff_scaleMap z r).continuous⟩
  refine ⟨φ ∘ S, ⟨hφ.contDiff.comp hS, hφ.hasCompactSupport.comp_homeomorph e, fun q hq ↦ ?_⟩,
    funext fun y ↦ by simp [hl y]⟩
  rw [← hi q]
  exact hV (hφ.tsupport_subset (tsupport_comp_subset_preimage φ hS.continuous hq))

/-- The transport derivative scales like `r²ˢ`. -/
theorem transport_comp_scaleMap (hφ : Differentiable ℝ φ) (z : Phase d) (hr : 0 < r) (y : Phase d) :
    transport (φ ∘ scaleMap s z r) y = r ^ (2 * s) * transport φ (scaleMap s z r y) := by
  let L : Phase d →L[ℝ] Phase d := (r ^ (2 * s) • ContinuousLinearMap.id ℝ ℝ).prodMap
    ((r ^ (1 + 2 * s) • ContinuousLinearMap.id ℝ _).prodMap (r • ContinuousLinearMap.id ℝ _))
  have h : HasFDerivAt (φ ∘ scaleMap s z r) _ y := ((hφ _).hasFDerivAt.comp (L y)
    (hasFDerivAt_kmul z (L y))).comp y L.hasFDerivAt
  rw [transport, h.fderiv, transport, ← smul_eq_mul, ← map_smul]
  refine congrArg (fderiv ℝ φ (scaleMap s z r y)) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [L]
  · simp [L, scaleMap, kmul, Real.rpow_add hr, mul_smul, smul_comm r, add_comm]
  · simp [L]

/-! ### The kernel -/

/-- The mass of the large jumps in the new variables. -/
private theorem setLIntegral_scaledKernel (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Phase d) (hr : 0 < r) (y : Phase d) (ρ : ℝ) :
    ∫⁻ w in {w | ρ ≤ ‖w‖}, ENNReal.ofReal (Nonlocal.scaledKernel s z r K y w) =
      ENNReal.ofReal (r ^ (2 * s)) *
        ∫⁻ w in {w | r * ρ ≤ ‖w‖}, ENNReal.ofReal (K (scaleMap s z r y) w) := by
  have hE : MeasurableEmbedding fun w : EuclideanSpace ℝ (Fin d) ↦ r • w :=
    measurableEmbedding_const_smul₀ hr.ne'
  have e : {w : EuclideanSpace ℝ (Fin d) | ρ ≤ ‖w‖} = (r • ·) ⁻¹' {w | r * ρ ≤ ‖w‖} := by
    ext w; simp [norm_smul, abs_of_pos hr, hr]
  simp_rw [Nonlocal.scaledKernel, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, e,
    ← hE.lintegral_map (fun w ↦ ENNReal.ofReal (K (scaleMap s z r y) w)), ← hE.restrict_map,
    Measure.map_addHaar_smul _ hr.ne', Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), finrank_euclideanSpace_fin,
    abs_of_pos (by positivity), Real.rpow_add hr, Real.rpow_natCast]
  congr 2
  field_simp

/-- The second moment of the jumps in a direction in the new variables. -/
private theorem setIntegral_scaledKernel (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Phase d) (hr : 0 < r) (y : Phase d) (e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    ∫ w in ball 0 ρ, max (inner ℝ w e) 0 ^ 2 * Nonlocal.scaledKernel s z r K y w =
      r ^ (2 * s - 2) *
        ∫ w in ball 0 (r * ρ), max (inner ℝ w e) 0 ^ 2 * K (scaleMap s z r y) w := by
  have h (w : EuclideanSpace ℝ (Fin d)) : max (inner ℝ w e) 0 ^ 2 *
      Nonlocal.scaledKernel s z r K y w = r ^ (d + 2 * s) * (r ^ 2)⁻¹ *
        (max (inner ℝ (r • w) e) 0 ^ 2 * K (scaleMap s z r y) (r • w)) := by
    have : max (inner ℝ (r • w) e) 0 = r * max (inner ℝ w e) 0 := by
      rw [real_inner_smul_left, mul_max_of_nonneg _ _ hr.le, mul_zero]
    rw [this, Nonlocal.scaledKernel]
    field_simp
  simp_rw [h, integral_const_mul]
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun w ↦ max (inner ℝ w e) 0 ^ 2 *
    K (scaleMap s z r y) w) _ hr, smul_ball hr.ne', smul_zero, Real.norm_of_nonneg hr.le,
    finrank_euclideanSpace_fin, Real.rpow_add hr, Real.rpow_natCast, Real.rpow_sub hr,
    Real.rpow_two, smul_eq_mul]
  field_simp

/-- Velocities in `B_{R'}` are mapped to velocities in `B_R`. -/
private theorem mapsTo_velocityBall (hr : 0 < r) {R' : ℝ} (hR : ‖z.2.2‖ + r * R' ≤ R) :
    MapsTo (scaleMap s z r) (velocityBall d R') (velocityBall d R) := fun y hy ↦ by
  refine (norm_add_le z.2.2 (r • y.2.2)).trans_lt (lt_of_lt_of_le ?_ hR)
  rw [norm_smul, Real.norm_of_nonneg hr.le]
  gcongr
  exact hy

/-- The norm of a test function in terms of its composition with the scaling, as real numbers. -/
private theorem toReal_velocityNorm_le (hs : 0 < s) (hs1 : s < 1) (z : Phase d) (hr : 0 < r)
    (hr1 : r ≤ 1) (hφ : IsTest U φ) : (velocityNorm s φ).toReal ≤
      r ^ (homDim d s / 2 - s) * (velocityNorm s (φ ∘ scaleMap s z r)).toReal := by
  have hc := hφ.comp_scaleMap (s := s) z hr
  rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ r ^ (homDim d s / 2 - s)), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (velocityNorm_ne_top_of_contDiff hs hs1 (hc.contDiff.of_le (by simp)) hc.hasCompactSupport))
    (velocityNorm_le_comp_scaleMap hs z hr hr1 hφ.contDiff.continuous.aestronglyMeasurable)

/-- The bound of the bilinear form in the new variables. -/
private theorem abs_integral_jumpOperator_scaledKernel_le (hs : 0 < s) (hs1 : s < 1)
    (hLam : 0 ≤ Lam) (hK : IsJumpKernel s lam Lam R K) (hr : 0 < r) (hr1 : r ≤ 1)
    (hφ : IsTest (velocityBall d R) φ) (hψ : IsTest (velocityBall d R) ψ) :
    |∫ y, jumpOperator (Nonlocal.scaledKernel s z r K) (φ ∘ scaleMap s z r) y *
      (ψ ∘ scaleMap s z r) y| ≤ Lam * ((velocityNorm s (φ ∘ scaleMap s z r)).toReal *
        (velocityNorm s (ψ ∘ scaleMap s z r)).toReal) := by
  change |∫ y, jumpOperator _ _ y * ψ (scaleMap s z r y)| ≤ _
  rw [integral_jumpOperator_scaledKernel K φ ψ z hr, abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((hK.bounded φ ψ hφ hψ).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (toReal_velocityNorm_le hs hs1 z hr hr1 hφ)
      (toReal_velocityNorm_le hs hs1 z hr hr1 hψ) (by positivity) (by positivity)) hLam))
    (by positivity)).trans_eq ?_
  have e : r ^ (2 * s) * r ^ (-homDim d s) *
      (r ^ (homDim d s / 2 - s) * r ^ (homDim d s / 2 - s)) = 1 := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_zero r]
    ring_nf
  linear_combination (Lam * ((velocityNorm s (φ ∘ scaleMap s z r)).toReal *
    (velocityNorm s (ψ ∘ scaleMap s z r)).toReal)) * e

/-- Coercivity in the new variables. -/
private theorem coercive_scaledKernel (hs : 0 < s) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hr : 0 < r) (hr1 : r ≤ 1)
    (hφ : IsTest (velocityBall d R) φ) :
    lam * (eLpNorm (velocityQuotient s (φ ∘ scaleMap s z r)) 2 volume).toReal ^ 2 ≤
      -(∫ y, jumpOperator (Nonlocal.scaledKernel s z r K) (φ ∘ scaleMap s z r) y *
        (φ ∘ scaleMap s z r) y) + Lam * (eLpNorm (φ ∘ scaleMap s z r) 2 volume).toReal ^ 2 := by
  have hm := hφ.contDiff.continuous.aestronglyMeasurable (μ := volume)
  have h := mul_le_mul_of_nonneg_left (hK.coercive φ hφ)
    (by positivity : 0 ≤ r ^ (2 * s) * r ^ (-homDim d s))
  have h1 := mul_le_of_le_one_left (by positivity : 0 ≤ r ^ (-homDim d s) *
    (Lam * (eLpNorm φ 2 volume).toReal ^ 2)) (Real.rpow_le_one hr.le hr1 (by positivity :
      0 ≤ 2 * s))
  have e1 : (r ^ (s - homDim d s / 2)) ^ 2 = r ^ (2 * s) * r ^ (-homDim d s) := by
    rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_add hr]; push_cast; ring_nf
  have e2 : (r ^ (-homDim d s / 2)) ^ 2 = r ^ (-homDim d s) := by
    rw [← Real.rpow_mul_natCast hr.le]; push_cast; ring_nf
  simp only [comp_apply (f := φ)]
  rw [integral_jumpOperator_scaledKernel K φ φ z hr, eLpNorm_comp_scaleMap z hr hm,
    eLpNorm_velocityQuotient_comp_scaleMap z hr hm, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), mul_pow,
    mul_pow, e1, e2]
  linarith

/-- **The assumptions on the kernel are invariant under scaling.** -/
theorem IsJumpKernel.scaledKernel (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) {z : Phase d} {r R' : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hR : ‖z.2.2‖ + r * R' ≤ R) :
    IsJumpKernel s lam Lam R' (Nonlocal.scaledKernel s z r K) := by
  have hT := mapsTo_velocityBall (s := s) hr hR
  refine ⟨?_, fun y w ↦ mul_nonneg (by positivity) (hK.nonneg _ _), fun y w ↦ ?_,
    fun y hy ρ hρ ↦ ?_, fun φ hφ ↦ ?_, fun φ ψ hφ hψ ↦ ?_, fun y hy e he ρ hρ hρR ↦ ?_⟩
  · exact (hK.measurable.comp (((contDiff_scaleMap z r).continuous.measurable.comp
      measurable_fst).prodMk (measurable_snd.const_smul r))).const_mul _
  · simp [Nonlocal.scaledKernel, hK.symm]
  · rw [setLIntegral_scaledKernel K z hr]
    refine (mul_le_mul_right (hK.tail_le _ (hT hy) _ (mul_pos hr hρ)) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hr.le hρ.le, neg_mul,
      Real.rpow_neg hr.le]
    congr 1
    field_simp
  · obtain ⟨φ, h', rfl⟩ := hφ.exists_comp_scaleMap hr hT
    exact coercive_scaledKernel hs hLam hK hr hr1 h'
  · obtain ⟨φ, h1, rfl⟩ := hφ.exists_comp_scaleMap hr hT
    obtain ⟨ψ, h2, rfl⟩ := hψ.exists_comp_scaleMap hr hT
    exact abs_integral_jumpOperator_scaledKernel_le hs hs1 hLam hK hr hr1 h1 h2
  · rw [setIntegral_scaledKernel K z hr]
    have h := hK.nondegenerate _ (hT hy) e he _ (mul_pos hr hρ)
      (by linarith [norm_nonneg z.2.2, mul_le_mul_of_nonneg_left hρR hr.le])
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
    rw [Real.mul_rpow hr.le hρ.le, mul_left_comm lam, ← mul_assoc, ← Real.rpow_add hr]
    simp

/-! ### The equation -/

/-- Functions of locally finite energy composed with the scaling. -/
theorem HasLocalVelocityEnergy.comp_scaleMap (hs : 0 < s) (hf : HasLocalVelocityEnergy s U f)
    (z : Phase d) (hr : 0 < r) (hr1 : r ≤ 1) :
    HasLocalVelocityEnergy s (scaleMap s z r ⁻¹' U) (f ∘ scaleMap s z r) := by
  have hq : QuasiMeasurePreserving (scaleMap s z r) volume volume :=
    ⟨(measurableEmbedding_scaleMap z hr).measurable.aemeasurable,
      (map_scaleMap_volume z hr).symm ▸ Measure.smul_absolutelyContinuous⟩
  have hm := hf.aestronglyMeasurable
  refine ⟨hm.comp_quasiMeasurePreserving hq, hf.exists_bound.imp fun M hM ↦ hq.ae hM, fun χ hχ ↦ ?_⟩
  obtain ⟨χ, h', rfl⟩ := hχ.exists_comp_scaleMap hr (mapsTo_preimage _ _)
  exact ((velocityNorm_comp_scaleMap_le hs z hr hr1
    (h'.contDiff.continuous.aestronglyMeasurable.mul hm)).trans_lt (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top (hf.velocityNorm_mul_ne_top χ h').lt_top)).ne

/-- Smooth approximations in the new variables give smooth approximations. -/
private theorem IsSmoothApproximation.of_comp_scaleMap (hs : 0 < s)
    (hf : AEStronglyMeasurable f volume) (z : Phase d) (hr : 0 < r) (hr1 : r ≤ 1)
    {S : Phase d → Phase d} (hS : ContDiff ℝ ∞ S) (hl : LeftInverse S (scaleMap s z r))
    {G : ℕ → Phase d → ℝ}
    (hG : IsSmoothApproximation s (scaleMap s z r ⁻¹' U) atTop G (f ∘ scaleMap s z r)) :
    IsSmoothApproximation s U atTop (fun n ↦ G n ∘ S) f := by
  have hc (n) := (hG.contDiff n).comp hS
  refine ⟨hc, hG.exists_bound.imp fun M hM n y ↦ hM n _, ?_, fun χ hχ ↦ ?_⟩
  · have h := ae_restrict_of_comp_scaleMap (s := s) (z := z) hr (subset_univ (_ ⁻¹' univ))
      (P := fun y ↦ Tendsto (fun n ↦ (G n ∘ S) y) atTop (𝓝 (f y)))
      (ae_restrict_of_ae (hG.ae_tendsto.mono fun y hy ↦ by simpa [hl y] using hy))
    rwa [Measure.restrict_univ] at h
  · refine PDEResLib.tendsto_zero_of_le_const_mul
      (ENNReal.ofReal_ne_top (r := r ^ (homDim d s / 2 - s)))
      (hG.tendsto_velocityNorm _ (hχ.comp_scaleMap z hr)) (.of_forall fun n ↦ ?_)
    refine (velocityNorm_le_comp_scaleMap hs z hr hr1
      (hχ.contDiff.continuous.aestronglyMeasurable.mul
        ((hc n).continuous.aestronglyMeasurable.sub hf))).trans_eq ?_
    congr 2 with y
    simp [hl y]

/-- **The form in the new variables.** -/
theorem jumpForm_scaledKernel (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hU : IsOpen U) (hUR : U ⊆ velocityBall d R)
    (hf : HasLocalVelocityEnergy s U f) (hψ : IsEnergyTest s U ψ) (z : Phase d) (hr : 0 < r)
    (hr1 : r ≤ 1) :
    jumpForm (Nonlocal.scaledKernel s z r K) (f ∘ scaleMap s z r) (ψ ∘ scaleMap s z r) =
      r ^ (2 * s) * r ^ (-(2 * s + 2 * d * (1 + s))) * jumpForm K f ψ := by
  obtain ⟨S, hS, hl, -⟩ := exists_inverse_scaleMap s z hr
  have hG := (hf.comp_scaleMap hs z hr hr1).isSmoothApproximation hs hs1
    (hU.preimage (contDiff_scaleMap z r).continuous)
  refine (((tendsto_jumpForm_of_isSmoothApproximation hs hs1 hLam hK hU hUR hf
    (hG.of_comp_scaleMap hs hf.aestronglyMeasurable z hr hr1 hS hl) hψ).const_mul
      (r ^ (2 * s) * r ^ (-homDim d s))).congr fun n ↦ ?_).limUnder_eq
  rw [mul_neg, ← integral_jumpOperator_scaledKernel _ _ _ z hr, comp_assoc, hl.comp_eq_id, comp_id]
  rfl

/-- Local integrability is preserved by the scaling. -/
private theorem memLp_comp_scaleMap (z : Phase d) (hr : 0 < r)
    (hh : ∀ k ⊆ U, IsCompact k → MemLp h 2 (volume.restrict k)) {k : Set (Phase d)}
    (hk : k ⊆ scaleMap s z r ⁻¹' U) (hkc : IsCompact k) :
    MemLp (h ∘ scaleMap s z r) 2 (volume.restrict k) := by
  have hE := measurableEmbedding_scaleMap (s := s) z hr
  refine .mono_measure (Measure.restrict_mono (subset_preimage_image (scaleMap s z r) k) le_rfl)
    (hE.memLp_map_measure_iff.1 ?_)
  rw [← hE.restrict_map, map_scaleMap_volume z hr, Measure.restrict_smul]
  exact (hh _ (image_subset_iff.2 hk) (hkc.image
    (contDiff_scaleMap z r).continuous)).smul_measure ENNReal.ofReal_ne_top

/-- **Scaling of subsolutions.** -/
theorem IsJumpSub.comp_scaleMap (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hU : IsOpen U) (hUR : U ⊆ velocityBall d R)
    (hf : IsJumpSub s K U f h) {z : Phase d} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hVU : MapsTo (scaleMap s z r) V U) :
    IsJumpSub s (Nonlocal.scaledKernel s z r K) V (f ∘ scaleMap s z r)
      fun y ↦ r ^ (2 * s) * h (scaleMap s z r y) := by
  refine .mono (U := scaleMap s z r ⁻¹' U) ⟨hf.energy.comp_scaleMap hs z hr hr1, fun k hk hkc ↦
    (memLp_comp_scaleMap z hr hf.memLp_source hk hkc).const_mul _, fun φ hφ h0 ↦ ?_⟩ hVU
  obtain ⟨ψ, hψ, rfl⟩ := hφ.exists_comp_scaleMap hr (mapsTo_preimage _ _)
  have hψ0 (q) : 0 ≤ ψ q := by
    obtain ⟨y, rfl⟩ := (isHomeomorph_scaleMap (s := s) z hr).surjective q
    exact h0 y
  have e1 (y) : (f ∘ scaleMap s z r) y * transport (ψ ∘ scaleMap s z r) y =
      r ^ (2 * s) * (f (scaleMap s z r y) * transport ψ (scaleMap s z r y)) := by
    rw [transport_comp_scaleMap (hψ.contDiff.differentiable (by simp)) z hr, comp_apply]; ring
  simp_rw [e1, comp_apply, mul_assoc, integral_const_mul]
  rw [integral_comp_scaleMap z hr fun q ↦ f q * transport ψ q,
    integral_comp_scaleMap z hr fun q ↦ h q * ψ q,
    jumpForm_scaledKernel hs hs1 hLam hK hU hUR hf.energy (hψ.isEnergyTest hs hs1) z hr hr1]
  have := mul_le_mul_of_nonneg_left (hf.le ψ hψ hψ0)
    (by positivity : 0 ≤ r ^ (2 * s) * r ^ (-(2 * s + 2 * d * (1 + s))))
  linarith

end EllipticRegularity.Kinetic.Nonlocal
