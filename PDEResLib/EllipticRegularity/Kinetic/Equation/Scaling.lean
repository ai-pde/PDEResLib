import PDEResLib.EllipticRegularity.Foundations.Geometry.Cylinders
import PDEResLib.EllipticRegularity.Kinetic.Equation.EllipticSubsolutions

/-!
# Invariances of the class of kinetic subsolutions

Subsolutions are preserved by affine functions with a nonnegative slope and by the Galilean scaling
`T_{z,r}(s, y, w) = (t + r² s, x + r³ y + r² s v, v + r w)`.

## Main results

* `mapsTo_kinetic_map_ball`, `preimage_kinetic_map_ball_subset`: `T_{z,r}(B_ρ(0))` is between two
  balls around `z`.
* `mapsTo_kinetic_map_ball_ball`: scalings around the points of a ball into a larger ball.
* `transport_comp_map`, `vGrad_comp_map`: the kinetic derivatives of `φ ∘ T_{z,r}`.
* `IsEllipticSub.const_mul_add`, `IsEllipticSub.comp_map`: the invariances.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity

/-! ### Change of variables in a cylinder geometry -/

section Geometry

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (G : CylinderGeometry X μ) {z : X} {r : ℝ}

/-- The map `T_{z,r}` sends the measure on `T_{z,r}⁻¹(s)` to a multiple of the measure on `s`. -/
theorem CylinderGeometry.map_restrict_preimage (hr : 0 < r) (s : Set X) :
    (μ.restrict (G.map z r ⁻¹' s)).map (G.map z r) =
      ENNReal.ofReal (r ^ (-G.dim)) • μ.restrict s := by
  rw [← (G.measurableEmbedding_map z r hr).restrict_map, G.map_measure z r hr,
    Measure.restrict_smul]

/-- A property that holds almost everywhere on `s` holds for `T_{z,r} y`, for almost every `y` in a
set that `T_{z,r}` maps to `s`. -/
theorem CylinderGeometry.ae_restrict_comp_map (hr : 0 < r) {s t : Set X}
    (hst : MapsTo (G.map z r) t s) {P : X → Prop} (h : ∀ᵐ y ∂μ.restrict s, P y) :
    ∀ᵐ y ∂μ.restrict t, P (G.map z r y) := by
  refine ae_restrict_of_ae_restrict_of_subset hst.subset_preimage
    ((G.measurableEmbedding_map z r hr).ae_map_iff.1 ?_)
  rw [G.map_restrict_preimage hr]
  exact Measure.ae_smul_measure h _

/-- A property that holds for `T_{z,r} y`, for almost every `y ∈ t`, holds almost everywhere on
every set that is covered by `T_{z,r}(t)`. -/
theorem CylinderGeometry.ae_restrict_of_comp_map (hr : 0 < r) {s t : Set X}
    (hst : G.map z r ⁻¹' s ⊆ t) {P : X → Prop} (h : ∀ᵐ y ∂μ.restrict t, P (G.map z r y)) :
    ∀ᵐ y ∂μ.restrict s, P y := by
  have h1 := (G.measurableEmbedding_map z r hr).ae_map_iff.2
    (ae_restrict_of_ae_restrict_of_subset hst h)
  rwa [G.map_restrict_preimage hr, Measure.ae_ennreal_smul_measure_iff
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr _)).ne'] at h1

/-- The pullback under `T_{z,r}` of a function in `Lᵖ(s)`. -/
theorem CylinderGeometry.memLp_comp_map (hr : 0 < r) {s t : Set X}
    (hst : MapsTo (G.map z r) t s) {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {u : X → E}
    (hu : MemLp u p (μ.restrict s)) : MemLp (u ∘ G.map z r) p (μ.restrict t) := by
  refine MemLp.mono_measure (Measure.restrict_mono hst.subset_preimage le_rfl)
    ((G.measurableEmbedding_map z r hr).memLp_map_measure_iff.1 ?_)
  rw [G.map_restrict_preimage hr]
  exact hu.smul_measure ENNReal.ofReal_ne_top

/-- The `Lᵖ` norm of a function composed with `T_{z,r}`. -/
theorem CylinderGeometry.eLpNorm_comp_map_le (hr : 0 < r) {s t : Set X}
    (hst : MapsTo (G.map z r) t s) {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (hp : p ≠ ⊤)
    {u : X → E} (hu : AEStronglyMeasurable u (μ.restrict s)) :
    eLpNorm (u ∘ G.map z r) p (μ.restrict t) ≤
      ENNReal.ofReal (r ^ (-G.dim / p.toReal)) * eLpNorm u p (μ.restrict s) := by
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono hst.subset_preimage le_rfl)).trans_eq ?_
  rw [← (G.measurableEmbedding_map z r hr).eLpNorm_map_measure, G.map_restrict_preimage hr,
    eLpNorm_smul_measure_of_ne_top hp _ _ hu, smul_eq_mul,
    ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hr.le, one_div,
    ENNReal.toReal_inv, div_eq_mul_inv]

/-- Integrals of functions composed with `T_{z,r}`. -/
theorem CylinderGeometry.integral_comp_map (hr : 0 < r) (u : X → ℝ) :
    ∫ y, u (G.map z r y) ∂μ = r ^ (-G.dim) * ∫ y, u y ∂μ := by
  rw [← (G.measurableEmbedding_map z r hr).integral_map, G.map_measure z r hr,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

end Geometry

namespace Kinetic

variable {d : ℕ} {V U : Set (Phase d)} {f g φ : Phase d → ℝ}
  {H S : Phase d → EuclideanSpace ℝ (Fin d)} {z : Phase d} {r : ℝ}

/-! ### The Galilean scaling -/

/-- The Galilean scaling is smooth. -/
theorem contDiff_kinetic_map (z : Phase d) (r : ℝ) : ContDiff ℝ ∞ ((kinetic d).map z r) := by
  unfold kinetic; fun_prop

/-- Two scalings compose: `T_{z,r} ∘ T_{0,ρ} = T_{z,rρ}`. -/
theorem kinetic_map_map_zero (z : Phase d) (r ρ : ℝ) (y : Phase d) :
    (kinetic d).map z r ((kinetic d).map 0 ρ y) = (kinetic d).map z (r * ρ) y := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [kinetic, Prod.fst_zero, Prod.snd_zero, zero_add, smul_zero, add_zero]
  exacts [by ring, by module, by module]

/-- The norm of phase space is the maximum of the norms of the three components. -/
theorem norm_phase_le_iff {q : Phase d} {c : ℝ} :
    ‖q‖ ≤ c ↔ |q.1| ≤ c ∧ ‖q.2.1‖ ≤ c ∧ ‖q.2.2‖ ≤ c := by
  rw [norm_prod_le_iff, norm_prod_le_iff, Real.norm_eq_abs]

/-- For `r ≤ 1`, the point `T_{z,r} y` is at distance at most `r (1 + ‖z‖) ‖y‖` from `z`. -/
theorem dist_kinetic_map_le (hr : 0 ≤ r) (hr1 : r ≤ 1) (z y : Phase d) :
    dist ((kinetic d).map z r y) z ≤ r * (1 + ‖z‖) * ‖y‖ := by
  obtain ⟨-, -, hz⟩ := norm_phase_le_iff.1 (le_refl ‖z‖)
  obtain ⟨h1, h2, h3⟩ := norm_phase_le_iff.1 (le_refl ‖y‖)
  have r2 : r ^ 2 ≤ r := pow_le_of_le_one hr hr1 two_ne_zero
  have r3 : r ^ 3 ≤ r := pow_le_of_le_one hr hr1 three_ne_zero
  have k : r * ‖y‖ + r * ‖y‖ * ‖z‖ = r * (1 + ‖z‖) * ‖y‖ := by ring
  have k0 : 0 ≤ r * ‖y‖ * ‖z‖ := by positivity
  rw [dist_eq_norm, norm_phase_le_iff, ← k]
  simp only [kinetic, Prod.fst_sub, Prod.snd_sub, add_assoc, add_sub_cancel_left, abs_mul, abs_pow,
    abs_of_nonneg hr, norm_smul, Real.norm_of_nonneg hr]
  refine ⟨le_add_of_le_of_nonneg (by gcongr) k0, (norm_add_le _ _).trans ?_,
    le_add_of_le_of_nonneg (by gcongr) k0⟩
  simp only [norm_smul, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hr]
  gcongr

/-- For `r ≤ 1`, a point `T_{z,r} y` near `z` comes from a small `y`. -/
theorem pow_mul_norm_le_dist_kinetic_map (hr : 0 ≤ r) (hr1 : r ≤ 1) (z y : Phase d) :
    r ^ 3 * ‖y‖ ≤ (1 + ‖z‖) * dist ((kinetic d).map z r y) z := by
  rw [dist_eq_norm, ← Real.norm_of_nonneg (pow_nonneg hr 3), ← norm_smul]
  set q := (kinetic d).map z r y - z with hq
  obtain ⟨-, -, hz⟩ := norm_phase_le_iff.1 (le_refl ‖z‖)
  obtain ⟨h1, h2, h3⟩ := norm_phase_le_iff.1 (le_refl ‖q‖)
  have e : r ^ 3 • y = (r * q.1, q.2.1 - q.1 • z.2.2, r ^ 2 • q.2.2) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [hq, kinetic, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exacts [by ring, by module, by module]
  have k0 : 0 ≤ ‖q‖ * ‖z‖ := by positivity
  rw [e, norm_phase_le_iff, add_mul, one_mul, mul_comm ‖z‖]
  simp only [abs_mul, norm_smul, norm_pow, abs_of_nonneg hr, Real.norm_of_nonneg hr]
  refine ⟨le_add_of_le_of_nonneg ((mul_le_of_le_one_left (abs_nonneg _) hr1).trans h1) k0,
    (norm_sub_le _ _).trans ?_, le_add_of_le_of_nonneg
      ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr hr1)).trans h3) k0⟩
  rw [norm_smul, Real.norm_eq_abs]
  gcongr

/-- For `r ≤ 1`, the scaling `T_{z,r}` maps `B_ρ(0)` into a ball of radius comparable to `r ρ`. -/
theorem mapsTo_kinetic_map_ball (hr : 0 < r) (hr1 : r ≤ 1) {M : ℝ} (hz : ‖z‖ ≤ M) (ρ : ℝ) :
    MapsTo ((kinetic d).map z r) (ball 0 ρ) (ball z (r * (1 + M) * ρ)) := fun y hy ↦ by
  have hM : 0 ≤ M := (norm_nonneg z).trans hz
  have h1 : r * (1 + ‖z‖) * ‖y‖ ≤ r * (1 + M) * ‖y‖ := by gcongr
  exact mem_ball.2 (((dist_kinetic_map_le hr.le hr1 z y).trans h1).trans_lt
    (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hy) (by positivity)))

/-- For `r ≤ 1`, the image of `B_ρ(0)` under `T_{z,r}` contains a ball around `z` of radius
comparable to `r³ ρ`. -/
theorem preimage_kinetic_map_ball_subset (hr : 0 < r) (hr1 : r ≤ 1) {M : ℝ} (hz : ‖z‖ ≤ M)
    (ρ : ℝ) : (kinetic d).map z r ⁻¹' ball z (r ^ 3 * (ρ / (1 + M))) ⊆ ball 0 ρ := by
  intro y hy
  have hM : 0 ≤ M := (norm_nonneg z).trans hz
  rw [mem_preimage, mem_ball, ← mul_div_assoc, lt_div_iff₀' (by positivity)] at hy
  have h1 : (1 + ‖z‖) * dist ((kinetic d).map z r y) z ≤
    (1 + M) * dist ((kinetic d).map z r y) z := by gcongr
  have h2 := ((pow_mul_norm_le_dist_kinetic_map hr.le hr1 z y).trans h1).trans_lt hy
  exact mem_ball_zero_iff.2 (lt_of_mul_lt_mul_left h2 (by positivity))

/-- **Scalings between two balls**: for `z ∈ B_s(p)` and `s < t ≤ R`, the scaling `T_{z,ϱ}` with
`ϱ = (t - s) / (1 + ‖p‖ + R)` maps the unit ball to `B_t(p)`. -/
theorem mapsTo_kinetic_map_ball_ball {p : Phase d} {s t R : ℝ} (hz : z ∈ ball p s) (hst : s < t)
    (ht : t ≤ R) : ‖z‖ ≤ ‖p‖ + R ∧ 0 < (t - s) / (1 + (‖p‖ + R)) ∧
      (t - s) / (1 + (‖p‖ + R)) ≤ 1 ∧
      MapsTo ((kinetic d).map z ((t - s) / (1 + (‖p‖ + R)))) (ball 0 1) (ball p t) := by
  have hs : 0 < s := pos_of_mem_ball hz
  have hzR : ‖z‖ ≤ ‖p‖ + R := by
    linarith [norm_le_norm_add_norm_sub' z p, mem_ball_iff_norm.1 hz]
  have hM : 0 < 1 + (‖p‖ + R) := by linarith [norm_nonneg z]
  have h0 : 0 < (t - s) / (1 + (‖p‖ + R)) := div_pos (sub_pos.2 hst) hM
  have h1 : (t - s) / (1 + (‖p‖ + R)) ≤ 1 := (div_le_one hM).2 (by linarith [norm_nonneg p])
  refine ⟨hzR, h0, h1, (mapsTo_kinetic_map_ball h0 h1 hzR 1).mono_right (ball_subset_ball' ?_)⟩
  rw [mul_one, div_mul_cancel₀ _ hM.ne']
  linarith [mem_ball.1 hz]

/-- The derivative of a function composed with the Galilean scaling. -/
theorem fderiv_comp_map {z : Phase d} {r : ℝ} {y : Phase d}
    (hφ : DifferentiableAt ℝ φ ((kinetic d).map z r y)) (q : Phase d) :
    fderiv ℝ (fun y ↦ φ ((kinetic d).map z r y)) y q = fderiv ℝ φ ((kinetic d).map z r y)
      (r ^ 2 * q.1, r ^ 3 • q.2.1 + (r ^ 2 * q.1) • z.2.2, r • q.2.2) := by
  let L : Phase d →L[ℝ] Phase d := (r ^ 2 • ContinuousLinearMap.id ℝ ℝ).prodMap
    ((r ^ 3 • ContinuousLinearMap.id ℝ _).prodMap (r • ContinuousLinearMap.id ℝ _))
  have e (y : Phase d) : (kinetic d).map z r y = kmul z (L y) := rfl
  rw [e] at hφ
  have h : HasFDerivAt (fun y ↦ φ (kmul z (L y))) _ y :=
    (hφ.hasFDerivAt.comp (L y) (hasFDerivAt_kmul z (L y))).comp y L.hasFDerivAt
  simp only [e, h.fderiv]
  simp [L]

/-- The transport derivative scales like `r²`. -/
theorem transport_comp_map (hφ : Differentiable ℝ φ) (z : Phase d) (r : ℝ) (y : Phase d) :
    transport (fun y ↦ φ ((kinetic d).map z r y)) y =
      r ^ 2 * transport φ ((kinetic d).map z r y) := by
  rw [transport, fderiv_comp_map (hφ _)]
  refine (congrArg _ ?_).trans (map_smul _ (r ^ 2) _)
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [kinetic]
  module

/-- The velocity gradient scales like `r`. -/
theorem vGrad_comp_map (hφ : Differentiable ℝ φ) (z : Phase d) (r : ℝ) (y : Phase d) :
    vGrad (fun y ↦ φ ((kinetic d).map z r y)) y = r • vGrad φ ((kinetic d).map z r y) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_vGrad, fderiv_comp_map (hφ _), real_inner_smul_left, inner_vGrad]
  exact (congrArg _ (by simp)).trans (map_smul _ r _)

/-- Every test function in `V` is the pullback of a test function in `U ⊇ T_{z,r}(V)`. -/
theorem IsTest.exists_comp_map (hφ : IsTest V φ) (hr : 0 < r)
    (hV : MapsTo ((kinetic d).map z r) V U) :
    ∃ ψ, IsTest U ψ ∧ φ = fun y ↦ ψ ((kinetic d).map z r y) := by
  let I (q : Phase d) : Phase d := ((r ^ 2)⁻¹ * (q.1 - z.1),
    (r ^ 3)⁻¹ • (q.2.1 - z.2.1 - (q.1 - z.1) • z.2.2), r⁻¹ • (q.2.2 - z.2.2))
  have hI : ContDiff ℝ ∞ I := by fun_prop
  have hT := (contDiff_kinetic_map z r).continuous
  have hl (y) : I ((kinetic d).map z r y) = y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [I, kinetic, add_sub_right_comm, hr.ne']
  have hi (q) : (kinetic d).map z r (I q) = q := by
    obtain ⟨y, rfl⟩ := (kinetic d).surjective_map z r hr q
    rw [hl]
  let e : Phase d ≃ₜ Phase d := ⟨⟨I, (kinetic d).map z r, hi, hl⟩, hI.continuous, hT⟩
  refine ⟨φ ∘ I, ⟨hφ.contDiff.comp hI, hφ.hasCompactSupport.comp_homeomorph e, fun q hq ↦ ?_⟩,
    funext fun y ↦ by simp [hl]⟩
  rw [← hi q]
  exact hV (hφ.tsupport_subset (tsupport_comp_subset_preimage φ hI.continuous hq))

/-! ### Invariances of subsolutions -/

/-- Adding a constant does not change the pairing with a function of mean zero. -/
private theorem integral_const_mul_add_mul {K : Set (Phase d)} (hK : IsCompact K)
    (hf : MemLp f 2 (volume.restrict K)) {c : Phase d → ℝ} (hc : Continuous c)
    (hcK : ∀ z ∉ K, c z = 0) (h0 : ∫ z, c z = 0) (a b : ℝ) :
    ∫ z, (a * f z + b) * c z = a * ∫ z, f z * c z := by
  have hs : HasCompactSupport c := .intro hK hcK
  have i : IntegrableOn (fun z ↦ f z * c z) K :=
    hf.integrable_mul (q := 2) ((hc.memLp_of_hasCompactSupport hs).restrict _)
  simp only [add_mul, mul_assoc]
  rw [integral_add ((i.integrable_of_forall_notMem_eq_zero fun z hz ↦ by simp [hcK z hz]).const_mul
    a) ((hc.integrable_of_hasCompactSupport hs).const_mul b), integral_const_mul,
    integral_const_mul, h0, mul_zero, add_zero]

/-- Affine functions with a nonnegative slope of subsolutions are subsolutions. -/
theorem IsKineticSub.const_mul_add (h : IsKineticSub U f H S g) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    IsKineticSub U (fun z ↦ a * f z + b) (fun z ↦ a • H z) (fun z ↦ a • S z)
      (fun z ↦ a * g z) := by
  have hm (K) (hK : K ⊆ U) (hKc : IsCompact K) :
      MemLp (fun z ↦ a * f z + b) 2 (volume.restrict K) := by
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
    exact ((h.memLp K hK hKc).const_mul a).add (memLp_const b)
  refine ⟨hm, fun K hK hKc ↦ (h.memLp_grad K hK hKc).const_smul a,
    fun K hK hKc ↦ (h.memLp_flux K hK hKc).const_smul a,
    fun K hK hKc ↦ (h.integrableOn K hK hKc).const_mul a, fun φ hφ w ↦ ?_, fun φ hφ h0 ↦ ?_⟩
  all_goals
    have hK := hφ.hasCompactSupport.isCompact
    have hU := hφ.tsupport_subset
    have cφ := hφ.contDiff
  · rw [integral_const_mul_add_mul hK (h.memLp _ hU hK) (c := fun z ↦ inner ℝ (vGrad φ z) w)
      (by fun_prop) (fun z hz ↦ by simp [vGrad_of_notMem_tsupport hz])
      (integral_inner_vGrad_eq_zero (cφ.of_le (by simp)) hφ.hasCompactSupport w),
      h.weakGrad φ hφ w]
    simp only [real_inner_smul_left, mul_left_comm _ a, integral_const_mul, mul_neg]
  · rw [hφ.integral_add_eq (S := fun z ↦ a • S z) (hm _ hU hK)
        ((h.memLp_flux _ hU hK).const_smul a),
      integral_const_mul_add_mul hK (h.memLp _ hU hK) (continuous_transport cφ)
      (fun z ↦ transport_of_notMem_tsupport)
      (integral_transport_eq_zero (cφ.of_le (by simp)) hφ.hasCompactSupport)]
    have h1 := mul_le_mul_of_nonneg_left (h.le φ hφ h0) ha
    rw [hφ.integral_add_eq (h.memLp _ hU hK) (h.memLp_flux _ hU hK)] at h1
    simp only [real_inner_smul_left, mul_assoc, integral_const_mul]
    linarith

/-- **Affine functions of subsolutions** with a nonnegative slope. -/
theorem IsEllipticSub.const_mul_add {U : Set (Phase d)} {lam Lam : ℝ} {f G : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsEllipticSub U lam Lam f H S G) {a : ℝ}
    (ha : 0 ≤ a) (b : ℝ) : IsEllipticSub U lam Lam (fun z ↦ a * f z + b) (fun z ↦ a • H z)
      (fun z ↦ a • S z) (fun z ↦ a * G z) := by
  refine ⟨?_, h.flux.lower.mono fun z hz ↦ ?_, h.flux.upper.mono fun z hz ↦ ?_⟩
  · convert h.sub.const_mul_add ha b using 2 with z
    rw [norm_smul, Real.norm_of_nonneg ha]
    ring
  · rw [norm_smul, mul_pow, Real.norm_of_nonneg ha, real_inner_smul_left, real_inner_smul_right]
    nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg a)]
  · rw [norm_smul, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg a)

/-- The pullback of a kinetic subsolution under `T_{z,r}`; the source is multiplied by `r²`. -/
theorem IsKineticSub.comp_map (h : IsKineticSub U f H S g) (hr : 0 < r)
    (hV : MapsTo ((kinetic d).map z r) V U) :
    IsKineticSub V (f ∘ (kinetic d).map z r) (fun y ↦ r • H ((kinetic d).map z r y))
      (fun y ↦ r • S ((kinetic d).map z r y)) (fun y ↦ r ^ 2 * g ((kinetic d).map z r y)) := by
  have hm {E : Type} [NormedAddCommGroup E] {p : ℝ≥0∞} {u : Phase d → E}
      (hu : ∀ K ⊆ U, IsCompact K → MemLp u p (volume.restrict K)) (K) (hK : K ⊆ V)
      (hKc : IsCompact K) : MemLp (u ∘ (kinetic d).map z r) p (volume.restrict K) :=
    (kinetic d).memLp_comp_map hr (mapsTo_image _ K) (hu _ (hV.mono_left hK).image_subset
      (hKc.image (contDiff_kinetic_map z r).continuous))
  refine ⟨hm h.memLp, fun K hK hKc ↦ (hm h.memLp_grad K hK hKc).const_smul r,
    fun K hK hKc ↦ (hm h.memLp_flux K hK hKc).const_smul r,
    fun K hK hKc ↦ (memLp_one_iff_integrable.1 (hm (fun K hK hKc ↦
      memLp_one_iff_integrable.2 (h.integrableOn K hK hKc)) K hK hKc)).const_mul (r ^ 2),
    fun φ hφ w ↦ ?_, fun φ hφ h0 ↦ ?_⟩
  all_goals
    obtain ⟨ψ, hψ, rfl⟩ := hφ.exists_comp_map hr hV
    have dψ := hψ.contDiff.differentiable (by simp)
  · have h1 := (kinetic d).integral_comp_map (z := z) hr fun q ↦ r * (f q * inner ℝ (vGrad ψ q) w)
    have h2 := (kinetic d).integral_comp_map (z := z) hr fun q ↦ r * (ψ q * inner ℝ (H q) w)
    simp only [vGrad_comp_map dψ, real_inner_smul_left, Function.comp_apply, mul_left_comm _ r]
    rw [h1, h2, integral_const_mul, integral_const_mul, h.weakGrad ψ hψ w]
    ring
  · have hψ0 (q) : 0 ≤ ψ q := by
      obtain ⟨y, rfl⟩ := (kinetic d).surjective_map z r hr q
      exact h0 y
    have h1 := (kinetic d).integral_comp_map (z := z) hr fun q ↦
      r ^ 2 * (-(f q * transport ψ q) + inner ℝ (S q) (vGrad ψ q))
    have h2 := (kinetic d).integral_comp_map (z := z) hr fun q ↦ r ^ 2 * (g q * ψ q)
    have h3 := h.le ψ hψ hψ0
    calc _ = ∫ y, r ^ 2 * (-(f ((kinetic d).map z r y) * transport ψ ((kinetic d).map z r y)) +
          inner ℝ (S ((kinetic d).map z r y)) (vGrad ψ ((kinetic d).map z r y))) :=
        integral_congr_ae (.of_forall fun y ↦ by
          simp only [vGrad_comp_map dψ, transport_comp_map dψ, real_inner_smul_left,
            real_inner_smul_right, Function.comp_apply]
          ring)
      _ ≤ ∫ y, r ^ 2 * (g ((kinetic d).map z r y) * ψ ((kinetic d).map z r y)) := by
        rw [h1, h2, integral_const_mul, integral_const_mul]
        gcongr
      _ = _ := by simp only [mul_assoc]

/-- **Scaling**: the pullback of a subsolution under `T_{z,r}` is a subsolution, for `r ≤ 1`. -/
theorem IsEllipticSub.comp_map {V U : Set (Phase d)} {lam Lam : ℝ} {f G : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsEllipticSub U lam Lam f H S G)
    (hLam : 0 ≤ Lam) {z : Phase d} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hV : MapsTo ((kinetic d).map z r) V U) :
    IsEllipticSub V lam Lam (f ∘ (kinetic d).map z r) (fun y ↦ r • H ((kinetic d).map z r y))
      (fun y ↦ r • S ((kinetic d).map z r y)) (fun y ↦ r ^ 2 * G ((kinetic d).map z r y)) := by
  have hs := h.sub.comp_map hr hV
  refine ⟨hs.mono_source (fun K hK hKc ↦ ?_) (.of_forall fun y ↦ ?_),
    ((kinetic d).ae_restrict_comp_map hr hV h.flux.lower).mono fun y hy ↦ ?_,
    ((kinetic d).ae_restrict_comp_map hr hV h.flux.upper).mono fun y hy ↦ ?_⟩
  · have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
    have i := ((hs.memLp_grad K hK hKc).integrable one_le_two).norm.const_mul Lam
    refine (i.add ((hs.integrableOn K hK hKc).sub (i.const_mul r))).congr (.of_forall fun y ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, norm_smul, Real.norm_of_nonneg hr.le]
    ring
  · rw [norm_smul, Real.norm_of_nonneg hr.le, mul_add]
    have : r ^ 2 * (Lam * ‖H ((kinetic d).map z r y)‖) ≤
      r * (Lam * ‖H ((kinetic d).map z r y)‖) := by gcongr; nlinarith
    linarith
  · rw [norm_smul, mul_pow, Real.norm_of_nonneg hr.le, real_inner_smul_left, real_inner_smul_right]
    nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg r)]
  · rw [norm_smul, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg r)

end Kinetic

end EllipticRegularity
