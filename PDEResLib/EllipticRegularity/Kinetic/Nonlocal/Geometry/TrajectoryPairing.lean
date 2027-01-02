import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Geometry.TrajectoryDual
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Product.Sobolev
import PDEResLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-!
# The excess over the averages in weak form

The pairing of the excess `g - trajectoryAverage s ϱ g` with a test function `ζ` is, up to an error
bounded by the energy, the pairing of `g` with the transport derivative of the dual of `ζ`. Both
the error and the energy of the dual are bounded by the norm of `ζ` in `Lᑫ` with `q < 2`.

## Main results

* `exists_seq_isTest_tendsto`: approximation by test functions with controlled energy.
* `exists_trajectoryDual_bounds`: the bounds of the energy of the dual and of the error.
* `enorm_integral_mul_sub_add_le`: the weak form of the representation.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s : ℝ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- Mollifications of functions with compact support are test functions. -/
theorem _root_.EllipticRegularity.Kinetic.IsTest.mollify {U V k : Set (Phase d)}
    {ρ f : Phase d → ℝ} (hρ : IsTest U ρ) (hk : IsCompact k) (hf : LocallyIntegrable f)
    (h0 : ∀ z ∉ k, f z = 0) (hV : ∀ c ∈ U, ∀ w ∈ k, kmul (kinv c) w ∈ V) :
    IsTest V (mollify ρ f) := by
  have hK : IsCompact ((fun q : Phase d × Phase d ↦ kmul (kinv q.1) q.2) '' (tsupport ρ ×ˢ k)) :=
    (hρ.hasCompactSupport.isCompact.prod hk).image (by fun_prop)
  refine .of_forall_notMem (contDiff_mollify hρ.contDiff hρ.hasCompactSupport hf) hK
    (image_subset_iff.2 fun q hq ↦ hV _ (hρ.tsupport_subset hq.1) _ hq.2)
      fun z hz ↦ integral_eq_zero_of_ae (.of_forall fun w ↦ ?_)
  by_cases hw : w ∈ k
  · refine smul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun h ↦
      hz ⟨(_, w), ⟨h, hw⟩, ?_⟩) _
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [kmul, kinv] <;> module
  · simp [h0 w hw]

/-- Functions with compact support in an open set are limits of test functions, in all `Lᵖ`, with
controlled energy. -/
theorem exists_seq_isTest_tendsto {V k : Set (Phase d)} (hV : IsOpen V) (hk : IsCompact k)
    (hkV : k ⊆ V) {f : Phase d → ℝ} (hf : Integrable f) (h0 : ∀ z ∉ k, f z = 0) :
    ∃ G : ℕ → Phase d → ℝ, (∀ n, IsTest V (G n)) ∧
      (∀ p, 1 ≤ p → p ≠ ⊤ → MemLp f p volume →
        Tendsto (fun n ↦ eLpNorm (G n - f) p volume) atTop (𝓝 0)) ∧
      (∀ n s, velocityNorm s (G n) ≤ velocityNorm s f) ∧ ((∀ z, 0 ≤ f z) → ∀ n z, 0 ≤ G n z) := by
  have hW : {c : Phase d | ∀ w ∈ k, kmul (kinv c) w ∈ V} ∈ 𝓝 0 :=
    hk.eventually_forall_of_forall_eventually fun z hz ↦
      ((by fun_prop : Continuous fun q : Phase d × Phase d ↦ kmul (kinv q.1) q.2).tendsto
        (0, z)).eventually (hV.mem_nhds (by simpa [kinv, kmul] using hkV hz))
  obtain ⟨N, ρ, hρ, hρ0, hρ1, hN, h⟩ := exists_seq_isTest isCompact_singleton isOpen_interior
    (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hW))
  exact ⟨fun n ↦ mollify (ρ n) f, fun n ↦ (hρ n).mollify hk hf.locallyIntegrable h0 fun c hc ↦
      interior_subset (kmul_zero c ▸ h n 0 rfl c hc),
    fun p hp hp' hfp ↦ tendsto_eLpNorm_mollify_sub hρ hρ0 hρ1 hN hf hp hp' hfp,
    fun n s ↦ velocityNorm_mollify_le (hρ n) (hρ0 n) (hρ1 n) hf,
    fun hf0 n z ↦ integral_nonneg fun w ↦ mul_nonneg (hρ0 n _) (hf0 w)⟩

/-- The error of the representation along the curves. -/
def trajectoryError (s ϱ : ℝ) (G : Phase d → ℝ) (z : Phase d) : ℝ :=
  G z - trajectoryAverage s ϱ G z - ∫ x, scaleWeight s x *
    transport G (kmul z (trajectory s x.1 x.2)) ∂scaleMeasure d ϱ

/-- The error is a measurable function. -/
theorem measurable_trajectoryError (s ϱ : ℝ) {G : Phase d → ℝ} (hG : ContDiff ℝ ∞ G) :
    Measurable (trajectoryError s ϱ G) := by
  have hψ := (contDiff_trajectoryWeight (d := d)).continuous.measurable
  have hG' := hG.continuous.measurable
  have hT := (continuous_transport hG).measurable
  exact (hG'.sub (by fun_prop : Measurable fun q : Phase d × (𝔼 d) × 𝔼 d ↦ trajectoryWeight d q.2 *
    G (kmul q.1 (trajectory s ϱ q.2))).stronglyMeasurable.integral_prod_right'.measurable).sub
      (by fun_prop : Measurable fun q : Phase d × ℝ × (𝔼 d) × 𝔼 d ↦ scaleWeight s q.2 * transport G
        (kmul q.1 (trajectory s q.2.1 q.2.2))).stronglyMeasurable.integral_prod_right'.measurable

/-- The map `(y, c) ↦ y ∘ c⁻¹` is a convolution kernel. -/
theorem isKernel_kmul_kinv :
    PDEResLib.KernelConvolution.IsKernel volume fun y c : Phase d ↦ kmul y (kinv c) where
  measurable := by fun_prop
  left y := (measurePreserving_kmul_left y).comp measurePreserving_kinv
  right c := measurePreserving_kmul_right (kinv c)

/-- **Two bounds with a gain**: for some `p > 2` the energy of the dual is bounded by the norm in
the dual of `Lᵖ`, and the error of the representation is bounded in `Lᵖ` by the energy, with a
power of `ϱ`. -/
theorem exists_trajectoryDual_bounds (d : ℕ) (hs : 0 < s) (hs1 : s < 1) :
    ∃ p γ : ℝ, 2 < p ∧ 0 < γ ∧ ∀ N : ℝ, 0 < N → ∃ C : ℝ, 0 < C ∧ ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ N →
      (∀ (q : ℝ≥0∞) (U : Set (Phase d)) (ζ : Phase d → ℝ), (ENNReal.ofReal p).HolderConjugate q →
        IsTest U ζ → velocityNorm s (trajectoryDual s ϱ ζ) ≤
          ENNReal.ofReal (C * ϱ ^ γ) * eLpNorm ζ q volume) ∧
      ∀ G : Phase d → ℝ, ContDiff ℝ ∞ G → eLpNorm (trajectoryError s ϱ G) (ENNReal.ofReal p)
        volume ≤ ENNReal.ofReal (C * ϱ ^ γ) * eLpNorm (velocityQuotient s G) 2 volume := by
  obtain ⟨p, hp, h⟩ := exists_eLpNorm_lintegral_trajectory_le d hs hs
  refine ⟨p, s / 2, hp, by positivity, fun N hN ↦ ?_⟩
  obtain ⟨C₀, hC₀, h0⟩ := h N
  obtain ⟨C₁, hC₁, h1⟩ := exists_enorm_sub_trajectoryAverage_le d hs hs1
  obtain ⟨C₂, hC₂, h2⟩ := exists_velocityNorm_trajectoryDual_le d hs hs1 hN
  refine ⟨(C₂ + C₁) * C₀, by positivity, fun ϱ hϱ hϱN ↦ ⟨fun q U ζ hq hζ ↦ ?_, fun G hG ↦ ?_⟩⟩
  · have h3 := h0 _ isKernel_kmul_kinv ϱ (fun z ↦ ‖ζ z‖ₑ) q 2 hϱ hϱN
      (hζ.memLp q).aestronglyMeasurable.eNorm
      (ENNReal.HolderConjugate.one_le q (ENNReal.ofReal p)) (by
        rw [add_left_comm, add_comm q⁻¹, hq.inv_add_inv_eq_one, add_comm])
    rw [eLpNorm_eNorm _ (hζ.memLp q).aestronglyMeasurable] at h3
    grw [h2 ϱ U ζ hϱN hζ, show eLpNorm (trajectoryMass s ϱ ζ) 2 volume ≤ _ from h3,
      ← mul_assoc, ← ENNReal.ofReal_mul hC₂.le, mul_assoc (C₂ + _),
      ← le_add_of_nonneg_right hC₁.le]
  · have h3 := h0 _ isKernel_kmul ϱ (velocityDensity s G) 2 (ENNReal.ofReal p) hϱ hϱN
      (measurable_velocityDensity hG.continuous).aemeasurable one_le_two (by
        rw [← add_assoc, ENNReal.inv_two_add_inv_two])
    rw [eLpNorm_velocityDensity hG.continuous] at h3
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (g := fun z ↦ ∫⁻ x in trajectorySet d ϱ,
      ENNReal.ofReal (x.1 ^ (s - 1)) * velocityDensity s G (kmul z (trajectory s x.1 x.2))) _
        (measurable_trajectoryError s ϱ hG).aestronglyMeasurable
          (.of_forall fun z ↦ h1 G ϱ z hG hϱ)).trans ?_
    grw [h3, ← mul_assoc, ← ENNReal.ofReal_mul hC₁.le, mul_assoc (C₂ + _),
      ← le_add_of_nonneg_left hC₂.le]

/-! ### The weak form -/

/-- Averages of functions in `L²` are in `L²`. -/
theorem memLp_trajectoryAverage {f : Phase d → ℝ} (hf : MemLp f 2 volume) (r : ℝ) :
    MemLp (trajectoryAverage s r f) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((eLpNorm_trajectoryAverage_le
    hf.aestronglyMeasurable r one_le_two).trans_lt hf.eLpNorm_lt_top)

/-- The weak form of the representation for smooth functions with compact support. -/
private theorem enorm_integral_mul_sub_add_le_of_contDiff (hs : 0 < s) (ϱ : ℝ) {p q B : ℝ≥0∞}
    [p.HolderConjugate q] {b : ℝ} {V : Set (Phase d)} {ζ G : Phase d → ℝ}
    (hζ : IsTest (velocityBall d b) ζ)
    (hG : IsTest V G) (hB : eLpNorm (trajectoryError s ϱ G) p volume ≤ B) :
    ‖(∫ z, ζ z * (G z - trajectoryAverage s ϱ G z)) +
      ∫ z, G z * transport (trajectoryDual s ϱ ζ) z‖ₑ ≤ B * eLpNorm ζ q volume := by
  have hG2 := hG.memLp 2
  obtain ⟨h1, h2⟩ := integral_trajectoryDual_mul hs ϱ hζ hG.transport
  have h3 : Integrable fun z ↦ ζ z * (G z - trajectoryAverage s ϱ G z) :=
    (hζ.memLp 2).integrable_mul (hG2.sub (memLp_trajectoryAverage hG2 ϱ))
  rw [integral_mul_transport_eq (hG.contDiff.of_le (by simp)) (hζ.trajectoryDual hs le_rfl), ← h2,
    ← sub_eq_add_neg, ← integral_sub h3 h1]
  simp_rw [← mul_sub]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ((PDEResLib.lintegral_enorm_mul_le_eLpNorm_mul
    (p := q) (q := p) (hζ.memLp q).aestronglyMeasurable
      (measurable_trajectoryError s ϱ hG.contDiff).aestronglyMeasurable).trans ?_)
  rw [mul_comm]
  exact mul_le_mul_left hB _

/-- **The weak form of the representation** for functions of finite energy with compact
support. -/
theorem enorm_integral_mul_sub_add_le (hs : 0 < s) (ϱ : ℝ) {p q B : ℝ≥0∞} [p.HolderConjugate q]
    (hB : ∀ G : Phase d → ℝ, ContDiff ℝ ∞ G → eLpNorm (trajectoryError s ϱ G) p volume ≤
      B * eLpNorm (velocityQuotient s G) 2 volume) {b : ℝ} {V : Set (Phase d)}
    {ζ g : Phase d → ℝ} (hζ : IsTest (velocityBall d b) ζ) (hg : IsEnergyTest s V g) :
    ‖(∫ z, ζ z * (g z - trajectoryAverage s ϱ g z)) +
      ∫ z, g z * transport (trajectoryDual s ϱ ζ) z‖ₑ ≤
        B * velocityNorm s g * eLpNorm ζ q volume := by
  have hg2 := memLp_of_velocityNorm_ne_top hg.velocityNorm_ne_top
  obtain ⟨G, hG, hl, hE, -⟩ := exists_seq_isTest_tendsto isOpen_univ hg.hasCompactSupport
    (subset_univ _) hg.integrable fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
  have hl := hl 2 one_le_two ENNReal.ofNat_ne_top hg2
  have hG2 (n) := (hG n).memLp 2
  have hT2 := (hζ.trajectoryDual hs (ϱ := ϱ) le_rfl).transport.memLp 2
  have hl' : Tendsto (fun n ↦ eLpNorm ((G n - trajectoryAverage s ϱ (G n)) -
      (g - trajectoryAverage s ϱ g)) 2 volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hl.add hl) (fun _ ↦ zero_le) fun n ↦ ?_
    rw [sub_sub_sub_comm]
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add_right ?_ _)
    rw [← eLpNorm_congr_ae (trajectoryAverage_sub_ae (memLp_one_iff_integrable.1 ((hG n).memLp 1))
      hg.integrable ϱ)]
    exact eLpNorm_trajectoryAverage_le ((hG2 n).sub hg2).aestronglyMeasurable ϱ one_le_two
  refine le_of_tendsto' ((L2Convergence.tendsto_integral_mul (fun _ ↦ hζ.memLp 2)
    (fun n ↦ (hG2 n).sub (memLp_trajectoryAverage (hG2 n) ϱ)) (hζ.memLp 2)
      (hg2.sub (memLp_trajectoryAverage hg2 ϱ)) (by simp) hl').add
        (L2Convergence.tendsto_integral_mul hG2 (fun _ ↦ hT2) hg2 hT2 hl (by simp))).eNorm
          fun n ↦ ?_
  refine (enorm_integral_mul_sub_add_le_of_contDiff (q := q) hs ϱ hζ (hG n)
    (hB _ (hG n).contDiff)).trans ?_
  gcongr
  exact le_add_self.trans (hE n s)

end EllipticRegularity.Kinetic.Nonlocal
