import PDEResLib.EllipticRegularity.Kinetic.Equation.Cutoff
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Kernel.Form

/-!
# Weak subsolutions of kinetic equations with jumps

Weak subsolutions of `(∂ₜ + v · ∇ₓ) f ≤ L f + h` for a jump operator `L` in the velocity variable.

## Main definitions

* `IsJumpSub s K U f h`: weak subsolutions on `U`.

## Main results

* `IsJumpSub.mono_source`, `IsJumpSub.congr_ae`, `IsJumpSub.const_smul`: the source may be
  increased, the functions may be changed on null sets and multiplied by nonnegative constants.
* `IsJumpSub.sub`: subtraction of a regular function.
-/

open MeasureTheory Set Filter Topology Metric Function PDEResLib
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s lam Lam R : ℝ} {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ}
  {U V : Set (Phase d)} {f g h h' : Phase d → ℝ}

/-- Functions of locally finite energy on `U` have locally finite energy on smaller sets. -/
theorem HasLocalVelocityEnergy.mono (hf : HasLocalVelocityEnergy s U f) (hV : V ⊆ U) :
    HasLocalVelocityEnergy s V f :=
  ⟨hf.aestronglyMeasurable, hf.exists_bound, fun χ hχ ↦ hf.velocityNorm_mul_ne_top χ (hχ.mono hV)⟩

/-- Locally finite energy depends only on the class of the function. -/
theorem HasLocalVelocityEnergy.congr_ae (hf : HasLocalVelocityEnergy s U f) (h : f =ᵐ[volume] g) :
    HasLocalVelocityEnergy s U g := by
  obtain ⟨M, hM⟩ := hf.exists_bound
  refine ⟨hf.aestronglyMeasurable.congr h, ⟨M, ?_⟩, fun χ hχ ↦ ?_⟩
  · filter_upwards [hM, h] with z h1 h2 using h2 ▸ h1
  · exact (velocityNorm_congr_ae (h.mono fun z hz ↦ by simp only [hz])).symm.trans_ne
      (hf.velocityNorm_mul_ne_top χ hχ)

/-- Functions of locally finite energy are square integrable on compact sets. -/
theorem HasLocalVelocityEnergy.memLp (hf : HasLocalVelocityEnergy s U f) {k : Set (Phase d)}
    (hk : IsCompact k) : MemLp f 2 (volume.restrict k) := by
  obtain ⟨M, hM⟩ := hf.exists_bound
  have : IsFiniteMeasure (volume.restrict k) := isFiniteMeasure_restrict.2 hk.measure_lt_top.ne
  exact .of_bound hf.aestronglyMeasurable.restrict M (ae_restrict_of_ae hM)

/-- The form depends only on the class of the first argument. -/
theorem jumpForm_congr_left (h : f =ᵐ[volume] g) (φ : Phase d → ℝ) :
    jumpForm K f φ = jumpForm K g φ := by
  have e (n : ℕ) : smoothing n f = smoothing n g := convolution_congr _ .rfl h
  simp only [jumpForm, e]

/-- The form depends only on the class of the second argument. -/
theorem jumpForm_congr_right (h : f =ᵐ[volume] g) (φ : Phase d → ℝ) :
    jumpForm K φ f = jumpForm K φ g := by
  have e (u : Phase d → ℝ) : ∫ z, u z * f z = ∫ z, u z * g z :=
    integral_congr_ae (h.mono fun z hz ↦ by simp only [hz])
  simp only [jumpForm, e]

/-- Integration by parts for the transport derivative. -/
theorem _root_.EllipticRegularity.Kinetic.integral_mul_transport_eq {u φ : Phase d → ℝ}
    (hu : ContDiff ℝ 1 u) (hφ : IsTest U φ) :
    ∫ z, u z * transport φ z = -∫ z, transport u z * φ z := by
  have hφ1 := hφ.contDiff.of_le (m := 1) (by simp)
  have hs := hφ.hasCompactSupport
  have cT := hu.continuous_transport_vGrad.1
  have cT' := hφ1.continuous_transport_vGrad.1
  have cu := hu.continuous
  have cφ := hφ1.continuous
  have i1 : Integrable fun z ↦ u z * transport φ z := (cu.mul cT').integrable_of_hasCompactSupport
    (.intro hs fun z hz ↦ by simp [transport_of_notMem_tsupport hz])
  have i2 : Integrable fun z ↦ transport u z * φ z :=
    (cT.mul cφ).integrable_of_hasCompactSupport hs.mul_left
  rw [eq_neg_iff_add_eq_zero, ← integral_add i1 i2, ← integral_transport_eq_zero (hφ1.mul hu)
    hs.mul_right]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [transport_mul (hφ1.differentiable one_ne_zero z) (hu.differentiable one_ne_zero z)]
  ring

/-- **Weak subsolutions** of `(∂ₜ + v · ∇ₓ) f ≤ L f + h` on `U`. The function is bounded on all of
phase space, because `L f` depends on all velocities. -/
structure IsJumpSub (s : ℝ) (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (U : Set (Phase d))
    (f h : Phase d → ℝ) : Prop where
  /-- The function is bounded, with locally finite energy. -/
  energy : HasLocalVelocityEnergy s U f
  /-- The source is locally square integrable. -/
  memLp_source : ∀ k ⊆ U, IsCompact k → MemLp h 2 (volume.restrict k)
  /-- The differential inequality. -/
  le : ∀ φ, IsTest U φ → (∀ z, 0 ≤ φ z) →
    -(∫ z, f z * transport φ z) + jumpForm K f φ ≤ ∫ z, h z * φ z

/-- Subsolutions restrict to smaller sets. -/
theorem IsJumpSub.mono (hf : IsJumpSub s K U f h) (hV : V ⊆ U) : IsJumpSub s K V f h :=
  ⟨hf.energy.mono hV, fun k hk ↦ hf.memLp_source k (hk.trans hV), fun φ hφ ↦ hf.le φ (hφ.mono hV)⟩

/-- The product of the source and a bounded function supported in a compact subset of `U` is
integrable. -/
theorem IsJumpSub.integrable_source_mul (hf : IsJumpSub s K U f h) {φ : Phase d → ℝ}
    (hφ : IsTest U φ) : Integrable fun z ↦ h z * φ z :=
  integrable_mul_of_support hφ.hasCompactSupport (hf.memLp_source _ hφ.tsupport_subset
    hφ.hasCompactSupport) hφ.contDiff.continuous fun _ ↦ image_eq_zero_of_notMem_tsupport

/-- The source may be increased. -/
theorem IsJumpSub.mono_source (hf : IsJumpSub s K U f h)
    (hh' : ∀ k ⊆ U, IsCompact k → MemLp h' 2 (volume.restrict k))
    (hle : ∀ᵐ z ∂volume.restrict U, h z ≤ h' z) : IsJumpSub s K U f h' := by
  refine ⟨hf.energy, hh', fun φ hφ h0 ↦ (hf.le φ hφ h0).trans ?_⟩
  have hU := hφ.tsupport_subset
  have hk := hφ.hasCompactSupport
  refine integral_mono_ae (hf.integrable_source_mul hφ) (integrable_mul_of_support hk
    (hh' _ hU hk) hφ.contDiff.continuous fun _ ↦ image_eq_zero_of_notMem_tsupport) ?_
  filter_upwards [(ae_restrict_iff' (isClosed_tsupport φ).measurableSet).1
    (ae_restrict_of_ae_restrict_of_subset hU hle)] with z hz
  by_cases h : z ∈ tsupport φ
  · exact mul_le_mul_of_nonneg_right (hz h) (h0 z)
  · simp [image_eq_zero_of_notMem_tsupport h]

/-- The notion depends only on the classes of the functions. -/
theorem IsJumpSub.congr_ae (hf : IsJumpSub s K U f h) (hg : f =ᵐ[volume] g)
    (hh : h =ᵐ[volume.restrict U] h') : IsJumpSub s K U g h' := by
  refine IsJumpSub.mono_source (h := h) ⟨hf.energy.congr_ae hg, hf.memLp_source, fun φ hφ h0 ↦ ?_⟩
    (fun k hk hkc ↦ (hf.memLp_source k hk hkc).ae_eq (ae_restrict_of_ae_restrict_of_subset hk hh))
    hh.le
  rw [← jumpForm_congr_left hg φ,
    ← integral_congr_ae (hg.mono fun z hz ↦ congrArg (· * transport φ z) hz)]
  exact hf.le φ hφ h0

/-- Multiples by nonnegative constants. -/
theorem IsJumpSub.const_smul (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hU : IsOpen U) (hUR : U ⊆ velocityBall d R)
    (hf : IsJumpSub s K U f h) {a : ℝ} (ha : 0 ≤ a) : IsJumpSub s K U (a • f) (a • h) := by
  refine ⟨hf.energy.const_smul a, fun k hk hkc ↦ (hf.memLp_source k hk hkc).const_smul a,
    fun φ hφ h0 ↦ ?_⟩
  rw [jumpForm_const_smul_left hs hs1 hLam hK hU hUR hf.energy a (hφ.isEnergyTest hs hs1)]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left (hf.le φ hφ h0) ha]

/-- The jump operator of a regular function is locally square integrable. -/
theorem IsJumpKernel.memLp_jumpOperator (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) {φ : Phase d → ℝ} (hφ : Continuous φ) {N : ℝ}
    (hN : ∀ z w, |velocitySecondDiff φ z w| ≤ N * min 1 (‖w‖ ^ 2)) {k : Set (Phase d)}
    (hk : IsCompact k) (hkR : k ⊆ velocityBall d R) :
    MemLp (jumpOperator K φ) 2 (volume.restrict k) := by
  obtain ⟨C, -, hC⟩ := IsJumpKernel.exists_abs_jumpOperator_le hs hs1 hLam
  have : IsFiniteMeasure (volume.restrict k) := isFiniteMeasure_restrict.2 hk.measure_lt_top.ne
  refine .of_bound (measurable_jumpOperator hK.measurable hφ.measurable).aestronglyMeasurable
    (C * max N 0) ((ae_restrict_mem hk.measurableSet).mono fun z hz ↦
      hC hK φ z _ (hkR hz) (le_max_right _ _) (.of_forall fun w ↦ (hN z w).trans ?_))
  gcongr
  exact le_max_left _ _

/-- The form of the difference of `f` and a regular function. -/
theorem IsJumpKernel.jumpForm_sub_eq (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hU : IsOpen U) (hUR : U ⊆ velocityBall d R)
    (hf : HasLocalVelocityEnergy s U f) {φ ψ : Phase d → ℝ} (eφ : HasLocalVelocityEnergy s U φ)
    (hφ : Continuous φ) {N : ℝ} (hN : ∀ z w, |velocitySecondDiff φ z w| ≤ N * min 1 (‖w‖ ^ 2))
    (hψ : IsTest U ψ) : HasLocalVelocityEnergy s U (f - φ) ∧
      jumpForm K (f - φ) ψ = jumpForm K f ψ + ∫ z, jumpOperator K φ z * ψ z := by
  have tψ := hψ.isEnergyTest hs hs1
  have e : f - φ = f + (-1 : ℝ) • φ := by simp [sub_eq_add_neg]
  rw [e, jumpForm_add_left hs hs1 hLam hK hU hUR hf (eφ.const_smul _) tψ,
    jumpForm_const_smul_left hs hs1 hLam hK hU hUR eφ _ tψ, hK.jumpForm_eq_integral hs hs1 hLam hφ
      hN (hψ.contDiff.continuous.integrable_of_hasCompactSupport hψ.hasCompactSupport)
      ((subset_tsupport ψ).trans (hψ.tsupport_subset.trans hUR))]
  exact ⟨hf.add (eφ.const_smul _), by ring⟩

/-- **Subtraction of a regular function** `φ`: the source changes by `L φ - (∂ₜ + v · ∇ₓ) φ`. -/
theorem IsJumpSub.sub (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hU : IsOpen U) (hUR : U ⊆ velocityBall d R)
    (hf : IsJumpSub s K U f h) {φ : Phase d → ℝ} (hφ : ContDiff ℝ 1 φ) {M N : ℝ}
    (hM : ∀ z, |φ z| ≤ M) (hN : ∀ z w, |velocitySecondDiff φ z w| ≤ N * min 1 (‖w‖ ^ 2)) :
    IsJumpSub s K U (f - φ) fun z ↦ h z + jumpOperator K φ z - transport φ z := by
  have eφ := hasLocalVelocityEnergy_of_contDiff (U := U) hs hs1 hφ hM
  have cT := hφ.continuous_transport_vGrad.1
  have hL {k} (hk : k ⊆ U) (hkc : IsCompact k) :=
    hK.memLp_jumpOperator hs hs1 hLam hφ.continuous hN hkc (hk.trans hUR)
  have hT {k : Set (Phase d)} (hkc : IsCompact k) : MemLp (transport φ) 2 (volume.restrict k) :=
    memLp_restrict_of_continuousOn hkc cT.continuousOn
  have key {ψ : Phase d → ℝ} (hψ : IsTest U ψ) :=
    hK.jumpForm_sub_eq hs hs1 hLam hU hUR hf.energy eφ hφ.continuous hN hψ
  refine ⟨(key (ψ := 0) ⟨contDiff_const, .zero, by simp⟩).1, fun k hk hkc ↦
    ((hf.memLp_source k hk hkc).add (hL hk hkc)).sub (hT hkc), fun ψ hψ h0 ↦ ?_⟩
  have hk := hψ.hasCompactSupport
  have cψ := hψ.contDiff.continuous
  have h1 (z) (hz : z ∉ tsupport ψ) : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
  have h2 (z) (hz : z ∉ tsupport ψ) : transport ψ z = 0 := transport_of_notMem_tsupport hz
  have cψ' := continuous_transport hψ.contDiff
  have i1 := hf.integrable_source_mul hψ
  have i2 := integrable_mul_of_support hk (hL hψ.tsupport_subset hk) cψ h1
  simp only [(key hψ).2, Pi.sub_apply, sub_mul, add_mul]
  rw [integral_sub (integrable_mul_of_support hk (hf.energy.memLp hk) cψ' h2)
      (integrable_mul_of_support hk (eφ.memLp hk) cψ' h2), integral_mul_transport_eq hφ hψ,
    integral_sub (i1.fun_add i2) (integrable_mul_of_support hk (hT hk) cψ h1), integral_add i1 i2]
  linarith [hf.le ψ hψ h0]

end EllipticRegularity.Kinetic.Nonlocal
