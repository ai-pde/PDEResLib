import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Equation.PositivePart

/-!
# Truncation and energy of subsolutions with jumps

A nonnegative subsolution that vanishes outside a compact set is a subsolution for all velocities:
the jumps into the compact set only help. So the chain rule with `β(r) = r²/2` can be used without a
cutoff, and it gives the energy inequality.

## Main results

* `IsJumpSub.extend`: extension of subsolutions with compact support.
* `IsJumpSub.truncation`: `(f - φ)₊` is a subsolution on all of `{|v| < R}` if it vanishes outside
  a compact subset of `U`.
* `IsJumpSub.energy_weight_le`, `IsJumpSub.energy_le`: the energy inequality.
* `IsJumpSub.ae_eq_zero`: a comparison principle.
* `IsJumpSub.exists_velocityNorm_le`: the energy bound by the measure of `{g > 0}`.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s lam Lam R : ℝ} {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ}
  {U k : Set (Phase d)} {f g h F : Phase d → ℝ}

/-- A cutoff that is equal to one near `k` does not change functions that vanish outside `k`. -/
private theorem cutoff_mul_eq {L : Set (Phase d)} {χ : Phase d → ℝ} (hkL : k ⊆ interior L)
    (hχL : ∀ z ∈ L, χ z = 1) (hgk : ∀ z ∉ k, g z = 0) (z : Phase d) : χ z * g z = g z :=
  (mul_eq_mul_of_support (v := fun _ ↦ 1) hgk
    (fun z hz ↦ hχL z (interior_subset (hkL hz))) z).trans (one_mul _)

/-- Functions of locally finite energy that vanish outside a compact subset of `U` are energy
tests. -/
theorem HasLocalVelocityEnergy.isEnergyTest (hf : HasLocalVelocityEnergy s U f) (hU : IsOpen U)
    (hk : IsCompact k) (hkU : k ⊆ U) (hfk : ∀ z ∉ k, f z = 0) : IsEnergyTest s U f := by
  obtain ⟨L, χ, -, hkL, -, hχ, -, hχL⟩ := exists_isTest_eq_one hk hU hkU
  exact funext (cutoff_mul_eq hkL hχL hfk) ▸ hf.isEnergyTest_mul hχ

/-- The form is nonpositive if the first argument is nonnegative and vanishes near the support of
the second. -/
theorem jumpForm_nonpos (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hU : IsOpen U) (hUR : U ⊆ velocityBall d R)
    (hf : HasLocalVelocityEnergy s U f) (h0 : ∀ᵐ z, 0 ≤ f z) (hfU : ∀ z ∈ U, f z = 0)
    (hg : IsEnergyTest s U g) (hg0 : ∀ z, 0 ≤ g z) : jumpForm K f g ≤ 0 := by
  have e0 : f =ᵐ[volume] fun z ↦ max (f z) 0 := h0.mono fun z hz ↦ (max_eq_left hz).symm
  rw [jumpForm_congr_left e0, jumpForm_eq_of_ae_eq_zero hs hs1 hLam hK hU hUR (hf.congr_ae e0)
    ((ae_restrict_mem hU.measurableSet).mono fun z hz ↦ by simp [hfU z hz]) hg]
  exact neg_nonpos.2 (integral_nonneg fun z ↦ mul_nonneg (integral_nonneg fun w ↦
    mul_nonneg (le_max_right _ _) (hK.nonneg z w)) (hg0 z))

/-- If a cutoff is equal to one near `k`, then its complement gives test functions outside `k`. -/
private theorem isTest_one_sub_mul {L : Set (Phase d)} {χ φ : Phase d → ℝ} (hkL : k ⊆ interior L)
    (hχ : ContDiff ℝ ∞ χ) (hχL : ∀ z ∈ L, χ z = 1) (hφ : IsTest U φ) :
    IsTest (U \ k) fun z ↦ (1 - χ z) * φ z := by
  have h1 := hφ.contDiff_mul (contDiff_const.sub hχ : ContDiff ℝ ∞ fun z ↦ 1 - χ z)
  refine ⟨h1.contDiff, h1.hasCompactSupport, subset_sdiff.2 ⟨h1.tsupport_subset,
      (disjoint_compl_left (a := interior L)).mono (closure_minimal (t := (interior L)ᶜ)
        (fun z hz h ↦ hz ?_) isOpen_interior.isClosed_compl) hkL⟩⟩
  simp [hχL z (interior_subset h)]

/-- The form does not decrease if the test function is multiplied by a cutoff that is equal to one
near the support of the nonnegative first argument. -/
private theorem jumpForm_le_cutoff_mul (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hU : IsOpen U) (hUR : U ⊆ velocityBall d R)
    (hg : HasLocalVelocityEnergy s U g) (hk : IsCompact k) (h0 : ∀ᵐ z, 0 ≤ g z)
    (hgk : ∀ z ∉ k, g z = 0) {L : Set (Phase d)} {χ φ : Phase d → ℝ} (hkL : k ⊆ interior L)
    (hχ : IsTest U χ) (hχ1 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1) (hχL : ∀ z ∈ L, χ z = 1)
    (hφ : IsTest U φ) (hφ0 : ∀ z, 0 ≤ φ z) :
    jumpForm K g φ ≤ jumpForm K g fun z ↦ χ z * φ z := by
  have h := isTest_one_sub_mul hkL hχ.contDiff hχL hφ
  have hneg := jumpForm_nonpos hs hs1 hLam hK (hU.sdiff hk.isClosed) (sdiff_subset.trans hUR)
    (hg.mono sdiff_subset) h0 (fun z hz ↦ hgk z hz.2) (h.isEnergyTest hs hs1)
      fun z ↦ mul_nonneg (sub_nonneg.2 (hχ1 z).2) (hφ0 z)
  have e : φ = (fun z ↦ χ z * φ z) + fun z ↦ (1 - χ z) * φ z := by funext z; simp; ring
  conv_lhs => rw [e, jumpForm_add_right hs hs1 hLam hK hU hUR hg
    ((hφ.contDiff_mul hχ.contDiff).isEnergyTest hs hs1)
    ((h.mono sdiff_subset).isEnergyTest hs hs1)]
  linarith

/-- A nonnegative subsolution on `U` that vanishes outside a compact subset of `U` is a subsolution
for all velocities in `B_R`. -/
theorem IsJumpSub.extend (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hU : IsOpen U) (hUR : U ⊆ velocityBall d R)
    (hg : IsJumpSub s K U g F) (hk : IsCompact k) (hkU : k ⊆ U) (h0 : ∀ᵐ z, 0 ≤ g z)
    (hgk : ∀ z ∉ k, g z = 0) (hFk : ∀ z ∉ k, F z = 0) : IsJumpSub s K (velocityBall d R) g F := by
  obtain ⟨M, hM⟩ := hg.energy.exists_bound
  obtain ⟨L, χ, hL, hkL, hLU, hχ, hχ1, hχL⟩ := exists_isTest_eq_one hk hU hkU
  have tg := hg.energy.isEnergyTest hU hk hkU hgk
  have eg := tg.hasLocalVelocityEnergy hs hs1 hM (velocityBall d R)
  refine ⟨eg, fun k' _ hk' ↦ ?_, fun φ hφ hφ0 ↦ ?_⟩
  · have hF : k.indicator F = F := indicator_eq_self.2 fun z hz ↦ by_contra fun h ↦ hz (hFk z h)
    exact (hF ▸ (memLp_indicator_iff_restrict hk.measurableSet.nullMeasurableSet).2
      (hg.memLp_source k hkU hk)).restrict k'
  have h1 := hχ.mul hφ
  have h2 := jumpForm_le_cutoff_mul hs hs1 hLam hK isOpen_velocityBall subset_rfl eg hk h0 hgk hkL
    (hχ.mono hUR) hχ1 hχL hφ hφ0
  have h3 := hg.le _ h1 fun z ↦ mul_nonneg (hχ1 z).1 (hφ0 z)
  have e1 (z) := mul_eq_mul_of_support (u := transport fun z ↦ χ z * φ z) (v := transport φ) hgk
    (fun z hz ↦ transport_congr <| by
      filter_upwards [isOpen_interior.mem_nhds (hkL hz)] with y hy
      rw [hχL y (interior_subset hy), one_mul]) z
  have e2 (z) : F z * (χ z * φ z) = F z * φ z := by
    linear_combination φ z * cutoff_mul_eq hkL hχL hFk z
  simp only [mul_comm (g _), e1, e2] at h3
  simp only [mul_comm (g _)]
  linarith

/-- **Truncation**: if `f ≤ φ` outside a compact subset `k` of `U`, then `(f - φ)₊` is a subsolution
for all velocities in `B_R`, with a source that vanishes where `f ≤ φ`. -/
theorem IsJumpSub.truncation (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hU : IsOpen U) (hUR : U ⊆ velocityBall d R)
    (hf : IsJumpSub s K U f h) {φ : Phase d → ℝ} (hφ : ContDiff ℝ 1 φ) {M N : ℝ}
    (hM : ∀ z, |φ z| ≤ M) (hN : ∀ z w, |velocitySecondDiff φ z w| ≤ N * min 1 (‖w‖ ^ 2))
    (hk : IsCompact k) (hkU : k ⊆ U) (hfk : ∀ᵐ z, z ∉ k → f z ≤ φ z) :
    IsJumpSub s K (velocityBall d R) (k.indicator fun z ↦ max (f z - φ z) 0)
      ((k ∩ {z | φ z < f z}).indicator fun z ↦ h z + jumpOperator K φ z - transport φ z) := by
  have h1 := (hf.sub hs hs1 hLam hK hU hUR hφ hM hN).posPart hs hs1 hLam hK hU hUR
  refine IsJumpSub.extend hs hs1 hLam hK hU hUR (h1.congr_ae ?_ (ae_restrict_of_ae ?_)) hk hkU
    (.of_forall fun z ↦ indicator_nonneg (fun _ _ ↦ le_max_right _ _) z)
    (fun z hz ↦ indicator_of_notMem hz _) fun z hz ↦ indicator_of_notMem (fun h ↦ hz (And.left h)) _
  · filter_upwards [hfk] with z hz
    by_cases h : z ∈ k
    · simp [h]
    · simpa [h] using hz h
  · filter_upwards [hfk] with z hz
    by_cases h : z ∈ k
    · simp [indicator, h]
    · simp [h, hz h]

/-- A smooth bounded function of time that is equal to `e^{-at}` near a compact set. -/
private theorem exists_time_weight (a : ℝ) (hk : IsCompact k) : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
    (∃ M, ∀ t, |θ t| ≤ M) ∧ ∀ z ∈ k, θ z.1 = Real.exp (-a * z.1) ∧
      deriv θ z.1 = -a * Real.exp (-a * z.1) := by
  obtain ⟨T, hT, hkT⟩ := hk.isBounded.subset_ball_lt 0 0
  let b : ContDiffBump (0 : ℝ) := ⟨T, T + 1, hT, by linarith⟩
  have hθ : ContDiff ℝ ∞ fun t ↦ Real.exp (-a * t) * b t := ContDiff.mul (by fun_prop) b.contDiff
  refine ⟨_, hθ, hθ.continuous.bounded_above_of_compact_support b.hasCompactSupport.mul_left,
    fun z hz ↦ ?_⟩
  have h : (fun t ↦ Real.exp (-a * t) * b t) =ᶠ[𝓝 z.1] fun t ↦ Real.exp (-a * t) := by
    filter_upwards [isOpen_ball.mem_nhds (show z.1 ∈ ball (0 : ℝ) T by
      simpa using (norm_fst_le z).trans_lt (by simpa using hkT hz))] with t ht
    rw [b.one_of_mem_closedBall (ball_subset_closedBall ht), mul_one]
  have h1 := ((hasDerivAt_id z.1).const_mul (-a)).exp
  exact ⟨h.eq_of_nhds, h.deriv_eq.trans (h1.deriv.trans (by simp [mul_comm]))⟩

/-- The transport derivative of the square of a function of time, times a cutoff. -/
private theorem transport_time_sq_mul {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {η : Phase d → ℝ}
    {z : Phase d} (hη : ∀ᶠ y in 𝓝 z, η y = 1) :
    transport (fun z ↦ θ z.1 ^ 2 * η z) z = 2 * (θ z.1 * deriv θ z.1) := by
  have h : (fun z ↦ θ z.1 ^ 2 * η z) =ᶠ[𝓝 z] fun z ↦ θ z.1 ^ 2 :=
    hη.mono fun y hy ↦ by simp only [hy, mul_one]
  have h1 := (hθ.differentiable (by simp) z.1).hasDerivAt.fun_pow 2
  rw [transport_congr h, transport_comp_real (Φ := fun t ↦ θ t ^ 2)
    (u := Prod.fst) h1.differentiableAt differentiableAt_fst, h1.deriv]
  simp [transport, fderiv_fst, mul_assoc]

/-- The subsolution inequality tested with `θ² g`. -/
private theorem IsJumpSub.integral_add_jumpForm_time_le (hs : 0 < s) (hs1 : s < 1)
    (hLam : 0 ≤ Lam) (hK : IsJumpKernel s lam Lam R K) (hU : IsOpen U) (hUR : U ⊆ velocityBall d R)
    (hg : IsJumpSub s K U g F) (hk : IsCompact k) (hkU : k ⊆ U) (h0 : ∀ᵐ z, 0 ≤ g z)
    (hgk : ∀ z ∉ k, g z = 0) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    -(∫ z, θ z.1 * deriv θ z.1 * g z ^ 2) + jumpForm K g (fun z ↦ θ z.1 * (θ z.1 * g z)) ≤
      ∫ z, θ z.1 ^ 2 * (F z * g z) := by
  obtain ⟨L, η, -, hkL, -, hη, hη1, hηL⟩ := exists_isTest_eq_one hk hU hkU
  have hd (r : ℝ) : deriv (fun r ↦ r ^ 2 / 2) r = r := by simp
  have h := hg.integral_comp_add_jumpForm_le hs hs1 hLam hK hU hUR
    (β := fun r ↦ r ^ 2 / 2) (by fun_prop) isClosed_Ici (convex_Ici 0) h0
    (fun r hr ↦ (hd r).symm ▸ hr) (hη.contDiff_mul ((hθ.comp contDiff_fst).pow 2))
    fun z ↦ mul_nonneg (sq_nonneg _) (hη1 z).1
  have e1 (z) : g z * (θ z.1 ^ 2 * η z) = θ z.1 * (θ z.1 * g z) := by
    linear_combination θ z.1 ^ 2 * cutoff_mul_eq hkL hηL hgk z
  have e2 (z) : g z ^ 2 / 2 * transport (fun z ↦ θ z.1 ^ 2 * η z) z =
      θ z.1 * deriv θ z.1 * g z ^ 2 := by
    linear_combination g z / 2 * mul_eq_mul_of_support hgk (fun z hz ↦ transport_time_sq_mul hθ
      (mem_of_superset (isOpen_interior.mem_nhds (hkL hz)) fun y hy ↦ hηL y (interior_subset hy))) z
  have e3 (z) : F z * (θ z.1 * (θ z.1 * g z)) = θ z.1 ^ 2 * (F z * g z) := by ring
  simpa only [hd, comp_apply, e1, e2, e3] using h

/-- **The energy inequality with a weight** `θ` that depends on time. -/
theorem IsJumpSub.energy_weight_le (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hg : IsJumpSub s K (velocityBall d R) g F)
    (hk : IsCompact k) (hkR : k ⊆ velocityBall d R) (h0 : ∀ᵐ z, 0 ≤ g z)
    (hgk : ∀ z ∉ k, g z = 0) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {M : ℝ} (hM : ∀ t, |θ t| ≤ M) :
    -(∫ z, θ z.1 * deriv θ z.1 * g z ^ 2) +
        lam * (eLpNorm (velocityQuotient s fun z ↦ θ z.1 * g z) 2 volume).toReal ^ 2 ≤
      Lam * (∫ z, (θ z.1 * g z) ^ 2) + ∫ z, θ z.1 ^ 2 * (F z * g z) := by
  have hB : IsOpen (velocityBall d R) := isOpen_velocityBall
  have cθ : ContDiff ℝ ∞ fun z : Phase d ↦ θ z.1 := hθ.comp contDiff_fst
  have hE := ((hg.energy.isSmoothApproximation hs hs1 hB).mul cθ fun z ↦ hM z.1)
    |>.hasLocalVelocityEnergy hs hs1
      (cθ.continuous.aestronglyMeasurable.mul hg.energy.aestronglyMeasurable)
  have te := hE.isEnergyTest hB hk hkR fun z hz ↦ by simp [hgk z hz]
  have h1 := hg.integral_add_jumpForm_time_le hs hs1 hLam hK hB subset_rfl hk hkR h0 hgk hθ
  obtain ⟨M', hM'⟩ := hE.exists_bound
  have h2 := hK.sq_le_jumpForm hs hs1 hLam te hM'
  rw [← L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two
    (memLp_of_velocityNorm_ne_top te.1)] at h2
  rw [← jumpForm_mul_time hs hs1 hLam hK hB subset_rfl hg.energy hθ hM te] at h1
  simp only [Real.norm_eq_abs, sq_abs] at h2
  linarith

/-- **The energy inequality**, with the weight `e^{-ct}`. -/
theorem IsJumpSub.energy_le (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hg : IsJumpSub s K (velocityBall d R) g F)
    (hk : IsCompact k) (hkR : k ⊆ velocityBall d R) (h0 : ∀ᵐ z, 0 ≤ g z)
    (hgk : ∀ z ∉ k, g z = 0) (c : ℝ) :
    c / 2 * (∫ z, Real.exp (-c * z.1) * g z ^ 2) +
        lam * (eLpNorm (velocityQuotient s fun z ↦ Real.exp (-c / 2 * z.1) * g z) 2
          volume).toReal ^ 2 ≤
      Lam * (∫ z, Real.exp (-c * z.1) * g z ^ 2) + ∫ z, Real.exp (-c * z.1) * (F z * g z) := by
  obtain ⟨θ, hθ, ⟨M, hM⟩, hθk⟩ := exists_time_weight (c / 2) hk
  have h := hg.energy_weight_le hs hs1 hLam hK hk hkR h0 hgk hθ hM
  have hexp (z : Phase d) : Real.exp (-c * z.1) = Real.exp (-(c / 2) * z.1) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  have e0 := mul_eq_mul_of_support hgk fun z hz ↦ (hθk z hz).1
  have e1 := mul_eq_mul_of_support (v := fun z ↦ -(c / 2) * Real.exp (-c * z.1))
    (u := fun z ↦ θ z.1 * deriv θ z.1) hgk fun z hz ↦ by rw [(hθk z hz).1, (hθk z hz).2, hexp]; ring
  have e2 (z) : θ z.1 * deriv θ z.1 * g z ^ 2 = -(c / 2) * (Real.exp (-c * z.1) * g z ^ 2) := by
    linear_combination g z * e1 z
  have e3 (z) : θ z.1 ^ 2 * (F z * g z) = Real.exp (-c * z.1) * (F z * g z) := by
    rw [hexp]
    linear_combination F z * (θ z.1 + Real.exp (-(c / 2) * z.1)) * e0 z
  simp only [e0, e2, e3, integral_const_mul, mul_pow, ← hexp] at h
  rw [neg_div]
  linarith

/-- **The comparison principle**: a nonnegative subsolution with compact support and nonpositive
source vanishes. -/
theorem IsJumpSub.ae_eq_zero (hs : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hg : IsJumpSub s K (velocityBall d R) g F)
    (hk : IsCompact k) (hkR : k ⊆ velocityBall d R) (h0 : ∀ᵐ z, 0 ≤ g z)
    (hgk : ∀ z ∉ k, g z = 0) (hF : ∀ᵐ z, F z ≤ 0) : g =ᵐ[volume] 0 := by
  have h1 := hg.energy_le hs hs1 hLam hK hk hkR h0 hgk (2 * Lam + 2)
  have h2 : ∫ z, Real.exp (-(2 * Lam + 2) * z.1) * (F z * g z) ≤ 0 := integral_nonpos_of_ae <| by
    filter_upwards [h0, hF] with z h1 h2
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (mul_nonpos_of_nonpos_of_nonneg h2 h1)
  have h3 (z : Phase d) : 0 ≤ Real.exp (-(2 * Lam + 2) * z.1) * g z ^ 2 := by positivity
  have hi : Integrable fun z : Phase d ↦ Real.exp (-(2 * Lam + 2) * z.1) * g z ^ 2 :=
    IntegrableOn.integrable_of_forall_notMem_eq_zero (s := k) (IntegrableOn.continuousOn_mul
      (Continuous.continuousOn (by fun_prop)) (hg.energy.memLp hk).integrable_sq hk)
      fun z hz ↦ by simp [hgk z hz]
  have h4 : 0 ≤ lam * (eLpNorm (velocityQuotient s fun z ↦
    Real.exp (-(2 * Lam + 2) / 2 * z.1) * g z) 2 volume).toReal ^ 2 := by positivity
  filter_upwards [(integral_eq_zero_iff_of_nonneg h3 hi).1
    (le_antisymm (by linarith) (integral_nonneg h3))] with z hz
  simpa [(Real.exp_pos _).ne'] using hz

/-- The integral of a function that is at most `B` on a set and at most zero outside. -/
private theorem integral_le_mul_measureReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : NullMeasurableSet S μ) (hm : μ S ≠ ⊤) {a : X → ℝ} (ha : Integrable a μ)
    {B : ℝ} (haB : ∀ᵐ x ∂μ, a x ≤ S.indicator (fun _ ↦ B) x) : ∫ x, a x ∂μ ≤ B * μ.real S := by
  refine (integral_mono_ae ha ((integrable_indicator_iff₀ hS).2
    (integrableOn_const hm)) haB).trans_eq ?_
  rw [integral_indicator₀ hS, setIntegral_const, smul_eq_mul, mul_comm]

/-- The integrals in the energy inequality are bounded by the measure of `{g > 0}`. -/
private theorem IsJumpSub.integral_sq_le_and_integral_mul_le
    (hg : IsJumpSub s K (velocityBall d R) g F) (hk : IsCompact k) (hkR : k ⊆ velocityBall d R)
    (hg1 : ∀ᵐ z, 0 ≤ g z ∧ g z ≤ 1) (hgk : ∀ z ∉ k, g z = 0) {A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ᵐ z, F z ≤ A) : volume {z | 0 < g z} ≠ ⊤ ∧
      ∫ z, g z ^ 2 ≤ volume.real {z | 0 < g z} ∧
      ∫ z, F z * g z ≤ A * volume.real {z | 0 < g z} := by
  have mg := memLp_of_velocityNorm_ne_top
    (hg.energy.isEnergyTest isOpen_velocityBall hk hkR hgk).velocityNorm_ne_top
  have hS := nullMeasurableSet_pos mg.aestronglyMeasurable
  have hm : volume {z | 0 < g z} ≠ ⊤ := ((measure_mono (t := k) fun z hz ↦
    by_contra fun h ↦ (ne_of_gt hz) (hgk z h)).trans_lt hk.measure_lt_top).ne
  refine ⟨hm, ?_, integral_le_mul_measureReal hS hm
    (IntegrableOn.integrable_of_forall_notMem_eq_zero (s := k) ((hg.memLp_source k hkR
      hk).integrable_mul (mg.restrict k)) fun z hz ↦ by simp [hgk z hz]) ?_⟩
  · rw [← one_mul (volume.real _)]
    exact integral_le_mul_measureReal hS hm mg.integrable_sq (hg1.mono fun z hz ↦
      le_indicator_apply (fun _ ↦ pow_le_one₀ hz.1 hz.2) fun h ↦ by
        simp [le_antisymm (not_lt.1 h) hz.1])
  · filter_upwards [hg1, hF] with z hz hF
    exact le_indicator_apply (fun _ ↦ (mul_le_mul_of_nonneg_right hF hz.1).trans
      (mul_le_of_le_one_right hA hz.2)) fun h ↦ by simp [le_antisymm (not_lt.1 h) hz.1]

/-- A bound of an `L²` norm by a bound of its square. -/
private theorem eLpNorm_two_le_ofReal_sqrt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : X → ℝ} (ha : MemLp a 2 μ) {B : ℝ} (h : (eLpNorm a 2 μ).toReal ^ 2 ≤ B) :
    eLpNorm a 2 μ ≤ ENNReal.ofReal √B :=
  (ENNReal.le_ofReal_iff_toReal_le ha.eLpNorm_ne_top (Real.sqrt_nonneg B)).2
    (Real.le_sqrt_of_sq_le h)

/-- **The energy bound** for bounded subsolutions with compact support: if `0 ≤ g ≤ 1` and `F ≤ A`,
then the energy is controlled by the measure of `{g > 0}`. -/
theorem IsJumpSub.exists_velocityNorm_le (hs : 0 < s) (hs1 : s < 1) (hlam : 0 < lam)
    (hLam : 0 ≤ Lam) : ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {R : ℝ}
      {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ} {k : Set (Phase d)} {g F : Phase d → ℝ} {A : ℝ},
      IsJumpKernel s lam Lam R K → IsJumpSub s K (velocityBall d R) g F → IsCompact k →
      k ⊆ velocityBall d R → (∀ᵐ z, 0 ≤ g z ∧ g z ≤ 1) → (∀ z ∉ k, g z = 0) → 1 ≤ A →
      (∀ᵐ z, F z ≤ A) →
      velocityNorm s g ≤ ENNReal.ofReal (C * √A) * volume {z | 0 < g z} ^ (1 / 2 : ℝ) := by
  refine ⟨1 + √((Lam + 1) / lam), by positivity,
    fun {d R K k g F A} hK hg hk hkR hg1 hgk hA hF ↦ ?_⟩
  have tg := (hg.energy.isEnergyTest isOpen_velocityBall hk hkR hgk).velocityNorm_ne_top
  have mg := memLp_of_velocityNorm_ne_top tg
  obtain ⟨hm, h1, h2⟩ := hg.integral_sq_le_and_integral_mul_le hk hkR hg1 hgk (by linarith) hF
  have h3 := hg.energy_le hs hs1 hLam hK hk hkR (hg1.mono fun _ h ↦ h.1) hgk 0
  simp only [neg_zero, zero_mul, zero_div, Real.exp_zero, one_mul, zero_add] at h3
  set m := volume.real {z | 0 < g z}
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hA' := h1.trans (le_mul_of_one_le_left hm0 hA)
  have hn := eLpNorm_two_le_ofReal_sqrt mg (B := A * m) (by
    simpa [← L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two mg] using hA')
  have hq := eLpNorm_two_le_ofReal_sqrt (memLp_velocityQuotient tg) (B := (Lam + 1) / lam * (A * m))
    (by rw [div_mul_eq_mul_div, le_div_iff₀' hlam]
        linarith [mul_le_mul_of_nonneg_left hA' hLam])
  refine (add_le_add hn hq).trans_eq ?_
  rw [← ofReal_measureReal hm, ENNReal.ofReal_rpow_of_nonneg hm0 (by positivity),
    ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), Real.sqrt_mul (by positivity) (A * m), Real.sqrt_mul (by linarith) m]
  ring_nf

end EllipticRegularity.Kinetic.Nonlocal
