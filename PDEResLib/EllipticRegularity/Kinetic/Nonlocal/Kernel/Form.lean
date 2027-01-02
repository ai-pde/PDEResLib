import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Kernel.FormLimit

/-!
# The bilinear form of a jump operator

For smooth `f` the form is `-∫ L f φ`. For a bounded function of locally finite energy it is the
limit of these integrals along mollifications of `f`. By the boundedness of the form on
`L²_{t,x} Hˢ_v` the limit exists, and it can be computed with every approximating sequence.

## Main definitions

* `jumpForm K f φ`: the form.

## Main results

* `tendsto_jumpForm`: the form is the limit along every approximating sequence.
* `exists_abs_jumpForm_le_mul`: a bound by the local energy and the supremum of `f`.
* `exists_abs_jumpForm_le_velocityNorm`, `tendsto_jumpForm_right`: continuity in the second
  argument.
* `jumpForm_comp_le`: convexity, `B(β(f), φ) ≤ B(f, β'(f) φ)`.
* `IsJumpKernel.abs_jumpForm_le`, `IsJumpKernel.sq_le_jumpForm`: boundedness and coercivity.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s lam Lam R : ℝ} {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ}
  {U : Set (Phase d)} {f g φ ψ : Phase d → ℝ}

/-- The bilinear form `-∫ L f φ`, as a limit along mollifications of `f`. -/
def jumpForm (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (f φ : Phase d → ℝ) : ℝ :=
  limUnder atTop fun n ↦ -∫ z, jumpOperator K (smoothing n f) z * φ z

/-- The tangent inequality `β'(a) (b - a) ≤ β(b) - β(a)` of a convex function. -/
private theorem deriv_mul_sub_le {β : ℝ → ℝ} (hβ : Differentiable ℝ β) (hβc : ConvexOn ℝ univ β)
    (a b : ℝ) : deriv β a * (b - a) ≤ β b - β a := by
  rcases lt_trichotomy a b with h | rfl | h
  · have := hβc.deriv_le_slope trivial trivial h (hβ a)
    rwa [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
  · simp
  · have := hβc.slope_le_deriv trivial trivial h (hβ a)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    linarith

/-- **Convexity of the operator**: `β'(G) L G ≤ L β(G)`. -/
theorem IsJumpKernel.deriv_mul_jumpOperator_le (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) {G : Phase d → ℝ} (hG : ContDiff ℝ ∞ G) {M : ℝ}
    (hM : ∀ z, |G z| ≤ M) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {N : ℝ} (hN : ∀ z, |β (G z)| ≤ N)
    (hβc : ConvexOn ℝ univ β) {z : Phase d} (hz : z ∈ velocityBall d R) :
    deriv β (G z) * jumpOperator K G z ≤ jumpOperator K (fun z ↦ β (G z)) z := by
  rw [jumpOperator, jumpOperator, mul_left_comm, ← integral_const_mul (deriv β (G z))]
  refine mul_le_mul_of_nonneg_left (integral_mono ((hK.integrable_secondDiff_of_contDiff hs hs1
    hLam (hG.of_le (by simp)) hM hz).const_mul _) (hK.integrable_secondDiff_of_contDiff hs hs1 hLam
      ((hβ.comp hG).of_le (by simp)) hN hz) fun w ↦ ?_) one_half_pos.le
  have h (y) := deriv_mul_sub_le (hβ.differentiable (by simp)) hβc (G z) (G y)
  simp only [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hK.nonneg z w)
  simp only [velocitySecondDiff]
  linarith [h (z + jump w), h (z - jump w)]

/-- **Convexity for smooth functions**, tested with a function `φ ≥ 0`. -/
private theorem IsJumpKernel.integral_mul_deriv_comp_le (hs : 0 < s) (hs1 : s < 1)
    (hLam : 0 ≤ Lam) (hK : IsJumpKernel s lam Lam R K) {G : Phase d → ℝ} (hG : ContDiff ℝ ∞ G)
    {M : ℝ} (hM : ∀ z, |G z| ≤ M) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {N : ℝ}
    (hN : ∀ z, |β (G z)| ≤ N) (hβc : ConvexOn ℝ univ β) (hφ : IsTest (velocityBall d R) φ)
    (hφ' : IsTest (tsupport φ) fun z ↦ deriv β (G z) * φ z) (h0 : ∀ z, 0 ≤ φ z) :
    ∫ z, jumpOperator K G z * (deriv β (G z) * φ z) ≤
      ∫ z, jumpOperator K (fun z ↦ β (G z)) z * φ z := by
  have hi {F : Phase d → ℝ} (hF : ContDiff ℝ ∞ F) {M : ℝ} (hM : ∀ z, |F z| ≤ M) {ψ : Phase d → ℝ}
      (hψ : IsTest (tsupport φ) ψ) := hK.integrable_jumpOperator_mul hs hs1 hLam
    hφ.hasCompactSupport hφ.tsupport_subset (hF.of_le (by simp)) hM
    (hψ.isEnergyTest hs hs1).integrable ((subset_tsupport ψ).trans hψ.tsupport_subset)
  refine integral_mono (hi hG hM hφ') (hi (hβ.comp hG) hN ⟨hφ.1, hφ.2, subset_rfl⟩) fun z ↦ ?_
  by_cases hz : z ∈ tsupport φ
  · have h := mul_le_mul_of_nonneg_right (hK.deriv_mul_jumpOperator_le hs hs1 hLam hG hM hβ hN hβc
      (hφ.tsupport_subset hz)) (h0 z)
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · simp [image_eq_zero_of_notMem_tsupport hz]

/-- Functions of time commute with the operator. -/
theorem jumpOperator_mul_time (θ : ℝ → ℝ) (f : Phase d → ℝ) (z : Phase d) :
    jumpOperator K (fun z ↦ θ z.1 * f z) z = θ z.1 * jumpOperator K f z := by
  rw [jumpOperator, jumpOperator, mul_left_comm, ← integral_const_mul (θ z.1)]
  congr 1
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only [velocitySecondDiff, jump, Prod.fst_add, Prod.fst_sub, add_zero, sub_zero]
  ring

/-- If `f` vanishes near the point, then the long jumps are all jumps. -/
private theorem longJumps_eq_integral {k : Set (Phase d)} {r : ℝ} (hkU : cthickening r k ⊆ U)
    {z : Phase d} (hz : z ∈ k) (h : ∀ᵐ w, z + jump w ∈ U → f (z + jump w) = 0) {ρ : ℝ}
    (hρ : ρ ≤ r) : longJumps K ρ f z = ∫ w, f (z + jump w) * K z w := by
  rw [longJumps, setIntegral_eq_integral_of_ae_compl_eq_zero]
  filter_upwards [h] with w hw hwr
  rw [hw (hkU (mem_cthickening_of_dist_le _ z _ _ hz ?_)), zero_mul]
  rw [dist_eq_norm, add_sub_cancel_left, norm_jump]
  exact (not_le.1 hwr).le.trans hρ

section Limit

variable (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam) (hK : IsJumpKernel s lam Lam R K)
  (hU : IsOpen U) (hUR : U ⊆ velocityBall d R) (hf : HasLocalVelocityEnergy s U f)
include hs hs1 hLam hK hU hUR hf

/-- The form is the limit along every smooth approximation. -/
theorem tendsto_jumpForm_of_isSmoothApproximation {G : ℕ → Phase d → ℝ}
    (hG : IsSmoothApproximation s U atTop G f) (hφ : IsEnergyTest s U φ) :
    Tendsto (fun n ↦ -∫ z, jumpOperator K (G n) z * φ z) atTop (𝓝 (jumpForm K f φ)) := by
  have hS := hf.isSmoothApproximation hs hs1 hU
  have h1 : CauchySeq fun n ↦ -∫ z, jumpOperator K (smoothing n f) z * φ z := by
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 ?_
    rw [← prod_atTop_atTop_eq]
    have h := hK.tendsto_integral_sub_of_isSmoothApproximation hs hs1 hLam hU hUR
      (hS.comp_tendsto (tendsto_fst (g := atTop))) (hS.comp_tendsto (tendsto_snd (f := atTop))) hφ
    simpa [Real.dist_eq, neg_add_eq_sub, abs_sub_comm] using h.abs
  have h2 := h1.tendsto_limUnder.sub
    (hK.tendsto_integral_sub_of_isSmoothApproximation hs hs1 hLam hU hUR hG hS hφ)
  rw [sub_zero] at h2
  exact h2.congr fun n ↦ by ring

/-- The form is the limit along the mollifications. -/
private theorem tendsto_jumpForm_smoothing (hφ : IsEnergyTest s U φ) :
    Tendsto (fun n ↦ -∫ z, jumpOperator K (smoothing n f) z * φ z) atTop (𝓝 (jumpForm K f φ)) :=
  tendsto_jumpForm_of_isSmoothApproximation hs hs1 hLam hK hU hUR hf
    (hf.isSmoothApproximation hs hs1 hU) hφ

/-- The form is the limit along a smooth approximation in the first argument and a convergent
sequence in the second argument. -/
theorem tendsto_jumpForm_of_tendsto {G : ℕ → Phase d → ℝ}
    (hG : IsSmoothApproximation s U atTop G f) {k : Set (Phase d)} (hk : IsCompact k) (hkU : k ⊆ U)
    {φₙ : ℕ → Phase d → ℝ} (hφₙ : ∀ᶠ n in atTop, IsEnergyTest s k (φₙ n))
    (hφ : IsEnergyTest s k φ) (h : Tendsto (fun n ↦ velocityNorm s (φₙ n - φ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ -∫ z, jumpOperator K (G n) z * φₙ n z) atTop (𝓝 (jumpForm K f φ)) := by
  obtain ⟨M, hM⟩ := hG.exists_bound
  have h1 := (tendsto_jumpForm_of_isSmoothApproximation hs hs1 hLam hK hU hUR hf hG
    (hφ.mono hkU)).sub (hK.tendsto_integral_sub_of_velocityNorm hs hs1 hLam hU hUR hf hG hk hkU
      hφₙ hφ h)
  rw [sub_zero] at h1
  refine h1.congr' (hφₙ.mono fun n hn ↦ ?_)
  have hi {φ} (hφ : IsEnergyTest s k φ) := hK.integrable_jumpOperator_mul hs hs1 hLam hk
    (hkU.trans hUR) ((hG.contDiff n).of_le (by simp)) (hM n) hφ.integrable
      ((subset_tsupport φ).trans hφ.tsupport_subset)
  simp only [Pi.sub_apply, mul_sub, integral_sub (hi hn) (hi hφ)]
  ring

omit hf in
/-- **A bound of the form** for bounded functions `f` and supports in a fixed compact set. -/
theorem exists_abs_jumpForm_le_mul {k : Set (Phase d)} (hk : IsCompact k) (hkU : k ⊆ U) :
    ∃ χ, IsTest U χ ∧ ∃ A : ℝ, ∀ f, HasLocalVelocityEnergy s U f → ∀ M, (∀ᵐ z, |f z| ≤ M) →
      ∀ φ, IsEnergyTest s k φ → |jumpForm K f φ| ≤
        (Lam * (velocityNorm s fun z ↦ χ z * f z).toReal + A * M) * (velocityNorm s φ).toReal := by
  obtain ⟨χ, hχ, A, h⟩ := hK.exists_abs_integral_le_mul hs hs1 hLam hU hUR hk hkU
  refine ⟨χ, hχ, A, fun f hf M hM φ hφ ↦ ?_⟩
  have hG := hf.isSmoothApproximation hs hs1 hU
  have h1 := (ENNReal.tendsto_toReal (hf.velocityNorm_mul_ne_top χ hχ)).comp (hG.tendsto_mul hf hχ)
  refine le_of_tendsto_of_tendsto' (tendsto_jumpForm_smoothing hs hs1 hLam hK hU hUR hf
    (hφ.mono hkU)).abs (((h1.const_mul Lam).add_const (A * M)).mul_const _) fun n ↦ ?_
  rw [abs_neg]
  exact h _ (hG.contDiff n) M (abs_smoothing_le hM n) φ hφ

/-- The form is bounded in the second argument, for supports in a fixed compact set. -/
theorem exists_abs_jumpForm_le_velocityNorm {k : Set (Phase d)} (hk : IsCompact k) (hkU : k ⊆ U) :
    ∃ C : ℝ, ∀ φ, IsEnergyTest s k φ → |jumpForm K f φ| ≤ C * (velocityNorm s φ).toReal := by
  obtain ⟨χ, -, A, h⟩ := exists_abs_jumpForm_le_mul hs hs1 hLam hK hU hUR hk hkU
  obtain ⟨M, hM⟩ := hf.exists_bound
  exact ⟨_, h f hf M hM⟩

/-- **The form is the limit along every approximating sequence**: the smooth functions `Gₙ` are
uniformly bounded, converge almost everywhere, and converge in the local energy norm. -/
theorem tendsto_jumpForm (hφ : IsEnergyTest s U φ) {G : ℕ → Phase d → ℝ}
    (hG : ∀ n, ContDiff ℝ ∞ (G n)) {M : ℝ} (hM : ∀ n z, |G n z| ≤ M)
    (hGf : ∀ᵐ z, Tendsto (fun n ↦ G n z) atTop (𝓝 (f z)))
    (hGs : ∀ χ, IsTest U χ →
      Tendsto (fun n ↦ velocityNorm s (fun z ↦ χ z * (G n z - f z))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ -∫ z, jumpOperator K (G n) z * φ z) atTop (𝓝 (jumpForm K f φ)) := by
  exact tendsto_jumpForm_of_isSmoothApproximation hs hs1 hLam hK hU hUR hf
    ⟨hG, ⟨M, hM⟩, hGf, hGs⟩ hφ

/-- The form is additive in the first argument. -/
theorem jumpForm_add_left (hg : HasLocalVelocityEnergy s U g) (hφ : IsEnergyTest s U φ) :
    jumpForm K (f + g) φ = jumpForm K f φ + jumpForm K g φ := by
  have hG := hf.isSmoothApproximation hs hs1 hU
  have hG' := hg.isSmoothApproximation hs hs1 hU
  obtain ⟨M, hM⟩ := hG.exists_bound
  obtain ⟨N, hN⟩ := hG'.exists_bound
  refine tendsto_nhds_unique (tendsto_jumpForm_of_isSmoothApproximation hs hs1 hLam hK hU hUR
    (hf.add hg) (hG.add hG') hφ) (((tendsto_jumpForm_smoothing hs hs1 hLam hK hU hUR hf
      hφ).add (tendsto_jumpForm_smoothing hs hs1 hLam hK hU hUR hg hφ)).congr fun n ↦ ?_)
  rw [hK.integral_jumpOperator_add_mul hs hs1 hLam (hG.contDiff n) (hG'.contDiff n) (hM n) (hN n)
    (hφ.mono hUR), neg_add]

/-- The form is homogeneous in the first argument. -/
theorem jumpForm_const_smul_left (c : ℝ) (hφ : IsEnergyTest s U φ) :
    jumpForm K (c • f) φ = c * jumpForm K f φ := by
  refine tendsto_nhds_unique (tendsto_jumpForm_of_isSmoothApproximation hs hs1 hLam hK hU hUR
    (hf.const_smul c) ((hf.isSmoothApproximation hs hs1 hU).const_smul c) hφ)
    (((tendsto_jumpForm_smoothing hs hs1 hLam hK hU hUR hf hφ).const_mul c).congr fun n ↦ ?_)
  simp_rw [jumpOperator_const_smul, mul_assoc, integral_const_mul, mul_neg]

/-- The form is additive in the second argument. -/
theorem jumpForm_add_right (hφ : IsEnergyTest s U φ) (hψ : IsEnergyTest s U ψ) :
    jumpForm K f (φ + ψ) = jumpForm K f φ + jumpForm K f ψ := by
  have hG := hf.isSmoothApproximation hs hs1 hU
  obtain ⟨M, hM⟩ := hG.exists_bound
  have h {φ} (hφ : IsEnergyTest s U φ) := tendsto_jumpForm_smoothing hs hs1 hLam hK hU hUR hf hφ
  have hi {φ} (hφ : IsEnergyTest s U φ) (n : ℕ) := hK.integrable_jumpOperator_mul hs hs1 hLam
    hφ.hasCompactSupport (hφ.tsupport_subset.trans hUR) ((hG.contDiff n).of_le (by simp)) (hM n)
    hφ.integrable (subset_tsupport φ)
  refine tendsto_nhds_unique (h (hφ.add hψ)) (((h hφ).add (h hψ)).congr fun n ↦ ?_)
  simp only [Pi.add_apply, mul_add, integral_add (hi hφ n) (hi hψ n), neg_add]

/-- The form is continuous in the second argument, for supports in a fixed compact set. -/
theorem tendsto_jumpForm_right {φₙ : ℕ → Phase d → ℝ} {k : Set (Phase d)} (hk : IsCompact k)
    (hkU : k ⊆ U) (hφₙ : ∀ n, IsEnergyTest s U (φₙ n)) (hφ : IsEnergyTest s U φ)
    (hkₙ : ∀ n, tsupport (φₙ n) ⊆ k)
    (h : Tendsto (fun n ↦ velocityNorm s (φₙ n - φ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ jumpForm K f (φₙ n)) atTop (𝓝 (jumpForm K f φ)) := by
  have hφ' : IsEnergyTest s (k ∪ tsupport φ) φ := ⟨hφ.1, hφ.2, subset_union_right⟩
  have hd (n) : IsEnergyTest s (k ∪ tsupport φ) (φₙ n - φ) :=
    IsEnergyTest.sub ⟨(hφₙ n).1, (hφₙ n).2, (hkₙ n).trans subset_union_left⟩ hφ'
  have hU' := union_subset hkU hφ.tsupport_subset
  obtain ⟨C, hC⟩ := exists_abs_jumpForm_le_velocityNorm hs hs1 hLam hK hU hUR hf
    (hk.union hφ.hasCompactSupport.isCompact) hU'
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_mul C))
  have h1 := jumpForm_add_right hs hs1 hLam hK hU hUR hf ((hd n).mono hU') hφ
  rw [sub_add_cancel] at h1
  rw [h1, add_sub_cancel_right]
  exact hC _ (hd n)

/-- **Convexity**: `B(β(f), φ) ≤ B(f, β'(f) φ)` for convex smooth `β` and `φ ≥ 0`. -/
theorem jumpForm_comp_le {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβc : ConvexOn ℝ univ β)
    (hφ : IsTest U φ) (h0 : ∀ z, 0 ≤ φ z) :
    jumpForm K (fun z ↦ β (f z)) φ ≤ jumpForm K f (fun z ↦ deriv β (f z) * φ z) := by
  have hG := hf.isSmoothApproximation hs hs1 hU
  obtain ⟨M, hM⟩ := hG.exists_bound
  have hβ' : ContDiff ℝ ∞ (deriv β) := (contDiff_infty_iff_deriv.1 hβ).2
  have hβG := hG.comp hs hs1 hf hU hβ
  have hβf := hβG.hasLocalVelocityEnergy hs hs1 (hβ.continuous.comp_aestronglyMeasurable hf.1)
  have hβ'G := hG.comp hs hs1 hf hU hβ'
  have hβ'f := hβ'G.hasLocalVelocityEnergy hs hs1 (hβ'.continuous.comp_aestronglyMeasurable hf.1)
  have ht (n) : IsTest (tsupport φ) fun z ↦ deriv β (smoothing n f z) * φ z :=
    ⟨(hβ'.comp (hG.contDiff n)).mul hφ.contDiff, hφ.hasCompactSupport.mul_left,
      tsupport_mul_subset_right⟩
  have ht' : IsEnergyTest s (tsupport φ) fun z ↦ deriv β (f z) * φ z :=
    ⟨by simpa only [mul_comm] using hβ'f.velocityNorm_mul_ne_top φ hφ,
      hφ.hasCompactSupport.mul_left, tsupport_mul_subset_right⟩
  have h2 := tendsto_jumpForm_of_tendsto hs hs1 hLam hK hU hUR hf hG hφ.hasCompactSupport
    hφ.tsupport_subset (.of_forall fun n ↦ (ht n).isEnergyTest hs hs1) ht'
    (by simpa only [Pi.sub_def, mul_comm (φ _), sub_mul] using hβ'G.tendsto_velocityNorm φ hφ)
  obtain ⟨N, hN⟩ := hβG.exists_bound
  exact le_of_tendsto_of_tendsto' (tendsto_jumpForm_of_isSmoothApproximation hs hs1 hLam hK hU hUR
    hβf hβG (hφ.isEnergyTest hs hs1)) h2 fun n ↦ neg_le_neg (hK.integral_mul_deriv_comp_le hs hs1
      hLam (hG.contDiff n) (hM n) hβ (hN n) hβc (hφ.mono hUR) (ht n) h0)

omit hs hs1 hLam hU in
/-- If `f` vanishes on `U`, then the operator of the mollifications consists of long jumps. -/
private theorem eventually_jumpOperator_smoothing_eq (h0 : ∀ᵐ z, z ∈ U → f z = 0) {r : ℝ}
    (hr : 0 < r) {k : Set (Phase d)} (hkU : cthickening r k ⊆ U) : ∀ᶠ n in atTop, ∀ z ∈ k,
      jumpOperator K (smoothing n f) z = longJumps K (r / 2) (smoothing n f) z := by
  obtain ⟨M, hM⟩ := hf.exists_bound
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
    (half_pos hr)] with n hn z hz
  refine hK.jumpOperator_eq_longJumps (hUR (hkU (self_subset_cthickening k hz))) (half_pos hr)
    (contDiff_smoothing hf.locallyIntegrable n).continuous.measurable (abs_smoothing_le hM n)
    fun w hw ↦ (smoothing_congr (g := 0) ?_).trans (by simp [smoothing])
  filter_upwards [(measurePreserving_add_left volume
    (z + jump w)).quasiMeasurePreserving.ae h0] with y h' hy
  refine h' (hkU (mem_cthickening_of_dist_le _ z _ _ hz ?_))
  rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
  linarith [norm_add_le (jump w) y, norm_jump w]

/-- If `f` vanishes on `U`, then `B(f, φ) = -∫∫ f(t, x, v + w) K(z, w) φ(z) dw dz`. -/
theorem jumpForm_eq_of_ae_eq_zero (h0 : ∀ᵐ z ∂volume.restrict U, f z = 0)
    (hφ : IsEnergyTest s U φ) :
    jumpForm K f φ = -∫ z, (∫ w, f (z + jump w) * K z w) * φ z := by
  obtain ⟨M, hM⟩ := hf.exists_bound
  obtain ⟨r, hr, h⟩ := hφ.hasCompactSupport.isCompact.exists_cthickening_subset_open hU
    hφ.tsupport_subset
  have hU0 := (ae_restrict_iff' hU.measurableSet).1 h0
  have h1 := hK.tendsto_integral_longJumps hLam (half_pos hr)
    (fun n ↦ (contDiff_smoothing hf.locallyIntegrable n).continuous.measurable)
    (abs_smoothing_le hM) (ae_tendsto_smoothing hf.locallyIntegrable) hφ.integrable
    ((subset_tsupport φ).trans (hφ.tsupport_subset.trans hUR))
  refine (tendsto_nhds_unique (tendsto_jumpForm_smoothing hs hs1 hLam hK hU hUR hf hφ)
    (h1.neg.congr' ?_)).trans (congrArg Neg.neg (integral_congr_ae ?_))
  · filter_upwards [eventually_jumpOperator_smoothing_eq hK hUR hf hU0 hr h] with n hn
    refine congrArg Neg.neg (integral_congr_ae (.of_forall fun z ↦ ?_))
    by_cases hz : z ∈ tsupport φ
    · simp only [hn z hz]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · filter_upwards [ae_ae_add_jump hU0] with z hz
    by_cases hzφ : z ∈ tsupport φ
    · rw [longJumps_eq_integral h hzφ hz (half_le_self hr.le)]
    · simp [image_eq_zero_of_notMem_tsupport hzφ]

/-- Functions of time can be moved from one argument to the other. -/
theorem jumpForm_mul_time {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {M : ℝ} (hM : ∀ t, |θ t| ≤ M)
    (hφ : IsEnergyTest s U φ) :
    jumpForm K (fun z ↦ θ z.1 * f z) φ = jumpForm K f (fun z ↦ θ z.1 * φ z) := by
  have h := hf.isSmoothApproximation hs hs1 hU
  have hθ' : ContDiff ℝ ∞ fun z : Phase d ↦ θ z.1 := hθ.comp contDiff_fst
  have h' := h.mul hθ' fun z ↦ hM z.1
  have hm := hθ'.continuous.aestronglyMeasurable.mul hf.1
  refine (Tendsto.limUnder_eq ?_).symm
  refine (tendsto_jumpForm_of_isSmoothApproximation hs hs1 hLam hK hU hUR
    (h'.hasLocalVelocityEnergy hs hs1 hm) h' hφ).congr fun n ↦ ?_
  refine congrArg Neg.neg (integral_congr_ae (.of_forall fun z ↦ ?_))
  simp only [jumpOperator_mul_time]
  ring

end Limit

/-- Mollification does not increase the bounds of second differences. -/
theorem abs_velocitySecondDiff_smoothing_le (hf : Continuous f) {N : ℝ}
    {w : EuclideanSpace ℝ (Fin d)} (hN : ∀ z, |velocitySecondDiff f z w| ≤ N) (n : ℕ)
    (z : Phase d) : |velocitySecondDiff (smoothing n f) z w| ≤ N := by
  set b := smoothingBump d n with hb
  have hi (x) : Integrable fun y ↦ b.normed volume y * f (x - y) :=
    (b.contDiff_normed (n := 0)).continuous.mul (by fun_prop)
      |>.integrable_of_hasCompactSupport b.hasCompactSupport_normed.mul_right
  have hi2 := (hi (z + jump w)).fun_add (hi (z - jump w))
  have he : smoothing n (fun z ↦ velocitySecondDiff f z w) z =
      velocitySecondDiff (smoothing n f) z w := by
    simp only [velocitySecondDiff, smoothing, convolution, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, ← hb]
    rw [← integral_const_mul, ← integral_add (hi _) (hi _),
      ← integral_sub hi2 ((hi _).const_mul 2)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [add_sub_right_comm z, sub_right_comm z]
    ring
  exact he ▸ abs_smoothing_le (.of_forall hN) n z

/-- The operators of the mollifications converge to the operator of a regular function. -/
private theorem IsJumpKernel.tendsto_jumpOperator_smoothing (hs : 0 < s) (hs1 : s < 1)
    (hLam : 0 ≤ Lam) (hK : IsJumpKernel s lam Lam R K) (hf : Continuous f) {N : ℝ}
    (hN : ∀ z w, |velocitySecondDiff f z w| ≤ N * min 1 (‖w‖ ^ 2)) {z : Phase d}
    (hz : z ∈ velocityBall d R) :
    Tendsto (fun n ↦ jumpOperator K (smoothing n f) z) atTop (𝓝 (jumpOperator K f z)) := by
  have h (z) : Tendsto (fun n ↦ smoothing n f z) atTop (𝓝 (f z)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous
      tendsto_one_div_add_atTop_nhds_zero_nat hf z
  refine hK.tendsto_jumpOperator hs hs1 hLam hz (fun n ↦ Continuous.aestronglyMeasurable ?_)
    (fun n ↦ .of_forall fun w ↦ abs_velocitySecondDiff_smoothing_le hf (hN · w) n z)
    (.of_forall fun w ↦ ((h _).add (h _)).sub ((h z).const_mul 2))
  have := (contDiff_smoothing hf.locallyIntegrable n).continuous
  simp only [velocitySecondDiff]
  fun_prop

/-- For bounded continuous functions with second differences at most `N |w|²` the form is
`-∫ L f φ`. -/
theorem IsJumpKernel.jumpForm_eq_integral (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hf : Continuous f) {N : ℝ}
    (hN : ∀ z w, |velocitySecondDiff f z w| ≤ N * min 1 (‖w‖ ^ 2)) (hφ : Integrable φ)
    (hφR : support φ ⊆ velocityBall d R) :
    jumpForm K f φ = -∫ z, jumpOperator K f z * φ z := by
  obtain ⟨C, hC, h⟩ := IsJumpKernel.exists_abs_jumpOperator_le hs hs1 hLam
  have hN' (z w) : |velocitySecondDiff f z w| ≤ max N 0 * min 1 (‖w‖ ^ 2) :=
    (hN z w).trans (by gcongr; exact le_max_left _ _)
  refine (tendsto_integral_of_dominated_convergence (fun z ↦ C * max N 0 * ‖φ z‖) (fun n ↦
    (measurable_jumpOperator hK.measurable (contDiff_smoothing hf.locallyIntegrable
      n).continuous.measurable).aestronglyMeasurable.mul hφ.1) (hφ.norm.const_mul _)
    (fun n ↦ .of_forall (norm_mul_le_of_support fun z hz ↦ h hK _ z _ (hφR hz) (le_max_right _ _)
      (.of_forall fun w ↦ abs_velocitySecondDiff_smoothing_le hf (hN' · w) n z)))
    (.of_forall fun z ↦ ?_)).neg.limUnder_eq
  by_cases hz : z ∈ support φ
  · exact (hK.tendsto_jumpOperator_smoothing hs hs1 hLam hf hN (hφR hz)).mul_const _
  · simp [notMem_support.1 hz]

/-- **Boundedness** of the form on bounded energy tests. -/
theorem IsJumpKernel.abs_jumpForm_le (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hφ : IsEnergyTest s (velocityBall d R) φ) {M : ℝ}
    (hM : ∀ᵐ z, |φ z| ≤ M) (hψ : IsEnergyTest s (velocityBall d R) ψ) :
    |jumpForm K φ ψ| ≤ Lam * ((velocityNorm s φ).toReal * (velocityNorm s ψ).toReal) := by
  have hf := hφ.hasLocalVelocityEnergy hs hs1 hM (velocityBall d R)
  have h1 := tendsto_jumpForm_smoothing hs hs1 hLam hK isOpen_velocityBall subset_rfl hf hψ
  obtain ⟨k, hkR, -, -, hk⟩ := hφ.exists_isTest_smoothing isOpen_velocityBall
  have h2 := (ENNReal.tendsto_toReal hφ.velocityNorm_ne_top).comp (tendsto_velocityNorm_of_sub
    hφ.velocityNorm_ne_top (tendsto_velocityNorm_smoothing_sub hφ.velocityNorm_ne_top))
  refine le_of_tendsto_of_tendsto h1.abs ((h2.mul_const _).const_mul Lam) (hk.mono fun n hn ↦ ?_)
  simp only [abs_neg]
  exact hK.abs_integral_jumpOperator_mul_le hs hs1 hLam (hn.mono hkR) hψ

/-- **Coercivity** of the form on bounded energy tests. -/
theorem IsJumpKernel.sq_le_jumpForm (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hφ : IsEnergyTest s (velocityBall d R) φ) {M : ℝ}
    (hM : ∀ᵐ z, |φ z| ≤ M) :
    lam * (eLpNorm (velocityQuotient s φ) 2 volume).toReal ^ 2 ≤
      jumpForm K φ φ + Lam * (eLpNorm φ 2 volume).toReal ^ 2 := by
  have hf := hφ.hasLocalVelocityEnergy hs hs1 hM (velocityBall d R)
  obtain ⟨k, hkR, hkc, hφk, hk⟩ := hφ.exists_isTest_smoothing isOpen_velocityBall
  have h := tendsto_velocityNorm_smoothing_sub hφ.velocityNorm_ne_top
  have h1 := tendsto_jumpForm_of_tendsto hs hs1 hLam hK isOpen_velocityBall subset_rfl hf
    (hf.isSmoothApproximation hs hs1 isOpen_velocityBall) hkc hkR
    (hk.mono fun n hn ↦ hn.isEnergyTest hs hs1) ⟨hφ.1, hφ.2, hφk⟩ h
  obtain ⟨h2, h3⟩ := tendsto_eLpNorm_of_velocityNorm hφ.velocityNorm_ne_top h
  have h2' := (ENNReal.tendsto_toReal (memLp_of_velocityNorm_ne_top
    hφ.velocityNorm_ne_top).eLpNorm_ne_top).comp h2
  have h3' := (ENNReal.tendsto_toReal (memLp_velocityQuotient
    hφ.velocityNorm_ne_top).eLpNorm_ne_top).comp h3
  exact le_of_tendsto_of_tendsto ((h3'.pow 2).const_mul lam) (h1.add ((h2'.pow 2).const_mul Lam))
    (hk.mono fun n hn ↦ hK.coercive _ (hn.mono hkR))

end EllipticRegularity.Kinetic.Nonlocal
