import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PaperWeakForm.Compact
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PaperWeakForm.ProductTest

/-!
# Series of collision tests

Tools for passing an absolutely convergent series of velocity tests through the weak collision
term and through integrals:

* `hasSum_integral_of_summable_mul`: dominated convergence for series with product bounds
  `‖Fᵢ(a)‖ ≤ cᵢ h(a)`, which also gives the integrability of the sum;
* `IsCollisionTest.tsum`: a series of tests with summable constants is a test;
* `hasSum_weakCollision`: the weak collision term of such a series is the series of the weak
  collision terms.
-/

open MeasureTheory Set Filter PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "V" => Vel 3

/-! ### Dominated convergence for series with product bounds -/

/-- Dominated convergence for a series `Σᵢ Fᵢ` with bounds `‖Fᵢ(a)‖ ≤ cᵢ h(a)`, `Σ cᵢ < ∞`,
`h` integrable: the sum is integrable and its integral is the series of the integrals. -/
theorem hasSum_integral_of_summable_mul {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Countable ι] {F : ι → α → E} {f : α → E}
    {c : ι → ℝ} {h : α → ℝ} (hc : Summable c) (hh : Integrable h μ)
    (hF : ∀ i, AEStronglyMeasurable (F i) μ) (hb : ∀ i, ∀ᵐ a ∂μ, ‖F i a‖ ≤ c i * h a)
    (hlim : ∀ᵐ a ∂μ, HasSum (fun i => F i a) (f a)) :
    Integrable f μ ∧ HasSum (fun i => ∫ a, F i a ∂μ) (∫ a, f a ∂μ) := by
  have hsum : ∀ᵐ a ∂μ, Summable fun i => c i * h a := ae_of_all _ fun a => hc.mul_right _
  have hint : Integrable (fun a => ∑' i, c i * h a) μ := by
    simp_rw [tsum_mul_right]
    exact hh.const_mul _
  refine ⟨?_, hasSum_integral_of_dominated_convergence _ hF hb hsum hint hlim⟩
  have hb' : ∀ᵐ a ∂μ, ∀ i, ‖F i a‖ ≤ c i * h a := ae_all_iff.2 hb
  have hm : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter (Finset ι)))
      (fun s => Finset.aestronglyMeasurable_fun_sum s fun i _ => hF i) hlim
  refine Integrable.mono' hint hm ?_
  filter_upwards [hb', hlim] with a ha hl
  exact hl.norm_le_of_bounded (hc.mul_right _).hasSum ha

/-! ### Collision tests: sums and scalar multiples -/

/-- A scalar multiple of a collision test is a collision test. -/
theorem IsCollisionTest.const_mul {χ : V → ℂ} {C₀ C₁ : ℝ} {B : ℝ≥0} (h : IsCollisionTest χ C₀ C₁ B)
    (c : ℂ) : IsCollisionTest (fun v => c * χ v) (‖c‖ * C₀) (‖c‖ * C₁) (‖c‖₊ * B) := by
  have hd (v : V) : fderiv ℝ (fun v => c * χ v) v = c • fderiv ℝ χ v :=
    ((h.differentiable v).hasFDerivAt.const_mul c).fderiv
  have hd' : fderiv ℝ (fun v => c * χ v) = fun v => c • fderiv ℝ χ v := funext hd
  refine ⟨fun v => (h.differentiable v).const_mul c, ?_, fun v => ?_, fun v => ?_, ?_⟩
  · rw [hd']
    exact h.continuous_fderiv.const_smul c
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h.bound v) (norm_nonneg _)
  · rw [hd, norm_smul]
    exact mul_le_mul_of_nonneg_left (h.bound_fderiv v) (norm_nonneg _)
  · rw [hd']
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have he : c • fderiv ℝ χ x - c • fderiv ℝ χ y = c • (fderiv ℝ χ x - fderiv ℝ χ y) := by
      ext w
      simp [mul_sub]
    rw [dist_eq_norm, he, norm_smul, ← dist_eq_norm, NNReal.coe_mul, coe_nnnorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.lipschitz_fderiv.dist_le_mul x y) (norm_nonneg _)

/-- The sum of two collision tests is a collision test. -/
theorem IsCollisionTest.add {χ ψ : V → ℂ} {C₀ C₁ C₀' C₁' : ℝ} {B B' : ℝ≥0}
    (h : IsCollisionTest χ C₀ C₁ B) (h' : IsCollisionTest ψ C₀' C₁' B') :
    IsCollisionTest (fun v => χ v + ψ v) (C₀ + C₀') (C₁ + C₁') (B + B') := by
  have hd (v : V) : fderiv ℝ (fun v => χ v + ψ v) v = fderiv ℝ χ v + fderiv ℝ ψ v :=
    fderiv_add (h.differentiable v) (h'.differentiable v)
  have hd' : fderiv ℝ (fun v => χ v + ψ v) = fun v => fderiv ℝ χ v + fderiv ℝ ψ v := funext hd
  refine ⟨h.differentiable.add h'.differentiable, ?_, fun v => ?_, fun v => ?_, ?_⟩
  · rw [hd']
    exact h.continuous_fderiv.add h'.continuous_fderiv
  · exact (norm_add_le _ _).trans (add_le_add (h.bound v) (h'.bound v))
  · rw [hd]
    exact (norm_add_le _ _).trans (add_le_add (h.bound_fderiv v) (h'.bound_fderiv v))
  · rw [hd']
    exact h.lipschitz_fderiv.add h'.lipschitz_fderiv

/-- The zero test is a collision test. -/
theorem isCollisionTest_zero : IsCollisionTest (fun _ : V => (0 : ℂ)) 0 0 0 := by
  have hd : fderiv ℝ (fun _ : V => (0 : ℂ)) = fun _ => 0 := by
    funext v
    exact fderiv_const_apply 0
  refine ⟨differentiable_const 0, ?_, fun v => by simp, fun v => ?_, ?_⟩
  · rw [hd]
    exact continuous_const
  · rw [hd]
    simp
  · rw [hd]
    exact LipschitzWith.const 0

/-- A finite sum of collision tests is a collision test. -/
theorem IsCollisionTest.finset_sum {ι : Type*} (s : Finset ι) {g : ι → V → ℂ} {a : ι → ℝ≥0}
    (hg : ∀ i, IsCollisionTest (g i) (a i) (a i) (a i)) :
    IsCollisionTest (fun v => ∑ i ∈ s, g i v) (∑ i ∈ s, (a i : ℝ)) (∑ i ∈ s, (a i : ℝ))
      (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCollisionTest_zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hg j).add ih

/-- A series of collision tests with summable constants is a collision test, differentiated
term by term. -/
theorem IsCollisionTest.tsum {ι : Type*} {g : ι → V → ℂ} {a : ι → ℝ≥0} (ha : Summable a)
    (hg : ∀ i, IsCollisionTest (g i) (a i) (a i) (a i)) :
    IsCollisionTest (fun v => ∑' i, g i v) (∑' i, (a i : ℝ)) (∑' i, (a i : ℝ)) (∑' i, a i) ∧
      ∀ v, fderiv ℝ (fun v => ∑' i, g i v) v = ∑' i, fderiv ℝ (g i) v := by
  have ha' : Summable fun i => (a i : ℝ) := NNReal.summable_coe.2 ha
  have hsum (v : V) : Summable fun i => g i v := ha'.of_norm_bounded fun i => (hg i).bound v
  have hD (v : V) : HasFDerivAt (fun v => ∑' i, g i v) (∑' i, fderiv ℝ (g i) v) v :=
    hasFDerivAt_tsum ha' (fun i x => ((hg i).differentiable x).hasFDerivAt)
      (fun i x => (hg i).bound_fderiv x) (hsum 0) v
  have hfd (v : V) : fderiv ℝ (fun v => ∑' i, g i v) v = ∑' i, fderiv ℝ (g i) v := (hD v).fderiv
  have hfd' : fderiv ℝ (fun v => ∑' i, g i v) = fun v => ∑' i, fderiv ℝ (g i) v := funext hfd
  have hsumD (v : V) : Summable fun i => fderiv ℝ (g i) v :=
    ha'.of_norm_bounded fun i => (hg i).bound_fderiv v
  have hL : LipschitzWith (∑' i, a i) fun v => ∑' i, fderiv ℝ (g i) v := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, ← (hsumD x).tsum_sub (hsumD y), NNReal.coe_tsum, ← tsum_mul_right]
    refine tsum_of_norm_bounded (ha'.mul_right _).hasSum fun i => ?_
    rw [← dist_eq_norm]
    exact (hg i).lipschitz_fderiv.dist_le_mul x y
  refine ⟨⟨fun v => (hD v).differentiableAt, ?_, fun v => ?_, fun v => ?_, ?_⟩, hfd⟩
  · rw [hfd']
    exact hL.continuous
  · exact tsum_of_norm_bounded ha'.hasSum fun i => (hg i).bound v
  · rw [hfd]
    exact tsum_of_norm_bounded ha'.hasSum fun i => (hg i).bound_fderiv v
  · rw [hfd']
    exact hL

/-! ### Additivity of the weak collision term -/

variable {K : CollisionKernel 3} {s γ : ℝ}

/-- The weak collision term is additive on collision tests. -/
theorem weakCollision_add (hK : AMSYKernel K s γ) {F G : V → ℝ}
    (hF : MemLp (fun v => bracket v ^ (3 : ℕ) * F v) 1 volume)
    (hG : MemLp (fun v => bracket v ^ (3 : ℕ) * G v) 1 volume) {χ ψ : V → ℂ}
    {C₀ C₁ C₀' C₁' : ℝ} {B B' : ℝ≥0} (h : IsCollisionTest χ C₀ C₁ B)
    (h' : IsCollisionTest ψ C₀' C₁' B') :
    weakCollision K F G (fun v => χ v + ψ v) = weakCollision K F G χ + weakCollision K F G ψ := by
  obtain ⟨C, hC⟩ := hK.tail
  obtain ⟨hσ₁, hvs₁, hv₁⟩ := weakCollision_integrable_hyps hC hK.measurable_kin hK.s_lt_one
    hK.γ_pos.le hK.γ_le_one hK.kin_eq h hF hG
  obtain ⟨hσ₂, hvs₂, hv₂⟩ := weakCollision_integrable_hyps hC hK.measurable_kin hK.s_lt_one
    hK.γ_pos.le hK.γ_le_one hK.kin_eq h' hF hG
  have hd (v : V) : fderiv ℝ (fun v => χ v + ψ v) v = fderiv ℝ χ v + fderiv ℝ ψ v :=
    fderiv_add (h.differentiable v) (h'.differentiable v)
  have hA (v vs : V) (σ : Metric.sphere (0 : V) 1) :
      angularRemainder K (fun v => χ v + ψ v) v vs σ =
        angularRemainder K χ v vs σ + angularRemainder K ψ v vs σ := by
    unfold angularRemainder
    rw [hd, ← smul_add]
    congr 1
    split_ifs <;> simp only [add_apply] <;> ring
  have hI (v vs : V) : collisionKernelIntegrand K (fun v => χ v + ψ v) v vs =
      collisionKernelIntegrand K χ v vs + collisionKernelIntegrand K ψ v vs := by
    unfold collisionKernelIntegrand
    simp_rw [hA]
    rw [integral_add (hσ₁ v vs) (hσ₂ v vs), hd, add_apply]
    ring
  change (∫ v, ∫ vs, (F vs * G v) • collisionKernelIntegrand K (fun v => χ v + ψ v) v vs) =
    (∫ v, ∫ vs, (F vs * G v) • collisionKernelIntegrand K χ v vs) +
      ∫ v, ∫ vs, (F vs * G v) • collisionKernelIntegrand K ψ v vs
  simp_rw [hI, smul_add]
  rw [← integral_add hv₁ hv₂]
  congr 1
  funext v
  exact integral_add (hvs₁ v) (hvs₂ v)

/-- The weak collision term of a finite sum of collision tests. -/
theorem weakCollision_finset_sum (hK : AMSYKernel K s γ) {F : V → ℝ}
    (hF : MemLp (fun v => bracket v ^ (3 : ℕ) * F v) 1 volume) {ι : Type*} (t : Finset ι)
    {g : ι → V → ℂ} {a : ι → ℝ≥0} (hg : ∀ i, IsCollisionTest (g i) (a i) (a i) (a i)) :
    weakCollision K F F (fun v => ∑ i ∈ t, g i v) = ∑ i ∈ t, weakCollision K F F (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h := weakCollision_const_mul K F F 0 (χ := fun _ : V => (0 : ℂ))
      (differentiable_const 0)
    simpa using h
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    rw [weakCollision_add hK hF hF (hg j) (IsCollisionTest.finset_sum t hg), ih]

/-- **The weak collision term of a series of collision tests** with summable constants is the
series of the weak collision terms. -/
theorem hasSum_weakCollision (hK : AMSYKernel K s γ) {F : V → ℝ}
    (hF : MemLp (fun v => bracket v ^ (3 : ℕ) * F v) 1 volume) {ι : Type*}
    {g : ι → V → ℂ} {a : ι → ℝ≥0} (ha : Summable a)
    (hg : ∀ i, IsCollisionTest (g i) (a i) (a i) (a i)) :
    HasSum (fun i => weakCollision K F F (g i)) (weakCollision K F F fun v => ∑' i, g i v) := by
  classical
  obtain ⟨C, hC⟩ := hK.tail
  have ha' : Summable fun i => (a i : ℝ) := NNReal.summable_coe.2 ha
  have hsum (v : V) : Summable fun i => g i v := ha'.of_norm_bounded fun i => (hg i).bound v
  let m := ∫ v, ‖bracket v ^ (3 : ℕ) * F v‖
  let κ := (C : ℝ) * angularMomentConst 3 s
  have hκ : 0 ≤ κ := mul_nonneg C.coe_nonneg (angularMomentConst_nonneg hK.s_lt_one)
  -- the tail of the series
  let r (t : Finset ι) : ℝ≥0 := ∑' i : ↑((t : Set ι)ᶜ), a i
  have hbound (t : Finset ι) : ‖weakCollision K F F (fun v => ∑' i, g i v) -
      ∑ i ∈ t, weakCollision K F F (g i)‖ ≤ 3 * κ * (m * m) * r t := by
    have hTs : Summable fun i : ↑((t : Set ι)ᶜ) => a i :=
      NNReal.summable_coe.1 (ha'.subtype ((t : Set ι)ᶜ))
    have hT := IsCollisionTest.tsum (a := fun i : ↑((t : Set ι)ᶜ) => a i)
      (g := fun i : ↑((t : Set ι)ᶜ) => g i) hTs fun i => hg i
    have hsplit : (fun v => ∑' i, g i v) =
        fun v => (∑ i ∈ t, g i v) + ∑' i : ↑((t : Set ι)ᶜ), g i v := by
      funext v
      exact ((hsum v).sum_add_tsum_compl (s := t)).symm
    rw [hsplit, weakCollision_add hK hF hF (IsCollisionTest.finset_sum t hg) hT.1,
      weakCollision_finset_sum hK hF t hg, add_sub_cancel_left]
    refine (norm_weakCollision_le_moments hC hK.measurable_kin hK.s_lt_one hK.γ_pos.le
      hK.γ_le_one hK.kin_eq hT.1 hF hF).trans (le_of_eq ?_)
    have hr : (∑' i : ↑((t : Set ι)ᶜ), (a i : ℝ)) = (r t : ℝ) := (NNReal.coe_tsum).symm
    rw [collisionTestConst, hr, max_eq_right (by linarith [(r t).coe_nonneg])]
    ring
  have hr0 : Tendsto (fun t : Finset ι => ((r t : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    exact NNReal.tendsto_coe.2 (NNReal.tendsto_tsum_compl_atTop_zero a)
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun t => 3 * κ * (m * m) * r t) (fun t => norm_nonneg _)
    (fun t => ?_) ?_
  · rw [norm_sub_rev]
    exact hbound t
  · simpa using hr0.const_mul (3 * κ * (m * m))

end KineticTheory.Boltzmann.AMSY
