import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Equation.Translation
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Regularity.Cylinder
import PDEResLib.EllipticRegularity.Parabolic.Schauder.Caloric
import PDEResLib.EllipticRegularity.Parabolic.Schauder.ClassicalSolutions
import PDEResLib.Toolkit.MeasureTheory.Convolution.Mollifier

/-!
# Smooth approximation of weak solutions with constant coefficients

Let `h` be a weak solution of `∂ₜh = ∇·(A₀ ∇h)` on a backward cylinder, with a constant matrix `A₀`.
The convolutions of `h` with smooth kernels are smooth solutions. With kernels supported in the past
the convolutions are solutions up to the top of the cylinder and slightly beyond, although `h` is
only given below the top. So `h` is a limit of smooth solutions with the same bound.

## Main results

* `fderiv_convolution_right_apply`: directional derivatives of a convolution.
* `IsWeakSolution.isCaloric_convolution`: the convolution of a weak solution is a smooth solution.
* `IsWeakSolution.exists_isCaloric_tendsto`: the approximation on backward cylinders.
-/

open MeasureTheory TopologicalSpace Set Filter Metric Module ContinuousLinearMap
open scoped Topology ContDiff ENNReal Convolution Distributions

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

section Convolution

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure] {h k : X → ℝ}

/-- The directional derivative of a convolution falls on the smooth factor. -/
theorem fderiv_convolution_right_apply (hh : LocallyIntegrable h μ) (hk : ContDiff ℝ 1 k)
    (hc : HasCompactSupport k) (w v : X) :
    fderiv ℝ (h ⋆[lsmul ℝ ℝ, μ] k) w v = (h ⋆[lsmul ℝ ℝ, μ] fun y ↦ fderiv ℝ k y v) w := by
  have h1 : HasFDerivAt (h ⋆[lsmul ℝ ℝ, μ] k)
      ((h ⋆[(lsmul ℝ ℝ).precompR X, μ] fderiv ℝ k) w) w :=
    hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hh hk w
  rw [h1.fderiv]
  exact convolution_precompR_apply (lsmul ℝ ℝ) hh (hc.fderiv ℝ)
    (hk.continuous_fderiv one_ne_zero) w v

omit [μ.IsAddHaarMeasure] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] in
/-- The convolution of the extension by zero is an integral over the set. -/
theorem indicator_convolution_eq {Q : Set X} (hQ : MeasurableSet Q) (w : X) :
    (Q.indicator h ⋆[lsmul ℝ ℝ, μ] k) w = ∫ y in Q, h y * k (w - y) ∂μ := by
  rw [convolution_def, ← integral_indicator hQ]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Q <;> simp [hy]

end Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {T₀ T₁ : ℝ} {Ω : Opens E} {A₀ : E →L[ℝ] E} {h : ℝ × E → ℝ}
  {Dh : ℝ × E → E →L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The function `y ↦ k (w − y)` as a test function. -/
private theorem exists_testFunction {Q : Opens (ℝ × E)} {k : ℝ × E → ℝ} (hk : ContDiff ℝ ∞ k)
    (hc : HasCompactSupport k) {w : ℝ × E} (hw : ∀ y, w - y ∈ tsupport k → y ∈ Q) :
    ∃ φ : 𝓓(Q, ℝ), (∀ y, φ y = k (w - y)) ∧ ∀ y v, fderiv ℝ φ y v = -fderiv ℝ k (w - y) v := by
  have h1 : tsupport (fun y ↦ k (w - y)) ⊆ (fun y ↦ w - y) ⁻¹' tsupport k :=
    tsupport_comp_subset_preimage k (by fun_prop)
  have h2 : HasCompactSupport fun y ↦ k (w - y) := hc.comp_homeomorph (Homeomorph.subLeft w)
  refine ⟨⟨fun y ↦ k (w - y), hk.comp (contDiff_const.sub contDiff_id), h2,
    fun y hy ↦ hw y (h1 hy)⟩, fun _ ↦ rfl, fun y v ↦ ?_⟩
  change fderiv ℝ (fun y ↦ k (w - y)) y v = _
  have h3 := ((hk.differentiable (by simp)) (w - y)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).const_sub w)
  rw [show (fun y ↦ k (w - y)) = k ∘ fun y ↦ w - y from rfl, h3.fderiv]
  simp

/-- **Convolutions of weak solutions are smooth solutions.** Let `h` be a weak solution of
`∂ₜh = ∇·(A₀ ∇h)` on `(T₀, T₁) × Ω`, extended by zero. If the support of `k (w − ·)` is contained in
the cylinder for `w ∈ U`, then `h ⋆ k` is a smooth solution on `U`. -/
theorem IsWeakSolution.isCaloric_convolution
    (hh : IsWeakSolution T₀ T₁ Ω (fun _ ↦ A₀) 0 0 0 h Dh) {k : ℝ × E → ℝ} (hk : ContDiff ℝ ∞ k)
    (hc : HasCompactSupport k) {U : Set (ℝ × E)}
    (hU : ∀ w ∈ U, ∀ y, w - y ∈ tsupport k → y ∈ timeCylinder T₀ T₁ Ω) :
    IsCaloric A₀ ((timeCylinder T₀ T₁ Ω : Set (ℝ × E)).indicator h ⋆[lsmul ℝ ℝ, volume] k) U := by
  set Q := timeCylinder T₀ T₁ Ω with hQ
  have hQm : MeasurableSet (Q : Set (ℝ × E)) := Q.isOpen.measurableSet
  have hloc : LocallyIntegrable ((Q : Set (ℝ × E)).indicator h) volume :=
    ((memLp_indicator_iff_restrict hQm.nullMeasurableSet).2 hh.1.memLp).locallyIntegrable
      one_le_two
  have hsm : ∀ {g : ℝ × E → ℝ}, ContDiff ℝ ∞ g → ∀ v, ContDiff ℝ ∞ fun y ↦ fderiv ℝ g y v :=
    fun hg v ↦ (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hcs : ∀ {g : ℝ × E → ℝ}, HasCompactSupport g → ∀ v,
      HasCompactSupport fun y ↦ fderiv ℝ g y v := fun hg v ↦ hg.fderiv_apply ℝ v
  have hHs : ContDiff ℝ ∞ ((Q : Set (ℝ × E)).indicator h ⋆[lsmul ℝ ℝ, volume] k) :=
    hc.contDiff_convolution_right _ hloc hk
  refine ⟨hHs.contDiffOn, fun w hw ↦ ?_⟩
  set e := stdOrthonormalBasis ℝ E with he
  obtain ⟨φ, hφ, hφ'⟩ := exists_testFunction hk hc (hU w hw)
  -- the derivatives of the kernel as test functions
  have hψ : ∀ i, ∃ ψ : 𝓓(Q, ℝ), (∀ y, ψ y = fderiv ℝ k (w - y) (0, A₀ (e i))) ∧
      ∀ y v, fderiv ℝ ψ y v = -fderiv ℝ (fun y ↦ fderiv ℝ k y (0, A₀ (e i))) (w - y) v := fun i ↦
    exists_testFunction (hsm hk _) (hcs hc _) fun y hy ↦
      hU w hw y (tsupport_fderiv_apply_subset ℝ _ hy)
  choose ψ hψ hψ' using hψ
  have hDloc : ∀ i, LocallyIntegrableOn (fun z ↦ Dh z (e i)) Q volume := fun i ↦
    (hh.1.hasWeakLineDeriv (e i)).2.1
  -- the time derivative
  have e1 : timeDeriv ((Q : Set (ℝ × E)).indicator h ⋆[lsmul ℝ ℝ, volume] k) w =
      -∫ y in Q, h y * fderiv ℝ φ y (1, 0) := by
    rw [timeDeriv_eq_fderiv (hHs.differentiable (by simp) w),
      fderiv_convolution_right_apply hloc (hk.of_le (by simp)) hc, indicator_convolution_eq hQm,
      ← integral_neg]
    simp only [hφ', mul_neg, neg_neg]
  -- the second derivatives
  have e2 : ∀ i, spaceFDeriv (spaceFDeriv
      ((Q : Set (ℝ × E)).indicator h ⋆[lsmul ℝ ℝ, volume] k)) w (e i) (A₀ (e i)) =
      ∫ y in Q, ψ i y * Dh y (e i) := fun i ↦ by
    have h2 : ContDiffAt ℝ 2 ((Q : Set (ℝ × E)).indicator h ⋆[lsmul ℝ ℝ, volume] k) w :=
      hHs.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
    have h3 := ((hHs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) w).hasFDerivAt
    have h4 := (h3.clm_apply (hasFDerivAt_const ((0 : ℝ), A₀ (e i)) w)).fderiv
    have h5 : fderiv ℝ (fderiv ℝ ((Q : Set (ℝ × E)).indicator h ⋆[lsmul ℝ ℝ, volume] k)) w
        (0, e i) (0, A₀ (e i)) = fderiv ℝ (fun y ↦ fderiv ℝ
          ((Q : Set (ℝ × E)).indicator h ⋆[lsmul ℝ ℝ, volume] k) y (0, A₀ (e i))) w (0, e i) := by
      rw [h4]
      simp
    have h6 : (fun y ↦ fderiv ℝ ((Q : Set (ℝ × E)).indicator h ⋆[lsmul ℝ ℝ, volume] k) y
        (0, A₀ (e i))) = (Q : Set (ℝ × E)).indicator h ⋆[lsmul ℝ ℝ, volume]
          fun y ↦ fderiv ℝ k y (0, A₀ (e i)) :=
      funext fun y ↦ fderiv_convolution_right_apply hloc (hk.of_le (by simp)) hc y _
    rw [spaceFDeriv_spaceFDeriv_apply h2, h5, h6,
      fderiv_convolution_right_apply hloc ((hsm hk _).of_le (by simp)) (hcs hc _),
      indicator_convolution_eq hQm]
    have h7 := (hh.1.hasWeakLineDeriv (e i)).2.2 (ψ i)
    simp only [smul_eq_mul, hψ'] at h7
    rw [← neg_eq_iff_eq_neg.2 h7, ← integral_neg]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only
    ring
  -- the weak formulation
  have i1 : Integrable (fun y ↦ h y * fderiv ℝ φ y (1, 0)) (volume.restrict Q) := by
    refine ((integrable_fderiv_testFunction_smul φ (1, 0)
      (hh.1.hasWeakLineDeriv 0).1).restrict (s := Q)).congr (.of_forall fun y ↦ ?_)
    exact mul_comm _ _
  have i2 : ∀ i, Integrable (fun y ↦ ψ i y * Dh y (e i)) (volume.restrict Q) := fun i ↦
    (integrable_testFunction_smul (ψ i) (hDloc i)).restrict
  have h1 := hh.2 φ
  rw [dataForm_zero, weakForm] at h1
  have h2 : ∀ y, -(h y * fderiv ℝ φ y (1, 0)) + fderiv ℝ φ y (0, A₀ (gradOf (Dh y))) +
      Dh y ((0 : ℝ × E → E) y) * φ y =
        -(h y * fderiv ℝ φ y (1, 0)) - ∑ i, ψ i y * Dh y (e i) := fun y ↦ by
    rw [apply_gradOf_eq_sum, Pi.zero_apply, map_zero, zero_mul, add_zero, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hφ', hψ]
    ring
  simp only [h2] at h1
  have i1' : Integrable (fun y ↦ -(h y * fderiv ℝ φ y (1, 0))) (volume.restrict Q) := i1.neg
  rw [integral_sub i1' (integrable_finsetSum _ fun i _ ↦ i2 i), integral_neg,
    integral_finsetSum _ fun i _ ↦ i2 i] at h1
  rw [e1, hessianTrace, Finset.sum_congr rfl fun i _ ↦ e2 i]
  linarith

/-- The kernel centered in the past, a translate of a normalized bump function. -/
private theorem abs_convolution_shift_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [μ.IsAddHaarMeasure] {g : X → ℝ} {N : ℝ} (hg : ∀ᵐ y ∂μ, |g y| ≤ N) (ψ : ContDiffBump (0 : X))
    (σ w : X) : |(g ⋆[lsmul ℝ ℝ, μ] fun y ↦ ψ.normed μ (y + σ)) w| ≤ N := by
  have h1 : Integrable (fun y ↦ ψ.normed μ (w - y + σ)) μ := by
    have h2 := (ψ.integrable_normed (μ := μ)).comp_sub_left (w + σ)
    refine h2.congr (.of_forall fun y ↦ ?_)
    simp only [add_sub_right_comm]
  have h2 : ∫ y, ψ.normed μ (w - y + σ) ∂μ = 1 := by
    rw [← ψ.integral_normed (μ := μ), ← integral_sub_left_eq_self (ψ.normed μ) μ (w + σ)]
    simp only [add_sub_right_comm]
  change ‖∫ y, g y * ψ.normed μ (w - y + σ) ∂μ‖ ≤ N
  refine (norm_integral_le_of_norm_le (h1.const_mul N) ?_).trans_eq ?_
  · filter_upwards [hg] with y hy
    rw [norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (ψ.nonneg_normed _)]
    gcongr
    exact ψ.nonneg_normed _
  · rw [integral_const_mul, h2, mul_one]

/-- The convolutions with shifted kernels converge in `L²`. -/
private theorem tendsto_eLpNorm_convolution_shift {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [μ.IsAddHaarMeasure] {g : X → ℝ} (hg : MemLp g 2 μ) {ψ : ℕ → ContDiffBump (0 : X)}
    {σ : ℕ → X} (hψ : Tendsto (fun n ↦ (ψ n).rOut) atTop (𝓝 0)) (hσ : Tendsto σ atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm ((g ⋆[lsmul ℝ ℝ, μ] fun y ↦ (ψ n).normed μ (y + σ n)) - g) 2 μ)
      atTop (𝓝 0) := by
  have h1 := tendsto_eLpNorm_normed_convolution_sub hψ one_le_two ENNReal.ofNat_ne_top hg
  have h2 := (tendsto_eLpNorm_comp_sub_sub one_le_two ENNReal.ofNat_ne_top hg).comp
    (show Tendsto (fun n ↦ -σ n) atTop (𝓝 0) by simpa using hσ.neg)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ ↦ bot_le)
    fun n ↦ ?_
  set F := (ψ n).normed μ ⋆[lsmul ℝ ℝ, μ] g with hF
  have hFm : AEStronglyMeasurable F μ :=
    ((ψ n).hasCompactSupport_normed.continuous_convolution_left _ (ψ n).continuous_normed
      (hg.locallyIntegrable one_le_two)).aestronglyMeasurable
  have h4 : (g ⋆[lsmul ℝ ℝ, μ] fun y ↦ (ψ n).normed μ (y + σ n)) - g =
      (fun x ↦ (F - g) (x + σ n)) + fun x ↦ g (x - -σ n) - g x := by
    ext x
    have h5 : (g ⋆[lsmul ℝ ℝ, μ] fun y ↦ (ψ n).normed μ (y + σ n)) x = F (x + σ n) := by
      rw [hF, convolution_def, convolution_lsmul_swap]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [lsmul_apply, smul_eq_mul, add_sub_right_comm]
      ring
    simp only [Pi.sub_apply, Pi.add_apply, h5, sub_neg_eq_add]
    ring
  have h6 : eLpNorm (fun x ↦ (F - g) (x + σ n)) 2 μ = eLpNorm (F - g) 2 μ :=
    eLpNorm_comp_measurePreserving (hFm.sub hg.aestronglyMeasurable)
      (measurePreserving_add_right μ (σ n))
  rw [h4]
  exact (eLpNorm_add_le one_le_two).trans_eq (by rw [h6]; rfl)

/-- **Approximation by smooth solutions.** A bounded weak solution `h` of `∂ₜh = ∇·(A₀ ∇h)` on the
cylinder `Q_r(z)` is on `Q_ρ(z)`, `ρ < r`, the limit almost everywhere of smooth solutions with the
same bound, each defined on a neighborhood of `Q_ρ(z)`. -/
theorem IsWeakSolution.exists_isCaloric_tendsto {z : ℝ × E} {r ρ N : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hN : 0 ≤ N)
    (hh : IsWeakSolution (z.1 - r ^ 2) z.1 ⟨ball z.2 r, isOpen_ball⟩ (fun _ ↦ A₀) 0 0 0 h Dh)
    (hb : ∀ᵐ y ∂volume.restrict (cylinder z r), |h y| ≤ N) :
    ∃ (H : ℕ → ℝ × E → ℝ) (U : ℕ → Set (ℝ × E)), (∀ n, IsOpen (U n) ∧ IsCaloric A₀ (H n) (U n) ∧
      cylinder z ρ ⊆ U n ∧ ∀ y, |H n y| ≤ N) ∧
      ∀ᵐ y ∂volume.restrict (cylinder z ρ), Tendsto (fun n ↦ H n y) atTop (𝓝 (h y)) := by
  set Q := timeCylinder (z.1 - r ^ 2) z.1 ⟨ball z.2 r, isOpen_ball⟩ with hQ
  have hQm : MeasurableSet (Q : Set (ℝ × E)) := Q.isOpen.measurableSet
  have hsq : 0 < r ^ 2 - ρ ^ 2 := by nlinarith
  set δ₀ := min ((r ^ 2 - ρ ^ 2) / 3) (r - ρ) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min (by positivity) (by linarith)
  set δ : ℕ → ℝ := fun n ↦ δ₀ / (n + 1) with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n ↦ by positivity
  have hδ1 : ∀ n, 3 * δ n ≤ r ^ 2 - ρ ^ 2 ∧ δ n ≤ r - ρ := fun n ↦ by
    have h1 : δ n ≤ δ₀ := div_le_self hδ₀0.le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    have h2 : δ₀ ≤ (r ^ 2 - ρ ^ 2) / 3 := min_le_left _ _
    exact ⟨by linarith, h1.trans (min_le_right _ _)⟩
  have hδt : Tendsto δ atTop (𝓝 0) := 
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let ψ : ℕ → ContDiffBump (0 : ℝ × E) := fun n ↦
    ⟨δ n / 2, δ n, half_pos (hδ0 n), half_lt_self (hδ0 n)⟩
  let σ : ℕ → ℝ × E := fun n ↦ (-(2 * δ n), 0)
  have hσ : Tendsto σ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ -(2 * δ n)) atTop (𝓝 0) := by simpa using (hδt.const_mul 2).neg
    exact h1.prodMk_nhds tendsto_const_nhds
  let k : ℕ → ℝ × E → ℝ := fun n y ↦ (ψ n).normed volume (y + σ n)
  have hg : MemLp ((Q : Set (ℝ × E)).indicator h) 2 volume :=
    (memLp_indicator_iff_restrict hQm.nullMeasurableSet).2 hh.1.memLp
  have hgN : ∀ᵐ y ∂volume, |(Q : Set (ℝ × E)).indicator h y| ≤ N := by
    have h1 : cylinder z r ⊇ Q := prod_mono Ioo_subset_Ioc_self Subset.rfl
    filter_upwards [(ae_restrict_iff' hQm).1 (ae_restrict_of_ae_restrict_of_subset h1 hb)] with y hy
    by_cases hyQ : y ∈ (Q : Set (ℝ × E))
    · rw [indicator_of_mem hyQ]
      exact hy hyQ
    · rwa [indicator_of_notMem hyQ, abs_zero]
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (tendsto_eLpNorm_convolution_shift hg (ψ := ψ) hδt hσ)).exists_seq_tendsto_ae
  let U : ℕ → Set (ℝ × E) := fun n ↦
    Ioo (z.1 - r ^ 2 + 3 * δ n) (z.1 + δ n) ×ˢ ball z.2 (r - δ n)
  have hks : ∀ n, ContDiff ℝ ∞ (k n) := fun n ↦
    (ψ n).contDiff_normed.comp (contDiff_id.add contDiff_const)
  have hkc : ∀ n, HasCompactSupport (k n) := fun n ↦
    (ψ n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.addRight (σ n))
  refine ⟨fun n ↦ (Q : Set (ℝ × E)).indicator h ⋆[lsmul ℝ ℝ, volume] k (ns n), fun n ↦ U (ns n),
    fun n ↦ ⟨isOpen_Ioo.prod isOpen_ball, hh.isCaloric_convolution (hks _) (hkc _) ?_, ?_,
      abs_convolution_shift_le hgN _ _⟩, ?_⟩
  · intro w hw y hy
    have h1 : w - y + σ (ns n) ∈ closedBall 0 (δ (ns n)) := by
      have h2 := tsupport_comp_subset_preimage ((ψ (ns n)).normed volume)
        (f := fun y ↦ y + σ (ns n)) (by fun_prop) hy
      rwa [mem_preimage, (ψ (ns n)).tsupport_normed_eq] at h2
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at h1
    obtain ⟨h2, h3⟩ := h1
    have h4 := abs_le.1 h2
    simp only [σ, Prod.fst_add, Prod.fst_sub] at h4
    simp only [σ, Prod.snd_add, Prod.snd_sub, add_zero] at h3
    refine ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, ?_⟩
    have h5 := dist_triangle y.2 w.2 z.2
    rw [dist_comm y.2 w.2, dist_eq_norm w.2 y.2] at h5
    exact mem_ball.2 (by linarith [mem_ball.1 hw.2])
  · rintro y ⟨hy1, hy2⟩
    exact ⟨⟨by linarith [hy1.1, (hδ1 (ns n)).1], by linarith [hy1.2, hδ0 (ns n)]⟩,
      ball_subset_ball (by linarith [(hδ1 (ns n)).2]) hy2⟩
  · have h1 : ∀ᵐ y ∂volume.restrict (cylinder z ρ), y ∈ (Q : Set (ℝ × E)) := by
      have h2 : ∀ᵐ y : ℝ × E ∂volume, y.1 ≠ z.1 :=
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
          (ν := (volume : Measure E))).ae (Measure.ae_ne volume z.1)
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_ball),
        ae_restrict_of_ae h2] with y hy hy'
      exact ⟨⟨by nlinarith [hy.1.1], lt_of_le_of_ne hy.1.2 hy'⟩, ball_subset_ball hρr.le hy.2⟩
    filter_upwards [h1, ae_restrict_of_ae hns] with y hy hy'
    rwa [indicator_of_mem hy] at hy'

end EllipticRegularity.Parabolic
