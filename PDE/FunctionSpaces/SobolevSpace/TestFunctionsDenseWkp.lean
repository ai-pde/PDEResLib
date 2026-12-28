import PDE.FunctionSpaces.SobolevSpace.MollificationConvergence
import PDE.FunctionSpaces.SobolevSpace.SmoothCutoffProduct
import PDE.FunctionSpaces.SobolevSpace.PositivePart
import PDE.FunctionSpaces.SobolevSpace.HkSpaces

/-!
# Density of test functions in `W^{1,p}(ℝᵈ)`: `W₀^{1,p}(ℝᵈ) = W^{1,p}(ℝᵈ)`

For `1 ≤ p < ∞` every `u ∈ W^{1,p}(ℝᵈ)` is a `W^{1,p}`-limit of (classes of) test functions
`C_c^∞(ℝᵈ)`, i.e. `Wkp0 d 1 p = ⊤` (`Sobolev.Wkp0_eq_top`).

**Proof.** Two approximation steps, each controlled component-wise through
`Sobolev.WkpU.norm_le_eLpNorm_add_sum` (`‖g‖_{W^{1,p}} ≤ ‖g‖_p + ∑ᵢ ‖∂ᵢg‖_p`):

1. *Cutoff.* With `ζ_m(x) = χ(x/(m+1))` for a fixed bump `χ` (`= 1` on `B(0,1)`, supported in
   `B(0,2)`), the products `ζ_m u ∈ W^{1,p}` (`Sobolev.smoothMulClass`) converge to `u`:
   `‖(ζ_m − 1) u‖_p → 0` and `‖(ζ_m − 1) ∂ᵢu‖_p → 0` by dominated convergence, and
   `‖∂ᵢζ_m · u‖_p ≤ (C/(m+1)) ‖u‖_p → 0`.
2. *Mollification.* For `v = ζ_m u` (vanishing a.e. outside `B(0, 2(m+1))`), the mollifications
   `v ⋆ η_n` are smooth with compact support, hence test functions, and converge to `v` in
   `W^{1,p}` since `∂ᵢ(v ⋆ η_n) = (∂ᵢv) ⋆ η_n` (`fderiv_mollify_eq_mollify_weakDeriv`) and
   mollification converges in `L^p` (`Sobolev.tendsto_eLpNorm_mollify_sub`).

Also provided: the class of a test function as an element of `W^{1,p}(U)` for every `p`
(`Sobolev.testElem`), and its membership in the generating set of `W₀^{1,p}(U)`.
-/

open MeasureTheory ENNReal Filter Topology NNReal Metric Set
open scoped Convolution

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-! ## Test functions as Sobolev elements (any `p`) -/

/-- The `L¹_loc(U)` class of a continuous compactly supported function. -/
noncomputable def testClass {φ : (Fin d → ℝ) → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ) :
    Lp_locU d 1 U :=
  ⟨AEEqFun.mk φ hφc.aestronglyMeasurable, fun _C _hC hCU ↦
    (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl) (AEEqFun.coeFn_mk _ _))).mpr
      ((hφc.memLp_of_hasCompactSupport hφs).mono_measure Measure.restrict_le_self)⟩

theorem testClass_coe {φ : (Fin d → ℝ) → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ) :
    (((testClass (U := U) hφc hφs : Lp_locU d 1 U) : (Fin d → ℝ) →ₘ[μU d U] ℝ) :
      (Fin d → ℝ) → ℝ) =ᵐ[μU d U] φ :=
  AEEqFun.coeFn_mk _ _

theorem testClass_memLp {φ : (Fin d → ℝ) → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ)
    {p : ℝ≥0∞} :
    MemLp (((testClass (U := U) hφc hφs : Lp_locU d 1 U) : (Fin d → ℝ) →ₘ[μU d U] ℝ) :
      (Fin d → ℝ) → ℝ) p (μU d U) :=
  (memLp_congr_ae (testClass_coe hφc hφs)).mpr
    ((hφc.memLp_of_hasCompactSupport hφs).mono_measure Measure.restrict_le_self)

/-- A test-function class lies in `W^{1,p}(U)` for every `p`. -/
theorem testClass_mem_WkpU {hU : IsOpen U} {p : ℝ≥0∞} {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) :
    testClass (U := U) hφ.2.2.continuous hφ.1 ∈ WkpU d 1 p U hU := by
  refine ⟨testClass_memLp hφ.2.2.continuous hφ.1, ?_⟩
  rintro ⟨nv, hpos⟩ hn s
  have h1 : nv = 1 := by
    have h2 : nv ≤ 1 := hn
    omega
  subst h1
  have hDCc := FderivCcinfty s hφ
  have hIs : IsWeakMultiDerivU U s (testClass (U := U) hφ.2.2.continuous hφ.1)
      (testClass (U := U) hDCc.2.2.continuous hDCc.1) :=
    isWeakMultiDerivU_one_of_Cc hU hφ s
      (testClass_coe hφ.2.2.continuous hφ.1) (testClass_coe hDCc.2.2.continuous hDCc.1)
  refine ⟨⟨testClass (U := U) hDCc.2.2.continuous hDCc.1, hIs⟩, ?_⟩
  have huniq := WeakmultiderivU_unique hU s (testClass (U := U) hφ.2.2.continuous hφ.1)
    ⟨testClass (U := U) hDCc.2.2.continuous hDCc.1, hIs⟩
    (testClass (U := U) hDCc.2.2.continuous hDCc.1) hIs
  exact (memLp_congr_ae huniq).mpr (testClass_memLp hDCc.2.2.continuous hDCc.1)

/-- A test function `φ ∈ C_c^∞(U)` as an element of `W^{1,p}(U)`. -/
noncomputable def testElem {hU : IsOpen U} (p : ℝ≥0∞) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) : WkpU d 1 p U hU :=
  ⟨testClass (U := U) hφ.2.2.continuous hφ.1, testClass_mem_WkpU hφ⟩

theorem testElem_coe {hU : IsOpen U} (p : ℝ≥0∞) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) :
    ((testElem (hU := hU) p hφ : WkpU d 1 p U hU) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] φ :=
  testClass_coe hφ.2.2.continuous hφ.1

theorem testElem_mem_baseSet {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) :
    testElem (hU := hU) p hφ ∈ WkpU0.baseSet d 1 p U hU :=
  ⟨φ, hφ, testElem_coe p hφ⟩

/-- The weak derivative of a test-function element is its classical partial derivative. -/
theorem weakDeriv_testElem_ae {hU : IsOpen U} (p : ℝ≥0∞) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) (i : Fin d) :
    (WkpU.weakDeriv (testElem (hU := hU) p hφ) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x ↦ fderiv ℝ φ x (Pi.single i 1) := by
  have hDCc := FderivCcinfty (fun _ : Fin 1 ↦ i) hφ
  have hIs : IsWeakMultiDerivU U (fun _ : Fin 1 ↦ i) (testElem (hU := hU) p hφ).val
      (testClass (U := U) hDCc.2.2.continuous hDCc.1) :=
    isWeakMultiDerivU_one_of_Cc hU hφ (fun _ ↦ i) (testElem_coe p hφ)
      (testClass_coe hDCc.2.2.continuous hDCc.1)
  have huniq := WeakmultiderivU_unique hU (fun _ : Fin 1 ↦ i) (testElem (hU := hU) p hφ).val
    (WkpU.hasWeakDeriv _ 1 le_rfl (fun _ ↦ i))
    (testClass (U := U) hDCc.2.2.continuous hDCc.1) hIs
  refine huniq.trans ((testClass_coe hDCc.2.2.continuous hDCc.1).trans (.of_forall fun x ↦ ?_))
  dsimp only
  rw [iteratedFDeriv_one_apply]
  rfl

/-! ## The `W^{1,p}` norm is controlled by the component `L^p` norms -/

/-- `‖g‖_{W^{k,p}} ≤ ∑_{|s| ≤ k} ‖D^s g‖_p` (real parts). -/
theorem WkpU.norm_le_sum_derivELpNorm {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : WkpU d k p U hU) :
    ‖g‖ ≤ ∑ n : Fin (k + 1), ∑ s : Fin n.val → Fin d, (WkpU.derivELpNorm g n.val s).toReal := by
  show (WkpU.eNorm k p g).toReal ≤ _
  simp only [WkpU.eNorm]
  split_ifs with hp_top
  · have hmono := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun n _ ↦ ENNReal.sum_ne_top.mpr fun s _ ↦
        WkpU.derivELpNorm_ne_top g n s)
      (iSup_le fun n ↦ iSup_le fun s ↦
        (Finset.single_le_sum (f := fun s' : Fin n.val → Fin ↑d ↦ WkpU.derivELpNorm g n.val s')
          (fun _ _ ↦ zero_le) (Finset.mem_univ s)).trans
        (Finset.single_le_sum (f := fun n' : Fin (k+1) ↦
          ∑ s' : Fin n'.val → Fin ↑d, WkpU.derivELpNorm g n'.val s')
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ zero_le) (Finset.mem_univ n)))
    simp_rw [ENNReal.toReal_sum (fun n _ ↦ ENNReal.sum_ne_top.mpr fun s _ ↦
        WkpU.derivELpNorm_ne_top g n s),
      ENNReal.toReal_sum (fun s _ ↦ WkpU.derivELpNorm_ne_top g _ s)] at hmono; exact hmono
  · have hp1 : 1 ≤ p.toReal := ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
    have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_sum (fun n _ ↦ ENNReal.sum_ne_top.mpr fun s _ ↦
        ENNReal.rpow_ne_top_of_nonneg hp_pos.le (WkpU.derivELpNorm_ne_top g n s))]
    simp_rw [ENNReal.toReal_sum (fun s _ ↦ ENNReal.rpow_ne_top_of_nonneg hp_pos.le
        (WkpU.derivELpNorm_ne_top g _ s)), ← ENNReal.toReal_rpow]
    haveI : Nonempty (Σ n : Fin (k+1), Fin n.val → Fin ↑d) := ⟨⟨⟨0, k.succ_pos⟩, Fin.elim0⟩⟩
    let e := Fintype.equivFin (Σ n : Fin (k + 1), Fin n.val → Fin ↑d)
    rw [(Fintype.sum_sigma (fun i : Σ n : Fin (k+1), Fin n.val → Fin ↑d ↦
            (WkpU.derivELpNorm g i.1.val i.2).toReal ^ p.toReal)).symm,
        (Fintype.sum_sigma (fun i : Σ n : Fin (k+1), Fin n.val → Fin ↑d ↦
            (WkpU.derivELpNorm g i.1.val i.2).toReal)).symm,
        ← e.symm.sum_comp _, ← e.symm.sum_comp _]
    exact NNReal.rpow_sum_le_sum hp1 _ Fintype.card_pos
      (fun j ↦ ⟨(WkpU.derivELpNorm g (e.symm j).1.val (e.symm j).2).toReal,
                 ENNReal.toReal_nonneg⟩)

/-- **`W^{1,p}` norm bound by components**: `‖g‖ ≤ ‖g‖_p + ∑ᵢ ‖∂ᵢg‖_p`. -/
theorem WkpU.norm_le_eLpNorm_add_sum {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : WkpU d 1 p U hU) :
    ‖g‖ ≤ (eLpNorm (g : (Fin d → ℝ) → ℝ) p (μU d U)).toReal +
      ∑ i, (eLpNorm (WkpU.weakDeriv g 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) p (μU d U)).toReal := by
  refine (WkpU.norm_le_sum_derivELpNorm g).trans (le_of_eq ?_)
  rw [Fin.sum_univ_two]
  congr 1
  · simp only [Fin.val_zero]
    rw [Fintype.sum_unique]
    rfl
  · simp only [Fin.val_one]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun s ↦ ?_
    have hs : s = fun _ ↦ s 0 := funext fun j ↦ by rw [Fin.fin_one_eq_zero j]
    rw [WkpU.eLpNorm_weakDeriv_eq g 1 le_rfl]
    congr 2

/-- If all component `L^p` norms of `g j` tend to `0`, so does `‖g j‖_{W^{1,p}}`. -/
theorem WkpU.tendsto_norm_zero_of_components {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} {l : Filter ι} {g : ι → WkpU d 1 p U hU}
    (h0 : Tendsto (fun j ↦ eLpNorm (g j : (Fin d → ℝ) → ℝ) p (μU d U)) l (𝓝 0))
    (h1 : ∀ i : Fin d, Tendsto (fun j ↦
      eLpNorm (WkpU.weakDeriv (g j) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) p (μU d U)) l (𝓝 0)) :
    Tendsto (fun j ↦ ‖g j‖) l (𝓝 0) := by
  refine squeeze_zero (fun j ↦ norm_nonneg _) (fun j ↦ WkpU.norm_le_eLpNorm_add_sum (g j)) ?_
  have hA : Tendsto (fun j ↦ (eLpNorm (g j : (Fin d → ℝ) → ℝ) p (μU d U)).toReal) l (𝓝 0) :=
    (ENNReal.tendsto_toReal zero_ne_top).comp h0
  have hB : Tendsto (fun j ↦ ∑ i, (eLpNorm
      (WkpU.weakDeriv (g j) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) p (μU d U)).toReal) l (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun i _ ↦
      (ENNReal.tendsto_toReal zero_ne_top).comp (h1 i)
    simp only [ENNReal.toReal_zero, Finset.sum_const_zero] at this
    exact this
  have := hA.add hB
  rw [add_zero] at this
  exact this

/-! ## Smooth cutoffs `ζ_R(x) = χ(x/R)` -/

/-- A fixed smooth bump: `= 1` on `closedBall 0 1`, supported in `ball 0 2`, values in `[0,1]`. -/
noncomputable def cutoffBump (d : ℕ+) : ContDiffBump (0 : Fin d → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The rescaled cutoff `ζ_R(x) = χ(x / R)`: `= 1` on `closedBall 0 R`, `= 0` outside `ball 0 (2R)`. -/
noncomputable def cutoff (R : ℝ) (x : Fin d → ℝ) : ℝ := cutoffBump d (R⁻¹ • x)

theorem cutoff_nonneg (R : ℝ) (x : Fin d → ℝ) : 0 ≤ cutoff R x := (cutoffBump d).nonneg

theorem cutoff_le_one (R : ℝ) (x : Fin d → ℝ) : cutoff R x ≤ 1 := (cutoffBump d).le_one

theorem cutoff_eq_one {R : ℝ} (hR : 0 < R) {x : Fin d → ℝ} (hx : ‖x‖ ≤ R) : cutoff R x = 1 := by
  apply (cutoffBump d).one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
  show R⁻¹ * ‖x‖ ≤ 1
  rw [inv_mul_le_iff₀ hR, mul_one]; exact hx

theorem cutoff_eq_zero {R : ℝ} (hR : 0 < R) {x : Fin d → ℝ} (hx : 2 * R ≤ ‖x‖) : cutoff R x = 0 := by
  apply (cutoffBump d).zero_of_le_dist
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
  show (2 : ℝ) ≤ R⁻¹ * ‖x‖
  rw [le_inv_mul_iff₀ hR]; linarith

theorem contDiff_cutoff (R : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutoff (d := d) R) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin d → ℝ ↦ R⁻¹ • x) :=
    contDiff_const_smul R⁻¹
  exact (cutoffBump d).contDiff.comp h

theorem continuous_cutoff (R : ℝ) : Continuous (cutoff (d := d) R) := (contDiff_cutoff R).continuous

theorem hasCompactSupport_cutoff {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoff (d := d) R) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Fin d → ℝ) (2 * R)) fun x hx ↦
    cutoff_eq_zero hR (by
      rw [mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le)

theorem cutoff_mem_Cc_infty {R : ℝ} (hR : 0 < R) : cutoff (d := d) R ∈ Cc_infty d :=
  ⟨hasCompactSupport_cutoff hR, subset_univ _, contDiff_cutoff R⟩

theorem fderiv_cutoff_apply {R : ℝ} (hR : 0 < R) (x v : Fin d → ℝ) :
    fderiv ℝ (cutoff R) x v = R⁻¹ * fderiv ℝ (cutoffBump d) (R⁻¹ • x) v := by
  have hχ : HasFDerivAt (cutoffBump d) (fderiv ℝ (cutoffBump d) (R⁻¹ • x)) (R⁻¹ • x) :=
    (((cutoffBump d).contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hlin : HasFDerivAt (fun y : Fin d → ℝ ↦ R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have h := hχ.comp x hlin
  have hR0 : R ≠ 0 := hR.ne'
  rw [show cutoff (d := d) R = (cutoffBump d) ∘ fun y : Fin d → ℝ ↦ R⁻¹ • y from rfl, h.fderiv]
  simp [smul_eq_mul]

/-- The partial derivatives of the cutoffs are bounded by `C / R`. -/
theorem exists_cutoff_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ (x : Fin d → ℝ) (i : Fin d),
      |fderiv ℝ (cutoff R) x (Pi.single i 1)| ≤ C / R := by
  have hcont : Continuous (fderiv ℝ (cutoffBump d)) :=
    ((cutoffBump d).contDiff (n := 1)).continuous_fderiv (by simp)
  have hcs : HasCompactSupport (fderiv ℝ (cutoffBump d)) :=
    (cutoffBump d).hasCompactSupport.fderiv (𝕜 := ℝ)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨C, le_trans (norm_nonneg _) (hC 0), fun R hR x i ↦ ?_⟩
  rw [fderiv_cutoff_apply hR, abs_mul, abs_inv, abs_of_pos hR, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hR.le)
  calc |fderiv ℝ (cutoffBump d) (R⁻¹ • x) (Pi.single i 1)|
      = ‖fderiv ℝ (cutoffBump d) (R⁻¹ • x) (Pi.single i 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ (cutoffBump d) (R⁻¹ • x)‖ * ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (cutoffBump d) (R⁻¹ • x)‖ := by rw [Pi.norm_single, norm_one, mul_one]
    _ ≤ C := hC _

/-! ## Dominated convergence for the cutoffs -/

/-- `‖ζ_m f − f‖_p → 0` for `f ∈ L^p` (`p < ∞`), along `R = m + 1 → ∞`. -/
theorem tendsto_eLpNorm_cutoff_mul_sub {μ : Measure (Fin d → ℝ)} {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hpt : p ≠ ⊤) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f p μ) :
    Tendsto (fun m : ℕ ↦ eLpNorm (fun x ↦ cutoff ((m : ℝ) + 1) x * f x - f x) p μ) atTop (𝓝 0) := by
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hmeas : ∀ m : ℕ, AEStronglyMeasurable (fun x ↦ cutoff ((m : ℝ) + 1) x * f x - f x) μ :=
    fun m ↦ ((continuous_cutoff _).aestronglyMeasurable.mul hf.aestronglyMeasurable).sub hf.aestronglyMeasurable
  have hlint : Tendsto (fun m : ℕ ↦ ∫⁻ x, ‖cutoff ((m : ℝ) + 1) x * f x - f x‖ₑ ^ p.toReal ∂μ)
      atTop (𝓝 0) := by
    have h0 : (∫⁻ (_x : Fin d → ℝ), ‖(0 : ℝ)‖ₑ ^ p.toReal ∂μ) = 0 := by
      simp [ENNReal.zero_rpow_of_pos hpR]
    rw [← h0]
    refine tendsto_lintegral_of_dominated_convergence' (fun x ↦ ‖f x‖ₑ ^ p.toReal)
      (fun m ↦ (hmeas m).aemeasurable.enorm.pow_const _) (fun m ↦ ae_of_all _ fun x ↦ ?_) ?_ ?_
    · refine ENNReal.rpow_le_rpow ?_ hpR.le
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show cutoff ((m : ℝ) + 1) x * f x - f x = (cutoff ((m : ℝ) + 1) x - 1) * f x by ring, abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [abs_le]
      constructor <;> linarith [cutoff_nonneg ((m : ℝ) + 1) x, cutoff_le_one ((m : ℝ) + 1) x]
    · have := hf.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt (by fun_prop)] at this
      exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mp this |>.ne
    · refine ae_of_all _ fun x ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      filter_upwards [eventually_ge_atTop N] with m hm
      have h1 : cutoff ((m : ℝ) + 1) x = 1 :=
        cutoff_eq_one (by positivity) (by
          calc ‖x‖ ≤ (N : ℝ) := hN
            _ ≤ (m : ℝ) := by exact_mod_cast hm
            _ ≤ (m : ℝ) + 1 := by linarith)
      simp [h1, ENNReal.zero_rpow_of_pos hpR]
  have heq : ∀ m : ℕ, eLpNorm (fun x ↦ cutoff ((m : ℝ) + 1) x * f x - f x) p μ
      = (∫⁻ x, ‖cutoff ((m : ℝ) + 1) x * f x - f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
    fun m ↦ eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt (by fun_prop)
  simp_rw [heq]
  have h0 : (0 : ℝ≥0∞) = 0 ^ (1 / p.toReal) := by
    rw [ENNReal.zero_rpow_of_pos (by positivity)]
  rw [h0]
  exact (ENNReal.continuous_rpow_const.tendsto _).comp hlint

/-- `‖∂ᵢζ_R · f‖_p ≤ (C / R) ‖f‖_p`. -/
theorem eLpNorm_fderiv_cutoff_mul_le {μ : Measure (Fin d → ℝ)} {p : ℝ≥0∞} {C R : ℝ}
    (hC : ∀ (x : Fin d → ℝ) (i : Fin d), |fderiv ℝ (cutoff R) x (Pi.single i 1)| ≤ C / R)
    (f : (Fin d → ℝ) → ℝ) (i : Fin d) :
    eLpNorm (fun x ↦ fderiv ℝ (cutoff R) x (Pi.single i 1) * f x) p μ
      ≤ ENNReal.ofReal (C / R) * eLpNorm f p μ := by
  have hCR : 0 ≤ C / R := le_trans (abs_nonneg _) (hC 0 i)
  calc eLpNorm (fun x ↦ fderiv ℝ (cutoff R) x (Pi.single i 1) * f x) p μ
      ≤ eLpNorm ((C / R) • f) p μ := by
        refine eLpNorm_mono_ae (by fun_prop) (ae_of_all _ fun x ↦ ?_)
        simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
        rw [abs_of_nonneg hCR]
        exact mul_le_mul_of_nonneg_right (hC x i) (abs_nonneg _)
    _ = ENNReal.ofReal (C / R) * eLpNorm f p μ := by
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hCR]

/-- `‖∂ᵢζ_m · f‖_p → 0` for `f ∈ L^p`, along `R = m + 1 → ∞`. -/
theorem tendsto_eLpNorm_fderiv_cutoff_mul {μ : Measure (Fin d → ℝ)} {p : ℝ≥0∞} {C : ℝ}
    (hC : ∀ R : ℝ, 0 < R → ∀ (x : Fin d → ℝ) (i : Fin d),
      |fderiv ℝ (cutoff R) x (Pi.single i 1)| ≤ C / R)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f p μ) (i : Fin d) :
    Tendsto (fun m : ℕ ↦ eLpNorm (fun x ↦ fderiv ℝ (cutoff ((m : ℝ) + 1)) x (Pi.single i 1) * f x)
      p μ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (C / ((m : ℝ) + 1)) * eLpNorm f p μ) atTop (𝓝 0) := by
    have h1' : Tendsto (fun m : ℕ ↦ C / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun m ↦ ?_
      simp [Function.comp]
    have h1 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (C / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal h1'
      simpa using this
    have := ENNReal.Tendsto.mul_const h1 (Or.inr hf.eLpNorm_ne_top)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun m ↦ ?_
  exact eLpNorm_fderiv_cutoff_mul_le (hC _ (by positivity)) f i

/-! ## Step 1: cutoff approximation in `W^{1,p}(ℝᵈ)` -/

theorem WkpU.coeFn_sub' {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞} (f g : WkpU d k p U hU) :
    ⇑(f - g) =ᵐ[μU d U] fun x ↦ f x - g x :=
  AEEqFun.coeFn_sub f.val.val g.val.val

/-- The cutoff product `ζ_{m+1} u ∈ W^{1,p}(ℝᵈ)`. -/
noncomputable def cutoffElem {p : ℝ≥0∞} (m : ℕ) (u : WkpU d 1 p Set.univ isOpen_univ) :
    WkpU d 1 p Set.univ isOpen_univ :=
  ⟨smoothMulClass (cutoff_mem_Cc_infty (R := (m : ℝ) + 1) (by positivity)) u.val,
    smoothMulClass_mem_WkpU (cutoff_mem_Cc_infty (R := (m : ℝ) + 1) (by positivity)) u⟩

theorem cutoffElem_coe {p : ℝ≥0∞} (m : ℕ) (u : WkpU d 1 p Set.univ isOpen_univ) :
    ⇑(cutoffElem m u) =ᵐ[μU d Set.univ] fun x ↦ cutoff ((m : ℝ) + 1) x * u x :=
  smoothMulClass_coe (cutoff_mem_Cc_infty (R := (m : ℝ) + 1) (by positivity)) u.val

theorem weakDeriv_cutoffElem_ae {p : ℝ≥0∞} (m : ℕ) (u : WkpU d 1 p Set.univ isOpen_univ) (i : Fin d) :
    (WkpU.weakDeriv (cutoffElem m u) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d Set.univ] fun x ↦ cutoff ((m : ℝ) + 1) x *
        (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x +
        fderiv ℝ (cutoff ((m : ℝ) + 1)) x (Pi.single i 1) * u x :=
  weakDeriv_smoothMulClass_ae (cutoff_mem_Cc_infty (R := (m : ℝ) + 1) (by positivity)) u i

/-- Every `x` outside `closedBall 0 (2(m+1))` is a zero of `cutoffElem m u`'s representative. -/
theorem cutoffElem_ae_eq_zero_outside {p : ℝ≥0∞} (m : ℕ) (u : WkpU d 1 p Set.univ isOpen_univ) :
    ∀ᵐ x ∂(μU d Set.univ), 2 * ((m : ℝ) + 1) ≤ ‖x‖ → (cutoffElem m u) x = 0 := by
  filter_upwards [cutoffElem_coe m u] with x hx hx2
  rw [hx, cutoff_eq_zero (by positivity) hx2, zero_mul]

/-- **Cutoff approximation**: `ζ_{m+1} u → u` in `W^{1,p}(ℝᵈ)` for `1 ≤ p < ∞`. -/
theorem tendsto_cutoffElem {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (u : WkpU d 1 p Set.univ isOpen_univ) :
    Tendsto (fun m : ℕ ↦ ‖cutoffElem m u - u‖) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  obtain ⟨C, -, hC⟩ := exists_cutoff_deriv_bound (d := d)
  refine WkpU.tendsto_norm_zero_of_components ?_ ?_
  · refine (tendsto_eLpNorm_cutoff_mul_sub hp0 hpt (WkpU.memLp u)).congr fun m ↦ ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [WkpU.coeFn_sub' (cutoffElem m u) u, cutoffElem_coe m u] with x hx1 hx2
    rw [hx2] at hx1
    exact hx1.symm
  · intro i
    set gi : (Fin d → ℝ) → ℝ := ⇑(WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i)) with hgi
    have hgi_mem : MemLp gi p (μU d Set.univ) := WkpU.weakDeriv_memLp u 1 le_rfl _
    have hA := tendsto_eLpNorm_cutoff_mul_sub hp0 hpt hgi_mem
    have hB := tendsto_eLpNorm_fderiv_cutoff_mul hC (WkpU.memLp u) i
    have hsum := hA.add hB
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
      fun m ↦ ?_
    have hae : (WkpU.weakDeriv (cutoffElem m u - u) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ)
        =ᵐ[μU d Set.univ] fun x ↦ (cutoff ((m : ℝ) + 1) x * gi x - gi x) +
          fderiv ℝ (cutoff ((m : ℝ) + 1)) x (Pi.single i 1) * u x := by
      filter_upwards [WkpU.weakDeriv_sub (cutoffElem m u) u 1 le_rfl (fun _ ↦ i),
        weakDeriv_cutoffElem_ae m u i] with x hx1 hx2
      rw [hx1, hx2]; ring
    rw [eLpNorm_congr_ae hae]
    refine eLpNorm_add_le hp1
    · exact ((continuous_cutoff _).aestronglyMeasurable.mul hgi_mem.aestronglyMeasurable).sub hgi_mem.aestronglyMeasurable
    · exact (((contDiff_cutoff _).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable.mul (WkpU.aestronglyMeasurable u)

/-! ## Step 2: mollification of a compactly supported Sobolev element -/

/-- If `f` vanishes a.e. outside `closedBall 0 ρ`, its mollification vanishes outside
`closedBall 0 (ρ + rOut)`. -/
theorem mollify_eq_zero_of_ae_zero_outside (φ : ContDiffBump (0 : Fin d → ℝ))
    {f : (Fin d → ℝ) →ₘ[μU d Set.univ] ℝ} {ρ : ℝ}
    (hf : ∀ᵐ t ∂(μU d Set.univ), ρ ≤ ‖t‖ → f t = 0)
    {x : Fin d → ℝ} (hx : ρ + φ.rOut ≤ ‖x‖) :
    mollify φ Set.univ f x = 0 := by
  rw [mollify_eq_integral_muU φ isOpen_univ]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf] with t ht
  by_cases h : ‖x - t‖ < φ.rOut
  · have hρ : ρ ≤ ‖t‖ := by
      have := norm_sub_norm_le x t
      linarith
    rw [ht hρ, zero_smul]
    rfl
  · have hns : x - t ∉ Function.support (φ.normed volume) := by
      rw [φ.support_normed_eq, mem_ball, dist_zero_right]
      exact h
    rw [Function.notMem_support.mp hns, smul_zero]
    rfl

theorem hasCompactSupport_mollify_of_ae_zero_outside (φ : ContDiffBump (0 : Fin d → ℝ))
    {f : (Fin d → ℝ) →ₘ[μU d Set.univ] ℝ} {ρ : ℝ}
    (hf : ∀ᵐ t ∂(μU d Set.univ), ρ ≤ ‖t‖ → f t = 0) :
    HasCompactSupport (mollify φ Set.univ f) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Fin d → ℝ) (ρ + φ.rOut)) fun x hx ↦
    mollify_eq_zero_of_ae_zero_outside φ hf (by
      rw [mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le)

/-- The mollification of an `L^p` class vanishing a.e. outside a ball is a test function. -/
theorem mollify_mem_Cc_infty {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : ContDiffBump (0 : Fin d → ℝ))
    {f : (Fin d → ℝ) →ₘ[μU d Set.univ] ℝ} (hfp : MemLp f p (μU d Set.univ)) {ρ : ℝ}
    (hf : ∀ᵐ t ∂(μU d Set.univ), ρ ≤ ‖t‖ → f t = 0) :
    mollify φ Set.univ f ∈ Cc_infty d :=
  ⟨hasCompactSupport_mollify_of_ae_zero_outside φ hf, subset_univ _,
    mollify_contDiff φ isOpen_univ hfp (n := ⊤)⟩

/-- The test-function elements `v ⋆ η_n ∈ W^{1,p}(ℝᵈ)` approximating a compactly supported `v`. -/
noncomputable def mollifyElem {p : ℝ≥0∞} [Fact (1 ≤ p)] (v : WkpU d 1 p Set.univ isOpen_univ)
    {ρ : ℝ} (hv : ∀ᵐ t ∂(μU d Set.univ), ρ ≤ ‖t‖ → v t = 0) (n : ℕ) :
    WkpU d 1 p Set.univ isOpen_univ :=
  testElem p (mollify_mem_Cc_infty (Mollifier.stdBumpSeq n) (WkpU.memLp v) hv)

theorem mollifyElem_mem_baseSet {p : ℝ≥0∞} [Fact (1 ≤ p)] (v : WkpU d 1 p Set.univ isOpen_univ)
    {ρ : ℝ} (hv : ∀ᵐ t ∂(μU d Set.univ), ρ ≤ ‖t‖ → v t = 0) (n : ℕ) :
    mollifyElem v hv n ∈ WkpU0.baseSet d 1 p Set.univ isOpen_univ :=
  testElem_mem_baseSet _

/-- **Mollification approximation**: `v ⋆ η_n → v` in `W^{1,p}(ℝᵈ)` (`1 ≤ p < ∞`) for `v`
vanishing a.e. outside a ball. -/
theorem tendsto_mollifyElem {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (v : WkpU d 1 p Set.univ isOpen_univ)
    {ρ : ℝ} (hv : ∀ᵐ t ∂(μU d Set.univ), ρ ≤ ‖t‖ → v t = 0) :
    Tendsto (fun n : ℕ ↦ ‖mollifyElem v hv n - v‖) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  refine WkpU.tendsto_norm_zero_of_components ?_ ?_
  · refine (tendsto_eLpNorm_mollify_sub isOpen_univ hp1 hpt (WkpU.memLp v)).congr fun n ↦ ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [WkpU.coeFn_sub' (mollifyElem v hv n) v,
      testElem_coe p (mollify_mem_Cc_infty (Mollifier.stdBumpSeq n) (WkpU.memLp v) hv)]
      with x hx1 hx2
    have hx2' : (mollifyElem v hv n) x = mollify (Mollifier.stdBumpSeq n) Set.univ v.val.val x := hx2
    rw [hx2'] at hx1
    exact hx1.symm
  · intro i
    refine (tendsto_eLpNorm_mollify_sub isOpen_univ hp1 hpt
      (WkpU.weakDeriv_memLp v 1 le_rfl (fun _ ↦ i))).congr fun n ↦ ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [WkpU.weakDeriv_sub (mollifyElem v hv n) v 1 le_rfl (fun _ ↦ i),
      weakDeriv_testElem_ae p (mollify_mem_Cc_infty (Mollifier.stdBumpSeq n) (WkpU.memLp v) hv) i]
      with x hx1 hx2
    have hx2' : (WkpU.weakDeriv (mollifyElem v hv n) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x
        = fderiv ℝ (mollify (Mollifier.stdBumpSeq n) Set.univ v.val.val) x (Pi.single i 1) := hx2
    have h3 := fderiv_mollify_eq_mollify_weakDeriv (Mollifier.stdBumpSeq n) v i x (subset_univ _)
    rw [hx1, hx2', h3]

/-! ## Main theorem: `W₀^{1,p}(ℝᵈ) = W^{1,p}(ℝᵈ)` -/

/-- **Density of test functions in `W^{1,p}(ℝᵈ)`**: every `u ∈ W^{1,p}(ℝᵈ)` (`1 ≤ p < ∞`) lies in
`W₀^{1,p}(ℝᵈ)`, the closure of the test-function classes. -/
theorem mem_Wkp0 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (u : WkpU d 1 p Set.univ isOpen_univ) :
    u ∈ WkpU0 d 1 p Set.univ isOpen_univ := by
  show u ∈ closure (WkpU0.baseSet d 1 p Set.univ isOpen_univ)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := ((tendsto_cutoffElem hpt u).eventually (gt_mem_nhds (half_pos hε))).exists
  set v := cutoffElem m u with hvdef
  have hv : ∀ᵐ t ∂(μU d Set.univ), 2 * ((m : ℝ) + 1) ≤ ‖t‖ → v t = 0 :=
    cutoffElem_ae_eq_zero_outside m u
  obtain ⟨n, hn⟩ := ((tendsto_mollifyElem hpt v hv).eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨mollifyElem v hv n, mollifyElem_mem_baseSet v hv n, ?_⟩
  rw [dist_eq_norm]
  calc ‖u - mollifyElem v hv n‖ = ‖(u - v) + (v - mollifyElem v hv n)‖ := by congr 1; abel
    _ ≤ ‖u - v‖ + ‖v - mollifyElem v hv n‖ := norm_add_le _ _
    _ = ‖v - u‖ + ‖mollifyElem v hv n - v‖ := by
        have h1 : ‖u - v‖ = ‖v - u‖ := norm_sub_rev u v
        have h2 : ‖v - mollifyElem v hv n‖ = ‖mollifyElem v hv n - v‖ := norm_sub_rev _ _
        rw [h1, h2]
    _ < ε / 2 + ε / 2 := add_lt_add hm hn
    _ = ε := add_halves ε

/-- **`W₀^{1,p}(ℝᵈ) = W^{1,p}(ℝᵈ)`** for `1 ≤ p < ∞`. -/
theorem Wkp0_eq_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) : Wkp0 d 1 p = ⊤ :=
  eq_top_iff.mpr fun u _ ↦ mem_Wkp0 hpt u

/-- The `W^{1,p}` norm only depends on the a.e. absolute values of the function and of its weak
derivatives: if `|v| = |u|` and `|∂ᵢv| = |∂ᵢu|` a.e. for all `i`, then `‖v‖ = ‖u‖`. -/
theorem WkpU.norm_eq_of_ae_abs_eq {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : WkpU d 1 p U hU)
    (h0 : ∀ᵐ x ∂(μU d U), |(v : (Fin d → ℝ) → ℝ) x| = |(u : (Fin d → ℝ) → ℝ) x|)
    (h1 : ∀ i : Fin d, ∀ᵐ x ∂(μU d U),
      |(WkpU.weakDeriv v 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x|
        = |(WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x|) :
    ‖v‖ = ‖u‖ := by
  have hcomp : ∀ (n : ℕ) (s : Fin n → Fin d),
      WkpU.derivELpNorm v n s = WkpU.derivELpNorm u n s := by
    intro n s
    cases n with
    | zero =>
      simp only [WkpU.derivELpNorm]
      exact eLpNorm_congr_norm_ae (by fun_prop) (by fun_prop) (h0.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
    | succ m =>
      simp only [WkpU.derivELpNorm]
      split_ifs with hn
      · cases m with
        | zero =>
          have hs : s = fun _ ↦ s 0 := funext fun j ↦ by rw [Fin.fin_one_eq_zero j]
          rw [hs]
          exact eLpNorm_congr_norm_ae (by fun_prop) (by fun_prop) ((h1 (s 0)).mono fun x hx ↦ by
            simpa [Real.norm_eq_abs] using hx)
        | succ m' =>
          exfalso
          have : m' + 1 + 1 ≤ 1 := hn
          omega
      · rfl
  show (WkpU.eNorm 1 p v).toReal = (WkpU.eNorm 1 p u).toReal
  simp only [WkpU.eNorm, hcomp]

end Sobolev
