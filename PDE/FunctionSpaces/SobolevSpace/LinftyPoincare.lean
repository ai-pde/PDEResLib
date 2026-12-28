import PDE.FunctionSpaces.SobolevSpace.BoundedDomainSmoothElements

/-!
# The `L^∞` Poincaré inequality on `W₀^{1,∞}(U)` for bounded `U`

For a test function `φ ∈ C_c^∞(U)` with `U` contained in the slab `{|x₁| < R}`, the fundamental
theorem of calculus along the first coordinate gives `|φ(x)| ≤ 2R ‖∂₁φ‖_∞`. The same bound passes
to the closure `W₀^{1,∞}(U)`: `‖u‖_{L^∞} ≤ 2R ‖∂₁u‖_{L^∞} ≤ 2R Σᵢ ‖∂ᵢu‖_{L^∞}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- **FTC bound along the first coordinate**: if `φ ∈ C¹` has compact support inside the slab
`{|x₀| ≤ R}` and `|∂₀φ| ≤ M` everywhere, then `|φ(x)| ≤ 2R M`. -/
theorem abs_le_of_tsupport_subset_slab {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : tsupport φ ⊆ {x | |x 0| ≤ R}) {M : ℝ}
    (hM : ∀ y, |fderiv ℝ φ y (Pi.single 0 1)| ≤ M) (x : Fin d → ℝ) : |φ x| ≤ 2 * R * M := by
  -- Non-negativity of M
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  -- Define g(t) = φ(update x 0 t) and its derivative
  set g : ℝ → ℝ := fun t ↦ φ (Function.update x 0 t) with hg_def
  set g' : ℝ → ℝ := fun t ↦ fderiv ℝ φ (Function.update x 0 t) (Pi.single 0 1) with hg'_def
  -- g is C^1 (composition of C^1 maps)
  have hF_smooth : ContDiff ℝ 1 (fun t : ℝ ↦ Function.update x 0 t) := by
    apply contDiff_pi.mpr; intro i
    by_cases hi : i = 0
    · subst hi; simp only [Function.update_self]; exact contDiff_id
    · simp only [Function.update_of_ne hi]; exact contDiff_const
  have hg_smooth : ContDiff ℝ 1 g := hφ.comp hF_smooth
  -- HasDerivAt for the update map
  -- HasDerivAt for the update map
  have hF_deriv : ∀ t, HasDerivAt (fun t ↦ Function.update x 0 t) (Pi.single 0 (1 : ℝ)) t := by
    intro t
    suffices h : deriv (fun t ↦ Function.update x 0 t) t = Pi.single 0 (1 : ℝ) from
      (hF_smooth.differentiable one_ne_zero).differentiableAt.hasDerivAt.congr_deriv h
    -- Each component of update x 0 is differentiable and has known derivative
    have hF0 : (fun t ↦ Function.update x 0 t (0 : Fin d)) = id :=
      funext (fun s ↦ Function.update_self (0 : Fin d) s x)
    have hFi : ∀ i : Fin d, i ≠ 0 → (fun t ↦ Function.update x 0 t i) = fun _ ↦ x i :=
      fun i hi ↦ funext (fun s ↦ Function.update_of_ne hi s x)
    have hFdiff : ∀ i, DifferentiableAt ℝ (fun t ↦ (Function.update x 0 t) i) t := by
      intro i; by_cases hi : i = 0
      · rw [show (fun t ↦ Function.update x 0 t i) = id from hi ▸ hF0]; exact differentiableAt_id
      · rw [hFi i hi]; exact differentiableAt_const _
    rw [deriv_pi hFdiff]; ext i; simp only [Pi.single_apply]
    split_ifs with h
    · subst h; show deriv (fun t ↦ Function.update x 0 t (0 : Fin d)) t = 1
      rw [hF0, deriv_id']
    · show deriv (fun t ↦ Function.update x 0 t i) t = 0
      rw [hFi i h, deriv_const]
  -- Chain rule: g'(t) = fderiv ℝ φ (update x 0 t) (Pi.single 0 1)
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := fun t ↦
    ((hφ.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt
      t (hF_deriv t)
  -- g(t) = 0 when |t| > R (outside the slab)
  have hg_zero_outside : ∀ t, R < |t| → g t = 0 := by
    intro t ht
    have : Function.update x 0 t ∉ tsupport φ := by
      intro hmem
      have := hsupp hmem
      simp only [Set.mem_ofPred_eq, Function.update_self] at this
      exact not_le.mpr ht this
    have : φ (Function.update x 0 t) = 0 :=
      image_eq_zero_of_notMem_tsupport this
    exact this
  -- g(-R) = 0 by continuity: g = 0 on (-∞, -R) and g is continuous
  have hg_neg_R : g (-R) = 0 := by
    have hcont : Continuous g := hg_smooth.continuous
    have hclosed : IsClosed (g ⁻¹' {0}) := isClosed_singleton.preimage hcont
    suffices h : Set.Iic (-R) ⊆ g ⁻¹' {0} from Set.mem_singleton_iff.mp (h (Set.mem_Iic.mpr le_rfl))
    rw [← closure_Iio]
    exact closure_minimal (fun t (ht : t < -R) ↦ Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr
      (hg_zero_outside t (by
        have : t < 0 := lt_of_lt_of_le ht (neg_nonpos.mpr hR)
        rw [abs_of_neg this]; linarith)))) hclosed
  -- |g'(t)| ≤ M for all t
  have hg'_bound : ∀ t, ‖g' t‖ ≤ M := fun t ↦ by simp only [hg'_def, Real.norm_eq_abs]; exact hM _
  -- Case split on whether x is in the slab
  by_cases hx : |x 0| ≤ R
  · -- FTC: φ(x) = g(x 0) = g(x 0) - g(-R) = ∫_{-R}^{x 0} g'
    have hg_eq : g (x 0) = φ x := by simp [hg_def, Function.update_eq_self]
    have hg'_cont : Continuous g' := by
      simp only [hg'_def]
      exact (ContinuousLinearMap.apply ℝ _ (Pi.single 0 (1 : ℝ))).continuous.comp
        ((hφ.continuous_fderiv one_ne_zero).comp hF_smooth.continuous)
    have hint : IntervalIntegrable g' MeasureTheory.volume (-R) (x 0) :=
      hg'_cont.intervalIntegrable _ _
    have hftc : ∫ t in (-R)..(x 0), g' t = g (x 0) - g (-R) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hg_deriv t) hint
    rw [← hg_eq, ← sub_zero (g (x 0)), ← hg_neg_R, ← hftc]
    calc |∫ t in (-R)..(x 0), g' t|
        ≤ ‖∫ t in (-R)..(x 0), g' t‖ := (Real.norm_eq_abs _).symm ▸ le_refl _
      _ ≤ M * |x 0 - (-R)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ ↦ hg'_bound t)
      _ = M * (x 0 + R) := by rw [sub_neg_eq_add, abs_of_nonneg (by linarith [neg_le_of_abs_le hx])]
      _ ≤ M * (2 * R) := by nlinarith [abs_le.mp hx]
      _ = 2 * R * M := by ring
  · -- x is outside the slab: φ(x) = 0
    push_neg at hx
    have : x ∉ tsupport φ := fun h ↦ not_le.mpr hx (hsupp h)
    rw [image_eq_zero_of_notMem_tsupport this, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hR) hM0

/-- The first weak derivative of an element of `W^{1,∞}(U)` with a `C_c^∞` representative `φ` is
`∂₀φ` a.e. on `U`. -/
theorem derivtoLp_ae_eq_of_repr {f : WkpU d 1 ⊤ U hU} {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) (hrepr : ⇑f =ᵐ[μU d U] φ) :
    ((WkpU.derivtoLp f 1 le_rfl (fun _ ↦ (0 : Fin d)) : Lp ℝ ⊤ (μU d U)) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x ↦ fderiv ℝ φ x (Pi.single 0 1) := by
  set s : Fin 1 → Fin d := fun _ ↦ 0
  -- derivtoLp coerces a.e. to weakDeriv
  have h1 : ((WkpU.derivtoLp f 1 le_rfl s : Lp ℝ ⊤ (μU d U)) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (WkpU.weakDeriv f 1 le_rfl s : (Fin d → ℝ) → ℝ) :=
    (WkpU.weakDeriv_memLp f 1 le_rfl s).coeFn_toLp
  -- The derivative ∂₀φ is also a Cc_infty function
  have hDφ := FderivCcinfty s hφ
  -- Build the Lp_locU class for ∂₀φ
  set Dφ_class : Lp_locU d 1 U := ccClass (U := U) hDφ.2.2.continuous hDφ.1
  -- The classical derivative is a weak derivative of f (IBP for Cc∞)
  have hIs : IsWeakMultiDerivU U s f.val Dφ_class :=
    isWeakMultiDerivU_one_of_Cc hU hφ s hrepr (ccClass_coe hDφ.2.2.continuous hDφ.1)
  -- Uniqueness: the canonical weak derivative agrees a.e. with the classical one
  have h2 : (WkpU.weakDeriv f 1 le_rfl s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (Dφ_class : (Fin d → ℝ) → ℝ) :=
    WeakmultiderivU_unique hU s f.val (WkpU.hasWeakDeriv f 1 le_rfl s) Dφ_class hIs
  -- ccClass coerces a.e. to the original function
  have h3 : (Dφ_class : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (fun x ↦ fderiv ℝ φ x (Pi.single 0 1)) := by
    have := ccClass_coe (U := U) hDφ.2.2.continuous hDφ.1
    refine this.trans (ae_of_all _ fun y ↦ ?_)
    show (iteratedFDeriv ℝ 1 φ y) (unitSeq s) = fderiv ℝ φ y (Pi.single 0 1)
    rw [iteratedFDeriv_one_apply]
    simp [unitSeq, s]
  exact h1.trans (h2.trans h3)

set_option maxHeartbeats 800000 in
/-- **`L^∞` Poincaré for test-function representatives**: `‖f‖_{L^∞} ≤ 2R ‖∂₀f‖_{L^∞}`. -/
theorem norm_toLp_le_of_baseSet {R : ℝ} (hR : 0 ≤ R) (hUR : U ⊆ {x | |x 0| ≤ R})
    {f : WkpU d 1 ⊤ U hU} (hf : f ∈ WkpU0.baseSet d 1 ⊤ U hU) :
    ‖WkpU.toLp f‖ ≤ 2 * R * ‖WkpU.derivtoLp f 1 le_rfl (fun _ ↦ (0 : Fin d))‖ := by
  -- Extract the Cc_infty representative
  obtain ⟨φ, hφ, hrepr⟩ := hf
  set s : Fin 1 → Fin d := fun _ ↦ 0
  -- Abbreviations
  set Df := WkpU.derivtoLp f 1 le_rfl s
  set M := ‖Df‖
  -- The Lp norm of f equals the Lp norm of φ (they agree a.e.)
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.2.2.of_le (by exact_mod_cast le_top)
  -- Pointwise bound: |∂₀φ(y)| ≤ M for all y
  -- First: ∂₀φ =ᵐ derivtoLp f, and ‖derivtoLp f(y)‖ ≤ M a.e.
  have hDf_ae := derivtoLp_ae_eq_of_repr hφ hrepr
  -- |∂₀φ| ≤ M everywhere (continuous function bounded a.e. on U is bounded everywhere on tsupport)
  have hfderiv_cont : Continuous (fun y ↦ fderiv ℝ φ y (Pi.single 0 1)) :=
    (hφ_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hfderiv_bound : ∀ y, |fderiv ℝ φ y (Pi.single 0 1)| ≤ M := by
    -- Step 1: ‖Df(y)‖ ≤ M a.e., where M = ‖Df‖_{L^∞}
    have hne_top : eLpNorm (↑↑Df) ⊤ (μU d U) ≠ ⊤ := (Lp.memLp Df).eLpNorm_lt_top.ne
    have hae_norm : ∀ᵐ y ∂(μU d U), ‖(Df : (Fin d → ℝ) → ℝ) y‖ ≤ M := by
      filter_upwards [enorm_ae_le_eLpNormEssSup (↑↑Df) (μU d U)] with y hy
      have h1 : ‖(↑↑Df : (Fin d → ℝ) → ℝ) y‖₊ ≤ (eLpNorm (↑↑Df) ⊤ (μU d U)).toNNReal := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne_top]
        rwa [eLpNorm_exponent_top (by fun_prop)]
      exact_mod_cast h1
    -- Step 2: |fderiv ℝ φ y (Pi.single 0 1)| ≤ M a.e. on U
    have hae_fderiv : ∀ᵐ y ∂(μU d U),
        |fderiv ℝ φ y (Pi.single 0 1)| ≤ M := by
      filter_upwards [hDf_ae, hae_norm] with y h1 h2
      rw [← h1, ← Real.norm_eq_abs]; exact h2
    -- Step 3: Continuous function bounded a.e. on U is bounded everywhere on U
    -- (and outside tsupport φ it's 0)
    intro y
    by_cases hy : y ∈ U
    · -- For y ∈ U: by contradiction — open violation set has positive μU-measure
      by_contra h_neg; push_neg at h_neg
      set S := {z | M < |fderiv ℝ φ z (Pi.single 0 1)|}
      have hS_open : IsOpen S := isOpen_lt continuous_const hfderiv_cont.abs
      have hpos : 0 < (μU d U) (S ∩ U) := by
        rw [show μU d U = volume.restrict U from rfl,
            Measure.restrict_apply (hS_open.measurableSet.inter hU.measurableSet),
            Set.inter_assoc, Set.inter_self]
        exact (hS_open.inter hU).measure_pos volume ⟨y, h_neg, hy⟩
      have hμS : (μU d U) S = 0 := by
        refine le_antisymm ?_ bot_le
        calc (μU d U) S
            ≤ (μU d U) {z | ¬|fderiv ℝ φ z (Pi.single 0 1)| ≤ M} :=
              measure_mono fun z hz ↦ not_le.mpr hz
          _ = 0 := ae_iff.mp hae_fderiv
      exact absurd (measure_mono_null Set.inter_subset_left hμS) (ne_of_gt hpos)
    · -- For y ∉ U: ∂₀φ(y) = 0 since tsupport(∂₀φ) ⊆ U
      have hDφ := FderivCcinfty s hφ
      have hynot : y ∉ tsupport (fun x ↦ (iteratedFDeriv ℝ 1 φ x) (unitSeq s)) :=
        fun h ↦ hy (hDφ.2.1 h)
      have h0 := image_eq_zero_of_notMem_tsupport hynot
      rw [show fderiv ℝ φ y (Pi.single 0 1) = (iteratedFDeriv ℝ 1 φ y) (unitSeq s) from by
        rw [iteratedFDeriv_one_apply]; simp [unitSeq, s]]
      rw [h0, abs_zero]; exact norm_nonneg _
  -- Now use the FTC bound
  have hφ_bound := abs_le_of_tsupport_subset_slab hφ_c1 hφ.1 hR
    (hφ.2.1.trans hUR) hfderiv_bound
  -- ‖toLp f‖ = (eLpNorm f ⊤ μU).toReal
  rw [Lp.norm_def]
  simp only [WkpU.toLp]
  rw [eLpNorm_congr_ae (WkpU.memLp f).coeFn_toLp]
  -- eLpNorm f ⊤ = eLpNorm φ ⊤ (they agree a.e.)
  rw [eLpNorm_congr_ae hrepr, eLpNorm_exponent_top hφ.2.2.continuous.aestronglyMeasurable]
  -- eLpNormEssSup φ ≤ 2RM
  have hbound : eLpNormEssSup φ (μU d U) ≤ ENNReal.ofReal (2 * R * M) :=
    eLpNormEssSup_le_of_ae_bound (ae_of_all _ (fun y ↦ hφ_bound y))
  calc (eLpNormEssSup φ (μU d U)).toReal
      ≤ (ENNReal.ofReal (2 * R * M)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    _ = 2 * R * M := ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) hR) (norm_nonneg _))

set_option maxHeartbeats 400000 in
/-- **`L^∞` Poincaré on `W₀^{1,∞}(U)`**: `‖u‖_{L^∞} ≤ 2R ‖∂₀u‖_{L^∞}` for `U ⊆ {|x₀| ≤ R}`. -/
theorem norm_toLp_le_of_mem_WkpU0 {R : ℝ} (hR : 0 ≤ R) (hUR : U ⊆ {x | |x 0| ≤ R})
    {u : WkpU d 1 ⊤ U hU} (hu : u ∈ WkpU0 d 1 ⊤ U hU) :
    ‖WkpU.toLp u‖ ≤ 2 * R * ‖WkpU.derivtoLp u 1 le_rfl (fun _ ↦ (0 : Fin d))‖ := by
  set s : Fin 1 → Fin d := fun _ ↦ 0
  -- Both toLp and derivtoLp are 1-Lipschitz (hence continuous)
  have h_cont_toLp : Continuous (fun v : WkpU d 1 ⊤ U hU ↦ WkpU.toLp v) := by
    rw [Metric.continuous_iff]; intro v ε hε
    exact ⟨ε, hε, fun w hw ↦ by
      calc dist (WkpU.toLp w) (WkpU.toLp v)
          = ‖WkpU.toLp w - WkpU.toLp v‖ := dist_eq_norm _ _
        _ = ‖WkpU.toLp (w - v)‖ := by rw [← WkpU.toLp_sub]
        _ ≤ ‖w - v‖ := WkpU.norm_toLp_le _
        _ = dist w v := (dist_eq_norm _ _).symm
        _ < ε := hw⟩
  have h_cont_deriv : Continuous (fun v : WkpU d 1 ⊤ U hU ↦ WkpU.derivtoLp v 1 le_rfl s) := by
    have huc : UniformContinuous (fun f : WkpU d 1 ⊤ U hU ↦
        WkpU.derivtoLp f 1 le_rfl s) :=
      LipschitzWith.uniformContinuous (K := 1) fun f g ↦ by
        rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
            dist_eq_norm, dist_eq_norm, ← WkpU.derivToLp_sub f g 1 le_rfl s]
        exact ENNReal.ofReal_le_ofReal (WkpU.norm_derivtoLp_le (f - g) 1 le_rfl s)
    exact huc.continuous
  -- The bound set is closed (continuous functions, preimage of closed half-line)
  -- and contains baseSet, so contains its closure
  exact closure_minimal (fun v hv ↦ norm_toLp_le_of_baseSet hR hUR hv)
    (isClosed_le h_cont_toLp.norm (continuous_const.mul h_cont_deriv.norm)) hu

/-- Bounded sets lie in a slab `{|x₀| ≤ R}`. -/
theorem exists_slab_of_isBounded (hb : Bornology.IsBounded U) :
    ∃ R : ℝ, 0 ≤ R ∧ U ⊆ {x | |x 0| ≤ R} := by
  obtain ⟨r, hr, hUr⟩ := hb.subset_ball_lt 0 0
  exact ⟨r, hr.le, fun x hx ↦ (Real.norm_eq_abs (x 0) ▸ norm_le_pi_norm x 0).trans
    (mem_ball_zero_iff.mp (hUr hx)).le⟩

/-- **`‖u‖_{L^∞(U)} ≤ C ‖Du‖_{L^∞(U)}`** on `W₀^{1,∞}(U)`, `U` bounded, with
`‖Du‖_{L^∞} := Σᵢ ‖∂ᵢu‖_{L^∞}` and `C = C(n, U)`. -/
theorem exists_const_norm_toLp_le (hb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WkpU d 1 ⊤ U hU, u ∈ WkpU0 d 1 ⊤ U hU →
      ‖WkpU.toLp u‖ ≤ C * ∑ i : Fin d, ‖WkpU.derivtoLp u 1 le_rfl (fun _ ↦ i)‖ := by
  obtain ⟨R, hR, hUR⟩ := exists_slab_of_isBounded hb
  refine ⟨2 * R + 1, by linarith, fun u hu ↦ ?_⟩
  have h1 := norm_toLp_le_of_mem_WkpU0 hR hUR hu
  set F : Fin d → ℝ := fun i ↦ ‖WkpU.derivtoLp u 1 le_rfl (fun _ ↦ i)‖
  have h2 : F (0 : Fin d) ≤ ∑ i : Fin d, F i := by
    apply Finset.single_le_sum _ (Finset.mem_univ (0 : Fin d))
    intro i _; show 0 ≤ F i; exact norm_nonneg _
  have hsum_nn : 0 ≤ ∑ i : Fin d, F i := by
    apply Finset.sum_nonneg; intro i _; show 0 ≤ F i; exact norm_nonneg _
  show ‖WkpU.toLp u‖ ≤ (2 * R + 1) * ∑ i, F i
  calc ‖WkpU.toLp u‖
      ≤ 2 * R * F (0 : Fin d) := h1
    _ ≤ 2 * R * ∑ i, F i :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) hR)
    _ ≤ (2 * R + 1) * ∑ i, F i :=
        mul_le_mul_of_nonneg_right (by linarith) hsum_nn

end Sobolev
