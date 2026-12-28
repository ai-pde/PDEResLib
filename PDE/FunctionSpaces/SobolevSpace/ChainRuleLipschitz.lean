import PDE.FunctionSpaces.SobolevSpace.MollificationConvergence
import PDE.Background.FunctionalAnalysis.TestFunctionPairingND

/-!
# The Sobolev chain rule for `C¹` functions with bounded derivative

For `F : ℝ → ℝ` of class `C¹` with `|F'| ≤ M` and `u ∈ W^{1,p}(U)` (`U ⊆ ℝᵈ` open,
`1 ≤ p ≤ ∞`), the composition `F ∘ u` has the weak partial
derivatives `∂ᵢ(F ∘ u) = F'(u) ∂ᵢu` (Evans §5.10, Problem 17):

* `integral_comp_mul_fderiv_eq` — the defining identity
  `∫_U F(u) ∂ᵢψ = −∫_U F'(u) ∂ᵢu ψ` for every test function `ψ ∈ C_c^∞(U)`, proved by
  mollification (`mollify η_n U u` is smooth, its derivative is the mollified weak derivative on
  the support of `ψ`, the classical chain rule and integration by parts apply, and the local
  `L¹` / a.e. convergence of mollifications lets one pass to the limit — no restriction on `p`);
* `isWeakMultiDerivU_compClass` — the identity as a weak-derivative statement between
  `L¹_loc(U)` classes (`compClass`, `chainDerivClass`);
* `compClass_mem_WkpU`, `weakDeriv_compClass_ae` — `F ∘ u ∈ W^{1,p}(U)` whenever `F ∘ u ∈ Lᵖ(U)`
  (automatic if `F 0 = 0`, or if `U` is bounded), with `D(F ∘ u) = F'(u) Du` a.e.;
* `exists_comp_mem_WkpU_of_isBounded` — the packaged statement on a bounded domain: some
  `v ∈ W^{1,p}(U)` has `v = F(u)` a.e. and `∂ᵢv = F'(u) ∂ᵢu` a.e. for all `i`;
* `eLpNorm_comp_le_of_lipschitz`, `eLpNorm_le_of_ae_eq_mul_of_abs_le` — the explicit bounds
  `‖F(u)‖_p ≤ |F 0| |U|^{1/p} + M ‖u‖_p` and `‖F'(u) ∂ᵢu‖_p ≤ M ‖∂ᵢu‖_p`.
-/

open MeasureTheory ENNReal Filter Topology Metric
open scoped Convolution

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-! ## Elementary helpers -/

/-- A `C¹` function with `|F'| ≤ M` is `M`-Lipschitz. -/
theorem abs_sub_le_of_deriv_bound {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {M : ℝ}
    (hM : ∀ s, |deriv F s| ≤ M) (a b : ℝ) : |F a - F b| ≤ M * |a - b| := by
  have hd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hbound : ∀ y, ‖deriv F y‖ ≤ M := fun y ↦ by rw [Real.norm_eq_abs]; exact hM y
  have := Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ hd y) (fun y _ ↦ hbound y)
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using this

/-- A function in `Lᵖ(U)` (`1 ≤ p`) is locally integrable on `U`. -/
theorem locallyIntegrableOn_of_memLp (hU : IsOpen U) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f p (μU d U)) : LocallyIntegrableOn f U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (hf.mono_measure (Measure.restrict_mono hKU le_rfl)).integrable hp

/-- The product of a locally integrable function on `U` with a continuous function compactly
supported in `U` is integrable on `U`. -/
theorem integrable_mul_of_locallyIntegrableOn {f c : (Fin d → ℝ) → ℝ}
    (hf : LocallyIntegrableOn f U volume) (hc : Continuous c) (hcc : HasCompactSupport c)
    (hcU : tsupport c ⊆ U) : Integrable (fun x ↦ f x * c x) (μU d U) := by
  have h1 : IntegrableOn (fun x ↦ f x * c x) (tsupport c) volume :=
    (hf.integrableOn_compact_subset hcU hcc.isCompact).mul_continuousOn hc.continuousOn
      hcc.isCompact
  have hsupp : Function.support (fun x ↦ f x * c x) ⊆ tsupport c := by
    intro x hx
    have : c x ≠ 0 := fun h ↦ hx (by simp [h])
    exact subset_tsupport c this
  have h2 : Integrable (fun x ↦ f x * c x) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupp).mp h1
  exact h2.mono_measure (by unfold μU; exact Measure.restrict_le_self)

/-- `F ∘ u` is locally integrable on `U` when `F` is Lipschitz and `u` is locally integrable. -/
theorem locallyIntegrableOn_comp_of_lipschitz (hU : IsOpen U) {F : ℝ → ℝ} (hF : Continuous F)
    {M : ℝ} (hLip : ∀ a b, |F a - F b| ≤ M * |a - b|) {u : (Fin d → ℝ) → ℝ}
    (hu : LocallyIntegrableOn u U volume) :
    LocallyIntegrableOn (fun x ↦ F (u x)) U volume := by
  have hum : AEStronglyMeasurable u (volume.restrict U) := hu.aestronglyMeasurable
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have huK : IntegrableOn u K volume := hu.integrableOn_compact_subset hKU hK
  refine Integrable.mono' ((integrable_const |F 0|).add (huK.norm.const_mul M)) ?_ ?_
  · exact hF.comp_aestronglyMeasurable (hum.mono_measure (Measure.restrict_mono hKU le_rfl))
  · refine ae_of_all _ (fun x ↦ ?_)
    simp only [Real.norm_eq_abs]
    calc |F (u x)| = |F 0 + (F (u x) - F 0)| := by ring_nf
      _ ≤ |F 0| + |F (u x) - F 0| := abs_add_le _ _
      _ ≤ |F 0| + M * |u x - 0| := add_le_add le_rfl (hLip _ _)
      _ = |F 0| + M * |u x| := by rw [sub_zero]

/-- The product of a bounded a.e.-measurable function with a locally integrable function is
locally integrable. -/
theorem locallyIntegrableOn_mul_of_bounded (hU : IsOpen U) {c g : (Fin d → ℝ) → ℝ}
    (hc : AEStronglyMeasurable c (μU d U)) {M : ℝ} (hcM : ∀ x, |c x| ≤ M)
    (hg : LocallyIntegrableOn g U volume) :
    LocallyIntegrableOn (fun x ↦ c x * g x) U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  have hgK : IntegrableOn g K volume := hg.integrableOn_compact_subset hKU hK
  refine Integrable.mono' (hgK.norm.const_mul M) ?_ ?_
  · exact (hc.mono_measure (Measure.restrict_mono hKU le_rfl)).mul
      (hgK.aestronglyMeasurable)
  · exact ae_of_all _ fun x ↦ by
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hcM x) (abs_nonneg _)

/-- Pairing against a test function: if `fₙ → 0` in `Lᵖ(U)` then `∫_U fₙ ψ → 0`. -/
theorem tendsto_integral_mul_test_of_eLpNorm_tendsto_zero {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℕ → (Fin d → ℝ) → ℝ} (hf : ∀ n, MemLp (f n) p (μU d U))
    (hconv : Tendsto (fun n ↦ eLpNorm (f n) p (μU d U)) atTop (𝓝 0))
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d U) :
    Tendsto (fun n ↦ ∫ x, f n x * ψ x ∂(μU d U)) atTop (𝓝 0) := by
  have h := integral_tendsto_of_Lploc_tendsto (d := d) (U := U) hp hf
    (g := fun _ ↦ (0 : ℝ)) MemLp.zero hψ (by simpa using hconv)
  simpa using h

/-- The mollification of an `Lᵖ(U)` class is in `Lᵖ(U)` (`1 ≤ p < ∞`). -/
theorem memLp_mollify (hU : IsOpen U) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    (φ : ContDiffBump (0 : Fin d → ℝ)) {f : (Fin d → ℝ) →ₘ[μU d U] ℝ}
    (hf : MemLp f p (μU d U)) : MemLp (mollify φ U f) p (μU d U) := by
  haveI : Fact (1 ≤ p) := ⟨hp1⟩
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have h1 : MemLp (mollify φ U f) p volume :=
    ((memLp_iff_eLpNorm_of_ne_zero hp0).2 (lt_of_le_of_lt (eLpNorm_mollify_le φ hU hp0 hpt hp1 f) hf.eLpNorm_lt_top))
  exact h1.mono_measure (by unfold μU; exact Measure.restrict_le_self)

/-- A function with `|F a - F b| ≤ M |a - b|` is continuous. -/
theorem continuous_of_abs_sub_le {F : ℝ → ℝ} {M : ℝ}
    (hLip : ∀ a b, |F a - F b| ≤ M * |a - b|) : Continuous F := by
  refine (LipschitzWith.of_dist_le_mul (K := M.toNNReal) fun a b ↦ ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]
  exact (hLip a b).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal M) (abs_nonneg _))

/-- `Lᵖ`-control of a Lipschitz composition: `‖F ∘ a − F ∘ b‖_p ≤ M ‖a − b‖_p`. -/
theorem eLpNorm_comp_sub_le {μ : Measure (Fin d → ℝ)} {p : ℝ≥0∞} {F : ℝ → ℝ} {M : ℝ}
    (hLip : ∀ a b, |F a - F b| ≤ M * |a - b|) {a b : (Fin d → ℝ) → ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) :
    eLpNorm (fun x ↦ F (a x) - F (b x)) p μ ≤ ‖M‖ₑ * eLpNorm (fun x ↦ a x - b x) p μ := by
  have hF := continuous_of_abs_sub_le hLip
  rw [← eLpNorm_const_smul]
  refine eLpNorm_mono_ae ((hF.comp_aestronglyMeasurable ha).sub (hF.comp_aestronglyMeasurable hb))
    (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
  have hM0 : 0 ≤ M := by
    have h := hLip 1 0
    rw [sub_zero, abs_one, mul_one] at h
    exact le_trans (abs_nonneg _) h
  rw [abs_of_nonneg hM0]
  exact hLip _ _

/-- `Lᵖ`-control of a bounded multiplier: `‖c • v‖_p ≤ M ‖v‖_p` when `|c| ≤ M`. -/
theorem eLpNorm_mul_le_of_abs_le {μ : Measure (Fin d → ℝ)} {p : ℝ≥0∞} {c v : (Fin d → ℝ) → ℝ}
    {M : ℝ} (hcm : AEStronglyMeasurable c μ) (hM0 : 0 ≤ M) (hc : ∀ x, |c x| ≤ M) :
    eLpNorm (fun x ↦ c x * v x) p μ ≤ ‖M‖ₑ * eLpNorm v p μ := by
  by_cases hv : AEStronglyMeasurable v μ
  swap
  · rcases hM0.eq_or_lt with rfl | hM
    · have hc0 : (fun x ↦ c x * v x) = 0 := by
        funext x
        simp [abs_nonpos_iff.mp (hc x)]
      simp [hc0]
    · rw [eLpNorm_of_not_aestronglyMeasurable hv, ENNReal.mul_top (by simp [hM.ne'])]
      exact le_top
  rw [← eLpNorm_const_smul]
  refine eLpNorm_mono_ae (hcm.mul hv) (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0]
  exact mul_le_mul_of_nonneg_right (hc x) (abs_nonneg _)

/-- If `eLpNorm vₙ → 0` and `‖wₙ‖ ≤ ‖M‖ₑ ‖vₙ‖` then `eLpNorm wₙ → 0`. -/
theorem tendsto_eLpNorm_zero_of_le {v w : ℕ → ℝ≥0∞} {M : ℝ}
    (hv : Tendsto v atTop (𝓝 0)) (hle : ∀ n, w n ≤ ‖M‖ₑ * v n) : Tendsto w atTop (𝓝 0) := by
  have h : Tendsto (fun n ↦ ‖M‖ₑ * v n) atTop (𝓝 (‖M‖ₑ * 0)) :=
    ENNReal.Tendsto.const_mul hv (Or.inr enorm_ne_top)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le) hle

/-- The partial derivative `∂ᵢψ` of a test function is a test function. -/
theorem fderiv_single_mem_Cc_inftyU {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d U) (i : Fin d) :
    (fun x ↦ fderiv ℝ ψ x (Pi.single i 1)) ∈ Cc_inftyU d U := by
  have := FderivCcinfty (fun _ : Fin 1 ↦ i) hψ
  rwa [show (fun x ↦ (iteratedFDeriv ℝ 1 ψ x) (unitSeq (fun _ : Fin 1 ↦ i))) =
      (fun x ↦ fderiv ℝ ψ x (Pi.single i 1)) from by
    ext x; simp [iteratedFDeriv_one_apply, unitSeq]] at this

/-! ## The chain rule identity -/

/-- **Pairing with a test function from local `L¹` convergence**: if `∫_K |hₙ| → 0` on a compact
`K ⊆ U` containing the support of the continuous `c`, then `∫_U hₙ c → 0`. -/
theorem tendsto_integral_mul_of_tendsto_setIntegral_abs (hU : IsOpen U)
    {h : ℕ → (Fin d → ℝ) → ℝ} {c : (Fin d → ℝ) → ℝ} {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) (hc : Continuous c) (hcK : tsupport c ⊆ K)
    (hint : ∀ n, IntegrableOn (h n) K volume)
    (hconv : Tendsto (fun n ↦ ∫ x in K, |h n x|) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, h n x * c x ∂(μU d U)) atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  set C := max C₀ 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  have hCb : ∀ x ∈ K, |c x| ≤ C := fun x hx ↦ le_trans (hC₀ x hx) (le_max_left _ _)
  have hloc : ∀ n, ∫ x, h n x * c x ∂(μU d U) = ∫ x in K, h n x * c x := by
    intro n
    unfold μU
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hKU fun x hx ↦ ?_
    rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx.2 (hcK hm)), mul_zero]
  have hbound : ∀ n, |∫ x in K, h n x * c x| ≤ C * ∫ x in K, |h n x| := by
    intro n
    have hint' : IntegrableOn (fun x ↦ h n x * c x) K volume :=
      (hint n).mul_continuousOn hc.continuousOn hK
    calc |∫ x in K, h n x * c x|
        ≤ ∫ x in K, |h n x * c x| := by
          have := norm_integral_le_integral_norm (μ := volume.restrict K) (fun x ↦ h n x * c x)
          simpa [Real.norm_eq_abs] using this
      _ ≤ ∫ x in K, C * |h n x| := by
          refine setIntegral_mono_on hint'.norm ((hint n).norm.const_mul C)
            hK.isClosed.measurableSet fun x hx ↦ ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hCb x hx) (abs_nonneg _)
      _ = C * ∫ x in K, |h n x| := integral_const_mul _ _
  simp_rw [hloc]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun n ↦ C * ∫ x in K, |h n x|) (fun n ↦ norm_nonneg _)
    (fun n ↦ ?_) ?_
  · rw [Real.norm_eq_abs]; exact hbound n
  · have := hconv.const_mul C
    rwa [mul_zero] at this

set_option maxHeartbeats 1600000 in
/-- **Sobolev chain rule (defining identity)**: for `u ∈ W^{1,p}(U)` (`1 ≤ p ≤ ∞`), `F ∈ C¹(ℝ)`
with `|F'| ≤ M`, and every test function `ψ ∈ C_c^∞(U)`,
`∫_U F(u) ∂ᵢψ = −∫_U F'(u) ∂ᵢu ψ`. -/
theorem integral_comp_mul_fderiv_eq {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {M : ℝ}
    (hM : ∀ s, |deriv F s| ≤ M) (i : Fin d) {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d U) :
    ∫ x, F ((u : (Fin d → ℝ) → ℝ) x) * fderiv ℝ ψ x (Pi.single i 1) ∂(μU d U)
      = -∫ x, deriv F ((u : (Fin d → ℝ) → ℝ) x) *
          (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x * ψ x ∂(μU d U) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  obtain ⟨hψc, hψU, hψs⟩ := id hψ
  have hψ1 : ContDiff ℝ 1 ψ := hψs.of_le (by exact_mod_cast le_top)
  have hψcont : Continuous ψ := hψs.continuous
  -- notation
  set uf : (Fin d → ℝ) → ℝ := (u : (Fin d → ℝ) → ℝ) with huf
  set g : (Fin d → ℝ) →ₘ[μU d U] ℝ := WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) with hg
  set Dψ : (Fin d → ℝ) → ℝ := fun x ↦ fderiv ℝ ψ x (Pi.single i 1) with hDψ
  have hDψ_mem : Dψ ∈ Cc_inftyU d U := fderiv_single_mem_Cc_inftyU hψ i
  have hDψcont : Continuous Dψ := hDψ_mem.2.2.continuous
  have hDψK : tsupport Dψ ⊆ tsupport ψ :=
    PDE.Background.FunctionalAnalysis.TestFunctionPairingND.tsupport_dirDeriv_subset ψ _
  have hu_mem : MemLp uf p (μU d U) := WkpU.memLp u
  have hg_mem : MemLp (g : (Fin d → ℝ) → ℝ) p (μU d U) := WkpU.weakDeriv_memLp u 1 le_rfl _
  have hu_loc : LocallyIntegrableOn uf U volume := locallyIntegrableOn_of_memLp hU hp1 hu_mem
  have hg_loc : LocallyIntegrableOn (g : (Fin d → ℝ) → ℝ) U volume :=
    locallyIntegrableOn_of_memLp hU hp1 hg_mem
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hF' : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hFc : Continuous F := hF.continuous
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hLip : ∀ a b, |F a - F b| ≤ M * |a - b| := abs_sub_le_of_deriv_bound hF hM
  -- the mollified sequence
  set un : ℕ → (Fin d → ℝ) → ℝ := fun n ↦ mollify (Mollifier.stdBumpSeq n) U u.val.val with hun
  set gn : ℕ → (Fin d → ℝ) → ℝ := fun n ↦ mollify (Mollifier.stdBumpSeq n) U g with hgn
  have hun_smooth : ∀ n, ContDiff ℝ 1 (un n) := fun n ↦ mollify_contDiff _ hU hu_mem
  have hun_cont : ∀ n, Continuous (un n) := fun n ↦ (hun_smooth n).continuous
  have hgn_cont : ∀ n, Continuous (gn n) := fun n ↦
    (mollify_contDiff _ hU hg_mem (n := 0)).continuous
  have hun_loc : ∀ n, LocallyIntegrableOn (un n) U volume := fun n ↦
    (hun_cont n).locallyIntegrable.locallyIntegrableOn U
  have hgn_loc : ∀ n, LocallyIntegrableOn (gn n) U volume := fun n ↦
    (hgn_cont n).locallyIntegrable.locallyIntegrableOn U
  have hu_ae : ∀ᵐ x ∂(μU d U), Tendsto (fun n ↦ un n x) atTop (𝓝 (uf x)) :=
    ae_tendsto_mollify_class hU hu_loc
  -- localization near the support of `ψ`
  set K := tsupport ψ with hK
  have hKc : IsCompact K := hψc.isCompact
  obtain ⟨δ, hδ, hKδ⟩ := hKc.exists_cthickening_subset_open hU hψU
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, (Mollifier.stdBumpSeq (d := d) n).rOut ≤ δ := by
    have h := Mollifier.tendsto_stdBumpSeq_rOut (d := d)
    have h2 := h.eventually (gt_mem_nhds hδ)
    obtain ⟨N, hN⟩ := eventually_atTop.1 h2
    exact ⟨N, fun n hn ↦ (hN n hn).le⟩
  have hball : ∀ n ≥ N, ∀ x ∈ K,
      closedBall x (Mollifier.stdBumpSeq (d := d) n).rOut ⊆ U := fun n hn x hx ↦
    (closedBall_subset_closedBall (hN n hn)).trans
      ((closedBall_subset_cthickening hx δ).trans hKδ)
  -- local `L¹` convergence of the mollifications
  have hu_conv : Tendsto (fun n ↦ ∫ x in K, |un n x - uf x|) atTop (𝓝 0) :=
    tendsto_setIntegral_abs_mollify_sub hU hu_loc hKc hψU
  have hg_conv : Tendsto (fun n ↦ ∫ x in K, |gn n x - g x|) atTop (𝓝 0) :=
    tendsto_setIntegral_abs_mollify_sub hU hg_loc hKc hψU
  -- vanishing off the support of `ψ`
  have hψ0 : ∀ x, x ∉ tsupport ψ → ψ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hDψ0 : ∀ x, x ∉ tsupport ψ → Dψ x = 0 := by
    intro x hx
    simp [hDψ, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]
  -- the identity for the smooth approximants
  have hid : ∀ n ≥ N, ∫ x, F (un n x) * Dψ x ∂(μU d U)
      = -∫ x, deriv F (un n x) * gn n x * ψ x ∂(μU d U) := by
    intro n hn
    have hchain : ∀ x, fderiv ℝ (fun y ↦ F (un n y)) x (Pi.single i 1)
        = deriv F (un n x) * fderiv ℝ (un n) x (Pi.single i 1) := by
      intro x
      have h1 : HasFDerivAt (un n) (fderiv ℝ (un n) x) x :=
        ((hun_smooth n).differentiable one_ne_zero x).hasFDerivAt
      have h2 : HasDerivAt F (deriv F (un n x)) (un n x) := (hFd (un n x)).hasDerivAt
      have h3 : HasFDerivAt (fun y ↦ F (un n y)) (deriv F (un n x) • fderiv ℝ (un n) x) x :=
        h2.comp_hasFDerivAt x h1
      rw [h3.fderiv]
      simp [smul_eq_mul]
    have hcomp : ContDiffOn ℝ 1 (fun y ↦ F (un n y)) U := (hF.comp (hun_smooth n)).contDiffOn
    have hibp := PDE.Background.FunctionalAnalysis.TestFunctionPairingND.integral_mul_dirDeriv_eq_neg
      (μ := volume) hU hcomp hψ1 hψc hψU (Pi.single i 1)
    -- pass from `volume` to `μU d U`
    have hl : ∫ x, F (un n x) * Dψ x ∂(μU d U) = ∫ x, F (un n x) * Dψ x := by
      unfold μU
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hDψ0 x (fun h ↦ hx (hψU h)), mul_zero]
    have hr : ∫ x, deriv F (un n x) * gn n x * ψ x ∂(μU d U)
        = ∫ x, fderiv ℝ (fun y ↦ F (un n y)) x (Pi.single i 1) * ψ x := by
      unfold μU
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hψ0 x (fun h ↦ hx (hψU h)), mul_zero]]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      show deriv F (un n x) * gn n x * ψ x
        = fderiv ℝ (fun y ↦ F (un n y)) x (Pi.single i 1) * ψ x
      by_cases hx : x ∈ tsupport ψ
      · rw [hchain, fderiv_mollify_eq_mollify_weakDeriv _ u i x (hball n hn x hx)]
      · rw [hψ0 x hx, mul_zero, mul_zero]
    rw [hl, hr]
    exact hibp
  -- integrability facts
  have hFu_loc : LocallyIntegrableOn (fun x ↦ F (uf x)) U volume :=
    locallyIntegrableOn_comp_of_lipschitz hU hFc hLip hu_loc
  have hFun_loc : ∀ n, LocallyIntegrableOn (fun x ↦ F (un n x)) U volume := fun n ↦
    (hFc.comp (hun_cont n)).locallyIntegrable.locallyIntegrableOn U
  have hFun_int : ∀ n, Integrable (fun x ↦ F (un n x) * Dψ x) (μU d U) := fun n ↦
    integrable_mul_of_locallyIntegrableOn (hFun_loc n) hDψcont hDψ_mem.1 hDψ_mem.2.1
  have hFu_int : Integrable (fun x ↦ F (uf x) * Dψ x) (μU d U) :=
    integrable_mul_of_locallyIntegrableOn hFu_loc hDψcont hDψ_mem.1 hDψ_mem.2.1
  -- LHS convergence
  have hLHS : Tendsto (fun n ↦ ∫ x, F (un n x) * Dψ x ∂(μU d U)) atTop
      (𝓝 (∫ x, F (uf x) * Dψ x ∂(μU d U))) := by
    have hdiff_int : ∀ n, IntegrableOn (fun x ↦ F (un n x) - F (uf x)) K volume := fun n ↦
      ((hFun_loc n).sub hFu_loc).integrableOn_compact_subset hψU hKc
    have hdiff_conv : Tendsto (fun n ↦ ∫ x in K, |F (un n x) - F (uf x)|) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n ↦ M * ∫ x in K, |un n x - uf x|)
        (fun n ↦ setIntegral_nonneg hKc.isClosed.measurableSet fun x _ ↦ abs_nonneg _)
        (fun n ↦ ?_) ?_
      · calc ∫ x in K, |F (un n x) - F (uf x)|
            ≤ ∫ x in K, M * |un n x - uf x| := by
              refine setIntegral_mono_on (hdiff_int n).norm
                ((((hun_loc n).sub hu_loc).integrableOn_compact_subset hψU hKc).norm.const_mul M)
                hKc.isClosed.measurableSet fun x _ ↦ hLip _ _
          _ = M * ∫ x in K, |un n x - uf x| := integral_const_mul _ _
      · have := hu_conv.const_mul M
        rwa [mul_zero] at this
    have h := tendsto_integral_mul_of_tendsto_setIntegral_abs hU hKc hψU hDψcont hDψK
      hdiff_int hdiff_conv
    have heq : ∀ n, ∫ x, (F (un n x) - F (uf x)) * Dψ x ∂(μU d U)
        = (∫ x, F (un n x) * Dψ x ∂(μU d U)) - ∫ x, F (uf x) * Dψ x ∂(μU d U) := by
      intro n
      rw [← integral_sub (hFun_int n) hFu_int]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      ring
    simp_rw [heq] at h
    have h2 := h.add (tendsto_const_nhds (x := ∫ x, F (uf x) * Dψ x ∂(μU d U)))
    rw [zero_add] at h2
    refine h2.congr fun n ↦ ?_
    ring
  -- RHS convergence
  have hRHS : Tendsto (fun n ↦ ∫ x, deriv F (un n x) * gn n x * ψ x ∂(μU d U)) atTop
      (𝓝 (∫ x, deriv F (uf x) * g x * ψ x ∂(μU d U))) := by
    -- the three pieces
    set T1 : ℕ → (Fin d → ℝ) → ℝ := fun n x ↦ deriv F (un n x) * (gn n x - g x) with hT1
    set T2 : ℕ → (Fin d → ℝ) → ℝ := fun n x ↦ (deriv F (un n x) - deriv F (uf x)) * g x with hT2
    set T3 : (Fin d → ℝ) → ℝ := fun x ↦ deriv F (uf x) * g x with hT3
    have hFun_meas : ∀ n, AEStronglyMeasurable (fun x ↦ deriv F (un n x)) (μU d U) := fun n ↦
      hF'.comp_aestronglyMeasurable (hun_cont n).aestronglyMeasurable
    have hFu_meas : AEStronglyMeasurable (fun x ↦ deriv F (uf x)) (μU d U) :=
      hF'.comp_aestronglyMeasurable hu_mem.aestronglyMeasurable
    have hT1_loc : ∀ n, LocallyIntegrableOn (T1 n) U volume := fun n ↦
      locallyIntegrableOn_mul_of_bounded hU (hFun_meas n) (fun x ↦ hM _)
        ((hgn_loc n).sub hg_loc)
    have hT2_loc : ∀ n, LocallyIntegrableOn (T2 n) U volume := fun n ↦
      locallyIntegrableOn_mul_of_bounded hU ((hFun_meas n).sub hFu_meas) (M := 2 * M)
        (fun x ↦ by
          calc |deriv F (un n x) - deriv F (uf x)| ≤ |deriv F (un n x)| + |deriv F (uf x)| :=
                abs_sub _ _
            _ ≤ M + M := add_le_add (hM _) (hM _)
            _ = 2 * M := by ring) hg_loc
    have hT3_loc : LocallyIntegrableOn T3 U volume :=
      locallyIntegrableOn_mul_of_bounded hU hFu_meas (fun x ↦ hM _) hg_loc
    have hT1_int : ∀ n, Integrable (fun x ↦ T1 n x * ψ x) (μU d U) := fun n ↦
      integrable_mul_of_locallyIntegrableOn (hT1_loc n) hψcont hψc hψU
    have hT2_int : ∀ n, Integrable (fun x ↦ T2 n x * ψ x) (μU d U) := fun n ↦
      integrable_mul_of_locallyIntegrableOn (hT2_loc n) hψcont hψc hψU
    have hT3_int : Integrable (fun x ↦ T3 x * ψ x) (μU d U) :=
      integrable_mul_of_locallyIntegrableOn hT3_loc hψcont hψc hψU
    have hgψ_int : Integrable (fun x ↦ (g : (Fin d → ℝ) → ℝ) x * ψ x) (μU d U) :=
      integrable_mul_of_locallyIntegrableOn hg_loc hψcont hψc hψU
    -- decomposition
    have hdecomp : ∀ n, ∫ x, deriv F (un n x) * gn n x * ψ x ∂(μU d U)
        = (∫ x, T1 n x * ψ x ∂(μU d U)) + (∫ x, T2 n x * ψ x ∂(μU d U))
          + ∫ x, T3 x * ψ x ∂(μU d U) := by
      intro n
      have hA : Integrable (fun x ↦ T1 n x * ψ x + T2 n x * ψ x) (μU d U) :=
        (hT1_int n).add (hT2_int n)
      rw [← integral_add (hT1_int n) (hT2_int n), ← integral_add hA hT3_int]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [hT1, hT2, hT3]
      ring
    -- term 1 → 0 (local `L¹` convergence of `gn`)
    have h1 : Tendsto (fun n ↦ ∫ x, T1 n x * ψ x ∂(μU d U)) atTop (𝓝 0) := by
      have hT1_intK : ∀ n, IntegrableOn (T1 n) K volume := fun n ↦
        (hT1_loc n).integrableOn_compact_subset hψU hKc
      refine tendsto_integral_mul_of_tendsto_setIntegral_abs hU hKc hψU hψcont le_rfl hT1_intK ?_
      refine squeeze_zero (g := fun n ↦ M * ∫ x in K, |gn n x - g x|)
        (fun n ↦ setIntegral_nonneg hKc.isClosed.measurableSet fun x _ ↦ abs_nonneg _)
        (fun n ↦ ?_) ?_
      · calc ∫ x in K, |T1 n x|
            ≤ ∫ x in K, M * |gn n x - g x| := by
              refine setIntegral_mono_on (hT1_intK n).norm
                ((((hgn_loc n).sub hg_loc).integrableOn_compact_subset hψU hKc).norm.const_mul M)
                hKc.isClosed.measurableSet fun x _ ↦ ?_
              simp only [hT1, abs_mul]
              exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
          _ = M * ∫ x in K, |gn n x - g x| := integral_const_mul _ _
      · have := hg_conv.const_mul M
        rwa [mul_zero] at this
    -- term 2 → 0 (dominated convergence)
    have h2 : Tendsto (fun n ↦ ∫ x, T2 n x * ψ x ∂(μU d U)) atTop (𝓝 0) := by
      have hbound_int : Integrable (fun x ↦ 2 * M * |(g : (Fin d → ℝ) → ℝ) x * ψ x|)
          (μU d U) := by
        have := hgψ_int.norm.const_mul (2 * M)
        simpa [Real.norm_eq_abs] using this
      have h := tendsto_integral_of_dominated_convergence
        (fun x ↦ 2 * M * |(g : (Fin d → ℝ) → ℝ) x * ψ x|)
        (F := fun n x ↦ T2 n x * ψ x) (f := fun _ ↦ (0 : ℝ))
        (fun n ↦ (hT2_int n).1) hbound_int ?_ ?_
      · simpa using h
      · intro n
        refine ae_of_all _ fun x ↦ ?_
        simp only [hT2, Real.norm_eq_abs, abs_mul]
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        calc |deriv F (un n x) - deriv F (uf x)| ≤ |deriv F (un n x)| + |deriv F (uf x)| :=
              abs_sub _ _
          _ ≤ M + M := add_le_add (hM _) (hM _)
          _ = 2 * M := by ring
      · filter_upwards [hu_ae] with x hx
        have hd : Tendsto (fun n ↦ deriv F (un n x)) atTop (𝓝 (deriv F (uf x))) :=
          (hF'.tendsto _).comp hx
        have h0 : Tendsto (fun n ↦ (deriv F (un n x) - deriv F (uf x)) * g x * ψ x) atTop
            (𝓝 ((deriv F (uf x) - deriv F (uf x)) * g x * ψ x)) :=
          ((hd.sub tendsto_const_nhds).mul tendsto_const_nhds).mul tendsto_const_nhds
        simpa [hT2] using h0
    have h3 := (h1.add h2).add (tendsto_const_nhds (x := ∫ x, T3 x * ψ x ∂(μU d U)))
    rw [add_zero, zero_add] at h3
    exact h3.congr fun n ↦ (hdecomp n).symm
  -- pass to the limit in the identity
  exact tendsto_nhds_unique hLHS
    (hRHS.neg.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ (hid n hn).symm⟩))

/-! ## Bounded domains: all `1 ≤ p ≤ ∞` -/

/-- On a bounded open set, `W^{k,q}(U) ⊆ W^{k,p}(U)` for `p ≤ q`. -/
theorem WkpU.val_mem_of_le {hU : IsOpen U} {k : ℕ} {p q : ℝ≥0∞} (hb : Bornology.IsBounded U)
    (hpq : p ≤ q) (u : WkpU d k q U hU) : u.val ∈ WkpU d k p U hU := by
  haveI : IsFiniteMeasure (μU d U) :=
    ⟨by rw [μU, Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  exact ⟨(WkpU.memLp u).mono_exponent hpq, fun n hn s ↦
    ⟨WkpU.hasWeakDeriv u n hn s, (WkpU.weakDeriv_memLp u n hn s).mono_exponent hpq⟩⟩

/-! ## Packaging as `L¹_loc(U)` classes and `W^{1,p}(U)` membership -/

/-- A locally integrable function on `U` as an `L¹_loc(U)` class. -/
noncomputable def Lp_locU.ofLocallyIntegrableOn (_hU : IsOpen U) {f : (Fin d → ℝ) → ℝ}
    (hf : LocallyIntegrableOn f U volume) : Lp_locU d 1 U :=
  ⟨AEEqFun.mk f (hf.aestronglyMeasurable), fun C hC hCU ↦ by
    refine (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
      (AEEqFun.coeFn_mk _ _))).mpr ?_
    rw [memLp_one_iff_integrable]
    exact hf.integrableOn_compact_subset hCU hC⟩

theorem Lp_locU.ofLocallyIntegrableOn_coe (hU : IsOpen U) {f : (Fin d → ℝ) → ℝ}
    (hf : LocallyIntegrableOn f U volume) :
    ((Lp_locU.ofLocallyIntegrableOn hU hf : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] f :=
  AEEqFun.coeFn_mk _ _

/-- The composition `F ∘ u` of a Lipschitz `F` with an `L¹_loc(U)` class, as an `L¹_loc(U)`
class. -/
noncomputable def compClass (hU : IsOpen U) {F : ℝ → ℝ} (hF : Continuous F) {M : ℝ}
    (hLip : ∀ a b, |F a - F b| ≤ M * |a - b|) (u : Lp_locU d 1 U) : Lp_locU d 1 U :=
  Lp_locU.ofLocallyIntegrableOn hU
    (locallyIntegrableOn_comp_of_lipschitz hU hF hLip (LplocLocallyIntegU d 1 le_rfl U hU u.2))

theorem compClass_coe (hU : IsOpen U) {F : ℝ → ℝ} (hF : Continuous F) {M : ℝ}
    (hLip : ∀ a b, |F a - F b| ≤ M * |a - b|) (u : Lp_locU d 1 U) :
    ((compClass hU hF hLip u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x ↦ F ((u : (Fin d → ℝ) → ℝ) x) :=
  Lp_locU.ofLocallyIntegrableOn_coe hU _

/-- The class `F'(u) · g` for a bounded continuous `F'` and `L¹_loc(U)` classes `u`, `g`. -/
noncomputable def chainDerivClass (hU : IsOpen U) {F' : ℝ → ℝ} (hF' : Continuous F') {M : ℝ}
    (hM : ∀ s, |F' s| ≤ M) (u g : Lp_locU d 1 U) : Lp_locU d 1 U :=
  Lp_locU.ofLocallyIntegrableOn hU
    (locallyIntegrableOn_mul_of_bounded hU
      (hF'.comp_aestronglyMeasurable (u : (Fin d → ℝ) →ₘ[μU d U] ℝ).aestronglyMeasurable)
      (fun _ ↦ hM _) (LplocLocallyIntegU d 1 le_rfl U hU g.2))

theorem chainDerivClass_coe (hU : IsOpen U) {F' : ℝ → ℝ} (hF' : Continuous F') {M : ℝ}
    (hM : ∀ s, |F' s| ≤ M) (u g : Lp_locU d 1 U) :
    ((chainDerivClass hU hF' hM u g : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x ↦ F' ((u : (Fin d → ℝ) → ℝ) x) * (g : (Fin d → ℝ) → ℝ) x :=
  Lp_locU.ofLocallyIntegrableOn_coe hU _

/-- The weak derivative of `u ∈ W^{k,p}(U)` along `s`, as an `L¹_loc(U)` class. -/
noncomputable def WkpU.weakDerivClass {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞} (u : WkpU d k p U hU)
    (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) : Lp_locU d 1 U :=
  WeakmultiderivU U u.val s (WkpU.hasWeakDeriv u n hn s)

theorem WkpU.weakDerivClass_coe {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞} (u : WkpU d k p U hU)
    (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    ((WkpU.weakDerivClass u n hn s : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      = (WkpU.weakDeriv u n hn s : (Fin d → ℝ) → ℝ) := rfl

/-- **Sobolev chain rule, class form**: `∂ᵢ(F ∘ u) = F'(u) ∂ᵢu` weakly on `U`. -/
theorem isWeakMultiDerivU_compClass {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) {F : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) {M : ℝ} (hM : ∀ s, |deriv F s| ≤ M) (s : Fin 1 → Fin d) :
    IsWeakMultiDerivU U s (compClass hU hF.continuous (abs_sub_le_of_deriv_bound hF hM) u.val)
      (chainDerivClass hU (hF.continuous_deriv le_rfl) hM u.val
        (WkpU.weakDerivClass u 1 le_rfl s)) := by
  have hs : (fun _ : Fin 1 ↦ s 0) = s := funext fun j ↦ by rw [Subsingleton.elim j 0]
  rw [← hs, isWeakMultiDerivU_fin_one_iff]
  intro ψ hψ
  have h := integral_comp_mul_fderiv_eq u hF hM (s 0) hψ
  have hl : ∫ x in U, (compClass hU hF.continuous (abs_sub_le_of_deriv_bound hF hM) u.val :
      (Fin d → ℝ) → ℝ) x * fderiv ℝ ψ x (Pi.single (s 0) 1)
      = ∫ x, F ((u : (Fin d → ℝ) → ℝ) x) * fderiv ℝ ψ x (Pi.single (s 0) 1) ∂(μU d U) := by
    refine integral_congr_ae ((compClass_coe hU hF.continuous
      (abs_sub_le_of_deriv_bound hF hM) u.val).mono fun x hx ↦ ?_)
    dsimp only; rw [hx]
  rw [hl, h]
  congr 1
  refine (integral_congr_ae ((chainDerivClass_coe hU (hF.continuous_deriv le_rfl) hM u.val
    (WkpU.weakDerivClass u 1 le_rfl (fun _ ↦ s 0))).mono fun x hx ↦ ?_)).symm
  have hx' := congrArg (fun t ↦ t * ψ x) hx
  exact hx'

/-- `F ∘ u ∈ Lᵖ(U)` when `F(0) = 0` (from `|F(u)| ≤ M|u|`). -/
theorem memLp_comp_of_map_zero {μ : Measure (Fin d → ℝ)} {p : ℝ≥0∞} {F : ℝ → ℝ}
    (hF : Continuous F) {M : ℝ} (hLip : ∀ a b, |F a - F b| ≤ M * |a - b|) (hF0 : F 0 = 0)
    {u : (Fin d → ℝ) → ℝ} (hu : MemLp u p μ) : MemLp (fun x ↦ F (u x)) p μ := by
  refine MemLp.mono' (hu.norm.const_mul M) (hF.comp_aestronglyMeasurable hu.aestronglyMeasurable) ?_
  refine ae_of_all _ fun x ↦ ?_
  simp only [Real.norm_eq_abs]
  have := hLip (u x) 0
  rwa [hF0, sub_zero, sub_zero] at this

/-- `F ∘ u ∈ Lᵖ(U)` when `U` is bounded (from `|F(u)| ≤ |F 0| + M|u|`). -/
theorem memLp_comp_of_bounded (hb : Bornology.IsBounded U) {p : ℝ≥0∞} {F : ℝ → ℝ}
    (hF : Continuous F) {M : ℝ} (hLip : ∀ a b, |F a - F b| ≤ M * |a - b|)
    {u : (Fin d → ℝ) → ℝ} (hu : MemLp u p (μU d U)) : MemLp (fun x ↦ F (u x)) p (μU d U) := by
  haveI : IsFiniteMeasure (μU d U) :=
    ⟨by rw [μU, Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  refine MemLp.mono' ((memLp_const |F 0|).add (hu.norm.const_mul M))
    (hF.comp_aestronglyMeasurable hu.aestronglyMeasurable) ?_
  refine ae_of_all _ fun x ↦ ?_
  simp only [Real.norm_eq_abs]
  calc |F (u x)| = |F 0 + (F (u x) - F 0)| := by ring_nf
    _ ≤ |F 0| + |F (u x) - F 0| := abs_add_le _ _
    _ ≤ |F 0| + M * |u x - 0| := add_le_add le_rfl (hLip _ _)
    _ = |F 0| + M * |u x| := by rw [sub_zero]

/-- `F'(u) ∂ᵢu ∈ Lᵖ(U)`. -/
theorem memLp_chainDerivClass {hU : IsOpen U} {p : ℝ≥0∞} {F' : ℝ → ℝ} (hF' : Continuous F')
    {M : ℝ} (hM : ∀ s, |F' s| ≤ M) (u g : Lp_locU d 1 U)
    (hg : MemLp (g : (Fin d → ℝ) → ℝ) p (μU d U)) :
    MemLp ((chainDerivClass hU hF' hM u g : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      p (μU d U) := by
  refine (memLp_congr_ae (chainDerivClass_coe hU hF' hM u g)).mpr ?_
  refine MemLp.mono' (hg.norm.const_mul M)
    ((hF'.comp_aestronglyMeasurable
      (u : (Fin d → ℝ) →ₘ[μU d U] ℝ).aestronglyMeasurable).mul hg.aestronglyMeasurable) ?_
  exact ae_of_all _ fun x ↦ by
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)

/-- **`F ∘ u ∈ W^{1,p}(U)`** whenever `F ∘ u ∈ Lᵖ(U)`. -/
theorem compClass_mem_WkpU {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) {F : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) {M : ℝ} (hM : ∀ s, |deriv F s| ≤ M)
    (hFu : MemLp (fun x ↦ F ((u : (Fin d → ℝ) → ℝ) x)) p (μU d U)) :
    compClass hU hF.continuous (abs_sub_le_of_deriv_bound hF hM) u.val ∈ WkpU d 1 p U hU := by
  refine ⟨(memLp_congr_ae (compClass_coe hU _ _ u.val)).mpr hFu, fun n hn s ↦ ?_⟩
  have hn1 : n = 1 := le_antisymm hn ((PNat.coe_le_coe 1 n).mp n.pos)
  subst hn1
  let g := chainDerivClass hU (hF.continuous_deriv le_rfl) hM u.val
    (WkpU.weakDerivClass u 1 le_rfl s)
  have hw : IsWeakMultiDerivU U s
      (compClass hU hF.continuous (abs_sub_le_of_deriv_bound hF hM) u.val) g :=
    isWeakMultiDerivU_compClass u hF hM s
  refine ⟨⟨g, hw⟩, (memLp_congr_ae (WeakmultiderivU_unique hU s _ ⟨g, hw⟩ g hw)).mpr ?_⟩
  exact memLp_chainDerivClass (hF.continuous_deriv le_rfl) hM u.val _
    (WkpU.weakDeriv_memLp u 1 le_rfl s)

/-- **The weak derivative of `F ∘ u ∈ W^{1,p}(U)` is `F'(u) ∂ᵢu` a.e.** -/
theorem weakDeriv_compClass_ae {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) {F : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) {M : ℝ} (hM : ∀ s, |deriv F s| ≤ M)
    (hFu : MemLp (fun x ↦ F ((u : (Fin d → ℝ) → ℝ) x)) p (μU d U)) (i : Fin d) :
    (WkpU.weakDeriv (⟨compClass hU hF.continuous (abs_sub_le_of_deriv_bound hF hM) u.val,
        compClass_mem_WkpU u hF hM hFu⟩ : WkpU d 1 p U hU) 1 le_rfl (fun _ ↦ i) :
        (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x ↦ deriv F ((u : (Fin d → ℝ) → ℝ) x) *
          (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x := by
  have hw := isWeakMultiDerivU_compClass u hF hM (fun _ ↦ i)
  set v : WkpU d 1 p U hU := ⟨compClass hU hF.continuous (abs_sub_le_of_deriv_bound hF hM) u.val,
    compClass_mem_WkpU u hF hM hFu⟩ with hv
  have h1 := WeakmultiderivU_unique hU (fun _ ↦ i) v.val (WkpU.hasWeakDeriv v 1 le_rfl _) _ hw
  exact h1.trans (chainDerivClass_coe hU (hF.continuous_deriv le_rfl) hM u.val _)

/-! ## Bounded domains: explicit `Lᵖ` bounds and the packaged chain rule -/

/-- A bound `|F'| ≤ M` forces `0 ≤ M`. -/
theorem nonneg_of_abs_deriv_le {F : ℝ → ℝ} {M : ℝ} (hM : ∀ s, |deriv F s| ≤ M) : 0 ≤ M :=
  (abs_nonneg _).trans (hM 0)

/-- **Explicit `Lᵖ` bound of a Lipschitz composition on a bounded domain**:
`‖F ∘ u‖_{Lᵖ(U)} ≤ |F 0| |U|^{1/p} + M ‖u‖_{Lᵖ(U)}` for `1 ≤ p < ∞` (from
`|F(u)| ≤ |F 0| + M|u|` and Minkowski's inequality). -/
theorem eLpNorm_comp_le_of_lipschitz {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) {F : ℝ → ℝ}
    {M : ℝ} (hM0 : 0 ≤ M) (hLip : ∀ a b, |F a - F b| ≤ M * |a - b|)
    {u : (Fin d → ℝ) → ℝ} (hu : AEStronglyMeasurable u (μU d U)) :
    eLpNorm (fun x ↦ F (u x)) p (μU d U)
      ≤ ENNReal.ofReal |F 0| * volume U ^ (1 / p.toReal)
        + ENNReal.ofReal M * eLpNorm u p (μU d U) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  calc eLpNorm (fun x ↦ F (u x)) p (μU d U)
      ≤ eLpNorm ((fun _ ↦ |F 0|) + fun x ↦ M * ‖u x‖) p (μU d U) := by
        refine eLpNorm_mono_real
          ((continuous_of_abs_sub_le hLip).comp_aestronglyMeasurable hu) fun x ↦ ?_
        simp only [Pi.add_apply, Real.norm_eq_abs]
        calc |F (u x)| = |F 0 + (F (u x) - F 0)| := by ring_nf
          _ ≤ |F 0| + |F (u x) - F 0| := abs_add_le _ _
          _ ≤ |F 0| + M * |u x - 0| := add_le_add le_rfl (hLip _ _)
          _ = |F 0| + M * |u x| := by rw [sub_zero]
    _ ≤ eLpNorm (fun _ ↦ |F 0|) p (μU d U) + eLpNorm (fun x ↦ M * ‖u x‖) p (μU d U) :=
        eLpNorm_add_le hp1
    _ = ENNReal.ofReal |F 0| * volume U ^ (1 / p.toReal)
          + ENNReal.ofReal M * eLpNorm u p (μU d U) := by
        rw [eLpNorm_const' _ hp0 hpt, μU, Measure.restrict_apply_univ]
        congr 1
        · rw [Real.enorm_eq_ofReal_abs, abs_abs]
        · rw [show (fun x ↦ M * ‖u x‖) = M • (fun x ↦ ‖u x‖) from rfl, eLpNorm_const_smul,
            eLpNorm_norm _ (by fun_prop), Real.enorm_eq_ofReal_abs, abs_of_nonneg hM0]

/-- `Lᵖ`-control through an a.e. identity `w = c · v` with `|c| ≤ M`:
`‖w‖_p ≤ M ‖v‖_p`. -/
theorem eLpNorm_le_of_ae_eq_mul_of_abs_le {μ : Measure (Fin d → ℝ)} {p : ℝ≥0∞}
    {w c v : (Fin d → ℝ) → ℝ} (hcm : AEStronglyMeasurable c μ) (hw : w =ᵐ[μ] fun x ↦ c x * v x) {M : ℝ} (hM0 : 0 ≤ M)
    (hc : ∀ x, |c x| ≤ M) : eLpNorm w p μ ≤ ENNReal.ofReal M * eLpNorm v p μ := by
  rw [eLpNorm_congr_ae hw, ← abs_of_nonneg hM0, ← Real.enorm_eq_ofReal_abs]
  exact eLpNorm_mul_le_of_abs_le hcm hM0 hc

/-- **Sobolev chain rule on a bounded domain** (Evans §5.10, Problem 17; UMD Aug 2006 #4):
for `U` bounded open, `u ∈ W^{1,p}(U)` (`1 ≤ p ≤ ∞`) and `F ∈ C¹(ℝ)` with `|F'| ≤ M`, there is
`v ∈ W^{1,p}(U)` with `v = F(u)` a.e. and `∂ᵢ v = F'(u) ∂ᵢu` a.e. for every `i`. -/
theorem exists_comp_mem_WkpU_of_isBounded {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hb : Bornology.IsBounded U) (u : WkpU d 1 p U hU) {F : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) {M : ℝ} (hM : ∀ s, |deriv F s| ≤ M) :
    ∃ v : WkpU d 1 p U hU,
      (v : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] (fun x ↦ F ((u : (Fin d → ℝ) → ℝ) x)) ∧
      ∀ i : Fin d,
        (WkpU.weakDeriv v 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
          fun x ↦ deriv F ((u : (Fin d → ℝ) → ℝ) x) *
            (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x := by
  have hFu : MemLp (fun x ↦ F ((u : (Fin d → ℝ) → ℝ) x)) p (μU d U) :=
    memLp_comp_of_bounded hb hF.continuous (abs_sub_le_of_deriv_bound hF hM) (WkpU.memLp u)
  exact ⟨⟨_, compClass_mem_WkpU u hF hM hFu⟩,
    compClass_coe hU hF.continuous (abs_sub_le_of_deriv_bound hF hM) u.val,
    fun i ↦ weakDeriv_compClass_ae u hF hM hFu i⟩

end Sobolev
