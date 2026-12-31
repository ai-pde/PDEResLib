import PDEResLib.HyperbolicEquations.SymmetricSystems.Quasilinear.LocalExistence.Pointwise

/-!
# Quasilinear systems: classical solutions

The `Hˢ` solutions of `quasilinear_localWellPosed` (`s > n/2 + 1`) are classical: after modifying
`u` on a null set of times, `U(t, x) = (Re 𝓕⁻uᵢ(t)(x))ᵢ` is `C¹` in `x`, continuous in `t` on
`[0, T]`, differentiable in `t` on `(0, T)`, and solves `∂ₜU + Σₖ Aₖ(U)∂ₖU = 0` at every point.
Conversely, a bounded measurable `Hˢ`-valued path whose pointwise values solve the equation
classically is a solution in the sense of `IsQuasiSolution`, so classical solutions bounded in
`Hˢ` are unique.

The modification: `G(t) = u₀ − ∫₀ᵗ Σₖ Aₖ(u)∂ₖu` is continuous into `H^{s−1}` and equals `u(t)` for
a.e. `t`, so it lies in the image of the closed `Hˢ`-ball for every `t ∈ [0, T]`
(`isClosed_inclusion_image_realSubmodule_closedBall`). Interpolation makes `t ↦ u(t)` continuous
into `H^{s'}` for `n/2 + 1 < s' < s`, hence `t ↦ Σₖ Aₖ(u)∂ₖu` continuous into `H^{s'−1} ⊂ C₀`,
and the fundamental theorem of calculus gives the time derivative at every point.

Pointwise values, `classicalOp` and `IsClassicalSolution` are in `Pointwise.lean`.

## Main statements

* `exists_classical_of_isQuasiSolution`, `isQuasiSolution_of_classical`;
* `quasilinear_classicalWellPosed` — existence of a classical solution on `[0, T]` for every
  `T ≤ c/(1 + ‖u₀‖)`, with `|U(t) − U(0)| ≤ K(1 + ‖u₀‖)² t`, unique among classical solutions
  bounded in `Hˢ`.
-/

open MeasureTheory Set Filter Topology PDEResLib PDEResLib.BesselPotentialSpace Matrix

noncomputable section

namespace HyperbolicEquations.Quasilinear

variable {n m : ℕ} (a : AffineCoeff n m) {s : ℝ}

/-! ### Auxiliary lemmas -/

/-- The value `Re 𝓕⁻vᵢ(x)` as a continuous `ℝ`-linear functional of `v ∈ Hʳ`. -/
def pointwiseCLM {r : ℝ} (hr : (n : ℝ) / 2 < r) (x : Sp n) (i : Fin m) :
    𝐇[n, m] r →L[ℝ] ℝ :=
  Complex.reCLM.comp (((evalAt hr x).comp (component i)).restrictScalars ℝ)

/-- If `(n : ℝ) / 2 < r`, then `pointwiseCLM hr x i v` equals `pointwise n m hr v x i`. -/
theorem pointwiseCLM_apply {r : ℝ} (hr : (n : ℝ) / 2 < r) (x : Sp n) (i : Fin m)
    (v : 𝐇[n, m] r) : pointwiseCLM hr x i v = pointwise n m hr v x i := rfl

/-- The pointwise values of `quasiOp a hr hrs v u` only depend on the pointwise values of
`v` and `u`: if both are those of `w`, the result is `classicalOp a (pointwise w)`. -/
theorem pointwise_quasiOp_eq {r s₁ : ℝ} (hs : (n : ℝ) / 2 + 1 < s)
    (hr : (n : ℝ) / 2 < r) (hrs : r ≤ s₁) {w : 𝐇[n, m] s} {v : 𝐇[n, m] s₁}
    (hv : IsRealVector v) {u : 𝐇[n, m] (r + 1)} (hu : IsRealVector u)
    (hvw : pointwise n m (hr.trans_le hrs) v = pointwise n m (half_lt_of_half_add_one_lt hs) w)
    (huw : pointwise n m (by linarith) u = pointwise n m (half_lt_of_half_add_one_lt hs) w) :
    pointwise n m hr (quasiOp a hr hrs v u)
      = classicalOp a (pointwise n m (half_lt_of_half_add_one_lt hs) w) := by
  funext x
  rw [pointwise_quasiOp a hr hrs hv hu x, hvw, huw]
  rfl

/-- The drift term on pointwise values. -/
theorem pointwise_drift (hs : (n : ℝ) / 2 + 1 < s) (hr : (n : ℝ) / 2 < s - 1)
    (v : 𝐇ᵣ[n, m] s) :
    pointwise n m hr (drift a hs v v)
      = classicalOp a (pointwise n m (half_lt_of_half_add_one_lt hs) (v : 𝐇[n, m] s)) := by
  rw [drift_apply]
  exact pointwise_quasiOp_eq a hs hr _ (mem_realSubmodule.1 v.property)
    ((mem_realSubmodule.1 v.property).inclusion _) rfl
    (pointwise_incl _ _ _ _)

/-- If `(n : ℝ) / 2 + 1 < s`, then `linRhs a hs v 0 u t` equals `drift a hs (v t) (u t)`. -/
theorem linRhs_zero (hs : (n : ℝ) / 2 + 1 < s) (v u : ℝ → 𝐇ᵣ[n, m] s) (t : ℝ) :
    linRhs a hs v 0 u t = drift a hs (v t) (u t) := by
  simp [linRhs]

/-- A property given by a closed set, holding a.e. on `(0, T]` along a path continuous on
`[0, T]`, holds everywhere on `[0, T]`. -/
theorem forall_mem_of_ae {X : Type*} [TopologicalSpace X] {T : ℝ} (hT : 0 ≠ T)
    {g : ℝ → X} (hg : ContinuousOn g (Icc 0 T)) {B : Set X} (hB : IsClosed B)
    (h : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), g t ∈ B) : ∀ t ∈ Icc 0 T, g t ∈ B := by
  have h' := (ae_restrict_iff' measurableSet_Ioc).1 h
  set U := Ioo 0 T ∩ g ⁻¹' Bᶜ with hU
  have hUo : IsOpen U :=
    (hg.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hB.isOpen_compl
  have hU0 : volume U = 0 := by
    refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.1 h')
    exact fun hBt ↦ ht.2 (hBt (Ioo_subset_Ioc_self ht.1))
  have hUe : U = ∅ := (hUo.measure_eq_zero_iff volume).1 hU0
  have hcl : IsClosed (Icc 0 T ∩ g ⁻¹' B) := hg.preimage_isClosed_of_isClosed isClosed_Icc hB
  have hsub : Ioo 0 T ⊆ Icc 0 T ∩ g ⁻¹' B := fun t ht ↦ by
    refine ⟨Ioo_subset_Icc_self ht, ?_⟩
    by_contra hBt
    have : t ∈ U := ⟨ht, hBt⟩
    rw [hUe] at this
    exact this
  intro t ht
  rw [← closure_Ioo hT] at ht
  exact (closure_minimal hsub hcl ht).2

/-- The fundamental theorem of calculus at interior points for a primitive of a function
continuous on `[0, T]`. -/
theorem hasDerivAt_of_eq_sub_integral {T c : ℝ} {φ g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (hφ : ∀ t ∈ Icc 0 T, φ t = c - ∫ τ in (0 : ℝ)..t, g τ)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt φ (-g t) t := by
  have hi : IntervalIntegrable g volume 0 t :=
    (hg.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hg.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have := (hasDerivAt_const t c).sub hd
  rw [zero_sub] at this
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ using hφ τ (Ioo_subset_Icc_self hτ)

/-- `v ↦ Σₖ Aₖ(v)∂ₖv` is continuous `Hˢ_ℝ → H^{s−1}`. -/
theorem continuous_drift_self (hs : (n : ℝ) / 2 + 1 < s) :
    Continuous fun v : 𝐇ᵣ[n, m] s ↦ drift a hs v v := by
  simp only [drift_apply, quasiOp_apply]
  fun_prop

/-- Assume `(n : ℝ) / 2 + 1 < s`, `0 ≤ C₀`, `0 ≤ C₁`, `∀ v h : 𝐇ᵣ[n, m] s, ‖drift a hs v h‖ ≤ (C₀
+ C₁ * ‖v‖) * ‖h‖`, and `‖v‖ ≤ R`. Then the norm of `drift a hs v v` is bounded above by `(C₀ +
C₁) * R * (1 + R)`. -/
theorem norm_drift_self_le (hs : (n : ℝ) / 2 + 1 < s) {C₀ C₁ R : ℝ} (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 ≤ C₁) (hD : ∀ v h : 𝐇ᵣ[n, m] s, ‖drift a hs v h‖ ≤ (C₀ + C₁ * ‖v‖) * ‖h‖)
    {v : 𝐇ᵣ[n, m] s} (hv : ‖v‖ ≤ R) : ‖drift a hs v v‖ ≤ (C₀ + C₁) * R * (1 + R) := by
  have h0 := norm_nonneg v
  have hR : 0 ≤ R := h0.trans hv
  refine (hD v v).trans ?_
  have h1 : (C₀ + C₁ * ‖v‖) * ‖v‖ ≤ (C₀ + C₁ * R) * R :=
    mul_le_mul (by gcongr) hv h0 (by positivity)
  nlinarith [mul_nonneg hC₀ (mul_nonneg hR hR), mul_nonneg hC₁ hR]

/-- `IsLinSolution` with coefficient field the solution itself only depends on the a.e. class of
the solution on `(0,T]`. -/
theorem isLinSolution_congr_self (hs : (n : ℝ) / 2 + 1 < s) {u u' : ℝ → 𝐇ᵣ[n, m] s}
    {u₀ : 𝐇ᵣ[n, m] s} {T : ℝ} (h : IsLinSolution a hs u 0 u₀ T u)
    (hu : u =ᵐ[volume.restrict (Ioc 0 T)] u') : IsLinSolution a hs u' 0 u₀ T u' := by
  obtain ⟨h1, h2, h3⟩ := h
  have hr : linRhs a hs u 0 u =ᵐ[volume.restrict (Ioc 0 T)] linRhs a hs u' 0 u' :=
    hu.mono fun t ht ↦ by simp only [linRhs, ht]
  have hr' := (ae_restrict_iff' measurableSet_Ioc).1 hr
  refine ⟨h1.ae_eq hu, h2.congr hr, ?_⟩
  filter_upwards [h3, hu, ae_restrict_mem measurableSet_Ioc] with t h3t hut ht
  rw [← hut, h3t, intervalIntegral.integral_congr_ae _]
  filter_upwards [hr'] with τ hτ hτt
  rw [uIoc_of_le ht.1.le] at hτt
  exact hτ ⟨hτt.1, hτt.2.trans ht.2⟩

/-! ### `Hˢ` solutions are classical -/

/-- A Sobolev quasilinear solution admits a classical representative with a uniform pointwise
bound on its deviation from the initial data. -/
theorem exists_classical_of_isQuasiSolution (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : ℝ}, 0 < T → ∀ {u₀ : 𝐇ᵣ[n, m] s} {u : ℝ → 𝐇ᵣ[n, m] s}
      {R : ℝ}, IsQuasiSolution a hs u₀ T u → (∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖u t‖ ≤ R) →
      ∃ w : ℝ → 𝐇ᵣ[n, m] s, (∀ᵐ t ∂(volume.restrict (Ioc 0 T)), w t = u t) ∧ w 0 = u₀ ∧
        (∀ t ∈ Icc 0 T, ‖w t‖ ≤ R) ∧
        ContinuousOn (fun t ↦ l2emb n m hs (w t)) (Icc 0 T) ∧
        IsClassicalSolution a T
          (fun t ↦ pointwise n m (half_lt_of_half_add_one_lt hs) (w t : 𝐇[n, m] s)) ∧
        ∀ t ∈ Icc 0 T, ∀ x i,
          |pointwise n m (half_lt_of_half_add_one_lt hs) (w t : 𝐇[n, m] s) x i -
            pointwise n m (half_lt_of_half_add_one_lt hs) (u₀ : 𝐇[n, m] s) x i| ≤
            K * R * (1 + R) * t := by
  have hr1 : (n : ℝ) / 2 < s - 1 := by linarith
  have hs0 := half_lt_of_half_add_one_lt hs
  have hs1 : s - 1 ≤ s := by linarith
  have hs10 : (0 : ℝ) ≤ s - 1 := by linarith [one_lt_of_half_add_one_lt hs]
  obtain ⟨C, hC, hCb⟩ := exists_abs_pointwise_le (m := m) hr1
  obtain ⟨C₀, C₁, hC₀, hC₁, hD⟩ := exists_norm_drift_le a hs (m := m)
  refine ⟨C * (C₀ + C₁), by positivity, fun {T} hT {u₀} {u} {R} hu huR ↦ ?_⟩
  -- the primitive `G(t) = u₀ − ∫₀ᵗ Σₖ Aₖ(u)∂ₖu`, continuous into `H^{s−1}`
  have hFi : IntegrableOn (linRhs a hs u 0 u) (Ioc 0 T) := hu.1.2.1
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → 𝐇[n, m] (s - 1), ∀ t, G t =
      inclusion _ hs1 (u₀ : 𝐇[n, m] s) - ∫ τ in (0 : ℝ)..t, linRhs a hs u 0 u τ :=
    ⟨_, fun _ ↦ rfl⟩
  have hG : ContinuousOn G (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
      (f := linRhs a hs u 0 u)
      (by rw [uIcc_of_le hT.le]; exact (integrableOn_Icc_iff_integrableOn_Ioc eNorm_ne_top).2 hFi)
    rw [uIcc_of_le hT.le] at h
    exact (continuousOn_const.sub h).congr fun t _ ↦ hGdef t
  -- `G(t)` lies in the image of the closed `Hˢ`-ball for every `t ∈ [0, T]`
  have hB := isClosed_inclusion_image_realSubmodule_closedBall (E := Sp n) (ι := Fin m) hs1 R
  have hGB := forall_mem_of_ae hT.ne hG hB (by
    filter_upwards [hu.1.2.2, huR] with t ht htR
    exact ⟨u t, ⟨(u t).property, by simpa using htR⟩, ht.trans (hGdef t).symm⟩)
  have hex : ∀ t, ∃ v : 𝐇ᵣ[n, m] s, t ∈ Icc 0 T →
      ‖v‖ ≤ R ∧ inclusion _ hs1 (v : 𝐇[n, m] s) = G t := by
    intro t
    by_cases ht : t ∈ Icc 0 T
    · obtain ⟨y, ⟨hy, hyR⟩, hyG⟩ := hGB t ht
      exact ⟨⟨y, hy⟩, fun _ ↦ ⟨by simpa using hyR, hyG⟩⟩
    · exact ⟨u₀, fun h ↦ absurd h ht⟩
  choose w hw using hex
  have hwR : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ R := fun t ht ↦ (hw t ht).1
  have hwG : ∀ t ∈ Icc 0 T, inclusion _ hs1 (w t : 𝐇[n, m] s) = G t :=
    fun t ht ↦ (hw t ht).2
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hwR 0 h0T)
  have hw0 : w 0 = u₀ := Subtype.ext (inclusion_injective hs1 (by
    rw [hwG 0 h0T, hGdef, intervalIntegral.integral_same, sub_zero]))
  have hwu : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), w t = u t := by
    filter_upwards [hu.1.2.2, ae_restrict_mem measurableSet_Ioc] with t ht htI
    exact Subtype.ext (inclusion_injective hs1
      ((hwG t (Ioc_subset_Icc_self htI)).trans ((hGdef t).trans ht.symm)))
  have hl2 : ContinuousOn (fun t ↦ l2emb n m hs (w t)) (Icc 0 T) := by
    refine ((inclusion (St m) (E := Sp n) hs10).continuous.comp_continuousOn hG).congr
      fun t ht ↦ ?_
    rw [Function.comp_apply, ← hwG t ht, BesselPotentialSpace.inclusion_inclusion, l2emb_apply]
  -- interpolation: `w` is continuous into `H^{s'}`, `n/2 + 1 < s' < s`
  obtain ⟨s', hs's, hs'1, hrt⟩ : ∃ s' : ℝ, s' < s ∧ (n : ℝ) / 2 + 1 < s' ∧ s - 1 ≤ s' :=
    ⟨max (s - 1 / 2) (((n : ℝ) / 2 + 1 + s) / 2), max_lt (by linarith) (by linarith),
      lt_max_of_lt_right (by linarith), le_max_of_le_left (by linarith)⟩
  have hr' : (n : ℝ) / 2 < s' - 1 := by linarith
  have hw' : ContinuousOn (fun τ ↦ inclusion _ hs's.le (w τ : 𝐇[n, m] s)) (Icc 0 T) :=
    continuousOn_inclusion_of_bounded (w := fun τ ↦ (w τ : 𝐇[n, m] s)) hrt hs's
      (M := R) (fun τ hτ ↦ hwR τ hτ) (hG.congr fun τ hτ ↦ hwG τ hτ)
  -- hence `Σₖ Aₖ(w)∂ₖw` is continuous into `H^{s'−1}`
  have hq1 : s' - 1 ≤ s' := by linarith
  have hq2 : s' - 1 + 1 ≤ s' := by linarith
  obtain ⟨Q, hQdef⟩ : ∃ Q : 𝐇[n, m] s' → 𝐇[n, m] (s' - 1),
      ∀ v, Q v = quasiOp a hr' hq1 v (inclusion _ hq2 v) := ⟨_, fun _ ↦ rfl⟩
  have hQc : Continuous Q := by
    have : Continuous fun v : 𝐇[n, m] s' ↦ quasiOp a hr' hq1 v (inclusion _ hq2 v) := by
      simp only [quasiOp_apply]
      exact ((opConst a (s' - 1)).continuous.comp (inclusion (St m) (E := Sp n) hq2).continuous).add
        ((opVar a hr' hq1).continuous.clm_apply (inclusion (St m) (E := Sp n) hq2).continuous)
    exact this.congr fun v ↦ (hQdef v).symm
  have hQw : ∀ τ, pointwise n m hr' (Q (inclusion _ hs's.le (w τ : 𝐇[n, m] s)))
      = classicalOp a (pointwise n m hs0 (w τ : 𝐇[n, m] s)) := fun τ ↦ by
    have hv := mem_realSubmodule.1 (w τ).property
    rw [hQdef]
    exact pointwise_quasiOp_eq a hs hr' hq1 (hv.inclusion _) ((hv.inclusion _).inclusion _)
      (pointwise_incl _ _ _ _)
      (by rw [pointwise_incl _ (by linarith), pointwise_incl _ hs0])
  have hgc : ∀ x i, ContinuousOn
      (fun τ ↦ classicalOp a (pointwise n m hs0 (w τ : 𝐇[n, m] s)) x i) (Icc 0 T) :=
    fun x i ↦ ((pointwiseCLM hr' x i).continuous.comp_continuousOn
      (hQc.comp_continuousOn hw')).congr fun τ _ ↦ by
        simp only [Function.comp_apply, pointwiseCLM_apply, hQw]
  -- the pointwise values and the primitive identity
  have hφc : ∀ x i, ContinuousOn (fun t ↦ pointwise n m hs0 (w t : 𝐇[n, m] s) x i)
      (Icc 0 T) := fun x i ↦
    ((pointwiseCLM hr1 x i).continuous.comp_continuousOn hG).congr fun t ht ↦ by
      simp only [Function.comp_apply, pointwiseCLM_apply, ← hwG t ht, pointwise_incl hr1 hs0 hs1]
  have hφ : ∀ x i, ∀ t ∈ Icc 0 T, pointwise n m hs0 (w t : 𝐇[n, m] s) x i =
      pointwise n m hs0 (u₀ : 𝐇[n, m] s) x i -
        ∫ τ in (0 : ℝ)..t, classicalOp a (pointwise n m hs0 (w τ : 𝐇[n, m] s)) x i := by
    intro x i t ht
    have hFt : IntervalIntegrable (linRhs a hs u 0 u) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
        (hFi.mono_set (Ioc_subset_Ioc_right ht.2))
    have hcomm := (pointwiseCLM hr1 x i).intervalIntegral_comp_comm hFt
    rw [← pointwise_incl hr1 hs0 hs1 (w t : 𝐇[n, m] s),
      ← pointwise_incl hr1 hs0 hs1 (u₀ : 𝐇[n, m] s), hwG t ht]
    rw [← pointwiseCLM_apply, ← pointwiseCLM_apply, hGdef, map_sub, ← hcomm]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hwu] with τ hτ hτt
    rw [uIoc_of_le ht.1] at hτt
    rw [pointwiseCLM_apply, linRhs_zero, ← hτ ⟨hτt.1, hτt.2.trans ht.2⟩, pointwise_drift a hs hr1]
  -- the bound on the time derivative
  have hgb : ∀ τ ∈ Icc 0 T, ∀ x i,
      ‖classicalOp a (pointwise n m hs0 (w τ : 𝐇[n, m] s)) x i‖
        ≤ C * (C₀ + C₁) * R * (1 + R) := by
    intro τ hτ x i
    rw [← pointwise_drift a hs hr1, Real.norm_eq_abs]
    refine (hCb _ x i).trans ?_
    have := norm_drift_self_le a hs hC₀ hC₁ hD (hwR τ hτ)
    calc C * ‖drift a hs (w τ) (w τ)‖ ≤ C * ((C₀ + C₁) * R * (1 + R)) := by gcongr
      _ = C * (C₀ + C₁) * R * (1 + R) := by ring
  refine ⟨w, hwu, hw0, hwR, hl2, ⟨fun x ↦ continuousOn_pi.2 fun i ↦ hφc x i,
    fun t ht x ↦ ⟨(contDiff_pointwise hs (w t : 𝐇[n, m] s)).differentiable one_ne_zero x,
      hasDerivAt_pi.2 fun i ↦ hasDerivAt_of_eq_sub_integral (hgc x i) (hφ x i) ht⟩⟩,
    fun t ht x i ↦ ?_⟩
  rw [hφ x i t ht, sub_sub_cancel_left, abs_neg]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (C := C * (C₀ + C₁) * R * (1 + R))
    (f := fun τ ↦ classicalOp a (pointwise n m hs0 (w τ : 𝐇[n, m] s)) x i)
    (fun τ hτ ↦ by
      rw [uIoc_of_le ht.1] at hτ
      exact hgb τ ⟨hτ.1.le, hτ.2.trans ht.2⟩ x i)
  rw [sub_zero, abs_of_nonneg ht.1, Real.norm_eq_abs] at hb
  exact hb

/-! ### Classical solutions bounded in `Hˢ` are `Hˢ` solutions -/

/-- A classical representative satisfying the Sobolev hypotheses gives a quasilinear Sobolev
solution with its value at zero as initial data. -/
theorem isQuasiSolution_of_classical (hs : (n : ℝ) / 2 + 1 < s) {T : ℝ} (hT : 0 ≤ T)
    {w : ℝ → 𝐇ᵣ[n, m] s} (hw : AEStronglyMeasurable w (volume.restrict (Ioc 0 T)))
    {R : ℝ} (hR : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ R)
    (hcl : IsClassicalSolution a T
      (fun t ↦ pointwise n m (half_lt_of_half_add_one_lt hs) (w t : 𝐇[n, m] s))) :
    IsQuasiSolution a hs (w 0) T w := by
  have hr1 : (n : ℝ) / 2 < s - 1 := by linarith
  have hs0 := half_lt_of_half_add_one_lt hs
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hRae : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖w t‖ ≤ R :=
    (ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun t ht ↦ hR t (Ioc_subset_Icc_self ht))
  obtain ⟨C₀, C₁, hC₀, hC₁, hD⟩ := exists_norm_drift_le a hs (m := m)
  have hF : linRhs a hs w 0 w = fun τ ↦ drift a hs (w τ) (w τ) :=
    funext (linRhs_zero a hs w w)
  have hFi : IntegrableOn (linRhs a hs w 0 w) (Ioc 0 T) := by
    rw [hF]
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 (left_mem_Icc.2 hT))
    refine Integrable.of_bound ((continuous_drift_self a hs).comp_aestronglyMeasurable hw)
      ((C₀ + C₁ * R) * R) ?_
    filter_upwards [hRae] with t ht
    exact (hD _ _).trans (mul_le_mul (by gcongr) ht (norm_nonneg _) (by positivity))
  refine ⟨⟨MemLp.of_bound hw R hRae, hFi, ?_⟩, R, hRae⟩
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine ae_of_all _ fun t ht ↦ ?_
  have hFt : IntervalIntegrable (linRhs a hs w 0 w) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2
      (hFi.mono_set (Ioc_subset_Ioc_right ht.2))
  have hreal : ∀ τ, linRhs a hs w 0 w τ ∈ realSubmodule (Sp n) (s - 1) (Fin m) := fun τ ↦ by
    rw [linRhs_zero]; exact isReal_drift a hs _ _
  have hr : inclusion _ (s' := s - 1) (by linarith) (w 0 : 𝐇[n, m] s)
      - ∫ τ in (0 : ℝ)..t, linRhs a hs w 0 w τ ∈ realSubmodule (Sp n) (s - 1) (Fin m) :=
    sub_mem ((mem_realSubmodule.1 (w 0).property).inclusion _)
      (intervalIntegral_mem_realSubmodule hreal)
  refine pointwise_injective hr1 ((mem_realSubmodule.1 (w t).property).inclusion _)
    (mem_realSubmodule.1 hr) ?_
  funext x i
  have hcomm := (pointwiseCLM hr1 x i).intervalIntegral_comp_comm hFt
  change pointwiseCLM hr1 x i _ = pointwiseCLM hr1 x i _
  rw [map_sub, ← hcomm]
  simp only [pointwiseCLM_apply]
  rw [pointwise_incl _ hs0, pointwise_incl _ hs0]
  have hcont : ContinuousOn (fun τ ↦ pointwise n m hs0 (w τ : 𝐇[n, m] s) x i)
      (Icc 0 t) :=
    ((continuous_apply i).comp_continuousOn (hcl.1 x)).mono (Icc_subset_Icc le_rfl ht.2)
  have hder : ∀ τ ∈ Ioo 0 t, HasDerivAt (fun τ ↦ pointwise n m hs0 (w τ : 𝐇[n, m] s) x i)
      (-(pointwise n m hr1 (linRhs a hs w 0 w τ) x i)) τ := by
    intro τ hτ
    have h := hasDerivAt_pi.1 (hcl.2 τ ⟨hτ.1, hτ.2.trans_le ht.2⟩ x).2 i
    rw [linRhs_zero, pointwise_drift a hs hr1]
    simpa using h
  have hint : IntervalIntegrable (fun τ ↦ pointwiseCLM hr1 x i (linRhs a hs w 0 w τ)) volume 0 t :=
    ⟨(pointwiseCLM hr1 x i).integrable_comp hFt.1, (pointwiseCLM hr1 x i).integrable_comp hFt.2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hcont hder hint.neg
  simp only [intervalIntegral.integral_neg] at hftc
  linarith

/-! ### Classical local well-posedness -/

/-- **Classical local well-posedness**: for `T ≤ c/(1 + ‖u₀‖)` there is a solution bounded in
`Hˢ` whose pointwise values solve the system classically on `[0, T]`, with
`|U(t) − U(0)| ≤ K(1 + ‖u₀‖)² t`; it is unique among classical solutions bounded in `Hˢ`. -/
theorem quasilinear_classicalWellPosed (hn : 0 < n) (hm : 0 < m) (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (u₀ : 𝐇ᵣ[n, m] s) (T : ℝ), 0 < T → T ≤ c / (1 + ‖u₀‖) →
      ∃ w : ℝ → 𝐇ᵣ[n, m] s,
        IsQuasiSolution a hs u₀ T w ∧ AEStronglyMeasurable w (volume.restrict (Ioc 0 T)) ∧
        w 0 = u₀ ∧ (∀ t ∈ Icc 0 T, ‖w t‖ ≤ 2 * ‖u₀‖ + 1) ∧
        ContinuousOn (fun t ↦ l2emb n m hs (w t)) (Icc 0 T) ∧
        IsClassicalSolution a T
          (fun t ↦ pointwise n m (half_lt_of_half_add_one_lt hs) (w t : 𝐇[n, m] s)) ∧
        (∀ t ∈ Icc 0 T, ∀ x i,
          |pointwise n m (half_lt_of_half_add_one_lt hs) (w t : 𝐇[n, m] s) x i -
            pointwise n m (half_lt_of_half_add_one_lt hs) (u₀ : 𝐇[n, m] s) x i| ≤
            K * (1 + ‖u₀‖) ^ 2 * t) ∧
        ∀ w' : ℝ → 𝐇ᵣ[n, m] s, AEStronglyMeasurable w' (volume.restrict (Ioc 0 T)) →
          (∃ R, ∀ t ∈ Icc 0 T, ‖w' t‖ ≤ R) → w' 0 = u₀ →
          IsClassicalSolution a T
            (fun t ↦ pointwise n m (half_lt_of_half_add_one_lt hs) (w' t : 𝐇[n, m] s)) →
          ∀ t ∈ Icc 0 T, w' t = w t := by
  obtain ⟨c, hc, hlwp⟩ := quasilinear_localWellPosed a hn hm hs
  obtain ⟨K₀, hK₀, hcl⟩ := exists_classical_of_isQuasiSolution a hs (m := m)
  have hs0 := half_lt_of_half_add_one_lt hs
  refine ⟨c, 4 * K₀, hc, by positivity, fun u₀ T hT hTc ↦ ?_⟩
  obtain ⟨u, hu, hum, hub, -, -⟩ := hlwp u₀
  have hu' : IsQuasiSolution a hs u₀ T u := IsQuasiSolution.mono a hs hTc hu
  obtain ⟨w, hwu, hw0, hwR, hwc, hwcl, hwb⟩ :=
    hcl hT hu' (R := 2 * ‖u₀‖ + 1) (ae_of_all _ hub)
  have hwm : AEStronglyMeasurable w (volume.restrict (Ioc 0 T)) :=
    hum.aestronglyMeasurable.congr (EventuallyEq.symm hwu)
  have hwq : IsQuasiSolution a hs u₀ T w := by
    refine ⟨isLinSolution_congr_self a hs hu'.1 (EventuallyEq.symm hwu), 2 * ‖u₀‖ + 1, ?_⟩
    filter_upwards [hwu] with t ht
    rw [ht]
    exact hub t
  refine ⟨w, hwq, hwm, hw0, hwR, hwc, hwcl, fun t ht x i ↦ ?_,
    fun w' hw'm ⟨R', hR'⟩ hw'0 hw'cl t ht ↦ ?_⟩
  · -- `R(1 + R) ≤ 4(1 + ‖u₀‖)²` for `R = 2‖u₀‖ + 1`
    have hα := norm_nonneg u₀
    have h1 : (2 * ‖u₀‖ + 1) * (1 + (2 * ‖u₀‖ + 1)) ≤ 4 * (1 + ‖u₀‖) ^ 2 := by nlinarith
    calc _ ≤ K₀ * (2 * ‖u₀‖ + 1) * (1 + (2 * ‖u₀‖ + 1)) * t := hwb t ht x i
      _ = K₀ * ((2 * ‖u₀‖ + 1) * (1 + (2 * ‖u₀‖ + 1))) * t := by ring
      _ ≤ K₀ * (4 * (1 + ‖u₀‖) ^ 2) * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hK₀) ht.1
      _ = 4 * K₀ * (1 + ‖u₀‖) ^ 2 * t := by ring
  · -- uniqueness: `w' = w` a.e., and both have pointwise values continuous on `[0, T]`
    have hq' : IsQuasiSolution a hs u₀ T w' := by
      have := isQuasiSolution_of_classical a hs hT.le hw'm hR' hw'cl
      rwa [hw'0] at this
    have hae := quasi_uniqueness a hs hq' hwq
    have hpt : ∀ x i, pointwise n m hs0 (w' t : 𝐇[n, m] s) x i
        = pointwise n m hs0 (w t : 𝐇[n, m] s) x i := by
      intro x i
      have hcont : ContinuousOn (fun τ ↦ (pointwise n m hs0 (w' τ : 𝐇[n, m] s) x i,
          pointwise n m hs0 (w τ : 𝐇[n, m] s) x i)) (Icc 0 T) :=
        ((continuous_apply i).comp_continuousOn (hw'cl.1 x)).prodMk
          ((continuous_apply i).comp_continuousOn (hwcl.1 x))
      refine forall_mem_of_ae hT.ne hcont isClosed_diagonal ?_ t ht
      filter_upwards [hae] with τ hτ
      rw [mem_diagonal_iff, hτ]
    exact Subtype.ext (pointwise_injective hs0 (mem_realSubmodule.1 (w' t).property)
      (mem_realSubmodule.1 (w t).property) (funext fun x ↦ funext fun i ↦ hpt x i))

end HyperbolicEquations.Quasilinear

end
