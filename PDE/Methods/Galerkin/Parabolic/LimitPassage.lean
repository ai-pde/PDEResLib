import PDE.Methods.Galerkin.Parabolic.EnergyEstimates
import PDE.Background.FunctionalAnalysis.WeakLimits

open MeasureTheory ENNReal Filter Topology NNReal

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! # The Galerkin limit passage (Evans §7.1.2, Steps 3–5)

The Bochner lifts of the approximants, the weak-subsequence extractions, the weak time
derivative in the limit, and the passage of the tested equation to the limit plus its
extension from the basis to all of `H¹₀` by density.
Used upward by: `galerkin_solution` (the headline theorem). -/

noncomputable def uapproxLift
    (G : GalerkinBasis d U hU) (T : ℝ)
    {m : ℕ} (dCoeffs : Fin m → ℝ → ℝ)
    (h_cont : ∀ k, Continuous (dCoeffs k)) :
    L2TH10U d U hU T := by
  -- (1) `uapprox G dCoeffs` is continuous in `t`: finite sum of continuous things.
  have h_uapprox_cont : Continuous (fun t => uapprox G dCoeffs t) := by
    unfold uapprox
    exact continuous_finsetSum _ (fun k _ => (h_cont k).smul continuous_const)
  -- (2) On the compact interval `[0, T]`, `‖uapprox _ _ _‖` is bounded above.
  -- Use `Classical.choose` since we are eliminating `∃` into a `Type`-valued goal.
  have h_bdd_above :
      BddAbove ((fun t => ‖uapprox G dCoeffs t‖) '' Set.Icc (0:ℝ) T) :=
    (isCompact_Icc.image_of_continuousOn h_uapprox_cont.norm.continuousOn).bddAbove
  let C : ℝ := Classical.choose h_bdd_above
  have hC : C ∈ upperBounds ((fun t => ‖uapprox G dCoeffs t‖) '' Set.Icc (0:ℝ) T) :=
    Classical.choose_spec h_bdd_above
  -- (3) The bound holds a.e. on `volume.restrict (Set.Icc 0 T)`.
  have h_ae_bound :
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) T)),
        ‖uapprox G dCoeffs t‖ ≤ C := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards with t ht
    exact hC ⟨t, ht, rfl⟩
  -- (4) Strong measurability follows from continuity.

  have h_aesm :
      AEStronglyMeasurable (fun t => uapprox G dCoeffs t)
        (volume.restrict (Set.Icc (0:ℝ) T)) := by
    haveI : SecondCountableTopologyEither ℝ (H1U0 d U hU) := ⟨Or.inl inferInstance⟩
    exact h_uapprox_cont.aestronglyMeasurable
  -- (5) Bounded + AE-measurable on a finite-measure space ⟹ `MemLp`.
  have h_memLp :
      MemLp (fun t => uapprox G dCoeffs t) 2
        (volume.restrict (Set.Icc (0:ℝ) T)) :=
    MemLp.of_bound h_aesm C h_ae_bound
  -- (6) Package as an `Lp` element.
  exact h_memLp.toLp _


noncomputable def u'approxLift
    (G : GalerkinBasis d U hU) (T : ℝ)
    {m : ℕ} (dCoeffs : Fin m → ℝ → ℝ)
    (hreg : GalerkinRegular T dCoeffs) :
    L2TH10U_dual d U hU T := by
  -- `u'ₘ(t) = ∑ₖ (deriv dₖ)(t) • wₖ`.  In the absolutely continuous regime `deriv dₖ` is no
  -- longer continuous, so this is not a compactness/boundedness argument any more: the `L²`
  -- bound is `GalerkinRegular.derivMemLp`, which comes from the Galerkin ODE itself.
  have h_memLp :
      MemLp (fun t => u'approx G dCoeffs t) 2
        (volume.restrict (Set.Icc (0:ℝ) T)) := by
    unfold u'approx
    exact memLp_finsetSum _ (fun k _ => (hreg.derivMemLp k).smul_const (G.w (k : ℕ)))
  let vL2 : L2TH10U d U hU T := h_memLp.toLp _
  exact ContinuousLinearMap.compLp H1U0_inclusion_Hinv vL2

/-- ulift to pointwise -/
lemma uapproxLift_coeFn (G : GalerkinBasis d U hU) (T : ℝ) {m : ℕ} (dCoeffs : Fin m → ℝ → ℝ)
    (h_cont : ∀ k, Continuous (dCoeffs k)) :
    (uapproxLift G T dCoeffs h_cont)
      =ᵐ[volume.restrict (Set.Icc (0:ℝ) T)] fun t => uapprox G dCoeffs t := by
  unfold uapproxLift
  exact MemLp.coeFn_toLp _

/-- `‖uapproxLift‖²_{L²(0,T;H¹₀)} = ∫₀ᵀ ‖uₘ(t)‖²_{H¹}`. -/
lemma uapproxLift_norm_sq (G : GalerkinBasis d U hU) (T : ℝ) {m : ℕ} (dCoeffs : Fin m → ℝ → ℝ)
    (h_cont : ∀ k, Continuous (dCoeffs k)) :
    ‖uapproxLift G T dCoeffs h_cont‖ ^ 2
      = ∫ t in Set.Icc (0:ℝ) T, ‖uapprox G dCoeffs t‖ ^ 2 := by
  rw [L2TH10U_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [uapproxLift_coeFn G T dCoeffs h_cont] with t ht
  rw [ht]

/-- `H¹₀` is infinite-dimensional: the Galerkin basis supplies infinitely many H¹-orthogonal
(hence, once normalized, orthonormal, hence linearly independent) vectors. -/
lemma galerkin_H1U0_infinite (G : GalerkinBasis d U hU) :
    ¬ FiniteDimensional ℝ (H1U0 d U hU) := by
  have hne : ∀ k, (0:ℝ) < ‖G.w k‖ := by
    intro k
    rw [norm_pos_iff]
    intro h
    have h1 : ‖WkpU.toLp (G.w k).val‖ = 1 := G.orthonormal_L2.1 k
    have hle : ‖WkpU.toLp (G.w k).val‖ ≤ ‖(G.w k).val‖ := WkpU.norm_toLp_le _
    have h0 : ‖(G.w k).val‖ = 0 := by
      have hv : (G.w k).val = 0 := by rw [h]; exact Submodule.coe_zero
      rw [hv]; exact norm_zero
    rw [h1, h0] at hle
    linarith
  have horth : Orthonormal ℝ (fun k : ℕ => (‖G.w k‖)⁻¹ • G.w k) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [real_inner_smul_left, real_inner_smul_right]
    by_cases hij : i = j
    · subst hij
      have hi : ‖G.w i‖ ≠ 0 := (hne i).ne'
      rw [if_pos rfl, real_inner_self_eq_norm_sq]
      field_simp
    · rw [if_neg hij, G.orthogonal_H1 hij, mul_zero, mul_zero]
  intro hfd
  haveI := hfd
  exact Module.Finite.not_linearIndependent_of_infinite _ horth.linearIndependent

/-- Infinite dimesionality of Basis otherwise Galerkin approx fails (NEED TO CONSTRUCT GALERKIN BASIS IN SOBOLEV) -/
lemma galerkin_L2TH10U_infinite (G : GalerkinBasis d U hU) (T : ℝ) (hT : 0 < T) :
    ¬ FiniteDimensional ℝ (L2TH10U d U hU T) := by
  haveI hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0:ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  haveI hnz : NeZero (volume.restrict (Set.Icc (0:ℝ) T)) := by
    refine ⟨fun h => ?_⟩
    have h0 : (volume.restrict (Set.Icc (0:ℝ) T)) Set.univ = 0 := by rw [h]; rfl
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero] at h0
    linarith
  have hpos : (0:ℝ) <
      (volume.restrict (Set.Icc (0:ℝ) T)).real Set.univ ^ (1 / (2:ℝ≥0∞).toReal) := by
    apply Real.rpow_pos_of_pos
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal hT.le]
    exact hT
  have hinj : Function.Injective
      (Lp.constₗ (2:ℝ≥0∞) (volume.restrict (Set.Icc (0:ℝ) T)) ℝ : H1U0 d U hU →ₗ[ℝ] _) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hc0 : Lp.const (2:ℝ≥0∞) (volume.restrict (Set.Icc (0:ℝ) T)) c = 0 := hc
    have hnorm := Lp.norm_const (2:ℝ≥0∞) (volume.restrict (Set.Icc (0:ℝ) T)) c
      (by norm_num)
    rw [hc0, norm_zero] at hnorm
    have hc_zero : ‖c‖ = 0 := by
      rcases mul_eq_zero.mp hnorm.symm with h | h
      · exact h
      · exact absurd h hpos.ne'
    exact norm_eq_zero.mp hc_zero
  intro hfd
  haveI := hfd
  exact galerkin_H1U0_infinite G (FiniteDimensional.of_injective _ hinj)

/-- dual is infinite dimensional -/
lemma galerkin_H1U0_dual_infinite (G : GalerkinBasis d U hU) :
    ¬ FiniteDimensional ℝ (H1U0_dual d U hU) := by
  have hne : ∀ k, (0:ℝ) < ‖G.w k‖ := by
    intro k
    rw [norm_pos_iff]
    intro h
    have h1 : ‖WkpU.toLp (G.w k).val‖ = 1 := G.orthonormal_L2.1 k
    have hle : ‖WkpU.toLp (G.w k).val‖ ≤ ‖(G.w k).val‖ := WkpU.norm_toLp_le _
    have h0 : ‖(G.w k).val‖ = 0 := by
      have hv : (G.w k).val = 0 := by rw [h]; exact Submodule.coe_zero
      rw [hv]; exact norm_zero
    rw [h1, h0] at hle
    linarith
  have horth : Orthonormal ℝ (fun k : ℕ => HkU0_riesz ((‖G.w k‖)⁻¹ • G.w k)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [HkU0_riesz_inner, real_inner_smul_left, real_inner_smul_right]
    by_cases hij : i = j
    · subst hij
      have hi : ‖G.w i‖ ≠ 0 := (hne i).ne'
      rw [if_pos rfl, real_inner_self_eq_norm_sq]
      field_simp
    · rw [if_neg hij, G.orthogonal_H1 hij, mul_zero, mul_zero]
  intro hfd
  haveI := hfd
  exact Module.Finite.not_linearIndependent_of_infinite _ horth.linearIndependent

/-- Bochner of galerkin dual infinite dimensional-/
lemma galerkin_L2TH10U_dual_infinite (G : GalerkinBasis d U hU) (T : ℝ) (hT : 0 < T) :
    ¬ FiniteDimensional ℝ (L2TH10U_dual d U hU T) := by
  haveI hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0:ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  haveI hnz : NeZero (volume.restrict (Set.Icc (0:ℝ) T)) := by
    refine ⟨fun h => ?_⟩
    have h0 : (volume.restrict (Set.Icc (0:ℝ) T)) Set.univ = 0 := by rw [h]; rfl
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero] at h0
    linarith
  have hpos : (0:ℝ) <
      (volume.restrict (Set.Icc (0:ℝ) T)).real Set.univ ^ (1 / (2:ℝ≥0∞).toReal) := by
    apply Real.rpow_pos_of_pos
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal hT.le]
    exact hT
  have hinj : Function.Injective
      (Lp.constₗ (2:ℝ≥0∞) (volume.restrict (Set.Icc (0:ℝ) T)) ℝ : H1U0_dual d U hU →ₗ[ℝ] _) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hc0 : Lp.const (2:ℝ≥0∞) (volume.restrict (Set.Icc (0:ℝ) T)) c = 0 := hc
    have hnorm := Lp.norm_const (2:ℝ≥0∞) (volume.restrict (Set.Icc (0:ℝ) T)) c
      (by norm_num)
    rw [hc0, norm_zero] at hnorm
    have hc_zero : ‖c‖ = 0 := by
      rcases mul_eq_zero.mp hnorm.symm with h | h
      · exact h
      · exact absurd h hpos.ne'
    exact norm_eq_zero.mp hc_zero
  intro hfd
  haveI := hfd
  exact galerkin_H1U0_dual_infinite G (FiniteDimensional.of_injective _ hinj)

/-- `u'approx` is `MemLp 2` on `[0,T]`, from the square integrability of the coefficient
derivatives (`GalerkinRegular.derivMemLp`).  Named so `u'approxLift_coeFn` can reference the exact
`toLp`. -/
lemma u'approx_memLp (G : GalerkinBasis d U hU) (T : ℝ) {m : ℕ}
    (dCoeffs : Fin m → ℝ → ℝ) (hreg : GalerkinRegular T dCoeffs) :
    MemLp (fun t => u'approx G dCoeffs t) 2 (volume.restrict (Set.Icc (0:ℝ) T)) := by
  unfold u'approx
  exact memLp_finsetSum _ (fun k _ => (hreg.derivMemLp k).smul_const (G.w (k : ℕ)))

/-- The `u'approxLift` coerces to the pointwise Gelfand image `t ↦ H1U0_inclusion_Hinv (u'ₘ t)`. -/
lemma u'approxLift_coeFn (G : GalerkinBasis d U hU) (T : ℝ) {m : ℕ}
    (dCoeffs : Fin m → ℝ → ℝ) (hreg : GalerkinRegular T dCoeffs) :
    (u'approxLift G T dCoeffs hreg)
      =ᵐ[volume.restrict (Set.Icc (0:ℝ) T)]
      fun t => H1U0_inclusion_Hinv (u'approx G dCoeffs t) := by
  unfold u'approxLift
  dsimp only
  refine (ContinuousLinearMap.coeFn_compLp' H1U0_inclusion_Hinv _).trans ?_
  filter_upwards [MemLp.coeFn_toLp (u'approx_memLp G T dCoeffs hreg)] with t ht
  exact congrArg (fun x => H1U0_inclusion_Hinv x) ht

/-- `‖u'approxLift‖²_{L²(0,T;H⁻¹)} = ∫₀ᵀ hinvNormOfH1(u'ₘ(t))²` - the identity E2 bounds. -/
lemma u'approxLift_norm_sq (G : GalerkinBasis d U hU) (T : ℝ) {m : ℕ}
    (dCoeffs : Fin m → ℝ → ℝ) (hreg : GalerkinRegular T dCoeffs) :
    ‖u'approxLift G T dCoeffs hreg‖ ^ 2
      = ∫ t in Set.Icc (0:ℝ) T, hinvNormOfH1 (u'approx G dCoeffs t) ^ 2 := by
  rw [L2TH10U_dual_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [u'approxLift_coeFn G T dCoeffs hreg] with t ht
  rw [ht, hinv_incl_norm]

/-- u'approx = weak derivative of u -/
lemma galerkin_approx_isWeakTimeDeriv (G : GalerkinBasis d U hU) (T : ℝ) (hT : 0 ≤ T) {m : ℕ}
    (dCoeffs : Fin m → ℝ → ℝ) (hreg : GalerkinRegular T dCoeffs) :
    IsWeakTimeDeriv T (uapproxLift G T dCoeffs hreg.cont)
      (u'approxLift G T dCoeffs hreg) := by
  intro v φ hφ
  obtain ⟨hφC1, hφsupp, hφsub⟩ := hφ
  set A : ℝ → ℝ := fun t => ∑ k : Fin m,
    dCoeffs k t * inner ℝ (WkpU.toLp (G.w (k : ℕ)).val) (WkpU.toLp v.val) with hA
  set B : ℝ → ℝ := fun t => ∑ k : Fin m,
    deriv (dCoeffs k) t * inner ℝ (WkpU.toLp (G.w (k : ℕ)).val) (WkpU.toLp v.val) with hB
  -- The two pairings against `v` are `A` and `B`.
  have ha : ∀ t, inner ℝ (WkpU.toLp (uapprox G dCoeffs t).val) (WkpU.toLp v.val) = A t :=
    fun t => by
      show inner ℝ (WkpU.toLp (uapprox G dCoeffs t).val) (WkpU.toLp v.val)
        = ∑ k : Fin m, dCoeffs k t * inner ℝ (WkpU.toLp (G.w (k : ℕ)).val) (WkpU.toLp v.val)
      unfold uapprox; rw [galerkin_combo_toLp, sum_inner]
      exact Finset.sum_congr rfl (fun k _ => by rw [real_inner_smul_left])
  have hb : ∀ t, inner ℝ (WkpU.toLp (u'approx G dCoeffs t).val) (WkpU.toLp v.val) = B t :=
    fun t => by
      show inner ℝ (WkpU.toLp (u'approx G dCoeffs t).val) (WkpU.toLp v.val)
        = ∑ k : Fin m, deriv (dCoeffs k) t *
            inner ℝ (WkpU.toLp (G.w (k : ℕ)).val) (WkpU.toLp v.val)
      unfold u'approx; rw [galerkin_combo_toLp, sum_inner]
      exact Finset.sum_congr rfl (fun k _ => by rw [real_inner_smul_left])
  -- `A` is absolutely continuous with `deriv A = B` a.e. - the `C¹`-free replacement for
  -- "`A` is `C¹` with `A' = B`".
  have hAeq : A = ∑ k : Fin m,
      (fun z => dCoeffs k z * inner ℝ (WkpU.toLp (G.w (k : ℕ)).val) (WkpU.toLp v.val)) := by
    funext y; simp only [hA, Finset.sum_apply]
  have hAac : AbsolutelyContinuousOnInterval A 0 T := by
    rw [hA]
    exact AbsolutelyContinuousOnInterval.sum Finset.univ (fun k _ =>
      ((hreg.ac k).const_mul _).congr_of_eqOn (fun t _ => mul_comm _ _))
  have hAaeD : ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) T)), deriv A t = B t := by
    filter_upwards [hreg.ae_differentiableAt hT] with t hdt
    have hd : HasDerivAt A (B t) t := by
      rw [hAeq]
      exact HasDerivAt.sum (fun k _ => ((hdt k).hasDerivAt).mul_const _)
    exact hd.deriv
  -- `φ` vanishes at the endpoints (outside `Ioo 0 T`, hence outside `tsupport`).
  have hφ0 : φ 0 = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => absurd (hφsub h).1 (lt_irrefl 0))
  have hφT : φ T = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => absurd (hφsub h).2 (lt_irrefl T))
  -- Rewrite both integrals to the scalar `A`, `B`.
  have hLHS : (∫ t in Set.Icc (0:ℝ) T, deriv φ t *
        ((H1U0_inclusion_Hinv ((uapproxLift G T dCoeffs hreg.cont) t)) v))
      = ∫ t in Set.Icc (0:ℝ) T, deriv φ t * A t := by
    refine integral_congr_ae ?_
    filter_upwards [uapproxLift_coeFn G T dCoeffs hreg.cont] with t ht
    rw [ht, H1U0_inclusion_Hinv_apply, ha t]
  have hRHS : (∫ t in Set.Icc (0:ℝ) T, φ t * ((u'approxLift G T dCoeffs hreg t) v))
      = ∫ t in Set.Icc (0:ℝ) T, φ t * B t := by
    refine integral_congr_ae ?_
    filter_upwards [u'approxLift_coeFn G T dCoeffs hreg] with t ht
    rw [ht, H1U0_inclusion_Hinv_apply, hb t]
  rw [hLHS, hRHS]
  -- Scalar integration by parts on `[0,T]`.
  have hconv : ∀ g : ℝ → ℝ, (∫ t in Set.Icc (0:ℝ) T, g t) = ∫ t in (0:ℝ)..T, g t := fun g => by
    rw [intervalIntegral.integral_of_le hT, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hconv, hconv]
  -- **Integration by parts for absolutely continuous functions** (Mathlib), replacing the
  -- classical `C¹` version: `φ` is `C¹` hence absolutely continuous, and `A` is absolutely
  -- continuous by `hAac`.
  have hφac : AbsolutelyContinuousOnInterval φ 0 T := hφC1.absolutelyContinuousOnInterval 0 T
  have hibp := hφac.integral_mul_deriv_eq_deriv_mul hAac
  rw [hφ0, hφT] at hibp
  simp only [zero_mul, sub_zero, zero_sub] at hibp
  -- replace `deriv A` by `B` under the integral
  have hswap : (∫ t in (0:ℝ)..T, φ t * deriv A t) = ∫ t in (0:ℝ)..T, φ t * B t := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hAaeD]
      with t ht
    rw [ht]
  rw [hswap] at hibp
  linarith [hibp]


lemma gelfand_pairing_clm_apply {T : ℝ} (v : H1U0 d U hU)
    (g : Lp ℝ 2 (volume.restrict (Set.Icc (0:ℝ) T))) (gfun : ℝ → ℝ)
    (hg : g =ᵐ[volume.restrict (Set.Icc (0:ℝ) T)] gfun) (x : L2TH10U d U hU T) :
    ContinuousLinearMap.comp (innerSL ℝ g)
        (ContinuousLinearMap.compLpL 2 (volume.restrict (Set.Icc (0:ℝ) T))
          (H1U0_inclusion_Hinv v)) x
      = ∫ t in Set.Icc (0:ℝ) T, gfun t * ((H1U0_inclusion_Hinv (x t)) v) := by

  conv_lhs =>
    rw [ContinuousLinearMap.comp_apply]
    simp only [coe_innerSL_apply]
    rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg, ContinuousLinearMap.coeFn_compLpL (H1U0_inclusion_Hinv v) x]
    with t ht1 ht2

  exact Eq.trans (Real.inner_apply _ _)
    (congrArg₂ (· * ·) ht1 (Eq.trans ht2 (H1U0_inclusion_Hinv_comm v (x t))))


lemma isWeakTimeDeriv_of_weak_limits {T : ℝ}
    {Useq : ℕ → L2TH10U d U hU T} {Wseq : ℕ → L2TH10U_dual d U hU T}
    {u : L2TH10U d U hU T} {w : L2TH10U_dual d U hU T}
    (hpair : ∀ n, IsWeakTimeDeriv T (Useq n) (Wseq n))
    (hu : ∀ ψ : L2TH10U d U hU T,
      Tendsto (fun n => inner ℝ (Useq n) ψ) atTop (𝓝 (inner ℝ u ψ)))
    (hw : ∀ ψ : L2TH10U d U hU T,
      Tendsto (fun n => ∫ t in Set.Icc (0:ℝ) T, (Wseq n t) (ψ t)) atTop
        (𝓝 (∫ t in Set.Icc (0:ℝ) T, (w t) (ψ t)))) :
    IsWeakTimeDeriv T u w := by
  intro v φ hφ
  obtain ⟨hφ_C1, hφ_supp, hφ_sub⟩ := hφ
  -- (A) `deriv φ` as an `L²(0,T)` element and `Vφ := (t ↦ φ t • v)` as an `L²(0,T;H¹₀)` element.

  have hderiv_cont : Continuous (deriv φ) := ContDiff.continuous_deriv_one hφ_C1
  have hderiv_supp : HasCompactSupport (deriv φ) := HasCompactSupport.deriv hφ_supp
  have hVφ_cont : Continuous (fun t : ℝ => φ t • v) :=
    Continuous.smul (ContDiff.continuous hφ_C1) continuous_const
  have hVφ_supp : HasCompactSupport (fun t : ℝ => φ t • v) :=
    HasCompactSupport.comp_left (g := fun s : ℝ => s • v) hφ_supp (zero_smul ℝ v)
  have hderiv_mem : MemLp (deriv φ) 2 (volume.restrict (Set.Icc (0:ℝ) T)) :=
    Continuous.memLp_of_hasCompactSupport hderiv_cont hderiv_supp
  have hVφ_mem : MemLp (fun t : ℝ => φ t • v) 2 (volume.restrict (Set.Icc (0:ℝ) T)) :=
    Continuous.memLp_of_hasCompactSupport hVφ_cont hVφ_supp
  -- `let` (not `set`): `set` runs `kabstract` over the goal, which holds the deep
  -- `H1U0_inclusion_Hinv (u t) v` and is ruinously expensive to scan; `let` just binds.
  let φ'Lp : Lp ℝ 2 (volume.restrict (Set.Icc (0:ℝ) T)) := MemLp.toLp (deriv φ) hderiv_mem
  let Vφ : L2TH10U d U hU T := MemLp.toLp (fun t : ℝ => φ t • v) hVφ_mem
  have hφ'_ae : φ'Lp =ᵐ[volume.restrict (Set.Icc (0:ℝ) T)] deriv φ := MemLp.coeFn_toLp hderiv_mem
  have hVφ_ae : Vφ =ᵐ[volume.restrict (Set.Icc (0:ℝ) T)] fun t : ℝ => φ t • v :=
    MemLp.coeFn_toLp hVφ_mem
  -- (B) RHS rewrite: `∫ (W t)(Vφ t) = ∫ φ(t)·(W t v)`.
  have hVφ_rhs : ∀ (W : L2TH10U_dual d U hU T),
      (∫ t in Set.Icc (0:ℝ) T, (W t) (Vφ t))
        = ∫ t in Set.Icc (0:ℝ) T, φ t * ((W t) v) := by
    intro W
    refine integral_congr_ae ?_
    filter_upwards [hVφ_ae] with t ht
    rw [ht, map_smul, smul_eq_mul]
  -- (C) LHS functional bundled as a CLM via `compLpL`/`innerSL`.
  let Λ : L2TH10U d U hU T →L[ℝ] ℝ :=
    ContinuousLinearMap.comp (innerSL ℝ φ'Lp)
      (ContinuousLinearMap.compLpL 2 (volume.restrict (Set.Icc (0:ℝ) T))
        (H1U0_inclusion_Hinv v))
  have hΛ_eq : ∀ x : L2TH10U d U hU T,
      Λ x = ∫ t in Set.Icc (0:ℝ) T, deriv φ t * ((H1U0_inclusion_Hinv (x t)) v) := fun x =>
    gelfand_pairing_clm_apply v φ'Lp (deriv φ) hφ'_ae x
  -- (D) Per-`n` IBP identity, as an explicit term.
  have hkey : ∀ n, Λ (Useq n) = - ∫ t in Set.Icc (0:ℝ) T, (Wseq n t) (Vφ t) := fun n =>
    Eq.trans (hΛ_eq (Useq n))
      (Eq.trans (hpair n v φ ⟨hφ_C1, hφ_supp, hφ_sub⟩)
        (congrArg Neg.neg (Eq.symm (hVφ_rhs (Wseq n)))))
  -- (E) Identify limits via the abstract lemma, then assemble as an explicit term.
  have hΛu : Λ u = - ∫ t in Set.Icc (0:ℝ) T, (w t) (Vφ t) :=
    weak_limit_eq_of_clm Λ hu (Filter.Tendsto.neg (hw Vφ)) hkey
  exact Eq.trans (Eq.symm (hΛ_eq u)) (Eq.trans hΛu (congrArg Neg.neg (hVφ_rhs w)))


/-- Uniform norm bound for the lifted approximants in `L²(0,T;H¹₀)` - Theorem 2 packaged
behind one existential (T3 extraction, guide §17.4). -/
lemma uapproxLift_norm_bound
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ) (hT : 0 < T)
    {θ M : ℝ} (hθ : 0 < θ) (hMpos : 0 < M)
    (hP_para : ∀ t, (P t).IsUniformlyParabolic U θ)
    (hP_bdd : ∀ t, (P t).IsBounded M)
    (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U))
    (dCoeffsSeq : (m : ℕ) → Fin m → ℝ → ℝ)
    (h_galerkin : ∀ m, GalerkinODE G P T f g (dCoeffsSeq m))
    (hreg : ∀ m, GalerkinRegular T (dCoeffsSeq m)) :
    ∃ B : ℝ, ∀ m, ‖uapproxLift G T (dCoeffsSeq m) (hreg m).cont‖ ≤ B := by
  obtain ⟨C₂, hC₂nn, hC₂⟩ := galerkin_bound_H1_integral hθ hMpos G P T hT hP_para hP_bdd
  exact ⟨Real.sqrt (C₂ * (‖f‖ ^ 2 + ‖g‖ ^ 2)), fun m =>
    norm_le_sqrt_of_sq_le
      (by rw [uapproxLift_norm_sq]; exact hC₂ f g (dCoeffsSeq m) (hreg m) (h_galerkin m))⟩

/-- Uniform norm bound for the lifted derivative approximants in `L²(0,T;H⁻¹)`. -/
lemma u'approxLift_norm_bound
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ) (hT : 0 < T)
    {θ M : ℝ} (hθ : 0 < θ) (hMpos : 0 < M)
    (hP_para : ∀ t, (P t).IsUniformlyParabolic U θ)
    (hP_bdd : ∀ t, (P t).IsBounded M)
    (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U))
    (dCoeffsSeq : (m : ℕ) → Fin m → ℝ → ℝ)
    (h_galerkin : ∀ m, GalerkinODE G P T f g (dCoeffsSeq m))
    (hreg : ∀ m, GalerkinRegular T (dCoeffsSeq m)) :
    ∃ B : ℝ, ∀ m, ‖u'approxLift G T (dCoeffsSeq m) (hreg m)‖ ≤ B := by
  obtain ⟨C₃, hC₃nn, hC₃⟩ := galerkin_bound_Hinv_integral hθ hMpos G P T hT hP_para hP_bdd
  exact ⟨Real.sqrt (C₃ * (‖f‖ ^ 2 + ‖g‖ ^ 2)), fun m =>
    norm_le_sqrt_of_sq_le
      (by rw [u'approxLift_norm_sq]; exact hC₃ f g (dCoeffsSeq m) (hreg m) (h_galerkin m))⟩

set_option maxHeartbeats 400000 in
/-- **The core extraction** (Step 3): one subsequence along which both lifted sequences
converge weakly, in inner-product form - a single application of
`bounded_seq_weak_subseq_pair`.  The three statements below (`galerkin_uapprox_weak_subseq`,
`galerkin_uprime_weak_subseq`, `galerkin_seq_extract_limits`) are corollaries, so the
both-Bochner-space instantiation is paid exactly once (guide §17.4). -/
lemma galerkin_seq_extract_limits_inner
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ) (hT : 0 < T)
    {θ M : ℝ} (hθ : 0 < θ) (hMpos : 0 < M)
    (hP_para : ∀ t, (P t).IsUniformlyParabolic U θ)
    (hP_bdd : ∀ t, (P t).IsBounded M)
    (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U))
    (dCoeffsSeq : (m : ℕ) → Fin m → ℝ → ℝ)
    (h_galerkin : ∀ m, GalerkinODE G P T f g (dCoeffsSeq m))
    (hreg : ∀ m, GalerkinRegular T (dCoeffsSeq m)) :
    ∃ (subseq : ℕ → ℕ), StrictMono subseq ∧
    ∃ (u : L2TH10U d U hU T) (w : L2TH10U_dual d U hU T),
      (∀ ψ : L2TH10U d U hU T,
        Tendsto
          (fun k => inner ℝ
                      (uapproxLift G T (dCoeffsSeq (subseq k))
                        (hreg (subseq k)).cont) ψ)
          atTop
          (𝓝 (inner ℝ u ψ)))
      ∧
      (∀ φ : L2TH10U_dual d U hU T,
        Tendsto
          (fun k => inner ℝ (u'approxLift G T (dCoeffsSeq (subseq k)) (hreg (subseq k))) φ)
          atTop
          (𝓝 (inner ℝ w φ))) := by
  haveI := G.separableSpace_H1U0
  haveI := G.separableSpace_H1U0_dual
  obtain ⟨B₁, hbx⟩ := uapproxLift_norm_bound G P T hT hθ hMpos hP_para hP_bdd f g dCoeffsSeq h_galerkin hreg
  obtain ⟨B₂, hby⟩ := u'approxLift_norm_bound G P T hT hθ hMpos hP_para hP_bdd f g dCoeffsSeq h_galerkin hreg
  obtain ⟨s, hsmono, ⟨u, hu⟩, ⟨w, hw⟩⟩ :=
    bounded_seq_weak_subseq_pair (galerkin_L2TH10U_infinite G T hT)
      (galerkin_L2TH10U_dual_infinite G T hT) hbx hby
  exact ⟨s, hsmono, u, w, hu, hw⟩

/-- Extract weakly convergent subsequence using our HK lemma for um - now a projection of
`galerkin_seq_extract_limits_inner`. -/
lemma galerkin_uapprox_weak_subseq
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ) (hT : 0 < T)
    {θ M : ℝ} (hθ : 0 < θ) (hMpos : 0 < M)
    (hP_para : ∀ t, (P t).IsUniformlyParabolic U θ)
    (hP_bdd : ∀ t, (P t).IsBounded M)
    (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U))
    (dCoeffsSeq : (m : ℕ) → Fin m → ℝ → ℝ)
    (h_galerkin : ∀ m, GalerkinODE G P T f g (dCoeffsSeq m))
    (hreg : ∀ m, GalerkinRegular T (dCoeffsSeq m)) :
    ∃ (subseq : ℕ → ℕ), StrictMono subseq ∧
    ∃ (u : L2TH10U d U hU T),
      (∀ ψ : L2TH10U d U hU T,
        Tendsto
          (fun k => inner ℝ
                      (uapproxLift G T (dCoeffsSeq (subseq k))
                        (hreg (subseq k)).cont) ψ)
          atTop
          (𝓝 (inner ℝ u ψ))) := by
  obtain ⟨s, hsmono, u, w, h1, _⟩ :=
    galerkin_seq_extract_limits_inner G P T hT hθ hMpos hP_para hP_bdd f g dCoeffsSeq h_galerkin hreg
  exact ⟨s, hsmono, u, h1⟩

/-- same for u'm - now a projection of `galerkin_seq_extract_limits_inner`. -/
lemma galerkin_uprime_weak_subseq
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ) (hT : 0 < T)
    {θ M : ℝ} (hθ : 0 < θ) (hMpos : 0 < M)
    (hP_para : ∀ t, (P t).IsUniformlyParabolic U θ)
    (hP_bdd : ∀ t, (P t).IsBounded M)
    (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U))
    (dCoeffsSeq : (m : ℕ) → Fin m → ℝ → ℝ)
    (h_galerkin : ∀ m, GalerkinODE G P T f g (dCoeffsSeq m))
    (hreg : ∀ m, GalerkinRegular T (dCoeffsSeq m)) :
    ∃ (subseq : ℕ → ℕ), StrictMono subseq ∧
    ∃ (w : L2TH10U_dual d U hU T),
      (∀ φ : L2TH10U_dual d U hU T,
        Tendsto
          (fun k => inner ℝ (u'approxLift G T (dCoeffsSeq (subseq k)) (hreg (subseq k))) φ)
          atTop
          (𝓝 (inner ℝ w φ))) := by
  obtain ⟨s, hsmono, u, w, _, h2⟩ :=
    galerkin_seq_extract_limits_inner G P T hT hθ hMpos hP_para hP_bdd f g dCoeffsSeq h_galerkin hreg
  exact ⟨s, hsmono, w, h2⟩

/-- Disgusting gelfand bridge and full extraction here -/
lemma gelfand_bridge {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}
    (v : L2TH10U d U hU T) :
    ∃ φ : L2TH10U_dual d U hU T, ∀ F : L2TH10U_dual d U hU T,
      (inner ℝ F φ : ℝ) = ∫ t in Set.Icc (0:ℝ) T, (F t) (v t) := by
  refine ⟨(HkU0_riesz.toLinearIsometry.toContinuousLinearMap).compLp v, ?_⟩
  intro F
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLp'
    (HkU0_riesz.toLinearIsometry.toContinuousLinearMap) v] with t ht
  rw [ht]
  exact dual_inner_riesz (F t) (v t)

set_option maxHeartbeats 400000 in
lemma galerkin_seq_extract_limits
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ) (hT : 0 < T)
    {θ M : ℝ} (hθ : 0 < θ) (hMpos : 0 < M)
    (hP_para : ∀ t, (P t).IsUniformlyParabolic U θ)
    (hP_bdd : ∀ t, (P t).IsBounded M)
    (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U))
    (dCoeffsSeq : (m : ℕ) → Fin m → ℝ → ℝ)
    (h_galerkin : ∀ m, GalerkinODE G P T f g (dCoeffsSeq m))
    (hreg : ∀ m, GalerkinRegular T (dCoeffsSeq m)) :
    ∃ (subseq : ℕ → ℕ), StrictMono subseq ∧
    ∃ (u : L2TH10U d U hU T) (w : L2TH10U_dual d U hU T),
      -- u_m → u weakly in L²(0,T; H¹₀): Hilbert weak convergence
      (∀ ψ : L2TH10U d U hU T,
        Tendsto
          (fun k => inner ℝ
                      (uapproxLift G T (dCoeffsSeq (subseq k))
                        (hreg (subseq k)).cont) ψ)
          atTop
          (𝓝 (inner ℝ u ψ)))
      ∧
      -- u'_m → w weakly in L²(0,T; H⁻¹): Gelfand-triple pairing against L²H¹₀
      (∀ v : L2TH10U d U hU T,
        Tendsto
          (fun k =>
            ∫ t in Set.Icc (0:ℝ) T,
              (u'approxLift G T (dCoeffsSeq (subseq k)) (hreg (subseq k)) t) (v t))
          atTop
          (𝓝 (∫ t in Set.Icc (0:ℝ) T, (w t) (v t)))) := by
  obtain ⟨s, hsmono, u, w, h1, h2⟩ :=
    galerkin_seq_extract_limits_inner G P T hT hθ hMpos hP_para hP_bdd f g dCoeffsSeq h_galerkin hreg
  refine ⟨s, hsmono, u, w, h1, ?_⟩
  -- Convert the dual weak limit into the Gelfand pairing via the Riesz bridge.
  intro v
  obtain ⟨φ, hφ⟩ := gelfand_bridge v
  have hc := h2 φ
  simp only [hφ] at hc
  exact hc


/-- The `L²`-orthogonal projection fixes each basis vector: `galerkinProj G m (wₖ) = wₖ` for
`k : Fin m` (the `wⱼ` are `L²`-orthonormal). -/
lemma galerkinProj_basis (G : GalerkinBasis d U hU) {m : ℕ} (k : Fin m) :
    galerkinProj G m (G.w (k : ℕ)) = G.w (k : ℕ) := by
  have hcoef : ∀ j : Fin m,
      (inner ℝ (WkpU.toLp (G.w (k : ℕ)).val) (WkpU.toLp (G.w (j : ℕ)).val) : ℝ)
        = if (k : ℕ) = (j : ℕ) then 1 else 0 :=
    fun j => orthonormal_iff_ite.mp G.orthonormal_L2 (k : ℕ) (j : ℕ)
  unfold galerkinProj
  rw [Finset.sum_eq_single k
    (fun j _ hjk => by
      rw [hcoef j,
        if_neg (show ¬((k : ℕ) = (j : ℕ)) from fun h => hjk (Fin.val_injective h).symm),
        zero_smul])
    (fun hk => absurd (Finset.mem_univ k) hk)]
  rw [hcoef k, if_pos rfl, one_smul]

/-- Galerkin identity for basis functions (pairing form).For a solution of the finite
Galerkin ODE, the `L²`-pairing of `u'ₘ` against a basis vector `wₖ` (`k < m`) plus the bilinear
form recovers the forcing, a.e. in `t`. -/
lemma galerkin_basis_identity
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ) {M : ℝ}
    (hP_bdd : ∀ t, (P t).IsBounded M)
    (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U))
    {m : ℕ} (dCoeffs : Fin m → ℝ → ℝ) (hODE : GalerkinODE G P T f g dCoeffs) (k : Fin m) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) T)),
      inner ℝ (WkpU.toLp (u'approx G dCoeffs t).val) (WkpU.toLp (G.w (k : ℕ)).val)
        + parabilinform (P t) (uapprox G dCoeffs t) (G.w (k : ℕ))
        = inner ℝ (f t) (WkpU.toLp (G.w (k : ℕ)).val) := by
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) T)), ∀ j : Fin m,
      deriv (dCoeffs j) t
        + ∑ i : Fin m, dCoeffs i t * parabilinform (P t) (G.w (i : ℕ)) (G.w (j : ℕ))
        = inner ℝ (f t) (WkpU.toLp (G.w (j : ℕ)).val) :=
    ae_all_iff.2 hODE.1
  filter_upwards [hae] with t ht
  have hp := galerkin_uprime_pairing G (P t) (hP_bdd t) dCoeffs t (f t) ht (G.w (k : ℕ))
  rw [galerkinProj_basis G k] at hp
  linarith [hp]

/-- The bilinear form `parabilinform (P)(u) ·`, as a **continuous linear functional** on `H¹₀`
in its second argument (linear by `parabilinform_add_right`/`_smul_right`, bounded by
`parabilinform_bound`).  Used to build the defect functional in the density argument. -/
noncomputable def parabilinform_clm {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (P : ParabolicCoeffs d) {M : ℝ} (hP_bdd : P.IsBounded M) (u : H1U0 d U hU) :
    H1U0 d U hU →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v => parabilinform P u v
      map_add' := parabilinform_add_right (P := P) hP_bdd u
      map_smul' := fun k v => by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact parabilinform_smul_right (P := P) k u v }
    (M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖u‖)
    (fun v => by
      rw [Real.norm_eq_abs]
      exact parabilinform_bound (P := P) M hP_bdd u v)

@[simp] lemma parabilinform_clm_apply {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (P : ParabolicCoeffs d) {M : ℝ} (hP_bdd : P.IsBounded M) (u v : H1U0 d U hU) :
    parabilinform_clm P hP_bdd u v = parabilinform P u v := rfl

/-- Density extension If the weak identity holds
against every Galerkin basis function `wₖ` (a.e. in `t`), then it holds against *every* `v ∈ H¹₀`:
for a.e.  -/
lemma weaksol_of_basis
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ) {M : ℝ}
    (hP_bdd : ∀ t, (P t).IsBounded M)
    (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U))
    (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T)
    (hbasis : ∀ k : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) T)),
      (u' t) (G.w k) + parabilinform (P t) (u t) (G.w k)
        = inner ℝ (f t) (WkpU.toLp (G.w k).val)) :
    ∀ (v : H1U0 d U hU), ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) T)),
      (u' t) v + parabilinform (P t) (u t) v = inner ℝ (f t) (WkpU.toLp v.val) := by
  intro v
  filter_upwards [ae_all_iff.2 hbasis] with t ht
  -- Defect functional `Λ = u'(t) + B(t)[u(t),·] − L2ToHinvCLM (f t)`.
  let Λ : H1U0 d U hU →L[ℝ] ℝ :=
    (u' t) + parabilinform_clm (P t) (hP_bdd t) (u t) - L2ToHinvCLM (f t)
  have hΛ : Λ = (u' t) + parabilinform_clm (P t) (hP_bdd t) (u t) - L2ToHinvCLM (f t) := rfl
  have hΛapply : ∀ x : H1U0 d U hU,
      Λ x = (u' t) x + parabilinform (P t) (u t) x - inner ℝ (f t) (WkpU.toLp x.val) := by
    intro x
    rw [hΛ]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      parabilinform_clm_apply, L2ToHinvCLM_apply]
  -- `Λ` vanishes on every basis vector, hence on `span (range w) ≤ ker Λ`.
  have hker : Submodule.span ℝ (Set.range G.w)
      ≤ LinearMap.ker (Λ : H1U0 d U hU →ₗ[ℝ] ℝ) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    rw [hΛapply]
    linarith [ht k]
  -- `ker Λ` is closed, so it contains the closure of the span, which is `⊤`.
  have htop : (Submodule.span ℝ (Set.range G.w)).topologicalClosure
      ≤ LinearMap.ker (Λ : H1U0 d U hU →ₗ[ℝ] ℝ) :=
    Submodule.topologicalClosure_minimal (Submodule.span ℝ (Set.range G.w)) hker
      (ContinuousLinearMap.isClosed_ker Λ)
  rw [G.dense_H1] at htop
  have hv : Λ v = 0 := by
    have hmem : v ∈ LinearMap.ker (Λ : H1U0 d U hU →ₗ[ℝ] ℝ) := htop Submodule.mem_top
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem
    exact hmem
  rw [hΛapply] at hv
  linarith [hv]

/-- Under the `L^∞`-coefficient (measurability) hypothesis, `t ↦ φ(t)·B(t)[z(t),w₀]` is integrable
on `[0,T]`: `φ` is bounded and `B(t)[z(t),w₀]` is dominated by the `L¹` function `‖z(t)‖`
(Bochner integrability of an `L²` element on a finite measure). -/
lemma parabilinform_time_integrable {T M : ℝ}
    (P : ℝ → ParabolicCoeffs d) (hP_bdd : ∀ t, (P t).IsBounded M)
    (z : L2TH10U d U hU T) (w0 : H1U0 d U hU) (φ : ℝ → ℝ)
    (hφm : Measurable φ) (C : ℝ) (hφb : ∀ t, |φ t| ≤ C)
    (hmeas : AEStronglyMeasurable (fun t => parabilinform (P t) (z t) w0)
      (volume.restrict (Set.Icc (0:ℝ) T))) :
    IntegrableOn (fun t => φ t * parabilinform (P t) (z t) w0) (Set.Icc (0:ℝ) T) := by
  have hz_int : Integrable (fun t => ‖z t‖) (volume.restrict (Set.Icc (0:ℝ) T)) :=
    ((MeasureTheory.Lp.memLp z).integrable (by norm_num)).norm
  have hg_int : Integrable (fun t => parabilinform (P t) (z t) w0)
      (volume.restrict (Set.Icc (0:ℝ) T)) := by
    refine Integrable.mono' (hz_int.const_mul (M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖w0‖)) hmeas ?_
    filter_upwards with t
    rw [Real.norm_eq_abs]
    calc |parabilinform (P t) (z t) w0|
        ≤ M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖z t‖ * ‖w0‖ :=
          parabilinform_bound (P := P t) M (hP_bdd t) (z t) w0
      _ = M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖w0‖ * ‖z t‖ := by ring
  refine Integrable.mono' (hg_int.norm.const_mul C)
    (hφm.aestronglyMeasurable.mul hg_int.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hφb t) (abs_nonneg _)

/-- Combined weak limit of the tested Galerkin terms.For a fixed basis index  and a
bounded test function, we get bilinear form weak limit -/
lemma galerkin_bilinear_weak_limit
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ) {M : ℝ}
    (hP_bdd : ∀ t, (P t).IsBounded M)
    (hP_tmeas : ∀ (z : L2TH10U d U hU T) (w0 : H1U0 d U hU),
      AEStronglyMeasurable (fun t => parabilinform (P t) (z t) w0)
        (volume.restrict (Set.Icc (0:ℝ) T)))
    (hP_riesz : ∀ (φ : ℝ → ℝ) (w0 : H1U0 d U hU),
      ∃ R : L2TH10U d U hU T, ∀ (z : L2TH10U d U hU T),
        (∫ t in Set.Icc (0:ℝ) T, φ t * parabilinform (P t) (z t) w0) = inner ℝ z R)
    (f : L2TL2 d U T)
    (dCoeffsSeq : (m : ℕ) → Fin m → ℝ → ℝ) (hreg : ∀ m, GalerkinRegular T (dCoeffsSeq m))
    (subseq : ℕ → ℕ) (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T)
    (hconv_u : ∀ ψ : L2TH10U d U hU T,
      Tendsto (fun j => inner ℝ (uapproxLift G T (dCoeffsSeq (subseq j))
        (hreg (subseq j)).cont) ψ) atTop (𝓝 (inner ℝ u ψ)))
    (hconv_u' : ∀ v : L2TH10U d U hU T,
      Tendsto (fun j => ∫ t in Set.Icc (0:ℝ) T,
        (u'approxLift G T (dCoeffsSeq (subseq j)) (hreg (subseq j)) t) (v t)) atTop
        (𝓝 (∫ t in Set.Icc (0:ℝ) T, (u' t) (v t))))
    (k : ℕ) (φ : ℝ → ℝ) (hφcont : Continuous φ) (hφm : Measurable φ)
    (Cφ : ℝ) (hCφ : ∀ t, |φ t| ≤ Cφ) :
    Tendsto (fun j => ∫ t in Set.Icc (0:ℝ) T,
        φ t * (inner ℝ (WkpU.toLp (u'approx G (dCoeffsSeq (subseq j)) t).val)
                  (WkpU.toLp (G.w k).val)
                + parabilinform (P t) (uapprox G (dCoeffsSeq (subseq j)) t) (G.w k)))
      atTop (𝓝 (∫ t in Set.Icc (0:ℝ) T,
        φ t * ((u' t) (G.w k) + parabilinform (P t) (u t) (G.w k)))) := by
  -- B-term limit via the Riesz representative `R` of the bilinear-form functional + `hconv_u`.
  obtain ⟨R, hR⟩ := hP_riesz φ (G.w k)
  have hBterm : Tendsto
      (fun j => ∫ t in Set.Icc (0:ℝ) T,
        φ t * parabilinform (P t) (uapprox G (dCoeffsSeq (subseq j)) t) (G.w k))
      atTop (𝓝 (∫ t in Set.Icc (0:ℝ) T, φ t * parabilinform (P t) (u t) (G.w k))) := by
    have heqj : ∀ j, (∫ t in Set.Icc (0:ℝ) T,
          φ t * parabilinform (P t) (uapprox G (dCoeffsSeq (subseq j)) t) (G.w k))
        = inner ℝ (uapproxLift G T (dCoeffsSeq (subseq j))
            (hreg (subseq j)).cont) R := by
      intro j
      rw [← hR (uapproxLift G T (dCoeffsSeq (subseq j))
            (hreg (subseq j)).cont)]
      refine integral_congr_ae ?_
      filter_upwards [uapproxLift_coeFn G T (dCoeffsSeq (subseq j))
        (hreg (subseq j)).cont] with t ht
      rw [ht]
    simp only [heqj, hR u]
    exact hconv_u R
  -- u'-term limit (test `hconv_u'` against the L²-lift of `t ↦ φ(t)·wₖ`).
  have hu'term : Tendsto
      (fun j => ∫ t in Set.Icc (0:ℝ) T,
        φ t * inner ℝ (WkpU.toLp (u'approx G (dCoeffsSeq (subseq j)) t).val)
          (WkpU.toLp (G.w k).val))
      atTop (𝓝 (∫ t in Set.Icc (0:ℝ) T, φ t * (u' t) (G.w k))) := by
    haveI : SecondCountableTopologyEither ℝ (H1U0 d U hU) := ⟨Or.inl inferInstance⟩
    have hVmem : MemLp (fun t => φ t • G.w k) 2 (volume.restrict (Set.Icc (0:ℝ) T)) := by
      refine MemLp.of_bound (hφcont.smul continuous_const).aestronglyMeasurable
        (Cφ * ‖G.w k‖) ?_
      filter_upwards with t
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hCφ t) (norm_nonneg _)
    let V : L2TH10U d U hU T := hVmem.toLp _
    have hVcoe : ⇑V =ᵐ[volume.restrict (Set.Icc (0:ℝ) T)] fun t => φ t • G.w k :=
      MemLp.coeFn_toLp _
    have hrhs : (∫ t in Set.Icc (0:ℝ) T, (u' t) (V t))
        = ∫ t in Set.Icc (0:ℝ) T, φ t * (u' t) (G.w k) := by
      refine integral_congr_ae ?_
      filter_upwards [hVcoe] with t hVt
      rw [hVt, map_smul, smul_eq_mul]
    have hlhs : ∀ j, (∫ t in Set.Icc (0:ℝ) T,
          (u'approxLift G T (dCoeffsSeq (subseq j)) (hreg (subseq j)) t) (V t))
        = ∫ t in Set.Icc (0:ℝ) T,
          φ t * inner ℝ (WkpU.toLp (u'approx G (dCoeffsSeq (subseq j)) t).val)
            (WkpU.toLp (G.w k).val) := by
      intro j
      refine integral_congr_ae ?_
      filter_upwards [hVcoe, u'approxLift_coeFn G T (dCoeffsSeq (subseq j))
        (hreg (subseq j))] with t hVt hLt
      rw [hVt, map_smul, hLt, H1U0_inclusion_Hinv_apply, smul_eq_mul]
    rw [← hrhs]
    simp only [← hlhs]
    exact hconv_u' V
  -- Split `∫ φ·(A + B)` and add the two limits.
  have hφA_int : ∀ j, IntegrableOn
      (fun t => φ t * inner ℝ (WkpU.toLp (u'approx G (dCoeffsSeq (subseq j)) t).val)
        (WkpU.toLp (G.w k).val)) (Set.Icc (0:ℝ) T) := by
    intro j
    have huj : Integrable (fun t => (u'approxLift G T (dCoeffsSeq (subseq j))
        (hreg (subseq j)) t) (G.w k)) (volume.restrict (Set.Icc (0:ℝ) T)) :=
      ((MeasureTheory.Lp.memLp (u'approxLift G T (dCoeffsSeq (subseq j))
        (hreg (subseq j)))).integrable (by norm_num)).apply_continuousLinearMap (G.w k)
    refine (dominated_time_integrable φ
      (fun t => (u'approxLift G T (dCoeffsSeq (subseq j)) (hreg (subseq j)) t) (G.w k))
      (fun t => ‖(u'approxLift G T (dCoeffsSeq (subseq j)) (hreg (subseq j)) t) (G.w k)‖)
      Cφ hφm hCφ huj.aestronglyMeasurable huj.norm
      (ae_of_all _ (fun t => le_of_eq (Real.norm_eq_abs _).symm))).congr ?_
    filter_upwards [u'approxLift_coeFn G T (dCoeffsSeq (subseq j))
      (hreg (subseq j))] with t ht
    rw [ht, H1U0_inclusion_Hinv_apply]
  have hφB_int : ∀ j, IntegrableOn
      (fun t => φ t * parabilinform (P t) (uapprox G (dCoeffsSeq (subseq j)) t) (G.w k))
      (Set.Icc (0:ℝ) T) := by
    intro j
    refine (parabilinform_time_integrable P hP_bdd
      (uapproxLift G T (dCoeffsSeq (subseq j)) (hreg (subseq j)).cont)
      (G.w k) φ hφm Cφ hCφ
      (hP_tmeas (uapproxLift G T (dCoeffsSeq (subseq j))
        (hreg (subseq j)).cont) (G.w k))).congr ?_
    filter_upwards [uapproxLift_coeFn G T (dCoeffsSeq (subseq j))
      (hreg (subseq j)).cont] with t ht
    rw [ht]
  have hφu'_int : IntegrableOn (fun t => φ t * (u' t) (G.w k)) (Set.Icc (0:ℝ) T) := by
    have hui : Integrable (fun t => (u' t) (G.w k)) (volume.restrict (Set.Icc (0:ℝ) T)) :=
      ((MeasureTheory.Lp.memLp u').integrable (by norm_num)).apply_continuousLinearMap (G.w k)
    exact dominated_time_integrable φ (fun t => (u' t) (G.w k))
      (fun t => ‖(u' t) (G.w k)‖) Cφ hφm hCφ hui.aestronglyMeasurable hui.norm
      (ae_of_all _ (fun t => le_of_eq (Real.norm_eq_abs _).symm))
  have hφBu_int : IntegrableOn
      (fun t => φ t * parabilinform (P t) (u t) (G.w k)) (Set.Icc (0:ℝ) T) :=
    parabilinform_time_integrable P hP_bdd u (G.w k) φ hφm Cφ hCφ (hP_tmeas u (G.w k))
  have hLsplit : (fun j => ∫ t in Set.Icc (0:ℝ) T,
        φ t * (inner ℝ (WkpU.toLp (u'approx G (dCoeffsSeq (subseq j)) t).val)
                  (WkpU.toLp (G.w k).val)
                + parabilinform (P t) (uapprox G (dCoeffsSeq (subseq j)) t) (G.w k)))
      = fun j => (∫ t in Set.Icc (0:ℝ) T,
            φ t * inner ℝ (WkpU.toLp (u'approx G (dCoeffsSeq (subseq j)) t).val)
              (WkpU.toLp (G.w k).val))
          + ∫ t in Set.Icc (0:ℝ) T,
              φ t * parabilinform (P t) (uapprox G (dCoeffsSeq (subseq j)) t) (G.w k) := by
    funext j
    rw [← integral_add (hφA_int j) (hφB_int j)]
    exact integral_congr_ae (ae_of_all _ (fun t => by ring))
  have htarget : (∫ t in Set.Icc (0:ℝ) T,
        φ t * ((u' t) (G.w k) + parabilinform (P t) (u t) (G.w k)))
      = (∫ t in Set.Icc (0:ℝ) T, φ t * (u' t) (G.w k))
        + ∫ t in Set.Icc (0:ℝ) T, φ t * parabilinform (P t) (u t) (G.w k) := by
    rw [← integral_add hφu'_int hφBu_int]
    exact integral_congr_ae (ae_of_all _ (fun t => by ring))
  rw [hLsplit, htarget]
  exact hu'term.add hBterm


/-- Integrability on `[0,T]` of the basis-tested defect
`t ↦ ⟨u'(t),wₖ⟩ + B(t)[u(t),wₖ] − ⟨f(t),wₖ⟩` - each term dominated by an `L¹` majorant
(T3 extraction from `galerkin_weaklimit_basis`, guide §17.4). -/
lemma galerkin_defect_integrable
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ) {M : ℝ}
    (hP_bdd : ∀ t, (P t).IsBounded M)
    (hP_tmeas : ∀ (z : L2TH10U d U hU T) (w0 : H1U0 d U hU),
      AEStronglyMeasurable (fun t => parabilinform (P t) (z t) w0)
        (volume.restrict (Set.Icc (0:ℝ) T)))
    (f : L2TL2 d U T) (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T) (k : ℕ) :
    Integrable (fun t => (u' t) (G.w k) + parabilinform (P t) (u t) (G.w k)
        - inner ℝ (f t) (WkpU.toLp (G.w k).val)) (volume.restrict (Set.Icc (0:ℝ) T)) := by
  have hui : Integrable (fun t => (u' t) (G.w k)) (volume.restrict (Set.Icc (0:ℝ) T)) :=
    ((MeasureTheory.Lp.memLp u').integrable (by norm_num)).apply_continuousLinearMap (G.w k)
  have hBu : Integrable (fun t => parabilinform (P t) (u t) (G.w k))
      (volume.restrict (Set.Icc (0:ℝ) T)) := by
    refine Integrable.mono'
      (((MeasureTheory.Lp.memLp u).integrable (by norm_num)).norm.const_mul
        (M * ((d:ℝ)^2 + (d:ℝ) + 1) * ‖G.w k‖)) (hP_tmeas u (G.w k)) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs]
    calc |parabilinform (P t) (u t) (G.w k)|
        ≤ M * ((d:ℝ)^2 + (d:ℝ) + 1) * ‖u t‖ * ‖G.w k‖ :=
          parabilinform_bound (P := P t) M (hP_bdd t) (u t) (G.w k)
      _ = M * ((d:ℝ)^2 + (d:ℝ) + 1) * ‖G.w k‖ * ‖u t‖ := by ring
  have hfi : Integrable (fun t => inner ℝ (f t) (WkpU.toLp (G.w k).val))
      (volume.restrict (Set.Icc (0:ℝ) T)) := by
    refine Integrable.mono'
      (((MeasureTheory.Lp.memLp f).integrable (by norm_num)).norm.mul_const
        ‖WkpU.toLp (G.w k).val‖)
      ((MeasureTheory.Lp.aestronglyMeasurable f).inner aestronglyMeasurable_const) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  exact (hui.add hBu).sub hfi

/-- Along the extracted subsequence, the tested integrated identity is **eventually exact**:
for `subseq j > k` the Galerkin identity holds against `wₖ`, so both integrals agree
(T3 extraction, guide §17.4). -/
lemma galerkin_tested_eventually_exact
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ) {M : ℝ}
    (hP_bdd : ∀ t, (P t).IsBounded M)
    (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U))
    (dCoeffsSeq : (m : ℕ) → Fin m → ℝ → ℝ)
    (h_galerkin : ∀ m, GalerkinODE G P T f g (dCoeffsSeq m))
    (subseq : ℕ → ℕ) (hmono : StrictMono subseq) (k : ℕ) (φ : ℝ → ℝ) :
    ∀ᶠ j in atTop,
      (∫ t in Set.Icc (0:ℝ) T,
        φ t * (inner ℝ (WkpU.toLp (u'approx G (dCoeffsSeq (subseq j)) t).val)
                  (WkpU.toLp (G.w k).val)
                + parabilinform (P t) (uapprox G (dCoeffsSeq (subseq j)) t) (G.w k)))
        = ∫ t in Set.Icc (0:ℝ) T, φ t * inner ℝ (f t) (WkpU.toLp (G.w k).val) := by
  rw [Filter.eventually_atTop]
  refine ⟨k + 1, fun j hj => ?_⟩
  have hjk : k < subseq j :=
    lt_of_lt_of_le (Nat.lt_of_succ_le hj) hmono.le_apply
  refine integral_congr_ae ?_
  filter_upwards [galerkin_basis_identity G P T hP_bdd f g (dCoeffsSeq (subseq j))
    (h_galerkin (subseq j)) ⟨k, hjk⟩] with t ht
  have ht' : inner ℝ (WkpU.toLp (u'approx G (dCoeffsSeq (subseq j)) t).val)
        (WkpU.toLp (G.w k).val)
      + parabilinform (P t) (uapprox G (dCoeffsSeq (subseq j)) t) (G.w k)
      = inner ℝ (f t) (WkpU.toLp (G.w k).val) := ht
  rw [ht']

/-- Splitting the tested defect integral into its two integrable halves
(T3 extraction, guide §17.4). -/
lemma galerkin_tested_defect_split
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ) {M : ℝ}
    (hP_bdd : ∀ t, (P t).IsBounded M)
    (hP_tmeas : ∀ (z : L2TH10U d U hU T) (w0 : H1U0 d U hU),
      AEStronglyMeasurable (fun t => parabilinform (P t) (z t) w0)
        (volume.restrict (Set.Icc (0:ℝ) T)))
    (f : L2TL2 d U T) (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T)
    (k : ℕ) (φ : ℝ → ℝ) (hφm : Measurable φ) (Cφ : ℝ) (hCφ : ∀ t, |φ t| ≤ Cφ) :
    ∫ t in Set.Icc (0:ℝ) T,
        φ t * ((u' t) (G.w k) + parabilinform (P t) (u t) (G.w k)
          - inner ℝ (f t) (WkpU.toLp (G.w k).val))
      = (∫ t in Set.Icc (0:ℝ) T,
          φ t * ((u' t) (G.w k) + parabilinform (P t) (u t) (G.w k)))
        - ∫ t in Set.Icc (0:ℝ) T, φ t * inner ℝ (f t) (WkpU.toLp (G.w k).val) := by
  have hui : Integrable (fun t => (u' t) (G.w k)) (volume.restrict (Set.Icc (0:ℝ) T)) :=
    ((MeasureTheory.Lp.memLp u').integrable (by norm_num)).apply_continuousLinearMap (G.w k)
  have h1 : IntegrableOn (fun t => φ t * (u' t) (G.w k)) (Set.Icc (0:ℝ) T) :=
    dominated_time_integrable φ (fun t => (u' t) (G.w k)) (fun t => ‖(u' t) (G.w k)‖)
      Cφ hφm hCφ hui.aestronglyMeasurable hui.norm
      (ae_of_all _ (fun t => le_of_eq (Real.norm_eq_abs _).symm))
  have h2 : IntegrableOn (fun t => φ t * parabilinform (P t) (u t) (G.w k))
      (Set.Icc (0:ℝ) T) :=
    parabilinform_time_integrable P hP_bdd u (G.w k) φ hφm Cφ hCφ (hP_tmeas u (G.w k))
  have hφX_int : IntegrableOn
      (fun t => φ t * ((u' t) (G.w k) + parabilinform (P t) (u t) (G.w k)))
      (Set.Icc (0:ℝ) T) :=
    (h1.add h2).congr (ae_of_all _ (fun t => by simp only [Pi.add_apply]; ring))
  have hφY_int : IntegrableOn
      (fun t => φ t * inner ℝ (f t) (WkpU.toLp (G.w k).val)) (Set.Icc (0:ℝ) T) :=
    dominated_time_integrable φ (fun t => inner ℝ (f t) (WkpU.toLp (G.w k).val))
      (fun t => ‖f t‖ * ‖WkpU.toLp (G.w k).val‖) Cφ hφm hCφ
      ((MeasureTheory.Lp.aestronglyMeasurable f).inner aestronglyMeasurable_const)
      ((((MeasureTheory.Lp.memLp f).integrable (by norm_num)).norm).mul_const _)
      (ae_of_all _ (fun t => abs_real_inner_le_norm _ _))
  rw [← integral_sub hφX_int hφY_int]
  exact integral_congr_ae (ae_of_all _ (fun t => by ring))

lemma galerkin_tested_defect_eq_zero
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ) {M : ℝ}
    (hP_bdd : ∀ t, (P t).IsBounded M)
    (hP_tmeas : ∀ (z : L2TH10U d U hU T) (w0 : H1U0 d U hU),
      AEStronglyMeasurable (fun t => parabilinform (P t) (z t) w0)
        (volume.restrict (Set.Icc (0:ℝ) T)))
    (hP_riesz : ∀ (φ : ℝ → ℝ) (w0 : H1U0 d U hU),
      ∃ R : L2TH10U d U hU T, ∀ (z : L2TH10U d U hU T),
        (∫ t in Set.Icc (0:ℝ) T, φ t * parabilinform (P t) (z t) w0) = inner ℝ z R)
    (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U))
    (dCoeffsSeq : (m : ℕ) → Fin m → ℝ → ℝ)
    (h_galerkin : ∀ m, GalerkinODE G P T f g (dCoeffsSeq m))
    (hreg : ∀ m, GalerkinRegular T (dCoeffsSeq m))
    (subseq : ℕ → ℕ) (hmono : StrictMono subseq)
    (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T)
    (hconv_u : ∀ ψ : L2TH10U d U hU T,
      Tendsto (fun j => inner ℝ (uapproxLift G T (dCoeffsSeq (subseq j))
        (hreg (subseq j)).cont) ψ) atTop (𝓝 (inner ℝ u ψ)))
    (hconv_u' : ∀ v : L2TH10U d U hU T,
      Tendsto (fun j => ∫ t in Set.Icc (0:ℝ) T,
        (u'approxLift G T (dCoeffsSeq (subseq j)) (hreg (subseq j)) t) (v t)) atTop
        (𝓝 (∫ t in Set.Icc (0:ℝ) T, (u' t) (v t))))
    (k : ℕ) (φ : ℝ → ℝ) (hφc : ContDiff ℝ 1 φ) (hφcs : HasCompactSupport φ) :
    ∫ t in Set.Icc (0:ℝ) T,
      φ t * ((u' t) (G.w k) + parabilinform (P t) (u t) (G.w k)
        - inner ℝ (f t) (WkpU.toLp (G.w k).val)) = 0 := by
  have hφcont : Continuous φ := hφc.continuous
  have hφm : Measurable φ := hφcont.measurable
  -- `φ` is bounded (continuous with compact support).
  obtain ⟨Cφ, hCφ⟩ : ∃ C : ℝ, ∀ t, |φ t| ≤ C := by
    obtain ⟨C, hC⟩ := (hφcs.image_of_continuousOn hφcont.abs.continuousOn).bddAbove
    refine ⟨max C 0, fun t => ?_⟩
    by_cases ht : t ∈ tsupport φ
    · exact le_trans (hC ⟨t, ht, rfl⟩) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]; exact le_max_right _ _
  -- Eventually-exact tested identity; both sides converge; limits are unique.
  have hev := galerkin_tested_eventually_exact G P T hP_bdd f g dCoeffsSeq h_galerkin
    subseq hmono k φ
  have hLC : Tendsto (fun j => ∫ t in Set.Icc (0:ℝ) T,
      φ t * (inner ℝ (WkpU.toLp (u'approx G (dCoeffsSeq (subseq j)) t).val)
                (WkpU.toLp (G.w k).val)
              + parabilinform (P t) (uapprox G (dCoeffsSeq (subseq j)) t) (G.w k))) atTop
      (𝓝 (∫ t in Set.Icc (0:ℝ) T, φ t * inner ℝ (f t) (WkpU.toLp (G.w k).val))) :=
    Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev) tendsto_const_nhds
  have hLlim := galerkin_bilinear_weak_limit G P T hP_bdd hP_tmeas hP_riesz f dCoeffsSeq
    hreg subseq u u' hconv_u hconv_u' k φ hφcont hφm Cφ hCφ
  have huniq := tendsto_nhds_unique hLC hLlim
  rw [galerkin_tested_defect_split G P T hP_bdd hP_tmeas f u u' k φ hφm Cφ hCφ, huniq,
    sub_self]


/-- force Galerkin operator A(x) = 0 a.e for w_k go to v -/
lemma galerkin_weaklimit_basis
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ) {M : ℝ}
    (hP_bdd : ∀ t, (P t).IsBounded M)
    (hP_tmeas : ∀ (z : L2TH10U d U hU T) (w0 : H1U0 d U hU),
      AEStronglyMeasurable (fun t => parabilinform (P t) (z t) w0)
        (volume.restrict (Set.Icc (0:ℝ) T)))
    (hP_riesz : ∀ (φ : ℝ → ℝ) (w0 : H1U0 d U hU),
      ∃ R : L2TH10U d U hU T, ∀ (z : L2TH10U d U hU T),
        (∫ t in Set.Icc (0:ℝ) T, φ t * parabilinform (P t) (z t) w0) = inner ℝ z R)
    (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U))
    (dCoeffsSeq : (m : ℕ) → Fin m → ℝ → ℝ)
    (h_galerkin : ∀ m, GalerkinODE G P T f g (dCoeffsSeq m))
    (hreg : ∀ m, GalerkinRegular T (dCoeffsSeq m))
    (subseq : ℕ → ℕ) (hmono : StrictMono subseq)
    (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T)
    (hconv_u : ∀ ψ : L2TH10U d U hU T,
      Tendsto (fun j => inner ℝ (uapproxLift G T (dCoeffsSeq (subseq j))
        (hreg (subseq j)).cont) ψ) atTop (𝓝 (inner ℝ u ψ)))
    (hconv_u' : ∀ v : L2TH10U d U hU T,
      Tendsto (fun j => ∫ t in Set.Icc (0:ℝ) T,
        (u'approxLift G T (dCoeffsSeq (subseq j)) (hreg (subseq j)) t) (v t)) atTop
        (𝓝 (∫ t in Set.Icc (0:ℝ) T, (u' t) (v t)))) :
    ∀ k : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) T)),
      (u' t) (G.w k) + parabilinform (P t) (u t) (G.w k)
        = inner ℝ (f t) (WkpU.toLp (G.w k).val) := by
  intro k
  have hD : ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) T)),
      (u' t) (G.w k) + parabilinform (P t) (u t) (G.w k)
        - inner ℝ (f t) (WkpU.toLp (G.w k).val) = 0 := by
    refine fundamental_lemma_cov _
      (galerkin_defect_integrable G P T hP_bdd hP_tmeas f u u' k) ?_
    intro φ hφc hφcs _
    exact galerkin_tested_defect_eq_zero G P T hP_bdd hP_tmeas hP_riesz f g dCoeffsSeq
      h_galerkin hreg subseq hmono u u' hconv_u hconv_u' k φ hφc hφcs
  filter_upwards [hD] with t ht
  linarith [ht]



