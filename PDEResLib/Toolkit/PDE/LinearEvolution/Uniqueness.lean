import PDEResLib.Toolkit.PDE.LinearEvolution.Duality.Projection

/-!
# Uniqueness of weak solutions in a weaker norm

A weak solution `u ∈ L²(0, T; W)` of `∂ₜ u + S u + B(t) u = F` is in general not regular enough
for the energy identity in the triple `(V, H)` in which it was constructed: its time derivative
need not be in `L²(0, T; V')`. Uniqueness is proved in a **weaker triple**

  `W ↪ V₋ ↪ H₋`,

(`PDEResLib.WeakerTriple`), in which the skew form is bounded on `V₋ × W`, quasi-skew on `W` in
the norm of `H₋`, and the Gårding form is bounded `W × V₋ → ℝ`, essentially bounded in time and
satisfies a Gårding inequality with respect to `(V₋, H₋)`. Then the difference `u` of two
solutions satisfies `u' = σ₋(·, u) − b₋(t; u, ·) ∈ L²(0, T; V₋')`, the Lions–Magenes energy
identity holds in `H₋`, and Grönwall's inequality gives `u = 0`
(`WeakerTriple.ae_eq_zero_of_isZeroDataSolution`).

The link with the original problem is a **representation of the weaker tests**: every `φ` in a
set `D ⊆ V₋` with dense span is represented by a test vector `ψ` of the original problem,
`⟪w, ψ⟫_H = ⟪w, φ⟫_{H₋}`, `σ(ψ, w) = σ₋(φ, w)`, `b(t; w, ψ) = b₋(t; w, φ)` for `w ∈ W`. (In the
model case, `H₋` is a space with a smaller weight and `ψ` is `φ` multiplied by the inverse of
the weight ratio.)

## Main results

* `WeakerTriple.ae_eq_zero_of_isZeroDataSolution`: the abstract uniqueness theorem.
* `LinearEvolutionData.ae_eq_of_isWeakSolution`: two weak solutions in `L²(0, T; W)` of a problem
  in `LinearEvolutionData` with the same data coincide.
* `ProjectedEvolutionData.ae_eq_of_isWeakSolution`: the same for an unbounded skew form.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace PDEResLib

open TimeDependent

/-- **A weaker triple** `W ↪ V₋ ↪ H₋` for uniqueness on `(0, T)`: injective inclusions
`W → V₋`, `V₋ → H₋` (the second with dense range), a bounded skew form `σ₋ : V₋ × W → ℝ`
(test slot first), quasi-skew, `|σ₋(w, w)| ≤ C_σ ‖w‖²_{H₋}` on `W`, and a Gårding form
`b₋(t) : W × V₋ → ℝ` (solution slot first), essentially bounded in time, with
`b₋(t; w, w) ≥ c ‖w‖²_{V₋} − a(t) ‖w‖²_{H₋}` on `W`, `c ≥ 0`, `0 ≤ a ∈ L¹(0, T)`. -/
structure WeakerTriple (W Vm Hm : Type*)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Vm] [NormedSpace ℝ Vm] [CompleteSpace Vm]
    [NormedAddCommGroup Hm] [InnerProductSpace ℝ Hm] [CompleteSpace Hm] (T : ℝ) where
  /-- The inclusion `W → V₋`. -/
  incW : W →L[ℝ] Vm
  /-- The inclusion `W → V₋` is injective. -/
  incW_injective : Function.Injective incW
  /-- The inclusion `V₋ → H₋`. -/
  inc : Vm →L[ℝ] Hm
  /-- The inclusion `V₋ → H₋` is injective. -/
  injective : Function.Injective inc
  /-- The inclusion `V₋ → H₋` has dense range. -/
  denseRange : DenseRange inc
  /-- The skew form `σ₋ : V₋ × W → ℝ` (test slot first). -/
  skewForm : Vm →L[ℝ] W →L[ℝ] ℝ
  /-- The constant `C_σ` in the quasi-skewness bound `|σ₋(w, w)| ≤ C_σ ‖w‖²_{H₋}`. -/
  skewConst : ℝ
  /-- The quasi-skewness constant is nonnegative. -/
  skewConst_nonneg : 0 ≤ skewConst
  /-- The form `σ₋` is quasi-skew. -/
  abs_skewForm_self_le : ∀ w, |skewForm (incW w) w| ≤ skewConst * ‖inc (incW w)‖ ^ 2
  /-- The Gårding form `b₋(t) : W × V₋ → ℝ` (solution slot first). -/
  gardingForm : ℝ → W →L[ℝ] Vm →L[ℝ] ℝ
  /-- The Gårding form is essentially bounded in time. -/
  memLp_gardingForm : MemLp gardingForm ∞ (volume.restrict (Ioo 0 T))
  /-- The coercivity constant `c ≥ 0` of the Gårding inequality. -/
  gardingConst : ℝ
  /-- The coercivity constant is nonnegative. -/
  gardingConst_nonneg : 0 ≤ gardingConst
  /-- The coefficient `a(t)` of the Gårding inequality. -/
  gardingCoeff : ℝ → ℝ
  /-- The coefficient `a` is integrable in time. -/
  integrableOn_gardingCoeff : IntegrableOn gardingCoeff (Ioo 0 T)
  /-- The coefficient `a` is nonnegative. -/
  gardingCoeff_nonneg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ gardingCoeff t
  /-- The Gårding inequality `b₋(t; w, w) ≥ c ‖w‖²_{V₋} − a(t) ‖w‖²_{H₋}`. -/
  garding : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ w : W,
    gardingConst * ‖incW w‖ ^ 2 - gardingCoeff t * ‖inc (incW w)‖ ^ 2 ≤
      gardingForm t w (incW w)

namespace WeakerTriple

variable {W Vm Hm : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Vm] [NormedSpace ℝ Vm] [CompleteSpace Vm]
  [NormedAddCommGroup Hm] [InnerProductSpace ℝ Hm] [CompleteSpace Hm] {T : ℝ}
  (R : WeakerTriple W Vm Hm T)

/-- The Gelfand triple `V₋ ⊂ H₋ ⊂ V₋'`. -/
def gelfand : GelfandTriple Vm Hm :=
  ⟨R.inc, R.injective, R.denseRange⟩

/-- The embedding of the Gelfand triple is `inc`. -/
@[simp]
theorem gelfand_ι : R.gelfand.ι = R.inc :=
  rfl

/-- The Gårding form is essentially bounded in time. -/
theorem exists_norm_gardingForm_le :
    ∃ M, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖R.gardingForm t‖ ≤ M := by
  have h := R.memLp_gardingForm.eLpNorm_lt_top
  rw [eLpNorm_exponent_top R.memLp_gardingForm.aestronglyMeasurable] at h
  refine ⟨(eLpNormEssSup R.gardingForm (volume.restrict (Ioo 0 T))).toReal, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := R.gardingForm) (μ := volume.restrict (Ioo 0 T))]
    with t ht
  calc ‖R.gardingForm t‖ = (‖R.gardingForm t‖ₑ).toReal := by simp
    _ ≤ _ := ENNReal.toReal_mono h.ne ht

/-- The **time derivative** of a solution with zero data, in `V₋'`:
`φ ↦ σ₋(φ, u(t)) − b₋(t; u(t), φ)`. -/
def timeDeriv (u : ℝ → W) (t : ℝ) : StrongDual ℝ Vm :=
  R.skewForm.flip (u t) - R.gardingForm t (u t)

/-- Evaluation of the time derivative. -/
theorem timeDeriv_apply (u : ℝ → W) (t : ℝ) (φ : Vm) :
    R.timeDeriv u t φ = R.skewForm φ (u t) - R.gardingForm t (u t) φ := by
  simp [timeDeriv]

/-- The time derivative of `u ∈ L²(0, T; W)` is in `L²(0, T; V₋')`. -/
theorem memLp_timeDeriv {u : ℝ → W} (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) :
    MemLp (R.timeDeriv u) 2 (volume.restrict (Ioo 0 T)) := by
  obtain ⟨M, hM⟩ := R.exists_norm_gardingForm_le
  have h2 : MemLp (fun t ↦ R.skewForm.flip (u t)) 2 (volume.restrict (Ioo 0 T)) :=
    R.skewForm.flip.comp_memLp' hu
  have h3 : MemLp (fun t ↦ R.gardingForm t (u t)) 2 (volume.restrict (Ioo 0 T)) := by
    refine MemLp.of_le_mul (F := W) hu (c := M)
      (Continuous.comp_aestronglyMeasurable₂ (g := fun (B : W →L[ℝ] Vm →L[ℝ] ℝ) (w : W) ↦ B w)
        (continuous_fst.clm_apply continuous_snd) R.memLp_gardingForm.aestronglyMeasurable
        hu.aestronglyMeasurable) ?_
    filter_upwards [hM] with t ht
    exact ((R.gardingForm t).le_opNorm _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  exact MemLp.sub (E := StrongDual ℝ Vm) h2 h3

/-- The weak form with zero data, tested with `η(t) φ`, in the form
`−∫₀ᵀ ⟪u, φ⟫_{H₋} η' = η(0) · 0 + ∫₀ᵀ ⟨u', φ⟩ η`. -/
private theorem integral_deriv_mul_eq {u : ℝ → W} (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    {φ : Vm} {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    (h : ∫ t in Ioo 0 T, (-(deriv η t * ⟪R.inc (R.incW (u t)), R.inc φ⟫) -
      η t * R.skewForm φ (u t) + η t * R.gardingForm t (u t) φ) = 0) :
    -∫ t in Ioo 0 T, R.gelfand.jι (R.incW (u t)) φ * deriv η t =
      η 0 * 0 + ∫ t in Ioo 0 T, R.timeDeriv u t φ * η t := by
  have hd : Continuous (deriv η) := (contDiff_one_iff_deriv.1 hη).2
  have hu' : MemLp (fun t ↦ R.incW (u t)) 2 (volume.restrict (Ioo 0 T)) := R.incW.comp_memLp' hu
  have hq : IntegrableOn (fun t ↦ R.gelfand.jι (R.incW (u t)) φ * deriv η t) (Ioo 0 T) :=
    IntegrableOn.mul_continuousOn_of_subset
      (((R.gelfand.jι.comp_memLp' hu').integrable one_le_two).apply_continuousLinearMap φ)
      hd.continuousOn measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  have hw : IntegrableOn (fun t ↦ R.timeDeriv u t φ * η t) (Ioo 0 T) :=
    IntegrableOn.mul_continuousOn_of_subset
      (((R.memLp_timeDeriv hu).integrable one_le_two).apply_continuousLinearMap φ)
      hη.continuous.continuousOn measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  have e : ∫ t in Ioo 0 T, (-(deriv η t * ⟪R.inc (R.incW (u t)), R.inc φ⟫) -
      η t * R.skewForm φ (u t) + η t * R.gardingForm t (u t) φ) =
      ∫ t in Ioo 0 T, (-(R.gelfand.jι (R.incW (u t)) φ * deriv η t) -
        R.timeDeriv u t φ * η t) :=
    integral_congr_ae (Eventually.of_forall fun t ↦ by
      simp only [GelfandTriple.jι_apply, gelfand_ι, timeDeriv_apply]
      ring)
  have hq' : IntegrableOn (fun t ↦ -(R.gelfand.jι (R.incW (u t)) φ * deriv η t)) (Ioo 0 T) :=
    hq.neg
  rw [e, integral_sub hq' hw, integral_neg] at h
  linarith

variable {D : Set Vm} {u : ℝ → W}

/-- The hypothesis of the uniqueness theorem: `u` solves the weak form with zero data, tested
with `η(t) φ`, `φ ∈ D`, `η ∈ C¹` vanishing on `[T, ∞)`. -/
def IsZeroDataSolution (D : Set Vm) (u : ℝ → W) : Prop :=
  ∀ φ ∈ D, ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → (∀ t, T ≤ t → η t = 0) →
    ∫ t in Ioo 0 T, (-(deriv η t * ⟪R.inc (R.incW (u t)), R.inc φ⟫) -
      η t * R.skewForm φ (u t) + η t * R.gardingForm t (u t) φ) = 0

/-- **The time derivative of a solution with zero data**: `u' = timeDeriv u ∈ L²(0, T; V₋')` in
the Gelfand triple `V₋ ⊂ H₋ ⊂ V₋'`. -/
theorem memW_of_isZeroDataSolution (hD : Dense (Submodule.span ℝ D : Set Vm))
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (h : R.IsZeroDataSolution D u) :
    R.gelfand.MemW 0 T 2 2 (fun t ↦ R.incW (u t)) (R.timeDeriv u) := by
  have hu' : MemLp (fun t ↦ R.incW (u t)) 2 (volume.restrict (Ioo 0 T)) := R.incW.comp_memLp' hu
  have hw := R.memLp_timeDeriv hu
  have hj : MemLp (fun t ↦ R.gelfand.jι (R.incW (u t))) 2 (volume.restrict (Ioo 0 T)) :=
    R.gelfand.jι.comp_memLp' hu'
  have hji : IntegrableOn (fun t ↦ R.gelfand.jι (R.incW (u t))) (Ioo 0 T) :=
    hj.integrable one_le_two
  have hwi : IntegrableOn (R.timeDeriv u) (Ioo 0 T) := hw.integrable one_le_two
  refine ⟨hu', hw, hji.locallyIntegrableOn, hwi.locallyIntegrableOn, fun φ ↦ ?_⟩
  have hφT : ∀ t, T ≤ t → φ t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ (not_lt.2 ht) (φ.tsupport_subset h).2
  have hφ0 : φ 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (lt_irrefl 0) (φ.tsupport_subset h).1
  refine ContinuousLinearMap.ext_on hD fun v hv ↦ ?_
  have hφ1 : ContDiff ℝ 1 φ := φ.contDiff.of_le (by exact_mod_cast le_top)
  have key := R.integral_deriv_mul_eq hu hφ1 (h v hv φ hφ1 hφT)
  change (∫ x in Ioo 0 T, fderiv ℝ φ x 1 • R.gelfand.jι (R.incW (u x))) v =
    (-∫ x in Ioo 0 T, φ x • R.timeDeriv u x) v
  have hI1 : Integrable (fun x ↦ fderiv ℝ φ x 1 • R.gelfand.jι (R.incW (u x)))
      (volume.restrict (Ioo 0 T)) :=
    (integrable_fderiv_testFunction_smul φ 1 hji.locallyIntegrableOn).integrableOn
  have hI2 : Integrable (fun x ↦ φ x • R.timeDeriv u x) (volume.restrict (Ioo 0 T)) :=
    (TestFunction.integrable_smul φ hwi.locallyIntegrableOn).integrableOn
  rw [neg_apply, ContinuousLinearMap.integral_apply hI1,
    ContinuousLinearMap.integral_apply hI2]
  simp only [smul_apply, smul_eq_mul]
  rw [mul_zero, zero_add] at key
  have e1 : ∫ x in Ioo 0 T, fderiv ℝ φ x 1 * R.gelfand.jι (R.incW (u x)) v =
      ∫ x in Ioo 0 T, R.gelfand.jι (R.incW (u x)) v * deriv φ x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [deriv]; exact mul_comm _ _)
  have e2 : ∫ x in Ioo 0 T, φ x * R.timeDeriv u x v =
      ∫ x in Ioo 0 T, R.timeDeriv u x v * φ x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  rw [e1, e2]
  linarith

/-- **The initial value**: the continuous representative in `H₋` of a solution with zero data
vanishes at `t = 0`. -/
theorem continuousRep_zero_of_isZeroDataSolution (hT : 0 < T)
    (hD : Dense (Submodule.span ℝ D : Set Vm)) (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (h : R.IsZeroDataSolution D u) :
    R.gelfand.continuousRep 0 T (fun t ↦ R.incW (u t)) 0 = 0 := by
  have hW := R.memW_of_isZeroDataSolution hD hu h
  have hc := hW.continuousOn_continuousRep hT
  have hae := hW.continuousRep_ae_eq hT
  have hu' : MemLp (fun t ↦ R.incW (u t)) 2 (volume.restrict (Ioo 0 T)) := R.incW.comp_memLp' hu
  set ũ := R.gelfand.continuousRep 0 T (fun t ↦ R.incW (u t))
  refine R.gelfand.j_injective ?_
  rw [map_zero]
  refine ContinuousLinearMap.ext_on hD fun v hv ↦ ?_
  rw [GelfandTriple.j_apply, zero_apply, gelfand_ι]
  have hwi : IntegrableOn (fun t ↦ R.timeDeriv u t v) (Ioo 0 T) :=
    ((R.memLp_timeDeriv hu).integrable one_le_two).apply_continuousLinearMap v
  have hqi : IntegrableOn (fun t ↦ R.gelfand.jι (R.incW (u t)) v) (Ioo 0 T) :=
    ((R.gelfand.jι.comp_memLp' hu').integrable one_le_two).apply_continuousLinearMap v
  let q (t : ℝ) := ⟪ũ t, R.inc v⟫
  let w (t : ℝ) := 0 + ∫ s in 0..t, R.timeDeriv u s v
  have hprim : ∀ᵐ t ∂volume.restrict (Ioo 0 T), R.gelfand.jι (R.incW (u t)) v = w t :=
    ae_eq_add_integral_of_forall_integral_mul_deriv_eq hqi.locallyIntegrableOn hwi
      fun η hη hηT ↦ R.integral_deriv_mul_eq hu (hη.of_le (by exact_mod_cast le_top))
        (h v hv η (hη.of_le (by exact_mod_cast le_top)) hηT)
  have hc₂ : ContinuousOn (fun t ↦ 0 + ∫ s in 0..t, R.timeDeriv u s v) (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := 0) (b := T) (f := fun t ↦ R.timeDeriv u t v)
      (by rw [uIcc_of_le hT.le, IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]; exact hwi)
    rw [uIcc_of_le hT.le] at this
    exact continuousOn_const.add this
  have hqc : ContinuousOn q (Icc 0 T) := hc.inner continuousOn_const
  have hqw : q =ᵐ[volume.restrict (Ioo 0 T)] w := by
    filter_upwards [hae, hprim] with t h1 h2
    change ⟪ũ t, R.inc v⟫ = w t
    rw [show ũ t = R.inc (R.incW (u t)) from h1, ← h2, GelfandTriple.jι_apply, gelfand_ι]
  have heq : EqOn q w (Icc 0 T) := eqOn_Icc_of_ae_eq hT.ne hqc hc₂ hqw
  exact (heq ⟨le_rfl, hT.le⟩).trans (by simp [w])

/-- **Uniqueness in the weaker triple.** Let `D ⊆ V₋` have dense span and let `u ∈ L²(0, T; W)`
satisfy, for every `φ ∈ D` and every `η ∈ C¹` vanishing on `[T, ∞)`,

  `∫₀ᵀ (−η' ⟪u, φ⟫_{H₋} − η σ₋(φ, u) + η b₋(t; u, φ)) = 0`

(the weak form with zero data, `IsZeroDataSolution`). Then `u = 0` a.e. on `(0, T)`. -/
theorem ae_eq_zero_of_isZeroDataSolution (hD : Dense (Submodule.span ℝ D : Set Vm))
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (h : R.IsZeroDataSolution D u) :
    u =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioo_eq_empty (not_lt.2 hT), Measure.restrict_empty]
    rw [Filter.EventuallyEq, ae_zero]
    exact Filter.eventually_bot
  have hW := R.memW_of_isZeroDataSolution hD hu h
  have h0 := R.continuousRep_zero_of_isZeroDataSolution hT hD hu h
  have hcont := hW.continuousOn_continuousRep hT
  have hae := hW.continuousRep_ae_eq hT
  set ũ := R.gelfand.continuousRep 0 T (fun t ↦ R.incW (u t))
  set β : ℝ → ℝ := fun s ↦ 2 * (R.gardingCoeff s + R.skewConst)
  have hβi : IntervalIntegrable β volume 0 T :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 R.integrableOn_gardingCoeff).add
      intervalIntegrable_const |>.const_mul 2
  have hβ0 : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ β s := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [R.gardingCoeff_nonneg] with s hs
    have := R.skewConst_nonneg
    simp only [β]; positivity
  -- the pointwise energy inequality `2 ⟨u', u⟩ ≤ β ‖u‖²_{H₋}`
  have hpt : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      2 * R.timeDeriv u s (R.incW (u s)) ≤ β s * ‖ũ s‖ ^ 2 := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [R.garding, hae] with s hg hs
    have h1 := hg (u s)
    have h2 := (abs_le.1 (R.abs_skewForm_self_le (u s))).2
    have h3 : 0 ≤ R.gardingConst * ‖R.incW (u s)‖ ^ 2 :=
      mul_nonneg R.gardingConst_nonneg (sq_nonneg _)
    rw [timeDeriv_apply, hs, gelfand_ι]
    simp only [β]
    nlinarith
  have hEc : ContinuousOn (fun s ↦ ‖ũ s‖ ^ 2) (Icc 0 T) := hcont.norm.pow 2
  have hβφ : IntervalIntegrable (fun s ↦ β s * ‖ũ s‖ ^ 2) volume 0 T :=
    hβi.mul_continuousOn (by rwa [uIcc_of_le hT.le])
  -- the energy inequality on `[0, τ]`
  have hE : ∀ τ ∈ Icc 0 T, ‖ũ τ‖ ^ 2 ≤ ∫ s in 0..τ, β s * ‖ũ s‖ ^ 2 := by
    intro τ hτ
    have e := hW.norm_continuousRep_sq_eq hT ⟨le_rfl, hT.le⟩ hτ
    change ‖ũ τ‖ ^ 2 = ‖ũ 0‖ ^ 2 + _ at e
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_add, ← intervalIntegral.integral_const_mul]
      at e
    rw [e]
    refine intervalIntegral.integral_mono_ae_restrict hτ.1
      ((hW.intervalIntegrable_apply ⟨le_rfl, hT.le⟩ hτ).const_mul 2)
      (hβφ.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT.le]; exact hτ))) ?_
    exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl hτ.2) hpt
  -- Grönwall
  have hz : ∀ t ∈ Icc 0 T, ũ t = 0 := fun t ht ↦ by
    have := nonpos_of_le_integral_mul hβi hβ0 hβφ hE ht
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t h1 ht
  rw [hz t (Ioo_subset_Icc_self ht), gelfand_ι, eq_comm, ← map_zero R.inc, ← map_zero R.incW]
    at h1
  exact R.incW_injective (R.injective h1)

end WeakerTriple

/-- `t ↦ g t (u t)` is integrable for `g ∈ L²(μ; E')`, `u ∈ L²(μ; E)`. -/
private theorem integrable_apply_of_memLp_of_memLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} {g : ℝ → StrongDual ℝ E} (hg : MemLp g 2 μ) {u : ℝ → E}
    (hu : MemLp u 2 μ) : Integrable (fun t ↦ g t (u t)) μ :=
  (hg.norm.integrable_mul hu.norm).mono'
    ((ContinuousLinearMap.id ℝ (StrongDual ℝ E)).aestronglyMeasurable_comp₂ hg.aestronglyMeasurable
    hu.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ (g t).le_opNorm (u t))

/-- `∫ f₁ = ∫ f₂` gives `∫ (f₁ − f₂) = 0` for integrable `f₁`, `f₂`. -/
private theorem integral_sub_eq_zero {μ : Measure ℝ} {f₁ f₂ : ℝ → ℝ} (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (e : ∫ t, f₁ t ∂μ = ∫ t, f₂ t ∂μ) : ∫ t, (f₁ t - f₂ t) ∂μ = 0 := by
  rw [integral_sub h₁ h₂, e, sub_self]

namespace LinearEvolutionData

variable {V W H Vm Hm : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Vm] [NormedSpace ℝ Vm] [CompleteSpace Vm]
  [NormedAddCommGroup Hm] [InnerProductSpace ℝ Hm] [CompleteSpace Hm]
  (P : LinearEvolutionData V W H)

/-- **Uniqueness of weak solutions** (Theorem 5). Let `R` be a weaker triple `W ↪ V₋ ↪ H₋` on
`(0, T)` and `D ⊆ V₋` a set with dense span whose elements are represented by test vectors of the
problem: for `φ ∈ D` there is `ψ ∈ V` with `⟪w, ψ⟫_H = ⟪w, φ⟫_{H₋}`, `σ(ψ, w) = σ₋(φ, w)` and
`b(t; w, ψ) = b₋(t; w, φ)` (a.e. `t`) for all `w ∈ W`. Then two weak solutions in
`L²(0, T; W)` with the same data coincide a.e. on `(0, T)`. -/
theorem ae_eq_of_isWeakSolution (R : WeakerTriple W Vm Hm P.T) {D : Set Vm}
    (hD : Dense (Submodule.span ℝ D : Set Vm))
    (hrep : ∀ φ ∈ D, ∃ ψ : V, (∀ w, ⟪P.incWH w, P.ι ψ⟫ = ⟪R.inc (R.incW w), R.inc φ⟫) ∧
      (∀ w, P.skewForm ψ (P.incWH w) = R.skewForm φ w) ∧
      ∀ᵐ t ∂P.μ, ∀ w, P.gardingForm t w ψ = R.gardingForm t w φ)
    {u₀ : H} {F : ℝ → StrongDual ℝ W} {u₁ u₂ : ℝ → W} (hu₁ : MemLp u₁ 2 P.μ)
    (hu₂ : MemLp u₂ 2 P.μ) (h₁ : P.IsWeakSolution u₀ F u₁) (h₂ : P.IsWeakSolution u₀ F u₂) :
    u₁ =ᵐ[P.μ] u₂ := by
  have hz := R.ae_eq_zero_of_isZeroDataSolution hD (hu₁.sub hu₂) fun φ hφ η hη hηT ↦ by
    obtain ⟨ψ, hi, hs, hb⟩ := hrep φ hφ
    have hh : (fun t ↦ η t • ψ) ∈ backwardTests V P.T :=
      ⟨hη.smul contDiff_const, fun t ht ↦ by simp [hηT t ht]⟩
    have hA := P.memLp_adjointDual hh
    have hI : ∀ {u : ℝ → W}, MemLp u 2 P.μ → Integrable (fun t ↦
        -⟪P.incWH (u t), P.ι (deriv (fun t ↦ η t • ψ) t)⟫ -
          P.skewForm (η t • ψ) (P.incWH (u t)) + P.gardingForm t (u t) (η t • ψ)) P.μ :=
      fun hu ↦ (integrable_apply_of_memLp_of_memLp hA hu).congr
        (Eventually.of_forall fun t ↦ P.adjointDual_apply _ t _)
    have e := integral_sub_eq_zero (hI hu₁) (hI hu₂) ((h₁ _ hh).trans (h₂ _ hh).symm)
    refine Eq.trans (integral_congr_ae ?_) e
    filter_upwards [hb] with t ht
    have e1 : ∀ w : W, ⟪R.inc (R.incW w), R.inc φ⟫ = ⟪P.incWH w, P.ι ψ⟫ := fun w ↦ (hi w).symm
    rw [Pi.sub_apply, e1, ← hs, ← ht, deriv_smul_const ((contDiff_one_iff_deriv.1 hη).1 t) ψ]
    simp only [map_sub, map_smul, inner_smul_right, inner_sub_left, smul_eq_mul, smul_apply,
      sub_apply]
    ring
  filter_upwards [hz] with t ht
  exact sub_eq_zero.1 ht

end LinearEvolutionData

namespace ProjectedEvolutionData

variable {V W H Vm Hm : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Vm] [NormedSpace ℝ Vm] [CompleteSpace Vm]
  [NormedAddCommGroup Hm] [InnerProductSpace ℝ Hm] [CompleteSpace Hm]
  (Q : ProjectedEvolutionData V W H)

/-- **Uniqueness of weak solutions with an unbounded skew form.** Let `R` be a weaker triple
`W ↪ V₋ ↪ H₋` on `(0, T)` and `D ⊆ V₋` a set with dense span whose elements are represented by
vectors `ψ` in the domain of `σ`: `⟪w, ψ⟫_H = ⟪w, φ⟫_{H₋}`, `σ(ψ, w) = σ₋(φ, w)` and
`b(t; w, ψ) = b₋(t; w, φ)` (a.e. `t`) for all `w ∈ W`. Then two weak solutions in
`L²(0, T; W)` with the same data coincide a.e. on `(0, T)`. -/
theorem ae_eq_of_isWeakSolution (R : WeakerTriple W Vm Hm Q.T) {D : Set Vm}
    (hD : Dense (Submodule.span ℝ D : Set Vm))
    (hrep : ∀ φ ∈ D, ∃ ψ : V, ∃ hψ : ψ ∈ Q.skewForm.domain,
      (∀ w, ⟪Q.incWH w, Q.ι ψ⟫ = ⟪R.inc (R.incW w), R.inc φ⟫) ∧
      (∀ w, Q.skewForm ⟨ψ, hψ⟩ (Q.incWH w) = R.skewForm φ w) ∧
      ∀ᵐ t ∂Q.μ, ∀ w, Q.gardingForm t w ψ = R.gardingForm t w φ)
    {u₀ : H} {F : ℝ → StrongDual ℝ W} {u₁ u₂ : ℝ → W} (hu₁ : MemLp u₁ 2 Q.μ)
    (hu₂ : MemLp u₂ 2 Q.μ) (h₁ : Q.IsWeakSolution u₀ F u₁) (h₂ : Q.IsWeakSolution u₀ F u₂) :
    u₁ =ᵐ[Q.μ] u₂ := by
  have hz := R.ae_eq_zero_of_isZeroDataSolution hD (hu₁.sub hu₂) fun φ hφ η hη hηT ↦ by
    obtain ⟨ψ, hψ, hi, hs, hb⟩ := hrep φ hφ
    have hh : (fun t ↦ η t • ψ) ∈ backwardTests V Q.T :=
      ⟨hη.smul contDiff_const, fun t ht ↦ by simp [hηT t ht]⟩
    have hd : ∀ t, η t • ψ ∈ Q.skewForm.domain := fun t ↦ Q.skewForm.domain.smul_mem _ hψ
    have hσ : ∀ t, Q.skewForm ⟨η t • ψ, hd t⟩ = η t • Q.skewForm ⟨ψ, hψ⟩ := fun t ↦
      Q.skewForm.toFun.map_smul (η t) ⟨ψ, hψ⟩
    have hg : Continuous (fun t ↦ Q.skewForm ⟨η t • ψ, hd t⟩) := by
      simp only [hσ]
      exact hη.continuous.smul continuous_const
    have hA := Q.memLp_adjointDual_of_continuous hh hg
    have hI : ∀ {u : ℝ → W}, MemLp u 2 Q.μ → Integrable (fun t ↦
        -⟪Q.incWH (u t), Q.ι (deriv (fun t ↦ η t • ψ) t)⟫ -
          Q.skewForm ⟨η t • ψ, hd t⟩ (Q.incWH (u t)) + Q.gardingForm t (u t) (η t • ψ)) Q.μ :=
      fun hu ↦ (integrable_apply_of_memLp_of_memLp hA hu).congr
        (Eventually.of_forall fun t ↦ by
          simp only [add_apply, sub_apply,
            neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
            ContinuousLinearMap.flip_apply]
          rw [real_inner_comm])
    have e := integral_sub_eq_zero (hI hu₁) (hI hu₂)
      ((h₁ _ hh hd hg).trans (h₂ _ hh hd hg).symm)
    refine Eq.trans (integral_congr_ae ?_) e
    filter_upwards [hb] with t ht
    have e1 : ∀ w : W, ⟪R.inc (R.incW w), R.inc φ⟫ = ⟪Q.incWH w, Q.ι ψ⟫ := fun w ↦ (hi w).symm
    rw [Pi.sub_apply, e1, ← hs, ← ht, deriv_smul_const ((contDiff_one_iff_deriv.1 hη).1 t) ψ]
    simp only [hσ, map_sub, map_smul, inner_smul_right, inner_sub_left, smul_eq_mul, smul_apply,
      sub_apply]
    ring
  filter_upwards [hz] with t ht
  exact sub_eq_zero.1 ht

end ProjectedEvolutionData

end PDEResLib
