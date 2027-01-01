import PDEResLib.Toolkit.PDE.LinearEvolution.Duality.Projection
import PDEResLib.Toolkit.PDE.WeakSolutions.TestedWeakForm
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.LaplacianHessian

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
  have hq : IntegrableOn (fun t ↦ R.gelfand.jι (R.incW (u t)) φ * deriv η t) (Ioo 0 T) :=
    integrableOn_apply_mul (R.gelfand.jι.comp_memLp' (R.incW.comp_memLp' hu)) φ
      (contDiff_one_iff_deriv.1 hη).2
  have hw := integrableOn_apply_mul (R.memLp_timeDeriv hu) φ hη.continuous
  rw [integral_congr_ae (g := fun t ↦ -(R.gelfand.jι (R.incW (u t)) φ * deriv η t +
    R.timeDeriv u t φ * η t)) (ae_of_all _ fun t ↦ by
      simp only [GelfandTriple.jι_apply, gelfand_ι, timeDeriv_apply]
      ring), integral_neg, integral_add hq hw] at h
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
  rcases le_or_gt T 0 with hT | hT
  · have hT' : Ioo 0 T = ∅ := Ioo_eq_empty (not_lt.2 hT)
    refine ⟨by simp [hT'], by simp [hT'], by simp [LocallyIntegrableOn, hT'],
      by simp [LocallyIntegrableOn, hT'], fun φ ↦ ?_⟩
    change ∫ x in Ioo 0 T, _ = -∫ x in Ioo 0 T, _
    simp [hT']
  exact R.gelfand.memW_of_forall_weak_initial hT hD one_le_two one_le_two (R.incW.comp_memLp' hu)
    (R.memLp_timeDeriv hu) 0 fun v hv η hη hηT ↦ by
      have hη1 : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
      simpa using R.integral_deriv_mul_eq hu hη1 (h v hv η hη1 hηT)

/-- **The initial value**: the continuous representative in `H₋` of a solution with zero data
vanishes at `t = 0`. -/
theorem continuousRep_zero_of_isZeroDataSolution (hT : 0 < T)
    (hD : Dense (Submodule.span ℝ D : Set Vm)) (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (h : R.IsZeroDataSolution D u) :
    R.gelfand.continuousRep 0 T (fun t ↦ R.incW (u t)) 0 = 0 :=
  (R.memW_of_isZeroDataSolution hD hu h).continuousRep_left_eq_of_forall_weak_initial hT hD 0
    fun v hv η hη hηT ↦ by
      have hη1 : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
      simpa using R.integral_deriv_mul_eq hu hη1 (h v hv η hη1 hηT)

/-- **Uniqueness in the weaker triple.** Let `D ⊆ V₋` have dense span and let `u ∈ L²(0, T; W)`
satisfy, for every `φ ∈ D` and every `η ∈ C¹` vanishing on `[T, ∞)`,

  `∫₀ᵀ (−η' ⟪u, φ⟫_{H₋} − η σ₋(φ, u) + η b₋(t; u, φ)) = 0`

(the weak form with zero data, `IsZeroDataSolution`). Then `u = 0` a.e. on `(0, T)`. -/
theorem ae_eq_zero_of_isZeroDataSolution (hD : Dense (Submodule.span ℝ D : Set Vm))
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (h : R.IsZeroDataSolution D u) :
    u =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  rcases le_or_gt T 0 with hT | hT
  · simp [Ioo_eq_empty (not_lt.2 hT), Filter.EventuallyEq]
  have hW := R.memW_of_isZeroDataSolution hD hu h
  have hae := hW.continuousRep_ae_eq hT
  have hC := R.skewConst_nonneg
  have hEc : ContinuousOn (fun s ↦ ‖R.gelfand.continuousRep 0 T (fun t ↦ R.incW (u t)) s‖ ^ 2)
    (Icc 0 T) := (hW.continuousOn_continuousRep hT).norm.pow 2
  -- Grönwall's inequality, from `2 ⟨u', u⟩ ≤ β ‖u‖²_{H₋}`
  have hz : ∀ t ∈ Icc 0 T, R.gelfand.continuousRep 0 T (fun t ↦ R.incW (u t)) t = 0 := by
    intro t ht
    have key := add_integral_le_mul_exp_of_ae_add_le (D := 0) (S := 0)
      (β := fun s ↦ 2 * (R.gardingCoeff s + R.skewConst)) le_rfl hEc
      ((hW.intervalIntegrable_apply ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩).const_mul 2)
      intervalIntegrable_const intervalIntegrable_const
      ((((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 R.integrableOn_gardingCoeff).add
        intervalIntegrable_const).const_mul 2) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (R.gardingCoeff_nonneg.mono fun s hs ↦ by positivity)
      (fun s hs ↦ by
        rw [← hW.norm_continuousRep_sq_sub_eq hT ⟨le_rfl, hT.le⟩ hs,
          R.continuousRep_zero_of_isZeroDataSolution hT hD hu h]
        simp)
      (by
        filter_upwards [R.garding, hae] with s hg hs
        have h3 := mul_nonneg R.gardingConst_nonneg (sq_nonneg ‖R.incW (u s)‖)
        simp only [timeDeriv_apply, hs, gelfand_ι, Pi.zero_apply]
        linarith [hg (u s), (abs_le.1 (R.abs_skewForm_self_le (u s))).2]) ht
    simpa using key
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t h1 ht
  rw [hz t (Ioo_subset_Icc_self ht), gelfand_ι, eq_comm, ← map_zero R.inc, ← map_zero R.incW]
    at h1
  exact R.incW_injective (R.injective h1)

end WeakerTriple

/-- `t ↦ g t (u t)` is integrable for `g ∈ L²(μ; E')`, `u ∈ L²(μ; E)`. -/
private theorem integrable_apply_of_memLp_of_memLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} {g : ℝ → StrongDual ℝ E} (hg : MemLp g 2 μ) {u : ℝ → E}
    (hu : MemLp u 2 μ) : Integrable (fun t ↦ g t (u t)) μ :=
  (integrable_bilin_of_memLp (ContinuousLinearMap.id ℝ (StrongDual ℝ E)) hg hu).1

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
