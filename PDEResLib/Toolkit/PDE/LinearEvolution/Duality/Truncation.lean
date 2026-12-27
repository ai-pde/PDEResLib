import PDEResLib.Toolkit.PDE.LinearEvolution.Duality.EnergyEstimate

/-!
# Truncation of the Gårding form in time

The energy estimate (`EnergyEstimate.lean`) needs a Gårding form bounded in time, while the
setting only assumes `‖b(t)‖ ≤ M(t)` with `M ∈ L²(0, T)`. The **truncation at level `n`** replaces
`b(t)` by the coercive form `b₀(w, v) = c ⟪w, v⟫_W` where `‖b(t)‖ > n`:

  `bₙ(t) = b(t)` if `‖b(t)‖ ≤ n`,   `bₙ(t) = b₀` otherwise.

The truncated problem satisfies the hypotheses of `LinearEvolutionData` with the same constants
`c`, `a`, `C_σ` (`LinearEvolutionData.truncate`), its Gårding form is bounded by `n + ‖b₀‖`, and
`bₙ → b` in `L²(0, T)` (tested against a continuous test, `tendsto_integral_truncate_sub`).

## Main definitions

* `LinearEvolutionData.coerciveForm`: the form `b₀(w, v) = c ⟪w, v⟫_W` on `W × V`.
* `LinearEvolutionData.truncate P n`: the problem with the Gårding form truncated at level `n`.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace PDEResLib

open TimeDependent

namespace LinearEvolutionData

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : LinearEvolutionData V W H)

/-- The coercive form `b₀(w, v) = c ⟪w, v⟫_W` on `W × V`, which satisfies the Gårding inequality
with `a = 0`. -/
def coerciveForm : W →L[ℝ] V →L[ℝ] ℝ :=
  P.gardingConst • ((ContinuousLinearMap.compL ℝ V W ℝ).flip P.incVW).comp (innerSL ℝ)

/-- Evaluation of the coercive form, `b₀(w, v) = c ⟪w, v⟫_W`. -/
theorem coerciveForm_apply (w : W) (v : V) : P.coerciveForm w v = P.gardingConst * ⟪w, P.incVW v⟫ :=
  rfl

/-- The Gårding form truncated at level `n`. -/
def truncatedForm (n : ℕ) (t : ℝ) : W →L[ℝ] V →L[ℝ] ℝ :=
  open Classical in
  if ‖P.gardingForm t‖ ≤ n then P.gardingForm t else P.coerciveForm

/-- The truncated Gårding form is bounded by `n + ‖b₀‖`. -/
theorem norm_truncatedForm_le (n : ℕ) (t : ℝ) : ‖P.truncatedForm n t‖ ≤ n + ‖P.coerciveForm‖ := by
  unfold truncatedForm
  split_ifs with h
  · linarith [norm_nonneg P.coerciveForm]
  · linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The truncated Gårding form is a.e. strongly measurable. -/
theorem aestronglyMeasurable_truncatedForm (n : ℕ) :
    AEStronglyMeasurable (P.truncatedForm n) P.μ := by
  have hb := P.memLp_gardingForm.aestronglyMeasurable
  have hn : Measurable fun t => ‖hb.mk _ t‖ :=
    (StronglyMeasurable.norm (f := hb.mk _) hb.stronglyMeasurable_mk).measurable
  have hsm : StronglyMeasurable fun t =>
      open Classical in if ‖hb.mk _ t‖ ≤ n then hb.mk _ t else P.coerciveForm :=
    StronglyMeasurable.ite (measurableSet_le hn measurable_const) hb.stronglyMeasurable_mk
      stronglyMeasurable_const
  refine ⟨_, hsm, ?_⟩
  filter_upwards [hb.ae_eq_mk] with t ht
  simp only [truncatedForm, ht]

/-- **The problem with the Gårding form truncated at level `n`**: `b` is replaced by the coercive
form `b₀` where `‖b(t)‖ > n`; all other data and all constants are unchanged. -/
def truncate (n : ℕ) : LinearEvolutionData V W H where
  T := P.T
  T_pos := P.T_pos
  incVW := P.incVW
  incWH := P.incWH
  injective := P.injective
  denseRange := P.denseRange
  skewForm := P.skewForm
  skewConst := P.skewConst
  skewConst_nonneg := P.skewConst_nonneg
  abs_skewForm_self_le := P.abs_skewForm_self_le
  gardingForm := P.truncatedForm n
  memLp_gardingForm := MemLp.of_bound (E := W →L[ℝ] V →L[ℝ] ℝ)
    (P.aestronglyMeasurable_truncatedForm n)
    (n + ‖P.coerciveForm‖) (Eventually.of_forall (P.norm_truncatedForm_le n))
  gardingConst := P.gardingConst
  gardingConst_pos := P.gardingConst_pos
  gardingCoeff := P.gardingCoeff
  integrableOn_gardingCoeff := P.integrableOn_gardingCoeff
  gardingCoeff_nonneg := P.gardingCoeff_nonneg
  garding := by
    filter_upwards [P.garding, P.gardingCoeff_nonneg] with t ht ha v
    unfold truncatedForm
    split_ifs
    · exact ht v
    · rw [coerciveForm_apply, real_inner_self_eq_norm_sq]
      have : 0 ≤ P.gardingCoeff t * ‖P.incWH (P.incVW v)‖ ^ 2 := by positivity
      linarith

/-- Truncation does not change the horizon. -/
@[simp] theorem truncate_T (n : ℕ) : (P.truncate n).T = P.T := rfl
/-- Truncation does not change the time measure. -/
@[simp] theorem truncate_μ (n : ℕ) : (P.truncate n).μ = P.μ := rfl
/-- Truncation does not change the Gelfand triple. -/
@[simp] theorem truncate_gelfand (n : ℕ) : (P.truncate n).gelfand = P.gelfand := rfl
/-- Truncation does not change the inclusion `V → W`. -/
@[simp] theorem truncate_incVW (n : ℕ) : (P.truncate n).incVW = P.incVW := rfl
/-- Truncation does not change the inclusion `W → H`. -/
@[simp] theorem truncate_incWH (n : ℕ) : (P.truncate n).incWH = P.incWH := rfl
/-- Truncation does not change the inclusion `V → H`. -/
@[simp] theorem truncate_ι (n : ℕ) : (P.truncate n).ι = P.ι := rfl
/-- Truncation does not change the skew form. -/
@[simp] theorem truncate_skewForm (n : ℕ) : (P.truncate n).skewForm = P.skewForm := rfl
/-- Truncation does not change the quasi-skewness constant. -/
@[simp] theorem truncate_skewConst (n : ℕ) : (P.truncate n).skewConst = P.skewConst := rfl
/-- The Gårding form of the truncated problem. -/
@[simp] theorem truncate_gardingForm (n : ℕ) :
    (P.truncate n).gardingForm = P.truncatedForm n := rfl
/-- Truncation does not change the Gårding constant `c`. -/
@[simp] theorem truncate_gardingConst (n : ℕ) :
    (P.truncate n).gardingConst = P.gardingConst := rfl
/-- Truncation does not change the Gårding coefficient `a`. -/
@[simp] theorem truncate_gardingCoeff (n : ℕ) :
    (P.truncate n).gardingCoeff = P.gardingCoeff := rfl
/-- Truncation does not change the rate `backwardRate`. -/
@[simp] theorem truncate_backwardRate (n : ℕ) (κ Cr : ℝ) :
    (P.truncate n).backwardRate κ Cr = P.backwardRate κ Cr := rfl

/-- The truncated Gårding form converges to `b` in `L²(0, T)` when tested against a continuous
`h`: `∫₀ᵀ ‖bₙ(t; ·, h(t)) − b(t; ·, h(t))‖²_{W'} → 0`. -/
theorem tendsto_integral_truncate_sub {h : ℝ → V} (hc : Continuous h) :
    Tendsto (fun n : ℕ => ∫ t in Ioo 0 P.T,
      ‖(P.truncatedForm n t).flip (h t) - (P.gardingForm t).flip (h t)‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc 0 P.T))
  have hb2 : Integrable (fun t => ‖P.gardingForm t‖ ^ 2) P.μ :=
    (memLp_two_iff_integrable_sq_norm (f := P.gardingForm) P.memLp_gardingForm.aestronglyMeasurable).1
      P.memLp_gardingForm
  set C := ‖P.coerciveForm‖
  have hflip : ∀ (B : W →L[ℝ] V →L[ℝ] ℝ) (v : V), ‖B.flip v‖ ≤ ‖B‖ * ‖v‖ := fun B v => by
    have := B.flip.le_opNorm v
    rwa [ContinuousLinearMap.opNorm_flip] at this
  have hbound : ∀ n : ℕ, ∀ t ∈ Ioo 0 P.T,
      ‖(P.truncatedForm n t).flip (h t) - (P.gardingForm t).flip (h t)‖ ^ 2 ≤
        (2 * S ^ 2) * (‖P.gardingForm t‖ ^ 2 + C ^ 2) := fun n t ht => by
    have hS' := hS t (Ioo_subset_Icc_self ht)
    have h5 : 0 ≤ S := (norm_nonneg _).trans hS'
    have h3 : ‖(P.truncatedForm n t).flip (h t) - (P.gardingForm t).flip (h t)‖ ≤
        (‖P.gardingForm t‖ + C) * S := by
      unfold truncatedForm
      split_ifs
      · simp only [sub_self, norm_zero]; positivity
      · refine (norm_sub_le _ _).trans ?_
        have e1 := hflip P.coerciveForm (h t)
        have e2 := hflip (P.gardingForm t) (h t)
        nlinarith [norm_nonneg P.coerciveForm, norm_nonneg (P.gardingForm t), norm_nonneg (h t)]
    have h4 := norm_nonneg ((P.truncatedForm n t).flip (h t) - (P.gardingForm t).flip (h t))
    nlinarith [sq_nonneg (‖P.gardingForm t‖ - C), mul_le_mul h3 h3 h4 (by positivity)]
  have hap : ∀ {B : ℝ → W →L[ℝ] V →L[ℝ] ℝ}, AEStronglyMeasurable B P.μ →
      AEStronglyMeasurable (fun t => (B t).flip (h t)) P.μ := fun {B} hB =>
    Continuous.comp_aestronglyMeasurable₂ (g := fun (L : V →L[ℝ] W →L[ℝ] ℝ) (v : V) => L v)
      (continuous_fst.clm_apply continuous_snd)
      ((ContinuousLinearMap.flipₗᵢ ℝ W V ℝ).continuous.comp_aestronglyMeasurable hB)
      hc.aestronglyMeasurable
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun t => ‖(P.truncatedForm n t).flip (h t) - (P.gardingForm t).flip (h t)‖ ^ 2) P.μ :=
    fun n => (((hap (P.aestronglyMeasurable_truncatedForm n)).sub
      (hap P.memLp_gardingForm.aestronglyMeasurable)).norm).pow 2
  have hlim := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
    (fun t => (2 * S ^ 2) * (‖P.gardingForm t‖ ^ 2 + C ^ 2)) hmeas
    ((hb2.add (integrable_const _)).const_mul _)
    (fun n => ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hbound n t ht)
    (Eventually.of_forall fun t => (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_)
  · simpa using hlim
  · filter_upwards [eventually_ge_atTop ⌈‖P.gardingForm t‖⌉₊] with n hn
    have : ‖P.gardingForm t‖ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    simp [truncatedForm, this]

end LinearEvolutionData

end PDEResLib
