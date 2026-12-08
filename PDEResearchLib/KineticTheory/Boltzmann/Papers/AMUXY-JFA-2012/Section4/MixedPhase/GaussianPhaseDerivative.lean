import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedVelocity.GaussianDerivativeTransfer
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.PhaseLeibnizTerms

/-! # Loss of Gaussian exponent for the phase derivative in Proposition 4.5

Proposition 4.5 of [AMUXY12] bounds `(W^ℓ ∂^α_β L₂(f), h)` by `‖μ^{1/104} f‖_{H^{|α|+|β|}}`, a
Sobolev norm of the Gaussian-localized field. This file proves the commutation step behind it: for
`b < a`, the Gaussian multiplication `μ^a` applied to `∂^j f` can be rewritten as a finite sum of
Schwartz velocity coefficients times derivatives of `μ^b f` of order at most `|j|`. Each velocity
derivative of `μ^a` produces a polynomial factor, which the spare Gaussian `μ^{a-b}` absorbs.

## Main definitions

* `gaussianPhaseMul a f`: the phase field `(x, v) ↦ μ(v)^a f(x, v)`.
* `phaseIntegerNorm n f`: `∑ ‖∂^i f‖_{L²}` over the phase multi-indices of total order at most
  `n` (and velocity order at most `n`), an integer Sobolev norm on `ℝ³_x × ℝ³_v`.

## Main results

* `exists_enorm_gaussianPhaseDerivative_le`: for `b < a`,
  `‖μ^a ∂^j f‖_{L²} ≤ C phaseIntegerNorm |j| (μ^b f)`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal SchwartzMap LineDeriv RealInnerProductSpace BigOperators

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "I" => (Fin 3 ⊕ Fin 3)
local notation "S" => 𝓢(V, ℝ)
local notation "M" => stdMaxwellian 3

/-- Gaussian multiplication in velocity, leaving position unchanged:
`(x, v) ↦ μ(v)^a f(x, v)`. -/
def gaussianPhaseMul (a : ℝ) (f : Phase → ℝ) (z : Phase) : ℝ := M z.2 ^ a * f z

/-- Gaussian multiplication preserves smoothness. -/
theorem contDiff_gaussianPhaseMul (a : ℝ) {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gaussianPhaseMul a f) := by
  have h : ContDiff ℝ ∞ (fun v : V => M v ^ a) := by
    have hEq : (fun v : V => M v ^ a) =
        fun v => (((2 : ℝ) * Real.pi) ^ (-(3 : ℝ) / 2)) ^ a *
          backgroundGaussian (a / 2) v := by
      funext v
      simpa only [backgroundGaussian, neg_div, neg_mul] using maxwellian_power_gaussian v a
    rw [hEq]
    unfold backgroundGaussian
    have h₀ : ContDiff ℝ ∞ (fun v : V => ‖v‖ ^ 2) := contDiff_norm_sq ℝ
    have h₁ : ContDiff ℝ ∞ (fun v : V => (a / 2) * ‖v‖ ^ 2) := contDiff_const.mul h₀
    exact contDiff_const.mul h₁.neg.exp
  exact (h.comp contDiff_snd).mul hf

/-- Gaussian multiplication preserves compact support. -/
theorem hasCompactSupport_gaussianPhaseMul (a : ℝ) {f : Phase → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (gaussianPhaseMul a f) := hf.mul_left

/-- Commuting one coordinate derivative with the Gaussian:
`μ^a ∂_i f = ∂_i(μ^a f) + a ⟨v, e_i⟩ μ^a f`, the second term present only for velocity
directions. -/
private theorem gaussianPhaseMul_coordinate (a : ℝ) (i : I) {f : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (z : Phase) :
    gaussianPhaseMul a (phaseDirectionalDerivative (phaseDirection i) f) z =
      phaseDirectionalDerivative (phaseDirection i) (gaussianPhaseMul a f) z +
        (a * ⟪z.2, (phaseDirection i : Phase).2⟫) * gaussianPhaseMul a f z := by
  let P : Phase →L[ℝ] V := ContinuousLinearMap.snd ℝ V V
  let L := ((-(a * M z.2 ^ a)) • innerSL ℝ z.2).comp P
  have hG : HasFDerivAt (fun y : Phase => M y.2 ^ a) L z :=
    (hasFDerivAt_maxwellianPower a z.2).comp z P.hasFDerivAt
  have h := (hG.mul (hf.differentiable (by simp) z).hasFDerivAt).fderiv
  change M z.2 ^ a * fderiv ℝ f z (phaseDirection i) =
    fderiv ℝ (gaussianPhaseMul a f) z (phaseDirection i) +
      (a * ⟪z.2, (phaseDirection i : Phase).2⟫) * (M z.2 ^ a * f z)
  change fderiv ℝ (gaussianPhaseMul a f) z = _ at h
  rw [h]
  have hP : P (phaseDirection i) = (phaseDirection i : Phase).2 := rfl
  simp only [L, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, hP,
    innerSL_apply_apply]
  ring

/-- The coefficient produced when a derivative in direction `e` passes a Schwartz coefficient `φ`:
`∂_e φ + a ⟨v, e⟩ φ`. -/
private def gaussianPhaseCoefficient (a : ℝ) (e : V) (φ : S) : S :=
  (∂_{e} φ) + SchwartzMap.smulLeftCLM ℝ (fun v : V => a * ⟪v, e⟫) φ

/-- Pointwise formula for `gaussianPhaseCoefficient`. -/
private theorem gaussianPhaseCoefficient_apply (a : ℝ) (e : V) (φ : S) (v : V) :
    gaussianPhaseCoefficient a e φ v = fderiv ℝ φ v e + (a * ⟪v, e⟫) * φ v := by
  have ht : (fun v : V => a * ⟪v, e⟫).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const a).mul (Function.hasTemperateGrowth_inner_left e)
  simp only [gaussianPhaseCoefficient, add_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    SchwartzMap.smulLeftCLM_apply_apply ht, smul_eq_mul]

/-- Product rule for a velocity coefficient `φ(v)` times a phase field. -/
private theorem phaseDirectionalDerivative_mul_velocity (i : I) (φ : S)
    {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (z : Phase) :
    phaseDirectionalDerivative (phaseDirection i) (fun z => φ z.2 * f z) z =
      fderiv ℝ φ z.2 (phaseDirection i : Phase).2 * f z +
        φ z.2 * phaseDirectionalDerivative (phaseDirection i) f z := by
  let P : Phase →L[ℝ] V := ContinuousLinearMap.snd ℝ V V
  have hφ : HasFDerivAt (fun z : Phase => φ z.2) ((fderiv ℝ φ z.2).comp P) z :=
    (φ.differentiable.differentiableAt.hasFDerivAt).comp z P.hasFDerivAt
  have h := (hφ.mul (hf.differentiable (by simp) z).hasFDerivAt).fderiv
  change fderiv ℝ (fun z : Phase => φ z.2 * f z) z = _ at h
  unfold phaseDirectionalDerivative
  rw [h]
  have hP : P (phaseDirection i) = (phaseDirection i : Phase).2 := rfl
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, hP]
  ring

/-- The list of pairs (multi-index, Schwartz coefficient) obtained by commuting the directions of a
word one at a time past the coefficient `φ`; each direction either stays on the field or is turned
into a new coefficient. -/
private def gaussianPhaseExpansion (a : ℝ) (φ : S) : List I → List (A × S)
  | [] => [(0, φ)]
  | i :: w => (gaussianPhaseExpansion a φ w).flatMap fun (b, ψ) =>
      [(b, gaussianPhaseCoefficient a (phaseDirection i : Phase).2 ψ),
        (b + Pi.single i 1, ψ)]

/-- Every multi-index in the expansion of a word has order at most the length of the word. -/
private theorem gaussianPhaseExpansion_index_le (a : ℝ) (φ : S) (w : List I)
    {q : A × S} (hq : q ∈ gaussianPhaseExpansion a φ w) :
    (∑ i, q.1 i) ≤ w.length := by
  induction w generalizing q with
  | nil =>
    simp only [gaussianPhaseExpansion, List.mem_singleton] at hq
    simp [hq]
  | cons i w ih =>
    simp only [gaussianPhaseExpansion, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    obtain ⟨b, hb, (rfl | rfl)⟩ := hq
    · exact (ih hb).trans (Nat.le_succ _)
    · rw [phaseOrder_add]
      have he : (∑ j, (Pi.single i 1 : A) j) = 1 := by
        simp only [Finset.sum_pi_single', Finset.mem_univ, if_true]
      rw [he, List.length_cons]
      exact Nat.succ_le_succ (ih hb)

/-- Conjugation by the Gaussian moves every derivative onto the more
weakly localized field, with Schwartz velocity coefficients:
`μ^a ∂^w f = ∑_{(j, ψ)} ψ(v) ∂^j (μ^b f)`, starting from the coefficient `μ^{a-b}`. -/
private theorem gaussianPhaseExpansion_eq {a b : ℝ} (hab : b < a)
    (w : List I) {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) :
    gaussianPhaseMul a (smoothPhaseDerivatives f (phaseWordIndex w)) = fun z =>
      ((gaussianPhaseExpansion a (stdMaxwellianPowerRealSchwartz 3 (a - b) (sub_pos.mpr hab)) w).map
        fun (j, ψ) => ψ z.2 * smoothPhaseDerivatives (gaussianPhaseMul b f) j z).sum := by
  let φ := stdMaxwellianPowerRealSchwartz 3 (a - b) (sub_pos.mpr hab)
  let G := gaussianPhaseMul b f
  have hG : ContDiff ℝ ∞ G := contDiff_gaussianPhaseMul b hf
  let F (q : A × S) (z : Phase) := q.2 z.2 * smoothPhaseDerivatives G q.1 z
  have hF (q : A × S) : ContDiff ℝ ∞ (F q) :=
    ((q.2.smooth _).comp contDiff_snd).mul (contDiff_smoothPhaseDerivatives hG q.1)
  have hList (L : List (A × S)) (i : I) (z : Phase) :
      phaseDirectionalDerivative (phaseDirection i) (fun z => (L.map (fun q => F q z)).sum) z =
        (L.map fun q => phaseDirectionalDerivative (phaseDirection i) (F q) z).sum := by
    have hSmooth (L : List (A × S)) : ContDiff ℝ ∞ (fun z => (L.map (fun q => F q z)).sum) := by
      induction L with
      | nil => simpa only [List.map_nil, List.sum_nil] using
          (contDiff_const : ContDiff ℝ ∞ (fun _ : Phase => (0 : ℝ)))
      | cons q L ih => simpa only [List.map_cons, List.sum_cons] using (hF q).add ih
    induction L with
    | nil => simp [phaseDirectionalDerivative]
    | cons q L ih =>
      simp only [List.map_cons, List.sum_cons]
      have h₁ := (hF q).differentiable (by simp) z
      have h₂ := (hSmooth L).differentiable (by simp) z
      change fderiv ℝ (F q + fun z => (L.map (fun q => F q z)).sum) z (phaseDirection i) = _
      rw [fderiv_add h₁ h₂, add_apply]
      exact congrArg (phaseDirectionalDerivative (phaseDirection i) (F q) z + ·) ih
  change _ = fun z => ((gaussianPhaseExpansion a φ w).map (fun q => F q z)).sum
  induction w with
  | nil =>
    funext z
    simp only [phaseWordIndex, gaussianPhaseExpansion, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, F, smoothPhaseDerivatives_zero, φ,
      stdMaxwellianPowerRealSchwartz_apply, G, gaussianPhaseMul]
    rw [← mul_assoc, ← Real.rpow_add (stdMaxwellian_pos z.2), sub_add_cancel]
  | cons i w ih =>
    have hDer := phaseDirectionalDerivative_coordinate_eq hf (phaseWordIndex w) i
    rw [phaseWordIndex, add_comm, ← hDer]
    funext z
    rw [gaussianPhaseMul_coordinate a i (contDiff_smoothPhaseDerivatives hf _) z, ih, hList]
    rw [gaussianPhaseExpansion]
    generalize gaussianPhaseExpansion a φ w = L
    induction L with
    | nil => simp
    | cons q L ihL =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      simp only [F] at ihL ⊢
      rw [phaseDirectionalDerivative_mul_velocity i q.2
        (contDiff_smoothPhaseDerivatives hG q.1) z,
        gaussianPhaseCoefficient_apply,
        congrFun (phaseDirectionalDerivative_coordinate_eq hG q.1 i) z]
      rw [← ihL]
      ring

/-- The sum of ordinary derivative norms, equivalent to the integer
Sobolev norm in the Gaussian source norm of Proposition 4.5: the sum of `‖∂^i f‖_{L²}` over the
multi-indices `i` of total order at most `n`. -/
def phaseIntegerNorm (n : ℕ) (f : Phase → ℝ) : ℝ≥0∞ :=
  ∑ i : PhaseDerivativeIndex (derivativeOrders n n), eLpNorm (smoothPhaseDerivatives f i.val) 2
    volume

/-- Multiplication by a Schwartz velocity coefficient is bounded on `L²` by its sup norm. -/
private theorem eLpNorm_mul_schwartz_velocity_le (φ : S) {f : Phase → ℝ} :
    eLpNorm (fun z : Phase => φ z.2 * f z) 2 volume ≤
      ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 φ) * eLpNorm f 2 volume := by
  let C := ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 φ)
  have he : eLpNorm (fun z : Phase => C * ‖f z‖ₑ) 2 volume =
      C * eLpNorm f 2 volume := by
    rw [eLpNorm_const_mul_ennreal ENNReal.ofReal_ne_top _ (by norm_num) (by norm_num),
      eLpNorm_enorm]
  refine (eLpNorm_mono_enorm (g := fun z => C * ‖f z‖ₑ) (fun z => ?_)).trans_eq he
  rw [enorm_mul, enorm_eq_self]
  exact mul_le_mul' (by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (SchwartzMap.norm_le_seminorm ℝ φ z.2)) le_rfl

/-- Each derivative of order at most `n` is bounded by `phaseIntegerNorm n`. -/
private theorem phaseIntegerNorm_component_le (n : ℕ) (f : Phase → ℝ) (j : A)
    (hj : (∑ i, j i) ≤ n) :
    eLpNorm (smoothPhaseDerivatives f j) 2 volume ≤ phaseIntegerNorm n f := by
  have hv : velocityOrder j ≤ ∑ i, j i := by
    rw [Fintype.sum_sum_type]
    exact Nat.le_add_left _ _
  let q : PhaseDerivativeIndex (derivativeOrders n n) := ⟨j, hj, hv.trans hj⟩
  let F (i : PhaseDerivativeIndex (derivativeOrders n n)) :=
    eLpNorm (smoothPhaseDerivatives f i.val) 2 volume
  change F q ≤ ∑ i, F i
  exact Finset.single_le_sum (f := F) (fun _ _ => bot_le) (Finset.mem_univ q)

/-- A finite sum of coefficient-times-derivative terms of order at most `n` is bounded by the sum
of the coefficient sup norms times `phaseIntegerNorm n f`. -/
private theorem sum_velocityTerms_le {n : ℕ} (L : List (A × S))
    (hL : ∀ q ∈ L, (∑ i, q.1 i) ≤ n) {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) :
    eLpNorm (fun z : Phase => (L.map fun q =>
      q.2 z.2 * smoothPhaseDerivatives f q.1 z).sum) 2 volume ≤
        ENNReal.ofReal ((L.map fun q => SchwartzMap.seminorm ℝ 0 0 q.2).sum) *
          phaseIntegerNorm n f := by
  let F (q : A × S) (z : Phase) := q.2 z.2 * smoothPhaseDerivatives f q.1 z
  have hF (q : A × S) : Measurable (F q) :=
    (q.2.continuous.measurable.comp measurable_snd).mul
      (contDiff_smoothPhaseDerivatives hf _).continuous.measurable
  have hSum (L : List (A × S)) : Measurable (fun z => (L.map (fun q => F q z)).sum) := by
    induction L with
    | nil => exact measurable_const
    | cons q L ih => exact (hF q).add ih
  induction L with
  | nil => simp
  | cons q L ih =>
    have hq := eLpNorm_mul_schwartz_velocity_le (f := smoothPhaseDerivatives f q.1) q.2
    have h₀ := phaseIntegerNorm_component_le n f q.1 (hL q List.mem_cons_self)
    have hq' := hq.trans (mul_le_mul' le_rfl h₀)
    have hTail := ih (fun i hi => hL i (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons, List.sum_cons]
    refine (eLpNorm_add_le (hF q).aestronglyMeasurable (hSum L).aestronglyMeasurable
      (by norm_num)).trans ((add_le_add hq' hTail).trans_eq ?_)
    rw [ENNReal.ofReal_add (apply_nonneg _ _) (List.sum_nonneg (by
      intro r hr
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
      exact apply_nonneg _ _)), add_mul]

/-- The differentiated Gaussian source norm in Proposition 4.5 uses
at most the order of the tested phase derivative: for `b < a`,
`‖μ^a ∂^j f‖_{L²} ≤ C phaseIntegerNorm |j| (μ^b f)` for smooth `f`. -/
theorem exists_enorm_gaussianPhaseDerivative_le {a b : ℝ} (hab : b < a) (j : A) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, ContDiff ℝ ∞ f →
      eLpNorm (gaussianPhaseMul a (smoothPhaseDerivatives f j)) 2 volume ≤
        C * phaseIntegerNorm (∑ i, j i) (gaussianPhaseMul b f) := by
  obtain ⟨w, rfl⟩ := exists_phaseWordIndex_eq j
  let L := gaussianPhaseExpansion a (stdMaxwellianPowerRealSchwartz 3 (a - b) (sub_pos.mpr hab)) w
  refine ⟨ENNReal.ofReal ((L.map fun q => SchwartzMap.seminorm ℝ 0 0 q.2).sum),
    ENNReal.ofReal_ne_top, fun hf => ?_⟩
  rw [gaussianPhaseExpansion_eq hab w hf, phaseOrder_wordIndex]
  exact sum_velocityTerms_le L (fun _ => gaussianPhaseExpansion_index_le _ _ _)
    (contDiff_gaussianPhaseMul b hf)

end KineticTheory.Boltzmann.AMUXY.JFA
