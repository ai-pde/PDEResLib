import PDEResearchLib.KineticTheory.Landau.Implosion.Bridge.A2.Representation.A2Sobolev

/-!
# Representation of part B's spaces, step 2: point evaluations and their smoothness

For `p = w.par η ϖ` and the level `2k`, the point values `W ↦ ∂ᵢW(X)` of radial test fields
(`|i| + 4 ≤ 2k`) extend to bounded maps `evalC i X : X^{2k}_{ℂ,η} → ℂ⁵` (`A2Sobolev`). We show
that `X ↦ evalC i X` is differentiable in the operator norm with derivative
`h ↦ Σₐ hₐ evalC (a :: i) X` (`hasFDerivAt_evalC`, from a second-order Taylor bound on test
fields extended by density), hence `C^m` for `|i| + m + 6 ≤ 2k` (`contDiff_evalC`).

The **representation** of `x ∈ X^{2k}_{ℂ,η}` is `repr x X = evalC 0 X x`; it is `C^m` for
`m + 6 ≤ 2k` and `repr (ofRad W) = W`. For a `C^m` curve `c : ℝ → X^{2k}_{ℂ,η}`, the function
`(s, X) ↦ repr (c s) X` is jointly `C^m` (`contDiff_repr_curve`).
-/

open MeasureTheory Real Set Filter Topology Asymptotics
open scoped ContDiff ENNReal

noncomputable section

namespace KineticTheory.Landau.Implosion.A2

open FluidEquations.CompressibleEuler.Implosion (ImplodingProfile R3)
open FluidEquations.CompressibleEuler.Implosion.LinearStability

/-- The tuple `(e_{i 0}, …, e_{i (j-1)})` of coordinate vectors of `ℝ³`. -/
local notation "𝐞[" i "]" => fun l => EuclideanSpace.single ((i : Fin _ → Fin 3) l) (1 : ℝ)

variable {P : ImplodingProfile} {χ : R3 → ℝ} (w : Phi1Weight P χ) (η : ℝ) {ϖ : ℝ} (hϖ : 0 < ϖ)
  (k : ℕ)

/-! ### The evaluation maps -/

/-- `W ↦ ∂ᵢW(X)` on `PreX`. -/
def evalPre {j : ℕ} (i : Fin j → Fin 3) (X : R3) :
    PreX (w.par η ϖ hϖ) (2 * k) →ₗ[ℂ] St5 where
  toFun W := iteratedFDeriv ℝ j (PreX.toFun W) X 𝐞[i]
  map_add' V W := by
    have h := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j) (x := X)
      (contDiff_infty.1 (show radialTest from V).2.1 j).contDiffAt
      (contDiff_infty.1 (show radialTest from W).2.1 j).contDiffAt
    exact congrArg (fun A => A 𝐞[i]) h
  map_smul' c W := by
    have h := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := j) (x := X) (a := c)
      (contDiff_infty.1 (show radialTest from W).2.1 j).contDiffAt
    exact congrArg (fun A => A 𝐞[i]) h

/-- **The evaluation `x ↦ ∂ᵢx(X)`** on `X^{2k}_{ℂ,η}` (for `|i| + 4 ≤ 2k`; `0` otherwise). -/
def evalC {j : ℕ} (i : Fin j → Fin 3) (X : R3) : XC (w.par η ϖ hϖ) (2 * k) →L[ℂ] St5 :=
  if h : j + 4 ≤ 2 * k then
    ((evalPre w η hϖ k i X).mkContinuous
      (Classical.choose (norm_iteratedFDeriv_apply_le_ofRad w η hϖ k (norm_nonneg X) j h))
      fun W => by
        have hs := (Classical.choose_spec
          (norm_iteratedFDeriv_apply_le_ofRad w η hϖ k (norm_nonneg X) j h)).2
            (show radialTest from W) i X le_rfl
        refine hs.trans (le_of_eq ?_)
        congr 1
        exact UniformSpace.Completion.norm_coe _).extend UniformSpace.Completion.toComplL
  else 0

variable {w η hϖ k}

/-- If `j + 4 ≤ 2 * k`, then `evalC w η hϖ k i X (ofRad W)` equals `iteratedFDeriv ℝ j (W : R3 →
St5) X 𝐞[i]`. -/
theorem evalC_ofRad {j : ℕ} (hj : j + 4 ≤ 2 * k) (i : Fin j → Fin 3) (X : R3)
    (W : radialTest) : evalC w η hϖ k i X (ofRad W) = iteratedFDeriv ℝ j (W : R3 → St5) X 𝐞[i] := by
  rw [evalC, dif_pos hj]
  exact ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) _

/-- Two continuous maps on `X^{2k}_{ℂ,η}` that agree on radial test fields agree. -/
theorem eq_of_ofRad {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : XC (w.par η ϖ hϖ) (2 * k) → E} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ W : radialTest, f (ofRad W) = g (ofRad W)) (x : XC (w.par η ϖ hϖ) (2 * k)) :
    f x = g x :=
  (denseRange_ofRad (w.par η ϖ hϖ) (2 * k)).induction_on (p := fun x => f x = g x) x
    (isClosed_eq hf hg) h

/-- A bound `‖F x‖ ≤ C ‖x‖` for continuous `F` extends from radial test fields. -/
theorem norm_le_of_ofRad {E : Type*} [SeminormedAddCommGroup E]
    {F : XC (w.par η ϖ hϖ) (2 * k) → E} (hF : Continuous F) {C : ℝ}
    (h : ∀ W : radialTest, ‖F (ofRad W)‖ ≤ C * ‖(ofRad W : XC (w.par η ϖ hϖ) (2 * k))‖)
    (x : XC (w.par η ϖ hϖ) (2 * k)) : ‖F x‖ ≤ C * ‖x‖ :=
  (denseRange_ofRad (w.par η ϖ hϖ) (2 * k)).induction_on (p := fun x => ‖F x‖ ≤ C * ‖x‖) x
    (isClosed_le hF.norm (continuous_const.mul continuous_norm)) h

/-! ### Taylor bound and differentiability

The calculus is done for the real-linear maps `evalR i X = evalC i X` (as `ℝ`-linear maps), since
Mathlib's instance search does not find `ContinuousSMul ℝ (X^{2k}_{ℂ,η} →L[ℂ] ℂ⁵)`. -/

/-- `evalC` as a real-linear map. -/
def evalR {j : ℕ} (i : Fin j → Fin 3) (X : R3) : XC (w.par η ϖ hϖ) (2 * k) →L[ℝ] St5 :=
  (evalC w η hϖ k i X).restrictScalars ℝ

/-- `evalR (w := w) (η := η) (hϖ := hϖ) (k := k) i X x` equals `evalC w η hϖ k i X x`. -/
theorem evalR_apply {j : ℕ} (i : Fin j → Fin 3) (X : R3) (x : XC (w.par η ϖ hϖ) (2 * k)) :
    evalR (w := w) (η := η) (hϖ := hϖ) (k := k) i X x = evalC w η hϖ k i X x := rfl

/-- The derivative `h ↦ Σₐ hₐ evalR (a :: i) X`. -/
def dEvalR {j : ℕ} (i : Fin j → Fin 3) (X : R3) :
    R3 →L[ℝ] (XC (w.par η ϖ hϖ) (2 * k) →L[ℝ] St5) :=
  ∑ a : Fin 3, (EuclideanSpace.proj a : R3 →L[ℝ] ℝ).smulRight (evalR (Fin.cons a i) X)

/-- `dEvalR (w := w) (η := η) (hϖ := hϖ) (k := k) i X h` expands as the sum `∑ a : Fin 3, h a •
evalR (Fin.cons a i) X`. -/
theorem dEvalR_apply {j : ℕ} (i : Fin j → Fin 3) (X h : R3) :
    dEvalR (w := w) (η := η) (hϖ := hϖ) (k := k) i X h =
      ∑ a : Fin 3, h a • evalR (Fin.cons a i) X := by
  simp [dEvalR]

/-- `v = Σₐ vₐ eₐ` in `ℝ³`. -/
theorem eq_sum_single (v : R3) : v = ∑ a : Fin 3, v a • EuclideanSpace.single a (1 : ℝ) := by
  ext b
  simp [Finset.sum_apply, Pi.single_apply]

/-- If `W` is of differentiability order `j + 1`, then `fderiv ℝ (fun x => iteratedFDeriv ℝ j W x
𝐞[i]) Y v` expands as the sum `∑ a : Fin 3, v a • iteratedFDeriv ℝ (j + 1) W Y 𝐞[Fin.cons a i]`.
-/
theorem fderiv_iteratedFDeriv_apply_eq_sum {W : R3 → St5} {j : ℕ} (hW : ContDiff ℝ (j + 1) W)
    (i : Fin j → Fin 3) (Y v : R3) :
    fderiv ℝ (fun x => iteratedFDeriv ℝ j W x 𝐞[i]) Y v =
      ∑ a : Fin 3, v a • iteratedFDeriv ℝ (j + 1) W Y 𝐞[Fin.cons a i] := by
  conv_lhs => rw [eq_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  exact congrArg _ (HyperbolicEquations.iteratedFDeriv_cons_apply
    ((hW.differentiable_iteratedFDeriv (by norm_cast; omega)) Y) a i).symm

/-- The first-order Taylor remainder of `∂ᵢW` along a segment, for a smooth `W` whose
second derivatives `∂_{ba}∂ᵢW` are bounded by `M` on the segment. -/
theorem taylor_iteratedFDeriv_apply_le {W : R3 → St5} {j : ℕ} (hW : ContDiff ℝ (j + 1 + 1) W)
    (i : Fin j → Fin 3) (X h : R3) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b : Fin 3,
      ‖iteratedFDeriv ℝ (j + 1 + 1) W (X + t • h) 𝐞[Fin.cons b (Fin.cons a i)]‖ ≤ M) :
    ‖iteratedFDeriv ℝ j W (X + h) 𝐞[i] - iteratedFDeriv ℝ j W X 𝐞[i] -
        ∑ a : Fin 3, h a • iteratedFDeriv ℝ (j + 1) W X 𝐞[Fin.cons a i]‖ ≤
      9 * M * ‖h‖ ^ 2 := by
  have hG : ∀ {l : ℕ} (i' : Fin l → Fin 3), l + 1 ≤ j + 1 + 1 →
      ContDiff ℝ 1 (fun x => iteratedFDeriv ℝ l W x 𝐞[i']) := fun i' hl =>
    (ContinuousMultilinearMap.apply ℝ (fun _ => R3) St5 𝐞[i']).contDiff.comp
      (hW.iteratedFDeriv_right (by norm_cast; omega))
  have hpath : ∀ t : ℝ, HasDerivAt (fun s : ℝ => X + s • h) h t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const h).const_add X
  -- derivative of `t ↦ ∂ᵢ'W(X + th)`
  have hder : ∀ {l : ℕ} (i' : Fin l → Fin 3), l + 1 ≤ j + 1 + 1 → ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ l W (X + s • h) 𝐞[i'])
        (∑ a : Fin 3, h a • iteratedFDeriv ℝ (l + 1) W (X + t • h) 𝐞[Fin.cons a i']) t := by
    intro l i' hl t
    have h1 := ((hG i' hl).differentiable one_ne_zero (X + t • h)).hasFDerivAt.comp_hasDerivAt t
      (hpath t)
    rwa [fderiv_iteratedFDeriv_apply_eq_sum (hW.of_le (by norm_cast))] at h1
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩ 0 0)
  -- `‖∂ₐ∂ᵢW(X + th) − ∂ₐ∂ᵢW(X)‖ ≤ 3M‖h‖ t`
  have hstep : ∀ a : Fin 3, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ (j + 1) W (X + t • h) 𝐞[Fin.cons a i] -
          iteratedFDeriv ℝ (j + 1) W X 𝐞[Fin.cons a i]‖ ≤ 3 * M * ‖h‖ * t := by
    intro a t ht
    have hd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt
        (fun s : ℝ => iteratedFDeriv ℝ (j + 1) W (X + s • h) 𝐞[Fin.cons a i])
        (∑ b : Fin 3, h b • iteratedFDeriv ℝ (j + 1 + 1) W (X + s • h)
          𝐞[Fin.cons b (Fin.cons a i)]) (Icc 0 t) s :=
      fun s _ => (hder _ le_rfl s).hasDerivWithinAt
    have hb : ∀ s ∈ Ico (0 : ℝ) t,
        ‖∑ b : Fin 3,
          h b • iteratedFDeriv ℝ (j + 1 + 1) W (X + s • h) 𝐞[Fin.cons b (Fin.cons a i)]‖ ≤
          3 * M * ‖h‖ := by
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans ht.2⟩
      refine (norm_sum_le _ _).trans ?_
      calc ∑ b : Fin 3,
            ‖h b • iteratedFDeriv ℝ (j + 1 + 1) W (X + s • h) 𝐞[Fin.cons b (Fin.cons a i)]‖
          ≤ ∑ _b : Fin 3, ‖h‖ * M := Finset.sum_le_sum fun b _ => by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul
                (abs_coord_le h b) (hM s hs' a b) (norm_nonneg _)
              (norm_nonneg _)
        _ = 3 * M * ‖h‖ := by simp; ring
    have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb t ⟨ht.1, le_rfl⟩
    simpa [sub_zero, zero_smul, add_zero] using this
  -- the remainder `ψ(t) = ∂ᵢW(X + th) − t Σₐ hₐ ∂ₐ∂ᵢW(X)`
  set v₀ := ∑ a : Fin 3, h a • iteratedFDeriv ℝ (j + 1) W X 𝐞[Fin.cons a i]
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s : ℝ => iteratedFDeriv ℝ j W (X + s • h) 𝐞[i] - s • v₀)
      ((∑ a : Fin 3, h a • iteratedFDeriv ℝ (j + 1) W (X + t • h) 𝐞[Fin.cons a i]) - v₀)
        (Icc 0 1) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ j W (X + s • h) 𝐞[i] - s • v₀)
        ((∑ a : Fin 3, h a • iteratedFDeriv ℝ (j + 1) W (X + t • h) 𝐞[Fin.cons a i]) -
          (1 : ℝ) • v₀) t :=
      (hder i (by omega) t).sub ((hasDerivAt_id' t).smul_const v₀)
    rw [one_smul] at h1
    exact h1.hasDerivWithinAt
  have hb : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖(∑ a : Fin 3, h a • iteratedFDeriv ℝ (j + 1) W (X + t • h) 𝐞[Fin.cons a i]) - v₀‖ ≤
        9 * M * ‖h‖ ^ 2 := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a : Fin 3, ‖h a • iteratedFDeriv ℝ (j + 1) W (X + t • h) 𝐞[Fin.cons a i] -
          h a • iteratedFDeriv ℝ (j + 1) W X 𝐞[Fin.cons a i]‖
        ≤ ∑ _a : Fin 3, ‖h‖ * (3 * M * ‖h‖ * 1) := Finset.sum_le_sum fun a _ => by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs]
          refine mul_le_mul
              (abs_coord_le h a) ((hstep a t ht').trans ?_)
            (norm_nonneg _) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left ht'.2 (by positivity)
      _ = 9 * M * ‖h‖ ^ 2 := by simp; ring
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 ⟨zero_le_one, le_rfl⟩
  simpa [one_smul, sub_zero, zero_smul, add_zero, sub_right_comm] using this

/-- **The Taylor bound for `evalR`**: for `‖X‖ ≤ R`, `‖h‖ ≤ 1` and `|i| + 6 ≤ 2k`,
`‖evalR i (X + h) − evalR i X − dEvalR i X h‖ ≤ C ‖h‖²`. -/
theorem exists_taylor_evalC {j : ℕ} (hj : j + 6 ≤ 2 * k) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin j → Fin 3) (X h : R3), ‖X‖ ≤ R → ‖h‖ ≤ 1 →
      ‖evalR (w := w) (η := η) (hϖ := hϖ) (k := k) i (X + h) - evalR i X - dEvalR i X h‖ ≤
        C * ‖h‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ :=
    norm_iteratedFDeriv_apply_le_ofRad w η hϖ k (R := R + 1) (by linarith) (j + 2) (by omega)
  refine ⟨9 * C, by positivity, fun i X h hX hh => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hcont : Continuous fun x : XC (w.par η ϖ hϖ) (2 * k) =>
      ((evalR (w := w) (η := η) (hϖ := hϖ) (k := k) i (X + h) - evalR i X - dEvalR i X h :
        XC (w.par η ϖ hϖ) (2 * k) →L[ℝ] St5) x) :=
    ContinuousLinearMap.continuous _
  refine norm_le_of_ofRad hcont (fun W => ?_) x
  have e : ∀ a : Fin 3, evalC w η hϖ k (Fin.cons a i) X (ofRad W) =
      iteratedFDeriv ℝ (j + 1) (W : R3 → St5) X 𝐞[Fin.cons a i] := fun a =>
        evalC_ofRad (by omega) _ _ _
  have e2 : ((evalR (w := w) (η := η) (hϖ := hϖ) (k := k) i (X + h) - evalR i X -
      dEvalR i X h : XC (w.par η ϖ hϖ) (2 * k) →L[ℝ] St5) (ofRad W)) =
      iteratedFDeriv ℝ j (W : R3 → St5) (X + h) 𝐞[i] - iteratedFDeriv ℝ j (W : R3 → St5) X 𝐞[i] -
        ∑ a : Fin 3, h a • iteratedFDeriv ℝ (j + 1) (W : R3 → St5) X 𝐞[Fin.cons a i] := by
    simp [dEvalR_apply, evalR_apply, e, evalC_ofRad (show j + 4 ≤ 2 * k by omega)]
  rw [e2]
  have hM : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b : Fin 3,
      ‖iteratedFDeriv ℝ (j + 1 + 1) (W : R3 → St5) (X + t • h) 𝐞[Fin.cons b (Fin.cons a i)]‖ ≤
        C * ‖(ofRad W : XC (w.par η ϖ hϖ) (2 * k))‖ := by
    intro t ht a b
    refine hC W _ _ ((norm_add_le _ _).trans ?_)
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    have : t * ‖h‖ ≤ 1 := by nlinarith [ht.2, norm_nonneg h]
    linarith
  have := taylor_iteratedFDeriv_apply_le (contDiff_infty.1 W.2.1 (j + 1 + 1)) i X h hM
  calc _ ≤ 9 * (C * ‖(ofRad W : XC (w.par η ϖ hϖ) (2 * k))‖) * ‖h‖ ^ 2 := this
    _ = _ := by ring

/-- **Differentiability of the evaluations** in the operator norm. -/
theorem hasFDerivAt_evalR {j : ℕ} (hj : j + 6 ≤ 2 * k) (i : Fin j → Fin 3) (X : R3) :
    HasFDerivAt (fun Y => evalR (w := w) (η := η) (hϖ := hϖ) (k := k) i Y) (dEvalR i X) X := by
  obtain ⟨C, hC0, hC⟩ := exists_taylor_evalC (w := w) (η := η) (hϖ := hϖ) hj (norm_nonneg X)
  refine (hasFDerivAt_iff_isLittleO_nhds_zero (𝕜 := ℝ)
    (f := fun Y => evalR (w := w) (η := η) (hϖ := hϖ) (k := k) i Y) (f' := dEvalR i X)
    (x := X)).2 ?_
  have hO : (fun h : R3 => evalR (w := w) (η := η) (hϖ := hϖ) (k := k) i (X + h) -
      evalR i X - dEvalR i X h) =O[𝓝 0] fun h => ‖h‖ ^ 2 := by
    refine IsBigO.of_bound C ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : R3) one_pos] with h hh
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    rw [Real.norm_of_nonneg (by positivity)]
    exact hC i X h le_rfl hh
  exact hO.trans_isLittleO (isLittleO_norm_pow_id one_lt_two)

/-- **Smoothness of the evaluations**: `X ↦ evalC i X` is `C^m` for `|i| + m + 6 ≤ 2k`. -/
theorem contDiff_evalR (m : ℕ) : ∀ {j : ℕ} (i : Fin j → Fin 3), j + m + 6 ≤ 2 * k →
    ContDiff ℝ m fun X => evalR (w := w) (η := η) (hϖ := hϖ) (k := k) i X := by
  induction m with
  | zero =>
    intro j i hj
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun X =>
      (hasFDerivAt_evalR (by omega) i X).continuousAt)
  | succ m ih =>
    intro j i hj
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun X => dEvalR i X, ?_, fun X => hasFDerivAt_evalR (by omega) i X⟩
    have hd : (fun X => dEvalR (w := w) (η := η) (hϖ := hϖ) (k := k) i X) = fun X =>
        ∑ a : Fin 3, ContinuousLinearMap.smulRightL ℝ R3 _ (EuclideanSpace.proj a)
          (evalR (Fin.cons a i) X) := by
      funext X; simp [dEvalR]
    rw [hd]
    refine ContDiff.sum fun a _ => ?_
    exact (ContinuousLinearMap.contDiff _).comp (ih (Fin.cons a i) (by omega))

/-! ### The representation -/

/-- **The representation** `x ↦ (X ↦ x(X))` of `X^{2k}_{ℂ,η}`. -/
def repr (x : XC (w.par η ϖ hϖ) (2 * k)) : R3 → St5 :=
  fun X => evalC w η hϖ k (Fin.elim0 : Fin 0 → Fin 3) X x

/-- If `2 ≤ k`, then `repr (w := w) (η := η) (hϖ := hϖ) (k := k) (ofRad W)` equals `W`. -/
theorem repr_ofRad (hk : 2 ≤ k) (W : radialTest) :
    repr (w := w) (η := η) (hϖ := hϖ) (k := k) (ofRad W) = W := by
  funext X
  rw [repr, evalC_ofRad (by omega), iteratedFDeriv_zero_apply]

/-- If `m + 6 ≤ 2 * k`, then `repr x` is of differentiability order `m`. -/
theorem contDiff_repr {m : ℕ} (hm : m + 6 ≤ 2 * k) (x : XC (w.par η ϖ hϖ) (2 * k)) :
    ContDiff ℝ m (repr x) :=
  (contDiff_evalR m (Fin.elim0 : Fin 0 → Fin 3) (by omega)).clm_apply contDiff_const

/-- **Joint smoothness**: for a `C^m` curve `c` in `X^{2k}_{ℂ,η}`, `(s, X) ↦ c(s)(X)` is `C^m`
(`m + 6 ≤ 2k`). -/
theorem contDiff_repr_curve {m : ℕ} (hm : m + 6 ≤ 2 * k)
    {c : ℝ → XC (w.par η ϖ hϖ) (2 * k)} (hc : ContDiff ℝ m c) :
    ContDiff ℝ m fun q : ℝ × R3 => repr (c q.1) q.2 :=
  ((contDiff_evalR m (Fin.elim0 : Fin 0 → Fin 3) (by omega)).comp contDiff_snd).clm_apply
    (hc.comp contDiff_fst)

end KineticTheory.Landau.Implosion.A2
