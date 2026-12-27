import PDEResLib.KineticTheory.Landau.Implosion.Construction.Augmented.Augmented

/-!
# Construction (BCGJVY §10.1): the uniform bounds `SolutionBounds` of the reformulation

Auxiliary for `system_of_augmented` (`Solution.lean`). From the uniform clause of `LWPHolds`
((10.77), Remark 10.3) and `A2_uniform`, the bounds `SolutionBounds` of `W₁ = F_E(G) − A₂(Ŵ₁)`,
`F̃_m = P_m G` for the regular family `G` of a global solution of (10.1), with one bound function
`C_s` chosen before `Ŵ₁` (by recursion on the time order `j`: the input bounds of order `< j`
enter the uniform clause and `A2_uniform`; the data bound is `b(N) = sup ‖F̃(0)‖_{Y^N_{η̄}}` over
the ball (9.36), Lemma C.13 and (9.44a)); `s = 0` by Fatou (`aug_YkNormSq_le_of_tendsto`).

`aug_solutionBounds_of` is proved (no `sorry`). Its former hypotheses (W14-D13: finiteness of
all time-derivative norms of `G` and `A₂(Ŵ₁)`, time-derivative bounds of `F_E`, `P_m`) follow
since 2026-11-17 from the classes `IsRegularFamily`, `IsMacroFamily` (all time orders).
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff Laplacian

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion

/-! ### Elementary norm facts -/

/-- `lapIter` commutes with negation. -/
theorem aug_lapIter_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ)
    (f : Vel 3 → F) : lapIter m (-f) = -lapIter m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [lapIter, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, InnerProductSpace.laplacian_neg]

/-- `‖−W‖_{Xⁿ_η} = ‖W‖_{Xⁿ_η}`. -/
theorem aug_XnNorm_neg (Wt : SpatialWeight) (n : ℕ) (η ϖ : ℝ) (W : MacroField) :
    XnNorm Wt n η ϖ (-W) = XnNorm Wt n η ϖ W := by
  have e1 : (fun Y => ((-W) Y).1) = -(fun Y => (W Y).1) := by funext Y; simp
  have e2 : (fun Y => ((-W) Y).2.1) = -(fun Y => (W Y).2.1) := by funext Y; simp
  have e3 : (fun Y => ((-W) Y).2.2) = -(fun Y => (W Y).2.2) := by funext Y; simp
  have hbase (X : Vel 3) : macroPair id id (-W) (-W) X = macroPair id id W W X := by
    rw [macroPair, macroPair, e1, e2, e3]
    simp only [id, Pi.neg_apply, inner_neg_neg, neg_mul_neg]
  have htop (X : Vel 3) : topPair n (-W) (-W) X = topPair n W W X := by
    unfold topPair
    split_ifs
    · rw [macroPair, macroPair, e1, e2, e3]
      simp only [aug_lapIter_neg, Pi.neg_apply, inner_neg_neg, neg_mul_neg]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [macroPair, e1, e2, e3, aug_lapIter_neg, fderiv_neg, neg_apply,
        inner_neg_neg, neg_mul_neg]
  apply congrArg Real.sqrt
  exact integral_congr_ae (Filter.Eventually.of_forall fun X => by simp only [htop X, hbase X])

/-- `‖a − b‖_{Xⁿ_η} ≲ ‖a‖_{Xᵐ_η} + ‖b‖_{Xᵐ_η}` for macro-regular `a, b` (`m = n` for even `n`,
the triangle inequality `XnNorm_add_le_bs`; `m = n + 5` for odd `n`, via `XnNorm_odd_le_bs`). -/
theorem aug_XnNorm_add_neg_le (Wt : SpatialWeight) (η : ℝ) (ϖ : ℕ → ℝ) (hϖ : ∀ n, 0 < ϖ n)
    (n : ℕ) : ∃ (m : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ a b : MacroField, IsMacroRegular η a →
      IsMacroRegular η b →
      XnNorm Wt n η (ϖ n) (a + -b) ≤ c * (XnNorm Wt m η (ϖ m) a + XnNorm Wt m η (ϖ m) b) := by
  have htri : ∀ k : ℕ, ∀ a b : MacroField, IsMacroRegular η a → IsMacroRegular η b →
      XnNorm Wt (2 * k) η (ϖ (2 * k)) (a + -b) ≤
        XnNorm Wt (2 * k) η (ϖ (2 * k)) a + XnNorm Wt (2 * k) η (ϖ (2 * k)) b := by
    intro k a b ha hb
    have h := XnNorm_add_le_bs Wt k η (hϖ (2 * k)).le ha (Background.CrossAux.isMacroRegular_neg hb)
    rwa [aug_XnNorm_neg] at h
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact ⟨2 * k, 1, zero_le_one, fun a b ha hb => by rw [one_mul]; exact htri k a b ha hb⟩
  · obtain ⟨C, hC0, hC⟩ := XnNorm_odd_le_bs Wt k η (hϖ (2 * k + 1)).le (hϖ (2 * k + 6))
    refine ⟨2 * (k + 3), C, hC0, fun a b ha hb => ?_⟩
    have e : 2 * k + 6 = 2 * (k + 3) := by ring
    refine (hC _ (Background.isMacroRegular_add_bs ha
      (Background.CrossAux.isMacroRegular_neg hb))).trans ?_
    rw [e]
    exact mul_le_mul_of_nonneg_left (htri (k + 3) a b ha hb) hC0

/-- `‖f + g‖_{Yᵏ_η} ≤ 2(‖f‖_{Yᵏ_η} + ‖g‖_{Yᵏ_η})` for phase-regular `f, g`. -/
theorem aug_YkNorm_add_le (B : Background) (Wt : SpatialWeight) {B' : Background}
    (hB : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) (ν : ℝ) (k : ℕ) (η : ℝ) {f g : PhaseFn}
    (hf : IsPhaseRegular η f) (hg : IsPhaseRegular η g) :
    B'.YkNorm Wt s ν k η (fun X V => f X V + g X V) ≤
      2 * (B'.YkNorm Wt s ν k η f + B'.YkNorm Wt s ν k η g) := by
  let A := B'.YkNormSq Wt s ν k η f
  let D := B'.YkNormSq Wt s ν k η g
  have hA : A ≠ ⊤ := (lwp_YkNormSq_lt_top B Wt ν k η B' hB s hs f hf).ne
  have hD : D ≠ ⊤ := (lwp_YkNormSq_lt_top B Wt ν k η B' hB s hs g hg).ne
  have h : B'.YkNormSq Wt s ν k η (fun X V => f X V + g X V) ≤ 2 * A + 2 * D :=
    YkNormSq_add_le B' Wt s ν k η (f := f) (g := g) hf.1 hg.1
  have h2 : (B'.YkNormSq Wt s ν k η (fun X V => f X V + g X V)).toReal ≤
      2 * A.toReal + 2 * D.toReal := by
    have h2A : (2 : ℝ≥0∞) * A ≠ ⊤ := ENNReal.mul_ne_top (by simp) hA
    have h2D : (2 : ℝ≥0∞) * D ≠ ⊤ := ENNReal.mul_ne_top (by simp) hD
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h2A, h2D⟩) h
    rwa [ENNReal.toReal_add h2A h2D, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofNat] at hreal
  unfold Background.YkNorm
  change Real.sqrt _ ≤ 2 * (Real.sqrt A.toReal + Real.sqrt D.toReal)
  obtain ⟨a, ha⟩ : ∃ a, a = A.toReal := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = D.toReal := ⟨_, rfl⟩
  rw [← ha, ← hb] at h2 ⊢
  have ha0 : 0 ≤ a := ha ▸ ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := hb ▸ ENNReal.toReal_nonneg
  refine (Real.sqrt_le_sqrt h2).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hb0, Real.sqrt_nonneg a, Real.sqrt_nonneg b,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- `‖g‖_{Yᵏ'_η} ≤ ‖g‖_{Yᵏ_η}` for `k' ≤ k` and phase-regular `g` (`0 < ν ≤ 1`). -/
theorem aug_YkNorm_mono_k (B : Background) (Wt : SpatialWeight) {B' : Background}
    (hB : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) {k' k : ℕ}
    (hk : k' ≤ k) (η : ℝ) {g : PhaseFn} (hg : IsPhaseRegular η g) :
    B'.YkNorm Wt s ν k' η g ≤ B'.YkNorm Wt s ν k η g := by
  unfold Background.YkNorm
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono
    (lwp_YkNormSq_lt_top B Wt ν k η B' hB s hs g hg).ne
    (YkNormSq_mono_k B' Wt s hν hν1 hk η g))

/-- The bound function of `aug_solutionBounds_of`, by strong recursion on the time order `j`:
`C_s(n, j, T) = Φ(n, j, T, (C_s(0, i, max T 0 + 1))_{i < j})`. -/
noncomputable def augRec (Φ : ℕ → ℕ → ℝ → (ℕ → ℝ) → ℝ) (j : ℕ) : ℕ → ℝ → ℝ :=
  fun n T => Φ n j T (fun i => if _h : i < j then augRec Φ i 0 (max T 0 + 1) else 0)
termination_by j
decreasing_by assumption

/-- `augRec Φ j n T` equals `Φ n j T (fun i => if _h : i < j then augRec Φ i 0 (max T 0 + 1) else
0)`. -/
theorem augRec_eq (Φ : ℕ → ℕ → ℝ → (ℕ → ℝ) → ℝ) (j n : ℕ) (T : ℝ) :
    augRec Φ j n T =
      Φ n j T (fun i => if _h : i < j then augRec Φ i 0 (max T 0 + 1) else 0) := by
  rw [augRec]

/-! ### The ball (9.36) -/

section Ball

variable {γ : ℝ} {hγ : 0 ≤ γ} {hc : LandauCoercive γ} {ht : LandauTrilinear γ} {B : Background}
  {Wt : SpatialWeight} {Par : Parameters B (landau γ hγ hc ht)}
  (H : MacroStability B (landau γ hγ hc ht) Wt Par)

/-- The ball (9.36) at scale `δ ≤ 1` lies in the decay ball of `A2_uniform`:
`e^{(2/3)ωs}‖Ŵ₁(s)‖_{X^{2k}_{η_}} ≤ δ^{2/3} ≤ 1`. -/
theorem aug_ball_decay {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ δ ^ (-ellR γ B.r))
    {W1hat : ℝ → MacroField}
    (hball : ∀ s, 0 ≤ s → H.X (2 * Par.k) Par.etaLow (W1hat s) <
      ((B.atScale (landau γ hγ hc ht) δ hR).eps (landau γ hγ hc ht) δ s) ^ (2 / 3 : ℝ)) :
    ∀ s, 0 ≤ s → Real.exp (2 / 3 * omega (landau γ hγ hc ht).γ B.r * s) *
      XnNorm Wt (2 * Par.k) Par.etaLow (H.ϖ (2 * Par.k) Par.etaLow) (W1hat s) ≤ 1 := by
  intro s hs
  have h := hball s hs
  have he : ((B.atScale (landau γ hγ hc ht) δ hR).eps (landau γ hγ hc ht) δ s) ^ (2 / 3 : ℝ) =
      δ ^ (2 / 3 : ℝ) * Real.exp (-(2 / 3 * omega (landau γ hγ hc ht).γ B.r * s)) := by
    show (δ * Real.exp (-(omega (landau γ hγ hc ht).γ B.r * s))) ^ (2 / 3 : ℝ) = _
    rw [Real.mul_rpow hδ.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  rw [he] at h
  have hX : H.X (2 * Par.k) Par.etaLow (W1hat s) =
      XnNorm Wt (2 * Par.k) Par.etaLow (H.ϖ (2 * Par.k) Par.etaLow) (W1hat s) := rfl
  rw [← hX]
  have hd : δ ^ (2 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by norm_num)
  have hE := Real.exp_pos (2 / 3 * omega (landau γ hγ hc ht).γ B.r * s)
  calc Real.exp (2 / 3 * omega (landau γ hγ hc ht).γ B.r * s) * H.X (2 * Par.k) Par.etaLow
        (W1hat s) ≤ Real.exp (2 / 3 * omega (landau γ hγ hc ht).γ B.r * s) *
        (δ ^ (2 / 3 : ℝ) * Real.exp (-(2 / 3 * omega (landau γ hγ hc ht).γ B.r * s))) :=
        mul_le_mul_of_nonneg_left h.le hE.le
    _ = δ ^ (2 / 3 : ℝ) := by
        rw [mul_comm, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 := hd

/-- **The data bound `b(N)`** (BCGJVY (9.40), Lemma C.13, (9.44a)): the datum
`F̃(0) = F̃_m(0) + F_M(W₁(0) + A₂(Ŵ₁)(0))` is phase-regular, with `‖F̃(0)‖_{Y^N_{η̄}} ≤ b(N)`
uniformly over the inputs `Ŵ₁` of the ball (9.36). -/
theorem aug_datum_bound {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ δ ^ (-ellR γ B.r))
    {W1in : MacroField} {Fmin : PhaseFn} (hW1r : IsMacroRegular (etaBar B.r) W1in)
    (hFr : IsPhaseRegular (etaBar B.r) Fmin) (N : ℕ) :
    ∃ b : ℝ, ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * Par.k) Par.etaLow (W1hat s) <
        ((B.atScale (landau γ hγ hc ht) δ hR).eps (landau γ hγ hc ht) δ s) ^ (2 / 3 : ℝ)) →
      IsPhaseRegular (etaBar B.r) (fun X V => Fmin X V +
        (B.atScale (landau γ hγ hc ht) δ hR).FM 0 (W1in + H.A2 W1hat 0) X V) ∧
      (B.atScale (landau γ hγ hc ht) δ hR).YkNorm Wt 0 Par.ν N (etaBar B.r) (fun X V =>
        Fmin X V + (B.atScale (landau γ hγ hc ht) δ hR).FM 0 (W1in + H.A2 W1hat 0) X V) ≤ b := by
  set B' := B.atScale (landau γ hγ hc ht) δ hR with hB'def
  have hB' : B.Sibling B' := sibling_atScale B (landau γ hγ hc ht) hR
  set m := N + 1
  obtain ⟨cF, CF, hcF, hFM⟩ := Background.YNorm_FM_comparable B Wt Par.ν Par.ν_pos m
    (by omega) (etaBar B.r) (H.ϖ (2 * m) (etaBar B.r)) (H.ϖ_pos _ _)
  obtain ⟨CA, hCA⟩ := H.A2_initial (2 * m)
  set ϖ := H.ϖ (2 * m) (etaBar B.r)
  refine ⟨2 * (B'.YkNorm Wt 0 Par.ν (2 * m) (etaBar B.r) Fmin + |CF| *
    (XnNorm Wt (2 * m) (etaBar B.r) ϖ W1in + |CA| * δ ^ (2 / 3 : ℝ))),
    fun W1hat hW1hat hball => ?_⟩
  have hA2r : IsMacroRegular (etaBar B.r) (H.A2 W1hat 0) := ((H.A2_solves W1hat hW1hat).1.2.1 0).1
  have hWs := Background.isMacroRegular_add_bs hW1r hA2r
  have hFMs := isPhaseRegular_FM B' le_rfl hWs
  have hF0 := isPhaseRegular_add hFr hFMs
  refine ⟨hF0, ?_⟩
  have hA2 : XnNorm Wt (2 * m) (etaBar B.r) ϖ (H.A2 W1hat 0) ≤ CA * δ ^ (2 / 3 : ℝ) :=
    hCA δ hδ hδ1 W1hat hW1hat fun s hs => (hball s hs).le
  have hX0 : 0 ≤ XnNorm Wt (2 * m) (etaBar B.r) ϖ (W1in + H.A2 W1hat 0) := Real.sqrt_nonneg _
  have hXadd := XnNorm_add_le_bs Wt m (etaBar B.r) (H.ϖ_pos (2 * m) (etaBar B.r)).le hW1r hA2r
  have h1 := aug_YkNorm_mono_k B Wt hB' le_rfl Par.ν_pos Par.ν_le_one
    (show N ≤ 2 * m by omega) (etaBar B.r) hF0
  have h2 := aug_YkNorm_add_le B Wt hB' le_rfl Par.ν (2 * m) (etaBar B.r) hFr hFMs
  have h3 := (hFM B' hB' 0 le_rfl _ hWs).2
  have hd : 0 ≤ δ ^ (2 / 3 : ℝ) := Real.rpow_nonneg hδ.le _
  refine h1.trans (h2.trans ?_)
  gcongr
  calc B'.YkNorm Wt 0 Par.ν (2 * m) (etaBar B.r) (B'.FM 0 (W1in + H.A2 W1hat 0))
      ≤ CF * XnNorm Wt (2 * m) (etaBar B.r) ϖ (W1in + H.A2 W1hat 0) := h3
    _ ≤ |CF| * XnNorm Wt (2 * m) (etaBar B.r) ϖ (W1in + H.A2 W1hat 0) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hX0
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (hXadd.trans (add_le_add le_rfl ?_)) (abs_nonneg _)
        exact hA2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hd)

/-- **The uniform clause of `LWPHolds` for the family `G`** ((10.77), Remark 10.3): for the
time order `i`, space order `n`, time `T` and bounds `Min` on the lower time derivatives of the
input, `‖∂_s^i G(s)‖_{Yⁿ_{η̄}} ≤ C` on `[0, T]`, uniformly over the inputs `Ŵ₁` of the ball (9.36),
for any jointly smooth `G` agreeing near each `s > 0` with the global solution `F̃` of (10.1)
(`g = 1`) from the datum `F̃_m(0) + F_M(W₁(0) + A₂(Ŵ₁)(0))`, provided its norms are finite for
`s > 0`. The uniform clause gives `s ∈ (0, max T 0 + 1)`; `s = 0` by Fatou. -/
theorem aug_uniform_G {ζ₁ ζ₂ c Cb : ℝ} (hL : LWPHolds H ζ₁ ζ₂ c Cb) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hR : 1 ≤ δ ^ (-ellR γ B.r)) {W1in : MacroField} {Fmin : PhaseFn}
    (hW1r : IsMacroRegular (etaBar B.r) W1in) (hFr : IsPhaseRegular (etaBar B.r) Fmin)
    (n i : ℕ) (T : ℝ) (Min : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * Par.k) Par.etaLow (W1hat s) <
        ((B.atScale (landau γ hγ hc ht) δ hR).eps (landau γ hγ hc ht) δ s) ^ (2 / 3 : ℝ)) →
      (∀ i' < i, ∀ s ∈ Icc 0 (max T 0 + 1),
        H.X 0 (etaBar B.r) (iterDtW i' W1hat s) ≤ Min i') →
      ∀ Ft : ℝ → PhaseFn, Ft 0 = (fun X V => Fmin X V +
        (B.atScale (landau γ hγ hc ht) δ hR).FM 0 (W1in + H.A2 W1hat 0) X V) →
      (∀ T', 0 < T' →
        IsAugmentedSolutionOn H (B.atScale (landau γ hγ hc ht) δ hR) δ 1 W1hat T' Ft ∧
        ∀ s ∈ Ico 0 T', ykL Wt (B.atScale (landau γ hγ hc ht) δ hR) Par s (Ft s) ≤ ζ₁) →
      ∀ G : ℝ → PhaseFn, PhaseCalc.SmT G →
      (∀ s, 0 < s → (B.atScale (landau γ hγ hc ht) δ hR).YkNormSq Wt s Par.ν n (etaBar B.r)
        (iterDtF i G s) < ⊤) →
      (∀ s, 0 < s → ∀ᶠ τ in 𝓝 s, G τ = Ft τ) →
      ∀ s ∈ Icc 0 T, (B.atScale (landau γ hγ hc ht) δ hR).YkNorm Wt s Par.ν n (etaBar B.r)
        (iterDtF i G s) ≤ C := by
  set B' := B.atScale (landau γ hγ hc ht) δ hR with hB'def
  have hB' : B.Sibling B' := sibling_atScale B (landau γ hγ hc ht) hR
  set T₁ := max T 0 + 1 with hT₁
  have hT₁0 : 1 ≤ T₁ := by rw [hT₁]; linarith [le_max_right T 0]
  obtain ⟨-, -, -, -, -, hU⟩ := hL
  obtain ⟨N, hN⟩ := hU 1 (Or.inr rfl) δ hδ hδ1 B' hB' n i T₁ Min
  obtain ⟨b, hb⟩ := aug_datum_bound H hδ hδ1 hR hW1r hFr N
  obtain ⟨C, hC⟩ := hN b
  refine ⟨max C 0, le_max_right _ _,
    fun W1hat hW1hat hball hMin Ft hFt0 hglob G hG hfin hGev s hs => ?_⟩
  obtain ⟨hF0r, hF0b⟩ := hb W1hat hW1hat hball
  have hT₁pos : (0 : ℝ) < T₁ := by linarith
  have hpos : ∀ σ ∈ Ioo 0 T₁, B'.YkNorm Wt σ Par.ν n (etaBar B.r) (iterDtF i G σ) ≤ C := by
    intro σ hσ
    have he : iterDtF i G σ = iterDtF i Ft σ := by
      funext X V
      exact Filter.EventuallyEq.iteratedDeriv_eq i
        ((hGev σ hσ.1).mono fun τ h => congrFun (congrFun h X) V)
    rw [he]
    exact hC _ hF0r hF0b W1hat hW1hat (fun _ => hball) hMin Ft (hglob T₁ hT₁pos).1 hFt0
      (hglob T₁ hT₁pos).2 σ hσ
  rcases hs.1.eq_or_lt with h0 | hs0
  · -- `s = 0`: Fatou along `uₖ = 1/(2(k + 1)) → 0`
    subst h0
    set u : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) / 2 with hu
    have hu0 : ∀ k, u k ∈ Ioo 0 T₁ := fun k => by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hk]; linarith [Nat.cast_nonneg (α := ℝ) k]
      refine ⟨by positivity, ?_⟩
      simp only [hu]; linarith [one_div_pos.2 hk]
    have hut : Tendsto u atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat).div_const (2 : ℝ)
      simpa only [zero_div] using h
    have hC0 : 0 ≤ C := (Real.sqrt_nonneg _).trans (hpos _ (hu0 0))
    have hsq : ∀ k, B'.YkNormSq Wt (u k) Par.ν n (etaBar B.r) (iterDtF i G (u k)) ≤
        ENNReal.ofReal (C ^ 2) := fun k => by
      have hfk := hfin (u k) (hu0 k).1
      have h1 := hpos (u k) (hu0 k)
      unfold Background.YkNorm at h1
      have h2 : (B'.YkNormSq Wt (u k) Par.ν n (etaBar B.r) (iterDtF i G (u k))).toReal ≤ C ^ 2 :=
        (Real.sqrt_le_left hC0).1 h1
      rw [← ENNReal.ofReal_toReal hfk.ne]
      exact ENNReal.ofReal_le_ofReal h2
    have hF := aug_YkNormSq_le_of_tendsto B' Wt Par.ν n (etaBar B.r) hG i hut
      (Filter.Eventually.of_forall hsq)
    unfold Background.YkNorm
    refine (Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal (sq_nonneg C) hF)).trans ?_
    rw [Real.sqrt_sq hC0]
    exact le_max_left _ _
  · exact (hpos s ⟨hs0, by linarith [hs.2, le_max_left T 0]⟩).trans (le_max_left _ _)

/-- **One step of `SolutionBounds`**: for given `n, j, T` and bounds `Min` on the lower time
derivatives of the input, a bound `C` for `‖∂_s^j W₁(s)‖_{Xⁿ_{η̄}} + ‖∂_s^j F̃_m(s)‖_{Yⁿ_{η̄}}` on
`[0, T]`, `W₁ = F_E(G) − A₂(Ŵ₁)`, `F̃_m = P_m G`, uniform over the inputs, the global solutions and
the regular families `G` agreeing with the solution. -/
theorem aug_step {ζ₁ ζ₂ c Cb : ℝ} (hL : LWPHolds H ζ₁ ζ₂ c Cb) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hR : 1 ≤ δ ^ (-ellR γ B.r)) {W1in : MacroField} {Fmin : PhaseFn}
    (hW1r : IsMacroRegular (etaBar B.r) W1in) (hFr : IsPhaseRegular (etaBar B.r) Fmin)
    (n j : ℕ) (T : ℝ) (Min : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * Par.k) Par.etaLow (W1hat s) <
        ((B.atScale (landau γ hγ hc ht) δ hR).eps (landau γ hγ hc ht) δ s) ^ (2 / 3 : ℝ)) →
      (∀ i' < j, ∀ s ∈ Icc 0 (max T 0 + 1),
        H.X 0 (etaBar B.r) (iterDtW i' W1hat s) ≤ Min i') →
      ∀ Ft : ℝ → PhaseFn, Ft 0 = (fun X V => Fmin X V +
        (B.atScale (landau γ hγ hc ht) δ hR).FM 0 (W1in + H.A2 W1hat 0) X V) →
      (∀ T', 0 < T' →
        IsAugmentedSolutionOn H (B.atScale (landau γ hγ hc ht) δ hR) δ 1 W1hat T' Ft ∧
        ∀ s ∈ Ico 0 T', ykL Wt (B.atScale (landau γ hγ hc ht) δ hR) Par s (Ft s) ≤ ζ₁) →
      ∀ G : ℝ → PhaseFn, IsRegularFamily (etaBar B.r) G → (∀ s, 0 < s → ∀ᶠ τ in 𝓝 s, G τ = Ft τ) →
      ∀ s ∈ Icc 0 T,
        H.X n (etaBar B.r) (iterDtW j (fun τ => (B.atScale (landau γ hγ hc ht) δ hR).FE τ
          (G τ) + -H.A2 W1hat τ) s) +
        (B.atScale (landau γ hγ hc ht) δ hR).YkNorm Wt s Par.ν n (etaBar B.r)
          (iterDtF j (fun τ => (B.atScale (landau γ hγ hc ht) δ hR).projMicro τ (G τ)) s) ≤
        C := by
  set B' := B.atScale (landau γ hγ hc ht) δ hR with hB'def
  have hB' : B.Sibling B' := sibling_atScale B (landau γ hγ hc ht) hR
  obtain ⟨m, cX, hcX0, hXtri⟩ := aug_XnNorm_add_neg_le Wt (etaBar B.r)
    (fun n => H.ϖ n (etaBar B.r)) (fun n => H.ϖ_pos n _) n
  obtain ⟨nX, KX, hKX⟩ := aug_FE_projMicro_dt_bound_pos B Wt H.ϖ Par.ν_pos hB' m j T
  obtain ⟨nY, KY, hKY⟩ := aug_FE_projMicro_dt_bound_pos B Wt H.ϖ Par.ν_pos hB' n j T
  obtain ⟨CA, hCA⟩ := H.A2_uniform m j (max T 0 + 1) Min
  have hUX := fun i => aug_uniform_G H hL hδ hδ1 hR hW1r hFr nX i T Min
  have hUY := fun i => aug_uniform_G H hL hδ hδ1 hR hW1r hFr nY i T Min
  choose CUX hCUX0 hCUX using hUX
  choose CUY hCUY0 hCUY using hUY
  set SX := ∑ i ∈ Finset.range (j + 1), CUX i
  set SY := ∑ i ∈ Finset.range (j + 1), CUY i
  have hSX : 0 ≤ SX := Finset.sum_nonneg fun i _ => hCUX0 i
  have hSY : 0 ≤ SY := Finset.sum_nonneg fun i _ => hCUY0 i
  refine ⟨cX * (|KX| * SX + |CA|) + |KY| * SY, by positivity,
    fun W1hat hW1hat hball hMin Ft hFt0 hglob G hG hGev s hs => ?_⟩
  have hfin : ∀ (n' i : ℕ) (σ : ℝ), 0 < σ →
      B'.YkNormSq Wt σ Par.ν n' (etaBar B.r) (iterDtF i G σ) < ⊤ := fun n' i σ hσ =>
    lwp_YkNormSq_lt_top B Wt Par.ν n' (etaBar B.r) B' hB' σ hσ.le _ ((hG.iterDt i).isPhaseRegular σ)
  have hMin' : ∀ i ∈ Finset.range (j + 1), ∀ i' < i, ∀ σ ∈ Icc 0 (max T 0 + 1),
      H.X 0 (etaBar B.r) (iterDtW i' W1hat σ) ≤ Min i' := fun i hi i' hi' =>
    hMin i' (lt_of_lt_of_le hi' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  -- the sums of the `Y`-norms of the time derivatives of `G`
  have hsum : ∀ (n' : ℕ) (CU : ℕ → ℝ),
      (∀ i ∈ Finset.range (j + 1), B'.YkNorm Wt s Par.ν n' (etaBar B.r) (iterDtF i G s) ≤
        CU i) → ∀ K : ℝ, K * ∑ i ∈ Finset.range (j + 1),
          B'.YkNorm Wt s Par.ν n' (etaBar B.r) (iterDtF i G s) ≤
        |K| * ∑ i ∈ Finset.range (j + 1), CU i := by
    intro n' CU hCU K
    have h0 : 0 ≤ ∑ i ∈ Finset.range (j + 1),
        B'.YkNorm Wt s Par.ν n' (etaBar B.r) (iterDtF i G s) :=
      Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
    exact (mul_le_mul_of_nonneg_right (le_abs_self K) h0).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hCU) (abs_nonneg K))
  have hGX : ∀ i ∈ Finset.range (j + 1),
      B'.YkNorm Wt s Par.ν nX (etaBar B.r) (iterDtF i G s) ≤ CUX i := fun i hi =>
    hCUX i W1hat hW1hat hball (hMin' i hi) Ft hFt0 hglob G hG.1
      (fun σ hσ => hfin nX i σ hσ) hGev s hs
  have hGY : ∀ i ∈ Finset.range (j + 1),
      B'.YkNorm Wt s Par.ν nY (etaBar B.r) (iterDtF i G s) ≤ CUY i := fun i hi =>
    hCUY i W1hat hW1hat hball (hMin' i hi) Ft hFt0 hglob G hG.1
      (fun σ hσ => hfin nY i σ hσ) hGev s hs
  -- splitting `∂_s^j W₁ = ∂_s^j F_E(G) − ∂_s^j A₂(Ŵ₁)`
  have hA2fam := (H.A2_solves W1hat hW1hat).1
  have hsplit : iterDtW j (fun τ => B'.FE τ (G τ) + -H.A2 W1hat τ) s =
      iterDtW j (fun τ => B'.FE τ (G τ)) s + -iterDtW j (H.A2 W1hat) s :=
    rf_iterDtW_add_neg (rf_contDiff_FE B' hG) hA2fam.1 j s
  have hT₁ : s ∈ Icc 0 (max T 0 + 1) := ⟨hs.1, by linarith [hs.2, le_max_left T 0]⟩
  have hA2b : H.X m (etaBar B.r) (iterDtW j (H.A2 W1hat) s) ≤ |CA| :=
    (hCA W1hat hW1hat (aug_ball_decay H hδ hδ1 hR hball) hMin s hT₁).trans (le_abs_self _)
  have hX1 : H.X n (etaBar B.r) (iterDtW j (fun τ => B'.FE τ (G τ) + -H.A2 W1hat τ) s) ≤
      cX * (|KX| * SX + |CA|) := by
    rw [hsplit]
    refine (hXtri _ _ (aug_FE_dt_regular_of B' hG j s) (hA2fam.2.2 j s hs.1)).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ hA2b) hcX0
    have hY0 : 0 ≤ B'.YkNorm Wt s Par.ν m (etaBar B.r)
        (iterDtF j (fun τ => B'.projMicro τ (G τ)) s) := Real.sqrt_nonneg _
    have h := hKX G hG s hs
    exact (le_add_of_nonneg_right hY0).trans (h.trans (hsum nX CUX hGX KX))
  have hY1 : B'.YkNorm Wt s Par.ν n (etaBar B.r)
      (iterDtF j (fun τ => B'.projMicro τ (G τ)) s) ≤ |KY| * SY := by
    have hX0 : 0 ≤ H.X n (etaBar B.r) (iterDtW j (fun τ => B'.FE τ (G τ)) s) :=
      Real.sqrt_nonneg _
    exact (le_add_of_nonneg_left hX0).trans ((hKY G hG s hs).trans (hsum nY CUY hGY KY))
  exact add_le_add hX1 hY1

/-- **`SolutionBounds` for the reformulation (§10.1).** For `δ ≤ 1`, data `W₁ⁱⁿ`, `F̃_mⁱⁿ` and
the constants of `LWPHolds`, there is a bound function `C_s` (chosen before `Ŵ₁`) such that for
every input `Ŵ₁` of the ball (9.36) with `InputBounds C_s`, every global solution `F̃` of (10.1)
(`g = 1`) from `F̃_mⁱⁿ + F_M(W₁ⁱⁿ + A₂(Ŵ₁)(0))` and every regular family `G` agreeing with `F̃` near
each `s > 0`, `W₁ = F_E(G) − A₂(Ŵ₁)` and `F̃_m = P_m G` satisfy `SolutionBounds`.

Since 2026-11-17 (design fixes 1, 3) the former hypotheses of W14-D13 follow from the classes:
finite `Yⁿ_{η̄}` norms of all `∂_s^i G(s)` (`IsRegularFamily` bounds all time orders,
`lwp_YkNormSq_lt_top`), the time-derivative bounds of `F_E(G)`, `P_m G`
(`aug_FE_dt_regular_of`, `aug_FE_projMicro_dt_bound_pos`) and the regularity of all
`∂_s^j A₂(Ŵ₁)(s)`, `s ≥ 0` (the last clause of `IsMacroFamily` in `A2_solves`). -/
theorem aug_solutionBounds_of {ζ₁ ζ₂ c Cb : ℝ} (hL : LWPHolds H ζ₁ ζ₂ c Cb) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ δ ^ (-ellR γ B.r)) {W1in : MacroField}
    {Fmin : PhaseFn} (hW1r : IsMacroRegular (etaBar B.r) W1in)
    (hFr : IsPhaseRegular (etaBar B.r) Fmin) :
    ∃ Cs : ℕ → ℕ → ℝ → ℝ, (∀ n j T, 0 ≤ Cs n j T) ∧
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * Par.k) Par.etaLow (W1hat s) <
        ((B.atScale (landau γ hγ hc ht) δ hR).eps (landau γ hγ hc ht) δ s) ^ (2 / 3 : ℝ)) →
      H.InputBounds Cs W1hat →
      ∀ Ft : ℝ → PhaseFn, Ft 0 = (fun X V => Fmin X V +
        (B.atScale (landau γ hγ hc ht) δ hR).FM 0 (W1in + H.A2 W1hat 0) X V) →
      (∀ T', 0 < T' →
        IsAugmentedSolutionOn H (B.atScale (landau γ hγ hc ht) δ hR) δ 1 W1hat T' Ft ∧
        ∀ s ∈ Ico 0 T', ykL Wt (B.atScale (landau γ hγ hc ht) δ hR) Par s (Ft s) ≤ ζ₁) →
      ∀ G : ℝ → PhaseFn, IsRegularFamily (etaBar B.r) G → (∀ s, 0 < s → ∀ᶠ τ in 𝓝 s, G τ = Ft τ) →
      H.SolutionBounds (B.atScale (landau γ hγ hc ht) δ hR) Cs
        (fun τ => (B.atScale (landau γ hγ hc ht) δ hR).FE τ (G τ) + -H.A2 W1hat τ)
        (fun τ => (B.atScale (landau γ hγ hc ht) δ hR).projMicro τ (G τ)) := by
  have hstep := aug_step H hL hδ hδ1 hR hW1r hFr
  choose Φ hΦ0 hΦ using hstep
  refine ⟨fun n j T => augRec Φ j n T, fun n j T => by
    show 0 ≤ augRec Φ j n T; rw [augRec_eq]; exact hΦ0 _ _ _ _,
    fun W1hat hW1hat hball hin Ft hFt0 hglob G hG hGev n j T s hs => ?_⟩
  show _ ≤ augRec Φ j n T
  rw [augRec_eq]
  refine hΦ n j T _ W1hat hW1hat hball (fun i' hi' σ hσ => ?_) Ft hFt0 hglob G hG hGev s hs
  rw [dif_pos hi']
  exact hin 0 i' (max T 0 + 1) σ hσ

end Ball

end KineticTheory.Landau.Implosion

end
