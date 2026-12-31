import PDEResLib.KineticTheory.Landau.Implosion.Bridge.Fields.FiniteRank
import PDEResLib.KineticTheory.Landau.Implosion.Bridge.Fields.Density
import PDEResLib.KineticTheory.Landau.Implosion.CollisionEnergy.Lemma65
import PDEResLib.KineticTheory.Landau.Implosion.Construction.InitialData.Background

/-!
# The bridge to part B: standard data and part B's estimates on test fields

Part of `KineticTheory/Landau/Implosion/Bridge/All.lean`. Section 4: the standard weight, data and
parameters (`stdWt`, `stdData`, `stdK`, `stdEtaLow`, `stdParams`); section 4b: part B's
estimates on real radial test fields (admissible operators for the density argument, the compact
part, localized `L²` mass, (9.8), (4.18) and (4.5c) on test fields).
-/

open PDEResLib (bracket bracket_pos continuous_bracket_rpow one_le_bracket)
open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff ComplexConjugate Laplacian

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion (ImplodingProfile R3)
open FluidEquations.CompressibleEuler.Implosion.LinearStability (St5 embL embed opE partUL compL
  topInner embL_u embL_3 embL_4 opE_embed radialTest IsRealField IsRadialField xInner xNormSq
  l2Inner wInner Phi1Weight IsRadialCutoff limBg LEs LE coercivity_strong_LE
  exists_mul_integral_closedBall_norm_sq_le lamEta_pos xInner_self_eq uIdx wNormSq wt
      continuous_wInner
  integrable_wInner hasCompactSupport_pd contDiff_pd ofRad ofRadL XC one_le_Rs inner_eq_sum
  continuous_wNormSq' wNormSq_nonneg norm_wInner_le_amgm wInner_self hasCompactSupport_opE
  contDiff_LEs_sub_LE LEs_sub_LE_le hasCompactSupport_lapIter lap_eq_laplacian
  coercivity_critical_varpi)
open FluidEquations.CompressibleEuler.Implosion.LinearStability renaming etaBar → etaBarB
open FluidEquations.CompressibleEuler.Implosion.LinearStability (jet jet_mono contDiff_opE
 coeffSmooth_modBg coeffSmooth_limBg jet_LEs_le jet_LE_le contDiff_cutoffR inner_ofRad
 norm_ofRad_sq)
open FluidEquations.CompressibleEuler.Implosion (cutoffR)

/-! ### 4. The standard weight, data and parameters -/

section Standard

variable (P : ImplodingProfile)

/-- `χ = stdCutoff` is a radial cutoff in the sense of part B. -/
theorem isRadialCutoff_stdCutoff (P : ImplodingProfile) : IsRadialCutoff stdCutoff :=
  Background.isRadialCutoff (stdBackground P)

/-- The weight `φ₁` of Lemma 4.1 for the profile and the standard cutoff (part B,
`exists_phi1Weight`). -/
def stdWeight : Phi1Weight P stdCutoff :=
  Classical.choice (FluidEquations.CompressibleEuler.Implosion.LinearStability.exists_phi1Weight P
    (isRadialCutoff_stdCutoff P))

/-- **The spatial weight** of the kinetic framework: `φ₁` of Lemma 4.1. -/
def stdWt : SpatialWeight := (stdWeight P).toSpatialWeight

/-- The threshold `k₀` of Theorem 4.2 / Proposition 4.6. -/
def stdK0 : ℕ :=
  Classical.choose (nonempty_compactData P (isRadialCutoff_stdCutoff P) (stdWeight P) P.r_le_two)

/-- The regularity index `k = max(k_L, k₀)`. -/
def stdK : ℕ := max kL (stdK0 P)

/-- `kL` is bounded above by `stdK P`. -/
theorem kL_le_stdK : kL ≤ stdK P := le_max_left _ _

/-- The decay exponent `η_` of `mkParameters` (midpoint of the window (9.6)). -/
def stdEtaLow (γ : ℝ) : ℝ :=
  etaBar P.r - (4 * omega γ P.r * P.r + (1 + omega γ P.r) * P.r / 2) / 2

/-- If `Admissible γ P.r`, then `stdEtaLow P γ` belongs to `Ico (-6) (etaBarB P)`. -/
theorem stdEtaLow_mem {γ : ℝ} (hadm : Admissible γ P.r) : stdEtaLow P γ ∈
    Ico (-6) (etaBarB P) := by
  have h1 := hadm.omega_pos
  have h2 := hadm.omega_lt_one_seventh
  have h3 := hadm.one_lt_r
  have h4 := hadm.r_lt_four_thirds
  have e : etaBarB P = etaBar P.r := rfl
  rw [e]
  unfold stdEtaLow etaBar
  constructor <;> nlinarith

/-- The finite-rank data of Proposition 4.6 at `(η_, k)`. -/
def stdData {γ : ℝ} (hadm : Admissible γ P.r) :
    CompactData (stdWeight P) (stdEtaLow P γ) (stdK P) :=
  Classical.choice ((Classical.choose_spec (nonempty_compactData P (isRadialCutoff_stdCutoff P)
    (stdWeight P) P.r_le_two)).2 _ (stdEtaLow_mem P hadm) _ (le_max_right _ _))

/-- **The compact operator `K_k`** (Prop. 4.6) on real macro fields. -/
def stdKop {γ : ℝ} (hadm : Admissible γ P.r) : MacroField →ₗ[ℝ] MacroField :=
  finRankK (stdEtaLow P γ) (stdData P hadm).M (stdData P hadm).g (stdData P hadm).h

/-- **`L_{E,s}`** (3.9c) of a background, on real macro fields. -/
def stdLEs (B' : KineticTheory.Implosion.Background) (s : ℝ) : MacroField → MacroField :=
  eulerOp B'.euler s

/-- **`L_E`** (3.10) on real macro fields. -/
def stdLE : MacroField → MacroField := eulerOp (limBg P) 0

variable {γ : ℝ} (hadm : Admissible γ P.r) (hc : LandauCoercive γ) (ht : LandauTrilinear γ)

/-- The Landau collision operator (for admissible `γ`). -/
abbrev landauOf : CollisionOperator := landau γ (nonneg_of_sqrt3_lt hadm.sqrt3_lt.le) hc ht

/-- A threshold `ν_k` of Lemma 6.5 (`landau_hk_coercive`) at order `2k + 2`. -/
def nuThr (η : ℝ) : ℝ :=
  Classical.choose (landau_hk_coercive (nonneg_of_sqrt3_lt hadm.sqrt3_lt.le) hc ht (stdBackground P)
    (stdWt P) (2 * stdK P + 2) η)

/-- The viscosity threshold lies in $(0,1]$, and the standard background satisfies `YCoerciveAt`
for every positive viscosity up to this threshold. -/
theorem nuThr_spec (η : ℝ) : 0 < nuThr P hadm hc ht η ∧ nuThr P hadm hc ht η ≤ 1 ∧
    ∀ ν, 0 < ν → ν ≤ nuThr P hadm hc ht η →
      (stdBackground P).YCoerciveAt (landauOf P hadm hc ht) (stdWt P) hc.const ν
        (2 * stdK P + 2) η :=
  Classical.choose_spec (landau_hk_coercive (nonneg_of_sqrt3_lt hadm.sqrt3_lt.le) hc ht
    (stdBackground P) (stdWt P) (2 * stdK P + 2) η)

/-- `ν = min(ν_k(η_), ν_k(η̄))`. -/
def stdNu : ℝ := min (nuThr P hadm hc ht (stdEtaLow P γ)) (nuThr P hadm hc ht (etaBar P.r))

/-- `stdNu P hadm hc ht` is positive. -/
theorem stdNu_pos : 0 < stdNu P hadm hc ht :=
  lt_min (nuThr_spec P hadm hc ht _).1 (nuThr_spec P hadm hc ht _).1

/-- `stdNu P hadm hc ht` is bounded above by `1`. -/
theorem stdNu_le_one : stdNu P hadm hc ht ≤ 1 :=
  (min_le_left _ _).trans (nuThr_spec P hadm hc ht _).2.1

/-- **The parameters**: `mkParameters` with `k = max(k_L, k₀)` and `ν = stdNu`. -/
def stdParams : Parameters (stdBackground P) (landauOf P hadm hc ht) :=
  mkParameters (stdBackground P) (landauOf P hadm hc ht) hadm.omega_pos hadm.omega_lt_one_seventh
    (stdK P) (stdNu P hadm hc ht) (stdNu_pos P hadm hc ht) (stdNu_le_one P hadm hc ht)

/-- `(stdParams P hadm hc ht).k` equals `stdK P`. -/
@[simp] theorem stdParams_k : (stdParams P hadm hc ht).k = stdK P := rfl

/-- `(stdParams P hadm hc ht).etaLow` equals `stdEtaLow P γ`. -/
@[simp] theorem stdParams_etaLow : (stdParams P hadm hc ht).etaLow = stdEtaLow P γ := rfl

/-- **`ν ≤ ν_k`** (Theorem 6.3, (9.9)) for the standard parameters. -/
theorem stdParams_nuAdmissible : (stdParams P hadm hc ht).NuAdmissible (stdWt P) hc.const :=
  ⟨(nuThr_spec P hadm hc ht _).2.2 _ (stdNu_pos P hadm hc ht) (min_le_left _ _),
    (nuThr_spec P hadm hc ht _).2.2 _ (stdNu_pos P hadm hc ht) (min_le_right _ _)⟩

end Standard

/-- The threshold `R₀₁` of part B's weight condition (4.2a) for the standard weight, raised to
at least `1` (the field `MacroStability.R01`). -/
def stdR01 (P : ImplodingProfile) : ℝ := max 1 (stdWeight P).R01

/-! ### 4b. Part B's estimates on real radial test fields -/

section Tests

variable (P : ImplodingProfile) {γ : ℝ} (hadm : Admissible γ P.r) (hc : LandauCoercive γ)
  (ht : LandauTrilinear γ)

/-- Part C's `R_s` is part B's `Rs R₀ c̄_x s`. -/
theorem _root_.KineticTheory.Implosion.Background.Rs_eq (B' : KineticTheory.Implosion.Background)
    (s : ℝ) : B'.Rs s = FluidEquations.CompressibleEuler.Implosion.Rs B'.R0 B'.P.cx s := by
  simp only [Background.Rs, FluidEquations.CompressibleEuler.Implosion.Rs,
    FluidEquations.CompressibleEuler.Implosion.ImplodingProfile.cx]
  rw [show s / B'.P.r = 1 / B'.P.r * s by ring]

/-- `macroToSt5` preserves subtraction. -/
theorem macroToSt5_sub (A B : MacroField) : macroToSt5 (A - B) = macroToSt5 A - macroToSt5 B :=
  funext fun X ↦ map_sub embL (A X) (B X)

/-- `eulerOp` is additive on differentiable fields (via part B's `opE`, `opE_add'`, `opE_smul'`). -/
theorem eulerOp_sub (bg : FluidEquations.CompressibleEuler.Implosion.Background) (s : ℝ)
    {f g : MacroField} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    eulerOp bg s (f - g) = eulerOp bg s f - eulerOp bg s g := by
  have hd : ∀ {W : MacroField}, Differentiable ℝ W → Differentiable ℝ (macroToSt5 W) :=
    fun hW ↦ embL.differentiable.comp hW
  have e : macroToSt5 (eulerOp bg s (f - g)) = macroToSt5 (eulerOp bg s f - eulerOp bg s g) := by
    rw [macroToSt5_sub, macroToSt5_eulerOp _ _ (hf.sub hg), macroToSt5_eulerOp _ _ hf,
      macroToSt5_eulerOp _ _ hg, macroToSt5_sub, sub_eq_add_neg, ← neg_one_smul ℂ (macroToSt5 g),
      FluidEquations.CompressibleEuler.Implosion.LinearStability.opE_add' _ _ (hd hf)
        ((hd hg).const_smul _),
      FluidEquations.CompressibleEuler.Implosion.LinearStability.opE_smul' _ _ (hd hg),
      neg_one_smul, ← sub_eq_add_neg]
  simpa using congrArg st5ToMacro e

/-- `L_E` is additive on differentiable fields. -/
theorem stdLE_sub {f g : MacroField} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    stdLE P (f - g) = stdLE P f - stdLE P g :=
  eulerOp_sub _ _ hf hg

/-- **Proposition 4.10 on real radial test fields, even orders** (proved from part B's
`LEs_sub_LE_le` with `η̲ = η`): the `error` field of `MacroStability` holds on the dense class of
real radial test fields for all `n = 2j` (for `j = 0`, part C's `X⁰` norm carries the factor
`1 + ϖ`, `XnInner_zero_eq`), with a constant uniform over all siblings `B'` (`R₀ ≥ 1`) and
`s ≥ 0`. -/
theorem bridge_error_test (j : ℕ) (η : ℝ)
    (hη : η ∈ Icc (stdEtaLow P γ) (etaBar P.r)) : ∃ C : ℝ,
    ∀ B', (stdBackground P).Sibling B' → ∀ s, 0 ≤ s → ∀ W ∈ radialTest, IsRealField W →
      XnNorm (stdWt P) (2 * j) η (stdData P hadm).ϖ
          (stdLEs B' s (st5ToMacro W) - stdLE P (st5ToMacro W)) ≤
        C * B'.Rs s ^ (-P.r + (η - stdEtaLow P γ) / 2) *
          XnNorm (stdWt P) (2 * j + 1) η (stdData P hadm).ϖ (st5ToMacro W) := by
  obtain ⟨C, hC⟩ := LEs_sub_LE_le P
    (isRadialCutoff_stdCutoff P) (stdWeight P) le_rfl (ηl := η) (η := η) hη.2 j
    (stdData P hadm).ϖ_pos (stdData P hadm).ϖ_pos
  refine ⟨√((1 + (stdData P hadm).ϖ) * max C 0), fun B' hB' s hs W hW hWr ↦ ?_⟩
  have hϖ := (stdData P hadm).ϖ_pos
  obtain ⟨hP, hχ⟩ := hB'
  have hR01 : 1 ≤ B'.R0 := B'.one_le_R0
  set D := LEs P stdCutoff B'.R0 s W - LE P W with hD
  have hdiff : Differentiable ℝ (st5ToMacro W) :=
    (reSt5.contDiff.comp hW.1).differentiable (by simp)
  have hA : macroToSt5 (stdLEs B' s (st5ToMacro W) - stdLE P (st5ToMacro W)) = D := by
    rw [macroToSt5_sub, stdLEs, stdLE, macroToSt5_eulerOp _ _ hdiff,
      macroToSt5_eulerOp _ _ hdiff, macroToSt5_st5ToMacro hWr,
      KineticTheory.Implosion.Background.euler, hP, hχ]
    rfl
  have hDs : ContDiff ℝ ∞ D := contDiff_LEs_sub_LE
    P (isRadialCutoff_stdCutoff P) (by linarith) s hW.1
  have hDc : HasCompactSupport D :=
    (hasCompactSupport_opE hW.2.1).sub
      (hasCompactSupport_opE hW.2.1)
  have hAeq : stdLEs B' s (st5ToMacro W) - stdLE P (st5ToMacro W) = st5ToMacro D := by
    rw [← hA, st5ToMacro_macroToSt5]
  have hWs : ContDiff ℝ ∞ (st5ToMacro W) := reSt5.contDiff.comp hW.1
  have hWc : HasCompactSupport (st5ToMacro W) := hW.2.1.comp_left (map_zero reSt5)
  have hDs' : ContDiff ℝ ∞ (st5ToMacro D) := reSt5.contDiff.comp hDs
  have hDc' : HasCompactSupport (st5ToMacro D) := hDc.comp_left (map_zero reSt5)
  have hD0 : 0 ≤ xNormSq (stdWeight P).field η (stdData P hadm).ϖ (2 * j) D :=
    (xInner_self_eq ((stdWeight P).par η _ (stdData P hadm).ϖ_pos) _ D).2
  have hL : XnNorm (stdWt P) (2 * j) η (stdData P hadm).ϖ
      (stdLEs B' s (st5ToMacro W) - stdLE P (st5ToMacro W)) ≤
      √((1 + (stdData P hadm).ϖ) * xNormSq (stdWeight P).field η (stdData P hadm).ϖ (2 * j) D) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [XnNorm, Nat.mul_zero, XnInner_zero_eq, hA]
      rfl
    · rw [XnNorm, XnInner_eq_re_xInner _ (by omega) _ _ (by rw [hAeq]; exact hDs')
        (by rw [hAeq]; exact hDs') (by rw [hAeq]; exact hDc'), hA]
      refine Real.sqrt_le_sqrt ?_
      change xNormSq (stdWeight P).field η (stdData P hadm).ϖ (2 * j) D ≤ _
      nlinarith
  have hRr : XnNorm (stdWt P) (2 * j + 1) η (stdData P hadm).ϖ (st5ToMacro W) =
      √(xNormSq (stdWeight P).field η (stdData P hadm).ϖ (2 * j + 1) W) := by
    rw [XnNorm, XnInner_eq_re_xInner _ (by omega) _ _ hWs hWs hWc, macroToSt5_st5ToMacro hWr]
    rfl
  refine hL.trans ?_
  rw [hRr, B'.Rs_eq, hP]
  set R := FluidEquations.CompressibleEuler.Implosion.Rs B'.R0 P.cx s
  have hR : 1 ≤ R := one_le_Rs P hR01 hs
  have hR0 : 0 < R := by linarith
  have hx0 : 0 ≤ xNormSq (stdWeight P).field η (stdData P hadm).ϖ (2 * j + 1) W :=
    (xInner_self_eq ((stdWeight P).par η _ (stdData P hadm).ϖ_pos) _ W).2
  have h1 := hC B'.R0 s hR01 hs W hW
  rw [← hD, show -2 * P.r + η - η = -2 * P.r by ring] at h1
  have h2 : R ^ (-2 * P.r) = (R ^ (-P.r)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; norm_num; ring_nf
  have h3 : R ^ (-P.r) ≤ R ^ (-P.r + (η - stdEtaLow P γ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith [hη.1])
  have hRp : 0 ≤ R ^ (-P.r) := (Real.rpow_pos_of_pos hR0 _).le
  calc √((1 + (stdData P hadm).ϖ) * xNormSq (stdWeight P).field η (stdData P hadm).ϖ (2 * j) D)
      ≤ √((1 + (stdData P hadm).ϖ) * max C 0 * (R ^ (-P.r)) ^ 2 *
          xNormSq (stdWeight P).field η (stdData P hadm).ϖ (2 * j + 1) W) := by
        refine Real.sqrt_le_sqrt ?_
        have h4 : xNormSq (stdWeight P).field η (stdData P hadm).ϖ (2 * j) D ≤
            max C 0 * (R ^ (-P.r)) ^ 2 *
              xNormSq (stdWeight P).field η (stdData P hadm).ϖ (2 * j + 1) W := by
          refine h1.trans ?_
          rw [h2]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (sq_nonneg _)) hx0
        have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ 1 + (stdData P hadm).ϖ)
        linarith
    _ = √((1 + (stdData P hadm).ϖ) * max C 0) * R ^ (-P.r) *
          √(xNormSq (stdWeight P).field η (stdData P hadm).ϖ (2 * j + 1) W) := by
        rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (by linarith) (le_max_right _ _))
          (sq_nonneg _)), Real.sqrt_mul (mul_nonneg (by linarith) (le_max_right _ _)),
          Real.sqrt_sq hRp]
    _ ≤ _ := by
        gcongr
        exact h3

/-! #### Admissible operators for the density argument -/

/-- Local operators preserving smoothness, with `jet N (T g) ≲ jet (N+1) g` (part B's weighted
jets); the class of operators for which `tendsto_XnInner_cut` passes to the limit. -/
structure AdmOp (T : MacroField → MacroField) : Prop where
  /-- For every `g`, if `g` is smooth, then `T g` is smooth. -/
  smooth : ∀ g, ContDiff ℝ ∞ g → ContDiff ℝ ∞ (T g)
  /-- If two smooth inputs agree on a neighborhood of a point, their images under `T` agree on a
  neighborhood of that point. -/
  local_ : ∀ g g', ContDiff ℝ ∞ g → ContDiff ℝ ∞ g' → ∀ X, g =ᶠ[𝓝 X] g' → T g =ᶠ[𝓝 X] T g'
  /-- The jet of order `N` of the five-component image of `T g` is controlled pointwise by the
  input jet of order `N + 1`, uniformly over smooth inputs. -/
  jet_le : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ContDiff ℝ ∞ g → ∀ X,
    jet N (macroToSt5 (T g)) X ≤ C * jet (N + 1) (macroToSt5 g) X

/-- The identity is an admissible phase operator. -/
theorem admOp_id : AdmOp id :=
  ⟨fun _ h ↦ h, fun _ _ _ _ _ h ↦ h, fun N ↦ ⟨1, zero_le_one, fun _ _ X ↦ by
    rw [one_mul]; exact jet_mono (Nat.le_succ N) _ X⟩⟩

/-- The difference of two admissible phase operators is admissible. -/
theorem AdmOp.sub {T T' : MacroField → MacroField} (h : AdmOp T) (h' : AdmOp T') :
    AdmOp (fun g ↦ T g - T' g) := by
  refine ⟨fun g hg ↦ (h.smooth g hg).sub (h'.smooth g hg),
    fun g g' hg hg' X hX ↦ (h.local_ g g' hg hg' X hX).sub (h'.local_ g g' hg hg' X hX),
    fun N ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := h.jet_le N
  obtain ⟨C', hC0', hC'⟩ := h'.jet_le N
  refine ⟨C + C', add_nonneg hC0 hC0', fun g hg X ↦ ?_⟩
  rw [macroToSt5_sub, add_mul]
  exact (jet_sub_le (embL.contDiff.comp (h.smooth g hg)) (embL.contDiff.comp (h'.smooth g hg))
    N X).trans (add_le_add (hC g hg X) (hC' g hg X))

/-- `opE bg s V Y` equals `opE bg s V' Y`. -/
theorem opE_congr (bg : FluidEquations.CompressibleEuler.Implosion.Background) (s : ℝ)
    {V V' : R3 → St5} {Y : R3} (h : V =ᶠ[𝓝 Y] V') : opE bg s V Y = opE bg s V' Y := by
  simp only [opE, HyperbolicEquations.pd, h.fderiv_eq, h.eq_of_nhds]

/-- `eulerOp` is a local operator. -/
theorem eulerOp_congr (bg : FluidEquations.CompressibleEuler.Implosion.Background) (s : ℝ)
    {g g' : MacroField} (hg : Differentiable ℝ g) (hg' : Differentiable ℝ g') {X : R3}
    (h : g =ᶠ[𝓝 X] g') : eulerOp bg s g =ᶠ[𝓝 X] eulerOp bg s g' := by
  filter_upwards [h.eventuallyEq_nhds] with Y hY
  have e1 := congrFun (macroToSt5_eulerOp bg s hg) Y
  have e2 := congrFun (macroToSt5_eulerOp bg s hg') Y
  have h3 : opE bg s (macroToSt5 g) Y = opE bg s (macroToSt5 g') Y :=
    opE_congr bg s (hY.fun_comp embL)
  have := congrArg reSt5 (e1.trans (h3.trans e2.symm))
  simpa [macroToSt5, reSt5_embL] using this

/-- If `g` is differentiable and `(stdBackground P).Sibling B'`, then `macroToSt5 (stdLEs B' s g)`
equals `LEs P stdCutoff B'.R0 s (macroToSt5 g)`. -/
theorem macroToSt5_stdLEs {B' : KineticTheory.Implosion.Background}
    (hB' : (stdBackground P).Sibling B') (s : ℝ) {g : MacroField} (hg : Differentiable ℝ g) :
    macroToSt5 (stdLEs B' s g) = LEs P stdCutoff B'.R0 s (macroToSt5 g) := by
  obtain ⟨hP, hχ⟩ := hB'
  rw [stdLEs, macroToSt5_eulerOp _ _ hg, KineticTheory.Implosion.Background.euler, hP, hχ]
  rfl

/-- If `g` is differentiable, then `macroToSt5 (stdLE P g)` equals `LE P (macroToSt5 g)`. -/
theorem macroToSt5_stdLE {g : MacroField} (hg : Differentiable ℝ g) :
    macroToSt5 (stdLE P g) = LE P (macroToSt5 g) := by
  rw [stdLE, macroToSt5_eulerOp _ _ hg]
  rfl

/-- `L_{E,s}` (for a sibling, `s ≥ 0`) is admissible (part B `jet_LEs_le`). -/
theorem admOp_stdLEs {B' : KineticTheory.Implosion.Background}
    (hB' : (stdBackground P).Sibling B') {s : ℝ} (hs : 0 ≤ s) : AdmOp (stdLEs B' s) := by
  have hR0 : 1 ≤ B'.R0 := B'.one_le_R0
  have hχ := isRadialCutoff_stdCutoff P
  refine ⟨fun g hg ↦ ?_, fun g g' hg hg' X h ↦
    eulerOp_congr _ s (hg.differentiable (by simp)) (hg'.differentiable (by simp)) h, fun N ↦ ?_⟩
  · rw [← st5ToMacro_macroToSt5 (stdLEs B' s g),
      macroToSt5_stdLEs P hB' s (hg.differentiable (by simp))]
    exact reSt5.contDiff.comp (contDiff_opE (coeffSmooth_modBg P hχ (by linarith) s)
      (embL.contDiff.comp hg))
  · obtain ⟨C, hC0, hC⟩ := jet_LEs_le P hχ N
    refine ⟨C, hC0, fun g hg X ↦ ?_⟩
    rw [macroToSt5_stdLEs P hB' s (hg.differentiable (by simp))]
    exact hC _ s hR0 hs _ (embL.contDiff.comp hg) X

/-- `L_E` is admissible (part B `jet_LE_le`). -/
theorem admOp_stdLE : AdmOp (stdLE P) := by
  have hχ := isRadialCutoff_stdCutoff P
  refine ⟨fun g hg ↦ ?_, fun g g' hg hg' X h ↦
    eulerOp_congr _ 0 (hg.differentiable (by simp)) (hg'.differentiable (by simp)) h, fun N ↦ ?_⟩
  · rw [← st5ToMacro_macroToSt5 (stdLE P g), macroToSt5_stdLE P (hg.differentiable (by simp))]
    exact reSt5.contDiff.comp (contDiff_opE (coeffSmooth_limBg P) (embL.contDiff.comp hg))
  · obtain ⟨C, hC0, hC⟩ := jet_LE_le P hχ N
    refine ⟨C, hC0, fun g hg X ↦ ?_⟩
    rw [macroToSt5_stdLE P (hg.differentiable (by simp))]
    exact hC _ (embL.contDiff.comp hg) X

/-- **Passing to the limit along the cutoff approximation** in `⟨T₁f − G₁, T₂f − G₂⟩_{X^N_η}`,
for admissible `T₁, T₂`, a regular `f` and fixed regular `G₁, G₂` (dominated convergence,
`tendsto_XnInner`). -/
theorem tendsto_XnInner_cut {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) {T₁ T₂ : MacroField → MacroField}
    (h₁ : AdmOp T₁) (h₂ : AdmOp T₂) (Wt : SpatialWeight) (N : ℕ) {η η' : ℝ} (hη : η ≤ η')
    (ϖ : ℝ) {f G₁ G₂ : MacroField} (hf : IsMacroRegular η' f) (hG₁ : IsMacroRegular η' G₁)
    (hG₂ : IsMacroRegular η' G₂) :
    Tendsto (fun n ↦ XnInner Wt N η ϖ (T₁ (cutApprox χ f n) - G₁)
        (T₂ (cutApprox χ f n) - G₂)) atTop
      (𝓝 (XnInner Wt N η ϖ (T₁ f - G₁) (T₂ f - G₂))) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := h₁.jet_le N
  obtain ⟨C₂, hC₂0, hC₂⟩ := h₂.jet_le N
  obtain ⟨Cc, hCc0, hCc⟩ := jet_cutApprox_le hχ (N + 1)
  have hfs := hf.1
  have hn : ∀ n, ContDiff ℝ ∞ (cutApprox χ f n) := contDiff_cutApprox hχ hfs
  have hmf : ContDiff ℝ ∞ (macroToSt5 f) := embL.contDiff.comp hfs
  have key : ∀ {T : MacroField → MacroField} {C : ℝ}, AdmOp T → 0 ≤ C →
      (∀ g, ContDiff ℝ ∞ g → ∀ X,
        jet N (macroToSt5 (T g)) X ≤ C * jet (N + 1) (macroToSt5 g) X) →
      ∀ {G : MacroField}, IsMacroRegular η' G → ∀ n X,
      jet N (macroToSt5 (T (cutApprox χ f n) - G)) X ≤
        C * (Cc * jet (N + 1) (macroToSt5 f) X) + jet N (macroToSt5 G) X := by
    intro T C hT hC0 hC G hG n X
    rw [macroToSt5_sub]
    exact (jet_sub_le (embL.contDiff.comp (hT.smooth _ (hn n))) (embL.contDiff.comp hG.1)
      N X).trans (add_le_add ((hC _ (hn n) X).trans
        (mul_le_mul_of_nonneg_left (hCc f hfs n X) hC0)) le_rfl)
  have hint : ∀ (C : ℝ) {G : MacroField}, IsMacroRegular η' G →
      Integrable fun X ↦ bracket X ^ η *
        (C * (Cc * jet (N + 1) (macroToSt5 f) X) + jet N (macroToSt5 G) X) ^ 2 := by
    intro C G hG
    exact CutoffDensity.integrable_wsq_add (x := fun X ↦ C * (Cc * jet (N + 1) (macroToSt5 f) X))
      (y := fun X ↦ jet N (macroToSt5 G) X)
      (continuous_const.mul (continuous_const.mul (continuous_jet hmf _)))
      (continuous_jet (embL.contDiff.comp hG.1) _) η
      (integrable_wsq_const_mul η C (integrable_wsq_const_mul η Cc
        (integrable_jet_sq hη hf (N + 1))))
      (integrable_jet_sq hη hG N)
  exact tendsto_XnInner Wt N η ϖ (fun n ↦ (h₁.smooth _ (hn n)).sub hG₁.1)
    (fun n ↦ (h₂.smooth _ (hn n)).sub hG₂.1)
    (fun X ↦ (eventually_cutApprox hχ f X).mono fun n hn' ↦
      (h₁.local_ _ _ (hn n) hfs X hn').sub EventuallyEq.rfl)
    (fun X ↦ (eventually_cutApprox hχ f X).mono fun n hn' ↦
      (h₂.local_ _ _ (hn n) hfs X hn').sub EventuallyEq.rfl)
    (key h₁ hC₁0 hC₁ hG₁) (key h₂ hC₂0 hC₂ hG₂) (hint C₁ hG₁) (hint C₂ hG₂)

/-- `|U|² + P² + B²`. -/
def qsq (v : Vel 3 × ℝ × ℝ) : ℝ := ‖v.1‖ ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2

/-- `qsq` is continuous. -/
theorem continuous_qsq : Continuous qsq :=
  ((continuous_fst.norm.pow 2).add ((continuous_fst.comp continuous_snd).pow 2)).add
    ((continuous_snd.comp continuous_snd).pow 2)

/-- `qsq (c • v)` equals `c ^ 2 * qsq v`. -/
theorem qsq_smul (c : ℝ) (v : Vel 3 × ℝ × ℝ) : qsq (c • v) = c ^ 2 * qsq v := by
  simp only [qsq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs]
  rw [mul_pow, sq_abs]
  ring

/-- `qsq v` is bounded above by `3 * ‖v‖ ^ 2`. -/
theorem qsq_le (v : Vel 3 × ℝ × ℝ) : qsq v ≤ 3 * ‖v‖ ^ 2 := by
  have h1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h2 : |v.2.1| ≤ ‖v‖ := (Real.norm_eq_abs _ ▸ norm_fst_le v.2).trans (norm_snd_le _)
  have h3 : |v.2.2| ≤ ‖v‖ := (Real.norm_eq_abs _ ▸ norm_snd_le v.2).trans (norm_snd_le _)
  have e2 : v.2.1 ^ 2 = |v.2.1| ^ 2 := (sq_abs _).symm
  have e3 : v.2.2 ^ 2 = |v.2.2| ^ 2 := (sq_abs _).symm
  unfold qsq
  rw [e2, e3]
  nlinarith [norm_nonneg v.1, abs_nonneg v.2.1, abs_nonneg v.2.2]

/-- Dominated convergence for the weighted `L²` integrals of the right side of (4.5c). -/
theorem tendsto_wL2_cut {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) {f : MacroField}
    {w : Vel 3 → ℝ} (hw : Continuous w) (hf : Continuous f) (hw0 : ∀ X, 0 ≤ w X)
    (hi : Integrable fun X ↦ w X * qsq (f X)) :
    Tendsto (fun n ↦ ∫ X, w X * qsq (cutApprox χ f n X)) atTop
      (𝓝 (∫ X, w X * qsq (f X))) := by
  refine tendsto_integral_of_dominated_convergence (fun X ↦ w X * qsq (f X))
    (fun n ↦ (hw.mul (continuous_qsq.comp
      ((contDiff_cutoffR hχ _).continuous.smul hf))).aestronglyMeasurable) hi
    (fun n ↦ Eventually.of_forall fun X ↦ ?_) (Eventually.of_forall fun X ↦ ?_)
  · have hq := qsq_smul (cutoffR χ ((n : ℝ) + 1) X) (f X)
    have hc := cutoffR_mem_Icc hχ ((n : ℝ) + 1) X
    have hq0 : 0 ≤ qsq (f X) := by unfold qsq; positivity
    simp only [cutApprox]
    rw [hq, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 X) (mul_nonneg (sq_nonneg _) hq0))]
    refine mul_le_mul_of_nonneg_left ?_ (hw0 X)
    have : cutoffR χ ((n : ℝ) + 1) X ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
    nlinarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cutApprox hχ f X] with n hn
    rw [hn.eq_of_nhds]

/-- `K_k fₙ = K_k f` for `n` large: `K_k` only sees `f` on the supports of the `gᵢ`. -/
theorem stdKop_cutApprox_eventually {f : MacroField} (hf : ContDiff ℝ ∞ f) :
    ∀ᶠ n in atTop, stdKop P hadm (cutApprox stdCutoff f n) = stdKop P hadm f := by
  have hχ := isRadialCutoff_stdCutoff P
  have hi : ∀ i, ∀ᶠ n in atTop,
      pair0Ext (stdEtaLow P γ) ((stdData P hadm).g i).property.1.continuous
          ((stdData P hadm).g i).property.2.1 (cutApprox stdCutoff f n) =
        pair0Ext (stdEtaLow P γ) ((stdData P hadm).g i).property.1.continuous
          ((stdData P hadm).g i).property.2.1 f := by
    intro i
    obtain ⟨R, hR⟩ := ((stdData P hadm).g i).property.2.1.isCompact.isBounded.subset_closedBall
      (0 : R3)
    obtain ⟨N, hN⟩ := exists_nat_gt R
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [pair0Ext_apply _ _ _ (contDiff_cutApprox hχ hf n).continuous,
      pair0Ext_apply _ _ _ hf.continuous]
    unfold pair0
    congr 1
    funext X
    by_cases hX : X ∈ tsupport (((stdData P hadm).g i : radialTest) : R3 → St5)
    · have h1 : ‖X‖ ≤ R := by simpa using hR hX
      have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
      have h3 : ‖X‖ ≤ (n : ℝ) + 1 := by linarith
      simp only [macroToSt5, cutApprox, cutoffR_eq_one hχ (by positivity) h3, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hX]
      simp [wInner]
  filter_upwards [Filter.eventually_all.2 hi] with n hn
  simp only [stdKop, finRankK_apply, hn]

/-! #### The compact part on test fields -/

/-- The `ℂ⁵` form `V = Σᵢ cᵢhᵢ` of `K f` (`cᵢ = M⟨gᵢ, f⟩_{X⁰_{η_}}`). -/
def kVec (f : MacroField) : radialTest :=
  ∑ i, ((kCoef (stdEtaLow P γ) (stdData P hadm).M (stdData P hadm).g f i : ℝ) : ℂ) •
    (stdData P hadm).h i

/-- `(kVec P hadm f : R3 → St5)` is real-valued. -/
theorem kVec_real (f : MacroField) : IsRealField (kVec P hadm f : R3 → St5) := by
  intro X k
  simp only [kVec, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    ((stdData P hadm).real_supp _).2.1 X k, mul_zero]
  simp

/-- `macroToSt5 (stdKop P hadm f)` equals `(kVec P hadm f : R3 → St5)`. -/
theorem macroToSt5_stdKop (f : MacroField) :
    macroToSt5 (stdKop P hadm f) = (kVec P hadm f : R3 → St5) := by
  rw [stdKop, finRankK_eq]
  exact macroToSt5_st5ToMacro (kVec_real P hadm f)

/-- `(ofRad (kVec P hadm f) : XC p n)` expands as the sum `∑ i, ((kCoef (stdEtaLow P γ) (stdData P
hadm).M (stdData P hadm).g f i : ℝ) : ℂ) • ofRad ((stdData P hadm).h i)`. -/
theorem ofRad_kVec (p : FluidEquations.CompressibleEuler.Implosion.LinearStability.XPar) (n : ℕ)
    (f : MacroField) : (ofRad (kVec P hadm f) : XC p n) =
      ∑ i, ((kCoef (stdEtaLow P γ) (stdData P hadm).M (stdData P hadm).g f i : ℝ) : ℂ) •
        ofRad ((stdData P hadm).h i) := by
  change ofRadL p _ _ = _
  simp only [kVec, map_sum, map_smul]
  rfl

/-- If `f` is continuous, then `kCoef (stdEtaLow P γ) (stdData P hadm).M (stdData P hadm).g f i`
equals `(stdData P hadm).M * pair0 (stdEtaLow P γ) ((stdData P hadm).g i) f`. -/
theorem kCoef_eq_pair0 {f : MacroField} (hf : Continuous f) (i : Fin (stdData P hadm).N) :
    kCoef (stdEtaLow P γ) (stdData P hadm).M (stdData P hadm).g f i =
      (stdData P hadm).M * pair0 (stdEtaLow P γ) ((stdData P hadm).g i) f := by
  simp only [kCoef]
  rw [pair0Ext_apply _ _ _ hf]

/-- If `g` is real-valued, then `l2Inner η g (macroToSt5 f)` equals `((pair0 η g f : ℝ) : ℂ)`. -/
theorem l2Inner_real_eq_pair0 (η : ℝ) {g : R3 → St5} (hg : IsRealField g) (f : MacroField) :
    l2Inner η g (macroToSt5 f) = ((pair0 η g f : ℝ) : ℂ) := by
  conv_lhs => rw [← macroToSt5_st5ToMacro hg]
  rw [l2Inner_macroToSt5]
  congr 1
  unfold pair0
  congr 1
  funext X
  rw [macroPair_eq_re_wInner, macroToSt5_st5ToMacro hg]

/-- `‖V‖_{X^n_{ℂ,η_}} ≲ₙ ‖f‖_{X⁰_{η_}}` for `V = kVec f` (Prop. 4.6 (c), as in
`bridge_K_bound`). -/
theorem norm_ofRad_kVec_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : MacroField, Continuous f →
    Integrable (fun X ↦ bracket X ^ (stdEtaLow P γ) * macroPair id id f f X) →
    ‖(ofRad (kVec P hadm f) :
      XC ((stdWeight P).par (stdEtaLow P γ) (stdData P hadm).ϖ (stdData P hadm).ϖ_pos) n)‖ ≤
      C * √(∫ X, bracket X ^ (stdEtaLow P γ) * macroPair id id f f X) := by
  set p := (stdWeight P).par (stdEtaLow P γ) (stdData P hadm).ϖ (stdData P hadm).ϖ_pos
  set G : Fin (stdData P hadm).N → ℝ := fun i ↦ √(∫ X, bracket X ^ (stdEtaLow P γ) *
    wNormSq (((stdData P hadm).g i : R3 → St5) X))
  set Hn : Fin (stdData P hadm).N → ℝ := fun i ↦ ‖(ofRad ((stdData P hadm).h i) : XC p n)‖
  have hC0 : 0 ≤ ∑ i, (stdData P hadm).M * G i * Hn i := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (stdData P hadm).M_nonneg (Real.sqrt_nonneg _)) (norm_nonneg _)
  refine ⟨∑ i, (stdData P hadm).M * G i * Hn i, hC0, fun f hfc hfi ↦ ?_⟩
  set F := ∫ X, bracket X ^ (stdEtaLow P γ) * macroPair id id f f X
  set c := kCoef (stdEtaLow P γ) (stdData P hadm).M (stdData P hadm).g f
  have hc : ∀ i, |c i| ≤ (stdData P hadm).M * G i * √F := by
    intro i
    simp only [c, kCoef]
    rw [pair0Ext_apply (stdEtaLow P γ) _ _ hfc, abs_mul, abs_of_nonneg (stdData P hadm).M_nonneg,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_pair0_le (stdEtaLow P γ)
      ((stdData P hadm).g i).property.1.continuous ((stdData P hadm).g i).property.2.1 hfc hfi)
      (stdData P hadm).M_nonneg
  rw [ofRad_kVec]
  calc ‖∑ i, ((c i : ℝ) : ℂ) • (ofRad ((stdData P hadm).h i) : XC p n)‖
      ≤ ∑ i, |c i| * Hn i := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ i, (stdData P hadm).M * G i * √F * Hn i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)
    _ = (∑ i, (stdData P hadm).M * G i * Hn i) * √F := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! #### Localized `L²` mass and the weighted norm -/

/-- `∫_{|X| ≤ R} |W|² ≤ ⟨R⟩^{|η|} ‖W‖²_{X⁰_η}`. -/
theorem integral_ball_le_l2 (η : ℝ) (R : ℝ) {W : R3 → St5} (hWc : Continuous W)
    (hWs : HasCompactSupport W) :
    ∫ X in Metric.closedBall 0 R, ‖W X‖ ^ 2 ≤
      √(1 + R ^ 2) ^ |η| * RCLike.re (l2Inner η W W) := by
  rw [FluidEquations.CompressibleEuler.Implosion.LinearStability.re_l2Inner_self,
    ← integral_const_mul]
  set J := √(1 + R ^ 2)
  have hJ0 : 0 < J := Real.sqrt_pos.2 (by positivity)
  have h1 : Integrable fun X ↦ ‖W X‖ ^ 2 :=
    (hWc.norm.pow 2).integrable_of_hasCompactSupport
      (hWs.mono fun X hX h0 ↦ hX (by simp [h0]))
  have h2 : Integrable fun X ↦ J ^ |η| * (bracket X ^ η * wNormSq (W X)) := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_const.mul
      ((continuous_bracket_rpow η).mul (continuous_wNormSq' hWc))) ?_
    refine hWs.mono fun X hX h0 ↦ hX ?_
    simp [h0, wNormSq]
  have h2n : ∀ X : Vel 3, 0 ≤ J ^ |η| * (bracket X ^ η * wNormSq (W X)) := fun X ↦
    mul_nonneg (Real.rpow_nonneg hJ0.le _)
      (mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le (wNormSq_nonneg _))
  refine (setIntegral_mono_on h1.integrableOn h2.integrableOn measurableSet_closedBall
    fun X hX ↦ ?_).trans (setIntegral_le_integral h2 (Eventually.of_forall h2n))
  have hX' : ‖X‖ ≤ R := by simpa using hX
  have hj := bracket_pos X
  have hj1 : 1 ≤ bracket X := one_le_bracket X
  have hjJ : bracket X ≤ J := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg X])
  have ha : bracket X ^ (-|η|) ≤ bracket X ^ η :=
    Real.rpow_le_rpow_of_exponent_le hj1 (by linarith [neg_abs_le η])
  have hb : bracket X ^ |η| ≤ J ^ |η| := Real.rpow_le_rpow hj.le hjJ (abs_nonneg η)
  have hc : 1 ≤ J ^ |η| * bracket X ^ η := by
    rw [Real.rpow_neg hj.le] at ha
    have hp : 0 < bracket X ^ |η| := Real.rpow_pos_of_pos hj _
    calc (1 : ℝ) = J ^ |η| * (J ^ |η|)⁻¹ := (mul_inv_cancel₀ (Real.rpow_pos_of_pos hJ0 _).ne').symm
      _ ≤ J ^ |η| * (bracket X ^ |η|)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hp hb) (Real.rpow_nonneg hJ0.le _)
      _ ≤ J ^ |η| * bracket X ^ η := mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg hJ0.le _)
  have hw := FluidEquations.CompressibleEuler.Implosion.LinearStability.norm_sq_le_wNormSq (W X)
  calc ‖W X‖ ^ 2 ≤ 1 * wNormSq (W X) := by rw [one_mul]; exact hw
    _ ≤ (J ^ |η| * bracket X ^ η) * wNormSq (W X) :=
        mul_le_mul_of_nonneg_right hc (wNormSq_nonneg _)
    _ = _ := by ring

/-- `λ₁ < λ_{η_}` in part B's notation. -/
theorem lam1_lt_lamEta : (stdParams P hadm hc ht).lam1 <
    FluidEquations.CompressibleEuler.Implosion.LinearStability.lamEta P (stdEtaLow P γ) := by
  have h := (stdParams P hadm hc ht).lam1_lt
  have e : (stdBackground P).lamEta (stdParams P hadm hc ht).etaLow =
      FluidEquations.CompressibleEuler.Implosion.LinearStability.lamEta P (stdEtaLow P γ) := by
    rw [FluidEquations.CompressibleEuler.Implosion.LinearStability.lamEta_eq]
    rfl
  linarith

/-! #### (9.8) and (4.18) on real radial test fields -/

/-- **(9.8) and (4.18) on real radial test fields** (from `CompactData.top`, `CompactData.dissip`,
the identity `⟨K f, f⟩_{X^{2k}} = M Σᵢ ⟨gᵢ, f⟩²_{X⁰}` (`CompactData.ibp`), Prop. 4.6 (c) for
`⟨K f, f⟩_{X^{2k+2}}`, and the absorption of the localized term by `ϖ_Z ‖f‖²_{X^{2k}}`). -/
theorem coercive_test : ∃ ϖZ : ℝ, 0 < ϖZ ∧ ∀ B', (stdBackground P).Sibling B' →
    stdR01 P ≤ B'.R0 → ∀ s, 0 ≤ s → ∀ W ∈ radialTest, IsRealField W →
    (XnInner (stdWt P) (2 * stdK P + 2) (stdEtaLow P γ) (stdData P hadm).ϖ
          (stdLEs B' s (st5ToMacro W) - stdKop P hadm (st5ToMacro W)) (st5ToMacro W) +
        ϖZ * XnInner (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ
          (stdLEs B' s (st5ToMacro W) - stdKop P hadm (st5ToMacro W)) (st5ToMacro W) ≤
      -(stdParams P hadm hc ht).lam1 *
        (XnInner (stdWt P) (2 * stdK P + 2) (stdEtaLow P γ) (stdData P hadm).ϖ
            (st5ToMacro W) (st5ToMacro W) +
          ϖZ * XnInner (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ
            (st5ToMacro W) (st5ToMacro W))) ∧
    XnInner (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ
        (stdLEs B' s (st5ToMacro W) - stdKop P hadm (st5ToMacro W)) (st5ToMacro W) ≤
      -(stdParams P hadm hc ht).lam1 *
        XnInner (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ
          (st5ToMacro W) (st5ToMacro W) := by
  have hϖ : 0 < (stdData P hadm).ϖ := (stdData P hadm).ϖ_pos
  set p := (stdWeight P).par (stdEtaLow P γ) (stdData P hadm).ϖ (stdData P hadm).ϖ_pos
  have hχ := isRadialCutoff_stdCutoff P
  obtain ⟨CK, hCK0, hCK⟩ := norm_ofRad_kVec_le P hadm (2 * stdK P + 2)
  set lam := FluidEquations.CompressibleEuler.Implosion.LinearStability.lamEta P (stdEtaLow P γ)
  set lam1 := (stdParams P hadm hc ht).lam1
  have hδ : 0 < lam - lam1 := sub_pos.2 (lam1_lt_lamEta P hadm hc ht)
  set δ := lam - lam1
  set cR := √(1 + (stdData P hadm).R ^ 2) ^ |(stdEtaLow P γ)|
  have hcR : 0 ≤ cR := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  set A := |(stdData P hadm).Cb| * cR + CK ^ 2 / (4 * δ)
  have hA : 0 ≤ A := by positivity
  refine ⟨A / (δ * (stdData P hadm).ϖ) + 1, by positivity, fun B' hB' hR s hs W hW hWr ↦ ?_⟩
  set ϖZ := A / (δ * (stdData P hadm).ϖ) + 1
  set f := st5ToMacro W
  have hm : macroToSt5 f = W := macroToSt5_st5ToMacro hWr
  have hfs : ContDiff ℝ ∞ f := reSt5.contDiff.comp hW.1
  have hfc : HasCompactSupport f := hW.2.1.comp_left (map_zero reSt5)
  have hR0 : 1 ≤ B'.R0 := B'.one_le_R0
  have hR01 : (stdWeight P).R01 ≤ B'.R0 := (le_max_right _ _).trans hR
  set LW : radialTest := ⟨LEs P stdCutoff B'.R0 s W,
    FluidEquations.CompressibleEuler.Implosion.LinearStability.LEs_mem_radialTest P hχ
      (by linarith) s hW⟩
  set W' : radialTest := ⟨W, hW⟩
  set V := kVec P hadm f
  have hsm : ContDiff ℝ ∞ (stdLEs B' s f - stdKop P hadm f) :=
    ((admOp_stdLEs P hB' hs).smooth f hfs).sub
      (finRankK_regular _ _ _ _ (etaBar P.r) f).1.1
  have hL : macroToSt5 (stdLEs B' s f - stdKop P hadm f) = ((LW - V : radialTest) : R3 → St5) := by
    rw [macroToSt5_sub, macroToSt5_stdLEs P hB' s (hfs.differentiable (by simp)), hm,
      macroToSt5_stdKop]
    rfl
  -- the forms as inner products in `X^n_{ℂ,η_}`
  have hX : ∀ n, 1 ≤ n → XnInner (stdWt P) n (stdEtaLow P γ) (stdData P hadm).ϖ (stdLEs B' s f -
      stdKop P hadm f) f =
      RCLike.re (inner ℂ (ofRad LW : XC p n) (ofRad W')) -
        RCLike.re (inner ℂ (ofRad V : XC p n) (ofRad W')) := by
    intro n hn
    rw [XnInner_eq_re_xInner _ hn (stdEtaLow P γ) (stdData P hadm).ϖ hsm hfs hfc, hL, hm]
    have e : xInner (stdWt P).φ (stdEtaLow P γ) (stdData P hadm).ϖ n ((LW - V : radialTest) : R3 →
        St5) W =
        inner ℂ (ofRad (LW - V) : XC p n) (ofRad W') := (inner_ofRad (p := p) (n := n) (LW - V)
            W').symm
    rw [e, show (ofRad (LW - V) : XC p n) = ofRad LW - ofRad V from map_sub (ofRadL p n) LW V,
      inner_sub_left, map_sub]
  have hXX : ∀ n, 1 ≤ n → XnInner (stdWt P) n (stdEtaLow P γ) (stdData P hadm).ϖ f f = ‖(ofRad W'
      : XC p n)‖ ^ 2 := by
    intro n hn
    rw [XnInner_eq_re_xInner _ hn (stdEtaLow P γ) (stdData P hadm).ϖ hfs hfs hfc, hm, norm_ofRad_sq]
    rfl
  have hLx : ∀ n, RCLike.re (inner ℂ (ofRad LW : XC p n) (ofRad W')) =
      RCLike.re (xInner (stdWeight P).field (stdEtaLow P γ) (stdData P hadm).ϖ n (LEs P stdCutoff
          B'.R0 s W) W) := by
    intro n; rw [inner_ofRad]; rfl
  -- the pairings `pᵢ = ⟨gᵢ, f⟩_{X⁰_{η_}}`
  set pr : Fin (stdData P hadm).N → ℝ := fun i ↦ pair0 (stdEtaLow P γ) ((stdData P hadm).g i) f
  have hc : ∀ i, kCoef (stdEtaLow P γ) (stdData P hadm).M (stdData P hadm).g f i = (stdData P
      hadm).M * pr i := fun i ↦ kCoef_eq_pair0 P hadm hfs.continuous i
  have hgi : ∀ i, xInner (stdWeight P).field (stdEtaLow P γ) (stdData P hadm).ϖ (2 * stdK P)
      ((stdData P hadm).h i : R3 → St5) W = ((pr i : ℝ) : ℂ) := by
    intro i
    rw [show W = (W' : R3 → St5) from rfl, (stdData P hadm).ibp i W', show (W' : R3 → St5) =
        macroToSt5 f from hm.symm]
    exact l2Inner_real_eq_pair0 (stdEtaLow P γ) ((stdData P hadm).real_supp i).1 f
  -- order `2k`: `⟨K f, f⟩ = M Σ pᵢ²`
  have hV0 : RCLike.re (inner ℂ (ofRad V : XC p (2 * stdK P)) (ofRad W')) = ∑ i, (stdData P
      hadm).M * pr i * pr i := by
    rw [ofRad_kVec, sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_ofRad, show xInner p.φ1 p.η p.ϖ (2 * stdK P) ((stdData P hadm).h i)
        W' =
      ((pr i : ℝ) : ℂ) from hgi i, hc i, Complex.conj_ofReal, ← Complex.ofReal_mul,
      RCLike.re_to_complex, Complex.ofReal_re]
  have hdis := (stdData P hadm).dissip B'.R0 s hR01 hR0 hs W hW
  have hsq : ∀ i, ‖xInner (stdWeight P).field (stdEtaLow P γ) (stdData P hadm).ϖ (2 * stdK P)
      ((stdData P hadm).h i : R3 → St5) W‖ ^ 2 =
      pr i * pr i := fun i ↦ by
    rw [hgi i, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  simp only [hsq] at hdis
  have hMs : (stdData P hadm).M * ∑ i, pr i * pr i = ∑ i, (stdData P hadm).M * pr i * pr i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hk1 : 1 ≤ 2 * stdK P := by have := kL_le_stdK P; unfold kL at this; omega
  set b := ‖(ofRad W' : XC p (2 * stdK P))‖ ^ 2
  have hb0 : 0 ≤ b := sq_nonneg _
  have hbx : b = xNormSq (stdWeight P).field (stdEtaLow P γ) (stdData P hadm).ϖ (2 * stdK P) W :=
      norm_ofRad_sq W'
  have hlow : XnInner (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ (stdLEs B' s f -
      stdKop P hadm f) f ≤ -lam * b := by
    rw [hX _ hk1, hLx, hV0, ← hMs, hbx]
    linarith
  have hlam1 : lam1 ≤ lam := by linarith
  refine ⟨?_, ?_⟩
  swap
  · rw [hXX _ hk1]
    nlinarith
  -- order `2k + 2`
  set a := ‖(ofRad W' : XC p (2 * stdK P + 2))‖ ^ 2
  have ha0 : 0 ≤ a := sq_nonneg _
  have hax : a = xNormSq (stdWeight P).field (stdEtaLow P γ) (stdData P hadm).ϖ (2 * stdK P + 2) W
      := norm_ofRad_sq W'
  have htop := (stdData P hadm).top B'.R0 s hR01 hR0 hs W hW
  set F := ∫ X, bracket X ^ (stdEtaLow P γ) * macroPair id id f f X
  have hFl2 : F = RCLike.re (l2Inner (stdEtaLow P γ) W W) := by
    rw [← hm, l2Inner_macroToSt5, RCLike.re_to_complex, Complex.ofReal_re]
  have hF0 : 0 ≤ F := integral_nonneg fun X ↦ mul_nonneg
    (Real.rpow_pos_of_pos (bracket_pos X) _).le (macroPair_self_nonneg f X)
  have hFb : (stdData P hadm).ϖ * F ≤ b := by
    rw [hbx, xNormSq, FluidEquations.CompressibleEuler.Implosion.LinearStability.re_xInner_two_mul
      _ _ _ (by omega : 1 ≤ (stdK P)), hFl2]
    have := FluidEquations.CompressibleEuler.Implosion.LinearStability.re_topInner_self_nonneg
      (stdWeight P).field (stdEtaLow P γ) (2 * stdK P) W
    linarith
  have hI := integral_ball_le_l2 (stdEtaLow P γ) (stdData P hadm).R hW.1.continuous hW.2.1
  rw [← hFl2] at hI
  have hI0 : 0 ≤ ∫ X in Metric.closedBall 0 (stdData P hadm).R, ‖W X‖ ^ 2 :=
    integral_nonneg fun X ↦ sq_nonneg _
  have hfi : Integrable fun X ↦ bracket X ^ (stdEtaLow P γ) * macroPair id id f f X :=
    integrable_macroPair (stdEtaLow P γ) hfs.continuous hfs.continuous hfc
  have hV2 : |RCLike.re (inner ℂ (ofRad V : XC p (2 * stdK P + 2)) (ofRad W'))| ≤ CK * √F * √a := by
    refine (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [show √a = ‖(ofRad W' : XC p (2 * stdK P + 2))‖ from Real.sqrt_sq (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hCK f hfs.continuous hfi) (norm_nonneg _)
  have hamgm : CK * √F * √a ≤ δ * a + CK ^ 2 / (4 * δ) * F := by
    have h1 : √F ^ 2 = F := Real.sq_sqrt hF0
    have h2 : √a ^ 2 = a := Real.sq_sqrt ha0
    have h3 : 0 ≤ (2 * δ * √a - CK * √F) ^ 2 := sq_nonneg _
    have key : 4 * δ * (CK * √F * √a) ≤ 4 * δ * (δ * a + CK ^ 2 / (4 * δ) * F) := by
      have e : 4 * δ * (δ * a + CK ^ 2 / (4 * δ) * F) = 4 * δ ^ 2 * a + CK ^ 2 * F := by
        field_simp
      rw [e]
      nlinarith [h3, h1, h2]
    exact le_of_mul_le_mul_left key (by positivity)
  have hCb : (stdData P hadm).Cb * ∫ X in Metric.closedBall 0 (stdData P hadm).R, ‖W X‖ ^ 2 ≤
      |(stdData P hadm).Cb| * cR * F := by
    calc (stdData P hadm).Cb * ∫ X in Metric.closedBall 0 (stdData P hadm).R, ‖W X‖ ^ 2
        ≤ |(stdData P hadm).Cb| * ∫ X in Metric.closedBall 0 (stdData P hadm).R, ‖W X‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hI0
      _ ≤ |(stdData P hadm).Cb| * (cR * F) := mul_le_mul_of_nonneg_left hI (abs_nonneg _)
      _ = _ := by ring
  have hZb : A * F ≤ ϖZ * δ * b := by
    have h1 : A * F ≤ A / (δ * (stdData P hadm).ϖ) * δ * b := by
      have e : A / (δ * (stdData P hadm).ϖ) * δ * b = A * (b / (stdData P hadm).ϖ) := by field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ hA
      rw [le_div_iff₀ hϖ]; linarith
    have h2 : A / (δ * (stdData P hadm).ϖ) * δ * b ≤ ϖZ * δ * b := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hδ.le) hb0
      simp only [ϖZ]; linarith
    linarith
  have htop' : RCLike.re (inner ℂ (ofRad LW : XC p (2 * stdK P + 2)) (ofRad W')) ≤
      -lam * a + (stdData P hadm).Cb * ∫ X in Metric.closedBall 0 (stdData P hadm).R, ‖W X‖ ^ 2 :=
          by
    rw [hLx, hax]; exact htop
  have hk2 : 1 ≤ 2 * stdK P + 2 := by omega
  rw [hX _ hk2, hXX _ hk2, hXX _ hk1]
  have hϖZ : 0 ≤ ϖZ := by positivity
  have h5 : ϖZ * XnInner (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ
      (stdLEs B' s f - stdKop P hadm f) f ≤ ϖZ * (-lam * b) := mul_le_mul_of_nonneg_left hlow hϖZ
  have hV2'' : -RCLike.re (inner ℂ (ofRad V : XC p (2 * stdK P + 2)) (ofRad W')) ≤
      δ * a + CK ^ 2 / (4 * δ) * F := by
    have := neg_le_abs (RCLike.re (inner ℂ (ofRad V : XC p (2 * stdK P + 2)) (ofRad W')))
    linarith
  have eA : A * F = |(stdData P hadm).Cb| * cR * F + CK ^ 2 / (4 * δ) * F := by
    simp only [A]; ring
  have eδ : ϖZ * δ * b = ϖZ * lam * b - ϖZ * lam1 * b := by simp only [δ]; ring
  have eδ' : δ * a = lam * a - lam1 * a := by simp only [δ]; ring
  have e5 : ϖZ * (-lam * b) = -(ϖZ * lam * b) := by ring
  have e6 : -lam1 * (a + ϖZ * b) = -(lam1 * a) - ϖZ * lam1 * b := by ring
  rw [e6]
  linarith

/-! #### (4.5c) on real radial test fields -/

/-- The squared norm of `embL t` equals `qsq t`. -/
theorem norm_embL_sq (t : Vel 3 × ℝ × ℝ) : ‖embL t‖ ^ 2 = qsq t := by
  have h := wNormSq_embL t
  have hu : ∀ i : Fin 3, embL t (uIdx i) = ((t.1 i : ℝ) : ℂ) := fun i ↦ embL_u t i
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
  have e0 := hu 0
  have e1 := hu 1
  have e2 := hu 2
  simp only [uIdx] at e0 e1 e2
  have e0' : embL t 0 = ((t.1 0 : ℝ) : ℂ) := e0
  have e1' : embL t 1 = ((t.1 1 : ℝ) : ℂ) := e1
  have e2' : embL t 2 = ((t.1 2 : ℝ) : ℂ) := e2
  rw [e0', e1', e2', embL_3, embL_4]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, qsq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]

/-- **(4.5c), corrected, on real radial test fields** (`CompactData.crit`, from part B's
`coercivity_critical_varpi`). -/
theorem critical_test : ∃ C : ℝ, ∀ B', (stdBackground P).Sibling B' → stdR01 P ≤ B'.R0 →
    ∀ s, 0 ≤ s → ∀ W ∈ radialTest, IsRealField W →
    XnInner (stdWt P) (2 * stdK P + 2) (etaBar P.r) (stdData P hadm).ϖ
        (stdLEs B' s (st5ToMacro W)) (st5ToMacro W) ≤
      C * ∫ X, (bracket X ^ (etaBar P.r - P.r) + B'.Rs s ^ (-P.r + 1) * bracket X ^ (etaBar P.r -
          1)) *
        qsq (st5ToMacro W X) := by
  obtain ⟨C, hC⟩ := (stdData P hadm).crit
  refine ⟨C, fun B' hB' hR s hs W hW hWr ↦ ?_⟩
  have hm : macroToSt5 (st5ToMacro W) = W := macroToSt5_st5ToMacro hWr
  have hfs : ContDiff ℝ ∞ (st5ToMacro W) := reSt5.contDiff.comp hW.1
  have hfc : HasCompactSupport (st5ToMacro W) := hW.2.1.comp_left (map_zero reSt5)
  have hR01 : (stdWeight P).R01 ≤ B'.R0 := (le_max_right _ _).trans hR
  have hL := macroToSt5_stdLEs P hB' s (hfs.differentiable (by simp)) (g := st5ToMacro W)
  rw [hm] at hL
  rw [XnInner_eq_re_xInner _ (by omega) _ _ ((admOp_stdLEs P hB' hs).smooth _ hfs) hfs hfc,
    hL, hm]
  have h := hC B'.R0 s hR01 B'.one_le_R0 hs W hW
  have hq : ∀ X, ‖W X‖ ^ 2 = qsq (st5ToMacro W X) := fun X ↦ by
    rw [← norm_embL_sq]
    exact congrArg (fun v ↦ ‖v‖ ^ 2) (congrFun hm X).symm
  simp only [hq] at h
  rw [B'.Rs_eq, hB'.1]
  exact h

end Tests

end KineticTheory.Landau.Implosion

end
