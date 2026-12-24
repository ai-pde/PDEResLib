import PDEResLib.KineticTheory.Landau.Implosion.Bridge.A2.A2Linear
import PDEResLib.KineticTheory.Landau.Implosion.Bridge.A2.A2Uniform
import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Main
import PDEResLib.KineticTheory.Implosion.Bootstrap.Theorem92.FixedPointExt
import PDEResLib.KineticTheory.Landau.Implosion.Bridge.A2.Semigroup.A2Spectral

/-!
# The map `A₂` (BCGJVY (9.4)): construction and all properties except `A2_uniform`

`A₂(W₁)(s) = Re U(s)` with `U(s) = e^{sL_E}h₀ + Σᵢ ∫₀ˢ cᵢ(s') e^{(s−s')L_E}hᵢ ds'`, where
`K W₁(s) = Σᵢ cᵢ(s) Re hᵢ` (`kCoef`, `A2Coef`), and the test field `h₀ = −σ(u)` corrects the
unstable part: `u = U(Σᵢ cᵢ hᵢ) ∈ ran Q` is the canonical vector `∫₀^∞ e^{−s'L_E}Q(·)` of
Lemma 9.8 (`exists_unstable_correction`) for part B's
refined splitting at level `X^{2k_b}_{ℂ,η_}`, `k_b ≥ k + 6`, and `σ : ran Q → radial test fields`
is a linear right inverse of `Q ∘ ofRad` (finite dimension, density). Orbits are extended to
`s < 0` by Borel series (`orbitFn`), so `U` is jointly `C^∞` on `ℝ × ℝ³`; on bounded time
intervals it vanishes off a fixed ball (outward finite speed, `A2Speed`), which gives all
`η̄`-weighted statements. Since `U` is the canonical integral (no choice per input), `A₂` is
additive on macro families with `μ`-decaying `X^{2k}_{η_}` norms (`A2_sub`), and for `s ≥ 0`,
`A₂(W₁)(s)` depends only on `W₁` on `[0, ∞)`.

`exists_A2_full`: all six conjuncts of `exists_bridgeA2`. `A2_uniform` is proved there from the
explicit formula for `∂ₛʲU` and the uniform pointwise bounds of `A2Uniform.lean`
(`uniform_bound_reUfn`, `abs_kCoef_le_bar`). `exists_A2_core`: all conjuncts except
`A2_uniform` (a corollary of `exists_A2_full`).
-/

open MeasureTheory Set Filter Topology
open PDEResLib (bracket bracket_pos)
open scoped ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion.A2

open KineticTheory.Implosion
open KineticTheory.Landau.Implosion
open FluidEquations.CompressibleEuler.Implosion (ImplodingProfile R3)
open FluidEquations.CompressibleEuler.Implosion.LinearStability (St5 embL radialTest XPar XC ofRad
  ofRadL preOpX LERad Phi1Weight macro_linear_stability exists_c0Semigroup_LE lamEta
  denseRange_ofRad wNormSq)

local instance (p : XPar) (n : ℕ) : ContinuousSMul ℂ (XC p n) :=
  IsBoundedSMul.continuousSMul

/-! ### Auxiliary bounds -/

/-- `|cᵢ(f)| ≲ ‖f‖_{X^{2k}_{η_}}`. -/
theorem abs_kCoef_le (P : ImplodingProfile) {γ : ℝ} (hadm : Admissible γ P.r) (m : ℕ) {ϖ : ℝ}
    (hϖ : 0 < ϖ) : ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ f : MacroField, IsMacroRegular (etaBar P.r) f →
      ∀ i, |kCoef (stdEtaLow P γ) (stdData P hadm).M (stdData P hadm).g f i| ≤
        Kc * XnNorm (stdWt P) (2 * m) (stdEtaLow P γ) ϖ f := by
  set η := stdEtaLow P γ
  have hη : η ≤ etaBar P.r := (stdEtaLow_mem P hadm).2.le
  set G : Fin (stdData P hadm).N → ℝ := fun i => √(∫ X, bracket X ^ η *
    wNormSq (((stdData P hadm).g i : R3 → St5) X))
  set Kc := ∑ i, (stdData P hadm).M * G i * √(3 / 2 * ϖ⁻¹)
  have hG : ∀ i, 0 ≤ G i := fun i => Real.sqrt_nonneg _
  refine ⟨Kc, Finset.sum_nonneg fun i _ => by
    have := (stdData P hadm).M_nonneg; have := hG i; positivity, fun f hf i => ?_⟩
  have hfr : IsMacroRegular η f := isMacroRegular_mono_bs hη hf
  have hfc : Continuous f := hf.1.continuous
  have hfi := integrable_macroPair_of_regular hη hf
  obtain ⟨hint, hle⟩ := integral_sqW_le_bs (stdWt P) m η hϖ hfr
  have hpair : ∫ X, bracket X ^ η * macroPair id id f f X ≤
      3 / 2 * (ϖ⁻¹ * XnInner (stdWt P) (2 * m) η ϖ f f) := by
    refine (integral_mono hfi (hint.const_mul (3 / 2)) fun X => ?_).trans ?_
    · have hj := (Real.rpow_pos_of_pos (bracket_pos X) η).le
      simp only [macroPair, id]
      rw [real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg (f X).2.2, mul_nonneg hj (sq_nonneg (f X).2.2)]
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hle (by norm_num)
  have hX : √(∫ X, bracket X ^ η * macroPair id id f f X) ≤
      √(3 / 2 * ϖ⁻¹) * XnNorm (stdWt P) (2 * m) η ϖ f := by
    rw [XnNorm, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hc : |kCoef η (stdData P hadm).M (stdData P hadm).g f i| ≤
      (stdData P hadm).M * G i * √(∫ X, bracket X ^ η * macroPair id id f f X) := by
    simp only [kCoef]
    rw [pair0Ext_apply η _ _ hfc, abs_mul, abs_of_nonneg (stdData P hadm).M_nonneg, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_pair0_le η
      ((stdData P hadm).g i).2.1.continuous ((stdData P hadm).g i).2.2.1 hfc hfi)
      (stdData P hadm).M_nonneg
  have hM := (stdData P hadm).M_nonneg
  calc |kCoef η (stdData P hadm).M (stdData P hadm).g f i|
      ≤ (stdData P hadm).M * G i * (√(3 / 2 * ϖ⁻¹) * XnNorm (stdWt P) (2 * m) η ϖ f) :=
        hc.trans (mul_le_mul_of_nonneg_left hX (mul_nonneg hM (hG i)))
    _ = ((stdData P hadm).M * G i * √(3 / 2 * ϖ⁻¹)) * XnNorm (stdWt P) (2 * m) η ϖ f := by
        ring
    _ ≤ Kc * XnNorm (stdWt P) (2 * m) η ϖ f := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        exact Finset.single_le_sum (f := fun i => (stdData P hadm).M * G i * √(3 / 2 * ϖ⁻¹))
          (fun j _ => by have := hG j; positivity) (Finset.mem_univ i)

/-- Every `Xⁿ_η` norm is controlled by an even one of order `≥ 2`. -/
theorem exists_even_le (Wt : SpatialWeight) (n : ℕ) (η : ℝ) {ϖ : ℝ} (hϖ : 0 ≤ ϖ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ W, IsMacroRegular η W →
      XnNorm Wt n η ϖ W ≤ C * XnNorm Wt (2 * m) η 1 W := by
  rcases Nat.even_or_odd' n with ⟨m₀, rfl | rfl⟩
  · obtain ⟨C, hC0, hC⟩ := XnNorm_even_le_bs Wt m₀ 1 η hϖ one_pos
    exact ⟨m₀ + 1, by omega, C, hC0, hC⟩
  · obtain ⟨C, hC0, hC⟩ := XnNorm_odd_le_bs Wt m₀ η hϖ one_pos
    exact ⟨m₀ + 3, by omega, C, hC0, fun W hW => by
      have := hC W hW; rwa [show 2 * m₀ + 6 = 2 * (m₀ + 3) by ring] at this⟩

/-- The `X^{2m}_η` norm of (the real part of) a test field. -/
theorem xnNorm_st5ToMacro_le_ofRad {P : ImplodingProfile} {χ : R3 → ℝ} (w : Phi1Weight P χ)
    (η : ℝ) {m : ℕ} (hm : 1 ≤ m) (W : radialTest) :
    XnNorm w.toSpatialWeight (2 * m) η 1 (st5ToMacro W) ≤
      ‖(ofRad W : XC (w.par η 1 one_pos) (2 * m))‖ := by
  have h := xnNorm_st5ToMacro_repr_le (w := w) (η := η) (hϖ := one_pos) (k := m + 3) hm
    (by omega) (ofRad W) (by rw [repr_ofRad (by omega)]; exact W.2.1) one_pos
  rwa [repr_ofRad (by omega), inclK_ofRad] at h

/-- `Re Σᵢ cᵢ(f) hᵢ = K f`. -/
theorem reSt5_sum_eq_stdKop (P : ImplodingProfile) {γ : ℝ} (hadm : Admissible γ P.r)
    (f : MacroField) (X : Vel 3) :
    reSt5 (∑ i, kCoef (stdEtaLow P γ) (stdData P hadm).M (stdData P hadm).g f i •
      (((stdData P hadm).h i : radialTest) : R3 → St5) X) = stdKop P hadm f X := by
  rw [stdKop, finRankK_eq]
  change reSt5 _ = reSt5 _
  congr 1
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.coe_smul]

/-- The equation for the real part of `U`. -/
theorem hasDerivAt_re_Ufn {P : ImplodingProfile} {χ : R3 → ℝ} {w : Phi1Weight P χ} {η ϖ : ℝ}
    {hϖ : 0 < ϖ} {k : ℕ} {T : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k))} {ψ : ℝ → ℝ}
    {L N : ℕ} {φ : Fin L → radialTest} {εφ : Fin L → ℕ → ℝ} {h : Fin N → radialTest}
    {εh : Fin N → ℕ → ℝ} (D : UData T ψ φ εφ h εh) (α : Fin L → ℂ) {c : Fin N → ℝ → ℝ}
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) {s : ℝ} (hs : 0 < s) (X : R3)
    (hUs : ContDiff ℝ ∞ (Ufn (fun l => orbitFn w η hϖ k T ψ (εφ l) (φ l))
      (fun i => orbitFn w η hϖ k T ψ (εh i) (h i)) α c s)) :
    HasDerivAt (fun τ => st5ToMacro (Ufn (fun l => orbitFn w η hϖ k T ψ (εφ l) (φ l))
        (fun i => orbitFn w η hϖ k T ψ (εh i) (h i)) α c τ) X)
      (stdLE P (st5ToMacro (Ufn (fun l => orbitFn w η hϖ k T ψ (εφ l) (φ l))
        (fun i => orbitFn w η hϖ k T ψ (εh i) (h i)) α c s)) X +
        reSt5 (∑ i, c i s • ((h i : radialTest) : R3 → St5) X)) s := by
  have hd := reSt5.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_Ufn D α hc hs X)
  refine hd.congr_deriv ?_
  rw [map_add]
  exact congrArg (· + reSt5 _) (congrFun (st5ToMacro_LE P hUs) X)

/-- If `fun q : ℝ × R3 => F q.1 q.2` is smooth, then `F s` is smooth. -/
theorem contDiff_slice {F : ℝ → R3 → St5} (hF : ContDiff ℝ ∞ fun q : ℝ × R3 => F q.1 q.2)
    (s : ℝ) : ContDiff ℝ ∞ (F s) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

/-- `duhFn c O 0 X` vanishes. -/
theorem duhFn_zero (c : ℝ → ℝ) (O : ℝ → R3 → St5) (X : R3) : duhFn c O 0 X = 0 :=
  intervalIntegral.integral_same

/-- `duhFn` is additive in the (continuous) coefficient. -/
theorem duhFn_sub {c₁ c₂ : ℝ → ℝ} {O : ℝ → R3 → St5} (h₁ : Continuous c₁) (h₂ : Continuous c₂)
    (hO : Continuous fun q : ℝ × R3 => O q.1 q.2) (s : ℝ) (X : R3) :
    duhFn (fun τ => c₁ τ - c₂ τ) O s X = duhFn c₁ O s X - duhFn c₂ O s X := by
  have hO' : Continuous fun s' => O (s - s') X :=
    hO.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
  simp only [duhFn, sub_smul]
  exact intervalIntegral.integral_sub ((h₁.smul hO').intervalIntegrable _ _)
    ((h₂.smul hO').intervalIntegrable _ _)

/-- `Ufn` is additive in the data (for continuous coefficients). -/
theorem Ufn_sub {L N : ℕ} {O : Fin L → ℝ → R3 → St5} {Oh : Fin N → ℝ → R3 → St5}
    (hOh : ∀ i, Continuous fun q : ℝ × R3 => Oh i q.1 q.2) (α₁ α₂ : Fin L → ℂ)
    {c₁ c₂ : Fin N → ℝ → ℝ} (h₁ : ∀ i, Continuous (c₁ i)) (h₂ : ∀ i, Continuous (c₂ i))
    (s : ℝ) (X : R3) :
    Ufn O Oh (fun l => α₁ l - α₂ l) (fun i τ => c₁ i τ - c₂ i τ) s X =
      Ufn O Oh α₁ c₁ s X - Ufn O Oh α₂ c₂ s X := by
  simp only [Ufn, sub_smul, Finset.sum_sub_distrib,
    fun i => duhFn_sub (h₁ i) (h₂ i) (hOh i) s X]
  abel

variable (P : ImplodingProfile) {γ : ℝ} (hadm : Admissible γ P.r) (hc : LandauCoercive γ)
  (ht : LandauTrilinear γ)

/-- **The map `A₂`**: all six conjuncts of `exists_bridgeA2` (in its order); `A2_uniform` is the
fourth, `A2_sub` the last. -/
theorem exists_A2_full : ∃ A2 : (ℝ → MacroField) → ℝ → MacroField,
    (∀ W1, IsMacroFamily (etaBar P.r) W1 →
      IsMacroFamily (etaBar P.r) (A2 W1) ∧ IsMacroFamilyLoc (etaBar P.r) (A2 W1) ∧
      ∀ s, 0 < s → ∀ X,
        HasDerivAt (fun τ => A2 W1 τ X) (stdLE P (A2 W1 s) X + stdKop P hadm (W1 s) X) s) ∧
    (∃ C : ℝ, ∀ W1, IsMacroFamily (etaBar P.r) W1 → ∀ M : ℝ,
      (∀ s, 0 ≤ s → Real.exp (2 / 3 * omega γ P.r * s) *
        XnNorm (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ (W1 s) ≤ M) →
      ∀ s, 0 ≤ s →
        XnNorm (stdWt P) (2 * stdK P + 6) (stdEtaLow P γ) (stdData P hadm).ϖ (A2 W1 s) ≤
          C * Real.exp (-((stdParams P hadm hc ht).lamS * s)) * M) ∧
    (∀ n : ℕ, ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ W1, IsMacroFamily (etaBar P.r) W1 →
      (∀ s, 0 ≤ s → XnNorm (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ (W1 s) ≤
        (δ * Real.exp (-(omega γ P.r * s))) ^ (2 / 3 : ℝ)) →
      XnNorm (stdWt P) n (etaBar P.r) (stdData P hadm).ϖ (A2 W1 0) ≤ C * δ ^ (2 / 3 : ℝ)) ∧
    (∀ (n j : ℕ) (T : ℝ) (Min : ℕ → ℝ), ∃ C : ℝ, ∀ W1, IsMacroFamily (etaBar P.r) W1 →
      (∀ s, 0 ≤ s → Real.exp (2 / 3 * omega γ P.r * s) *
        XnNorm (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ (W1 s) ≤ 1) →
      (∀ i < j, ∀ s ∈ Icc 0 T,
        XnNorm (stdWt P) 0 (etaBar P.r) (stdData P hadm).ϖ (iterDtW i W1 s) ≤ Min i) →
      ∀ s ∈ Icc 0 T, XnNorm (stdWt P) n (etaBar P.r) (stdData P hadm).ϖ (iterDtW j (A2 W1) s) ≤
        C) ∧
    (∃ R : ℝ, ∀ W1, IsMacroFamily (etaBar P.r) W1 → ∀ X : Vel 3, R ≤ ‖X‖ → A2 W1 0 X = 0) ∧
    (∀ Wa Wb, IsMacroFamily (etaBar P.r) Wa → IsMacroFamily (etaBar P.r) Wb →
      (∃ M, ∀ s, 0 ≤ s → Real.exp (2 / 3 * omega γ P.r * s) *
        XnNorm (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ (Wa s) ≤ M) →
      (∃ M, ∀ s, 0 ≤ s → Real.exp (2 / 3 * omega γ P.r * s) *
        XnNorm (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ (Wb s) ≤ M) →
      ∀ s, 0 ≤ s → A2 (fun τ => Wa τ - Wb τ) s = A2 Wa s - A2 Wb s) := by
  classical
  -- part B at the level `2k_b`
  have hχ := isRadialCutoff_stdCutoff P
  have hr := P.r_le_two
  have hη := stdEtaLow_mem P hadm
  obtain ⟨km, -, hmls⟩ := macro_linear_stability P hχ (stdWeight P) hr
  obtain ⟨Rη, -, hkη⟩ := hmls _ hη
  obtain ⟨kg, -, hgen⟩ := exists_c0Semigroup_LE P hχ (stdWeight P) hr
  obtain ⟨kb, hkb⟩ : ∃ kb, kb = max (max km kg) (stdK P + 6) := ⟨_, rfl⟩
  have hkbm : km ≤ kb := by rw [hkb]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hkbg : kg ≤ kb := by rw [hkb]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hkbK : stdK P + 6 ≤ kb := by rw [hkb]; exact le_max_right _ _
  obtain ⟨ϖb, hϖb, -, -, -, -, -, -, -, TL, -, hTL, -, -, -, -, hsplit⟩ := hkη kb hkbm
  -- the rates
  have hSU : (stdParams P hadm hc ht).lamS < (stdParams P hadm hc ht).lamU :=
    (stdParams P hadm hc ht).lamS_lt
  have hUμ : (stdParams P hadm hc ht).lamU < 2 / 3 * omega γ P.r :=
    (stdParams P hadm hc ht).lamU_lt
  have hω : 0 < omega γ P.r := hadm.omega_pos
  have hlt : (stdParams P hadm hc ht).lamS < lamEta P (stdEtaLow P γ) := by
    have h1 : omega γ P.r < (stdParams P hadm hc ht).lam1 := (stdParams P hadm hc ht).lam1_gt
    have h2 := lam1_lt_lamEta P hadm hc ht
    linarith
  obtain ⟨Q, hQ, hfin, hcomm, hdom, hdec, -, -⟩ := hsplit _ hlt
  obtain ⟨Q', hQ', hfin', hcomm', hdom', hdec', -, hspec'⟩ :=
    exists_refined_splitting TL Q hQ hfin hcomm hdom hSU hdec
  obtain ⟨Cu, hCu0, Ucor, hUQ, hUsub, hUspec⟩ :=
    exists_unstable_correction TL Q' hQ' hfin' hcomm' hdom' hSU hUμ hdec' hspec'
  -- the right inverse `σ` of `Q' ∘ ofRad`
  haveI := hfin'
  let p := (stdWeight P).par (stdEtaLow P γ) ϖb hϖb
  let V := LinearMap.range (Q' : XC p (2 * kb) →ₗ[ℂ] XC p (2 * kb))
  have hQV : ∀ v ∈ V, Q' v = v := fun v hv => Q_of_mem Q' hQ' hv
  let PV : XC p (2 * kb) →L[ℂ] V := Q'.codRestrict V (fun x => LinearMap.mem_range_self _ x)
  let fV : radialTest →ₗ[ℂ] V := PV.toLinearMap ∘ₗ ofRadL p (2 * kb)
  have hsurj : LinearMap.range fV = ⊤ := by
    have hPVs : Function.Surjective PV := fun v => ⟨v, Subtype.ext (hQV v v.2)⟩
    have hd : DenseRange (PV ∘ (ofRad : radialTest → XC p (2 * kb))) :=
      hPVs.denseRange.comp (denseRange_ofRad p (2 * kb)) PV.continuous
    have hcl : IsClosed ((LinearMap.range fV : Submodule ℂ V) : Set V) :=
      Submodule.closed_of_finiteDimensional _
    refine eq_top_iff.2 fun v _ => ?_
    have hv := hd v
    have hrange : Set.range (PV ∘ (ofRad : radialTest → XC p (2 * kb))) =
        ((LinearMap.range fV : Submodule ℂ V) : Set V) := (LinearMap.coe_range fV).symm
    rw [hrange, hcl.closure_eq] at hv
    exact hv
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective fV hsurj
  have hσQ : ∀ v : V, Q' (ofRad (σ v)) = v := fun v =>
    congrArg Subtype.val (LinearMap.congr_fun hσ v)
  let b := Module.finBasis ℂ V
  let φ : Fin (Module.finrank ℂ V) → radialTest := fun l => σ (b l)
  have hσsum : ∀ v : V, σ v = ∑ l, b.repr v l • φ l := fun v => by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    simp only [map_smul, φ]
  -- the orbits
  obtain ⟨ψ, hψ, hψ1, hψ0⟩ := exists_cutoff
  have hgenL : ∀ n, kg ≤ n → ∃ Tn : C0Semigroup ℂ (XC p (2 * n)),
      Tn.generator = (preOpX p (2 * n) (LERad P)).closure := fun n hn => by
    obtain ⟨T, hT, -⟩ := hgen _ hη n hn ϖb hϖb
    exact ⟨T, hT⟩
  let h : Fin (stdData P hadm).N → radialTest := (stdData P hadm).h
  choose εφ hεφ using fun l => exists_epsOK (stdWeight P) (stdEtaLow P γ) hϖb (φ l)
  choose εh hεh using fun i => exists_epsOK (stdWeight P) (stdEtaLow P γ) hϖb (h i)
  have D : UData TL ψ φ εφ h εh := ⟨by omega, hTL, hψ, hψ1, hψ0, hεφ, hεh⟩
  let O := fun l => orbitFn (stdWeight P) (stdEtaLow P γ) hϖb kb TL ψ (εφ l) (φ l)
  let Oh := fun i => orbitFn (stdWeight P) (stdEtaLow P γ) hϖb kb TL ψ (εh i) (h i)
  have hOs : ∀ l, ContDiff ℝ ∞ fun q : ℝ × R3 => O l q.1 q.2 := fun l =>
    contDiff_orbitFn (by omega) hTL hgenL hψ hψ1 hψ0 (hεφ l)
  have hOhs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × R3 => Oh i q.1 q.2 := fun i =>
    contDiff_orbitFn (by omega) hTL hgenL hψ hψ1 hψ0 (hεh i)
  have hOsupp : ∀ T : ℝ, ∃ R : ℝ, (∀ l, ∀ τ ∈ Icc (-T) T, ∀ X : R3, R < ‖X‖ → O l τ X = 0) ∧
      (∀ i, ∀ τ ∈ Icc (-T) T, ∀ X : R3, R < ‖X‖ → Oh i τ X = 0) := by
    intro T
    choose R1 hR1 using fun l => orbitFn_eq_zero_far (by omega) hTL hgenL hψ hψ1 hψ0 (hεφ l) T
    choose R2 hR2 using fun i => orbitFn_eq_zero_far (by omega) hTL hgenL hψ hψ1 hψ0 (hεh i) T
    have h1 : ∀ l, R1 l ≤ ∑ l, |R1 l| + ∑ i, |R2 i| := fun l => by
      have := Finset.single_le_sum (f := fun l => |R1 l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)
      have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (R2 i))
      linarith [le_abs_self (R1 l)]
    have h2 : ∀ i, R2 i ≤ ∑ l, |R1 l| + ∑ i, |R2 i| := fun i => by
      have := Finset.single_le_sum (f := fun i => |R2 i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
      have := Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) => abs_nonneg (R1 l))
      linarith [le_abs_self (R2 i)]
    exact ⟨_, fun l τ hτ X hX => hR1 l τ hτ X ((h1 l).trans_lt hX),
      fun i τ hτ X hX => hR2 i τ hτ X ((h2 i).trans_lt hX)⟩
  -- the data of `W₁`
  let cW : (ℝ → MacroField) → Fin (stdData P hadm).N → ℝ → ℝ := fun W1 i s =>
    kCoef (stdEtaLow P γ) (stdData P hadm).M (stdData P hadm).g (W1 s) i
  let fW : (ℝ → MacroField) → ℝ → XC p (2 * kb) := fun W1 =>
    forceC (w := stdWeight P) (η := stdEtaLow P γ) (hϖ := hϖb) (k := kb) h (cW W1)
  let uW : (ℝ → MacroField) → XC p (2 * kb) := fun W1 => Ucor (fW W1)
  have huW : ∀ W1, Q' (uW W1) = uW W1 := fun W1 => hUQ (fW W1)
  let uV : (ℝ → MacroField) → V := fun W1 => ⟨uW W1, uW W1, huW W1⟩
  let αW : (ℝ → MacroField) → Fin (Module.finrank ℂ V) → ℂ := fun W1 l => b.repr (-uV W1) l
  -- common facts
  have hcW : ∀ W1, IsMacroFamily (etaBar P.r) W1 → ∀ i, ContDiff ℝ ∞ (cW W1 i) :=
    fun W1 hW1 i => (contDiff_kCoef _ _ _ hW1.1 i).1
  have hU : ∀ W1, IsMacroFamily (etaBar P.r) W1 →
      ContDiff ℝ ∞ fun q : ℝ × R3 => Ufn O Oh (αW W1) (cW W1) q.1 q.2 :=
    fun W1 hW1 => contDiff_Ufn hOs hOhs _ (hcW W1 hW1)
  have hA : ∀ W1, IsMacroFamily (etaBar P.r) W1 →
      ContDiff ℝ ∞ fun q : ℝ × Vel 3 => st5ToMacro (Ufn O Oh (αW W1) (cW W1) q.1) q.2 :=
    fun W1 hW1 => reSt5.contDiff.comp (hU W1 hW1)
  have hsuppA : ∀ W1 (T : ℝ), ∃ R : ℝ, ∀ s ∈ Icc (-T) T, ∀ X : Vel 3, R < ‖X‖ →
      st5ToMacro (Ufn O Oh (αW W1) (cW W1) s) X = 0 := fun W1 T => by
    obtain ⟨R, h1, h2⟩ := hOsupp T
    refine ⟨R, fun s hs X hX => ?_⟩
    change reSt5 _ = 0
    rw [Ufn_eq_zero_far h1 h2 _ _ s hs X hX, map_zero]
  have hU0 : ∀ W1, Ufn O Oh (αW W1) (cW W1) 0 = (σ (-uV W1) : R3 → St5) := fun W1 => by
    funext X
    simp only [Ufn, duhFn_zero, Finset.sum_const_zero, add_zero, O,
      orbitFn_zero (show 2 ≤ kb by omega)]
    rw [hσsum, Submodule.coe_sum, Finset.sum_apply]
    rfl
  obtain ⟨Kc, hKc0, hKc⟩ := abs_kCoef_le P hadm (stdK P) (stdData P hadm).ϖ_pos
  let Hn := ∑ i, ‖(ofRad (h i) : XC p (2 * kb))‖
  have hHn : 0 ≤ Hn := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hfb : ∀ W1, IsMacroFamily (etaBar P.r) W1 → ∀ (B : ℝ → ℝ),
      (∀ s, 0 ≤ s → XnNorm (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ (W1 s) ≤
        B s) → ∀ s, 0 ≤ s → ‖fW W1 s‖ ≤ Kc * Hn * B s := by
    intro W1 hW1 B hB s hs
    have hBs := hB s hs
    calc ‖fW W1 s‖ ≤ ∑ i, ‖cW W1 i s • (ofRad (h i) : XC p (2 * kb))‖ := norm_sum_le _ _
      _ = ∑ i, |cW W1 i s| * ‖(ofRad (h i) : XC p (2 * kb))‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i, Kc * B s * ‖(ofRad (h i) : XC p (2 * kb))‖ := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact (hKc _ (hW1.2.1 s).1 i).trans (mul_le_mul_of_nonneg_left hBs hKc0)
      _ = Kc * Hn * B s := by
          simp only [Hn, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
  have hcont : ∀ W1, IsMacroFamily (etaBar P.r) W1 → Continuous (fW W1) := fun W1 hW1 =>
    continuous_finsetSum _ fun i _ => (hcW W1 hW1 i).continuous.smul continuous_const
  have huspec : ∀ W1, IsMacroFamily (etaBar P.r) W1 → ∀ M : ℝ,
      (∀ s, 0 ≤ s → ‖fW W1 s‖ ≤ M * Real.exp (-(2 / 3 * omega γ P.r) * s)) →
      ‖uW W1‖ ≤ Cu * M ∧ ∀ s, 0 ≤ s → ‖TL s (-uW W1) + ∫ s' in (0 : ℝ)..s,
        TL (s - s') (fW W1 s')‖ ≤ Cu * M * Real.exp (-(stdParams P hadm hc ht).lamS * s) := by
    intro W1 hW1 M hM
    exact hUspec (fW W1) (hcont W1 hW1) M hM
  -- the decay of the forcing for inputs in the decay class of Lemma 9.8
  have hfdec : ∀ W1, IsMacroFamily (etaBar P.r) W1 → ∀ M : ℝ,
      (∀ s, 0 ≤ s → Real.exp (2 / 3 * omega γ P.r * s) *
        XnNorm (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ (W1 s) ≤ M) →
      ∀ s, 0 ≤ s → ‖fW W1 s‖ ≤ Kc * Hn * M * Real.exp (-(2 / 3 * omega γ P.r) * s) := by
    intro W1 hW1 M hM
    have hB : ∀ s, 0 ≤ s → XnNorm (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ
        (W1 s) ≤ M * Real.exp (-(2 / 3 * omega γ P.r) * s) := fun s hs => by
      have h1 := hM s hs
      rw [show -(2 / 3 * omega γ P.r) * s = -(2 / 3 * omega γ P.r * s) by ring, Real.exp_neg,
        ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact h1
    exact fun s hs => (hfb W1 hW1 _ hB s hs).trans (le_of_eq (by ring))
  refine ⟨fun W1 s X => st5ToMacro (Ufn O Oh (αW W1) (cW W1) s) X, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- the macro-family properties and the equation
  · intro W1 hW1
    have hcc : ∀ i, Continuous (cW W1 i) := fun i => (hcW W1 hW1 i).continuous
    refine ⟨⟨hA W1 hW1, fun s => ⟨?_, isRadialMacro_Ufn D _ hcc s⟩,
      fun j s _ => isMacroRegular_iterDtW_of_supp (hA W1 hW1) (hsuppA W1) _ j s⟩,
      isMacroFamilyLoc_of_supp (hA W1 hW1) (hsuppA W1) _, fun s hs X => ?_⟩
    · have := isMacroRegular_iterDtW_of_supp (hA W1 hW1) (hsuppA W1) (etaBar P.r) 0 s
      rwa [Implosion.MacroStability.iterDtW_zero_eq_fpe] at this
    · have hUs : ContDiff ℝ ∞ (Ufn O Oh (αW W1) (cW W1) s) :=
        contDiff_slice (F := fun s => Ufn O Oh (αW W1) (cW W1) s) (hU W1 hW1) s
      have hd := hasDerivAt_re_Ufn D (αW W1) (hcW W1 hW1) hs X hUs
      rw [reSt5_sum_eq_stdKop P hadm (W1 s) X] at hd
      exact hd
  -- `A2_bound`
  · set J : V →L[ℂ] XC p (2 * kb) := LinearMap.toContinuousLinearMap (ofRadL p (2 * kb) ∘ₗ σ)
    obtain ⟨Cd, hCd⟩ := hdec'
    let ι := inclK (stdWeight P) (stdEtaLow P γ) (stdData P hadm).ϖ_pos hϖb
      (show 2 * (stdK P + 3) ≤ 2 * kb by omega)
    refine ⟨‖ι‖ * (Cu * (Kc * Hn) + max Cd 0 * (‖J‖ + 1) * (Cu * (Kc * Hn))),
      fun W1 hW1 M hM s hs => ?_⟩
    have hcc : ∀ i, Continuous (cW W1 i) := fun i => (hcW W1 hW1 i).continuous
    have hM0 : 0 ≤ M := by
      have := hM 0 le_rfl
      rw [mul_zero, Real.exp_zero, one_mul] at this
      exact (Real.sqrt_nonneg _).trans this
    obtain ⟨hun, hdecay⟩ := huspec W1 hW1 (Kc * Hn * M) (hfdec W1 hW1 M hM)
    let a := Yc (stdWeight P) (stdEtaLow P γ) hϖb kb TL ψ φ εφ h εh (αW W1) (cW W1) s
    have hJ : (ofRad (∑ l, αW W1 l • φ l) : XC p (2 * kb)) = J (-uV W1) := by
      rw [← hσsum]; rfl
    have ha : a = (TL s (-uW W1) + ∫ s' in (0 : ℝ)..s, TL (s - s') (fW W1 s')) +
        TL s (J (-uV W1) + uW W1) := by
      rw [show a = _ from Yc_eq_mild D (αW W1) hcc hs, C0Semigroup.mild, hJ]
      show _ = (TL s (-uW W1) + ∫ s' in (0 : ℝ)..s, TL (s - s') (forceC (w := stdWeight P)
        (η := stdEtaLow P γ) (hϖ := hϖb) (k := kb) h (cW W1) s')) + _
      rw [map_add (TL s), map_neg (TL s)]
      abel
    have hQ0 : Q' (J (-uV W1) + uW W1) = 0 := by
      rw [map_add, show J (-uV W1) = ofRad (σ (-uV W1)) from rfl, hσQ, huW]
      simp [uV]
    have hy : ‖J (-uV W1) + uW W1‖ ≤ (‖J‖ + 1) * (Cu * (Kc * Hn * M)) := by
      have h1 : ‖J (-uV W1)‖ ≤ ‖J‖ * ‖uW W1‖ := by
        refine (J.le_opNorm _).trans (le_of_eq ?_)
        rw [norm_neg]; rfl
      calc ‖J (-uV W1) + uW W1‖ ≤ ‖J‖ * ‖uW W1‖ + ‖uW W1‖ :=
            (norm_add_le _ _).trans (add_le_add h1 le_rfl)
        _ = (‖J‖ + 1) * ‖uW W1‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hun (by positivity)
    have hTy : ‖TL s (J (-uV W1) + uW W1)‖ ≤ max Cd 0 *
        Real.exp (-(stdParams P hadm hc ht).lamS * s) * ((‖J‖ + 1) * (Cu * (Kc * Hn * M))) := by
      refine (hCd s hs _ hQ0).trans ?_
      have he := (Real.exp_pos (-(stdParams P hadm hc ht).lamS * s)).le
      calc Cd * Real.exp (-(stdParams P hadm hc ht).lamS * s) * ‖J (-uV W1) + uW W1‖
          ≤ max Cd 0 * Real.exp (-(stdParams P hadm hc ht).lamS * s) *
            ‖J (-uV W1) + uW W1‖ := by gcongr; exact le_max_left _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hy (mul_nonneg (le_max_right _ _) he)
    have hna : ‖a‖ ≤ (Cu * (Kc * Hn) + max Cd 0 * (‖J‖ + 1) * (Cu * (Kc * Hn))) *
        Real.exp (-((stdParams P hadm hc ht).lamS * s)) * M := by
      rw [ha]
      refine (norm_add_le _ _).trans ((add_le_add (hdecay s hs) hTy).trans (le_of_eq ?_))
      rw [show -((stdParams P hadm hc ht).lamS * s) = -(stdParams P hadm hc ht).lamS * s by ring]
      ring
    have hrep : repr a = Ufn O Oh (αW W1) (cW W1) s := repr_Yc D (αW W1) hcc s
    have hsm : ContDiff ℝ ∞ (repr a) := by
      rw [hrep]; exact contDiff_slice (F := fun s => Ufn O Oh (αW W1) (cW W1) s) (hU W1 hW1) s
    have hx := xnNorm_st5ToMacro_repr_le (w := stdWeight P) (k₀ := stdK P + 3) (by omega)
      (by omega) a hsm (stdData P hadm).ϖ_pos
    have e1 : (fun X => st5ToMacro (Ufn O Oh (αW W1) (cW W1) s) X) = st5ToMacro (repr a) := by
      rw [hrep]
    change XnNorm (stdWeight P).toSpatialWeight (2 * stdK P + 6) (stdEtaLow P γ)
      (stdData P hadm).ϖ (fun X => st5ToMacro (Ufn O Oh (αW W1) (cW W1) s) X) ≤ _
    rw [e1, show 2 * stdK P + 6 = 2 * (stdK P + 3) by ring]
    refine hx.trans ((ι.le_opNorm a).trans ?_)
    rw [mul_assoc (‖ι‖), mul_assoc (‖ι‖)]
    refine mul_le_mul_of_nonneg_left (hna.trans (le_of_eq ?_)) (norm_nonneg _)
    ring
  -- `A2_initial`
  · intro n
    obtain ⟨m, hm1, Cn, hCn0, hCn⟩ := exists_even_le (stdWt P) n (etaBar P.r)
      (stdData P hadm).ϖ_pos.le
    let J' : V →L[ℂ] XC ((stdWeight P).par (etaBar P.r) 1 one_pos) (2 * m) :=
      LinearMap.toContinuousLinearMap (ofRadL _ (2 * m) ∘ₗ σ)
    refine ⟨Cn * ‖J'‖ * (Cu * (Kc * Hn)), fun δ hδ hδ1 W1 hW1 hyp => ?_⟩
    have hB : ∀ s, 0 ≤ s → XnNorm (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ
        (W1 s) ≤ δ ^ (2 / 3 : ℝ) * Real.exp (-(2 / 3 * omega γ P.r) * s) := fun s hs => by
      refine (hyp s hs).trans (le_of_eq ?_)
      rw [Real.mul_rpow hδ.le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2
      ring
    obtain ⟨hun, -⟩ := huspec W1 hW1 (Kc * Hn * δ ^ (2 / 3 : ℝ)) fun s hs =>
      (hfb W1 hW1 _ hB s hs).trans (le_of_eq (by ring))
    have hreg : IsMacroRegular (etaBar P.r) (st5ToMacro (σ (-uV W1) : R3 → St5)) :=
      (st5ToMacro_regular (σ (-uV W1)).2 _).1
    have e0 : (fun X => st5ToMacro (Ufn O Oh (αW W1) (cW W1) 0) X) =
        st5ToMacro (σ (-uV W1) : R3 → St5) := by rw [hU0]
    change XnNorm (stdWt P) n (etaBar P.r) (stdData P hadm).ϖ
      (fun X => st5ToMacro (Ufn O Oh (αW W1) (cW W1) 0) X) ≤ _
    rw [e0]
    have hδ0 : 0 ≤ δ ^ (2 / 3 : ℝ) := Real.rpow_nonneg hδ.le _
    calc XnNorm (stdWt P) n (etaBar P.r) (stdData P hadm).ϖ (st5ToMacro (σ (-uV W1)))
        ≤ Cn * XnNorm (stdWt P) (2 * m) (etaBar P.r) 1 (st5ToMacro (σ (-uV W1))) :=
          hCn _ hreg
      _ ≤ Cn * ‖J' (-uV W1)‖ :=
          mul_le_mul_of_nonneg_left (xnNorm_st5ToMacro_le_ofRad (stdWeight P) (etaBar P.r) hm1
            _) hCn0
      _ ≤ Cn * (‖J'‖ * ‖uW W1‖) := by
          refine mul_le_mul_of_nonneg_left ((J'.le_opNorm _).trans (le_of_eq ?_)) hCn0
          rw [norm_neg]; rfl
      _ ≤ Cn * (‖J'‖ * (Cu * (Kc * Hn * δ ^ (2 / 3 : ℝ)))) := by gcongr
      _ = Cn * ‖J'‖ * (Cu * (Kc * Hn)) * δ ^ (2 / 3 : ℝ) := by ring
  -- `A2_uniform`: the explicit formula for `∂ₛʲU` and uniform pointwise bounds
  · intro n j T Min
    obtain ⟨K, hK⟩ := uniform_bound_reUfn (stdWt P) (etaBar P.r) (stdData P hadm).ϖ hOs hOhs
      hOsupp n j T
    obtain ⟨Kb, hKb0, hKb⟩ := abs_kCoef_le_bar P hadm (stdData P hadm).ϖ_pos
    let co : Fin (Module.finrank ℂ V) → V →L[ℂ] ℂ := fun l =>
      LinearMap.toContinuousLinearMap (b.coord l)
    set Cα := ∑ l, ‖co l‖ * (Cu * (Kc * Hn)) with hCα
    have hCα0 : 0 ≤ Cα := Finset.sum_nonneg fun l _ => by positivity
    set Am := ∑ m ∈ Finset.range j, Kb * |Min m| with hAm
    have hAm0 : 0 ≤ Am := Finset.sum_nonneg fun m _ => by positivity
    refine ⟨K * (Cα + Kc + Am), fun W1 hW1 hyp hMin s hs => ?_⟩
    have hun := (huspec W1 hW1 (Kc * Hn * 1) (hfdec W1 hW1 1 hyp)).1
    have hα : ∀ l, ‖αW W1 l‖ ≤ Cα + Kc + Am := fun l => by
      have e : αW W1 l = co l (-uV W1) := by
        simp only [co, αW, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
      have h1 : ‖co l (-uV W1)‖ ≤ ‖co l‖ * (Cu * (Kc * Hn)) := by
        refine ((co l).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        rw [norm_neg]
        exact hun.trans (le_of_eq (by ring))
      have h2 := Finset.single_le_sum (f := fun l => ‖co l‖ * (Cu * (Kc * Hn)))
        (fun l _ => by positivity) (Finset.mem_univ l)
      rw [e]
      linarith
    have hX1 : ∀ s, 0 ≤ s → XnNorm (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ
        (W1 s) ≤ 1 := fun s hs => by
      have h := hyp s hs
      have he : 1 ≤ Real.exp (2 / 3 * omega γ P.r * s) := Real.one_le_exp (by positivity)
      have h0 : 0 ≤ XnNorm (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ (W1 s) :=
        Real.sqrt_nonneg _
      nlinarith
    have hc0 : ∀ i, ∀ s ∈ Icc 0 T, |cW W1 i s| ≤ Cα + Kc + Am := fun i s hs => by
      have h := hKc _ (hW1.2.1 s).1 i
      have h1 := mul_le_mul_of_nonneg_left (hX1 s hs.1) hKc0
      change |kCoef (stdEtaLow P γ) (stdData P hadm).M (stdData P hadm).g (W1 s) i| ≤ _
      linarith
    have hcm : ∀ i, ∀ m < j, ∀ s ∈ Icc 0 T, |iteratedDeriv m (cW W1 i) s| ≤ Cα + Kc + Am :=
      fun i m hm s hs => by
        have e := (contDiff_kCoef (stdEtaLow P γ) (stdData P hadm).M (stdData P hadm).g hW1.1
          i).2 m s
        change |iteratedDeriv m (fun s => kCoef (stdEtaLow P γ) (stdData P hadm).M
          (stdData P hadm).g (W1 s) i) s| ≤ _
        rw [e]
        have h := hKb _ (hW1.2.2 m s hs.1) i
        have h1 := mul_le_mul_of_nonneg_left (hMin m hm s hs) hKb0
        have h2 : Kb * Min m ≤ Kb * |Min m| := mul_le_mul_of_nonneg_left (le_abs_self _) hKb0
        have h3 := Finset.single_le_sum (f := fun m => Kb * |Min m|)
          (fun m _ => by positivity) (Finset.mem_range.2 hm)
        linarith
    exact hK _ (αW W1) (cW W1) (by positivity) (hcW W1 hW1) hα hc0 hcm s hs
  -- the support of `A₂(W₁)(0)`
  · choose Rφ hRφpos hRφ using fun l => (φ l).2.2.1.exists_pos_le_norm
    refine ⟨∑ l, |Rφ l|, fun W1 _ X hX => ?_⟩
    change reSt5 (Ufn O Oh (αW W1) (cW W1) 0 X) = 0
    rw [hU0, hσsum, Submodule.coe_sum, Finset.sum_apply,
      Finset.sum_eq_zero fun l _ => ?_, map_zero]
    have hl : Rφ l ≤ ‖X‖ := (le_abs_self _).trans ((Finset.single_le_sum
      (f := fun l => |Rφ l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)).trans hX)
    rw [Submodule.coe_smul, Pi.smul_apply, hRφ l X hl, smul_zero]
  -- `A2_sub`: every ingredient is additive (no choice depends on the input)
  · rintro Wa Wb ha hb ⟨Ma, hMa⟩ ⟨Mb, hMb⟩ s -
    have hcW_sub : cW (fun τ => Wa τ - Wb τ) = fun i τ => cW Wa i τ - cW Wb i τ := by
      funext i τ
      simp only [cW, kCoef, map_sub, mul_sub]
    have hfW_sub : fW (fun τ => Wa τ - Wb τ) = fW Wa - fW Wb := by
      funext τ
      simp only [fW, forceC, hcW_sub, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    have huV_sub : uV (fun τ => Wa τ - Wb τ) = uV Wa - uV Wb := by
      refine Subtype.ext ?_
      change Ucor (fW _) = Ucor (fW Wa) - Ucor (fW Wb)
      rw [hfW_sub]
      exact hUsub _ _ (hcont Wa ha) (hcont Wb hb) ⟨_, hfdec Wa ha Ma hMa⟩
        ⟨_, hfdec Wb hb Mb hMb⟩
    have hαW_sub : αW (fun τ => Wa τ - Wb τ) = fun l => αW Wa l - αW Wb l := by
      funext l
      simp only [αW, huV_sub, neg_sub', map_sub, Finsupp.sub_apply]
    funext X
    change reSt5 (Ufn O Oh (αW _) (cW _) s X) =
      reSt5 (Ufn O Oh (αW Wa) (cW Wa) s X) - reSt5 (Ufn O Oh (αW Wb) (cW Wb) s X)
    rw [← map_sub, hαW_sub, hcW_sub, Ufn_sub (fun i => (hOhs i).continuous) _ _
      (fun i => (hcW Wa ha i).continuous) (fun i => (hcW Wb hb i).continuous)]

end KineticTheory.Landau.Implosion.A2
