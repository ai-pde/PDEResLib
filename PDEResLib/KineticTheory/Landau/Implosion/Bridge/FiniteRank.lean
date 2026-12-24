import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Compact.Proof
import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Jets
import PDEResLib.KineticTheory.Landau.Implosion.Bridge.Fields

/-!
# The bridge to part B: the finite-rank compact part `K` (BCGJVY Proposition 4.6)

Part of `KineticTheory/Equations/Landau/Implosion/Bridge.lean` (see there for the overview). Section 3:
the finite-rank operator `K` on real macro fields (`finRankK`, `finRankK_finiteRank`,
`finRankK_regular`), Cauchy–Schwarz for the `X⁰` pairing and Proposition 4.6 (c).
-/

open PDEResLib (bracket bracket_pos continuous_bracket_rpow)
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

/-! ### 3. The finite-rank compact part `K` (Proposition 4.6) -/

/-- **The finite-rank data of Proposition 4.6** in `X^{2k}_η` (part B, `compact_perturbation`,
whose statement hides them): `K₀f = Σᵢ M⟨gᵢ, f⟩_{X⁰_η} hᵢ` with real radial test fields
`gᵢ, hᵢ` (`supp hᵢ ⊂ B̄(0, 4R_η)`), `⟨hᵢ, ·⟩_{X^{2k}_η} = ⟨gᵢ, ·⟩_{X⁰_η}`, the dissipativity
(4.18) of `L_{E,s} − K` and `L_E − K` in `X^{2k}_η`, and (4.5a) in `X^{2k+2}_η` (same `ϖ`). -/
structure CompactData {P : ImplodingProfile} {χ : R3 → ℝ} (w : Phi1Weight P χ) (η : ℝ) (k : ℕ)
    where
  /-- Weight of the lower-order term in the macro inner product. -/
  ϖ : ℝ
  /-- `ϖ` is positive. -/
  ϖ_pos : 0 < ϖ
  /-- The radius controlling the support of the finite-rank correction fields. -/
  R : ℝ
  /-- `R` is positive. -/
  R_pos : 0 < R
  /-- The constant in the bounds for the corrected linearized operator. -/
  Cb : ℝ
  /-- The number of radial tests in the finite-rank correction. -/
  N : ℕ
  /-- The radial fields representing the correction functionals in the lower-order pairing. -/
  g : Fin N → radialTest
  /-- If `Fin N`, then `radialTest`. -/
  h : Fin N → radialTest
  /-- The multiplier of the finite sum of squared correction coefficients. -/
  M : ℝ
  /-- `M` is nonnegative. -/
  M_nonneg : 0 ≤ M
  /-- For every `i`, `(g i : R3 → St5)` is real-valued and `(h i : R3 → St5)` is real-valued and
  the topological support of `(h i : R3 → St5)` is contained in `Metric.closedBall 0 (4 * R)`. -/
  real_supp : ∀ i, IsRealField (g i : R3 → St5) ∧ IsRealField (h i : R3 → St5) ∧
    tsupport (h i : R3 → St5) ⊆ Metric.closedBall 0 (4 * R)
  /-- For every `i (W : radialTest)`, `xInner w.field η ϖ (2 * k) (h i : R3 → St5) W` equals
  `l2Inner η (g i : R3 → St5) W`. -/
  ibp : ∀ i (W : radialTest),
    xInner w.field η ϖ (2 * k) (h i : R3 → St5) W = l2Inner η (g i : R3 → St5) W
  /-- Subtracting the finite-rank correction gives a dissipative bound for the time-dependent
  macro operator in the weighted energy. -/
  dissip : ∀ R0 s : ℝ, w.R01 ≤ R0 → 1 ≤ R0 → 0 ≤ s → ∀ W ∈ radialTest,
    RCLike.re (xInner w.field η ϖ (2 * k) (LEs P χ R0 s W) W) -
        M * ∑ i, ‖xInner w.field η ϖ (2 * k) (h i : R3 → St5) W‖ ^ 2 ≤
      -FluidEquations.CompressibleEuler.Implosion.LinearStability.lamEta P η *
        xNormSq w.field η ϖ (2 * k) W
  /-- For every `W ∈ radialTest`, `RCLike.re (xInner w.field η ϖ (2 * k) (LE P W) W) - M * ∑ i,
  ‖xInner w.field η ϖ (2 * k) (h i : R3 → St5) W‖ ^ 2` is bounded above by
  `-FluidEquations.CompressibleEuler.Implosion.LinearStability.lamEta P η * xNormSq w.field η ϖ (2
  * k) W`. -/
  dissip_LE : ∀ W ∈ radialTest,
    RCLike.re (xInner w.field η ϖ (2 * k) (LE P W) W) -
        M * ∑ i, ‖xInner w.field η ϖ (2 * k) (h i : R3 → St5) W‖ ^ 2 ≤
      -FluidEquations.CompressibleEuler.Implosion.LinearStability.lamEta P η *
        xNormSq w.field η ϖ (2 * k) W
  /-- The top-order energy pairing is controlled by the energy norm and a local $L^2$ error in the
  correction ball. -/
  top : ∀ R0 s : ℝ, w.R01 ≤ R0 → 1 ≤ R0 → 0 ≤ s → ∀ W ∈ radialTest,
    RCLike.re (xInner w.field η ϖ (2 * k + 2) (LEs P χ R0 s W) W) ≤
      -FluidEquations.CompressibleEuler.Implosion.LinearStability.lamEta P η *
          xNormSq w.field η ϖ (2 * k + 2) W +
        Cb * ∫ X in Metric.closedBall 0 R, ‖W X‖ ^ 2
  /-- (4.5c), corrected (part B `coercivity_critical_varpi`), in `X^{2k+2}_{η̄}` with this `ϖ`. -/
  crit : ∃ C : ℝ, ∀ R0 s : ℝ, w.R01 ≤ R0 → 1 ≤ R0 → 0 ≤ s → ∀ W ∈ radialTest,
    RCLike.re (xInner w.field (etaBarB P) ϖ (2 * k + 2) (LEs P χ R0 s W) W) ≤
      C * ∫ X, (bracket X ^ (etaBarB P - P.r) +
        FluidEquations.CompressibleEuler.Implosion.Rs R0 P.cx s ^ (-P.r + 1) *
          bracket X ^ (etaBarB P - 1)) * ‖W X‖ ^ 2

/-- **Proposition 4.6 with its finite-rank data** (proved from part B: `coercivity_strong_LE`
and `exists_mul_integral_closedBall_norm_sq_le`, as in `compact_perturbation`). -/
theorem nonempty_compactData (P : ImplodingProfile) {χ : R3 → ℝ} (hχ : IsRadialCutoff χ)
    (w : Phi1Weight P χ) (hr : P.r ≤ 2) :
    ∃ k0 : ℕ, 6 ≤ k0 ∧ ∀ η ∈ Ico (-6) (etaBarB P),
      ∀ k : ℕ, k0 ≤ k → Nonempty (CompactData w η k) := by
  obtain ⟨k0', hk0', hco⟩ := coercivity_strong_LE P hχ w hr
  obtain ⟨k1, -, hcrit⟩ := coercivity_critical_varpi P hχ w hr
  set k0 := max k0' k1
  have hk0 : 6 ≤ k0 := hk0'.trans (le_max_left _ _)
  refine ⟨k0, hk0, fun η hη k hk => ?_⟩
  have hk' : k0' ≤ k := (le_max_left _ _).trans hk
  obtain ⟨Rη, Cη, hRη, hCη, hco2⟩ := hco η hη
  have hlam := lamEta_pos P hη.2
  have hk1 : 1 ≤ k := by omega
  obtain ⟨ϖ1, hϖ1, hco3⟩ := hco2 k hk'
  obtain ⟨ϖ2, hϖ2, hco4⟩ := hco2 (k + 1) (by omega)
  obtain ⟨ϖ0, hϖ0, hE⟩ := exists_mul_integral_closedBall_norm_sq_le P w η hk1 hRη hCη.le
    (δ := FluidEquations.CompressibleEuler.Implosion.LinearStability.lamEta P η / 4)
    (by positivity)
  set ϖ := max (max ϖ1 ϖ2) ϖ0
  have hϖ : 0 < ϖ := lt_of_lt_of_le hϖ1 ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨hLs, hLE⟩ := hco3 ϖ ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨hTop, -⟩ := hco4 ϖ ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨N, g, h, M, hM, hgh, hIBP, hEhr⟩ := hE ϖ (le_max_right _ _)
  obtain ⟨Ccr, -, hCcr⟩ := hcrit (k + 1) (by omega) ϖ hϖ
  refine ⟨⟨ϖ, hϖ, Rη, hRη, ϖ * Cη, N, g, h, M, hM, hgh, hIBP,
    fun R0 s hR01 hR0 hs W hW => ?_, fun W hW => ?_, fun R0 s hR01 hR0 hs W hW => ?_,
    ⟨Ccr, fun R0 s hR01 hR0 hs W hW => ?_⟩⟩⟩
  · have h1 := hLs R0 s hR01 hR0 hs W hW
    have h2 := hEhr ⟨W, hW⟩
    change _ ≤ _ * xNormSq w.field η ϖ (2 * k) W + _ at h2
    linarith
  · have h1 := hLE W hW
    have h2 := hEhr ⟨W, hW⟩
    change _ ≤ _ * xNormSq w.field η ϖ (2 * k) W + _ at h2
    linarith
  · have h1 := hTop R0 s hR01 hR0 hs W hW
    have hN : 0 ≤ xNormSq w.field η ϖ (2 * (k + 1)) W :=
      (xInner_self_eq (w.par η ϖ hϖ) (2 * (k + 1)) W).2
    rw [show 2 * (k + 1) = 2 * k + 2 by ring] at h1 hN
    nlinarith
  · have := hCcr R0 s hR01 hR0 hs W hW
    rwa [show 2 * (k + 1) = 2 * k + 2 by ring] at this

/-- The continuous macro fields (the domain of the `X⁰` pairings). -/
def contMacro : Submodule ℝ MacroField where
  carrier := {f | Continuous f}
  add_mem' := Continuous.add
  zero_mem' := continuous_const
  smul_mem' c _ hf := hf.const_smul c

/-- The weighted `L²` pairing `∫ ⟨X⟩^η Re⟨g, f⟩_w` (`⟨g, f⟩_{X⁰_η}` for real `g`). -/
def pair0 (η : ℝ) (g : R3 → St5) (f : MacroField) : ℝ :=
  ∫ X, bracket X ^ η * RCLike.re (wInner (g X) (macroToSt5 f X))

/-- `wInner` preserves addition in the second argument. -/
theorem wInner_add_right (v u u' : St5) : wInner v (u + u') = wInner v u + wInner v u' := by
  simp only [wInner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [PiLp.add_apply]
  ring

/-- The real part of `wInner v ((c : ℂ) • u)` equals `c * RCLike.re (wInner v u)`. -/
theorem re_wInner_smul_right (v u : St5) (c : ℝ) :
    RCLike.re (wInner v ((c : ℂ) • u)) = c * RCLike.re (wInner v u) := by
  simp only [wInner, PiLp.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (wt i : ℂ) *
      (conj (v i) * ((c : ℂ) * u i)) = (c : ℂ) * ((wt i : ℂ) *
      (conj (v i) * u i)) by ring]
  simp

/-- Assume `g` is continuous, `g` has compact support, and `f` is continuous. Then `fun X =>
bracket X ^ η * RCLike.re (wInner (g X) (macroToSt5 f X))` is integrable. -/
theorem integrable_pair0 (η : ℝ) {g : R3 → St5} (hg : Continuous g) (hgc : HasCompactSupport g)
    {f : MacroField} (hf : Continuous f) :
    Integrable fun X => bracket X ^ η * RCLike.re (wInner (g X) (macroToSt5 f X)) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (continuous_bracket_rpow η).mul
      (RCLike.continuous_re.comp (continuous_wInner
        hg (embL.continuous.comp hf)))
  · refine hgc.mono fun X hX => ?_
    intro h0
    apply hX
    simp [h0, wInner]

/-- The pairing with a continuous compactly supported `g`, as a linear form on `contMacro`. -/
def pair0L (η : ℝ) {g : R3 → St5} (hg : Continuous g) (hgc : HasCompactSupport g) :
    contMacro →ₗ[ℝ] ℝ where
  toFun f := pair0 η g f
  map_add' f f' := by
    simp only [pair0, Submodule.coe_add]
    rw [← integral_add (integrable_pair0 η hg hgc f.2) (integrable_pair0 η hg hgc f'.2)]
    congr 1
    funext X
    simp only [macroToSt5, Pi.add_apply, map_add, wInner_add_right]
    ring
  map_smul' c f := by
    simp only [pair0, SetLike.val_smul, RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1
    funext X
    simp only [macroToSt5, Pi.smul_apply, map_smul]
    rw [show c • embL (f.1 X) = (c : ℂ) • embL (f.1 X) from (Complex.coe_smul c _).symm,
      re_wInner_smul_right]
    ring

/-- The pairing extended linearly to all macro fields (off the continuous fields the values are
irrelevant: `K` is only ever applied to regular fields). -/
def pair0Ext (η : ℝ) {g : R3 → St5} (hg : Continuous g) (hgc : HasCompactSupport g) :
    MacroField →ₗ[ℝ] ℝ :=
  Classical.choose (LinearMap.exists_extend (pair0L η hg hgc))

/-- Assume `g` is continuous, `g` has compact support, and `f` is continuous. Then `pair0Ext η hg
hgc f` equals `pair0 η g f`. -/
theorem pair0Ext_apply (η : ℝ) {g : R3 → St5} (hg : Continuous g) (hgc : HasCompactSupport g)
    {f : MacroField} (hf : Continuous f) : pair0Ext η hg hgc f = pair0 η g f := by
  have := Classical.choose_spec (LinearMap.exists_extend (pair0L η hg hgc))
  exact congrArg (fun L : contMacro →ₗ[ℝ] ℝ => L ⟨f, hf⟩) this

/-- **The finite-rank operator** `K f = Σᵢ M⟨gᵢ, f⟩_{X⁰_η} hᵢ` on real macro fields. -/
def finRankK (η M : ℝ) {N : ℕ} (g h : Fin N → radialTest) : MacroField →ₗ[ℝ] MacroField :=
  ∑ i, (M • pair0Ext η (g i).2.1.continuous (g i).2.2.1).smulRight (st5ToMacro (h i))

/-- `finRankK η M g h f` expands as the sum `∑ i, (M * pair0Ext η (g i).2.1.continuous (g i).2.2.1
f) • st5ToMacro (h i)`. -/
theorem finRankK_apply (η M : ℝ) {N : ℕ} (g h : Fin N → radialTest) (f : MacroField) :
    finRankK η M g h f =
      ∑ i, (M * pair0Ext η (g i).2.1.continuous (g i).2.2.1 f) • st5ToMacro (h i) := by
  simp [finRankK]

/-- The range of `finRankK η M g h` is finite dimensional over `ℝ`. -/
theorem finRankK_finiteRank (η M : ℝ) {N : ℕ} (g h : Fin N → radialTest) :
    FiniteDimensional ℝ (LinearMap.range (finRankK η M g h)) := by
  have hle : LinearMap.range (finRankK η M g h) ≤
      Submodule.span ℝ (Set.range fun i => st5ToMacro (h i)) := by
    rintro _ ⟨f, rfl⟩
    rw [finRankK_apply]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun i => st5ToMacro (h i))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  exact Submodule.finiteDimensional_of_le hle

/-- The coefficients of `K f`. -/
def kCoef (η M : ℝ) {N : ℕ} (g : Fin N → radialTest) (f : MacroField) (i : Fin N) : ℝ :=
  M * pair0Ext η (g i).2.1.continuous (g i).2.2.1 f

/-- `K f` is the real part of a radial test field. -/
theorem finRankK_eq (η M : ℝ) {N : ℕ} (g h : Fin N → radialTest) (f : MacroField) :
    finRankK η M g h f =
      st5ToMacro (((∑ i, ((kCoef η M g f i : ℝ) : ℂ) • h i : radialTest)) : R3 → St5) := by
  funext X
  rw [finRankK_apply]
  simp only [st5ToMacro, kCoef, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, map_sum, Complex.coe_smul, map_smul]

/-- `K` takes values in regular radial fields (Prop. 4.6 (a), (c)). -/
theorem finRankK_regular (η M : ℝ) {N : ℕ} (g h : Fin N → radialTest) (η' : ℝ) (f : MacroField) :
    IsMacroRegular η' (finRankK η M g h f) ∧ IsRadialMacro (finRankK η M g h f) := by
  rw [finRankK_eq]
  exact st5ToMacro_regular (Submodule.coe_mem (∑ i, ((kCoef η M g f i : ℝ) : ℂ) • h i)) η'

/-! #### Cauchy–Schwarz for the `X⁰` pairing and Proposition 4.6 (c) -/

/-- `wNormSq (embL a)` equals `⟪a.1, a.1⟫ + a.2.1 * a.2.1 + 3 / 2 * (a.2.2 * a.2.2)`. -/
theorem wNormSq_embL (a : Vel 3 × ℝ × ℝ) :
    wNormSq (embL a) =
      ⟪a.1, a.1⟫ + a.2.1 * a.2.1 + 3 / 2 * (a.2.2 * a.2.2) := by
  have h := wInner_self (embL a)
  rw [wInner_embL] at h
  exact_mod_cast h.symm

/-- `macroPair id id f f X` is nonnegative. -/
theorem macroPair_self_nonneg (f : MacroField) (X : Vel 3) : 0 ≤ macroPair id id f f X := by
  simp only [macroPair, id]
  nlinarith [real_inner_self_nonneg (x := (f X).1), mul_self_nonneg (f X).2.1,
    mul_self_nonneg (f X).2.2]

/-- `x ≤ (tG + F/t)/2` for all `t > 0` gives `x ≤ √G √F`. -/
theorem le_sqrt_mul_of_amgm {x G F : ℝ} (hG : 0 ≤ G) (hF : 0 ≤ F)
    (h : ∀ t : ℝ, 0 < t → x ≤ (t * G + F / t) / 2) : x ≤ √G * √F := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ G = s * s := ⟨√G, Real.sqrt_nonneg _,
    (Real.mul_self_sqrt hG).symm⟩
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 ≤ u ∧ F = u * u := ⟨√F, Real.sqrt_nonneg _,
    (Real.mul_self_sqrt hF).symm⟩
  rw [Real.sqrt_mul_self hs, Real.sqrt_mul_self hu]
  by_contra hx
  push Not at hx
  have hx0 : 0 < x := lt_of_le_of_lt (mul_nonneg hs hu) hx
  rcases hs.eq_or_lt with hs0 | hs0
  · subst hs0
    have h1 := h ((u * u + 1) / x) (by positivity)
    have e : ((u * u + 1) / x * (0 * 0) + u * u / ((u * u + 1) / x)) / 2 =
        u * u * x / (2 * (u * u + 1)) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_self_nonneg u]
  rcases hu.eq_or_lt with hu0 | hu0
  · subst hu0
    have h1 := h (x / (s * s)) (by positivity)
    have e : (x / (s * s) * (s * s) + 0 * 0 / (x / (s * s))) / 2 = x / 2 := by
      field_simp; ring
    linarith
  · have h1 := h (u / s) (by positivity)
    have e : (u / s * (s * s) + u * u / (u / s)) / 2 = s * u := by field_simp; ring
    linarith

/-- **Cauchy–Schwarz** for the weighted pairing `pair0`. -/
theorem abs_pair0_le (η : ℝ) {g : R3 → St5} (hg : Continuous g) (hgc : HasCompactSupport g)
    {f : MacroField} (hf : Continuous f)
    (hfi : Integrable fun X => bracket X ^ η * macroPair id id f f X) :
    |pair0 η g f| ≤ √(∫ X, bracket X ^ η *
        wNormSq (g X)) *
      √(∫ X, bracket X ^ η * macroPair id id f f X) := by
  have hj : ∀ X : Vel 3, 0 ≤ bracket X ^ η := fun X =>
    (Real.rpow_pos_of_pos (bracket_pos X)
      _).le
  have hgi : Integrable fun X => bracket X ^ η *
      wNormSq (g X) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (continuous_bracket_rpow η).mul
        (continuous_wNormSq' hg)
    · exact hgc.mono fun X hX h0 => hX (by
        simp [h0, wNormSq])
  refine le_sqrt_mul_of_amgm (integral_nonneg fun X => mul_nonneg (hj X)
    (wNormSq_nonneg _))
    (integral_nonneg fun X => mul_nonneg (hj X) (macroPair_self_nonneg f X)) fun t ht => ?_
  have hR : Integrable fun X => (t * (bracket X ^ η *
      wNormSq (g X)) +
        t⁻¹ * (bracket X ^ η * macroPair id id f f X)) / 2 :=
    ((hgi.const_mul t).add (hfi.const_mul t⁻¹)).div_const 2
  calc |pair0 η g f| ≤ ∫ X, |bracket X ^ η * RCLike.re (wInner (g X) (macroToSt5 f X))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ X, (t * (bracket X ^ η *
          wNormSq (g X)) +
          t⁻¹ * (bracket X ^ η * macroPair id id f f X)) / 2 := by
        refine integral_mono (integrable_pair0 η hg hgc hf).abs hR fun X => ?_
        have h1 := norm_wInner_le_amgm
          (g X) (macroToSt5 f X) ht
        have h2 : |RCLike.re (wInner (g X) (macroToSt5 f X))| ≤
            ‖wInner (g X) (macroToSt5 f X)‖ := RCLike.abs_re_le_norm _
        rw [macroToSt5, wNormSq_embL] at h1
        rw [abs_mul, abs_of_nonneg (hj X)]
        have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) (hj X)
        simp only [macroPair, id] at h3 ⊢
        nlinarith [hj X]
    _ = (t * ∫ X, bracket X ^ η *
          wNormSq (g X)) / 2 +
        (∫ X, bracket X ^ η * macroPair id id f f X) / t / 2 := by
        rw [integral_div, integral_add (hgi.const_mul t) (hfi.const_mul t⁻¹), integral_const_mul,
          integral_const_mul]
        ring
    _ = _ := by ring

/-- Regular fields have finite weighted `L²` norm at every `η ≤ η̄`. -/
theorem integrable_macroPair_of_regular {η η' : ℝ} (hη : η' ≤ η) {f : MacroField}
    (hf : IsMacroRegular η f) : Integrable fun X => bracket X ^ η' * macroPair id id f f X := by
  have hj1 : ∀ X : Vel 3, 1 ≤ bracket X := fun X => by
    have h2 : bracket X ^ 2 = 1 + ‖X‖ ^ 2 := Real.sq_sqrt (by positivity)
    have h0 : 0 ≤ bracket X := Real.sqrt_nonneg _
    nlinarith [norm_nonneg X]
  have hfin := hf.2 0
  simp only [CharP.cast_eq_zero, mul_zero, add_zero, norm_iteratedFDeriv_zero] at hfin
  have hc : Continuous f := hf.1.continuous
  have hw : Continuous (fun X : Vel 3 => bracket X ^ η * ‖f X‖ ^ 2) :=
    (continuous_bracket_rpow η).mul (hc.norm.pow 2)
  have hnormal : Integrable (fun X : Vel 3 => bracket X ^ η * ‖f X‖ ^ 2) := by
    refine ⟨hw.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun X => mul_nonneg
      (Real.rpow_nonneg (bracket_pos X).le η) (sq_nonneg _))]
    exact hfin
  have hdom : Integrable (fun X : Vel 3 => 7 / 2 * (bracket X ^ η * ‖f X‖ ^ 2)) :=
    hnormal.const_mul _
  have hpair : Continuous (fun X : Vel 3 => macroPair id id f f X) :=
    ((hc.fst.inner hc.fst).add (hc.snd.fst.mul hc.snd.fst)).add
      (continuous_const.mul (hc.snd.snd.mul hc.snd.snd))
  have hm : AEStronglyMeasurable (fun X : Vel 3 => bracket X ^ η' * macroPair id id f f X) volume :=
    ((continuous_bracket_rpow η').mul hpair).aestronglyMeasurable
  refine hdom.mono' hm (Eventually.of_forall fun X => ?_)
  have hjj : bracket X ^ η' ≤ bracket X ^ η := Real.rpow_le_rpow_of_exponent_le (hj1 X) hη
  have hj0 : 0 ≤ bracket X ^ η' := (Real.rpow_pos_of_pos
    (bracket_pos X) _).le
  have hm := macroPair_self_nonneg f X
  have hU : ‖(f X).1‖ ≤ ‖f X‖ := norm_fst_le _
  have hP : |(f X).2.1| ≤ ‖f X‖ := (Real.norm_eq_abs _ ▸ norm_fst_le (f X).2).trans (norm_snd_le _)
  have hB : |(f X).2.2| ≤ ‖f X‖ := (Real.norm_eq_abs _ ▸ norm_snd_le (f X).2).trans (norm_snd_le _)
  have hmp : macroPair id id f f X ≤ 7 / 2 * ‖f X‖ ^ 2 := by
    simp only [macroPair, id, real_inner_self_eq_norm_sq]
    have h1 : (f X).2.1 * (f X).2.1 ≤ ‖f X‖ ^ 2 := by
      rw [← abs_mul_abs_self]; nlinarith [abs_nonneg (f X).2.1]
    have h2 : (f X).2.2 * (f X).2.2 ≤ ‖f X‖ ^ 2 := by
      rw [← abs_mul_abs_self]; nlinarith [abs_nonneg (f X).2.2]
    nlinarith [norm_nonneg (f X).1]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hj0 hm)]
  calc bracket X ^ η' * macroPair id id f f X ≤ bracket X ^ η * (7 / 2 * ‖f X‖ ^ 2) :=
        mul_le_mul hjj hmp hm (hj0.trans hjj)
    _ = _ := by ring

end KineticTheory.Landau.Implosion

end
