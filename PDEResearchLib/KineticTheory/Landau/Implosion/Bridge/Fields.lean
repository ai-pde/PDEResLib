import PDEResearchLib.KineticTheory.Implosion.Bootstrap
import PDEResearchLib.KineticTheory.Landau.Implosion.Bridge.MomentIdentity.MacroBase
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Main
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Jets

/-!
# The bridge, part 1: the weight `φ₁` and the translation of fields and norms

BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981. (Moved from `Bridge.lean`.)

1. **The weight** (Lemma 4.1, (4.4a), (4.4b)): `Phi1Weight.log_deriv_bound`,
   `Phi1Weight.toSpatialWeight`.
2. **Translation of fields** (part C's real `MacroField = (U, P, B)` ↔ part B's `ℂ⁵`-valued fields:
   `macroToSt5`, `st5ToMacro`), the operator `eulerOp` (`macroToSt5_eulerOp`: it is part B's
   `opE`) and **the norms** (`XnInner_eq_re_xInner`, `XnInner_zero_eq`, `XnNorm_st5ToMacro`).
3. Real parts of radial test fields are regular radial macro fields (`st5ToMacro_regular`).
-/

open PDEResLib (bracket continuous_bracket_rpow hasFDerivAt_bracket)
open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff ComplexConjugate Laplacian

noncomputable section

/-! ### 1. The weight `φ₁` -/

namespace FluidEquations.CompressibleEuler.Implosion.LinearStability.Phi1Weight

variable {P : ImplodingProfile} {χ : R3 → ℝ} (w : Phi1Weight P χ)

/-- In the far field `|X| > R₂ + 1`, `φ₁ = (1/2)^{c₂}(1 + c₃⟨X⟩)` near `X`. -/
theorem field_eventuallyEq_far {X : R3} (hX : w.R2 + 1 < ‖X‖) :
    w.field =ᶠ[𝓝 X] fun Y => (1 / 2 : ℝ) ^ w.c2 * (1 + w.c3 * bracket Y) := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hX] with Y hY
  simp only [field, phi1Rad, bracket]
  rw [w.φb_eq_half ‖Y‖ (by rw [abs_of_nonneg (norm_nonneg Y)]; exact hY.le)]

/-- **(4.4b)** for the constructed weight: `|X·∇φ₁ − φ₁| ≤ C` (in the far field
`X·∇φ₁ − φ₁ = −(1/2)^{c₂}(1 + c₃/⟨X⟩)`; near the origin by compactness). -/
theorem log_deriv_bound : ∃ C : ℝ, ∀ X : R3, |fderiv ℝ w.field X X - w.field X| ≤ C := by
  set A : ℝ := (1 / 2 : ℝ) ^ w.c2
  have hA : 0 < A := by positivity
  have hc3 := w.c3_pos
  have hcont : Continuous fun X : R3 => fderiv ℝ w.field X X - w.field X :=
    ((w.contDiff_field'.continuous_fderiv (by simp)).clm_apply continuous_id).sub
      w.contDiff_field'.continuous
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : R3) (w.R2 + 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M (A + A * w.c3), fun X => ?_⟩
  by_cases hX : w.R2 + 1 < ‖X‖
  · refine le_trans ?_ (le_max_right _ _)
    have hev := w.field_eventuallyEq_far hX
    have hd : HasFDerivAt (fun Y => A * (1 + w.c3 * bracket Y))
        (A • (w.c3 • ((1 / (2 * bracket X)) • (2 • (innerSL ℝ X))))) X :=
      (((hasFDerivAt_bracket X).const_mul w.c3).const_add 1).const_mul A
    rw [hev.fderiv_eq, hd.fderiv, hev.eq_of_nhds]
    have hj : 0 < bracket X := Real.sqrt_pos.2 (by positivity)
    have hj2 : bracket X ^ 2 = 1 + ‖X‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hj1 : 1 ≤ bracket X := by nlinarith [norm_nonneg X]
    have hv : (A • (w.c3 • ((1 / (2 * bracket X)) • (2 • (innerSL ℝ X))))) X =
        A * (w.c3 * (1 / (2 * bracket X) * (2 * ‖X‖ ^ 2))) := by simp
    rw [hv]
    change |A * (w.c3 * (1 / (2 * bracket X) * (2 * ‖X‖ ^ 2))) - A * (1 + w.c3 * bracket X)| ≤ _
    have e : A * (w.c3 * (1 / (2 * bracket X) * (2 * ‖X‖ ^ 2))) - A * (1 + w.c3 * bracket X) =
        -(A + A * w.c3 / bracket X) := by
      field_simp
      nlinarith [hj2]
    rw [e, abs_neg, abs_of_pos (by positivity)]
    have : A * w.c3 / bracket X ≤ A * w.c3 := div_le_self (by positivity) hj1
    linarith
  · push Not at hX
    refine le_trans ?_ (le_max_left _ _)
    have := hM X (by simpa using hX)
    rwa [Real.norm_eq_abs] at this

/-- **(4.4a)** in the form of `SpatialWeight.deriv_le`: `|∇ᵏφ₁| ≲ φ₁^{1−k}`. -/
theorem iteratedFDeriv_le_rpow (k : ℕ) :
    ∃ C : ℝ, ∀ X, ‖iteratedFDeriv ℝ k w.field X‖ ≤ C * w.field X ^ (1 - (k : ℝ)) := by
  obtain ⟨K, hK⟩ := w.iteratedFDeriv_le k
  refine ⟨K, fun X => ?_⟩
  have hφ := w.field_pos X
  rw [Real.rpow_sub hφ, Real.rpow_one, Real.rpow_natCast, mul_div_assoc', le_div_iff₀
    (by positivity)]
  linarith [hK X]

/-- **The weight `φ₁` of Lemma 4.1 as a `SpatialWeight`** of the kinetic framework. -/
def toSpatialWeight : KineticTheory.Implosion.SpatialWeight where
  φ := w.field
  contDiff := w.contDiff_field'
  radial X Y h := by simp only [field, h]
  comparable := w.comparable
  deriv_le := w.iteratedFDeriv_le_rpow
  log_deriv := w.log_deriv_bound

/-- `w.toSpatialWeight.φ` equals `w.field`. -/
@[simp] theorem toSpatialWeight_φ : w.toSpatialWeight.φ = w.field := rfl

end FluidEquations.CompressibleEuler.Implosion.LinearStability.Phi1Weight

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
  contDiff_LEs_sub_LE LEs_sub_LE_le hasCompactSupport_lapIter lap_eq_laplacian)
open FluidEquations.CompressibleEuler.Implosion.LinearStability renaming etaBar → etaBarB

/-! ### 2. Translation of fields and operators -/

/-- The background of part B (`Linearized.lean`) of a kinetic background: the modified profile
`(Ū, C̄_s)` (2.14) with `R₀ = B'.R0`. -/
def _root_.KineticTheory.Implosion.Background.euler (B' : KineticTheory.Implosion.Background) :
    FluidEquations.CompressibleEuler.Implosion.Background :=
  B'.P.modBg B'.χ B'.R0

/-- The cutoff of a kinetic background is a radial cutoff in the sense of part B. -/
theorem _root_.KineticTheory.Implosion.Background.isRadialCutoff
    (B' : KineticTheory.Implosion.Background) :
    IsRadialCutoff B'.χ :=
  ⟨B'.contDiff_χ, B'.χ_radial, B'.χ_nonneg, B'.χ_le_one, B'.χ_eq_one, B'.χ_eq_zero⟩

/-- Part C's `C̄_s` is part B's `modSound` (the same formula (2.14a); `R_s = R₀e^{s/r}`). -/
theorem _root_.KineticTheory.Implosion.Background.Cs_eq_modSound
    (B' : KineticTheory.Implosion.Background) (s : ℝ) :
    B'.Cs s = FluidEquations.CompressibleEuler.Implosion.modSound B'.P B'.χ B'.R0 s := by
  funext X
  simp only [Background.Cs, Background.Rs, FluidEquations.CompressibleEuler.Implosion.modSound,
    FluidEquations.CompressibleEuler.Implosion.Rs,
    FluidEquations.CompressibleEuler.Implosion.cutoffR,
    FluidEquations.CompressibleEuler.Implosion.ImplodingProfile.cx]
  rw [show s / B'.P.r = 1 / B'.P.r * s by ring]

/-- A real macro field `(U, P, B)` as a `ℂ⁵`-valued field `(U₁, U₂, U₃, P, B)` (part B). -/
def macroToSt5 (W : MacroField) : R3 → St5 := fun X => embL (W X)

/-- The real parts `ℂ⁵ → ℝ³ × ℝ × ℝ`. -/
def reSt5 : St5 →L[ℝ] Vel 3 × ℝ × ℝ :=
  (partUL Complex.reCLM).prod ((compL Complex.reCLM 3).prod (compL Complex.reCLM 4))

/-- A `ℂ⁵`-valued field as a real macro field (real parts). -/
def st5ToMacro (W : R3 → St5) : MacroField := fun X => reSt5 (W X)

/-- `reSt5 (embL t)` equals `t`. -/
theorem reSt5_embL (t : Vel 3 × ℝ × ℝ) : reSt5 (embL t) = t := by
  obtain ⟨U, p, b⟩ := t
  simp only [reSt5, ContinuousLinearMap.prod_apply, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · ext i
    simp [partUL,
      embL_u]
  · simp [compL,
      embL_3]
  · simp [compL,
      embL_4]

/-- `st5ToMacro (macroToSt5 W)` equals `W`. -/
@[simp] theorem st5ToMacro_macroToSt5 (W : MacroField) : st5ToMacro (macroToSt5 W) = W :=
  funext fun X => reSt5_embL (W X)

/-- `macroToSt5` is part B's `embed` of the components. -/
theorem macroToSt5_eq_embed (W : MacroField) :
    macroToSt5 W = embed (fun X => (W X).1) (fun X => (W X).2.1) (fun X => (W X).2.2) :=
  rfl

/-- **The linearized Euler operator on real macro fields**: part B's `(L_{U,s}, L_{P,s},
L_{B,s})` (3.9c) for the background `bg`. -/
def eulerOp (bg : FluidEquations.CompressibleEuler.Implosion.Background) (s : ℝ)
    (W : MacroField) : MacroField := fun X =>
  (bg.LU (fun _ Y => (W Y).1) (fun _ Y => (W Y).2.1) (fun _ Y => (W Y).2.2) s X,
    bg.LP (fun _ Y => (W Y).1) (fun _ Y => (W Y).2.1) s X,
    bg.LB (fun _ Y => (W Y).1) (fun _ Y => (W Y).2.1) (fun _ Y => (W Y).2.2) s X)

/-- **Identification of the operators**: on differentiable real fields, `eulerOp` is part B's
complex operator `opE` (so `eulerOp B'.euler s` is part B's `L_{E,s}` = `LEs P χ R₀ s` and
`eulerOp (limBg P) 0` is `L_E`). -/
theorem macroToSt5_eulerOp (bg : FluidEquations.CompressibleEuler.Implosion.Background) (s : ℝ)
    {W : MacroField} (hW : Differentiable ℝ W) :
    macroToSt5 (eulerOp bg s W) = opE bg s (macroToSt5 W) := by
  funext X
  have h := opE_embed bg s (fun _ Y => (W Y).1) (fun _ Y => (W Y).2.1)
    (fun _ Y => (W Y).2.2) hW.fst hW.snd.fst hW.snd.snd X
  rw [macroToSt5_eq_embed]
  exact h.symm


/-! #### Identification of the `X`-norms on test fields -/

/-- The pointwise form of part B on embedded real states is part C's `macroPair`. -/
theorem wInner_embL (a b : Vel 3 × ℝ × ℝ) :
    wInner (embL a) (embL b) =
      ((⟪a.1, b.1⟫ + a.2.1 * b.2.1 + 3 / 2 * (a.2.2 * b.2.2) : ℝ) : ℂ) := by
  simp only [wInner, Fin.sum_univ_five, wt,
    embL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    inner_eq_sum, Fin.sum_univ_three]
  norm_num
  push_cast
  rw [Complex.conj_ofReal]
  ring

/-- Part B's iterated Laplacian is part C's on smooth fields. -/
theorem lsLapIter_eq {W : R3 → St5} (hW : ContDiff ℝ ∞ W) (k : ℕ) :
    FluidEquations.CompressibleEuler.Implosion.LinearStability.lapIter k W =
      KineticTheory.Implosion.lapIter k W := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [FluidEquations.CompressibleEuler.Implosion.LinearStability.lapIter,
      Function.iterate_succ_apply', Background.LapAux.lapIter_succ, ← ih]
    exact lap_eq_laplacian
      (FluidEquations.CompressibleEuler.Implosion.LinearStability.contDiff_lapIter k hW)

/-- If `W` is smooth, then `FluidEquations.CompressibleEuler.Implosion.LinearStability.lapIter k
(macroToSt5 W)` equals `macroToSt5 (KineticTheory.Implosion.lapIter k W)`. -/
theorem lsLapIter_macroToSt5 {W : MacroField} (hW : ContDiff ℝ ∞ W) (k : ℕ) :
    FluidEquations.CompressibleEuler.Implosion.LinearStability.lapIter k (macroToSt5 W) =
      macroToSt5 (KineticTheory.Implosion.lapIter k W) := by
  rw [lsLapIter_eq (W := macroToSt5 W) (embL.contDiff.comp hW)]
  exact Background.FMAux.lapIter_clm embL hW k

/-- If `g` is differentiable at `Y`, then `fderiv ℝ (fun Z => L (g Z)) Y v` equals `L (fderiv ℝ g
Y v)`. -/
theorem fderiv_clm_apply' {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : (Vel 3 × ℝ × ℝ) →L[ℝ] G) {g : Vel 3 → Vel 3 × ℝ × ℝ} {Y : Vel 3}
    (hg : DifferentiableAt ℝ g Y) (v : Vel 3) :
    fderiv ℝ (fun Z => L (g Z)) Y v = L (fderiv ℝ g Y v) := by
  rw [show (fun Z => L (g Z)) = L ∘ g from rfl, fderiv_comp Y L.differentiableAt hg,
    ContinuousLinearMap.fderiv]
  rfl

/-- `Δᵏ` acts componentwise on macro fields. -/
theorem lapIter_components {W : MacroField} (hW : ContDiff ℝ ∞ W) (k : ℕ) :
    KineticTheory.Implosion.lapIter k (fun Y => (W Y).1) =
        (fun Y => (KineticTheory.Implosion.lapIter k W Y).1) ∧
      KineticTheory.Implosion.lapIter k (fun Y => (W Y).2.1) =
        (fun Y => (KineticTheory.Implosion.lapIter k W Y).2.1) ∧
      KineticTheory.Implosion.lapIter k (fun Y => (W Y).2.2) =
        (fun Y => (KineticTheory.Implosion.lapIter k W Y).2.2) :=
  ⟨Background.FMAux.lapIter_clm (ContinuousLinearMap.fst ℝ (Vel 3) (ℝ × ℝ)) hW k,
    Background.FMAux.lapIter_clm ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ))) hW k,
    Background.FMAux.lapIter_clm ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ))) hW k⟩

/-- The pointwise top-order density of (4.6): part C's `topPair` is part B's density. -/
theorem topPair_eq {A B : MacroField} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (n : ℕ)
    (X : Vel 3) :
    ((topPair n A B X : ℝ) : ℂ) =
      if Even n then wInner
          (FluidEquations.CompressibleEuler.Implosion.LinearStability.lapIter (n / 2)
            (macroToSt5 A) X)
          (FluidEquations.CompressibleEuler.Implosion.LinearStability.lapIter (n / 2)
            (macroToSt5 B) X)
      else ∑ i : Fin 3, wInner
        (HyperbolicEquations.pd i
          (FluidEquations.CompressibleEuler.Implosion.LinearStability.lapIter (n / 2)
            (macroToSt5 A)) X)
        (HyperbolicEquations.pd i
          (FluidEquations.CompressibleEuler.Implosion.LinearStability.lapIter (n / 2)
            (macroToSt5 B)) X) := by
  rw [lsLapIter_macroToSt5 hA, lsLapIter_macroToSt5 hB]
  obtain ⟨a1, a2, a3⟩ := lapIter_components hA (n / 2)
  obtain ⟨b1, b2, b3⟩ := lapIter_components hB (n / 2)
  have hLA := Background.LapAux.contDiff_lapIter hA (n / 2)
  have hLB := Background.LapAux.contDiff_lapIter hB (n / 2)
  unfold topPair
  split_ifs with hn
  · simp only [macroPair, a1, a2, a3, b1, b2, b3, macroToSt5, wInner_embL]
  · have hdU : ∀ (W : MacroField), ContDiff ℝ ∞ W → ∀ (i : Fin 3),
        fderiv ℝ (fun Y => (W Y).1) X (EuclideanSpace.single i 1) =
          (fderiv ℝ W X (EuclideanSpace.single i 1)).1 := fun W hW i =>
      fderiv_clm_apply' (ContinuousLinearMap.fst ℝ (Vel 3) (ℝ × ℝ))
        (hW.differentiable (by simp) X) _
    have hdP : ∀ (W : MacroField), ContDiff ℝ ∞ W → ∀ (i : Fin 3),
        fderiv ℝ (fun Y => (W Y).2.1) X (EuclideanSpace.single i 1) =
          (fderiv ℝ W X (EuclideanSpace.single i 1)).2.1 := fun W hW i =>
      fderiv_clm_apply' ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ))) (hW.differentiable (by simp) X) _
    have hdB : ∀ (W : MacroField), ContDiff ℝ ∞ W → ∀ (i : Fin 3),
        fderiv ℝ (fun Y => (W Y).2.2) X (EuclideanSpace.single i 1) =
          (fderiv ℝ W X (EuclideanSpace.single i 1)).2.2 := fun W hW i =>
      fderiv_clm_apply' ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ))) (hW.differentiable (by simp) X) _
    have hpd : ∀ (W : MacroField), ContDiff ℝ ∞ W → ∀ (i : Fin 3),
        HyperbolicEquations.pd i (macroToSt5 W) X =
          embL (fderiv ℝ W X (EuclideanSpace.single i 1)) := fun W hW i =>
      fderiv_clm_apply' embL (hW.differentiable (by simp) X) _
    simp only [macroPair, a1, a2, a3, b1, b2, b3, hpd _ hLA, hpd _ hLB, wInner_embL,
      hdU _ hLA, hdU _ hLB, hdP _ hLA, hdP _ hLB, hdB _ hLA, hdB _ hLB]
    push_cast
    rfl

/-- `topInner` of embedded smooth fields is the real integral of `topPair`. -/
theorem topInner_macroToSt5 (φ : R3 → ℝ) (η : ℝ) {A B : MacroField} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (n : ℕ) :
    topInner φ η n (macroToSt5 A) (macroToSt5 B) =
      ((∫ X, φ X ^ (2 * n) * bracket X ^ η * topPair n A B X : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  unfold topInner
  split_ifs with h
  · congr 1; funext X
    rw [Complex.ofReal_mul (φ X ^ (2 * n) * bracket X ^ η), topPair_eq hA hB n X, if_pos h]
  · congr 1; funext X
    rw [Complex.ofReal_mul (φ X ^ (2 * n) * bracket X ^ η), topPair_eq hA hB n X, if_neg h]

/-- `l2Inner` of embedded fields is the real integral of `macroPair`. -/
theorem l2Inner_macroToSt5 (η : ℝ) (A B : MacroField) :
    l2Inner η (macroToSt5 A) (macroToSt5 B) =
      ((∫ X, bracket X ^ η * macroPair id id A B X : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  unfold l2Inner
  congr 1; funext X
  rw [Complex.ofReal_mul, macroToSt5, macroToSt5, wInner_embL]
  rfl

/-- Assume `φ` is continuous, `A` is smooth, `B` is smooth, and `B` has compact support. Then `fun
X => φ X ^ (2 * n) * bracket X ^ η * topPair n A B X` is integrable. -/
theorem integrable_topPair {φ : R3 → ℝ} (hφ : Continuous φ) (η : ℝ) {A B : MacroField}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) (n : ℕ) :
    Integrable fun X => φ X ^ (2 * n) * bracket X ^ η * topPair n A B X := by
  have hc : Continuous fun X => φ X ^ (2 * n) * bracket X ^ η :=
    (hφ.pow _).mul (continuous_bracket_rpow η)
  have hA' : ContDiff ℝ ∞ (macroToSt5 A) := embL.contDiff.comp hA
  have hB' : ContDiff ℝ ∞ (macroToSt5 B) := embL.contDiff.comp hB
  have hBc' : HasCompactSupport (macroToSt5 B) := hBc.comp_left (map_zero embL)
  have hLA :=
    FluidEquations.CompressibleEuler.Implosion.LinearStability.contDiff_lapIter (n / 2) hA'
  have hLB :=
    FluidEquations.CompressibleEuler.Implosion.LinearStability.contDiff_lapIter (n / 2) hB'
  have hLBc := hasCompactSupport_lapIter
    (n / 2) hBc'
  have hC : Integrable fun X =>
      ((φ X ^ (2 * n) * bracket X ^ η : ℝ) : ℂ) * ((topPair n A B X : ℝ) : ℂ) := by
    simp_rw [topPair_eq hA hB n]
    split_ifs
    · exact integrable_wInner hc
        hLA.continuous hLB.continuous hLBc
    · simp_rw [Finset.mul_sum]
      exact integrable_finsetSum _ fun i _ =>
        integrable_wInner hc
          (contDiff_pd hLA i).continuous
          (contDiff_pd hLB i).continuous
          (hasCompactSupport_pd hLBc i)
  simpa [← Complex.ofReal_mul] using hC.re

/-- Assume `A` is continuous, `B` is continuous, and `B` has compact support. Then `fun X =>
bracket X ^ η * macroPair id id A B X` is integrable. -/
theorem integrable_macroPair (η : ℝ) {A B : MacroField} (hA : Continuous A) (hB : Continuous B)
    (hBc : HasCompactSupport B) :
    Integrable fun X => bracket X ^ η * macroPair id id A B X := by
  have hC := integrable_wInner
    (continuous_bracket_rpow η)
    (embL.continuous.comp hA) (embL.continuous.comp hB) (hBc.comp_left (map_zero embL))
  have e : ∀ X : Vel 3, ((bracket X ^ η : ℝ) : ℂ) * wInner (embL (A X)) (embL (B X)) =
      ((bracket X ^ η * macroPair id id A B X : ℝ) : ℂ) := fun X => by
    rw [wInner_embL, ← Complex.ofReal_mul]; rfl
  simp_rw [Function.comp_apply, e] at hC
  simpa using hC.re

/-- **Identification of the `X`-inner products** (4.6) on smooth fields, `B` compactly supported:
part C's `XnInner` (order `n ≥ 1`) is the real part of part B's `xInner` of the embedded
fields. (For `n = 0`, part C's formula is `(1 + ϖ)` times part B's: `XnInner_zero_eq`.) -/
theorem XnInner_eq_re_xInner (Wt : SpatialWeight) {n : ℕ} (hn : 1 ≤ n) (η ϖ : ℝ)
    {A B : MacroField} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hBc : HasCompactSupport B) :
    XnInner Wt n η ϖ A B = RCLike.re (xInner Wt.φ η ϖ n (macroToSt5 A) (macroToSt5 B)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [xInner, topInner_macroToSt5 _ η hA hB, l2Inner_macroToSt5, map_add,
    RCLike.re_to_complex, Complex.ofReal_re, ← Complex.ofReal_mul]
  unfold XnInner
  rw [← integral_const_mul, ← integral_add
    (integrable_topPair Wt.contDiff.continuous η hA hB hBc _)
    ((integrable_macroPair η hA.continuous hB.continuous hBc).const_mul ϖ)]
  congr 1; funext X; ring

/-- `XnInner Wt 0 η ϖ A B` equals `(1 + ϖ) * RCLike.re (l2Inner η (macroToSt5 A) (macroToSt5 B))`.
-/
theorem XnInner_zero_eq (Wt : SpatialWeight) (η ϖ : ℝ) (A B : MacroField) :
    XnInner Wt 0 η ϖ A B = (1 + ϖ) * RCLike.re (l2Inner η (macroToSt5 A) (macroToSt5 B)) := by
  rw [l2Inner_macroToSt5, RCLike.re_to_complex, Complex.ofReal_re, ← integral_const_mul]
  unfold XnInner
  congr 1; funext X
  simp only [topPair, pow_zero, one_mul, mul_zero]
  simp [KineticTheory.Implosion.lapIter, macroPair]
  ring

/-- Real fields are fixed by `macroToSt5 ∘ st5ToMacro`. -/
theorem macroToSt5_st5ToMacro {W : R3 → St5} (hW : IsRealField W) :
    macroToSt5 (st5ToMacro W) = W := by
  funext X
  ext c
  fin_cases c <;>
    simp [macroToSt5, st5ToMacro, reSt5, embL, partUL, compL, uIdx, Complex.ext_iff, hW X _]

/-- **Norm identification on real radial test fields**: `‖Re W‖_{Xⁿ_η}` (part C) is the norm of
`W` in part B's Hilbert space `X^n_{ℂ,η}` (`n ≥ 1`). Real radial test fields are dense in part
B's real space `XReal`, so the two norms agree on the closure. -/
theorem XnNorm_st5ToMacro {P : ImplodingProfile} {χ : R3 → ℝ} (w : Phi1Weight P χ) {n : ℕ}
    (hn : 1 ≤ n) (η : ℝ) {ϖ : ℝ} (hϖ : 0 < ϖ) (W : radialTest) (hW : IsRealField (W : R3 → St5)) :
    XnNorm w.toSpatialWeight n η ϖ (st5ToMacro W) =
      ‖(ofRad W :
        XC (w.par η ϖ hϖ) n)‖ := by
  have hs : ContDiff ℝ ∞ (st5ToMacro W) := reSt5.contDiff.comp W.2.1
  rw [XnNorm, XnInner_eq_re_xInner _ hn η ϖ hs hs (W.2.2.1.comp_left (map_zero reSt5)),
    macroToSt5_st5ToMacro hW]
  have h := FluidEquations.CompressibleEuler.Implosion.LinearStability.norm_ofRad_sq
    (p := w.par η ϖ hϖ) (n := n) W
  change √(xNormSq w.field η ϖ n W) = _
  change _ = xNormSq w.field η ϖ n W at h
  rw [← h]
  exact Real.sqrt_sq (norm_nonneg _)

/-- `(st5ToMacro W X).1` equals `WithLp.toLp 2 fun i => (W X (uIdx i)).re`. -/
theorem st5ToMacro_fst (W : R3 → St5) (X : R3) :
    (st5ToMacro W X).1 = WithLp.toLp 2 fun i => (W X (uIdx i)).re := rfl

/-- `(st5ToMacro W X).2.1` equals `(W X 3).re`. -/
theorem st5ToMacro_snd_fst (W : R3 → St5) (X : R3) : (st5ToMacro W X).2.1 = (W X 3).re := rfl

/-- `(st5ToMacro W X).2.2` equals `(W X 4).re`. -/
theorem st5ToMacro_snd_snd (W : R3 → St5) (X : R3) : (st5ToMacro W X).2.2 = (W X 4).re := rfl

/-- The real part of a radial `ℂ⁵` field is a radial macro field. -/
theorem isRadialMacro_st5ToMacro {W : R3 → St5} (hW : IsRadialField W) :
    IsRadialMacro (st5ToMacro W) := by
  obtain ⟨u, p, b, h⟩ := hW
  have h1 : ∀ X, (st5ToMacro W X).1 = ((u ‖X‖).re / ‖X‖) • X := by
    intro X
    ext i
    simp only [st5ToMacro_fst, WithLp.ofLp_toLp, (h X).1 i, Complex.re_mul_ofReal,
      PiLp.smul_apply, smul_eq_mul]
    ring
  intro R X
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [h1, h1, LinearIsometryEquiv.norm_map, map_smul]
  · simp only [st5ToMacro_snd_fst, (h _).2.1, LinearIsometryEquiv.norm_map]
  · simp only [st5ToMacro_snd_snd, (h _).2.2, LinearIsometryEquiv.norm_map]

/-- Real parts of radial test fields are regular radial macro fields. -/
theorem st5ToMacro_regular {W : R3 → St5} (hW : W ∈ radialTest) (η : ℝ) :
    IsMacroRegular η (st5ToMacro W) ∧ IsRadialMacro (st5ToMacro W) :=
  ⟨isMacroRegular_of_compact (reSt5.contDiff.comp hW.1)
    (hW.2.1.comp_left (map_zero reSt5)) η, isRadialMacro_st5ToMacro hW.2.2⟩

end KineticTheory.Landau.Implosion
