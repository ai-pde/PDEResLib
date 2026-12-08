import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Adjoint.SchwartzPhaseLift
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Identification.WeakDeriv

/-!
# Integration by parts in the weighted phase energy pairing

For the weighted phase Sobolev space `H` with components `W^{p(α,β)} ∂^α_β u`, the energy inner
product of `u` with the lift of a Schwartz test `φ` is
`∑_{(α,β)} (W^p ∂^α_β u, W^p ∂^α_β φ)_{L²} = ∫ u · A* φ`, where
`A* φ = ∑ (−1)^{|α|+|β|} ∂^α_β (W^{2p} ∂^α_β φ)` is the transpose of the energy operator. This is
how the paper's test function `(−1)^{|α|+|β|} ∂^α_β W^{2ℓ−2|β|} ∂^α_β g` (p. 985) enters. The proof
integrates the weak derivatives of `u` by parts against the Schwartz test.

## Main results

* `phaseEnergyTestAdjoint`: the transpose `A*` on Schwartz tests.
* `inner_schwartzPhaseEnergy_eq_integral`: the energy pairing is the physical pairing against
  `A* φ`.
* `inner_phaseComponent_eq_integral`: the same for one energy coordinate.
-/

open Filter LineDeriv MeasureTheory PDEResLib
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "X" => PhaseSpace 3 3
local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "S" => 𝓢(X, ℝ)
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)

/-- Derivative words compose: differentiating along `l ++ k` is differentiating along `k`, then
along `l`. -/
private theorem directional_schwartzPhaseDerivativeWord_append
    (l k : List (Fin 3 ⊕ Fin 3)) (φ : S) :
    schwartzPhaseDerivativeWord (l ++ k) φ =
      schwartzPhaseDerivativeWord l (schwartzPhaseDerivativeWord k φ) := by
  simp [schwartzPhaseDerivativeWord, List.foldr_append]
  induction l with
  | nil => rfl
  | cons j l ih =>
    simpa only [List.foldr_cons, ContinuousLinearMap.comp_apply] using congrArg
      (lineDerivOpCLM ℝ S (phaseDirection j)) ih

/-- Integration by parts for a family of weak phase derivatives:
`∫ ∂^w F · φ = (−1)^{|w|} ∫ F · ∂^{w^R} φ` for a Schwartz test `φ`, by induction on the derivative
word. -/
private theorem integral_weakPhaseWord_mul {I : PhaseDerivativeSet 3 3}
    {F : A → X → ℝ} (hF : HasPhaseWeakDerivatives I F)
    (h₂ : ∀ a ∈ I.indices, MemLp (F a) 2 volume)
    (l : List (Fin 3 ⊕ Fin 3)) (hl : phaseWordIndex l ∈ I.indices) (φ : S) :
    (∫ z, F (phaseWordIndex l) z * φ z) =
      (-1 : ℝ) ^ l.length * ∫ z, F 0 z * schwartzPhaseDerivativeWord l.reverse φ z := by
  induction l generalizing φ with
  | nil => simp [phaseWordIndex, schwartzPhaseDerivativeWord]
  | cons j l ih =>
    let a := phaseWordIndex l
    let b := Pi.single j 1 + a
    have he : phaseWordIndex (j :: l) = b := rfl
    have hb : a + Pi.single j 1 ∈ I.indices := by simpa only [he, b, add_comm] using hl
    have ha : a ∈ I.indices :=
      I.downward_closed
        (le_add_of_nonneg_right (show 0 ≤ Pi.single j 1 from fun i => Nat.zero_le _)) hb
    have h := (hF a j hb).integral_lineDerivOp_smul_eq_neg (h₂ a ha) (h₂ _ hb) φ
    simp only [smul_eq_mul, mul_comm (φ _), mul_comm ((∂_{phaseDirection j} φ : S) _)] at h
    have he' : phaseWordIndex (j :: l) = a + Pi.single j 1 := by
      change Pi.single j 1 + a = a + Pi.single j 1
      exact add_comm _ _
    rw [he', ← neg_eq_iff_eq_neg.mpr h, ih ha]
    rw [List.reverse_cons, directional_schwartzPhaseDerivativeWord_append]
    change -((-1 : ℝ) ^ l.length * ∫ z, F 0 z *
      schwartzPhaseDerivativeWord l.reverse (∂_{phaseDirection j} φ) z) =
        (-1 : ℝ) ^ (j :: l).length * ∫ z, F 0 z *
          schwartzPhaseDerivativeWord l.reverse (∂_{phaseDirection j} φ) z
    rw [List.length_cons, pow_succ]
    ring

/-- The transpose of the differential operator defining the weighted
phase energy, applied to a Schwartz test. -/
def phaseEnergyTestAdjoint (I : PhaseDerivativeSet 3 3) (p : A → ℝ) (φ : S) : S :=
  ∑ a : Ix I, (-1 : ℝ) ^ (∑ j, a.val j) •
    schwartzPhaseDerivativeWord ((exists_phaseWordIndex_eq a.val).choose.reverse)
      (bracketPhaseSchwartz (p a.val) (bracketPhaseSchwartz (p a.val)
        (schwartzPhaseDerivative a.val φ)))

/-- With nonnegative weight exponents, every unweighted derivative component of an energy element is
square integrable, because `⟨v⟩^{−p} ≤ 1`. -/
private theorem memLp_derivative_of_nonneg_weight {I : PhaseDerivativeSet 3 3} {p : A → ℝ}
    (hp : ∀ a ∈ I.indices, 0 ≤ p a) (u : PhaseSobolevSpace I (w ∘ p))
    (a : Ix I) : MemLp (phaseComponentRepresentative (w ∘ p) u.components a.val) 2 volume := by
  let f := phaseComponentRepresentative (w ∘ p) u.components a.val
  have h₂ : MemLp (fun z => bracket z.2 ^ p a.val * f z) 2 volume := by
    have he : (fun z => bracket z.2 ^ p a.val * f z) = ⇑(u.components a) :=
      funext (phaseWeight_mul_componentRepresentative (w ∘ p) u.components a)
    rw [he]
    exact Lp.memLp _
  have hm : AEStronglyMeasurable f volume := by
    unfold f
    rw [phaseComponentRepresentative_apply]
    exact ((continuous_inv_phaseWeight (w (p a.val))).measurable.mul
      (Lp.stronglyMeasurable _).measurable).aestronglyMeasurable
  refine h₂.of_le_mul (c := 1) hm ?_
  apply ae_of_all
  intro z
  change ‖f z‖ ≤ 1 * ‖bracket z.2 ^ p a.val * f z‖
  rw [one_mul, norm_mul, Real.norm_of_nonneg (bracket_rpow_pos _ _).le]
  exact le_mul_of_one_le_left (norm_nonneg _) (by
    simpa only [Real.rpow_zero] using bracket_rpow_mono (ξ := z.2) (hp a.val a.property))

/-- One coordinate of the energy inner product with the lifted test is the integral of the
unweighted component against `W^{2p} ∂^α_β φ`. -/
private theorem spatialEnergyCoordinate_integral {I : PhaseDerivativeSet 3 3} {p : A → ℝ}
    (u : PhaseSobolevSpace I (w ∘ p)) (φ : S) (a : Ix I) :
    ⟪u.components a, (schwartzPhaseEnergy I p φ).components a⟫ =
      ∫ z, phaseComponentRepresentative (w ∘ p) u.components a.val z *
        bracketPhaseSchwartz (p a.val) (bracketPhaseSchwartz (p a.val)
          (schwartzPhaseDerivative a.val φ)) z := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [schwartzPhaseEnergy_component I p φ a] with z hz
  have he := phaseWeight_mul_componentRepresentative (w ∘ p) u.components a z
  have hφ := congrFun (schwartzPhaseDerivative_apply a.val φ) z
  have hw (f : S) := congrFun (bracketPhaseSchwartz_apply (p a.val) f) z
  change ⟪u.components a z, (schwartzPhaseEnergy I p φ).components a z⟫ = _
  rw [Real.inner_apply, hz, ← he]
  simp only [hw, hφ, phaseBracketMul, Function.comp_apply,
    ContinuousWeight.bracketRpow_apply_eq_bracket]
  ring

/-- The weighted energy test is the physical pairing against its
differential adjoint. This holds for weak derivatives of the solution
and Schwartz regularity of the test. -/
theorem inner_schwartzPhaseEnergy_eq_integral {I : PhaseDerivativeSet 3 3}
    {p : A → ℝ} (hp : ∀ a ∈ I.indices, 0 ≤ p a)
    (u : PhaseSobolevSpace I (w ∘ p)) (φ : S) :
    ⟪u, schwartzPhaseEnergy I p φ⟫ = ∫ z, u.representative z * phaseEnergyTestAdjoint I p φ z := by
  let F := phaseComponentRepresentative (w ∘ p) u.components
  let H (a : Ix I) :=
    bracketPhaseSchwartz (p a.val) (bracketPhaseSchwartz (p a.val)
      (schwartzPhaseDerivative a.val φ))
  let l (a : Ix I) := (exists_phaseWordIndex_eq a.val).choose
  let ψ (a : Ix I) := schwartzPhaseDerivativeWord (l a).reverse (H a)
  have hF := (mem_phaseSobolevGraph_iff _ u.components).mp u.ofGraph.property
  have hF₂ (a : A) (ha : a ∈ I.indices) := memLp_derivative_of_nonneg_weight hp u ⟨a, ha⟩
  have hl (a : Ix I) : phaseWordIndex (l a) = a.val := (exists_phaseWordIndex_eq a.val).choose_spec
  have hLength (a : Ix I) : (∑ i, a.val i) = (l a).length := hl a ▸ phaseOrder_wordIndex (l a)
  change inner ℝ u.components (schwartzPhaseEnergy I p φ).components = _
  rw [PiLp.inner_apply]
  calc
    _ = ∑ a : Ix I, (-1 : ℝ) ^ (∑ j, a.val j) * ∫ z, F 0 z * ψ a z := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [spatialEnergyCoordinate_integral, hLength]
      have h := integral_weakPhaseWord_mul hF hF₂ (l a)
        (by rw [hl]; exact a.property) (H a)
      rw [hl] at h
      exact h
    _ = _ := by
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum]
      · apply integral_congr_ae
        exact ae_of_all _ fun z => by
          simp only [phaseEnergyTestAdjoint, sum_apply, smul_apply, smul_eq_mul,
            PhaseSobolevSpace.representative, F, ψ, H, l]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      · exact fun a _ => ((hF₂ 0 I.zero_mem).integrable_mul
          ((ψ a).memLp 2 volume)).const_mul _


/-- One coordinate of the weighted Sobolev energy tested against an
independent Schwartz field. Integration by parts puts the weight and
the derivative on the physical test. -/
theorem inner_phaseComponent_eq_integral {I : PhaseDerivativeSet 3 3} {p : A → ℝ}
    (hp : ∀ a ∈ I.indices, 0 ≤ p a) (u : PhaseSobolevSpace I (w ∘ p))
    (a : Ix I) (φ : S) :
    ⟪u.components a, φ.toLp 2 volume⟫ =
      (-1 : ℝ) ^ (∑ i, a.val i) * ∫ z, u.representative z *
        smoothPhaseDerivatives (phaseBracketMul (p a.val) φ) a.val z := by
  let F := phaseComponentRepresentative (w ∘ p) u.components
  let ψ := bracketPhaseSchwartz (p a.val) φ
  obtain ⟨l, hl⟩ := exists_phaseWordIndex_eq a.val
  have hF := (mem_phaseSobolevGraph_iff _ u.components).mp u.ofGraph.property
  have hF₂ (b : A) (hb : b ∈ I.indices) := memLp_derivative_of_nonneg_weight hp u ⟨b, hb⟩
  have hL : (∑ i, a.val i) = l.length := hl ▸ phaseOrder_wordIndex l
  have hPair : ⟪u.components a, φ.toLp 2 volume⟫ = ∫ z, F a.val z * ψ z := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [φ.coeFn_toLp 2 volume] with z hz
    change ⟪u.components a z, φ.toLp 2 volume z⟫ = _
    rw [Real.inner_apply, hz, ← phaseWeight_mul_componentRepresentative (w ∘ p) u.components a,
      congrFun (bracketPhaseSchwartz_apply (p a.val) φ) z]
    simp only [F, Function.comp_apply, ContinuousWeight.bracketRpow_apply_eq_bracket,
      phaseBracketMul]
    ring
  have he := integral_weakPhaseWord_mul hF hF₂ l (hl.symm ▸ a.property) ψ
  rw [hl] at he
  rw [hPair, hL]
  have hD := schwartzPhaseDerivativeWord_apply l.reverse ψ
  dsimp only [ψ] at hD
  rw [phaseWordIndex_reverse, hl, bracketPhaseSchwartz_apply] at hD
  rw [show (∫ z, F a.val z * ψ z) = _ from he]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun z => congrArg (u.representative z * ·) (congrFun hD z)

end KineticTheory.Boltzmann.AMUXY.JFA
