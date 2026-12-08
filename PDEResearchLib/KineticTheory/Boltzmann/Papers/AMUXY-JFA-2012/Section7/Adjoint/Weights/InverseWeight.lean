import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Weights.ConjugatedMatrix
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.ComponentForm

/-! # Removing the conjugating multiplier gains one bracket weight

Multiplication by `⟨εv⟩^{-1}` maps the weighted energy with exponents `p` into the one with
exponents `p + 1`. Indeed `⟨v⟩ ⟨εv⟩^{-1} ≤ ε⁻¹`, and the derivatives of `⟨εv⟩^{-1}` are controlled
by the product matrix of `ConjugatedMatrix.lean`. This is the final step in the construction of the
weighted Riesz lift: the conjugated variational solution, divided by `⟨εv⟩`, gains the extra bracket
power required in the regularized test space.

## Main result

* `exists_scaledInverseEnergyMultiplier`.

## Proof outline

By the Leibniz rule, the stored component `a` of `⟨εv⟩^{-1} u` with exponent `p(a) + 1` is
`∑_b ⟨v⟩ ⟨εv⟩^{-1} Q^{-1}_{ab} u_b` (`scaledInverseWeight_component_coefficient`). The factor
`⟨v⟩ ⟨εv⟩^{-1}` is at most `ε⁻¹` (`bracket_mul_scaledInverse_le`), and `Q^{-1}` is bounded
(`exists_scaledProductMatrix_bounds`). So the map is a bounded matrix multiplier on the stored
components. Its output satisfies the weak derivative relations of the target graph.
-/

open Filter MeasureTheory PDEResLib TopologicalSpace
open scoped ContDiff

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)

/-! ### Auxiliary bounds -/

/-- `⟨v⟩ ⟨εv⟩^{-1} ≤ ε⁻¹` for `0 < ε ≤ 1`. -/
private theorem bracket_mul_scaledInverse_le {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (z : Phase) :
    ‖bracket z.2 * scaledPhaseWeight ε (-1) z‖ ≤ ε⁻¹ := by
  have hSq : (ε * bracket z.2) ^ 2 ≤ bracket (ε • z.2) ^ 2 := by
    rw [mul_pow, bracket_sq, bracket_sq, norm_smul, Real.norm_of_nonneg hε.le, mul_pow, mul_add,
      mul_one]
    exact add_le_add (pow_le_one₀ hε.le hε') le_rfl
  have hBr := le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (bracket_pos _).le hSq
  rw [Real.norm_of_nonneg (mul_nonneg (bracket_pos _).le (scaledPhaseWeight_pos _ _ _).le),
    scaledPhaseWeight, Real.rpow_neg (bracket_pos _).le, Real.rpow_one,
    ← div_eq_mul_inv]
  apply (div_le_iff₀ (bracket_pos _)).2
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ hε).2 (by simpa only [mul_comm ε] using hBr)

/-- The product-rule coefficients are continuous. -/
private theorem continuous_scaledProductMatrix (p : A → ℝ) (ε σ : ℝ) (a b : A) :
    Continuous (scaledProductMatrix p ε σ a b) := by
  classical
  by_cases h : b ≤ a
  · obtain ⟨r, hr⟩ := exists_phaseProductCoefficient_eq a b h
    have he : scaledProductMatrix p ε σ a b = fun z =>
        bracket z.2 ^ (p a - p b) * (r * scaledRelativeDerivative ε σ (a - b) z) :=
      funext fun z => by simp only [scaledProductMatrix, hr]
    rw [he]
    exact ((continuous_bracket_rpow _).comp continuous_snd).mul
      (continuous_const.mul ((contDiff_scaledPhaseWeight ε (-σ)).continuous.mul
        (contDiff_smoothPhaseDerivatives (contDiff_scaledPhaseWeight ε σ) _).continuous))
  · have he : scaledProductMatrix p ε σ a b = 0 := funext fun z => by
      simp only [scaledProductMatrix, phaseProductCoefficient_eq_zero _ h, mul_zero, Pi.zero_apply]
    rw [he]
    exact continuous_const

/-- The scaled inverse multiplier has the expected differentiated coefficient: rewriting the
product-matrix entry with the factor `⟨v⟩ ⟨εv⟩^{-1}` gives the Leibniz coefficient at exponent
`p(a) + 1`. -/
private theorem scaledInverseWeight_component_coefficient
    (p : A → ℝ) (ε : ℝ) (a b : A) (z : Phase) (g : ℝ) :
    let M := smoothPhaseDerivatives (scaledPhaseWeight ε (-1))
    (bracket z.2 * scaledPhaseWeight ε (-1) z * scaledProductMatrix p ε (-1) a b z) *
      (bracket z.2 ^ p b * g) =
      bracket z.2 ^ (p a + 1) * (phaseProductCoefficient M a b z * g) := by
  intro M
  have hr : scaledRelativeDerivative ε (-1) = fun c y => scaledPhaseWeight ε 1 y * M c y := by
    funext c y
    simp only [scaledRelativeDerivative, M, neg_neg]
  have hε₁ : scaledPhaseWeight ε (-1) z * scaledPhaseWeight ε 1 z = 1 := by
    rw [mul_comm]
    exact scaledPhaseWeight_mul_neg ε 1 z
  simp only [scaledProductMatrix, hr, phaseProductCoefficient_mul]
  change _ * (bracket z.2 ^ p b * g) =
    bracket z.2 ^ (p a + 1) * _
  rw [Real.rpow_add (bracket_pos _), Real.rpow_one]
  have hBr : bracket z.2 ^ (p a - p b) * bracket z.2 ^ p b = bracket z.2 ^ p a
    := by
    rw [← Real.rpow_add (bracket_pos _), sub_add_cancel]
  rw [← hBr]
  linear_combination (bracket z.2 * bracket z.2 ^ (p a - p b) * bracket z.2 ^ p b *
    phaseProductCoefficient M a b z * g) * hε₁

/-! ### The inverse multiplier on the energy graphs -/

/-- Multiplication by the inverse `⟨εv⟩^{-1}` of the scaled bracket is bounded into the graph with
one extra bracket weight on every component. -/
theorem exists_scaledInverseEnergyMultiplier (I : PhaseDerivativeSet 3 3) {p : A → ℝ}
    (hp : Antitone p) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ L : PhaseSobolevSpace I (w ∘ p) →L[ℝ] PhaseSobolevSpace I (w ∘ fun a => p a + 1),
      ∀ u, (L u).representative =ᵐ[volume] fun z => scaledPhaseWeight ε (-1) z * u.representative
        z := by
  classical
  let J := PhaseDerivativeIndex I
  let X := PhaseSobolevSpace I (w ∘ p)
  let q (a : A) := p a + 1
  let m (a b : J) (z : Phase) :=
    (bracket z.2 * scaledPhaseWeight ε (-1) z) * scaledProductMatrix p ε (-1) a.val b.val z
  have hm (a b : J) : Measurable (m a b) :=
    ((((continuous_bracket_rpow (1 : ℝ)).comp continuous_snd).congr fun z => Real.rpow_one
      (bracket z.2)).mul
      (contDiff_scaledPhaseWeight ε (-1)).continuous |>.mul
      (continuous_scaledProductMatrix p ε (-1) a.val b.val)).measurable
  choose C hC hB using fun a b : J => exists_scaledProductMatrix_bounds hp (-1) a.val b.val
  have hBound (a b : J) (z : Phase) : ‖m a b z‖ ≤ ε⁻¹ * (1 + C a b) := by
    let d : ℝ := if a.val = b.val then 1 else 0
    let r := scaledProductMatrix p ε (-1) a.val b.val z
    have hd : ‖d‖ ≤ 1 := by by_cases he : a.val = b.val <;> simp [d, he]
    have hr : ‖r‖ ≤ 1 + C a b := by
      rw [← sub_add_cancel r d]
      exact (norm_add_le _ _).trans ((add_le_add
        (((hB a b hε.le hε').1 z).trans (mul_le_of_le_one_right (hC a b) hε')) hd).trans_eq
          (add_comm _ _))
    rw [show m a b z = (bracket z.2 * scaledPhaseWeight ε (-1) z) * r from rfl, norm_mul]
    exact mul_le_mul (bracket_mul_scaledInverse_le hε hε' z) hr (norm_nonneg _) (inv_nonneg.mpr
      hε.le)
  let T (a b : J) : PhaseL2 3 3 →L[ℝ] PhaseL2 3 3 :=
    C0Semigroup.mulL2 (m a b) (hm a b).aestronglyMeasurable _ (hBound a b)
  let G (a : J) : X →L[ℝ] PhaseL2 3 3 := ∑ b : J, (T a b).comp (phaseComponentCLM b)
  let F : X →L[ℝ] PhaseComponents I :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => PhaseL2 3 3)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi G)
  let U (u : X) := phaseComponentRepresentative (w ∘ p) u.components
  let M := smoothPhaseDerivatives (scaledPhaseWeight ε (-1))
  let D (u : X) := weakPhaseProduct M (U u)
  have hWeak (u : X) : HasPhaseWeakDerivatives I (D u) := by
    exact HasPhaseWeakDerivatives.weakPhaseProduct
      ((mem_phaseSobolevGraph_iff (w ∘ p) u.components).mp u.ofGraph.property)
      (contDiff_smoothPhaseDerivatives (contDiff_scaledPhaseWeight ε (-1)))
      (fderiv_smoothPhaseDerivatives (contDiff_scaledPhaseWeight ε (-1)))
  have hF (u : X) (a : J) : ⇑(F u a) =ᵐ[volume] fun z => w (q a.val) z.2 * D u a.val z := by
    change ⇑(G a u) =ᵐ[volume] _
    simp only [G, sum_apply, ContinuousLinearMap.comp_apply]
    have hG (b : J) : ⇑(T a b (phaseComponentCLM b u)) =ᵐ[volume]
        fun z => m a b z * u.components b z :=
      C0Semigroup.coeFn_mulL2 _ _ _ _ _
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun b => T a b (phaseComponentCLM b u)),
      ae_all_iff.mpr hG] with z hz hzu
    rw [hz]
    simp only [Finset.sum_apply, hzu, D, weakPhaseProduct_eq_sum_coefficient, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← phaseWeight_mul_componentRepresentative (w ∘ p) u.components b z]
    exact scaledInverseWeight_component_coefficient p ε a.val b.val z (U u b.val z)
  have hRep (u : X) (a : J) : phaseComponentRepresentative (w ∘ q) (F u) a.val =ᵐ[volume] D u
    a.val := by
    rw [phaseComponentRepresentative_apply _ _ a]
    filter_upwards [hF u a] with z hz
    change ((w (q a.val)).toFun z.2)⁻¹ * F u a z = D u a.val z
    rw [hz, ← mul_assoc, inv_mul_cancel₀ ((w (q a.val)).pos_of_top _).ne', one_mul]
  have hGraph (u : X) : F u ∈ phaseSobolevGraph I (w ∘ q) := by
    apply (mem_phaseSobolevGraph_iff _ _).mpr
    intro a i ha
    let e : PhaseDerivativeStep I := ⟨a, i, ha⟩
    exact (hWeak u a i ha).congr_ae
      (by simpa only [Opens.coe_top, Measure.restrict_univ, e, PhaseDerivativeStep.source] using
        (hRep u e.source).symm)
      (by simpa only [Opens.coe_top, Measure.restrict_univ, e, PhaseDerivativeStep.target] using
        (hRep u e.target).symm)
  let L : X →L[ℝ] PhaseSobolevSpace I (w ∘ q) :=
    LinearMap.mkContinuous
      { toFun := fun u => ⟨⟨F u, hGraph u⟩⟩
        map_add' u v := PhaseSobolevSpace.components_injective (F.map_add u v)
        map_smul' c u := PhaseSobolevSpace.components_injective (F.map_smul c u) }
      ‖F‖ (ContinuousLinearMap.le_opNorm F)
  refine ⟨L, fun u => ?_⟩
  change phaseComponentRepresentative (w ∘ q) (F u) 0 =ᵐ[volume] _
  exact (hRep u ⟨0, I.zero_mem⟩).trans (ae_of_all _ fun z => by
    simp only [D, weakPhaseProduct_zero, M, smoothPhaseDerivatives_zero]
    rfl)

end KineticTheory.Boltzmann.AMUXY.JFA
