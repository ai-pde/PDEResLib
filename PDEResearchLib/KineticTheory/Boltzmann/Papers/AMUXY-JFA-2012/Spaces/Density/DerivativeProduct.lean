import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.SliceEnergy
import PDEResearchLib.Toolkit.Calculus.MultiIndex.MultiIndexLeibniz
import PDEResearchLib.Toolkit.Calculus.Differentiation.IteratedFDerivSymmetry
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.PartialDeriv

/-! # Weak derivatives of a smooth cutoff times a phase field

The energy spaces of [AMUXY12] are defined through weak derivatives `∂^α_β g`, indexed by phase
multi-indices in `ℕ^{3+3}`. This file sets up the classical derivatives of smooth phase functions
with the same indexing (through the identification `ℝ⁶ ≃ ℝ³_x × ℝ³_v`) and proves the Leibniz rule
for the product of a smooth function `χ` with a function `g` given by a weak derivative family:

  `∂^a(χ g) = ∑_{b ≤ a} C(a, b) ∂^b χ ∂^{a-b} g`.

The rule holds for any derivative family closed under taking predecessors, including families with
restricted velocity order.

## Main definitions

* `smoothPhaseDerivatives f a`: the classical derivative `∂^a f` of a smooth phase function.
* `weakPhaseProduct C D a`: the Leibniz expansion with smooth factor derivatives `C` and weak
  derivatives `D`.
* `phaseProductCoefficient C a b`: the coefficient of `D b` in the expansion at `a`.

## Main results

* `smoothPhaseDerivatives_mul`: the classical Leibniz rule.
* `fderiv_smoothPhaseDerivatives`: `∂_i ∂^a f = ∂^{a + e_i} f`.
* `weakPhaseProduct_eq_sum_coefficient`: the expansion as a finite matrix on the components.
* `HasPhaseWeakDerivatives.weakPhaseProduct`: the expansion is a weak derivative family of `χ g`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory PDEResLib TopologicalSpace
open scoped ContDiff

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Multi-indices with three position coordinates and three velocity coordinates. -/
local notation "A" => PhaseMultiIndex 3 3
/-- Six-coordinate derivative multi-indices. -/
local notation "B" => (Fin 6 → ℕ)

/-- Order the spatial and velocity coordinates as one Euclidean coordinate family. -/
private abbrev cutIndex : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv

/-- Interpret Euclidean multi-indices in phase coordinates. -/
private def fromCutIndex (a : B) : A := a ∘ cutIndex

/-- Interpret phase multi-indices in Euclidean coordinates. -/
private def toCutIndex (a : A) : B := a ∘ cutIndex.symm

/-- Round trip on phase multi-indices. -/
private theorem from_toCutIndex (a : A) : fromCutIndex (toCutIndex a) = a := by
  funext i
  simp [fromCutIndex, toCutIndex]

/-- Round trip on Euclidean multi-indices. -/
private theorem to_fromCutIndex (a : B) : toCutIndex (fromCutIndex a) = a := by
  funext i
  simp [fromCutIndex, toCutIndex]

/-- A derivative increment is preserved by the coordinate identification. -/
private theorem fromCutIndex_add_single (a : B) (i : Fin 3 ⊕ Fin 3) :
    fromCutIndex (a + Pi.single (cutIndex i) 1) = fromCutIndex a + Pi.single i 1 := by
  funext j
  simp [fromCutIndex, Pi.single_apply]

/-- The Euclidean factorization into the spatial and velocity factors. -/
private abbrev phaseCoordinates : Vel 6 ≃L[ℝ] Phase :=
  EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 3)

/-- Euclidean basis vectors give the designated phase derivative directions. -/
private theorem phaseCoordinates_single (i : Fin 3 ⊕ Fin 3) :
    phaseCoordinates (EuclideanSpace.single (cutIndex i) (1 : ℝ)) = phaseDirection i := by
  change EuclideanSpace.sumEquivProd
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ cutIndex.symm
      (EuclideanSpace.single (cutIndex i) (1 : ℝ))) = _
  rw [LinearIsometryEquiv.piLpCongrLeft_single, Equiv.symm_apply_apply]
  rcases i with i | i
  · apply Prod.ext
    · ext j
      change (EuclideanSpace.single (Sum.inl i) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3 ⊕ Fin 3)) (Sum.inl j) = _
      simp [phaseDirection, PiLp.single_apply]
    · ext j
      change (EuclideanSpace.single (Sum.inl i) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3 ⊕ Fin 3)) (Sum.inr j) = _
      simp [phaseDirection]
  · apply Prod.ext
    · ext j
      change (EuclideanSpace.single (Sum.inr i) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3 ⊕ Fin 3)) (Sum.inl j) = _
      simp [phaseDirection]
    · ext j
      change (EuclideanSpace.single (Sum.inr i) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3 ⊕ Fin 3)) (Sum.inr j) = _
      simp [phaseDirection, PiLp.single_apply]

/-- A partial derivative word evaluates the corresponding iterated differential. -/
theorem multiDeriv_tuple {n : ℕ} {f : Vel n → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) (t : Fin j → Fin n) :
    MultiIndex.multiDeriv (multiIndexOf t) f =
      fun x => iteratedFDeriv ℝ j f x (fun i => EuclideanSpace.single (t i) 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Fin.cons_self_tail t, multiIndexOf_cons, MultiIndex.multiDeriv_add_single hf, ih]
    funext x
    change fderiv ℝ _ x (EuclideanSpace.single (t 0) 1) = _
    rw [← iteratedFDeriv_succ_apply_cons
      ((hf.differentiable_iteratedFDeriv (m := j) (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top j))) x)]
    congr 1
    funext i
    refine Fin.cases ?_ (fun a => ?_) i <;> simp

/-- Coordinate derivatives of a smooth phase function, with the same indexing
as the weak phase graph. -/
def smoothPhaseDerivatives (f : Phase → ℝ) (a : A) : Phase → ℝ :=
  MultiIndex.multiDeriv (toCutIndex a) (f ∘ phaseCoordinates) ∘ phaseCoordinates.symm

/-- Classical phase partials evaluate the iterated derivative on the corresponding
word of coordinate vectors. Each vector in the word has norm one. -/
theorem exists_smoothPhaseDerivatives_iterated {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (a : A) :
    ∃ q : Fin (∑ i, a i) → Phase, (∀ i, ‖q i‖ ≤ 1) ∧
      smoothPhaseDerivatives f a = fun z => iteratedFDeriv ℝ (∑ i, a i) f z q := by
  classical
  let α := toCutIndex a
  have ha : (∑ i, a i) = ∑ j, α j :=
    Fintype.sum_equiv cutIndex a α fun i => by simp [α, toCutIndex]
  rw [ha]
  let t := multiIndexTuple α
  let q (i : Fin (∑ j, α j)) := phaseCoordinates (EuclideanSpace.single (t i) 1)
  refine ⟨q, fun i => ?_, ?_⟩
  · have h := phaseCoordinates_single (cutIndex.symm (t i))
    rw [Equiv.apply_symm_apply] at h
    dsimp only [q]
    rw [h]
    rcases cutIndex.symm (t i) with i | i <;> simp [phaseDirection, PiLp.norm_single]
  · funext z
    have ht : multiIndexOf t = α := multiIndexOf_multiIndexTuple α
    simp only [smoothPhaseDerivatives, Function.comp_apply, ← show α = toCutIndex a from rfl, ← ht,
      multiDeriv_tuple (hf.comp phaseCoordinates.contDiff)]
    change (iteratedFDeriv ℝ _ (f ∘ phaseCoordinates.toContinuousLinearMap) _ _) = _
    rw [phaseCoordinates.toContinuousLinearMap.iteratedFDeriv_comp_right hf _
      (by exact_mod_cast le_top)]
    simp [q]

/-- The finite phase Leibniz expansion of a product of smooth functions. -/
theorem smoothPhaseDerivatives_mul {f g : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (a : A) (z : Phase) :
    smoothPhaseDerivatives (f * g) a z =
      ∑ b ∈ Finset.Iic (toCutIndex a), (MultiIndex.multiChoose (toCutIndex a) b : ℝ) *
        (smoothPhaseDerivatives f (fromCutIndex b) z *
          smoothPhaseDerivatives g (fromCutIndex (toCutIndex a - b)) z) := by
  have h : (f * g) ∘ phaseCoordinates =
      fun y => (f ∘ phaseCoordinates) y * (g ∘ phaseCoordinates) y := rfl
  simpa only [smoothPhaseDerivatives, h, Function.comp_apply, to_fromCutIndex, mul_assoc] using
    MultiIndex.multiDeriv_mul (hf.comp phaseCoordinates.contDiff)
      (hg.comp phaseCoordinates.contDiff) (toCutIndex a) (phaseCoordinates.symm z)

/-- The order-zero classical phase derivative is the field itself. -/
@[simp] theorem smoothPhaseDerivatives_zero (f : Phase → ℝ) :
    smoothPhaseDerivatives f 0 = f := by
  have hz : toCutIndex 0 = 0 := rfl
  funext z
  simp [smoothPhaseDerivatives, hz]

/-- Each phase derivative of a smooth function is smooth. -/
theorem contDiff_smoothPhaseDerivatives {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (a : A) :
    ContDiff ℝ ∞ (smoothPhaseDerivatives f a) :=
  (MultiIndex.contDiff_multiDeriv (hf.comp phaseCoordinates.contDiff) _).comp
    phaseCoordinates.symm.contDiff

/-- Classical derivatives preserve compact support. -/
theorem hasCompactSupport_smoothPhaseDerivatives {f : Phase → ℝ}
    (hc : HasCompactSupport f) (a : A) : HasCompactSupport (smoothPhaseDerivatives f a) :=
  (MultiIndex.hasCompactSupport_multiDeriv
    (hc.comp_homeomorph phaseCoordinates.toHomeomorph) _).comp_homeomorph
    phaseCoordinates.symm.toHomeomorph

/-- The directional derivative increments the corresponding phase index. -/
theorem fderiv_smoothPhaseDerivatives {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : A) (i : Fin 3 ⊕ Fin 3) (z : Phase) :
    fderiv ℝ (smoothPhaseDerivatives f a) z (phaseDirection i) =
      smoothPhaseDerivatives f (a + Pi.single i 1) z := by
  have hindex : toCutIndex (a + Pi.single i 1) = toCutIndex a + Pi.single (cutIndex i) 1 := by
    rw [← from_toCutIndex a, ← fromCutIndex_add_single, to_fromCutIndex, to_fromCutIndex]
  have hd : Differentiable ℝ (MultiIndex.multiDeriv (toCutIndex a) (f ∘ phaseCoordinates)) :=
    (MultiIndex.contDiff_multiDeriv (hf.comp phaseCoordinates.contDiff) _).differentiable (by simp)
  unfold smoothPhaseDerivatives
  rw [fderiv_comp z hd.differentiableAt phaseCoordinates.symm.differentiableAt]
  rw [hindex, MultiIndex.multiDeriv_add_single (hf.comp phaseCoordinates.contDiff)]
  rw [← phaseCoordinates_single i, ContinuousLinearMap.comp_apply,
    phaseCoordinates.symm.fderiv, ContinuousLinearEquiv.coe_coe, phaseCoordinates.symm_apply_apply]
  rfl

/-- The finite Leibniz expansion with the derivatives of the smooth factor in the first slot. -/
def weakPhaseProduct (C D : A → Phase → ℝ) (a : A) (z : Phase) : ℝ :=
  ∑ b ∈ Finset.Iic (toCutIndex a),
    (MultiIndex.multiChoose (toCutIndex a) b : ℝ) *
      (C (fromCutIndex b) z * D (fromCutIndex (toCutIndex a - b)) z)

/-- The coefficient of the input component `b` in the Leibniz expansion at `a`. -/
def phaseProductCoefficient (C : A → Phase → ℝ) (a b : A) (z : Phase) : ℝ := by
  classical
  exact if b ≤ a then (MultiIndex.multiChoose (toCutIndex a) (toCutIndex (a - b)) : ℝ) * C (a - b) z
    else 0

/-- The diagonal Leibniz coefficient has no derivative on the multiplier. -/
@[simp] theorem phaseProductCoefficient_diag (C : A → Phase → ℝ) (a : A) (z : Phase) :
    phaseProductCoefficient C a a z = C 0 z := by
  simp [phaseProductCoefficient, show toCutIndex 0 = 0 from rfl]

/-- Off-diagonal admissible entries are constant multiples of the corresponding derivative. -/
theorem exists_phaseProductCoefficient_eq (a b : A) (h : b ≤ a) :
    ∃ r : ℝ, ∀ (C : A → Phase → ℝ) (z : Phase),
      phaseProductCoefficient C a b z = r * C (a - b) z := by
  classical
  exact ⟨_, fun C z => if_pos h⟩

/-- A Leibniz coefficient vanishes if the input is not a predecessor. -/
theorem phaseProductCoefficient_eq_zero (C : A → Phase → ℝ) {a b : A} (h : ¬ b ≤ a) (z : Phase) :
    phaseProductCoefficient C a b z = 0 := by
  classical
  exact if_neg h

/-- On a derivative graph the Leibniz expansion is a finite matrix acting on the components. -/
theorem weakPhaseProduct_eq_sum_coefficient {I : PhaseDerivativeSet 3 3}
    (C D : A → Phase → ℝ) (a : PhaseDerivativeIndex I) (z : Phase) :
    weakPhaseProduct C D a.val z =
      ∑ b : PhaseDerivativeIndex I, phaseProductCoefficient C a.val b.val z * D b.val z := by
  classical
  let α := toCutIndex a.val
  let E (k : B) := fromCutIndex (α - k)
  let S := Finset.Iic α
  let F (k : B) := (MultiIndex.multiChoose α k : ℝ) * C (fromCutIndex k) z * D (E k) z
  have hE (k : B) : E k ≤ a.val := by
    intro i
    simp [E, fromCutIndex, α, toCutIndex, Pi.sub_apply]
  have hF (k : B) : F k = ∑ b : PhaseDerivativeIndex I, if b.val = E k then F k else 0 := by
    let b : PhaseDerivativeIndex I := ⟨E k, I.downward_closed (hE k) a.property⟩
    rw [Finset.sum_eq_single b]
    · simp [b]
    · intro b' _ hb'
      simp [show b'.val ≠ E k from fun h => hb' (Subtype.ext h)]
    · simp
  change (∑ k ∈ S, (MultiIndex.multiChoose α k : ℝ) * (C (fromCutIndex k) z * D (E k) z)) = _
  simp only [← mul_assoc]
  change (∑ k ∈ S, F k) = _
  rw [Finset.sum_congr rfl (fun k _ => hF k)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b.val ≤ a.val
  · let β := toCutIndex b.val
    have hβα : β ≤ α := fun i => hb (cutIndex.symm i)
    have hk : α - β ∈ S := Finset.mem_Iic.mpr fun i => Nat.sub_le _ _
    have he : E (α - β) = b.val := by
      have hh : α - (α - β) = β := tsub_tsub_cancel_of_le hβα
      simp only [E, hh, β, from_toCutIndex]
    rw [Finset.sum_eq_single (α - β)]
    · have hdiff : α - β = toCutIndex (a.val - b.val) := rfl
      rw [if_pos he.symm]
      dsimp only [F]
      rw [he, phaseProductCoefficient, if_pos hb, hdiff, from_toCutIndex]
    · intro k hk' hne
      have hne' : b.val ≠ E k := by
        intro h
        have ht : β = α - k := by simpa only [β, E, to_fromCutIndex] using congrArg toCutIndex h
        exact hne (by rw [ht, tsub_tsub_cancel_of_le (Finset.mem_Iic.mp hk')])
      simp [hne']
    · exact fun h => (h hk).elim
  · rw [Finset.sum_eq_zero, phaseProductCoefficient, if_neg hb, zero_mul]
    intro k _
    simp [show b.val ≠ E k from fun h => hb (h ▸ hE k)]

/-- The coefficient matrix is linear in the derivative values of its multiplier. -/
theorem phaseProductCoefficient_mul (m : Phase → ℝ) (D : A → Phase → ℝ) (a b : A) (z : Phase) :
    phaseProductCoefficient (fun c y => m y * D c y) a b z =
      m z * phaseProductCoefficient D a b z := by
  classical
  unfold phaseProductCoefficient
  split <;> ring

/-- Classical Leibniz rule written on the derivative graph. -/
theorem smoothPhaseDerivatives_mul_eq_sum_coefficient {I : PhaseDerivativeSet 3 3}
    {f g : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (a : PhaseDerivativeIndex I) (z : Phase) :
    smoothPhaseDerivatives (f * g) a.val z = ∑ b : PhaseDerivativeIndex I,
      phaseProductCoefficient (smoothPhaseDerivatives f) a.val b.val z *
        smoothPhaseDerivatives g b.val z := by
  rw [← weakPhaseProduct_eq_sum_coefficient]
  exact smoothPhaseDerivatives_mul hf hg _ _

/-- At order zero the Leibniz expansion is ordinary multiplication. -/
@[simp] theorem weakPhaseProduct_zero (C D : A → Phase → ℝ) (z : Phase) :
    weakPhaseProduct C D 0 z = C 0 z * D 0 z := by
  have hto : toCutIndex 0 = 0 := rfl
  have hfrom : fromCutIndex 0 = 0 := rfl
  have hz : Finset.Iic (0 : B) = {0} := Finset.Iic_bot
  simp [weakPhaseProduct, hto, hfrom, hz]

/-- Subtracting the original derivative amounts to subtracting the
constant-one derivative family from the smooth factor. -/
theorem weakPhaseProduct_sub (C D : A → Phase → ℝ) (a : A) (z : Phase) :
    weakPhaseProduct C D a z - D a z =
      weakPhaseProduct (fun b y => C b y - if b = 0 then 1 else 0) D a z := by
  classical
  let α := toCutIndex a
  have hfrom (b : B) : fromCutIndex b = 0 ↔ b = 0 := by
    constructor
    · intro h
      have hz : toCutIndex 0 = 0 := rfl
      simpa only [to_fromCutIndex, hz] using congrArg toCutIndex h
    · rintro rfl
      rfl
  have hzero : (0 : B) ∈ Finset.Iic α := Finset.mem_Iic.mpr fun _ => Nat.zero_le _
  have hsum : (∑ b ∈ Finset.Iic α,
      ((MultiIndex.multiChoose α b : ℝ) *
        ((if fromCutIndex b = 0 then 1 else 0) * D (fromCutIndex (α - b)) z))) = D a z := by
    rw [Finset.sum_eq_single 0]
    · simp [hfrom, α, from_toCutIndex]
    · intro b _ hb
      simp [hfrom, hb]
    · exact fun h => (h hzero).elim
  rw [← hsum]
  simp only [weakPhaseProduct, sub_mul, mul_sub, Finset.sum_sub_distrib, α]

/-- Bounding every term of the Leibniz expansion suffices to bound the product.
The derivative of the weak factor in a summand is componentwise below the
output derivative. -/
theorem weakPhaseProduct_cases {ι : Type*} {C : ι → A → Phase → ℝ}
    {D : A → Phase → ℝ} (a : A)
    {P : (ι → Phase → ℝ) → Prop} (hzero : P 0)
    (hadd : ∀ {f g}, P f → P g → P (f + g))
    (hterm : ∀ b c, c ≤ a → ∀ r : ℝ, P (fun n z => r * (C n b z * D c z))) :
    P (fun n => weakPhaseProduct (C n) D a) := by
  classical
  let α := toCutIndex a
  let term (b : B) (n : ι) (z : Phase) :=
    (MultiIndex.multiChoose α b : ℝ) *
      (C n (fromCutIndex b) z * D (fromCutIndex (α - b)) z)
  have he : (fun n => weakPhaseProduct (C n) D a) = ∑ b ∈ Finset.Iic α, term b := by
    funext n z
    simp only [weakPhaseProduct, Finset.sum_apply, term, α]
  rw [he]
  generalize Finset.Iic α = S
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hzero
  | insert b S hb ih =>
    rw [Finset.sum_insert hb]
    exact hadd (hterm _ _ (fun i => by
      simpa only [fromCutIndex, Function.comp_apply, α, toCutIndex, Equiv.symm_apply_apply,
        Pi.sub_apply] using Nat.sub_le (a i) (b (cutIndex i))) _) ih

/-- The product of a smooth derivative family with a weak derivative family,
including when only some of the mixed orders are allowed. -/
theorem HasPhaseWeakDerivatives.weakPhaseProduct {I : PhaseDerivativeSet 3 3}
    {C D : A → Phase → ℝ} (hD : HasPhaseWeakDerivatives I D)
    (hs : ∀ a, ContDiff ℝ ∞ (C a))
    (hC : ∀ a i z, fderiv ℝ (C a) z (phaseDirection i) = C (a + Pi.single i 1) z) :
    HasPhaseWeakDerivatives I (weakPhaseProduct C D) := by
  classical
  intro a i ha
  let α := toCutIndex a
  let j := cutIndex i
  let e : B := Pi.single j 1
  have htop : toCutIndex (a + Pi.single i 1) = α + e := by
    rw [← from_toCutIndex a, ← fromCutIndex_add_single, to_fromCutIndex]
  have hweak (b : B) (hb : b ∈ Finset.Iic α) :
      fromCutIndex (α - b) + Pi.single i 1 ∈ I.indices := by
    apply I.downward_closed _ ha
    intro k
    rw [← from_toCutIndex a]
    exact Nat.add_le_add_right (Nat.sub_le _ _) _
  have hsum := hasWeakLineDeriv_finset_sum (Finset.Iic α)
    (f := fun b z => (MultiIndex.multiChoose α b : ℝ) *
      (C (fromCutIndex b) z * D (fromCutIndex (α - b)) z))
    (g := fun b z => (MultiIndex.multiChoose α b : ℝ) *
      (C (fromCutIndex b) z * D (fromCutIndex (α - b + e)) z +
        C (fromCutIndex (b + e)) z * D (fromCutIndex (α - b)) z))
    (v := phaseDirection i) fun b hb => by
      have h := ((hD _ i (hweak b hb)).contDiff_smul (hs (fromCutIndex b))).const_smul
        (MultiIndex.multiChoose α b : ℝ)
      change HasWeakLineDeriv volume ⊤
        (fun z => (MultiIndex.multiChoose α b : ℝ) *
          (C (fromCutIndex b) z * D (fromCutIndex (α - b)) z))
        (phaseDirection i)
        (fun z => (MultiIndex.multiChoose α b : ℝ) *
          (C (fromCutIndex b) z * D (fromCutIndex (α - b) + Pi.single i 1) z +
            fderiv ℝ (C (fromCutIndex b)) z (phaseDirection i) *
              D (fromCutIndex (α - b)) z)) at h
      simpa only [hC, e, j, fromCutIndex_add_single] using h
  apply hsum.congr_ae Filter.EventuallyEq.rfl
  refine Filter.EventuallyEq.of_eq (funext fun z => ?_)
  rw [JFA.weakPhaseProduct, htop]
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
  exact MultiIndex.sum_multiChoose_mul_add_single
    (fun b => C (fromCutIndex b) z) (fun b => D (fromCutIndex b) z) α j

end KineticTheory.Boltzmann.AMUXY.JFA
