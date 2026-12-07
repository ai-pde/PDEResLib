import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.SliceEnergy
import PDEResearchLib.Toolkit.Calculus.MultiIndex.MultiIndexLeibniz

/-! # Weak derivatives of a smooth cutoff times a phase field -/

open MeasureTheory PDEResLib TopologicalSpace
open scoped ContDiff

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Multi-indices with three position coordinates and three velocity coordinates. -/
local notation "A" => PhaseMultiIndex 3 3
/-- Six-coordinate derivative multi-indices. -/
local notation "B" => (Fin 6 → ℕ)

/-- The equivalence indexing three position and three velocity coordinates by `Fin 6`. -/
private abbrev cutIndex : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv

/-- Pullback of a six-coordinate multi-index to position and velocity indices. -/
private def fromCutIndex (a : B) : A := a ∘ cutIndex

/-- Assembly of a position-velocity multi-index into a six-coordinate multi-index. -/
private def toCutIndex (a : A) : B := a ∘ cutIndex.symm

/-- `fromCutIndex (toCutIndex a)` equals `a`. -/
private theorem from_toCutIndex (a : A) : fromCutIndex (toCutIndex a) = a := by
  funext i
  simp [fromCutIndex, toCutIndex]

/-- `toCutIndex (fromCutIndex a)` equals `a`. -/
private theorem to_fromCutIndex (a : B) : toCutIndex (fromCutIndex a) = a := by
  funext i
  simp [fromCutIndex, toCutIndex]

/-- `fromCutIndex (a + Pi.single (cutIndex i) 1)` equals `fromCutIndex a + Pi.single i 1`. -/
private theorem fromCutIndex_add_single (a : B) (i : Fin 3 ⊕ Fin 3) :
    fromCutIndex (a + Pi.single (cutIndex i) 1) = fromCutIndex a + Pi.single i 1 := by
  funext j
  simp [fromCutIndex, Pi.single_apply]

/-- The isometric coordinate splitting of six-dimensional velocity space into three position and
three velocity coordinates, as a continuous linear equivalence. -/
private abbrev phaseCoordinates : Vel 6 ≃L[ℝ] Phase :=
  EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 3)

/-- `phaseCoordinates (EuclideanSpace.single (cutIndex i) (1 : ℝ))` equals `phaseDirection i`. -/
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

/-- Coordinate derivatives of a smooth phase function, with the same indexing
as the weak phase graph. -/
def smoothPhaseDerivatives (f : Phase → ℝ) (a : A) : Phase → ℝ :=
  MultiIndex.multiDeriv (toCutIndex a) (f ∘ phaseCoordinates) ∘ phaseCoordinates.symm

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
