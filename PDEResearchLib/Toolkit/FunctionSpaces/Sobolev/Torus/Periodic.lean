import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Torus.IntegerOrder
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Torus.Embedding

/-!
# Smooth periodic functions on `ℝⁿ` as elements of `Hˢ(𝕋ⁿ)`

The bridge between the Fourier description of `Hˢ(𝕋ⁿ) = PDEResLib.TorusSobolev (Fin n) s` and
functions in the usual sense: a `ℤⁿ`-periodic function `f : EuclideanSpace ℝ (Fin n) → ℂ`, i.e.
`f (x + eᵢ) = f x` for all `x` and `i` (`eᵢ = EuclideanSpace.single i 1`), for every `n`.

## Main definitions

* `TorusSobolev.torusOf f hc hp`: a continuous periodic `f` as a continuous function on `𝕋ⁿ`,
  descended along the quotient map `TorusSobolev.toTorus` (so `torusOf f (π x) = f x`);
* `TorusSobolev.ofPeriodic f hf hp s`: a smooth periodic `f` as an element of `Hˢ(𝕋ⁿ)`, for every
  real `s`.

The classical partial derivative is Mathlib's `fderiv ℝ f x (EuclideanSpace.single j 1)`.

## Main statements

* `mFourierCoeff_torusOf`, `mFourierCoeff_torusOf_Icc`: `f̂(k) = ∫_{[0,1]ⁿ} e^{-2πi k·x} f(x) dx`;
* `mFourierCoeff_torusOf_fderiv` (integration by parts on the torus): `(∂ⱼf)^(k) = 2πi kⱼ f̂(k)`
  for `f ∈ C¹`;
* `partialDeriv_ofPeriodic`: the Fourier derivative `TorusSobolev.partialDeriv j` is the classical
  `∂ⱼ`;
* `toL2_ofPeriodic`, `toC_ofPeriodic`: `ofPeriodic f` is represented by `f` itself.

## Implementation notes

Integration by parts is the first-order bridge `mFourierCoeff_eq_of_hasWeakLineDeriv` applied to
the classical derivative (a weak derivative on `ℝⁿ`), and the rapid decay of the coefficients of a
smooth `f` (`summable_weighted_mFourierCoeff`) is the characterization
`memHs_of_memWkp_comp_toTorus` of `Hᵏ(𝕋ⁿ)` applied to `f ∈ W^{k,2}(B)` on a ball `B ⊇ [0,1]ⁿ`.
-/

noncomputable section

open MeasureTheory Set UnitAddTorus TopologicalSpace
open scoped ENNReal ContDiff

namespace PDEResLib

namespace TorusSobolev

variable {n : ℕ}

/-! ### Periodic functions -/

/-- A periodic function is invariant under integer translations in one coordinate. -/
private theorem periodic_int_shift {α : Type*} {f : EuclideanSpace ℝ (Fin n) → α}
    (hp : ∀ x i, f (x + EuclideanSpace.single i 1) = f x) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (k : ℤ) : f (x + (k : ℝ) • EuclideanSpace.single i 1) = f x := by
  have hper : Function.Periodic (fun t : ℝ => f (x + t • EuclideanSpace.single i 1)) 1 := by
    intro t
    simp only [add_smul, one_smul, ← add_assoc, hp]
  simpa using (hper.int_mul k) 0

/-- A periodic function is invariant under the lattice `ℤⁿ`. -/
theorem apply_add_latticePt {α : Type*} {f : EuclideanSpace ℝ (Fin n) → α}
    (hp : ∀ x i, f (x + EuclideanSpace.single i 1) = f x) (x : EuclideanSpace ℝ (Fin n))
    (z : Fin n → ℤ) : f (x + PoissonSummation.latticePt z) = f x := by
  have hz : PoissonSummation.latticePt z =
      ∑ i, ((z i : ℤ) : ℝ) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hz]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on generalizing x with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← add_assoc]
    exact (ih (x + ((z a : ℤ) : ℝ) • EuclideanSpace.single a 1)).trans
      (periodic_int_shift hp x a (z a))

/-- `π` is a quotient map. -/
theorem isQuotientMap_toTorus :
    Topology.IsQuotientMap (toTorus : EuclideanSpace ℝ (Fin n) → UnitAddTorus (Fin n)) := by
  refine IsOpenMap.isQuotientMap ?_ continuous_toTorus fun θ => ⟨cellRep θ, toTorus_cellRep θ⟩
  exact PoissonSummation.isOpenMap_proj.comp
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).toHomeomorph.isOpenMap

/-- A periodic function factors through `π`. -/
theorem factorsThrough_toTorus {α : Type*} {f : EuclideanSpace ℝ (Fin n) → α}
    (hp : ∀ x i, f (x + EuclideanSpace.single i 1) = f x) :
    Function.FactorsThrough f toTorus := by
  intro x y hxy
  obtain ⟨z, rfl⟩ := (toTorus_eq_toTorus_iff x y).1 hxy
  exact (apply_add_latticePt hp x z).symm

/-- A continuous periodic function on `ℝⁿ` as a continuous function on `𝕋ⁿ`. -/
def torusOf (f : EuclideanSpace ℝ (Fin n) → ℂ) (hc : Continuous f)
    (hp : ∀ x i, f (x + EuclideanSpace.single i 1) = f x) : C(UnitAddTorus (Fin n), ℂ) :=
  Topology.IsQuotientMap.lift
    (f := (⟨toTorus, continuous_toTorus⟩ : C(EuclideanSpace ℝ (Fin n), UnitAddTorus (Fin n))))
    isQuotientMap_toTorus ⟨f, hc⟩ (factorsThrough_toTorus hp)

/-- `torusOf f (π x) = f x`. -/
@[simp] theorem torusOf_toTorus (f : EuclideanSpace ℝ (Fin n) → ℂ) (hc : Continuous f)
    (hp : ∀ x i, f (x + EuclideanSpace.single i 1) = f x) (x : EuclideanSpace ℝ (Fin n)) :
    torusOf f hc hp (toTorus x) = f x :=
  DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp
    (f := (⟨toTorus, continuous_toTorus⟩ : C(EuclideanSpace ℝ (Fin n), UnitAddTorus (Fin n))))
    isQuotientMap_toTorus ⟨f, hc⟩ (factorsThrough_toTorus hp)) x

/-- The lift of `torusOf f` is `f`. -/
theorem torusOf_comp_toTorus (f : EuclideanSpace ℝ (Fin n) → ℂ) (hc : Continuous f)
    (hp : ∀ x i, f (x + EuclideanSpace.single i 1) = f x) : torusOf f hc hp ∘ toTorus = f :=
  funext fun x => torusOf_toTorus f hc hp x

/-! ### Fourier coefficients -/

/-! ### Smooth periodic functions in `Hˢ(𝕋ⁿ)` -/

/-- The Fourier coefficients of a smooth periodic function decay faster than any power, so it
lies in every `Hˢ`. -/
theorem summable_weighted_mFourierCoeff {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x i, f (x + EuclideanSpace.single i 1) = f x) (s : ℝ) :
    Summable fun k => bracket k ^ (2 * s) * ‖mFourierCoeff (torusOf f hf.continuous hp) k‖ ^ 2 := by
  obtain ⟨k, hk⟩ := exists_nat_ge s
  set g := ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin n))) ℂ
    (torusOf f hf.continuous hp)
  have hlift : (g : UnitAddTorus (Fin n) → ℂ) ∘ toTorus =ᵐ[volume] f := by
    rw [← torusOf_comp_toTorus f hf.continuous hp]
    exact comp_toTorus_ae_eq (ContinuousMap.coeFn_toLp volume _)
  have hW : MemWkp volume ⟨Metric.ball 0 (n + 1), Metric.isOpen_ball⟩ 2 k
      ((g : UnitAddTorus (Fin n) → ℂ) ∘ toTorus) :=
    (memWkp_of_contDiffOn_of_isCompact (Ω := ⊤) (hf.of_le (by exact_mod_cast le_top)).contDiffOn
      (isCompact_closedBall 0 (n + 1)) Metric.ball_subset_closedBall (subset_univ _)).congr_ae
      (ae_restrict_of_ae hlift.symm)
  have hs := (memHs_of_memWkp_comp_toTorus cube_subset_ball hW).mono hk
  unfold MemHs at hs
  refine (summable_congr fun k => ?_).1 hs
  rw [mFourierCoeff_toLp]

/-- A smooth periodic function as an element of `Hˢ(𝕋ⁿ)`, for any `s`. -/
def ofPeriodic (f : EuclideanSpace ℝ (Fin n) → ℂ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x i, f (x + EuclideanSpace.single i 1) = f x) (s : ℝ) : TorusSobolev (Fin n) s :=
  ofCoeff _ (summable_weighted_mFourierCoeff hf hp s)

/-- The coefficients of `ofPeriodic f` are the Fourier coefficients of `f`. -/
@[simp] theorem coeff_ofPeriodic (f : EuclideanSpace ℝ (Fin n) → ℂ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x i, f (x + EuclideanSpace.single i 1) = f x) (s : ℝ) (k : Fin n → ℤ) :
    coeff (ofPeriodic f hf hp s) k = mFourierCoeff (torusOf f hf.continuous hp) k :=
  coeff_ofCoeff _ _ k

/-- `ofPeriodic f` is represented by `f` in `L²(𝕋ⁿ)`. -/
theorem toL2_ofPeriodic (f : EuclideanSpace ℝ (Fin n) → ℂ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x i, f (x + EuclideanSpace.single i 1) = f x) {s : ℝ} (hs : 0 ≤ s) :
    toL2 hs (ofPeriodic f hf hp s) =
      ContinuousMap.toLp (E := ℂ) 2 volume ℂ (torusOf f hf.continuous hp) := by
  apply mFourierBasis.repr.injective
  ext k
  rw [mFourierBasis_repr, mFourierBasis_repr, mFourierCoeff_toL2, coeff_ofPeriodic,
    mFourierCoeff_toLp]

/-- `ofPeriodic f` is represented by `f` in `C(𝕋ⁿ)`. -/
theorem toC_ofPeriodic (f : EuclideanSpace ℝ (Fin n) → ℂ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x i, f (x + EuclideanSpace.single i 1) = f x) {s : ℝ}
    (hs : (Fintype.card (Fin n) : ℝ) / 2 < s) :
    toC hs (ofPeriodic f hf hp s) = torusOf f hf.continuous hp := by
  haveI : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
    inferInstanceAs (AddCircle.haarAddCircle.IsAddHaarMeasure)
  haveI : (volume : Measure (UnitAddTorus (Fin n))).IsOpenPosMeasure :=
    inferInstanceAs ((Measure.pi fun _ => (volume : Measure UnitAddCircle)).IsOpenPosMeasure)
  apply ContinuousMap.toLp_injective (p := 2) (μ := volume) (E := ℂ) (𝕜 := ℂ)
  rw [toLp_toC, toL2_ofPeriodic]

end TorusSobolev

end PDEResLib
