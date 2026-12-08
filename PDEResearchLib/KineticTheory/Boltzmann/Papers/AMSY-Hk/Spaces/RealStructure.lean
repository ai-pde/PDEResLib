import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.YSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.GaussianSpace

/-! # The real structure of the weighted phase spaces

Complex conjugation is a conjugate-linear isometric involution on `PhaseL2`
(`phaseConjugation`) and on `PhaseSobolev` (`PhaseSobolev.conjugation`). Both are built from the
library conjugations of `Toolkit/FunctionSpaces/Sobolev/Bessel/Weighted/Real.lean`: the pointwise
lifting `lpConjugation` of the conjugation `weightedConjugation` of the velocity spaces.
Fixed points are exactly the real elements, and on the torus the
conjugation reflects the Fourier coefficients (`mFourierCoeff_lpConjugation`):
`phaseFourierCoeff s w n (phaseConjugation s w u) =
  weightedConjugation (Vel 3) s w 2 (phaseFourierCoeff s w (-n) u)`.

Consequently, an operator acting mode by mode through a conjugation-symmetric family of maps
(`IsConjSymmetricFamily`: `A (-n) (conj x) = conj (A n x)`) commutes with the conjugation and
preserves reality (`lpConjugation_commute_of_modes` on `L²(𝕋^ι; H)`,
`PhaseSobolev.conjugation_commute` and `PhaseSobolev.IsReal.map` on `PhaseSobolev`); the Fourier
projection onto a symmetric finite set of modes is an instance. A complex-linear map preserving
reality commutes with the conjugations (`intertwine_of_map_fixed`).
-/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap ComplexConjugate InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-! ### Fourier coefficients of the conjugation on the torus -/

section Lp

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The conjugation on `L²(𝕋^ι; H)` reflects the Fourier coefficients:
`(conj u)^(n) = conj (û (-n))`. -/
theorem mFourierCoeff_lpConjugation {ι : Type*} [Fintype ι] [CompleteSpace H]
    (e : H ≃ₗᵢ⋆[ℂ] H) (u : Lp H 2 (volume : Measure (UnitAddTorus ι))) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (⇑(lpConjugation 2 volume e u)) n =
      e (UnitAddTorus.mFourierCoeff (⇑u) (-n)) := by
  have hi := (Lp.memLp u).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hI : Integrable (fun x => UnitAddTorus.mFourier (-(-n)) x • u x) := by
    refine hi.norm.mono' ((UnitAddTorus.mFourier _).continuous.aestronglyMeasurable.smul
      hi.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have h := ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier (-(-n))) x
    rw [UnitAddTorus.mFourier_norm] at h
    exact (norm_smul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) h)
  unfold UnitAddTorus.mFourierCoeff
  rw [← conjRealCLM_apply e, ← (conjRealCLM e).integral_comp_comm hI]
  apply integral_congr_ae
  filter_upwards [coeFn_lpConjugation 2 volume e u] with x hx
  rw [hx, conjRealCLM_apply, map_smulₛₗ, neg_neg, UnitAddTorus.mFourier_neg]

end Lp

/-! ### Conjugation on `PhaseL2` -/

section Phase

variable (s w : ℝ)

/-- Conjugation of the velocity distribution at almost every point of the torus: the `L²`
lifting of `weightedConjugation`. -/
def phaseConjugation : PhaseL2 s w ≃ₗᵢ⋆[ℂ] PhaseL2 s w :=
  lpConjugation 2 volume (weightedConjugation (Vel 3) s w 2)

variable {s w}

/-- The phase conjugation is an involution. -/
@[simp]
theorem phaseConjugation_phaseConjugation (u : PhaseL2 s w) :
    phaseConjugation s w (phaseConjugation s w u) = u :=
  lpConjugation_lpConjugation weightedConjugation_weightedConjugation u

/-- The fixed points of the phase conjugation are the fields whose velocity distributions
are real almost everywhere. -/
theorem phaseConjugation_eq_self_iff {u : PhaseL2 s w} :
    phaseConjugation s w u = u ↔ ∀ᵐ x : Position ∂volume, (u x).toDistribution.IsReal :=
  lpConjugation_eq_self_iff.trans (Filter.eventually_congr (Filter.Eventually.of_forall
    fun _ => weightedConjugation_eq_self_iff))

/-- The conjugation reflects the spatial Fourier coefficients. -/
theorem phaseFourierCoeff_phaseConjugation (n : Fin 3 → ℤ) (u : PhaseL2 s w) :
    phaseFourierCoeff s w n (phaseConjugation s w u) =
      weightedConjugation (Vel 3) s w 2 (phaseFourierCoeff s w (-n) u) := by
  rw [phaseFourierCoeff_eq, phaseFourierCoeff_eq]
  exact mFourierCoeff_lpConjugation _ u n

end Phase

/-! ### Conjugation on `PhaseSobolev` -/

section Weighted

variable {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}

/-- The derivative relation between two phase components survives the conjugation. -/
private theorem toDistribution_phaseFourierCoeff_phaseConjugation {w z : ℝ}
    {u : PhaseL2 s w} {v : PhaseL2 s z} (a : SpatialDerivative)
    (h : ∀ n, (phaseFourierCoeff s w n u).toDistribution =
      a.symbol n • (phaseFourierCoeff s z n v).toDistribution) (n : Fin 3 → ℤ) :
    (phaseFourierCoeff s w n (phaseConjugation s w u)).toDistribution =
      a.symbol n • (phaseFourierCoeff s z n (phaseConjugation s z v)).toDistribution := by
  rw [phaseFourierCoeff_phaseConjugation, phaseFourierCoeff_phaseConjugation,
    toDistribution_weightedConjugation, toDistribution_weightedConjugation, h,
    map_smulₛₗ, SpatialDerivative.symbol_neg, RCLike.conj_conj]

private theorem conjugation_mem (f : PhaseSobolev s m₀ k) :
    PhaseDerivativeProduct.ofComponents
      (fun a => phaseConjugation s (derivativeWeight m₀ k a) (f.derivative a)) ∈
        phaseSobolevSubmodule s m₀ k := by
  apply (Submodule.mem_iInf _).mpr
  intro a
  apply (Submodule.mem_iInf _).mpr
  intro n
  apply sub_eq_zero.mpr
  change WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k a)
      (phaseFourierCoeff s _ n (phaseConjugation s _ (f.derivative a))) =
    a.symbol n • WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k none)
      (phaseFourierCoeff s _ n (phaseConjugation s _ (f.derivative none)))
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [WeightedBesselPotentialSpace.toDistribution_smul,
    WeightedBesselPotentialSpace.toDistribution_inclusionWeight,
    WeightedBesselPotentialSpace.toDistribution_inclusionWeight]
  exact toDistribution_phaseFourierCoeff_phaseConjugation a
    (f.toDistribution_phaseFourierCoeff_derivative a) n

private def conjugationFun (f : PhaseSobolev s m₀ k) : PhaseSobolev s m₀ k :=
  ⟨_, conjugation_mem f⟩

private theorem derivative_conjugationFun (f : PhaseSobolev s m₀ k) (a : SpatialDerivative) :
    (conjugationFun f).derivative a = phaseConjugation s _ (f.derivative a) :=
  rfl

private theorem conjugationFun_add (f g : PhaseSobolev s m₀ k) :
    conjugationFun (f + g) = conjugationFun f + conjugationFun g := by
  apply PhaseSobolev.derivative_none_injective
  have h₁ := (PhaseSobolev.derivative (s := s) (m₀ := m₀) (k := k) none).map_add
    (conjugationFun f) (conjugationFun g)
  have h₂ := (PhaseSobolev.derivative (s := s) (m₀ := m₀) (k := k) none).map_add f g
  rw [h₁, derivative_conjugationFun, derivative_conjugationFun, derivative_conjugationFun, h₂]
  exact (phaseConjugation s (derivativeWeight m₀ k none)).map_add _ _

private theorem conjugationFun_smul (c : ℂ) (f : PhaseSobolev s m₀ k) :
    conjugationFun (c • f) = conj c • conjugationFun f := by
  apply PhaseSobolev.derivative_none_injective
  have h₁ := (PhaseSobolev.derivative (s := s) (m₀ := m₀) (k := k) none).map_smul
    (conj c) (conjugationFun f)
  have h₂ := (PhaseSobolev.derivative (s := s) (m₀ := m₀) (k := k) none).map_smul c f
  rw [h₁, derivative_conjugationFun, derivative_conjugationFun, h₂]
  exact (phaseConjugation s (derivativeWeight m₀ k none)).map_smulₛₗ _ _

private theorem conjugationFun_conjugationFun (f : PhaseSobolev s m₀ k) :
    conjugationFun (conjugationFun f) = f := by
  apply PhaseSobolev.derivative_none_injective
  rw [derivative_conjugationFun, derivative_conjugationFun, phaseConjugation_phaseConjugation]

private theorem norm_conjugationFun (f : PhaseSobolev s m₀ k) : ‖conjugationFun f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PhaseSobolev.norm_sq_eq, PhaseSobolev.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [derivative_conjugationFun, LinearIsometryEquiv.norm_map]

variable (s m₀ k) in
/-- Conjugation of a weighted field: every spatial derivative has its velocity distribution
conjugated. A conjugate-linear isometric involution. -/
def PhaseSobolev.conjugation : PhaseSobolev s m₀ k ≃ₗᵢ⋆[ℂ] PhaseSobolev s m₀ k where
  toFun := conjugationFun
  invFun := conjugationFun
  map_add' := conjugationFun_add
  map_smul' := conjugationFun_smul
  left_inv := conjugationFun_conjugationFun
  right_inv := conjugationFun_conjugationFun
  norm_map' := norm_conjugationFun

/-- Each spatial derivative of the conjugate is the conjugate of the derivative. -/
@[simp]
theorem PhaseSobolev.derivative_conjugation (f : PhaseSobolev s m₀ k) (a : SpatialDerivative) :
    (PhaseSobolev.conjugation s m₀ k f).derivative a =
      phaseConjugation s (derivativeWeight m₀ k a) (f.derivative a) :=
  rfl

/-- The conjugation of weighted fields is an involution. -/
@[simp]
theorem PhaseSobolev.conjugation_conjugation (f : PhaseSobolev s m₀ k) :
    PhaseSobolev.conjugation s m₀ k (PhaseSobolev.conjugation s m₀ k f) = f :=
  (PhaseSobolev.conjugation s m₀ k).left_inv f

/-- The fixed points of the conjugation are exactly the real fields. -/
theorem PhaseSobolev.conjugation_eq_self_iff {f : PhaseSobolev s m₀ k} :
    PhaseSobolev.conjugation s m₀ k f = f ↔ f.IsReal := by
  refine ⟨fun h a => ?_, fun h => ?_⟩
  · rw [← phaseConjugation_eq_self_iff, ← PhaseSobolev.derivative_conjugation, h]
  · apply PhaseSobolev.derivative_none_injective
    rw [PhaseSobolev.derivative_conjugation, phaseConjugation_eq_self_iff.2 (h none)]

/-- A field plus its conjugate is real. -/
theorem PhaseSobolev.isReal_add_conjugation (f : PhaseSobolev s m₀ k) :
    (f + PhaseSobolev.conjugation s m₀ k f).IsReal := by
  rw [← PhaseSobolev.conjugation_eq_self_iff, map_add, PhaseSobolev.conjugation_conjugation,
    add_comm]

/-- The Fourier coefficients of a real field are conjugate under reflection of the frequency. -/
theorem PhaseSobolev.phaseFourierCoeff_neg_of_isReal {f : PhaseSobolev s m₀ k} (hf : f.IsReal)
    (a : SpatialDerivative) (n : Fin 3 → ℤ) :
    phaseFourierCoeff s (derivativeWeight m₀ k a) (-n) (f.derivative a) =
      weightedConjugation (Vel 3) s (derivativeWeight m₀ k a) 2
        (phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.derivative a)) := by
  conv_lhs => rw [← PhaseSobolev.conjugation_eq_self_iff.2 hf]
  rw [PhaseSobolev.derivative_conjugation, phaseFourierCoeff_phaseConjugation, neg_neg]

/-- The conjugate of a single mode is the reflected mode with conjugated coefficient. -/
theorem PhaseSobolev.conjugation_singleSpatialMode (n : Fin 3 → ℤ)
    (u : WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k none) 2) :
    PhaseSobolev.conjugation s m₀ k (PhaseSobolev.singleSpatialMode n u) =
      PhaseSobolev.singleSpatialMode (-n) (weightedConjugation (Vel 3) s _ 2 u) := by
  apply PhaseSobolev.derivative_none_injective
  apply phaseFourierCoeff_injective s (derivativeWeight m₀ k none)
  funext j
  simp only [PhaseSobolev.derivative_conjugation, phaseFourierCoeff_phaseConjugation,
    PhaseSobolev.phaseFourierCoeff_singleSpatialMode, neg_eq_iff_eq_neg]
  split_ifs <;> simp

end Weighted

/-! ### Conjugation-symmetric families of velocity maps -/

section Family

variable {ι X Y Z : Type*} [InvolutiveNeg ι]

/-- A frequency-indexed family of maps `A n : X → Y` is conjugation symmetric for the
conjugations `σ` on `X` and `τ` on `Y` if `A (-n) (σ x) = τ (A n x)`: reflecting the frequency
and conjugating the input conjugates the output. -/
def IsConjSymmetricFamily (σ : X → X) (τ : Y → Y) (A : ι → X → Y) : Prop :=
  ∀ n x, A (-n) (σ x) = τ (A n x)

namespace IsConjSymmetricFamily

variable {σ : X → X} {ρ : Y → Y} {τ : Z → Z}

/-- A frequency-independent map commuting with the conjugations. -/
theorem const {B : X → Y} (h : ∀ x, B (σ x) = ρ (B x)) :
    IsConjSymmetricFamily (ι := ι) σ ρ fun _ => B :=
  fun _ x => h x

/-- The identity family. -/
theorem id : IsConjSymmetricFamily (ι := ι) σ σ fun _ x => x :=
  fun _ _ => rfl

/-- Composition of conjugation-symmetric families. -/
theorem comp {A : ι → Y → Z} {B : ι → X → Y} (hA : IsConjSymmetricFamily ρ τ A)
    (hB : IsConjSymmetricFamily σ ρ B) :
    IsConjSymmetricFamily σ τ fun n x => A n (B n x) :=
  fun n x => by dsimp only; rw [hB, hA]

variable [AddCommGroup Y] [Module ℂ Y] {G : Type*} [FunLike G Y Y]
  [SemilinearMapClass G (starRingEnd ℂ) Y Y] {J : G}

/-- Sum of two conjugation-symmetric families. -/
theorem add {A B : ι → X → Y} (hA : IsConjSymmetricFamily σ J A)
    (hB : IsConjSymmetricFamily σ J B) :
    IsConjSymmetricFamily σ J fun n x => A n x + B n x :=
  fun n x => by dsimp only; rw [hA, hB, map_add]

/-- Difference of two conjugation-symmetric families. -/
theorem sub {A B : ι → X → Y} (hA : IsConjSymmetricFamily σ J A)
    (hB : IsConjSymmetricFamily σ J B) :
    IsConjSymmetricFamily σ J fun n x => A n x - B n x :=
  fun n x => by dsimp only; rw [hA, hB, map_sub]

/-- Finite sum of conjugation-symmetric families. -/
theorem sum {κ : Type*} (S : Finset κ) {A : κ → ι → X → Y}
    (hA : ∀ i ∈ S, IsConjSymmetricFamily σ J (A i)) :
    IsConjSymmetricFamily σ J fun n x => ∑ i ∈ S, A i n x :=
  fun n x => by dsimp only; rw [map_sum]; exact Finset.sum_congr rfl fun i hi => hA i hi n x

/-- Multiplication by a Hermitian symbol, `c (-n) = conj (c n)`. -/
theorem smul {c : ι → ℂ} (hc : ∀ n, c (-n) = conj (c n)) {A : ι → X → Y}
    (hA : IsConjSymmetricFamily σ J A) :
    IsConjSymmetricFamily σ J fun n x => c n • A n x :=
  fun n x => by dsimp only; rw [hA, hc, map_smulₛₗ]

end IsConjSymmetricFamily

end Family

/-! ### Mode-wise operators on `L²(𝕋^ι; H)` commute with the conjugation -/

section Torus

variable {ι : Type*} [Fintype ι]
  {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- The conjugation on `L²(𝕋^ι; H)` reflects the Fourier modes. -/
theorem torusModeCoeff_lpConjugation (e : H ≃ₗᵢ⋆[ℂ] H)
    (u : Lp H 2 (volume : Measure (UnitAddTorus ι))) (n : ι → ℤ) :
    torusModeCoeff H n (lpConjugation 2 volume e u) = e (torusModeCoeff H (-n) u) := by
  rw [torusModeCoeff_apply, torusModeCoeff_apply]
  exact mFourierCoeff_lpConjugation e u n

/-- An operator on `L²(𝕋^ι; H)` acting on each Fourier mode through a conjugation-symmetric
family of maps commutes with the conjugation. -/
theorem lpConjugation_commute_of_modes {e : H ≃ₗᵢ⋆[ℂ] H} {e' : H' ≃ₗᵢ⋆[ℂ] H'}
    {T : Lp H 2 (volume : Measure (UnitAddTorus ι)) → Lp H' 2 (volume : Measure (UnitAddTorus ι))}
    {A : (ι → ℤ) → H → H'} (hT : ∀ u n, torusModeCoeff H' n (T u) = A n (torusModeCoeff H n u))
    (hA : IsConjSymmetricFamily e e' A) (u : Lp H 2 (volume : Measure (UnitAddTorus ι))) :
    T (lpConjugation 2 volume e u) = lpConjugation 2 volume e' (T u) := by
  apply torusModeCoeff_injective
  funext n
  simp only [hT, torusModeCoeff_lpConjugation]
  simpa only [neg_neg] using hA (-n) (torusModeCoeff H (-n) u)

end Torus

/-! ### Mode-wise operators commute with the conjugation -/

section Commute

variable {s t k l : ℝ} {m₀ m₁ : ℝ≥0}

/- See the note in the section on `PhaseSobolev.conjugation`. -/

/-- An operator between weighted spaces whose zeroth component acts on each Fourier
coefficient through a conjugation-symmetric family of velocity maps commutes with the
conjugation. -/
theorem PhaseSobolev.conjugation_commute {T : PhaseSobolev s m₀ k → PhaseSobolev t m₁ l}
    {A : (Fin 3 → ℤ) → WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k none) 2 →
      WeightedBesselPotentialSpace (Vel 3) ℂ t (derivativeWeight m₁ l none) 2}
    (hT : ∀ f n, phaseFourierCoeff t _ n ((T f).derivative none) =
      A n (phaseFourierCoeff s _ n (f.derivative none)))
    (hA : IsConjSymmetricFamily (weightedConjugation (Vel 3) s _ 2)
      (weightedConjugation (Vel 3) t _ 2) A) (f : PhaseSobolev s m₀ k) :
    T (PhaseSobolev.conjugation s m₀ k f) = PhaseSobolev.conjugation t m₁ l (T f) := by
  apply PhaseSobolev.derivative_none_injective
  apply phaseFourierCoeff_injective t (derivativeWeight m₁ l none)
  funext n
  simp only [hT, PhaseSobolev.derivative_conjugation, phaseFourierCoeff_phaseConjugation]
  simpa only [neg_neg] using hA (-n) (phaseFourierCoeff s _ (-n) (f.derivative none))

/-- A mode-wise operator built from a conjugation-symmetric family preserves reality. -/
theorem PhaseSobolev.IsReal.map {T : PhaseSobolev s m₀ k → PhaseSobolev t m₁ l}
    {A : (Fin 3 → ℤ) → WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k none) 2 →
      WeightedBesselPotentialSpace (Vel 3) ℂ t (derivativeWeight m₁ l none) 2}
    (hT : ∀ f n, phaseFourierCoeff t _ n ((T f).derivative none) =
      A n (phaseFourierCoeff s _ n (f.derivative none)))
    (hA : IsConjSymmetricFamily (weightedConjugation (Vel 3) s _ 2)
      (weightedConjugation (Vel 3) t _ 2) A) {f : PhaseSobolev s m₀ k} (hf : f.IsReal) :
    (T f).IsReal := by
  rw [← PhaseSobolev.conjugation_eq_self_iff] at hf ⊢
  rw [← PhaseSobolev.conjugation_commute hT hA, hf]

/-- The Fourier coefficients of the projection onto finitely many modes. -/
theorem PhaseSobolev.phaseFourierCoeff_sum_spatialMode (f : PhaseSobolev s m₀ k)
    (S : Finset (Fin 3 → ℤ)) (a : SpatialDerivative) (j : Fin 3 → ℤ) :
    phaseFourierCoeff s (derivativeWeight m₀ k a) j ((∑ n ∈ S, f.spatialMode n).derivative a) =
      if j ∈ S then phaseFourierCoeff s (derivativeWeight m₀ k a) j (f.derivative a) else 0 := by
  have h := map_sum (PhaseSobolev.derivative (s := s) (m₀ := m₀) (k := k) a)
    (fun n => f.spatialMode n) S
  rw [h, map_sum]
  change ∑ n ∈ S, phaseFourierCoeff s _ j (UnitAddTorus.mFourierModeLp n
    (phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.derivative a))) = _
  simp only [phaseFourierCoeff_mode, Finset.sum_ite_eq']

/-- The Fourier projection onto a symmetric finite set of modes commutes with the
conjugation: an instance of `PhaseSobolev.conjugation_commute`. -/
theorem PhaseSobolev.conjugation_sum_spatialMode {S : Finset (Fin 3 → ℤ)}
    (hS : ∀ n ∈ S, -n ∈ S) (f : PhaseSobolev s m₀ k) :
    ∑ n ∈ S, (PhaseSobolev.conjugation s m₀ k f).spatialMode n =
      PhaseSobolev.conjugation s m₀ k (∑ n ∈ S, f.spatialMode n) := by
  classical
  refine PhaseSobolev.conjugation_commute (T := fun g => ∑ n ∈ S, g.spatialMode n)
    (A := fun n x => if n ∈ S then x else 0)
    (fun g n => PhaseSobolev.phaseFourierCoeff_sum_spatialMode g S none n) (fun n x => ?_) f
  by_cases hn : n ∈ S
  · simp only [hn, hS n hn, if_true]
  · have hn' : -n ∉ S := fun h => hn (by simpa only [neg_neg] using hS (-n) h)
    simp only [hn, hn', if_false, map_zero]

/-- The Fourier projection onto a symmetric finite set of modes preserves reality. -/
theorem PhaseSobolev.IsReal.sum_spatialMode {S : Finset (Fin 3 → ℤ)} (hS : ∀ n ∈ S, -n ∈ S)
    {f : PhaseSobolev s m₀ k} (hf : f.IsReal) : (∑ n ∈ S, f.spatialMode n).IsReal := by
  rw [← PhaseSobolev.conjugation_eq_self_iff] at hf ⊢
  rw [← PhaseSobolev.conjugation_sum_spatialMode hS, hf]

end Commute

end KineticTheory.Boltzmann.AMSY
