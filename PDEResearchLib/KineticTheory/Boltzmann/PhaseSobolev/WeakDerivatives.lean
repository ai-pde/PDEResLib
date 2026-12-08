import PDEResearchLib.KineticTheory.Foundations.MaxwellianMoments
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDeriv
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Weighted.Weight

/-! # Finite graphs of mixed weak derivatives in kinetic phase space -/

open Filter MeasureTheory PDEResLib TopologicalSpace
open scoped ENNReal

noncomputable section

namespace KineticTheory

/-- The real position and velocity variables. -/
abbrev PhaseSpace (dx dv : ℕ) := Vel dx × Vel dv

/-- Multiplicities of position and velocity derivatives. -/
abbrev PhaseMultiIndex (dx dv : ℕ) := (Fin dx ⊕ Fin dv) → ℕ

/-- A coordinate direction on the product of position and velocity. -/
def phaseDirection {dx dv : ℕ} : Fin dx ⊕ Fin dv → PhaseSpace dx dv :=
  Sum.elim (fun i => (EuclideanSpace.single i 1, 0))
    (fun i => (0, EuclideanSpace.single i 1))

/-- A finite set of derivatives containing zero and the predecessors of
its elements. Predecessor closure makes each derivative determined by order zero. -/
structure PhaseDerivativeSet (dx dv : ℕ) where
  /-- The admissible position-velocity derivative multi-indices. -/
  indices : Set (PhaseMultiIndex dx dv)
  /-- The set of admissible multi-indices is finite. -/
  finite : indices.Finite
  /-- `0` belongs to `indices`. -/
  zero_mem : 0 ∈ indices
  /-- Every multi-index below an admissible multi-index is admissible. -/
  downward_closed : ∀ {a b : PhaseMultiIndex dx dv}, a ≤ b → b ∈ indices → a ∈ indices

/-- An admissible derivative index. -/
abbrev PhaseDerivativeIndex {dx dv : ℕ} (I : PhaseDerivativeSet dx dv) := ↥I.indices

/-- Finite enumeration for the component Hilbert product. -/
noncomputable instance phaseDerivativeIndexFintype {dx dv : ℕ} (I : PhaseDerivativeSet dx dv) :
    Fintype (PhaseDerivativeIndex I) := I.finite.fintype

/-- One positive continuous velocity multiplier for each multi-index. -/
abbrev PhaseWeight (dx dv : ℕ) :=
  PhaseMultiIndex dx dv → ContinuousWeight (⊤ : Opens (Vel dv))

/-- Compatibility of neighboring derivatives in the chosen derivative set. -/
def HasPhaseWeakDerivatives {dx dv : ℕ} (I : PhaseDerivativeSet dx dv)
    (D : PhaseMultiIndex dx dv → PhaseSpace dx dv → ℝ) : Prop :=
  ∀ a i, a + Pi.single i 1 ∈ I.indices →
    HasWeakLineDeriv volume ⊤ (D a) (phaseDirection i) (D (a + Pi.single i 1))

/-- Every admissible derivative is determined a.e. by the order-zero component. -/
theorem HasPhaseWeakDerivatives.ae_eq {dx dv : ℕ} {I : PhaseDerivativeSet dx dv}
    {D E : PhaseMultiIndex dx dv → PhaseSpace dx dv → ℝ}
    (hD : HasPhaseWeakDerivatives I D) (hE : HasPhaseWeakDerivatives I E)
    (h₀ : D 0 =ᵐ[volume] E 0) (a : PhaseMultiIndex dx dv) (ha : a ∈ I.indices) :
    D a =ᵐ[volume] E a := by
  classical
  by_cases haz : a = 0
  · simpa only [haz] using h₀
  obtain ⟨i, hi⟩ : ∃ i, 0 < a i := by
    by_contra! h
    apply haz
    funext i
    exact Nat.eq_zero_of_le_zero (h i)
  let b : PhaseMultiIndex dx dv := a - Pi.single i 1
  have hb : b + Pi.single i 1 = a := by
    funext j
    by_cases hij : i = j
    · subst j
      simpa [b] using Nat.sub_add_cancel (Nat.succ_le_of_lt hi)
    · simp [b, Ne.symm hij]
  have hb_lt : (∑ j, b j) < ∑ j, a j := by
    rw [← hb]
    simp [Pi.add_apply, Finset.sum_add_distrib]
  have he := hD.ae_eq hE h₀ b (I.downward_closed (fun j => Nat.sub_le _ _) ha)
  have hDb := hD b i (hb.symm ▸ ha)
  have hEb := hE b i (hb.symm ▸ ha)
  have he' : D b =ᵐ[volume.restrict (⊤ : Opens (PhaseSpace dx dv))] E b := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using he
  have h := (hDb.congr_ae he' Filter.EventuallyEq.rfl).ae_eq hEb
  simpa only [hb, Opens.coe_top, Measure.restrict_univ] using h
termination_by ∑ j, a j
decreasing_by exact hb_lt

/-- Membership in the kinetic Sobolev class with component-dependent velocity weights. -/
def MemPhaseSobolev {dx dv : ℕ} (I : PhaseDerivativeSet dx dv) (weight : PhaseWeight dx dv)
    (f : PhaseSpace dx dv → ℝ) : Prop :=
  ∃ D : PhaseMultiIndex dx dv → PhaseSpace dx dv → ℝ,
    D 0 = f ∧ HasPhaseWeakDerivatives I D ∧
      ∀ a ∈ I.indices, MemLp (fun z => weight a z.2 * D a z) 2 volume

/-- Membership only depends on the almost-everywhere class of the function. -/
theorem MemPhaseSobolev.congr_ae {dx dv : ℕ} {I : PhaseDerivativeSet dx dv}
    {weight : PhaseWeight dx dv} {f g : PhaseSpace dx dv → ℝ}
    (hf : MemPhaseSobolev I weight f) (hfg : f =ᵐ[volume] g) : MemPhaseSobolev I weight g := by
  classical
  obtain ⟨D, hD, hWeak, hLp⟩ := hf
  let E (a : PhaseMultiIndex dx dv) := if a = 0 then g else D a
  have he (a : PhaseMultiIndex dx dv) : D a =ᵐ[volume] E a := by
    by_cases ha : a = 0
    · subst a
      simpa only [E, if_pos rfl, hD] using hfg
    · simp [E, ha]
  have he' (a : PhaseMultiIndex dx dv) :
      D a =ᵐ[volume.restrict (⊤ : Opens (PhaseSpace dx dv))] E a := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using he a
  refine ⟨E, if_pos rfl, fun a i ha => (hWeak a i ha).congr_ae (he' a) (he' _), ?_⟩
  intro a ha
  exact (hLp a ha).ae_eq ((he a).mono fun z hz => congrArg (weight a z.2 * ·) hz)

/-- Zero satisfies all the weighted derivative conditions. -/
theorem memPhaseSobolev_zero {dx dv : ℕ} (I : PhaseDerivativeSet dx dv)
    (weight : PhaseWeight dx dv) : MemPhaseSobolev I weight 0 := by
  refine ⟨fun _ _ => 0, rfl, fun _ _ _ => hasWeakLineDeriv_zero, ?_⟩
  intro a _
  simp only [mul_zero]
  exact MemLp.zero

/-- Every subfamily of derivatives inherits the same weighted bounds. -/
theorem MemPhaseSobolev.of_subset {dx dv : ℕ} {I J : PhaseDerivativeSet dx dv}
    {weight : PhaseWeight dx dv} {f : PhaseSpace dx dv → ℝ}
    (hf : MemPhaseSobolev I weight f) (hJ : J.indices ⊆ I.indices) :
    MemPhaseSobolev J weight f := by
  obtain ⟨D, hD, hWeak, hLp⟩ := hf
  exact ⟨D, hD, fun a i ha => hWeak a i (hJ ha), fun a ha => hLp a (hJ ha)⟩

/-- Membership includes the order-zero weighted square-integrability condition. -/
theorem MemPhaseSobolev.memLp_weighted {dx dv : ℕ} {I : PhaseDerivativeSet dx dv}
    {weight : PhaseWeight dx dv} {f : PhaseSpace dx dv → ℝ}
    (hf : MemPhaseSobolev I weight f) : MemLp (fun z => weight 0 z.2 * f z) 2 volume := by
  obtain ⟨D, hD, _, hLp⟩ := hf
  rw [← hD]
  exact hLp _ I.zero_mem

end KineticTheory
