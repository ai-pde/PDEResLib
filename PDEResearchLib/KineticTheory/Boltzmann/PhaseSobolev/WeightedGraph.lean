import PDEResearchLib.KineticTheory.Boltzmann.PhaseSobolev.WeightedComponents

/-! # The closed graph of phase-space weak derivatives with component weights -/

open Filter MeasureTheory PDEResLib TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace KineticTheory

variable {dx dv : ℕ}

/-- A family of weighted components, with the sum-of-squares Hilbert norm. -/
abbrev PhaseComponents (I : PhaseDerivativeSet dx dv) :=
  PiLp 2 (fun _ : PhaseDerivativeIndex I => PhaseL2 dx dv)

/-- A coordinate derivative with a target in the admissible index family. -/
structure PhaseDerivativeStep (I : PhaseDerivativeSet dx dv) where
  /-- The multi-index before taking one more coordinate derivative. -/
  index : PhaseMultiIndex dx dv
  /-- The position or velocity coordinate in which the derivative is taken. -/
  direction : Fin dx ⊕ Fin dv
  /-- `index + Pi.single direction 1` belongs to `I.indices`. -/
  target_mem : index + Pi.single direction 1 ∈ I.indices

namespace PhaseDerivativeStep

/-- The target multi-index of a derivative step. -/
def target {I : PhaseDerivativeSet dx dv} (e : PhaseDerivativeStep I) : PhaseDerivativeIndex I :=
  ⟨e.index + Pi.single e.direction 1, e.target_mem⟩

/-- The source multi-index is admissible because it precedes the target. -/
def source {I : PhaseDerivativeSet dx dv} (e : PhaseDerivativeStep I) : PhaseDerivativeIndex I :=
  ⟨e.index, I.downward_closed (fun _ => Nat.le_add_right _ _) e.target_mem⟩

end PhaseDerivativeStep

/-- The real compact smooth tests on the whole phase space. -/
abbrev PhaseTest (dx dv : ℕ) := 𝓓((⊤ : Opens (PhaseSpace dx dv)), ℝ)

/-- The residual of one weak derivative identity against one compact test,
expressed as a continuous linear functional on the weighted components. -/
def phaseDerivativeResidual {I : PhaseDerivativeSet dx dv} (weight : PhaseWeight dx dv)
    (e : PhaseDerivativeStep I) (φ : PhaseTest dx dv) : PhaseComponents I →L[ℝ] ℝ :=
  let v := phaseDirection e.direction
  let ψ z := fderiv ℝ φ z v
  let ψL := weightedPhaseTest (weight e.source.val) ψ
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
    (φ.hasCompactSupport.fderiv_apply ℝ v)
  let φL := weightedPhaseTest (weight e.target.val) φ φ.continuous φ.hasCompactSupport
  (innerSL ℝ ψL).comp (PiLp.proj _ _ e.source) +
    (innerSL ℝ φL).comp (PiLp.proj _ _ e.target)

/-- Applying the residual evaluates the two physical integrals in the
integration-by-parts identity. -/
theorem phaseDerivativeResidual_apply {I : PhaseDerivativeSet dx dv} (weight : PhaseWeight dx dv)
    (e : PhaseDerivativeStep I) (φ : PhaseTest dx dv) (u : PhaseComponents I) :
    phaseDerivativeResidual weight e φ u =
      (∫ z, fderiv ℝ φ z (phaseDirection e.direction) *
        unweightPhase (weight e.source.val) (u e.source) z) +
      (∫ z, φ z * unweightPhase (weight e.target.val) (u e.target) z) := by
  simp only [phaseDerivativeResidual, add_apply,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply, innerSL_apply_apply, inner_weightedPhaseTest]

/-- The real weighted Sobolev graph is the intersection of the kernels of
all the weak derivative residuals. -/
def phaseSobolevGraph (I : PhaseDerivativeSet dx dv) (weight : PhaseWeight dx dv) :
    Submodule ℝ (PhaseComponents I) :=
  ⨅ (e : PhaseDerivativeStep I) (φ : PhaseTest dx dv), (phaseDerivativeResidual weight e φ).ker

/-- The graph is closed in the Hilbert product, since every test residual
is continuous in the weighted coordinates. -/
theorem isClosed_phaseSobolevGraph (I : PhaseDerivativeSet dx dv) (weight : PhaseWeight dx dv) :
    IsClosed (phaseSobolevGraph I weight : Set (PhaseComponents I)) := by
  simp only [phaseSobolevGraph, Submodule.coe_iInf]
  exact isClosed_iInter fun e =>
    isClosed_iInter fun φ => (phaseDerivativeResidual weight e φ).isClosed_ker

open Classical in
/-- The unweighted representatives of the stored components. Indices beyond
the requested orders are ignored by the weak derivative graph. -/
def phaseComponentRepresentative {I : PhaseDerivativeSet dx dv} (weight : PhaseWeight dx dv)
    (u : PhaseComponents I) (a : PhaseMultiIndex dx dv) : PhaseSpace dx dv → ℝ :=
  if ha : a ∈ I.indices then
    unweightPhase (weight a) (u ⟨a, ha⟩)
  else 0

/-- On an admissible index the representative is obtained by removing its weight. -/
theorem phaseComponentRepresentative_apply {I : PhaseDerivativeSet dx dv}
    (weight : PhaseWeight dx dv)
    (u : PhaseComponents I) (a : PhaseDerivativeIndex I) :
    phaseComponentRepresentative weight u a.val = unweightPhase (weight a.val) (u a) := by
  rcases a with ⟨a, ha⟩
  rw [phaseComponentRepresentative, dif_pos ha]

/-- The residual equations are exactly the weak derivative equations of the
unweighted component representatives. -/
theorem mem_phaseSobolevGraph_iff {I : PhaseDerivativeSet dx dv} (weight : PhaseWeight dx dv)
    (u : PhaseComponents I) :
    u ∈ phaseSobolevGraph I weight ↔
      HasPhaseWeakDerivatives I (phaseComponentRepresentative weight u) := by
  simp only [phaseSobolevGraph, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro h a i ha
    let e : PhaseDerivativeStep I := ⟨a, i, ha⟩
    change HasWeakLineDeriv volume ⊤
      (phaseComponentRepresentative weight u e.source.val) (phaseDirection i)
      (phaseComponentRepresentative weight u e.target.val)
    rw [phaseComponentRepresentative_apply, phaseComponentRepresentative_apply]
    refine ⟨locallyIntegrableOn_unweightPhase _ _, locallyIntegrableOn_unweightPhase _ _, ?_⟩
    intro φ
    have hφ := h e φ
    rw [phaseDerivativeResidual_apply] at hφ
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ, smul_eq_mul] using
      eq_neg_of_add_eq_zero_left hφ
  · intro h e φ
    have hW := h e.index e.direction e.target_mem
    change HasWeakLineDeriv volume ⊤
      (phaseComponentRepresentative weight u e.source.val)
      (phaseDirection e.direction)
      (phaseComponentRepresentative weight u e.target.val) at hW
    rw [phaseComponentRepresentative_apply, phaseComponentRepresentative_apply] at hW
    rw [phaseDerivativeResidual_apply]
    exact eq_neg_iff_add_eq_zero.mp (by simpa only [TopologicalSpace.Opens.coe_top,
      Measure.restrict_univ, smul_eq_mul] using hW.2.2 φ)

end KineticTheory
