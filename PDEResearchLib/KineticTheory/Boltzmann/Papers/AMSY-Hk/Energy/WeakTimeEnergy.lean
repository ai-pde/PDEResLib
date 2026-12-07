import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.YSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.ShortTime
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.Calculus

/-! # The energy identity for a weighted jet with a dual time derivative -/

open Filter MeasureTheory Set PDEResLib
open scoped NNReal ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The inner product space structure over `ℝ` on `WeightedJet s m₀ k`. -/
local instance (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    InnerProductSpace ℝ (WeightedJet s m₀ k) := InnerProductSpace.complexToReal

/-- Scalar distributional identities on dense tests identify the dual time derivative. -/
theorem memW_of_dense_tests {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (G : GelfandTriple V H) {T : ℝ} {u : ℝ → V} {w : ℝ → StrongDual ℝ V}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hw : MemLp w 2 (volume.restrict (Ioo 0 T)))
    {J : Type*} (j : J → V) (hj : DenseRange j)
    (h : ∀ x : J, HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun time => G.jι (u time) (j x)) 1 (fun time => w time (j x))) :
    G.MemW 0 T 2 2 u w := by
  let A := G.jι
  let f (time : ℝ) := A (u time)
  let Ω : TopologicalSpace.Opens ℝ := ⟨Ioo 0 T, isOpen_Ioo⟩
  haveI : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hm : MemLp f 2 (volume.restrict (Ioo 0 T)) :=
    (A.comp_memLp (hu.toLp _)).ae_eq (hu.coeFn_toLp.fun_comp A)
  have hf : LocallyIntegrableOn f Ω volume :=
    (show IntegrableOn f (Ioo 0 T) volume from hm.integrable (by norm_num)).locallyIntegrableOn
  have hg : LocallyIntegrableOn w Ω volume :=
    (show IntegrableOn w (Ioo 0 T) volume from hw.integrable (by norm_num)).locallyIntegrableOn
  refine ⟨hu, hw, hasWeakLineDeriv_iff_integral.mpr ⟨hf, hg, fun φ => ?_⟩⟩
  let P := ∫ x, fderiv ℝ φ x 1 • f x
  let Q := -(∫ x, φ x • w x)
  change P = Q
  apply ContinuousLinearMap.ext
  exact congrFun (hj.equalizer P.continuous Q.continuous (funext fun x => by
    unfold P Q
    simp only [Function.comp_apply]
    rw [ContinuousLinearMap.integral_apply (integrable_fderiv_testFunction_smul φ 1 hf),
      neg_apply,
      ContinuousLinearMap.integral_apply (integrable_testFunction_smul φ hg)]
    simpa only [smul_apply] using
      (hasWeakLineDeriv_iff_integral.mp (h x)).2.2 φ))

end KineticTheory.Boltzmann.AMSY
