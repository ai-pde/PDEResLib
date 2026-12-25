import PDE.FunctionSpaces.SobolevSpace.ZeroTraceSpaces

/-!
# The Gelfand triple `H¹₀(U) ⊂ L²(U) ⊂ H⁻¹(U)`

This module exposes stable application and norm lemmas for the inclusion maps already
constructed with the Hilbert Sobolev spaces. Downstream modules should use this API instead
of unfolding the continuous-linear-map implementations.
-/

open MeasureTheory ENNReal Filter Topology

/-- The `L² → H⁻¹` inclusion evaluates by the `L²` inner product. -/
@[simp] lemma L2ToHinv_apply {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : Lp ℝ 2 (μU d U)) (v : H1U0 d U hU) :
    L2ToHinv (hU := hU) f v = inner ℝ f (WkpU.toLp v.val) := rfl

/-- The bundled `L² → H⁻¹` inclusion has the same pointwise formula. -/
@[simp] lemma L2ToHinvCLM_apply {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : Lp ℝ 2 (μU d U)) (v : H1U0 d U hU) :
    (L2ToHinvCLM f) v = inner ℝ f (WkpU.toLp v.val) := rfl

/-- The unbundled `H¹₀ → H⁻¹` inclusion evaluates by the `L²` pairing. -/
@[simp] lemma H1U0_to_Hinv_apply {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (u v : H1U0 d U hU) :
    H1U0_to_Hinv u v = inner ℝ (WkpU.toLp u.val) (WkpU.toLp v.val) := rfl

/-- The bundled `H¹₀ → H⁻¹` inclusion evaluates by the `L²` pairing. -/
@[simp] lemma H1U0_inclusion_Hinv_apply {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (a b : H1U0 d U hU) :
    (H1U0_inclusion_Hinv a) b = inner ℝ (WkpU.toLp a.val) (WkpU.toLp b.val) := rfl

/-- Symmetry of the Gelfand pairing on the embedded `H¹₀` space. -/
lemma H1U0_inclusion_Hinv_comm {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (a b : H1U0 d U hU) :
    (H1U0_inclusion_Hinv a) b = (H1U0_inclusion_Hinv b) a := by
  rw [H1U0_inclusion_Hinv_apply, H1U0_inclusion_Hinv_apply, real_inner_comm]

/-- The norm of the Gelfand inclusion is the `H⁻¹` norm of the `L²` representative. -/
lemma hinv_incl_norm {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (a : H1U0 d U hU) :
    ‖H1U0_inclusion_Hinv a‖ = hinvNormOfH1 a := by
  have h : H1U0_inclusion_Hinv a = L2ToHinvCLM (WkpU.toLp a.val) := by
    ext b
    rw [H1U0_inclusion_Hinv_apply, L2ToHinvCLM_apply]
  rw [h, hinvNormOfH1]
