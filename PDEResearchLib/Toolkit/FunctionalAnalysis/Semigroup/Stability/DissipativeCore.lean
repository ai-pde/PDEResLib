import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Stability.DissipativeCompact

/-!
# Dissipative modulo compact on a core

`exists_stable_splitting_of_dissipative` needs the energy inequality
`Re ⟪A x, x⟫ ≤ −λ ‖x‖² + ‖J x‖²` on the whole generator domain. In applications it is proved on
smooth functions, a core. If the generator is the closure of an operator `P`, the inequality on
`D(P)` extends to the closure (both sides are continuous in the graph norm), so it suffices
(`C0Semigroup.exists_stable_splitting_of_dissipative_core`).
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace C0Semigroup

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- An inequality on the graph of `P` that is closed in the graph topology extends to the graph
of `P.closure`. -/
theorem _root_.LinearPMap.forall_closure_of_forall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {P : E →ₗ.[ℂ] E} {S : Set (E × E)} (hS : IsClosed S)
    (h : ∀ x : P.domain, ((x : E), P x) ∈ S) (x : P.closure.domain) :
    ((x : E), P.closure x) ∈ S := by
  by_cases hP : P.IsClosable
  · have hx := P.closure.mem_graph x
    rw [← hP.graph_closure_eq_closure_graph, ← SetLike.mem_coe,
      Submodule.topologicalClosure_coe] at hx
    refine closure_minimal (fun q hq => ?_) hS hx
    obtain ⟨y, hy1, hy2⟩ := (P.mem_graph_iff).1 hq
    have := h y
    rwa [hy1, hy2, Prod.mk.eta] at this
  · revert x
    rw [LinearPMap.closure_def' hP]
    exact h

/-- **Dissipative modulo compact on a core.** -/
theorem exists_stable_splitting_of_dissipative_core (T : C0Semigroup ℂ H) {P : H →ₗ.[ℂ] H}
    (hP : T.generator = P.closure) (J : H →L[ℂ] Y) (hJ : IsCompactOperator J) {lam : ℝ}
    (hdiss : ∀ x : P.domain,
      RCLike.re ⟪P x, (x : H)⟫_ℂ ≤ -lam * ‖(x : H)‖ ^ 2 + ‖J x‖ ^ 2)
    {ω' : ℝ} (hω' : -lam < ω') :
    ∃ Q : H →L[ℂ] H, Q * Q = Q ∧
      FiniteDimensional ℂ (LinearMap.range (Q : H →ₗ[ℂ] H)) ∧
      (∀ t : ℝ, 0 ≤ t → Commute (T t) Q) ∧
      (∀ x : H, Q x ∈ T.generator.domain) ∧
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : H, Q x = 0 → ‖T t x‖ ≤ C * Real.exp (ω' * t) * ‖x‖) ∧
      (Spectral.spectrum T.generator ∩ {z : ℂ | ω' < z.re}).Finite ∧
      ∀ z ∈ Spectral.spectrum T.generator, ω' < z.re → Spectral.HasEigenvalue T.generator z := by
  have hcl : ∀ x : P.closure.domain,
      RCLike.re ⟪P.closure x, (x : H)⟫_ℂ ≤ -lam * ‖(x : H)‖ ^ 2 + ‖J x‖ ^ 2 := by
    refine LinearPMap.forall_closure_of_forall (S := {q : H × H |
      RCLike.re ⟪q.2, q.1⟫_ℂ ≤ -lam * ‖q.1‖ ^ 2 + ‖J q.1‖ ^ 2}) ?_ hdiss
    exact isClosed_le (RCLike.continuous_re.comp (continuous_snd.inner continuous_fst))
      ((continuous_const.mul (continuous_fst.norm.pow 2)).add
        ((J.continuous.comp continuous_fst).norm.pow 2))
  have hgen : ∀ x : T.generator.domain,
      RCLike.re ⟪T.generator x, (x : H)⟫_ℂ ≤ -lam * ‖(x : H)‖ ^ 2 + ‖J x‖ ^ 2 := by
    rw [hP]
    exact hcl
  exact exists_stable_splitting_of_dissipative T J hJ hgen hω'

end C0Semigroup

end
