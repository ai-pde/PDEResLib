import PDEResLib.KineticTheory.Landau.Implosion.Bridge.A2.Representation.A2Repr
import PDEResLib.KineticTheory.Landau.Implosion.Bridge.A2.Semigroup.A2Orbit

/-!
# The generator acts pointwise as `L_E`

For `y` in the domain of part B's generator `L̄_E` (the closure of `L_E` on radial test fields) in
`X^{2k}_{ℂ,η}`, `2k ≥ 7`, the representation satisfies `repr (L̄_E y) = L_E (repr y)` pointwise
(`repr_generator`): approximate `(y, L̄_E y)` in the graph by `(W_m, L_E W_m)`, and use that
`L_E W(X) = −Σₖ Aₖ(X) ∂ₖW(X) + Z(X) W(X)` is a fixed continuous linear expression in the
point values `evalC` of `W` and its first derivatives (`iteratedFDeriv_repr_apply`).
-/

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion.A2

open FluidEquations.CompressibleEuler.Implosion (ImplodingProfile R3)
open FluidEquations.CompressibleEuler.Implosion.LinearStability

/-- Scalar multiplication on `XC p n` is continuous. -/
local instance (p : XPar) (n : ℕ) : ContinuousSMul ℂ (XC p n) :=
  IsBoundedSMul.continuousSMul

variable {P : ImplodingProfile} {χ : R3 → ℝ} {w : Phi1Weight P χ} {η ϖ : ℝ} {hϖ : 0 < ϖ}
  {k : ℕ}

/-- The single-index multi-index `(a)`. -/
def idx1 (a : Fin 3) : Fin 1 → Fin 3 := fun _ ↦ a

/-- `∂_{(a)} U = ∂ₐ U`. -/
theorem iteratedFDeriv_idx1_apply (U : R3 → St5) (a : Fin 3) (X : R3) :
    iteratedFDeriv ℝ 1 U X (fun l ↦ EuclideanSpace.single (idx1 a l) (1 : ℝ)) =
      HyperbolicEquations.pd a U X := by
  rw [iteratedFDeriv_one_apply]
  rfl

variable (w η hϖ k) in
/-- `x ↦ (L_E x)(X)` through the point evaluations. -/
def evalLE (P : ImplodingProfile) (X : R3) : XC (w.par η ϖ hϖ) (2 * k) →L[ℂ] St5 :=
  -(∑ a : Fin 3, (Acoef (limBg P) 0 a X).comp (evalC w η hϖ k (idx1 a) X)) +
    (Zcoef (limBg P) 0 X).comp (evalC w η hϖ k (Fin.elim0 : Fin 0 → Fin 3) X)

/-- If `3 ≤ k`, then `evalLE w η hϖ k P X (ofRad W)` equals `LE P (W : R3 → St5) X`. -/
theorem evalLE_ofRad (hk : 3 ≤ k) (X : R3) (W : radialTest) :
    evalLE w η hϖ k P X (ofRad W) = LE P (W : R3 → St5) X := by
  simp only [evalLE, add_apply, neg_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
  rw [evalC_ofRad (by omega), iteratedFDeriv_zero_apply]
  simp_rw [evalC_ofRad (show 1 + 4 ≤ 2 * k by omega), iteratedFDeriv_idx1_apply]
  rfl

/-- If `4 ≤ k`, then `evalLE w η hϖ k P X y` equals `LE P (repr y) X`. -/
theorem evalLE_eq (hk : 4 ≤ k) (X : R3) (y : XC (w.par η ϖ hϖ) (2 * k)) :
    evalLE w η hϖ k P X y = LE P (repr y) X := by
  simp only [evalLE, add_apply, neg_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
  rw [show evalC w η hϖ k (Fin.elim0 : Fin 0 → Fin 3) X y = repr y X from rfl]
  simp_rw [← iteratedFDeriv_repr_apply (idx1 _) (show 1 + 6 ≤ 2 * k by omega) y X,
    iteratedFDeriv_idx1_apply]
  rfl

/-- **The generator acts pointwise as `L_E`.** -/
theorem repr_generator (hk : 4 ≤ k) {T : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k))}
    (hT : T.generator = (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).closure)
    (y : T.generator.domain) (X : R3) :
    repr (T.generator y) X = LE P (repr (y : XC (w.par η ϖ hϖ) (2 * k))) X := by
  set f := preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)
  have hcl : f.IsClosable := by
    have hc : f.closure.IsClosed := hT ▸ T.isClosed_generator
    exact hc.isClosable.leIsClosable (LinearPMap.le_closure f)
  have hmem : ((y : XC (w.par η ϖ hϖ) (2 * k)), T.generator y) ∈ f.graph.topologicalClosure := by
    rw [hcl.graph_closure_eq_closure_graph, ← hT]
    exact LinearPMap.mem_graph _ y
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
  have hpW : ∀ m, ∃ W : radialTest, (p m).1 = ofRad W ∧ (p m).2 = ofRad (LERad P W) := by
    intro m
    obtain ⟨x, hx1, hx2⟩ := (LinearPMap.mem_graph_iff f).1 (hp m)
    obtain ⟨W, hW⟩ := x.property
    refine ⟨W, by rw [← hx1, ← hW]; rfl, ?_⟩
    rw [← hx2]
    have e : x = ⟨ofRad W, ⟨W, rfl⟩⟩ := Subtype.ext hW.symm
    rw [e]
    exact preOpX_apply _ _ _ W
  choose W hW1 hW2 using hpW
  have t1 : Tendsto (fun m ↦ repr (w := w) (η := η) (hϖ := hϖ) (k := k) (p m).2 X) atTop
      (𝓝 (repr (T.generator y) X)) :=
    ((evalC w η hϖ k (Fin.elim0 : Fin 0 → Fin 3) X).continuous.tendsto _).comp
      ((continuous_snd.tendsto _).comp hlim)
  have t2 : Tendsto (fun m ↦ evalLE w η hϖ k P X (p m).1) atTop
      (𝓝 (evalLE w η hϖ k P X (y : XC (w.par η ϖ hϖ) (2 * k)))) :=
    ((evalLE w η hϖ k P X).continuous.tendsto _).comp ((continuous_fst.tendsto _).comp hlim)
  have e : ∀ m, repr (w := w) (η := η) (hϖ := hϖ) (k := k) (p m).2 X =
      evalLE w η hϖ k P X (p m).1 := fun m ↦ by
    rw [hW1, hW2, repr_ofRad (by omega), evalLE_ofRad (by omega)]
    rfl
  simp_rw [e] at t1
  rw [tendsto_nhds_unique t1 t2, evalLE_eq hk]

end KineticTheory.Landau.Implosion.A2
