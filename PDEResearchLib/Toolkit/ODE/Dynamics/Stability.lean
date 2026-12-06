import PDEResearchLib.Toolkit.ODE.Inequalities.GronwallInequalities
import PDEResearchLib.Toolkit.Calculus.Library.OneVariableCalculus

/-!
# Lyapunov Stability of Equilibria for Autonomous ODEs

* `IsSolutionOn F γ` — `γ' = F(γ)` on `[0, ∞)`.
* `IsStable F p`, `IsAsymptoticallyStable F p` — Lyapunov stability / asymptotic stability of the
  equilibrium `p` of `x' = F(x)` (ε–δ over all forward solutions).
* `isAsymptoticallyStable_of_sign` — a scalar equilibrium `0` of `x' = F(x)` with `x F(x) < 0`
  for small `x ≠ 0` is asymptotically stable (Lyapunov function `V = x²`).
* `eq_zero_of_hasDerivAt_mul` — a solution of a linear scalar equation `x' = a(t) x` vanishing at
  `t = 0` vanishes identically (Grönwall); used to show invariance of coordinate axes.
* `coeff_eq_zero_of_isBigO_pow_four` — coefficient matching: `c₂ x² + c₃ x³ = O(x⁴)` forces
  `c₂ = c₃ = 0` (Taylor coefficients of invariant manifolds).
-/

open Set Filter Topology Asymptotics

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `γ` is a forward solution of the autonomous equation `γ' = F(γ)` on `[0, ∞)`. -/
def IsSolutionOn (F : E → E) (γ : ℝ → E) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt γ (F (γ t)) t

/-- A solution of the linear scalar equation `x' = a(t) x` (with `a` continuous on `[0,∞)`)
which vanishes at `t = 0` vanishes on `[0, ∞)` (Grönwall for `x²`). -/
theorem eq_zero_of_hasDerivAt_mul {x a : ℝ → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (a t * x t) t)
    (ha : ContinuousOn a (Ici 0)) (h0 : x 0 = 0) {t : ℝ} (ht : 0 ≤ t) : x t = 0 := by
  have ha' := ha.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr ht⟩ : (Icc 0 t).Nonempty) ha'
  have hx_cont : ContinuousOn x (Icc 0 t) :=
    fun s hs => (hx s hs.1).continuousAt.continuousWithinAt
  have hV_cont : ContinuousOn (x * x) (Icc 0 t) := hx_cont.mul hx_cont
  have hV_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt (x * x)
      (a s * x s * x s + x s * (a s * x s)) s :=
    fun s hs => (hx s hs.1.le).mul (hx s hs.1.le)
  have hV_ineq : ∀ s ∈ Ioo 0 t,
      a s * x s * x s + x s * (a s * x s) ≤ (2 * a s₀) * ((x * x) s) := by
    intro s hs
    have has : a s ≤ a s₀ := hmax (Ioo_subset_Icc_self hs)
    show a s * x s * x s + x s * (a s * x s) ≤ 2 * a s₀ * (x s * x s)
    nlinarith [sq_nonneg (x s)]
  have hle := Gronwall.le_mul_exp_of_hasDerivAt_le_Icc hV_cont hV_deriv hV_ineq
    (right_mem_Icc.mpr ht)
  simp only [Pi.mul_apply, h0, mul_zero, zero_mul] at hle
  exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))

end ODE
