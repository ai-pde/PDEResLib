import PDE.Basics.Wave.WaveIVP1D

/-!
# Time reversal for the 1D wave equation

The wave equation `u_tt = c² u_xx` is invariant under `t ↦ −t`: if `u` is a classical solution
of the whole-line initial value problem with data `(φ, ψ)`, then `(x, t) ↦ u(x, −t)` is a
classical solution with data `(φ, −ψ)`. Together with the invariance of the d'Alembert expression
(`Wave.dAlembert_neg_time`) this lets representation formulas proved for `t ≥ 0` (for instance by
Hadamard's descent from Poisson's formula, which is a `t > 0` statement) be transported to
negative times.

## Main declarations

* `Wave.IsSolutionWaveIVP1D.timeReversal` — time reversal of a classical solution;
* `Wave.dAlembert_neg_time` — `dAlembert c φ (−ψ) x (−t) = dAlembert c φ ψ x t`.
-/

open MeasureTheory intervalIntegral

namespace Wave

/-- **Time reversal.** If `u` solves `u_tt = c² u_xx`, `u(·,0) = φ`, `u_t(·,0) = ψ` on `ℝ × ℝ`,
then `v(x,t) = u(x,−t)` solves the same equation with data `v(·,0) = φ`, `v_t(·,0) = −ψ`. -/
theorem IsSolutionWaveIVP1D.timeReversal {c : ℝ} {φ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSolutionWaveIVP1D c φ ψ u) :
    IsSolutionWaveIVP1D c φ (fun x => -ψ x) (fun x t => u x (-t)) where
  contDiff := by
    have h : Function.uncurry (fun x t => u x (-t)) =
        Function.uncurry u ∘ (fun p : ℝ × ℝ => (p.1, -p.2)) := rfl
    rw [h]
    exact hu.contDiff.comp (contDiff_fst.prodMk contDiff_snd.neg)
  waveEq := by
    intro x t
    have hd : deriv (fun τ => u x (-τ)) = fun τ => -deriv (u x) (-τ) :=
      funext fun τ => deriv_comp_neg (u x) τ
    show deriv (deriv fun τ => u x (-τ)) t = c ^ 2 * deriv (deriv fun ξ => u ξ (-t)) x
    have h2 : deriv (fun τ => -deriv (u x) (-τ)) t = -deriv (fun τ => deriv (u x) (-τ)) t :=
      deriv.neg
    rw [hd, h2, deriv_comp_neg (deriv (u x)) t, neg_neg]
    exact hu.waveEq x (-t)
  initPos := fun x => by simpa using hu.initPos x
  initVel := fun x => by
    show deriv (fun τ => u x (-τ)) 0 = -ψ x
    rw [deriv_comp_neg (u x) 0, neg_zero, hu.initVel x]

/-- The d'Alembert expression is compatible with time reversal:
`dAlembert c φ (−ψ) x (−t) = dAlembert c φ ψ x t`. -/
theorem dAlembert_neg_time (c : ℝ) (φ ψ : ℝ → ℝ) (x t : ℝ) :
    dAlembert c φ (fun s => -ψ s) x (-t) = dAlembert c φ ψ x t := by
  unfold dAlembert
  have h1 : x + c * -t = x - c * t := by ring
  have h2 : x - c * -t = x + c * t := by ring
  rw [h1, h2, intervalIntegral.integral_neg, intervalIntegral.integral_symm, neg_neg, add_comm (φ (x - c * t))]

end Wave
