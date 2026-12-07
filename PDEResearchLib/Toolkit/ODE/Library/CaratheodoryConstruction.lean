import Mathlib

/-!
# The Carathéodory construction: Tonelli delayed approximations

Internal apparatus of `Library.ODE.caratheodory_existence` and
`Library.ODE.exists_solution_Icc_of_bounded` (in `Library.ODE.ODEMethods`); callers should use
those theorems rather than this construction.

Copied and adapted from the reference snapshot
`PDE/Methods/ODEMethods/CaratheodoryExistence.lean` (`ref:4258753bf9ef5c3182063437`; the whole
file is the proof of the headline theorem): the namespace `CaratheodoryFull` is renamed
`Library.ODE.Caratheodory`, `private` declarations are made public, and the headline theorem
itself is stated in `Library.ODE.ODEMethods`.

Reuse rationale: the setup `IsSetup` and its theorem `IsSetup.exists_solution` give Peano /
Carathéodory existence on a *prescribed* interval under a smallness condition, which is what
continuation arguments (uniform existence times, Peano on the whole interval for bounded fields)
need; the headline theorem only provides some small interval.
-/

open Set Filter Metric MeasureTheory BoundedContinuousFunction
open scoped Topology Interval

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Library

/-! ## L20: The Carathéodory construction (internal apparatus of the L19 existence theorems) -/

namespace ODE.Caratheodory

/-
== MODULE ==

Auxiliary real-valued functions for the Tonelli approximation scheme:

* `clampI t0 h` : the 1-Lipschitz retraction of `ℝ` onto `[t0 - h, t0 + h]`;
* `pull t0 δ`   : the 1-Lipschitz map moving a point towards `t0` by distance
  (at most) `δ`, stopping at `t0`;
* `delayedProj t0 h δ = pull t0 δ ∘ clampI t0 h` : the delayed projection used
  to define the delayed integral operator.
-/

section

section Lemmas

variable {t0 h δ t τ : ℝ}

end Lemmas

end

/-
== MODULE ==

The Carathéodory composition lemma: if `f t x` is (a.e.-strongly-)measurable in
`t` for each fixed `x` in a closed ball, and continuous in `x` on that ball for
a.e. `t`, then for every continuous `u` taking values in the ball, the map
`s ↦ f s (u s)` is a.e. strongly measurable.

The proof approximates `u` by the countably-valued functions
`s ↦ u (⌊s * (n + 1)⌋ / (n + 1))` and passes to the limit.
-/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

end

/-
== MODULE ==

The Tonelli approximation scheme for the Carathéodory existence theorem.

Given Carathéodory data `f` on `[t0 - h, t0 + h] × closedBall x0 b` with
`∫_{[t0-h,t0+h]} m ≤ b`, we construct for each `k` the delayed approximation
`tonelli k` solving
  `tonelli k t = x0 + ∫_{t0}^{ρ_k t} f (s, tonelli k s) ds`,
where `ρ_k` is the delayed projection with delay `h / (k + 1)`.
-/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The Carathéodory data on the interval `[t0 - h, t0 + h]`, together with the
smallness condition `∫ m ≤ b` making the closed ball invariant. -/
structure IsSetup (t0 h b : ℝ) (x0 : E) (f : ℝ → E → E) (m : ℝ → ℝ) : Prop where
  /-- `h` is positive. -/
  h_pos : 0 < h
  /-- `b` is nonnegative. -/
  b_nonneg : 0 ≤ b
  /-- For every `x ∈ closedBall x0 b`, `fun t => f t x` is almost everywhere strongly measurable
  with respect to `volume.restrict (Icc (t0 - h) (t0 + h))`. -/
  meas : ∀ x ∈ closedBall x0 b,
    AEStronglyMeasurable (fun t => f t x) (volume.restrict (Icc (t0 - h) (t0 + h)))
  /-- For almost every `t` with respect to `volume.restrict (Icc (t0 - h) (t0 + h))`, `f t` is
  continuous on `closedBall x0 b`. -/
  cont : ∀ᵐ t ∂volume.restrict (Icc (t0 - h) (t0 + h)),
    ContinuousOn (f t) (closedBall x0 b)
  /-- For every `s`, `m s` is nonnegative. -/
  m_nonneg : ∀ s, 0 ≤ m s
  /-- `m` is integrable on `Icc (t0 - h) (t0 + h)`. -/
  m_int : IntegrableOn m (Icc (t0 - h) (t0 + h))
  /-- For almost every `t` with respect to `volume.restrict (Icc (t0 - h) (t0 + h))`, for every `x
  ∈ closedBall x0 b`, the norm of `f t x` is bounded above by `m t`. -/
  bound : ∀ᵐ t ∂volume.restrict (Icc (t0 - h) (t0 + h)),
    ∀ x ∈ closedBall x0 b, ‖f t x‖ ≤ m t
  /-- `∫ s in Icc (t0 - h) (t0 + h), m s` is bounded above by `b`. -/
  small : ∫ s in Icc (t0 - h) (t0 + h), m s ≤ b

variable {t0 h b δ : ℝ} {x0 : E} {f : ℝ → E → E} {m : ℝ → ℝ}

namespace IsSetup

section Basic

variable (S : IsSetup t0 h b x0 f m)
include S

end Basic

end IsSetup

namespace IsSetup

section Prim

variable (S : IsSetup t0 h b x0 f m)
include S

end Prim

end IsSetup

namespace IsSetup

section Iterates

variable (S : IsSetup t0 h b x0 f m)
include S

end Iterates

end IsSetup

namespace IsSetup

section Tonelli

variable (S : IsSetup t0 h b x0 f m)
include S

end Tonelli

end IsSetup

end

/-
== MODULE ==

Extraction of a solution from the Tonelli approximations.

The approximations `tonelli k` are uniformly bounded (values in the closed
ball) and equicontinuous (their oscillation is controlled by increments of the
primitive of `m`). By Arzelà–Ascoli, a subsequence converges uniformly on
`[t0 - h, t0 + h]`; the delayed fixed-point identity passes to the limit by
dominated convergence, giving a solution of the integral equation.
-/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {t0 h b : ℝ} {x0 : E} {f : ℝ → E → E} {m : ℝ → ℝ}

namespace IsSetup

end IsSetup

end

/-
== MODULE ==

# The Carathéodory existence theorem

Let `f : [t0 - a, t0 + a] × closedBall x0 b → ℝ^n` satisfy

1. for every fixed `x` in the ball, `t ↦ f t x` is measurable;
2. for almost every fixed `t`, `x ↦ f t x` is continuous on the ball;
3. `‖f t x‖ ≤ m t` for a.e. `t` and every `x` in the ball, with `m` integrable.

Then there is `0 < h ≤ a` and an absolutely continuous
`x : [t0 - h, t0 + h] → ℝ^n` with `x t0 = x0`, satisfying the integral
equation `x t = x0 + ∫_{t0}^t f (s, x s) ds` (this is the absolute-continuity
statement) and hence `x' t = f t (x t)` for almost every `t`.

The solution is obtained as a uniform subsequential limit of the Tonelli
delayed approximations (`Caratheodory.Limit`); the almost-everywhere
derivative comes from the Lebesgue differentiation theorem applied
coordinatewise in a basis of `E`.
-/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {t0 h b : ℝ} {x0 : E} {f : ℝ → E → E} {m : ℝ → ℝ}

end

end ODE.Caratheodory

end Library
