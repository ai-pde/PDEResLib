import Mathlib
import PDEResearchLib.Toolkit.ODE.Library.CaratheodoryConstruction
import PDEResearchLib.Toolkit.ODE.FlowDifferentiability.Library.FlowDifferentiability
import PDEResearchLib.Toolkit.ODE.Library.LinearODE
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.FourierSeriesReal
import PDEResearchLib.Toolkit.Calculus.QuotientBlowup.Library.QuotientBlowup

/-!
# ODE tools: constancy on intervals, Carathéodory and Peano existence, gluing, `C¹` uniqueness

* `Library.ODE.eq_of_hasDerivAt_zero_ordConnected` — zero derivative on an interval of any kind
  forces constancy; `Library.ODE.eq_of_hasDerivAt_zero_Icc` — the same on `[a, b]` with the
  derivative known only on `(a, b)`;
* `Library.ODE.eq_zero_of_le_const_mul_integral` — the homogeneous integral Grönwall inequality
  `0 ≤ φ ≤ M ∫₀ᵗ φ` on `[0, T]` forces `φ ≡ 0`;
* `Library.RealAnalytic.analyticAt_of_hasDerivAt_analyticAt` — a function with an analytic
  derivative (a primitive of an analytic function) is analytic;
  `Library.ODE.analyticAt_of_hasDerivAt_comp` — the ODE case of Cauchy–Kovalevskaya: a solution
  of `u' = f(u)` with `f` real analytic at `u(t₀)` is real analytic at `t₀`;
* `Library.ODE.caratheodory_existence` — Carathéodory's local existence theorem;
* `Library.ODE.exists_solution_Icc_of_bounded` — Peano existence on a prescribed interval for a
  bounded continuous field;
* `Library.ODE.glue_Icc` — gluing solutions on adjacent closed intervals;
* `Library.ODE.eqOn_Icc_of_contDiff_two_sided` — two-sided uniqueness for a `C¹` autonomous field;
* `Library.ODE.eq_of_contDiff_global` — two global solutions of `x' = f(x)` (`f ∈ C¹`) agreeing
  at one time coincide;
* `Library.ODE.mem_Ioo_of_global`, `Library.ODE.connection_of_global_neg` — a global scalar
  solution starting between two equilibria stays there, and (phase-line principle) decreases
  strictly from the upper to the lower one when `F < 0` between them;
* `Library.ODE.one_sub_mul_pos_and_eq_of_hasDerivAt_sq` — a solution of `U' = U²` on `[[0, x]]`
  (either sign of `x`) has `1 − x U(0) > 0` and is `U(0)/(1 − x U(0))`;
* `Library.ODE.eq_zero_of_hasDerivAt_mul_of_continuous` — uniqueness for `Y' = λ(s) Y` on `ℝ`
  with a merely continuous coefficient; `eq_zero_of_hasDerivAt_mul_of_continuousOn` — the same
  on an interval of any kind;
* `Library.ODE.exists_localFlow_contDiffAt` — a `C¹` field has a local flow that is `C¹` in
  (initial point, time) (construction in `Library.ODE.FlowDifferentiability`, L38).
* `Library.ODE.eq_linear_Icc`, `Library.ODE.eq_hyperbolic_Icc` — the general solutions
  `A + Bx` of `X'' = 0` and `A cosh γx + B sinh γx` of `X'' = γ²X` on `(0, L)`, with `X`
  continuous on `[0, L]`.
* `Library.ODE.eq_trig_Icc` — the general solution `A cos βx + B sin βx` of `X'' = −β²X` on
  `(0, L)`, with `X` continuous on `[0, L]`.
* the Dirichlet eigenproblem `X'' + λX = 0`, `X(0) = X(L) = 0` in classical form
  (`Library.ODE.IsDirichletIntervalEigenfunction`): the sine eigenfunctions
  (`sin_isDirichletIntervalEigenfunction`), positivity of the eigenvalues
  (`IsDirichletIntervalEigenfunction.pos`) and the classification `λ = (kπ/L)²`,
  `X = B sin(kπx/L)` (`IsDirichletIntervalEigenfunction.eq_sin`).
* `Library.ODE.eq_of_hasDerivAt_oscillator` — uniqueness for the forced oscillator
  `X'' = −β²X + f` on `ℝ` with arbitrary forcing.
* `Library.ODE.exists_classical_local_solution_of_continuous` — Peano local existence for a
  continuous autonomous field on a finite-dimensional space;
* global existence: `exists_forall_hasDerivWithinAt_Ici_of_forall_Icc` (patching solutions on
  every `[t₀, T]` into one on `[t₀, ∞)`), `exists_forall_hasDerivAt_of_forward_backward` (gluing a
  forward solution of `F` and one of `−F` into a global solution),
  `exists_forall_hasDerivAt_of_lipschitzWith` (globally Lipschitz fields),
  `exists_forall_hasDerivWithinAt_Ici_of_contDiff_of_bound`,
  `exists_forall_hasDerivAt_of_contDiff_of_bound` (`C¹` fields under an a priori bound);
* `Library.ODE.periodic_of_eq` — a global solution of a `C¹` autonomous field taking the same value
  twice is periodic;
* scalar autonomous equations: `ne_of_contDiff_of_eq_zero` (an equilibrium is never reached),
  `strictAnti_sq_of_dissipative`, `eq_zero_of_periodic_of_dissipative`,
  `exists_forall_le_of_periodic` (a continuous periodic function attains its maximum),
  `eq_const_of_periodic_scalar` (no nonconstant periodic solutions).
* `Library.ODE.le_of_tendsto_norm_atTop` — blow-up of an explicit forward solution bounds the
  lifespan of every solution with the same initial value (maximal existence time);
* the separable quadratic equation `x' = g(t) x²` with separated solution `x₀ / (1 − x₀ G(t))`,
  `G' = g`: `div_one_sub_mul_of_eq_zero`, `hasDerivAt_div_one_sub_mul_of_hasDerivAt`,
  `tendsto_abs_div_one_sub_mul_atTop` (blow-up at a zero of the denominator),
  `isLocallyLipschitzField_mul_sq`;
* `Library.ODE.nonneg_of_abs_deriv_le_mul_abs_self_on_nonpos` — the scalar no-crossing lemma;
* phase rotations `f' = i r f`: `hasDerivAt_norm_sq_zero`; the phase `e^{ic log t}`
  (`hasDerivAt_cexp_I_mul_log`, `norm_cexp_I_mul_log`, `cexp_I_mul_log_eq_cpow`) and the solutions
  of `f' = i c t⁻¹ f` on `[a, ∞)` (`eq_cexp_I_mul_log_of_hasDerivAt_inv_mul`).
* scalar autonomous equations `y' = F(y)` on `ℝ`: limits at `±∞` are equilibria
  (`equilibrium_atTop`, `equilibrium_atBot`), the quadrature `∫ dη/F(η)` (`hasDerivAt_integral_inv`,
  `integral_inv_surjOn`), heteroclinic connections (`exists_connection_of_contDiff_neg`) and the
  travel-time formula (`integral_image_eq_of_comp_mul_deriv_eq_const`).
* locally Lipschitz time-dependent fields `x' = F(t, x)` on a Banach space
  (`Library.ODE.IsLocallyLipschitzField`): forward uniqueness (`eqOn_Ico_of_forward`), local
  existence with a uniform step (`exists_uniform_local_solution`) and the continuation criterion
  (`exists_extension_of_mem_compact`).
* blow-up of `u = u_* + c ∫₀ᵗ u³` (`u' = cu³`, `c > 0`): solutions on `[0,T]` force
  `T < 1/(2cu_*²)` (`Library.VolterraCubic.lt_of_solution_cubic`), and the explicit solution
  `u_*/√(1 − 2cu_*²t)` exists for such `T` (`Library.VolterraCubic.solution_cubic_of_lt`).

Adapted from the reference snapshot `PDE/Methods/ODEMethods/` (`ScalarAutonomousPhaseLine`,
`CaratheodoryExistence`, `PeanoFunnel`, `ContinuationCriterion`, `LocallyLipschitzUniqueness`,
`ForwardLifespan`) and `PDE/Methods/FixedPoint/VolterraCubicContraction.lean` (blow-up).
-/

open Set Metric MeasureTheory Filter
open scoped Topology

namespace Library

/-! ## L19: ODE tools: constancy on intervals, Carathéodory existence, `C¹` uniqueness -/

namespace ODE

/-- **Gluing two solutions on adjacent closed intervals.** If `α` solves `x' = F(t, x)` on
`[a, b]` and `β` solves it on `[b, c]` (derivatives within the closed intervals) with
`α b = β b`, then the concatenation `γ` (`= α` on `[a, b]`, `= β` on `[b, c]`) solves it on
`[a, c]`.

Reuse rationale: the elementary step of every continuation argument for ODEs (maximal
solutions, escape of characteristics from compact sets); Mathlib has no closed-interval gluing
lemma for `HasDerivWithinAt` solutions.
Source: `PDE/Methods/ODEMethods/ContinuationCriterion.lean` (`ODEContinuation.glue_Icc`).
[uses: ] -/
theorem glue_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E → E}
    {α β : ℝ → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (F t (α t)) (Icc a b) t)
    (hβ : ∀ t ∈ Icc b c, HasDerivWithinAt β (F t (β t)) (Icc b c) t) (hαβ : α b = β b) :
    ∃ γ : ℝ → E, EqOn γ α (Icc a b) ∧ EqOn γ β (Icc b c) ∧
      ∀ t ∈ Icc a c, HasDerivWithinAt γ (F t (γ t)) (Icc a c) t := by
  set γ : ℝ → E := fun t => if t ≤ b then α t else β t with hγ
  have hγα : EqOn γ α (Icc a b) := fun t ht => by simp [hγ, ht.2]
  have hγβ : EqOn γ β (Icc b c) := by
    intro t ht
    by_cases h : t ≤ b
    · have : t = b := le_antisymm h ht.1
      subst this
      simp [hγ, hαβ]
    · simp [hγ, h]
  refine ⟨γ, hγα, hγβ, fun t ht => ?_⟩
  rcases lt_trichotomy t b with htb | htb | htb
  · have hmem : Icc a b ∈ 𝓝[Icc a c] t := by
      refine mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, htb, ?_⟩
      rintro s ⟨hs1, hs2⟩
      exact ⟨hs2.1, hs1.le⟩
    have h1 : HasDerivWithinAt α (F t (α t)) (Icc a c) t :=
      (hα t ⟨ht.1, htb.le⟩).mono_of_mem_nhdsWithin hmem
    have hev : γ =ᶠ[𝓝[Icc a c] t] α := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htb)] with s hs
      simp [hγ, (mem_Iio.1 hs).le]
    have hγt : γ t = α t := by simp [hγ, htb.le]
    rw [hγt]
    exact h1.congr_of_eventuallyEq hev hγt
  · subst htb
    have h1 : HasDerivWithinAt γ (F t (γ t)) (Icc a t) t := by
      have := (hα t ⟨hab, le_rfl⟩).congr hγα (hγα ⟨hab, le_rfl⟩)
      rwa [hγα ⟨hab, le_rfl⟩]
    have h2 : HasDerivWithinAt γ (F t (γ t)) (Icc t c) t := by
      have := (hβ t ⟨le_rfl, hbc⟩).congr hγβ (hγβ ⟨le_rfl, hbc⟩)
      rwa [hγβ ⟨le_rfl, hbc⟩]
    have := h1.union h2
    rwa [Icc_union_Icc_eq_Icc hab hbc] at this
  · have hmem : Icc b c ∈ 𝓝[Icc a c] t := by
      refine mem_nhdsWithin.2 ⟨Ioi b, isOpen_Ioi, htb, ?_⟩
      rintro s ⟨hs1, hs2⟩
      exact ⟨(mem_Ioi.1 hs1).le, hs2.2⟩
    have h1 : HasDerivWithinAt β (F t (β t)) (Icc a c) t :=
      (hβ t ⟨htb.le, ht.2⟩).mono_of_mem_nhdsWithin hmem
    have hev : γ =ᶠ[𝓝[Icc a c] t] β := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htb)] with s hs
      simp [hγ, not_le.2 (mem_Ioi.1 hs)]
    have hγt : γ t = β t := by simp [hγ, not_le.2 htb]
    rw [hγt]
    exact h1.congr_of_eventuallyEq hev hγt

/-- [tbnode: ref:58b0e41e48b7941c70e95aae] **Two-sided uniqueness for a `C¹` autonomous field.**
Let `E` be a proper real normed space, `f : E → E` of class `C¹`, `t₀ ∈ (a, b)`. If `x, y` are
continuous on `[a, b]`, solve `x' = f(x)`, `y' = f(y)` on `(a, b)` and agree at `t₀`, then they
agree on `[a, b]`.
Source: `PDE/Methods/ODEMethods/LocallyLipschitzUniqueness.lean` lines 61–70. [uses: ] -/
theorem eqOn_Icc_of_contDiff_two_sided {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : E → E} (hf : ContDiff ℝ 1 f) {x y : ℝ → E} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (hx : ContinuousOn x (Icc a b))
    (hx' : ∀ t ∈ Ioo a b, HasDerivAt x (f (x t)) t) (hy : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (f (y t)) t) (hxy : x t₀ = y t₀) :
    EqOn x y (Icc a b) := by
  obtain ⟨R₁, hR₁⟩ := (isBounded_iff_subset_closedBall (0 : E)).1
    (isCompact_Icc.image_of_continuousOn hx).isBounded
  obtain ⟨R₂, hR₂⟩ := (isBounded_iff_subset_closedBall (0 : E)).1
    (isCompact_Icc.image_of_continuousOn hy).isBounded
  have hR : ∀ t ∈ Icc a b, x t ∈ closedBall 0 (max R₁ R₂) ∧ y t ∈ closedBall 0 (max R₁ R₂) :=
    fun t ht => ⟨closedBall_subset_closedBall (le_max_left _ _) (hR₁ ⟨t, ht, rfl⟩),
      closedBall_subset_closedBall (le_max_right _ _) (hR₂ ⟨t, ht, rfl⟩)⟩
  obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : E) (max R₁ R₂)) (isCompact_closedBall 0 (max R₁ R₂))
  exact ODE_solution_unique_of_mem_Icc (v := fun _ => f) (s := fun _ => closedBall 0 (max R₁ R₂))
    (fun _ _ => hK) ht₀ hx hx' (fun t ht => (hR t (Ioo_subset_Icc_self ht)).1) hy hy'
    (fun t ht => (hR t (Ioo_subset_Icc_self ht)).2) hxy

/-- [tbnode: ref:3718385b4252244f8bf0de2e] **Uniqueness of global solutions for a `C¹` field.**
Let `E` be a proper real normed space and `f : E → E` of class `C¹`. If `x, y : ℝ → E` satisfy
`x' = f(x)`, `y' = f(y)` at every time and agree at one time `t₀`, then `x = y`.

Source: `PDE/Methods/ODEMethods/LocallyLipschitzUniqueness.lean` lines 83–94.
[uses: ODE.eqOn_Icc_of_contDiff_two_sided] -/
theorem eq_of_contDiff_global {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : E → E} (hf : ContDiff ℝ 1 f) {x y : ℝ → E}
    (hx : ∀ t, HasDerivAt x (f (x t)) t) (hy : ∀ t, HasDerivAt y (f (y t)) t) {t₀ : ℝ}
    (hxy : x t₀ = y t₀) : x = y := by
  funext t
  have hxc : ContinuousOn x (Icc (min t₀ t - 1) (max t₀ t + 1)) :=
    fun s _ => (hx s).continuousAt.continuousWithinAt
  have hyc : ContinuousOn y (Icc (min t₀ t - 1) (max t₀ t + 1)) :=
    fun s _ => (hy s).continuousAt.continuousWithinAt
  have ht₀ : t₀ ∈ Ioo (min t₀ t - 1) (max t₀ t + 1) :=
    ⟨by linarith [min_le_left t₀ t], by linarith [le_max_left t₀ t]⟩
  exact eqOn_Icc_of_contDiff_two_sided hf ht₀ hxc (fun s _ => hx s) hyc (fun s _ => hy s) hxy
    ⟨by linarith [min_le_right t₀ t], by linarith [le_max_right t₀ t]⟩


/-! ### Scalar autonomous equations: equilibria, quadratures, heteroclinic connections, travel time -/

open Topology

end ODE

section
open Set

namespace ODE

end ODE

end

end Library

/-! ### Constancy on a closed half-line; the matrix–vector product rule

Adapted from the reference snapshot `PDE/Methods/ODEMethods/GronwallInequalities.lean` and
`PDE/Methods/ODEMethods/LinearPeriodicFundamentalMatrix.lean`. -/

namespace Library

namespace ODE

open Set Matrix

end ODE

end Library

namespace Library

open Set

namespace ODE

end ODE

end Library

section

namespace Library

namespace ODE

open Set

variable {X X' : ℝ → ℝ} {L : ℝ}

end ODE

end Library

end

namespace Library

section
open scoped ContDiff

namespace ODE

end ODE

end

end Library

/-! ### Locally Lipschitz time-dependent fields: uniform local existence, forward uniqueness,
the continuation criterion -/

namespace Library

open scoped NNReal

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Locally Lipschitz time-dependent field from time `t₀` on**: `t ↦ F t x` is continuous on
`[t₀, ∞)` for every `x`, and for every radius `R` and horizon `T` there is one constant `K` with
`F t` `K`-Lipschitz on `closedBall 0 R` for all `t ∈ [t₀, T]`.
Encoding: a `Prop`-structure of exactly the two ambient facts a caller holds (no data, entered
with `⟨hcont, hlip⟩`); it is the hypothesis of the Picard–Lindelöf/continuation theorems below.
Forward-in-time (`t ≥ t₀`) so that half-line Cauchy problems need no regularity for `t < t₀`;
fields defined for all times satisfy it for every `t₀` (backward problems by time reversal
`t ↦ 2t₀ − t`). Balls are centred at `0`; any bounded set lies in such a ball.
Source: `PDE/Methods/ODEMethods/ContinuationCriterion.lean` lines 47–52
(`ODEContinuation.IsLocallyLipschitzField`). -/
structure IsLocallyLipschitzField (F : ℝ → E → E) (t₀ : ℝ) : Prop where
  /-- For every `x : E`, `fun t => F t x` is continuous on `Ici t₀`. -/
  continuousOn : ∀ x : E, ContinuousOn (fun t => F t x) (Ici t₀)
  /-- For every `R T : ℝ`, there exists `K : ℝ≥0` such that for every `t ∈ Icc t₀ T`,
  `LipschitzOnWith K (F t) (closedBall 0 R)`. -/
  lipschitz : ∀ R T : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc t₀ T, LipschitzOnWith K (F t) (closedBall 0 R)

/-- [tbnode: ref:87de11f10e6af6e35e89a8aa] **Uniqueness of forward solutions**: for a locally
Lipschitz field `F` from `t₀` on, two forward solutions `x, y` of `x' = F t x` on `[t₀, S)`
(derivatives within `[t₀, ∞)`) with `x t₀ = y t₀` agree on `[t₀, S)`.
[uses: IsLocallyLipschitzField] -/
theorem eqOn_Ico_of_forward {F : ℝ → E → E} {t₀ : ℝ} (hF : IsLocallyLipschitzField F t₀)
    {x y : ℝ → E} {S : ℝ}
    (hx : ∀ t ∈ Ico t₀ S, HasDerivWithinAt x (F t (x t)) (Ici t₀) t)
    (hy : ∀ t ∈ Ico t₀ S, HasDerivWithinAt y (F t (y t)) (Ici t₀) t)
    (hxy : x t₀ = y t₀) : EqOn x y (Ico t₀ S) := by
  intro s hs
  have hcont : ∀ z : ℝ → E, (∀ t ∈ Ico t₀ S, HasDerivWithinAt z (F t (z t)) (Ici t₀) t) →
      ContinuousOn z (Icc t₀ s) := fun z hz t ht =>
    ((hz t ⟨ht.1, ht.2.trans_lt hs.2⟩).continuousWithinAt).mono fun _ hr => hr.1
  have hxc := hcont x hx
  have hyc := hcont y hy
  obtain ⟨R₁, hR₁⟩ := (isBounded_iff_subset_closedBall (0 : E)).1
    (isCompact_Icc.image_of_continuousOn hxc).isBounded
  obtain ⟨R₂, hR₂⟩ := (isBounded_iff_subset_closedBall (0 : E)).1
    (isCompact_Icc.image_of_continuousOn hyc).isBounded
  obtain ⟨K, hK⟩ := hF.lipschitz (max R₁ R₂) s
  have hsub : Ico t₀ s ⊆ Ico t₀ S := Ico_subset_Ico_right hs.2.le
  exact ODE_solution_unique_of_mem_Icc_right (v := F) (s := fun _ => closedBall 0 (max R₁ R₂))
    (fun t ht => hK t ⟨ht.1, ht.2.le⟩) hxc
    (fun t ht => (hx t (hsub ht)).mono (Ici_subset_Ici.2 ht.1))
    (fun t ht => closedBall_subset_closedBall (le_max_left _ _)
      (hR₁ ⟨t, Ico_subset_Icc_self ht, rfl⟩)) hyc
    (fun t ht => (hy t (hsub ht)).mono (Ici_subset_Ici.2 ht.1))
    (fun t ht => closedBall_subset_closedBall (le_max_right _ _)
      (hR₂ ⟨t, Ico_subset_Icc_self ht, rfl⟩)) hxy ⟨hs.1, le_rfl⟩

variable [CompleteSpace E]

end ODE

end Library

/-! ### Blow-up of `u = u_* + c ∫₀ᵗ u³` (i.e. `u' = cu³`): the lifespan bound and the explicit
solution -/

namespace Library

open Set MeasureTheory intervalIntegral Metric Filter Topology
open scoped NNReal Interval

namespace VolterraCubic

variable {T : ℝ}

end VolterraCubic

end Library

namespace Library

open Set Real Filter Topology

namespace ODE

/-- **Classical Dirichlet eigenfunction of `X'' + λX = 0` on `(0, L)`**: `X` is continuous on
`[0, L]`, differentiable on `(0, L)` with `(X')' = −λX` there (`X' = deriv X`),
`X(0) = X(L) = 0`, and `X` does not vanish identically on `[0, L]`.
Encoding: the derivative is Mathlib's `deriv X`, so callers supply no auxiliary derivative
function (the reference's `IsDirichletIntervalEigenpair L lam X X'` carries `X'` as extra data);
to use the Library's `eq_linear_Icc` / `eq_hyperbolic_Icc`, take `X' := deriv X`.  The ODE is
imposed only on the open interval, so values of `X` outside `[0, L]` are irrelevant.
Reference: `ODE1D.IsDirichletIntervalEigenpair`
(`PDE/Methods/ODEMethods/DirichletEigenproblemInterval1D.lean`). -/
structure IsDirichletIntervalEigenfunction (L lam : ℝ) (X : ℝ → ℝ) : Prop where
  /-- `X` is continuous on `Icc 0 L`. -/
  continuousOn : ContinuousOn X (Icc 0 L)
  /-- For every `x ∈ Ioo 0 L`, `X` is differentiable at `x`. -/
  differentiableAt : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ X x
  /-- For every `x ∈ Ioo 0 L`, the derivative of `deriv X` at `x` is `-lam * X x`. -/
  ode : ∀ x ∈ Ioo 0 L, HasDerivAt (deriv X) (-lam * X x) x
  /-- `X 0` vanishes. -/
  left : X 0 = 0
  /-- `X L` vanishes. -/
  right : X L = 0
  /-- There exists `x ∈ Icc 0 L` such that `X x` is nonzero. -/
  nontrivial : ∃ x ∈ Icc 0 L, X x ≠ 0

variable {L lam : ℝ} {X : ℝ → ℝ}

end ODE

end Library

namespace Library

namespace ODE

open Set Filter Topology

end ODE

end Library

section

namespace Library

open Filter Topology

namespace RealAnalytic

end RealAnalytic

namespace ODE

open Set Filter Topology

end ODE

end Library

end

namespace Library

section
open Set

namespace ODE

end ODE

end

end Library

namespace Library

section
open Set Filter Topology

namespace ODE

end ODE

end

end Library

namespace Library

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution

namespace ODE

end ODE

end Library

open Set Filter Topology Metric
open scoped NNReal

namespace Library

/-! ### Peano existence, global existence by continuation and time reversal, periodicity -/

namespace ODE

/-- **From solutions on every `[t₀, T]` to a solution on `[t₀, ∞)`.** For a locally Lipschitz
field `F` from `t₀` on, if for every horizon `T ≥ t₀` the problem `x' = F t x`, `x t₀ = x₀` has
a solution on `[t₀, T]` (derivatives within `[t₀, T]`), then it has one on `[t₀, ∞)`
(derivatives within `Ici t₀`): the pieces agree by forward uniqueness and patch together.

Reuse rationale: the patching step of every global-existence argument (Lipschitz fields, a
priori bounds, energy estimates) for the forward Picard–Lindelöf apparatus of L19; Mathlib has
only local existence on compact intervals.
Source: `PDE/Methods/ODEMethods/ContinuationCriterion.lean`
(`exists_forall_hasDerivWithinAt_Ici_of_bound`, patching part).
[uses: Library.ODE.eqOn_Ico_of_forward, Library.ODE.IsLocallyLipschitzField] -/
theorem exists_forall_hasDerivWithinAt_Ici_of_forall_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → E → E} {t₀ : ℝ} (hF : IsLocallyLipschitzField F t₀) {x₀ : E}
    (hsol : ∀ T, t₀ ≤ T → ∃ x : ℝ → E, x t₀ = x₀ ∧
      ∀ t ∈ Icc t₀ T, HasDerivWithinAt x (F t (x t)) (Icc t₀ T) t) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt x (F t (x t)) (Ici t₀) t := by
  choose! x hx0 hx using hsol
  have hnhds : ∀ {T r : ℝ}, r ∈ Ico t₀ T → Icc t₀ T ∈ 𝓝[Ici t₀] r := fun {T r} hr =>
    mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, hr.2, fun s hs => ⟨hs.2, hs.1.le⟩⟩
  have hfw : ∀ T, t₀ ≤ T → ∀ r ∈ Ico t₀ T, HasDerivWithinAt (x T) (F r (x T r)) (Ici t₀) r :=
    fun T hT r hr => (hx T hT r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin (hnhds hr)
  have hcompat : ∀ T₁ T₂, t₀ ≤ T₁ → T₁ ≤ T₂ → EqOn (x T₁) (x T₂) (Ico t₀ T₁) :=
    fun T₁ T₂ h1 h12 => eqOn_Ico_of_forward hF (hfw T₁ h1)
      (fun r hr => hfw T₂ (h1.trans h12) r ⟨hr.1, hr.2.trans_le h12⟩)
      ((hx0 T₁ h1).trans (hx0 T₂ (h1.trans h12)).symm)
  refine ⟨fun t => x (t + 1) t, hx0 (t₀ + 1) (by linarith), fun t ht => ?_⟩
  have ht' : t₀ ≤ t := ht
  have h1 := hfw (t + 2) (by linarith) t ⟨ht', by linarith⟩
  have hev : (fun s => x (s + 1) s) =ᶠ[𝓝[Ici t₀] t] x (t + 2) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : t < t + 1)),
      self_mem_nhdsWithin] with s hs1 hs2
    have hs2' : t₀ ≤ s := hs2
    exact hcompat (s + 1) (t + 2) (by linarith) (by linarith [mem_Iio.1 hs1])
      ⟨hs2', by linarith⟩
  have hteq : x (t + 1) t = x (t + 2) t :=
    hcompat (t + 1) (t + 2) (by linarith) (by linarith) ⟨ht', by linarith⟩
  show HasDerivWithinAt (fun s => x (s + 1) s) (F t (x (t + 1) t)) (Ici t₀) t
  rw [hteq]
  exact h1.congr_of_eventuallyEq hev hteq

/-- **Gluing a forward and a backward solution into a global one.** If `β` solves `x' = F(x)` on
`[t₀, ∞)` and `γ` solves the time-reversed equation `y' = −F(y)` on `[−t₀, ∞)` (derivatives
within the half-lines), both starting at `x₀`, then `t ↦ β t` (`t ≥ t₀`), `t ↦ γ (−t)`
(`t ≤ t₀`) is a solution of `x' = F(x)` on all of `ℝ` with a two-sided derivative everywhere.

Reuse rationale: global two-sided existence is always obtained from two forward existence
results by time reversal; this is the gluing step (also the bridge from forward trajectories
of `F` and `−F` to global solutions in phase-portrait arguments).
Source: `PDE/Methods/ODEMethods/LipschitzGlobalExistenceTwoSided.lean` lines 30–90 and
`ConservativePotential.lean` (`ODEContinuation.exists_forall_hasDerivAt_of_forward_backward`).
[uses: ] -/
theorem exists_forall_hasDerivAt_of_forward_backward {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {t₀ : ℝ} {x₀ : E} {β γ : ℝ → E} (hβ0 : β t₀ = x₀)
    (hβ : ∀ t ∈ Ici t₀, HasDerivWithinAt β (F (β t)) (Ici t₀) t) (hγ0 : γ (-t₀) = x₀)
    (hγ : ∀ t ∈ Ici (-t₀), HasDerivWithinAt γ (-F (γ t)) (Ici (-t₀)) t) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t, HasDerivAt x (F (x t)) t := by
  set α : ℝ → E := fun t => if t₀ ≤ t then β t else γ (-t) with hα
  have hαβ : ∀ t, t₀ ≤ t → α t = β t := fun t ht => by simp [hα, ht]
  have hαγ : ∀ t, t ≤ t₀ → α t = γ (-t) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [hα, hβ0, hγ0]
    · simp [hα, not_le.mpr hlt]
  refine ⟨α, by simp [hα, hβ0], fun t => ?_⟩
  have hleft : ∀ t, t ≤ t₀ → HasDerivWithinAt (fun s => γ (-s)) (F (γ (-t))) (Iic t₀) t := by
    intro t ht
    have hneg : HasDerivWithinAt (fun s : ℝ => -s) (-1 : ℝ) (Iic t₀) t :=
      (hasDerivAt_neg t).hasDerivWithinAt
    have hmaps : MapsTo (fun s : ℝ => -s) (Iic t₀) (Ici (-t₀)) := fun s hs => by
      simp only [mem_Iic] at hs; simp only [mem_Ici]; linarith
    have hg : HasDerivWithinAt γ (-F (γ (-t))) (Ici (-t₀)) (-t) :=
      hγ (-t) (by simp only [mem_Ici]; linarith)
    have h := hg.scomp t hneg hmaps
    have heq : (-1 : ℝ) • (-F (γ (-t))) = F (γ (-t)) := by simp
    rw [heq] at h
    exact h
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have h := (hleft t hlt.le).hasDerivAt (Iic_mem_nhds hlt)
    have hev : (fun s => γ (-s)) =ᶠ[𝓝 t] α := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact (hαγ s (le_of_lt hs)).symm
    rw [hαγ t hlt.le]
    exact h.congr_of_eventuallyEq hev.symm
  · have hR : HasDerivWithinAt α (F (α t)) (Ici t) t := by
      have h := hβ t (mem_Ici.mpr le_rfl)
      rw [← hαβ t le_rfl] at h
      exact h.congr (fun s hs => hαβ s hs) (hαβ t le_rfl)
    have hL : HasDerivWithinAt α (F (α t)) (Iic t) t := by
      have h := hleft t le_rfl
      rw [← hαγ t le_rfl] at h
      exact h.congr (fun s hs => hαγ s hs) (hαγ t le_rfl)
    have h := hL.union hR
    rw [Iic_union_Ici] at h
    exact h.hasDerivAt univ_mem
  · have h := (hβ t (le_of_lt hgt)).hasDerivAt (Ici_mem_nhds hgt)
    have hev : β =ᶠ[𝓝 t] α := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact (hαβ s (le_of_lt hs)).symm
    rw [hαβ t hgt.le]
    exact h.congr_of_eventuallyEq hev.symm

/-- **Global two-sided existence for a globally Lipschitz autonomous field.** Let `E` be a real
Banach space and `f : E → E` `K`-Lipschitz. Then for every `t₀` and `x₀` there is a solution
`x : ℝ → E` of `x' = f(x)`, `x t₀ = x₀`, differentiable at every `t ∈ ℝ`.

Reuse rationale: Mathlib has only local Picard–Lindelöf; global existence for Lipschitz fields
(pendulum, linear and bounded-gradient fields, forward trajectories through every phase-plane
point) is the standard entrance to every phase-portrait argument, and unlike
`Library.ODE.exists_isODEFlow_of_bounded` it needs no bound on `f`.

Source: `PDE/Methods/ODEMethods/LipschitzGlobalExistenceTwoSided.lean` lines 30–36
(`ODE.exists_forall_hasDerivAt_of_lipschitzWith`) and `LipschitzGlobalExistence.lean`.
[uses: Library.ODE.glue_Icc, Library.ODE.IsLocallyLipschitzField,
exists_forall_hasDerivWithinAt_Ici_of_forall_Icc, exists_forall_hasDerivAt_of_forward_backward] -/
theorem exists_forall_hasDerivAt_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x₀ : E) (t₀ : ℝ) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t, HasDerivAt x (f (x t)) t := by
  -- a uniform local step of length `1 / (2K + 2)` (Picard–Lindelöf on a ball of radius
  -- `‖g y₀‖ + 1`), for every `K`-Lipschitz field `g`
  have hstep : ∀ g : E → E, LipschitzWith K g → ∀ (y₀ : E) (s : ℝ), ∃ α : ℝ → E, α s = y₀ ∧
      ∀ t ∈ Icc s (s + 1 / (2 * K + 2)),
        HasDerivWithinAt α (g (α t)) (Icc s (s + 1 / (2 * K + 2))) t := by
    intro g hg y₀ s
    set h : ℝ := 1 / (2 * K + 2) with hh
    have hpos : 0 < h := by positivity
    set a : ℝ≥0 := ⟨‖g y₀‖ + 1, by positivity⟩ with ha
    set L : ℝ≥0 := ⟨‖g y₀‖ + K * (‖g y₀‖ + 1), by positivity⟩ with hL
    have hb : ∀ x ∈ closedBall y₀ a, ‖g x‖ ≤ L := by
      intro x hx
      rw [mem_closedBall, dist_eq_norm] at hx
      have h1 : ‖g x - g y₀‖ ≤ K * ‖x - y₀‖ := by
        have := hg.dist_le_mul x y₀
        rwa [dist_eq_norm, dist_eq_norm] at this
      have h2 : ‖g x‖ ≤ ‖g x - g y₀‖ + ‖g y₀‖ := norm_le_norm_sub_add _ _
      have h3 : (K : ℝ) * ‖x - y₀‖ ≤ K * (‖g y₀‖ + 1) :=
        mul_le_mul_of_nonneg_left hx K.coe_nonneg
      show ‖g x‖ ≤ ‖g y₀‖ + K * (‖g y₀‖ + 1)
      linarith
    have hm : (L : ℝ) * max (s + h - s) (s - s) ≤ (a : ℝ) - ((0 : ℝ≥0) : ℝ) := by
      have hL' : (L : ℝ) = ‖g y₀‖ + K * (‖g y₀‖ + 1) := rfl
      have ha' : (a : ℝ) = ‖g y₀‖ + 1 := rfl
      rw [hL', ha', add_sub_cancel_left, sub_self, NNReal.coe_zero, sub_zero,
        max_eq_left hpos.le, hh, mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (g y₀), K.coe_nonneg]
    have hPL : IsPicardLindelof (fun _ : ℝ => g) (tmin := s) (tmax := s + h)
        ⟨s, ⟨le_rfl, by linarith⟩⟩ y₀ a 0 L K :=
      IsPicardLindelof.of_time_independent hb hg.lipschitzOnWith hm
    obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, hα0, hα⟩
  -- solutions on every `[s₀, T]` by gluing finitely many steps
  have hIcc : ∀ g : E → E, LipschitzWith K g → ∀ (y₀ : E) (s₀ T : ℝ), s₀ ≤ T →
      ∃ α : ℝ → E, α s₀ = y₀ ∧
        ∀ t ∈ Icc s₀ T, HasDerivWithinAt α ((fun _ : ℝ => g) t (α t)) (Icc s₀ T) t := by
    intro g hg y₀ s₀ T _
    set h : ℝ := 1 / (2 * K + 2) with hh
    have hpos : 0 < h := by positivity
    have key : ∀ n : ℕ, ∃ α : ℝ → E, α s₀ = y₀ ∧ ∀ t ∈ Icc s₀ (s₀ + ((n : ℝ) + 1) * h),
        HasDerivWithinAt α (g (α t)) (Icc s₀ (s₀ + ((n : ℝ) + 1) * h)) t := by
      intro n
      induction n with
      | zero =>
        obtain ⟨α, hα0, hα⟩ := hstep g hg y₀ s₀
        have h0 : s₀ + (((0 : ℕ) : ℝ) + 1) * h = s₀ + h := by push_cast; ring
        refine ⟨α, hα0, ?_⟩
        rw [h0]
        exact hα
      | succ n ih =>
        obtain ⟨α, hα0, hα⟩ := ih
        set b : ℝ := s₀ + ((n : ℝ) + 1) * h with hb
        obtain ⟨β, hβ0, hβ⟩ := hstep g hg (α b) b
        have hab : s₀ ≤ b := by rw [hb]; nlinarith
        have hbc : b ≤ b + h := by linarith
        obtain ⟨γ, hγα, -, hγ⟩ := Library.ODE.glue_Icc (F := fun _ => g) hab hbc hα hβ hβ0.symm
        have hc : s₀ + (((n + 1 : ℕ) : ℝ) + 1) * h = b + h := by rw [hb]; push_cast; ring
        refine ⟨γ, ?_, ?_⟩
        · rw [hγα ⟨le_rfl, hab⟩, hα0]
        · rw [hc]; exact hγ
    set n : ℕ := ⌈(T - s₀) / h⌉₊ with hn
    have hT : T ≤ s₀ + ((n : ℝ) + 1) * h := by
      have h1 : (T - s₀) / h ≤ n := Nat.le_ceil _
      have h2 : T - s₀ ≤ n * h := by rwa [div_le_iff₀ hpos] at h1
      nlinarith
    obtain ⟨α, hα0, hα⟩ := key n
    exact ⟨α, hα0, fun t ht => (hα t (Icc_subset_Icc_right hT ht)).mono
      (Icc_subset_Icc_right hT)⟩
  have hLL : ∀ g : E → E, LipschitzWith K g → ∀ s₀ : ℝ,
      IsLocallyLipschitzField (fun _ : ℝ => g) s₀ := fun g hg _ =>
    ⟨fun _ => continuousOn_const, fun _ _ => ⟨K, fun _ _ => hg.lipschitzOnWith⟩⟩
  have hfneg : LipschitzWith K (fun x => -f x) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_neg_neg]
    exact hf.dist_le_mul x y
  obtain ⟨β, hβ0, hβ⟩ := exists_forall_hasDerivWithinAt_Ici_of_forall_Icc (hLL f hf t₀)
    (fun T hT => hIcc f hf x₀ t₀ T hT)
  obtain ⟨γ, hγ0, hγ⟩ := exists_forall_hasDerivWithinAt_Ici_of_forall_Icc
    (hLL (fun x => -f x) hfneg (-t₀)) (fun T hT => hIcc _ hfneg x₀ (-t₀) T hT)
  exact exists_forall_hasDerivAt_of_forward_backward hβ0 hβ hγ0 hγ

/-! ### Scalar autonomous equations: equilibria, dissipative fields, periodic solutions -/

end ODE

end Library

namespace Library

namespace ODE

open Set

end ODE

end Library

namespace Library

section
open Set Filter Topology

end

end Library

namespace Library

open Set

namespace ODE

end ODE

end Library

/-!
### Grönwall with a source term; the square-root energy inequality

* `Library.ODE.gronwall_of_hasDerivAt_le_add_Icc` — `E' ≤ C E + g` on `(0, T)` gives the
  variation-of-constants bound `E(t) ≤ e^{Ct} E(0) + ∫₀ᵗ e^{C(t−s)} g(s) ds` on `[0, T]`;
* `Library.ODE.sqrt_le_integral_of_hasDerivAt_le` — `E' ≤ 2√E g`, `E(0) = 0` give
  `√E(t) ≤ ∫₀ᵗ g` (the `√(E + ε)` argument of forced energy estimates).
Reference: `PDE/Methods/ODEMethods/SqrtEnergyInequality.lean`,
`PDE/Methods/ODEMethods/GronwallInequalities.lean`.
-/

namespace Library

section
open Set MeasureTheory intervalIntegral

namespace ODE

end ODE

end

end Library

/-!
# Eigenpairs of `−X'' = λX` on `(0, L)` with separated boundary conditions

`IsSeparatedEigenpair L α₀ β₀ α₁ β₁ λ X X'`: the classical eigenproblem

  `−X'' = λX` on `(0, L)`,   `α₀ X(0) + β₀ X'(0) = 0`,   `α₁ X(L) + β₁ X'(L) = 0`

(Dirichlet `β = 0`, Neumann `α = 0`, Robin otherwise), with the energy identity, the Neumann and
mixed Dirichlet–Neumann spectra, and positivity of the Robin spectrum.
Adapted from `PDE/Methods/ODEMethods/SeparatedEigenproblem1D.lean`,
`RobinRobinEigenproblemInterval1D.lean`, `RobinRobinEnergyIdentity.lean` and
`PDE/Basics/Wave/WaveMixedBCModes1D.lean`.
-/

namespace Library

open Set Real MeasureTheory intervalIntegral

namespace ODE

/-- **Classical eigenpair of `−X'' = λX` on `(0, L)` with separated boundary conditions**
`α₀ X(0) + β₀ X'(0) = 0`, `α₁ X(L) + β₁ X'(L) = 0`: `X' = dX/dx` and `(X')' = −λX` on `(0, L)`,
`X'(0)`, `X'(L)` are the one-sided derivatives of `X` at the endpoints, the boundary conditions
hold, and `X` is not identically zero on `[0, L]` (continuity of `X` on `[0, L]` follows from the
derivative fields).
Encoding: the interval-local form of the reference's `ODE1D.IsRobinRobinEigenpair` with general
separated coefficients (the reference's `SeparatedBC`, unbundled into four reals); the derivative
`X'` is explicit data because Neumann and Robin conditions need `X'` at the endpoints, where
Mathlib's `deriv` of a function known only on `[0, L]` is not meaningful. It covers the Neumann
(`0 1 0 1`), mixed Dirichlet–Neumann (`1 0 0 1`) and Robin–Robin (`1 (−a₁) 1 a₂`) problems. The
Library's `ODE.IsDirichletIntervalEigenfunction` (L19) is the Dirichlet case under weaker endpoint
regularity (continuity only), so it is kept separate.
Reference: `ODE1D.IsRobinRobinEigenpair`
(`PDE/Methods/ODEMethods/RobinRobinEigenproblemInterval1D.lean`, lines 45–53) and
`ODE1D.IsSeparatedEigenpair` (`PDE/Methods/ODEMethods/SeparatedEigenproblem1D.lean`, line 88). -/
structure IsSeparatedEigenpair (L α₀ β₀ α₁ β₁ lam : ℝ) (X X' : ℝ → ℝ) : Prop where
  /-- For every `x ∈ Ioo 0 L`, the derivative of `X` at `x` is `X' x`. -/
  hasDerivAt : ∀ x ∈ Ioo 0 L, HasDerivAt X (X' x) x
  /-- For every `x ∈ Ioo 0 L`, the derivative of `X'` at `x` is `-lam * X x`. -/
  ode : ∀ x ∈ Ioo 0 L, HasDerivAt X' (-lam * X x) x
  /-- The derivative of `X` within `Icc 0 L` at `0` is `X' 0`. -/
  hasDerivWithinAt_left : HasDerivWithinAt X (X' 0) (Icc 0 L) 0
  /-- The derivative of `X` within `Icc 0 L` at `L` is `X' L`. -/
  hasDerivWithinAt_right : HasDerivWithinAt X (X' L) (Icc 0 L) L
  /-- `α₀ * X 0 + β₀ * X' 0` vanishes. -/
  left : α₀ * X 0 + β₀ * X' 0 = 0
  /-- `α₁ * X L + β₁ * X' L` vanishes. -/
  right : α₁ * X L + β₁ * X' L = 0
  /-- There exists `x ∈ Icc 0 L` such that `X x` is nonzero. -/
  nontrivial : ∃ x ∈ Icc 0 L, X x ≠ 0

namespace IsSeparatedEigenpair

variable {L α₀ β₀ α₁ β₁ lam : ℝ} {X X' : ℝ → ℝ}

end IsSeparatedEigenpair

end ODE

end Library

namespace Library

open Set Real MeasureTheory intervalIntegral

namespace ODE

namespace IsSeparatedEigenpair

variable {L α₀ β₀ α₁ β₁ lam mu : ℝ} {X X' Y Y' : ℝ → ℝ}

end IsSeparatedEigenpair

end ODE

end Library

namespace Library

namespace ODE

open Set Filter Topology MeasureTheory Metric

/-! ### Absolutely continuous solutions; the global solution of `X'' = γ² X` -/

end ODE

end Library

/-! ### The orthonormal Neumann eigenfunctions are Neumann eigenpairs -/

namespace Library

open Real Set MeasureTheory intervalIntegral Filter Topology

namespace FourierSeries

end FourierSeries

end Library

/-! ### The Riccati equation `U' = U²`: explicit solution, forward uniqueness, no early blow-up -/

namespace Library

namespace ODE

open Set

end ODE

end Library

namespace Library

open Set Real MeasureTheory intervalIntegral

namespace ODE

namespace IsSeparatedEigenpair

variable {L lam : ℝ} {X X' : ℝ → ℝ}

end IsSeparatedEigenpair

end ODE

end Library

namespace Library

namespace ODE

open Set Filter Topology

end ODE

end Library

/-! ### Picard iteration, the quadratic-growth lifespan bound, decay through `‖x‖²` -/

section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Library

namespace ODE

section Picard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Picard

end ODE

end Library

end

namespace Library


open Set MeasureTheory intervalIntegral

namespace ODE

/-! ### Grönwall's inequality with a nonnegative forcing, product form -/

end ODE

end Library

section

open Set Filter Topology Metric
open scoped NNReal

namespace Library

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The logistic equation `σ' = kσ(1 − σ)` -/

end ODE

end Library

end

section

open Set Filter Topology

namespace Library

namespace ODE

/-! ### The logistic law: denominator, monotonicity, distance to the limit -/

end ODE

end Library

end

namespace Library

namespace ODE

open Real

/-! ### The forced harmonic oscillator `q'' + β² q = f(t)` -/

/-- **Classical solution of the forced harmonic oscillator IVP** `q'' + β² q = f(t)` on `ℝ`,
`q(0) = q₀`, `q'(0) = v₀`: `q ∈ C²(ℝ)` and the equation holds at every `t`.
The frequency `β` and the forcing `f` are plain parameters (the sinusoidally forced oscillator
`q'' + q + sin(ωt) = 0` is `β = 1`, `f = fun t => −sin(ωt)`; resonant responses
`a'' + ω²a = cos(ωt)` are `β = ω`); derivatives are two-sided `deriv`s of `q` itself.
Uniqueness: `IsForcedOscillatorSolution.eq`.
Reference: `ODE1D.IsSinForcedOscillatorDataSolution`
(`PDE/Methods/ODEMethods/SinusoidallyForcedOscillatorData.lean`, lines 44–46), generalized to
any `β` and `f` and to the `deriv` form. -/
structure IsForcedOscillatorSolution (β : ℝ) (f : ℝ → ℝ) (q₀ v₀ : ℝ) (q : ℝ → ℝ) : Prop where
  /-- The solution is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 q
  /-- The equation `q'' + β² q = f` holds at every time. -/
  ode : ∀ t, deriv (deriv q) t + β ^ 2 * q t = f t
  /-- Initial displacement `q(0) = q₀`. -/
  init : q 0 = q₀
  /-- Initial velocity `q'(0) = v₀`. -/
  initVel : deriv q 0 = v₀

end ODE

end Library

namespace Library

open Set Filter Topology MeasureTheory

/-! ### Duhamel's formula for the forced oscillator `q'' + ω²q = h` -/

namespace ODE

end ODE

end Library

section

open Set Filter Topology

namespace Library

namespace ODE

end ODE

end Library

end

section

open Set Filter Topology Metric
open scoped NNReal

namespace Library

namespace ODE

section Lifespan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Lifespan

/-! ### The separable quadratic equation `x' = g(t) x²` -/

/-! ### The scalar no-crossing lemma -/

/-! ### Phase-rotation equations `f' = i r f` and the phase `e^{ic log t}` -/

section PhaseRotation

open Complex

end PhaseRotation

end ODE

end Library

end

namespace Library

open MeasureTheory Set Filter Topology


namespace ODE

end ODE

end Library

namespace Library

namespace ODE

end ODE

end Library

namespace Library

namespace ODE

open Set

end ODE

end Library

/-! ### The cubic equation `U' = U³`: two-sided uniqueness

Adapted from the reference snapshot `PDE/Methods/ODEMethods/ScalarCubicIVP.lean`.
-/

open Set

namespace Library

namespace ODE

end ODE

end Library

namespace Library

open Set Filter Topology MeasureTheory Real

namespace ODE

/-! ### The Robin–Dirichlet and Dirichlet–Robin eigenproblems -/

/-! ### Duhamel's formula: the sine-subtraction form and large-time asymptotics -/

end ODE

end Library

namespace Library

open Set Filter Topology MeasureTheory Real

namespace ODE

/-! ### Separated boundary conditions: the symmetric boundary term -/

/-! ### The Dirichlet–Robin problem `X(0) = 0`, `X'(L) + bX(L) = 0` -/

/-! ### The Robin–Dirichlet problem `X'(0) + aX(0) = 0`, `X(L) = 0` -/

/-! ### The Robin–Robin problem `X(0) − a₁X'(0) = 0`, `X(L) + a₂X'(L) = 0` -/

end ODE

end Library

namespace Library

open Filter Topology

/-! ### The model blow-up `|c/(1 − tM)| → ∞` -/

end Library

namespace Library

namespace ODE

open Set

end ODE

end Library
