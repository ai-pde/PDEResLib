import Mathlib
import PDEResLib.Toolkit.Calculus.Library.IntervalIntegrals
import PDEResLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResLib.Toolkit.PDE.ClassicalPDE.HamiltonJacobi.Library.ConvexDuality
import PDEResLib.Toolkit.Calculus.Library.RectangleIntegrals
import PDEResLib.Toolkit.Calculus.Library.InverseFunction
import PDEResLib.Toolkit.Calculus.Library.CompactSupport1D
import PDEResLib.Toolkit.Calculus.Library.OneSidedC1Extension
import PDEResLib.Toolkit.ODE.Library.ODEMethods

/-!
# Scalar conservation laws in one space dimension: weak and entropy solutions, shocks, rarefactions

The scalar conservation law `u_t + F(u)_x = 0` on `ℝ × (0, ∞)` (Evans §3.4).

## Encoding

* A solution is a curried function `u : ℝ → ℝ → ℝ`, `u x t` (space first, time second). Classical
  partial derivatives are the slice derivatives `u_t = deriv (fun τ => u x τ) t`,
  `u_x = deriv (fun ξ => u ξ t) x`, written inline (no wrapper `dt`/`dx` definitions), so callers
  meet Mathlib's `deriv`/`HasDerivAt` API directly.
* Test functions live on `ℝ × ℝ` with points `p = (x, t)`: `φ_x = fderiv ℝ φ p (1, 0)`,
  `φ_t = fderiv ℝ φ p (0, 1)` (the convention of `Library.Burgers`, L17).
* Entropy pairs are written as an explicit hypothesis `∀ v, HasDerivAt q (deriv Ψ v * deriv F v) v`
  (`q' = Ψ' F'`, entropy `Ψ`, entropy flux `q`), not a wrapper predicate. Shock speeds, the Lax
  condition `F'(u_R) < σ < F'(u_L)`, shock waves and the jump dissipation
  `q(u_R) − q(u_L) − σ (Ψ(u_R) − Ψ(u_L))` are likewise spelled out inline.

## Contents

* `riemannData`, `IsIntegralSolution`, `IsEntropySolution`, `OleinikCondition`,
  `IsPiecewiseEntropySolution` — the solution concepts;
* classical solutions of `uₜ + a(u)uₓ = 0` on a strip `ℝ × [0, T)`: `IsClassicalSolution`,
  `isClassicalSolution_of_closedStrip`, constancy along characteristics
  (`IsClassicalSolution.eq_along_characteristic`) and the oscillation bound `max f − min f ≤ L/T`
  for periodic Burgers data;
* the general law `[g(u)]_t + [f(u)]_x = 0`: `IsStrongSolution` (`C¹(ℝ × [0, ∞))`),
  `IsWeakSolution`, `isStrongSolution_iff_chainRule`, `IsStrongSolution.isWeakSolution`,
  `IsIntegralSolution.isWeakSolution`, `IsWeakSolution.interiorWeakIdentity`;
* shocks: Rankine–Hugoniot speed, the shock wave as an integral solution, Lax entropy condition and
  the sign of the entropy jump for convex fluxes;
* rarefactions: `IsFanProfile` (monotone generalized inverse of `F'`), `IsFanInverse`,
  `rarefactionProfile`; fan profiles give entropy-neutral integral solutions;
* Rankine–Hugoniot from the conservation of mass (`rankineHugoniot_of_hasDerivAt_integral`), the
  entropy inequality of a two-state shock, the jump dissipation of an entropy pair
  (`jumpDissipation_eq_integral`, `jumpDissipation_nonpos_of_convexOn`, `sign_jumpDissipation`,
  `lax_iff_jumpDissipation_neg`) and the entropy balance across one jump;
* piecewise smooth functions across a curve `x = γ(t)`: pieces `uL`, `uR` agreeing with `u` on the
  open sides and `C¹` up to the curve (`ContDiffOn ℝ 1 (Function.uncurry uL) {p | p ∈ V ∧ p.1 ≤ γ p.2}`);
  the interface formula `integral_interface_formula` and its consequences
  (`jump_nonpos_of_forall_integral_nonneg`, `oleinikCondition_of_forall_jumpDissipation_nonpos`,
  `lax_of_oleinikCondition`, `IsPiecewiseEntropySolution.entropy_inequality`);
* decay of spatial integrals from a distributional inequality
  (`integral_slice_le_of_forall_integral_nonneg`); Burgers' equation
  (`burgers_jump_identity`, `isIntegralSolution_threeShock`, `burgers_lax_iff`,
  `burgers_entropy_balance_of_hasDerivAt` for `u_t + u u_x = c`);
* the integral conservation law `(d/dt) ∫_α^β ρ dx = Q(α,t) − Q(β,t)` ⇔ `ρ_t + Q_x = 0`
  (`integral_law_iff_pde`) and the slice chain rule `deriv_const_mul_comp_slice`;
* concave traffic fluxes `IsTrafficFlux Q ρj ρm` (`exists_isTrafficFlux`, `strictAntiOn_deriv`,
  `isMaxOn`, `deriv_eq_zero_iff`, `zero_mem_fan`), fan inverses `IsTrafficFanInverse` on the
  decreasing fan `[Q'(ρj), Q'(0)]` (existence, monotonicity, continuity, `fanInverse_clamp_eq`), the
  red-light rarefaction (`rarefaction_classical_at`, `isIntegralSolution_rarefaction`) and the
  stop-line discharge (`rarefaction_stopLine`, `flux_rarefaction_stopLine`,
  `integral_flux_stopLine`);
* the method of characteristics for `uₜ + a(u) uₓ = 0`: the characteristic map `ζ ↦ ζ + t g(ζ)`
  (`hasDerivAt_charMap`, `charMap_bijective`, `charMap_surjective_of_bounded`,
  `not_injective_charMap_of_deriv_neg`), the characteristic label `invFun` and its regularity
  (`contDiffWithinAt_invFun_charMap`, `hasDerivAt_invFun_charMap`), existence
  (`isClassicalSolution_of_bijective`, `isClassicalSolution_of_deriv_ge`), slopes
  (`IsClassicalSolution.dx_mul_eq`, `dx_eq_div`), lifespan bounds (`lifespan_le`,
  `le_one_div_of_deriv_eq`, `le_neg_one_div_iInf`), gradient blow-up (`tendsto_dx_atBot`,
  `eventually_exists_abs_dx_gt`) and the sharp lifespan `isGreatest_lifespan`;
* the Burgers fan `max uL (min (x/t) uR)` (`continuousAt_burgersRarefaction`,
  `burgersRarefaction_classical`) and the quasilinear entropy identity
  `entropy_identity_of_quasilinear`;
* point sources `u_t + F(u)_x = s δ(x − ct)`: `IsIntegralSolutionSource` (bridge
  `isIntegralSolutionSource_zero_iff`), `IsEntropySolutionSource`, self-similar Riemann profiles
  with a source breakpoint `RiemannProfileSource` (`RiemannProfileSource.ofBurgersPieces`), the
  similarity identities `integral_selfSimilar_piece`, `integral_selfSimilar_pieces`, the weak
  identity with point defects `weak_identity_selfSimilar_of_defects`, integral and entropy
  solutions (`isIntegralSolutionSource_selfSimilar`, `isEntropySolutionSource_selfSimilar`), the
  balance law `RiemannProfileSource.hasDerivAt_integral_balance`, `L¹_loc` recovery of the data
  (`tendsto_integral_abs_selfSimilar_sub_riemannData`) and the causal traces of a unit Burgers
  source (`burgers_sourceTrace_iff`, `CausalTracePair`, `causalTracePair_iff`);
* local criteria for piecewise smooth solutions: `IsPiecewiseSolutionOn` (one `C¹` curve on an
  open set, Rankine–Hugoniot), its chart inequality `IsPiecewiseSolutionOn.integral_nonneg`,
  `isIntegralSolution_of_isPiecewiseSolutionOn` and `isEntropySolution_of_isPiecewiseSolutionOn`
  (off finitely many interaction points, pointwise initial trace), built on the localization
  lemmas `integral_nonneg_of_locally`, `integral_nonneg_of_finite_exceptional`,
  `integral_nonneg_of_interior_of_layer`, `integral_add_initial_nonneg`,
  `integral_add_initial_nonneg_of_local`; `IsIntegralSolution.congr_data`;
* explicit wave interactions: `burgers_rankineHugoniot_iff`, the Burgers fan similarity identity
  `integral_similarity_burgersRarefaction`, the Leibniz rule
  `hasDerivAt_intervalIntegral_moving_upper`, a fan truncated by a shock
  (`isIntegralSolution_selfSimilar_truncated`), the fan–shock curve `c t + A √t`
  (`hasDerivAt_burgersFanShockCurve`, `eq_burgersFanShockCurve`) and merging shocks
  (`mergingShocks_piecewise`, `isIntegralSolution_mergingShocks`, `isEntropySolution_mergingShocks`);
* the shock–constant–rarefaction composite `isIntegralSolution_shockRarefaction`; the interior
  weak identity from the weak identity with data (`InteriorWeakIdentity.of_weakIdentity`), the
  classical equation where a weak solution is `C¹` (`InteriorWeakIdentity.pde_of_eqOn_isOpen`,
  `pde_left_of_interiorWeak`, `pde_right_of_interiorWeak`), the shock speed in ratio form
  `div_jump_eq_deriv_of_interiorWeak`;
* piecewise `C¹` functions across a curve with traces of the function and its derivative,
  `IsPiecewiseC1Across`, their globally `C¹` pieces (`IsPiecewiseC1Across.exists_pieces`, via the
  one-sided extensions of L240) and the distributional `x`-derivative across a merely continuous
  curve (`integral_interface_formula_space`);
* a.e. congruence `InteriorWeakIdentity.congr_ae`; the general density `g(u)_t + f(u)_x = 0`:
  speed and ray of a two-state interface (`deriv_eq_div_jump_of_twoState`,
  `eq_mul_of_interiorWeak_twoState`), two- and three-state weak solutions
  (`isWeakSolution_twoState`, `isWeakSolution_threeState`); `C¹`-tested integral solutions
  `IsIntegralSolutionC1` (exit `IsIntegralSolutionC1.isWeakSolution`); conservation of mass
  `IsWeakSolution.integral_eq_integral_data` and of the `L²` energy
  `hasDerivAt_integral_sq_of_compactSupport`; the Kružkov flux derivative `hasDerivAt_kruzkovFlux`;
  characteristics for solutions only continuous up to `t = 0`
  (`eq_along_characteristic_of_continuousOn`); the slice-primitive identity
  `integral_halfPlane_eq_of_slice_primitive` and the constant-block Leibniz rule
  `hasDerivAt_constBlock`;
* space translations `IsIntegralSolution.translate`, `IsEntropySolution.translate`;
* the decreasing-ramp Burgers family `BurgersDecreasingRamp` (`data`, `shock`, `sol`): region
  formulas, characteristics (`strictMono_char`, `sol_char`, `char_meet`), the shock
  (`shockSpeed_eq`, `hasDerivAt_shock_shockSpeed`, `laxEntropy`), `classical_pde`, the local chart
  structure `sol_local`, `isIntegralSolution_sol`, `isEntropySolution_sol`.

Shock speeds and the jump condition of weak/integral solutions are in L332
(`Library/FirstOrder/RankineHugoniotConditions.lean`).
The linearised stability of a shock is in L219 (`Library/FirstOrder/ShockStability.lean`); Kružkov
uniqueness of entropy solutions is in L230 (`Library/FirstOrder/EntropySolutionUniqueness.lean`).

Reference: `PDE/Equations/Hyperbolic/` (`RiemannWeakSolution`, `RankineHugoniot`,
`ShockWeakSolution`, `EntropyPairConvexFlux`, `ConcaveFluxRarefaction`, `ConvexFluxRarefaction`,
`CubicFluxRarefactionFan`, `PiecewiseEntropySolution`, `ShockEntropyInequality`,
`EntropyPairPiecewiseSolution`, `PiecewiseC1JumpDistribution2D`, `BurgersShockRarefactionComposite`,
`BurgersTentEnergyBalance`, `QuasiEquilibriumKinematicWave`, `RiemannPointSourceWeakSolution`,
`BurgersConstantSourceFrame`, `ConcaveFluxRedLight`, `SelfSimilarShockTruncation`,
`BurgersFanShockInteraction`, `MergingShocks`, `MergingShocksData`; namespace `Hyperbolic`).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Library

/-! ## L59: Scalar conservation laws: integral and entropy solutions, shocks, rarefaction waves -/

namespace ConservationLaw

/-! ### Solution concepts -/

/-- [tbnode: ref:3f1f72447a32f377c27bf6e4] **Integral (weak) solution** of `u_t + F(u)_x = 0` on `ℝ × (0, ∞)` with initial data `g`
(Evans §3.4.1): `u` is bounded and a.e. strongly measurable on `t > 0`, and for every
`φ ∈ C_c^∞(ℝ²)`
`∬_{t>0} (u φ_t + F(u) φ_x) dx dt + ∫ g(x) φ(x, 0) dx = 0`.

Encoding: a `Prop` structure with the three defining clauses as fields (constructor = verify the
clauses, projections = use them); values of `u` at `t ≤ 0` are irrelevant.
Reference: `Hyperbolic.IsIntegralSolution` (`RiemannWeakSolution.lean`). -/
structure IsIntegralSolution (F g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- `Function.uncurry u` is almost everywhere strongly measurable with respect to
  `volume.restrict {p : ℝ × ℝ | 0 < p.2}`. -/
  measurable : AEStronglyMeasurable (Function.uncurry u) (volume.restrict {p : ℝ × ℝ | 0 < p.2})
  /-- There exists `C` such that for every `x t`, if `t` is positive, then the absolute value of
  `u x t` is bounded above by `C`. -/
  bounded : ∃ C, ∀ x t, 0 < t → |u x t| ≤ C
  /-- The conservation law holds against smooth compactly supported spacetime tests, with initial
  trace `g` contributing the boundary term at time zero. -/
  weak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ p in {p : ℝ × ℝ | 0 < p.2},
        (u p.1 p.2 * fderiv ℝ φ p (0, 1) + F (u p.1 p.2) * fderiv ℝ φ p (1, 0))) +
      ∫ x, g x * φ (x, 0) = 0

/-- **Entropy solution** of `u_t + F(u)_x = 0` with initial data `g` (Kružkov class): an integral
solution such that for every convex `C¹` entropy `Ψ` with entropy flux `q` (`q' = Ψ' F'`) and every
nonnegative `φ ∈ C_c^∞(ℝ²)`,
`∬_{t>0} (Ψ(u) φ_t + q(u) φ_x) + ∫ Ψ(g(x)) φ(x, 0) dx ≥ 0`.
Reference: `Hyperbolic.IsEntropySolution` (`CubicFluxRarefactionFan.lean`). -/
structure IsEntropySolution (F g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- The entropy solution satisfies the integral formulation with the given flux and initial
  data. -/
  integral : IsIntegralSolution F g u
  /-- The solution satisfies the integrated entropy inequality for convex entropy pairs and
  nonnegative test functions, including the initial-data term. -/
  entropy : ∀ Ψ q : ℝ → ℝ, ConvexOn ℝ univ Ψ → ContDiff ℝ 1 Ψ →
    (∀ v, HasDerivAt q (deriv Ψ v * deriv F v) v) →
    ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ p, 0 ≤ φ p) →
      0 ≤ (∫ p in {p : ℝ × ℝ | 0 < p.2},
          (Ψ (u p.1 p.2) * fderiv ℝ φ p (0, 1) + q (u p.1 p.2) * fderiv ℝ φ p (1, 0))) +
        ∫ x, Ψ (g x) * φ (x, 0)

/-- **Piecewise smooth entropy solution** of `u_t + F(u)_x = 0` for `t > 0` (convex `F`), with a
shock curve `x = s(t)`, a smooth piece `uL` on `x < s(t)` and a smooth piece `uR` on `x > s(t)`:

* `u = uL` left of the curve and `u = uR` right of it;
* each piece solves the equation classically in conservation form on its side (the partial
  derivatives `∂_t uL` and `∂_x F(uL)` exist and sum to zero);
* `s` is differentiable and the one-sided limits of `u(·, t)` at `s(t)` are the piece values
  `uL(s(t), t)`, `uR(s(t), t)` (the traces);
* the traces satisfy Rankine–Hugoniot `s'(t)(u_L − u_R) = F(u_L) − F(u_R)` and the entropy
  (Lax, convex flux) condition `u_R ≤ u_L`.

Encoding: `u` itself is only constrained off the curve, so a formula left undefined on the curve
is admissible. Compared with the reference `Hyperbolic.IsPiecewiseEntropySolution`
(`PiecewiseEntropySolution.lean`), whose PDE clauses use `deriv` (vacuous for non-differentiable
pieces), the pieces' equations are stated with `HasDerivAt`, and the trace and curve-regularity
clauses are added so the Rankine–Hugoniot clause speaks about genuine one-sided limits.

The `entropy` field `uR ≤ uL` is the convex-flux (Lax) form of admissibility; callers with a
nonconvex flux must impose `OleinikCondition` at the shock instead. -/
structure IsPiecewiseEntropySolution (F : ℝ → ℝ) (s : ℝ → ℝ) (uL uR : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) : Prop where
  /-- At positive times, the solution agrees with the left state strictly to the left of the
  interface. -/
  eq_left : ∀ x t, 0 < t → x < s t → u x t = uL x t
  /-- At positive times, the solution agrees with the right state strictly to the right of the
  interface. -/
  eq_right : ∀ x t, 0 < t → s t < x → u x t = uR x t
  /-- The left state satisfies the conservation law pointwise strictly to the left of the
  interface at positive times. -/
  pde_left : ∀ x t, 0 < t → x < s t → ∃ a b : ℝ,
    HasDerivAt (fun τ => uL x τ) a t ∧ HasDerivAt (fun ξ => F (uL ξ t)) b x ∧ a + b = 0
  /-- The right state satisfies the conservation law pointwise strictly to the right of the
  interface at positive times. -/
  pde_right : ∀ x t, 0 < t → s t < x → ∃ a b : ℝ,
    HasDerivAt (fun τ => uR x τ) a t ∧ HasDerivAt (fun ξ => F (uR ξ t)) b x ∧ a + b = 0
  /-- For every `t`, if `t` is positive, then `s` is differentiable at `t`. -/
  differentiableAt_curve : ∀ t, 0 < t → DifferentiableAt ℝ s t
  /-- For every `t`, if `t` is positive, then the map `fun x => u x t` converges to `uL (s t) t`
  along `𝓝[<] (s t)`. -/
  trace_left : ∀ t, 0 < t → Tendsto (fun x => u x t) (𝓝[<] (s t)) (𝓝 (uL (s t) t))
  /-- For every `t`, if `t` is positive, then the map `fun x => u x t` converges to `uR (s t) t`
  along `𝓝[>] (s t)`. -/
  trace_right : ∀ t, 0 < t → Tendsto (fun x => u x t) (𝓝[>] (s t)) (𝓝 (uR (s t) t))
  /-- For every `t`, if `t` is positive, then `deriv s t * (uL (s t) t - uR (s t) t)` equals `F
  (uL (s t) t) - F (uR (s t) t)`. -/
  rankineHugoniot : ∀ t, 0 < t →
    deriv s t * (uL (s t) t - uR (s t) t) = F (uL (s t) t) - F (uR (s t) t)
  /-- For every `t`, if `t` is positive, then `uR (s t) t` is bounded above by `uL (s t) t`. -/
  entropy : ∀ t, 0 < t → uR (s t) t ≤ uL (s t) t

/-! ### Analytic infrastructure: the Leibniz rule and the weak identity for self-similar pairs -/

/-! ### Shocks: Rankine–Hugoniot, the shock wave, admissibility -/

/-! ### Self-similar solutions and rarefaction waves -/

/-! ### Fan profiles give entropy-neutral weak solutions -/

/-! ### Classical solutions: quasilinear form, entropy identities, entropy fluxes -/

/-! ### Rankine–Hugoniot: the jump condition of a piecewise `C¹` weak solution and its converse -/

/-! ### Rankine–Hugoniot from the conservation of mass -/

/-! ### The two-state shock wave -/

/-! ### The jump dissipation of an entropy pair -/

/-! ### Entropy balance across one jump -/

/-! ### The interface formula across a `C¹` curve and its consequences -/

/-- **The graph of a curve `x = s(t)` continuous on an open time set is Lebesgue-null** in `ℝ²`
(coordinates `p = (x, t)`). -/
theorem volume_graph_eq_zero {s : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hs : ContinuousOn s I) :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.2 ∈ I ∧ p.1 = s p.2} = 0 := by
  classical
  set T : Set (ℝ × ℝ) := {p | p.2 ∈ I} with hT
  have hTm : MeasurableSet T := (hI.preimage continuous_snd).measurableSet
  have hf : ContinuousOn (fun p : ℝ × ℝ => p.1 - s p.2) T :=
    continuous_fst.continuousOn.sub (hs.comp continuous_snd.continuousOn fun p hp => hp)
  have hG : Measurable (T.piecewise (fun p : ℝ × ℝ => p.1 - s p.2) fun _ => 1) :=
    hf.measurable_piecewise continuousOn_const hTm
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 ∈ I ∧ p.1 = s p.2} := by
    have : {p : ℝ × ℝ | p.2 ∈ I ∧ p.1 = s p.2} =
        T ∩ (T.piecewise (fun p : ℝ × ℝ => p.1 - s p.2) fun _ => 1) ⁻¹' {0} := by
      ext p
      simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, T]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by simp [Set.piecewise, h1, h2]⟩
      · rintro ⟨h1, h2⟩
        simp only [Set.piecewise, mem_setOf_eq, h1, if_true, sub_eq_zero] at h2
        exact ⟨h1, h2⟩
    rw [this]; exact hTm.inter (hG (measurableSet_singleton 0))
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm]
  have : ∀ y : ℝ, (volume : Measure ℝ) ((fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.2 ∈ I ∧ p.1 = s p.2}) = 0 :=
    fun y => measure_mono_null (fun x hx => show x ∈ ({s y} : Set ℝ) from hx.2) (measure_singleton _)
  exact (lintegral_congr fun y => this y).trans lintegral_zero

/-- **Integrability of a compactly supported function that is continuous up to the line
`y = 0` from both sides.** Let `U ⊆ ℝ²` be open and `K ⊆ U` compact. If `F` vanishes off `K` and
agrees on `U ∩ {y < 0}` with a function `FL` continuous on `U ∩ {y ≤ 0}` and on `U ∩ {y > 0}` with
a function `FR` continuous on `U ∩ {y ≥ 0}` (`F` is arbitrary on the null line `y = 0`), then `F`
is integrable on `ℝ²`. -/
theorem integrable_of_continuousOn_halfPlanes {U K : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {F FL FR : ℝ × ℝ → ℝ}
    (hFL : ContinuousOn FL (U ∩ {q | q.1 ≤ 0})) (hFR : ContinuousOn FR (U ∩ {q | 0 ≤ q.1}))
    (hF : ∀ q ∈ U, (q.1 < 0 → F q = FL q) ∧ (0 < q.1 → F q = FR q))
    (hF0 : ∀ q, q ∉ K → F q = 0) : Integrable F := by
  have hN : (volume : Measure (ℝ × ℝ)) {q | q.1 = 0} = 0 := by
    have : {q : ℝ × ℝ | q.1 = 0} = {0} ×ˢ univ := by ext q; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod]; simp
  have hNae : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), q.1 ≠ 0 := by
    rw [ae_iff]; simpa using hN
  have hLm : MeasurableSet (U ∩ {q : ℝ × ℝ | q.1 < 0}) :=
    hU.measurableSet.inter (measurableSet_lt measurable_fst measurable_const)
  have hRm : MeasurableSet (U ∩ {q : ℝ × ℝ | 0 < q.1}) :=
    hU.measurableSet.inter (measurableSet_lt measurable_const measurable_fst)
  have hKL : IsCompact (K ∩ {q : ℝ × ℝ | q.1 ≤ 0}) :=
    hK.inter_right (isClosed_le continuous_fst continuous_const)
  have hKR : IsCompact (K ∩ {q : ℝ × ℝ | 0 ≤ q.1}) :=
    hK.inter_right (isClosed_le continuous_const continuous_fst)
  obtain ⟨ML, hML⟩ := hKL.exists_bound_of_continuousOn
    (hFL.mono (inter_subset_inter_left _ hKU))
  obtain ⟨MR, hMR⟩ := hKR.exists_bound_of_continuousOn
    (hFR.mono (inter_subset_inter_left _ hKU))
  have hbd : ∀ q : ℝ × ℝ, q.1 ≠ 0 → ‖F q‖ ≤ max (max ML MR) 0 := by
    intro q hq
    by_cases hqK : q ∈ K
    · rcases lt_or_gt_of_ne hq with h | h
      · rw [(hF q (hKU hqK)).1 h]
        exact (hML q ⟨hqK, h.le⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
      · rw [(hF q (hKU hqK)).2 h]
        exact (hMR q ⟨hqK, h.le⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
    · rw [hF0 q hqK, norm_zero]; exact le_max_right _ _
  have hmeas : AEStronglyMeasurable F volume := by
    have huniv : (univ : Set (ℝ × ℝ)) = ((U ∩ {q | q.1 < 0}) ∪ (U ∩ {q | 0 < q.1})) ∪
        ({q | q.1 = 0} ∪ Uᶜ) := by
      ext q
      simp only [mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff, mem_univ, true_iff]
      by_cases hq : q ∈ U
      · rcases lt_trichotomy q.1 0 with h | h | h <;> tauto
      · tauto
    rw [← Measure.restrict_univ (μ := volume), huniv, aestronglyMeasurable_union_iff,
      aestronglyMeasurable_union_iff, aestronglyMeasurable_union_iff]
    have hleL : {q : ℝ × ℝ | q.1 < 0} ⊆ {q | q.1 ≤ 0} := fun q hq =>
      show q.1 ≤ 0 from (show q.1 < 0 from hq).le
    have hleR : {q : ℝ × ℝ | 0 < q.1} ⊆ {q | 0 ≤ q.1} := fun q hq =>
      show 0 ≤ q.1 from (show 0 < q.1 from hq).le
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · refine ((hFL.mono (inter_subset_inter_right _ hleL)).aestronglyMeasurable
        hLm).congr ?_
      exact (ae_restrict_iff' hLm).mpr (ae_of_all _ fun q hq => ((hF q hq.1).1 hq.2).symm)
    · refine ((hFR.mono (inter_subset_inter_right _ hleR)).aestronglyMeasurable
        hRm).congr ?_
      exact (ae_restrict_iff' hRm).mpr (ae_of_all _ fun q hq => ((hF q hq.1).2 hq.2).symm)
    · rw [Measure.restrict_eq_zero.mpr hN]; exact aestronglyMeasurable_zero_measure _
    · refine (aestronglyMeasurable_const (b := (0 : ℝ))).congr ?_
      exact (ae_restrict_iff' hU.measurableSet.compl).mpr
        (ae_of_all _ fun q hq => (hF0 q fun h => hq (hKU h)).symm)
  exact (Measure.integrableOn_of_bounded (s := K) hK.measure_lt_top.ne hmeas
    (M := max (max ML MR) 0) (ae_restrict_of_ae (hNae.mono fun q hq => hbd q hq))).integrable_of_forall_notMem_eq_zero
    hF0

/-- **The shear `(y, τ) ↦ (y + g(τ), τ)` preserves Lebesgue measure on `ℝ²`** (for continuous
`g`): it straightens the curve `x = g(t)` to the line `y = 0` and is a translation on every time
slice. -/
theorem measurePreserving_shear {g : ℝ → ℝ} (hg : Continuous g) :
    MeasurePreserving (fun q : ℝ × ℝ => (q.1 + g q.2, q.2)) volume volume := by
  have hS : MeasurePreserving (fun p : ℝ × ℝ => (id p.1, p.2 + g p.1))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
    MeasurePreserving.skew_product (MeasurePreserving.id volume)
      (g := fun τ y => y + g τ) (by fun_prop)
      (ae_of_all _ fun τ => map_add_right_eq_self volume (g τ))
  have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).comp
    (hS.comp (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)))
  rw [← Measure.volume_eq_prod] at h
  exact h

/-- The two closed half-planes `U ∩ {y ≤ 0}`, `U ∩ {y ≥ 0}` of an open set `U ⊆ ℝ²` are sets of
unique differentiability. -/
theorem uniqueDiffOn_halfPlanes {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    UniqueDiffOn ℝ (U ∩ {q | q.1 ≤ 0}) ∧ UniqueDiffOn ℝ (U ∩ {q | 0 ≤ q.1}) := by
  constructor
  · intro q hq
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU q hq.1
    have hconv : Convex ℝ (Metric.ball q r ∩ (Iic (0 : ℝ) ×ˢ univ)) :=
      (convex_ball q r).inter ((convex_Iic 0).prod convex_univ)
    have hint : (interior (Metric.ball q r ∩ (Iic (0 : ℝ) ×ˢ univ))).Nonempty := by
      refine ⟨(q.1 - r / 2, q.2), interior_maximal
        (inter_subset_inter_right _ (prod_mono Iio_subset_Iic_self subset_rfl))
        (Metric.isOpen_ball.inter (isOpen_Iio.prod isOpen_univ)) ⟨?_, ?_, trivial⟩⟩
      · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have : |q.1 - r / 2 - q.1| = r / 2 := by
          rw [show q.1 - r / 2 - q.1 = -(r / 2) by ring, abs_neg, abs_of_pos (half_pos hr)]
        rw [this, sub_self, abs_zero]
        exact max_lt (half_lt_self hr) hr
      · show q.1 - r / 2 < 0
        linarith [show q.1 ≤ 0 from hq.2]
    exact (uniqueDiffWithinAt_convex hconv hint
      (subset_closure ⟨Metric.mem_ball_self hr, show q.1 ≤ 0 from hq.2, trivial⟩)).mono
      fun p hp => ⟨hball hp.1, hp.2.1⟩
  · intro q hq
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU q hq.1
    have hconv : Convex ℝ (Metric.ball q r ∩ (Ici (0 : ℝ) ×ˢ univ)) :=
      (convex_ball q r).inter ((convex_Ici 0).prod convex_univ)
    have hint : (interior (Metric.ball q r ∩ (Ici (0 : ℝ) ×ˢ univ))).Nonempty := by
      refine ⟨(q.1 + r / 2, q.2), interior_maximal
        (inter_subset_inter_right _ (prod_mono Ioi_subset_Ici_self subset_rfl))
        (Metric.isOpen_ball.inter (isOpen_Ioi.prod isOpen_univ)) ⟨?_, ?_, trivial⟩⟩
      · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have : |q.1 + r / 2 - q.1| = r / 2 := by
          rw [show q.1 + r / 2 - q.1 = r / 2 by ring, abs_of_pos (half_pos hr)]
        rw [this, sub_self, abs_zero]
        exact max_lt (half_lt_self hr) hr
      · show 0 < q.1 + r / 2
        linarith [show 0 ≤ q.1 from hq.2]
    exact (uniqueDiffWithinAt_convex hconv hint
      (subset_closure ⟨Metric.mem_ball_self hr, show 0 ≤ q.1 from hq.2, trivial⟩)).mono
      fun p hp => ⟨hball hp.1, hp.2.1⟩

/-- **Integration by parts in `τ` across the line `y = 0`** (no interface term). Let `U ⊆ ℝ²` be
open (coordinates `q = (y, τ)`), `f` agree on `U ∩ {y < 0}` with `fL ∈ C¹(U ∩ {y ≤ 0})` and on
`U ∩ {y > 0}` with `fR ∈ C¹(U ∩ {y ≥ 0})`, and `ψ ∈ C¹_c` with `tsupport ψ ⊆ U`. Then
`∫ f ψ_τ = −∫ f_τ ψ`, both integrands being integrable (`f_τ` is the slice derivative). -/
theorem integral_mul_fderiv_snd_halfPlanes {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f fL fR ψ : ℝ × ℝ → ℝ} (hfL : ContDiffOn ℝ 1 fL (U ∩ {q | q.1 ≤ 0}))
    (hfR : ContDiffOn ℝ 1 fR (U ∩ {q | 0 ≤ q.1}))
    (hf : ∀ q ∈ U, (q.1 < 0 → f q = fL q) ∧ (0 < q.1 → f q = fR q))
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    Integrable (fun q => f q * fderiv ℝ ψ q (0, 1)) ∧
      Integrable (fun q => deriv (fun s => f (q.1, s)) q.2 * ψ q) ∧
      ∫ q, f q * fderiv ℝ ψ q (0, 1) = -∫ q, deriv (fun s => f (q.1, s)) q.2 * ψ q := by
  obtain ⟨hudL, hudR⟩ := uniqueDiffOn_halfPlanes hU
  have hOL : IsOpen (U ∩ {q : ℝ × ℝ | q.1 < 0}) :=
    hU.inter (isOpen_lt continuous_fst continuous_const)
  have hOR : IsOpen (U ∩ {q : ℝ × ℝ | 0 < q.1}) :=
    hU.inter (isOpen_lt continuous_const continuous_fst)
  have hDL := hfL.continuousOn_fderivWithin hudL le_rfl
  have hDR := hfR.continuousOn_fderivWithin hudR le_rfl
  /- `f` is `C¹` off the line, with derivative the one-sided `fderivWithin` -/
  have hdL : ∀ q ∈ U, q.1 < 0 →
      HasFDerivAt f (fderivWithin ℝ fL (U ∩ {q | q.1 ≤ 0}) q) q := by
    intro q hq h
    have hm : U ∩ {q : ℝ × ℝ | q.1 ≤ 0} ∈ 𝓝 q :=
      mem_of_superset (hOL.mem_nhds ⟨hq, h⟩)
        (inter_subset_inter_right _ fun p (hp : p.1 < 0) => show p.1 ≤ 0 from le_of_lt hp)
    have h1 : HasFDerivAt fL (fderivWithin ℝ fL (U ∩ {q | q.1 ≤ 0}) q) q := by
      rw [fderivWithin_of_mem_nhds hm]
      exact ((hfL.contDiffAt hm).differentiableAt one_ne_zero).hasFDerivAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hOL.mem_nhds ⟨hq, h⟩] with p hp
    exact (hf p hp.1).1 hp.2
  have hdR : ∀ q ∈ U, 0 < q.1 →
      HasFDerivAt f (fderivWithin ℝ fR (U ∩ {q | 0 ≤ q.1}) q) q := by
    intro q hq h
    have hm : U ∩ {q : ℝ × ℝ | 0 ≤ q.1} ∈ 𝓝 q :=
      mem_of_superset (hOR.mem_nhds ⟨hq, h⟩)
        (inter_subset_inter_right _ fun p (hp : 0 < p.1) => show 0 ≤ p.1 from le_of_lt hp)
    have h1 : HasFDerivAt fR (fderivWithin ℝ fR (U ∩ {q | 0 ≤ q.1}) q) q := by
      rw [fderivWithin_of_mem_nhds hm]
      exact ((hfR.contDiffAt hm).differentiableAt one_ne_zero).hasFDerivAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hOR.mem_nhds ⟨hq, h⟩] with p hp
    exact (hf p hp.1).2 hp.2
  have hloc : ∀ q ∈ U, q.1 ≠ 0 → ContDiffAt ℝ 1 f q := by
    intro q hq h
    rcases lt_or_gt_of_ne h with h | h
    · have hm : U ∩ {q : ℝ × ℝ | q.1 ≤ 0} ∈ 𝓝 q :=
        mem_of_superset (hOL.mem_nhds ⟨hq, h⟩)
        (inter_subset_inter_right _ fun p (hp : p.1 < 0) => show p.1 ≤ 0 from le_of_lt hp)
      refine (hfL.contDiffAt hm).congr_of_eventuallyEq ?_
      filter_upwards [hOL.mem_nhds ⟨hq, h⟩] with p hp
      exact (hf p hp.1).1 hp.2
    · have hm : U ∩ {q : ℝ × ℝ | 0 ≤ q.1} ∈ 𝓝 q :=
        mem_of_superset (hOR.mem_nhds ⟨hq, h⟩)
        (inter_subset_inter_right _ fun p (hp : 0 < p.1) => show 0 ≤ p.1 from le_of_lt hp)
      refine (hfR.contDiffAt hm).congr_of_eventuallyEq ?_
      filter_upwards [hOR.mem_nhds ⟨hq, h⟩] with p hp
      exact (hf p hp.1).2 hp.2
  have hslice_t : ∀ {F : ℝ × ℝ → ℝ} {F' : ℝ × ℝ →L[ℝ] ℝ} {y τ : ℝ}, HasFDerivAt F F' (y, τ) →
      HasDerivAt (fun s => F (y, s)) (F' (0, 1)) τ := fun {F F' y τ} h => by
    have h1 : HasDerivAt (fun s : ℝ => ((y, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) τ :=
      (hasDerivAt_const τ y).prodMk (hasDerivAt_id τ)
    exact h.comp_hasDerivAt τ h1
  have hψt : Continuous fun q => fderiv ℝ ψ q (0, 1) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψt0 : ∀ q, q ∉ tsupport ψ → fderiv ℝ ψ q (0, 1) = 0 := fun q hq => by
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hq]; rfl
  /- integrability -/
  have hGi : Integrable (fun q => f q * fderiv ℝ ψ q (0, 1)) :=
    integrable_of_continuousOn_halfPlanes hU hψc.isCompact hψU
      (FL := fun q => fL q * fderiv ℝ ψ q (0, 1)) (FR := fun q => fR q * fderiv ℝ ψ q (0, 1))
      (hfL.continuousOn.mul hψt.continuousOn) (hfR.continuousOn.mul hψt.continuousOn)
      (fun q hq => ⟨fun h => by simp only [(hf q hq).1 h], fun h => by simp only [(hf q hq).2 h]⟩)
      (fun q hq => by simp only [hψt0 q hq, mul_zero])
  have hHi : Integrable (fun q => deriv (fun s => f (q.1, s)) q.2 * ψ q) :=
    integrable_of_continuousOn_halfPlanes hU hψc.isCompact hψU
      (FL := fun q => fderivWithin ℝ fL (U ∩ {q | q.1 ≤ 0}) q (0, 1) * ψ q)
      (FR := fun q => fderivWithin ℝ fR (U ∩ {q | 0 ≤ q.1}) q (0, 1) * ψ q)
      ((hDL.clm_apply continuousOn_const).mul hψ.continuous.continuousOn)
      ((hDR.clm_apply continuousOn_const).mul hψ.continuous.continuousOn)
      (fun q hq => ⟨fun h => by
        obtain ⟨y, τ⟩ := q
        simp only [(hslice_t (hdL _ hq h)).deriv],
        fun h => by
        obtain ⟨y, τ⟩ := q
        simp only [(hslice_t (hdR _ hq h)).deriv]⟩)
      (fun q hq => by simp only [image_eq_zero_of_notMem_tsupport hq, mul_zero])
  refine ⟨hGi, hHi, ?_⟩
  /- Fubini and the slice integration by parts -/
  have eG : ∫ q, f q * fderiv ℝ ψ q (0, 1) = ∫ y, ∫ τ, f (y, τ) * fderiv ℝ ψ (y, τ) (0, 1) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hGi)
  have eH : ∫ q, deriv (fun s => f (q.1, s)) q.2 * ψ q =
      ∫ y, ∫ τ, deriv (fun s => f (y, s)) τ * ψ (y, τ) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hHi)
  rw [eG, eH, ← integral_neg]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ))
  filter_upwards [hne] with y hy
  set U' : Set ℝ := {τ | (y, τ) ∈ U} with hU'
  have hU'o : IsOpen U' := hU.preimage (continuous_const.prodMk continuous_id)
  have hg : ContDiffOn ℝ 1 (fun s => f (y, s)) U' := fun τ hτ =>
    ((hloc (y, τ) hτ hy).comp τ (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  have hφ : ContDiff ℝ 1 (fun s => ψ (y, s)) := hψ.comp (contDiff_const.prodMk contDiff_id)
  set C : Set ℝ := {τ | (y, τ) ∈ tsupport ψ} with hC
  have hCc : IsClosed C := (isClosed_tsupport ψ).preimage (continuous_const.prodMk continuous_id)
  have hsupp : Function.support (fun s => ψ (y, s)) ⊆ C := fun τ hτ => subset_tsupport _ hτ
  have hts : tsupport (fun s => ψ (y, s)) ⊆ C := closure_minimal hsupp hCc
  have hCb : Bornology.IsBounded C := by
    obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset fun τ hτ => ?_
    have h1 := hR hτ
    rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
    exact (norm_snd_le ((y, τ) : ℝ × ℝ)).trans h1
  have hφc : HasCompactSupport (fun s => ψ (y, s)) :=
    (Metric.isCompact_of_isClosed_isBounded hCc hCb).of_isClosed_subset (isClosed_tsupport _) hts
  have hφU : tsupport (fun s => ψ (y, s)) ⊆ U' := hts.trans fun τ hτ => hψU hτ
  have h := Library.integral_mul_fderiv_eq_neg_of_tsupport_subset (μ := (volume : Measure ℝ))
    hU'o hg hφ hφc hφU 1
  have e1 : ∀ τ, fderiv ℝ (fun s => ψ (y, s)) τ 1 = fderiv ℝ ψ (y, τ) (0, 1) := fun τ => by
    rw [fderiv_apply_one_eq_deriv]
    exact (hslice_t ((hψ.differentiable one_ne_zero) (y, τ)).hasFDerivAt).deriv
  simp only [e1, fderiv_apply_one_eq_deriv] at h
  rw [h]

/-- **Integration by parts in `y` across the line `y = 0`, with a time weight.** In the setting
of `integral_mul_fderiv_snd_halfPlanes` and for a continuous weight `w(τ)`,
`∫ w f ψ_y = −∫ w f_y ψ − ∫ w(τ) (fR(0, τ) − fL(0, τ)) ψ(0, τ) dτ`, both integrands being
integrable (`f_y` the slice derivative): the jump of `f` across the line appears as a single
layer. -/
theorem integral_mul_fderiv_fst_halfPlanes {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f fL fR ψ : ℝ × ℝ → ℝ} (hfL : ContDiffOn ℝ 1 fL (U ∩ {q | q.1 ≤ 0}))
    (hfR : ContDiffOn ℝ 1 fR (U ∩ {q | 0 ≤ q.1}))
    (hf : ∀ q ∈ U, (q.1 < 0 → f q = fL q) ∧ (0 < q.1 → f q = fR q))
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    {w : ℝ → ℝ} (hw : Continuous w) :
    Integrable (fun q => w q.2 * f q * fderiv ℝ ψ q (1, 0)) ∧
      Integrable (fun q => w q.2 * deriv (fun s => f (s, q.2)) q.1 * ψ q) ∧
      Integrable (fun τ => w τ * (fR (0, τ) - fL (0, τ)) * ψ (0, τ)) ∧
      ∫ q, w q.2 * f q * fderiv ℝ ψ q (1, 0) =
        -(∫ q, w q.2 * deriv (fun s => f (s, q.2)) q.1 * ψ q) -
          ∫ τ, w τ * (fR (0, τ) - fL (0, τ)) * ψ (0, τ) := by
  obtain ⟨hudL, hudR⟩ := uniqueDiffOn_halfPlanes hU
  have hOL : IsOpen (U ∩ {q : ℝ × ℝ | q.1 < 0}) :=
    hU.inter (isOpen_lt continuous_fst continuous_const)
  have hOR : IsOpen (U ∩ {q : ℝ × ℝ | 0 < q.1}) :=
    hU.inter (isOpen_lt continuous_const continuous_fst)
  have hDL := hfL.continuousOn_fderivWithin hudL le_rfl
  have hDR := hfR.continuousOn_fderivWithin hudR le_rfl
  have hdL' : ∀ q ∈ U, q.1 < 0 →
      HasFDerivAt fL (fderivWithin ℝ fL (U ∩ {q | q.1 ≤ 0}) q) q := by
    intro q hq h
    have hm : U ∩ {q : ℝ × ℝ | q.1 ≤ 0} ∈ 𝓝 q := mem_of_superset (hOL.mem_nhds ⟨hq, h⟩)
      (inter_subset_inter_right _ fun p (hp : p.1 < 0) => show p.1 ≤ 0 from le_of_lt hp)
    rw [fderivWithin_of_mem_nhds hm]
    exact ((hfL.contDiffAt hm).differentiableAt one_ne_zero).hasFDerivAt
  have hdR' : ∀ q ∈ U, 0 < q.1 →
      HasFDerivAt fR (fderivWithin ℝ fR (U ∩ {q | 0 ≤ q.1}) q) q := by
    intro q hq h
    have hm : U ∩ {q : ℝ × ℝ | 0 ≤ q.1} ∈ 𝓝 q := mem_of_superset (hOR.mem_nhds ⟨hq, h⟩)
      (inter_subset_inter_right _ fun p (hp : 0 < p.1) => show 0 ≤ p.1 from le_of_lt hp)
    rw [fderivWithin_of_mem_nhds hm]
    exact ((hfR.contDiffAt hm).differentiableAt one_ne_zero).hasFDerivAt
  have hdL : ∀ q ∈ U, q.1 < 0 →
      HasFDerivAt f (fderivWithin ℝ fL (U ∩ {q | q.1 ≤ 0}) q) q := fun q hq h =>
    (hdL' q hq h).congr_of_eventuallyEq (by
      filter_upwards [hOL.mem_nhds ⟨hq, h⟩] with p hp
      exact (hf p hp.1).1 hp.2)
  have hdR : ∀ q ∈ U, 0 < q.1 →
      HasFDerivAt f (fderivWithin ℝ fR (U ∩ {q | 0 ≤ q.1}) q) q := fun q hq h =>
    (hdR' q hq h).congr_of_eventuallyEq (by
      filter_upwards [hOR.mem_nhds ⟨hq, h⟩] with p hp
      exact (hf p hp.1).2 hp.2)
  have hslice_x : ∀ {F : ℝ × ℝ → ℝ} {F' : ℝ × ℝ →L[ℝ] ℝ} {y τ : ℝ}, HasFDerivAt F F' (y, τ) →
      HasDerivAt (fun s => F (s, τ)) (F' (1, 0)) y := fun {F F' y τ} h => by
    have h1 : HasDerivAt (fun s : ℝ => ((s, τ) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) y :=
      (hasDerivAt_id y).prodMk (hasDerivAt_const y τ)
    exact h.comp_hasDerivAt y h1
  have hψy : Continuous fun q => fderiv ℝ ψ q (1, 0) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψy0 : ∀ q, q ∉ tsupport ψ → fderiv ℝ ψ q (1, 0) = 0 := fun q hq => by
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hq]; rfl
  have hHeq : ∀ q ∈ U, (q.1 < 0 → deriv (fun s => f (s, q.2)) q.1 =
      fderivWithin ℝ fL (U ∩ {q | q.1 ≤ 0}) q (1, 0)) ∧ (0 < q.1 →
      deriv (fun s => f (s, q.2)) q.1 = fderivWithin ℝ fR (U ∩ {q | 0 ≤ q.1}) q (1, 0)) := by
    rintro ⟨y, τ⟩ hq
    exact ⟨fun h => (hslice_x (hdL _ hq h)).deriv, fun h => (hslice_x (hdR _ hq h)).deriv⟩
  /- integrability -/
  have hint : ∀ {v : ℝ → ℝ}, Continuous v →
      Integrable (fun q => v q.2 * f q * fderiv ℝ ψ q (1, 0)) ∧
        Integrable (fun q => v q.2 * deriv (fun s => f (s, q.2)) q.1 * ψ q) := by
    intro v hv
    have hv2 : Continuous fun q : ℝ × ℝ => v q.2 := hv.comp continuous_snd
    refine ⟨integrable_of_continuousOn_halfPlanes hU hψc.isCompact hψU
      (FL := fun q => v q.2 * fL q * fderiv ℝ ψ q (1, 0))
      (FR := fun q => v q.2 * fR q * fderiv ℝ ψ q (1, 0))
      ((hv2.continuousOn.mul hfL.continuousOn).mul hψy.continuousOn)
      ((hv2.continuousOn.mul hfR.continuousOn).mul hψy.continuousOn)
      (fun q hq => ⟨fun h => by simp only [(hf q hq).1 h], fun h => by simp only [(hf q hq).2 h]⟩)
      (fun q hq => by simp only [hψy0 q hq, mul_zero]),
      integrable_of_continuousOn_halfPlanes hU hψc.isCompact hψU
      (FL := fun q => v q.2 * fderivWithin ℝ fL (U ∩ {q | q.1 ≤ 0}) q (1, 0) * ψ q)
      (FR := fun q => v q.2 * fderivWithin ℝ fR (U ∩ {q | 0 ≤ q.1}) q (1, 0) * ψ q)
      ((hv2.continuousOn.mul (hDL.clm_apply continuousOn_const)).mul hψ.continuous.continuousOn)
      ((hv2.continuousOn.mul (hDR.clm_apply continuousOn_const)).mul hψ.continuous.continuousOn)
      (fun q hq => ⟨fun h => by simp only [(hHeq q hq).1 h],
        fun h => by simp only [(hHeq q hq).2 h]⟩)
      (fun q hq => by simp only [image_eq_zero_of_notMem_tsupport hq, mul_zero])⟩
  obtain ⟨hGwi, hHwi⟩ := hint hw
  obtain ⟨hG1, hH1⟩ := hint (v := fun _ => (1 : ℝ)) continuous_const
  /- the slice identity, for almost every `τ` -/
  have hGslice := (show Integrable (fun q : ℝ × ℝ => 1 * f q * fderiv ℝ ψ q (1, 0))
    ((volume : Measure ℝ).prod volume) from hG1).prod_left_ae
  have hHslice := (show Integrable
    (fun q : ℝ × ℝ => 1 * deriv (fun s => f (s, q.2)) q.1 * ψ q)
    ((volume : Measure ℝ).prod volume) from hH1).prod_left_ae
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall 0
  have hfar : ∀ y τ : ℝ, R < |y| → (y, τ) ∉ tsupport ψ := fun y τ hy hmem => by
    have h1 := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have : |y| ≤ ‖((y, τ) : ℝ × ℝ)‖ := by
      have h := norm_fst_le ((y, τ) : ℝ × ℝ); rwa [Real.norm_eq_abs] at h
    linarith
  have key : ∀ τ : ℝ, Integrable (fun y => 1 * f (y, τ) * fderiv ℝ ψ (y, τ) (1, 0)) →
      Integrable (fun y => 1 * deriv (fun s => f (s, τ)) y * ψ (y, τ)) →
      ∫ y, f (y, τ) * fderiv ℝ ψ (y, τ) (1, 0) =
        -(∫ y, deriv (fun s => f (s, τ)) y * ψ (y, τ)) - (fR (0, τ) - fL (0, τ)) * ψ (0, τ) := by
    intro τ hGt hHt
    simp only [one_mul] at hGt hHt
    set G : ℝ → ℝ := fun y => f (y, τ) * fderiv ℝ ψ (y, τ) (1, 0) with hG
    set H : ℝ → ℝ := fun y => deriv (fun s => f (s, τ)) y * ψ (y, τ) with hH
    have hψsl : ∀ y, HasDerivAt (fun s => ψ (s, τ)) (fderiv ℝ ψ (y, τ) (1, 0)) y := fun y =>
      hslice_x ((hψ.differentiable one_ne_zero) (y, τ)).hasFDerivAt
    have hzero_near : ∀ y : ℝ, (y, τ) ∉ tsupport ψ →
        (fun s => ψ (s, τ)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := fun y hy => by
      have hc : Continuous fun s : ℝ => ((s, τ) : ℝ × ℝ) := continuous_id.prodMk continuous_const
      filter_upwards [hc.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hy)] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    have hU'o : IsOpen {s : ℝ | (s, τ) ∈ U} := hU.preimage (continuous_id.prodMk continuous_const)
    /- left half-line -/
    have hLft : ∫ y in Iic 0, G y = fL (0, τ) * ψ (0, τ) - ∫ y in Iic 0, H y := by
      have hder : ∀ y ∈ Iio (0 : ℝ),
          HasDerivAt (fun s => fL (s, τ) * ψ (s, τ)) (H y + G y) y := by
        intro y hy
        by_cases hyU : (y, τ) ∈ U
        · have h1 := (hslice_x (hdL' _ hyU hy)).mul (hψsl y)
          refine h1.congr_deriv ?_
          simp only [H, G, (hHeq _ hyU).1 hy, (hf _ hyU).1 hy]
        · have hn : (y, τ) ∉ tsupport ψ := fun h => hyU (hψU h)
          have h0 : (fun s => fL (s, τ) * ψ (s, τ)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
            filter_upwards [hzero_near y hn] with s hs
            rw [hs, mul_zero]
          refine ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq h0).congr_deriv ?_
          simp only [H, G, image_eq_zero_of_notMem_tsupport hn, hψy0 _ hn, mul_zero, add_zero]
      have hcont : ContinuousWithinAt (fun s => fL (s, τ) * ψ (s, τ)) (Iic 0) 0 := by
        by_cases h0U : ((0 : ℝ), τ) ∈ U
        · refine ContinuousWithinAt.mul ?_ (hψsl 0).continuousAt.continuousWithinAt
          have h1 : ContinuousWithinAt (fun s => fL (s, τ)) (Iic 0 ∩ {s : ℝ | (s, τ) ∈ U}) 0 :=
            (hfL.continuousOn ((0 : ℝ), τ) ⟨h0U, show (0 : ℝ) ≤ 0 from le_rfl⟩).comp
              (f := fun s : ℝ => ((s, τ) : ℝ × ℝ)) (x := (0 : ℝ))
              (continuous_id.prodMk continuous_const).continuousWithinAt
              fun s hs => ⟨hs.2, show s ≤ 0 from hs.1⟩
          exact (continuousWithinAt_inter (hU'o.mem_nhds h0U)).mp h1
        · have hn : ((0 : ℝ), τ) ∉ tsupport ψ := fun h => h0U (hψU h)
          have h0 : (fun s => fL (s, τ) * ψ (s, τ)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
            filter_upwards [hzero_near 0 hn] with s hs
            rw [hs, mul_zero]
          exact (continuousAt_const.congr h0.symm).continuousWithinAt
      have htend : Tendsto (fun s => fL (s, τ) * ψ (s, τ)) atBot (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_lt_atBot (-|R| - 1)] with s hs
        have : R < |s| := by
          rw [abs_of_neg (by linarith [abs_nonneg R])]; linarith [le_abs_self R]
        rw [image_eq_zero_of_notMem_tsupport (hfar s τ this), mul_zero]
      have hFTC := integral_Iic_of_hasDerivAt_of_tendsto hcont hder
        (hHt.add hGt).integrableOn htend
      rw [integral_add hHt.integrableOn hGt.integrableOn] at hFTC
      linarith
    /- right half-line -/
    have hRgt : ∫ y in Ioi 0, G y = -(fR (0, τ) * ψ (0, τ)) - ∫ y in Ioi 0, H y := by
      have hder : ∀ y ∈ Ioi (0 : ℝ),
          HasDerivAt (fun s => fR (s, τ) * ψ (s, τ)) (H y + G y) y := by
        intro y hy
        by_cases hyU : (y, τ) ∈ U
        · have h1 := (hslice_x (hdR' _ hyU hy)).mul (hψsl y)
          refine h1.congr_deriv ?_
          simp only [H, G, (hHeq _ hyU).2 hy, (hf _ hyU).2 hy]
        · have hn : (y, τ) ∉ tsupport ψ := fun h => hyU (hψU h)
          have h0 : (fun s => fR (s, τ) * ψ (s, τ)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
            filter_upwards [hzero_near y hn] with s hs
            rw [hs, mul_zero]
          refine ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq h0).congr_deriv ?_
          simp only [H, G, image_eq_zero_of_notMem_tsupport hn, hψy0 _ hn, mul_zero, add_zero]
      have hcont : ContinuousWithinAt (fun s => fR (s, τ) * ψ (s, τ)) (Ici 0) 0 := by
        by_cases h0U : ((0 : ℝ), τ) ∈ U
        · refine ContinuousWithinAt.mul ?_ (hψsl 0).continuousAt.continuousWithinAt
          have h1 : ContinuousWithinAt (fun s => fR (s, τ)) (Ici 0 ∩ {s : ℝ | (s, τ) ∈ U}) 0 :=
            (hfR.continuousOn ((0 : ℝ), τ) ⟨h0U, show (0 : ℝ) ≤ 0 from le_rfl⟩).comp
              (f := fun s : ℝ => ((s, τ) : ℝ × ℝ)) (x := (0 : ℝ))
              (continuous_id.prodMk continuous_const).continuousWithinAt
              fun s hs => ⟨hs.2, show 0 ≤ s from hs.1⟩
          exact (continuousWithinAt_inter (hU'o.mem_nhds h0U)).mp h1
        · have hn : ((0 : ℝ), τ) ∉ tsupport ψ := fun h => h0U (hψU h)
          have h0 : (fun s => fR (s, τ) * ψ (s, τ)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
            filter_upwards [hzero_near 0 hn] with s hs
            rw [hs, mul_zero]
          exact (continuousAt_const.congr h0.symm).continuousWithinAt
      have htend : Tendsto (fun s => fR (s, τ) * ψ (s, τ)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (|R| + 1)] with s hs
        have : R < |s| := by
          rw [abs_of_pos (by linarith [abs_nonneg R])]; linarith [le_abs_self R]
        rw [image_eq_zero_of_notMem_tsupport (hfar s τ this), mul_zero]
      have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont hder
        (hHt.add hGt).integrableOn htend
      rw [integral_add hHt.integrableOn hGt.integrableOn] at hFTC
      linarith
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hGt.integrableOn hGt.integrableOn,
      ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hHt.integrableOn hHt.integrableOn,
      hLft, hRgt]
    ring
  /- assembly -/
  have eG : ∫ q, w q.2 * f q * fderiv ℝ ψ q (1, 0) =
      ∫ τ, w τ * ∫ y, f (y, τ) * fderiv ℝ ψ (y, τ) (1, 0) := by
    rw [Measure.volume_eq_prod, integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact hGwi)]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    simp only
    rw [← integral_const_mul]
    congr 1; funext y; ring
  have eH : ∫ q, w q.2 * deriv (fun s => f (s, q.2)) q.1 * ψ q =
      ∫ τ, w τ * ∫ y, deriv (fun s => f (s, τ)) y * ψ (y, τ) := by
    rw [Measure.volume_eq_prod, integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact hHwi)]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    simp only
    rw [← integral_const_mul]
    congr 1; funext y; ring
  have iG : Integrable (fun τ => w τ * ∫ y, f (y, τ) * fderiv ℝ ψ (y, τ) (1, 0)) := by
    have := (show Integrable (fun q : ℝ × ℝ => w q.2 * f q * fderiv ℝ ψ q (1, 0))
      ((volume : Measure ℝ).prod volume) from hGwi).integral_prod_right
    refine this.congr (ae_of_all _ fun τ => ?_)
    simp only
    rw [← integral_const_mul]
    congr 1; funext y; ring
  have iH : Integrable (fun τ => w τ * ∫ y, deriv (fun s => f (s, τ)) y * ψ (y, τ)) := by
    have := (show Integrable (fun q : ℝ × ℝ => w q.2 * deriv (fun s => f (s, q.2)) q.1 * ψ q)
      ((volume : Measure ℝ).prod volume) from hHwi).integral_prod_right
    refine this.congr (ae_of_all _ fun τ => ?_)
    simp only
    rw [← integral_const_mul]
    congr 1; funext y; ring
  have hae : (fun τ => w τ * (fR (0, τ) - fL (0, τ)) * ψ (0, τ)) =ᵐ[volume]
      fun τ => -(w τ * ∫ y, f (y, τ) * fderiv ℝ ψ (y, τ) (1, 0)) -
        w τ * ∫ y, deriv (fun s => f (s, τ)) y * ψ (y, τ) := by
    filter_upwards [hGslice, hHslice] with τ h1 h2
    rw [key τ h1 h2]; ring
  have iGn : Integrable (fun τ => -(w τ * ∫ y, f (y, τ) * fderiv ℝ ψ (y, τ) (1, 0))) := iG.neg
  refine ⟨hGwi, hHwi, (iGn.sub iH).congr hae.symm, ?_⟩
  rw [eG, eH, integral_congr_ae hae, integral_sub iGn iH, integral_neg]
  ring

/-- **Interface formula across a `C¹` curve, with integrability of the classical part.** The
statement of `integral_interface_formula`, together with the integrability of
`(A_t + B_x)_{cl} φ` (which the formula alone does not record, the Bochner integral of a
non-integrable function being `0`).
[uses: measurePreserving_shear, integral_mul_fderiv_snd_halfPlanes,
integral_mul_fderiv_fst_halfPlanes, Library.SmoothCutoff.exists_cutoff_of_isCompact,
Library.SmoothCutoff.contDiff_cutoff_mul_of_contDiffOn] -/
theorem integral_interface_formula_aux {V : Set (ℝ × ℝ)} (hV : IsOpen V) {I : Set ℝ}
    (hI : IsOpen I) {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ 1 γ I) (hVI : ∀ p ∈ V, p.2 ∈ I)
    {A B AL AR BL BR : ℝ → ℝ → ℝ}
    (hAL : ContDiffOn ℝ 1 (Function.uncurry AL) {p | p ∈ V ∧ p.1 ≤ γ p.2})
    (hAR : ContDiffOn ℝ 1 (Function.uncurry AR) {p | p ∈ V ∧ γ p.2 ≤ p.1})
    (hBL : ContDiffOn ℝ 1 (Function.uncurry BL) {p | p ∈ V ∧ p.1 ≤ γ p.2})
    (hBR : ContDiffOn ℝ 1 (Function.uncurry BR) {p | p ∈ V ∧ γ p.2 ≤ p.1})
    (hA : ∀ p ∈ V, (p.1 < γ p.2 → A p.1 p.2 = AL p.1 p.2) ∧
      (γ p.2 < p.1 → A p.1 p.2 = AR p.1 p.2))
    (hB : ∀ p ∈ V, (p.1 < γ p.2 → B p.1 p.2 = BL p.1 p.2) ∧
      (γ p.2 < p.1 → B p.1 p.2 = BR p.1 p.2))
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V) :
    Integrable (fun p => (deriv (fun τ => A p.1 τ) p.2 + deriv (fun ξ => B ξ p.2) p.1) * φ p) ∧
    (-∫ p, (A p.1 p.2 * fderiv ℝ φ p (0, 1) + B p.1 p.2 * fderiv ℝ φ p (1, 0)) =
      (∫ p, (deriv (fun τ => A p.1 τ) p.2 + deriv (fun ξ => B ξ p.2) p.1) * φ p) +
        ∫ t in I, (BR (γ t) t - BL (γ t) t - deriv γ t * (AR (γ t) t - AL (γ t) t)) *
          φ (γ t, t)) := by
  classical
  set K := tsupport φ with hKdef
  have hKc : IsCompact K := hφc
  /- Step A: a globally `C¹` curve `g` equal to `γ` near the time projection of `K` -/
  have hKt : IsCompact (Prod.snd '' K) := hKc.image continuous_snd
  have hKtI : Prod.snd '' K ⊆ I := by
    rintro _ ⟨p, hp, rfl⟩; exact hVI p (hφV hp)
  obtain ⟨L, hL, hKtL, hLI⟩ := exists_compact_between hKt hI hKtI
  obtain ⟨ζ, hζs, hζ1, -, -, hζI, -⟩ := Library.SmoothCutoff.exists_cutoff_of_isCompact hL hI hLI
  set g : ℝ → ℝ := fun τ => ζ τ * γ τ with hgdef
  have hgC : ContDiff ℝ 1 g := Library.SmoothCutoff.contDiff_cutoff_mul_of_contDiffOn hI
    (hζs.of_le (WithTop.coe_le_coe.mpr le_top)) hζI hγ
  have hWo : IsOpen (interior L) := isOpen_interior
  have hgW : ∀ τ ∈ interior L, g τ = γ τ := fun τ hτ => by
    simp only [g, hζ1 (interior_subset hτ), Pi.one_apply, one_mul]
  have hg'W : ∀ τ ∈ interior L, deriv g τ = deriv γ τ := fun τ hτ => by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hWo.mem_nhds hτ] with s hs using hgW s hs
  have hgc : Continuous g := hgC.continuous
  set g' : ℝ → ℝ := deriv g with hg'def
  have hg'c : Continuous g' := hgC.continuous_deriv le_rfl
  have hgd : ∀ τ, HasDerivAt g (g' τ) τ := fun τ => ((hgC.differentiable one_ne_zero) τ).hasDerivAt
  /- Step B: the shear `Φ(y, τ) = (y + g τ, τ)` -/
  set Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 + g q.2, q.2) with hΦdef
  let Φh : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := Φ
      invFun := fun p => (p.1 - g p.2, p.2)
      left_inv := fun q => by simp [Φ]
      right_inv := fun p => by simp [Φ]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hcov : ∀ F : ℝ × ℝ → ℝ, ∫ q, F (Φ q) = ∫ p, F p := fun F =>
    (measurePreserving_shear hgc).integral_comp Φh.measurableEmbedding F
  have hΦC : ContDiff ℝ 1 Φ := (contDiff_fst.add (hgC.comp contDiff_snd)).prodMk contDiff_snd
  have hΦd : ∀ q : ℝ × ℝ, HasDerivAt (fun s => Φ (q.1, s)) (g' q.2, (1 : ℝ)) q.2 := fun q =>
    ((hasDerivAt_const q.2 q.1).add (hgd q.2)).prodMk (hasDerivAt_id q.2) |>.congr_deriv
      (by simp)
  have hΦdx : ∀ q : ℝ × ℝ, HasDerivAt (fun s => Φ (s, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 := fun q =>
    ((hasDerivAt_id q.1).add_const (g q.2)).prodMk (hasDerivAt_const q.1 q.2)
  /- flat data -/
  set U : Set (ℝ × ℝ) := Φ ⁻¹' V ∩ {q | q.2 ∈ interior L} with hUdef
  have hUo : IsOpen U := (hV.preimage hΦC.continuous).inter (hWo.preimage continuous_snd)
  set ψ : ℝ × ℝ → ℝ := fun q => φ (Φ q) with hψdef
  have hψ : ContDiff ℝ 1 ψ := hφ.comp hΦC
  have hψts : tsupport ψ ⊆ Φ ⁻¹' K :=
    closure_minimal (fun q hq => subset_tsupport φ hq) ((isClosed_tsupport φ).preimage hΦC.continuous)
  have hpre : Φ ⁻¹' K = (fun p : ℝ × ℝ => (p.1 - g p.2, p.2)) '' K := by
    ext q; constructor
    · intro hq; exact ⟨Φ q, hq, by simp [Φ]⟩
    · rintro ⟨p, hp, rfl⟩; simpa [Φ] using hp
  have hψc : HasCompactSupport ψ := by
    have : IsCompact (Φ ⁻¹' K) := by
      rw [hpre]; exact hKc.image (by fun_prop)
    exact this.of_isClosed_subset (isClosed_tsupport _) hψts
  have hψU : tsupport ψ ⊆ U := fun q hq => by
    have h1 := hψts hq
    exact ⟨hφV h1, hKtL ⟨Φ q, h1, rfl⟩⟩
  have hside : ∀ q ∈ U, ((Φ q).1 < γ (Φ q).2 ↔ q.1 < 0) ∧ ((Φ q).1 ≤ γ (Φ q).2 ↔ q.1 ≤ 0) ∧
      (γ (Φ q).2 < (Φ q).1 ↔ 0 < q.1) ∧ (γ (Φ q).2 ≤ (Φ q).1 ↔ 0 ≤ q.1) := by
    intro q hq
    have h := hgW q.2 hq.2
    simp only [Φ]
    rw [← h]
    constructor <;> [skip; constructor <;> [skip; constructor]] <;> constructor <;> intro h' <;>
      linarith
  have hmapsL : MapsTo Φ (U ∩ {q | q.1 ≤ 0}) {p | p ∈ V ∧ p.1 ≤ γ p.2} := fun q hq =>
    ⟨hq.1.1, ((hside q hq.1).2.1).mpr hq.2⟩
  have hmapsR : MapsTo Φ (U ∩ {q | 0 ≤ q.1}) {p | p ∈ V ∧ γ p.2 ≤ p.1} := fun q hq =>
    ⟨hq.1.1, ((hside q hq.1).2.2.2).mpr hq.2⟩
  have haL := hAL.comp hΦC.contDiffOn hmapsL
  have haR := hAR.comp hΦC.contDiffOn hmapsR
  have hbL := hBL.comp hΦC.contDiffOn hmapsL
  have hbR := hBR.comp hΦC.contDiffOn hmapsR
  have ha : ∀ q ∈ U, (q.1 < 0 → A (Φ q).1 (Φ q).2 = (Function.uncurry AL ∘ Φ) q) ∧
      (0 < q.1 → A (Φ q).1 (Φ q).2 = (Function.uncurry AR ∘ Φ) q) := fun q hq =>
    ⟨fun h => (hA (Φ q) hq.1).1 (((hside q hq).1).mpr h),
      fun h => (hA (Φ q) hq.1).2 (((hside q hq).2.2.1).mpr h)⟩
  have hb : ∀ q ∈ U, (q.1 < 0 → B (Φ q).1 (Φ q).2 = (Function.uncurry BL ∘ Φ) q) ∧
      (0 < q.1 → B (Φ q).1 (Φ q).2 = (Function.uncurry BR ∘ Φ) q) := fun q hq =>
    ⟨fun h => (hB (Φ q) hq.1).1 (((hside q hq).1).mpr h),
      fun h => (hB (Φ q) hq.1).2 (((hside q hq).2.2.1).mpr h)⟩
  /- the derivatives of `ψ = φ ∘ Φ` -/
  have hψd : ∀ y τ : ℝ, fderiv ℝ ψ (y, τ) (1, 0) = fderiv ℝ φ (Φ (y, τ)) (1, 0) ∧
      fderiv ℝ ψ (y, τ) (0, 1) =
        g' τ * fderiv ℝ φ (Φ (y, τ)) (1, 0) + fderiv ℝ φ (Φ (y, τ)) (0, 1) := by
    intro y τ
    have hφd : HasFDerivAt φ (fderiv ℝ φ (Φ (y, τ))) (Φ (y, τ)) :=
      ((hφ.differentiable one_ne_zero) _).hasFDerivAt
    have hψd : HasFDerivAt ψ (fderiv ℝ ψ (y, τ)) (y, τ) :=
      ((hψ.differentiable one_ne_zero) _).hasFDerivAt
    have hx1 : HasDerivAt (fun s => ψ (s, τ)) (fderiv ℝ ψ (y, τ) (1, 0)) y := by
      have h1 : HasDerivAt (fun s : ℝ => ((s, τ) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) y :=
        (hasDerivAt_id y).prodMk (hasDerivAt_const y τ)
      exact hψd.comp_hasDerivAt (l := ψ) (f := fun s : ℝ => ((s, τ) : ℝ × ℝ)) y h1
    have hx2 : HasDerivAt (fun s => ψ (s, τ)) (fderiv ℝ φ (Φ (y, τ)) (1, 0)) y :=
      hφd.comp_hasDerivAt (l := φ) (f := fun s => Φ (s, τ)) y (hΦdx (y, τ))
    have ht1 : HasDerivAt (fun s => ψ (y, s)) (fderiv ℝ ψ (y, τ) (0, 1)) τ := by
      have h1 : HasDerivAt (fun s : ℝ => ((y, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) τ :=
        (hasDerivAt_const τ y).prodMk (hasDerivAt_id τ)
      exact hψd.comp_hasDerivAt (l := ψ) (f := fun s : ℝ => ((y, s) : ℝ × ℝ)) τ h1
    have ht2 : HasDerivAt (fun s => ψ (y, s)) (fderiv ℝ φ (Φ (y, τ)) (g' τ, 1)) τ :=
      hφd.comp_hasDerivAt (l := φ) (f := fun s => Φ (y, s)) τ (hΦd (y, τ))
    have hlin : fderiv ℝ φ (Φ (y, τ)) (g' τ, 1) =
        g' τ * fderiv ℝ φ (Φ (y, τ)) (1, 0) + fderiv ℝ φ (Φ (y, τ)) (0, 1) := by
      have : ((g' τ, 1) : ℝ × ℝ) = g' τ • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [this, map_add, map_smul, smul_eq_mul]
    exact ⟨hx1.unique hx2, (ht1.unique ht2).trans hlin⟩
  /- the three flat integrations by parts -/
  obtain ⟨iT1, iT2, eT⟩ := integral_mul_fderiv_snd_halfPlanes hUo haL haR ha hψ hψc hψU
  obtain ⟨iY1, iY2, iYJ, eY⟩ := integral_mul_fderiv_fst_halfPlanes hUo haL haR ha hψ hψc hψU hg'c
  obtain ⟨iB1, iB2, iBJ, eB⟩ := integral_mul_fderiv_fst_halfPlanes hUo hbL hbR hb hψ hψc hψU
    (w := fun _ => (1 : ℝ)) continuous_const
  /- the left-hand side in flat coordinates -/
  have hLHS : ∫ p, (A p.1 p.2 * fderiv ℝ φ p (0, 1) + B p.1 p.2 * fderiv ℝ φ p (1, 0)) =
      (∫ q, A (Φ q).1 (Φ q).2 * fderiv ℝ ψ q (0, 1)) -
        (∫ q, g' q.2 * A (Φ q).1 (Φ q).2 * fderiv ℝ ψ q (1, 0)) +
        ∫ q, 1 * B (Φ q).1 (Φ q).2 * fderiv ℝ ψ q (1, 0) := by
    calc ∫ p, (A p.1 p.2 * fderiv ℝ φ p (0, 1) + B p.1 p.2 * fderiv ℝ φ p (1, 0))
        = ∫ q, (A (Φ q).1 (Φ q).2 * fderiv ℝ φ (Φ q) (0, 1) +
            B (Φ q).1 (Φ q).2 * fderiv ℝ φ (Φ q) (1, 0)) :=
          (hcov fun p => A p.1 p.2 * fderiv ℝ φ p (0, 1) + B p.1 p.2 * fderiv ℝ φ p (1, 0)).symm
      _ = ∫ q, ((A (Φ q).1 (Φ q).2 * fderiv ℝ ψ q (0, 1) -
            g' q.2 * A (Φ q).1 (Φ q).2 * fderiv ℝ ψ q (1, 0)) +
            1 * B (Φ q).1 (Φ q).2 * fderiv ℝ ψ q (1, 0)) := by
          refine integral_congr_ae (ae_of_all _ fun q => ?_)
          obtain ⟨y, τ⟩ := q
          simp only
          rw [(hψd y τ).1, (hψd y τ).2]
          ring
      _ = _ := by
          have i12 : Integrable (fun q => A (Φ q).1 (Φ q).2 * fderiv ℝ ψ q (0, 1) -
              g' q.2 * A (Φ q).1 (Φ q).2 * fderiv ℝ ψ q (1, 0)) := iT1.sub iY1
          rw [integral_add i12 iB1, integral_sub iT1 iY1]
  /- pointwise chain rule off the interface -/
  have chainpt : ∀ (P Q : ℝ → ℝ → ℝ) (S O : Set (ℝ × ℝ)), IsOpen O → MapsTo Φ O S →
      ContDiffOn ℝ 1 (Function.uncurry P) S → ContDiffOn ℝ 1 (Function.uncurry Q) S →
      (∀ q ∈ O, A (Φ q).1 (Φ q).2 = P (Φ q).1 (Φ q).2 ∧ B (Φ q).1 (Φ q).2 = Q (Φ q).1 (Φ q).2) →
      ∀ y τ : ℝ, (y, τ) ∈ O →
        deriv (fun τ' => A (Φ (y, τ)).1 τ') (Φ (y, τ)).2 +
            deriv (fun ξ => B ξ (Φ (y, τ)).2) (Φ (y, τ)).1 =
          deriv (fun s => A (Φ (y, s)).1 (Φ (y, s)).2) τ -
            g' τ * deriv (fun s => A (Φ (s, τ)).1 (Φ (s, τ)).2) y +
            1 * deriv (fun s => B (Φ (s, τ)).1 (Φ (s, τ)).2) y := by
    intro P Q S O hO hOS hP hQ hAB y τ hyτ
    set p := Φ (y, τ) with hp
    have hOp : IsOpen (Φh '' O) := Φh.isOpenMap _ hO
    have hpO : p ∈ Φh '' O := ⟨(y, τ), hyτ, rfl⟩
    have hSn : S ∈ 𝓝 p := mem_of_superset (hOp.mem_nhds hpO) (by
      rintro _ ⟨q, hq, rfl⟩; exact hOS hq)
    have hPd : HasFDerivAt (Function.uncurry P) (fderiv ℝ (Function.uncurry P) p) p :=
      ((hP.contDiffAt hSn).differentiableAt one_ne_zero).hasFDerivAt
    have hQd : HasFDerivAt (Function.uncurry Q) (fderiv ℝ (Function.uncurry Q) p) p :=
      ((hQ.contDiffAt hSn).differentiableAt one_ne_zero).hasFDerivAt
    have hAP : Function.uncurry A =ᶠ[𝓝 p] Function.uncurry P := by
      filter_upwards [hOp.mem_nhds hpO] with p' hp'
      obtain ⟨q, hq, rfl⟩ := hp'
      exact (hAB q hq).1
    have hBQ : Function.uncurry B =ᶠ[𝓝 p] Function.uncurry Q := by
      filter_upwards [hOp.mem_nhds hpO] with p' hp'
      obtain ⟨q, hq, rfl⟩ := hp'
      exact (hAB q hq).2
    have hsl_t : HasDerivAt (fun s : ℝ => ((p.1, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have hsl_x : HasDerivAt (fun s : ℝ => ((s, p.2) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have e1 : deriv (fun τ' => A p.1 τ') p.2 = fderiv ℝ (Function.uncurry P) p (0, 1) := by
      have h := hPd.comp_hasDerivAt p.2 hsl_t
      refine (h.congr_of_eventuallyEq ?_).deriv
      exact (hsl_t.continuousAt.tendsto.eventually hAP).mono fun s hs => hs
    have e2 : deriv (fun ξ => B ξ p.2) p.1 = fderiv ℝ (Function.uncurry Q) p (1, 0) := by
      have h := hQd.comp_hasDerivAt p.1 hsl_x
      refine (h.congr_of_eventuallyEq ?_).deriv
      exact (hsl_x.continuousAt.tendsto.eventually hBQ).mono fun s hs => hs
    have hev_t : ∀ᶠ s in 𝓝 τ, (y, s) ∈ O :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hO.mem_nhds hyτ)
    have hev_x : ∀ᶠ s in 𝓝 y, (s, τ) ∈ O :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds hyτ)
    have e3 : deriv (fun s => A (Φ (y, s)).1 (Φ (y, s)).2) τ =
        g' τ * fderiv ℝ (Function.uncurry P) p (1, 0) + fderiv ℝ (Function.uncurry P) p (0, 1) := by
      have h := hPd.comp_hasDerivAt (l := Function.uncurry P) (f := fun s => Φ (y, s)) τ
        (hΦd (y, τ))
      rw [(h.congr_of_eventuallyEq (hev_t.mono fun s hs => (hAB _ hs).1)).deriv]
      have : ((g' τ, 1) : ℝ × ℝ) = g' τ • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      simp only
      rw [this, map_add, map_smul, smul_eq_mul]
    have e4 : deriv (fun s => A (Φ (s, τ)).1 (Φ (s, τ)).2) y =
        fderiv ℝ (Function.uncurry P) p (1, 0) := by
      have h := hPd.comp_hasDerivAt (l := Function.uncurry P) (f := fun s => Φ (s, τ)) y
        (hΦdx (y, τ))
      exact (h.congr_of_eventuallyEq (hev_x.mono fun s hs => (hAB _ hs).1)).deriv
    have e5 : deriv (fun s => B (Φ (s, τ)).1 (Φ (s, τ)).2) y =
        fderiv ℝ (Function.uncurry Q) p (1, 0) := by
      have h := hQd.comp_hasDerivAt (l := Function.uncurry Q) (f := fun s => Φ (s, τ)) y
        (hΦdx (y, τ))
      exact (h.congr_of_eventuallyEq (hev_x.mono fun s hs => (hAB _ hs).2)).deriv
    rw [e1, e2, e3, e4, e5]
    ring
  /- the classical part in flat coordinates -/
  have hNae : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), q.1 ≠ 0 := by
    have hN : (volume : Measure (ℝ × ℝ)) {q | q.1 = 0} = 0 := by
      have : {q : ℝ × ℝ | q.1 = 0} = {0} ×ˢ univ := by ext q; simp
      rw [this, Measure.volume_eq_prod, Measure.prod_prod]; simp
    rw [ae_iff]; simpa using hN
  have hOLo : IsOpen (U ∩ {q : ℝ × ℝ | q.1 < 0}) :=
    hUo.inter (isOpen_lt continuous_fst continuous_const)
  have hORo : IsOpen (U ∩ {q : ℝ × ℝ | 0 < q.1}) :=
    hUo.inter (isOpen_lt continuous_const continuous_fst)
  have hae_cl : (fun q => (deriv (fun τ => A (Φ q).1 τ) (Φ q).2 +
        deriv (fun ξ => B ξ (Φ q).2) (Φ q).1) * φ (Φ q)) =ᵐ[volume]
      fun q => (deriv (fun s => A (Φ (q.1, s)).1 (Φ (q.1, s)).2) q.2 * ψ q -
            g' q.2 * deriv (fun s => A (Φ (s, q.2)).1 (Φ (s, q.2)).2) q.1 * ψ q) +
            1 * deriv (fun s => B (Φ (s, q.2)).1 (Φ (s, q.2)).2) q.1 * ψ q := by
          filter_upwards [hNae] with q hq
          obtain ⟨y, τ⟩ := q
          by_cases hqU : (y, τ) ∈ U
          · rcases lt_or_gt_of_ne hq with h | h
            · have hc := chainpt AL BL {p | p ∈ V ∧ p.1 ≤ γ p.2} (U ∩ {q | q.1 < 0}) hOLo
                (fun q hq => hmapsL ⟨hq.1, show q.1 ≤ 0 from le_of_lt hq.2⟩) hAL hBL
                (fun q hq => ⟨(ha q hq.1).1 hq.2, (hb q hq.1).1 hq.2⟩) y τ ⟨hqU, h⟩
              rw [hc]; simp only [ψ]; ring
            · have hc := chainpt AR BR {p | p ∈ V ∧ γ p.2 ≤ p.1} (U ∩ {q | 0 < q.1}) hORo
                (fun q hq => hmapsR ⟨hq.1, show 0 ≤ q.1 from le_of_lt hq.2⟩) hAR hBR
                (fun q hq => ⟨(ha q hq.1).2 hq.2, (hb q hq.1).2 hq.2⟩) y τ ⟨hqU, h⟩
              rw [hc]; simp only [ψ]; ring
          · have h0 : ψ (y, τ) = 0 := image_eq_zero_of_notMem_tsupport fun h => hqU (hψU h)
            have h0' : φ (Φ (y, τ)) = 0 := h0
            simp only [h0, h0', mul_zero, sub_zero, add_zero]
  have i12 : Integrable (fun q => deriv (fun s => A (Φ (q.1, s)).1 (Φ (q.1, s)).2) q.2 *
      ψ q - g' q.2 * deriv (fun s => A (Φ (s, q.2)).1 (Φ (s, q.2)).2) q.1 * ψ q) :=
    iT2.sub iY2
  have hcl_int : Integrable
      (fun p => (deriv (fun τ => A p.1 τ) p.2 + deriv (fun ξ => B ξ p.2) p.1) * φ p) :=
    ((measurePreserving_shear hgc).integrable_comp_emb Φh.measurableEmbedding).mp
      ((i12.add iB2).congr hae_cl.symm)
  have hcl : ∫ p, (deriv (fun τ => A p.1 τ) p.2 + deriv (fun ξ => B ξ p.2) p.1) * φ p =
      (∫ q, deriv (fun s => A (Φ (q.1, s)).1 (Φ (q.1, s)).2) q.2 * ψ q) -
        (∫ q, g' q.2 * deriv (fun s => A (Φ (s, q.2)).1 (Φ (s, q.2)).2) q.1 * ψ q) +
        ∫ q, 1 * deriv (fun s => B (Φ (s, q.2)).1 (Φ (s, q.2)).2) q.1 * ψ q := by
    rw [← hcov fun p => (deriv (fun τ => A p.1 τ) p.2 + deriv (fun ξ => B ξ p.2) p.1) * φ p,
      integral_congr_ae hae_cl, integral_add i12 iB2, integral_sub iT2 iY2]
  /- the interface term -/
  have hcurve : ∫ t in I, (BR (γ t) t - BL (γ t) t - deriv γ t * (AR (γ t) t - AL (γ t) t)) *
        φ (γ t, t) =
      (∫ τ, 1 * ((Function.uncurry BR ∘ Φ) (0, τ) - (Function.uncurry BL ∘ Φ) (0, τ)) *
        ψ (0, τ)) -
      ∫ τ, g' τ * ((Function.uncurry AR ∘ Φ) (0, τ) - (Function.uncurry AL ∘ Φ) (0, τ)) *
        ψ (0, τ) := by
    rw [← integral_sub iBJ iYJ, setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      have : φ (γ t, t) = 0 := image_eq_zero_of_notMem_tsupport fun h => ht (hVI _ (hφV h))
      rw [this, mul_zero]]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ interior L
    · have e : Φ (0, t) = (γ t, t) := by simp only [Φ, zero_add, hgW t ht]
      simp only [Function.comp_apply, ψ, e, Function.uncurry_apply_pair, g', hg'W t ht]
      ring
    · have h1 : φ (γ t, t) = 0 := image_eq_zero_of_notMem_tsupport fun h => ht (hKtL ⟨_, h, rfl⟩)
      have h2 : ψ (0, t) = 0 := image_eq_zero_of_notMem_tsupport fun h => ht (hψU h).2
      simp only [h1, h2, mul_zero, sub_zero]
  refine ⟨hcl_int, ?_⟩
  rw [hLHS, hcl, hcurve, eT, eY, eB]
  ring

/-- **Interface formula across a `C¹` curve** (local form of the distributional
identity `A_t + B_x = (A_t + B_x)_{cl} + ([B] − γ' [A]) δ_C`). Let `V ⊆ ℝ²` be open, `I ⊆ ℝ` open
with `t ∈ I` for every `(x, t) ∈ V`, and `γ ∈ C¹(I)`; the curve `C = {(γ(t), t)}` splits `V` into
`V_l = {x < γ(t)}` and `V_r = {x > γ(t)}`. Let `A, B` agree on `V_l` with pieces `AL, BL` and on
`V_r` with pieces `AR, BR`, each `C¹` up to `C` on its closed side. Then for every compactly
supported `φ ∈ C¹` with `tsupport φ ⊆ V`,
`−∬ (A φ_t + B φ_x) = ∬ (A_t + B_x) φ + ∫_I ([B] − γ'(t) [A]) φ(γ(t), t) dt`,
with the classical part `A_t + B_x` taken pointwise off `C` and `[g] = g_r − g_l` at `(γ(t), t)`.
[uses: integral_interface_formula_aux] -/
theorem integral_interface_formula {V : Set (ℝ × ℝ)} (hV : IsOpen V) {I : Set ℝ}
    (hI : IsOpen I) {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ 1 γ I) (hVI : ∀ p ∈ V, p.2 ∈ I)
    {A B AL AR BL BR : ℝ → ℝ → ℝ}
    (hAL : ContDiffOn ℝ 1 (Function.uncurry AL) {p | p ∈ V ∧ p.1 ≤ γ p.2})
    (hAR : ContDiffOn ℝ 1 (Function.uncurry AR) {p | p ∈ V ∧ γ p.2 ≤ p.1})
    (hBL : ContDiffOn ℝ 1 (Function.uncurry BL) {p | p ∈ V ∧ p.1 ≤ γ p.2})
    (hBR : ContDiffOn ℝ 1 (Function.uncurry BR) {p | p ∈ V ∧ γ p.2 ≤ p.1})
    (hA : ∀ p ∈ V, (p.1 < γ p.2 → A p.1 p.2 = AL p.1 p.2) ∧
      (γ p.2 < p.1 → A p.1 p.2 = AR p.1 p.2))
    (hB : ∀ p ∈ V, (p.1 < γ p.2 → B p.1 p.2 = BL p.1 p.2) ∧
      (γ p.2 < p.1 → B p.1 p.2 = BR p.1 p.2))
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V) :
    -∫ p, (A p.1 p.2 * fderiv ℝ φ p (0, 1) + B p.1 p.2 * fderiv ℝ φ p (1, 0)) =
      (∫ p, (deriv (fun τ => A p.1 τ) p.2 + deriv (fun ξ => B ξ p.2) p.1) * φ p) +
        ∫ t in I, (BR (γ t) t - BL (γ t) t - deriv γ t * (AR (γ t) t - AL (γ t) t)) *
          φ (γ t, t) := by
  exact (integral_interface_formula_aux hV hI hγ hVI hAL hAR hBL hBR hA hB hφ hφc hφV).2

/-! ### Slices from a distributional inequality -/

/-! ### Burgers' equation -/

/-! ### Strong and weak solutions of `g(u)_t + f(u)_x = 0`

The general law `[g(u)]_t + [f(u)]_x = 0` on `ℝ × (0, ∞)` with `u(x, 0) = φ(x)` (density `g(u)`,
flux `f(u)`; `g = id` is the law of `IsIntegralSolution`). Joint regularity is stated for
`Function.uncurry u`; the class `C¹(ℝ × [0, ∞))` is
`ContDiffOn ℝ 1 (Function.uncurry u) {p | 0 ≤ p.2}` (one-sided derivatives at `t = 0`). The test
class `C_c^∞(ℝ × [0, ∞))` is realised as restrictions of `η ∈ C_c^∞(ℝ²)`.
Reference: `PDE/Equations/Hyperbolic/ConservationLawStrongWeak.lean` and
`ConservationLawStrongWeakHalfPlane.lean` (namespace `Hyperbolic.GeneralConservationLaw`). -/

/-- [tbnode: ref:54a6d43efe99e732c38e2e8e] **Strong solution** of `[g(u)]_t + [f(u)]_x = 0`,
`u(·, 0) = φ`, in the textbook class `u ∈ C¹(ℝ × [0, ∞))`: `u` is `C¹` on the closed half-plane
`{t ≥ 0}`, `∂_t g(u(x, t)) + ∂_x f(u(x, t)) = 0` at every point with `t > 0`, and
`u(x, 0) = φ(x)` for every `x`.
Encoding: curried `u x t` with slice derivatives; a `Prop` structure (constructor = verify the
clauses, projections = use them).
Reference: `Hyperbolic.GeneralConservationLaw.IsStrongSolutionHalfPlane`
(`PDE/Equations/Hyperbolic/ConservationLawStrongWeakHalfPlane.lean`, lines 122–125). -/
structure IsStrongSolution (g f φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- The uncurried form of `u` is continuously differentiable on `{p : ℝ × ℝ | 0 ≤ p.2}`. -/
  contDiffOn : ContDiffOn ℝ 1 (Function.uncurry u) {p : ℝ × ℝ | 0 ≤ p.2}
  /-- For every `x t`, if `t` is positive, then `deriv (fun τ => g (u x τ)) t + deriv (fun ξ => f
  (u ξ t)) x` vanishes. -/
  pde : ∀ x t, 0 < t → deriv (fun τ => g (u x τ)) t + deriv (fun ξ => f (u ξ t)) x = 0
  /-- For every `x`, `u x 0` equals `φ x`. -/
  init : ∀ x, u x 0 = φ x

/-- [tbnode: ref:84a6f9879782b58393c19f44] **Weak solution** of `[g(u)]_t + [f(u)]_x = 0` with
initial data `φ`: `u` is a.e.-strongly measurable on `{t > 0}`, locally bounded there (bounded on
`K ∩ {t > 0}` for every compact `K`), and for every `η ∈ C_c^∞(ℝ²)`
`∬_{t>0} (g(u) η_t + f(u) η_x) dx dt + ∫ g(φ(x)) η(x, 0) dx = 0`.
For continuous `g, f` measurability and local boundedness make `g(u)`, `f(u)` locally integrable
on `{t ≥ 0}`, so no separate integrability clause is needed. With `g = id` and a globally bounded
`u` this is `IsIntegralSolution f φ u`. Values of `u` at `t ≤ 0` are irrelevant.
Reference: `Hyperbolic.GeneralConservationLaw.IsWeakSolution` with `WeakIdentity` inlined
(`PDE/Equations/Hyperbolic/ConservationLawStrongWeak.lean`, lines 47–60). -/
structure IsWeakSolution (g f φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- `Function.uncurry u` is almost everywhere strongly measurable with respect to
  `volume.restrict {p : ℝ × ℝ | 0 < p.2}`. -/
  measurable : AEStronglyMeasurable (Function.uncurry u) (volume.restrict {p : ℝ × ℝ | 0 < p.2})
  /-- For every `K : Set (ℝ × ℝ)`, if `K` is compact, then there exists `C` such that for every `p
  ∈ K`, if `p.2` is positive, then the absolute value of `u p.1 p.2` is bounded above by `C`. -/
  locallyBounded : ∀ K : Set (ℝ × ℝ), IsCompact K → ∃ C, ∀ p ∈ K, 0 < p.2 → |u p.1 p.2| ≤ C
  /-- The conservation law for density `g u` and flux `f u` holds against smooth compactly
  supported tests, with initial density `g ∘ φ`. -/
  weak : ∀ η : ℝ × ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
    (∫ p in {p : ℝ × ℝ | 0 < p.2},
        (g (u p.1 p.2) * fderiv ℝ η p (0, 1) + f (u p.1 p.2) * fderiv ℝ η p (1, 0))) +
      ∫ x, g (φ x) * η (x, 0) = 0

/-! ### The integral conservation law and its differential form -/

/-! ### Concave traffic fluxes and the "red light turns green" rarefaction -/

/-- **Standard traffic-flow flux**: jam density `ρj > 0`, `Q ∈ C²(ℝ)` strictly concave on
`[0, ρj]`, and a critical density `ρm ∈ (0, ρj)` with `Q'(ρm) = 0` (the road capacity is then
`q_m = Q(ρm)`, `IsTrafficFlux.isMaxOn`). Constructor from the physical data `Q(0) = Q(ρj) = 0`:
`exists_isTrafficFlux`.

Encoding: a `Prop` structure over ambient Mathlib predicates; every traffic-flow statement of the
concave theory takes exactly these five clauses, and a concrete flux (e.g. `Q = ρ(1 − ρ)`) enters by
checking them. `ρm` is a parameter rather than a field, so callers name the critical density.
Reference: `Hyperbolic.ConcaveFlux.Standard` (`ConcaveFluxRarefaction.lean`).
Reuse rationale: the standing hypotheses of every Lighthill–Whitham–Richards traffic problem with a
concave flux (red light, green light, bottlenecks, capacity measurements). -/
structure IsTrafficFlux (Q : ℝ → ℝ) (ρj ρm : ℝ) : Prop where
  /-- `ρj` is positive. -/
  jam_pos : 0 < ρj
  /-- `Q` is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 Q
  /-- The traffic flux is strictly concave between zero density and jam density. -/
  strictConcaveOn : StrictConcaveOn ℝ (Icc 0 ρj) Q
  /-- `ρm` belongs to `Ioo 0 ρj`. -/
  critical_mem : ρm ∈ Ioo 0 ρj
  /-- The derivative of `Q` at `ρm` vanishes. -/
  deriv_critical : deriv Q ρm = 0

namespace IsTrafficFlux

variable {Q : ℝ → ℝ} {ρj ρm : ℝ}

end IsTrafficFlux

end ConservationLaw

end Library

namespace Library

namespace ConservationLaw

open Set Function

/-- A **classical solution** of `uₜ + a(u) uₓ = 0` on the strip `ℝ × [0, T)` with data
`u(·, 0) = f`: `u` is jointly `C¹` on `ℝ × [0, T)` (one-sided at `t = 0`), the equation holds at
every interior point `0 < t < T` (slice derivatives), and `u(x, 0) = f(x)`.
Encoding: a `Prop` structure of ambient fields in the curried `u x t` convention of L59
(regularity of `Function.uncurry u`), the strip analogue of `ConservationLaw.IsStrongSolution`;
the velocity `a` is a plain function (`a = id` is Burgers' equation `uₜ + uuₓ = 0`).
Reference: `Hyperbolic.IsClassicalSolution`
(`PDE/Equations/Hyperbolic/GeneralFluxCharacteristics.lean`, lines 40–45). -/
structure IsClassicalSolution (a f : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- `u` is jointly `C¹` on `ℝ × [0, T)`. -/
  contDiffOn : ContDiffOn ℝ 1 (uncurry u) (univ ×ˢ Ico 0 T)
  /-- `uₜ + a(u) uₓ = 0` for `0 < t < T`. -/
  pde : ∀ x t, 0 < t → t < T →
    deriv (fun τ => u x τ) t + a (u x t) * deriv (fun ξ => u ξ t) x = 0
  /-- `u(x, 0) = f(x)`. -/
  init : ∀ x, u x 0 = f x

namespace IsClassicalSolution

variable {a f : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}

end IsClassicalSolution

end ConservationLaw

end Library

namespace Library

namespace ConservationLaw

open Set Function Filter Topology

/-! ### The characteristic map `ζ ↦ ζ + t g(ζ)` -/

/-! ### Existence by characteristics -/

namespace IsClassicalSolution

variable {a f : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}

end IsClassicalSolution

end ConservationLaw

end Library

namespace Library


end Library

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Interval

namespace Library


end Library

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Library


end Library

namespace Library

namespace ConservationLaw

open Set Filter Topology Function

/-! ### The implicit formula `u = g(x − t F'(u))` -/

end ConservationLaw

end Library

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Library

namespace ConservationLaw

/-! ### The general law `g(u)_t + f(u)_x = 0`: a.e. congruence, two- and three-state waves -/

/-! ### Integral solutions tested against `C¹` functions -/

/-- [tbnode: ref:121374f93cb37ada986a25c5] **Integral solution tested against `C¹` functions** of
`u_t + F(u)_x = 0` on `ℝ × (0, ∞)` with initial data `g`: `u` is a.e. strongly measurable and
locally bounded on `{t > 0}` (bounded on `K ∩ {t > 0}` for every compact `K`), and
`∬_{t>0} (u φ_t + F(u) φ_x) dx dt + ∫ g(x) φ(x, 0) dx = 0` for every compactly supported
`φ ∈ C¹(ℝ²)`.

Encoding: a `Prop` structure with the field shapes of `Library.ConservationLaw.IsWeakSolution`
(same local-boundedness clause, curried `u x t`), differing only in the test class `C¹_c` instead
of `C_c^∞` (the textbook class of Evans §3.4.1 for piecewise smooth solutions); the exit
`IsIntegralSolutionC1.isWeakSolution` hands it to the whole `IsWeakSolution` API (jump condition,
interior identity). Unlike `Library.ConservationLaw.IsIntegralSolution`, no global bound is
required.
Reference: `Hyperbolic.IsIntegralSolutionC1` (`IntegralSolutionC1.lean`, lines 42–48). -/
structure IsIntegralSolutionC1 (F g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- `Function.uncurry u` is almost everywhere strongly measurable with respect to
  `volume.restrict {p : ℝ × ℝ | 0 < p.2}`. -/
  measurable : AEStronglyMeasurable (Function.uncurry u) (volume.restrict {p : ℝ × ℝ | 0 < p.2})
  /-- For every `K : Set (ℝ × ℝ)`, if `K` is compact, then there exists `C` such that for every `p
  ∈ K`, if `p.2` is positive, then the absolute value of `u p.1 p.2` is bounded above by `C`. -/
  locallyBounded : ∀ K : Set (ℝ × ℝ), IsCompact K → ∃ C, ∀ p ∈ K, 0 < p.2 → |u p.1 p.2| ≤ C
  /-- The conservation law holds against compactly supported $C^1$ spacetime tests, with initial
  trace `g` contributing the boundary term at time zero. -/
  weak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∫ p in {p : ℝ × ℝ | 0 < p.2},
        (u p.1 p.2 * fderiv ℝ φ p (0, 1) + F (u p.1 p.2) * fderiv ℝ φ p (1, 0))) +
      ∫ x, g x * φ (x, 0) = 0

/-! ### Conservation of mass -/

/-! ### The `L²` energy of classical solutions -/

/-! ### Kružkov entropy pairs -/

/-! ### Characteristics for solutions continuous up to `t = 0` -/


/-! ### Slice primitives: distributional identities from time-slice primitives -/

end ConservationLaw

end Library

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Library

namespace ConservationLaw

/-! Space translations of integral and entropy solutions. -/

end ConservationLaw

end Library

namespace Library

namespace ConservationLaw

/-! Burgers' equation `u_t + (u²/2)_x = 0` with the decreasing ramp datum `φ_a = a` (`x ≤ 0`),
`a(1 − x)` (`0 < x < 1`), `0` (`x ≥ 1`), `a > 0`: compression of characteristics, focusing at
`(1, 1/a)` and the shock `x = (1 + at)/2`; the entropy solution written by its region formulas.
Reference: `PDE/Equations/Hyperbolic/BurgersDecreasingRamp.lean`. -/

namespace BurgersDecreasingRamp

open Set Filter Topology MeasureTheory

end BurgersDecreasingRamp

end ConservationLaw

end Library

namespace Library

namespace ConservationLaw

open Set Function Filter Topology

/-! ### The characteristic map `ζ ↦ ζ + t g(ζ)` for either sign of `t` -/

/-! ### Implicit differentiation of a characteristic label -/

/-! ### Uniqueness and global classical solutions -/

end ConservationLaw

end Library

/-! ### Burgers-type equations `uₜ + c u uₓ = 0` with affine data `u(x, 0) = α x + β`

Straight characteristics `X(t) = ξ + t c (αξ + β)` (`AffineBurgers.char`), the label inverting the
characteristic map (`AffineBurgers.label`), the explicit solution `u(x, t) = (αx + β)/(1 + cαt)`
(`AffineBurgers.sol`), the classical-solution package, uniqueness, and the breaking time
`T_* = −1/(cα)` when `cα < 0`. Adapted from `PDE/Equations/Hyperbolic/BurgersAffineData.lean`. -/

namespace Library

namespace ConservationLaw

namespace AffineBurgers

open Set Filter Topology Function

variable {c α β : ℝ}

end AffineBurgers

namespace IsClassicalSolution

end IsClassicalSolution

end ConservationLaw

end Library

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Library

/-! ### Oleinik admissibility, self-similar entropy solutions of nonconvex Riemann problems, the quarter-plane problem -/


end Library

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Library

namespace ConservationLaw

/-! ### Riemann problems: the two-state jump iff, reflection, a Burgers fan cut on its left -/

/-- **Reflection of an integral solution.** If `u` is an integral solution of
`u_t + F(u)_x = 0` with datum `g`, then `v(x,t) = u(−x,t)` is an integral solution of
`v_t + (−F)(v)_x = 0` with datum `x ↦ g(−x)`. No regularity of `F` is needed. Turns every
one-sided wave theorem (fans truncated on the right, shocks entering from the left, half-line
problems) into its mirror image.
[uses: Library.ConservationLaw.IsIntegralSolution] -/
theorem IsIntegralSolution.comp_neg {F g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsIntegralSolution F g u) :
    IsIntegralSolution (fun v => -F v) (fun x => g (-x)) (fun x t => u (-x) t) := by
  set T : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ) with hT
  have hTapp : ∀ p : ℝ × ℝ, T p = (-p.1, p.2) := fun p => rfl
  have hS : MeasurableSet {p : ℝ × ℝ | 0 < p.2} := measurableSet_lt measurable_const measurable_snd
  have hmp : MeasurePreserving T (volume.restrict {p : ℝ × ℝ | 0 < p.2})
      (volume.restrict {p : ℝ × ℝ | 0 < p.2}) := by
    have h0 : MeasurePreserving T (volume : Measure (ℝ × ℝ)) volume :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
    have := h0.restrict_preimage_emb T.measurableEmbedding {p : ℝ × ℝ | 0 < p.2}
    have hpre : T ⁻¹' {p : ℝ × ℝ | 0 < p.2} = {p : ℝ × ℝ | 0 < p.2} := by
      ext p; simp [hTapp]
    rwa [hpre] at this
  refine ⟨?_, ?_, ?_⟩
  · exact h.measurable.comp_measurePreserving hmp
  · obtain ⟨C, hC⟩ := h.bounded
    exact ⟨C, fun x t ht => hC _ t ht⟩
  · intro φ hφs hφc
    set L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearEquiv.neg ℝ (M := ℝ)).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) with hL
    have hLapp : ∀ p : ℝ × ℝ, L p = (-p.1, p.2) := fun p => rfl
    set ψ : ℝ × ℝ → ℝ := φ ∘ L with hψ
    have hψs : ContDiff ℝ ∞ ψ := hφs.comp L.contDiff
    have hψc : HasCompactSupport ψ := hφc.comp_homeomorph L.toHomeomorph
    have key := h.weak ψ hψs hψc
    have hψ_d : ∀ (x t : ℝ) (v : ℝ × ℝ), fderiv ℝ ψ (-x, t) v = fderiv ℝ φ (x, t) (-v.1, v.2) :=
      fun x t v => by
        rw [hψ, ContinuousLinearEquiv.comp_right_fderiv]
        simp [hLapp]
    have h1 : ∫ p in {p : ℝ × ℝ | 0 < p.2},
        (u (-p.1) p.2 * fderiv ℝ φ p (0, 1) + -F (u (-p.1) p.2) * fderiv ℝ φ p (1, 0)) =
        ∫ p in {p : ℝ × ℝ | 0 < p.2},
          (u p.1 p.2 * fderiv ℝ ψ p (0, 1) + F (u p.1 p.2) * fderiv ℝ ψ p (1, 0)) := by
      rw [← hmp.integral_comp' (fun p : ℝ × ℝ =>
        u p.1 p.2 * fderiv ℝ ψ p (0, 1) + F (u p.1 p.2) * fderiv ℝ ψ p (1, 0))]
      refine setIntegral_congr_fun hS (fun p _ => ?_)
      have e1 := hψ_d p.1 p.2 (0, 1)
      have e2 := hψ_d p.1 p.2 (1, 0)
      have e3 : fderiv ℝ φ (p.1, p.2) (-1, 0) = -fderiv ℝ φ (p.1, p.2) (1, 0) := by
        rw [← map_neg]; simp
      simp only [hTapp, neg_zero] at e1 e2 ⊢
      rw [e1, e2, e3]
      ring
    have h2 : ∫ x, g (-x) * φ (x, 0) = ∫ x, g x * ψ (x, 0) := by
      rw [← integral_neg_eq_self (fun x => g x * ψ (x, 0)) volume]
      congr 1; ext x
      simp [hψ, hLapp]
    rw [h1, h2]
    exact key

/-! ### Oleinik's condition, fan inverses and composite waves of nonconvex fluxes -/

/-! ### The cubic flux `v³/3` (`u_t + u² u_x = 0`): the fan `0 → 1` and the jump `uL → 0`

The flux is written inline, `fun v : ℝ => v ^ 3 / 3`. -/

end ConservationLaw

end Library

namespace Library

open Set Filter Topology MeasureTheory intervalIntegral Function


end Library

namespace Library

namespace ConservationLaw

open Set Function Filter Topology

/-! ### Crossing times of the characteristics `ζ ↦ ζ + t g(ζ)` -/

/-! ### Classical solutions and the characteristic map: injectivity, global solutions -/

end ConservationLaw

end Library

namespace Library

namespace ConservationLaw

open Set Function

/-! ### Meeting characteristics: the slope criterion -/

end ConservationLaw

end Library

open Set Filter Topology MeasureTheory Function
open scoped ContDiff

namespace Library

namespace ConservationLaw

/-! ### The characteristic speed and the characteristic map -/

/-! ### Implicit differentiation of `z = f(x − y a(z))`

The relation is spelled time-first, `f (x - y * a (z x y))`, as the Library's characteristic map
`ζ + t g(ζ)`, `implicitSolution_*` (`x − t F'(u)`) and `implicit_eq_of_continuousOn` conclude it,
so the implicit equation of a solution feeds these lemmas without commuting products. -/

/-! ### Characteristic labels `ζ + t g(ζ) = x` -/

/-! ### Time reversal and the implicit equation, interior regularity

Hypotheses unbundled as in `Library.ConservationLaw.eq_along_characteristic_of_continuousOn`: joint `C¹` on `ℝ × (0, T)`, the
equation for `0 < t < T`, and for the implicit equation continuity on `ℝ × [0, T)` and the datum
`hinit`. An `IsClassicalSolution a f T u` supplies them by `hu.contDiffOn.continuousOn`,
`hu.contDiffOn.mono (fun _ hp => ⟨hp.1, hp.2.1.le, hp.2.2⟩)`, `hu.pde`, `hu.init`. -/

/-! ### Classical solutions: uniqueness and the affine breaking time -/

/-! ### Solutions continuous up to `t = 0` and `C¹` for `t > 0`

Hypotheses unbundled as in `Library.ConservationLaw.eq_along_characteristic_of_continuousOn`
(continuity on `ℝ × [0, T)`, joint `C¹` on `ℝ × (0, T)`, the equation for `0 < t < T`); unlike
there, the datum is an explicit `f` with `hinit : ∀ x, u x 0 = f x`, so that slopes `f'(ξ)` and
speeds `(a ∘ f)'` are stated in the caller's datum. A caller of
`eq_along_characteristic_of_continuousOn` rewrites `u ξ 0 = f ξ` with `hinit`. -/

/-! ### Convex fluxes and classical solutions: slopes, lifespan, gradient blow-up

Classical solutions `IsClassicalSolution (deriv f) φ T u` of `u_t + f(u)_x = 0` in quasilinear
form `u_t + f'(u) u_x = 0`. The uniform hypotheses of the reference (`f'' ≥ θ > 0`,
`φ' ≤ −δ < 0`) are stated at the one characteristic used; callers with uniform bounds pass
`hconv (φ ξ)`, `hφ' ξ`. A hypothesis `φ'(ξ) ≠ 0` already makes `φ` differentiable at `ξ`
(`differentiableAt_of_deriv_ne_zero`). An `IsClassicalSolution` gives the interior hypotheses of
the previous section by `hu.contDiffOn.continuousOn` and `hu.contDiffOn.mono`. -/

/-! ### Weak solutions on the whole plane -/

end ConservationLaw

end Library

namespace Library

namespace ConservationLaw

open Set Filter Topology Function
open scoped ContDiff

/-! ### Candidate breakdown times of the characteristic map `ζ ↦ ζ + t g(ζ)` -/

/-! ### Classical solutions: the Jacobian stays positive on the strip -/

/-! ### The characteristic solution where the characteristic maps are injective -/

/-! ### Affine data `u(x, 0) = αx + β`: the non-breaking case `cα ≥ 0`, the collapse time -/

namespace AffineBurgers

variable {c α β : ℝ}

end AffineBurgers

/-! ### The quadratic speed `uₜ + u² uₓ = 0` with data `u(x, 0) = x`

The characteristic from `ξ` is `x = ξ + t ξ²` (the Library form `ξ + t a(f ξ)` with `a = (·)²`,
`f = id`), carrying `u = ξ`; eliminating `ξ` solves `t ξ² + ξ − x = 0`, of discriminant
`1 + 4tx`. -/


namespace QuadraticSpeed

end QuadraticSpeed

end ConservationLaw

end Library

namespace Library

open Set Filter Topology Function

namespace ConservationLaw

/-! ### The projective symmetry of Burgers' equation: `v(x, t) = α(t)[x + u(α(t) x, β(t))]`,
`α(t) = 1/(1 + t)`, `β(t) = t/(1 + t)` (scaled shift written inline) -/

namespace BurgersProjective

/-! ### Chain rules and the residual of a scaled shift -/

variable {a b : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} {L : ℝ × ℝ →L[ℝ] ℝ} {x t a' b' : ℝ}
  {Tset : Set ℝ}

/-! ### The coefficients `α(t) = 1/(1 + t)`, `β(t) = t/(1 + t)` -/

/-- The coefficient `α(t) = 1/(1 + t)` of the projective Burgers transform: the solution of
`α' = −α²`, `α(0) = 1`.
Encoding: a plain function (Mathlib's total division, junk value at `t = −1`).
Reference: `Hyperbolic.BurgersProjective.alpha` (`BurgersProjectiveTransform.lean`, line 102). -/
noncomputable def alpha (t : ℝ) : ℝ := 1 / (1 + t)

/-- The coefficient `β(t) = t/(1 + t)` of the projective Burgers transform: the solution of
`β' = α²`, `β(0) = 0`.
Encoding: a plain function (Mathlib's total division, junk value at `t = −1`).
Reference: `Hyperbolic.BurgersProjective.beta` (`BurgersProjectiveTransform.lean`, line 105). -/
noncomputable def beta (t : ℝ) : ℝ := t / (1 + t)

/-- [tbnode: ref:99c46b85709fae5a97794f81] `α(0) = 1/(1 + 0) = 1`.
Reference: `Hyperbolic.BurgersProjective.alpha_zero` (`BurgersProjectiveTransform.lean`,
line 107). [uses: alpha] -/
@[simp] theorem alpha_zero : alpha 0 = 1 := by simp [alpha]

/-- [tbnode: ref:a843a1686b9bcbf8c4b9d75d] `β(0) = 0/(1 + 0) = 0`.
Reference: `Hyperbolic.BurgersProjective.beta_zero` (`BurgersProjectiveTransform.lean`,
line 109). [uses: beta] -/
@[simp] theorem beta_zero : beta 0 = 0 := by simp [beta]

/-! ### The projective transform of a Burgers solution -/

end BurgersProjective

end ConservationLaw

end Library
