import PDEResLib.KineticTheory.Equations.Landau.Implosion.LocalExistence.Theorem101
import PDEResLib.KineticTheory.Equations.Landau.Implosion.LocalExistence.Lemma104
import PDEResLib.KineticTheory.Equations.Landau.Implosion.LocalExistence.Lemma105
import PDEResLib.KineticTheory.Equations.Landau.Implosion.LocalExistence.ComparisonCoeff
import PDEResLib.KineticTheory.Equations.Landau.Implosion.LocalExistence.ComparisonCont
import PDEResLib.KineticTheory.Equations.Landau.Implosion.LocalExistence.Comparison
import PDEResLib.KineticTheory.Equations.Landau.Implosion.LocalExistence.BarrierAux
import PDEResLib.KineticTheory.Equations.Landau.Implosion.LocalExistence.Barrier

/-!
# Local well-posedness (BCGJVY §10, Appendix C.4)

BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981.

## Contents

* `exists_global_of_continuation` (proved): the abstract continuation principle. If solutions on
  `[0, T)` are local in time, unique, exist for short times, and extend past every finite `T`
  (continuation criterion + a priori bound), then a global solution exists.
* `IsAugmentedSolutionOn`: classical solutions on `[0, T)` of the augmented equation (10.1)
  `(∂_s + T + d_M − (3/2)c̄_v)F̃ = ε_s⁻¹(L_M F̃ + N(F̃, F̃)) − M₁^{−1/2}E_M
  + g · F_M(K_k(W₁ + A₂(W₁) − F_E(F̃)))`, `g ∈ {0, 1}`; for `g = 0` it is the perturbation
  equation (2.23b).
* `LandauLocalWellPosed` (a `Prop`, **assumed**): **Theorem 10.1** (local existence with (10.6),
  uniqueness, continuation criterion (10.7)) and, since 2026-11-16, what §10.2–10.4 and
  Remark 10.3 give beyond its statement: persistence of regularity (solutions are restrictions
  of `IsRegularFamily` families) and uniform higher-order bounds (10.77) in space and time,
  uniform over bounded data `F̃(0)` and the ball of inputs `W₁` (integration round 4); the
  content for named constants is `LWPHolds`; `local_wellposed` restates it.
* `augmented_global` (proved from `LWPHolds` and `exists_global_of_continuation`):
  global existence for (10.1) under an a priori bound `sup ‖F̃‖_{Y^{k_L}_{η̄}} ≤ ζ < ζ₂` (the
  argument
  of BCGJVY §9.4, after (9.40)).
* `gaussian_lower_bound`: **Proposition 10.2** (positivity and the Gaussian lower bound
  (10.10)), proved from `gaussBarrier_subsolution` (the barrier computation; proved 2026-11-16)
  and `landau_comparison` (the comparison/maximum principle; from the helper
  `landau_comparison_barrier`, proved).
* `deltaW` (the weighted Laplacian (10.24)); `deltaW_inner` (proved), `deltaW_inner_k` (from the
  `sorry` helper `deltaW_inner_k_pos`, `k ≥ 1`): **Lemma 10.4** (10.25a)–(10.25b), App. C.4.
* `parabolicity`: **Lemma 10.5**, proved from Lemma 5.1 and the weighted Sobolev embedding in `X`
  `lwp_slice_L2_le` (`diffMatrix_perturb_le`).
* `phase_pointwise_le` (proved): the pointwise weighted Sobolev embedding in phase space,
  `|G(X, V)|² ≲ ⟨X⟩^{−(η+3)} C̄_s(X)^{−3} ‖G‖²_{Yᵏ_η}` (`k ≥ 6`), from the pointwise bound on the
  velocity cube `V + C̄_s(X)[0,1]³` (`lwp_pointwise_cubeV`) and `SliceEmb.slice_Dab_L2_le`.

Section 10 works with the critical weight `η̄` only and with the parameter `ν` of Theorem 6.3
(`P.ν`).

## Deviation

The paper's solutions are in `L∞(0, T; Yᵏ_{η̄}) ∩ L²(0, T; Yᵏ_{Λ,η̄})`; here solutions are classical
(phase-regular at each time, differentiable in `s`), which BCGJVY obtain for data in `⋂ₖ Yᵏ_{η̄}`
(Remark 10.3). Uniqueness is stated among solutions obeying the smallness `‖F̃‖_{Y^{k_L}_{η̄}} ≤ ζ₁`
(the class in which the contraction of §10.3 is performed).

Further deviations, found by the final statement audit (2026-11-18) and disclosed here:
* **Velocity moments.** The solution class (`IsAugmentedSolutionOn`, via `IsPhaseRegular`) and the
  regular families of the persistence clause (`IsRegularFamily`) carry all polynomial velocity
  weights `⟨V⟩^m`. The paper's `Yᵏ_{η̄}` (2.29) has none, and §10 does not prove velocity moments of
  `F̃`; their propagation is standard for hard potentials (weighted energy estimates), but it is
  beyond §10. The assumption is stronger than §10 in this respect.
* **Standard arguments behind the clauses.** Uniqueness and persistence are asserted for every
  classical solution in the class `≤ ζ₁`, while §10.3 proves uniqueness in
  `L∞Yᵏ ∩ L²Yᵏ_Λ` (a short weak–strong argument bridges the two); the constants are uniform over
  all siblings `B'` (any `R₀ ≥ 1`), which the paper's "absolute constants" leave implicit.
* **Existence time.** The local existence clause asserts only some `T > 0` (changed 2026-11-18,
  user-approved; before: `T = c·min(ε₀, 1)`). The paper states `T ≍ min{ε₀, 1}`, but its proof
  (10.73a) gives `T^{2/(2+γ)} = min{C̄₃²ε₀ζ₁², 1}`, i.e. `T ≍ min{ε₀, 1}^{1+γ/2}`: an erratum in the
  paper's statement, irrelevant here since only `T > 0` is used (`augmented_global`). The constant
  `c > 0` of `LWPHolds` is now unused; it is kept so that the signatures of the many helpers taking
  `LWPHolds H ζ₁ ζ₂ c Cb` stay unchanged.
-/
