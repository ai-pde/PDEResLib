# Hypocoercivity

Abstract $L^2$ hypocoercivity for linear evolution equations

$$\partial_t f = (L - T) f$$

on a Hilbert space $H$ over `𝕜` (`RCLike`). Here $L$ is a dissipative operator (in kinetic
theory, the linearized collision operator) whose null space $U$ carries the conserved quantities,
$P$ is the orthogonal projection onto $U$, and $T$ is a skew-symmetric, possibly unbounded,
transport operator. Neither $L$ nor $T$ alone forces decay; together they give exponential
decay, provided the transport mixes the conserved directions with the dissipated ones.

The method follows Dolbeault, Mouhot and Schmeiser [DMS09, DMS15]: decay is proved for a modified
entropy $\tfrac12\|f\|^2 + \varepsilon \operatorname{Re}\langle (A + K) f, f \rangle$ built from a
*compensator* $A$ and an optional macroscopic term $K = PKP$. The folder generalizes [DMS15] in
three directions:

* **no parity condition** — $PTP \neq 0$ is allowed, as for equations with several
  conservation laws such as the linearized Boltzmann equation;
* **an abstract compensator** — any pair $(A, K)$ satisfying the structure
  `LinearPMap.IsHypocoerciveCompensator` works, so the DMS compensator, a Kawashima-type term and
  Guo's micro–macro interaction functional are all instances of one theorem;
* **degenerate dissipation** — the microscopic coercivity is measured by an arbitrary seminorm,
  which covers soft potentials.

## Main definitions

* `LinearPMap.compensator S`: the bounded operator $(1 + S^*S)^{-1}S^*$ for any densely defined
  operator $S$, together with `LinearPMap.compCompensator S` $= S\,(1 + S^*S)^{-1}S^*$.
* `LinearPMap.macroscopicCompensator T U`: the compensator of the off-diagonal transport
  $(1 - P)TP$; it reduces to the [DMS15] compensator when $PTP = 0$.
* `Submodule.orthogonalSeminorm U`: the seminorm $f \mapsto \|f - Pf\|$.
* `LinearPMap.IsHypocoerciveCompensator T U m A K k β γ λM`: the abstract hypotheses on a
  compensator $A$ and a macroscopic term $K$, relative to a microscopic seminorm $m$: range and
  domain conditions, bounds on the pairing with $T$, and macroscopic coercivity with constant
  $\lambda_M$.
* `ContinuousLinearMap.modifiedEntropyOperator`: the operator $\tfrac12 + \varepsilon(A + K)$ of
  the modified entropy.
* `lp.diagonal` and `C0Semigroup.diagonal`: diagonal operators and semigroups on
  $\ell^2(\iota; H)$, used to assemble Fourier modes.
* `Hypocoercivity.decayIntegral m c τ F`: the weighted integral
  $\int |\xi|^{2m} e^{-2c\tau\rho(\xi)} F(\xi)\,d\xi$, $\rho(\xi) = |\xi|^2/(1 + |\xi|^2)$, which
  controls $m$ derivatives of the solution on $\mathbb{R}^d$.

## Main results

* `C0Semigroup.norm_apply_le_of_hypocoercive_compensator`: **hypocoercive decay.** If the
  generator agrees with $L - T$ on a core, $(A, K)$ is a hypocoercive compensator, $L$ is
  microscopically coercive and an auxiliary bound holds, then
  $\|S(t) f\| \le C e^{-\kappa t}\|f\|$ with explicit $C$ and $\kappa$.
* `C0Semigroup.norm_apply_le_of_generator_compensator`: the same decay with hypotheses on the
  generator `G` only (dissipation and a compensator inequality on a core of `G`), for generators
  known only as a whole, such as maximal (weak) realizations; the core theorem is a case of it
  (`C0Semigroup.re_inner_generator_compensator_le_of_hasCore`), and so is a bounded compensator
  `B† + A` (`C0Semigroup.norm_apply_le_of_bounded_compensator`).
* `C0Semigroup.norm_apply_le_of_generator_compensator`: the same decay with hypotheses on the
  generator `G` only (dissipation and a compensator inequality on a core of `G`), for generators
  known only as a whole, such as maximal (weak) realizations. The core theorem is a case of it
  (`C0Semigroup.re_inner_generator_compensator_le_of_hasCore`), and so is a bounded compensator
  `B† + A` (`C0Semigroup.norm_apply_le_of_bounded_compensator`).
* `C0Semigroup.norm_apply_le_of_hypocoercive_compensator_of_parity`: the parity case
  $PTP = 0$, $K = 0$, which is [DMS15, Theorem 2], with explicit constants.
* `LinearPMap.isHypocoerciveCompensator_macroscopicCompensator` and
  `LinearPMap.isHypocoerciveCompensator_of_parity`: the DMS compensator is a hypocoercive
  compensator, with and without parity.
* `C0Semigroup.norm_apply_le_of_hypocoercive_compensator_of_sq_le`: decay of a single Fourier
  mode with the explicit rate $\sqrt3\, e^{-\min(\lambda_m, \varepsilon\lambda_M)t/3}$, uniform
  over modes.
* `lintegral_enorm_sq_le_of_le_exp`: algebraic decay $t^{-d/4}$ on $\mathbb{R}^d$ from mode-wise
  decay.
* `Hypocoercivity.decayIntegral_le_of_le`, `Hypocoercivity.decayIntegral_le_of_lintegral_rpow`,
  `Hypocoercivity.decayIntegral_le_of_l2`: **$L^q$–$L^2$ decay rates** on $\mathbb{R}^d$ with
  derivatives,
  $\|\nabla^m g(t)\|_{L^2}^2 \lesssim t^{-d(1/q - 1/2) - m} + e^{-ct}\|\nabla^m f\|_{L^2}^2$ for
  data in $L^q$ at low frequencies, $1 \le q \le 2$.
* `Hypocoercivity.lintegral_weight_le_of_duhamel`: the same rates for the Duhamel term of an
  equation with a source.

## Files

| File | Contents |
|---|---|
| `Compensator.lean` | the compensator of an arbitrary operator and its basic bounds |
| `MacroscopicTransport.lean` | the macroscopic transport $TP$; Lemma 1 of [DMS15] and the [DMS09] inequality under parity |
| `OffDiagonal.lean` | the off-diagonal transport $(1 - P)TP$, its compensator, macroscopic coercivity without parity, and the two generic instances of the structure |
| `Dissipation.lean` | the structure `IsHypocoerciveCompensator`, the modified entropy, and the dissipation identity and lower bound |
| `Semigroup.lean` | Lyapunov functionals on a core and the main decay theorem |
| `Modes.lean` | decay of one Fourier mode; diagonal semigroups on $\ell^2$; algebraic decay on $\mathbb{R}^d$ |
| `WholeSpaceDecay.lean` | Gaussian moment integrals; $L^q$–$L^2$ rates with derivatives; the Duhamel term |
| `GeneratorForm.lean` | decay from hypotheses on the generator alone (no splitting `G = L − T` on a core); the core setting and a bounded compensator `B† + A` as instances |
| `CattaneoExample.lean` | example: the two-velocity Cattaneo model of [DMS15, §1.4], end to end |
| `LinearRelaxationExample.lean` | example: the linear relaxation operator of [DMS09] |

## Implementation notes

* The transport $T$ is a `LinearPMap` (possibly unbounded); $A$ and $K$ are bounded.
  Compensators are defined for every densely defined operator through the graph in $H \oplus H$,
  so no closedness hypothesis is needed to state them.
* The main theorem is proved for a $C_0$-semigroup whose generator agrees with $L - T$ on a core;
  the modified entropy is differentiated on the core and the bound is extended by density.
* Results on $\mathbb{R}^d$ are stated for arbitrary functions of the frequency $\xi$, so they
  apply to any Hilbert-space-valued Fourier transform.
* The version for weak solutions with a source, in a Gelfand triple, is in
  `Toolkit/PDE/Hypocoercivity/`.

## References

* [DMS09] J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for kinetic equations with
  linear relaxation terms*, C. R. Math. Acad. Sci. Paris **347** (2009), 511–516.
* [DMS15] J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for linear kinetic equations
  conserving mass*, Trans. Amer. Math. Soc. **367** (2015), 3807–3828.
* S. Kawashima, *The Boltzmann equation and thirteen moments*, Japan J. Appl. Math. **7**
  (1990), 301–320.
* R. Duan, *Hypocoercivity of linear degenerately dissipative kinetic equations*, Nonlinearity
  **24** (2011), 2165–2189.
* E. Bouin, J. Dolbeault, S. Mischler, C. Mouhot, C. Schmeiser, *Hypocoercivity without
  confinement*, Pure Appl. Anal. **2** (2020), 203–232.
* C. Villani, *Hypocoercivity*, Mem. Amer. Math. Soc. **202** (2009).

## Tags

hypocoercivity, kinetic equations, compensator, modified entropy, exponential decay,
Fourier modes, $L^q$–$L^2$ decay
