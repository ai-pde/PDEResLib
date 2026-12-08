# Hypocoercivity for weak solutions

Hypocoercive estimates for **weak solutions** of linear kinetic-type equations with a source,

$$u' = \mathcal{A} u + S,$$

in a Gelfand triple $V \subset H \subset V'$. The operator-level theory (compensators, the
dissipation inequality, semigroup decay) is in `Toolkit/FunctionalAnalysis/Hypocoercivity/`; this
folder transfers it to weak solutions, where the modified entropy is not differentiable but is
absolutely continuous in time.

For a compensator $K$ and $\varepsilon \ge 0$ the modified entropy is

$$E(t) = \tfrac12\|\tilde u(t)\|^2 + \varepsilon\,\langle \widetilde{Ku}(t), \tilde u(t)\rangle,$$

where $\tilde u$ is the continuous representative given by the Lions–Magenes theorem. The
generator $\mathcal{A}$ enters only through a pointwise dissipation inequality on $V$, so it need
not be linear and its domain need not be identified.

## Main results

* `PDEResLib.GelfandTriple.MemW.entropy_sub_eq`: the **entropy identity**
  $E(t) - E(s) = \int_s^t \big(\langle w, u\rangle + \varepsilon(\langle K^\sharp w, u\rangle +
  \langle w, Ku\rangle)\big)$ for $u' = w$ and a compatible pair $(K, K^\sharp)$.
* `PDEResLib.GelfandTriple.MemW.entropy_sub_add_integral_le`: the **entropy inequality with a
  source**: if $\langle \mathcal{A}x, x\rangle + \varepsilon(\langle K^\sharp\mathcal{A}x,
  x\rangle + \langle \mathcal{A}x, Kx\rangle) \le -D(x)$ on $V$, then
  $E(t) - E(s) + \int_s^t D(u) \le \int_s^t \big(\langle S, u\rangle + \varepsilon(\langle
  K^\sharp S, u\rangle + \langle S, Ku\rangle)\big)$.
* `PDEResLib.GelfandTriple.MemW.entropy_le_exp_of_absorb`: **decay with a source** (Duhamel
  form): if the source term is absorbed by the dissipation up to a remainder $\sigma$, then
  $E(t) \le e^{-\kappa(t-a)}E(a) + \int_a^t e^{-\kappa(t-\tau)}\sigma(\tau)\,d\tau$.

## Files

| File | Contents |
|---|---|
| `EntropyInequality.lean` | the entropy identity and the entropy inequality with a source |
| `EntropyDecay.lean` | exponential decay with a source, in Duhamel form |

## Implementation notes

* Scalars are real, as in the weak-solution framework `Toolkit/PDE/WeakSolutions/`.
* In hypocoercive applications $D(x) = c_1 m(x)^2 + c_2\|Px\|^2$ and $K$ is the compensator of
  `Toolkit/FunctionalAnalysis/Hypocoercivity/Dissipation.lean`. For a source with no macroscopic
  part ($PS = 0$), the absorption hypothesis of `entropy_le_exp_of_absorb` follows from Young's
  inequality, and $\sigma$ is the source measured in the dual of the microscopic dissipation norm.
* The decay estimate uses Gronwall's inequality for indefinite integrals,
  `Gronwall.le_exp_neg_mul_add_integral_of_ae_le` in
  `Toolkit/ODE/Inequalities/GronwallAbsolutelyContinuous.lean`.
* Combined mode by mode with `Hypocoercivity.lintegral_weight_le_of_duhamel`, these give decay
  rates on $\mathbb{R}^d$ for equations with a source.

## References

* J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for linear kinetic equations conserving
  mass*, Trans. Amer. Math. Soc. **367** (2015), 3807–3828.
* R. Duan, *Hypocoercivity of linear degenerately dissipative kinetic equations*, Nonlinearity
  **24** (2011), 2165–2189.
* J.-L. Lions, E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications I*,
  Springer, 1972.

## Tags

hypocoercivity, weak solutions, Gelfand triple, modified entropy, Duhamel formula, Gronwall
inequality
