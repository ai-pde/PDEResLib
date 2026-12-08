# AMUXY AA 2011

Formalization of Alexandre, Morimoto, Ukai, Xu and Yang, *The Boltzmann equation without angular
cutoff in the whole space: II, Global existence for hard potential*, Anal. Appl. 9 (2011) 113–134.
The target is Theorem 1.1. [Roadmap](ROADMAP.md)

## Theorem map

| Result | Entry point or implementation | Status |
| --- | --- | --- |
| (1.2), hard potentials | `Kernel.lean` imports `IsPowerLawNonCutoff` and defines `HardPotential` | Verified |
| [Theorem 1.1](#theorem-11-in-the-paper-and-in-lean) | `globalExistence_hard` | Global existence in the approved fixed-weight weak formulation. |
| Theorem 3.5 and local existence | `exists_scaledLinearEvolutionData`, `exists_localFixedEnergySolution` | Linearized evolution and nonlinear local energy solution verified. |
| Proposition 3.2 | `exists_fixedCollisionComponent`, `exists_scaledFixedCollisionForm` | Verified as a continuous form by smooth-core density |
| Physical test equation | `fixedWeakSolution_physical` | Verified on the fixed-weight local solution space. |
| Lemma 4.3 | `exists_hard_spatialComponent_dissipation_le`, `exists_hardVelocityMoment_le`, `exists_hardSpatialMomentComponent_le` | Hard spatial embedding and ordinary velocity L² bounds for differentiated Gaussian collision moments are verified. |
| (4.7), (4.8), weak testing | `physicalSolution_componentTest`, `physicalSolution_energyIdentities` | The physical equation gives the differentiated component equations and integrated energy identities. |
| Lemma 4.4 | `fixedSolution_momentPrimitives`, `exists_hardIntegratedMacroscopicEstimate` | The local solution supplies the total and conserved Gaussian moment primitives. The integrated interaction estimate uses those primitives. |
| (4.7), (4.8), collision bounds | `exists_fixedNonlinearComponent_le`, `exists_fixedLinearizedComponent_coercive`, `fixedLinearizedDerivative_macro_eq_zero` | The nonlinear bound uses the full fixed-weight energy, microscopic dissipation and macroscopic gradient. The full-weight linearized bound has lower-order remainders and the sum of its two forms vanishes on macroscopic input. |
| (4.7)–(4.10) | `exists_fixedSpatialWork_le`, `exists_fixedSelectedWork_le`, `exists_summedFixedWork_le` | The spatial and weighted work estimates give the summed microscopic bounds. |
| Proposition 4.1 | `exists_hardIntegratedEnergyBound`, `exists_hardIntegratedEnergy` | The integrated estimate controls the macroscopic gradient and the fixed-weight microscopic dissipation. |
| Global continuation | `hasHardIntegratedEnergyEstimate`, `exists_globalWeak_of_localEnergyBound` | Proposition 4.1 supplies the uniform local bound used to join the finite-horizon solutions. |

Theorem 1.1 gives a global physical solution with essentially bounded fixed-weight
Sobolev norm for small data. The threshold is `ℓ > 3/2 + 2s + γ`. Remark 1.2 refers
uniqueness and non-negativity to the subsequent ARMA paper.

## Phase 0 audit

| Reference | Existing Lean result | Applicability |
| --- | --- | --- |
| Prop. 2.1 | JFA `exists_microscopic_energy_bounds_on_formDomain`; `IsPowerLawNonCutoff.exists_particle_energy_comparisons` | The microscopic lower bound covers the finite form domain also when `γ + 2s > 0`. The particle comparison gives the middle and upper inequalities on measurable inputs. There is no hard-range extension left for this proposition. |
| Prop. 2.2 | `IsPowerLawNonCutoff.exists_weightedSobolev_of_nonIsotropicEnergy` and `IsPowerLawNonCutoff.exists_nonIsotropicEnergy_le_weightedSobolev` | Both directions on the stated finite norm domains, with `H^s_{γ/2} + L²_{s+γ/2}` on the left and `H^s_{s+γ/2}` on the right. Both include hard potentials. |
| Prop. 2.3 | `IsPowerLawNonCutoff.exists_collisionForm_le`, `exists_norm_collisionForm_le` and `exists_weightedVelocityEnergy_le` | The shared form needs `γ + 2s > -3/2`. For hard potentials the velocity weight is at least one. The unweighted input norm is bounded by the weighted input norm, which itself is bounded by the non-isotropic energy. Absorbing the minimum gives the printed two-term estimate. |
| (2.1), cited from ARMA 2010, Thm. 2.1 | `HasAngularTailBound.exists_weakCollision_weighted_extension`; `HasAngularTailBound.tendsto_weakCollision_angularTruncation` | He’s extension has the exact kinetic power and a weighted `L¹ + L²` bound. The truncation theorem supports the bracket kernel as a weak pairing. The proof of Proposition 2.4 uses the exact kinetic power and Gaussian corrections. |
| Lemma 3.1 | JFA `IsPowerLawNonCutoff.exists_phaseLinearizedCoercivity`, `exists_sliceDissipation_phaseMacroProjection_le`, `exists_velocityMomentEnergy_le`; shared `phaseMacroProjectionCLM_apply_ae` | The phase-space coercivity and undifferentiated projection estimate cover hard potentials. For the weighted velocity derivatives, the Gaussian-polynomial basis and moment estimate supply the input for the fixed-weight derivative bound. Integrating Prop. 2.2 supplies the Sobolev comparisons in the last line. |

For Proposition 2.5, the global-range commutator
`IsPowerLawNonCutoff.exists_enorm_collisionWeightCommutator_le_sharp`
already has the required first product for `γ + 2s > 0`. Its extra minimum
is bounded by that product via `‖f‖₂ ≤ ‖f‖_{L²_{s+γ/2}}`.

## Phase 2 velocity estimates

| Paper result | Lean declaration |
| --- | --- |
| Proposition 2.1 | `exists_linearized_form_comparisons` on the finite form domain |
| Proposition 2.2 | The two shared bounds in the audit table above |
| Proposition 2.3 | `exists_hardCollisionForm_le` on the finite form domain |
| Proposition 2.4 | `exists_hardCollisionForm_prop24` on the smooth velocity core |
| Proposition 2.5 | `exists_hardWeightCommutator_le` on the smooth velocity core, with the first product alone |

For Proposition 2.4, He's exact-power upper bound controls \(Q(\sqrt{\mu} f,g)\)
on all relative velocities. The two Gaussian corrections extend to small
relative velocities because `γ + 2s > 0`. This yields the stronger bound
`exists_hardCollisionForm_upper` with order \(2s\) and the first product alone.
The cited (2.1) for a bracket kinetic factor and an `L¹`-only input is
bypassed. The smooth-core forms will be used to build the fixed-weight
continuous forms in Section 3.

## Space and solution conventions

Use the shared real `PhaseSobolevSpace` with all mixed derivatives up to order
`N` and the same exponent `ℓ` in every component. The graph
`PhaseDissipationSpace` adds the non-isotropic collision energy with the same
weight. The weak equation will use JFA's `IsPhysicalWeakSolution` with a jointly
measurable field.

The frozen solver needs one extra derivative and a velocity weight increment
of at least `max 1 (s + γ/2)`. The first power supplies transport. Prop. 2.2
requires the second increment for the test-domain inclusion into the collision
graph. The roadmap's proposed increment of one power can only suffice for
`γ + 2s ≤ 2`. Increasing only the auxiliary test weight preserves the full
hard-potential range and the solution space of Theorem 1.1. The transport map
and quasi-skew bound are already parametrized by the component exponent.

The derivative-sum norm at integer order is equivalent to the paper's
`‖⟨v⟩^ℓ g‖_{H^N}`. The fixed weight and every derivative of the weight obey
the polynomial multiplier bounds needed for the equivalence. The formal theorem uses the
approved integer orders.

## Open items and deviations

The paper defines `H^k_ℓ` for real `k` and its proof uses integer derivative
counts. On 2026-12-05 the user approved restricting the final theorem to
integer `k ≥ 6`, with the same decision for ARMA 2011 Theorem 1.3.
The user approved the full Theorem 1.1 statement on 2026-12-06.
Theorem 1.1 has no open hypotheses. The type `HasHardIntegratedEnergyEstimate` names the
local energy premise proved by `hasHardIntegratedEnergyEstimate`.

Phase 3 is complete with 4,139 Lean lines in `Section3/` and 425 in its
two supporting space modules, ComponentScaling and ScaledTransport.
The user approved the overrun on 2026-12-06. The full compact physical weak
equation builds against the same local energy solution.

The local Picard proof uses one autonomous `LinearEvolutionData` and
solves each correction in its fixed-weight graph. This fills in the
contraction argument omitted in Section 3 of the paper.

The hard-range smooth-core density for the phase dissipation graph now uses the
weighted remainder from Proposition 2.2 in the velocity cutoff and convolution
steps. The auxiliary test space maps densely into the resulting graph and its
transport form satisfies the quasi-skew bound. [CoreDensity.lean](Spaces/CoreDensity.lean)

## Integrated energy estimate

The proof derives differentiated tests directly from the physical weak formulation
on each shorter time interval. The spatial estimate uses the conserved Gaussian test
at order zero. The weighted estimate tests the full field at top pure spatial order
and the microscopic part in the other components. The Toolkit's triangular absorption
sums the lower velocity orders. The macroscopic interaction bound then closes the energy
estimate.

The integrated form measures the nonlinear right-hand side using an essential bound on
the local fixed-weight Sobolev norm over the time interval. Its dissipative quantity
controls the paper's macroscopic-gradient and weighted microscopic dissipation by
`exists_hardMacroMicroDissipation_le_envelope`. Smallness absorbs the right-hand side.
[IntegratedEstimate.lean](Section4/IntegratedEnergy/IntegratedEstimate.lean)

## Verification

All 97 AA modules pass the isolated build. Lean reports only `propext`,
`Classical.choice` and `Quot.sound` for `globalExistence_hard`.

## Lean line counts

| Source | Lines |
| --- | ---: |
| Kernel and main theorem | 176 |
| Fixed-weight spaces | 1,083 |
| Section 2 estimates | 1,528 |
| Section 3 local existence | 3,858 |
| Section 4 global energy estimates | 7,000 |
| **Total across 97 modules** | **13,645** |

## Theorem 1.1 in the paper and in Lean

The paper assumes (1.2), with \(0<s<1\) and \(\gamma+2s>0\). Let
\(g_0\in H^k_\ell(\mathbb R^6)\), with \(k\ge6\) and \(\ell>3/2+2s+\gamma\).
For sufficiently small \(\|g_0\|_{H^k_\ell}\), the Cauchy problem
\(\partial_t g+v\cdot\nabla_x g+Lg=\Gamma(g,g)\), \(g(0)=g_0\), has a global solution
\(g\in L^\infty([0,\infty);H^k_\ell(\mathbb R^6))\).

| Point | Paper | Lean |
| --- | --- | --- |
| Sobolev order | \(k\ge6\) in the scale defined for real orders | Approved integer order `N ≥ 6` |
| Velocity weight | \(\|\langle v\rangle^\ell g\|_{H^k}\) | Equivalent integer-order derivative-sum norm with the same exponent \(\ell\) on every component |
| Grazing asymptotic in (1.2) | \(b(\cos\theta)\approx K\theta^{-2-2s}\) as \(\theta\downarrow0\) | Approved positive-limit reading \(\theta^{2+2s}b(\cos\theta)\to b_0>0\), with the measurability and finite off-grazing angular mass implicit in the collision integrals |
| Global solution | Solution of (1.3) in the stated Bochner space | Jointly measurable physical weak solution against compact space-time tests, with the initial data on every finite horizon and an essentially bounded `FixedEnergy N ℓ` representative |

Remark 1.2 defers uniqueness and non-negativity of \(\mu+\sqrt\mu\,g\) to ARMA 2011.

```lean
theorem globalExistence_hard {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ)
    {N : ℕ} (hN : 6 ≤ N) {ℓ : ℝ} (hℓ : 3 / 2 + 2 * s + γ < ℓ) :
    ∃ ε > 0, ∀ u₀ : FixedEnergy N ℓ, ‖u₀‖ ≤ ε →
      ∃ (g : ℝ × Phase → ℝ) (u : ℝ → FixedEnergy N ℓ),
        IsGlobalPhysicalWeakSolution K u₀.representative (fun t z => g (t, z)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi 0), (u t).representative =ᵐ[volume] fun z => g (t, z)) ∧
        MemLp u ⊤ (volume.restrict (Ioi 0))
```
