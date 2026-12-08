# Spectral gap of [11]: route and target statements (S0, 2026-12-02)

Paper: `references/Boltzmann/Well-posedness-Submit.pdf` (AMSY), §4 and the coercivity estimate
quoted in §1. Plan: `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/PLAN-2026-12-02.md`, section "Spectral gap build" (phases S0–S4).
Audit: `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/AUDIT-2026-12-02.md` (§3 kernel hypotheses, §4 representation, §5 issues,
§8 decisions D1, D3, D5). Code: `Equations/Boltzmann/Papers/AMSY-Hk/` (module prefix
`PDEResLib.KineticTheory.Equations.Boltzmann.Papers.«AMSY-Hk»`), namespace `KineticTheory.Boltzmann.AMSY`.
Statement log: `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/statements/S1.tsv`.

## 1. Gaussian space: the conjugated `L²`

AMSY §4.1 writes `f = µ + µ^{1/2} h` and works with `h ∈ L²_v`. We take the same variable:

* `GaussianVelocitySpace d := Lp ℂ 2 (volume : Measure (Vel d))`, the conjugated space. The map
  `h ↦ µ^{1/2} h` is an isometry onto `L²(µ^{-1/2} dv)`, so nothing is lost by not building the
  weighted space.

Reasons: (a) the library's linearized Dirichlet form (`linearizedDirichletForm`,
`perturbationTest g (v, v⋆) = µ^{1/2}(v⋆) g(v)`), the macroscopic projection `macroProj 0 1`,
`macroBasis`, the null-space theorem and B2 are all written in this variable; (b) G4
(`Spectral.IsExtensionAlong … i`) needs a bounded embedding `i : E → X`; here
`i h = µ^{1/2} h` into `L²(⟨v⟩^k)` is a multiplication operator with a Gaussian factor, bounded
for every `k`; (c) the space is the plain Mathlib `Lp`, with Schwartz density
(`SchwartzMap.denseRange_toLpCLM`) and the projection API.

Scalars are complex: the spectral theory (`Spectral.spectrum`, Riesz projections) and the
semigroup files (`C0Semigroup ℂ _`) are over `ℂ`, and the Fourier modes `L(µ) - 2πi v·n` are
complex anyway. The real library results enter through real and imaginary parts:
`complexDirichletForm K g = D(re g) + D(im g)`, and `Π g = macroProj (re g) + i macroProj (im g)`.

## 2. The `x`-dependent space

`GaussianPhaseSpace d := Lp (GaussianVelocitySpace d) 2 (volume : Measure (UnitAddTorus (Fin d)))`:
torus outside, velocity inside (decision D3, as for the averaging lemma), normalized Haar measure
(scoped instances of `PDEResLib.TorusSobolev`). `torusModeCoeff H n` is the `n`-th Fourier
coefficient as a continuous linear map on `L²(𝕋^ι; H)` for any complex Hilbert `H`; Parseval
(`hasSum_sq_norm_torusModeCoeff`) and injectivity come from the vector-valued Parseval
`UnitAddTorus.isHilbertSum_mFourierModeLp` (Toolkit). The local line's `Spaces/YSpace.lean`
has the same coefficient map specialized to weighted Bessel values (`phaseFourierCoeff`); one of
the two should become an instance of the other when the folder is reviewed.

## 3. Kernel hypotheses used

AMSY (1.3): `B = |v - v⋆|^γ b(cos θ)`, `b(cos θ) sin θ ∼ θ^{-1-2s}`, `0 < γ ≤ 1`, `0 < s < 1`.
`∼` is read as two-sided comparability (the reading under which every later estimate is
proved). Used in S1, all weaker than the paper:

| Hypothesis | Lean form | Where |
|---|---|---|
| kinetic factor off the diagonal | `hk : ∀ r > 0, K.kin r = r ^ γ` | everything |
| angular tail bound of order `2s` | `h : NonCutoff.HasAngularTailBound K s C` | Schwartz functions have finite energy (dense domain); not used by the weighted gap itself |
| `s < 1`, `γ + 2s ≥ 0` | `hs' : s < 1`, `hγ : 0 ≤ γ + 2 * s` | same; `⟨v⟩^{γ+2s} ≥ 1` in the gap |
| local lower bound near grazing | `hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)`, `0 < a ≤ π`, `0 < c` | gap and null space (B2 via B3's angular-to-joint conversion) |
| `0 < s` | `hs : 0 < s` | gap |

Not used: forward support, any bound on `b` away from `θ = 0`, measurability of `K.kin`, the
asymptotic form `θ^{2+2s} b(cos θ) → b₀` used by some B3 statements, `γ ≤ 1`, `γ > 0`. No kernel
bundle structure is introduced: the hypotheses are the library's explicit ones, so that the
local line (Thm 1.1) and the spectral line state the same thing in the same words.

## 4. Construction of `L(µ)` (S1)

AMSY §4.1 defines `L(µ)` "on a dense subset of `D(L(µ)) ⊆ L²_v`" and quotes self-adjointness from
[CIP, Ch. 7] (a cutoff reference). We build it from its quadratic form:

1. `collisionDifference g x = µ^{1/2}(v⋆′) g(v′) + µ^{1/2}(v′) g(v⋆′) - µ^{1/2}(v⋆) g(v) - µ^{1/2}(v) g(v⋆)`
   (complex version of `linearizedDifference`), `complexDirichletForm K g = ¼ ∫ |Δg|² dµ_B`.
2. `collisionDifferenceOp K : L²_v →ₗ.[ℂ] L²(µ_B)`, `g ↦ Δg / 2` on the maximal domain
   `{g | Δg ∈ L²(µ_B)}`; it is **closed** (a.e. subsequences on both sides; null sets of velocities
   are null at all four collision velocities, `ae_collisionMeasure_of_ae`). No kernel hypothesis.
3. Schwartz functions lie in the maximal domain under the upper hypotheses
   (`memLp_pairDifference_schwartz`). `coreCollisionDifferenceOp K` is the closure of the
   restriction to the Schwartz core: closed, densely defined, contained in the maximal operator.
4. `linearizedOperator K := -(coreCollisionDifferenceOp K).adjointCompSelf` (`-T†T`). The generic
   file `Spectral/FormOperator.lean` proves von Neumann's theorem: `T†T` is self-adjoint for closed
   densely defined `T`, `⟪T†T x, y⟫ = ⟪T x, T y⟫`, and `1 + T†T` is onto.

This is the Friedrichs realization from the Schwartz core: its form domain is the closure of the
Schwartz functions in the energy norm `‖g‖² + D(g)`. Whether it equals the maximal form domain
`{g ∈ L² | D(g) < ∞}` is exactly B2's open item (weighted membership of the microscopic part for
`γ + 2s > 0`); on the Friedrichs domain the weighted gap follows from Fatou's lemma and needs no
premise (§5). The two realizations agree if the Schwartz functions are a core of the maximal
form, which is open (see §7).

## 5. S1 target statements (as built)

Common hypotheses (H↑) `(h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
(hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ)`; (H↓) for `d = 3`: (H↑) with `hs : 0 < s`
and `(ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hlow : …)`. `exists_weighted_spectralGap`
needs (H↓) without the tail bound `h`: the tail bound only puts the Schwartz core into the
domain, and the weighted bound on the closure holds whatever that closure is.

```lean
-- LinearizedOperator
theorem isSelfAdjoint_linearizedOperator (H↑) : IsSelfAdjoint (linearizedOperator K)
theorem inner_linearizedOperator (H↑) (g : (linearizedOperator K).domain)
    (f : (coreCollisionDifferenceOp K).domain) :
    ⟪linearizedOperator K g, (f : GaussianVelocitySpace d)⟫_ℂ =
      -⟪coreCollisionDifferenceOp K ⟨g, _⟩, coreCollisionDifferenceOp K f⟫_ℂ
theorem re_inner_linearizedOperator_self (H↑) (g : (linearizedOperator K).domain) :
    RCLike.re ⟪linearizedOperator K g, (g : GaussianVelocitySpace d)⟫_ℂ =
      -(complexDirichletForm K ((g : GaussianVelocitySpace d) : Vel d → ℂ)).toReal
theorem inner_linearizedOperator_comm (H↑) (g f : (linearizedOperator K).domain) :
    ⟪linearizedOperator K g, (f : _)⟫_ℂ = ⟪(g : _), linearizedOperator K f⟫_ℂ
theorem re_inner_linearizedOperator_self_nonpos (H↑) (g) : RCLike.re ⟪L g, g⟫_ℂ ≤ 0
-- LinearizedGap (d = 3)
theorem exists_weighted_spectralGap (H↓ without h) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧
    ∀ g : (coreCollisionDifferenceOp K).domain,
      ∫⁻ v, ENNReal.ofReal (bracket v ^ (γ + 2 * s)) * ‖(g - macroProjL2 g) v‖ₑ ^ 2 ≤
        D * complexDirichletForm K g
theorem exists_spectralGap (H↓) : ∃ lam : ℝ, 0 < lam ∧ ∀ g : (linearizedOperator K).domain,
    lam * ‖(g : GaussianVelocitySpace 3) - macroProjL2 g‖ ^ 2 ≤
      -RCLike.re ⟪linearizedOperator K g, (g : GaussianVelocitySpace 3)⟫_ℂ
theorem linearizedOperator_eq_zero_iff (H↓) (g : (linearizedOperator K).domain) :
    linearizedOperator K g = 0 ↔ (g : GaussianVelocitySpace 3) ∈ macroSubspace 3
theorem macroSubspace_le_linearizedOperator_domain (H↑) :
    macroSubspace d ≤ (linearizedOperator K).domain
-- MacroProjection
theorem macroProjL2_eq_starProjection (hd : 0 < d) (g) :
    macroProjL2 g = (macroSubspace d).starProjection g
```

`macroSubspace d = span_ℂ {macroBasisL2 i}` with `macroBasisL2 i = (macroBasis 0 1 i : ℂ)`, i.e.
`span{µ^{1/2}, vⱼ µ^{1/2}, (|v|² - d) µ^{1/2}/√(2d)} = span{µ^{1/2}, v µ^{1/2}, |v|² µ^{1/2}}`.

## 6. S3–S4 outline and the interfaces S1 provides

Route D1 (audit §8): mode-wise L² hypocoercivity of Dolbeault–Mouhot–Schmeiser (DMS, TAMS 2015)
in `GaussianPhaseSpace 3`, then the G4 enlargement to `L²(⟨v⟩^k, 𝕋³ × ℝ³)`.

**S3 (Gaussian space).**
1. Mode operators `Lₙ := linearizedOperator K - 2πi (v·n)` on `GaussianVelocitySpace 3`
   (`n ∈ ℤ³`), with domain `D(L(µ)) ∩ D(v·n)`; dissipativity
   `re ⟪Lₙ g, g⟫ = re ⟪L(µ) g, g⟫ ≤ 0` (the transport term is skew); m-dissipativity by the
   form method (the generalization of `exists_add_adjointCompSelf_eq` to `T†T + iA` with `A`
   symmetric and form-bounded is the natural tool), or by the Lumer–Phillips file in
   `Toolkit/FunctionalAnalysis/Semigroup/Generation/LumerPhillips.lean`.
2. DMS hypotheses per mode, with constants uniform in `n ≠ 0`:
   (H1) microscopic coercivity `-re ⟪L(µ) g, g⟫ ≥ λₘ ‖(1 - Π) g‖²` — **`exists_spectralGap`**;
   (H2) macroscopic coercivity `‖(v·n) Π g‖ ≥ λ_M |n| ‖Π g‖` — finite-dimensional, from the
   Gaussian moments of `macroBasis` (`Hydrodynamics`); (H3) `Π (v·n) Π = 0` (parity);
   (H4) boundedness of the auxiliary operators `A L(µ)(1 - Π)` and `A (v·n)(1 - Π)`, with
   `A = (1 + (ΠT)*(ΠT))⁻¹ (ΠT)*` — needs `L(µ)` on `span{Φᵢ · polynomial}`, i.e. that
   `L(µ)(v_j v_k µ^{1/2})` and `L(µ)(v_j |v|² µ^{1/2})` lie in `L²`, a Schwartz-input bound for `L(µ)`
   (He's upper bound on Schwartz inputs; to be stated in S3).
   Mode `n = 0`: `L₀ = L(µ)`, gap on `(1 - Π)` from **`exists_spectralGap`**, `Π` conserved.
3. Conclusion: `‖e^{t Lₙ}(1 - Πₙ) g‖ ≤ C e^{-λ t} ‖g‖` uniformly in `n` (`Πₙ = Π` for `n = 0`,
   `Πₙ = 0` otherwise), and by Parseval (`hasSum_sq_norm_torusModeCoeff`) the same on
   `GaussianPhaseSpace 3` for `L(µ) - v·∇ₓ` with `π = Π` on the zero mode. This is G4's
   small-space hypothesis `hl` (`norm_comp_sub_projection_le_of_enlargement`).

**S4 (enlargement).** Splitting (4.1)–(4.3) `L = A_{δ,ε} + B_{δ,ε}` in `L²(⟨v⟩^k)`; Props 4.6–4.8,
Thm 4.3 (dissipativity of `B` with the `H^s` gain, from the local line's weighted estimates);
`A : L²(⟨v⟩^k) → E` bounded; `i h = µ^{1/2} h`; then `norm_comp_sub_projection_le_of_enlargement`
and `exists_generators_of_dense_reference_resolvent` (G4) give Cor 4.2 and Thm 4.4 without the
eigenpair claim (I4). The projection `P` on the big space is `i ∘ Π ∘ (µ^{-1/2} ·)` written with
the collision invariants (I3): `P f = Σᵢ (∫ f pᵢ) pᵢ µ`.

Interfaces S1 exposes for S3: `linearizedOperator`, `isSelfAdjoint_linearizedOperator`,
`re_inner_linearizedOperator_self`, `inner_linearizedOperator` (form identity, also for the DMS
auxiliary operator), `exists_spectralGap`, `macroProjL2` with `macroProjL2_eq_starProjection`,
`macroSubspace_le_linearizedOperator_domain`, `linearizedOperator_eq_zero_iff`,
`dense_coreCollisionDifferenceOp_domain`, `GaussianPhaseSpace`, `torusModeCoeff`.

## 7. Open items and paper remarks

1. **Maximal vs. Schwartz-core form domain** (B2's weighted-membership item). Proved: the weighted
   gap on the closure of the Schwartz core, unconditionally. Not proved: that every `g ∈ L²` with
   `D(g) < ∞` is in that closure (equivalently, the weighted membership for all finite-energy
   `g`). Nothing in S1–S4 needs it: all later statements are about the operator `L(µ)` built
   here. It would be needed only to identify this `L(µ)` with another realization (e.g. one
   defined on the maximal domain).
2. AMSY §4.1 does not specify `D(L(µ))` ("defined on a dense subset of `D(L(µ)) ⊆ L²_v`") and
   cites a cutoff reference ([13], CIP Ch. 7) for self-adjointness; the form construction above
   replaces both.
3. AMSY §4.1, p. 19: `π(h) = Σ_{ϕ ∈ Ker L(µ)} (∫ h ϕ) ϕ` must run over an orthonormal basis of the
   kernel (as written it sums over the whole kernel; with the unnormalized `√µ, v√µ, |v|²√µ` it is
   not a projection). `macroProjL2` uses the orthonormal `macroBasis`. Same issue as I3.
4. The coercivity estimate quoted in §1 (`‖f‖²_{L²_{s+γ/2}}` gain on `(Null)^⊥`) is exactly
   `exists_weighted_spectralGap` (weight `⟨v⟩^{γ+2s}`); the `H^s_{γ/2}` part is not needed in §4.

## 8. Files (S0–S1, 2026-12-02)

| File | Lines (non-blank) | Content |
|---|---|---|
| `Spaces/GaussianSpace.lean` | 85 (64) | `GaussianVelocitySpace`, `GaussianPhaseSpace`, `torusModeCoeff`, Parseval |
| `Spectral/FormOperator.lean` | 231 (199) | generic: `T†T` self-adjoint (von Neumann), `(-A)† = -A†` |
| `Spectral/CollisionDifference.lean` | 293 (258) | complex `Δ`, null-set transfer, maximal operator, closedness |
| `Spectral/SchwartzEnergy.lean` | 385 (363) | Schwartz functions have finite energy (tail bound only) |
| `Spectral/MacroProjection.lean` | 153 (126) | `Φᵢ` in `L²(ℂ)`, null space, `Π` = orthogonal projection |
| `Spectral/LinearizedOperator.lean` | 217 (180) | Schwartz core, form-domain operator, `L(µ) = -T†T`, self-adjoint, form identity |
| `Spectral/LinearizedGap.lean` | 391 (358) | re/im reduction to B2, weighted gap (Fatou), operator gap, null space |
| **Total** | **1,755 (1,548)** | |

Calibration: the audit's P1 estimate was 1.55–2.8k bottom-up for the whole of P1 (including the
boundedness of `K`, not done here); S1 as built is 1.76k.

## S4. Enlargement to `L²(⟨v⟩^k)`: splitting and bounded part (S4a, 2026-12-02)

AMSY §4.2 (pp. 25–33): (4.21) `𝓛 = A_{δ,ε} - B_{δ,ε}`, Thm 4.3 (dissipativity of `-B`), Prop 4.8
(`A` bounded `L²(⟨v⟩^k) → L²(µ^{-1/2})`), Thm 4.4 / Cor 4.2 via GMM Thm 2.1 = G4. S4a builds the
splitting, Prop 4.8 and the G4 interface; Thm 4.3 / Props 4.6–4.7 are S4b. Statement log:
`Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/statements/S4.tsv` (126 rows).

### S4.1 Definitions (as built)

| Object | Lean | Definition |
|---|---|---|
| speed cutoff `χ` (4.2) | `SpeedCutoff` | measurable `ℝ → ℝ`, `0 ≤ χ ≤ 1`; properties used are hypotheses where used |
| `Φ₁b₁`, `Φ₂b₁`, `Φb₂` (4.1)–(4.2) | `cutoffKernel K χ ε`, `tailKernel K χ ε`, `grazingKernel K ε` | `Φχ · b1_{θ>ε}`, `Φ(1-χ) · b1_{θ>ε}`, `Φ · b1_{θ≤ε}` (`b1_{θ>ε}` = library's `K.angularTruncation ε`) |
| `L²(⟨v⟩^k)`, `𝓔` | `WeightedVelocitySpace d k`, `WeightedPhaseSpace d k` | `WeightedBesselPotentialSpace (Vel d) ℂ 0 k 2` and `L²(𝕋ᵈ; ·)`; for `d = 3` the latter is the local line's `PhaseL2 0 k` (same type) |
| `i : E → 𝓔` | `gaussianEmbedding d k`, `gaussianPhaseEmbedding d k` | `h ↦ µ^{1/2} h` (conjugated Gaussian variable `h`, perturbation `f = µ^{1/2} h`), any real `k` |
| `A_{δ,ε}` | `boundedPartOp J` (any bounded cutoff `J`), `boundedPart K χ ε` (on `L²(dv)`), `weightedBoundedPart K χ ε k` (`k : ℝ≥0`), `weightedPhaseBoundedPart` | the operator with matrix elements `⟪A f, φ⟫ = ∫ conj(µ^{-1/2}(v)(µ(v′)f(v⋆′) + µ(v⋆′)f(v′) - µ(v)f(v⋆))) φ(v) dµ_{Φ₁b₁}` (Riesz representative of a bounded sesquilinear form), output in the conjugated variable `µ^{-1/2}A f` |
| `K_{δ,ε}` (4.3) | `gaussianBoundedPart`, `gaussianPhaseBoundedPart` | `A_{δ,ε} ∘ µ^{1/2}`; `A_{δ,ε} ∘ i = K_{δ,ε}` for every `k ≥ 0` |
| `-Λ_{δ,ε}` (4.3) | `gaussianDissipativePart K χ ε` | `L(µ) - K_{δ,ε}` on `D(L(µ))` (S1's Friedrichs `L(µ)`) |
| `𝓛` on `𝓔` | `weightedGenerator l k` (`l` = Gaussian realization of `L(µ) - v·∇ₓ`, from S3); `weightedLinearizedOperator K k` (`l = L(µ)`, no transport) | `enlargedOperator i l = closure (i l i⁻¹)`, `D(i l i⁻¹) = i(D(l))` (`transportAlong`) |
| `-B_{δ,ε}` (4.21) | `weightedDissipativePart l K χ ε k`, `weightedLinearizedDissipativePart` | `𝓛 - i ∘ A_{δ,ε}` on `D(𝓛)` (G4's `B`) |

**Realization of `𝓛` on `𝓔`.** AMSY take "L as a closed operator in `L²(⟨v⟩^k)`" without a
domain. We take the closure of the transported Gaussian operator: it extends `l` along `i` by
construction (G4's compatibility hypothesis), it is closed, and once `-B_{δ,ε}` is dissipative on
`i(D(l))` (Thm 4.3) the transport is closable, its closure generates a semigroup by G4, and any
dissipative-perturbation realization extending it coincides with it. A maximal weak
(distributional) realization would need the weak form of `Q(µ, f) + Q(f, µ)` for
`f ∈ L²(⟨v⟩^k)` and an identification theorem; not needed for Thm 4.4/Cor 4.2.

**Conventions.** G4 writes the generator `B + i A` with `B` dissipative; AMSY write `A - B`.
Lean's `…DissipativePart` are G4's `B` = AMSY's `-Λ`, `-B`. `b₁ = b 1_{θ>ε}` instead of AMSY's
`b 1_{|sin θ|≥ε}`: without forward support AMSY's `b₂` also contains a neighbourhood of `θ = π`,
where `θ² ≈ π²`; there `‖θ² b₂‖_{L¹}` only tends to 0 (dominated convergence), without the rate
`ε^{2-2s}` stated on p. 31 when `s < 1/2` (Thm 4.3 only needs the limit 0). With
`b₂ = b 1_{θ≤ε}` the rate follows from the tail bound and `b₂` is purely grazing. Under forward
support the two cuts agree up to `ε ↦ arcsin ε`.

### S4.2 Main statements

```lean
-- (4.1)–(4.3), kernel and form level (Splitting)
theorem B_eq_cutoffKernel_add (K χ ε z σ) : K.B z σ =
    (cutoffKernel K χ ε).B z σ + (tailKernel K χ ε).B z σ + (grazingKernel K ε).B z σ
theorem complexDirichletForm_eq_cutoffKernel_add (χ ε) (hk : Measurable K.kin)
    (hb : Measurable K.ang) (g) : complexDirichletForm K g = complexDirichletForm (cutoffKernel K χ ε) g
      + complexDirichletForm (tailKernel K χ ε) g + complexDirichletForm (grazingKernel K ε) g
-- Prop 4.8 (BoundedPart, WeightedEmbedding)
theorem inner_boundedPartOp (hJ : IsBoundedCutoff J R) (f φ) :
    ⟪boundedPartOp J f, φ⟫_ℂ = boundedPartPairing J f φ
theorem norm_boundedPartOp_le (hJ : IsBoundedCutoff J R) :
    ‖boundedPartOp J‖ ≤ 3 * exp (R ^ 2 / 2) * (totalCrossSection J).toReal
theorem norm_weightedBoundedPart_le (hkm : Measurable K.kin) (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hγ : 0 ≤ γ) (hk : ∀ r > 0, K.kin r = r ^ γ) (hε : 0 < ε) (hR0 : 0 ≤ R)
    (hR : ∀ r, R < r → χ r = 0) (k : ℝ≥0) :
    ‖weightedBoundedPart K χ ε k‖ ≤ 3 * exp (R ^ 2 / 2) *
      ((volume (closedBall 0 R)).toReal * (R ^ γ * (C * (|S^{d-2}| * ε ^ (-2 * s)))))
theorem norm_weightedPhaseBoundedPart_le : ‖weightedPhaseBoundedPart K χ ε k‖ ≤ ‖weightedBoundedPart K χ ε k‖
-- (4.3) (EnlargedOperator, CutoffIdentity)
theorem linearizedOperator_eq_addBounded : linearizedOperator K =
    addBounded (gaussianDissipativePart K χ ε) (gaussianBoundedPart K χ ε)
theorem inner_boundedPartOp_sqrtMaxwellian (hJ : IsBoundedCutoff J R) (g ψ) :   -- L_J = K_J - ν_J
    ⟪boundedPartOp J (mulL2CLM (sqrtMaxwellianSymbol d) g), ψ⟫_ℂ =
      ∫ µ(v⋆) conj(g v) ψ v dµ_J - ¼ ∫ conj(Δg) Δψ dµ_J
theorem inner_gaussianDissipativePart (H↑, Prop 4.8 hyps) (g : D(-Λ)) (ψ : D(T)) :
    ⟪-Λ g, ψ⟫ = -∫ µ(v⋆) conj(g v) ψ v dµ_{Φ₁b₁} - ¼ ∫ conj(Δg)Δψ dµ_{Φ₂b₁} - ¼ ∫ conj(Δg)Δψ dµ_{Φb₂}
-- (4.21) and the G4 interface (EnlargedOperator)
theorem weightedGenerator_eq_addBounded (l K χ ε k) : weightedGenerator l k =
    addBounded (weightedDissipativePart l K χ ε k) (gaussianPhaseEmbedding d k ∘L weightedPhaseBoundedPart K χ ε k)
theorem isExtensionAlong_weightedGenerator (l K χ ε k) : Spectral.IsExtensionAlong
    (addBounded (weightedDissipativePart l K χ ε k) (i ∘L A)) l (gaussianPhaseEmbedding d k)
theorem isExtensionAlong_weightedDissipativePart (l K χ ε k) : Spectral.IsExtensionAlong
    (weightedDissipativePart l K χ ε k) (addBounded l (-gaussianPhaseBoundedPart K χ ε)) i
theorem gaussianPhaseEmbedding_injective (k), denseRange_gaussianPhaseEmbedding (k)
```

Prop 4.8 is proved for every `k ≥ 0` (AMSY: `k > 3/2`), with no moment and no "Young
inequality for `Q⁺`": on the support of `Φ₁` all four collision velocities lie within `R` of
`v`, so `µ(w) ≤ e^{R²/2} µ(v)^{1/2}` (`stdMaxwellian_le_exp_mul_sqrt`); Cauchy–Schwarz on the
collision measure plus the four marginal laws `(∫∫ B) dv` (`lintegral_collisionMeasure_comp_*`,
from the pre/post exchange) give `‖A‖ ≤ 3e^{R²/2} ∫∫ Φ₁b₁`. So `k* = 0` for Prop 4.8; the large-`k`
threshold enters only through Thm 4.3.

### S4.3 G4 hypotheses and their status

G4 = `Toolkit/FunctionalAnalysis/SpectralTheory/Enlargement.lean` (`Spectral.*`) and
`Semigroup/Stability/Enlargement.lean` (`C0Semigroup.*`). Instantiation: `E = GaussianPhaseSpace 3`,
`X = H = WeightedPhaseSpace 3 k`, `i = gaussianPhaseEmbedding 3 k`,
`A = weightedPhaseBoundedPart K χ ε k`, `K = i ∘L A`, `B = weightedDissipativePart l K χ ε k`,
`l` = S3's realization of `L(µ) - v·∇ₓ`.

| Theorem | Hypothesis | Status |
|---|---|---|
| all | `E`, `X` complete normed `ℂ`-spaces; `H` Hilbert | **done** (Lp of Hilbert spaces) |
| all | `i : E →L X`, `A : X →L E` bounded | **done** (`gaussianPhaseEmbedding`; Prop 4.8 `norm_weightedPhaseBoundedPart_le`) |
| all | `h : IsExtensionAlong (addBounded B (i.comp A)) l i` | **done** (`isExtensionAlong_weightedGenerator`, any `l`) |
| `spectrum_inter_halfPlane_addBounded`, Riesz theorems | `hi : Injective i` | **done** (`gaussianPhaseEmbedding_injective`) |
| `exists_generators_of_dense_reference_resolvent` | `hi : DenseRange i` | **done** (`denseRange_gaussianPhaseEmbedding`) |
| `exists_generators_of_dense_reference_resolvent` | `hB : B.IsClosed` | **S4b**: `B = closure(i l i⁻¹) - iA` is closed iff `i l i⁻¹` is closable; closability follows from dissipativity on `i(D(l))` (densely defined since `D(l)` dense and `i` has dense range) by `isClosable_of_re_inner_le` — currently in `FluidEquations/…/LinearStability/RangeLE.lean`, to be promoted to Toolkit |
| `exists_generators_of_dense_reference_resolvent` | `hdiss : re⟪B x, x⟫ ≤ ω‖x‖²` on `D(B)` | **S4b** (Thm 4.3): prove on the core `i(D(l))`, where `B(i g) = i(l g - K g)` (`isExtensionAlong_weightedDissipativePart`); extension to the closure is the (private) `forall_closure_of_forall` of `Toolkit/…/DissipativeCore.lean`, to be made public |
| `exists_generators_of_dense_reference_resolvent` | `hlam : ω + ‖iA‖ < λ`, `hl : λ ∈ resolventSet l` | **S3** (generation of `l`: every large real `λ`) |
| `spectrum_inter_halfPlane_addBounded` | `hLoc`, `hEig`, countable `s` (spectrum of `l` in `Re z > a`) | **S3** (`s = {0}`, eigenvalue 0 with null space `Π`) |
| `spectrum_inter_halfPlane_addBounded` | `hB`, `hlim` | from the semigroup bound of `B` (`spectrum_inter_halfPlane_generator_addBounded`), after S4b |
| `norm_comp_sub_projection_le_of_enlargement` | `hL : L.generator = addBounded B.generator (i.comp A)` | from `exists_generators_…` (S4c) |
| `norm_comp_sub_projection_le_of_enlargement` | `hi : IsExtensionAlong L.generator l.generator i` | **done** once `l` is a generator: `weightedGenerator_eq_addBounded` + `isExtensionAlong_weightedGenerator` |
| `norm_comp_sub_projection_le_of_enlargement` | `P`, `p`, `hP : P ∘ i = i ∘ p` | **S4c**: `p = Π` on the zero mode; `P f = Σ (∫∫ f ψᵢ) ψᵢ µ` with orthonormalized invariants (I3) |
| `norm_comp_sub_projection_le_of_enlargement` | `hB : B.IsBound MB ω`, `ω < a` | from `exists_generators_…` (`S.IsBound 1 ω`), `ω < 0` from Thm 4.3 |
| `norm_comp_sub_projection_le_of_enlargement` | `hl : ‖(1 - p) l(t)‖ ≤ Ml e^{at}` | **S3** (DMS hypocoercivity) |

### S4.4 What Thm 4.3 / Props 4.6–4.7 (S4b) need

Target (on the core, `f = µ^{1/2} g`, `g` in a core of `l`, e.g. Schwartz in `(x, v)` if S3
shows it is one): `re⟪-B_{δ,ε} f, f⟫_{L²(⟨v⟩^k)} ≤ -c₀‖⟨v⟩^{k+γ/2} f‖²` for some `ε, δ`, all
`k ≥ k*`. Since `⟪i u, i g⟫_𝓔 = ⟪u, µ⟨v⟩^{2k} g⟫_E`, `inner_gaussianDissipativePart` with
`ψ = µ⟨v⟩^{2k} g` gives the weighted pairing as `-⟪ν g, ψ⟫ - ¼∫Δg Δψ dµ_{Φ₂b₁} - ¼∫Δg Δψ dµ_{Φb₂}`
(+ the transport term, which vanishes: `⟪-v·∇ₓ f, ⟨v⟩^{2k} f⟫ = 0`). Needed from the local
line (`Preliminaries/`, `UpperBounds/`), all for the truncated kernels with constants uniform in
`ε` (paper's `‖θ² b₂‖_{L¹_θ}` and `‖b₁‖_{L¹_θ}` factors):

1. **Symmetric-to-asymmetric weak form**: `¼ ∫ B µµ⋆ (F′+F⋆′-F-F⋆)(W′+W⋆′-W-W⋆) =
   -∫ B (µ⋆ f + f⋆ µ)(W′ - W)` (`F = f/µ`, `W = ⟨v⟩^{2k} f`), i.e. `⟨Q(µ,f)+Q(f,µ), W⟩` in
   AMSY's form, for `B = Φ₂b₁` (cutoff, plain integrals) and `B = Φb₂` (truncation limit). The
   symmetrization of `CutoffIdentity` is the cutoff case pattern.
2. **Prop 3.1 for `b₂`** (4.24): the weight commutator `Γ^{b₂}(µ, h, h⟨v⟩^k)` with
   `|Γ^{b₂}_{1,2}| + Σ_{m=2}^6 |Γ^{b₂}_m| ≤ C_k ‖θ²b₂‖ ‖⟨v⟩^{γ/2+k} h‖²`, and `Γ^{b₂}_{1,1}` via
   azimuthal symmetry (`Γ^{(1)}_{1,1} = 0`, I14) plus the bound
   `|v-v⋆|^{1+γ}(⟨v⟩^{-2} - ⟨v′⟩^{-2}) ≤ 2^{3/2}⟨v⋆⟩³ sin(θ/2)` (AMSY p. 27; the `⟨v⟩²`, `⟨v⟩⁴` of
   (4.25) are misprints for `⟨v⟩^{-2}`, `⟨v⟩^{-4}`, I7). Uses Lemma 2.1 (weight expansion; the
   local line's `WeightExpansion`, `WeightGeometry`), `k > 9/2 + γ/2 + 2s` (and I17).
3. **(4.23) without the Fourier gain**: `⟨Q_{Φ,b₂}(µ, H), H⟩ ≤ C‖θ²b₂‖ ‖⟨v⟩^{γ/2}H‖²`
   (Dirichlet part `≤ 0`, cancellation lemma for the rest); dissipativity alone needs no
   `H^s` gain (audit §4 row Prop 4.6).
4. **`⟨Q_{Φ,b₂}(h, µ⟨·⟩^k), h⟨·⟩^k⟩ ≤ C_k ‖θ²b₂‖ ‖⟨v⟩^{γ/2+k}h‖²`**: second-order Taylor of
   `µ̃ = ⟨v⟩^k µ` + cancellation lemma (local line's `CancellationIdentity`/`CancellationEstimate`).
5. **Prop 4.7** (tail part `Φ₂b₁` and `-ν_{Φ₁b₁}`): `Φ₂(|u|) ≤ δ^γ⟨u⟩^{2γ}` (needs `χ = 1` on
   `[δ, δ⁻¹]`: a hypothesis on `χ`, not yet used); the weight-difference bound (4.28)–(4.29)
   `|⟨v′⟩^k - ⟨v⟩^k| ≤ (1+ν) sin^k(θ/2)⟨v⋆⟩^k + C_{k,ν} sin(θ/2)⟨v⟩^k⟨v⋆⟩` (local line's
   `WeightTransfer`/`KineticWeightTransfer` give first-order versions); the regular and singular
   changes of variables (Prop 2.3(a)/(b), I16) for `Q⁺_{Φ₂,b₁}(µ, h)`; the Gaussian lower bound
   `∫ µ(v⋆)|v - v⋆|^γ dv⋆ ≥ c⟨v⟩^γ` (`γ > 0`) for the loss term; `k > 4 + (3+γ)/2`.
6. **Thm 4.3** (choice of `ε₀`, `δ`): `‖θ²b₂‖_{L¹} ≲ ε^{2-2s}` (tail bound, `NonCutoff`
   `AngularMoments`) against `‖(1 - cos^{2k-3-γ}(θ/2) - 2(1+ν) sin^{k-(3+γ)/2}(θ/2)) b₁‖ ≳ ε^{-2s}`
   (lower bound `hlow`).
7. **Core**: Thm 4.3 on smooth `g` must reach `i(D(l))`; either S3 shows Schwartz (in `x, v`)
   is a core of `l`, or `weightedGenerator` is taken as the closure of the transport of
   `l|_{Schwartz}` and S3 proves the core property for the extension hypothesis.

### S4.5 Files (S4a)

| File | Lines (non-blank) | Content |
|---|---|---|
| `Spectral/Splitting.lean` | 156 (124) | `SpeedCutoff`, the three kernels, (4.1)–(4.3) for `B`, `µ_B`, Dirichlet form |
| `Spectral/BoundedPart.lean` | 618 (543) | marginals of `µ_B`, Cauchy–Schwarz, Gaussian ratio, `boundedPartOp`, Prop 4.8 on `L²(dv)` |
| `Spectral/WeightedEmbedding.lean` | 368 (309) | `compLpL` density/injectivity, symbols, `L²(⟨v⟩^k)`, `i`, `A_{δ,ε}`, `K_{δ,ε}`, Prop 4.8 |
| `Spectral/EnlargedOperator.lean` | 250 (204) | transport + closure, (4.3) and (4.21) as operator identities, G4 compatibility |
| `Spectral/CutoffIdentity.lean` | 385 (349) | `L_J = K_J - ν_J` (symmetrization), explicit (4.3) |
| **Total** | **1,777 (1,529)** | no appendices |

Calibration: audit P3 rows "(4.1)–(4.3), (4.21)" 0.3–0.45k and "Prop 4.8" 0.3–0.5k bottom-up
(0.6–0.9k and 0.6–1.0k calibrated, ×2): 1.2–1.9k calibrated against 1.78k built, which also
includes the explicit (4.3) identity (0.39k) and the generic transport/density lemmas.

### S4.6 The projections `p` and `P` (S4c, 2026-12-02)

Files `Spectral/PhaseMacroProjection.lean` (`p`, Gaussian side) and
`Spectral/WeightedMacroProjection.lean` (`P`, `L²(⟨v⟩^k)` side). Statement log: 60 rows of kind
`S4c …` in `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/statements/S4.tsv`.

**`p` (small space).** `phaseConstEmbedding d = UnitAddTorus.mFourierModeLp 0` is the
`x`-constant lift `J` (an isometry, since the torus has measure one); its adjoint is the zeroth
Fourier coefficient. `Eᵢ = J Φᵢ` (`phaseMacroBasis`) are the normalized collision invariants,
orthonormal (`orthonormal_phaseMacroBasis`), `phaseMacroSubspace d = span{Eᵢ} = J(macroSubspace d)`,
and `phaseMacroProj d g = Σᵢ ⟪Eᵢ, g⟫ Eᵢ`: AMSY's `π` with an orthonormal basis (I3 fixed).
Proved: `p = (phaseMacroSubspace d).starProjection`, `p = J Π J†`, and in Fourier variables
`(p g)^(n) = if n = 0 then Π ĝ(0) else 0` (`torusModeCoeff_phaseMacroProj`), which is the
form S3's mode-wise bounds need for G4's `hl`.

**Commutation of `p` with `l`.** S3's generator `l` is not fixed. For any `l` with
(hN) `l = 0` on `phaseMacroSubspace d` and (hC) `p ∘ l = 0` on `D(l)` (conservation laws),
`IsExtensionAlong l l p` (`p D(l) ⊆ D(l)`, `l p = p l = 0`), and for the semigroup
`l(t) p = p l(t) = p`. By `phaseMacroProj_eq_zero_iff`, (hC) only concerns the zero mode:
`Π ĝ(0) = 0` for `g` in the range of `l`. On the zero mode `L(µ)` satisfies both under (H↑)
alone, for every `d ≥ 2`: `exists_linearizedOperator_eq_zero`,
`macroProjL2_linearizedOperator`, `isExtensionAlong_macroProjL2_linearizedOperator`.

**`P` (large space) and the weight threshold.** `P = i ∘ R`, `R f = Σᵢ (∫∫ pᵢ f) Eᵢ`
(`weightedMacroPart`), i.e. `P f = Σᵢ (∫∫ pᵢ f) pᵢ µ` (`weightedPhaseMacroProj`). The
functional `f ↦ ∫ pᵢ f = ⟪pᵢ⟨v⟩^{-k}, ⟨v⟩^k f⟫` is bounded on `L²(⟨v⟩^k)` iff
`pᵢ⟨v⟩^{-k} ∈ L²(ℝᵈ)`; the energy invariant has degree 2, so the exact threshold is
**`k > d/2 + 2` (`k > 7/2` for `d = 3`)**, the hypothesis `hk : (d : ℝ) / 2 + 2 < k`
(`memLp_hydroPoly_mul_bracket_rpow`; only sufficiency is proved, necessity is the converse of
Hölder and is not formalized). Weaker than the paper's `k` in Cor 4.2 / Thm 4.4. Proved:
`R ∘ i = p`, `P ∘ i = i ∘ p`, `P ∘ P = P` (an oblique projection in `L²(⟨v⟩^k)`),
`‖P‖ ≤ ‖i‖ Σᵢ ‖pᵢ⟨v⟩^{-k}‖_{L²}`. Given G4's `hi` and (hN), (hC) for `l`: `L(t) P = P L(t) = P`
(the second by density of the range of `i`), `𝓛 P = P 𝓛 = 0` on `D(𝓛)`
(`isExtensionAlong_weightedPhaseMacroProj`), and
`‖L(t) f - P f‖ ≤ ‖(1 - P) L(t)‖ ‖f - P f‖`. Combined with G4,
`norm_semigroup_sub_weightedPhaseMacroProj_le_of_enlargement` is AMSY Cor 4.2 in the paper's
form `‖h(t) - π h₀‖ ≤ C e^{at} ‖(1 - π) h₀‖`, modulo the S3/S4b hypotheses listed below.

**G4 checklist, updated after S4c** (instantiation as in S4.3, `p = phaseMacroProj 3`,
`P = weightedPhaseMacroProj hk`, `k > 7/2`):

| Theorem | Hypothesis | Status |
|---|---|---|
| all | `E`, `X` complete normed `ℂ`-spaces; `H` Hilbert | **done** |
| all | `i : E →L X`, `A : X →L E` bounded | **done** (S4a) |
| all | `h : IsExtensionAlong (addBounded B (i.comp A)) l i` | **done** (S4a, any `l`) |
| `spectrum_inter_halfPlane_addBounded`, Riesz | `hi : Injective i` | **done** (S4a) |
| `exists_generators_of_dense_reference_resolvent` | `hi : DenseRange i` | **done** (S4a) |
| `exists_generators_of_dense_reference_resolvent` | `hB : B.IsClosed` | **S4b** (closability from dissipativity) |
| `exists_generators_of_dense_reference_resolvent` | `hdiss` | **S4b** (Thm 4.3) |
| `exists_generators_of_dense_reference_resolvent` | `hlam`, `hl : λ ∈ resolventSet l` | **S3** |
| `spectrum_inter_halfPlane_addBounded` | `hLoc`, `hEig`, countable `s` | **S3** |
| `spectrum_inter_halfPlane_addBounded` | `hB`, `hlim` | after S4b |
| `norm_comp_sub_projection_le_of_enlargement` | `hL` | from `exists_generators_…`, after S4b |
| `norm_comp_sub_projection_le_of_enlargement` | `hi : IsExtensionAlong L.generator l.generator i` | **done** once `l` is a generator (S4a) |
| `norm_comp_sub_projection_le_of_enlargement` | `P`, `p`, `hP : P ∘ i = i ∘ p` | **done** (S4c): `weightedPhaseMacroProj_comp_gaussianPhaseEmbedding`, `k > d/2 + 2` |
| `norm_comp_sub_projection_le_of_enlargement` | `hB : B.IsBound MB ω`, `ω < a` | after S4b |
| `norm_comp_sub_projection_le_of_enlargement` | `hl : ‖(1 - p) l(t)‖ ≤ Ml e^{at}` | **S3**; `p` is now fixed, and `torusModeCoeff_phaseMacroProj` reduces it to the modes (`Πₙ = Π` for `n = 0`, `0` otherwise) via Parseval |
| Cor 4.2 in AMSY's form (not a G4 hypothesis) | `L(t) P = P L(t) = P`, `P² = P` | **done** (S4c) given (hN), (hC) for `l` |
| (hN), (hC) for `l` | `l = 0` on `phaseMacroSubspace 3`; `Π (l g)^(0) = 0` | **S3**: zero-mode facts for `L(µ)` done (S4c, under (H↑)); S3 must show `l(J w) = J(L(µ) w)` and `(l g)^(0) = L(µ) ĝ(0)` |

| File | Lines (non-blank) | Content |
|---|---|---|
| `Spectral/PhaseMacroProjection.lean` | 307 (243) | mode lemma, semigroup-fixed projections (generic), `J`, `Eᵢ`, `p`, orthogonal projection, commutation, zero mode `L(µ)` |
| `Spectral/WeightedMacroProjection.lean` | 372 (317) | coefficients of pointwise maps, threshold, `ψᵢ`, `R`, `P`, `P ∘ i = i ∘ p`, `P² = P`, bound, commutation with `L(t)`, `𝓛`, Cor 4.2 form |
| **Total** | **679 (560)** | no appendices |

Generic lemmas placed here because of the S4c placement rule, to be promoted to Toolkit:
`torusModeCoeff_mFourierModeLp`, `torusModeCoeff_compLpL`, `norm_torusModeCoeff_apply_le`
(Torus Parseval / `GaussianSpace`), `semigroup_comp_eq_of_generator_eq_zero`,
`comp_semigroup_eq_of_generator_eq_zero` (Semigroup).

Performance note: on `GaussianPhaseSpace` (an `Lp` of `Lp`), `rw`, `set` and
`obtain … := f _ h` with unresolved arguments are slow (seconds each); the files use
`simp only`, term-mode `trans` and `have`-then-`obtain` instead, and `phaseMacroProj` takes `d`
explicitly (with `d` implicit, the coercion to a function searches with a metavariable type,
≈0.4 s each). No `maxHeartbeats` option is set.

## 9. S3: hypocoercive decay in the Gaussian phase space (2026-12-02)

Statement log: `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/statements/S3.tsv` (172 public declarations).

### 9.1 Files

| File | Lines (non-blank) | Content |
|---|---|---|
| `Spectral/DMS/Hypocoercivity.lean` | 442 (406) | generic: Lyapunov lemma, zero-mode decay, abstract L² hypocoercivity (DMS without (H3)) |
| `Spectral/DMS/ModeOperator.lean` | 354 (297) | transport `Aₙ = -2πi⟪n,v⟫` (generator of the multiplication group), weak mode operator `Lₙ` |
| `Spectral/DMS/ModeGeneration.lean` | 573 (531) | `D(T) ⊂ L²(⟨v⟩)` for `γ+2s ≥ 1`, dissipation, range (Lions), generation (Lumer–Phillips) |
| `Spectral/DMS/MacroTransport.lean` | 442 (381) | 4th/6th Gaussian moments, transport of macroscopic states (`‖AₙΠf‖²`, `⟪Φᵢ, AₙΠf⟫`) |
| `Spectral/DMS/HypocoercivityModes.lean` | 925 (799) | `B`, `N`, compensator `A`, (H4), macroscopic coercivity, uniform-in-`n` mode decay |
| `Spectral/DMS/GaussianDecay.lean` | 436 (373) | generic Fourier assembly on `L²(𝕋^ι; H)`, generator by modes, decay modulo `π` |
| **Total** | **3,172 (2,787)** | |

### 9.2 Route and findings

1. **DMS (H3) `Π (v·n) Π = 0` is false for linearized Boltzmann** (§6 above assumed it by parity).
   Parity kills only same-parity pairs; `⟪Φ_mass, (v·n)Φ_momⱼ⟫ = nⱼ` and
   `⟪Φ_momⱼ, (v·n)Φ_energy⟫ = (2/√6) nⱼ` (`inner_macroBasisL2_transportOp_macroProjL2`): the
   macroscopic transport is the linear acoustic system. DMS's own theorem is for one conservation
   law. The abstract theorem `C0Semigroup.norm_apply_le_of_hypocoercive` therefore uses
   `B = (1 - Π) T Π` (micro part of the transport, sees momentum and energy:
   `‖BΠf‖² = 4π²Σ(|n|²|β|² + ⟪n,β⟫²/3 + 10|n|²γ²)`) plus a Kawashima-type compensator
   `A f = -πi ⟪w, f⟫ Φ_mass`, `w = Σⱼ nⱼ Φ_momⱼ`, for the density; macroscopic coercivity holds with
   `λ_M = π² |n|²` (`macro_coercivity`). Entropy `½‖f‖² + ε re⟪(B† + A) f, f⟫`, `ε = ε₀/|n|²`.
2. **(H4) without an upper bound for `L(µ)`.** DMS's `‖A L f‖ ≤ C ‖(1-Π) f‖` needs
   `L(µ)(vⱼ vₖ µ^{1/2}) ∈ L²`. The abstract theorem asks only
   `‖B†(G f) + B†B f‖ ≤ K₁ √D(f) + K₂ ‖f - Π f‖` (implied by DMS's (H4) and (H1)); for Boltzmann
   this needs the `ψᵢ = Π AₙΦᵢ - AₙΦᵢ` in the **form domain**, which holds since they are
   Schwartz functions (`schwartzCore_le_coreCollisionDifferenceOp_domain`, S1). No He or
   NonIsotropicNorm upper bound is used.
3. **Generation needs `γ + 2s ≥ 1` (stronger than AMSY).** `Lₙ` is realized weakly
   (`modeOperator`: `⟪φ, Lₙ f⟫ = -⟪Tφ, Tf⟫ - ⟪Aₙφ, f⟫` for `φ ∈ D(T) ∩ D(Aₙ)`, `f ∈ D(T)`); it
   extends `L(µ) + Aₙ` on `D(L(µ)) ∩ D(Aₙ)` and is `L(µ)` for `n = 0`. The range condition
   (`exists_sub_modeOperator_eq`, Lions' lemma on the graph of `T`) holds for all parameters. The
   dissipation identity `re⟪Lₙ f, f⟫ = -‖Tf‖²` needs the transport term to pass to the limit along
   Schwartz approximants, i.e. `D(T) ⊂ L²(⟨v⟩)`; the weighted gap gives `D(T) ⊂ L²(⟨v⟩^{γ+2s})`,
   enough iff `γ + 2s ≥ 1`. **Open for `γ + 2s < 1`**: dissipativity of the weak realization
   (= uniqueness of weak solutions of `λu - Lₙu = g`, AMSY Prop 4.3 footnote 1, audit I5); it
   would follow from stability of `D(T)` under smooth cutoffs in `v`, which needs the `H^s`
   (triple-norm) lower bound of B3. Everything downstream of generation (abstract theorem,
   identities, coercivity, assembly) is parameter-free.
4. **Zero mode**: `Π L₀ = 0` (conservation) and the form-domain gap give
   `‖(1-Π) e^{tL₀} f‖ ≤ e^{-λt} ‖(1-Π) f‖` (`norm_sub_macroProjL2_modeSemigroup_zero_le`).
5. **Assembly** is generic (`phaseSemigroup S hS` on `L²(𝕋^ι; H)` from contraction semigroups
   `S n`, via Parseval). The projection `π = phaseMacroProj 3` is reused from the other agent's
   `Spectral/PhaseMacroProjection.lean` (read-only; my duplicate was removed).
6. Implementation note: `GaussianVelocitySpace 3` has two defeq `NormedSpace ℂ` instances (`Lp`
   and inner-product); unifying them inside generator domains times out, so the Boltzmann
   statements are about `phaseSemigroup S hS` with `(S n).generator = modeOperator K n`.

### 9.3 Main statements

```lean
-- Hypocoercivity (generic)
theorem C0Semigroup.norm_apply_le_of_hypocoercive (S : C0Semigroup ℂ H) (G : H →ₗ.[ℂ] H)
    (hG : S.generator = G) (U : Submodule ℂ H) [U.HasOrthogonalProjection]
    (B N A : H →L[ℂ] H) (D : H → ℝ) {lm lM K₁ K₂ b ν a ε : ℝ}
    (hB₁ : ∀ f, B (U.starProjection f) = B f) (hB₂ : ∀ f, U.starProjection (B f) = 0)
    (hA₁ : ∀ f, A (U.starProjection f) = A f) (hA₂ : ∀ f, U.starProjection (A f) = A f)
    (hdiss : ∀ x : G.domain, re ⟪G x, (x : H)⟫ ≤ -D x)
    (hmicro : ∀ x : G.domain, lm * ‖(x : H) - U.starProjection x‖ ^ 2 ≤ D x)
    (hmacro : ∀ x : G.domain, U.starProjection (G x) = N x)
    (haux : ∀ x : G.domain, ‖B† (G x) + B† (B x)‖ ≤
      K₁ * Real.sqrt (D x) + K₂ * ‖(x : H) - U.starProjection x‖)
    (hcoer : ∀ f, lM * ‖P f‖ ^ 2 + re (⟪A (N (P f)), P f⟫ + ⟪A (P f), N (P f)⟫) ≤ ‖B (P f)‖ ^ 2)
    (hlM : 0 < lM) (hb : ‖B‖ ≤ b) (hν : ‖N‖ ≤ ν) (ha : ‖A‖ ≤ a) (hε : 0 < ε)
    (hε₁ : 4 * ε * K₁ ^ 2 ≤ lM)
    (hε₂ : 4 * ε * ((K₂ + (b + 2 * a) * ν) ^ 2 + b * ν * lM) ≤ lm * lM)
    (hε₃ : 4 * ε * (b + a) ≤ 1) {t : ℝ} (ht : 0 ≤ t) (f : H) :
    ‖S t f‖ ≤ 2 * Real.exp (-(min lm (ε * lM) / 3) * t) * ‖f‖
-- (P = U.starProjection, B† = ContinuousLinearMap.adjoint B)

-- GaussianDecay (Boltzmann, d = 3)
theorem exists_modeSemigroups (H↓) (hγs : 1 ≤ γ + 2 * s) :
    ∃ S : (Fin 3 → ℤ) → C0Semigroup ℂ (GaussianVelocitySpace 3),
      (∀ n, (S n).generator = modeOperator K n) ∧ ∀ n, (S n).IsBound 1 0
theorem exists_phaseSemigroup_decay (S) (hSgen : ∀ n, (S n).generator = modeOperator K n)
    (hS : ∀ n, (S n).IsBound 1 0) (H↓) (hγs : 1 ≤ γ + 2 * s) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, 0 ≤ t →
      ‖((1 : GaussianPhaseSpace 3 →L[ℂ] GaussianPhaseSpace 3) - phaseMacroProj 3).comp
        (phaseSemigroup S hS t)‖ ≤ 2 * Real.exp (-κ * t)
```

### 9.4 What S4 can use

* `hl` of `C0Semigroup.norm_comp_sub_projection_le_of_enlargement`: `exists_phaseSemigroup_decay`
  with `E = GaussianPhaseSpace 3`, `l = phaseSemigroup S hS`, `p = phaseMacroProj 3`, `Ml = 2`,
  `a = -κ`; `phaseSemigroup_isBound` (contraction, for the resolvent hypothesis of
  `exists_generators_of_dense_reference_resolvent` via `mem_resolventSet_generator`).
* `l.generator` (needed for `IsExtensionAlong`): `torusModeCoeff_generator`,
  `mem_generator_domain_of_forall` with `(S n).generator = modeOperator K n`; on each mode
  `inner_modeOperator`, `mem_modeOperator_domain_of`, `modeOperator_eq_add`.
* Mode-level: `exists_modeSemigroup_decay`, `exists_formDomain_spectralGap`.

## S3b. Removing `γ + 2s ≥ 1` from generation (2026-12-02)

S3 (§9.2, item 3) proved dissipativity of the weak mode operators `Lₙ` only for `γ + 2s ≥ 1`,
which is stronger than AMSY's `0 < γ ≤ 1`, `0 < s < 1`. S3b removes it. **No hypothesis beyond
(H↓) remains**: the main theorems now assume `(h : HasAngularTailBound K s C) (hs : 0 < s)
(hs' : s < 1) (hγ : 0 ≤ γ + 2 * s) (ha haπ hc hk hlow)`, all implied by AMSY (1.3). The
superseded parts are §9.1's description of `ModeGeneration`, §9.2 item 3 and the `hγs` in §9.3.

### S3b.1 Route

Dissipation `re ⟪Lₙ f, f⟫ = -‖T f‖²` for `f ∈ D(Lₙ)` is the weak identity tested with `φ = f`;
`f` need not lie in `D(Aₙ)`. Test instead with the velocity cutoffs `χₖ f`,
`χₖ(v) = χ(v/(k+1))` (the library's `Landau.cutoff`):

1. `χₖ f ∈ D(Aₙ)` (compact support) and `re ⟪Aₙ (χₖ f), f⟫ = re ∫ conj(a) χₖ |f|² = 0`, since the
   symbol `a = -2πi⟪n, v⟫` is imaginary and `χₖ` real. The transport term vanishes exactly, for
   every `k`; no moment of `f` is used.
2. `χₖ f ∈ D(T)` with `‖T(χₖ f)‖² ≤ M (‖T f‖² + ‖f‖²)`, `M` independent of `k` and `f`
   (`exists_cutoffL2_mem_domain`, below).
3. `χₖ f → f` in `L²` (dominated convergence), so with the uniform bound,
   `⟪T(χₖ f), T f⟫ → ‖T f‖²` (`LinearPMap.tendsto_inner_apply_of_tendsto`: pair with `T x`,
   `x ∈ D(T†T)`, which is `⟪χₖ f, T†T x⟫`, and these `T x` approximate `T f` because `D(T†T)`
   is a core, `LinearPMap.exists_seq_adjointCompSelf_tendsto`).

The cutoff bound (2) comes from:

* **the Dirichlet form under a cutoff** (`exists_linearizedDirichletForm_mul_le`): for
  `|χ| ≤ 1` with Lipschitz constant `L`, `D(χ g) ≤ A D(g) + B ∫ ⟨v⟩^{γ+2s} g²`. Proof: `Δ` is a
  sum of two single-particle differences (AMUXY JFA 2012, §2.2), `D ≤ 2 P` (single-particle
  form, library); `P(χ g) ≤ 2 P(g) + ∫ (χ(v′) - χ(v))² µ(v⋆) g(v)²`; the commutator energy is
  `≤ B ∫ ⟨v⟩^{γ+2s} g²` by the angular minimum moment of the tail bound
  (`|v′ - v| = |v - v⋆| sin(θ/2)`, `∫ b min(|v′ - v|², (2/L)²) ≲ |v - v⋆|^{2s}`) and
  `∫ |v - v⋆|^{γ+2s} µ(v⋆) dv⋆ ≲ ⟨v⟩^{γ+2s}`; and `P ≤ D + B' ∫ ⟨v⟩^{γ+2s} g²` is the
  mixed-pairing cancellation of AMUXY (the library's TripleNormCoercivity ingredients).
* **forward support is not assumed**: the cancellation step needs it, so it is applied to the
  forward symmetrization `b̃(t) = (b(t) + b(-t)) 1_{t ≥ 0}` (`forwardPowerKernel`). Exchanging
  `v` and `v⋆` at fixed `σ` preserves `Δ` and the base measure and reverses the angle, so
  `D_K ≤ 2 D_{K̃}` and `D_{K̃} ≤ 2 D_K`; the tail bound passes to `b̃` with constant `5C`.
* **the weighted gap on `D(T)`** (S1, `exists_weighted_spectralGap`) plus the Gaussian
  macroscopic part: `∫ ⟨v⟩^{γ+2s} |g|² ≤ C (‖T g‖² + ‖g‖²)` (`exists_lintegral_bracket_rpow_le`,
  the old `exists_lintegral_bracket_le` with weight `⟨v⟩^{γ+2s}` and no `γ + 2s ≥ 1`).
* **closedness of `T`**: for Schwartz `φⱼ → f` in the graph norm, `χₖ φⱼ` is Schwartz, and
  `Δ(χₖ φⱼ) → Δ(χₖ f)` by the bound applied to `f - φⱼ`; so `χₖ f` is in the closure.

Remark on the hints. Hint 1 (the `H^s_{γ/2}` part of B3 on all of `D(T)`) is not needed: the
argument uses only the single-particle form, never the `H^s` norm. B3's `Main` theorem could not
have been used anyway: it assumes `θ^{2+2s} b(cos θ) → b₀` and forward support, both stronger
than AMSY's two-sided comparability (`exists_particleDirichletForm_le_of_power` is the public
form of the step of `TripleNormCoercivity/LowerBound` that needs only the tail bound and forward
support; that file keeps a private copy, which a later cleanup could replace by a call).

### S3b.2 Statements (changed)

```lean
-- ModeGeneration
theorem re_inner_modeOperator_self (h : HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ π) (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ sin θ * K.ang (cos θ))
    (n : Fin 3 → ℤ) (f : (modeOperator K n).domain) :
    re ⟪modeOperator K n f, f⟫ = -‖coreCollisionDifferenceOp K (modeOperatorFormElem f)‖ ^ 2
theorem exists_modeSemigroup (H↓) (n) :
    ∃ S, S.generator = modeOperator K n ∧ S.IsBound 1 0
-- HypocoercivityModes: norm_modeSemigroup_le, norm_sub_macroProjL2_modeSemigroup_zero_le,
-- exists_modeSemigroup_decay: hγs removed (hγ : 0 ≤ γ + 2 * s kept)
-- GaussianDecay
theorem exists_modeSemigroups (H↓) :
    ∃ S : (Fin 3 → ℤ) → C0Semigroup ℂ (GaussianVelocitySpace 3),
      (∀ n, (S n).generator = modeOperator K n) ∧ ∀ n, (S n).IsBound 1 0
theorem exists_phaseSemigroup_decay (S) (hSgen) (hS) (H↓) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, 0 ≤ t →
      ‖((1 : GaussianPhaseSpace 3 →L[ℂ] GaussianPhaseSpace 3) - phaseMacroProj 3).comp
        (phaseSemigroup S hS t)‖ ≤ 2 * Real.exp (-κ * t)
```
with (H↓) = `h hs hs' hγ ha haπ hc hk hlow` as above.

### S3b.3 New statements

```lean
-- FormCore (generic)
theorem LinearPMap.exists_seq_adjointCompSelf_tendsto (hT : Dense T.domain) (hc : T.IsClosed)
    (y : T.domain) : ∃ x : ℕ → T.adjointCompSelf.domain, x → y ∧ T x → T y
theorem LinearPMap.tendsto_inner_apply_of_tendsto (hT) (hc) (hx : xₖ → y) (hM : ∀ k, ‖T xₖ‖ ≤ M)
    (z : T.domain) : Tendsto (fun k => ⟪T xₖ, T z⟫) atTop (𝓝 ⟪T y, T z⟫)
-- CutoffCommutator
theorem exists_linearizedDirichletForm_mul_le (h : HasAngularTailBound K s C) (hs : 0 < s)
    (hs' : s < 1) (hγ : -3 < γ) (hk : ∀ r > 0, K.kin r = r ^ γ) (hL : 0 < L) :
    ∃ A B : ℝ≥0∞, A ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ {χ g}, Measurable χ → Measurable g → (∀ v, |χ v| ≤ 1) →
      (∀ v w, |χ v - χ w| ≤ L * ‖v - w‖) →
      linearizedDirichletForm K (χ * g) ≤ A * linearizedDirichletForm K g +
        B * weightedVelocityEnergy (γ + 2 * s) g
-- CutoffStability
theorem exists_lintegral_bracket_rpow_le (hs hs' hγ ha haπ hc hk hlow) :
    ∃ C ≠ ⊤, ∀ g : D(T), ∫⁻ v, ofReal (⟨v⟩ ^ (γ + 2s)) * ‖g v‖ₑ ^ 2 ≤ C * (‖T g‖ₑ² + ‖g‖ₑ²)
theorem exists_cutoffL2_mem_domain (H↓) :
    ∃ M : ℝ, ∀ (n : ℕ) (f : D(T)), ∃ hf : cutoffL2 n f ∈ D(T),
      ‖T ⟨_, hf⟩‖ ^ 2 ≤ M * (‖T f‖ ^ 2 + ‖f‖ ^ 2)
theorem tendsto_cutoffL2 (f) : Tendsto (fun n => cutoffL2 n f) atTop (𝓝 f)
```
Statement log: `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/statements/S3.tsv` (the former "STRONGER" rows updated, 28 new rows
tagged `[S3b]`; `exists_lintegral_bracket_le` and `ofReal_abs_re_inner_transportOp_le` removed,
`norm_macroBasisL2` and `exists_seq_schwartz_tendsto` moved to `CutoffStability`).

### S3b.4 Files

| File | Lines (non-blank) | Content |
|---|---|---|
| `Spectral/DMS/FormCore.lean` (new) | 151 (138) | generic: `D(T†T)` core for `T`; weak convergence of bounded graph sequences |
| `Spectral/DMS/CutoffCommutator.lean` (new) | 593 (552) | forward symmetrization, single-particle bound, commutator energy, `D(χ g)` estimate |
| `Spectral/DMS/CutoffStability.lean` (new) | 540 (501) | weighted bound `⟨v⟩^{γ+2s}` on `D(T)`, complex cutoff estimate, `cutoffL2`, stability of `D(T)` |
| `Spectral/DMS/ModeGeneration.lean` (edited) | 285 (253), was 573 | transport pairing of cutoffs, new dissipation proof, `hγs` removed |
| `Spectral/DMS/HypocoercivityModes.lean` (edited) | 923 (797) | `hγs` removed |
| `Spectral/DMS/GaussianDecay.lean` (edited) | 437 (374) | `hγs` removed |

New code 1,284 lines (1,191 non-blank); `ModeGeneration` lost 288 lines (the `L²(⟨v⟩)` route).
The new modules are imported by `ModeGeneration` (not registered in `KineticTheory/All.lean`).
`#print axioms` of the changed main theorems: `propext`, `Classical.choice`, `Quot.sound`.

### S3b.5 Notes

* The cutoffs reuse `Landau.cutoff` (`Equations/Landau/CoercivityDensity`), so `CutoffStability` imports
  that file. A generic velocity cutoff exists twice in the library (`Landau.cutoff`,
  `Implosion/Calculus/Density.XCutoff`); both belong in `KineticTheory/Calculus`, which is a
  cleanup for the coordinator (not done here: outside the allowed files).
* Performance: `set` on `coreCollisionDifferenceOp K` (and on functions of its domain) inside
  the stability proof timed out (`whnf`); the proof uses explicit terms and a private helper
  instead. No `maxHeartbeats` option is set.

## S4d. Assembly of Thm 4.4 and Cor 4.2, conditional on Thm 4.3 (2026-12-02)

Files `Spectral/DMS/GeneratorModes.lean` (the Gaussian generator `l`) and `Spectral/DMS/Enlargement.lean`
(G4 instantiated). Statement log: `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/statements/S4D.tsv` (30 rows). Every G4 hypothesis is
discharged except the two that need Thm 4.3; those are the only extra premises of the final
theorems.

### S4d.1 The two premises

With `l = (phaseSemigroup S hS).generator`, `i = gaussianPhaseEmbedding 3 k`,
`K_{δ,ε} = gaussianPhaseBoundedPart K χ ε`, `𝓔 = WeightedPhaseSpace 3 k`:

```lean
(hD : ∀ g : (phaseSemigroup S hS).generator.domain,
  RCLike.re ⟪gaussianPhaseEmbedding 3 k ((phaseSemigroup S hS).generator g -
    gaussianPhaseBoundedPart K χ ε g), gaussianPhaseEmbedding 3 k g⟫_ℂ ≤
      ω * ‖gaussianPhaseEmbedding 3 k g‖ ^ 2)          -- with (hω : ω < 0)
(hC : (transportAlong (gaussianPhaseEmbedding 3 k) (phaseSemigroup S hS).generator).IsClosable)
```

* **(D)** is Thm 4.3 on the core `i(D(l))`: there `-B_{δ,ε}(i g) = i(l g - K_{δ,ε} g)`
  (`isExtensionAlong_weightedDissipativePart`), so (D) reads `re⟪-B f, f⟫_𝓔 ≤ ω‖f‖²_𝓔` for
  `f ∈ i(D(l))`. AMSY's Thm 4.3 gives `≤ -c‖⟨v⟩^{γ/2} f‖² ≤ -c‖f‖²`; (D) needs only some `ω < 0`
  and some cutoff parameters `χ, ε`, so it is weaker. Whoever proves Thm 4.3 must reach every
  `g ∈ D(l)` (S4.4 item 7: the weak mode realization; Schwartz functions in `(x, v)` would have
  to be shown a core of `l`, or the estimate proved directly on `D(l)` mode by mode).
* **(C)** is closability of `i l i⁻¹` on `i(D(l))`. It follows from (D): `D(l)` is dense
  (generator) and `i` has dense range, so `i(D(l))` is dense, and on it
  `re⟪(i l i⁻¹) x, x⟫ ≤ (ω + ‖i A_{δ,ε}‖)‖x‖²`; then `isClosable_of_re_inner_le`
  (`FluidEquations/…/LinearStability/RangeLE.lean`) applies. That lemma is not imported (no
  FluidEquations dependency, no copy); once it is moved to the Toolkit (user approval), (C) is
  discharged by one call plus the density fact, and the final theorems can drop it.

Instantiation once Thm 4.3 is proved as `∀ g, re⟪i (l g - K g), i g⟫ ≤ ω ‖i g‖²` with `ω < 0`:
pass it as `hD` (one line); `hC` is one call of the moved closability lemma.

### S4d.2 G4 checklist, final

Instantiation: `E = GaussianPhaseSpace 3`, `X = H = WeightedPhaseSpace 3 k`,
`i = gaussianPhaseEmbedding 3 k`, `A = weightedPhaseBoundedPart K χ ε k`,
`B = weightedDissipativePart l K χ ε k`, `l = (phaseSemigroup S hS).generator`,
`p = phaseMacroProj 3`, `P = weightedPhaseMacroProj hkw`.

| G4 theorem | Hypothesis | Discharged by |
|---|---|---|
| all | spaces, `i`, `A` bounded | S4a |
| all | `h : IsExtensionAlong (addBounded B (i ∘ A)) l i` | `isExtensionAlong_weightedGenerator` (S4a) |
| spectrum, lift | `hi : Injective i` | `gaussianPhaseEmbedding_injective` |
| generation | `hi : DenseRange i` | `denseRange_gaussianPhaseEmbedding` |
| generation | `hB : B.IsClosed` | **(C)** + `IsClosable.closure_isClosed` + `isClosed_addBounded` (new) |
| generation | `hdiss` on `D(B)` | **(D)** on the core + `re_inner_enlargedDissipativePart_le` (new; via `LinearPMap.forall_closure_of_forall`, made public) |
| generation | `hlam`, `hl : λ ∈ ρ(l)` | `λ = |ω| + ‖iA‖ + 1`; `mem_resolventSet_generator` + `phaseSemigroup_isBound` (`mem_resolventSet_phaseSemigroup_generator`) |
| spectrum (`spectrum_inter_halfPlane_generator_addBounded`) | `hB : B.IsBound 1 ω`, `ω ≤ a` | generation output; `a = -min κ (-ω)` |
| spectrum | countable `s`, `hLoc` | `s = {0}`; `spectrum_phaseSemigroup_generator_inter_halfPlane` (new generic `C0Semigroup.spectrum_generator_inter_halfPlane_eq`: spectral inclusion + `T(t) = P + (1-P)T(t)`) |
| spectrum | `hEig` | `hasEigenvalue_zero_phaseSemigroup_generator` (eigenvector `µ^{1/2}`) |
| `eigenvector_lift_of_enlargement` | `closedBall 0 r ⊆ ρ(B)`, `sphere 0 r ⊆ ρ(l)`, `hR` | `r = min κ (-ω)/2`; `mem_resolventSet_generator`; `hLoc`; second part of the spectrum theorem |
| decay (`norm_comp_sub_projection_le_of_enlargement`, via S4c) | `hL`, `hB`, `ω < a` | generation output; `a = max (-κ) (ω/2)` |
| decay | `hi : IsExtensionAlong L.generator l.generator i` | `isExtensionAlong_weightedGenerator_of_eq` |
| decay | `hP : P ∘ i = i ∘ p` | S4c, `k > 7/2` |
| decay | `hl : ‖(1-p) l(t)‖ ≤ Ml e^{at}` | `exists_phaseSemigroup_decay` (S3), `Ml = 2`, `e^{-κt} ≤ e^{at}` |
| S4c (Cor 4.2 form) | (hN) | `exists_phaseSemigroup_generator_eq_zero` (`L₀ w = 0` on the zero mode, `exists_modeOperator_zero_eq_zero`) |
| S4c | (hC) | `phaseMacroProj_phaseSemigroup_generator` (`Π L₀ = 0`, `macroProjL2_modeOperator`) |

Nothing else was needed from G4. Two generic additions were (`isClosed_addBounded`, the
core-to-closure extension); the localization of `σ(l)` needed the spectral-inclusion argument
(four generic `C0Semigroup` lemmas in `GeneratorModes`, candidates for
`Toolkit/FunctionalAnalysis/Semigroup/Spectral`).

### S4d.3 Final statements

(H↓) = `(h : HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s)
(ha : 0 < a) (haπ : a ≤ π) (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ) (hlow : …)`, AMSY (1.3)
as in S3b. `S` is any family of mode semigroups with `(S n).generator = modeOperator K n` and
`(S n).IsBound 1 0` (`exists_modeSemigroups`).

```lean
theorem exists_spectrum_weightedGenerator_eq (S hSgen hS) (H↓) (χ ε) (k : ℝ≥0) {ω} (hω : ω < 0)
    (hD) (hC) :
    ∃ κ : ℝ, 0 < κ ∧
      spectrum (weightedGenerator l k) ∩ {z | -κ < z.re} = spectrum l ∩ {z | -κ < z.re} ∧
      spectrum l ∩ {z | -κ < z.re} = {0} ∧
      ∀ f : WeightedPhaseSpace 3 k,
        (∃ hf : f ∈ (weightedGenerator l k).domain, weightedGenerator l k ⟨f, hf⟩ = 0) ↔
          f ∈ (phaseMacroSubspace 3).map (gaussianPhaseEmbedding 3 k)          -- Thm 4.4
theorem exists_norm_weightedSemigroup_sub_weightedPhaseMacroProj_le (S hSgen hS) (H↓) (χ ε)
    (k : ℝ≥0) (hkw : ((3 : ℕ) : ℝ) / 2 + 2 < k) {ω} (hω : ω < 0) (hD) (hC) :
    ∃ L : C0Semigroup ℂ (WeightedPhaseSpace 3 k), L.generator = weightedGenerator l k ∧
      ∃ κ : ℝ, 0 < κ ∧ ∃ M : ℝ, ∀ t ≥ 0, ∀ f,
        ‖L t f - weightedPhaseMacroProj hkw f‖ ≤ M * exp (-κ * t) * ‖f - weightedPhaseMacroProj hkw f‖
                                                                          -- Cor 4.2
```

`(phaseMacroSubspace 3).map i = span{i Eᵢ} = span{pᵢ µ} = span{µ, v µ, |v|² µ}`. Thm 4.4 holds for
every `k ≥ 0` (the null-space identification uses G4's eigenvector lift, not `P`); Cor 4.2 needs
`k > 7/2` only for `P`. Both are weaker than AMSY's `k`. The eigenpair claim (I4) is not stated.
Intermediate, generic in the Gaussian semigroup `l`: `exists_weightedSemigroup` (generation, no
kernel hypothesis), `exists_spectrum_weightedGenerator_eq_of_dissipative`,
`exists_norm_semigroup_sub_weightedPhaseMacroProj_le`; on the Gaussian side,
`exists_spectrum_phaseSemigroup_generator` (AMSY Thm 4.2 corrected: decay, `σ(l)` near the axis
is `{0}`, `ker l = span{µ^{1/2}, v µ^{1/2}, |v|² µ^{1/2}}`, under (H↓) only).
`#print axioms` of all of them: `propext`, `Classical.choice`, `Quot.sound`.

### S4d.4 Implementation notes

* **Two instance paths.** `C0Semigroup.generator` takes `[NormedSpace ℝ X]`; for
  `GaussianVelocitySpace 3` and `GaussianPhaseSpace 3` the generic `phaseSemigroup` lemmas carry
  `NormedSpace.complexToReal` (and the inner-product `NormedSpace ℂ`), the Boltzmann statements
  `Lp.instNormedSpace`. The instances are defeq and the check is fast on closed terms (`rfl`,
  ascribed `have`), but `rw`, `obtain`, `rintro rfl` and `set` time out when the goal contains
  generator domains. Pattern used: restate a generic result by an ascribed `have` in the
  file's instances; transfer between `(S n).generator` and `modeOperator K n` by `subst` in a
  generic helper; use `Exists.elim`, `congrArg`, `.1/.2` instead of `obtain`/`rw`. No
  `maxHeartbeats` option is set.
* **Toolkit edit (reported).** `Toolkit/FunctionalAnalysis/Semigroup/Stability/DissipativeCore.lean`:
  the private `C0Semigroup.forall_closure_of_forall` is now public as
  `LinearPMap.forall_closure_of_forall` (statement unchanged; the one call site updated), as
  planned in §S4.3. No Spectral file was edited.
* `modeOperator K 0 = linearizedOperator K` (domains equal) is not proved; it is not needed (S4d
  uses only `L₀ ⊇ L(µ)` on macroscopic functions and `Π L₀ = 0`).

### S4d.5 Files

| File | Lines (non-blank) | Content |
|---|---|---|
| `Spectral/DMS/GeneratorModes.lean` | 431 (382) | generic: spectral localization from decay modulo a projection, stationary vectors; Boltzmann: `L₀` on macroscopic functions, `l` by modes, (hN), (hC), `hEig`, resolvent points, `σ(l)` near the axis, `ker l` |
| `Spectral/DMS/Enlargement.lean` | 401 (363) | generic: closed + bounded, core-to-closure dissipativity; generation on `𝓔`; Thm 4.4 and Cor 4.2 for a Gaussian `l`; the AMSY statements |
| **Total** | **832 (745)** | no appendices |

New modules (not registered in `KineticTheory/All.lean`):
`PDEResLib.KineticTheory.Equations.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.GeneratorModes`,
`PDEResLib.KineticTheory.Equations.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.Enlargement`.

## Paper route: PA/PB interface (2026-12-02)

Part PA (Lemmas 2.2–2.3, Props 4.1–4.2, Thm 4.1) proves, and part PB (Prop 4.3, Cor 4.1, Prop 4.4,
Lemma 4.1, Prop 4.5, Thm 4.2) assumes, the following corollary of Thm 4.1 (namespace
`KineticTheory.Boltzmann.AMSY`, `open KineticTheory.AveragingLemma` for `velocityFrequencyEnergy`,
`𝓕` = Mathlib's `L²` Fourier transform `MeasureTheory.Lp.fourierTransformₗᵢ` (import
`Mathlib.Analysis.Fourier.LpSpace`), coerced to a function with `⇑(… : GaussianVelocitySpace 3)`):

```lean
theorem exists_coercive_gaussianDissipativePart {K : CollisionKernel 3} {s γ a c : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1) (hγ : 0 < γ)
    (hγ' : γ ≤ 1) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hkm : Measurable K.kin)
    (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Set.Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ (χ : SpeedCutoff) (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧ (∀ r, χ r ≠ 0 → δ ≤ r ∧ r ≤ δ⁻¹) ∧
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ g : (gaussianDissipativePart K χ ε).domain,
        velocityFrequencyEnergy s ⇑(𝓕 (g : GaussianVelocitySpace 3) : GaussianVelocitySpace 3) ≠ ⊤ ∧
        c₀ * (‖(g : GaussianVelocitySpace 3)‖ ^ 2 +
            (velocityFrequencyEnergy s ⇑(𝓕 (g : GaussianVelocitySpace 3) : GaussianVelocitySpace 3)).toReal) ≤
          -RCLike.re ⟪gaussianDissipativePart K χ ε g, (g : GaussianVelocitySpace 3)⟫_ℂ
```

PB states its results with the hypothesis part as a premise, for fixed `χ ε` (`HΛ`):
`∃ c₀ > 0, ∀ g : (gaussianDissipativePart K χ ε).domain, E_s(𝓕 g) ≠ ⊤ ∧ c₀ (‖g‖² + E_s(𝓕 g)) ≤
-Re⟪gaussianDissipativePart K χ ε g, g⟫` (exactly the body after `∃ c₀`), plus, if needed, the
support property of `χ` (`χ r ≠ 0 → δ ≤ r ≤ δ⁻¹`). PC instantiates with the theorem above.
The kernel hypothesis list is (H↓) of §S3b with `0 < γ ≤ 1` (AMSY (1.3)) and `Measurable K.kin`
(AMSY's `Φ = |u|^γ`); the final list is fixed when PA is done (only removals). Files of PA in
`Spectral/GaussianSpectrum/`: `PositiveNegativeParts` (Lemma 2.2), `GrazingFourier` (Lemma 2.3),
`GrazingDissipation` (Prop 4.1), `CutoffDissipation` (Prop 4.2), `Dissipation` (Thm 4.1 and
the corollary above), plus helper files prefixed `Grazing`/`Cutoff`. PB uses `Viscosity`, `Weyl`,
`Eigenbasis`, `RelativeCompactness`, `EssentialSpectrum`, `SpectrumLocalization`.

## Paper route: PB (Prop 4.3, Cor 4.1, Prop 4.4, Lemma 4.1, Prop 4.5, Thm 4.2), 2026-12-02

Files in `Spectral/GaussianSpectrum/` (statement log `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/statements/PB.tsv`, 111 rows):

| File | Lines (non-blank) | Content |
|---|---|---|
| `Weyl.lean` | 171 (147) | generic: `discreteSpectrum`, `essentialSpectrum` (Browder), `IsRelativelyCompact`, sequential criterion, **Weyl/Kato IV.5.35** for `B + K`, resolvent from lower bound + onto |
| `NullSpace.lean` | 194 (169) | null space of `L(µ) - v·∇ₓ`, direct, mode by mode |
| `Viscosity.lean` | 929 (822) | generic complex Lax–Milgram (real splitting (4.13)), weak compactness, viscous problem, vanishing viscosity; **Prop 4.3** on modes and on `L²_{x,v}` |
| `RelativeCompactness.lean` | 603 (544) | low-pass filter, **compactness in velocity**, `HΛ` on the form domain, compactness on `D(T)` |
| `Eigenbasis.lean` | 616 (579) | generic complex eigenbasis theorem, real spectrum of self-adjoint operators; `L₀ = L(µ)`, **Remark 4.1**, **Prop 4.4**, `K` `Λ`-compact, **Cor 4.1** |
| `EssentialSpectrum.lean` | 377 (344) | Fourier-mode convergence, **Lemma 4.1** (premise removed, see "Lemma 4.1 repair"), **Prop 4.5 / Thm 4.2** |
| **Total** | **2,890 (2,605)** | no appendices |

The premise `HΛ` is `DissipativeEstimate K χ ε s c₀` (exactly the body of PA's corollary, with
`c₀` explicit, `0 < c₀` a separate hypothesis). Kernel hypotheses: (H↓) of §S3b; `γ + 2s > 0`
where compactness is used (Prop 4.4, Cor 4.1, Lemma 4.1, Prop 4.5), weaker than AMSY's `γ > 0`.
`L(µ) - v·∇ₓ` is S3's `l = (phaseSemigroup S hS).generator` (`hSgen : ∀ n, (S n).generator =
modeOperator K n`); `L(µ)_D = l - K_{δ,ε}` (`dissipativePhaseOperator`), on mode `n`:
`Lₙ - K` (`dissipativeModeOperator`).

**Main statements.**
* Prop 4.3: `mem_resolventSet_dissipativePhaseOperator`: `-κ < re z → z ∈ ρ(L(µ)_D) ∧
  ‖R(z)‖ ≤ (re z + κ)⁻¹`, given the form version `κ‖g‖² ≤ ‖Tg‖² + re⟪Kg, g⟫` on `D(T)`
  (= `(formCoercive_of_dissipative … hΛ g).1` with `κ = c₀`); `spectrum_…_subset`: `σ ⊆ {re ≤ -κ}`.
* Remark 4.1: `mem_resolventSet_gaussianDissipativePart` (zero mode, via `L₀ = L(µ)`).
* Prop 4.4: `exists_hilbertBasis_linearizedOperator_eigenvectors`: a Hilbert basis of `L²_v` of
  eigenvectors of `L(µ)` with real eigenvalues.
* Cor 4.1: `essentialSpectrum_linearizedOperator_subset`: `σ_ess(L(µ)) ⊆ {im = 0, re ≤ -c₀}`,
  `σ(L(µ)) ∩ {re > -c₀}` countable and contained in the discrete spectrum.
* Lemma 4.1: `isRelativelyCompact_gaussianPhaseBoundedPart` (premise `HasSpatialRegularity`;
  removed 2026-12-02, see "Lemma 4.1 repair").
* Prop 4.5 / Thm 4.2: `spectrum_phaseSemigroup_generator_inter_subset`: `σ_ess(l) ⊆ {re ≤ -c₀}`,
  `σ(l) ∩ {re > -c₀}` countable, isolated eigenvalues with finite-rank Riesz projections.
* Null space: `phaseSemigroup_generator_eq_zero_iff_mem`: `l g = 0 ↔ g ∈ span{Eᵢ}` (x-constant
  `µ^{1/2}, vµ^{1/2}, |v|²µ^{1/2}`), under (H↓) only.

`#print axioms` of all 16 main theorems: `propext`, `Classical.choice`, `Quot.sound`. Two theorems
set `maxHeartbeats 1600000` (reason recorded in `EssentialSpectrum.lean`: elaboration on the
domains of the phase generator, an `Lp` of `Lp` with two defeq `NormedSpace ℂ` paths). Both removed
in the Lemma 4.1 repair.

**Repairs and deviations (each recorded in the file docstrings).**
1. (4.19) cites "Corollary 4.3"; it is Prop 4.3 (used as such).
2. Thm 4.2's eigenpair claim is false (I4); not stated. The null space is proved directly.
3. **Lemma 4.1 (genuine gap).** The paper applies Bouchut [12, Prop. 1.1] with the transport source
   `L(µ)_D hₙ`. The transport equation is `v·∇ₓ hₙ = -L(µ)_D hₙ - Λ hₙ`, and `Λ hₙ` is not bounded
   in `L²` (only in the dual of the form domain); Prop. 1.1 needs an `L²` source. The library's
   periodic Bouchut lemma (`periodicSpatialEnergy_le_of_weakStationaryTransport`) therefore does
   not apply. The `x`-regularity is the premise `HasSpatialRegularity l K χ ε`:
   `∃ σ > 0, ∃ D ≠ ⊤, ∀ h ∈ D(L(µ)_D), ∑ₙ |n|^{2σ} ‖ĥ(n)‖² ≤ D (‖h‖² + ‖L(µ)_D h‖²)`. Everything
   else in Lemma 4.1 is proved. Discharging it needs an averaging lemma with a source in the dual
   of the form domain (Bouchut's general theorem with `(1-Δ_v)^{β/2}`-sources and an `H^β` upper
   bound for the form of `Λ`), or a multiplier argument at each mode (test `Lₙ g` with
   `ψ(v)g`, `ψ = χ(v) θ(v·n/|n|)`: `D(T)` stability under smooth cutoffs as in `DMS/CutoffStability`,
   plus a slab estimate from the `H^s` bound). **Resolved** (Bouchut Theorem 1.3 after a velocity
   cutoff): see "Lemma 4.1 repair" below; the premise is deleted.
4. Prop 4.3: the viscosity `ε L_P` on `H = H¹_{x,v}(⟨v⟩^{γ/2+1})²` needs Prop 2.2 (an upper bound
   of `Λ` on `H¹`) to make the form bounded; used instead: the form domain of `L(µ)` (energy space
   of `Λ`) and the transport viscosity `-η(v·∇ₓ)²` (on a mode `η‖Aₙu‖²`). Lax–Milgram by the
   real splitting (4.13); weak = strong because `Lₙ` is the maximal weak realization (I5, solved in
   `DMS`); uniqueness by (4.16) = dissipation identity. Solved mode by mode, uniformly in `n`.
5. Compactness ("`{hₙ}` is compact in `L²_v`"): `HΛ` controls `‖g‖² + ∫|ξ|^{2s}|ĝ|²` but not the
   weight `⟨v⟩^{γ/2}` of Thm 4.1; the weight comes from the weighted spectral gap on the form domain
   (`exists_lintegral_bracket_rpow_le`), hence `γ + 2s > 0`.
6. Prop 4.4 inverts `1 - L(µ)` instead of `L(µ)` on `Ker^⊥` (same estimate (4.17)).

**What the paper's route does not give (for PC, final assembly).** With the eigenpair claim
dropped, §4.1 gives only the *location* of the spectrum of `l = L(µ) - v·∇ₓ` on `L²_{x,v}`:
`σ_ess(l) ⊆ {re ≤ -c₀}` and isolated eigenvalues of finite multiplicity in `{re > -c₀}`. It does
**not** give: (a) that `0` is the only eigenvalue in `{re > -c₀}` or in any strip `{re > -κ}`
(on modes `n ≠ 0`, `Lₙ = L(µ) - 2πi v·n` may have eigenvalues with `-c₀ < re < 0`, the
hydrodynamic modes; the paper's argument excluding them is the false eigenpair claim);
(b) any decay of `e^{tl}` (spectral bound ≠ growth bound; and even the spectral bound is not
determined); (c) hence neither G4's hypothesis `hl` nor the "same spectral gap" of Thm 4.4 /
Cor 4.2. These still come from `Spectral/DMS` (hypocoercive decay, `exists_phaseSemigroup_decay`),
or must be stated conditionally on it. What the paper's route does give for PC: Prop 4.3
(`L(µ)_D` generates with growth `-c₀`, resolvent bound), the discreteness above `-c₀` (with the
Lemma 4.1 premise), and the null space (unconditional).

Promotion candidates (generic, kept here by the placement rule): `Weyl.lean` entirely,
`exists_forall_eq_inner_of_coercive`, `exists_subseq_tendsto_inner(_graph)`, `pairOp`/viscous
space, `mem_resolventSet_of_modes`, `torusDiag`, `tendsto_of_forall_torusModeCoeff`,
`exists_hilbertBasis_eigenvectors_of_isCompactOperator` (complex version of Toolkit's
`CompactSymmetric.exists_hilbertBasis_eigenvectors`; merge), `mem_resolventSet_of_isSelfAdjoint`,
the low-pass filter and `tendsto_of_tendsto_inner_of_lintegral_le`.

## Paper route: PA results (Lemma 2.2, Lemma 2.3, Props 4.1–4.2, Thm 4.1), 2026-12-02

All in `Spectral/GaussianSpectrum/`, namespace `KineticTheory.Boltzmann.AMSY`, no `sorry`, axioms
`propext, Classical.choice, Quot.sound`. Statement log: `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/statements/PA.tsv`.

| file | lines | content |
|---|---|---|
| `PositiveNegativeParts` | 229 | Lemma 2.2 (`sobolevEnergy_posPart_add_negPart_bounds`), `realL2`, `sobolevEnergy` |
| `GrazingFourier` | 507 | Lemma 2.3 Fourier step for `L¹ ∩ L²` inputs (Gaussian mollification + width comparison) |
| `GrazingCancellation` | 891 | reduction to `h^±` with the cancellation term, `grazingMoment = ‖θ² b₂‖` |
| `GrazingWeight` | 751 | `|u|^γ → ⟨v⟩^{γ/2}` ([9] Prop 2.1), commutator and near-diagonal terms |
| `GrazingMixedPairing` | 692 | (4.8) |
| `GrazingDissipation` | 433 | Lemma 2.3 (`exists_lemma23`), Prop 4.1 (`exists_grazing_dissipation`) |
| `CutoffDissipation` | 1050 | Prop 4.2 (`exists_cutoff_dissipation`, `exists_cutoff_dissipation_of_small`) |
| `FrequencyEnergy` | 198 | `E_s` tools: Gagliardo link, re/im, Schwartz finiteness, Lipschitz multiplier, Fatou |
| `Dissipation` | 869 | Thm 4.1 (form / weighted / unweighted / Schwartz) and `exists_coercive_gaussianDissipativePart` |

Total 5620 lines (no appendices, so the same count with and without). The interface theorem has exactly the statement recorded in
"Paper route: PA/PB interface" above, with `χ = windowCutoff δ = 1_{[δ, δ⁻¹]}`.

### Repairs and deviations (all minimal, each recorded in the module docstrings)

1. **Lemma 2.3, constant.** The library's Fourier lower bound is existential in its constant, so
   `c` depends on `ε`; the error constant `C` is independent of `ε` (what Thm 4.1 uses). The
   paper's proof is followed; for non-smooth `h^±` the library bound (stated for core functions)
   is extended by Gaussian mollification, Jensen and a comparison of Gaussian widths.
2. **Prop 4.1, partition of unity of [9].** Replaced by removal of the near-diagonal region
   `|u| < r` (translation-invariant, bounded by `C r^{2s} E_s`, absorbed for small `r`). This
   costs the extra error `2λ ε^{-2s} ‖⟨v⟩^{γ/2} h‖²`, which is also the price of stating the full
   `Ḣ^s` energy of the parts instead of `|ξ| ≥ 1/ε`; Thm 4.1 absorbs it with `‖b₁‖ ≳ ε^{-2s}`.
   Prop 4.1 needs `E_s(⟨v⟩^{γ/2} h) < ∞` for the absorption (true on Schwartz functions).
3. **(4.8).** Proved through the library's mixed-pairing decomposition; the paper's `µ^{1/103}`
   weight is replaced by `⟨v⟩^γ` (weaker conclusion, sufficient for Thm 4.1).
4. **Prop 4.2, backward angles.** The paper's `b₁` lives on `|sin θ| ≥ ε`; the library cut is
   `b 1_{θ > ε}`, keeping `θ` near `π`. There `⟨µ^{-1/2} Q⁺(µ^{1/2} h, µ), h⟩` is of loss type
   with no small factor; it is bounded by `C m_π ‖⟨v⟩^{γ/2} h‖²`, `m_π = ‖b 1_{θ>π/2}‖`,
   independent of `δ, ε`, and Thm 4.1 absorbs it via `‖b₁‖ → ∞`. The paper's "other two terms
   left to the reader" are written out (`lintegral_enorm_mul_swap_le`,
   `lintegral_enorm_mul_post_le`, `lintegral_enorm_mul_post_swap_le`). The paper's
   `|v′⋆| ≥ (ε/2)|v| - 2|v⋆|` becomes `(ε/π)|v| - 2|v⋆|` for the library cut.
5. **Thm 4.1, constants.** The paper's `ε₀` formula is loose; `ε`, `δ`, `λ` are chosen
   explicitly (`exists_dissipation_form`), `γ > 0` is required (as in the paper's
   `δ^γ < (c/2C) ε^{2γ}`).
6. **Thm 4.1, unweighted energy.** The interface needs `E_s(g)` without weight; the weight
   `⟨v⟩^{-γ/2}` is dropped as a `1`-Lipschitz multiplier bounded by `1`
   (`exists_velocityFrequencyEnergy_mul_le`, Toolkit's `fracDiffENorm_smul_le_of_lipschitzWith`).
7. **Operator domain.** The estimate is proved on complex Schwartz functions (real and imaginary
   parts) and extended to `D(-Λ)` by `exists_seq_schwartz_tendsto`, continuity of
   `‖T g‖² + Re⟨K_{δ,ε} g, g⟩ = -Re⟨-Λ g, g⟩` and lower semicontinuity of `E_s`.

### Recommendations

* Toolkit: `lintegral_min_mul_rpow_lt_top` (Fractional/Fourier/Kernel) is private; it would have
  given a direct weight-dropping proof through the translation energy. Not needed now.
* PB may use `exists_dissipation_schwartz` / `norm_sq_add_re_inner_gaussianBoundedPart` if a form
  version on the form domain is wanted.

## Lemma 4.1 repair (Bouchut Theorem 1.3), 2026-12-02

The premise `HasSpatialRegularity` of PB (item 3 above) is discharged and **deleted**. Lemma 4.1
(`isRelativelyCompact_gaussianPhaseBoundedPart`) and Prop 4.5 / Thm 4.2
(`spectrum_phaseSemigroup_generator_inter_subset`) keep their names and now assume only `HΛ`
(`DissipativeEstimate K χ ε s c₀`, `0 < c₀`) and the kernel hypotheses (H↓) with `γ + 2s > 0`
(weaker than AMSY's `γ > 0`). Statement log: `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/statements/PB.tsv`, kind
"Lemma 4.1 repair" (46 rows). `#print axioms` of both: `propext`, `Classical.choice`,
`Quot.sound`.

**Route (user-approved).** Bouchut's Theorem 1.3 (`m = 1`, `AveragingLemma/DerivativeSource`)
replaces Proposition 1.1. The paper's proof keeps its structure; only the use of the averaging
lemma changes, and instead of an `x`-Sobolev exponent the proof gets the uniform smallness of the
high Fourier modes, which is all the compactness argument needs.

1. **`H¹` upper bound of the form** (`FormUpperBound.lean`):
   `‖T ψ‖² = ¼ ∫ |Δψ|² dµ_B ≤ D_ρ (‖ψ‖² + ‖∇ψ‖²)` for `ψ ∈ C¹` vanishing outside the ball of
   radius `ρ` (`exists_complexDirichletForm_le_of_support`). Proof: forward symmetrization
   (`DMS/CutoffCommutator`), AMUXY Prop 2.1 (`D ≤ 2 |||·|||²`), AMUXY Lemma 2.6 for the
   Maxwellian-difference part, and for `∫ µ⋆ (g′ - g)²` Taylor's formula along the segment
   (`ofReal_sub_sq_le_lintegral_fderiv`) with He's change of variables
   (`lintegral_lintegral_mul_comp_lineMap_postVel_le`) and the angular moment (2.9). On forward
   collisions `|v - v⋆| ≤ √2 |z - v⋆|` for every segment point `z`, so the relative speed is
   `≤ √2 (ρ + 1) ⟨v⋆⟩` where `∇g(z) ≠ 0`; the moment `∫ µ⋆ ⟨v⋆⟩^{γ+2}` is finite. Prop 2.2
   (`exists_weakCollision_weighted_extension`) is **not** used: it needs forward support and
   `γ > 0`, and the `H¹` bound needs neither.
2. **Riesz representation in the dual of `H¹`** (`exists_eq_inner_add_sum_inner_lineDeriv`):
   Hahn–Banach on the graph `{(φ, ∇φ)} ⊂ L²^{1+d}` and Riesz there.
3. **The cut-off mode equation** (`exists_isStationaryDivSourceTransportMode_cutoffL2`): for
   `f ∈ D(Lₙ - K)`, `y = (Lₙ - K) f`, testing the weak identity of `Lₙ` with `χ_R ζ̄`
   (`χ_R = Landau.cutoff R`) gives that `χ_R f` solves
   `g₀ + ∑ⱼ ∂ⱼ gⱼ = 2πi (v·n) χ_R f` with `g₀ = -χ_R (y + K f) - u₀`, `gⱼ = uⱼ`, where
   `(u₀, uⱼ)` represents `ζ ↦ ⟪T f, T(χ_R ζ)⟫` (bounded in `H¹` by step 1), and
   `‖g₀‖² + ∑ⱼ ‖gⱼ‖² ≤ B_R (‖f‖² + ‖T f‖² + ‖y‖²)`, `B_R` uniform in `n` and `f`.
4. **Weights / tightness** (`SpatialRegularity.lean`). The form grows like `⟨v⟩^{γ+2s}`, so the
   representatives exist only after the cutoff. Per mode:
   `‖χ_R f‖² ≤ |n|^{-2s/(2+s)} · 9216 · C_R (‖f‖² + ‖y‖²)` (Thm 1.3 at `b = 1`; velocity
   regularity of `χ_R f` from `HΛ` on the form domain, `formCoercive_of_dissipative`, and the
   uniform cutoff stability `exists_cutoffL2_mem_domain`), and
   `‖(1 - χ_R) f‖² ≤ (R + 1)^{-(γ+2s)} C (‖f‖² + ‖y‖²)` (weighted spectral gap,
   `exists_lintegral_bracket_rpow_le`; `γ + 2s > 0`). Choosing `R` first and then the frequency
   threshold gives `exists_norm_sq_le_of_le_norm_waveVector`: for every `δ > 0` there is `N` with
   `‖f‖² ≤ δ (‖f‖² + ‖(Lₙ - K) f‖²)` on all modes `|n| ≥ N`. This replaces the diagonal argument:
   the two smallness statements are uniform in the sequence, so one `ε/2 + ε/2` choice suffices.
5. **Assembly** (`EssentialSpectrum.lean`): Parseval turns step 4 into
   `∑_{n ∉ F} ‖ĥ(n)‖² ≤ e` on graph-bounded sets (`exists_finset_tsum_indicator_le`,
   `tsum_indicator_le_of_forall_notMem`); the per-mode velocity compactness is unchanged.

**Heartbeats.** Both `set_option maxHeartbeats 1600000` are removed; no declaration in these files
raises `maxHeartbeats`. The cost came from destructuring lemma applications directly
(`obtain ⟨…⟩ := f args` on the phase-generator domains, and `obtain … : T := …` with a type
ascription) and from rewriting with the mode identities; the proofs now name results first
(`have h := f args; obtain ⟨…⟩ := h`), pass the implicit kernel data explicitly, and route
per-mode bounds through small generic lemmas. EssentialSpectrum elaborates in about 8 s.

**PA/PB duplicate.** `neg_re_inner_gaussianDissipativePart` was declared in PB's
`RelativeCompactness` and PA's `Dissipation` with the same statement. PB's copy (and its private
helper) is deleted; `RelativeCompactness` imports `Dissipation` (no cycle: PA's files do not
import PB's). A file importing both `…GaussianSpectrum.Dissipation` and
`…GaussianSpectrum.EssentialSpectrum` (whose closure contains every PA and PB file and the new
ones) compiles; no other shared names.

**Sizes** (no appendices; lines / non-blank): `FormUpperBound` 496 / 466, `SourceRepresentation`
491 / 440, `SpatialRegularity` 276 / 254 (new: 1,263 / 1,160); `EssentialSpectrum` 377 → 414
(344 → 380); `RelativeCompactness` 603 → 578.

**Remaining premises.** None beyond the paper's: `HΛ` (PA's interface corollary of Theorem 4.1,
now proved by PA as `exists_coercive_gaussianDissipativePart`) and (H↓). No paper error beyond
item 3 above was found; the gap is closed.

## Decision (2026-12-02): DMS is load-bearing for Thm 4.4 / Cor 4.2
Gap, null space and decay in the Gaussian space come from `Spectral/DMS/` (`exists_phaseSemigroup_decay`,
`exists_spectrum_phaseSemigroup_generator`); the final theorems are `Spectral/DMS/Enlargement.lean`
(`exists_spectrum_weightedGenerator_eq`, `exists_norm_weightedSemigroup_sub_weightedPhaseMacroProj_le`),
premises (D) = Thm 4.3 and (C) = closability. `Spectral/GaussianSpectrum/` is the faithful §4.1 formalization
(Thm 4.1; Props 4.3–4.5; Lemma 4.1 via Bouchut Thm 1.3; Thm 4.2 localization without the eigenpair claim),
kept but not used by the final theorems. The paper's own §4.1 does not yield decay: Gearhart–Prüss or an
essential-growth-bound argument would be needed.

## Thm 4.3 (S4b: Props 4.6–4.7, Thm 4.3, premise (D)), 2026-12-02

Folder `Spectral/WeightedDissipation/` (statement log `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/statements/S4B.tsv`, 108 rows).
All files build, no `sorry`, no `maxHeartbeats`, lines ≤ 100 characters; `#print axioms` of the
main theorems: `propext`, `Classical.choice`, `Quot.sound`.

| File | Lines (non-blank) | Content |
|---|---|---|
| `FormDomain` | 612 (569) | `m = µ⟨v⟩^{2k}/M`, `⟪i u, i g⟫ = M⟪u, m g⟫`, stability of `D(T)` under `m`, weak mode identity tested with `m f`, density, Parseval: **(D) from the Schwartz inequality** |
| `WeightDifference` | 304 (284) | (4.29), (4.28), one-sided weight expansion behind (4.33) |
| `CollisionIntegrals` | 169 (150) | zonal formula, singular and regular changes in the `t = cos θ` variable |
| `TailIdentities` | 362 (322) | `tailPairing`, `tailCoefficient`, pointwise inequality, the gain identity `2 M X` |
| `TailError` | 396 (369) | angular constants, pointwise `δ^γ` error bound, finiteness |
| `TailWeighted` | 1104 (1043) | integrability, square term (3.16), coefficient identity, **Prop 4.7** |
| `WeakFormBridge` | 218 (202) | symmetrization `∫ Δg Δ(µ^{1/2}W) = -4 ∫ (µ⋆f + µf⋆)(W′-W)`, `grazingPairing` |
| `Dissipativity` | 273 (253) | lower bound of the tail coefficient, **Thm 4.3 given Prop 4.6's conclusion** |
| **Total** | **3,438 (3,192)** | no appendices |

### Statements

* `exists_tailPairing_le` (**Prop 4.7**): `∃ c > 0, ∀ k ≥ 4, 0 < ν ≤ 1, ε ∈ (0, π]`,
  `tailCoefficient > 0 → ∃ δ₀ > 0, ∀ δ ∈ (0, δ₀], ∀ χ = 1 on [δ, δ⁻¹], ∀ real Schwartz h`:
  `tailPairing K χ ε k h ≤ -(c/2) tailCoefficient ∫ ⟨v⟩^{2k+γ} h²`. Hypotheses: tail bound,
  forward support, `Measurable K.kin`, `K.kin r = r^γ (r ≥ 0)`, `0 < γ ≤ 1`.
* `exists_tailCoefficient_ge`: for `k > 4 + (3+γ)/2` there are `ν ∈ (0,1]`, `T₀ > 0` with
  `tailCoefficient K ε k γ ν ≥ T₀` for `ε ≤ a/2` (lower bound `hlow`).
* `exists_weighted_dissipation_of_grazing` (**Thm 4.3**, Schwartz form, conditional on the
  conclusion of Prop 4.6 `hgraz : ∀ η > 0, ∃ ε₀ > 0, ∀ ε ∈ (0, ε₀], grazingPairing ≤ η ‖⟨v⟩^{k+γ/2}h‖²`):
  `∃ ε δ c₀ > 0, tailPairing K (windowCutoff δ) ε k h + grazingPairing K ε k h ≤ -c₀ ‖⟨v⟩^{k+γ/2}h‖²`.
* `re_inner_gaussianPhaseEmbedding_le_of_schwartz`: premise (D) of `DMS/Enlargement` for every
  `g ∈ D(l)` (weak mode realization) from the inequality on Schwartz functions of the form domain.
* `integral_linearizedDifference_mul_eq`: Dirichlet form = AMSY weak form (integrable kernels).

### Repairs and deviations

1. Prop 4.7: positivity of `1 - cos^{2k-3-γ} - 2(1+ν) sin^{k-(3+γ)/2}` needs `ν` small (paper: any
   `ν ≤ 1`); assumed as `0 < tailCoefficient`, discharged for a chosen `ν`.
2. (4.28): the proof gives `(1+ν)²`; proved with `ν/3`. The paper's first line reads `(1+ν)|u|^k`
   for `(1+ν)|v - v′|^k`.
3. (4.33): replaced by a one-sided first-order expansion; the error carries `δ^γ` and its constant
   may depend on `ε`, which suffices since `δ` is chosen last.
4. Thm 4.3 assumes `k > 9/2 + γ/2 + 2s` but uses Prop 4.7 (`k > 4 + (3+γ)/2`); both needed.
5. Normalization: `c/2` instead of `c/4` (the angular `L¹` norm differs by a factor `2`).

### Not done (open)

* **Prop 4.6** (grazing part). Plan: GrazingCommutator with `(µ, h, H)` (Young, `η = ¼`) and
  `exists_enorm_weight_commutator_energy_le` with `(h, µ, H)` (un-Younged; `E(|h|, ⟨·⟩^kµ)` by
  AppendixB `exists_collisionDifferenceEnergyWith_power_le` applied to `K` and monotonicity in the
  kernel); `2⟨Q(µ,H),H⟩ = cancellation - E(µ,H)` with an explicit cancellation-kernel bound
  `∝ ‖θ² b₂‖`; and `⟨Q_{b₂}(h, ⟨·⟩^k µ), H⟩` by the paper's Taylor expansion at `v′`: the first-order
  term vanishes after the regular change `v ↦ v′` at fixed `(v⋆, σ)` and the azimuthal symmetry
  `PDEResLib.integral_toSphere_smul_sub_inner_smul_eq_zero`; the remainder by Cauchy–Schwarz with
  the segment lemmas of `SegmentIntegralBounds`. Rate `ε^{1-s}` instead of the paper's `ε^{2-2s}`.
* The bridge for real Schwartz inputs: tail kernel (integrability through `integrable_*_of_kin_le`,
  `L²(µ_J) ⊂` via `µ_J ≤ µ_K` and Schwartz finite energy), grazing kernel (truncation limit with
  `tendsto_cutoff_pairing_schwartz`), complex → real split.
* `Spectral/SpectralGap.lean` (corollaries with (D) removed): depends on the two items above.
* The `H^s` gain of Thm 4.3 (needs Prop 4.6 with the Fourier term; dissipativity alone suffices
  for (D)).

Duplicates to clean up later: `mem_collisionDifferenceDomain_of_ne_top` and
`exists_mem_domain_of_complexDirichletForm_le` (FormDomain) generalize two private lemmas of
`DMS/CutoffStability`; PA's `measurable_angularTruncation_ang` duplicates the library's
`CollisionKernel.measurable_angularTruncation_ang`.
