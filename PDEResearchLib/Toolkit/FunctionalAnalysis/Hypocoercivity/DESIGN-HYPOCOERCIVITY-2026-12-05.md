# Abstract L² hypocoercivity (Dolbeault–Mouhot–Schmeiser) — design note (2026-12-05)

Status: **design, awaiting review; compared with [DMS09] (§6) and the published [DMS15] (§6b, §6c).** Nothing is built in this folder yet. Target: library grade
and Mathlib grade. Placement: `Toolkit/FunctionalAnalysis/Hypocoercivity/` (decision D1).

Sources:
* **[DMS09]** J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for kinetic equations with
  linear relaxation terms*, C. R. Math. Acad. Sci. Paris 347 (2009) 511–516, arXiv:0810.3493
  (`references/Boltzmann/DMS-Hypocoercivity.pdf`, the paper compared in §6).
* **[DMS15]** the same authors, *Hypocoercivity for linear kinetic equations conserving mass*,
  Trans. AMS 367 (2015) 3807–3828, `references/Boltzmann/DMS-Trans-AMS-2015.pdf` — **the
  primary source** (user decision 2026-12-05). Its §1.3 (pp. 3811–3813) is the abstract theory:
  (H1)–(H4), Lemma 1, Theorem 2; compared line by line in §6b. The arXiv preprint 1005.1495
  (2010, `DMS-2010.pdf`) differs in three places, listed in §6c.
* Existing code: `Papers/AMSY-Hk/Spectral/DMS/Hypocoercivity.lean` (442 lines; an abstract theorem
  generalizing DMS, see §2) and `FormCore.lean` (von Neumann / Kato V.3.24).

## 1. The method in one paragraph

For an evolution `∂ₜf + T f = L f` on a Hilbert space `H` with `T` skew (transport), `L`
self-adjoint and nonpositive (collision), and `P` the orthogonal projection onto the
macroscopic subspace `U = ker L`, the energy `½‖f‖²` only dissipates the microscopic part
`(1 − P) f`. DMS add a small multiple of a bounded *compensator*
`A = (1 + (TP)*(TP))⁻¹ (TP)*` and show that the modified entropy
`H(f) = ½‖f‖² + ε Re⟨A f, f⟩` is equivalent to `½‖f‖²` (factor `1 ± ε`) and satisfies
`d/dt H(f) ≤ −λ H(f)`, hence exponential decay. The method separates **microscopic coercivity**
(a property of `L`) from **macroscopic coercivity** (a spectral gap for the macroscopic dynamics,
"the diffusion limit"), and needs two **auxiliary bounds** that are the only application-specific
analytic input.

## 2. What exists (reuse; nothing is reproved)

| Need | Library |
|---|---|
| `C₀`-semigroups, generator, Lumer–Phillips | `Toolkit/FunctionalAnalysis/Semigroup/` |
| orthogonal projections, adjoints | Mathlib `Submodule.starProjection`, `ContinuousLinearMap.adjoint`, `LinearPMap.adjoint` |
| `D(T*T)` is a core for closed `T`; `1 + T*T` onto (von Neumann, Kato V.3.24) | `AMSY-Hk/Spectral/DMS/FormCore.lean` (paper folder; promote) |
| Lyapunov lemma: a quadratic functional decaying on the generator domain decays along the semigroup | `AMSY-Hk/.../Hypocoercivity.lean` `C0Semigroup.re_inner_apply_le_of_lyapunov` (promote) |
| abstract DMS **without** the parity condition, bounded data `B = (1−P)BP`, `N`, a Kawashima compensator `A = PAP` | `AMSY-Hk/.../Hypocoercivity.lean` `C0Semigroup.norm_apply_le_of_hypocoercive` (promote) |
| assembling mode semigroups on `L²(𝕋^d; H)` | `AMSY-Hk/.../GaussianDecay.lean` `phaseSemigroup` (promote, generic part only) |
| energy identities with bilinear terms for weak solutions | `Toolkit/PDE/WeakSolutions/` (`MemW.energy_sub_eq`) |

The AMSY theorem is already more general than [DMS09]/[DMS15] in one direction (no parity
condition; needed for Boltzmann, Landau, where `P T P` is the linear acoustic system) and less
general in another (bounded transport data; it is applied Fourier mode by Fourier mode, where
`(1 − P) T P` is bounded because `U` is finite-dimensional in velocity).

## 3. Statements (Lean)

Setting: `𝕜` with `[RCLike 𝕜]`, a Hilbert space `H` over `𝕜`, `U : Submodule 𝕜 H` with
`[U.HasOrthogonalProjection]`, `P := U.starProjection`.

### (A) The DMS compensator for an unbounded transport

`S := T ∘ P`, a closed densely defined operator (`T : H →ₗ.[𝕜] H` closed, `U ≤ T.domain`
not required: `D(S) = {f | P f ∈ D(T)}`).

```lean
/-- The DMS compensator `A = (1 + S* S)⁻¹ S*`, a bounded operator. -/
def dmsCompensator (S : H →ₗ.[𝕜] H) (hS : S.IsClosed) (hd : Dense (S.domain : Set H)) : H →L[𝕜] H
theorem norm_dmsCompensator_le : ‖dmsCompensator S hS hd‖ ≤ 1 / 2
theorem norm_comp_dmsCompensator_apply_le : ‖S (dmsCompensator S hS hd f)‖ ≤ ‖f‖  -- S A, in graph form
```

and, for `S = T P` with `T` skew and the parity condition `P T P = 0`:

```lean
theorem dmsCompensator_mem (f) : dmsCompensator … f ∈ U                     -- A = P A
theorem norm_dmsCompensator_apply_le :                                      -- [DMS15] Lemma 1
  ‖A f‖ ≤ 1 / 2 * ‖(1 - P) f‖
theorem norm_transport_dmsCompensator_apply_le :                            -- [DMS15] Lemma 1
  ‖T (A f)‖ ≤ ‖(1 - P) f‖
theorem two_norm_sq_dmsCompensator_add_le :                                 -- [DMS09] p. 6
  2 * ‖A f‖ ^ 2 + ‖T (A f)‖ ^ 2 ≤ ‖(1 - P) f‖ ^ 2
theorem re_inner_dmsCompensator_transport_ge (hmacro : ∀ u ∈ U, λM * ‖u‖^2 ≤ ‖T u‖^2) :
  λM / (1 + λM) * ‖P f‖ ^ 2 ≤ re ⟪A (T (P f)), f⟫                         -- [DMS15] §1.3
```

Both Lemma 1 bounds ([DMS15] needs only (H3) for them) come from `‖g‖² + ‖TPg‖² = ⟨(1−P)f, TPg⟩` (`g = Af`, using (H3)) with
`ab ≤ a²/4 + b²` ([DMS15]); the [DMS09] combined inequality uses `ab ≤ (a² + b²)/2` instead and
gives only `‖Af‖ ≤ ‖(1−P)f‖/√2`. The design states all three (the Lemma 1 constant ½ is the one
Theorem 2 uses).

### (B) The entropy-dissipation identity

For `f` in a core `C ⊆ D(L) ∩ D(T)` of the generator `G = L − T` (decision D5):

```lean
theorem dmsEntropy_dissipation_eq :
  −(re ⟪G f, f⟫ + ε re ⟪A (G f), f⟫ + ε re ⟪A f, G f⟫) =
    −re ⟪L f, f⟫ + ε re ⟪A T P f, f⟫ + ε re ⟪A T (1-P) f, f⟫ − ε re ⟪T A f, f⟫ − ε re ⟪A L f, f⟫
```

i.e. `d/dt H[f] = −D[f]` with [DMS15]'s `D[f]` (§1.3). [DMS09] writes the last term as
`+ε⟨Lf, (A + A*) f⟩`; the two agree because `⟨Lf, Af⟩ = ⟨f, LAf⟩ = 0` (`A = PA`, `LP = 0`, `L`
symmetric). Proved from skewness of `T`, symmetry of `L` and boundedness of `A`.

### (C) The abstract DMS theorem (linear, semigroup form)

Hypotheses (the [DMS15] abstract set, as reconstructed from [DMS09]; to be checked against
[DMS15] when available):

Hypotheses exactly as [DMS15] §1.3 (`L`, `T` closed; `L − T` generates a `C₀`-semigroup):

* (H1) microscopic coercivity: `L` symmetric, `−re ⟪L f, f⟫ ≥ λm ‖(1 − P) f‖²` on `D(L)`;
* (H2) macroscopic coercivity: `T` skew-symmetric, `‖T P f‖² ≥ λM ‖P f‖²` whenever `P f ∈ D(T)`;
* (H3) `P T P = 0`;
* (H4) `A T (1 − P)` and `A L` bounded, `‖A T (1 − P) f‖ + ‖A L f‖ ≤ CM ‖(1 − P) f‖`.

```lean
theorem C0Semigroup.norm_apply_le_of_dms (S : C0Semigroup 𝕜 H) (hG : S.generator = L - T) …
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hκ₁ : ε * (1 + CM) * (1 + 1 / (2 * δ)) < λm) (hκ₂ : (1 + CM) * δ / 2 < λM / (1 + λM)) :
    ‖S t f‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) * Real.exp (-(κ / (1 + ε)) * t) * ‖f‖
```

with `κ = min (λm − ε(1+CM)(1+1/(2δ))) (ε (λM/(1+λM) − (1+CM)δ/2))`: [DMS15] Theorem 2 with its
proof's constants (the coefficient `1 + 1/(2δ)` is the correct one; the published proof prints
`1/(2δ)`, see §6c) (`C = √((1+ε)/(1−ε))`, `λ = κ/(1+ε)`, via `½(1−ε)‖f‖² ≤ H ≤ ½(1+ε)‖f‖²`).
Squared, the prefactor `(1+ε)/(1−ε) = 1 + η`, `η = 2ε/(1−ε)`, is [DMS09] Theorem 2.1.

### (D) The parity-free version (promotion of AMSY)

`C0Semigroup.norm_apply_le_of_hypocoercive` with its data `B = (1 − P) B P`, `N = P G`, a
Kawashima compensator `A = P A P`, moved to this folder unchanged in statement, generalized from
`ℂ` to `RCLike 𝕜` if the proof allows. A bridge lemma shows that (C) with bounded `T P` is the
case `A = 0`, `B = (1 − P) T P` of (D).

### (E) The energy-method version for weak solutions (nonlinear use)

For a weak solution of `∂ₜf + T f = L f + S` in a Gelfand triple (`GelfandTriple.MemW`, source
`S ∈ L²(V′)`), using `Toolkit/PDE/WeakSolutions` (`MemW.energy_sub_eq` with the bilinear term
`re ⟪A f, f⟫`):

```lean
theorem MemW.dmsEntropy_sub_le … :
  H(f(t)) − H(f(s)) + λ ∫ₛᵗ (‖(1-P) f‖_D² + ‖P f‖²) ≤ ∫ₛᵗ (re ⟪S, f⟫ + ε re ⟪S, (A + A*) f⟫)
```

This is the form that global existence for nonlinear problems consumes (with the continuation
theorem, item 2 of the plan).

### (F) No spectral gap: macroscopic coercivity relative to `Λ`

Whole-space problems have no macroscopic spectral gap. Replace (H2) by
`‖T u‖² ≥ ‖Λ u‖²` for a positive self-adjoint `Λ` commuting with `P` (in kinetic applications
`Λ = |∇ₓ|`), and conclude the dissipation of `‖Λ (1 + Λ²)^{-1/2} P f‖²`. Two routes:
(F1) mode by mode (a family of problems indexed by the Fourier variable `ξ`, constants uniform
after scaling by `|ξ|² / (1 + |ξ|²)`, assembled by Plancherel; AMSY's `phaseSemigroup` does the
torus case); (F2) directly with functional calculus of `Λ`. Recommendation: (F1), it reuses the
bounded theory of (A)–(D) on each mode. This is the abstract content of Guo-type interaction
functionals such as JFA (6.8); checking that JFA's functional is an instance is part of the
validation (§5).

## 4. Decisions

* **D1. Placement (decided by the user 2026-12-05).** The operator-level core stays in
  `Toolkit/FunctionalAnalysis/Hypocoercivity/`: (A) compensator, (B) dissipation, (C) semigroup
  decay, (D) the parity-free version, (F) the mode-by-mode whole-space version. Everything that
  needs PDE machinery goes in `Toolkit/PDE/`: (E) the energy inequality for weak solutions (it
  imports `Toolkit/PDE/WeakSolutions/`), and the programme layers F1 (continuation) and F3
  (nonlinear enlargement). Reason: the import direction is FunctionalAnalysis → PDE, never back;
  three of the four pilot files do not involve semigroups, so a separate folder is preferred over
  `Semigroup/Stability/`.
* **D2. Promotion of the AMSY files.** The Toolkit gets the general versions now; AMSY's copies
  (`Hypocoercivity.lean`, the generic parts of `FormCore.lean` and `GaussianDecay.lean`) are
  repointed and deleted only after the AMSY run ends (it imports them). Until then the two
  versions coexist, recorded as a planned deduplication.
* **D3. Scalars.** `RCLike 𝕜` (kinetic Fourier modes are complex, energy methods are real).
* **D5. Domains.** [DMS15] computes `d/dt H` "for a solution of (1.1), now considered as an
  abstract ODE", splitting `⟨(L − T) f, f⟩` into `⟨Lf, f⟩ − ⟨Tf, f⟩`; this needs
  `f ∈ D(L) ∩ D(T)`, which the generator domain need not be. The design assumes a core
  `C ⊆ D(L) ∩ D(T)` of `G` (in kinetic applications, smooth compactly supported functions),
  proves `D[f] ≥ κ‖f‖²` on `C`, extends it to `D(G)` by graph-norm continuity (all terms are
  continuous in the graph norm of `G` because `A`, `AT(1−P)`, `AL` are bounded), and concludes
  with AMSY's Lyapunov lemma. This makes the paper's formal step rigorous at no extra hypothesis
  beyond the core.
* **D4. Hypothesis form.** Statements take the operator identities (`P T P = 0`, skewness,
  self-adjointness) as hypotheses on `LinearPMap`s, no new structures; a bundled `DMSData`
  structure only if the hypothesis lists become unwieldy.

## 5. Pilot

1. (A): the compensator for closed densely defined `S`, its norm bounds, `A = P A`, the
   inequality `2‖Af‖² + ‖TAf‖² ≤ ‖(1−P)f‖²`, and the macroscopic lower bound with `λM/(1+λM)`.
2. (B): the entropy-dissipation identity on the generator domain.
3. (C): the DMS theorem with the explicit constants of [DMS09] Proposition 3.
4. Validation:
   * [DMS09] Theorem 2.1 structure: the linear relaxation `L = P − 1` (so (H1) with `λm = 1` and
     the `A L` part of (H4) with constant ½ hold abstractly), with (H2) and the `A T (1 − P)`
     bound as the only analytic inputs; reproduce the paper's final constants `λ1, λ2`;
   * consistency with AMSY: (C) with bounded `T P` reduces to (D) with `A = 0`;
   * [DMS15] §1.4 toy model (two-velocity Cattaneo model on the torus): on each Fourier mode `k`
     a 2×2 system with `T_k = (0, −k; k, 0)`, `L = diag(0, −1)`, `Π = diag(1, 0)`; check in Lean
     that (H1)–(H4) hold with `λm = λM = 1` and that the abstract `A` gives the paper's entropy
     `H_k = ½|U_k|² + ε k/(1+k²) u_k v_k` (a finite-dimensional sanity test of (A)–(C));
   * JFA (6.8): identify the Guo interaction functional as an instance of (D)/(F) on one Fourier
     mode (paper-and-pencil check written into the note; Lean only if cheap).

Gates: standard axioms; no heartbeat raises; lines ≤ 100; Mathlib linters and Batteries `#lint`
clean; docstrings; references [DMS09], [DMS15], Kato V.3.24, Villani (Mem. AMS 2009).

## 6. Comparison with [DMS09]

[DMS09] is a short note with **concrete** operators: `T = v·∇ₓ − ∇ₓV·∇ᵥ`, the linear relaxation
`L f = Π f − f` with `Π f = (ρ(f)/ρ_F) F`, on `L²(F⁻¹ dx dv)`, and hypotheses (H1)–(H6) on the
potential `V`. It announces the abstract theory for [DMS15]. The table maps each step of the
note to the design.

| [DMS09] | Content | Design |
|---|---|---|
| §2.3, operators `b f = Π(v f)`, `a f = b(T f)`, `â f = −Π(∇ₓ f)`, `A = (1 + â·aΠ)⁻¹ â·b` | the compensator, written through moments | (A) `A = (1 + (TP)*(TP))⁻¹ (TP)*`: the moment operators are the concrete form of `(TP)*` and `(TP)*(TP)` (since `T*` = `−T`, `(TΠ)* = −Π T`, which is `â·b` up to the factor `F/ρ_F`); the abstract form needs no moments |
| §2.3, `H(f) = ½‖f‖² + ε⟨Af, f⟩`, the formula for `d/dt H` | Lyapunov functional and its derivative | (B) verbatim, with `Re` for complex scalars; the note assumes a global solution exists ("We shall assume that a unique solution globally exists"); the design proves the identity on the generator domain and transfers it to all trajectories by AMSY's Lyapunov lemma, so no smoothness assumption on the solution |
| §3, `⟨Lf, f⟩ ≤ −‖(1−Π)f‖²` | microscopic coercivity, `λm = 1` for the relaxation operator | (H1) with general `λm` |
| §3, range `A ⊆ ΠL²`, `T A = (1−Π) T A` | structural identities | (A) `dmsCompensator_mem`; `TA = (1−P)TA` follows from parity (H3), which the note uses implicitly (odd velocity moments of `F` vanish) |
| §3, `2‖Af‖² + ‖TAf‖² ≤ ‖(1−Π)f‖²` | obtained by "a few steps that we shall omit" through the elliptic equation for `u = ρ(Af)/ρ_F` | (A) `two_norm_sq_dmsCompensator_add_le`, proved **abstractly** from the definition of `A` and (H3); the note's elliptic computation is not needed |
| §3, `⟨ATΠf, f⟩ ≥ Λ/(1+Λ) ‖Πf‖²` from the Poincaré inequality (H3) of the note | macroscopic coercivity | (H2) with `λM = Λ`, and (A) `re_inner_dmsCompensator_transport_ge` gives exactly `λM/(1+λM)`. The note's (H3) (Poincaré for `e^{−V}`) is the concrete proof of (H2) |
| §3, `‖AT(1−Π)f‖² ≤ c₄‖(1−Π)f‖²` via (2)–(6): elliptic regularity of `u`, the improved Poincaré inequality, (H4)–(H6) on `V` | the analytic heart of the note | hypothesis (H4) of (C): application-specific, not part of the abstract layer. The note's (H4)–(H6) on `V` are the concrete sufficient conditions. The `AL` part of (H4) is automatic for `L = Π − 1` (`AL = −A(1−Π)`, norm ≤ ½) |
| §3, choice `c₂ = aε`, `λ = min(λ1, λ2)`, `λ1 = 1 − ½c₂c₄ − 5ε/2`, `λ2 = Λε/(1+Λ) − ε²/(2c₂)` | final algebra | (C) carries the same bookkeeping with general `λm`, `λM`, `CM`; the pilot reproduces the note's `λ1`, `λ2` for `λm = 1`, `λM = Λ`, `CM = √c₄ + ½` |
| Theorem 2.1, `‖f(t) − F‖² ≤ (1 + η)‖f₀ − F‖² e^{−λt}`, `η = 2ε/(1−ε)` | conclusion | (C) with the same prefactor `(1+ε)/(1−ε)`; the shift by `F` (the equilibrium) is the restriction to `F^⊥`, an invariant subspace, done at the application level |
| Theorem 2.2 (fast diffusion) | weighted Hardy–Poincaré instead of Poincaré | the same abstract theorem with a different proof of (H2) and (H4) |
| not in the note | several conservation laws (Boltzmann, Landau), where `ΠTΠ ≠ 0` | (D), AMSY's parity-free theorem with a Kawashima compensator; this goes **beyond** DMS (both [DMS09] and [DMS15] conserve mass only) |
| not in the note | no spectral gap (whole space) | (F); in the literature: Bouin, Dolbeault, Mischler, Mouhot, Schmeiser, *Hypocoercivity without confinement*, Pure Appl. Anal. 2 (2020) — to be added to `references/` |
| not in the note | nonlinear problems, weak solutions | (E), through `Toolkit/PDE/WeakSolutions` |

**Summary of the comparison.** The design contains the note's method exactly: the same
compensator, entropy, dissipation identity, the two abstract inequalities and the same final
algebra and constants. It differs in four ways: (i) it states the method abstractly, so the
concrete moment formulas and the elliptic computation behind `2‖Af‖² + ‖TAf‖² ≤ ‖(1−Π)f‖²` are
replaced by short abstract proofs; (ii) the hard analytic estimate of the note (`‖AT(1−Π)f‖`)
becomes the hypothesis (H4), which each application proves; (iii) it does not assume a smooth
global solution: the entropy identity is justified on the generator domain (semigroups) or by the
weak-solutions framework (weak solutions); (iv) it adds what kinetic applications in this library
need beyond the note: several conservation laws (D), no spectral gap (F), and nonlinear energy
estimates (E).

## 6b. Comparison with [DMS15] (Trans. AMS 2015, §1.3, pp. 3811–3813, the abstract theory)

| [DMS15] §1.3 | Design | Agreement |
|---|---|---|
| `L`, `T` closed on `H`, `L − T` generates a `C₀`-semigroup; `Π` the orthogonal projection on `N(L)` | setting of (C): `S.generator = L − T`, `P = U.starProjection` with `U = N(L)` | same; generation is a hypothesis in both (Lumer–Phillips in the library can supply it) |
| (H1) `L` symmetric, `−⟨Lf, f⟩ ≥ λm‖(1−Π)f‖²` on `D(L)` | (H1) | same (the first draft said "self-adjoint"; symmetric suffices and is used) |
| (H2) `T` skew-symmetric, `‖TΠf‖² ≥ λM‖Πf‖²` when `Πf ∈ D(T)` | (H2) | same |
| `H[f] = ½‖f‖² + ε⟨Af, f⟩`, `A = (1 + (TΠ)*(TΠ))⁻¹(TΠ)*` | (A), (B) | same |
| `d/dt H = −D[f]`, `D = −⟨Lf,f⟩ + ε⟨ATΠf,f⟩ + ε⟨AT(1−Π)f,f⟩ − ε⟨TAf,f⟩ − ε⟨ALf,f⟩`, "using `LA = 0`, which follows from `A = ΠA`" | (B) `dmsEntropy_dissipation_eq` | same, including the `LA = 0` justification (which also explains the [DMS09] form); the "abstract ODE" step is made rigorous through a core (D5) |
| `−⟨Lf,f⟩ + ε⟨ATΠf,f⟩ ≥ min{λm, ελM/(1+λM)}‖f‖²` | (A) `re_inner_dmsCompensator_transport_ge` + (H1) | same constant `λM/(1+λM)` |
| (H3) `ΠTΠ = 0` | (H3) | same |
| Lemma 1 (under (H3) alone): `‖Af‖ ≤ ½‖(1−Π)f‖`, `‖TAf‖ ≤ ‖(1−Π)f‖` (proof: `‖g‖² + ‖TΠg‖² = ⟨(1−Π)f, TΠg⟩`) | (A) `norm_dmsCompensator_apply_le`, `norm_transport_dmsCompensator_apply_le` | same statements and proof; the first draft had only the weaker [DMS09] combined inequality (corrected) |
| (H4) `AT(1−Π)`, `AL` bounded, `‖AT(1−Π)f‖ + ‖ALf‖ ≤ CM‖(1−Π)f‖` | (H4) | same |
| Theorem 2: `‖e^{t(L−T)} f_I‖ ≤ C e^{−λt}‖f_I‖`, proof constants `C = √((1+ε)/(1−ε))`, `λ = κ/(1+ε)`, `κ` from the δ-split | (C) `norm_apply_le_of_dms` | same constants, stated with the two smallness conditions on `ε`, `δ` as explicit hypotheses; the δ-split uses the corrected coefficient (§6c) |
| §1.3 remark: "we only deal with models with 1-dimensional space of collision invariants … [26] allows any finite dimension … extension is the purpose of [12]" | (D) AMSY's parity-free theorem with a Kawashima compensator | the design goes beyond [DMS15] here, as kinetic models with momentum and energy conservation (Boltzmann, Landau) require |
| §1.3 remark: set on a torus as in [26] "without any difficulty" | (F1) mode-by-mode assembly | consistent; the torus is AMSY's case |
| §1.4 toy Cattaneo model, modes `k`, `H_k = ½|U_k|² + ε k/(1+k²) u_k v_k` | validation item in §5 | to be reproduced as a finite-dimensional test |
| Lemma 3 (H2 ⇔ weighted Poincaré), Lemma 4 (AT(1−Π) bounded ⇐ elliptic regularity (1.10)) | application layer (kinetic instance) | not in the abstract layer, by design; they belong to the kinetic instantiation |

**Differences that remain, all deliberate.** (i) The formal "abstract ODE" computation is made
rigorous through a core (D5). (ii) Lemma 1 and the [DMS09] inequality are both provided. (iii)
(D), (E) and (F) extend [DMS15] in the directions the paper itself names as open or easy (several
conservation laws, nonlinear use, torus/whole space). Nothing in [DMS15]'s abstract statements is
weakened or changed.

## 6c. The published paper versus the 2010 preprint

1. **Lemma 1 hypotheses.** Preprint: "Let Assumptions (H1)–(H3) hold"; published: "Let
   assumption (H3) hold". The proof uses only (H3) and the definition of `A`; the design follows
   the published version.
2. **`LA = 0`.** The published version adds the sentence "We have used here that `LA = 0` which
   follows from `A = ΠA`" to the derivation of `D[f]`; the design proves exactly this.
3. **A misprint in the published proof of Theorem 2.** From
   `ε(1+CM)‖(1−Π)f‖‖f‖ ≤ ε(1+CM)(‖(1−Π)f‖² + ‖(1−Π)f‖‖Πf‖)` and
   `ab ≤ a²/(2δ) + δb²/2`, the coefficient of `‖(1−Π)f‖²` is `ε(1+CM)(1 + 1/(2δ))`, as in the
   preprint. The published display has `ε(1+CM)·1/(2δ)` (the `1 +` is missing). It does not
   affect Theorem 2 (only the explicit `κ`), but the design uses the correct coefficient; to be
   recorded as a paper misprint when the theorem is formalized.

## 7. Size

Pilot (A)–(C) with validation: ≈ 0.8–1.2k bottom-up; abstract operator theory on existing
machinery has run at 0.4–0.9× here, so ≈ 0.5–1k. Full layer with (D) promotion, (E) and (F1):
≈ 2.5–4k bottom-up.

## 8. Pilot results (2026-12-05)

**Built** (all modules compile with `lake build`; Mathlib standard linter set and Batteries
`#lint only docBlame simpNF unusedArguments` clean; standard axioms only; no `sorry`, no heartbeat
options; lines ≤ 100; `#min_imports` applied):

| File | Lines (total) | Lines (code, no comments/blank) | Content |
|---|---|---|---|
| `Compensator.lean` | 199 | 110 | (A) the compensator of a closed operator |
| `MacroscopicTransport.lean` | 298 | 210 | (A) `T P`, Lemma 1, [DMS09] inequality, macroscopic bound |
| `Dissipation.lean` | 218 | 129 | (B) modified entropy, dissipation identity, lower bound |
| `Semigroup.lean` | 240 | 173 | (C) Lyapunov lemma on a core, [DMS15] Theorem 2 |
| library subtotal | 955 | 622 | |
| `CattaneoExample.lean` | 206 | 127 | validation (i) |
| `All.lean` | 5 | 5 | imports |
| **total** | **1,166** | **754** | |

Budget was ≈ 1k library lines; the estimate of §7 (0.5–1k after calibration) held.

**Public declarations.**

* `LinearPMap.graphL2`, `LinearPMap.compensator S` (`A = (1 + S*S)⁻¹ S*`),
  `LinearPMap.compCompensator S` (`S A`), both bounded operators defined for every `S`;
  `inner_compensator_add_inner_eq` (weak equation `⟪Af, φ⟫ + ⟪SAf, Sφ⟫ = ⟪f, Sφ⟫`),
  `compensator_mem_domain`, `apply_compensator_eq_compCompensator`, `eq_compensator_apply`
  (uniqueness), `norm_sq_compensator_add_norm_sq_eq`, `norm_compensator_le` (`‖A‖ ≤ ½`),
  `norm_compCompensator_le` (`‖SA‖ ≤ 1`).
* `LinearPMap.compStarProjection T U` (`T P`, domain `{f | Pf ∈ D(T)}`),
  `isClosed_compStarProjection`, `compensator_compStarProjection_mem` (`A = PA`, no (H3)),
  `compensator_compStarProjection_starProjection` (`AP = 0` under (H3)),
  `norm_compensator_compStarProjection_le` and `norm_compCompensator_compStarProjection_le`
  ([DMS15] Lemma 1), `two_mul_norm_sq_compensator_add_le` ([DMS09]),
  `mul_norm_sq_le_re_inner_compensator` (`λM/(1+λM) ‖Pf‖² ≤ re ⟪A T P f, f⟫` under (H2)),
  `compensator_compStarProjection_mem_domain`, `apply_compensator_compStarProjection` (`T A = (TP)A`).
* `LinearPMap.modifiedEntropyOperator T U ε` (`Q = ½ + εA`), `re_inner_modifiedEntropyOperator`,
  `re_inner_modifiedEntropyOperator_le`, `le_re_inner_modifiedEntropyOperator`
  (`(1∓ε)/2 ‖f‖²` bounds), `re_inner_modifiedEntropyOperator_add_eq` (the identity (B), including
  `⟪Af, Lf⟫ = 0`), `re_inner_modifiedEntropyOperator_add_le` (`D[f] ≥ c₁‖(1−P)f‖² + c₂‖Pf‖²`
  with the corrected `c₁ = λm − ε(1+CM)(1+1/(2δ))`, `c₂ = ε(λM/(1+λM) − (1+CM)δ/2)`).
* `C0Semigroup.re_inner_apply_le_of_lyapunov_of_hasCore`,
  `C0Semigroup.norm_apply_le_of_hypocoercive_compensator`
  (`‖S t f‖ ≤ √((1+ε)/(1−ε)) e^{−κt/(1+ε)} ‖f‖` for `0 ≤ κ ≤ min c₁ c₂`).
* `Cattaneo.*` (validation, below).

**Deviations from §3–§5.**

1. *Construction of `A`.* No adjoints and no von Neumann theorem: `(Af, SAf)` is the orthogonal
   projection of `(0, f)` onto the closure of the graph of `S` in `WithLp 2 (H × H)`. The
   definitions need neither closedness nor density (`hS`, `hd` arguments of `dmsCompensator`
   dropped; density is never used), and `S A` is a bounded operator in its own right, so no
   statement carries a domain proof for `T A f`.
2. *Lemma 1* is proved from `A P = 0` (under (H3)) and the general bounds `‖A‖ ≤ ½`, `‖SA‖ ≤ 1`,
   not from `‖g‖² + ‖TPg‖² = ⟨(1−P)f, TPg⟫`; the macroscopic bound is proved without functional
   calculus (`w = Pf − ATPf` solves `(1 + S*S) w = Pf` weakly; (H2) applied to `w`).
3. *Hypotheses of (B), (C).* The collision operator enters only through `P L = 0` (range of `L`
   orthogonal to `U`), (H1) on `D(L)` and (H4) at the vectors used; **symmetry of `L` is not
   needed** (it is used in [DMS15] only to get `⟨Af, Lf⟫ = 0`, which follows from `A = PA` and
   `PL = 0`). Skewness of `T` is `⟪Tu, v⟫ = −⟪u, Tv⟫` on `D(T)`. (H4) is required only on
   `D(L) ∩ D(T) ∩ P⁻¹D(T)`, not as boundedness of `AT(1−P)`, `AL`.
4. *Generator.* `S.generator = L − T` is replaced by agreement on a core `C` with
   `C ≤ D(L)`, `C ≤ D(T)`, `P C ⊆ D(T)` (decision D5); the Lyapunov lemma extends the
   dissipation inequality from the core by closedness of the graph
   (`mem_closure_graph_domRestrict_of_hasCore`, Trotter–Kato file).
5. *Constants.* `κ` is a parameter with `0 ≤ κ ≤ c₁`, `κ ≤ c₂` (non-strict) instead of
   `κ = min c₁ c₂` with strict hypotheses; `ε ≥ 0` instead of `ε > 0`. `κ = min c₁ c₂` recovers
   [DMS15] Theorem 2 exactly. The misprint of §6c is recorded in the docstrings of
   `Dissipation.lean`, `re_inner_modifiedEntropyOperator_add_le` and `Semigroup.lean`.
6. *Names.* `dms…` names replaced by descriptive ones (`compensator`, `compCompensator`,
   `compStarProjection`, `modifiedEntropyOperator`); the theorem is
   `norm_apply_le_of_hypocoercive_compensator`, avoiding a clash with AMSY's
   `C0Semigroup.norm_apply_le_of_hypocoercive` when (D) is promoted.
7. *Scalars.* `RCLike 𝕜` throughout (`[NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]` for the
   semigroup); the validation runs over `ℝ`.

**Validation (i): Cattaneo, [DMS15] §1.4.** In the real variables `(u, w) = (u_k, −i v_k)` the
`k`-th mode is `f' = (L − T) f` on `ℝ²` with `T(u, w) = (−kw, ku)`, `L(u, w) = (0, −w)`,
`P(u, w) = (u, 0)` (the matrices of §5). Proved in Lean: `T` closed and skew, `PL = 0`,
(H1) with `λm = 1` (equality), (H2) with `λM = 1` for `|k| ≥ 1`, (H3), (H4) with `CM = ½`
(`AT(1−P) = 0`, `‖AL f‖ = |k||w|/(1+k²) ≤ ½|w|`), the abstract compensator
`A(u, w) = (kw/(1+k²), 0)` (`Cattaneo.compensator_apply`, via uniqueness of the weak equation)
and the entropy `H_k = ½(u² + w²) + ε k/(1+k²) uw` (`Cattaneo.re_inner_modifiedEntropyOperator`),
the paper's formula. With these constants Theorem 2 gives
`c₁ = 1 − (3/2)ε(1 + 1/(2δ))`, `c₂ = ε(½ − (3/4)δ)`. The semigroup of the 2×2 system is not
constructed (not needed for the check).

**Validation (ii): comparison with AMSY's `norm_apply_le_of_hypocoercive`** (`AMSY-Hk/Spectral/
DMS/Hypocoercivity.lean`, read only, not imported).

| | F2 pilot (C) | AMSY |
|---|---|---|
| scalars | `RCLike 𝕜` | `ℂ` |
| transport | closed unbounded `T`, `S = TP` | bounded `B = (1−P)BP` (`(1−P)TP`) |
| auxiliary operator | `A = (1+S*S)⁻¹S*` | `B*` (adjoint) `+` Kawashima `A = PAP` |
| parity | (H3) `PTP = 0` required | parity-free (`N = PG`, `A` compensates `PTP`) |
| generator | `= L − T` on a core | `= G` on the full domain |
| microscopic | (H1) for `L`, `PL = 0` | abstract dissipation `D`, `re⟪Gf,f⟫ ≤ −D f` |
| (H4) | `‖AT(1−P)f‖ + ‖ALf‖ ≤ CM‖(1−P)f‖` | `‖B*(Gf) + B*Bf‖ ≤ K₁√D + K₂‖(1−P)f‖` |
| constants | `√((1+ε)/(1−ε))`, `κ/(1+ε)` (DMS) | `2`, `min(λm, ελM)/3` |
| core / Lyapunov | `re_inner_apply_le_of_lyapunov_of_hasCore` | `re_inner_apply_le_of_lyapunov` (full domain) |

Neither theorem contains the other: AMSY needs a bounded macroscopic transport but no parity,
the pilot allows an unbounded transport but needs (H3). Even with bounded `TP` and `PTP = 0`
the AMSY entropy uses `B*` instead of `(1 + B*B)⁻¹B*`, so the §3 (D) "bridge lemma" is a
statement about hypotheses, not about the entropies. The pilot's Lyapunov lemma strictly
generalizes AMSY's (core instead of full domain, `RCLike` instead of `ℂ`).

**Open items for Batch 2.**

* **(D) promotion of AMSY**: generalize to `RCLike 𝕜` and to a closed unbounded transport by
  using `compensator` (`(1+S*S)⁻¹S*` in place of `B*`, which removes the boundedness of `B`) plus
  the Kawashima part; then (C) is the case `A_K = 0`, and AMSY's file is repointed after its run
  (D2). Re-use `re_inner_apply_le_of_lyapunov_of_hasCore` for AMSY's Lyapunov lemma.
* **(E)** the entropy inequality with a source term for weak solutions in a Gelfand triple, on
  top of `Toolkit/PDE/WeakSolutions` (needs `re⟪Af, f⟫` as a bounded bilinear term in
  `MemW.energy_sub_eq`).
* **(F1)** the whole-space version mode by mode with explicit `ξ`-dependence (Cattaneo is the
  first instance: `λM = k²`, so the constants scale with `k²/(1+k²)`).
* Remaining validations of §5: [DMS09] linear relaxation constants (`L = P − 1`), JFA (6.8) as
  an instance of (D)/(F), and an end-to-end instance of the semigroup theorem (e.g. the
  Cattaneo mode via the matrix exponential).

## 9. Batch 2 results (2026-12-05)

Built: (D) the parity-free theorem with unbounded transport, (F) the mode-by-mode version with
the torus and whole-space assembly, (E) the entropy inequality for weak solutions, and the
validations (a)–(c). Decision D1 (placement) is recorded in §4 and in the programme file. All
declarations use the standard axioms only; no heartbeat options; Mathlib standard linters clean;
Batteries `#lint only docBlame simpNF unusedArguments in PDEResLib` reports nothing in these
files; `lake build` of `Hypocoercivity.All` and `PDE.Hypocoercivity.EntropyInequality` succeeds.

Size: Batch 2 adds 1,132 lines (754 without comments and blank lines) to the pilot's 1,166;
totals 2,298 (1,508): library 1,994 (1,333) — `Hypocoercivity/` 1,877 (1,270) and
`PDE/Hypocoercivity/` 117 (63) — and validation 304 (175).

### 9.1 Design of (D)

* **The off-diagonal transport.** Write `T' = P_{U^⊥} T` (`LinearPMap.starProjectionComp T Uᗮ`)
  and `B = T' P = (1 − P) T P`. `T'` satisfies the parity condition `P T' P = 0` identically, so
  every estimate of `MacroscopicTransport.lean` applies to the compensator
  `A = (1 + B*B)⁻¹B*` (`LinearPMap.macroscopicCompensator T U`) **without** assuming parity:
  `A = P A (1 − P)`, `‖Af‖ ≤ ½‖(1−P)f‖`, `‖(1−P) T A f‖ ≤ ‖(1−P)f‖`. To make this reuse possible
  the pilot lemmas now take the closedness of `T P` (not of `T`) as hypothesis. `B` is closed when
  `T` is closed and `P T P` is the restriction of a bounded operator (`isClosed_offDiagonal`;
  always the case mode by mode, `U` finite-dimensional), or under parity
  (`isClosed_offDiagonal_of_parity`, where `B = T P`).
* **The Kawashima part.** The diagonal part `P T P` (the acoustic system) is compensated by a
  bounded `K = P K P`; the entropy is `½‖f‖² + ε re⟪(A + K)f, f⟫`.
* **Hypotheses** (`norm_apply_le_of_hypocoercive_compensator`,
  [Semigroup.lean:225](Semigroup.lean#L225)):
  (H1) a dissipation functional `λm‖(1−P)f‖² ≤ D(f) ≤ −re⟪Lf, f⟫`;
  (H2) `λM‖u‖² ≤ re⟪ATu, u⟫ + re⟪KTu, u⟫ + re⟪Ku, Tu⟫` on `U ∩ D(T)`;
  `‖PTu‖ ≤ ν‖u‖` on `U ∩ D(T)`;
  (H4) `‖A(Lf − T(1−P)f)‖ + ‖(K + K*)T(1−P)f‖ ≤ C₁√D(f) + C_M‖(1−P)f‖`.
  (H2) is verified in the two standard situations by
  `mul_norm_sq_le_re_inner_macroscopicCompensator` (`‖(1−P)Tu‖² ≥ λ‖u‖²` gives `λ/(1+λ)`, `K = 0`)
  and `norm_sq_le_mul_re_inner_macroscopicCompensator` (`‖(1−P)Tu‖ ≤ β‖u‖` gives
  `re⟪ATu, u⟫ ≥ ‖(1−P)Tu‖²/(1+β²)`, to be combined with `K`). The `C₁√D` term is AMSY's form of
  (H4): it admits collision operators bounded only relative to their Dirichlet form
  (non-cutoff Boltzmann).
* **Constants.** With `C = C_M + ν/2` and free `δ, δ₁ > 0`, `εC₁ ≤ 2δ₁`:
  `D[f] ≥ (λm(1 − εC₁/(2δ₁)) − ε(1 + C/(2δ)))‖(1−P)f‖² + ε(λM − Cδ/2 − C₁δ₁/2)‖Pf‖²`
  ([Dissipation.lean:246](Dissipation.lean#L246)), and
  `‖S t f‖ ≤ √((1+2εk)/(1−2εk)) e^{−κt/(1+2εk)}‖f‖` for `k ≥ ¼ + ‖K‖`, `2εk < 1`. Because
  `A = PA(1−P)` and `K = PKP`, all cross terms are bounded by `‖(1−P)f‖‖Pf‖`, not
  `‖(1−P)f‖‖f‖`; hence `|re⟪Af, f⟫| ≤ ¼‖f‖²` (not ½) and, under parity, the coefficient
  `λm − ε(1 + C_M/(2δ))` instead of the corrected [DMS15] `λm − ε(1+C_M)(1+1/(2δ))`.

### 9.2 The pilot theorem is the case `K = 0`

`norm_apply_le_of_hypocoercive_compensator_of_parity` ([Semigroup.lean:300](Semigroup.lean#L300))
keeps the pilot statement ([DMS15] Theorem 2 with the corrected constants) and is now proved from
the parity-free theorem with `K = 0`, `ν = 0`, `C₁ = 0`, `δ₁ = 1`, `D(f) = λm‖(1−P)f‖²`,
`k = ½`: under parity `(1−P)TP = TP` (`offDiagonal_eq_of_parity`), so `A` is the [DMS15]
compensator (`macroscopicCompensator_eq_of_parity`), (H2) comes from the pilot's macroscopic
lemma, and the pilot's (H4) `‖ATP^⊥f‖ + ‖ALf‖ ≤ C_M‖(1−P)f‖` implies the combined (H4) by the
triangle inequality. The pilot's conditions on `κ` imply the (weaker) parity-free ones.

### 9.3 AMSY's theorem: precisely how it relates

AMSY's `C0Semigroup.norm_apply_le_of_hypocoercive` (`AMSY-Hk/Spectral/DMS/Hypocoercivity.lean`,
read only) and the parity-free theorem differ in three respects.

1. **Generator.** AMSY assumes only `re⟪Gx, x⟫ ≤ −D(x)` and `P G = N` bounded, for an arbitrary
   generator `G`; Batch 2 assumes `G = L − T` on a core with `T` skew and `P L = 0`, but allows an
   unbounded `T` (AMSY needs `B`, `N`, `A` bounded).
2. **Entropy.** AMSY uses `½‖f‖² + ε re⟪(B* + A_K)f, f⟫`; Batch 2 uses
   `½‖f‖² + ε re⟪((1 + B*B)⁻¹B* + K)f, f⟫`. They agree only up to the factor `(1 + B*B)⁻¹`.
3. **Hypotheses on the intersection** (`G = L − T`, `T` bounded, `B = (1−P)TP`, `N = −PT`,
   `‖B‖ ≤ b`, `‖N‖ ≤ ν`, `‖A_K‖ ≤ a`). AMSY's hypotheses imply those of the parity-free
   theorem with explicit constants:
   * (H1) is the same (`hdiss`, `hmicro` with the same `D`);
   * AMSY `hcoer`: `λM‖u‖² + re(⟪A_K N u, u⟫ + ⟪A_K u, N u⟫) ≤ ‖Bu‖²`, with
     `re⟪ATu, u⟫ ≥ ‖Bu‖²/(1+b²)` (`norm_sq_le_mul_re_inner_macroscopicCompensator`, `β = b`),
     gives (H2) with `K = A_K/(1+b²)` and `λM' = λM/(1+b²)`;
   * AMSY `haux`: `‖B*(Gx) + B*(Bx)‖ ≤ K₁√D + K₂‖(1−P)x‖`. Since `B* = B*(1−P)` and
     `(1−P)L = L`, `B*Gx + B*Bx = B*(Lx − (1−P)T(1−P)x)`, and
     `A(Lx − T(1−P)x) = (1 + B*B)⁻¹(B*Gx + B*Bx)` with `‖(1 + B*B)⁻¹‖ ≤ 1`; and
     `‖(K + K*)T(1−P)x‖ ≤ 2aν/(1+b²)‖(1−P)x‖`. So (H4) holds with `C₁ = K₁`,
     `C_M = K₂ + 2aν/(1+b²)`;
   * `‖PTu‖ ≤ ν‖u‖` is AMSY's `‖N‖ ≤ ν`.
   The conclusions differ only in the constants. AMSY's own use (`G` = the Boltzmann mode
   operator `L − i n·v`, `U` finite-dimensional) is of split form, so the parity-free theorem
   applies to it. The Lean bridge (an AMSY-shaped corollary) is **not** built: it needs the
   contraction bound `‖(1 + B*B)⁻¹B*f‖ ≤ ‖B*f‖` for bounded `B` (one short lemma from the weak
   equation) and the identification of the LinearPMap `B` with a bounded operator; deferred to
   AMSY's retrofit after its run, in the AMSY paper folder (instances are not library; see §9.8).

### 9.4 (F): mode by mode

* **One mode, explicit rate** (`norm_apply_le_of_hypocoercive_compensator_of_sq_le`,
  [Modes.lean:72](Modes.lean#L72)): if `(C_M + ν/2)² ≤ cλM` and `C₁² ≤ cλM`, then with
  `δ = δ₁ = ½√(λM/c)` and any `ε > 0` with `4ε(1+c) ≤ λm`, `4εc ≤ 1`, `4εk ≤ 1`:
  `‖S t f‖ ≤ √3 e^{−min(λm, ελM) t/3}‖f‖`. On `ℝ^d` the mode constants scale as
  `λM(ξ) ≍ |ξ|²/(1+|ξ|²)` and `C(ξ)², C₁(ξ)² ≲ λM(ξ)` (Cattaneo: `A_k ~ k/(1+k²)`), so `c`, `ε`
  are uniform in `ξ` and the rate is `≍ min(λm, ελM(ξ))`.
* **Torus** (`ℓ²(ℤ^d; H)`): `C0Semigroup.diagonal S hS` ([Modes.lean:271](Modes.lean#L278)) is
  the diagonal semigroup of a uniformly bounded family; `diagonal_isBound` transfers a uniform
  bound `C e^{−rt}`, and `norm_diagonal_apply_le` handles data vanishing on excluded modes (the
  zero mode, or the conserved components). Conjugation with Parseval to `L²(𝕋^d; H)` is AMSY's
  `torusParseval` (to be promoted).
* **Whole space** (`lintegral_enorm_sq_le_of_le_exp`, [Modes.lean:325](Modes.lean#L332)): from
  `‖ĝ(ξ)‖ ≤ C e^{−ct|ξ|²/(1+|ξ|²)}‖f̂(ξ)‖` and `‖f̂(ξ)‖ ≤ M` on `|ξ| ≤ 1`,
  `∫‖ĝ‖² ≤ C²M²(π/(ct))^{d/2} + C²e^{−ct}∫‖f̂‖²`, i.e. the `t^{−d/4}` decay. Stated for arbitrary
  functions of `ξ`, so independent of how `L²(ℝ^d; H)` and its Fourier transform are realized.

### 9.5 (E): entropy inequality for weak solutions

`Toolkit/PDE/Hypocoercivity/EntropyInequality.lean` (D1): `GelfandTriple.MemW.entropy_sub_eq`
(line 54) is `MemW.energy_sub_eq` with one squared norm and one interaction term;
`MemW.entropy_sub_add_integral_le` (line 81): for `w = 𝒜u + S` a.e. and the pointwise
dissipation inequality `⟨𝒜x, x⟩ + ε(⟨K♯𝒜x, x⟩ + ⟨𝒜x, Kx⟩) ≤ −D(x)` on `V`,
`E(t) − E(s) + ∫ₛᵗ D(u) ≤ ∫ₛᵗ (⟨S, u⟩ + ε(⟨K♯S, u⟩ + ⟨S, Ku⟩))` with
`E = ½‖ũ‖² + ε⟪K̃u, ũ⟫` (Lions–Magenes representatives). Real scalars (as F0). The right side is
the pairing of the source with `(1 + ε(K + K*))u`.

### 9.6 Validation

* **(a) [DMS09] linear relaxation** (`LinearRelaxationExample.lean`): `L = P − 1`:
  `P L = 0`, (H1) with `λm = 1` (an equality), `‖A L f‖ ≤ ½‖(1−P)f‖` for the compensator of
  `(1−P)TP`, any transport, no parity. Agrees with [DMS09].
* **(b) Cattaneo end to end** (`CattaneoExample.lean`): the semigroup is
  `C0Semigroup.ofBounded (L − T)` (matrix exponential); the generator domain is a core
  (`generator_hasCore_domain`); [DMS15] Theorem 2 with `λm = λM = 1`, `C_M = ½`, `ε = 1/5`,
  `δ = 1/3`, `κ = 1/20` gives `‖e^{t(L−T)}f‖ ≤ √(3/2) e^{−t/24}‖f‖` for `|k| ≥ 1`
  (`Cattaneo.norm_semigroup_apply_le`).
* **(c) JFA (6.8)** (AMUXY, J. Funct. Anal. 262 (2012), Lemma 6.3, p. 991), checked on paper.
  The functional is `Σ_{|α|≤N−1} [(∂^α r, ∇ₓ∂^α(a, −b, c)) + (∂^α b, ∇ₓ∂^α a)]` with
  `r = (g₂, e*)` the 13 moments of the microscopic part. On the Fourier mode `ξ` it is
  `re⟪(A_ξ + K_ξ)f̂, f̂⟫` (after division by the `H^N_x` weight `(1+|ξ|²)^N`), where
  - `K_ξ = P K_ξ P` couples `b̂` and `iξâ`: exactly the Kawashima compensator of the acoustic
    part `P T_ξ P` — the `K` of (D);
  - `A_ξ = P A_ξ (1−P)` pairs microscopic moments with `iξ(â, −b̂, ĉ)`, of size
    `|ξ|/(1+|ξ|²)` after normalization — the size and the block structure of the compensator
    `(1 + B_ξ*B_ξ)⁻¹B_ξ*`, but **not** that operator: JFA uses explicit moments.
  The macroscopic dissipation `‖∇ₓ∂^α A‖²` is the `λM(ξ)|Â|²` term, and (6.5) bounds `l` by the
  dissipation norm `‖∇ₓg₂‖_{X^{N−1}}`, i.e. (H4) in the `C₁√D` form. So (6.8) has the structure
  of (D)/(F) on one mode, but is an instance of the Lean theorem only after replacing the fixed
  compensator `A` by an abstract `A' = P A' (1−P)` with the Lemma-1 bounds as hypotheses (open
  item below).

### 9.7 Deviations

* Pilot API changes: the `MacroscopicTransport.lean` lemmas take `(T.compStarProjection U).IsClosed`
  instead of `T.IsClosed`; `modifiedEntropyOperator` takes the macroscopic compensator `K`; the
  general theorem took the name `norm_apply_le_of_hypocoercive_compensator` and the pilot
  statement is now `..._of_parity`. No file outside this folder imported the pilot.
* (H4) is required for the combined vector `A(Lf − T(1−P)f)` (weaker than the pilot's sum).
* `generator_hasCore_domain`, `lp.diagonal`, `C0Semigroup.diagonal` are generic semigroup facts
  placed here because `Semigroup/` is imported by active runs.

### 9.8 Open items

* **Abstract compensator interface** (decision for the user): parametrize the theorem by any
  bounded `A' = P A' (1−P)` with `A'f ∈ D(T)`, `‖A'f‖ ≤ α‖(1−P)f‖`, `‖(1−P)TA'f‖ ≤ β‖(1−P)f‖`
  and (H2), with the DMS compensator as the instance `α = ½`, `β = 1`. This makes JFA (6.8) an
  instance. Hypothesis lists are already long (D4): this is the point to decide on a bundled
  `HypocoerciveData` structure.
* ~~AMSY-shaped Lean corollary in the library~~ **Not library (user, 2026-12-05).** AMSY's
  theorem and JFA's (6.8) functional are *instances* of `IsHypocoerciveCompensator`; they are
  proved in their paper folders (`Equations/Boltzmann/Papers/AMSY-Hk/`, `…/AMUXY-JFA-2012/`) when those
  papers are retrofitted onto F2, not in this folder. The library keeps only the general theorem
  and the generic instances (DMS compensator, parity case). Only genuinely generic lemmas a
  retrofit needs (e.g. the contraction bound `‖(1 + B*B)⁻¹B*f‖ ≤ ‖B*f‖`) come here.
* The generator of `C0Semigroup.diagonal` mode by mode (AMSY has it for the torus), Parseval to
  `L²(𝕋^d; H)`, and a Fourier realization of `L²(ℝ^d; H)` to state (F) for an actual semigroup.
* Complex scalars for (E) (the F0 framework is real).

## 10. Batch 3: an abstract compensator (design, 2026-12-05)

User decision (2026-12-05): the hypocoercivity theorem takes an abstract compensator bundled in
one structure (this settles D4). This section fixes the structure before the refactor.

### 10.1 What the proof of (D) consumes

Audit of `Dissipation.lean` (entropy equivalence `abs_re_inner_add_le`, identity
`re_inner_modifiedEntropyOperator_add_eq`, lower bound `re_inner_modifiedEntropyOperator_add_le`)
and `Semigroup.lean`. With `a = ‖(1−P)f‖`, `b = ‖Pf‖`, the facts used about `A` and `K` are:

| # | Fact | Where used | Form consumed |
|---|---|---|---|
| 1 | `A f ∈ U` | `⟪Ax, l⟫ = 0` (identity); `⟪Ay, x⟫ = ⟪Ay, Px⟫` (macroscopic term `m2`, remainder `m3`) | membership, all `f` |
| 2 | `A f ∈ D(T)` | skewness `⟪Ax, Tx⟫ = −⟪TAx, x⟫` (identity) | membership, all `f` |
| 3 | entropy bound | equivalence `(½ − εk)‖f‖² ≤ H ≤ (½ + εk)‖f‖²` | `|re⟪Af, f⟫ + re⟪Kf, f⟫| ≤ k‖f‖²` (DMS: `k = ¼ + ‖K‖`, via `‖Af‖ ≤ ½a` and `A f ∈ U`) |
| 4 | transport of the compensator | term `m4` | `re⟪T(Af), f⟫ ≤ β a² + γ a b` (DMS: `β = 1` from `‖(1−P)TAf‖ ≤ a`, `γ = ν/2` from `‖PTu‖ ≤ ν‖u‖` on `U` and `‖Af‖ ≤ ½a`) |
| 5 | `K (P f) = K f` | `K x = K(Px)` (`m2`, `m3`); `K l = 0` (identity) | all `f` |
| 6 | `K f ∈ U` | `⟪Kx, l⟫ = 0`; `⟪Ky, x⟫ = ⟪Ky, Px⟫` | all `f` |
| 7 | macroscopic coercivity (H2) | term `m2` | `λM‖u‖² ≤ re⟪A(Tu), u⟫ + re⟪K(Tu), u⟫ + re⟪Ku, Tu⟫`, `u ∈ U ∩ D(T)` |

Not used: `A P = 0`, the norm bound `‖Af‖ ≤ ½‖(1−P)f‖` itself (only through 3 and 4), closedness
of `T` or of `(1−P)TP` (only to build the DMS instance), and `‖PTu‖ ≤ ν‖u‖` (only through `γ`).
Everything involving `L` — (H1), (H4), `P L = 0` — stays a hypothesis of the theorem: it couples
the compensator with the collision operator and is verified per application.

### 10.2 The structure

```lean
/-- `(A, K)` is a hypocoercive compensator for the transport `T` and the macroscopic subspace
`U`, with entropy constant `k`, transport constants `β, γ` and macroscopic coercivity `λM`,
relative to the microscopic seminorm `m`. -/
structure LinearPMap.IsHypocoerciveCompensator (T : H →ₗ.[𝕜] H) (U : Submodule 𝕜 H)
    [U.HasOrthogonalProjection] (m : H → ℝ) (A K : H →L[𝕜] H) (k β γ lM : ℝ) : Prop where
  mem : ∀ f, A f ∈ U                                                      -- 1
  mem_domain : ∀ f, A f ∈ T.domain                                        -- 2
  abs_re_inner_add_le : ∀ f, |re ⟪A f, f⟫ + re ⟪K f, f⟫| ≤ k * ‖f‖ ^ 2   -- 3
  re_inner_apply_le : ∀ f, re ⟪T ⟨A f, mem_domain f⟩, f⟫ ≤
    β * m f ^ 2 + γ * m f * ‖P f‖                                         -- 4
  macro_apply_starProjection : ∀ f, K (P f) = K f                               -- 5
  macro_mem : ∀ f, K f ∈ U                                                 -- 6
  coercive : ∀ u : T.domain, (u : H) ∈ U → lM * ‖(u : H)‖ ^ 2 ≤
    re ⟪A (T u), u⟫ + re ⟪K (T u), u⟫ + re ⟪K u, T u⟫                    -- 7
```

`m` is the **microscopic seminorm** (§10.4 explains why it is there); the theorem's (H1) becomes
`λm m(f)² ≤ D(f) ≤ −re⟪Lf, f⟫` and (H4) `‖A(Lf − T(1−P)f)‖ + ‖(K+K*)T(1−P)f‖ ≤ C₁√D(f) + C_M m(f)`.
The dissipation lower bound then reads

  `D[f] ≥ (λm(1 − εC₁/(2δ₁)) − ε(β + C/(2δ))) m(f)² + ε(λM − Cδ/2 − C₁δ₁/2)‖Pf‖²`,
  `C = C_M + γ`,

with `γ` replacing the former `ν/2` and `β` the former `1`. The exponential semigroup theorem is
stated for `m f = ‖f − Pf‖` (it needs `‖f‖² = m(f)² + ‖Pf‖²`); the vector-level bound and the
weak-solution inequality (E) take any `m`. Name: `IsHypocoerciveCompensator` (Mathlib style
`Is…` predicate on data, constants as parameters like `IsBoundedBilinearMap`); public theorem
names stay (`norm_apply_le_of_hypocoercive_compensator`, `…_of_parity`, `…_of_sq_le`); `hB`,
`hν`, `hKP`, `hKU`, `hK`, `hmacro` disappear from them into `hA : T.IsHypocoerciveCompensator …`.

### 10.3 Instances (to be proved in `OffDiagonal.lean`)

* **DMS compensator** (`isHypocoerciveCompensator_macroscopicCompensator`): for closed
  `(1−P)TP`, `‖PTu‖ ≤ ν‖u‖` on `U`, any `K = PKP`, and (7) for the given `K`:
  `T.IsHypocoerciveCompensator U (fun f => ‖f − Pf‖) (T.macroscopicCompensator U) K
  (¼ + ‖K‖) 1 (ν/2) λM`. Fields 1, 2: existing lemmas; 3: existing `abs_re_inner_add_le`;
  4: `m4` (Lemma 1 without parity). No constant changes relative to Batch 2.
* **Parity case** (`K = 0`): `(1−P)TP = TP`, `ν = 0`, `γ = 0`, `k = ¼`, and (7) with
  `λM = λ/(1+λ)` from `‖Tu‖² ≥ λ‖u‖²` (`mul_norm_sq_le_re_inner_macroscopicCompensator`). The
  pilot theorem keeps `k = ½` (monotone in `k`).
* Cattaneo and the linear relaxation go through the DMS instance unchanged.

### 10.4 JFA (6.8) on one Fourier mode (paper check)

Source: AMUXY, J. Funct. Anal. 262 (2012) 915–1010, *I, Global existence for soft potential*,
§6: system (6.3), moments (6.4), Lemma 6.2, Lemma 6.3 = (6.8), p. 991–996.

**The functional.** `Σ_{|α|≤N−1} [(∂^α r, ∇ₓ∂^α(a, −b, c)) + (∂^α b, ∇ₓ∂^α a)]`, where
`r = (g₂, e*)` are the moments of the microscopic part `g₂ = (1−P)g` against the bi-orthogonal
basis `e*` of the 13 functions (6.2), and `(a, b, c)` the macroscopic coordinates. On the mode
`ξ` (`∇ₓ → iξ`), divided by the `H^N_x` weight `(1+|ξ|²)^N` (which is what `|α| ≤ N−1` amounts
to, since `Σ_{|α|≤N−1}|ξ^α|² ≍ (1+|ξ|²)^{N−1}`), it is `re⟪(A_ξ + K_ξ) f, f⟫` on `H = L²_v` with

* `A_ξ f = (1+|ξ|²)⁻¹ Σ_j ⟨f, (1−P)e*_j⟩ w_j(ξ)`, `w_j(ξ) ∈ U` linear in `iξ` (the pairings of
  `r` with `iξ(â, −b̂, ĉ)`): finite rank, range in `U`, and `A_ξ P = 0`;
* `K_ξ = (1+|ξ|²)⁻¹ × (b̂ ↦ iξ â)` on the momentum–density block: `K_ξ = P K_ξ P`, the Kawashima
  compensator of the acoustic part `P T_ξ P` (`T_ξ = i ξ·v`).

**Fields**, with `c, C` absolute constants (depending only on the moment basis):

| # | JFA | holds? | constant |
|---|---|---|---|
| 1 | `A_ξ f ∈ U` | yes | — |
| 2 | `U ⊆ D(T_ξ)` (polynomial × `μ^{1/2}`) | yes | — |
| 3 | `‖A_ξ f‖ ≤ C|ξ|/(1+|ξ|²)‖(1−P)f‖`, `‖K_ξ‖ ≤ C|ξ|/(1+|ξ|²)` | yes | `k ≤ C|ξ|/(1+|ξ|²) ≤ C` |
| 4 | `T_ξ A_ξ f` is a Gaussian-decaying function of size `C|ξ|‖A_ξf‖` | yes, **for any weighted `m`** | `β, γ ≤ C|ξ|²/(1+|ξ|²)` |
| 5, 6 | `K_ξ = P K_ξ P` | yes | — |
| 7 | the moments of `v·∇ₓ(Pg)` in (6.3) give `∇ₓc`, `∂ᵢbⱼ + ∂ⱼbᵢ`, `∇ₓa` | yes | `λM ≥ c|ξ|²/(1+|ξ|²)` |
| (H4) | (6.5): `‖l‖ ≲ ‖∇ₓg₂‖_{X^{N−1}}` | yes, `C₁√D` form | `C₁ ≤ C|ξ|/(1+|ξ|²)`, `C_M ≤ C|ξ|²/(1+|ξ|²)` |

So `C_M + γ` and `C₁` satisfy `C², C₁² ≤ c' λM(k)` uniformly in `ξ`: the hypotheses of the
explicit per-mode theorem, with rate `≍ |ξ|²/(1+|ξ|²)`.

**What fails: (H1) and field 4 in `L²`.** JFA is the **soft-potential** case `γ + 2s ≤ 0`. By
Prop. 2.1–2.2, `(Lg, g) ≳ |||(I−P)g|||² ≳ ‖(I−P)g‖²_{L²_{s+γ/2}}` with `s + γ/2 ≤ 0`: there is
no `L²` spectral gap, so `λm‖(1−P)f‖²_{L²} ≤ D(f)` is false for every `λm > 0`, and field 4 with
`β a²` (`a` the `L²` norm) cannot be absorbed. The compensator itself is fine: because `e*_j` and
`T_ξ A_ξ f` are Gaussian, all its pairings with `(1−P)f` are bounded by **any** weighted norm
`‖(1−P)f‖_{L²_{−ℓ}}`. Hence the minimal change, built into §10.2: state field 4, (H1) and (H4)
relative to a microscopic seminorm `m` (JFA: `m(f) = ‖(1−P)f‖_{L²_{s+γ/2}}`); fields 1–3, 5–7
stay in `L²`. With it, **(6.8) is an instance**, and (6.8)+(6.9) is exactly the vector-level
dissipation bound plus (E): `d/dt(E + εI) + c(m(g₂)² + |ξ|²/(1+|ξ|²)|Â|²) ≤` source terms. There
is no exponential rate (soft potentials), consistent with JFA proving existence without decay.

**Cost for the DMS instance:** none — `m f = ‖f − Pf‖`, identical constants; the exponential
theorem specializes to this `m`.

**Paper remark.** As printed, (6.8) has unit weights between the `a`-, `b`- and `c`-blocks. The
proof does not give that: in (a), `−(∇ₓ∂^α(b + r), ∂ₜ∂^α a)` is bounded by
`C_η‖∇ₓ∂^α b‖² + η‖∂ₜ∂^α a‖²`, and the `C_η‖∇b‖²` term is absorbed only if the `b`-block (b) is
weighted by a constant larger than `C_η`. The correct functional is
`I = I_a + M I_b + I_c` with `M` large; the printed one hides the weights in "`≲`". This does not
affect the instance (weights rescale `A_ξ`, `K_ξ` and the constants of fields 3, 4, 7).

### 10.5 AMSY

AMSY's setting (bounded `B = (1−P)TP` with `‖B‖ ≤ b`, `N = −PT` with `‖N‖ ≤ ν`, `A_K = PA_KP`
with `‖A_K‖ ≤ a`, `L²`-type (H1) in the Gaussian space) is the DMS instance with
`K = A_K/(1+b²)`, `m f = ‖f − Pf‖`, `k = ¼ + a/(1+b²)`, `β = 1`, `γ = ν/2`,
`λM' = λM/(1+b²)` (field 7 from AMSY `hcoer` and
`norm_sq_le_mul_re_inner_macroscopicCompensator`), and (H4) with `C₁ = K₁`,
`C_M = K₂ + 2aν/(1+b²)` (§9.3). It fits without change.

### 10.6 Refactor plan (step 2, after review)

1. `Dissipation.lean`: `modifiedEntropyOperator` takes `A` (no longer fixed to the DMS
   compensator); the three lemmas take `hA : T.IsHypocoerciveCompensator U m A K k β γ lM`.
2. `OffDiagonal.lean`: the DMS instance (§10.3); it absorbs `abs_re_inner_add_le` and `m4`.
3. `Semigroup.lean`: the general theorem takes `hA` with `m f = ‖f − Pf‖`; `…_of_parity` goes
   through the parity instance. `Modes.lean`: `…_of_sq_le` with general `β` (condition
   `4ε(β + c) ≤ λm`).
4. Examples unchanged in content; `CattaneoExample.re_inner_modifiedEntropyOperator` mentions
   `macroscopicCompensator` explicitly.

### 10.7 Batch 3 results (refactor, 2026-12-05)

Approved by the coordinator with one tightening: `m` is a Mathlib `Seminorm 𝕜 H`, not a bare
function. **Choice made: `Seminorm`.** Nothing blocked it: the proofs need only `0 ≤ m f`
(`apply_nonneg`), and the exponential theorem uses `Submodule.orthogonalSeminorm U`
(`f ↦ ‖f − Pf‖ = ‖P_{U^⊥} f‖`, defined as `(normSeminorm 𝕜 H).comp P_{U^⊥}`). JFA's
`‖(1−P)f‖_{L²_{s+γ/2}}` is a seminorm on `L²_v` (finite since `s + γ/2 ≤ 0`).

* `Dissipation.lean` is now independent of the DMS compensator: `Submodule.orthogonalSeminorm`,
  `ContinuousLinearMap.modifiedEntropyOperator A K ε` (`Q = ½ + ε(A + K)`), the structure
  `LinearPMap.IsHypocoerciveCompensator` (the seven fields of §10.2, with `IsHypocoerciveCompensator.mono`),
  and the three lemmas as `hA.re_inner_modifiedEntropyOperator_le`, `…_add_eq`, `…_add_le`. The
  helper `Submodule.inner_starProjection_eq_of_mem_left` (`⟪v, Px⟫ = ⟪v, x⟫` for `v ∈ U`; Mathlib
  has it only for `orthogonalProjectionOnto`) is public.
* `OffDiagonal.lean` now imports `Dissipation.lean` and proves the instances
  `isHypocoerciveCompensator_macroscopicCompensator` (DMS, `k = ¼ + ‖K‖`, `β = 1`, `γ = ν/2`) and
  `isHypocoerciveCompensator_of_parity` (`K = 0`, `k = ¼`, `γ = 0`, `λM = λ/(1+λ)`).
* `Semigroup.lean`: `norm_apply_le_of_hypocoercive_compensator` takes `hA` (with
  `m = U.orthogonalSeminorm`) and the collision hypotheses; it needs `0 ≤ k` and `0 ≤ γ`
  explicitly (not derivable from the fields when `H = 0`). `…_of_parity` keeps its statement
  and goes through the parity instance (weakened to `k = ½` by `mono`). `Modes.lean`:
  `…_of_sq_le` with general `β ≥ 0` (condition `4ε(β + c) ≤ λm`).
* Cattaneo goes through `…_of_parity`, hence through the parity instance; the linear relaxation
  file states collision facts only (`P L = 0`, (H1), the collision part of (H4)), which do not
  involve the structure.
* Public theorem names unchanged. Batch 3 adds 68 lines (16 code); totals 2,366 (1,524).

### 10.8 Candidate correction to JFA (6.8) — checked on paper, not in Lean

AMUXY, J. Funct. Anal. 262 (2012), Lemma 6.3, (6.8), p. 991, proof pp. 994–996. The printed
functional `Σ_{|α|≤N−1} [(∂^α r, ∇ₓ∂^α(a, −b, c)) + (∂^α b, ∇ₓ∂^α a)]` has unit weights between
the `a`-, `b`- and `c`-blocks. In step (a) of the proof, the term `−(∇ₓ∂^α(b + r), ∂ₜ∂^α a)` is
bounded by `C_η(‖∇ₓ∂^α b‖² + A₁²) + η‖∂ₜ∂^α a‖²`; the term `C_η‖∇ₓ∂^α b‖²` (with `C_η → ∞` as
`η → 0`) can only be absorbed by the `b`-estimate (b) if that block is weighted by a constant
`M > C_η`. The inequality the proof gives is therefore for
`I = I_a + M I_b + I_c` (`I_a = (∂^α(b + r_b), ∇ₓ∂^α a)`, `I_b = −(∂^α r, ∇ₓ∂^α b)`,
`I_c = (∂^α r, ∇ₓ∂^α c)`), with `M` large; the printed unit-weight functional is not what the
proof controls (the weights are hidden in "`≲`"). The conclusion (6.8) with a weighted
functional, and everything downstream (the combination with (6.9), whose weights are free), is
unaffected. Status: a check made on paper by reading the proof; not formalized, not reported to
the JFA run (its files are read-only).
