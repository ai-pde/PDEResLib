# Non-cutoff Boltzmann and Landau: design note (2026-11-29)

Status: **draft for the user's decisions** (§7). F1 (collision geometry) is built
(`KineticTheory/Equations/Boltzmann/CollisionGeometry/Geometry.lean`, 395 lines, 28 declarations, standard axioms; Jacobian
`(k′·σ)²/2^{d−1}` matches ADVW pp. 336–338 exactly, both `v ↦ v′` and `v⋆ ↦ v⋆′` versions). F0
(sphere toolkit) is built (`Toolkit/MeasureTheory/Integrals/SphereIntegrals.lean`, 400 lines + 30 in
`PolarCoordinates.lean`; exchange identity for `‖k‖ = ‖l‖`, azimuthal symmetry (needs integrability
of `F⟪e,·⟫` — the draft without it was false), zonal formula in lintegral and Bochner form; one
canonical sphere area `UnitSphereArea.unitSphereArea`, duplicates in CalderonZygmund and Vlasov
removed; `integral_eq_toSphere_mul` ×2 replaced by one PolarCoordinates lemma; log
`Foundation/statements/B1-2026-11-29.tsv`). The cancellation lemma is built
(`KineticTheory/Equations/Boltzmann/NonCutoff/CancellationLemma/Cancellation.lean`, 940 lines, 15 public theorems: exact identity
for every angular truncation in ADVW's and AMUXY's forms, the limit = ADVW (27) under explicit
integrability, `S = c|z|^γ`, `c ≥ 0` for `γ ≥ −d`, Corollary 2(1) at every `v⋆`; not done: (14)–(15),
Cor. 2(2); paper errors found: Cor. 2(1) hypothesis should be `Λ + |z|Λ′`, Remark 6 kernel typo,
(14)–(15) constant `2^{(N+1)/2}`; log `Foundation/statements/CANCELLATION-2026-11-29.tsv`).
After decisions 1–4 (2026-11-29) the **weak form is built** (`Equations/Boltzmann/WeakForm.lean`,
`Conservation.lean`, `Involution.lean`, `Cutoff/StrongForm.lean`; ≈1.6k lines, standard axioms; log
`Foundation/statements/WEAKFORM-2026-11-29.tsv`): `HasFiniteMomentumTransfer` (ADVW (10)), drift
`momentumTransfer` (localized at `|v′−v| ≤ 1`), `weakCollision` (cancellation form, `E`-valued C^{1,1} =
W^{2,∞} test functions), junk-freeness lemmas; (a) `tendsto_weakCollision_angularTruncation` with minimal
moment weight `(1+|z|⁻¹)·∫B min(|v′−v|²,1)` (≲ ⟨z⟩^{γ+2s} for AMUXY kernels — same order as AMUXY 2010
Thm 2.1; the kernel computation is a paper step, ≈120 lines to formalize); (b) equals `Cutoff.weakCollision`
(naive) under Grad's cutoff, which equals `∫ Cutoff.collision · φ`; (c) mass conserved by `Q(f,g)`;
momentum/energy by `Q(f,g)+Q(g,f)` and `Q(f,f)`. No forward support used; all `d`.

Sources: `/Users/weiran/pde_ai/references/Boltzmann/` — ADVW 2000, Bobylev 1975,
AMUXY (JFA 2008, ARMA 2010, ARMA 2011, CMP 2011, Anal. Appl. 2011 (hard potentials), KRM 2011,
Kyoto 2012, JFA 2012), Mouhot 2006, Mouhot–Strain 2007, Baranger–Mouhot (Rev. Mat. Iberoam. 2005),
Gressman–Strain (JAMS 2011), He (Ann. Sci. ÉNS 2018). Survey reports and elaborating draft statements
are kept in `Design-Note/Drafts/` (`*.lean.draft`, not built by Lake; `sorry` only in statements, except
`DualityExistence.lean.draft`, which is fully proved).

## 0. Goals (set by the user, 2026-11-28)

1. Bobylev's formula and the cancellation lemma, with the supporting material.
2. Spectral gap / coercivity of the linearized Boltzmann and Landau operators, all kernel ranges.
3. The AMUXY trilinear estimates for non-cutoff Boltzmann, most general form.

4. (Added 2026-11-29.) A **general Hahn–Banach (duality) existence theory for linear equations**,
   abstracting the argument AMUXY use for local well-posedness of linear Cauchy problems (a priori
   estimate for the adjoint ⇒ bounded functional on its range ⇒ Hahn–Banach extension = weak solution);
   abstract theorem in `Toolkit/FunctionalAnalysis` + kinetic instance; to be used for the Boltzmann
   implosion paper. Survey queued (after the weak-form batch and the He survey; one agent at a time).

All of these share one foundation (§1). Hypotheses are never stronger than the source; where a draft
is stronger, it is marked.

## 1. Shared foundation

**F0 Sphere toolkit** (`Toolkit/MeasureTheory/Integrals/SphereIntegrals.lean`, general finite-dimensional
inner product space): exchange identity `∫F(⟪k,σ⟫,⟪ℓ,σ⟫) = ∫F(⟪ℓ,σ⟫,⟪k,σ⟫)` (Bobylev's key
remark; ADVW appendix), azimuthal symmetry `∫F(⟪e,σ⟫)σ = (∫F(⟪e,σ⟫)⟪e,σ⟫)e`, zonal formula
`∫_{S^{n−1}}F(⟪e,σ⟫) = |S^{n−2}|∫_0^π F(cos θ) sin^{n−2}θ dθ`; one canonical sphere area (three
definitions today); sphere-rotation lemmas moved out of the Fourier folder.

**F1 Collision geometry** (`KineticTheory/Equations/Boltzmann/CollisionGeometry/Geometry.lean`): `v′ − v = (|u|σ − u)/2`,
`|v′−v|²`, `ξ^± = postVel/postVelStar ξ 0 σ`, the Fourier phase identity; the change of variables
`v⋆ ↦ v⋆′` at fixed `v, σ` with Jacobian `(k′·σ)²/2^{d−1}` (ADVW pp. 337–338); later the
pre/post-collisional involution and the Carleman representation (GS App. A; needed by topics 2–3).
Note: ADVW Lemma 1 is stated at fixed `v⋆` with the change `v ↦ v′`; in the relative variable both
changes are the map `u ↦ (u + |u|σ)/2`.

**F2 Kernel classes.** The existing `IsNonCutoff` (two-sided bound on all of (0, π/2]) is
*exactly* Gressman–Strain (1.3) — faithful for GS-based results, but stronger than ADVW (8) and
AMUXY (1.3), which constrain only θ → 0. Proposal: keep it and add the weaker classes
`IsAngularUpperBound` (AMUXY trilinear A, C use only the upper bound), a near-zero class
(ADVW/AMUXY), `HasFiniteMomentumTransfer` (ADVW (10); enough for Bobylev and cancellation),
`IsForwardSupported`, with implication theorems. Docstring fix: the O(θ²) gain comes from
azimuthal averaging, not from v ↔ v⋆ symmetrization.

**F3 The non-cutoff operator (decision D2).** The papers define `Q` for non-cutoff kernels only
formally ("as a limit of cutoff cross-sections", AMUXY 2010 after (2.1.3); ADVW p. 336; Bobylev
1975 (4) keeps gain and loss under one sphere integral). Today `weakCollision` is a naive Bochner
integral that returns the junk value 0 for `s ≥ 1/2`. Proposal (option A): define the weak form in
**cancellation form** `∫∫ f⋆ g [∫_σ B (φ′ − φ − Dφ(v)(v′−v) 1_{|v′−v|≤1}) + Dφ(v)·M(v − v⋆)]`
with `M(z) = −½(∫ B 1_{|v′−v|≤1}(1 − ⟪ẑ,σ⟫) dσ) z` (all pieces absolutely convergent for
`φ ∈ W^{2,∞}`), and prove that it equals the limit of the angular truncations `b·1_{θ>ε}`
(the papers' meaning) and equals the naive form under Grad's cutoff. Rejected: `limUnder`
(junk 0 when the limit fails), the naive integral (current defect). Coercivity statements use the
Dirichlet form as a lower integral `linDirichlet K g : ℝ≥0∞` (defined for all `g`, no junk), linked
to the operator by theorems.

Size (F0–F3 + topic 1): 2.4–3.8k bottom-up (3.6–7.2k calibrated).

## 2. Topic 1: Bobylev's formula and the cancellation lemma

* **Bobylev** (Bobylev 1975 (5); ADVW (41)): cutoff version `⟨Q(f,g), e^{−i⟪·,ξ⟫}⟩ =
  ∫ b(⟪ξ̂,σ⟫)(f̂(ξ⁻)ĝ(ξ⁺) − f̂(0)ĝ(ξ)) dσ` for `Φ ≡ 1`, `f, g ∈ L¹`, any `d`; non-cutoff version as the
  limit of truncations under finite momentum transfer and `f, g ∈ L¹₂` (= Bobylev 1975 (13), his
  minimal restriction; stronger than AMUXY 2008 Lemma 6.1's weighted-`H^ρ` use). Mathlib's 2π
  normalisation gives the same formula (ξ^± is positively homogeneous). Our version is bilinear,
  any `d`, and does not need forward support — more general than Bobylev's quadratic `d = 3`.
  Not covered yet: ADVW Prop. 1's `L¹ × L²` use.
* **Cancellation lemma** (ADVW Lemma 1, (27)–(28)): `∫∫ B (f(v⋆′) − f(v⋆)) dσ dv⋆ = (f ∗ S)(v)`,
  `S(z) = |S^{d−2}| ∫_0^{π/2} sin^{d−2}θ [cos^{−d}(θ/2) B(|z|/cos(θ/2), cos θ) − B(|z|, cos θ)] dθ`:
  exact identity for each truncation, limit by dominated convergence, `S = c|z|^γ` for
  `Φ = |z|^γ`, `c ≥ 0` for `γ > −d`. ADVW states it a.e. with no hypothesis on `f` (the right side
  taken as the definition); ours is the rigorous version under explicit integrability, plus the
  a.e. corollary for `f ∈ L¹₂` (ADVW Cor. 2).

## 3. Topic 2: spectral gap and coercivity

The Boltzmann pilot and its verification are tracked in [the SG-B note](Foundation/SG-B.md).

True gap: cutoff `γ ≥ 0`; non-cutoff `γ + 2s ≥ 0`; Landau `γ ≥ −2`; otherwise degenerate coercivity
with weights `⟨v⟩^γ`, `⟨v⟩^{γ+2s}`, `⟨v⟩^{γ+2}`.

| Target | Source | Content |
|---|---|---|
| B0 | Wang Chang–Uhlenbeck / Bobylev (not proved in the set) | gap for `B ≡ 1` |
| B1 | Mouhot 2006 Thm 1.1 | `D ≥ C‖(h−Πh)⟨v⟩^{γ/2}‖²`, `γ ∈ (−N, 1]`, cutoff or not |
| B2 | Mouhot–Strain Thm 1.1 (ε = 0) | weight `⟨v⟩^{γ+2s}`; gap for `γ+2s ≥ 0`; weakest hypotheses |
| B3 | AMUXY JFA 2012 Thm 1.1 + Prop 2.2 | `(Lg,g) ≈ |||(I−P)g|||²`, `d = 3` |
| B4 | Gressman–Strain (2.13) | sharp two-sided `N^{s,γ}` bound |
| L1/L2 | Mouhot 2006 Thm 1.3 / Mouhot–Strain Thm 1.2 | Landau, weighted `H¹` / σ-norm |

**The Landau implosion theorem's hypothesis is this estimate.** `landau_implosion`
(`KineticTheory/Equations/Landau/Implosion/Statement.lean:60`) assumes `hguo : ∃ δ, Landau.GuoCoercive 3 γ δ`
for `γ ∈ (√3, 2]`; `GuoCoercive` (`Equations/Landau/Coercivity.lean:233`) is exactly the coercivity of
Mouhot–Strain Thm 1.2 / Guo 2002 Lemma 5 (kernel, Maxwellian, projection and sign match).
Discharging it (batch SG1, 2.8–4.7k bottom-up, needs only the library) removes the hypothesis and,
transitively, `LandauCoercive` and the Landau `CollisionOperator.coercive`. Caveats: (a) the
library's σ-norm is equivalent to Mouhot–Strain's only for `γ ≥ 0` on `C²_c` — a density extension
is needed; (b) `γ ∈ (√3, 2]` lies outside Mouhot 2006's `γ ≤ 1`, which Mouhot–Strain's proof uses;
the integration-by-parts step seems to work for every `γ` but must be checked; (c) Guo 2002 is not
in the References folder.

Route for B0: **S-compact** (Grad: `L₁ = ν₀ − K`, `K` compact, null space, abstract compact-defect
lemma; non-constructive constants) vs **S-explicit** (Bobylev diagonalization; spherical harmonics
× Sonine completeness, 6–10k more). No proof of either null space is in the current reference set.

Size: core 15–25k bottom-up (23–48k calibrated); Gressman–Strain 8–14k (shared with topic 3).

## 4. Topic 3: AMUXY trilinear estimates

**User decision (2026-11-29):** the `Q`-family and the `Γ`-family are formalized separately, as two
tracks (Q: T1, He, T2; Γ: T3).

**User decision (2026-11-29): add He 2017 Thm 1.1** (`References/He-2017.pdf`, "Sharp bounds for
Boltzmann and Landau collision operators", Ann. Sci. ÉNS 2018) as the main Q-track target for
`γ + 2s > −1`, `γ ≤ 2`: for `a, b ∈ [0, 2s]`, `a + b = 2s`, `w₁ + w₂ = γ + 2s`,
`|⟨Q(g,h),f⟩| ≲ (‖g‖_{L¹_{…}} + ‖g‖_{L²_{…}}) ‖h‖_{H^a_{w₁}} ‖f‖_{H^b_{w₂}}` ((1.24)–(1.26); kernel
`|z|^γ b`, `b` two-sided on `[0, π/2]` = our `IsNonCutoff`, d = 3). No ε in the regularity; only at
`γ + 2s = 0` a small `δ` in the L¹ moment of `g`. **AMUXY T2 is kept only for the range He does not
cover** (`−3/2 < γ+2s ≤ −1`, or `γ > 2`); there the endpoint ε remains at `s ≥ 1/2`, `m = s − 1`, `ℓ ≠ 0`
(**decided 2026-11-29: keep the full range; the endpoint is stated with "for every ε > 0"**). Kyoto 3.8 (+ ‖f‖_{L²}) now follows from He for `r ≥ 0`.
Formulas (1.24)–(1.26) to be checked on the printed page; proof size of He Thm 1.1 not yet estimated.

There is **no single most general estimate**: the `Q`-family (bounds on `(Q(f,g),h)`) and the
`Γ`-family (bounds on `(Γ(f,g),h)`, `Γ(f,g) = μ^{−1/2}Q(√μ f, √μ g)`) are incomparable, and each splits
by the range of `γ`. Maximal statements actually proved:

* **T1** = AMUXY ARMA 2010 Thm 2.1 in the 2011 ARMA (2.1) layout, `Φ` in the symbol class
  `|∂^αΦ| ≲ ⟨z⟩^{γ−|α|}` (what the proof uses; contains `⟨z⟩^γ`):
  `|(Q(f,g),h)| ≲ ‖f‖_{L¹_{ℓ⁺+(γ+2s)⁺}} ‖g‖_{H^{m+s}_{(ℓ+γ+2s)⁺}} ‖h‖_{H^{s−m}_{−ℓ}}`, all `m, ℓ`.
* **T2** = AMUXY ARMA 2011 Prop 2.9, `Φ = |z|^γ`, `γ > max(−3, −2s−3/2)`, `m ∈ [s−1, s]`, with the
  `g`-weight `max(ℓ, (ℓ+γ+2s)⁺)` that the proof gives.
* **T3** = AMUXY JFA 2012 Thm 1.2 (all `γ > max(−3, −3/2−2s)`) and Prop 3.4(ii) (no min term for
  `γ > −3/2`, `γ ≥ −3s`); CMP 2011 Prop 2.9 and the hard-potential Prop 2.3 are corollaries.

Findings in the papers: (1) ARMA 2011 Prop 2.9 states the `g`-weight `(ℓ+γ+2s)⁺`, the proof gives
`max(ℓ, (ℓ+γ+2s)⁺)` (differ iff `γ+2s < 0`, `ℓ > 0`); (2) ARMA 2010 Thm 2.1, case `α < 0`: "details
omitted", but used downstream — we must supply it; (3) Kyoto 2012 Prop 3.8 (hard potentials,
`f ∈ L¹` only) is not proved anywhere in the series; (4) typo in ARMA 2011 Lemma 2.3.

Size: 12.6k bottom-up (18.9–23.9k calibrated), after the foundation; new Toolkit pieces: weighted
`H^m_ℓ = ⟨v⟩^{−ℓ}H^m` on `BesselPotentialSpace` and weight/`⟨D⟩^m` commutators.

### 4a. He 2017 Thm 1.1 — proof survey (2026-11-29)

Draft statements: session scratchpad `he/HeSharpBoundsDraft.lean` (elaborates). Statement and (A1)–(A3)
checked on the rendered pages (p. 3, 8). **Hypothesis audit** of the proof (§2):
* the **lower angular bound is never used**; the weakest angular hypothesis is an **integrated tail
  bound** `∫_x^{π/2} sin θ b(cos θ) dθ ≤ C x^{−2s}` (implied by the near-zero upper bound + integrability,
  and by `IsNonCutoff`); b measurable and **forward-supported** — forward support is genuinely needed for
  the bilinear `Q(g,h)` (the paper's "WLOG by symmetrization" is valid only for `Q(f,f)`);
* **`γ ≤ 2` is never used**; Φ enters only through scaling-family `C^N_c` bounds and Fourier decay of
  `Φψ`, so the homogeneous symbol class `|∂^αΦ| ≤ C|z|^{γ−|α|}` suffices;
* the threshold `γ + 2s > −1` may be a standing assumption: the checked steps need only `γ + 2s > −3/2`
  (unverified; if true He also covers T2's residual range);
* `g` needs no smoothness.
Gaps in the paper: (2.7) "= 0" not absolutely convergent for `s ≥ 1/2` (route: prove for truncated
kernels, pass to the limit with `tendsto_weakCollision_angularTruncation`); signed kinetic factor
`F̃_pΦ_k` (needs a signed trilinear form); Lemma 2.3 sketch misses an HLS case (`k = −1`,
`γ+2s ≤ −1/2`); cited without proof: (2.10) (AMUXY JFA 2012), Lemma 5.2 (Huo–Morimoto–Ukai–Yang KRM
2008, not in References), Lemma 5.3 (case `s ≠ 0` skipped), Bobylev (2.2) with general Φ. Typos: (1.33)
`≤ 0` → `≤ 1`; (2.14) `H^{b₂}` → `H^{b₁}`; Prop 2.2 Case 2 `γ+2s` → `γ+2ϖ`.
Size: shared Toolkit 2.1k + shared kinetic 2.4k + He-specific 5.05k = **≈ 9.6k bottom-up (14.3–18.1k
calibrated)**; building He first saves ≈ 1.2–1.5k of T1. T2 is still needed where `(a, b) ∉ [0, 2s]²`
(`a = s+m < 0` or `b = s−m > 2s`, `s < 1/2`) and, if the threshold stays, for `γ+2s ∈ (−3/2, −1]`.
Decisions (He): H-1 hypothesis `HasAngularTailBound` (+ implications); H-2 drop `γ ≤ 2`; H-3 Φ exact
`|z|^γ` or homogeneous symbol class (+400); H-4 spend ≈ half a day checking the `−3/2` threshold;
H-5 truncated-kernel route + separate signed trilinear form; H-6 L²-only bounds for `k = −1` (skip
Remark 1.5 refinements); H-7 g measurable, h, f Schwartz + extension; H-8 T2 scope as above;
H-9 keep forward support.

### 4b. Topic 4: Hahn–Banach (duality) existence — survey (2026-11-29)

**Abstract layer in the library (2026-11-29):** `Toolkit/FunctionalAnalysis/Duality/DualityExistence.lean`
(A1–A5, 142 lines, ported from the proved draft; standard axioms; log
`HahnBanach/A-2026-11-29.tsv`). Time and kinetic layers still in `Drafts/`.
**User decision 2026-11-29 (HB-8):** no paper instance yet — build the time and kinetic layers as a
generic framework only; the AMUXY pilot (JFA 2008 Prop 8.1) is deferred.
**User decisions 2026-11-29 (HB-2, HB-3):** solution space = Bochner `L²(0,T; 𝓗)` with values in a spatial
Hilbert space; test class = `C_c^∞` functions vanishing near `t = T`, shared with the Vlasov weak-solution
class so the two notions coincide.
**Time layer and collision adjoint in the library (2026-11-29):** Part B →
`Toolkit/PDE/LinearEvolution/Duality/DualityExistence.lean` (291 lines; weaker hypotheses and sharper constant
`2√L e^{λ⁺L}` than the draft), Part C′ → `Equations/Boltzmann/CollisionAdjoint.lean` (52 lines); log
`HahnBanach/BC-2026-11-29.tsv`. **Part C blocked on two decisions:** (i) the Vlasov class
`IsTimeTestFunction` vanishes near `t = 0` (support in `Ioo 0 T`), the Cauchy class must not (support in
`Iio T`), so sharing needs a definition change — proposal: parametrize by a time set `I`; (ii) weak solution
via the bridge `L²(0,T; L²(ν)) ≅ L²((0,T) × ℝ²ᵈ)` (≈ 300–500 Toolkit lines) or via the Bochner pairing only.
**User decision 2026-11-29 (ii) = (a):** the kinetic weak solution is a function `f(t, x, v)` with the papers' /
`IsWeakVlasov` weak form; build the generic bridge `L²(0,T; L²(ν)) ≅ L²((0,T) × ℝ²ᵈ)` in Toolkit first. **Decision (i) approved
2026-11-29:** move `IsTimeTestFunction` to `PhaseSpace.lean`, parametrized by a time set `I` (smooth, compact
support, time support in `I`); Vlasov uses `I = Ioo 0 T` (unchanged meaning), the Cauchy problem `I = Iio T`.
**Bridge done (2026-11-29):** `Toolkit/FunctionSpaces/TimeDependent/JointLp.lean` (387 lines): `lpUncurry`,
`Lᵖ(μ; Lᵖ(ν; E)) ≃ₗᵢ Lᵖ(μ × ν; E)` for all `1 ≤ p < ∞`, Banach `E`, any `μ`; a.e. descriptions; pairing identity in
iterated and joint form (the weak-form shape of `IsWeakVlasov`); needs `SFinite ν`, `IsSeparable ν`, separable `E`
(separability not mathematically necessary; removing it costs a monotone-class argument). For `Vel d × Vel d` supply
`IsSeparable volume` by `isSeparable_of_sigmaFinite` (instance search hits `maxSize`). Log
`HahnBanach/BRIDGE-2026-11-29.tsv`. **Part C done (2026-11-30):** `KineticTheory/LinearCauchy/
{WeakSolution,DualityExistence}.lean` (453 lines) + `timeTestFunctions` (PhaseSpace) + compact-support section lemmas
(JointLp): `IsWeakSolution ν Ladj S f₀ f T` (iterated integrals like `IsWeakVlasov`, test class `Iio T`, initial datum,
source, measure ν finite on compacts, **plus an integrability clause** f·P†ψ ∈ L¹ that `IsWeakVlasov` lacks);
`exists_isWeakSolution_of_adjoint_estimate` (backward energy inequality + data bound ⇒ f ∈ L² with ‖f‖ ≤ 2K M), general
form `exists_integral_mul_formalAdjoint_eq`, corollary for f₀ ∈ L², S = 0. Log `HahnBanach/C-2026-11-30.tsv`.
The Hahn–Banach framework (A, B, C, C′, bridge) is complete; only the LinearCMP example stays in `Drafts/` (HB-8).

Scratch: session scratchpad `hahn-banach/DualityExistence.lean` (abstract part, **fully proved**) and
`DualityExistenceKinetic.lean` (time + kinetic layers, statements; the collision adjoint identity
`weakCollision K F g φ = ∫ g · Q*_F φ` proved).
**Catalogue.** Only two AMUXY papers carry out the argument: **JFA 2008 Prop 8.1** (linearized Landau
principal part; adjoint `L²` energy estimate from `ā(μ) ≥ I`; "standard application of HB"; erratum: the
test class should be `[0,T[`, i.e. `ψ(T) = 0`) and **CMP 2011 Thm 4.2** (linear Boltzmann in `H^N_ℓ`;
adjoint taken in the `H^N_ℓ` inner product; extension + Riesz; **paper gap**: uniqueness and the
`L∞H ∩ L²B` regularity it states do not follow from the argument). JFA 2012 Thms 5.2/5.5 and the
hard-potential Thm 3.5 cite it ("as in [9]", "standard"); Gressman–Strain (8.1) says "standard".
**Abstract theory (Toolkit/FunctionalAnalysis):** A1 `‖ℓφ‖ ≤ p(Aφ)` (seminorm) ⇒ `∃ u, u ∘ A = ℓ`,
`‖u‖ ≤ p` (no topology, completeness or density); A2 normed form (any `RCLike`); A3 Hilbert/weak forms;
A4 **Lions' projection lemma** (coercive non-symmetric form; generalizes Lax–Milgram); A5 uniqueness when
adjoint images separate points. **Time layer:** backward Grönwall/energy ⇒ adjoint estimate; sense of the
initial datum (du Bois-Reymond). **Kinetic layer:** test class `C_c^∞` vanishing for `t ≥ T`,
`IsWeakSolution` with a general spatial adjoint, existence in weighted `L²` from an adjoint estimate,
`e^{λt}` conjugation, collision adjoint `Q*_F`. Each AMUXY use is an application whose remaining obligation
is its adjoint estimate (JFA 2008: elementary — proposed pilot; CMP 2011: needs the commutator/coercivity
machinery). **Implosion:** needs a `CollisionAdjoint` structure (adjoint on test functions + duality
identity + weighted bounds) beside `CollisionOperator`; HB gives only `L²` weak solutions — the
implosion's classical-solution hypotheses need a separate regularity upgrade (not in any paper).
Size (batches 1–5): ≈ 2.2k bottom-up (3.3–4.1k calibrated); later: implosion interface ≈ 0.4k, regularity
upgrade 1.5–2.5k. Decisions HB-1…HB-9: namespace; solution space (joint weighted `L²` and Bochner
`L²(0,T;𝓗)`); test class (`C_c^∞`; unify with Vlasov's); general `Ladj`; `x ∈ ℝ^d` and/or torus; phase
space type (`WithLp 2 (Vel d × Vel d)` vs `EuclideanSpace ℝ (Fin 2d)`); `CollisionAdjoint` structure;
pilot JFA 2008 Prop 8.1 (+ its weighted estimate (8.8)?); uniqueness by duality.

### 4c. Q-track order (user, 2026-11-29)

**He's Thm 1.1 first; AMUXY (T2, T1) then fills any range He does not cover.** Defaults applied
(per the standing rules; the user may override): H-2 drop `γ ≤ 2`; H-3 Φ in the homogeneous symbol
class (exact `|z|^γ` as corollary); H-4 check `γ + 2s > −3/2` inside the He batches; H-5 truncated
kernels + limit, separate signed trilinear form; H-6 L²-only bounds for `k = −1`; H-7 per decision 15;
H-9 keep forward support. Batches (one agent at a time): S1 weighted `H^m_ℓ` + order equivalence
(**done 2026-11-29**: `Toolkit/FunctionSpaces/Sobolev/Bessel/Weighted/{Space,Modulation,
OrderEquivalence}.lean` + `HarmonicAnalysis/Fourier/ShortTimeFourier.lean`, 2,274 lines;
`MemWeightedSobolev m ℓ p f := MemSobolev m p (⟨v⟩^ℓ f)`, space `WeightedBesselPotentialSpace`
(complete, Hilbert for p = 2), Schwartz dense, duality pairing `H^m_ℓ × H^{−m}_{−ℓ}`, monotone in m and ℓ;
order equivalence `‖⟨v⟩^ℓ⟨D⟩^m f‖ ≈ ‖⟨D⟩^m⟨v⟩^ℓ f‖` for ALL real m, ℓ (p = 2) via the short-time Fourier
transform (no pseudo-differential calculus); log `Foundation/statements/WEIGHTED-HML-2026-11-29.tsv`. L^p version
not done — needed for the L^∞ well-posedness paper; planned elementary kernel route (Bessel kernel +
Peetre, Mikhlin for 1 < p < ∞)) → K5 + K2 (**done 2026-11-29**: `NonCutoff/{KernelClasses,SignedForm,AngularMoments}.lean`,
1,283 lines; `HasAngularTailBound K s C` (explicit constant; truncations keep the same C),
`IsAngularUpperBoundNearZero`, `IsForwardSupported` (separate class), implications from `IsNonCutoff`;
He (2.9), (2.11), (2.13) moments, `remainderWeight_le`; `signedWeakCollision K Φ` (real Φ) agreeing with
`weakCollision`; assembly lemmas: bounds for all cutoff forward-supported kernels with tail constant C
pass to K; lower bound never used; log `He2018/statements/K2K5-2026-11-29.tsv`; open: dyadic
tsum in Φ, draft still has `vanish` inside the class) → S2, S3, S5 (**done 2026-11-29**, 1,081 lines, all generic Toolkit:
`Bessel/Products/MultiplicationCommutator.lean` — `‖[⟨D⟩^m, φ]f‖_{H^s} ≲ ‖f‖_{H^{s+m−1}}` for ALL real m, s,
dyadic form `≲ 2^{−j}` uniform in j; `Bessel/Weighted/DyadicPartition.lean` — Besov blocks as velocity
partition, `Σ_j 2^{2jℓ}‖θ_j f‖² ≈ ‖⟨v⟩^ℓ f‖²`, `θ_j⟨v⟩^σ` uniform H^s multipliers; `Besov/LittlewoodPaley/Bernstein.lean` — He
(5.1) both directions all p, σ, (5.2) for ∇ and ∇², reality of blocks; log
`He2018/statements/S2S3S5-2026-11-29.tsv`) → S4 (**done 2026-11-29**, 877 lines,
`Bessel/Weighted/DyadicProfile.lean`: He Thm 5.1 `Σ_j 2^{2jℓ}‖θ_j u‖²_{H^m} ≈ ‖u‖²_{H^m_ℓ}` for ALL real
m, ℓ, lower bound by duality for every m, no Lemma 5.3; (2.16) as a corollary; cutoff nonnegativity
(1.33) unused; log `He2018/statements/S4-2026-11-29.tsv`; still open for H1–H8: window form of
Thm 5.1 (~25 lines), L¹ dyadic profile of g, bilinear H^a_{w1} × H^b_{w2} (decision 15), anisotropic
(−Δ_{S²})^{a/2} and Lemmas 5.8/5.10; the Besov regrouping that followed is logged in
`Restructuring/statements/BESOV-REGROUP-2026-11-29.tsv`) → K1 Bobylev (**done 2026-11-29**, 978 lines:
`Equations/Boltzmann/Bobylev/{Basic,Maxwellian,KineticFactor}.lean` + `Toolkit/HarmonicAnalysis/Fourier/
FourierCharacter.lean`; classical Φ ≡ 1 formula (cutoff, f, g ∈ L¹, any d, no forward support;
non-cutoff limit under finite momentum transfer and L¹₂ = Bobylev (13); quadratic d = 3 (5));
He (2.2) for integrable Φ, Grad cutoff, g ∈ L¹, h ∈ L¹ ∩ C with ĥ ∈ L¹, paired with f ∈ L¹ ∩ C,
f̂ ∈ L¹, plus truncation limits; not done: absolutely convergent σ-integral for s < ½, ADVW
Prop. 1 L¹ × L²; log `Foundation/statements/K1-2026-11-29.tsv`) → K3 (**done 2026-11-29**, 824 lines:
`KineticTheory/Equations/Boltzmann/CollisionGeometry/SmulAddNormSmul.lean` (the map `u ↦ a u + b|u|σ`: Jacobian
`a^{d−1}(a + b⟪û,σ⟫)`, explicit inverse, change of variables for any Haar measure) +
`Equations/Boltzmann/CollisionGeometry/SegmentGeometry.lean` (Taylor points via `AffineMap.lineMap`, both parametrizations
(2.6)/(2.12), Jacobian ≥ 2^{−d} on the forward hemisphere uniformly in κ, comparisons, κ-integrated
form); paper slip: (2.8) is the Jacobian of the (2.12) parametrization but is quoted for (2.6)
(harmless, both bounded below); not done: angle comparison θ/2 ≤ θ̃ ≤ θ of (2.9) (~50 lines);
norm-derivative duplicates merged into `Toolkit/Calculus/Differentiation/NormDerivative.lean`;
log `Foundation/statements/K3-2026-11-29.tsv`) → K4 (**done 2026-11-29**, ≈ 710 lines:
`Equations/Boltzmann/CollisionGeometry/FirstOrderTerms.lean` — He (2.7) by the polar exchange `(u, σ) ↦ (|u|σ, û)` (no `v ↦ v′`
change, no forward support, only absolute convergence), first-order Taylor term for any field of
linear maps and any weight; weighted azimuthal identity (2.13) for any `b`, `ψ`;
`NonCutoff/ScaledMomentumTransfer.lean` — He's U-vector `U_r`, `|U_r(z)| ≤ C|z|⁻¹` uniformly in `r`, `z`
under the tail bound only; angle comparison `θ/2 ≤ θ̃ ≤ θ` for every σ (SmulAddNormSmul,
SegmentGeometry); `integral_ite_B_smul_neg_postVelStar_eq` re-proved as a corollary (statement
unchanged); open: last step of (2.9) under the tail bound (He uses the pointwise bound (A2));
**user decision 2026-11-29: keep `HasAngularTailBound` as the only angular hypothesis and prove
(2.9) by the substitution θ̃ ↦ θ (dθ̃/dθ ∈ [a², 1/a] ⊂ [¼, 2] on the forward hemisphere, sin θ̃ ≤ sin θ)**,
no pointwise bound on b — **done 2026-11-29 (K4b, ≈ 430 lines)**:
`HasAngularTailBound.lintegral_sphere_smulAddNormSmulInv_le` (`NonCutoff/SegmentMoments.lean`), constant
`C·2^{1−s}·angularMomentConst d s·M·(R/r)^{2−2s}`, uniform in `w` and `(a, b)`, `0 ≤ b < a`, `a + b = 1`
(both parametrizations; endpoint `b = a` is a κ-null set); Toolkit zonal substitution
`lintegral_toSphere_smulAddNormSmulInv(_le)` (substitution factor ≤ 1, sharper than 2); logs
`Foundation/statements/K4-2026-11-29.tsv`, `Foundation/statements/K4B-2026-11-29.tsv`)
(**Note for H1:** He's Prop 2.1 already exists in `Toolkit/FunctionalInequalities/Elementary.lean` —
`abs_norm_rpow_sub_norm_rpow_le_mul_of_le_one`, `abs_norm_rpow_sub_norm_rpow_le_mul_add_of_one_le` and
scalar forms; reuse.) **H1 first checkpoint:** (2.5) is proved for any positive scale in
`Equations/Boltzmann/NonCutoff/Trilinear/KineticFactor.lean`. The same file proves the Fourier decay
bound for a single smooth annular kinetic profile, integrability of a bounded low-block cutoff
times `|v|^γ` for `γ > -d`, and the pointwise convolution majorant used in Proposition 2.2(ii).
The majorant reuses the Toolkit Proposition 2.1 and includes the second convolution term only
when `2ϖ > 1`. Still open in H1 are (2.10) for the singular low block and the frequency-window
norm estimates of Proposition 2.2(i)–(ii). See `He2018/statements/H1-2026-11-29.tsv`.
**H1 radial-split checkpoint:** the exact power and logarithmic annulus integrals are in
`Toolkit/MeasureTheory/Integrals/RadialIntegrals.lean`. The kinetic-factor file now gives the near
`L² × L¹ → L²` and far `L¹ × L² → L²` convolution estimates with the radial factors explicit.
For the first commutator term, setting the radial power to `γ + 2ϖ - 1` gives the critical
case `γ + 2ϖ = -1/2` in dimension three. Applying these estimates to the actual dyadic window,
the positive-range `L∞` estimate, (2.10), and Proposition 2.2(i) remain open.
**Relocation (2026-11-29, user-approved):** the generic lemmas of `Trilinear/KineticFactor.lean` moved to
`KineticTheory/Equations/Boltzmann/NonCutoff/KineticBlocks/LocalizedPowers.lean`, stated on any finite-dimensional real inner product
space, namespace `PDEResLib`, four names without `kineticPower`; `Trilinear/KineticFactor.lean` was deleted (it
had no collision-specific content). The He-specific statements (Prop 2.2 for the pieces `Φ_k`, (2.10)) go in a
new `NonCutoff/` file when written. Log updated.
**H1 window checkpoint:** weighted kernel scaling is in `ScaledSchwartzKernel.lean`.
`LittlewoodPaley/Blocks.lean` gives the dilated window profile and identifies the two windows that
contain the low block. `Equations/Boltzmann/NonCutoff/KineticBlocks/DyadicKineticFactor.lean` applies the scaling to the
near and far convolution bounds for the window centered at `j + 2`, with scale `N = 2^j`.
The near factor is `N^(-a-γ-d/2)` for displacement power `a` and radial power `γ`.
The far bound has factor `N^(-a)` times the annular L² mass bound.
Remaining in Proposition 2.2(ii): assemble the majorants for the actual low block, extract the
piecewise exponents, handle the low windows in that estimate, and prove the positive-range L∞ split.
Proposition 2.2(i) and singular Fourier decay (2.10) also remain.
**H1 commutator checkpoint:** the ball–annulus split is exact for the supported profile,
since the separating sphere is Haar-null. `LocalizedPowers.lean` bounds the commutator by
the split positive integrals in both branches of Proposition 2.1.
`YoungInequality.lean` identifies these integrals with the norms of positive convolutions
almost everywhere under Young's hypotheses. The remaining assembly is to discharge those
hypotheses for the dyadic kernels and localized profiles, combine the norm estimates,
and state the piecewise frequency exponents and the positive-range L∞ split.
**H1 L² assembly checkpoint:** the actual dyadic windows centered at `j + 2` satisfy the
combined near/far commutator estimate in `NonCutoff/DyadicKineticFactor.lean`. The scalar three
regimes of the annulus factor are in `RadialIntegrals.lean`. The far L∞ convolution bound
and the finite Fourier annular decomposition with its small-ball remainder estimate
are in `LocalizedPowers.lean`. Remaining: close the piecewise L² rates including the boundary
windows, the positive-range L∞ split, the frequency-window estimate in Proposition 2.2(i),
and the frequency-dependent annular summation and derivative estimates of (2.10).
**H1 Fourier checkpoint:** (2.10) is proved for every derivative order and the full range
`γ > -d` in `LocalizedPowers.lean`, with the low kinetic block specialization in
`NonCutoff/DyadicKineticFactor.lean`. The same file identifies the frequency-window commutator
with the physical-space integral for every index, including both low windows.
The inverse Fourier weighted pointwise inequality for Proposition 2.2(i) is in
`FourierDecayTopOrder.lean`. Remaining in H1 is Proposition 2.2(i)–(ii).

**Scope issue in Proposition 2.2(i), printed p. 18.** The high physical-block estimate
as printed fails for a fixed frequency window whose symbol `m` is one near zero.
Such windows occur under the definition of `F̃_p` on p. 12 when the window contains
`F_{-1}`. Let `G = Φ^γ_0`, take a point `v₀ ≠ 0` with `G(v₀) ≠ 0`,
and evaluate at `v = 2^k v₀`. By (2.5) and the change of frequency variable,
`2^{-kγ}(F̃_p Φ^γ_k)(2^k v₀) = 𝓕⁻[m(2^{-k} ·) 𝓕 G](v₀) → G(v₀)`.
The limit follows by dominated convergence because `G` is smooth with compact
annular support and `𝓕 G` is integrable. Hence the weighted supremum is bounded
below by a positive constant times `2^{k(γ+2ϖ)}` for large `k`. Taking
`N = 2` contradicts the printed upper rate `2^{k(γ+3/2-N)}` at fixed `p`.
The annular-window estimate can be stated when the frequency symbol vanishes near
zero. Low-containing windows require a different high physical-block bound.
The separation `l < p - N₀` used in §2.1 alone does not imply that the wider
`3N₀` window avoids the low block.

**H1 estimates for the library windows.** The two conclusions of Proposition 2.2(ii)
hold for every three-block window in `DyadicKineticFactor.lean`, using a finite-window
bound at the lowest two indices. The critical L² estimate has
`N⁻¹ √(1 + log N)` with `N = 2^(j - 2)` for the centered library index `j`.
For `d = 3` the local integrability conditions in the theorem follow from
`γ + 2ϖ > -1` and `0 < ϖ ≤ 1`. The positive regime gives pointwise majorants.
`RegularKineticWindow.lean` gives both rapid-decay estimates of Proposition 2.2(i)
where applicable, with constants uniform in the dyadic indices for fixed cutoffs.
It also gives the physical-scale bound and the rescaled limit for a fixed window
at zero frequency. The printed quantitative Sobolev-norm dependence of the
annular estimate is not part of the current Lean statement. The later argument
must use the physical-scale bound or a separate estimate on the low-containing
windows. The statement log records the relevant declarations.

**H2 and H3 survey numbering.** H2 is the velocity localization (2.1). H3 is
the frequency decomposition (2.3), which connects Bobylev's formula (2.2) to
the frequency blocks and identifies the four interaction terms.

**H3 frequency-localization checkpoint (roughly one quarter of H3).** In the Fourier form (2.2), the kinetic
symbol is evaluated at `η` and `η - ξ⁻`. In the separated `W₁` interaction,
`ξ - η` belongs to the lower input block and
`η - ξ⁻ = ξ⁺ - (ξ - η)`, with `‖ξ⁺‖ ≥ ‖ξ‖/2` on the forward hemisphere.
In `W₄`, the small output frequency gives `‖ξ⁻‖ ≤ ‖ξ‖`.
`Bobylev/FrequencyLocalization.lean` proves that a five-step gap suffices for
He's shell radii, including lower block index `-1`. It verifies that an independently
chosen radial annular cutoff reproduces both evaluations exactly. This keeps the
test-function frequency window unchanged and requires no angular pointwise bound.
The cutoff also equals one at both `ξ` and `cξ` on the incoming shell for
`1/2 ≤ c ≤ 1`, as needed for the cancellation term with `c = cos(θ/2)`.

The same annular cutoff yields the high-block bound
`C (2^k)^(γ-n) (2^p)^(-n)` for physical weights up to order two. Choosing
`n > γ` makes its physical-index majorant summable uniformly in `p ≥ 0`,
including the cases where the test-function window contains frequency zero.
This resolves the missing rapid decay at the level of the localized kinetic factor.
The declarations from this checkpoint are in `He2018/statements/H2-2026-11-29.tsv`,
whose filename preserves the label used when the declarations were added.

**H2 and H3 decomposition checkpoint.**
H2, (2.1), is proved in `NonCutoff/VelocityLocalization.lean`. Both velocity
evaluations lie where the common cutoff is one. The associated three-sector
rectangular partial sums converge to the cutoff collision form. The first
sector groups the low blocks of the first input, and a radial kinetic block
gives the library's signed weak form.

H3, (2.3), is proved in `Bobylev/FrequencyDecomposition.lean`. The four
rectangular sums converge by Bobylev (2.2) and use the independent annular
kinetic symbol in the first and fourth sectors. The file also proves the
low and comparable input regroupings and the signed kinetic-factor version
of the cutoff Bobylev identity. For both H2 and H3 the outer angular limit
is the canonical non-cutoff weak form. These are iterated limits, with the
block cutoff removed at each fixed positive angular cutoff.

The library indices start at zero, so zero represents He's inhomogeneous
block. The selected input/velocity gap is five. Equality at this gap goes
into the corresponding separated sector. This makes the overlapping
conditions as printed in (2.1) disjoint. For (2.3), the comparable-input
window and the output gap of ten follow the four-sector split preceding
the grouped display. In particular, the final small-output sector uses
that split's output gap rather than the changed threshold printed in the
grouped display. No pointwise upper bound or lower bound on the angular
kernel is used. See `He2018/statements/H2-H3-DECOMPOSITION-2026-11-29.tsv`.

**H4 checkpoint (He, Lemma 2.1).**
The cutoff weak form splits into the input difference `D₁` and the product
difference `D₂` in `NonCutoff/SeparatedWeakForm.lean`. For `D₁`, the first-order
term vanishes at fixed partner velocity against a radial displacement
cutoff. In (2.6), the printed factor `1/2` in front of the integral with
weight `1 - t` is a typo. The exact remainder uses `1 - t` with prefactor
one, which follows by integrating the derivative twice and gives the
correct identity for a quadratic. The large-displacement
angular bound after changing to a fixed segment point now complements the
existing small-displacement bound in `NonCutoff/SegmentMoments.lean`.

For `D₂`, the normalized physical dilation becomes a Fourier contraction.
The H3 annular multiplier is one at both evaluations on the incoming shell.
The low kinetic block has a `(1 - c) ⟨ξ⟩^(-(d + γ))` bound for `c ∈ [1/2,1]`.
The high kinetic block has a `(1 - c) L^(γ+d-n) R^(-n)` bound on the
frequency shell of scale `R`, where `L` is the physical scale and `n` is
arbitrary. These are fixed-profile constants. The angular integration and
the weighted Fourier `L²` pairing are formalized. They use the tail bound
and forward support, with the same tail constant available under
truncation. See `He2018/statements/H4-2026-11-29.tsv`.

**H4 physical-space checkpoint (2026-11-30).**
The angular bounds now give weighted velocity integrals uniformly along
the whole segment, including the endpoint `v′`, via Fatou. For kinetic
profiles with bounded `|u|^(2s)|Φ(u)|`, the separated input difference
has the far `L² × L²` bound and the near Hessian `L² × L²` bound at
fixed partner velocity. For the singular low block, translation of the
partner velocity separates the quadratic kinetic-factor integral from
the test norm. The normalized relative angular moment and the
Cauchy–Schwarz pairing are formalized in `SegmentIntegralBounds.lean`
and `RelativeVelocityPairing.lean`.

The real-valued cutoff `D₂` term is identified with a Fourier pairing in
`CancellationPairing.lean`. Integrability of the cutoff gain, loss, and
signed cancellation kernel is proved from the angular tail and the
integrable radial profile. The Fourier representation uses the
Schwartz test product and the Fourier contraction identity. See
`He2018/statements/H4-PHYSICAL-2026-11-30.tsv`.

**H4 and H5 annular checkpoint (2026-11-30).**
The independent annular multiplier in (2.3) now has the low-block estimates
from Proposition 2.2(ii) and (2.10). The weighted `L²` bound includes the
critical logarithm. In dimension three, `γ + 2s > −1` gives dyadic decay
`2^{−(1/2+η)j}` for some `η > 0`. For `γ + 2s > 0`, the same exact
cutoff has the split into `L²` and bounded majorants. The proof uses the
scaled Schwartz kernel in Toolkit and the established Fourier decay.

For the physical low-block `D₂` term, a radial Littlewood–Paley cutoff is
constructed from the smooth step profile. The inverse localized kinetic
symbol is then represented by a continuous, real radial integrable
profile. The incoming frequency shell gives a uniform `L² × L²`
product-difference bound with factor `2^{−(d+γ)j}` before estimating the
Schwartz test product. The completed bound is for the positive angular
truncations. The full `W₁` estimate still needs the block norm estimates
for the test product, the combination with the near and far `D₁`
branches, and the limit.

The angular first-order estimate used for `E₁,₁` in H5 now derives
absolute integrability at positive angular cutoff and applies (2.13)
uniformly in that cutoff. It uses `HasAngularTailBound` and a bounded,
measurable compactly supported displacement profile. The near Hessian,
far displacement and first-order velocity pairings, the separated
Fourier gain, and the final `W₄` assembly remain open. For the exact
Taylor identity (2.12), the integral remainder has coefficient one
when the weight is `1 − κ`. The printed prefactor `1/2` is the
same normalization issue already recorded for (2.6).

H6–H8 remain open. See
`He2018/statements/H4-H5-ANNULAR-2026-11-30.tsv` and
`He2018/H4-H8-REPORT-2026-11-30.md`.

**H4, H5 and H7 assembly checkpoint (2026-11-30).**
The singular low-block D₂ estimate has separate input and test
norms with the Bernstein factor 2^(3ℓ/2). The exact finite-frequency
kinetic profile is Schwartz, which discharges the velocity moment in
the existing signed angular-limit theorem for a fixed interaction.
The near cutoff input difference is identified with its Taylor remainder
after the linear term cancels. The weighted L² pairing controls
that near remainder and the far endpoint difference. The directional Bernstein estimates cover one and two derivatives.
The remaining H4 assembly needs the Hessian operator norm bound for the
low input and the combination with the actual frequency blocks.

For H5, the angularly averaged first-order term now has the singular
velocity bound via Cauchy–Schwarz, Young and Hardy–Littlewood–Sobolev.
It leaves an L⁶ norm of the differentiated test function. The
remaining first-order work includes the dyadic derivative estimate and
insertion into the signed weak form. H6 has no assembled block estimate.
H7 has a finite geometric-gap summation lemma with a constant independent
of the two cutoffs. The kinetic-block and weighted sums remain open.

For H8, (2.16) as printed would imply decay even on a fixed compactly
supported function when w > 0. The library already proves the correct
cutoff bound with 2^(k(-w)₊) in
`Toolkit/FunctionSpaces/Sobolev/Bessel/Weighted/DyadicProfile.lean`
(`exists_norm_sum_dyadicBlock_le`). It yields the final theorem's
velocity moment. See
`He2018/statements/H4-H5-PAIRING-2026-11-30.tsv`.

The full PDEResLib build passed all 5,127 jobs. The 17 added theorems
passed the import audit and use only the standard Lean axioms.

**H4 singular block and H5 first-order checkpoint (2026-11-30).**
He’s Lemma 2.1(4), the singular L² estimate for W₁, is proved for the
actual Littlewood–Paley blocks and the wide test projection in
`Bobylev/SeparatedLowBlocks.lean`. The cutoff weak form splits into
D₁ and D₂. The near D₁ term uses the Hessian Bernstein estimate after
angular cancellation, and the far term uses the displacement bound.
The bounds pass to the fixed-block non-cutoff limit. The remaining
cases of Lemma 2.1 are open.

For He’s Lemma 2.2(3), `Bobylev/SmallOutputFirstOrderBound.lean` proves the
angularly averaged first-order contribution E₁,₁ to W₄ with rate
2^(2sm) · 2^(-(1/2+η)p). The proof closes the singular velocity pairing
with an L⁶ Bernstein estimate for the test gradient. The Hessian and
far-displacement contributions and the full W₄ bounds are open.

For H7, `Bobylev/SeparatedLowBound.lean` places both singular W₁ rates
under a common geometric frequency-gap factor with exponent
min(1/2+η, γ+3) > 0. This includes zero Sobolev order on either side
of the split. H6 and the full kinetic-block and weighted summations
in H7–H8 are open. The block proofs use the Schwartz core and retain
the angular tail bound and the existing forward-support convention.
The full PDEResLib build passed all 5,133 jobs. The 15 public theorems
use only the standard Lean axioms. The new declarations are recorded in
`He2018/statements/H4-H5-BLOCK-2026-11-30.tsv`.

**H4 complete (2026-11-30).**
He’s Lemma 2.1 now has all four low kinetic-block cases and the high
physical-block estimate on the actual separated frequency projections.
The statements use the signed physical form, the localized symbol from
(2.3), and the fixed-block non-cutoff limit. The high-block theorem
uses physical index `k + 1` for He’s index `k ≥ 0`. Its two physical
scale exponents are at most He’s common exponent for scales at least
one. The rapid-decay constants may depend on the fixed cutoff profiles.

The Maxwell case and the positive-power L¹ case share the bounded-weight
input estimate and the cancellation pairing. In the positive-power
range the near commutator majorant also has an L∞ bound, which gives the
weighted supremum estimate with exponent `min(γ + 2s, 1)`. The L^(3/2)
case follows from the singular L² bound by Bernstein on the incoming
block. The two singular L² rates also imply the common gap form in
the second line of Lemma 2.1(4). The proofs retain the integrated angular
tail bound, forward support, and the real Schwartz core. The declarations
are in `He2018/statements/H4-FINISHING-2026-11-30.tsv`.
The full library build passed all 5,139 jobs. The 23 new public theorems
use only the standard Lean axioms, and the import audit passed.

**H5 singular block checkpoint (2026-11-30).**
He’s Lemma 2.2(3) is proved in `Bobylev/SmallOutputLowBound.lean` on the
actual W₄ projections. The low block acts on the test function, and
the wide projection acts on the second input. The cutoff decomposition
combines the averaged first-order term with the near Hessian remainder
and the far endpoint difference. A common segment estimate serves the
two Taylor expansion directions used in H4 and H5. The fixed-block
angular limit gives the non-cutoff estimate with rate
`2^(2sm) · 2^(-(1/2+η)p)` under `γ + 2s > -1`.

The bounded-profile first-order cutoff estimate with an L¹ partner is
proved in `NonCutoff/FirstOrderCutoffBound.lean`. Choosing the
inverse-speed splitting radius `2^(-m)` gives a near L² kernel of size
`O(2^(-m/2))` and a far kernel bounded by `2^m`. They pair with the
derivative in L∞ and L², respectively. The dyadic Bernstein step,
bounded-profile remainders, and final Maxwell, positive-power, and high
kinetic-block estimates remain open. See
`He2018/statements/H5-SINGULAR-2026-11-30.tsv`.
The full PDEResLib build passed all 5,142 jobs. The 11 new public
declarations use only the standard Lean axioms, and the import audit passed.

**H5 complete (2026-11-30).**
`Bobylev/SmallOutputBoundedBlocks.lean` supplies the Maxwell and
positive-power low kinetic blocks and the high physical blocks in
He’s Lemma 2.2. Together with the singular L² case they cover all the
W₄ bounds. The common L¹ proof uses the weighted supremum of the
localized kinetic factor. Bernstein at radius `2^m` gives the
gradient orders `2^m` in L² and `2^(5m/2)` in L∞. Splitting the
inverse-speed kernel at `2^(-m)` makes both first-order pairings cost
`2^(2m)` before the angular factor. The near and far remainders use
the same angular minimum weight as the H4 segment estimates. The
fixed-block angular limit removes the cutoff.

The positive-power low block has rate `2^(2sm) · 2^(-ηp)` with
`η = min(γ + 2s, 1)`. For fixed cutoffs, the Maxwell block has rate
`2^(2sm) · 2^(-np)`, and the high physical block has the additional
factor `2^((γ-n)k)` for arbitrary decay order `n`. The sharp
displacement indicator is an internal split. The estimates retain
the angular tail bound, forward support, and the real Schwartz core.
See `He2018/statements/H5-FINISHING-2026-11-30.tsv`.
The full PDEResLib build passed all 5,145 jobs. The nine new public
theorems use only the standard Lean axioms, and the import audit passed.

**H6 complete (2026-11-30).**
`Bobylev/ComparableBlocks.lean` proves both W₂ and W₃ bounds in He’s
Lemma 2.3 on the frequency projections of (2.3). The high physical
block has coefficient `2^((γ+2s)k)` at He’s index k ≥ 0. The low
physical block uses L¹ for γ + 2s > 0 and L² for γ + 2s ≤ 0. The
underlying L¹ estimate also applies at equality. The low L² proof uses
the existing velocity pairing and the local square integrability of
the weighted kinetic block, valid for γ + 2s > −3/2.

The cutoff limit follows from an integrable kinetic moment of the
unmodified physical block. This includes the locally singular low
block. The analytic estimates reuse the H5 first-order and test
remainder bounds with the integrable angular tail, forward support,
and the real Schwartz core. The block estimates here follow the
three-dimensional statement in He. The full PDEResLib build passed
all 5,147 jobs. See `He2018/statements/H6-2026-11-30.tsv`.

H7 assembles the unweighted frequency and kinetic-block estimates.
H8 handles the weighted velocity summation, followed by S6 and
AMUXY T2/T1 for the remaining Q estimates.


**H7 and H8 complete on the real Schwartz core (2026-11-30).**
The finite rectangular frequency decomposition in (2.3) is identified
with the four grouped signed weak forms after taking the angular
cutoff limit. The frequency summation gives (2.14) for all high kinetic
blocks and for the Maxwellian low block, with arbitrary real orders
summing to \(2s\). It gives (2.15) for the general low block with
nonnegative orders and an \(L^1+L^2\) first input. The printed exponent
\(b_2\) in (2.14) is \(b_1\), as in the preceding estimates, with
\(a_1+b_1=2s\).

The signed velocity decomposition in (2.1) converges to the original
cancellation-form weak collision integral on Schwartz data. The separated
regimes use weighted square sums of fixed velocity annuli. The comparable
regime uses the low-cutoff bound (2.16) and the weighted \(L^1\) profile.
This yields both public bounds in
`Equations/Boltzmann/NonCutoff/TrilinearEstimates/SharpUpperBound.lean` for
(1.24)–(1.27). The proofs choose the smooth cutoffs internally.
The kernel assumptions are the integrated angular tail, forward support,
and the kinetic power on nonnegative radii. The proof also allows
\(\gamma>2\). No earlier files were moved.

For \(\beta=\gamma+2s\) and \(u_3=\beta+(-w_1)_++(-w_2)_+\), the
first-input weights are as follows.

| Range | \(L^1\) weight exponent | \(L^2\) weight exponent |
|---|---|---|
| \(\beta>0\) | \(u_3\) | \(0\) |
| \(\beta=0\) | \(\max(u_3,\delta)\) for \(\delta>0\) | \(0\) |
| \(-1<\beta<0\) | \(\max(u_3,-\beta)\) | \(-\beta\) |
| Maxwell molecules (1.27) | \(u_3\) | — |

The H7–H8 library build passed all 5,170 jobs. All 86 new public declarations
use only the standard Lean axioms. See `He2018/statements/H7-H8-2026-11-30.tsv`.

**S6 complete (2026-11-30).**
`Equations/Boltzmann/NonCutoff/TrilinearEstimates/Extension.lean` proves the continuous
extensions of (1.24)–(1.26) and the Maxwellian estimate (1.27) with the same
bound constant as the Schwartz estimate. The output is a continuous functional
on the real weighted Sobolev test space. On real Schwartz inputs it evaluates
to the original weak collision pairing.

The general first-input space is the pair of weighted Lebesgue classes of a
single real function, equipped with the sum norm. The simultaneous density
proof uses the same smooth compactly supported approximant for both norms
at each tolerance. The Maxwellian first input is represented by its weighted \(L^1\) class.
The two Sobolev inputs are the real subspaces of the existing weighted Bessel
potential spaces. The generic dense extension theorem preserves the bound and
determines the operator uniquely from the three dense Schwartz embeddings.

The full library build passed all 5,175 jobs. The 24 new public declarations
use only the standard Lean axioms. See
`He2018/statements/S6-2026-11-30.tsv`.


**Weighted T2 complete (2026-11-30).**
For `−3/2 < γ + 2s < 0`, `γ > −3`, and `m ∈ [s−1, s]`, the full pairing satisfies

\[
 |(Q(f,g),h)| \lesssim
   (\|f\|_{L^1_{\ell^+}}+\|f\|_{L^2})
   \|g\|_{H^{s+m}_{\ell^+}}\|h\|_{H^{s-m}_{-\ell}}.
\]

This includes the residual interval `−3/2 < γ+2s ≤ −1`. The approved
second-input weight `max(ℓ, (ℓ+γ+2s)⁺)` equals `ℓ⁺` here.
The estimate uses the order `s+m` at the Sobolev endpoint, including
negative values. The proof requires no `ε` at any weight. The Schwartz
estimate is in `TrilinearEstimates/SoftPotentials.lean` and its continuous
extension is in `TrilinearEstimates/Extension.lean`.

The proof sums both kinetic parts using He's velocity localization.
Write `β = γ+2s` and take the two Sobolev weights `w₁ = ℓ⁺` and
`w₂ = −ℓ`. When the kinetic and first-input velocity scales are separated,
the two Sobolev profiles occupy the same annulus. Their weight sum is
nonnegative and dominates the kinetic exponent. The sum of the kinetic
rates at scales below the first-input velocity is uniformly bounded since
`β < 0`. At comparable scales the effective weight is
`β + (−w₁)⁺ + (−w₂)⁺ ≤ ℓ⁺`, so the first-input `L¹_{ℓ⁺}` profile
absorbs it. Only the zero kinetic block uses the first-input `L²` norm.
The separated sum for that block needs `L²` weight
`(−w₁−w₂)⁺ = 0`, and its comparable sum involves only finitely many
first-input scales.

The low kinetic block has the full `s+m` order even at `s < 1/2`.
In its small-output regime the proof uses an angular tail of order
`1/2` with annular decay exponent `R > 1−2s`. This leaves a positive
summation margin at `m = s−1`. The velocity localization argument
applies this low-block estimate directly, bypassing the use of T1 and
the separate weight commutator in the paper's proof. See
`AMUXY2012/T2-2026-11-30.tsv`.

The full library build passed all 5,178 jobs. The seven new public declarations
use only the standard Lean axioms.


**T3 pilot (2026-11-30).**
AMUXY JFA 2012 Theorem 1.2 estimates the Maxwellian-conjugated operator
`Γ(f,g) = μ⁻¹ᐟ² Q(√μ f, √μ g)` using the two squares of the non-isotropic
norm on p. 919. Its parameter range is `0 < s < 1` and
`γ > max(−3, −3/2−2s)`. Proposition 3.4 drops the minimum term
when `γ > −3/2` and `γ ≥ −3s`.

`TrilinearEstimates/Perturbation.lean` defines the non-isotropic energy
and the symmetric pairing. Pre/post exchange and simultaneous particle-label
exchange prove the gain-minus-loss identity, the Cauchy–Schwarz reduction
in (3.2), and the two quadratic difference bounds that follow (3.2).
The cutoff agreement holds under absolute gain and loss integrability.
The angular-truncation limit holds when the two differences have an integrable
product, in particular under the proved finite-energy criterion.

The analytic estimates for Proposition 3.4 start with the Gaussian
redistribution in (3.3) and the non-isotropic norm comparisons from §2.
The proof in §3.3 then splits the Maxwellian factor (Lemma 3.6), estimates
the regularized part by weighted collision differences, and treats the
remaining singular part by Fourier analysis to reach the whole range of
Theorem 1.2. The final extension from the Schwartz core to the norm spaces
in the statement remains open. See
`AMUXY2012/T3-PILOT-2026-11-30.tsv`.

The full library build passed all 5,179 jobs. The 14 declarations use only
the standard Lean axioms.


**T3 Gaussian redistribution and decomposition (2026-11-30).**
`GaussianRedistribution.lean` proves the Cauchy–Schwarz redistribution of
p. 955 with an arbitrary positive radial multiplier. Taking the ratio of
the regularized kinetic factor to the original one produces
`⟨r⟩^γ` on the input side and `r^(2γ)/⟨r⟩^γ` on the test side away from
the diagonal. This establishes the split before the energy comparison in
(3.3). That comparison is still needed for the shorter proof when
`γ > −3/2`.

`GaussianDecomposition.lean` gives the quartic instance of Lemma 3.6.
The quartic factor gains four powers of the relative speed. Each
remaining monomial has equal Maxwellian powers on the two inputs and
a positive extra power on the test. Under absolute gain and loss
integrability, the cutoff identity (3.5) rewrites those terms as
ordinary weak collision pairings. This split works throughout the
parameter range of Theorem 1.2. The analytic bounds for the quartic
term and the remainder are Propositions 3.7 and 3.8, respectively.
The norm comparisons and the estimates used in those propositions,
followed by the function-space extension, remain to be formalized.
See `AMUXY2012/T3-GAUSSIAN-2026-11-30.tsv`.

The full library build passed 5,181 jobs. All 16 declarations use only
the standard Lean axioms.


**T3 upper Maxwellian-difference energy bound (2026-11-30).**
`KineticTheory/Equations/Boltzmann/NonCutoff/NonIsotropicNorm/Maxwellian/PowerGaussian.lean` proves the upper
Gaussian convolution bound of Lemma 2.5 in arbitrary finite dimension,
allowing arbitrary polynomial exponents and the full locally integrable
radial power. `TrilinearEstimates/NonIsotropicEnergyBounds.lean` proves
Lemma 2.6, the bound `J₂(g) ≲ ‖g‖²_{L²_{s+γ/2}}`, using only the
angular upper tail bound and forward support. Its kinetic integrability
condition is `γ+2s > −d`. The post-collisional estimate reuses the
collision-segment moment bound at its endpoint. The endpoint profile
uses extended nonnegative powers to give a continuous test even
when `γ+2s < 0`.

See `AMUXY2012/T3-GAUSSIAN-ENERGY-2026-11-30.tsv`.

The full library build passed 5,183 jobs. The six new public theorems
use only the standard Lean axioms.

**T3 lower Maxwellian-difference energy bound (2026-11-30).**
`TrilinearEstimates/NonIsotropicEnergyLower.lean` proves Lemma 2.8.
For large background velocities the proof uses a band of angles
comparable to the inverse relative speed. For bounded background
velocities it uses a fixed angular band and a ball of incoming
velocities on which the Maxwellians differ by a uniform positive
amount. The two bounds give `‖g‖²_{L²_{s+γ/2}} ≲ J₂(g)` for the
original kinetic power, and hence the same lower bound for the full
non-isotropic energy. The upper and lower estimates reuse a common
Tonelli identity for `J₂`. See
`AMUXY2012/T3-LOWER-ENERGY-2026-11-30.tsv`.

The energy comparisons feed into (3.3), Proposition 3.7 and the
bounds for the Gaussian-weighted `Q` terms in Proposition 3.8.

**T3 first-energy comparison (2026-11-30).**
`TrilinearEstimates/CollisionDifferenceEnergy.lean` defines the first
collision energy `J₁` and proves the radial comparisons used for
Proposition 2.10. For `γ ≤ 0`, regularizing the radial factor decreases
the energy. For `0 ≤ γ` it increases it. At relative speeds at least
one, the two localized energies are comparable in both directions
with the explicit factor `2^(|γ|/2)`. These comparisons hold for any
measurable angular factor.

`KineticTheory/Equations/Boltzmann/NonCutoff/NonIsotropicNorm/Maxwellian/PowerGaussian.lean` supplies the
lower bound in Lemma 2.5 and compares the full-plane Gaussian averages
in Proposition 2.10 uniformly over planes of a given dimension. The
comparison uses exponent pairs `(1+2s+γ, 0)` and `(1+2s, γ)`
on two-dimensional planes. See
`AMUXY2012/T3-COLLISION-ENERGY-2026-11-30.tsv`.

**T3 Carleman representation (2026-11-30).**
`Equations/Boltzmann/CollisionGeometry/CarlemanRepresentation.lean` proves the change of measure for
arbitrary measurable nonnegative tests and measurable collision kernels
in dimension `d ≥ 2`. The increment is written `h = t e`, with
`t > 0` and `‖e‖ = 1`. The transverse displacement `y = v⋆ − v′`
is integrated against volume on `eᗮ`. Relative to `de dt dy` the
Jacobian is `2^(d−1) (t / ‖t e + y‖)^(d−2)`. The forward hemisphere
corresponds to `t ≤ ‖y‖`.

`KineticTheory/Equations/Boltzmann/CollisionGeometry/SphereSlicing.lean` provides the full angular
integration formula around a unit axis and the surface Jacobian of
the reflection used in the change of variables.
`TrilinearEstimates/CollisionDifferenceEnergy.lean` applies the
change of measure to `J₁`. See
`AMUXY2012/T3-CARLEMAN-2026-11-30.tsv`.

**T3 discarded-plane estimates (2026-11-30).**
`TrilinearEstimates/DiscardedPlaneEnergy.lean` treats (2.5) and (2.6)
using one estimate for powers `(α, β)` of `‖y‖` and `⟨y⟩`.
The Gaussian width is arbitrary and the constants are uniform in
the measurable input. The longitudinal integral is bounded before
the angular average. The angular proof splits at half the axial
coordinate range and controls the endpoints with an integrable
power when the transverse exponent is negative. See
`AMUXY2012/T3-DISCARDED-PLANE-2026-11-30.tsv`.

**T3 grazing-angle comparison for Proposition 2.10 (2026-11-30).**
`CarlemanDensity.lean` derives the local angular bounds from the
asymptotic in (1.2) and compares the exact Carleman density with the
model plane density on the cone `‖y‖ ≥ L t` associated with the angular
cutoff. The discarded-plane estimate applies to the complementary
radius `L t` with a finite constant for each cutoff. Pre/post exchange
places the Maxwellian in `J₁` at `v+y`.

`CarlemanPlaneEnergy.lean` compares the full-plane model weights and
bounds the loss from imposing the cone by weighted squared `L²`.
`LocalizedCarlemanEnergy.lean` assembles the two-sided comparison of
`J₁` plus the weighted squared `L²` norm for kernels localized below
the angular cutoff. See
`AMUXY2012/T3-GRAZING-2026-11-30.tsv`.

**T3 kinetic regularization, Proposition 2.10 (2026-11-30).**
`AngularTailEnergy.lean` controls the part above the cutoff by the
weighted squared `L²` norm. It uses the order-zero angular tail bound,
the forward segment change of variables, and Gaussian convolution.
`KineticRegularization.lean` splits the energy exactly across the
cutoff and assembles the two-sided comparison for the full kernels.
The final statement uses the angular asymptotic in (1.2), finite angular
mass away from zero, and the kinetic power identity at positive
relative speeds. It holds for measurable inputs with a uniform
constant, including the extended nonnegative energies.
See `AMUXY2012/T3-PROP-2-10-2026-11-30.tsv`.

**T3 full energy comparison, Proposition 2.3 (2026-11-30).**
`RegularizedNonIsotropicEnergy.lean` proves the two-sided comparison of
the full squared non-isotropic energies. For the regularized Maxwellian
difference, the upper estimate uses Lemma 2.6 at the powers `γ` and
`min γ 0`. The lower estimate reuses the velocity bands of Lemma 2.7,
where the relative speed is at least one. Proposition 2.10 then compares
the first energy terms with their common weighted squared `L²` term.
The full comparison holds for measurable inputs and only prescribes
the kinetic factor at positive relative speeds. The proof makes finite
angular mass away from grazing explicit. Equation (1.2) states the
near-zero asymptotic, and the proof of Proposition 2.10 uses a power
comparison across the forward angles. In Lean, a cutoff reduces this to
the comparison near zero and finite mass in the remaining angles.
See `AMUXY2012/T3-REGULARIZED-ENERGY-2026-11-30.tsv`.
The full library build passed 5,197 jobs. The comparison and its energy
bounds use only the standard Lean axioms.

**T3 test-side Gaussian redistribution for Theorem 1.2 (2026-11-30).**
The proof of Proposition 3.4 uses (3.3) on the test side and uses
Proposition 2.4 later on the input side. The test energy after
Cauchy–Schwarz is bounded by `2 J₁ + 3 J₂` at the Gaussian background
`√μ`, with kinetic factor `r^(2γ) ⟨r⟩^(-γ)`. This splitting is valid
for any `γ`. The angular cutoff comparison now handles this mixed
profile and bounds its first difference energy at the standard
Maxwellian width for `2γ > -3`. For the actual redistributed test
estimate, the mixed-profile bounds at background `√μ` and the
comparison to the standard Maxwellian energy remain to be established.
The singular branch in §3.3 also remains. See
`AMUXY2012/T3-REDISTRIBUTED-TEST-2026-11-30.tsv`.
The full library build passed 5,197 jobs.

**T3 Gaussian localization for Theorem 1.2.**
The first collision energy accepts a measurable velocity background and
has the corresponding exact pre/post Carleman identity. For any fixed
positive Gaussian width, the grazing and finite-mass estimates compare
two radial profiles of the same total exponent, up to the weighted
squared `L²` term. The comparison applies at a common width. The
second collision difference has a weighted `L²` upper bound for any
positive power of the Maxwellian.

Multiplying an input by a positive Maxwellian power is bounded in the
squared non-isotropic energy. The product rule produces a remainder
with a bounded square displacement. Exchanging the particle labels
reduces it to the pre-collisional angular bound and Gaussian
convolution. The existing lower bound absorbs the weighted `L²`
remainder. This supplies the Gaussian multiplication used after (3.6).
The comparison between different Gaussian widths and the weighted
change of kinetic exponent remain open. The next dependency is the
product-difference estimate used in Lemma 2.17 and Corollary 2.18.
See `AMUXY2012/T3-GAUSSIAN-LOCALIZATION-2026-11-30.tsv`.
The full library build passed 5,197 jobs.

**T3 kinetic exponent and velocity weight.**
For the regularized kinetic profile at exponent `β`, the first
energy of `⟨v⟩^a g` is controlled by the first energy of `g` at
exponent `β + 2a` plus weighted squared `L²`. The controlling first
energy uses a Gaussian width parameter `ρ/2` in place of `ρ`.
Exchanging exponents and negating `a` gives the reverse transfer with
the corresponding width change. The error from the bracket difference
loses one power of the incoming velocity, so the full angular second
moment suffices. Gaussian convolution bounds the remaining factor.
Equation (2.20), the comparison between different Gaussian widths
at Maxwell kinetic exponent, is still needed to complete the
weight transfer at a fixed width. See
`AMUXY2012/T3-KINETIC-WEIGHT-2026-11-30.tsv`.
The full library build passed 5,198 jobs.

**T3 Fourier estimates for the Gaussian-width comparison.**
The Maxwellian Bobylev formula now applies to a Fourier-invertible
test. The difference of two centered unit-mass Maxwellians has zero
mass and a Fourier transform bounded by a constant times
`min (‖ξ‖²) 1`. The angular estimates yield a bound for its weak
pairing by the squared `H^s` frequency norm, uniform in the
angular cutoff. The signed difference-square identity and the
mass-zero cancellation of the square-test term are available with
explicit integrability hypotheses. The positive Fourier quadratic
form in (2.21) is uniformly comparable pointwise across two Gaussian
temperatures. To derive (2.20) this way, the exact cutoff energy
identity must be assembled, then the cutoff must be removed.
The general product-difference estimate of Lemma 2.17 remains open.
See `AMUXY2012/T3-WIDTH-COMPARISON-2026-11-30.tsv`.

**T3 Step 1 complete on the Schwartz core (2026-12-01).**
The exact angular-cutoff identity (2.21) follows by matching both
diagonal terms with Plancherel and the cross term with tested
Bobylev. The positive frequency forms are uniformly comparable
across temperatures. The comparison survives removal of the
cutoff by Fatou, giving (2.20) without a weighted `L²` remainder.
Using this comparison at Maxwell kinetic exponent removes the
width change in the bracket-weight transfer. Proposition 2.3 and
the existing `J₂` bounds yield both directions of Proposition 2.4
on Schwartz inputs. The general product-difference estimate in
Lemma 2.17 remains Step 2 and is still needed in §3.3.
The full library build passed all 5,200 jobs. The public statements
use only the standard Lean axioms.
See `AMUXY2012/T3-STEP-1-2026-12-01.tsv`.


**T3 Steps 2–6 and Theorem 1.2.**
`TrilinearEstimates/MaxwellianBackground.lean` proves Lemma 2.17 and
Corollary 2.18 on the Fourier-invertible test class used in the input
estimate. The proof uses a cutoff Fourier identity for a normalized
nonnegative background. The angular phase remainder uses the paper's
`L²_s` moment of the background. The first collision energy controls high
Fourier frequencies and the second part of the non-isotropic energy
absorbs the low-frequency `L²` remainder.

`GaussianInputEnergy.lean` and `RegularizedInputEstimate.lean` bound the
three regularized input terms from §3.2. `QuarticGaussianPairing.lean`
proves the absolute integral estimate for each quartic monomial of
Lemma 3.6. For Proposition 3.8, `LocalizedKineticEstimate.lean` reuses the
low kinetic block estimates at Sobolev order `s` on each of the last two
inputs. `RegularKineticEstimate.lean` treats the complementary velocity
region by kinetic comparison, then combines the two bounds.
`PerturbativeTrilinear.lean` sums the six quartic monomials and four
Gaussian-localized Q terms. The angular truncations converge on the
finite-energy real Schwartz core and obey the three input norm terms
of Theorem 1.2.

`EnergyVelocityCutoff.lean` proves compact support approximation in the
non-isotropic energy. `CompactSupportEnergy.lean` compares that energy
to the ordinary fractional Sobolev norm on functions supported in a
fixed ball. It uses the full-plane Carleman weight for small increments
and a squared L² estimate for the tail of the polar difference
integral. Compactly supported mollification and a diagonal argument
give Schwartz density in `EnergyDensity.lean`.

`PerturbativeExtension.lean` proves the unique continuous extension to
measurable finite-energy inputs for which the minimum term on the
right-hand side is finite. The estimate uses `0 < s < 1` and
`γ > max(−3, −3/2 − 2s)`, with the three terms in the paper's norms.
The exported theorem
`exists_energyPerturbationPairing_and_enorm_le_of_kineticPower`
specifies the power for positive relative speeds. The formal kernel
hypotheses explicitly require finite angular mass away from grazing,
the integrability used by the cutoff argument in addition to the
local asymptotic. The pairing is the angular-cutoff limit on Schwartz
triples and its unique continuous extension along Schwartz
approximations for finite-energy triples.

The full `lake build PDEResLib` passed all 5,215 jobs. The axiom audit
covered 91 public declarations, including the exported theorem. It
found only `propext`, `Classical.choice`, and `Quot.sound`.

See `AMUXY2012/T3-STEP-2.tsv` and
`AMUXY2012/T3-GAUSSIAN-BRANCHES.tsv`.

**G4 for [11].** The one-step abstract spectral and semigroup enlargement
used in Theorem 4.4 and Corollary 4.2 is in Toolkit. The scope and the
hypotheses for the Boltzmann specialization are recorded in
`Foundation/G4-ENLARGEMENT.md`. See `Foundation/statements/G4.tsv`.
Toolkit also contains the smooth-symbol Cordes estimate for §5 in
dimension three. See `Foundation/G4-CORDES.md` for the theorem and the
remaining symbol verification after (5.57).


**Folder plan (user decision 2026-11-30):** new folders `Equations/Boltzmann/NonCutoff/{BobylevFormula,TrilinearEstimates,
CancellationLemma}/` and `Equations/Boltzmann/Papers/He2018/` are created (README placeholders only). **No files move until
H4–H8 are finished**; then sort: Bobylev files → `BobylevFormula/`, cancellation-lemma files → `CancellationLemma/`,
He's Theorem 1.1 statement (and later AMUXY T2/T1) → `TrilinearEstimates/`, He-proof-specific machinery →
`Papers/He2018/`.

## 5. Batch order

1. F0 sphere toolkit; F1 geometry (running, no decisions needed).
2. F2 kernel classes, F3 weak form + truncation theorem (after D2).
3. Topic 1: Bobylev (after F3); cancellation lemma (after F0–F1, parallel to F3).
4. SG1: Landau coercivity → discharge `hguo` (independent of Boltzmann; can start any time).
5. Topic 3 T1 (weighted `H^m_ℓ`, commutators, symbol class), then T2.
6. Topic 2 Boltzmann (S-compact base, Baranger–Mouhot, Mouhot Thm 1.1, AMUXY Thm 1.1/Prop 2.2).
7. Topic 3 T3 (triple norm, Carleman) and Gressman–Strain, together.

## 6. Points to check visually in the PDFs (text extraction lost glyphs)

ADVW (8) (asymptotic `~` vs two-sided) and Remark 6; Bobylev 1975 (4), (5), (13); MS (1.5)
(`sin(θ/2)` vs `(sin θ)/2`); GS (1.3), (1.8); Mouhot (1.4), p. 24 constants; BM (1.5), (1.8);
AMUXY JFA (1.2).

## 7. Decisions for the user

Foundation:
1. **D2 — APPROVED 2026-11-29:** non-cutoff operator in cancellation form (φ ∈ W^{2,∞}, kernel needs
   only finite momentum transfer) + theorems: (a) limit of angular truncations `b·1_{θ>ε}`,
   (b) equals the naive form / `Cutoff.collision` under Grad's cutoff, (c) conservation.
2. Drift localized at `|v′−v| ≤ 1` — **APPROVED 2026-11-29.**
3. Naming — **APPROVED 2026-11-29:** `weakCollision` becomes the cancellation form; the naive form
   moves to `Cutoff`.
4. Complex-valued (`E`-valued) test functions — **APPROVED 2026-11-29.**
5. Kernel classes — **APPROVED 2026-11-29:** each result assumes only the kernel bound its proof
   needs — most likely only bounds for θ near 0 — and then uses that weaker class. Classes are added
   when a batch first needs them (e.g. `HasFiniteMomentumTransfer` (done), `HasAngularTailBound`, an
   upper bound on `(0, θ₀]`, a two-sided near-zero bound for coercivity), with implication theorems;
   `IsNonCutoff` (= GS (1.3)) is kept for results whose proof needs the global bound.
   **User guidance 2026-11-29: weaken as far as each proof allows.** The singularity matters only as
   θ → 0: upper-bound estimates (T1, He, T2, T3) assume only `sin θ·b(cos θ) ≤ C θ^{−1−2s}` on some
   `(0, θ₀]` plus what the proof needs on `[θ₀, π/2]` (expected: integrability); the lower bound only
   where used (coercivity). He's (A2) (two-sided on all of `[0, π/2]`) is to be weakened accordingly
   if his proof of Thm 1.1 allows; also check whether `γ ≤ 2` is needed.
6. Dimension — **APPROVED 2026-11-29:** `d = 3` for the theorems that the papers state in `d = 3`
   (AMUXY, He); the foundation and definitions stay general in `d` where they already are.
7. Kinetic Sobolev spaces — **APPROVED 2026-11-29:** `H^m_ℓ = {f ∈ 𝓢′ : ⟨v⟩^ℓ f ∈ H^m}` exactly as in
   AMUXY/He, on top of Mathlib's `MemSobolev` (all real `m, ℓ`), norm `‖⟨D⟩^m(⟨v⟩^ℓ f)‖_{L²}`; the canonical
   kinetic weighted space. Prove the equivalence of the two orders, `‖⟨v⟩^ℓ⟨D⟩^m f‖ ≈ ‖⟨D⟩^m⟨v⟩^ℓ f‖`.
   Bridge to the Kufner-type `WeightedWkpSpace` only when an application needs it.
8. Carleman representation and the two-particle weak form owned by the foundation.

Topic 1: 9. optional pieces — `L¹ × L²` Bobylev (ADVW Prop. 1), exact `s < 1/2` version,
quadratic Bobylev 1975 (5) as a corollary, ADVW's bound `|S| ≤ C(Λ + |z|Λ′)`.

Topic 2:
10. Base gap by S-compact (recommended) or S-explicit.
11. Additional references: Guo 2002 (CMP), Grad 1963 or Cercignani–Illner–Pulvirenti Ch. 7,
    Cercignani 1988 Ch. III (null spaces), Degond–Lemou 1997, Bobylev 1988.
12. `γ > 1`: state B1/B2 only for `γ ≤ 1` (faithful) or prove an extension; Landau `γ ∈ (√3, 2]`:
    accept our own check of the integration-by-parts step.
13. Order: SG1 (discharge `hguo`) first?

Topic 3:
14. Symbol-class form of T1 — **APPROVED 2026-11-29**: state and prove T1 for every kinetic factor
    `Φ` with `Φ(|·|)` smooth and `|∂^α Φ| ≤ C_α ⟨z⟩^{γ−|α|}` (`IsSmoothKineticOfOrder`); the paper's
    `⟨z⟩^γ` version and the far part `|z|^γ(1−φ)` used by the later papers are corollaries. If a proof
    step needs more than the symbol bounds, add exactly that property and report it.
15. Function classes — **DECIDED 2026-11-29 (final wording): mainly the spaces named in the final
    inequality.** Each estimate is stated for all `f, g, h` in the spaces whose norms appear on its
    right-hand side. Where the pairing `(Q(f,g),h)` is not directly defined on those spaces (e.g.
    `m + s < 0`, `g` a distribution), it is the continuous extension from a dense class where it is,
    with a consistency theorem (extension = directly defined pairing wherever both make sense). Any
    hypothesis beyond these spaces is an exception: only if unavoidable, justified by the proof step
    that needs it, logged, and reported to the user.
16. T2 with the proven weight — **APPROVED 2026-11-29**: `g`-weight `max(ℓ, (ℓ+γ+2s)⁺)`, which lies
    between the paper's `(ℓ+γ+2s)⁺` and `ℓ⁺ + (γ+2s)⁺`; a larger weight is still a valid (weaker) upper
    bound since `‖g‖_{H^m_w} ≲ ‖g‖_{H^m_{w′}}` for `w ≤ w′`. Add the `ℓ⁺ + (γ+2s)⁺` version as a corollary.
    Kyoto 2012 Prop 3.8 — **DECIDED 2026-11-29: include it with `+ ‖f‖_{L²}` added.** Then it should be a
    corollary of T2 with `ℓ′ = −ℓ`, `m = r − s` (f-weight `γ+2s`, g-weight `γ+2s−ℓ`, `r ∈ [2s−1, 2s]`), except
    at the bottom of the `r`-range where the ARMA 2011 estimate uses `g ∈ H^{max(r,(2s−1+ε)⁺)}` (`r < 0` for `s ≤ 1/2`; `r = 2s−1`
    for `s > 1/2`): there either the ARMA 2011 proof covers it, or the extra regularity is a logged,
    reported, proof-forced hypothesis (decision 15). To be checked against the printed statements.
17. Scope of the optional estimates (ARMA 2010 Cor 2.5, KRM Prop 2.4, JFA Prop 3.3, commutators).
