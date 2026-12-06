# Formalization roadmap: AMUXY, ARMA 202 (2011) (qualitative properties)

R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation without angular
cutoff in the whole space: qualitative properties of solutions*, Arch. Ration. Mech. Anal. 202
(2011) 599–661. Written 2026-12-03 for the AI that will formalize it. Read in full before
starting; where it says "decide", record the decision and its reason in `AMUXY-ARMA-2011/LOG.md`
(create it) and continue.

This paper completes the whole-space series: Part I (JFA 2012, soft potentials) and Part II
(AA 2011, hard potentials) prove global existence; this paper adds uniqueness, non-negativity,
decay to equilibrium and full regularity. It replaces the earlier plan to formalize CMP 2011, whose
uniqueness, non-negativity and regularity results are special cases of this paper.

## Where the papers are

All PDFs are in `/Users/weiran/pde_ai/references/Boltzmann/` (inside the repository; read them
there, do not look elsewhere):

| File | Paper | Role here |
|---|---|---|
| `AMUXY-2011-ARMA.pdf` | **this paper** (63 pp.; PDF page = journal page − 598) | page numbers below are journal pages |
| `AMUXY2012-JFA.pdf` | Part I, JFA 262 (2012), cited as [9] | existence (soft), the iteration sequence, energy estimates |
| `AMUXY-2011-Hard-Potential.pdf` | Part II, Anal. Appl. 9 (2011), cited as [10] | existence (hard), the energy estimate used in §6.1 |
| `AMUXY-2011-CMP.pdf` | CMP 304 (2011) | the Maxwellian-molecule prototype of §4–§5 (uniqueness with `x`-weights, non-negativity by iteration); useful for reading the proofs |
| `AMUXY-2010-ARMA.pdf` | ARMA 198 (2010) | the regularity method of §3 (Part B only) |
| `AMUXY-2008-JFA.pdf` | JFA 255 (2008) | uncertainty principle (Part B only) |

Read `Papers/AMUXY-JFA-2012/ROADMAP.md` and `Papers/AMUXY-AA-2011/ROADMAP.md` first; this roadmap
uses their rules, spaces and iteration and lists only what is new.

## 0. The paper in one page

**Setting.** Non-cutoff cross-section (1.2), `B = |v − v∗|^γ b(cos θ)`, `b ≈ K θ^{−2−2s}`,
`0 < s < 1`, **`γ > max(−3, −3/2 − 2s)`** (soft and hard potentials together). Unlike Parts I–II,
§3–§5 are **non-perturbative**: `f` solves (1.1) `∂ₜf + v·∇ₓf = Q(f, f)` and need not be close to
`μ`.

**Function classes** (p. 601, p. 634):
- `Ẽ^m([0,T] × ℝ⁶) = {f : ∃ ρ > 0, e^{ρ⟨v⟩²} f ∈ L^∞([0,T] × ℝ³ₓ; H^m(ℝ³ᵥ))}` (Gaussian decay in
  `v`, bounded in `x`, Sobolev of real order `m` in `v`; the paper uses `m = s, 2s`); `Ẽ^m_0(ℝ⁶)`
  the same for data;
- `B̃^m([0,T] × ℝ⁶)`: `e^{ρ⟨v⟩²} f ∈ L^∞([0,T] × ℝ³ₓ; L²ᵥ) ∩ L²([0,T]; L^∞(ℝ³ₓ; H^m_v))`.

**The key device of §4–§5** (p. 635): for `ρ > κT`, the time-dependent Gaussian
`μ_κ(t, v) = e^{−(ρ−κt)⟨v⟩²}` and the modified operator `Γᵗ(g, h) = μ_κ(t)^{−1} Q(μ_κ g, μ_κ h)`.
For `g = μ_κ^{−1} f` the equation gains the damping term `κ⟨v⟩² g`:

    ∂ₜg + v·∇ₓg + κ⟨v⟩² g = Γᵗ(g, g),                                     (4.3)

which absorbs the weight losses of the collision operator. Uniqueness uses in addition the
`x`-weight `ϕ(v, x) = (1 + |v|² + |x|²)^{α/2}`, `α > 3/2`, and `W_{ϕ,ℓ} = ⟨v⟩^ℓ ϕ` (Lemma 4.8),
because the solutions are only bounded in `x`.

**Main results** (pp. 601–603).

| | Statement |
|---|---|
| Thm 1.1 | **Regularity.** `f ∈ L^∞([0,T]; H⁵_ℓ(Ω × ℝ³))` for all `ℓ`, satisfying the local coercivity estimate (1.3), is in `C^∞((0,T) × Ω; 𝒮(ℝ³))` |
| Thm 1.2 | **Uniqueness.** `max(−3, −3/2 − 2s) < γ < 2 − 2s`, `f₀ ≥ 0`, `f₀ ∈ Ẽ⁰₀`, `T < ∞`: a non-negative solution in `Ẽ^{2s}` coincides with every solution in `Ẽ^{2s}` (precise form: Thm 4.1, p. 633, including the variants with coercivity in `Ẽ^s`) |
| Thm 1.3 | **Global well-posedness.** `k ≥ 6`: there are `ε₀`, `ℓ₀` such that small data give a **unique** global solution, `g ∈ L^∞([0,∞); H^k_{ℓ₀})` if `γ + 2s > 0`, `g ∈ L^∞([0,∞); H̃^k_{ℓ₀})` if `γ + 2s ≤ 0`; `f₀ ≥ 0` ⇒ `f ≥ 0` |
| Thm 1.4 | **Decay.** (1) `γ + 2s > 0`, `N ≥ 6`, `ℓ > 3/2 + 2s + γ`, `‖g₀‖²_{L¹ₓL²ᵥ} + ‖g₀‖²_{H^N_ℓ} ≤ ε₀`: `‖g(t)‖² ≲ (1+t)^{−3/2}` and `Σ_{1≤|α|≤N} ‖∂^α Pg‖² + Σ_{|α|≤N} ‖∂^α(I−P)g‖² ≲ (1+t)^{−5/2}` (optimal). (2) `max(−3, −3/2 − 2s) < γ ≤ −2s`, `N ≥ 6`, `ℓ ≥ N + 1`, `‖g₀‖²_{H̃^N_ℓ} ≤ ε₀`: `sup_x ‖g(t)‖²_{H^{N−3}_v} ≲ (1+t)^{−1}` |

**Numbered results** (journal pages):

| § | Results | Pages | Content | Part |
|---|---|---|---|---|
| 2.1 | Prop 2.1, Lemmas 2.3–2.4, Prop 2.9 | 604–610, 613 | upper bounds (cut kinetic factor `Q_c` by Fourier/Bobylev; general bound with `L¹` weight) | A |
| 2.2 | Prop 2.5, Lemmas 2.6–2.7, Prop 2.8 | 610–613 | commutators with `W^ℓ` | A |
| 2.3 | Prop 2.10, Lemmas 2.11–2.12, Prop 2.13, Cor 2.15 | 614–617 | coercivity; Cor 2.15: `−(Q(μ + √μ g, h), h) ≥ η₀ |||h|||² − C‖h‖²` for `‖g‖_{L²} ≤ ε₀` | A |
| 2.4 | Prop 2.16, Cor 2.17 | 617–622 | commutators with pseudo-differential operators `M^λ(D_v) = ⟨D_v⟩^λ` | B |
| 3 | Prop 3.1, Lemmas 3.2–3.4, 3.9, Props 3.5–3.8, 3.10 | 622–633 | gain of regularity in `v`, then in `(t, x)` (Littlewood–Paley `S_N(D_x)`, averaging lemma 3.4), bootstrap | B |
| 4.1 | Lemmas 4.5–4.9 | 635–641 | estimates for `Γᵗ`; Lemma 4.6: `(Γᵗ(f, g), g) ≤ −¼ D(μ_κ f, g) + …` for `f ≥ 0`; `x`-weight commutator (4.9) | A |
| 4.2 | Props 4.10–4.11 | 641–645 | uniqueness for (4.3): cases `m = 2s` with `g₁ ≥ 0`, `m = s` with coercivity; soft case in `B̃` | A |
| 4.3 | Thms 4.1, 4.3, 4.4 | 633–634, 645–646 | uniqueness theorems; Thm 4.3 is the perturbative one used by Thm 1.3 | A |
| 5 | Props 5.1–5.2 | 646–650 | non-negativity of the iterates `fⁿ`, `γ < 2 − 2s` and `γ ≥ 2 − 2s` | A |
| 6.1 | Def 6.1, Lemma 6.2 | 650–656 | hard potentials: `L^q–L²` estimate of the linearized semigroup (compensating function), time-weighted energy | A |
| 6.2 | Lemma 6.3 | 656–661 | soft potentials: energy method and an ODE lemma | A |

**Parts.** Part A = Thms 1.2, 1.3, 1.4 (§2.1–2.3, §4–§6). Part B = Thm 1.1 (§2.4, §3), only with
the user's approval.

## 1. What already exists

| Need | Where | Status |
|---|---|---|
| Existence and the iteration sequences `gⁿ` (Thm 1.3) | `Papers/AMUXY-JFA-2012/` (Thm 1.5, soft, `H̃^k_k`), `Papers/AMUXY-AA-2011/` (Thm 1.1, hard) | planned; needed only from Phase 6 on |
| Prop 2.9 (upper bound) | `NonCutoff/TrilinearEstimates/Extension.lean`, `SoftPotentials.lean` (`exists_weakCollision_soft_unweighted_extension`, `exists_enorm_weakCollision_soft_weighted_le`, Maxwell and weighted cases) | partial: soft ranges done; check the hard range in Phase 0 |
| Triple norm, `D(f, g)`, Carleman, coercivity | `NonCutoff/NonIsotropicNorm/`, `NonCutoff/Linearized/TripleNormCoercivity/` | done on the Schwartz core; form domain for `γ + 2s > 0` open (shared with AA Phase 2) |
| Linear existence, energy identity, uniqueness in a weaker triple | `Toolkit/PDE/LinearEvolution/` (`Duality/`, `Uniqueness.lean`) | done |
| Positivity (weak maximum principle) | `Toolkit/PDE/LinearEvolution/Positivity/` (`NegPart.exists_nonneg_weak_solution`; `H = L²(ν)`; unprojected problems only) | done; the identification with a solution built in another triple is not yet there (Phase 5) |
| Hypocoercivity for the linearized operator (replaces the compensating function) | `Papers/AMSY-Hk/Spectral/DMS/` (`Hypocoercivity.lean`: abstract theorem **without** `PTP = 0`, so all five conservation laws; `HypocoercivityModes.lean`: Fourier modes on the torus, rate uniform in `n ≠ 0`) | paper-local; see Phase 7 |
| Averaging lemma, Littlewood–Paley in `x` (Part B) | `KineticTheory/AveragingLemma/`, `Toolkit/FunctionSpaces/Besov/` | done (check fit in Part B) |

## 2. Rules

All rules of `AMUXY-JFA-2012/ROADMAP.md` §2 apply, with the folder
`Boltzmann/Papers/AMUXY-ARMA-2011/`. In addition:

- **Import Parts I and II, do not copy them.** Import modules of `Papers/AMUXY-JFA-2012/` and
  `Papers/AMUXY-AA-2011/` directly; never edit or move files there. A needed generalization is
  written here and recorded in `LOG.md` as a promotion candidate. Do not import
  `Papers/AMSY-Hk/` (see Phase 7 for the DMS files).
- Stay inside `/Users/weiran/pde_ai`; never use git; no sub-agents unless the user allows.
- Log every declaration in `AMUXY-ARMA-2011/STATEMENTS.tsv` (`kind\tname\tfile\tnote`).
- Time box 30 minutes per stuck step; then a named hypothesis (`def … : Prop`, docstring citing
  the page), listed in `README.md` under "Open hypotheses". Never `sorry` or `axiom`.
- **Real-valued functions.** Velocity Sobolev spaces of real order (`H^s`, `H^{2s}`) are needed:
  use real-valued spaces from the start (Fourier only inside lemmas). The library's
  `WeightedBesselPotentialSpace` is complex with a real submodule; decide in Phase 0 whether to
  use its real submodule or a real Bessel space, and do it once.
- **Part B starts only after the user approves it** (Phase 10).

## 3. Phases

Sizes are planning estimates (lines, bottom-up). Phases 0–5 do not need Parts I–II and can run in
parallel with the JFA work.

### Phase 0. Setup and audit (0.5–1k)

1. `README.md` (theorem map, open hypotheses, deviations), `LOG.md`, `STATEMENTS.tsv`.
2. `Kernel.lean`: reuse the JFA kernel bundle; predicates `AdmissibleGamma s γ :=
   max (−3) (−3/2 − 2s) < γ`, `BelowTwo s γ := γ < 2 − 2 * s` (uniqueness range), and the hard /
   soft split.
3. **Audit** §2.1–2.3 against `NonCutoff/`; table in `README.md` (done / Schwartz core / partial /
   missing).
4. **Decide with the user: integer `k`** in Thm 1.3 (as in AA, Phase 0 item 4; ask once for both).
5. Decide the real velocity Sobolev space (§2 rule).

### Phase 1. Function classes and weak solutions (1–2k)

1. `Ẽ^m`, `Ẽ^m_0`, `B̃^m` as predicates on functions `[0,T] × ℝ³ₓ × ℝ³ᵥ → ℝ` ("there is `ρ > 0`
   with `e^{ρ⟨v⟩²} f ∈ L^∞(…; H^m_v)`"); measurability conventions stated once.
2. `IsWeakSolutionF`: weak solution of (1.1) for non-perturbative `f` in these classes, tested
   against `C¹_c` functions; the collision term is defined through the bound of Prop 2.9 (so it is
   finite for `f ∈ Ẽ^{s}`); relation to the JFA `IsWeakSolution` for `f = μ + √μ g` (one lemma).
3. The `x`-weight `ϕ` and `W_{ϕ,ℓ}`, Lemma 4.8 (derivative bounds).

### Phase 2. §2.1–2.3: collision estimates (2–4k)

Prop 2.1 (Lemmas 2.3–2.4, Bobylev formula: search `NonIsotropicNorm/` first), Prop 2.5,
Lemmas 2.6–2.7, Prop 2.8, Prop 2.9 (complete the library's partial version), Prop 2.10,
Lemmas 2.11–2.12, Prop 2.13, Cor 2.15. The coercivity on the form domain for `γ + 2s > 0` is shared
with AA Phase 2 (whichever comes first owns it, the other imports).

### Phase 3. §4.1: the modified collision operator (2–3.5k)

1. `μ_κ`, `Γᵗ(g, h) = μ_κ(t)^{−1} Q(μ_κ g, μ_κ h)`, the change of unknown `g = μ_κ^{−1} f` and
   equation (4.3)–(4.4) (pp. 634–635).
2. Lemmas 4.5–4.7 (comparison with `Q(μ_κ f, g)`, the dissipation `D(μ_κ f, g)` for `f ≥ 0`, upper
   bounds), Lemma 4.9 (commutator with `W_{ϕ,ℓ}`). `t` and `x` are parameters: state everything
   for fixed `(t, x)` in `ℝ³ᵥ`, then integrate.

### Phase 4. §4.2–4.3: uniqueness (2–4k)

1. Prop 4.10 (three cases) and Prop 4.11 (soft, `B̃`): energy estimate for `g = g₁ − g₂` in
   `L²` with the weight `W_{ϕ,ℓ}`, the damping `κ⟨v⟩²` absorbing the losses, Gronwall.
2. **Justification** (the main risk). The solutions are only in `L^∞ₓ H^m_v`; the paper regularizes
   in time with `S(τ)` (p. 641). Decide: (a) follow the paper, or (b) view `g` as a weak solution
   of the *linear* problem `∂ₜg + v·∇ₓg + κ⟨v⟩²g = Γᵗ(g₁, g) + Γᵗ(g, g₂)` and use the framework's
   energy identity (`energy_le_of_isViscousWeakSolution`) or `Uniqueness.lean`. Prefer (b) if its
   hypotheses hold. **Do not** regularize in `x` by mollifiers commuted through the collision
   operator unless the paper does so at that point; if a commutator of an `x`-mollifier with `Q` is
   needed, it is cheap here (`Q` acts in `v`; the commutator involves only `∇ₓ` of the first
   argument), but record it in `LOG.md`.
3. Thm 4.1 ⇒ Thm 1.2; Thm 4.3 (perturbative, used by Thm 1.3); Thm 4.4.

### Phase 5. §5: non-negativity of the iterates (1–2.5k)

The iterates of Parts I–II satisfy `∂ₜf^{n+1} + v·∇ₓf^{n+1} = Q(fⁿ, f^{n+1})` with
`fⁿ = μ + √μ gⁿ` (equivalent to `∂ₜg^{n+1} + v·∇ₓg^{n+1} + L₁g^{n+1} = Γ(gⁿ, g^{n+1}) − L₂gⁿ`, the
scheme of JFA Phase 5; check it is literally the same). Prop 5.1 (`γ < 2 − 2s`): with
`f_κ = μ_κ^{−1} f`, Stampacchia's argument using `|||g₊|||² + |||g₋|||² ≤ |||g|||²` (p. 647).
Prop 5.2 (`γ ≥ 2 − 2s`).

Use the framework's positivity theorem instead of redoing Stampacchia:
1. A Gelfand triple for the linear problem for `f^{n+1}_κ` in a weighted `L²` (`H = L²(ν)` with the
   `x`-weight; decide), the transport part quasi-skew (`|v·∇ₓϕ| ≲ ϕ`-type bound), the Gårding form
   `b(t; w, h) = −(Γᵗ(fⁿ_κ, w), h)` plus the damping.
2. Off-diagonal positivity (`v₋ = min(v, 0)`): `b(v₊, v₋) = −∫ B (μ_κ fⁿ_κ)'∗ v₊' v₋ (…) ≥ 0`
   because `fⁿ ≥ 0`, `v₋ ≤ 0` and `v₊ v₋ = 0`; chain rule for the transport; `⟪v₊, v₋⟫ ≥ 0` in
   `V` and `W` (choose norms accordingly).
3. **Identification**: the framework gives a non-negative weak solution in this triple; the iterate
   `f^{n+1}` was built in the `H^N_ℓ` triple of Parts I–II. They coincide by uniqueness in the
   weaker triple (`Uniqueness.lean`). This "positivity of the solution built in a stronger triple"
   is a general statement; write it here as a promotion candidate for
   `Toolkit/PDE/LinearEvolution/Positivity/` unless the user has already added it there.
4. Never for Galerkin-projected problems (projections do not commute with `v ↦ v₋`).

### Phase 6. Thm 1.3 (0.5–1k; needs JFA Thm 1.5 and AA Thm 1.1)

Existence (Parts I–II), uniqueness (Thm 4.3: check that the solutions of Parts I–II lie in `Ẽ^s`
with `μ^{−1/2}(f − μ) ∈ L^∞ H^s_{ℓ₁}`, via Sobolev in `x`), non-negativity (Phase 5 for every
iterate and a.e. limits). State with `∃ ε₀ ℓ₀` exactly as the paper.

### Phase 7. §6.1: decay for hard potentials (3.5–7.5k)

Replace the compensating function (Def 6.1, Lemma 6.2) by **hypocoercivity in Fourier**:
1. **DMS in the whole space.** The abstract theorem of `AMSY-Hk/Spectral/DMS/Hypocoercivity.lean`
   applied for each frequency `ξ ∈ ℝ³` to `L − 2πi v·ξ`, with an explicit rate
   `κ(ξ) ≳ min(1, |ξ|²)` (the torus version uses `|n| ≥ 1`; here track the dependence of the
   compensator, the transport and the macroscopic coercivity on `|ξ|`). **Decide with the user
   before this phase** whether the DMS files are promoted to the library first (preferred: no
   copy); otherwise copy and adapt them here and record the promotion candidate.
2. Microscopic coercivity (DMS H1) is the `L²` spectral gap of `L`, true for `γ + 2s ≥ 0`; check
   that the library's gap covers `γ < 0 < γ + 2s` (AMSY-Hk proved it for its range).
3. Fourier transform in `x` for `L²ᵥ`-valued functions: Plancherel, `|ĝ(ξ)| ≤ ‖g‖_{L¹ₓL²ᵥ}`, and
   `∫ |ξ|^{2m} e^{−2κ(ξ)t} dξ ≲ (1+t)^{−3/2−m}`: Lemma 6.2 for `q ∈ {1, 2}` (all Thm 1.4 uses;
   general `q` only if needed). Complex numbers only here.
4. Nonlinear part: the energy estimate of AA (`d/dt E + D ≤ 0`) and the claim on p. 654, Duhamel
   with `h = Γ(g, g)` (`Ph = 0`), the time-weighted functional, Thm 1.4(1).

### Phase 8. §6.2: decay for soft potentials (1.5–3k)

Lemma 6.3 (ODE inequality), the functionals `f(t)`, `a(t)` built from the energy estimates of
Part I, Thm 1.4(2) for the solutions of JFA Thm 1.5.

### Phase 9. Assembly of Part A (0.3–0.6k)

`Main.lean`: Thm 1.2 (`uniqueness_of_nonneg`, with the Thm 4.1 variants as separate theorems if
proved), Thm 1.3 (`globalWellPosedness`), Thm 1.4 (`decay_hard`, `decay_soft`). `#print axioms`;
`README.md` theorem map, deviations, open hypotheses, line counts. Report to the user, who decides on
Part B.

### Phase 10. Part B: regularity, Thm 1.1 (13–25k; only with the user's approval)

1. A pseudo-differential toolkit on weighted Sobolev spaces (Fourier multipliers `⟨D_v⟩^λ`,
   `⟨D_{t,x}⟩^λ`, commutators with weights and cutoffs): general part in `Toolkit/` (5–10k), to be
   planned with the user as a library layer.
2. Prop 2.16, Cor 2.17 (commutators with `Q`), Lemma 3.3 (`S_N(D_x)`), Lemma 3.4 (averaging; check
   `KineticTheory/AveragingLemma/`), Props 3.1, 3.5–3.8, 3.10, Lemmas 3.2, 3.9 (8–15k).
3. Thm 1.1; with Cor 2.15 it applies to the solutions of Thm 1.3 (local coercivity).

## 4. Target statements (sketch; fix the precise form in Phase 0)

```lean
theorem uniqueness_of_nonneg (hK : JFAKernel K s γ) (hγ : AdmissibleGamma s γ) (hγ₂ : γ < 2 - 2 * s)
    {T : ℝ} (hT : 0 < T) (hf₀ : 0 ≤ f₀) (hf₀E : f₀ ∈ Etilde0 0)
    (hf : IsWeakSolutionF K T f₀ f) (hfE : f ∈ Etilde T (2 * s)) (hpos : 0 ≤ᵐ f)
    (hf' : IsWeakSolutionF K T f₀ f') (hf'E : f' ∈ Etilde T (2 * s)) : f =ᵐ f'      -- Thm 1.2

theorem globalWellPosedness (hK : JFAKernel K s γ) (hγ : AdmissibleGamma s γ) {k : ℕ} (hk : 6 ≤ k) :
    ∃ ε₀ > 0, ∃ ℓ₀, ∀ g₀, smallData s γ k ℓ₀ ε₀ g₀ →
      ∃! g, globalSolutionClass s γ k ℓ₀ g ∧ (∀ T > 0, IsWeakSolution K T g₀ g) ∧
        (0 ≤ μ + √μ g₀ → 0 ≤ᵐ μ + √μ g)                                          -- Thm 1.3

theorem decay_hard … : ∀ t > 0, ‖g t‖ ^ 2 ≤ C * (1 + t) ^ (-(3 / 2 : ℝ)) ∧ …    -- Thm 1.4(1)
theorem decay_soft … : ∀ t > 0, ⨆ x, ‖g t x‖ ^ 2 ≤ C * (1 + t)⁻¹                  -- Thm 1.4(2)
```

`smallData` and `globalSolutionClass` switch between `H^k_ℓ` (hard) and `H̃^k_ℓ` (soft) as in the
paper. The statements need the user's approval before Phase 3 (present them after Phase 1, with the
integer-`k` question).

## 5. Order and estimates

0 → 1 → 2 → 3 → 4 → 5 (independent of Parts I–II) → 6 (needs JFA Thm 1.5, AA Thm 1.1) → 7, 8
(need Parts I–II energy estimates) → 9 → 10 if approved.

| Phase | Lines (bottom-up) | Notes |
|---|---|---|
| 0 Setup, audit | 0.5–1k | |
| 1 Classes, weak solutions | 1–2k | |
| 2 §2.1–2.3 | 2–4k | partly in the library |
| 3 `Γᵗ` estimates | 2–3.5k | |
| 4 Uniqueness | 2–4k | justification is the main risk |
| 5 Non-negativity | 1–2.5k | framework positivity + identification |
| 6 Thm 1.3 | 0.5–1k | |
| 7 Hard decay | 3.5–7.5k | whole-space DMS 1.5–3k, Fourier 0.5–1.5k, nonlinear 1.5–3k |
| 8 Soft decay | 1.5–3k | |
| 9 Assembly A | 0.3–0.6k | |
| **Part A** | **about 14–29k** | calibrated (×1.5–1.9 from past projects): 20–50k |
| 10 Part B | 13–25k | incl. the pseudo-differential toolkit |

## 6. Known risks

1. Justifying the energy estimates for non-smooth, non-perturbative solutions (Phase 4).
2. The identification step of Phase 5 (both triples must satisfy the hypotheses of
   `Uniqueness.lean`).
3. Coercivity on the form domain for `γ + 2s > 0` (open in the library; shared with AA).
4. The spectral gap for `γ < 0 < γ + 2s` (Phase 7, item 2).
5. Fractional velocity Sobolev spaces in real form (Phase 0, item 5).
6. Statement errors: check every statement against its proof; record misprints and gaps in
   `README.md`; corrected statements need the user's approval.
