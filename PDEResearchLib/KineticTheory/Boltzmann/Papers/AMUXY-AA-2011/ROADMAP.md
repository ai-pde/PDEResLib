# Formalization roadmap: AMUXY, Anal. Appl. 9 (2011) (Part II, hard potentials)

R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation without angular
cutoff in the whole space: II, Global existence for hard potential*, Anal. Appl. (Singap.) 9
(2011) 113–134. Written 2026-12-03 for the AI that will formalize it. Read in full before
starting; where it says "decide", record the decision and its reason in `AMUXY-AA-2011/LOG.md`
(create it) and continue.

## Where the papers are

All PDFs are in `/Users/weiran/pde_ai/references/Boltzmann/` (inside the repository; read them
there, do not look elsewhere):

| File | Paper | Role here |
|---|---|---|
| `AMUXY-2011-Hard-Potential.pdf` | **this paper** (arXiv 1005.0447v3, 18 pp.) | page numbers below are its PDF pages |
| `AMUXY2012-JFA.pdf` | Part I, JFA 262 (2012), cited as [7] | §2 and most of §3–§4 cite it |
| `AMUXY-2010-ARMA.pdf` | ARMA 198 (2010), cited as [4] | Thm 2.1 (upper bound for `Q`) |
| `AMUXY-2011-CMP.pdf` | CMP 304 (2011), cited as [5] | the macro–micro argument of §4 follows its §7 |
| `AMUXY-2011-ARMA.pdf` | ARMA 202 (2011), cited as [8] | uniqueness and non-negativity; **not** part of this paper (its roadmap: `Papers/AMUXY-ARMA-2011/ROADMAP.md`, which uses this paper's iterates `gⁿ` and energy estimate) |

The paper is the continuation of Part I. Its roadmap is
`Papers/AMUXY-JFA-2012/ROADMAP.md`; read it first, because this roadmap only lists what differs.

## 0. The paper in one page

**Setting.** As in Part I: `F = μ + √μ g`, `x ∈ ℝ³`, `v ∈ ℝ³`,

    ∂ₜg + v·∇ₓg + L g = Γ(g, g),   g(0) = g₀,                              (1.3)

cross-section (1.2) `B = |v − v∗|^γ b(cos θ)`, `b(cos θ) ≈ K θ^{−2−2s}`, `0 < s < 1`, now with
**hard potentials** `γ + 2s > 0` (this includes Maxwellian molecules).

**Spaces (differ from Part I).** `H^k_ℓ(ℝ⁶) = {f : W^ℓ f ∈ H^k(ℝ⁶)}`, `W^ℓ = ⟨v⟩^ℓ`: the weight
is **fixed** (Part I uses `W^{ℓ−|β|}` on `∂^β`). Equivalent norm: `Σ_{|β|≤k} ‖W^ℓ ∂^β_{x,v} f‖²`
(the derivatives of `W^ℓ` are bounded by `W^ℓ`). Dissipation:
`‖g‖²_{B^m_ℓ} = Σ_{|β|≤m} ∫ |||W^ℓ ∂^β_{x,v} g(x, ·)|||²_{Φ_γ} dx` (p. 6). Energy and dissipation
of §4: `E_{N,ℓ} = ‖g‖²_{H^N_ℓ}`, `D_{N,ℓ} = ‖∇ₓ Pg‖²_{H^{N−1}} + ‖(I − P)g‖²_{B^N_ℓ}`.

**Main result.** Thm 1.1 (p. 2): `0 < s < 1`, `γ + 2s > 0`, `g₀ ∈ H^k_ℓ(ℝ⁶)`, `k ≥ 6`,
`ℓ > 3/2 + 2s + γ`; there is `ε₀ > 0` such that `‖g₀‖_{H^k_ℓ} ≤ ε₀` implies a global solution
`g ∈ L^∞([0, ∞); H^k_ℓ(ℝ⁶))`. **No uniqueness and no non-negativity** (Remark 1.2 defers them to
ARMA 2011); do not add them.

**Numbered results** (PDF pages):

| Result | Content | Source | Page |
|---|---|---|---|
| Props 2.1–2.2 | coercivity of `L`; `|||·|||` vs `H^s_{γ/2}`, `L²_{s+γ/2}` | Part I, Props 2.1–2.2 | 3 |
| Prop 2.3 | trilinear bound (`γ + 2s > 0`) | Part I, Thm 1.2 | 3 |
| Prop 2.4 | **new**: `|(Γ(f,g),h)| ≲ |||h|||(‖f‖_{L²_{3/2+2s+γ+ε}} ‖g‖_{H^{max(2s,1)}_{s+γ/2}} + |||f||| ‖g‖_{L^∞})` | proof pp. 3–5 | 3 |
| Thm 2.1 | upper bound of `Q` in weighted Sobolev spaces | ARMA 2010 | 4–5 |
| Prop 2.5 | **new**: weighted commutator `(W^ℓ Γ(f,g) − Γ(f, W^ℓ g), h)`, `ℓ ≥ 0` | | 5 |
| Lemma 3.1 | macro projection bounds and coercivity in `L²(ℝ⁶)` | Part I, Lemma 4.1 | 6 |
| Prop 3.2 | `(W^ℓ ∂^β Γ(f,g), h)` in `H^N_ℓ`, `N ≥ 6`, `ℓ > 3/2 + 2s + γ` | Leibniz, pp. 6–7 | 6 |
| Prop 3.3 | `(W^ℓ ∂^β L₂ f, h) ≤ C ‖f‖_{H^{|β|}_ℓ} ‖μ^{1/104} h‖` | | 7 |
| Prop 3.4 | commutators of `L₁` with `W^ℓ ∂^β` | Part I, Prop 4.8 argument | 7 |
| Thm 3.5 | energy estimate for the linear problem (3.1); local existence "by the standard argument", details omitted | | 8 |
| Prop 4.1 | `d/dt E_{N,ℓ} + D_{N,ℓ} ≲ E_{N,ℓ}^{1/2} D_{N,ℓ}` | §4 | 9 |
| Lemma 4.2 | product estimate in `ℝ³ₓ` | = Part I, Lemma 6.1 | 9 |
| Lemma 4.3 | bounds on the macroscopic source terms `r, l, h` | Part I, Lemma 6.2 analogue | 10 |
| Lemma 4.4 | macroscopic dissipation via the interaction functional | Part I, Lemma 6.3 analogue | 10–11 |
| Lemma 4.5 | `x`-derivative energy (not closed: `E_{N,s+γ/2}` on the right) | | 12 |
| (pp. 12–17) | mixed `x, v` weighted energy; proof of Prop 4.1; continuity argument | | 12–17 |

## 1. What already exists

| Need | Where | Status |
|---|---|---|
| Everything of Part I: kernel bundle, spaces, §2–§4 estimates, Leibniz rule for `Γ`, local existence via the framework, macro–micro (Lemmas 6.1–6.3) | `Papers/AMUXY-JFA-2012/` | **in progress** (see its roadmap); this paper starts after JFA Phases 0, 1, 4, 5 and the macroscopic part of Phase 6 |
| Trilinear bound (Prop 2.3) | `NonCutoff/TrilinearEstimates/PerturbativeExtension` (`exists_energyPerturbationPairing_and_enorm_le`, hypothesis `−3/2 < γ + 2s`, so hard potentials are covered) | done |
| Coercivity, `|||·|||` vs Sobolev (Props 2.1–2.2) | `NonCutoff/Linearized/TripleNormCoercivity/` | Schwartz core done; full form domain done only for `γ + 2s ≤ 0`: **the hard-potential case is open** (see `Design-Note/Foundation/B3.md`) |
| Hard-potential collision estimates, weighted commutators | `Papers/AMSY-Hk/` (e.g. `UpperBounds/CommutatorCutoff`, Prop 3.1 of [11]) | paper-local; a model, copy and adapt only if needed |
| General upper bounds of `Q` (Thm 2.1 here) | `NonCutoff/TrilinearEstimates/` (He 2018, AMUXY ARMA 2011 Prop 2.9) | check in Phase 0 whether one implies Thm 2.1 |
| Linear existence by duality | `Toolkit/PDE/LinearEvolution/` | done |
| Iteration lemmas | `Papers/AMSY-Hk/Existence/IterationContraction.lean` | copied (adapted) into the JFA folder in JFA Phase 5; use that copy |

## 2. Rules

All rules of `AMUXY-JFA-2012/ROADMAP.md` §2 apply, with the folder `Boltzmann/Papers/AMUXY-AA-2011/`
in place of the JFA folder. In addition:

- **Import Part I, do not copy it.** This paper is Part II of the same series: import modules of
  `Papers/AMUXY-JFA-2012/` directly. Do not edit or move files there; if a JFA lemma must be
  generalized (for example to the fixed weight), write the generalization here and record it in
  `LOG.md` as a promotion candidate. Do not import `Papers/AMSY-Hk/` (copy and adapt, and note it).
- Stay inside `/Users/weiran/pde_ai`; never use git; no sub-agents unless the user allows.
- Log every declaration in `AMUXY-AA-2011/STATEMENTS.tsv` (`kind\tname\tfile\tnote`).
- Time box 30 minutes per stuck step; then a named hypothesis (`def … : Prop`, docstring citing
  the page), listed in `README.md` under "Open hypotheses". Never `sorry` or `axiom`.

## 3. Phases

Sizes are planning estimates (lines), assuming the JFA phases named in §1 are done.

### Phase 0. Setup and audit (0.3–0.6k)

1. `README.md` (theorem map, open hypotheses, deviations), `LOG.md`, `STATEMENTS.tsv`.
2. `Kernel.lean`: the JFA kernel bundle plus `HardPotential s γ := 0 < γ + 2 * s`; lemmas giving
   the library hypotheses (e.g. `−3/2 < γ + 2s`) from it.
3. **Audit** Props 2.1–2.3, Thm 2.1, Lemma 3.1 against the library and the JFA folder; table in
   `README.md` (paper result → Lean name → done / done on Schwartz core / partial / missing).
4. **Decide with the user: integer `k`.** The definition of `H^k_ℓ` allows real `k`, Thm 1.1 says
   "for some `k ≥ 6`", but the proof works with `N ∈ ℕ` derivatives. Taking `k ∈ ℕ` is a
   stronger hypothesis than the paper's; ask before fixing it (the same question arises in ARMA
   2011, Thm 1.3, so ask once for both).

### Phase 1. Spaces with fixed weight (0.5–1.5k)

`HkℓFixed N ℓ` = `H^N_ℓ(ℝ⁶)` with the norm `Σ_{|β|≤N} ‖W^ℓ ∂^β g‖²` and the dissipation
`B^N_ℓ`. Reuse the JFA construction: it is to be parametrized by the weight exponent per
multi-index (JFA Phase 1, item 2), so here it is the constant `ℓ`. If the JFA space is not
parametrized when you start, write the fixed-weight instance here and record the promotion
candidate. Prove the equivalence with `W^ℓ g ∈ H^N` only if a statement needs it (the theorem is
stated with the derivative-sum norm; record this as the definition in `README.md`).


**Density for hard potentials (added 2026-12-04).** JFA's smooth-core density of `W = H ∩ D`
(`AMUXY-JFA-2012/Spaces/Density/DissipationDensity.lean`) assumes soft potentials (`γ + 2s ≤ 0`).
This paper needs the hard-potential case. Generalize the shared proof (remove the soft-range
remainder estimate, which is the only use of `γ + 2s ≤ 0`, or prove the hard case beside it) rather
than writing a second density proof. Also import the macro–micro part from the shared Boltzmann
folder (`KineticTheory/Boltzmann/MacroMicro/`, JFA Phase 6), not from the JFA paper folder.
### Phase 2. §2: hard-potential estimates in velocity (1–2.5k)

1. Props 2.1–2.3 as corollaries of the library (one file).
2. **Coercivity on the full form domain for `γ + 2s > 0`** (gap in B3): extend from the Schwartz
   core by density and lower semicontinuity, as B3's `FormDomain` does for `γ + 2s ≤ 0`. Check
   first whether `AMSY-Hk` already proved it for its hard-potential range.
3. Prop 2.4: the decomposition of the kinetic factor `|v − v∗|^γ = φ|·|^γ + (1 − φ)|·|^γ` (p. 4);
   the singular part by Part I's estimates, the regular part with `‖g‖_{L^∞}` and
   `H^{max(2s,1)}`. The `L^∞_v` norm enters the later `x, v` estimates through `H²_{x}`-type
   embeddings on `ℝ⁶`; state Prop 2.4 for fixed `x` first.
4. Thm 2.1 (from ARMA 2010): restate from the library if possible; otherwise prove the case the
   paper uses (record which).
5. Prop 2.5: weighted commutator for `ℓ ≥ 0`. Check whether JFA Prop 3.13 (proved in the JFA
   folder) implies it for hard potentials; if not, prove it with the `|W^ℓ' − W^ℓ| ≲ θ ⟨v'⟩^ℓ ⟨v∗'⟩^ℓ`
   bound, as in the JFA proof.

### Phase 3. §3: local existence (1.5–3k)

1. Leibniz formula `∂^β Γ(f, g) = Σ C T(∂^{β₁} f, ∂^{β₂} g, μ_{β₃})` (p. 5): reuse the JFA Phase 4
   Leibniz identities (the operator `T(F, G, μ_{β₃})` with `μ_{β₃} = ∂^{β₃}√μ`).
2. Lemma 3.1 (from JFA Lemma 4.1, with the weight `W^ℓ`), Props 3.2–3.4.
3. Thm 3.5 and local existence: instantiate `LinearEvolutionData` exactly as JFA Phase 5 does,
   with `H = H^N_ℓ` (fixed weight), `W = B^N_ℓ`, `V = H^{N+1}_{ℓ+1}`; the skew form `(v·∇ₓu, h)_H`
   is quasi-skew (the commutator of `∂ᵥ^β` with `v·∇ₓ` is of lower order, and `W^ℓ` commutes with
   `v·∇ₓ`). Gårding form from Prop 3.4, Prop 3.2 and coercivity (Phase 2).
4. The contraction mapping argument that the paper omits ("standard argument", p. 8): write it
   with the JFA iteration lemmas, uniform bounds from Thm 3.5, contraction in `L²` or
   `H^{N−1}_ℓ` using Prop 2.3/2.4. Record it in `README.md` as filled-in detail.

### Phase 4. §4: global existence (2–4k)

1. Macro–micro decomposition, `A = (a, b, c)`: import JFA Phase 6 (macroscopic equations,
   interaction functional). Lemma 4.2 = JFA Lemma 6.1; Lemmas 4.3–4.4 are the JFA Lemmas 6.2–6.3
   with Prop 2.3 in place of Part I's bounds: state them as corollaries if the JFA versions are
   general enough, otherwise prove them here.
2. Lemma 4.5 (`x`-derivatives only, not closed).
3. The mixed weighted energy (pp. 12–17): `W^ℓ ∂^α_β g₂` for `|α| + |β| ≤ N`, `|β| ≥ 1`, with
   Props 3.2–3.4 and Prop 2.4; the combination with Lemmas 4.4–4.5 gives Prop 4.1.
4. Justify the energy identities at the level of the framework's regularized solutions and pass
   to the limit by lower semicontinuity (as in JFA Phase 6, item 4).
5. Continuity argument with the local existence of Phase 3: Thm 1.1.

### Phase 5. Assembly and verification (0.3–0.5k)

`Main.lean` with Thm 1.1 in the paper's form; `#print axioms` (only `propext`, `Classical.choice`,
`Quot.sound`); `README.md` theorem map, deviations, open hypotheses (none at the end), line
counts.

## 4. Target statement (sketch; fix the precise form in Phase 0)

```lean
theorem globalExistence_hard (hK : JFAKernel K s γ) (hhard : 0 < γ + 2 * s) {N : ℕ} (hN : 6 ≤ N)
    {ℓ : ℝ} (hℓ : 3 / 2 + 2 * s + γ < ℓ) : ∃ ε > 0, ∀ g₀ ∈ HkℓFixed N ℓ, ‖g₀‖ ≤ ε →
      ∃ g, (∀ T > 0, IsWeakSolution K T g₀ g) ∧ g ∈ L^∞([0,∞); HkℓFixed N ℓ)    -- Thm 1.1
```

`IsWeakSolution` is the JFA definition. The statement needs the user's approval before Phase 3
(present it at the end of Phase 1, together with the integer-`k` question).

## 5. Order and estimates

Start after JFA Phases 0, 1, 4, 5 and the macroscopic part of Phase 6. Then 0 → 1 → 2 → 3 → 4 → 5;
Phase 2 can start right after Phase 0.

| Phase | Lines | Notes |
|---|---|---|
| 0 Setup, audit | 0.3–0.6k | |
| 1 Fixed-weight spaces | 0.5–1.5k | small if JFA's space is parametrized |
| 2 §2 hard-potential estimates | 1–2.5k | includes the B3 hard-potential gap |
| 3 Local existence | 1.5–3k | framework instance + the omitted contraction |
| 4 Global existence | 2–4k | macro part imported from JFA |
| 5 Assembly | 0.3–0.5k | |
| **Total** | **about 5–12k** | on top of JFA; add the JFA phases if they are not done |

## 6. Known risks

1. Coercivity on the full form domain for `γ + 2s > 0` is open in the library (Phase 2, item 2).
2. The omitted contraction argument (p. 8) and the "standard continuity argument" (p. 9) must be
   written out; neither is long, but both need the weak-solution notion fixed in JFA.
3. Prop 2.4 mixes `L^∞_v` and `H^{max(2s,1)}` norms; their `x`-integrated versions need the
   Sobolev embeddings of JFA Phase 1.
4. Integer `k` (Phase 0, item 4).
5. Statement errors: check every statement against its proof; record misprints and gaps in
   `README.md`; corrected statements need the user's approval.
