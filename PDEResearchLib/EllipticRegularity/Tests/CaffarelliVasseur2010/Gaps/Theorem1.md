# Gap log: Theorem 1 and Appendix A

> **2026-11-28:** this tree was migrated off the old Sobolev layer (`Sobolev/Legacy`); Toolkit names below are updated (`poissonExt` → `poissonExtension`, …). Mentions of `FractionalSobolev`, `ClassicalSobolev`, `Fin d → ℝ` and deleted bridges (`toEuc`, `ofRealL2`, `Thm1_gn_pi`, …) describe the situation when the gap was recorded; the full rename log is `Toolkit/FunctionSpaces/Sobolev/Design-Note/MIGRATION-CV2010-STATEMENTS-2026-11-28.tsv`.

## Outcome

| Declaration | Status |
|---|---|
| `appendixA` (`AppendixA.lean`) | **proved**, every `m ≥ 1` |
| `theorem1` (`Theorem1.lean`) | **proved**, every `N ≥ 1` (including `N = 1`, see below) |

Both use only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No statement was
changed.

## Core-gap candidates (generic results proved here)

| Lean name | Statement | Why generic | Lines |
|---|---|---|---|
| `appendixA` / its proof | De Giorgi isoperimetric lemma `|{u ≤ 0}| |{u ≥ 1}| ≤ C D^{m+1} ‖∇u‖₂ |{0<u<1}|^{1/2}` on a **bounded convex** domain of diameter `≤ D` | Textbook (De Giorgi; used in every "second lemma"). `ClassicalSobolev.isoperimetric` states it only on **balls**; the proof works verbatim on convex sets, since `eLpNorm_le_of_ae_eq_zero` is already stated for convex sets. Natural core form: `isoperimetric` for convex `U` with `D^d` in place of `rᵈ` | ~60 |
| `AppA_eLpNorm_one_restrict_le` | `‖g‖_{L¹(Ω∩S)} ≤ ‖g‖_{L²(Ω)} |Ω ∩ S|^{1/2}` | Cauchy–Schwarz on a subset; a one-liner wrapper of `eLpNorm_le_eLpNorm_mul_rpow_measure_univ` | 10 |
| `Thm1_seminorm_sq_le_split` | `[u]²_{s,2} ≤ r^{1−2s}[u]²_{1/2,2} + K r^{−2s}‖u‖₂²` for all `r > 0`, `0 < s < 1/2` | Interpolation of Gagliardo seminorms. Toolkit's `seminorm_le_of_le` is only the **additive** form `[u]_s ≲ ‖u‖ + [u]_t` (`r = 1`); the scale-dependent form is what gives multiplicative (Gagliardo–Nirenberg) inequalities. Generalizes to any `s < t`, `p` | ~70 |
| `Thm1_le_of_forall_split` | `X ≤ r^α a + r^{−(1−α)} b ∀ r > 0 ⇒ X ≤ 2 a^{1−α} b^α` (ENNReal) | Elementary "optimize the scale" lemma, recurs in every interpolation argument | ~35 |
| `Thm1_gn_pi`, `Thm1_lintegral_rpow_le_mul_halfEnergy` | **Gagliardo–Nirenberg for `Ḣ^{1/2}`**: `∫|f|^{2+2/N} ≤ C ‖f‖₂^{2/N} [f]²_{Ḣ^{1/2}}`, every `N ≥ 1` | Textbook (critical SQG, fractional parabolic De Giorgi). Proof: fractional Sobolev at `s₀ = N/(2(N+1))` (exponent exactly `2+2/N`) + the split above | ~110 |
| `Thm1_parabolic` | **Parabolic embedding** `L^∞(L²) ∩ L²(Ḣ^{1/2}) ⊂ L^{2+2/N}`: `∫_I∫|f|^{2+2/N} ≤ C A^{1/N} ∫_I [f(s)]²_{Ḣ^{1/2}}` if `∫ f(s)² ≤ A` on `I` | The fractional analogue of Toolkit's `ParabolicEmbedding` (which exists only for `H¹`). Already flagged as a core gap in the README | 15 (given `Thm1_lintegral_rpow_le_mul_halfEnergy`) |
| `Thm1_halfEnergy_eq`, `Thm1_lintegral_toLp` | `halfEnergy f = gagliardo 2 (N+1) (f ∘ toLp)`; integrals over `EuclideanSpace` = integrals over `Fin N → ℝ` | Transport between the two models of `ℝᴺ` (Toolkit fractional files use `Fin d → ℝ` with `eucDist`, the paper files use `EuclideanSpace`). The core should provide this bridge once | ~25 |
| `Thm1_U_le`, `Thm1_step`, `Thm1_ae_le` | De Giorgi iteration **in time** for level-set energy inequalities holding from a.e. `t₁` (averaging over `s ∈ (τₖ, τₖ₊₁)`) | Generic for "global in space, De Giorgi in time" `L² → L^∞` (Navier–Stokes partial regularity, SQG, porous media). Not covered by `Abstract/Parabolic` (which is local in space-time) | ~200 |
| `Thm1_sq_le_rpow` | `(v − (λ+δ))₊² ≤ δ^{−κ} (v − λ)₊^{2+κ}` | Chebyshev level-gap inequality of every De Giorgi step (the real-variable core of `DeGiorgi`'s Chebyshev lemma, with a real exponent) | 15 |

## Core results that almost fit

* `ClassicalSobolev.isoperimetric` — stated only on balls (and with `L¹` gradient on the right). Used
  its proof pattern verbatim with `eLpNorm_le_of_ae_eq_zero` on a convex set; the sup-norm diameter
  of the statement had to be converted to the `eucDist` diameter (`eucDist ≤ √m ‖·‖`), and
  `|Ω| ≤ (2D)^m` from `Real.volume_pi_closedBall`.
* `FractionalSobolev.eLpNorm_le_seminorm` / `lintegral_rpow_le_gagliardo` — the Sobolev inequality
  is exactly what is needed, but (i) on `Fin d → ℝ` with `ℕ+` dimension (transport needed), and
  (ii) **for `N = 1` the paper's route `Ḣ^{1/2} ⊂ L^{2N/(N−1)}` is unavailable** (`sp = d`).
  Choosing `s₀ = N/(2(N+1))` makes the Sobolev exponent `2 + 2/N` for every `N ≥ 1`, and then
  the only missing tool is the multiplicative interpolation `[u]²_{s₀} ≲ ‖u‖₂^{2(1−2s₀)} [u]_{1/2}^{4s₀}`
  (Toolkit only has the additive `seminorm_le_of_le`). No separate `N = 1` argument was needed.
* `FractionalSobolev.seminorm_rpow_eq_lintegral_translation` and `lintegral_min_rpow_div_eq` were
  reused for the split (the truncated kernel at scale `r`).
* `EllipticRegularity.tendsto_zero_of_recurrence` was used as is (after passing from `ℝ≥0∞`
  energies to reals; the energies are finite since `Uₖ ≤ 2 ‖θ(0)‖₂²`).

## Notes on the proof of Theorem 1

* No scaling argument: the constants are tracked, `M = √K ‖θ(0)‖₂ T^{−N/2}` with
  `K = 2 A^N b^{N²}`, `A = 4·2^{2/N} C_emb / c`, `b = 2^{1+2/N}`.
* The energies are taken on the window `(τₖ, T]` instead of `(τₖ, ∞)` (no infinite-time integrals).
* Only the `t₁ = 0` inequality (for `U₀` and finiteness) and the a.e.-`t₁` inequality (averaging
  step) of `LevelSetEnergy` are used, as in Basic.lean's design.
