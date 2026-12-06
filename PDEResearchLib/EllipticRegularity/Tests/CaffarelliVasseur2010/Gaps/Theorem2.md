# Gap log: Theorem 2, Córdoba–Córdoba, Corollary 4, Theorem 3

## Outcome

| Declaration | Status |
|---|---|
| `cordobaCordoba` | **proved** (no `sorry`) |
| `corollary4` | **proved**, through `theorem1` (other agent) and `BMO.memBMO_riesz` |
| `theorem2` | **proved** after fixes A and B′ (user-approved); standard axioms only |
| `theorem3` | **proved**; standard axioms only (`hA`, antisymmetry, is not used: `div u = 0` enters through `hLED`) |

Files: `Theorem2/` (`Theorem2`, `Thm2Algebra`, `Thm2Frame`, `Thm2FrameLimit`, `Thm2Reframe`,
`Thm2BMO`, `Thm2Prop9`, `Thm2Step`, `Thm2Iter`, `Thm2Holder`, `Thm2Main`; ≈ 3700 lines) and
`Theorem3/` (`Theorem3`, `Thm3Energy`, `Thm3Local`, `Thm3Patch`, plus `Thm3Cordoba`, `Thm3BMO`;
≈ 1000 lines). The sections below on the counterexample and on interface issues B–D record the
history; how each was resolved is in "How the proof goes" at the end.

## (History) `theorem2` was false: the mean of the drift was uncontrolled

The hypotheses bound only the BMO **seminorm** of `v(t)` on `B₁`. A drift that is constant in space has
seminorm `0`, but it moves `θ` arbitrarily fast, so a time-Hölder bound with constants depending only
on `N, C_v` cannot hold.

**Counterexample.** Fix `0 ≤ f ≤ 1` smooth with compact support and `f(0) = 1`. Let `h(t) = P_{t+2} ∗ f`
(the Poisson semigroup, so `∂ₜh = −Λh`). For `L > 0` set

  `θ(t, x) = h(t, x − L t e₁)`,  `v(t, x) = L e₁`.

Then `θ` is smooth and bounded (`M = 1`), and it solves `∂ₜθ + v·∇θ = −Λθ` classically. `v` is
measurable and `BMO.seminormOn (cube 0 1) (v t) = 0 ≤ C_v`. Testing the equation with `η²(θ − k)₊`,
and the extension `θ* = (P_{t+2+z} ∗ f)(x − Lte₁)` with `η²(θ* − k)₊`, gives `LocalEnergyDrift` as an
**identity**, for `θ` and for `−θ`. That is the computation of §3. It is valid here because `θ*` is
smooth up to `z = 0` with `−∂_zθ*|_{z=0} = Λθ`, and `div v = 0`.

If `g` satisfies the conclusion, `g(t, ·) = θ(t, ·)` on the open cube `B_{1/2}` for every
`t ∈ [−1/2, 0]` (both are continuous and agree a.e.). Take `p = (0, 0)` and `q = (−τ, 0)` with
`τ = L^{−1/2}`. Then

  `|g p − g q| = |(P₂ ∗ f)(0) − (P_{2−τ} ∗ f)(√L e₁)| → (P₂ ∗ f)(0) > 0` as `L → ∞`,

while `C · M · dist(p, q)^α = C τ^α → 0`. This contradicts the conclusion for every fixed `α, C`.

In the paper, the frame `x₀(s)` solves `ẋ₀ = ⨍_{x₀+B₄} v` and is **not** controlled by the BMO norm.
Step 3 sums `μ̃^{n−k} x_k(s)` from `k = 0`, so it needs `|ẋ₀|` bounded. That holds for a BMO norm
that includes the mean, and in Theorem 3 (`u ∈ L^∞(L²)`), but not for the seminorm alone.

**Fix A (needed).** Add the mean, as in (8)/Proposition 5:

```lean
(∀ t ∈ Set.Ioc (-1 : ℝ) 0, BMO.MemBMOOn (BMO.cube 0 1) (v t) ∧
  BMO.seminormOn (BMO.cube 0 1) (v t) + ‖⨍ x in BMO.cube 0 1, v t x‖ₑ ≤ ENNReal.ofReal Cv)
```

## Interface mismatches that block §7 even after Fix A

**B. `MemLp (θ t) 2` in Proposition 5 / Lemma 6 / Lemma 8 / Proposition 9.** These require
`∀ t, MemLp (θ t) 2`. §7 applies Proposition 9 to `θ̃_k = a_k F_k + b_k`, an affine renormalization
with `b_k ≠ 0` in general (centering the oscillation interval at 0). This is unavoidable: if `θ* ∈ [1, 3]`
on `Q*`, no positive multiple of `±θ` meets the hypotheses usefully. `a F + b ∉ L²` when `b ≠ 0`, and
no `L²` function can replace it. Its extension would agree with `a F* + b` on an open set of the
half-space, hence everywhere (harmonic functions are real-analytic), so its trace would be `aF + b`.
Theorem 2 itself assumes no `L²` bound at all, only `|θ| ≤ M`.
*Fix:* replace `∀ t, MemLp (θ t) 2` by `∀ t, MemLp (θ t) ⊤` (or `∃ M, ∀ t, ∀ᵐ x, |θ t x| ≤ M`).
This is invariant under `aθ + b`, rescaling and moving frames, and Toolkit's `poissonExtension` lemmas
(`abs_poissonExtension_le`, `harmonicOnNhd_poissonExtension`, `poissonExtension_le_of_ae_le`) hold for `q = ⊤`.
Outside `[−1, 0]`, `θ` can be redefined as `0`, because `LocalEnergy … a b` reads `θ t` only for
`t ∈ (a, b]`.

**C. `LocalEnergyDrift` and moving frames.** The cutoffs must be `ContDiff ℝ 2` jointly in `(t, p)`.
A frame `x(s)` built from a drift that is only measurable in time is Lipschitz, not `C²`. So
`η(t, p) = η'(t, p − x(t))` is not an admissible cutoff, and the invariance claimed in `Extension.lean`
("the class is invariant under the moving frames") is **not** immediate. It needs an approximation
lemma: the inequalities extend to cutoffs that are `C²` in `p` and `W^{1,∞}` in `t` (mollify in `t`,
pass to the limit). It also needs the drift term to be integrable, which Fix A provides
(`v ∈ L^p(B₁)` uniformly in `t`, by John–Nirenberg).

**D. ODE for the frames.** Mathlib's Picard–Lindelöf (`IsPicardLindelof`) needs a vector field that is
continuous in time; `s ↦ ⨍_{x+B₄} v(s)` is only measurable. There is no Carathéodory existence theorem
in Mathlib or the core. *Workaround (no ODE):* by Fix A and BMO, the means are bounded by some `K` at
each scale. On consecutive time intervals of length `≤ 1/K`, freeze the centre `x_j` and set
`ẋ(s) = ⨍_{x_j + B} v(s)`. The frame stays within distance 1 of `x_j`, so neighbouring-cube means differ
by `≤ C‖v‖_BMO`, and Proposition 5's `|⨍ (v − ẋ)| ≤ C₀` holds pointwise in time.

## Generic results proved here (core-gap candidates)

| Lean name | Statement | Why generic | Lines |
|---|---|---|---|
| `thm3_abs_taylor_le` | `∇G` `B`-Lipschitz ⇒ `|G(x+y) − G(x) − ∇G(x)y| ≤ B|y|²` | first-order Taylor with Lipschitz gradient (Mathlib has it only implicitly) | 20 |
| `thm3_abs_secondDiff_le` | `|2G(x) − G(x+y) − G(x−y)| ≤ 2B|y|²` | second differences, used for every `Λ^s` on `C²` | 12 |
| `thm3_fderiv_lipschitz`, `thm3_abs_sub_le` | `‖∇²f‖ ≤ B ⇒ ∇f` `B`-Lipschitz; `‖∇f‖ ≤ B ⇒ f` `B`-Lipschitz | glue for the mean value theorem | 12 |
| `thm3_integrable_mul_kernel` | `|F| ≤ A min(|y|², 1)` ⇒ `F(y)|y|^{−N−1}` integrable on `ℝᴺ` | integrability of the singular integral defining `Λ = (−Δ)^{1/2}` (any `(−Δ)^s`, `s < 1`, likewise) | 40 |
| `thm3_convex_remainder` | convex differentiable `φ`: `0 ≤ φ(b) − φ(a) − φ'(a)(b−a) ≤ (φ'(b) − φ'(a))(b−a)` | tangent-line bounds | 20 |
| `cordobaCordoba` | `Λ(φ∘f) ≤ φ'(f)Λf` for convex `C²` `φ` | the Córdoba–Córdoba inequality (README: core-gap candidate) | 80 |
| `thm3_seminorm_clm_comp_le` | `‖L∘f‖_BMO ≤ 2‖L‖ ‖f‖_BMO` | BMO of vector-valued functions; Toolkit has only `smul`, `add` | 20 |
| `thm3_seminorm_sum_le` | `‖∑ₖ fₖ‖_BMO ≤ ∑ₖ ‖fₖ‖_BMO` | same | 20 |

Reused: `BMO.memBMO_riesz`, `meanOsc_le_two_mul`, `seminormOn_add_le`, `seminormOn_const`,
`seminorm_congr_ae` (Toolkit); `integrableOn_norm_rpow_neg_ball` (PDE/RieszPotentialFourierTransform);
`integrableOn_norm_rpow_compl_closedBall`, `nontrivial_euclideanSpace`
(PDE/TaylorSubtractedExtensionGlobal).

Almost fit: `BMO.memBMO_riesz` is per component and complex-valued. The velocity `u = A R θ` is
`E`-valued, so the two helpers above were needed to pass to `‖u‖_BMO`.

## How the proof goes (design decisions)

**B′ (`L² + constants`).** The lemma statements were kept. `prop9_affine` (in `Thm2Prop9`) is
Proposition 9 for `aθ + c`, `a > 0`, `θ ∈ L²`: it repeats the proof of `proposition9` with the cores
`lemma6Core`/`lemma8Core` applied to `2ᵏaθ + (2ᵏc + 2 − 2^{k+1})` (`lvl_affine`), and the box
barrier for `θ` at the level `(2 − c)/a`. The level-shift identities `truncGradSq_add_const`,
`cutoffGradSq_add_const` turned out to exist already in `OscLemma6` (another agent); duplicates
were removed. No `L²` function is ever replaced by `θ + c`: the iteration keeps `Θ ∈ L²` and only
the *levels* `A`, `A + w` are affine.

**C (moving frames, time-dependent cutoffs).** Approximation of the frame, not of the cutoff.
`frame_shiftedIneq` (`Thm2Frame`) is the exact change of variables `(t₀ + rs, Y(s) + ry)` for a `C²`
frame `Y`; the cutoff `η(s, q)` is pulled back to `η((t−t₀)/r, (p − Y)/r)`, which is admissible.
For the Lipschitz frame `X = X₀ + ∫ m` this gives an inequality for `Θ(s, y) = θ(t₀ + rs, X(s) + ry)`
with the *shifted* cutoff `η(s, q − ((Y − X)/r, 0))` and frame velocity `Y'`. With `Yₙ` the
primitives of the mollified velocities `ρₙ ∗ m` (`Thm2Reframe`), `‖Yₙ − X‖_∞ ≤ ‖ρₙ ∗ m − m‖_{L¹} → 0`
and `Yₙ' → m` a.e.; `driftIneqAt_of_shiftedIneq` (`Thm2FrameLimit`) passes to the limit (Fatou for
the gradient term, dominated convergence for the others). Fatou needs the joint measurability of
`(s, q) ↦ ∇_q Θ*(s, q)`, proved by difference quotients (`measurable_fderiv_param`). Result:
`localEnergyDrift_reframe`.

**D (no ODE).** The frame centre is frozen at `0` at every step: `Y(σ) = −∫_σ^0 ρ ⨍_{B_{2ρ}} V(ρτ)dτ`.
By John–Nirenberg (`enorm_setAverage_sub_le_sqrt`: `|f_{Q'} − f_Q| ≤ K √(s/s') ‖f‖_{BMO(Q)}`),
`|Y| ≤ ρΛ`, `Λ = C₀ + Kρ^{−1/2}C_v`, and the new mean `⨍_{B₂}V'` is the difference of the means over
two cubes of side `2ρ` inside a cube of side `≈ ρΛ`, bounded by `2K√(1 + Λ/2) C_v`. With
`C₀ = Aρ^{−1/2}` (`A` depending on `K, C_v`) this is `≤ C₀`, and `ρ` small makes `|Y| ≤ 1/32`
(`thm2_constants`). So the paper's Cauchy–Lipschitz frame is not needed: one fixed centre per step
suffices, at the price of `C₀ ∼ ρ^{−1/2}` (harmless: `Φ`, `λ*` are chosen after `ρ`). The frames are
anchored at the final time (`Y(0) = 0`), so `|X_k(s) − x₀| ≤ k r_k Λ |s|` (Step 3 of the paper).

**Times outside `[−1, 0]`.** `LocalEnergyDrift` sees `θ(t)`, `v(t)` only for `t ∈ (a, b]`
(`LocalEnergyDrift.congr`), so `θ`, `v` are cut off to `0` outside (`cutTime`); the frame lemmas
then have global bounds.

**Hölder representative.** `g(p) = sup_k A_{p,k}` (`frameRep`); the levels at nested cylinders
are compared through a common point of positive measure (`FrameData.meet`). Since the cylinders
point backwards in time, the estimate between `p` and `q` uses the frames of the later point.

**Theorem 3.** Corollary 4 bounds `|θ(t)|` and `‖u(t)‖_{BMO}` for `t ≥ t₀/2`; `‖θ(t)‖₂ ≤ ‖θ(0)‖₂`
(`eLpNorm_le_initial`, level `0` for `±θ`) and `‖R_k g‖₂ ≤ ‖g‖₂` give
`∫_Q |u(t)| ≤ (∑|Aⱼₖ|)|Q|^{1/2}‖θ(0)‖₂` (`lintegral_velocity_le`), which bounds the means.
`thm3_local` applies Theorem 2 to `θ(τ + rs, x₀ + ry)`, `r = t₀/2`, at every point (the energy
inequalities come from `hLED` by `localEnergyDrift_reframe` with a constant frame);
`PatchData.holder_global` patches the local representatives (they agree on overlaps: continuous
and a.e. equal, `Measure.eqOn_open_of_ae_eq`).

**Pitfall found.** A `variable {θ : ℝ → E → ℝ}` line (with `local notation "E"`) inside a
`section` made later theorems elaborate with `Fin sorry` types *without any error message*; they
showed up only in `#print axioms`. Section variables now use `EuclideanSpace ℝ (Fin N)` explicitly.

## Generic results proved here (core-gap candidates, second batch)

| Lean name (file) | Statement | Why generic | Lines |
|---|---|---|---|
| `localEnergyDrift_reframe` (`Thm2Reframe`) + `frame_shiftedIneq`, `driftIneqAt_of_shiftedIneq` (`Thm2Frame`, `Thm2FrameLimit`) | the truncated energy inequalities with drift are invariant under `(t₀ + rs, X(s) + ry)`, `X` Lipschitz, drift `v − X'` | Galilean/scaling invariance of drift–diffusion De Giorgi classes; any critical drift problem | ≈ 1400 |
| `mollify`, `tendsto_integral_norm_mollify_sub`, `primitive` (`Thm2Reframe`) | `ρₙ ∗ m → m` in `L¹` and a.e. for bounded compactly supported `m`; `C²` primitives | time mollification of Lipschitz paths (Mathlib has the pieces only) | 150 |
| `measurable_fderiv_param` (`Thm2FrameLimit`) | `(s, q) ↦ ∇_q F(s, q)` measurable on an open set if `F` jointly measurable, differentiable in `q` | parametric measurability of derivatives; Mathlib only has `measurable_fderiv` for one fixed function | 40 |
| `poissonExt_comp_affine`, `poissonExt_add_const` (`Thm2Algebra`) | `(θ(c + r·))* = θ*((c,0) + r·)`; `(θ + c)* = θ* + c` for `θ ∈ Lᵖ` | affine covariance of the harmonic extension | 40 |
| `enorm_setAverage_sub_le_sqrt`, `enorm_setAverage_small_cube_le` (`Thm2BMO`) | `|f_{Q'} − f_Q| ≤ K (s/s')^{1/2} ‖f‖_{BMO(Q)}` for nested cubes | John–Nirenberg consequence (any exponent `< 1/N·p` works); Toolkit has `laverage_rpow_le` only | 120 |
| `seminormOn_cube_affine_le`, `memBMOOn_cube_affine`, `setAverage_cube_affine` (`Thm2BMO`) | BMO seminorm/membership/means under `x ↦ c + rx` on cubes | Toolkit has invariance only for the global seminorm | 120 |
| `FrameData.holder`, `FrameData.ae_eq` (`Thm2Holder`) | oscillation `≤ 2Mγᵏ` on backward frame cylinders of size `ρᵏ` with drift `≤ kρᵏΛ|s|` ⇒ Hölder representative, `α = log γ/(2 log ρ)` | the moving-frame Hölder engine (the core's `exists_holder_region` uses fixed centres) | 380 |
| `PatchData.holder_global`, `continuousOn_of_holder` (`Thm3Patch`) | uniform local Hölder representatives ⇒ global one | patching | 200 |
| `trace_bounds` (`Thm2Iter`) | bounds on `Θ*` in `B₁ × (0,1)` ⇒ same bounds for `Θ ∈ L²` a.e. on `B₁` | boundary values of the Poisson extension (via `tendsto_poissonExtension`) | 40 |
| `eLpNorm_le_initial`, `lintegral_velocity_le` (`Thm3Energy`) | `L²` decay from the level-0 energy inequality; `L¹(Q)` bound of `A R θ` | QG-specific glue; `‖R_k‖_{L²→L²} ≤ 1` reused from `FourierMultiplierL2.norm_multiplier_le` | 130 |

Reused: `proposition5`, `lemma6Core`, `lemma8Core`, `exists_level_small`, `lvl`, the box barrier
(`poissonExt_le_sub_boxBarrier`), `LocalEnergy.rescale`, `ext_rescale`, the scaling lemmas of
`OscScaling`, `lintegral_cube_rpow_le` (`Prop5Drift`), `tendsto_poissonExtension`, `harmonicOnNhd_poissonExtension`,
`poissonExtension_le_of_ae_le`, `BMO.laverage_rpow_le` (through `Prop5Drift`), `BMO.enorm_setAverage_sub_le`,
`corollary4`, `theorem1`, Mathlib's `ContDiffBump` mollifiers and `Measure.eqOn_open_of_ae_eq`.

Almost fit: `proposition9` (stated for `θ ∈ L²`) could not be applied to the normalized `θ̃`; its
proof was repeated for `aθ + c` using the cores (which are stated for affine images). The core's
De Giorgi–Hölder engine (`exists_holder_region`) assumes fixed centres.

## (History) Generic pieces listed as missing before the proof

1. **Invariances of `LocalEnergyDrift`** (and of `LocalEnergy`):
   (i) time translation and dilation `(t, x) ↦ (t₀ + rs, ry)`: every term scales by `r^{−N}`. This
   needs `poissonExt (f(r·)) p = poissonExt f (r p)` (Poisson-kernel homogeneity
   `P_{rz}(rx) = r^{−N}P_z(x)`), and change of variables on `upperHalfSpace` in `WithLp 2 (E × ℝ)`.
   About 400 lines.
   (ii) Moving frames: needs C above. About 300 lines, plus about 300 for the approximation lemma.
   (iii) `aθ + b` with `a > 0`: needs `poissonExt (aθ + b) = a·poissonExt θ + b` for bounded `θ`
   (`∫ P_z = 1`), with levels `k ↦ (k − b)/a`. About 100 lines.
2. **Hölder iteration along moving frames**: oscillation decay `(1 − λ*/2)ᵏ` on frame-shifted
   cylinders, summation of the displacements, and a Hölder representative from pointwise decay
   (Campanato style). The core's `exists_holder_region` uses fixed centres. About 500 lines.
3. **Frame construction**: Carathéodory ODE, or the piecewise frozen-centre construction in D.
   About 150 lines.
4. **Theorem 3 assembly** (once Theorem 2 is fixed):
   - `‖θ(t)‖₂ ≤ ‖θ(0)‖₂` from `LevelSetEnergy` at `λ = 0` for `θ` and `−θ`;
   - `‖u(t)‖₂ ≤ ‖A‖ ‖θ(t)‖₂`, since the Riesz multipliers are `L²` contractions (`norm_multiplier_le`);
     this bounds the means over cubes of side `r ≈ t₀`, which gives Fix A after rescaling;
   - patching the local Hölder representatives, with boundedness for far-apart points.
   About 300 lines.
