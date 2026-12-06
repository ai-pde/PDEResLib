# Gap log: §4–6 (Lemma 6, Lemma 8, Proposition 9)

> **2026-11-28:** this tree was migrated off the old Sobolev layer (`Sobolev/Legacy`); Toolkit names below are updated (`poissonExt` → `poissonExtension`, …). Mentions of `FractionalSobolev`, `ClassicalSobolev`, `Fin d → ℝ` and deleted bridges (`toEuc`, `ofRealL2`, `Thm1_gn_pi`, …) describe the situation when the gap was recorded; the full rename log is `Toolkit/FunctionSpaces/Sobolev/Design-Note/MIGRATION-CV2010-STATEMENTS-2026-11-28.tsv`.

## Outcome

| Declaration | Status |
|---|---|
| `proposition9` (`Oscillation.lean`) | **proved from** `lemma6Core` and `lemma8Core`, statement unchanged |
| `lemma6`, `lemma8` (`Oscillation.lean`) | **proved from** `lemma6Core` and `lemma8Core` (case `a = 1`, `c = 0`), statements unchanged |
| `lemma6Core` (`Oscillation.lean`) | **proved** (`lemma6_main`, `OscLemma6.lean`), statement unchanged |
| `lemma8Core` (`Oscillation.lean`) | **proved** (`lemma8_main`, `OscLemma8.lean`), statement unchanged |
| all helper files `Oscillation/Osc*.lean` | **proved**, no `sorry`; `#print axioms` of `lemma6Core`, `lemma8Core`, `lemma6`, `lemma8`, `proposition9`: `propext`, `Classical.choice`, `Quot.sound` |

No statement was changed. None of the three statements is false. Two points needed care:

1. **Proposition 9 applies Lemmas 6 and 8 to `θ̃_k = 2ᵏ(θ − 2) + 2`, which is not in `L²`**: `ext θ̃_k`
   is not `θ̃_k*` (the Bochner integral of a non-integrable function is `0`). So the cores are stated
   for affine images `u = a θ + c` (`a > 0`) of an `L²` solution `θ`, with every hypothesis written
   with `a * ext θ q + c`. (9) for `θ` at all levels is (9) for `u` (rescale the level, multiply by
   `a²`).
2. **Proposition 9 needs the `L^∞` bound of Lemma 6 beyond `B_{1/16}`**: `θ* ≤ 2 − λ*` must hold up to
   the lateral faces of `Q*_{1/16}`, where the harmonic measure of `B_{1/16}` is only about `2^{−N}`.
   The paper's chain of scales (Lemma 8 at scale `1/4`, Lemma 6 at scale `1/16`) gives the trace
   bound only on `B_{1/16}`. So `lemma6Core` concludes on `(−1, 0] × B₂` (the same proof with cubes
   `B_{2+2^{−k}}`). This gives `θ ≤ 2 − μ` on `B_{1/8}`, and the box barrier on `B*_{1/8}` gives
   `θ* ≤ 2 − μβ ≤ 2 − λ*` on `Q*_{1/16}`.

Further deviations in the proof of Proposition 9 (`proposition9`):
* **Rescaling multiplies `Φ`.** Rescaling by `r ≥ 1` turns (9) with `Φ` into (9) with
  `r max(Φ, 0)` (`LocalEnergy.rescale`): the boundary term `∫∫|∇η|²θ²` scales like `r^{N−1}`, the
  others like `r^N`. The cores are used with `Φ' = 16 max(Φ, 0)`.
* **Choice of `k₀`.** The paper's "else `θ̃*_{K₊} < 0` a.e." branch is replaced by a contradiction
  (`exists_level_small`). The sets `{θ̃*_k ≤ 0}` grow by `δ₁` at each step and cannot exceed
  `|Q*₄|`.
* **The paper's barriers `b₁, b₂, b₃` have discontinuous boundary data** (`2` on the sides, `0` or
  `2 − ε` on the bottom). The maximum principle then needs exceptional (polar) boundary sets.
  They are replaced by continuous explicit barriers (`boxBarrier`, `sideBarrier`), which works
  because `θ* ≤ 2` in the whole box.

## Core-gap candidates (generic results proved here)

| Lean name (file) | Statement | Why generic | Lines |
|---|---|---|---|
| `le_zero_of_harmonicOnNhd_of_limsup` (`OscMaxPrinciple`) | **Weak maximum principle, `limsup` form**: `U` bounded open in a finite-dimensional real inner product space, `w` harmonic in `U` (Mathlib `HarmonicOnNhd`), `∀ y ∈ ∂U, ∀ ε > 0, w ≤ ε` near `y` in `U` ⇒ `w ≤ 0` in `U` | The textbook maximum principle in the form needed for Poisson integrals of `Lᵖ` data, which have no pointwise boundary values. PDE/Basics/Laplace has many maximum principles, but all assume `u ∈ C(Ω̄)` and live on `EuclideanSpace ℝ (Fin n)` (`Heat.E n`), not on `ℝᴺ × ℝ = WithLp 2 (E × ℝ)` | 60 |
| `iteratedFDeriv_two_eq_deriv_deriv_line`, `IsLocalMax.laplacian_nonpos`, `laplacian_norm_sq` (`OscMaxPrinciple`) | `D²f(p)(e,e) = (d/dt)² f(p+te)`; second-derivative test `Δv ≤ 0` at a local max; `Δ‖x‖² = 2 dim` — all on a general inner product space | PDE has these only on `Heat.E n` (`Heat.local_max_implies_laplacian_nonpos`), and Mathlib has none of them | 80 |
| `laplacian_eq_sum_lines`, `pBasis` (`OscBarrier`) | `Δf = Σᵢ ∂²_{xᵢ} f + ∂²_z f` on `ℝᴺ × ℝ`, via `OrthonormalBasis.prod` | Computing the Laplacian of explicit functions on the extension space. The core's harmonicity results all go through the Poisson kernel | 20 |
| `boxBarrier`, `harmonicAt_boxBarrier`, `boxBarrier_mem_Icc`, `boxBarrier_eq_zero_of_abs_eq`, `boxBarrier_eq_zero_of_top`, `boxBarrier_ge` (`OscBarrier`) | `Πᵢcos(πxᵢ/2a)·sinh(κ(h−z))/sinh(κh)`, `κ = π√N/2a`: harmonic, in `[0,1]` on the box, `0` on the lateral and top faces, `≥ c > 0` on every smaller box | An explicit harmonic barrier for boxes. It is the standard way to make "harmonic in a box with given side values" quantitative without solving a Dirichlet problem | 150 |
| `sideBarrier`, `harmonicAt_sideBarrier` (`OscBarrier`) | `exp(α(σxᵢ−s))·cos(α(z−m))`, `σ² = 1`, is harmonic | Exponentially decaying lateral barrier (separation of variables). It replaces the paper's series `b₂` | 70 |
| `poissonKernel_le_of_le_norm` (`OscPoisson`) | `P_z(w) ≤ c_N z/ρ^{N+1}` for `|w| ≥ ρ` | Explicit pointwise tail bound. The core's `exists_poissonKernel_le_mul_of_le_norm` gives only an existential integrable `B`, without sign or bound, so `|B|` and this lemma were needed | 15 |
| `exists_poissonExt_le_of_ae_le_ball`, `eventually_poissonExt_le` (`OscPoisson`) | **Local boundary maximum principle**: `θ ∈ L²`, `θ ≤ M` a.e. on `B(x₀,r)` ⇒ `Θ(x,z) ≤ M + Kz` for `|x−x₀| < r/2`, i.e. `limsup_{p→(x₀,0)} Θ ≤ M` | The core has only the global `poissonExtension_le_of_ae_le`. The local version is what every comparison argument for the extension needs. Proof: split at `B(x₀,r)` and use `θ ≤ (1+θ²)/2` on the far part (no Hölder needed) | 120 |
| `poissonExt_le_add_of_box`, `poissonExt_le_sub_boxBarrier`, `frontier_openBox_cases`, `openBox` and its topology (`OscPoisson`) | **Comparison on boxes**: `V` harmonic, `θ* ≤ V` on the lateral and top faces, `V ≥ κ` on the bottom, `V ≥ M ≥ θ*` at the bottom edges, `θ ≤ g + κ` a.e. on the bottom ⇒ `θ* ≤ g* + V` in the box; the special case `θ* ≤ M − μβ` | Perron-type comparison for Poisson integrals. It is Steps 4–5 of Lemma 6 and the `b₃` step of Proposition 9, and it is reusable for any De Giorgi or Harnack argument on the extension | 150 |
| `poissonExt_sub`, `poissonExt_const_mul`, `poissonExt_nonneg` (`OscPoisson`) | linearity and positivity of `θ ↦ θ*` | Trivial but missing from the core | 25 |
| `poissonKernel_smul`, `poissonExt_comp_smul` (`OscScaling`) | `P_z(rv) = r^{−N}P_{z/r}(v)`; **scale invariance** `(θ(·/r))* = θ*(·/r)` | Basic scaling of the extension. Every rescaling argument (Theorem 2, Proposition 9) needs it | 40 |
| `lintegral_comp_smul_addHaar`, `setLIntegral_smul_comp_inv_smul`, `ae_of_ae_comp_inv_smul`, `lintegral_E_comp_inv_smul`, `lintegral_H_comp_inv_smul`, `lintegral_Ioc_comp_inv_mul` (`OscScaling`) | `∫⁻ f(rx) dμ = |r|^{−d}∫⁻ f dμ` for Haar `μ`, its set-integral form `∫⁻_{rS} f(·/r) = rᵈ∫⁻_S f`, and a.e. statements under dilations | Mathlib has the Bochner versions (`integral_comp_smul`) and `addHaar_smul`, but no `lintegral` version | 70 |
| `instIsAddHaarTimeP`, `instIsAddHaarTimeE` (`OscScaling`) | `volume` on `ℝ × E` and on `ℝ × (E × ℝ)` is additive Haar | Not found by instance search (it needs `show (Measure.prod volume volume).IsAddHaarMeasure`). Time–space cylinders need it everywhere | 6 |
| `measurable_ext` (`OscScaling`) | `(t,p) ↦ θ(t)*(p)` is measurable | Duplicate of `measurable_poissonExt_param` in `Prop5Drift` (both were written in parallel). The core should provide one | 20 |
| `exists_wkpU_of_contDiffOn`, `gradNormW1_le_of_weakDeriv` (`OscSobolev`) | **`C¹(U)` with `L²` gradient ⊂ `W^{1,2}(U)`**: `u` measurable, `C¹` on the bounded open `U`, bounded on `U`, `∫_U ‖Du‖² < ∞` ⇒ an element of `WkpU d 1 2 U` whose weak derivatives are the classical ones; `\|Dw\| ≤ √d ‖Du‖` a.e. | This is the gap noted for Appendix A (a smooth function with `L²` gradient is a Sobolev function, no regularity across `∂U`). PDE has `contDiffOnElem` (needs **bounded** derivatives, gives `W^{1,∞}`) and `closureElem` (needs `Cⁿ(Ū)`); neither applies to `θ*`, whose gradient blows up at `z = 0` | 90 |
| `τE`, `measurePreserving_τE`, `τL`, `boxΩ`, `lintegral_openBox_eq_τE`, `volume_openBox_eq_τE` (`OscSobolev`) | The measure-preserving linear identification `Fin (N+1) → ℝ ≃ ℝᴺ × ℝ = WithLp 2 (E × ℝ)` and the transport of integrals and level sets on boxes | The Sobolev library lives on `Fin d → ℝ`, the extension on `WithLp 2 (EuclideanSpace × ℝ)`; every Sobolev statement about `θ*` needs this transport | 110 |
| `dg_box` (`OscSobolev`) | **De Giorgi's isoperimetric inequality on boxes of `ℝᴺ × ℝ`**: `ω` measurable, `C¹` and bounded on `B = (−r,r)ᴺ × (0,h)`, `∫_B‖∇ω‖² < ∞` ⇒ `\|{ω≤0}\|\|{ω≥1}\| ≤ C_N (2max(r,h))^{N+2} (∫_B‖∇ω‖²)^{1/2} \|{0<ω<1}\|^{1/2}` | `appendixA` transported to the extension space; the form every De Giorgi second lemma for the extension needs | 90 |
| `measurable_fderiv_family` (`OscMeasurable`) | **Joint measurability of parametric derivatives**: `f : α → F → ℝ` jointly measurable, `f a` differentiable on an open `U` ⇒ `(a, p) ↦ D(f a)(p)` (zero off `U`) measurable | Mathlib has `measurable_fderiv` for one function only. Needed for Chebyshev in time on energy slices `t ↦ ∫ \|∇U(t)\|²` | 70 |
| `hasDerivAt_max_sq`, `line_trace`, `trace_le_bulk`, `lintegral_openBox` (`OscTrace`) | `d/ds (s₊²) = 2s₊`; **local trace inequality for truncations of the extension**: `∫_{B_ρ}(u−k)₊² ≤ (1/h + 1/λ)∫_{B_ρ×(0,h)}(U−k)₊² + λ∫_{B_ρ×(0,h)} 1_{U>k}\|∇U\|²` for `U = aθ*+c`; Tonelli on boxes | The core's trace inequality is global (`Ḣ^{1/2}`, `C¹_c` functions); local De Giorgi arguments need the local `L²` trace bound for truncations | 200 |
| `bump1`, `cubeCut`, `boxCut`, `cutG`, `norm_fderiv_cubeCut_le`, `exists_fderiv_bound` (`OscCutoff`, `OscL8Setup`) | Smooth cube/box cutoffs `1` on `[−r,r]ᴺ`, supported in `[−r',r']ᴺ`, `‖∇‖ ≤ N sup\|φ'\|/(r'−r)`; a `C¹_c` cutoff has a bounded gradient | Toolkit's `exists_cutoff_euclidBallAt` is for balls in `Fin d → ℝ`; De Giorgi on cubes needs cube cutoffs with explicit gradient bounds | 300 |
| `le_of_ae_le_restrict`, `energy_avg` (`OscEnergy`, `OscLemma6`) | **Averaging an a.e.-`t₁` energy inequality**: `X ≤ 2 bot(t₁) + 2R` a.e. on `J` ⇒ `X ≤ \|J\|⁻¹ 2∫_J bot + 2R` | Every parabolic De Giorgi argument with energy inequalities valid for a.e. initial time | 80 |
| `lintegral_poissonKernel_sq_le`, `abs_poissonExt_le_sqrt`, `lintegral_poissonExt_rpow_le`, `exists_seq_poissonExt_tendsto_ae`, `ae_le_of_poissonExt_le` (`OscEnergy`) | `‖P_z‖₂² ≤ c_N z^{−N}`, `\|g*(x,z)\| ≤ √(c_N z^{−N})‖g‖₂`; bulk `L^q` bound `∫_{0<z<h}∫\|g*\|^q ≤ h∫\|g\|^q`; a.e. boundary values along a sequence `zₙ → 0⁺`; `θ* ≤ M` on `S × (0,h)` ⇒ `θ ≤ M` a.e. on `S` | Elementary Poisson-extension facts missing from the core | 150 |
| `lintegral_rpow_le_interp` (`OscEnergy`) | **Interpolation** `∫\|f\|^{2+2/N} ≤ (∫f²)^{1/N}‖f‖²_{2N/(N−1)}` | Hölder; the step `L^∞L² ∩ L²L^{2N/(N−1)} ⊂ L^{2+2/N}` of every parabolic De Giorgi iteration | 40 |
| `harmonicAt_finset_sum` (`OscLemma6`) | finite sums of harmonic functions are harmonic | Mathlib has `HarmonicAt.add` only | 10 |
| `lintegral_volume_slice`, `lintegral_time_space`, `lintegral_time_P`, `lintegral_time_setE` (`OscL8Steps`, `OscEnergy`, `OscLemma8`) | Tonelli on time–space cylinders and for slices `∫_J \|{p : (t,p) ∈ S}\| = \|S ∩ (J × P)\|` | Chebyshev in time | 50 |
| `time_induction` (`OscL8Steps`) | **Time stepping**: a property propagating over time steps `≤ δ` from good times, with bad times of measure `< δ/3`, holds at all good times after `t₀` | The "continuous induction in time" of every second De Giorgi lemma (paper: the sequence `tₙ`) | 40 |

Paper-specific (not gaps): `LocalEnergy.mono`, `LocalEnergy.rescale`, `truncGradSq_comp_smul`,
`cutoffGradSq_comp_smul`, the cylinder scaling lemmas (`smul_cylStar`, `lintegral_cylStar_comp_smul`,
...), `lvl`, `exists_level_small`, and the assembly of `proposition9`.

Core results that almost fit:
* `Laplace.*` maximum principles (PDE/Basics/Laplace): they need `C(Ω̄)` and use `Heat.E n`. Our
  comparison functions are only `limsup`-bounded at the boundary, and they live on `WithLp 2 (E × ℝ)`.
* `poissonExtension_le_of_ae_le`: global only (`θ ≤ M` everywhere ⇒ `Θ ≤ M`). The local version was needed.
* `exists_poissonKernel_le_mul_of_le_norm`: an existential `B` with no sign and no `L^∞` bound.

Further core results that almost fit (for the two cores):
* `EllipticRegularity.tendsto_zero_of_recurrence` / `exists_eq_zero_of_level_radius` (and PDE's
  `DeGiorgi.tendsto_zero_of_le_mul_rpow`) were **not usable** for Lemma 6: the paper's recurrence
  `A_k ≤ C₀ᵏ A_{k−3}^{1+1/N}` has a **lag of 3** and is coupled to a side induction (the support
  property (12) and the comparison (14) at each step). We prove the explicit bounds
  `A_k ≤ μ^{N max(k, K₀)}` by strong induction instead (`lemma6_induction`). Core-gap candidate: a
  lagged recurrence lemma with an auxiliary invariant.
* `Thm1_parabolic` / `Thm1_lintegral_rpow_le_mul_halfEnergy` were **not used**: the energy controls `∫_{z>0}|∇(η(U−k)₊)|²`, which
  gives the trace in `L^{2N/(N−1)}` (`eLpNorm_trunc_sq_le`), not the Gagliardo energy of the trace;
  the space-time step is then Hölder (`lintegral_rpow_le_interp`).
* `appendixA` is on `Fin m → ℝ` with `WkpU`: it needed the transport `τE` and the `W^{1,2}` element
  `exists_wkpU_of_contDiffOn` (rows above).
* `PDE`'s `contDiffOnElem` (`W^{1,∞}`, bounded derivatives) almost fits `exists_wkpU_of_contDiffOn`.

## How the cores are proved

**`lemma6Core`** (`OscLemma6.lean`, `lemma6_main`): the paper's Steps 3–7 on the cubes
`B_{2+2^{−k}}` (conclusion on `B₂`, see Outcome point 2). Levels `C_k = 2 − λ(1 + 2^{−k})`, box cutoffs
`η_k` (`OscCutoff`), heights `δ^{k+1}`, time intervals `[−1 − 2^{−k}, 0]`; the induction hypothesis
is (11a) the boundary `L²` bound, (11b) the gradient bound, (12) the support property, all with the
explicit bound `μ^{N max(k, K₀)}`. Step 4: (9) averaged over `t₁ ∈ (−4, −2)` (`init_bound`) and the
box barrier with `κ = −c` (`support_init`). Step 5: the comparison `poissonExt_le_add_of_box` on
`B_{ρ_{k+1}} × (0, δ^{k+1})` with the lateral barrier `sideSum` (sums of `sideBarrier`s), giving
(14) and (12) at `k + 1` (`propagation`). Steps 6–7: (9) averaged over `(−1 − 2^{−k+1}, −1 − 2^{−k})`
(`energy_avg`), the trace–Sobolev bound and Hölder (`lintegral_trace_rpow_le`), Chebyshev at
consecutive levels (`cheb_bound`), and the bulk via (14) (`bulk_le_trace`) (`recurrence`).
Lemma 7: `exists_delta`, `exists_mu`, `rec_numerics` (`K₀ = 6N + 6`).

**`lemma8Core`** (`OscLemma8.lean`, `lemma8_main`; ingredients in `OscL8Setup`, `OscL8Steps`,
`OscSobolev`, `OscTrace`). Deviations from the paper's §5, which is sketchy here:
1. **The De Giorgi box.** The paper applies Appendix A on `B*₁` but uses the half-measure hypothesis
   on `Q*₄`, which says nothing about `B*₁`. We work on `Ω = (−r, r)ᴺ × (0, r)`,
   `r = 4 − 1/(2(N+1))`, so `|Ω| ≥ (7/8)|B*₄|` (Bernoulli) and a good `t₀ ≤ −1` with
   `|A(t₀)| ≥ |B*₄|/12` exists (`exists_t0`).
2. **`U` is not bounded below and `∇U ∉ L²`.** Appendix A is applied to `ψ(U)`,
   `ψ(s) = s + φ(−s)` (`psiL`): bounded, `C¹`, the same sets `A, B, C`, and `|∇ψ(U)| ≤ 1_{U>−1}|∇U|`,
   controlled by (9) at level `−1` (`dg_step`).
3. **Boundary and bulk.** Bulk to boundary (the paper's `∫θ₊² ≤ √K √∫θ*₊²`) is the local trace
   inequality `trace_le_bulk` (`clean_bound`); boundary to bulk (the paper's FTC in `z` near the
   bottom) is replaced by the box barrier: `∫_{B₁}u₊² ≤ η₀` ⇒ `U ≤ 1/2` on a fixed box `R`
   (`exists_region`), hence `|A(t)| ≥ |R|/2` (`As_ge`).
4. **Time propagation** with nested radii (omitted in the paper): (9) at level `0` with a cutoff
   `1` on `B₁`, supported in `B₂`, and the trace bound on `B₃` (`prop_step`); the paper's sequence
   `tₙ` is `time_induction` (steps `δ*/3`, bad times of measure `≤ 3σ²/4 < δ*/3`).
5. **Constants.** With `σ = √ε₁`: `K = 4E₀/σ²`, `γ = σ¹²`, `δ₁ = σ¹⁴/4`, `λ = η₀σ²/16E₀`
   (`clean_numerics`); for `σ ≥ σ*` the bound is trivial (`lemma8_trivial`, everything is `≤ 1`).
   The last step (the paper's FTC in `z` for `∫_{Q₁}(θ − 1)₊²`) is `trace_le_bulk` at level `1` with
   `λ = σ` (`cyl_le`).

## Line counts

`Oscillation/`: `Oscillation.lean` 360, `OscMaxPrinciple.lean` 183, `OscBarrier.lean` 316,
`OscPoisson.lean` 364, `OscScaling.lean` 464, `OscCutoff.lean` 346, `OscEnergy.lean` 453,
`OscLemma6.lean` 1744 (since split into `OscLemma6Setup.lean` 878 + `OscLemma6.lean` 895), `OscMeasurable.lean` 150, `OscSobolev.lean` 364, `OscTrace.lean` 238,
`OscL8Setup.lean` 765, `OscL8Steps.lean` 435, `OscLemma8.lean` 470 (total ≈ 6650).
