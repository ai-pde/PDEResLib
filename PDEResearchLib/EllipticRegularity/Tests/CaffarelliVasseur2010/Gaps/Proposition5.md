# Gap log: Proposition 5 (the local energy inequality (9))

> **2026-11-28:** this tree was migrated off the old Sobolev layer (`Sobolev/Legacy`); Toolkit names below are updated (`poissonExt` → `poissonExtension`, …). Mentions of `FractionalSobolev`, `ClassicalSobolev`, `Fin d → ℝ` and deleted bridges (`toEuc`, `ofRealL2`, `Thm1_gn_pi`, …) describe the situation when the gap was recorded; the full rename log is `Toolkit/FunctionSpaces/Sobolev/Design-Note/MIGRATION-CV2010-STATEMENTS-2026-11-28.tsv`.

## Outcome

| Declaration | Status |
|---|---|
| `proposition5` (`Proposition5.lean`) | **proved**, as stated (`N ≥ 2`), axioms `propext`, `Classical.choice`, `Quot.sound` |

No statement was changed. Proof: the cutoffs are time-independent (`η t = η`), so the `∂ₜη` term is
`0`. At each time `t ∈ (t₁, t₂] ⊆ (a, b]`, `lintegral_drift_le` gives

  `2 ∫ |η ∇η·v (θ−k)₊²| ≤ ∫_{z>0} |∇(η(θ*−k)₊)|² + ∫_{z>0} |∇η|²(θ*−k)₊² + C_T (K C₀)² ∫ |∇η|²(θ−k)₊²`.

Integrating this in time and absorbing the gradient term in `2 × LocalEnergyDrift` gives (9) with
`Φ = 3 + C_T (K C₀)²`. The paper's `ε` choice becomes a Young inequality with weight `C_T`. Files:
`Prop5Trace.lean` (87 lines), `Prop5Truncation.lean` (372), `Prop5Drift.lean` (250),
`Proposition5.lean` (123).

## Core-gap candidates (generic results proved here)

| Lean name | Statement | Why generic | Lines |
|---|---|---|---|
| `eLpNorm_trace_sq_le` (`Prop5Trace`) | **Trace + Sobolev** for `V ∈ C¹_c(ℝᴺ⁺¹)`, `N ≥ 2`: `‖V(·,0)‖²_{L^{2N/(N−1)}(ℝᴺ)} ≤ C ∫_{z>0} |∇V|²` | The trace embedding `Ḣ¹(ℝᴺ⁺¹₊) → L^{2N/(N−1)}(ℝᴺ)`. It chains three core results (`eLpNorm_le_seminorm`, `seminorm_two_sq_eq`, `homHsENormSq_restrict_le`) that the core never connects | ~55 |
| `toEuc_eq_ofRealL2` (`Prop5Trace`) | `toEuc (u ∘ toLp) = ofRealL2 u` in `L²(ℝᴺ; ℂ)` | Bridge between the two complexifications in `Fractional/L2` (`Fin d → ℝ`) and `HarmonicExtension` (`EuclideanSpace`). Any use of fractional Sobolev together with the extension needs it | 12 |
| `eLpNorm_trunc_sq_le` (`Prop5Truncation`) | **Trace inequality for truncations of the extension**: for `θ₀ ∈ L²`, `η ∈ C¹_c(ℝᴺ⁺¹)`, every `k`: `‖η(·,0)(θ₀−k)₊‖²_{L^{2N/(N−1)}} ≤ C (∫_{z>0} |∇(η(θ₀*−k)₊)|² + ∫_{z>0} |∇η|²(θ₀*−k)₊²)` | This is the README's gap "truncations `(θ* − k)₊` in `H¹` of the half-space". It is needed for every De Giorgi argument on the extension (Lemma 6 also needs it). Proof: apply the `C¹_c` version to `V = ψ_δ(z) η(·+δe) φ_c(θ₀*(·+δe) − k)`, with `φ_c` a `C¹` regularization of `s₊`, an upward shift by `δ` (`θ₀*` is smooth only for `z > 0`) and a cutoff `ψ_δ` below `z = −δ/2`. Then take `δ → 0` along a sequence on which `θ₀*(·,δ) → θ₀` a.e. (from `tendsto_poissonExtension` and convergence in measure), let `c → ∞`, and use Fatou for `L^q` norms. No `H¹(ℝᴺ⁺¹₊)` space is needed | ~200 |
| `softPos`, `hasDerivAt_softPos`, `contDiff_softPos`, `softPos_le`, `sub_one_le_softPos`, `abs_softPos_div_sub_le`, `norm_sq_le_trunc` | `φ = ∫₀ˢ smoothTransition`: `C¹`, `0 ≤ φ' ≤ 1_{s>0}`, `|φ(cs)/c − s₊| ≤ 1/c`, and the pointwise bound `|∇(η φ_c(F−k))|² ≤ 2|∇(η(F−k)₊)|² + 8|∇η|²(F−k)₊²` | A `C¹` regularization of the positive part with one-sided derivative control. This is the standard way to apply `C¹`-only tools (traces, chain rules) to truncations. Toolkit's `Classical/Truncation` does truncation in `W^{1,p}(U)` on bounded `U ⊆ Fin d → ℝ`, which does not apply to the half-space / extension setting | ~110 |
| `truncApprox`, `contDiff_truncApprox`, `hasCompactSupport_truncApprox`, `fderiv_truncApprox`, `setLIntegral_shift_le` | the shift-and-cut approximant is `C¹_c`, `∇V(p) = ∇W(p+δe)` on `z > 0`, and `∫_{z>0} f(p+δe) ≤ ∫_{z>0} f` | Generic "push a function that is smooth only in the open half-space to a `C¹_c` function on `ℝᴺ⁺¹`" device for trace arguments | ~70 |
| `contDiffAt_poissonExt`, `continuous_poissonExt_slice` | `θ₀*` is `C¹` on `z > 0`; `x ↦ θ₀*(x, z)` is continuous for every `z` | Small wrappers of `harmonicOnNhd_poissonExtension`; the core should export them | 20 |
| `measurable_poissonKernel`, `measurable_poissonExt_param` | `(z, x) ↦ P_z(x)` and `(t, p) ↦ θ(t)*(p)` are measurable when `(t, x) ↦ θ(t, x)` is | Needed for time integrals of extension energies (every parabolic use of the extension). The core has no measurability lemma for `poissonExtension` at all | 20 |
| `aemeasurable_cutoffGradSq` | `|∇η|²(θ₀* − k)₊²` is a.e.-measurable on the half-space | Measurability for half-space integrals of the extension | 10 |
| `lintegral_cube_rpow_le` (`Prop5Drift`) | **`Lᵖ` bound on a cube from BMO**: `(∫_{B₂} |f|^{2N})^{1/2N} ≤ K (‖f‖_{BMO(B₂)} + |f_{B₂}|)` (vector-valued `f`) | `laverage_rpow_le` bounds only the oscillation `f − f_Q`. Adding the mean (Minkowski plus `|Q|^{1/p}`) is the form used in practice (`v ∈ BMO ⇒ v ∈ L^p_loc`). It should be a corollary in `Toolkit/BMO/JohnNirenberg`, for general cubes and `p` | ~50 |
| `two_mul_le_add_sq` | Young `2xy ≤ c⁻¹x² + c y²` in `ℝ≥0∞` | Elementary absorption step of every energy estimate in `ℝ≥0∞` form | 25 |
| `enorm_drift_le`, `norm_pt_zero` | `|η ∇η·(w,0) f²| ≤ |ηf| · |∇η| f · 1_{B₂}|w|` (since `tsupport η ⊆ box 2`); `‖(u,0)‖ = ‖u‖` in `WithLp 2 (E × ℝ)` | Mostly paper-specific bookkeeping | 30 |

## Core results that almost fit

* `homHsENormSq_restrict_le` (trace inequality) is stated for `C¹_c` functions only. As its own
  docstring and the README warn, the truncation `η(θ*−k)₊` is not covered. The regularization above
  was the bulk of the work (~250 of 830 lines).
* `FractionalSobolev.eLpNorm_le_seminorm` is on `Fin d → ℝ` with `d : ℕ+` and in Gagliardo form, while
  the trace inequality is on `EuclideanSpace` with the Fourier `Ḣ^{1/2}` norm of `ofRealL2`. The fix was:
  transport by `PiLp.volume_preserving_toLp`, convert with `seminorm_two_sq_eq`, and identify
  `toEuc (u ∘ toLp)` with `ofRealL2 u` (`toEuc_eq_ofRealL2`). The `ℕ+` dimension was handled with
  `obtain ⟨d, rfl⟩ : ∃ d : ℕ+, (d : ℕ) = N`. That worked without friction, since
  `EuclideanSpace ℝ (Fin ↑d)` unifies with `EuclideanSpace ℝ (Fin N)`.
* `tendsto_poissonExtension` gives `L²` boundary convergence. A.e. convergence along a sequence came from
  Mathlib (`tendstoInMeasure_of_tendsto_eLpNorm`, `TendstoInMeasure.exists_seq_tendsto_ae'`).
* `BMO.laverage_rpow_le`: used as is. Only the mean had to be added (above).
* Time-integrated energies need joint measurability in `(t, p)` to split `∫⁻ₜ (f + g)`. The proof
  uses measurability of the cutoff terms only, so `t ↦ ∫ |∇(η(θ*−k)₊)|²` (an `fderiv` of a
  parameter-dependent function) never has to be measurable.

## Lean pitfall (not a math gap)

`variable {η Θ : P → ℝ}` with `P` a `local notation` that mentions the section variable `N`
silently turns every theorem that uses these variables into `sorry`: only a "declaration uses
`sorry`" warning, no error. Explicit binders in each statement avoid it. Agents writing helpers in
this folder should know this.
