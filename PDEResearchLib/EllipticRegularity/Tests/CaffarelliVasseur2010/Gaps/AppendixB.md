# Gap log: Appendix B (Theorem 10, `C^α ⇒ C^{1,β}`)

## Outcome

`theorem10` (`AppendixB.lean`) is **proved**. Its statement is unchanged, and `#print axioms` gives
`propext, Classical.choice, Quot.sound`. No `sorry` remains in `AppendixB.lean` or any `AppB*.lean` file.
The proof follows the paper, with no abstract semigroup layer: Duhamel is derived directly for the
Poisson kernel from `IsWeakSolution`, using smooth (`ContDiff ℝ ∞`) test functions.

| Step | Lean | File(s) | Lines |
|---|---|---|---|
| Shared definitions: `BddHolderOn`, `HolderRepr`, `gradP`, `freeTerm`, `duhamelTerm` | — | `AppBDefs` | 60 |
| Duhamel / mild formula in a Galilean frame, from the weak formulation | `eq_freeTerm_sub_duhamelTerm` | `AppBDuhamel*` (8 files) | 2632 |
| Riesz on `C^α`: `u = A R θ` has a bounded `C^{α'}` representative, `α' < α` | `appB_velocity_holder` | `AppBRiesz`, `AppBRieszHolder` | 604 |
| Potential estimates: first order (`2α<1`) and second order (`1<2α<2`) | `potential_first`, `potential_second` | `AppBPotential*` (3 files) | 1079 |
| Free term `P_{t−t₁} ∗ b` in a frame: Lipschitz and `C^{1,1}` second differences | `freeTerm_bounds` | `AppBFree` | 264 |
| Zygmund: second differences `O(|v|^{1+γ})` give `C^{1,γ}` | `exists_contDiffOn_one_and_fderiv_holder` | `AppBZygmund`, `AppBZygmundCore` | 435 |
| Uniform `L²` bound (energy monotone for `C^γ` solutions) | `appB_L2_uniform` | `EnergyInequality/` (6 files) | 2178 |
| Galilean change of variables, rest-frame source bounds, bootstrap steps `C^α ⇒ C^{2α}` and `C^α ⇒ C^{1,β}` | `appB_holder_step`, `appB_c1beta_step` | `AppBSteps` | 582 |
| Iteration and final assembly | `qg_step`, `theorem10` | `AppendixB` | 124 |
| **Total** | | | **≈ 7960** |

## Remarks on the statement

1. **Uniform `L²` bound (deviation from the paper, true but costly).** The paper assumes
   `θ ∈ L^∞(0, ∞; L²)`. `IsWeakSolution θ u (θ 0) T` only gives an `L^∞(0, T; L²)` bound for each `T`
   separately. Theorem 10's constant is uniform on `(t₀, ∞)`, and it needs `sup_t ‖u(t)‖_∞ < ∞`, which
   needs `sup_t ‖θ(t)‖₂ < ∞`. This is true: the energy is nonincreasing once `θ` is `C^γ`, by the
   Constantin–E–Titi commutator plus the finite `Ḣ^{1/2}` energy. But it costs about 2200 lines
   (`EnergyInequality/`). Adding `∃ K, ∀ t > 0, ‖θ t‖₂² ≤ K` as a hypothesis would remove that file group.
2. `hA` (antisymmetric `A`) is not used. `div u = 0` comes from the divergence clause of
   `IsWeakSolution`.
3. Normalisation check (task step 1): `lapConst N` is the Poisson-kernel constant. So
   `(P_ε ∗ ψ − ψ)/ε → −Λψ` (`tendsto_poissonConv_sub`), `Λ` has symbol `2π|ξ|` in Mathlib's
   convention, and the semigroup of `∂ₜ + Λ` is exactly `P_t`. No rescaling `κ` is needed.
4. Paper's sloppy step: the "slice cancellation of `∇ₓP̃` on `B_{10h}`" (slices centred at `x₀`
   vs `x₀ + he`). It is replaced by the subtraction at the kernel centre built into `duhamelTerm` and
   slice-by-slice estimates with the moments `∫|∇ₓP_τ||z|^β = c τ^{β−1}`. The strip `T_h` analysis
   is absorbed the same way.
5. "From the Riesz transform `u` is also `C^α`" (paper) needs the uniform `L²` bound for the time
   regularity. `u(t) − u(s) = AR(θ(t) − θ(s))` is controlled by interpolation between `L²` and
   `C^{α''}`, and only exponents `α' < α` are reached. The bootstrap accounts for this
   (`C^a ⇒ C^{5a/4}`).
6. Cross-folder dependency: `AppBDuhamelLambda` imports `Thm3Cordoba.lean` (another area's helper
   file) for `thm3_abs_secondDiff_le`, `thm3_fderiv_lipschitz` and `thm3_integrable_mul_kernel`.

## Core-gap candidates (generic results proved here)

### Abstract layer: none

The abstract C₀-semigroup layer was not built, at the user's request. The concrete Duhamel derivation
below is what such a layer would provide for `∂ₜ + c·∇ + Λ`.

### Fractional heat (Poisson) semigroup: Toolkit/Sobolev/Fractional/PoissonExtension

| Lean name | Statement | Why generic | Lines |
|---|---|---|---|
| `AppBDuhamelKernel.*` (`dtP`, `hasFDerivAt_poissonKernel`, `abs_dtP_le`, `norm_gradP_le`, `poissonKernel_scale`, `gradP_scale`, `integral_poissonKernel_mul_rpow`, `integral_norm_gradP_mul_rpow`, `integral_gradP`, `gradP_neg`) | derivatives of `P_τ(z)` in `τ` and `z`, pointwise bounds, scaling, moments `∫P_τ|z|^α = cτ^α`, `∫|∇P_τ||z|^α = cτ^{α−1}`, `∫∇P_τ = 0` | Toolkit has `poissonKernel` but no derivatives at all | 410 |
| `tendsto_poissonConv_sub`, `integral_dtP_mul`, `integrable_fracLap`, `exists_secondDiff_bound` | `(P_ε∗ψ − ψ)/ε → −Λψ`, `∂_τ(P_τ∗ψ) = −P_τ∗Λψ`, `Λψ ∈ L¹` for `ψ ∈ C_c^∞` | `Λ` is the generator of the Poisson semigroup; the link between `fracLap` and the harmonic extension | 300 |
| `integral_poissonKernel_mul_fderiv` | `P_τ ∗ ∂ψ = ∂P_τ ∗ ψ` | integration by parts for a convolution | 45 |
| `AppBPotentialKernel.exists_gradPK_diff1/2` | `K` is `C²` on `ℝ^m∖0` and homogeneous of degree `−a`, so `|K(Y+u) − K(Y)| ≤ C|u||Y|^{−a−1}` and `|Δ²_u K(Y)| ≤ C|u|²|Y|^{−a−2}` for `|u| ≤ |Y|/10` | standard Calderón–Zygmund kernel regularity, by compactness and the mean value theorem | 150 |
| `integral_mom`, `integral_far`, `integral_sub_rpow`, `integral_far_rpow_le` | scaled moment integrals; `∫_{ℝᴺ} ‖(σ,z)‖^{−γ} dz = c σ^{N−γ}`; one-variable `∫(T−s)^γ` | every potential estimate needs them | 160 |
| `potential_first`, `potential_second` | Schauder-type increment bounds for the space-time potential `∫∫∇ₓP_{t−s}(x − x₁)·G(s,x₁)` when `G` vanishes to order `2α` (product form) | linear potential theory of `∂ₜ + Λ`; could be stated for the fractional heat kernel of order `s ∈ (0,1]` | 700 |
| `freeTerm_bounds` + `AppBFree.harmonic_abs_sub_le`, `harmonic_second_diff_le`, `harmonicAt_comp_add_right`, `abs_poissonExt_le_of_abs_le` | bounded harmonic functions satisfy interior Lipschitz and `C^{1,1}` second-difference bounds `C(m)M/r`, `C(m)M/r²`; `|P_z∗b| ≤ ‖b‖_∞`; harmonicity is preserved by translations | textbook interior estimates; the core has only the local version, which uses the project `laplacian` | 110 |

### Weak solutions to Duhamel, and energy

| Lean name | Statement | Why generic | Lines |
|---|---|---|---|
| `weak_time_identity`, `divFree_slice` (`AppBDuhamelWeak`); window versions `weak_time_identity_window`, `divFree_window`, `isWeakSolution_of_eqOn` (`EnergyInequality/WeakWindow`) | from a space-time weak formulation, derive the identity at each time between two instants (separated test functions and du Bois-Reymond) and `div w(s) = 0` on each slice | every parabolic weak-solution argument needs it; the window form should be the core statement | 450 |
| `eq_freeTerm_sub_duhamelTerm` (`AppBDuhamelPairing/Deriv/Identity/Final`) | Duhamel formula for `∂ₜ + c·∇ + Λ` with a divergence source, via the adjoint pairing `σ ↦ ∫ P_{t−σ}(·+(t−σ)c) ∗ g(σ) ψ` and an FTC with right derivatives | the concrete content of "weak = mild" for the Poisson semigroup | 1270 |
| `integral_mul_fracLap_nonneg`, `integral_conv_fracLap_eq` (`EnergyInequality/Dissipation`) | `∫ f Λf ≥ 0`; `Λ` commutes with convolution | positivity of `Λ` in Gagliardo form | 180 |
| `SliceHyp.integral_mul_flux_le` (`EnergyInequality/Commutator`) | Constantin–E–Titi commutator: `∫(g∗ρ_ε)·div((gw)∗ρ_ε) ≤ C M ε^γ [g]²_{Ḣ^{1/2}}` for `γ`-Hölder `g`, `w` with `div w = 0` | the standard tool for the energy equality of drift–diffusion equations | 550 |
| `energy_mono` (`EnergyInequality/Monotone`) | the `L²` norm is nonincreasing for `C^γ` weak solutions with finite `∫ halfEnergy` | energy equality from regularity | 450 |
| `exists_moll_bounds`, `memLp_conv`, `lintegral_sq_le_of_tendsto`, `integrable_sq_prod`, `integral_fderiv_sub_eq_zero` | mollifier derivative scaling `‖∇ρ_ε‖ ≤ Cε^{−N−1}`; Young's inequality in integral form; Fatou for squares | missing utilities | 170 |

### Hölder spaces and Calderón–Zygmund on `C^α` (from the Riesz part)

| Lean name | Statement | Why generic | Lines |
|---|---|---|---|
| `exists_holder_riesz` | **Riesz transforms on `C^β`**, `0<β<1`: if `g ∈ L²(ℝᴺ)` equals a.e. a bounded `f` with `‖f x − f y‖ ≤ M‖x−y‖^β`, then `R_j g` has a representative `v` with `‖v x − v y‖ ≤ C₀(N,β) M ‖x−y‖^β` | Textbook (Calderón–Zygmund/Schauder on Hölder spaces). Toolkit has `R_j : L²∩L^∞ → BMO` but not the Hölder version; `SingularIntegralHolder.norm_conv_sub_conv_le` (PDE) is the kernel estimate but nobody connects it to the `L²` multiplier `BMO.riesz` | ~55 |
| `conv_ae_eq_multiplier_of_schwartz` | `(𝓕⁻ m) ∗ g = T_m g` a.e. for a Schwartz symbol `m` and **every** `g ∈ L²` | `BMO.conv_ae_eq_multiplier` needs `g ∈ L¹ ∩ L²`; the `L²` version follows from `ConvolutionL2.conv_eq_fourierInv_mul` and avoids the truncation of `g` | 20 |
| `fourierInv_neg_of_odd`, `setIntegral_closedBall_eq_zero_of_odd` | odd symbol ⇒ odd kernel ⇒ `∫_{B̄(0,R)} K = 0` | Cancellation hypothesis of `norm_conv_sub_conv_le` for any odd CZ kernel (Riesz, Hilbert); the core only has the spherical-means route | 20 |
| `truncRieszSchwartz`, `integrable_kernel_truncRiesz`, `setIntegral_kernel_truncRiesz` | the truncated Riesz kernels are Schwartz (integrable) and have zero ball integrals | Missing companions of `BMO.kernelBounds_truncRiesz` | 20 |
| `exists_holder_limit` | a uniformly `β`-Hölder sequence converging a.e. converges everywhere to a `β`-Hölder representative (same constant) | Standard "Hölder bounds pass to a.e. limits" (equicontinuity + density of full-measure sets) | 45 |
| `continuous_of_holder` | real-constant Hölder bound ⇒ continuous | Mathlib's `HolderWith` uses `ℝ≥0` constants/`edist`; a real-constant form is used everywhere in PDE files | 12 |
| `norm_le_of_holder_of_memLp` | `‖v x‖ ≤ L r^β + ‖v‖₂/√|B(x,r)|` for `β`-Hölder `v ∈ L²` | Elementary "Hölder + `L^p` ⇒ `L^∞`" averaging bound | 55 |
| `le_interp` | `Q ≤ K δ^α`, `Q ≤ K ρ^α` ⇒ `Q ≤ K δ^{α−β} ρ^β` (`0<β≤α`) | Interpolation of Hölder seminorms (`[h]_β ≤ (2‖h‖_∞)^{1−β/α}[h]_α^{β/α}`), pointwise form | 25 |
| `le_of_small_large` | `Q ≤ c d^γ` for `d ≤ 1` and `Q ≤ 2S` ⇒ `Q ≤ (c+2S) d^γ` | Lowering Hölder exponents / global Hölder from local + bounded | 10 |
| `norm_le_sum_abs` | `‖x‖ ≤ Σ_j |x_j|` in `EuclideanSpace` | Not in Mathlib in this form | 5 |

### Calculus

| Lean name | Statement | Why generic | Lines |
|---|---|---|---|
| `Zygmund.exists_contDiffOn_one_and_fderiv_holder_of_isOpen` (`AppBZygmundCore`) | on a real normed space and an open `U` with a uniform `ρ`-neighbourhood, second differences `≤ M‖w‖^{1+γ}` plus boundedness give `f ∈ C¹(U)` with bounded, `γ`-Hölder derivative | Zygmund's characterisation of `C^{1,γ}`, a textbook result | 384 |
| `Zygmund.exists_taylor`, `continuous_addHom_of_bdd`, `hasFDerivAt_of_taylor` | pointwise Zygmund gives a Taylor expansion; an additive map bounded on a ball is continuous; a remainder `O(|v|^{1+γ})` gives `HasFDerivAt` | missing from Mathlib | 240 |
| `HolderRepr.mono_exp`, `holder_mono_exp`, `HolderRepr.exists_continuous` (`AppBSteps`) | a bounded `α`-Hölder function is `α'`-Hölder for `α' ≤ α` (constant `2C`); a Hölder representative on a closed half-space extends continuously | basic Hölder-space plumbing, used by every bootstrap | 80 |
| `duhamelTerm_galilean`, `dist_gal_le` (`AppBSteps`) | Galilean change of variables in a space-time convolution | generic for drift–diffusion with a frozen mean drift (cf. the moving frames of Theorem 2) | 60 |

## Core results that almost fit

* `BMO.seminorm_riesz_le` — template for the approximation scheme (truncated symbols, `tendsto_multiplier`);
  reused `kernelBounds_truncRiesz`, `norm_truncRiesz_le`, `tendsto_truncRiesz`, `contDiff_truncRiesz`,
  `hasCompactSupport_truncRiesz` directly.
* `SingularIntegralHolder.norm_conv_sub_conv_le` — used as is; its kernel needs to be integrable and to
  have zero ball integrals, which had to be supplied for the truncated Riesz kernels (see above).
* `BMO.conv_ae_eq_multiplier` — requires `g ∈ L¹`; replaced by the `L²` version above.
* `PDEResLib.harmonicOnNhd_poissonExtension` and `GeneralizedDivergenceStandalone.HarmonicAll.norm_sub_le_of_bounded_all`
  are reused for the free term. `Laplace.GradientEstimateEuclidean.norm_gradient_le_of_ball` is stated on
  `EuclideanSpace`, which does not match `WithLp 2 (E × ℝ)`.
* `HomogeneousKernelAnnulusBounds` and `SingularIntegralHolderWholeSpace` are for complex-valued kernels on
  `ℝⁿ` balls, not for the space-time max-norm setting of the potential estimates. Not reused there; reused for
  Riesz.
* `StdMollifier` has no derivative bounds.
