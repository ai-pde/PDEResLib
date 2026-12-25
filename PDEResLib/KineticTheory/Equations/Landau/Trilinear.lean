import PDEResLib.KineticTheory.Equations.Landau.Trilinear.Kernel
import PDEResLib.KineticTheory.Equations.Landau.Trilinear.SigmaNorm
import PDEResLib.KineticTheory.Equations.Landau.Trilinear.Lemma54

/-!
# Coefficient bounds and trilinear estimates for the Landau operator (BCGJVY §5)

Generic content of §5 of Bedrossian–Chen–Gualdani–Ji–Vicol–Yang (BCGJVY, arXiv 2602.05981):
weighted-moment bounds on the diffusion matrix `A[f] = Φ * f` and the drift `b[f] = (∇ · Φ) * f`
(§5.1, Lemma 5.1, Corollaries 5.2–5.3) and the trilinear estimate for
`N(f, g) = M₁^{−1/2} Q(M₁^{1/2} f, M₁^{1/2} g)` (§5.2, (5.10)–(5.12), Lemma 5.4).

All weights are centred at an arbitrary point `a ∈ ℝᵈ`: `⟨v⟩_a = 1 + |v − a|`. The paper works in
the normalized variable `V̊ = (V − Ū)/C̄_s`; by the scaling of `KineticTheory.Landau.Scaling`
(see `KineticTheory/Equations/Landau/Coercivity.lean` for the exact identities) its statements are the ones
below with `a = Ū` and `C̄_s = 1`. The paper's kernel is `Φ/(8π)`; our `kernel` omits `1/(8π)`,
which only changes constants. Everything in this file is proved (no `sorry`).

## Main statements

§5.1 (coefficients):
* `norm_diffMatrix_le`: `|A[f](v) e| ≤ 2 ⟨v⟩_a^{γ+2} |e| ∫ ⟨w⟩_a^{γ+2} |f|` (`γ ≥ −2`);
* `norm_drift_le`: `|b[f](v)| ≤ |d − 1| ⟨v⟩_a^{γ+1} ∫ ⟨w⟩_a^{γ+1} |f|` (`γ ≥ −1`);
* `norm_fderiv_diffMatrix_le`: (5.3) with `i = 1`,
  `|∇A[f](v)| ≤ C ⟨v⟩_a^{γ+1} ∫ ⟨w⟩_a^{γ+1} |f|` (`γ > −1`);
* `inner_diffMatrix_comm`, `inner_diffMatrix_self_nonneg`: `A[f](v)` is symmetric, and positive
  semidefinite for `f ≥ 0`;
* `inner_diffMatrix_sub_eq`, `abs_inner_diffMatrix_sub_le`: the radial identity
  `⟪A[f](v)(v − a), v − a⟫ = ∫ f(w) ⟪Φ(v − w)(w − a), w − a⟫ dw` and the resulting gain of
  `|v − a|²` in the radial direction;
* `abs_inner_diffMatrix_le_aniso`: `±A[f] ⪯ C Σ`, `Σ = ⟨v⟩^γ Π_n + ⟨v⟩^{γ+2}(I − Π_n)` (5.1a),
  `n = (v − a)/|v − a|` (`sigmaForm a γ v ξ = ⟪ξ, Σ(v) ξ⟫`), with `C` given by two weighted
  moments of `f`;
* `exists_inner_diffMatrix_maxwellian_ge`: the lower bound `A[M] ⪰ c Σ` for `M = M_{ρ,a,θ}`,
  `d ≥ 2`, `γ ≥ 0` ((5.2b); Degond–Lemou, Guo [47, Lemma 3]);
* `integral_weight_mul_abs_sqrt_maxwellian_mul_le`, `norm_diffMatrix_sqrt_maxwellian_mul_le`,
  `norm_drift_sqrt_maxwellian_mul_le`: (5.5) `|A[M₁^{1/2} f](v)| ≲_N ⟨v⟩^{γ+2} ‖⟨w⟩^{−N} f‖_{L²}`
  and its drift analogue, with explicit constants;
* `abs_inner_diffMatrix_le_polar`: Corollary 5.2 (pointwise polarization);
* `exists_sigmaNormSq_equiv`: Corollary 5.3, `|g|²_σ ≍ ∫ ⟨v⟩^{γ+2} g² + ∫ ⟪∇g, Σ∇g⟫` on `C²_c`
  (`d ≥ 2`, `γ ≥ 0`), via the Hardy-type bound `mul_integral_sq_le_integral_norm_sub_sq_mul_sq_add`.

§5.2 (trilinear):
* `gradient_sqrtMaxwellian`: (5.11) `∇ log M₁^{1/2} = −(v − u)/(2θ)`;
* `integral_nonlinOp_mul`: the weak form (5.12) of the decomposition `N = N₁ + ⋯ + N₆` (5.10),
  `∫ N(f, g) h = −∫ ⟪A[M₁^{1/2} f](∇g − gℓ) − g b[M₁^{1/2} f], ∇h + hℓ⟫`, `ℓ = (v − u)/(2θ)`;
* `exists_abs_integral_nonlinOp_mul_le`: Lemma 5.4,
  `|∫ N(f, g) h| ≤ C ‖⟨v⟩^{−N} f‖_{L²} |g|_σ |h|_σ` on `C²_c` (`d ≥ 2`, `γ ≥ 0`).

## Paper-specific statements of §5 left for part D (implosion-specific)

* Lemma 5.1 and (5.3)–(5.5) **in the self-similar variables**: the factors `C̄_s^{γ+5}`,
  `C̄_s^{−3}`, the `(s, X)`-dependent `Σ(s, X, V)` of (5.1) and `Λ = C̄_s^{γ+3}⟨V̊⟩^{γ+2}` (5.7)
  — obtained from the statements here by the scaling identities of `Coercivity.lean`.
* (5.3) for `j ≥ 1`, i.e. bounds on `D^{≤j} ∇^i A[M₁^{1/2} f]` with the paper's weighted mixed
  derivatives `D^{α,β}` in `(X, V)` (2.24), and the embedding `‖f(X, ·)‖_{L²_V} ≲ C̄_s³ ‖f‖_{Y^k}`
  (B.7b) — they involve the `X`-dependent profile and the `Y`-norms (2.29).
* The `Λ`-improved estimates of Lemma 5.4 for `N₂, …, N₆` individually (they use the splitting
  (5.10) in the paper's variables; the weak form (5.12) proved here is the generic part).
* Lemma 5.5 (commutators `D^{α,β} Nᵢ(f, g) − Nᵢ(f, D^{α,β} g)`): built on the paper's `D^{α,β}`.
* Not formalized although generic: (5.3) with `i = 2` (needs `D²Φ`).
-/
