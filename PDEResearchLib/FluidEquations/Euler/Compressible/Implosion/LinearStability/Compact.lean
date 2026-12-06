import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Compact.Rellich
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Compact.Multiplier
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Compact.Proof

/-!
# The compact perturbation `K_{k,η}` (BCGJVY §4.2, Proposition 4.6)

**Proposition 4.6.** For `k ≥ k₀ ≥ 6` and `η ∈ [−6, η̄)` there is a bounded linear operator
`K_{k,η} : X^0_η → X^{2k+6}_η`, independent of `s` and `R₀`, with

* (a) `supp(K_{k,η} f) ⊂ B(0, 4R_η)` (`R_η` from Theorem 4.2, independent of `k`);
* (b) `K_{k,η}` is compact `X^{2k}_η → X^{2k}_η`;
* (c) `K_{k,η} : X^0_η → X^{2k+6}_η` (enhanced smoothing);
* (d) `⟨(L_{E,s} − K_{k,η}) f, f⟩_{X^{2k}_η} ≤ −λ_η ‖f‖²_{X^{2k}_η}` for all `s ≥ 0` (4.18).

Formalization: the space `X^{2k}_η` is the one of Theorem 4.2 (its `ϖ_{k,η}`); since Theorem 4.2
only asserts the existence of `ϖ`, the statement re-asserts (4.5a) for the chosen `ϖ`. The
operator is given as `K₀ : X^0_{ℂ,η} → X^{2k+6}_{ℂ,η}` ((c), (a)); its action on `X^{2k}` is
`K = ι ∘ K₀ ∘ ι` with the inclusions `ι` of Lemma 4.5 (`incl`). (d) is stated on the core of
radial test fields (it extends to the domain of the closure by continuity), for `L_{E,s}` and for
the limiting `L_E`.

The paper constructs `K` by the Riesz representation of `f ↦ C̄ ∫ χ f·g` in `X^{2k}_η` and Rellich's
theorem, following [23, Prop. 3.4]; the Riesz representer is not compactly supported in general, so
(a) requires an additional localization (e.g. a finite-rank approximation by compactly supported
smooth fields, using the slack in (4.5a)). The statement is as in the paper.

## Proof (formalized)

We take `K` of **finite rank**, `K₀f = Σᵢ M⟨g_i, f⟩_{X^0} h_i` (`finRankOp`), with real radial test
fields `h_i` supported in `B̄(0, 4R_η)` and `⟨h_i, ·⟩_{X^{2k}} = ⟨g_i, ·⟩_{X^0}`, so that
`Re⟨K W, W⟩_{X^{2k}} = M Σᵢ |⟨h_i, W⟩_{X^{2k}}|²`. Then (a), (b) (finite rank), (c) and reality
are immediate, and (d) follows from (4.5a) with the rate `5λ_η/4` (`coercivity_strong`,
`coercivity_strong_LE`) and the localized Ehrling inequality
`exists_mul_integral_closedBall_norm_sq_le` with
`δ = λ_η/4`.

## Status

**Fully proved** (no `sorry`). `exists_mul_integral_closedBall_norm_sq_le` follows from the abstract
Ehrling
inequality `exists_norm_sq_le_mul_norm_sq_add_mul_sum_inner` (orthogonal decomposition `X = Y ⊕ Yᗮ`,
a finite `√ε`-net of the
compact `S|_Y` and Parseval, density of the test fields in `Y`; real and imaginary parts of the `hᵢ`
via `cjRad`), the localized `L²` map `restrictBall` (`X^n_{ℂ,η} → L²(B̄_R)`), and three analytic
inputs, all **proved**:

* `exists_l2_partner` — integration by parts `⟨h, W⟩_{X^{2k}_η} = ⟨g, W⟩_{X^0_η}`: Green's identity
  for `Δᵏ` (`integral_wInner_lapIter_symm`); `Δ` preserves radial and real fields
  (`isRadialField_lap`, via Mathlib's Laplacian, its invariance under linear isometries
  `laplacian_comp_isometry`, and `IsEqv.isRadT`);
* `isCompactOperator_restrictBall` — Rellich on `Y`: on test fields supported in `B̄(0, 4R)`,
  `∫|W|² + ∫|DW|² ≲ ‖W‖²_{X^{2k}_η}` (`exists_h1_le`, from Lemmas B.2, B.3) and the vector-valued
  Rellich lemma `PDEResLib.totallyBounded_setOf_contDiff_integral_sq_le`;
* `restrictBall_perp_le` — the cutoff (Gårding) estimate on `Yᗮ` for large `ϖ`: the commutator
  `Δᵏ(θW) − θΔᵏW` is of order `< 2k` (`exists_commutator_lapIter`, `exists_remLap_integral_le`),
  multiplication by a radial cutoff is bounded on `X^{2k}_{ℂ,η}` (`exists_mulX`), and
  `Re T(ψW, W) ≥ −εT − C_ε L` with `C_ε` independent of `ϖ` (`exists_re_topInner_mul_ge`).
-/
