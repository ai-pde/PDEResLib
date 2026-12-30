# Calculus tools for the kinetic implosion framework

Two proof tools for the estimates of Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981
("BCGJVY"), instantiated for the framework objects of `KineticTheory/Implosion/`. Namespace
`KineticTheory.Implosion` (`SymCalc` for the symbol calculus, `VelScaling` for the generic
velocity scaling). Line counts as of 2026-11-16.

| File | Lines | Contents |
|---|---|---|
| `VelocityScaling.lean` | 486 | generic (any `d`): the affine change of variables `V = u + cW` (`resc`, `toRef`), integrals, derivatives, Gaussians under it; the **transfer principle** `ScaleHomogeneous`/`ScaleHomogeneousENN` with closure lemmas and `transfer_le`, `transfer_le_of_deg_eq` |
| `ScalingTransfer.lean` | 403 | its instance at the local Maxwellians (`u = Ū(X)`, `c = C̄_s(s, X)`): `rescV_M`, `rescV_basis`, `rescV_projMacro/Micro`, `rescV_linColl`, `rescV_nonlinColl`, `CollisionOperator.resc_Q`; homogeneity of `∫ L_M g · g`, `∫ N(f, g) h`, `‖·‖²_σ`, `‖P_m ·‖²_σ`, `L²`, `∫ Λh²`; demonstrations `linColl_coercive_local_viaTransfer` (Lemma 6.4 for every `CollisionOperator`), `nonlinColl_trilinear_local_viaTransfer` |
| `SymbolCalculus.lean` | 476 | the `d = 3` instance of the weighted symbol calculus `KineticTheory/Foundations/PhaseSpace/Symbols.lean`: index `Idx = Background × ℝ` restricted to `SpAux.Adm B` (siblings, `s ≥ 0`); basic scales `(φ₁, C̄_s)` (`ImpSym`), Gaussian scales `(φ₁⟨V̊⟩⁻², C̄_s⟨V̊⟩⁻¹)` (`GaussSym`); bridges `ImpSym.Dab_le`, `GaussSym.Dab_le`; building blocks (`symX`, `sym_Cs`, `sym_Ubar`, `sym_Vring`, `gsym_jv_rpow`, `gsym_M1`, `gsym_sqrtM1`, `gsym_sqrtM1_inv`, `gsym_refPoly`, `gsym_basis`, …); re-proofs of (C.19), (C.21) and the basis-derivative bound |
| `SymbolCalculusDemo.lean` | 166 | coefficients of order `⟨X⟩^{−r}` (`gsym_gradCs`, `gsym_dUbar`, `gsym_div`, `gsym_errorC`, `gsym_errorU`); `gsym_errorForcing` and the re-proof of (6.8e) (`deriv_errorForcing_le_viaSym`) |

All four files compile without `sorry`. `SymbolCalculus.lean` sits right after
`Spaces/ProfileBounds.lean`, so every file of `Spaces/`, `MicroLinear/`, `CrossTerms/All.lean`,
`Bootstrap/All.lean` and part D may import it; `SymbolCalculusDemo.lean` needs
`MicroLinear/ErrorForcing.lean`. The re-proofs have statements identical to the originals
(REPORT_NOTES §17: (C.19) 184 → 5 lines, (C.21) 268 → 13, basis bound 140 → 16, (6.8e) 129 → 34).

## How future proofs should use them

### Pointwise derivative bounds: the symbol calculus

For a bound `|D_{α,β} F| ≤ C · m` (uniform over siblings `B'` and `s ≥ 0`), where `F` is an
explicit expression in `C̄_s`, `Ū`, `V̊`, `M₁^{±1/2}`, `Φᵢ` and coefficient functions of `X`:

1. **Building blocks.** Take the symbol statements of the factors from `SymbolCalculus.lean` (table
   in its module docstring) or `SymbolCalculusDemo.lean`; for a new coefficient `c(X)` use `symX`
   (from `iteratedFDeriv` bounds of the `SpAux.SymbFam`/`coef_bounds_*` form) or `symX_clm` for
   coordinates of vector/matrix-valued coefficients.
2. **Assemble** with the closure lemmas of `IsSymbol`: `mul` (orders multiply), `add`, `sub`,
   `const_mul`, `sum` (finite sums, e.g. over `Fin 3`), `pow'`, `rpow` (positive self-order
   symbols), `IsDSymbol.exp` (exponentials of log-symbols); move basic-scale symbols to the
   Gaussian scales with `scale_basic_to_gauss` / `IsSymbol.scale_mono`.
3. **Normalize** the order with `IsSymbol.mono` (`m ≤ C m'`, e.g. `⟨V̊⟩² ≤ ⟨V̊⟩³`) or
   `congr_order` (equal orders), and the function with `IsSymbol.congr` (pointwise identity, often
   `ring` after unfolding, e.g. `errorForcing_eq_ml`).
4. **Conclude** with `ImpSym.Dab_le` (`|D_{α,β} F| ≤ C m`) or `GaussSym.Dab_le`
   (`|D_{α,β} F| ≤ C ⟨V̊⟩^{|β|+2|α|} m`).

Template: `gsym_errorForcing` (`SymbolCalculusDemo.lean`), whose proof is three `IsSymbol.sum`s of
products of building blocks, one `mono` per term, one `congr` with `errorForcing_eq_ml`; then
`deriv_errorForcing_le_viaSym` is a two-line application of `GaussSym.Dab_le`. Do not re-run the
rescaling trick (`BDn.BD` of `rs f`, `abs_scaled_pdXV_le`) by hand: it is what `IsSymbol` packages.

### Velocity estimates at the local Maxwellians: scaling transfer

For a local estimate `Φ_{s,X}(g) ≤ K Ψ_{s,X}(g)` (σ-norms, `⟨L_M g, g⟩`, `⟨N(f, g), h⟩`, weighted
`L²_V` norms at `M(s, X, ·)`) that is the corresponding estimate at the reference Gaussian `µ`
after `V = Ū + C̄_s V̊`:

1. take the homogeneity of both sides from `ScalingTransfer.lean` (`scaleHom_*`,
   `scaleHomENN_*`), or build it with the closure lemmas of `ScaleHomogeneous` (`mul`, `add`,
   `abs`, `sqrt`, `comp` with operators commuting with the rescaling such as `P_m`, `mono`);
2. apply `ScaleHomogeneous.transfer_le (B.Cs_pos s X) hΦ hΨ href hx hRx` (or
   `transfer_le_of_deg_eq` when the degrees agree), with `href` the reference estimate (usually a
   field of `CollisionOperator`) and `hRx` from `B.isSchwartzFn_rescV`.

Template: `linColl_coercive_local_viaTransfer` (Lemma 6.4 in three lines; see the code block in
the module docstring of `ScalingTransfer.lean`).
