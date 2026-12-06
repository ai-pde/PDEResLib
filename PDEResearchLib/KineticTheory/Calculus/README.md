# Calculus on phase space

Dimension-generic calculus for kinetic theory, on phase space `Vel dx × Vel dv`
(`Vel d = EuclideanSpace ℝ (Fin d)`). Namespaces `KineticTheory.PhaseSpace` and
`KineticTheory.BDn`. Imports: Mathlib and `KineticTheory.Basic` only. Line counts as of
2026-11-16.

| File | Lines | Contents |
|---|---|---|
| `PhaseSpace/Partials.lean` | 1080 | phase-space functions `PhaseFun dx dv = Vel dx → Vel dv → ℝ`; multi-indices `Fin dx → ℕ`, `Fin dv → ℕ` (`mabs`, `mfact`, index lists `lX`, counts `cnt`); coordinate partials `pdX`, `pdV`, `pdXV = ∂^α_X ∂^β_V`; directional derivatives `dd`, `ddL` of the joint function `jt g`; joint smoothness `Sm`; commuting partials (`dd_comm`, `ddL_perm`), `pdXV_eq : pdXV α β g = ddL (lst α β) g`; linearity; Leibniz rules for `Vᵢ ·` (`pdXV_mulV`) and for functions of `X` (`ddL_mulX`, `ddL_mulX'`, `pdXV_mulX'`, `partsNE`, `partsNR`); `ddL_eq` (`= D^{|l|} g(l)`); rescaling `resc`, `Lr`, `abs_scaled_pdXV_le`; scaling fields `sc`, `pdXV_sc`; time families `SmT`, `dt`, `pdXV_dt`; `liftX`, `dXL`; `norm_le_sum_basis` |
| `PhaseSpace/DerivBounds.lean` | 250 | `BDn.BD n C f`: smooth with `‖Dⁱf(0)‖ ≤ C` for `i ≤ n`, for general normed spaces; closed under bounded bilinear maps (`BD.mul`, `BD.smul`, `BD.inner`), sums, scalar multiples, contractions, rescalings (`BD.rescale`, `BD.of_point`), continuous linear maps (`BD.clm`, `BD.clm_comp`), and composition with a smooth scalar function (Faà di Bruno, `BD.comp`) |
| `PhaseSpace/Symbols.lean` | 674 | the **weighted symbol calculus**: `rs` (rescaled function), `IsSymbol P a b m f` (`f` is a symbol of order `m` at scales `a` in `X`, `b` in `V`, uniformly on an index predicate `P`), `IsDSymbol` (log-symbols), `ScaleWeights`; bridge `IsSymbol.pdXV_le` (`|a^{\|α\|} b^{\|β\|} ∂^α_X ∂^β_V f| ≤ C m`), `value_le`; algebra `add`, `neg`, `sub`, `const_mul`, `mul`, `pow`, `sum`, `mono`, `congr`, `congr_order`; building blocks `isSymbol_of_X`, `isSymbol_coordX`, `isSymbol_coordV`; `IsSymbol.pdX`, `pdV`; Faà di Bruno `IsSymbol.rpow`, `inv`, `sqrt`, `IsDSymbol.exp`; change of scales `scale_mono`, `IsDSymbol.scale_gain`; `isSymbol_iff_box` |

## Use in the implosion formalization (`dx = dv = 3`)

`KineticTheory/Implosion/Spaces/Calculus.lean` is the `d = 3` specialization used by BCGJVY
(arXiv 2602.05981): `MI = Fin 3 → ℕ`, `MI.abs`, `MI.fact`, `miPairs`, and `pdX`, `pdV`,
`pdXV` with the explicit iterates
`∂^α_X ∂^β_V = (∂_{X₀})^{α₀}(∂_{X₁})^{α₁}(∂_{X₂})^{α₂}(∂_{V₀})^{β₀}(∂_{V₁})^{β₁}(∂_{V₂})^{β₂}`.
Its namespace `KineticTheory.Implosion.PhaseCalc` exports the generic lemmas (so
`PhaseCalc.dd_comm`, `PhaseCalc.Sm`, … are the declarations of `KineticTheory.PhaseSpace`) and
restates the lemmas that involve the `d = 3` constants (`pdX`, `pdV`, `pdXV`, `lst`, `lX`, `cnt`,
`MI.abs`), proving each from its generic version through the definitional bridges `pdX_gen`,
`pdV_gen`, `pdXV_gen`, `lst_gen`, `lX_gen`, `cnt_gen`, `abs_gen`. The `d = 3` constants are
separate definitions so that the dimension is fixed at elaboration time and `simp [pdXV]` keeps
unfolding to the explicit iterates.

Generic lemmas whose statement does not fix `dx`, `dv` (e.g. `Lr a b`, `Sm.liftX`) may need a
type ascription at `d = 3`, e.g. `(PhaseCalc.Lr a b : Vel 3 × Vel 3 →L[ℝ] Vel 3 × Vel 3)`.

## The symbol calculus (`PhaseSpace/Symbols.lean`)

Estimates `|∂^α_X ∂^β_V f| ≤ C m a^{−|α|} b^{−|β|}` are proved by the rescaling trick (derivatives
at `0` of `(Y, W) ↦ f(X₀ + aY, V₀ + bW)`, a `BDn.BD` statement, then
`PhaseSpace.abs_scaled_pdXV_le`); `IsSymbol` packages it uniformly over an index family, so that
such bounds are assembled from building blocks by closure lemmas instead of by hand. See the
module docstring for the full API and "How to use". Its `d = 3` instance for BCGJVY (index
`Background × ℝ`, scales `φ₁`, `C̄_s` and the Gaussian scales of (C.21), bridges to `D_{α,β}`) is
`KineticTheory/Implosion/Calculus/SymbolCalculus.lean`; see
`KineticTheory/Implosion/Calculus/README.md` for the recipe.
