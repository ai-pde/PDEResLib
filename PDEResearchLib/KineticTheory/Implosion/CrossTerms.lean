import PDEResearchLib.KineticTheory.Implosion.CrossTerms.FMBounds
import PDEResearchLib.KineticTheory.Implosion.CrossTerms.Moments
import PDEResearchLib.KineticTheory.Implosion.CrossTerms.MicroForcing
import PDEResearchLib.KineticTheory.Implosion.CrossTerms.Split
import PDEResearchLib.KineticTheory.Implosion.CrossTerms.Main

/-!
# Top-order cross terms between the macro and micro perturbations

BCGJVY §7 (arXiv 2602.05981), for an abstract collision operator.

The macro equation (3.11) is forced by `−(I₁, I₂, −I₂)(F̃_m)` and the micro equation (6.7b) by
`−P_m[V·∇_X F̃_M]`. Each forcing loses one `X`-derivative; at top order the two losses cancel
after weighting the macro energy by `κ = 5/3` (Proposition 7.1, (7.1a)): this is why the energies
(9.37) are `κ‖W‖²_X + ‖F̃_m‖²_Y`.

## Main statements (sorry)

* `cross_main_terms`: Lemma 7.2;
* `cross_cancellation`, `cross_dM`, `cross_macro_loss`, `cross_micro_loss`:
  Proposition 7.1, (7.1a)–(7.1d).
-/

/-! ## Status

Files (import order): `FMBounds` → `Moments` → `MicroForcing` → `Split` → `TopIBP*` → `Main`.

* `Moments`: `microForcing`, `DleL2Sq`, `DleSigmaSq`, `DleLamSq`; the moments `μᵢ` (`muMom`),
  differentiation under the velocity integral (`pair_split`), kernel Cauchy–Schwarz against `Λ`
  (`exists_abs_integral_mul_le_of_abs_le_kerW`), the commutator estimate `mu_core`, `main_le`,
  `main_comm`, and
  `CrossAux.moment_comm` ((3.14) differentiated + (C.11)) — **proved**.
* `MicroForcing`: `xI`, Cauchy–Schwarz for `X^n_η`, `I₁ = κ^{−1/2}μ`, `I₂ = …` (no micro
  hypothesis), `CrossAux.XnSq_microForcing_le` ((7.1c) core) — **proved**.
* `Split`: Gaussian-bounded functions (`GaussB`), `P_m` of Gaussian symbols, finite `Y_η` norms of
  the macro forcing pieces, `YkInner_add`, `CrossAux.YkInner_macroForcing_split` — **proved**.
* `Main`: `cross_main_terms` (Lemma 7.2 with the integral parenthesized; false as written without
  the parentheses: `∫ V, … + E` integrates the constant `E`), `cross_cancellation` ((7.1a), even
  `k ≥ 2`; false for `k = 0`), `cross_dM`, `cross_macro_loss`, `cross_micro_loss` — proved from
  the helpers here and the `sorry`'d lemmas of `MicroLinear` they use (`macro_transport_estimate`,
  `macro_dM_estimate`).
* `TopIBPCalc`, `TopIBPKernel`, `TopIBPGlue`, `TopIBPAlpha`, `TopIBP` (W14-C21, 2,602 lines):
  `CrossAux.top_cross_ibp`, the integrations by parts in `X` of BCGJVY (7.8)–(7.11) — **proved**.
  `cross_cancellation` (7.1a) now depends only on the upstream `macro_transport_estimate`
  (MicroLinear, via `macro_transport_term_le`).
-/
