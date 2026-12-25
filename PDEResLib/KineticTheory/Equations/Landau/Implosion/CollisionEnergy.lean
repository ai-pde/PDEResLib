import PDEResLib.KineticTheory.Equations.Landau.Implosion.CollisionEnergy.LocalMaxwellian
import PDEResLib.KineticTheory.Equations.Landau.Implosion.CollisionEnergy.Decomposition
import PDEResLib.KineticTheory.Equations.Landau.Implosion.CollisionEnergy.Lemma54
import PDEResLib.KineticTheory.Equations.Landau.Implosion.CollisionEnergy.L55Local
import PDEResLib.KineticTheory.Equations.Landau.Implosion.CollisionEnergy.L55Coords
import PDEResLib.KineticTheory.Equations.Landau.Implosion.CollisionEnergy.L55Terms
import PDEResLib.KineticTheory.Equations.Landau.Implosion.CollisionEnergy.L55Commutator
import PDEResLib.KineticTheory.Equations.Landau.Implosion.CollisionEnergy.T81Embedding
import PDEResLib.KineticTheory.Equations.Landau.Implosion.CollisionEnergy.Theorem81
import PDEResLib.KineticTheory.Implosion.Spaces.ProjMacroRep
import PDEResLib.KineticTheory.Implosion.Spaces.ProjMacroRegular
import PDEResLib.KineticTheory.Equations.Landau.Implosion.CollisionEnergy.Lemma65
import PDEResLib.KineticTheory.Equations.Landau.Implosion.CollisionEnergy.T81Macro

/-!
# Collision estimates in the implosion weights (BCGJVY §5, §8)

BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981.

## §5: the Landau operator at a local Maxwellian

All velocity estimates of §5 are stated at a general local Maxwellian with sound speed `c > 0` and
velocity `u` (`C̄_s = c`, `Ū = u` at the point `(s, X)`), uniformly in `(c, u)`; the framework
quantities are recovered with `c = C̄_s(s, X)`, `u = Ū(X)` (`sigmaNormSq_landau`).

* `ringV c u V = (V − u)/c` (`V̊`), `M1loc` (`M₁`), `Mloc` (`M = µ(V̊)`), `sigmaForm` (the matrix
  `Σ` (5.1a) as a quadratic form), `LamLoc` (`Λ`, (5.7)), `sigmaLocSq` (the σ-norm (2.28)),
  `wL2` (`‖⟨V̊⟩^{−N} f‖_{L²}`);
* `diffMatrix_sqrtM1_le`, `diffMatrix_M_comparable`, `deriv_diffMatrix_sqrtM1_le`: Lemma 5.1,
  (5.2a), (5.2b), (5.3) (with `j = 0`);
* `sigmaLocSq_comparable`: Corollary 5.3, (5.8);
* `Nloc`: the decomposition (5.10) of `N(f, g) = M₁^{−1/2}Q(M₁^{1/2}f, M₁^{1/2}g)`;
  `nonlinLoc_eq_sum`: `N = Σᵢ Nᵢ`; `Nloc_le`, `Nloc_le_Lam`: Lemma 5.4;
* `commutator_nonlinColl_right`, `commutator_nonlinColl_left`: Lemma 5.5 (at the level of the
  framework's `D_{α,β}`), proved in the namespace `L55` via the generic Leibniz rule for velocity
  convolutions (`KineticTheory.Landau.CollisionLeibniz`) and the phase calculus `PhaseCalc`.

## §8: Theorem 8.1

* `nonlinear_low` (8.2a), `nonlinear_high` (8.2b): proved in the namespace `T81` from Lemma 5.5
  and the weighted Sobolev embeddings in `X` (B.7b), (B.7c) (`T81.sup_Dab_l2_le`, from
  `SliceEmbedding.lean`; `T81.sup_Dab_sigma_le`, from the `Λ`-weighted cube embedding
  `SliceEmb.se_slice_weighted_le`, the comparability `T81.lam_cube` of `Λ` on cubes of side
  `⟨X⟩/4`, and the two halves `T81.sigmaLocSq_le_lam`, `T81.lam_le_sigmaLocSq` of (5.8));
* `nonlinear_macro` (8.4a), `nonlinear_macro'` (8.4b, `f`, `g` at `η_`, `h` at
  `η ∈ [η_, η̄]`) (proved in `T81Macro.lean`): for
  macroscopic `g`, `‖D_{α,β} g‖_σ ≲ C̄_s^{(γ+3)/2} ‖D^{≤|α|+|β|} g‖_{L²}` (`PMRep`, from (C.27)
  `‖D_{α,β}Φᵢ‖_σ ≲ C̄_s^{(γ+3)/2}` and the expansion of `D_{α,β} P_M g` in the `D_{α',β}Φᵢ`),
  inserted into (8.5) directly (instead of BCGJVY's multipliers `C̄_s^{±(γ+3)/2}`);
* `landau_nonlinear` (proved from (8.2a)–(8.2b)): the field `CollisionYEstimates.nonlinear`;
* `landauYEstimates` (definition, all fields provided): the `CollisionYEstimates` of the Landau
  instance (Lemma 6.5 + Theorem 8.1), for any decay exponent `η_` in the window (8.1); its fields
  `nonlinear_macro`, `nonlinear_macro'` ((8.4a)–(8.4b), added to the interface 2026-11-16 for
  Proposition 9.5) are the two theorems above. In `T81Macro.lean` (downstream of Lemma 6.5).

## §6.2: Lemma 6.5 (`Lemma65.lean`)

* `Dab_linColl_estimate` (6.11) (with arbitrary `δ > 0`), `linColl_Yk_estimate`,
  `landau_hk_coercive`: moved from `MicroCollision.lean` 2026-11-16, since (6.11) uses the
  Lemma 5.5 cores (`L55.comm_right_core`, `L55.comm_left_core`) with `m = ρ̄_s M₁^{1/2}`
  (`LocDecay`, not phase-regular).

The constants of (8.2) are allowed to depend on `ν` (BCGJVY state them for `ν ≤ 1`
uniformly; the framework only needs them for each fixed `ν`).

## Layout

`CollisionEnergy/` (this file only imports the pieces):

* `LocalMaxwellian`, `Decomposition`, `Lemma54` — §5 at the Schwartz level (Lemma 5.1,
  Corollary 5.3, (5.10), Lemma 5.4), upstream of `Instance.lean` (which uses `Nloc_le` for
  `exists_trilinear_schwartz`); `kappa2` and `landauDissNormSq` live in `LocalMaxwellian`;
* `L55Local` — `sigmaNormSq_landau`, `abs_integral_nonlinColl_le` (Lemma 5.4 in the framework
  variables), Lemma 5.5: the local part and the Leibniz rule for bilinear operators;
* `L55Coords`, `L55Terms`, `L55Commutator` — the rest of the proof of Lemma 5.5 and its
  statements;
* `ProjMacroRep` — `D_{α,β} P_M f` as a combination of `D_{α',β}Φᵢ` and its `σ`-norm bound (upstream
  of `MicroCollision.lean`); `ProjMacroRegular` — `P_M` preserves phase regularity (closes
  `isPhaseRegular_projMacro` of `MicroCollision.lean`);
* `T81Embedding`, `Theorem81` — Theorem 8.1, (8.2a)–(8.2b);
* `Lemma65` — (6.11) and Lemma 6.5;
* `T81Macro` — (8.4a), (8.4b), `landauYEstimates`.

Import order: `ProjMacroRep` → `ProjMacroRegular` → `MicroCollision` → `L55*` → `T81Embedding` →
`Theorem81` → `Lemma65` → `T81Macro`.
-/
