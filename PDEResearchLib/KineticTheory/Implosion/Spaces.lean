import PDEResearchLib.KineticTheory.Implosion.Spaces.Calculus
import PDEResearchLib.KineticTheory.Implosion.Spaces.Basic
import PDEResearchLib.KineticTheory.Implosion.Spaces.ProfileBounds
import PDEResearchLib.KineticTheory.Implosion.Spaces.Commutators
import PDEResearchLib.KineticTheory.Implosion.Spaces.ProjMacroAux
import PDEResearchLib.KineticTheory.Implosion.Spaces.ProjMacro
import PDEResearchLib.KineticTheory.Implosion.Spaces.DerivDM
import PDEResearchLib.KineticTheory.Implosion.Spaces.FMComparableAux
import PDEResearchLib.KineticTheory.Implosion.Spaces.WeightedElliptic
import PDEResearchLib.KineticTheory.Implosion.Spaces.FMComparable

/-!
# Weighted phase-space spaces and weighted derivatives

BCGJVY §2.4 (arXiv 2602.05981), Lemma 6.1, Appendix C.1–C.3, Lemma A.1 (A.6).

* Multi-indices `α, β ∈ ℕ³` (`MI`); `∂^α_X ∂^β_V` (`pdX`, `pdV`).
* The weighted derivatives `D_{α,β} = φ₁^{|α|} C̄_s^{|β|} ∂^α_X ∂^β_V` (2.24), with the weight
  `φ₁ ≍ ⟨X⟩` of BCGJVY Lemma 4.1 (`SpatialWeight`, to be identified with part B's weight).
* The local dissipation norm `‖g‖_σ` at `(s, X)` (2.28), obtained from the reference dissipation
  norm of the collision interface by the change of variables `V = Ū + C̄_s V̊`:
  `‖g‖²_σ = C̄_s^{γ+6} ‖g(Ū + C̄_s ·)‖²_{σ,µ}`; the weight `Λ = C̄_s^{γ+3} ⟨V̊⟩^{gain}` (5.7).
* The norms `Y_η`, `Y_{Λ,η}` (2.29a) and `Y^k_η`, `Y^k_{Λ,η}` and the pairing `⟨·,·⟩_{Y^k_η}`
  (2.29b), with the coefficients `ν^{|α|+|β|−k} |α|!/α!`.
* The hydrodynamic inner product and norm `Xⁿ_η` (4.6) (local definitions, to be identified
  with part B's).

All integrals are lower Lebesgue integrals of nonnegative quantities (norms) or Bochner integrals
of Schwartz quantities (pairings).

## Main statements

* `lam_interp_cubic`, `lam_interp_linear`: BCGJVY Lemma 6.1 under `TransportAdmissible`;
* `deriv_Lam_le`, `deriv_sqrtM1_le`: Lemma C.12 (C.19), (C.21);
* `Dab_comp`: Corollary C.3;
* `commutator_freeTransport`, `commutator_selfSimilar`, `commutator_projMacro_Y`,
  `commutator_projMacro_YLam`, `deriv_dM_le`: Lemma C.10 (C.9), (C.10), (C.14), (C.15), (C.16);
* `YNorm_FM_comparable`: Lemma C.13 and footnote 20 (`‖F_M(W)‖_{Y^k_η} ≍ ‖W‖_{X^k_η}`);
* `XnNorm_error_le`: Lemma A.1, (A.6).

## Layout

`Spaces/` (this file only imports the pieces):

* `Calculus` — `MI`, `pdX`, `pdV`, `pdXV`, `miPairs`, and the `d = 3` specialization (`PhaseCalc`)
  of `KineticTheory/Calculus/PhaseSpace/Partials.lean` (`BDn`: `…/DerivBounds.lean`);
* `Basic` — `SpatialWeight`, `IsPhaseRegular`, `IsRegularFamily`, the norms, `D_{α,β}`, `Xⁿ_η`;
* `ProfileBounds` — `SpAux` (uniform profile bounds, `BD` bounds of `Λ`, rescalings, `M₁`);
* `Commutators` — Lemma 6.1, (C.19), (C.21), Corollary C.3, (C.9), (C.10);
* `ProjMacroAux`, `ProjMacro` — (C.12)–(C.15);
* `DerivDM` — (C.16);
* `FMComparableAux`, `WeightedElliptic`, `FMComparable` — Lemma C.13, (A.6).

## Status

No `sorry` in these files. The last four helpers were closed as follows.

* `SpAux.projMacro_comm_L2` ((C.12), `N = 0`): `P_M f = Σᵢ cᵢ Φᵢ` with `cᵢ = ∫ f Φᵢ dV`, whose
  smoothness and `X`-derivatives come from differentiation under the integral (`FMAux.LDX`,
  `FMAux.Iv`, from `IsPhaseRegular.locUnif`); Leibniz (`FMAux.dXL_mul`, `Dab_mulX_eq`) isolates
  the leading term, which cancels against `P_M D_{α,0} f`; for `β ≠ 0` the term
  `⟨D_{α,β} f, Φᵢ⟩` is moved by integration by parts in `V` (`FMAux.ibp_V`, `FMAux.ibp_Dab`);
  all remaining coefficients are lower order (`FMAux.comm_expand`, `coef_split`, `coef_rest_le`).
* `SpAux.projMacro_comm_sigma` ((C.13), `N = 0`): the same expansion; the coefficients by the
  `Λ`-weighted Cauchy–Schwarz and `gain_le_dissNormSq` (`FMAux.coef_sigma_le`), the velocity
  factors by `dissNormSq_le_H1` (`FMAux.sigma_Dab_basis_le`, `‖D_{α,β}Φᵢ‖²_σ ≲ C̄_s^{γ+3}`), the
  triangle inequality on Schwartz functions (`FMAux.sigma_sum_le`).
* `FMAux.basis_Dab_L2` ((C.20), (C.24)): `Φᵢ = Σₖ cₖ D_{0,βₖ}M₁^{1/2}` (`FMAux.basis_repr`),
  Corollary C.3 and (C.21) (`FMAux.Dab_basis_le`), Gaussian moments.
* `FMAux.weighted_elliptic`: the cutoff/weight method of `WEAux` (no a priori finiteness;
  general order in `WEAux.we_general`, also used at odd order in `CrossTerms`).
-/
