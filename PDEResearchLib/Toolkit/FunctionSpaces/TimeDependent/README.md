# Time-dependent function spaces

Vector-valued functions of time on the Sobolev core. Design note:
`Toolkit/FunctionSpaces/Sobolev/Design-Note/TIME-DEPENDENT-2026-11-28.md`.

## Conventions

* Time runs in an open interval `(a, b)`, `a < b`. Statements write the measure as
  `volume.restrict (Ioo a b)` (not through an `Opens` coercion, which blocks instance search).
* `Lᵖ(a,b;X)` is Mathlib's `Lp X p (volume.restrict (Ioo a b))`; function-level statements use
  `MemLp`. There is no separate Bochner-space type.
* The weak time derivative is the core's `HasWeakLineDeriv volume ⟨Ioo a b, _⟩ u 1 w`; there is no
  other notion.
* `W^{k,p}(a,b;X)` is scoped notation (`open scoped PDEResLib.TimeDependent`) for the core's
  `WkpSpace volume (Opens.mk (Ioo a b) isOpen_Ioo) p k X`, for any Banach `X`.
* Gelfand triples `V ⊂ H ⊂ V′` (Banach `V`, Hilbert `H`) are in
  `Toolkit/FunctionalAnalysis/Duality/GelfandTriple.lean`; `GelfandTriple.MemW a b p q u w` says
  `u ∈ Lᵖ(V)`, `w ∈ L^q(V′)` and `w` is the weak derivative of `j ∘ ι ∘ u` (the exponents are
  independent; Hölder conjugacy is a hypothesis of the theorems that need it).

## Files

* `Basic.lean`: notation, interval lemmas and Hölder estimates on an interval
  (`lintegral_enorm_le_eLpNorm`, `setIntegral_norm_le_eLpNorm`, `norm_intervalIntegral_le_of_memLp`,
  `integral_norm_mul_norm_le`, `abs_intervalIntegral_le_setIntegral`, `memLp_of_continuousOn_Icc`),
  the one-dimensional `W^{1,p}` API, `GelfandTriple.MemW`, and the testing bridges
  `TimeDependent.hasWeakLineDeriv_iff_forall_apply` (a `V′`-valued weak derivative is tested
  pointwise in `v`) and `GelfandTriple.hasWeakLineDeriv_iff_j`.
* `Continuous.lean`: continuous representative on `[a, b]`, fundamental theorem of calculus, and the
  continuous linear map `continuousRep : W^{1,p}(a,b;X) →L[ℝ] C(Icc a b, X)`.
* `Reflection.lean`: even/odd extension across the endpoints (`reflect`, `reflectSign`);
  `HasWeakLineDeriv.comp_reflect`, `GelfandTriple.MemW.comp_reflect` (extension to
  `(2a - b, 2b - a)`, so that interior tools such as mollification reach the endpoints).
* `LionsMagenes.lean`: the Lions–Magenes theorem on a Banach Gelfand triple, `1 ≤ p ≤ ∞`, `q`
  conjugate, endpoints included (`GelfandTriple.MemW.exists_continuousOn_norm_sq_eq`): continuity
  in `H` and the energy identity `‖ũ t‖² = ‖ũ s‖² + 2∫ₛᵗ ⟨w, u⟩`; the representative
  `GelfandTriple.continuousRep` (uniqueness, energy identity, `sup` bound). Proof by reflection +
  time mollification.
* `Calculus.lean`: product rule for primitives with a bounded bilinear map
  (`TimeDependent.integral_eq_sub_of_bilinear`, symmetric form
  `two_mul_integral_eq_sub_of_bilinear_symm`); on a triple, `d/dt ‖ũ‖² = 2⟨w, u⟩` in weak, a.e. and
  absolutely continuous form, the polarised identity `MemW.inner_continuousRep_eq`, and
  `TimeDependent.intervalIntegrable_bilinear_of_sub_eq_integral`.
* `Compactness/`: the Aubin–Lions–Simon theorem in Simon's general Banach form (`X ⋐ B ⊂ Y`,
  `i` compact, `j` injective; `r = 1` allowed for `p < ∞`, `r > 1` for `C([a,b]; B)`), in set form
  (`totallyBounded_of_bounded_of_bounded_deriv`, `isCompact_closure_of_bounded_of_bounded_deriv`,
  `exists_isCompact_closure_of_bounded_of_bounded_deriv`) and sequential form
  (`exists_subseq_tendsto_…`, `exists_subseq_tendstoUniformly_…`). Files: `CellAverage` (averages
  over uniform partitions), `Criterion` (compactness criterion, Ehrling step), `Theorem` (`p < ∞`),
  `Uniform` (`p = ∞`, continuity in `B`).
* The time layer of the duality existence method moved to `Toolkit/PDE/LinearEvolution/` on
  2026-12-03.
* `JointLp.lean`: the bridge `Lᵖ(μ; Lᵖ(ν; E)) ≅ Lᵖ(μ × ν; E)`, `1 ≤ p < ∞`
  (`TimeDependent.lpUncurry 𝕜 hp`, a linear isometric equivalence; `ν` s-finite and separable, `E`
  separable and complete, `μ` arbitrary), so that `L²(a, b; L²(ν))` solutions are functions
  `f (t, y)`. The joint-to-Bochner direction is the map of sections `t ↦ [g (t, ·)]`
  (`sectionLp`, strongly measurable by `stronglyMeasurable_of_measurable_dist`); a.e. descriptions
  `lpUncurry_symm_apply_ae`, `lpUncurry_apply_ae`, `lpUncurry_toLp`; the pairing of weak
  formulations `integral_inner_lpUncurry_symm` (iterated) and `…_eq_integral_prod` (joint), with
  real scalar forms `…_real`. For `Y = ℝᵈ × ℝᵈ` supply `IsSeparable volume` as
  `isSeparable_of_sigmaFinite _` (instance search exceeds `synthInstance.maxSize`).

Related: the integral form of Grönwall's inequality is in `Toolkit/ODE/GronwallIntegral.lean`.

Users: `Galerkin/Abstract` (parabolic and hyperbolic Galerkin theory) uses this layer for the
triple, weak time derivatives and Lions–Magenes since 2026-11-28; its own copies were deleted.

## Known issue

`MemLp.add` / `MemLp.zero` for `StrongDual ℝ V`-valued maps time out unless the codomain is given
explicitly (`(ε := StrongDual ℝ V)`); this is a Mathlib unification problem. Keep `V′`-valued
algebra behind the `MemW` API.
