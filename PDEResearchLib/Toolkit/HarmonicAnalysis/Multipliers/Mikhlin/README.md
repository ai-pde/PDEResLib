# Mikhlin–Hörmander multiplier theorem

Built 2026-11-14. Every file compiles with no `sorry` and uses only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). All lines are at most 100 characters. Only Mathlib
and PDEResLib modules are imported, and only the modules that are needed (no `import Mathlib`).

Build with:

```
lake build PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Mikhlin.All
```

---

## 1. What is in this folder

| File | Lines | Contents |
|---|---|---|
| [Basic.lean](Basic.lean) | 242 | **The multiplier theorem** on Schwartz functions, for real symbols and then complex ones. Also `IsSymbolZero.comp_clm`, `.re`, `.im`, `.norm_le`. |
| [LpOperator.lean](LpOperator.lean) | 223 | `IsLpMultiplier`; the extension `lpCLM : L^p →L L^p`; agreement with Mathlib's `fourierMultiplierCLM` on `𝓢'`; the theorem in operator form and in distribution form |
| [Riesz.lean](Riesz.lean) | 211 | The Riesz transforms `riesz j` and the Leray components `leray j k` as operators on `L^p`; `leraySymbol_eq` (`P = I + R ⊗ R` at the symbol level) |
| [Symbols.lean](Symbols.lean) | 245 | The dilation criterion `isSymbolZero_of_dilation`. Bessel-type symbols of order 0: `(1+‖ξ‖²)^{−t/2}` and `⟪ξ,v⟫(1+‖ξ‖²)^{−1/2}`, with their temperate growth |
| [All.lean](All.lean) | 4 | Imports everything above |
| **Total** | **925** | |

The Bessel-potential spaces `H^{s,p}` for `1 < p < ∞`, built on this theorem, live in the Sobolev
library:
[Toolkit/FunctionSpaces/Sobolev/Bessel/Lp.lean](../../../FunctionSpaces/Sobolev/Bessel/Lp.lean)
(278 lines; see §2). (An earlier version in the old Sobolev layer was deleted with that layer on
2026-11-28.)

---

## 2. Main statements

Throughout, the space is `ℝⁿ = EuclideanSpace ℝ (Fin n)` with `n ≥ 1`, and `1 < p < ∞`. A
**Mikhlin symbol** is an `m : ℝⁿ → ℂ` that is smooth on `ℝⁿ \ {0}` and satisfies

  `‖ξ‖^j ‖D^j m(ξ)‖ ≤ A_j`   for `ξ ≠ 0` and `j ≤ n + 2`.

In Lean this is `SymbolClassZero.IsSymbolZero (n + 2) A m`
(`Toolkit/HarmonicAnalysis/Multipliers/SymbolClassZero.lean`).

### The theorem

- `Mikhlin.exists_eLpNorm_fourierInv_mul_fourier_le`: there is one constant `C(n, p, A)` such that,
  for every Mikhlin symbol `m` with constants `A` and every Schwartz `F`,
  `‖𝓕⁻(m · 𝓕F)‖_p ≤ C ‖F‖_p`.
- `Mikhlin.exists_isLpMultiplier`: the same statement, packaged as
  `IsLpMultiplier p m C`, which also records that `m · 𝓕F` is integrable.
- `Mikhlin.exists_distLpNorm_fourierMultiplierCLM_le`: the distribution form. If `m` also has
  temperate growth, then `‖m(D)u‖_p ≤ C ‖u‖_p` for every `u ∈ 𝓢'`. Here `m(D)` is Mathlib's
  `TemperedDistribution.fourierMultiplierCLM`, and `‖·‖_p` is `Besov.distLpNorm` (`∞` unless
  `u ∈ L^p`).

### Operators on `L^p`

- `IsLpMultiplier.lpCLM`: the unique bounded extension `T_m : L^p →L[ℂ] L^p`, with
  `norm_lpCLM_le` (`‖T_m‖ ≤ max C 0`).
- `IsLpMultiplier.coe_lpCLM`: for a temperate symbol, `T_m f` equals Mathlib's
  `fourierMultiplierCLM ℂ m f`.
- `Mikhlin.riesz hn hp1 hp2 j`: the Riesz transform `R_j`, with symbol `−iξ_j/|ξ|`.
  `norm_riesz_le` gives a common bound for all `j`.
- `Mikhlin.leray hn hp1 hp2 j k`: the Leray component `P_{jk}`, with symbol
  `δ_{jk} − ξ_jξ_k/|ξ|²`. `norm_leray_le` gives a common bound for all `j`, `k`.

### Consumer: Bessel-potential spaces `H^{s,p}` (Mathlib's `MemSobolev s p`)

In `Toolkit/FunctionSpaces/Sobolev/Bessel/Lp.lean` (namespace `PDEResLib`), for `1 < p < ∞`:

- `exists_distLpNorm_besselPotential_fourierMultiplierCLM_le` and
  `MemSobolev.fourierMultiplierCLM_of_isSymbolZero`: temperate Mikhlin multipliers map `H^{s,p}`
  to itself.
- `exists_distLpNorm_besselPotential_le` and `MemSobolev.mono_of_one_lt`: `H^{s,p} ⊂ H^{s',p}`
  when `s' ≤ s`.
- `exists_distLpNorm_besselPotential_lineDerivOp_le` and `MemSobolev.lineDerivOp_of_one_lt`:
  `∂_v : H^{s,p} → H^{s−1,p}`.
- The bundled operators `BesselPotentialSpace.fourierMultiplierCLMOfOneLt`, `inclusionOfOneLt`
  and `lineDerivCLMOfOneLt`.

Mathlib proves the last two mapping properties only for `p = 2`, by Plancherel.

---

## 3. Proof outline

Every analytic ingredient was already in the library. Before this folder, they had been assembled only
for the single symbol `ξᵢξⱼ/|ξ|²`. `Basic.lean` assembles them for a general symbol.

1. **Truncation.** Multiply by the annular cutoffs `Ψ_ε`. The products `Ψ_ε m` are smooth with
   compact support, and they are symbols of order 0 with constants independent of `ε`
   (`SymbolClassZero.exists_isSymbolZero_cutoff`).
2. **Kernel bounds.** The kernels `K_ε = 𝓕⁻(Ψ_ε m)` satisfy `|K_ε| ≲ |x|^{−n}` and
   `|∇K_ε| ≲ |x|^{−n−1}`, uniformly in `ε` (`SymbolZeroKernel`).
3. **Calderón–Zygmund.** The CZ theorem gives an `L^p` bound for `Ψ_ε m`, uniform in `ε`
   (`CZKernel.exists_eLpNorm_fourierInv_mul_fourier_le`).
4. **Removing the cutoff.** Let `ε → 0` and apply Fatou
   (`BoundedMultiplierLp.eLpNorm_fourierInv_mul_fourier_le_of_cutoff`). That lemma is stated for
   real symbols, so a complex symbol is split as `T_m = T_{Re m} + i T_{Im m}`.

The symbol estimates in `Symbols.lean` come from one dilation criterion. If the dilates
`a(R·)`, `R ≥ 1`, have derivatives bounded on the unit sphere uniformly in `R`, then `a` is a
symbol of order 0. The uniform bounds for the family `(ε + ‖η‖²)^{σ/2}` were already in
`Toolkit/FunctionSpaces/Besov/LittlewoodPaley/BesselSymbol.lean` (`Besov.Cutoff.exists_bound_iteratedFDeriv_rpowSymbol`).

### Reused code

| From | Used for |
|---|---|
| `Toolkit/HarmonicAnalysis/Multipliers` (`SymbolClassZero`, `SymbolZeroKernelBounds`, `BoundedMultiplierLpTruncation`, `AnnularCutoffMultiplier`) and `Toolkit/HarmonicAnalysis/CalderonZygmund` (`CZKernel`) | The whole proof of the theorem |
| `Toolkit/HarmonicAnalysis/Riesz/RieszTransform.lean`: `RieszTransform.rieszSymbol` | The Riesz symbols. Here they are extended from `L²` to `L^p`. |
| `BoundedMultiplierLp.exists_eLpNorm_symbol_le` | The `ξ_jξ_k/|ξ|²` part of the Leray projection |
| `Toolkit/FunctionSpaces/Besov` (`LpNorm.lean`: `distLpNorm`; `BesselSymbol.lean`: the `rpowSymbol` derivative bounds) | The distribution-level norm and the symbol estimates |
| Mathlib: `LinearMap.extendOfNorm`, `SchwartzMap.denseRange_toLpCLM`, `fourierMultiplierCLM` | The `L^p` extension and the distribution form |

---

## 4. Not done

- **The sharp hypotheses.** The theorem needs `n + 2` derivatives. Mikhlin's form needs
  `⌊n/2⌋ + 1`, and Hörmander's needs `L²`-Sobolev regularity of order `> n/2` on dyadic annuli.
  The `n + 2` form covers every symbol used so far: homogeneous degree-0 symbols that are smooth
  on the sphere, and Bessel-type symbols.
- **Composition `T_a T_b = T_{ab}` on `L^p`.** Without it, `P_{jk} = δ_{jk} + R_j R_k` is proved
  only at the symbol level.
- **The endpoint cases for a general Mikhlin symbol.** The library has two endpoint bounds:
  - weak (1,1), for bounded continuous kernels with Hörmander's condition and an `L²` bound:
    `CZKernel.weakType11`, in
    `Toolkit/HarmonicAnalysis/CalderonZygmund/CalderonZygmundWeakType11.lean`;
  - `L^∞ → BMO`, for kernels `𝓕⁻m` with `m` integrable and bounded: `BMO.seminorm_conv_le`, in
    `Toolkit/FunctionSpaces/BMO/CalderonZygmund.lean`.

  Neither has been carried through the cutoff limit `ε → 0` to a general Mikhlin symbol, as
  step 4 of §3 does for `L^p`.

---

## 5. Size and how it was built

The folder has 925 lines. It is small because the Calderón–Zygmund machinery already existed
(now `Toolkit/HarmonicAnalysis/CalderonZygmund` and `Toolkit/HarmonicAnalysis/Multipliers`).
`Basic.lean` was written in the main session; `LpOperator`, `Riesz` and `Symbols` were written by
parallel agents against fixed statements. The `H^{s,p}` layer (formerly `Sobolev.lean` here) has
moved to `Toolkit/FunctionSpaces/Sobolev/Bessel/Lp.lean`; the convention-ratio symbol
`⟨2πξ⟩^s/⟨ξ⟩^s` (formerly in `Symbols.lean`) was removed together with its only consumer, the old
convention bridge.
