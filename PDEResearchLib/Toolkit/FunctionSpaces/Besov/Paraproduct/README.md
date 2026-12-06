# Paraproduct calculus in Besov spaces `B^s_{p,q}`

Built 2026-11-15. Every file compiles with no `sorry` and no warnings and uses only the standard
axioms (`propext`, `Classical.choice`, `Quot.sound`). Lines are at most 100 characters. Only
Mathlib and pde_ai are imported, and only the modules needed. Nothing from `Problems` or `Tests`.

```
lake build Toolkit.Besov.Paraproduct.All
```

The Besov theory of `Toolkit/Besov` acts on tempered distributions. Products need functions, so
this folder works with the Littlewood–Paley blocks as convolutions of functions,
`Δ_j h = K_j ⋆ h` (`blockFn`), `S_N h = L_N ⋆ h` (`lowFn`), identifies them with the
distributional blocks (`blockOp_ofFun`), and proves the two estimates of paraproduct calculus that
nonlinear PDE uses, for **general** `1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, `s > 0`. Namespace `Besov.Cutoff`.

## Main theorems

| Theorem | Statement |
|---|---|
| `exists_besovNorm_mul_le` | **Tame product**: `‖fg‖_{B^s_{p,q}} ≤ C (‖f‖_∞ ‖g‖_{B^s_{p,q}} + ‖f‖_{B^s_{p,q}} ‖g‖_∞)` for `f, g ∈ L^p ∩ L^∞` |
| `exists_commutator_le` | **Commutator** (Bahouri–Chemin–Danchin, Lemma 2.100): `‖(2^{js} ‖Δ_j(f ∂_e g) − f Δ_j ∂_e g‖_{L^p})_j‖_{ℓ^q} ≤ C |e| (‖∇f‖_∞ ‖g‖_{B^s_{p,q}} + ‖f‖_{B^s_{p,q}} ‖∇g‖_∞)` |

## Files

| File | Lines | Contents |
|---|---|---|
| [Function.lean](Function.lean) | 344 | `ofFun`, `blockFn`, `lowFn`, `lowPart` (`S_{k−3}`), `nearPart` (`Δ̃_k`); Young in every `L^r` (incl. `L^∞`); `blockOp_ofFun`; `∑_{j≤N} Δ_j = S_N`; `Δ_j = Δ_j Δ̃_j`; `S_N h → h` in `L^p` (`tendsto_lowFn`, Minkowski's integral inequality + continuity of translation) |
| [Moments.lean](Moments.lean) | 465 | `‖Δ_j(a h) − a Δ_j h‖_{L^r} ≤ C 2^{−j} ‖∇a‖_∞ ‖h‖_{L^r}` (first moment of the kernel); the same for `S_N`; `Δ_j ∂_e = ∂_e Δ_j`; Bernstein for derivatives `‖∂_e Δ_j h‖_r ≤ C 2^j |e| ∑_{W j} ‖Δ_i h‖_r` |
| [Support.lean](Support.lean) | 319 | **Spectral support of products**: `𝓕⁻τ ⋆ ((𝓕⁻σ₁ ⋆ a)(𝓕⁻σ₂ ⋆ b)) = 0` when `τ(ξ+η)σ₁(ξ)σ₂(η) ≡ 0` (`conv_mul_conv_eq_zero`); dyadic consequences for paraproducts and remainders |
| [Product.lean](Product.lean) | 628 | Bony decomposition (exact identity `lowFn_mul_lowFn_eq_paraproduct_add`), ℓ¹ ⋆ ℓ^q Young (`eLpNorm_count_conv_le`), Minkowski for series in ℓ^q; **tame product estimate** |
| [Commutator.lean](Commutator.lean) | 830 | **Commutator estimate** |
| `All.lean` | 5 | |
| **Total** | **2,591** | |

## Uses

- `HyperbolicEquations/SymmetricSystems/Quasilinear/Continuation`: block energy estimates and the
  Beale–Kato–Majda criterion (with `p = q = 2`).
- Planned: Moser composition estimates `‖F(u)‖_{B^s_{p,q}} ≤ C(‖u‖_∞) ‖u‖_{B^s_{p,q}}`.
