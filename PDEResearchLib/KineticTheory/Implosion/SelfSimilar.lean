import PDEResearchLib.KineticTheory.Implosion.SelfSimilar.Ansatz
import PDEResearchLib.KineticTheory.Implosion.SelfSimilar.SoundSpeed
import PDEResearchLib.KineticTheory.Implosion.SelfSimilar.ErrorsClosedForm
import PDEResearchLib.KineticTheory.Implosion.SelfSimilar.ErrorBounds

/-!
# The kinetic self-similar ansatz and the profile local Maxwellian

BCGJVY §2.1–2.2 (arXiv 2602.05981), for an abstract collision operator `Q` (`CollisionOperator`).

## Self-similar variables (§2.1)

`f(t, x, v) = (1 − t)^{c_f} F(s, X, V)`, `s = −log(1 − t)`, `X = x/(1 − t)^{c_x}`,
`V = v/(1 − t)^{c_v}` (2.1). With `c_x = c_v + 1` the kinetic equation `∂ₜf + v·∇ₓf = ε₀⁻¹Q(f, f)`
becomes (2.2b)

  `∂_s F + (c_x X·∇_X + V·∇_X + c_v V·∇_V) F = c_f F + ε_s⁻¹ Q(F, F)`,
  `ε_s = ε₀ e^{s(c_f + (γ+3)c_v + 1)}` (2.2c).

With `c_f = 0`, `c_x = 1/r`, `c_v = 1/r − 1` (2.12b), `ε_s = ε₀ e^{−ωs}`,
`ω = γ + 2 − (γ + 3)/r` (2.11a).

## The background (§2.2)

`Background` packages the imploding Euler profile (`ImplodingProfile`), the far-field cutoff `χ`
and the radius `R₀`. The modified sound speed is
`C̄_s = C̄ χ(X/R_s) + R_s^{−r+1}(1 − χ(X/R_s))`, `R_s = R₀ e^{s/r}` (2.13)–(2.14), with
`ρ̄_s = C̄_s³`, `Θ̄_s = (3/5) C̄_s²`; the local Maxwellians are `M₁ = M_{1,Ū,Θ̄_s}`,
`M = M_{ρ̄_s,Ū,Θ̄_s} = µ(V̊)`, `V̊ = (V − Ū)/C̄_s` (2.15)–(2.17).
The profile errors `E_M, E_ρ, E_U, E_P, E_C` are (2.18).

`Cs` is a local definition, to be identified with the modified profile of
`FluidEquations/Euler/Compressible/Implosion/SelfSimilar.lean` (part B, in preparation).

## Main statements

* `omega_eq`, `omega_pos_iff`, `cx_mul_etaBar`: exponent algebra (proved);
* `collision_rescale`: `Q(c f(l·), c f(l·))(v) = c² l^{−(γ+3)} Q(f, f)(lv)` (proved);
* `isKineticSolution_of_selfSimilar`: (2.2b) ⇒ (1.1) (proved);
* `critical_scaling`: the `η̄`-weighted norm of the density is scaling invariant (2.32) (proved);
* `Cs_pos`, `M1_eq_mu`, `M_eq_mu`: (2.17b) (proved);
* `Cs_comparable`, `Cs_deriv_le`: BCGJVY Lemma 3.2, (3.3a) (proved, from `sound_comparable`,
  `sound_decay` and the cutoff, via the Leibniz rule);
* `errorRho_eq`, `errorC_eq_zero`, `errorC_errorU_deriv_le`: Lemma A.1 (A.3)–(A.5) (proved).

## Method for the profile errors

`errorM_eq_poly` writes `E_M = M · P(V − Ū)` with `P` an explicit polynomial of degree 4
(characteristic derivative of `M = K e^{−(5/6)C̄_s⁻²|V−Ū|²}`); the Gaussian moments of
`KineticTheory/Foundations/Maxwellian.lean` (and `integral_maxwellian_mul_odd`) then give the closed forms
`errorRho_formula`, `errorP_formula`, `errorC_formula`, `errorU_formula`
(`E_U = 3∇C̄_s − C̄_s⁻¹(c̄_v Ū − ∇Ū(c̄_x X + Ū))`). The exact cut-off identity `Cs_mul_errorC`
(`C̄_s E_C = ⅓ b(1 − χ_R)∇·Ū + (C̄ − b)R⁻¹∇χ(X/R)·Ū`) and weighted Leibniz bounds
(`norm_iteratedFDeriv_mul_le_geom`, `norm_iteratedFDeriv_inv_le` for `1/C̄_s`) give (A.4)–(A.5).
-/
