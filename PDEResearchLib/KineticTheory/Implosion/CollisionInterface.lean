import PDEResearchLib.KineticTheory.Foundations.MaxwellianMoments
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.Profile
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# The collision-operator interface of the kinetic implosion framework

The kinetic implosion framework (BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang,
arXiv 2602.05981, §§2–4, 6–7, 9.1–9.4) uses the collision operator `Q` only through the
properties packaged here. Every property is stated at the **reference Gaussian**
`µ = M_{1,0,3/5}` (BCGJVY (2.16)); the dilation and translation fields transport it to the
local Maxwellians `M = µ(V̊)`, `V̊ = (V − Ū)/C̄_s` of the framework (BCGJVY (2.17)).

There are two levels.

* `CollisionOperator` (this file): velocity-level properties of `Q`: bilinearity, Schwartz
  regularity and continuity on `𝓢 × 𝓢` (seminorm bound, `schwartz_continuous`), homogeneity of
  degree `γ` under dilations, Galilean (translation) and rotation invariance, `Q(M, M) = 0`,
  conservation for collision invariants (symmetrized), a reference dissipation norm `‖·‖_σ` with
  velocity gain `⟨v⟩^{gain}`, Guo-type coercivity of the linearized operator on the micro part, a
  trilinear bound, and continuity of `Γ = µ^{−1/2}Q(µ^{1/2}·, µ^{1/2}·)` on `𝓢 × 𝓢`
  (`gamma_continuous`, 2026-11-17).
* `TransportAdmissible` (this file): the arithmetic conditions under which the dissipation
  `ε_s⁻¹ ‖·‖²_{Y_Λ}` absorbs the cubic-in-velocity transport coefficients (BCGJVY Lemma 6.1).
* The `Y`-norm estimates proven by the operator-specific part (BCGJVY Lemma 6.5 and
  Theorem 8.1) are the fields of `MicroLinear.CollisionYEstimates`.

## Instances

* Landau (part D): `γ ∈ (√3, 2]`, `gain = γ + 2`, `dissNormSq` = the σ-norm (2.28) at `C̄_s = 1`,
  `Ū = 0`; coercivity = BCGJVY Lemma 6.4 (Guo 2002); the trilinear bound is Guo's estimate.
* Cutoff Boltzmann (Jiang–Shao–Wei–Zhang–Zhou, arXiv 2611.02970): all fields of
  `CollisionOperator` hold with `gain = γ`, `dissNormSq g = ‖ν^{1/2} g‖²`, `ν ≍ ⟨v⟩^γ` (their
  Prop. 2.5 at `m = ∞`, (4.12)), but `TransportAdmissible` fails (`gain = γ ≤ 2 < 3`): this is the
  "cubic velocity difficulty" of their Remark 1.4, which they circumvent with non-Gaussian weights
  `w_{m,ℓ}`. See `KineticTheory/Implosion/README.md`.

## Conservation is only symmetric

For bilinear `Q(f, g)` with `f ≠ g`, momentum and energy are **not** conserved individually (for
Landau, `∫ Q(f, g) v = 2 ∫∫ (∇·Φ)(v − w) f(w) g(v)`); only `Q(f, g) + Q(g, f)` is. Mass is
conserved for each `Q(f, g)`. The framework only uses the symmetric statement (`N(F̃, F̃)`,
`L_M`).
-/

open MeasureTheory Real
open scoped SchwartzMap ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket)

/-- `f : ℝ³ → ℝ` is a Schwartz function. -/
def IsSchwartzFn (f : Vel 3 → ℝ) : Prop := ∃ φ : 𝓢(Vel 3, ℝ), ⇑φ = f

/-- The adiabatic exponent `κ = 5/3` (BCGJVY (2.7)). -/
def kappa : ℝ := 5 / 3

/-- The reference Gaussian `µ(v) = (κ₂/π)^{3/2} e^{−κ₂|v|²}`, `κ₂ = 5/6`: the Maxwellian with
density `1`, mean `0` and temperature `3/5` (BCGJVY (2.16)). -/
def mu : Vel 3 → ℝ := maxwellian 1 0 (3 / 5)

/-- The polynomial parts of the basis (2.20) at the reference Gaussian:
`1, √κ v₁, √κ v₂, √κ v₃, (κ|v|² − 3)/√6`. -/
def refPoly (i : Fin 5) (v : Vel 3) : ℝ :=
  match i with
  | 0 => 1
  | 1 => √kappa * v 0
  | 2 => √kappa * v 1
  | 3 => √kappa * v 2
  | 4 => (kappa * ‖v‖ ^ 2 - 3) / √6

/-- The orthonormal basis `Φᵢ = pᵢ µ^{1/2}` of the macroscopic subspace at `µ` (BCGJVY (2.20)
with `Ū = 0`, `C̄_s = 1`). -/
def refBasis (i : Fin 5) (v : Vel 3) : ℝ := refPoly i v * √(mu v)

/-- The macro projection at `µ`: `P_M g = Σᵢ ⟨g, Φᵢ⟩ Φᵢ` (BCGJVY (2.21a)). -/
def refProjMacro (g : Vel 3 → ℝ) (v : Vel 3) : ℝ :=
  ∑ i, (∫ w, g w * refBasis i w) * refBasis i v

/-- The micro projection at `µ`: `P_m = I − P_M`. -/
def refProjMicro (g : Vel 3 → ℝ) (v : Vel 3) : ℝ := g v - refProjMacro g v

/-- The squared `L²(ℝ³_v)` norm. -/
def l2NormSq (g : Vel 3 → ℝ) : ℝ≥0∞ := ∫⁻ v, ENNReal.ofReal (g v ^ 2)

/-- The `L²(ℝ³_v)` norm (finite on Schwartz functions). -/
def l2Norm (g : Vel 3 → ℝ) : ℝ := √(l2NormSq g).toReal

/-- An (abstract) collision operator with the properties used by the kinetic implosion
framework. All properties are stated on Schwartz functions. -/
structure CollisionOperator where
  /-- The bilinear collision operator `Q(f, g)(v)`. -/
  Q : (Vel 3 → ℝ) → (Vel 3 → ℝ) → Vel 3 → ℝ
  /-- The homogeneity exponent: `Q(f_l, g_l)(v) = l^{−(γ+3)} Q(f, g)(l v)` (BCGJVY §2.1). -/
  γ : ℝ
  /-- `Q` maps Schwartz functions to Schwartz functions. -/
  schwartz : ∀ {f g}, IsSchwartzFn f → IsSchwartzFn g → IsSchwartzFn (Q f g)
  /-- **Continuity on `𝓢`** (added 2026-11-16): `Q` is a jointly continuous bilinear map
  `𝓢(ℝ³) × 𝓢(ℝ³) → 𝓢(ℝ³)`, in seminorm form: every Schwartz seminorm
  `sup_v |v|^k ‖∇ⁿQ(f, g)(v)‖` is bounded by a product of finitely many Schwartz seminorms of `f`
  and of `g`. Needed to differentiate `L_M g(X, V)` in the parameters `(s, X)` under `Q` (the
  linearized operator applied to an `X`-dependent family of Schwartz slices) and to bound the
  weighted norms of its derivatives: `Lmic_pairing_split` (BCGJVY (6.7a), Theorem 6.3). Without
  it `Q` is only bilinear on Schwartz inputs, with no continuity in its arguments. -/
  schwartz_continuous : ∀ k n : ℕ, ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
    ∀ (f g : 𝓢(Vel 3, ℝ)) (v : Vel 3), ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (Q f g) v‖ ≤
      C * (s.sup (schwartzSeminormFamily ℝ (Vel 3) ℝ)) f *
        (s.sup (schwartzSeminormFamily ℝ (Vel 3) ℝ)) g
  /-- The pairing is additive in its first Schwartz argument. -/
  add_left : ∀ {f₁ f₂ g}, IsSchwartzFn f₁ → IsSchwartzFn f₂ → IsSchwartzFn g →
    Q (f₁ + f₂) g = Q f₁ g + Q f₂ g
  /-- The pairing commutes with real scalar multiplication in its first Schwartz argument. -/
  smul_left : ∀ (c : ℝ) {f g}, IsSchwartzFn f → IsSchwartzFn g → Q (c • f) g = c • Q f g
  /-- The pairing is additive in its second Schwartz argument. -/
  add_right : ∀ {f g₁ g₂}, IsSchwartzFn f → IsSchwartzFn g₁ → IsSchwartzFn g₂ →
    Q f (g₁ + g₂) = Q f g₁ + Q f g₂
  /-- The pairing commutes with real scalar multiplication in its second Schwartz argument. -/
  smul_right : ∀ (c : ℝ) {f g}, IsSchwartzFn f → IsSchwartzFn g → Q f (c • g) = c • Q f g
  /-- **Homogeneity** under velocity dilations (BCGJVY §2.1, first display). -/
  dilation : ∀ {f g}, IsSchwartzFn f → IsSchwartzFn g → ∀ l : ℝ, 0 < l → ∀ v : Vel 3,
    Q (fun w => f (l • w)) (fun w => g (l • w)) v = l ^ (-(γ + 3)) * Q f g (l • v)
  /-- **Galilean invariance**: `Q` commutes with velocity translations. -/
  translation : ∀ {f g}, IsSchwartzFn f → IsSchwartzFn g → ∀ u v : Vel 3,
    Q (fun w => f (w + u)) (fun w => g (w + u)) v = Q f g (v + u)
  /-- **Rotation invariance** (preserves the radial symmetry of the construction, BCGJVY (4.6)). -/
  rotation : ∀ {f g}, IsSchwartzFn f → IsSchwartzFn g → ∀ (R : Vel 3 ≃ₗᵢ[ℝ] Vel 3) (v : Vel 3),
    Q (fun w => f (R w)) (fun w => g (R w)) v = Q f g (R v)
  /-- Maxwellians are equilibria: `Q(M, M) = 0` (used in (2.23a)). -/
  maxwellian_self : ∀ (ρ : ℝ) (u : Vel 3) (θ : ℝ), 0 < θ →
    Q (maxwellian ρ u θ) (maxwellian ρ u θ) = 0
  /-- Conservation of mass for each `Q(f, g)`. -/
  mass : ∀ {f g}, IsSchwartzFn f → IsSchwartzFn g → ∫ v, Q f g v = 0
  /-- Conservation for collision invariants, for the symmetrized operator
  (`N(f, f) ⊥ Φᵢ`, `P_m L_M = L_M P_m`; BCGJVY proof of Lemma 6.2). -/
  conservation : ∀ {f g}, IsSchwartzFn f → IsSchwartzFn g → ∀ ψ : Vel 3 → ℝ,
    IsCollisionInvariant ψ → ∫ v, (Q f g v + Q g f v) * ψ v = 0
  /-- The reference dissipation norm (squared) at `µ`. Landau: the σ-norm (2.28) with
  `C̄_s = 1`, `Ū = 0`; Boltzmann: `‖ν^{1/2} g‖²`. -/
  dissNormSq : (Vel 3 → ℝ) → ℝ≥0∞
  /-- The velocity gain of the dissipation: Landau `γ + 2` ((5.7)–(5.8)), cutoff Boltzmann `γ`. -/
  gain : ℝ
  /-- For every `{g}`, if `g` is a Schwartz function, then `dissNormSq g` is finite. -/
  dissNormSq_lt_top : ∀ {g}, IsSchwartzFn g → dissNormSq g < ⊤
  /-- For every `(c : ℝ) (g : Vel 3 → ℝ)`, `dissNormSq (c • g)` equals `ENNReal.ofReal (c ^ 2) *
  dissNormSq g`. -/
  dissNormSq_smul : ∀ (c : ℝ) (g : Vel 3 → ℝ),
    dissNormSq (c • g) = ENNReal.ofReal (c ^ 2) * dissNormSq g
  /-- `g ↦ ‖g‖_σ` satisfies the triangle inequality on Schwartz functions. (Restricted to
  Schwartz `f`, `g`: for arbitrary functions it fails for Landau, since `gradient` is `0` at
  non-differentiable points, see `landauDissNorm_add_le_schwartz`.) -/
  dissNorm_add_le : ∀ {f g : Vel 3 → ℝ}, IsSchwartzFn f → IsSchwartzFn g →
    dissNormSq (f + g) ^ (1 / 2 : ℝ) ≤ dissNormSq f ^ (1 / 2 : ℝ) + dissNormSq g ^ (1 / 2 : ℝ)
  /-- **Velocity gain** `‖⟨v⟩^{gain/2} g‖² ≲ ‖g‖²_σ` (Landau: (5.8); this defines `Λ`, (5.7)). -/
  gain_le_dissNormSq : ∃ C : ℝ, 0 < C ∧ ∀ g, IsSchwartzFn g →
    ∫⁻ v, ENNReal.ofReal (bracket v ^ gain * g v ^ 2) ≤ ENNReal.ofReal C * dissNormSq g
  /-- The dissipation norm is dominated by a weighted `H¹_v` norm (used for macroscopic,
  Gaussian, functions: (C.32b), (C.13)). -/
  dissNormSq_le_H1 : ∃ C : ℝ, 0 < C ∧ ∀ g, IsSchwartzFn g →
    dissNormSq g ≤ ENNReal.ofReal C *
      ∫⁻ v, ENNReal.ofReal (bracket v ^ gain * (g v ^ 2 + ‖fderiv ℝ g v‖ ^ 2))
  /-- **Coercivity** of the linearized operator `L_µ g = µ^{−1/2}[Q(µ, µ^{1/2}g) + Q(µ^{1/2}g, µ)]`
  on the micro part (BCGJVY Lemma 6.4 at the reference Gaussian; Guo). -/
  coercive : ∃ C : ℝ, 0 < C ∧ ∀ g, IsSchwartzFn g →
    ∫ v, (√(mu v))⁻¹ * (Q mu (fun w => √(mu w) * g w) v + Q (fun w => √(mu w) * g w) mu v) *
      g v ≤ -C * (dissNormSq (refProjMicro g)).toReal
  /-- **Trilinear bound** for `Γ(f, g) = µ^{−1/2} Q(µ^{1/2} f, µ^{1/2} g)` (Guo; the velocity
  input of BCGJVY Theorem 8.1). Symmetric form, as needed for cutoff Boltzmann. -/
  trilinear : ∃ C : ℝ, 0 < C ∧ ∀ f g h, IsSchwartzFn f → IsSchwartzFn g → IsSchwartzFn h →
    |∫ v, (√(mu v))⁻¹ * Q (fun w => √(mu w) * f w) (fun w => √(mu w) * g w) v * h v| ≤
      C * (l2Norm f * √(dissNormSq g).toReal + √(dissNormSq f).toReal * l2Norm g) *
        √(dissNormSq h).toReal
  /-- **Continuity of `Γ` on `𝓢`** (added 2026-11-17 by user decision):
  `Γ(f, g) = µ^{−1/2} Q(µ^{1/2} f, µ^{1/2} g)` is a jointly continuous bilinear map
  `𝓢(ℝ³) × 𝓢(ℝ³) → 𝓢(ℝ³)`, in seminorm form (as `schwartz_continuous` for `Q`). Since
  `L_µ g = Γ(µ^{1/2}, g) + Γ(g, µ^{1/2})`, it gives finite polynomially weighted Sobolev norms of
  `L_M g` and `N(f, g)`, whose factor `M₁^{−1/2}` grows like a Gaussian (`schwartz_continuous` only
  gives Schwartz decay of `Q(·, ·)`, not Gaussian decay): needed to split the pairings
  `⟨L_M g, g⟩_{Y^k}`, `⟨N(f, g), h⟩_{Y^k}` (`Lmic_pairing_split`, (6.7a); (9.58a), (9.66)–(9.68)).
  Landau: Guo's form of `Γ`, with polynomially growing coefficients. -/
  gamma_continuous : ∀ k n : ℕ, ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
    ∀ (f g : 𝓢(Vel 3, ℝ)) (v : Vel 3), ‖v‖ ^ k * ‖iteratedFDeriv ℝ n
      (fun w => (√(mu w))⁻¹ * Q (fun u => √(mu u) * f u) (fun u => √(mu u) * g u) w) v‖ ≤
      C * (s.sup (schwartzSeminormFamily ℝ (Vel 3) ℝ)) f *
        (s.sup (schwartzSeminormFamily ℝ (Vel 3) ℝ)) g

namespace CollisionOperator

variable (Q : CollisionOperator)

/-- The reference dissipation norm `‖g‖_σ`. -/
def dissNorm (g : Vel 3 → ℝ) : ℝ := √(Q.dissNormSq g).toReal

/-- The linearized operator at the reference Gaussian,
`L_µ g = µ^{−1/2}[Q(µ, µ^{1/2}g) + Q(µ^{1/2}g, µ)]`. -/
def refLin (g : Vel 3 → ℝ) (v : Vel 3) : ℝ :=
  (√(mu v))⁻¹ * (Q.Q mu (fun w => √(mu w) * g w) v + Q.Q (fun w => √(mu w) * g w) mu v)

/-- The nonlinear operator at the reference Gaussian, `Γ(f, g) = µ^{−1/2} Q(µ^{1/2}f, µ^{1/2}g)`. -/
def refGamma (f g : Vel 3 → ℝ) (v : Vel 3) : ℝ :=
  (√(mu v))⁻¹ * Q.Q (fun w => √(mu w) * f w) (fun w => √(mu w) * g w) v

/-- Coercivity in terms of `refLin`. -/
theorem refLin_coercive : ∃ C : ℝ, 0 < C ∧ ∀ g, IsSchwartzFn g →
    ∫ v, Q.refLin g v * g v ≤ -C * (Q.dissNormSq (refProjMicro g)).toReal :=
  Q.coercive

end CollisionOperator

/-- **Transport admissibility** of a collision operator for an implosion profile with speed `r`
(BCGJVY Lemma 6.1, with `Λ = C̄_s^{γ+3} ⟨V̊⟩^{gain}`):

* `3 < gain`: the cubic velocity growth `⟨V̊⟩³` of `d_M`, `d̃_M` ((C.16)) is interpolated between
  `Y` and `Y_Λ` with exponent `θ = 3/gain < 1` ((6.1a); Landau: `gain = γ + 2 > 3 ⟺ γ > 1`);
* `(r − 1)(3(γ + 3)/gain − 1) ≤ 1`: the spatial part of (6.1a), `⟨X⟩⁻¹ ≲ C̄_s^{3(γ+3)/gain − 1}`;
* `(r − 1)(γ + 3)/2 ≤ 1`: the spatial part of (6.1b), `⟨X⟩⁻¹ ≲ C̄_s^{(γ+3)/2}`;
* `γ ≤ 3`: `C̄_s^{3−γ} ≲ 1` in the error estimate (6.8e).

Fails for cutoff Boltzmann (`gain = γ ≤ 2`). -/
structure TransportAdmissible (Q : CollisionOperator) (r : ℝ) : Prop where
  /-- `3` is strictly less than `Q.gain`. -/
  three_lt_gain : 3 < Q.gain
  /-- `(r - 1) * (3 * (Q.γ + 3) / Q.gain - 1)` is bounded above by `1`. -/
  spatial_cubic : (r - 1) * (3 * (Q.γ + 3) / Q.gain - 1) ≤ 1
  /-- `(r - 1) * (Q.γ + 3) / 2` is bounded above by `1`. -/
  spatial_linear : (r - 1) * (Q.γ + 3) / 2 ≤ 1
  /-- `Q.γ` is bounded above by `3`. -/
  γ_le_three : Q.γ ≤ 3

/-- For a Landau-type operator (`gain = γ + 2`) with `1 < γ ≤ 2` and `1 < r < 4/3`, the
admissibility conditions hold (the computation in the proof of BCGJVY Lemma 6.1). -/
theorem transportAdmissible_of_landauType {Q : CollisionOperator} {r : ℝ}
    (hgain : Q.gain = Q.γ + 2) (hγ1 : 1 < Q.γ) (hγ2 : Q.γ ≤ 2) (hr1 : 1 < r) (hr : r < 4 / 3) :
    TransportAdmissible Q r := by
  have hg : 0 < Q.γ + 2 := by linarith
  refine ⟨by rw [hgain]; linarith, ?_, ?_, by linarith⟩
  · rw [hgain]
    have h1 : 3 * (Q.γ + 3) / (Q.γ + 2) - 1 = 2 + 3 / (Q.γ + 2) := by field_simp; ring
    have h2 : 3 / (Q.γ + 2) ≤ 1 := by rw [div_le_one hg]; linarith
    rw [h1]
    nlinarith
  · nlinarith

end KineticTheory.Implosion

end
