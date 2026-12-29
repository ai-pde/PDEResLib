import PDEResLib.FluidEquations.Euler.Compressible.Implosion.SelfSimilar

/-!
# The linearized Euler equations around the (modified) imploding profile (BCGJVY §3.2, App. A)

BCGJVY (arXiv 2602.05981) linearize the self-similar Euler system (2.6b) (with `c_f = 0`) around
the *modified* profile `(ρ̄_s, Ū, P̄_s) = (C̄_s³, Ū, (3/5)C̄_s⁵)` (2.14b), where

  `C̄_s := C̄ χ_{R_s} + R_s^{−r+1}(1 − χ_{R_s})`,   `R_s := R₀ e^{c̄_x s}`,   (2.13)–(2.14a)

`χ_R(X) = χ(X/R)` for a cutoff `1_{B₁} ≤ χ ≤ 1_{B₂}`. They use the *moment* perturbation variables
(3.8): for a kinetic perturbation `F = M + M₁^{1/2}F̃`,

  `(ρ̃, Ũ, P̃) = ∫ M₁^{1/2}F̃ (1, (V − Ū)/C̄_s, |V − Ū|²/(3C̄_s²)) dV`,   `B̃ = ρ̃ − P̃`.

For a local Maxwellian `F = M_{ρ,U,Θ}` (the Euler closure, `P = ρΘ`) these are

  `ρ̃ = ρ − C̄_s³`,  `Ũ = C̄_s⁻¹ρ(U − Ū)`,  `P̃ = C̄_s⁻²(P + ⅓ρ|U − Ū|² − P̄_s)`,  `B̃ = ρ̃ − P̃`
  (`pertRho`, `pertU`, `pertP`, `pertB`),

and conversely `ρ = C̄_s³ + P̃ + B̃` (`rhoTot`). Integrating the kinetic equation against
`1, V − Ū, |V − Ū|²` (App. A.2) gives the linear system (3.9) with the operators (3.9c)

  `L_{U,s}W̃ = −(c̄_x X + Ū)·∇Ũ − C̄_s∇P̃ + (3c̄_v − ⅔∇·Ū − E_C)Ũ − (∇Ū)Ũ − 2∇C̄_s P̃
              + 3C̄_s⁻¹C̄∇C̄(P̃ + B̃)`,
  `L_{P,s}W̃ = −(c̄_x X + Ū)·∇P̃ − C̄_s∇·Ũ + (3c̄_v − ∇·Ū − 2E_C)P̃ − (∇C̄_s + ⅔E_U)·Ũ`,
  `L_{B,s}W̃ = −(c̄_x X + Ū)·∇B̃ + (3c̄_v − ∇·Ū)B̃ + 2E_C P̃ + ⅔E_U·Ũ`

(`LU`, `LP`, `LB`), the profile errors `C̄_s³(E_U, E_P)` (2.18), (A.1) (`EU`, `EP`, `Erho`, `EC`),
and the micro-moments `I₁, I₂` (2.22c). In the purely hydrodynamic setting (Euler closure) the
micro part `M₁^{1/2}F̃_m = M_{ρ,U,Θ} − M − M₁^{1/2}F̃_M` has the explicit moments

  `S = ∫ M₁^{1/2}F̃_m V̊⊗V̊ = ρ⁻¹(Ũ⊗Ũ − ⅓|Ũ|² Id)`,
  `q = ∫ M₁^{1/2}F̃_m |V̊|²V̊ = Ũ((2P̃ − 3B̃)/ρ − ⅔|Ũ|²/ρ²)`,

(`stress`, `heat`; `V̊ = (V − Ū)/C̄_s` (2.15)), and `I₁, I₂` become the **nonlinear remainders**

  `N_U = ∇·(C̄_s S) + S∇C̄_s`,   `N_P = ⅓(∇·(C̄_s q) + 2 S:∇Ū + 2 q·∇C̄_s)`   (`NU`, `NP`).

## Main statements

* `euler_decomposition_rho/U/P/B` — **the decomposition identity**: for classical (jointly
  differentiable in `(s, X)`) fields `(ρ, U, P)` with `ρ ≠ 0`, `C̄_s ≠ 0`, the moments (`projRho`,
  `projU`, `projP`, `projB`) of the residual of the Euler system (2.6b) at `(ρ, U, P)` equal

    `∂ₛρ̃ + (c̄_x X + Ū)·∇ρ̃ + ∇·(C̄_sŨ) − (3c̄_v − ∇·Ū)ρ̃ + C̄_s³E_ρ`             (3.9a)
    `∂ₛŨ − L_{U,s}W̃ + C̄_s³E_U + N_U(W̃)`,   `∂ₛP̃ − L_{P,s}W̃ + C̄_s³E_P + N_P(W̃)`,
    `∂ₛB̃ − L_{B,s}W̃ − N_P(W̃)`                                                    (3.9b)

  i.e. (Euler at profile + perturbation) = (profile error) + (linear part) + (nonlinear part);
  at `W̃ = 0` (i.e. `(ρ, U, P) = (ρ̄_s, Ū, P̄_s)`) the moments are exactly the profile errors
  `C̄_s³(E_ρ, E_U, E_P)`, which are *defined* as the scaled residuals of (2.6b) at the profile;
* `isSelfSimilarEulerAt_iff_proj`, `isSelfSimilarEulerAt_iff_pert` — consequently (2.6b) holds
  iff the perturbation system `∂ₛW̃ = L_{E,s}W̃ − (N_U, N_P, −N_P) − (C̄_s³E_U, C̄_s³E_P, 0)` (3.11)
  holds;
* profile errors (A.1c), (A.2b), (A.3): `EU_eq` (`E_U = C̄_s⁻¹((c̄_xX + Ū)·∇Ū − c̄_vŪ +
  3C̄_s∇C̄_s)`), `Erho_eq`, `EP_eq` (`E_ρ = E_P = 3E_C`), `EU_eq_of_vel`
  (`E_U = C̄_s⁻¹(3C̄_s∇C̄_s − 3C̄∇C̄)`);
* the modified profile (2.13)–(2.14): `Rs`, `cutoffR`, `modSound`, `ImplodingProfile.modBg`
  (positivity `modSound_pos`, joint differentiability `differentiableAt_modSound`), with the exact
  error formula `ImplodingProfile.modBg_Cs_mul_EC` (BCGJVY, proof of Lemma A.1, p. 119)

    `C̄_s E_C = ⅓(1 − χ_{R_s})(∇·Ū)R_s^{−r+1} − (R_s^{−r+1} − C̄)Ū·∇χ_{R_s}`

  (the paper prints `C̄_s` for `C̄` in the last factor, a typo), and `modBg_EC_eq_zero`,
  `modBg_EU_eq_zero`: the errors vanish on `{|X| < R_s}`.

The identities are verified by expanding all derivatives into first-order jets (`jetCLM`) and
components, then `field_simp; ring`.
-/

open Real
open scoped RealInnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

/-- **Background profile** for the linearization: exponents `(c̄_x, c̄_v)` (with `c̄_f = 0`), the
stationary velocity `Ū`, the unmodified sound speed `C̄` (which enters `L_{U,s}` through (A.2b)),
and the (possibly time-dependent, modified) sound speed `C̄_s`. -/
structure Background where
  /-- `c̄_x = 1/r`. -/
  cx : ℝ
  /-- `c̄_v = 1/r − 1`. -/
  cv : ℝ
  /-- The profile velocity `Ū(X)`. -/
  Ub : R3 → R3
  /-- The unmodified profile sound speed `C̄(X)`. -/
  C : R3 → ℝ
  /-- The modified sound speed `C̄_s(X)` (2.14a). -/
  Cs : ℝ → R3 → ℝ

namespace Background

variable (bg : Background)

/-- `Ū` as a (stationary) time-dependent field. -/
def UbF : ℝ → R3 → R3 := fun _ ↦ bg.Ub

/-- `ρ̄_s = C̄_s³` (2.14b). -/
def rhoS (s : ℝ) (X : R3) : ℝ := bg.Cs s X ^ 3

/-- `P̄_s = κ⁻¹C̄_s⁵ = (3/5)C̄_s⁵` (2.14b). -/
def PS (s : ℝ) (X : R3) : ℝ := 3 / 5 * bg.Cs s X ^ 5

/-! ### Profile errors (2.18), (A.1) -/

/-- The relative error in the `C`-equation (2.18c):
`E_C = C̄_s⁻¹([∂ₛ + (c̄_x X + Ū)·∇]C̄_s + ⅓C̄_s(∇·Ū) − c̄_v C̄_s)`. -/
def EC (s : ℝ) (X : R3) : ℝ :=
  (bg.Cs s X)⁻¹ * (dS bg.Cs s X + fderiv ℝ (bg.Cs s) X (bg.cx • X + bg.Ub X) +
    1 / 3 * bg.Cs s X * div3 bg.Ub X - bg.cv * bg.Cs s X)

/-- The density error (A.1c): `E_ρ = C̄_s⁻³([∂ₛ + (c̄_x X + Ū)·∇]ρ̄_s + ρ̄_s(∇·Ū) − 3c̄_vρ̄_s)`, the
(scaled) residual of the continuity equation (2.6b) at the profile. -/
def Erho (s : ℝ) (X : R3) : ℝ :=
  (bg.Cs s X ^ 3)⁻¹ * resRho 0 bg.cx bg.cv bg.rhoS bg.UbF s X

/-- The velocity error (A.1c): `E_U = C̄_s⁻¹((c̄_x X + Ū)·∇Ū − c̄_vŪ + ρ̄_s⁻¹∇P̄_s)`, the (scaled)
residual of the momentum equation (2.6b) at the profile. -/
def EU (s : ℝ) (X : R3) : R3 :=
  (bg.Cs s X)⁻¹ • resVel bg.cx bg.cv bg.rhoS bg.UbF bg.PS s X

/-- The pressure error (A.1c):
`E_P = C̄_s⁻⁵([∂ₛ + (c̄_x X + Ū)·∇]P̄_s + κP̄_s(∇·Ū) − 5c̄_vP̄_s)`. -/
def EP (s : ℝ) (X : R3) : ℝ :=
  (bg.Cs s X ^ 5)⁻¹ * resPres 0 bg.cx bg.cv bg.UbF bg.PS s X

/-! ### The perturbation variables (3.8) -/

/-- `ρ̃ = ρ − ρ̄_s` (3.8a). -/
def pertRho (ρ : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : ℝ := ρ s X - bg.rhoS s X

/-- `Ũ = C̄_s⁻¹ρ(U − Ū)` (3.8a): the moment `∫ M₁^{1/2}F̃ (V − Ū)/C̄_s dV` of the Euler closure. -/
def pertU (ρ : ℝ → R3 → ℝ) (U : ℝ → R3 → R3) (s : ℝ) (X : R3) : R3 :=
  (bg.Cs s X)⁻¹ • (ρ s X • (U s X - bg.Ub X))

/-- `P̃ = C̄_s⁻²(P + ⅓ρ|U − Ū|² − P̄_s)` (3.8a): the moment `∫ M₁^{1/2}F̃ |V − Ū|²/(3C̄_s²) dV`. -/
def pertP (ρ : ℝ → R3 → ℝ) (U : ℝ → R3 → R3) (P : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : ℝ :=
  (bg.Cs s X ^ 2)⁻¹ * (P s X + 1 / 3 * ρ s X * ‖U s X - bg.Ub X‖ ^ 2 - bg.PS s X)

/-- `B̃ = ρ̃ − P̃` (3.8a). -/
def pertB (ρ : ℝ → R3 → ℝ) (U : ℝ → R3 → R3) (P : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : ℝ :=
  bg.pertRho ρ s X - bg.pertP ρ U P s X

/-! ### The linearized operator (3.9c) -/

/-- `L_{U,s}W̃` (3.9c). -/
def LU (Ut : ℝ → R3 → R3) (Pt Bt : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : R3 :=
  -fderiv ℝ (Ut s) X (bg.cx • X + bg.Ub X) - bg.Cs s X • gradient (Pt s) X +
    (3 * bg.cv - 2 / 3 * div3 bg.Ub X - bg.EC s X) • Ut s X - fderiv ℝ bg.Ub X (Ut s X) -
    (2 * Pt s X) • gradient (bg.Cs s) X +
    (3 * (bg.Cs s X)⁻¹ * bg.C X * (Pt s X + Bt s X)) • gradient bg.C X

/-- `L_{P,s}W̃` (3.9c). -/
def LP (Ut : ℝ → R3 → R3) (Pt : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : ℝ :=
  -fderiv ℝ (Pt s) X (bg.cx • X + bg.Ub X) - bg.Cs s X * div3 (Ut s) X +
    (3 * bg.cv - div3 bg.Ub X - 2 * bg.EC s X) * Pt s X -
    ⟪gradient (bg.Cs s) X + (2 / 3 : ℝ) • bg.EU s X, Ut s X⟫

/-- `L_{B,s}W̃` (3.9c). -/
def LB (Ut : ℝ → R3 → R3) (Pt Bt : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : ℝ :=
  -fderiv ℝ (Bt s) X (bg.cx • X + bg.Ub X) + (3 * bg.cv - div3 bg.Ub X) * Bt s X +
    2 * bg.EC s X * Pt s X + 2 / 3 * ⟪bg.EU s X, Ut s X⟫

/-! ### The nonlinear remainder (Euler closure of `I₁, I₂` (2.22c)) -/

/-- The total density `ρ = ρ̄_s + ρ̃ = C̄_s³ + P̃ + B̃`. -/
def rhoTot (Pt Bt : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : ℝ := bg.Cs s X ^ 3 + Pt s X + Bt s X

/-- The stress moment `S = ∫ M₁^{1/2}F̃_m V̊⊗V̊ dV = ρ⁻¹(Ũ⊗Ũ − ⅓|Ũ|² Id)` of the Euler closure,
as the map `v ↦ Sv`. -/
def stress (Ut : ℝ → R3 → R3) (Pt Bt : ℝ → R3 → ℝ) (s : ℝ) (X : R3) (v : R3) : R3 :=
  (bg.rhoTot Pt Bt s X)⁻¹ • (⟪Ut s X, v⟫ • Ut s X - (1 / 3 * ‖Ut s X‖ ^ 2) • v)

/-- The heat-flux moment `q = ∫ M₁^{1/2}F̃_m |V̊|²V̊ dV = Ũ((2P̃ − 3B̃)/ρ − ⅔|Ũ|²/ρ²)` of the
Euler closure. -/
def heat (Ut : ℝ → R3 → R3) (Pt Bt : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : R3 :=
  ((2 * Pt s X - 3 * Bt s X) * (bg.rhoTot Pt Bt s X)⁻¹ -
    2 / 3 * ‖Ut s X‖ ^ 2 * (bg.rhoTot Pt Bt s X ^ 2)⁻¹) • Ut s X

/-- The nonlinear remainder `N_U = I₁ = ∇·(C̄_s S) + S∇C̄_s` of the `Ũ`-equation. -/
def NU (Ut : ℝ → R3 → R3) (Pt Bt : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : R3 :=
  ∑ j, fderiv ℝ (fun Y ↦ bg.Cs s Y • bg.stress Ut Pt Bt s Y (e3 j)) X (e3 j) +
    bg.stress Ut Pt Bt s X (gradient (bg.Cs s) X)

/-- The nonlinear remainder `N_P = I₂ = ⅓(∇·(C̄_s q) + 2S:∇Ū + 2q·∇C̄_s)` of the `P̃`-equation. -/
def NP (Ut : ℝ → R3 → R3) (Pt Bt : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : ℝ :=
  1 / 3 * (div3 (fun Y ↦ bg.Cs s Y • bg.heat Ut Pt Bt s Y) X +
    2 * ∑ j, ⟪bg.stress Ut Pt Bt s X (e3 j), fderiv ℝ bg.Ub X (e3 j)⟫ +
    2 * ⟪bg.heat Ut Pt Bt s X, gradient (bg.Cs s) X⟫)

/-! ### Moments of the Euler residual -/

/-- The `1`-moment of the residual of (2.6b): the continuity residual. -/
def projRho (ρ : ℝ → R3 → ℝ) (U : ℝ → R3 → R3) (s : ℝ) (X : R3) : ℝ :=
  resRho 0 bg.cx bg.cv ρ U s X

/-- The `(V − Ū)/C̄_s`-moment of the residual of (2.6b) (conservative momentum residual minus
`Ū` times the continuity residual, divided by `C̄_s`). -/
def projU (ρ : ℝ → R3 → ℝ) (U : ℝ → R3 → R3) (P : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : R3 :=
  (bg.Cs s X)⁻¹ • (resRho 0 bg.cx bg.cv ρ U s X • (U s X - bg.Ub X) +
    ρ s X • resVel bg.cx bg.cv ρ U P s X)

/-- The `|V − Ū|²/(3C̄_s²)`-moment of the residual of (2.6b). -/
def projP (ρ : ℝ → R3 → ℝ) (U : ℝ → R3 → R3) (P : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : ℝ :=
  (bg.Cs s X ^ 2)⁻¹ * (resPres 0 bg.cx bg.cv U P s X +
    1 / 3 * ‖U s X - bg.Ub X‖ ^ 2 * resRho 0 bg.cx bg.cv ρ U s X +
    2 / 3 * ρ s X * ⟪U s X - bg.Ub X, resVel bg.cx bg.cv ρ U P s X⟫)

/-- The `B̃`-moment: `projRho − projP`. -/
def projB (ρ : ℝ → R3 → ℝ) (U : ℝ → R3 → R3) (P : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : ℝ :=
  bg.projRho ρ U s X - bg.projP ρ U P s X

/-! ### Proofs of the decomposition -/

/-- `ρ̄_s + ρ̃ = ρ`: the total density recovered from `(P̃, B̃)`. -/
theorem rhoTot_pert (ρ : ℝ → R3 → ℝ) (U : ℝ → R3 → R3) (P : ℝ → R3 → ℝ) :
    bg.rhoTot (bg.pertP ρ U P) (bg.pertB ρ U P) = ρ := by
  funext s X
  simp only [rhoTot, pertB, pertRho, rhoS]
  ring

/-- `∂ₛŪ = 0`. -/
theorem dS_UbF (s : ℝ) (X : R3) : dS bg.UbF s X = 0 := by
  simp [dS, UbF]

/-- `∇P̄_s = 3C̄_s⁴∇C̄_s`. -/
theorem gradient_PS {s : ℝ} {X : R3} (hC : DifferentiableAt ℝ (bg.Cs s) X) :
    gradient (bg.PS s) X = (3 * bg.Cs s X ^ 4) • gradient (bg.Cs s) X := by
  apply gradient_eq_smul_of_fderiv
  have h := (hC.hasFDerivAt.pow 5).const_mul (3 / 5 : ℝ)
  rw [show bg.PS s = fun Y ↦ 3 / 5 * bg.Cs s Y ^ 5 from rfl, h.fderiv, smul_smul]
  congr 1
  simp
  ring

/-- (A.1c): `E_U = C̄_s⁻¹((c̄_x X + Ū)·∇Ū − c̄_vŪ + 3C̄_s∇C̄_s)`. -/
theorem EU_eq {s : ℝ} {X : R3} (hC : DifferentiableAt ℝ (bg.Cs s) X) (hC0 : bg.Cs s X ≠ 0) :
    bg.EU s X = (bg.Cs s X)⁻¹ • (fderiv ℝ bg.Ub X (bg.cx • X + bg.Ub X) - bg.cv • bg.Ub X +
      (3 * bg.Cs s X) • gradient (bg.Cs s) X) := by
  rw [EU, resVel, dS_UbF, gradient_PS bg hC, smul_smul]
  simp only [UbF, transport, rhoS, zero_add]
  congr 1
  rw [sub_add_eq_add_sub]
  congr 2
  congr 1
  field_simp

section decompU

/-! `decomp_U_aux` is proved one coordinate at a time, so that each coordinate's large
rational-function identity gets its own heartbeat budget. As a single proof it measured
330,488 heartbeats; split, the coordinates measure 125,598, 119,151 and 119,114, and
`decomp_U_aux` itself 3,050 (`#count_heartbeats`, Lean/Mathlib v4.36). -/

variable {ρ P : ℝ → R3 → ℝ} {U : ℝ → R3 → R3} {s : ℝ} {X : R3}
    {rS cS pS : ℝ} {rX cX pX : Fin 3 → ℝ} {US : R3} {UX : Fin 3 → R3}
    (hρ : HasFDerivAt (fun p : ℝ × R3 ↦ ρ p.1 p.2) (jetCLM rS rX) (s, X))
    (hU : HasFDerivAt (fun p : ℝ × R3 ↦ U p.1 p.2) (jetCLM US UX) (s, X))
    (hP : HasFDerivAt (fun p : ℝ × R3 ↦ P p.1 p.2) (jetCLM pS pX) (s, X))
    (hC : HasFDerivAt (fun p : ℝ × R3 ↦ bg.Cs p.1 p.2) (jetCLM cS cX) (s, X))
    (hUb : HasFDerivAt bg.Ub (fderiv ℝ bg.Ub X) X)
    (hρ0 : ρ s X ≠ 0) (hC0 : bg.Cs s X ≠ 0)
    (hvel : fderiv ℝ bg.Ub X (bg.cx • X + bg.Ub X) + (3 * bg.C X) • gradient bg.C X =
      bg.cv • bg.Ub X)
include hρ hU hP hC hUb hρ0 hC0 hvel

set_option hygiene false in
/-- The proof of one coordinate of `decomp_U_aux`. -/
local macro "decomp_U_coord_tac" : tactic => `(tactic| (
    have hUb2 : HasFDerivAt (fun p : ℝ × R3 ↦ bg.Ub p.2)
        ((fderiv ℝ bg.Ub X).comp (ContinuousLinearMap.snd ℝ ℝ R3)) (s, X) :=
      hUb.comp (s, X) (hasFDerivAt_snd)
    have hUt := (HasFDerivAt.inv_real hC hC0).fun_smul (hρ.fun_smul (hU.sub hUb2))
    have hPt := (HasFDerivAt.inv_real (hC.pow 2) (pow_ne_zero 2 hC0)).fun_mul
      ((hP.add ((hρ.const_mul (1/3 : ℝ)).fun_mul (hU.sub hUb2).norm_sq)).sub
        ((hC.pow 5).const_mul (3/5 : ℝ)))
    have hPS := (hC.pow 5).const_mul (3/5 : ℝ)
    have hρs := hasFDerivAt_of_joint hρ
    have hCs := hasFDerivAt_of_joint hC
    have hUts := hasFDerivAt_of_joint (f := bg.pertU ρ U) hUt
    have hS : ∀ j, HasFDerivAt
        (fun Y ↦ bg.Cs s Y • bg.stress (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s Y (e3 j))
        _ X := fun j ↦ by
      simp only [stress, rhoTot_pert]
      exact hCs.fun_smul ((HasFDerivAt.inv_real hρs hρ0).fun_smul
        (((HasFDerivAt.inner ℝ hUts (hasFDerivAt_const (e3 j) X)).fun_smul hUts).sub
          ((hUts.norm_sq.const_mul (1/3 : ℝ)).smul_const (e3 j))))
    have hSd := fun j ↦ (hS j).fderiv
    have hCX : DifferentiableAt ℝ (bg.Cs s) X := hCs.differentiableAt
    have hC3 : (3 * (bg.Cs s X)⁻¹ * bg.C X *
        (bg.pertP ρ U P s X + bg.pertB ρ U P s X)) • gradient bg.C X =
        ((bg.Cs s X)⁻¹ * (bg.pertP ρ U P s X + bg.pertB ρ U P s X)) •
          (bg.cv • bg.Ub X - fderiv ℝ bg.Ub X (bg.cx • X + bg.Ub X)) := by
      rw [← hvel, add_sub_cancel_left, smul_smul]
      congr 1
      ring
    rw [NU, LU, hC3, bg.EU_eq hCX hC0]
    simp only [hSd]
    obtain ⟨BX, hBX⟩ : ∃ BX, fderiv ℝ bg.Ub X = jet3 BX := ⟨_, eq_jet3 _⟩
    simp [projU, resRho, resVel, transport, stress, rhoTot_pert, EC,
      dS_of_joint (f := bg.pertU ρ U) hUt, dS_of_joint hρ, dS_of_joint hU, dS_of_joint hC,
      fderiv_of_joint (f := bg.pertU ρ U) hUt, fderiv_of_joint (f := bg.pertP ρ U P) hPt,
      fderiv_of_joint hρ, fderiv_of_joint hU, fderiv_of_joint hC, fderiv_of_joint hP, div3,
      gradient_apply_e3, hBX, Fin.sum_univ_three, PiLp.single_apply, PiLp.inner_apply,
      EuclideanSpace.real_norm_sq_eq, pertU, pertP, pertB, pertRho, rhoS, PS]
    field_simp
    ring))

/-- The first component of the decomposition of the projected velocity equation. -/
private theorem decomp_U_coord0 :
    (bg.projU ρ U P s X).ofLp 0 = (dS (bg.pertU ρ U) s X -
      bg.LU (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X + (bg.Cs s X ^ 3) • bg.EU s X +
      bg.NU (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X).ofLp 0 := by
  decomp_U_coord_tac

/-- The second component of the decomposition of the projected velocity equation. -/
private theorem decomp_U_coord1 :
    (bg.projU ρ U P s X).ofLp 1 = (dS (bg.pertU ρ U) s X -
      bg.LU (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X + (bg.Cs s X ^ 3) • bg.EU s X +
      bg.NU (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X).ofLp 1 := by
  decomp_U_coord_tac

/-- The third component of the decomposition of the projected velocity equation. -/
private theorem decomp_U_coord2 :
    (bg.projU ρ U P s X).ofLp 2 = (dS (bg.pertU ρ U) s X -
      bg.LU (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X + (bg.Cs s X ^ 3) • bg.EU s X +
      bg.NU (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X).ofLp 2 := by
  decomp_U_coord_tac

/-- The `Ũ`-identity, with the derivatives of `ρ, U, P, C̄_s` given as jets. -/
private theorem decomp_U_aux :
    bg.projU ρ U P s X = dS (bg.pertU ρ U) s X -
      bg.LU (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X +
      (bg.Cs s X ^ 3) • bg.EU s X + bg.NU (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X := by
  ext i
  fin_cases i
  exacts [decomp_U_coord0 bg hρ hU hP hC hUb hρ0 hC0 hvel,
    decomp_U_coord1 bg hρ hU hP hC hUb hρ0 hC0 hvel,
    decomp_U_coord2 bg hρ hU hP hC hUb hρ0 hC0 hvel]

end decompU

set_option maxHeartbeats 770000 in
-- measured: 640807 heartbeats (`#count_heartbeats`, Lean/Mathlib v4.36)
/-- The `P̃`- and `B̃`-identities, with jets. -/
private theorem decomp_PB_aux {ρ P : ℝ → R3 → ℝ} {U : ℝ → R3 → R3} {s : ℝ} {X : R3}
    {rS cS pS : ℝ} {rX cX pX : Fin 3 → ℝ} {US : R3} {UX : Fin 3 → R3}
    (hρ : HasFDerivAt (fun p : ℝ × R3 ↦ ρ p.1 p.2) (jetCLM rS rX) (s, X))
    (hU : HasFDerivAt (fun p : ℝ × R3 ↦ U p.1 p.2) (jetCLM US UX) (s, X))
    (hP : HasFDerivAt (fun p : ℝ × R3 ↦ P p.1 p.2) (jetCLM pS pX) (s, X))
    (hC : HasFDerivAt (fun p : ℝ × R3 ↦ bg.Cs p.1 p.2) (jetCLM cS cX) (s, X))
    (hUb : HasFDerivAt bg.Ub (fderiv ℝ bg.Ub X) X)
    (hρ0 : ρ s X ≠ 0) (hC0 : bg.Cs s X ≠ 0) :
    bg.projP ρ U P s X = dS (bg.pertP ρ U P) s X -
      bg.LP (bg.pertU ρ U) (bg.pertP ρ U P) s X +
      bg.Cs s X ^ 3 * bg.EP s X + bg.NP (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X ∧
    bg.projB ρ U P s X = dS (bg.pertB ρ U P) s X -
      bg.LB (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X -
      bg.NP (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X := by
  have hUb2 : HasFDerivAt (fun p : ℝ × R3 ↦ bg.Ub p.2)
      ((fderiv ℝ bg.Ub X).comp (ContinuousLinearMap.snd ℝ ℝ R3)) (s, X) :=
    hUb.comp (s, X) (hasFDerivAt_snd)
  have hUt := (HasFDerivAt.inv_real hC hC0).fun_smul (hρ.fun_smul (hU.sub hUb2))
  have hPt := (HasFDerivAt.inv_real (hC.pow 2) (pow_ne_zero 2 hC0)).fun_mul
    ((hP.add ((hρ.const_mul (1/3 : ℝ)).fun_mul (hU.sub hUb2).norm_sq)).sub
      ((hC.pow 5).const_mul (3/5 : ℝ)))
  have hBt := (hρ.sub (hC.pow 3)).sub hPt
  have hPS := (hC.pow 5).const_mul (3/5 : ℝ)
  have hrS := hC.pow 3
  have hρs := hasFDerivAt_of_joint hρ
  have hCs := hasFDerivAt_of_joint hC
  have hUts := hasFDerivAt_of_joint (f := bg.pertU ρ U) hUt
  have hPts := hasFDerivAt_of_joint (f := bg.pertP ρ U P) hPt
  have hBts := hasFDerivAt_of_joint (f := bg.pertB ρ U P) hBt
  have hH : ∀ _ : Unit, HasFDerivAt
      (fun Y ↦ bg.Cs s Y • bg.heat (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s Y)
      _ X := fun _ ↦ by
    simp only [heat, rhoTot_pert]
    exact hCs.fun_smul (((((hPts.const_mul 2).sub (hBts.const_mul 3)).fun_mul
      (HasFDerivAt.inv_real hρs hρ0)).sub ((hUts.norm_sq.const_mul (2 / 3 : ℝ)).fun_mul
        (HasFDerivAt.inv_real (hρs.pow 2) (pow_ne_zero 2 hρ0)))).fun_smul hUts)
  have hCX : DifferentiableAt ℝ (bg.Cs s) X := hCs.differentiableAt
  obtain ⟨BX, hBX⟩ : ∃ BX, fderiv ℝ bg.Ub X = jet3 BX := ⟨_, eq_jet3 _⟩
  rw [NP, div3, (hH ()).fderiv, LP, LB, bg.EU_eq hCX hC0]
  constructor
  · simp [projP, resRho, resVel, resPres, transport, stress, heat, rhoTot_pert, EC, EP, UbF,
      dS_of_joint (f := bg.pertP ρ U P) hPt, dS_of_joint hρ, dS_of_joint hU, dS_of_joint hC,
      dS_of_joint hP, dS_of_joint (f := bg.PS) hPS,
      fderiv_of_joint (f := bg.pertU ρ U) hUt, fderiv_of_joint (f := bg.pertP ρ U P) hPt,
      fderiv_of_joint hρ, fderiv_of_joint hU, fderiv_of_joint hC, fderiv_of_joint hP,
      fderiv_of_joint (f := bg.PS) hPS, div3,
      gradient_apply_e3, hBX, Fin.sum_univ_three, PiLp.single_apply, PiLp.inner_apply,
      EuclideanSpace.real_norm_sq_eq, pertU, pertP, pertB, pertRho, rhoS, PS]
    field_simp
    ring
  · simp [projB, projRho, projP, resRho, resVel, resPres, transport, stress, heat, rhoTot_pert,
      EC,
      dS_of_joint (f := bg.pertB ρ U P) hBt, dS_of_joint hρ, dS_of_joint hU, dS_of_joint hC,
      dS_of_joint hP, fderiv_of_joint (f := bg.pertB ρ U P) hBt,
      fderiv_of_joint hρ, fderiv_of_joint hU, fderiv_of_joint hC, fderiv_of_joint hP, div3,
      gradient_apply_e3, hBX, Fin.sum_univ_three, PiLp.single_apply, PiLp.inner_apply,
      EuclideanSpace.real_norm_sq_eq, pertU, pertP, pertB, pertRho, rhoS, PS]
    field_simp
    ring

/-- The `ρ̃`-identity, with jets. -/
private theorem decomp_rho_aux {ρ : ℝ → R3 → ℝ} {U : ℝ → R3 → R3} {s : ℝ} {X : R3}
    {rS cS : ℝ} {rX cX : Fin 3 → ℝ} {US : R3} {UX : Fin 3 → R3}
    (hρ : HasFDerivAt (fun p : ℝ × R3 ↦ ρ p.1 p.2) (jetCLM rS rX) (s, X))
    (hU : HasFDerivAt (fun p : ℝ × R3 ↦ U p.1 p.2) (jetCLM US UX) (s, X))
    (hC : HasFDerivAt (fun p : ℝ × R3 ↦ bg.Cs p.1 p.2) (jetCLM cS cX) (s, X))
    (hUb : HasFDerivAt bg.Ub (fderiv ℝ bg.Ub X) X) (hC0 : bg.Cs s X ≠ 0) :
    bg.projRho ρ U s X = dS (bg.pertRho ρ) s X + fderiv ℝ (bg.pertRho ρ s) X (bg.cx • X + bg.Ub X) +
      div3 (fun Y ↦ bg.Cs s Y • bg.pertU ρ U s Y) X -
      (3 * bg.cv - div3 bg.Ub X) * bg.pertRho ρ s X + bg.Cs s X ^ 3 * bg.Erho s X := by
  have hUb2 : HasFDerivAt (fun p : ℝ × R3 ↦ bg.Ub p.2)
      ((fderiv ℝ bg.Ub X).comp (ContinuousLinearMap.snd ℝ ℝ R3)) (s, X) :=
    hUb.comp (s, X) (hasFDerivAt_snd)
  have hUt := (HasFDerivAt.inv_real hC hC0).fun_smul (hρ.fun_smul (hU.sub hUb2))
  have hrt := hρ.sub (hC.pow 3)
  have hrS := hC.pow 3
  have hCs := hasFDerivAt_of_joint hC
  have hUts := hasFDerivAt_of_joint (f := bg.pertU ρ U) hUt
  have hF : ∀ _ : Unit, HasFDerivAt (fun Y ↦ bg.Cs s Y • bg.pertU ρ U s Y)
      (_ : R3 →L[ℝ] R3) X :=
    fun _ ↦ hCs.fun_smul hUts
  obtain ⟨BX, hBX⟩ : ∃ BX, fderiv ℝ bg.Ub X = jet3 BX := ⟨_, eq_jet3 _⟩
  rw [div3, (hF ()).fderiv]
  simp [projRho, resRho, transport, Erho, UbF,
    dS_of_joint (f := bg.pertRho ρ) hrt, dS_of_joint hρ, dS_of_joint (f := bg.rhoS) hrS,
    fderiv_of_joint (f := bg.pertRho ρ) hrt, fderiv_of_joint (f := bg.rhoS) hrS,
    fderiv_of_joint hρ, fderiv_of_joint hU, div3, hBX, Fin.sum_univ_three, PiLp.single_apply,
    pertU, pertRho, rhoS]
  field_simp
  ring

section Decomposition

variable {ρ P : ℝ → R3 → ℝ} {U : ℝ → R3 → R3} {s : ℝ} {X : R3}

/-- **The `ρ̃`-equation (3.9a)**: the continuity residual of (2.6b) at `(ρ, U, P)` equals
`∂ₛρ̃ + (c̄_x X + Ū)·∇ρ̃ + ∇·(C̄_sŨ) − (3c̄_v − ∇·Ū)ρ̃ + C̄_s³E_ρ` (exactly linear). -/
theorem euler_decomposition_rho
    (hρ : DifferentiableAt ℝ (fun p : ℝ × R3 ↦ ρ p.1 p.2) (s, X))
    (hU : DifferentiableAt ℝ (fun p : ℝ × R3 ↦ U p.1 p.2) (s, X))
    (hC : DifferentiableAt ℝ (fun p : ℝ × R3 ↦ bg.Cs p.1 p.2) (s, X))
    (hUb : DifferentiableAt ℝ bg.Ub X) (hC0 : bg.Cs s X ≠ 0) :
    bg.projRho ρ U s X = dS (bg.pertRho ρ) s X + fderiv ℝ (bg.pertRho ρ s) X (bg.cx • X + bg.Ub X) +
      div3 (fun Y ↦ bg.Cs s Y • bg.pertU ρ U s Y) X -
      (3 * bg.cv - div3 bg.Ub X) * bg.pertRho ρ s X + bg.Cs s X ^ 3 * bg.Erho s X := by
  obtain ⟨_, _, hρ'⟩ := exists_jet hρ
  obtain ⟨_, _, hU'⟩ := exists_jet hU
  obtain ⟨_, _, hC'⟩ := exists_jet hC
  exact bg.decomp_rho_aux hρ' hU' hC' hUb.hasFDerivAt hC0

/-- **The `Ũ`-equation (3.9b)–(3.9c), decomposition identity**: the `(V − Ū)/C̄_s`-moment of the
residual of (2.6b) at `(ρ, U, P)` equals `∂ₛŨ − L_{U,s}W̃ + C̄_s³E_U + N_U(W̃)`. The profile
`(Ū, C̄)` is assumed to solve the momentum equation of (2.9) at `X` (used through (A.2b)). -/
theorem euler_decomposition_U
    (hρ : DifferentiableAt ℝ (fun p : ℝ × R3 ↦ ρ p.1 p.2) (s, X))
    (hU : DifferentiableAt ℝ (fun p : ℝ × R3 ↦ U p.1 p.2) (s, X))
    (hP : DifferentiableAt ℝ (fun p : ℝ × R3 ↦ P p.1 p.2) (s, X))
    (hC : DifferentiableAt ℝ (fun p : ℝ × R3 ↦ bg.Cs p.1 p.2) (s, X))
    (hUb : DifferentiableAt ℝ bg.Ub X) (hρ0 : ρ s X ≠ 0) (hC0 : bg.Cs s X ≠ 0)
    (hvel : fderiv ℝ bg.Ub X (bg.cx • X + bg.Ub X) + (3 * bg.C X) • gradient bg.C X =
      bg.cv • bg.Ub X) :
    bg.projU ρ U P s X = dS (bg.pertU ρ U) s X -
      bg.LU (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X +
      (bg.Cs s X ^ 3) • bg.EU s X + bg.NU (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X := by
  obtain ⟨_, _, hρ'⟩ := exists_jet hρ
  obtain ⟨_, _, hU'⟩ := exists_jet hU
  obtain ⟨_, _, hP'⟩ := exists_jet hP
  obtain ⟨_, _, hC'⟩ := exists_jet hC
  exact bg.decomp_U_aux hρ' hU' hP' hC' hUb.hasFDerivAt hρ0 hC0 hvel

/-- **The `P̃`-equation (3.9b)–(3.9c), decomposition identity**: the `|V − Ū|²/(3C̄_s²)`-moment of
the residual of (2.6b) at `(ρ, U, P)` equals `∂ₛP̃ − L_{P,s}W̃ + C̄_s³E_P + N_P(W̃)`. -/
theorem euler_decomposition_P
    (hρ : DifferentiableAt ℝ (fun p : ℝ × R3 ↦ ρ p.1 p.2) (s, X))
    (hU : DifferentiableAt ℝ (fun p : ℝ × R3 ↦ U p.1 p.2) (s, X))
    (hP : DifferentiableAt ℝ (fun p : ℝ × R3 ↦ P p.1 p.2) (s, X))
    (hC : DifferentiableAt ℝ (fun p : ℝ × R3 ↦ bg.Cs p.1 p.2) (s, X))
    (hUb : DifferentiableAt ℝ bg.Ub X) (hρ0 : ρ s X ≠ 0) (hC0 : bg.Cs s X ≠ 0) :
    bg.projP ρ U P s X = dS (bg.pertP ρ U P) s X -
      bg.LP (bg.pertU ρ U) (bg.pertP ρ U P) s X +
      bg.Cs s X ^ 3 * bg.EP s X + bg.NP (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X := by
  obtain ⟨_, _, hρ'⟩ := exists_jet hρ
  obtain ⟨_, _, hU'⟩ := exists_jet hU
  obtain ⟨_, _, hP'⟩ := exists_jet hP
  obtain ⟨_, _, hC'⟩ := exists_jet hC
  exact (bg.decomp_PB_aux hρ' hU' hP' hC' hUb.hasFDerivAt hρ0 hC0).1

/-- **The `B̃`-equation (3.9b)–(3.9c), decomposition identity**: the difference of the `1`- and
`|V − Ū|²/(3C̄_s²)`-moments of the residual of (2.6b) equals `∂ₛB̃ − L_{B,s}W̃ − N_P(W̃)` (the
profile errors cancel since `E_ρ = E_P`, (A.3)). -/
theorem euler_decomposition_B
    (hρ : DifferentiableAt ℝ (fun p : ℝ × R3 ↦ ρ p.1 p.2) (s, X))
    (hU : DifferentiableAt ℝ (fun p : ℝ × R3 ↦ U p.1 p.2) (s, X))
    (hP : DifferentiableAt ℝ (fun p : ℝ × R3 ↦ P p.1 p.2) (s, X))
    (hC : DifferentiableAt ℝ (fun p : ℝ × R3 ↦ bg.Cs p.1 p.2) (s, X))
    (hUb : DifferentiableAt ℝ bg.Ub X) (hρ0 : ρ s X ≠ 0) (hC0 : bg.Cs s X ≠ 0) :
    bg.projB ρ U P s X = dS (bg.pertB ρ U P) s X -
      bg.LB (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X -
      bg.NP (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X := by
  obtain ⟨_, _, hρ'⟩ := exists_jet hρ
  obtain ⟨_, _, hU'⟩ := exists_jet hU
  obtain ⟨_, _, hP'⟩ := exists_jet hP
  obtain ⟨_, _, hC'⟩ := exists_jet hC
  exact (bg.decomp_PB_aux hρ' hU' hP' hC' hUb.hasFDerivAt hρ0 hC0).2

/-- The moments of the residual vanish iff the residual does (`ρ ≠ 0`, `C̄_s ≠ 0`). -/
theorem isSelfSimilarEulerAt_iff_proj (hρ0 : ρ s X ≠ 0) (hC0 : bg.Cs s X ≠ 0) :
    IsSelfSimilarEulerAt 0 bg.cx bg.cv ρ U P s X ↔
      bg.projU ρ U P s X = 0 ∧ bg.projP ρ U P s X = 0 ∧ bg.projB ρ U P s X = 0 := by
  unfold IsSelfSimilarEulerAt
  constructor
  · rintro ⟨h1, h2, h3⟩
    simp [projU, projP, projB, projRho, h1, h2, h3]
  · rintro ⟨h1, h2, h3⟩
    have hr : resRho 0 bg.cx bg.cv ρ U s X = 0 := by
      have : bg.projRho ρ U s X = 0 := by
        rw [projB, h2, sub_zero] at h3
        exact h3
      exact this
    have hv : resVel bg.cx bg.cv ρ U P s X = 0 := by
      rw [projU, hr, zero_smul, zero_add, smul_smul] at h1
      exact (smul_eq_zero.1 h1).resolve_left (mul_ne_zero (inv_ne_zero hC0) hρ0)
    refine ⟨hr, hv, ?_⟩
    rw [projP, hr, hv, inner_zero_right] at h2
    simpa [hC0] using h2

/-- **The perturbation system (3.11)**: the self-similar Euler system (2.6b) (with `c̄_f = 0`)
holds at `(s, X)` iff the perturbation variables `W̃ = (Ũ, P̃, B̃)` (3.8) satisfy

  `∂ₛŨ = L_{U,s}W̃ − N_U(W̃) − C̄_s³E_U`,  `∂ₛP̃ = L_{P,s}W̃ − N_P(W̃) − C̄_s³E_P`,
  `∂ₛB̃ = L_{B,s}W̃ + N_P(W̃)`,

i.e. (3.9b) with the micro-moments `I₁, I₂` given by the Euler closure. -/
theorem isSelfSimilarEulerAt_iff_pert
    (hρ : DifferentiableAt ℝ (fun p : ℝ × R3 ↦ ρ p.1 p.2) (s, X))
    (hU : DifferentiableAt ℝ (fun p : ℝ × R3 ↦ U p.1 p.2) (s, X))
    (hP : DifferentiableAt ℝ (fun p : ℝ × R3 ↦ P p.1 p.2) (s, X))
    (hC : DifferentiableAt ℝ (fun p : ℝ × R3 ↦ bg.Cs p.1 p.2) (s, X))
    (hUb : DifferentiableAt ℝ bg.Ub X) (hρ0 : ρ s X ≠ 0) (hC0 : bg.Cs s X ≠ 0)
    (hvel : fderiv ℝ bg.Ub X (bg.cx • X + bg.Ub X) + (3 * bg.C X) • gradient bg.C X =
      bg.cv • bg.Ub X) :
    IsSelfSimilarEulerAt 0 bg.cx bg.cv ρ U P s X ↔
      dS (bg.pertU ρ U) s X = bg.LU (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X -
          bg.NU (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X -
          (bg.Cs s X ^ 3) • bg.EU s X ∧
        dS (bg.pertP ρ U P) s X = bg.LP (bg.pertU ρ U) (bg.pertP ρ U P) s X -
          bg.NP (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X -
          bg.Cs s X ^ 3 * bg.EP s X ∧
        dS (bg.pertB ρ U P) s X = bg.LB (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X +
          bg.NP (bg.pertU ρ U) (bg.pertP ρ U P) (bg.pertB ρ U P) s X := by
  rw [bg.isSelfSimilarEulerAt_iff_proj hρ0 hC0,
    bg.euler_decomposition_U hρ hU hP hC hUb hρ0 hC0 hvel,
    bg.euler_decomposition_P hρ hU hP hC hUb hρ0 hC0,
    bg.euler_decomposition_B hρ hU hP hC hUb hρ0 hC0]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [← sub_eq_zero (b := _ - _ - _)]
    constructor <;> intro h <;> rw [← h] <;> abel
  · rw [← sub_eq_zero (b := _ - _ - _)]
    constructor <;> intro h <;> rw [← h] <;> ring
  · rw [← sub_eq_zero (b := _ + _)]
    constructor <;> intro h <;> rw [← h] <;> ring

end Decomposition

/-! ### The profile errors (A.1c), (A.2b), (A.3) -/

section Errors

variable {s : ℝ} {X : R3}

/-- **(A.1c)/(A.3)**: `E_ρ = 3E_C`. -/
theorem Erho_eq (hCt : DifferentiableAt ℝ (fun τ ↦ bg.Cs τ X) s)
    (hCx : DifferentiableAt ℝ (bg.Cs s) X) (hC0 : bg.Cs s X ≠ 0) :
    bg.Erho s X = 3 * bg.EC s X := by
  have e1 : dS bg.rhoS s X = 3 * bg.Cs s X ^ 2 * dS bg.Cs s X := by
    refine (hCt.hasDerivAt.pow 3).deriv.trans ?_
    simp only [dS]
    norm_num
  have e2 : fderiv ℝ (bg.rhoS s) X = (3 * bg.Cs s X ^ 2) • fderiv ℝ (bg.Cs s) X := by
    rw [show bg.rhoS s = fun Y ↦ bg.Cs s Y ^ 3 from rfl, (hCx.hasFDerivAt.pow 3).fderiv]
    norm_num
  rw [Erho, EC, resRho, e1, e2]
  simp only [UbF, transport, rhoS, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- **(A.1c)/(A.3)**: `E_P = 3E_C`. -/
theorem EP_eq (hCt : DifferentiableAt ℝ (fun τ ↦ bg.Cs τ X) s)
    (hCx : DifferentiableAt ℝ (bg.Cs s) X) (hC0 : bg.Cs s X ≠ 0) :
    bg.EP s X = 3 * bg.EC s X := by
  have e1 : dS bg.PS s X = 3 * bg.Cs s X ^ 4 * dS bg.Cs s X := by
    refine ((hCt.hasDerivAt.pow 5).const_mul (3 / 5 : ℝ)).deriv.trans ?_
    simp only [dS]
    norm_num
    ring
  have e2 : fderiv ℝ (bg.PS s) X = (3 * bg.Cs s X ^ 4) • fderiv ℝ (bg.Cs s) X := by
    rw [show bg.PS s = fun Y ↦ 3 / 5 * bg.Cs s Y ^ 5 from rfl,
      ((hCx.hasFDerivAt.pow 5).const_mul _).fderiv, smul_smul]
    norm_num
    ring_nf
  rw [EP, EC, resPres, e1, e2]
  simp only [UbF, transport, PS, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- **(A.2b)**: if `(Ū, C̄)` solves the momentum equation of (2.9) at `X`, then
`E_U = C̄_s⁻¹(3C̄_s∇C̄_s − 3C̄∇C̄) = (3/2)C̄_s⁻¹∇(C̄_s² − C̄²)`. -/
theorem EU_eq_of_vel (hCx : DifferentiableAt ℝ (bg.Cs s) X) (hC0 : bg.Cs s X ≠ 0)
    (hvel : fderiv ℝ bg.Ub X (bg.cx • X + bg.Ub X) + (3 * bg.C X) • gradient bg.C X =
      bg.cv • bg.Ub X) :
    bg.EU s X = (bg.Cs s X)⁻¹ •
      ((3 * bg.Cs s X) • gradient (bg.Cs s) X - (3 * bg.C X) • gradient bg.C X) := by
  rw [bg.EU_eq hCx hC0, ← hvel]
  congr 1
  abel

end Errors

end Background

/-! ### The modified profile (2.13)–(2.14) -/

/-- The cut-off radius `R_s = R₀ e^{c̄_x s}` (2.13). -/
def Rs (R0 cx s : ℝ) : ℝ := R0 * Real.exp (cx * s)

/-- The rescaled cutoff `χ_R(X) = χ(X/R)`. -/
def cutoffR (χ : R3 → ℝ) (R : ℝ) (X : R3) : ℝ := χ (R⁻¹ • X)

/-- The modified sound speed (2.14a): `C̄_s = C̄ χ_{R_s} + R_s^{−r+1}(1 − χ_{R_s})`. -/
def modSound (P : ImplodingProfile) (χ : R3 → ℝ) (R0 s : ℝ) (X : R3) : ℝ :=
  soundField P.C X * cutoffR χ (Rs R0 P.cx s) X +
    Rs R0 P.cx s ^ (-P.r + 1) * (1 - cutoffR χ (Rs R0 P.cx s) X)

/-- The modified imploding profile `(Ū, C̄_s)` with `(c̄_x, c̄_v) = (1/r, 1/r − 1)` (2.12b),
(2.14). -/
def ImplodingProfile.modBg (P : ImplodingProfile) (χ : R3 → ℝ) (R0 : ℝ) : Background where
  cx := P.cx
  cv := P.cv
  Ub := velField P.U
  C := soundField P.C
  Cs := modSound P χ R0

/-! ### The modified profile: calculus and the exact errors -/

/-- `R_s > 0`. -/
theorem Rs_pos {R0 : ℝ} (hR0 : 0 < R0) (cx s : ℝ) : 0 < Rs R0 cx s :=
  mul_pos hR0 (Real.exp_pos _)

/-- `R_s^{−r+1} = R₀^{−r+1} e^{c̄_v s}`. -/
theorem Rs_rpow (P : ImplodingProfile) {R0 : ℝ} (hR0 : 0 < R0) (s : ℝ) :
    Rs R0 P.cx s ^ (-P.r + 1) = R0 ^ (-P.r + 1) * Real.exp (P.cv * s) := by
  have hr : P.r ≠ 0 := by linarith [P.one_lt_r]
  rw [Rs, Real.mul_rpow hR0.le (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2
  simp only [ImplodingProfile.cx, ImplodingProfile.cv]
  field_simp
  ring

/-- `∂ₛ R_s^{−r+1} = c̄_v R_s^{−r+1}`. -/
theorem hasDerivAt_Rs_rpow (P : ImplodingProfile) {R0 : ℝ} (hR0 : 0 < R0) (s : ℝ) :
    HasDerivAt (fun τ ↦ Rs R0 P.cx τ ^ (-P.r + 1)) (P.cv * Rs R0 P.cx s ^ (-P.r + 1)) s := by
  rw [show (fun τ ↦ Rs R0 P.cx τ ^ (-P.r + 1)) = fun τ ↦ R0 ^ (-P.r + 1) *
    Real.exp (P.cv * τ) from funext (Rs_rpow P hR0)]
  refine (((hasDerivAt_id s).const_mul P.cv).exp.const_mul (R0 ^ (-P.r + 1))).congr_deriv ?_
  rw [Rs_rpow P hR0]
  simp
  ring

/-- `∂ₛχ_{R_s}(X) = −c̄_x ∇χ(X/R_s)·(X/R_s)`. -/
theorem hasDerivAt_cutoffR {χ : R3 → ℝ} {R0 cx s : ℝ} {X : R3}
    (hχ : DifferentiableAt ℝ χ ((Rs R0 cx s)⁻¹ • X)) :
    HasDerivAt (fun τ ↦ cutoffR χ (Rs R0 cx τ) X)
      (-cx * fderiv ℝ χ ((Rs R0 cx s)⁻¹ • X) ((Rs R0 cx s)⁻¹ • X)) s := by
  have h1 : ∀ τ, (Rs R0 cx τ)⁻¹ = R0⁻¹ * Real.exp (-(cx * τ)) := fun τ ↦ by
    rw [Rs, mul_inv, Real.exp_neg]
  have hg : HasDerivAt (fun τ ↦ (R0⁻¹ * Real.exp (-(cx * τ))) • X)
      ((R0⁻¹ * (Real.exp (-(cx * s)) * -(cx * 1))) • X) s :=
    ((((hasDerivAt_id s).const_mul cx).neg.exp).const_mul R0⁻¹).smul_const X
  refine (hχ.hasFDerivAt.comp_hasDerivAt (f := fun τ ↦ (Rs R0 cx τ)⁻¹ • X) s
    (by simp only [h1]; exact hg)).congr_deriv ?_
  rw [h1, show (R0⁻¹ * (Real.exp (-(cx * s)) * -(cx * 1))) • X =
    (-cx) • ((R0⁻¹ * Real.exp (-(cx * s))) • X) by rw [smul_smul]; congr 1; ring,
    map_smul, smul_eq_mul]

/-- `∇χ_R(X)·v = R⁻¹∇χ(X/R)·v`. -/
theorem hasFDerivAt_cutoffR {χ : R3 → ℝ} {R : ℝ} {X : R3} (hχ : DifferentiableAt ℝ χ (R⁻¹ • X)) :
    HasFDerivAt (cutoffR χ R) (R⁻¹ • fderiv ℝ χ (R⁻¹ • X)) X := by
  refine (hχ.hasFDerivAt.comp X ((hasFDerivAt_id X).const_smul R⁻¹)).congr_fderiv ?_
  ext v
  simp

namespace ImplodingProfile

variable (P : ImplodingProfile)

/-- The modified sound speed is positive for a cutoff with `0 ≤ χ ≤ 1`. -/
theorem modSound_pos {χ : R3 → ℝ} (hχ : ∀ Y, 0 ≤ χ Y ∧ χ Y ≤ 1) {R0 : ℝ} (hR0 : 0 < R0)
    (s : ℝ) (X : R3) : 0 < modSound P χ R0 s X := by
  have ha := P.soundField_pos X
  have hb : 0 < Rs R0 P.cx s ^ (-P.r + 1) := Real.rpow_pos_of_pos (Rs_pos hR0 _ _) _
  obtain ⟨h0, h1⟩ := hχ ((Rs R0 P.cx s)⁻¹ • X)
  have hm := lt_min ha hb
  unfold modSound cutoffR
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left (soundField P.C X)
      (Rs R0 P.cx s ^ (-P.r + 1))) h0,
    mul_le_mul_of_nonneg_right (min_le_right (soundField P.C X)
      (Rs R0 P.cx s ^ (-P.r + 1))) (sub_nonneg.2 h1)]

/-- The profile `(Ū, C̄)` solves the momentum equation of (2.9), in the form used by the
linearization. -/
theorem modBg_vel (χ : R3 → ℝ) (R0 : ℝ) (X : R3) :
    fderiv ℝ (P.modBg χ R0).Ub X ((P.modBg χ R0).cx • X + (P.modBg χ R0).Ub X) +
      (3 * (P.modBg χ R0).C X) • gradient (P.modBg χ R0).C X =
      (P.modBg χ R0).cv • (P.modBg χ R0).Ub X :=
  P.euler_vel X

/-- **The exact cut-off error** (BCGJVY, proof of Lemma A.1, p. 119):

  `C̄_s E_C = ⅓(1 − χ_{R_s})(∇·Ū)R_s^{−r+1} − (R_s^{−r+1} − C̄)Ū·∇χ_{R_s}`.

(The paper prints `C̄_s` instead of `C̄` in the last factor; since `C̄_s − R_s^{−r+1} =
χ_{R_s}(C̄ − R_s^{−r+1})`, the correct factor is `C̄`, as the derivation there shows.) -/
theorem modBg_Cs_mul_EC {χ : R3 → ℝ} {R0 : ℝ} (hR0 : 0 < R0) {s : ℝ} {X : R3}
    (hχ : DifferentiableAt ℝ χ ((Rs R0 P.cx s)⁻¹ • X)) (hC0 : modSound P χ R0 s X ≠ 0) :
    (P.modBg χ R0).Cs s X * (P.modBg χ R0).EC s X =
      1 / 3 * (1 - cutoffR χ (Rs R0 P.cx s) X) * div3 (velField P.U) X *
          Rs R0 P.cx s ^ (-P.r + 1) -
        (Rs R0 P.cx s ^ (-P.r + 1) - soundField P.C X) *
          fderiv ℝ (cutoffR χ (Rs R0 P.cx s)) X (velField P.U X) := by
  set R := Rs R0 P.cx s with hR
  have hχt := hasDerivAt_cutoffR hχ
  have hK := hasDerivAt_Rs_rpow P hR0 s
  have hχx := hasFDerivAt_cutoffR hχ
  have hCb : HasFDerivAt (soundField P.C) (fderiv ℝ (soundField P.C) X) X :=
    ((P.contDiff_sound.differentiable (by simp)) X).hasFDerivAt
  have ht : dS (P.modBg χ R0).Cs s X =
      soundField P.C X * (-P.cx * fderiv ℝ χ (R⁻¹ • X) (R⁻¹ • X)) +
      (P.cv * R ^ (-P.r + 1) * (1 - cutoffR χ R X) +
        R ^ (-P.r + 1) * (0 - -P.cx * fderiv ℝ χ (R⁻¹ • X) (R⁻¹ • X))) :=
    ((hχt.const_mul (soundField P.C X)).add (hK.mul ((hasDerivAt_const s 1).sub hχt))).deriv
  have hx : fderiv ℝ ((P.modBg χ R0).Cs s) X =
      soundField P.C X • (R⁻¹ • fderiv ℝ χ (R⁻¹ • X)) +
      cutoffR χ R X • fderiv ℝ (soundField P.C) X +
      R ^ (-P.r + 1) • (0 - R⁻¹ • fderiv ℝ χ (R⁻¹ • X)) :=
    ((hCb.fun_mul hχx).add (((hasFDerivAt_const (1 : ℝ) X).sub hχx).const_mul _)).fderiv
  have hsound : fderiv ℝ (soundField P.C) X (P.cx • X + velField P.U X) +
      1 / 3 * soundField P.C X * div3 (velField P.U) X = P.cv * soundField P.C X :=
    P.euler_sound X
  have hR0' : R ≠ 0 := (Rs_pos hR0 _ _).ne'
  rw [Background.EC, ← mul_assoc, mul_inv_cancel₀ (show (P.modBg χ R0).Cs s X ≠ 0 from hC0),
    one_mul, ht, hx, hχx.fderiv]
  simp only [map_add, map_smul, smul_eq_mul] at hsound
  simp [modBg, modSound, map_add, map_smul, ← hR]
  field_simp
  linear_combination (3 * R * cutoffR χ R X) * hsound

/-- On `{|X| < R_s}` (where `χ_{R_s} ≡ 1` near `X`), `C̄_s = C̄` near `X`. -/
theorem modSound_eventuallyEq {χ : R3 → ℝ} (hχ1 : ∀ Y, ‖Y‖ < 1 → χ Y = 1) {R0 : ℝ}
    (hR0 : 0 < R0) {s : ℝ} {X : R3} (hX : ‖X‖ < Rs R0 P.cx s) :
    modSound P χ R0 s =ᶠ[nhds X] soundField P.C := by
  have hR := Rs_pos hR0 P.cx s
  filter_upwards [(continuous_norm.isOpen_preimage _ isOpen_Iio).mem_nhds hX] with Y hY
  have hY' : ‖(Rs R0 P.cx s)⁻¹ • Y‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_lt_iff₀ hR, mul_one]
    exact hY
  simp [modSound, cutoffR, hχ1 _ hY']

/-- On `{|X| < R_s}`, `C̄_s(τ, X) = C̄(X)` for `τ` near `s`. -/
theorem modSound_eventuallyEq_time {χ : R3 → ℝ} (hχ1 : ∀ Y, ‖Y‖ < 1 → χ Y = 1) {R0 : ℝ}
    (hR0 : 0 < R0) {s : ℝ} {X : R3} (hX : ‖X‖ < Rs R0 P.cx s) :
    (fun τ ↦ modSound P χ R0 τ X) =ᶠ[nhds s] fun _ ↦ soundField P.C X := by
  have hc : Continuous (fun τ ↦ Rs R0 P.cx τ) := by unfold Rs; fun_prop
  filter_upwards [(hc.isOpen_preimage _ isOpen_Ioi).mem_nhds hX] with τ hτ
  exact (P.modSound_eventuallyEq hχ1 hR0 hτ).self_of_nhds

/-- **The errors vanish inside the ball** `{|X| < R_s}`: `E_C = 0`. -/
theorem modBg_EC_eq_zero {χ : R3 → ℝ} (hχ1 : ∀ Y, ‖Y‖ < 1 → χ Y = 1) {R0 : ℝ}
    (hR0 : 0 < R0) {s : ℝ} {X : R3} (hX : ‖X‖ < Rs R0 P.cx s) :
    (P.modBg χ R0).EC s X = 0 := by
  have hx := P.modSound_eventuallyEq hχ1 hR0 hX
  have ht := P.modSound_eventuallyEq_time hχ1 hR0 hX
  have hsound : fderiv ℝ (soundField P.C) X (P.cx • X + velField P.U X) +
      1 / 3 * soundField P.C X * div3 (velField P.U) X = P.cv * soundField P.C X :=
    P.euler_sound X
  rw [Background.EC, dS]
  simp only [modBg]
  rw [ht.deriv_eq, hx.fderiv_eq, hx.self_of_nhds, deriv_const, zero_add, hsound, sub_self,
    mul_zero]

/-- **The errors vanish inside the ball** `{|X| < R_s}`: `E_U = 0`. -/
theorem modBg_EU_eq_zero {χ : R3 → ℝ} (hχ1 : ∀ Y, ‖Y‖ < 1 → χ Y = 1) {R0 : ℝ}
    (hR0 : 0 < R0) {s : ℝ} {X : R3} (hX : ‖X‖ < Rs R0 P.cx s) :
    (P.modBg χ R0).EU s X = 0 := by
  have hx := P.modSound_eventuallyEq hχ1 hR0 hX
  have hCb : DifferentiableAt ℝ (soundField P.C) X :=
    (P.contDiff_sound.differentiable (by simp)) X
  have hd : DifferentiableAt ℝ ((P.modBg χ R0).Cs s) X := hCb.congr_of_eventuallyEq hx
  have hpos : (P.modBg χ R0).Cs s X ≠ 0 := by
    rw [show (P.modBg χ R0).Cs s X = soundField P.C X from hx.self_of_nhds]
    exact (P.soundField_pos X).ne'
  rw [Background.EU_eq_of_vel _ hd hpos (P.modBg_vel χ R0 X)]
  simp only [modBg, gradient, hx.fderiv_eq, hx.self_of_nhds, sub_self, smul_zero]

end ImplodingProfile

end FluidEquations.CompressibleEuler.Implosion

end
