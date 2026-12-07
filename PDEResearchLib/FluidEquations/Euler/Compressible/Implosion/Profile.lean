import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket

/-!
# The imploding Euler profile (hypothesis)

Bedrossian–Chen–Gualdani–Ji–Vicol–Yang (arXiv 2602.05981, "BCGJVY") lift the smooth self-similar
implosion of the 3D isentropic Euler equations for monatomic gases (`κ = 5/3`) constructed by
Shao–Wang–Wei–Zhang (arXiv 2501.15701, their reference [74]). They use the profile only through the
properties of their Lemma 3.1 (quoted from [74, Theorem 1.1]) and the self-similar equations (2.9)
it solves. `ImplodingProfile` packages exactly these as hypotheses; the profile itself (whose
construction rests on a numerical claim) is not formalized.

## Self-similar variables (BCGJVY §2.1–2.2)

`x = (1 − t)^{c_x} X`, `v = (1 − t)^{c_v} V`, `s = −log(1 − t)`, with `c_x = 1/r`, `c_v = 1/r − 1`,
`c_f = 0` (2.12b). The profile is radial: `Ū(X) = Ū(|X|) X/|X|` (`velField`), `C̄(X) = C̄(|X|)`
(`soundField`), and solves the stationary self-similar isentropic Euler equations (2.9):

  `(c_x X + Ū)·∇C̄ + ⅓ C̄ ∇·Ū = c_v C̄`,   `(c_x X + Ū)·∇Ū + 3 C̄ ∇C̄ = c_v Ū`.

The density and temperature of the profile are `ρ̄ = C̄³`, `Θ̄ = (3/5) C̄²` (`= (3/5) ρ̄^{2/3}`)
(2.7). Its local Maxwellian is defined on the kinetic side (`KineticTheory/Implosion`).

## Properties (BCGJVY Lemma 3.1, (3.2), (3.4))

* `Ū(0) = 0`; `|∇ᵏŪ| ≲ₖ ⟨X⟩^{−r+1−k}`; `C̄ ≍ ⟨X⟩^{−r+1}`; `|∇ᵏC̄| ≲ₖ ⟨X⟩^{−r+1−k}` (3.1a);
* **repulsivity** `c_x + ∂_ξŪ(ξ) − |∂_ξC̄(ξ)| > c₀` for `ξ ≥ 0` (3.1b);
* a unique **sonic point** `ξ* > 0` with `c_x ξ* + Ū(ξ*) − C̄(ξ*) = 0` (3.2);
* refined asymptotics `|C̄(ξ) − C_C ξ^{−(r−1)}|, |Ū(ξ) − C_U ξ^{−(r−1)}| ≲ ξ^{−2r+1}`, `ξ ≥ 1`
  (3.4);
* the exponent bound `1 < r < r* = 3 − √3` (2.10) (`one_lt_r`, `r_lt`; consequences `r_le_two`,
  `r_lt_three_halves`).
-/

open PDEResLib (bracket)
open Real
open scoped RealInnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

/-- `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The divergence `∇·F = Σᵢ ∂ᵢFᵢ` of a vector field on `ℝ³`. -/
def div3 (F : R3 → R3) (X : R3) : ℝ :=
  ∑ i, fderiv ℝ F X (EuclideanSpace.single i 1) i

/-- The radial vector field `Ū(X) = Ū(|X|) X/|X|` of a radial profile `Ū : ℝ → ℝ`. -/
def velField (U : ℝ → ℝ) (X : R3) : R3 := (U ‖X‖ / ‖X‖) • X

/-- The radial scalar field `C̄(X) = C̄(|X|)`. -/
def soundField (C : ℝ → ℝ) (X : R3) : ℝ := C ‖X‖

/-- **An imploding profile** for 3D isentropic monatomic Euler, with the properties used by
BCGJVY (Lemma 3.1, (3.2), (3.4)). -/
structure ImplodingProfile where
  /-- The blowup speed `r > 1`. -/
  r : ℝ
  /-- `1` is strictly less than `r`. -/
  one_lt_r : 1 < r
  /-- `r < r* = 3 − √3` (BCGJVY (2.10), §2.2.1): the Shao–Wang–Wei–Zhang profiles `(Uₙ, Cₙ)` have
  `rₙ → (r*)⁻`, and BCGJVY fix one with `r ∈ (r* − 0.01, r*)`. Added (it was an explicit hypothesis
  of the kinetic assembly) since every upper bound on `r` used downstream follows from it:
  `r ≤ 2` (part B, `r_le_two`), `r < 3/2` ((6.8e), (A.6), `r_lt_three_halves`), `r < 4/3`
  (Lemma 6.1). -/
  r_lt : r < 3 - √3
  /-- The radial velocity profile `Ū(ξ)`. -/
  U : ℝ → ℝ
  /-- The radial sound-speed profile `C̄(ξ)`. -/
  C : ℝ → ℝ
  /-- `velField U` is of differentiability order `((⊤ : ℕ∞) : WithTop ℕ∞)`. -/
  contDiff_vel : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (velField U)
  /-- `soundField C` is of differentiability order `((⊤ : ℕ∞) : WithTop ℕ∞)`. -/
  contDiff_sound : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (soundField C)
  /-- `U` is of differentiability order `((⊤ : ℕ∞) : WithTop ℕ∞)`. -/
  contDiff_U : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) U
  /-- `C` is of differentiability order `((⊤ : ℕ∞) : WithTop ℕ∞)`. -/
  contDiff_C : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) C
  /-- `U 0` vanishes. -/
  U_zero : U 0 = 0
  /-- `|∇ᵏŪ| ≲ₖ ⟨X⟩^{−r+1−k}` (3.1a). -/
  vel_decay : ∀ k : ℕ, ∃ K : ℝ, ∀ X : R3,
    ‖iteratedFDeriv ℝ k (velField U) X‖ ≤ K * bracket X ^ (-r + 1 - k)
  /-- `C̄ ≍ ⟨X⟩^{−r+1}` (3.1a). -/
  sound_comparable : ∃ c K : ℝ, 0 < c ∧ ∀ X : R3,
    c * bracket X ^ (-r + 1) ≤ soundField C X ∧ soundField C X ≤ K * bracket X ^ (-r + 1)
  /-- `|∇ᵏC̄| ≲ₖ ⟨X⟩^{−r+1−k}` (3.1a). -/
  sound_decay : ∀ k : ℕ, ∃ K : ℝ, ∀ X : R3,
    ‖iteratedFDeriv ℝ k (soundField C) X‖ ≤ K * bracket X ^ (-r + 1 - k)
  /-- The self-similar continuity equation in sound-speed form (2.9). -/
  euler_sound : ∀ X : R3,
    fderiv ℝ (soundField C) X ((1 / r) • X + velField U X) +
        (1 / 3) * soundField C X * div3 (velField U) X =
      (1 / r - 1) * soundField C X
  /-- The self-similar momentum equation (2.9). -/
  euler_vel : ∀ X : R3,
    fderiv ℝ (velField U) X ((1 / r) • X + velField U X) +
        (3 * soundField C X) • gradient (soundField C) X =
      (1 / r - 1) • velField U X
  /-- **Repulsivity** (3.1b). -/
  repulsive : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ξ : ℝ, 0 ≤ ξ → c₀ < 1 / r + deriv U ξ - |deriv C ξ|
  /-- The unique sonic point (3.2). -/
  sonic : ∃! ξ : ℝ, 0 < ξ ∧ (1 / r) * ξ + U ξ - C ξ = 0
  /-- Refined asymptotics at infinity (3.4). Redundant: BCGJVY prove (3.4) in §3.1 from (2.9) and
  (3.1a) by an integrating factor; kept as a field (not derived) to keep the hypothesis structure
  as the paper lists it. -/
  asymptotics : ∃ CU CC K : ℝ, ∀ ξ : ℝ, 1 ≤ ξ →
    |C ξ - CC * ξ ^ (-(r - 1))| ≤ K * ξ ^ (-2 * r + 1) ∧
      |U ξ - CU * ξ ^ (-(r - 1))| ≤ K * ξ ^ (-2 * r + 1)

namespace ImplodingProfile

variable (P : ImplodingProfile)

/-- `c_x = 1/r`. -/
def cx : ℝ := 1 / P.r

/-- `c_v = 1/r − 1`. -/
def cv : ℝ := 1 / P.r - 1

/-- The profile density `ρ̄ = C̄³`. -/
def rho (X : R3) : ℝ := soundField P.C X ^ 3

/-- The profile velocity field `Ū`. -/
def vel (X : R3) : R3 := velField P.U X

/-- The profile temperature `Θ̄ = (3/5) C̄²`. -/
def theta (X : R3) : ℝ := 3 / 5 * soundField P.C X ^ 2

/-- `r < 3/2`, from `r < 3 − √3` and `√3 > 3/2`. -/
theorem r_lt_three_halves : P.r < 3 / 2 := by
  have h : (3 / 2 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith [P.r_lt]

/-- `r ≤ 2` (the hypothesis `hr` of the part-B linear stability statements). -/
theorem r_le_two : P.r ≤ 2 := by linarith [P.r_lt_three_halves]

end ImplodingProfile

end FluidEquations.CompressibleEuler.Implosion

end
