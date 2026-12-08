import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.BackgroundUpperBounds

/-!
# Iterated distributional velocity derivatives in (4.4)

The paper's Leibniz formula (4.4) (p. 976) reads
`∂^α_β Γ(f, g) = ∑ C T(∂^{α₁}_{β₁} f, ∂^{α₂}_{β₂} g, ∂_{β₃} μ^{1/2})`, where
`T(f, g, h) = ∫∫ B h_* (f'_* g' − f_* g) dv_* dσ`. Since `Γ` is translation invariant in the
velocity, each velocity derivative distributes over the two inputs and the Maxwellian factor. This
file proves the velocity part in tested form, one coordinate direction at a time.

## Main results

* `velocityLeibnizPairing`: the Leibniz sum for a list of derivative directions.
* `IsPowerLawNonCutoff.velocityLeibnizPairing_eq_tested`: the full expansion equals the
  distributional derivative of the collision form.
* `IsPowerLawNonCutoff.velocityLeibnizPairing_nil_eq_tested`: the case of the perturbative form
  `Γ = T(·, ·, μ^{1/2})`.
-/

open PDEResLib
open scoped SchwartzMap LineDeriv

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)

/-- The Leibniz sum obtained by distributing every tested derivative among
the two input fields and the Maxwellian. The order of (e::E) applies the
direction (e) on the inside of the remaining list of derivatives. -/
def AMUXY.JFA.velocityLeibnizPairing (K : CollisionKernel 3) :
    List V → List V → S → S → S → ℝ
  | [], m, f, g, h => backgroundCollisionPairing K (maxwellianDerivative m) f g h
  | e :: E, m, f, g, h =>
      velocityLeibnizPairing K E m (∂_{e} f) g h +
        velocityLeibnizPairing K E m f (∂_{e} g) h +
        velocityLeibnizPairing K E (e :: m) f g h

/-- The entire velocity Leibniz expansion is the distributional derivative.
Repeated coordinate directions give the multi-index rule in (4.4). -/
theorem NonCutoff.IsPowerLawNonCutoff.velocityLeibnizPairing_eq_tested
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (E m : List V) (f g h : S) :
    velocityLeibnizPairing K E m f g h =
      (-1 : ℝ) ^ E.length *
        backgroundCollisionPairing K (maxwellianDerivative m) f g
          (E.foldr (fun e u => ∂_{e} u) h : S) := by
  induction E generalizing m f g with
  | nil => simp [velocityLeibnizPairing]
  | cons e E ih =>
    let H : S := E.foldr (fun w u => ∂_{w} u) h
    rw [velocityLeibnizPairing, ih, ih, ih, List.length_cons, pow_succ, List.foldr_cons]
    have he := hK.maxwellianDerivative_pairing_lineDeriv_test m e f g H
    change (-1 : ℝ) ^ E.length *
        backgroundCollisionPairing K (maxwellianDerivative m) (∂_{e} f : S) g H +
        (-1 : ℝ) ^ E.length *
          backgroundCollisionPairing K (maxwellianDerivative m) f (∂_{e} g : S) H +
        (-1 : ℝ) ^ E.length *
          backgroundCollisionPairing K (maxwellianDerivative (e :: m)) f g H =
      (-1 : ℝ) ^ E.length * (-1) *
        backgroundCollisionPairing K (maxwellianDerivative m) f g (∂_{e} H : S)
    rw [← mul_add, ← mul_add, ← he]
    ring

/-- The tested derivative of the common perturbative collision form is
given by (4.4) on the velocity core. -/
theorem NonCutoff.IsPowerLawNonCutoff.velocityLeibnizPairing_nil_eq_tested
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (E : List V) (f g h : S) :
    velocityLeibnizPairing K E [] f g h =
      (-1 : ℝ) ^ E.length * collisionForm K f g
        (E.foldr (fun e u => ∂_{e} u) h : S) := by
  rw [hK.velocityLeibnizPairing_eq_tested, hK.backgroundCollisionPairing_nil_eq_collisionForm]

end KineticTheory.Boltzmann
