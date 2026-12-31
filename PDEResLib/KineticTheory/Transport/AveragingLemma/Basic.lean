import PDEResLib.KineticTheory.Foundations.Basic.MaxwellianMoments

/-!
# Velocity averaging lemmas: basic definitions

Velocity averaging lemmas (Golse–Perthame–Sentis, Golse–Lions–Perthame–Sentis, DiPerna–Lions–Meyer)
say that if `f(x, v)` solves a transport equation `v · ∇ₓ f = g` (or `∂ₜf + v · ∇ₓ f = g`) with
`f, g ∈ L²`, then the velocity averages `ρ_φ(x) = ∫ f(x, v) φ(v) dv` are more regular in `x` than
`f` itself: they lie in `H^{1/2}`. The mechanism is that `v · ξ` is small only on a thin slab of
velocities.

## Main definitions

* `velAverage φ f x`: the velocity average `∫ f(x, v) φ(v) dv`.

The weak transport equations used by Bouchut's regularity estimate are stated in the other files
of this folder: at a single Fourier mode (`IsWeakTransportMode`, `AveragingLemma/TransportMode`),
on the whole space (`IsWeakWholeSpaceTransport`, `AveragingLemma/TensorTransport`) and on the
torus (`IsWeakPeriodicStationaryTransport`, `AveragingLemma/Periodic`).
-/

open MeasureTheory

noncomputable section

namespace KineticTheory.AveragingLemma

variable {d : ℕ}

/-- The velocity average `ρ_φ(x) = ∫ f(x, v) φ(v) dv`. -/
def velAverage (φ : Vel d → ℝ) (f : Vel d × Vel d → ℝ) (x : Vel d) : ℝ :=
  ∫ v, f (x, v) * φ v

end KineticTheory.AveragingLemma
