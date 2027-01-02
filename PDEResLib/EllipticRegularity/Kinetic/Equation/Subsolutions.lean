import PDEResLib.EllipticRegularity.Kinetic.Geometry.GalileanGroup

/-!
# Weak subsolutions of kinetic equations

The equation `(∂ₜ + v · ∇ₓ) f = ∇ᵥ · (A ∇ᵥ f) + b · ∇ᵥ f + g` with measurable coefficients
enters the regularity theory only through the inequality `(∂ₜ + v · ∇ₓ) f ≤ ∇ᵥ · S + g` for the flux
`S = A ∇ᵥ f`, and through the bounds of `S` and `g` by `H = ∇ᵥ f`.

## Main definitions

* `IsTest U φ`: smooth functions with compact support in `U`.
* `IsKineticSub U f H S g`: `f` is locally square integrable on `U`, `H` is its weak velocity
  gradient, and `(∂ₜ + v · ∇ₓ) f ≤ ∇ᵥ · S + g` weakly on `U`.
* `IsEllipticFlux U lam Lam H S`: `lam ‖H‖² ≤ S · H` and `‖S‖ ≤ Lam ‖H‖`.

## Implementation notes

No regularity in the time and position variables is assumed: the definition only asks for
`f, ∇ᵥ f ∈ L²_loc`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- Smooth functions with compact support in `U`. -/
structure IsTest (U : Set (Phase d)) (φ : Phase d → ℝ) : Prop where
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- The support is compact. -/
  hasCompactSupport : HasCompactSupport φ
  /-- The support lies in `U`. -/
  tsupport_subset : tsupport φ ⊆ U

/-- Test functions on `V` are test functions on larger sets. -/
theorem IsTest.mono {U V : Set (Phase d)} {φ : Phase d → ℝ} (h : IsTest V φ) (hV : V ⊆ U) :
    IsTest U φ :=
  ⟨h.contDiff, h.hasCompactSupport, h.tsupport_subset.trans hV⟩

/-- **Weak kinetic subsolutions** `(∂ₜ + v · ∇ₓ) f ≤ ∇ᵥ · S + g` on `U`, with the weak velocity
gradient `H` of `f`. -/
structure IsKineticSub (U : Set (Phase d)) (f : Phase d → ℝ)
    (H S : Phase d → EuclideanSpace ℝ (Fin d)) (g : Phase d → ℝ) : Prop where
  /-- The function is locally square integrable. -/
  memLp : ∀ K ⊆ U, IsCompact K → MemLp f 2 (volume.restrict K)
  /-- The velocity gradient is locally square integrable. -/
  memLp_grad : ∀ K ⊆ U, IsCompact K → MemLp H 2 (volume.restrict K)
  /-- The flux is locally square integrable. -/
  memLp_flux : ∀ K ⊆ U, IsCompact K → MemLp S 2 (volume.restrict K)
  /-- The source is locally integrable. -/
  integrableOn : ∀ K ⊆ U, IsCompact K → IntegrableOn g K
  /-- `H` is the weak velocity gradient. -/
  weakGrad : ∀ φ, IsTest U φ → ∀ w, ∫ z, f z * inner ℝ (vGrad φ z) w = -∫ z, φ z * inner ℝ (H z) w
  /-- The differential inequality. -/
  le : ∀ φ, IsTest U φ → (∀ z, 0 ≤ φ z) →
    ∫ z, (-(f z * transport φ z) + inner ℝ (S z) (vGrad φ z)) ≤ ∫ z, g z * φ z

/-- **Elliptic fluxes**: `lam ‖H‖² ≤ S · H` and `‖S‖ ≤ Lam ‖H‖` almost everywhere on `U`. For
`S = A H` these are the bounds of an elliptic matrix `A`. -/
structure IsEllipticFlux (U : Set (Phase d)) (lam Lam : ℝ)
    (H S : Phase d → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The lower bound. -/
  lower : ∀ᵐ z ∂volume.restrict U, lam * ‖H z‖ ^ 2 ≤ inner ℝ (S z) (H z)
  /-- The upper bound. -/
  upper : ∀ᵐ z ∂volume.restrict U, ‖S z‖ ≤ Lam * ‖H z‖

end EllipticRegularity.Kinetic
