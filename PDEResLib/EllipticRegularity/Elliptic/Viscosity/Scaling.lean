import PDEResLib.EllipticRegularity.Elliptic.Viscosity.Solutions
import PDEResLib.EllipticRegularity.Foundations.Geometry.Affine

/-!
# Affine changes of variables for the Pucci classes

For `T x = z + R x` (`R > 0`) on `ℝᵈ`:

* `IsPucciSub.comp_affine`, `IsPucciSuper.comp_affine` — `u ∈ S̲(λ, Λ, f)` in `Ω` gives
  `u ∘ T ∈ S̲(λ, Λ, R² f ∘ T)` in `T⁻¹ Ω`, from the same statement `IsViscositySub.comp_affine` for
  general operators;
* `IsPucciSub.rescale`, `IsPucciSuper.rescale` — **scaling**, the case `Ω = B_R(z)`;
* `IsPucciSuper.mono`, `IsPucciSuper.mono_rhs` — restriction to a smaller set and enlarging `f`;
* `IsPucciSub.const_sub`, `IsPucciSuper.const_sub` — `m − u ∈ S̄(λ, Λ, −f)` for `u ∈ S̲(λ, Λ, f)`,
  and conversely.

The measure-theoretic changes of variables under `T` are in `Foundations/Geometry/Affine.lean`.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### The Pucci classes under affine maps, restriction and comparison -/

/-- **An affine change of variables** in a viscosity subsolution, with a multiple. -/
theorem IsViscositySub.comp_affine
    {G : Matrix (Fin d) (Fin d) ℝ → E → ℝ} {Ω : Set E} {u : E → ℝ} (hu : IsViscositySub G Ω u)
    (z : E) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    IsViscositySub (fun M x ↦ c * r ^ 2 * G ((c * r ^ 2)⁻¹ • M) (z + r • x))
      ((fun x ↦ z + r • x) ⁻¹' Ω) fun x ↦ c * u (z + r • x) := by
  simpa using hu.comp_affine_add z hc hr 0

/-- **Affine change of variables** in the class `S̲`. -/
theorem IsPucciSub.comp_affine (z : E) {r : ℝ} (hr : 0 < r) (hu : IsPucciSub lam Lam f Ω u) :
    IsPucciSub lam Lam (fun x ↦ r ^ 2 * f (z + r • x)) ((fun x ↦ z + r • x) ⁻¹' Ω)
      (fun x ↦ u (z + r • x)) := by
  have h1 := IsViscositySub.comp_affine hu z one_pos hr
  have h2 : r ^ 2 ≠ 0 := by positivity
  rw [IsPucciSub]
  simpa only [one_mul, mul_sub, pucciPlus_smul (inv_nonneg.2 (sq_nonneg r)),
    mul_inv_cancel_left₀ h2] using h1

/-- **Affine change of variables** in the class `S̄`. -/
theorem IsPucciSuper.comp_affine (z : E) {r : ℝ} (hr : 0 < r) (hu : IsPucciSuper lam Lam f Ω u) :
    IsPucciSuper lam Lam (fun x ↦ r ^ 2 * f (z + r • x)) ((fun x ↦ z + r • x) ⁻¹' Ω)
      (fun x ↦ u (z + r • x)) := by
  rw [isPucciSuper_neg_iff] at hu ⊢
  convert hu.comp_affine z hr using 2
  ring

/-- **Scaling** of the class `S̲`. -/
theorem IsPucciSub.rescale {z : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (hu : IsPucciSub lam Lam f (ball z r) u) :
    IsPucciSub lam Lam (fun x ↦ r ^ 2 * f (z + r • x)) (ball 0 1) (fun x ↦ u (z + r • x)) := by
  simpa only [← preimage_affine_ball_zero z hr 1, mul_one] using hu.comp_affine z hr

/-- **Scaling** of the class `S̄`. -/
theorem IsPucciSuper.rescale {z : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (hu : IsPucciSuper lam Lam f (ball z r) u) :
    IsPucciSuper lam Lam (fun x ↦ r ^ 2 * f (z + r • x)) (ball 0 1) (fun x ↦ u (z + r • x)) := by
  simpa only [← preimage_affine_ball_zero z hr 1, mul_one] using hu.comp_affine z hr

/-- Restriction of `S̄` to a smaller set. -/
theorem IsPucciSuper.mono {Ω' : Set E} (hu : IsPucciSuper lam Lam f Ω u) (h : Ω' ⊆ Ω) :
    IsPucciSuper lam Lam f Ω' u :=
  ⟨hu.1.mono h, fun x₀ hx₀ ↦ hu.2 x₀ (h hx₀)⟩

/-- Restriction of `S̲` to a smaller set. -/
theorem IsPucciSub.mono {Ω' : Set E} (hu : IsPucciSub lam Lam f Ω u) (h : Ω' ⊆ Ω) :
    IsPucciSub lam Lam f Ω' u :=
  ⟨hu.1.mono h, fun x₀ hx₀ ↦ hu.2 x₀ (h hx₀)⟩

/-- `S̄(λ, Λ, f) ⊆ S̄(λ, Λ, g)` when `f ≤ g`. -/
theorem IsPucciSuper.mono_rhs {g : E → ℝ} (hu : IsPucciSuper lam Lam f Ω u)
    (hfg : ∀ x ∈ Ω, f x ≤ g x) : IsPucciSuper lam Lam g Ω u :=
  ⟨hu.1, fun x₀ hx₀ φ hφ he hle ↦ by
    have := hu.2 x₀ hx₀ φ hφ he hle
    dsimp only at this ⊢
    linarith [hfg x₀ hx₀]⟩

/-- `m − u ∈ S̄(λ, Λ, −f)` for `u ∈ S̲(λ, Λ, f)`. -/
theorem IsPucciSub.const_sub (hl : 0 < lam) (hlL : lam ≤ Lam) (hu : IsPucciSub lam Lam f Ω u)
    (m : ℝ) : IsPucciSuper lam Lam (fun x ↦ -f x) Ω (fun x ↦ m - u x) := by
  have h : IsPucciSuper lam Lam (fun x ↦ -f x) Ω (fun x ↦ -u x) :=
    isPucciSuper_neg_iff.2 (by simpa using hu)
  convert h.affine hl hlL zero_le_one m using 2 <;> ring

/-- `m − u ∈ S̲(λ, Λ, −f)` for `u ∈ S̄(λ, Λ, f)`. -/
theorem IsPucciSuper.const_sub (hl : 0 < lam) (hlL : lam ≤ Lam) (hu : IsPucciSuper lam Lam f Ω u)
    (m : ℝ) : IsPucciSub lam Lam (fun x ↦ -f x) Ω (fun x ↦ m - u x) := by
  convert (isPucciSuper_neg_iff.1 hu).affine hl hlL zero_le_one m using 2 <;> ring

end EllipticRegularity
