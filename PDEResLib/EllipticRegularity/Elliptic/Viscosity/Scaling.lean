import PDEResLib.EllipticRegularity.Elliptic.Viscosity.Solutions
import PDEResLib.EllipticRegularity.Foundations.Geometry.Affine

/-!
# Affine changes of variables for the Pucci classes

For `T x = z + R x` (`R > 0`) on `ℝᵈ`:

* `IsPucciSub.comp_affine`, `IsPucciSuper.comp_affine` — `u ∈ S̲(λ, Λ, f)` in `Ω` gives
  `u ∘ T ∈ S̲(λ, Λ, R² f ∘ T)` in `T⁻¹ Ω` (any `Ω`; `IsPucciSub.rescale` is the case `Ω = B_R(z)`);
* `IsPucciSuper.mono`, `IsPucciSuper.mono_rhs` — restriction to a smaller set and enlarging `f`.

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

/-- **Affine change of variables** in the class `S̲`. -/
theorem IsPucciSub.comp_affine (z : E) {r : ℝ} (hr : 0 < r) (hu : IsPucciSub lam Lam f Ω u) :
    IsPucciSub lam Lam (fun x ↦ r ^ 2 * f (z + r • x)) ((fun x ↦ z + r • x) ⁻¹' Ω)
      (fun x ↦ u (z + r • x)) := by
  unfold IsPucciSub IsViscositySub at *
  have hmaps : Set.MapsTo (fun x ↦ z + r • x) ((fun x ↦ z + r • x) ⁻¹' Ω) Ω := fun _ hx ↦ hx
  refine ⟨hu.1.comp (by fun_prop : Continuous fun x ↦ z + r • x).continuousOn hmaps,
    fun x₀ hx₀ φ hφ he hle ↦ ?_⟩
  have hA : ∀ y, z + r • (r⁻¹ • y + -(r⁻¹ • z)) = y := fun y ↦ by
    simp [smul_add, smul_smul, hr.ne']
  have hA0 : r⁻¹ • (z + r • x₀) + -(r⁻¹ • z) = x₀ := by
    simp [smul_add, smul_smul, hr.ne']
  have hAc : Continuous fun y ↦ r⁻¹ • y + -(r⁻¹ • z) := by fun_prop
  have hφ' : ContDiffAt ℝ 2 φ (r⁻¹ • (z + r • x₀) + -(r⁻¹ • z)) := by rwa [hA0]
  have hψ : ContDiffAt ℝ 2 (fun y ↦ φ (r⁻¹ • y + -(r⁻¹ • z))) (z + r • x₀) :=
    ContDiffAt.comp (f := fun y ↦ r⁻¹ • y + -(r⁻¹ • z)) _ hφ' (by fun_prop)
  have hlim : Tendsto (fun y ↦ r⁻¹ • y + -(r⁻¹ • z)) (𝓝 (z + r • x₀)) (𝓝 x₀) :=
    hAc.tendsto' _ _ hA0
  have h := hu.2 _ (hmaps hx₀) _ hψ (by simp only [hA0]; exact he)
    ((hlim.eventually hle).mono fun y hy ↦ by simpa only [hA] using hy)
  dsimp only at h ⊢
  rw [hessian_comp_smul_add, hA0, pucciPlus_smul (by positivity)] at h
  have := mul_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2) h
  rwa [mul_sub, ← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul] at this

/-- **Affine change of variables** in the class `S̄`. -/
theorem IsPucciSuper.comp_affine (z : E) {r : ℝ} (hr : 0 < r) (hu : IsPucciSuper lam Lam f Ω u) :
    IsPucciSuper lam Lam (fun x ↦ r ^ 2 * f (z + r • x)) ((fun x ↦ z + r • x) ⁻¹' Ω)
      (fun x ↦ u (z + r • x)) := by
  rw [isPucciSuper_neg_iff] at hu ⊢
  convert hu.comp_affine z hr using 2
  ring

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

end EllipticRegularity
