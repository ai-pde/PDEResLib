import PDE.Equations.Elliptic.MaximumPrinciples.StrongMaximumPrincipleInterior

/-!
# Strong maximum principle with `c ≥ 0` at a positive interior maximum

Let `Lu = −Σᵢⱼ aⁱʲ ∂ᵢⱼu + Σᵢ bⁱ ∂ᵢu + c u` be uniformly elliptic on a connected open set
`U ⊆ ℝⁿ`, with `a` symmetric and bounded, `b` bounded and `c ≥ 0`. If `u ∈ C²(U)` satisfies
`Lu ≤ 0` in `U` and attains a **positive** maximum `u(x_m) > 0` at an interior point, then
`u ≡ u(x_m)` on `U` (`strong_max_principle_nonneg_c_of_pos`).

Proof: on the open set `{u > 0}` one has `c u ≥ 0`, hence `L₀u = Lu − cu ≤ 0` where `L₀` is `L`
without its zero-order term (`ellipticOp_eq_zero_order_add`); the set `{u = u(x_m)}` is open (apply
the `c = 0` principle `strong_max_principle_interior` on small balls inside `{u > 0}`) and
relatively closed in `U`, so by connectedness it is all of `U`.

This is the light-weight part of `StrongMaximumPrincipleNonnegC` (which also treats the
zero-maximum case via an exponential conjugation and therefore needs the partial-derivative
calculus); it is split off so that the Hopf-lemma consumers (`HopfLemmaNonnegC`, `RobinRigidity`)
depend only on the maximum-principle layer.
-/

open Set Filter Topology

namespace Elliptic

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- `L u = L₀ u + c u`, where `L₀` has zero-order coefficient `0`. -/
theorem ellipticOp_eq_zero_order_add (A : E → Matrix (Fin n) (Fin n) ℝ) (b : E → Fin n → ℝ)
    (c : E → ℝ) (u : E → ℝ) (x : E) :
    ellipticOp A b c u x = ellipticOp A b (fun _ => 0) u x + c x * u x := by
  simp [ellipticOp]

/-! ## The strong maximum principle with `c ≥ 0`, positive maximum -/

set_option maxHeartbeats 800000 in
/-- **Strong maximum principle, `c ≥ 0`, positive maximum.** If `Lu ≤ 0` in the connected open
set `U`, `c ≥ 0`, and `u` attains a positive maximum `u(x_m) > 0` at `x_m ∈ U`, then `u ≡ u(x_m)`. -/
theorem strong_max_principle_nonneg_c_of_pos {U : Set E} (hUopen : IsOpen U)
    (hUconn : IsPreconnected U)
    {A : E → Matrix (Fin n) (Fin n) ℝ} {b : E → Fin n → ℝ} {c : E → ℝ} {θ M K : ℝ}
    (hA : IsUniformlyElliptic A U θ) (hAsymm : ∀ x ∈ U, (A x).IsSymm)
    (hAbd : ∀ x ∈ U, ∀ i j, |A x i j| ≤ K) (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ M)
    (hc : ∀ x ∈ U, 0 ≤ c x)
    {u : E → ℝ} (hu_smooth : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hsub : ∀ x ∈ U, ellipticOp A b c u x ≤ 0)
    {xm : E} (hxm : xm ∈ U) (hmax : ∀ x ∈ U, u x ≤ u xm) (hpos : 0 < u xm) :
    ∀ x ∈ U, u x = u xm := by
  have hu_cont_U : ContinuousOn u U :=
    fun x hx => (hu_smooth x hx).continuousAt.continuousWithinAt
  -- `V = {x ∈ U | 0 < u x}` is open, and `u` is a `c = 0` subsolution there
  have hV_open : IsOpen (U ∩ u ⁻¹' Ioi 0) := hu_cont_U.isOpen_inter_preimage hUopen isOpen_Ioi
  have hsub0 : ∀ x ∈ U ∩ u ⁻¹' Ioi 0, ellipticOp A b (fun _ => 0) u x ≤ 0 := by
    rintro x ⟨hxU, hxpos⟩
    have h := hsub x hxU
    rw [ellipticOp_eq_zero_order_add] at h
    have : 0 ≤ c x * u x := mul_nonneg (hc x hxU) (le_of_lt hxpos)
    linarith
  -- `{u = u xm}` is open in `U`
  have hV₁_open : IsOpen (U ∩ u ⁻¹' {u xm}) := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hxU, hxeq : u x = u xm⟩
    have hxV : x ∈ U ∩ u ⁻¹' Ioi 0 := ⟨hxU, by simp only [mem_preimage, mem_Ioi]; linarith⟩
    obtain ⟨r, hr, hball_r⟩ := Metric.isOpen_iff.mp hV_open x hxV
    have hball_U : Metric.ball x r ⊆ U := hball_r.trans inter_subset_left
    refine ⟨Metric.ball x r, fun z hz => ⟨hball_U hz, ?_⟩, Metric.isOpen_ball,
      Metric.mem_ball_self hr⟩
    have := strong_max_principle_interior Metric.isOpen_ball (convex_ball x r).isPreconnected
      ⟨hA.1, fun y hy ξ => hA.2 y (hball_U hy) ξ⟩
      (fun y hy => hAsymm y (hball_U hy))
      (fun y hy i j => hAbd y (hball_U hy) i j)
      (fun y hy i => hb y (hball_U hy) i)
      (fun y hy => hu_smooth y (hball_U hy))
      (fun y hy => hsub0 y (hball_r hy))
      (Metric.mem_ball_self hr)
      (fun y hy => le_of_le_of_eq (hmax y (hball_U hy)) hxeq.symm)
      z hz
    exact this.trans hxeq
  -- `{u < u xm}` is open in `U`
  have hV₂_open : IsOpen (U ∩ u ⁻¹' (Iio (u xm))) :=
    hu_cont_U.isOpen_inter_preimage hUopen isOpen_Iio
  intro x hxU
  by_contra hne
  have hlt : u x < u xm := lt_of_le_of_ne (hmax x hxU) hne
  have hcover : U ⊆ (U ∩ u ⁻¹' {u xm}) ∪ (U ∩ u ⁻¹' Iio (u xm)) := by
    intro z hzU
    rcases eq_or_lt_of_le (hmax z hzU) with heq | hlt'
    · exact Or.inl ⟨hzU, heq⟩
    · exact Or.inr ⟨hzU, hlt'⟩
  obtain ⟨z, _, ⟨_, hzeq⟩, _, hzlt⟩ :=
    hUconn _ _ hV₁_open hV₂_open hcover ⟨xm, hxm, hxm, rfl⟩ ⟨x, hxU, hxU, hlt⟩
  exact absurd hzeq (ne_of_lt hzlt)

end Elliptic
