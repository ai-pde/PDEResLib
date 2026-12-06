import Mathlib

/-!
# Convex duality: superlinear growth, the Legendre transform, subdifferentials

The convex-analysis toolkit behind the Hopf–Lax formula (Evans §3.3), stated on a general real
normed / inner product space `E` (in applications `E = EuclideanSpace ℝ (Fin n)`). Mathlib has
no convex conjugate and no subdifferential; this file fills that gap with the minimal API the
Hamilton–Jacobi results need.

* `Superlinear L` — `L v / ‖v‖ → +∞` (Evans (3.3.1)), in the quantified form
  `∀ C, ∃ R, ∀ v, R ≤ ‖v‖ → C ‖v‖ ≤ L v`.
* `IsUniformlyConvex H θ` — `H ∈ C²` and `D²H(p)[ξ,ξ] ≥ θ ‖ξ‖²` (Evans §3.3.3).
* `legendre L p = sup_v (⟪p, v⟫ − L v)` — the Legendre transform `L*` (real-valued; `sSup` of an
  unbounded set is junk, so every consumer carries a `BddAbove` or superlinearity hypothesis).
* `subdifferential H p = {v | ∀ r, H p + ⟪v, r − p⟫ ≤ H r}` — the subdifferential `∂H(p)`.
* Explicit Legendre transforms: `legendre_def`, `hasGradientAt_mem_subdifferential`,
  `legendre_eq_of_hasGradientAt` (`H*(DH(p)) = ⟪DH(p), p⟫ − H(p)` for convex `H`),
  `legendre_norm_rpow_div` (`(|·|^r/r)* = |·|^s/s`), and for `c‖v‖² − d` completing the square
  (`inner_sub_mul_norm_sq_sub_const_eq`), the attained maximum and its unique maximiser, and
  `legendre_mul_norm_sq_sub_const` / `legendre_mul_norm_sq`.
* `sub_mul_deriv_le_of_convexOn` — `φ(s) − s φ'(s) ≤ φ(0)` for convex differentiable `φ`.
* Superlinear growth: `Superlinear.add`, minimisers `Superlinear.exists_forall_le`; Fenchel–Young
  `inner_le_add_legendre` and Fenchel duality at a minimiser of `L₁ + L₂`
  (`fenchel_duality_of_forall_le`); subgradients exist (`exists_mem_subdifferential`).
* The extended-real Legendre transform `legendreE H v = ⨆ r, ⟪v, r⟫ − H r ∈ (−∞, +∞]` and the
  subdifferential `subdifferentialE` of an `EReal`-valued function, with the exit
  `legendreE_eq_coe_legendre`, Fenchel–Young `coe_inner_le_coe_add_legendreE`, its equality case
  `mem_subdifferential_iff_coe_inner_eq`, biconjugation `coe_eq_iSup_sub_legendreE`, and the
  duality `v ∈ ∂H(p) ↔ p ∈ ∂H*(v)` for convex `H` without superlinearity
  (`mem_subdifferentialE_legendreE_iff_coe_inner_eq`,
  `mem_subdifferential_iff_mem_subdifferentialE_legendreE`).

Reference: `PDE/Equations/HamiltonJacobi/HopfLax.lean`, `HopfLaxSemiconcavity.lean`,
`LegendreNormPowers.lean`, `FenchelDuality.lean` (namespace `HamiltonJacobi`).
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Library

/-! ## L56: Convex duality: superlinear growth, the Legendre transform, subdifferentials, uniform convexity -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `L` is **superlinear**: `L v / ‖v‖ → +∞` as `‖v‖ → ∞` (Evans (3.3.1)), i.e. for every slope
`C` there is a radius `R` with `C ‖v‖ ≤ L v` whenever `‖v‖ ≥ R`.

Encoding: the quantified slope/radius form (reference `HamiltonJacobi.Superlinear`) rather than a
`Tendsto (fun v => L v / ‖v‖) (cocompact E) atTop`: callers check it by exhibiting `R`, and every
consumer (coercivity, attainment of suprema, growth of `L*`) eliminates it the same way; it needs
only a norm, no inner product. -/
def Superlinear (L : E → ℝ) : Prop := ∀ C : ℝ, ∃ R : ℝ, ∀ v : E, R ≤ ‖v‖ → C * ‖v‖ ≤ L v

end Normed

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- [tbnode: ref:8ac60c90b05c7e4c04eeb063] **The Legendre supremum is attained**: on a
finite-dimensional space, for continuous superlinear `L` and every `p`, `v ↦ ⟪p, v⟫ − L v`
attains its maximum at some `v₀`.
Reference: `HamiltonJacobi.Superlinear.exists_isGreatest` (`HopfLax.lean`, lines 99–115).
[uses: ] -/
theorem Superlinear.exists_isGreatest [FiniteDimensional ℝ E] {L : E → ℝ} (hL : Continuous L)
    (hs : Superlinear L) (p : E) :
    ∃ v₀ : E, IsGreatest (range fun v => ⟪p, v⟫ - L v) (⟪p, v₀⟫ - L v₀) := by
  set F : E → ℝ := fun v => L v - ⟪p, v⟫ with hF
  have hcont : Continuous F := hL.sub (continuous_const.inner continuous_id)
  have hsup : Superlinear F := by
    intro C
    obtain ⟨R, hR⟩ := hs (C + ‖p‖)
    refine ⟨R, fun v hv => ?_⟩
    have h1 := hR v hv
    have h2 : ⟪p, v⟫ ≤ ‖p‖ * ‖v‖ := real_inner_le_norm p v
    simp only [hF]; nlinarith
  -- a continuous superlinear function attains its minimum
  obtain ⟨R, hR⟩ := hsup 1
  set ρ : ℝ := max (max R (F 0)) 0 with hρ
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  have hRρ : R ≤ ρ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hF0ρ : F 0 ≤ ρ := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨v₀, -, hv₀⟩ := (isCompact_closedBall (0 : E) ρ).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hρ0⟩ hcont.continuousOn
  have hmin : ∀ v, F v₀ ≤ F v := by
    intro v
    by_cases hv : v ∈ Metric.closedBall (0 : E) ρ
    · exact hv₀ hv
    · have hv' : ρ < ‖v‖ := by
        rw [Metric.mem_closedBall, dist_zero_right] at hv; exact lt_of_not_ge hv
      have h1 := hR v (le_trans hRρ hv'.le)
      have h2 : F v₀ ≤ F 0 := hv₀ (Metric.mem_closedBall_self hρ0)
      linarith
  refine ⟨v₀, ⟨v₀, rfl⟩, ?_⟩
  rintro _ ⟨v, rfl⟩
  have := hmin v
  simp only [hF] at this
  linarith

/-- [tbnode: ref:83ab4a1b45f187653be43288] **`L*` is finite for continuous superlinear `L`**:
for each `p`, the values `⟪p, v⟫ − L v` are bounded above.
Reference: `HamiltonJacobi.Superlinear.bddAbove_range` (`HopfLax.lean`, lines 117–120).
[uses: Superlinear.exists_isGreatest] -/
theorem Superlinear.bddAbove_range [FiniteDimensional ℝ E] {L : E → ℝ} (hL : Continuous L)
    (hs : Superlinear L) (p : E) : BddAbove (range fun v => ⟪p, v⟫ - L v) := by
  exact (hs.exists_isGreatest hL p).choose_spec.bddAbove

end Inner

/-! ### Convex functions on `ℝ` -/

end Library

namespace Library

section
open Set Filter Topology

end

end Library

namespace Library

section Inner
open Set Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end Inner

section
open Set Filter Topology

end

end Library

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Library

/-! ### Superlinear minimisers, Fenchel duality, subgradients, the extended-real Legendre transform -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Normed

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The extended-real Legendre transform -/

end Inner

end Library
