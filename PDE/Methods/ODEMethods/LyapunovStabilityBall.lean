import PDE.Methods.ODEMethods.Stability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lyapunov's stability theorem with a Lyapunov function on a ball

Companion to `pde_latex/PDE/Methods/ODEMethods/`.  Let `F : E → E` be a vector field on a proper
(e.g. finite-dimensional) real normed space with equilibrium `0`, and let `V` be a **Lyapunov
function for `F` at `0`** on the ball `U = B_r(0)`:

* `V(0) = 0` and `V > 0` on `U ∖ {0}` (positive definiteness),
* `V` is differentiable on `U` and its orbital derivative `V̇(x) = DV(x)·F(x)` satisfies `V̇ ≤ 0`
  on `U`.

Then the equilibrium `0` is Lyapunov stable (`ODE.IsStable F 0`): every forward solution
starting close to `0` stays close to `0` for all `t ≥ 0`.

The proof is the classical one: for `ε' < min(ε, r)` the sphere `‖x‖ = ε'` is compact and `V`
attains a positive minimum `μ` on it; continuity of `V` at `0` gives `δ` with `V < μ` on
`‖x‖ < δ`; a solution starting in `‖x‖ < δ` cannot reach the sphere, since along the solution
`V` is nonincreasing (`V̇ ≤ 0`) while at the first hitting time it would have to be `≥ μ`.

## Main declarations

* `ODE.orbitalDeriv F V x = fderiv ℝ V x (F x)` — the orbital derivative `V̇`;
  `ODE.orbitalDeriv_eq_inner_gradient` identifies it with `⟪∇V(x), F(x)⟫` on an inner product
  space, and `ODE.hasDerivAt_comp_solution` is the chain rule `(V ∘ γ)' = V̇(γ)`.
* `ODE.isStable_of_lyapunov_ball` — **Lyapunov's stability theorem** on a ball.
-/

open Set Filter Topology Metric

namespace ODE

section OrbitalDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The orbital derivative `V̇(x) = DV(x)·F(x)` of `V` along the field `F`. -/
noncomputable def orbitalDeriv (F : E → E) (V : E → ℝ) (x : E) : ℝ := fderiv ℝ V x (F x)

/-- Chain rule along a solution: `(V ∘ γ)'(t) = V̇(γ(t))` wherever `γ' = F(γ)` and `V` is
differentiable. -/
theorem hasDerivAt_comp_solution {F : E → E} {V : E → ℝ} {γ : ℝ → E} {t : ℝ}
    (hγ : HasDerivAt γ (F (γ t)) t) (hV : DifferentiableAt ℝ V (γ t)) :
    HasDerivAt (fun s => V (γ s)) (orbitalDeriv F V (γ t)) t :=
  hV.hasFDerivAt.comp_hasDerivAt t hγ

end OrbitalDeriv

/-- On an inner product space the orbital derivative is `⟪∇V(x), F(x)⟫`. -/
theorem orbitalDeriv_eq_inner_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E → E) (V : E → ℝ) (x : E) :
    orbitalDeriv F V x = inner ℝ (gradient V x) (F x) := by
  unfold orbitalDeriv gradient
  rw [InnerProductSpace.toDual_symm_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E]

/-- **Lyapunov's stability theorem.** If `V` is differentiable on the ball `B_r(0)`, positive
definite there (`V 0 = 0`, `V > 0` on `B_r(0) ∖ {0}`) and its orbital derivative satisfies
`V̇ ≤ 0` on `B_r(0)`, then the equilibrium `0` of `x' = F(x)` is Lyapunov stable. -/
theorem isStable_of_lyapunov_ball {F : E → E} {V : E → ℝ} {r : ℝ} (hr : 0 < r)
    (hV0 : V 0 = 0) (hVpos : ∀ x ∈ ball (0 : E) r, x ≠ 0 → 0 < V x)
    (hVd : ∀ x ∈ ball (0 : E) r, DifferentiableAt ℝ V x)
    (hdot : ∀ x ∈ ball (0 : E) r, orbitalDeriv F V x ≤ 0) : IsStable F 0 := by
  intro ε hε
  -- the comparison radius `ε' < min ε r`
  set ε' : ℝ := min ε r / 2 with hε'
  have hε'pos : 0 < ε' := by positivity
  have hε'r : ε' < r := by
    have := min_le_right ε r; rw [hε']; linarith
  have hε'ε : ε' < ε := by
    have := min_le_left ε r; rw [hε']; linarith
  have hsph_sub : sphere (0 : E) ε' ⊆ ball (0 : E) r := fun x hx => by
    rw [mem_sphere_zero_iff_norm] at hx
    rw [mem_ball_zero_iff, hx]; exact hε'r
  -- `V` is continuous on the ball
  have hVcont : ContinuousOn V (ball (0 : E) r) := fun x hx => (hVd x hx).continuousAt.continuousWithinAt
  -- minimum of `V` on the sphere of radius `ε'`
  have hne : (sphere (0 : E) ε').Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨(ε' / ‖v‖) • v, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hε'pos (norm_pos_iff.mpr hv)), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : E) ε').exists_isMinOn hne (hVcont.mono hsph_sub)
  have hx₀ne : x₀ ≠ 0 := by
    intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hx₀; linarith
  have hμpos : 0 < V x₀ := hVpos x₀ (hsph_sub hx₀) hx₀ne
  -- continuity of `V` at `0` gives `δ`
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ > 0, ∀ x : E, ‖x‖ < δ → V x < V x₀ := by
    have hc : ContinuousAt V 0 := (hVd 0 (mem_ball_self hr)).continuousAt
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨δ, hδpos, hδ⟩ := hc (V x₀) hμpos
    refine ⟨δ, hδpos, fun x hx => ?_⟩
    have := hδ (x := x) (by rwa [dist_zero_right])
    rw [hV0, Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  refine ⟨min δ ε', lt_min hδpos hε'pos, fun γ hγ hγ0 t ht => ?_⟩
  rw [sub_zero] at hγ0 ⊢
  have hγ0δ : ‖γ 0‖ < δ := lt_of_lt_of_le hγ0 (min_le_left _ _)
  have hγ0ε' : ‖γ 0‖ < ε' := lt_of_lt_of_le hγ0 (min_le_right _ _)
  -- continuity of the solution on `[0, ∞)`
  have hγc : ∀ s : ℝ, 0 ≤ s → ContinuousAt γ s := fun s hs => (hγ s hs).continuousAt
  have hnormc : ContinuousOn (fun s => ‖γ s‖) (Icc 0 t) :=
    fun s hs => (hγc s hs.1).norm.continuousWithinAt
  -- main claim: the solution never reaches the sphere of radius `ε'`
  suffices hkey : ‖γ t‖ < ε' from lt_trans hkey hε'ε
  by_contra hcon
  push Not at hcon
  -- first hitting time of the sphere
  obtain ⟨s₁, hs₁, hs₁eq⟩ := intermediate_value_Icc ht hnormc ⟨hγ0ε'.le, hcon⟩
  set S : Set ℝ := Icc 0 t ∩ (fun s => ‖γ s‖) ⁻¹' {ε'} with hS
  have hS_closed : IsClosed S :=
    hnormc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hS_ne : S.Nonempty := ⟨s₁, hs₁, hs₁eq⟩
  have hS_bdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  set t₁ : ℝ := sInf S with ht₁
  have ht₁S : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₁eq : ‖γ t₁‖ = ε' := ht₁S.2
  have ht₁0 : 0 ≤ t₁ := ht₁S.1.1
  -- before `t₁` the solution stays strictly inside the sphere
  have hbefore : ∀ s ∈ Icc 0 t₁, ‖γ s‖ ≤ ε' := by
    intro s hs
    by_contra hgt
    push Not at hgt
    have hnormc' : ContinuousOn (fun s => ‖γ s‖) (Icc 0 s) :=
      hnormc.mono (Icc_subset_Icc le_rfl (hs.2.trans ht₁S.1.2))
    obtain ⟨s', hs', hs'eq⟩ := intermediate_value_Icc hs.1 hnormc' ⟨hγ0ε'.le, hgt.le⟩
    have hs'S : s' ∈ S := ⟨⟨hs'.1, hs'.2.trans (hs.2.trans ht₁S.1.2)⟩, hs'eq⟩
    have : t₁ ≤ s' := csInf_le hS_bdd hs'S
    have hlt : s' < t₁ := by
      rcases lt_or_eq_of_le hs'.2 with h | h
      · exact lt_of_lt_of_le h hs.2
      · exfalso; rw [h] at hs'eq; linarith
    linarith
  have hin : ∀ s ∈ Icc 0 t₁, γ s ∈ ball (0 : E) r := fun s hs =>
    mem_ball_zero_iff.mpr (lt_of_le_of_lt (hbefore s hs) hε'r)
  -- `V ∘ γ` is nonincreasing on `[0, t₁]`
  have hanti : AntitoneOn (fun s => V (γ s)) (Icc 0 t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁) ?_ ?_ ?_
    · intro s hs
      exact ((hVd _ (hin s hs)).continuousAt.comp (hγc s hs.1)).continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hasDerivAt_comp_solution (hγ s hs.1.le) (hVd _ (hin s (Ioo_subset_Icc_self hs)))).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hasDerivAt_comp_solution (hγ s hs.1.le) (hVd _ (hin s (Ioo_subset_Icc_self hs)))).deriv]
      exact hdot _ (hin s (Ioo_subset_Icc_self hs))
  have h1 : V (γ t₁) ≤ V (γ 0) := hanti (left_mem_Icc.mpr ht₁0) (right_mem_Icc.mpr ht₁0) ht₁0
  have h2 : V (γ 0) < V x₀ := hδ _ hγ0δ
  have h3 : V x₀ ≤ V (γ t₁) := hmin (mem_sphere_zero_iff_norm.mpr ht₁eq)
  linarith

end ODE
