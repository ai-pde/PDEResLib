import Mathlib.Algebra.Order.Chebyshev
import PDEResearchLib.KineticTheory.Landau.Implosion.Instance

/-!
# Local well-posedness: Theorem 10.1 (BCGJVY §10.1–10.4)

Part of `KineticTheory/Equations/Landau/Implosion/LocalExistence.lean` (see there for the overview).
The abstract continuation principle `exists_global_of_continuation`; the augmented equation
(10.1) (`augRHS`, `IsAugmentedSolutionOn`, `ykL`); the assumed Theorem 10.1 (`LWPHolds`,
`LandauLocalWellPosed`, `local_wellposed`) and `augmented_global`.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion (div3 velField)

/-! ### The abstract continuation principle -/

/-- **Global existence from local existence, uniqueness and continuation.** `Sol T F` means "`F` is
a solution on `[0, T)`". Assume `Sol` is local in time (depends only on `F` on `[0, T)`, and is
the conjunction of its restrictions), solutions with the same datum agree, short-time solutions
exist, and every solution on a finite `[0, T)` extends to a longer interval. Then some `F` with the
given datum is a solution on every `[0, T)`. -/
theorem exists_global_of_continuation {α : Type*} (Sol : ℝ → (ℝ → α) → Prop) (u₀ : α)
    (hloc : ∀ T F G, (∀ s ∈ Ico 0 T, F s = G s) → Sol T F → Sol T G)
    (hmono : ∀ T T' F, 0 < T' → T' ≤ T → Sol T F → Sol T' F)
    (hunion : ∀ T F, 0 < T → (∀ T', 0 < T' → T' < T → Sol T' F) → Sol T F)
    (huniq : ∀ T F G, Sol T F → Sol T G → F 0 = G 0 → ∀ s ∈ Ico 0 T, F s = G s)
    (hex : ∃ T, 0 < T ∧ ∃ F, Sol T F ∧ F 0 = u₀)
    (hcont : ∀ T, 0 < T → ∀ F, Sol T F → F 0 = u₀ →
      ∃ T', T < T' ∧ ∃ G, Sol T' G ∧ ∀ s ∈ Ico 0 T, G s = F s) :
    ∃ F : ℝ → α, F 0 = u₀ ∧ ∀ T, 0 < T → Sol T F := by
  classical
  -- the set of existence times
  set S : Set ℝ := {T | 0 < T ∧ ∃ F, Sol T F ∧ F 0 = u₀} with hS
  obtain ⟨T₀, hT₀, F₀, hF₀, hF₀0⟩ := hex
  have hT₀S : T₀ ∈ S := ⟨hT₀, F₀, hF₀, hF₀0⟩
  -- the glued function
  let pick : ∀ s : ℝ, (∃ T ∈ S, s < T) → ℝ := fun s h => Classical.choose h
  have pick_spec : ∀ s h, pick s h ∈ S ∧ s < pick s h := fun s h => Classical.choose_spec h
  let sol : ∀ T, T ∈ S → ℝ → α := fun T hT => Classical.choose hT.2
  have sol_spec : ∀ T (hT : T ∈ S), Sol T (sol T hT) ∧ sol T hT 0 = u₀ :=
    fun T hT => Classical.choose_spec hT.2
  let G : ℝ → α := fun s =>
    if h : ∃ T ∈ S, s < T then sol (pick s h) (pick_spec s h).1 s else u₀
  -- any two solutions agree on their common interval
  have agree : ∀ T₁ T₂ F₁ F₂, 0 < T₁ → 0 < T₂ → Sol T₁ F₁ → Sol T₂ F₂ → F₁ 0 = F₂ 0 →
      ∀ s, 0 ≤ s → s < T₁ → s < T₂ → F₁ s = F₂ s := by
    intro T₁ T₂ F₁ F₂ h₁ h₂ hs₁ hs₂ h0 s hs0 hsT₁ hsT₂
    have hm : 0 < min T₁ T₂ := lt_min h₁ h₂
    exact huniq (min T₁ T₂) F₁ F₂ (hmono T₁ _ F₁ hm (min_le_left _ _) hs₁)
      (hmono T₂ _ F₂ hm (min_le_right _ _) hs₂) h0 s ⟨hs0, lt_min hsT₁ hsT₂⟩
  -- `G` agrees with every solution in `S`
  have hG : ∀ T (hT : T ∈ S), ∀ s ∈ Ico 0 T, sol T hT s = G s := by
    intro T hT s hs
    have h : ∃ T ∈ S, s < T := ⟨T, hT, hs.2⟩
    simp only [G, dif_pos h]
    have h1 := pick_spec s h
    exact agree T _ _ _ hT.1 h1.1.1 (sol_spec T hT).1 (sol_spec _ h1.1).1
      ((sol_spec T hT).2.trans (sol_spec _ h1.1).2.symm) s hs.1 hs.2 h1.2
  have hGsol : ∀ T ∈ S, Sol T G := fun T hT => hloc T _ G (hG T hT) (sol_spec T hT).1
  have hG0 : G 0 = u₀ := by
    rw [← hG T₀ hT₀S 0 ⟨le_rfl, hT₀⟩]; exact (sol_spec T₀ hT₀S).2
  refine ⟨G, hG0, ?_⟩
  -- `S` is unbounded
  have hunb : ∀ T, 0 < T → ∃ T' ∈ S, T ≤ T' := by
    by_contra hcon
    push Not at hcon
    obtain ⟨T₁, hT₁, hT₁S⟩ := hcon
    have hbdd : BddAbove S := ⟨T₁, fun T hT => (hT₁S T hT).le⟩
    set Tstar := sSup S
    have hTstar : T₀ ≤ Tstar := le_csSup hbdd hT₀S
    have hpos : 0 < Tstar := lt_of_lt_of_le hT₀ hTstar
    have hsolstar : Sol Tstar G := by
      refine hunion Tstar G hpos fun T' hT' hT'lt => ?_
      obtain ⟨T, hTS, hT'T⟩ := exists_lt_of_lt_csSup ⟨T₀, hT₀S⟩ hT'lt
      exact hmono T T' G hT' hT'T.le (hGsol T hTS)
    obtain ⟨T', hT'gt, G', hG'sol, hG'eq⟩ := hcont Tstar hpos G hsolstar hG0
    have hT'S : T' ∈ S :=
      ⟨by linarith, G', hG'sol, by rw [hG'eq 0 ⟨le_rfl, hpos⟩, hG0]⟩
    linarith [le_csSup hbdd hT'S]
  intro T hT
  obtain ⟨T', hT'S, hTT'⟩ := hunb T hT
  exact hmono T' T G hT hTT' (hGsol T' hT'S)

/-! ### The augmented equation (10.1) -/

section Augmented

variable {γ : ℝ} {hγ : 0 ≤ γ} {hc : LandauCoercive γ} {ht : LandauTrilinear γ} {B : Background}
  {Wt : SpatialWeight} {P : Parameters B (landau γ hγ hc ht)}

/-- The right-hand side of (10.1) at time `s`. -/
def augRHS (H : MacroStability B (landau γ hγ hc ht) Wt P) (B' : Background) (ε₀ gflag : ℝ)
    (W1 : ℝ → MacroField) (s : ℝ) (F : PhaseFn) (X V : Vel 3) : ℝ :=
  -B'.transport F X V - (B'.dM s X V - 3 / 2 * B'.cv) * F X V +
    (B'.eps (landau γ hγ hc ht) ε₀ s)⁻¹ *
      (B'.linColl (landau γ hγ hc ht) s F X V + B'.nonlinColl (landau γ hγ hc ht) s F F X V) -
    (√(B'.M1 s X V))⁻¹ * B'.errorM s X V +
    gflag * B'.FM s (H.K (W1 s + H.A2 W1 s - B'.FE s F)) X V

/-- `F̃` is a classical solution of (10.1) on `[0, T)` (for the sibling `B'`, Knudsen number `ε₀`,
data `W₁` and `g = gflag`): phase-regular at each time, continuous at `s = 0`, and differentiable
in `s` with derivative given by (10.1) on `(0, T)`. -/
def IsAugmentedSolutionOn (H : MacroStability B (landau γ hγ hc ht) Wt P) (B' : Background)
    (ε₀ gflag : ℝ) (W1 : ℝ → MacroField) (T : ℝ) (Ft : ℝ → PhaseFn) : Prop :=
  (∀ s ∈ Ico 0 T, IsPhaseRegular (etaBar B.r) (Ft s)) ∧
  (∀ X V, ContinuousWithinAt (fun τ => Ft τ X V) (Ico 0 T) 0) ∧
  ∀ s ∈ Ioo 0 T, ∀ X V, HasDerivAt (fun τ => Ft τ X V) (augRHS H B' ε₀ gflag W1 s (Ft s) X V) s

/-- `‖F‖_{Y^{k_L}_{η̄}}` at time `s` with the parameter `ν` of `P`. -/
def ykL (Wt : SpatialWeight) (B' : Background) (P : Parameters B (landau γ hγ hc ht)) (s : ℝ)
    (F : PhaseFn) : ℝ :=
  B'.YkNorm Wt s P.ν kL (etaBar B.r) F

variable (H : MacroStability B (landau γ hγ hc ht) Wt P) {B' : Background} {ε₀ gflag : ℝ}
  {W1 : ℝ → MacroField}

/-- The augmented solution property restricts to shorter time intervals. -/
theorem IsAugmentedSolutionOn.mono {T T' : ℝ} {Ft : ℝ → PhaseFn}
    (h : IsAugmentedSolutionOn H B' ε₀ gflag W1 T Ft) (hT : T' ≤ T) :
    IsAugmentedSolutionOn H B' ε₀ gflag W1 T' Ft :=
  ⟨fun s hs => h.1 s ⟨hs.1, lt_of_lt_of_le hs.2 hT⟩,
    fun X V => (h.2.1 X V).mono (Ico_subset_Ico_right hT),
    fun s hs => h.2.2 s ⟨hs.1, lt_of_lt_of_le hs.2 hT⟩⟩

/-- The augmented solution property is invariant under the prescribed equality of solution paths.
-/
theorem IsAugmentedSolutionOn.congr {T : ℝ} {Ft Gt : ℝ → PhaseFn}
    (h : IsAugmentedSolutionOn H B' ε₀ gflag W1 T Ft) (hFG : ∀ s ∈ Ico 0 T, Ft s = Gt s) :
    IsAugmentedSolutionOn H B' ε₀ gflag W1 T Gt := by
  refine ⟨fun s hs => hFG s hs ▸ h.1 s hs, fun X V => ?_, fun s hs X V => ?_⟩
  · by_cases hT : 0 < T
    · exact (h.2.1 X V).congr (fun τ hτ => by rw [hFG τ hτ]) (by rw [hFG 0 ⟨le_rfl, hT⟩])
    · rw [Ico_eq_empty (by simpa using hT)]
      simp [ContinuousWithinAt]
  · have hev : (fun τ => Gt τ X V) =ᶠ[𝓝 s] fun τ => Ft τ X V := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with τ hτ
      rw [hFG τ ⟨hτ.1.le, hτ.2⟩]
    rw [← hFG s ⟨hs.1.le, hs.2⟩]
    exact (h.2.2 s hs X V).congr_of_eventuallyEq hev

/-- Compatible augmented solution properties on all shorter intervals give the solution property
on their union. -/
theorem IsAugmentedSolutionOn.of_forall_lt {T : ℝ} {Ft : ℝ → PhaseFn} (hT : 0 < T)
    (h : ∀ T', 0 < T' → T' < T → IsAugmentedSolutionOn H B' ε₀ gflag W1 T' Ft) :
    IsAugmentedSolutionOn H B' ε₀ gflag W1 T Ft := by
  refine ⟨fun s hs => ?_, fun X V => ?_, fun s hs => ?_⟩
  · exact (h ((s + T) / 2) (by linarith [hs.1, hs.2]) (by linarith [hs.2])).1 s
      ⟨hs.1, by linarith [hs.2]⟩
  · have h1 := (h (T / 2) (by linarith) (by linarith)).2.1 X V
    exact h1.mono_of_mem_nhdsWithin (by
      have : Ico 0 (T / 2) ∈ 𝓝[Ico 0 T] (0 : ℝ) := by
        rw [mem_nhdsWithin]
        exact ⟨Iio (T / 2), isOpen_Iio, by simp; linarith,
          fun x hx => ⟨hx.2.1, hx.1⟩⟩
      exact this)
  · exact (h ((s + T) / 2) (by linarith [hs.1, hs.2]) (by linarith [hs.2])).2.2 s
      ⟨hs.1, by linarith [hs.2]⟩

/-! ### Theorem 10.1 -/

/-- **The content of BCGJVY Theorem 10.1 for given constants** `ζ₁, ζ₂, c, C_b`
(see `LandauLocalWellPosed`). The constants are named (rather than hidden in an existential) so
that the class `‖F̃‖_{Y^{k_L}_{η̄}} ≤ ζ₁` of the regularity and uniform-bound clauses can be
matched with the class of the global solutions built by `augmented_global`. -/
def LWPHolds (H : MacroStability B (landau γ hγ hc ht) Wt P) (ζ₁ ζ₂ c Cb : ℝ) : Prop :=
  0 < ζ₂ ∧ ζ₂ < ζ₁ ∧ ζ₁ < 1 ∧ 0 < c ∧
  (∀ (gflag : ℝ), (gflag = 0 ∨ gflag = 1) → ∀ ε₀, 0 < ε₀ → ε₀ ≤ 1 → ∀ B', B.Sibling B' →
    ∀ W1, IsMacroFamily (etaBar B.r) W1 →
    (gflag = 1 → ∀ s, 0 ≤ s →
      H.X (2 * P.k) P.etaLow (W1 s) < (B'.eps (landau γ hγ hc ht) ε₀ s) ^ (2 / 3 : ℝ)) →
    -- local existence with (10.6)
    (∀ F0, IsPhaseRegular (etaBar B.r) F0 → ykL Wt B' P 0 F0 < ζ₂ →
      ∃ T, 0 < T ∧ ∃ Ft, IsAugmentedSolutionOn H B' ε₀ gflag W1 T Ft ∧ Ft 0 = F0 ∧
        ∀ s ∈ Ico 0 T,
          ykL Wt B' P s (Ft s) ≤ min ζ₁ (Cb * (ykL Wt B' P 0 F0 + ε₀⁻¹ * s))) ∧
    -- uniqueness
    (∀ T Ft Gt, IsAugmentedSolutionOn H B' ε₀ gflag W1 T Ft →
      IsAugmentedSolutionOn H B' ε₀ gflag W1 T Gt → (∀ s ∈ Ico 0 T, ykL Wt B' P s (Ft s) ≤ ζ₁) →
      (∀ s ∈ Ico 0 T, ykL Wt B' P s (Gt s) ≤ ζ₁) → Ft 0 = Gt 0 → ∀ s ∈ Ico 0 T, Ft s = Gt s) ∧
    -- continuation (10.7)
    (∀ T, 0 < T → ∀ Ft, IsAugmentedSolutionOn H B' ε₀ gflag W1 T Ft →
      (∃ ζ < ζ₂, ∀ s ∈ Ico 0 T, ykL Wt B' P s (Ft s) ≤ ζ) →
      ∃ T', T < T' ∧ ∃ Gt, IsAugmentedSolutionOn H B' ε₀ gflag W1 T' Gt ∧
        (∀ s ∈ Ico 0 T', ykL Wt B' P s (Gt s) ≤ ζ₁) ∧ ∀ s ∈ Ico 0 T, Gt s = Ft s) ∧
    -- persistence of regularity (Remark 10.3, §10.2.4–10.2.6)
    (∀ T Ft, IsAugmentedSolutionOn H B' ε₀ gflag W1 T Ft →
      (∀ s ∈ Ico 0 T, ykL Wt B' P s (Ft s) ≤ ζ₁) → ∀ T', T' < T →
      ∃ G : ℝ → PhaseFn, IsRegularFamily (etaBar B.r) G ∧ (∀ s ∈ Icc 0 T', G s = Ft s) ∧
        (IsRotInvariant (Ft 0) → ∀ s, IsRotInvariant (G s)))) ∧
  -- uniform higher-order bounds in space and time over bounded data `F₀` and the ball of
  -- inputs `W₁` (§10.2.5, (10.77), Remark 10.3)
  (∀ (gflag : ℝ), (gflag = 0 ∨ gflag = 1) → ∀ ε₀, 0 < ε₀ → ε₀ ≤ 1 → ∀ B', B.Sibling B' →
    ∀ (n j : ℕ) (T : ℝ) (Min : ℕ → ℝ), ∃ N : ℕ, ∀ M : ℝ, ∃ C : ℝ,
    ∀ F0, IsPhaseRegular (etaBar B.r) F0 → B'.YkNorm Wt 0 P.ν N (etaBar B.r) F0 ≤ M →
    ∀ W1, IsMacroFamily (etaBar B.r) W1 →
    (gflag = 1 → ∀ s, 0 ≤ s →
      H.X (2 * P.k) P.etaLow (W1 s) < (B'.eps (landau γ hγ hc ht) ε₀ s) ^ (2 / 3 : ℝ)) →
    (∀ i < j, ∀ s ∈ Icc 0 T, H.X 0 (etaBar B.r) (iterDtW i W1 s) ≤ Min i) →
    ∀ Ft, IsAugmentedSolutionOn H B' ε₀ gflag W1 T Ft → Ft 0 = F0 →
      (∀ s ∈ Ico 0 T, ykL Wt B' P s (Ft s) ≤ ζ₁) →
      ∀ s ∈ Ioo 0 T, B'.YkNorm Wt s P.ν n (etaBar B.r) (iterDtF j Ft s) ≤ C)

/-- **Hypothesis: BCGJVY Theorem 10.1** (local well-posedness of (10.1), `g ∈ {0, 1}`; BCGJVY
§10.2–10.4). **Assumed, not proved, by user decision** (like Guo's coercivity `LandauCoercive`):
for admissible `(γ, r)` there are `0 < ζ₂ < ζ₁ < 1`, `c > 0`, `C_b` such that (`LWPHolds`)
* (local existence, (10.6)) data `F̃(0) ∈ ⋂ₖ Yᵏ_{η̄}` with `‖F̃(0)‖_{Y^{k_L}_{η̄}} < ζ₂` give a
  solution on some `[0, T)`, `T > 0`, with
  `‖F̃(s)‖_{Y^{k_L}_{η̄}} ≤ min(ζ₁, C_b(‖F̃(0)‖_{Y^{k_L}_{η̄}} + ε₀⁻¹s))`;
* (uniqueness) in the class `‖F̃‖_{Y^{k_L}_{η̄}} ≤ ζ₁`;
* (continuation, (10.7)) a solution on `[0, T)` with `sup ‖F̃‖_{Y^{k_L}_{η̄}} < ζ₂` extends, in the
  class `‖F̃‖_{Y^{k_L}_{η̄}} ≤ ζ₁`, to a longer interval;
* (**persistence of regularity**, Remark 10.3 and §10.2.4–10.2.6; added 2026-11-16) a solution on
  `[0, T)` in the class `≤ ζ₁` is, on every `[0, T']`, `T' < T`, the restriction of a regular
  family `G` (`IsRegularFamily (etaBar B.r) G`: jointly smooth in `(s, X, V)` with locally uniform
  weighted bounds on all `∂_s^j D_{α,β}`; all time orders since 2026-11-17 by user decision, the
  former class with `j ≤ 1` does not make the moments `F_E(G)` smooth in `s`, see
  `rf_FE_family`), rotation invariant if the datum is. Remark 10.3: data in
  `⋂ₖ Yᵏ_{η̄}` give `C^∞` solutions, and the energy estimates of §10.2.4–10.2.5 (10.77) hold in
  every `Yʲ_{η̄}`; rotation invariance follows from uniqueness and the rotation equivariance of
  (10.1). The values of `G` for `s < 0` (a smooth extension, e.g. Seeley's) are an artifact of the
  formalization, whose regularity classes are families on all of `ℝ`;
* (**uniform higher-order bounds**, §10.2.5 (10.77) and Remark 10.3; added 2026-11-16, made
  uniform over bounded data and extended to all time derivatives in integration round 4) for
  every space order `n`, time order `j`, time `T`, bound `M` on the data and bounds `M_i` on the
  lower time derivatives `‖∂_s^i W₁(s)‖_{X⁰_{η̄}}`, `i < j`, of the input on `[0, T]`, there is
  a data order `N` (independent of `M`; corrected 2026-11-17 by user decision: before, `N` could
  depend on `M`, and the clause could not be applied to a datum whose `Yᴺ` norms are finite but not
  bounded uniformly in `N`) such that for every bound `M` there is `C`: every solution on `[0, T)`
  in the class `≤ ζ₁`, from any datum `F̃(0)` with `‖F̃(0)‖_{Y^N_{η̄}} ≤ M` and for any such `W₁`
  in the ball (9.36), has
  `‖∂_s^j F̃(s)‖_{Yⁿ_{η̄}} ≤ C` for `s ∈ (0, T)`. Uniformity in the datum: the energy estimates
  (10.77) depend on `F̃(0)` only through its norms (BCGJVY (10.77); before round 4 the clause was
  `∀ F₀, ∀ n T, ∃ C`, and then the bound function of `system_of_augmented` could not be chosen
  before `Ŵ₁`, since its datum `F̃_m(0) + F_M(W₁(0) + A₂(Ŵ₁)(0))` depends on `Ŵ₁`). Uniformity in
  `W₁`: `W₁` enters (10.1) only through `K_k(W₁ + A₂(W₁))`, bounded by `‖W₁‖_{X⁰_{η_}}`
  (`K_bound`, `A2_bound`, (10.8)); `∂_s^j F̃` involves `∂_s^{j−1}` of this forcing, hence the
  input's time derivatives of order `< j` (`A2_uniform`). Time derivatives are taken only for
  `s > 0` (the values of `F̃` for `s < 0` are unconstrained).

The last two clauses are what §10.2–10.4 and Remark 10.3 provide beyond the statement of
Theorem 10.1; they make the reformulation `system_of_augmented` (solutions of (10.1) are
`IsSystem` families with `SolutionBounds`) and the a priori estimate `augmented_apriori`
derivable (`Construction.lean`; both proved since 2026-11-17; before 2026-11-16 both were not
derivable, the solution class `IsAugmentedSolutionOn` having no time regularity).

For `g = 1` the data `W₁` lie in the ball `‖W₁(s)‖_{X^{2k}_{η_}} < ε_s^{2/3}` of (9.36) (BCGJVY
assume `< ε_s^{2/3} δ₀^{2ℓ}`; only boundedness, (10.8), is used). Solutions are classical
(`IsAugmentedSolutionOn`), cf. BCGJVY Remark 10.3.

For `g = 1` the forcing `F_M(K_k(W₁ + W₂ − F_E(F̃)))` enters through `MacroStability.K`, which is
a linear map with finite-dimensional range of regular radial fields and smoothing
`X⁰_{η_} → X^{2k+6}_{η_}` (`K_finiteRank`, `K_regular`, `K_bound`; BCGJVY Prop. 4.6). (An earlier
caveat, that `K` was an arbitrary map constrained only on radial fields so that the `g = 1` part
failed for pathological `K`, no longer applies.) -/
def LandauLocalWellPosed (H : MacroStability B (landau γ hγ hc ht) Wt P) : Prop :=
  Admissible γ B.r → ∃ ζ₁ ζ₂ c Cb : ℝ, LWPHolds H ζ₁ ζ₂ c Cb

/-- **BCGJVY Theorem 10.1**, from the hypothesis `LandauLocalWellPosed`. -/
theorem local_wellposed (hadm : Admissible γ B.r) (hlwp : LandauLocalWellPosed H) :
    ∃ ζ₁ ζ₂ c Cb : ℝ, LWPHolds H ζ₁ ζ₂ c Cb :=
  hlwp hadm

/-- **Global existence for (10.1) under an a priori bound** (the continuation argument of BCGJVY
§9.4, after (9.40)): if every solution on a finite `[0, T)` from the datum `F̃₀` in the class
`‖F̃‖_{Y^{k_L}_{η̄}} ≤ ζ₁` obeys `‖F̃‖_{Y^{k_L}_{η̄}} ≤ ζ` with `ζ < ζ₂` (Proposition 9.5 provides
this), the solution is global. Proved from the existence, uniqueness and continuation clauses
of Theorem 10.1 (`LWPHolds`, for the constants `ζ₁, ζ₂` of `local_wellposed`) and
`exists_global_of_continuation`. -/
theorem augmented_global {ζ₁ ζ₂ c Cb : ℝ} (hL : LWPHolds H ζ₁ ζ₂ c Cb) :
    ∀ (gflag : ℝ), (gflag = 0 ∨ gflag = 1) → ∀ ε₀, 0 < ε₀ → ε₀ ≤ 1 → ∀ B', B.Sibling B' →
    ∀ W1, IsMacroFamily (etaBar B.r) W1 →
    (gflag = 1 → ∀ s, 0 ≤ s →
      H.X (2 * P.k) P.etaLow (W1 s) < (B'.eps (landau γ hγ hc ht) ε₀ s) ^ (2 / 3 : ℝ)) →
    ∀ F0, IsPhaseRegular (etaBar B.r) F0 → ykL Wt B' P 0 F0 < ζ₂ →
    (∃ ζ < ζ₂, ∀ T, 0 < T → ∀ Ft, IsAugmentedSolutionOn H B' ε₀ gflag W1 T Ft → Ft 0 = F0 →
      (∀ s ∈ Ico 0 T, ykL Wt B' P s (Ft s) ≤ ζ₁) → ∀ s ∈ Ico 0 T, ykL Wt B' P s (Ft s) ≤ ζ) →
    ∃ Ft, Ft 0 = F0 ∧ ∀ T, 0 < T → IsAugmentedSolutionOn H B' ε₀ gflag W1 T Ft ∧
      ∀ s ∈ Ico 0 T, ykL Wt B' P s (Ft s) ≤ ζ₁ := by
  obtain ⟨-, -, -, -, hwp, -⟩ := hL
  intro gflag hg ε₀ hε₀ hε₁ B' hB W1 hW1 hball F0 hF0 hsmall ⟨ζ, hζ, hapriori⟩
  obtain ⟨hex, huniq, hcont, -⟩ := hwp gflag hg ε₀ hε₀ hε₁ B' hB W1 hW1 hball
  let Sol : ℝ → (ℝ → PhaseFn) → Prop := fun T F =>
    IsAugmentedSolutionOn H B' ε₀ gflag W1 T F ∧ ∀ s ∈ Ico 0 T, ykL Wt B' P s (F s) ≤ ζ₁
  obtain ⟨F, hF0, hF⟩ := exists_global_of_continuation Sol F0
    (fun T F G hFG h => ⟨h.1.congr H hFG, fun s hs => hFG s hs ▸ h.2 s hs⟩)
    (fun T T' F _ hT h => ⟨h.1.mono H hT, fun s hs => h.2 s ⟨hs.1, lt_of_lt_of_le hs.2 hT⟩⟩)
    (fun T F hT h => ⟨IsAugmentedSolutionOn.of_forall_lt H hT fun T' h1 h2 => (h T' h1 h2).1,
      fun s hs => (h ((s + T) / 2) (by linarith [hs.1, hs.2]) (by linarith [hs.2])).2 s
        ⟨hs.1, by linarith [hs.2]⟩⟩)
    (fun T F G hF hG h0 => huniq T F G hF.1 hG.1 hF.2 hG.2 h0)
    (by
      obtain ⟨T, hT, Ft, hFt, hFt0, hbd⟩ := hex F0 hF0 hsmall
      exact ⟨T, hT, Ft, ⟨hFt, fun s hs => le_trans (hbd s hs) (min_le_left _ _)⟩, hFt0⟩)
    (fun T hT F hF hF0' => by
      obtain ⟨T', hTT', G, hG, hGb, hGF⟩ :=
        hcont T hT F hF.1 ⟨ζ, hζ, hapriori T hT F hF.1 hF0' hF.2⟩
      exact ⟨T', hTT', G, ⟨hG, hGb⟩, hGF⟩)
  exact ⟨F, hF0, hF⟩

end Augmented

end KineticTheory.Landau.Implosion

end
