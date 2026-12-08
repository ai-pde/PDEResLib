import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import PDEResearchLib.Toolkit.ODE.Existence.LipschitzGlobalExistence
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.ODE.Contrib.B125.Ref.Methods_ODEMethods_ContinuationCriterion
import PDEResearchLib.Toolkit.ODE.Contrib.B213.Ref.ContinuationRef
import PDEResearchLib.Toolkit.ODE.Contrib.B213.Ref.QuarticAnnulusRef
import PDEResearchLib.Toolkit.ODE.Library.ODEMethods

/-!
# The continuation criterion for ordinary differential equations

Companion to `pde_latex/PDE/Methods/ODEMethods/`.  Let `F : ℝ → E → E` be a (possibly
time-dependent) vector field on a complete normed space, continuous in time and Lipschitz in the
state variable on every closed ball, uniformly on compact time intervals
(`ODEContinuation.IsLocallyLipschitzField F t₀`; every `C¹` autonomous field on a
finite-dimensional space qualifies, `ODEContinuation.isLocallyLipschitzField_of_contDiff`).

* `ODEContinuation.exists_uniform_step` — **(i) local existence with a uniform time step**: on
  a closed ball `closedBall 0 R` and a compact time interval `[t₀, T]` there is a step `h > 0`
  such that from every initial point of the ball and every initial time `s` the equation
  `x' = F t x` has a solution on `[s, s + h]` (Picard–Lindelöf on the ball of radius `1`
  around the initial point).
* `ODEContinuation.glue_Icc` — solutions on adjacent intervals glue.
* `ODEContinuation.eqOn_Icc_of_mem_closedBall` — uniqueness for solutions staying in a ball.
* `ODEContinuation.exists_extension_of_mem_closedBall` — **(ii) the continuation criterion**:
  a solution on `[t₀, T)` whose trajectory stays in a closed ball (equivalently, in a compact
  set: `exists_extension_of_mem_compact`) extends to a solution on `[t₀, T + δ]`, `δ > 0`.
* `ODEContinuation.exists_forall_hasDerivWithinAt_Icc_of_bound`,
  `ODEContinuation.exists_forall_hasDerivWithinAt_Ici_of_bound` — **(iii) global existence
  under an a priori bound**: if every solution on every compact interval `[t₀, T'] ⊆ [t₀, T]`
  with the given initial value is bounded by a constant `R(T)`, then there is a solution on the
  whole half-line `[t₀, ∞)`.  Uniform-bound version:
  `exists_forall_hasDerivWithinAt_Ici_of_forall_norm_le`.
* `ODEContinuation.exists_forall_hasDerivAt_of_linear_growth` — **global solutions on `ℝ`**
  for fields of linear growth (forward solution glued with the time-reversed backward one).
* **(iv) corollaries**: fields of linear growth `‖F t x‖ ≤ a + b ‖x‖` on compact time intervals
  (`exists_forall_hasDerivWithinAt_Ici_of_linear_growth`, via Mathlib's `gronwallBound`),
  autonomous fields (`exists_forall_hasDerivWithinAt_Ici_of_bound_autonomous`,
  `exists_forall_hasDerivWithinAt_Ici_of_linear_growth_autonomous`), and globally Lipschitz
  fields (`exists_forall_hasDerivWithinAt_Ici_of_lipschitzWith`).
-/

open Set Filter Topology Metric
open scoped NNReal

namespace ODEContinuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regularity hypotheses on a time-dependent field `F t x` for times `t ≥ t₀`: continuity in
`t` for each fixed `x`, and Lipschitz continuity in `x` on every closed ball, uniformly on every
compact time interval `[t₀, T]`. -/
structure IsLocallyLipschitzField (F : ℝ → E → E) (t₀ : ℝ) : Prop where
  /-- For every `x : E`, `fun t => F t x` is continuous on `Ici t₀`. -/
  continuousOn : toolkit_field% (@_root_.Library.ODE.IsLocallyLipschitzField.mk E _ F t₀)
  /-- For every `R T : ℝ`, there exists `K : ℝ≥0` such that for every `t ∈ Icc t₀ T`,
  `LipschitzOnWith K (F t) (closedBall 0 R)`. -/
  lipschitz : toolkit_field% (@_root_.Library.ODE.IsLocallyLipschitzField.mk E _ F t₀ continuousOn)

omit [NormedSpace ℝ E] in
/-- Fieldwise conversion to the migrated predicate. -/
theorem IsLocallyLipschitzField.iffGraduateBatchB125LibraryODEContinuationMigrated (F : ℝ → E → E) (t₀ : ℝ) :
    @IsLocallyLipschitzField E _ F t₀ ↔ @_root_.GraduateBatchB125.Library.ODEContinuation.IsLocallyLipschitzField E _ F t₀ :=
  ⟨fun h => ⟨h.continuousOn, h.lipschitz⟩,
   fun h => ⟨h.continuousOn, h.lipschitz⟩⟩

omit [NormedSpace ℝ E] in
/-- An autonomous field which is Lipschitz on every closed ball. -/
theorem isLocallyLipschitzField_of_lipschitzOnBalls {F : E → E}
    (hF : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K F (closedBall 0 R)) (t₀ : ℝ) :
    IsLocallyLipschitzField (fun _ => F) t₀ :=
  (IsLocallyLipschitzField.iffGraduateBatchB125LibraryODEContinuationMigrated _ _).mpr
    (_root_.GraduateBatchB125.Library.ODEContinuation.isLocallyLipschitzField_of_lipschitzOnBalls hF t₀)

/-! ### Neighbourhood lemmas -/

/-! ### Gluing (time-dependent version) -/

/-- **Gluing.**  If `α` solves `x' = F t x` on `[a, b]` and `β` solves it on `[b, c]` with
`α b = β b`, then `γ = α` on `[a, b]`, `γ = β` on `[b, c]` solves it on `[a, c]`. -/
theorem glue_Icc {F : ℝ → E → E} {α β : ℝ → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (F t (α t)) (Icc a b) t)
    (hβ : ∀ t ∈ Icc b c, HasDerivWithinAt β (F t (β t)) (Icc b c) t) (hαβ : α b = β b) :
    ∃ γ : ℝ → E, EqOn γ α (Icc a b) ∧ EqOn γ β (Icc b c) ∧
      ∀ t ∈ Icc a c, HasDerivWithinAt γ (F t (γ t)) (Icc a c) t := by
  set γ : ℝ → E := fun t => if t ≤ b then α t else β t with hγ
  have hγα : EqOn γ α (Icc a b) := fun t ht => by simp [hγ, ht.2]
  have hγβ : EqOn γ β (Icc b c) := by
    intro t ht
    by_cases h : t ≤ b
    · have : t = b := le_antisymm h ht.1
      subst this
      simp [hγ, hαβ]
    · simp [hγ, h]
  refine ⟨γ, hγα, hγβ, fun t ht => ?_⟩
  rcases lt_trichotomy t b with htb | htb | htb
  · have hmem : Icc a b ∈ 𝓝[Icc a c] t := by
      refine mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, htb, ?_⟩
      rintro s ⟨hs1, hs2⟩
      exact ⟨hs2.1, hs1.le⟩
    have h1 : HasDerivWithinAt α (F t (α t)) (Icc a c) t :=
      (hα t ⟨ht.1, htb.le⟩).mono_of_mem_nhdsWithin hmem
    have hev : γ =ᶠ[𝓝[Icc a c] t] α := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htb)] with s hs
      simp [hγ, (mem_Iio.1 hs).le]
    have hγt : γ t = α t := by simp [hγ, htb.le]
    rw [hγt]
    exact h1.congr_of_eventuallyEq hev hγt
  · subst htb
    have h1 : HasDerivWithinAt γ (F t (γ t)) (Icc a t) t := by
      have := (hα t ⟨hab, le_rfl⟩).congr hγα (hγα ⟨hab, le_rfl⟩)
      rwa [hγα ⟨hab, le_rfl⟩]
    have h2 : HasDerivWithinAt γ (F t (γ t)) (Icc t c) t := by
      have := (hβ t ⟨le_rfl, hbc⟩).congr hγβ (hγβ ⟨le_rfl, hbc⟩)
      rwa [hγβ ⟨le_rfl, hbc⟩]
    have := h1.union h2
    rwa [Icc_union_Icc_eq_Icc hab hbc] at this
  · have hmem : Icc b c ∈ 𝓝[Icc a c] t := by
      refine mem_nhdsWithin.2 ⟨Ioi b, isOpen_Ioi, htb, ?_⟩
      rintro s ⟨hs1, hs2⟩
      exact ⟨(mem_Ioi.1 hs1).le, hs2.2⟩
    have h1 : HasDerivWithinAt β (F t (β t)) (Icc a c) t :=
      (hβ t ⟨htb.le, ht.2⟩).mono_of_mem_nhdsWithin hmem
    have hev : γ =ᶠ[𝓝[Icc a c] t] β := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htb)] with s hs
      simp [hγ, not_le.2 (mem_Ioi.1 hs)]
    have hγt : γ t = β t := by simp [hγ, not_le.2 htb]
    rw [hγt]
    exact h1.congr_of_eventuallyEq hev hγt

/-! ### Uniqueness for solutions staying in a ball -/

/-! ### (i) Local existence with a uniform time step -/

section Existence

variable [CompleteSpace E] {F : ℝ → E → E} {t₀ : ℝ}

/-! ### (ii) The continuation criterion -/

/-! ### (iii) Global existence under an a priori bound -/

/-- **Existence on `[t₀, T]` under an a priori bound.**  If every solution on every interval
`[t₀, T'] ⊆ [t₀, T]` with initial value `x₀` is bounded in norm by `R`, then there is a
solution on `[t₀, T]` with initial value `x₀`. -/
theorem exists_forall_hasDerivWithinAt_Icc_of_bound (hF : IsLocallyLipschitzField F t₀) (x₀ : E)
    {T : ℝ} (hT : t₀ ≤ T) {R : ℝ}
    (hbound : ∀ T' ∈ Icc t₀ T, ∀ x : ℝ → E, x t₀ = x₀ →
      (∀ t ∈ Icc t₀ T', HasDerivWithinAt x (F t (x t)) (Icc t₀ T') t) →
      ∀ t ∈ Icc t₀ T', ‖x t‖ ≤ R) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t ∈ Icc t₀ T, HasDerivWithinAt x (F t (x t)) (Icc t₀ T) t := by
  simp only [ODEContinuation.IsLocallyLipschitzField.iffGraduateBatchB125LibraryODEContinuationMigrated] at *
  exact _root_.GraduateBatchB125.Library.ODEContinuation.exists_forall_hasDerivWithinAt_Icc_of_bound hF x₀ hT hbound

/-! ### (iv) Corollaries: linear growth, autonomous fields -/

end Existence


/-! ### Two-sided global existence (time reversal) -/

section TwoSided

variable [CompleteSpace E] {F : ℝ → E → E}

end TwoSided

/-! ### Solutions on `[t₀, ∞)` are genuine solutions at interior times -/

end ODEContinuation
