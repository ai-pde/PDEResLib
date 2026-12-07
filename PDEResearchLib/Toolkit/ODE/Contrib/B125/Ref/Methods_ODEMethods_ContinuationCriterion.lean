import PDEResearchLib.Toolkit.ODE.Contrib.B125.Ref.Methods_ODEMethods_LipschitzGlobalExistence
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import PDEResearchLib.Toolkit.ODE.FlowDifferentiability.Library.FlowDifferentiability
import Mathlib.Analysis.ODE.Gronwall

namespace GraduateBatchB125
open _root_.Library

/-! Reference dependency of batch B125, ported from `PDE/Methods/ODEMethods/ContinuationCriterion.lean`
(snapshot `../archon_harness/reference_data/source/PDE/Methods/ODEMethods/ContinuationCriterion.lean`): only the declarations missing
from the Library are kept, namespaces moved under `Library`.
Reuse rationale: proof cone of the batch B125 theorems (KdV–Burgers travelling waves and the
heteroclinic bore, travelling waves of reaction–diffusion equations, periodic semilinear
comparison, semilinear entire bounds, drift and viscosity maximum principles, the Modica
estimate); it is stated on reference twins (`KdVBurgersRef`, the reference Laplacian), so it
stays in Contrib. -/

namespace Library
open _root_.Library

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
  continuousOn : ∀ x : E, ContinuousOn (fun t => F t x) (Ici t₀)
  /-- For every `R T : ℝ`, there exists `K : ℝ≥0` such that for every `t ∈ Icc t₀ T`,
  `LipschitzOnWith K (F t) (closedBall 0 R)`. -/
  lipschitz : ∀ R T : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc t₀ T, LipschitzOnWith K (F t) (closedBall 0 R)

omit [NormedSpace ℝ E] in
/-- An autonomous field which is Lipschitz on every closed ball. -/
theorem isLocallyLipschitzField_of_lipschitzOnBalls {F : E → E}
    (hF : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K F (closedBall 0 R)) (t₀ : ℝ) :
    IsLocallyLipschitzField (fun _ => F) t₀ where
  continuousOn _ := continuousOn_const
  lipschitz R _ := by
    obtain ⟨K, hK⟩ := hF R
    exact ⟨K, fun _ _ => hK⟩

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

/-- **Uniform local step.**  Given a radius `R` and a time horizon `T`, there is a step
`h ∈ (0, 1]` such that for every initial point `x₀ ∈ closedBall 0 R` and every initial time
`s ∈ [t₀, T]` with `s + h ≤ T`, the equation `x' = F t x` has a solution on `[s, s + h]` with
`x s = x₀`, staying in `closedBall 0 (R + 1)`. -/
theorem exists_uniform_step (hF : IsLocallyLipschitzField F t₀) (R T : ℝ) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ ∀ x₀ ∈ closedBall (0 : E) R, ∀ s ∈ Icc t₀ T, s + h ≤ T →
      ∃ α : ℝ → E, α s = x₀ ∧
        (∀ t ∈ Icc s (s + h), HasDerivWithinAt α (F t (α t)) (Icc s (s + h)) t) ∧
        ∀ t, α t ∈ closedBall (0 : E) (R + 1) := by
  obtain ⟨K, hK⟩ := hF.lipschitz (R + 1) T
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hF.continuousOn 0).mono (Icc_subset_Ici_self : Icc t₀ T ⊆ Ici t₀))
  set L : ℝ≥0 := ⟨max C 0 + K * max (R + 1) 0, by positivity⟩ with hL
  have hLbound : ∀ t ∈ Icc t₀ T, ∀ x ∈ closedBall (0 : E) (R + 1), ‖F t x‖ ≤ L := by
    intro t ht x hx
    have hR : 0 ≤ R + 1 := le_trans dist_nonneg (mem_closedBall.1 hx)
    have h0 : (0 : E) ∈ closedBall (0 : E) (R + 1) := mem_closedBall_self hR
    have h1 : dist (F t x) (F t 0) ≤ K * dist x 0 := (hK t ht).dist_le_mul x hx 0 h0
    rw [dist_eq_norm, dist_zero_right] at h1
    have h2 : ‖F t x‖ ≤ ‖F t x - F t 0‖ + ‖F t 0‖ := norm_le_norm_sub_add _ _
    have h3 : (K : ℝ) * ‖x‖ ≤ K * max (R + 1) 0 :=
      mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.1 hx).trans (le_max_left _ _))
        K.coe_nonneg
    have h4 : ‖F t 0‖ ≤ max C 0 := (hC t ht).trans (le_max_left _ _)
    show ‖F t x‖ ≤ max C 0 + K * max (R + 1) 0
    linarith
  set h : ℝ := 1 / ((L : ℝ) + 1) with hh
  have hpos : 0 < h := by positivity
  have hle1 : h ≤ 1 := by
    rw [hh, div_le_one (by positivity)]
    linarith [L.coe_nonneg]
  refine ⟨h, hpos, hle1, fun x₀ hx₀ s hs hsT => ?_⟩
  have hsub : closedBall x₀ 1 ⊆ closedBall (0 : E) (R + 1) := by
    apply closedBall_subset_closedBall'
    have := mem_closedBall.1 hx₀
    linarith
  have hIcc : Icc s (s + h) ⊆ Icc t₀ T := Icc_subset_Icc hs.1 hsT
  have hm : (L : ℝ) * max (s + h - s) (s - s) ≤ ((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ) := by
    rw [add_sub_cancel_left, sub_self, max_eq_left hpos.le, NNReal.coe_one, NNReal.coe_zero,
      sub_zero, hh, mul_one_div, div_le_one (by positivity)]
    linarith
  have hPL : IsPicardLindelof F (tmin := s) (tmax := s + h) ⟨s, ⟨le_rfl, by linarith⟩⟩ x₀ 1 0 L K :=
    { lipschitzOnWith := fun t ht => (hK t (hIcc ht)).mono hsub
      continuousOn := fun x _ => (hF.continuousOn x).mono (hIcc.trans Icc_subset_Ici_self)
      norm_le := fun t ht x hx => hLbound t (hIcc ht) x (hsub hx)
      mul_max_le := hm }
  obtain ⟨α, hα0, hα, hαball⟩ :=
    ODE.exists_forall_hasDerivWithinAt_Icc_mem_closedBall hPL (mem_closedBall_self le_rfl)
  exact ⟨α, hα0, hα, fun t => hsub (by simpa using hαball t)⟩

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
  set R' : ℝ := max R ‖x₀‖ with hR'
  obtain ⟨h, hpos, hle1, hstep⟩ := exists_uniform_step hF R' (T + 2)
  have key : ∀ n : ℕ, t₀ + n * h ≤ T → ∃ x : ℝ → E, x t₀ = x₀ ∧
      ∀ t ∈ Icc t₀ (t₀ + (n + 1) * h),
        HasDerivWithinAt x (F t (x t)) (Icc t₀ (t₀ + (n + 1) * h)) t := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨α, hα0, hα, -⟩ := hstep x₀ (mem_closedBall_zero_iff.2 (le_max_right _ _)) t₀
        ⟨le_rfl, by linarith⟩ (by linarith)
      refine ⟨α, hα0, ?_⟩
      have : t₀ + ((0 : ℕ) + 1 : ℝ) * h = t₀ + h := by push_cast; ring
      rw [this]
      exact hα
    | succ n ih =>
      intro hn
      have hn' : t₀ + n * h ≤ T := by push_cast at hn; nlinarith
      obtain ⟨x, hx0, hx⟩ := ih hn'
      set b : ℝ := t₀ + (n + 1) * h with hb
      have hbT : b ≤ T := by rw [hb]; push_cast at hn; linarith
      have hbmem : b ∈ Icc t₀ T := ⟨by rw [hb]; nlinarith, hbT⟩
      have hxb : ‖x b‖ ≤ R := hbound b hbmem x hx0 hx b ⟨hbmem.1, le_rfl⟩
      obtain ⟨β, hβ0, hβ, -⟩ := hstep (x b)
        (mem_closedBall_zero_iff.2 (hxb.trans (le_max_left _ _))) b ⟨hbmem.1, by linarith⟩
        (by linarith)
      obtain ⟨γ, hγx, -, hγ⟩ := glue_Icc hbmem.1 (by linarith) hx hβ hβ0.symm
      refine ⟨γ, ?_, ?_⟩
      · rw [hγx ⟨le_rfl, hbmem.1⟩, hx0]
      · have : t₀ + ((n + 1 : ℕ) + 1 : ℝ) * h = b + h := by rw [hb]; push_cast; ring
        rw [this]
        exact hγ
  set n : ℕ := ⌊(T - t₀) / h⌋₊ with hn
  have h1 : (n : ℝ) ≤ (T - t₀) / h := Nat.floor_le (by
    apply div_nonneg <;> linarith)
  have h2 : (T - t₀) / h < n + 1 := Nat.lt_floor_add_one _
  have h1' : t₀ + n * h ≤ T := by
    have := (le_div_iff₀ hpos).1 h1
    linarith
  have h2' : T ≤ t₀ + (n + 1) * h := by
    have := (div_lt_iff₀ hpos).1 h2
    linarith
  obtain ⟨x, hx0, hx⟩ := key n h1'
  exact ⟨x, hx0, fun t ht => (hx t (Icc_subset_Icc_right h2' ht)).mono (Icc_subset_Icc_right h2')⟩

/-! ### (iv) Corollaries: linear growth, autonomous fields -/

end Existence

/-! ### Two-sided global existence (time reversal) -/

/-! ### Solutions on `[t₀, ∞)` are genuine solutions at interior times -/

end ODEContinuation

end Library

end GraduateBatchB125
