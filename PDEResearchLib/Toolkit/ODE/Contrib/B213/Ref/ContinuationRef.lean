import Mathlib
import PDEResearchLib.Toolkit.ODE.Library.AutonomousAsymptotics

namespace GraduateBatchB213
open _root_.Library

noncomputable section

/-! Ported for batch B213 from the reference snapshot (`PDE/Methods/ODEMethods/{LipschitzGlobalExistence,ContinuationCriterion,LocallyLipschitzUniqueness}.lean`): only the declarations in the dependency cone of the Liénard uniqueness theorem. Reuse rationale: the reference proof cone behind the B213 contract; it stays in Contrib as a batch-specific port. -/

open Set Filter Topology Metric
open scoped NNReal

/-! ### From `PDE/Methods/ODEMethods/LipschitzGlobalExistence.lean` -/
namespace Library
open _root_.Library
open Set Filter Topology Metric
open scoped NNReal
namespace IsPicardLindelofRef
open _root_.ODE _root_.Library.ODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ x : E} {a r L K : ℝ≥0}
/-- **Picard–Lindelöf with the ball information.**  Under the Picard–Lindelöf hypotheses on the
closed ball `closedBall x₀ a` there is a solution `α` on `[tmin, tmax]` with `α t₀ = x`
(`‖x - x₀‖ ≤ r`) which stays in `closedBall x₀ a` for all `t ∈ [tmin, tmax]`. -/
theorem exists_forall_hasDerivWithinAt_Icc_mem_closedBall
    (hf : IsPicardLindelof f t₀ x₀ a r L K) (hx : x ∈ closedBall x₀ r) :
    ∃ α : ℝ → E, α t₀ = x ∧
      (∀ t ∈ Icc tmin tmax, HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t) ∧
      ∀ t, α t ∈ closedBall x₀ a := by
  obtain ⟨α, hα⟩ := FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, by rw [FunSpace.compProj_val, ← hα, FunSpace.next_apply₀], fun t ht ↦ ?_,
    fun t => α.compProj_mem_closedBall hf.mul_max_le⟩
  apply hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ ht' ↦ α.compProj_mem_closedBall hf.mul_max_le)
    x ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hα]
  rw [FunSpace.compProj_of_mem ht', FunSpace.next_apply]
end IsPicardLindelofRef
namespace ODE
open _root_.Library.ODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- For `t < b`, the interval `[a, b]` is a neighbourhood of `t` within `[t, ∞)`. -/
theorem Icc_mem_nhdsWithin_Ici_of_lt {a b t : ℝ} (hat : a ≤ t) (htb : t < b) :
    Icc a b ∈ 𝓝[Ici t] t := by
  refine mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, htb, ?_⟩
  rintro s ⟨hs1, hs2⟩
  exact ⟨hat.trans hs2, hs1.le⟩
/-- For `a ≤ t < b`, the interval `[a, b]` is a neighbourhood of `t` within `[a, ∞)`. -/
theorem Icc_mem_nhdsWithin_Ici_left_of_lt {a b t : ℝ} (_hat : a ≤ t) (htb : t < b) :
    Icc a b ∈ 𝓝[Ici a] t := by
  refine mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, htb, ?_⟩
  rintro s ⟨hs1, hs2⟩
  exact ⟨hs2, hs1.le⟩
/-- A derivative within `[a, b]` at `t < b` is a derivative within `[t, ∞)`. -/
theorem hasDerivWithinAt_Ici_of_Icc {α : ℝ → E} {α' : E} {a b t : ℝ} (hat : a ≤ t) (htb : t < b)
    (h : HasDerivWithinAt α α' (Icc a b) t) : HasDerivWithinAt α α' (Ici t) t :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt hat htb)
section Lipschitz
variable [CompleteSpace E] {f : E → E} {K : ℝ≥0}
end Lipschitz
end ODE
end Library

/-! ### From `PDE/Methods/ODEMethods/ContinuationCriterion.lean` -/
namespace Library
open _root_.Library
open Set Filter Topology Metric
open scoped NNReal
namespace ODEContinuationRef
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
/-- **Uniqueness.**  Two solutions of `x' = F t x` on `[a, b]` (continuous on `[a, b]`,
right-differentiable on `[a, b)`) which stay in the ball `closedBall 0 R` and agree at `a`
agree on `[a, b]`. -/
theorem eqOn_Icc_of_mem_closedBall {F : ℝ → E → E} {t₀ : ℝ} (hF : IsLocallyLipschitzField F t₀)
    {x y : ℝ → E} {a b R : ℝ} (ha : t₀ ≤ a)
    (hx : ContinuousOn x (Icc a b)) (hx' : ∀ t ∈ Ico a b, HasDerivWithinAt x (F t (x t)) (Ici t) t)
    (hxR : ∀ t ∈ Ico a b, x t ∈ closedBall 0 R)
    (hy : ContinuousOn y (Icc a b)) (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (F t (y t)) (Ici t) t)
    (hyR : ∀ t ∈ Ico a b, y t ∈ closedBall 0 R) (hxy : x a = y a) : EqOn x y (Icc a b) := by
  obtain ⟨K, hK⟩ := hF.lipschitz R b
  exact ODE_solution_unique_of_mem_Icc_right (v := F) (s := fun _ => closedBall 0 R)
    (fun t ht => hK t ⟨ha.trans ht.1, ht.2.le⟩) hx hx' hxR hy hy' hyR hxy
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
    IsPicardLindelofRef.exists_forall_hasDerivWithinAt_Icc_mem_closedBall hPL (mem_closedBall_self le_rfl)
  exact ⟨α, hα0, hα, fun t => hsub (by simpa using hαball t)⟩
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
  -- solutions on `[t₀, t₀ + (n + 1) h]` as long as `t₀ + n h ≤ T`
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
/-- **Global existence under an a priori bound.**  Suppose that for every horizon `T ≥ t₀`
there is a constant `R` bounding every solution with initial value `x₀` on every interval
`[t₀, T'] ⊆ [t₀, T]`.  Then `x' = F t x`, `x t₀ = x₀` has a solution on all of `[t₀, ∞)`. -/
theorem exists_forall_hasDerivWithinAt_Ici_of_bound (hF : IsLocallyLipschitzField F t₀) (x₀ : E)
    (hbound : ∀ T, t₀ ≤ T → ∃ R : ℝ, ∀ T' ∈ Icc t₀ T, ∀ x : ℝ → E, x t₀ = x₀ →
      (∀ t ∈ Icc t₀ T', HasDerivWithinAt x (F t (x t)) (Icc t₀ T') t) →
      ∀ t ∈ Icc t₀ T', ‖x t‖ ≤ R) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt x (F t (x t)) (Ici t₀) t := by
  have key : ∀ T, t₀ ≤ T → ∃ x : ℝ → E, x t₀ = x₀ ∧
      ∀ t ∈ Icc t₀ T, HasDerivWithinAt x (F t (x t)) (Icc t₀ T) t := by
    intro T hT
    obtain ⟨R, hR⟩ := hbound T hT
    exact exists_forall_hasDerivWithinAt_Icc_of_bound hF x₀ hT hR
  choose! x hx0 hx using key
  -- compatibility by uniqueness
  have hcompat : ∀ T₁ T₂, t₀ ≤ T₁ → T₁ ≤ T₂ → EqOn (x T₁) (x T₂) (Icc t₀ T₁) := by
    intro T₁ T₂ hT₁ h12
    have hT₂ : t₀ ≤ T₂ := hT₁.trans h12
    obtain ⟨R, hR⟩ := hbound T₂ hT₂
    have hb1 := hR T₁ ⟨hT₁, h12⟩ (x T₁) (hx0 T₁ hT₁) (hx T₁ hT₁)
    have hb2 := hR T₂ ⟨hT₂, le_rfl⟩ (x T₂) (hx0 T₂ hT₂) (hx T₂ hT₂)
    have hsub : Icc t₀ T₁ ⊆ Icc t₀ T₂ := Icc_subset_Icc_right h12
    refine eqOn_Icc_of_mem_closedBall hF (R := R) (a := t₀) (b := T₁) le_rfl
      (fun t ht => (hx T₁ hT₁ t ht).continuousWithinAt)
      (fun t ht => ODE.hasDerivWithinAt_Ici_of_Icc ht.1 ht.2 (hx T₁ hT₁ t (Ico_subset_Icc_self ht)))
      (fun t ht => mem_closedBall_zero_iff.2 (hb1 t (Ico_subset_Icc_self ht)))
      (fun t ht => ((hx T₂ hT₂ t (hsub ht)).continuousWithinAt).mono hsub)
      (fun t ht => ODE.hasDerivWithinAt_Ici_of_Icc ht.1 (ht.2.trans_le h12)
        (hx T₂ hT₂ t (hsub (Ico_subset_Icc_self ht))))
      (fun t ht => mem_closedBall_zero_iff.2 (hb2 t (hsub (Ico_subset_Icc_self ht))))
      ((hx0 T₁ hT₁).trans (hx0 T₂ hT₂).symm)
  refine ⟨fun t => x (t + 1) t, hx0 (t₀ + 1) (by linarith), fun t ht => ?_⟩
  have ht' : t₀ ≤ t := ht
  have h1 : HasDerivWithinAt (x (t + 2)) (F t (x (t + 2) t)) (Ici t₀) t :=
    (hx (t + 2) (by linarith) t ⟨ht', by linarith⟩).mono_of_mem_nhdsWithin
      (ODE.Icc_mem_nhdsWithin_Ici_left_of_lt ht' (by linarith))
  have hev : (fun s => x (s + 1) s) =ᶠ[𝓝[Ici t₀] t] x (t + 2) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : t < t + 1)),
      self_mem_nhdsWithin] with s hs1 hs2
    have hs2' : t₀ ≤ s := hs2
    exact hcompat (s + 1) (t + 2) (by linarith) (by linarith [mem_Iio.1 hs1]) ⟨hs2', by linarith⟩
  have hteq : x (t + 1) t = x (t + 2) t :=
    hcompat (t + 1) (t + 2) (by linarith) (by linarith) ⟨ht', by linarith⟩
  show HasDerivWithinAt (fun s => x (s + 1) s) (F t (x (t + 1) t)) (Ici t₀) t
  rw [hteq]
  exact h1.congr_of_eventuallyEq hev hteq
end Existence
section TwoSided
variable [CompleteSpace E] {F : ℝ → E → E}
end TwoSided
end ODEContinuationRef
end Library

/-! ### From `PDE/Methods/ODEMethods/LocallyLipschitzUniqueness.lean` -/
namespace Library
open _root_.Library
open Set Metric
open scoped NNReal
namespace LocallyLipschitzODE
open _root_.Library.LocallyLipschitzODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
end LocallyLipschitzODE
end Library

end

end GraduateBatchB213
