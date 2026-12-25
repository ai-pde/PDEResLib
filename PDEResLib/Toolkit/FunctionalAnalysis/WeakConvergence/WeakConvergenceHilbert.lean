import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakConvergenceSequences
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Weak convergence in Hilbert spaces: basic calculus

For a sequence `uⱼ ⇀ u` (`WeakConv.WeakTendsto`, i.e. `ℓ(uⱼ) → ℓ(u)` for every bounded linear
functional `ℓ`) we record:

* the image under a bounded linear operator converges weakly (`WeakTendsto.map`);
* in a Hilbert space weak convergence is equivalent to `⟪uⱼ, ψ⟫ → ⟪u, ψ⟫` for all `ψ`
  (Riesz; `WeakTendsto.tendsto_inner`, `weakTendsto_of_tendsto_inner`);
* weakly convergent sequences are bounded (Banach–Steinhaus; `WeakTendsto.exists_norm_le`);
* weak lower semicontinuity of the norm `‖u‖ ≤ liminf ‖uⱼ‖`
  (`WeakTendsto.norm_le_of_frequently`, `WeakTendsto.norm_le_liminf`);
* weak convergence plus convergence of norms gives strong convergence
  (`WeakTendsto.tendsto_of_tendsto_norm`, `WeakTendsto.tendsto_of_tendsto_norm_sq`).
-/

open Filter Topology
open scoped InnerProductSpace

namespace WeakConv

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- **Bounded linear operators are weakly sequentially continuous**: `uⱼ ⇀ u ⇒ A uⱼ ⇀ A u`. -/
theorem WeakTendsto.map {u : ℕ → X} {u₀ : X} (h : WeakTendsto u u₀) (A : X →L[ℝ] Y) :
    WeakTendsto (fun n => A (u n)) (A u₀) :=
  fun ℓ => h (ℓ.comp A)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Weak convergence tested against inner products. -/
theorem WeakTendsto.tendsto_inner {u : ℕ → H} {u₀ : H} (h : WeakTendsto u u₀) (ψ : H) :
    Tendsto (fun n => ⟪u n, ψ⟫_ℝ) atTop (𝓝 ⟪u₀, ψ⟫_ℝ) := by
  have h1 := h (innerSL ℝ ψ)
  simp only [innerSL_apply_apply] at h1
  simp_rw [← real_inner_comm ψ] at h1
  exact h1

/-- **Riesz**: convergence of all inner products gives weak convergence. -/
theorem weakTendsto_of_tendsto_inner {u : ℕ → H} {u₀ : H}
    (h : ∀ ψ : H, Tendsto (fun n => ⟪u n, ψ⟫_ℝ) atTop (𝓝 ⟪u₀, ψ⟫_ℝ)) : WeakTendsto u u₀ := by
  intro ℓ
  have key : ∀ z : H, ℓ z = ⟪z, (InnerProductSpace.toDual ℝ H).symm ℓ⟫_ℝ := fun z => by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  simp only [key]
  exact h _

/-- **Weakly convergent sequences are bounded** (Banach–Steinhaus). -/
theorem WeakTendsto.exists_norm_le {u : ℕ → H} {u₀ : H} (h : WeakTendsto u u₀) :
    ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun n => innerSL ℝ (u n)) (fun ψ => by
    have ht : Tendsto (fun n => ⟪u n, ψ⟫_ℝ) atTop (𝓝 ⟪u₀, ψ⟫_ℝ) := h.tendsto_inner ψ
    obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).mp
      (Metric.isBounded_range_of_tendsto _ ht)
    exact ⟨C, fun n => by simpa using hC _ (Set.mem_range_self n)⟩)
  exact ⟨C, fun n => by have := hC n; rwa [innerSL_apply_norm] at this⟩

omit [CompleteSpace H] in
/-- **Weak lower semicontinuity of the norm** (frequently form): if `uⱼ ⇀ u` and
`‖uⱼ‖ ≤ c` for infinitely many `j`, then `‖u‖ ≤ c`. -/
theorem WeakTendsto.norm_le_of_frequently {u : ℕ → H} {u₀ : H} (h : WeakTendsto u u₀) {c : ℝ}
    (hc : ∃ᶠ n in atTop, ‖u n‖ ≤ c) : ‖u₀‖ ≤ c := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < ‖u₀‖ := by
    obtain ⟨n, hn⟩ := hc.exists
    exact lt_of_le_of_lt (norm_nonneg _) (lt_of_le_of_lt hn hlt)
  have ht : Tendsto (fun n => ⟪u n, u₀⟫_ℝ) atTop (𝓝 (‖u₀‖ * ‖u₀‖)) := by
    have := h.tendsto_inner u₀
    rwa [real_inner_self_eq_norm_mul_norm] at this
  have hev : ∀ᶠ n in atTop, c * ‖u₀‖ < ⟪u n, u₀⟫_ℝ :=
    ht.eventually_const_lt (by nlinarith)
  obtain ⟨n, hn, hn'⟩ := (hc.and_eventually hev).exists
  have : ⟪u n, u₀⟫_ℝ ≤ c * ‖u₀‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  linarith

/-- **Weak lower semicontinuity of the norm**: `uⱼ ⇀ u ⇒ ‖u‖ ≤ liminf ‖uⱼ‖`. -/
theorem WeakTendsto.norm_le_liminf {u : ℕ → H} {u₀ : H} (h : WeakTendsto u u₀) :
    ‖u₀‖ ≤ liminf (fun n => ‖u n‖) atTop := by
  by_contra hlt
  push Not at hlt
  obtain ⟨M, hM⟩ := h.exists_norm_le
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖u n‖) := isBoundedUnder_of ⟨M, hM⟩
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  have hfreq : ∃ᶠ n in atTop, ‖u n‖ < c :=
    frequently_lt_of_liminf_lt hbdd.isCoboundedUnder_ge hc1
  have := h.norm_le_of_frequently (hfreq.mono fun n hn => hn.le)
  linarith

omit [CompleteSpace H] in
/-- **Weak convergence + convergence of squared norms ⇒ `‖uⱼ - u‖² → 0`.** -/
theorem WeakTendsto.tendsto_norm_sub_sq {u : ℕ → H} {u₀ : H} (h : WeakTendsto u u₀)
    (hn : Tendsto (fun n => ‖u n‖ ^ 2) atTop (𝓝 (‖u₀‖ ^ 2))) :
    Tendsto (fun n => ‖u n - u₀‖ ^ 2) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => ⟪u n, u₀⟫_ℝ) atTop (𝓝 (‖u₀‖ ^ 2)) := by
    have := h.tendsto_inner u₀
    rwa [real_inner_self_eq_norm_sq] at this
  have key : Tendsto (fun n => ‖u n‖ ^ 2 - 2 * ⟪u n, u₀⟫_ℝ + ‖u₀‖ ^ 2) atTop
      (𝓝 (‖u₀‖ ^ 2 - 2 * ‖u₀‖ ^ 2 + ‖u₀‖ ^ 2)) :=
    (hn.sub (hi.const_mul 2)).add tendsto_const_nhds
  have h0 : ‖u₀‖ ^ 2 - 2 * ‖u₀‖ ^ 2 + ‖u₀‖ ^ 2 = 0 := by ring
  rw [h0] at key
  refine key.congr fun n => ?_
  rw [norm_sub_sq_real]

omit [CompleteSpace H] in
/-- **Weak convergence + convergence of norms ⇒ strong convergence.** -/
theorem WeakTendsto.tendsto_of_tendsto_norm {u : ℕ → H} {u₀ : H} (h : WeakTendsto u u₀)
    (hn : Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖u₀‖)) : Tendsto u atTop (𝓝 u₀) := by
  have hsq : Tendsto (fun n => ‖u n - u₀‖ ^ 2) atTop (𝓝 0) :=
    h.tendsto_norm_sub_sq (by simpa using hn.pow 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun n => Real.sqrt (‖u n - u₀‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    hsq.sqrt
  rw [Real.sqrt_zero] at hs
  refine hs.congr fun n => ?_
  exact Real.sqrt_sq (norm_nonneg _)

/-! ## Weak convergence over `𝕜 = ℝ` or `ℂ`, spelled out with functionals

The statements below take weak convergence in the primitive form "`ℓ(uⱼ) → ℓ(u)` for every
`ℓ ∈ H*`" over a general scalar field `𝕜` (`RCLike 𝕜`), so that they apply verbatim to real and
complex Hilbert spaces. -/

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Bounded linear operators are weakly sequentially continuous** (scalar field `𝕜 = ℝ` or `ℂ`):
if `ℓ(uⱼ) → ℓ(u)` for every `ℓ ∈ X*` and `A : X → Y` is bounded linear, then
`ℓ(A uⱼ) → ℓ(A u)` for every `ℓ ∈ Y*`, i.e. `A uⱼ ⇀ A u`. -/
theorem tendsto_clm_map_of_forall_clm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {u : ℕ → X} {u₀ : X}
    (h : ∀ ℓ : X →L[𝕜] 𝕜, Tendsto (fun j => ℓ (u j)) atTop (𝓝 (ℓ u₀))) (A : X →L[𝕜] Y)
    (ℓ : Y →L[𝕜] 𝕜) : Tendsto (fun j => ℓ (A (u j))) atTop (𝓝 (ℓ (A u₀))) :=
  h (ℓ.comp A)

/-- Weak convergence (functional form, scalar field `𝕜`) tested against inner products:
`Re ⟪ψ, uⱼ⟫ → Re ⟪ψ, u⟫`. -/
theorem tendsto_re_inner_of_forall_clm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {u : ℕ → H} {u₀ : H}
    (h : ∀ ℓ : H →L[𝕜] 𝕜, Tendsto (fun j => ℓ (u j)) atTop (𝓝 (ℓ u₀))) (ψ : H) :
    Tendsto (fun j => RCLike.re ⟪ψ, u j⟫_𝕜) atTop (𝓝 (RCLike.re ⟪ψ, u₀⟫_𝕜)) := by
  have h1 := h (innerSL 𝕜 ψ)
  simp only [innerSL_apply_apply] at h1
  exact (RCLike.continuous_re.tendsto _).comp h1

/-- **Weak convergence + convergence of squared norms ⇒ `‖uⱼ − u‖² → 0`** (scalar field
`𝕜 = ℝ` or `ℂ`): `‖uⱼ − u‖² = ‖uⱼ‖² + ‖u‖² − 2 Re ⟪uⱼ, u⟫ → 0`. -/
theorem tendsto_norm_sub_sq_of_forall_clm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {u : ℕ → H} {u₀ : H}
    (h : ∀ ℓ : H →L[𝕜] 𝕜, Tendsto (fun j => ℓ (u j)) atTop (𝓝 (ℓ u₀)))
    (hn : Tendsto (fun j => ‖u j‖ ^ 2) atTop (𝓝 (‖u₀‖ ^ 2))) :
    Tendsto (fun j => ‖u j - u₀‖ ^ 2) atTop (𝓝 0) := by
  have hi : Tendsto (fun j => RCLike.re ⟪u j, u₀⟫_𝕜) atTop (𝓝 (‖u₀‖ ^ 2)) := by
    have h2 := tendsto_re_inner_of_forall_clm h u₀
    rw [inner_self_eq_norm_sq] at h2
    exact h2.congr fun j => inner_re_symm _ _
  have key : Tendsto (fun j => ‖u j‖ ^ 2 - 2 * RCLike.re ⟪u j, u₀⟫_𝕜 + ‖u₀‖ ^ 2) atTop
      (𝓝 (‖u₀‖ ^ 2 - 2 * ‖u₀‖ ^ 2 + ‖u₀‖ ^ 2)) :=
    (hn.sub (hi.const_mul 2)).add tendsto_const_nhds
  have h0 : ‖u₀‖ ^ 2 - 2 * ‖u₀‖ ^ 2 + ‖u₀‖ ^ 2 = 0 := by ring
  rw [h0] at key
  exact key.congr fun j => (norm_sub_sq _ _).symm

end RCLike

end WeakConv
