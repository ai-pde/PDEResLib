import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Contraction.ContractionSemigroup

/-!
# Strongly continuous (`C₀`) semigroups

A **`C₀`-semigroup** on a normed space `X` over `𝕜` (`ℝ` or `ℂ`) is a family `T : ℝ → (X →L[𝕜] X)`
of bounded operators, indexed by `t ≥ 0` (values at `t < 0` are irrelevant), with

* `T 0 = 1` and `T (s + t) = T s * T t` for `s, t ≥ 0`,
* `t ↦ T t x` continuous on `[0, ∞)` for every `x` (strong continuity).

This generalises pde_ai's `ContractionSemigroup.IsContractionSemigroup` (real scalars,
`‖T t‖ ≤ 1`), which embeds through `C0Semigroup.ofContraction`.

## Main definitions

* `C0Semigroup 𝕜 X`: the structure, with a coercion to `ℝ → X →L[𝕜] X`;
* `C0Semigroup.IsBound T M ω`: `‖T t‖ ≤ M e^{ωt}` for `t ≥ 0`;
* `C0Semigroup.rescale T μ`: the rescaled semigroup `e^{−μt} T t`;
* `C0Semigroup.ofContraction`: a pde_ai contraction semigroup as a `C0Semigroup ℝ X`.

## Main statements

* `C0Semigroup.exists_isBound`: on a Banach space every `C₀`-semigroup has an exponential bound
  `‖T t‖ ≤ M e^{ωt}` with `M ≥ 1`, `ω ≥ 0` (uniform boundedness on `[0, 1]`, then the semigroup
  law);
* `C0Semigroup.continuousOn_uncurry`: `(t, x) ↦ T t x` is jointly continuous on `[0, ∞) × X`.
-/

open Filter Topology Set

noncomputable section

/-- A **strongly continuous (`C₀`) semigroup** of bounded operators on `X`, indexed by `t ≥ 0`.
Values at `t < 0` are not constrained. -/
structure C0Semigroup (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] where
  /-- The operators `T t`. -/
  toFun : ℝ → X →L[𝕜] X
  /-- `T 0` is the identity. -/
  map_zero' : toFun 0 = 1
  /-- `T (s + t) = T s T t` for `s, t ≥ 0`. -/
  map_add' : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → toFun (s + t) = toFun s * toFun t
  /-- The orbits `t ↦ T t x` are continuous on `[0, ∞)`. -/
  continuousOn_apply' : ∀ x : X, ContinuousOn (fun t ↦ toFun t x) (Ici 0)

namespace C0Semigroup

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A semigroup is applied as a function of time. -/
instance : CoeFun (C0Semigroup 𝕜 X) fun _ ↦ ℝ → X →L[𝕜] X := ⟨toFun⟩

variable (T : C0Semigroup 𝕜 X)

/-- `T 0` equals one. -/
@[simp] theorem map_zero : T 0 = 1 := T.map_zero'

/-- `T 0 x` equals `x`. -/
theorem map_zero_apply (x : X) : T 0 x = x := by simp

/-- If `0 ≤ s` and `0 ≤ t`, then `T (s + t)` equals `T s * T t`. -/
theorem map_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : T (s + t) = T s * T t :=
  T.map_add' s t hs ht

/-- If `0 ≤ s` and `0 ≤ t`, then `T (s + t) x` equals `T s (T t x)`. -/
theorem map_add_apply {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    T (s + t) x = T s (T t x) := by
  rw [T.map_add hs ht]; rfl

/-- If `0 ≤ s` and `0 ≤ t`, then `T s * T t` equals `T t * T s`. -/
theorem commute {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : T s * T t = T t * T s := by
  rw [← T.map_add hs ht, ← T.map_add ht hs, add_comm]

/-- `fun t ↦ T t x` is continuous on `Ici 0`. -/
theorem continuousOn_apply (x : X) : ContinuousOn (fun t ↦ T t x) (Ici 0) :=
  T.continuousOn_apply' x

/-- Strong continuity at `0`: `T t x → x` as `t → 0⁺`. -/
theorem tendsto_apply_zero (x : X) : Tendsto (fun t ↦ T t x) (𝓝[≥] 0) (𝓝 x) := by
  have h := T.continuousOn_apply x 0 self_mem_Ici
  rwa [ContinuousWithinAt, T.map_zero_apply] at h

/-- Strong continuity at `0` from the right. -/
theorem tendsto_apply_zero' (x : X) : Tendsto (fun t ↦ T t x) (𝓝[>] 0) (𝓝 x) :=
  (T.tendsto_apply_zero x).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

/-- `T.IsBound M ω`: the exponential bound `‖T t‖ ≤ M e^{ωt}` for all `t ≥ 0`. -/
def IsBound (M ω : ℝ) : Prop := ∀ t : ℝ, 0 ≤ t → ‖T t‖ ≤ M * Real.exp (ω * t)

variable {T}

/-- If `T.IsBound M ω` and `0 ≤ t`, then the norm of `T t x` is bounded above by `M * Real.exp (ω
* t) * ‖x‖`. -/
theorem IsBound.norm_apply_le {M ω : ℝ} (h : T.IsBound M ω) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖T t x‖ ≤ M * Real.exp (ω * t) * ‖x‖ :=
  (T t).le_of_opNorm_le (h t ht) x

/-- The constant of an exponential bound is nonnegative. -/
theorem IsBound.nonneg {M ω : ℝ} (h : T.IsBound M ω) : 0 ≤ M := by
  have := h 0 le_rfl
  simp only [mul_zero, Real.exp_zero, mul_one] at this
  exact (norm_nonneg _).trans this

/-- A growth bound stays true with larger constants. -/
theorem IsBound.mono {M M' ω ω' : ℝ} (h : T.IsBound M ω) (hM : M ≤ M') (hω : ω ≤ ω') :
    T.IsBound M' ω' := fun t ht ↦
  (h t ht).trans (mul_le_mul hM (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hω ht))
    (Real.exp_pos _).le (h.nonneg.trans hM))

variable (T)

/-- **Exponential bound.** On a Banach space every `C₀`-semigroup satisfies
`‖T t‖ ≤ M e^{ωt}` for some `M ≥ 1` and `ω ≥ 0`. -/
theorem exists_isBound [CompleteSpace X] : ∃ M ω : ℝ, 1 ≤ M ∧ 0 ≤ ω ∧ T.IsBound M ω := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ t : Icc (0 : ℝ) 1, ‖T t‖ ≤ C := by
    refine banach_steinhaus (g := fun t : Icc (0 : ℝ) 1 ↦ T t) fun x ↦ ?_
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((T.continuousOn_apply x).mono Icc_subset_Ici_self)
    exact ⟨C, fun t ↦ hC t t.property⟩
  set M := max C 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  have hbase : ∀ r ∈ Icc (0 : ℝ) 1, ‖T r‖ ≤ M := fun r hr ↦
    (hC ⟨r, hr⟩).trans (le_max_left _ _)
  have hind : ∀ n : ℕ, ∀ r ∈ Icc (0 : ℝ) 1, ‖T (n + r)‖ ≤ M ^ (n + 1) := by
    intro n
    induction n with
    | zero => intro r hr; simpa using hbase r hr
    | succ n ih =>
      intro r hr
      have h : ((n + 1 : ℕ) : ℝ) + r = 1 + (n + r) := by push_cast; ring
      rw [h, T.map_add zero_le_one (add_nonneg n.cast_nonneg hr.1)]
      calc ‖T 1 * T (n + r)‖ ≤ ‖T 1‖ * ‖T (n + r)‖ := norm_mul_le _ _
        _ ≤ M * M ^ (n + 1) :=
          mul_le_mul (hbase 1 ⟨zero_le_one, le_rfl⟩) (ih r hr) (norm_nonneg _) hM0.le
        _ = M ^ (n + 1 + 1) := by ring
  refine ⟨M, Real.log M, hM1, Real.log_nonneg hM1, fun t ht ↦ ?_⟩
  set n := ⌊t⌋₊
  have hn : (n : ℝ) ≤ t := Nat.floor_le ht
  have hr : t - n ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hn, by linarith [Nat.lt_floor_add_one t]⟩
  have h1 := hind n (t - n) hr
  have e : (n : ℝ) + (t - n) = t := by ring
  rw [e] at h1
  have hMn : M ^ n = Real.exp (n * Real.log M) := by rw [Real.exp_natCast_mul, Real.exp_log hM0]
  calc ‖T t‖ ≤ M ^ (n + 1) := h1
    _ = M * M ^ n := by ring
    _ ≤ M * Real.exp (Real.log M * t) := by
      refine mul_le_mul_of_nonneg_left ?_ hM0.le
      rw [hMn]
      exact Real.exp_le_exp.2 (by nlinarith [Real.log_nonneg hM1])

/-- Joint continuity of `(t, x) ↦ T t x` on `[0, ∞) × X`. -/
theorem continuousOn_uncurry [CompleteSpace X] :
    ContinuousOn (fun p : ℝ × X ↦ T p.1 p.2) (Ici 0 ×ˢ univ) := by
  obtain ⟨M, ω, hM1, hω, hT⟩ := T.exists_isBound
  intro p hp
  have hp1 : 0 ≤ p.1 := hp.1
  set K := M * Real.exp (ω * (p.1 + 1))
  have h2 : Tendsto (fun q : ℝ × X ↦ T q.1 p.2) (𝓝[Ici 0 ×ˢ univ] p) (𝓝 (T p.1 p.2)) :=
    ((T.continuousOn_apply p.2).comp continuousOn_fst
      (fun _ (hq : _ ∈ Ici (0 : ℝ) ×ˢ (univ : Set X)) ↦ hq.1)) p hp
  have h1 : Tendsto (fun q : ℝ × X ↦ T q.1 (q.2 - p.2)) (𝓝[Ici 0 ×ˢ univ] p) (𝓝 0) := by
    have hlim : Tendsto (fun q : ℝ × X ↦ K * ‖q.2 - p.2‖) (𝓝[Ici 0 ×ˢ univ] p) (𝓝 0) := by
      have : Tendsto (fun q : ℝ × X ↦ ‖q.2 - p.2‖) (𝓝 p) (𝓝 0) := by
        have hc : Continuous fun q : ℝ × X ↦ ‖q.2 - p.2‖ :=
          (continuous_snd.sub continuous_const).norm
        simpa using hc.tendsto p
      simpa using (this.const_mul K).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    have hlt : ∀ᶠ q in 𝓝[Ici 0 ×ˢ univ] p, q.1 < p.1 + 1 :=
      nhdsWithin_le_nhds ((continuous_fst.tendsto p).eventually (gt_mem_nhds (by linarith)))
    filter_upwards [self_mem_nhdsWithin, hlt] with q hq hq2
    refine (hT.norm_apply_le hq.1 _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hq2.le hω)) (by linarith)
  have := h1.add h2
  rw [zero_add] at this
  refine this.congr fun q ↦ ?_
  simp [map_sub]

/-- Joint continuity of `(t, x) ↦ T (max t 0) x` on `ℝ × X`: the semigroup extended by the
identity to negative times. -/
theorem continuous_uncurry_max [CompleteSpace X] :
    Continuous fun p : ℝ × X ↦ T (max p.1 0) p.2 :=
  T.continuousOn_uncurry.comp_continuous (f := fun p : ℝ × X ↦ (max p.1 0, p.2)) (by fun_prop)
    fun _ ↦ ⟨mem_Ici.2 (le_max_right _ _), mem_univ _⟩

/-- Continuity of `r ↦ T (a r) (f r)` for continuous `a ≥ 0` and `f`. -/
theorem continuousOn_comp_apply [CompleteSpace X] {a : ℝ → ℝ} {f : ℝ → X} {s : Set ℝ}
    (ha : ContinuousOn a s) (hf : ContinuousOn f s) (has : ∀ r ∈ s, 0 ≤ a r) :
    ContinuousOn (fun r ↦ T (a r) (f r)) s :=
  T.continuousOn_uncurry.comp (ha.prodMk hf) fun r hr ↦ ⟨has r hr, mem_univ _⟩

/-- Continuity of the Duhamel integrand `s ↦ T (t − s) g(s)` on `[0, t]`. -/
theorem continuousOn_sub_apply [CompleteSpace X] {g : ℝ → X} {t : ℝ}
    (hg : ContinuousOn g (Icc 0 t)) : ContinuousOn (fun s ↦ T (t - s) (g s)) (Icc 0 t) :=
  T.continuousOn_comp_apply (continuousOn_const.sub continuousOn_id) hg
    fun _ hs ↦ sub_nonneg.2 hs.2

/-- The rescaled semigroup `t ↦ e^{−μt} T t`. -/
def rescale (μ : ℝ) : C0Semigroup 𝕜 X where
  toFun t := ((Real.exp (-(μ * t)) : ℝ) : 𝕜) • T t
  map_zero' := by simp
  map_add' s t hs ht := by
    have e : -(μ * (s + t)) = -(μ * s) + -(μ * t) := by ring
    rw [e, Real.exp_add, RCLike.ofReal_mul, T.map_add hs ht, smul_mul_smul_comm]
  continuousOn_apply' x := by
    have h : ContinuousOn (fun t : ℝ ↦ ((Real.exp (-(μ * t)) : ℝ) : 𝕜)) (Ici 0) :=
      (RCLike.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousOn
    exact (h.smul (T.continuousOn_apply x)).congr fun t _ ↦ rfl

/-- `T.rescale μ t x` equals `((Real.exp (-(μ * t)) : ℝ) : 𝕜) • T t x`. -/
theorem rescale_apply (μ t : ℝ) (x : X) :
    T.rescale μ t x = ((Real.exp (-(μ * t)) : ℝ) : 𝕜) • T t x := rfl

/-- Rescaling a semigroup by `exp (-μ t)` lowers its growth rate by `μ`. -/
theorem IsBound.rescale {M ω : ℝ} (h : T.IsBound M ω) (μ : ℝ) :
    (T.rescale μ).IsBound M (ω - μ) := by
  intro t ht
  change ‖((Real.exp (-(μ * t)) : ℝ) : 𝕜) • T t‖ ≤ _
  rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(μ * t)) * ‖T t‖ ≤ Real.exp (-(μ * t)) * (M * Real.exp (ω * t)) :=
        mul_le_mul_of_nonneg_left (h t ht) (Real.exp_pos _).le
    _ = M * Real.exp ((ω - μ) * t) := by
        rw [show (ω - μ) * t = ω * t + -(μ * t) by ring, Real.exp_add]; ring

end C0Semigroup

/-! ### pde_ai contraction semigroups -/

namespace C0Semigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A pde_ai contraction semigroup (`ContractionSemigroup.IsContractionSemigroup`) as a real
`C₀`-semigroup. -/
def ofContraction {S : ℝ → X →L[ℝ] X} (hS : ContractionSemigroup.IsContractionSemigroup S) :
    C0Semigroup ℝ X where
  toFun := S
  map_zero' := hS.map_zero
  map_add' s t hs ht := hS.map_add s t hs ht
  continuousOn_apply' := hS.continuousOn

/-- If `ContractionSemigroup.IsContractionSemigroup S`, then `ofContraction hS t` equals `S t`. -/
@[simp] theorem ofContraction_apply {S : ℝ → X →L[ℝ] X}
    (hS : ContractionSemigroup.IsContractionSemigroup S) (t : ℝ) : ofContraction hS t = S t :=
  rfl

/-- A contraction semigroup has growth bound `M = 1`, `ω = 0`. -/
theorem ofContraction_isBound {S : ℝ → X →L[ℝ] X}
    (hS : ContractionSemigroup.IsContractionSemigroup S) : (ofContraction hS).IsBound 1 0 :=
  fun t ht ↦ by simpa using hS.norm_le t ht

end C0Semigroup
