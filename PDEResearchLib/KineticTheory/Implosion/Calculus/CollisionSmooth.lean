import PDEResearchLib.KineticTheory.Implosion.CollisionInterface
import PDEResearchLib.Toolkit.Calculus.Differentiation.IteratedFDerivSymmetry
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smoothness of the collision operator on smooth families of Schwartz functions

Part of the kinetic implosion framework (BCGJVY, arXiv 2602.05981). The abstract
`CollisionOperator` only gives bilinearity of `Q` on Schwartz functions and the continuity
estimate `schwartz_continuous` (every Schwartz seminorm of `Q(f, g)` is bounded by a product of
finitely many Schwartz seminorms of `f` and of `g`). Mathlib's `SchwartzMap` is not a normed
space, so smoothness of `p ↦ Q(f p, g p)` cannot be phrased as `ContDiff` into `𝓢`; instead we
work with explicit seminorm bounds.

* `IsSchwartzFamily f` (over a parameter space `P`): `(p, v) ↦ f p v` is `C^∞` on `P × ℝ³` and
  for all `k, n` the weighted joint derivatives `‖v‖ᵏ ‖∇ⁿ_{(p,v)} f(p, v)‖` are bounded uniformly
  in `v` and locally uniformly in `p`.
* `IsSchwartzFamily.isSchwartzFn`: each slice `f p` is Schwartz; `IsSchwartzFamily.dfam`: the
  derivative `∂_z f` along any direction `z ∈ P × ℝ³` is again a Schwartz family;
  `IsSchwartzFamily.translate`: `(p, v) ↦ f p (· + v − v₀)` is a Schwartz family over `P × ℝ³`.
* `IsSchwartzFamily.taylor`: the first-order Taylor remainder in `p` is `O(‖p − p₀‖²)` in every
  Schwartz seminorm.
* `CollisionOperator.hasFDerivAt_collision` (**Leibniz rule**): for Schwartz families `f, g` over a
  finite-dimensional `P`, `H(p, v) = Q(f p, g p)(v)` has derivative
  `DH(p, v) z = Q(∂_z f(p), g p)(v) + Q(f p, ∂_z g(p))(v)`, `z ∈ P × ℝ³` (the `ℝ³`-part of `z`
  uses the translation invariance of `Q`).
* `CollisionOperator.contDiff_collision`: `H` is jointly `C^∞` on `P × ℝ³`.
* `CollisionOperator.collision_seminorm_locUnif`: the Schwartz seminorms of `Q(f p, g p)` are
  locally uniform in `p`.

The specialisation to `nonlinColl`/`linColl` is in `CollisionSmoothPhase.lean`.
-/

open Metric Filter Topology Set
open scoped ContDiff SchwartzMap

noncomputable section

namespace KineticTheory.Implosion

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ### Smooth families of Schwartz functions -/

/-- The joint function `(p, v) ↦ f p v` of a family. -/
def jointFn (f : P → Vel 3 → ℝ) : P × Vel 3 → ℝ := fun q => f q.1 q.2

/-- **A smooth family of Schwartz functions** over the parameter space `P`: jointly `C^∞`, with
all weighted joint derivatives `‖v‖ᵏ ‖∇ⁿ_{(p,v)} f(p, v)‖` bounded uniformly in `v` and locally
uniformly in `p`. -/
def IsSchwartzFamily (f : P → Vel 3 → ℝ) : Prop :=
  ContDiff ℝ ∞ (jointFn f) ∧
  ∀ (k n : ℕ) (p₀ : P), ∃ C : ℝ, ∀ᶠ p in 𝓝 p₀, ∀ v : Vel 3,
    ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (jointFn f) (p, v)‖ ≤ C

/-- The derivative family `∂_z f(p)(w) = Df(p, w) z` along a direction `z ∈ P × ℝ³`. -/
def dfam (f : P → Vel 3 → ℝ) (z : P × Vel 3) : P → Vel 3 → ℝ :=
  fun p w => fderiv ℝ (jointFn f) (p, w) z

/-- `∂_v`-derivatives of a slice are restrictions of the joint derivatives. -/
theorem norm_iteratedFDeriv_slice_le {G : P × Vel 3 → ℝ} (hG : ContDiff ℝ ∞ G) (n : ℕ) (p : P)
    (w : Vel 3) : ‖iteratedFDeriv ℝ n (fun u => G (p, u)) w‖ ≤ ‖iteratedFDeriv ℝ n G (p, w)‖ := by
  have e : (fun u => G (p, u)) =
      (fun x => G ((p, 0) + x)) ∘ ContinuousLinearMap.inr ℝ P (Vel 3) := by
    funext u; simp
  have hG' : ContDiff ℝ ∞ (fun x => G ((p, 0) + x)) := hG.comp (contDiff_const.add contDiff_id)
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hG' w (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ∏ _i : Fin n, ‖ContinuousLinearMap.inr ℝ P (Vel 3)‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ =>
      ContinuousLinearMap.norm_inr_le_one ℝ P (Vel 3)
  have h2 : (p, (0 : Vel 3)) + ContinuousLinearMap.inr ℝ P (Vel 3) w = (p, w) := by simp
  rw [h2]
  exact mul_le_of_le_one_right (norm_nonneg _) h1

/-! ### Directional derivatives and the second-order Taylor bound -/

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `D²Ψ(x)(a, b) = ∂_a ∂_b Ψ(x)`. -/
theorem fderiv_fderiv_apply_eq_fderiv_apply {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (x a b : E) :
    fderiv ℝ (fderiv ℝ Ψ) x a b = fderiv ℝ (fun y => fderiv ℝ Ψ y b) x a := by
  have hD : Differentiable ℝ (fderiv ℝ Ψ) :=
    (hΨ.fderiv_right (m := ∞) le_rfl).differentiable (by simp)
  rw [fderiv_clm_apply (hD _) (differentiableAt_const b)]
  simp

/-- `∂_a (c Ψ) = c ∂_a Ψ`. -/
theorem fderiv_const_mul_apply {Ψ : E → ℝ} (hΨ : Differentiable ℝ Ψ) (c : ℝ) (a x : E) :
    fderiv ℝ (fun y => c * Ψ y) x a = c * fderiv ℝ Ψ x a := by
  simp only [fderiv_const_mul (hΨ x) c, smul_apply, smul_eq_mul]

/-- **Second-order Taylor bound**: if `|∂_a ∂_b Ψ| ≤ M ‖a‖ ‖b‖` on a convex set `S`, then
`|Ψ(q) − Ψ(q₀) − DΨ(q₀)(q − q₀)| ≤ M ‖q − q₀‖²` for `q₀, q ∈ S`. -/
theorem abs_taylor_le {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {S : Set E} (hS : Convex ℝ S) {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ S, ∀ a b, |fderiv ℝ (fun y => fderiv ℝ Ψ y b) x a| ≤ M * ‖a‖ * ‖b‖) {q₀ q : E}
    (h₀ : q₀ ∈ S) (h : q ∈ S) :
    |Ψ q - Ψ q₀ - fderiv ℝ Ψ q₀ (q - q₀)| ≤ M * ‖q - q₀‖ ^ 2 := by
  have hD1 : Differentiable ℝ Ψ := hΨ.differentiable (by simp)
  have hD2 : Differentiable ℝ (fderiv ℝ Ψ) :=
    (hΨ.fderiv_right (m := ∞) le_rfl).differentiable (by simp)
  have hn : ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ Ψ) x‖ ≤ M := by
    intro x hx
    refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun a => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
    rw [fderiv_fderiv_apply_eq_fderiv_apply hΨ, Real.norm_eq_abs]
    exact hM x hx a b
  have h1 : ∀ x ∈ S, ‖fderiv ℝ Ψ x - fderiv ℝ Ψ q₀‖ ≤ M * ‖x - q₀‖ := fun x hx =>
    hS.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hD2 y) hn h₀ hx
  set G : E → ℝ := fun x => Ψ x - fderiv ℝ Ψ q₀ x with hGdef
  have hG : ∀ x, HasFDerivAt G (fderiv ℝ Ψ x - fderiv ℝ Ψ q₀) x := fun x =>
    (hD1 x).hasFDerivAt.sub (fderiv ℝ Ψ q₀).hasFDerivAt
  have hseg : segment ℝ q₀ q ⊆ S := hS.segment_subset h₀ h
  have hb : ∀ x ∈ segment ℝ q₀ q, ‖fderiv ℝ G x‖ ≤ M * ‖q - q₀‖ := by
    intro x hx
    rw [(hG x).fderiv]
    exact (h1 x (hseg hx)).trans (by gcongr; exact norm_sub_le_of_mem_segment hx)
  have h2 := (convex_segment q₀ q).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (hG x).differentiableAt) hb (left_mem_segment ℝ q₀ q) (right_mem_segment ℝ q₀ q)
  have e : G q - G q₀ = Ψ q - Ψ q₀ - fderiv ℝ Ψ q₀ (q - q₀) := by
    simp only [hGdef, map_sub]; ring
  rw [e, Real.norm_eq_abs] at h2
  calc _ ≤ M * ‖q - q₀‖ * ‖q - q₀‖ := h2
    _ = M * ‖q - q₀‖ ^ 2 := by ring

end Taylor

/-- Iterated `v`-derivatives of a slice as iterated derivatives of the joint function. -/
theorem iteratedFDeriv_slice_apply {G : P × Vel 3 → ℝ} (hG : ContDiff ℝ ∞ G) (n : ℕ)
    (m : Fin n → Vel 3) (p : P) (w : Vel 3) :
    iteratedFDeriv ℝ n (fun u => G (p, u)) w m =
      iteratedFDeriv ℝ n G (p, w) (fun i => ContinuousLinearMap.inr ℝ P (Vel 3) (m i)) := by
  have e : (fun u => G (p, u)) =
      (fun x => G ((p, 0) + x)) ∘ ContinuousLinearMap.inr ℝ P (Vel 3) := by
    funext u; simp
  have hG' : ContDiff ℝ ∞ (fun x => G ((p, 0) + x)) := hG.comp (contDiff_const.add contDiff_id)
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hG' w (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_left]
  simp

namespace IsSchwartzFamily

variable {f g : P → Vel 3 → ℝ}

/-- If `IsSchwartzFamily f`, then `jointFn f` is smooth. -/
theorem contDiff (hf : IsSchwartzFamily f) : ContDiff ℝ ∞ (jointFn f) := hf.1

/-- Slices are smooth. -/
theorem contDiff_slice (hf : IsSchwartzFamily f) (p : P) : ContDiff ℝ ∞ (f p) :=
  hf.1.comp (contDiff_const.prodMk contDiff_id)

/-- The slice bound at a point. -/
theorem slice_bound (hf : IsSchwartzFamily f) (k n : ℕ) (p₀ : P) :
    ∃ C : ℝ, ∀ᶠ p in 𝓝 p₀, ∀ v : Vel 3, ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (f p) v‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.2 k n p₀
  refine ⟨C, hC.mono fun p hp v => le_trans ?_ (hp v)⟩
  gcongr
  exact norm_iteratedFDeriv_slice_le hf.1 n p v

/-- Each slice of a Schwartz family is a Schwartz function. -/
theorem isSchwartzFn (hf : IsSchwartzFamily f) (p : P) : IsSchwartzFn (f p) := by
  refine ⟨⟨f p, (hf.contDiff_slice p), fun k n => ?_⟩, rfl⟩
  obtain ⟨C, hC⟩ := hf.slice_bound k n p
  exact ⟨C, hC.self_of_nhds⟩

/-- Derivative families of Schwartz families are Schwartz families. -/
theorem dfam (hf : IsSchwartzFamily f) (z : P × Vel 3) : IsSchwartzFamily (dfam f z) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ (jointFn f)) := hf.1.fderiv_right (m := ∞) le_rfl
  refine ⟨hd.clm_apply contDiff_const, fun k n p₀ => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k (n + 1) p₀
  refine ⟨‖z‖ * C, hC.mono fun p hp v => ?_⟩
  have h1 : ‖iteratedFDeriv ℝ n (jointFn (Implosion.dfam f z)) (p, v)‖ ≤
      ‖z‖ * ‖iteratedFDeriv ℝ (n + 1) (jointFn f) (p, v)‖ := by
    rw [← norm_iteratedFDeriv_fderiv]
    exact norm_iteratedFDeriv_clm_apply_const (f := fderiv ℝ (jointFn f)) hd.contDiffAt
      (by exact_mod_cast le_top)
  calc ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (jointFn (Implosion.dfam f z)) (p, v)‖
      ≤ ‖v‖ ^ k * (‖z‖ * ‖iteratedFDeriv ℝ (n + 1) (jointFn f) (p, v)‖) := by gcongr
    _ = ‖z‖ * (‖v‖ ^ k * ‖iteratedFDeriv ℝ (n + 1) (jointFn f) (p, v)‖) := by ring
    _ ≤ ‖z‖ * C := by gcongr; exact hp v

/-- **Taylor remainder in every Schwartz seminorm**: for `p` near `p₀`,
`sup_w ‖w‖ᵏ ‖∇ⁿ_w [f p − f p₀ − ∂_{(p−p₀, 0)} f(p₀)](w)‖ ≤ C ‖p − p₀‖²`. -/
theorem taylor (hf : IsSchwartzFamily f) (k n : ℕ) (p₀ : P) :
    ∃ C : ℝ, ∀ᶠ p in 𝓝 p₀, ∀ w : Vel 3,
      ‖w‖ ^ k * ‖iteratedFDeriv ℝ n (f p - f p₀ - Implosion.dfam f (p - p₀, 0) p₀) w‖ ≤
        C * ‖p - p₀‖ ^ 2 := by
  set J := jointFn f with hJ
  have hJs : ContDiff ℝ ∞ J := hf.1
  obtain ⟨C, hC⟩ := hf.2 k (n + 2) p₀
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hC
  set C' := max C 0
  refine ⟨C', Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun p hp w => ?_⟩⟩
  set h : P × Vel 3 := (p - p₀, 0) with hh
  set A := iteratedFDeriv ℝ n (f p - f p₀ - Implosion.dfam f h p₀) w
  have hslice : ∀ p', f p' = fun u => J (p', u) := fun p' => rfl
  have hdf : Implosion.dfam f h p₀ = fun u => fderiv ℝ J (p₀, u) h := rfl
  have hcd : ∀ p', ContDiff ℝ ∞ (f p') := hf.contDiff_slice
  have hcdd : ContDiff ℝ ∞ (Implosion.dfam f h p₀) := (hf.dfam h).contDiff_slice p₀
  have key : ∀ m : Fin n → Vel 3, ‖(‖w‖ ^ k • A) m‖ ≤ C' * ‖p - p₀‖ ^ 2 * ∏ i, ‖m i‖ := by
    intro m
    set L : Fin n → P × Vel 3 := fun i => ContinuousLinearMap.inr ℝ P (Vel 3) (m i) with hL
    set Ψ := fun x => iteratedFDeriv ℝ n J x L with hΨ
    have hΨs : ContDiff ℝ ∞ Ψ := PDEResLib.contDiff_iteratedFDeriv_apply hJs n L
    have eA : A m = Ψ (p, w) - Ψ (p₀, w) - fderiv ℝ Ψ (p₀, w) h := by
      simp only [A]
      have hle : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
      have h1 : ContDiffAt ℝ n (f p - f p₀) w := (((hcd p).sub (hcd p₀)).of_le hle).contDiffAt
      rw [iteratedFDeriv_sub_apply h1 (hcdd.of_le hle).contDiffAt,
        iteratedFDeriv_sub_apply ((hcd p).of_le hle).contDiffAt ((hcd p₀).of_le hle).contDiffAt]
      simp only [sub_apply]
      rw [hslice p, hslice p₀, hdf, iteratedFDeriv_slice_apply hJs,
        iteratedFDeriv_slice_apply hJs,
        iteratedFDeriv_slice_apply ((hJs.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const),
        PDEResLib.iteratedFDeriv_fderiv_apply_comm (hJs.contDiffAt.of_le (mod_cast le_top))]
    set c := ‖w‖ ^ k
    set Ψ' : P × Vel 3 → ℝ := fun x => c * Ψ x with hΨ'
    have hΨ's : ContDiff ℝ ∞ Ψ' := contDiff_const.mul hΨs
    have hd1 : Differentiable ℝ Ψ := hΨs.differentiable (by simp)
    have hd2 : ∀ b, Differentiable ℝ (fun y => fderiv ℝ Ψ y b) := fun b =>
      ((hΨs.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).differentiable (by simp)
    set S : Set (P × Vel 3) := ball p₀ ε ×ˢ {w}
    have hS : Convex ℝ S := (convex_ball p₀ ε).prod (convex_singleton w)
    have hM0 : 0 ≤ C' * ∏ i, ‖m i‖ := mul_nonneg (le_max_right _ _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have hM : ∀ x ∈ S, ∀ a b,
        |fderiv ℝ (fun y => fderiv ℝ Ψ' y b) x a| ≤ (C' * ∏ i, ‖m i‖) * ‖a‖ * ‖b‖ := by
      intro x hx a b
      obtain ⟨hx1, hx2⟩ := hx
      rw [Set.mem_singleton_iff] at hx2
      have e1 : fderiv ℝ (fun y => fderiv ℝ Ψ' y b) x a =
          c * iteratedFDeriv ℝ (n + 2) J x (Fin.cons a (Fin.cons b L)) := by
        simp_rw [hΨ', fderiv_const_mul_apply hd1]
        rw [fderiv_const_mul_apply (hd2 b), PDEResLib.iteratedFDeriv_succ_apply_cons
          (hJs.differentiable_iteratedFDeriv (mod_cast WithTop.coe_lt_top _) _)]
        congr 3
        funext y
        rw [PDEResLib.iteratedFDeriv_succ_apply_cons
          (hJs.differentiable_iteratedFDeriv (mod_cast WithTop.coe_lt_top _) _)]
      rw [e1, abs_mul, abs_of_nonneg (by positivity), ← Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ _)
        (by positivity)).trans ?_
      have hprod : ∏ i, ‖(Fin.cons a (Fin.cons b L) : Fin (n + 2) → P × Vel 3) i‖ =
          ‖a‖ * (‖b‖ * ∏ i, ‖m i‖) := by
        simp [Fin.prod_univ_succ, hL]
      rw [hprod]
      have hxe : x = (x.1, w) := Prod.ext rfl hx2
      have hb' : c * ‖iteratedFDeriv ℝ (n + 2) J x‖ ≤ C' := by
        rw [hxe]; exact (hball x.1 hx1 w).trans (le_max_left _ _)
      calc c * (‖iteratedFDeriv ℝ (n + 2) J x‖ * (‖a‖ * (‖b‖ * ∏ i, ‖m i‖)))
          = (c * ‖iteratedFDeriv ℝ (n + 2) J x‖) * (‖a‖ * ‖b‖ * ∏ i, ‖m i‖) := by ring
        _ ≤ C' * (‖a‖ * ‖b‖ * ∏ i, ‖m i‖) := by gcongr
        _ = _ := by ring
    have hmem₀ : ((p₀, w) : P × Vel 3) ∈ S := ⟨mem_ball_self hε, rfl⟩
    have hmem : ((p, w) : P × Vel 3) ∈ S := ⟨hp, rfl⟩
    have T := abs_taylor_le hΨ's hS hM0 hM hmem₀ hmem
    have hq : ((p, w) : P × Vel 3) - (p₀, w) = h := by simp [hh]
    have hnq : ‖h‖ = ‖p - p₀‖ := by simp [hh]
    rw [hq, hnq] at T
    have eT : Ψ' (p, w) - Ψ' (p₀, w) - fderiv ℝ Ψ' (p₀, w) h = c * A m := by
      rw [eA]
      have : fderiv ℝ Ψ' (p₀, w) h = c * fderiv ℝ Ψ (p₀, w) h :=
        fderiv_const_mul_apply hd1 c h (p₀, w)
      rw [this]; simp only [hΨ']; ring
    rw [eT] at T
    rw [smul_apply, smul_eq_mul, Real.norm_eq_abs]
    calc |c * A m| ≤ C' * (∏ i, ‖m i‖) * ‖p - p₀‖ ^ 2 := T
      _ = _ := by ring
  have hA := ContinuousMultilinearMap.opNorm_le_bound (f := ‖w‖ ^ k • A)
    (by positivity) key
  rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hA

end IsSchwartzFamily

/-- `(a + b)ᵏ ≤ 2ᵏ (aᵏ + bᵏ)` for `a, b ≥ 0`. -/
theorem add_pow_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  rcases le_total a b with h | h
  · calc (a + b) ^ k ≤ (2 * b) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = 2 ^ k * b ^ k := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  · calc (a + b) ^ k ≤ (2 * a) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = 2 ^ k * a ^ k := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

/-- The translated family `(p, v) ↦ f p (· + (v − v₀))` over `P × ℝ³`. -/
def transFam (f : P → Vel 3 → ℝ) (v₀ : Vel 3) : P × Vel 3 → Vel 3 → ℝ :=
  fun q w => f q.1 (w + (q.2 - v₀))

/-- The linear part `((p, v), w) ↦ (p, w + v)` of the translation. -/
def transLin : (P × Vel 3) × Vel 3 →L[ℝ] P × Vel 3 :=
  ((ContinuousLinearMap.fst ℝ P (Vel 3)).comp (ContinuousLinearMap.fst ℝ (P × Vel 3) (Vel 3))).prod
    (ContinuousLinearMap.snd ℝ (P × Vel 3) (Vel 3) +
      (ContinuousLinearMap.snd ℝ P (Vel 3)).comp (ContinuousLinearMap.fst ℝ (P × Vel 3) (Vel 3)))

/-- `jointFn (transFam f v₀)` equals `(fun y => jointFn f (y + (0, -v₀))) ∘ transLin`. -/
theorem jointFn_transFam (f : P → Vel 3 → ℝ) (v₀ : Vel 3) :
    jointFn (transFam f v₀) = (fun y => jointFn f (y + (0, -v₀))) ∘ transLin := by
  funext x
  simp only [jointFn, transFam, Function.comp_apply, transLin, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_comp, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Prod.fst_add, Prod.snd_add, add_zero]
  congr 1
  abel

namespace IsSchwartzFamily

variable {f g : P → Vel 3 → ℝ}

/-- **Translated families**: `(p, v) ↦ f p (· + (v − v₀))` is a Schwartz family over `P × ℝ³`. -/
theorem translate (hf : IsSchwartzFamily f) (v₀ : Vel 3) :
    IsSchwartzFamily (transFam f v₀) := by
  set J := jointFn f
  have hJc : ContDiff ℝ ∞ (fun y => J (y + ((0 : P), -v₀))) :=
    hf.1.comp (contDiff_id.add contDiff_const)
  refine ⟨by rw [jointFn_transFam]; exact hJc.comp (transLin (P := P)).contDiff, fun k n q₁ => ?_⟩
  obtain ⟨C1, hC1⟩ := hf.2 k n q₁.1
  obtain ⟨C0, hC0⟩ := hf.2 0 n q₁.1
  set R := ‖q₁.2 - v₀‖ + 1
  have hR : ∀ᶠ q : P × Vel 3 in 𝓝 q₁, ‖q.2 - v₀‖ ≤ R := by
    have : ∀ᶠ q : P × Vel 3 in 𝓝 q₁, dist q.2 q₁.2 < 1 :=
      (continuous_snd.tendsto q₁).eventually (Metric.ball_mem_nhds q₁.2 one_pos)
    refine this.mono fun q hq => ?_
    have h1 := norm_sub_le_norm_sub_add_norm_sub q.2 q₁.2 v₀
    rw [dist_eq_norm] at hq
    simp only [R]; linarith
  have hfst : ∀ {Pr : P → Prop}, (∀ᶠ p in 𝓝 q₁.1, Pr p) → ∀ᶠ q : P × Vel 3 in 𝓝 q₁, Pr q.1 :=
    fun h => (continuous_fst.tendsto q₁).eventually h
  refine ⟨2 ^ k * (C1 + R ^ k * C0) * ‖(transLin : (P × Vel 3) × Vel 3 →L[ℝ] P × Vel 3)‖ ^ n,
    ((hfst hC1).and ((hfst hC0).and hR)).mono fun q hq w => ?_⟩
  obtain ⟨h1, h0, hRq⟩ := hq
  set u := w + (q.2 - v₀)
  have hpt : transLin ((q, w) : (P × Vel 3) × Vel 3) + ((0 : P), -v₀) = (q.1, u) := by
    simp only [transLin, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Prod.mk_add_mk, add_zero, u]
    congr 1; abel
  have hD : ‖iteratedFDeriv ℝ n (jointFn (transFam f v₀)) (q, w)‖ ≤
      ‖iteratedFDeriv ℝ n J (q.1, u)‖ * ‖(transLin : (P × Vel 3) × Vel 3 →L[ℝ] P × Vel 3)‖ ^ n := by
    rw [jointFn_transFam, ContinuousLinearMap.iteratedFDeriv_comp_right _ hJc _
      (by exact_mod_cast le_top), iteratedFDeriv_comp_add_right, hpt]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
    simp
  have hw : ‖w‖ ≤ ‖u‖ + R := by
    have : w = u - (q.2 - v₀) := by simp [u]
    rw [this]; exact (norm_sub_le _ _).trans (by linarith)
  have hwk : ‖w‖ ^ k ≤ 2 ^ k * (‖u‖ ^ k + R ^ k) :=
    (pow_le_pow_left₀ (norm_nonneg _) hw k).trans
      (add_pow_le_two_pow (norm_nonneg _) (by positivity) k)
  have hb1 := h1 u
  have hb0 := h0 u
  rw [pow_zero, one_mul] at hb0
  set D := ‖iteratedFDeriv ℝ n J (q.1, u)‖
  set a := ‖(transLin : (P × Vel 3) × Vel 3 →L[ℝ] P × Vel 3)‖ ^ n
  have ha : 0 ≤ a := by positivity
  have hD0 : 0 ≤ D := norm_nonneg _
  calc ‖w‖ ^ k * ‖iteratedFDeriv ℝ n (jointFn (transFam f v₀)) (q, w)‖
      ≤ (2 ^ k * (‖u‖ ^ k + R ^ k)) * (D * a) := by gcongr
    _ = 2 ^ k * (‖u‖ ^ k * D + R ^ k * D) * a := by ring
    _ ≤ 2 ^ k * (C1 + R ^ k * C0) * a := by gcongr

/-- The parameter derivative of the translated family at `(p₀, v₀)` is the full derivative of `f`
at `p₀`: `∂_{(z, 0)} (transFam f v₀)(p₀, v₀) = ∂_z f(p₀)`, `z ∈ P × ℝ³`. -/
theorem dfam_transFam (hf : IsSchwartzFamily f) (v₀ : Vel 3) (p₀ : P) (z : P × Vel 3) :
    Implosion.dfam (transFam f v₀) (z, 0) (p₀, v₀) = Implosion.dfam f z p₀ := by
  funext w
  set J := jointFn f
  have hJc : ContDiff ℝ ∞ (fun y => J (y + ((0 : P), -v₀))) :=
    hf.1.comp (contDiff_id.add contDiff_const)
  have hd := ((hJc.differentiable (by simp)) (transLin (((p₀, v₀), w) : (P × Vel 3) × Vel 3)))
  simp only [Implosion.dfam]
  rw [jointFn_transFam, fderiv_comp _ hd (transLin (P := P)).differentiableAt,
    fderiv_comp_add_right,
    ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, transLin,
    ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Prod.mk_add_mk, add_zero, zero_add]
  congr 2
  abel_nf


end IsSchwartzFamily

/-! ### Seminorm bounds and the collision operator -/

/-- `SBound s a M`: the Schwartz seminorms `sup_w ‖w‖ᵏ ‖∇ⁿ a(w)‖`, `(k, n) ∈ s`, are `≤ M`. -/
def SBound (s : Finset (ℕ × ℕ)) (a : Vel 3 → ℝ) (M : ℝ) : Prop :=
  ∀ i ∈ s, ∀ w : Vel 3, ‖w‖ ^ i.1 * ‖iteratedFDeriv ℝ i.2 a w‖ ≤ M

/-- If `a` is a Schwartz function and `b` is a Schwartz function, then `a - b` is a Schwartz
function. -/
theorem isSchwartzFn_sub {a b : Vel 3 → ℝ} (ha : IsSchwartzFn a) (hb : IsSchwartzFn b) :
    IsSchwartzFn (a - b) := by
  obtain ⟨φ, rfl⟩ := ha; obtain ⟨ψ, rfl⟩ := hb; exact ⟨φ - ψ, by funext w; rfl⟩

/-- If `a` is a Schwartz function, then `c • a` is a Schwartz function. -/
theorem isSchwartzFn_smul (c : ℝ) {a : Vel 3 → ℝ} (ha : IsSchwartzFn a) :
    IsSchwartzFn (c • a) := by
  obtain ⟨φ, rfl⟩ := ha; exact ⟨c • φ, by funext w; rfl⟩

/-- If `a` is a Schwartz function and `b` is a Schwartz function, then `a + b` is a Schwartz
function. -/
theorem isSchwartzFn_add {a b : Vel 3 → ℝ} (ha : IsSchwartzFn a) (hb : IsSchwartzFn b) :
    IsSchwartzFn (a + b) := by
  obtain ⟨φ, rfl⟩ := ha; obtain ⟨ψ, rfl⟩ := hb; exact ⟨φ + ψ, by funext w; rfl⟩

namespace IsSchwartzFamily

variable {f : P → Vel 3 → ℝ}

/-- The slices of the derivative families at `p₀` are bounded linearly in the direction. -/
theorem dfam_slice_bound (hf : IsSchwartzFamily f) (k n : ℕ) (p₀ : P) :
    ∃ C : ℝ, ∀ (z : P × Vel 3) (w : Vel 3),
      ‖w‖ ^ k * ‖iteratedFDeriv ℝ n (Implosion.dfam f z p₀) w‖ ≤ C * ‖z‖ := by
  obtain ⟨C, hC⟩ := hf.2 k (n + 1) p₀
  have hd : ContDiff ℝ ∞ (fderiv ℝ (jointFn f)) := hf.1.fderiv_right (m := ∞) le_rfl
  refine ⟨C, fun z w => ?_⟩
  have h1 : ‖iteratedFDeriv ℝ n (Implosion.dfam f z p₀) w‖ ≤
      ‖z‖ * ‖iteratedFDeriv ℝ (n + 1) (jointFn f) (p₀, w)‖ := by
    refine (norm_iteratedFDeriv_slice_le (hf.dfam z).1 n p₀ w).trans ?_
    rw [← norm_iteratedFDeriv_fderiv]
    exact norm_iteratedFDeriv_clm_apply_const (f := fderiv ℝ (jointFn f)) hd.contDiffAt
      (by exact_mod_cast le_top)
  calc ‖w‖ ^ k * ‖iteratedFDeriv ℝ n (Implosion.dfam f z p₀) w‖
      ≤ ‖w‖ ^ k * (‖z‖ * ‖iteratedFDeriv ℝ (n + 1) (jointFn f) (p₀, w)‖) := by gcongr
    _ = ‖z‖ * (‖w‖ ^ k * ‖iteratedFDeriv ℝ (n + 1) (jointFn f) (p₀, w)‖) := by ring
    _ ≤ ‖z‖ * C := by gcongr; exact hC.self_of_nhds w
    _ = C * ‖z‖ := mul_comm _ _

/-- Sums of Schwartz families are Schwartz families. -/
theorem add (hf : IsSchwartzFamily f) {g : P → Vel 3 → ℝ} (hg : IsSchwartzFamily g) :
    IsSchwartzFamily (fun p v => f p v + g p v) := by
  have e : jointFn (fun p v => f p v + g p v) = jointFn f + jointFn g := rfl
  refine ⟨by rw [e]; exact hf.1.add hg.1, fun k n p₀ => ?_⟩
  obtain ⟨C1, h1⟩ := hf.2 k n p₀
  obtain ⟨C2, h2⟩ := hg.2 k n p₀
  refine ⟨C1 + C2, (h1.and h2).mono fun p hp v => ?_⟩
  have hle : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  rw [e, iteratedFDeriv_add_apply (hf.1.of_le hle).contDiffAt (hg.1.of_le hle).contDiffAt]
  calc ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (jointFn f) (p, v) + iteratedFDeriv ℝ n (jointFn g) (p, v)‖
      ≤ ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (jointFn f) (p, v)‖ +
        ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (jointFn g) (p, v)‖ := by
        rw [← mul_add]; gcongr; exact norm_add_le _ _
    _ ≤ C1 + C2 := add_le_add (hp.1 v) (hp.2 v)

/-- `dfam f z p` is linear in `z`. -/
theorem dfam_add (f : P → Vel 3 → ℝ) (z₁ z₂ : P × Vel 3) (p : P) :
    Implosion.dfam f (z₁ + z₂) p = Implosion.dfam f z₁ p + Implosion.dfam f z₂ p := by
  funext w; simp [Implosion.dfam]

/-- `Implosion.dfam f (c • z) p` equals `c • Implosion.dfam f z p`. -/
theorem dfam_smul (f : P → Vel 3 → ℝ) (c : ℝ) (z : P × Vel 3) (p : P) :
    Implosion.dfam f (c • z) p = c • Implosion.dfam f z p := by
  funext w; simp [Implosion.dfam]

end IsSchwartzFamily

namespace CollisionOperator

variable (Q : CollisionOperator)

/-- **The evaluation bound** (`schwartz_continuous` at `k = n = 0`): there are finitely many
seminorm indices `s` and `C` with `|Q(a, b)(v)| ≤ C M_a M_b` whenever the `s`-seminorms of `a`,
`b` are bounded by `M_a`, `M_b`. -/
theorem exists_abs_le_sbound : ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
    ∀ a b : Vel 3 → ℝ, IsSchwartzFn a → IsSchwartzFn b → ∀ Ma Mb : ℝ, 0 ≤ Ma → 0 ≤ Mb →
      SBound s a Ma → SBound s b Mb → ∀ v, |Q.Q a b v| ≤ C * Ma * Mb := by
  obtain ⟨s, C, hC, h⟩ := Q.schwartz_continuous 0 0
  refine ⟨s, C, hC, fun a b ha hb Ma Mb hMa hMb hsa hsb v => ?_⟩
  obtain ⟨φ, rfl⟩ := ha
  obtain ⟨ψ, rfl⟩ := hb
  have h1 := h φ ψ v
  rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  have bφ : (s.sup (schwartzSeminormFamily ℝ (Vel 3) ℝ)) φ ≤ Ma :=
    Seminorm.finset_sup_apply_le hMa fun i hi =>
      SchwartzMap.seminorm_le_bound ℝ i.1 i.2 φ hMa (hsa i hi)
  have bψ : (s.sup (schwartzSeminormFamily ℝ (Vel 3) ℝ)) ψ ≤ Mb :=
    Seminorm.finset_sup_apply_le hMb fun i hi =>
      SchwartzMap.seminorm_le_bound ℝ i.1 i.2 ψ hMb (hsb i hi)
  calc |Q.Q φ ψ v| ≤ _ := h1
    _ ≤ C * Ma * Mb := by gcongr

/-- Assume `a` is a Schwartz function, `b` is a Schwartz function, and `c` is a Schwartz function.
Then `Q.Q (a - b) c` equals `Q.Q a c - Q.Q b c`. -/
theorem sub_left {a b c : Vel 3 → ℝ} (ha : IsSchwartzFn a) (hb : IsSchwartzFn b)
    (hc : IsSchwartzFn c) : Q.Q (a - b) c = Q.Q a c - Q.Q b c := by
  have e : a - b = a + (-1 : ℝ) • b := by funext w; simp [sub_eq_add_neg]
  rw [e, Q.add_left ha (isSchwartzFn_smul _ hb) hc, Q.smul_left _ hb hc]
  funext w; simp [sub_eq_add_neg]

/-- Assume `a` is a Schwartz function, `b` is a Schwartz function, and `c` is a Schwartz function.
Then `Q.Q a (b - c)` equals `Q.Q a b - Q.Q a c`. -/
theorem sub_right {a b c : Vel 3 → ℝ} (ha : IsSchwartzFn a) (hb : IsSchwartzFn b)
    (hc : IsSchwartzFn c) : Q.Q a (b - c) = Q.Q a b - Q.Q a c := by
  have e : b - c = b + (-1 : ℝ) • c := by funext w; simp [sub_eq_add_neg]
  rw [e, Q.add_right ha hb (isSchwartzFn_smul _ hc), Q.smul_right _ ha hc]
  funext w; simp [sub_eq_add_neg]

/-- **Leibniz rule at a fixed evaluation point**: for Schwartz families `F, G` over a
finite-dimensional `P'`, `q ↦ Q(F q, G q)(v₀)` is differentiable with
`D[Q(F, G)(v₀)](q₀) z = Q(∂_{(z,0)} F(q₀), G q₀)(v₀) + Q(F q₀, ∂_{(z,0)} G(q₀))(v₀)`. -/
theorem hasFDerivAt_eval {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    [FiniteDimensional ℝ P'] {F G : P' → Vel 3 → ℝ} (hF : IsSchwartzFamily F)
    (hG : IsSchwartzFamily G) (v₀ : Vel 3) (q₀ : P') :
    ∃ L : P' →L[ℝ] ℝ, HasFDerivAt (fun q => Q.Q (F q) (G q) v₀) L q₀ ∧
      ∀ z, L z = Q.Q (dfam F (z, 0) q₀) (G q₀) v₀ + Q.Q (F q₀) (dfam G (z, 0) q₀) v₀ := by
  have hSF : ∀ q, IsSchwartzFn (F q) := hF.isSchwartzFn
  have hSG : ∀ q, IsSchwartzFn (G q) := hG.isSchwartzFn
  have hSdF : ∀ z, IsSchwartzFn (dfam F z q₀) := fun z => (hF.dfam z).isSchwartzFn q₀
  have hSdG : ∀ z, IsSchwartzFn (dfam G z q₀) := fun z => (hG.dfam z).isSchwartzFn q₀
  have hz2 : ∀ z₁ z₂ : P', ((z₁ + z₂, 0) : P' × Vel 3) = (z₁, 0) + (z₂, 0) := by simp
  have hzs : ∀ (c : ℝ) (z : P'), ((c • z, 0) : P' × Vel 3) = c • (z, 0) := by simp
  let Llin : P' →ₗ[ℝ] ℝ :=
    { toFun := fun z => Q.Q (dfam F (z, 0) q₀) (G q₀) v₀ + Q.Q (F q₀) (dfam G (z, 0) q₀) v₀
      map_add' := fun z₁ z₂ => by
        rw [hz2, IsSchwartzFamily.dfam_add, IsSchwartzFamily.dfam_add,
          Q.add_left (hSdF _) (hSdF _) (hSG q₀), Q.add_right (hSF q₀) (hSdG _) (hSdG _)]
        simp only [Pi.add_apply]; ring
      map_smul' := fun c z => by
        rw [hzs, IsSchwartzFamily.dfam_smul, IsSchwartzFamily.dfam_smul,
          Q.smul_left _ (hSdF _) (hSG q₀), Q.smul_right _ (hSF q₀) (hSdG _)]
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  refine ⟨LinearMap.toContinuousLinearMap Llin, ?_, fun z => rfl⟩
  -- constants
  obtain ⟨s, CQ, hCQ, hQb⟩ := Q.exists_abs_le_sbound
  choose CTF hTF using fun i : ℕ × ℕ => hF.taylor i.1 i.2 q₀
  choose CTG hTG using fun i : ℕ × ℕ => hG.taylor i.1 i.2 q₀
  choose CBG hBG using fun i : ℕ × ℕ => hG.slice_bound i.1 i.2 q₀
  choose CMF hMF using fun i : ℕ × ℕ => hF.slice_bound i.1 i.2 q₀
  choose CDF hDF using fun i : ℕ × ℕ => hF.dfam_slice_bound i.1 i.2 q₀
  choose CDG hDG using fun i : ℕ × ℕ => hG.dfam_slice_bound i.1 i.2 q₀
  set TF := ∑ i ∈ s, |CTF i|
  set TG := ∑ i ∈ s, |CTG i|
  set BG := ∑ i ∈ s, |CBG i|
  set MF := ∑ i ∈ s, |CMF i|
  set DF := ∑ i ∈ s, |CDF i|
  set DG := ∑ i ∈ s, |CDG i|
  have hle : ∀ (c : ℕ × ℕ → ℝ) i, i ∈ s → c i ≤ ∑ j ∈ s, |c j| := fun c i hi =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |c j|)
      (fun _ _ => abs_nonneg _) hi)
  have h0 : ∀ c : ℕ × ℕ → ℝ, 0 ≤ ∑ j ∈ s, |c j| := fun c =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hev : ∀ᶠ p in 𝓝 q₀, ∀ i ∈ s,
      (∀ w : Vel 3, ‖w‖ ^ i.1 * ‖iteratedFDeriv ℝ i.2 (F p - F q₀ - dfam F (p - q₀, 0) q₀) w‖ ≤
        CTF i * ‖p - q₀‖ ^ 2) ∧
      (∀ w : Vel 3, ‖w‖ ^ i.1 * ‖iteratedFDeriv ℝ i.2 (G p - G q₀ - dfam G (p - q₀, 0) q₀) w‖ ≤
        CTG i * ‖p - q₀‖ ^ 2) ∧
      (∀ w : Vel 3, ‖w‖ ^ i.1 * ‖iteratedFDeriv ℝ i.2 (G p) w‖ ≤ CBG i) :=
    (Filter.eventually_all_finset s).2 fun i _ => (hTF i).and ((hTG i).and (hBG i))
  have ht : Tendsto (fun h : P' => q₀ + h) (𝓝 0) (𝓝 q₀) := by
    simpa using (continuous_const_add q₀).tendsto (0 : P')
  have hev' := (ht.eventually hev).and (Metric.ball_mem_nhds (0 : P') one_pos)
  set Ctot := CQ * (TF * BG + DF * TG + DF * DG + MF * TG)
  have hbound : ∀ᶠ h in 𝓝 (0 : P'),
      ‖Q.Q (F (q₀ + h)) (G (q₀ + h)) v₀ - Q.Q (F q₀) (G q₀) v₀ -
        LinearMap.toContinuousLinearMap Llin h‖ ≤ Ctot * ‖‖h‖ ^ 2‖ := by
    refine hev'.mono fun h ⟨hh, hh1⟩ => ?_
    rw [dist_zero_right] at hh1
    simp only [add_sub_cancel_left] at hh
    set a' := F (q₀ + h); set a := F q₀; set da := dfam F (h, 0) q₀
    set b' := G (q₀ + h); set b := G q₀; set db := dfam G (h, 0) q₀
    have ha' := hSF (q₀ + h); have ha := hSF q₀; have hda := hSdF (h, 0)
    have hb' := hSG (q₀ + h); have hb := hSG q₀; have hdb := hSdG (h, 0)
    have hFr : IsSchwartzFn (a' - a - da) := isSchwartzFn_sub (isSchwartzFn_sub ha' ha) hda
    have hGr : IsSchwartzFn (b' - b - db) := isSchwartzFn_sub (isSchwartzFn_sub hb' hb) hdb
    have e1 : Q.Q (a' - a - da) b' = Q.Q a' b' - Q.Q a b' - Q.Q da b' := by
      rw [Q.sub_left (isSchwartzFn_sub ha' ha) hda hb', Q.sub_left ha' ha hb']
    have e2 : Q.Q da (b' - b - db) = Q.Q da b' - Q.Q da b - Q.Q da db := by
      rw [Q.sub_right hda (isSchwartzFn_sub hb' hb) hdb, Q.sub_right hda hb' hb]
    have e3 : Q.Q a (b' - b - db) = Q.Q a b' - Q.Q a b - Q.Q a db := by
      rw [Q.sub_right ha (isSchwartzFn_sub hb' hb) hdb, Q.sub_right ha hb' hb]
    have eL : LinearMap.toContinuousLinearMap Llin h = Q.Q da b v₀ + Q.Q a db v₀ := rfl
    have hid : Q.Q a' b' v₀ - Q.Q a b v₀ - LinearMap.toContinuousLinearMap Llin h =
        Q.Q (a' - a - da) b' v₀ + Q.Q da (b' - b - db) v₀ + Q.Q da db v₀ +
          Q.Q a (b' - b - db) v₀ := by
      rw [eL, e1, e2, e3]; simp only [Pi.sub_apply]; ring
    -- seminorm bounds
    have nh : 0 ≤ ‖h‖ := norm_nonneg _
    have sFr : SBound s (a' - a - da) (TF * ‖h‖ ^ 2) := fun i hi w =>
      ((hh i hi).1 w).trans (by gcongr; exact hle CTF i hi)
    have sGr : SBound s (b' - b - db) (TG * ‖h‖ ^ 2) := fun i hi w =>
      ((hh i hi).2.1 w).trans (by gcongr; exact hle CTG i hi)
    have sb' : SBound s b' BG := fun i hi w => ((hh i hi).2.2 w).trans (hle CBG i hi)
    have sa : SBound s a MF := fun i hi w =>
      ((hMF i).self_of_nhds w).trans (hle CMF i hi)
    have hnz : ‖((h, 0) : P' × Vel 3)‖ = ‖h‖ := by simp
    have sda : SBound s da (DF * ‖h‖) := fun i hi w =>
      ((hDF i (h, 0) w).trans (by rw [hnz]; gcongr; exact hle CDF i hi))
    have sdb : SBound s db (DG * ‖h‖) := fun i hi w =>
      ((hDG i (h, 0) w).trans (by rw [hnz]; gcongr; exact hle CDG i hi))
    have q1 := hQb _ _ hFr hb' _ _ (by have := h0 CTF; positivity) (h0 CBG) sFr sb' v₀
    have q2 := hQb _ _ hda hGr _ _ (by have := h0 CDF; positivity)
      (by have := h0 CTG; positivity) sda sGr v₀
    have q3 := hQb _ _ hda hdb _ _ (by have := h0 CDF; positivity)
      (by have := h0 CDG; positivity) sda sdb v₀
    have q4 := hQb _ _ ha hGr _ _ (h0 CMF) (by have := h0 CTG; positivity) sa sGr v₀
    have hh2 : ‖h‖ ^ 3 ≤ ‖h‖ ^ 2 := pow_le_pow_of_le_one nh hh1.le (by norm_num)
    rw [hid, Real.norm_eq_abs, norm_pow, norm_norm]
    have hTF0 := h0 CTF; have hTG0 := h0 CTG; have hBG0 := h0 CBG
    have hMF0 := h0 CMF; have hDF0 := h0 CDF; have hDG0 := h0 CDG
    calc _ ≤ |Q.Q (a' - a - da) b' v₀| + |Q.Q da (b' - b - db) v₀| + |Q.Q da db v₀| +
          |Q.Q a (b' - b - db) v₀| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_add_le _ _
      _ ≤ CQ * (TF * ‖h‖ ^ 2) * BG + CQ * (DF * ‖h‖) * (TG * ‖h‖ ^ 2) +
          CQ * (DF * ‖h‖) * (DG * ‖h‖) + CQ * MF * (TG * ‖h‖ ^ 2) := by gcongr
      _ = CQ * (TF * BG + DF * DG + MF * TG) * ‖h‖ ^ 2 + CQ * DF * TG * ‖h‖ ^ 3 := by ring
      _ ≤ CQ * (TF * BG + DF * DG + MF * TG) * ‖h‖ ^ 2 + CQ * DF * TG * ‖h‖ ^ 2 := by gcongr
      _ = Ctot * ‖h‖ ^ 2 := by simp only [Ctot]; ring
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  exact (Asymptotics.IsBigO.of_bound Ctot hbound).trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)

/-- **Leibniz rule** for `H(p, v) = Q(f p, g p)(v)` on `P × ℝ³`: for every direction
`z ∈ P × ℝ³`, `DH(p, v) z = Q(∂_z f(p), g p)(v) + Q(f p, ∂_z g(p))(v)`. (For `z = (y, 0)` this is
the Leibniz rule in the parameter; for `z = (0, u)` it is `∂_u Q(f, g) = Q(∂_u f, g) + Q(f, ∂_u g)`,
from the translation invariance of `Q`.) -/
theorem hasFDerivAt_collision [FiniteDimensional ℝ P] {f g : P → Vel 3 → ℝ}
    (hf : IsSchwartzFamily f) (hg : IsSchwartzFamily g) (q : P × Vel 3) :
    ∃ L : P × Vel 3 →L[ℝ] ℝ, HasFDerivAt (fun x : P × Vel 3 => Q.Q (f x.1) (g x.1) x.2) L q ∧
      ∀ z, L z = Q.Q (dfam f z q.1) (g q.1) q.2 + Q.Q (f q.1) (dfam g z q.1) q.2 := by
  obtain ⟨p₀, v₀⟩ := q
  obtain ⟨L, hL, hLz⟩ := Q.hasFDerivAt_eval (hf.translate v₀) (hg.translate v₀) v₀ (p₀, v₀)
  have e : (fun x : P × Vel 3 => Q.Q (f x.1) (g x.1) x.2) =
      fun x => Q.Q (transFam f v₀ x) (transFam g v₀ x) v₀ := by
    funext x
    have h := Q.translation (hf.isSchwartzFn x.1) (hg.isSchwartzFn x.1) (x.2 - v₀) v₀
    rw [add_sub_cancel] at h
    exact h.symm
  have hg0 : transFam g v₀ (p₀, v₀) = g p₀ := by funext w; simp [transFam]
  have hf0 : transFam f v₀ (p₀, v₀) = f p₀ := by funext w; simp [transFam]
  refine ⟨L, e ▸ hL, fun z => ?_⟩
  rw [hLz, IsSchwartzFamily.dfam_transFam hf, IsSchwartzFamily.dfam_transFam hg, hg0, hf0]

/-- **Joint smoothness, finite order.** -/
theorem contDiff_collision_nat [FiniteDimensional ℝ P] (n : ℕ) :
    ∀ {f g : P → Vel 3 → ℝ}, IsSchwartzFamily f → IsSchwartzFamily g →
      ContDiff ℝ n (fun x : P × Vel 3 => Q.Q (f x.1) (g x.1) x.2) := by
  induction n with
  | zero =>
    intro f g hf hg
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun q =>
      (Q.hasFDerivAt_collision hf hg q).choose_spec.1.continuousAt
  | succ n ih =>
    intro f g hf hg
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hcast, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun q => (Q.hasFDerivAt_collision hf hg q).choose_spec.1.differentiableAt,
      fun h => absurd h (by simp), fun z => ?_⟩
    have e : (fun x => fderiv ℝ (fun x : P × Vel 3 => Q.Q (f x.1) (g x.1) x.2) x z) =
        fun x : P × Vel 3 => Q.Q (dfam f z x.1) (g x.1) x.2 + Q.Q (f x.1) (dfam g z x.1) x.2 := by
      funext q
      obtain ⟨hL, hLz⟩ := (Q.hasFDerivAt_collision hf hg q).choose_spec
      rw [hL.fderiv, hLz]
    rw [e]
    exact (ih (hf.dfam z) hg).add (ih hf (hg.dfam z))

/-- **Joint smoothness**: for Schwartz families `f, g` over a finite-dimensional parameter space,
`(p, v) ↦ Q(f p, g p)(v)` is `C^∞` on `P × ℝ³`. -/
theorem contDiff_collision [FiniteDimensional ℝ P] {f g : P → Vel 3 → ℝ}
    (hf : IsSchwartzFamily f) (hg : IsSchwartzFamily g) :
    ContDiff ℝ ∞ (fun x : P × Vel 3 => Q.Q (f x.1) (g x.1) x.2) :=
  contDiff_infty.2 fun n => Q.contDiff_collision_nat n hf hg

/-- **Leibniz rule in the parameter**: `∂_y [Q(f, g)](p, v) = Q(∂_y f, g) + Q(f, ∂_y g)`. -/
theorem fderiv_collision_param [FiniteDimensional ℝ P] {f g : P → Vel 3 → ℝ}
    (hf : IsSchwartzFamily f) (hg : IsSchwartzFamily g) (q : P × Vel 3) (y : P) :
    fderiv ℝ (fun x : P × Vel 3 => Q.Q (f x.1) (g x.1) x.2) q (y, 0) =
      Q.Q (dfam f (y, 0) q.1) (g q.1) q.2 + Q.Q (f q.1) (dfam g (y, 0) q.1) q.2 := by
  obtain ⟨L, hL, hLz⟩ := Q.hasFDerivAt_collision hf hg q
  rw [hL.fderiv, hLz]

end CollisionOperator

/-- Seminorm control from `SBound`. -/
theorem sup_seminorm_le_of_sbound {s : Finset (ℕ × ℕ)} {φ : 𝓢(Vel 3, ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (h : SBound s φ M) : (s.sup (schwartzSeminormFamily ℝ (Vel 3) ℝ)) φ ≤ M :=
  Seminorm.finset_sup_apply_le hM fun i hi => SchwartzMap.seminorm_le_bound ℝ i.1 i.2 φ hM (h i hi)

/-- Locally uniform `SBound`s of a Schwartz family. -/
theorem IsSchwartzFamily.sbound {f : P → Vel 3 → ℝ} (hf : IsSchwartzFamily f)
    (s : Finset (ℕ × ℕ)) (p₀ : P) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ p in 𝓝 p₀, SBound s (f p) M := by
  choose C hC using fun i : ℕ × ℕ => hf.slice_bound i.1 i.2 p₀
  refine ⟨∑ i ∈ s, |C i|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    ((Filter.eventually_all_finset s).2 fun i _ => hC i).mono fun p hp i hi w =>
      (hp i hi w).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|)
        (fun _ _ => abs_nonneg _) hi))⟩

/-- **The Schwartz seminorms of `Q(f p, g p)` are locally uniform in `p`.** -/
theorem CollisionOperator.collision_seminorm_locUnif (Q : CollisionOperator)
    {f g : P → Vel 3 → ℝ} (hf : IsSchwartzFamily f) (hg : IsSchwartzFamily g) (k n : ℕ)
    (p₀ : P) : ∃ C : ℝ, ∀ᶠ p in 𝓝 p₀, ∀ v : Vel 3,
      ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (Q.Q (f p) (g p)) v‖ ≤ C := by
  obtain ⟨s, C, hC, h⟩ := Q.schwartz_continuous k n
  obtain ⟨Mf, hMf, hf'⟩ := hf.sbound s p₀
  obtain ⟨Mg, hMg, hg'⟩ := hg.sbound s p₀
  refine ⟨C * Mf * Mg, (hf'.and hg').mono fun p ⟨h1, h2⟩ v => ?_⟩
  obtain ⟨φ, hφ⟩ := hf.isSchwartzFn p
  obtain ⟨ψ, hψ⟩ := hg.isSchwartzFn p
  have := h φ ψ v
  rw [hφ, hψ] at this
  refine this.trans ?_
  rw [← hφ] at h1; rw [← hψ] at h2
  exact mul_le_mul (mul_le_mul_of_nonneg_left (sup_seminorm_le_of_sbound hMf h1) hC)
    (sup_seminorm_le_of_sbound hMg h2) (apply_nonneg _ _) (by positivity)

end KineticTheory.Implosion
