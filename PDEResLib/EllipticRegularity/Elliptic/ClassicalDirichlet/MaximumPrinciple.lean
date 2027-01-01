import PDEResLib.EllipticRegularity.Elliptic.Boundary.QuadraticApprox
import PDEResLib.EllipticRegularity.Elliptic.Schauder.DifferenceQuotients
import PDEResLib.EllipticRegularity.Parabolic.Schauder.MaximumPrinciple

/-!
# The maximum principle for elliptic equations in non-divergence form

Let `Ω` be a bounded open set, let `A ≥ lam`, `|b| ≤ M` and `c ≤ 0`. Functions in `C²(Ω)` with
`tr(A D²u) + b·∇u + c u ≥ −N` and nonpositive boundary values are bounded from above by `C N`, where
`C` depends only on `Ω`, `lam` and `M`. No continuity of the coefficients is assumed.

## Main results

* `exists_exp_barrier`, `operator_le_of_isLocalMax_add_exp`: the barrier.
* `exists_le_of_neg_le_operator`: the one-sided bound.
* `exists_abs_le_of_isClassicalSolution`: the bound of solutions with zero boundary values.
* `IsClassicalSolution.eqOn`: uniqueness for the Dirichlet problem.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 3.
-/

open Set Filter Bornology
open scoped Topology

noncomputable section

namespace EllipticRegularity

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The first differential of `k exp(γ ℓ)`. -/
theorem fderiv_const_mul_exp (ℓ : E →L[ℝ] ℝ) (k γ : ℝ) :
    (fderiv ℝ fun x ↦ k * Real.exp (γ * ℓ x)) = fun x ↦ (k * γ * Real.exp (γ * ℓ x)) • ℓ := by
  funext x
  have h1 := (((ℓ.hasFDerivAt (x := x)).const_mul γ).exp).const_mul k
  refine (h1.congr_fderiv ?_).fderiv
  ext y
  simp only [smul_apply, smul_eq_mul]
  ring

/-- The second differential of `k exp(γ ℓ)`. -/
theorem fderiv_fderiv_const_mul_exp (ℓ : E →L[ℝ] ℝ) (k γ : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ fun x ↦ k * Real.exp (γ * ℓ x)) x =
      squareForm ℓ (k * γ ^ 2 * Real.exp (γ * ℓ x) / 2) := by
  rw [fderiv_const_mul_exp]
  have h1 := ((((ℓ.hasFDerivAt (x := x)).const_mul γ).exp).const_mul (k * γ)).smul_const ℓ
  refine (h1.congr_fderiv ?_).fderiv
  ext y z
  simp only [squareForm_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  ring

/-- The positive part of a function on an open set `Ω`, extended by zero, is continuous at the
points of `Ω` where the function is continuous, and at the points outside `Ω` near which the
function has arbitrarily small upper bounds. -/
theorem continuousAt_indicator_max {X : Type*} [TopologicalSpace X] {Ω : Set X} (hΩ : IsOpen Ω)
    {u : X → ℝ} {x : X} (hu : x ∈ Ω → ContinuousAt u x)
    (hbd : x ∉ Ω → ∀ ε > 0, ∀ᶠ y in 𝓝[Ω] x, u y < ε) :
    ContinuousAt (Ω.indicator fun x ↦ max (u x) 0) x := by
  by_cases hxΩ : x ∈ Ω
  · have h1 : ContinuousAt (fun y ↦ max (u y) 0) x := (hu hxΩ).max continuousAt_const
    refine h1.congr ?_
    filter_upwards [hΩ.mem_nhds hxΩ] with y hy
    rw [indicator_of_mem hy]
  · rw [ContinuousAt, indicator_of_notMem hxΩ, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_nhdsWithin_iff.1 (hbd hxΩ ε hε)] with y hy
    by_cases hyΩ : y ∈ Ω
    · rw [indicator_of_mem hyΩ, Real.dist_0_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_lt (hy hyΩ) hε
    · rwa [indicator_of_notMem hyΩ, dist_self]

/-- **The maximum of `u + B` on a compact set `K`**, where `u` is given on an open set `V` and has
arbitrarily small upper bounds near the points of `K` outside `V`. If at some point of `K ∩ V` the
sum is larger than the values of `B` on `K`, then the maximum is attained at a point of `V` with
`u ≥ 0`. -/
theorem exists_max_add_of_lt {X : Type*} [TopologicalSpace X] {K V : Set X} (hK : IsCompact K)
    (hV : IsOpen V) {u B : X → ℝ} (hu : ContinuousOn u V) (hB : ContinuousOn B K)
    (hbd : ∀ x ∈ K, x ∉ V → ∀ ε > 0, ∀ᶠ y in 𝓝[V] x, u y < ε) {x₁ : X} (hx₁ : x₁ ∈ K ∩ V)
    (hlt : ∀ x ∈ K, B x < u x₁ + B x₁) :
    ∃ q ∈ K ∩ V, 0 ≤ u q ∧ ∀ y ∈ K ∩ V, u y + B y ≤ u q + B q := by
  set p : X → ℝ := V.indicator fun x ↦ max (u x) 0 with hp
  have hpV : ∀ y ∈ V, p y = max (u y) 0 := fun y hy ↦ indicator_of_mem hy _
  have hpc : ContinuousOn p K := fun x hx ↦ (continuousAt_indicator_max hV
    (fun h ↦ hu.continuousAt (hV.mem_nhds h)) (hbd x hx)).continuousWithinAt
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn ⟨x₁, hx₁.1⟩ (hpc.add hB)
  have hle : ∀ y ∈ K ∩ V, u y + B y ≤ p q + B q := fun y hy ↦
    (add_le_add_left ((le_max_left _ _).trans_eq (hpV y hy.2).symm) _).trans (hmax hy.1)
  have hpos : 0 < p q := by linarith [hle x₁ hx₁, hlt q hq]
  have hqV : q ∈ V := by
    by_contra h
    exact hpos.ne' (indicator_of_notMem h _)
  rw [hpV q hqV] at hpos hle
  have h0 : 0 < u q := by simpa using hpos
  rw [max_eq_left h0.le] at hle
  exact ⟨q, ⟨hq, hqV⟩, h0.le, hle⟩

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **The exponential barrier.** With `γ = (|M| + 1)/lam` and a unit vector `e`, the functions
`k exp(γ ⟨e, x⟩)` can be chosen between `N/γ` and `C N + ε` on a bounded set. -/
theorem exists_exp_barrier [Nontrivial E] {Ω : Set E} (hb : IsBounded Ω) {lam : ℝ} (hlam : 0 < lam)
    (M : ℝ) :
    ∃ (C : ℝ) (e : E), 0 ≤ C ∧ ‖e‖ = 1 ∧ ∀ N ε : ℝ, 0 ≤ N → 0 < ε → ∃ k, 0 < k ∧ ∀ x ∈ closure Ω,
      N < k * ((|M| + 1) / lam) * Real.exp ((|M| + 1) / lam * innerSL ℝ e x) ∧
        k * Real.exp ((|M| + 1) / lam * innerSL ℝ e x) ≤ C * N + ε := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  obtain ⟨ρ, hρ⟩ := hb.closure.exists_norm_le
  set ℓ : E →L[ℝ] ℝ := innerSL ℝ e with hℓ
  have hℓ1 : ∀ x, |ℓ x| ≤ ‖x‖ := fun x ↦ by
    simpa [hℓ, he] using abs_real_inner_le_norm e x
  set γ := (|M| + 1) / lam with hγ
  have hγ0 : 0 < γ := by positivity
  refine ⟨Real.exp (2 * (γ * ρ)) / γ, e, by positivity, he, fun N ε hN hε ↦ ?_⟩
  set k := N * Real.exp (γ * ρ) / γ + ε * Real.exp (-(γ * ρ)) with hk
  have hk0 : 0 < k := by positivity
  have hkγ : N < k * γ * Real.exp (-(γ * ρ)) := by
    have h1 : k * γ * Real.exp (-(γ * ρ)) = N + ε * γ * Real.exp (-(γ * ρ)) ^ 2 := by
      rw [hk, Real.exp_neg]
      field_simp
    exact h1 ▸ lt_add_of_pos_right _ (by positivity)
  have hkρ : k * Real.exp (γ * ρ) = Real.exp (2 * (γ * ρ)) / γ * N + ε := by
    rw [hk, Real.exp_neg, two_mul, Real.exp_add]
    field_simp
  refine ⟨k, hk0, fun x hx ↦ ?_⟩
  have h1 := abs_le.1 ((hℓ1 x).trans (hρ x hx))
  have h2 : Real.exp (-(γ * ρ)) ≤ Real.exp (γ * ℓ x) := Real.exp_le_exp.2 (by nlinarith [h1.1])
  have h3 : Real.exp (γ * ℓ x) ≤ Real.exp (γ * ρ) := Real.exp_le_exp.2 (by nlinarith [h1.2])
  exact ⟨hkγ.trans_le (by gcongr), (by gcongr : _ ≤ k * Real.exp (γ * ρ)).trans hkρ.le⟩

/-- **The operator at a maximum of `u + k exp(γ ⟨e, x⟩)`** with `u ≥ 0` is at most
`−k γ exp(γ ⟨e, x⟩)`, `γ = (|M| + 1)/lam`, if `c ≤ 0`. -/
theorem operator_le_of_isLocalMax_add_exp {A₀ : E →L[ℝ] E} {b₀ e x₀ : E} {u : E → ℝ}
    {c₀ k lam M : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k) (he : ‖e‖ = 1)
    (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) (hb : ‖b₀‖ ≤ M) (hc : c₀ ≤ 0) (hu0 : 0 ≤ u x₀)
    (huc : ContDiffAt ℝ 2 u x₀)
    (hloc : IsLocalMax (fun x ↦ u x + k * Real.exp ((|M| + 1) / lam * innerSL ℝ e x)) x₀) :
    hessianTrace A₀ (fderiv ℝ (fderiv ℝ u) x₀) + fderiv ℝ u x₀ b₀ + c₀ * u x₀ ≤
      -(k * ((|M| + 1) / lam) * Real.exp ((|M| + 1) / lam * innerSL ℝ e x₀)) := by
  set ℓ : E →L[ℝ] ℝ := innerSL ℝ e with hℓ
  have hℓ1 : ∀ x, |ℓ x| ≤ ‖x‖ := fun x ↦ by
    simpa [hℓ, he] using abs_real_inner_le_norm e x
  set γ := (|M| + 1) / lam with hγ
  have hγ0 : 0 < γ := by positivity
  have hγlam : γ * lam = |M| + 1 := by rw [hγ]; field_simp
  have hBc : ContDiff ℝ 2 fun x ↦ k * Real.exp (γ * ℓ x) := by fun_prop
  have hD : ∀ᶠ y in 𝓝 x₀, fderiv ℝ (fun x ↦ u x + k * Real.exp (γ * ℓ x)) y =
      fderiv ℝ u y + fderiv ℝ (fun x ↦ k * Real.exp (γ * ℓ x)) y := by
    filter_upwards [huc.eventually (by simp)] with y hy
    exact fderiv_fun_add (hy.differentiableAt two_ne_zero) (hBc.differentiable two_ne_zero y)
  have hD2 : fderiv ℝ (fderiv ℝ fun x ↦ u x + k * Real.exp (γ * ℓ x)) x₀ =
      fderiv ℝ (fderiv ℝ u) x₀ + squareForm ℓ (k * γ ^ 2 * Real.exp (γ * ℓ x₀) / 2) := by
    rw [Filter.EventuallyEq.fderiv_eq hD, ← fderiv_fderiv_const_mul_exp]
    exact fderiv_fun_add ((huc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      ((hBc.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x₀)
  have h1 : fderiv ℝ u x₀ b₀ = -(k * γ * Real.exp (γ * ℓ x₀) * ℓ b₀) := by
    have h2 := hloc.fderiv_eq_zero
    rw [hD.self_of_nhds, fderiv_const_mul_exp] at h2
    rw [eq_neg_of_add_eq_zero_left h2]
    simp
  have h2 : hessianTrace A₀ (fderiv ℝ (fderiv ℝ u) x₀) +
      k * γ ^ 2 * Real.exp (γ * ℓ x₀) * inner ℝ (A₀ e) e ≤ 0 := by
    have h3 := Parabolic.hessianTrace_fderiv_fderiv_nonpos_of_isLocalMax (A := A₀)
      (fun ξ ↦ (by positivity : 0 ≤ lam * ‖ξ‖ ^ 2).trans (hlow ξ))
      (huc.add (hBc.contDiffAt (x := x₀))) hloc
    rw [hD2, hessianTrace_add, hessianTrace_squareForm A₀ (n := e) fun x ↦ rfl] at h3
    linarith
  have h3 := hlow e
  rw [he, one_pow, mul_one] at h3
  have h4 : -ℓ b₀ ≤ |M| := (neg_le_abs _).trans ((hℓ1 _).trans (hb.trans (le_abs_self M)))
  have h5 : c₀ * u x₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hu0
  set X := Real.exp (γ * ℓ x₀) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have h7 : k * γ ^ 2 * X * lam ≤ k * γ ^ 2 * X * inner ℝ (A₀ e) e := by gcongr
  have h8 : k * γ ^ 2 * X * lam = k * γ * X * (|M| + 1) := by rw [← hγlam]; ring
  have h9 : k * γ * X * -ℓ b₀ ≤ k * γ * X * |M| := by gcongr
  linarith

/-- **The bound from above** for elliptic operators with `c ≤ 0`: functions with
`tr(A D²u) + b·∇u + c u ≥ −N` and nonpositive boundary values are bounded by `C N`. -/
theorem exists_le_of_neg_le_operator [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {lam : ℝ} (hlam : 0 < lam) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (A : E → E →L[ℝ] E) (b : E → E) (c u : E → ℝ) (N : ℝ), 0 ≤ N →
      (∀ x ∈ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ) → (∀ x ∈ Ω, ‖b x‖ ≤ M) →
      (∀ x ∈ Ω, c x ≤ 0) → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, -N ≤ hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) + fderiv ℝ u x (b x) +
        c x * u x) →
      (∀ x ∈ frontier Ω, ∀ ε > 0, ∀ᶠ y in 𝓝[Ω] x, u y < ε) → ∀ x ∈ Ω, u x ≤ C * N := by
  obtain ⟨C, e, hC, he, hbar⟩ := exists_exp_barrier hb hlam M
  refine ⟨C, hC, fun A b c u N hN hlow hbM hc hu hle hbd x₁ hx₁ ↦
    le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨k, hk0, hk⟩ := hbar N ε hN hε
  obtain ⟨x₀, ⟨hx₀, hx₀Ω⟩, hpos, hmax⟩ := exists_max_add_of_lt hb.isCompact_closure hΩ
    (B := fun x ↦ k * Real.exp ((|M| + 1) / lam * innerSL ℝ e x)) hu.continuousOn (by fun_prop)
    (fun x hx h ↦ hbd x (hΩ.frontier_eq ▸ ⟨hx, h⟩)) ⟨subset_closure hx₁, hx₁⟩ fun x hx ↦ by
      linarith [(hk x hx).2, (by positivity :
        0 ≤ k * Real.exp ((|M| + 1) / lam * innerSL ℝ e x₁))]
  have h1 := operator_le_of_isLocalMax_add_exp hlam hk0.le he (hlow x₀ hx₀Ω) (hbM x₀ hx₀Ω)
    (hc x₀ hx₀Ω) hpos (hu.contDiffAt (hΩ.mem_nhds hx₀Ω)) (by
      filter_upwards [hΩ.mem_nhds hx₀Ω] with y hy using hmax y ⟨subset_closure hy, hy⟩)
  linarith [hle x₀ hx₀Ω, (hk x₀ hx₀).1]

end General

open PDEResLib

variable {d : ℕ+} {lam M : ℝ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- The difference of two classical solutions. -/
theorem IsClassicalSolution.sub {d : ℕ} {Ω : Set (𝔼 d)} (hΩ : IsOpen Ω)
    {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : (𝔼 d) → 𝔼 d} {c f g u v : (𝔼 d) → ℝ}
    (hu : IsClassicalSolution Ω A b c f u) (hv : IsClassicalSolution Ω A b c g v) :
    IsClassicalSolution Ω A b c (fun x ↦ f x - g x) fun x ↦ u x - v x := by
  refine ⟨hu.contDiffOn.sub hv.contDiffOn, fun x hx ↦ ?_⟩
  obtain ⟨h1, h2⟩ := fderiv_fderiv_sub_of_isOpen hΩ hu.contDiffOn hv.contDiffOn hx
  rw [← Pi.sub_def, h1, h2, hessianTrace_sub, sub_apply, ← hu.equation x hx, ← hv.equation x hx]
  ring

/-- **The bound of solutions** of the Dirichlet problem with zero boundary values and `c ≤ 0`. -/
theorem exists_abs_le_of_isClassicalSolution {Ω : Set (𝔼 d)} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hlam : 0 < lam) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d) (c f u : (𝔼 d) → ℝ) (N : ℝ),
      0 ≤ N → (∀ x ∈ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ) → (∀ x ∈ Ω, ‖b x‖ ≤ M) →
      (∀ x ∈ Ω, c x ≤ 0) → IsClassicalSolution Ω A b c f u → (∀ x ∈ Ω, |f x| ≤ N) →
      (∀ x ∈ frontier Ω, Tendsto u (𝓝[Ω] x) (𝓝 0)) → ∀ x ∈ Ω, |u x| ≤ C * N := by
  obtain ⟨C, hC, h⟩ := exists_le_of_neg_le_operator hΩ hb hlam M
  refine ⟨C, hC, fun A b c f u N hN hlow hbM hc hu hf hbd x hx ↦ ?_⟩
  have key : ∀ g v, IsClassicalSolution Ω A b c g v → (∀ x ∈ Ω, |g x| ≤ N) →
      (∀ x ∈ frontier Ω, Tendsto v (𝓝[Ω] x) (𝓝 0)) → v x ≤ C * N := fun g v hv hg hvb ↦
    h A b c v N hN hlow hbM hc hv.contDiffOn
      (fun y hy ↦ (abs_le.1 (hg y hy)).1.trans_eq (hv.equation y hy).symm)
      (fun y hy ε hε ↦ (hvb y hy).eventually_lt_const hε) x hx
  have h1 : IsClassicalSolution Ω A b c (fun x ↦ -f x) fun x ↦ -u x := by
    simpa using (hu.sub hΩ hu).sub hΩ hu
  exact abs_le'.2 ⟨key f u hu hf hbd, key _ _ h1 (fun y hy ↦ (abs_neg _).trans_le (hf y hy))
    fun y hy ↦ by simpa using (hbd y hy).neg⟩

/-- **Uniqueness for the Dirichlet problem** with `c ≤ 0`. -/
theorem IsClassicalSolution.eqOn {Ω : Set (𝔼 d)} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hlam : 0 < lam) {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : (𝔼 d) → 𝔼 d} {c f u v : (𝔼 d) → ℝ}
    (hlow : ∀ x ∈ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ) (hbM : ∀ x ∈ Ω, ‖b x‖ ≤ M)
    (hc : ∀ x ∈ Ω, c x ≤ 0) (hu : IsClassicalSolution Ω A b c f u)
    (hv : IsClassicalSolution Ω A b c f v)
    (hbd : ∀ x ∈ frontier Ω, Tendsto (fun y ↦ u y - v y) (𝓝[Ω] x) (𝓝 0)) : EqOn u v Ω := by
  obtain ⟨C, -, h⟩ := exists_abs_le_of_isClassicalSolution hΩ hb hlam M
  intro x hx
  have h1 := h A b c _ _ 0 le_rfl hlow hbM hc (hu.sub hΩ hv) (fun y _ ↦ by simp) hbd x hx
  rw [mul_zero, abs_nonpos_iff] at h1
  exact sub_eq_zero.1 h1

end EllipticRegularity
