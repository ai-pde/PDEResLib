import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Harmonic.Sequences

/-!
# Uniqueness for the Robin problem for the Laplacian

Let `E` be a finite-dimensional real inner product space, `Δ` Mathlib's Laplacian and `Ω ⊆ E` a
bounded open set with `C¹` boundary (`PDEResLib.HasCkBoundary 1 Ω`), outward unit normal
`ν = outwardNormal Ω` and surface measure `σ = boundaryMeasure Ω`. We prove the energy-method
uniqueness for the Robin boundary-value problem

  `Δu = f` in `Ω`,   `∂_ν u + β u = g` on `∂Ω`,   `β > 0`,

and the basic spectral facts for the Robin eigenvalue problem `−Δu = λu`, `∂_ν u + βu = 0`.

## Main results

* `PDEResLib.eq_zero_of_nonneg_of_setIntegral_eq_zero`: a continuous nonnegative integrand with
  zero integral over an open set vanishes there.
* `Elliptic.robin_energy_identity`: if `Δw = 0` on `Ω` and `⟪∇w, ν⟫ = −β w` on `∂Ω`, then
  `∫_Ω |∇w|² + β ∫_{∂Ω} w² dσ = 0` (Green's first identity with `u = v = w`).
* `Elliptic.robin_eq_zero`: under the same hypotheses with `β > 0` and `Ω` connected, `w ≡ 0`
  on `closure Ω`.
* `Elliptic.IsPoissonRobinSolution`, `Elliptic.IsPoissonRobinSolution.unique`: classical
  solutions of `Δu = f`, `a u + ∂_ν u = g` (`a > 0`) are unique on `closure Ω`.
* `Elliptic.robin_eigen_identity`, `Elliptic.robin_eigenvalue_pos`,
  `Elliptic.robin_eigenfunctions_orthogonal`: Robin eigenvalues are positive and eigenfunctions
  for distinct eigenvalues are `L²(Ω)`-orthogonal.

## Implementation notes

Both terms of the energy identity are nonnegative, so the Dirichlet energy vanishes; the
continuous integrand `|∇w|²` then vanishes on the open set `Ω`, `w` is a constant `K` on the
connected `Ω`, hence on `closure Ω`. The frontier of a bounded nonempty open set is nonempty
(`nonempty_frontier_iff`), and at a frontier point the Robin condition reads `0 = −β K`.
-/

open MeasureTheory Set Bornology Filter Topology PDEResLib
open scoped RealInnerProductSpace Laplacian

/-! ### Vanishing of nonnegative integrands -/

namespace PDEResLib

/-- **Vanishing of a continuous nonnegative integrand with zero integral**: if `f` is continuous
and nonnegative on the open set `Ω`, integrable on `Ω`, and `∫_Ω f = 0`, then `f = 0` everywhere
on `Ω` (for a measure that charges nonempty open sets). -/
theorem eq_zero_of_nonneg_of_setIntegral_eq_zero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    {Ω : Set X} (hΩ : IsOpen Ω) {f : X → ℝ} (hf : ContinuousOn f Ω) (h0 : ∀ x ∈ Ω, 0 ≤ f x)
    (hint : IntegrableOn f Ω μ) (hzero : ∫ x in Ω, f x ∂μ = 0) :
    ∀ x ∈ Ω, f x = 0 := by
  have h_ae_nonneg : 0 ≤ᵐ[μ.restrict Ω] f := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy using h0 y hy
  have h_ae_zero : f =ᵐ[μ.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae h_ae_nonneg hint).mp hzero
  exact Measure.eqOn_open_of_ae_eq h_ae_zero hΩ hf continuousOn_const

end PDEResLib

namespace Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-- On a bounded set, a function continuous on an open set containing `closure Ω` is integrable
on `Ω`. -/
theorem integrableOn_of_continuousOn_closure (hb : IsBounded Ω) {O : Set E}
    (hΩO : closure Ω ⊆ O) {k : E → ℝ} (hk : ContinuousOn k O) : IntegrableOn k Ω :=
  ((hk.mono hΩO).integrableOn_compact hb.isCompact_closure).mono_set subset_closure

omit [MeasurableSpace E] [BorelSpace E] in
/-- The gradient field of a function `C²` on an open set is continuous there. -/
private theorem continuousOn_gradient {O : Set E} (hO : IsOpen O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) : ContinuousOn (gradient u) O :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (hu.continuousOn_fderiv_of_isOpen hO (by norm_num))

/-! ### The energy identity and uniqueness -/

/-- **Robin energy identity**: if `w` is `C²` on a neighbourhood of `closure Ω`, harmonic on `Ω`,
and satisfies the homogeneous Robin condition `⟪∇w, ν⟫ = −β w` on `∂Ω`, then
`∫_Ω |∇w|² + β ∫_{∂Ω} w² dσ = 0`. Green's first identity with `u = v = w`: the cross term `w Δw`
dies on `Ω`, and the Robin condition rewrites the boundary flux as `−β w²`. -/
theorem robin_energy_identity (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hC1 : HasCkBoundary 1 Ω)
    {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {w : E → ℝ} (hw : ContDiffOn ℝ 2 w O)
    {β : ℝ} (hlap : ∀ x ∈ Ω, Δ w x = 0)
    (hRobin : ∀ x ∈ frontier Ω, ⟪gradient w x, outwardNormal Ω x⟫ = -(β * w x)) :
    (∫ x in Ω, ‖gradient w x‖ ^ 2) + β * ∫ x, w x ^ 2 ∂boundaryMeasure Ω = 0 := by
  have hG := hC1.setIntegral_mul_laplacian_add_inner_gradient_eq hb hO hΩO (hw.of_le one_le_two) hw
  have hL : ∫ x in Ω, (w x * Δ w x + ⟪gradient w x, gradient w x⟫) =
      ∫ x in Ω, ‖gradient w x‖ ^ 2 := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    rw [hlap x hx, real_inner_self_eq_norm_sq]
    ring
  have hR : ∫ x, w x * ⟪gradient w x, outwardNormal Ω x⟫ ∂boundaryMeasure Ω =
      -(β * ∫ x, w x ^ 2 ∂boundaryMeasure Ω) := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_mem_frontier_boundaryMeasure.mono fun x hx => ?_)
    simp only
    rw [hRobin x hx]
    ring
  rw [hL, hR] at hG
  linarith

/-- **Uniqueness engine for the Robin problem**: a function `w`, `C²` on a neighbourhood of
`closure Ω`, harmonic on the bounded connected open `C¹` domain `Ω`, and satisfying
`⟪∇w, ν⟫ = −β w` on `∂Ω` with `β > 0`, vanishes identically on `closure Ω`.

Both terms of the energy identity are nonnegative, so `∫_Ω |∇w|² = 0` and `∇w ≡ 0` on `Ω`; `w` is
a constant `K` on the connected `Ω` and, by continuity, on `closure Ω`. If `Ω` is nonempty its
frontier is nonempty; there `∇w = 0` (continuity of `∇w` up to the closure), so the Robin
condition reads `0 = −β K`, forcing `K = 0`. -/
theorem robin_eq_zero [Nontrivial E] (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hC1 : HasCkBoundary 1 Ω)
    (hconn : IsPreconnected Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {w : E → ℝ}
    (hw : ContDiffOn ℝ 2 w O) {β : ℝ} (hβ : 0 < β) (hlap : ∀ x ∈ Ω, Δ w x = 0)
    (hRobin : ∀ x ∈ frontier Ω, ⟪gradient w x, outwardNormal Ω x⟫ = -(β * w x)) :
    ∀ x ∈ closure Ω, w x = 0 := by
  rcases Ω.eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  -- Step 1: the energy identity, and nonnegativity of both terms.
  have hE := robin_energy_identity hΩ hb hC1 hO hΩO hw hlap hRobin
  have h1 : 0 ≤ ∫ x in Ω, ‖gradient w x‖ ^ 2 :=
    setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
  have h2 : 0 ≤ ∫ x, w x ^ 2 ∂boundaryMeasure Ω := integral_nonneg fun x => sq_nonneg _
  have hβ2 : 0 ≤ β * ∫ x, w x ^ 2 ∂boundaryMeasure Ω := mul_nonneg hβ.le h2
  have hE1 : ∫ x in Ω, ‖gradient w x‖ ^ 2 = 0 := by linarith
  -- Step 2: the gradient vanishes on Ω.
  have hgradC : ContinuousOn (gradient w) O := continuousOn_gradient hO hw
  have hnormsqC : ContinuousOn (fun y => ‖gradient w y‖ ^ 2) O := hgradC.norm.pow 2
  have hgrad0 : ∀ x ∈ Ω, gradient w x = 0 := by
    intro x hx
    have h := eq_zero_of_nonneg_of_setIntegral_eq_zero hΩ (hnormsqC.mono hΩsub)
      (fun y _ => sq_nonneg _) (integrableOn_of_continuousOn_closure hb hΩO hnormsqC) hE1 x hx
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
  -- Step 3: w is a constant K on the connected Ω…
  have hdf0 : Set.EqOn (fderiv ℝ w) 0 Ω := fun x hx =>
    ContinuousLinearMap.ext fun v => by
      have h := hgrad0 x hx
      rw [gradient, LinearIsometryEquiv.map_eq_zero_iff] at h
      simp [h]
  have hdiff : DifferentiableOn ℝ w Ω :=
    ((hw.of_le one_le_two).mono hΩsub).differentiableOn one_ne_zero
  obtain ⟨K, hK⟩ := hΩ.exists_is_const_of_fderiv_eq_zero hconn hdiff hdf0
  -- …and hence on closure Ω, by continuity.
  have hwC : ContinuousOn w (closure Ω) := hw.continuousOn.mono hΩO
  have hKcl : ∀ y ∈ closure Ω, w y = K := by
    intro y hy
    haveI : NeBot (𝓝[Ω] y) := mem_closure_iff_nhdsWithin_neBot.mp hy
    exact tendsto_nhds_unique ((hwC y hy).mono subset_closure)
      (Tendsto.congr' (eventuallyEq_of_mem self_mem_nhdsWithin hK).symm tendsto_const_nhds)
  -- Step 4: the frontier is nonempty (else Ω is clopen in the connected space `E`, hence all of
  -- `E`, contradicting boundedness).
  obtain ⟨x₀, hx₀⟩ : (frontier Ω).Nonempty :=
    nonempty_frontier_iff.2 ⟨hne, fun h => NormedSpace.unbounded_univ ℝ E (h ▸ hb)⟩
  -- Step 5: ∇w = 0 at the frontier point, by continuity of ∇w on O.
  have hx₀cl : x₀ ∈ closure Ω := frontier_subset_closure hx₀
  have hgrad0x₀ : gradient w x₀ = 0 := by
    haveI : NeBot (𝓝[Ω] x₀) := mem_closure_iff_nhdsWithin_neBot.mp hx₀cl
    exact tendsto_nhds_unique
      (((hgradC x₀ (hΩO hx₀cl)).mono hΩsub).mono_of_mem_nhdsWithin self_mem_nhdsWithin)
      (Tendsto.congr' (eventuallyEq_of_mem self_mem_nhdsWithin hgrad0).symm tendsto_const_nhds)
  -- Step 6: the Robin condition at x₀ forces K = 0.
  have hβK : β * K = 0 := by
    have h := hRobin x₀ hx₀
    rw [hgrad0x₀, inner_zero_left, hKcl x₀ hx₀cl] at h
    linarith
  have hK0 : K = 0 := (mul_eq_zero.mp hβK).resolve_left hβ.ne'
  intro x hx
  rw [hKcl x hx, hK0]

/-- **Classical solution of the Poisson–Robin problem** `Δu = f` in `Ω`, `a u + ∂_ν u = g` on
`∂Ω`, with `u ∈ C²` on a neighbourhood `O` of `Ω̄`. -/
structure IsPoissonRobinSolution (Ω O : Set E) (a : ℝ) (f g u : E → ℝ) : Prop where
  /-- `u` is twice continuously differentiable on `O`. -/
  smooth : ContDiffOn ℝ 2 u O
  /-- For every `x ∈ Ω`, `Δ u x` equals `f x`. -/
  pde : ∀ x ∈ Ω, Δ u x = f x
  /-- For every `x ∈ frontier Ω`, `a * u x + ⟪gradient u x, outwardNormal Ω x⟫` equals `g x`. -/
  bc : ∀ x ∈ frontier Ω, a * u x + ⟪gradient u x, outwardNormal Ω x⟫ = g x

/-- **Uniqueness for the Poisson–Robin problem** (`a > 0`) on a bounded connected open `C¹`
domain: two classical solutions coincide on `closure Ω`. -/
theorem IsPoissonRobinSolution.unique [Nontrivial E] (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hconn : IsPreconnected Ω) (hC1 : HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {a : ℝ} (ha : 0 < a) {f g : E → ℝ} {u₁ u₂ : E → ℝ}
    (h₁ : IsPoissonRobinSolution Ω O a f g u₁) (h₂ : IsPoissonRobinSolution Ω O a f g u₂) :
    ∀ x ∈ closure Ω, u₁ x = u₂ x := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hd : ∀ {u : E → ℝ}, ContDiffOn ℝ 2 u O → ∀ x ∈ O, DifferentiableAt ℝ u x :=
    fun hu x hx => (hu.contDiffAt (hO.mem_nhds hx)).differentiableAt (by norm_num)
  set w : E → ℝ := fun x => u₁ x - u₂ x with hw_def
  have hwC2 : ContDiffOn ℝ 2 w O := h₁.smooth.sub h₂.smooth
  have hharm : ∀ x ∈ Ω, Δ w x = 0 := fun x hx => by
    show Δ (u₁ - u₂) x = 0
    rw [ContDiffAt.laplacian_sub (h₁.smooth.contDiffAt (hO.mem_nhds (hΩsub hx)))
      (h₂.smooth.contDiffAt (hO.mem_nhds (hΩsub hx))), h₁.pde x hx, h₂.pde x hx, sub_self]
  have hbc_w : ∀ x ∈ frontier Ω, ⟪gradient w x, outwardNormal Ω x⟫ = -(a * w x) :=
    fun x hx => by
      have hxO : x ∈ O := hΩO (frontier_subset_closure hx)
      rw [hw_def, PDEResLib.Laplace.gradient_sub (hd h₁.smooth x hxO) (hd h₂.smooth x hxO),
        inner_sub_left]
      have e1 := h₁.bc x hx
      have e2 := h₂.bc x hx
      linarith
  intro x hx
  have := robin_eq_zero hΩ hb hC1 hconn hO hΩO hwC2 ha hharm hbc_w x hx
  simp only [hw_def] at this
  linarith

/-! ### The Robin eigenvalue problem

`−Δu = λu` in `Ω`, `∂_ν u + βu = 0` on `∂Ω`: all eigenvalues are positive and eigenfunctions
with distinct eigenvalues are `L²(Ω)`-orthogonal. -/

/-- **Robin eigenvalue identity**: if `−Δu = λu` on `Ω` and `⟪∇u, ν⟫ = −βu` on `∂Ω`, then for
every `C²` function `v`,
`λ ∫_Ω u v = ∫_Ω ⟪∇u, ∇v⟫ + β ∫_{∂Ω} u v dσ`
(Green's first identity with the pair `(v, u)`; the Robin condition rewrites the boundary flux).
-/
theorem robin_eigen_identity (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hC1 : HasCkBoundary 1 Ω)
    {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u v : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hv : ContDiffOn ℝ 2 v O) {β lam : ℝ} (heig : ∀ x ∈ Ω, -Δ u x = lam * u x)
    (hRobin : ∀ x ∈ frontier Ω, ⟪gradient u x, outwardNormal Ω x⟫ = -(β * u x)) :
    lam * ∫ x in Ω, u x * v x =
      (∫ x in Ω, ⟪gradient u x, gradient v x⟫) + β * ∫ x, u x * v x ∂boundaryMeasure Ω := by
  have hG := hC1.setIntegral_mul_laplacian_add_inner_gradient_eq hb hO hΩO (hv.of_le one_le_two) hu
  have huv_int : IntegrableOn (fun x => u x * v x) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO (hu.continuousOn.mul hv.continuousOn)
  have hgrad_int : IntegrableOn (fun x => ⟪gradient u x, gradient v x⟫) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO
      ((continuousOn_gradient hO hu).inner (continuousOn_gradient hO hv))
  have hL : ∫ x in Ω, (v x * Δ u x + ⟪gradient v x, gradient u x⟫) =
      ∫ x in Ω, (-lam * (u x * v x) + ⟪gradient u x, gradient v x⟫) := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    have h := heig x hx
    rw [real_inner_comm]
    have : Δ u x = -(lam * u x) := by linarith
    rw [this]
    ring
  have hL' : ∫ x in Ω, (-lam * (u x * v x) + ⟪gradient u x, gradient v x⟫) =
      -lam * (∫ x in Ω, u x * v x) + ∫ x in Ω, ⟪gradient u x, gradient v x⟫ := by
    rw [integral_add (huv_int.const_mul _) hgrad_int, integral_const_mul]
  have hR : ∫ x, v x * ⟪gradient u x, outwardNormal Ω x⟫ ∂boundaryMeasure Ω =
      -(β * ∫ x, u x * v x ∂boundaryMeasure Ω) := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_mem_frontier_boundaryMeasure.mono fun x hx => ?_)
    simp only
    rw [hRobin x hx]
    ring
  rw [hL, hL', hR] at hG
  linarith

/-- **Positivity of Robin eigenvalues** (`β > 0`): a nontrivial `C²` eigenfunction
(`−Δu = λu` in `Ω`, `⟪∇u, ν⟫ = −βu` on `∂Ω`) has `λ > 0`. From the eigenvalue identity with
`v = u`, `λ ∫_Ω u² = ∫_Ω |∇u|² + β ∫_{∂Ω} u² ≥ 0` and `∫_Ω u² > 0`, so `λ ≥ 0`; and `λ = 0`
would make `u` a harmonic function with the homogeneous Robin condition, hence `u ≡ 0`
(`robin_eq_zero`). -/
theorem robin_eigenvalue_pos [Nontrivial E] (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasCkBoundary 1 Ω) (hconn : IsPreconnected Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) {β lam : ℝ} (hβ : 0 < β) (heig : ∀ x ∈ Ω, -Δ u x = lam * u x)
    (hRobin : ∀ x ∈ frontier Ω, ⟪gradient u x, outwardNormal Ω x⟫ = -(β * u x))
    (hne : ∃ x ∈ Ω, u x ≠ 0) : 0 < lam := by
  obtain ⟨x₀, hx₀, hux₀⟩ := hne
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hE := robin_eigen_identity hΩ hb hC1 hO hΩO hu hu heig hRobin
  have h1 : 0 ≤ ∫ x in Ω, ⟪gradient u x, gradient u x⟫ :=
    setIntegral_nonneg hΩ.measurableSet fun x _ => real_inner_self_nonneg
  have h2 : 0 ≤ ∫ x, u x * u x ∂boundaryMeasure Ω := integral_nonneg fun x => mul_self_nonneg _
  -- `∫_Ω u² > 0`
  have hu2_int : IntegrableOn (fun x => u x * u x) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO (hu.continuousOn.mul hu.continuousOn)
  have hu2_nn : 0 ≤ ∫ x in Ω, u x * u x :=
    setIntegral_nonneg hΩ.measurableSet fun x _ => mul_self_nonneg _
  have hu2_pos : 0 < ∫ x in Ω, u x * u x := by
    rcases hu2_nn.lt_or_eq with h | h
    · exact h
    · exfalso
      have := eq_zero_of_nonneg_of_setIntegral_eq_zero hΩ
        ((hu.continuousOn.mul hu.continuousOn).mono hΩsub) (fun x _ => mul_self_nonneg _)
        hu2_int h.symm x₀ hx₀
      exact hux₀ (mul_self_eq_zero.mp this)
  -- `λ ≥ 0`
  have hlam_nn : 0 ≤ lam := by
    by_contra hneg
    have : lam * ∫ x in Ω, u x * u x < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hu2_pos
    linarith [mul_nonneg hβ.le h2]
  -- `λ ≠ 0`: otherwise `u` is harmonic with the homogeneous Robin condition
  rcases hlam_nn.lt_or_eq with h | h
  · exact h
  · exfalso
    have hlap : ∀ x ∈ Ω, Δ u x = 0 := fun x hx => by
      have := heig x hx
      rw [← h] at this
      linarith
    exact hux₀ (robin_eq_zero hΩ hb hC1 hconn hO hΩO hu hβ hlap hRobin x₀ (subset_closure hx₀))

/-- **Orthogonality of Robin eigenfunctions**: eigenfunctions for distinct eigenvalues are
orthogonal in `L²(Ω)`. The eigenvalue identity is applied to `(u, v)` and to `(v, u)`; the
right-hand sides agree (the Robin energy form is symmetric), so `(λ − μ) ∫_Ω u v = 0`. -/
theorem robin_eigenfunctions_orthogonal (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u v : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hv : ContDiffOn ℝ 2 v O) {β lam mu : ℝ}
    (heig_u : ∀ x ∈ Ω, -Δ u x = lam * u x)
    (hRobin_u : ∀ x ∈ frontier Ω, ⟪gradient u x, outwardNormal Ω x⟫ = -(β * u x))
    (heig_v : ∀ x ∈ Ω, -Δ v x = mu * v x)
    (hRobin_v : ∀ x ∈ frontier Ω, ⟪gradient v x, outwardNormal Ω x⟫ = -(β * v x))
    (hne : lam ≠ mu) : ∫ x in Ω, u x * v x = 0 := by
  have h1 := robin_eigen_identity hΩ hb hC1 hO hΩO hu hv heig_u hRobin_u
  have h2 := robin_eigen_identity hΩ hb hC1 hO hΩO hv hu heig_v hRobin_v
  have hvu : ∫ x in Ω, v x * u x = ∫ x in Ω, u x * v x :=
    setIntegral_congr_fun hΩ.measurableSet fun x _ => mul_comm _ _
  have hvu' : ∫ x, v x * u x ∂boundaryMeasure Ω = ∫ x, u x * v x ∂boundaryMeasure Ω :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have hgrad : ∫ x in Ω, ⟪gradient v x, gradient u x⟫ = ∫ x in Ω, ⟪gradient u x, gradient v x⟫ :=
    setIntegral_congr_fun hΩ.measurableSet fun x _ => real_inner_comm _ _
  rw [hvu, hvu', hgrad] at h2
  have : (lam - mu) * ∫ x in Ω, u x * v x = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

end Elliptic
