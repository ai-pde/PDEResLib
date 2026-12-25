import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import PDE.Background.CalculusMeasureTheory.DivergenceTheorem.GeneralizedDivergence

/-!
# Uniqueness for the Robin problem for the Laplacian in ℝⁿ

Energy-method uniqueness for the Robin boundary-value problem

    Δu = f in Ω,   ∂u/∂n + βu = g on ∂Ω,   β > 0,

on a bounded open `C¹` domain `Ω ⊆ ℝⁿ` (ambient space
`GeneralizedDivergenceStandalone.EN m`, `n = m + 1 ≥ 2`).

The two main results, both about the difference `w` of two solutions:

* `robin_energy_identity`: if `Δw = 0` on `Ω` and `⟪∇w, ν⟫ = -β w` on
  `∂Ω`, then `∫_Ω ‖∇w‖² + β ∫_{∂Ω} w² dμHE[m] = 0` — Green's first
  identity (`GeneralizedDivergenceStandalone.green_first_identity`) with
  `u = v = w`, the cross term `w·Δw` dying on `Ω`.
* `robin_eq_zero`: under the same hypotheses, with `β > 0` and `Ω`
  connected and nonempty, `w ≡ 0` on `closure Ω`.  Both terms of the
  energy identity are nonnegative, so the Dirichlet energy vanishes;
  a continuous nonnegative integrand with zero integral vanishes on the
  open set, so `∇w ≡ 0` and `w` is a constant `K` on the connected `Ω`,
  hence on `closure Ω` by continuity.  At a boundary point (the frontier
  of a bounded nonempty open set is nonempty) the gradient — continuous
  on a neighborhood of `closure Ω` and zero on `Ω` — is zero, so the
  Robin condition reads `0 = -β K`, forcing `K = 0`.

Supporting pointwise calculus (`gradient_sub_of_contDiffOn`,
`laplacian_sub_of_contDiffOn`, `eq_zero_of_nonneg_of_setIntegral_eq_zero`)
is proved here for the ambient space `EN m`.

These lemmas are consumed by `Problems/GraduateTrain/Problem789.lean`.
-/

open MeasureTheory Set Bornology
open scoped RealInnerProductSpace ENNReal Topology
open GeneralizedDivergenceStandalone

namespace Laplace

variable {m : ℕ} {Ω : Set (EN m)}

/-- Gradient of a difference of two functions differentiable on an open
set: `∇(u − v) = ∇u − ∇v` pointwise. -/
lemma gradient_sub_of_contDiffOn {O : Set (EN m)} (hO : IsOpen O)
    {u v : EN m → ℝ} (hu : ContDiffOn ℝ 1 u O) (hv : ContDiffOn ℝ 1 v O)
    {x : EN m} (hx : x ∈ O) :
    gradient (fun y => u y - v y) x = gradient u x - gradient v x := by
  unfold gradient
  rw [fderiv_fun_sub (differentiableAt_of_contDiffOn hO hu hx)
    (differentiableAt_of_contDiffOn hO hv hx), map_sub]

/-- Laplacian of a difference of two `C²` functions on an open set:
`Δ(u − v) = Δu − Δv` pointwise (linearity of the divergence of the
gradient field). -/
lemma laplacian_sub_of_contDiffOn {O : Set (EN m)} (hO : IsOpen O)
    {u v : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O) (hv : ContDiffOn ℝ 2 v O)
    {x : EN m} (hx : x ∈ O) :
    laplacian (fun y => u y - v y) x = laplacian u x - laplacian v x := by
  have hu1 : ContDiffOn ℝ 1 u O := hu.of_le one_le_two
  have hv1 : ContDiffOn ℝ 1 v O := hv.of_le one_le_two
  -- the gradient field of the difference agrees near `x` with the
  -- difference of the gradient fields
  have hev : (fun y => gradient (fun z => u z - v z) y)
      =ᶠ[nhds x] fun y => gradient u y - gradient v y := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact gradient_sub_of_contDiffOn hO hu1 hv1 hy
  have hgu : DifferentiableAt ℝ (fun y => gradient u y) x :=
    differentiableAt_of_contDiffOn' hO (contDiffOn_gradient hO hu) hx
  have hgv : DifferentiableAt ℝ (fun y => gradient v y) x :=
    differentiableAt_of_contDiffOn' hO (contDiffOn_gradient hO hv) hx
  unfold laplacian div
  rw [hev.fderiv_eq, fderiv_fun_sub hgu hgv]
  simp [inner_sub_left, Finset.sum_sub_distrib]

/-- **Vanishing of a continuous nonnegative integrand with zero
integral**: if `f` is continuous and nonnegative on the open set `Ω`,
integrable on `Ω`, and `∫_Ω f = 0`, then `f = 0` everywhere on `Ω`.
(If `f x₀ > 0`, the open set `Ω ∩ {f > 0}` is nonempty, hence of
positive volume, contradicting `f =ᵐ 0` on `Ω`.) -/
lemma eq_zero_of_nonneg_of_setIntegral_eq_zero (hΩ : IsOpen Ω)
    {f : EN m → ℝ} (hf : ContinuousOn f Ω) (h0 : ∀ x ∈ Ω, 0 ≤ f x)
    (hint : IntegrableOn f Ω volume) (hzero : ∫ x in Ω, f x = 0) :
    ∀ x ∈ Ω, f x = 0 := by
  have h_ae_nonneg : 0 ≤ᵐ[volume.restrict Ω] f := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy using h0 y hy
  have h_ae_zero : f =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae h_ae_nonneg hint).mp hzero
  intro x hx
  by_contra hne
  have hpos : 0 < f x := lt_of_le_of_ne (h0 x hx) (Ne.symm hne)
  have h_open : IsOpen (Ω ∩ f ⁻¹' Set.Ioi 0) :=
    hf.isOpen_inter_preimage hΩ isOpen_Ioi
  have h_vol_pos : 0 < volume (Ω ∩ f ⁻¹' Set.Ioi 0) :=
    h_open.measure_pos volume ⟨x, hx, hpos⟩
  have h_null : volume {y | ¬(y ∈ Ω → f y = 0)} = 0 :=
    (ae_restrict_iff' hΩ.measurableSet).mp h_ae_zero
  refine absurd (measure_mono_null (fun y hy => ?_) h_null) h_vol_pos.ne'
  rcases hy with ⟨hyΩ, hyf⟩
  simp only [Set.mem_setOf_eq, Classical.not_imp]
  exact ⟨hyΩ, (Set.mem_preimage.mp hyf).ne'⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- A nonempty bounded open subset of the (connected, nontrivial)
ambient space `EN m` has nonempty frontier: otherwise it would be
clopen, hence the whole space, contradicting boundedness. -/
lemma frontier_nonempty_of_isOpen_isBounded
    (hb : IsBounded Ω) (hne : Ω.Nonempty) : (frontier Ω).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hclopen : IsClopen Ω := isClopen_iff_frontier_eq_empty.mpr hemp
  haveI hpre : PreconnectedSpace (EN m) :=
    ⟨(convex_univ : Convex ℝ (Set.univ : Set (EN m))).isPreconnected⟩
  haveI hnt : Nontrivial (EN m) :=
    ⟨0, WithLp.toLp 2 (0, 1), fun h => by
      simpa using congrArg (fun z => (WithLp.ofLp z).2) h⟩
  rcases isClopen_iff.mp hclopen with h | h
  · exact hne.ne_empty h
  · exact NormedSpace.unbounded_univ ℝ (EN m) (h ▸ hb)

variable {ν : EN m → EN m}

/-- **Robin energy identity**: if `w` is `C²` on a neighborhood of
`closure Ω`, harmonic on `Ω`, and satisfies the homogeneous Robin
condition `⟪∇w, ν⟫ = -β w` on `∂Ω`, then

    ∫_Ω ‖∇w‖² + β ∫_{∂Ω} w² dμHE[m] = 0.

Green's first identity with `u = v = w`: the cross term `w Δw` dies on
`Ω`, and the Robin condition rewrites the boundary flux as `-β w²`. -/
theorem robin_energy_identity (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) (hC1 : HasC1Boundary Ω) {O : Set (EN m)}
    (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {w : EN m → ℝ}
    (hw : ContDiffOn ℝ 2 w O) (hν : IsOutwardNormal Ω ν) {β : ℝ}
    (hlap : ∀ x ∈ Ω, laplacian w x = 0)
    (hRobin : ∀ x ∈ frontier Ω, ⟪gradient w x, ν x⟫ = -(β * w x)) :
    (∫ x in Ω, ‖gradient w x‖ ^ 2)
      + β * ∫ x in frontier Ω, w x ^ 2 ∂μHE[m] = 0 := by
  have hG := green_first_identity hm hΩ hb hC1 hO hΩO
    (hw.of_le one_le_two) hw hν
  have hL : ∫ x in Ω, (w x * laplacian w x + ⟪gradient w x, gradient w x⟫)
      = ∫ x in Ω, ‖gradient w x‖ ^ 2 := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    rw [hlap x hx, real_inner_self_eq_norm_sq]
    ring
  have hR : ∫ x in frontier Ω, w x * ⟪gradient w x, ν x⟫ ∂μHE[m]
      = -(β * ∫ x in frontier Ω, w x ^ 2 ∂μHE[m]) := by
    rw [← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet
      fun x hx => ?_
    rw [hRobin x hx]
    ring
  rw [hL, hR] at hG
  linarith

/-- **Uniqueness engine for the Robin problem**: a function `w`, `C²` on
a neighborhood of `closure Ω`, harmonic on the open bounded connected
nonempty `C¹` domain `Ω`, and satisfying `⟪∇w, ν⟫ = -β w` on `∂Ω` with
`β > 0`, vanishes identically on `closure Ω`.

Route (the informal solution's energy argument): both terms of the Robin
energy identity are nonnegative, so `∫_Ω ‖∇w‖² = 0`; the integrand is
continuous and nonnegative, hence `∇w ≡ 0` on `Ω`, so `w` is a constant
`K` on the connected `Ω` and — by continuity — on `closure Ω`.  The
frontier of a bounded nonempty open set is nonempty; at a frontier point
`∇w = 0` (continuity of `∇w` up to the closure), so the Robin condition
reads `0 = -β K`, forcing `K = 0`. -/
theorem robin_eq_zero (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) (hconn : IsPreconnected Ω) (hne : Ω.Nonempty)
    {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {w : EN m → ℝ}
    (hw : ContDiffOn ℝ 2 w O) (hν : IsOutwardNormal Ω ν) {β : ℝ}
    (hβ : 0 < β) (hlap : ∀ x ∈ Ω, laplacian w x = 0)
    (hRobin : ∀ x ∈ frontier Ω, ⟪gradient w x, ν x⟫ = -(β * w x)) :
    ∀ x ∈ closure Ω, w x = 0 := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  -- Step 1: the energy identity, and nonnegativity of both terms.
  have hE := robin_energy_identity hm hΩ hb hC1 hO hΩO hw hν hlap hRobin
  have h1 : 0 ≤ ∫ x in Ω, ‖gradient w x‖ ^ 2 :=
    setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
  have h2 : 0 ≤ ∫ x in frontier Ω, w x ^ 2 ∂μHE[m] :=
    setIntegral_nonneg isClosed_frontier.measurableSet fun x _ => sq_nonneg _
  have hβ2 : 0 ≤ β * ∫ x in frontier Ω, w x ^ 2 ∂μHE[m] :=
    mul_nonneg hβ.le h2
  have hE1 : ∫ x in Ω, ‖gradient w x‖ ^ 2 = 0 := by linarith
  -- Step 2: the gradient vanishes on Ω.
  have hgradC : ContinuousOn (fun y => gradient w y) O :=
    (contDiffOn_gradient hO hw).continuousOn
  have hnormsqC : ContinuousOn (fun y => ‖gradient w y‖ ^ 2) O :=
    hgradC.norm.pow 2
  have hgrad0 : ∀ x ∈ Ω, gradient w x = 0 := by
    intro x hx
    have h := eq_zero_of_nonneg_of_setIntegral_eq_zero hΩ
      (hnormsqC.mono hΩsub) (fun y _ => sq_nonneg _)
      (integrableOn_of_continuousOn hb hΩO hnormsqC) hE1 x hx
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
  -- Step 3: w is a constant K on the connected Ω…
  have hdf0 : Set.EqOn (fderiv ℝ w) 0 Ω := fun x hx =>
    ContinuousLinearMap.ext fun v => by
      rw [← inner_gradient_apply, hgrad0 x hx, inner_zero_left]
      simp
  have hdiff : DifferentiableOn ℝ w Ω :=
    ((hw.of_le one_le_two).mono hΩsub).differentiableOn one_ne_zero
  obtain ⟨K, hK⟩ := hΩ.exists_is_const_of_fderiv_eq_zero hconn hdiff hdf0
  -- …and hence on closure Ω, by continuity.
  have hwC : ContinuousOn w (closure Ω) := hw.continuousOn.mono hΩO
  have hKcl : ∀ y ∈ closure Ω, w y = K := by
    intro y hy
    haveI : Filter.NeBot (nhdsWithin y Ω) :=
      mem_closure_iff_nhdsWithin_neBot.mp hy
    exact tendsto_nhds_unique ((hwC y hy).mono subset_closure)
      (Filter.Tendsto.congr'
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hK).symm
        tendsto_const_nhds)
  -- Step 4: the frontier is nonempty (else Ω is clopen in the connected
  -- ambient space, hence all of it, contradicting boundedness).
  obtain ⟨x₀, hx₀⟩ : (frontier Ω).Nonempty :=
    frontier_nonempty_of_isOpen_isBounded hb hne
  -- Step 5: ∇w = 0 at the frontier point, by continuity of ∇w on O.
  have hx₀cl : x₀ ∈ closure Ω := frontier_subset_closure hx₀
  have hgrad0x₀ : gradient w x₀ = 0 := by
    haveI : Filter.NeBot (nhdsWithin x₀ Ω) :=
      mem_closure_iff_nhdsWithin_neBot.mp hx₀cl
    exact tendsto_nhds_unique
      (((hgradC x₀ (hΩO hx₀cl)).mono hΩsub).mono_of_mem_nhdsWithin
        self_mem_nhdsWithin)
      (Filter.Tendsto.congr'
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hgrad0).symm
        tendsto_const_nhds)
  -- Step 6: the Robin condition at x₀ forces K = 0.
  have hβK : β * K = 0 := by
    have h := hRobin x₀ hx₀
    rw [hgrad0x₀, inner_zero_left, hKcl x₀ hx₀cl] at h
    linarith
  have hK0 : K = 0 := by
    rcases mul_eq_zero.mp hβK with h | h
    · exact absurd h hβ.ne'
    · exact h
  intro x hx
  rw [hKcl x hx, hK0]


/-! ### The Robin eigenvalue problem

`−Δu = λu` in `Ω`, `∂_ν u + βu = 0` on `∂Ω`: all eigenvalues are positive and eigenfunctions
with distinct eigenvalues are `L²(Ω)`-orthogonal. -/

/-- **Robin eigenvalue identity**: if `−Δu = λu` on `Ω` and `⟪∇u, ν⟫ = −βu` on `∂Ω`, then for
every `C²` function `v`,

    λ ∫_Ω u v = ∫_Ω ⟪∇u, ∇v⟫ + β ∫_{∂Ω} u v dμHE[m].

(Green's first identity with the pair `(v, u)`; the Robin condition rewrites the boundary flux.) -/
theorem robin_eigen_identity (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) (hC1 : HasC1Boundary Ω) {O : Set (EN m)}
    (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u v : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hv : ContDiffOn ℝ 2 v O) (hν : IsOutwardNormal Ω ν) {β lam : ℝ}
    (heig : ∀ x ∈ Ω, -laplacian u x = lam * u x)
    (hRobin : ∀ x ∈ frontier Ω, ⟪gradient u x, ν x⟫ = -(β * u x)) :
    lam * ∫ x in Ω, u x * v x =
      (∫ x in Ω, ⟪gradient u x, gradient v x⟫) + β * ∫ x in frontier Ω, u x * v x ∂μHE[m] := by
  have hG := green_first_identity hm hΩ hb hC1 hO hΩO (hv.of_le one_le_two) hu hν
  have huv_int : IntegrableOn (fun x => u x * v x) Ω :=
    integrableOn_of_continuousOn hb hΩO (hu.continuousOn.mul hv.continuousOn)
  have hgrad_int : IntegrableOn (fun x => ⟪gradient u x, gradient v x⟫) Ω :=
    integrableOn_of_continuousOn hb hΩO
      ((contDiffOn_gradient hO hu).continuousOn.inner (contDiffOn_gradient hO hv).continuousOn)
  have hL : ∫ x in Ω, (v x * laplacian u x + ⟪gradient v x, gradient u x⟫)
      = ∫ x in Ω, (-lam * (u x * v x) + ⟪gradient u x, gradient v x⟫) := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    have h := heig x hx
    rw [real_inner_comm]
    have : laplacian u x = -(lam * u x) := by linarith
    rw [this]
    ring
  have hL' : ∫ x in Ω, (-lam * (u x * v x) + ⟪gradient u x, gradient v x⟫)
      = -lam * (∫ x in Ω, u x * v x) + ∫ x in Ω, ⟪gradient u x, gradient v x⟫ := by
    rw [integral_add (huv_int.const_mul _) hgrad_int, integral_const_mul]
  have hR : ∫ x in frontier Ω, v x * ⟪gradient u x, ν x⟫ ∂μHE[m]
      = -(β * ∫ x in frontier Ω, u x * v x ∂μHE[m]) := by
    rw [← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx => ?_
    rw [hRobin x hx]
    ring
  rw [hL, hL', hR] at hG
  linarith

/-- **Positivity of Robin eigenvalues** (`β > 0`): a nontrivial `C²` eigenfunction
(`−Δu = λu` in `Ω`, `⟪∇u, ν⟫ = −βu` on `∂Ω`) has `λ > 0`.  From the eigenvalue identity with
`v = u`, `λ ∫_Ω u² = ∫_Ω ‖∇u‖² + β ∫_{∂Ω} u² ≥ 0` and `∫_Ω u² > 0`, so `λ ≥ 0`; and `λ = 0`
would make `u` a harmonic function with the homogeneous Robin condition, hence `u ≡ 0`
(`robin_eq_zero`). -/
theorem robin_eigenvalue_pos (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) (hconn : IsPreconnected Ω)
    {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hν : IsOutwardNormal Ω ν) {β lam : ℝ} (hβ : 0 < β)
    (heig : ∀ x ∈ Ω, -laplacian u x = lam * u x)
    (hRobin : ∀ x ∈ frontier Ω, ⟪gradient u x, ν x⟫ = -(β * u x))
    (hne : ∃ x ∈ Ω, u x ≠ 0) : 0 < lam := by
  obtain ⟨x₀, hx₀, hux₀⟩ := hne
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hE := robin_eigen_identity hm hΩ hb hC1 hO hΩO hu hu hν heig hRobin
  have h1 : 0 ≤ ∫ x in Ω, ⟪gradient u x, gradient u x⟫ :=
    setIntegral_nonneg hΩ.measurableSet fun x _ => real_inner_self_nonneg
  have h2 : 0 ≤ ∫ x in frontier Ω, u x * u x ∂μHE[m] :=
    setIntegral_nonneg isClosed_frontier.measurableSet fun x _ => mul_self_nonneg _
  -- `∫_Ω u² > 0`
  have hu2_int : IntegrableOn (fun x => u x * u x) Ω :=
    integrableOn_of_continuousOn hb hΩO (hu.continuousOn.mul hu.continuousOn)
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
    have hneg' : lam < 0 := lt_of_not_ge hneg
    have : lam * ∫ x in Ω, u x * u x < 0 := mul_neg_of_neg_of_pos hneg' hu2_pos
    linarith [mul_nonneg hβ.le h2]
  -- `λ ≠ 0`: otherwise `u` is harmonic with the homogeneous Robin condition
  rcases hlam_nn.lt_or_eq with h | h
  · exact h
  · exfalso
    have hlap : ∀ x ∈ Ω, laplacian u x = 0 := fun x hx => by
      have := heig x hx
      rw [← h] at this
      linarith
    exact hux₀ (robin_eq_zero hm hΩ hb hC1 hconn ⟨x₀, hx₀⟩ hO hΩO hu hν hβ hlap hRobin x₀
      (subset_closure hx₀))

/-- **Orthogonality of Robin eigenfunctions**: eigenfunctions for distinct eigenvalues are
orthogonal in `L²(Ω)`.  The eigenvalue identity is applied to `(u, v)` and to `(v, u)`; the
right-hand sides agree (the Robin energy form is symmetric), so `(λ − μ) ∫_Ω u v = 0`. -/
theorem robin_eigenfunctions_orthogonal (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {u v : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O) (hv : ContDiffOn ℝ 2 v O)
    (hν : IsOutwardNormal Ω ν) {β lam mu : ℝ}
    (heig_u : ∀ x ∈ Ω, -laplacian u x = lam * u x)
    (hRobin_u : ∀ x ∈ frontier Ω, ⟪gradient u x, ν x⟫ = -(β * u x))
    (heig_v : ∀ x ∈ Ω, -laplacian v x = mu * v x)
    (hRobin_v : ∀ x ∈ frontier Ω, ⟪gradient v x, ν x⟫ = -(β * v x))
    (hne : lam ≠ mu) : ∫ x in Ω, u x * v x = 0 := by
  have h1 := robin_eigen_identity hm hΩ hb hC1 hO hΩO hu hv hν heig_u hRobin_u
  have h2 := robin_eigen_identity hm hΩ hb hC1 hO hΩO hv hu hν heig_v hRobin_v
  have hvu : ∫ x in Ω, v x * u x = ∫ x in Ω, u x * v x :=
    setIntegral_congr_fun hΩ.measurableSet fun x _ => mul_comm _ _
  have hvu' : ∫ x in frontier Ω, v x * u x ∂μHE[m] = ∫ x in frontier Ω, u x * v x ∂μHE[m] :=
    setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ => mul_comm _ _
  have hgrad : ∫ x in Ω, ⟪gradient v x, gradient u x⟫ = ∫ x in Ω, ⟪gradient u x, gradient v x⟫ :=
    setIntegral_congr_fun hΩ.measurableSet fun x _ => real_inner_comm _ _
  rw [hvu, hvu', hgrad] at h2
  have : (lam - mu) * ∫ x in Ω, u x * v x = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact h

end Laplace
