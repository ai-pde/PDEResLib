import PDE.Equations.Elliptic.MaximumPrinciples.NeumannUniquenessHopf

/-!
# Neumann problems for `Δu + a·∇u = f`: subsolutions with zero Neumann data are constant

For a general second-order operator `L = −Σ aᵢⱼ ∂ᵢⱼ + Σ bᵢ ∂ᵢ` (no zeroth-order term) on a bounded
connected domain with the interior sphere condition, a subsolution `Lu ≤ 0` which is `C¹` up to
the boundary and has vanishing normal derivative is constant (`const_of_subsolution_neumann_zero`):
its maximum is attained either in the interior — then the strong maximum principle applies — or
only on the boundary, where the Hopf boundary-point lemma gives a strictly positive outward normal
derivative, contradicting the Neumann condition. This generalises
`Elliptic.harmonic_const_of_neumann_zero` (`b = 0`).

Specialised to `Δu + a(x)·∇u = f ≥ 0`, `∂_νu = 0` (UMD written exam, August 1996, Problem 1(a);
graduate training problem 1216): `u` is constant and `f = 0` (`neumann_drift_const_of_nonneg`).
The bridge `ellipticOp 1 (−a) 0 u = −(Δu + ⟪a, ∇u⟫)` between the elliptic layer and Mathlib's
Laplacian/gradient is `ellipticOp_one_drift_eq`.
-/

open Set Bornology Filter Topology
open scoped RealInnerProductSpace Laplacian

namespace Elliptic

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Subsolutions with zero Neumann data are constant.** `U` bounded open connected with an
interior tangent ball at every boundary point whose outward normal is `ν x₀ = (x₀ − y)/r`; `u`
continuous on `Ū`, differentiable at boundary points, `C²` in `U` with `ellipticOp A b 0 u ≤ 0`
(uniformly elliptic symmetric `A`, bounded `A`, `b`), and `∂_ν u = 0` on `∂U`. -/
theorem const_of_subsolution_neumann_zero {U : Set E} (hU : IsOpen U)
    (hb : IsBounded U) (hconn : IsPreconnected U)
    {A : E → Matrix (Fin n) (Fin n) ℝ} {b : E → Fin n → ℝ} {θ M K : ℝ}
    (hA : IsUniformlyElliptic A U θ) (hAsymm : ∀ x ∈ U, (A x).IsSymm)
    (hAbd : ∀ x ∈ U, ∀ i j, |A x i j| ≤ K) (hbM : ∀ x ∈ U, ∀ i, |b x i| ≤ M)
    {ν : E → E}
    (hsphere : ∀ x₀ ∈ frontier U, ∃ (y : E) (r : ℝ), 0 < r ∧ Metric.ball y r ⊆ U ∧
      x₀ ∈ Metric.sphere y r ∧ ν x₀ = (1 / r) • (x₀ - y))
    {w : E → ℝ} (hcont : ContinuousOn w (closure U))
    (hdiff : ∀ x ∈ frontier U, DifferentiableAt ℝ w x) (hsmooth : ∀ x ∈ U, ContDiffAt ℝ 2 w x)
    (hsub : ∀ x ∈ U, ellipticOp A b (fun _ => 0) w x ≤ 0)
    (hbc : ∀ x ∈ frontier U, fderiv ℝ w x (ν x) = 0) :
    ∃ C : ℝ, ∀ x ∈ closure U, w x = C := by
  by_cases hUne : U.Nonempty
  · have hcomp : IsCompact (closure U) := hb.isCompact_closure
    obtain ⟨xm, hxm_mem, hxm_max⟩ := hcomp.exists_isMaxOn hUne.closure hcont
    have extend_const : ∀ C : ℝ, (∀ x ∈ U, w x = C) → ∀ x ∈ closure U, w x = C := by
      intro C hC x hx
      exact Set.EqOn.of_subset_closure (s := U) (t := closure U)
        hC hcont continuousOn_const subset_closure Subset.rfl hx
    by_cases hxmU : xm ∈ U
    · exact ⟨w xm, extend_const (w xm)
        (strong_max_principle hU hconn hA hAsymm hAbd hbM hcont hsmooth hsub hxmU
          (fun x hx => hxm_max (subset_closure hx)))⟩
    · have hxm_fr : xm ∈ frontier U := by
        refine ⟨hxm_mem, ?_⟩
        rwa [hU.interior_eq]
      by_cases hc : ∃ x ∈ U, w x = w xm
      · obtain ⟨xi, hxi, hxi_eq⟩ := hc
        have hconst_U : ∀ x ∈ U, w x = w xi :=
          strong_max_principle hU hconn hA hAsymm hAbd hbM hcont hsmooth hsub hxi
            (fun x hx => by rw [hxi_eq]; exact hxm_max (subset_closure hx))
        exact ⟨w xm, extend_const (w xm)
          (fun x hx => by rw [hconst_U x hx, hxi_eq])⟩
      · push Not at hc
        have hstrict_U : ∀ x ∈ U, w x < w xm := fun x hx =>
          lt_of_le_of_ne (hxm_max (subset_closure hx)) (hc x hx)
        obtain ⟨y, r, hr, hball, hx₀_sphere, hnu⟩ := hsphere xm hxm_fr
        obtain ⟨κ, hκ_pos, hκ_evt⟩ := hopf_boundary_point hU hA hAsymm hAbd hbM
          hcont hsmooth hsub hr hball hx₀_sphere hxm_mem
          (fun x hx => hstrict_U x (hball hx))
        exfalso
        have hdiff_xm : DifferentiableAt ℝ w xm := hdiff xm hxm_fr
        have hdir_zero : fderiv ℝ w xm (y - xm) = 0 := by
          have hveq : y - xm = (-r) • ν xm := by
            rw [hnu, smul_smul]
            have : -r * (1 / r) = -1 := by field_simp
            rw [this, neg_one_smul, neg_sub]
          rw [hveq, map_smul, hbc xm hxm_fr, smul_zero]
        have hder : HasDerivAt (fun s : ℝ => w (xm + s • (y - xm)))
            (fderiv ℝ w xm (y - xm)) 0 := by
          have hline : HasDerivAt (fun s : ℝ => xm + s • (y - xm)) (y - xm) 0 := by
            have := (hasDerivAt_const 0 xm).add
              ((hasDerivAt_id (0 : ℝ)).smul_const (y - xm))
            simp only [zero_add, one_smul] at this; exact this
          have hfda : HasFDerivAt w (fderiv ℝ w xm) xm := hdiff_xm.hasFDerivAt
          rw [show xm = xm + (0 : ℝ) • (y - xm) from by simp] at hfda
          have hcomp := hfda.comp_hasDerivAt 0 hline
          simp only [show xm + (0 : ℝ) • (y - xm) = xm from by simp] at hcomp
          exact hcomp
        rw [hdir_zero] at hder
        have hiso := hder.isLittleO
        simp only [zero_smul, add_zero, sub_zero, smul_eq_mul, mul_zero] at hiso
        have h_small : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            w xm - w (xm + s • (y - xm)) ≤ κ / 2 * s := by
          have hbd : ∀ᶠ s in nhds (0 : ℝ),
              |w (xm + s • (y - xm)) - w xm| ≤ κ / 2 * |s| :=
            (hiso.def (by linarith : (0 : ℝ) < κ / 2)).mono fun s hs => by
              simp only [Real.norm_eq_abs] at hs; exact hs
          filter_upwards [hbd.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
            with s hs hs_pos
          rw [Set.mem_Ioi] at hs_pos; rw [abs_of_pos hs_pos] at hs
          linarith [neg_abs_le (w (xm + s • (y - xm)) - w xm)]
        have hfalse : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
          filter_upwards [hκ_evt, h_small, self_mem_nhdsWithin] with s h1 h2 hs_pos
          rw [Set.mem_Ioi] at hs_pos; nlinarith
        exact absurd hfalse (by simp [Filter.eventually_false_iff_eq_bot,
          (inferInstance : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0))).ne])
  · rw [Set.not_nonempty_iff_eq_empty] at hUne
    subst hUne
    exact ⟨0, fun x hx => absurd hx (by simp)⟩

/-! ### The drift operator `Δu + a·∇u` in the elliptic layer -/

/-- `⟪∇u(x), v⟫ = Du(x) v` (Riesz). -/
theorem inner_gradient_eq_fderiv (u : E → ℝ) (x v : E) : ⟪gradient u x, v⟫ = fderiv ℝ u x v :=
  InnerProductSpace.toDual_symm_apply

/-- Expansion of a directional derivative in coordinates: `Du(x) v = Σᵢ vᵢ ∂ᵢu(x)`. -/
theorem fderiv_apply_eq_sum (u : E → ℝ) (x v : E) :
    fderiv ℝ u x v = ∑ i, v i * fderiv ℝ u x (EuclideanSpace.single i 1) := by
  have hv : ∑ i, v i • EuclideanSpace.single i (1 : ℝ) = v := by
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using h
  conv_lhs => rw [← hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

/-- **Bridge**: `ellipticOp 1 (−a) 0 u x = −(Δu(x) + ⟪a(x), ∇u(x)⟫)` at a `C²` point. -/
theorem ellipticOp_one_drift_eq {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (a : E → E) :
    ellipticOp (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun y i => -(a y) i) (fun _ => 0) u x
      = -(Δ u x + ⟪a x, gradient u x⟫) := by
  have h0 := ellipticOp_identity_eq_neg_laplacian hu
  have hsplit : ellipticOp (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun y i => -(a y) i)
      (fun _ => 0) u x
      = ellipticOp (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ _ => 0) (fun _ => 0) u x
        + ∑ i, -(a x) i * fderiv ℝ u x (EuclideanSpace.single i 1) := by
    simp only [ellipticOp, zero_mul, Finset.sum_const_zero, add_zero]
  rw [hsplit, h0, Basics.laplacian_eq_mathlib, real_inner_comm, inner_gradient_eq_fderiv,
    fderiv_apply_eq_sum]
  have : ∑ i, -(a x) i * fderiv ℝ u x (EuclideanSpace.single i 1)
      = -∑ i, (a x) i * fderiv ℝ u x (EuclideanSpace.single i 1) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

/-- Coordinates are bounded by the norm: `|vᵢ| ≤ ‖v‖`. -/
theorem abs_coord_le_norm (v : E) (i : Fin n) : |v i| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le v i
  rwa [Real.norm_eq_abs] at this

/-- **Neumann problem with drift** (Problem 1216(a)): if `u ∈ C²(Ū)` solves
`Δu + a·∇u = f ≥ 0` in the bounded connected smooth domain `U` (interior sphere condition) with
`∂_νu = 0` on `∂U`, `a` continuous on `Ū`, then `u` is constant on `Ū` and `f = 0` on `Ū`
(for `f` continuous on `Ū`). -/
theorem neumann_drift_const_of_nonneg {U : Set E} (hU : IsOpen U)
    (hb : IsBounded U) (hconn : IsPreconnected U)
    {O : Set E} (hO : IsOpen O) (hUO : closure U ⊆ O)
    {a : E → E} (ha : ContinuousOn a (closure U))
    {ν : E → E}
    (hsphere : ∀ x₀ ∈ frontier U, ∃ (y : E) (r : ℝ), 0 < r ∧ Metric.ball y r ⊆ U ∧
      x₀ ∈ Metric.sphere y r ∧ ν x₀ = (1 / r) • (x₀ - y))
    {u f : E → ℝ} (hu : ContDiffOn ℝ 2 u O) (hf_cont : ContinuousOn f (closure U))
    (hf : ∀ x ∈ closure U, 0 ≤ f x)
    (hpde : ∀ x ∈ U, Δ u x + ⟪a x, gradient u x⟫ = f x)
    (hbc : ∀ x ∈ frontier U, ⟪gradient u x, ν x⟫ = 0) :
    (∃ C : ℝ, ∀ x ∈ closure U, u x = C) ∧ ∀ x ∈ closure U, f x = 0 := by
  have hUsub : U ⊆ O := subset_closure.trans hUO
  -- regularity of `u`
  have hcont : ContinuousOn u (closure U) := hu.continuousOn.mono hUO
  have hsmooth : ∀ x ∈ U, ContDiffAt ℝ 2 u x := fun x hx =>
    hu.contDiffAt (hO.mem_nhds (hUsub hx))
  have hdiff : ∀ x ∈ frontier U, DifferentiableAt ℝ u x := fun x hx =>
    (hu.contDiffAt (hO.mem_nhds (hUO (frontier_subset_closure hx)))).differentiableAt
      (by norm_num)
  -- the drift is bounded on `Ū`
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn ha
  set bdrift : E → Fin n → ℝ := fun y i => -(a y) i with hbdrift
  have hbM : ∀ x ∈ U, ∀ i, |bdrift x i| ≤ M := fun x hx i => by
    simp only [hbdrift, abs_neg]
    exact (abs_coord_le_norm (a x) i).trans (hM x (subset_closure hx))
  -- the identity coefficient matrix
  have hA : IsUniformlyElliptic (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) U 1 := by
    refine ⟨one_pos, fun x _ ξ => ?_⟩
    simp only [one_mul, Matrix.one_mulVec]
    exact le_of_eq (by simp [dotProduct, sq])
  have hAsymm : ∀ x ∈ U, ((1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := fun _ _ => Matrix.isSymm_one
  have hAbd : ∀ x ∈ U, ∀ i j, |(1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 := by
    intro _ _ i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
  -- `u` is a subsolution
  have hsub : ∀ x ∈ U, ellipticOp (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) bdrift (fun _ => 0)
      u x ≤ 0 := fun x hx => by
    rw [hbdrift, ellipticOp_one_drift_eq (hsmooth x hx), hpde x hx]
    linarith [hf x (subset_closure hx)]
  have hbc' : ∀ x ∈ frontier U, fderiv ℝ u x (ν x) = 0 := fun x hx => by
    rw [← inner_gradient_eq_fderiv]; exact hbc x hx
  obtain ⟨C, hC⟩ := const_of_subsolution_neumann_zero hU hb hconn hA hAsymm hAbd hbM hsphere
    hcont hdiff hsmooth hsub hbc'
  refine ⟨⟨C, hC⟩, ?_⟩
  -- `f = 0` on `U` since `u` is locally constant there, then on `Ū` by continuity
  have hfU : ∀ x ∈ U, f x = 0 := by
    intro x hx
    have hev : u =ᶠ[𝓝 x] fun _ => C := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hC y (subset_closure hy)
    have hΔ : Δ u x = 0 := by
      have h := (InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds
      rw [h, InnerProductSpace.laplacian_const]; rfl
    have hgrad : gradient u x = 0 := by
      show (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u x) = 0
      rw [hev.fderiv_eq, fderiv_const_apply, map_zero]
    rw [← hpde x hx, hΔ, hgrad, inner_zero_right, add_zero]
  intro x hx
  exact Set.EqOn.of_subset_closure (s := U) (t := closure U) hfU hf_cont continuousOn_const
    subset_closure Subset.rfl hx

end Elliptic
