import PDE.Equations.Elliptic.MaximumPrinciples.HopfLemma
import PDE.Basics.LaplacianBridge

/-!
# Uniqueness up to constants for the Neumann problem via the Hopf lemma

On a bounded connected domain satisfying the interior sphere condition, a harmonic function
`w ∈ C²(U) ∩ C¹(Ū)` with zero normal derivative is constant: by the strong maximum principle a
nonconstant `w` attains its maximum only on `∂U`, and there the Hopf boundary-point lemma gives
`∂_ν w > 0`, contradicting the Neumann condition. Consequently two classical solutions of
`−Δu = f`, `∂_ν u = h` differ by a constant.
-/

open Set Bornology
open scoped RealInnerProductSpace

namespace Elliptic

/-- The general elliptic operator with `A = I`, `b = 0`, `c = 0` is `−Δ` (at `C²` points). -/
theorem ellipticOp_identity_eq_neg_laplacian {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (_hu : ContDiffAt ℝ 2 u x) :
    ellipticOp (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ _ => 0) (fun _ => 0) u x
      = -Heat.laplacian u x := by
  -- Step 1: Simplify ellipticOp: b=0 and c=0 terms vanish
  simp only [ellipticOp, zero_mul, Finset.sum_const_zero, add_zero]
  -- Step 2: Simplify the Matrix.one entries: (1 : Matrix) i j = if i = j then 1 else 0
  simp only [Matrix.one_apply]
  -- Step 3: Inner sum collapses via ite
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  -- Step 4: Bridge to Heat.laplacian via Mathlib
  rw [Basics.laplacian_eq_mathlib]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
      (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [EuclideanSpace.basisFun_apply, hessianEntry]

/-- **Harmonic functions with zero Neumann data are constant.** `U` bounded open connected with an
interior tangent ball at every boundary point whose outward normal is `ν x₀ = (x₀ − y)/r`;
`w` continuous on `Ū`, differentiable at boundary points, `C²` and harmonic in `U`, with
`∂_ν w = 0` on `∂U`. -/
theorem harmonic_const_of_neumann_zero {n : ℕ} (_hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hb : IsBounded U) (hconn : IsPreconnected U) {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsphere : ∀ x₀ ∈ frontier U, ∃ (y : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧ Metric.ball y r ⊆ U ∧
      x₀ ∈ Metric.sphere y r ∧ ν x₀ = (1 / r) • (x₀ - y))
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hcont : ContinuousOn w (closure U))
    (hdiff : ∀ x ∈ frontier U, DifferentiableAt ℝ w x) (hsmooth : ∀ x ∈ U, ContDiffAt ℝ 2 w x)
    (hharm : ∀ x ∈ U, Heat.laplacian w x = 0) (hbc : ∀ x ∈ frontier U, fderiv ℝ w x (ν x) = 0) :
    ∃ C : ℝ, ∀ x ∈ closure U, w x = C := by
  -- Handle the degenerate case: U = ∅
  by_cases hUne : U.Nonempty
  · -- Step 1: Get a maximizer on compact closure U
    have hcomp : IsCompact (closure U) := hb.isCompact_closure
    obtain ⟨xm, hxm_mem, hxm_max⟩ := hcomp.exists_isMaxOn hUne.closure hcont
    -- Step 2: The subsolution condition: ellipticOp ... w x ≤ 0
    have hsub : ∀ x ∈ U, ellipticOp (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
        (fun _ _ => 0) (fun _ => 0) w x ≤ 0 := by
      intro x hx
      rw [ellipticOp_identity_eq_neg_laplacian (hsmooth x hx), hharm x hx, neg_zero]
    -- Step 3: IsUniformlyElliptic for the identity matrix
    have hA : IsUniformlyElliptic (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) U 1 := by
      refine ⟨one_pos, fun x _ ξ => ?_⟩
      simp only [one_mul, Matrix.one_mulVec]
      exact le_of_eq (by simp [dotProduct, sq])
    -- Step 4: Symmetry, boundedness of A and b
    have hAsymm : ∀ x ∈ U, ((1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
      fun _ _ => Matrix.isSymm_one
    have hAbd : ∀ x ∈ U, ∀ i j, |(1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 := by
      intro _ _ i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
    have hbz : ∀ x ∈ U, ∀ i, |(0 : Fin n → ℝ) i| ≤ 0 := by
      intro _ _ i; simp
    -- Helper: extend constancy from U to closure U by continuity
    have extend_const : ∀ C : ℝ, (∀ x ∈ U, w x = C) → ∀ x ∈ closure U, w x = C := by
      intro C hC x hx
      exact Set.EqOn.of_subset_closure (s := U) (t := closure U)
        hC hcont continuousOn_const subset_closure Subset.rfl hx
    -- Step 5: Case split on whether max is attained in interior or on boundary
    by_cases hxmU : xm ∈ U
    · -- Case A: interior maximum → strong max principle gives w constant on U
      exact ⟨w xm, extend_const (w xm)
        (strong_max_principle hU hconn hA hAsymm hAbd hbz hcont hsmooth hsub hxmU
          (fun x hx => hxm_max (subset_closure hx)))⟩
    · -- Case B: xm ∈ frontier U (boundary maximum)
      have hxm_fr : xm ∈ frontier U := by
        refine ⟨hxm_mem, ?_⟩
        rwa [hU.interior_eq]
      -- Subcase: check if there is an interior maximum point too
      by_cases hc : ∃ x ∈ U, w x = w xm
      · -- There's an interior point with maximum value → strong max principle → constant
        obtain ⟨xi, hxi, hxi_eq⟩ := hc
        have hconst_U : ∀ x ∈ U, w x = w xi :=
          strong_max_principle hU hconn hA hAsymm hAbd hbz hcont hsmooth hsub hxi
            (fun x hx => by rw [hxi_eq]; exact hxm_max (subset_closure hx))
        exact ⟨w xm, extend_const (w xm)
          (fun x hx => by rw [hconst_U x hx, hxi_eq])⟩
      · -- No interior max: ∀ x ∈ U, w x < w xm
        push Not at hc
        have hstrict_U : ∀ x ∈ U, w x < w xm := fun x hx =>
          lt_of_le_of_ne (hxm_max (subset_closure hx)) (hc x hx)
        -- Get the sphere data from hsphere
        obtain ⟨y, r, hr, hball, hx₀_sphere, hnu⟩ := hsphere xm hxm_fr
        -- Apply Hopf boundary-point lemma
        obtain ⟨κ, hκ_pos, hκ_evt⟩ := hopf_boundary_point hU hA hAsymm hAbd hbz
          hcont hsmooth hsub hr hball hx₀_sphere hxm_mem
          (fun x hx => hstrict_U x (hball hx))
        -- Contradiction: Hopf gives positive normal derivative but Neumann says 0
        exfalso
        have hdiff_xm : DifferentiableAt ℝ w xm := hdiff xm hxm_fr
        -- fderiv ℝ w xm (y - xm) = 0 from Neumann condition
        have hdir_zero : fderiv ℝ w xm (y - xm) = 0 := by
          have hveq : y - xm = (-r) • ν xm := by
            rw [hnu, smul_smul]
            have : -r * (1 / r) = -1 := by field_simp
            rw [this, neg_one_smul, neg_sub]
          rw [hveq, map_smul, hbc xm hxm_fr, smul_zero]
        -- HasDerivAt along the ray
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
        -- isLittleO: w(xm + s(y-xm)) - w xm = o(s)
        have hiso := hder.isLittleO
        simp only [zero_smul, add_zero, sub_zero, smul_eq_mul, mul_zero] at hiso
        -- upper bound on w xm - w(xm + s(y-xm)) from isLittleO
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
        -- Contradiction: Hopf gives κ*s ≤ diff, but diff ≤ (κ/2)*s
        have hfalse : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
          filter_upwards [hκ_evt, h_small, self_mem_nhdsWithin] with s h1 h2 hs_pos
          rw [Set.mem_Ioi] at hs_pos; nlinarith
        exact absurd hfalse (by simp [Filter.eventually_false_iff_eq_bot,
          (inferInstance : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0))).ne])
  · -- U = ∅ case: closure U = ∅, any C works
    rw [Set.not_nonempty_iff_eq_empty] at hUne
    subst hUne
    exact ⟨0, fun x hx => absurd hx (by simp)⟩

end Elliptic
