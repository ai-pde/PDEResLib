import PDE.Equations.Parabolic.MaximumPrinciples.WeakMaximumPrinciple

/-!
# Minimum principle for `v_t − Δv + c v ≥ 0` with a zeroth-order term

For a bounded open `U ⊆ ℝⁿ`, `T > 0`, and `c ≥ 0` on `U × (0, T]`: a supersolution
`v_t − Δv + c v ≥ 0` that is nonnegative on the parabolic boundary is nonnegative on the whole
cylinder. The proof perturbs `w = v + εt`: at a negative interior (or top) minimum of `w` one has
`w_t ≤ 0`, `Δw ≥ 0`, `c v ≤ 0`, so `v_t − Δv + c v ≤ −ε < 0`, a contradiction; let `ε ↓ 0`.

For a coefficient `c` that is merely bounded below, `v = e^{−λt} u` with `λ ≥ −inf c` reduces to
the nonnegative case (Evans, Ch. 7, Problem 8).
-/

open Real Set Filter
open scoped Topology

namespace Elliptic

variable {n : ℕ}

/-- At an interior local minimum, the Hessian is positive semidefinite. -/
lemma hessian_psd_at_interior_min {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x₀)
    (hmin : IsLocalMin u x₀) (ξ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ iteratedFDeriv ℝ 2 u x₀ ![ξ, ξ] := by
  have h := hessian_nsd_at_interior_max hu.neg hmin.neg ξ
  rw [show (fun x => -u x) = -u from funext fun _ => rfl, iteratedFDeriv_neg_apply,
    neg_apply] at h
  linarith

end Elliptic

namespace Parabolic

variable {n : ℕ}

/-- The spatial Laplacian is homogeneous in a time-dependent scalar factor:
`Δ (a(t) u)(x,t) = a(t) Δu(x,t)`. -/
theorem spatialLaplacian_const_mul_slice (a : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    spatialLaplacian (fun y s => a s * u y s) x t = a t * spatialLaplacian u x t := by
  simp only [spatialLaplacian, Elliptic.hessianEntry, iteratedFDeriv_two_apply, Finset.mul_sum]
  congr 1; ext i
  set f := fun y => u y t
  show fderiv ℝ (fderiv ℝ (fun y => a t * f y)) x _ _ = a t * fderiv ℝ (fderiv ℝ f) x _ _
  have hfun : (fun y => a t * f y) = a t • f := by ext; simp [smul_eq_mul]
  have h1 : fderiv ℝ (a t • f) = a t • fderiv ℝ f := fderiv_const_smul_field (a t)
  rw [hfun, h1]
  have h2 : fderiv ℝ (a t • fderiv ℝ f) = a t • fderiv ℝ (fderiv ℝ f) :=
    fderiv_const_smul_field (F := EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (a t)
  rw [h2]; simp [smul_eq_mul]

/-- The spatial Laplacian of `v + εt` equals that of `v`. -/
theorem spatialLaplacian_add_linear_time (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    spatialLaplacian (fun y s => v y s + ε * s) x t = spatialLaplacian v x t := by
  simp only [spatialLaplacian, Elliptic.hessianEntry, iteratedFDeriv_two_apply]
  congr 1; ext i
  have hfeq : fderiv ℝ (fun y => v y t + ε * t) = fderiv ℝ (fun y => v y t) :=
    funext fun y => fderiv_add_const (ε * t)
  simp_rw [hfeq]

/-- **Minimum principle with nonnegative zeroth-order coefficient.** If `c ≥ 0` and
`v_t − Δv + c v ≥ 0` on `U × (0, T]`, and `v ≥ 0` on the parabolic boundary, then `v ≥ 0` on
`Ū × [0, T]`. -/
theorem nonneg_of_supersolution_zeroth_order {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hv_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => v p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (hv_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => v y t) x)
    (hv_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivAt (v x) (deriv (v x) t) t)
    (hc : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, 0 ≤ c x t)
    (hsup : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      0 ≤ deriv (v x) t - spatialLaplacian v x t + c x t * v x t)
    (hpb : ∀ p ∈ parabolicBoundary U T, 0 ≤ v p.1 p.2) :
    ∀ q ∈ closure U ×ˢ Icc 0 T, 0 ≤ v q.1 q.2 := by
  have hK_compact : IsCompact (closure U ×ˢ Icc 0 T) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hUbdd.closure).prod isCompact_Icc
  have hK_ne : (closure U ×ˢ Icc 0 T).Nonempty :=
    ⟨⟨hUne.closure.some, 0⟩, mk_mem_prod hUne.closure.some_mem (left_mem_Icc.mpr hT.le)⟩
  have heps : ∀ ε : ℝ, 0 < ε → ∀ q ∈ closure U ×ˢ Icc 0 T, 0 ≤ v q.1 q.2 + ε * q.2 := by
    intro ε hε q hq
    set w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s => v y s + ε * s
    have hw_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => w p.1 p.2)
        (closure U ×ˢ Icc 0 T) :=
      hv_cont.add ((continuous_const.mul continuous_snd).continuousOn)
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK_compact.exists_isMinOn hK_ne hw_cont
    suffices hw_p0 : 0 ≤ w p₀.1 p₀.2 by
      linarith [show w p₀.1 p₀.2 ≤ w q.1 q.2 from hp₀_min hq]
    have hx₀_cl : p₀.1 ∈ closure U := (mem_prod.mp hp₀_mem).1
    have ht₀_Icc : p₀.2 ∈ Icc 0 T := (mem_prod.mp hp₀_mem).2
    by_cases hp₀_pb : p₀ ∈ parabolicBoundary U T
    · linarith [hpb p₀ hp₀_pb, mul_nonneg hε.le ht₀_Icc.1]
    · have hp₀_not_lat : p₀.1 ∉ frontier U := fun h => hp₀_pb (Or.inr ⟨h, ht₀_Icc⟩)
      have hx₀_U : p₀.1 ∈ U := by
        rcases closure_eq_self_union_frontier U ▸ hx₀_cl with h | h
        · exact h
        · exact absurd h hp₀_not_lat
      have ht₀_Ioc : p₀.2 ∈ Ioc 0 T :=
        ⟨lt_of_le_of_ne ht₀_Icc.1 fun h => hp₀_pb (Or.inl ⟨hx₀_cl, h.symm⟩), ht₀_Icc.2⟩
      by_contra hw_neg
      push_neg at hw_neg
      have hv_neg : v p₀.1 p₀.2 < 0 := by linarith [mul_nonneg hε.le ht₀_Icc.1]
      have hcv_np : c p₀.1 p₀.2 * v p₀.1 p₀.2 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hc p₀.1 hx₀_U p₀.2 ht₀_Ioc) hv_neg.le
      -- Spatial: Δw ≥ 0 at the minimum
      have hw_space : ContDiffAt ℝ 2 (fun y => w y p₀.2) p₀.1 :=
        (hv_space p₀.1 hx₀_U p₀.2 ht₀_Ioc).add contDiffAt_const
      have hslice_min : IsLocalMin (fun y => w y p₀.2) p₀.1 := by
        filter_upwards [hUopen.mem_nhds hx₀_U] with y hy
        exact hp₀_min (mk_mem_prod (subset_closure hy) ht₀_Icc)
      have hslap_nn : 0 ≤ spatialLaplacian w p₀.1 p₀.2 :=
        Finset.sum_nonneg fun i _ =>
          Elliptic.hessian_psd_at_interior_min hw_space hslice_min
            (EuclideanSpace.single i 1)
      have hslap_eq : spatialLaplacian w p₀.1 p₀.2 = spatialLaplacian v p₀.1 p₀.2 :=
        spatialLaplacian_add_linear_time v ε p₀.1 p₀.2
      -- Time: deriv(w) ≤ 0 at the minimum
      have hw_time : HasDerivAt (w p₀.1) (deriv (v p₀.1) p₀.2 + ε) p₀.2 :=
        (hv_time p₀.1 hx₀_U p₀.2 ht₀_Ioc).add
          (by simpa using (hasDerivAt_id p₀.2).const_mul ε)
      have htime_np : deriv (v p₀.1) p₀.2 + ε ≤ 0 := by
        apply le_of_tendsto hw_time.tendsto_slope_zero_left
        filter_upwards [Ioo_mem_nhdsLT (show (-p₀.2 : ℝ) < 0 by linarith [ht₀_Ioc.1])]
          with h hh
        simp only [smul_eq_mul]
        have hmem : (p₀.1, p₀.2 + h) ∈ closure U ×ˢ Icc 0 T :=
          mk_mem_prod (subset_closure hx₀_U)
            ⟨by linarith [hh.1], by linarith [ht₀_Ioc.2, hh.2]⟩
        have hge : w p₀.1 p₀.2 ≤ w p₀.1 (p₀.2 + h) := hp₀_min hmem
        exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hh.2.le) (by linarith)
      -- Contradiction
      linarith [hsup p₀.1 hx₀_U p₀.2 ht₀_Ioc, hslap_eq ▸ hslap_nn]
  -- Send ε → 0
  intro q hq
  have hq2_nn : (0 : ℝ) ≤ q.2 := (mem_prod.mp hq).2.1
  rcases eq_or_lt_of_le hq2_nn with h0 | hpos
  · have := heps 1 one_pos q hq; linarith
  · apply le_of_forall_pos_le_add; intro δ hδ
    have := heps (δ / q.2) (div_pos hδ hpos) q hq
    rwa [div_mul_cancel₀ _ hpos.ne'] at this

/-- **Nonnegativity for bounded-below coefficients** (`v = e^{−λt}u`): if `−λ ≤ c` on
`U × (0, T]`, `u_t − Δu + c u = 0` there, and `u ≥ 0` on the parabolic boundary, then `u ≥ 0` on
`Ū × [0, T]`. -/
theorem nonneg_of_solution_bounded_coeff {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (hu_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    (hu_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivAt (u x) (deriv (u x) t) t)
    {lam : ℝ} (hc : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, -lam ≤ c x t)
    (heq : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      deriv (u x) t - spatialLaplacian u x t + c x t * u x t = 0)
    (hpb : ∀ p ∈ parabolicBoundary U T, 0 ≤ u p.1 p.2) :
    ∀ q ∈ closure U ×ˢ Icc 0 T, 0 ≤ u q.1 q.2 := by
  set v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s => exp (-lam * s) * u y s
  -- HasDerivAt for exp(-lam*s)
  have h_exp : ∀ s, HasDerivAt (fun r => exp (-lam * r)) (-lam * exp (-lam * s)) s := by
    intro s
    have h1 : HasDerivAt (fun r => -lam * r) (-lam) s := by
      simpa using (hasDerivAt_id s).const_mul (-lam)
    exact ((hasDerivAt_exp (-lam * s)).comp s h1).congr_deriv (by ring)
  -- HasDerivAt for v x at t
  have hv_deriv : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      HasDerivAt (v x) ((-lam * exp (-lam * t)) * u x t + exp (-lam * t) * deriv (u x) t) t :=
    fun x hx t ht => (h_exp t).mul (hu_time x hx t ht)
  -- spatialLaplacian of v
  have hv_slap : ∀ x t, spatialLaplacian v x t = exp (-lam * t) * spatialLaplacian u x t :=
    fun x t => spatialLaplacian_const_mul_slice (fun s => exp (-lam * s)) u x t
  -- Apply nonneg_of_supersolution_zeroth_order with c' = c + lam
  have hv_nn : ∀ q ∈ closure U ×ˢ Icc 0 T, 0 ≤ v q.1 q.2 := by
    apply nonneg_of_supersolution_zeroth_order (c := fun x t => c x t + lam) hUopen hUbdd hUne hT
    · -- Continuity
      exact ((continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).mul hu_cont
    · -- C² in space
      intro x hx t ht; exact contDiffAt_const.mul (hu_space x hx t ht)
    · -- HasDerivAt in time
      intro x hx t ht
      have hd := hv_deriv x hx t ht; rw [hd.deriv]; exact hd
    · -- c + lam ≥ 0
      intro x hx t ht; linarith [hc x hx t ht]
    · -- Supersolution: deriv(v x) t - Δv x t + (c x t + lam) * v x t ≥ 0
      intro x hx t ht
      rw [(hv_deriv x hx t ht).deriv, hv_slap]
      have he := heq x hx t ht
      have hep := exp_pos (-lam * t)
      nlinarith [mul_comm (c x t + lam) (exp (-lam * t) * u x t),
                 mul_comm (exp (-lam * t)) (u x t)]
    · -- Parabolic boundary
      intro p hp; exact mul_nonneg (exp_pos _).le (hpb p hp)
  -- v ≥ 0 → u ≥ 0
  intro q hq; exact nonneg_of_mul_nonneg_right (hv_nn q hq) (exp_pos _)

end Parabolic
