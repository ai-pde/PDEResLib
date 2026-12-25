import PDE.Equations.Elliptic.MaximumPrinciples.WeakMaximumPrinciple

/-!
# The Hopf Boundary-Point Lemma and the Strong Maximum Principle
-/

open Real Set Filter Topology Metric

namespace Elliptic

variable {n : ℕ}

def InteriorSphereConditionAt (U : Set (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (y : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧
    Metric.ball y r ⊆ U ∧ x₀ ∈ Metric.sphere y r

noncomputable def hopfBarrier (y : EuclideanSpace ℝ (Fin n)) (r lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-lam * ‖x - y‖ ^ 2) - Real.exp (-lam * r ^ 2)

/-! ### Derivative computations for `exp(−λ‖x−y‖²)` -/

private noncomputable def φ (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-lam * ‖z - y‖ ^ 2)

private lemma contDiff_φ (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (φ y lam) :=
  contDiff_exp.comp (contDiff_const.mul
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))

private lemma hasFDerivAt_φ (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (φ y lam)
      ((-2 * lam * φ y lam x) • (innerSL ℝ (x - y) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
  have h1 := (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub (hasFDerivAt_const y x))
  have h2 := (hasDerivAt_exp (-lam * ‖x - y‖ ^ 2)).comp_hasFDerivAt x
    (((hasFDerivAt_id (‖x - y‖ ^ 2)).const_mul (-lam)).comp x h1)
  refine h2.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, sub_zero, φ]
  ring

private lemma hasFDerivAt_coord_sub (y x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => (z - y) j)
      (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := x) |>.sub
    (hasFDerivAt_const (y j) x)).congr_fderiv (by ext v; simp [PiLp.sub_apply])

private lemma innerSL_single (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (innerSL ℝ x : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (EuclideanSpace.single i 1) = x i := by
  change @inner ℝ _ _ x (EuclideanSpace.single i 1) = x i
  rw [EuclideanSpace.inner_single_right]; simp

private lemma fderiv_φ_single (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    fderiv ℝ (φ y lam) x (EuclideanSpace.single j 1) = -2 * lam * (x - y) j * φ y lam x := by
  rw [(hasFDerivAt_φ y lam x).fderiv, smul_apply, smul_eq_mul, innerSL_single]; ring

private lemma hessianEntry_φ (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianEntry (φ y lam) x i j =
      (4 * lam ^ 2 * (x - y) i * (x - y) j - 2 * lam * if i = j then 1 else 0)
        * φ y lam x := by
  rw [hessianEntry, iteratedFDeriv_two_apply]
  show fderiv ℝ (fderiv ℝ (φ y lam)) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = _
  have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ (φ y lam)) x :=
    (contDiff_φ y lam (m := ⊤)).contDiffAt.fderiv_right (by norm_num)
  have h_eq : ∀ z, fderiv ℝ (φ y lam) z (EuclideanSpace.single j 1)
      = -2 * lam * ((z - y) j * φ y lam z) := by
    intro z; rw [(hasFDerivAt_φ y lam z).fderiv, smul_apply, smul_eq_mul, innerSL_single]; ring
  have hg : HasFDerivAt (fun z => -2 * lam * ((z - y) j * φ y lam z))
      ((-2 * lam) • ((x - y) j • ((-2 * lam * φ y lam x) •
          (innerSL ℝ (x - y) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
       + φ y lam x • (EuclideanSpace.proj (𝕜 := ℝ) j))) x :=
    ((hasFDerivAt_coord_sub y x j).mul (hasFDerivAt_φ y lam x)).const_mul (-2 * lam)
  set L : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
  have h_chain : HasFDerivAt (fun z => fderiv ℝ (φ y lam) z (EuclideanSpace.single j 1))
      (L.comp (fderiv ℝ (fderiv ℝ (φ y lam)) x)) x := by
    show HasFDerivAt (L ∘ fderiv ℝ (φ y lam)) _ x
    exact L.hasFDerivAt.comp x (hcd1.differentiableAt one_ne_zero).hasFDerivAt
  rw [show (fun z => fderiv ℝ (φ y lam) z (EuclideanSpace.single j 1))
      = (fun z => -2 * lam * ((z - y) j * φ y lam z)) from funext h_eq] at h_chain
  have step := congr_fun (congr_arg DFunLike.coe (h_chain.unique hg))
      (EuclideanSpace.single i 1)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, L] at step
  rw [step]
  simp only [smul_apply, add_apply, smul_eq_mul, EuclideanSpace.coe_proj, PiLp.single_apply]
  rw [innerSL_single]
  by_cases hij : i = j
  · subst hij; simp [sq]; ring
  · simp [hij, Ne.symm hij, sq]; ring

/-! ### Barrier properties -/

private lemma hopfBarrier_eq_φ_add (y : EuclideanSpace ℝ (Fin n)) (r lam : ℝ) :
    hopfBarrier y r lam = φ y lam + (fun _ => -exp (-lam * r ^ 2)) := by
  ext z; simp only [hopfBarrier, φ, Pi.add_apply]; ring

private lemma contDiff_hopfBarrier (y : EuclideanSpace ℝ (Fin n)) (r lam : ℝ)
    {m : WithTop ℕ∞} : ContDiff ℝ m (hopfBarrier y r lam) :=
  (contDiff_φ y lam).sub contDiff_const

private lemma hessianEntry_hopfBarrier (y : EuclideanSpace ℝ (Fin n)) (r lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianEntry (hopfBarrier y r lam) x i j = hessianEntry (φ y lam) x i j := by
  simp only [hessianEntry]
  rw [hopfBarrier_eq_φ_add, iteratedFDeriv_add_apply
    (contDiff_φ y lam).contDiffAt contDiffAt_const,
    iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]
  simp

private lemma fderiv_hopfBarrier_single (y : EuclideanSpace ℝ (Fin n)) (r lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    fderiv ℝ (hopfBarrier y r lam) x (EuclideanSpace.single j 1)
      = fderiv ℝ (φ y lam) x (EuclideanSpace.single j 1) := by
  rw [hopfBarrier_eq_φ_add,
    fderiv_add ((contDiff_φ y lam (m := 1)).contDiffAt.differentiableAt (by norm_num))
      (differentiableAt_const _)]
  simp

private lemma coord_abs_le_norm (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  calc |x i| = Real.sqrt (‖x i‖ ^ 2) := by rw [← Real.norm_eq_abs, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ Real.sqrt (∑ j, ‖x j‖ ^ 2) := by
        apply Real.sqrt_le_sqrt
        exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-! ### ellipticOp of barrier on annulus -/

private lemma ellipticOp_hopfBarrier_neg
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {θ K M' : ℝ}
    (hA : IsUniformlyElliptic A U θ)
    (hAbd : ∀ x ∈ U, ∀ i j, |A x i j| ≤ K)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ M')
    {y : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball y r ⊆ U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (hx_ann : r / 2 ≤ ‖x - y‖) (hx_ann' : ‖x - y‖ ≤ r)
    {lam : ℝ} (hlam : 0 < lam)
    (hlam_large : n * K + n * M' * r < lam * θ * r ^ 2 / 4) :
    ellipticOp A b (fun _ => 0) (hopfBarrier y r lam) x < 0 := by
  have hφ_pos : 0 < φ y lam x := exp_pos _
  -- Step 1: Rewrite each hessian entry
  have hentry : ∀ i j : Fin n,
      A x i j * hessianEntry (hopfBarrier y r lam) x i j =
      φ y lam x * (4 * lam ^ 2 * ((x - y) i * (x - y) j) * A x i j)
        - φ y lam x * (2 * lam * if i = j then A x i j else 0) := by
    intro i j; rw [hessianEntry_hopfBarrier, hessianEntry_φ]
    by_cases hij : i = j <;> simp [hij] <;> ring
  -- Step 2: Rewrite each fderiv entry
  have hfentry : ∀ i : Fin n,
      b x i * fderiv ℝ (hopfBarrier y r lam) x (EuclideanSpace.single i 1) =
      -2 * lam * φ y lam x * (b x i * (x - y) i) := by
    intro i; rw [fderiv_hopfBarrier_single, fderiv_φ_single]; ring
  -- Step 3: Ellipticity
  have h_ell := hA.2 x hx (fun i => (x - y) i)
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul] at h_ell
  -- h_ell : θ * ∑ v_i² ≤ ∑ v_i * ∑ A_ij * v_j
  -- Step 4: Norm-squared identity
  have h_norm_lb : θ * (r / 2) ^ 2 ≤ ∑ i, (x - y) i * ∑ j, A x i j * (x - y) j := by
    calc θ * (r / 2) ^ 2 ≤ θ * ‖x - y‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖x - y‖ - r / 2)]) hA.1.le
      _ = θ * ∑ i, (x - y) i ^ 2 := by
          congr 1; exact EuclideanSpace.real_norm_sq_eq _
      _ ≤ _ := h_ell
  -- Step 5: Trace bound
  have h_trace_bd : |∑ i, A x i i| ≤ ↑n * K := by
    calc |∑ i, A x i i| ≤ ∑ i, |A x i i| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _i : Fin n, K := Finset.sum_le_sum (fun i _ => hAbd x hx i i)
       _ = ↑n * K := by simp [Finset.sum_const, nsmul_eq_mul]
  -- Step 6: Drift bound
  have h_drift_bd : |∑ i, b x i * (x - y) i| ≤ ↑n * M' * r := by
    calc |∑ i, b x i * (x - y) i|
        ≤ ∑ i, |b x i * (x - y) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, M' * r := Finset.sum_le_sum (fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (hb x hx i) (by
            calc |((x - y) i)| ≤ ‖x - y‖ := coord_abs_le_norm _ _
               _ ≤ r := hx_ann') (abs_nonneg _) (le_trans (abs_nonneg _) (hb x hx i)))
      _ = ↑n * M' * r := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  -- Step 7: Assemble.
  -- Transform summands one by one
  have h_trace_step1 : ∀ i : Fin n, ∑ j, A x i j * hessianEntry (hopfBarrier y r lam) x i j =
      φ y lam x * (4 * lam ^ 2) * ((x - y) i * ∑ j, A x i j * (x - y) j)
      - φ y lam x * (2 * lam) * A x i i := by
    intro i
    -- Expand each j-summand
    have : ∀ j : Fin n, A x i j * hessianEntry (hopfBarrier y r lam) x i j =
        φ y lam x * (4 * lam ^ 2) * ((x - y) i * (A x i j * (x - y) j))
        - (if i = j then φ y lam x * (2 * lam) * A x i j else 0) := by
      intro j; rw [hentry i j]; split <;> ring
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq Finset.univ i, if_pos (Finset.mem_univ _)]
  have h_trace : ∑ i, ∑ j, A x i j * hessianEntry (hopfBarrier y r lam) x i j =
      φ y lam x * (4 * lam ^ 2) * (∑ i, (x - y) i * ∑ j, A x i j * (x - y) j)
      - φ y lam x * (2 * lam) * ∑ i, A x i i := by
    simp_rw [h_trace_step1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h_drift : ∑ i, b x i * fderiv ℝ (hopfBarrier y r lam) x (EuclideanSpace.single i 1)
      = (-2 * lam * φ y lam x) * ∑ i, b x i * (x - y) i := by
    simp_rw [hfentry, ← Finset.mul_sum]
  simp only [ellipticOp, h_trace, h_drift, zero_mul, add_zero]
  have hS := h_norm_lb
  have ⟨hT_lo, hT_hi⟩ := abs_le.mp h_trace_bd
  have ⟨hB_lo, hB_hi⟩ := abs_le.mp h_drift_bd
  -- We need: φ * 4λ²S - φ * 2λ T + (-2λφ) B < 0
  -- i.e. φ * (4λ² * S - 2λ*T - 2λ*B) < 0
  -- Since φ > 0, suffices: 4λ²S - 2λT - 2λB > 0
  -- Since S ≥ θ(r/2)², |T| ≤ nK, |B| ≤ nM'r:
  -- 4λ²S ≥ 4λ² θ r²/4 = λ²θr²
  -- 2λ|T| ≤ 2λnK
  -- 2λ|B| ≤ 2λnMr
  -- So 4λ²S - 2λT - 2λB ≥ λ²θr² - 2λnK - 2λnMr = λ(λθr² - 2(nK + nMr))
  -- From hlam_large: nK + nMr < λθr²/4, so λθr² > 4(nK + nMr)
  -- So λθr² - 2(nK + nMr) > 2(nK + nMr) ≥ 0
  nlinarith [mul_pos hlam hφ_pos, mul_pos hlam (mul_pos hlam hφ_pos),
    sq_nonneg lam, mul_pos hr hr, hA.1]

/-! ### Directional derivative of barrier -/

private lemma fderiv_hopfBarrier_dir (y : EuclideanSpace ℝ (Fin n)) (r lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : ‖x₀ - y‖ = r) :
    fderiv ℝ (hopfBarrier y r lam) x₀ (y - x₀) =
      2 * lam * r ^ 2 * exp (-lam * r ^ 2) := by
  have hconst : (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) => -exp (-lam * r ^ 2)) x₀) (y - x₀) = 0 := by
    rw [show (fun _ : EuclideanSpace ℝ (Fin n) => -exp (-lam * r ^ 2)) =
        Function.const _ (-exp (-lam * r ^ 2)) from rfl, fderiv_const]
    simp
  rw [hopfBarrier_eq_φ_add,
    fderiv_add ((contDiff_φ y lam (m := 1)).contDiffAt.differentiableAt (by norm_num))
      (differentiableAt_const _)]
  simp only [ContinuousLinearMap.add_apply]
  rw [hconst, add_zero]
  rw [(hasFDerivAt_φ y lam x₀).fderiv, smul_apply, smul_eq_mul]
  have : (innerSL ℝ (x₀ - y) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (y - x₀) =
      -(‖x₀ - y‖ ^ 2) := by
    change @inner ℝ _ _ (x₀ - y) (y - x₀) = _
    rw [show y - x₀ = -(x₀ - y) from by abel, inner_neg_right, real_inner_self_eq_norm_sq]
  rw [this, hx₀, show φ y lam x₀ = exp (-lam * r ^ 2) from by simp [φ, hx₀]]; ring

/-! ### The Hopf boundary-point lemma -/

set_option maxHeartbeats 1600000 in
theorem hopf_boundary_point
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUopen : IsOpen U)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {θ M K : ℝ}
    (hA : IsUniformlyElliptic A U θ)
    (hAsymm : ∀ x ∈ U, (A x).IsSymm)
    (hAbd : ∀ x ∈ U, ∀ i j, |A x i j| ≤ K)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closure U))
    (hu_smooth : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hsub : ∀ x ∈ U, ellipticOp A b (fun _ => 0) u x ≤ 0)
    {x₀ y : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball y r ⊆ U) (hx₀ : x₀ ∈ Metric.sphere y r)
    (hx₀U : x₀ ∈ closure U)
    (hstrict : ∀ x ∈ Metric.ball y r, u x < u x₀) :
    ∃ κ > 0, ∀ᶠ s in nhdsWithin 0 (Set.Ioi 0),
      κ * s ≤ u x₀ - u (x₀ + s • (y - x₀)) := by
  classical
  have hx₀_norm : ‖x₀ - y‖ = r := by
    rw [← dist_eq_norm]; exact Metric.mem_sphere.mp hx₀
  have hθ : 0 < θ := hA.1
  by_cases hn : n = 0
  · exfalso; subst hn
    have : ‖x₀ - y‖ = 0 := by simp [EuclideanSpace.norm_eq, Finset.sum_empty]
    linarith
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  haveI : Nonempty (Fin n) := ⟨⟨0, hn'⟩⟩
  have hcb_cl : Metric.closedBall y r ⊆ closure U := by
    rw [← closure_ball y (ne_of_gt hr)]; exact closure_mono hball
  have hu_le : ∀ x ∈ Metric.closedBall y r, u x ≤ u x₀ := by
    intro x hx
    exact le_on_closure (fun z hz => le_of_lt (hstrict z hz))
      (hu_cont.mono (closure_mono hball)) continuousOn_const
      (by rwa [closure_ball y (ne_of_gt hr)])
  have hsphere_cl_U : Metric.sphere y (r / 2) ⊆ closure U :=
    Metric.sphere_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (by linarith : r / 2 ≤ r)).trans hcb_cl)
  have hsphere_ne : (Metric.sphere y (r / 2)).Nonempty :=
    NormedSpace.sphere_nonempty.mpr (by linarith)
  have hsphere_compact : IsCompact (Metric.sphere y (r / 2)) := isCompact_sphere y (r / 2)
  obtain ⟨p, hp_mem, hp_max⟩ := hsphere_compact.exists_isMaxOn hsphere_ne
    (hu_cont.mono hsphere_cl_U)
  have hp_strict : u p < u x₀ :=
    hstrict p (by rw [Metric.mem_sphere] at hp_mem; rw [Metric.mem_ball]; linarith)
  set δ := u x₀ - u p
  have hδ : 0 < δ := by linarith
  have hu_inner : ∀ x ∈ Metric.sphere y (r / 2), u x ≤ u x₀ - δ := by
    intro x hx; have h : u x ≤ u p := hp_max hx; linarith
  set nKMr := max (↑n * K + ↑n * M * r) 0
  set lam : ℝ := 1 + 4 * nKMr / (θ * r ^ 2)
  have hlam : 0 < lam := by positivity
  have hlam_large : ↑n * K + ↑n * M * r < lam * θ * r ^ 2 / 4 := by
    have hr2 : 0 < θ * r ^ 2 := by positivity
    have hmax : ↑n * K + ↑n * M * r ≤ nKMr := le_max_left _ _
    have key : (1 + 4 * nKMr / (θ * r ^ 2)) * θ * r ^ 2 = θ * r ^ 2 + 4 * nKMr := by field_simp
    linarith [show 0 < θ * r ^ 2 / 4 from by positivity]
  have hw_cont : Continuous (hopfBarrier y r lam) :=
    (contDiff_hopfBarrier y r lam (m := 0)).continuous
  obtain ⟨q, hq_mem, hq_max⟩ := hsphere_compact.exists_isMaxOn hsphere_ne
    (hw_cont.continuousOn.mono hsphere_cl_U)
  set W := hopfBarrier y r lam q
  have hq_norm : ‖q - y‖ = r / 2 := by rw [← dist_eq_norm]; exact Metric.mem_sphere.mp hq_mem
  have hW_pos : 0 < W := by
    simp only [hopfBarrier, W, hq_norm]
    linarith [exp_lt_exp.mpr (show -lam * r ^ 2 < -lam * (r / 2) ^ 2 from by
      nlinarith [sq_nonneg r, mul_pos hlam hr, sq_abs r, sq_abs (r/2)])]
  set ε := δ / W
  have hε : 0 < ε := div_pos hδ hW_pos
  set D := Metric.ball y r \ Metric.closedBall y (r / 2) with hD_def
  have hDopen : IsOpen D := isOpen_ball.sdiff Metric.isClosed_closedBall
  have hDbdd : Bornology.IsBounded D := isBounded_ball.subset sdiff_subset
  have hDne : D.Nonempty := by
    set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn'⟩ 1
    set p' := y + (3 * r / 4) • e₀
    have hp_dist : dist p' y = 3 * r / 4 := by
      rw [dist_eq_norm, show p' - y = (3 * r / 4) • e₀ from by simp [p'],
        norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        PiLp.norm_single, norm_one, mul_one]
    exact ⟨p', by rw [Metric.mem_ball, hp_dist]; linarith,
      by rw [Metric.mem_closedBall, not_le, hp_dist]; linarith⟩
  have hDU : D ⊆ U := sdiff_subset.trans hball
  set v := fun x => u x + ε * hopfBarrier y r lam x
  have hv_cont : ContinuousOn v (closure D) :=
    (hu_cont.mono (closure_mono hDU)).add
      ((hw_cont.continuousOn.mono (subset_univ _)).const_mul ε)
  have hcda : ∀ x, ContDiffAt ℝ 2 (hopfBarrier y r lam) x :=
    fun x => (contDiff_hopfBarrier y r lam (m := 2)).contDiffAt
  have hv_smooth : ∀ x ∈ D, ContDiffAt ℝ 2 v x := fun x hx =>
    (hu_smooth x (hDU hx)).add ((hcda x).const_smul ε)
  have hAD : IsUniformlyElliptic A D θ := ⟨hA.1, fun x hx => hA.2 x (hDU hx)⟩
  have hAsymmD : ∀ x ∈ D, (A x).IsSymm := fun x hx => hAsymm x (hDU hx)
  have hLv : ∀ x ∈ D, ellipticOp A b (fun _ => 0) v x < 0 := by
    intro x hx
    rw [show v = fun z => u z + ε * hopfBarrier y r lam z from rfl,
      ellipticOp_add_mul (hu_smooth x (hDU hx)) (hcda x) ε]
    have hx_sdiff := hx; rw [Set.mem_sdiff] at hx_sdiff
    have hx_ann : r / 2 ≤ ‖x - y‖ := by
      have h2 := hx_sdiff.2; rw [Metric.mem_closedBall, not_le] at h2
      rw [show ‖x - y‖ = dist x y from (dist_eq_norm x y).symm]; linarith
    have hx_ann' : ‖x - y‖ ≤ r := by
      have h1 := hx_sdiff.1; rw [Metric.mem_ball] at h1
      rw [show ‖x - y‖ = dist x y from (dist_eq_norm x y).symm]; linarith
    nlinarith [hsub x (hDU hx),
      ellipticOp_hopfBarrier_neg hA hAbd hb hr hball (hDU hx) hx_ann hx_ann' hlam hlam_large]
  obtain ⟨xmax, hxmax_fr, hxmax_max⟩ :=
    exists_frontier_isMaxOn_of_ellipticOp_neg hDopen hDbdd hDne hAD hAsymmD hv_cont hv_smooth hLv
  have hv_fr_le : v xmax ≤ u x₀ := by
    have hxmax_not_D : xmax ∉ D := by
      rw [frontier, hDopen.interior_eq] at hxmax_fr; exact hxmax_fr.2
    have hxmax_cl : xmax ∈ closure D := frontier_subset_closure hxmax_fr
    have hxmax_cb : xmax ∈ Metric.closedBall y r := by
      have := closure_mono (show D ⊆ Metric.ball y r from sdiff_subset) hxmax_cl
      rwa [closure_ball y (ne_of_gt hr)] at this
    rw [show D = Metric.ball y r \ Metric.closedBall y (r / 2) from rfl] at hxmax_not_D
    rw [Set.mem_sdiff, not_and_or, not_not] at hxmax_not_D
    rcases hxmax_not_D with hout | hinner
    · have hx_dist : dist xmax y = r := by
        rw [Metric.mem_ball, not_lt] at hout
        exact le_antisymm (Metric.mem_closedBall.mp hxmax_cb) hout
      have hx_norm : ‖xmax - y‖ = r := by
        rw [show ‖xmax - y‖ = dist xmax y from (dist_eq_norm _ _).symm]; exact hx_dist
      have hw_zero : hopfBarrier y r lam xmax = 0 := by simp [hopfBarrier, hx_norm]
      linarith [hu_le xmax hxmax_cb, show ε * hopfBarrier y r lam xmax = 0 from by rw [hw_zero]; ring]
    · have hxmax_sphere : xmax ∈ Metric.sphere y (r / 2) := by
        rw [Metric.mem_closedBall] at hinner; rw [Metric.mem_sphere]
        by_contra h; push_neg at h
        have hlt : dist xmax y < r / 2 := lt_of_le_of_ne hinner h
        have hball_sub : Metric.ball xmax (r / 2 - dist xmax y) ⊆
            Metric.closedBall y (r / 2) := by
          intro z hz; rw [Metric.mem_ball] at hz; rw [Metric.mem_closedBall]
          linarith [dist_triangle z xmax y]
        have hball_disj : Metric.ball xmax (r / 2 - dist xmax y) ∩ D = ∅ := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hz1 hz2; exact hz2.2 (hball_sub hz1)
        have hne : (Metric.ball xmax (r / 2 - dist xmax y) ∩ D).Nonempty :=
          mem_closure_iff.mp hxmax_cl (Metric.ball xmax (r / 2 - dist xmax y))
            isOpen_ball (Metric.mem_ball_self (by linarith))
        exact absurd hball_disj hne.ne_empty
      have h1 : u xmax ≤ u x₀ - δ := hu_inner xmax hxmax_sphere
      have h2 : hopfBarrier y r lam xmax ≤ W := by
        change hopfBarrier y r lam xmax ≤ hopfBarrier y r lam q; exact hq_max hxmax_sphere
      have : v xmax ≤ (u x₀ - δ) + (δ / W) * W := by
        show u xmax + ε * hopfBarrier y r lam xmax ≤ _; nlinarith
      linarith [show (δ / W) * W = δ from div_mul_cancel₀ δ (ne_of_gt hW_pos)]
  have hcomp : ∀ x ∈ D, ε * hopfBarrier y r lam x ≤ u x₀ - u x := by
    intro x hx; linarith [(hxmax_max (subset_closure hx)).trans hv_fr_le]
  have hder : HasDerivAt (fun s : ℝ => hopfBarrier y r lam (x₀ + s • (y - x₀)))
      (fderiv ℝ (hopfBarrier y r lam) x₀ (y - x₀)) 0 := by
    have heq : x₀ + (0 : ℝ) • (y - x₀) = x₀ := by simp
    have hd : HasFDerivAt (hopfBarrier y r lam)
        (fderiv ℝ (hopfBarrier y r lam) (x₀ + (0 : ℝ) • (y - x₀)))
        (x₀ + (0 : ℝ) • (y - x₀)) := by
      rw [heq]
      exact ((contDiff_hopfBarrier y r lam (m := 1)).contDiffAt.differentiableAt
        (by norm_num)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => x₀ + s • (y - x₀))
        ((0 : EuclideanSpace ℝ (Fin n)) + (1 : ℝ) • (y - x₀)) 0 :=
      (hasDerivAt_const 0 x₀).add ((hasDerivAt_id (0 : ℝ)).smul_const (y - x₀))
    simp only [zero_add, one_smul] at hline
    have h := hd.comp_hasDerivAt 0 hline; rw [heq] at h; exact h
  have hw_at_x₀ : hopfBarrier y r lam x₀ = 0 := by simp [hopfBarrier, hx₀_norm]
  set c := fderiv ℝ (hopfBarrier y r lam) x₀ (y - x₀)
  have hc_eq : c = 2 * lam * r ^ 2 * exp (-lam * r ^ 2) :=
    fderiv_hopfBarrier_dir y r lam x₀ hx₀_norm
  have hc_pos : 0 < c := by rw [hc_eq]; positivity
  have hlinear : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      c / 2 * s ≤ hopfBarrier y r lam (x₀ + s • (y - x₀)) := by
    have hmain : ∀ᶠ h in nhds (0 : ℝ),
        |hopfBarrier y r lam (x₀ + h • (y - x₀)) - h * c| ≤ c / 2 * |h| := by
      have hiso := hder.isLittleO
      simp only [zero_smul, add_zero, sub_zero, smul_eq_mul, hw_at_x₀] at hiso
      exact (hiso.def (show (0 : ℝ) < c / 2 by linarith)).mono fun h hh => by
        rwa [norm_eq_abs, norm_eq_abs] at hh
    filter_upwards [hmain.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs_pos
    rw [Set.mem_Ioi] at hs_pos; rw [abs_of_pos hs_pos] at hs
    linarith [(abs_le.mp hs).1]
  have hray_in_D : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), x₀ + s • (y - x₀) ∈ D := by
    rw [Filter.Eventually, mem_nhdsWithin]
    refine ⟨Set.Ioo ((-1 : ℝ)/2) (1/2), isOpen_Ioo,
      ⟨by norm_num, by norm_num⟩, ?_⟩
    intro s ⟨hs_ioo, hs_pos⟩
    rw [Set.mem_Ioi] at hs_pos; rw [Set.mem_Ioo] at hs_ioo
    have hs_norm : ‖x₀ + s • (y - x₀) - y‖ = (1 - s) * r := by
      have : x₀ + s • (y - x₀) - y = (1 - s) • (x₀ - y) := by
        simp only [sub_smul, smul_sub, one_smul]; abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hx₀_norm]
    constructor
    · rw [Metric.mem_ball]
      calc dist (x₀ + s • (y - x₀)) y = ‖x₀ + s • (y - x₀) - y‖ := dist_eq_norm _ _
        _ = (1 - s) * r := hs_norm
        _ < r := by nlinarith
    · rw [Metric.mem_closedBall, not_le]
      calc r / 2 < (1 - s) * r := by nlinarith
        _ = ‖x₀ + s • (y - x₀) - y‖ := hs_norm.symm
        _ = dist (x₀ + s • (y - x₀)) y := (dist_eq_norm _ _).symm
  exact ⟨ε * c / 2, by positivity, by
    filter_upwards [hlinear, hray_in_D] with s hw_lb hs_D
    calc ε * c / 2 * s = ε * (c / 2 * s) := by ring
      _ ≤ ε * hopfBarrier y r lam (x₀ + s • (y - x₀)) :=
          mul_le_mul_of_nonneg_left hw_lb hε.le
      _ ≤ u x₀ - u (x₀ + s • (y - x₀)) := hcomp _ hs_D⟩

set_option maxHeartbeats 3200000 in
theorem strong_max_principle
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUopen : IsOpen U)
    (hUconn : IsPreconnected U)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {θ M K : ℝ}
    (hA : IsUniformlyElliptic A U θ)
    (hAsymm : ∀ x ∈ U, (A x).IsSymm)
    (hAbd : ∀ x ∈ U, ∀ i j, |A x i j| ≤ K)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closure U))
    (hu_smooth : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hsub : ∀ x ∈ U, ellipticOp A b (fun _ => 0) u x ≤ 0)
    {xm : EuclideanSpace ℝ (Fin n)} (hxm : xm ∈ U)
    (hmax : ∀ x ∈ U, u x ≤ u xm) :
    ∀ x ∈ U, u x = u xm := by
  -- Proof by contradiction using the Hopf boundary-point lemma.
  by_contra h; push_neg at h
  obtain ⟨x₁, hx₁U, hx₁ne⟩ := h
  have hx₁lt : u x₁ < u xm := lt_of_le_of_ne (hmax x₁ hx₁U) hx₁ne
  -- Degenerate case n = 0
  by_cases hn : n = 0
  · subst hn; exact absurd (Subsingleton.elim x₁ xm) fun heq => hx₁ne (by rw [heq])
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  haveI : Nonempty (Fin n) := ⟨⟨0, hn'⟩⟩
  -- Step 1: W = {x ∈ U | u x = u xm} is not open (otherwise U is disconnected).
  set W := {x ∈ U | u x = u xm} with hW_def
  have hu_cont_U : ContinuousOn u U := hu_cont.mono subset_closure
  have hW_not_open : ¬IsOpen W := by
    intro hWo
    have hVo : IsOpen (U ∩ u ⁻¹' Set.Iio (u xm)) :=
      hu_cont_U.isOpen_inter_preimage hUopen isOpen_Iio
    have hcover : U ⊆ W ∪ (U ∩ u ⁻¹' Set.Iio (u xm)) := by
      intro x hxU; by_cases h : u x = u xm
      · left; exact ⟨hxU, h⟩
      · right; exact ⟨hxU, lt_of_le_of_ne (hmax x hxU) h⟩
    have hWne : (U ∩ W).Nonempty := ⟨xm, hxm, hxm, rfl⟩
    have hVne : (U ∩ (U ∩ u ⁻¹' Set.Iio (u xm))).Nonempty := ⟨x₁, hx₁U, hx₁U, hx₁lt⟩
    obtain ⟨y, hyU, ⟨_, hyeq⟩, _, hylt⟩ := hUconn W _ hWo hVo hcover hWne hVne
    exact absurd hyeq (ne_of_lt hylt)
  -- Step 2: Find x₀ ∈ W \ interior(W), and a nearby z with u(z) < u(xm).
  obtain ⟨x₀, hx₀W, hx₀_not_int⟩ : ∃ x₀ ∈ W, x₀ ∉ interior W := by
    by_contra hall; push_neg at hall
    have : W ⊆ interior W := fun x hx => hall x hx
    exact hW_not_open (interior_eq_iff_isOpen.mp (le_antisymm interior_subset this))
  have hx₀U : x₀ ∈ U := hx₀W.1
  have hx₀eq : u x₀ = u xm := hx₀W.2
  obtain ⟨δ₀, hδ₀, hball_U⟩ := Metric.isOpen_iff.mp hUopen x₀ hx₀U
  -- Every ball around x₀ has a point outside W
  have hx₀_acc : ∀ ε > 0, ∃ z ∈ Metric.ball x₀ ε ∩ U, u z < u xm := by
    intro ε hε
    have hε' : 0 < min ε δ₀ := lt_min hε hδ₀
    have hball_sub : Metric.ball x₀ (min ε δ₀) ⊆ U :=
      (Metric.ball_subset_ball (min_le_right _ _)).trans hball_U
    have : ¬(Metric.ball x₀ (min ε δ₀) ⊆ W) := fun h =>
      hx₀_not_int (mem_interior.mpr ⟨_, h, isOpen_ball, Metric.mem_ball_self hε'⟩)
    obtain ⟨z, hz_ball, hz_notW⟩ := Set.not_subset.mp this
    have hz_U := hball_sub hz_ball
    have hz_ne : u z ≠ u xm := fun heq => hz_notW ⟨hz_U, heq⟩
    exact ⟨z, ⟨Metric.ball_subset_ball (min_le_left _ _) hz_ball, hz_U⟩,
      lt_of_le_of_ne (hmax z hz_U) hz_ne⟩
  obtain ⟨z, ⟨hz_ball, hz_U⟩, hz_lt⟩ := hx₀_acc (δ₀ / 4) (by linarith)
  -- Step 3: Construct the Hopf ball using infDist.
  have hz_x₀ : dist z x₀ < δ₀ / 4 := hz_ball
  set C := Metric.closedBall x₀ (δ₀ / 2) ∩ u ⁻¹' {u xm}
  have hx₀_in_C : x₀ ∈ C := ⟨Metric.mem_closedBall_self (by linarith), hx₀eq⟩
  have hC_ne : C.Nonempty := ⟨x₀, hx₀_in_C⟩
  have hC_compact : IsCompact C := by
    apply (isCompact_closedBall x₀ (δ₀ / 2)).of_isClosed_subset _ Set.inter_subset_left
    exact (hu_cont.mono ((Metric.closedBall_subset_ball (by linarith : δ₀ / 2 < δ₀))
      |>.trans hball_U |>.trans subset_closure)).preimage_isClosed_of_isClosed
      Metric.isClosed_closedBall isClosed_singleton
  set r := Metric.infDist z C
  have hz_not_C : z ∉ C := fun ⟨_, heq⟩ =>
    absurd (Set.mem_singleton_iff.mp heq) (ne_of_lt hz_lt)
  have hr : 0 < r := (hC_compact.isClosed.notMem_iff_infDist_pos hC_ne).mp hz_not_C
  obtain ⟨x', hx'C, hx'dist⟩ := hC_compact.exists_infDist_eq_dist hC_ne z
  have hx'eq : u x' = u xm := Set.mem_singleton_iff.mp hx'C.2
  have hx'_sphere : x' ∈ Metric.sphere z r := by
    rw [Metric.mem_sphere, dist_comm]; exact hx'dist.symm
  have hr_le : r ≤ dist z x₀ := by
    calc r = Metric.infDist z C := rfl
      _ ≤ dist z x₀ := Metric.infDist_le_dist_of_mem hx₀_in_C
  have hr_lt : r < δ₀ / 4 := lt_of_le_of_lt hr_le hz_x₀
  have hball_sub_U : Metric.ball z r ⊆ U := fun w hw =>
    hball_U (Metric.mem_ball.mpr (calc dist w x₀ ≤ dist w z + dist z x₀ := dist_triangle w z x₀
      _ < r + δ₀ / 4 := add_lt_add_of_lt_of_le (Metric.mem_ball.mp hw) hz_x₀.le
      _ < δ₀ := by linarith))
  have hu_strict : ∀ w ∈ Metric.ball z r, u w < u xm := by
    intro w hw
    have hw_dist : dist w z < r := Metric.mem_ball.mp hw
    have hw_not_C : w ∉ C := by
      intro hwC
      have : r ≤ dist z w := Metric.infDist_le_dist_of_mem hwC
      linarith [dist_comm w z]
    have hw_cb : w ∈ Metric.closedBall x₀ (δ₀ / 2) :=
      Metric.mem_closedBall.mpr (by linarith [dist_triangle w z x₀])
    exact lt_of_le_of_ne (hmax w (hball_sub_U hw)) fun heq =>
      hw_not_C ⟨hw_cb, Set.mem_singleton_iff.mpr heq⟩
  have hx'U : x' ∈ U := by
    apply hball_U; rw [Metric.mem_ball]
    have : dist x' z = r := by rw [dist_comm]; exact hx'dist.symm
    linarith [dist_triangle x' z x₀]
  -- Step 4: Apply Hopf boundary-point lemma.
  obtain ⟨κ, hκ_pos, hκ_evt⟩ := hopf_boundary_point hUopen hA hAsymm hAbd hb
    hu_cont hu_smooth hsub hr hball_sub_U hx'_sphere (subset_closure hx'U)
    (fun w hw => by rw [hx'eq]; exact hu_strict w hw)
  -- Step 5: x' is a local max, so fderiv = 0 at x'.
  have hlocmax : IsLocalMax u x' :=
    eventually_iff_exists_mem.mpr ⟨U, hUopen.mem_nhds hx'U,
      fun y hy => by rw [hx'eq]; exact hmax y hy⟩
  have hfderiv_zero : fderiv ℝ u x' = 0 := hlocmax.fderiv_eq_zero
  have hdiff_u : DifferentiableAt ℝ u x' :=
    (hu_smooth x' hx'U).differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  -- HasDerivAt along ray from x' toward z gives derivative 0.
  have hder_u : HasDerivAt (fun s : ℝ => u (x' + s • (z - x'))) 0 0 := by
    have hg' : HasDerivAt (fun s : ℝ => x' + s • (z - x')) (z - x') 0 := by
      have := (hasDerivAt_const 0 x').add ((hasDerivAt_id (0 : ℝ)).smul_const (z - x'))
      simp only [zero_add, one_smul] at this; exact this
    have hfda : HasFDerivAt u (fderiv ℝ u x') x' := hdiff_u.hasFDerivAt
    rw [show x' = x' + (0 : ℝ) • (z - x') from by simp] at hfda
    have hfd := hfda.comp_hasDerivAt 0 hg'
    simp only [show x' + (0 : ℝ) • (z - x') = x' from by simp] at hfd
    rw [hfderiv_zero, ContinuousLinearMap.zero_apply] at hfd
    exact hfd
  -- isLittleO from HasDerivAt gives |u(x'+s(z-x')) - u(x')| = o(s).
  have hiso := hder_u.isLittleO
  simp only [show u (x' + (0 : ℝ) • (z - x')) = u x' from by simp,
    sub_zero, smul_eq_mul, mul_zero] at hiso
  -- Upper bound: u(x') - u(x'+s(z-x')) ≤ (κ/2)|s| for small s
  have h_upper : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      u x' - u (x' + s • (z - x')) ≤ κ / 2 * s := by
    have h_bound := (hiso.def (by linarith : (0 : ℝ) < κ / 2)).mono fun s hs => by
      rwa [norm_eq_abs, norm_eq_abs] at hs
    filter_upwards [h_bound.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with s hs hs_pos
    rw [Set.mem_Ioi] at hs_pos; rw [abs_of_pos hs_pos] at hs
    linarith [neg_abs_le (u (x' + s • (z - x')) - u x')]
  -- Contradiction: Hopf gives κs ≤ u(x') - u(x'+s(z-x')), but above ≤ (κ/2)s.
  have hfalse : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
    filter_upwards [hκ_evt, h_upper, self_mem_nhdsWithin] with s h1 h2 hs_pos
    rw [Set.mem_Ioi] at hs_pos; nlinarith
  exact absurd hfalse (by simp [Filter.eventually_false_iff_eq_bot,
    (inferInstance : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0))).ne])

end Elliptic
