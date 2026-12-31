import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.Concave
import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.VariableOperators
import PDEResLib.Toolkit.FunctionalAnalysis.Compactness.ArzelaAscoliLocallyUniform

/-!
# Stability of viscosity solutions and compactness

Viscosity solutions are stable under locally uniform convergence: if `G_k(D²u_k, x) ≥ 0`, where the
operators `G_k` are uniformly elliptic with the same constants, and if `u_k` and, at every symmetric
matrix `M`, the functions `G_k(M, ·)` converge locally uniformly, then the limits satisfy
`G(D²u, x) ≥ 0`.

Uniformly elliptic operators with `F_k(0) = 0` and bounded solutions with bounded right-hand sides
have convergent subsequences.

## Main results

* `IsViscositySub.of_tendsto`, `IsOperatorSolution.of_tendsto`: stability, with
  `IsViscositySolution.of_tendsto` for the equations `F(D²u) = f`.
* `exists_subseq_tendsto_operator`: compactness of the operators.
* `exists_subseq_tendsto_solution`: compactness of the solutions.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Section 4.2.
-/

open Matrix Metric Filter Topology PDEResLib Set
open scoped RealInnerProductSpace

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ} {F : Matrix (Fin d) (Fin d) ℝ → ℝ}
  {Fs : ℕ → Matrix (Fin d) (Fin d) ℝ → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {G : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {Gs : ℕ → Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {f u : EuclideanSpace ℝ (Fin d) → ℝ} {fs us : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Stability -/

/-- **Stability of viscosity subsolutions** under locally uniform convergence. -/
theorem IsViscositySub.of_tendsto (hlL : lam ≤ Lam) (hΩ : IsOpen Ω)
    (hGs : ∀ k, ∀ x ∈ Ω, IsUniformlyElliptic lam Lam fun M ↦ Gs k M x)
    (hG : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm →
      TendstoLocallyUniformlyOn (fun k ↦ Gs k M) (G M) atTop Ω)
    (hGc : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm → ContinuousOn (G M) Ω)
    (hus : ∀ k, IsViscositySub (Gs k) Ω (us k)) (hu : TendstoLocallyUniformlyOn us u atTop Ω) :
    IsViscositySub G Ω u := by
  obtain ⟨J, hJ⟩ : ∃ J : E →L[ℝ] E →L[ℝ] ℝ, ∀ a b, J a b = ⟪a, b⟫ := ⟨innerSL ℝ, fun _ _ ↦ rfl⟩
  refine ⟨hu.continuousOn (Frequently.of_forall fun k ↦ (hus k).1), fun x₀ hx₀ φ hφ he hle ↦ ?_⟩
  set B := fderiv ℝ (fderiv ℝ φ) x₀ with hB
  rw [hessian_eq_symmMatrix hφ, ← hB]
  have hBs := isSymm_symmMatrix B
  have key : ∀ ε : ℝ, 0 < ε → 0 ≤ G (symmMatrix B) x₀ + 2 * ε + Lam * d * (4 * ε) := by
    intro ε hε
    have hfc := ((hGc _ hBs).continuousAt (hΩ.mem_nhds hx₀)).eventually
      (ball_mem_nhds (G (symmMatrix B) x₀) hε)
    obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
      ((((Asymptotics.isLittleO_iff.1 (isLittleO_taylor_two hφ) hε).and hle).and
        (hΩ.mem_nhds hx₀)).and hfc)
    set K := closedBall x₀ R with hK
    have hKΩ : K ⊆ Ω := fun z hz ↦ (hball hz).1.2
    have hKc : IsCompact K := isCompact_closedBall x₀ R
    -- the quadratic polynomial above `φ`
    set P : E → ℝ := fun z ↦ φ x₀ + fderiv ℝ φ x₀ (z - x₀) +
      1 / 2 * (B + (4 * ε) • J) (z - x₀) (z - x₀) with hP
    have hPc : ContDiff ℝ 2 P := by fun_prop
    have huP : ∀ z ∈ K, u z ≤ P z - ε * ‖z - x₀‖ ^ 2 := fun z hz ↦ by
      have h1 := (hball hz).1.1.1
      have h2 := (hball hz).1.1.2
      rw [norm_pow, norm_norm, Real.norm_eq_abs] at h1
      simp only [hP, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hJ,
        real_inner_self_eq_norm_sq]
      linarith [(le_abs_self _).trans h1]
    have hη : 0 < ε * R ^ 2 / 2 := by positivity
    have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).1 hu K hKΩ hKc
    have h2 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).1 (hG _ hBs) K hKΩ hKc
    obtain ⟨k, hk1, hk2⟩ := ((Metric.tendstoUniformlyOn_iff.1 h1 _ hη).and
      (Metric.tendstoUniformlyOn_iff.1 h2 _ hε)).exists
    obtain ⟨x, hxK, hmax⟩ := hKc.exists_isMaxOn ⟨x₀, mem_closedBall_self hR.le⟩
      (((hus k).1.mono hKΩ).sub hPc.continuous.continuousOn)
    have h4 : us k x₀ - P x₀ ≤ us k x - P x := hmax (mem_closedBall_self hR.le)
    have h5 : P x₀ = u x₀ := by simp [hP, he]
    have h6 := hk1 x₀ (mem_closedBall_self hR.le)
    have h7 := hk1 x hxK
    rw [Real.dist_eq] at h6 h7
    have h8 := huP x hxK
    have hxb : x ∈ ball x₀ R := by
      rw [mem_ball, dist_eq_norm]
      by_contra h
      push Not at h
      have h9 : ε * R ^ 2 ≤ ε * ‖x - x₀‖ ^ 2 := by gcongr
      linarith [(abs_lt.1 h6).2, (abs_lt.1 h7).1]
    have h9 := (hus k).2 x (hKΩ hxK) (fun z ↦ P z + (us k x - P x))
      (hPc.contDiffAt.add contDiffAt_const) (by ring) (by
        filter_upwards [isOpen_ball.mem_nhds hxb] with z hz
        have h10 : us k z - P z ≤ us k x - P x := hmax (ball_subset_closedBall hz)
        linarith)
    have h10 : hessian (fun z ↦ P z + (us k x - P x)) x = symmMatrix B + (4 * ε) • 1 := by
      rw [← symmMatrix_add_smul hJ, ← hessian_quadratic_half (φ x₀ + (us k x - P x))
        (fderiv ℝ φ x₀) _ x₀ x]
      congr 1
      ext z
      simp only [hP]
      ring
    rw [h10] at h9
    have h11 := (hGs k x (hKΩ hxK)).add_smul_one_le hlL hBs (by positivity : 0 ≤ 4 * ε)
    have h12 := hk2 x hxK
    have h13 := (hball hxK).2
    rw [Real.dist_eq] at h12 h13
    linarith [(abs_lt.1 h12).1, (abs_lt.1 h13).2]
  have h1 : Tendsto (fun ε : ℝ ↦ G (symmMatrix B) x₀ + 2 * ε + Lam * d * (4 * ε)) (𝓝[>] 0)
      (𝓝 (G (symmMatrix B) x₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  exact ge_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)

/-- **Stability of viscosity solutions** under locally uniform convergence. -/
theorem IsOperatorSolution.of_tendsto (hlL : lam ≤ Lam) (hΩ : IsOpen Ω)
    (hGs : ∀ k, ∀ x ∈ Ω, IsUniformlyElliptic lam Lam fun M ↦ Gs k M x)
    (hG : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm →
      TendstoLocallyUniformlyOn (fun k ↦ Gs k M) (G M) atTop Ω)
    (hGc : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm → ContinuousOn (G M) Ω)
    (hus : ∀ k, IsOperatorSolution (Gs k) Ω (us k))
    (hu : TendstoLocallyUniformlyOn us u atTop Ω) : IsOperatorSolution G Ω u := by
  refine ⟨IsViscositySub.of_tendsto hlL hΩ hGs hG hGc (fun k ↦ (hus k).sub) hu,
    isViscositySuper_iff_neg.2 ?_⟩
  exact IsViscositySub.of_tendsto (Gs := fun k M x ↦ -Gs k (-M) x) (us := fun k x ↦ -us k x) hlL hΩ
    (fun k x hx ↦ (hGs k x hx).neg_comp_neg)
    (fun M hM ↦ uniformContinuous_neg.comp_tendstoLocallyUniformlyOn (hG (-M) hM.neg))
    (fun M hM ↦ (hGc (-M) hM.neg).neg) (fun k ↦ isViscositySuper_iff_neg.1 (hus k).super)
    (uniformContinuous_neg.comp_tendstoLocallyUniformlyOn hu)

/-- The equation `F(D²u) = f` as an equation with an operator depending on the point. -/
theorem isViscositySolution_iff_isOperatorSolution :
    IsViscositySolution F f Ω u ↔ IsOperatorSolution (fun M x ↦ F M - f x) Ω u :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A function is a viscosity supersolution if its negative is a subsolution of the dual equation.
-/
theorem isViscositySuper_of_neg
    (hu : IsViscositySub (fun M x ↦ -F (-M) - -f x) Ω fun x ↦ -u x) :
    IsViscositySuper (fun M x ↦ F M - f x) Ω u :=
  isViscositySuper_iff_neg.2 (by simpa only [neg_sub, sub_neg_eq_add, neg_add_eq_sub] using hu)

/-- **Stability for the equations** `F(D²u) = f` under locally uniform convergence. -/
theorem IsViscositySolution.of_tendsto (hlL : lam ≤ Lam) (hΩ : IsOpen Ω)
    (hFs : ∀ k, IsUniformlyElliptic lam Lam (Fs k))
    (hF : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm → Tendsto (fun k ↦ Fs k M) atTop (𝓝 (F M)))
    (hus : ∀ k, IsViscositySolution (Fs k) (fs k) Ω (us k))
    (hu : TendstoLocallyUniformlyOn us u atTop Ω) (hf : ContinuousOn f Ω)
    (hfs : TendstoLocallyUniformlyOn fs f atTop Ω) : IsViscositySolution F f Ω u := by
  refine isViscositySolution_iff_isOperatorSolution.2 (IsOperatorSolution.of_tendsto
    (Gs := fun k M x ↦ Fs k M - fs k x) hlL hΩ (fun k x _ M N hM hN ↦ ?_) (fun M hM ↦ ?_)
    (fun M _ ↦ continuousOn_const.sub hf)
    (fun k ↦ isViscositySolution_iff_isOperatorSolution.1 (hus k)) hu)
  · have h1 := hFs k M N hM hN
    dsimp only
    linarith
  · have h1 : TendstoLocallyUniformlyOn (fun k (_ : E) ↦ Fs k M) (fun _ ↦ F M) atTop Ω :=
      ((hF M hM).tendstoUniformlyOn_const Ω).tendstoLocallyUniformlyOn
    exact h1.sub hfs

/-! ### Compactness of the operators -/

/-- Every symmetric matrix is the matrix of a symmetric bilinear form. -/
theorem exists_symmMatrix_eq {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) :
    ∃ Q : E →L[ℝ] E →L[ℝ] ℝ, symmMatrix Q = M := by
  refine ⟨(innerSL ℝ).comp (Matrix.toEuclideanLin M).toContinuousLinearMap, ?_⟩
  have h1 : ∀ i j, ⟪(Matrix.toEuclideanLin M).toContinuousLinearMap (EuclideanSpace.single i 1),
      (EuclideanSpace.single j 1 : E)⟫ = M j i := fun i j ↦ by
    simp [EuclideanSpace.inner_single_right]
  ext i j
  simp only [symmMatrix, Matrix.of_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, h1]
  rw [hM.apply i j]
  ring

/-- **Uniformly elliptic operators are Lipschitz**, with a constant depending on `Λ` and `d`. -/
theorem IsUniformlyElliptic.abs_sub_le (hF : IsUniformlyElliptic lam Lam F) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (Q Q' : E →L[ℝ] E →L[ℝ] ℝ) :
    |F (symmMatrix Q) - F (symmMatrix Q')| ≤ Lam * d * ‖Q - Q'‖ := by
  obtain ⟨J, hJ⟩ : ∃ J : E →L[ℝ] E →L[ℝ] ℝ, ∀ a b, J a b = ⟪a, b⟫ := ⟨innerSL ℝ, fun _ _ ↦ rfl⟩
  have key : ∀ Q Q' : E →L[ℝ] E →L[ℝ] ℝ,
      F (symmMatrix Q) - F (symmMatrix Q') ≤ Lam * d * ‖Q - Q'‖ := fun Q Q' ↦ by
    have h1 := hF.sub_le_pucciPlus (isSymm_symmMatrix Q) (isSymm_symmMatrix Q')
    rw [← symmMatrix_sub] at h1
    have h2 : (symmMatrix (‖Q - Q'‖ • J - (Q - Q'))).PosSemidef := by
      refine posSemidef_symmMatrix fun a ↦ ?_
      have h3 := (le_abs_self _).trans ((Q - Q').le_opNorm₂ a a)
      simp only [_root_.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hJ,
        real_inner_self_eq_norm_sq] at h3 ⊢
      linarith
    have h3 := pucciPlus_mono (M := symmMatrix (Q - Q')) hl hlL h2
    have h7 : Q - Q' + (‖Q - Q'‖ • J - (Q - Q')) = ‖Q - Q'‖ • J := by
      ext a b
      simp only [_root_.add_apply, _root_.sub_apply]
      ring
    rw [← symmMatrix_add, h7] at h3
    have h4 := (isUniformlyElliptic_pucciPlus (d := d) hl hlL).add_smul_one_le hlL
      (M := 0) Matrix.isSymm_zero (norm_nonneg (Q - Q'))
    have h5 : symmMatrix (‖Q - Q'‖ • J) = 0 + ‖Q - Q'‖ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [zero_add, ← symmMatrix_innerSL hJ]
      ext i j
      simp [symmMatrix]
      ring
    rw [h5] at h3
    have h6 : pucciPlus lam Lam (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
      simpa using pucciPlus_smul (lam := lam) (Lam := Lam)
        (M := (0 : Matrix (Fin d) (Fin d) ℝ)) le_rfl
    linarith
  exact abs_sub_le_iff.2 ⟨key Q Q',
    (key Q' Q).trans_eq (congrArg (Lam * d * ·) (norm_sub_rev Q' Q))⟩

/-- **Compactness of uniformly elliptic operators.** A sequence of uniformly elliptic operators
with `F_k(0) = 0` has a subsequence which converges at every symmetric matrix to a uniformly
elliptic operator. If the operators are concave, then the limit is concave. -/
theorem exists_subseq_tendsto_operator (hl : 0 ≤ lam) (hlL : lam ≤ Lam)
    (hFs : ∀ k, IsUniformlyElliptic lam Lam (Fs k)) (hF0 : ∀ k, Fs k 0 = 0)
    (hconc : ∀ k, ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} (Fs k)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∃ F : Matrix (Fin d) (Fin d) ℝ → ℝ,
      IsUniformlyElliptic lam Lam F ∧ F 0 = 0 ∧
      ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F ∧
      ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm → Tendsto (fun k ↦ Fs (n k) M) atTop (𝓝 (F M)) := by
  have hLam : 0 ≤ Lam := hl.trans hlL
  have hlip : ∀ k (Q Q' : E →L[ℝ] E →L[ℝ] ℝ),
      |Fs k (symmMatrix Q) - Fs k (symmMatrix Q')| ≤ Lam * d * dist Q Q' := fun k Q Q' ↦
    ((hFs k).abs_sub_le hl hlL Q Q').trans_eq (congrArg (Lam * d * ·) (dist_eq_norm Q Q').symm)
  have : ProperSpace (E →L[ℝ] E →L[ℝ] ℝ) := FiniteDimensional.proper_real (E →L[ℝ] E →L[ℝ] ℝ)
  obtain ⟨n, hn, g, hg, -⟩ :=
    ArzelaAscoliSeq.exists_subseq_tendstoLocallyUniformlyOn_of_locally_lipschitz
    (X := E →L[ℝ] E →L[ℝ] ℝ) isOpen_univ (u := fun k Q ↦ Fs k (symmMatrix Q))
    (fun k ↦ (LipschitzWith.of_dist_le_mul (K := (Lam * d).toNNReal) fun Q Q' ↦ by
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
      exact hlip k Q Q').continuous.continuousOn)
    (fun Q _ ↦ ⟨Lam * d * dist Q 0, fun k ↦ by
      simpa [symmMatrix_zero, hF0 k] using hlip k Q 0⟩)
    (fun Q _ ↦ ⟨1, one_pos, Lam * d, by positivity, fun k Q' _ ↦ hlip k Q' Q⟩)
  have hpt : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm →
      ∃ a, Tendsto (fun k ↦ Fs (n k) M) atTop (𝓝 a) := fun M hM ↦ by
    obtain ⟨Q, rfl⟩ := exists_symmMatrix_eq hM
    exact ⟨g Q, hg.tendsto_at (mem_univ Q)⟩
  have hlim : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm →
      Tendsto (fun k ↦ Fs (n k) M) atTop (𝓝 (limUnder atTop fun k ↦ Fs (n k) M)) :=
    fun M hM ↦ tendsto_nhds_limUnder (hpt M hM)
  refine ⟨n, hn, fun M ↦ limUnder atTop fun k ↦ Fs (n k) M, fun M N hM hN ↦ ?_, ?_,
    ⟨(hconc 0).1, fun M hM N hN a b ha hb hab ↦ ?_⟩, hlim⟩
  · exact le_of_tendsto_of_tendsto' (hlim _ (hM.add hN)) ((hlim M hM).add_const _)
      fun k ↦ hFs (n k) M N hM hN
  · have h1 := hlim 0 Matrix.isSymm_zero
    simp only [hF0] at h1
    simp only [hF0]
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · exact le_of_tendsto_of_tendsto' (((hlim M hM).const_smul a).add ((hlim N hN).const_smul b))
      (hlim _ ((hconc 0).1 hM hN ha hb hab)) fun k ↦ (hconc (n k)).2 hM hN ha hb hab

/-! ### Compactness of the solutions -/

/-- **Compactness of solutions.** Solutions in the unit ball of equations with uniformly elliptic
operators with `|u_k| ≤ 1` and `|G_k(0, x)| ≤ 1` have a subsequence which converges locally
uniformly. -/
theorem exists_subseq_tendsto_solution (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hGs : ∀ k, ∀ x ∈ ball (0 : E) 1, IsUniformlyElliptic lam Lam fun M ↦ Gs k M x)
    (hus : ∀ k, IsOperatorSolution (Gs k) (ball 0 1) (us k))
    (hGc : ∀ k, ContinuousOn (Gs k 0) (ball 0 1))
    (hG1 : ∀ k, ∀ x ∈ ball (0 : E) 1, |Gs k 0 x| ≤ 1)
    (hu1 : ∀ k, ∀ x ∈ ball (0 : E) 1, |us k x| ≤ 1) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∃ u : E → ℝ,
      TendstoLocallyUniformlyOn (fun k ↦ us (n k)) u atTop (ball 0 1) := by
  obtain ⟨α, C, hα, hC, hhol⟩ := exists_holder_isPucci_ball d hd hl hlL
  have hsub := fun k ↦ (hus k).isPucciSub (hGs k)
  have hsup := fun k ↦ (hus k).isPucciSuper (hGs k)
  obtain ⟨n, hn, u, hu, -⟩ := ArzelaAscoliSeq.exists_subseq_tendstoLocallyUniformlyOn isOpen_ball
    (fun k ↦ (hus k).sub.1) (fun x hx ↦ ⟨1, fun k ↦ hu1 k x hx⟩) (fun x hx ↦ by
      set R := 1 - ‖x‖ with hR
      have hR0 : 0 < R := sub_pos.2 (mem_ball_zero_iff.1 hx)
      have hRB : ball x R ⊆ ball 0 1 := fun y hy ↦ by
        rw [mem_ball, dist_eq_norm] at hy
        rw [mem_ball_zero_iff]
        linarith [norm_le_norm_sub_add y x]
      have h1 : Tendsto (fun y ↦ C * (‖x - y‖ / R) ^ α * (1 + R ^ 2 * 1)) (𝓝 x) (𝓝 0) := by
        have h2 : Continuous fun y ↦ C * (‖x - y‖ / R) ^ α * (1 + R ^ 2 * 1) := by
          have h3 : Continuous fun y ↦ (‖x - y‖ / R) ^ α :=
            (Real.continuous_rpow_const hα.le).comp (by fun_prop)
          fun_prop
        exact h2.tendsto' _ _ (by simp [Real.zero_rpow hα.ne'])
      refine Metric.equicontinuousAt_of_continuity_modulus _ h1 _ ?_
      filter_upwards [ball_mem_nhds x (half_pos hR0)] with y hy k
      rw [Real.dist_eq]
      exact hhol α hα le_rfl (us k) (fun y ↦ -Gs k 0 y) x R 1 1 hR0 zero_le_one ((hsub k).mono hRB)
        ((hsup k).mono hRB) ((hGc k).neg.mono hRB) (fun z hz ↦ hu1 k z (hRB hz))
        (fun z hz ↦ (abs_neg _).trans_le (hG1 k z (hRB hz))) x (mem_ball_self (half_pos hR0)) y hy)
  exact ⟨n, hn, u, hu⟩

end EllipticRegularity
