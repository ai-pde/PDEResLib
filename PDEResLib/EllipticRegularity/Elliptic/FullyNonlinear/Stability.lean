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
* `exists_subseq_tendsto_operator`, `exists_subseq_tendstoUniformlyOn_operator`: compactness of the
  operators.
* `exists_subseq_tendsto_solution`: compactness of the solutions.
* `exists_limit_isOperatorSolution`: compactness of the equations together with their solutions.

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
  refine ⟨hu.continuousOn (Frequently.of_forall fun k ↦ (hus k).1), fun x₀ hx₀ φ hφ he hle ↦
    le_of_forall_pos_le_add_const_mul (C := 2 + 4 * (Lam * d)) fun ε hε ↦ ?_⟩
  have hs : (hessian φ x₀).IsSymm := hessian_eq_symmMatrix hφ ▸ isSymm_symmMatrix _
  obtain ⟨V, hV, h1⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 (hG _ hs) ε hε x₀ hx₀
  rw [hΩ.nhdsWithin_eq hx₀] at hV
  obtain ⟨k, hk, x, ⟨⟨hxV, h2⟩, hxΩ⟩, h3⟩ := (h1.and (IsViscositySub.eventually_exists_nonneg hΩ
    hus hu hx₀ hφ he hle hε (inter_mem hV (((hGc _ hs).continuousAt (hΩ.mem_nhds hx₀)).eventually
      (ball_mem_nhds _ hε))))).exists
  have h4 := (hGs k x hxΩ).add_smul_one_le hlL hs (by positivity : 0 ≤ 4 * ε)
  have h5 : dist (G (hessian φ x₀) x) (G (hessian φ x₀) x₀) < ε := h2
  have h6 := hk x hxV
  rw [Real.dist_eq, abs_lt] at h5 h6
  linarith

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
    (Gs := fun k M x ↦ Fs k M - fs k x) hlL hΩ (fun k x _ ↦ (hFs k).sub_const _) (fun M hM ↦ ?_)
    (fun M _ ↦ continuousOn_const.sub hf)
    (fun k ↦ isViscositySolution_iff_isOperatorSolution.1 (hus k)) hu)
  have h1 : TendstoLocallyUniformlyOn (fun k (_ : E) ↦ Fs k M) (fun _ ↦ F M) atTop Ω :=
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
  have key : ∀ Q Q' : E →L[ℝ] E →L[ℝ] ℝ,
      F (symmMatrix Q) - F (symmMatrix Q') ≤ Lam * d * ‖Q - Q'‖ := fun Q Q' ↦
    sub_le_iff_le_add'.2 (hF.symmMatrix_le hl hlL (Q - Q').opNorm_nonneg fun a ↦ by
      have h1 := (le_abs_self _).trans ((Q - Q').le_opNorm₂ a a)
      simp only [_root_.sub_apply] at h1
      linarith)
  exact abs_sub_le_iff.2 ⟨key Q Q',
    (key Q' Q).trans_eq (congrArg (Lam * d * ·) (norm_sub_rev Q' Q))⟩

/-- Uniformly elliptic operators are continuous functions of the bilinear form. -/
theorem IsUniformlyElliptic.continuous_comp_symmMatrix (hF : IsUniformlyElliptic lam Lam F)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) :
    Continuous fun Q : E →L[ℝ] E →L[ℝ] ℝ ↦ F (symmMatrix Q) := by
  refine (LipschitzWith.of_dist_le' (α := E →L[ℝ] E →L[ℝ] ℝ) (K := Lam * d)
    fun Q Q' ↦ ?_).continuous
  exact (hF.abs_sub_le hl hlL Q Q').trans_eq (congrArg (Lam * d * ·) (dist_eq_norm Q Q').symm)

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
    (fun k ↦ (LipschitzWith.of_dist_le' (K := Lam * d) (hlip k)).continuous.continuousOn)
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

/-- **Operators with a vanishing dependence on the point.** Let `G_k(M, x)` be uniformly elliptic
and concave in `M`, with `G_k(0, x₀) = 0`, and let `G_k(M, x)` and `G_k(M, x₀)` differ by at most
`(1 + ‖M‖) / (k + 1)`. Then `|G_k(0, x)| ≤ 1`, and a subsequence converges, uniformly in `x`, to an
operator which does not depend on `x`. -/
theorem exists_subseq_tendstoUniformlyOn_operator {X : Type*} [TopologicalSpace X] {S : Set X}
    {x₀ : X} (hx₀ : x₀ ∈ S) {Gs : ℕ → Matrix (Fin d) (Fin d) ℝ → X → ℝ} (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (hGs : ∀ k, IsConcaveOperator lam Lam (Gs k) S) (hG0 : ∀ k, Gs k 0 x₀ = 0)
    (hosc : ∀ k, ∀ x ∈ S, ∀ Q : E →L[ℝ] E →L[ℝ] ℝ,
      |Gs k (symmMatrix Q) x - Gs k (symmMatrix Q) x₀| ≤ 1 / ((k : ℝ) + 1) * (1 + ‖Q‖)) :
    (∀ k, ∀ x ∈ S, |Gs k 0 x| ≤ 1) ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
      ∃ F : Matrix (Fin d) (Fin d) ℝ → ℝ, IsUniformlyElliptic lam Lam F ∧ F 0 = 0 ∧
        ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F ∧
        ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm →
          TendstoUniformlyOn (fun k ↦ Gs (n k) M) (fun _ ↦ F M) atTop S := by
  refine ⟨fun k x hx ↦ ?_, ?_⟩
  · have h1 := hosc k x hx 0
    rw [symmMatrix_zero, hG0, sub_zero, ContinuousLinearMap.opNorm_zero, add_zero, mul_one] at h1
    exact h1.trans ((div_le_one (by positivity)).2 (by linarith [k.cast_nonneg (α := ℝ)]))
  obtain ⟨n, hn, F, hF, hF0, hFc, hFlim⟩ := exists_subseq_tendsto_operator hl hlL
    (fun k ↦ (hGs k).elliptic x₀ hx₀) hG0 (fun k ↦ (hGs k).concave x₀ hx₀)
  refine ⟨n, hn, F, hF, hF0, hFc, fun M hM ↦ Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨Q, rfl⟩ := exists_symmMatrix_eq hM
  have h1 : Tendsto (fun k ↦ 1 / ((n k : ℝ) + 1) * (1 + ‖Q‖)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn.tendsto_atTop).mul_const (1 + ‖Q‖)
  filter_upwards [h1.eventually (gt_mem_nhds (half_pos hε)),
    (hFlim _ hM).eventually (ball_mem_nhds _ (half_pos hε))] with k hk1 hk2 x hx
  rw [Real.dist_eq] at hk2
  rw [dist_comm, Real.dist_eq]
  refine (abs_sub_le _ (Gs (n k) (symmMatrix Q) x₀) _).trans_lt ?_
  linarith [(hosc (n k) x hx Q).trans_lt hk1]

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
      have hRB : ball x R ⊆ ball 0 1 := ball_subset_ball' (by rw [dist_zero_right]; linarith)
      have h1 : Tendsto (fun y ↦ C * (‖x - y‖ / R) ^ α * (1 + R ^ 2 * 1)) (𝓝 x) (𝓝 0) := by
        have h2 : Continuous fun y ↦ C * (‖x - y‖ / R) ^ α * (1 + R ^ 2 * 1) := by
          fun_prop (disch := exact hα.le)
        exact h2.tendsto' _ _ (by simp [Real.zero_rpow hα.ne'])
      refine Metric.equicontinuousAt_of_continuity_modulus _ h1 _ ?_
      filter_upwards [ball_mem_nhds x (half_pos hR0)] with y hy k
      rw [Real.dist_eq]
      exact hhol α hα le_rfl (us k) (fun y ↦ -Gs k 0 y) x R 1 1 hR0 zero_le_one ((hsub k).mono hRB)
        ((hsup k).mono hRB) ((hGc k).neg.mono hRB) (fun z hz ↦ hu1 k z (hRB hz))
        (fun z hz ↦ (abs_neg _).trans_le (hG1 k z (hRB hz))) x (mem_ball_self (half_pos hR0)) y hy)
  exact ⟨n, hn, u, hu⟩

/-- **Compactness of the equations together with the solutions.** Let `G_k(M, x)` be uniformly
elliptic and concave in `M`, with `G_k(0, 0) = 0`, and let `G_k(M, x)` and `G_k(M, 0)` differ by at
most `(1 + ‖M‖) / (k + 1)`. Then solutions `u_k` of `G_k(D²u, x) = 0` in the unit ball with
`|u_k| ≤ 1` have a subsequence which converges to a solution of an equation `F(D²u) = 0`. -/
theorem exists_limit_isOperatorSolution (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hGs : ∀ k, IsConcaveOperator lam Lam (Gs k) (ball 0 1)) (hG0 : ∀ k, Gs k 0 0 = 0)
    (hus : ∀ k, IsOperatorSolution (Gs k) (ball 0 1) (us k))
    (hu1 : ∀ k, ∀ x ∈ ball (0 : E) 1, |us k x| ≤ 1)
    (hosc : ∀ k, ∀ x ∈ ball (0 : E) 1, ∀ Q : E →L[ℝ] E →L[ℝ] ℝ,
      |Gs k (symmMatrix Q) x - Gs k (symmMatrix Q) 0| ≤ 1 / ((k : ℝ) + 1) * (1 + ‖Q‖)) :
    ∃ (n : ℕ → ℕ) (F : Matrix (Fin d) (Fin d) ℝ → ℝ) (u : E → ℝ),
      IsUniformlyElliptic lam Lam F ∧ F 0 = 0 ∧
      ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F ∧
      IsOperatorSolution (fun M _ ↦ F M) (ball 0 1) u ∧ (∀ x ∈ ball (0 : E) 1, |u x| ≤ 1) ∧
      (∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm →
        Tendsto (fun k ↦ Gs (n k) M 0) atTop (𝓝 (F M))) ∧
      TendstoLocallyUniformlyOn (fun k ↦ us (n k)) u atTop (ball 0 1) := by
  have h0 : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self one_pos
  obtain ⟨hG1, n, hn, F, hF, hF0, hFc, hFlim⟩ :=
    exists_subseq_tendstoUniformlyOn_operator h0 hl.le hlL hGs hG0 hosc
  obtain ⟨m, hm, u, hulim⟩ := exists_subseq_tendsto_solution hd hl hlL
    (fun k ↦ (hGs (n k)).elliptic) (fun k ↦ hus (n k))
    (fun k ↦ (hGs (n k)).continuousOn 0 Matrix.isSymm_zero) (fun k ↦ hG1 (n k))
    (fun k ↦ hu1 (n k))
  have hGlim : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm → TendstoUniformlyOn
      (fun k ↦ Gs (n (m k)) M) (fun _ ↦ F M) atTop (ball 0 1) := fun M hM v hv ↦
    hm.tendsto_atTop.eventually (hFlim M hM v hv)
  exact ⟨fun k ↦ n (m k), F, u, hF, hF0, hFc, .of_tendsto hlL isOpen_ball
    (fun k ↦ (hGs (n (m k))).elliptic) (fun M hM ↦ (hGlim M hM).tendstoLocallyUniformlyOn)
    (fun _ _ ↦ continuousOn_const) (fun k ↦ hus (n (m k))) hulim,
    fun x hx ↦ le_of_tendsto' (hulim.tendsto_at hx).abs fun k ↦ hu1 (n (m k)) x hx,
    fun M hM ↦ (hGlim M hM).tendsto_at h0, hulim⟩

end EllipticRegularity
