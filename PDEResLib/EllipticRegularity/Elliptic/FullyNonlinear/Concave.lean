import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.FirstOrder
import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.TouchingParaboloids
import PDEResLib.Toolkit.Calculus.Convex.SecondDifferenceBounds

/-!
# Second differences of solutions of concave equations
 Let `F` be uniformly elliptic and concave, and let `F(D²u) = 0` in the unit ball. The average of
two subsolutions is a subsolution, so the second differences of `u` are subsolutions for the
extremal operator `𝓜⁺`. With the `L^ε` bound for second differences and the local maximum principle
this gives an upper bound for the second derivatives, and the equation then gives a lower bound.

## Main results

* `IsViscositySub.half_add`: the average of two subsolutions.
* `IsViscositySolution.isPucciSub_secondDifference`: second differences are subsolutions.
* `neg_le_apply_self_of_le_pucciPlus`: an upper bound for a quadratic form and a lower bound for
  `𝓜⁺` give a lower bound for the quadratic form.
* `exists_abs_secondDifference_le`: the interior **`C^{1,1}` estimate**.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Chapter 6.
-/

open Matrix Metric Filter Topology PDEResLib Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ} {F : Matrix (Fin d) (Fin d) ℝ → ℝ}
  {Ω : Set (EuclideanSpace ℝ (Fin d))} {f g u v : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The operator `M ↦ c F(c⁻¹ M)` has the same ellipticity constants as `F`. -/
theorem IsUniformlyElliptic.mul_comp_smul (hF : IsUniformlyElliptic lam Lam F) {c : ℝ}
    (hc : 0 < c) : IsUniformlyElliptic lam Lam fun M ↦ c * F (c⁻¹ • M) := by
  intro M N hM hN
  have h1 := mul_le_mul_of_nonneg_left (hF (c⁻¹ • M) (c⁻¹ • N) (hM.smul _) (hN.smul _)) hc.le
  rw [pucciPlus_smul (by positivity), mul_add, mul_inv_cancel_left₀ hc.ne', ← smul_add] at h1
  exact h1

/-- A positive multiple of a viscosity subsolution. -/
theorem IsViscositySub.const_mul (hu : IsViscositySub (fun M x ↦ F M - f x) Ω u) {c : ℝ}
    (hc : 0 < c) :
    IsViscositySub (fun M x ↦ c * F (c⁻¹ • M) - c * f x) Ω fun x ↦ c * u x := by
  refine ⟨continuousOn_const.mul hu.1, fun x hx φ hφ he hle ↦ ?_⟩
  have h1 := hu.2 x hx (fun y ↦ c⁻¹ * φ y) (contDiffAt_const.mul hφ)
    (by simp only at he ⊢; rw [← he, inv_mul_cancel_left₀ hc.ne'])
    (hle.mono fun y hy ↦ by
      simp only at hy ⊢
      rwa [le_inv_mul_iff₀ hc])
  dsimp only at h1 ⊢
  have h2 : hessian (fun y ↦ c⁻¹ * φ y) x = c⁻¹ • hessian φ x := by
    simpa using hessian_const_mul_add φ c⁻¹ 0 x
  rw [h2] at h1
  rw [← mul_sub]
  exact mul_nonneg hc.le h1

/-- A viscosity subsolution of `F(D²u) = f` is a subsolution for the operator `𝓜⁺`. -/
theorem IsViscositySub.isPucciSub (hF : IsUniformlyElliptic lam Lam F)
    (hu : IsViscositySub (fun M x ↦ F M - f x) Ω u) :
    IsPucciSub lam Lam (fun x ↦ f x - F 0) Ω u := by
  refine ⟨hu.1, fun x hx φ hφ he hle ↦ ?_⟩
  have h1 := hu.2 x hx φ hφ he hle
  dsimp only at h1 ⊢
  rw [hessian_eq_symmMatrix hφ] at h1 ⊢
  have h2 := hF.sub_le_pucciPlus (isSymm_symmMatrix (fderiv ℝ (fderiv ℝ φ) x)) isSymm_zero
  rw [sub_zero] at h2
  linarith

/-- **The average of two viscosity subsolutions** of a concave equation is a subsolution. -/
theorem IsViscositySub.half_add (hF : IsUniformlyElliptic lam Lam F)
    (hconc : ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hu : IsViscositySub (fun M x ↦ F M - f x) Ω u)
    (hv : IsViscositySub (fun M x ↦ F M - g x) Ω v) :
    IsViscositySub (fun M x ↦ F M - (1 / 2 * f x + 1 / 2 * g x)) Ω
      fun x ↦ 1 / 2 * u x + 1 / 2 * v x := by
  obtain ⟨J, hJ⟩ : ∃ J : E →L[ℝ] E →L[ℝ] ℝ, ∀ a b, J a b = ⟪a, b⟫ := ⟨innerSL ℝ, fun _ _ ↦ rfl⟩
  have hu' := hu.const_mul (c := 1 / 2) (by norm_num)
  have hv' := hv.const_mul (c := 1 / 2) (by norm_num)
  have hF' := hF.mul_comp_smul (c := 1 / 2) (by norm_num)
  refine ⟨hu'.1.add hv'.1, fun x₀ hx₀ φ hφ he hle ↦ ?_⟩
  set B := fderiv ℝ (fderiv ℝ φ) x₀ with hB
  dsimp only
  rw [hessian_eq_symmMatrix hφ, ← hB]
  have key : ∀ η : ℝ, 0 < η →
      1 / 2 * f x₀ + 1 / 2 * g x₀ - η ≤ F (symmMatrix B) + Lam * d * (4 * η) := by
    intro η hη
    have hcf := (hf.continuousAt (hΩ.mem_nhds hx₀)).eventually (ball_mem_nhds (f x₀) hη)
    have hcg := (hg.continuousAt (hΩ.mem_nhds hx₀)).eventually (ball_mem_nhds (g x₀) hη)
    obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
      ((((Asymptotics.isLittleO_iff.1 (isLittleO_taylor_two hφ) hη).and hle).and
        (hΩ.mem_nhds hx₀)).and (hcf.and hcg))
    have hKΩ : closedBall x₀ R ⊆ Ω := fun z hz ↦ (hball hz).1.2
    obtain ⟨ε, x, y₁, y₂, L₁, L₂, Q₁, Q₂, -, hy₁, hy₂, hm₁, hm₂, h₁, h₂, hQ, -⟩ :=
      exists_supConvolution_contact (L := fderiv ℝ φ x₀) (Q := B + (4 * η) • J)
        (c := φ x₀) hR hη one_pos (hu'.1.mono hKΩ) (hv'.1.mono hKΩ) he (by
          intro z hz
          have h1 := (hball hz).1.1.1
          have h2 := (hball hz).1.1.2
          rw [norm_pow, norm_norm, Real.norm_eq_abs] at h1
          simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hJ,
            real_inner_self_eq_norm_sq]
          linarith [(le_abs_self _).trans h1])
    have hK : IsCompact (closedBall x₀ R) := isCompact_closedBall x₀ R
    have a1 := hu'.le_of_supConvolution hF' hlL hK hKΩ
      (mem_of_superset (isOpen_ball.mem_nhds hy₁) ball_subset_closedBall) hm₁ h₁
    have a2 := hv'.le_of_supConvolution hF' hlL hK hKΩ
      (mem_of_superset (isOpen_ball.mem_nhds hy₂) ball_subset_closedBall) hm₂ h₂
    have a3 := hconc.2 (x := (1 / 2 : ℝ)⁻¹ • symmMatrix Q₁) ((isSymm_symmMatrix Q₁).smul _)
      (y := (1 / 2 : ℝ)⁻¹ • symmMatrix Q₂) ((isSymm_symmMatrix Q₂).smul _)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [smul_inv_smul₀ (by norm_num), smul_inv_smul₀ (by norm_num), smul_eq_mul, smul_eq_mul] at a3
    have hN : ∀ a, 0 ≤ (B + (4 * η) • J - (Q₁ + Q₂)) a a := fun a ↦ by
      have := hQ a
      simp only [_root_.sub_apply, _root_.add_apply] at this ⊢
      linarith
    -- the operator is monotone
    have a4 := hF.sub_le_pucciPlus ((isSymm_symmMatrix Q₁).add (isSymm_symmMatrix Q₂))
      (isSymm_symmMatrix (B + (4 * η) • J))
    have a5 := (pucciPlus_le_of_posSemidef hlL (posSemidef_symmMatrix hN)).2
    have a6 := mul_nonneg hl (posSemidef_symmMatrix hN).trace_nonneg
    have a7 : pucciPlus lam Lam (symmMatrix Q₁ + symmMatrix Q₂ - symmMatrix (B + (4 * η) • J)) =
        -pucciMinus lam Lam (symmMatrix (B + (4 * η) • J - (Q₁ + Q₂))) := by
      rw [pucciMinus_eq_neg_pucciPlus, neg_neg, ← symmMatrix_neg, ← symmMatrix_add,
        sub_eq_add_neg, ← symmMatrix_neg, ← symmMatrix_add]
      congr 2
      ext a b
      simp only [_root_.sub_apply, _root_.add_apply, _root_.neg_apply]
      ring
    rw [a7] at a4
    have a8 := hF.add_smul_one_le hlL (isSymm_symmMatrix B) (by positivity : 0 ≤ 4 * η)
    rw [← symmMatrix_add_smul hJ] at a8
    have b1 := (hball (ball_subset_closedBall hy₁)).2.1
    have b2 := (hball (ball_subset_closedBall hy₂)).2.2
    rw [Real.dist_eq] at b1 b2
    linarith [neg_abs_le (f y₁ - f x₀), neg_abs_le (g y₂ - g x₀)]
  have h1 : Tendsto (fun η : ℝ ↦ 1 / 2 * f x₀ + 1 / 2 * g x₀ - η) (𝓝[>] 0)
      (𝓝 (1 / 2 * f x₀ + 1 / 2 * g x₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have h2 : Tendsto (fun η : ℝ ↦ F (symmMatrix B) + Lam * d * (4 * η)) (𝓝[>] 0)
      (𝓝 (F (symmMatrix B))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have h3 := le_of_tendsto_of_tendsto h1 h2
    (by filter_upwards [self_mem_nhdsWithin] with η hη using key η hη)
  linarith

/-- **Second differences of a solution of a concave equation** are subsolutions for `𝓜⁺`. -/
theorem IsViscositySolution.isPucciSub_secondDifference (hF : IsUniformlyElliptic lam Lam F)
    (hconc : ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F) (hl : 0 < lam)
    (hlL : lam ≤ Lam) {z h : E} {r R : ℝ} (hu : IsViscositySolution F (fun _ ↦ 0) (ball z R) u)
    (hh : r + ‖h‖ ≤ R) : IsPucciSub lam Lam (fun _ ↦ 0) (ball z r) (secondDifference u h) := by
  have hmaps : ∀ k : E, ‖k‖ = ‖h‖ → ball z r ⊆ (· + k) ⁻¹' ball z R := fun k hk x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_preimage, mem_ball, dist_eq_norm, add_sub_right_comm]
    linarith [norm_add_le (x - z) k]
  have hshift : ∀ k : E, ‖k‖ = ‖h‖ →
      IsViscositySub (fun M _ ↦ F M - 0) (ball z r) fun x ↦ u (x + k) := fun k hk ↦
    ⟨(hu.sub.comp_add_right k).1.mono (hmaps k hk),
      fun x hx ↦ (hu.sub.comp_add_right k).2 x (hmaps k hk hx)⟩
  have h1 := IsViscositySub.half_add hF hconc hl.le hlL isOpen_ball continuousOn_const
    continuousOn_const (hshift h rfl) (hshift (-h) (norm_neg h))
  have h2 := h1.isPucciSub_sub hF hl.le hlL isOpen_ball continuousOn_const continuousOn_const
    (hu.mono (ball_subset_ball (by linarith [norm_nonneg h]))).super
  convert h2.affine hl hlL (zero_le_two (α := ℝ)) 0 using 2 with x
  · ring
  · rw [secondDifference, sub_eq_add_neg x h]
    ring

/-- The quadratic form of a positive semidefinite matrix is bounded by the trace. -/
theorem dotProduct_mulVec_le_trace_mul {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef)
    (a : E) : a.ofLp ⬝ᵥ P *ᵥ a.ofLp ≤ P.trace * ‖a‖ ^ 2 := by
  have hA : (‖a‖ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) - vecMulVec a.ofLp a.ofLp).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp [vecMulVec_apply]
      · simp [vecMulVec_apply, hij, hij.symm, mul_comm]
    · have h1 := real_inner_mul_inner_self_le a (WithLp.toLp 2 x)
      have h2 : ⟪a, WithLp.toLp 2 x⟫ = x ⬝ᵥ a.ofLp := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp
      have h3 : ⟪(WithLp.toLp 2 x : E), WithLp.toLp 2 x⟫ = x ⬝ᵥ x := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp
      rw [h2, h3, real_inner_self_eq_norm_sq] at h1
      rw [sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, star_trivial, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      simp only [dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      rw [dotProduct_comm a.ofLp x]
      linarith
  have h1 := trace_mul_nonneg_of_posSemidef hA hP
  rw [sub_mul, trace_sub, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul, vecMulVec_mul,
    trace_vecMulVec] at h1
  rw [dotProduct_mulVec, dotProduct_comm]
  linarith

/-- If a quadratic form is at most `K|a|²` and `𝓜⁺` of it is at least `−A`, then the quadratic form
is bounded below. -/
theorem neg_le_apply_self_of_le_pucciPlus (hl : 0 < lam) (hlL : lam ≤ Lam)
    {Q : E →L[ℝ] E →L[ℝ] ℝ} {K A : ℝ} (hK : 0 ≤ K) (hQ : ∀ a, Q a a ≤ K * ‖a‖ ^ 2)
    (hA : -A ≤ pucciPlus lam Lam (symmMatrix Q)) (a : E) :
    -((Lam * d * K + A) / lam * ‖a‖ ^ 2) ≤ Q a a := by
  obtain ⟨J, hJ⟩ : ∃ J : E →L[ℝ] E →L[ℝ] ℝ, ∀ a b, J a b = ⟪a, b⟫ := ⟨innerSL ℝ, fun _ _ ↦ rfl⟩
  have hPa (b : E) : (-Q + K • J) b b = K * ‖b‖ ^ 2 - Q b b := by
    simp only [_root_.add_apply, _root_.neg_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hJ,
      real_inner_self_eq_norm_sq]
    ring
  have hP : (symmMatrix (-Q + K • J)).PosSemidef := posSemidef_symmMatrix fun b ↦ by
    rw [hPa]
    linarith [hQ b]
  have h1 := pucciPlus_le_of_posSemidef hlL hP
  have h2 := (isUniformlyElliptic_pucciPlus hl.le hlL)
    (-symmMatrix (-Q + K • J)) (K • 1) (isSymm_symmMatrix _).neg ((isSymm_one).smul K)
  have h3 : -symmMatrix (-Q + K • J) + K • 1 = symmMatrix Q := by
    rw [symmMatrix_add_smul hJ, symmMatrix_neg]
    abel
  have h4 : pucciPlus lam Lam (K • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ Lam * d * K := by
    rw [pucciPlus_smul hK]
    have h5 := (pucciPlus_le_of_posSemidef hlL (PosSemidef.one (n := Fin d) (R := ℝ))).1
    rw [trace_one, Fintype.card_fin] at h5
    calc K * _ ≤ K * (Lam * d) := by gcongr
      _ = _ := by ring
  rw [h3] at h2
  have h5 : pucciPlus lam Lam (-symmMatrix (-Q + K • J)) =
      -pucciMinus lam Lam (symmMatrix (-Q + K • J)) := by
    rw [pucciMinus_eq_neg_pucciPlus, neg_neg]
  have h6 : (symmMatrix (-Q + K • J)).trace ≤ (Lam * d * K + A) / lam := by
    rw [le_div_iff₀ hl]
    linarith [h1.2]
  have h7 := dotProduct_mulVec_le_trace_mul hP a
  rw [dotProduct_symmMatrix_mulVec, WithLp.toLp_ofLp, hPa] at h7
  have h8 : (symmMatrix (-Q + K • J)).trace * ‖a‖ ^ 2 ≤
      (Lam * d * K + A) / lam * ‖a‖ ^ 2 := by gcongr
  have h9 : 0 ≤ K * ‖a‖ ^ 2 := by positivity
  linarith

/-- **The upper bound for second differences.** For a solution of a concave equation in the unit
ball with `|u| ≤ 1` and `|F(0)| ≤ 1`, second differences in a small ball are at most `C|h|²`. -/
theorem exists_secondDifference_le (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ 0 < C ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (u : EuclideanSpace ℝ (Fin d) → ℝ), IsUniformlyElliptic lam Lam F →
      ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F → |F 0| ≤ 1 →
      IsViscositySolution F (fun _ ↦ 0) (ball 0 1) u →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, |u x| ≤ 1) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, ∀ h, ‖h‖ < δ →
        secondDifference u h x ≤ C * ‖h‖ ^ 2 := by
  classical
  obtain ⟨δ₀, ε, C₀, hδ₀, hδ₀1, hε, hC₀, hdecay⟩ :=
    exists_measure_sdiff_paraboloidContact_le hd hl hlL
  obtain ⟨C₁, hC₁, hlm⟩ := localMax_isPucciSub_ball hd hl hlL (p := ε / 2) (by positivity)
  set B := ball (0 : EuclideanSpace ℝ (Fin d)) δ₀ with hB
  set V := (volume B).toReal with hV
  have hBtop : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ hδ₀).ne' hBtop
  obtain ⟨C₂, hC₂, hlayer⟩ := setLIntegral_rpow_le_of_measure_gt_le
    (X := EuclideanSpace ℝ (Fin d)) (μ := volume) hε (C := C₀ / V) (by positivity)
  refine ⟨min (δ₀ / 2) (1 - δ₀) / 2, C₁ * C₂ ^ (1 / (ε / 2)), ?_, ?_, by positivity,
    fun F u hF hconc hF0 hu hu1 x hx h hh ↦ ?_⟩
  · have : 0 < 1 - δ₀ := by linarith
    positivity
  · linarith [min_le_left (δ₀ / 2) (1 - δ₀)]
  have hδ1 := min_le_left (δ₀ / 2) (1 - δ₀)
  have hδ2 := min_le_right (δ₀ / 2) (1 - δ₀)
  rcases eq_or_ne h 0 with rfl | h0
  · simp only [secondDifference, add_zero, sub_zero, norm_zero]
    linarith
  have hn : 0 < ‖h‖ := norm_pos_iff.2 h0
  have hin : ∀ y ∈ B, y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
      y + h ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
      y - h ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := fun y hy ↦ by
    rw [hB, mem_ball_zero_iff] at hy
    simp only [mem_ball_zero_iff]
    refine ⟨by linarith, by linarith [norm_add_le y h], by linarith [norm_sub_le y h]⟩
  -- `-u` is a supersolution, so it is touched from below by paraboloids at most points
  have hneg : IsPucciSuper lam Lam (fun _ ↦ 1) (ball 0 1) fun y ↦ -u y := by
    rw [isPucciSuper_neg_iff]
    have h1 := hu.sub.isPucciSub hF
    refine ⟨by simpa using h1.1, fun y hy φ hφ he hle ↦ ?_⟩
    have h2 := h1.2 y hy φ hφ (by simpa using he) (by simpa using hle)
    dsimp only at h2 ⊢
    linarith [le_abs_self (F 0)]
  set w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (‖h‖ ^ 2)⁻¹ * secondDifference u h y + 0 with hw
  have hwsub : IsPucciSub lam Lam (fun _ ↦ (‖h‖ ^ 2)⁻¹ * 0) B w :=
    (hu.isPucciSub_secondDifference hF hconc hl hlL (by linarith)).affine hl hlL
      (by positivity) 0
  set U : EuclideanSpace ℝ (Fin d) → ℝ := B.piecewise (fun y ↦ max (w y) 0) 0 with hU
  have hUm : Measurable U :=
    (hwsub.1.sup continuousOn_const).measurable_piecewise continuousOn_const measurableSet_ball
  have hUB : ∀ y ∈ B, U y = max (w y) 0 := fun y hy ↦ Set.piecewise_eq_of_mem _ _ _ hy
  have hdist : ∀ t : ℝ, 0 < t →
      volume {y | y ∈ B ∧ t < U y} ≤ ENNReal.ofReal (C₀ / V * t ^ (-ε)) * volume B := by
    intro t ht
    have hsub : {y | y ∈ B ∧ t < U y} ⊆
        B \ paraboloidContact (ball 0 1) (fun y ↦ -u y) t := by
      rintro y ⟨hy, hyt⟩
      refine ⟨hy, fun hc ↦ ?_⟩
      have h1 := neg_mul_sq_le_of_mem_paraboloidContact hc (hin y hy).2.1 (hin y hy).2.2
      rw [hUB y hy, lt_max_iff] at hyt
      rcases hyt with h2 | h2
      · simp only [hw, add_zero, secondDifference] at h2
        rw [lt_inv_mul_iff₀ (by positivity)] at h2
        linarith
      · linarith
    refine (measure_mono hsub).trans ((hdecay _ hneg (fun y hy ↦ by
      rw [abs_neg]
      exact hu1 y hy) t ht).trans_eq ?_)
    rw [← ENNReal.ofReal_toReal hBtop, ← ENNReal.ofReal_mul (by positivity), ← hV]
    congr 1
    field_simp
  have hint := hlayer B U measurableSet_ball hUm (fun y hy ↦ by
    rw [hUB y hy]
    exact le_max_right _ _) hdist
  have h1 := hlm w _ 0 δ₀ hδ₀ hwsub continuousOn_const x
    (ball_subset_ball (by linarith) hx)
  have h2 : ⨍⁻ y in B, ENNReal.ofReal (max (w y) 0 ^ (ε / 2)) ∂volume ≤ ENNReal.ofReal C₂ := by
    rw [setLAverage_eq]
    refine ENNReal.div_le_of_le_mul ((le_of_eq ?_).trans hint)
    exact setLIntegral_congr_fun measurableSet_ball fun y hy ↦ by rw [hUB y hy]
  rw [mul_zero, eLpNorm_fun_zero, mul_zero, add_zero] at h1
  have h3 : ENNReal.ofReal (w x) ≤ ENNReal.ofReal (C₁ * C₂ ^ (1 / (ε / 2))) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul hC₁.le, ← ENNReal.ofReal_rpow_of_nonneg hC₂.le (by positivity)]
    gcongr
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  simp only [hw, add_zero] at h4
  rw [inv_mul_le_iff₀ (by positivity)] at h4
  linarith

/-- **The interior `C^{1,1}` estimate for concave equations.** For a solution of `F(D²u) = 0` in the
unit ball with `|u| ≤ 1` and `|F(0)| ≤ 1`, where `F` is uniformly elliptic and concave, the second
differences in a small ball are bounded by `C|h|²`. -/
theorem exists_abs_secondDifference_le (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ 0 < C ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (u : EuclideanSpace ℝ (Fin d) → ℝ), IsUniformlyElliptic lam Lam F →
      ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F → |F 0| ≤ 1 →
      IsViscositySolution F (fun _ ↦ 0) (ball 0 1) u →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, |u x| ≤ 1) →
      ∀ x h, x + h ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ →
        x - h ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ →
        |secondDifference u h x| ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨δ, C, hδ, hδ1, hC, hupper⟩ := exists_secondDifference_le d hd hl hlL
  set C' := (Lam * d * (2 * C) + 1) / lam with hC'
  have hL : 0 < Lam := hl.trans_le hlL
  refine ⟨δ / 4, C + C', by positivity, by linarith, by positivity,
    fun F u hF hconc hF0 hu hu1 x h hxh hxh' ↦ ?_⟩
  set K := closedBall (0 : EuclideanSpace ℝ (Fin d)) (δ / 2) with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKconv : Convex ℝ K := convex_closedBall _ _
  have hKne : K.Nonempty := nonempty_closedBall.2 (by positivity)
  have hKB : K ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
  have huc : ContinuousOn u K := hu.sub.1.mono hKB
  set B := ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 4) with hB
  have hBK : B ⊆ K := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hmid : ∀ {y k : EuclideanSpace ℝ (Fin d)} {r : ℝ}, ‖y + k‖ ≤ r → ‖y - k‖ ≤ r →
      ‖y‖ ≤ r ∧ ‖k‖ ≤ r := fun {y k r} h1 h2 ↦ by
    have h3 := norm_add_le (y + k) (y - k)
    have h4 := norm_sub_le (y + k) (y - k)
    rw [show y + k + (y - k) = (2 : ℝ) • y by module, norm_smul, Real.norm_ofNat] at h3
    rw [show y + k - (y - k) = (2 : ℝ) • k by module, norm_smul, Real.norm_ofNat] at h4
    exact ⟨by linarith, by linarith⟩
  have hupK : ∀ y k, y + k ∈ K → y - k ∈ K → secondDifference u k y ≤ C * ‖k‖ ^ 2 := by
    intro y k h1 h2
    obtain ⟨h3, h4⟩ := hmid (mem_closedBall_zero_iff.1 h1) (mem_closedBall_zero_iff.1 h2)
    exact hupper F u hF hconc hF0 hu hu1 y (mem_ball_zero_iff.2 (by linarith)) k (by linarith)
  -- the lower bound for the sup-convolutions
  have hlow : ∀ ε : ℝ, 0 < ε → 2 * C ≤ ε⁻¹ → 4 * ε < (δ / 4) ^ 2 →
      -(C' * ‖h‖ ^ 2) ≤ secondDifference (supConvolution K ε u) h x := by
    intro ε hε hCε hεδ
    have hsc := convexOn_supConvolution_add hKc hKne huc ε
    have hcont : Continuous (supConvolution K ε u) := by
      have h1 := (hsc.continuousOn isOpen_univ).sub
        (g := fun x ↦ ε⁻¹ / 2 * ‖x‖ ^ 2) (by fun_prop)
      refine (continuousOn_univ.1 h1).congr fun x ↦ ?_
      simp only [Pi.sub_apply, add_sub_cancel_right]
    refine le_secondDifference_of_ae_tendsto volume (U := B) isOpen_ball (convex_ball _ _)
      hcont.continuousOn (M := ε⁻¹) (fun y k _ _ ↦ neg_le_secondDifference_of_semiconvex hsc y k)
      ?_ hxh hxh'
    filter_upwards [ae_exists_hasTaylorTwoAt_of_semiconvex volume hsc] with y hy hyB
    obtain ⟨L, Q, hT⟩ := hy
    refine ⟨Q h h, ?_, hT.tendsto_secondDifference h⟩
    obtain ⟨y', hy'K, hy'⟩ := exists_supConvolution_eq hKc hKne huc ε y
    have hnear : ‖y - y'‖ < δ / 4 := by
      have h1 := norm_sub_sq_le_of_supConvolution_eq hKc huc hε (hBK hyB) hy'
      have h2 := abs_le.1 (hu1 y' (hKB hy'K))
      have h3 := abs_le.1 (hu1 y (hKB (hBK hyB)))
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) (h1.trans_lt (lt_of_le_of_lt ?_ hεδ))
      nlinarith
    have hy'n : K ∈ 𝓝 y' := by
      refine closedBall_mem_nhds_of_mem ?_
      rw [hB, mem_ball_zero_iff] at hyB
      rw [mem_ball_zero_iff]
      linarith [norm_le_norm_add_norm_sub y y']
    have hFQ : 0 ≤ F (symmMatrix Q) :=
      hu.sub.le_of_supConvolution hF hlL hKc hKB hy'n hy' hT
    have hQ : ∀ a, Q a a ≤ 2 * C * ‖a‖ ^ 2 := fun a ↦ by
      refine le_of_tendsto (hT.tendsto_secondDifference a)
        (eventually_mem_nhdsWithin.mono fun t (ht : t ≠ 0) ↦ ?_)
      have h1 := secondDifference_supConvolution_le hKc hKconv hKne huc hC.le hCε hupK y (t • a)
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
      rw [div_le_iff₀ (by positivity)]
      linarith
    refine neg_le_apply_self_of_le_pucciPlus hl hlL (by positivity) hQ ?_ h
    have h1 := hF.sub_le_pucciPlus (isSymm_symmMatrix Q) isSymm_zero
    rw [sub_zero] at h1
    linarith [le_abs_self (F 0)]
  obtain ⟨hxn, hhn⟩ := hmid (mem_ball_zero_iff.1 hxh).le (mem_ball_zero_iff.1 hxh').le
  have hxK : x ∈ K := mem_closedBall_zero_iff.2 (by linarith)
  have hC'0 : 0 < C' := by positivity
  rw [abs_le]
  constructor
  · -- let `ε → 0`
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hclose : ∀ y ∈ K, ∃ σ > 0, ∀ ε, 0 < ε → 4 * ε < σ →
        supConvolution K ε u y ≤ u y + η / 2 := by
      intro y hy
      obtain ⟨σ, hσ, h1⟩ := Metric.continuousOn_iff.1 huc y hy (η / 2) (by positivity)
      refine ⟨σ ^ 2, by positivity, fun ε hε hεσ ↦ ?_⟩
      obtain ⟨y', hy'K, hy'⟩ := exists_supConvolution_eq hKc hKne huc ε y
      have h2 := norm_sub_sq_le_of_supConvolution_eq hKc huc hε hy hy'
      have h3 := abs_le.1 (hu1 y' (hKB hy'K))
      have h4 := abs_le.1 (hu1 y (hKB hy))
      have h5 : ‖y - y'‖ < σ := by
        refine lt_of_pow_lt_pow_left₀ 2 hσ.le (h2.trans_lt (lt_of_le_of_lt ?_ hεσ))
        nlinarith
      have h6 := h1 y' hy'K (by rwa [dist_eq_norm, norm_sub_rev])
      rw [Real.dist_eq] at h6
      have h7 : 0 ≤ ‖y - y'‖ ^ 2 / (2 * ε) := by positivity
      rw [hy']
      linarith [le_abs_self (u y' - u y)]
    obtain ⟨σ₁, hσ₁, h1⟩ := hclose _ (hBK hxh)
    obtain ⟨σ₂, hσ₂, h2⟩ := hclose _ (hBK hxh')
    obtain ⟨ε, hε, hεlt⟩ := exists_between
      (show 0 < min (min (σ₁ / 4) (σ₂ / 4)) (min ((δ / 4) ^ 2 / 4) (2 * C)⁻¹) by positivity)
    simp only [lt_min_iff] at hεlt
    have h3 := hlow ε hε (by
      rw [le_inv_comm₀ (by positivity) hε]
      exact hεlt.2.2.le) (by linarith)
    have h4 := h1 ε hε (by linarith)
    have h5 := h2 ε hε (by linarith)
    have h6 := self_le_supConvolution hKc huc ε hxK
    have h7 : 0 ≤ C * ‖h‖ ^ 2 := by positivity
    rw [secondDifference] at h3 ⊢
    linarith
  · have h1 := hupK x h (hBK hxh) (hBK hxh')
    have h2 : 0 ≤ C' * ‖h‖ ^ 2 := by positivity
    linarith

end EllipticRegularity
