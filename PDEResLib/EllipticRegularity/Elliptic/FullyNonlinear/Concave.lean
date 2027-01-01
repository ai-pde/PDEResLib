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

* `IsViscositySub.isPucciSub_of_elliptic`: subsolutions satisfy the Pucci inequality.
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
  simpa only [one_pow, mul_one, one_smul, zero_add, mul_sub, preimage_id'] using
    IsViscositySub.comp_affine hu 0 hc one_pos

/-- A viscosity subsolution satisfies the Pucci inequality with the right-hand side `−G(0, x)`. -/
theorem IsViscositySub.isPucciSub_of_elliptic {G : Matrix (Fin d) (Fin d) ℝ → E → ℝ} {Ω : Set E}
    {u : E → ℝ} (hu : IsViscositySub G Ω u)
    (hG : ∀ x ∈ Ω, IsUniformlyElliptic lam Lam fun M ↦ G M x) :
    IsPucciSub lam Lam (fun x ↦ -G 0 x) Ω u := by
  refine ⟨hu.1, fun x hx φ hφ he hle ↦ ?_⟩
  have h1 := hu.2 x hx φ hφ he hle
  dsimp only
  rw [hessian_eq_symmMatrix hφ] at h1 ⊢
  have h2 := (hG x hx).sub_le_pucciPlus (isSymm_symmMatrix (fderiv ℝ (fderiv ℝ φ) x)) isSymm_zero
  rw [sub_zero] at h2
  linarith

/-- A viscosity subsolution of `F(D²u) = f` is a subsolution for the operator `𝓜⁺`. -/
theorem IsViscositySub.isPucciSub (hF : IsUniformlyElliptic lam Lam F)
    (hu : IsViscositySub (fun M x ↦ F M - f x) Ω u) :
    IsPucciSub lam Lam (fun x ↦ f x - F 0) Ω u := by
  simpa only [neg_sub] using hu.isPucciSub_of_elliptic fun x _ ↦ hF.sub_const (f x)

/-- **The average of two viscosity subsolutions** of a concave equation is a subsolution. -/
theorem IsViscositySub.half_add (hF : IsUniformlyElliptic lam Lam F)
    (hconc : ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hu : IsViscositySub (fun M x ↦ F M - f x) Ω u)
    (hv : IsViscositySub (fun M x ↦ F M - g x) Ω v) :
    IsViscositySub (fun M x ↦ F M - (1 / 2 * f x + 1 / 2 * g x)) Ω
      fun x ↦ 1 / 2 * u x + 1 / 2 * v x := by
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have hu' := hu.const_mul h2
  have hv' := hv.const_mul h2
  refine ⟨hu'.1.add hv'.1, fun x₀ hx₀ φ hφ he hle ↦ sub_nonneg.2
    (le_of_forall_pos_le_add_const_mul (C := 2 + 4 * (Lam * d)) fun η hη ↦ ?_)⟩
  obtain ⟨Q₁, Q₂, h₁, h₂, hQ⟩ := hu'.exists_forms_of_add_le (f := fun x ↦ 1 / 2 * f x)
    (g := fun x ↦ 1 / 2 * g x) (hF.mul_comp_smul h2) (hF.mul_comp_smul h2) hlL hΩ
    (continuousOn_const.mul hf) (continuousOn_const.mul hg) hv' hx₀ hφ he hle hη
  have h3 := hconc.2 (x := (1 / 2 : ℝ)⁻¹ • symmMatrix Q₁) ((isSymm_symmMatrix Q₁).smul _)
    (y := (1 / 2 : ℝ)⁻¹ • symmMatrix Q₂) ((isSymm_symmMatrix Q₂).smul _) h2.le h2.le (by norm_num)
  rw [smul_inv_smul₀ h2.ne', smul_inv_smul₀ h2.ne', smul_eq_mul, smul_eq_mul,
    ← symmMatrix_add] at h3
  have h4 := hF.symmMatrix_le hl hlL (by positivity : 0 ≤ 4 * η) (Q := Q₁ + Q₂) hQ
  rw [hessian_eq_symmMatrix hφ]
  linarith

/-- **Second differences of a solution of a concave equation** are subsolutions for `𝓜⁺`. -/
theorem IsViscositySolution.isPucciSub_secondDifference (hF : IsUniformlyElliptic lam Lam F)
    (hconc : ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F) (hl : 0 < lam)
    (hlL : lam ≤ Lam) {z h : E} {r R : ℝ} (hu : IsViscositySolution F (fun _ ↦ 0) (ball z R) u)
    (hh : r + ‖h‖ ≤ R) : IsPucciSub lam Lam (fun _ ↦ 0) (ball z r) (secondDifference u h) := by
  have hmaps : ∀ k : E, ‖k‖ = ‖h‖ → ball z r ⊆ (· + k) ⁻¹' ball z R := fun k hk x hx ↦ by
    rw [mem_preimage, mem_ball_iff_norm, add_sub_right_comm]
    linarith [norm_add_le (x - z) k, mem_ball_iff_norm.1 hx]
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
  obtain ⟨m, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hP
  rw [trace_sum, Finset.sum_mul, sum_mulVec, dotProduct_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := real_inner_mul_inner_self_le a (WithLp.toLp 2 (v i))
  rw [real_inner_self_eq_norm_sq a] at h1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
  rw [vecMulVec_mulVec, trace_vecMulVec, star_trivial, op_smul_eq_smul, dotProduct_smul,
    smul_eq_mul, dotProduct_comm a.ofLp]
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
  have h1 := (pucciPlus_le_of_posSemidef hlL hP).2
  have h2 := (isUniformlyElliptic_pucciPlus hl.le hlL).add_smul_one_le hlL
    (isSymm_symmMatrix (-Q + K • J)).neg hK
  have h3 : -symmMatrix (-Q + K • J) + K • 1 = symmMatrix Q := by
    rw [symmMatrix_add_smul hJ, symmMatrix_neg]
    abel
  rw [h3] at h2
  rw [pucciMinus_eq_neg_pucciPlus] at h1
  have h4 : (symmMatrix (-Q + K • J)).trace ≤ (Lam * d * K + A) / lam := by
    rw [le_div_iff₀ hl]
    linarith
  have h5 := dotProduct_mulVec_le_trace_mul hP a
  rw [dotProduct_symmMatrix_mulVec, WithLp.toLp_ofLp, hPa] at h5
  have h6 : (symmMatrix (-Q + K • J)).trace * ‖a‖ ^ 2 ≤
      (Lam * d * K + A) / lam * ‖a‖ ^ 2 := by gcongr
  have h7 : 0 ≤ K * ‖a‖ ^ 2 := by positivity
  linarith

/-- The negative of a solution of `F(D²u) = 0` with `|F(0)| ≤ 1` is a supersolution for the minimal
Pucci operator. -/
private theorem IsViscositySolution.isPucciSuper_neg (hF : IsUniformlyElliptic lam Lam F)
    (hF0 : |F 0| ≤ 1) (hu : IsViscositySolution F (fun _ ↦ 0) Ω u) :
    IsPucciSuper lam Lam (fun _ ↦ 1) Ω fun y ↦ -u y := by
  have h1 := hu.sub.isPucciSub hF
  refine isPucciSuper_neg_iff.2 ⟨by simpa using h1.1, fun y hy φ hφ he hle ↦ ?_⟩
  have h2 := h1.2 y hy φ hφ (by simpa using he) (by simpa using hle)
  dsimp only at h2 ⊢
  linarith [le_abs_self (F 0)]

/-- At the points of a ball where the normalized second difference of `u` is larger than `t`, the
function `-u` is not touched from below by a paraboloid of opening `t`. -/
private theorem setOf_lt_secondDifference_subset {δ t : ℝ} {h : E} (h0 : h ≠ 0)
    (hh : δ + ‖h‖ ≤ 1) :
    {y | y ∈ ball (0 : E) δ ∧ t < (‖h‖ ^ 2)⁻¹ * secondDifference u h y} ⊆
      ball 0 δ \ paraboloidContact (ball 0 1) (fun y ↦ -u y) t := by
  rintro y ⟨hy, hyt⟩
  refine ⟨hy, fun hc ↦ ?_⟩
  rw [mem_ball_zero_iff] at hy
  have h1 := neg_mul_sq_le_of_mem_paraboloidContact hc (h := h)
    (mem_ball_zero_iff.2 (by linarith [norm_add_le y h]))
    (mem_ball_zero_iff.2 (by linarith [norm_sub_le y h]))
  have hn := norm_pos_iff.2 h0
  rw [secondDifference, lt_inv_mul_iff₀ (by positivity)] at hyt
  linarith

/-- If the sets `{w > t}` have measure at most `C t^{−ε} |B|` in a ball `B`, then the average of
`(w⁺)^{ε/2}` over `B` is bounded by a constant which depends only on `C` and `ε`. -/
theorem exists_setLAverage_max_rpow_le {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (w : E → ℝ) (z : E) (r : ℝ), ContinuousOn w (ball z r) →
      (∀ t, 0 < t → volume {y | y ∈ ball z r ∧ t < w y} ≤
        ENNReal.ofReal (C * t ^ (-ε)) * volume (ball z r)) →
      ⨍⁻ y in ball z r, ENNReal.ofReal (max (w y) 0 ^ (ε / 2)) ∂volume ≤ ENNReal.ofReal C' := by
  classical
  obtain ⟨C', hC', h⟩ := setLIntegral_rpow_le_of_measure_gt_le (X := E) (μ := volume) hε hC
  refine ⟨C', hC', fun w z r hw hdist ↦ ?_⟩
  set U : E → ℝ := (ball z r).piecewise (fun y ↦ max (w y) 0) 0 with hU
  have hUB (y : E) (hy : y ∈ ball z r) : U y = max (w y) 0 := Set.piecewise_eq_of_mem _ _ _ hy
  rw [setLAverage_eq, setLIntegral_congr_fun measurableSet_ball fun y hy ↦ by rw [← hUB y hy]]
  refine ENNReal.div_le_of_le_mul (h (ball z r) U measurableSet_ball
    ((hw.sup continuousOn_const).measurable_piecewise continuousOn_const measurableSet_ball)
    (fun y hy ↦ hUB y hy ▸ le_max_right _ _) fun t ht ↦ (measure_mono ?_).trans (hdist t ht))
  rintro y ⟨hy, hyt⟩
  rw [hUB y hy, lt_max_iff] at hyt
  exact ⟨hy, hyt.resolve_right ht.not_gt⟩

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
  obtain ⟨δ₀, ε, C₀, hδ₀, hδ₀1, hε, hC₀, hdecay⟩ :=
    exists_measure_sdiff_paraboloidContact_le hd hl hlL
  obtain ⟨C₁, hC₁, hlm⟩ := localMax_isPucciSub_ball hd hl hlL (p := ε / 2) (by positivity)
  set B := ball (0 : EuclideanSpace ℝ (Fin d)) δ₀ with hB
  set V := (volume B).toReal with hV
  have hBtop : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ hδ₀).ne' hBtop
  obtain ⟨C₂, hC₂, hlayer⟩ := exists_setLAverage_max_rpow_le (d := d) hε (C := C₀ / V)
    (by positivity)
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
  have hneg := hu.isPucciSuper_neg hF hF0
  set w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (‖h‖ ^ 2)⁻¹ * secondDifference u h y + 0 with hw
  have hwsub : IsPucciSub lam Lam (fun _ ↦ (‖h‖ ^ 2)⁻¹ * 0) B w :=
    (hu.isPucciSub_secondDifference hF hconc hl hlL (by linarith)).affine hl hlL
      (by positivity) 0
  have h2 := hlayer w 0 δ₀ hwsub.1 fun t ht ↦ by
    simp only [hw, add_zero]
    refine (measure_mono (setOf_lt_secondDifference_subset h0 (by linarith))).trans
      ((hdecay _ hneg (fun y hy ↦ (abs_neg _).trans_le (hu1 y hy)) t ht).trans_eq ?_)
    rw [← hB, ← ENNReal.ofReal_toReal hBtop, ← ENNReal.ofReal_mul (by positivity), ← hV]
    congr 1
    field_simp
  have h1 := hlm w _ 0 δ₀ hδ₀ hwsub continuousOn_const x
    (ball_subset_ball (by linarith) hx)
  rw [mul_zero, eLpNorm_fun_zero, mul_zero, add_zero] at h1
  have h3 : ENNReal.ofReal (w x) ≤ ENNReal.ofReal (C₁ * C₂ ^ (1 / (ε / 2))) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul hC₁.le, ← ENNReal.ofReal_rpow_of_nonneg hC₂.le (by positivity)]
    gcongr
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  simp only [hw, add_zero] at h4
  rw [inv_mul_le_iff₀ (by positivity)] at h4
  linarith

/-- If `|u| ≤ 1` on `K` and `4ε < σ²`, then the supremum in the sup-convolution at `x ∈ K` is only
attained at points with a distance less than `σ` from `x`. -/
private theorem norm_sub_lt_of_supConvolution_eq {K : Set E} (hK : IsCompact K)
    (hu : ContinuousOn u K) (hu1 : ∀ x ∈ K, |u x| ≤ 1) {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    (hεσ : 4 * ε < σ ^ 2) {x y : E} (hx : x ∈ K) (hy : y ∈ K)
    (h : supConvolution K ε u x = u y - ‖x - y‖ ^ 2 / (2 * ε)) : ‖x - y‖ < σ := by
  have h1 := norm_sub_sq_le_of_supConvolution_eq hK hu hε hx h
  refine lt_of_pow_lt_pow_left₀ 2 hσ.le ((h1.trans ?_).trans_lt hεσ)
  nlinarith [(abs_le.1 (hu1 y hy)).2, (abs_le.1 (hu1 x hx)).1]

/-- If `‖y + k‖` and `‖y - k‖` are at most `r`, then so are `‖y‖` and `‖k‖`. -/
private theorem norm_le_and_norm_le_of_add_sub {y k : E} {r : ℝ} (h1 : ‖y + k‖ ≤ r)
    (h2 : ‖y - k‖ ≤ r) : ‖y‖ ≤ r ∧ ‖k‖ ≤ r := by
  have h3 := norm_add_le (y + k) (y - k)
  have h4 := norm_sub_le (y + k) (y - k)
  rw [show y + k + (y - k) = (2 : ℝ) • y by module, norm_smul, Real.norm_ofNat] at h3
  rw [show y + k - (y - k) = (2 : ℝ) • k by module, norm_smul, Real.norm_ofNat] at h4
  exact ⟨by linarith, by linarith⟩

/-- **The lower bound for the second differences of sup-convolutions.** If the second differences
of a subsolution of `F(D²u) = 0` with `|u| ≤ 1` and `|F(0)| ≤ 1` are at most `C|k|²` in a ball,
then the second differences of its sup-convolutions with a small parameter are bounded below in a
smaller ball: the equation holds at almost every point. -/
private theorem neg_le_secondDifference_supConvolution (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hF : IsUniformlyElliptic lam Lam F) (hF0 : |F 0| ≤ 1) {δ C : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1 / 2) (hC : 0 < C) (hu : IsViscositySub (fun M _ ↦ F M - 0) (ball 0 1) u)
    (hu1 : ∀ x ∈ ball (0 : E) 1, |u x| ≤ 1)
    (hupK : ∀ y k : E, y + k ∈ closedBall 0 (δ / 2) → y - k ∈ closedBall 0 (δ / 2) →
      secondDifference u k y ≤ C * ‖k‖ ^ 2) {ε : ℝ} (hε : 0 < ε) (hCε : 2 * C ≤ ε⁻¹)
    (hεδ : 4 * ε < (δ / 4) ^ 2) {x h : E} (hxh : x + h ∈ ball 0 (δ / 4))
    (hxh' : x - h ∈ ball 0 (δ / 4)) :
    -((Lam * d * (2 * C) + 1) / lam * ‖h‖ ^ 2) ≤
      secondDifference (supConvolution (closedBall 0 (δ / 2)) ε u) h x := by
  have hKc := isCompact_closedBall (0 : E) (δ / 2)
  have hKne : (closedBall (0 : E) (δ / 2)).Nonempty := nonempty_closedBall.2 (by positivity)
  have hKB : closedBall (0 : E) (δ / 2) ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
  have huc := hu.1.mono hKB
  have hsc := convexOn_supConvolution_add hKc hKne huc ε
  have hcont : Continuous (supConvolution (closedBall 0 (δ / 2)) ε u) := by
    have h1 := (hsc.continuousOn isOpen_univ).sub (g := fun x ↦ ε⁻¹ / 2 * ‖x‖ ^ 2) (by fun_prop)
    exact (continuousOn_univ.1 h1).congr fun x ↦ by simp only [Pi.sub_apply, add_sub_cancel_right]
  refine le_secondDifference_of_ae_tendsto volume (U := ball 0 (δ / 4)) isOpen_ball
    (convex_ball _ _) hcont.continuousOn (M := ε⁻¹)
    (fun y k _ _ ↦ neg_le_secondDifference_of_semiconvex hsc y k) ?_ hxh hxh'
  filter_upwards [ae_exists_hasTaylorTwoAt_of_semiconvex volume hsc] with y ⟨L, Q, hT⟩ hyB
  refine ⟨Q h h, ?_, hT.tendsto_secondDifference h⟩
  obtain ⟨y', hy'K, hy'⟩ := exists_supConvolution_eq hKc hKne huc ε y
  have hyn := mem_ball_zero_iff.1 hyB
  have hnear : ‖y - y'‖ < δ / 4 := norm_sub_lt_of_supConvolution_eq hKc huc
    (fun z hz ↦ hu1 z (hKB hz)) hε (by positivity) hεδ
    (mem_closedBall_zero_iff.2 (by linarith)) hy'K hy'
  have hy'n : closedBall (0 : E) (δ / 2) ∈ 𝓝 y' := closedBall_mem_nhds_of_mem (by
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub y y'])
  have hFQ : 0 ≤ F (symmMatrix Q) := hu.le_of_supConvolution hF hlL hKc hKB hy'n hy' hT
  have hQ : ∀ a, Q a a ≤ 2 * C * ‖a‖ ^ 2 := fun a ↦ by
    refine le_of_tendsto (hT.tendsto_secondDifference a)
      (eventually_mem_nhdsWithin.mono fun t (ht : t ≠ 0) ↦ ?_)
    have h1 := secondDifference_supConvolution_le hKc (convex_closedBall _ _) hKne huc hC.le hCε
      hupK y (t • a)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine neg_le_apply_self_of_le_pucciPlus hl hlL (by positivity) hQ ?_ h
  have h1 := hF.sub_le_pucciPlus (isSymm_symmMatrix Q) isSymm_zero
  rw [sub_zero] at h1
  linarith [le_abs_self (F 0)]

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
  have hL : 0 < Lam := hl.trans_le hlL
  refine ⟨δ / 4, C + (Lam * d * (2 * C) + 1) / lam, by positivity, by linarith, by positivity,
    fun F u hF hconc hF0 hu hu1 x h hxh hxh' ↦ ?_⟩
  have hKc := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (δ / 2)
  have hKB : closedBall (0 : EuclideanSpace ℝ (Fin d)) (δ / 2) ⊆ ball 0 1 :=
    closedBall_subset_ball (by linarith)
  have huc := hu.sub.1.mono hKB
  have hBK : ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 4) ⊆ closedBall 0 (δ / 2) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hupK : ∀ y k : EuclideanSpace ℝ (Fin d), y + k ∈ closedBall 0 (δ / 2) →
      y - k ∈ closedBall 0 (δ / 2) → secondDifference u k y ≤ C * ‖k‖ ^ 2 := fun y k h1 h2 ↦ by
    obtain ⟨h3, h4⟩ := norm_le_and_norm_le_of_add_sub (mem_closedBall_zero_iff.1 h1)
      (mem_closedBall_zero_iff.1 h2)
    exact hupper F u hF hconc hF0 hu hu1 y (mem_ball_zero_iff.2 (by linarith)) k (by linarith)
  have hxK : x ∈ closedBall 0 (δ / 2) := mem_closedBall_zero_iff.2 ((norm_le_and_norm_le_of_add_sub
    (mem_ball_zero_iff.1 hxh).le (mem_ball_zero_iff.1 hxh').le).1.trans (by linarith))
  have h7 : 0 ≤ C * ‖h‖ ^ 2 := by positivity
  rw [abs_le]
  constructor
  · -- let `ε → 0`
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨σ, hσ, hosc⟩ := Metric.uniformContinuousOn_iff.1
      (hKc.uniformContinuousOn_of_continuous huc) (η / 2) (by positivity)
    obtain ⟨ε, hε, hεlt⟩ := exists_between
      (show 0 < min (σ ^ 2 / 4) (min ((δ / 4) ^ 2 / 4) (2 * C)⁻¹) by positivity)
    simp only [lt_min_iff] at hεlt
    have h3 := neg_le_secondDifference_supConvolution hl hlL hF hF0 hδ hδ1 hC hu.sub hu1 hupK hε
      (by rw [le_inv_comm₀ (by positivity) hε]; exact hεlt.2.2.le) (by linarith) hxh hxh'
    have h4 (y) (hy : y ∈ closedBall 0 (δ / 2)) := supConvolution_le_add hKc huc hε hosc hy
      fun y' hy' ↦ norm_sub_lt_of_supConvolution_eq hKc huc (fun z hz ↦ hu1 z (hKB hz)) hε hσ
        (by linarith) hy hy'
    have h6 := self_le_supConvolution hKc huc ε hxK
    rw [secondDifference] at h3 ⊢
    linarith [h4 _ (hBK hxh), h4 _ (hBK hxh')]
  · have h1 := hupK x h (hBK hxh) (hBK hxh')
    have h2 : 0 ≤ (Lam * d * (2 * C) + 1) / lam * ‖h‖ ^ 2 := by positivity
    linarith

end EllipticRegularity
