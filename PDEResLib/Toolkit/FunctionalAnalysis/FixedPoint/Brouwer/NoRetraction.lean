import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# No `C¹` retraction of the closed unit ball onto its boundary

This is step 1 of Evans' proof of Brouwer's fixed point theorem
(`pde_latex/PDE/Methods/FixedPoint/BrouwerFixedPoint.tex`, Evans §8.1.4(c)).

Evans uses the fact that the determinant is a null Lagrangian. Here we use an equivalent
argument that only needs the change of variables formula already in Mathlib.

Suppose `r` is `C¹` near the closed unit ball `B̄`, with `‖r‖ = 1` on the open ball `B` and
`r = id` on the sphere. Put `w = r - id` and `g_t = id + t • w`, so that `g_1 = r` and
`Dg_t = 1 + t • Dw`. Write `F t = ∫_B det (1 + t • Dw x) dx`.

* For each fixed `x`, the map `t ↦ det (1 + t • Dw x)` is a real polynomial of degree at most
  `n` (`exists_polynomial_det_one_add_smul`). Lagrange interpolation therefore writes `F 1` as a
  fixed linear combination of `F` at `n + 1` small nodes, with weights summing to one.
* For small `t > 0`, the map `g_t` is injective on `B̄` and has positive Jacobian. It maps `B`
  into itself, and its image is open and relatively closed in the connected set `B`, so
  `g_t '' B = B`. The change of variables formula then gives `F t = |B|`.
* Hence `F 1 = |B| > 0`. On the other hand `‖r‖² ≡ 1` on `B`, so `⟪r x, Dr x h⟫ = 0` for every
  `h`. Thus `Dr x` is not surjective, `det Dr ≡ 0` on `B`, and `F 1 = 0`. Contradiction.
-/

open MeasureTheory Metric Set Filter Topology Polynomial

noncomputable section

namespace FixedPoint.Brouwer

variable {n : ℕ}

/-- `t ↦ det (1 + t • A)` is a polynomial in `t` of degree at most `n`. -/
theorem exists_polynomial_det_one_add_smul
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ t : ℝ, p.eval t = (1 + t • A).det := by
  classical
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let M := LinearMap.toMatrix b b (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)
  refine ⟨Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin n) (Fin n) ℝ).map C), ?_, ?_⟩
  · simpa using natDegree_det_X_add_C_le M 1
  · intro t
    rw [← coe_evalRingHom, RingHom.map_det, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [M, LinearMap.toMatrix_apply, h, eq_comm] <;> ring

/-- Lagrange interpolation at `n + 1` distinct nodes: evaluation at `1` of a polynomial of degree
at most `n` is a fixed linear combination of its values at the nodes. -/
theorem exists_eval_one_eq_sum {v : Fin (n + 1) → ℝ} (hv : Function.Injective v) :
    ∃ c : Fin (n + 1) → ℝ, ∀ p : ℝ[X], p.natDegree ≤ n →
      p.eval 1 = ∑ i, c i * p.eval (v i) := by
  classical
  refine ⟨fun i ↦ (Lagrange.basis Finset.univ v i).eval 1, fun p hp ↦ ?_⟩
  have hdeg : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  conv_lhs => rw [Lagrange.eq_interpolate (hv.injOn) hdeg]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  simp [mul_comm]

/-- Determinants close to the identity are positive. -/
theorem exists_det_pos_of_near_one :
    ∃ δ > 0, ∀ B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      ‖B - 1‖ < δ → 0 < B.det := by
  have hc := (ContinuousLinearMap.continuous_det (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin n))).continuousAt (x := 1)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc (1 / 2) (by norm_num)
  refine ⟨δ, hδ, fun B hB ↦ ?_⟩
  have := h (by simpa [dist_eq_norm] using hB)
  have h1 : ContinuousLinearMap.det (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] _) = 1 := by
    simp [ContinuousLinearMap.det]
  rw [dist_eq_norm, h1, Real.norm_eq_abs] at this
  linarith [neg_abs_le (B.det - 1)]

/-- If `‖r‖ = 1` near `x` and `D` is the derivative of `r` at `x`, then `det D = 0`. -/
theorem det_eq_zero_of_norm_eq_one {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hD : HasFDerivAt r D x) (hr : ∀ᶠ y in 𝓝 x, ‖r y‖ = 1) : D.det = 0 := by
  by_contra hdet
  have h0 : HasFDerivAt (‖r ·‖ ^ 2) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (hr.mono fun y hy ↦ by simp [hy])
  have hzero := hD.norm_sq.unique h0
  have hunit : IsUnit (D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
    rw [LinearMap.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hdet
  obtain ⟨h, hh⟩ := ((Module.End.isUnit_iff _).mp hunit).2 (r x)
  have hx : ‖r x‖ = 1 := hr.self_of_nhds
  have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L h) hzero
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    zero_apply] at this
  change (2 : ℕ) • inner ℝ (r x) (D h) = 0 at this
  rw [show D h = r x from hh, real_inner_self_eq_norm_sq, hx] at this
  norm_num at this

/-- A map `x ↦ x + t • w x` that fixes the unit sphere, maps the open unit ball `B` into itself,
and is a perturbation of the identity (`w` is `L`-Lipschitz on the closed ball, `t * L < 1`), is a
bijection of `B`. -/
private theorem injOn_and_image_ball_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {w : E → E} {L : NNReal} (hw : LipschitzOnWith L w (closedBall 0 1))
    (hw0 : ∀ x ∈ sphere 0 1, w x = 0) {t : ℝ} (htL : ‖t‖₊ * L < 1)
    (hmaps : MapsTo (fun x ↦ x + t • w x) (ball 0 1) (ball 0 1)) :
    InjOn (fun x ↦ x + t • w x) (ball 0 1) ∧ (fun x ↦ x + t • w x) '' ball 0 1 = ball 0 1 := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  set g : E → E := fun x ↦ x + t • w x
  have happ : ApproximatesLinearOn g
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) (ball 0 1) (‖t‖₊ * L) := by
    rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith]
    convert (lipschitzWith_smul t).comp_lipschitzOnWith (hw.mono ball_subset_closedBall) using 1
    ext1 x
    simp [g]
  have hc : Subsingleton E ∨
      ‖t‖₊ * L < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    refine (subsingleton_or_nontrivial E).imp id fun h ↦ htL.trans_eq ?_
    have := nontrivial_iff_nontrivialTopology.1 h
    simp
  have hcompact : IsCompact (g '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (continuousOn_id.add (hw.continuousOn.const_smul t))
  have h0 : g 0 ∈ g '' ball 0 1 := mem_image_of_mem g (mem_ball_self one_pos)
  refine ⟨happ.injOn hc, hmaps.image_subset.antisymm <|
    (convex_ball _ _).isPreconnected.subset_left_of_subset_union
      (happ.toOpenPartialHomeomorph g _ hc isOpen_ball).open_target hcompact.isClosed.isOpen_compl
      (disjoint_compl_right_iff_subset.2 (image_mono ball_subset_closedBall)) (fun y hy ↦ ?_)
      ⟨g 0, hmaps (mem_ball_self one_pos), h0⟩⟩
  refine or_iff_not_imp_right.2 fun hyc ↦ ?_
  obtain ⟨x, hx, rfl⟩ := not_not.1 hyc
  refine ⟨x, ?_, rfl⟩
  rw [← ball_union_sphere] at hx
  refine hx.resolve_right fun hxs ↦ sphere_disjoint_ball.ne_of_mem hxs hy ?_
  simp [g, hw0 x hxs]

/-- **No `C¹` retraction.** There is no `C¹` map on a neighbourhood of the closed unit ball of
`ℝⁿ` that has norm one on the open ball and is the identity on the unit sphere. -/
theorem no_C1_retraction {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hBU : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ U)
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hr : ContDiffOn ℝ 1 r U)
    (hnorm : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖r x‖ = 1)
    (hfix : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, r x = x) : False := by
  set w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ r x - x with hwdef
  have hw : ContDiffOn ℝ 1 w U := hr.sub contDiffOn_id
  have hDw : ∀ x ∈ U, HasFDerivAt w (fderiv ℝ w x) x := fun x hx ↦
    ((hw.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hDwc : ContinuousOn (fderiv ℝ w) (closedBall 0 1) :=
    (hw.continuousOn_fderiv_of_isOpen hU le_rfl).mono hBU
  have hderiv : ∀ t : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      HasFDerivAt (fun x ↦ x + t • w x) (1 + t • fderiv ℝ w x) x := fun t x hx ↦
    (hasFDerivAt_id x).add ((hDw x (hBU (ball_subset_closedBall hx))).const_smul t)
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hDwc
  have hlip : LipschitzOnWith C.toNNReal w (closedBall 0 1) :=
    (convex_closedBall _ _).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hDw x (hBU hx)).differentiableAt)
      fun x hx ↦ NNReal.le_toNNReal_of_coe_le (hC x hx)
  set F : ℝ → ℝ := fun t ↦ ∫ x in ball 0 1, (1 + t • fderiv ℝ w x).det with hFdef
  -- Step 1: `F t = |B|` for small `t > 0`
  obtain ⟨δ, hδ, hdet⟩ := exists_det_pos_of_near_one (n := n)
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      F t = volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    have hlim : Tendsto (fun t : ℝ ↦ ‖t‖ * C.toNNReal) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    filter_upwards [hlim.eventually_lt_const one_pos, hlim.eventually_lt_const hδ,
      Ioo_mem_nhdsGT one_pos] with t ht1 htδ ht
    have hmaps : MapsTo (fun x ↦ x + t • w x) (ball 0 1) (ball 0 1) := fun x hx ↦ by
      have hle : ‖(1 - t) • x + t • r x‖ ≤ (1 - t) * ‖x‖ + t * 1 := by
        simpa [norm_smul, abs_of_pos ht.1, abs_of_pos (sub_pos.2 ht.2), hnorm x hx] using
          norm_add_le ((1 - t) • x) (t • r x)
      rw [mem_ball_zero_iff] at hx ⊢
      change ‖x + t • w x‖ < 1
      rw [show x + t • w x = (1 - t) • x + t • r x by simp only [hwdef]; module]
      nlinarith [ht.2]
    obtain ⟨hinj, himage⟩ := injOn_and_image_ball_eq hlip
      (fun x hx ↦ by simp [hwdef, hfix x hx]) (by exact_mod_cast ht1) hmaps
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
      (fun x hx ↦ (hderiv t x hx).hasFDerivWithinAt) hinj fun _ ↦ (1 : ℝ)
    rw [himage, setIntegral_const, smul_eq_mul, mul_one] at hcov
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    have hpos : 0 < (1 + t • fderiv ℝ w x).det := hdet _ <| by
      rw [add_sub_cancel_left, norm_smul]
      exact (mul_le_mul_of_nonneg_left ((hC x (ball_subset_closedBall hx)).trans
        (Real.le_coe_toNNReal C)) (norm_nonneg t)).trans_lt htδ
    simp [abs_of_pos hpos]
  -- Step 2: `F 1 = 0`
  have hone : F 1 = 0 := setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
    det_eq_zero_of_norm_eq_one (r := r) (by simpa [hwdef] using hderiv 1 x hx)
      (eventually_of_mem (isOpen_ball.mem_nhds hx) hnorm)
  -- Step 3: polynomial interpolation gives `F 1 = |B|`
  obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hsmall
  let v := (Ioo_infinite (mem_Ioi.1 ht₀)).natEmbedding
  obtain ⟨c, hc⟩ := exists_eval_one_eq_sum (v := fun i : Fin (n + 1) ↦ (v i : ℝ))
    (Subtype.val_injective.comp (v.injective.comp Fin.val_injective))
  have hint : ∀ t : ℝ, IntegrableOn (fun x ↦ (1 + t • fderiv ℝ w x).det) (ball 0 1) := fun t ↦
    ((ContinuousLinearMap.continuous_det.comp_continuousOn
      (continuousOn_const.add (hDwc.const_smul t))).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hF1 : F 1 = ∑ i, c i * F (v i) := by
    simp_rw [hFdef, ← integral_const_mul]
    rw [← integral_finsetSum _ fun (i : Fin (n + 1)) _ ↦ (hint (v i)).const_mul (c i)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    obtain ⟨p, hp, hpe⟩ := exists_polynomial_det_one_add_smul (fderiv ℝ w x)
    simpa only [hpe] using hc p hp
  rw [hone, Finset.sum_congr rfl fun i _ ↦ congrArg (c i * ·) (hsub (v i).2), ← Finset.sum_mul,
    show ∑ i, c i = 1 by simpa using (hc 1 (by simp)).symm, one_mul] at hF1
  exact (ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne).ne hF1

end FixedPoint.Brouwer
