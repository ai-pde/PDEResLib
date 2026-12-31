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

/-- For small positive `t`, the integral `F t` is the volume of the ball (step in the proof of
`no_C1_retraction`). -/
private theorem no_C1_retraction_hsmall {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfix : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, r x = x)
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hnorm : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖r x‖ = 1)
    (hBdef : B = ball (0 : EuclideanSpace ℝ (Fin n)) 1) {Bc : Set (EuclideanSpace ℝ (Fin n))}
    (hBc_def : Bc = closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hBU : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ U)
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hwdef : w = fun x ↦ r x - x)
    (hw : ContDiffOn ℝ 1 w U)
    {Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hDw_def : Dw = fderiv ℝ w) (hDw : ∀ x ∈ U, HasFDerivAt w (Dw x) x) (C : ℝ) {L : ℝ}
    (hL_def : L = max C 0 + 1) (hDwL : ∀ x ∈ Bc, ‖Dw x‖ ≤ L) {δ : ℝ} (hδ : δ > 0)
    (hdet : ∀ (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)), ‖B - 1‖ < δ → 0 <
    B.det) {F : ℝ → ℝ} (hFdef : F = fun t ↦ ∫ x in B, (1 + t • Dw x).det)
    (hint : ∀ t : ℝ, IntegrableOn (fun x ↦ (1 + t • Dw x).det) B) {t₀ : ℝ}
    (ht₀_def : t₀ = min (1 / 2) (min (1 / (2 * L)) (δ / (2 * L)))) :
    ∀ t, 0 < t → t < t₀ → F t = (volume B).toReal := by
  subst ht₀_def hFdef hL_def hDw_def hBc_def hBdef
  set B : Set (EuclideanSpace ℝ (Fin n)) := ball (0 : EuclideanSpace ℝ (Fin n)) 1 with hBdef
  set Bc : Set (EuclideanSpace ℝ (Fin n)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 with hBc_def
  set Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      fderiv ℝ w with hDw_def
  set L : ℝ := max C 0 + 1 with hL_def
  set F : ℝ → ℝ := fun t ↦ ∫ x in B, (1 + t • Dw x).det with hFdef
  set t₀ : ℝ := min (1 / 2) (min (1 / (2 * L)) (δ / (2 * L))) with ht₀_def
  intro t ht0 htt
  have ht1 : t < 1 := htt.trans_le ((min_le_left _ _).trans (by norm_num))
  have htL : t * L ≤ 1 / 2 := by
    have : t < 1 / (2 * L) := htt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith
  have htδ : t * L < δ := by
    have : t < δ / (2 * L) := htt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith
  set g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ x + t • w x
    with hgdef
  have hg' : ∀ x ∈ U, HasFDerivAt g (1 + t • Dw x) x := fun x hx ↦
    (hasFDerivAt_id x).add ((hDw x hx).const_smul t)
  have hsmallnorm : ∀ x ∈ Bc, ‖t • Dw x‖ ≤ t * L := fun x hx ↦ by
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    exact mul_le_mul_of_nonneg_left (hDwL x hx) ht0.le
  -- injectivity on the closed ball
  have hinj : InjOn g Bc := by
    intro x hx y hy hxy
    have hmv : ‖w x - w y‖ ≤ L * ‖x - y‖ :=
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (hDw z (hBU hz)).differentiableAt) hDwL hy hx
    have hxy' : x - y = t • (w y - w x) := by
      simp only [hgdef] at hxy
      calc x - y = (x + t • w x) - (y + t • w y) + (t • w y - t • w x) := by abel
        _ = t • (w y - w x) := by rw [hxy, smul_sub]; abel
    have : ‖x - y‖ ≤ 1 / 2 * ‖x - y‖ := by
      calc ‖x - y‖ = t * ‖w x - w y‖ := by
            rw [hxy', norm_smul, Real.norm_of_nonneg ht0.le, norm_sub_rev]
        _ ≤ t * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left hmv ht0.le
        _ = (t * L) * ‖x - y‖ := by ring
        _ ≤ 1 / 2 * ‖x - y‖ := mul_le_mul_of_nonneg_right htL (norm_nonneg _)
    have : ‖x - y‖ = 0 := by linarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  -- positivity of the Jacobian
  have hdetpos : ∀ x ∈ Bc, 0 < (1 + t • Dw x).det := fun x hx ↦
    hdet _ (by simpa using (hsmallnorm x hx).trans_lt htδ)
  -- the image of the open ball is open
  have hopen : IsOpen (g '' B) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    have hxU : x ∈ U := hBU (ball_subset_closedBall hx)
    have hlt : ‖-(t • Dw x)‖ < 1 := by
      rw [norm_neg]
      linarith [hsmallnorm x (ball_subset_closedBall hx)]
    let e := ContinuousLinearEquiv.unitsEquiv ℝ (EuclideanSpace ℝ (Fin n))
      (Units.oneSub (-(t • Dw x)) hlt)
    have he : (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = 1 + t • Dw x := by
      ext v
      simp [e, ContinuousLinearEquiv.unitsEquiv_apply, Units.oneSub]
    have hgc : ContDiffAt ℝ 1 g x :=
      contDiffAt_id.add ((hw.contDiffAt (hU.mem_nhds hxU)).const_smul t)
    have hstrict : HasStrictFDerivAt g (e : EuclideanSpace ℝ (Fin n) →L[ℝ] _) x := by
      rw [he]
      exact hgc.hasStrictFDerivAt (hg' x hxU) one_ne_zero
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact image_mem_map (isOpen_ball.mem_nhds hx)
  -- the image of the open ball lies in the open ball
  have hmaps : g '' B ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    have hrx := hnorm x hx
    rw [hBdef, mem_ball_zero_iff] at hx ⊢
    have : g x = (1 - t) • x + t • r x := by
      simp only [hgdef, hwdef, smul_sub, sub_smul, one_smul]
      abel
    rw [this]
    calc ‖(1 - t) • x + t • r x‖ ≤ ‖(1 - t) • x‖ + ‖t • r x‖ := norm_add_le _ _
      _ = (1 - t) * ‖x‖ + t * 1 := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg ht0.le, hrx]
      _ < 1 := by nlinarith
  -- `g` is the identity on the sphere
  have hgsphere : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g x = x := fun x hx ↦ by
    simp [hgdef, hwdef, hfix x hx]
  -- the image of the open ball is the whole open ball
  have hcompact : IsCompact (g '' Bc) := (isCompact_closedBall _ _).image_of_continuousOn
    (fun x hx ↦ (hg' x (hBU hx)).continuousAt.continuousWithinAt)
  have hcover : B ⊆ g '' B ∪ (g '' Bc)ᶜ := by
    intro y hy
    by_cases hyc : y ∈ g '' Bc
    · left
      obtain ⟨x, hx, rfl⟩ := hyc
      refine ⟨x, ?_, rfl⟩
      rcases (mem_closedBall_iff_norm.mp hx).lt_or_eq with h | h
      · exact mem_ball_iff_norm.mpr h
      · exfalso
        have hxs : x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := mem_sphere_iff_norm.mpr h
        rw [hgsphere x hxs, hBdef, mem_ball_iff_norm] at hy
        exact (lt_irrefl _ (h ▸ hy))
    · exact Or.inr hyc
  have hdisj : Disjoint (g '' B) (g '' Bc)ᶜ :=
    disjoint_compl_right_iff_subset.mpr (image_mono ball_subset_closedBall)
  have hne : (B ∩ g '' B).Nonempty := by
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ B := by simp [B]
    exact ⟨g 0, hmaps ⟨0, h0, rfl⟩, ⟨0, h0, rfl⟩⟩
  have hsub : B ⊆ g '' B := (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).isPreconnected
    |>.subset_left_of_subset_union hopen hcompact.isClosed.isOpen_compl hdisj hcover hne
  have himage : g '' B = B := hsub.antisymm' hmaps
  -- change of variables
  have hcov := lintegral_abs_det_fderiv_eq_addHaar_image (μ := volume) measurableSet_ball
    (fun x hx ↦ (hg' x (hBU (ball_subset_closedBall hx))).hasFDerivWithinAt)
    (hinj.mono ball_subset_closedBall)
  rw [himage] at hcov
  have hnonneg : 0 ≤ᵐ[volume.restrict B] fun x ↦ (1 + t • Dw x).det :=
    ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦
      (hdetpos x (ball_subset_closedBall hx)).le
  rw [hFdef]
  dsimp only
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg (hint t).aestronglyMeasurable, ← hcov]
  congr 1
  refine setLIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
  rw [abs_of_pos (hdetpos x (ball_subset_closedBall hx))]

/-- **No `C¹` retraction.** There is no `C¹` map on a neighbourhood of the closed unit ball of
`ℝⁿ` that has norm one on the open ball and is the identity on the unit sphere. -/
theorem no_C1_retraction {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hBU : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ U)
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hr : ContDiffOn ℝ 1 r U)
    (hnorm : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖r x‖ = 1)
    (hfix : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, r x = x) : False := by
  classical
  set B := ball (0 : EuclideanSpace ℝ (Fin n)) 1 with hBdef
  set Bc := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 with hBcdef
  -- the perturbation `w = r - id` and its derivative
  set w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ r x - x with hwdef
  have hw : ContDiffOn ℝ 1 w U := hr.sub contDiffOn_id
  clear_value w
  set Dw := fderiv ℝ w with hDwdef
  have hDw : ∀ x ∈ U, HasFDerivAt w (Dw x) x := fun x hx ↦
    ((hw.differentiableOn one_ne_zero) x hx).differentiableAt (hU.mem_nhds hx) |>.hasFDerivAt
  have hDwc : ContinuousOn Dw U := hw.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_bound_of_continuousOn
    (hDwc.mono hBU)
  set L : ℝ := max C 0 + 1 with hL
  have hLpos : 0 < L := by positivity
  have hDwL : ∀ x ∈ Bc, ‖Dw x‖ ≤ L := fun x hx ↦ (hC x hx).trans (by linarith [le_max_left C 0])
  obtain ⟨δ, hδ, hdet⟩ := exists_det_pos_of_near_one (n := n)
  -- the integral `F t`
  set F : ℝ → ℝ := fun t ↦ ∫ x in B, (1 + t • Dw x).det with hFdef
  have hcont : ∀ t : ℝ, ContinuousOn (fun x ↦ (1 + t • Dw x).det) U := fun t ↦
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (continuousOn_const.add (hDwc.const_smul t))
  have hint : ∀ t : ℝ, IntegrableOn (fun x ↦ (1 + t • Dw x).det) B := fun t ↦
    ((hcont t).mono hBU |>.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  -- the threshold for small `t`
  set t₀ : ℝ := min (1 / 2) (min (1 / (2 * L)) (δ / (2 * L))) with ht₀
  have ht₀pos : 0 < t₀ := by positivity
  -- Step 1: `F t = |B|` for `0 < t < t₀`
  have hsmall : ∀ t, 0 < t → t < t₀ → F t = (volume B).toReal := no_C1_retraction_hsmall hU hfix
      hnorm hBdef rfl hBU hwdef hw rfl hDw C rfl hDwL hδ hdet hFdef hint rfl
  -- Step 2: `F 1 = 0`
  have hone : F 1 = 0 := by
    rw [hFdef]
    dsimp only
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hxU : x ∈ U := hBU (ball_subset_closedBall hx)
    have hrD : HasFDerivAt r (1 + (1 : ℝ) • Dw x) x := by
      have hrw : (fun y ↦ y + (1 : ℝ) • w y) = r := by
        funext y
        simp [hwdef]
      rw [← hrw]
      exact (hasFDerivAt_id x).add ((hDw x hxU).const_smul (1 : ℝ))
    refine det_eq_zero_of_norm_eq_one hrD ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hnorm y hy
  -- Step 3: polynomial interpolation gives `F 1 = |B|`
  set v : Fin (n + 1) → ℝ := fun i ↦ t₀ * ((i : ℝ) + 1) / ((n : ℝ) + 2) with hvdef
  have hvmono : StrictMono v := by
    intro i j hij
    have hij' : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    simp only [hvdef]
    exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by nlinarith)
  have hvinj : Function.Injective v := hvmono.injective
  have hvpos : ∀ i, 0 < v i := fun i ↦ by simp only [hvdef]; positivity
  have hvlt : ∀ i, v i < t₀ := fun i ↦ by
    simp only [hvdef]
    rw [div_lt_iff₀ (by positivity)]
    have : ((i : ℕ) : ℝ) + 1 < (n : ℝ) + 2 := by
      have := i.isLt
      have : ((i : ℕ) : ℝ) < (n : ℝ) + 1 := by exact_mod_cast this
      linarith
    nlinarith
  obtain ⟨c, hc⟩ := exists_eval_one_eq_sum hvinj
  have hsumc : ∑ i, c i = 1 := by
    have := hc 1 (by simp)
    simpa using this.symm
  have hpoint : ∀ x, (1 + (1 : ℝ) • Dw x).det = ∑ i, c i * (1 + v i • Dw x).det := by
    intro x
    obtain ⟨p, hp, hpe⟩ := exists_polynomial_det_one_add_smul (Dw x)
    rw [← hpe 1, hc p hp]
    simp_rw [hpe]
  have hF1 : F 1 = (volume B).toReal := by
    rw [hFdef]
    dsimp only
    simp_rw [hpoint]
    rw [integral_finsetSum _ fun i _ ↦ (hint (v i)).const_mul (c i)]
    simp_rw [integral_const_mul]
    have : ∀ i, (∫ x in B, (1 + v i • Dw x).det) = (volume B).toReal := fun i ↦
      hsmall (v i) (hvpos i) (hvlt i)
    simp_rw [this, ← Finset.sum_mul, hsumc, one_mul]
  have hvol : 0 < (volume B).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  linarith [hone ▸ hF1]

end FixedPoint.Brouwer
