import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Alexandrov's theorem

A convex function on a finite-dimensional space has a second-order Taylor expansion at almost every
point. The proof uses the proximal map `x + p ↦ x`, where `p` is a subgradient at `x`: it is defined
everywhere and `1`-Lipschitz, so it is differentiable almost everywhere, and the image of the set
where its derivative is not invertible is a null set. At every other point the subgradients are
differentiable, and an integration along segments gives the expansion.

## Main definitions

* `IsSubgradientAt f x p`: the affine function `y ↦ f x + ⟪p, y - x⟫` lies below `f`.
* `HasTaylorTwoAt f L Q x`: `f y = f x + L (y - x) + ½ Q (y - x) (y - x) + o(‖y - x‖²)`.

## Main results

* `ConvexOn.exists_isSubgradientAt`: a convex function has a subgradient at every point.
* `ConvexOn.exists_proximalMap`: the proximal map.
* `ConvexOn.ae_exists_hasTaylorTwoAt`: **Alexandrov's theorem**.

## References

* R. T. Rockafellar, R. J.-B. Wets, *Variational Analysis*, Springer, 1998, Theorem 13.51.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, CRC Press, 2015,
  Section 6.4.
-/

open MeasureTheory Metric Filter Topology Set Module
open scoped RealInnerProductSpace NNReal

noncomputable section

namespace PDEResLib

/-- The function `f` has the **second-order Taylor expansion**
`f y = f x + L (y - x) + ½ Q (y - x) (y - x) + o(‖y - x‖²)` at `x`. -/
def HasTaylorTwoAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ)
    (L : E →L[ℝ] ℝ) (Q : E →L[ℝ] E →L[ℝ] ℝ) (x : E) : Prop :=
  (fun y ↦ f y - f x - L (y - x) - 1 / 2 * Q (y - x) (y - x)) =o[𝓝 x] fun y ↦ ‖y - x‖ ^ 2

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {L L' : E →L[ℝ] ℝ}
  {Q Q' : E →L[ℝ] E →L[ℝ] ℝ} {x : E}

/-- The second-order expansion of a sum. -/
theorem HasTaylorTwoAt.add (h : HasTaylorTwoAt f L Q x) (h' : HasTaylorTwoAt g L' Q' x) :
    HasTaylorTwoAt (fun y ↦ f y + g y) (L + L') (Q + Q') x := by
  refine (Asymptotics.IsLittleO.add h h').congr_left fun y ↦ ?_
  simp only [add_apply]
  ring

/-- The second-order expansion of a difference. -/
theorem HasTaylorTwoAt.sub (h : HasTaylorTwoAt f L Q x) (h' : HasTaylorTwoAt g L' Q' x) :
    HasTaylorTwoAt (fun y ↦ f y - g y) (L - L') (Q - Q') x := by
  refine (Asymptotics.IsLittleO.sub h h').congr_left fun y ↦ ?_
  simp only [sub_apply]
  ring

/-- A quadratic polynomial centred at `x₀` is equal to its second-order expansion at `x`. -/
theorem hasTaylorTwoAt_quadratic (c : ℝ) (L : E →L[ℝ] ℝ) (Q : E →L[ℝ] E →L[ℝ] ℝ) (x₀ x : E) :
    HasTaylorTwoAt (fun y ↦ c + L (y - x₀) + 1 / 2 * Q (y - x₀) (y - x₀))
      (L + (1 / 2 : ℝ) • (Q (x - x₀) + Q.flip (x - x₀))) Q x := by
  refine (Asymptotics.isLittleO_zero _ _).congr_left fun y ↦ ?_
  have h1 : y - x₀ = (y - x) + (x - x₀) := by abel
  dsimp only
  rw [h1]
  simp only [map_add, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.flip_apply]
  ring

/-- If a function lies near `x` below an affine function with equality at `x`, then the quadratic
form of its second-order expansion is nonpositive. -/
theorem HasTaylorTwoAt.apply_self_nonpos (h : HasTaylorTwoAt f L Q x) {ℓ : E →L[ℝ] ℝ}
    (hle : ∀ᶠ y in 𝓝 x, f y ≤ f x + ℓ (y - x)) (v : E) : Q v v ≤ 0 := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set c : ℝ := η / (2 * (‖v‖ ^ 2 + 1)) with hc
  have hc0 : 0 < c := by positivity
  have hcv : 2 * (c * ‖v‖ ^ 2) ≤ η := by
    calc 2 * (c * ‖v‖ ^ 2) ≤ 2 * (c * (‖v‖ ^ 2 + 1)) := by gcongr; linarith
      _ = η := by rw [hc]; field_simp
  have hev := (Asymptotics.isLittleO_iff.1 h hc0).and hle
  have h1 : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have h2 : Tendsto (fun t : ℝ ↦ x + (-t) • v) (𝓝[>] 0) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  obtain ⟨t, ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, ht⟩ :=
    (((h1.eventually hev).and (h2.eventually hev)).and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht
  have ht2 : 0 < t ^ 2 := by positivity
  simp only [add_sub_cancel_left, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 * ‖v‖ ^ 2)] at a1 a2 b1 b2
  have a3 := neg_le_of_abs_le a1
  have b3 := neg_le_of_abs_le b1
  have h3 : t ^ 2 * Q v v ≤ t ^ 2 * (2 * (c * ‖v‖ ^ 2)) := by linarith
  linarith [le_of_mul_le_mul_left h3 ht2]

end Taylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {x x' p p' : E}

/-- The vector `p` is a **subgradient** of `f` at `x`: `f x + ⟪p, y - x⟫ ≤ f y` for all `y`. -/
def IsSubgradientAt (f : E → ℝ) (x p : E) : Prop := ∀ y, f x + ⟪p, y - x⟫ ≤ f y

/-- Subgradients are monotone. -/
theorem IsSubgradientAt.inner_sub_nonneg (h : IsSubgradientAt f x p)
    (h' : IsSubgradientAt f x' p') : 0 ≤ ⟪p - p', x - x'⟫ := by
  have h1 := h x'
  have h2 := h' x
  have h3 : ⟪p, x' - x⟫ = -⟪p, x - x'⟫ := by rw [← neg_sub x x', inner_neg_right]
  rw [inner_sub_left]
  linarith

/-- The proximal map `x + p ↦ x` is firmly nonexpansive. -/
theorem IsSubgradientAt.norm_sub_sq_le (h : IsSubgradientAt f x p) (h' : IsSubgradientAt f x' p') :
    ‖x - x'‖ ^ 2 ≤ ⟪(x + p) - (x' + p'), x - x'⟫ := by
  have h1 := h.inner_sub_nonneg h'
  rw [show (x + p) - (x' + p') = (x - x') + (p - p') by abel, inner_add_left,
    real_inner_self_eq_norm_sq]
  linarith

/-- The proximal map `x + p ↦ x` does not increase distances. -/
theorem IsSubgradientAt.norm_sub_le (h : IsSubgradientAt f x p) (h' : IsSubgradientAt f x' p') :
    ‖x - x'‖ ≤ ‖(x + p) - (x' + p')‖ := by
  have h1 := (h.norm_sub_sq_le h').trans (real_inner_le_norm _ _)
  rcases (norm_nonneg (x - x')).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_right (by rwa [← sq]) h0

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- A convex function on an open set lies above an affine function which agrees with it at a given
point. -/
theorem _root_.ConvexOn.exists_forall_add_inner_le {U : Set E} (hU : IsOpen U) (hf : ConvexOn ℝ U f)
    {x : E} (hx : x ∈ U) : ∃ p, ∀ y ∈ U, f x + ⟪p, y - x⟫ ≤ f y := by
  have hc : ContinuousOn f U := hf.continuousOn hU
  have hopen : IsOpen {q : E × ℝ | q.1 ∈ U ∧ f q.1 < q.2} := by
    have h1 : ContinuousOn (fun q : E × ℝ ↦ q.2 - f q.1) (U ×ˢ univ) :=
      continuousOn_snd.sub (hc.comp continuousOn_fst fun q hq ↦ hq.1)
    have h2 := h1.isOpen_inter_preimage (hU.prod isOpen_univ) (isOpen_Ioi (a := (0 : ℝ)))
    convert h2 using 1
    ext q
    simp [sub_pos]
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hf.convex_strict_epigraph hopen
    (x := (x, f x)) (by simp)
  set c : ℝ := L (0, 1) with hc
  set ℓ : E →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ E ℝ) with hℓ
  have hLe : ∀ z t, L (z, t) = ℓ z + t * c := by
    intro z t
    rw [show ((z, t) : E × ℝ) = (z, 0) + t • (0, 1) by simp, map_add, map_smul, smul_eq_mul]
    rfl
  have hc0 : c < 0 := by
    have h1 := hL (x, f x + 1) ⟨hx, by simp⟩
    rw [hLe, hLe] at h1
    linarith
  refine ⟨(InnerProductSpace.toDual ℝ E).symm ((-c)⁻¹ • ℓ), fun y hy ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_sub]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have h1 := hL (y, f y + η) ⟨hy, by simpa using hη⟩
  rw [hLe, hLe] at h1
  have h2 : (-c)⁻¹ * (ℓ y - ℓ x) ≤ f y + η - f x := by
    rw [inv_mul_le_iff₀ (by linarith)]
    linarith
  linarith

/-- A convex function has a subgradient at every point. -/
theorem _root_.ConvexOn.exists_isSubgradientAt (hf : ConvexOn ℝ univ f) (x : E) :
    ∃ p, IsSubgradientAt f x p := by
  obtain ⟨p, hp⟩ := hf.exists_forall_add_inner_le isOpen_univ (mem_univ x)
  exact ⟨p, fun y ↦ hp y (mem_univ y)⟩

/-- For a convex function `f`, every `y` can be written as `x + p` with a subgradient `p` at `x`. -/
theorem _root_.ConvexOn.exists_isSubgradientAt_sub (hf : ConvexOn ℝ univ f) (y : E) :
    ∃ x, IsSubgradientAt f x (y - x) := by
  have hc : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  obtain ⟨p, hp⟩ := hf.exists_isSubgradientAt y
  have hcont : Continuous fun z ↦ f z + 1 / 2 * ‖z - y‖ ^ 2 := by fun_prop
  obtain ⟨x, hx⟩ := hcont.exists_forall_le'
    y (by
      filter_upwards [(isCompact_closedBall y (2 * ‖p‖)).compl_mem_cocompact] with z hz
      rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hz
      have h1 := hp z
      have h2 := neg_le_of_abs_le (abs_real_inner_le_norm p (z - y))
      rw [sub_self, norm_zero]
      nlinarith [norm_nonneg (z - y), norm_nonneg p])
  refine ⟨x, fun z ↦ ?_⟩
  -- compare with the points `x + t (z - x)` and let `t → 0`
  have key : ∀ t ∈ Ioc (0 : ℝ) 1,
      f x + ⟪y - x, z - x⟫ - t / 2 * ‖z - x‖ ^ 2 ≤ f z := by
    intro t ht
    have h1 := hx (x + t • (z - x))
    have h2 := hf.2 (mem_univ x) (mem_univ z) (sub_nonneg.2 ht.2) ht.1.le (by ring)
    rw [show (1 - t) • x + t • z = x + t • (z - x) by module, smul_eq_mul, smul_eq_mul] at h2
    have h3 : ‖x + t • (z - x) - y‖ ^ 2 =
        ‖x - y‖ ^ 2 - 2 * t * ⟪y - x, z - x⟫ + t ^ 2 * ‖z - x‖ ^ 2 := by
      rw [show x + t • (z - x) - y = (x - y) + t • (z - x) by abel, norm_add_sq_real,
        inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← neg_sub y x,
        inner_neg_left]
      ring
    rw [h3] at h1
    have h4 : 0 ≤ t * (f z - (f x + ⟪y - x, z - x⟫ - t / 2 * ‖z - x‖ ^ 2)) := by nlinarith
    linarith [nonneg_of_mul_nonneg_right h4 ht.1]
  have hlim : Tendsto (fun t : ℝ ↦ f x + ⟪y - x, z - x⟫ - t / 2 * ‖z - x‖ ^ 2) (𝓝[>] 0)
      (𝓝 (f x + ⟪y - x, z - x⟫)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  exact le_of_tendsto hlim (by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using key t ht)

/-- **The proximal map** of a convex function: a `1`-Lipschitz map `P` with `P (x + p) = x` for
every subgradient `p` at `x`. -/
theorem _root_.ConvexOn.exists_proximalMap (hf : ConvexOn ℝ univ f) :
    ∃ P : E → E, LipschitzWith 1 P ∧ (∀ y, IsSubgradientAt f (P y) (y - P y)) ∧
      ∀ x p, IsSubgradientAt f x p → P (x + p) = x := by
  choose P hP using hf.exists_isSubgradientAt_sub
  refine ⟨P, LipschitzWith.of_dist_le_mul fun y y' ↦ ?_, hP, fun x p h ↦ ?_⟩
  · have h1 := (hP y).norm_sub_le (hP y')
    rwa [add_sub_cancel, add_sub_cancel, ← dist_eq_norm, ← dist_eq_norm,
      ← one_mul (dist y y')] at h1
  · have h1 := (hP (x + p)).norm_sub_le h
    rw [add_sub_cancel, sub_self, norm_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

omit [FiniteDimensional ℝ E] in
/-- **Subgradients are differentiable where the proximal map has an invertible derivative.** If `P`
has the derivative `T` at `x + p`, then the subgradients `q` at `x'` satisfy
`q = p + (T⁻¹ - 1) (x' - x) + o(‖x' - x‖)`. -/
theorem IsSubgradientAt.exists_norm_sub_le {P : E → E}
    (hP : ∀ y, IsSubgradientAt f (P y) (y - P y))
    (hP' : ∀ x p, IsSubgradientAt f x p → P (x + p) = x)
    (h : IsSubgradientAt f x p) {T : E ≃L[ℝ] E} (hT : HasFDerivAt P (T : E →L[ℝ] E) (x + p)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ x' q, ‖x' - x‖ < δ → IsSubgradientAt f x' q →
      ‖q - p - (T.symm (x' - x) - (x' - x))‖ ≤ ε * ‖x' - x‖ := by
  set K : ℝ := ‖(T.symm : E →L[ℝ] E)‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hKT : ∀ v, ‖T.symm v‖ ≤ K * ‖v‖ := fun v ↦
    ((T.symm : E →L[ℝ] E).le_opNorm v).trans (by gcongr; linarith)
  set c : ℝ := min (1 / (2 * K)) (ε / (2 * K ^ 2)) with hc
  have hc0 : 0 < c := by positivity
  have hcK : K * c ≤ 1 / 2 := by
    calc K * c ≤ K * (1 / (2 * K)) := by gcongr; exact min_le_left _ _
      _ = 1 / 2 := by field_simp
  have hcε : K * c * (2 * K) ≤ ε := by
    calc K * c * (2 * K) ≤ K * (ε / (2 * K ^ 2)) * (2 * K) := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp
  set y := x + p with hy
  have hPy : P y = x := hP' x p h
  obtain ⟨η, hη, hηP⟩ := Metric.eventually_nhds_iff_ball.1
    (Asymptotics.isLittleO_iff.1 hT.isLittleO hc0)
  -- the inverse estimate near `y`
  have hinv : ∀ z ∈ ball y η, ‖T.symm (P z - x) - (z - y)‖ ≤ K * c * ‖z - y‖ := by
    intro z hz
    have h1 := hηP z hz
    rw [hPy] at h1
    have h2 : T.symm (P z - x) - (z - y) = T.symm (P z - x - T (z - y)) := by
      rw [map_sub T.symm (P z - x), T.symm_apply_apply]
    rw [h2, mul_assoc]
    exact (hKT _).trans (by gcongr; exact h1)
  have hinv' : ∀ z ∈ ball y η, ‖z - y‖ ≤ 2 * K * ‖P z - x‖ := by
    intro z hz
    have h1 := norm_sub_norm_le (z - y) (T.symm (P z - x))
    rw [norm_sub_rev (z - y)] at h1
    have h2 := hinv z hz
    have h3 := hKT (P z - x)
    have h4 : K * c * ‖z - y‖ ≤ 1 / 2 * ‖z - y‖ := by gcongr
    linarith
  -- a subgradient at a point near `x` is near `p`
  have hfirm : ∀ z z', ‖P z - P z'‖ ^ 2 ≤ ⟪z - z', P z - P z'⟫ := fun z z' ↦ by
    simpa using (hP z).norm_sub_sq_le (hP z')
  set ρ : ℝ := η / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨ρ / (4 * K ^ 2), by positivity, fun x' q hx' hq ↦ ?_⟩
  set y' := x' + q with hy'
  have hPy' : P y' = x' := hP' x' q hq
  have hclose : y' ∈ ball y η := by
    by_contra hfar
    rw [mem_ball, dist_eq_norm, not_lt] at hfar
    have hn : 0 < ‖y' - y‖ := hη.trans_le hfar
    set t : ℝ := ρ / ‖y' - y‖ with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := (div_lt_one hn).2 (by linarith)
    set z := y + t • (y' - y) with hz
    have hzy : z - y = t • (y' - y) := by rw [hz, add_sub_cancel_left]
    have hzn : ‖z - y‖ = ρ := by
      rw [hzy, norm_smul, Real.norm_of_nonneg ht0.le, ht, div_mul_cancel₀ _ hn.ne']
    have hzb : z ∈ ball y η := by rw [mem_ball, dist_eq_norm, hzn]; linarith
    have h1 := hinv' z hzb
    rw [hzn] at h1
    have h2 := hfirm z y
    rw [hPy, hzy, inner_smul_left] at h2
    have h3 := (sq_nonneg _).trans (hfirm y' z)
    have hyz : y' - z = (1 - t) • (y' - y) := by rw [hz]; module
    rw [hPy', hyz, inner_smul_left] at h3
    have h4 : 0 ≤ ⟪y' - y, x' - P z⟫ := nonneg_of_mul_nonneg_right h3 (by simpa using ht1)
    have h5 : ⟪y' - y, x' - x⟫ = ⟪y' - y, x' - P z⟫ + ⟪y' - y, P z - x⟫ := by
      rw [← inner_add_right]
      congr 1
      abel
    have h6 := real_inner_le_norm (y' - y) (x' - x)
    have h7 : (ρ / (2 * K)) ^ 2 ≤ ‖P z - x‖ ^ 2 := by
      gcongr
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h8 : (ρ / (2 * K)) ^ 2 ≤ t * (‖y' - y‖ * ‖x' - x‖) := by
      refine (h7.trans h2).trans ?_
      simp only [conj_trivial]
      gcongr
      linarith
    have h9 : t * (‖y' - y‖ * ‖x' - x‖) = ρ * ‖x' - x‖ := by
      rw [ht]
      field_simp
    rw [h9] at h8
    have h10 : (ρ / (2 * K)) ^ 2 = ρ * (ρ / (4 * K ^ 2)) := by
      rw [div_pow, mul_pow]
      ring
    rw [h10] at h8
    exact absurd (le_of_mul_le_mul_left h8 hρ0) (not_le.2 hx')
  have h1 := hinv y' hclose
  have h2 := hinv' y' hclose
  rw [hPy'] at h1 h2
  have h3 : q - p - (T.symm (x' - x) - (x' - x)) = -(T.symm (x' - x) - (y' - y)) := by
    rw [hy', hy]
    abel
  rw [h3, norm_neg]
  calc _ ≤ K * c * (2 * K * ‖x' - x‖) := h1.trans (by gcongr)
    _ = K * c * (2 * K) * ‖x' - x‖ := by ring
    _ ≤ _ := by gcongr

end FiniteDimensional

/-- If the increments of a function on `[0, 1]` are at most `a |t - s| + c (t - s)²`, then
`|G 1 - G 0| ≤ a`. -/
theorem abs_sub_le_of_increments {G : ℝ → ℝ} {a c : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |G t - G s| ≤ a * |t - s| + c * (t - s) ^ 2) :
    |G 1 - G 0| ≤ a := by
  have key : ∀ n : ℕ, |G 1 - G 0| ≤ a + c * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    have h1 := dist_le_range_sum_dist (fun i : ℕ ↦ G (i / ((n : ℝ) + 1))) (n + 1)
    have h2 : ∀ i ∈ Finset.range (n + 1), dist (G ((i : ℕ) / ((n : ℝ) + 1)))
        (G ((i + 1 : ℕ) / ((n : ℝ) + 1))) ≤ a * (1 / (n + 1)) + c * (1 / (n + 1)) ^ 2 := by
      intro i hi
      have hi' : (i : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Finset.mem_range.1 hi
      have h3 := h (i / ((n : ℝ) + 1)) ⟨by positivity, (div_le_one hn).2 (by linarith)⟩
        ((i + 1 : ℕ) / ((n : ℝ) + 1)) ⟨by positivity, (div_le_one hn).2 (by exact_mod_cast hi')⟩
      have h4 : ((i + 1 : ℕ) : ℝ) / (n + 1) - i / (n + 1) = 1 / (n + 1) := by
        push_cast
        ring
      have h5 : (0 : ℝ) < 1 / (n + 1) := by positivity
      rw [h4, abs_of_pos h5] at h3
      rwa [dist_comm, Real.dist_eq]
    have h5 := h1.trans (Finset.sum_le_sum h2)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, dist_comm, Real.dist_eq] at h5
    push_cast at h5
    rw [div_self hn.ne', zero_div] at h5
    refine h5.trans (le_of_eq ?_)
    field_simp
  have hlim : Tendsto (fun n : ℕ ↦ a + c * (1 / ((n : ℝ) + 1))) atTop (𝓝 (a + c * 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c).const_add a
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim key

/-- **Integration of subgradients.** If the subgradients `q` at `x'` satisfy
`q = p + B (x' - x) + o(‖x' - x‖)`, then `f` has a second-order expansion at `x`. -/
theorem hasTaylorTwoAt_of_isSubgradientAt (hs : ∀ z, ∃ q, IsSubgradientAt f z q) {B : E →L[ℝ] E}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ x' q, ‖x' - x‖ < δ → IsSubgradientAt f x' q →
      ‖q - p - B (x' - x)‖ ≤ ε * ‖x' - x‖) :
    HasTaylorTwoAt f (innerSL ℝ p) ((innerSL ℝ).comp B) x := by
  refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hB⟩ := h ε hε
  filter_upwards [ball_mem_nhds x hδ] with y hy
  rw [mem_ball, dist_eq_norm] at hy
  obtain ⟨v, hv⟩ : ∃ v, v = y - x := ⟨_, rfl⟩
  have hyv : y = x + v := by rw [hv, add_sub_cancel]
  rw [← hv] at hy ⊢
  set b : ℝ := ⟪B v, v⟫ with hb
  set G : ℝ → ℝ := fun t ↦ f (x + t • v) - t * ⟪p, v⟫ - t ^ 2 / 2 * b with hG
  have hone : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      G t - G s ≤ ε * ‖v‖ ^ 2 * |t - s| + |b| * (t - s) ^ 2 := by
    intro s _ t ht
    obtain ⟨q, hq⟩ := hs (x + t • v)
    have h1 := hq (x + s • v)
    have h2 : ‖x + t • v - x‖ ≤ ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have h3 := (hB _ q (h2.trans_lt hy) hq).trans (mul_le_mul_of_nonneg_left h2 hε.le)
    rw [add_sub_cancel_left, map_smul] at h3
    have h4 : |⟪q - p - t • B v, v⟫| ≤ ε * ‖v‖ ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [sq, ← mul_assoc]
      gcongr
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, ← hb] at h4
    rw [show x + s • v - (x + t • v) = (s - t) • v by module, inner_smul_right] at h1
    set e := ⟪q, v⟫ - ⟪p, v⟫ - t * b with he
    have h5 : (t - s) * e ≤ ε * ‖v‖ ^ 2 * |t - s| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      gcongr
    have h6 : (t - s) ^ 2 / 2 * b ≤ |b| * (t - s) ^ 2 := by
      nlinarith [le_abs_self b, abs_nonneg b, sq_nonneg (t - s)]
    have h7 : G t - G s ≤ (t - s) * e + (t - s) ^ 2 / 2 * b := by
      simp only [hG, he]
      nlinarith
    linarith
  have h1 := abs_sub_le_of_increments (G := G) fun s hs t ht ↦ abs_le.2
    ⟨by
      have := hone t ht s hs
      rw [abs_sub_comm, show (s - t) ^ 2 = (t - s) ^ 2 by ring] at this
      linarith, hone s hs t ht⟩
  have h2 : G 1 - G 0 = f y - f x - ⟪p, v⟫ - 1 / 2 * b := by
    simp only [hG, one_smul, zero_smul, add_zero, hyv]
    ring
  rw [h2] at h1
  rw [norm_pow, norm_norm, Real.norm_eq_abs]
  exact h1

section Measure

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] in
/-- A locally Lipschitz map of a finite-dimensional space into itself maps null sets to null sets.
-/
theorem _root_.LocallyLipschitzOn.addHaar_image_eq_zero [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {P : E → E} {s : Set E} (hP : LocallyLipschitzOn s P)
    (hs : μ s = 0) : μ (P '' s) = 0 := by
  choose! K t ht hK using fun x (hx : x ∈ s) ↦ hP hx
  obtain ⟨I, hIs, hI, hsI⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun x ↦ t x ∩ s)
    fun x hx ↦ inter_mem (ht x hx) self_mem_nhdsWithin
  have hsub : P '' s ⊆ ⋃ x ∈ I, P '' (t x ∩ s) := by
    rw [← image_iUnion₂]
    exact image_mono hsI
  refine measure_mono_null hsub ((measure_biUnion_null_iff hI).2 fun x hx ↦ ?_)
  have h1 : μH[finrank ℝ E] (t x ∩ s) = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure μH[finrank ℝ E] μ
      (measure_mono_null inter_subset_right hs)
  refine Measure.absolutelyContinuous_isAddHaarMeasure μ μH[finrank ℝ E] ?_
  refine le_antisymm ((((hK x (hIs hx)).mono inter_subset_left).hausdorffMeasure_image_le
    (Nat.cast_nonneg _)).trans ?_) zero_le
  rw [h1, mul_zero]

/-- **Alexandrov's theorem.** A convex function on a finite-dimensional space has a second-order
Taylor expansion at almost every point. -/
theorem _root_.ConvexOn.ae_exists_hasTaylorTwoAt (μ : Measure E) [μ.IsAddHaarMeasure]
    (hf : ConvexOn ℝ univ f) : ∀ᵐ x ∂μ, ∃ L Q, HasTaylorTwoAt f L Q x := by
  obtain ⟨P, hPl, hP, hP'⟩ := hf.exists_proximalMap
  set N : Set E := {y | ¬DifferentiableAt ℝ P y} with hN
  set S : Set E := {y | DifferentiableAt ℝ P y ∧ (fderiv ℝ P y).det = 0} with hS
  have h1 : μ (P '' N) = 0 := hPl.locallyLipschitz.locallyLipschitzOn.addHaar_image_eq_zero μ
    (ae_iff.1 hPl.ae_differentiableAt)
  have h2 : μ (P '' S) = 0 := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (fun y hy ↦ hy.1.hasFDerivAt.hasFDerivWithinAt) fun y hy ↦ hy.2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1,
    measure_eq_zero_iff_ae_notMem.1 h2] with x hx1 hx2
  obtain ⟨p, hp⟩ := hf.exists_isSubgradientAt x
  have hd : DifferentiableAt ℝ P (x + p) := by
    by_contra h
    exact hx1 ⟨x + p, h, hP' x p hp⟩
  have hdet : (fderiv ℝ P (x + p)).det ≠ 0 := fun h ↦ hx2 ⟨x + p, ⟨hd, h⟩, hP' x p hp⟩
  set T : E ≃L[ℝ] E := (fderiv ℝ P (x + p)).toContinuousLinearEquivOfDetNeZero hdet with hT
  refine ⟨_, _, hasTaylorTwoAt_of_isSubgradientAt (p := p)
    (B := (T.symm : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E)
    hf.exists_isSubgradientAt fun ε hε ↦ ?_⟩
  exact hp.exists_norm_sub_le hP hP' (T := T) hd.hasFDerivAt hε

end Measure

end PDEResLib
