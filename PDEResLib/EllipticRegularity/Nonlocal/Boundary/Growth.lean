import PDEResLib.EllipticRegularity.Nonlocal.Boundary.DistancePower
import PDEResLib.EllipticRegularity.Nonlocal.ViscosityDirichlet.Existence

/-!
# Boundary growth of solutions of the Dirichlet problem

For operators of order `2 s` with homogeneous kernels and open sets with exterior balls of a fixed
radius, solutions of `L u = f` in `Ω`, `u = 0` outside `Ω`, satisfy
`|u(x)| ≤ C sup|f| dist(x, Ωᶜ)^s`. The exponent `s` is optimal.

## Main results

* `isNonlocalUpperSub_linearNonlocal`, `isNonlocalLowerSuper_linearNonlocal`: functions which
  satisfy the inequality pointwise, with absolutely convergent integrals, are viscosity solutions.
* `exists_boundary_supersolution`: `2 δ^s − δ^β` is a supersolution near the boundary.
* `HasUniformExteriorBalls`: the exterior ball condition with a fixed radius.
* `exists_le_infDist_rpow`: the growth estimate.

## References

* X. Ros-Oton, J. Serra, *The Dirichlet problem for the fractional Laplacian: regularity up to the
  boundary*, J. Math. Pures Appl. 101 (2014).
* X. Ros-Oton, J. Serra, *Regularity theory for general stable operators*, J. Differential Equations
  260 (2016).
-/

open MeasureTheory Metric Set Filter Topology PDEResLib

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ s β ε κ lam Lam : ℝ} {k f G u : EuclideanSpace ℝ (Fin d) → ℝ}
  {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-! ### Linear operators and pointwise solutions -/

/-- Integrability against the kernel `|y|^{−d−σ}` gives integrability against homogeneous kernels.
-/
theorem IsStableKernel.integrable_mul (hk : IsStableKernel σ lam Lam k) (hσ : σ ≤ 2) (hl : 0 ≤ lam)
    {g : E → ℝ} (hg : Integrable fun y ↦ g y * nlKernel d σ y)
    (hgm : AEStronglyMeasurable g volume) : Integrable fun y ↦ g y * k y :=
  integrable_mul_of_abs_le_kernel hg hgm hk.measurable (hk.abs_le hσ hl)

/-- Linear combinations. -/
theorem linearNonlocal_const_mul_add_const_mul {k v w : E → ℝ} {x : E}
    (hv : Integrable fun y ↦ secondDiff v x y * k y)
    (hw : Integrable fun y ↦ secondDiff w x y * k y) (a b : ℝ) :
    (Integrable fun y ↦ secondDiff (fun z ↦ a * v z + b * w z) x y * k y) ∧
      linearNonlocal (fun _ ↦ k) (fun z ↦ a * v z + b * w z) x =
        a * linearNonlocal (fun _ ↦ k) v x + b * linearNonlocal (fun _ ↦ k) w x := by
  have h : (fun y ↦ secondDiff (fun z ↦ a * v z + b * w z) x y * k y) =
      fun y ↦ a * (secondDiff v x y * k y) + b * (secondDiff w x y * k y) := by
    funext y
    simp only [secondDiff]
    ring
  refine ⟨by rw [h]; exact (hv.const_mul a).add (hw.const_mul b), ?_⟩
  simp only [linearNonlocal]
  rw [h, integral_add (hv.const_mul a) (hw.const_mul b), integral_const_mul, integral_const_mul]

/-- **Pointwise subsolutions are viscosity subsolutions** for linear operators, if the integrals
converge absolutely. -/
theorem isNonlocalUpperSub_linearNonlocal (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hk : IsStableKernel σ lam Lam k) (hG : IntegrableWeighted σ G)
    (hc : UpperSemicontinuousOn G Ω)
    (hint : ∀ x ∈ Ω, Integrable fun y ↦ secondDiff G x y * k y)
    (h : ∀ x ∈ Ω, f x ≤ linearNonlocal (fun _ ↦ k) G x) :
    IsNonlocalUpperSub σ (linearNonlocal fun _ ↦ k) f Ω G := by
  classical
  refine ⟨hG, hc, fun x hx N hN hxN _ φ hφ hM hφx hle ↦ (h x hx).trans ?_⟩
  have hT := isNonlocalAdmissible_piecewise hσ0 hG hN hxN hφ hM
  have hge : G ≤ N.piecewise φ G := le_piecewise hle fun _ _ ↦ le_rfl
  have hxx : N.piecewise φ G x = G x := by rw [piecewise_eq_of_mem _ _ _ hxN, hφx]
  refine integral_mono (hint x hx) (hk.integrable_mul hσ.le hl (hT.integrable hd hσ0 hσ)
    (aestronglyMeasurable_secondDiff hT.weighted.aestronglyMeasurable x)) fun y ↦
    mul_le_mul_of_nonneg_right ?_ (hk.nonneg hσ.le hl y)
  rw [secondDiff, secondDiff, hxx]
  linarith [hge (x + y), hge (x - y)]

/-- The operator is odd. -/
theorem linearNonlocal_neg (k v : E → ℝ) (x : E) :
    linearNonlocal (fun _ ↦ k) (fun y ↦ -v y) x = -linearNonlocal (fun _ ↦ k) v x := by
  simp only [linearNonlocal, secondDiff_neg, neg_mul, integral_neg]

/-- The reflected operator of a linear operator is the operator itself. -/
theorem linearNonlocal_reflect (k : E → ℝ) :
    (fun (v : E → ℝ) (x : E) ↦ -linearNonlocal (fun _ ↦ k) (fun y ↦ -v y) x) =
      linearNonlocal fun _ ↦ k := by
  funext v x
  rw [linearNonlocal_neg, neg_neg]

/-- **Pointwise supersolutions are viscosity supersolutions** for linear operators, if the integrals
converge absolutely. -/
theorem isNonlocalLowerSuper_linearNonlocal (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hk : IsStableKernel σ lam Lam k) (hG : IntegrableWeighted σ G)
    (hc : LowerSemicontinuousOn G Ω)
    (hint : ∀ x ∈ Ω, Integrable fun y ↦ secondDiff G x y * k y)
    (h : ∀ x ∈ Ω, linearNonlocal (fun _ ↦ k) G x ≤ f x) :
    IsNonlocalLowerSuper σ (linearNonlocal fun _ ↦ k) f Ω G := by
  have h1 := (isNonlocalUpperSub_linearNonlocal (G := fun z ↦ -G z) (f := fun z ↦ -f z) hd hσ0 hσ hl
    hk hG.neg (fun x hx c hc' ↦ (hc x hx (-c) (neg_lt_of_neg_lt hc')).mono fun y hy ↦
      neg_lt_of_neg_lt hy) (fun x hx ↦ by
        simp only [secondDiff_neg, neg_mul]
        exact (hint x hx).neg) fun x hx ↦ by
        rw [linearNonlocal_neg]
        exact neg_le_neg (h x hx)).neg
  rw [linearNonlocal_reflect] at h1
  simpa only [neg_neg] using h1

/-! ### The barrier -/

/-- The truncated function `min(δ, 1)` keeps the assumptions. -/
theorem lipschitzWith_min_const {δ : E → ℝ} (hL : LipschitzWith 1 δ) (M : ℝ) :
    LipschitzWith 1 fun z ↦ min (δ z) M := by
  simpa using hL.min_const M

/-- **A supersolution near the boundary**: for `s < β < 2 s` and `ε < 2 s − β`, the function
`W = 2 m^s − m^β`, `m = min(δ, 1)`, satisfies `L W ≤ −δ^{−ε}` where `0 < δ ≤ ρ₀` and `δ` is close to
the distance to a hyperplane. -/
theorem exists_boundary_supersolution (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hsβ : s < β)
    (hβ1 : β ≤ 1) (hβs : β < 2 * s) (hε : 0 < ε) (hεs : ε ≤ 1 - s) (hεβ : ε < 2 * s - β)
    (hκ : 0 ≤ κ) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2 ∧ ∀ (k δ : E → ℝ) (x : E), IsStableKernel (2 * s) lam Lam k →
      (∀ z, 0 ≤ δ z) → LipschitzWith 1 δ → 0 < δ x → δ x ≤ ρ₀ → IsHalfSpaceLike κ δ x →
      (Integrable fun y ↦ secondDiff
        (fun z ↦ 2 * min (δ z) 1 ^ s + (-1) * min (δ z) 1 ^ β) x y * k y) ∧
        linearNonlocal (fun _ ↦ k) (fun z ↦ 2 * min (δ z) 1 ^ s + (-1) * min (δ z) 1 ^ β) x ≤
          -δ x ^ (-ε) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_linearNonlocal_rpow_bounds (d := d) hd hs hs1 hsβ hβ1 hβs hε
    hεs (by positivity : 0 ≤ κ + 8 / 1) hl hlL
  obtain ⟨ρ₀, hρ₀, hρ₀1, hρ⟩ := exists_forall_mul_rpow_le hεβ hc (3 * C + 1) one_half_pos
  refine ⟨ρ₀, hρ₀, hρ₀1, fun k δ x hk hδ hL hx hxρ hH ↦ ?_⟩
  have hm : min (δ x) 1 = δ x := min_eq_left (by linarith)
  have hLm := lipschitzWith_min_const hL 1
  obtain ⟨i1, i2, e1, e2⟩ := h k (fun z ↦ min (δ z) 1) x hk (fun z ↦ le_min (hδ z) zero_le_one) hLm
    (by simpa only [hm] using hx) (by simp only [hm]; linarith)
    (hH.min_const hκ hδ hL one_pos (by linarith))
  simp only [hm] at e1 e2
  have m1 (p : ℝ) (hp : 0 < p) : AEStronglyMeasurable
      (fun y ↦ secondDiff (fun z ↦ min (δ z) 1 ^ p) x y) volume :=
    aestronglyMeasurable_secondDiff
      (hLm.continuous.rpow_const fun _ ↦ .inr hp.le).aestronglyMeasurable x
  obtain ⟨j3, e3⟩ := linearNonlocal_const_mul_add_const_mul
    (hk.integrable_mul (by linarith) hl.le i1 (m1 s hs))
    (hk.integrable_mul (by linarith) hl.le i2 (m1 β (hs.trans hsβ))) 2 (-1)
  refine ⟨j3, ?_⟩
  have h1 := hρ (δ x) hx hxρ
  rw [neg_sub] at h1
  rw [e3]
  linarith [(abs_le.1 e1).2]

/-- The barrier lies between `m^s` and `2 m^s`. -/
theorem barrier_bounds (hs : 0 < s) (hsβ : s ≤ β) {m : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ 1) :
    m ^ s ≤ 2 * m ^ s + (-1) * m ^ β ∧ 2 * m ^ s + (-1) * m ^ β ≤ 2 * m ^ s := by
  have h1 : 0 ≤ m ^ β := by positivity
  have h2 : m ^ β ≤ m ^ s := by
    rcases hm.eq_or_lt with rfl | h
    · rw [Real.zero_rpow hs.ne', Real.zero_rpow (hs.trans_le hsβ).ne']
    · exact Real.rpow_le_rpow_of_exponent_ge h hm1 hsβ
  constructor <;> linarith

/-- Suitable exponents `β` and `ε` exist for every `s ∈ (0, 1)`. -/
theorem exists_boundary_exponents (hs : 0 < s) (hs1 : s < 1) :
    ∃ β ε : ℝ, s < β ∧ β ≤ 1 ∧ β < 2 * s ∧ 0 < ε ∧ ε ≤ 1 - s ∧ ε < 2 * s - β := by
  have h1 : s < min 1 (2 * s) := lt_min hs1 (by linarith)
  obtain ⟨β, h2, h3⟩ := exists_between h1
  have h4 := lt_min_iff.1 h3
  have h5 : 0 < min (1 - s) ((2 * s - β) / 2) := lt_min (by linarith) (by linarith)
  refine ⟨β, _, h2, h4.1.le, h4.2, h5, min_le_left _ _, ?_⟩
  linarith [min_le_right (1 - s) ((2 * s - β) / 2)]

/-! ### Exterior balls -/

/-- **The exterior ball condition with radius `r`**: every boundary point of `Ω` lies on the sphere
of a ball of radius `r` which does not meet `Ω`. -/
def HasUniformExteriorBalls (r : ℝ) (Ω : Set E) : Prop :=
  ∀ b ∈ frontier Ω, ∃ a : E, dist b a = r ∧ Disjoint (ball a r) Ω

/-- The condition with a fixed radius implies the condition without control of the radius. -/
theorem HasUniformExteriorBalls.hasExteriorBalls {r : ℝ} (hr : 0 < r)
    (h : HasUniformExteriorBalls r Ω) : HasExteriorBalls Ω := fun b hb ↦
  let ⟨a, h1, h2⟩ := h b hb
  ⟨a, r, hr, h1, h2⟩

/-- Points of an open set have distance more than `r` to the centre of an exterior ball. -/
theorem lt_dist_of_disjoint_ball (hΩ : IsOpen Ω) {a : E} {r : ℝ} (hr : 0 < r)
    (h : Disjoint (ball a r) Ω) {z : E} (hz : z ∈ Ω) : r < dist z a := by
  have h1 := h.closure_left hΩ
  rw [closure_ball a hr.ne'] at h1
  exact not_le.1 fun h2 ↦ Set.disjoint_left.1 h1 (mem_closedBall.2 h2) hz

/-- **The distance to a ball** near a point outside, compared with the distance to a hyperplane. -/
theorem abs_max_dist_sub_sub_le {r : ℝ} (hr : 0 < r) (a : E) {x : E} (hx : r < dist x a) (y : E) :
    |max (dist (x + y) a - r) 0 -
      max (max (dist x a - r) 0 + inner ℝ ((dist x a)⁻¹ • (x - a)) y) 0| ≤ 1 / r * ‖y‖ ^ 2 := by
  set t := dist x a with ht
  have ht0 : 0 < t := hr.trans hx
  have hn : ‖x - a‖ = t := (dist_eq_norm x a).symm
  set p := inner ℝ (t⁻¹ • (x - a)) y with hp
  have hp' : inner ℝ (x - a) y = t * p := by
    rw [hp, real_inner_smul_left, mul_inv_cancel_left₀ ht0.ne']
  rw [max_eq_left (by linarith : 0 ≤ t - r)]
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  set D := dist (x + y) a with hD
  have hD2 : D ^ 2 = t ^ 2 + 2 * (t * p) + ‖y‖ ^ 2 := by
    rw [hD, dist_eq_norm, add_sub_right_comm, norm_add_sq_real, hn, hp']
  have hp2 : p ^ 2 ≤ ‖y‖ ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> refine le_of_mul_le_mul_left ?_ ht0 <;>
    linarith [abs_le.1 (hn ▸ hp' ▸ abs_real_inner_le_norm (x - a) y)]
  have hlow : t + p ≤ D := le_of_sq_le_sq (by linarith) dist_nonneg
  have hup : 2 * t * (D - (t + p)) ≤ ‖y‖ ^ 2 := by linarith [sq_nonneg (D - t)]
  rw [show D - r - (t - r + p) = D - (t + p) by ring, one_div, inv_mul_eq_div, le_div_iff₀ hr,
    abs_of_nonneg (by linarith)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ D - (t + p)) (by linarith : 0 ≤ t - r)]

/-- The distance to a ball is close to the distance to a hyperplane at every point outside. -/
theorem isHalfSpaceLike_dist_sub {r : ℝ} (hr : 0 < r) (a : E) {x : E} (hx : r < dist x a) :
    IsHalfSpaceLike (1 / r) (fun z ↦ max (dist z a - r) 0) x := by
  have ht0 : 0 < dist x a := hr.trans hx
  refine ⟨(dist x a)⁻¹ • (x - a), ?_, abs_max_dist_sub_sub_le hr a hx⟩
  rw [norm_smul, ← dist_eq_norm, norm_inv, Real.norm_of_nonneg ht0.le, inv_mul_cancel₀ ht0.ne']

/-- The distance to a ball is Lipschitz with constant `1`. -/
theorem lipschitzWith_max_dist_sub (a : E) (r : ℝ) :
    LipschitzWith 1 fun z : E ↦ max (dist z a - r) 0 := by
  simpa [sub_eq_add_neg] using
    ((LipschitzWith.dist_left a).add (LipschitzWith.const (-r))).max_const 0

/-- A nearest point of the complement. -/
theorem exists_mem_frontier_infDist_compl_eq {x : E} (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hne : (Ωᶜ : Set E).Nonempty) : ∃ b ∈ frontier Ω, infDist x Ωᶜ = dist x b := by
  obtain ⟨b, hb, hxb⟩ := hΩ.isClosed_compl.exists_infDist_eq_dist hne x
  refine ⟨b, ⟨?_, by rwa [hΩ.interior_eq]⟩, hxb⟩
  have hpos : 0 < dist x b := dist_pos.2 fun h ↦ hb (h ▸ hx)
  refine closure_mono (disjoint_compl_right_iff_subset.1 (hxb ▸ disjoint_ball_infDist)) ?_
  rw [closure_ball x hpos.ne', mem_closedBall, dist_comm]

/-- A set in the ball `B_R(a)` does not contain some point of the sphere of radius `R`. -/
theorem exists_notMem_dist_eq (hd : 0 < d) {R : ℝ} (hR : 0 ≤ R) {a : E} {Ω : Set E}
    (hΩR : Ω ⊆ ball a R) : ∃ p ∉ Ω, dist p a = R := by
  have := nontrivial_euclidean hd
  obtain ⟨e, he⟩ := exists_norm_eq E hR
  have h1 : dist (a + e) a = R := by rw [dist_eq_norm, add_sub_cancel_left, he]
  exact ⟨a + e, fun h ↦ (mem_ball.1 (hΩR h)).ne h1, h1⟩

/-- Powers with exponent at most one: `(c t)^s ≤ c t^s` for `c ≥ 1`. -/
theorem mul_rpow_le_mul_rpow {c t : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ t) (hs1 : s ≤ 1) :
    (c * t) ^ s ≤ c * t ^ s := by
  rw [Real.mul_rpow (by linarith) ht]
  gcongr
  exact Real.rpow_le_self_of_one_le hc hs1

/-- **The barrier at an exterior ball** `B_r(a)`: a supersolution in the annulus
`r < |z − a| < r + ρ₀` which is comparable to the power `s` of the distance to the ball. -/
private theorem exists_exterior_ball_supersolution (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hl : 0 < lam) (hlL : lam ≤ Lam) {r : ℝ} (hr : 0 < r) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2 ∧ ∀ (k : E → ℝ) (a : E), IsStableKernel (2 * s) lam Lam k →
      ∃ W : E → ℝ, Continuous W ∧ (∀ z, 0 ≤ W z) ∧ (∀ z, r + ρ₀ ≤ dist z a → ρ₀ ^ s ≤ W z) ∧
        (∀ z, W z ≤ 2 * max (dist z a - r) 0 ^ s) ∧ ∀ A F : ℝ, 0 ≤ F → F ≤ A →
          IsNonlocalLowerSuper (2 * s) (linearNonlocal fun _ ↦ k) (fun _ ↦ -F)
            {z | r < dist z a ∧ dist z a < r + ρ₀} fun z ↦ A * W z := by
  have hσ0 : 0 < 2 * s := by linarith
  obtain ⟨β, ε, hsβ, hβ1, hβs, hε, hεs, hεβ⟩ := exists_boundary_exponents hs hs1
  obtain ⟨ρ₀, hρ₀, hρ₀1, hW⟩ := exists_boundary_supersolution (d := d) hd hs hs1 hsβ hβ1 hβs hε hεs
    hεβ (by positivity : 0 ≤ 1 / r) hl hlL
  refine ⟨ρ₀, hρ₀, hρ₀1, fun k a hk ↦ ?_⟩
  set δ : E → ℝ := fun z ↦ max (dist z a - r) 0
  have hδL : LipschitzWith 1 δ := lipschitzWith_max_dist_sub a r
  have hδ0 (z : E) : 0 ≤ δ z := le_max_right _ _
  have hm0 (z : E) : 0 ≤ min (δ z) 1 := le_min (hδ0 z) zero_le_one
  have hmc : Continuous fun z ↦ min (δ z) 1 := hδL.continuous.min continuous_const
  have hWb (z : E) := barrier_bounds hs hsβ.le (hm0 z) (min_le_right (δ z) 1)
  set W : E → ℝ := fun z ↦ 2 * min (δ z) 1 ^ s + (-1) * min (δ z) 1 ^ β
  have hW0 (z : E) : 0 ≤ W z := (Real.rpow_nonneg (hm0 z) s).trans (hWb z).1
  have hWc : Continuous W :=
    (continuous_const.mul (hmc.rpow_const fun _ ↦ .inr hs.le)).add
      (continuous_const.mul (hmc.rpow_const fun _ ↦ .inr (hs.trans hsβ).le))
  refine ⟨W, hWc, hW0, fun z hz ↦ (Real.rpow_le_rpow hρ₀.le (le_min (le_max_of_le_left
    (by linarith)) (by linarith)) hs.le).trans (hWb z).1, fun z ↦ (hWb z).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hm0 z) (min_le_left _ _) hs.le) two_pos.le),
    fun A F hF hFA ↦ ?_⟩
  have hA0 : 0 ≤ A := hF.trans hFA
  have hAWc : Continuous fun z ↦ A * W z := continuous_const.mul hWc
  have key (z : E) (hz : z ∈ {z | r < dist z a ∧ dist z a < r + ρ₀}) :
      (Integrable fun y ↦ secondDiff (fun z ↦ A * W z) z y * k y) ∧
        linearNonlocal (fun _ ↦ k) (fun z ↦ A * W z) z ≤ -F := by
    have hδz : δ z = dist z a - r := max_eq_left (by linarith [hz.1])
    have hz0 : 0 < δ z := by linarith [hz.1]
    have hz1 : δ z ≤ ρ₀ := by linarith [hz.2]
    obtain ⟨i1, e1⟩ := hW k δ z hk hδ0 hδL hz0 hz1 (isHalfSpaceLike_dist_sub hr a hz.1)
    obtain ⟨i2, e2⟩ := linearNonlocal_const_mul_add_const_mul i1 i1 A 0
    simp only [zero_mul, add_zero] at i2 e2
    have h1 : 1 ≤ δ z ^ (-ε) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz0 (by linarith) (by linarith)
    exact ⟨i2, e2.trans_le ((mul_le_mul_of_nonneg_left (e1.trans (neg_le_neg h1)) hA0).trans
      (by linarith))⟩
  refine isNonlocalLowerSuper_linearNonlocal hd hσ0 (by linarith) hl.le hk
    (integrableWeighted_of_abs_le hσ0 hAWc.aestronglyMeasurable (B := A * 2) fun z ↦ ?_)
    (hAWc.lowerSemicontinuous.lowerSemicontinuousOn _) (fun z hz ↦ (key z hz).1)
    fun z hz ↦ (key z hz).2
  rw [abs_of_nonneg (mul_nonneg hA0 (hW0 z))]
  refine mul_le_mul_of_nonneg_left ((hWb z).2.trans ?_) hA0
  linarith [Real.rpow_le_one (hm0 z) (min_le_right (δ z) 1) hs.le]

/-- Away from the origin, powers with exponent in `[0, 2]` are bounded by the minimum of the power
and the square. -/
theorem rpow_le_sq_mul_min {c t q : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ t) (hct : 1 ≤ c * t) (hq : 0 ≤ q)
    (hq2 : q ≤ 2) : t ^ q ≤ c ^ 2 * min (t ^ (2 : ℝ)) (t ^ q) := by
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hc))
  calc t ^ q ≤ (c * t) ^ q := Real.rpow_le_rpow ht (le_mul_of_one_le_left ht hc) hq
    _ ≤ (c * t) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hct hq2
    _ = _ := by rw [Real.rpow_two, Real.rpow_two, mul_pow]

/-- **Boundary growth of subsolutions.** Let `Ω ⊆ B_R(a)` be open with exterior balls of radius `r`,
and let `L u ≥ −F` in `Ω`, `u ≤ 0` outside `Ω`, for an operator `L` of order `2 s` with a
homogeneous kernel. Then `u(x) ≤ C F dist(x, Ωᶜ)^s`, with `C` depending only on `d`, `s`, `λ`, `Λ`,
`r`, `R`. -/
theorem exists_le_infDist_rpow (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hlL : lam ≤ Lam) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : E) (Ω : Set E) (k u : E → ℝ) (F : ℝ), 0 ≤ F → IsOpen Ω →
      Ω ⊆ ball a R → HasUniformExteriorBalls r Ω → IsStableKernel (2 * s) lam Lam k →
      IsNonlocalUpperSub (2 * s) (linearNonlocal fun _ ↦ k) (fun _ ↦ -F) Ω u →
      UpperSemicontinuousOn u (closure Ω) → (∀ x ∉ Ω, u x ≤ 0) →
      ∀ x ∈ Ω, u x ≤ C * F * infDist x Ωᶜ ^ s := by
  have hσ0 : 0 < 2 * s := by linarith
  have hσ : 2 * s < 2 := by linarith
  obtain ⟨ρ₀, hρ₀, -, hW⟩ := exists_exterior_ball_supersolution (d := d) hd hs hs1 hl hlL hr
  obtain ⟨C₁, hC₁, hmax⟩ := exists_le_add_of_isNonlocalUpperSub (d := d) hd hσ0 hσ hl hlL hR
  refine ⟨2 * (C₁ / ρ₀ ^ s + 1), by positivity,
    fun a₀ Ω k u F hF hΩ hΩR hext hk hu huc hout x hx ↦ ?_⟩
  have hI := hk.isNonlocalElliptic hd hσ0 hσ hl.le hlL Ω
  have hT := isTranslationInvariant_linearNonlocal k
  -- the global bound
  have hbd (z : E) : u z ≤ C₁ * F := by
    have h0 : IsNonlocalLowerSuper (2 * s) (linearNonlocal fun _ ↦ k) (fun _ ↦ 0) Ω
        fun _ ↦ (0 : ℝ) :=
      isNonlocalLowerSuper_linearNonlocal hd hσ0 hσ hl.le hk (integrableWeighted_const hσ0 0)
        (continuous_const.lowerSemicontinuous.lowerSemicontinuousOn _)
        (fun x _ ↦ by simp [secondDiff]) fun x _ ↦ by simp [linearNonlocal, secondDiff]
    simpa using hmax a₀ Ω (linearNonlocal fun _ ↦ k) (fun _ ↦ -F) (fun _ ↦ 0) u (fun _ ↦ 0) F hF hΩ
      hΩR hI hT continuousOn_const continuousOn_const (fun _ _ ↦ by linarith) hu h0 huc
      (continuous_const.lowerSemicontinuous.lowerSemicontinuousOn _) hout z
  -- the exterior ball
  obtain ⟨p, hp, -⟩ := exists_notMem_dist_eq hd hR.le hΩR
  obtain ⟨b, hb, hxb⟩ := exists_mem_frontier_infDist_compl_eq hΩ hx ⟨p, hp⟩
  obtain ⟨a, hba, ha⟩ := hext b hb
  have hgt (z : E) (hz : z ∈ Ω) : r < dist z a := lt_dist_of_disjoint_ball hΩ hr ha hz
  obtain ⟨W, hWc, hW0, hWρ, hW2, hsuper⟩ := hW k a hk
  set A : ℝ := (C₁ / ρ₀ ^ s + 1) * F with hA
  have hFA : F ≤ A := le_mul_of_one_le_left hF (le_add_of_nonneg_left (by positivity))
  have hA0 : 0 ≤ A := hF.trans hFA
  set U : Set E := Ω ∩ {z | dist z a < r + ρ₀}
  have hUΩ : U ⊆ Ω := inter_subset_left
  have hAWc : Continuous fun z ↦ A * W z := continuous_const.mul hWc
  have hcomp := (hu.mono hUΩ fun _ _ ↦ le_rfl).le_of_isNonlocalLowerSuper hd hσ0 hσ hl hlL
    (hI.mono hUΩ) hT (hΩ.inter (isOpen_lt (by fun_prop) continuous_const))
    (isBounded_ball.subset (hUΩ.trans hΩR)) continuousOn_const
    ((hsuper A F hF hFA).mono (fun z (hz : z ∈ U) ↦ ⟨hgt z hz.1, hz.2⟩) fun _ _ ↦ le_rfl)
    (huc.mono (closure_mono hUΩ)) (hAWc.lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun z hz ↦ by
      by_cases hzΩ : z ∈ Ω
      · have h1 : r + ρ₀ ≤ dist z a := not_lt.1 fun h ↦ hz ⟨hzΩ, h⟩
        refine (hbd z).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hWρ z h1) hA0))
        have h3 : A * ρ₀ ^ s = C₁ * F + ρ₀ ^ s * F := by
          rw [hA]
          field_simp
        rw [h3]
        exact le_add_of_nonneg_right (by positivity)
      · exact (hout z hzΩ).trans (mul_nonneg hA0 (hW0 z))) x
  have h1 : max (dist x a - r) 0 ≤ infDist x Ωᶜ :=
    max_le (by rw [hxb]; linarith [dist_triangle x b a]) infDist_nonneg
  calc u x ≤ A * (2 * max (dist x a - r) 0 ^ s) :=
        hcomp.trans (mul_le_mul_of_nonneg_left (hW2 x) hA0)
    _ ≤ A * (2 * infDist x Ωᶜ ^ s) := by gcongr
    _ = _ := by rw [hA]; ring

end EllipticRegularity
