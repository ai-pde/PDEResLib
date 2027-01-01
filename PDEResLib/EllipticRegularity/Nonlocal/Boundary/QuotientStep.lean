import PDEResLib.EllipticRegularity.Nonlocal.Boundary.Localization
import PDEResLib.EllipticRegularity.Nonlocal.Boundary.Subsolution

/-!
# Improvement of a lower bound at the boundary
 Let `u ≥ μ δ^s` in the unit ball, in normalized position at a boundary point, for a solution of `L
u = f`, where `f`, `μ L δ^s` and the effect of the negative part of `u − μ δ^s` far away are small.
If `u − μ δ^s ≥ 1/4` at the interior point, then `u ≥ (μ + c) δ^s` in `B_{1/4}`: the interior
Harnack inequality gives a lower bound near the interior point, and the subsolution of
`exists_boundary_subsolution` carries it to the boundary. This is the step of the iteration for the
Hölder continuity of `u/δ^s`.

## Main results

* `isNonlocalPucci_sub_of_integrable`: the difference of a viscosity solution and a function for
  which the operator converges absolutely satisfies the extremal inequalities.
* `exists_quotient_improvement`: the improvement of the lower bound.
-/

open MeasureTheory Metric Set Filter Topology PDEResLib

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ s β ε lam Lam : ℝ} {k f u H : EuclideanSpace ℝ (Fin d) → ℝ}
  {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- **Differences of viscosity solutions and pointwise solutions**: if `L u = f` with `|f| ≤ F` in
the viscosity sense and `|L H| ≤ G` pointwise with absolute convergence, then `u − H` satisfies the
extremal inequalities with the right-hand side `F + G`. -/
theorem isNonlocalPucci_sub_of_integrable (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (hk : IsStableKernel σ lam Lam k) (hΩ : IsOpen Ω) (hu : Continuous u)
    (hsol : IsNonlocalViscSol σ (linearNonlocal fun _ ↦ k) f Ω u) {F G : ℝ}
    (hf : ∀ x ∈ Ω, |f x| ≤ F) (hH : Continuous H) (hHw : IntegrableWeighted σ H)
    (hint : ∀ x ∈ Ω, Integrable fun y ↦ secondDiff H x y * k y)
    (hG : ∀ x ∈ Ω, |linearNonlocal (fun _ ↦ k) H x| ≤ G) :
    IsNonlocalPucciSub σ lam Lam (fun _ ↦ -(F + G)) Ω (fun x ↦ u x - H x) ∧
      IsNonlocalPucciSuper σ lam Lam (fun _ ↦ F + G) Ω fun x ↦ u x - H x := by
  obtain ⟨h1, h2⟩ := isNonlocalViscSol_iff.1 hsol
  have hell := hk.isNonlocalElliptic hd hσ0 hσ hl hlL Ω
  have hT := isTranslationInvariant_linearNonlocal k
  have s1 := (h1.mono Subset.rfl (g := fun _ ↦ -F)
    fun x hx ↦ (abs_le.1 (hf x hx)).1).sub_isNonlocalLowerSuper hd hσ0 hσ hl hlL hell hT hΩ
      continuousOn_const continuousOn_const (isNonlocalLowerSuper_linearNonlocal hd hσ0 hσ hl hk hHw
        (hH.lowerSemicontinuous.lowerSemicontinuousOn _) hint fun x hx ↦ (abs_le.1 (hG x hx)).2)
  have s2 := (isNonlocalUpperSub_linearNonlocal hd hσ0 hσ hl hk hHw
      (hH.upperSemicontinuous.upperSemicontinuousOn _) hint
        fun x hx ↦ (abs_le.1 (hG x hx)).1).sub_isNonlocalLowerSuper hd hσ0 hσ hl hlL hell hT hΩ
    continuousOn_const continuousOn_const (h2.mono Subset.rfl (g := fun _ ↦ F)
      fun x hx ↦ (abs_le.1 (hf x hx)).2)
  have p1 : IsNonlocalPucciSub σ lam Lam (fun _ ↦ -F - G) Ω (fun x ↦ u x - H x) :=
    ⟨s1.1, (hu.sub hH).continuousOn, s1.2.2⟩
  have p2 : IsNonlocalPucciSub σ lam Lam (fun _ ↦ -G - F) Ω (fun x ↦ H x - u x) :=
    ⟨s2.1, (hH.sub hu).continuousOn, s2.2.2⟩
  have p3 := p2.neg
  simp only [neg_sub] at p3
  exact ⟨p1.mono Subset.rfl fun x _ ↦ by linarith, p3.mono Subset.rfl fun x _ ↦ by linarith⟩

/-- Powers of the distance function of a boundary chart satisfy the integrability condition. -/
theorem IsBoundaryChart.integrableWeighted_rpow {δ : E → ℝ} {x₁ : E} (hδ : IsBoundaryChart δ x₁)
    (hs : 0 < s) : IntegrableWeighted (2 * s) fun z ↦ δ z ^ s :=
  integrableWeighted_of_growth hs (hδ.lipschitz.continuous.rpow_const fun _ ↦ .inr hs.le) (M := 1)
    fun z ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (hδ.nonneg z) s), one_mul]
      exact Real.rpow_le_rpow (hδ.nonneg z) (by linarith [hδ.le_norm z]) hs.le

/-- **The lower bound near the interior point**: a solution `u` of `L u = f` which is above a
function `H` with small `L H`, and is away from `H` at the interior point, is away from `H` near the
interior point, by the Harnack inequality. -/
private theorem exists_le_mul_sub_near (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k δ f u H : E → ℝ) (x₁ : E) (η : ℝ), 0 ≤ η →
      IsStableKernel (2 * s) lam Lam k → IsBoundaryChart δ x₁ → Continuous u → Continuous H →
      IntegrableWeighted (2 * s) H →
      IsNonlocalViscSol (2 * s) (linearNonlocal fun _ ↦ k) f ({x | 0 < δ x} ∩ ball 0 1) u →
      (∀ x, 0 < δ x → ‖x‖ < 1 → |f x| ≤ η * δ x ^ (-ε)) →
      (∀ x, 0 < δ x → ‖x‖ < 3 / 4 → (Integrable fun y ↦ secondDiff H x y * k y) ∧
        |linearNonlocal (fun _ ↦ k) H x| ≤ η * δ x ^ (-ε) + η) →
      (∀ z, H z ≤ u z) → 1 / 4 ≤ u x₁ - H x₁ →
      ∀ z, ‖z - x₁‖ ≤ 1 / 16 → 1 / 4 ≤ C * (u z - H z + 9 * η) := by
  have hσ0 : 0 < 2 * s := by linarith
  have hσ : 2 * s < 2 := by linarith
  obtain ⟨C, hC, hHar⟩ := exists_apply_le_mul_apply_add_of_isNonlocalPucci (d := d) hd hl hlL hσ0
  refine ⟨C, hC, fun k δ f u H x₁ η hη hk hδ hu hHc hHw hsol hf hLH hle hx₁ z hz ↦ ?_⟩
  have hB (x : E) (hx : x ∈ ball z (3 / 16)) : 1 / 4 ≤ δ x ∧ ‖x‖ < 3 / 4 := by
    rw [mem_ball, dist_eq_norm] at hx
    have h1 : ‖x - x₁‖ ≤ ‖x - z‖ + ‖z - x₁‖ := norm_sub_le_norm_sub_add_norm_sub x z x₁
    exact ⟨by linarith [hδ.half_sub_le x],
      by linarith [norm_le_norm_add_norm_sub' x x₁, hδ.norm_le]⟩
  have hX4 (x : E) (hx : x ∈ ball z (3 / 16)) : η * δ x ^ (-ε) ≤ η * 4 := by
    refine mul_le_mul_of_nonneg_left ?_ hη
    calc δ x ^ (-ε) ≤ (1 / 4) ^ (-ε) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) (hB x hx).1 (by linarith)
      _ ≤ (1 / 4) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ = 4 := by rw [Real.rpow_neg_one]; norm_num
  have h0 (x : E) (hx : x ∈ ball z (3 / 16)) : 0 < δ x := by linarith [(hB x hx).1]
  have h1 (x : E) (hx : x ∈ ball z (3 / 16)) : ‖x‖ < 1 := by linarith [(hB x hx).2]
  obtain ⟨p1, p2⟩ := isNonlocalPucci_sub_of_integrable hd hσ0 hσ hl.le hlL hk isOpen_ball hu
    (IsNonlocalViscSol.mono hsol fun x hx ↦ ⟨h0 x hx, mem_ball_zero_iff.2 (h1 x hx)⟩)
    (F := 4 * η) (G := 5 * η) (fun x hx ↦ by linarith [hf x (h0 x hx) (h1 x hx), hX4 x hx]) hHc hHw
    (fun x hx ↦ (hLH x (h0 x hx) (hB x hx).2).1)
    fun x hx ↦ by linarith [(hLH x (h0 x hx) (hB x hx).2).2, hX4 x hx]
  rw [← mul_one (3 / 16 : ℝ)] at p1 p2
  have hη9 : ((3 : ℝ) / 16) ^ (2 * s) * (4 * η + 5 * η) ≤ 9 * η := by
    have := mul_le_of_le_one_left (by linarith : 0 ≤ 9 * η)
      (Real.rpow_le_one (by norm_num) (by norm_num) hσ0.le : ((3 : ℝ) / 16) ^ (2 * s) ≤ 1)
    linarith
  have h2 := hHar (2 * s) le_rfl hσ (9 * η) (fun y ↦ u (z + (3 / 16 : ℝ) • y) -
    H (z + (3 / 16 : ℝ) • y)) (by positivity)
    ((p1.comp_affine hσ0.le (by norm_num)).mono Subset.rfl fun x _ ↦ by linarith)
    ((p2.comp_affine hσ0.le (by norm_num)).mono Subset.rfl fun x _ ↦ hη9)
    (fun y ↦ sub_nonneg.2 (hle _)) ((16 / 3 : ℝ) • (x₁ - z)) (by
      rw [mem_ball_zero_iff, norm_smul, norm_sub_rev, Real.norm_of_nonneg (by norm_num)]
      linarith)
  norm_num [smul_smul] at h2
  linarith

/-- **Comparison with the subsolution**: if `u` is above `H` and above `H + t` near the interior
point, then `u` is above `H + t g` for the subsolution `g` of the boundary estimate. -/
private theorem add_mul_subsolution_le (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hε : 0 < ε)
    (hl : 0 < lam) (hlL : lam ≤ Lam) {k δ f u g H : E → ℝ} {x₁ : E} {η t c₀ B : ℝ} (hη : 0 ≤ η)
    (ht : 0 ≤ t) (hηt : 3 * η ≤ t * c₀) (hk : IsStableKernel (2 * s) lam Lam k)
    (hδ : IsBoundaryChart δ x₁) (hu : Continuous u) (hH : Continuous H)
    (hHw : IntegrableWeighted (2 * s) H) (hfc : ContinuousOn f ({x | 0 < δ x} ∩ ball 0 1))
    (hsol : IsNonlocalViscSol (2 * s) (linearNonlocal fun _ ↦ k) f ({x | 0 < δ x} ∩ ball 0 1) u)
    (hf : ∀ x, 0 < δ x → ‖x‖ < 1 → |f x| ≤ η * δ x ^ (-ε))
    (hLH : ∀ x, 0 < δ x → ‖x‖ < 3 / 4 → (Integrable fun y ↦ secondDiff H x y * k y) ∧
      |linearNonlocal (fun _ ↦ k) H x| ≤ η * δ x ^ (-ε) + η) (hle : ∀ z, H z ≤ u z)
    (hnear : ∀ z, ‖z - x₁‖ ≤ 1 / 16 → t ≤ u z - H z) (hgc : Continuous g)
    (hgB : ∀ z, |g z| ≤ B) (hg1 : ∀ z, g z ≤ 1) (hgδ : ∀ z, δ z = 0 → g z ≤ 0)
    (hgfar : ∀ z, 1 / 2 ≤ ‖z‖ → 1 / 16 ≤ ‖z - x₁‖ → g z ≤ 0)
    (hgL : ∀ x, 0 < δ x → ‖x‖ < 1 → 1 / 16 ≤ ‖x - x₁‖ →
      (Integrable fun y ↦ secondDiff g x y * k y) ∧
        c₀ * δ x ^ (-ε) ≤ linearNonlocal (fun _ ↦ k) g x) (z : E) :
    1 * H z + t * g z ≤ u z := by
  have hσ0 : 0 < 2 * s := by linarith
  have hσ : 2 * s < 2 := by linarith
  have hGc : Continuous fun z ↦ 1 * H z + t * g z := by fun_prop
  set U : Set E := {x | 0 < δ x} ∩ (ball 0 (3 / 4) ∩ {x | 1 / 16 < ‖x - x₁‖})
  have hUD : U ⊆ {x | 0 < δ x} ∩ ball 0 1 :=
    fun x hx ↦ ⟨hx.1, ball_subset_ball (by norm_num) hx.2.1⟩
  have hGU (x : E) (hx : x ∈ U) :
      (Integrable fun y ↦ secondDiff (fun z ↦ 1 * H z + t * g z) x y * k y) ∧
        f x ≤ linearNonlocal (fun _ ↦ k) (fun z ↦ 1 * H z + t * g z) x := by
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 (hUD hx).2
    obtain ⟨a1, a2⟩ := hLH x hx.1 (mem_ball_zero_iff.1 hx.2.1)
    obtain ⟨b1, b2⟩ := hgL x hx.1 hx1 (le_of_lt hx.2.2)
    obtain ⟨c1, c2⟩ := linearNonlocal_const_mul_add_const_mul a1 b1 1 t
    refine ⟨c1, ?_⟩
    have hX : 1 ≤ δ x ^ (-ε) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1
      ((hδ.le_norm x).trans hx1.le) (by linarith)
    rw [c2]
    linarith [(abs_le.1 (hf x hx.1 hx1)).2, (abs_le.1 a2).1, mul_le_mul_of_nonneg_left b2 ht,
      mul_le_mul_of_nonneg_left hX hη,
      mul_le_mul_of_nonneg_right hηt (by linarith : 0 ≤ δ x ^ (-ε))]
  refine (isNonlocalUpperSub_linearNonlocal hd hσ0 hσ hl.le hk ((hHw.const_mul 1).add
    ((integrableWeighted_of_abs_le hσ0 hgc.aestronglyMeasurable hgB).const_mul t))
    (hGc.upperSemicontinuous.upperSemicontinuousOn _) (fun x hx ↦ (hGU x hx).1)
    fun x hx ↦ (hGU x hx).2).le_of_isNonlocalLowerSuper hd hσ0 hσ hl hlL
    (hk.isNonlocalElliptic hd hσ0 hσ hl.le hlL U) (isTranslationInvariant_linearNonlocal k)
    ((isOpen_lt continuous_const hδ.lipschitz.continuous).inter
      (isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))))
    (isBounded_ball.subset fun x hx ↦ hx.2.1) (hfc.mono hUD)
    ((isNonlocalViscSol_iff.1 hsol).2.mono hUD fun _ _ ↦ le_rfl)
    (hGc.upperSemicontinuous.upperSemicontinuousOn _)
    (hu.lowerSemicontinuous.lowerSemicontinuousOn _) (fun z hz ↦ ?_) z
  by_cases h1 : ‖z - x₁‖ ≤ 1 / 16
  · linarith [hnear z h1, mul_le_mul_of_nonneg_left (hg1 z) ht]
  push Not at h1
  have h3 : g z ≤ 0 := by
    by_cases h2 : 0 < δ z
    · refine hgfar z (le_of_not_gt fun h ↦ hz ⟨h2, mem_ball_zero_iff.2 ?_, h1⟩) h1.le
      linarith
    · exact hgδ z (le_antisymm (not_lt.1 h2) (hδ.nonneg z))
  linarith [hle z, mul_nonpos_of_nonneg_of_nonpos ht h3]

/-- **Improvement of the lower bound.** There are `c, η > 0` such that for solutions of `L u = f` in
`{δ > 0} ∩ B_1` with `u = 0` where `δ = 0`: if `|f|` and `|μ L δ^s|` are at most `η δ^{−ε}` in
`B_1`, `u ≥ μ δ^s` in `B_1`, the function `w = (μ δ^s − u)₊` satisfies `L w ≤ η` in `B_{3/4}`, and
`u − μ δ^s ≥ 1/4` at the interior point, then `u ≥ (μ + c) δ^s` in `B_{1/4}`. -/
theorem exists_quotient_improvement (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hsβ : s < β)
    (hβ1 : β ≤ 1) (hβs : β < 2 * s) (hε : 0 < ε) (hεs : ε ≤ 1 - s) (hεβ : ε < 2 * s - β)
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ (k δ f u : E → ℝ) (x₁ : E) (μ : ℝ),
      IsStableKernel (2 * s) lam Lam k → IsBoundaryChart δ x₁ → Continuous u →
      ContinuousOn f ({x | 0 < δ x} ∩ ball 0 1) →
      IsNonlocalViscSol (2 * s) (linearNonlocal fun _ ↦ k) f ({x | 0 < δ x} ∩ ball 0 1) u →
      (∀ x, 0 < δ x → ‖x‖ < 1 → |f x| ≤ η * δ x ^ (-ε)) →
      (∀ x, 0 < δ x → ‖x‖ < 1 →
        |μ * linearNonlocal (fun _ ↦ k) (fun z ↦ δ z ^ s) x| ≤ η * δ x ^ (-ε)) →
      (∀ z, δ z = 0 → u z = 0) → (∀ z, ‖z‖ < 1 → μ * δ z ^ s ≤ u z) →
      IntegrableWeighted (2 * s) (fun z ↦ max (μ * δ z ^ s - u z) 0) →
      (∀ x, ‖x‖ < 3 / 4 →
        (Integrable fun y ↦ secondDiff (fun z ↦ max (μ * δ z ^ s - u z) 0) x y * k y) ∧
          linearNonlocal (fun _ ↦ k) (fun z ↦ max (μ * δ z ^ s - u z) 0) x ≤ η) →
      1 / 4 ≤ u x₁ - μ * δ x₁ ^ s →
      ∀ z, ‖z‖ < 1 / 4 → (μ + c) * δ z ^ s ≤ u z := by
  have hσ : 2 * s < 2 := by linarith
  obtain ⟨c₀, hc₀, hsubsol⟩ := exists_boundary_subsolution (d := d) hd hs hs1 hsβ hβ1 hβs hε hεs hεβ
    hl hlL
  obtain ⟨C, hC, hnear⟩ := exists_le_mul_sub_near (d := d) hd hs hs1 hε (by linarith) hl hlL
  obtain ⟨c₁, C₁, hc₁, hC₁, hpow⟩ := exists_linearNonlocal_rpow_bounds (d := d) hd hs hs1 hsβ hβ1
    hβs hε hεs zero_le_one hl hlL
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / (8 * C) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  set η := min (t / 9) (t * c₀ / 3)
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : 9 * η ≤ t := by linarith [min_le_left (t / 9) (t * c₀ / 3)]
  have hη2 : 3 * η ≤ t * c₀ := by linarith [min_le_right (t / 9) (t * c₀ / 3)]
  refine ⟨t * c₀, η, by positivity, hη0,
    fun k δ f u x₁ μ hk hδ hu hfc hsol hf hμ hu0 hle hw hwt hx₁ z hz ↦ ?_⟩
  set φ : E → ℝ := fun z ↦ δ z ^ s
  set w : E → ℝ := fun z ↦ max (μ * φ z - u z) 0
  have hφc : Continuous φ := hδ.lipschitz.continuous.rpow_const fun _ ↦ .inr hs.le
  have hw0 (z : E) : 0 ≤ w z := le_max_right _ _
  have hwz (z : E) (hz : ‖z‖ < 1) : w z = 0 := max_eq_right (by linarith [hle z hz])
  -- the comparison function without the subsolution
  set H : E → ℝ := fun z ↦ μ * φ z + (-1) * w z with hH
  have hHc : Continuous H := by fun_prop
  have hHw : IntegrableWeighted (2 * s) H :=
    ((hδ.integrableWeighted_rpow hs).const_mul μ).add (hw.const_mul (-1))
  have hHu (z : E) : H z ≤ u z := by linarith [le_max_left (μ * φ z - u z) 0]
  have hLH (x : E) (hx : 0 < δ x) (hx3 : ‖x‖ < 3 / 4) :
      (Integrable fun y ↦ secondDiff H x y * k y) ∧
        |linearNonlocal (fun _ ↦ k) H x| ≤ η * δ x ^ (-ε) + η := by
    have hx1 : ‖x‖ < 1 := by linarith
    obtain ⟨i, e⟩ := linearNonlocal_const_mul_add_const_mul
      (hk.integrable_mul hσ.le hl.le (hpow k δ x hk hδ.nonneg hδ.lipschitz hx
        ((hδ.le_norm x).trans hx1.le) (hδ.halfSpace x hx hx1)).1
        (aestronglyMeasurable_secondDiff hφc.aestronglyMeasurable x)) (hwt x hx3).1 μ (-1)
    have hLw : 0 ≤ linearNonlocal (fun _ ↦ k) w x := integral_nonneg fun y ↦ mul_nonneg (by
      rw [secondDiff, hwz x hx1]
      linarith [hw0 (x + y), hw0 (x - y)]) (hk.nonneg hσ.le hl.le y)
    have h1 := abs_le.1 (hμ x hx hx1)
    refine ⟨i, ?_⟩
    rw [e, abs_le]
    constructor <;> linarith [(hwt x hx3).2]
  have h2 : 1 / 4 ≤ u x₁ - H x₁ := by
    simp only [hH, hwz x₁ (by linarith [hδ.norm_le])]
    linarith
  obtain ⟨g, hgc, ⟨B, hgB⟩, hg1, hgδ, hgfar, hgnear, hgL⟩ := hsubsol k δ x₁ hk hδ
  have h1 := add_mul_subsolution_le hd hs hs1 hε hl hlL hη0.le ht0.le hη2 hk hδ hu hHc hHw hfc hsol
    hf hLH hHu (fun z hz ↦ by
      have h3 := hnear k δ f u H x₁ η hη0.le hk hδ hu hHc hHw hsol hf hLH hHu h2 z hz
      have h4 : C * (2 * t) = 1 / 4 := by rw [ht]; field_simp; norm_num
      rw [← h4] at h3
      linarith [le_of_mul_le_mul_left h3 hC]) hgc hgB hg1 hgδ hgfar hgL z
  simp only [hH, hwz z (by linarith)] at h1
  linarith [mul_le_mul_of_nonneg_left (hgnear z hz) ht0.le]

end EllipticRegularity
