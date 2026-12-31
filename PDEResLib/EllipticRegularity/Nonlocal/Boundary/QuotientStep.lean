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
  have g1 : IsNonlocalLowerSuper σ (linearNonlocal fun _ ↦ k) (fun _ ↦ G) Ω H :=
    isNonlocalLowerSuper_linearNonlocal hd hσ0 hσ hl hk hHw
      (hH.lowerSemicontinuous.lowerSemicontinuousOn _) hint fun x hx ↦ (abs_le.1 (hG x hx)).2
  have g2 : IsNonlocalUpperSub σ (linearNonlocal fun _ ↦ k) (fun _ ↦ -G) Ω H :=
    isNonlocalUpperSub_linearNonlocal hd hσ0 hσ hl hk hHw
      (hH.upperSemicontinuous.upperSemicontinuousOn _) hint fun x hx ↦ (abs_le.1 (hG x hx)).1
  have s1 := (h1.mono Subset.rfl (g := fun _ ↦ -F)
    fun x hx ↦ (abs_le.1 (hf x hx)).1).sub_isNonlocalLowerSuper hd hσ0 hσ hl hlL hell hT hΩ
      continuousOn_const continuousOn_const g1
  have s2 := g2.sub_isNonlocalLowerSuper hd hσ0 hσ hl hlL hell hT hΩ continuousOn_const
    continuousOn_const (h2.mono Subset.rfl (g := fun _ ↦ F) fun x hx ↦ (abs_le.1 (hf x hx)).2)
  have p1 : IsNonlocalPucciSub σ lam Lam (fun _ ↦ -F - G) Ω (fun x ↦ u x - H x) :=
    ⟨s1.1, (hu.sub hH).continuousOn, s1.2.2⟩
  have p2 : IsNonlocalPucciSub σ lam Lam (fun _ ↦ -G - F) Ω (fun x ↦ H x - u x) :=
    ⟨s2.1, (hH.sub hu).continuousOn, s2.2.2⟩
  refine ⟨p1.mono Subset.rfl fun x _ ↦ by linarith, ?_⟩
  have p3 := p2.neg
  simp only [neg_sub] at p3
  exact p3.mono Subset.rfl fun x _ ↦ by linarith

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
  have hσ0 : 0 < 2 * s := by linarith
  have hσ : 2 * s < 2 := by linarith
  obtain ⟨c₀, hc₀, hsubsol⟩ := exists_boundary_subsolution (d := d) hd hs hs1 hsβ hβ1 hβs hε hεs hεβ
    hl hlL
  obtain ⟨C, hC, hHar⟩ := exists_apply_le_mul_apply_add_of_isNonlocalPucci (d := d) hd hl hlL hσ0
  obtain ⟨c₁, C₁, hc₁, hC₁, hpow⟩ := exists_linearNonlocal_rpow_bounds (d := d) hd hs hs1 hsβ hβ1
    hβs
    hε hεs zero_le_one hl hlL
  set t := 1 / (8 * C) with ht
  have ht0 : 0 < t := by positivity
  set η := min (t / 9) (t * c₀ / 3) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : 9 * η ≤ t := by linarith [min_le_left (t / 9) (t * c₀ / 3)]
  have hη2 : 3 * η ≤ t * c₀ := by linarith [min_le_right (t / 9) (t * c₀ / 3)]
  refine ⟨t * c₀, η, by positivity, hη0,
    fun k δ f u x₁ μ hk hδ hu hfc hsol hf hμ hu0 hle hw hwt hx₁ ↦ ?_⟩
  set φ : E → ℝ := fun z ↦ δ z ^ s with hφ
  set w : E → ℝ := fun z ↦ max (μ * φ z - u z) 0 with hwdef
  set D : Set E := {x | 0 < δ x} ∩ ball 0 1 with hD
  have hδc := hδ.lipschitz.continuous
  have hφc : Continuous φ := hδc.rpow_const fun _ ↦ Or.inr hs.le
  have hφ0 : ∀ z, 0 ≤ φ z := fun z ↦ Real.rpow_nonneg (hδ.nonneg z) s
  have hwc : Continuous w := ((continuous_const.mul hφc).sub hu).max continuous_const
  have hw0 : ∀ z, 0 ≤ w z := fun z ↦ le_max_right _ _
  have hwge : ∀ z, μ * φ z - u z ≤ w z := fun z ↦ le_max_left _ _
  have hwz : ∀ z, ‖z‖ < 1 → w z = 0 := fun z hz ↦ max_eq_right (by linarith [hle z hz])
  have hφw : IntegrableWeighted (2 * s) φ :=
    integrableWeighted_of_growth hs hφc (M := 1) fun z ↦ by
      rw [abs_of_nonneg (hφ0 z), one_mul]
      exact Real.rpow_le_rpow (hδ.nonneg z) (by linarith [hδ.le_norm z]) hs.le
  have hX1 : ∀ x, 0 < δ x → ‖x‖ < 1 → 1 ≤ δ x ^ (-ε) := fun x hx hx1 ↦
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx ((hδ.le_norm x).trans hx1.le) (by linarith)
  -- the operator on `φ`
  have iφ : ∀ x, 0 < δ x → ‖x‖ < 1 → Integrable fun y ↦ secondDiff φ x y * k y := fun x hx hx1 ↦
    hk.integrable_mul hσ.le hl.le (hpow k δ x hk hδ.nonneg hδ.lipschitz hx
      ((hδ.le_norm x).trans hx1.le) (hδ.halfSpace x hx hx1)).1
      (aestronglyMeasurable_secondDiff hφc.aestronglyMeasurable x)
  -- the comparison function without the subsolution
  set H : E → ℝ := fun z ↦ μ * φ z + (-1) * w z with hH
  have hHc : Continuous H := (continuous_const.mul hφc).add (continuous_const.mul hwc)
  have hHw : IntegrableWeighted (2 * s) H := (hφw.const_mul μ).add (hw.const_mul (-1))
  have hHint : ∀ x, 0 < δ x → ‖x‖ < 3 / 4 → (Integrable fun y ↦ secondDiff H x y * k y) ∧
      linearNonlocal (fun _ ↦ k) H x = μ * linearNonlocal (fun _ ↦ k) φ x +
        (-1) * linearNonlocal (fun _ ↦ k) w x := fun x hx hx1 ↦
    linearNonlocal_const_mul_add_const_mul (iφ x hx (by linarith)) (hwt x hx1).1 μ (-1)
  have hLw : ∀ x, ‖x‖ < 3 / 4 → 0 ≤ linearNonlocal (fun _ ↦ k) w x := fun x hx ↦
    integral_nonneg fun y ↦ mul_nonneg (by
      rw [secondDiff, hwz x (by linarith)]
      linarith [hw0 (x + y), hw0 (x - y)]) (hk.nonneg hσ.le hl.le y)
  -- the lower bound near the interior point
  have hnear : ∀ z, ‖z - x₁‖ ≤ 1 / 16 → t ≤ u z - H z := fun z hz ↦ by
    have hB : ∀ x ∈ ball z (3 / 16), 1 / 4 ≤ δ x ∧ ‖x‖ < 3 / 4 := fun x hx ↦ by
      rw [mem_ball, dist_eq_norm] at hx
      have h1 : ‖x - x₁‖ ≤ ‖x - z‖ + ‖z - x₁‖ := norm_sub_le_norm_sub_add_norm_sub x z x₁
      refine ⟨by linarith [hδ.half_sub_le x], ?_⟩
      linarith [norm_le_norm_add_norm_sub' x x₁, hδ.norm_le]
    have hX4 : ∀ x ∈ ball z (3 / 16), δ x ^ (-ε) ≤ 4 := fun x hx ↦ by
      calc δ x ^ (-ε) ≤ (1 / 4) ^ (-ε) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) (hB x hx).1 (by linarith)
        _ ≤ (1 / 4) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        _ = 4 := by rw [Real.rpow_neg_one]; norm_num
    have hBD : ball z (3 / 16) ⊆ D := fun x hx ↦
      ⟨(by norm_num : (0 : ℝ) < 1 / 4).trans_le (hB x hx).1, mem_ball_zero_iff.2 (by linarith [(hB
        x hx).2])⟩
    have hsolB : IsNonlocalViscSol (2 * s) (linearNonlocal fun _ ↦ k) f (ball z (3 / 16)) u := by
      obtain ⟨a1, a2⟩ := isNonlocalViscSol_iff.1 hsol
      exact isNonlocalViscSol_iff.2 ⟨a1.mono hBD fun _ _ ↦ le_rfl, a2.mono hBD fun _ _ ↦ le_rfl⟩
    obtain ⟨p1, p2⟩ := isNonlocalPucci_sub_of_integrable hd hσ0 hσ hl.le hlL hk isOpen_ball hu hsolB
      (F := 4 * η) (G := 5 * η) (fun x hx ↦ by
        have h1 := hf x (hBD hx).1 (mem_ball_zero_iff.1 (hBD hx).2)
        linarith [mul_le_mul_of_nonneg_left (hX4 x hx) hη0.le]) hHc hHw
      (fun x hx ↦ (hHint x (hBD hx).1 (hB x hx).2).1) fun x hx ↦ by
        rw [(hHint x (hBD hx).1 (hB x hx).2).2]
        have h1 := abs_le.1 (hμ x (hBD hx).1 (mem_ball_zero_iff.1 (hBD hx).2))
        have h2 := mul_le_mul_of_nonneg_left (hX4 x hx) hη0.le
        have h3 := hLw x (hB x hx).2
        have h4 := (hwt x (hB x hx).2).2
        rw [abs_le]
        constructor <;> linarith
    have e16 : ball z (3 / 16) = ball z (3 / 16 * 1) := by rw [mul_one]
    rw [e16] at p1 p2
    have q1 := p1.comp_affine hσ0.le (by norm_num)
    have q2 := p2.comp_affine hσ0.le (by norm_num)
    have hr1 : ((3 : ℝ) / 16) ^ (2 * s) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) hσ0.le
    have hη9 : ((3 : ℝ) / 16) ^ (2 * s) * (4 * η + 5 * η) ≤ 9 * η := by
      have := mul_le_mul_of_nonneg_right hr1 (by linarith : 0 ≤ 9 * η)
      linarith
    have h1 := hHar (2 * s) le_rfl hσ (9 * η) (fun y ↦ u (z + (3 / 16 : ℝ) • y) -
      H (z + (3 / 16 : ℝ) • y)) (by positivity) (q1.mono Subset.rfl fun x _ ↦ by linarith)
      (q2.mono Subset.rfl fun x _ ↦ hη9) (fun y ↦ by
        simp only [hH]
        linarith [hwge (z + (3 / 16 : ℝ) • y)]) ((16 / 3 : ℝ) • (x₁ - z)) (by
          rw [mem_ball_zero_iff, norm_smul, norm_sub_rev, Real.norm_of_nonneg (by norm_num)]
          linarith)
    simp only [smul_zero, add_zero, smul_smul] at h1
    norm_num at h1
    have h2 : 1 / 4 ≤ u x₁ - H x₁ := by
      simp only [hH, hwz x₁ (by linarith [hδ.norm_le])]
      linarith
    have h3 : 1 / 4 ≤ C * (u z - H z + 9 * η) := by linarith
    have h4 : C * (2 * t) = 1 / 4 := by rw [ht]; field_simp; norm_num
    have h5 : 2 * t ≤ u z - H z + 9 * η := by
      rw [← h4] at h3
      exact le_of_mul_le_mul_left h3 hC
    linarith
  -- the comparison
  obtain ⟨g, hgc, ⟨B, hgB⟩, hg1, hgδ, hgfar, hgnear, hgL⟩ := hsubsol k δ x₁ hk hδ
  set G : E → ℝ := fun z ↦ 1 * H z + t * g z with hG
  have hGc : Continuous G := (continuous_const.mul hHc).add (continuous_const.mul hgc)
  set U : Set E := {x | 0 < δ x} ∩ (ball 0 (3 / 4) ∩ {x | 1 / 16 < ‖x - x₁‖}) with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const hδc).inter
    (isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop)))
  have hUD : U ⊆ D := fun x hx ↦ ⟨hx.1, ball_subset_ball (by norm_num) hx.2.1⟩
  have hGU : ∀ x ∈ U, (Integrable fun y ↦ secondDiff G x y * k y) ∧
      f x ≤ linearNonlocal (fun _ ↦ k) G x := fun x hx ↦ by
    have hx3 : ‖x‖ < 3 / 4 := mem_ball_zero_iff.1 hx.2.1
    have hx1 : ‖x‖ < 1 := by linarith
    obtain ⟨a1, a2⟩ := hHint x hx.1 hx3
    obtain ⟨b1, b2⟩ := hgL x hx.1 hx1 (le_of_lt hx.2.2)
    obtain ⟨c1, c2⟩ := linearNonlocal_const_mul_add_const_mul a1 b1 1 t
    refine ⟨c1, ?_⟩
    rw [c2, a2]
    have h1 := (abs_le.1 (hf x hx.1 hx1)).2
    have h2 := (abs_le.1 (hμ x hx.1 hx1)).1
    have h3 := (hwt x hx3).2
    have h4 := mul_le_mul_of_nonneg_left b2 ht0.le
    have h5 := mul_le_mul_of_nonneg_left (hX1 x hx.1 hx1) hη0.le
    have h6 := mul_le_mul_of_nonneg_right hη2 (by linarith [hX1 x hx.1 hx1] : 0 ≤ δ x ^ (-ε))
    linarith
  have hGs : IsNonlocalUpperSub (2 * s) (linearNonlocal fun _ ↦ k) f U G :=
    isNonlocalUpperSub_linearNonlocal hd hσ0 hσ hl.le hk
      ((hHw.const_mul 1).add
        ((integrableWeighted_of_abs_le hσ0 hgc.aestronglyMeasurable hgB).const_mul t))
      (hGc.upperSemicontinuous.upperSemicontinuousOn _) (fun x hx ↦ (hGU x hx).1)
      fun x hx ↦ (hGU x hx).2
  have huU := (isNonlocalViscSol_iff.1 hsol).2.mono hUD (g := f) fun _ _ ↦ le_rfl
  have hcomp := hGs.le_of_isNonlocalLowerSuper hd hσ0 hσ hl hlL
    (hk.isNonlocalElliptic hd hσ0 hσ hl.le hlL U) (isTranslationInvariant_linearNonlocal k) hUo
    (isBounded_ball.subset fun x hx ↦ hx.2.1) (hfc.mono hUD) huU
    (hGc.upperSemicontinuous.upperSemicontinuousOn _) (hu.lowerSemicontinuous.lowerSemicontinuousOn
      _)
    fun z hz ↦ by
      have hHu : H z ≤ u z := by
        simp only [hH]
        linarith [hwge z]
      simp only [hG]
      by_cases h1 : ‖z - x₁‖ ≤ 1 / 16
      · have h2 := hnear z h1
        have h3 := mul_le_mul_of_nonneg_left (hg1 z) ht0.le
        linarith
      push Not at h1
      by_cases h2 : 0 < δ z
      · have h3 : 3 / 4 ≤ ‖z‖ := by
          by_contra! h
          exact hz ⟨h2, mem_ball_zero_iff.2 h, h1⟩
        linarith [mul_nonpos_of_nonneg_of_nonpos ht0.le (hgfar z (by linarith) h1.le)]
      · have h3 : δ z = 0 := le_antisymm (not_lt.1 h2) (hδ.nonneg z)
        linarith [mul_nonpos_of_nonneg_of_nonpos ht0.le (hgδ z h3)]
  intro z hz
  have h1 := hcomp z
  simp only [hG, hH, hwz z (by linarith)] at h1
  have h2 := mul_le_mul_of_nonneg_left (hgnear z hz) ht0.le
  linarith

end EllipticRegularity
