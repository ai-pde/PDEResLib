import PDEResLib.EllipticRegularity.Nonlocal.ViscosityDirichlet.BoundaryBarrier
import PDEResLib.EllipticRegularity.Nonlocal.ViscosityDirichlet.Comparison
import PDEResLib.EllipticRegularity.Nonlocal.ViscosityDirichlet.Perron

/-!
# The Dirichlet problem for nonlocal viscosity solutions
 Existence and uniqueness for `I u = f` in `Ω`, `u = g` outside `Ω`, for a translation invariant
elliptic nonlocal operator `I`, a bounded open set `Ω` with the exterior ball condition, `f` bounded
and continuous in `Ω`, and `g` bounded and continuous. The solution is continuous on the whole
space.

## Main definitions

* `HasExteriorBalls Ω`: every boundary point of `Ω` lies on a ball which does not meet `Ω`.

## Main results

* `exists_isNonlocalLowerSuper_barrier`: a supersolution above `g` with value close to `g(b)` at
  `b`.
* `existsUnique_isNonlocalViscSol`: existence and uniqueness for the Dirichlet problem.
* `existsUnique_isNonlocalViscSol_of_modulus`: the same for operators which almost commute with
  translations.

## References

* M. G. Crandall, H. Ishii, P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. 27 (1992), Section 4.
* G. Barles, C. Imbert, *Second-order elliptic integro-differential equations: viscosity solutions'
  theory revisited*, Ann. Inst. H. Poincaré Anal. Non Linéaire 25 (2008).
-/

open MeasureTheory Metric Set Filter Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam Lam : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {I : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f g : EuclideanSpace ℝ (Fin d) → ℝ}

/-- **The exterior ball condition**: every boundary point of `Ω` lies on the sphere of a ball which
does not meet `Ω`. The radius may depend on the point. -/
def HasExteriorBalls (Ω : Set E) : Prop :=
  ∀ b ∈ frontier Ω, ∃ (a : E) (ρ : ℝ), 0 < ρ ∧ dist b a = ρ ∧ Disjoint (ball a ρ) Ω

/-- Under the exterior ball condition, each point outside the open set `Ω` lies in arbitrarily small
closed balls which do not meet `Ω`. -/
theorem HasExteriorBalls.exists_small (h : HasExteriorBalls Ω) (hΩ : IsOpen Ω) {b : E} (hb : b ∉ Ω)
    {η : ℝ} (hη : 0 < η) :
    ∃ (a : E) (r : ℝ), 0 < r ∧ r < η ∧ dist b a ≤ r ∧ ∀ x ∈ Ω, r < dist x a := by
  by_cases hbc : b ∈ closure Ω
  · obtain ⟨a, ρ, hρ, hba, hdis⟩ := h b ⟨hbc, by rwa [hΩ.interior_eq]⟩
    obtain ⟨r, hr0, hr⟩ := exists_between (lt_min hη hρ)
    obtain ⟨hrη, hrρ⟩ := lt_min_iff.1 hr
    have hout (x : E) (hx : x ∈ Ω) : ρ < dist x a := by
      by_contra! hle
      exact (hdis.symm.closure_right hΩ).le_bot ⟨hx, by rwa [closure_ball a hρ.ne']⟩
    -- the ball of radius `r` which touches the sphere at `b` from inside
    have h1 : dist b (AffineMap.lineMap b a (r / ρ)) = r := by
      rw [dist_left_lineMap, Real.norm_of_nonneg (by positivity), hba, div_mul_cancel₀ _ hρ.ne']
    have h2 : dist (AffineMap.lineMap b a (r / ρ)) a = ρ - r := by
      rw [dist_lineMap_right, hba, Real.norm_of_nonneg (sub_nonneg.2 ((div_le_one hρ).2 hrρ.le))]
      field_simp
    exact ⟨AffineMap.lineMap b a (r / ρ), r, hr0, hrη, h1.le, fun x hx ↦ by
      linarith [hout x hx, dist_triangle x (AffineMap.lineMap b a (r / ρ)) a]⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl b hbc
    obtain ⟨r', hr'0, hr'⟩ := exists_between (lt_min hη hr)
    refine ⟨b, r', hr'0, hr'.trans_le (min_le_left _ _), by simpa using hr'0.le, fun x hx ↦ ?_⟩
    by_contra! hle
    exact hball (mem_ball.2 (hle.trans_lt (hr'.trans_le (min_le_right _ _)))) (subset_closure hx)

/-- `𝓜⁺ (A v + c) = A 𝓜⁺ v` for `A ≥ 0`. -/
theorem nonlocalPucciPlus_const_mul_add (σ lam Lam : ℝ) (v : E → ℝ) {A : ℝ} (hA : 0 ≤ A) (c : ℝ)
    (x : E) : nonlocalPucciPlus σ lam Lam (fun y ↦ A * v y + c) x =
      A * nonlocalPucciPlus σ lam Lam v x := by
  rw [nonlocalPucciPlus_eq, nonlocalPucciPlus_eq]
  simp only [secondDiff_add_const (fun y ↦ A * v y), secondDiff_const_mul, pucciPlusFn_mul hA,
    mul_assoc, integral_const_mul]
  ring

/-- **Supersolutions from barriers**: if `ζ` is bounded and continuous with `𝓜⁺ ζ ≤ −c` in `Ω`, in
the sense of functions touching from below, then `A ζ + k` is a supersolution of `I w ≤ f` for
`A c ≥ sup (I 0 − f)`. -/
theorem IsNonlocalElliptic.isNonlocalLowerSuper_const_mul_add (hσ0 : 0 < σ)
    (hI : IsNonlocalElliptic σ lam Lam Ω I) {ζ : E → ℝ} (hζc : Continuous ζ) {M A B₀ c : ℝ}
    (hζM : ∀ x, |ζ x| ≤ M) (hζ : ∀ x ∈ Ω, ∀ V : E → ℝ, IsNonlocalAdmissible σ V x →
      (∀ y, V y ≤ ζ y) → V x = ζ x → nonlocalPucciPlus σ lam Lam V x ≤ -c) (hA : 0 < A)
    (hAc : B₀ ≤ A * c) (hf : ∀ x ∈ Ω, I 0 x - f x ≤ B₀) (k : ℝ) :
    IsNonlocalLowerSuper σ I f Ω fun x ↦ A * ζ x + k := by
  classical
  have hww : IntegrableWeighted σ fun x ↦ A * ζ x + k :=
    ((integrableWeighted_of_abs_le hσ0 hζc.aestronglyMeasurable hζM).const_mul A).add
      (integrableWeighted_const hσ0 k)
  refine ⟨hww, (by fun_prop : Continuous _).lowerSemicontinuous.lowerSemicontinuousOn Ω,
    fun x hx N hN hxN hNΩ φ hφ hM hφx hle ↦ ?_⟩
  have hT := isNonlocalAdmissible_piecewise hσ0 hww hN hxN hφ hM
  have hTle := piecewise_le hle fun y _ ↦ le_refl (A * ζ y + k)
  have hTx : N.piecewise φ (fun x ↦ A * ζ x + k) x = A * ζ x + k := by
    rw [piecewise_eq_of_mem _ _ _ hxN, hφx]
  set T := N.piecewise φ fun x ↦ A * ζ x + k
  have hVT : (fun y ↦ A * (A⁻¹ * (T y - k)) + k) = T := by
    funext y
    rw [mul_inv_cancel_left₀ hA.ne', sub_add_cancel]
  have hVadm : IsNonlocalAdmissible σ (fun y ↦ A⁻¹ * (T y - k)) x := by
    obtain ⟨N', hN', hxN', hTN'⟩ := hT.contDiff
    exact ⟨(hT.weighted.sub (integrableWeighted_const hσ0 k)).const_mul A⁻¹, N', hN', hxN',
      contDiffOn_const.mul (hTN'.sub contDiffOn_const)⟩
  have h1 := hζ x hx _ hVadm (fun y ↦ by
    rw [inv_mul_le_iff₀ hA, sub_le_iff_le_add]
    exact hTle y) (by rw [hTx, add_sub_cancel_right, inv_mul_cancel_left₀ hA.ne'])
  have h2 := hI x hx T 0 hT (isNonlocalAdmissible_zero hσ0 x)
  simp only [Pi.zero_apply, sub_zero] at h2
  rw [← hVT, nonlocalPucciPlus_const_mul_add σ lam Lam _ hA.le, hVT] at h2
  linarith [hf x hx, mul_le_mul_of_nonneg_left h1 hA.le]

/-- **Barriers for the Dirichlet problem.** At every point `b` outside `Ω` and for every `ε > 0`
there is a bounded continuous supersolution of `I w ≤ f` in `Ω` with `w ≥ g` outside `Ω` and
`w(b) ≤ g(b) + ε`. -/
theorem exists_isNonlocalLowerSuper_barrier (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hext : HasExteriorBalls Ω) {B₀ : ℝ}
    (hf : ∀ x ∈ Ω, I 0 x - f x ≤ B₀) (hg : Continuous g) {B : ℝ} (hgB : ∀ x, |g x| ≤ B) {b : E}
    (hb : b ∉ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E → ℝ, IsNonlocalLowerSuper σ I f Ω w ∧ Continuous w ∧ (∃ M, ∀ x, |w x| ≤ M) ∧
      (∀ x ∉ Ω, g x ≤ w x) ∧ w b ≤ g b + ε := by
  obtain ⟨η, hη, hgη⟩ := Metric.continuous_iff.1 hg b ε hε
  obtain ⟨a, r, hr, hrη, hba, hout⟩ := hext.exists_small hΩ hb (η := η / 4) (by positivity)
  obtain ⟨D, hD⟩ := hΩb.subset_closedBall a
  obtain ⟨m, c, hm, hc, hζ⟩ := exists_exteriorBarrier_ball (d := d) hd hσ0 hσ hl hlL hr D
  obtain ⟨ζ, hζc, hζ0, hζ1, hζin, hζout, hζs⟩ := hζ a
  have hζ1' (x : E) : |ζ x| ≤ 1 := (abs_of_nonneg (hζ0 x)).trans_le (hζ1 x)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hgB b)
  obtain ⟨A, hA0, hAm, hAc⟩ : ∃ A : ℝ, 0 < A ∧ 2 * B ≤ A * m ∧ B₀ ≤ A * c :=
    ⟨2 * B / m + |B₀| / c + 1, by positivity,
      (div_le_iff₀ hm).1 (by linarith [(by positivity : 0 ≤ |B₀| / c)]),
      (le_abs_self _).trans ((div_le_iff₀ hc).1 (by linarith [(by positivity : 0 ≤ 2 * B / m)]))⟩
  refine ⟨fun x ↦ A * ζ x + (g b + ε), hI.isNonlocalLowerSuper_const_mul_add hσ0 hζc hζ1'
    (fun x hx V ↦ hζs x V (hout x hx) (hD hx)) hA0 hAc hf _, by fun_prop,
    ⟨A * 1 + |g b + ε|, fun x ↦ ?_⟩, fun x _ ↦ ?_, by simp only [hζin b hba]; linarith⟩
  · refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    rw [abs_mul, abs_of_pos hA0]
    exact mul_le_mul_of_nonneg_left (hζ1' x) hA0.le
  · by_cases hxη : dist x b < η
    · linarith [mul_nonneg hA0.le (hζ0 x), (abs_lt.1 (hgη x hxη)).2]
    · have h1 : 2 * r ≤ dist x a := by linarith [dist_triangle_right x b a, not_lt.1 hxη]
      linarith [(abs_le.1 (hgB x)).2, (abs_le.1 (hgB b)).1,
        mul_le_mul_of_nonneg_left (hζout x h1) hA0.le]

/-- **Existence and uniqueness for the Dirichlet problem**, for operators which almost commute with
translations. Let `I` be such an elliptic nonlocal operator of order `σ ∈ (0, 2)`, `Ω` a bounded
open set with the exterior ball condition, `f` continuous and `I 0 − f` bounded in `Ω`, and `g`
continuous and bounded. Then there is exactly one continuous function `u` with `I u = f` in `Ω` in
the viscosity sense and `u = g` outside `Ω`. -/
theorem existsUnique_isNonlocalViscSol_of_modulus (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 < lam) (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I) {ω : ℝ → ℝ}
    (hT : HasTranslationModulus σ I Ω ω) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hext : HasExteriorBalls Ω) (hf : ContinuousOn f Ω) {B₀ : ℝ}
    (hfB : ∀ x ∈ Ω, |I 0 x - f x| ≤ B₀) (hg : Continuous g) {B : ℝ} (hgB : ∀ x, |g x| ≤ B) :
    ∃! u : E → ℝ, Continuous u ∧ IsNonlocalViscSol σ I f Ω u ∧ ∀ x ∉ Ω, u x = g x := by
  have hne : ∃ b, b ∉ Ω := by
    have := nontrivial_euclidean hd
    by_contra! hall
    exact NormedSpace.unbounded_univ ℝ E (hΩb.subset fun x _ ↦ hall x)
  have hlow (b : E) (hb : b ∉ Ω) (ε : ℝ) (hε : ε > 0) : ∃ w : E → ℝ,
      IsNonlocalUpperSub σ I f Ω w ∧ Continuous w ∧ (∃ M, ∀ x, |w x| ≤ M) ∧
        (∀ x ∉ Ω, w x ≤ g x) ∧ g b - ε ≤ w b := by
    obtain ⟨w, hw, hwc, ⟨M, hM⟩, hwg, hwb⟩ :=
      exists_isNonlocalLowerSuper_barrier (g := fun x ↦ -g x) (f := fun x ↦ -f x) hd hσ0 hσ hl hlL
        hI.neg hΩ hΩb hext (B₀ := B₀) (fun x hx ↦ by
          rw [show (fun y : E ↦ -(0 : E → ℝ) y) = 0 by funext y; simp]
          linarith [(abs_le.1 (hfB x hx)).1]) hg.neg
        (fun x ↦ (abs_neg _).trans_le (hgB x)) hb hε
    refine ⟨fun x ↦ -w x, ?_, hwc.neg, ⟨M, fun x ↦ (abs_neg _).trans_le (hM x)⟩,
      fun x hx ↦ neg_le_of_neg_le (hwg x hx), by linarith⟩
    simpa only [neg_neg] using hw.neg
  obtain ⟨u, huc, -, hu, hug⟩ := exists_isNonlocalViscSol_of_barriers hd hσ0 hσ hl.le hlL hI
    (hI.preservesContinuity_of_modulus hd hσ0 hσ hl.le hlL hΩ hT) hΩ hne hf hg hgB
    (fun u v hu hv huc hvc hout ↦ hu.le_of_isNonlocalLowerSuper_of_modulus hd hσ0 hσ hl hlL hI hT hΩ
      hΩb hf hv (huc.upperSemicontinuousOn _) (hvc.lowerSemicontinuousOn _) hout) hlow
    fun b hb ε hε ↦ exists_isNonlocalLowerSuper_barrier hd hσ0 hσ hl hlL hI hΩ hΩb hext (B₀ := B₀)
      (fun x hx ↦ (abs_le.1 (hfB x hx)).2) hg hgB hb hε
  exact ⟨u, ⟨huc, hu, hug⟩, fun v ⟨hvc, hv, hvg⟩ ↦
    hv.eq_of_eqOn_compl_of_modulus hd hσ0 hσ hl hlL hI hT hΩ hΩb hf hu hvc.continuousOn
      huc.continuousOn fun x hx ↦ (hvg x hx).trans (hug x hx).symm⟩

/-- **Existence and uniqueness for the Dirichlet problem.** Let `I` be a translation invariant
elliptic nonlocal operator of order `σ ∈ (0, 2)`, `Ω` a bounded open set with the exterior ball
condition, `f` continuous and bounded in `Ω`, and `g` continuous and bounded. Then there is exactly
one continuous function `u` with `I u = f` in `Ω` in the viscosity sense and `u = g` outside `Ω`. -/
theorem existsUnique_isNonlocalViscSol (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I) (hT : IsTranslationInvariant I)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hext : HasExteriorBalls Ω)
    (hf : ContinuousOn f Ω) {B₀ : ℝ} (hfB : ∀ x ∈ Ω, |f x| ≤ B₀) (hg : Continuous g) {B : ℝ}
    (hgB : ∀ x, |g x| ≤ B) :
    ∃! u : E → ℝ, Continuous u ∧ IsNonlocalViscSol σ I f Ω u ∧ ∀ x ∉ Ω, u x = g x :=
  existsUnique_isNonlocalViscSol_of_modulus hd hσ0 hσ hl hlL hI (hT.hasTranslationModulus σ Ω) hΩ
    hΩb hext hf (B₀ := |I 0 0| + B₀) (fun x hx ↦ (abs_sub _ _).trans (by
      rw [hT.apply_zero x]; exact add_le_add_right (hfB x hx) _)) hg hgB

end EllipticRegularity
