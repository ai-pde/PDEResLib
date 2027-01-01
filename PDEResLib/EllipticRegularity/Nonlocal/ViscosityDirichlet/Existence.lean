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
  · have hbf : b ∈ frontier Ω := by
      rw [frontier, hΩ.interior_eq]
      exact ⟨hbc, hb⟩
    obtain ⟨a, ρ, hρ, hba, hdis⟩ := h b hbf
    obtain ⟨r, hr0, hr⟩ := exists_between (lt_min hη hρ)
    have hrη := hr.trans_le (min_le_left _ _)
    have hrρ := hr.trans_le (min_le_right _ _)
    have hout : ∀ x ∈ Ω, ρ < dist x a := fun x hx ↦ by
      by_contra! hle
      have h1 : x ∈ closure (ball a ρ) := by
        rw [closure_ball a hρ.ne']
        exact hle
      exact (hdis.symm.closure_right hΩ).le_bot ⟨hx, h1⟩
    set a' : E := b + (r / ρ) • (a - b) with ha'
    have h1 : dist b a' = r := by
      rw [ha', dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm, hba,
        div_mul_cancel₀ _ hρ.ne']
    have h2 : dist a' a = ρ - r := by
      have e : a' - a = (1 - r / ρ) • (b - a) := by
        rw [ha']
        module
      have h3 : 0 ≤ 1 - r / ρ := sub_nonneg.2 ((div_le_one hρ).2 hrρ.le)
      rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg h3, ← dist_eq_norm, hba]
      field_simp
    exact ⟨a', r, hr0, hrη, h1.le, fun x hx ↦ by linarith [hout x hx, dist_triangle x a' a]⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl b hbc
    obtain ⟨r', hr'0, hr'⟩ := exists_between (lt_min hη hr)
    refine ⟨b, r', hr'0, hr'.trans_le (min_le_left _ _), by simpa using hr'0.le, fun x hx ↦ ?_⟩
    by_contra! hle
    exact hball (mem_ball.2 (hle.trans_lt (hr'.trans_le (min_le_right _ _)))) (subset_closure hx)

/-- `𝓜⁺ (A v + c) = A 𝓜⁺ v` for `A ≥ 0`. -/
theorem nonlocalPucciPlus_const_mul_add (σ lam Lam : ℝ) (v : E → ℝ) {A : ℝ} (hA : 0 ≤ A) (c : ℝ)
    (x : E) : nonlocalPucciPlus σ lam Lam (fun y ↦ A * v y + c) x =
      A * nonlocalPucciPlus σ lam Lam v x := by
  have e : ∀ y, secondDiff (fun y ↦ A * v y + c) x y = A * secondDiff v x y := fun y ↦ by
    simp only [secondDiff]
    ring
  rw [nonlocalPucciPlus_eq, nonlocalPucciPlus_eq]
  simp only [e, pucciPlusFn_mul hA, mul_assoc, integral_const_mul]
  ring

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
  classical
  obtain ⟨η, hη, hgη⟩ := Metric.continuous_iff.1 hg b ε hε
  obtain ⟨a, r, hr, hrη, hba, hout⟩ := hext.exists_small hΩ hb (η := η / 4) (by positivity)
  obtain ⟨D, hD⟩ := hΩb.subset_closedBall a
  obtain ⟨m, c, hm, hc, hζ⟩ := exists_exteriorBarrier_ball (d := d) hd hσ0 hσ hl hlL hr D
  obtain ⟨ζ, hζc, hζ0, hζ1, hζin, hζout, hζs⟩ := hζ a
  have hB : 0 ≤ B := (abs_nonneg _).trans (hgB b)
  set A : ℝ := 2 * B / m + |B₀| / c + 1 with hA
  have hA0 : 0 < A := by positivity
  have hAm : 2 * B ≤ A * m := by
    have h1 : 2 * B / m ≤ A := by
      have : 0 ≤ |B₀| / c := by positivity
      linarith
    exact (div_le_iff₀ hm).1 h1
  have hAc : B₀ ≤ A * c := by
    have h1 : |B₀| / c ≤ A := by
      have : 0 ≤ 2 * B / m := by positivity
      linarith
    exact (le_abs_self _).trans ((div_le_iff₀ hc).1 h1)
  set w : E → ℝ := fun x ↦ A * ζ x + (g b + ε) with hw
  have hwc : Continuous w := by fun_prop
  have hwM : ∀ x, |w x| ≤ A + (B + ε) := fun x ↦ by
    refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans
      (add_le_add (hgB b) (abs_of_pos hε).le)))
    rw [abs_of_nonneg (mul_nonneg hA0.le (hζ0 x))]
    exact mul_le_of_le_one_right hA0.le (hζ1 x)
  have hww : IntegrableWeighted σ w :=
    integrableWeighted_of_abs_le hσ0 hwc.aestronglyMeasurable hwM
  refine ⟨w, ⟨hww, hwc.lowerSemicontinuous.lowerSemicontinuousOn Ω,
    fun x hx N hN hxN hNΩ φ hφ hM hφx hle ↦ ?_⟩, hwc, ⟨_, hwM⟩, fun x _ ↦ ?_, ?_⟩
  · have hT := isNonlocalAdmissible_piecewise hσ0 hww hN hxN hφ hM
    have hTle : ∀ y, N.piecewise φ w y ≤ w y := fun y ↦ by
      by_cases hy : y ∈ N
      · rw [piecewise_eq_of_mem _ _ _ hy]
        exact hle y hy
      · rw [piecewise_eq_of_notMem _ _ _ hy]
    have hTx : N.piecewise φ w x = w x := by rw [piecewise_eq_of_mem _ _ _ hxN, hφx]
    set T := N.piecewise φ w with hTdef
    set V : E → ℝ := fun y ↦ A⁻¹ * (T y - (g b + ε)) with hVdef
    have hVT : (fun y ↦ A * V y + (g b + ε)) = T := by
      funext y
      simp only [hVdef]
      rw [mul_inv_cancel_left₀ hA0.ne', sub_add_cancel]
    have hVadm : IsNonlocalAdmissible σ V x := by
      obtain ⟨N', hN', hxN', hTN'⟩ := hT.contDiff
      refine ⟨?_, N', hN', hxN', contDiffOn_const.mul (hTN'.sub contDiffOn_const)⟩
      have h1 := (hT.weighted.add (integrableWeighted_const hσ0 (-(g b + ε)))).const_mul A⁻¹
      simp only [← sub_eq_add_neg] at h1
      exact h1
    have hVle : ∀ y, V y ≤ ζ y := fun y ↦ by
      simp only [hVdef]
      rw [inv_mul_le_iff₀ hA0]
      have := hTle y
      simp only [hw] at this
      linarith
    have hVx : V x = ζ x := by
      simp only [hVdef, hTx, hw]
      rw [add_sub_cancel_right, inv_mul_cancel_left₀ hA0.ne']
    have h1 := hζs x V (hout x hx) (hD hx) hVadm hVle hVx
    have h2 := hI x hx T 0 hT (isNonlocalAdmissible_zero hσ0 x)
    have h3 : (fun y ↦ T y - (0 : E → ℝ) y) = T := by
      funext y
      simp
    rw [h3, ← hVT, nonlocalPucciPlus_const_mul_add σ lam Lam V hA0.le, hVT] at h2
    have h4 := mul_le_mul_of_nonneg_left h1 hA0.le
    linarith [hf x hx]
  · -- the values outside `Ω`
    simp only [hw]
    by_cases hxη : dist x b < η
    · have h1 := (abs_lt.1 (hgη x hxη)).2
      linarith [mul_nonneg hA0.le (hζ0 x)]
    · have h1 : 2 * r ≤ dist x a := by linarith [dist_triangle_right x b a, not_lt.1 hxη]
      have h2 := mul_le_mul_of_nonneg_left (hζout x h1) hA0.le
      linarith [(abs_le.1 (hgB x)).2, (abs_le.1 (hgB b)).1]
  · simp only [hw, hζin b hba]
    linarith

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
  have hup : ∀ b ∉ Ω, ∀ ε > 0, ∃ w : E → ℝ, IsNonlocalLowerSuper σ I f Ω w ∧ Continuous w ∧
      (∃ M, ∀ x, |w x| ≤ M) ∧ (∀ x ∉ Ω, g x ≤ w x) ∧ w b ≤ g b + ε := fun b hb ε hε ↦
    exists_isNonlocalLowerSuper_barrier hd hσ0 hσ hl hlL hI hΩ hΩb hext (B₀ := B₀)
      (fun x hx ↦ (abs_le.1 (hfB x hx)).2) hg hgB hb hε
  have hlow : ∀ b ∉ Ω, ∀ ε > 0, ∃ w : E → ℝ, IsNonlocalUpperSub σ I f Ω w ∧ Continuous w ∧
      (∃ M, ∀ x, |w x| ≤ M) ∧ (∀ x ∉ Ω, w x ≤ g x) ∧ g b - ε ≤ w b := fun b hb ε hε ↦ by
    have hz : (fun y : E ↦ -(0 : E → ℝ) y) = 0 := by
      funext y
      simp
    obtain ⟨w, hw, hwc, ⟨M, hM⟩, hwg, hwb⟩ :=
      exists_isNonlocalLowerSuper_barrier (g := fun x ↦ -g x) (f := fun x ↦ -f x) hd hσ0 hσ hl hlL
        hI.neg hΩ hΩb hext (B₀ := B₀) (fun x hx ↦ by
          rw [hz]
          linarith [(abs_le.1 (hfB x hx)).1]) hg.neg
        (fun x ↦ (abs_neg _).trans_le (hgB x)) hb hε
    refine ⟨fun x ↦ -w x, ?_, hwc.neg, ⟨M, fun x ↦ (abs_neg _).trans_le (hM x)⟩,
      fun x hx ↦ by linarith [hwg x hx], by linarith⟩
    simpa only [neg_neg] using hw.neg
  have hc := hI.preservesContinuity_of_modulus hd hσ0 hσ hl.le hlL hΩ hT
  obtain ⟨u, huc, -, hu, hug⟩ := exists_isNonlocalViscSol_of_barriers hd hσ0 hσ hl.le hlL hI hc hΩ
    hne hf hg hgB (fun u v hu hv huc hvc hout ↦
      hu.le_of_isNonlocalLowerSuper_of_modulus hd hσ0 hσ hl hlL hI hT hΩ hΩb hf hv
        (huc.upperSemicontinuousOn _) (hvc.lowerSemicontinuousOn _) hout) hlow hup
  refine ⟨u, ⟨huc, hu, hug⟩, fun v ⟨hvc, hv, hvg⟩ ↦ ?_⟩
  exact hv.eq_of_eqOn_compl_of_modulus hd hσ0 hσ hl hlL hI hT hΩ hΩb hf hu hvc.continuousOn
    huc.continuousOn fun x hx ↦ (hvg x hx).trans (hug x hx).symm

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
