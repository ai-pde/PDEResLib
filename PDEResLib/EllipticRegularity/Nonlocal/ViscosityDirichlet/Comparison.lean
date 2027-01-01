import PDEResLib.EllipticRegularity.Nonlocal.ViscosityDirichlet.Difference

/-!
# Maximum and comparison principles for nonlocal viscosity solutions
 On a bounded open set, an upper semicontinuous viscosity subsolution of `𝓜⁺_σ w ≥ −C₀` which is
nonpositive outside `Ω` satisfies `w ≤ C C₀`: at a positive maximum the function drops by its
maximum for all displacements which leave `Ω`. With the equation for differences this gives the
comparison principle for translation invariant elliptic operators, with a stability estimate in the
right-hand side. The theorems with the ending `_of_modulus` are for operators which commute with
translations up to a modulus of continuity, such as infima of translation invariant operators plus
functions of `x`.

## Main results

* `exists_le_of_isNonlocalUpperSub_nonlocalPucciPlus`: the maximum principle with a right-hand side.
* `exists_le_add_of_isNonlocalUpperSub`: comparison with different right-hand sides.
* `IsNonlocalUpperSub.le_of_isNonlocalLowerSuper`: the comparison principle.
* `IsNonlocalViscSol.eq_of_eqOn_compl`: uniqueness for the Dirichlet problem.

## References

* L. Caffarelli, L. Silvestre, *Regularity theory for fully nonlinear integro-differential
  equations*, Comm. Pure Appl. Math. 62 (2009).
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
  {f g u v : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The integral of the kernel outside a ball is positive. -/
theorem setIntegral_compl_ball_nlKernel_pos (hd : 0 < d) (hσ : 0 < σ) {r : ℝ} (hr : 0 < r) :
    0 < ∫ y in (ball (0 : E) r)ᶜ, nlKernel d σ y := by
  rw [integral_compl_ball_kernel hd hσ hr]
  have : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

/-- **An upper bound of `𝓜⁺` at a maximum point**: if `v ≤ v(x)` and `v ≤ v(x) − m` at distance at
least `r` from `x`, then `𝓜⁺ v(x) ≤ −2 (2 − σ) λ m ∫_{|y| ≥ r} |y|^{−d−σ} dy`. -/
theorem nonlocalPucciPlus_le_of_isMax (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) {x : E} (hv : IsNonlocalAdmissible σ v x) (hmax : ∀ y, v y ≤ v x) {m r : ℝ}
    (hr : 0 < r) (hfar : ∀ y, r ≤ dist y x → v y ≤ v x - m) :
    nonlocalPucciPlus σ lam Lam v x ≤
      -((2 - σ) * lam * (2 * ∫ y in (ball (0 : E) r)ᶜ, nlKernel d σ y) * m) := by
  have h0 : ∀ y, secondDiff v x y ≤ 0 := fun y ↦ by
    rw [secondDiff]
    linarith [hmax (x + y), hmax (x - y)]
  have h1 := nonlocalPucciPlus_le_of_secondDiff_le hd hσ0 hσ hl hlL hv measurableSet_ball.compl
    (integrableOn_compl_ball_kernel hd hσ0 hr) (m := 2 * m) h0 fun y hy ↦ by
      have hy' : r ≤ ‖y‖ := by simpa using hy
      have b1 := hfar (x + y) (by rwa [dist_eq_norm, add_sub_cancel_left])
      have b2 := hfar (x - y) (by rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg])
      rw [secondDiff]
      linarith
  linarith

/-- **The maximum principle with a right-hand side.** For an open set `Ω ⊆ B_R(a)`, an upper
semicontinuous function with `𝓜⁺_σ w ≥ −C₀` in `Ω` and `w ≤ 0` outside `Ω` satisfies `w ≤ C C₀`,
with `C` independent of `Ω` and `w`. -/
theorem exists_le_of_isNonlocalUpperSub_nonlocalPucciPlus (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 < lam) (hlL : lam ≤ Lam) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : E) (Ω : Set E) (w : E → ℝ) (C₀ : ℝ), 0 ≤ C₀ → IsOpen Ω → Ω ⊆ ball a R →
      IsNonlocalUpperSub σ (nonlocalPucciPlus σ lam Lam) (fun _ ↦ -C₀) Ω w →
      UpperSemicontinuousOn w (closure Ω) → (∀ x ∉ Ω, w x ≤ 0) → ∀ x, w x ≤ C * C₀ := by
  classical
  set κ := (2 - σ) * lam * (2 * ∫ y in (ball (0 : E) (2 * R))ᶜ, nlKernel d σ y) with hκ
  have hκ0 : 0 < κ := by
    have := setIntegral_compl_ball_nlKernel_pos (d := d) hd hσ0 (r := 2 * R) (by positivity)
    have h2 : 0 < 2 - σ := by linarith
    positivity
  refine ⟨κ⁻¹, inv_pos.2 hκ0, fun a Ω w C₀ hC₀ hΩ hΩR hw husc hout x₁ ↦ ?_⟩
  by_contra! hx₁
  have hC : 0 ≤ κ⁻¹ * C₀ := by positivity
  have hx₁Ω : x₁ ∈ Ω := by
    by_contra h
    linarith [hout x₁ h]
  have hcomp : IsCompact (closure Ω) :=
    isCompact_of_isClosed_isBounded isClosed_closure (isBounded_ball.subset hΩR).closure
  obtain ⟨x₀, hx₀, hmax⟩ := husc.exists_isMaxOn ⟨x₁, subset_closure hx₁Ω⟩ hcomp
  have hm := isMaxOn_iff.1 hmax
  have h01 : κ⁻¹ * C₀ < w x₀ := hx₁.trans_le (hm x₁ (subset_closure hx₁Ω))
  have hx₀Ω : x₀ ∈ Ω := by
    by_contra h
    linarith [hout x₀ h]
  have hglob : ∀ y, w y ≤ w x₀ := fun y ↦ by
    by_cases hy : y ∈ Ω
    · exact hm y (subset_closure hy)
    · linarith [hout y hy]
  have hbd : ∃ M, ∀ y ∈ Ω, |(fun _ : E ↦ w x₀) y| ≤ M := ⟨|w x₀|, fun _ _ ↦ le_rfl⟩
  have h1 := hw.2.2 x₀ hx₀Ω Ω hΩ hx₀Ω subset_rfl (fun _ ↦ w x₀) contDiffOn_const hbd rfl
    fun y _ ↦ hglob y
  have hV : Ω.piecewise (fun _ ↦ w x₀) w x₀ = w x₀ := piecewise_eq_of_mem _ _ _ hx₀Ω
  have h2 := nonlocalPucciPlus_le_of_isMax hd hσ0 hσ hl.le hlL (m := w x₀) (r := 2 * R)
    (isNonlocalAdmissible_piecewise hσ0 hw.1 hΩ hx₀Ω contDiffOn_const hbd) (fun y ↦ by
      rw [hV]
      by_cases hy : y ∈ Ω
      · rw [piecewise_eq_of_mem _ _ _ hy]
      · rw [piecewise_eq_of_notMem _ _ _ hy]
        exact hglob y) (by positivity) fun y hy ↦ by
      have hyΩ : y ∉ Ω := fun h ↦ by
        have b1 := hΩR h
        have b2 := hΩR hx₀Ω
        rw [mem_ball] at b1 b2
        linarith [dist_triangle_right y x₀ a]
      rw [hV, piecewise_eq_of_notMem _ _ _ hyΩ, sub_self]
      exact hout y hyΩ
  have h3 : κ * w x₀ ≤ C₀ := by linarith
  have h4 : w x₀ ≤ κ⁻¹ * C₀ := by rwa [inv_mul_eq_div, le_div_iff₀ hκ0, mul_comm]
  linarith

/-- **Comparison with different right-hand sides**, for operators which almost commute with
translations. Let `Ω ⊆ B_R(a)` be open, `I u ≥ f` and `I v ≤
g` in `Ω` with `g ≤ f + C₀`, and `u ≤ v` outside `Ω`. Then `u ≤ v + C C₀`, with `C` independent of
`Ω`, `I`, `u`, `v`. -/
theorem exists_le_add_of_isNonlocalUpperSub_of_modulus (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 < lam) (hlL : lam ≤ Lam) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : E) (Ω : Set E) (I : (E → ℝ) → E → ℝ) (ω : ℝ → ℝ) (f g u v : E → ℝ)
      (C₀ : ℝ),
      0 ≤ C₀ → IsOpen Ω → Ω ⊆ ball a R → IsNonlocalElliptic σ lam Lam Ω I →
      HasTranslationModulus σ I Ω ω → ContinuousOn f Ω → ContinuousOn g Ω →
      (∀ x ∈ Ω, g x ≤ f x + C₀) → IsNonlocalUpperSub σ I f Ω u → IsNonlocalLowerSuper σ I g Ω v →
      UpperSemicontinuousOn u (closure Ω) → LowerSemicontinuousOn v (closure Ω) →
      (∀ x ∉ Ω, u x ≤ v x) → ∀ x, u x ≤ v x + C * C₀ := by
  obtain ⟨C, hC, h⟩ :=
    exists_le_of_isNonlocalUpperSub_nonlocalPucciPlus (d := d) hd hσ0 hσ hl hlL hR
  refine ⟨C, hC, fun a Ω I ω f g u v C₀ hC₀ hΩ hΩR hI hT hf hg hfg hu hv huc hvc hout x ↦ ?_⟩
  have h1 := hu.sub_isNonlocalLowerSuper_of_modulus hd hσ0 hσ hl.le hlL hI hT hΩ hf hg hv
  have h2 : IsNonlocalUpperSub σ (nonlocalPucciPlus σ lam Lam) (fun _ ↦ -C₀) Ω
      (fun x ↦ u x - v x) :=
    ⟨h1.1, h1.2.1, fun x hx N hN hxN hNΩ φ hφ hM hφx hle ↦
      le_trans (by linarith [hfg x hx]) (h1.2.2 x hx N hN hxN hNΩ φ hφ hM hφx hle)⟩
  have h3 : UpperSemicontinuousOn (fun x ↦ u x - v x) (closure Ω) := by
    have h1 : UpperSemicontinuousOn (fun x ↦ -v x) (closure Ω) := fun x hx c hc ↦
      (hvc x hx (-c) (neg_lt_of_neg_lt hc)).mono fun y hy ↦ neg_lt_of_neg_lt hy
    simpa only [sub_eq_add_neg] using huc.add h1
  linarith [h a Ω _ C₀ hC₀ hΩ hΩR h2 h3 (fun x hx ↦ sub_nonpos.2 (hout x hx)) x]

/-- **Comparison with different right-hand sides.** Let `Ω ⊆ B_R(a)` be open, `I u ≥ f` and `I v ≤
g` in `Ω` with `g ≤ f + C₀`, and `u ≤ v` outside `Ω`. Then `u ≤ v + C C₀`, with `C` independent of
`Ω`, `I`, `u`, `v`. -/
theorem exists_le_add_of_isNonlocalUpperSub (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 < lam)
    (hlL : lam ≤ Lam) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : E) (Ω : Set E) (I : (E → ℝ) → E → ℝ) (f g u v : E → ℝ) (C₀ : ℝ),
      0 ≤ C₀ → IsOpen Ω → Ω ⊆ ball a R → IsNonlocalElliptic σ lam Lam Ω I →
      IsTranslationInvariant I → ContinuousOn f Ω → ContinuousOn g Ω →
      (∀ x ∈ Ω, g x ≤ f x + C₀) → IsNonlocalUpperSub σ I f Ω u → IsNonlocalLowerSuper σ I g Ω v →
      UpperSemicontinuousOn u (closure Ω) → LowerSemicontinuousOn v (closure Ω) →
      (∀ x ∉ Ω, u x ≤ v x) → ∀ x, u x ≤ v x + C * C₀ := by
  obtain ⟨C, hC, h⟩ := exists_le_add_of_isNonlocalUpperSub_of_modulus (d := d) hd hσ0 hσ hl hlL hR
  exact ⟨C, hC, fun a Ω I f g u v C₀ hC₀ hΩ hΩR hI hT ↦
    h a Ω I _ f g u v C₀ hC₀ hΩ hΩR hI (hT.hasTranslationModulus σ Ω)⟩

/-- **The comparison principle** for elliptic nonlocal operators which almost commute with
translations, on bounded open sets: a subsolution and a supersolution of `I u = f` with `u ≤ v`
outside `Ω` satisfy `u ≤ v`. -/
theorem IsNonlocalUpperSub.le_of_isNonlocalLowerSuper_of_modulus (hd : 0 < d) (hσ0 : 0 < σ)
    (hσ : σ < 2) (hl : 0 < lam) (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I)
    {ω : ℝ → ℝ} (hT : HasTranslationModulus σ I Ω ω) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hf : ContinuousOn f Ω) (hu : IsNonlocalUpperSub σ I f Ω u)
    (hv : IsNonlocalLowerSuper σ I f Ω v) (huc : UpperSemicontinuousOn u (closure Ω))
    (hvc : LowerSemicontinuousOn v (closure Ω)) (hout : ∀ x ∉ Ω, u x ≤ v x) (x : E) :
    u x ≤ v x := by
  obtain ⟨R, hR, hΩR⟩ := hΩb.subset_ball_lt 0 0
  obtain ⟨C, -, h⟩ := exists_le_add_of_isNonlocalUpperSub_of_modulus (d := d) hd hσ0 hσ hl hlL hR
  simpa using h 0 Ω I ω f f u v 0 le_rfl hΩ hΩR hI hT hf hf (fun x _ ↦ by simp) hu hv huc hvc hout x

/-- **The comparison principle** for translation invariant elliptic nonlocal operators on bounded
open sets: a subsolution and a supersolution of `I u = f` with `u ≤ v` outside `Ω` satisfy `u ≤ v`.
-/
theorem IsNonlocalUpperSub.le_of_isNonlocalLowerSuper (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 < lam) (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I)
    (hT : IsTranslationInvariant I) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hf : ContinuousOn f Ω) (hu : IsNonlocalUpperSub σ I f Ω u)
    (hv : IsNonlocalLowerSuper σ I f Ω v) (huc : UpperSemicontinuousOn u (closure Ω))
    (hvc : LowerSemicontinuousOn v (closure Ω)) (hout : ∀ x ∉ Ω, u x ≤ v x) (x : E) :
    u x ≤ v x :=
  hu.le_of_isNonlocalLowerSuper_of_modulus hd hσ0 hσ hl hlL hI (hT.hasTranslationModulus σ Ω) hΩ hΩb
    hf hv huc hvc hout x

/-- **Uniqueness for the Dirichlet problem**, for operators which almost commute with translations:
two viscosity solutions of `I u = f` in a bounded open
set `Ω`, continuous on the closure of `Ω`, which agree outside `Ω`, are equal. -/
theorem IsNonlocalViscSol.eq_of_eqOn_compl_of_modulus (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 < lam) (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I) {ω : ℝ → ℝ}
    (hT : HasTranslationModulus σ I Ω ω)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hf : ContinuousOn f Ω)
    (hu : IsNonlocalViscSol σ I f Ω u) (hv : IsNonlocalViscSol σ I f Ω v)
    (huc : ContinuousOn u (closure Ω)) (hvc : ContinuousOn v (closure Ω)) (hout : EqOn u v Ωᶜ) :
    u = v := by
  funext x
  have hu' := isNonlocalViscSol_iff.1 hu
  have hv' := isNonlocalViscSol_iff.1 hv
  exact le_antisymm
    (hu'.1.le_of_isNonlocalLowerSuper_of_modulus hd hσ0 hσ hl hlL hI hT hΩ hΩb hf hv'.2
      huc.upperSemicontinuousOn hvc.lowerSemicontinuousOn (fun y hy ↦ (hout hy).le) x)
    (hv'.1.le_of_isNonlocalLowerSuper_of_modulus hd hσ0 hσ hl hlL hI hT hΩ hΩb hf hu'.2
      hvc.upperSemicontinuousOn huc.lowerSemicontinuousOn (fun y hy ↦ (hout hy).ge) x)

/-- **Uniqueness for the Dirichlet problem**: two viscosity solutions of `I u = f` in a bounded open
set `Ω`, continuous on the closure of `Ω`, which agree outside `Ω`, are equal. -/
theorem IsNonlocalViscSol.eq_of_eqOn_compl (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I) (hT : IsTranslationInvariant I)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hf : ContinuousOn f Ω)
    (hu : IsNonlocalViscSol σ I f Ω u) (hv : IsNonlocalViscSol σ I f Ω v)
    (huc : ContinuousOn u (closure Ω)) (hvc : ContinuousOn v (closure Ω)) (hout : EqOn u v Ωᶜ) :
    u = v :=
  hu.eq_of_eqOn_compl_of_modulus hd hσ0 hσ hl hlL hI (hT.hasTranslationModulus σ Ω) hΩ hΩb hf hv huc
    hvc hout

end EllipticRegularity
