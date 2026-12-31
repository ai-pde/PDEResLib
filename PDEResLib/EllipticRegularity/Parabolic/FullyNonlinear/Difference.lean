import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.VariableOperators
import PDEResLib.EllipticRegularity.Parabolic.Schauder.Polynomials
import PDEResLib.EllipticRegularity.Parabolic.Viscosity.Jets
import PDEResLib.EllipticRegularity.Parabolic.Viscosity.Solutions

/-!
# The difference of two parabolic viscosity solutions

Let `F` be uniformly elliptic. If `F(D²u) − ∂ₜu ≥ f` and `F(D²v) − ∂ₜv ≤ g` in the viscosity sense,
then `𝓜⁺(D²(u − v)) − ∂ₜ(u − v) ≥ f − g` in the viscosity sense. The sets contain with every point a
backward cylinder, so that final times are allowed.

## Main definitions

* `IsPastOpen`: sets which contain with every point a backward cylinder.
* `IsParabolicViscositySolution`: viscosity solutions of `F(D²u) − ∂ₜu = f`.

## Main results

* `IsParabolicViscositySub.le_of_isPastJet`: the inequality for past jets.
* `IsParabolicViscositySub.isParabolicPucciSub_sub`,
  `IsParabolicViscositySub.isParabolicPucciSuper_sub`: the inequalities for the difference.
* `IsParabolicViscositySolution.isParabolicPucci_increment`: the inequalities for the increments of
  a solution.
-/

open Matrix Metric Filter Topology PDEResLib Set
open scoped RealInnerProductSpace

noncomputable section

namespace EllipticRegularity.Parabolic

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {lam Lam : ℝ} {F : Matrix (Fin d) (Fin d) ℝ → ℝ} {f g u v : ℝ × (𝔼 d) → ℝ}
  {U V : Set (ℝ × 𝔼 d)} {z : ℝ × 𝔼 d}

/-- The set `U` contains with every point a backward cylinder. -/
def IsPastOpen (U : Set (ℝ × 𝔼 d)) : Prop := ∀ z ∈ U, ∃ r > 0, cylinder z r ⊆ U

/-- Backward cylinders contain with every point a backward cylinder. -/
theorem isPastOpen_cylinder (z : ℝ × 𝔼 d) (R : ℝ) : IsPastOpen (cylinder z R) := by
  intro y hy
  have h1 : 0 < y.1 - (z.1 - R ^ 2) := by linarith [hy.1.1]
  have h2 : 0 < R - dist y.2 z.2 := sub_pos.2 hy.2
  refine ⟨min (min 1 (y.1 - (z.1 - R ^ 2))) (R - dist y.2 z.2), by positivity,
    Set.prod_mono (Ioc_subset_Ioc ?_ hy.1.2) (ball_subset_ball' ?_)⟩
  · set r := min (min 1 (y.1 - (z.1 - R ^ 2))) (R - dist y.2 z.2)
    have h3 : 0 < r := by positivity
    have h4 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have h5 : r ≤ y.1 - (z.1 - R ^ 2) := (min_le_left _ _).trans (min_le_right _ _)
    nlinarith
  · linarith [min_le_right (min 1 (y.1 - (z.1 - R ^ 2))) (R - dist y.2 z.2)]

/-- A property which holds near `z` in `U` holds in a small backward cylinder. -/
theorem IsPastOpen.exists_cylinder (hU : IsPastOpen U) (hz : z ∈ U) {P : ℝ × (𝔼 d) → Prop}
    (hP : ∀ᶠ y in 𝓝[U] z, P y) : ∃ r > 0, cylinder z r ⊆ U ∧ ∀ y ∈ cylinder z r, P y := by
  obtain ⟨r₀, hr₀, hU₀⟩ := hU z hz
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hP)
  have hr : 0 < min (min r₀ δ) 1 := by positivity
  have h1 : min (min r₀ δ) 1 ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min r₀ δ) 1 ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : min (min r₀ δ) 1 ≤ 1 := min_le_right _ _
  set r := min (min r₀ δ) 1
  have hsub : cylinder z r ⊆ U :=
    (Set.prod_mono (Ioc_subset_Ioc (by nlinarith) le_rfl) (ball_subset_ball h1)).trans hU₀
  refine ⟨r, hr, hsub, fun y hy ↦ h y ?_ (hsub hy)⟩
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨?_, (mem_ball.1 hy.2).trans_le h2⟩
  rw [Real.dist_eq, abs_of_nonpos (by linarith [hy.1.2])]
  nlinarith [hy.1.1]

/-- The time derivative of a polynomial of parabolic degree two. -/
theorem timeDeriv_parabPoly (z : ℝ × 𝔼 d) (c a : ℝ) (l : (𝔼 d) →L[ℝ] ℝ)
    (B : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) (y : ℝ × 𝔼 d) : timeDeriv (parabPoly z c l B a) y = a := by
  have h1 : HasDerivAt (fun s : ℝ ↦ quadPoly z.2 c l B y.2 + a * (s - z.1)) (a * 1) y.1 :=
    (((hasDerivAt_id y.1).sub_const z.1).const_mul a).const_add _
  rw [mul_one] at h1
  exact h1.deriv

/-- The Hessian in space of a polynomial of parabolic degree two. -/
theorem spaceHessian_parabPoly (z : ℝ × 𝔼 d) (c a : ℝ) (l : (𝔼 d) →L[ℝ] ℝ)
    (B : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) (y : ℝ × 𝔼 d) :
    spaceHessian (parabPoly z c l B a) y = symmMatrix B := by
  rw [← hessian_quadPoly z.2 (c + a * (y.1 - z.1)) l B y.2, spaceHessian]
  congr 1
  ext x
  simp only [parabPoly, quadPoly]
  ring

/-- **A viscosity subsolution satisfies the inequality for its past jets.** -/
theorem IsParabolicViscositySub.le_of_isPastJet {G : Matrix (Fin d) (Fin d) ℝ → ℝ × (𝔼 d) → ℝ}
    (hG : IsUniformlyElliptic lam Lam fun M ↦ G M z) (hlL : lam ≤ Lam)
    (hu : IsParabolicViscositySub G U u) (hz : z ∈ U) {a : ℝ} {p : (𝔼 d) →L[ℝ] ℝ}
    {Q : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} (h : IsPastJet u z a p Q) : a ≤ G (symmMatrix Q) z := by
  obtain ⟨J, hJ⟩ : ∃ J : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ, ∀ a b, J a b = ⟪a, b⟫ :=
    ⟨innerSL ℝ, fun _ _ ↦ rfl⟩
  have key : ∀ ε : ℝ, 0 < ε → a - ε ≤ G (symmMatrix Q) z + Lam * d * (2 * ε) := by
    intro ε hε
    have h1 := hu.2 z hz (parabPoly z (u z) p (Q + (2 * ε) • J) (a - ε))
      contDiff_parabPoly.contDiffAt (by simp [parabPoly, quadPoly]) (by
      filter_upwards [h ε hε] with y hy hyz
      have h2 := hy hyz
      simp only [parabPoly, quadPoly, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, hJ, real_inner_self_eq_norm_sq]
      linarith)
    rw [timeDeriv_parabPoly, spaceHessian_parabPoly, symmMatrix_add_smul hJ] at h1
    exact h1.trans (hG.add_smul_one_le hlL (isSymm_symmMatrix Q) (by positivity : 0 ≤ 2 * ε))
  have h1 : Tendsto (fun ε : ℝ ↦ a - ε) (𝓝[>] 0) (𝓝 a) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have h2 : Tendsto (fun ε : ℝ ↦ G (symmMatrix Q) z + Lam * d * (2 * ε)) (𝓝[>] 0)
      (𝓝 (G (symmMatrix Q) z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  exact le_of_tendsto_of_tendsto h1 h2
    (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)

/-- Subtraction of a number from a uniformly elliptic operator. -/
theorem _root_.EllipticRegularity.IsUniformlyElliptic.sub_const
    (hF : IsUniformlyElliptic lam Lam F) (a : ℝ) : IsUniformlyElliptic lam Lam fun M ↦ F M - a :=
  fun M N hM hN ↦ by
    have h1 := hF M N hM hN
    dsimp only
    linarith

/-- `F(D²u) − ∂ₜu ≤ f` in the viscosity sense means that `−u` satisfies `F̃(D²(−u)) − ∂ₜ(−u) ≥ −f`
with `F̃ M = −F (−M)`. -/
theorem IsParabolicViscositySuper.neg
    (hu : IsParabolicViscositySuper (fun M y ↦ F M - f y) U u) :
    IsParabolicViscositySub (fun M y ↦ -F (-M) - -f y) U fun y ↦ -u y := by
  refine ⟨hu.1.neg, fun z hz φ hφ he hle ↦ ?_⟩
  have h1 := hu.2 z hz (fun y ↦ -φ y) hφ.neg (by rw [← he, neg_neg])
    (hle.mono fun y hy h ↦ by linarith [hy h])
  have ht : timeDeriv (fun y ↦ -φ y) z = -timeDeriv φ z := deriv.fun_neg
  dsimp only at h1 ⊢
  rw [spaceHessian_neg, ht] at h1
  linarith

/-- The Hessian in space is the matrix of the second derivatives in space. -/
theorem spaceHessian_eq_symmMatrix {φ : ℝ × (𝔼 d) → ℝ} (hφ : ContDiffAt ℝ 2 φ z) :
    spaceHessian φ z = symmMatrix (spaceFDeriv (spaceFDeriv φ) z) :=
  hessian_eq_symmMatrix (contDiffAt_slice hφ)

/-- **The difference of a viscosity subsolution and a supersolution.** -/
theorem IsParabolicViscositySub.isParabolicPucciSub_sub (hF : IsUniformlyElliptic lam Lam F)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (hU : IsPastOpen U) (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (hu : IsParabolicViscositySub (fun M y ↦ F M - f y) U u)
    (hv : IsParabolicViscositySuper (fun M y ↦ F M - g y) U v) :
    IsParabolicPucciSub lam Lam (fun y ↦ f y - g y) U fun y ↦ u y - v y := by
  obtain ⟨J, hJ⟩ : ∃ J : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ, ∀ a b, J a b = ⟪a, b⟫ :=
    ⟨innerSL ℝ, fun _ _ ↦ rfl⟩
  refine ⟨hu.1.sub hv.1, fun z hz φ hφ he hle ↦ ?_⟩
  set B := spaceFDeriv (spaceFDeriv φ) z with hB
  have hv' := hv.neg
  dsimp only
  rw [spaceHessian_eq_symmMatrix hφ, ← hB]
  have key : ∀ η : ℝ, 0 < η → timeDeriv φ z + (f z - g z) - 3 * η ≤
      pucciPlus lam Lam (symmMatrix B) + Lam * d * η := by
    intro η hη
    obtain ⟨r, hr, hrU, hrf⟩ := hU.exists_cylinder hz
      (((hf z hz).eventually (ball_mem_nhds _ hη)).and ((hg z hz).eventually (ball_mem_nhds _ hη)))
    obtain ⟨y₁, hy₁, y₂, hy₂, a₁, a₂, p₁, p₂, Q₁, Q₂, h₁, h₂, ha, hQ⟩ :=
      exists_isPastJet_of_past (v := fun y ↦ -v y) hr (hu.1.mono hrU) (hv'.1.mono hrU) hφ
        (by rw [← he]; ring) (hle.mono fun y hy h ↦ by linarith [hy h]) hη
    have a1 := hu.le_of_isPastJet (hF.sub_const _) hlL (hrU hy₁) h₁
    have a2 := hv'.le_of_isPastJet (hF.neg_comp_neg.sub_const _) hlL (hrU hy₂) h₂
    have a3 := hF.sub_le_pucciPlus (isSymm_symmMatrix Q₁) (isSymm_symmMatrix Q₂).neg
    rw [sub_neg_eq_add] at a3
    have hN : (symmMatrix (B + η • J - (Q₁ + Q₂))).PosSemidef := by
      refine posSemidef_symmMatrix fun a ↦ ?_
      have := hQ a
      simp only [_root_.sub_apply, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        hJ, real_inner_self_eq_norm_sq]
      linarith
    have a4 := pucciPlus_mono (M := symmMatrix Q₁ + symmMatrix Q₂) hl hlL hN
    have hsum : Q₁ + Q₂ + (B + η • J - (Q₁ + Q₂)) = B + η • J := by
      ext a b
      simp only [_root_.sub_apply, _root_.add_apply]
      ring
    rw [← symmMatrix_add, ← symmMatrix_add, hsum, symmMatrix_add_smul hJ, symmMatrix_add] at a4
    have a5 := (isUniformlyElliptic_pucciPlus hl hlL).add_smul_one_le hlL (isSymm_symmMatrix B)
      hη.le
    have b1 := (hrf y₁ hy₁).1
    have b2 := (hrf y₂ hy₂).2
    rw [Real.dist_eq] at b1 b2
    linarith [neg_abs_le (f y₁ - f z), le_abs_self (g y₂ - g z)]
  have h1 : Tendsto (fun η : ℝ ↦ timeDeriv φ z + (f z - g z) - 3 * η) (𝓝[>] 0)
      (𝓝 (timeDeriv φ z + (f z - g z))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have h2 : Tendsto (fun η : ℝ ↦ pucciPlus lam Lam (symmMatrix B) + Lam * d * η) (𝓝[>] 0)
      (𝓝 (pucciPlus lam Lam (symmMatrix B))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have h3 := le_of_tendsto_of_tendsto h1 h2
    (by filter_upwards [self_mem_nhdsWithin] with η hη using key η hη)
  linarith

/-- **The difference of a viscosity supersolution and a subsolution.** -/
theorem IsParabolicViscositySub.isParabolicPucciSuper_sub (hF : IsUniformlyElliptic lam Lam F)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (hU : IsPastOpen U) (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (hu : IsParabolicViscositySub (fun M y ↦ F M - f y) U u)
    (hv : IsParabolicViscositySuper (fun M y ↦ F M - g y) U v) :
    IsParabolicPucciSuper lam Lam (fun y ↦ g y - f y) U fun y ↦ v y - u y := by
  rw [isParabolicPucciSuper_neg_iff]
  simpa only [neg_sub] using hu.isParabolicPucciSub_sub hF hl hlL hU hf hg hv

/-! ### Solutions and their increments -/

/-- The function `u` is a **viscosity solution** of `F(D²u) − ∂ₜu = f` on `U`. -/
structure IsParabolicViscositySolution (F : Matrix (Fin d) (Fin d) ℝ → ℝ) (f : ℝ × (𝔼 d) → ℝ)
    (U : Set (ℝ × 𝔼 d)) (u : ℝ × (𝔼 d) → ℝ) : Prop where
  /-- The inequality `F(D²u) − ∂ₜu ≥ f`. -/
  sub : IsParabolicViscositySub (fun M y ↦ F M - f y) U u
  /-- The inequality `F(D²u) − ∂ₜu ≤ f`. -/
  super : IsParabolicViscositySuper (fun M y ↦ F M - f y) U u

/-- A viscosity solution is a solution on every smaller set. -/
theorem IsParabolicViscositySolution.mono (hu : IsParabolicViscositySolution F f U u)
    (h : V ⊆ U) : IsParabolicViscositySolution F f V u :=
  ⟨hu.sub.mono h, hu.super.mono h⟩

/-- Translates of viscosity subsolutions. -/
theorem IsParabolicViscositySub.comp_add_right
    (hu : IsParabolicViscositySub (fun M y ↦ F M - f y) U u) (h : ℝ × 𝔼 d) :
    IsParabolicViscositySub (fun M y ↦ F M - f (y + h)) ((· + h) ⁻¹' U) fun y ↦ u (y + h) := by
  refine ⟨hu.1.comp (by fun_prop) fun _ hx ↦ hx, fun z hz φ hφ he hle ↦ ?_⟩
  have hz' : z + h + -h = z := by abel
  have h1 := hu.2 (z + h) hz (fun y ↦ φ (y + -h))
    (ContDiffAt.comp (z + h) (by rwa [hz']) (by fun_prop)) (by rw [hz']; exact he) (by
      have hlim : Tendsto (fun y ↦ y + -h) (𝓝 (z + h)) (𝓝 z) :=
        Continuous.tendsto' (by fun_prop) _ _ hz'
      filter_upwards [hlim.eventually hle] with y hy hyz
      have h2 := hy (by simpa using hyz)
      simpa only [neg_add_cancel_right] using h2)
  have h2 : timeDeriv (fun y ↦ φ (y + -h)) (z + h) = timeDeriv φ z := by
    have h3 := deriv_comp_add_const (fun s ↦ φ (s, z.2)) (-h.1) (z.1 + h.1)
    rw [add_neg_cancel_right] at h3
    rw [timeDeriv, timeDeriv, ← h3]
    congr 1
    ext s
    congr 1
    ext1 <;> simp
  have h3 : spaceHessian (fun y ↦ φ (y + -h)) (z + h) = spaceHessian φ z := by
    have h4 := hessian_comp_smul_add (fun x ↦ φ (z.1, x)) 1 (-h.2) (z.2 + h.2)
    rw [one_pow, one_smul, one_smul, add_neg_cancel_right] at h4
    rw [spaceHessian, spaceHessian, ← h4]
    congr 1
    ext x
    congr 1
    ext1 <;> simp
  dsimp only at h1 ⊢
  rwa [h2, h3] at h1

/-- Translates of viscosity supersolutions. -/
theorem IsParabolicViscositySuper.comp_add_right
    (hu : IsParabolicViscositySuper (fun M y ↦ F M - f y) U u) (h : ℝ × 𝔼 d) :
    IsParabolicViscositySuper (fun M y ↦ F M - f (y + h)) ((· + h) ⁻¹' U) fun y ↦ u (y + h) := by
  have h1 := hu.neg.comp_add_right (F := fun M ↦ -F (-M)) (f := fun y ↦ -f y) h
  refine ⟨by simpa using h1.1.neg, fun z hz φ hφ he hle ↦ ?_⟩
  have h2 := h1.2 z hz (fun y ↦ -φ y) hφ.neg (by rw [← he])
    (hle.mono fun y hy hyz ↦ neg_le_neg (hy hyz))
  have ht : timeDeriv (fun y ↦ -φ y) z = -timeDeriv φ z := deriv.fun_neg
  dsimp only at h2 ⊢
  rw [spaceHessian_neg, neg_neg, ht] at h2
  linarith

/-- **The increments of a viscosity solution** satisfy the Pucci inequalities. -/
theorem IsParabolicViscositySolution.isParabolicPucci_increment
    (hu : IsParabolicViscositySolution F f U u) (hF : IsUniformlyElliptic lam Lam F) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (hf : ContinuousOn f U) (hV : IsPastOpen V) (hVU : V ⊆ U) {h : ℝ × 𝔼 d}
    (hVh : ∀ y ∈ V, y + h ∈ U) :
    IsParabolicPucciSub lam Lam (fun y ↦ f (y + h) - f y) V (fun y ↦ u (y + h) - u y) ∧
      IsParabolicPucciSuper lam Lam (fun y ↦ f (y + h) - f y) V (fun y ↦ u (y + h) - u y) := by
  have hfh : ContinuousOn (fun y ↦ f (y + h)) V := hf.comp (by fun_prop) hVh
  exact ⟨((hu.sub.comp_add_right h).mono hVh).isParabolicPucciSub_sub hF hl hlL hV hfh
      (hf.mono hVU) (hu.super.mono hVU),
    (hu.sub.mono hVU).isParabolicPucciSuper_sub hF hl hlL hV (hf.mono hVU) hfh
      ((hu.super.comp_add_right h).mono hVh)⟩

end EllipticRegularity.Parabolic
