import PDEResLib.KineticTheory.Boltzmann.CollisionGeometry.Geometry
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Germ

/-! # Collision invariants from a local collision identity

A differentiable function `ψ` with `ψ(v') + ψ(v⋆') = ψ(v) + ψ(v⋆)` for all collisions with small
positive deviation angle and small displacement is a collision invariant, `ψ ∈ span{1, v, |v|²}`.
This is the regular case of the null-space argument in Mouhot–Strain (2007).
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- If `0 ≤ r`, then `postVel (x + r • (e : Vel d)) (x - r • (e : Vel d)) σ` equals `x + r • (σ :
Vel d)` and `postVelStar (x + r • (e : Vel d)) (x - r • (e : Vel d)) σ` equals `x - r • (σ : Vel
d)`. -/
private theorem center_postVel (x : Vel d) {r : ℝ} (hr : 0 ≤ r)
    (e σ : sphere (0 : Vel d) 1) :
    postVel (x + r • (e : Vel d)) (x - r • (e : Vel d)) σ = x + r • (σ : Vel d) ∧
    postVelStar (x + r • (e : Vel d)) (x - r • (e : Vel d)) σ = x - r • (σ : Vel d) := by
  have hs : x + r • (e : Vel d) + (x - r • (e : Vel d)) = (2 : ℝ) • x := by
    module
  have hd : x + r • (e : Vel d) - (x - r • (e : Vel d)) = (2 * r) • (e : Vel d) := by
    module
  have hn : ‖(2 * r) • (e : Vel d)‖ / 2 = r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_eq_of_mem_sphere e, mul_one]
    ring
  simp only [postVel, postVelStar, hs, hd, hn, smul_smul, one_div,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul, and_self]

/-- If `0 < r`, then `deviationAngle (x + r • (e : Vel d) - (x - r • (e : Vel d))) σ` equals
`Real.arccos ⟪(e : Vel d), (σ : Vel d)⟫`. -/
private theorem deviationAngle_center (x : Vel d) {r : ℝ} (hr : 0 < r)
    (e σ : sphere (0 : Vel d) 1) :
    deviationAngle (x + r • (e : Vel d) - (x - r • (e : Vel d))) σ =
      Real.arccos ⟪(e : Vel d), (σ : Vel d)⟫ := by
  have hd : x + r • (e : Vel d) - (x - r • (e : Vel d)) = (2 * r) • (e : Vel d) := by
    module
  rw [hd, deviationAngle, real_inner_smul_left, norm_smul,
    Real.norm_of_nonneg (by positivity), norm_eq_of_mem_sphere e, mul_one,
    mul_div_cancel_left₀ _ (by positivity : (2 * r : ℝ) ≠ 0)]

/-- If `Real.arccos ⟪(e : Vel d), (σ : Vel d)⟫ = 0`, then `e` equals `σ`. -/
private theorem eq_of_unit_arccos_inner_eq_zero
    (e σ : sphere (0 : Vel d) 1)
    (h : Real.arccos ⟪(e : Vel d), (σ : Vel d)⟫ = 0) : e = σ := by
  have habs : |⟪(e : Vel d), (σ : Vel d)⟫| ≤ 1 := by
    have hle := abs_real_inner_le_norm (e : Vel d) (σ : Vel d)
    rwa [norm_eq_of_mem_sphere e, norm_eq_of_mem_sphere σ, one_mul] at hle
  obtain ⟨h₁, h₂⟩ := abs_le.mp habs
  have hc := Real.cos_arccos h₁ h₂
  rw [h, Real.cos_zero] at hc
  have hz := norm_sub_sq_real (e : Vel d) (σ : Vel d)
  rw [norm_eq_of_mem_sphere e, norm_eq_of_mem_sphere σ, ← hc] at hz
  have hn : ‖(e : Vel d) - (σ : Vel d)‖ = 0 := by nlinarith
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hn))

/-- An identity holding for small positive scattering angles and small displacements
forces the sum on every centered velocity sphere to be independent of direction. -/
theorem center_sum_eq_of_local_collision_identity (hd : 2 ≤ d) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {g : Vel d → ℝ}
    (hg : ∀ v vs : Vel d, ∀ σ : sphere (0 : Vel d) 1,
      0 < ‖v - vs‖ → deviationAngle (v - vs) σ ∈ Ioo 0 θ₀ →
        ‖postVel v vs σ - v‖ < 1 →
        g (postVel v vs σ) + g (postVelStar v vs σ) = g v + g vs)
    (x : Vel d) {r : ℝ} (hr : 0 ≤ r) (e σ : sphere (0 : Vel d) 1) :
    g (x + r • (σ : Vel d)) + g (x - r • (σ : Vel d)) =
      g (x + r • (e : Vel d)) + g (x - r • (e : Vel d)) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have hrank : 1 < Module.rank ℝ (Vel d) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < d by omega)
  haveI : PreconnectedSpace (sphere (0 : Vel d) 1) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere hrank _ _)
  let F (ω : sphere (0 : Vel d) 1) := g (x + r • (ω : Vel d)) + g (x - r • (ω : Vel d))
  apply eq_of_germ_isConstant (f := F) (x := σ) (x' := e)
  intro u
  refine ⟨F u, ?_⟩
  change ∀ᶠ w in 𝓝 u, F w = F u
  have ha : Continuous (fun w : sphere (0 : Vel d) 1 =>
      Real.arccos ⟪(u : Vel d), (w : Vel d)⟫) :=
    Real.continuous_arccos.comp (continuous_const.inner continuous_subtype_val)
  have hθu : Real.arccos ⟪(u : Vel d), (u : Vel d)⟫ = 0 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow, Real.arccos_one]
  have hangle : ∀ᶠ w : sphere (0 : Vel d) 1 in 𝓝 u,
      Real.arccos ⟪(u : Vel d), (w : Vel d)⟫ < θ₀ :=
    ha.continuousAt (isOpen_Iio.mem_nhds (hθu.symm ▸ hθ₀))
  have hsub : Continuous (fun w : sphere (0 : Vel d) 1 => (w : Vel d) - (u : Vel d)) :=
    continuous_subtype_val.sub continuous_const
  have hstep : Continuous (fun w : sphere (0 : Vel d) 1 => ‖r • ((w : Vel d) - u)‖) :=
    (hsub.const_smul r).norm
  have hmove : ∀ᶠ w : sphere (0 : Vel d) 1 in 𝓝 u, ‖r • ((w : Vel d) - u)‖ < 1 :=
    hstep.continuousAt (isOpen_Iio.mem_nhds (by
      change ‖r • ((u : Vel d) - (u : Vel d))‖ < (1 : ℝ)
      simpa only [sub_self, smul_zero, norm_zero] using (zero_lt_one : (0 : ℝ) < 1)))
  filter_upwards [hangle, hmove] with w hwθ hwstep
  rcases (Real.arccos_nonneg ⟪(u : Vel d), (w : Vel d)⟫).eq_or_lt with hz | hp
  · rw [← eq_of_unit_arccos_inner_eq_zero u w hz.symm]
  have hv : 0 < ‖x + r • (u : Vel d) - (x - r • (u : Vel d))‖ := by
    rw [show x + r • (u : Vel d) - (x - r • (u : Vel d)) = (2 * r) • (u : Vel d) by module,
      norm_smul, Real.norm_of_nonneg (by positivity), norm_eq_of_mem_sphere u, mul_one]
    positivity
  have h := hg (x + r • (u : Vel d)) (x - r • (u : Vel d)) w hv
    (by rw [deviationAngle_center x hr]; exact ⟨hp, hwθ⟩)
    (by rw [(center_postVel x hr.le u w).1,
      show x + r • (w : Vel d) - (x + r • (u : Vel d)) = r • ((w : Vel d) - u) by module]
        exact hwstep)
  rw [(center_postVel x hr.le u w).1, (center_postVel x hr.le u w).2] at h
  exact h

/-- A direction-independent centered sum gives zero mixed rectangular differences in
orthogonal directions. -/
theorem rectangle_eq_of_center_sum_eq {g : Vel d → ℝ}
    (hg : ∀ x h k : Vel d, ‖h‖ = ‖k‖ →
      g (x + h) + g (x - h) = g (x + k) + g (x - k))
    (x h k : Vel d) (ho : ⟪h, k⟫ = 0) :
    g (x + h + k) + g x = g (x + h) + g (x + k) := by
  have hnorm : ‖h + k‖ = ‖h - k‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real, norm_sub_sq_real, ho]
    ring
  have hnorm' : ‖(1 / 2 : ℝ) • (h + k)‖ = ‖(1 / 2 : ℝ) • (h - k)‖ := by
    rw [norm_smul, norm_smul, hnorm]
  have heq := hg (x + (1 / 2 : ℝ) • (h + k))
    ((1 / 2 : ℝ) • (h + k)) ((1 / 2 : ℝ) • (h - k)) hnorm'
  rw [show x + (1 / 2 : ℝ) • (h + k) + (1 / 2 : ℝ) • (h + k) = x + h + k by module,
    add_sub_cancel_right,
    show x + (1 / 2 : ℝ) • (h + k) + (1 / 2 : ℝ) • (h - k) = x + h by module,
    show x + (1 / 2 : ℝ) • (h + k) - (1 / 2 : ℝ) • (h - k) = x + k by module] at heq
  exact heq

/-- The angular propagation result in the form of a direction-independent centered sum. -/
theorem center_sum_eq_of_norm_eq_of_local_collision_identity
    (hd : 2 ≤ d) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {g : Vel d → ℝ}
    (hg : ∀ v vs : Vel d, ∀ σ : sphere (0 : Vel d) 1,
      0 < ‖v - vs‖ → deviationAngle (v - vs) σ ∈ Ioo 0 θ₀ →
        ‖postVel v vs σ - v‖ < 1 →
        g (postVel v vs σ) + g (postVelStar v vs σ) = g v + g vs)
    (x h k : Vel d) (hn : ‖h‖ = ‖k‖) :
    g (x + h) + g (x - h) = g (x + k) + g (x - k) := by
  by_cases hh : h = 0
  · subst h
    rw [norm_zero, eq_comm, norm_eq_zero] at hn
    subst k
    rfl
  have hr := norm_pos_iff.mpr hh
  let e : sphere (0 : Vel d) 1 :=
    ⟨‖h‖⁻¹ • h, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne'])⟩
  let σ : sphere (0 : Vel d) 1 :=
    ⟨‖h‖⁻¹ • k, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← hn, inv_mul_cancel₀ hr.ne'])⟩
  have he : ‖h‖ • (e : Vel d) = h := by
    change ‖h‖ • (‖h‖⁻¹ • h) = h
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hs : ‖h‖ • (σ : Vel d) = k := by
    change ‖h‖ • (‖h‖⁻¹ • k) = k
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  simpa only [he, hs] using center_sum_eq_of_local_collision_identity hd hθ₀ hg x hr.le σ e

/-- The gradient jump of a smooth collision invariant is orthogonal to each direction
perpendicular to the velocity difference. -/
theorem inner_gradient_sub_eq_zero_of_center_sum_eq {g : Vel d → ℝ} {G : Vel d → Vel d}
    (hG : ∀ x, HasGradientAt g (G x) x)
    (hg : ∀ x h k : Vel d, ‖h‖ = ‖k‖ →
      g (x + h) + g (x - h) = g (x + k) + g (x - k))
    (v w y : Vel d) (hy : ⟪y, v - w⟫ = 0) : ⟪G v - G w, y⟫ = 0 := by
  have hre (t : ℝ) : g (v + t • y) - g v = g (w + t • y) - g w := by
    have h := rectangle_eq_of_center_sum_eq hg w (t • y) (v - w)
      (by rw [real_inner_smul_left, hy, mul_zero])
    rw [show w + t • y + (v - w) = v + t • y by abel, show w + (v - w) = v by abel] at h
    linarith
  have hline (x : Vel d) : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
  have hder (x : Vel d) :
      HasDerivAt (fun t : ℝ => g (x + t • y) - g x) ⟪G x, y⟫ 0 := by
    have hD := (hG x).hasFDerivAt
    rw [show x = x + (0 : ℝ) • y by simp] at hD
    simpa using (hD.comp_hasDerivAt 0 (hline x)).sub_const (g x)
  have he := (hder v).unique (show HasDerivAt (fun t => g (v + t • y) - g v)
      ⟪G w, y⟫ 0 from (funext hre).symm ▸ hder w)
  rw [inner_sub_left, he, sub_self]

/-- If `∀ v w y : Vel d, ⟪y, v - w⟫ = 0 → ⟪G v - G w, y⟫ = 0`, then there exists `c : ℝ` such that
`c • (v - w)` equals `G v - G w`. -/
private theorem exists_smul_eq_sub_of_inner_sub_eq_zero {G : Vel d → Vel d}
    (hG : ∀ v w y : Vel d, ⟪y, v - w⟫ = 0 → ⟪G v - G w, y⟫ = 0) (v w : Vel d) :
    ∃ c : ℝ, c • (v - w) = G v - G w := by
  have h : G v - G w ∈ (ℝ ∙ (v - w))ᗮᗮ := by
    rw [Submodule.mem_orthogonal']
    intro y hy
    have hy' : ⟪v - w, y⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy
    exact hG _ _ _ (by rw [real_inner_comm]; exact hy')
  rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at h
  exact h

/-- If `2 ≤ d` and `∀ v w y : Vel d, ⟪y, v - w⟫ = 0 → ⟪G v - G w, y⟫ = 0`, then there exists `c :
ℝ` such that for every `v : Vel d`, `G v` equals `G 0 + c • v`. -/
private theorem exists_eq_add_smul_of_inner_sub_eq_zero (hd : 2 ≤ d) {G : Vel d → Vel d}
    (hG : ∀ v w y : Vel d, ⟪y, v - w⟫ = 0 → ⟪G v - G w, y⟫ = 0) :
    ∃ c : ℝ, ∀ v : Vel d, G v = G 0 + c • v := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨e, he⟩ := exists_ne (0 : Vel d)
  choose c hc using exists_smul_eq_sub_of_inner_sub_eq_zero hG
  let a (v : Vel d) := c v 0
  have ha (v : Vel d) : a v • v = G v - G 0 := by simpa [a] using hc v 0
  have hpair (v w : Vel d) (hv : v ≠ 0) (hw : w ∉ ℝ ∙ v) : a v = a w := by
    have heq : (a w - c v w) • w = (a v - c v w) • v := by
      rw [sub_smul, sub_smul, ha w, ha v]
      have hs : c v w • v - c v w • w = G v - G w := by simpa only [smul_sub] using hc v w
      rw [← sub_eq_zero]
      rw [show (G w - G 0) - c v w • w - ((G v - G 0) - c v w • v) =
        (c v w • v - c v w • w) - (G v - G w) by abel, hs, sub_self]
    have h₁ : a w - c v w = 0 := by
      by_contra hn
      apply hw
      refine Submodule.mem_span_singleton.mpr ⟨(a w - c v w)⁻¹ * (a v - c v w), ?_⟩
      rw [← smul_smul, ← heq, smul_smul, inv_mul_cancel₀ hn, one_smul]
    have h₂ : a v - c v w = 0 := by
      rw [h₁, zero_smul] at heq
      exact (smul_eq_zero.mp heq.symm).resolve_right hv
    linarith
  have hex : ∃ z : Vel d, z ∉ ℝ ∙ e := by
    by_contra! h
    have hspan : (ℝ ∙ e : Submodule ℝ (Vel d)) = ⊤ := by
      ext z
      simp [h z]
    have hf := finrank_span_singleton (K := ℝ) he
    rw [hspan, finrank_top, finrank_euclideanSpace_fin] at hf
    omega
  obtain ⟨z, hz⟩ := hex
  refine ⟨a e, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hv' : a v = a e := by
    by_cases hm : v ∈ ℝ ∙ e
    · have hve : (ℝ ∙ v : Submodule ℝ (Vel d)) ≤ ℝ ∙ e := Submodule.span_le.mpr (by simpa)
      exact (hpair v z hv (fun h => hz (hve h))).trans (hpair e z he hz).symm
    · exact (hpair e v he hm).symm
  have hh := ha v
  rw [hv'] at hh
  rw [hh]
  abel

/-- A differentiable function satisfying the local collision identity is a collision invariant. -/
theorem isCollisionInvariant_of_differentiable_of_local_collision_identity
    (hd : 2 ≤ d) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {g : Vel d → ℝ}
    (hD : Differentiable ℝ g)
    (hg : ∀ v vs : Vel d, ∀ σ : sphere (0 : Vel d) 1,
      0 < ‖v - vs‖ → deviationAngle (v - vs) σ ∈ Ioo 0 θ₀ →
        ‖postVel v vs σ - v‖ < 1 →
        g (postVel v vs σ) + g (postVelStar v vs σ) = g v + g vs) :
    IsCollisionInvariant g := by
  let G := gradient g
  have hG (x : Vel d) : HasGradientAt g (G x) x :=
    (hD x).hasFDerivAt.hasGradientAt
  have hcenter := center_sum_eq_of_norm_eq_of_local_collision_identity hd hθ₀ hg
  obtain ⟨c, hc⟩ := exists_eq_add_smul_of_inner_sub_eq_zero hd
    (inner_gradient_sub_eq_zero_of_center_sum_eq hG hcenter)
  refine ⟨g 0, G 0, c / 2, ?_⟩
  let p (v : Vel d) := g 0 + ⟪G 0, v⟫ + (c / 2) * ‖v‖ ^ 2
  have hP (x : Vel d) : HasGradientAt p (G x) x := by
    have hl := (innerSL ℝ (G 0)).hasFDerivAt (x := x)
    have hq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (c / 2)
    have h := (hl.const_add (g 0)).add hq
    rw [hasGradientAt_iff_hasFDerivAt]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
    rw [hc x]
    simp only [add_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, smul_eq_mul,
      inner_add_left, real_inner_smul_left]
    ring
  have hgP : g = p := eq_of_fderiv_eq hD (fun x => (hP x).hasFDerivAt.differentiableAt)
    (fun x => (hG x).hasFDerivAt.fderiv.trans (hP x).hasFDerivAt.fderiv.symm) 0 (by simp [p])
  intro v
  exact congrFun hgP v

end KineticTheory.Boltzmann
