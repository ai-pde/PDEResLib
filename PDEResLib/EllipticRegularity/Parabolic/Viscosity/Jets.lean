import Mathlib.Analysis.InnerProductSpace.ProdL2
import PDEResLib.EllipticRegularity.Elliptic.Viscosity.Solutions
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Regularity.Cylinder
import PDEResLib.EllipticRegularity.Parabolic.Schauder.SpaceTime
import PDEResLib.Toolkit.Calculus.Convex.SupConvolutionContact
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderTwoBound

/-!
# Parabolic jets and the theorem on sums

A **past jet** of a function `u(t, x)` at `z = (t₀, x₀)` consists of a number `a`, a linear form `p`
and a quadratic form `Q` with
 `u(t, x) ≤ u(z) + a (t − t₀) + p(x − x₀) + ½ Q(x − x₀, x − x₀) + o(|t − t₀| + |x − x₀|²)`, `t ≤
t₀`.

If `u + v` is touched from above at `z₀`, at the times `t ≤ t₀`, by a function `φ` of class `C²`,
then there are jets of `u` and of `v` at points near `z₀` for which the sum of the numbers `a` is
almost at least `∂ₜφ(z₀)` and the sum of the quadratic forms is almost at most `D²φ(z₀)`. The
functions `u` and `v` are only continuous.

## Main definitions

* `IsPastJet`: past jets.

## Main results

* `exists_isPastJet_of_eventually_le`: the theorem on sums at an interior point.
* `exists_interior_contact`: a contact point at which only past times are considered is approximated
  by contact points in the usual sense.
* `exists_isPastJet_of_past`: the **theorem on sums** for contact at past times.

## References

* M. G. Crandall, H. Ishii, *The maximum principle for semicontinuous functions*, Differential
  Integral Equations 3, 1990.
* M. G. Crandall, H. Ishii, P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. 27, 1992, Section 8.
-/

open Metric Filter Topology Set PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace EllipticRegularity.Parabolic

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The triple `(a, p, Q)` is a **past jet** of `u` at `z`: at the times `t ≤ z.1`, the function `u`
lies below the corresponding polynomial up to `o(|t - z.1| + |x - z.2|²)`. -/
def IsPastJet (u : ℝ × E → ℝ) (z : ℝ × E) (a : ℝ) (p : E →L[ℝ] ℝ) (Q : E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 z, y.1 ≤ z.1 → u y ≤ u z + a * (y.1 - z.1) + p (y.2 - z.2) +
    1 / 2 * Q (y.2 - z.2) (y.2 - z.2) + ε * ((z.1 - y.1) + ‖y.2 - z.2‖ ^ 2)

/-- The space-time `ℝ × E` is isomorphic to an inner product space in which the norm of `(t, x)` is
`(t² + |x|²)^{1/2}`. -/
theorem exists_innerProductSpace_prod (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W) (T : (ℝ × E) ≃L[ℝ] W),
      ∀ y, ‖T y‖ ^ 2 = y.1 ^ 2 + ‖y.2‖ ^ 2 :=
  ⟨WithLp 2 (ℝ × E), inferInstance, inferInstance,
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm, fun y ↦ by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp⟩

section PairNorm

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {T : (ℝ × E) ≃L[ℝ] W}

/-- The norm of the unit vector in the direction of time. -/
theorem norm_time_of_pairNorm (hT : ∀ y, ‖T y‖ ^ 2 = y.1 ^ 2 + ‖y.2‖ ^ 2) : ‖T (1, 0)‖ = 1 := by
  have h := hT (1, 0)
  rw [norm_zero, zero_pow two_ne_zero, add_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h

/-- Vectors in the directions of space have the same norm. -/
theorem norm_space_of_pairNorm (hT : ∀ y, ‖T y‖ ^ 2 = y.1 ^ 2 + ‖y.2‖ ^ 2) (a : E) :
    ‖T (0, a)‖ = ‖a‖ := by
  have h := hT (0, a)
  rw [zero_pow two_ne_zero, zero_add] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The inclusion of the space into the inner product space of pairs. -/
def spaceIncl (T : (ℝ × E) ≃L[ℝ] W) : E →L[ℝ] W :=
  (T : (ℝ × E) →L[ℝ] W).comp (ContinuousLinearMap.inr ℝ ℝ E)

/-- The value of the inclusion. -/
theorem spaceIncl_apply (T : (ℝ × E) ≃L[ℝ] W) (a : E) : spaceIncl T a = T (0, a) := rfl

/-- **Jets from expansions in space and time.** A function `u` which lies near `z`, at the times
`t ≤ z.1`, below `Φ - c`, with equality at `z`, where `Φ` has a second-order expansion at `z` in all
variables, has a past jet given by the time derivative and the second derivatives in space. The
terms of the quadratic form which contain the time are of higher order. -/
theorem isPastJet_of_hasTaylorTwoAt_prod {u Φ : ℝ × E → ℝ} {c : ℝ} {z : ℝ × E}
    {L : (ℝ × E) →L[ℝ] ℝ} {Q : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ} (h : HasTaylorTwoAt Φ L Q z)
    (hc : u z = Φ z - c) (hle : ∀ᶠ y in 𝓝 z, y.1 ≤ z.1 → u y ≤ Φ y - c) :
    IsPastJet u z (L (1, 0)) (L.comp (ContinuousLinearMap.inr ℝ ℝ E))
      (Q.bilinearComp (ContinuousLinearMap.inr ℝ ℝ E) (ContinuousLinearMap.inr ℝ ℝ E)) := by
  intro ε hε
  obtain ⟨C, hC, hQ⟩ := Q.isBoundedBilinearMap.bound
  simp only [Real.norm_eq_abs] at hQ
  have hη : 0 < min 1 (ε / (2 * C)) := by positivity
  filter_upwards [hle, Asymptotics.isLittleO_iff.1 h (half_pos hε), ball_mem_nhds z hη]
    with y h1 h2 h3 ht
  rw [mem_ball, dist_eq_norm, lt_min_iff, lt_div_iff₀ (by positivity)] at h3
  rw [norm_pow, norm_norm, Real.norm_eq_abs] at h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.inr_apply]
  obtain ⟨t, htd⟩ : ∃ t, t = z.1 - y.1 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = y.2 - z.2 := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by linarith
  have hyz : y - z = (0, x) - t • ((1, 0) : ℝ × E) := by ext1 <;> simp [htd, hx]
  have hn : ‖y - z‖ = max t ‖x‖ := by
    rw [hx, Prod.norm_def, Prod.fst_sub, Real.norm_eq_abs, abs_sub_comm, ← htd, abs_of_nonneg ht0,
      Prod.snd_sub]
  have h4 : L (y - z) = L (0, x) - t * L (1, 0) := by
    rw [hyz, map_sub, map_smul, smul_eq_mul]
  have h5 : Q (y - z) (y - z) = Q (0, x) (0, x) - t * (Q (1, 0) (y - z) + Q (0, x) (1, 0)) := by
    have h6 : Q (y - z) (y - z) = Q (0, x) (y - z) - t * Q (1, 0) (y - z) := by
      conv_lhs => rw [show Q (y - z) = Q (0, x) - t • Q (1, 0) by rw [← map_smul, ← map_sub, ← hyz]]
      rfl
    have h7 : Q (0, x) (y - z) = Q (0, x) (0, x) - t * Q (0, x) (1, 0) := by
      rw [hyz, map_sub, map_smul, smul_eq_mul]
    linarith
  -- the terms which contain the time
  have h6 : -(Q (1, 0) (y - z) + Q (0, x) (1, 0)) ≤ ε := by
    have h7 := hQ (1, 0) (y - z)
    have h8 := hQ (0, x) (1, 0)
    have h9 : C * ‖x‖ ≤ C * ‖y - z‖ := by
      gcongr
      exact hn ▸ le_max_right _ _
    simp only [Prod.norm_mk, norm_zero, norm_one, max_eq_left zero_le_one, mul_one,
      max_eq_right (norm_nonneg x)] at h7 h8
    linarith [neg_le_abs (Q (1, 0) (y - z)), neg_le_abs (Q (0, x) (1, 0))]
  have h7 : ‖y - z‖ ^ 2 ≤ t + ‖x‖ ^ 2 := by
    rw [hn] at h3 ⊢
    rcases max_cases t ‖x‖ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at h3 ⊢
    · nlinarith [sq_nonneg ‖x‖]
    · linarith
  have h8 := mul_le_mul_of_nonneg_left h7 (half_pos hε).le
  have h9 := mul_le_mul_of_nonneg_left h6 ht0
  have h10 : 0 ≤ ε * ‖x‖ ^ 2 := by positivity
  rw [← hx, ← htd, show y.1 - z.1 = -t by rw [htd]; ring]
  linarith [h1 ht, (le_abs_self _).trans h2]

/-- **Jets from expansions.** A function which lies, after a translation in space-time, below a
function with a second-order expansion in all variables, with equality at one point, has a past
jet given by the time derivative and the second derivatives in space. -/
theorem isPastJet_of_hasTaylorTwoAt (_hT : ∀ y, ‖T y‖ ^ 2 = y.1 ^ 2 + ‖y.2‖ ^ 2)
    {u : ℝ × E → ℝ} {U : W → ℝ} {c : ℝ} {x : W} {z : ℝ × E} {L : W →L[ℝ] ℝ}
    {Q : W →L[ℝ] W →L[ℝ] ℝ} (h : HasTaylorTwoAt U L Q x)
    (hc : u z = U x - c) (hle : ∀ᶠ y in 𝓝 z, u y ≤ U (T (y - z) + x) - c) :
    IsPastJet u z (L (T (1, 0))) (L.comp (spaceIncl T))
      (Q.bilinearComp (spaceIncl T) (spaceIncl T)) := by
  have hlim : Tendsto (fun y ↦ T (y - z) + x) (𝓝 z) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hT' : HasTaylorTwoAt (fun y ↦ U (T (y - z) + x)) (L.comp (T : (ℝ × E) →L[ℝ] W))
      (Q.bilinearComp (T : (ℝ × E) →L[ℝ] W) (T : (ℝ × E) →L[ℝ] W)) z := by
    have h1 : (fun y ↦ ‖T (y - z) + x - x‖ ^ 2) =O[𝓝 z] fun y ↦ ‖y - z‖ ^ 2 := by
      simp only [add_sub_cancel_right]
      exact (T.isBigO_comp (fun y ↦ y - z) (𝓝 z)).norm_norm.pow 2
    refine ((h.comp_tendsto hlim).congr_left fun y ↦ ?_).trans_isBigO h1
    simp only [Function.comp_apply, add_sub_cancel_right, sub_self, map_zero, zero_add,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearEquiv.coe_coe]
  intro ε hε
  exact isPastJet_of_hasTaylorTwoAt_prod hT' (by simpa using hc) (hle.mono fun y hy _ ↦ hy) ε hε

/-- **Jets from sup-convolutions.** If the sup-convolution of `g` in the coordinates of `W` has a
second-order expansion at `x`, and the supremum is attained at an interior point `y` of `K`, then
the coefficients give a past jet of `g` at the point with the coordinates `y`. -/
private theorem isPastJet_of_supConvolution (hT : ∀ y, ‖T y‖ ^ 2 = y.1 ^ 2 + ‖y.2‖ ^ 2)
    {g : ℝ × E → ℝ} {K : Set W} (hK : IsCompact K) (hg : ContinuousOn (g ∘ T.symm) K) {ε : ℝ}
    {x y : W} (hy : K ∈ 𝓝 y)
    (hm : supConvolution K ε (g ∘ T.symm) x = (g ∘ T.symm) y - ‖x - y‖ ^ 2 / (2 * ε))
    {L : W →L[ℝ] ℝ} {Q : W →L[ℝ] W →L[ℝ] ℝ}
    (h : HasTaylorTwoAt (supConvolution K ε (g ∘ T.symm)) L Q x) :
    IsPastJet g (T.symm y) (L (T (1, 0))) (L.comp (spaceIncl T))
      (Q.bilinearComp (spaceIncl T) (spaceIncl T)) := by
  refine isPastJet_of_hasTaylorTwoAt hT (c := -(‖x - y‖ ^ 2 / (2 * ε))) h
    (by rw [hm, Function.comp_apply]; ring) ?_
  filter_upwards [(T.continuous.tendsto' (T.symm y) y (T.apply_symm_apply y)).eventually hy]
    with q hq
  have h2 := le_supConvolution hK hg ε (T (q - T.symm y) + x) hq
  rw [Function.comp_apply, T.symm_apply_apply, map_sub, T.apply_symm_apply,
    show T q - y + x - T q = x - y by abel] at h2
  rw [map_sub, T.apply_symm_apply]
  linarith

/-- The time derivative in the coordinates of `W`. -/
private theorem timeDeriv_eq_fderiv_comp_symm (T : (ℝ × E) ≃L[ℝ] W) {ψ : ℝ × E → ℝ} {z : ℝ × E}
    (hψ : ContDiffAt ℝ 2 ψ z) :
    timeDeriv ψ z = fderiv ℝ (ψ ∘ T.symm) (T z) (T (1, 0)) := by
  rw [T.symm.comp_right_fderiv, T.symm_apply_apply,
    timeDeriv_eq_fderiv (hψ.differentiableAt two_ne_zero)]
  simp

/-- The second derivatives in space in the coordinates of `W`. -/
private theorem spaceFDeriv_spaceFDeriv_eq_fderiv_comp_symm (T : (ℝ × E) ≃L[ℝ] W)
    {ψ : ℝ × E → ℝ} {z : ℝ × E} (hψ : ContDiffAt ℝ 2 ψ z) (b : E) :
    spaceFDeriv (spaceFDeriv ψ) z b b =
      fderiv ℝ (fderiv ℝ (ψ ∘ T.symm)) (T z) (T (0, b)) (T (0, b)) := by
  have h1 : fderiv ℝ T.symm = fun _ ↦ (T.symm : W →L[ℝ] ℝ × E) := funext fun _ ↦ T.symm.fderiv
  rw [spaceFDeriv_spaceFDeriv_apply hψ, fderiv_fderiv_comp_apply (by rwa [T.symm_apply_apply])
    T.symm.contDiff.contDiffAt, h1]
  simp

end PairNorm

variable [FiniteDimensional ℝ E] {u v w φ ψ : ℝ × E → ℝ} {z z₀ : ℝ × E}

/-- **The theorem on sums at an interior point.** -/
theorem exists_isPastJet_of_eventually_le {V : Set (ℝ × E)} (hV : V ∈ 𝓝 z)
    (hu : ContinuousOn u V) (hv : ContinuousOn v V) (hψ : ContDiffAt ℝ 2 ψ z)
    (h0 : u z + v z = ψ z) (hle : ∀ᶠ y in 𝓝 z, u y + v y ≤ ψ y) {η : ℝ} (hη : 0 < η) :
    ∃ y₁ ∈ V, ∃ y₂ ∈ V, ∃ (a₁ a₂ : ℝ) (p₁ p₂ : E →L[ℝ] ℝ) (Q₁ Q₂ : E →L[ℝ] E →L[ℝ] ℝ),
      IsPastJet u y₁ a₁ p₁ Q₁ ∧ IsPastJet v y₂ a₂ p₂ Q₂ ∧ timeDeriv ψ z - η ≤ a₁ + a₂ ∧
      ∀ b, Q₁ b b + Q₂ b b ≤ spaceFDeriv (spaceFDeriv ψ) z b b + η * ‖b‖ ^ 2 := by
  obtain ⟨W, _, _, T, hT⟩ := exists_innerProductSpace_prod E
  have : FiniteDimensional ℝ W := T.toLinearEquiv.finiteDimensional
  have hΨ : ContDiffAt ℝ 2 (ψ ∘ T.symm) (T z) :=
    ContDiffAt.comp (T z) (by rwa [T.symm_apply_apply]) T.symm.contDiff.contDiffAt
  obtain ⟨J, hJ⟩ : ∃ J : W →L[ℝ] W →L[ℝ] ℝ, ∀ a b, J a b = ⟪a, b⟫ :=
    ⟨innerSL ℝ, fun _ _ ↦ rfl⟩
  have hlim : Tendsto T.symm (𝓝 (T z)) (𝓝 z) :=
    T.symm.continuous.tendsto' _ _ (T.symm_apply_apply z)
  have hη4 : 0 < η / 4 := by positivity
  have hmaj := eventually_add_sq_le_quadratic hΨ hJ hη4
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = fderiv ℝ (fderiv ℝ (ψ ∘ T.symm)) (T z) + (4 * (η / 4)) • J :=
    ⟨_, rfl⟩
  rw [← hQ] at hmaj
  have hQs : ∀ᶠ y in 𝓝 (T z), ‖Q‖ * ‖y - T z‖ < η / 2 :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp) :
      Tendsto (fun y ↦ ‖Q‖ * ‖y - T z‖) _ (𝓝 0)).eventually_lt_const (by positivity)
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((hmaj.and (hlim.eventually hle)).and ((hlim.eventually hV).and hQs))
  have hmaps : MapsTo T.symm (closedBall (T z) R) V := fun y hy ↦ (hball hy).2.1
  have hu' := hu.comp T.symm.continuous.continuousOn hmaps
  have hv' := hv.comp T.symm.continuous.continuousOn hmaps
  obtain ⟨ε, x, y₁, y₂, L₁, L₂, Q₁, Q₂, hx, hy₁, hy₂, hm₁, hm₂, h₁, h₂, hQQ, hLL⟩ :=
    exists_supConvolution_contact (L := fderiv ℝ (ψ ∘ T.symm) (T z)) (Q := Q) (c := ψ z)
      (δ := η / 2) hR hη4 (by positivity) hu' hv' (by simpa using h0) fun y hy ↦ by
        have h1 := (hball hy).1.1
        rw [Function.comp_apply, Function.comp_apply, T.symm_apply_apply] at h1
        have h2 := (hball hy).1.2
        simp only [Function.comp_apply]
        linarith
  have hK : IsCompact (closedBall (T z) R) := isCompact_closedBall _ _
  refine ⟨T.symm y₁, hmaps (ball_subset_closedBall hy₁), T.symm y₂,
    hmaps (ball_subset_closedBall hy₂), _, _, _, _, _, _,
    isPastJet_of_supConvolution hT hK hu' (closedBall_mem_nhds_of_mem hy₁) hm₁ h₁,
    isPastJet_of_supConvolution hT hK hv' (closedBall_mem_nhds_of_mem hy₂) hm₂ h₂, ?_, fun b ↦ ?_⟩
  · -- the time derivatives
    have he := norm_time_of_pairNorm hT
    have h3 := ((L₁ + L₂ - (fderiv ℝ (ψ ∘ T.symm) (T z) +
      (1 / 2 : ℝ) • (Q (x - T z) + Q.flip (x - T z)))).le_opNorm (T (1, 0)))
    rw [he, mul_one] at h3
    have h4 := neg_le_of_abs_le (h3.trans hLL)
    have hζ := (hball (ball_subset_closedBall hx)).2.2.le
    have h5 := (Q.le_opNorm₂ (x - T z) (T (1, 0))).trans (by rw [he, mul_one])
    have h6 := (Q.le_opNorm₂ (T (1, 0)) (x - T z)).trans (by rw [he, mul_one])
    simp only [_root_.sub_apply, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.flip_apply] at h4
    rw [timeDeriv_eq_fderiv_comp_symm T hψ]
    linarith [neg_le_of_abs_le h5, neg_le_of_abs_le h6]
  · -- the second derivatives in space
    have h3 := hQQ (T (0, b))
    rw [hQ] at h3
    simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hJ,
      real_inner_self_eq_norm_sq, norm_space_of_pairNorm hT] at h3
    rw [spaceFDeriv_spaceFDeriv_eq_fderiv_comp_symm T hψ]
    simp only [ContinuousLinearMap.bilinearComp_apply, spaceIncl_apply]
    linarith

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- If `g`, which is continuous in a backward cylinder with the top center `z₀`, vanishes at `z₀`,
then `-c < g(z₀.1 - s, z₀.2)` for some `s ∈ (0, δ)`. -/
private theorem exists_neg_lt_apply_sub_time {g : ℝ × E → ℝ} {ρ c δ : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hδ : 0 < δ) (hg : ContinuousOn g (Icc (z₀.1 - ρ ^ 2) z₀.1 ×ˢ closedBall z₀.2 ρ))
    (h0 : g z₀ = 0) : ∃ s ∈ Ioo 0 δ, -c < g (z₀.1 - s, z₀.2) := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have h1 : Tendsto (fun s : ℝ ↦ ((z₀.1 - s, z₀.2) : ℝ × E)) (𝓝[>] 0)
      (𝓝[Icc (z₀.1 - ρ ^ 2) z₀.1 ×ˢ closedBall z₀.2 ρ] z₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)), ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hρ2] with s hs
    exact ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, mem_closedBall_self hρ.le⟩
  have h2 := (hg z₀ ⟨⟨by linarith, le_rfl⟩, mem_closedBall_self hρ.le⟩).tendsto.comp h1
  rw [h0] at h2
  obtain ⟨s, h3, h4⟩ := ((h2.eventually_const_lt (neg_lt_zero.2 hc)).and (Ioo_mem_nhdsGT hδ)).exists
  exact ⟨s, h4, h3⟩

/-- **Maximum points at earlier times.** Let `g ≤ 0` in the closed cylinder with the top center
`z₀`, with equality at `z₀` and `g ≤ -m < 0` at the bottom and on the lateral boundary. Then, for a
small `γ > 0`, the function `g - γ / (z₀.1 - t)` has a local maximum at an earlier interior point.
-/
theorem exists_isLocalMax_sub_div_time {g : ℝ × E → ℝ} {ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 < m)
    (hg : ContinuousOn g (Icc (z₀.1 - ρ ^ 2) z₀.1 ×ˢ closedBall z₀.2 ρ)) (h0 : g z₀ = 0)
    (hle : ∀ y ∈ Icc (z₀.1 - ρ ^ 2) z₀.1 ×ˢ closedBall z₀.2 ρ, g y ≤ 0)
    (hside : ∀ y ∈ Icc (z₀.1 - ρ ^ 2) z₀.1 ×ˢ closedBall z₀.2 ρ,
      (y.1 = z₀.1 - ρ ^ 2 ∨ dist y.2 z₀.2 = ρ) → g y ≤ -m) :
    ∃ γ > 0, ∃ z ∈ Ioo (z₀.1 - ρ ^ 2) z₀.1 ×ˢ ball z₀.2 ρ,
      ∀ᶠ y in 𝓝 z, g y - γ / (z₀.1 - y.1) ≤ g z - γ / (z₀.1 - z.1) := by
  -- a point just before the final time with a value close to the maximum
  obtain ⟨s, ⟨hs0, hs⟩, hgs⟩ := exists_neg_lt_apply_sub_time hρ (by positivity : 0 < m / 4)
    (by positivity : 0 < min (m / 4) (ρ ^ 2)) hg h0
  obtain ⟨hsm, hsρ⟩ := lt_min_iff.1 hs
  have hs₁s : s ^ 2 / m < s := by
    rw [div_lt_iff₀ hm]
    nlinarith
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = s ^ 2 / m := ⟨_, rfl⟩
  have hs₁0 : 0 < s₁ := by rw [hs₁]; positivity
  rw [← hs₁] at hs₁s
  have hN : Icc (z₀.1 - ρ ^ 2) (z₀.1 - s₁) ×ˢ closedBall z₀.2 ρ ⊆
      Icc (z₀.1 - ρ ^ 2) z₀.1 ×ˢ closedBall z₀.2 ρ :=
    Set.prod_mono (Icc_subset_Icc le_rfl (by linarith)) subset_rfl
  have hsN : ((z₀.1 - s, z₀.2) : ℝ × E) ∈
      Icc (z₀.1 - ρ ^ 2) (z₀.1 - s₁) ×ˢ closedBall z₀.2 ρ :=
    ⟨⟨by linarith, by linarith⟩, mem_closedBall_self hρ.le⟩
  obtain ⟨z, hz, hmax⟩ := (isCompact_Icc.prod (isCompact_closedBall z₀.2 ρ)).exists_isMaxOn
    ⟨_, hsN⟩ ((hg.mono hN).sub (continuousOn_const.div (continuousOn_const.sub continuousOn_fst)
      fun y hy ↦ (by linarith [hy.1.2] : 0 < z₀.1 - y.1).ne') :
        ContinuousOn (fun y ↦ g y - s ^ 2 / (z₀.1 - y.1)) _)
  have hz0 : 0 < z₀.1 - z.1 := by linarith [hz.1.2]
  have hval : -(m / 2) < g z - s ^ 2 / (z₀.1 - z.1) := by
    have h1 : g (z₀.1 - s, z₀.2) - s ^ 2 / (z₀.1 - (z₀.1 - s)) ≤ g z - s ^ 2 / (z₀.1 - z.1) :=
      hmax hsN
    rw [sub_sub_cancel, sq, mul_self_div_self] at h1
    rw [sq]
    linarith
  have hγz : 0 < s ^ 2 / (z₀.1 - z.1) := by positivity
  -- the maximum is not attained on the boundary
  have h1 : z.1 ≠ z₀.1 - ρ ^ 2 := fun h ↦ by linarith [hside z (hN hz) (Or.inl h)]
  have h2 : dist z.2 z₀.2 ≠ ρ := fun h ↦ by linarith [hside z (hN hz) (Or.inr h)]
  have h3 : z.1 ≠ z₀.1 - s₁ := fun h ↦ by
    rw [h, sub_sub_cancel, hs₁, div_div_cancel₀ (by positivity)] at hval
    linarith [hle z (hN hz)]
  have hzt : z.1 ∈ Ioo (z₀.1 - ρ ^ 2) (z₀.1 - s₁) :=
    ⟨hz.1.1.lt_of_ne h1.symm, hz.1.2.lt_of_ne h3⟩
  have hzx : z.2 ∈ ball z₀.2 ρ := (mem_closedBall.1 hz.2).lt_of_ne h2
  refine ⟨s ^ 2, by positivity, z, ⟨⟨hzt.1, by linarith⟩, hzx⟩, ?_⟩
  filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨hzt, hzx⟩] with y hy
  exact hmax (Set.prod_mono Ioo_subset_Icc_self ball_subset_closedBall hy)

omit [FiniteDimensional ℝ E] in
/-- The second derivatives in space of `φ(t, x) + c |x - x₀|² + k(t)`. -/
theorem spaceFDeriv_spaceFDeriv_add_sq (hφ : ContDiffAt ℝ 2 φ z) (c : ℝ) (x₀ : E) (k : ℝ → ℝ)
    (b : E) : spaceFDeriv (spaceFDeriv fun y ↦ φ y + (c * ‖y.2 - x₀‖ ^ 2 + k y.1)) z b b =
      spaceFDeriv (spaceFDeriv φ) z b b + 2 * c * ‖b‖ ^ 2 := by
  have e2 : ∀ x : E, HasFDerivAt (fun x ↦ c * ‖x - x₀‖ ^ 2 + k z.1)
      (c • (2 : ℝ) • innerSL ℝ (x - x₀)) x := fun x ↦ by
    refine HasFDerivAt.add_const _ (HasFDerivAt.const_mul ?_ _)
    have := (hasFDerivAt_sub_const (𝕜 := ℝ) (x := x) x₀).norm_sq
    rw [ofNat_smul_eq_nsmul ℝ 2]
    simpa using this
  have e3 : (fun x ↦ fderiv ℝ (fun x ↦ φ (z.1, x) + (c * ‖x - x₀‖ ^ 2 + k z.1)) x) =ᶠ[𝓝 z.2]
      (fun x ↦ fderiv ℝ (fun x ↦ φ (z.1, x)) x) + fun x ↦ c • (2 : ℝ) • innerSL ℝ (x - x₀) := by
    filter_upwards [(contDiffAt_slice hφ).eventually (by norm_num)] with x hx
    exact ((hx.differentiableAt two_ne_zero).hasFDerivAt.add (e2 x)).fderiv
  have e4 : DifferentiableAt ℝ (fun x ↦ fderiv ℝ (fun x ↦ φ (z.1, x)) x) z.2 :=
    ((contDiffAt_slice hφ).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e5 : HasFDerivAt (fun x : E ↦ c • (2 : ℝ) • innerSL ℝ (x - x₀))
      (c • (2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) z.2 := by
    have := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp z.2
      (hasFDerivAt_sub_const (𝕜 := ℝ) (x := z.2) x₀)
    exact (this.const_smul (2 : ℝ)).const_smul c
  change fderiv ℝ (fun x ↦ fderiv ℝ (fun x ↦ φ (z.1, x) + (c * ‖x - x₀‖ ^ 2 + k z.1)) x) z.2 b b = _
  rw [e3.fderiv_eq, (e4.hasFDerivAt.add e5).fderiv]
  have e6 : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) b b = ‖b‖ ^ 2 := real_inner_self_eq_norm_sq b
  simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [e6, ← mul_assoc, mul_comm c 2]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The function `φ(t, x) + (c |x - x₀|² + (c (t - t₀)² + (γ / (t₀ - t) + κ)))` is of class `C²` at
`z`, and its time derivative is `∂ₜφ + 2c (t - t₀) + γ / (t₀ - t)²`, if `t ≠ t₀` at `z`. -/
private theorem contDiffAt_and_timeDeriv_add_div (hφ : ContDiffAt ℝ 2 φ z) (c γ κ t₀ : ℝ) (x₀ : E)
    (hz : t₀ - z.1 ≠ 0) :
    ContDiffAt ℝ 2 (fun y ↦ φ y +
      (c * ‖y.2 - x₀‖ ^ 2 + (c * (y.1 - t₀) ^ 2 + (γ / (t₀ - y.1) + κ)))) z ∧
    timeDeriv (fun y ↦ φ y +
      (c * ‖y.2 - x₀‖ ^ 2 + (c * (y.1 - t₀) ^ 2 + (γ / (t₀ - y.1) + κ)))) z =
        timeDeriv φ z + (c * (2 * (z.1 - t₀)) + γ / (t₀ - z.1) ^ 2) := by
  refine ⟨hφ.add ((contDiff_const.mul ((contDiff_snd.sub contDiff_const).norm_sq ℝ)).contDiffAt.add
    ((contDiffAt_const.mul ((contDiffAt_fst.sub contDiffAt_const).pow 2)).add
      ((contDiffAt_const.div (contDiffAt_const.sub contDiffAt_fst) hz).add contDiffAt_const))), ?_⟩
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - t₀) ^ 2) (2 * (z.1 - t₀)) z.1 := by
    simpa using ((hasDerivAt_id z.1).sub_const t₀).fun_pow 2
  have h2 : HasDerivAt (fun t : ℝ ↦ γ / (t₀ - t)) (γ / (t₀ - z.1) ^ 2) z.1 := by
    simpa using (hasDerivAt_const z.1 γ).fun_div ((hasDerivAt_id z.1).const_sub t₀) hz
  exact (((contDiffAt_slice_time hφ).differentiableAt two_ne_zero).hasDerivAt.fun_add
    (((h1.const_mul c).fun_add (h2.add_const κ)).const_add (c * ‖z.2 - x₀‖ ^ 2))).deriv

/-- A property which holds near `z` holds in a small closed backward cylinder with the top center
`z`, whose radius is at most `R`. -/
private theorem exists_forall_mem_closed_cylinder {X : Type*} [PseudoMetricSpace X]
    {P : ℝ × X → Prop} {z : ℝ × X} (hP : ∀ᶠ y in 𝓝 z, P y) {R : ℝ} (hR : 0 < R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ R ∧ ∀ y ∈ Icc (z.1 - ρ ^ 2) z.1 ×ˢ closedBall z.2 ρ, P y := by
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hP
  have hρ0 : 0 < min (min ρ₀ R) 1 := by positivity
  have hρ1 := min_le_right (min ρ₀ R) 1
  have hρρ : min (min ρ₀ R) 1 ≤ min ρ₀ R := min_le_left _ _
  refine ⟨_, hρ0, hρ1, hρρ.trans (min_le_right _ _), fun y hy ↦ hball ?_⟩
  have h1 := hρρ.trans (min_le_left _ _)
  rw [mem_closedBall, Prod.dist_eq, Real.dist_eq]
  exact max_le (abs_le.2 ⟨by nlinarith [hy.1.1], by linarith [hy.1.2]⟩)
    ((mem_closedBall.1 hy.2).trans h1)

/-- **Contact points at earlier times.** Let `w` be continuous in a backward cylinder with the top
center `z₀`, and let `w` be touched from above at `z₀`, at the times `t ≤ z₀.1`, by a function `φ`
of class `C²`. Then there is a point of the cylinder, at an earlier time, at which `w` is touched
from above in a whole neighbourhood by a function whose derivatives are almost those of `φ`. -/
theorem exists_interior_contact {r : ℝ} (hr : 0 < r) (hw : ContinuousOn w (cylinder z₀ r))
    (hφ : ContDiffAt ℝ 2 φ z₀) (h0 : w z₀ = φ z₀) (hle : ∀ᶠ y in 𝓝 z₀, y.1 ≤ z₀.1 → w y ≤ φ y)
    {η : ℝ} (hη : 0 < η) :
    ∃ z ∈ Ioo (z₀.1 - r ^ 2) z₀.1 ×ˢ ball z₀.2 r, ∃ ψ : ℝ × E → ℝ, ContDiffAt ℝ 2 ψ z ∧
      w z = ψ z ∧ (∀ᶠ y in 𝓝 z, w y ≤ ψ y) ∧ timeDeriv φ z₀ - η ≤ timeDeriv ψ z ∧
      ∀ b, spaceFDeriv (spaceFDeriv ψ) z b b ≤
        spaceFDeriv (spaceFDeriv φ) z₀ b b + η * ‖b‖ ^ 2 := by
  -- a neighbourhood on which the derivatives of `φ` are almost constant
  have hC2 : ∀ᶠ y in 𝓝 z₀, ContDiffAt ℝ 2 φ y := hφ.eventually (by norm_num)
  have ht := ((contDiffAt_timeDeriv hφ (m := 0) (by norm_num)).continuousAt).eventually
    (ball_mem_nhds _ (by positivity : 0 < η / 2))
  have hs := ((contDiffAt_spaceFDeriv (contDiffAt_spaceFDeriv hφ (m := 1) (by norm_num))
    (m := 0) (by norm_num)).continuousAt).eventually (ball_mem_nhds _ (by positivity : 0 < η / 2))
  obtain ⟨ρ, hρ0, hρ1, hρr, hN⟩ := exists_forall_mem_closed_cylinder
    ((hC2.and hle).and (ht.and hs)) (half_pos hr)
  have hρ2r : ρ ^ 2 < r ^ 2 := by nlinarith
  set N : Set (ℝ × E) := Icc (z₀.1 - ρ ^ 2) z₀.1 ×ˢ closedBall z₀.2 ρ
  have hNc : N ⊆ cylinder z₀ r := fun y hy ↦
    ⟨⟨by linarith [hy.1.1], hy.1.2⟩, closedBall_subset_ball (by linarith) hy.2⟩
  have hφc : ContinuousOn φ N := fun y hy ↦ (hN y hy).1.1.continuousAt.continuousWithinAt
  -- a strict maximum
  have hqc : Continuous fun y : ℝ × E ↦ η / 4 * ‖y.2 - z₀.2‖ ^ 2 + η / 4 * (y.1 - z₀.1) ^ 2 := by
    fun_prop
  have hwφ : ∀ y ∈ N, w y ≤ φ y := fun y hy ↦ (hN y hy).1.2 hy.1.2
  have h1 (y : ℝ × E) : 0 ≤ η / 4 * ‖y.2 - z₀.2‖ ^ 2 := by positivity
  have h2 (y : ℝ × E) : 0 ≤ η / 4 * (y.1 - z₀.1) ^ 2 := by positivity
  have hside : ∀ y ∈ N, (y.1 = z₀.1 - ρ ^ 2 ∨ dist y.2 z₀.2 = ρ) →
      w y - (φ y + (η / 4 * ‖y.2 - z₀.2‖ ^ 2 + η / 4 * (y.1 - z₀.1) ^ 2)) ≤ -(η / 4 * ρ ^ 4) := by
    rintro y hy (h | h)
    · rw [h]
      linarith [hwφ y hy, h1 y]
    · rw [← dist_eq_norm, h]
      have h4 : η / 4 * ρ ^ 4 ≤ η / 4 * ρ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le hρ1 (by norm_num)) (by positivity)
      linarith [hwφ y hy, h2 y]
  have hgc : ContinuousOn (fun y ↦ w y -
      (φ y + (η / 4 * ‖y.2 - z₀.2‖ ^ 2 + η / 4 * (y.1 - z₀.1) ^ 2))) N :=
    (hw.mono hNc).sub (hφc.add hqc.continuousOn)
  obtain ⟨γ, hγ, z, hz, hmax⟩ := exists_isLocalMax_sub_div_time hρ0
    (by positivity : 0 < η / 4 * ρ ^ 4) hgc (by simp [h0])
    (fun y hy ↦ by linarith [hwφ y hy, h1 y, h2 y]) hside
  have hzN := hN z (Set.prod_mono Ioo_subset_Icc_self ball_subset_closedBall hz)
  have hz0 : 0 < z₀.1 - z.1 := by linarith [hz.1.2]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = w z - (φ z + (η / 4 * ‖z.2 - z₀.2‖ ^ 2 + η / 4 * (z.1 - z₀.1) ^ 2)) -
    γ / (z₀.1 - z.1) := ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := contDiffAt_and_timeDeriv_add_div hzN.1.1 (η / 4) γ κ z₀.1 z₀.2 hz0.ne'
  refine ⟨z, ⟨⟨by linarith [hz.1.1], hz.1.2⟩, ball_subset_ball (by linarith) hz.2⟩, _, h1,
    by rw [hκ]; ring, hmax.mono fun y hy ↦ by linarith, ?_, fun b ↦ ?_⟩
  · -- the time derivative
    have h3 := hzN.2.1
    rw [Real.dist_eq] at h3
    have h4 : 0 < γ / (z₀.1 - z.1) ^ 2 := by positivity
    have h5 : -1 ≤ z.1 - z₀.1 := by linarith [hz.1.1, pow_le_one₀ hρ0.le hρ1 (n := 2)]
    rw [h2]
    nlinarith [neg_le_of_abs_le h3.le]
  · -- the second derivatives in space
    refine (spaceFDeriv_spaceFDeriv_add_sq hzN.1.1 (η / 4) z₀.2
      (fun t ↦ η / 4 * (t - z₀.1) ^ 2 + (γ / (z₀.1 - t) + κ)) b).trans_le ?_
    have h3 := hzN.2.2
    rw [dist_eq_norm] at h3
    have h4 := (spaceFDeriv (spaceFDeriv φ) z - spaceFDeriv (spaceFDeriv φ) z₀).le_opNorm₂ b b
    have h5 : ‖spaceFDeriv (spaceFDeriv φ) z - spaceFDeriv (spaceFDeriv φ) z₀‖ * ‖b‖ * ‖b‖ ≤
        η / 2 * ‖b‖ * ‖b‖ := by gcongr
    have h6 := (le_abs_self _).trans (h4.trans h5)
    simp only [_root_.sub_apply] at h6
    linarith

/-- **The theorem on sums.** Let `u + v` be touched from above at `z₀`, at the times `t ≤ z₀.1`, by
a function `φ` of class `C²`. Then `u` and `v` have past jets at points of a given backward cylinder
with the top center `z₀`, for which the sums are controlled by the derivatives of `φ`. -/
theorem exists_isPastJet_of_past {r : ℝ} (hr : 0 < r) (hu : ContinuousOn u (cylinder z₀ r))
    (hv : ContinuousOn v (cylinder z₀ r)) (hφ : ContDiffAt ℝ 2 φ z₀) (h0 : u z₀ + v z₀ = φ z₀)
    (hle : ∀ᶠ y in 𝓝 z₀, y.1 ≤ z₀.1 → u y + v y ≤ φ y) {η : ℝ} (hη : 0 < η) :
    ∃ y₁ ∈ cylinder z₀ r, ∃ y₂ ∈ cylinder z₀ r, ∃ (a₁ a₂ : ℝ) (p₁ p₂ : E →L[ℝ] ℝ)
      (Q₁ Q₂ : E →L[ℝ] E →L[ℝ] ℝ), IsPastJet u y₁ a₁ p₁ Q₁ ∧ IsPastJet v y₂ a₂ p₂ Q₂ ∧
      timeDeriv φ z₀ - η ≤ a₁ + a₂ ∧
      ∀ b, Q₁ b b + Q₂ b b ≤ spaceFDeriv (spaceFDeriv φ) z₀ b b + η * ‖b‖ ^ 2 := by
  have hη2 : 0 < η / 2 := by positivity
  obtain ⟨z, hz, ψ, hψ, hz0, hzle, ht, hs⟩ := exists_interior_contact (w := fun y ↦ u y + v y) hr
    (hu.add hv) hφ h0 hle hη2
  have hV : cylinder z₀ r ∈ 𝓝 z := mem_of_superset ((isOpen_Ioo.prod isOpen_ball).mem_nhds hz)
    (Set.prod_mono Ioo_subset_Ioc_self subset_rfl)
  obtain ⟨y₁, hy₁, y₂, hy₂, a₁, a₂, p₁, p₂, Q₁, Q₂, h₁, h₂, ha, hQ⟩ :=
    exists_isPastJet_of_eventually_le hV hu hv hψ hz0 hzle hη2
  exact ⟨y₁, hy₁, y₂, hy₂, a₁, a₂, p₁, p₂, Q₁, Q₂, h₁, h₂, by linarith, fun b ↦ by
    linarith [hQ b, hs b]⟩

end EllipticRegularity.Parabolic
