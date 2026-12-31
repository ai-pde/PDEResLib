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

/-- **Jets from expansions.** A function which lies, after a translation in space-time, below a
function with a second-order expansion in all variables, with equality at one point, has a past
jet given by the time derivative and the second derivatives in space. -/
theorem isPastJet_of_hasTaylorTwoAt (hT : ∀ y, ‖T y‖ ^ 2 = y.1 ^ 2 + ‖y.2‖ ^ 2)
    {u : ℝ × E → ℝ} {U : W → ℝ} {c : ℝ} {x : W} {z : ℝ × E} {L : W →L[ℝ] ℝ}
    {Q : W →L[ℝ] W →L[ℝ] ℝ} (h : HasTaylorTwoAt U L Q x)
    (hc : u z = U x - c) (hle : ∀ᶠ y in 𝓝 z, u y ≤ U (T (y - z) + x) - c) :
    IsPastJet u z (L (T (1, 0))) (L.comp (spaceIncl T))
      (Q.bilinearComp (spaceIncl T) (spaceIncl T)) := by
  intro ε hε
  have hlim : Tendsto (fun y ↦ T (y - z) + x) (𝓝 z) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hq : 0 < ε / (4 * (‖Q‖ + 1)) := by positivity
  have hε4 : 0 < min (ε / 4) 1 := by positivity
  have hs : ∀ᶠ y in 𝓝 z, |y.1 - z.1| < min (ε / (4 * (‖Q‖ + 1))) 1 :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp) :
      Tendsto (fun y : ℝ × E ↦ |y.1 - z.1|) (𝓝 z) (𝓝 0)).eventually (gt_mem_nhds (by positivity))
  have hx : ∀ᶠ y in 𝓝 z, ‖y.2 - z.2‖ < ε / (4 * (‖Q‖ + 1)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp) :
      Tendsto (fun y : ℝ × E ↦ ‖y.2 - z.2‖) (𝓝 z) (𝓝 0)).eventually (gt_mem_nhds hq)
  filter_upwards [hle, hlim.eventually (Asymptotics.isLittleO_iff.1 h (by positivity :
    0 < ε / 4)), hs, hx] with y h1 h2 h3 h4 hy
  set τ := y.1 - z.1 with hτ
  set ξ := y.2 - z.2 with hξ
  have hsplit : T (y - z) = τ • T (1, 0) + spaceIncl T ξ := by
    rw [spaceIncl_apply, ← map_smul, ← map_add]
    congr 1
    ext1 <;> simp [hτ, hξ]
  have hτ0 : τ ≤ 0 := sub_nonpos.2 hy
  have hτa : |τ| = z.1 - y.1 := by rw [abs_of_nonpos hτ0, hτ]; ring
  rw [add_sub_cancel_right, norm_pow, norm_norm, hT] at h2
  have h5 := (le_abs_self _).trans h2
  rw [hsplit] at h1 h5
  have h6 : τ ^ 2 ≤ |τ| := by
    rw [← sq_abs]
    have : |τ| < 1 := h3.trans_le (min_le_right _ _)
    nlinarith [abs_nonneg τ]
  -- the terms of the quadratic form which contain the time
  have h7 : Q (τ • T (1, 0) + spaceIncl T ξ) (τ • T (1, 0) + spaceIncl T ξ) ≤
      Q (spaceIncl T ξ) (spaceIncl T ξ) + ε * |τ| := by
    have e1 : |Q (T (1, 0)) (T (1, 0))| ≤ ‖Q‖ := by
      have := Q.le_opNorm₂ (T (1, 0)) (T (1, 0))
      rwa [norm_time_of_pairNorm hT, mul_one, mul_one] at this
    have e2 : |Q (T (1, 0)) (spaceIncl T ξ)| ≤ ‖Q‖ * ‖ξ‖ := by
      have := Q.le_opNorm₂ (T (1, 0)) (spaceIncl T ξ)
      rwa [norm_time_of_pairNorm hT, mul_one, spaceIncl_apply, norm_space_of_pairNorm hT] at this
    have e3 : |Q (spaceIncl T ξ) (T (1, 0))| ≤ ‖Q‖ * ‖ξ‖ := by
      have := Q.le_opNorm₂ (spaceIncl T ξ) (T (1, 0))
      rwa [norm_time_of_pairNorm hT, mul_one, spaceIncl_apply, norm_space_of_pairNorm hT] at this
    simp only [map_add, map_smul, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have e4 : ∀ s : ℝ, τ * s ≤ |τ| * |s| := fun s ↦ (le_abs_self _).trans_eq (abs_mul _ _)
    have e5 : ‖Q‖ * (|τ| + 2 * ‖ξ‖) ≤ ε := by
      have e6 : |τ| + 2 * ‖ξ‖ ≤ 3 * (ε / (4 * (‖Q‖ + 1))) := by
        linarith [h3.trans_le (min_le_left _ _)]
      calc ‖Q‖ * (|τ| + 2 * ‖ξ‖) ≤ (‖Q‖ + 1) * (3 * (ε / (4 * (‖Q‖ + 1)))) := by
            gcongr
            linarith
        _ = 3 / 4 * ε := by field_simp
        _ ≤ ε := by linarith
    have e6 := mul_le_mul_of_nonneg_left e5 (abs_nonneg τ)
    have e7 := e4 (τ * Q (T (1, 0)) (T (1, 0)))
    rw [abs_mul] at e7
    have e8 : |τ| * (|τ| * |Q (T (1, 0)) (T (1, 0))|) ≤ |τ| * (|τ| * ‖Q‖) := by gcongr
    have e9 : |τ| * |Q (T (1, 0)) (spaceIncl T ξ)| ≤ |τ| * (‖Q‖ * ‖ξ‖) := by gcongr
    have e10 : |τ| * |Q (spaceIncl T ξ) (T (1, 0))| ≤ |τ| * (‖Q‖ * ‖ξ‖) := by gcongr
    linarith [e4 (Q (T (1, 0)) (spaceIncl T ξ)), e4 (Q (spaceIncl T ξ) (T (1, 0)))]
  rw [map_add, map_smul, smul_eq_mul] at h5
  have h8 : ε / 4 * (τ ^ 2 + ‖ξ‖ ^ 2) ≤ ε / 4 * (|τ| + ‖ξ‖ ^ 2) := by gcongr
  have h9 : 0 ≤ ε * |τ| := by positivity
  have h10 : 0 ≤ ε * ‖ξ‖ ^ 2 := by positivity
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.bilinearComp_apply, ← hτa]
  have h11 : (y - z).1 = τ := rfl
  have h12 : (y - z).2 = ξ := rfl
  rw [h11, h12] at h5
  linarith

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
  have hTs : ContDiff ℝ 2 T.symm := T.symm.contDiff
  set Ψ : W → ℝ := ψ ∘ T.symm with hΨ
  have hΨ2 : ContDiffAt ℝ 2 Ψ (T z) :=
    ContDiffAt.comp (T z) (by rwa [T.symm_apply_apply]) hTs.contDiffAt
  obtain ⟨J, hJ⟩ : ∃ J : W →L[ℝ] W →L[ℝ] ℝ, ∀ a b, J a b = ⟪a, b⟫ :=
    ⟨innerSL ℝ, fun _ _ ↦ rfl⟩
  set L := fderiv ℝ Ψ (T z) with hL
  set B := fderiv ℝ (fderiv ℝ Ψ) (T z) with hB
  set Q := B + η • J with hQ
  have hlim : Tendsto T.symm (𝓝 (T z)) (𝓝 z) :=
    T.symm.continuous.tendsto' _ _ (T.symm_apply_apply z)
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨R₀, hR₀, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (((Asymptotics.isLittleO_iff.1 (isLittleO_taylor_two hΨ2) hη4).and (hlim.eventually hle)).and
      (hlim.eventually hV))
  set R := min R₀ (η / (2 * (‖Q‖ + 1))) with hR
  have hR0 : 0 < R := by positivity
  have hRQ : ‖Q‖ * R ≤ η / 2 := by
    calc ‖Q‖ * R ≤ (‖Q‖ + 1) * (η / (2 * (‖Q‖ + 1))) := by
          gcongr
          · linarith
          · exact min_le_right _ _
      _ = η / 2 := by field_simp
  have hball' : ∀ y ∈ closedBall (T z) R, y ∈ closedBall (T z) R₀ := fun y hy ↦
    closedBall_subset_closedBall (min_le_left _ _) hy
  have hmaps : MapsTo T.symm (closedBall (T z) R) V := fun y hy ↦ (hball (hball' y hy)).2
  obtain ⟨ε, x, y₁, y₂, L₁, L₂, Q₁, Q₂, hx, hy₁, hy₂, hm₁, hm₂, h₁, h₂, hQQ, hLL⟩ :=
    exists_supConvolution_contact (u := u ∘ T.symm) (v := v ∘ T.symm) (L := L) (Q := Q)
      (c := ψ z) (δ := η / 2) hR0 hη4 (by positivity)
      (hu.comp T.symm.continuous.continuousOn hmaps) (hv.comp T.symm.continuous.continuousOn hmaps)
      (by simpa using h0) (by
        intro y hy
        have h1 := (hball (hball' y hy)).1.1
        have h2 := (hball (hball' y hy)).1.2
        rw [norm_pow, norm_norm, Real.norm_eq_abs] at h1
        have h3 : Ψ (T z) = ψ z := by simp [hΨ]
        rw [h3] at h1
        simp only [hQ, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hJ,
          real_inner_self_eq_norm_sq, Function.comp_apply]
        have h4 : Ψ y = ψ (T.symm y) := rfl
        rw [h4] at h1
        linarith [(le_abs_self _).trans h1])
  have hK : IsCompact (closedBall (T z) R) := isCompact_closedBall _ _
  -- the jets at the two points
  have hjet : ∀ (g : ℝ × E → ℝ) (y : W) (L' : W →L[ℝ] ℝ)
      (Q' : W →L[ℝ] W →L[ℝ] ℝ), ContinuousOn g V →
      y ∈ ball (T z) R →
      supConvolution (closedBall (T z) R) ε (g ∘ T.symm) x =
        (g ∘ T.symm) y - ‖x - y‖ ^ 2 / (2 * ε) →
      HasTaylorTwoAt (supConvolution (closedBall (T z) R) ε (g ∘ T.symm)) L' Q' x →
      IsPastJet g (T.symm y) (L' (T (1, 0))) (L'.comp (spaceIncl T))
        (Q'.bilinearComp (spaceIncl T) (spaceIncl T)) := by
    intro g y L' Q' hg hy hm ht
    refine isPastJet_of_hasTaylorTwoAt hT (c := -(‖x - y‖ ^ 2 / (2 * ε))) ht (by
      rw [hm, Function.comp_apply]
      ring) ?_
    have h1 : Tendsto T (𝓝 (T.symm y)) (𝓝 y) := T.continuous.tendsto' _ _ (T.apply_symm_apply y)
    filter_upwards [h1.eventually (isOpen_ball.mem_nhds hy)] with q hq
    have h2 := le_supConvolution hK (hg.comp T.symm.continuous.continuousOn hmaps) ε
      (T (q - T.symm y) + x) (ball_subset_closedBall hq)
    rw [Function.comp_apply, T.symm_apply_apply, map_sub, T.apply_symm_apply,
      show T q - y + x - T q = x - y by abel] at h2
    rw [map_sub, T.apply_symm_apply]
    linarith
  refine ⟨T.symm y₁, hmaps (ball_subset_closedBall hy₁), T.symm y₂,
    hmaps (ball_subset_closedBall hy₂), _, _, _, _, _, _, hjet u y₁ L₁ Q₁ hu hy₁ hm₁ h₁,
    hjet v y₂ L₂ Q₂ hv hy₂ hm₂ h₂, ?_, fun b ↦ ?_⟩
  · -- the time derivatives
    have h3 : timeDeriv ψ z = L (T (1, 0)) := by
      have h4 : ψ = Ψ ∘ T := by
        ext y
        simp [hΨ]
      have h5 := (hΨ2.differentiableAt two_ne_zero).hasFDerivAt.comp z T.hasFDerivAt
      rw [← h4] at h5
      rw [timeDeriv_eq_fderiv h5.differentiableAt, h5.fderiv]
      rfl
    have h4 := (L₁ + L₂ - (L + (1 / 2 : ℝ) • (Q (x - T z) + Q.flip (x - T z)))).le_opNorm
      (T (1, 0))
    rw [norm_time_of_pairNorm hT, mul_one] at h4
    have h5 := neg_le_of_abs_le (h4.trans hLL)
    have h6 : ‖x - T z‖ ≤ R := by
      rw [← dist_eq_norm]
      exact (mem_ball.1 hx).le
    have h7 : ∀ s : ℝ, |s| ≤ ‖Q‖ * ‖x - T z‖ → -(η / 2) ≤ s := fun s hs ↦
      neg_le_of_abs_le (hs.trans ((by gcongr : ‖Q‖ * ‖x - T z‖ ≤ ‖Q‖ * R).trans hRQ))
    have h8 := h7 (Q (x - T z) (T (1, 0))) (by
      have := Q.le_opNorm₂ (x - T z) (T (1, 0))
      rwa [norm_time_of_pairNorm hT, mul_one] at this)
    have h9 := h7 (Q (T (1, 0)) (x - T z)) (by
      have := Q.le_opNorm₂ (T (1, 0)) (x - T z)
      rwa [norm_time_of_pairNorm hT, mul_one] at this)
    simp only [_root_.sub_apply, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.flip_apply] at h5
    rw [h3]
    linarith
  · -- the second derivatives in space
    have h3 : spaceFDeriv (spaceFDeriv ψ) z b b = B (spaceIncl T b) (spaceIncl T b) := by
      have h4 : ψ = Ψ ∘ T := by
        ext y
        simp [hΨ]
      rw [spaceFDeriv_spaceFDeriv_apply hψ, h4,
        fderiv_fderiv_comp_apply hΨ2 T.contDiff.contDiffAt]
      have h5 : fderiv ℝ T = fun _ ↦ (T : (ℝ × E) →L[ℝ] W) := by
        ext1 y
        exact T.fderiv
      rw [h5]
      simp [hB, spaceIncl_apply]
    have h4 := hQQ (spaceIncl T b)
    rw [h3]
    simp only [ContinuousLinearMap.bilinearComp_apply]
    simp only [hQ, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hJ,
      real_inner_self_eq_norm_sq, spaceIncl_apply, norm_space_of_pairNorm hT] at h4 ⊢
    exact h4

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
  set N : Set (ℝ × E) := Icc (z₀.1 - ρ ^ 2) z₀.1 ×ˢ closedBall z₀.2 ρ with hN
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hz₀N : z₀ ∈ N := ⟨⟨by linarith, le_rfl⟩, mem_closedBall_self hρ.le⟩
  -- a point just before the final time with a value close to the maximum
  obtain ⟨s, hs0, hsm, hsρ, hgs⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ m / 4 ∧ s < ρ ^ 2 ∧
      -(m / 4) < g (z₀.1 - s, z₀.2) := by
    have h1 : Tendsto (fun s : ℝ ↦ ((z₀.1 - s, z₀.2) : ℝ × E)) (𝓝[>] 0) (𝓝[N] z₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)), ?_⟩
      filter_upwards [Ioc_mem_nhdsGT hρ2] with s hs
      exact ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, mem_closedBall_self hρ.le⟩
    have h2 := (hg z₀ hz₀N).tendsto.comp h1
    rw [h0] at h2
    obtain ⟨s, h3, h4⟩ := ((h2.eventually (lt_mem_nhds (by linarith : -(m / 4) < 0))).and
      (Ioo_mem_nhdsGT (by positivity : 0 < min (m / 4) (ρ ^ 2)))).exists
    exact ⟨s, h4.1, (h4.2.trans_le (min_le_left _ _)).le, h4.2.trans_le (min_le_right _ _), h3⟩
  set γ : ℝ := s ^ 2 with hγ
  have hγ0 : 0 < γ := by positivity
  set s₁ : ℝ := γ / m with hs₁
  have hs₁0 : 0 < s₁ := by positivity
  have hs₁s : s₁ < s := by
    rw [hs₁, div_lt_iff₀ hm, hγ]
    nlinarith
  set N' : Set (ℝ × E) := Icc (z₀.1 - ρ ^ 2) (z₀.1 - s₁) ×ˢ closedBall z₀.2 ρ with hN'
  have hN'N : N' ⊆ N := Set.prod_mono (Icc_subset_Icc le_rfl (by linarith)) subset_rfl
  have hN'0 : ∀ y ∈ N', 0 < z₀.1 - y.1 := fun y hy ↦ by linarith [hy.1.2]
  have hθc : ContinuousOn (fun y ↦ g y - γ / (z₀.1 - y.1)) N' :=
    (hg.mono hN'N).sub (continuousOn_const.div (continuousOn_const.sub continuousOn_fst)
      fun y hy ↦ (hN'0 y hy).ne')
  have hsN' : ((z₀.1 - s, z₀.2) : ℝ × E) ∈ N' :=
    ⟨⟨by linarith, by linarith⟩, mem_closedBall_self hρ.le⟩
  obtain ⟨z, hzN', hmax⟩ := (isCompact_Icc.prod (isCompact_closedBall z₀.2 ρ)).exists_isMaxOn
    ⟨_, hsN'⟩ hθc
  have hzN := hN'N hzN'
  have hz0 := hN'0 z hzN'
  have hval : -(m / 2) < g z - γ / (z₀.1 - z.1) := by
    refine lt_of_lt_of_le ?_ (hmax hsN')
    have h1 : γ / (z₀.1 - (z₀.1 - s)) = s := by
      rw [sub_sub_cancel, hγ]
      field_simp
    simp only [h1]
    linarith
  have hγz : 0 < γ / (z₀.1 - z.1) := by positivity
  have h1 : z.1 ≠ z₀.1 - ρ ^ 2 := fun h ↦ by linarith [hside z hzN (Or.inl h)]
  have h2 : dist z.2 z₀.2 ≠ ρ := fun h ↦ by linarith [hside z hzN (Or.inr h)]
  have h3 : z.1 ≠ z₀.1 - s₁ := fun h ↦ by
    have h4 : γ / (z₀.1 - z.1) = m := by
      rw [h, sub_sub_cancel, hs₁]
      field_simp
    linarith [hle z hzN]
  have hzt : z.1 ∈ Ioo (z₀.1 - ρ ^ 2) (z₀.1 - s₁) :=
    ⟨hzN'.1.1.lt_of_ne h1.symm, hzN'.1.2.lt_of_ne h3⟩
  have hzx : z.2 ∈ ball z₀.2 ρ := (mem_closedBall.1 hzN'.2).lt_of_ne h2
  refine ⟨γ, hγ0, z, ⟨⟨hzt.1, by linarith⟩, hzx⟩, ?_⟩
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
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((hC2.and hle).and (ht.and hs))
  obtain ⟨ρ, hρ0, hρ1, hρr, hρρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ r / 2 ∧ ρ ≤ ρ₀ :=
    ⟨min (min ρ₀ (r / 2)) 1, by positivity, min_le_right _ _,
      (min_le_left _ _).trans (min_le_right _ _), (min_le_left _ _).trans (min_le_left _ _)⟩
  have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith
  have hρ2r : ρ ^ 2 < r ^ 2 := by nlinarith
  set N : Set (ℝ × E) := Icc (z₀.1 - ρ ^ 2) z₀.1 ×ˢ closedBall z₀.2 ρ with hN
  have hNb : ∀ y ∈ N, y ∈ closedBall z₀ ρ₀ := fun y hy ↦ by
    rw [mem_closedBall, Prod.dist_eq]
    refine max_le ?_ ((mem_closedBall.1 hy.2).trans hρρ)
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hy.1.2])]
    linarith [hy.1.1]
  have hNc : N ⊆ cylinder z₀ r := fun y hy ↦
    ⟨⟨by linarith [hy.1.1], hy.1.2⟩, closedBall_subset_ball (by linarith) hy.2⟩
  -- a strict maximum
  set q : ℝ × E → ℝ := fun y ↦ η / 4 * ‖y.2 - z₀.2‖ ^ 2 + η / 4 * (y.1 - z₀.1) ^ 2 with hq
  have hqc : ContDiff ℝ 2 q :=
    (contDiff_const.mul ((contDiff_snd.sub contDiff_const).norm_sq ℝ)).add
      (contDiff_const.mul ((contDiff_fst.sub contDiff_const).pow 2))
  have hφc : ContinuousOn φ N := fun y hy ↦
    (hball (hNb y hy)).1.1.continuousAt.continuousWithinAt
  have hq0 : ∀ y, 0 ≤ q y := fun y ↦ by positivity
  have hgq : ∀ y ∈ N, w y - (φ y + q y) ≤ -q y := fun y hy ↦ by
    linarith [(hball (hNb y hy)).1.2 hy.1.2]
  obtain ⟨γ, hγ, z, hz, hmax⟩ := exists_isLocalMax_sub_div_time (z₀ := z₀)
    (g := fun y ↦ w y - (φ y + q y)) (m := η / 4 * ρ ^ 4) hρ0 (by positivity)
    ((hw.mono hNc).sub (hφc.add hqc.continuous.continuousOn)) (by simp [hq, h0])
    (fun y hy ↦ (hgq y hy).trans (neg_nonpos.2 (hq0 y))) (fun y hy h ↦ by
      refine (hgq y hy).trans (neg_le_neg ?_)
      rcases h with h | h
      · have h1 : q y = η / 4 * ‖y.2 - z₀.2‖ ^ 2 + η / 4 * ρ ^ 4 := by
          simp only [hq, h]
          ring
        rw [h1]
        exact le_add_of_nonneg_left (by positivity)
      · rw [dist_eq_norm] at h
        have h2 : η / 4 * ρ ^ 4 ≤ η / 4 * ρ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le hρ1 (by norm_num)) (by positivity)
        have h3 : 0 ≤ η / 4 * (y.1 - z₀.1) ^ 2 := by positivity
        simp only [hq, h]
        linarith)
  have hzN : z ∈ N := Set.prod_mono Ioo_subset_Icc_self ball_subset_closedBall hz
  have hz0 : 0 < z₀.1 - z.1 := by linarith [hz.1.2]
  have hφz := (hball (hNb z hzN)).1.1
  set κ : ℝ := w z - (φ z + q z) - γ / (z₀.1 - z.1) with hκ
  set k : ℝ → ℝ := fun t ↦ η / 4 * (t - z₀.1) ^ 2 + (γ / (z₀.1 - t) + κ) with hk
  have hkc : ContDiffAt ℝ 2 k z.1 :=
    (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).pow 2)).add
      ((contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) hz0.ne').add contDiffAt_const)
  have hhc : ContDiffAt ℝ 2 (fun y : ℝ × E ↦ η / 4 * ‖y.2 - z₀.2‖ ^ 2 + k y.1) z :=
    (contDiff_const.mul ((contDiff_snd.sub contDiff_const).norm_sq ℝ)).contDiffAt.add
      (hkc.comp z contDiffAt_fst)
  refine ⟨z, ⟨⟨by linarith [hz.1.1], hz.1.2⟩, ball_subset_ball (by linarith) hz.2⟩,
    fun y ↦ φ y + (η / 4 * ‖y.2 - z₀.2‖ ^ 2 + k y.1), hφz.add hhc, ?_, ?_, ?_, fun b ↦ ?_⟩
  · simp only [hk, hκ, hq]
    ring
  · filter_upwards [hmax] with y hy
    simp only [hq] at hy
    simp only [hk]
    linarith
  · -- the time derivative
    have h4 : timeDeriv (fun y ↦ φ y + (η / 4 * ‖y.2 - z₀.2‖ ^ 2 + k y.1)) z =
        timeDeriv φ z + timeDeriv (fun y : ℝ × E ↦ η / 4 * ‖y.2 - z₀.2‖ ^ 2 + k y.1) z :=
      deriv_fun_add ((contDiffAt_slice_time hφz).differentiableAt two_ne_zero)
        ((contDiffAt_slice_time hhc).differentiableAt two_ne_zero)
    have h5 : timeDeriv (fun y : ℝ × E ↦ η / 4 * ‖y.2 - z₀.2‖ ^ 2 + k y.1) z =
        η / 4 * (2 * (z.1 - z₀.1)) + γ / (z₀.1 - z.1) ^ 2 := by
      have e1 : HasDerivAt (fun t : ℝ ↦ (t - z₀.1) ^ 2) (2 * (z.1 - z₀.1)) z.1 := by
        have := ((hasDerivAt_id z.1).sub_const z₀.1).fun_pow 2
        simpa using this
      have e2 : HasDerivAt (fun t : ℝ ↦ γ / (z₀.1 - t)) (γ / (z₀.1 - z.1) ^ 2) z.1 := by
        have := (hasDerivAt_const z.1 γ).fun_div ((hasDerivAt_id z.1).const_sub z₀.1) hz0.ne'
        simpa using this
      have e3 : HasDerivAt k (η / 4 * (2 * (z.1 - z₀.1)) + γ / (z₀.1 - z.1) ^ 2) z.1 :=
        (e1.const_mul (η / 4)).fun_add (e2.add_const κ)
      exact (e3.const_add (η / 4 * ‖z.2 - z₀.2‖ ^ 2)).deriv
    have h6 := (hball (hNb z hzN)).2.1
    rw [Real.dist_eq] at h6
    have h7 := neg_le_of_abs_le h6.le
    have h8 : 0 < γ / (z₀.1 - z.1) ^ 2 := by positivity
    have h9 : -1 ≤ z.1 - z₀.1 := by linarith [hz.1.1]
    rw [h4, h5]
    nlinarith
  · -- the second derivatives in space
    rw [spaceFDeriv_spaceFDeriv_add_sq hφz]
    have h5 := (hball (hNb z hzN)).2.2
    rw [dist_eq_norm] at h5
    have h6 := (spaceFDeriv (spaceFDeriv φ) z - spaceFDeriv (spaceFDeriv φ) z₀).le_opNorm₂ b b
    have h7 : ‖spaceFDeriv (spaceFDeriv φ) z - spaceFDeriv (spaceFDeriv φ) z₀‖ * ‖b‖ * ‖b‖ ≤
        η / 2 * ‖b‖ * ‖b‖ := by gcongr
    have h8 := (le_abs_self _).trans (h6.trans h7)
    simp only [_root_.sub_apply] at h8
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
