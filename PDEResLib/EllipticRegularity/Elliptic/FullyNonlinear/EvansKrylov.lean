import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.HessianOscillation
import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.Stability
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderBoundPatching

/-!
# Interior `C^{2,α}` regularity for concave equations

Let `F` be uniformly elliptic and concave. Bounded viscosity solutions of `F(D²u) = 0` in the unit
ball are twice differentiable in the half ball, and their second derivatives are Hölder continuous.
This is the theorem of Evans and Krylov. No regularity of the solution is assumed.

## Main results

* `IsViscositySolution.affine_comp`: affine changes of variables and multiples of solutions.
* `IsViscositySolution.exists_normalized`: the reduction to solutions in the unit ball with the
  bound `1`.
* `exists_isHessianData`: the second derivatives almost everywhere.
* `IsHessianData.exists_hasFDerivAt_fderiv`: the second derivatives at every point.
* `exists_holderBound_fderiv_fderiv_of_isViscositySolution`: the **interior `C^{2,α}` estimate**.

## References

* L. C. Evans, *Classical solutions of fully nonlinear, convex, second-order elliptic equations*,
  Comm. Pure Appl. Math. 35, 1982.
* N. V. Krylov, *Boundedly nonhomogeneous elliptic and parabolic equations*, Izv. Akad. Nauk SSSR
  Ser. Mat. 46, 1982.
* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Chapter 6.
-/

open Matrix Metric Filter Topology PDEResLib Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ} {F : Matrix (Fin d) (Fin d) ℝ → ℝ}
  {Ω : Set (EuclideanSpace ℝ (Fin d))} {f u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- An affine change of variables in a viscosity subsolution, with a multiple. -/
theorem IsViscositySub.affine_comp (hu : IsViscositySub (fun M x ↦ F M - f x) Ω u) (z : E)
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    IsViscositySub (fun M x ↦ c * r ^ 2 * F ((c * r ^ 2)⁻¹ • M) - c * r ^ 2 * f (z + r • x))
      ((fun x ↦ z + r • x) ⁻¹' Ω) fun x ↦ c * u (z + r • x) := by
  simpa only [mul_sub] using IsViscositySub.comp_affine hu z hc hr

/-- **An affine change of variables** in a viscosity solution, with a multiple. -/
theorem IsViscositySolution.affine_comp (hu : IsViscositySolution F f Ω u) (z : E) {c r : ℝ}
    (hc : 0 < c) (hr : 0 < r) :
    IsViscositySolution (fun M ↦ c * r ^ 2 * F ((c * r ^ 2)⁻¹ • M))
      (fun x ↦ c * r ^ 2 * f (z + r • x))
      ((fun x ↦ z + r • x) ⁻¹' Ω) fun x ↦ c * u (z + r • x) := by
  refine ⟨hu.sub.affine_comp z hc hr, isViscositySuper_of_neg ?_⟩
  have h1 := hu.super.neg.affine_comp z hc hr
  simpa only [mul_neg, smul_neg] using h1

/-- **The second derivatives of a solution at almost every point.** For a solution of a concave
equation in the unit ball with `|u| ≤ 1` and `|F(0)| ≤ 1`, the assumptions of the oscillation
estimate hold in a small ball. -/
theorem exists_isHessianData (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ δ K : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ 0 < K ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (u : EuclideanSpace ℝ (Fin d) → ℝ), IsUniformlyElliptic lam Lam F →
      ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F → |F 0| ≤ 1 →
      IsViscositySolution F (fun _ ↦ 0) (ball 0 1) u →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, |u x| ≤ 1) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, DifferentiableAt ℝ u x) ∧
      ∃ q T, IsHessianData lam Lam F u q T K 0 δ := by
  obtain ⟨δ, K, hδ, hδ1, hK, hsecond⟩ := exists_abs_secondDifference_le d hd hl hlL
  obtain ⟨_, _, _, _, _, hfirst⟩ := exists_holderBound_fderiv_of_isViscositySolution d hd hl hlL
  refine ⟨δ / 8, K, by positivity, by linarith, hK, fun F u hF hconc hF0 hu hu1 ↦ ?_⟩
  have hdiff : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), DifferentiableAt ℝ u x := by
    have h1 := (hfirst F (fun _ ↦ 0) u 1 0
      ⟨hF, hu, hu1, le_rfl, fun x _ y _ ↦ by simp⟩).1
    exact fun x hx ↦ h1.differentiableAt (isOpen_ball.mem_nhds hx)
  have hb := hsecond F u hF hconc hF0 hu hu1
  have hsub : ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 8) ⊆ ball 0 δ :=
    ball_subset_ball (by linarith)
  have hsub1 : ball (0 : EuclideanSpace ℝ (Fin d)) δ ⊆ ball 0 (1 / 2) :=
    ball_subset_ball hδ1.le
  have hLip : LipschitzOnWith (12 * K).toNNReal (fderiv ℝ u)
      (ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 8)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    exact norm_sub_le_of_secondDifference hK.le (fun x hx ↦ (hdiff x (hsub1 hx)).hasFDerivAt) hb
      hx hy
  set T : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | x ∈ ball 0 (δ / 8) ∧ DifferentiableAt ℝ (fderiv ℝ u) x} with hT
  have hev : ∀ x ∈ T, ∀ᶠ y in 𝓝 x, HasFDerivAt u (fderiv ℝ u y) y := fun x hx ↦ by
    filter_upwards [isOpen_ball.mem_nhds hx.1] with y hy
    exact (hdiff y (hsub1 (hsub hy))).hasFDerivAt
  have htaylor : ∀ x ∈ T, HasTaylorTwoAt u (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ u) x) x :=
    fun x hx ↦ hasTaylorTwoAt_of_hasFDerivAt (hev x hx) hx.2.hasFDerivAt
  have h1 : ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 8) ⊆ ball 0 1 :=
    hsub.trans (hsub1.trans (ball_subset_ball (by norm_num)))
  refine ⟨fun x hx ↦ hdiff x (hsub1 (hsub hx)), fderiv ℝ (fderiv ℝ u), T, hF, hconc, hu.mono h1,
    fun x h hx hx' ↦ hb x h (hsub hx) (hsub hx'), ?_, fun x hx ↦ ⟨_, htaylor x hx⟩,
    fun x hx ↦ second_derivative_symmetric_of_eventually_of_real (hev x hx) hx.2.hasFDerivAt,
    fun x hx ↦ le_antisymm ?_ ?_⟩
  · filter_upwards [hLip.ae_differentiableWithinAt_of_mem (μ := volume)] with x hx hx'
    exact ⟨hx', (hx hx').differentiableAt (isOpen_ball.mem_nhds hx')⟩
  · have h2 : HasTaylorTwoAt (fun y ↦ -u y) (-fderiv ℝ u x) (-fderiv ℝ (fderiv ℝ u) x) x := by
      refine (Asymptotics.IsLittleO.neg_left (htaylor x hx)).congr_left fun y ↦ ?_
      simp only [_root_.neg_apply]
      ring
    have h3 := hu.super.neg.le_of_hasTaylorTwoAt hF.neg_comp_neg hlL (h1 hx.1) h2
    rw [symmMatrix_neg, neg_neg] at h3
    linarith
  · exact hu.sub.le_of_hasTaylorTwoAt hF hlL (h1 hx.1) (htaylor x hx)

/-- A map which is uniformly continuous near `x` on a set `T`, with the modulus `ω`, has a limit at
`x` along `T`. -/
theorem exists_forall_norm_sub_le_of_modulus {X G : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup G] [CompleteSpace G] {q : X → G} {T : Set X} {x : X} {ω : ℝ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (hex : ∀ r, 0 < r → r ≤ ρ → ∃ a, a ∈ T ∩ ball x r)
    (hq : ∀ r, 0 < r → r ≤ ρ → ∀ a ∈ T ∩ ball x r, ∀ b ∈ T ∩ ball x r, ‖q a - q b‖ ≤ ω r) :
    ∃ H : G, ∀ r, 0 < r → r ≤ ρ → ∀ a ∈ T ∩ ball x r, ‖q a - H‖ ≤ ω r := by
  have hne : (𝓝[T] x).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨a, ha, hax⟩ := hex (min ε ρ) (by positivity) (min_le_right _ _)
    exact ⟨a, ha, by
      rw [dist_comm]
      exact (mem_ball.1 hax).trans_le (min_le_left _ _)⟩
  have hmem : ∀ r, 0 < r → T ∩ ball x r ∈ 𝓝[T] x := fun r hr ↦
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr))
  have hcauchy : Cauchy (map q (𝓝[T] x)) := by
    refine Metric.cauchy_iff.2 ⟨hne.map q, fun ε hε ↦ ?_⟩
    obtain ⟨r, hr1, hr2⟩ := ((hω.eventually_lt_const hε).and (Ioc_mem_nhdsGT hρ)).exists
    refine ⟨q '' (T ∩ ball x r), image_mem_map (hmem r hr2.1), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [dist_eq_norm]
    exact (hq r hr2.1 hr2.2 a ha b hb).trans_lt hr1
  obtain ⟨H, hH⟩ := CompleteSpace.complete hcauchy
  have hH' : Tendsto q (𝓝[T] x) (𝓝 H) := hH
  exact ⟨H, fun r hr hrR a ha ↦ le_of_tendsto (hH'.const_sub (q a)).norm
    (mem_of_superset (hmem r hr) fun b hb ↦ hq r hr hrR a ha b hb)⟩

/-- The triangle inequality for the distances to a third point. -/
theorem norm_sub_le_add_of_common {G : Type*} [SeminormedAddCommGroup G] (a b c : G) :
    ‖a - b‖ ≤ ‖c - a‖ + ‖c - b‖ := by
  rw [norm_sub_rev c a]
  exact norm_sub_le_norm_sub_add_norm_sub a c b

/-- The triangle inequality for a norm, with a third point. -/
theorem norm_le_norm_sub_add_norm {G : Type*} [SeminormedAddCommGroup G] (a c : G) :
    ‖a‖ ≤ ‖c - a‖ + ‖c‖ := by
  simpa using norm_sub_le_add_of_common a 0 c

/-- **Second derivatives at every point.** Under the assumptions of the oscillation estimate, the
derivative of the solution is differentiable in the half ball, and the second derivative is Hölder
continuous. -/
theorem IsHessianData.exists_hasFDerivAt_fderiv (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (u : EuclideanSpace ℝ (Fin d) → ℝ) (q : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (T : Set (EuclideanSpace ℝ (Fin d))) (K : ℝ) (z : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
      0 ≤ K → IsHessianData lam Lam F u q T K z R → (∀ x ∈ ball z R, DifferentiableAt ℝ u x) →
      ∃ H : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      (∀ x ∈ ball z (R / 2), HasFDerivAt (fderiv ℝ u) (H x) x) ∧
      (∀ x ∈ ball z (R / 2), ‖H x‖ ≤ K) ∧
      ∀ x ∈ ball z (R / 2), ∀ y ∈ ball z (R / 2), ‖H x - H y‖ ≤ C * K * (‖x - y‖ / R) ^ α := by
  obtain ⟨α, C, hα, hα1, hC, hosc⟩ := IsHessianData.exists_abs_sub_le d hd hl hlL
  set C' := 2 * (C * 2 ^ α * 2 ^ α) + 2 * 4 ^ α with hC'
  refine ⟨α, C', hα, hα1, by positivity, fun F u q T K z R hR hK h hdiff ↦ ?_⟩
  have hR2 : 0 < R / 2 := by positivity
  have hball : ∀ x ∈ ball z (R / 2), ∀ r, r ≤ R / 2 → ball x r ⊆ ball z R := fun x hx r hr ↦
    ball_subset_ball' (by rw [mem_ball] at hx; linarith)
  have hnorm : ∀ x ∈ T ∩ ball z R, ‖q x‖ ≤ K := fun x hx ↦
    ContinuousLinearMap.opNorm_le_bound₂ _ hK fun a b ↦
      abs_apply_le_of_abs_apply_self_le (h.symm x hx.1) (h.abs_apply_self_le hx.1 hx.2) a b
  -- the modulus of continuity on `T`
  set ω : ℝ → ℝ := fun r ↦ C * K * (r / (R / 2)) ^ α with hω
  have hω0 : ∀ r, 0 < r → 0 ≤ ω r := fun r hr ↦ by positivity
  have hq : ∀ x ∈ ball z (R / 2), ∀ r, 0 < r → r ≤ R / 2 → ∀ a ∈ T ∩ ball x r, ∀ b ∈ T ∩ ball x r,
      ‖q a - q b‖ ≤ ω r := by
    intro x hx r hr hrR a ha b hb
    have h1 := hosc F u q T K x (R / 2) hR2 hK (h.mono (hball x hx _ le_rfl)) r hr hrR a ha b hb
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (hω0 r hr) fun v w ↦ ?_
    refine abs_apply_le_of_abs_apply_self_le (fun v w ↦ ?_) h1 v w
    rw [_root_.sub_apply, _root_.sub_apply, _root_.sub_apply, _root_.sub_apply, h.symm a ha.1 v w,
      h.symm b hb.1 v w]
  have hωlim : Tendsto ω (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous ω :=
      continuous_const.mul ((continuous_id.div_const _).rpow_const fun _ ↦ Or.inr hα.le)
    exact tendsto_nhdsWithin_of_tendsto_nhds
      (h1.tendsto' _ _ (by simp [hω, Real.zero_rpow hα.ne']))
  have hex : ∀ x ∈ ball z (R / 2), ∀ r, 0 < r → r ≤ R / 2 → ∃ a, a ∈ T ∩ ball x r := by
    intro x hx r hr hrR
    obtain ⟨a, ha, hax⟩ := h.exists_mem isOpen_ball (nonempty_ball.2 hr) (hball x hx r hrR)
    exact ⟨a, ha, hax⟩
  -- the limits of the second derivatives
  have hexH : ∀ x ∈ ball z (R / 2),
      ∃ H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      ∀ r, 0 < r → r ≤ R / 2 → ∀ a ∈ T ∩ ball x r, ‖q a - H‖ ≤ ω r := fun x hx ↦
    exists_forall_norm_sub_le_of_modulus
      (G := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      hR2 hωlim (hex x hx) (hq x hx)
  choose! H hH using hexH
  have hHK : ∀ x ∈ ball z (R / 2), ‖H x‖ ≤ K := by
    intro x hx
    have h1 : Tendsto (fun r ↦ K + ω r) (𝓝[>] 0) (𝓝 K) := by simpa using hωlim.const_add K
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioc_mem_nhdsGT hR2] with r hr
    obtain ⟨a, ha⟩ := hex x hx r hr.1 hr.2
    have h2 := norm_le_norm_sub_add_norm
      (G := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (H x) (q a)
    linarith [hH x hx r hr.1 hr.2 a ha, hnorm a ⟨ha.1, hball x hx r hr.2 ha.2⟩]
  have hHs : ∀ x ∈ ball z (R / 2), ∀ a b, H x a b = H x b a := by
    intro x hx a b
    rw [← sub_eq_zero, ← abs_nonpos_iff]
    have h1 : Tendsto (fun r ↦ 2 * (ω r * ‖a‖ * ‖b‖)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hωlim.mul_const ‖a‖).mul_const ‖b‖).const_mul 2
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioc_mem_nhdsGT hR2] with r hr
    obtain ⟨y, hy⟩ := hex x hx r hr.1 hr.2
    have h2 := ((q y - H x).le_opNorm₂ a b).trans
      (by gcongr; exact hH x hx r hr.1 hr.2 y hy : _ ≤ ω r * ‖a‖ * ‖b‖)
    have h3 := ((q y - H x).le_opNorm₂ b a).trans
      (by gcongr; exact hH x hx r hr.1 hr.2 y hy : _ ≤ ω r * ‖b‖ * ‖a‖)
    rw [Real.norm_eq_abs, _root_.sub_apply, _root_.sub_apply, abs_le] at h2 h3
    have h4 := h.symm y hy.1 a b
    rw [abs_le]
    constructor <;> linarith
  refine ⟨H, fun x hx ↦ ?_, hHK, fun x hx y hy ↦ ?_⟩
  · -- the second differences of `u` minus the quadratic form are small near `x`
    set w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      u y - (0 + (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (y - x) +
        1 / 2 * H x (y - x) (y - x)) with hw
    have hwd : ∀ r, 0 < r → r ≤ R / 2 → ∀ y e, y + e ∈ ball x r → y - e ∈ ball x r →
        |secondDifference w e y| ≤ ω r * ‖e‖ ^ 2 := by
      intro r hr hrR y e he he'
      have hs := h.mono (hball x hx r hrR)
      have hqe : ∀ a ∈ T ∩ ball x r, |q a e e - H x e e| ≤ ω r * ‖e‖ ^ 2 := fun a ha ↦ by
        have h1 := ((q a - H x).le_opNorm₂ e e).trans
          (by gcongr; exact hH x hx r hr hrR a ha : _ ≤ ω r * ‖e‖ * ‖e‖)
        rw [Real.norm_eq_abs, _root_.sub_apply, _root_.sub_apply] at h1
        linarith
      have h1 := hs.secondDifference_le (e := e) (m := H x e e + ω r * ‖e‖ ^ 2)
        (fun a ha ↦ by linarith [(abs_le.1 (hqe a ha)).2]) he he'
      have h2 := le_secondDifference_of_ae_tendsto volume (w := u) (M := K) (e := e)
        (c := H x e e - ω r * ‖e‖ ^ 2) isOpen_ball (convex_ball x r) hs.solution.sub.1
        (fun y k hy hy' ↦ (abs_le.1 (hs.bound y k hy hy')).1) (hs.ae_mem.mono fun a ha har ↦ by
          obtain ⟨L, hL⟩ := hs.taylor a (ha har)
          exact ⟨q a e e, by linarith [(abs_le.1 (hqe a ⟨ha har, har⟩)).1],
            hL.tendsto_secondDifference e⟩) he he'
      rw [hw, secondDifference_sub, secondDifference_quadratic, abs_le]
      constructor <;> linarith
    have hwf : ∀ y ∈ ball z R, HasFDerivAt w (fderiv ℝ u y - H x (y - x)) y := by
      intro y hy
      have h1 : HasFDerivAt (fun y ↦ y - x) (ContinuousLinearMap.id ℝ _) y :=
        (hasFDerivAt_id y).sub_const x
      have h2 := ((H x).hasFDerivAt.comp y h1).clm_apply h1
      have h3 := (hdiff y hy).hasFDerivAt.sub (h2.const_mul (1 / 2))
      refine (h3.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      · ext v
        simp only [ContinuousLinearMap.comp_id, _root_.sub_apply, _root_.add_apply,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.flip_apply,
          Function.comp_apply, hHs x hx v (y - x)]
        ring
      · simp [hw]
    refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_)
    obtain ⟨r, hr1, hr2⟩ := ((hωlim.eventually_lt_const (show 0 < c / 12 by positivity)).and
      (Ioc_mem_nhdsGT hR2)).exists
    have hr8 : 0 < r / 8 := by linarith [hr2.1]
    filter_upwards [ball_mem_nhds x hr8] with y hy
    have h1 := norm_sub_le_of_secondDifference (hω0 r hr2.1)
      (fun y hy ↦ hwf y (hball x hx r hr2.2 hy)) (hwd r hr2.1 hr2.2) hy (mem_ball_self hr8)
    rw [sub_self, map_zero, sub_zero, sub_right_comm] at h1
    refine h1.trans ?_
    gcongr
    linarith
  · rcases eq_or_ne x y with rfl | hxy
    · have h2 : ‖H x - H x‖ = 0 := by
        rw [show H x - H x = 0 by ext a b; simp]
        exact ContinuousLinearMap.opNorm_zero
      rw [h2]
      positivity
    set s := ‖x - y‖ with hs
    have hs0 : 0 < s := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have hsR : 0 ≤ K * (s / R) ^ α := by positivity
    have hC4 : 0 ≤ 2 * (C * 2 ^ α * 2 ^ α) := by positivity
    have hC5 : (0 : ℝ) ≤ 2 * 4 ^ α := by positivity
    rcases le_or_gt (2 * s) (R / 2) with hsm | hsm
    · obtain ⟨a, ha⟩ := hex x hx s hs0 (by linarith)
      have h1 := hH x hx (2 * s) (by positivity) hsm a
        ⟨ha.1, ball_subset_ball (by linarith) ha.2⟩
      have h2 := hH y hy (2 * s) (by positivity) hsm a ⟨ha.1, by
        have h3 := ha.2
        rw [mem_ball, dist_eq_norm] at h3 ⊢
        linarith [norm_sub_le_norm_sub_add_norm_sub a x y]⟩
      have h3 : ω (2 * s) = C * 2 ^ α * 2 ^ α * (K * (s / R) ^ α) := by
        rw [hω]
        dsimp only
        rw [show 2 * s / (R / 2) = 2 * (2 * (s / R)) by field_simp,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
        ring
      have h4 := norm_sub_le_add_of_common
        (G := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
        (H x) (H y) (q a)
      calc ‖H x - H y‖ ≤ 2 * (C * 2 ^ α * 2 ^ α) * (K * (s / R) ^ α) := by linarith
        _ ≤ C' * (K * (s / R) ^ α) := by gcongr; linarith
        _ = _ := by ring
    · have h1 : 1 ≤ 4 ^ α * (s / R) ^ α := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        refine Real.one_le_rpow ?_ hα.le
        rw [mul_div_assoc', one_le_div hR]
        linarith
      calc ‖H x - H y‖ ≤ 2 * K * 1 := by linarith [norm_sub_le (H x) (H y), hHK x hx, hHK y hy]
        _ ≤ 2 * K * (4 ^ α * (s / R) ^ α) := by gcongr
        _ = 2 * 4 ^ α * (K * (s / R) ^ α) := by ring
        _ ≤ C' * (K * (s / R) ^ α) := by gcongr; linarith
        _ = _ := by ring

/-- A bound and a Hölder estimate in `B_{δ/2}(0)` after a dilation by the factor `2` and a
multiplication by `4N`. -/
theorem norm_bounds_comp_dilation {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G] {H : X → G} {K B δ α N : ℝ} (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hδ : 0 < δ) (hN : 0 ≤ N) (h0 : ∀ x ∈ ball (0 : X) (δ / 2), ‖H x‖ ≤ K)
    (h1 : ∀ x ∈ ball (0 : X) (δ / 2), ∀ y ∈ ball (0 : X) (δ / 2),
      ‖H x - H y‖ ≤ B * (‖x - y‖ / δ) ^ α) (z : X) :
    (∀ x ∈ ball z (δ / 4), ‖(4 * N) • H ((2 : ℝ) • (x - z))‖ ≤
      (4 * K + 4 * (B * (2 / δ) ^ α)) * N) ∧
    ∀ x ∈ ball z (δ / 4), ∀ y ∈ ball z (δ / 4),
      ‖(4 * N) • H ((2 : ℝ) • (x - z)) - (4 * N) • H ((2 : ℝ) • (y - z))‖ ≤
        (4 * K + 4 * (B * (2 / δ) ^ α)) * N * ‖x - y‖ ^ α := by
  have hin : ∀ x ∈ ball z (δ / 4), (2 : ℝ) • (x - z) ∈ ball (0 : X) (δ / 2) := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff, norm_smul, Real.norm_ofNat]
    linarith
  constructor
  · intro x hx
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 : 0 ≤ 4 * (B * (2 / δ) ^ α) * N := by positivity
    have h3 : 4 * N * ‖H ((2 : ℝ) • (x - z))‖ ≤ 4 * N * K := by
      gcongr
      exact h0 _ (hin x hx)
    linarith
  · intro x hx y hy
    have h2 := h1 _ (hin x hx) _ (hin y hy)
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_ofNat,
      show 2 * ‖x - y‖ / δ = 2 / δ * ‖x - y‖ by ring,
      Real.mul_rpow (by positivity) (by positivity)] at h2
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h3 : 0 ≤ 4 * K * N * ‖x - y‖ ^ α := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * N)
    linarith

/-- The second derivative after an affine change of variables. -/
theorem hasFDerivAt_fderiv_comp_affine {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {v : X → ℝ} {H : X →L[ℝ] X →L[ℝ] ℝ} (c a : ℝ) (z x : X)
    (h : HasFDerivAt (fderiv ℝ v) H (a • (x - z))) :
    HasFDerivAt (fderiv ℝ fun x ↦ c * v (a • (x - z))) ((c * a ^ 2) • H) x := by
  have h1 : (fderiv ℝ fun x ↦ c * v (a • (x - z))) =
      fun x ↦ (c * a) • fderiv ℝ v (a • (x - z)) := by
    funext y
    have h2 := congrFun (fderiv_const_smul_field (𝕜 := ℝ) c (f := fun x ↦ v (a • (x - z)))) y
    refine h2.trans ?_
    rw [Pi.smul_apply, fderiv_comp_sub (f := fun x ↦ v (a • x)), fderiv_comp_smul, smul_smul]
  have h3 : HasFDerivAt (fun x ↦ a • (x - z)) (a • ContinuousLinearMap.id ℝ X) x :=
    ((hasFDerivAt_id x).sub_const z).const_smul a
  rw [h1]
  refine ((h.comp x h3).const_smul (c * a)).congr_fderiv ?_
  ext w w'
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul]
  ring

/-- **Normalization.** A solution of `F(D²u) = 0` in `B_r(z)` with `|u| ≤ N` and `|F(0)| ≤ N`, where
`r ≤ 1`, gives after a dilation and a division by `N` a solution in `B_1` with these bounds equal
to `1`. -/
theorem IsViscositySolution.exists_normalized (hF : IsUniformlyElliptic lam Lam F)
    (hconc : ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F) {z : E} {r N : ℝ}
    (hu : IsViscositySolution F (fun _ ↦ 0) (ball z r) u) (hr : 0 < r) (hr1 : r ≤ 1) (hN : 0 < N)
    (hF0 : |F 0| ≤ N) (huN : ∀ x ∈ ball z r, |u x| ≤ N) :
    ∃ G : Matrix (Fin d) (Fin d) ℝ → ℝ, IsUniformlyElliptic lam Lam G ∧
      ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} G ∧ |G 0| ≤ 1 ∧
      IsViscositySolution G (fun _ ↦ 0) (ball 0 1) (fun y ↦ N⁻¹ * u (z + r • y)) ∧
      ∀ y ∈ ball (0 : E) 1, |N⁻¹ * u (z + r • y)| ≤ 1 := by
  obtain ⟨c, hc⟩ : ∃ c, c = N⁻¹ * r ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hin : ∀ y ∈ ball (0 : E) 1, z + r • y ∈ ball z r := fun y hy ↦ by
    rw [mem_ball_zero_iff] at hy
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hy
  refine ⟨fun M ↦ c * F (c⁻¹ • M), hF.mul_comp_smul hc0, concaveOn_mul_comp_smul hconc hc0, ?_, ?_,
    fun y hy ↦ ?_⟩
  · beta_reduce
    rw [smul_zero, abs_mul, abs_of_pos hc0, hc]
    calc N⁻¹ * r ^ 2 * |F 0| ≤ N⁻¹ * 1 * N := by
          gcongr
          exact pow_le_one₀ hr.le hr1
      _ = 1 := by rw [mul_one, inv_mul_cancel₀ hN.ne']
  · have h1 := (hu.affine_comp z (inv_pos.2 hN) hr).mono (Ω' := ball 0 1) hin
    simpa only [mul_zero, ← hc] using h1
  · rw [abs_mul, abs_of_pos (inv_pos.2 hN), inv_mul_le_iff₀ hN, mul_one]
    exact huN _ (hin y hy)

/-- **The second derivatives near a point**, for a solution in the unit ball. -/
theorem exists_hasFDerivAt_fderiv_near (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ α ρ C : ℝ, 0 < α ∧ α < 1 ∧ 0 < ρ ∧ 0 < C ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (u : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℝ), IsUniformlyElliptic lam Lam F →
      ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F → 0 < N → |F 0| ≤ N →
      IsViscositySolution F (fun _ ↦ 0) (ball 0 1) u →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, |u x| ≤ N) →
      ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      ∃ H : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      (∀ x ∈ ball z ρ, HasFDerivAt (fderiv ℝ u) (H x) x) ∧ (∀ x ∈ ball z ρ, ‖H x‖ ≤ C * N) ∧
      ∀ x ∈ ball z ρ, ∀ y ∈ ball z ρ, ‖H x - H y‖ ≤ C * N * ‖x - y‖ ^ α := by
  obtain ⟨δ, K, hδ, hδ1, hK, hdata⟩ := exists_isHessianData d hd hl hlL
  obtain ⟨α, C, hα, hα1, hC, hmain⟩ := IsHessianData.exists_hasFDerivAt_fderiv d hd hl hlL
  refine ⟨α, δ / 4, 4 * K + 4 * (C * K * (2 / δ) ^ α), hα, hα1, by positivity, by positivity,
    fun F u N hF hconc hN hF0 hu huN z hz ↦ ?_⟩
  rw [mem_ball_zero_iff] at hz
  set v : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ N⁻¹ * u (z + (1 / 2 : ℝ) • y) with hv
  have hzB : ball z (1 / 2) ⊆ ball 0 1 := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_sub_add x z]
  obtain ⟨G, hG, hGc, hG0, hvsol, hv1⟩ := (hu.mono hzB).exists_normalized hF hconc
    (by norm_num) (by norm_num) hN hF0 fun x hx ↦ huN x (hzB hx)
  obtain ⟨hvd, q, T, hqT⟩ := hdata G v hG hGc hG0 hvsol hv1
  obtain ⟨H, hH, hHK, hHα⟩ := hmain _ v q T K 0 δ hδ hK.le hqT hvd
  have huv : u = fun x ↦ N * v ((2 : ℝ) • (x - z)) := by
    funext x
    rw [hv]
    dsimp only
    rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, add_sub_cancel,
      mul_inv_cancel_left₀ hN.ne']
  have hin2 : ∀ x ∈ ball z (δ / 4), (2 : ℝ) • (x - z) ∈
      ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2) := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff, norm_smul, Real.norm_ofNat]
    linarith
  obtain ⟨hb1, hb2⟩ := norm_bounds_comp_dilation
    (G := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    hK.le (by positivity) hδ hN.le hHK hHα z
  refine ⟨fun x ↦ (4 * N) • H ((2 : ℝ) • (x - z)), fun x hx ↦ ?_, hb1, hb2⟩
  have h1 := hasFDerivAt_fderiv_comp_affine N 2 z x (hH _ (hin2 x hx))
  rw [← huv, show N * 2 ^ 2 = 4 * N by ring] at h1
  exact h1

/-- **The interior `C^{2,α}` estimate for concave fully nonlinear equations.** Let `u` be a
viscosity solution of `F(D²u) = 0` in `B_1` with `|u| ≤ N` and `|F(0)| ≤ N`, where `F` is uniformly
elliptic and concave. Then `u` is twice continuously differentiable in `B_{1/2}`, and the bound and
the Hölder constant of its second derivatives there are at most `C N`. The constants `α` and `C`
depend only on `d`, `λ`, `Λ`. -/
theorem exists_holderBound_fderiv_fderiv_of_isViscositySolution (d : ℕ) (hd : 0 < d)
    {lam Lam : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (u : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℝ), IsUniformlyElliptic lam Lam F →
      ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F → 0 < N → |F 0| ≤ N →
      IsViscositySolution F (fun _ ↦ 0) (ball 0 1) u →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, |u x| ≤ N) →
      ContDiffOn ℝ 2 u (ball 0 (1 / 2)) ∧
        HolderBound α (C * N) (fderiv ℝ (fderiv ℝ u)) (ball 0 (1 / 2)) := by
  obtain ⟨α, ρ, C, hα, hα1, hρ, hC, hnear⟩ := exists_hasFDerivAt_fderiv_near d hd hl hlL
  obtain ⟨_, _, _, _, _, hfirst⟩ := exists_holderBound_fderiv_of_isViscositySolution d hd hl hlL
  refine ⟨α, (1 + 2 * (ρ ^ α)⁻¹) * C, hα, hα1, by positivity,
    fun F u N hF hconc hN hF0 hu huN ↦ ?_⟩
  have hd1 := (hfirst F (fun _ ↦ 0) u N 0 ⟨hF, hu, huN, le_rfl, fun x _ y _ ↦ by simp⟩).1
  have hloc : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      DifferentiableAt ℝ (fderiv ℝ u) x ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * N ∧
      ∀ y, dist x y < ρ →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * N * dist x y ^ α := by
    intro x hx
    obtain ⟨H, hH, hHb, hHα⟩ := hnear F u N hF hconc hN hF0 hu huN x hx
    have hxx := mem_ball_self (x := x) hρ
    refine ⟨(hH x hxx).differentiableAt, ?_, fun y hy ↦ ?_⟩
    · rw [(hH x hxx).fderiv]
      exact hHb x hxx
    · have hy' : y ∈ ball x ρ := by rwa [mem_ball, dist_comm]
      rw [(hH x hxx).fderiv, (hH y hy').fderiv, dist_eq_norm]
      exact hHα x hxx y hy'
  have hbound : HolderBound α ((1 + 2 * (ρ ^ α)⁻¹) * C * N) (fderiv ℝ (fderiv ℝ u))
      (ball 0 (1 / 2)) := by
    rw [mul_assoc]
    exact holderBound_of_local hρ hα (by positivity) (fun x hx ↦ (hloc x hx).2.1)
      fun x hx y _ hxy ↦ (hloc x hx).2.2 y hxy
  refine ⟨?_, hbound⟩
  have hcont : ContinuousOn (fderiv ℝ (fderiv ℝ u)) (ball 0 (1 / 2)) :=
    hbound.continuousOn hα
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  refine ⟨hd1, by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  exact ⟨fun x hx ↦ (hloc x hx).1.differentiableWithinAt, by simp, contDiffOn_zero.2 hcont⟩

end EllipticRegularity
