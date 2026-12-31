import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.ParabolicSpace
import PDEResLib.EllipticRegularity.Parabolic.Schauder.ClassicalSolutions
import PDEResLib.Toolkit.Calculus.Differentiation.HolderLimits

/-!
# Limits of functions of class `C^{2,1}`

Uniform limits of functions `gₙ` of class `C^{2,1}` with a common Hölder bound of `D²gₙ` and `∂ₜgₙ`
for the parabolic distance are of class `C^{2,1}`, and the derivatives converge.

## Main results

* `isC21On_of_tendstoUniformlyOn`: the limit theorem.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {α K R : ℝ} {z₀ : ℝ × E} {g : ℕ → ℝ × E → F} {g₀ : ℝ × E → F}

/-- The slices in space of the limit. -/
private theorem limit_slice_space [CompleteSpace F] (hα : 0 < α) (hK : 0 ≤ K) (hR : 0 < R)
    (hg : ∀ n, IsC21On (g n) (parabolicBall z₀ R))
    (h2 : ∀ n, ParabolicHolderBound α K (spaceFDeriv (spaceFDeriv (g n))) (parabolicBall z₀ R))
    (hlim : TendstoUniformlyOn g g₀ atTop (parabolicBall z₀ R)) {z : ℝ × E}
    (hz : z ∈ parabolicBall z₀ (R / 2)) :
    DifferentiableAt ℝ (fun y ↦ g₀ (z.1, y)) z.2 ∧
      DifferentiableAt ℝ (fun y ↦ spaceFDeriv g₀ (z.1, y)) z.2 ∧
      Tendsto (fun n ↦ spaceFDeriv (g n) z) atTop (𝓝 (spaceFDeriv g₀ z)) ∧
      Tendsto (fun n ↦ spaceFDeriv (spaceFDeriv (g n)) z) atTop
        (𝓝 (spaceFDeriv (spaceFDeriv g₀) z)) := by
  have ht := (parabolicBall_subset z₀ (by positivity) (half_le_self hR.le) hz).1
  have hmaps : ∀ x ∈ ball z₀.2 R, (z.1, x) ∈ parabolicBall z₀ R := fun x hx ↦ ⟨ht, hx⟩
  obtain ⟨h3, -, h4, h5⟩ := contDiffOn_two_of_tendstoUniformlyOn hα hK (half_pos hR)
    (isOpen_ball (x := z₀.2) (ε := R)) (isOpen_ball (x := z₀.2) (ε := R / 2))
    (fun x hx ↦ closedBall_subset_ball' (by linarith [mem_ball.1 hx]))
    (g := fun n x ↦ g n (z.1, x)) (g₀ := fun x ↦ g₀ (z.1, x))
    (fun n ↦ ((hg n).contDiffOn_slice (isOpen_parabolicBall _ _) z.1).mono hmaps)
    (fun n y hy w hw ↦ by
      rw [← dist_eq_norm y w]
      exact ((h2 n).slice z.1).norm_sub_le y (hmaps y hy) w (hmaps w hw))
    (Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
      (Metric.tendstoUniformlyOn_iff.1 hlim ε hε).mono fun n hn x hx ↦ hn _ (hmaps x hx))
  have h6 := h3.contDiffAt (isOpen_ball.mem_nhds hz.2)
  exact ⟨h6.differentiableAt two_ne_zero,
    (h6.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero,
    h4.tendsto_at hz.2, h5.tendsto_at hz.2⟩

/-- The slices in time of the limit. -/
private theorem limit_slice_time [CompleteSpace F] (hα : 0 < α) (hK : 0 ≤ K) (hR : 0 < R)
    (hg : ∀ n, IsC21On (g n) (parabolicBall z₀ R))
    (h1 : ∀ n, ParabolicHolderBound α K (timeDeriv (g n)) (parabolicBall z₀ R))
    (hlim : TendstoUniformlyOn g g₀ atTop (parabolicBall z₀ R)) {z : ℝ × E}
    (hz : z ∈ parabolicBall z₀ (R / 2)) :
    DifferentiableAt ℝ (fun s ↦ g₀ (s, z.2)) z.1 ∧
      Tendsto (fun n ↦ timeDeriv (g n) z) atTop (𝓝 (timeDeriv g₀ z)) := by
  have hx := (parabolicBall_subset z₀ (by positivity) (half_le_self hR.le) hz).2
  have hmaps : ∀ s ∈ ball z₀.1 (R ^ 2), (s, z.2) ∈ parabolicBall z₀ R := fun s hs ↦
    ⟨by rwa [Real.ball_eq_Ioo] at hs, hx⟩
  have ht : z.1 ∈ ball z₀.1 ((R / 2) ^ 2) := by
    rw [Real.ball_eq_Ioo]
    exact hz.1
  obtain ⟨h3, -, h4⟩ := contDiffOn_one_of_tendstoUniformlyOn (half_pos hα) hK
    (by positivity : 0 < R ^ 2 / 2) (isOpen_ball (x := z₀.1) (ε := R ^ 2))
    (isOpen_ball (x := z₀.1) (ε := (R / 2) ^ 2))
    (fun s hs ↦ closedBall_subset_ball' (by nlinarith [mem_ball.1 hs]))
    (g := fun n s ↦ g n (s, z.2)) (g₀ := fun s ↦ g₀ (s, z.2))
    (fun n ↦ by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_ball]
      exact ⟨fun s hs ↦ ((hg n).differentiableAt_time _
        (hmaps s hs)).differentiableWithinAt, by simp, contDiffOn_zero.2
          ((hg n).continuousOn_timeDeriv.comp (f := fun s ↦ (s, z.2)) (by fun_prop) hmaps)⟩)
    (fun n s hs t ht ↦ by
      have h5 : fderiv ℝ (fun s ↦ g n (s, z.2)) s - fderiv ℝ (fun s ↦ g n (s, z.2)) t =
          ContinuousLinearMap.toSpanSingleton ℝ (timeDeriv (g n) (s, z.2) -
            timeDeriv (g n) (t, z.2)) := by
        ext
        simp [timeDeriv]
      have h6 : parabolicDist (s, z.2) (t, z.2) ^ α = ‖s - t‖ ^ (α / 2) := by
        rw [parabolicDist, dist_self, max_eq_left (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (abs_nonneg _), Real.norm_eq_abs]
        congr 1
        ring
      rw [h5, ContinuousLinearMap.norm_toSpanSingleton, ← h6]
      exact (h1 n).norm_sub_le _ (hmaps s hs) _ (hmaps t ht))
    (Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
      (Metric.tendstoUniformlyOn_iff.1 hlim ε hε).mono fun n hn s hs ↦ hn _ (hmaps s hs))
  refine ⟨(h3.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt one_ne_zero, ?_⟩
  exact ((ContinuousLinearMap.apply ℝ F (1 : ℝ)).continuous.tendsto _).comp (h4.tendsto_at ht)

/-- Equicontinuity of the spatial differentials. -/
private theorem norm_spaceFDeriv_sub_le_of_bound {w : ℝ × E → F} (hR : 0 < R)
    (hw : IsC21On w (parabolicBall z₀ R))
    (h1 : ParabolicHolderBound α K (timeDeriv w) (parabolicBall z₀ R))
    (h2 : ParabolicHolderBound α K (spaceFDeriv (spaceFDeriv w)) (parabolicBall z₀ R))
    {y z : ℝ × E} (hy : y ∈ parabolicBall z₀ (R / 2)) (hz : z ∈ parabolicBall z₀ (R / 2))
    (hyz : parabolicDist y z ≤ R / 4) :
    ‖spaceFDeriv w y - spaceFDeriv w z‖ ≤ (3 * K + 2 * K) * parabolicDist y z := by
  have hsub : ∀ q ∈ parabolicBall z₀ (R / 2), closedCylinder q (R / 4) ⊆ parabolicBall z₀ R :=
    fun q hq p hp ↦ by
      have h3 := (mem_parabolicBall (half_pos hR)).1 hq
      have h4 := parabolicDist_le_of_mem_closedCylinder (by positivity) hp
      exact (mem_parabolicBall hR).2 (by linarith [parabolicDist_triangle p q z₀])
  have h5 : ∀ {p q : ℝ × E}, q ∈ parabolicBall z₀ (R / 2) → p.1 ≤ q.1 →
      parabolicDist p q ≤ R / 4 →
      ‖spaceFDeriv w p - spaceFDeriv w q‖ ≤ (3 * K + 2 * K) * parabolicDist p q :=
    fun hq hpq hd ↦ hw.norm_spaceFDeriv_sub_le (by positivity) (hsub _ hq)
      (fun p hp ↦ h2.norm_le p (hsub _ hq hp)) (fun p hp ↦ h1.norm_le p (hsub _ hq hp))
      (mem_closedCylinder_of_parabolicDist_le hpq hd)
  rcases le_total y.1 z.1 with h | h
  · exact h5 hz h hyz
  · rw [norm_sub_rev, parabolicDist_comm]
    exact h5 hy h (by rwa [parabolicDist_comm])

/-- **Uniform limits of functions of class `C^{2,1}`.** Let `gₙ` be of class `C^{2,1}` on a ball of
the parabolic distance, with a common `C^α` bound of `D²gₙ` and `∂ₜgₙ`, and let `gₙ → g₀` uniformly.
Then `g₀` is of class `C^{2,1}` on the ball of half the radius, and `Dgₙ`, `D²gₙ` and `∂ₜgₙ`
converge there to the derivatives of `g₀`. -/
theorem isC21On_of_tendstoUniformlyOn [CompleteSpace F] (hα : 0 < α) (hR : 0 < R)
    (hg : ∀ n, IsC21On (g n) (parabolicBall z₀ R))
    (h1 : ∀ n, ParabolicHolderBound α K (timeDeriv (g n)) (parabolicBall z₀ R))
    (h2 : ∀ n, ParabolicHolderBound α K (spaceFDeriv (spaceFDeriv (g n))) (parabolicBall z₀ R))
    (hlim : TendstoUniformlyOn g g₀ atTop (parabolicBall z₀ R)) :
    IsC21On g₀ (parabolicBall z₀ (R / 2)) ∧ ∀ z ∈ parabolicBall z₀ (R / 2),
      Tendsto (fun n ↦ timeDeriv (g n) z) atTop (𝓝 (timeDeriv g₀ z)) ∧
      Tendsto (fun n ↦ spaceFDeriv (g n) z) atTop (𝓝 (spaceFDeriv g₀ z)) ∧
      Tendsto (fun n ↦ spaceFDeriv (spaceFDeriv (g n)) z) atTop
        (𝓝 (spaceFDeriv (spaceFDeriv g₀) z)) := by
  have hK := (h1 0).nonneg
  have hsub := parabolicBall_subset z₀ (by positivity) (half_le_self hR.le)
  have hs := fun z hz ↦ limit_slice_space hα hK hR hg h2 hlim (z := z) hz
  have ht := fun z hz ↦ limit_slice_time hα hK hR hg h1 hlim (z := z) hz
  refine ⟨⟨fun z hz ↦ (ht z hz).1, fun z hz ↦ (hs z hz).1, fun z hz ↦ (hs z hz).2.1,
    (hlim.continuousOn (Frequently.of_forall fun n ↦ (hg n).continuousOn)).mono hsub, ?_, ?_, ?_⟩,
    fun z hz ↦ ⟨(ht z hz).2, (hs z hz).2.2.1, (hs z hz).2.2.2⟩⟩
  · exact continuousOn_of_le_parabolicDist (K := K) hα fun y hy z hz ↦
      le_of_tendsto ((ht y hy).2.sub (ht z hz).2).norm
        (.of_forall fun n ↦ (h1 n).norm_sub_le y (hsub hy) z (hsub hz))
  · intro z hz
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (g := fun y ↦ (3 * K + 2 * K) * parabolicDist z y) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_parabolicBall z (R / 4)).mem_nhds (mem_parabolicBall_self z (by positivity)))]
        with y hy hyz
      rw [parabolicDist_comm]
      exact le_of_tendsto ((hs y hy).2.2.1.sub (hs z hz).2.2.1).norm (.of_forall fun n ↦
        norm_spaceFDeriv_sub_le_of_bound hR (hg n) (h1 n) (h2 n) hy hz
          ((mem_parabolicBall (by positivity)).1 hyz).le)
    · simpa [parabolicDist_self] using (((continuous_parabolicDist z).tendsto z).const_mul
        (3 * K + 2 * K)).mono_left (nhdsWithin_le_nhds (s := parabolicBall z₀ (R / 2)))
  · exact continuousOn_of_le_parabolicDist (K := K) hα fun y hy z hz ↦
      le_of_tendsto ((hs y hy).2.2.2.sub (hs z hz).2.2.2).norm
        (.of_forall fun n ↦ (h2 n).norm_sub_le y (hsub hy) z (hsub hz))

end EllipticRegularity.Parabolic
