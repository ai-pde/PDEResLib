import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.DifferenceQuotients
import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.Limits

/-!
# Higher interior regularity for parabolic equations

Classical solutions of `∂ₜu = tr(A D²u) + b·∇u + c u + f` are as smooth as the coefficients and the
data permit: they are in the parabolic Hölder class of the order `k + 2 + α` if `A`, `b`, `c` and
`f` are in the class of the order `k + α`, and they are smooth in space-time if `A`, `b`, `c` and
`f` are smooth. The derivatives in space are treated by differentiating the equation, and the
derivative in time is expressed by the equation.

## Main results

* `IsClassicalSolution.spaceFDeriv_apply`: the directional derivatives in space are classical
  solutions of the differentiated equation.
* `IsClassicalSolution.parabolicHolderOn_add_two`: the gain of two orders.
* `IsClassicalSolution.contDiffOn_infty`: solutions of equations with smooth coefficients and
  smooth data are smooth.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter IV.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, American
  Mathematical Society, 1996, Chapter 8.
-/

open Set Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {U : Set (ℝ × 𝔼 d)} {α : ℝ} {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : ℝ × (𝔼 d) → 𝔼 d}
  {c f u : ℝ × (𝔼 d) → ℝ} {k : ℕ}

/-- The data of the difference quotients converge to the data of the derivative. -/
theorem tendsto_spaceDiffQuot_data {z : ℝ × 𝔼 d} {v : 𝔼 d} {a : ℕ → ℝ}
    (ha0 : Tendsto a atTop (𝓝 0))
    (hA : Tendsto (fun n ↦ spaceDiffQuot (a n) v A z) atTop (𝓝 (spaceFDeriv A z v)))
    (hb : Tendsto (fun n ↦ spaceDiffQuot (a n) v b z) atTop (𝓝 (spaceFDeriv b z v)))
    (hc : Tendsto (fun n ↦ spaceDiffQuot (a n) v c z) atTop (𝓝 (spaceFDeriv c z v)))
    (hf : Tendsto (fun n ↦ spaceDiffQuot (a n) v f z) atTop (𝓝 (spaceFDeriv f z v)))
    (hu : ContinuousAt u z) (hu1 : ContinuousAt (spaceFDeriv u) z)
    (hu2 : ContinuousAt (spaceFDeriv (spaceFDeriv u)) z) :
    Tendsto (fun n ↦ spaceDiffQuot (a n) v f z +
      (hessianTrace (spaceDiffQuot (a n) v A z) (spaceFDeriv (spaceFDeriv u) (z.1, z.2 + a n • v)) +
        spaceFDeriv u (z.1, z.2 + a n • v) (spaceDiffQuot (a n) v b z) +
          spaceDiffQuot (a n) v c z * u (z.1, z.2 + a n • v)))
      atTop (𝓝 (derivData A b c f u v z)) := by
  have h0 : Tendsto (fun n ↦ z.2 + a n • v) atTop (𝓝 z.2) := by
    simpa using (ha0.smul_const v).const_add z.2
  have h1 : Tendsto (fun n ↦ (z.1, z.2 + a n • v)) atTop (𝓝 z) := tendsto_const_nhds.prodMk_nhds h0
  have h2 : Tendsto (fun n ↦ spaceFDeriv u (z.1, z.2 + a n • v)) atTop (𝓝 (spaceFDeriv u z)) :=
    hu1.tendsto.comp h1
  exact hf.add (((tendsto_hessianTrace hA (hu2.tendsto.comp h1)).add
    (tendsto_apply_apply h2 hb)).add (hc.mul (hu.tendsto.comp h1)))

/-- The local form of the differentiation of the equation. -/
private theorem IsClassicalSolution.exists_spaceFDeriv_apply (h : IsClassicalSolution U A b c f u)
    (hU : IsOpen U) (hα : 0 < α) (hα1 : α < 1)
    (hell : ∀ z ∈ U, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hA : ParabolicHolderOn α 1 A U) (hb : ParabolicHolderOn α 1 b U)
    (hc : ParabolicHolderOn α 1 c U) (hf : ParabolicHolderOn α 1 f U) (v : 𝔼 d) {z₀ : ℝ × 𝔼 d}
    (hz₀ : z₀ ∈ U) : ∃ V, IsOpen V ∧ z₀ ∈ V ∧ V ⊆ U ∧
      IsClassicalSolution V A b c (derivData A b c f u v) (fun z ↦ spaceFDeriv u z v) := by
  obtain ⟨lam, hlam, hlow⟩ := hell z₀ hz₀
  have hu := h.isC21On
  have h2u := h.parabolicHolderOn_two hU hα hα1 hell hA.1 hb.1 hc.1 hf.1
  have hu2 : LocParabolicHolderOn α (spaceFDeriv (spaceFDeriv u)) U :=
    ((h2u.spaceFDeriv hU).spaceFDeriv hU).locHolder
  obtain ⟨R, ⟨hR, hR1, hRU⟩, hlow, ⟨M₁, hA0⟩, ⟨M₂, hb0⟩, ⟨M₃, hc0⟩, ⟨N₁, hA1⟩, ⟨N₂, hb1⟩, ⟨N₃, hc1⟩,
      ⟨N₄, hf1⟩, ⟨N₅, hu0⟩, ⟨N₆, hu1⟩, ⟨N₇, hu2⟩⟩ :=
    ((eventually_parabolicBall_subset hU hz₀).and
      ((eventually_lower_bound_parabolicBall hU (hA.1.continuousOn hα) hz₀ hlam hlow).and
      ((hA.1.eventually_bound hα hz₀).and ((hb.1.eventually_bound hα hz₀).and
      ((hc.1.eventually_bound hα hz₀).and
      (((hA.spaceFDeriv hU).locHolder.eventually_bound hα hz₀).and
      (((hb.spaceFDeriv hU).locHolder.eventually_bound hα hz₀).and
      (((hc.spaceFDeriv hU).locHolder.eventually_bound hα hz₀).and
      (((hf.spaceFDeriv hU).locHolder.eventually_bound hα hz₀).and
      (((hu.locParabolicHolderOn hU hα1.le).eventually_bound hα hz₀).and
      (((hu.locParabolicHolderOn_spaceFDeriv hU hα1.le).eventually_bound hα hz₀).and
        (hu2.eventually_bound hα hz₀)))))))))))).exists
  have hTR := parabolicBall_subset z₀ (half_pos hR).le (half_le_self hR.le)
  -- the steps of the difference quotients
  set δ := R / (2 * (‖v‖ + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδv : δ * ‖v‖ ≤ R / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg v]
  have hTS : ∀ z ∈ parabolicBall z₀ (R / 2), ∀ w : 𝔼 d, ‖w‖ ≤ δ * ‖v‖ →
      (z.1, z.2 + w) ∈ parabolicBall z₀ R := by
    refine fun z hz w hw ↦ ⟨(hTR hz).1, ?_⟩
    have h1 := hz.2
    rw [mem_ball, dist_eq_norm] at h1 ⊢
    calc ‖z.2 + w - z₀.2‖ = ‖(z.2 - z₀.2) + w‖ := by congr 1; abel
      _ ≤ ‖z.2 - z₀.2‖ + ‖w‖ := norm_add_le _ _
      _ < R := by linarith
  set a : ℕ → ℝ := fun n ↦ δ * (1 / ((n : ℝ) + 1)) with ha
  have ha1 : ∀ n, a n ≠ 0 := fun n ↦ by positivity
  have haδ : ∀ n, |a n| ≤ δ := fun n ↦ by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right hδ0.le (div_le_one_of_le₀ (by simp) (by positivity))
  have ha0 : Tendsto a atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  have hseg : ∀ n, ∀ z ∈ parabolicBall z₀ (R / 2), ∀ t ∈ Icc (0 : ℝ) 1,
      (z.1, z.2 + t • a n • v) ∈ parabolicBall z₀ R := fun n z hz t ht ↦ hTS z hz _ (by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * (|a n| * ‖v‖) ≤ 1 * (δ * ‖v‖) := by
          gcongr
          exacts [ht.2, haδ n]
      _ = _ := one_mul _)
  -- the uniform estimate
  obtain ⟨N, hN⟩ := exists_holderBound_spaceDiffQuot_data hTS
    (fun z hz ↦ hA.differentiableAt_space z (hRU hz))
    (fun z hz ↦ hb.differentiableAt_space z (hRU hz))
    (fun z hz ↦ hc.differentiableAt_space z (hRU hz))
    (fun z hz ↦ hf.differentiableAt_space z (hRU hz)) hA1 hb1 hc1 hf1 hu0 hu1 hu2
  set M := max M₁ (max M₂ M₃)
  obtain ⟨C, hC0, hC⟩ := exists_holderBound_of_isClassicalSolution hα hα1 (half_pos hlam)
    (half_pos hR) ((half_le_self hR.le).trans hR1) (fun z hz ↦ hlow z (hTR hz))
    (hA0.mono hTR (le_max_left _ _ : M₁ ≤ M))
    (hb0.mono hTR ((le_max_left _ _).trans (le_max_right _ _) : M₂ ≤ M))
    (hc0.mono hTR ((le_max_right _ _).trans (le_max_right _ _) : M₃ ≤ M))
  have hsol : ∀ n, IsClassicalSolution (parabolicBall z₀ (R / 2)) A b c _
      (Parabolic.spaceDiffQuot (a n) v u) := fun n ↦
    (h.mono hRU).spaceDiffQuot (isOpen_parabolicBall _ _) hTR fun z hz ↦ by
      simpa using hseg n z hz 1 (by simp)
  have hdu : ∀ z ∈ parabolicBall z₀ R, DifferentiableAt ℝ (fun y ↦ u (z.1, y)) z.2 :=
    fun z hz ↦ hu.differentiableAt_space z (hRU hz)
  have hest := fun n ↦ hC _ _ (max N (N₆ * ‖v‖)) (hsol n)
    ((hN (a n) (ha1 n) (haδ n)).mono subset_rfl (le_max_left _ _)) fun z hz ↦
      ((ParabolicHolderBound.spaceDiffQuot (ha1 n) hdu hu1 (hseg n)).norm_le z hz).trans
        (le_max_right _ _)
  -- the limit
  have hq := parabolicBall_subset z₀ (by positivity) (by linarith : R / 2 / 4 ≤ R / 2)
  have hs := parabolicBall_subset z₀ (by positivity) (by linarith : R / 2 / 4 / 2 ≤ R / 2)
  obtain ⟨h1, h2⟩ := isC21On_of_tendstoUniformlyOn hα (by positivity : 0 < R / 2 / 4)
    (fun n ↦ (hsol n).isC21On.mono hq) (fun n ↦ (hest n).2) (fun n ↦ (hest n).1)
    ((tendstoUniformlyOn_spaceDiffQuot hα hdu hu1 ha1 ha0 hseg).mono hq)
  refine ⟨_, isOpen_parabolicBall z₀ (R / 2 / 4 / 2), mem_parabolicBall_self z₀ (by positivity),
    hs.trans (hTR.trans hRU), h1, fun z hz ↦ ?_⟩
  have hzU : U ∈ 𝓝 z := hU.mem_nhds (hRU (hTR (hs hz)))
  obtain ⟨h3, h4, h5⟩ := h2 z hz
  refine tendsto_nhds_unique h3 (Tendsto.congr (fun n ↦ ((hsol n).equation z (hs hz)).symm) ?_)
  refine (((tendsto_hessianTrace tendsto_const_nhds h5).add
    (tendsto_apply_apply h4 tendsto_const_nhds)).add (tendsto_const_nhds.mul
      ((tendstoUniformlyOn_spaceDiffQuot hα hdu hu1 ha1 ha0 hseg).tendsto_at (hs hz)))).add
    (tendsto_spaceDiffQuot_data ha0 ?_ ?_ ?_ ?_ (hu.continuousOn.continuousAt hzU)
      (hu.continuousOn_spaceFDeriv.continuousAt hzU)
      (hu.continuousOn_spaceFDeriv_two.continuousAt hzU))
  · exact (tendstoUniformlyOn_spaceDiffQuot hα (fun z hz ↦ hA.differentiableAt_space z (hRU hz))
      hA1 ha1 ha0 hseg).tendsto_at (hs hz)
  · exact (tendstoUniformlyOn_spaceDiffQuot hα (fun z hz ↦ hb.differentiableAt_space z (hRU hz))
      hb1 ha1 ha0 hseg).tendsto_at (hs hz)
  · exact (tendstoUniformlyOn_spaceDiffQuot hα (fun z hz ↦ hc.differentiableAt_space z (hRU hz))
      hc1 ha1 ha0 hseg).tendsto_at (hs hz)
  · exact (tendstoUniformlyOn_spaceDiffQuot hα (fun z hz ↦ hf.differentiableAt_space z (hRU hz))
      hf1 ha1 ha0 hseg).tendsto_at (hs hz)

/-- **Differentiation of the equation in space.** If the coefficients and the data have locally
Hölder spatial derivatives, then the directional derivatives in space of a classical solution are
classical solutions of the differentiated equation. -/
theorem IsClassicalSolution.spaceFDeriv_apply (h : IsClassicalSolution U A b c f u)
    (hU : IsOpen U) (hα : 0 < α) (hα1 : α < 1)
    (hell : ∀ z ∈ U, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hA : ParabolicHolderOn α 1 A U) (hb : ParabolicHolderOn α 1 b U)
    (hc : ParabolicHolderOn α 1 c U) (hf : ParabolicHolderOn α 1 f U) (v : 𝔼 d) :
    IsClassicalSolution U A b c (derivData A b c f u v) (fun z ↦ spaceFDeriv u z v) := by
  have h1 := fun z hz ↦ h.exists_spaceFDeriv_apply hU hα hα1 hell hA hb hc hf v (z₀ := z) hz
  have h2 : ∀ {G : Type} [NormedAddCommGroup G] {g : ℝ × (𝔼 d) → G},
      (∀ V, IsClassicalSolution V A b c (derivData A b c f u v) (fun z ↦ spaceFDeriv u z v) →
        ContinuousOn g V) → ContinuousOn g U := fun hg z hz ↦ by
    obtain ⟨V, hV, hzV, -, h3⟩ := h1 z hz
    exact ((hg V h3).continuousAt (hV.mem_nhds hzV)).continuousWithinAt
  refine ⟨⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, h2 fun V hV ↦ hV.isC21On.continuousOn,
    h2 fun V hV ↦ hV.isC21On.continuousOn_timeDeriv,
    h2 fun V hV ↦ hV.isC21On.continuousOn_spaceFDeriv,
    h2 fun V hV ↦ hV.isC21On.continuousOn_spaceFDeriv_two⟩, fun z hz ↦ ?_⟩ <;>
    obtain ⟨V, -, hzV, -, h3⟩ := h1 z hz
  exacts [h3.isC21On.differentiableAt_time z hzV, h3.isC21On.differentiableAt_space z hzV,
    h3.isC21On.differentiableAt_spaceFDeriv z hzV, h3.equation z hzV]

/-- The trace of two functions in a parabolic Hölder class. -/
theorem ParabolicHolderOn.hessianTrace (hU : IsOpen U) (hα : 0 < α)
    {B : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} (hA : ParabolicHolderOn α k A U)
    (hB : ParabolicHolderOn α k B U) :
    ParabolicHolderOn α k (fun z ↦ hessianTrace (A z) (B z)) U := by
  refine ParabolicHolderOn.sum hU Finset.univ fun i ↦ ?_
  set e := stdOrthonormalBasis ℝ (𝔼 d) i
  exact ParabolicHolderOn.bilin hU hα (ContinuousLinearMap.id ℝ ((𝔼 d) →L[ℝ] ℝ))
    (hB.clm_comp hU (ContinuousLinearMap.apply ℝ ((𝔼 d) →L[ℝ] ℝ) e))
    (hA.clm_comp hU (ContinuousLinearMap.apply ℝ (𝔼 d) e))

/-- The regularity of the operator applied to a function. -/
theorem parabolicHolderOn_operator (hU : IsOpen U) (hα : 0 < α) (hA : ParabolicHolderOn α k A U)
    (hb : ParabolicHolderOn α k b U) (hc : ParabolicHolderOn α k c U)
    {B : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} {l : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ}
    (hB : ParabolicHolderOn α k B U) (hl : ParabolicHolderOn α k l U)
    (hu : ParabolicHolderOn α k u U) :
    ParabolicHolderOn α k (fun z ↦ hessianTrace (A z) (B z) + l z (b z) + c z * u z) U :=
  ((hA.hessianTrace hU hα hB).add hU (ParabolicHolderOn.bilin hU hα
    (ContinuousLinearMap.id ℝ ((𝔼 d) →L[ℝ] ℝ)) hl hb)).add hU
      (ParabolicHolderOn.bilin hU hα (ContinuousLinearMap.mul ℝ ℝ) hc hu)

/-- **Higher interior regularity.** If the coefficients and the data are in the parabolic Hölder
class of the order `k + α`, then every classical solution is in the class of the order
`k + 2 + α`. -/
theorem IsClassicalSolution.parabolicHolderOn_add_two (h : IsClassicalSolution U A b c f u)
    (hU : IsOpen U) (hα : 0 < α) (hα1 : α < 1)
    (hell : ∀ z ∈ U, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hA : ParabolicHolderOn α k A U) (hb : ParabolicHolderOn α k b U)
    (hc : ParabolicHolderOn α k c U) (hf : ParabolicHolderOn α k f U) :
    ParabolicHolderOn α (k + 2) u U := by
  induction k generalizing f u with
  | zero => exact h.parabolicHolderOn_two hU hα hα1 hell hA hb hc hf
  | succ k ih =>
    have hu := ih h hA.of_succ hb.of_succ hc.of_succ hf.of_succ
    have h1 : 1 ≤ k + 1 := by omega
    -- the derivatives in space
    have h2 : ∀ v, ParabolicHolderOn α (k + 2) (fun z ↦ spaceFDeriv u z v) U := fun v ↦
      ih (h.spaceFDeriv_apply hU hα hα1 hell (hA.of_le h1) (hb.of_le h1) (hc.of_le h1)
        (hf.of_le h1) v) hA.of_succ hb.of_succ hc.of_succ
        ((hf.spaceFDeriv_apply v).add hU (parabolicHolderOn_operator hU hα
          (hA.spaceFDeriv_apply v) (hb.spaceFDeriv_apply v) (hc.spaceFDeriv_apply v)
          ((hu.spaceFDeriv hU).spaceFDeriv hU) (hu.spaceFDeriv hU).of_succ hu.of_succ.of_succ))
    have h3 : ParabolicHolderOn α (k + 2) (spaceFDeriv u) U := .of_clm_apply hU h2
    -- the derivative in time
    have h4 : ParabolicHolderOn α (k + 1) (Parabolic.timeDeriv u) U :=
      ((parabolicHolderOn_operator hU hα hA hb hc (h3.spaceFDeriv hU) h3.of_succ hu.of_succ).add hU
        hf).congr hU h.equation
    exact ⟨hu.locHolder, h.isC21On.differentiableAt_space, h.isC21On.differentiableAt_time, h2, h4⟩

/-- **Smoothness of solutions.** Classical solutions of a parabolic equation with smooth
coefficients and smooth data are smooth in space-time. -/
theorem IsClassicalSolution.contDiffOn_infty (h : IsClassicalSolution U A b c f u)
    (hU : IsOpen U) (hell : ∀ z ∈ U, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hA : ContDiffOn ℝ ∞ A U) (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ u U := by
  refine _root_.contDiffOn_infty.2 fun n ↦ ?_
  have h1 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ × (𝔼 d) → F},
      ContDiffOn ℝ ∞ g U → ParabolicHolderOn (1 / 2) (2 * n) g U := fun hg ↦
    (_root_.contDiffOn_infty.1 hg (2 * n + 1)).parabolicHolderOn hU (by norm_num)
  exact (h.parabolicHolderOn_add_two hU (by norm_num) (by norm_num) hell (h1 hA) (h1 hb) (h1 hc)
    (h1 hf)).of_succ.of_succ.contDiffOn hU (by norm_num)

end EllipticRegularity.Parabolic
