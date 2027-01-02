import PDEResLib.EllipticRegularity.Elliptic.Schauder.DifferenceQuotients
import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.HolderClasses
import PDEResLib.EllipticRegularity.Parabolic.Schauder.SecondOrder

/-!
# Difference quotients in space of solutions of parabolic equations

Let `u` be a classical solution of `∂ₜu = tr(A D²u) + b·∇u + c u + f` on an open set of the
space-time. If the coefficients and the data are locally Hölder continuous for the parabolic
distance, then so are `D²u` and `∂ₜu`. If they have in addition spatial derivatives with this
property, then the directional derivatives `∂ₐu` in space are classical solutions of the
differentiated equation. The proof applies the interior estimate to the difference quotients in
space, uniformly in the step, and passes to the limit.

## Main definitions

* `IsClassicalSolution U A b c f u`: classical solutions of class `C^{2,1}`.
* `derivData A b c f u a`: the data of the equation for `∂ₐu`.

## Main results

* `exists_holderBound_of_isClassicalSolution`: the interior estimate for families of solutions.
* `IsClassicalSolution.parabolicHolderOn_two`: solutions are in `C^{2+α,1+α/2}_loc`.
* `IsClassicalSolution.spaceDiffQuot`: the equation for the difference quotients.
* `IsClassicalSolution.spaceFDeriv_apply`: the differentiated equation.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, American
  Mathematical Society, 1996, Chapter 8.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {U V : Set (ℝ × 𝔼 d)} {α : ℝ} {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : ℝ × (𝔼 d) → 𝔼 d}
  {c f u : ℝ × (𝔼 d) → ℝ}

/-- A **classical solution** of `∂ₜu = tr(A D²u) + b·∇u + c u + f` on `U`. -/
structure IsClassicalSolution (U : Set (ℝ × 𝔼 d)) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
    (b : ℝ × (𝔼 d) → 𝔼 d) (c f u : ℝ × (𝔼 d) → ℝ) : Prop where
  /-- The solution is of class `C^{2,1}`. -/
  isC21On : IsC21On u U
  /-- The equation holds at every point. -/
  equation : ∀ z ∈ U, timeDeriv u z = hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) z) +
    spaceFDeriv u z (b z) + c z * u z + f z

/-- Restriction to a smaller set. -/
theorem IsClassicalSolution.mono (h : IsClassicalSolution U A b c f u) (hVU : V ⊆ U) :
    IsClassicalSolution V A b c f u :=
  ⟨h.isC21On.mono hVU, fun z hz ↦ h.equation z (hVU hz)⟩

/-! ### The interior estimate for families of solutions -/

/-- Hölder bounds at the scales `1` and `R ≤ 1`. -/
theorem mul_parabolicDist_rpow_le {E : Type*} [NormedAddCommGroup E] {M R : ℝ} (hM : 0 ≤ M)
    (hα : 0 ≤ α) (hR : 0 < R) (hR1 : R ≤ 1) (y z : ℝ × E) :
    M * parabolicDist y z ^ α ≤ M * (parabolicDist y z / R) ^ α := by
  have h1 := parabolicDist_nonneg y z
  gcongr
  exact le_div_self h1 hR hR1

/-- Hölder bounds and a lower bound of the matrix give normalized Schauder coefficients. -/
theorem isSchauderCoeff_of_holderBound {lam M R : ℝ} (hα : 0 ≤ α) (hR : 0 < R) (hR1 : R ≤ 1)
    (hlow : ∀ z ∈ U, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) (hA : ParabolicHolderBound α M A U)
    (hb : ParabolicHolderBound α M b U) (hc : ParabolicHolderBound α M c U) :
    IsSchauderCoeff U α lam M M R A b c := by
  have hR2 : R ^ 2 ≤ 1 := pow_le_one₀ hR.le hR1
  have h1 := mul_parabolicDist_rpow_le (E := 𝔼 d) hA.nonneg hα hR hR1
  exact ⟨hlow, hA.norm_le,
    fun z hz ↦ (mul_le_of_le_one_left (norm_nonneg _) hR1).trans (hb.norm_le z hz),
    fun z hz ↦ (mul_le_of_le_one_left (abs_nonneg _) hR2).trans (hc.norm_le z hz),
    fun y hy z hz ↦ (hA.norm_sub_le y hy z hz).trans (h1 y z),
    fun y hy z hz ↦ (mul_le_of_le_one_left (norm_nonneg _) hR1).trans
      ((hb.norm_sub_le y hy z hz).trans (h1 y z)),
    fun y hy z hz ↦ (mul_le_of_le_one_left (abs_nonneg _) hR2).trans
      ((hc.norm_sub_le y hy z hz).trans (h1 y z))⟩

/-- A Hölder bound of the right-hand side gives normalized bounds at the scales `R ≤ 1`. -/
theorem isSchauderData_of_holderBound {N R : ℝ} (hα : 0 ≤ α) (hR : 0 < R) (hR1 : R ≤ 1)
    (hf : ParabolicHolderBound α N f U) : IsSchauderData U α N R f := by
  have hR2 : R ^ 2 ≤ 1 := pow_le_one₀ hR.le hR1
  exact ⟨fun z hz ↦ (mul_le_of_le_one_left (abs_nonneg _) hR2).trans (hf.norm_le z hz),
    fun y hy z hz ↦ (mul_le_of_le_one_left (abs_nonneg _) hR2).trans
      ((hf.norm_sub_le y hy z hz).trans (mul_parabolicDist_rpow_le hf.nonneg hα hR hR1 y z))⟩

/-- Bounds of the interior estimate in terms of the class of Hölder bounds. -/
theorem parabolicHolderBound_of_scaled {G : Type*} [NormedAddCommGroup G] {g : ℝ × (𝔼 d) → G}
    {S : Set (ℝ × 𝔼 d)} {C N R : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N) (hR : 0 < R)
    (h0 : ∀ y ∈ S, R ^ 2 * ‖g y‖ ≤ C * (N + N))
    (h1 : ∀ y ∈ S, ∀ z ∈ S, R ^ 2 * ‖g y - g z‖ ≤ C * (N + N) * (parabolicDist y z / R) ^ α) :
    ParabolicHolderBound α (2 * C / R ^ 2 * (1 + (1 / R) ^ α) * N) g S := by
  have hq : 0 ≤ (1 / R) ^ α := by positivity
  refine ⟨by positivity, fun y hy ↦ ?_, fun y hy z hz ↦ ?_⟩
  · calc ‖g y‖ ≤ C * (N + N) / R ^ 2 := (le_div_iff₀' (by positivity)).2 (h0 y hy)
      _ = 2 * C / R ^ 2 * 1 * N := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hq
  · have hp := parabolicDist_nonneg y z
    calc ‖g y - g z‖ ≤ C * (N + N) * (parabolicDist y z / R) ^ α / R ^ 2 :=
          (le_div_iff₀' (by positivity)).2 (h1 y hy z hz)
      _ = 2 * C / R ^ 2 * (1 / R) ^ α * N * parabolicDist y z ^ α := by
          rw [Real.div_rpow hp hR.le, Real.div_rpow zero_le_one hR.le, Real.one_rpow]
          ring
      _ ≤ 2 * C / R ^ 2 * (1 + (1 / R) ^ α) * N * parabolicDist y z ^ α := by
          gcongr
          exact le_add_of_nonneg_left zero_le_one

/-- **The interior estimate for families of solutions.** On a fixed ball and for fixed coefficients,
the parabolic `C^α` norms of `D²u` and `∂ₜu` on a smaller ball are bounded by the maximum of `|u|`
and the `C^α` norm of the data. -/
theorem exists_holderBound_of_isClassicalSolution (hα : 0 < α) (hα1 : α < 1) {lam M R : ℝ}
    (hlam : 0 < lam) {z₀ : ℝ × 𝔼 d} (hR : 0 < R) (hR1 : R ≤ 1)
    (hlow : ∀ z ∈ parabolicBall z₀ R, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hA : ParabolicHolderBound α M A (parabolicBall z₀ R))
    (hb : ParabolicHolderBound α M b (parabolicBall z₀ R))
    (hc : ParabolicHolderBound α M c (parabolicBall z₀ R)) :
    ∃ C, 0 ≤ C ∧ ∀ (f u : ℝ × (𝔼 d) → ℝ) (N : ℝ),
      IsClassicalSolution (parabolicBall z₀ R) A b c f u →
      ParabolicHolderBound α N f (parabolicBall z₀ R) → (∀ z ∈ parabolicBall z₀ R, |u z| ≤ N) →
      ParabolicHolderBound α (C * N) (spaceFDeriv (spaceFDeriv u)) (parabolicBall z₀ (R / 4)) ∧
        ParabolicHolderBound α (C * N) (timeDeriv u) (parabolicBall z₀ (R / 4)) := by
  obtain ⟨C, hC, h⟩ := exists_hessian_holder_estimate d hα hα1 hlam M hA.nonneg
  refine ⟨2 * C / R ^ 2 * (1 + (1 / R) ^ α), by positivity, fun f u N hu hf huN ↦ ?_⟩
  have hN := hf.nonneg
  have hsub := cylinder_subset_parabolicBall z₀ hR
  have hsub' := parabolicBall_subset_cylinder z₀ hR
  obtain ⟨h2, h3⟩ := h (parabolicBall z₀ R) (z₀.1 + (R / 4) ^ 2, z₀.2) R N N A b c f u
    (isOpen_parabolicBall _ _) hsub hR (isSchauderCoeff_of_holderBound hα.le hR hR1
      (fun z hz ↦ hlow z (hsub hz)) (hA.mono hsub le_rfl) (hb.mono hsub le_rfl)
      (hc.mono hsub le_rfl)) hu.isC21On (fun z hz ↦ hu.equation z (hsub hz))
    (isSchauderData_of_holderBound hα.le hR hR1 (hf.mono hsub le_rfl)) fun z hz ↦ huN z (hsub hz)
  exact ⟨parabolicHolderBound_of_scaled hC.le hN hR (fun y hy ↦ (h2 y (hsub' hy)).2.1)
      fun y hy z hz ↦ (h3 y (hsub' hy) z (hsub' hz)).1,
    parabolicHolderBound_of_scaled hC.le hN hR (fun y hy ↦ (h2 y (hsub' hy)).2.2)
      fun y hy z hz ↦ (h3 y (hsub' hy) z (hsub' hz)).2⟩

/-- The lower bound of a continuous matrix is stable. -/
theorem eventually_lower_bound_parabolicBall {z₀ : ℝ × 𝔼 d} (hU : IsOpen U)
    (hA : ContinuousOn A U) (hz₀ : z₀ ∈ U) {lam : ℝ} (hlam : 0 < lam)
    (h : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z₀ ξ) ξ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ parabolicBall z₀ r, ∀ ξ,
      lam / 2 * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ := by
  obtain ⟨V, hV, hVo, hzV⟩ := _root_.mem_nhds_iff.1
    ((hA.continuousAt (hU.mem_nhds hz₀)).preimage_mem_nhds (ball_mem_nhds _ (half_pos hlam)))
  filter_upwards [eventually_parabolicBall_subset hVo hzV] with r hr z hz ξ
  have h2 : ‖A z - A z₀‖ ≤ lam / 2 := (mem_ball_iff_norm.1 (hV (hr.2.2 hz))).le
  have h3 : |inner ℝ ((A z - A z₀) ξ) ξ| ≤ lam / 2 * ‖ξ‖ * ‖ξ‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((A z - A z₀).le_of_opNorm_le h2 ξ) (norm_nonneg ξ))
  rw [sub_apply, inner_sub_left] at h3
  linarith [h ξ, (abs_le.1 h3).1]

/-- **Interior `C^{2+α,1+α/2}` regularity.** A classical solution of an equation with locally Hölder
coefficients and data is in the parabolic Hölder class of the order `2 + α`. -/
theorem IsClassicalSolution.parabolicHolderOn_two (h : IsClassicalSolution U A b c f u)
    (hU : IsOpen U) (hα : 0 < α) (hα1 : α < 1)
    (hell : ∀ z ∈ U, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hA : LocParabolicHolderOn α A U) (hb : LocParabolicHolderOn α b U)
    (hc : LocParabolicHolderOn α c U) (hf : LocParabolicHolderOn α f U) :
    ParabolicHolderOn α 2 u U := by
  have hu := h.isC21On
  have hu0 : LocParabolicHolderOn α u U := hu.locParabolicHolderOn hU hα1.le
  have h1 : ∀ z₀ ∈ U, ∃ V, IsOpen V ∧ z₀ ∈ V ∧ ∃ M,
      ParabolicHolderBound α M (spaceFDeriv (spaceFDeriv u)) V ∧
        ParabolicHolderBound α M (Parabolic.timeDeriv u) V := fun z₀ hz₀ ↦ by
    obtain ⟨lam, hlam, hlow⟩ := hell z₀ hz₀
    obtain ⟨R, ⟨hR, hR1, hRU⟩, hlow, ⟨M₁, hA⟩, ⟨M₂, hb⟩, ⟨M₃, hc⟩, ⟨M₄, hf⟩, ⟨M₅, hu⟩⟩ :=
      ((eventually_parabolicBall_subset hU hz₀).and
        ((eventually_lower_bound_parabolicBall hU (hA.continuousOn hα) hz₀ hlam hlow).and
        ((hA.eventually_bound hα hz₀).and ((hb.eventually_bound hα hz₀).and
        ((hc.eventually_bound hα hz₀).and ((hf.eventually_bound hα hz₀).and
          (hu0.eventually_bound hα hz₀))))))).exists
    set M := max M₁ (max M₂ M₃)
    obtain ⟨C, _, hC⟩ := exists_holderBound_of_isClassicalSolution hα hα1 (half_pos hlam) hR hR1
      hlow (hA.mono subset_rfl (le_max_left _ _ : M₁ ≤ M))
      (hb.mono subset_rfl ((le_max_left _ _).trans (le_max_right _ _) : M₂ ≤ M))
      (hc.mono subset_rfl ((le_max_right _ _).trans (le_max_right _ _) : M₃ ≤ M))
    exact ⟨_, isOpen_parabolicBall z₀ (R / 4), mem_parabolicBall_self z₀ (by positivity), _,
      hC f u (max M₄ M₅) (h.mono hRU) (hf.mono subset_rfl (le_max_left _ _))
        fun z hz ↦ (hu.norm_le z hz).trans (le_max_right _ _)⟩
  have h2 : LocParabolicHolderOn α (spaceFDeriv (spaceFDeriv u)) U :=
    locParabolicHolderOn_of_bound fun z hz ↦
      (h1 z hz).imp fun _ hV ↦ ⟨hV.1, hV.2.1, hV.2.2.imp fun _ hM ↦ hM.1⟩
  have h3 : LocParabolicHolderOn α (Parabolic.timeDeriv u) U :=
    locParabolicHolderOn_of_bound fun z hz ↦
      (h1 z hz).imp fun _ hV ↦ ⟨hV.1, hV.2.1, hV.2.2.imp fun _ hM ↦ hM.2⟩
  have h4 : ∀ a a' : 𝔼 d, ∀ z ∈ U, spaceFDeriv (fun z ↦ spaceFDeriv u z a) z a' =
      spaceFDeriv (spaceFDeriv u) z a' a := fun a a' z hz ↦ by
    have h5 := ((hu.differentiableAt_spaceFDeriv z hz).hasFDerivAt.clm_apply
      (hasFDerivAt_const a z.2)).fderiv
    exact (congrArg (fun L : (𝔼 d) →L[ℝ] ℝ ↦ L a') h5).trans (by simp [spaceFDeriv])
  refine ⟨hu0, hu.differentiableAt_space, hu.differentiableAt_time, fun a ↦ ⟨?_, fun z hz ↦ ?_,
    fun a' ↦ ?_⟩, h3⟩
  · exact LocHolderOn.clm_comp (X := ParabolicSpace (𝔼 d)) (ContinuousLinearMap.apply ℝ ℝ a)
      (hu.locParabolicHolderOn_spaceFDeriv hU hα1.le)
  · exact (hu.differentiableAt_spaceFDeriv z hz).clm_apply (differentiableAt_const a)
  · have h6 := LocHolderOn.clm_comp (X := ParabolicSpace (𝔼 d))
      ((ContinuousLinearMap.apply ℝ ℝ a).comp (ContinuousLinearMap.apply ℝ ((𝔼 d) →L[ℝ] ℝ) a')) h2
    exact LocHolderOn.congr (X := ParabolicSpace (𝔼 d)) h6 hU (h4 a a')

/-! ### Difference quotients -/

section Quotient

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {w : ℝ × E → F} {t : ℝ} {a : E} {z : ℝ × E}

/-- Steps of difference quotients in space for concentric balls. -/
theorem exists_space_steps {R : ℝ} (hR : 0 < R) (z₀ : ℝ × E) (v : E) :
    ∃ a : ℕ → ℝ, (∀ n, a n ≠ 0) ∧ Tendsto a atTop (𝓝 0) ∧ ∀ n, ∀ z ∈ parabolicBall z₀ (R / 2),
      ∀ t ∈ Icc (0 : ℝ) 1, (z.1, z.2 + t • a n • v) ∈ parabolicBall z₀ R := by
  obtain ⟨a, ha0, ha⟩ := exists_seq_forall_of_frequently
    (((eventually_segment_subset_ball hR z₀.2 v).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).frequently
  exact ⟨a, fun n ↦ (ha n).2, ha0.mono_right nhdsWithin_le_nhds, fun n z hz t ht ↦
    ⟨(parabolicBall_subset z₀ (half_pos hR).le (half_le_self hR.le) hz).1,
      (ha n).1 z.2 hz.2 t ht⟩⟩

/-- Difference quotients in space are differentiable in space. -/
theorem differentiableAt_spaceDiffQuot
    (h1 : DifferentiableAt ℝ (fun y ↦ w (z.1, y)) (z.2 + t • a))
    (h2 : DifferentiableAt ℝ (fun y ↦ w (z.1, y)) z.2) :
    DifferentiableAt ℝ (fun y ↦ spaceDiffQuot t a w (z.1, y)) z.2 :=
  (((hasFDerivAt_comp_add_right (t • a)).2 h1.hasFDerivAt).differentiableAt.sub h2).const_smul t⁻¹

/-- The spatial differential of a difference quotient in space. -/
theorem spaceFDeriv_spaceDiffQuot
    (h1 : DifferentiableAt ℝ (fun y ↦ w (z.1, y)) (z.2 + t • a))
    (h2 : DifferentiableAt ℝ (fun y ↦ w (z.1, y)) z.2) :
    spaceFDeriv (spaceDiffQuot t a w) z = spaceDiffQuot t a (spaceFDeriv w) z :=
  fderiv_diffQuot h1 h2

/-- The time derivative of a difference quotient in space. -/
theorem hasDerivAt_spaceDiffQuot
    (h1 : DifferentiableAt ℝ (fun s ↦ w (s, z.2 + t • a)) z.1)
    (h2 : DifferentiableAt ℝ (fun s ↦ w (s, z.2)) z.1) :
    HasDerivAt (fun s ↦ spaceDiffQuot t a w (s, z.2)) (spaceDiffQuot t a (timeDeriv w) z) z.1 :=
  (h1.hasDerivAt.sub h2.hasDerivAt).const_smul t⁻¹

/-- Continuity of difference quotients in space. -/
theorem continuousOn_spaceDiffQuot {S T : Set (ℝ × E)} (hw : ContinuousOn w S) (hTS : T ⊆ S)
    (hT : ∀ z ∈ T, (z.1, z.2 + t • a) ∈ S) : ContinuousOn (spaceDiffQuot t a w) T :=
  ((hw.comp (f := fun z : ℝ × E ↦ (z.1, z.2 + t • a)) (by fun_prop) hT).sub
    (hw.mono hTS)).const_smul t⁻¹

/-- The difference quotients in space of a function of class `C^{2,1}` are of class `C^{2,1}`. -/
theorem IsC21On.spaceDiffQuot {S T : Set (ℝ × E)} (hw : IsC21On w S) (hT : IsOpen T) (hTS : T ⊆ S)
    (hTa : ∀ z ∈ T, (z.1, z.2 + t • a) ∈ S) :
    IsC21On (spaceDiffQuot t a w) T ∧
      EqOn (timeDeriv (Parabolic.spaceDiffQuot t a w))
        (Parabolic.spaceDiffQuot t a (timeDeriv w)) T ∧
      EqOn (spaceFDeriv (Parabolic.spaceDiffQuot t a w))
        (Parabolic.spaceDiffQuot t a (spaceFDeriv w)) T ∧
      EqOn (spaceFDeriv (spaceFDeriv (Parabolic.spaceDiffQuot t a w)))
        (Parabolic.spaceDiffQuot t a (spaceFDeriv (spaceFDeriv w))) T := by
  have h1 : ∀ z ∈ T, HasDerivAt (fun s ↦ Parabolic.spaceDiffQuot t a w (s, z.2))
      (Parabolic.spaceDiffQuot t a (timeDeriv w) z) z.1 := fun z hz ↦
    hasDerivAt_spaceDiffQuot (hw.differentiableAt_time _ (hTa z hz))
      (hw.differentiableAt_time z (hTS hz))
  have h2 : EqOn (spaceFDeriv (Parabolic.spaceDiffQuot t a w))
      (Parabolic.spaceDiffQuot t a (spaceFDeriv w)) T := fun z hz ↦
    spaceFDeriv_spaceDiffQuot (hw.differentiableAt_space _ (hTa z hz))
      (hw.differentiableAt_space z (hTS hz))
  have h3 : EqOn (spaceFDeriv (spaceFDeriv (Parabolic.spaceDiffQuot t a w)))
      (Parabolic.spaceDiffQuot t a (spaceFDeriv (spaceFDeriv w))) T := fun z hz ↦
    (spaceFDeriv_congr hT h2 hz).trans (spaceFDeriv_spaceDiffQuot
      (hw.differentiableAt_spaceFDeriv _ (hTa z hz))
      (hw.differentiableAt_spaceFDeriv z (hTS hz)))
  refine ⟨⟨fun z hz ↦ (h1 z hz).differentiableAt, fun z hz ↦ ?_, fun z hz ↦ ?_,
    continuousOn_spaceDiffQuot hw.continuousOn hTS hTa,
    (continuousOn_spaceDiffQuot hw.continuousOn_timeDeriv hTS hTa).congr fun z hz ↦ (h1 z hz).deriv,
    (continuousOn_spaceDiffQuot hw.continuousOn_spaceFDeriv hTS hTa).congr h2,
    (continuousOn_spaceDiffQuot hw.continuousOn_spaceFDeriv_two hTS hTa).congr h3⟩,
    fun z hz ↦ (h1 z hz).deriv, h2, h3⟩
  · exact differentiableAt_spaceDiffQuot (hw.differentiableAt_space _ (hTa z hz))
      (hw.differentiableAt_space z (hTS hz))
  · have h4 : (fun y ↦ spaceFDeriv (Parabolic.spaceDiffQuot t a w) (z.1, y)) =ᶠ[𝓝 z.2]
        fun y ↦ Parabolic.spaceDiffQuot t a (spaceFDeriv w) (z.1, y) :=
      eventuallyEq_slice_space hT h2 hz
    have h5 : DifferentiableAt ℝ (fun y ↦ Parabolic.spaceDiffQuot t a (spaceFDeriv w) (z.1, y))
        z.2 := differentiableAt_spaceDiffQuot (F := E →L[ℝ] F) (w := spaceFDeriv w)
      (hw.differentiableAt_spaceFDeriv _ (hTa z hz)) (hw.differentiableAt_spaceFDeriv z (hTS hz))
    exact h4.differentiableAt_iff.2 h5

end Quotient

/-- **The equation for the difference quotients in space.** -/
theorem IsClassicalSolution.spaceDiffQuot (h : IsClassicalSolution U A b c f u) (hV : IsOpen V)
    (hVU : V ⊆ U) {t : ℝ} {a : 𝔼 d} (hVa : ∀ z ∈ V, (z.1, z.2 + t • a) ∈ U) :
    IsClassicalSolution V A b c (fun z ↦ spaceDiffQuot t a f z +
      (hessianTrace (spaceDiffQuot t a A z) (spaceFDeriv (spaceFDeriv u) (z.1, z.2 + t • a)) +
        spaceFDeriv u (z.1, z.2 + t • a) (spaceDiffQuot t a b z) +
          spaceDiffQuot t a c z * u (z.1, z.2 + t • a)))
      (spaceDiffQuot t a u) := by
  obtain ⟨h0, h1, h2, h3⟩ := h.isC21On.spaceDiffQuot hV hVU hVa
  refine ⟨h0, fun z hz ↦ ?_⟩
  have e1 := h.equation z (hVU hz)
  have e2 := h.equation _ (hVa z hz)
  rw [h1 hz, h2 hz, h3 hz]
  simp only [Parabolic.spaceDiffQuot, diffQuot, hessianTrace, smul_apply, sub_apply, map_smul,
    map_sub, smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib] at e1 e2 ⊢
  rw [e1, e2]
  ring

/-- The data of the equation for the directional derivative `∂ₐu` in space. -/
def derivData (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d) (c f u : ℝ × (𝔼 d) → ℝ)
    (a : 𝔼 d) (z : ℝ × 𝔼 d) : ℝ :=
  spaceFDeriv f z a + (hessianTrace (spaceFDeriv A z a) (spaceFDeriv (spaceFDeriv u) z) +
    spaceFDeriv u z (spaceFDeriv b z a) + spaceFDeriv c z a * u z)

/-- The data of the difference quotients are bounded in `C^α`, uniformly in the steps for which the
segments from the points of `T` are in `S`. -/
theorem exists_holderBound_spaceDiffQuot_data_of_segment {S T : Set (ℝ × 𝔼 d)} {a : 𝔼 d}
    (hdA : ∀ z ∈ S, DifferentiableAt ℝ (fun y ↦ A (z.1, y)) z.2)
    (hdb : ∀ z ∈ S, DifferentiableAt ℝ (fun y ↦ b (z.1, y)) z.2)
    (hdc : ∀ z ∈ S, DifferentiableAt ℝ (fun y ↦ c (z.1, y)) z.2)
    (hdf : ∀ z ∈ S, DifferentiableAt ℝ (fun y ↦ f (z.1, y)) z.2)
    {M₁ M₂ M₃ M₄ M₅ M₆ M₇ : ℝ} (hA : ParabolicHolderBound α M₁ (spaceFDeriv A) S)
    (hb : ParabolicHolderBound α M₂ (spaceFDeriv b) S)
    (hc : ParabolicHolderBound α M₃ (spaceFDeriv c) S)
    (hf : ParabolicHolderBound α M₄ (spaceFDeriv f) S) (hu : ParabolicHolderBound α M₅ u S)
    (hu1 : ParabolicHolderBound α M₆ (spaceFDeriv u) S)
    (hu2 : ParabolicHolderBound α M₇ (spaceFDeriv (spaceFDeriv u)) S) :
    ∃ N, ∀ t : ℝ, t ≠ 0 → (∀ z ∈ T, ∀ s ∈ Icc (0 : ℝ) 1, (z.1, z.2 + s • t • a) ∈ S) →
      ParabolicHolderBound α N (fun z ↦ spaceDiffQuot t a f z +
        (hessianTrace (spaceDiffQuot t a A z) (spaceFDeriv (spaceFDeriv u) (z.1, z.2 + t • a)) +
          spaceFDeriv u (z.1, z.2 + t • a) (spaceDiffQuot t a b z) +
            spaceDiffQuot t a c z * u (z.1, z.2 + t • a))) T := by
  refine ⟨M₄ * ‖a‖ + (2 * (d * (M₁ * ‖a‖ * M₇)) +
    2 * (‖ContinuousLinearMap.id ℝ ((𝔼 d) →L[ℝ] ℝ)‖ * M₆ * (M₂ * ‖a‖)) +
    2 * (‖ContinuousLinearMap.mul ℝ ℝ‖ * (M₃ * ‖a‖) * M₅)), fun t ht h2 ↦ ?_⟩
  have h1 : ∀ z ∈ T, (z.1, z.2 + t • a) ∈ S := fun z hz ↦ by simpa using h2 z hz 1 (by simp)
  have e1 := ParabolicHolderBound.spaceDiffQuot ht hdf hf h2
  have e2 := HolderBound.hessianTrace (X := ParabolicSpace (𝔼 d))
    (ParabolicHolderBound.spaceDiffQuot ht hdA hA h2) (hu2.comp_add_space _ h1)
  have e3 := HolderBound.bilin (X := ParabolicSpace (𝔼 d))
    (ContinuousLinearMap.id ℝ ((𝔼 d) →L[ℝ] ℝ)) (hu1.comp_add_space _ h1)
      (ParabolicHolderBound.spaceDiffQuot ht hdb hb h2)
  have e4 := HolderBound.bilin (X := ParabolicSpace (𝔼 d)) (ContinuousLinearMap.mul ℝ ℝ)
    (ParabolicHolderBound.spaceDiffQuot ht hdc hc h2) (hu.comp_add_space _ h1)
  exact e1.add ((e2.add e3).add e4)

/-- The data of the difference quotients are bounded in `C^α`, uniformly in the step. -/
theorem exists_holderBound_spaceDiffQuot_data {S T : Set (ℝ × 𝔼 d)} {δ : ℝ} {a : 𝔼 d}
    (hTS : ∀ z ∈ T, ∀ w : 𝔼 d, ‖w‖ ≤ δ * ‖a‖ → (z.1, z.2 + w) ∈ S)
    (hdA : ∀ z ∈ S, DifferentiableAt ℝ (fun y ↦ A (z.1, y)) z.2)
    (hdb : ∀ z ∈ S, DifferentiableAt ℝ (fun y ↦ b (z.1, y)) z.2)
    (hdc : ∀ z ∈ S, DifferentiableAt ℝ (fun y ↦ c (z.1, y)) z.2)
    (hdf : ∀ z ∈ S, DifferentiableAt ℝ (fun y ↦ f (z.1, y)) z.2)
    {M₁ M₂ M₃ M₄ M₅ M₆ M₇ : ℝ} (hA : ParabolicHolderBound α M₁ (spaceFDeriv A) S)
    (hb : ParabolicHolderBound α M₂ (spaceFDeriv b) S)
    (hc : ParabolicHolderBound α M₃ (spaceFDeriv c) S)
    (hf : ParabolicHolderBound α M₄ (spaceFDeriv f) S) (hu : ParabolicHolderBound α M₅ u S)
    (hu1 : ParabolicHolderBound α M₆ (spaceFDeriv u) S)
    (hu2 : ParabolicHolderBound α M₇ (spaceFDeriv (spaceFDeriv u)) S) :
    ∃ N, ∀ t : ℝ, t ≠ 0 → |t| ≤ δ → ParabolicHolderBound α N (fun z ↦ spaceDiffQuot t a f z +
      (hessianTrace (spaceDiffQuot t a A z) (spaceFDeriv (spaceFDeriv u) (z.1, z.2 + t • a)) +
        spaceFDeriv u (z.1, z.2 + t • a) (spaceDiffQuot t a b z) +
          spaceDiffQuot t a c z * u (z.1, z.2 + t • a))) T := by
  obtain ⟨N, hN⟩ := exists_holderBound_spaceDiffQuot_data_of_segment (T := T) (a := a) hdA hdb hdc
    hdf hA hb hc hf hu hu1 hu2
  refine ⟨N, fun t ht htδ ↦ hN t ht fun z hz s hs ↦ hTS z hz _ ?_⟩
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (by positivity) hs.2).trans (by gcongr)

end EllipticRegularity.Parabolic
