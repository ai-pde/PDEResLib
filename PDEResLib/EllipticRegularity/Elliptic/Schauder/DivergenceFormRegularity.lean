import PDEResLib.EllipticRegularity.Elliptic.Schauder.FirstOrder
import PDEResLib.EllipticRegularity.Elliptic.Schauder.HigherRegularity
import PDEResLib.EllipticRegularity.Elliptic.Schauder.WeakDivergence
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.Gluing

/-!
# Higher interior regularity in divergence form

Weak solutions of `−∇·(A ∇u) + b·∇u = f − ∇·F` are as smooth as the coefficients and the data
permit. They have a representative in `C^{1,α}_loc` if `A` and `F` are in `C^α_loc` and `b` and `f`
are continuous, and this representative is in `C^{k+2,α}_loc` if `A` and `F` are in `C^{k+1,α}_loc`
and `b` and `f` are in `C^{k,α}_loc`. For `k = 0` the difference quotients of the representative
solve equations in divergence form with data bounded in `C^α`. As soon as the solution is `C²`, it
is a classical solution of an equation in non-divergence form, whose theory gives the rest.

## Main definitions

* `matrixDiv A`: the divergence of a matrix, a vector field with `∇·(A ∇v) = tr(A D²v) +
  matrixDiv A · ∇v`.

## Main results

* `IsWeakNegDiv.contDiffHolderOn_two`: `C^{2,α}_loc` regularity in divergence form.
* `IsWeakNegDiv.isClassicalSolution`: the equation in non-divergence form.
* `IsWeakSolution.exists_contDiffHolderOn_one`: weak solutions are in `C^{1,α}_loc`.
* `IsWeakSolution.exists_contDiffHolderOn_add_two`: weak solutions are in `C^{k+2,α}_loc`.
* `IsWeakSolution.exists_contDiffOn_infty`: for smooth coefficients and data, weak solutions are
  smooth.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Sections 8.3 and 8.11.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Edizioni della Normale, 2012, Chapter 5.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal NNReal Topology ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {Ω : Opens (𝔼 d)} {α : ℝ} {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b F : (𝔼 d) → 𝔼 d}
  {f g u : (𝔼 d) → ℝ} {k : ℕ}

/-! ### The uniform estimate -/

/-- The quadratic mean of a function bounded by `N` is at most `N`. -/
theorem sqrt_average_sq_le {x₀ : 𝔼 d} {R N : ℝ} (hN : 0 ≤ N) (h : ∀ x ∈ ball x₀ R, |u x| ≤ N) :
    √(⨍ y in ball x₀ R, u y ^ 2) ≤ N := by
  refine Real.sqrt_le_iff.2 ⟨hN, ?_⟩
  have h1 : ‖∫ y in ball x₀ R, u y ^ 2‖ ≤ N ^ 2 * volume.real (ball x₀ R) :=
    norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun x hx ↦ by
      rw [norm_pow, Real.norm_eq_abs]
      gcongr
      exact h x hx
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div]
  exact div_le_of_le_mul₀ measureReal_nonneg (by positivity) ((Real.le_norm_self _).trans h1)

/-- A `C¹` function on a ball which is bounded together with its differential is in `H¹`. -/
theorem memWkp_ball_of_bound {x₀ : 𝔼 d} {R N N' : ℝ} (hu : ContDiffOn ℝ 1 u (ball x₀ R))
    (h0 : ∀ x ∈ ball x₀ R, |u x| ≤ N) (h1 : ∀ x ∈ ball x₀ R, ‖fderiv ℝ u x‖ ≤ N') :
    MemWkp volume ⟨ball x₀ R, isOpen_ball⟩ 2 1 u := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) := ⟨by simp [measure_ball_lt_top]⟩
  refine memWkp_of_contDiffOn hu fun j hj ↦ MemLp.of_bound
    ((ContinuousOn.continuousOn_iteratedFDeriv hu isOpen_ball
      (by exact_mod_cast hj)).aestronglyMeasurable measurableSet_ball) (max N N') ?_
  refine (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun x hx ↦ ?_)
  interval_cases j
  · rw [norm_iteratedFDeriv_zero]
    exact (h0 x hx).trans (le_max_left _ _)
  · rw [norm_iteratedFDeriv_one]
    exact (h1 x hx).trans (le_max_right _ _)

/-- An exponent of integrability which is large enough for a given Hölder exponent. -/
theorem exists_exponent_le (d : ℕ+) (hα1 : α < 1) :
    ∃ q : ℝ≥0, 1 < q ∧ α ≤ 1 - (d : ℝ) / q := by
  have h1 : 0 < 1 - α := by linarith
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  have h3 : ((d / (1 - α) + 1 : ℝ).toNNReal : ℝ) = d / (1 - α) + 1 :=
    Real.coe_toNNReal _ (by positivity)
  refine ⟨(d / (1 - α) + 1 : ℝ).toNNReal, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, h3, NNReal.coe_one]
    linarith [div_pos hd h1]
  · rw [h3]
    have h2 : (d : ℝ) / (d / (1 - α) + 1) ≤ 1 - α := by
      rw [div_le_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ h1.ne']
      linarith
    linarith

/-- **The interior estimate in the form used for difference quotients.** With fixed coefficients on
a ball, the `C^α` norm of the differential on the ball of half the radius is bounded by the sup norm
of the solution and the `C^α` norm of the field `H` on the right side. -/
theorem exists_fderiv_holderBound {x₀ : 𝔼 d} {lam M R : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hR : 0 < R) (hR1 : R ≤ 1)
    (hlow : ∀ x ∈ ball x₀ R, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hA : HolderBound α M A (ball x₀ R)) :
    ∃ C, 0 ≤ C ∧ ∀ (H : (𝔼 d) → 𝔼 d) (w : (𝔼 d) → ℝ) (N N' : ℝ),
      IsWeakNegDiv ⟨ball x₀ R, isOpen_ball⟩ (fun x ↦ A x (dualVector _ (fderiv ℝ w x)) - H x) 0 →
      ContDiffOn ℝ 1 w (ball x₀ R) → HolderBound α N H (ball x₀ R) →
      (∀ x ∈ ball x₀ R, |w x| ≤ N) → (∀ x ∈ ball x₀ R, ‖fderiv ℝ w x‖ ≤ N') →
      HolderBound α (C * N) (fderiv ℝ w) (ball x₀ (R / 2)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, le_rfl, fun H w N N' _ _ _ _ _ ↦ ?_⟩
    have h1 : ∀ x, fderiv ℝ w x = 0 := fun x ↦ Subsingleton.elim _ _
    exact ⟨by simp, fun x _ ↦ by simp [h1], fun x _ y _ ↦ by simp [h1]⟩
  obtain ⟨d, rfl⟩ : ∃ d' : ℕ+, (d' : ℕ) = d := ⟨⟨d, hd⟩, rfl⟩
  lift α to ℝ≥0 using hα.le
  obtain ⟨q, hq, hαq⟩ := exists_exponent_le d hα1
  obtain ⟨C, hC, h⟩ := exists_contDiffOn_of_isWeakSolution_of_holder d
    (by exact_mod_cast hα) (by exact_mod_cast hα1) hq hαq hlam M (M * R ^ (α : ℝ))
  refine ⟨2 * C / R * (1 + (1 / R) ^ (α : ℝ)), by positivity, fun H w N N' hw hw1 hH hwN hwN' ↦ ?_⟩
  have hM := hA.nonneg
  have hN := hH.nonneg
  have hAc : ContinuousOn A (ball x₀ R) := hA.holderOnWith.continuousOn (by exact_mod_cast hα)
  have hHc : ContinuousOn H (ball x₀ R) := hH.holderOnWith.continuousOn (by exact_mod_cast hα)
  have hsol := isWeakSolution_of_isWeakNegDiv (Ω := ⟨ball x₀ R, isOpen_ball⟩) hw1
    (memWkp_ball_of_bound hw1 hwN hwN') hAc hHc hw
  have hell : IsEllipticCoeff ⟨ball x₀ R, isOpen_ball⟩ lam M A :=
    ⟨hlam, hAc.aestronglyMeasurable measurableSet_ball,
      (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ hlow),
      (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ hA.norm_le)⟩
  obtain ⟨v, hwv, hv, h1, h2⟩ := h x₀ R A 0 H 0 w M.toNNReal N.toNNReal 0 hR hsol hell
    hA.holderOnWith (by rw [Real.coe_toNNReal _ hM]) aestronglyMeasurable_zero
    (ae_of_all _ fun x ↦ by simp) le_rfl
    (by simpa using mul_nonneg hM (by positivity)) MemLp.zero hH.holderOnWith
  have hs : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (half_le_self hR.le)
  -- the representative is the function itself
  have heq : EqOn v w (ball x₀ (R / 2)) := Measure.eqOn_open_of_ae_eq (μ := volume) hwv.symm
    isOpen_ball hv.continuousOn (hw1.continuousOn.mono hs)
  have hD : ∀ x ∈ ball x₀ (R / 2), fderiv ℝ v x = fderiv ℝ w x := fun x hx ↦
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)).fderiv_eq
  have hdata : √(⨍ y in ball x₀ R, w y ^ 2) + holderDataNorm α N.toNNReal 0 q x₀ R ≤
      2 * N := by
    have h3 : R ^ (1 + (α : ℝ)) ≤ 1 := Real.rpow_le_one hR.le hR1 (by positivity)
    have h4 : holderDataNorm α N.toNNReal 0 q x₀ R ≤ N := by
      simp only [holderDataNorm, Real.coe_toNNReal _ hN, eLpNorm_zero, ENNReal.toReal_zero,
        mul_zero, add_zero]
      exact mul_le_of_le_one_right hN h3
    linarith [sqrt_average_sq_le hN hwN]
  have hK : 2 * C / R * N ≤ 2 * C / R * (1 + (1 / R) ^ (α : ℝ)) * N := by
    gcongr
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  refine ⟨by positivity, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · refine le_trans ?_ hK
    have h3 := (h1 x hx).trans (mul_le_mul_of_nonneg_left hdata hC.le)
    rw [hD x hx] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ hR]
    linarith
  · have h3 := (h2 x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdata hC.le) (by positivity))
    rw [hD x hx, hD y hy, div_eq_mul_one_div (dist x y),
      Real.mul_rpow dist_nonneg (by positivity)] at h3
    have h4 : ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤
        2 * C / R * (1 / R) ^ (α : ℝ) * N * dist x y ^ (α : ℝ) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hR]
      linarith
    refine h4.trans ?_
    gcongr
    linarith

/-! ### Differentiation of the equation -/

/-- The equation in divergence form for the difference quotients. -/
theorem IsWeakNegDiv.diffQuot_flux {T : Opens (𝔼 d)}
    (h : IsWeakNegDiv Ω (fun x ↦ A x (dualVector _ (fderiv ℝ u x)) - F x) g)
    (hu : ContDiffOn ℝ 1 u Ω) (hA : ContinuousOn A Ω) (hF : ContinuousOn F Ω)
    (hg : ContinuousOn g Ω) {t : ℝ} {v : 𝔼 d} (ht : t ≠ 0)
    (hT : ∀ x ∈ T, ∀ s ∈ Icc (0 : ℝ) 1, x + s • t • v ∈ Ω) :
    IsWeakNegDiv T (fun x ↦ A x (dualVector _ (fderiv ℝ (PDEResLib.diffQuot t v u) x)) -
      (PDEResLib.diffQuot t v F x - PDEResLib.diffQuot t v A x
        (dualVector _ (fderiv ℝ u (x + t • v))) - segmentAverage (t • v) g x • v)) 0 := by
  have hP : ContinuousOn (fun x ↦ A x (dualVector _ (fderiv ℝ u x)) - F x) Ω :=
    (hA.clm_apply ((dualVector _).continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl))).sub hF
  intro φ
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_)) (h.diffQuot hP hg ht hT φ)
  by_cases hx : x ∈ T
  · have hd : ∀ y ∈ Ω, DifferentiableAt ℝ u y := fun y hy ↦
      (hu.contDiffAt (Ω.isOpen.mem_nhds hy)).differentiableAt one_ne_zero
    have h0 : x ∈ Ω := by simpa using hT x hx 0 (by simp)
    have h1 : x + t • v ∈ Ω := by simpa using hT x hx 1 (by simp)
    simp only [fderiv_diffQuot (hd _ h1) (hd _ h0)]
    congr 1
    have h2 : PDEResLib.diffQuot t v A x (dualVector _ (fderiv ℝ u (x + t • v))) =
        t⁻¹ • (A (x + t • v) (dualVector _ (fderiv ℝ u (x + t • v))) -
          A x (dualVector _ (fderiv ℝ u (x + t • v)))) := rfl
    rw [h2]
    simp only [PDEResLib.diffQuot, map_smul, map_sub, smul_sub]
    abel
  · have h1 : x ∉ tsupport φ := fun h ↦ hx (φ.tsupport_subset h)
    simp [fderiv_eq_zero_of_notMem_tsupport h1]

/-- The directional derivatives of a `C^{1,α}_loc` solution of an equation in divergence form are in
`C^{1,α}` near every point, if the coefficients and the field `F` are in `C^{1,α}_loc` and `g` is in
`C^α_loc`. -/
theorem IsWeakNegDiv.exists_fderiv_apply
    (h : IsWeakNegDiv Ω (fun x ↦ A x (dualVector _ (fderiv ℝ u x)) - F x) g)
    (hα : 0 < α) (hα1 : α < 1)
    (hell : ∀ x ∈ Ω, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hu : ContDiffHolderOn 1 α u Ω) (hA : ContDiffHolderOn 1 α A Ω)
    (hF : ContDiffHolderOn 1 α F Ω) (hg : LocHolderOn α g Ω) (v : 𝔼 d) {x₀ : 𝔼 d} (hx₀ : x₀ ∈ Ω) :
    ∃ V, IsOpen V ∧ x₀ ∈ V ∧ ContDiffHolderOn 1 α (fun x ↦ fderiv ℝ u x v) V := by
  have hU := Ω.isOpen
  obtain ⟨lam, hlam, hlow⟩ := hell x₀ hx₀
  have hA' := (contDiffHolderOn_one_iff hU hα).1 hA
  have hF' := (contDiffHolderOn_one_iff hU hα).1 hF
  have hu' := (contDiffHolderOn_one_iff hU hα).1 hu
  have hA0 := hA'.1.locHolderOn hU hα1.le
  have hgc : ContinuousOn g Ω := fun x hx ↦ (hg.continuousAt hα hx).continuousWithinAt
  obtain ⟨R, ⟨hR, hR1, hRU⟩, hlow, ⟨M, hA0⟩, ⟨N₁, hA1⟩, ⟨N₂, hF1⟩, ⟨N₃, hu1⟩, ⟨N₄, hG⟩,
      ⟨N₅, hg1⟩⟩ :=
    ((eventually_ball_subset hU hx₀).and
      ((eventually_lower_bound (hA0.continuousAt hα hx₀) hlam hlow).and
      ((hA0.eventually_holderBound hα hx₀).and ((hA'.2.eventually_holderBound hα hx₀).and
      ((hF'.2.eventually_holderBound hα hx₀).and ((hu'.2.eventually_holderBound hα hx₀).and
      (((hu'.2.clm_comp (dualVector _)).eventually_holderBound hα hx₀).and
        (hg.eventually_holderBound hα hx₀)))))))).exists
  have hdiff : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : (𝔼 d) → G},
      ContDiffOn ℝ 1 k Ω → ∀ x ∈ ball x₀ R, DifferentiableAt ℝ k x := fun hk x hx ↦
    (hk.contDiffAt (hU.mem_nhds (hRU hx))).differentiableAt one_ne_zero
  have hTR : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (half_le_self hR.le)
  -- the steps of the difference quotients
  set δ := R / (2 * (‖v‖ + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδv : δ * ‖v‖ ≤ R / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg v]
  set a : ℕ → ℝ := fun n ↦ δ * (1 / ((n : ℝ) + 1)) with ha
  have ha1 : ∀ n, a n ≠ 0 := fun n ↦ by positivity
  have haδ : ∀ n, |a n| ≤ δ := fun n ↦ by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right hδ0.le (div_le_one_of_le₀ (by simp) (by positivity))
  have ha0 : Tendsto a atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  have hseg : ∀ n, ∀ x ∈ ball x₀ (R / 2), ∀ t ∈ Icc (0 : ℝ) 1, x + t • a n • v ∈ ball x₀ R := by
    intro n x hx t ht
    have h1 : ‖t • a n • v‖ ≤ δ * ‖v‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * (|a n| * ‖v‖) ≤ 1 * (δ * ‖v‖) := by
            gcongr
            exacts [ht.2, haδ n]
        _ = _ := one_mul _
    rw [mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x + t • a n • v - x₀‖ = ‖(x - x₀) + t • a n • v‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖t • a n • v‖ := norm_add_le _ _
      _ < R := by linarith
  have hend : ∀ n, ∀ x ∈ ball x₀ (R / 2), x + a n • v ∈ ball x₀ R := fun n x hx ↦ by
    simpa using hseg n x hx 1 (by simp)
  -- the uniform estimate
  set K : ℝ := N₂ * ‖v‖ + 2 * (‖ContinuousLinearMap.id ℝ ((𝔼 d) →L[ℝ] 𝔼 d)‖ * (N₁ * ‖v‖) * N₄) +
    ‖ContinuousLinearMap.toSpanSingleton ℝ v‖ * N₅
  have hH : ∀ n, HolderBound α K (fun x ↦ PDEResLib.diffQuot (a n) v F x -
      PDEResLib.diffQuot (a n) v A x (dualVector _ (fderiv ℝ u (x + a n • v))) -
        segmentAverage (a n • v) g x • v) (ball x₀ (R / 2)) := fun n ↦
    ((hF1.diffQuot (ha1 n) (hdiff hF'.1) (hseg n)).sub
      (HolderBound.bilin (ContinuousLinearMap.id ℝ ((𝔼 d) →L[ℝ] 𝔼 d))
        (hA1.diffQuot (ha1 n) (hdiff hA'.1) (hseg n)) (hG.comp_add _ (hend n)))).sub
      ((hg1.segmentAverage (hgc.mono hRU) (hseg n)).clm_comp
        (ContinuousLinearMap.toSpanSingleton ℝ v))
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_holderBound hα hα1 (half_pos hlam) (half_pos hR)
    ((half_le_self hR.le).trans hR1) (fun x hx ↦ hlow x (hTR hx)) (hA0.mono hTR le_rfl)
  have hw1 : ∀ n, ContDiffOn ℝ 1 (PDEResLib.diffQuot (a n) v u) (ball x₀ (R / 2)) := fun n ↦
    contDiffOn_diffQuot (hu'.1.mono hRU) hTR (hend n)
  have hest : ∀ n, HolderBound α (C * max K (N₃ * ‖v‖))
      (fderiv ℝ (PDEResLib.diffQuot (a n) v u)) (ball x₀ (R / 2 / 2)) := fun n ↦
    hC _ _ _ (|a n|⁻¹ * (N₃ + N₃)) (h.diffQuot_flux (T := ⟨ball x₀ (R / 2), isOpen_ball⟩) hu'.1
      hA'.1.continuousOn hF'.1.continuousOn hgc (ha1 n) fun x hx t ht ↦ hRU (hseg n x hx t ht))
      (hw1 n) ((hH n).mono subset_rfl (le_max_left _ _))
      (fun x hx ↦ ((hu1.diffQuot (ha1 n) (hdiff hu'.1) (hseg n)).norm_le x hx).trans
        (le_max_right _ _)) fun x hx ↦ by
        rw [fderiv_diffQuot (hdiff hu'.1 _ (hend n x hx)) (hdiff hu'.1 _ (hTR hx)),
          PDEResLib.diffQuot, norm_smul, norm_inv, Real.norm_eq_abs]
        gcongr
        exact (norm_sub_le _ _).trans
          (add_le_add (hu1.norm_le _ (hend n x hx)) (hu1.norm_le _ (hTR hx)))
  -- the limit
  obtain ⟨h1, h2, -⟩ := contDiffOn_one_of_tendstoUniformlyOn hα (hest 0).nonneg
    (by positivity : 0 < R / 8) isOpen_ball isOpen_ball
    (fun x hx ↦ closedBall_subset_ball' (by linarith [mem_ball.1 hx]) :
      ∀ x ∈ ball x₀ (R / 8), closedBall x (R / 8) ⊆ ball x₀ (R / 2 / 2))
    (fun n ↦ (hw1 n).mono (ball_subset_ball (by linarith)))
    (fun n y hy z hz ↦ by
      rw [← dist_eq_norm y z]
      exact (hest n).norm_sub_le y hy z hz)
    ((tendstoUniformlyOn_diffQuot hα (hdiff hu'.1) hu1 ha1 ha0 hseg).mono
      (ball_subset_ball (by linarith)))
  exact ⟨ball x₀ (R / 8), isOpen_ball, mem_ball_self (by positivity),
    (contDiffHolderOn_one_iff isOpen_ball hα).2 ⟨h1, fun x hx ↦ ⟨_, (hest 0).nonneg, _,
      isOpen_ball.mem_nhds hx, fun y hy z hz ↦ by
        rw [dist_eq_norm]
        exact h2 y hy z hz⟩⟩⟩

/-- **`C^{2,α}_loc` regularity in divergence form.** A `C^{1,α}_loc` solution of
`−∇·(A ∇u − F) = g` is in `C^{2,α}_loc` if `A` and `F` are in `C^{1,α}_loc` and `g` is in
`C^α_loc`. -/
theorem IsWeakNegDiv.contDiffHolderOn_two
    (h : IsWeakNegDiv Ω (fun x ↦ A x (dualVector _ (fderiv ℝ u x)) - F x) g)
    (hα : 0 < α) (hα1 : α < 1)
    (hell : ∀ x ∈ Ω, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hu : ContDiffHolderOn 1 α u Ω) (hA : ContDiffHolderOn 1 α A Ω)
    (hF : ContDiffHolderOn 1 α F Ω) (hg : LocHolderOn α g Ω) : ContDiffHolderOn 2 α u Ω :=
  (contDiffHolderOn_succ_iff Ω.isOpen).2 ⟨hu.1.differentiableOn (by simp),
    ContDiffHolderOn.of_clm_apply Ω.isOpen fun v ↦ ContDiffHolderOn.of_locally fun _ hx ↦
      h.exists_fderiv_apply hα hα1 hell hu hA hF hg v hx⟩

/-! ### The equation in non-divergence form -/

/-- The **divergence of a matrix** `A`: the vector field with the components `∑_i ∂_i a_ij`. -/
def matrixDiv (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (x : 𝔼 d) : 𝔼 d :=
  dualVector _ (∑ i, (innerSL ℝ (stdOrthonormalBasis ℝ (𝔼 d) i)).comp
    (fderiv ℝ A x (stdOrthonormalBasis ℝ (𝔼 d) i)))

/-- The pairing of a linear form with the divergence of a matrix. -/
theorem apply_matrixDiv (l : (𝔼 d) →L[ℝ] ℝ) (x : 𝔼 d) :
    l (matrixDiv A x) = ∑ i, inner ℝ (stdOrthonormalBasis ℝ (𝔼 d) i)
      (fderiv ℝ A x (stdOrthonormalBasis ℝ (𝔼 d) i) (dualVector _ l)) := by
  have h1 : ∀ l m : (𝔼 d) →L[ℝ] ℝ, l (dualVector _ m) = m (dualVector _ l) := fun l m ↦ by
    rw [dualVector_apply, dualVector_apply, ← InnerProductSpace.toDual_symm_apply (y := l),
      ← InnerProductSpace.toDual_symm_apply (y := m), real_inner_comm]
  rw [matrixDiv, h1]
  simp

/-- The divergence lowers the order of differentiability by one. -/
theorem contDiffHolderOn_matrixDiv {U : Set (𝔼 d)} (hU : IsOpen U)
    (hA : ContDiffHolderOn (k + 1) α A U) : ContDiffHolderOn k α (matrixDiv A) U := by
  refine ContDiffHolderOn.clm_comp (dualVector _) (ContDiffHolderOn.sum hU _ fun i ↦ ?_) hU
  exact (((contDiffHolderOn_succ_iff hU).1 hA).2.clm_comp
    (ContinuousLinearMap.apply ℝ _ (stdOrthonormalBasis ℝ (𝔼 d) i)) hU).clm_comp
    (ContinuousLinearMap.compL ℝ (𝔼 d) (𝔼 d) ℝ (innerSL ℝ (stdOrthonormalBasis ℝ (𝔼 d) i))) hU

/-- The divergence of a vector field lowers the order of differentiability by one. -/
theorem contDiffHolderOn_vectorDiv {U : Set (𝔼 d)} (hU : IsOpen U)
    (hF : ContDiffHolderOn (k + 1) α F U) : ContDiffHolderOn k α (vectorDiv F) U :=
  ContDiffHolderOn.sum hU _ fun i ↦ (((contDiffHolderOn_succ_iff hU).1 hF).2.clm_comp
    (ContinuousLinearMap.apply ℝ _ (stdOrthonormalBasis ℝ (𝔼 d) i)) hU).clm_comp
    (innerSL ℝ (stdOrthonormalBasis ℝ (𝔼 d) i)) hU

/-- **The product rule** `∇·(A ∇u) = tr(A D²u) + matrixDiv A · ∇u`. -/
theorem vectorDiv_flux {x : 𝔼 d} (hA : DifferentiableAt ℝ A x) (hu : ContDiffAt ℝ 2 u x) :
    vectorDiv (fun x ↦ A x (dualVector _ (fderiv ℝ u x))) x =
      hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) + fderiv ℝ u x (matrixDiv A x) := by
  have h1 : HasFDerivAt (fun x ↦ dualVector (𝔼 d) (fderiv ℝ u x))
      ((dualVector (𝔼 d)).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    (dualVector _).hasFDerivAt.comp x
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [vectorDiv, (hA.hasFDerivAt.clm_apply h1).fderiv, apply_matrixDiv,
    ← sum_inner_dualVector_eq_hessianTrace (A x) fun v w ↦ (hu.isSymmSndFDerivAt (by simp)) v w,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [inner_add_right]

/-- **From divergence form to non-divergence form.** A `C²` solution of
`−∇·(A ∇u − F) = f − b·∇u` with `A` and `F` of class `C¹` solves
`tr(A D²u) + (matrixDiv A − b)·∇u = ∇·F − f` at every point. -/
theorem IsWeakNegDiv.isClassicalSolution
    (h : IsWeakNegDiv Ω (fun x ↦ A x (dualVector _ (fderiv ℝ u x)) - F x)
      (fun x ↦ f x - fderiv ℝ u x (b x))) (hu : ContDiffOn ℝ 2 u Ω) (hA : ContDiffOn ℝ 1 A Ω)
    (hF : ContDiffOn ℝ 1 F Ω) (hb : ContinuousOn b Ω) (hf : ContinuousOn f Ω) :
    IsClassicalSolution Ω A (fun x ↦ matrixDiv A x - b x) 0 (fun x ↦ vectorDiv F x - f x) u := by
  have hDu : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen Ω.isOpen (by norm_num)
  have hP : ContDiffOn ℝ 1 (fun x ↦ A x (dualVector _ (fderiv ℝ u x))) Ω :=
    hA.clm_apply ((dualVector _).contDiff.comp_contDiffOn hDu)
  refine ⟨hu, fun x hx ↦ ?_⟩
  have hn := Ω.isOpen.mem_nhds hx
  have h1 := h.neg_vectorDiv_eq (hP.sub hF) (hf.sub (hDu.continuousOn.clm_apply hb)) x hx
  have h2 : vectorDiv (fun x ↦ A x (dualVector _ (fderiv ℝ u x)) - F x) x =
      vectorDiv (fun x ↦ A x (dualVector _ (fderiv ℝ u x))) x - vectorDiv F x := by
    simp only [vectorDiv]
    rw [fderiv_fun_sub ((hP.contDiffAt hn).differentiableAt one_ne_zero)
      ((hF.contDiffAt hn).differentiableAt one_ne_zero), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [inner_sub_right]
  rw [h2, vectorDiv_flux ((hA.contDiffAt hn).differentiableAt one_ne_zero) (hu.contDiffAt hn)] at h1
  simp only [map_sub, Pi.zero_apply, zero_mul, add_zero]
  linarith

/-- **Higher regularity in divergence form**, for solutions in `C^{1,α}_loc`. -/
theorem IsWeakNegDiv.contDiffHolderOn_add_two
    (h : IsWeakNegDiv Ω (fun x ↦ A x (dualVector _ (fderiv ℝ u x)) - F x)
      (fun x ↦ f x - fderiv ℝ u x (b x))) (hα : 0 < α) (hα1 : α < 1)
    (hell : ∀ x ∈ Ω, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hu : ContDiffHolderOn 1 α u Ω) (hA : ContDiffHolderOn (k + 1) α A Ω)
    (hF : ContDiffHolderOn (k + 1) α F Ω) (hb : ContDiffHolderOn k α b Ω)
    (hf : ContDiffHolderOn k α f Ω) : ContDiffHolderOn (k + 2) α u Ω := by
  have hU := Ω.isOpen
  have hA1 := hA.of_le hU hα1.le (by omega : 1 ≤ k + 1)
  have hF1 := hF.of_le hU hα1.le (by omega : 1 ≤ k + 1)
  have hb0 := hb.of_le hU hα1.le k.zero_le
  have hf0 := hf.of_le hU hα1.le k.zero_le
  have hDu : ContDiffHolderOn 0 α (fderiv ℝ u) Ω := ((contDiffHolderOn_succ_iff hU).1 hu).2
  have hg : LocHolderOn α (fun x ↦ f x - fderiv ℝ u x (b x)) Ω :=
    (contDiffHolderOn_zero_iff hα).1 (hf0.sub (ContDiffHolderOn.bilin hU hα hα1.le 0
      (ContinuousLinearMap.id ℝ ((𝔼 d) →L[ℝ] ℝ)) hDu hb0) hU)
  have hu2 := h.contDiffHolderOn_two hα hα1 hell hu hA1 hF1 hg
  exact (h.isClassicalSolution hu2.1 hA1.1 hF1.1 hb0.1.continuousOn
    hf0.1.continuousOn).contDiffHolderOn_add_two hU hα hα1 hell (hA.of_succ hU hα1.le)
    ((contDiffHolderOn_matrixDiv hU hA).sub hb hU)
    ((contDiffOn_const (c := (0 : ℝ))).contDiffHolderOn hU hα1.le)
    ((contDiffHolderOn_vectorDiv hU hF).sub hf hU)

/-! ### Weak solutions -/

/-- A function continuous at a point is bounded on all sufficiently small balls. -/
theorem eventually_norm_le {G : Type*} [NormedAddCommGroup G] {k : (𝔼 d) → G} {x₀ : 𝔼 d}
    (hk : ContinuousAt k x₀) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ ball x₀ r, ‖k x‖ ≤ ‖k x₀‖ + 1 := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1
    (hk.norm.eventually_lt_const (lt_add_one _))
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs x hx
  exact (h x (ball_subset_ball hs.2.le hx)).le

/-- **Weak solutions are in `C^{1,α}_loc`.** If `A` and `F` are locally Hölder with the exponent `α`
and `b` and `f` are continuous, then every weak solution has a representative in `C^{1,α}_loc`. -/
theorem IsWeakSolution.exists_contDiffHolderOn_one (h : IsWeakSolution Ω A b f F u)
    (hα : 0 < α) (hα1 : α < 1)
    (hell : ∀ x ∈ Ω, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hA : LocHolderOn α A Ω) (hF : LocHolderOn α F Ω) (hb : ContinuousOn b Ω)
    (hf : ContinuousOn f Ω) :
    ∃ v : (𝔼 d) → ℝ, u =ᵐ[volume.restrict (Ω : Set (𝔼 d))] v ∧ ContDiffHolderOn 1 α v Ω := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h1 : ContDiffOn ℝ (1 + 1 : ℕ) u Ω := 
      (contDiff_const (c := u 0)).contDiffOn.congr fun x _ ↦ congrArg u (Subsingleton.elim x 0)
    exact ⟨u, ae_eq_refl u, h1.contDiffHolderOn Ω.isOpen hα1.le⟩
  obtain ⟨d, rfl⟩ : ∃ d' : ℕ+, (d' : ℕ) = d := ⟨⟨d, hd⟩, rfl⟩
  have hU := Ω.isOpen
  have hloc : ∀ x₀ ∈ Ω, ∃ V ⊆ (Ω : Set (𝔼 d)), IsOpen V ∧ x₀ ∈ V ∧ ∃ g : (𝔼 d) → ℝ,
      ContDiffHolderOn 1 α g V ∧ u =ᵐ[volume.restrict V] g := by
    intro x₀ hx₀
    obtain ⟨lam, hlam, hlow⟩ := hell x₀ hx₀
    obtain ⟨R, ⟨hR, hR1, hRU⟩, hlow, ⟨M, hA⟩, ⟨N, hF⟩, hbB, hfB⟩ :=
      ((eventually_ball_subset hU hx₀).and
        ((eventually_lower_bound (hA.continuousAt hα hx₀) hlam hlow).and
        ((hA.eventually_holderBound hα hx₀).and ((hF.eventually_holderBound hα hx₀).and
        ((eventually_norm_le (hb.continuousAt (hU.mem_nhds hx₀))).and
          (eventually_norm_le (hf.continuousAt (hU.mem_nhds hx₀)))))))).exists
    lift α to ℝ≥0 using hα.le
    obtain ⟨q, hq, hαq⟩ := exists_exponent_le d hα1
    set B := ‖b x₀‖ + 1
    obtain ⟨C, hC, hest⟩ := exists_contDiffOn_of_isWeakSolution_of_holder d
      (by exact_mod_cast hα) (by exact_mod_cast hα1) hq hαq (half_pos hlam) M
      (max (M * R ^ (α : ℝ)) (B * R))
    have : IsFiniteMeasure (volume.restrict (ball x₀ R)) := ⟨by simp [measure_ball_lt_top]⟩
    have hae : ∀ {p : (𝔼 d) → Prop}, (∀ x ∈ ball x₀ R, p x) →
        ∀ᵐ x ∂volume.restrict (ball x₀ R), p x := fun hp ↦
      (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ hp)
    have hAc : ContinuousOn A (ball x₀ R) := hA.holderOnWith.continuousOn (by exact_mod_cast hα)
    obtain ⟨g, hug, hg, -, hgH⟩ := hest x₀ R A b F f u M.toNNReal N.toNNReal B hR
      (h.mono (Ω' := ⟨ball x₀ R, isOpen_ball⟩) hRU)
      ⟨half_pos hlam, hAc.aestronglyMeasurable measurableSet_ball, hae hlow, hae hA.norm_le⟩
      hA.holderOnWith (by rw [Real.coe_toNNReal _ hA.nonneg]; exact le_max_left _ _)
      ((hb.mono hRU).aestronglyMeasurable measurableSet_ball) (hae hbB) (by positivity)
      (le_max_right _ _)
      (MemLp.of_bound ((hf.mono hRU).aestronglyMeasurable measurableSet_ball) _ (hae hfB))
      hF.holderOnWith
    refine ⟨ball x₀ (R / 2), (ball_subset_ball (half_le_self hR.le)).trans hRU, isOpen_ball,
      mem_ball_self (half_pos hR), g, (contDiffHolderOn_one_iff isOpen_ball hα).2
        ⟨hg, fun x hx ↦ ?_⟩, hug⟩
    set D := C * (√(⨍ y in ball x₀ R, u y ^ 2) +
      holderDataNorm α N.toNNReal f q x₀ R)
    have hD : 0 ≤ D := mul_nonneg hC.le (add_nonneg (Real.sqrt_nonneg _)
      (holderDataNorm_nonneg N.toNNReal.2 f q x₀ hR.le))
    refine ⟨D / R * (1 / R) ^ (α : ℝ), by positivity, ball x₀ (R / 2), isOpen_ball.mem_nhds hx,
      fun y hy z hz ↦ ?_⟩
    have h1 := hgH y hy z hz
    rw [div_eq_mul_one_div (dist y z), Real.mul_rpow dist_nonneg (by positivity)] at h1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hR]
    linarith
  -- the local representatives fit together
  obtain ⟨v, huv, hv⟩ := exists_ae_eq_forall_eqOn hU fun x hx ↦ by
    obtain ⟨V, hVΩ, hV, hxV, g, hg, hug⟩ := hloc x hx
    exact ⟨V, hVΩ, hV, hxV, g, hg.1.continuousOn, hug⟩
  refine ⟨v, huv, ContDiffHolderOn.of_locally fun x hx ↦ ?_⟩
  obtain ⟨V, hVΩ, hV, hxV, g, hg, hug⟩ := hloc x hx
  exact ⟨V, hV, hxV, hg.congr hV (hv V hVΩ hV g hg.1.continuousOn hug)⟩

/-- **Higher interior regularity of weak solutions.** If `A` and `F` are in `C^{k+1,α}_loc` and `b`
and `f` are in `C^{k,α}_loc`, then every weak solution of `−∇·(A ∇u) + b·∇u = f − ∇·F` has a
representative in `C^{k+2,α}_loc`, which solves the equation in non-divergence form at every
point. -/
theorem IsWeakSolution.exists_contDiffHolderOn_add_two (h : IsWeakSolution Ω A b f F u)
    (hα : 0 < α) (hα1 : α < 1)
    (hell : ∀ x ∈ Ω, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hA : ContDiffHolderOn (k + 1) α A Ω) (hF : ContDiffHolderOn (k + 1) α F Ω)
    (hb : ContDiffHolderOn k α b Ω) (hf : ContDiffHolderOn k α f Ω) :
    ∃ v : (𝔼 d) → ℝ, u =ᵐ[volume.restrict (Ω : Set (𝔼 d))] v ∧ ContDiffHolderOn (k + 2) α v Ω ∧
      IsClassicalSolution Ω A (fun x ↦ matrixDiv A x - b x) 0
        (fun x ↦ vectorDiv F x - f x) v := by
  have hU := Ω.isOpen
  have hA1 := hA.of_le hU hα1.le (by omega : 1 ≤ k + 1)
  have hF1 := hF.of_le hU hα1.le (by omega : 1 ≤ k + 1)
  have hbc := hb.1.continuousOn
  have hfc := hf.1.continuousOn
  obtain ⟨v, huv, hv⟩ := h.exists_contDiffHolderOn_one hα hα1 hell
    (hA1.1.locHolderOn hU hα1.le) (hF1.1.locHolderOn hU hα1.le) hbc hfc
  have h1 := h.isWeakNegDiv huv hv.1 hA1.1.continuousOn hbc hfc hF1.1.continuousOn
  have h2 := h1.contDiffHolderOn_add_two hα hα1 hell hv hA hF hb hf
  exact ⟨v, huv, h2, h1.isClassicalSolution (h2.of_le hU hα1.le (by omega : 2 ≤ k + 2)).1 hA1.1
    hF1.1 hbc hfc⟩

/-- **Smoothness of weak solutions.** Weak solutions of an elliptic equation in divergence form with
smooth coefficients and smooth data have a smooth representative. -/
theorem IsWeakSolution.exists_contDiffOn_infty (h : IsWeakSolution Ω A b f F u)
    (hell : ∀ x ∈ Ω, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hF : ContDiffOn ℝ ∞ F Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) :
    ∃ v : (𝔼 d) → ℝ, u =ᵐ[volume.restrict (Ω : Set (𝔼 d))] v ∧ ContDiffOn ℝ ∞ v Ω := by
  have hU := Ω.isOpen
  have h1 : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : (𝔼 d) → G} (m : ℕ),
      ContDiffOn ℝ ∞ k Ω → ContDiffHolderOn m (1 / 2) k Ω := fun m hk ↦
    (_root_.contDiffOn_infty.1 hk (m + 1)).contDiffHolderOn hU (by norm_num)
  obtain ⟨v, huv, hv⟩ := h.exists_contDiffHolderOn_one (α := 1 / 2) (by norm_num) (by norm_num) hell
    ((contDiffHolderOn_zero_iff (by norm_num)).1 (h1 0 hA))
    ((contDiffHolderOn_zero_iff (by norm_num)).1 (h1 0 hF)) hb.continuousOn hf.continuousOn
  have h2 := h.isWeakNegDiv huv hv.1 hA.continuousOn hb.continuousOn hf.continuousOn hF.continuousOn
  refine ⟨v, huv, _root_.contDiffOn_infty.2 fun k ↦ ?_⟩
  exact ((h2.contDiffHolderOn_add_two (by norm_num) (by norm_num) hell hv (h1 (k + 1) hA)
    (h1 (k + 1) hF) (h1 k hb) (h1 k hf)).of_le hU (by norm_num) (by omega : k ≤ k + 2)).1

end EllipticRegularity
