import PDE.Background.CalculusMeasureTheory.DomainGeometry
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Real Set Metric Filter Function Pointwise InnerProductSpace
open scoped BigOperators Topology Classical

namespace PDEDomain

open GeneralizedDivergenceStandalone

private lemma frontier_diff_closedBall_of_isOpen
    (Ω : Set (GeneralizedDivergenceStandalone.EN 2)) (hΩ : IsOpen Ω)
    (x₀ : GeneralizedDivergenceStandalone.EN 2) (ε : ℝ) (hε : 0 < ε)
    (h_subset : Metric.closedBall x₀ ε ⊆ Ω) :
    frontier (Ω \ Metric.closedBall x₀ ε) = frontier Ω ∪ Metric.sphere x₀ ε := by
  refine subset_antisymm (fun x hx ↦ ?_)
    (Set.union_subset (fun x ⟨hxC, hxI⟩ ↦ ?_) (fun x hx ↦ ?_))
  · rcases frontier_inter_subset Ω (Metric.closedBall x₀ ε)ᶜ
      (by rwa [sdiff_eq] at hx) with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr (by
        rwa [frontier_compl, frontier_closedBall x₀ hε.ne.symm] at h2)
  · refine ⟨_root_.mem_closure_iff.mpr fun V hV hxV ↦ ?_,
      fun h ↦ hxI (interior_mono Set.sdiff_subset h)⟩
    obtain ⟨y, hyV, hyΩ⟩ := _root_.mem_closure_iff.mp hxC _
      (hV.inter isClosed_closedBall.isOpen_compl)
      ⟨hxV, fun h ↦ hxI (hΩ.interior_eq.symm ▸ h_subset h)⟩
    exact ⟨y, hyV.1, hyΩ, hyV.2⟩
  · refine ⟨_root_.mem_closure_iff.mpr fun V hV hxV ↦ ?_,
      fun h_int ↦ (interior_subset h_int).2 (Metric.sphere_subset_closedBall hx)⟩
    obtain ⟨y, hy_in, hy_compl⟩ := _root_.mem_closure_iff.mp
      (show x ∈ closure (Metric.closedBall x₀ ε)ᶜ by
        rw [closure_compl]
        exact (frontier_closedBall x₀ hε.ne.symm ▸ hx).2)
      (V ∩ Ω) (hV.inter hΩ)
      ⟨hxV, h_subset (Metric.sphere_subset_closedBall hx)⟩
    exact ⟨y, hy_in.1, hy_in.2, hy_compl⟩
private lemma exists_smooth_sphere_cap_extension (R : ℝ) (hR : 0 < R) :
  ∃ g : GeneralizedDivergenceStandalone.EM 2 → ℝ, ContDiff ℝ 1 g ∧ ∀ x' : GeneralizedDivergenceStandalone.EM 2, ‖x'‖ < R / 2 → g x' = Real.sqrt (R ^ 2 - ‖x'‖ ^ 2) - R := by
  have hr1 : 0 < R / 2 := half_pos hR
  have hr2 : R / 2 < 3 * R / 4 := by linarith
  let B : ContDiffBump (0 : GeneralizedDivergenceStandalone.EM 2) :=
    { rIn := R / 2, rOut := 3 * R / 4, rIn_pos := hr1, rIn_lt_rOut := hr2 }
  use fun x' => B x' * (Real.sqrt (R ^ 2 - ‖x'‖ ^ 2) - R)
  refine ⟨?_, fun x' hx' => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x'
    by_cases hx : ‖x'‖ < R
    · have hpos : R ^ 2 - ‖x'‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg x']
      exact B.contDiff.contDiffAt.mul
        (((contDiffAt_const (c := R ^ 2)).sub (contDiff_norm_sq ℝ).contDiffAt).sqrt hpos
          |>.sub (contDiffAt_const (c := R)))
    · push Not at hx
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hε : 0 < ‖x'‖ - 3 * R / 4 := by linarith
      filter_upwards [Metric.ball_mem_nhds x' hε] with y hy
      have hy_norm : ‖y‖ ≥ 3 * R / 4 := by
        have h1 : ‖x' - y‖ < ‖x'‖ - 3 * R / 4 := by
          have := Metric.mem_ball.mp hy; rwa [dist_comm, dist_eq_norm] at this
        linarith [norm_sub_norm_le x' y]
      have hBy : (B : GeneralizedDivergenceStandalone.EM 2 → ℝ) y = 0 := by
        rw [← Function.notMem_support, B.support_eq, Metric.mem_ball, dist_zero_right, not_lt]
        exact hy_norm
      simp only [hBy, zero_mul]
  · have h1 : (B : GeneralizedDivergenceStandalone.EM 2 → ℝ) x' = 1 :=
      B.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hx'.le)
    simp only [h1, one_mul]

private lemma exists_isometry_map_standard_basis (R : ℝ) (hR : 0 < R) (x₀ : GeneralizedDivergenceStandalone.EN 2) (hx₀ : ‖x₀‖ = R) :
  ∃ L : (GeneralizedDivergenceStandalone.EN 2) ≃ₗᵢ[ℝ] (GeneralizedDivergenceStandalone.EN 2), L (WithLp.toLp 2 (0, 1) : GeneralizedDivergenceStandalone.EN 2) = (1 / R) • x₀ := by
  have he2 : ‖(1 / R) • x₀‖ = 1 := by
    rw [norm_smul, hx₀, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hR)]
    exact div_mul_cancel₀ 1 hR.ne'
  have he1 : ‖(WithLp.toLp 2 (0, 1) : GeneralizedDivergenceStandalone.EN 2)‖ = 1 := by
    have h_sq : ‖(WithLp.toLp 2 (0, 1) : GeneralizedDivergenceStandalone.EN 2)‖ ^ 2 = 1 := by
      rw [GeneralizedDivergenceStandalone.norm_toLp_sq, norm_zero]
      norm_num
    calc ‖(WithLp.toLp 2 (0, 1) : GeneralizedDivergenceStandalone.EN 2)‖
      _ = Real.sqrt (‖(WithLp.toLp 2 (0, 1) : GeneralizedDivergenceStandalone.EN 2)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt 1 := by rw [h_sq]
      _ = 1 := Real.sqrt_one
  use Submodule.reflection (Submodule.span ℝ {((WithLp.toLp 2 (0, 1) : GeneralizedDivergenceStandalone.EN 2) - (1 / R) • x₀)}).orthogonal
  exact Submodule.reflection_sub (he1.trans he2.symm)

private lemma norm_T_sq_eq_horiz_vert (R : ℝ) (hR : 0 < R) (x₀ : GeneralizedDivergenceStandalone.EN 2)
  (L : (GeneralizedDivergenceStandalone.EN 2) ≃ₗᵢ[ℝ] (GeneralizedDivergenceStandalone.EN 2))
  (hL : L (WithLp.toLp 2 (0, 1) : GeneralizedDivergenceStandalone.EN 2) = (1 / R) • x₀)
  (y : GeneralizedDivergenceStandalone.EN 2) :
  ‖x₀ + L y‖^2 = ‖GeneralizedDivergenceStandalone.horiz y‖^2 + (GeneralizedDivergenceStandalone.vert y + R)^2 := by
  have hx₀ : x₀ = L (WithLp.toLp 2 (0, R)) := by
    have h1 : (1 / R) • x₀ = L (WithLp.toLp 2 (0, 1)) := hL.symm
    calc x₀ = (1 : ℝ) • x₀ := by rw [one_smul]
         _ = (R * (1 / R)) • x₀ := by
             congr 1
             exact (mul_one_div_cancel hR.ne').symm
         _ = R • ((1 / R) • x₀) := by rw [mul_smul]
         _ = R • L (WithLp.toLp 2 (0, 1)) := by rw [h1]
         _ = L (R • WithLp.toLp 2 (0, 1)) := by rw [← map_smul]
         _ = L (WithLp.toLp 2 (0, R)) := by
           congr 1
           change WithLp.toLp 2 (R • (0 : GeneralizedDivergenceStandalone.EM 2), R • (1 : ℝ)) = _
           rw [smul_zero, smul_eq_mul, mul_one]
  have hy : y = WithLp.toLp 2 (GeneralizedDivergenceStandalone.horiz y, GeneralizedDivergenceStandalone.vert y) := rfl
  have h_sum : WithLp.toLp 2 (0, R) + WithLp.toLp 2 (GeneralizedDivergenceStandalone.horiz y, GeneralizedDivergenceStandalone.vert y) = WithLp.toLp 2 (GeneralizedDivergenceStandalone.horiz y, GeneralizedDivergenceStandalone.vert y + R) := by
    change WithLp.toLp 2 (0 + GeneralizedDivergenceStandalone.horiz y, R + GeneralizedDivergenceStandalone.vert y) = _
    rw [zero_add, add_comm]
  calc ‖x₀ + L y‖^2
    _ = ‖L (WithLp.toLp 2 (0, R)) + L y‖^2 := by rw [hx₀]
    _ = ‖L (WithLp.toLp 2 (0, R) + y)‖^2 := by rw [← map_add]
    _ = ‖WithLp.toLp 2 (0, R) + y‖^2 := by rw [LinearIsometryEquiv.norm_map]
    _ = ‖WithLp.toLp 2 (0, R) + WithLp.toLp 2 (GeneralizedDivergenceStandalone.horiz y, GeneralizedDivergenceStandalone.vert y)‖^2 := by conv_lhs => rw [hy]
    _ = ‖WithLp.toLp 2 (GeneralizedDivergenceStandalone.horiz y, GeneralizedDivergenceStandalone.vert y + R)‖^2 := by rw [h_sum]
    _ = ‖GeneralizedDivergenceStandalone.horiz y‖^2 + (GeneralizedDivergenceStandalone.vert y + R)^2 := by rw [GeneralizedDivergenceStandalone.norm_toLp_sq]

private lemma hasC1Boundary_ball_EN2 (R : ℝ) (hR : 0 < R) :
  GeneralizedDivergenceStandalone.HasC1Boundary (Metric.ball (0 : GeneralizedDivergenceStandalone.EN 2) R) := by
  intro x₀ hx₀

  have norm_x₀ : ‖x₀‖ = R := by
    rw [frontier_ball (0 : GeneralizedDivergenceStandalone.EN 2) (by exact Ne.symm (Std.ne_of_lt hR))] at hx₀
    exact mem_sphere_zero_iff_norm.mp hx₀

  have h_exists_iso := exists_isometry_map_standard_basis R hR x₀ norm_x₀
  rcases h_exists_iso with ⟨L, hL⟩

  let T : (GeneralizedDivergenceStandalone.EN 2) ≃ᵃⁱ[ℝ] (GeneralizedDivergenceStandalone.EN 2) :=
    { toFun := fun y => x₀ + L y,
      invFun := fun y => L.symm (y - x₀),
      left_inv := fun y => by simp,
      right_inv := fun y => by simp,
      linear := L.toLinearEquiv,
      norm_map := L.norm_map,
      map_vadd' := fun p v => by simp [map_add]; abel }

  rcases exists_smooth_sphere_cap_extension R hR with ⟨g, hg_C1, hg_eq⟩
  let r := R / 2
  let ht := R / 2

  have hr_pos : 0 < r := half_pos hR
  have hht_pos : 0 < ht := half_pos hR

  have h_norm_T : ∀ y : GeneralizedDivergenceStandalone.EN 2, ‖T y‖^2 = ‖GeneralizedDivergenceStandalone.horiz y‖^2 + (GeneralizedDivergenceStandalone.vert y + R)^2 :=
    fun y => norm_T_sq_eq_horiz_vert R hR x₀ L hL y

  let c : GeneralizedDivergenceStandalone.CylinderChart (Metric.ball (0 : GeneralizedDivergenceStandalone.EN 2) R) := {
    T := T
    g := g
    r := r
    ht := ht
    hr := hr_pos
    hht := hht_pos
    hg := hg_C1
    mem_frontier := fun y hy h_graph => by
      have hy_norm : ‖GeneralizedDivergenceStandalone.horiz y‖ < R / 2 := hy.1
      have h_vert : GeneralizedDivergenceStandalone.vert y = Real.sqrt (R^2 - ‖GeneralizedDivergenceStandalone.horiz y‖^2) - R := by
        rw [h_graph, hg_eq (GeneralizedDivergenceStandalone.horiz y) hy_norm]

      have h_Ty_sq : ‖T y‖^2 = R^2 := by
        rw [h_norm_T y, h_vert]
        have hnn : 0 ≤ R ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2 := by
          nlinarith [norm_nonneg (GeneralizedDivergenceStandalone.horiz y), half_lt_self hR]
        have : Real.sqrt (R ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2) - R + R =
               Real.sqrt (R ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2) := by ring
        rw [this, Real.sq_sqrt hnn]
        ring

      have h_Ty : ‖T y‖ = R := by
        have := congr_arg Real.sqrt h_Ty_sq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hR.le] at this
      rw [frontier_ball (0 : GeneralizedDivergenceStandalone.EN 2) (by exact Ne.symm (Std.ne_of_lt hR)), mem_sphere_zero_iff_norm]
      exact h_Ty
    mem_inside := fun y hy h_inside => by
      have hy_norm : ‖GeneralizedDivergenceStandalone.horiz y‖ < R / 2 := hy.1
      have h_vert_lt : GeneralizedDivergenceStandalone.vert y < Real.sqrt (R^2 - ‖GeneralizedDivergenceStandalone.horiz y‖^2) - R := by
        calc GeneralizedDivergenceStandalone.vert y < g (GeneralizedDivergenceStandalone.horiz y) := h_inside
             _ = Real.sqrt (R^2 - ‖GeneralizedDivergenceStandalone.horiz y‖^2) - R := hg_eq (GeneralizedDivergenceStandalone.horiz y) hy_norm

      have h_Ty_sq_lt : ‖T y‖^2 < R^2 := by
        rw [h_norm_T y]
        have hnn : 0 ≤ R ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2 := by
          nlinarith [norm_nonneg (GeneralizedDivergenceStandalone.horiz y), half_lt_self hR]
        have sqrt_lb : R / 2 < Real.sqrt (R ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2) :=
          calc R / 2 = Real.sqrt ((R / 2) ^ 2) := (Real.sqrt_sq (half_pos hR).le).symm
            _ < Real.sqrt (R ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2) :=
              Real.sqrt_lt_sqrt (sq_nonneg _)
                (by nlinarith [norm_nonneg (GeneralizedDivergenceStandalone.horiz y)])
        have h_upper : GeneralizedDivergenceStandalone.vert y + R <
                       Real.sqrt (R ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2) := by
          linarith
        have h_lower : -(Real.sqrt (R ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2)) <
                       GeneralizedDivergenceStandalone.vert y + R := by
          have h1 := (abs_lt.mp hy.2).1
          simp only [show ht = R / 2 from rfl] at h1
          rw [hg_eq _ hy_norm] at h1
          linarith
        have h2 : (GeneralizedDivergenceStandalone.vert y + R) ^ 2 <
                  (Real.sqrt (R ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2)) ^ 2 :=
          sq_lt_sq' h_lower h_upper
        linarith [Real.sq_sqrt hnn]

      have h_Ty_lt : ‖T y‖ < R := by
        have := Real.sqrt_lt_sqrt (sq_nonneg _) h_Ty_sq_lt
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hR.le] at this
      rw [mem_ball_zero_iff]
      exact h_Ty_lt
    mem_outside := fun y hy h_outside => by
      have hy_norm : ‖GeneralizedDivergenceStandalone.horiz y‖ < R / 2 := hy.1
      have h_vert_gt : GeneralizedDivergenceStandalone.vert y > Real.sqrt (R^2 - ‖GeneralizedDivergenceStandalone.horiz y‖^2) - R := by
        calc GeneralizedDivergenceStandalone.vert y > g (GeneralizedDivergenceStandalone.horiz y) := h_outside
             _ = Real.sqrt (R^2 - ‖GeneralizedDivergenceStandalone.horiz y‖^2) - R := hg_eq (GeneralizedDivergenceStandalone.horiz y) hy_norm

      have h_Ty_sq_gt : ‖T y‖^2 > R^2 := by
        rw [h_norm_T y]
        have hnn : 0 ≤ R ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2 := by
          nlinarith [norm_nonneg (GeneralizedDivergenceStandalone.horiz y), half_lt_self hR]
        have sqrt_lb : R / 2 < Real.sqrt (R ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2) :=
          calc R / 2 = Real.sqrt ((R / 2) ^ 2) := (Real.sqrt_sq (half_pos hR).le).symm
            _ < Real.sqrt (R ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2) :=
              Real.sqrt_lt_sqrt (sq_nonneg _)
                (by nlinarith [norm_nonneg (GeneralizedDivergenceStandalone.horiz y)])
        have h1 : Real.sqrt (R ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2) <
                  GeneralizedDivergenceStandalone.vert y + R := by linarith
        have h_lower : -(GeneralizedDivergenceStandalone.vert y + R) <
                       Real.sqrt (R ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2) := by
          have h2 := (abs_lt.mp hy.2).1
          rw [hg_eq _ hy_norm] at h2
          linarith
        have h2 : (Real.sqrt (R ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2)) ^ 2 <
                  (GeneralizedDivergenceStandalone.vert y + R) ^ 2 :=
          sq_lt_sq' h_lower h1
        linarith [Real.sq_sqrt hnn]

      have h_Ty_gt : ‖T y‖ > R := by
        have := Real.sqrt_lt_sqrt (sq_nonneg R) h_Ty_sq_gt
        rwa [Real.sqrt_sq hR.le, Real.sqrt_sq (norm_nonneg _)] at this

      intro h_in
      rw [mem_ball_zero_iff] at h_in
      linarith
  }
  use c
  refine ⟨0, ⟨?_, ?_⟩, ?_⟩
  · show ‖GeneralizedDivergenceStandalone.horiz (0 : GeneralizedDivergenceStandalone.EN 2)‖ < r
    have : GeneralizedDivergenceStandalone.horiz (0 : GeneralizedDivergenceStandalone.EN 2) = 0 := rfl
    rw [this, norm_zero]
    exact hr_pos
  · have hg0 : g 0 = 0 := by
      rw [hg_eq 0 (by
        have : GeneralizedDivergenceStandalone.horiz (0 : GeneralizedDivergenceStandalone.EN 2) = 0 := rfl
        erw [← this, norm_zero]; exact hr_pos)]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                 zero_pow, sub_zero, Real.sqrt_sq hR.le, sub_self]
    show |GeneralizedDivergenceStandalone.vert (0 : GeneralizedDivergenceStandalone.EN 2) -
          g (GeneralizedDivergenceStandalone.horiz 0)| < ht
    have hv : GeneralizedDivergenceStandalone.vert (0 : GeneralizedDivergenceStandalone.EN 2) = 0 := rfl
    have hh : GeneralizedDivergenceStandalone.horiz (0 : GeneralizedDivergenceStandalone.EN 2) = 0 := rfl
    rw [hv, hh, hg0, sub_self, abs_zero]
    exact hht_pos
  · show x₀ + L 0 = x₀
    simp

private def CylinderChart_mono {Ω : Set (GeneralizedDivergenceStandalone.EN 2)}
    (c : GeneralizedDivergenceStandalone.CylinderChart Ω) {r' ht' : ℝ}
    (hr' : 0 < r') (hht' : 0 < ht') (hr_le : r' ≤ c.r) (hht_le : ht' ≤ c.ht) :
    GeneralizedDivergenceStandalone.CylinderChart Ω where
  T := c.T
  g := c.g
  r := r'
  ht := ht'
  hr := hr'
  hht := hht'
  hg := c.hg
  mem_frontier := fun y ⟨hy1, hy2⟩ hg =>
    c.mem_frontier y ⟨hy1.trans_le hr_le, hy2.trans_le hht_le⟩ hg
  mem_inside := fun y ⟨hy1, hy2⟩ hlt =>
    c.mem_inside y ⟨hy1.trans_le hr_le, hy2.trans_le hht_le⟩ hlt
  mem_outside := fun y ⟨hy1, hy2⟩ hgt =>
    c.mem_outside y ⟨hy1.trans_le hr_le, hy2.trans_le hht_le⟩ hgt

private lemma exists_smooth_ball_cap_inner_extension (ε : ℝ) (hε : 0 < ε) :
    ∃ g : GeneralizedDivergenceStandalone.EM 2 → ℝ, ContDiff ℝ 1 g ∧
      ∀ x' : GeneralizedDivergenceStandalone.EM 2, ‖x'‖ < ε / 2 →
        g x' = ε - Real.sqrt (ε ^ 2 - ‖x'‖ ^ 2) := by
  have hr1 : 0 < ε / 2 := half_pos hε
  have hr2 : ε / 2 < 3 * ε / 4 := by linarith
  let B : ContDiffBump (0 : GeneralizedDivergenceStandalone.EM 2) :=
    { rIn := ε / 2, rOut := 3 * ε / 4, rIn_pos := hr1, rIn_lt_rOut := hr2 }
  refine ⟨fun x' => B x' * (ε - Real.sqrt (ε ^ 2 - ‖x'‖ ^ 2)), ?_, fun x' hx' => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x'
    by_cases hx : ‖x'‖ < ε
    · have hpos : ε ^ 2 - ‖x'‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg x']
      exact B.contDiff.contDiffAt.mul
        ((contDiffAt_const (c := ε)).sub
          (((contDiffAt_const (c := ε ^ 2)).sub (contDiff_norm_sq ℝ).contDiffAt).sqrt hpos))
    · push Not at hx
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hε2 : 0 < ‖x'‖ - 3 * ε / 4 := by linarith
      filter_upwards [Metric.ball_mem_nhds x' hε2] with y hy
      have hy_norm : ‖y‖ ≥ 3 * ε / 4 := by
        have h1 : ‖x' - y‖ < ‖x'‖ - 3 * ε / 4 := by
          have := Metric.mem_ball.mp hy; rwa [dist_comm, dist_eq_norm] at this
        linarith [norm_sub_norm_le x' y]
      have hBy : (B : GeneralizedDivergenceStandalone.EM 2 → ℝ) y = 0 := by
        rw [← Function.notMem_support, B.support_eq, Metric.mem_ball, dist_zero_right, not_lt]
        exact hy_norm
      simp only [hBy, zero_mul]
  · have h1 : (B : GeneralizedDivergenceStandalone.EM 2 → ℝ) x' = 1 :=
      B.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx'.le)
    simp only [h1, one_mul]

private lemma norm_T_sq_eq_horiz_vert_inner (ε : ℝ) (hε : 0 < ε)
    (x₀ : GeneralizedDivergenceStandalone.EN 2)
    (L : (GeneralizedDivergenceStandalone.EN 2) ≃ₗᵢ[ℝ] (GeneralizedDivergenceStandalone.EN 2))
    (hL : L (WithLp.toLp 2 (0, 1) : GeneralizedDivergenceStandalone.EN 2) = (1 / ε) • x₀)
    (y : GeneralizedDivergenceStandalone.EN 2) :
    ‖x₀ + L y‖ ^ 2 = ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2 +
      (GeneralizedDivergenceStandalone.vert y + ε) ^ 2 :=
  norm_T_sq_eq_horiz_vert ε hε x₀ L hL y

private lemma CylinderChart_recenter {Ω : Set (GeneralizedDivergenceStandalone.EN 2)}
    (c : GeneralizedDivergenceStandalone.CylinderChart Ω)
    (w : GeneralizedDivergenceStandalone.EN 2)
    (hw : w ∈ GeneralizedDivergenceStandalone.cylinder c.g c.r c.ht)
    (hw_front : GeneralizedDivergenceStandalone.vert w = c.g (GeneralizedDivergenceStandalone.horiz w)) :
    ∃ c' : GeneralizedDivergenceStandalone.CylinderChart Ω,
      c'.T 0 = c.T w ∧ c'.g 0 = 0 := by
  let T' : (GeneralizedDivergenceStandalone.EN 2) ≃ᵃⁱ[ℝ] (GeneralizedDivergenceStandalone.EN 2) := {
    toFun := fun y => c.T (y + w)
    invFun := fun y => c.T.symm y - w
    left_inv := fun y => by simp [add_sub_cancel_right]
    right_inv := fun y => by simp [sub_add_cancel]
    linear := c.T.linear
    norm_map := c.T.norm_map
    map_vadd' := fun p v => by
      change c.T (v + p + w) = c.T.linear v + c.T (p + w)
      have : v + p + w = v + (p + w) := by abel
      rw [this]
      exact c.T.map_vadd' (p + w) v
  }
  let g' : GeneralizedDivergenceStandalone.EM 2 → ℝ := fun z =>
    c.g (z + GeneralizedDivergenceStandalone.horiz w) - GeneralizedDivergenceStandalone.vert w
  have hg'_C1 : ContDiff ℝ 1 g' :=
    (c.hg.comp (contDiff_id.add contDiff_const)).sub contDiff_const
  let r' := c.r - ‖GeneralizedDivergenceStandalone.horiz w‖
  have hr'_pos : 0 < r' := sub_pos.mpr hw.1
  let ht' := c.ht
  have hht'_pos : 0 < ht' := c.hht
  have h_in_cyl : ∀ y ∈ GeneralizedDivergenceStandalone.cylinder g' r' ht',
      y + w ∈ GeneralizedDivergenceStandalone.cylinder c.g c.r c.ht := by
    intro y ⟨hy1, hy2⟩
    constructor
    · calc ‖GeneralizedDivergenceStandalone.horiz (y + w)‖
        _ = ‖GeneralizedDivergenceStandalone.horiz y + GeneralizedDivergenceStandalone.horiz w‖ := rfl
        _ ≤ ‖GeneralizedDivergenceStandalone.horiz y‖ + ‖GeneralizedDivergenceStandalone.horiz w‖ := norm_add_le _ _
        _ < r' + ‖GeneralizedDivergenceStandalone.horiz w‖ := by exact
          (add_lt_add_iff_right ‖GeneralizedDivergenceStandalone.horiz w‖).mpr hy1
        _ = c.r := sub_add_cancel c.r _
    · have h_vert : GeneralizedDivergenceStandalone.vert (y + w) - c.g (GeneralizedDivergenceStandalone.horiz (y + w)) =
          GeneralizedDivergenceStandalone.vert y - g' (GeneralizedDivergenceStandalone.horiz y) := by
        change GeneralizedDivergenceStandalone.vert y + GeneralizedDivergenceStandalone.vert w - c.g (GeneralizedDivergenceStandalone.horiz y + GeneralizedDivergenceStandalone.horiz w) = _
        change _ = GeneralizedDivergenceStandalone.vert y - (c.g (GeneralizedDivergenceStandalone.horiz y + GeneralizedDivergenceStandalone.horiz w) - GeneralizedDivergenceStandalone.vert w)
        ring
      rw [h_vert]
      exact hy2
  let c' : GeneralizedDivergenceStandalone.CylinderChart Ω := {
    T := T'
    g := g'
    r := r'
    ht := ht'
    hr := hr'_pos
    hht := hht'_pos
    hg := hg'_C1
    mem_frontier := fun y hy h_front => by
      have h_front' : GeneralizedDivergenceStandalone.vert (y + w) = c.g (GeneralizedDivergenceStandalone.horiz (y + w)) := by
        change GeneralizedDivergenceStandalone.vert y + GeneralizedDivergenceStandalone.vert w = c.g (GeneralizedDivergenceStandalone.horiz y + GeneralizedDivergenceStandalone.horiz w)
        change GeneralizedDivergenceStandalone.vert y = c.g (GeneralizedDivergenceStandalone.horiz y + GeneralizedDivergenceStandalone.horiz w) - GeneralizedDivergenceStandalone.vert w at h_front
        linarith
      exact c.mem_frontier (y + w) (h_in_cyl y hy) h_front'
    mem_inside := fun y hy h_inside => by
      have h_inside' : GeneralizedDivergenceStandalone.vert (y + w) < c.g (GeneralizedDivergenceStandalone.horiz (y + w)) := by
        change GeneralizedDivergenceStandalone.vert y + GeneralizedDivergenceStandalone.vert w < c.g (GeneralizedDivergenceStandalone.horiz y + GeneralizedDivergenceStandalone.horiz w)
        change GeneralizedDivergenceStandalone.vert y < c.g (GeneralizedDivergenceStandalone.horiz y + GeneralizedDivergenceStandalone.horiz w) - GeneralizedDivergenceStandalone.vert w at h_inside
        linarith
      exact c.mem_inside (y + w) (h_in_cyl y hy) h_inside'
    mem_outside := fun y hy h_outside => by
      have h_outside' : c.g (GeneralizedDivergenceStandalone.horiz (y + w)) < GeneralizedDivergenceStandalone.vert (y + w) := by
        change c.g (GeneralizedDivergenceStandalone.horiz y + GeneralizedDivergenceStandalone.horiz w) < GeneralizedDivergenceStandalone.vert y + GeneralizedDivergenceStandalone.vert w
        change c.g (GeneralizedDivergenceStandalone.horiz y + GeneralizedDivergenceStandalone.horiz w) - GeneralizedDivergenceStandalone.vert w < GeneralizedDivergenceStandalone.vert y at h_outside
        linarith
      exact c.mem_outside (y + w) (h_in_cyl y hy) h_outside'
  }
  use c'
  constructor
  · change c.T (0 + w) = c.T w
    rw [zero_add]
  · change c.g (0 + GeneralizedDivergenceStandalone.horiz w) - GeneralizedDivergenceStandalone.vert w = 0
    rw [zero_add, ← hw_front, sub_self]

private lemma hasC1Boundary_diff_closedBall_omega
    (Ω : Set (GeneralizedDivergenceStandalone.EN 2))
    (hΩ : IsOpen Ω)
    (x₀ : GeneralizedDivergenceStandalone.EN 2) (ε : ℝ) (hε : 0 < ε)
    (h_subset : Metric.closedBall x₀ ε ⊆ Ω)
    (h_c1 : GeneralizedDivergenceStandalone.HasC1Boundary Ω)
    (x : GeneralizedDivergenceStandalone.EN 2)
    (hx_Omega : x ∈ frontier Ω) :
    ∃ c : GeneralizedDivergenceStandalone.CylinderChart (Ω \ Metric.closedBall x₀ ε), x ∈ c.U := by
  rcases h_c1 x hx_Omega with ⟨c, hx_in_cU⟩
  have hx_not_ball : x ∉ Metric.closedBall x₀ ε := fun hx_ball => by
    have h1 : x ∈ Ω := h_subset hx_ball
    have h2 : x ∉ interior Ω := hx_Omega.2
    rw [hΩ.interior_eq] at h2
    exact h2 h1

  let w := c.T.symm x
  have hw : w ∈ GeneralizedDivergenceStandalone.cylinder c.g c.r c.ht := by
    rcases hx_in_cU with ⟨z, hz, hTz⟩
    change c.T.symm x ∈ _
    rwa [← hTz, c.T.symm_apply_apply]

  have h_front : GeneralizedDivergenceStandalone.vert w = c.g (GeneralizedDivergenceStandalone.horiz w) := by
    rcases lt_trichotomy (GeneralizedDivergenceStandalone.vert w) (c.g (GeneralizedDivergenceStandalone.horiz w)) with h | h | h
    · have := c.mem_inside _ hw h
      rw [c.T.apply_symm_apply] at this
      exact absurd this (fun h_in => hx_not_ball (by
        have h2 : x ∉ interior Ω := hx_Omega.2
        rw [hΩ.interior_eq] at h2
        exact absurd h_in h2))
    · exact h
    · have := c.mem_outside _ hw h
      rw [c.T.apply_symm_apply] at this
      exact absurd (frontier_subset_closure hx_Omega) (Set.disjoint_left.mp c.image_upper_disjoint_closure ⟨w, ⟨hw, h⟩, c.T.apply_symm_apply x⟩)

  let T' : (GeneralizedDivergenceStandalone.EN 2) ≃ᵃⁱ[ℝ] (GeneralizedDivergenceStandalone.EN 2) := {
    toFun := fun y => c.T (y + w)
    invFun := fun y => c.T.symm y - w
    left_inv := fun y => by simp [add_sub_cancel_right]
    right_inv := fun y => by simp [sub_add_cancel]
    linear := c.T.linear
    norm_map := c.T.norm_map
    map_vadd' := fun p v => by
      change c.T (v + p + w) = c.T.linear v + c.T (p + w)
      have : v + p + w = v + (p + w) := by abel
      rw [this]
      exact c.T.map_vadd' (p + w) v
  }

  let g' : GeneralizedDivergenceStandalone.EM 2 → ℝ := fun z =>
    c.g (z + GeneralizedDivergenceStandalone.horiz w) - GeneralizedDivergenceStandalone.vert w
  have hg'_C1 : ContDiff ℝ 1 g' :=
    (c.hg.comp (contDiff_id.add contDiff_const)).sub contDiff_const

  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp
    (c.isOpen_U.inter Metric.isClosed_closedBall.isOpen_compl) x ⟨hx_in_cU, hx_not_ball⟩

  have hc'_T0 : T' 0 = x := by change c.T (0 + w) = x; rw [zero_add, c.T.apply_symm_apply]
  have h_cont := T'.continuous.continuousAt (x := 0)
  have h_nhds : Metric.ball x δ ∈ 𝓝 (T' 0) := by
    rw [hc'_T0]
    exact Metric.ball_mem_nhds x hδ_pos
  obtain ⟨r'', hr''_pos, hr''_sub⟩ := Metric.mem_nhds_iff.mp (h_cont h_nhds)

  have hg0 : g' 0 = 0 := by
    change c.g (0 + GeneralizedDivergenceStandalone.horiz w) - GeneralizedDivergenceStandalone.vert w = 0
    rw [zero_add, ← h_front, sub_self]

  obtain ⟨δ_g, hδ_g_pos, hg_bound⟩ := Metric.isOpen_iff.mp (hg'_C1.continuous.isOpen_preimage (Metric.ball (0:ℝ) (r'' / 3)) Metric.isOpen_ball) 0 (by
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, hg0, norm_zero]
    linarith)

  let r_shrink := r'' / 3
  have hr_shrink_pos : 0 < r_shrink := by
    change 0 < r'' / 3
    linarith
  let r_w := c.r - ‖GeneralizedDivergenceStandalone.horiz w‖
  let r' := min (min r_shrink δ_g) r_w
  let ht' := min r_shrink c.ht
  have hr'_pos : 0 < r' := lt_min (lt_min hr_shrink_pos hδ_g_pos) (sub_pos.mpr hw.1)
  have hht'_pos : 0 < ht' := lt_min hr_shrink_pos c.hht

  have h_cyl_sub : ∀ y ∈ GeneralizedDivergenceStandalone.cylinder g' r' ht',
      ‖y‖ < r'' ∧ y + w ∈ GeneralizedDivergenceStandalone.cylinder c.g c.r c.ht := by
    intro y ⟨hy1, hy2⟩
    have hy_g : |g' (GeneralizedDivergenceStandalone.horiz y)| < r_shrink := by
      have : ‖GeneralizedDivergenceStandalone.horiz y‖ < δ_g := by
        calc ‖GeneralizedDivergenceStandalone.horiz y‖ < r' := hy1
          _ ≤ min r_shrink δ_g := min_le_left _ _
          _ ≤ δ_g := min_le_right _ _
      have h_in_ball : GeneralizedDivergenceStandalone.horiz y ∈ Metric.ball 0 δ_g := by
        rw [Metric.mem_ball, dist_zero_right]
        exact this
      have h_g_in_ball := hg_bound h_in_ball
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h_g_in_ball
      exact h_g_in_ball
    have hy_vert : |GeneralizedDivergenceStandalone.vert y| < 2 * r_shrink := by
      have ht_le : ht' ≤ r_shrink := min_le_left _ _
      rw [abs_lt] at hy2 hy_g ⊢
      constructor
      · linarith
      · linarith
    have h_norm : ‖y‖ < r'' := by
      calc ‖y‖ ≤ ‖GeneralizedDivergenceStandalone.horiz y‖ + |GeneralizedDivergenceStandalone.vert y| := GeneralizedDivergenceStandalone.norm_toLp_le _ _
        _ < r_shrink + 2 * r_shrink := by
          apply add_lt_add
          · calc ‖GeneralizedDivergenceStandalone.horiz y‖ < r' := hy1
              _ ≤ min r_shrink δ_g := min_le_left _ _
              _ ≤ r_shrink := min_le_left _ _
          · exact hy_vert
        _ = r'' := by
          change r'' / 3 + 2 * (r'' / 3) = r''
          ring
    refine ⟨h_norm, ?_⟩
    constructor
    · calc ‖GeneralizedDivergenceStandalone.horiz (y + w)‖
        _ = ‖GeneralizedDivergenceStandalone.horiz y + GeneralizedDivergenceStandalone.horiz w‖ := rfl
        _ ≤ ‖GeneralizedDivergenceStandalone.horiz y‖ + ‖GeneralizedDivergenceStandalone.horiz w‖ := norm_add_le _ _
        _ < r' + ‖GeneralizedDivergenceStandalone.horiz w‖ := by
          exact (add_lt_add_iff_right ‖GeneralizedDivergenceStandalone.horiz w‖).mpr hy1
        _ ≤ r_w + ‖GeneralizedDivergenceStandalone.horiz w‖ := add_le_add (min_le_right _ _) le_rfl
        _ = c.r := sub_add_cancel c.r _
    · have h_vert : GeneralizedDivergenceStandalone.vert (y + w) - c.g (GeneralizedDivergenceStandalone.horiz (y + w)) =
          GeneralizedDivergenceStandalone.vert y - g' (GeneralizedDivergenceStandalone.horiz y) := by
        change GeneralizedDivergenceStandalone.vert y + GeneralizedDivergenceStandalone.vert w - c.g (GeneralizedDivergenceStandalone.horiz y + GeneralizedDivergenceStandalone.horiz w) = _
        change _ = GeneralizedDivergenceStandalone.vert y - (c.g (GeneralizedDivergenceStandalone.horiz y + GeneralizedDivergenceStandalone.horiz w) - GeneralizedDivergenceStandalone.vert w)
        ring
      rw [h_vert]
      exact hy2.trans_le (min_le_right _ _)

  let c_final : GeneralizedDivergenceStandalone.CylinderChart (Ω \ Metric.closedBall x₀ ε) := {
    T := T'
    g := g'
    r := r'
    ht := ht'
    hr := hr'_pos
    hht := hht'_pos
    hg := hg'_C1
    mem_frontier := fun y hy h_front' => by
      have h_in_U := hball_sub (hr''_sub (by rw [Metric.mem_ball, dist_zero_right]; exact (h_cyl_sub y hy).1))
      have h_front2 : GeneralizedDivergenceStandalone.vert (y + w) = c.g (GeneralizedDivergenceStandalone.horiz (y + w)) := by
        change GeneralizedDivergenceStandalone.vert y + GeneralizedDivergenceStandalone.vert w = c.g (GeneralizedDivergenceStandalone.horiz y + GeneralizedDivergenceStandalone.horiz w)
        change GeneralizedDivergenceStandalone.vert y = c.g (GeneralizedDivergenceStandalone.horiz y + GeneralizedDivergenceStandalone.horiz w) - GeneralizedDivergenceStandalone.vert w at h_front'
        linarith
      have h_Ty : T' y = c.T (y + w) := rfl
      rw [frontier_diff_closedBall_of_isOpen Ω hΩ x₀ ε hε h_subset, h_Ty]
      exact Or.inl (c.mem_frontier (y + w) (h_cyl_sub y hy).2 h_front2)
    mem_inside := fun y hy h_inside' => by
      have h_in_U := hball_sub (hr''_sub (by rw [Metric.mem_ball, dist_zero_right]; exact (h_cyl_sub y hy).1))
      have h_inside : GeneralizedDivergenceStandalone.vert (y + w) < c.g (GeneralizedDivergenceStandalone.horiz (y + w)) := by
        change GeneralizedDivergenceStandalone.vert y + GeneralizedDivergenceStandalone.vert w < c.g (GeneralizedDivergenceStandalone.horiz y + GeneralizedDivergenceStandalone.horiz w)
        change GeneralizedDivergenceStandalone.vert y < c.g (GeneralizedDivergenceStandalone.horiz y + GeneralizedDivergenceStandalone.horiz w) - GeneralizedDivergenceStandalone.vert w at h_inside'
        linarith
      have h_Ty : T' y = c.T (y + w) := rfl
      rw [h_Ty]
      exact ⟨c.mem_inside (y + w) (h_cyl_sub y hy).2 h_inside, h_in_U.2⟩
    mem_outside := fun y hy h_outside' h_in_diff => by
      have h_outside : c.g (GeneralizedDivergenceStandalone.horiz (y + w)) < GeneralizedDivergenceStandalone.vert (y + w) := by
        change c.g (GeneralizedDivergenceStandalone.horiz y + GeneralizedDivergenceStandalone.horiz w) < GeneralizedDivergenceStandalone.vert y + GeneralizedDivergenceStandalone.vert w
        change c.g (GeneralizedDivergenceStandalone.horiz y + GeneralizedDivergenceStandalone.horiz w) - GeneralizedDivergenceStandalone.vert w < GeneralizedDivergenceStandalone.vert y at h_outside'
        linarith
      have h_Ty : T' y = c.T (y + w) := rfl
      have h_in_Omega : c.T (y + w) ∈ Ω := by
        have := h_in_diff.1
        rwa [← h_Ty]
      exact c.mem_outside (y + w) (h_cyl_sub y hy).2 h_outside h_in_Omega
  }
  use c_final
  rw [← hc'_T0]
  refine ⟨0, ?_, rfl⟩
  constructor
  · calc ‖GeneralizedDivergenceStandalone.horiz 0‖ = ‖(0 : GeneralizedDivergenceStandalone.EM 2)‖ := rfl
      _ = 0 := norm_zero
      _ < r' := hr'_pos
  · calc |GeneralizedDivergenceStandalone.vert 0 - c_final.g (GeneralizedDivergenceStandalone.horiz 0)|
      _ = |0 - g' 0| := rfl
      _ = 0 := by rw [hg0, sub_zero, abs_zero]
      _ < ht' := hht'_pos

private lemma hasC1Boundary_diff_closedBall_sphere
    (Ω : Set (GeneralizedDivergenceStandalone.EN 2))
    (hΩ : IsOpen Ω)
    (x₀ : GeneralizedDivergenceStandalone.EN 2) (ε : ℝ) (hε : 0 < ε)
    (h_subset : Metric.closedBall x₀ ε ⊆ Ω)
    (x : GeneralizedDivergenceStandalone.EN 2)
    (hx_sphere : x ∈ Metric.sphere x₀ ε) :
    ∃ c : GeneralizedDivergenceStandalone.CylinderChart (Ω \ Metric.closedBall x₀ ε), x ∈ c.U := by
  have norm_x_sub : ‖x₀ - x‖ = ε := by
    rw [norm_sub_rev]
    rwa [Metric.mem_sphere, dist_eq_norm] at hx_sphere

  rcases exists_isometry_map_standard_basis ε hε (x₀ - x) norm_x_sub
    with ⟨L, hL_eq⟩

  let T : (GeneralizedDivergenceStandalone.EN 2) ≃ᵃⁱ[ℝ] (GeneralizedDivergenceStandalone.EN 2) :=
    { toFun := fun y => x + L y,
      invFun := fun y => L.symm (y - x),
      left_inv := fun y => by simp,
      right_inv := fun y => by simp,
      linear := L.toLinearEquiv,
      norm_map := L.norm_map,
      map_vadd' := fun p v => by simp [map_add]; abel }

  rcases exists_smooth_ball_cap_inner_extension ε hε with ⟨g, hg_C1, hg_eq⟩

  have h_norm_T : ∀ y : GeneralizedDivergenceStandalone.EN 2,
      ‖T y - x₀‖^2 = ‖GeneralizedDivergenceStandalone.horiz y‖^2 +
        (ε - GeneralizedDivergenceStandalone.vert y)^2 := by
    intro y
    have h1 : T y - x₀ = -((x₀ - x) + L (-y)) := by
      change x + L y - x₀ = -((x₀ - x) + L (-y))
      have : L (-y) = -(L y) := map_neg L y
      rw [this]
      abel
    rw [h1, norm_neg]
    have h2 := norm_T_sq_eq_horiz_vert_inner ε hε (x₀ - x) L hL_eq (-y)
    have h3 : GeneralizedDivergenceStandalone.horiz (-y) = -GeneralizedDivergenceStandalone.horiz y := rfl
    have h4 : GeneralizedDivergenceStandalone.vert (-y) = -GeneralizedDivergenceStandalone.vert y := rfl
    rw [h3, h4, norm_neg] at h2
    have h_vert_eq : -GeneralizedDivergenceStandalone.vert y + ε = ε - GeneralizedDivergenceStandalone.vert y := by ring
    rw [h_vert_eq] at h2
    exact h2

  have hT0_in_Ω : T 0 ∈ Ω := by
    change x + L 0 ∈ Ω
    rw [map_zero, add_zero]
    exact h_subset (Metric.sphere_subset_closedBall hx_sphere)

  obtain ⟨r_omega, hr_omega_pos, h_omega_sub⟩ := Metric.isOpen_iff.mp hΩ (T 0) hT0_in_Ω
  have hg0 : g 0 = 0 := by
    have : ‖(0 : GeneralizedDivergenceStandalone.EM 2)‖ < ε / 2 := by simp [half_pos hε]
    rw [hg_eq 0 this]
    simp [Real.sqrt_sq hε.le]

  obtain ⟨δ_g, hδ_g_pos, hg_bound⟩ := Metric.isOpen_iff.mp (hg_C1.continuous.isOpen_preimage (Metric.ball (0:ℝ) (r_omega / 3)) Metric.isOpen_ball) 0 (by
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, hg0, norm_zero]
    linarith)

  let r := min (ε / 2) (min (r_omega / 3) δ_g)
  let ht := min (ε / 2) (r_omega / 3)
  have hr_pos : 0 < r := lt_min (half_pos hε) (lt_min (by linarith) hδ_g_pos)
  have hht_pos : 0 < ht := lt_min (half_pos hε) (by linarith)

  have h_T_sub : ∀ y ∈ GeneralizedDivergenceStandalone.cylinder g r ht, T y ∈ Ω := by
    intro y ⟨hy1, hy2⟩
    have hy_g : |g (GeneralizedDivergenceStandalone.horiz y)| < r_omega / 3 := by
      have h_horiz : ‖GeneralizedDivergenceStandalone.horiz y‖ < δ_g := by
        calc ‖GeneralizedDivergenceStandalone.horiz y‖ < r := hy1
          _ ≤ min (r_omega / 3) δ_g := min_le_right _ _
          _ ≤ δ_g := min_le_right _ _
      have h_in_ball : GeneralizedDivergenceStandalone.horiz y ∈ Metric.ball 0 δ_g := by
        rw [Metric.mem_ball, dist_zero_right]
        exact h_horiz
      have h_g_in_ball := hg_bound h_in_ball
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h_g_in_ball
      exact h_g_in_ball
    have hy_vert : |GeneralizedDivergenceStandalone.vert y| < 2 * (r_omega / 3) := by
      have ht_le : ht ≤ r_omega / 3 := min_le_right _ _
      rw [abs_lt] at hy2 hy_g ⊢
      constructor
      · linarith
      · linarith
    have h_norm : ‖y‖ < r_omega := by
      calc ‖y‖ ≤ ‖GeneralizedDivergenceStandalone.horiz y‖ + |GeneralizedDivergenceStandalone.vert y| := GeneralizedDivergenceStandalone.norm_toLp_le _ _
        _ < r_omega / 3 + 2 * (r_omega / 3) := by
          apply add_lt_add
          · calc ‖GeneralizedDivergenceStandalone.horiz y‖ < r := hy1
              _ ≤ min (r_omega / 3) δ_g := min_le_right _ _
              _ ≤ r_omega / 3 := min_le_left _ _
          · exact hy_vert
        _ = r_omega := by ring
    apply h_omega_sub
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖T y - T 0‖ < r_omega
    have : T y - T 0 = L y := by
      change x + L y - (x + L 0) = L y
      simp
    rw [this, L.norm_map]
    exact h_norm

  let c : GeneralizedDivergenceStandalone.CylinderChart (Ω \ Metric.closedBall x₀ ε) := {
    T := T
    g := g
    r := r
    ht := ht
    hr := hr_pos
    hht := hht_pos
    hg := hg_C1
    mem_frontier := fun y hy h_graph => by
      have hy_norm : ‖GeneralizedDivergenceStandalone.horiz y‖ < ε / 2 := hy.1.trans_le (min_le_left _ _)
      have h_vert : GeneralizedDivergenceStandalone.vert y = ε - Real.sqrt (ε^2 - ‖GeneralizedDivergenceStandalone.horiz y‖^2) := by
        rw [h_graph, hg_eq (GeneralizedDivergenceStandalone.horiz y) hy_norm]
      have h_Ty_sq : ‖T y - x₀‖^2 = ε^2 := by
        rw [h_norm_T y, h_vert]
        have hnn : 0 ≤ ε ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2 := by
          nlinarith [norm_nonneg (GeneralizedDivergenceStandalone.horiz y), half_lt_self hε]
        have : (ε - (ε - Real.sqrt (ε ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2)))^2 =
               (Real.sqrt (ε ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2))^2 := by ring
        rw [this, Real.sq_sqrt hnn]
        ring
      have h_Ty : ‖T y - x₀‖ = ε := by
        have := congr_arg Real.sqrt h_Ty_sq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε.le] at this
      rw [frontier_diff_closedBall_of_isOpen Ω hΩ x₀ ε hε h_subset]
      have h_dist : dist (T y) x₀ = ε := by
        rw [dist_eq_norm]
        exact h_Ty
      exact Or.inr (by rwa [Metric.mem_sphere])
    mem_inside := fun y hy h_inside => by
      have hy_norm : ‖GeneralizedDivergenceStandalone.horiz y‖ < ε / 2 := hy.1.trans_le (min_le_left _ _)
      have h_vert_lt : GeneralizedDivergenceStandalone.vert y < ε - Real.sqrt (ε^2 - ‖GeneralizedDivergenceStandalone.horiz y‖^2) := by
        calc GeneralizedDivergenceStandalone.vert y < g (GeneralizedDivergenceStandalone.horiz y) := h_inside
             _ = ε - Real.sqrt (ε^2 - ‖GeneralizedDivergenceStandalone.horiz y‖^2) := hg_eq (GeneralizedDivergenceStandalone.horiz y) hy_norm
      have h_Ty_sq_gt : ‖T y - x₀‖^2 > ε^2 := by
        rw [h_norm_T y]
        have hnn : 0 ≤ ε ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2 := by
          nlinarith [norm_nonneg (GeneralizedDivergenceStandalone.horiz y), half_lt_self hε]
        have h1 : ε - GeneralizedDivergenceStandalone.vert y > Real.sqrt (ε ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2) := by linarith
        have h2 : Real.sqrt (ε ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2) ≥ 0 := Real.sqrt_nonneg _
        have h3 : (Real.sqrt (ε ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2))^2 < (ε - GeneralizedDivergenceStandalone.vert y)^2 :=
          sq_lt_sq.mpr (by rwa [abs_of_nonneg h2, abs_of_pos (h2.trans_lt h1)])
        linarith [Real.sq_sqrt hnn]
      have h_Ty_gt : ‖T y - x₀‖ > ε := by
        have := Real.sqrt_lt_sqrt (sq_nonneg ε) h_Ty_sq_gt
        rwa [Real.sqrt_sq hε.le, Real.sqrt_sq (norm_nonneg _)] at this
      have h_not_in_ball : T y ∉ Metric.closedBall x₀ ε := fun h_in => by
        rw [Metric.mem_closedBall, dist_eq_norm] at h_in
        exact not_le_of_gt h_Ty_gt h_in
      exact ⟨h_T_sub y hy, h_not_in_ball⟩
    mem_outside := fun y hy h_outside h_in_diff => by
      have hy_norm : ‖GeneralizedDivergenceStandalone.horiz y‖ < ε / 2 := hy.1.trans_le (min_le_left _ _)
      have h_vert_gt : GeneralizedDivergenceStandalone.vert y > ε - Real.sqrt (ε^2 - ‖GeneralizedDivergenceStandalone.horiz y‖^2) := by
        calc GeneralizedDivergenceStandalone.vert y > g (GeneralizedDivergenceStandalone.horiz y) := h_outside
             _ = ε - Real.sqrt (ε^2 - ‖GeneralizedDivergenceStandalone.horiz y‖^2) := hg_eq (GeneralizedDivergenceStandalone.horiz y) hy_norm
      have h_Ty_sq_lt : ‖T y - x₀‖^2 < ε^2 := by
        rw [h_norm_T y]
        have hnn : 0 ≤ ε ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2 := by
          nlinarith [norm_nonneg (GeneralizedDivergenceStandalone.horiz y), half_lt_self hε]
        have h_abs_lt : |ε - GeneralizedDivergenceStandalone.vert y| < Real.sqrt (ε ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2) := by
          have : GeneralizedDivergenceStandalone.vert y - g (GeneralizedDivergenceStandalone.horiz y) > 0 := sub_pos.mpr h_outside
          have hy_ht : GeneralizedDivergenceStandalone.vert y - g (GeneralizedDivergenceStandalone.horiz y) < ε / 2 := by
            calc GeneralizedDivergenceStandalone.vert y - g (GeneralizedDivergenceStandalone.horiz y) ≤ |GeneralizedDivergenceStandalone.vert y - g (GeneralizedDivergenceStandalone.horiz y)| := le_abs_self _
              _ < ht := hy.2
              _ ≤ ε / 2 := min_le_left _ _
          rw [abs_lt]
          have h_g_eq : g (GeneralizedDivergenceStandalone.horiz y) = ε - Real.sqrt (ε^2 - ‖GeneralizedDivergenceStandalone.horiz y‖^2) := hg_eq _ hy_norm
          have h_sqrt_gt : Real.sqrt (ε^2 - ‖GeneralizedDivergenceStandalone.horiz y‖^2) > ε / 2 := by
            have h_step1 : Real.sqrt (ε^2 - (ε/2)^2) < Real.sqrt (ε^2 - ‖GeneralizedDivergenceStandalone.horiz y‖^2) := by
              apply Real.sqrt_lt_sqrt
              · nlinarith
              · have h_nonneg : 0 ≤ ‖GeneralizedDivergenceStandalone.horiz y‖ := norm_nonneg _
                have h_sq_lt : ‖GeneralizedDivergenceStandalone.horiz y‖^2 < (ε/2)^2 := by nlinarith
                linarith
            have h_step2 : Real.sqrt (ε^2 - (ε/2)^2) = Real.sqrt (3 * ε^2 / 4) := by ring_nf
            have h_step3 : ε / 2 < Real.sqrt (3 * ε^2 / 4) := by
              have h_lt : (ε/2)^2 < 3 * ε^2 / 4 := by nlinarith
              have := Real.sqrt_lt_sqrt (sq_nonneg (ε/2)) h_lt
              rwa [Real.sqrt_sq (half_pos hε).le] at this
            linarith
          constructor
          · have h_lower1 : - (ε / 2) < ε - GeneralizedDivergenceStandalone.vert y := by linarith
            have h_lower2 : - Real.sqrt (ε^2 - ‖GeneralizedDivergenceStandalone.horiz y‖^2) < - (ε / 2) := by linarith
            linarith
          · linarith
        have h_abs_lt2 : |ε - GeneralizedDivergenceStandalone.vert y| < |Real.sqrt (ε ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2)| := by
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          exact h_abs_lt
        have h3 : (ε - GeneralizedDivergenceStandalone.vert y)^2 < (Real.sqrt (ε ^ 2 - ‖GeneralizedDivergenceStandalone.horiz y‖ ^ 2))^2 :=
          sq_lt_sq.mpr h_abs_lt2
        linarith [Real.sq_sqrt hnn]
      have h_Ty_lt : ‖T y - x₀‖ < ε := by
        have := Real.sqrt_lt_sqrt (sq_nonneg _) h_Ty_sq_lt
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε.le] at this
      have h_in_ball : T y ∈ Metric.closedBall x₀ ε := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact h_Ty_lt.le
      exact h_in_diff.2 h_in_ball
  }
  have hT0 : T 0 = x := by
    change x + L 0 = x
    simp
  use c
  rw [← hT0]
  exact ⟨0, by
    constructor
    · calc ‖GeneralizedDivergenceStandalone.horiz 0‖ = ‖(0 : GeneralizedDivergenceStandalone.EM 2)‖ := rfl
        _ = 0 := norm_zero
        _ < r := hr_pos
    · calc |GeneralizedDivergenceStandalone.vert 0 - g (GeneralizedDivergenceStandalone.horiz 0)|
        _ = |0 - g 0| := rfl
        _ = 0 := by rw [hg0, sub_zero, abs_zero]
        _ < ht := hht_pos
  , rfl⟩

private lemma hasC1Boundary_diff_closedBall_EN2
    (Ω : Set (GeneralizedDivergenceStandalone.EN 2))
    (hΩ : IsOpen Ω)
    (x₀ : GeneralizedDivergenceStandalone.EN 2) (ε : ℝ) (hε : 0 < ε)
    (h_subset : Metric.closedBall x₀ ε ⊆ Ω)
    (h_c1 : GeneralizedDivergenceStandalone.HasC1Boundary Ω) :
    GeneralizedDivergenceStandalone.HasC1Boundary (Ω \ Metric.closedBall x₀ ε) := by
  intro x hx
  rw [frontier_diff_closedBall_of_isOpen Ω hΩ x₀ ε hε h_subset] at hx
  rcases hx with hx_Omega | hx_sphere
  · exact hasC1Boundary_diff_closedBall_omega Ω hΩ x₀ ε hε h_subset h_c1 x hx_Omega
  · exact hasC1Boundary_diff_closedBall_sphere Ω hΩ x₀ ε hε h_subset x hx_sphere

/-- Removing a closed ball contained in an open domain preserves a C¹
boundary. The proof is transported through the product model used by the
generalized divergence theorem. -/
theorem hasC1Boundary_diff_closedBall {Ω : Set E} (hΩ : IsOpen Ω)
    (x₀ : E) (ε : ℝ) (hε : 0 < ε)
    (h_subset : Metric.closedBall x₀ ε ⊆ Ω) (h_c1 : HasC1Boundary Ω) :
    HasC1Boundary (Ω \ Metric.closedBall x₀ ε) := by
  have himage_closedBall :
      E_to_EN2 '' Metric.closedBall x₀ ε =
        Metric.closedBall (E_to_EN2 x₀) ε := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Metric.mem_closedBall] at hz ⊢
      simpa using hz
    · intro hy
      refine ⟨E_to_EN2.symm y, ?_, E_to_EN2.apply_symm_apply y⟩
      rw [Metric.mem_closedBall] at hy ⊢
      calc
        dist (E_to_EN2.symm y) x₀ =
            dist (E_to_EN2 (E_to_EN2.symm y)) (E_to_EN2 x₀) :=
          (E_to_EN2.isometry.dist_eq _ _).symm
        _ = dist y (E_to_EN2 x₀) := by rw [E_to_EN2.apply_symm_apply]
        _ ≤ ε := hy
  have himage_diff :
      E_to_EN2 '' (Ω \ Metric.closedBall x₀ ε) =
        (E_to_EN2 '' Ω) \ Metric.closedBall (E_to_EN2 x₀) ε := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzΩ, hzball⟩, rfl⟩
      refine ⟨Set.mem_image_of_mem E_to_EN2 hzΩ, ?_⟩
      intro hball
      have : E_to_EN2 z ∈ E_to_EN2 '' Metric.closedBall x₀ ε := by
        rwa [himage_closedBall]
      obtain ⟨w, hw, hw_eq⟩ := this
      exact hzball (E_to_EN2.injective hw_eq ▸ hw)
    · rintro ⟨⟨z, hzΩ, rfl⟩, hzball⟩
      refine ⟨z, ⟨hzΩ, ?_⟩, rfl⟩
      intro hball
      exact hzball (himage_closedBall ▸ Set.mem_image_of_mem E_to_EN2 hball)
  have hsubset_image :
      Metric.closedBall (E_to_EN2 x₀) ε ⊆ E_to_EN2 '' Ω := by
    rw [← himage_closedBall]
    exact Set.image_mono h_subset
  unfold HasC1Boundary at h_c1 ⊢
  rw [himage_diff]
  exact hasC1Boundary_diff_closedBall_EN2 (E_to_EN2 '' Ω)
    (isOpen_image hΩ) (E_to_EN2 x₀) ε hε hsubset_image h_c1

private lemma hasC1Boundary_ball_translated_EN2
    (x₀ : GeneralizedDivergenceStandalone.EN 2) (r : ℝ) (hr : 0 < r) :
    GeneralizedDivergenceStandalone.HasC1Boundary (Metric.ball x₀ r) := by
  intro y hy
  rw [frontier_ball x₀ hr.ne'] at hy
  have h_y_sub : y - x₀ ∈ frontier
      (Metric.ball (0 : GeneralizedDivergenceStandalone.EN 2) r) := by
    rw [frontier_ball 0 hr.ne', mem_sphere_zero_iff_norm]
    exact mem_sphere_iff_norm.mp hy
  obtain ⟨c, hc⟩ := hasC1Boundary_ball_EN2 r hr (y - x₀) h_y_sub
  let c' : GeneralizedDivergenceStandalone.CylinderChart (Metric.ball x₀ r) := {
    T := {
      toFun := fun z => x₀ + c.T z
      invFun := fun z => c.T.symm (z - x₀)
      left_inv := fun z => by
        change c.T.symm (x₀ + c.T z - x₀) = z
        rw [add_sub_cancel_left]
        exact c.T.symm_apply_apply z
      right_inv := fun z => by
        change x₀ + c.T (c.T.symm (z - x₀)) = z
        rw [c.T.apply_symm_apply]
        abel
      linear := c.T.linear
      norm_map := c.T.norm_map
      map_vadd' := fun p v => by
        have h_vadd : c.T (v +ᵥ p) = c.T.linear v +ᵥ c.T p :=
          c.T.map_vadd' p v
        change x₀ + c.T (v +ᵥ p) = c.T.linear v +ᵥ (x₀ + c.T p)
        rw [h_vadd]
        change x₀ + (c.T.linear v + c.T p) = c.T.linear v + (x₀ + c.T p)
        abel
    }
    g := c.g
    r := c.r
    ht := c.ht
    hr := c.hr
    hht := c.hht
    hg := c.hg
    mem_frontier := fun z hz h_graph => by
      have h1 := c.mem_frontier z hz h_graph
      rw [frontier_ball 0 hr.ne', mem_sphere_zero_iff_norm] at h1
      rw [frontier_ball x₀ hr.ne', mem_sphere_iff_norm]
      change ‖x₀ + c.T z - x₀‖ = r
      rw [add_sub_cancel_left]
      exact h1
    mem_inside := fun z hz h_inside => by
      have h1 := c.mem_inside z hz h_inside
      rw [Metric.mem_ball, dist_zero_right] at h1
      rw [Metric.mem_ball, dist_eq_norm]
      change ‖x₀ + c.T z - x₀‖ < r
      rw [add_sub_cancel_left]
      exact h1
    mem_outside := fun z hz h_outside => by
      have h1 := c.mem_outside z hz h_outside
      rw [Metric.mem_ball, dist_zero_right] at h1
      rw [Metric.mem_ball, dist_eq_norm]
      change ¬(‖x₀ + c.T z - x₀‖ < r)
      rw [add_sub_cancel_left]
      exact h1
  }
  refine ⟨c', ?_⟩
  change y ∈ c'.T '' _
  rw [Set.mem_image]
  rcases hc with ⟨z, hz1, hz2⟩
  refine ⟨z, hz1, ?_⟩
  change x₀ + c.T z = y
  rw [hz2]
  abel

/-- Every nonempty Euclidean ball in the canonical PDE space has a C¹
boundary. -/
theorem hasC1Boundary_ball (x₀ : E) (r : ℝ) (hr : 0 < r) :
    HasC1Boundary (Metric.ball x₀ r) := by
  unfold HasC1Boundary
  rw [image_ball_E_to_EN2]
  exact hasC1Boundary_ball_translated_EN2 (E_to_EN2 x₀) r hr

end PDEDomain
