import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PDE.FunctionSpaces.SobolevSpace.LpFunctionSpaces

/-!
# `L²(U)` is infinite-dimensional for nonempty open `U ⊆ ℝᵈ`

`not_finiteDimensional_L2`: for `U` open and nonempty, `L²(U) = Lp ℝ 2 (μU d U)` is not
finite-dimensional.  The normalized indicators of the countably many disjoint open annuli
`B(x, r/2ⁿ⁺¹) \ B̄(x, r/2ⁿ⁺²)` around a point `x ∈ U` (with `B(x, r) ⊆ U`) form an infinite
orthonormal family, which is linearly independent.

This is the infinitude input of every eigenfunction expansion on a domain (e.g. the Galerkin
eigenbasis `exists_eigenbasis`, via the abstract Hilbert–Schmidt theorem
`CompactSymmetric.exists_hilbertBasis_eigenvectors`).
-/

open MeasureTheory ENNReal Filter Topology NNReal Metric

variable {d : ℕ+}

/-- For `U` open and nonempty, `L²(U)` is infinite-dimensional: the normalized indicators
of countably many disjoint open annuli around a point of `U` form an infinite orthonormal
family. -/
theorem not_finiteDimensional_L2 {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (μU d U)) := by
  obtain ⟨x, hxU⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  -- disjoint open annuli inside `ball x r`
  set A : ℕ → Set (Fin d → ℝ) := fun n =>
    Metric.ball x (r / 2^(n+1)) \ Metric.closedBall x (r / 2^(n+2)) with hA
  have hAopen : ∀ n, IsOpen (A n) := fun n =>
    Metric.isOpen_ball.sdiff isClosed_closedBall
  have hAball : ∀ n, A n ⊆ Metric.ball x r := by
    intro n
    refine Set.sdiff_subset.trans (Metric.ball_subset_ball ?_)
    refine div_le_self hr.le ?_
    exact one_le_pow₀ (by norm_num)
  have hAsub : ∀ n, A n ⊆ U := fun n => (hAball n).trans hball
  have hAne : ∀ n, (A n).Nonempty := by
    intro n
    set i₀ : Fin d := ⟨0, d.pos⟩
    set c : ℝ := 3 * r / 2^(n+3) with hc
    have hcpos : 0 < c := by
      rw [hc]
      positivity
    have hdist : dist (x + c • Pi.single i₀ (1:ℝ)) x = c := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Pi.norm_single, norm_one, mul_one,
        Real.norm_eq_abs, abs_of_pos hcpos]
    have hlt : c < r / 2^(n+1) := by
      rw [lt_div_iff₀ (by positivity : (0:ℝ) < 2^(n+1)), hc, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity : (0:ℝ) < 2^(n+3))]
      have hexp : (2:ℝ)^(n+3) = 4 * 2^(n+1) := by
        have h : n + 3 = (n+1) + 2 := by omega
        rw [h, pow_add]
        ring
      rw [hexp]
      nlinarith [mul_pos hr (pow_pos (by norm_num : (0:ℝ) < 2) (n+1))]
    have hgt : r / 2^(n+2) < c := by
      rw [hc, lt_div_iff₀ (by positivity : (0:ℝ) < 2^(n+3)), div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity : (0:ℝ) < 2^(n+2))]
      have hexp2 : (2:ℝ)^(n+3) = 2 * 2^(n+2) := by
        have h : n + 3 = (n+2) + 1 := by omega
        rw [h, pow_succ]
        ring
      rw [hexp2]
      nlinarith [mul_pos hr (pow_pos (by norm_num : (0:ℝ) < 2) (n+2))]
    refine ⟨x + c • Pi.single i₀ (1:ℝ), ⟨?_, ?_⟩⟩
    · rw [Metric.mem_ball, hdist]
      exact hlt
    · rw [Metric.mem_closedBall, hdist]
      exact not_le.mpr hgt
  have hkey : ∀ m n, m < n → ∀ y, y ∈ A m → y ∈ A n → False := by
    intro m n hmn y hym hyn
    obtain ⟨_hy1, hy2⟩ := hym
    obtain ⟨hy3, _hy4⟩ := hyn
    rw [Metric.mem_ball] at hy3
    rw [Metric.mem_closedBall] at hy2
    push Not at hy2
    have hle : r / 2^(n+1) ≤ r / 2^(m+2) := by
      have hp2 : (2:ℝ)^(m+2) ≤ 2^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      gcongr
    linarith
  have hAdisj : ∀ m n, m ≠ n → ∀ y, y ∈ A m → y ∈ A n → False := by
    intro m n hmn y hym hyn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hkey m n h y hym hyn
    · exact hkey n m h y hyn hym
  have hAmeas : ∀ n, MeasurableSet (A n) := fun n => (hAopen n).measurableSet
  have hApos : ∀ n, 0 < μU d U (A n) := by
    intro n
    have h1 : μU d U (A n) = volume (A n ∩ U) := by
      rw [μU, Measure.restrict_apply (hAmeas n)]
    rw [h1, Set.inter_eq_self_of_subset_left (hAsub n)]
    exact (hAopen n).measure_pos volume (hAne n)
  have hAfin : ∀ n, μU d U (A n) ≠ ⊤ := by
    intro n
    have h1 : μU d U (A n) = volume (A n ∩ U) := by
      rw [μU, Measure.restrict_apply (hAmeas n)]
    rw [h1]
    refine (lt_of_le_of_lt (measure_mono ?_) (measure_ball_lt_top (x := x) (r := r))).ne
    exact Set.inter_subset_left.trans (hAball n)
  -- the indicator classes
  set eind : ℕ → Lp ℝ 2 (μU d U) := fun n =>
    indicatorConstLp 2 (hAmeas n) (hAfin n) (1:ℝ) with heind
  have he_ne : ∀ n, eind n ≠ 0 := by
    intro n h0
    have hnorm : ‖eind n‖ = ‖(1:ℝ)‖ * (μU d U (A n)).toReal ^ (1/(2:ℝ≥0∞).toReal) :=
      norm_indicatorConstLp (by norm_num) (by norm_num)
    rw [h0, norm_zero, norm_one, one_mul] at hnorm
    have hposR : 0 < (μU d U (A n)).toReal ^ (1/(2:ℝ≥0∞).toReal) :=
      Real.rpow_pos_of_pos (ENNReal.toReal_pos (hApos n).ne' (hAfin n)) _
    linarith
  have he_orth : ∀ m n, m ≠ n → (inner ℝ (eind m) (eind n) : ℝ) = 0 := by
    intro m n hmn
    rw [L2.inner_def]
    have hcm : ⇑(eind m) =ᵐ[μU d U] (A m).indicator fun _ => (1:ℝ) := by
      simp only [heind]
      exact indicatorConstLp_coeFn
    have hcn : ⇑(eind n) =ᵐ[μU d U] (A n).indicator fun _ => (1:ℝ) := by
      simp only [heind]
      exact indicatorConstLp_coeFn
    have hint : (fun t => (inner ℝ ((eind m) t) ((eind n) t) : ℝ))
        =ᵐ[μU d U] fun _ => (0:ℝ) := by
      filter_upwards [hcm, hcn] with t h1 h2
      rw [RCLike.inner_apply, RCLike.conj_to_real, h1, h2]
      by_cases htm : t ∈ A m
      · have htn : t ∉ A n := fun htn => hAdisj m n hmn t htm htn
        rw [Set.indicator_of_notMem htn]
        simp
      · rw [Set.indicator_of_notMem htm]
        simp
    rw [integral_congr_ae hint]
    simp
  intro hfd
  haveI := hfd
  set uon : ℕ → Lp ℝ 2 (μU d U) := fun n => (‖eind n‖⁻¹ : ℝ) • eind n with huon
  have hu_on : Orthonormal ℝ uon := by
    constructor
    · intro n
      simp only [huon]
      exact norm_smul_inv_norm (he_ne n)
    · intro m n hmn
      simp only [huon]
      rw [real_inner_smul_left, real_inner_smul_right, he_orth m n hmn]
      ring
  exact Module.Finite.not_linearIndependent_of_infinite uon hu_on.linearIndependent
