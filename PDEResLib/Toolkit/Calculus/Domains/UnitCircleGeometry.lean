import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Elementary geometry of the unit circle and of spheres

Companion to `pde_latex/PDE/Background/CalculusMeasureTheory/`.  Small reusable facts used when
a planar dynamical system is studied in polar coordinates:

* `Real.exists_cos_eq_and_sin_eq` — every point of the unit circle `a² + b² = 1` is
  `(cos θ, sin θ)` for some angle `θ` (polar angle);
* `EuclideanSpace.norm_fin_two_eq_sqrt` — `‖p‖ = √(p₀² + p₁²)` on `ℝ²`;
* `EuclideanSpace.unitCircle_fin_two_eq_sphere` — `{q : q₀² + q₁² = 1}` is the unit sphere of `ℝ²`;
* `Metric.infDist_sphere_zero` — in a real normed space the distance from `p` to the sphere of
  radius `r` about the origin is `|‖p‖ − r|`;
* `EuclideanSpace.infDist_unitCircle_fin_two` — in `ℝ²`, `dist((a, b), Γ) = |√(a² + b²) − 1|`
  for the unit circle `Γ`; `EuclideanSpace.infDist_unitCircle_fin_two_vec` is the same identity
  for the point `!₂[a, b]` built from coordinates;
* `Real.abs_sqrt_sub_one_mul`, `Real.abs_sqrt_sub_one_le`, `Real.div_le_abs_sqrt_sub_one` — the
  radial distance `|√R − 1|` versus `|R − 1|`: `|√R − 1| (√R + 1) = |R − 1|`, hence
  `|√R − 1| ≤ |R − 1|` and `|R − 1| / (√(1 + c) + 1) ≤ |√R − 1|` when `R ≤ 1 + c`.
-/

open Set

/-- **Polar angle.** A point `(a, b)` of the unit circle is `(cos θ, sin θ)` for some `θ`. -/
theorem Real.exists_cos_eq_and_sin_eq {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  set z : ℂ := ⟨a, b⟩ with hz
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, show a * a + b * b = 1 by nlinarith]
    exact Real.sqrt_one
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  refine ⟨Complex.arg z, ?_, ?_⟩
  · rw [Complex.cos_arg hz0, hnorm]; simp [hz]
  · rw [Complex.sin_arg, hnorm]; simp [hz]

/-- The Euclidean norm on `ℝ²` in coordinates. -/
theorem EuclideanSpace.norm_fin_two_eq_sqrt (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- The unit circle `{q : q₀² + q₁² = 1}` of `ℝ²` is the unit sphere about the origin. -/
theorem EuclideanSpace.unitCircle_fin_two_eq_sphere :
    {q : EuclideanSpace ℝ (Fin 2) | q 0 ^ 2 + q 1 ^ 2 = 1} = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext q
  simp only [mem_ofPred_eq, mem_sphere_iff_norm, sub_zero, EuclideanSpace.norm_fin_two_eq_sqrt,
    Real.sqrt_eq_one]

/-- **Distance to a sphere.** In a nontrivial real normed space, the distance from `p` to the
sphere `{‖x‖ = r}` (`r ≥ 0`) is `|‖p‖ − r|`. -/
theorem Metric.infDist_sphere_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (p : E) {r : ℝ} (hr : 0 ≤ r) :
    Metric.infDist p (Metric.sphere (0 : E) r) = |‖p‖ - r| := by
  obtain ⟨x, hx⟩ := exists_norm_eq E hr
  have hxs : x ∈ Metric.sphere (0 : E) r := by simpa using hx
  have hne : (Metric.sphere (0 : E) r).Nonempty := ⟨x, hxs⟩
  apply le_antisymm
  · by_cases hp : p = 0
    · subst hp
      calc Metric.infDist (0 : E) (Metric.sphere 0 r) ≤ dist 0 x := Metric.infDist_le_dist_of_mem hxs
        _ = |‖(0 : E)‖ - r| := by rw [dist_comm, dist_zero_right, hx, norm_zero, zero_sub, abs_neg,
            abs_of_nonneg hr]
    · have hp0 : 0 < ‖p‖ := norm_pos_iff.2 hp
      have hq : (r / ‖p‖) • p ∈ Metric.sphere (0 : E) r := by
        rw [mem_sphere_iff_norm, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          div_mul_cancel₀ _ hp0.ne']
      calc Metric.infDist p (Metric.sphere 0 r) ≤ dist p ((r / ‖p‖) • p) :=
            Metric.infDist_le_dist_of_mem hq
        _ = |‖p‖ - r| := by
          rw [dist_eq_norm, show p - (r / ‖p‖) • p = (1 - r / ‖p‖) • p by rw [sub_smul, one_smul],
            norm_smul, Real.norm_eq_abs, show |1 - r / ‖p‖| * ‖p‖ = |(1 - r / ‖p‖) * ‖p‖| by
              rw [abs_mul, abs_of_pos hp0]]
          congr 1
          field_simp
  · rw [Metric.le_infDist hne]
    intro y hy
    rw [mem_sphere_iff_norm, sub_zero] at hy
    rw [dist_eq_norm, ← hy]
    exact abs_norm_sub_norm_le p y

/-- **Distance to the unit circle in `ℝ²`**: `dist((a, b), Γ) = |√(a² + b²) − 1|`. -/
theorem EuclideanSpace.infDist_unitCircle_fin_two (p : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist p {q : EuclideanSpace ℝ (Fin 2) | q 0 ^ 2 + q 1 ^ 2 = 1} =
      |Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - 1| := by
  rw [EuclideanSpace.unitCircle_fin_two_eq_sphere, Metric.infDist_sphere_zero p zero_le_one,
    EuclideanSpace.norm_fin_two_eq_sqrt]

/-- **Distance to the unit circle in `ℝ²`**, for the point `!₂[a, b]` with coordinates `a, b`:
`dist((a, b), Γ) = |√(a² + b²) − 1|`. -/
theorem EuclideanSpace.infDist_unitCircle_fin_two_vec (a b : ℝ) :
    Metric.infDist (!₂[a, b] : EuclideanSpace ℝ (Fin 2))
        {q : EuclideanSpace ℝ (Fin 2) | q 0 ^ 2 + q 1 ^ 2 = 1} =
      |Real.sqrt (a ^ 2 + b ^ 2) - 1| := by
  rw [EuclideanSpace.infDist_unitCircle_fin_two]; simp

/-! ### The radial distance `|√R − 1|` versus `|R − 1|` -/

/-- `|√R − 1| (√R + 1) = |R − 1|` for `R ≥ 0`. -/
theorem Real.abs_sqrt_sub_one_mul {R : ℝ} (hR : 0 ≤ R) :
    |Real.sqrt R - 1| * (Real.sqrt R + 1) = |R - 1| := by
  have h := Real.sq_sqrt hR
  have h2 : (Real.sqrt R - 1) * (Real.sqrt R + 1) = R - 1 := by linear_combination h
  rw [← h2, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ Real.sqrt R + 1 by linarith [Real.sqrt_nonneg R])]

/-- `|√R − 1| ≤ |R − 1|` for `R ≥ 0`. -/
theorem Real.abs_sqrt_sub_one_le {R : ℝ} (hR : 0 ≤ R) : |Real.sqrt R - 1| ≤ |R - 1| := by
  rw [← Real.abs_sqrt_sub_one_mul hR]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [Real.sqrt_nonneg R])

/-- `|R − 1| / (√(1 + c) + 1) ≤ |√R − 1|` when `0 ≤ R ≤ 1 + c`. -/
theorem Real.div_le_abs_sqrt_sub_one {R c : ℝ} (hR : 0 ≤ R) (hRc : R ≤ 1 + c) :
    |R - 1| / (Real.sqrt (1 + c) + 1) ≤ |Real.sqrt R - 1| := by
  rw [div_le_iff₀ (by linarith [Real.sqrt_nonneg (1 + c)]), ← Real.abs_sqrt_sub_one_mul hR]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_le_sqrt hRc]) (abs_nonneg _)
