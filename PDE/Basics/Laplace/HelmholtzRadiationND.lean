import PDE.Basics.Laplace.AlmgrenFrequencyND
import PDE.Basics.Laplace.NewtonianEnergyND

/-!
# Complex Helmholtz solutions: Green's identity on spheres and the radiation condition

For a complex-valued solution `w` of the Helmholtz (eigenvalue) equation `−Δw = σ² w` on the
model space `EN m = ℝⁿ` (`n = m + 1`), written through its real and imaginary parts, we prove the
two "hint" steps of Evans' Problem 6.17:

* `integral_flux_antisymm_eq_zero`: `∫_{∂B(0,R)} (w̄ w_r − w w̄_r) dS = 0`, in the real form
  `∫_{∂B(0,R)} (Re w · (Im w)_r − Im w · (Re w)_r) dS = 0` (Green's second identity on the ball;
  `w̄ w_r − w w̄_r = 2i (Re w (Im w)_r − Im w (Re w)_r)`);
* `normSq_sub_I_mul` and `integral_normSq_radiation`: the pointwise identity
  `|w_r − iσw|² = |w_r|² + σ²|w|² − 2σ (Re w (Im w)_r − Im w (Re w)_r)` and hence
  `∫_{∂B(0,R)} (|w_r|² + σ²|w|²) dS = ∫_{∂B(0,R)} |w_r − iσw|² dS`;
* `tendsto_integral_normSq_of_radiation` (in `ℝ³ = EN 2`): under the **Sommerfeld radiation
  condition** `|w_r − iσw| = o(1/R)` uniformly on `∂B(0,R)`,
  `∫_{∂B(0,R)} (|w_r|² + σ²|w|²) dS → 0` as `R → ∞` (the sphere has area `4πR²`).

Here `w_r = ⟪∇(Re w), x/R⟫ + i ⟪∇(Im w), x/R⟫` is the radial derivative on `∂B(0,R)`
(`cNormalDeriv`), `laplacian = div ∘ gradient` is the Laplacian of
`GeneralizedDivergenceStandalone`, and `μHE[m]` the surface measure.
-/

namespace Laplace.HelmholtzRadiationND

open MeasureTheory Set Filter Topology
open GeneralizedDivergenceStandalone GeneralizedDivergenceStandalone.MeanValueND
  GeneralizedDivergenceStandalone.FrequencyND
open scoped RealInnerProductSpace ENNReal

variable {m : ℕ}

/-- The radial (outward normal) derivative of a real function on `∂B(0,r)`: `a_r = ⟪∇a, x/r⟫`. -/
noncomputable def normalDeriv (a : EN m → ℝ) (r : ℝ) (x : EN m) : ℝ := ⟪gradient a x, (1 / r) • x⟫

/-- The complex radial derivative `w_r = (Re w)_r + i (Im w)_r`. -/
noncomputable def cNormalDeriv (w : EN m → ℂ) (r : ℝ) (x : EN m) : ℂ :=
  ⟨normalDeriv (fun y => (w y).re) r x, normalDeriv (fun y => (w y).im) r x⟩

/-- `w` is a `C²` solution of the Helmholtz equation `−Δw = σ² w` on `U` (componentwise). -/
def IsHelmholtzSolution (w : EN m → ℂ) (σ : ℝ) (U : Set (EN m)) : Prop :=
  ContDiffOn ℝ 2 (fun y => (w y).re) U ∧ ContDiffOn ℝ 2 (fun y => (w y).im) U ∧
    (∀ x ∈ U, -laplacian (fun y => (w y).re) x = σ ^ 2 * (w x).re) ∧
    (∀ x ∈ U, -laplacian (fun y => (w y).im) x = σ ^ 2 * (w x).im)

/-! ### Green's second identity for Helmholtz solutions -/

/-- **`∫_{∂B(0,R)} (w̄ w_r − w w̄_r) dS = 0`** for a Helmholtz solution, in real form:
`∫_{∂B(0,R)} (Re w · (Im w)_r − Im w · (Re w)_r) dS = 0`. -/
theorem integral_flux_antisymm_eq_zero (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U)
    {w : EN m → ℂ} {σ : ℝ} (hw : IsHelmholtzSolution w σ U) {R : ℝ} (hR : 0 < R)
    (hU' : Metric.closedBall (0 : EN m) R ⊆ U) :
    ∫ x in Metric.sphere (0 : EN m) R,
      ((w x).re * normalDeriv (fun y => (w y).im) R x
        - (w x).im * normalDeriv (fun y => (w y).re) R x) ∂μHE[m] = 0 := by
  obtain ⟨ha, hb, hHa, hHb⟩ := hw
  set a : EN m → ℝ := fun y => (w y).re with ha_def
  set b : EN m → ℝ := fun y => (w y).im with hb_def
  have hgreen := BallND.green_second_identity_ball hm (0 : EN m) hR hU hU' ha hb
  have hlhs : ∫ x in Metric.ball (0 : EN m) R, (a x * laplacian b x - b x * laplacian a x) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hxU : x ∈ U := hU' (Metric.ball_subset_closedBall hx)
    have h1 : laplacian a x = -(σ ^ 2 * a x) := by
      have := hHa x hxU
      simp only [ha_def]
      linarith
    have h2 : laplacian b x = -(σ ^ 2 * b x) := by
      have := hHb x hxU
      simp only [hb_def]
      linarith
    rw [h1, h2]
    ring
  rw [hlhs] at hgreen
  have hi1 : IntegrableOn (fun x => a x * normalDeriv b R x) (Metric.sphere (0 : EN m) R) μHE[m] :=
    integrableOn_sphere_of_continuousOn hm 0 hR
      ((continuousOn_u_sphere ha hU').mul (continuousOn_ur_sphere hU hb hU'))
  have hi2 : IntegrableOn (fun x => b x * normalDeriv a R x) (Metric.sphere (0 : EN m) R) μHE[m] :=
    integrableOn_sphere_of_continuousOn hm 0 hR
      ((continuousOn_u_sphere hb hU').mul (continuousOn_ur_sphere hU ha hU'))
  have hsub := integral_sub hi1 hi2
  simp only [sub_zero] at hgreen
  unfold normalDeriv at hsub ⊢
  simp only [ha_def, hb_def] at hsub hgreen ⊢
  rw [hsub]
  linarith

/-! ### The radiation identity -/

/-- Pointwise: `|z_r − iσz|² = |z_r|² + σ²|z|² − 2σ (Re z · Im z_r − Im z · Re z_r)`. -/
theorem normSq_sub_I_mul (z zr : ℂ) (σ : ℝ) :
    Complex.normSq (zr - Complex.I * σ * z)
      = Complex.normSq zr + σ ^ 2 * Complex.normSq z - 2 * σ * (z.re * zr.im - z.im * zr.re) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **The radiation identity**:
`∫_{∂B(0,R)} |w_r − iσw|² dS = ∫_{∂B(0,R)} (|w_r|² + σ²|w|²) dS` for a Helmholtz solution. -/
theorem integral_normSq_radiation (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U)
    {w : EN m → ℂ} {σ : ℝ} (hw : IsHelmholtzSolution w σ U) {R : ℝ} (hR : 0 < R)
    (hU' : Metric.closedBall (0 : EN m) R ⊆ U) :
    ∫ x in Metric.sphere (0 : EN m) R, Complex.normSq (cNormalDeriv w R x - Complex.I * σ * w x) ∂μHE[m]
      = ∫ x in Metric.sphere (0 : EN m) R,
          (Complex.normSq (cNormalDeriv w R x) + σ ^ 2 * Complex.normSq (w x)) ∂μHE[m] := by
  have hflux := integral_flux_antisymm_eq_zero hm hU hw hR hU'
  obtain ⟨ha, hb, -, -⟩ := hw
  have hpt : EqOn (fun x => Complex.normSq (cNormalDeriv w R x - Complex.I * σ * w x))
      (fun x => (Complex.normSq (cNormalDeriv w R x) + σ ^ 2 * Complex.normSq (w x))
        - 2 * σ * ((w x).re * normalDeriv (fun y => (w y).im) R x
          - (w x).im * normalDeriv (fun y => (w y).re) R x)) (Metric.sphere (0 : EN m) R) := by
    intro x _
    show Complex.normSq (cNormalDeriv w R x - Complex.I * σ * w x) = _
    rw [normSq_sub_I_mul (w x) (cNormalDeriv w R x) σ]
    rfl
  -- integrability of the two pieces (both are continuous real expressions on the sphere)
  have hc_a := continuousOn_u_sphere ha hU'
  have hc_b := continuousOn_u_sphere hb hU'
  have hc_ar := continuousOn_ur_sphere hU ha hU'
  have hc_br := continuousOn_ur_sphere hU hb hU'
  have hnormSq_w : ContinuousOn (fun x => Complex.normSq (w x)) (Metric.sphere (0 : EN m) R) := by
    have : (fun x => Complex.normSq (w x)) = fun x => (w x).re * (w x).re + (w x).im * (w x).im :=
      funext fun x => Complex.normSq_apply (w x)
    rw [this]
    exact (hc_a.mul hc_a).add (hc_b.mul hc_b)
  have hnormSq_wr : ContinuousOn (fun x => Complex.normSq (cNormalDeriv w R x))
      (Metric.sphere (0 : EN m) R) := by
    have : (fun x => Complex.normSq (cNormalDeriv w R x))
        = fun x => normalDeriv (fun y => (w y).re) R x * normalDeriv (fun y => (w y).re) R x
          + normalDeriv (fun y => (w y).im) R x * normalDeriv (fun y => (w y).im) R x :=
      funext fun x => Complex.normSq_mk _ _
    rw [this]
    exact (hc_ar.mul hc_ar).add (hc_br.mul hc_br)
  have hi1 : IntegrableOn (fun x => Complex.normSq (cNormalDeriv w R x) + σ ^ 2 * Complex.normSq (w x))
      (Metric.sphere (0 : EN m) R) μHE[m] :=
    integrableOn_sphere_of_continuousOn hm 0 hR (hnormSq_wr.add (continuousOn_const.mul hnormSq_w))
  have hi2 : IntegrableOn (fun x => 2 * σ * ((w x).re * normalDeriv (fun y => (w y).im) R x
      - (w x).im * normalDeriv (fun y => (w y).re) R x)) (Metric.sphere (0 : EN m) R) μHE[m] :=
    integrableOn_sphere_of_continuousOn hm 0 hR
      (continuousOn_const.mul ((hc_a.mul hc_br).sub (hc_b.mul hc_ar)))
  rw [setIntegral_congr_fun (measurableSet_sphere' 0 R) hpt, integral_sub hi1 hi2,
    integral_const_mul, hflux, mul_zero, sub_zero]

/-! ### The radiation condition in `ℝ³` -/

/-- The **Sommerfeld radiation condition** `|w_r − iσw| = o(1/R)` uniformly on `∂B(0,R)`. -/
def RadiationCondition (w : EN m → ℂ) (σ : ℝ) : Prop :=
  ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ x ∈ Metric.sphere (0 : EN m) R,
    ‖cNormalDeriv w R x - Complex.I * σ * w x‖ ≤ ε / R

/-- In `ℝ³`, `∫_{∂B(0,R)} |w_r − iσw|² dS ≤ 4π ε²` once `|w_r − iσw| ≤ ε/R` on `∂B(0,R)`. -/
theorem integral_normSq_le_of_bound {w : EN 2 → ℂ} {σ : ℝ}
    (hw : IsHelmholtzSolution w σ Set.univ) {R ε : ℝ} (hR : 0 < R)
    (hbd : ∀ x ∈ Metric.sphere (0 : EN 2) R, ‖cNormalDeriv w R x - Complex.I * σ * w x‖ ≤ ε / R) :
    ∫ x in Metric.sphere (0 : EN 2) R,
      Complex.normSq (cNormalDeriv w R x - Complex.I * σ * w x) ∂μHE[2] ≤ 4 * Real.pi * ε ^ 2 := by
  obtain ⟨ha, hb, -, -⟩ := hw
  have hm : (0 : ℕ) < 2 := by norm_num
  have hU' : Metric.closedBall (0 : EN 2) R ⊆ Set.univ := subset_univ _
  have hε0 : 0 ≤ ε := by
    have h := hbd (R • (WithLp.toLp 2 ((0 : EM 2), (1 : ℝ)))) (by
      rw [mem_sphere_zero_iff_norm, norm_smul, BallND.norm_vertUnit, Real.norm_eq_abs, abs_of_pos hR,
        mul_one])
    have h0 : 0 ≤ ε / R := (norm_nonneg _).trans h
    exact (div_nonneg_iff.mp h0).elim (fun h => h.1) (fun h => by linarith [h.2])
  -- the integrand is continuous on the sphere
  have hc_a := continuousOn_u_sphere ha hU'
  have hc_b := continuousOn_u_sphere hb hU'
  have hc_ar := continuousOn_ur_sphere isOpen_univ ha hU'
  have hc_br := continuousOn_ur_sphere isOpen_univ hb hU'
  have hcont : ContinuousOn (fun x => Complex.normSq (cNormalDeriv w R x - Complex.I * σ * w x))
      (Metric.sphere (0 : EN 2) R) := by
    have : (fun x => Complex.normSq (cNormalDeriv w R x - Complex.I * σ * w x))
        = fun x => (normalDeriv (fun y => (w y).re) R x + σ * (w x).im) ^ 2
          + (normalDeriv (fun y => (w y).im) R x - σ * (w x).re) ^ 2 := by
      funext x
      rw [normSq_sub_I_mul]
      simp only [cNormalDeriv, Complex.normSq_mk, Complex.normSq_apply]
      ring
    rw [this]
    exact ((hc_ar.add (continuousOn_const.mul hc_b)).pow 2).add
      ((hc_br.sub (continuousOn_const.mul hc_a)).pow 2)
  have hint : IntegrableOn (fun x => Complex.normSq (cNormalDeriv w R x - Complex.I * σ * w x))
      (Metric.sphere (0 : EN 2) R) μHE[2] := integrableOn_sphere_of_continuousOn hm 0 hR hcont
  have hle : ∫ x in Metric.sphere (0 : EN 2) R,
      Complex.normSq (cNormalDeriv w R x - Complex.I * σ * w x) ∂μHE[2]
      ≤ ∫ _x in Metric.sphere (0 : EN 2) R, (ε / R) ^ 2 ∂μHE[2] := by
    refine setIntegral_mono_on hint (integrableOn_const (muHE_sphere_lt_top hm 0 hR).ne)
      (measurableSet_sphere' 0 R) fun x hx => ?_
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd x hx) 2
  have hconst : ∫ _x in Metric.sphere (0 : EN 2) R, (ε / R) ^ 2 ∂μHE[2]
      = (ε / R) ^ 2 * (R ^ 2 * (4 * Real.pi)) := by
    have h := sphereMeasure_eq (0 : EN 2) hR
    rw [NewtonianEnergyND.sphereMeasure_EN2] at h
    unfold sphereMeasure at h
    rw [setIntegral_const, measureReal_def, h, smul_eq_mul]
    ring
  rw [hconst] at hle
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  have h1 : (ε / R) ^ 2 * R ^ 2 = ε ^ 2 := by rw [div_pow, div_mul_cancel₀ _ hR2]
  have h2 : (ε / R) ^ 2 * (R ^ 2 * (4 * Real.pi)) = 4 * Real.pi * ε ^ 2 := by
    rw [← mul_assoc, h1]
    ring
  linarith

/-- **The radiation condition forces the boundary energy to vanish at infinity** (`ℝ³`): for a
Helmholtz solution on `ℝ³` satisfying the Sommerfeld radiation condition,
`∫_{∂B(0,R)} (|w_r|² + σ²|w|²) dS → 0` as `R → ∞`. -/
theorem tendsto_integral_normSq_of_radiation {w : EN 2 → ℂ} {σ : ℝ}
    (hw : IsHelmholtzSolution w σ Set.univ) (hrad : RadiationCondition w σ) :
    Tendsto (fun R : ℝ => ∫ x in Metric.sphere (0 : EN 2) R,
        (Complex.normSq (cNormalDeriv w R x) + σ ^ 2 * Complex.normSq (w x)) ∂μHE[2])
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε' hε'
  set ε : ℝ := min 1 (ε' / (4 * Real.pi + 1)) with hε_def
  have hπ : 0 < 4 * Real.pi + 1 := by positivity
  have hεpos : 0 < ε := lt_min one_pos (div_pos hε' hπ)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ ε' / (4 * Real.pi + 1) := min_le_right _ _
  obtain ⟨R₀, hR₀⟩ := hrad ε hεpos
  refine ⟨max R₀ 1, fun R hR => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := (le_max_right _ _).trans hR
  have hRpos : 0 < R := by linarith
  have hRR₀ : R₀ ≤ R := (le_max_left _ _).trans hR
  have hid := integral_normSq_radiation (by norm_num) isOpen_univ hw hRpos (subset_univ _)
  have hbd := integral_normSq_le_of_bound hw hRpos (hR₀ R hRR₀)
  have hnn : 0 ≤ ∫ x in Metric.sphere (0 : EN 2) R,
      (Complex.normSq (cNormalDeriv w R x) + σ ^ 2 * Complex.normSq (w x)) ∂μHE[2] :=
    setIntegral_nonneg (measurableSet_sphere' 0 R) fun x _ => by
      have h1 := Complex.normSq_nonneg (cNormalDeriv w R x)
      have h2 := Complex.normSq_nonneg (w x)
      positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, ← hid]
  have hε_sq : ε ^ 2 ≤ ε := by nlinarith
  have hkey : 4 * Real.pi * ε ^ 2 < ε' := by
    have h1 : 4 * Real.pi * ε ^ 2 ≤ 4 * Real.pi * ε :=
      mul_le_mul_of_nonneg_left hε_sq (by positivity)
    have h2 : 4 * Real.pi * ε ≤ 4 * Real.pi * (ε' / (4 * Real.pi + 1)) :=
      mul_le_mul_of_nonneg_left hε2 (by positivity)
    have h3 : 4 * Real.pi * (ε' / (4 * Real.pi + 1)) < ε' := by
      rw [mul_div_assoc', div_lt_iff₀ hπ]
      nlinarith [Real.pi_pos]
    linarith
  linarith

end Laplace.HelmholtzRadiationND
