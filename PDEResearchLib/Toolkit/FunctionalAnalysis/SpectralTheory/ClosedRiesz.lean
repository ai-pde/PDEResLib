import PDEResearchLib.Toolkit.FunctionalAnalysis.SpectralTheory.Closed
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Riesz projections of closed operators

For a partial linear map `A` on a complex Banach space and a circle `C(c, r)` inside the resolvent
set, the Riesz projection `P = (2πi)⁻¹ ∮_{C(c, r)} R(z) dz` is a bounded idempotent with
`ran P ⊆ D(A)`, commuting with `A`, and splitting the spectrum into the parts inside and outside
the disc.

## Main statements

* `rieszProjClosed_mul_self`, `rieszProjClosed_mem_domain`, `rieszProjClosed_commute`;
* `exists_bound_generator_rieszProjClosed`: `A P` is bounded;
* `existsUnique_range_closed`, `existsUnique_ker_closed`: the spectral splitting;
* `rieszProjClosed_ne_zero`: spectrum inside the disc gives a nonzero projection;
* `finite_eigenvalues_of_finiteDimensional`: if `ran P` is finite-dimensional, the spectrum inside
  the disc is a finite set of eigenvalues.
-/

open Filter Topology Metric

noncomputable section

namespace Spectral

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The Riesz projection `(2πi)⁻¹ ∮_{C(c, r)} R(z) dz` of a partial linear map. -/
def rieszProjClosed (A : X →ₗ.[ℂ] X) (c : ℂ) (r : ℝ) : X →L[ℂ] X :=
  (2 * Real.pi * Complex.I)⁻¹ • circleIntegral (fun z => resolvent A z) c r

variable {A : X →ₗ.[ℂ] X} {c : ℂ} {r : ℝ}

/-! ### Helpers -/

/-- The constant `(2πi)⁻¹`. -/
private abbrev crK : ℂ := (2 * Real.pi * Complex.I)⁻¹

/-- `crK * (2 * Real.pi * Complex.I)` equals one. -/
private theorem crK_mul : crK * (2 * Real.pi * Complex.I) = 1 :=
  inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])

omit [CompleteSpace X] in
/-- `L (∮ z in C(c, R), f z)` equals `∮ z in C(c, R), L (f z)`. -/
private theorem cr_clm_comm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : ℂ → E}
    {R : ℝ} (hf : CircleIntegrable f c R) :
    L (∮ z in C(c, R), f z) = ∮ z in C(c, R), L (f z) := by
  simp only [circleIntegral]
  rw [← L.intervalIntegral_comp_comm hf.out]
  simp only [map_smul]

/-- If `sphere c r ⊆ resolventSet A`, then `fun z => resolvent A z` is continuous on `sphere c r`.
-/
private theorem cr_cont (hS : sphere c r ⊆ resolventSet A) :
    ContinuousOn (fun z => resolvent A z) (sphere c r) :=
  ((analyticOnNhd_resolvent A).continuousOn).mono hS

/-- If `sphere c r ⊆ resolventSet A`, then `fun z => resolvent A z x` is continuous on `sphere c
r`. -/
private theorem cr_contx (hS : sphere c r ⊆ resolventSet A) (x : X) :
    ContinuousOn (fun z => resolvent A z x) (sphere c r) :=
  (ContinuousLinearMap.apply ℂ X x).continuous.comp_continuousOn (cr_cont hS)

/-- If `0 ≤ r` and `sphere c r ⊆ resolventSet A`, then `rieszProjClosed A c r x` equals `crK • ∮ z
in C(c, r), resolvent A z x`. -/
private theorem cr_apply (hr : 0 ≤ r) (hS : sphere c r ⊆ resolventSet A) (x : X) :
    rieszProjClosed A c r x = crK • ∮ z in C(c, r), resolvent A z x := by
  rw [rieszProjClosed, smul_apply]
  congr 1
  exact cr_clm_comm (ContinuousLinearMap.apply ℂ X x) ((cr_cont hS).circleIntegrable hr)

omit [CompleteSpace X] in
/-- `R(z) x = R(z₀) (x − (z − z₀) R(z) x)`. -/
private theorem cr_factor {z₀ z : ℂ} (hz₀ : z₀ ∈ resolventSet A) (hz : z ∈ resolventSet A)
    (x : X) : resolvent A z x = resolvent A z₀ (x - (z - z₀) • resolvent A z x) := by
  have h := congrArg (fun T : X →L[ℂ] X => T x) (resolvent_sub_resolvent hz₀ hz)
  simp only [sub_apply, smul_apply, mul_apply_eq_comp] at h
  rw [map_sub, map_smul]
  linear_combination (norm := module) -h

omit [CompleteSpace X] in
/-- If `u ∈ A.domain`, then `A ⟨a • u, A.domain.smul_mem a hu⟩` equals `a • A ⟨u, hu⟩`. -/
private theorem cr_map_smul (a : ℂ) {u : X} (hu : u ∈ A.domain) :
    A ⟨a • u, A.domain.smul_mem a hu⟩ = a • A ⟨u, hu⟩ :=
  A.map_smul a ⟨u, hu⟩

omit [CompleteSpace X] in
/-- If `0 < r`, then `c + r` belongs to `sphere c r`. -/
private theorem cr_center_mem (hr : 0 < r) : c + r ∈ sphere c r := by
  simp [abs_of_pos hr]

/-- For `g` continuous on the circle, `∮ g(z) R(z) x dz ∈ D(A)` and
`A ∮ g R x = ∮ g (z R(z) x − x)`. -/
private theorem cr_int_mem (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) {g : ℂ → ℂ}
    (hg : ContinuousOn g (sphere c r)) (x : X) :
    ∃ h : (∮ z in C(c, r), g z • resolvent A z x) ∈ A.domain,
      A ⟨_, h⟩ = ∮ z in C(c, r), g z • (z • resolvent A z x - x) := by
  set z₀ : ℂ := c + r
  have hz₀ : z₀ ∈ resolventSet A := hS (cr_center_mem hr)
  set y : ℂ → X := fun z => g z • (x - (z - z₀) • resolvent A z x)
  have hyc : ContinuousOn y (sphere c r) :=
    hg.smul (continuousOn_const.sub
      ((continuousOn_id.sub continuousOn_const).smul (cr_contx hS x)))
  have hI : (∮ z in C(c, r), g z • resolvent A z x) =
      resolvent A z₀ (∮ z in C(c, r), y z) := by
    rw [cr_clm_comm _ (hyc.circleIntegrable hr.le)]
    refine circleIntegral.integral_congr hr.le fun z hz => ?_
    simp only [y, map_smul]
    rw [← cr_factor hz₀ (hS hz)]
  rw [hI]
  refine ⟨resolvent_mem_domain hz₀ _, ?_⟩
  have h := smul_sub_apply_resolvent hz₀ (∮ z in C(c, r), y z)
  have hA : A ⟨_, resolvent_mem_domain hz₀ (∮ z in C(c, r), y z)⟩ =
      z₀ • resolvent A z₀ (∮ z in C(c, r), y z) - ∮ z in C(c, r), y z := by
    calc _ = z₀ • resolvent A z₀ (∮ z in C(c, r), y z) -
          (z₀ • resolvent A z₀ (∮ z in C(c, r), y z) -
            A ⟨_, resolvent_mem_domain hz₀ (∮ z in C(c, r), y z)⟩) := by abel
      _ = _ := by rw [h]
  have hf1 : CircleIntegrable (fun z => z₀ • g z • resolvent A z x) c r :=
    (continuousOn_const.smul (hg.smul (cr_contx hS x))).circleIntegrable hr.le
  rw [hA, ← hI, ← circleIntegral.integral_smul,
    ← circleIntegral.integral_sub hf1 (hyc.circleIntegrable hr.le)]
  refine circleIntegral.integral_congr hr.le fun z _ => ?_
  simp only [y]
  module

/-- `P x ∈ D(A)` and `A P x = (2πi)⁻¹ ∮ (z R(z) x − x) dz`. -/
private theorem cr_P_mem (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) (x : X) :
    ∃ h : rieszProjClosed A c r x ∈ A.domain,
      A ⟨_, h⟩ = crK • ∮ z in C(c, r), (z • resolvent A z x - x) := by
  have e : rieszProjClosed A c r x =
      crK • ∮ z in C(c, r), (fun _ => (1 : ℂ)) z • resolvent A z x := by
    rw [cr_apply hr.le hS]; simp only [one_smul]
  obtain ⟨h1, h2⟩ := cr_int_mem hr hS (g := fun _ => (1 : ℂ)) continuousOn_const x
  rw [e]
  refine ⟨A.domain.smul_mem crK h1, ?_⟩
  rw [cr_map_smul crK h1, h2]
  simp only [one_smul]

omit [CompleteSpace X] in
/-- Fubini for circle integrals of a function continuous on the torus. -/
private theorem cr_swap {F : ℂ → ℂ → X} {r₁ r₂ : ℝ}
    (hF : Continuous fun p : ℝ × ℝ => F (circleMap c r₁ p.1) (circleMap c r₂ p.2)) :
    (∮ z in C(c, r₁), ∮ w in C(c, r₂), F z w) = ∮ w in C(c, r₂), ∮ z in C(c, r₁), F z w := by
  have hcont : Continuous fun p : ℝ × ℝ => deriv (circleMap c r₁) p.1 •
      deriv (circleMap c r₂) p.2 • F (circleMap c r₁ p.1) (circleMap c r₂ p.2) := by
    simp only [deriv_circleMap]
    exact (((continuous_circleMap 0 r₁).comp continuous_fst).mul continuous_const).smul
      ((((continuous_circleMap 0 r₂).comp continuous_snd).mul continuous_const).smul hF)
  simp only [circleIntegral]
  have e1 : ∀ θ : ℝ, deriv (circleMap c r₁) θ • (∫ φ in (0 : ℝ)..2 * Real.pi,
      deriv (circleMap c r₂) φ • F (circleMap c r₁ θ) (circleMap c r₂ φ)) =
      ∫ φ in (0 : ℝ)..2 * Real.pi, deriv (circleMap c r₁) θ •
        deriv (circleMap c r₂) φ • F (circleMap c r₁ θ) (circleMap c r₂ φ) :=
    fun θ => (intervalIntegral.integral_smul _ _).symm
  have e2 : ∀ φ : ℝ, deriv (circleMap c r₂) φ • (∫ θ in (0 : ℝ)..2 * Real.pi,
      deriv (circleMap c r₁) θ • F (circleMap c r₁ θ) (circleMap c r₂ φ)) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap c r₁) θ •
        deriv (circleMap c r₂) φ • F (circleMap c r₁ θ) (circleMap c r₂ φ) := fun φ => by
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun θ _ => smul_comm _ _ _
  simp_rw [e1, e2]
  exact MeasureTheory.intervalIntegral_intervalIntegral_swap
    ((hcont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

/-- A closed annulus `r ≤ |z − c| ≤ r + δ` inside the resolvent set. -/
private theorem cr_annulus (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) :
    ∃ δ > 0, ∀ z, r ≤ dist z c → dist z c ≤ r + δ → z ∈ resolventSet A := by
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_sphere c r).exists_cthickening_subset_open (isOpen_resolventSet A) hS
  refine ⟨δ, hδ, fun z h1 h2 => hsub ?_⟩
  have hd : 0 < dist z c := hr.trans_le h1
  set d := dist z c
  have hdn : ‖z - c‖ = d := (dist_eq_norm z c).symm
  set p : ℂ := c + ((r / d : ℝ) : ℂ) * (z - c)
  have hrd : 0 ≤ r / d := div_nonneg hr.le hd.le
  have hrd1 : r / d ≤ 1 := (div_le_one hd).2 h1
  have hp : p ∈ sphere c r := by
    rw [mem_sphere, dist_eq_norm]
    simp only [p, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hrd, hdn]
    field_simp
  refine Metric.mem_cthickening_of_dist_le z p δ _ hp ?_
  have : z - p = ((1 - r / d : ℝ) : ℂ) * (z - c) := by
    simp only [p]; push_cast; ring
  rw [dist_eq_norm, this, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith), hdn]
  have : (1 - r / d) * d = d - r := by field_simp
  linarith

/-- Assume `0 < r`, `0 < δ`, and `∀ z, r ≤ dist z c → dist z c ≤ r + δ → z ∈ resolventSet A`. Then
`(∮ z in C(c, r + δ), resolvent A z x)` equals `∮ z in C(c, r), resolvent A z x`. -/
private theorem cr_int_eq (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ)
    (hann : ∀ z, r ≤ dist z c → dist z c ≤ r + δ → z ∈ resolventSet A) (x : X) :
    (∮ z in C(c, r + δ), resolvent A z x) = ∮ z in C(c, r), resolvent A z x := by
  have hmem : ∀ z ∈ closedBall c (r + δ) \ ball c r, z ∈ resolventSet A := fun z hz =>
    hann z (not_lt.1 (by simpa [mem_ball] using hz.2)) (mem_closedBall.1 hz.1)
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr (by linarith)
    Set.countable_empty ?_ fun z hz => ?_
  · exact (ContinuousLinearMap.apply ℂ X x).continuous.comp_continuousOn
      ((analyticOnNhd_resolvent A).continuousOn.mono hmem)
  · have hz' : z ∈ resolventSet A :=
      hmem z ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩
    exact (ContinuousLinearMap.apply ℂ X x).differentiableAt.comp z
      ((analyticOnNhd_resolvent A z hz').differentiableAt)

omit [CompleteSpace X] in
/-- If `0 ≤ r` and `r < dist w c`, then `(∮ z in C(c, r), (w - z)⁻¹)` vanishes. -/
private theorem cr_int_inv_zero {w : ℂ} (hr : 0 ≤ r) (hw : r < dist w c) :
    (∮ z in C(c, r), (w - z)⁻¹) = 0 := by
  have hne : ∀ z ∈ closedBall c r, w - z ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h
    rw [h] at hw
    exact absurd (mem_closedBall.1 hz) (not_le.2 hw)
  refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr
    Set.countable_empty ((continuousOn_const.sub continuousOn_id).inv₀ hne) fun z hz => ?_
  exact ((differentiableAt_const w).sub differentiableAt_id).inv
    (hne z (ball_subset_closedBall hz.1))

omit [CompleteSpace X] in
/-- Assume `z ∈ resolventSet A`, `w ∈ resolventSet A`, and `w ≠ z`. Then `resolvent A z (resolvent
A w x)` equals `(w - z)⁻¹ • (resolvent A z x - resolvent A w x)`. -/
private theorem cr_RR {z w : ℂ} (hz : z ∈ resolventSet A) (hw : w ∈ resolventSet A)
    (hzw : w ≠ z) (x : X) :
    resolvent A z (resolvent A w x) = (w - z)⁻¹ • (resolvent A z x - resolvent A w x) := by
  have h := congrArg (fun T : X →L[ℂ] X => T x) (resolvent_sub_resolvent hz hw)
  simp only [sub_apply, smul_apply, mul_apply_eq_comp] at h
  rw [h, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hzw), one_smul]

/-- If `0 < r` and `sphere c r ⊆ resolventSet A`, then `rieszProjClosed A c r * rieszProjClosed A
c r` equals `rieszProjClosed A c r`. -/
theorem rieszProjClosed_mul_self (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) :
    rieszProjClosed A c r * rieszProjClosed A c r = rieszProjClosed A c r := by
  obtain ⟨δ, hδ, hann⟩ := cr_annulus hr hS
  set r₂ := r + δ with hr₂def
  have hr₂ : 0 < r₂ := by linarith
  have hS₂ : sphere c r₂ ⊆ resolventSet A := fun w hw =>
    hann w (by rw [mem_sphere.1 hw]; linarith) (le_of_eq (mem_sphere.1 hw))
  -- the integrand `(w − z)⁻¹ R(w) x` is continuous on the torus
  have hH : ∀ x : X, Continuous fun p : ℝ × ℝ =>
      (circleMap c r₂ p.2 - circleMap c r p.1)⁻¹ • resolvent A (circleMap c r₂ p.2) x := by
    intro x
    have hne : ∀ p : ℝ × ℝ, circleMap c r₂ p.2 - circleMap c r p.1 ≠ 0 := fun p h => by
      have h1 := circleMap_mem_sphere c hr₂.le p.2
      have h2 := circleMap_mem_sphere c hr.le p.1
      rw [sub_eq_zero] at h
      rw [h, mem_sphere] at h1
      rw [mem_sphere] at h2
      linarith
    exact ((((continuous_circleMap c r₂).comp continuous_snd).sub
      ((continuous_circleMap c r).comp continuous_fst)).inv₀ hne).smul
      (((cr_contx hS₂ x).comp_continuous (continuous_circleMap c r₂)
        fun φ => circleMap_mem_sphere c hr₂.le φ).comp continuous_snd)
  ext x
  change rieszProjClosed A c r (rieszProjClosed A c r x) = rieszProjClosed A c r x
  have hPx : rieszProjClosed A c r x = crK • ∮ w in C(c, r₂), resolvent A w x := by
    rw [cr_apply hr.le hS, cr_int_eq hr hδ hann]
  set G : ℂ → X := fun z => ∮ w in C(c, r₂), (w - z)⁻¹ • resolvent A w x with hG
  have hpt : ∀ z ∈ sphere c r,
      resolvent A z (rieszProjClosed A c r x) = resolvent A z x - crK • G z := by
    intro z hz
    have hzr : dist z c = r := mem_sphere.1 hz
    have hzR := hS hz
    have hne : ∀ w ∈ sphere c r₂, w - z ≠ 0 := fun w hw h => by
      rw [sub_eq_zero] at h
      rw [h, mem_sphere] at hw
      linarith
    have hc1 : ContinuousOn (fun w => (w - z)⁻¹) (sphere c r₂) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hne
    have hi1 : CircleIntegrable (fun w => (w - z)⁻¹ • resolvent A z x) c r₂ :=
      (hc1.smul continuousOn_const).circleIntegrable hr₂.le
    have hi2 : CircleIntegrable (fun w => (w - z)⁻¹ • resolvent A w x) c r₂ :=
      (hc1.smul (cr_contx hS₂ x)).circleIntegrable hr₂.le
    rw [hPx, map_smul, cr_clm_comm _ ((cr_contx hS₂ x).circleIntegrable hr₂.le)]
    have e : (∮ w in C(c, r₂), resolvent A z (resolvent A w x)) =
        ∮ w in C(c, r₂), ((w - z)⁻¹ • resolvent A z x - (w - z)⁻¹ • resolvent A w x) := by
      refine circleIntegral.integral_congr hr₂.le fun w hw => ?_
      rw [cr_RR hzR (hS₂ hw) (sub_ne_zero.1 (hne w hw)), smul_sub]
    rw [e, circleIntegral.integral_sub hi1 hi2, circleIntegral.integral_smul_const,
      circleIntegral.integral_sub_inv_of_mem_ball (by rw [mem_ball, hzr]; linarith),
      smul_sub, smul_smul, crK_mul, one_smul]
  have hc : Continuous fun θ => G (circleMap c r θ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun θ φ => deriv (circleMap c r₂) φ • ((circleMap c r₂ φ - circleMap c r θ)⁻¹ •
          resolvent A (circleMap c r₂ φ) x))
        (by
          simp only [deriv_circleMap]
          exact (((continuous_circleMap 0 r₂).comp continuous_snd).mul continuous_const).smul
            (hH x)) _ _
  have hG0 : (∮ z in C(c, r), G z) = 0 := by
    rw [show (∮ z in C(c, r), G z) = ∮ w in C(c, r₂), ∮ z in C(c, r),
        (w - z)⁻¹ • resolvent A w x from cr_swap (hH x)]
    have h0 : ∀ w ∈ sphere c r₂, (∮ z in C(c, r), (w - z)⁻¹ • resolvent A w x) = 0 :=
      fun w hw => by
        rw [circleIntegral.integral_smul_const,
          cr_int_inv_zero hr.le (by rw [mem_sphere.1 hw]; linarith), zero_smul]
    rw [circleIntegral.integral_congr hr₂.le h0]
    simp [circleIntegral]
  have hGint' : CircleIntegrable (fun z => crK • G z) c r :=
    (hc.const_smul crK).intervalIntegrable _ _
  rw [cr_apply hr.le hS (rieszProjClosed A c r x), circleIntegral.integral_congr hr.le hpt,
    circleIntegral.integral_sub ((cr_contx hS x).circleIntegrable hr.le) hGint',
    circleIntegral.integral_smul, hG0, smul_zero, sub_zero, ← cr_apply hr.le hS]

/-- If `0 < r` and `sphere c r ⊆ resolventSet A`, then `rieszProjClosed A c r x` belongs to
`A.domain`. -/
theorem rieszProjClosed_mem_domain (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) (x : X) :
    rieszProjClosed A c r x ∈ A.domain :=
  (cr_P_mem hr hS x).1

/-- `P` maps `D(A)` into itself and commutes with `A` there. -/
theorem rieszProjClosed_commute (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A)
    (x : A.domain) :
    A ⟨_, rieszProjClosed_mem_domain hr hS x⟩ = rieszProjClosed A c r (A x) := by
  obtain ⟨h, e⟩ := cr_P_mem hr hS (x : X)
  have e' : A ⟨_, rieszProjClosed_mem_domain hr hS x⟩ = A ⟨_, h⟩ := rfl
  rw [e', e, cr_apply hr.le hS]
  congr 1
  refine circleIntegral.integral_congr hr.le fun z hz => ?_
  have hx := resolvent_smul_sub (hS hz) x
  rw [map_sub, map_smul] at hx
  linear_combination (norm := module) hx

/-! ### The operator `S_μ = (2πi)⁻¹ ∮ (μ − z)⁻¹ R(z) dz` -/

/-- The Riesz projection fixes eigenvectors with eigenvalue inside its contour. -/
theorem rieszProjClosed_apply_eq_self_of_eigen (hr : 0 ≤ r)
    (hS : sphere c r ⊆ resolventSet A) {μ : ℂ} (hμ : μ ∈ ball c r)
    (x : A.domain) (hx : A x = μ • (x : X)) :
    rieszProjClosed A c r x = x := by
  have hI : (∮ z in C(c, r), resolvent A z x) =
      ∮ z in C(c, r), (z - μ)⁻¹ • (x : X) := by
    apply circleIntegral.integral_congr hr
    intro z hz
    have hne : z - μ ≠ 0 := by
      intro he
      have h := sub_eq_zero.mp he
      subst z
      exact (ne_of_lt (mem_ball.mp hμ)) (mem_sphere.mp hz)
    have he := resolvent_smul_sub (hS hz) x
    rw [hx, ← sub_smul, map_smul] at he
    calc
      _ = (z - μ)⁻¹ • ((z - μ) • resolvent A z x) := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = _ := congrArg (fun y : X => (z - μ)⁻¹ • y) he
  rw [cr_apply hr hS, hI, circleIntegral.integral_smul_const,
    circleIntegral.integral_sub_inv_of_mem_ball hμ, smul_smul, crK_mul, one_smul]

end Spectral
