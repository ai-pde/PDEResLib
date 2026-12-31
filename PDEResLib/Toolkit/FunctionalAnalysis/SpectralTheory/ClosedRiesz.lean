import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.Closed
import Mathlib.Analysis.Complex.CauchyIntegral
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
  (2 * Real.pi * Complex.I)⁻¹ • circleIntegral (fun z ↦ resolvent A z) c r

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

/-- If `sphere c r ⊆ resolventSet A`, then `fun z ↦ resolvent A z` is continuous on `sphere c r`.
-/
private theorem cr_cont (hS : sphere c r ⊆ resolventSet A) :
    ContinuousOn (fun z ↦ resolvent A z) (sphere c r) :=
  ((analyticOnNhd_resolvent A).continuousOn).mono hS

/-- If `sphere c r ⊆ resolventSet A`, then `fun z ↦ resolvent A z x` is continuous on `sphere c
r`. -/
private theorem cr_contx (hS : sphere c r ⊆ resolventSet A) (x : X) :
    ContinuousOn (fun z ↦ resolvent A z x) (sphere c r) :=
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
  have h := congrArg (fun T : X →L[ℂ] X ↦ T x) (resolvent_sub_resolvent hz₀ hz)
  simp only [sub_apply, smul_apply, mul_apply_eq_comp] at h
  rw [map_sub, map_smul]
  linear_combination (norm := module) -h

omit [CompleteSpace X] in
/-- `A` on a sum of domain elements. -/
private theorem cr_map_add {u v : X} (hu : u ∈ A.domain) (hv : v ∈ A.domain) :
    A ⟨u + v, A.domain.add_mem hu hv⟩ = A ⟨u, hu⟩ + A ⟨v, hv⟩ :=
  A.map_add ⟨u, hu⟩ ⟨v, hv⟩

omit [CompleteSpace X] in
/-- If `u ∈ A.domain`, then `A ⟨a • u, A.domain.smul_mem a hu⟩` equals `a • A ⟨u, hu⟩`. -/
private theorem cr_map_smul (a : ℂ) {u : X} (hu : u ∈ A.domain) :
    A ⟨a • u, A.domain.smul_mem a hu⟩ = a • A ⟨u, hu⟩ :=
  A.map_smul a ⟨u, hu⟩

omit [CompleteSpace X] in
/-- An unbounded operator is compatible with differences on its domain. -/
private theorem cr_map_sub {u v : X} (hu : u ∈ A.domain) (hv : v ∈ A.domain) :
    A ⟨u - v, A.domain.sub_mem hu hv⟩ = A ⟨u, hu⟩ - A ⟨v, hv⟩ :=
  A.map_sub ⟨u, hu⟩ ⟨v, hv⟩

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
  set y : ℂ → X := fun z ↦ g z • (x - (z - z₀) • resolvent A z x)
  have hyc : ContinuousOn y (sphere c r) :=
    hg.smul (continuousOn_const.sub
      ((continuousOn_id.sub continuousOn_const).smul (cr_contx hS x)))
  have hI : (∮ z in C(c, r), g z • resolvent A z x) =
      resolvent A z₀ (∮ z in C(c, r), y z) := by
    rw [cr_clm_comm _ (hyc.circleIntegrable hr.le)]
    refine circleIntegral.integral_congr hr.le fun z hz ↦ ?_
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
  have hf1 : CircleIntegrable (fun z ↦ z₀ • g z • resolvent A z x) c r :=
    (continuousOn_const.smul (hg.smul (cr_contx hS x))).circleIntegrable hr.le
  rw [hA, ← hI, ← circleIntegral.integral_smul,
    ← circleIntegral.integral_sub hf1 (hyc.circleIntegrable hr.le)]
  refine circleIntegral.integral_congr hr.le fun z _ ↦ ?_
  simp only [y]
  module

/-- `P x ∈ D(A)` and `A P x = (2πi)⁻¹ ∮ (z R(z) x − x) dz`. -/
private theorem cr_P_mem (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) (x : X) :
    ∃ h : rieszProjClosed A c r x ∈ A.domain,
      A ⟨_, h⟩ = crK • ∮ z in C(c, r), (z • resolvent A z x - x) := by
  have e : rieszProjClosed A c r x =
      crK • ∮ z in C(c, r), (fun _ ↦ (1 : ℂ)) z • resolvent A z x := by
    rw [cr_apply hr.le hS]; simp only [one_smul]
  obtain ⟨h1, h2⟩ := cr_int_mem hr hS (g := fun _ ↦ (1 : ℂ)) continuousOn_const x
  rw [e]
  refine ⟨A.domain.smul_mem crK h1, ?_⟩
  rw [cr_map_smul crK h1, h2]
  simp only [one_smul]

omit [CompleteSpace X] in
/-- Fubini for circle integrals of a function continuous on the torus. -/
private theorem cr_swap {F : ℂ → ℂ → X} {r₁ r₂ : ℝ}
    (hF : Continuous fun p : ℝ × ℝ ↦ F (circleMap c r₁ p.1) (circleMap c r₂ p.2)) :
    (∮ z in C(c, r₁), ∮ w in C(c, r₂), F z w) = ∮ w in C(c, r₂), ∮ z in C(c, r₁), F z w := by
  have hcont : Continuous fun p : ℝ × ℝ ↦ deriv (circleMap c r₁) p.1 •
      deriv (circleMap c r₂) p.2 • F (circleMap c r₁ p.1) (circleMap c r₂ p.2) := by
    simp only [deriv_circleMap]
    exact (((continuous_circleMap 0 r₁).comp continuous_fst).mul continuous_const).smul
      ((((continuous_circleMap 0 r₂).comp continuous_snd).mul continuous_const).smul hF)
  simp only [circleIntegral]
  have e1 : ∀ θ : ℝ, deriv (circleMap c r₁) θ • (∫ φ in (0 : ℝ)..2 * Real.pi,
      deriv (circleMap c r₂) φ • F (circleMap c r₁ θ) (circleMap c r₂ φ)) =
      ∫ φ in (0 : ℝ)..2 * Real.pi, deriv (circleMap c r₁) θ •
        deriv (circleMap c r₂) φ • F (circleMap c r₁ θ) (circleMap c r₂ φ) :=
    fun θ ↦ (intervalIntegral.integral_smul _ _).symm
  have e2 : ∀ φ : ℝ, deriv (circleMap c r₂) φ • (∫ θ in (0 : ℝ)..2 * Real.pi,
      deriv (circleMap c r₁) θ • F (circleMap c r₁ θ) (circleMap c r₂ φ)) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap c r₁) θ •
        deriv (circleMap c r₂) φ • F (circleMap c r₁ θ) (circleMap c r₂ φ) := fun φ ↦ by
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun θ _ ↦ smul_comm _ _ _
  simp_rw [e1, e2]
  exact MeasureTheory.intervalIntegral_intervalIntegral_swap
    ((hcont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

/-- A closed annulus `r ≤ |z − c| ≤ r + δ` inside the resolvent set. -/
private theorem cr_annulus (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) :
    ∃ δ > 0, ∀ z, r ≤ dist z c → dist z c ≤ r + δ → z ∈ resolventSet A := by
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_sphere c r).exists_cthickening_subset_open (isOpen_resolventSet A) hS
  refine ⟨δ, hδ, fun z h1 h2 ↦ hsub ?_⟩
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
  have hmem : ∀ z ∈ closedBall c (r + δ) \ ball c r, z ∈ resolventSet A := fun z hz ↦
    hann z (not_lt.1 (by simpa [mem_ball] using hz.2)) (mem_closedBall.1 hz.1)
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr (by linarith)
    Set.countable_empty ?_ fun z hz ↦ ?_
  · exact (ContinuousLinearMap.apply ℂ X x).continuous.comp_continuousOn
      ((analyticOnNhd_resolvent A).continuousOn.mono hmem)
  · have hz' : z ∈ resolventSet A :=
      hmem z ⟨ball_subset_closedBall hz.1.1, fun h ↦ hz.1.2 (ball_subset_closedBall h)⟩
    exact (ContinuousLinearMap.apply ℂ X x).differentiableAt.comp z
      ((analyticOnNhd_resolvent A z hz').differentiableAt)

omit [CompleteSpace X] in
/-- If `0 ≤ r` and `r < dist w c`, then `(∮ z in C(c, r), (w - z)⁻¹)` vanishes. -/
private theorem cr_int_inv_zero {w : ℂ} (hr : 0 ≤ r) (hw : r < dist w c) :
    (∮ z in C(c, r), (w - z)⁻¹) = 0 := by
  have hne : ∀ z ∈ closedBall c r, w - z ≠ 0 := fun z hz h ↦ by
    rw [sub_eq_zero] at h
    rw [h] at hw
    exact absurd (mem_closedBall.1 hz) (not_le.2 hw)
  refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr
    Set.countable_empty ((continuousOn_const.sub continuousOn_id).inv₀ hne) fun z hz ↦ ?_
  exact ((differentiableAt_const w).sub differentiableAt_id).inv
    (hne z (ball_subset_closedBall hz.1))

omit [CompleteSpace X] in
/-- Assume `z ∈ resolventSet A`, `w ∈ resolventSet A`, and `w ≠ z`. Then `resolvent A z (resolvent
A w x)` equals `(w - z)⁻¹ • (resolvent A z x - resolvent A w x)`. -/
private theorem cr_RR {z w : ℂ} (hz : z ∈ resolventSet A) (hw : w ∈ resolventSet A)
    (hzw : w ≠ z) (x : X) :
    resolvent A z (resolvent A w x) = (w - z)⁻¹ • (resolvent A z x - resolvent A w x) := by
  have h := congrArg (fun T : X →L[ℂ] X ↦ T x) (resolvent_sub_resolvent hz hw)
  simp only [sub_apply, smul_apply, mul_apply_eq_comp] at h
  rw [h, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hzw), one_smul]

/-- If `0 < r` and `sphere c r ⊆ resolventSet A`, then `rieszProjClosed A c r * rieszProjClosed A
c r` equals `rieszProjClosed A c r`. -/
theorem rieszProjClosed_mul_self (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) :
    rieszProjClosed A c r * rieszProjClosed A c r = rieszProjClosed A c r := by
  obtain ⟨δ, hδ, hann⟩ := cr_annulus hr hS
  set r₂ := r + δ with hr₂def
  have hr₂ : 0 < r₂ := by linarith
  have hS₂ : sphere c r₂ ⊆ resolventSet A := fun w hw ↦
    hann w (by rw [mem_sphere.1 hw]; linarith) (le_of_eq (mem_sphere.1 hw))
  -- the integrand `(w − z)⁻¹ R(w) x` is continuous on the torus
  have hH : ∀ x : X, Continuous fun p : ℝ × ℝ ↦
      (circleMap c r₂ p.2 - circleMap c r p.1)⁻¹ • resolvent A (circleMap c r₂ p.2) x := by
    intro x
    have hne : ∀ p : ℝ × ℝ, circleMap c r₂ p.2 - circleMap c r p.1 ≠ 0 := fun p h ↦ by
      have h1 := circleMap_mem_sphere c hr₂.le p.2
      have h2 := circleMap_mem_sphere c hr.le p.1
      rw [sub_eq_zero] at h
      rw [h, mem_sphere] at h1
      rw [mem_sphere] at h2
      linarith
    exact ((((continuous_circleMap c r₂).comp continuous_snd).sub
      ((continuous_circleMap c r).comp continuous_fst)).inv₀ hne).smul
      (((cr_contx hS₂ x).comp_continuous (continuous_circleMap c r₂)
        fun φ ↦ circleMap_mem_sphere c hr₂.le φ).comp continuous_snd)
  ext x
  change rieszProjClosed A c r (rieszProjClosed A c r x) = rieszProjClosed A c r x
  have hPx : rieszProjClosed A c r x = crK • ∮ w in C(c, r₂), resolvent A w x := by
    rw [cr_apply hr.le hS, cr_int_eq hr hδ hann]
  set G : ℂ → X := fun z ↦ ∮ w in C(c, r₂), (w - z)⁻¹ • resolvent A w x with hG
  have hpt : ∀ z ∈ sphere c r,
      resolvent A z (rieszProjClosed A c r x) = resolvent A z x - crK • G z := by
    intro z hz
    have hzr : dist z c = r := mem_sphere.1 hz
    have hzR := hS hz
    have hne : ∀ w ∈ sphere c r₂, w - z ≠ 0 := fun w hw h ↦ by
      rw [sub_eq_zero] at h
      rw [h, mem_sphere] at hw
      linarith
    have hc1 : ContinuousOn (fun w ↦ (w - z)⁻¹) (sphere c r₂) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hne
    have hi1 : CircleIntegrable (fun w ↦ (w - z)⁻¹ • resolvent A z x) c r₂ :=
      (hc1.smul continuousOn_const).circleIntegrable hr₂.le
    have hi2 : CircleIntegrable (fun w ↦ (w - z)⁻¹ • resolvent A w x) c r₂ :=
      (hc1.smul (cr_contx hS₂ x)).circleIntegrable hr₂.le
    rw [hPx, map_smul, cr_clm_comm _ ((cr_contx hS₂ x).circleIntegrable hr₂.le)]
    have e : (∮ w in C(c, r₂), resolvent A z (resolvent A w x)) =
        ∮ w in C(c, r₂), ((w - z)⁻¹ • resolvent A z x - (w - z)⁻¹ • resolvent A w x) := by
      refine circleIntegral.integral_congr hr₂.le fun w hw ↦ ?_
      rw [cr_RR hzR (hS₂ hw) (sub_ne_zero.1 (hne w hw)), smul_sub]
    rw [e, circleIntegral.integral_sub hi1 hi2, circleIntegral.integral_smul_const,
      circleIntegral.integral_sub_inv_of_mem_ball (by rw [mem_ball, hzr]; linarith),
      smul_sub, smul_smul, crK_mul, one_smul]
  have hc : Continuous fun θ ↦ G (circleMap c r θ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun θ φ ↦ deriv (circleMap c r₂) φ • ((circleMap c r₂ φ - circleMap c r θ)⁻¹ •
          resolvent A (circleMap c r₂ φ) x))
        (by
          simp only [deriv_circleMap]
          exact (((continuous_circleMap 0 r₂).comp continuous_snd).mul continuous_const).smul
            (hH x)) _ _
  have hG0 : (∮ z in C(c, r), G z) = 0 := by
    rw [show (∮ z in C(c, r), G z) = ∮ w in C(c, r₂), ∮ z in C(c, r),
        (w - z)⁻¹ • resolvent A w x from cr_swap (hH x)]
    have h0 : ∀ w ∈ sphere c r₂, (∮ z in C(c, r), (w - z)⁻¹ • resolvent A w x) = 0 :=
      fun w hw ↦ by
        rw [circleIntegral.integral_smul_const,
          cr_int_inv_zero hr.le (by rw [mem_sphere.1 hw]; linarith), zero_smul]
    rw [circleIntegral.integral_congr hr₂.le h0]
    simp [circleIntegral]
  have hGint' : CircleIntegrable (fun z ↦ crK • G z) c r :=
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
  refine circleIntegral.integral_congr hr.le fun z hz ↦ ?_
  have hx := resolvent_smul_sub (hS hz) x
  rw [map_sub, map_smul] at hx
  linear_combination (norm := module) hx

/-! ### The operator `S_μ = (2πi)⁻¹ ∮ (μ − z)⁻¹ R(z) dz` -/

/-- `S_μ = (2πi)⁻¹ ∮_{C(c, r)} (μ − z)⁻¹ R(z) dz`. -/
private def crS (A : X →ₗ.[ℂ] X) (c : ℂ) (r : ℝ) (μ : ℂ) : X →L[ℂ] X :=
  crK • circleIntegral (fun z ↦ (μ - z)⁻¹ • resolvent A z) c r

omit [CompleteSpace X] in
/-- The function `z ↦ (μ - z)⁻¹` is continuous on a circle that does not contain `μ`. -/
private theorem cr_inv_cont {μ : ℂ} (hμ : μ ∉ sphere c r) :
    ContinuousOn (fun z ↦ (μ - z)⁻¹) (sphere c r) :=
  (continuousOn_const.sub continuousOn_id).inv₀ fun z hz h ↦ hμ (by
    have h' : μ - z = 0 := h
    rw [sub_eq_zero] at h'; rwa [h'])

/-- The auxiliary operator `crS`, applied to a vector, is a circle integral of the resolvent. -/
private theorem crS_apply (hr : 0 ≤ r) (hS : sphere c r ⊆ resolventSet A) {μ : ℂ}
    (hμ : μ ∉ sphere c r) (x : X) :
    crS A c r μ x = crK • ∮ z in C(c, r), (μ - z)⁻¹ • resolvent A z x := by
  rw [crS, smul_apply]
  congr 1
  have hi : CircleIntegrable (fun z ↦ (μ - z)⁻¹ • resolvent A z) c r :=
    ((cr_inv_cont hμ).smul (cr_cont hS)).circleIntegrable hr
  have h := cr_clm_comm (ContinuousLinearMap.apply ℂ X x) hi
  simpa only [ContinuousLinearMap.apply_apply, smul_apply] using h

omit [CompleteSpace X] in
/-- The integral of `(μ - z)⁻¹` over a circle vanishes for `μ` outside the disc. -/
private theorem cr_int_inv_out {μ : ℂ} (hr : 0 ≤ r) (hμ : μ ∉ closedBall c r) :
    (∮ z in C(c, r), (μ - z)⁻¹) = 0 :=
  cr_int_inv_zero hr (not_le.1 fun h ↦ hμ (mem_closedBall.2 h))

omit [CompleteSpace X] in
/-- The normalized integral of `(μ - z)⁻¹` is `-1` for `μ` inside the disc. -/
private theorem cr_int_inv_in {μ : ℂ} (hμ : μ ∈ ball c r) :
    crK * (∮ z in C(c, r), (μ - z)⁻¹) = -1 := by
  have hr : 0 ≤ r := dist_nonneg.trans (mem_ball.1 hμ).le
  rw [circleIntegral.integral_congr hr (g := fun z ↦ (-1 : ℂ) * (z - μ)⁻¹) fun z _ ↦ by
      simp only; rw [← neg_sub, inv_neg, neg_one_mul],
    circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball hμ,
    mul_left_comm, crK_mul, mul_one]

omit [CompleteSpace X] in
/-- The normalized integral of `(z - μ)⁻¹` vanishes for `μ` outside the disc. -/
private theorem cr_int_inv_out' {μ : ℂ} (hr : 0 ≤ r) (hμ : μ ∉ closedBall c r) :
    crK * (∮ z in C(c, r), (z - μ)⁻¹) = 0 := by
  rw [circleIntegral.integral_congr hr (g := fun z ↦ (-1 : ℂ) * (μ - z)⁻¹) fun z _ ↦ by
      simp only; rw [← neg_sub, inv_neg, neg_one_mul],
    circleIntegral.integral_const_mul, cr_int_inv_out hr hμ, mul_zero, mul_zero]

omit [CompleteSpace X] in
/-- The normalized integral of `(z - μ)⁻¹` is `1` for `μ` inside the disc. -/
private theorem cr_int_inv_in' {μ : ℂ} (hμ : μ ∈ ball c r) :
    crK * (∮ z in C(c, r), (z - μ)⁻¹) = 1 := by
  rw [circleIntegral.integral_sub_inv_of_mem_ball hμ, crK_mul]

/-- `S_μ x ∈ D(A)` and `(μ − A) S_μ x = P x + (2πi)⁻¹ (∮ (μ − z)⁻¹ dz) x`. -/
private theorem crS_mem (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) {μ : ℂ}
    (hμ : μ ∉ sphere c r) (x : X) :
    ∃ h : crS A c r μ x ∈ A.domain, μ • crS A c r μ x - A ⟨_, h⟩ =
      rieszProjClosed A c r x + (crK * ∮ z in C(c, r), (μ - z)⁻¹) • x := by
  obtain ⟨h1, h2⟩ := cr_int_mem hr hS (cr_inv_cont hμ) x
  rw [crS_apply hr.le hS hμ]
  refine ⟨A.domain.smul_mem crK h1, ?_⟩
  rw [cr_map_smul crK h1, h2, cr_apply hr.le hS]
  have hg := cr_inv_cont (c := c) (r := r) hμ
  have i1 : CircleIntegrable (fun z ↦ μ • (μ - z)⁻¹ • resolvent A z x) c r :=
    (continuousOn_const.smul (hg.smul (cr_contx hS x))).circleIntegrable hr.le
  have i2 : CircleIntegrable (fun z ↦ (μ - z)⁻¹ • (z • resolvent A z x - x)) c r :=
    (hg.smul ((continuousOn_id.smul (cr_contx hS x)).sub continuousOn_const)).circleIntegrable
      hr.le
  have i3 : CircleIntegrable (fun z ↦ resolvent A z x) c r :=
    (cr_contx hS x).circleIntegrable hr.le
  have i4 : CircleIntegrable (fun z ↦ (μ - z)⁻¹ • x) c r :=
    (hg.smul continuousOn_const).circleIntegrable hr.le
  have e : (∮ z in C(c, r), (μ • (μ - z)⁻¹ • resolvent A z x -
      (μ - z)⁻¹ • (z • resolvent A z x - x))) =
      ∮ z in C(c, r), (resolvent A z x + (μ - z)⁻¹ • x) := by
    refine circleIntegral.integral_congr hr.le fun z hz ↦ ?_
    have hne : μ - z ≠ 0 := fun h ↦ hμ (by rw [sub_eq_zero] at h; rwa [h])
    have hg1 : (μ - z)⁻¹ * (μ - z) = 1 := inv_mul_cancel₀ hne
    linear_combination (norm := module) hg1 • resolvent A z x
  rw [smul_comm μ crK, ← smul_sub, ← circleIntegral.integral_smul,
    ← circleIntegral.integral_sub i1 i2, e, circleIntegral.integral_add i3 i4,
    circleIntegral.integral_smul_const, smul_add, mul_smul]

/-- On an eigenvector `A x = μ x`, `P x = (2πi)⁻¹ (∮ (z − μ)⁻¹ dz) x`. -/
private theorem cr_P_eigen (hr : 0 ≤ r) (hS : sphere c r ⊆ resolventSet A) {μ : ℂ}
    (hμ : μ ∉ sphere c r) (x : A.domain) (hx : μ • (x : X) - A x = 0) :
    rieszProjClosed A c r x = (crK * ∮ z in C(c, r), (z - μ)⁻¹) • (x : X) := by
  have hAx : A x = μ • (x : X) := (sub_eq_zero.1 hx).symm
  rw [cr_apply hr hS, mul_smul, ← circleIntegral.integral_smul_const]
  congr 1
  refine circleIntegral.integral_congr hr fun z hz ↦ ?_
  have hne : z - μ ≠ 0 := fun h ↦ hμ (by rw [sub_eq_zero] at h; rwa [← h])
  have e : z • (x : X) - A x = (z - μ) • (x : X) := by rw [hAx, sub_smul]
  have h := resolvent_smul_sub (hS hz) x
  rw [e, map_smul] at h
  calc resolvent A z x = (z - μ)⁻¹ • ((z - μ) • resolvent A z x) := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = (z - μ)⁻¹ • (x : X) := by rw [h]

/-- The Riesz projection is idempotent. -/
private theorem cr_PP (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) (x : X) :
    rieszProjClosed A c r (rieszProjClosed A c r x) = rieszProjClosed A c r x :=
  congrArg (fun T : X →L[ℂ] X ↦ T x) (rieszProjClosed_mul_self hr hS)

/-- The Riesz projection is the identity on its range. -/
private theorem cr_P_of_mem_range (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) {u : X}
    (hu : u ∈ LinearMap.range (rieszProjClosed A c r : X →ₗ[ℂ] X)) :
    rieszProjClosed A c r u = u := by
  obtain ⟨v, rfl⟩ := hu
  exact cr_PP hr hS v

/-- A vector in the range of the Riesz projection with eigenvalue outside the disc is zero. -/
private theorem cr_unique_range (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) {μ : ℂ}
    (hμ : μ ∉ closedBall c r) {u : X}
    (huV : u ∈ LinearMap.range (rieszProjClosed A c r : X →ₗ[ℂ] X)) (huD : u ∈ A.domain)
    (hu : μ • u - A ⟨u, huD⟩ = 0) : u = 0 := by
  have h := cr_P_eigen hr.le hS (fun h ↦ hμ (sphere_subset_closedBall h)) ⟨u, huD⟩ hu
  rw [cr_int_inv_out' hr.le hμ, zero_smul] at h
  rw [← cr_P_of_mem_range hr hS huV]
  exact h

/-- A vector in the kernel of the Riesz projection with eigenvalue inside the disc is zero. -/
private theorem cr_unique_ker (hr : 0 ≤ r) (hS : sphere c r ⊆ resolventSet A) {μ : ℂ}
    (hμ : μ ∈ ball c r) {u : X} (huK : rieszProjClosed A c r u = 0) (huD : u ∈ A.domain)
    (hu : μ • u - A ⟨u, huD⟩ = 0) : u = 0 := by
  have hμs : μ ∉ sphere c r := fun h ↦ by
    rw [mem_sphere] at h; rw [mem_ball] at hμ; linarith
  have h : rieszProjClosed A c r u = u := by
    have := cr_P_eigen hr hS hμs ⟨u, huD⟩ hu
    rwa [cr_int_inv_in' hμ, one_smul] at this
  rw [← h]
  exact huK

/-- Outside the closed disc, `x = P S_μ y` solves `(μ − A) x = P y`. -/
private theorem cr_range_sol (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) {μ : ℂ}
    (hμ : μ ∉ closedBall c r) (y : X) :
    ∃ h : rieszProjClosed A c r (crS A c r μ y) ∈ A.domain,
      μ • rieszProjClosed A c r (crS A c r μ y) - A ⟨_, h⟩ = rieszProjClosed A c r y := by
  obtain ⟨hs, hseq⟩ := crS_mem hr hS (fun h ↦ hμ (sphere_subset_closedBall h)) y
  rw [cr_int_inv_out hr.le hμ, mul_zero, zero_smul, add_zero] at hseq
  refine ⟨rieszProjClosed_mem_domain hr hS _, ?_⟩
  rw [rieszProjClosed_commute hr hS ⟨_, hs⟩, ← map_smul, ← map_sub, hseq, cr_PP hr hS]

/-- Inside the open disc, `x = P S_μ y − S_μ y` solves `(μ − A) x = y − P y`. -/
private theorem cr_ker_sol (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) {μ : ℂ}
    (hμ : μ ∈ ball c r) (y : X) :
    ∃ h : rieszProjClosed A c r (crS A c r μ y) - crS A c r μ y ∈ A.domain,
      μ • (rieszProjClosed A c r (crS A c r μ y) - crS A c r μ y) - A ⟨_, h⟩ =
        y - rieszProjClosed A c r y := by
  have hμs : μ ∉ sphere c r := fun h ↦ by
    rw [mem_sphere] at h; rw [mem_ball] at hμ; linarith
  obtain ⟨hs, hseq⟩ := crS_mem hr hS hμs y
  rw [cr_int_inv_in hμ, neg_one_smul, ← sub_eq_add_neg] at hseq
  have hPs := rieszProjClosed_mem_domain hr hS (crS A c r μ y)
  refine ⟨A.domain.sub_mem hPs hs, ?_⟩
  rw [cr_map_sub hPs hs, rieszProjClosed_commute hr hS ⟨_, hs⟩]
  calc μ • (rieszProjClosed A c r (crS A c r μ y) - crS A c r μ y) -
        (rieszProjClosed A c r (A ⟨_, hs⟩) - A ⟨_, hs⟩) =
        rieszProjClosed A c r (μ • crS A c r μ y - A ⟨_, hs⟩) -
          (μ • crS A c r μ y - A ⟨_, hs⟩) := by
          rw [map_sub, map_smul]; module
    _ = _ := by rw [hseq, map_sub, cr_PP hr hS]; abel

/-- `A P` is a bounded operator. -/
theorem exists_bound_generator_rieszProjClosed (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) :
    ∃ C : ℝ, ∀ x : X, ‖A ⟨_, rieszProjClosed_mem_domain hr hS x⟩‖ ≤ C * ‖x‖ := by
  obtain ⟨M, hM⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn (cr_cont hS)
  refine ⟨‖crK‖ * (2 * Real.pi * r * ((‖c‖ + r) * M + 1)), fun x ↦ ?_⟩
  obtain ⟨h, e⟩ := cr_P_mem hr hS x
  have e' : A ⟨_, rieszProjClosed_mem_domain hr hS x⟩ = A ⟨_, h⟩ := rfl
  rw [e', e, norm_smul]
  have hb : ‖∮ z in C(c, r), (z • resolvent A z x - x)‖ ≤
      2 * Real.pi * r * (((‖c‖ + r) * M + 1) * ‖x‖) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun z hz ↦ ?_
    have hzM := hM z hz
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hzM
    have hz' : ‖z‖ ≤ ‖c‖ + r := by
      have : ‖z - c‖ = r := by simpa [dist_eq_norm] using hz
      calc ‖z‖ = ‖c + (z - c)‖ := by rw [add_sub_cancel]
        _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
        _ = ‖c‖ + r := by rw [this]
    have hRx : ‖resolvent A z x‖ ≤ M * ‖x‖ := (resolvent A z).le_of_opNorm_le hzM x
    calc ‖z • resolvent A z x - x‖ ≤ ‖z • resolvent A z x‖ + ‖x‖ := norm_sub_le _ _
      _ = ‖z‖ * ‖resolvent A z x‖ + ‖x‖ := by rw [norm_smul]
      _ ≤ (‖c‖ + r) * (M * ‖x‖) + ‖x‖ := by
          gcongr
      _ = ((‖c‖ + r) * M + 1) * ‖x‖ := by ring
  calc ‖crK‖ * ‖∮ z in C(c, r), (z • resolvent A z x - x)‖
      ≤ ‖crK‖ * (2 * Real.pi * r * (((‖c‖ + r) * M + 1) * ‖x‖)) := by gcongr
    _ = _ := by ring

/-- On `ran P`, `μ − A` is invertible for `μ` outside the closed disc. -/
theorem existsUnique_range_closed (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) {μ : ℂ}
    (hμ : μ ∉ closedBall c r) {y : X}
    (hy : y ∈ LinearMap.range (rieszProjClosed A c r : X →ₗ[ℂ] X)) :
    ∃! x : X, x ∈ LinearMap.range (rieszProjClosed A c r : X →ₗ[ℂ] X) ∧
      ∃ h : x ∈ A.domain, μ • x - A ⟨x, h⟩ = y := by
  obtain ⟨h0, e0⟩ := cr_range_sol hr hS hμ y
  rw [cr_P_of_mem_range hr hS hy] at e0
  refine ⟨_, ⟨⟨_, rfl⟩, h0, e0⟩, ?_⟩
  rintro x ⟨hxV, hxD, hxe⟩
  have hu := cr_unique_range hr hS hμ
    (Submodule.sub_mem _ hxV (⟨_, rfl⟩ : rieszProjClosed A c r (crS A c r μ y) ∈
      LinearMap.range (rieszProjClosed A c r : X →ₗ[ℂ] X)))
    (A.domain.sub_mem hxD h0) (by
      rw [cr_map_sub hxD h0, smul_sub]
      rw [show ∀ a b u v : X, a - b - (u - v) = (a - u) - (b - v) from fun a b u v ↦ by abel,
        hxe, e0, sub_self])
  exact sub_eq_zero.1 hu

/-- On `ker P`, `μ − A` is invertible for `μ` inside the open disc. -/
theorem existsUnique_ker_closed (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) {μ : ℂ}
    (hμ : μ ∈ ball c r) {y : X}
    (hy : y ∈ LinearMap.ker (rieszProjClosed A c r : X →ₗ[ℂ] X)) :
    ∃! x : X, x ∈ LinearMap.ker (rieszProjClosed A c r : X →ₗ[ℂ] X) ∧
      ∃ h : x ∈ A.domain, μ • x - A ⟨x, h⟩ = y := by
  have hPy : rieszProjClosed A c r y = 0 := hy
  obtain ⟨h0, e0⟩ := cr_ker_sol hr hS hμ y
  rw [hPy, sub_zero] at e0
  have hK0 : rieszProjClosed A c r
      (rieszProjClosed A c r (crS A c r μ y) - crS A c r μ y) = 0 := by
    rw [map_sub, cr_PP hr hS, sub_self]
  refine ⟨_, ⟨hK0, h0, e0⟩, ?_⟩
  rintro x ⟨hxK, hxD, hxe⟩
  have hxK' : rieszProjClosed A c r x = 0 := hxK
  have hu := cr_unique_ker hr.le hS hμ (by rw [map_sub, hxK', hK0, sub_zero])
    (A.domain.sub_mem hxD h0) (by
      rw [cr_map_sub hxD h0, smul_sub]
      rw [show ∀ a b u v : X, a - b - (u - v) = (a - u) - (b - v) from fun a b u v ↦ by abel,
        hxe, e0, sub_self])
  exact sub_eq_zero.1 hu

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
      _ = _ := congrArg (fun y : X ↦ (z - μ)⁻¹ • y) he
  rw [cr_apply hr hS, hI, circleIntegral.integral_smul_const,
    circleIntegral.integral_sub_inv_of_mem_ball hμ, smul_smul, crK_mul, one_smul]

/-- If the spectrum meets the open disc, the Riesz projection is nonzero. -/
theorem rieszProjClosed_ne_zero (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A)
    (h : (spectrum A ∩ ball c r).Nonempty) : rieszProjClosed A c r ≠ 0 := by
  intro hP
  obtain ⟨μ, hμσ, hμ⟩ := h
  apply hμσ
  have hP0 : ∀ v : X, rieszProjClosed A c r v = 0 := fun v ↦ by rw [hP]; rfl
  refine ⟨rieszProjClosed A c r * crS A c r μ - crS A c r μ, fun y ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨h0, e0⟩ := cr_ker_sol hr hS hμ y
    rw [hP0 y, sub_zero] at e0
    exact ⟨h0, e0⟩
  · set y := μ • (x : X) - A x
    obtain ⟨h0, e0⟩ := cr_ker_sol hr hS hμ y
    rw [hP0 y, sub_zero] at e0
    change rieszProjClosed A c r (crS A c r μ y) - crS A c r μ y = x
    have hu := cr_unique_ker hr.le hS hμ (hP0 _) (A.domain.sub_mem h0 x.property)
      (by
        rw [cr_map_sub h0 x.property, smul_sub]
        rw [show ∀ a b u v : X, a - b - (u - v) = (a - u) - (b - v) from fun a b u v ↦ by abel,
          e0]
        exact sub_eq_zero.2 rfl)
    exact sub_eq_zero.1 hu

/-- A finite-rank Riesz projection isolates finitely many eigenvalues. -/
theorem finite_eigenvalues_of_finiteDimensional (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A)
    (hfin : FiniteDimensional ℂ (LinearMap.range (rieszProjClosed A c r : X →ₗ[ℂ] X))) :
    (spectrum A ∩ ball c r).Finite ∧ ∀ z ∈ spectrum A ∩ ball c r, HasEigenvalue A z := by
  set P := rieszProjClosed A c r with hPdef
  set V := LinearMap.range (P : X →ₗ[ℂ] X) with hV
  have hVD : ∀ v ∈ V, v ∈ A.domain := by
    rintro _ ⟨w, rfl⟩; exact rieszProjClosed_mem_domain hr hS w
  have hPV : ∀ v ∈ V, P v = v := fun v hv ↦ cr_P_of_mem_range hr hS hv
  have hAV : ∀ v (hv : v ∈ V), A ⟨v, hVD v hv⟩ = P (A ⟨v, hVD v hv⟩) := by
    intro v hv
    have h : A ⟨P v, rieszProjClosed_mem_domain hr hS v⟩ = P (A ⟨v, hVD v hv⟩) :=
      rieszProjClosed_commute hr hS ⟨v, hVD v hv⟩
    calc A ⟨v, hVD v hv⟩ = A ⟨P v, rieszProjClosed_mem_domain hr hS v⟩ := by
          congr 1; exact Subtype.ext (hPV v hv).symm
      _ = _ := h
  let B : V →ₗ[ℂ] V :=
    { toFun := fun v ↦ ⟨P (A ⟨v, hVD v v.property⟩), ⟨_, rfl⟩⟩
      map_add' := fun u v ↦ by
        apply Subtype.ext
        change P (A ⟨(u : X) + v, _⟩) = P (A ⟨u, _⟩) + P (A ⟨v, _⟩)
        rw [cr_map_add (hVD u u.property) (hVD v v.property), map_add]
      map_smul' := fun a v ↦ by
        apply Subtype.ext
        change P (A ⟨a • (v : X), _⟩) = a • P (A ⟨v, _⟩)
        rw [cr_map_smul a (hVD v v.property), map_smul] }
  have hBv : ∀ v : V, (B v : X) = A ⟨v, hVD v v.property⟩ := fun v ↦ (hAV v v.property).symm
  have hclaim : ∀ z ∈ spectrum A ∩ ball c r, Module.End.HasEigenvalue B z := by
    rintro z ⟨hzσ, hz⟩
    by_contra hne
    apply hzσ
    set L : V →ₗ[ℂ] V := z • LinearMap.id - B with hL
    have hinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      by_contra hv0
      apply hne
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv0⟩
      rw [Module.End.mem_eigenspace_iff]
      have : z • v - B v = 0 := hv
      exact (sub_eq_zero.1 this).symm
    have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.1 hinj
    let E := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
    let Einv : V →L[ℂ] V := LinearMap.toContinuousLinearMap (E.symm : V →ₗ[ℂ] V)
    let Pc : X →L[ℂ] V := P.codRestrict V (fun x ↦ ⟨x, rfl⟩)
    have hLv : ∀ v : V, (L v : X) = z • (v : X) - A ⟨v, hVD v v.property⟩ := fun v ↦ by
      change z • (v : X) - (B v : X) = _
      rw [hBv]
    refine ⟨V.subtypeL.comp (Einv.comp Pc) + (P * crS A c r z - crS A c r z), fun y ↦ ?_,
      fun x ↦ ?_⟩
    · set v1 : V := E.symm (Pc y)
      have hv1 : (v1 : X) ∈ A.domain := hVD v1 v1.property
      obtain ⟨h2, e2⟩ := cr_ker_sol hr hS hz y
      have hval : (V.subtypeL.comp (Einv.comp Pc) + (P * crS A c r z - crS A c r z)) y =
          (v1 : X) + (P (crS A c r z y) - crS A c r z y) := rfl
      rw [hval]
      refine ⟨A.domain.add_mem hv1 h2, ?_⟩
      rw [cr_map_add hv1 h2]
      have hEv : (L v1 : X) = P y := by
        have : L v1 = Pc y := E.apply_symm_apply (Pc y)
        rw [this]; rfl
      rw [smul_add, show ∀ a b u w : X, a + b - (u + w) = (a - u) + (b - w) from
        fun _ _ _ _ ↦ by abel, ← hLv, hEv, e2]
      abel
    · obtain ⟨x, hxD⟩ := x
      change (V.subtypeL.comp (Einv.comp Pc) + (P * crS A c r z - crS A c r z))
        (z • x - A ⟨x, hxD⟩) = x
      set y := z • x - A ⟨x, hxD⟩ with hy
      clear_value y
      have hPxV : P x ∈ V := ⟨x, rfl⟩
      have hc : A ⟨P x, rieszProjClosed_mem_domain hr hS x⟩ = P (A ⟨x, hxD⟩) :=
        rieszProjClosed_commute hr hS ⟨x, hxD⟩
      have hp1 : E.symm (Pc y) = ⟨P x, hPxV⟩ := by
        rw [LinearEquiv.symm_apply_eq]
        apply Subtype.ext
        change P y = (L ⟨P x, hPxV⟩ : X)
        rw [hLv]
        change P y = z • P x - A ⟨P x, rieszProjClosed_mem_domain hr hS x⟩
        rw [hc, hy, map_sub, map_smul]
      obtain ⟨h2, e2⟩ := cr_ker_sol hr hS hz y
      have hxP : x - P x ∈ A.domain :=
        A.domain.sub_mem hxD (rieszProjClosed_mem_domain hr hS x)
      have e3 : z • (x - P x) - A ⟨_, hxP⟩ = y - P y := by
        rw [cr_map_sub hxD (rieszProjClosed_mem_domain hr hS x), hc, hy, map_sub, map_smul]
        module
      have hx2 : P (crS A c r z y) - crS A c r z y = x - P x := by
        have hK1 : P (P (crS A c r z y) - crS A c r z y) = 0 := by
          rw [map_sub (P) (P (crS A c r z y)), cr_PP hr hS, sub_self]
        have hK2 : P (x - P x) = 0 := by rw [map_sub (P) x, cr_PP hr hS, sub_self]
        have hu := cr_unique_ker hr.le hS hz
          (u := (P (crS A c r z y) - crS A c r z y) - (x - P x))
          (by rw [map_sub (P) (P (crS A c r z y) - crS A c r z y), hK1, hK2, sub_self])
          (A.domain.sub_mem h2 hxP)
          (by
            rw [cr_map_sub h2 hxP, smul_sub,
              show ∀ a b u w : X, a - b - (u - w) = (a - u) - (b - w) from
                fun _ _ _ _ ↦ by abel, e2, e3, sub_self])
        exact sub_eq_zero.1 hu
      change ((E.symm (Pc y) : V) : X) + (P (crS A c r z y) - crS A c r z y) = x
      rw [hp1, hx2]
      exact add_sub_cancel _ _
  refine ⟨(Module.End.finite_hasEigenvalue B).subset fun z hz ↦ hclaim z hz, fun z hz ↦ ?_⟩
  obtain ⟨v, hv⟩ := (hclaim z hz).exists_hasEigenvector
  refine ⟨⟨v, hVD v v.property⟩, fun h ↦ hv.2 (Subtype.ext h), ?_⟩
  rw [← hBv, Module.End.mem_eigenspace_iff.1 hv.1]
  rfl

end Spectral
