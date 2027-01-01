import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.Closed
import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.AnalyticFredholm
import Mathlib.Analysis.Complex.Liouville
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

/-- An operator that commutes with the values of a continuous function commutes with its circle
integral. -/
theorem commute_circleIntegral {f : ℂ → X →L[ℂ] X} {B : X →L[ℂ] X} (hr : 0 ≤ r)
    (hf : ContinuousOn f (sphere c r)) (h : ∀ z ∈ sphere c r, Commute B (f z)) :
    Commute B (∮ z in C(c, r), f z) := by
  have hi := hf.circleIntegrable hr
  have h1 := AnalyticFredholmAux.circleIntegral_clm (ContinuousLinearMap.mul ℂ (X →L[ℂ] X) B) hi
  have h2 := AnalyticFredholmAux.circleIntegral_clm
    ((ContinuousLinearMap.mul ℂ (X →L[ℂ] X)).flip B) hi
  exact h1.symm.trans ((circleIntegral.integral_congr hr fun z hz ↦ (h z hz).eq).trans h2)

/-- If `sphere c r ⊆ resolventSet A`, then `resolvent A` is continuous on `sphere c r`. -/
private theorem cr_cont (hS : sphere c r ⊆ resolventSet A) :
    ContinuousOn (resolvent A) (sphere c r) :=
  (analyticOnNhd_resolvent A).continuousOn.mono hS

omit [CompleteSpace X] in
/-- If `S = R(z₀) (B + (z₀ − μ) S)`, then `S` maps into `D(A)` and `(μ − A) S = B`. -/
private theorem sub_apply_of_eq_resolvent_mul {z₀ μ : ℂ} (hz₀ : z₀ ∈ resolventSet A)
    {S B : X →L[ℂ] X} (h : S = resolvent A z₀ * (B + (z₀ - μ) • S)) (y : X) :
    ∃ h : S y ∈ A.domain, μ • S y - A ⟨S y, h⟩ = B y := by
  have hv : S y = resolvent A z₀ (B y + (z₀ - μ) • S y) := congrArg (fun T : X →L[ℂ] X ↦ T y) h
  have e := smul_sub_apply_resolvent hz₀ (B y + (z₀ - μ) • S y)
  simp only [← hv] at e
  exact ⟨hv ▸ resolvent_mem_domain hz₀ _, by linear_combination (norm := module) e⟩

omit [CompleteSpace X] in
/-- A bounded operator that commutes with one resolvent of `A` maps `D(A)` into itself and
commutes with `A` there. -/
theorem apply_eq_of_commute_resolvent {z₀ : ℂ} (hz₀ : z₀ ∈ resolventSet A) {B : X →L[ℂ] X}
    (h : Commute B (resolvent A z₀)) (x : A.domain) :
    ∃ h : B x ∈ A.domain, A ⟨B x, h⟩ = B (A x) := by
  have hv : B x = resolvent A z₀ (B (z₀ • (x : X) - A x)) := by
    conv_lhs => rw [← resolvent_smul_sub hz₀ x]
    exact congrArg (fun T : X →L[ℂ] X ↦ T _) h.eq
  have e := smul_sub_apply_resolvent hz₀ (B (z₀ • (x : X) - A x))
  simp only [← hv] at e
  exact ⟨hv ▸ resolvent_mem_domain hz₀ _,
    sub_right_injective (e.trans (by rw [map_sub, map_smul]))⟩

/-- An annulus `r ≤ |z − c| ≤ r₂` with `r < r₂` inside the resolvent set. -/
private theorem cr_annulus (hS : sphere c r ⊆ resolventSet A) :
    ∃ r₂ > r, ∀ z, r ≤ dist z c → dist z c ≤ r₂ → z ∈ resolventSet A := by
  obtain ⟨a, ha, h⟩ := ((isCompact_closedBall c (r + 1)).inter_right
    (isClosed_spectrum A)).exists_forall_le' (a := (0 : ℝ)) (f := fun z ↦ |dist z c - r|)
    (by fun_prop) fun z hz ↦ abs_pos.2 (sub_ne_zero.2 fun h ↦ hz.2 (hS h))
  have h1 := min_le_left (a / 2) 1
  have h2 := min_le_right (a / 2) 1
  refine ⟨r + min (a / 2) 1, lt_add_of_pos_right _ (by positivity), fun z hz hz' ↦ ?_⟩
  by_contra hn
  have h3 := h z ⟨mem_closedBall.2 (by linarith), hn⟩
  rw [abs_of_nonneg (sub_nonneg.2 hz)] at h3
  linarith

omit [CompleteSpace X] in
/-- `R(z) = R(z₀) (1 + (z₀ − z) R(z))`. -/
private theorem cr_factor {z₀ z : ℂ} (hz₀ : z₀ ∈ resolventSet A) (hz : z ∈ resolventSet A) :
    resolvent A z = resolvent A z₀ * (1 + (z₀ - z) • resolvent A z) := by
  rw [mul_add, mul_one, mul_smul_comm]
  linear_combination (norm := module) -resolvent_sub_resolvent hz₀ hz

/-- `P = R(z₀) Y` with `Y` bounded. -/
private theorem cr_exists_eq_mul (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) :
    ∃ z₀ ∈ resolventSet A, ∃ Y : X →L[ℂ] X, rieszProjClosed A c r = resolvent A z₀ * Y := by
  have hz₀ : c + r ∈ resolventSet A := hS (by simp [abs_of_pos hr])
  have hc : ContinuousOn (fun z ↦ 1 + (c + r - z) • resolvent A z) (sphere c r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul (cr_cont hS))
  refine ⟨_, hz₀, crK • ∮ z in C(c, r), (1 + (c + r - z) • resolvent A z), ?_⟩
  rw [mul_smul_comm, rieszProjClosed]
  congr 1
  exact (circleIntegral.integral_congr hr.le fun z hz ↦ cr_factor hz₀ (hS hz)).trans
    (AnalyticFredholmAux.circleIntegral_clm
      (ContinuousLinearMap.mul ℂ (X →L[ℂ] X) (resolvent A (c + r))) (hc.circleIntegrable hr.le))

/-! ### The operator `S_μ = (2πi)⁻¹ ∮ (μ − z)⁻¹ R(z) dz` -/

/-- `S_μ = (2πi)⁻¹ ∮_{C(c, r)} (μ − z)⁻¹ R(z) dz`. -/
private def crS (A : X →ₗ.[ℂ] X) (c : ℂ) (r : ℝ) (μ : ℂ) : X →L[ℂ] X :=
  crK • ∮ z in C(c, r), (μ - z)⁻¹ • resolvent A z

/-- `(2πi)⁻¹ ∮_{C(c, r)} (μ − z)⁻¹ dz`, which is `0` outside and `-1` inside the circle. -/
private def crW (c : ℂ) (r : ℝ) (μ : ℂ) : ℂ := crK * ∮ z in C(c, r), (μ - z)⁻¹

/-- `crW` vanishes outside the closed disc. -/
private theorem crW_of_notMem {μ : ℂ} (hr : 0 ≤ r) (hμ : μ ∉ closedBall c r) : crW c r μ = 0 := by
  have hne : ∀ z ∈ closedBall c r, μ - z ≠ 0 := fun z hz h ↦ hμ (sub_eq_zero.1 h ▸ hz)
  have h0 : (∮ z in C(c, r), (μ - z)⁻¹) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr Set.countable_empty
      ((continuousOn_const.sub continuousOn_id).inv₀ hne) fun z hz ↦
        ((differentiableAt_const μ).sub differentiableAt_id).inv
          (hne z (ball_subset_closedBall hz.1))
  rw [crW, h0, mul_zero]

/-- `crW` is `-1` inside the disc. -/
private theorem crW_of_mem {μ : ℂ} (hμ : μ ∈ ball c r) : crW c r μ = -1 := by
  have h (z : ℂ) : (μ - z)⁻¹ = (-1 : ℂ) * (z - μ)⁻¹ := by rw [← neg_sub, inv_neg, neg_one_mul]
  simp only [crW, h]
  rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball hμ,
    mul_left_comm, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), mul_one]

omit [CompleteSpace X] in
/-- The function `z ↦ (μ - z)⁻¹` is continuous on a circle that does not contain `μ`. -/
private theorem cr_inv_cont {μ : ℂ} (hμ : μ ∉ sphere c r) :
    ContinuousOn (fun z ↦ (μ - z)⁻¹) (sphere c r) :=
  (continuousOn_const.sub continuousOn_id).inv₀ fun _ hz h ↦ hμ (sub_eq_zero.1 h ▸ hz)

/-- `S_μ = R(z₀) (P + w + (z₀ − μ) S_μ)`, that is `(μ − A) S_μ = P + w` with `w = crW c r μ`. -/
private theorem crS_eq (hr : 0 ≤ r) (hS : sphere c r ⊆ resolventSet A) {z₀ μ : ℂ}
    (hz₀ : z₀ ∈ resolventSet A) (hμ : μ ∉ sphere c r) :
    crS A c r μ = resolvent A z₀ *
      (rieszProjClosed A c r + crW c r μ • 1 + (z₀ - μ) • crS A c r μ) := by
  have hg := cr_inv_cont hμ
  have i1 := (cr_cont hS).circleIntegrable hr
  have h2 : ContinuousOn (fun z ↦ (μ - z)⁻¹ • (1 : X →L[ℂ] X)) (sphere c r) :=
    hg.smul continuousOn_const
  have i2 := h2.circleIntegrable hr
  have i12 : CircleIntegrable (fun z ↦ resolvent A z + (μ - z)⁻¹ • 1) c r := i1.add i2
  have h3 : ContinuousOn (fun z ↦ (z₀ - μ) • (μ - z)⁻¹ • resolvent A z) (sphere c r) :=
    (hg.smul (cr_cont hS)).const_smul (z₀ - μ)
  have e : rieszProjClosed A c r + crW c r μ • 1 + (z₀ - μ) • crS A c r μ =
      crK • ∮ z in C(c, r), (resolvent A z + (μ - z)⁻¹ • 1 +
        (z₀ - μ) • (μ - z)⁻¹ • resolvent A z) := by
    rw [circleIntegral.integral_add i12 (h3.circleIntegrable hr),
      circleIntegral.integral_add i1 i2, circleIntegral.integral_smul_const,
      circleIntegral.integral_smul, smul_add, smul_add, rieszProjClosed, crS, crW, mul_smul,
      smul_comm (z₀ - μ)]
  rw [e, mul_smul_comm, crS]
  congr 1
  refine (circleIntegral.integral_congr hr fun z hz ↦ ?_).trans
    (AnalyticFredholmAux.circleIntegral_clm
      (ContinuousLinearMap.mul ℂ (X →L[ℂ] X) (resolvent A z₀))
      ((((cr_cont hS).add h2).add h3).circleIntegrable hr))
  have hg1 : (μ - z)⁻¹ * (μ - z) = 1 :=
    inv_mul_cancel₀ fun h ↦ hμ (sub_eq_zero.1 h ▸ hz)
  simp only [ContinuousLinearMap.mul_apply', mul_add, mul_smul_comm, mul_one]
  linear_combination (norm := module) (-(μ - z)⁻¹) • resolvent_sub_resolvent hz₀ (hS hz) +
    hg1 • (resolvent A z₀ * resolvent A z)

/-- An operator commuting with the resolvents on the circle commutes with `P`. -/
private theorem cr_commute (hr : 0 ≤ r) (hS : sphere c r ⊆ resolventSet A) {B : X →L[ℂ] X}
    (h : ∀ z ∈ sphere c r, Commute B (resolvent A z)) : Commute B (rieszProjClosed A c r) :=
  (commute_circleIntegral hr (cr_cont hS) h).smul_right _

/-- An operator commuting with the resolvents on the circle commutes with `S_μ`. -/
private theorem crS_commute (hr : 0 ≤ r) (hS : sphere c r ⊆ resolventSet A) {μ : ℂ}
    (hμ : μ ∉ sphere c r) {B : X →L[ℂ] X}
    (h : ∀ z ∈ sphere c r, Commute B (resolvent A z)) : Commute B (crS A c r μ) :=
  (commute_circleIntegral (f := fun z ↦ (μ - z)⁻¹ • resolvent A z) hr
    ((cr_inv_cont hμ).smul (cr_cont hS)) fun z hz ↦
    (h z hz).smul_right _).smul_right _

/-- `P` commutes with `S_μ`. -/
private theorem crS_commute_P (hr : 0 ≤ r) (hS : sphere c r ⊆ resolventSet A) {μ : ℂ}
    (hμ : μ ∉ sphere c r) : Commute (rieszProjClosed A c r) (crS A c r μ) :=
  crS_commute hr hS hμ fun _ hz ↦
    (cr_commute hr hS fun _ hw ↦ commute_resolvent (hS hz) (hS hw)).symm

/-- `S_μ` inverts `μ − A` on both sides up to `P + w`, where `w = crW c r μ`. -/
private theorem crS_spec (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) {μ : ℂ}
    (hμ : μ ∉ sphere c r) :
    (∀ y, ∃ h : crS A c r μ y ∈ A.domain, μ • crS A c r μ y - A ⟨_, h⟩ =
      rieszProjClosed A c r y + crW c r μ • y) ∧
    ∀ x : A.domain, crS A c r μ (μ • (x : X) - A x) =
      rieszProjClosed A c r x + crW c r μ • (x : X) := by
  have hz₀ : c + r ∈ resolventSet A := hS (by simp [abs_of_pos hr])
  have h1 := sub_apply_of_eq_resolvent_mul hz₀ (crS_eq hr.le hS hz₀ hμ)
  refine ⟨h1, fun x ↦ ?_⟩
  obtain ⟨h, e⟩ := apply_eq_of_commute_resolvent hz₀
    (crS_commute hr.le hS hμ fun _ hz ↦ commute_resolvent hz₀ (hS hz)).symm x
  rw [map_sub, map_smul, ← e]
  exact (h1 x).2

/-- Inside the disc, `-S_μ` inverts `μ − A` on both sides modulo `P`. -/
private theorem crS_inv (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) {μ : ℂ}
    (hμ : μ ∈ ball c r) :
    (∀ y, ∃ h : (-crS A c r μ) y ∈ A.domain, μ • (-crS A c r μ) y - A ⟨_, h⟩ =
      y - rieszProjClosed A c r y) ∧
    ∀ x : A.domain, (-crS A c r μ) (μ • (x : X) - A x) = x - rieszProjClosed A c r x := by
  obtain ⟨h1, h2⟩ := crS_spec hr hS (mem_ball.1 hμ).ne
  rw [crW_of_mem hμ] at h1 h2
  refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨h, e⟩ := h1 y
    refine ⟨A.domain.neg_mem h, ?_⟩
    change μ • -(crS A c r μ y) - A (-⟨_, h⟩) = _
    rw [LinearPMap.map_neg]
    linear_combination (norm := module) -e
  · rw [neg_apply, h2]
    module

/-- `μ ↦ S_μ` is holomorphic inside the circle. -/
private theorem differentiableOn_crS (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) :
    DifferentiableOn ℂ (crS A c r) (ball c r) := by
  lift r to NNReal using hr.le
  have h := (hasFPowerSeriesOn_cauchy_integral ((cr_cont hS).circleIntegrable hr.le)
    (by exact_mod_cast hr)).differentiableOn.neg
  rw [Metric.eball_coe] at h
  refine h.congr fun μ _ ↦ ?_
  have e (z : ℂ) : (μ - z)⁻¹ • resolvent A z = (-1 : ℂ) • (z - μ)⁻¹ • resolvent A z := by
    rw [← neg_sub, inv_neg, neg_smul, neg_one_smul]
  simp only [crS, e]
  rw [circleIntegral.integral_smul, neg_one_smul, smul_neg]
  rfl

/-- Inside the circle, `S_μ = R(μ) (P − 1)` at the points of the resolvent set. -/
private theorem crS_eq_resolvent_mul (hS : sphere c r ⊆ resolventSet A) {μ : ℂ}
    (hμ : μ ∈ ball c r) (hμA : μ ∈ resolventSet A) :
    crS A c r μ = resolvent A μ * (rieszProjClosed A c r - 1) := by
  have h := crS_eq (dist_nonneg.trans (mem_ball.1 hμ).le) hS hμA (mem_ball.1 hμ).ne
  rwa [crW_of_mem hμ, sub_self, zero_smul, add_zero, neg_one_smul, ← sub_eq_add_neg] at h

/-- If `0 < r` and `sphere c r ⊆ resolventSet A`, then `rieszProjClosed A c r * rieszProjClosed A
c r` equals `rieszProjClosed A c r`. -/
theorem rieszProjClosed_mul_self (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) :
    rieszProjClosed A c r * rieszProjClosed A c r = rieszProjClosed A c r := by
  obtain ⟨r₂, hr₂, hann⟩ := cr_annulus hS
  have hS₂ : sphere c r₂ ⊆ resolventSet A := fun w hw ↦
    hann w (by rw [mem_sphere.1 hw]; exact hr₂.le) (mem_sphere.1 hw).le
  have hA : closedBall c r₂ \ ball c r ⊆ resolventSet A := fun z hz ↦
    hann z (not_lt.1 hz.2) hz.1
  have hP : rieszProjClosed A c r₂ = rieszProjClosed A c r := congrArg (crK • ·) <|
    Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hr₂.le
      Set.countable_empty ((analyticOnNhd_resolvent A).continuousOn.mono hA) fun z hz ↦
        (analyticOnNhd_resolvent A z (hA ⟨ball_subset_closedBall hz.1.1, fun h ↦
          hz.1.2 (ball_subset_closedBall h)⟩)).differentiableAt
  -- `P (P − 1) = (2πi)⁻¹ ∮ R(z) (P − 1) dz = (2πi)⁻¹ ∮ S_z dz = 0`, with `S` on the larger circle
  have h0 : rieszProjClosed A c r * (rieszProjClosed A c r - 1) = 0 := by
    have hd := differentiableOn_crS (hr.trans hr₂) hS₂
    have h := AnalyticFredholmAux.circleIntegral_eq_zero_of_diffOn hr.le hr₂ hd
    rw [circleIntegral.integral_congr hr.le fun z hz ↦ (crS_eq_resolvent_mul hS₂
      (sphere_subset_closedBall.trans (closedBall_subset_ball hr₂) hz) (hS hz)).trans
        (by rw [hP])] at h
    have h' := AnalyticFredholmAux.circleIntegral_clm ((ContinuousLinearMap.mul ℂ
      (X →L[ℂ] X)).flip (rieszProjClosed A c r - 1)) ((cr_cont hS).circleIntegrable hr.le)
    conv_lhs => enter [1]; rw [rieszProjClosed]
    rw [smul_mul_assoc]
    exact (congrArg (crK • ·) (h'.symm.trans h)).trans (smul_zero _)
  rwa [mul_sub, mul_one, sub_eq_zero] at h0

/-- If `0 < r` and `sphere c r ⊆ resolventSet A`, then `rieszProjClosed A c r x` belongs to
`A.domain`. -/
theorem rieszProjClosed_mem_domain (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) (x : X) :
    rieszProjClosed A c r x ∈ A.domain := by
  obtain ⟨z₀, hz₀, Y, hY⟩ := cr_exists_eq_mul hr hS
  exact hY ▸ resolvent_mem_domain hz₀ (Y x)

/-- `P` maps `D(A)` into itself and commutes with `A` there. -/
theorem rieszProjClosed_commute (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A)
    (x : A.domain) :
    A ⟨_, rieszProjClosed_mem_domain hr hS x⟩ = rieszProjClosed A c r (A x) := by
  obtain ⟨z₀, hz₀, -⟩ := cr_exists_eq_mul hr hS
  exact (apply_eq_of_commute_resolvent hz₀ (cr_commute hr.le hS fun _ hz ↦
    commute_resolvent hz₀ (hS hz)).symm x).2

/-- `A P` is a bounded operator. -/
theorem exists_bound_generator_rieszProjClosed (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) :
    ∃ C : ℝ, ∀ x : X, ‖A ⟨_, rieszProjClosed_mem_domain hr hS x⟩‖ ≤ C * ‖x‖ := by
  obtain ⟨z₀, hz₀, Y, hY⟩ := cr_exists_eq_mul hr hS
  refine ⟨‖z₀ • rieszProjClosed A c r - Y‖, fun x ↦ ?_⟩
  obtain ⟨h, e⟩ := sub_apply_of_eq_resolvent_mul (S := rieszProjClosed A c r) (μ := z₀) hz₀
    (by rw [sub_self, zero_smul, add_zero, hY]) x
  have e' : A ⟨_, h⟩ = (z₀ • rieszProjClosed A c r - Y) x := by
    change _ = z₀ • rieszProjClosed A c r x - Y x
    rw [← e, sub_sub_cancel]
  exact e' ▸ (z₀ • rieszProjClosed A c r - Y).le_opNorm x

/-- Outside the closed disc, `μ − A` has a bounded inverse on `ran P`: an `S` commuting with `P`
with `(μ − A) S = P`, and `S (μ − A) = P` on `D(A)`. -/
theorem exists_inverse_on_range_rieszProjClosed (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A)
    {μ : ℂ} (hμ : μ ∉ closedBall c r) : ∃ S : X →L[ℂ] X, Commute (rieszProjClosed A c r) S ∧
      (∀ y, ∃ h : S y ∈ A.domain, μ • S y - A ⟨S y, h⟩ = rieszProjClosed A c r y) ∧
        ∀ x : A.domain, S (μ • (x : X) - A x) = rieszProjClosed A c r x := by
  have hμs : μ ∉ sphere c r := fun h ↦ hμ (sphere_subset_closedBall h)
  have h := crS_spec hr hS hμs
  simp only [crW_of_notMem hr.le hμ, zero_smul, add_zero] at h
  exact ⟨_, crS_commute_P hr.le hS hμs, h⟩

/-- On `ran P`, `μ − A` is invertible for `μ` outside the closed disc. -/
theorem existsUnique_range_closed (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) {μ : ℂ}
    (hμ : μ ∉ closedBall c r) {y : X}
    (hy : y ∈ LinearMap.range (rieszProjClosed A c r : X →ₗ[ℂ] X)) :
    ∃! x : X, x ∈ LinearMap.range (rieszProjClosed A c r : X →ₗ[ℂ] X) ∧
      ∃ h : x ∈ A.domain, μ • x - A ⟨x, h⟩ = y := by
  have hP {v : X} (hv : v ∈ LinearMap.range (rieszProjClosed A c r : X →ₗ[ℂ] X)) :
      rieszProjClosed A c r v = v := by
    obtain ⟨u, rfl⟩ := hv
    exact congrArg (fun T : X →L[ℂ] X ↦ T u) (rieszProjClosed_mul_self hr hS)
  obtain ⟨S, hPS, h1, h2⟩ := exists_inverse_on_range_rieszProjClosed hr hS hμ
  refine ⟨S y, ⟨⟨S y, ?_⟩, by simpa only [hP hy] using h1 y⟩, ?_⟩
  · exact (congrArg (fun T : X →L[ℂ] X ↦ T y) hPS.eq).trans (congrArg S (hP hy))
  · rintro x ⟨hx, hxD, rfl⟩
    exact ((h2 ⟨x, hxD⟩).trans (hP hx)).symm

/-- On `ker P`, `μ − A` is invertible for `μ` inside the open disc. -/
theorem existsUnique_ker_closed (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A) {μ : ℂ}
    (hμ : μ ∈ ball c r) {y : X}
    (hy : y ∈ LinearMap.ker (rieszProjClosed A c r : X →ₗ[ℂ] X)) :
    ∃! x : X, x ∈ LinearMap.ker (rieszProjClosed A c r : X →ₗ[ℂ] X) ∧
      ∃ h : x ∈ A.domain, μ • x - A ⟨x, h⟩ = y := by
  have hμs : μ ∉ sphere c r := (mem_ball.1 hμ).ne
  have hy : rieszProjClosed A c r y = 0 := hy
  obtain ⟨h1, h2⟩ := crS_inv hr hS hμ
  refine ⟨-crS A c r μ y, ⟨?_, by simpa [hy] using h1 y⟩, ?_⟩
  · have h := congrArg (fun T : X →L[ℂ] X ↦ T y) (crS_commute_P hr.le hS hμs).eq
    simpa [hy] using h
  · rintro x ⟨hx, hxD, rfl⟩
    have hx : rieszProjClosed A c r x = 0 := hx
    simpa [hx] using (h2 ⟨x, hxD⟩).symm

/-- The Riesz projection fixes eigenvectors with eigenvalue inside its contour. -/
theorem rieszProjClosed_apply_eq_self_of_eigen (hr : 0 ≤ r)
    (hS : sphere c r ⊆ resolventSet A) {μ : ℂ} (hμ : μ ∈ ball c r)
    (x : A.domain) (hx : A x = μ • (x : X)) :
    rieszProjClosed A c r x = x := by
  have h := (crS_inv (hr.lt_of_ne' fun h ↦ by simp [h] at hμ) hS hμ).2 x
  rw [hx, sub_self, map_zero] at h
  exact (sub_eq_zero.1 h.symm).symm

/-- If the spectrum meets the open disc, the Riesz projection is nonzero. -/
theorem rieszProjClosed_ne_zero (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A)
    (h : (spectrum A ∩ ball c r).Nonempty) : rieszProjClosed A c r ≠ 0 := by
  intro hP
  obtain ⟨μ, hμσ, hμ⟩ := h
  exact hμσ ⟨-crS A c r μ, by simpa [HasResolventAt, hP] using crS_inv hr hS hμ⟩

/-- If the spectrum lies in the disc and the resolvent tends to zero at infinity, as for a bounded
operator, the Riesz projection is the identity: `R(μ) (P − 1)` extends to an entire function by
`S_μ`, and it vanishes by Liouville's theorem. -/
theorem rieszProjClosed_eq_one (hr : 0 < r) (h : spectrum A ⊆ ball c r)
    (hlim : Tendsto (resolvent A) (Bornology.cobounded ℂ) (𝓝 0)) :
    rieszProjClosed A c r = 1 := by
  classical
  have hS : sphere c r ⊆ resolventSet A := fun z hz ↦ by_contra fun hn ↦ (h hn).ne hz
  set D := rieszProjClosed A c r - 1
  let f (μ : ℂ) := if μ ∈ resolventSet A then resolvent A μ * D else crS A c r μ
  have hd : Differentiable ℂ f := fun μ ↦ by
    by_cases hμ : μ ∈ resolventSet A
    · exact ((analyticOnNhd_resolvent A μ hμ).differentiableAt.mul_const D).congr_of_eventuallyEq
        (eventually_of_mem ((isOpen_resolventSet A).mem_nhds hμ) fun w hw ↦ ite_eq_left hw)
    · have hb := isOpen_ball.mem_nhds (h hμ)
      refine ((differentiableOn_crS hr hS).differentiableAt hb).congr_of_eventuallyEq
        (eventually_of_mem hb fun w hw ↦ ?_)
      by_cases hwA : w ∈ resolventSet A
      · exact (ite_eq_left hwA).trans (crS_eq_resolvent_mul hS hw hwA).symm
      · exact ite_eq_right hwA
  have hf : Tendsto f (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    refine (by simpa using hlim.mul_const D : Tendsto _ _ (𝓝 (0 : X →L[ℂ] X))).congr' ?_
    filter_upwards [Bornology.isBounded_def.1 (isBounded_ball.subset h)] with μ hμ
    exact (ite_eq_left (not_not.1 hμ)).symm
  have hz : c + r ∈ resolventSet A := hS (by simp [abs_of_pos hr])
  have h0 := (ite_eq_left hz).symm.trans (hd.apply_eq_of_tendsto_cocompact (c + r) hf)
  refine sub_eq_zero.1 (ContinuousLinearMap.ext fun y ↦ ?_)
  have hy : resolvent A (c + r) (D y) = 0 := congrArg (fun T : X →L[ℂ] X ↦ T y) h0
  have h1 := smul_sub_apply_resolvent hz (D y)
  simp only [hy, smul_zero, zero_sub] at h1
  exact h1.symm.trans (neg_eq_zero.2 (A.map_zero))

omit [CompleteSpace X] in
/-- Let `P` be a bounded idempotent with finite-dimensional range in `D(A)` that commutes with `A`.
If for every `z ∈ Z` the operator `z − A` has a bounded inverse modulo `P`, that is an `S` with
`(z − A) S = 1 − P` and `S (z − A) = 1 − P` on `D(A)`, then `A` has only finitely many spectral
values in `Z`, and they are eigenvalues. -/
theorem finite_spectrum_inter_of_finiteDimensional_range {A : X →ₗ.[ℂ] X} {P : X →L[ℂ] X}
    [FiniteDimensional ℂ (LinearMap.range (P : X →ₗ[ℂ] X))] (hPP : P * P = P)
    (hPD : ∀ x, P x ∈ A.domain) (hPA : ∀ x : A.domain, A ⟨P x, hPD x⟩ = P (A x)) {Z : Set ℂ}
    (hZ : ∀ z ∈ Z, ∃ S : X →L[ℂ] X,
      (∀ y, ∃ h : S y ∈ A.domain, z • S y - A ⟨S y, h⟩ = y - P y) ∧
        ∀ x : A.domain, S (z • (x : X) - A x) = x - P x) :
    (spectrum A ∩ Z).Finite ∧ ∀ z ∈ spectrum A ∩ Z, HasEigenvalue A z := by
  set V := LinearMap.range (P : X →ₗ[ℂ] X)
  have hVD : V ≤ A.domain := by rintro _ ⟨x, rfl⟩; exact hPD x
  -- the restriction of `A` to `ran P`
  let B : Module.End ℂ V := (A.toFun ∘ₗ Submodule.inclusion hVD).codRestrict V <| by
    rintro ⟨_, x, rfl⟩
    have e : (⟨P x, hPD x⟩ : A.domain) = ⟨P (P x), hPD (P x)⟩ :=
      Subtype.ext (congrArg (fun T : X →L[ℂ] X ↦ T x) hPP).symm
    exact ⟨A ⟨P x, hPD x⟩, (hPA ⟨P x, hPD x⟩).symm.trans (congrArg A e).symm⟩
  have hB (v : V) : (B v : X) = A ⟨v, hVD v.property⟩ := rfl
  have key : ∀ z ∈ spectrum A ∩ Z, B.HasEigenvalue z := by
    rintro z ⟨hzA, hz⟩
    by_contra hne
    obtain ⟨S, h1, h2⟩ := hZ z hz
    have hinj : Function.Injective (z • 1 - B : Module.End ℂ V) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv ↦ by_contra fun hv0 ↦ hne ?_
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.2 (sub_eq_zero.1 hv).symm, hv0⟩
    let e := LinearEquiv.ofInjectiveEndo _ hinj
    have he (v : V) : (e v : X) = z • (v : X) - A ⟨v, hVD v.property⟩ := rfl
    refine hzA ⟨V.subtypeL ∘L LinearMap.toContinuousLinearMap (e.symm : V →ₗ[ℂ] V) ∘L
      P.codRestrict V (fun x ↦ ⟨x, rfl⟩) + S, fun y ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨h, h'⟩ := h1 y
      set v := e.symm ⟨P y, y, rfl⟩
      have hv : z • (v : X) - A ⟨v, hVD v.property⟩ = P y := by
        rw [← he, LinearEquiv.apply_symm_apply]
      refine ⟨A.domain.add_mem (hVD v.property) h, ?_⟩
      change z • ((v : X) + S y) - A (⟨v, hVD v.property⟩ + ⟨S y, h⟩) = y
      rw [LinearPMap.map_add]
      linear_combination (norm := module) hv + h'
    · have hx : e.symm ⟨P (z • (x : X) - A x), _, rfl⟩ = ⟨P x, x, rfl⟩ := by
        refine e.symm_apply_eq.2 (Subtype.ext (Eq.trans ?_ (he _).symm))
        exact (map_sub P _ _).trans (congrArg₂ _ (map_smul P _ _) (hPA x).symm)
      change (e.symm ⟨P (z • (x : X) - A x), _, rfl⟩ : X) + S (z • (x : X) - A x) = x
      rw [hx, h2, add_sub_cancel]
  refine ⟨B.finite_hasEigenvalue.subset key, fun z hz ↦ ?_⟩
  obtain ⟨v, hv⟩ := (key z hz).exists_hasEigenvector
  exact ⟨⟨v, hVD v.property⟩, fun h ↦ hv.2 (Subtype.ext h),
    congrArg Subtype.val hv.apply_eq_smul⟩

/-- A finite-rank Riesz projection isolates finitely many eigenvalues. -/
theorem finite_eigenvalues_of_finiteDimensional (hr : 0 < r) (hS : sphere c r ⊆ resolventSet A)
    (hfin : FiniteDimensional ℂ (LinearMap.range (rieszProjClosed A c r : X →ₗ[ℂ] X))) :
    (spectrum A ∩ ball c r).Finite ∧ ∀ z ∈ spectrum A ∩ ball c r, HasEigenvalue A z :=
  finite_spectrum_inter_of_finiteDimensional_range (rieszProjClosed_mul_self hr hS)
    (rieszProjClosed_mem_domain hr hS) (rieszProjClosed_commute hr hS) fun _ hz ↦
      ⟨_, crS_inv hr hS hz⟩

end Spectral
