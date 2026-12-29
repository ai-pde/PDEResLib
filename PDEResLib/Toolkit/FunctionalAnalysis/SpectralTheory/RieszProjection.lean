import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.RieszSchauder
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Riesz projections of bounded operators

For a bounded operator `T` on a complex Banach space and a circle `C(c, r)` that avoids the
spectrum, the **Riesz projection**

  `P = (2πi)⁻¹ ∮_{C(c, r)} (z − T)⁻¹ dz`

is a bounded idempotent commuting with `T`. It splits the spectrum: on `ran P` the operator
`μ − T` is invertible for `μ` outside the closed disc, and on `ker P` for `μ` inside the open
disc.

## Main statements

* `rieszProj_mul_self`, `commute_rieszProj`, `commute_rieszProj_of_commute`;
* `rieszProj_eq_zero`, `rieszProj_eq_one`: no spectrum inside, all spectrum inside;
* `rieszProj_ne_zero`: spectrum inside the disc gives a nonzero projection;
* `existsUnique_range`, `existsUnique_ker`: the spectral splitting;
* `range_rieszProj_eq_ker_pow`: for a compact operator and an isolated `μ ≠ 0`, the range of the
  projection is the generalized eigenspace `ker (T − μ)ᵐ`, finite-dimensional.
-/

open Filter Topology Metric

noncomputable section

namespace Spectral

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The Riesz projection `(2πi)⁻¹ ∮_{C(c, r)} (z − T)⁻¹ dz`. -/
def rieszProj (T : X →L[ℂ] X) (c : ℂ) (r : ℝ) : X →L[ℂ] X :=
  (2 * Real.pi * Complex.I)⁻¹ • circleIntegral (fun z ↦ _root_.resolvent T z) c r

variable {T : X →L[ℂ] X} {c : ℂ} {r : ℝ}

/-! ### Auxiliary facts about the resolvent and circle integrals -/

section Aux

omit [CompleteSpace X] in
/-- `(2 * Real.pi * Complex.I : ℂ)` is nonzero. -/
private theorem rp_two_pi_I_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

omit [CompleteSpace X] in
/-- If `z` lies outside `_root_.spectrum ℂ T`, then `algebraMap ℂ (X →L[ℂ] X) z - T` is a unit. -/
private theorem rp_isUnit {z : ℂ} (hz : z ∉ _root_.spectrum ℂ T) :
    IsUnit (algebraMap ℂ (X →L[ℂ] X) z - T) :=
  spectrum.notMem_iff.mp hz

omit [CompleteSpace X] in
/-- If `z` lies outside `_root_.spectrum ℂ T`, then `(algebraMap ℂ (X →L[ℂ] X) z - T) *
_root_.resolvent T z` equals one. -/
private theorem rp_sub_mul_res {z : ℂ} (hz : z ∉ _root_.spectrum ℂ T) :
    (algebraMap ℂ (X →L[ℂ] X) z - T) * _root_.resolvent T z = 1 := by
  rw [resolvent]; exact Ring.mul_inverse_cancel _ (rp_isUnit hz)

omit [CompleteSpace X] in
/-- If `z` lies outside `_root_.spectrum ℂ T`, then `_root_.resolvent T z * (algebraMap ℂ (X →L[ℂ]
X) z - T)` equals one. -/
private theorem rp_res_mul_sub {z : ℂ} (hz : z ∉ _root_.spectrum ℂ T) :
    _root_.resolvent T z * (algebraMap ℂ (X →L[ℂ] X) z - T) = 1 := by
  rw [resolvent]; exact Ring.inverse_mul_cancel _ (rp_isUnit hz)

omit [CompleteSpace X] in
/-- If `a` commutes with `b`, then `a` commutes with `Ring.inverse b`. -/
private theorem rp_commute_inv {a b : X →L[ℂ] X} (h : Commute a b) :
    Commute a (Ring.inverse b) := by
  by_cases hb : IsUnit b
  · obtain ⟨u, rfl⟩ := hb
    rw [Ring.inverse_unit]
    exact h.units_inv_right
  · rw [Ring.inverse_non_unit _ hb]
    exact Commute.zero_right a

omit [CompleteSpace X] in
/-- `algebraMap ℂ (X →L[ℂ] X) z` commutes with `T`. -/
private theorem rp_commute_alg_T (z : ℂ) : Commute (algebraMap ℂ (X →L[ℂ] X) z) T :=
  Algebra.commutes z T

omit [CompleteSpace X] in
/-- `T` commutes with `_root_.resolvent T z`. -/
private theorem rp_commute_T_res (z : ℂ) : Commute T (_root_.resolvent T z) :=
  rp_commute_inv ((rp_commute_alg_T z).symm.sub_right (Commute.refl T))

omit [CompleteSpace X] in
/-- `_root_.resolvent T z` commutes with `_root_.resolvent T w`. -/
private theorem rp_commute_res_res (z w : ℂ) :
    Commute (_root_.resolvent T z) (_root_.resolvent T w) := by
  have hzw : Commute (algebraMap ℂ (X →L[ℂ] X) z) (algebraMap ℂ (X →L[ℂ] X) w) :=
    Algebra.commutes z _
  have h : Commute (algebraMap ℂ (X →L[ℂ] X) z - T) (algebraMap ℂ (X →L[ℂ] X) w - T) :=
    (hzw.sub_right (rp_commute_alg_T z)).sub_left
      ((rp_commute_alg_T w).symm.sub_right (Commute.refl T))
  exact h.ringInverse_ringInverse

omit [CompleteSpace X] in
/-- The resolvent identity `R(z) − R(w) = (w − z) R(z) R(w)`. -/
private theorem rp_res_sub_res {z w : ℂ} (hz : z ∉ _root_.spectrum ℂ T)
    (hw : w ∉ _root_.spectrum ℂ T) :
    _root_.resolvent T z - _root_.resolvent T w =
      (w - z) • (_root_.resolvent T z * _root_.resolvent T w) := by
  set Rz := _root_.resolvent T z
  set Rw := _root_.resolvent T w
  have h1 : Rz * (algebraMap ℂ (X →L[ℂ] X) w - T) * Rw = Rz := by
    rw [mul_assoc, rp_sub_mul_res hw, mul_one]
  have h2 : Rz * (algebraMap ℂ (X →L[ℂ] X) z - T) * Rw = Rw := by
    rw [rp_res_mul_sub hz, one_mul]
  have h3 : (algebraMap ℂ (X →L[ℂ] X) w - T) - (algebraMap ℂ (X →L[ℂ] X) z - T) =
      (w - z) • (1 : X →L[ℂ] X) := by
    rw [sub_sub_sub_cancel_right, ← map_sub, Algebra.algebraMap_eq_smul_one]
  calc Rz - Rw = Rz * (algebraMap ℂ (X →L[ℂ] X) w - T) * Rw -
        Rz * (algebraMap ℂ (X →L[ℂ] X) z - T) * Rw := by rw [h1, h2]
    _ = Rz * ((algebraMap ℂ (X →L[ℂ] X) w - T) - (algebraMap ℂ (X →L[ℂ] X) z - T)) * Rw := by
        simp only [mul_sub, sub_mul]
    _ = (w - z) • (Rz * Rw) := by
        rw [h3, mul_smul_comm, mul_one, smul_mul_assoc]

/-- If `z` lies outside `_root_.spectrum ℂ T`, then `_root_.resolvent T` is differentiable at `z`.
-/
private theorem rp_differentiableAt {z : ℂ} (hz : z ∉ _root_.spectrum ℂ T) :
    DifferentiableAt ℂ (_root_.resolvent T) z :=
  (spectrum.hasDerivAt_resolvent_const_left
    (spectrum.mem_resolventSet_iff.mpr (spectrum.notMem_iff.mp hz))).differentiableAt

/-- If `s` is disjoint from `_root_.spectrum ℂ T`, then `_root_.resolvent T` is continuous on `s`.
-/
private theorem rp_continuousOn {s : Set ℂ} (hs : Disjoint s (_root_.spectrum ℂ T)) :
    ContinuousOn (_root_.resolvent T) s := fun _ hz ↦
  (rp_differentiableAt (hs.notMem_of_mem_left hz)).continuousAt.continuousWithinAt

/-- A continuous linear map commutes with circle integrals. -/
private theorem rp_circleIntegral_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : ℂ → E} {c : ℂ} {R : ℝ} (hf : CircleIntegrable f c R) :
    (∮ z in C(c, R), L (f z)) = L (∮ z in C(c, R), f z) := by
  simp only [circleIntegral, ← L.map_smul]
  exact L.intervalIntegral_comp_comm hf.out

/-- `a * (∮ z in C(c, R), f z)` equals `∮ z in C(c, R), a * f z`. -/
private theorem rp_mul_circleIntegral (a : X →L[ℂ] X) {f : ℂ → X →L[ℂ] X} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) :
    a * (∮ z in C(c, R), f z) = ∮ z in C(c, R), a * f z :=
  (rp_circleIntegral_clm (ContinuousLinearMap.mul ℂ (X →L[ℂ] X) a) hf).symm

/-- `(∮ z in C(c, R), f z) * a` equals `∮ z in C(c, R), f z * a`. -/
private theorem rp_circleIntegral_mul (a : X →L[ℂ] X) {f : ℂ → X →L[ℂ] X} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) :
    (∮ z in C(c, R), f z) * a = ∮ z in C(c, R), f z * a :=
  (rp_circleIntegral_clm ((ContinuousLinearMap.mul ℂ (X →L[ℂ] X)).flip a) hf).symm

/-- Evaluation at a vector commutes with circle integrals of operators. -/
private theorem rp_circleIntegral_apply {f : ℂ → X →L[ℂ] X} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) (x : X) :
    (∮ z in C(c, R), f z) x = ∮ z in C(c, R), f z x :=
  (rp_circleIntegral_clm (ContinuousLinearMap.apply ℂ X x) hf).symm

end Aux

/-- Annulus invariance of the resolvent circle integral. -/
private theorem rp_annulus {r₁ r₂ : ℝ} (h0 : 0 < r₁) (hle : r₁ ≤ r₂)
    (hA : Disjoint (closedBall c r₂ \ ball c r₁) (_root_.spectrum ℂ T)) :
    (∮ z in C(c, r₂), _root_.resolvent T z) = ∮ z in C(c, r₁), _root_.resolvent T z :=
  Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable h0 hle Set.countable_empty
    (rp_continuousOn hA) fun _ hz ↦ rp_differentiableAt (hA.notMem_of_mem_left
      ⟨ball_subset_closedBall hz.1.1, fun h ↦ hz.1.2 (ball_subset_closedBall h)⟩)

/-- A sphere avoiding the spectrum has a closed annular neighbourhood avoiding it. -/
private theorem rp_exists_annulus (hr : 0 < r) (hS : Disjoint (sphere c r) (_root_.spectrum ℂ T)) :
    ∃ ε > 0, ε < r ∧ Disjoint (closedBall c (r + ε) \ ball c (r - ε)) (_root_.spectrum ℂ T) := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_sphere c r).exists_thickening_subset_open
    (spectrum.isClosed ℂ T).isOpen_compl hS.subset_compl_right
  refine ⟨min (δ / 2) (r / 2), by positivity, (min_le_right _ _).trans_lt (by linarith), ?_⟩
  rw [Set.disjoint_left]
  intro z hz hzσ
  have hε1 : min (δ / 2) (r / 2) ≤ δ / 2 := min_le_left _ _
  have hε2 : min (δ / 2) (r / 2) ≤ r / 2 := min_le_right _ _
  have hz1 : dist z c ≤ r + min (δ / 2) (r / 2) := hz.1
  have hz2 : r - min (δ / 2) (r / 2) ≤ dist z c := not_lt.mp hz.2
  have hpos : 0 < dist z c := by linarith
  refine hsub ?_ hzσ
  rw [Metric.mem_thickening_iff]
  refine ⟨c + ((r / dist z c : ℝ) : ℂ) * (z - c), ?_, ?_⟩
  · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm, div_mul_cancel₀ _ hpos.ne']
  · have he : z - (c + ((r / dist z c : ℝ) : ℂ) * (z - c)) =
        (((1 - r / dist z c : ℝ)) : ℂ) * (z - c) := by
      push_cast; ring
    rw [dist_eq_norm, he, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← dist_eq_norm,
      show (1 - r / dist z c) = (dist z c - r) / dist z c by field_simp, abs_div,
      abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne', abs_sub_lt_iff]
    constructor <;> linarith

/-- `∮_{C(c,r₁)} R · ∮_{C(c,r₂)} R = 2πi ∮_{C(c,r₁)} R` for `r₁ < r₂`. -/
private theorem rp_int_mul_int {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂)
    (hS1 : Disjoint (sphere c r₁) (_root_.spectrum ℂ T))
    (hS2 : Disjoint (sphere c r₂) (_root_.spectrum ℂ T)) :
    (∮ z in C(c, r₁), _root_.resolvent T z) * (∮ w in C(c, r₂), _root_.resolvent T w) =
      (2 * Real.pi * Complex.I) • ∮ z in C(c, r₁), _root_.resolvent T z := by
  set R : ℂ → X →L[ℂ] X := _root_.resolvent T
  have h2 : 0 < r₂ := h1.trans h12
  have hint1 : CircleIntegrable R c r₁ := (rp_continuousOn hS1).circleIntegrable h1.le
  have hint2 : CircleIntegrable R c r₂ := (rp_continuousOn hS2).circleIntegrable h2.le
  set P₂ := ∮ w in C(c, r₂), R w
  set G : ℂ → (X →L[ℂ] X) := fun z ↦ ∮ w in C(c, r₂), (w - z)⁻¹ • R w with hGdef
  -- `G` is holomorphic inside the outer circle (Cauchy integral)
  have hGd : ∀ z ∈ ball c r₂, DifferentiableAt ℂ G z := by
    intro z hz
    obtain ⟨ρ, hρ⟩ : ∃ ρ : NNReal, (ρ : ℝ) = r₂ := ⟨r₂.toNNReal, Real.coe_toNNReal _ h2.le⟩
    have hint2' : CircleIntegrable R c ρ := hρ ▸ hint2
    have hρ0 : 0 < ρ := by rw [← NNReal.coe_pos, hρ]; exact h2
    have hps := hasFPowerSeriesOn_cauchy_integral hint2' hρ0
    have han := hps.analyticAt_of_mem (y := z) (by rw [Metric.eball_coe, hρ]; exact hz)
    have hG : G = fun z ↦ (2 * Real.pi * Complex.I : ℂ) •
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ w in C(c, (ρ : ℝ)), (w - z)⁻¹ • R w) := by
      funext z
      rw [smul_inv_smul₀ rp_two_pi_I_ne_zero, hρ]
    rw [hG]
    exact (differentiableAt_const (2 * Real.pi * Complex.I : ℂ)).smul han.differentiableAt
  have hG0 : (∮ z in C(c, r₁), G z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable h1.le Set.countable_empty
      (fun z hz ↦ (hGd z (closedBall_subset_ball h12 hz)).continuousAt.continuousWithinAt)
      fun z hz ↦ hGd z (ball_subset_ball h12.le hz.1)
  have hGint : CircleIntegrable G c r₁ := ContinuousOn.circleIntegrable h1.le fun z hz ↦
    (hGd z (sphere_subset_closedBall.trans (closedBall_subset_ball h12) hz)).continuousAt
      |>.continuousWithinAt
  have hpt : ∀ z ∈ sphere c r₁, R z * P₂ = (2 * Real.pi * Complex.I) • R z - G z := by
    intro z hz
    have hzc : dist z c = r₁ := hz
    have hzb : z ∈ ball c r₂ := by rw [mem_ball]; linarith
    have hzσ : z ∉ _root_.spectrum ℂ T := hS1.notMem_of_mem_left hz
    have hne : ∀ w ∈ sphere c r₂, w - z ≠ 0 := by
      intro w hw h
      have hwc : dist w c = r₂ := hw
      rw [sub_eq_zero] at h
      rw [h] at hwc
      linarith
    rw [rp_mul_circleIntegral _ hint2]
    have hcongr : Set.EqOn (fun w ↦ R z * R w)
        (fun w ↦ (w - z)⁻¹ • R z - (w - z)⁻¹ • R w) (sphere c r₂) := by
      intro w hw
      have hres := rp_res_sub_res hzσ (hS2.notMem_of_mem_left hw)
      simp only
      rw [← smul_sub, hres, smul_smul, inv_mul_cancel₀ (hne w hw), one_smul]
    have hc1 : ContinuousOn (fun w : ℂ ↦ (w - z)⁻¹) (sphere c r₂) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hne
    have hi1 : CircleIntegrable (fun w ↦ (w - z)⁻¹ • R z) c r₂ :=
      (hc1.smul continuousOn_const).circleIntegrable h2.le
    have hi2 : CircleIntegrable (fun w ↦ (w - z)⁻¹ • R w) c r₂ :=
      (hc1.smul (rp_continuousOn hS2)).circleIntegrable h2.le
    rw [circleIntegral.integral_congr h2.le hcongr, circleIntegral.integral_sub hi1 hi2,
      circleIntegral.integral_smul_const, circleIntegral.integral_sub_inv_of_mem_ball hzb]
  have hi3 : CircleIntegrable (fun z ↦ (2 * Real.pi * Complex.I : ℂ) • R z) c r₁ :=
    ContinuousOn.circleIntegrable h1.le fun z hz ↦
      ((rp_continuousOn hS1) z hz).const_smul (2 * Real.pi * Complex.I : ℂ)
  rw [rp_circleIntegral_mul _ hint1, circleIntegral.integral_congr h1.le hpt,
    circleIntegral.integral_sub hi3 hGint, circleIntegral.integral_smul, hG0, sub_zero]



omit [CompleteSpace X] in
/-- `(algebraMap ℂ (X →L[ℂ] X) μ - T) x` equals `μ • x - T x`. -/
private theorem rp_alg_apply (μ : ℂ) (x : X) :
    (algebraMap ℂ (X →L[ℂ] X) μ - T) x = μ • x - T x := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- Pointwise commuting integrands give commuting circle integrals. -/
private theorem rp_commute_int {f g : ℂ → X →L[ℂ] X} {c₁ c₂ : ℂ} {R₁ R₂ : ℝ}
    (hf : CircleIntegrable f c₁ R₁) (hg : CircleIntegrable g c₂ R₂)
    (h : ∀ z w, Commute (f z) (g w)) :
    Commute (∮ z in C(c₁, R₁), f z) (∮ w in C(c₂, R₂), g w) := by
  have h1 : ∀ z, Commute (f z) (∮ w in C(c₂, R₂), g w) := by
    intro z
    change f z * _ = _ * f z
    rw [rp_mul_circleIntegral _ hg, rp_circleIntegral_mul _ hg]
    congr 1; funext w; exact (h z w).eq
  change _ * _ = _ * _
  rw [rp_circleIntegral_mul _ hf, rp_mul_circleIntegral _ hf]
  congr 1; funext z; exact (h1 z).eq

/-- `(μ − T) ∮ (μ − z)⁻¹ R(z) dz = ∮ R(z) dz + (∮ (μ − z)⁻¹ dz) • 1` for `μ` off the circle. -/
private theorem rp_key (hr : 0 < r) (hS : Disjoint (sphere c r) (_root_.spectrum ℂ T)) {μ : ℂ}
    (hμ : μ ∉ sphere c r) :
    (algebraMap ℂ (X →L[ℂ] X) μ - T) * (∮ z in C(c, r), (μ - z)⁻¹ • _root_.resolvent T z) =
      (∮ z in C(c, r), _root_.resolvent T z) +
        (∮ z in C(c, r), (μ - z)⁻¹) • (1 : X →L[ℂ] X) := by
  have hne : ∀ z ∈ sphere c r, μ - z ≠ 0 := fun z hz h ↦ hμ (sub_eq_zero.mp h ▸ hz)
  have hc1 : ContinuousOn (fun z : ℂ ↦ (μ - z)⁻¹) (sphere c r) :=
    (continuousOn_const.sub continuousOn_id).inv₀ hne
  have hint : CircleIntegrable (fun z ↦ (μ - z)⁻¹ • _root_.resolvent T z) c r :=
    (hc1.smul (rp_continuousOn hS)).circleIntegrable hr.le
  have hintR : CircleIntegrable (fun z ↦ _root_.resolvent T z) c r :=
    (rp_continuousOn hS).circleIntegrable hr.le
  have hint1 : CircleIntegrable (fun z ↦ (μ - z)⁻¹ • (1 : X →L[ℂ] X)) c r :=
    (hc1.smul continuousOn_const).circleIntegrable hr.le
  rw [rp_mul_circleIntegral _ hint]
  have hsc : (∮ z in C(c, r), (μ - z)⁻¹ • (1 : X →L[ℂ] X)) =
      (∮ z in C(c, r), (μ - z)⁻¹) • (1 : X →L[ℂ] X) :=
    circleIntegral.integral_smul_const _ _ _ _
  rw [← hsc, ← circleIntegral.integral_add hintR hint1]
  refine circleIntegral.integral_congr hr.le fun z hz ↦ ?_
  have hzσ : z ∉ _root_.spectrum ℂ T := hS.notMem_of_mem_left hz
  have hsplit : algebraMap ℂ (X →L[ℂ] X) μ - T =
      (μ - z) • (1 : X →L[ℂ] X) + (algebraMap ℂ (X →L[ℂ] X) z - T) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, sub_smul]; abel
  rw [mul_smul_comm, hsplit, add_mul, rp_sub_mul_res hzσ, smul_mul_assoc, one_mul, smul_add,
    smul_smul, inv_mul_cancel₀ (hne z hz), one_smul]

/-- If `0 < r` and `sphere c r` is disjoint from `_root_.spectrum ℂ T`, then `rieszProj T c r *
rieszProj T c r` equals `rieszProj T c r`. -/
theorem rieszProj_mul_self (hr : 0 < r) (hS : Disjoint (sphere c r) (_root_.spectrum ℂ T)) :
    rieszProj T c r * rieszProj T c r = rieszProj T c r := by
  obtain ⟨ε, hε, -, hA⟩ := rp_exists_annulus hr hS
  have hS2 : Disjoint (sphere c (r + ε)) (_root_.spectrum ℂ T) := by
    refine hA.mono_left fun z (hz : z ∈ sphere c (r + ε)) ↦
      (show z ∈ closedBall c (r + ε) \ ball c (r - ε) from
        ⟨sphere_subset_closedBall hz, fun h ↦ ?_⟩)
    have h1 : dist z c = r + ε := hz
    have h2 : dist z c < r - ε := h
    linarith
  have heq := rp_annulus (T := T) hr (by linarith : r ≤ r + ε)
    (hA.mono_left (Set.sdiff_subset_sdiff_right (ball_subset_ball (by linarith))))
  have hm := rp_int_mul_int hr (by linarith : r < r + ε) hS hS2
  rw [heq] at hm
  unfold rieszProj
  rw [smul_mul_smul_comm, hm, smul_smul]
  congr 1
  field_simp [rp_two_pi_I_ne_zero]

/-- An operator commuting with `T` commutes with every Riesz projection of `T`. -/
theorem commute_rieszProj_of_commute {B : X →L[ℂ] X} (hB : Commute B T) (hr : 0 < r)
    (hS : Disjoint (sphere c r) (_root_.spectrum ℂ T)) : Commute B (rieszProj T c r) := by
  have hint : CircleIntegrable (fun z ↦ _root_.resolvent T z) c r :=
    (rp_continuousOn hS).circleIntegrable hr.le
  have hres : ∀ z, Commute B (_root_.resolvent T z) := fun z ↦
    rp_commute_inv ((show Commute B (algebraMap ℂ (X →L[ℂ] X) z) from
      (Algebra.commutes z B).symm).sub_right hB)
  unfold rieszProj
  refine Commute.smul_right ?_ _
  change B * _ = _ * B
  rw [rp_mul_circleIntegral B hint, rp_circleIntegral_mul B hint]
  congr 1; funext z; exact (hres z).eq

/-- If `0 < r` and `sphere c r` is disjoint from `_root_.spectrum ℂ T`, then `T` commutes with
`rieszProj T c r`. -/
theorem commute_rieszProj (hr : 0 < r) (hS : Disjoint (sphere c r) (_root_.spectrum ℂ T)) :
    Commute T (rieszProj T c r) :=
  commute_rieszProj_of_commute (Commute.refl T) hr hS

/-- If the closed disc does not meet the spectrum, the Riesz projection is zero. -/
theorem rieszProj_eq_zero (hr : 0 < r) (h : Disjoint (closedBall c r) (_root_.spectrum ℂ T)) :
    rieszProj T c r = 0 := by
  unfold rieszProj
  rw [Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le Set.countable_empty
    (rp_continuousOn h) fun z hz ↦
      rp_differentiableAt (h.notMem_of_mem_left (ball_subset_closedBall hz.1)), smul_zero]

/-- If `0 < r` and `_root_.spectrum ℂ T ⊆ ball c r`, then `rieszProj T c r` equals one. -/
theorem rieszProj_eq_one (hr : 0 < r) (h : _root_.spectrum ℂ T ⊆ ball c r) :
    rieszProj T c r = 1 := by
  set B : X →L[ℂ] X := algebraMap ℂ (X →L[ℂ] X) c - T
  suffices hkey : (∮ z in C(c, r), _root_.resolvent T z) =
      (2 * Real.pi * Complex.I : ℂ) • (1 : X →L[ℂ] X) by
    unfold rieszProj
    rw [hkey, smul_smul, inv_mul_cancel₀ rp_two_pi_I_ne_zero, one_smul]
  set D := (∮ z in C(c, r), _root_.resolvent T z) -
    (2 * Real.pi * Complex.I : ℂ) • (1 : X →L[ℂ] X)
  suffices hD : ‖D‖ = 0 by rwa [norm_eq_zero, sub_eq_zero] at hD
  have hbound : ∀ η > 0, ‖D‖ ≤ 2 * Real.pi * ‖B‖ * η := by
    intro η hη
    have hev := (resolvent_tendsto_cobounded (𝕜 := ℂ) T).eventually
      (Metric.ball_mem_nhds (0 : X →L[ℂ] X) hη)
    obtain ⟨M, -, hM⟩ := atTop_basis_Ioi.cobounded_of_norm.eventually_iff.mp hev
    set ρ := max r (M + ‖c‖ + 1)
    have hρr : r ≤ ρ := le_max_left _ _
    have hρM : M + ‖c‖ + 1 ≤ ρ := le_max_right _ _
    have hρ : 0 < ρ := hr.trans_le hρr
    have hA : Disjoint (closedBall c ρ \ ball c r) (_root_.spectrum ℂ T) :=
      Set.disjoint_left.mpr fun z hz hzσ ↦ hz.2 (h hzσ)
    have heq := rp_annulus hr hρr hA
    have hSρ : Disjoint (sphere c ρ) (_root_.spectrum ℂ T) := by
      refine hA.mono_left fun z (hz : z ∈ sphere c ρ) ↦
        (show z ∈ closedBall c ρ \ ball c r from ⟨sphere_subset_closedBall hz, fun h' ↦ ?_⟩)
      have h1 : dist z c = ρ := hz
      have h2 : dist z c < r := h'
      linarith
    have hne : ∀ z ∈ sphere c ρ, z - c ≠ 0 := by
      intro z hz h'
      have h1 : dist z c = ρ := hz
      rw [dist_eq_norm, h', norm_zero] at h1
      linarith
    have hc1 : ContinuousOn (fun z : ℂ ↦ (z - c)⁻¹) (sphere c ρ) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hne
    have hi1 : CircleIntegrable (fun z ↦ (z - c)⁻¹ • (1 : X →L[ℂ] X)) c ρ :=
      (hc1.smul continuousOn_const).circleIntegrable hρ.le
    have hi2 : CircleIntegrable (fun z ↦ (z - c)⁻¹ • (B * _root_.resolvent T z)) c ρ :=
      (hc1.smul (continuousOn_const.mul (rp_continuousOn hSρ))).circleIntegrable hρ.le
    have hdec : Set.EqOn (fun z ↦ _root_.resolvent T z)
        (fun z ↦ (z - c)⁻¹ • (1 : X →L[ℂ] X) - (z - c)⁻¹ • (B * _root_.resolvent T z))
        (sphere c ρ) := by
      intro z hz
      have hzσ : z ∉ _root_.spectrum ℂ T := hSρ.notMem_of_mem_left hz
      have hsplit : algebraMap ℂ (X →L[ℂ] X) z - T = (z - c) • (1 : X →L[ℂ] X) + B := by
        simp only [B, Algebra.algebraMap_eq_smul_one, sub_smul]; abel
      have h1 := rp_sub_mul_res hzσ
      rw [hsplit, add_mul, smul_mul_assoc, one_mul] at h1
      simp only
      rw [← smul_sub, ← h1, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ (hne z hz),
        one_smul]
    have hDE : D = -(∮ z in C(c, ρ), (z - c)⁻¹ • (B * _root_.resolvent T z)) := by
      simp only [D]
      rw [← heq, circleIntegral.integral_congr hρ.le hdec, circleIntegral.integral_sub hi1 hi2,
        circleIntegral.integral_smul_const,
        circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hρ)]
      abel
    rw [hDE, norm_neg]
    have hpt : ∀ z ∈ sphere c ρ, ‖(z - c)⁻¹ • (B * _root_.resolvent T z)‖ ≤ ρ⁻¹ * (‖B‖ * η) := by
      intro z hz
      have h1 : ‖z - c‖ = ρ := by rw [← dist_eq_norm]; exact hz
      have hzM : M < ‖z‖ := by
        have := norm_sub_le z c
        linarith
      have hRz : ‖_root_.resolvent T z‖ < η := by
        have := hM hzM
        simpa [dist_eq_norm] using this
      rw [norm_smul, norm_inv, h1]
      gcongr
      exact (norm_mul_le _ _).trans (by gcongr)
    calc ‖∮ z in C(c, ρ), (z - c)⁻¹ • (B * _root_.resolvent T z)‖
        ≤ 2 * Real.pi * ρ * (ρ⁻¹ * (‖B‖ * η)) :=
          circleIntegral.norm_integral_le_of_norm_le_const hρ.le hpt
      _ = 2 * Real.pi * ‖B‖ * η := by field_simp
  by_contra hne
  have hpos : 0 < ‖D‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  set K := 2 * Real.pi * ‖B‖
  have hK : 0 ≤ K := by positivity
  have h1 := hbound (‖D‖ / (2 * (K + 1))) (by positivity)
  have h2 : K * (‖D‖ / (2 * (K + 1))) < ‖D‖ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- On `ran P`, `μ − T` is invertible for `μ` outside the closed disc. -/
theorem existsUnique_range (hr : 0 < r) (hS : Disjoint (sphere c r) (_root_.spectrum ℂ T))
    {μ : ℂ} (hμ : μ ∉ closedBall c r) {y : X}
    (hy : y ∈ LinearMap.range (rieszProj T c r : X →ₗ[ℂ] X)) :
    ∃! x : X, x ∈ LinearMap.range (rieszProj T c r : X →ₗ[ℂ] X) ∧ μ • x - T x = y := by
  set P := rieszProj T c r
  set A := algebraMap ℂ (X →L[ℂ] X) μ - T
  set S := ∮ z in C(c, r), (μ - z)⁻¹ • _root_.resolvent T z
  set Q := (2 * Real.pi * Complex.I : ℂ)⁻¹ • S
  have hμs : μ ∉ sphere c r := fun h ↦ hμ (sphere_subset_closedBall h)
  have hne : ∀ z ∈ closedBall c r, μ - z ≠ 0 := fun z hz h ↦ hμ (sub_eq_zero.mp h ▸ hz)
  have hzero : (∮ z in C(c, r), (μ - z)⁻¹) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le Set.countable_empty
      ((continuousOn_const.sub continuousOn_id).inv₀ hne) fun z hz ↦
        ((differentiableAt_const μ).sub differentiableAt_id).inv
          (hne z (ball_subset_closedBall hz.1))
  have hAQ : A * Q = P := by
    simp only [Q, A, P, rieszProj]
    rw [mul_smul_comm, rp_key hr hS hμs, hzero, zero_smul, add_zero]
  have hcomm : Commute A Q := by
    have hTQ : Commute T Q := by
      refine Commute.smul_right ?_ _
      change T * S = S * T
      have hne' : ∀ z ∈ sphere c r, μ - z ≠ 0 := fun z hz ↦ hne z (sphere_subset_closedBall hz)
      have hint : CircleIntegrable (fun z ↦ (μ - z)⁻¹ • _root_.resolvent T z) c r :=
        ((continuousOn_const.sub continuousOn_id).inv₀ hne' |>.smul
          (rp_continuousOn hS)).circleIntegrable hr.le
      rw [rp_mul_circleIntegral T hint, rp_circleIntegral_mul T hint]
      congr 1; funext z
      rw [mul_smul_comm, smul_mul_assoc, (rp_commute_T_res z).eq]
    exact (show Commute (algebraMap ℂ (X →L[ℂ] X) μ) Q from Algebra.commutes μ Q).sub_left hTQ
  have hQA : Q * A = P := by rw [← hcomm.eq, hAQ]
  have hidem : P * P = P := rieszProj_mul_self hr hS
  have hPQ : Commute P Q := by
    have hint : CircleIntegrable (fun z ↦ _root_.resolvent T z) c r :=
      (rp_continuousOn hS).circleIntegrable hr.le
    have hne' : ∀ z ∈ sphere c r, μ - z ≠ 0 := fun z hz ↦ hne z (sphere_subset_closedBall hz)
    have hintS : CircleIntegrable (fun z ↦ (μ - z)⁻¹ • _root_.resolvent T z) c r :=
      ((continuousOn_const.sub continuousOn_id).inv₀ hne' |>.smul
        (rp_continuousOn hS)).circleIntegrable hr.le
    exact (rp_commute_int hint hintS fun z w ↦
      (rp_commute_res_res z w).smul_right _).smul_left _ |>.smul_right _
  have e1 : ∀ v, A (Q v) = P v := fun v ↦ congrArg (fun F : X →L[ℂ] X ↦ F v) hAQ
  have e2 : ∀ v, Q (A v) = P v := fun v ↦ congrArg (fun F : X →L[ℂ] X ↦ F v) hQA
  have e3 : ∀ v, P (P v) = P v := fun v ↦ congrArg (fun F : X →L[ℂ] X ↦ F v) hidem
  have e4 : ∀ v, P (Q v) = Q (P v) := fun v ↦ congrArg (fun F : X →L[ℂ] X ↦ F v) hPQ.eq
  obtain ⟨y₀, rfl⟩ := hy
  refine ⟨Q (P y₀), ⟨⟨Q y₀, e4 y₀⟩, ?_⟩, ?_⟩
  · change μ • Q (P y₀) - T (Q (P y₀)) = P y₀
    rw [← rp_alg_apply, e1, e3]
  · rintro x ⟨⟨z, rfl⟩, hx⟩
    have hx' : A (P z) = P y₀ := by rw [rp_alg_apply]; exact hx
    change P z = Q (P y₀)
    rw [← hx', e2, e3]

/-- On `ker P`, `μ − T` is invertible for `μ` inside the open disc. -/
theorem existsUnique_ker (hr : 0 < r) (hS : Disjoint (sphere c r) (_root_.spectrum ℂ T))
    {μ : ℂ} (hμ : μ ∈ ball c r) {y : X}
    (hy : y ∈ LinearMap.ker (rieszProj T c r : X →ₗ[ℂ] X)) :
    ∃! x : X, x ∈ LinearMap.ker (rieszProj T c r : X →ₗ[ℂ] X) ∧ μ • x - T x = y := by
  set P := rieszProj T c r
  set A := algebraMap ℂ (X →L[ℂ] X) μ - T
  set S := ∮ z in C(c, r), (μ - z)⁻¹ • _root_.resolvent T z
  set Q := -((2 * Real.pi * Complex.I : ℂ)⁻¹ • S)
  have hμs : μ ∉ sphere c r := fun h ↦ (mem_ball.mp hμ).ne (mem_sphere.mp h)
  have hne : ∀ z ∈ sphere c r, μ - z ≠ 0 := fun z hz h ↦ hμs (sub_eq_zero.mp h ▸ hz)
  have hinv : (∮ z in C(c, r), (μ - z)⁻¹) = -(2 * Real.pi * Complex.I) := by
    have hf : (fun z : ℂ ↦ (μ - z)⁻¹) = fun z ↦ (-1 : ℂ) * (z - μ)⁻¹ := by
      funext z; rw [← neg_sub, inv_neg]; ring
    rw [hf, circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball hμ]
    ring
  have hAQ : A * Q = 1 - P := by
    simp only [Q, A, P, rieszProj]
    rw [mul_neg, mul_smul_comm, rp_key hr hS hμs, hinv, smul_add, smul_smul, mul_neg,
      inv_mul_cancel₀ rp_two_pi_I_ne_zero, neg_smul, one_smul]
    abel
  have hintS : CircleIntegrable (fun z ↦ (μ - z)⁻¹ • _root_.resolvent T z) c r :=
    ((continuousOn_const.sub continuousOn_id).inv₀ hne |>.smul
      (rp_continuousOn hS)).circleIntegrable hr.le
  have hTS : Commute T S := by
    change T * S = S * T
    rw [rp_mul_circleIntegral T hintS, rp_circleIntegral_mul T hintS]
    congr 1; funext z
    rw [mul_smul_comm, smul_mul_assoc, (rp_commute_T_res z).eq]
  have hcomm : Commute A Q :=
    (show Commute (algebraMap ℂ (X →L[ℂ] X) μ) Q from Algebra.commutes μ Q).sub_left
      ((hTS.smul_right _).neg_right)
  have hQA : Q * A = 1 - P := by rw [← hcomm.eq, hAQ]
  have hPQ : Commute P Q := by
    have hint : CircleIntegrable (fun z ↦ _root_.resolvent T z) c r :=
      (rp_continuousOn hS).circleIntegrable hr.le
    exact ((rp_commute_int hint hintS fun z w ↦
      (rp_commute_res_res z w).smul_right _).smul_left _ |>.smul_right _).neg_right
  have e1 : ∀ v, A (Q v) = v - P v := fun v ↦ by
    simpa using congrArg (fun F : X →L[ℂ] X ↦ F v) hAQ
  have e2 : ∀ v, Q (A v) = v - P v := fun v ↦ by
    simpa using congrArg (fun F : X →L[ℂ] X ↦ F v) hQA
  have e4 : ∀ v, P (Q v) = Q (P v) := fun v ↦ congrArg (fun F : X →L[ℂ] X ↦ F v) hPQ.eq
  have hPy : P y = 0 := hy
  refine ⟨Q y, ⟨?_, ?_⟩, ?_⟩
  · change P (Q y) = 0
    rw [e4, hPy, map_zero]
  · rw [← rp_alg_apply, e1, hPy, sub_zero]
  · rintro x ⟨hx0, hx⟩
    have hPx : P x = 0 := hx0
    have hx' : A x = y := by rw [rp_alg_apply]; exact hx
    rw [← hx', e2, hPx, sub_zero]

/-- If the spectrum meets the open disc, the Riesz projection is nonzero. -/
theorem rieszProj_ne_zero (hr : 0 < r) (hS : Disjoint (sphere c r) (_root_.spectrum ℂ T))
    (h : (_root_.spectrum ℂ T ∩ ball c r).Nonempty) : rieszProj T c r ≠ 0 := by
  intro hP
  obtain ⟨μ, hμσ, hμ⟩ := h
  have hker : ∀ y : X, y ∈ LinearMap.ker (rieszProj T c r : X →ₗ[ℂ] X) := fun y ↦ by
    simp [hP]
  have hbij : Function.Bijective (algebraMap ℂ (X →L[ℂ] X) μ - T) := by
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨x, -, hxu⟩ := existsUnique_ker hr hS hμ (hker ((algebraMap ℂ (X →L[ℂ] X) μ - T) x₁))
      have e1 := hxu x₁ ⟨hker x₁, (rp_alg_apply μ x₁).symm⟩
      have e2 := hxu x₂ ⟨hker x₂, by rw [← rp_alg_apply, hx]⟩
      rw [e1, e2]
    · obtain ⟨x, ⟨-, hx⟩, -⟩ := existsUnique_ker hr hS hμ (hker y)
      exact ⟨x, by rw [rp_alg_apply, hx]⟩
  exact (spectrum.mem_iff.mp hμσ) (ContinuousLinearMap.isUnit_iff_bijective.mpr hbij)

/-- For a compact operator and an isolated `μ ≠ 0` (the only spectrum in `closedBall μ r`), the
Riesz projection onto `μ` has range the generalized eigenspace `ker (T − μ)ᵐ`, which is
finite-dimensional. -/
theorem range_rieszProj_eq_ker_pow (hT : IsCompactOperator T) {μ : ℂ} (hμ : μ ≠ 0)
    (hr : 0 < r) (hrμ : r < ‖μ‖) (hiso : _root_.spectrum ℂ T ∩ closedBall μ r ⊆ {μ}) :
    ∃ m : ℕ, LinearMap.range (rieszProj T μ r : X →ₗ[ℂ] X) =
        LinearMap.ker (RieszSchauder.powSub T μ m) ∧
      FiniteDimensional ℂ (LinearMap.range (rieszProj T μ r : X →ₗ[ℂ] X)) := by
  -- `μ ≠ 0` is implied by `0 < r < ‖μ‖`
  have _ := hμ
  set P := rieszProj T μ r with hPdef
  -- spheres and annuli around `μ` inside `closedBall μ r` avoid the spectrum
  have hsph : ∀ r', 0 < r' → r' ≤ r → Disjoint (sphere μ r') (_root_.spectrum ℂ T) := by
    intro r' h0 h1
    rw [Set.disjoint_left]
    intro z hz hzσ
    have hz' := hiso ⟨hzσ, sphere_subset_closedBall.trans (closedBall_subset_closedBall h1) hz⟩
    rw [Set.mem_singleton_iff] at hz'
    rw [hz', mem_sphere, dist_self] at hz
    linarith
  have hS := hsph r hr le_rfl
  have hsame : ∀ r', 0 < r' → r' ≤ r → rieszProj T μ r' = P := by
    intro r' h0 h1
    have hA : Disjoint (closedBall μ r \ ball μ r') (_root_.spectrum ℂ T) := by
      rw [Set.disjoint_left]
      intro z hz hzσ
      have hz' := hiso ⟨hzσ, hz.1⟩
      rw [Set.mem_singleton_iff] at hz'
      exact hz.2 (hz' ▸ mem_ball_self h0)
    simp only [hPdef, rieszProj]
    rw [rp_annulus h0 h1 hA]
  have hidem : P * P = P := rieszProj_mul_self hr hS
  have hTP : Commute T P := commute_rieszProj hr hS
  set F := LinearMap.range (P : X →ₗ[ℂ] X) with hFdef
  have hmemF : ∀ y, y ∈ F ↔ P y = y := by
    intro y
    constructor
    · rintro ⟨z, rfl⟩
      exact congrArg (fun G : X →L[ℂ] X ↦ G z) hidem
    · intro h; exact ⟨y, h⟩
  -- (b) `ν − T` is injective on `F` for `ν ≠ μ`
  have hinjν : ∀ ν : ℂ, ν ≠ μ → ∀ x ∈ F, ν • x - T x = 0 → x = 0 := by
    intro ν hν x hx hx0
    have key : ∀ r', 0 < r' → r' ≤ r → ν ∉ closedBall μ r' → x = 0 := by
      intro r' h0 h1 hνr
      have hx' : x ∈ LinearMap.range (rieszProj T μ r' : X →ₗ[ℂ] X) := by
        rw [hsame r' h0 h1]; exact hx
      obtain ⟨x₀, -, hu⟩ := existsUnique_range h0 (hsph r' h0 h1) hνr
        (Submodule.zero_mem (LinearMap.range (rieszProj T μ r' : X →ₗ[ℂ] X)))
      rw [hu x ⟨hx', hx0⟩, ← hu 0 ⟨Submodule.zero_mem _, by simp⟩]
    by_cases hνr : ν ∈ closedBall μ r
    · have hd : 0 < dist ν μ := dist_pos.mpr hν
      have hdr : dist ν μ ≤ r := hνr
      refine key (dist ν μ / 2) (by positivity) (by linarith) fun h ↦ ?_
      have : dist ν μ ≤ dist ν μ / 2 := h
      linarith
    · exact key r hr le_rfl hνr
  -- `0 ∉ closedBall μ r`, so `T` is bijective on `F`
  have h0r : (0 : ℂ) ∉ closedBall μ r := by
    rw [mem_closedBall, dist_comm, dist_zero_right, not_le]; exact hrμ
  -- (c) `F` is finite-dimensional
  have hFcl : IsClosed (F : Set X) := by
    have : (F : Set X) = {y | P y = y} := Set.ext hmemF
    rw [this]; exact isClosed_eq P.continuous continuous_id
  have : CompleteSpace F := hFcl.completeSpace_coe
  have hTF : ∀ v ∈ F, T v ∈ F := by
    intro v hv
    rw [hmemF] at hv ⊢
    have this : T (P v) = P (T v) := congrArg (fun G : X →L[ℂ] X ↦ G v) hTP.eq
    rw [← this, hv]
  set G : F →L[ℂ] X := T.comp F.subtypeL
  have hG : ∀ x, G x ∈ F := fun x ↦ hTF x x.property
  set TF : F →L[ℂ] F := G.codRestrict F hG
  have hTFc : IsCompactOperator TF := (hT.comp_clm F.subtypeL).codRestrict hG hFcl
  have hinj : Function.Injective TF := by
    refine (injective_iff_map_eq_zero TF).mpr fun x hx ↦ ?_
    have hx' : T x = 0 := by simpa [TF, G] using congrArg Subtype.val hx
    obtain ⟨x₀, -, hu⟩ := existsUnique_range hr hS h0r (Submodule.zero_mem F)
    have e1 := hu x ⟨x.property, by rw [hx', zero_smul, sub_zero]⟩
    have e2 := hu 0 ⟨Submodule.zero_mem F, by simp⟩
    exact Subtype.ext (by rw [e1, ← e2]; rfl)
  have hsurj : Function.Surjective TF := by
    intro y
    obtain ⟨x, ⟨hxF, hx⟩, -⟩ := existsUnique_range hr hS h0r (Submodule.neg_mem F y.property)
    refine ⟨⟨x, hxF⟩, Subtype.ext ?_⟩
    have : T x = y := by
      rw [zero_smul, zero_sub, neg_inj] at hx; exact hx
    simpa [TF, G] using this
  have hinj' := LinearMap.ker_eq_bot.mpr hinj
  have hsurj' := LinearMap.range_eq_top.mpr hsurj
  set e := ContinuousLinearEquiv.ofBijective TF hinj' hsurj'
  have hid : IsCompactOperator (id : F → F) := by
    have h := hTFc.comp_clm (e.symm : F →L[ℂ] F)
    have hc : (⇑TF ∘ ⇑(e.symm : F →L[ℂ] F)) = id := by
      funext x
      exact ContinuousLinearEquiv.ofBijective_apply_symm_apply TF hinj' hsurj' x
    rwa [hc] at h
  have := LocallyCompactSpace.of_isCompactOperator_id hid
  have := ProperSpace.of_locallyCompactSpace ℂ (E := F)
  have hfin : FiniteDimensional ℂ F :=
    FiniteDimensional.of_isCompact_closedBall₀ ℂ zero_lt_one (isCompact_closedBall 0 1)
  -- (d) `F ⊆ ker (T − μ)ᴺ`, `N = dim F`
  set f : Module.End ℂ F := (T : X →ₗ[ℂ] X).restrict hTF
  have hf_apply : ∀ x : F, ((f x : F) : X) = T x := fun x ↦ rfl
  have hpow : ∀ (k : ℕ) (x : F),
      (((f - μ • 1) ^ k) x : X) = ((T - μ • 1) ^ k : X →L[ℂ] X) x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, mul_apply_eq_comp, ih]
      change _ = ((T - μ • 1) ^ k : X →L[ℂ] X) ((T - μ • 1 : X →L[ℂ] X) x)
      congr 1
  have hbot : ∀ ν : ℂ, ν ≠ μ → f.maxGenEigenspace ν = ⊥ := by
    intro ν hν
    have hiter : ∀ (k : ℕ) (x : F), ((f - ν • 1) ^ k) x = 0 → x = 0 := by
      intro k
      induction k with
      | zero => intro x hk; simpa using hk
      | succ k ih =>
        intro x hk
        rw [pow_succ, mul_apply_eq_comp] at hk
        have h1 := ih _ hk
        have h2 : ν • (x : X) - T x = 0 := by
          have := congrArg Subtype.val h1
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
            AddSubgroupClass.coe_sub, hf_apply, SetLike.val_smul, ZeroMemClass.coe_zero] at this
          rw [← neg_sub, this, neg_zero]
        exact Subtype.ext (hinjν ν hν x x.property h2)
    rw [eq_bot_iff]
    intro x hx
    rw [Module.End.mem_maxGenEigenspace] at hx
    obtain ⟨k, hk⟩ := hx
    rw [Submodule.mem_bot]
    exact hiter k x hk
  have htop : f.maxGenEigenspace μ = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top f]
    refine iSup_le fun ν ↦ ?_
    by_cases hν : ν = μ
    · rw [hν]
    · rw [hbot ν hν]; exact bot_le
  set N := Module.finrank ℂ F
  have hFker : F ≤ LinearMap.ker (RieszSchauder.powSub T μ N) := by
    intro x hx
    have hmem : (⟨x, hx⟩ : F) ∈ f.genEigenspace μ N := by
      rw [← Module.End.maxGenEigenspace_eq_genEigenspace_finrank, htop]; trivial
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hmem
    have := congrArg Subtype.val hmem
    rw [hpow] at this
    exact this
  -- (e) `ker (T − μ)ᴺ ⊆ F`
  have hPker : ∀ v : X, P v = 0 → μ • v - T v = 0 → v = 0 := by
    intro v hv hv0
    obtain ⟨x₀, -, hu⟩ := existsUnique_ker hr hS (mem_ball_self hr)
      (Submodule.zero_mem (LinearMap.ker (P : X →ₗ[ℂ] X)))
    rw [hu v ⟨hv, hv0⟩, ← hu 0 ⟨Submodule.zero_mem _, by simp⟩]
  have hcommP : Commute (T - μ • (1 : X →L[ℂ] X)) P :=
    hTP.sub_left ((Commute.one_left P).smul_left μ)
  have hkerF : LinearMap.ker (RieszSchauder.powSub T μ N) ≤ F := by
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hx' : ((T - μ • 1) ^ N : X →L[ℂ] X) x = 0 := hx
    rw [hmemF]
    have hPu : P (x - P x) = 0 := by
      rw [map_sub]
      have this : P (P x) = P x := congrArg (fun G : X →L[ℂ] X ↦ G x) hidem
      rw [this, sub_self]
    have hpowu : ((T - μ • 1) ^ N : X →L[ℂ] X) (x - P x) = 0 := by
      have hc : ((T - μ • 1) ^ N : X →L[ℂ] X) (P x) = P (((T - μ • 1) ^ N : X →L[ℂ] X) x) :=
        congrArg (fun G : X →L[ℂ] X ↦ G x) (hcommP.pow_left N).eq
      rw [map_sub, hc, hx', map_zero, sub_zero]
    -- induction on the power, inside `ker P`
    have hind : ∀ (k : ℕ) (v : X), P v = 0 → ((T - μ • 1) ^ k : X →L[ℂ] X) v = 0 → v = 0 := by
      intro k
      induction k with
      | zero => intro v _ h; simpa using h
      | succ k ih =>
        intro v hv h₀
        have h : ((T - μ • 1) ^ k : X →L[ℂ] X) ((T - μ • 1 : X →L[ℂ] X) v) = 0 := by
          rw [pow_succ] at h₀; exact h₀
        have hPv : P ((T - μ • 1 : X →L[ℂ] X) v) = 0 := by
          have hc : (T - μ • 1 : X →L[ℂ] X) (P v) = P ((T - μ • 1 : X →L[ℂ] X) v) :=
            congrArg (fun G : X →L[ℂ] X ↦ G v) hcommP.eq
          rw [← hc, hv, map_zero]
        have h1 := ih _ hPv h
        refine hPker v hv ?_
        have : T v - μ • v = 0 := by simpa using h1
        rw [← neg_sub, this, neg_zero]
    exact (sub_eq_zero.mp (hind N _ hPu hpowu)).symm
  exact ⟨N, le_antisymm hFker hkerF, hfin⟩

end Spectral
