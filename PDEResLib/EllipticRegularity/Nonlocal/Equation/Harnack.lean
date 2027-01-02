import PDEResLib.EllipticRegularity.Nonlocal.Energy.Harnack
import PDEResLib.EllipticRegularity.Nonlocal.Equation.GlobalBound
import PDEResLib.EllipticRegularity.Nonlocal.Equation.InteriorRegularity

/-!
# Harnack inequalities for nonlocal equations

Weak solutions of `L_K u = f` in `Ω` which are nonnegative on a ball `B_R(x) ⊆ Ω` satisfy the
Harnack inequality on smaller balls, with correction terms for the negative part of `u` outside
`B_R(x)` and for `f ∈ L^q`, `q > d/(2s)`. The kernel need not be symmetric.

## Main results

* `exists_potential`: the solution `h` of `L_K h = f` in a ball which vanishes outside, with the
  bound `|h| ≤ C R^{2s − d/q} ‖f‖_q`; `u − h` solves the equation without right side.
* `exists_weakHarnack_of_isNonlocalWeakSuper`: the **weak Harnack inequality** for supersolutions.
* `exists_harnack_of_isNonlocalWeakSol`: the **Harnack inequality** for solutions.

## Implementation notes

The constants are uniform for `A R^{2s} ≤ κ`, where `A` is the bound of the antisymmetric part of
the kernel. For symmetric kernels `A = 0`, and the inequalities hold on all scales.

## References

* A. Di Castro, T. Kuusi, G. Palatucci, *Nonlocal Harnack inequalities*, J. Funct. Anal. 267 (2014).
* M. Kassmann, M. Weidner, *Nonlocal operators related to nonsymmetric forms, II: Harnack
  inequalities*, Anal. PDE 17 (2024).
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s lam Lam A : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f g u v h : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Preliminaries -/

/-- The fractional De Giorgi class is monotone in the constant. -/
theorem MemFDGPlus.mono_const {H H' : ℝ} (hu : MemFDGPlus s H Ω u) (hH : H ≤ H') :
    MemFDGPlus s H' Ω u := fun x₀ r hr ρ hρ hρr k ↦
  (hu x₀ r hr ρ hρ hρr k).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hH) le_rfl)

/-- The constant of the Caccioppoli inequality on balls with `A R^{2s} ≤ κ`. -/
def caccioppoliConstSmall (d : ℕ) (s lam Lam κ : ℝ) : ℝ :=
  4 / lam * (4 * cutoffConst d s * Lam + κ / lam + Lam * 2 ^ ((d : ℝ) + 2 * s))

/-- The constant is nonnegative. -/
theorem caccioppoliConstSmall_nonneg {κ : ℝ} (hs1 : s < 1) (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hκ : 0 ≤ κ) : 0 ≤ caccioppoliConstSmall d s lam Lam κ := by
  have := cutoffConst_nonneg (d := d) hs1
  unfold caccioppoliConstSmall
  positivity

/-- The constant bounds the constant of the Caccioppoli inequality. -/
theorem caccioppoliConst_le_small {κ R : ℝ} (hlam : 0 < lam) (hA : A * R ^ (2 * s) ≤ κ) :
    caccioppoliConst d s lam Lam A R ≤ caccioppoliConstSmall d s lam Lam κ := by
  unfold caccioppoliConst caccioppoliConstSmall
  gcongr

/-- Weak supersolutions may be corrected by a function with the same right side. -/
theorem IsNonlocalWeakSuper.sub_of_forall_eq (hs : 0 < s) (hK : IsNonlocalKernel s lam Lam A K)
    (hΩ : IsOpen Ω) (hu : IsNonlocalWeakSuper s Ω K f u) (hh : HasLocalEnergy s Ω h)
    (he : ∀ φ, IsNonlocalTest s Ω φ → nonlocalForm K h φ = ∫ x, f x * φ x) :
    IsNonlocalWeakSuper s Ω K 0 (u - h) := by
  refine ⟨hu.1.sub hh, fun φ hφ hφ0 ↦ ?_⟩
  have h1 := (hu.1.sub hh).nonlocalForm_add_left hs hK hh hΩ hφ
  rw [sub_add_cancel, he φ hφ] at h1
  have h2 := hu.2 φ hφ hφ0
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  linarith

/-- Functions of local energy are stable under adding constants. -/
theorem HasLocalEnergy.add_const (hs : 0 < s) (hu : HasLocalEnergy s Ω u) (c : ℝ) :
    HasLocalEnergy s Ω fun x ↦ u x + c :=
  hu.lipschitz_comp hs (IsometryEquiv.addRight c).isometry.lipschitzWith

/-- Adding a constant to a supersolution. -/
theorem IsNonlocalWeakSuper.add_const (hs : 0 < s) (hu : IsNonlocalWeakSuper s Ω K f u) (c : ℝ) :
    IsNonlocalWeakSuper s Ω K f fun x ↦ u x + c :=
  ⟨hu.1.add_const hs c, fun φ hφ hφ0 ↦ by
    rw [nonlocalForm_add_const_left]
    exact hu.2 φ hφ hφ0⟩

/-! ### The potential of the right side -/

/-- **The potential of the right side**: for `f ∈ L^q(B_R(z))`, `q ≥ 2`, `q > d/(2s)`, there is a
function `h ∈ H^s(ℝᵈ)` with `L_K h = f` in `B_R(z)`, `h = 0` outside, and
`|h| ≤ C R^{2s − d/q} ‖f‖_q` a.e. -/
theorem exists_potential (hd : 0 < d) (hs : s ∈ Ioo (0 : ℝ) 1) (hlam : 0 < lam)
    {q : ℝ≥0∞} (hq : 2 ≤ q) (hqd : d / q.toReal < 2 * s) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (Lam A : ℝ) (K : E → E → ℝ), IsNonlocalKernel s lam Lam A K →
      ∀ (z : E) (R : ℝ), 0 < R → A * R ^ (2 * s) ≤ κ → ∀ (f : E → ℝ) (F : ℝ), 0 ≤ F →
      MemLp f q (volume.restrict (ball z R)) →
      eLpNorm f q (volume.restrict (ball z R)) ≤ ENNReal.ofReal F →
      ∃ h : E → ℝ, IsDirichletTest s (ball z R) h ∧
        (∀ φ, IsDirichletTest s (ball z R) φ → nonlocalForm K h φ = ∫ x, f x * φ x) ∧
        ∀ᵐ x : E, |h x| ≤ C * F * R ^ (2 * s - d / q.toReal) := by
  obtain ⟨κ, C, hκ, hC, H⟩ :=
    exists_ae_abs_le_of_isNonlocalDirichletSol (d := d) hd hs.1 hlam hq hqd
  refine ⟨κ, C, hκ, hC, fun Lam A K hK z R hR hA f F hF hf hfF ↦ ?_⟩
  have : IsFiniteMeasure (volume.restrict (ball z R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have h0 : IsDirichletTest s (ball z R) (0 : E → ℝ) :=
    ⟨⟨MemLp.zero, by simp [fracDiffENorm]⟩, fun _ _ ↦ rfl⟩
  obtain ⟨h, hh⟩ := exists_isNonlocalDirichletSol hd hs isBounded_ball measurableSet_ball
    isOpen_univ (subset_univ (closure (ball z R))) hK
    (h0.toHasGlobalEnergy.hasLocalEnergy hs.1 univ) (hf.mono_exponent hq)
  exact ⟨h, by simpa using hh.exterior, hh.equation,
    H Lam A K hK _ z R hR measurableSet_ball subset_rfl hA f h F hF hf hfF hh⟩

/-- **Removal of the right side** for supersolutions which are nonnegative on a ball: there is a
function `w` with `u ≤ w ≤ u + 2 m`, `m = C R^{2s − d/q} ‖f‖_q`, which is nonnegative on the ball
and a supersolution without right side, and the tail of its negative part is not larger. If `u` is a
solution, then `w` is in both De Giorgi classes. -/
private theorem exists_modification (hd : 0 < d) (hs : s ∈ Ioo (0 : ℝ) 1) (hlam : 0 < lam)
    {q : ℝ≥0∞} (hq : 2 ≤ q) (hqd : d / q.toReal < 2 * s) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (Lam A : ℝ) (K : E → E → ℝ), IsNonlocalKernel s lam Lam A K →
      ∀ (Ω : Set E) (f u : E → ℝ), IsNonlocalWeakSuper s Ω K f u →
      ∀ (z : E) (R : ℝ), 0 < R → A * R ^ (2 * s) ≤ κ → closedBall z R ⊆ Ω → ∀ F : ℝ, 0 ≤ F →
      MemLp f q (volume.restrict (ball z R)) →
      eLpNorm f q (volume.restrict (ball z R)) ≤ ENNReal.ofReal F →
      (∀ᵐ y ∂volume.restrict (ball z R), 0 ≤ u y) →
      ∃ w : E → ℝ, Measurable w ∧ ∫⁻ y in ball z R, ENNReal.ofReal (w y ^ 2) < ⊤ ∧
        MemFDGMinus s (caccioppoliConstSmall d s lam Lam κ) (ball z R) w ∧
        (IsNonlocalWeakSol s Ω K f u →
          MemFDGPlus s (caccioppoliConstSmall d s lam Lam κ) (ball z R) w) ∧
        (∀ᵐ y ∂volume.restrict (ball z R), 0 ≤ w y) ∧
        (∀ z ρ, 0 < ρ → fractionalTail d s w z ρ < ⊤) ∧
        fractionalTail d s (fun y ↦ max (-w y) 0) z R ≤
          fractionalTail d s (fun y ↦ max (-u y) 0) z R ∧
        ∀ᵐ y : E, u y ≤ w y ∧ w y ≤ u y + 2 * (C * F * R ^ (2 * s - d / q.toReal)) := by
  obtain ⟨κ, C, hκ, hC, H⟩ := exists_potential (d := d) hd hs hlam hq hqd
  refine ⟨κ, C, hκ, hC, fun Lam A K hK Ω f u hu z R hR hA hRΩ F hF hf hfF hu0 ↦ ?_⟩
  obtain ⟨h, hhD, hhe, hhb⟩ := H Lam A K hK z R hR hA f F hF hf hfF
  set m := C * F * R ^ (2 * s - d / q.toReal)
  have hhl := hhD.toHasGlobalEnergy.hasLocalEnergy hs.1 Ω
  have hBΩ : ball z R ⊆ Ω := ball_subset_closedBall.trans hRΩ
  set w₀ : E → ℝ := fun x ↦ (u - h) x + m
  have hloc : HasLocalEnergy s Ω w₀ := (hu.1.sub hhl).add_const hs.1 m
  have hm := hloc.weighted.aestronglyMeasurable
  have he := hm.ae_eq_mk
  have hw := hloc.congr_ae he
  have hform (φ : E → ℝ) (hφ : IsNonlocalTest s (ball z R) φ) :
      nonlocalForm K (hm.mk w₀) φ = nonlocalForm K u φ - ∫ x, f x * φ x := by
    have h1 := ((hu.1.sub hhl).mono hBΩ).nonlocalForm_add_left hs.1 hK (hhl.mono hBΩ) isOpen_ball hφ
    rw [sub_add_cancel, hhe φ hφ.isDirichletTest] at h1
    rw [← nonlocalForm_congr_ae_left he, nonlocalForm_add_const_left]
    linarith
  have huw : ∀ᵐ y : E, u y ≤ hm.mk w₀ y ∧ hm.mk w₀ y ≤ u y + 2 * m := by
    filter_upwards [he, hhb] with y h1 h2
    rw [← h1]
    simp only [w₀, Pi.sub_apply]
    constructor <;> linarith [(abs_le.1 h2).1, (abs_le.1 h2).2]
  have hconst := caccioppoliConst_le_small (d := d) (Lam := Lam) hlam hA
  refine ⟨hm.mk w₀, hm.stronglyMeasurable_mk.measurable, hw.setLIntegral_sq_lt_top hRΩ, ?_,
    fun hsol ↦ ?_, ?_, fun z' ρ hρ ↦ hw.fractionalTail_lt_top hs.1 z' hρ,
    fractionalTail_mono_ae (huw.mono fun y hy ↦ ?_) z R, huw⟩
  · refine MemFDGPlus.mono_const (IsNonlocalWeakSub.memFDGPlus hd hs.1 hs.2 hK le_rfl
      ⟨(hw.mono hBΩ).neg, fun φ hφ hφ0 ↦ ?_⟩) hconst
    rw [nonlocalForm_neg_left, hform φ hφ]
    simpa using hu.2 φ (hφ.mono hBΩ) hφ0
  · refine MemFDGPlus.mono_const (IsNonlocalWeakSub.memFDGPlus hd hs.1 hs.2 hK le_rfl
      ⟨hw.mono hBΩ, fun φ hφ _ ↦ ?_⟩) hconst
    rw [hform φ hφ, hsol.2 φ (hφ.mono hBΩ)]
    simp
  · filter_upwards [ae_restrict_of_ae huw, hu0] with y h1 h2
    exact h2.trans h1.1
  · rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (by linarith [hy.1]) le_rfl

/-- The error of the modification is absorbed in the constant. -/
private theorem mul_add_le_of_modification {C₀ C₁ a w T F P : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (ha : 0 ≤ a) (hT : 0 ≤ T) (hF : 0 ≤ F * P) (hw : w ≤ a + 2 * (C₀ * F * P)) :
    C₁ * (w + T) ≤ C₁ * (1 + 2 * C₀) * (a + T + F * P) := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₁
  linarith [mul_nonneg hC₀ ha, mul_nonneg hC₀ hT]

/-! ### The inequalities -/

/-- **The weak Harnack inequality for nonlocal equations**: let `u` be a weak supersolution of
`L_K u ≥ f` in `Ω`, `closedBall x R ⊆ Ω`, `u ≥ 0` on `B_R(x)` and `r ≤ σ R`, `σ < 1`. Then
`(⨍_{B_r} u^ε)^{1/ε} ≤ C (u(y) + (r/R)^{2s} Tail(u₋; x, R) + R^{2s − d/q} ‖f‖_{L^q(B_R)})` for
almost every `y ∈ B_r(x)`. The function `u` may be negative outside `B_R(x)`. -/
theorem exists_weakHarnack_of_isNonlocalWeakSuper (hd : 0 < d) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) {q : ℝ≥0∞} (hq : 2 ≤ q) (hqd : d / q.toReal < 2 * s)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ κ ε C : ℝ, 0 < κ ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧ ∀ (A : ℝ) (K : E → E → ℝ),
      IsNonlocalKernel s lam Lam A K →
      ∀ (Ω : Set E) (f u : E → ℝ), IsNonlocalWeakSuper s Ω K f u →
      ∀ (x : E) (R r T F : ℝ), 0 < r → r ≤ σ * R → 0 ≤ T → 0 ≤ F → A * R ^ (2 * s) ≤ κ →
      closedBall x R ⊆ Ω → MemLp f q (volume.restrict (ball x R)) →
      eLpNorm f q (volume.restrict (ball x R)) ≤ ENNReal.ofReal F →
      (∀ᵐ y ∂volume.restrict (ball x R), 0 ≤ u y) →
      fractionalTail d s (fun y ↦ max (-u y) 0) x R ≤ ENNReal.ofReal T →
      ∀ᵐ y ∂volume.restrict (ball x r),
        (⨍⁻ y' in ball x r, ENNReal.ofReal (u y' ^ ε) ∂volume) ^ (1 / ε) ≤
          ENNReal.ofReal
            (C * (u y + (r / R) ^ (2 * s) * T + F * R ^ (2 * s - d / q.toReal))) := by
  obtain ⟨κ, C₀, hκ, hC₀, hmod⟩ := exists_modification (d := d) hd hs hlam hq hqd
  obtain ⟨ε, C₁, hε, hε1, hC₁, H⟩ := exists_weakHarnack_of_memFDGMinus d hd hs.1 hs.2
    (caccioppoliConstSmall_nonneg (d := d) hs.2 hlam hLam hκ.le) hσ hσ1
  refine ⟨κ, ε, C₁ * (1 + 2 * C₀), hκ, hε, hε1, by positivity,
    fun A K hK Ω f u hu x R r T F hr hrR hT hF hA hRΩ hf hfF hu0 hTail ↦ ?_⟩
  have hR : 0 < R := pos_of_mul_pos_right (hr.trans_le hrR) hσ.le
  obtain ⟨w, hwm, hw2, hwP, -, hw0, -, hwT, huw⟩ :=
    hmod Lam A K hK Ω f u hu x R hR hA hRΩ F hF hf hfF hu0
  have hwT := hwT.trans hTail
  have hsub : ball x r ⊆ ball x R := ball_subset_ball (by nlinarith)
  have hu0r := ae_restrict_of_ae_restrict_of_subset hsub hu0
  filter_upwards [H x R r T hr hrR hT w hwm hw2 hwP hw0 hwT, ae_restrict_of_ae huw, hu0r]
    with y hy hy1 hy0
  have h1 : (⨍⁻ y' in ball x r, ENNReal.ofReal (u y' ^ ε) ∂volume) ^ (1 / ε) ≤
      (⨍⁻ y' in ball x r, ENNReal.ofReal (w y' ^ ε) ∂volume) ^ (1 / ε) := by
    rw [setLAverage_eq, setLAverage_eq]
    refine ENNReal.rpow_le_rpow (ENNReal.div_le_div_right (lintegral_mono_ae ?_) _) (by positivity)
    filter_upwards [ae_restrict_of_ae huw, hu0r] with y' h2 h3
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow h3 h2.1 hε.le)
  refine h1.trans (hy.trans (ENNReal.ofReal_le_ofReal ?_))
  exact mul_add_le_of_modification hC₀.le hC₁.le hy0 (by positivity) (by positivity) hy1.2

/-- **The Harnack inequality for nonlocal equations**: let `u` be a weak solution of `L_K u = f` in
`Ω`, `closedBall x R ⊆ Ω`, `u ≥ 0` on `B_R(x)` and `r ≤ σ R`, `σ < 1`. Then
`u(y') ≤ C (u(y) + (r/R)^{2s} Tail(u₋; x, R) + R^{2s − d/q} ‖f‖_{L^q(B_R)})` for almost all `y`,
`y'` in `B_r(x)`. The function `u` may be negative outside `B_R(x)`. -/
theorem exists_harnack_of_isNonlocalWeakSol (hd : 0 < d) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) {q : ℝ≥0∞} (hq : 2 ≤ q) (hqd : d / q.toReal < 2 * s)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (A : ℝ) (K : E → E → ℝ), IsNonlocalKernel s lam Lam A K →
      ∀ (Ω : Set E) (f u : E → ℝ), IsNonlocalWeakSol s Ω K f u →
      ∀ (x : E) (R r T F : ℝ), 0 < r → r ≤ σ * R → 0 ≤ T → 0 ≤ F → A * R ^ (2 * s) ≤ κ →
      closedBall x R ⊆ Ω → MemLp f q (volume.restrict (ball x R)) →
      eLpNorm f q (volume.restrict (ball x R)) ≤ ENNReal.ofReal F →
      (∀ᵐ y ∂volume.restrict (ball x R), 0 ≤ u y) →
      fractionalTail d s (fun y ↦ max (-u y) 0) x R ≤ ENNReal.ofReal T →
      ∀ᵐ y ∂volume.restrict (ball x r), ∀ᵐ y' ∂volume.restrict (ball x r),
        u y' ≤ C * (u y + (r / R) ^ (2 * s) * T + F * R ^ (2 * s - d / q.toReal)) := by
  obtain ⟨κ, C₀, hκ, hC₀, hmod⟩ := exists_modification (d := d) hd hs hlam hq hqd
  obtain ⟨C₁, hC₁, H⟩ := exists_harnack_of_mem_fdgClass d hd hs.1 hs.2
    (caccioppoliConstSmall_nonneg (d := d) hs.2 hlam hLam hκ.le) hσ hσ1
  refine ⟨κ, C₁ * (1 + 2 * C₀), hκ, by positivity,
    fun A K hK Ω f u hu x R r T F hr hrR hT hF hA hRΩ hf hfF hu0 hTail ↦ ?_⟩
  have hR : 0 < R := pos_of_mul_pos_right (hr.trans_le hrR) hσ.le
  obtain ⟨w, hwm, hw2, hwP, hwP', hw0, hwfin, hwT, huw⟩ :=
    hmod Lam A K hK Ω f u hu.super x R hR hA hRΩ F hF hf hfF hu0
  have hwT := hwT.trans hTail
  have hsub : ball x r ⊆ ball x R := ball_subset_ball (by nlinarith)
  filter_upwards [H x R r T hr hrR hT w ⟨hwm, hw2, hwP' hu, hwP⟩ hw0 hwfin hwT,
    ae_restrict_of_ae huw, ae_restrict_of_ae_restrict_of_subset hsub hu0] with y hy hy1 hy0
  filter_upwards [hy, ae_restrict_of_ae huw] with y' hy' hy1'
  refine hy1'.1.trans (hy'.trans ?_)
  exact mul_add_le_of_modification hC₀.le hC₁.le hy0 (by positivity) (by positivity) hy1.2

end EllipticRegularity
