import PDEResLib.EllipticRegularity.Elliptic.Schauder.FirstOrder
import PDEResLib.EllipticRegularity.Parabolic.Schauder.AffineDecay
import PDEResLib.EllipticRegularity.Parabolic.Schauder.AffineRepresentative
import PDEResLib.EllipticRegularity.Parabolic.Schauder.FrozenCoefficients

/-!
# Interior `C^{1+α,(1+α)/2}` estimates in divergence form

Weak solutions of `∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F`, where `A` and `F` are Hölder continuous for the
parabolic distance with the exponent `α`, `b` is bounded and `f ∈ L^q`, `α ≤ 1 − (d+2)/q`, have in
the interior a spatial derivative which is Hölder continuous with the exponent `α`, and they are
Hölder continuous in time with the exponent `(1+α)/2`.

## Main results

* `exists_improvement_of_isWeakSolution`: the approximation of a weak solution by affine functions
  of the space variable improves from scale to scale.
* `exists_representative_of_space_affine_approx`: the representative with Hölder continuous spatial
  derivative from the approximation at every point.
* `exists_firstOrder_estimate_of_isWeakSolution`: the **interior `C^{1+α,(1+α)/2}` estimate**.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Chapter IV.
-/

open MeasureTheory TopologicalSpace Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- Coefficients which are continuous on a backward cylinder satisfy the ellipticity bounds at every
point, including the points at the final time. -/
theorem IsEllipticCoeff.of_continuousOn_cylinder {z₀ : ℝ × 𝔼 d} {R lam Lam B : ℝ}
    {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : ℝ × (𝔼 d) → 𝔼 d}
    (hA : IsEllipticCoeff (timeCylinder (z₀.1 - R ^ 2) z₀.1 (openBall z₀.2 R)) lam Lam B A b)
    (hc : ContinuousOn A (cylinder z₀ R)) {z : ℝ × 𝔼 d} (hz : z ∈ cylinder z₀ R) :
    (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) ∧ ‖A z‖ ≤ Lam := by
  set O := timeCylinder (z₀.1 - R ^ 2) z₀.1 (openBall z₀.2 R) with hO
  have hOs : (O : Set (ℝ × 𝔼 d)) ⊆ cylinder z₀ R := prod_mono Ioo_subset_Ioc_self Subset.rfl
  set T : Set (ℝ × 𝔼 d) := {y | y ∈ (O : Set (ℝ × 𝔼 d)) →
    (∀ ξ : 𝔼 d, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A y ξ) ξ) ∧ ‖A y‖ ≤ Lam} with hT
  have h1 : ∀ᵐ y ∂(volume : Measure (ℝ × 𝔼 d)), y ∈ T :=
    (ae_restrict_iff' O.isOpen.measurableSet).1 (hA.lower.and hA.upper)
  have hzO : z ∈ closure (O : Set (ℝ × 𝔼 d)) := by
    change z ∈ closure (Ioo (z₀.1 - R ^ 2) z₀.1 ×ˢ ball z₀.2 R)
    rw [closure_prod_eq, closure_Ioo (hz.1.1.trans_le hz.1.2).ne]
    exact ⟨Ioc_subset_Icc_self hz.1, subset_closure hz.2⟩
  have h2 : z ∈ closure ((O : Set (ℝ × 𝔼 d)) ∩ T) :=
    closure_minimal ((Measure.dense_of_ae h1).open_subset_closure_inter O.isOpen) isClosed_closure
      hzO
  have h3 : ContinuousWithinAt A ((O : Set (ℝ × 𝔼 d)) ∩ T) z :=
    (hc z hz).mono (inter_subset_left.trans hOs)
  refine ⟨fun ξ ↦ ?_, ?_⟩
  · refine ContinuousWithinAt.closure_le h2 continuousWithinAt_const
      ((h3.clm_apply continuousWithinAt_const).inner continuousWithinAt_const) fun y hy ↦ ?_
    exact (hy.2 hy.1).1 ξ
  · exact ContinuousWithinAt.closure_le h2 h3.norm continuousWithinAt_const fun y hy ↦
      (hy.2 hy.1).2

/-- The size `K_F R^{1+α} + R^{2−(d+2)/q} ‖f‖_{L^q(Q_R(z))}` of the data in the
`C^{1+α,(1+α)/2}` estimate. -/
def parabolicHolderDataNorm (α KF : ℝ) (f : ℝ × (𝔼 d) → ℝ) (q : ℝ≥0) (z : ℝ × 𝔼 d) (R : ℝ) : ℝ :=
  KF * R ^ (1 + α) +
    R ^ (2 - ((d : ℝ) + 2) / q) * (eLpNorm f q (volume.restrict (cylinder z R))).toReal

/-- The size of the data is nonnegative. -/
theorem parabolicHolderDataNorm_nonneg {α KF : ℝ} (hKF : 0 ≤ KF) (f : ℝ × (𝔼 d) → ℝ) (q : ℝ≥0)
    (z : ℝ × 𝔼 d) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ parabolicHolderDataNorm α KF f q z R := by
  unfold parabolicHolderDataNorm
  positivity

/-- The size of the data on a smaller cylinder. -/
theorem parabolicHolderDataNorm_mono {α KF : ℝ} (hα : 0 ≤ α) (hKF : 0 ≤ KF)
    {f : ℝ × (𝔼 d) → ℝ} {q : ℝ≥0} (hq : ((d : ℝ) + 2) / q ≤ 2) {y z : ℝ × 𝔼 d} {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (h : cylinder z r ⊆ cylinder y R)
    (hf : MemLp f q (volume.restrict (cylinder y R))) :
    parabolicHolderDataNorm α KF f q z r ≤ parabolicHolderDataNorm α KF f q y R := by
  have h1 := ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure f (Measure.restrict_mono h le_rfl))
  have hR := hr.trans hrR
  unfold parabolicHolderDataNorm
  gcongr

/-- The `L²` average over a cylinder in terms of the `L^q` norm. -/
theorem ofReal_mul_eLpNorm_avgMeasure_le {q : ℝ≥0} (hq : 2 ≤ q) (f : ℝ × (𝔼 d) → ℝ) (z : ℝ × 𝔼 d)
    {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r * eLpNorm f 2 ((parabolic d).avgMeasure z r) ≤
      ENNReal.ofReal (r ^ (1 - ((d : ℝ) + 2) / q) *
        volume.real (ball (0 : 𝔼 d) 1) ^ (-(1 / (q : ℝ)))) *
          eLpNorm f q (volume.restrict (cylinder z r)) := by
  have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := parabolic d) z hr
  have hv : 0 < volume.real (ball (0 : 𝔼 d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set v := volume.real (ball (0 : 𝔼 d) 1) with hvd
  have hvol : volume (cylinder z r) = ENNReal.ofReal (r ^ ((d : ℕ) + 2) * v) := by
    rw [volume_cylinder z hr, ENNReal.ofReal_mul (by positivity), hvd,
      ofReal_measureReal measure_ball_lt_top.ne]
  have h1 : eLpNorm f 2 ((parabolic d).avgMeasure z r) ≤
      eLpNorm f q ((parabolic d).avgMeasure z r) :=
    eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hq)
  have h2 : eLpNorm f q ((parabolic d).avgMeasure z r) =
      ENNReal.ofReal ((r ^ ((d : ℕ) + 2) * v) ^ (-(1 / (q : ℝ)))) *
        eLpNorm f q (volume.restrict (cylinder z r)) := by
    change eLpNorm f q ((volume (cylinder z r))⁻¹ • volume.restrict (cylinder z r)) = _
    rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.inv_ne_zero.2 (hvol ▸ ENNReal.ofReal_ne_top)),
      smul_eq_mul, ENNReal.inv_rpow, ← ENNReal.rpow_neg, hvol,
      ENNReal.ofReal_rpow_of_pos (by positivity)]
    simp
  refine (mul_le_mul_right (h1.trans_eq h2) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le]
  congr 2
  rw [Real.mul_rpow (by positivity) hv.le, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_mul hr.le,
    sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
  congr 3
  push_cast
  ring

/-- The power of the parabolic distance from the center in a cylinder. -/
private theorem rpow_parabolicDist_le {E : Type*} [NormedAddCommGroup E] {z y : ℝ × E} {r α : ℝ}
    (hr : 0 ≤ r) (hα : 0 ≤ α) (hy : y ∈ cylinder z r) : parabolicDist y z ^ α ≤ r ^ α :=
  Real.rpow_le_rpow (parabolicDist_nonneg y z)
    (parabolicDist_le_of_mem_closedCylinder hr (cylinder_subset_closedCylinder z r hy)) hα

/-- The equation of `u − ℓ` on `Q_r(z)`, for an affine function `ℓ = c + l (x − x₀)` of the space
variable, and the size of its data. -/
private theorem exists_data_sub_spaceAffine {α : ℝ} (hα : 0 < α) {q : ℝ≥0} (hq : 2 ≤ q)
    {lam Lam B KA KF R r : ℝ} {z : ℝ × 𝔼 d} {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d}
    {b F : ℝ × (𝔼 d) → 𝔼 d} {f u : ℝ × (𝔼 d) → ℝ} {Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (hu : IsWeakSolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b f F u Du)
    (hA : IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b)
    (hAz : ∀ y ∈ cylinder z r, ‖A y - A z‖ ≤ KA * r ^ α) (hKA0 : 0 ≤ KA)
    (hf : MemLp f q (volume.restrict (cylinder z R)))
    (hFh : ∀ y ∈ cylinder z R, ∀ w ∈ cylinder z R, ‖F y - F w‖ ≤ KF * parabolicDist y w ^ α)
    (hKF0 : 0 ≤ KF) (c : ℝ) (l : (𝔼 d) →L[ℝ] ℝ) :
    ∃ f' F' Dw, IsWeakSolution (z.1 - r ^ 2) z.1 (openBall z.2 r) A b f' F'
        (fun y ↦ u y - (c + l (y.2 - z.2))) Dw ∧
      MemLp f' 2 (volume.restrict (cylinder z r)) ∧
      MemLp F' 2 (volume.restrict (cylinder z r)) ∧
      eLpNorm F' 2 ((parabolic d).avgMeasure z r) +
        ENNReal.ofReal r * eLpNorm f' 2 ((parabolic d).avgMeasure z r) ≤
          ENNReal.ofReal (KF * r ^ α + KA * r ^ α * ‖l‖ + (r ^ (1 - ((d : ℝ) + 2) / q) *
            (volume.real (ball (0 : 𝔼 d) 1) ^ (-(1 / (q : ℝ))) *
              (eLpNorm f q (volume.restrict (cylinder z R))).toReal) + r * 1 * (‖l‖ * B))) := by
  have hB0 := hA.bound_nonneg
  have hsub : cylinder z r ⊆ cylinder z R := cylinder_subset_cylinder z hr.le hrR
  have ht : z.1 - R ^ 2 ≤ z.1 - r ^ 2 := by gcongr
  have hΩ : openBall z.2 r ≤ openBall z.2 R := ball_subset_ball hrR
  have hA' := hA.mono (timeCylinder_mono ht (le_refl z.1) hΩ)
  have hms := Measure.restrict_mono hsub (le_refl (volume : Measure (ℝ × 𝔼 d)))
  have hFz : ∀ y ∈ cylinder z r, ‖F y - F z‖ ≤ KF * r ^ α := fun y hy ↦
    (hFh y (hsub hy) z (mem_cylinder_self z (hr.trans_le hrR))).trans
      (mul_le_mul_of_nonneg_left (rpow_parabolicDist_le hr.le hα.le hy) hKF0)
  have hQm := measurableSet_cylinder z r
  have hres := restrict_cylinder z r
  have hf2 : MemLp f 2 (volume.restrict (cylinder z r)) :=
    (hf.mono_measure hms).mono_exponent (by exact_mod_cast hq)
  have hF2 : MemLp F 2 (volume.restrict (cylinder z r)) :=
    .of_bound (((continuousOn_of_le_parabolicDist hα hFh).mono hsub).aestronglyMeasurable hQm)
      (‖F z‖ + KF * r ^ α) (ae_restrict_of_forall_mem hQm fun y hy ↦
        (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl (hFz y hy)))
  have hw := (hu.mono ht le_rfl hΩ).sub_spaceAffine hA' (hres ▸ hf2) (hres ▸ hF2) c l
    (F z - A z (gradOf l))
  have hAm := hA'.aestronglyMeasurable
  have hbm := hA'.aestronglyMeasurable_drift
  have hbB := hA'.drift_le
  rw [← hres] at hAm hbm hbB
  have hFb : ∀ᵐ y ∂volume.restrict (cylinder z r),
      ‖F y - A y (gradOf l) - (F z - A z (gradOf l))‖ ≤ KF * r ^ α + KA * r ^ α * ‖l‖ :=
    ae_restrict_of_forall_mem hQm fun y hy ↦
      norm_gradOf l ▸ norm_flux_sub_le (hAz y hy) (hFz y hy) (gradOf l)
  have hFm := (hF2.aestronglyMeasurable.sub (hAm.apply_continuousLinearMap (gradOf l))).sub
    (aestronglyMeasurable_const (b := F z - A z (gradOf l)))
  have hlb : ∀ᵐ y ∂volume.restrict (cylinder z r), ‖l (b y)‖ ≤ ‖l‖ * B :=
    hbB.mono fun y hy ↦ l.le_opNorm_of_le hy
  have hlbm := l.continuous.comp_aestronglyMeasurable hbm
  refine ⟨_, _, _, hw, hf2.sub (.of_bound hlbm _ hlb), .of_bound hFm _ hFb, ?_⟩
  have h1 : ENNReal.ofReal r * eLpNorm f 2 ((parabolic d).avgMeasure z r) ≤
      ENNReal.ofReal (r ^ (1 - ((d : ℝ) + 2) / q) * (volume.real (ball (0 : 𝔼 d) 1) ^
        (-(1 / (q : ℝ))) * (eLpNorm f q (volume.restrict (cylinder z R))).toReal)) := by
    rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
    exact (ofReal_mul_eLpNorm_avgMeasure_le hq f z hr).trans
      (mul_le_mul_right (eLpNorm_mono_measure f hms) _)
  have h2 := CylinderGeometry.eLpNorm_avgMeasure_le_of_ae_bound (G := parabolic d) (s := 2) hr hFm
    hFb
  have h3 := CylinderGeometry.eLpNorm_avgMeasure_le_of_ae_bound (G := parabolic d) (s := 2) hr hlbm
    hlb
  rw [ENNReal.ofReal_add (by positivity) (by positivity), mul_one,
    ENNReal.ofReal_add (p := _ * (_ * _)) (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := r) hr.le]
  refine add_le_add h2 ((mul_le_mul_right (eLpNorm_sub_le one_le_two) _).trans ?_)
  rw [mul_add]
  exact add_le_add h1 (mul_le_mul_right h3 _)

/-- **The approximation by affine functions of the space variable improves.** Let `u` be a weak
solution in `Q_R(z)` with Hölder continuous `A` and `F`. There are `θ ∈ (0, 1)` and `C` such that
for every `ε > 0` an approximation on `Q_r(z)`, `r ≤ σ R`, with the error `Y` gives one on
`Q_{θr}(z)` with the error `θ^{1+α} Y/2`, up to a term with the slope and the data. -/
theorem exists_improvement_of_isWeakSolution (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {q : ℝ≥0} (hq : 2 ≤ q) (hαq : α ≤ 1 - ((d : ℝ) + 2) / q) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < C ∧ ∀ ε, 0 < ε → ∃ σ, 0 < σ ∧ σ ≤ 1 ∧
      ∀ (z : ℝ × 𝔼 d) (R : ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b F : ℝ × (𝔼 d) → 𝔼 d)
      (f u : ℝ × (𝔼 d) → ℝ) (Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ) (KA KF B : ℝ), 0 < R →
      IsWeakSolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b f F u Du →
      IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b →
      (∀ y ∈ cylinder z R, ∀ w ∈ cylinder z R, ‖A y - A w‖ ≤ KA * parabolicDist y w ^ α) →
      0 ≤ KA → KA * R ^ α ≤ κ → B * R ≤ κ → MemLp f q (volume.restrict (cylinder z R)) →
      (∀ y ∈ cylinder z R, ∀ w ∈ cylinder z R, ‖F y - F w‖ ≤ KF * parabolicDist y w ^ α) →
      0 ≤ KF → ∀ (r Y c : ℝ) (l : (𝔼 d) →L[ℝ] ℝ), 0 < r → r ≤ σ * R → 0 ≤ Y →
      eLpNorm (fun y ↦ u y - (c + l (y.2 - z.2))) 2 ((parabolic d).avgMeasure z r) ≤
        ENNReal.ofReal Y →
      ∃ (c' : ℝ) (l' : (𝔼 d) →L[ℝ] ℝ),
        eLpNorm (fun y ↦ u y - (c' + l' (y.2 - z.2))) 2 ((parabolic d).avgMeasure z (θ * r)) ≤
          ENNReal.ofReal (θ ^ (1 + α) / 2 * Y + (r / (σ * R)) ^ (1 + α) *
            (ε * (σ * R * ‖l‖) + C * parabolicHolderDataNorm α KF f q z R)) := by
  obtain ⟨C, θ₁, hC, hθ₁, hθ₁1, hdec⟩ := exists_parabolic_affine_decay d hlam Lam (2 * κ)
  obtain ⟨θ, hθ, hθθ₁, hCθ⟩ := exists_mul_sq_le (C := C) hα1 hθ₁
  set D := (1 / θ) ^ ((d : ℕ) + 2) with hD
  have hD0 : 0 < D := by positivity
  set v := volume.real (ball (0 : 𝔼 d) 1) ^ (-(1 / (q : ℝ))) with hv
  have hv0 : 0 ≤ v := by positivity
  refine ⟨θ, C * D * (1 + v), hθ, hθθ₁.trans_lt hθ₁1, by positivity, fun ε hε ↦ ?_⟩
  obtain ⟨σ, hσ, hσ1, hscale⟩ := exists_scale_decay_le hα hα1 hαq hθ hκ hC.le hD0.le zero_le_one
    hCθ hε
  refine ⟨σ, hσ, hσ1, fun z R A b F f u Du KA KF B hR hu hA hAh hKA0 hKA hBR hf hFh hKF0
    r Y c l hr hrσ hY hY' ↦ ?_⟩
  have hB0 := hA.bound_nonneg
  set nf := (eLpNorm f q (volume.restrict (cylinder z R))).toReal with hnf
  have hnf0 : 0 ≤ nf := ENNReal.toReal_nonneg
  obtain ⟨hrR, hκ', hfin⟩ := hscale hR hr hrσ hKF0 (mul_nonneg hv0 hnf0) (norm_nonneg l) hY hKA hBR
  have hrr : z.1 - R ^ 2 ≤ z.1 - r ^ 2 := by gcongr
  have hzR : z ∈ cylinder z R := mem_cylinder_self z hR
  obtain ⟨hlow, hup⟩ := hA.of_continuousOn_cylinder (continuousOn_of_le_parabolicDist hα hAh) hzR
  have hAz : ∀ y ∈ cylinder z r, ‖A y - A z‖ ≤ KA * r ^ α := fun y hy ↦
    (hAh y (cylinder_subset_cylinder z hr.le hrR hy) z hzR).trans
      (mul_le_mul_of_nonneg_left (rpow_parabolicDist_le hr.le hα.le hy) hKA0)
  obtain ⟨f', F', Dw, hw, hf', hF', hdata⟩ :=
    exists_data_sub_spaceAffine hα hq hr hrR hu hA hAz hKA0 hf hFh hKF0 c l
  obtain ⟨c', l', hcl⟩ := hdec z r A (A z) b F' f' _ Dw B (KA * r ^ α) Y _ hr hw
    (hA.mono (timeCylinder_mono hrr (le_refl z.1) (ball_subset_ball hrR))) hlow hup
    (ae_restrict_of_forall_mem (measurableSet_cylinder z r) hAz) (by positivity) hκ' hf' hF' hY
    (by positivity) hY' hdata
  refine ⟨c + c', l + l', ?_⟩
  have h1 : (fun y : ℝ × 𝔼 d ↦ u y - (c + c' + (l + l') (y.2 - z.2))) =
      fun y ↦ u y - (c + l (y.2 - z.2)) - (c' + l' (y.2 - z.2)) := by
    ext y
    rw [add_apply]
    ring
  rw [h1]
  refine (hcl θ hθ hθθ₁).trans (ENNReal.ofReal_le_ofReal (hfin.trans ?_))
  have h2 : 2 - ((d : ℝ) + 2) / q = 1 + (1 - ((d : ℝ) + 2) / q) := by ring
  rw [parabolicHolderDataNorm, h2, mul_assoc (C * D)]
  gcongr
  have h4 : 0 ≤ KF * R ^ (1 + α) := by positivity
  have h5 : 0 ≤ R ^ (1 + (1 - ((d : ℝ) + 2) / q)) * nf := by positivity
  linarith [mul_nonneg hv0 h4]

/-- **Approximation at a point on all scales.** Let `u` be a weak solution in `Q_R(z)` with Hölder
continuous `A` and `F`, whose average over `Q_{σR}(z)` is at most `X`. Then an affine function of
the space variable approximates `u` on the cylinders `Q_r(z)`, `r ≤ σ R`, with the error
`C (X + H) (r/(σR))^{1+α}`, where `H` is the size of the data. -/
theorem exists_space_affine_approximation (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {q : ℝ≥0} (hq : 2 ≤ q) (hαq : α ≤ 1 - ((d : ℝ) + 2) / q) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ σ C : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < C ∧
      ∀ (z : ℝ × 𝔼 d) (R : ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b F : ℝ × (𝔼 d) → 𝔼 d)
      (f u : ℝ × (𝔼 d) → ℝ) (Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ) (KA KF B X : ℝ), 0 < R →
      IsWeakSolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b f F u Du →
      IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b →
      (∀ y ∈ cylinder z R, ∀ w ∈ cylinder z R, ‖A y - A w‖ ≤ KA * parabolicDist y w ^ α) →
      0 ≤ KA → KA * R ^ α ≤ κ → B * R ≤ κ → MemLp f q (volume.restrict (cylinder z R)) →
      (∀ y ∈ cylinder z R, ∀ w ∈ cylinder z R, ‖F y - F w‖ ≤ KF * parabolicDist y w ^ α) →
      0 ≤ KF → 0 ≤ X → eLpNorm u 2 ((parabolic d).avgMeasure z (σ * R)) ≤ ENNReal.ofReal X →
      ∃ (c : ℝ) (l : (𝔼 d) →L[ℝ] ℝ), ∀ r, 0 < r → r ≤ σ * R →
        eLpNorm (fun y ↦ u y - (c + l (y.2 - z.2))) 2 ((parabolic d).avgMeasure z r) ≤
          ENNReal.ofReal (C * (X + parabolicHolderDataNorm α KF f q z R) *
            (r / (σ * R)) ^ (1 + α)) := by
  obtain ⟨θ, C₁, hθ, hθ1, hC₁, himp⟩ := exists_improvement_of_isWeakSolution d hα hα1 hq hαq hlam
    Lam hκ
  obtain ⟨K, hK, hcoef⟩ := exists_parabolic_affine_coeff_le (d : ℕ) one_le_two
  obtain ⟨ε₀, C₂, hε₀, hC₂, hiter⟩ := (parabolicAffineSpace (d : ℕ)
    one_le_two).exists_approximation_of_improvement_of_slope (E := (𝔼 d) →L[ℝ] ℝ) one_le_two
    (by linarith : (1 : ℝ) < 1 + α) hθ hθ1 hK
  obtain ⟨σ, hσ, hσ1, himp⟩ := himp ε₀ hε₀
  refine ⟨σ, C₂ * (1 + C₁), hσ, hσ1, by positivity,
    fun z R A b F f u Du KA KF B X hR hu hA hAh hKA0 hKA hBR hf hFh hKF0 hX hXu ↦ ?_⟩
  have hH0 := parabolicHolderDataNorm_nonneg (α := α) hKF0 f q z hR.le
  have hmem : ∀ p, p ∈ (parabolicAffineSpace (d : ℕ) one_le_two).carrier ↔
      ∃ v : ℝ × ((𝔼 d) →L[ℝ] ℝ), (fun y : ℝ × 𝔼 d ↦ v.1 + v.2 (y.2 - z.2)) = p := fun p ↦
    (mem_parabolicAffineSpace z).trans
      ⟨fun ⟨c, l, h⟩ ↦ ⟨(c, l), h.symm⟩, fun ⟨v, h⟩ ↦ ⟨v.1, v.2, h.symm⟩⟩
  obtain ⟨v, h⟩ := hiter (fun v y ↦ v.1 + v.2 (y.2 - z.2)) z ε₀
    (C₁ * parabolicHolderDataNorm α KF f q z R) (σ * R) X u
    (fun v w ↦ by ext y; simp; ring) hmem
    (fun v r hr ↦ (ENNReal.ofReal_le_ofReal (le_max_right _ _)).trans (hcoef z r v.1 v.2 hr))
    hε₀.le le_rfl (by positivity) (by positivity) hX hXu fun r Y v hr hrρ hY hv ↦
      (himp z R A b F f u Du KA KF B hR hu hA hAh hKA0 hKA hBR hf hFh hKF0 r Y v.1 v.2 hr hrρ hY
        hv).elim fun c ⟨l, h⟩ ↦ ⟨(c, l), h⟩
  refine ⟨v.1, v.2, fun r hr hrρ ↦ (h r hr hrρ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_assoc C₂ (1 + C₁)]
  gcongr
  linarith [mul_nonneg hC₁.le hX]

/-- **The weak differential is the spatial derivative** of a representative which is of class `C^1`
in the space variable. -/
theorem MemL2H1.ae_eq_spaceFDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {T₀ T₁ : ℝ} {Ω : Opens E}
    {u v : ℝ × E → ℝ} {Du : ℝ × E → E →L[ℝ] ℝ} (h : MemL2H1 T₀ T₁ Ω u Du)
    (huv : u =ᵐ[volume.restrict (timeCylinder T₀ T₁ Ω)] v)
    (hv : ∀ t ∈ Ioo T₀ T₁, ContDiffOn ℝ 1 (fun x ↦ v (t, x)) Ω)
    (hDv : AEStronglyMeasurable (spaceFDeriv v) (volume.restrict (timeCylinder T₀ T₁ Ω))) :
    Du =ᵐ[volume.restrict (timeCylinder T₀ T₁ Ω)] spaceFDeriv v := by
  have h1 : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), ∀ᵐ x ∂volume.restrict (Ω : Set E),
      ‖Du (t, x) - spaceFDeriv v (t, x)‖ = 0 := by
    filter_upwards [h.hasWeakFDeriv, ae_ae_of_ae_timeCylinder huv,
      ae_restrict_mem measurableSet_Ioo] with t h2 h3 ht
    have h4 := (h2.congr_ae h3 .rfl).weakFDeriv_ae_eq
    have h5 := (hasWeakFDeriv_of_contDiffOn (μ := volume) (hv t ht)).weakFDeriv_ae_eq
    filter_upwards [h4, h5] with x h6 h7
    rw [← h6, h7]
    exact norm_eq_zero.2 (sub_self _)
  have h2 := (h.memLp_deriv.aestronglyMeasurable.sub hDv).norm
  rw [restrict_timeCylinder] at h2 ⊢
  filter_upwards [ae_prod_of_ae_ae (nullMeasurableSet_eq_fun h2.aemeasurable
    (g := fun _ ↦ (0 : ℝ)) aemeasurable_const) h1] with z hz
  exact sub_eq_zero.1 (norm_eq_zero.1 hz)

/-- The `L²` average over a cylinder as the square root of the mean of the square. -/
theorem eLpNorm_two_avgMeasure_eq_sqrt {u : ℝ × (𝔼 d) → ℝ} {z : ℝ × 𝔼 d} {R : ℝ}
    (hu : MemLp u 2 (volume.restrict (cylinder z R))) (hR : 0 < R) :
    eLpNorm u 2 ((parabolic d).avgMeasure z R) =
      ENNReal.ofReal √(⨍ y in cylinder z R, u y ^ 2) := by
  have h1 : MemLp u 2 ((parabolic d).avgMeasure z R) := hu.smul_measure (ENNReal.inv_ne_top.2
    (CylinderGeometry.measure_cyl_ne_zero (G := parabolic d) z hR))
  rw [← ENNReal.ofReal_toReal h1.eLpNorm_ne_top,
    L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq h1]
  exact congrArg _ (congrArg _ (CylinderGeometry.integral_norm_sq_avgMeasure (G := parabolic d) ..))

/-- **The representative from affine approximation.** Let `u` be approximated at every point `z` of
the cylinder `Q_R(z₀)` by an affine function of the space variable, with the error
`M (r/ρ)^{1+α}` on `Q_r(z)`, `r ≤ ρ`, and let its averages over `Q_ρ(z)` be at most `X`. Then `u`
has a representative `v` which is differentiable in space, `Du = ∇v`, and `ρ |∇v|`, the Hölder
seminorm of `∇v` and the first-order remainder are bounded by `C (X + M)`. -/
theorem exists_representative_of_space_affine_approx (d : ℕ+) {s : ℝ≥0∞} (hs : 1 ≤ s) {α : ℝ}
    (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z₀ : ℝ × 𝔼 d) (R ρ M X : ℝ) (u : ℝ × (𝔼 d) → ℝ)
      (Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ), 0 < ρ → 0 ≤ M → 0 ≤ X →
      MemL2H1 (z₀.1 - R ^ 2) z₀.1 (openBall z₀.2 R) u Du →
      (∀ z ∈ cylinder z₀ R, AEStronglyMeasurable u (volume.restrict (cylinder z ρ))) →
      (∀ z ∈ cylinder z₀ R, ∃ (c : ℝ) (l : (𝔼 d) →L[ℝ] ℝ), ∀ r, 0 < r → r ≤ ρ →
        eLpNorm (fun y ↦ u y - (c + l (y.2 - z.2))) s ((parabolic d).avgMeasure z r) ≤
          ENNReal.ofReal (M * (r / ρ) ^ (1 + α))) →
      (∀ z ∈ cylinder z₀ R, eLpNorm u s ((parabolic d).avgMeasure z ρ) ≤ ENNReal.ofReal X) →
      ∃ v : ℝ × (𝔼 d) → ℝ, u =ᵐ[volume.restrict (cylinder z₀ R)] v ∧
        Du =ᵐ[volume.restrict (cylinder z₀ R)] spaceFDeriv v ∧
        (∀ y ∈ cylinder z₀ R, DifferentiableAt ℝ (fun x ↦ v (y.1, x)) y.2 ∧
          ρ * ‖spaceFDeriv v y‖ ≤ C * (X + M)) ∧
        ∀ y ∈ cylinder z₀ R, ∀ w ∈ cylinder z₀ R,
          ρ * ‖spaceFDeriv v y - spaceFDeriv v w‖ ≤ C * (X + M) * (parabolicDist y w / ρ) ^ α ∧
          |v w - v y - spaceFDeriv v y (w.2 - y.2)| ≤
            C * (X + M) * (parabolicDist y w / ρ) ^ (1 + α) := by
  obtain ⟨C, hC, hbds⟩ := exists_firstOrder_bounds_of_space_affine_approx d hs hα
  refine ⟨C, hC, fun z₀ R ρ M X u Du hρ hM hX hu hum happ huX ↦ ?_⟩
  choose! c l hcl using happ
  set S := cylinder z₀ R with hS
  obtain ⟨hb1, hb2, hb3⟩ := hbds S ρ M X u c l hρ hM hX hcl huX
  set O := timeCylinder (z₀.1 - R ^ 2) z₀.1 (openBall z₀.2 R) with hO
  have hOS : (O : Set (ℝ × 𝔼 d)) ⊆ S := prod_mono Ioo_subset_Ioc_self Subset.rfl
  have hres : volume.restrict S = volume.restrict (O : Set (ℝ × 𝔼 d)) := restrict_cylinder _ _
  have huc : u =ᵐ[volume.restrict (O : Set (ℝ × 𝔼 d))] c :=
    ae_eq_of_space_affine_approx hs hα hρ (by positivity) O.isOpen hOS
      (fun z hz ↦ hum z (hOS hz)) hu.memLp.aestronglyMeasurable hcl hb3
  have hslice : ∀ y ∈ S, HasFDerivAt (fun x ↦ c (y.1, x)) (l y) y.2 := fun y hy ↦ by
    refine hasFDerivAt_slice_of_compare hα hρ ?_ (hb3 y hy)
    filter_upwards [isOpen_ball.mem_nhds hy.2] with x hx using ⟨hy.1, hx⟩
  have hfd : ∀ y ∈ S, spaceFDeriv c y = l y := fun y hy ↦ (hslice y hy).fderiv
  have hlc : ContinuousOn l S := by
    refine continuousOn_of_le_parabolicDist (K := C * (X + M) * (1 / ρ) ^ α / ρ) hα
      fun z hz w hw ↦ ?_
    rw [div_mul_eq_mul_div, le_div_iff₀' hρ, mul_assoc _ _ (parabolicDist z w ^ α),
      ← Real.mul_rpow (by positivity) (parabolicDist_nonneg z w), one_div_mul_eq_div]
    exact hb2 z hz w hw
  have hDu : Du =ᵐ[volume.restrict (O : Set (ℝ × 𝔼 d))] spaceFDeriv c := by
    refine hu.ae_eq_spaceFDeriv huc (fun t ht ↦ ?_) (((hlc.mono hOS).congr fun y hy ↦
      hfd y (hOS hy)).aestronglyMeasurable O.isOpen.measurableSet)
    have ht' : ∀ x ∈ ball z₀.2 R, (t, x) ∈ S := fun x hx ↦ ⟨Ioo_subset_Ioc_self ht, hx⟩
    exact (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) isOpen_ball).2
      ⟨fun x hx ↦ (hslice (t, x) (ht' x hx)).differentiableAt.differentiableWithinAt, by simp,
        contDiffOn_zero.2 ((hlc.comp (by fun_prop) ht').congr fun x hx ↦ hfd (t, x) (ht' x hx))⟩
  refine ⟨c, hres ▸ huc, hres ▸ hDu, fun y hy ↦ ⟨(hslice y hy).differentiableAt, ?_⟩,
    fun y hy w hw ↦ ?_⟩
  · exact hfd y hy ▸ hb1 y hy
  · rw [hfd y hy, hfd w hw]
    exact ⟨hb2 y hy w hw, hb3 y hy w hw⟩

/-- **Approximation at the points of the half cylinder.** Let `u` be a weak solution in `Q_R(z₀)`
with Hölder continuous `A` and `F`, and let `N` be the sum of its square mean and of the size of the
data. At every point of `Q_{R/2}(z₀)` an affine function of the space variable approximates `u` on
the cylinders with the radius `r ≤ σ R/2` with the error `C N (r/(σR/2))^{1+α}`. -/
private theorem exists_space_affine_approximation_half (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {q : ℝ≥0} (hq : 2 ≤ q) (hαq : α ≤ 1 - ((d : ℝ) + 2) / q) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) :
    ∃ σ C : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < C ∧
      ∀ (z₀ : ℝ × 𝔼 d) (R : ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b F : ℝ × (𝔼 d) → 𝔼 d)
      (f u : ℝ × (𝔼 d) → ℝ) (Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ) (KA KF B N : ℝ), 0 < R →
      IsWeakSolution (z₀.1 - R ^ 2) z₀.1 (openBall z₀.2 R) A b f F u Du →
      IsEllipticCoeff (timeCylinder (z₀.1 - R ^ 2) z₀.1 (openBall z₀.2 R)) lam Lam B A b →
      (∀ y ∈ cylinder z₀ R, ∀ w ∈ cylinder z₀ R, ‖A y - A w‖ ≤ KA * parabolicDist y w ^ α) →
      0 ≤ KA → KA * R ^ α ≤ κ → B * R ≤ κ → MemLp f q (volume.restrict (cylinder z₀ R)) →
      (∀ y ∈ cylinder z₀ R, ∀ w ∈ cylinder z₀ R, ‖F y - F w‖ ≤ KF * parabolicDist y w ^ α) →
      0 ≤ KF → √(⨍ y in cylinder z₀ R, u y ^ 2) + parabolicHolderDataNorm α KF f q z₀ R = N →
      ∀ z ∈ cylinder z₀ (R / 2), cylinder z (σ * (R / 2)) ⊆ cylinder z₀ R ∧
        eLpNorm u 2 ((parabolic d).avgMeasure z (σ * (R / 2))) ≤ ENNReal.ofReal (C * N) ∧
        ∃ (c : ℝ) (l : (𝔼 d) →L[ℝ] ℝ), ∀ r, 0 < r → r ≤ σ * (R / 2) →
          eLpNorm (fun y ↦ u y - (c + l (y.2 - z.2))) 2 ((parabolic d).avgMeasure z r) ≤
            ENNReal.ofReal (C * N * (r / (σ * (R / 2))) ^ (1 + α)) := by
  obtain ⟨σ, C₁, hσ, hσ1, hC₁, happ⟩ := exists_space_affine_approximation d hα hα1 hq hαq hlam Lam
    (abs_nonneg κ)
  set D : ℝ := (2 / σ) ^ (parabolic d).dim with hD
  have hD0 : 0 < D := by positivity
  refine ⟨σ, D + C₁ * (D + 1), hσ, hσ1, by positivity,
    fun z₀ R A b F f u Du KA KF B N hR hu hA hAh hKA0 hKA hBR hf hFh hKF0 hN z hz ↦ ?_⟩
  have hH0 := parabolicHolderDataNorm_nonneg (α := α) hKF0 f q z₀ hR.le
  have ha0 := Real.sqrt_nonneg (⨍ y in cylinder z₀ R, u y ^ 2)
  have hR2 : 0 < R / 2 := by positivity
  have h0 : z₀.1 - R ^ 2 ≤ z.1 - (R / 2) ^ 2 := by nlinarith [hz.1.1]
  have h2 : ball z.2 (R / 2) ⊆ ball z₀.2 R := ball_subset_ball' (by linarith [mem_ball.1 hz.2])
  have hsub : cylinder z (R / 2) ⊆ cylinder z₀ R := prod_mono (Ioc_subset_Ioc h0 hz.1.2) h2
  have hρR2 : σ * (R / 2) ≤ R / 2 := mul_le_of_le_one_left hR2.le hσ1
  have hsubρ := (cylinder_subset_cylinder z (by positivity) hρR2).trans hsub
  have hu2 : MemLp u 2 (volume.restrict (cylinder z₀ R)) := by
    rw [restrict_cylinder]
    exact hu.1.memLp
  have hX : eLpNorm u 2 ((parabolic d).avgMeasure z (σ * (R / 2))) ≤
      ENNReal.ofReal (D * √(⨍ y in cylinder z₀ R, u y ^ 2)) := by
    have h1 := CylinderGeometry.eLpNorm_two_avgMeasure_le_sqrt (G := parabolic d)
      (by positivity : 0 < σ * (R / 2)) (by linarith) hsubρ hu2
    rwa [show R / (σ * (R / 2)) = 2 / σ by field_simp] at h1
  obtain ⟨c, l, hcl⟩ := happ z (R / 2) A b F f u Du KA KF B _ hR2 (hu.mono h0 hz.1.2 h2)
    (hA.mono (timeCylinder_mono h0 hz.1.2 h2)) (fun y hy w hw ↦ hAh y (hsub hy) w (hsub hw)) hKA0
    (le_trans (by gcongr; linarith) (hKA.trans (le_abs_self κ)))
    ((mul_le_mul_of_nonneg_left (by linarith) hA.bound_nonneg).trans (hBR.trans (le_abs_self κ)))
    (hf.mono_measure (Measure.restrict_mono hsub le_rfl))
    (fun y hy w hw ↦ hFh y (hsub hy) w (hsub hw)) hKF0 (by positivity) hX
  have h3 := parabolicHolderDataNorm_mono hα.le hKF0 (by linarith) hR2.le (by linarith) hsub hf
  subst hN
  refine ⟨hsubρ, hX.trans (ENNReal.ofReal_le_ofReal ?_), c, l, fun r hr hrρ ↦
    (hcl r hr hrρ).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity)))⟩
  · refine mul_le_mul ?_ (le_add_of_nonneg_right hH0) ha0 (by positivity)
    exact le_add_of_nonneg_right (by positivity)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD0.le) (by positivity))
    rw [mul_assoc C₁]
    gcongr
    linarith [mul_nonneg hD0.le hH0]

/-- **Interior `C^{1+α,(1+α)/2}` estimate.** Let `u` be a weak solution of
`∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F` in `Q_R(z₀)`, where `A` is elliptic, `A` and `F` are Hölder
continuous for the parabolic distance `δ` with the exponent `α ∈ (0, 1)`, `b` is bounded, and
`f ∈ L^q` with `α ≤ 1 − (d+2)/q`. Then `u` has a representative `v` in `Q_{R/2}(z₀)` which is
differentiable in space, and `Du = ∇v`. With
`N = (⨍_{Q_R} u²)^{1/2} + [F]_α R^{1+α} + R^{2−(d+2)/q} ‖f‖_{L^q}`, the bounds `R |∇v| ≤ C N`,
`R |∇v(y) − ∇v(w)| ≤ C N (δ(y,w)/R)^α` and
`|v(w) − v(y) − ∇v(y)(w − y)| ≤ C N (δ(y,w)/R)^{1+α}` hold in `Q_{R/2}(z₀)`. The last one contains
the Hölder continuity in time with the exponent `(1+α)/2`. -/
theorem exists_firstOrder_estimate_of_isWeakSolution (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {q : ℝ≥0} (hq : 2 ≤ q) (hαq : α ≤ 1 - ((d : ℝ) + 2) / q) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z₀ : ℝ × 𝔼 d) (R : ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (b F : ℝ × (𝔼 d) → 𝔼 d) (f u : ℝ × (𝔼 d) → ℝ) (Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ)
      (KA KF B : ℝ), 0 < R →
      IsWeakSolution (z₀.1 - R ^ 2) z₀.1 (openBall z₀.2 R) A b f F u Du →
      IsEllipticCoeff (timeCylinder (z₀.1 - R ^ 2) z₀.1 (openBall z₀.2 R)) lam Lam B A b →
      (∀ y ∈ cylinder z₀ R, ∀ w ∈ cylinder z₀ R, ‖A y - A w‖ ≤ KA * parabolicDist y w ^ α) →
      0 ≤ KA → KA * R ^ α ≤ κ → B * R ≤ κ → MemLp f q (volume.restrict (cylinder z₀ R)) →
      (∀ y ∈ cylinder z₀ R, ∀ w ∈ cylinder z₀ R, ‖F y - F w‖ ≤ KF * parabolicDist y w ^ α) →
      0 ≤ KF → ∃ v : ℝ × (𝔼 d) → ℝ, u =ᵐ[volume.restrict (cylinder z₀ (R / 2))] v ∧
        Du =ᵐ[volume.restrict (cylinder z₀ (R / 2))] spaceFDeriv v ∧
        (∀ y ∈ cylinder z₀ (R / 2), DifferentiableAt ℝ (fun x ↦ v (y.1, x)) y.2 ∧
          R * ‖spaceFDeriv v y‖ ≤ C * (√(⨍ y in cylinder z₀ R, u y ^ 2) +
            parabolicHolderDataNorm α KF f q z₀ R)) ∧
        ∀ y ∈ cylinder z₀ (R / 2), ∀ w ∈ cylinder z₀ (R / 2),
          R * ‖spaceFDeriv v y - spaceFDeriv v w‖ ≤ C * (√(⨍ y in cylinder z₀ R, u y ^ 2) +
            parabolicHolderDataNorm α KF f q z₀ R) * (parabolicDist y w / R) ^ α ∧
          |v w - v y - spaceFDeriv v y (w.2 - y.2)| ≤ C * (√(⨍ y in cylinder z₀ R, u y ^ 2) +
            parabolicHolderDataNorm α KF f q z₀ R) * (parabolicDist y w / R) ^ (1 + α) := by
  obtain ⟨σ, C₁, hσ, hσ1, hC₁, happ⟩ :=
    exists_space_affine_approximation_half d hα hα1 hq hαq hlam Lam κ
  obtain ⟨C₂, hC₂, hrep⟩ := exists_representative_of_space_affine_approx d one_le_two hα
  set T := 2 / σ with hT
  have hT1 : 1 ≤ T := (one_le_div hσ).2 (by linarith)
  have hT0 : 0 < T := by positivity
  refine ⟨T ^ (1 + α) * (C₂ * (C₁ + C₁)), by positivity,
    fun z₀ R A b F f u Du KA KF B hR hu hA hAh hKA0 hKA hBR hf hFh hKF0 ↦ ?_⟩
  have hloc := happ z₀ R A b F f u Du KA KF B _ hR hu hA hAh hKA0 hKA hBR hf hFh hKF0 rfl
  have hH0 := parabolicHolderDataNorm_nonneg (α := α) hKF0 f q z₀ hR.le
  set N := √(⨍ y in cylinder z₀ R, u y ^ 2) + parabolicHolderDataNorm α KF f q z₀ R
  have hN0 : 0 ≤ N := by positivity
  set ρ := σ * (R / 2) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hRρ : R = T * ρ := by
    rw [hρ, hT]
    field_simp
  have hu2 := hu.1.memLp.aestronglyMeasurable
  rw [← restrict_cylinder] at hu2
  obtain ⟨v, huv, hDu, hv1, hv2⟩ := hrep z₀ (R / 2) ρ _ _ u Du hρ0 (by positivity) (by positivity)
    (hu.1.mono (by gcongr; linarith) le_rfl (ball_subset_ball (by linarith) :
      openBall z₀.2 (R / 2) ≤ openBall z₀.2 R))
    (fun z hz ↦ hu2.mono_measure (Measure.restrict_mono (hloc z hz).1 le_rfl))
    (fun z hz ↦ (hloc z hz).2.2) fun z hz ↦ (hloc z hz).2.1
  -- from the scale `ρ` to the scale `R`
  have hTα : T ≤ T ^ (1 + α) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hT1 (by linarith : (1 : ℝ) ≤ 1 + α)
  have hdist : ∀ (y w : ℝ × 𝔼 d) (β : ℝ), (parabolicDist y w / ρ) ^ β =
      T ^ β * (parabolicDist y w / R) ^ β := fun y w β ↦ by
    rw [hRρ, ← div_rpow_eq_mul_div_mul_rpow (by positivity) (by positivity)
      (parabolicDist_nonneg y w)]
  refine ⟨v, huv, hDu, fun y hy ↦ ⟨(hv1 y hy).1, ?_⟩, fun y hy w hw ↦ ?_⟩
  · calc R * ‖spaceFDeriv v y‖ = T * (ρ * ‖spaceFDeriv v y‖) := by rw [← mul_assoc, ← hRρ]
      _ ≤ T ^ (1 + α) * (C₂ * (C₁ * N + C₁ * N)) :=
          mul_le_mul hTα (hv1 y hy).2 (by positivity) (by positivity)
      _ = _ := by ring
  · obtain ⟨h2, h3⟩ := hv2 y hy w hw
    rw [hdist] at h2 h3
    refine ⟨?_, h3.trans_eq (by ring)⟩
    calc R * ‖spaceFDeriv v y - spaceFDeriv v w‖ =
          T * (ρ * ‖spaceFDeriv v y - spaceFDeriv v w‖) := by rw [← mul_assoc, ← hRρ]
      _ ≤ T * (C₂ * (C₁ * N + C₁ * N) * (T ^ α * (parabolicDist y w / R) ^ α)) := by gcongr
      _ = _ := by
          rw [Real.rpow_add hT0, Real.rpow_one]
          ring

end EllipticRegularity.Parabolic
