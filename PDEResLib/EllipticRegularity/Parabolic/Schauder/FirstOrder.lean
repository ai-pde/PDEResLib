import PDEResLib.EllipticRegularity.Elliptic.Schauder.FirstOrder
import PDEResLib.EllipticRegularity.Parabolic.Schauder.AffineDecay
import PDEResLib.EllipticRegularity.Parabolic.Schauder.AffineRepresentative

/-!
# Interior `C^{1+α,(1+α)/2}` estimates in divergence form

Weak solutions of `∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F`, where `A` and `F` are Hölder continuous for the
parabolic distance with the exponent `α`, `b` is bounded and `f ∈ L^q`, `α ≤ 1 − (d+2)/q`, have in
the interior a spatial derivative which is Hölder continuous with the exponent `α`, and they are
Hölder continuous in time with the exponent `(1+α)/2`.

## Main results

* `exists_improvement_of_isWeakSolution`: the approximation of a weak solution by affine functions
  of the space variable improves from scale to scale.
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
  have hrr : z.1 - R ^ 2 ≤ z.1 - r ^ 2 := by gcongr
  have hΩ : openBall z.2 r ≤ openBall z.2 R := ball_subset_ball hrR
  have hA' := hA.mono (timeCylinder_mono hrr (le_refl z.1) hΩ)
  have hu' := hu.mono hrr le_rfl hΩ
  have hms := Measure.restrict_mono hsub (le_refl (volume : Measure (ℝ × 𝔼 d)))
  have hzR : z ∈ cylinder z R := mem_cylinder_self z (hr.trans_le hrR)
  have hrα0 : 0 ≤ r ^ α := by positivity
  have hFz : ∀ y ∈ cylinder z r, ‖F y - F z‖ ≤ KF * r ^ α := fun y hy ↦
    (hFh y (hsub hy) z hzR).trans
      (mul_le_mul_of_nonneg_left (rpow_parabolicDist_le hr.le hα.le hy) hKF0)
  have hQm := measurableSet_cylinder z r
  have hfin : IsFiniteMeasure (volume.restrict (cylinder z r)) := by
    rw [restrict_cylinder]
    exact isFiniteMeasure_restrict.2 (volume_cylinder_ne_top _ _ _ _)
  have hf2 : MemLp f 2 (volume.restrict (cylinder z r)) :=
    (hf.mono_measure hms).mono_exponent (by exact_mod_cast hq)
  have hF2 : MemLp F 2 (volume.restrict (cylinder z r)) := by
    refine MemLp.of_bound (((continuousOn_of_le_parabolicDist hα hFh).mono
      hsub).aestronglyMeasurable hQm) (‖F z‖ + KF * r ^ α) ?_
    filter_upwards [ae_restrict_mem hQm] with y hy
    calc ‖F y‖ = ‖F z + (F y - F z)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact hFz y hy)
  set ξ := gradOf l with hξ
  have hξl : ‖ξ‖ = ‖l‖ := norm_gradOf l
  have hres := restrict_cylinder z r
  -- the equation of `u - ℓ`
  have hw := hu'.sub_spaceAffine hA' (hres ▸ hf2) (hres ▸ hF2) c l (F z - A z ξ)
  set Φ := KF * r ^ α + KA * r ^ α * ‖l‖ with hΦ
  have hΦ0 : 0 ≤ Φ := by positivity
  have hAm := hA'.aestronglyMeasurable
  have hbm := hA'.aestronglyMeasurable_drift
  have hbB := hA'.drift_le
  rw [← hres] at hAm hbm hbB
  have hFb : ∀ᵐ y ∂volume.restrict (cylinder z r), ‖F y - A y ξ - (F z - A z ξ)‖ ≤ Φ := by
    filter_upwards [ae_restrict_mem hQm] with y hy
    have h1 : F y - A y ξ - (F z - A z ξ) = F y - F z - (A y - A z) ξ := by
      rw [sub_apply]
      abel
    rw [h1, hΦ, ← hξl]
    exact (norm_sub_le _ _).trans (add_le_add (hFz y hy) ((A y - A z).le_of_opNorm_le (hAz y hy) _))
  have hFm : AEStronglyMeasurable (fun y ↦ F y - A y ξ - (F z - A z ξ))
      (volume.restrict (cylinder z r)) :=
    (hF2.aestronglyMeasurable.sub (hAm.apply_continuousLinearMap ξ)).sub aestronglyMeasurable_const
  have hlb : ∀ᵐ y ∂volume.restrict (cylinder z r), ‖l (b y)‖ ≤ ‖l‖ * B := by
    filter_upwards [hbB] with y hy
    exact l.le_opNorm_of_le hy
  have hlbm : AEStronglyMeasurable (fun y ↦ l (b y)) (volume.restrict (cylinder z r)) :=
    l.continuous.comp_aestronglyMeasurable hbm
  have hlb2 : MemLp (fun y ↦ l (b y)) 2 (volume.restrict (cylinder z r)) := .of_bound hlbm _ hlb
  set e : ℝ := 1 - ((d : ℝ) + 2) / q with he
  set v := volume.real (ball (0 : 𝔼 d) 1) ^ (-(1 / (q : ℝ))) with hv
  have hv0 : 0 ≤ v := by positivity
  set nf := (eLpNorm f q (volume.restrict (cylinder z R))).toReal with hnf
  have hnf0 : 0 ≤ nf := ENNReal.toReal_nonneg
  set δ := Φ + (r ^ e * (v * nf) + r * 1 * (‖l‖ * B)) with hδ
  have hprob := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := parabolic d) z hr
  have hdata : eLpNorm (fun y ↦ F y - A y ξ - (F z - A z ξ)) 2 ((parabolic d).avgMeasure z r) +
      ENNReal.ofReal r * eLpNorm (fun y ↦ f y - l (b y)) 2 ((parabolic d).avgMeasure z r) ≤
        ENNReal.ofReal δ := by
    have hsplit : ENNReal.ofReal δ = ENNReal.ofReal Φ +
        (ENNReal.ofReal (r ^ e * (v * nf)) + ENNReal.ofReal (r * 1 * (‖l‖ * B))) := by
      rw [hδ, ENNReal.ofReal_add hΦ0 (by positivity),
        ENNReal.ofReal_add (p := r ^ e * (v * nf)) (by positivity) (by positivity)]
    rw [hsplit]
    refine add_le_add ?_ ?_
    · have h1 : AEStronglyMeasurable (fun y ↦ F y - A y ξ - (F z - A z ξ))
          ((parabolic d).avgMeasure z r) := hFm.smul_measure _
      simpa using eLpNorm_le_of_ae_bound (p := 2) h1
        ((CylinderGeometry.ae_avgMeasure_iff (G := parabolic d) z hr).2 hFb)
    · have h1 : ENNReal.ofReal r * eLpNorm f 2 ((parabolic d).avgMeasure z r) ≤
          ENNReal.ofReal (r ^ e * (v * nf)) := by
        refine (ofReal_mul_eLpNorm_avgMeasure_le hq f z hr).trans ?_
        rw [← mul_assoc, ENNReal.ofReal_mul (p := r ^ e * v) (by positivity), hnf,
          ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
        exact mul_le_mul_right (eLpNorm_mono_measure f hms) _
      have h2 : eLpNorm (fun y ↦ l (b y)) 2 ((parabolic d).avgMeasure z r) ≤
          ENNReal.ofReal (‖l‖ * B) := by
        have h3 : AEStronglyMeasurable (fun y ↦ l (b y)) ((parabolic d).avgMeasure z r) :=
          hlbm.smul_measure _
        simpa using eLpNorm_le_of_ae_bound (p := 2) h3
          ((CylinderGeometry.ae_avgMeasure_iff (G := parabolic d) z hr).2 hlb)
      refine (mul_le_mul_right (eLpNorm_sub_le one_le_two) _).trans ?_
      rw [mul_add]
      refine add_le_add h1 ((mul_le_mul_right h2 _).trans_eq ?_)
      rw [mul_one, ENNReal.ofReal_mul hr.le]
  exact ⟨_, _, _, hw, hf2.sub hlb2, .of_bound hFm _ hFb, hdata⟩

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
  -- the factor `θ`
  obtain ⟨θ, hθ, hθθ₁, hCθ⟩ := exists_mul_sq_le hα1 hC hθ₁
  have hθ1 : θ < 1 := hθθ₁.trans_lt hθ₁1
  set t := θ ^ (1 + α) with ht
  have ht0 : 0 < t := by positivity
  set D := (1 / θ) ^ ((d : ℕ) + 2) with hD
  have hD0 : 0 < D := by positivity
  set v := volume.real (ball (0 : 𝔼 d) 1) ^ (-(1 / (q : ℝ))) with hv
  have hv0 : 0 ≤ v := by positivity
  refine ⟨θ, C * D * (1 + v), hθ, hθ1, by positivity, fun ε hε ↦ ?_⟩
  -- the factor `σ`
  set G := C * D * (2 * κ) with hG
  have hG0 : 0 ≤ G := by positivity
  set m := min 1 (min (t / 4 / (G + 1)) (ε / (G + 1))) with hm
  have hm0 : 0 < m := by positivity
  have hm1 : G * m ≤ t / 4 := by
    have h1 : m ≤ t / 4 / (G + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hm2 : G * m ≤ ε := by
    have h1 : m ≤ ε / (G + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set σ := m ^ (1 / α) with hσd
  have hσ : 0 < σ := by positivity
  have hσα : σ ^ α = m := by
    rw [hσd, ← Real.rpow_mul hm0.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  have hσ1 : σ ≤ 1 := Real.rpow_le_one hm0.le (min_le_left _ _) (by positivity)
  refine ⟨σ, hσ, hσ1, fun z R A b F f u Du KA KF B hR hu hA hAh hKA0 hKA hBR hf hFh hKF0
    r Y c l hr hrσ hY hY' ↦ ?_⟩
  have hB0 := hA.bound_nonneg
  set s := r / R with hs
  have hs0 : 0 < s := by positivity
  have hrs : r = s * R := by
    rw [hs]
    field_simp
  have hsσ : s ≤ σ := (div_le_iff₀ hR).2 hrσ
  have hs1 : s ≤ 1 := hsσ.trans hσ1
  have hrR : r ≤ R := hrs.trans_le (mul_le_of_le_one_left hR.le hs1)
  have hsα : s ^ α ≤ m := by
    rw [← hσα]
    exact Real.rpow_le_rpow hs0.le hsσ hα.le
  have hsm1 : m ≤ 1 := min_le_left _ _
  have hss : s ≤ s ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hs0 hs1 hα1.le
  have hrα : r ^ α = s ^ α * R ^ α := by rw [hrs, Real.mul_rpow hs0.le hR.le]
  have hsub : cylinder z r ⊆ cylinder z R := cylinder_subset_cylinder z hr.le hrR
  have hrr : z.1 - R ^ 2 ≤ z.1 - r ^ 2 := by gcongr
  have hΩ : openBall z.2 r ≤ openBall z.2 R := ball_subset_ball hrR
  have hA' := hA.mono (timeCylinder_mono hrr (le_refl z.1) hΩ)
  have hzR : z ∈ cylinder z R := mem_cylinder_self z hR
  obtain ⟨hlow, hup⟩ := hA.of_continuousOn_cylinder (continuousOn_of_le_parabolicDist hα hAh) hzR
  have hAz : ∀ y ∈ cylinder z r, ‖A y - A z‖ ≤ KA * r ^ α := fun y hy ↦
    (hAh y (hsub hy) z hzR).trans
      (mul_le_mul_of_nonneg_left (rpow_parabolicDist_le hr.le hα.le hy) hKA0)
  obtain ⟨f', F', Dw, hw, hf', hF', hdata⟩ :=
    exists_data_sub_spaceAffine hα hq hr hrR hu hA hAz hKA0 hf hFh hKF0 c l
  set e : ℝ := 1 - ((d : ℝ) + 2) / q with he
  set nf := (eLpNorm f q (volume.restrict (cylinder z R))).toReal with hnf
  have hnf0 : 0 ≤ nf := ENNReal.toReal_nonneg
  have hrα0 : 0 ≤ r ^ α := by positivity
  set δ := KF * r ^ α + KA * r ^ α * ‖l‖ + (r ^ e * (v * nf) + r * 1 * (‖l‖ * B)) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hsα0 : 0 ≤ s ^ α := by positivity
  have o1 : KA * r ^ α ≤ κ * s ^ α := by
    calc KA * r ^ α = KA * R ^ α * s ^ α := by rw [hrα]; ring
      _ ≤ _ := by gcongr
  have o2 : B * r ≤ κ * s ^ α := by
    calc B * r = B * R * s := by rw [hrs]; ring
      _ ≤ _ := by gcongr
  have o3 : KA * r ^ α + B * r ≤ 2 * κ * m := by
    calc KA * r ^ α + B * r ≤ 2 * κ * s ^ α := by linarith
      _ ≤ _ := by gcongr
  obtain ⟨c', l', hcl⟩ := hdec z r A (A z) b F' f' _ Dw B (KA * r ^ α) Y δ hr hw hA' hlow hup
    (by filter_upwards [ae_restrict_mem (measurableSet_cylinder z r)] with y hy using hAz y hy)
    (by positivity) (o3.trans (mul_le_of_le_one_right (by positivity) hsm1))
    hf' hF' hY hδ0 hY' hdata
  refine ⟨c + c', l + l', ?_⟩
  have h1 : (fun y : ℝ × 𝔼 d ↦ u y - (c + c' + (l + l') (y.2 - z.2))) =
      fun y ↦ u y - (c + l (y.2 - z.2)) - (c' + l' (y.2 - z.2)) := by
    ext y
    rw [add_apply]
    ring
  rw [h1]
  refine (hcl θ hθ hθθ₁).trans (ENNReal.ofReal_le_ofReal ?_)
  -- the arithmetic
  set H := parabolicHolderDataNorm α KF f q z R with hH
  have hH0 : 0 ≤ H := parabolicHolderDataNorm_nonneg hKF0 f q z hR.le
  set P := (r / (σ * R)) ^ (1 + α) with hP
  have hP0 : 0 ≤ P := by positivity
  have hsP : s ^ (1 + α) = P * (σ * m) := by
    have h2 : s = r / (σ * R) * σ := by
      rw [hs]
      field_simp
    rw [h2, Real.mul_rpow (by positivity) hσ.le, Real.rpow_add hσ, Real.rpow_one, hσα]
  have hrδ : r * δ ≤ s ^ (1 + α) * ((1 + v) * H + 2 * κ * (R * ‖l‖)) := by
    refine (mul_data_le (KF := KF) hαq hs0 hs1 hR hrs zero_le_one (by positivity : 0 ≤ v * nf)
      (norm_nonneg l) o1 o2).trans ?_
    have h2 : 2 - ((d : ℝ) + 2) / q = 1 + e := by rw [he]; ring
    have h3 : KF * R ^ (1 + α) + R ^ (1 + e) * (v * nf) ≤ (1 + v) * H := by
      rw [hH, parabolicHolderDataNorm, h2, ← hnf]
      have h4 : 0 ≤ KF * R ^ (1 + α) := by positivity
      have h5 : 0 ≤ R ^ (1 + e) * nf := by positivity
      nlinarith [mul_nonneg hv0 h4]
    gcongr
    linarith
  have b1 : C * D * ((KA * r ^ α + B * r) * Y) ≤ t / 4 * Y := by
    calc C * D * ((KA * r ^ α + B * r) * Y) ≤ C * D * (2 * κ * m * Y) := by gcongr
      _ = G * m * Y := by rw [hG]; ring
      _ ≤ _ := by gcongr
  have b2 : C * D * (r * δ) ≤ P * (ε * (σ * R * ‖l‖) + C * D * (1 + v) * H) := by
    have h2 : σ * m ≤ 1 := (mul_le_mul hσ1 hsm1 hm0.le zero_le_one).trans_eq (one_mul 1)
    calc C * D * (r * δ) ≤ C * D * (P * (σ * m) * ((1 + v) * H + 2 * κ * (R * ‖l‖))) := by
          rw [← hsP]
          gcongr
      _ = P * (G * m * (σ * R * ‖l‖) + C * D * (1 + v) * H * (σ * m)) := by rw [hG]; ring
      _ ≤ P * (ε * (σ * R * ‖l‖) + C * D * (1 + v) * H * 1) := by gcongr
      _ = _ := by rw [mul_one]
  calc C * (θ ^ 2 * Y + (1 / θ) ^ ((d : ℕ) + 2) * ((KA * r ^ α + B * r) * Y + r * δ)) =
        C * θ ^ 2 * Y + C * D * ((KA * r ^ α + B * r) * Y) + C * D * (r * δ) := by rw [hD]; ring
    _ ≤ t / 4 * Y + t / 4 * Y + P * (ε * (σ * R * ‖l‖) + C * D * (1 + v) * H) := by gcongr
    _ = _ := by ring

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
  have hβ : (1 : ℝ) < 1 + α := by linarith
  obtain ⟨ε₀, C₂, hε₀, hC₂, hiter⟩ := exists_approximation_of_improvement_of_slope
    (parabolic (d : ℕ)) one_le_two hβ hθ hθ1 hK
  obtain ⟨σ, hσ, hσ1, himp⟩ := himp ε₀ hε₀
  obtain ⟨C₃, hC₃, hcamp⟩ := (parabolicAffineSpace (d : ℕ) one_le_two).existsUnique_approximation
    one_le_two (by positivity : (0 : ℝ) ≤ 1 + α) hβ
  refine ⟨σ, C₃ * (C₂ * (1 + C₁)), hσ, hσ1, by positivity,
    fun z R A b F f u Du KA KF B X hR hu hA hAh hKA0 hKA hBR hf hFh hKF0 hX hXu ↦ ?_⟩
  set H := parabolicHolderDataNorm α KF f q z R with hH
  have hH0 : 0 ≤ H := parabolicHolderDataNorm_nonneg hKF0 f q z hR.le
  set ρ := σ * R with hρ
  have hρ0 : 0 < ρ := by positivity
  set P : Set (ℝ × (𝔼 d) → ℝ) :=
    {p | ∃ (c : ℝ) (l : (𝔼 d) →L[ℝ] ℝ), p = fun y ↦ c + l (y.2 - z.2)} with hP
  have hslope : ∀ p ∈ P, ∀ p' ∈ P, ∀ r D, 0 < r → 0 ≤ D →
      eLpNorm (p' - p) 2 ((parabolic d).avgMeasure z r) ≤ ENNReal.ofReal D →
        r * ‖spaceFDeriv p' z‖ ≤ r * ‖spaceFDeriv p z‖ + K * D := by
    rintro _ ⟨c, l, rfl⟩ _ ⟨c', l', rfl⟩ r D hr hD h
    rw [spaceFDeriv_spaceAffine, spaceFDeriv_spaceAffine]
    have h1 := hcoef z r (c' - c) (l' - l) hr
    have h2 : (fun y : ℝ × 𝔼 d ↦ c' - c + (l' - l) (y.2 - z.2)) =
        (fun y ↦ c' + l' (y.2 - z.2)) - fun y ↦ c + l (y.2 - z.2) := by
      ext y
      simp only [Pi.sub_apply, sub_apply]
      ring
    rw [h2] at h1
    have h3 := h1.trans (mul_le_mul_right h _)
    rw [← ENNReal.ofReal_mul hK.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    calc r * ‖l'‖ ≤ r * (‖l‖ + ‖l' - l‖) := by
          gcongr
          exact norm_le_norm_add_norm_sub' l' l
      _ ≤ _ := by
          rw [mul_add]
          exact add_le_add le_rfl ((le_max_right _ _).trans h3)
  have happ := hiter P (fun p ↦ ‖spaceFDeriv p z‖) z ε₀ (C₁ * H) ρ X u
    (fun y ↦ 0 + (0 : (𝔼 d) →L[ℝ] ℝ) (y.2 - z.2)) hε₀.le le_rfl (by positivity) hρ0 hX
    ⟨0, 0, rfl⟩ (by rw [spaceFDeriv_spaceAffine]; exact norm_zero) hslope
    (by
      have h1 : (u - fun y : ℝ × 𝔼 d ↦ 0 + (0 : (𝔼 d) →L[ℝ] ℝ) (y.2 - z.2)) = u := by
        ext y
        simp
      rwa [h1])
    (by
      rintro r Y _ hr hrρ hY ⟨c, l, rfl⟩ hY'
      obtain ⟨c', l', h1⟩ := himp z R A b F f u Du KA KF B hR hu hA hAh hKA0 hKA hBR hf hFh hKF0
        r Y c l hr hrρ hY hY'
      refine ⟨_, ⟨c', l', rfl⟩, ?_⟩
      rw [spaceFDeriv_spaceAffine]
      exact h1)
  obtain ⟨p, ⟨hp, hpu⟩, -⟩ := hcamp z ρ (C₂ * (X + C₁ * H)) u hρ0 (by positivity)
    fun r hr hrρ ↦ by
      obtain ⟨p, ⟨c, l, rfl⟩, h1⟩ := happ r hr hrρ
      exact ⟨_, (mem_parabolicAffineSpace z).2 ⟨c, l, rfl⟩, h1⟩
  obtain ⟨c, l, rfl⟩ := (mem_parabolicAffineSpace z).1 hp
  refine ⟨c, l, fun r hr hrρ ↦ (hpu r hr hrρ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc C₃ * (C₂ * (X + C₁ * H)) ≤ C₃ * (C₂ * (X + C₁ * H + (C₁ * X + H))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (by positivity)) hC₂.le) hC₃.le
    _ = _ := by ring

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
  have hc : (volume (cylinder z R))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2
    (CylinderGeometry.measure_cyl_ne_zero (G := parabolic d) z hR)
  have h1 : MemLp u 2 ((parabolic d).avgMeasure z R) := hu.smul_measure hc
  rw [← ENNReal.ofReal_toReal h1.eLpNorm_ne_top,
    L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq h1, setAverage_eq]
  change ENNReal.ofReal √(∫ x, ‖u x‖ ^ 2 ∂((volume (cylinder z R))⁻¹ • volume.restrict _)) = _
  rw [integral_smul_measure, ENNReal.toReal_inv]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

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
  obtain ⟨σ, C₁, hσ, hσ1, hC₁, happ⟩ := exists_space_affine_approximation d hα hα1 hq hαq hlam Lam
    (abs_nonneg κ)
  obtain ⟨C₂, hC₂, hbds⟩ := exists_firstOrder_bounds_of_space_affine_approx (d : ℕ) one_le_two hα
  set T := 2 / σ with hT
  have hT1 : 1 ≤ T := by
    rw [hT, one_le_div hσ]
    linarith
  set D : ℝ := T ^ ((d : ℕ) + 2) with hD
  have hD0 : 0 < D := by positivity
  set C₃ := C₂ * (D + C₁ * (D + 1)) with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨C₃ * T ^ (1 + α), by positivity,
    fun z₀ R A b F f u Du KA KF B hR hu hA hAh hKA0 hKA hBR hf hFh hKF0 ↦ ?_⟩
  set a := √(⨍ y in cylinder z₀ R, u y ^ 2) with ha
  set H := parabolicHolderDataNorm α KF f q z₀ R with hH
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hH0 : 0 ≤ H := parabolicHolderDataNorm_nonneg hKF0 f q z₀ hR.le
  set N := a + H with hN
  have hN0 : 0 ≤ N := by positivity
  set S := cylinder z₀ (R / 2) with hS
  have hR2 : 0 < R / 2 := by positivity
  have hSR : S ⊆ cylinder z₀ R := cylinder_subset_cylinder z₀ hR2.le (by linarith)
  set ρ := σ * (R / 2) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR2 : ρ ≤ R / 2 := mul_le_of_le_one_left hR2.le hσ1
  have hRρ : R = T * ρ := by
    rw [hρ, hT]
    field_simp
  have hgeo : ∀ z ∈ S, z₀.1 - R ^ 2 ≤ z.1 - (R / 2) ^ 2 ∧ z.1 ≤ z₀.1 ∧
      ball z.2 (R / 2) ⊆ ball z₀.2 R := fun z hz ↦
    ⟨by nlinarith [hz.1.1], hz.1.2, ball_subset_ball' (by linarith [mem_ball.1 hz.2])⟩
  have hsub : ∀ z ∈ S, cylinder z (R / 2) ⊆ cylinder z₀ R := fun z hz ↦
    prod_mono (Ioc_subset_Ioc (hgeo z hz).1 (hgeo z hz).2.1) (hgeo z hz).2.2
  -- the average of `u`
  have hu2 : MemLp u 2 (volume.restrict (cylinder z₀ R)) := by
    rw [restrict_cylinder]
    exact hu.1.memLp
  have havg : eLpNorm u 2 ((parabolic d).avgMeasure z₀ R) = ENNReal.ofReal a :=
    eLpNorm_two_avgMeasure_eq_sqrt hu2 hR
  have hXz : ∀ z ∈ S, eLpNorm u 2 ((parabolic d).avgMeasure z ρ) ≤ ENNReal.ofReal (D * a) :=
    fun z hz ↦ by
      have h1 := CylinderGeometry.eLpNorm_avgMeasure_le_of_subset (G := parabolic d) one_le_two hρ0
        (hρR2.trans (by linarith)) ((cylinder_subset_cylinder z hρ0.le hρR2).trans (hsub z hz)) u
      refine h1.trans ?_
      rw [havg, ENNReal.ofReal_mul hD0.le]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _
      have h2 : (parabolic d).dim = (((d : ℕ) + 2 : ℕ) : ℝ) := by
        change ((d : ℕ) : ℝ) + 2 = _
        push_cast
        rfl
      rw [h2, Real.rpow_natCast, hD]
      congr 1
      rw [div_eq_iff hρ0.ne', ← hRρ]
  -- the size of the data on the smaller cylinders
  have hHz : ∀ z ∈ S, parabolicHolderDataNorm α KF f q z (R / 2) ≤ H := fun z hz ↦ by
    have h1 : (eLpNorm f q (volume.restrict (cylinder z (R / 2)))).toReal ≤
        (eLpNorm f q (volume.restrict (cylinder z₀ R))).toReal :=
      ENNReal.toReal_mono hf.eLpNorm_ne_top
        (eLpNorm_mono_measure f (Measure.restrict_mono (hsub z hz) le_rfl))
    rw [hH, parabolicHolderDataNorm, parabolicHolderDataNorm]
    gcongr
    · linarith
    · linarith
    · linarith
  -- approximation by affine functions at every point
  have hloc : ∀ z ∈ S, ∃ (c : ℝ) (l : (𝔼 d) →L[ℝ] ℝ), ∀ r, 0 < r → r ≤ ρ →
      eLpNorm (fun y ↦ u y - (c + l (y.2 - z.2))) 2 ((parabolic d).avgMeasure z r) ≤
        ENNReal.ofReal (C₁ * (D + 1) * N * (r / ρ) ^ (1 + α)) := fun z hz ↦ by
    obtain ⟨h0, h1, h2⟩ := hgeo z hz
    have hRα : (R / 2) ^ α ≤ R ^ α := Real.rpow_le_rpow hR2.le (by linarith) hα.le
    obtain ⟨c, l, hcl⟩ := happ z (R / 2) A b F f u Du KA KF B (D * a) hR2 (hu.mono h0 h1 h2)
      (hA.mono (timeCylinder_mono h0 h1 h2))
      (fun y hy w hw ↦ hAh y (hsub z hz hy) w (hsub z hz hw)) hKA0
      ((mul_le_mul_of_nonneg_left hRα hKA0).trans (hKA.trans (le_abs_self κ)))
      ((mul_le_mul_of_nonneg_left (by linarith) hA.bound_nonneg).trans
        (hBR.trans (le_abs_self κ)))
      (hf.mono_measure (Measure.restrict_mono (hsub z hz) le_rfl))
      (fun y hy w hw ↦ hFh y (hsub z hz hy) w (hsub z hz hw)) hKF0 (by positivity) (hXz z hz)
    refine ⟨c, l, fun r hr hrρ ↦ (hcl r hr hrρ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [mul_assoc C₁]
    gcongr
    have h3 : 0 ≤ D * H + a := by positivity
    calc D * a + parabolicHolderDataNorm α KF f q z (R / 2) ≤ D * a + H + (D * H + a) := by
          linarith [hHz z hz]
      _ = _ := by rw [hN]; ring
  choose! c l hcl using hloc
  obtain ⟨hb1, hb2, hb3⟩ := hbds S ρ (C₁ * (D + 1) * N) (D * a) u c l hρ0 (by positivity)
    (by positivity) hcl hXz
  have hsum : C₂ * (D * a + C₁ * (D + 1) * N) ≤ C₃ * N := by
    have h5 : a ≤ N := by linarith
    calc C₂ * (D * a + C₁ * (D + 1) * N) ≤ C₂ * (D * N + C₁ * (D + 1) * N) := by gcongr
      _ = _ := by rw [hC₃]; ring
  -- the representative
  set O := timeCylinder (z₀.1 - (R / 2) ^ 2) z₀.1 (openBall z₀.2 (R / 2)) with hO
  have hOS : (O : Set (ℝ × 𝔼 d)) ⊆ S := prod_mono Ioo_subset_Ioc_self Subset.rfl
  have hres : volume.restrict S = volume.restrict (O : Set (ℝ × 𝔼 d)) := restrict_cylinder _ _
  have huc : u =ᵐ[volume.restrict (O : Set (ℝ × 𝔼 d))] c :=
    ae_eq_of_space_affine_approx one_le_two hα hρ0 (by positivity) O.isOpen hOS
      (fun z hz ↦ (hu2.mono_measure (Measure.restrict_mono ((cylinder_subset_cylinder z hρ0.le
        hρR2).trans (hsub z (hOS hz))) le_rfl)).aestronglyMeasurable)
      (hu2.mono_measure (Measure.restrict_mono (hOS.trans hSR) le_rfl)).aestronglyMeasurable hcl hb3
  have hslice : ∀ y ∈ S, HasFDerivAt (fun x ↦ c (y.1, x)) (l y) y.2 := fun y hy ↦ by
    refine hasFDerivAt_slice_of_compare hα hρ0 ?_ (hb3 y hy)
    filter_upwards [isOpen_ball.mem_nhds hy.2] with x hx using ⟨hy.1, hx⟩
  have hfd : ∀ y ∈ S, spaceFDeriv c y = l y := fun y hy ↦ (hslice y hy).fderiv
  have hlc : ContinuousOn l S := by
    refine continuousOn_of_le_parabolicDist (K := C₂ * (D * a + C₁ * (D + 1) * N) *
      (1 / ρ) ^ α / ρ) hα fun z hz w hw ↦ ?_
    have h1 := hb2 z hz w hw
    rw [div_eq_mul_one_div (parabolicDist z w), Real.mul_rpow (parabolicDist_nonneg z w)
      (by positivity)] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ0, mul_comm]
    linarith
  have hDu : Du =ᵐ[volume.restrict (O : Set (ℝ × 𝔼 d))] spaceFDeriv c := by
    refine (hu.1.mono (by gcongr; linarith) le_rfl (ball_subset_ball (by linarith) :
      openBall z₀.2 (R / 2) ≤ openBall z₀.2 R)).ae_eq_spaceFDeriv huc (fun t ht ↦ ?_) ?_
    · refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) isOpen_ball).2
        ⟨fun x hx ↦ (hslice (t, x) ⟨Ioo_subset_Ioc_self ht, hx⟩).differentiableAt
          |>.differentiableWithinAt, by simp, contDiffOn_zero.2 ?_⟩
      refine ContinuousOn.congr (f := fun x ↦ l (t, x)) (hlc.comp (by fun_prop) fun x hx ↦
        ⟨Ioo_subset_Ioc_self ht, hx⟩) fun x hx ↦ hfd (t, x) ⟨Ioo_subset_Ioc_self ht, hx⟩
    · exact ((hlc.mono hOS).congr fun y hy ↦ hfd y (hOS hy)).aestronglyMeasurable
        O.isOpen.measurableSet
  -- the constants
  have hT0 : 0 < T := by positivity
  have hTα : T ≤ T ^ (1 + α) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hT1 (by linarith : (1 : ℝ) ≤ 1 + α)
  have hdist : ∀ (y w : ℝ × 𝔼 d) (β : ℝ), (parabolicDist y w / ρ) ^ β =
      T ^ β * (parabolicDist y w / R) ^ β := fun y w β ↦ by
    have h1 := parabolicDist_nonneg y w
    rw [← Real.mul_rpow (by positivity) (by positivity), hRρ]
    congr 1
    field_simp
  refine ⟨c, hres ▸ huc, hres ▸ hDu, fun y hy ↦ ⟨(hslice y hy).differentiableAt, ?_⟩,
    fun y hy w hw ↦ ⟨?_, ?_⟩⟩
  · rw [hfd y hy]
    calc R * ‖l y‖ = T * (ρ * ‖l y‖) := by rw [← mul_assoc, ← hRρ]
      _ ≤ T ^ (1 + α) * (C₃ * N) :=
          mul_le_mul hTα ((hb1 y hy).trans hsum) (by positivity) (by positivity)
      _ = _ := by ring
  · rw [hfd y hy, hfd w hw]
    have h1 := parabolicDist_nonneg y w
    calc R * ‖l y - l w‖ = T * (ρ * ‖l y - l w‖) := by rw [← mul_assoc, ← hRρ]
      _ ≤ T * (C₃ * N * (T ^ α * (parabolicDist y w / R) ^ α)) := by
          rw [← hdist]
          exact mul_le_mul_of_nonneg_left ((hb2 y hy w hw).trans
            (mul_le_mul_of_nonneg_right hsum (by positivity))) hT0.le
      _ = _ := by
          rw [Real.rpow_add hT0, Real.rpow_one]
          ring
  · rw [hfd y hy]
    have h1 := parabolicDist_nonneg y w
    refine (hb3 y hy w hw).trans ((mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq ?_)
    rw [hdist]
    ring

end EllipticRegularity.Parabolic
