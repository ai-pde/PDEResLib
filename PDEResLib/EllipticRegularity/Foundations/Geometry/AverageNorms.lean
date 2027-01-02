import PDEResLib.EllipticRegularity.Foundations.Geometry.Affine
import PDEResLib.EllipticRegularity.Foundations.Geometry.AverageMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Average

/-!
# Averaged norms and norms on cylinders

Estimates for integrals over the cylinders of a cylinder geometry are turned into estimates for
averaged norms, and back. The averaged norms of an estimate for concentric cylinders differ from the
norms by powers of the quotient of the radii.

## Main results

* `CylinderGeometry.memLp_avgMeasure_iff`: the `L^p` classes are the same.
* `CylinderGeometry.eLpNorm_avgMeasure_le_of_restrict`: an estimate for the norms gives one for the
  averaged norms.
* `CylinderGeometry.exists_eLpNorm_le_of_lintegral_rpow_le`: from integrals of powers to averaged
  norms.
* `CylinderGeometry.exists_eLpNorm_le_of_lintegral_rpow_le_data`: the same with the data of an
  equation.
* `CylinderGeometry.eLpNorm_avgMeasure_le_of_two_step`: an `L^p` estimate with the `L²` norm of the
  same function on the right side, combined with an `L²` estimate.
* `exists_enorm_sq_le_average_add`: the bound of a function by its average and a small remainder.
* `setLAverage_le_mul_of_subset`, `setLAverage_ball_le_of_subset`: averages over comparable sets,
  one contained in the other.
* `sqrt_setAverage_sq_le`: the quadratic mean of a bounded function.
* `memLp_restrict_of_isCompact`: local integrability gives integrability on compact sets.
-/

open MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

/-- The square of an `L²` norm as an integral. -/
theorem eLpNorm_two_sq_eq_lintegral {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G]
    {ν : Measure X} {g : X → G} (hg : AEStronglyMeasurable g ν) :
    eLpNorm g 2 ν ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hg

/-- The quadratic mean of a function bounded by `N` on a set of finite measure is at most `N`. -/
theorem sqrt_setAverage_sq_le {X : Type*} [MeasurableSpace X] {ν : Measure X} {S : Set X}
    {u : X → ℝ} {N : ℝ} (hS : ν S < ⊤) (hN : 0 ≤ N) (h : ∀ x ∈ S, |u x| ≤ N) :
    √(⨍ y in S, u y ^ 2 ∂ν) ≤ N := by
  refine Real.sqrt_le_iff.2 ⟨hN, ?_⟩
  have h1 : ‖∫ y in S, u y ^ 2 ∂ν‖ ≤ N ^ 2 * ν.real S :=
    norm_setIntegral_le_of_norm_le_const hS fun x hx ↦ by
      rw [norm_pow, Real.norm_eq_abs]
      gcongr
      exact h x hx
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div]
  exact div_le_of_le_mul₀ measureReal_nonneg (by positivity) ((Real.le_norm_self _).trans h1)

/-- **Averages over comparable sets**: if `S ⊆ T` and `|T| ≤ K |S|`, then `⨍_S g ≤ K ⨍_T g`. -/
theorem setLAverage_le_mul_of_subset {α : Type*} [MeasurableSpace α] {μ : Measure α} {S T : Set α}
    (hST : S ⊆ T) (hT : μ T ≠ ⊤) {K : ℝ≥0∞} (hK : μ T ≤ K * μ S) (g : α → ℝ≥0∞) :
    ⨍⁻ y in S, g y ∂μ ≤ K * ⨍⁻ y in T, g y ∂μ := by
  rw [setLAverage_eq, setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ((lintegral_mono_set hST).trans ?_)
  rcases eq_or_ne (μ T) 0 with h0 | h0
  · simp [setLIntegral_measure_zero T g h0]
  · refine (ENNReal.div_mul_cancel h0 hT).symm.trans_le ((mul_le_mul' le_rfl hK).trans_eq ?_)
    ring

/-- Averages over balls, one contained in the other. -/
theorem setLAverage_ball_le_of_subset {d : ℕ} {x z : EuclideanSpace ℝ (Fin d)} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hsub : ball z r ⊆ ball x R) (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ⨍⁻ y in ball z r, g y ∂volume ≤
      ENNReal.ofReal ((R / r) ^ d) * ⨍⁻ y in ball x R, g y ∂volume := by
  refine setLAverage_le_mul_of_subset hsub measure_ball_lt_top.ne (le_of_eq ?_) g
  rw [volume_ball_eq x hR, volume_ball_eq z hr, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
    ← mul_pow, div_mul_cancel₀ _ hr.ne']

/-- The square of a sum of two extended nonnegative numbers. -/
theorem ennreal_add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h1 := ENNReal.rpow_add_le_mul_rpow_add_rpow a b one_le_two
  norm_num at h1
  rwa [mul_add] at h1

/-- An estimate `‖k‖₂ ≤ a (‖F‖₂ + b t ‖f‖₂)` gives an estimate of `∫ |k|²` by
`∫ (|F|² + t² |f|²)`. -/
theorem lintegral_sq_le_of_eLpNorm_le {X G G₁ G₂ : Type*} [MeasurableSpace X] [NormedAddCommGroup G]
    [NormedAddCommGroup G₁] [NormedAddCommGroup G₂] {ν : Measure X} {k : X → G} {F : X → G₁}
    {f : X → G₂} (hk : AEStronglyMeasurable k ν) (hF : AEStronglyMeasurable F ν)
    (hf : AEStronglyMeasurable f ν) {a b t : ℝ≥0∞} (ht : t ≠ ∞) (hb : 1 ≤ b)
    (h : eLpNorm k 2 ν ≤ a * (eLpNorm F 2 ν + b * (t * eLpNorm f 2 ν))) :
    ∫⁻ x, ‖k x‖ₑ ^ 2 ∂ν ≤ 2 * a ^ 2 * b ^ 2 * ∫⁻ x, (‖F x‖ₑ ^ 2 + t ^ 2 * ‖f x‖ₑ ^ 2) ∂ν := by
  rw [lintegral_add_left' (hF.eNorm.pow_const 2), lintegral_const_mul' _ _ (by finiteness),
    ← eLpNorm_two_sq_eq_lintegral hF, ← eLpNorm_two_sq_eq_lintegral hf,
    ← eLpNorm_two_sq_eq_lintegral hk]
  calc _ ≤ (a * (eLpNorm F 2 ν + b * (t * eLpNorm f 2 ν))) ^ 2 := by gcongr
    _ ≤ (a * (b * (eLpNorm F 2 ν + t * eLpNorm f 2 ν))) ^ 2 := by
        rw [mul_add b]
        gcongr
        exact le_mul_of_one_le_left zero_le hb
    _ = a ^ 2 * b ^ 2 * (eLpNorm F 2 ν + t * eLpNorm f 2 ν) ^ 2 := by ring
    _ ≤ a ^ 2 * b ^ 2 * (2 * eLpNorm F 2 ν ^ 2 + 2 * (t * eLpNorm f 2 ν) ^ 2) := by
        gcongr
        exact ennreal_add_sq_le _ _
    _ = _ := by ring

/-- The squares of perturbed data: if `|F₁ − F₀|` and `t |f₁ − f₀|` are at most `ω |g|`, then
`|F₁|² + t² |f₁|² ≤ 4 ω² |g|² + 2 |F₀|² + 2 t² |f₀|²`. -/
theorem enorm_sq_add_le_of_perturbation {G G₁ G₂ : Type*} [NormedAddCommGroup G]
    [NormedAddCommGroup G₁] [NormedAddCommGroup G₂] {g : G} {F₁ F₀ : G₁} {f₁ f₀ : G₂}
    {ω t : ℝ≥0∞} (h1 : ‖F₁ - F₀‖ₑ ≤ ω * ‖g‖ₑ) (h2 : t * ‖f₁ - f₀‖ₑ ≤ ω * ‖g‖ₑ) :
    ‖F₁‖ₑ ^ 2 + t ^ 2 * ‖f₁‖ₑ ^ 2 ≤
      4 * ω ^ 2 * ‖g‖ₑ ^ 2 + (2 * ‖F₀‖ₑ ^ 2 + 2 * (t * ‖f₀‖ₑ) ^ 2) := by
  have h3 : ‖F₁‖ₑ ≤ ‖F₀‖ₑ + ω * ‖g‖ₑ := by
    rw [← add_sub_cancel F₀ F₁]
    exact (eNorm_add_le _ _).trans (by gcongr)
  have h4 : t * ‖f₁‖ₑ ≤ t * ‖f₀‖ₑ + ω * ‖g‖ₑ := by
    rw [← add_sub_cancel f₀ f₁]
    refine (mul_le_mul' le_rfl (eNorm_add_le _ _)).trans ?_
    rw [mul_add]
    gcongr
  rw [← mul_pow]
  calc _ ≤ (‖F₀‖ₑ + ω * ‖g‖ₑ) ^ 2 + (t * ‖f₀‖ₑ + ω * ‖g‖ₑ) ^ 2 := by gcongr
    _ ≤ (2 * ‖F₀‖ₑ ^ 2 + 2 * (ω * ‖g‖ₑ) ^ 2) + (2 * (t * ‖f₀‖ₑ) ^ 2 + 2 * (ω * ‖g‖ₑ) ^ 2) :=
        add_le_add (ennreal_add_sq_le _ _) (ennreal_add_sq_le _ _)
    _ = _ := by ring

/-- A number `ω > 0` with `c (D ω)² = δ`. -/
theorem exists_mul_ofReal_sq_eq {c δ : ℝ≥0} (hc : 0 < c) (hδ : 0 < δ) {D : ℝ} (hD : 0 < D) :
    ∃ ω : ℝ, 0 < ω ∧ (c : ℝ≥0∞) * ENNReal.ofReal (D * ω) ^ 2 = δ := by
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  refine ⟨√(δ / c) / D, by positivity, ?_⟩
  rw [mul_div_cancel₀ _ hD.ne', ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (by positivity),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hc'.le, mul_div_cancel₀ _ hc'.ne',
    ENNReal.ofReal_coe_nnreal]

/-- A number `ω > 0` with `C D ω ≤ ε`. -/
theorem exists_mul_ofReal_le (C : ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) {D : ℝ} (hD : 0 < D) :
    ∃ ω : ℝ, 0 < ω ∧ (C : ℝ≥0∞) * ENNReal.ofReal (D * ω) ≤ ε := by
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hC := C.coe_nonneg
  refine ⟨ε / ((C + 1) * D), by positivity, ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (C : ℝ) * (D * (ε / ((C + 1) * D))) = C / (C + 1) * ε := by field_simp
  rw [h1]
  exact mul_le_of_le_one_left hε'.le ((div_le_one (by positivity)).2 (by linarith))

/-- **The bound of a function by its average and a small remainder.** Let `g = h + k` on `T`, where
`|h|² ≤ C₁ ⨍_T |h|²` on the smaller set `S` and `∫_T |k|² ≤ C₂ ∫_T H`. Then
`|g|² ≤ C ⨍_T (|g|² + H) + W` on `S` with `W = 2 |k|²`. This is the comparison of a solution `g`
with the solution `h` of a simpler problem. -/
theorem exists_enorm_sq_le_average_add {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {S T : Set X} (hST : S ⊆ T) {g h k : X → F} {H : X → ℝ≥0∞}
    (hg : AEStronglyMeasurable g (μ.restrict T)) (hk : AEStronglyMeasurable k (μ.restrict T))
    (hsum : ∀ᵐ x ∂μ.restrict T, g x = h x + k x) {C₁ C₂ C : ℝ≥0}
    (h1 : ∀ᵐ x ∂μ.restrict S, ‖h x‖ₑ ^ 2 ≤ C₁ * ((μ T)⁻¹ * ∫⁻ y in T, ‖h y‖ₑ ^ 2 ∂μ))
    (h2 : ∫⁻ y in T, ‖k y‖ₑ ^ 2 ∂μ ≤ C₂ * ∫⁻ y in T, H y ∂μ)
    (hC : 4 * C₁ + 4 * C₁ * C₂ + 2 * C₂ ≤ C) :
    ∃ W : X → ℝ≥0∞, AEMeasurable W (μ.restrict T) ∧
      (∀ᵐ x ∂μ.restrict S, ‖g x‖ₑ ^ 2 ≤
        C * ((μ T)⁻¹ * ∫⁻ y in T, (‖g y‖ₑ ^ 2 + H y) ∂μ) + W x) ∧
      ∫⁻ x in T, W x ∂μ ≤ C * ∫⁻ y in T, H y ∂μ := by
  refine ⟨fun x ↦ 2 * ‖k x‖ₑ ^ 2, (hk.eNorm.pow_const 2).const_mul 2, ?_, ?_⟩
  · have hav : ∫⁻ y in T, ‖h y‖ₑ ^ 2 ∂μ ≤
        2 * (∫⁻ y in T, ‖g y‖ₑ ^ 2 ∂μ) + 2 * (C₂ * ∫⁻ y in T, H y ∂μ) := by
      calc ∫⁻ y in T, ‖h y‖ₑ ^ 2 ∂μ ≤ ∫⁻ y in T, (2 * ‖g y‖ₑ ^ 2 + 2 * ‖k y‖ₑ ^ 2) ∂μ := by
            refine lintegral_mono_ae ?_
            filter_upwards [hsum] with y hy
            rw [show h y = g y - k y by rw [hy]; abel]
            exact (pow_le_pow_left₀ zero_le eNorm_sub_le 2).trans (ennreal_add_sq_le _ _)
        _ = 2 * (∫⁻ y in T, ‖g y‖ₑ ^ 2 ∂μ) + 2 * ∫⁻ y in T, ‖k y‖ₑ ^ 2 ∂μ := by
            rw [lintegral_add_left' ((hg.eNorm.pow_const 2).const_mul 2),
              lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        _ ≤ _ := by gcongr
    filter_upwards [h1, ae_restrict_of_ae_restrict_of_subset hST hsum] with x hx hx2
    rw [lintegral_add_left' (hg.eNorm.pow_const 2)]
    set V := (μ T)⁻¹
    set I := ∫⁻ y in T, ‖g y‖ₑ ^ 2 ∂μ
    set J := ∫⁻ y in T, H y ∂μ
    calc ‖g x‖ₑ ^ 2 ≤ 2 * ‖h x‖ₑ ^ 2 + 2 * ‖k x‖ₑ ^ 2 := by
          rw [hx2]
          exact (pow_le_pow_left₀ zero_le (eNorm_add_le (h x) (k x)) 2).trans
            (ennreal_add_sq_le _ _)
      _ ≤ 2 * (C₁ * (V * (2 * I + 2 * (C₂ * J)))) + 2 * ‖k x‖ₑ ^ 2 := by
          gcongr
          exact hx.trans (by gcongr)
      _ = (4 * C₁) * (V * I) + (4 * C₁ * C₂) * (V * J) + 2 * ‖k x‖ₑ ^ 2 := by ring
      _ ≤ C * (V * I) + C * (V * J) + 2 * ‖k x‖ₑ ^ 2 := by
          gcongr
          · exact_mod_cast (le_add_right le_self_add).trans hC
          · exact_mod_cast (le_add_right le_add_self).trans hC
      _ = _ := by ring
  · rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    calc 2 * ∫⁻ y in T, ‖k y‖ₑ ^ 2 ∂μ ≤ 2 * (C₂ * ∫⁻ y in T, H y ∂μ) := by gcongr
      _ = (2 * C₂) * ∫⁻ y in T, H y ∂μ := by ring
      _ ≤ _ := by
          gcongr
          exact_mod_cast le_add_self.trans hC

/-- A function which is in `L^p` near every point of a compact set is in `L^p` on this set. -/
theorem memLp_restrict_of_isCompact {X G : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup G] {μ : Measure X} {g : X → G} {p : ℝ≥0∞} {K : Set X} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ U ∈ 𝓝[K] x, MemLp g p (μ.restrict U)) : MemLp g p (μ.restrict K) :=
  hK.induction_on (p := fun S ↦ MemLp g p (μ.restrict S)) (by simp)
    (fun _ _ hST hT ↦ hT.mono_measure (Measure.restrict_mono hST le_rfl))
    (fun S T hS hT ↦ (hS.add_measure hT).mono_measure (Measure.restrict_union_le S T)) h

namespace CylinderGeometry

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : CylinderGeometry X μ}

/-- The integral with respect to the normalized measure. -/
theorem lintegral_avgMeasure (z : X) (r : ℝ) (g : X → ℝ≥0∞) :
    ∫⁻ x, g x ∂G.avgMeasure z r = (μ (G.cyl z r))⁻¹ * ∫⁻ x in G.cyl z r, g x ∂μ :=
  lintegral_smul_measure _ _

/-- Measurability on a cylinder gives measurability for the normalized measure. -/
theorem aestronglyMeasurable_avgMeasure {F : Type*} [TopologicalSpace F] {g : X → F} {z : X}
    {r : ℝ} (hg : AEStronglyMeasurable g (μ.restrict (G.cyl z r))) :
    AEStronglyMeasurable g (G.avgMeasure z r) :=
  hg.smul_measure _

/-- The `L^p` classes for the normalized and for the restricted measure on a cylinder are the
same. -/
theorem memLp_avgMeasure_iff {F : Type*} [NormedAddCommGroup F] {g : X → F} {q : ℝ≥0∞} {z : X}
    {r : ℝ} (hr : 0 < r) :
    MemLp g q (G.avgMeasure z r) ↔ MemLp g q (μ.restrict (G.cyl z r)) :=
  ⟨fun h ↦ h.of_measure_le_smul (c := μ (G.cyl z r)) (measure_cyl_ne_top z hr) (by
      rw [avgMeasure, smul_smul, ENNReal.mul_inv_cancel (measure_cyl_ne_zero z hr)
        (measure_cyl_ne_top z hr), one_smul]),
    fun h ↦ h.smul_measure (ENNReal.inv_ne_top.2 (measure_cyl_ne_zero z hr))⟩

/-- A function with a finite averaged norm on a cylinder is in `L^p` on it, and so is every function
which agrees with it almost everywhere. -/
theorem memLp_restrict_of_eLpNorm_avgMeasure_lt_top {F : Type*} [NormedAddCommGroup F]
    {g g' : X → F} {p : ℝ≥0} (hp : p ≠ 0) {z : X} {r : ℝ} (hr : 0 < r)
    (h : eLpNorm g p (G.avgMeasure z r) < ∞) (hg : g =ᵐ[μ.restrict (G.cyl z r)] g') :
    MemLp g' p (μ.restrict (G.cyl z r)) :=
  ((memLp_avgMeasure_iff hr).1 ((memLp_iff_eLpNorm_of_ne_zero (by exact_mod_cast hp)).2 h)).ae_eq hg

/-- The measures of concentric cylinders. -/
theorem inv_measure_cyl (z : X) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    (μ (G.cyl z r))⁻¹ = ENNReal.ofReal ((R / r) ^ G.dim) * (μ (G.cyl z R))⁻¹ :=
  inv_measure_cyl_eq_mul z z hr hR

/-- An averaged norm on `Q_r(z)` in terms of the norm on `Q_r(z)` and the measure of `Q_R(z)`. -/
theorem eLpNorm_avgMeasure_eq {F : Type*} [NormedAddCommGroup F] {g : X → F} {q : ℝ≥0∞}
    (hq : q ≠ ∞) {z : X} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hg : AEStronglyMeasurable g (μ.restrict (G.cyl z r))) :
    eLpNorm g q (G.avgMeasure z r) = ENNReal.ofReal ((R / r) ^ G.dim) ^ (1 / q.toReal) *
      ((μ (G.cyl z R))⁻¹ ^ (1 / q.toReal) * eLpNorm g q (μ.restrict (G.cyl z r))) := by
  rw [avgMeasure, eLpNorm_smul_measure_of_ne_top hq _ _ hg, inv_measure_cyl z hr hR,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), smul_eq_mul, mul_assoc, one_div,
    ENNReal.toReal_inv, one_div]

/-- An estimate for norms on concentric cylinders gives the same estimate for the averaged norms. -/
theorem eLpNorm_avgMeasure_le_of_restrict {F F₁ F₂ : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup F₁] [NormedAddCommGroup F₂] {g : X → F} {u : X → F₁} {h : X → F₂}
    {q a C : ℝ≥0∞} (hq : q ≠ ∞) {z : X} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hg : AEStronglyMeasurable g (μ.restrict (G.cyl z r)))
    (hu : AEStronglyMeasurable u (μ.restrict (G.cyl z R)))
    (hh : AEStronglyMeasurable h (μ.restrict (G.cyl z R)))
    (H : eLpNorm g q (μ.restrict (G.cyl z r)) ≤ C * (a * eLpNorm u q (μ.restrict (G.cyl z R)) +
      eLpNorm h q (μ.restrict (G.cyl z R)))) :
    eLpNorm g q (G.avgMeasure z r) ≤ ENNReal.ofReal ((R / r) ^ G.dim) ^ (1 / q.toReal) * C *
      (a * eLpNorm u q (G.avgMeasure z R) + eLpNorm h q (G.avgMeasure z R)) := by
  rw [eLpNorm_avgMeasure_eq hq hr hR hg, eLpNorm_avgMeasure_eq hq hR hR hu,
    eLpNorm_avgMeasure_eq hq hR hR hh, div_self hR.ne', Real.one_rpow, ENNReal.ofReal_one,
    ENNReal.one_rpow, one_mul, one_mul, mul_assoc]
  refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl H).trans (le_of_eq ?_))
  ring

/-- An `L^p` estimate with the `L²` average of `g` over `Q_{R/4}(z)` on the right, and an `L²`
estimate of `g`, give an `L^p` estimate without `g` on the right. -/
theorem eLpNorm_avgMeasure_le_of_two_step {F F₁ F₂ : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup F₁] [NormedAddCommGroup F₂] {g : X → F} {u : X → F₁} {h : X → F₂}
    {p a K C : ℝ≥0∞} (hp : 2 ≤ p) {z : X} {r R : ℝ} (hR : 0 < R)
    (hg : AEStronglyMeasurable g (μ.restrict (G.cyl z (R / 4))))
    (hu : AEStronglyMeasurable u (μ.restrict (G.cyl z R)))
    (hh : AEStronglyMeasurable h (μ.restrict (G.cyl z R)))
    (h1 : eLpNorm g p (G.avgMeasure z r) ≤ K * (eLpNorm g 2 (G.avgMeasure z (R / 4)) +
      eLpNorm h p (G.avgMeasure z (R / 4))))
    (h2 : eLpNorm g 2 (μ.restrict (G.cyl z (R / 4))) ≤
      C * (a * eLpNorm u 2 (μ.restrict (G.cyl z R)) + eLpNorm h 2 (μ.restrict (G.cyl z R)))) :
    eLpNorm g p (G.avgMeasure z r) ≤
      K * (ENNReal.ofReal (4 ^ G.dim) ^ (1 / (2 : ℝ≥0∞).toReal) * C +
        ENNReal.ofReal (4 ^ G.dim)) *
        (a * eLpNorm u 2 (G.avgMeasure z R) + eLpNorm h p (G.avgMeasure z R)) := by
  have h3 := eLpNorm_avgMeasure_le_of_restrict ENNReal.ofNat_ne_top (by positivity) hR hg hu hh h2
  have := isProbabilityMeasure_avgMeasure (G := G) z hR
  have h4 := eLpNorm_le_eLpNorm_of_exponent_le (f := h) (μ := G.avgMeasure z R) hp
  have h5 := eLpNorm_avgMeasure_le (G := G) (one_le_two.trans hp) z (by positivity)
    (by linarith : R / 4 ≤ R) h
  rw [show R / (R / 4) = 4 by field_simp] at h3 h5
  set c₁ := ENNReal.ofReal (4 ^ G.dim) ^ (1 / (2 : ℝ≥0∞).toReal) * C
  set c₂ := ENNReal.ofReal (4 ^ G.dim)
  set U := a * eLpNorm u 2 (G.avgMeasure z R)
  set P := eLpNorm h p (G.avgMeasure z R)
  calc _ ≤ K * (c₁ * (U + P) + c₂ * (U + P)) := by
        refine h1.trans (mul_le_mul' le_rfl (add_le_add (h3.trans ?_) (h5.trans ?_)))
        · exact mul_le_mul' le_rfl (add_le_add le_rfl h4)
        · exact mul_le_mul' le_rfl le_add_self
    _ = _ := by ring

/-- `(t²)^{p/2} = t^p`. -/
private theorem sq_rpow_half (t : ℝ≥0∞) (p : ℝ) : (t ^ 2) ^ (p / 2) = t ^ p := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  push_cast
  ring

/-- If `J ≤ c |h|²`, then `∫ J^{p/2} ≤ c^{p/2} ‖h‖_p^p`. -/
private theorem lintegral_rpow_half_le {H : Type*} [NormedAddCommGroup H] {ν : Measure X}
    {h : X → H} (mh : AEStronglyMeasurable h ν) {J : X → ℝ≥0∞} {c p : ℝ≥0} (hp : p ≠ 0)
    (hJ : ∀ᵐ x ∂ν, J x ≤ c * ‖h x‖ₑ ^ 2) :
    ∫⁻ x, J x ^ (p / 2 : ℝ) ∂ν ≤ c ^ (p / 2 : ℝ) * eLpNorm h p ν ^ (p : ℝ) := by
  rw [eLpNorm_nnreal_pow_eq_lintegral hp mh, ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono_ae (hJ.mono fun x hx ↦ ?_)
  rw [← sq_rpow_half ‖h x‖ₑ, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  gcongr

/-- **From integrals to averaged norms.** Let `|g|² ≤ Φ ≤ c |g|²` and `J ≤ c |h|²`. If
`∫_{Q_R} Φ^{p/2} ≤ C (μ(Q_{2R}) (⨍_{Q_{2R}} Φ)^{p/2} + ∫_{Q_{2R}} J^{p/2})`, then the `L^p` average
of `g` on `Q_R` is bounded by the `L²` average of `g` and the `L^p` average of `h` on `Q_{2R}`. -/
theorem exists_eLpNorm_le_of_lintegral_rpow_le (G : CylinderGeometry X μ) {p : ℝ≥0} (hp : 2 < p)
    (C c : ℝ≥0) :
    ∃ K : ℝ, 0 < K ∧ ∀ {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedAddCommGroup G₂] (x₀ : X)
      (R : ℝ) (g : X → G₁) (h : X → G₂) (Φ J : X → ℝ≥0∞), 0 < R →
      AEStronglyMeasurable g (μ.restrict (G.cyl x₀ (2 * R))) →
      AEStronglyMeasurable h (μ.restrict (G.cyl x₀ (2 * R))) →
      (∀ᵐ x ∂μ.restrict (G.cyl x₀ (2 * R)), ‖g x‖ₑ ^ 2 ≤ Φ x) →
      (∀ᵐ x ∂μ.restrict (G.cyl x₀ (2 * R)), Φ x ≤ c * ‖g x‖ₑ ^ 2) →
      (∀ᵐ x ∂μ.restrict (G.cyl x₀ (2 * R)), J x ≤ c * ‖h x‖ₑ ^ 2) →
      ∫⁻ x in G.cyl x₀ R, Φ x ^ (p / 2 : ℝ) ∂μ ≤ C * (μ (G.cyl x₀ (2 * R)) *
        ((μ (G.cyl x₀ (2 * R)))⁻¹ * ∫⁻ x in G.cyl x₀ (2 * R), Φ x ∂μ) ^ (p / 2 : ℝ) +
          ∫⁻ x in G.cyl x₀ (2 * R), J x ^ (p / 2 : ℝ) ∂μ) →
      eLpNorm g p (G.avgMeasure x₀ R) ≤ ENNReal.ofReal K *
        (eLpNorm g 2 (G.avgMeasure x₀ (2 * R)) +
          eLpNorm h p (G.avgMeasure x₀ (2 * R))) := by
  set s : ℝ := p / 2
  have hp0 : p ≠ 0 := (two_pos.trans hp).ne'
  have hpR : (0 : ℝ) < p := by exact_mod_cast two_pos.trans hp
  have hs0 : 0 < s := by positivity
  have hsq (t : ℝ≥0∞) : (t ^ 2) ^ s = t ^ (p : ℝ) := sq_rpow_half t p
  set D : ℝ≥0 := Real.toNNReal (2 ^ G.dim)
  refine ⟨((D * C * (c ^ s * 2) + 1) ^ (1 / (p : ℝ)) : ℝ≥0), by positivity,
    fun {G₁ G₂} _ _ x₀ R g h Φ J hR mg mh hgΦ hΦg hJh hmain ↦ ?_⟩
  set V := μ (G.cyl x₀ (2 * R))
  have h2R : 0 < 2 * R := by positivity
  have hVR : (μ (G.cyl x₀ R))⁻¹ = D * V⁻¹ := by
    rw [inv_measure_cyl x₀ hR h2R, mul_div_cancel_right₀ _ hR.ne']
    rfl
  have hB : G.cyl x₀ R ⊆ G.cyl x₀ (2 * R) := G.cyl_mono x₀ (by linarith)
  set a := eLpNorm g 2 (G.avgMeasure x₀ (2 * R)) with ha
  set n := eLpNorm h p (G.avgMeasure x₀ (2 * R))
  have e1 : (V⁻¹ * ∫⁻ x in G.cyl x₀ (2 * R), Φ x ∂μ) ^ s ≤ c ^ s * a ^ (p : ℝ) := by
    rw [← hsq, ← ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ha,
      eLpNorm_two_sq_eq_lintegral (aestronglyMeasurable_avgMeasure mg), lintegral_avgMeasure,
      mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    gcongr ?_ ^ s
    gcongr V⁻¹ * ?_
    exact lintegral_mono_ae hΦg
  have e2 : V⁻¹ * ∫⁻ x in G.cyl x₀ (2 * R), J x ^ s ∂μ ≤ c ^ s * n ^ (p : ℝ) := by
    rw [← lintegral_avgMeasure]
    exact lintegral_rpow_half_le (aestronglyMeasurable_avgMeasure mh) hp0
      ((ae_avgMeasure_iff x₀ h2R).2 hJh)
  rw [← ENNReal.rpow_le_rpow_iff hpR, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_rpow_of_nonneg _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hpR.le, one_div,
    ENNReal.rpow_inv_rpow hpR.ne', eLpNorm_nnreal_pow_eq_lintegral hp0
      (aestronglyMeasurable_avgMeasure (mg.mono_measure (Measure.restrict_mono hB le_rfl))),
    lintegral_avgMeasure, hVR]
  calc _ ≤ D * V⁻¹ * ∫⁻ x in G.cyl x₀ R, Φ x ^ s ∂μ := by
        gcongr D * V⁻¹ * ?_
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hB hgΦ] with x hx
        rw [← hsq]
        gcongr
    _ ≤ D * V⁻¹ * (C * (V * (V⁻¹ * ∫⁻ x in G.cyl x₀ (2 * R), Φ x ∂μ) ^ s +
          ∫⁻ x in G.cyl x₀ (2 * R), J x ^ s ∂μ)) := by gcongr
    _ = D * C * (V⁻¹ * V * (V⁻¹ * ∫⁻ x in G.cyl x₀ (2 * R), Φ x ∂μ) ^ s +
          V⁻¹ * ∫⁻ x in G.cyl x₀ (2 * R), J x ^ s ∂μ) := by ring
    _ ≤ D * C * (c ^ s * (a + n) ^ (p : ℝ) + c ^ s * (a + n) ^ (p : ℝ)) := by
        rw [ENNReal.inv_mul_cancel (measure_cyl_ne_zero x₀ h2R) (measure_cyl_ne_top x₀ h2R),
          one_mul]
        refine mul_le_mul' le_rfl (add_le_add (e1.trans ?_) (e2.trans ?_)) <;> gcongr
        exacts [le_self_add, le_add_self]
    _ = D * C * ((c : ℝ≥0∞) ^ s * 2) * (a + n) ^ (p : ℝ) := by ring
    _ ≤ _ := by
        push_cast [ENNReal.coe_rpow_of_nonneg _ hs0.le]
        gcongr
        exact le_self_add

/-- **From integrals to averaged norms with data** `F` and `t f`: if `∫_{Q_R} |g|^p ≤ C (μ(Q_{2R})
(⨍_{Q_{2R}} |g|²)^{p/2} + ∫_{Q_{2R}} (2 |F|² + 2 t² |f|²)^{p/2})`, then the `L^p` average of `g` on
`Q_R` is bounded by the `L²` average of `g` and the `L^p` averages of `F` and `t f` on `Q_{2R}`. -/
theorem exists_eLpNorm_le_of_lintegral_rpow_le_data (G : CylinderGeometry X μ) {p : ℝ≥0}
    (hp : 2 < p) (C : ℝ≥0) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F₀ F₁ F₂ : Type*} [NormedAddCommGroup F₀] [NormedAddCommGroup F₁]
      [NormedAddCommGroup F₂] (x₀ : X) (R t : ℝ) (g : X → F₀) (F : X → F₁) (f : X → F₂), 0 < R →
      0 ≤ t → AEStronglyMeasurable g (μ.restrict (G.cyl x₀ (2 * R))) →
      AEStronglyMeasurable F (μ.restrict (G.cyl x₀ (2 * R))) →
      AEStronglyMeasurable f (μ.restrict (G.cyl x₀ (2 * R))) →
      ∫⁻ x in G.cyl x₀ R, (‖g x‖ₑ ^ 2) ^ (p / 2 : ℝ) ∂μ ≤ C * (μ (G.cyl x₀ (2 * R)) *
        ((μ (G.cyl x₀ (2 * R)))⁻¹ * ∫⁻ x in G.cyl x₀ (2 * R), ‖g x‖ₑ ^ 2 ∂μ) ^ (p / 2 : ℝ) +
          ∫⁻ x in G.cyl x₀ (2 * R),
            (2 * ‖F x‖ₑ ^ 2 + 2 * (ENNReal.ofReal t * ‖f x‖ₑ) ^ 2) ^ (p / 2 : ℝ) ∂μ) →
      eLpNorm g p (G.avgMeasure x₀ R) ≤ ENNReal.ofReal K *
        (eLpNorm g 2 (G.avgMeasure x₀ (2 * R)) + eLpNorm F p (G.avgMeasure x₀ (2 * R)) +
          ENNReal.ofReal t * eLpNorm f p (G.avgMeasure x₀ (2 * R))) := by
  obtain ⟨K, hK, hnorm⟩ := exists_eLpNorm_le_of_lintegral_rpow_le G hp C 2
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast (one_lt_two.trans hp).le
  refine ⟨K, hK, fun {F₀ F₁ F₂} _ _ _ x₀ R t g F f hR ht mg mF mf h ↦ ?_⟩
  have m1 : AEStronglyMeasurable (fun x ↦ ‖F x‖) (μ.restrict (G.cyl x₀ (2 * R))) := mF.norm
  have m2 : AEStronglyMeasurable (fun x ↦ t * ‖f x‖) (μ.restrict (G.cyl x₀ (2 * R))) :=
    mf.norm.const_mul t
  refine (hnorm x₀ R g (fun x ↦ ‖F x‖ + t * ‖f x‖) (fun x ↦ ‖g x‖ₑ ^ 2) _ hR mg (m1.add m2)
    (ae_of_all _ fun x ↦ le_rfl) (ae_of_all _ fun x ↦ le_mul_of_one_le_left zero_le (by norm_num))
    (ae_of_all _ fun x ↦ ?_) h).trans ?_
  · have h3 : ‖‖F x‖ + t * ‖f x‖‖ₑ = ‖F x‖ₑ + ENNReal.ofReal t * ‖f x‖ₑ := by
      rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul ht, ofReal_norm, ofReal_norm]
    rw [h3]
    change 2 * ‖F x‖ₑ ^ 2 + 2 * (ENNReal.ofReal t * ‖f x‖ₑ) ^ 2 ≤ 2 * _
    rw [← mul_add]
    gcongr
    rw [add_sq]
    gcongr
    exact le_self_add
  · rw [add_assoc]
    gcongr
    refine (eLpNorm_add_le hp1).trans (add_le_add
      (eLpNorm_norm F (aestronglyMeasurable_avgMeasure mF)).le ?_)
    refine (eLpNorm_const_smul t (fun x ↦ ‖f x‖) (p : ℝ≥0∞) _).le.trans ?_
    rw [eLpNorm_norm f (aestronglyMeasurable_avgMeasure mf), Real.eNorm_eq_ofReal ht]

end CylinderGeometry

end EllipticRegularity
