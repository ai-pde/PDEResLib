import PDEResLib.EllipticRegularity.Foundations.Geometry.AverageNorms
import PDEResLib.EllipticRegularity.Elliptic.Schauder.Quadratic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Approximation by affine functions on balls

The affine functions on `ℝᵈ` form an approximation space for the Euclidean balls, with growth
exponent one. So Campanato's lemma applies to approximation by affine functions with errors `r^β`,
`β > 1`, which is the case needed for `C^{1,α}` estimates.

## Main definitions

* `affineFun`: the affine functions, parametrized by their value at `0` and their slope.
* `affineSpace d s`: the approximation space of affine functions.

## Main results

* `CylinderGeometry.eLpNorm_sub_avgMeasure_le`: the distance of two approximations of a function on
  different cylinders.
* `CylinderGeometry.eLpNorm_sub_avgMeasure_le_of_ae_bound`: approximation by comparison with a
  function which has a pointwise approximation.
* `setLIntegral_le_add_neg`: an integral as the sum over the sets `{u > 0}` and `{u < 0}`.
* `exists_affine_coeff_le`: on a ball `B_r(z)`, the numbers `|c|` and `r ‖ℓ‖` are bounded by the
  average of the affine function `c + ℓ(y − z)`.

## References

* S. Campanato, *Proprietà di una famiglia di spazi funzionali*, Ann. Scuola Norm. Sup. Pisa, 1964.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-! ### Averages over cylinders -/

/-- The norm of a derivative `D e` in a direction `e` of length one is at most the norm of `D`. -/
theorem eLpNorm_apply_le_of_norm_eq_one {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace X] {ν : Measure X} {p : ℝ≥0∞} {D : X → E →L[ℝ] ℝ} {e : E} (he : ‖e‖ = 1)
    (hD : AEStronglyMeasurable D ν) : eLpNorm (fun x ↦ D x e) p ν ≤ eLpNorm D p ν :=
  eLpNorm_mono ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp_aestronglyMeasurable hD) fun x ↦
    ((D x).le_opNorm e).trans_eq (by rw [he, mul_one])

/-- If `g = 0` almost everywhere on `{u = 0}`, then the integral of `g ≥ 0` is at most the sum of
the integrals over `{u > 0}` and `{u < 0}`. -/
theorem setLIntegral_le_add_neg {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : X → ℝ}
    {g : X → ℝ≥0∞} {S : Set X} (hu : AEMeasurable u (μ.restrict S))
    (h : ∀ᵐ x ∂μ.restrict S, u x = 0 → g x = 0) :
    ∫⁻ x in S, g x ∂μ ≤
      (∫⁻ x in S ∩ {x | 0 < u x}, g x ∂μ) + ∫⁻ x in S ∩ {x | 0 < -u x}, g x ∂μ := by
  have hs : NullMeasurableSet {x | u x = 0}ᶜ (μ.restrict S) :=
    (nullMeasurableSet_eq_fun hu aemeasurable_const).compl
  have hsub : S ∩ {x | u x = 0}ᶜ ⊆ S ∩ {x | 0 < u x} ∪ S ∩ {x | 0 < -u x} := fun x hx ↦
    (lt_or_gt_of_ne hx.2).symm.imp (⟨hx.1, ·⟩) fun h ↦ ⟨hx.1, neg_pos.2 h⟩
  calc ∫⁻ x in S, g x ∂μ = ∫⁻ x in S, {x | u x = 0}ᶜ.indicator g x ∂μ :=
        lintegral_congr_ae (h.mono fun x hx ↦ by by_cases h0 : u x = 0 <;> simp [h0, hx])
    _ = ∫⁻ x in S ∩ {x | u x = 0}ᶜ, g x ∂μ := by
        rw [lintegral_indicator₀ hs, Measure.restrict_restrict₀ hs, inter_comm]
    _ ≤ _ := (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)

namespace CylinderGeometry

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} {G : CylinderGeometry X μ}
  [NormedAddCommGroup F] {s : ℝ≥0∞}

/-- The average of a function which is bounded by `M` is at most `M`. -/
theorem eLpNorm_avgMeasure_le_of_ae_bound {z : X} {r M : ℝ} (hr : 0 < r) {g : X → F}
    (hg : AEStronglyMeasurable g (μ.restrict (G.cyl z r)))
    (h : ∀ᵐ x ∂μ.restrict (G.cyl z r), ‖g x‖ ≤ M) :
    eLpNorm g s (G.avgMeasure z r) ≤ ENNReal.ofReal M := by
  have := isProbabilityMeasure_avgMeasure (G := G) z hr
  have hg' : AEStronglyMeasurable g (G.avgMeasure z r) := hg.smul_measure _
  simpa using eLpNorm_le_of_ae_bound (p := s) hg' ((ae_avgMeasure_iff z hr).2 h)

/-- The `L^p` norm on `Q_r(z)` of a function which is bounded by `M` is at most
`r^{𝒬/p} μ(Q_1)^{1/p} M`. -/
theorem eLpNorm_cyl_le_of_ae_bound {z : X} {r M : ℝ} (hr : 0 < r) {g : X → F}
    (hg : AEStronglyMeasurable g (μ.restrict (G.cyl z r)))
    (h : ∀ᵐ x ∂μ.restrict (G.cyl z r), ‖g x‖ ≤ M) :
    eLpNorm g s (μ.restrict (G.cyl z r)) ≤ ENNReal.ofReal
      (r ^ (G.dim / s.toReal) * μ.real (G.cyl G.origin 1) ^ (1 / s.toReal) * M) := by
  refine (eLpNorm_le_of_ae_bound hg h).trans_eq ?_
  rw [Measure.restrict_apply_univ, measure_cyl z hr, ← ofReal_measureReal G.measure_cyl_lt_top.ne,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
    (by positivity), ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity)
    measureReal_nonneg, ← Real.rpow_mul hr.le, one_div, ← div_eq_mul_inv]

/-- An `L²` average in terms of the `L²` norm on the cylinder. -/
theorem eLpNorm_two_avgMeasure_eq (g : X → F) (z : X) {r : ℝ} (hr : 0 < r) :
    eLpNorm g 2 (G.avgMeasure z r) =
      μ (G.cyl z r) ^ (-(1 / 2 : ℝ)) * eLpNorm g 2 (μ.restrict (G.cyl z r)) := by
  rw [avgMeasure, eLpNorm_smul_measure_of_ne_zero
    (ENNReal.inv_ne_zero.2 (measure_cyl_ne_top z hr)), smul_eq_mul, ENNReal.inv_rpow,
    ENNReal.rpow_neg]
  simp

/-- The measure of the cylinder with half the radius, to the power `−1/2`. -/
theorem measure_cyl_half_rpow (z : X) {r : ℝ} (hr : 0 < r) :
    μ (G.cyl z (r / 2)) ^ (-(1 / 2 : ℝ)) =
      ENNReal.ofReal √(2 ^ G.dim) * μ (G.cyl z r) ^ (-(1 / 2 : ℝ)) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ← ENNReal.inv_rpow, ← ENNReal.inv_rpow,
    inv_measure_cyl z (half_pos hr) hr, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    div_div_cancel₀ hr.ne', ENNReal.ofReal_rpow_of_pos (by positivity), Real.sqrt_eq_rpow]

/-- The average over the cylinder with half the radius is at most `2^𝒬` times the average. -/
theorem eLpNorm_avgMeasure_half_le (hs : 1 ≤ s) (g : X → F) (z : X) {r : ℝ} (hr : 0 < r) :
    eLpNorm g s (G.avgMeasure z (r / 2)) ≤
      ENNReal.ofReal (2 ^ G.dim) * eLpNorm g s (G.avgMeasure z r) := by
  simpa [div_div_cancel₀ hr.ne'] using
    eLpNorm_avgMeasure_le hs z (half_pos hr) (half_le_self hr.le) g

/-- The normalized measure of a cylinder in `Ω` does not change by the restriction to `Ω`. -/
theorem restrict_avgMeasure_of_subset {z : X} {r : ℝ} {Ω : Set X} (h : G.cyl z r ⊆ Ω) :
    (G.avgMeasure z r).restrict Ω = G.avgMeasure z r :=
  Measure.restrict_eq_self_of_ae_mem (Measure.ae_smul_measure
    (ae_restrict_of_forall_mem (G.measurableSet_cyl z r) h) _)

/-- **Two approximations on different cylinders.** If `u` has the distance `a` from `p` on `Q_R(z)`
and the distance `b` from `q` on `Q_r(w) ⊆ Q_R(z)`, then `q` has the distance `b + (R/r)^𝒬 a` from
`p` on `Q_r(w)`. The averages are taken over the intersection with a set `Ω`. -/
theorem eLpNorm_sub_avgMeasure_le (hs : 1 ≤ s) {z w : X} {r R a b : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hsub : G.cyl w r ⊆ G.cyl z R) {Ω : Set X} {u p q : X → F} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : eLpNorm (u - p) s ((G.avgMeasure z R).restrict Ω) ≤ ENNReal.ofReal a)
    (hq : eLpNorm (u - q) s ((G.avgMeasure w r).restrict Ω) ≤ ENNReal.ofReal b) :
    eLpNorm (p - q) s ((G.avgMeasure w r).restrict Ω) ≤
      ENNReal.ofReal (b + (R / r) ^ G.dim * a) := by
  have hR := hr.trans_le hrR
  rw [← sub_sub_sub_cancel_left q p u, ENNReal.ofReal_add hb (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  exact (eLpNorm_sub_le hs).trans (add_le_add hq
    ((eLpNorm_restrict_avgMeasure_le_of_subset hs hr hrR hsub Ω _).trans (mul_le_mul_right hp _)))

/-- **Approximation by comparison.** If `w` has the distance `a` from `h` on `Q_R(z)` and
`|h − p| ≤ M` on the smaller cylinder `Q_r(z)`, then `w` has the distance `(R/r)^𝒬 a + M` from `p`
on `Q_r(z)`. -/
theorem eLpNorm_sub_avgMeasure_le_of_ae_bound (hs : 1 ≤ s) {z : X} {r R a M : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) {w h p : X → F} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hm : AEStronglyMeasurable (h - p) (μ.restrict (G.cyl z r)))
    (hwh : eLpNorm (w - h) s (G.avgMeasure z R) ≤ ENNReal.ofReal a)
    (hp : ∀ᵐ x ∂μ.restrict (G.cyl z r), ‖h x - p x‖ ≤ M) :
    eLpNorm (w - p) s (G.avgMeasure z r) ≤ ENNReal.ofReal ((R / r) ^ G.dim * a + M) := by
  have hR := hr.trans_le hrR
  rw [← sub_add_sub_cancel w h p, ENNReal.ofReal_add (by positivity) hM,
    ENNReal.ofReal_mul (by positivity)]
  exact (eLpNorm_add_le hs).trans (add_le_add
    ((eLpNorm_avgMeasure_le hs z hr hrR _).trans (mul_le_mul_right hwh _))
    (eLpNorm_avgMeasure_le_of_ae_bound hr hm hp))

/-- **Coefficients of an approximation.** Let `a` be at most `K` times the average of `p`. If the
averages of `u` and of `u − p` are at most `X` and `M`, then `a ≤ K (X + M)`. -/
theorem _root_.EllipticRegularity.le_mul_add_of_eLpNorm_sub_le (hs : 1 ≤ s) {ν : Measure X}
    {u p : X → F} {K a A M : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (ha : ENNReal.ofReal a ≤ ENNReal.ofReal K * eLpNorm p s ν)
    (hu : eLpNorm u s ν ≤ ENNReal.ofReal A) (hp : eLpNorm (u - p) s ν ≤ ENNReal.ofReal M) :
    a ≤ K * (A + M) := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul hK,
    ENNReal.ofReal_add hA hM]
  rw [← sub_sub_cancel u p] at ha
  exact ha.trans (mul_le_mul_right ((eLpNorm_sub_le hs).trans (add_le_add hu hp)) _)

/-- **Coefficients at two points.** Let `p` and `q` approximate `u` on `Q_{2r}(z)` and on
`Q_r(w) ⊆ Q_{2r}(z)` with errors `M (2r/ρ)^β` and `M (r/ρ)^β`, and let `a` be at most `K` times the
average of `p − q` over `Q_r(w)`. Then `a ≤ K (1 + 2^𝒬 2^β) M (r/ρ)^β`. The averages are taken over
the intersection with a set `Ω`. -/
theorem le_of_two_approximations (hs : 1 ≤ s) {z w : X} {r ρ K a M β : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hsub : G.cyl w r ⊆ G.cyl z (2 * r)) {Ω : Set X} {u p q : X → F} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hp : eLpNorm (u - p) s ((G.avgMeasure z (2 * r)).restrict Ω) ≤
      ENNReal.ofReal (M * (2 * r / ρ) ^ β))
    (hq : eLpNorm (u - q) s ((G.avgMeasure w r).restrict Ω) ≤ ENNReal.ofReal (M * (r / ρ) ^ β))
    (ha : ENNReal.ofReal a ≤
      ENNReal.ofReal K * eLpNorm (p - q) s ((G.avgMeasure w r).restrict Ω)) :
    a ≤ K * (1 + 2 ^ G.dim * 2 ^ β) * M * (r / ρ) ^ β := by
  have h1 := eLpNorm_sub_avgMeasure_le hs hr (by linarith) hsub (by positivity) (by positivity) hp
    hq
  have h2 := ha.trans (mul_le_mul_right h1 _)
  rw [← ENNReal.ofReal_mul hK, ENNReal.ofReal_le_ofReal_iff (by positivity),
    mul_div_cancel_right₀ _ hr.ne', mul_div_assoc, Real.mul_rpow zero_le_two (by positivity)] at h2
  linarith

end CylinderGeometry

/-- The numbers `M (r/ρ)^β` tend to zero with `r`, for `β > 0`. -/
theorem tendsto_ofReal_mul_rpow {ι : Type*} {𝓕 : Filter ι} {r : ι → ℝ} (hr : Tendsto r 𝓕 (𝓝 0))
    (M ρ : ℝ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun i ↦ ENNReal.ofReal (M * (r i / ρ) ^ β)) 𝓕 (𝓝 0) := by
  have h := ((hr.div_const ρ).rpow_const (.inr hβ.le : (0 : ℝ) / ρ ≠ 0 ∨ 0 ≤ β)).const_mul M
  simpa [Real.zero_rpow hβ.ne'] using ENNReal.tendsto_ofReal h

/-- A bound of `r L` of the order `1 + α` in `r/ρ` is a bound of `ρ L` of the order `α`. -/
theorem mul_le_rpow_of_mul_le_rpow {r ρ L N α : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (h : r * L ≤ N * (r / ρ) ^ (1 + α)) : ρ * L ≤ N * (r / ρ) ^ α := by
  rw [Real.rpow_add (by positivity), Real.rpow_one] at h
  refine le_of_mul_le_mul_left ?_ (div_pos hr hρ)
  calc r / ρ * (ρ * L) = r * L := by field_simp
    _ ≤ _ := by linarith

/-- A bound of `r² L` of the order `2 + α` in `r/ρ` is a bound of `ρ² L` of the order `α`. -/
theorem sq_mul_le_rpow_of_sq_mul_le_rpow {r ρ L N α : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (h : r ^ 2 * L ≤ N * (r / ρ) ^ (2 + α)) : ρ ^ 2 * L ≤ N * (r / ρ) ^ α := by
  have h1 : r * (r * L) ≤ N * (r / ρ) ^ (1 + (1 + α)) := by
    rwa [← mul_assoc, ← pow_two, ← add_assoc, one_add_one_eq_two]
  have h2 := mul_le_rpow_of_mul_le_rpow hr hρ h1
  rw [mul_left_comm] at h2
  rw [pow_two, mul_assoc]
  exact mul_le_rpow_of_mul_le_rpow hr hρ h2

/-- The **growth condition** for cylinders with an arbitrary center. -/
theorem ApproximationSpace.exists_growth_center {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : CylinderGeometry X μ} {s : ℝ≥0∞} {m : ℝ} (P : ApproximationSpace G s m) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ P.carrier, ∀ z ρ r, 0 < ρ → ρ ≤ r →
      eLpNorm p s (G.avgMeasure z r) ≤
        ENNReal.ofReal (C * (r / ρ) ^ m) * eLpNorm p s (G.avgMeasure z ρ) := by
  obtain ⟨C, hC, h⟩ := P.exists_growth
  refine ⟨C, hC, fun p hp z ρ r hρ hρr ↦ ?_⟩
  simpa only [CylinderGeometry.eLpNorm_comp_map s z one_pos hρ,
    CylinderGeometry.eLpNorm_comp_map s z one_pos (hρ.trans_le hρr), one_mul] using
      h _ (P.comp_map p hp z 1 one_pos) ρ r hρ hρr

/-- **Uniqueness.** If the averages over `Q_r(z)` of an element of an approximation space with the
growth exponent `m` are `o(r^m)` as `r → 0`, then all its averages with the center `z` vanish. -/
theorem ApproximationSpace.eLpNorm_eq_zero_of_small {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {G : CylinderGeometry X μ} {s : ℝ≥0∞} {m : ℝ} (P : ApproximationSpace G s m)
    {p : X → ℝ} (hp : p ∈ P.carrier) {z : X}
    (h : ∀ ε, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      eLpNorm p s (G.avgMeasure z r) ≤ ENNReal.ofReal (ε * r ^ m)) {ρ : ℝ} (hρ : 0 < ρ) :
    eLpNorm p s (G.avgMeasure z ρ) = 0 := by
  obtain ⟨C, hC, hgrow⟩ := P.exists_growth_center
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun e he _ ↦ ?_)
  have he' : (0 : ℝ) < e := he
  obtain ⟨r, h1, hr⟩ :=
    ((h (e / (C * ρ ^ m)) (by positivity)).and (Ioc_mem_nhdsGT hρ)).exists
  have hr0 : 0 < r := hr.1
  refine (hgrow p hp z r ρ hr0 hr.2).trans ((mul_le_mul_right h1 _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), zero_add, ← ENNReal.ofReal_coe_nnreal,
    Real.div_rpow hρ.le hr0.le]
  congr 1
  field_simp

/-! ### Affine functions -/

/-- The affine function `x ↦ c + ℓ x` with the coefficients `(c, ℓ)`. -/
def affineFun (d : ℕ) :
    ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) → ℝ where
  toFun v x := v.1 + v.2 x
  map_add' v w := by
    ext x
    simp only [Prod.fst_add, Prod.snd_add, add_apply, Pi.add_apply]
    ring
  map_smul' a v := by
    ext x
    simp only [Prod.smul_fst, Prod.smul_snd, smul_apply, smul_eq_mul,
      Pi.smul_apply, RingHom.id_apply]
    ring

/-- The value of an affine function. -/
theorem affineFun_apply (v : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    affineFun d v x = v.1 + v.2 x := rfl

/-- Affine functions are continuous. -/
theorem continuous_affineFun (v : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) :
    Continuous (affineFun d v) := continuous_const.add v.2.continuous

/-- Affine functions are polynomials of degree at most two. -/
theorem affineFun_eq_quadFun (v : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) :
    affineFun d v = quadFun d (v.1, v.2, 0) := by
  ext x
  simp [affineFun_apply, quadFun, quadPoly]

/-- Affine functions are bounded on the unit ball. -/
theorem memLp_affineFun (s : ℝ≥0∞) (v : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) :
    MemLp (affineFun d v) s
      ((euclidean d).avgMeasure (euclidean d).origin 1) := by
  simpa only [affineFun_eq_quadFun] using memLp_quadFun s (v.1, v.2, 0)

/-- An affine function which vanishes almost everywhere in the unit ball is zero. -/
theorem eq_zero_of_affineFun_ae_eq_zero (v : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
    (h : affineFun d v =ᵐ[(euclidean d).avgMeasure
      (euclidean d).origin 1] 0) : v = 0 := by
  simpa [Prod.ext_iff] using
    eq_zero_of_quadFun_ae_eq_zero (v.1, v.2, 0) (affineFun_eq_quadFun v ▸ h)

/-- The composition of an affine function with `y ↦ z + r y`. -/
theorem affineFun_comp_map (v : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    affineFun d v ∘ (euclidean d).map z r =
      affineFun d (v.1 + v.2 z, r • v.2) := by
  ext y
  change v.1 + v.2 (z + r • y) = v.1 + v.2 z + r • v.2 y
  rw [map_add, map_smul, add_assoc]

/-- The growth of the coefficients of an affine function under a dilation. -/
theorem norm_affineCoeff_le (c : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : ‖(c, l)‖ ≤ r ^ (-1 : ℝ) * ‖(c, r • l)‖ := by
  have h1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr1
  rw [Real.rpow_neg_one, Prod.norm_def, Prod.norm_def, norm_smul, Real.norm_of_nonneg hr.le,
    mul_max_of_nonneg _ _ (by positivity), inv_mul_cancel_left₀ hr.ne']
  exact max_le_max (le_mul_of_one_le_left (norm_nonneg _) h1) le_rfl

/-- The **approximation space of affine functions** on Euclidean balls. -/
def affineSpace (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    ApproximationSpace (euclidean d) s 1 :=
  ApproximationSpace.ofLinearMap hs (affineFun d) (memLp_affineFun s)
    eq_zero_of_affineFun_ae_eq_zero (fun v z r _ ↦ ⟨_, affineFun_comp_map v z r⟩)
    fun v r hr hr1 ↦ ⟨_, affineFun_comp_map v _ r, by
      change ‖v‖ ≤ r ^ (-1 : ℝ) * ‖(v.1 + v.2 0, r • v.2)‖
      rw [map_zero, add_zero]
      exact norm_affineCoeff_le v.1 v.2 hr hr1⟩

/-- The elements of `affineSpace` are the affine functions. -/
theorem mem_affineSpace {s : ℝ≥0∞} {hs : 1 ≤ s} {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    p ∈ (affineSpace d hs).carrier ↔ ∃ v, affineFun d v = p := Iff.rfl

/-- The function `y ↦ c + ℓ(y − z)` is an element of `affineSpace`. -/
theorem affine_mem_affineSpace {s : ℝ≥0∞} (hs : 1 ≤ s) (c : ℝ)
    (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    (fun y ↦ c + l (y - z)) ∈ (affineSpace d hs).carrier :=
  ⟨(c - l z, l), by ext y; simp only [affineFun_apply, map_sub]; ring⟩

/-- On a ball `B_r(z)` the coefficients of `y ↦ c + ℓ (y − z)` are bounded by its average. -/
theorem exists_affine_coeff_le (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : EuclideanSpace ℝ (Fin d)) (r c : ℝ)
      (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), 0 < r →
      ENNReal.ofReal (max |c| (r * ‖l‖)) ≤ ENNReal.ofReal K *
        eLpNorm (fun y ↦ c + l (y - z)) s ((euclidean d).avgMeasure z r) := by
  obtain ⟨K, hK0, hK⟩ := exists_quadratic_coeff_le d hs
  refine ⟨K, hK0, fun z r c l hr ↦ ?_⟩
  rw [show (fun y ↦ c + l (y - z)) = quadPoly z c l 0 by ext; simp [quadPoly]]
  exact (ENNReal.ofReal_le_ofReal (max_le_max_left _ (le_max_left _ _))).trans
    (hK z r c l 0 hr fun _ _ ↦ rfl)

end EllipticRegularity
