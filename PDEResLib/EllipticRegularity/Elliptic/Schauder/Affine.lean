import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Campanato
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

* `exists_affine_coeff_le`: on a ball `B_r(z)`, the numbers `|c|` and `r ‖ℓ‖` are bounded by the
  average of the affine function `c + ℓ(y − z)`.

## References

* S. Campanato, *Proprietà di una famiglia di spazi funzionali*, Ann. Scuola Norm. Sup. Pisa, 1964.
-/

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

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

/-- Affine functions are bounded on the unit ball. -/
theorem memLp_affineFun (s : ℝ≥0∞) (v : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) :
    MemLp (affineFun d v) s
      ((euclidean d).avgMeasure (euclidean d).origin 1) := by
  have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := euclidean d)
    (euclidean d).origin one_pos
  refine MemLp.of_bound (continuous_affineFun v).aestronglyMeasurable (|v.1| + ‖v.2‖) ?_
  rw [CylinderGeometry.ae_avgMeasure_iff _ one_pos]
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.1 hx).le
  calc ‖affineFun d v x‖ ≤ ‖v.1‖ + ‖v.2 x‖ := norm_add_le _ _
    _ ≤ |v.1| + ‖v.2‖ * 1 := by
        gcongr
        · exact le_rfl
        · exact (v.2.le_opNorm x).trans (by gcongr)
    _ = _ := by rw [mul_one]

/-- An affine function which vanishes almost everywhere in the unit ball is zero. -/
theorem eq_zero_of_affineFun_ae_eq_zero (v : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
    (h : affineFun d v =ᵐ[(euclidean d).avgMeasure
      (euclidean d).origin 1] 0) : v = 0 := by
  have h1 : affineFun d v =ᵐ[volume.restrict (ball 0 1)] 0 :=
    (CylinderGeometry.ae_avgMeasure_iff (G := euclidean d) _ one_pos).1 h
  have h2 : EqOn (affineFun d v) 0 (ball 0 1) :=
    Measure.eqOn_open_of_ae_eq h1 isOpen_ball (continuous_affineFun v).continuousOn
      continuousOn_const
  have hc : v.1 = 0 := by simpa [affineFun_apply] using h2 (mem_ball_self one_pos)
  refine Prod.ext hc (ContinuousLinearMap.ext fun x ↦ ?_)
  have h3 := h2 (x := (2 * (‖x‖ + 1))⁻¹ • x) (by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_lt_iff₀ (by positivity)]
    linarith [norm_nonneg x])
  have h4 : ‖x‖ + 1 ≠ 0 := by positivity
  simpa [affineFun_apply, hc, h4] using h3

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

/-- On a ball `B_r(z)` the coefficients of `y ↦ c + ℓ (y − z)` are bounded by its average. -/
theorem exists_affine_coeff_le (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : EuclideanSpace ℝ (Fin d)) (r c : ℝ)
      (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), 0 < r →
      ENNReal.ofReal (max |c| (r * ‖l‖)) ≤ ENNReal.ofReal K *
        eLpNorm (fun y ↦ c + l (y - z)) s ((euclidean d).avgMeasure z r) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_equiv_eLpNorm hs (affineFun d) (memLp_affineFun s)
    eq_zero_of_affineFun_ae_eq_zero
  refine ⟨K, hK0, fun z r c l hr ↦ ?_⟩
  have h1 := (hK (c, r • l)).1
  have h2 : affineFun d (c, r • l) =
      (fun y ↦ c + l (y - z)) ∘ (euclidean d).map z r := by
    ext y
    change c + r • l y = c + l (z + r • y - z)
    rw [add_sub_cancel_left, map_smul]
  rw [h2, CylinderGeometry.eLpNorm_comp_map s z hr one_pos, mul_one, Prod.norm_def, norm_smul,
    Real.norm_of_nonneg hr.le] at h1
  exact h1

end EllipticRegularity
