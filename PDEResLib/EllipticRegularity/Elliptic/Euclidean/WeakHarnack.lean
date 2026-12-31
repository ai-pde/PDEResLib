import PDEResLib.EllipticRegularity.Foundations.Geometry.Affine
import PDEResLib.EllipticRegularity.Foundations.Covering.Euclidean
import PDEResLib.EllipticRegularity.Elliptic.Euclidean.SmallBalls
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Harnack

/-!
# The weak Harnack inequality from expansion of positivity

A nonnegative function on a ball of `ℝᵈ` has the **expansion of positivity** property if a lower
bound `v ≥ t` on a fixed fraction of a ball `B_{r/2}(z)` gives `v ≥ θ t` on `B_{r/4}(z)`. This
property alone gives the weak Harnack inequality: an average of a small power of `v` is bounded by
the infimum of `v`.

## Main definitions

* `ExpandsPositivity U v N μ₀ θ`: expansion of positivity for the balls in `U` and the levels
  `t ≥ N`.
* `positivityFraction d`: the fraction used in the theorem.

## Main results

* `exists_weakHarnack_of_expandsPositivity`: the **weak Harnack inequality**
  `(⨍_{B_{σR}} v^ε)^{1/ε} ≤ C (v(y) + N)` for almost every `y ∈ B_{σR}`, for every `σ < 1`.

## Implementation notes

On a small cube the property gives the dyadic point estimate, and the `L^ε` lemma applies
(`measure_gt_le_rpow`). The passage from small balls to `B_{σR}` is
`exists_weakHarnack_of_small_balls`. No equation is used.

## References

* E. DiBenedetto, U. Gianazza, V. Vespri, *Harnack's Inequality for Degenerate and Singular
  Parabolic Equations*, Springer, 2012.
* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Chapter 4.
-/

open MeasureTheory Metric Set Filter Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Expansion of positivity** for `v` on the balls contained in `U` and the levels `t ≥ N`: if
`v ≥ t` on a fraction `μ₀` of `B_{r/2}(z)`, then `v ≥ θ t` on `B_{r/4}(z)`. -/
def ExpandsPositivity (U : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (N μ₀ θ : ℝ) : Prop :=
  ∀ z r, 0 < r → ball z r ⊆ U → ∀ t, 0 < t → N ≤ t →
    ENNReal.ofReal μ₀ * volume (ball z (r / 2)) ≤ volume {y | y ∈ ball z (r / 2) ∧ t ≤ v y} →
    ∀ᵐ y ∂volume.restrict (ball z (r / 4)), θ * t ≤ v y

/-- The fraction of a ball used in the weak Harnack inequality. -/
def positivityFraction (d : ℕ) : ℝ :=
  min (1 / (2 * ((4 * d + 2) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))))
    ((1 / 4) ^ d)

/-- The fraction is positive. -/
theorem positivityFraction_pos : 0 < positivityFraction d := by
  have := volume_real_ball_pos d
  unfold positivityFraction
  positivity

namespace ExpandsPositivity

variable {U V : Set (EuclideanSpace ℝ (Fin d))} {v w : EuclideanSpace ℝ (Fin d) → ℝ}
  {N μ₀ θ : ℝ}

/-- The property passes to smaller sets. -/
theorem mono (h : ExpandsPositivity U v N μ₀ θ) (hV : V ⊆ U) : ExpandsPositivity V v N μ₀ θ :=
  fun z r hr hz ↦ h z r hr (hz.trans hV)

/-- The property depends only on the values almost everywhere. -/
theorem congr_ae (h : ExpandsPositivity U v N μ₀ θ) (hvw : v =ᵐ[volume.restrict U] w) :
    ExpandsPositivity U w N μ₀ θ := by
  intro z r hr hz t ht hN hμ
  have h2 : ball z (r / 2) ⊆ U := (ball_subset_ball (by linarith)).trans hz
  have h4 : ball z (r / 4) ⊆ U := (ball_subset_ball (by linarith)).trans hz
  have he : volume {y | y ∈ ball z (r / 2) ∧ t ≤ w y} =
      volume {y | y ∈ ball z (r / 2) ∧ t ≤ v y} := by
    refine measure_congr ?_
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1
      (ae_restrict_of_ae_restrict_of_subset h2 hvw)] with y hy
    exact and_congr_right fun hyb ↦ by rw [hy hyb]
  filter_upwards [h z r hr hz t ht hN (hμ.trans_eq he),
    ae_restrict_of_ae_restrict_of_subset h4 hvw] with y h5 h6
  rwa [← h6]

/-- The property under an affine change of variables and multiplication by a positive number. -/
theorem comp_affine (h : ExpandsPositivity U v N μ₀ θ) (a : E) {ℓ c : ℝ} (hℓ : 0 < ℓ)
    (hc : 0 < c) :
    ExpandsPositivity ((fun y ↦ a + ℓ • y) ⁻¹' U) (fun y ↦ c * v (a + ℓ • y)) (c * N) μ₀ θ := by
  intro z r hr hz t ht hN hμ
  have hpre (ρ : ℝ) : (fun y ↦ a + ℓ • y) ⁻¹' ball (a + ℓ • z) (ℓ * ρ) = ball z ρ :=
    preimage_affine_ball a z hℓ ρ
  have hsurj : Function.Surjective fun y : E ↦ a + ℓ • y := fun y ↦
    ⟨ℓ⁻¹ • (y - a), by simp [smul_smul, hℓ.ne']⟩
  have hball : ball (a + ℓ • z) (ℓ * r) ⊆ U := by
    rw [← hpre] at hz
    exact (hsurj.preimage_subset_preimage_iff).1 hz
  have hset : {y | y ∈ ball z (r / 2) ∧ t ≤ c * v (a + ℓ • y)} = (fun y ↦ a + ℓ • y) ⁻¹'
      {y | y ∈ ball (a + ℓ • z) (ℓ * r / 2) ∧ c⁻¹ * t ≤ v y} := by
    ext y
    rw [mul_div_assoc, mem_ofPred_eq, ← hpre (r / 2)]
    exact and_congr_right fun _ ↦ (inv_mul_le_iff₀ hc).symm
  have hp : 0 < ENNReal.ofReal (ℓ ^ (-(d : ℝ))) := ENNReal.ofReal_pos.2 (by positivity)
  have key := h (a + ℓ • z) (ℓ * r) (by positivity) hball (c⁻¹ * t) (by positivity)
    (by rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]; exact hN) (by
      rw [hset, ← hpre (r / 2), volume_preimage_affine a hℓ, volume_preimage_affine a hℓ,
        mul_left_comm] at hμ
      rw [mul_div_assoc]
      exact (ENNReal.mul_le_mul_iff_right hp.ne' ENNReal.ofReal_ne_top).1
        (by rwa [mul_div_assoc] at hμ))
  have hq : QuasiMeasurePreserving (fun y : E ↦ a + ℓ • y)
      (volume.restrict (ball z (r / 4))) (volume.restrict (ball (a + ℓ • z) (ℓ * r / 4))) := by
    refine ⟨(measurableEmbedding_affine a hℓ.ne').measurable.aemeasurable, ?_⟩
    rw [← hpre (r / 4), map_restrict_preimage_affine volume a hℓ, mul_div_assoc]
    exact Measure.smul_absolutelyContinuous
  filter_upwards [hq.ae key] with y hy
  have := mul_le_mul_of_nonneg_left hy hc.le
  calc θ * t = c * (θ * (c⁻¹ * t)) := by field_simp
    _ ≤ _ := this

end ExpandsPositivity

/-! ### The estimate on a cube -/

/-- **The point estimate on a cube**: if `w ≤ t` on a part of positive measure of a set `P` close to
the cube, then `w ≤ (2/θ) t` on half of the cube. -/
private theorem half_measure_cube_le {U P : Set E} {w : E → ℝ} {N θ t : ℝ} {k : ℕ}
    {m : Fin d → ℤ} (hθ : 0 < θ) (h : ExpandsPositivity U w N (positivityFraction d) θ)
    (hP : P ⊆ ball (dyadicCenter k m) ((2 * d + 1) * (2 ^ k)⁻¹))
    (hU : ball (dyadicCenter k m) (4 * ((2 * d + 1) * (2 ^ k)⁻¹)) ⊆ U) (ht : 0 < t)
    (hN : N ≤ 2 / θ * t) (hpos : 0 < volume {x | x ∈ P ∧ w x ≤ t}) :
    ENNReal.ofReal (1 / 2) * volume (dyadicCube k m) ≤
      volume {y | y ∈ dyadicCube k m ∧ w y ≤ 2 / θ * t} := by
  by_contra hcon
  rw [not_le] at hcon
  set s : ℝ := (2 ^ k)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  set c := dyadicCenter k m
  set Q := dyadicCube k m
  have hω := volume_real_ball_pos d
  set ω := volume.real (ball (0 : E) 1)
  have hQv : volume Q = ENNReal.ofReal (s ^ d) := volume_dyadicCube k m
  -- `w > (2/θ) t` on half of the cube
  have hhalf : ENNReal.ofReal (1 / 2) * volume Q ≤ volume {y | y ∈ Q ∧ 2 / θ * t ≤ w y} := by
    by_contra hcon'
    rw [not_le] at hcon'
    have h1 : volume Q ≤ volume {y | y ∈ Q ∧ w y ≤ 2 / θ * t} +
        volume {y | y ∈ Q ∧ 2 / θ * t ≤ w y} :=
      (measure_mono fun y hy ↦ (le_total (w y) (2 / θ * t)).elim (fun h ↦ Or.inl ⟨hy, h⟩)
        fun h ↦ Or.inr ⟨hy, h⟩).trans (measure_union_le _ _)
    have h2 := h1.trans_lt (ENNReal.add_lt_add hcon hcon')
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at h2
    norm_num at h2
  -- the cube is a fraction of the ball
  have hQb : Q ⊆ ball c (4 * ((2 * d + 1) * s) / 2) := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm]
    refine (norm_sub_le_of_mem_dyadicCube hy (dyadicCenter_mem k m)).trans_lt ?_
    rw [← hs]
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hfrac : ENNReal.ofReal (positivityFraction d) * volume (ball c (4 * ((2 * d + 1) * s) / 2)) ≤
      volume {y | y ∈ ball c (4 * ((2 * d + 1) * s) / 2) ∧ 2 / θ * t ≤ w y} := by
    refine le_trans ?_ (hhalf.trans (measure_mono fun y hy ↦ ⟨hQb hy.1, hy.2⟩))
    rw [hQv, volume_ball_eq _ (by positivity), ← ENNReal.ofReal_mul positivityFraction_pos.le,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc positivityFraction d * ((4 * ((2 * d + 1) * s) / 2) ^ d * ω)
        ≤ 1 / (2 * ((4 * d + 2) ^ d * ω)) * ((4 * ((2 * d + 1) * s) / 2) ^ d * ω) := by
          gcongr
          exact min_le_left _ _
      _ = 1 / 2 * s ^ d := by
          rw [show 4 * ((2 * (d : ℝ) + 1) * s) / 2 = (4 * d + 2) * s by ring, mul_pow]
          field_simp
  have key := h c (4 * ((2 * d + 1) * s)) (by positivity) hU (2 / θ * t) (by positivity) hN hfrac
  rw [mul_div_cancel_left₀ _ (four_ne_zero' ℝ)] at key
  -- hence `w ≥ 2 t` on `P`
  refine hpos.ne' (measure_mono_null (fun y hy ↦ ?_)
    (ae_iff.1 ((ae_restrict_iff' measurableSet_ball).1 key)))
  intro hy'
  have h1 := hy' (hP hy.1)
  have h2 : θ * (2 / θ * t) = 2 * t := by field_simp
  linarith [hy.2]

variable (d) in
/-- **The `L^ε` estimate on the unit cube**, for a function with a level `w ≤ 1` of positive
measure. -/
private theorem exists_lintegral_unitCube_le {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧ ∀ (w : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℝ),
      Measurable w → N ≤ 1 →
      ExpandsPositivity (ball (unitCenter d) (9 * d + 4)) w N (positivityFraction d) θ →
      0 < volume {y | y ∈ (euclideanUnitCube d).top ∧ w y ≤ 1} →
      ∫⁻ y in (euclideanUnitCube d).top, ENNReal.ofReal (max (w y) 1 ^ ε) ≤ ENNReal.ofReal C := by
  have hM : 1 < 2 / θ := (one_lt_div hθ).2 (by linarith)
  obtain ⟨ε, C, hε, hC, hdist⟩ := measure_gt_le_rpow (X := EuclideanSpace ℝ (Fin d))
    (μ := volume) hM (one_half_pos (α := ℝ)) one_half_lt_one
  obtain ⟨C', hC', hcake⟩ := setLIntegral_rpow_le_of_measure_gt_le
    (X := EuclideanSpace ℝ (Fin d)) (μ := volume) hε hC
  refine ⟨min (ε / 2) 1, C', lt_min (by positivity) one_pos, min_le_right _ _, hC',
    fun w N hw hN h hpos ↦ ?_⟩
  set D := euclideanUnitCube d
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hvol : volume D.top = 1 := by
    change volume (dyadicCube 0 0) = 1
    simp [volume_dyadicCube]
  -- the estimate for `max w 1` on a cube, from the estimate for `w`
  have hest {k : ℕ} {m : Fin d → ℤ} {P : Set E} (hm : dyadicCube k m ⊆ D.top)
      (hP : P ⊆ ball (dyadicCenter k m) ((2 * d + 1) * (2 ^ k)⁻¹)) {t : ℝ} (ht : 1 ≤ t)
      (hP' : 0 < volume {x | x ∈ P ∧ w x ≤ t}) :
      ENNReal.ofReal (1 / 2) * volume (dyadicCube k m) ≤
        volume {y | y ∈ dyadicCube k m ∧ max (w y) 1 ≤ 2 / θ * t} := by
    have hs1 : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have hMt : 1 ≤ 2 / θ * t := one_le_mul_of_one_le_of_one_le hM.le ht
    have hc : dist (dyadicCenter k m) (unitCenter d) ≤ d := by
      rw [dist_eq_norm]
      simpa using norm_sub_le_of_mem_dyadicCube (hm (dyadicCenter_mem k m)) (dyadicCenter_mem 0 0)
    have hU : ball (dyadicCenter k m) (4 * ((2 * d + 1) * (2 ^ k)⁻¹)) ⊆
        ball (unitCenter d) (9 * d + 4) := by
      refine ball_subset_ball' ?_
      have := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ 2 * (d : ℝ) + 1)
      linarith
    refine (half_measure_cube_le hθ h hP hU (by linarith) (hN.trans hMt) hP').trans_eq ?_
    congr 1
    ext y
    exact and_congr_right fun _ ↦ ⟨fun h ↦ max_le h hMt, fun h ↦ (le_max_left _ _).trans h⟩
  have hpt : DyadicPointEstimate D (fun y ↦ max (w y) 1) (2 / θ) (1 / 2) := by
    intro k Q hQ t ht hpos'
    have hP := D.parent_mem k Q hQ
    have hQP := D.subset_parent k Q hQ
    have hQtop := D.subset_top hQ
    have ht1 : 1 ≤ t := by
      obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hpos'.ne'
      exact (le_max_right _ _).trans hy.2
    obtain ⟨m, -, rfl⟩ := hQ
    obtain ⟨m', -, hP'⟩ := hP
    refine hest hQtop (fun y hy ↦ ?_) ht1 (hpos'.trans_le (measure_mono fun y hy ↦
      ⟨hy.1, (le_max_left _ _).trans hy.2⟩))
    have hy' : y ∈ dyadicCube k m' := hP' ▸ hy
    have hc' : dyadicCenter (k + 1) m ∈ dyadicCube k m' := hP' ▸ hQP (dyadicCenter_mem _ m)
    rw [mem_ball, dist_eq_norm]
    refine (norm_sub_le_of_mem_dyadicCube hy' hc').trans_lt ?_
    have hs : ((2 : ℝ) ^ k)⁻¹ = 2 * (2 ^ (k + 1))⁻¹ := by
      rw [pow_succ]
      field_simp
    have hs0 : (0 : ℝ) < (2 ^ (k + 1))⁻¹ := by positivity
    rw [hs]
    linarith
  have htop : ENNReal.ofReal (1 / 2) * volume D.top ≤
      volume {y | y ∈ D.top ∧ max (w y) 1 ≤ 2 / θ} := by
    have := hest (k := 0) (m := 0) (P := D.top) subset_rfl (fun y hy ↦ by
      rw [mem_ball, dist_eq_norm]
      refine (norm_sub_le_of_mem_dyadicCube hy (dyadicCenter_mem 0 0)).trans_lt ?_
      norm_num
      linarith) le_rfl hpos
    rwa [mul_one] at this
  have hwm : Measurable fun y ↦ max (w y) 1 := hw.max measurable_const
  have hmain := hcake D.top _ D.measurableSet_top hwm
    (fun y _ ↦ zero_le_one.trans (le_max_right _ _)) (hdist D _ hwm hpt htop)
  rw [hvol, mul_one] at hmain
  refine (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_).trans hmain
  exact Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) (min_le_left _ _)

variable (d) in
/-- **The `L^ε` estimate on a small ball**: if `v ≤ t` on a part of positive measure of `B_ρ(z)`,
then `∫_{B_ρ(z)} v^ε ≤ C t^ε |B_ρ(z)|`, for `v` with expansion of positivity on a larger ball. -/
private theorem exists_lintegral_ball_le {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧ ∀ (z : EuclideanSpace ℝ (Fin d)) (ρ : ℝ), 0 < ρ →
      ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℝ),
      AEMeasurable v (volume.restrict (ball z (2 * (9 * d + 4) * ρ))) →
      (∀ᵐ y ∂volume.restrict (ball z ρ), 0 ≤ v y) →
      ExpandsPositivity (ball z (2 * (9 * d + 4) * ρ)) v N (positivityFraction d) θ →
      ∀ t, 0 < t → N ≤ t → 0 < volume {y | y ∈ ball z ρ ∧ v y ≤ t} →
      ∫⁻ y in ball z ρ, ENNReal.ofReal (v y ^ ε) ≤
        ENNReal.ofReal (C * t ^ ε) * volume (ball z ρ) := by
  obtain ⟨ε, C, hε, hε1, hC, hcube⟩ := exists_lintegral_unitCube_le d hθ hθ1
  have hω := volume_real_ball_pos d
  set ω := volume.real (ball (0 : E) 1)
  refine ⟨ε, 2 ^ d * C / ω, hε, hε1, by positivity, fun z ρ hρ v N hv hv0 h t ht hNt hpos ↦ ?_⟩
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- a measurable representative and the change of variables `y ↦ a + 2ρ y`
  set U := ball z (2 * (9 * d + 4) * ρ) with hU
  have hsub : ball z ρ ⊆ U := ball_subset_ball (by nlinarith)
  set v' := hv.mk v
  have hvv' : v =ᵐ[volume.restrict U] v' := hv.ae_eq_mk
  have hvv := ae_restrict_of_ae_restrict_of_subset hsub hvv'
  set a : E := z - (2 * ρ) • unitCenter d with ha
  have hℓ : 0 < 2 * ρ := by positivity
  have haz : a + (2 * ρ) • unitCenter d = z := sub_add_cancel _ _
  have hpre (s : ℝ) : (fun y ↦ a + (2 * ρ) • y) ⁻¹' ball z (2 * ρ * s) = ball (unitCenter d) s := by
    have := preimage_affine_ball a (unitCenter d) hℓ s
    rwa [haz] at this
  have hρ2 : ball z ρ = ball z (2 * ρ * (1 / 2)) := by congr 1; ring
  have htop : ball (unitCenter d) (1 / 2) ⊆ (euclideanUnitCube d).top := by
    have := ball_dyadicCenter_subset (d := d) 0 0
    rwa [pow_zero, inv_one] at this
  set w : E → ℝ := fun y ↦ t⁻¹ * v' (a + (2 * ρ) • y) with hw
  have hwm : Measurable w :=
    (hv.measurable_mk.comp (measurableEmbedding_affine a hℓ.ne').measurable).const_mul _
  have hexp : ExpandsPositivity (ball (unitCenter d) (9 * d + 4)) w (t⁻¹ * N)
      (positivityFraction d) θ := by
    have := (h.congr_ae hvv').comp_affine a hℓ (inv_pos.2 ht)
    rwa [hU, show 2 * (9 * (d : ℝ) + 4) * ρ = 2 * ρ * (9 * d + 4) by ring, hpre] at this
  have hpos' : 0 < volume {y | y ∈ (euclideanUnitCube d).top ∧ w y ≤ 1} := by
    have h1 : volume {y | y ∈ ball z ρ ∧ v y ≤ t} = volume {y | y ∈ ball z ρ ∧ v' y ≤ t} := by
      refine measure_congr ?_
      filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hvv] with y hy
      exact and_congr_right fun hyb ↦ by rw [hy hyb]
    have h2 : {y | y ∈ ball (unitCenter d) (1 / 2) ∧ w y ≤ 1} =
        (fun y ↦ a + (2 * ρ) • y) ⁻¹' {y | y ∈ ball z ρ ∧ v' y ≤ t} := by
      ext y
      rw [hρ2, mem_ofPred_eq, ← hpre (1 / 2)]
      exact and_congr_right fun _ ↦ by
        rw [hw]
        dsimp only
        rw [inv_mul_le_one₀ ht]
    have h3 : {y | y ∈ ball (unitCenter d) (1 / 2) ∧ w y ≤ 1} ⊆
        {y | y ∈ (euclideanUnitCube d).top ∧ w y ≤ 1} := fun y hy ↦ ⟨htop hy.1, hy.2⟩
    refine lt_of_lt_of_le ?_ (measure_mono h3)
    rw [h2, volume_preimage_affine a hℓ, ← h1]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hpos.ne'
  have key := hcube w _ hwm (by rw [inv_mul_le_one₀ ht]; exact hNt) hexp hpos'
  calc ∫⁻ y in ball z ρ, ENNReal.ofReal (v y ^ ε)
      = ∫⁻ y in ball z ρ, ENNReal.ofReal (max (v' y) 0 ^ ε) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hvv, hv0] with y h1 h2
        rw [← h1, max_eq_left h2]
    _ = ENNReal.ofReal ((2 * ρ) ^ d) * ∫⁻ y in ball (unitCenter d) (1 / 2),
          ENNReal.ofReal (max (v' (a + (2 * ρ) • y)) 0 ^ ε) := by
        rw [hρ2, ← haz, setLIntegral_ball_eq_comp_affine _ a (unitCenter d) hℓ]
    _ ≤ ENNReal.ofReal ((2 * ρ) ^ d) * ∫⁻ y in (euclideanUnitCube d).top,
          ENNReal.ofReal (t ^ ε) * ENNReal.ofReal (max (w y) 1 ^ ε) := by
        refine mul_le_mul' le_rfl ((lintegral_mono fun y ↦ ?_).trans (lintegral_mono_set htop))
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow ht.le (by positivity)]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hε.le)
        rw [mul_max_of_nonneg _ _ ht.le, mul_one, hw]
        dsimp only
        rw [mul_inv_cancel_left₀ ht.ne']
        exact max_le_max le_rfl ht.le
    _ ≤ ENNReal.ofReal ((2 * ρ) ^ d) * (ENNReal.ofReal (t ^ ε) * ENNReal.ofReal C) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ = _ := by
        rw [volume_ball_eq z hρ, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        rw [mul_pow]

/-! ### The weak Harnack inequality -/

/-- One step of the chain: a lower bound on `B_ρ(p)` gives a lower bound on `B_ρ(p')` for
`|p − p'| ≤ ρ`. -/
private theorem ExpandsPositivity.step {U : Set E} {v : E → ℝ} {N θ ρ T : ℝ}
    (h : ExpandsPositivity U v N (positivityFraction d) θ) (hρ : 0 < ρ) {p p' : E}
    (hp : ball p (8 * ρ) ⊆ U) (hpp : dist p' p ≤ ρ) (hT : 0 < T) (hN : N ≤ T)
    (hv : ∀ᵐ y ∂volume.restrict (ball p ρ), T ≤ v y) :
    ∀ᵐ y ∂volume.restrict (ball p' ρ), θ * T ≤ v y := by
  have key := h p (8 * ρ) (by positivity) hp T hT hN (by
    have h1 : volume (ball p ρ) ≤ volume {y | y ∈ ball p (8 * ρ / 2) ∧ T ≤ v y} := by
      refine measure_mono_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hv] with y hy hyb
      exact ⟨ball_subset_ball (by linarith) hyb, hy hyb⟩
    refine le_trans ?_ h1
    rw [volume_ball_eq _ (by positivity), volume_ball_eq _ hρ,
      ← ENNReal.ofReal_mul positivityFraction_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc positivityFraction d * ((8 * ρ / 2) ^ d * volume.real (ball (0 : E) 1))
        ≤ (1 / 4) ^ d * ((8 * ρ / 2) ^ d * volume.real (ball (0 : E) 1)) := by
          gcongr
          exact min_le_right _ _
      _ = ρ ^ d * volume.real (ball (0 : E) 1) := by
          rw [← mul_assoc, ← mul_pow]
          congr 2
          ring)
  exact ae_restrict_of_ae_restrict_of_subset (ball_subset_ball' (by linarith)) key

variable (d) in
/-- **The weak Harnack inequality from expansion of positivity**: for `v ≥ 0` on `B_R(x)` with
expansion of positivity at the levels `t ≥ N`, and for every `σ < 1`,
`(⨍_{B_{σR}(x)} v^ε)^{1/ε} ≤ C (v(y) + N)` for almost every `y ∈ B_{σR}(x)`. -/
theorem exists_weakHarnack_of_expandsPositivity {θ σ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
      ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℝ), 0 ≤ N →
      AEMeasurable v (volume.restrict (ball x R)) →
      (∀ᵐ y ∂volume.restrict (ball x R), 0 ≤ v y) →
      ExpandsPositivity (ball x R) v N (positivityFraction d) θ →
      ∀ᵐ y ∂volume.restrict (ball x (σ * R)),
        (⨍⁻ y' in ball x (σ * R), ENNReal.ofReal (v y' ^ ε) ∂volume) ^ (1 / ε) ≤
          ENNReal.ofReal (C * (v y + N)) := by
  obtain ⟨ε, C₁, hε, hε1, hC₁, hball⟩ := exists_lintegral_ball_le d hθ hθ1
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨C, hC, hmain⟩ := exists_weakHarnack_of_small_balls d (Λ := 2 * (9 * d + 4)) hε hC₁
    (by positivity) hθ hθ1 hσ hσ1
  refine ⟨ε, C, hε, hε1, hC, fun x R hR v N hN hv hv0 h ↦ hmain x R hR v N hN hv0
    (fun z ρ hρ hsub ↦ ?_) fun p p' ρ hρ hsub T hpp hT hNT hv ↦ ?_⟩
  · refine hball z ρ hρ v N (hv.mono_measure (Measure.restrict_mono hsub le_rfl))
      (ae_restrict_of_ae_restrict_of_subset ((ball_subset_ball ?_).trans hsub) hv0) (h.mono hsub)
    nlinarith
  · refine h.step hρ ((ball_subset_ball ?_).trans hsub) hpp hT hNT hv
    nlinarith

end EllipticRegularity
