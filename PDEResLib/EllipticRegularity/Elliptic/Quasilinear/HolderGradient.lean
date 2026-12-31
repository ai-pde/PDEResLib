import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Holder
import PDEResLib.EllipticRegularity.Elliptic.Quasilinear.Equation
import PDEResLib.EllipticRegularity.Foundations.Geometry.QuadraticMean
import PDEResLib.Toolkit.FunctionSpaces.Holder.AlmostEverywhereLimits
import PDEResLib.Toolkit.FunctionSpaces.Holder.LocalHolder
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.DifferenceQuotients.SegmentAverage
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.ContDiff
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.Gluing

/-!
# Hölder continuity of the gradient for quasilinear equations
 Weak solutions of `−∇·a(∇u) = f` with a uniformly elliptic flux of class `C¹` and `f ∈ L^s`, `s >
d`, have a Hölder continuous gradient. The difference quotients of `u` solve linear equations with
bounded measurable coefficients, so that the De Giorgi–Nash theorem bounds their Hölder norms
uniformly in the step. No regularity of the coefficients is used: they depend on `∇u`, about which
nothing is known at this stage.

## Main definitions

* `gradientDataNorm Ω f u s x₀ R`: the quantity
  `(⨍_{B_R} |∇u|²)^{1/2} + R^{1 − d/s} ‖f‖_{L^s(B_R)}` which bounds the gradient.

## Main results

* `exists_contDiffOn_of_isQuasilinearSolution`: the interior `C^{1,α}` estimate.
* `exists_locally_contDiffHolderOn_one_of_isQuasilinearSolution`: solutions are in `C^{1,α}_loc`,
  with an exponent depending only on the dimension, on `s` and on the ellipticity constants.

## References

* E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali multipli
  regolari*, Mem. Accad. Sci. Torino, 1957.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 13.
-/

open MeasureTheory TopologicalSpace Set Metric Filter Module
open scoped ENNReal NNReal Topology ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ+} {s : ℝ≥0} {Ω : Opens (𝔼 d)} {a : (𝔼 d) → 𝔼 d} {f u : (𝔼 d) → ℝ} {lam Lam : ℝ}
  {x₀ : 𝔼 d} {R : ℝ}

/-- The size `(⨍_{B_R} |∇u|²)^{1/2} + R^{1 − d/s} ‖f‖_{L^s(B_R)}` of the gradient and the data. -/
def gradientDataNorm (Ω : Opens (𝔼 d)) (f u : (𝔼 d) → ℝ) (s : ℝ≥0) (x₀ : 𝔼 d) (R : ℝ) : ℝ :=
  √(⨍ y in ball x₀ R, ‖weakFDeriv volume Ω u y‖ ^ 2) +
    R ^ (1 - (d : ℝ) / s) * (eLpNorm f s (volume.restrict (ball x₀ R))).toReal

/-- The size of the gradient and the data is nonnegative. -/
theorem gradientDataNorm_nonneg (hR : 0 ≤ R) : 0 ≤ gradientDataNorm Ω f u s x₀ R := by
  unfold gradientDataNorm
  positivity

/-! ### The uniform estimate of the difference quotients -/

/-- The segments of a short step from the ball of half the radius stay in the ball. -/
private theorem add_smul_mem_ball {v x : 𝔼 d} {r : ℝ} (hr : |r| * ‖v‖ ≤ R / 2)
    (hx : x ∈ ball x₀ (R / 2)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : x + t • r • v ∈ ball x₀ R := by
  have h1 : ‖t • r • v‖ ≤ R / 2 := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (by positivity) ht.2).trans hr
  rw [mem_ball, dist_eq_norm] at hx ⊢
  calc ‖x + t • r • v - x₀‖ = ‖(x - x₀) + t • r • v‖ := by congr 1; abel
    _ ≤ ‖x - x₀‖ + ‖t • r • v‖ := norm_add_le _ _
    _ < R := by linarith

/-- The size of the difference quotients and of the data in their equation, for solutions on a
ball. -/
private theorem diffQuot_data_le (hR : 0 < R) (hs1 : 1 ≤ s) (hds : (d : ℝ) < s)
    (hu : MemWkp volume ⟨ball x₀ R, isOpen_ball⟩ 2 1 u)
    (hf : MemLp f s (volume.restrict (ball x₀ R))) {v : 𝔼 d} {r : ℝ} (hr : |r| * ‖v‖ ≤ R / 2) :
    MemLp (fun x ↦ -(segmentAverage (r • v) f x • v)) s (volume.restrict (ball x₀ (R / 2))) ∧
      ((⨍⁻ y in ball x₀ (R / 2), ENNReal.ofReal (|diffQuot r v u y| ^ (2 : ℝ))) ^
        (1 / (2 : ℝ))).toReal +
        dataNorm 0 (fun x ↦ -(segmentAverage (r • v) f x • v)) s s x₀ (R / 2) ≤
      √(2 ^ (d : ℕ)) * ‖v‖ * gradientDataNorm ⟨ball x₀ R, isOpen_ball⟩ f u s x₀ R := by
  set U : Opens (𝔼 d) := ⟨ball x₀ R, isOpen_ball⟩ with hU
  have hseg : ∀ x ∈ ball x₀ (R / 2), ∀ t ∈ Icc (0 : ℝ) 1, x + t • r • v ∈ ball x₀ R :=
    fun x hx t ht ↦ add_smul_mem_ball hr hx ht
  have hs1' : (1 : ℝ≥0∞) ≤ s := by exact_mod_cast hs1
  have hR2 : 0 < R / 2 := by positivity
  have hav := hf.segmentAverage measurableSet_ball measurableSet_ball hseg hs1' ENNReal.coe_ne_top
  have hav' := eLpNorm_segmentAverage_le measurableSet_ball measurableSet_ball
    hf.aestronglyMeasurable hseg hs1' ENNReal.coe_ne_top
  have hF : MemLp (fun x ↦ -(segmentAverage (r • v) f x • v)) s
      (volume.restrict (ball x₀ (R / 2))) :=
    ((ContinuousLinearMap.toSpanSingleton ℝ v).comp_memLp' hav).neg
  refine ⟨hF, ?_⟩
  have hD := hu.memLp_weakFDeriv le_rfl
  have hw : MemLp (diffQuot r v u) 2 (volume.restrict (ball x₀ (R / 2))) :=
    (memWkp_diffQuot (T := ⟨ball x₀ (R / 2), isOpen_ball⟩) hu
      (ball_subset_ball (half_le_self hR.le)) fun x hx ↦ by
        have h1 := hseg x hx 1 (by simp)
        rwa [one_smul] at h1).1.memLp
  -- the difference quotient
  have h1 : eLpNorm (diffQuot r v u) 2 (volume.restrict (ball x₀ (R / 2))) ≤
      ENNReal.ofReal ‖v‖ * eLpNorm (weakFDeriv volume U u) 2 (volume.restrict (ball x₀ R)) := by
    refine (hu.eLpNorm_slope_le le_rfl one_le_two hseg).trans ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((ContinuousLinearMap.apply ℝ ℝ v).comp_memLp' hD).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_) 2
    exact ((weakFDeriv volume U u x).le_opNorm v).trans_eq (mul_comm _ _)
  have h2 := sqrt_setAverage_norm_sq_le_of_eLpNorm_le hR2 hR (norm_nonneg v) hw hD h1
  rw [toReal_setLAverage_rpow_eq_sqrt hw.aestronglyMeasurable]
  have h3 : R / (R / 2) = 2 := by field_simp
  rw [h3, finrank_euclideanSpace_fin] at h2
  -- the data
  have h4 : (eLpNorm (fun x ↦ -(segmentAverage (r • v) f x • v)) s
      (volume.restrict (ball x₀ (R / 2)))).toReal ≤
      ‖v‖ * (eLpNorm f s (volume.restrict (ball x₀ R))).toReal := by
    have h5 : eLpNorm (fun x ↦ -(segmentAverage (r • v) f x • v)) s
        (volume.restrict (ball x₀ (R / 2))) ≤
        ENNReal.ofReal ‖v‖ * eLpNorm f s (volume.restrict (ball x₀ R)) := by
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hF.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_) s).trans (mul_le_mul_right hav' _)
      rw [norm_neg, norm_smul, mul_comm]
    have h6 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hf.eLpNorm_lt_top.ne) h5
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg v)] at h6
  have hs0 : (0 : ℝ) < s := (Nat.cast_nonneg _).trans_lt hds
  have h7 : (R / 2) ^ (1 - (d : ℝ) / s) ≤ R ^ (1 - (d : ℝ) / s) :=
    Real.rpow_le_rpow hR2.le (by linarith) (by rw [sub_nonneg, div_le_one hs0]; exact hds.le)
  have h8 : 1 ≤ √(2 ^ (d : ℕ)) := Real.one_le_sqrt.2 (one_le_pow₀ one_le_two)
  rw [dataNorm, gradientDataNorm]
  simp only [eLpNorm_zero, ENNReal.toReal_zero, mul_zero, add_zero]
  have h9 : (R / 2) ^ (1 - (d : ℝ) / s) * (eLpNorm (fun x ↦ -(segmentAverage (r • v) f x • v)) s
      (volume.restrict (ball x₀ (R / 2)))).toReal ≤ √(2 ^ (d : ℕ)) * ‖v‖ *
        (R ^ (1 - (d : ℝ) / s) * (eLpNorm f s (volume.restrict (ball x₀ R))).toReal) := by
    calc _ ≤ R ^ (1 - (d : ℝ) / s) *
          (‖v‖ * (eLpNorm f s (volume.restrict (ball x₀ R))).toReal) := by gcongr
      _ ≤ √(2 ^ (d : ℕ)) * (R ^ (1 - (d : ℝ) / s) *
          (‖v‖ * (eLpNorm f s (volume.restrict (ball x₀ R))).toReal)) :=
        le_mul_of_one_le_left (by positivity) h8
      _ = _ := by ring
  rw [mul_add]
  refine add_le_add (h2.trans_eq (by ring)) h9

/-- **The Hölder estimate for the directional derivatives**, for solutions on a ball. -/
private theorem exists_holder_representative_ball (d : ℕ+) {s : ℝ≥0} (hs : 2 ≤ s)
    (hds : (d : ℝ) < s) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (a : (𝔼 d) → 𝔼 d) (f u : (𝔼 d) → ℝ) (x₀ : 𝔼 d) (R : ℝ),
      0 < R → IsQuasilinearSolution ⟨ball x₀ R, isOpen_ball⟩ a f u → IsEllipticFlux lam Lam a →
      MemLp f s (volume.restrict (ball x₀ R)) → ∀ v : 𝔼 d, ∃ g : (𝔼 d) → ℝ,
        (fun x ↦ weakFDeriv volume ⟨ball x₀ R, isOpen_ball⟩ u x v)
          =ᵐ[volume.restrict (ball x₀ (R / 8))] g ∧
        ∀ x ∈ ball x₀ (R / 8), ∀ y ∈ ball x₀ (R / 8), ‖g x - g y‖ ≤ C * (dist x y / R) ^ α *
          gradientDataNorm ⟨ball x₀ R, isOpen_ball⟩ f u s x₀ R * ‖v‖ := by
  have hs1 : 1 < s := one_lt_two.trans_le hs
  obtain ⟨α, C, hα, hC, hrep⟩ := exists_holder_representative_of_isWeakSolution_of_data d hs1
    (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℕ))] : (d : ℝ) < 2 * s) hs hds hlam Lam 0
  refine ⟨α, C * 2 ^ α * √(2 ^ (d : ℕ)), hα, by positivity,
    fun a f u x₀ R hR h ha hf v ↦ ?_⟩
  set U : Opens (𝔼 d) := ⟨ball x₀ R, isOpen_ball⟩ with hU
  set T : Opens (𝔼 d) := ⟨ball x₀ (R / 2), isOpen_ball⟩ with hT
  set N := gradientDataNorm U f u s x₀ R
  have hN : 0 ≤ N := gradientDataNorm_nonneg hR.le
  have hs1' : (1 : ℝ≥0∞) ≤ s := by exact_mod_cast hs1.le
  -- the steps of the difference quotients
  set δ := R / (2 * (‖v‖ + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδv : δ * ‖v‖ ≤ R / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg v]
  set r : ℕ → ℝ := fun n ↦ δ * (1 / ((n : ℝ) + 1)) with hr
  have hr1 : ∀ n, r n ≠ 0 := fun n ↦ by positivity
  have hrδ : ∀ n, |r n| ≤ δ := fun n ↦ by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right hδ0.le (div_le_one_of_le₀ (by simp) (by positivity))
  have hr0 : Tendsto r atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ,
      .of_forall hr1⟩
  have hrv : ∀ n, |r n| * ‖v‖ ≤ R / 2 := fun n ↦
    (mul_le_mul_of_nonneg_right (hrδ n) (norm_nonneg v)).trans hδv
  -- Hölder continuous representatives of the difference quotients
  have hw : ∀ n, ∃ w : (𝔼 d) → ℝ, diffQuot (r n) v u =ᵐ[volume.restrict (ball x₀ (R / 8))] w ∧
      ∀ x ∈ ball x₀ (R / 8), ∀ y ∈ ball x₀ (R / 8), ‖w x - w y‖ ≤
        C * 2 ^ α * √(2 ^ (d : ℕ)) / R ^ α * N * ‖v‖ * dist x y ^ α := fun n ↦ by
    have hseg : ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, x + t • r n • v ∈ U :=
      fun x hx t ht ↦ add_smul_mem_ball (hrv n) hx ht
    obtain ⟨hF, hle⟩ := diffQuot_data_le hR hs1.le hds h.1 hf (hrv n)
    have hfT : LocallyIntegrableOn (segmentAverage (r n • v) f) T :=
      locallyIntegrableOn_of_memLp (Ω := T) (hf.segmentAverage measurableSet_ball
        measurableSet_ball hseg hs1' ENNReal.coe_ne_top) hs1'
    have hm := (memLp_weakGrad h.1).aestronglyMeasurable
    have hsol := h.isWeakSolution_diffQuot ha (locallyIntegrableOn_of_memLp (Ω := U) hf hs1')
      (hr1 n) hseg hfT
    have hTU : T ≤ U := ball_subset_ball (half_le_self hR.le)
    have hT1 : (T : Set (𝔼 d)) ⊆ (· + r n • v) ⁻¹' U := fun x hx ↦ by
      simpa using hseg x hx 1 (by simp)
    have hA := ha.isEllipticCoeff (Ω := T) (hm.mono_measure (Measure.restrict_mono hTU le_rfl))
      ((hm.comp_measurePreserving ((measurePreserving_add_right volume
        (r n • v)).restrict_preimage U.isOpen.measurableSet)).mono_measure
          (Measure.restrict_mono hT1 le_rfl))
    obtain ⟨w, hw, hwh⟩ := hrep T _ 0 _ 0 _ 0 hsol hA aestronglyMeasurable_zero
      (ae_of_all _ fun x ↦ by simp) le_rfl x₀ (R / 2) (by positivity) subset_rfl (by simp)
      MemLp.zero hF
    have h8 : R / 2 / 4 = R / 8 := by ring
    rw [h8] at hw hwh
    refine ⟨w, hw, fun x hx y hy ↦ (hwh x hx y hy).trans ?_⟩
    have h9 : (dist x y / (R / 2)) ^ α = 2 ^ α / R ^ α * dist x y ^ α := by
      rw [show dist x y / (R / 2) = 2 / R * dist x y by field_simp,
        Real.mul_rpow (by positivity) dist_nonneg, Real.div_rpow two_pos.le hR.le]
    rw [h9]
    calc _ ≤ C * (2 ^ α / R ^ α * dist x y ^ α) * (√(2 ^ (d : ℕ)) * ‖v‖ * N) := by gcongr
      _ = _ := by ring
  choose w hw hwh using hw
  -- convergence almost everywhere along a subsequence
  have hlim := (h.1.tendsto_eLpNorm_slope_sub le_rfl one_le_two ENNReal.ofNat_ne_top v
    (A := ball x₀ (R / 2)) hδ0 fun x hx t ht ↦ by
      have h1 : |t| * ‖v‖ ≤ R / 2 :=
        (mul_le_mul_of_nonneg_right (abs_le.2 ht) (norm_nonneg v)).trans hδv
      have h2 := add_smul_mem_ball h1 hx (t := 1) (by simp)
      rwa [one_smul] at h2).comp hr0
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (f := fun n ↦ diffQuot (r n) v u) (g := fun x ↦ weakFDeriv volume U u x v)
    hlim).exists_seq_tendsto_ae
  have h88 : ball x₀ (R / 8) ⊆ ball x₀ (R / 2) := ball_subset_ball (by linarith)
  have hns' : ∀ᵐ x ∂volume.restrict (ball x₀ (R / 8)),
      Tendsto (fun n ↦ w (ns n) x) atTop (𝓝 (weakFDeriv volume U u x v)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset h88 hns, ae_all_iff.2 hw] with x h1 h2
    simpa only [← h2] using h1
  obtain ⟨g, hg, hgh⟩ := exists_holder_representative_of_tendsto_ae isOpen_ball hα
    (fun n ↦ hwh (ns n)) hns'
  refine ⟨g, hg, fun x hx y hy ↦ (hgh x hx y hy).trans_eq ?_⟩
  rw [Real.div_rpow dist_nonneg hR.le]
  ring

/-! ### The interior estimate -/

/-- A function with the increments of a Hölder continuous function is continuous. -/
private theorem continuousOn_of_norm_sub_le {G : Type*} [NormedAddCommGroup G] {k : (𝔼 d) → G}
    {U : Set (𝔼 d)} {K R α : ℝ} (hα : 0 < α)
    (h : ∀ x ∈ U, ∀ y ∈ U, ‖k x - k y‖ ≤ K * (dist x y / R) ^ α) : ContinuousOn k U := by
  intro x hx
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun y hy ↦ h y hy x hx) ?_)
  have h1 : Continuous fun y ↦ K * (dist y x / R) ^ α :=
    ((((continuous_id.dist continuous_const).div_const R).rpow_const
      fun _ ↦ .inr hα.le)).const_mul K
  simpa [Real.zero_rpow hα.ne'] using (h1.tendsto x).mono_left (nhdsWithin_le_nhds (s := U))

/-- The weak differential of a function in `H¹` in the standard basis. -/
private theorem clm_eq_sum (L : (𝔼 d) →L[ℝ] ℝ) :
    L = ∑ i, L (EuclideanSpace.basisFun (Fin d) ℝ i) •
      innerSL ℝ (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  ext v
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    innerSL_apply_apply, smul_eq_mul, OrthonormalBasis.repr_apply_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **A Hölder continuous representative of the gradient**, for solutions on a ball. -/
private theorem exists_holder_representative_weakFDeriv_ball (d : ℕ+) {s : ℝ≥0} (hs : 2 ≤ s)
    (hds : (d : ℝ) < s) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧ ∀ (a : (𝔼 d) → 𝔼 d) (f u : (𝔼 d) → ℝ) (x₀ : 𝔼 d) (R : ℝ),
      0 < R → IsQuasilinearSolution ⟨ball x₀ R, isOpen_ball⟩ a f u → IsEllipticFlux lam Lam a →
      MemLp f s (volume.restrict (ball x₀ R)) → ∃ G : (𝔼 d) → (𝔼 d) →L[ℝ] ℝ,
        weakFDeriv volume ⟨ball x₀ R, isOpen_ball⟩ u =ᵐ[volume.restrict (ball x₀ (R / 8))] G ∧
        (∀ x ∈ ball x₀ (R / 8), ‖G x‖ ≤
          C * gradientDataNorm ⟨ball x₀ R, isOpen_ball⟩ f u s x₀ R) ∧
        ∀ x ∈ ball x₀ (R / 8), ∀ y ∈ ball x₀ (R / 8), ‖G x - G y‖ ≤ C * (dist x y / R) ^ α *
          gradientDataNorm ⟨ball x₀ R, isOpen_ball⟩ f u s x₀ R := by
  obtain ⟨α, C, hα, hC, hrep⟩ := exists_holder_representative_ball d hs hds hlam Lam
  refine ⟨min α (1 / 2), √(8 ^ (d : ℕ)) + d * C, by positivity,
    (min_le_right _ _).trans_lt (by norm_num), by positivity, fun a f u x₀ R hR h ha hf ↦ ?_⟩
  set U : Opens (𝔼 d) := ⟨ball x₀ R, isOpen_ball⟩ with hU
  set N := gradientDataNorm U f u s x₀ R with hNdef
  have hN : 0 ≤ N := gradientDataNorm_nonneg hR.le
  set b := EuclideanSpace.basisFun (Fin d) ℝ with hb
  choose g hg hgh using fun i ↦ hrep a f u x₀ R hR h ha hf (b i)
  set G : (𝔼 d) → (𝔼 d) →L[ℝ] ℝ := fun x ↦ ∑ i, g i x • innerSL ℝ (b i) with hG
  have hR8 : 0 < R / 8 := by positivity
  have hDG : weakFDeriv volume U u =ᵐ[volume.restrict (ball x₀ (R / 8))] G := by
    filter_upwards [ae_all_iff.2 hg] with x hx
    rw [clm_eq_sum (weakFDeriv volume U u x), hG]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hx i]
  have hratio : ∀ x ∈ ball x₀ (R / 8), ∀ y ∈ ball x₀ (R / 8), dist x y / R ≤ 1 := by
    intro x hx y hy
    rw [div_le_one hR]
    linarith [dist_triangle_right x y x₀, mem_ball.1 hx, mem_ball.1 hy]
  have hGh : ∀ x ∈ ball x₀ (R / 8), ∀ y ∈ ball x₀ (R / 8),
      ‖G x - G y‖ ≤ d * C * (dist x y / R) ^ min α (1 / 2) * N := fun x hx y hy ↦ by
    have h1 : ∀ i, ‖g i x • innerSL ℝ (b i) - g i y • innerSL ℝ (b i)‖ ≤
        C * (dist x y / R) ^ min α (1 / 2) * N := fun i ↦ by
      rw [← sub_smul, norm_smul, innerSL_apply_norm, b.norm_eq_one, mul_one]
      refine (hgh i x hx y hy).trans ?_
      rw [b.norm_eq_one, mul_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' (by positivity) (hratio x hx y hy)
          (by positivity : (0 : ℝ) ≤ min α (1 / 2)) (min_le_left _ _)) hC.le) hN
    calc ‖G x - G y‖ = ‖∑ i, (g i x • innerSL ℝ (b i) - g i y • innerSL ℝ (b i))‖ := by
          rw [hG, Finset.sum_sub_distrib]
      _ ≤ ∑ _i : Fin d, C * (dist x y / R) ^ min α (1 / 2) * N :=
          norm_sum_le_of_le _ fun i _ ↦ h1 i
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- the bound at one point
  have h8 : ball x₀ (R / 8) ⊆ ball x₀ R := ball_subset_ball (by linarith)
  have hD := h.1.memLp_weakFDeriv le_rfl
  have hD8 : MemLp (weakFDeriv volume U u) 2 (volume.restrict (ball x₀ (R / 8))) :=
    hD.mono_measure (Measure.restrict_mono h8 le_rfl)
  have hGL : MemLp G 2 (volume.restrict (ball x₀ (R / 8))) := hD8.ae_eq hDG
  obtain ⟨y, hy, hyG⟩ := exists_norm_le_sqrt_setAverage hR8 hGL
  have h2 : √(⨍ y in ball x₀ (R / 8), ‖G y‖ ^ 2) ≤ √(8 ^ (d : ℕ)) * N := by
    have h3 := sqrt_setAverage_norm_sq_le_of_eLpNorm_le hR8 hR zero_le_one hGL hD (by
      rw [ENNReal.ofReal_one, one_mul, ← eLpNorm_congr_ae hDG]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono h8 le_rfl))
    rw [show R / (R / 8) = 8 by field_simp, finrank_euclideanSpace_fin, one_mul] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨G, hDG, fun x hx ↦ ?_, fun x hx y hy ↦ (hGh x hx y hy).trans ?_⟩
  · have h4 : (dist x y / R) ^ min α (1 / 2) ≤ 1 :=
      Real.rpow_le_one (by positivity) (hratio x hx y hy) (by positivity)
    calc ‖G x‖ ≤ ‖G y‖ + ‖G x - G y‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ √(8 ^ (d : ℕ)) * N + d * C * 1 * N := by
          refine add_le_add (hyG.trans h2) ((hGh x hx y hy).trans ?_)
          gcongr
      _ = _ := by ring
  · gcongr
    exact le_add_of_nonneg_left (by positivity)

/-- **The interior `C^{1,α}` estimate for quasilinear equations.** Let `u` be a weak solution of
`−∇·a(∇u) = f` in `Ω ⊇ B_R(x₀)`, where `f ∈ L^s(B_R)` with `s > d`. Then `u` has a `C¹`
representative `w` on `B_{R/8}(x₀)` with `|∇w| ≤ C N` and `|∇w(x) − ∇w(y)| ≤ C (|x − y|/R)^α N`,
where `N = (⨍_{B_R} |∇u|²)^{1/2} + R^{1 − d/s} ‖f‖_{L^s(B_R)}`. The constants depend only on the
dimension, on `s` and on the ellipticity constants. -/
theorem exists_contDiffOn_of_isQuasilinearSolution (d : ℕ+) {s : ℝ≥0} (hs : 2 ≤ s)
    (hds : (d : ℝ) < s) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧ ∀ (Ω : Opens (𝔼 d)) (a : (𝔼 d) → 𝔼 d) (f u : (𝔼 d) → ℝ)
      (x₀ : 𝔼 d) (R : ℝ), 0 < R → ball x₀ R ⊆ Ω → IsQuasilinearSolution Ω a f u →
      IsEllipticFlux lam Lam a → MemLp f s (volume.restrict (ball x₀ R)) →
        ∃ w : (𝔼 d) → ℝ, u =ᵐ[volume.restrict (ball x₀ (R / 8))] w ∧
          ContDiffOn ℝ 1 w (ball x₀ (R / 8)) ∧
          (∀ x ∈ ball x₀ (R / 8), ‖fderiv ℝ w x‖ ≤ C * gradientDataNorm Ω f u s x₀ R) ∧
          ∀ x ∈ ball x₀ (R / 8), ∀ y ∈ ball x₀ (R / 8), ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤
            C * (dist x y / R) ^ α * gradientDataNorm Ω f u s x₀ R := by
  obtain ⟨α, C, hα, hα1, hC, hgrad⟩ :=
    exists_holder_representative_weakFDeriv_ball d hs hds hlam Lam
  have hs1 : 1 < s := one_lt_two.trans_le hs
  obtain ⟨β, C', hβ, hC', hrep⟩ := exists_holder_representative_of_isWeakSolution_of_data d hs1
    (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℕ))] : (d : ℝ) < 2 * s) hs hds hlam Lam 0
  refine ⟨α, C, hα, hα1, hC, fun Ω a f u x₀ R hR hRΩ h ha hf ↦ ?_⟩
  set U : Opens (𝔼 d) := ⟨ball x₀ R, isOpen_ball⟩ with hU
  set V : Opens (𝔼 d) := ⟨ball x₀ (R / 8), isOpen_ball⟩ with hV
  have hU' := h.mono (T := U) hRΩ
  have hN : gradientDataNorm U f u s x₀ R = gradientDataNorm Ω f u s x₀ R := by
    rw [gradientDataNorm, gradientDataNorm]
    congr 2
    refine average_congr ?_
    filter_upwards [weakFDeriv_ae_eq_of_le (Ω' := U) h.1 hRΩ] with x hx
    rw [hx]
  obtain ⟨G, hG, hGb, hGh⟩ := hgrad a f u x₀ R hR hU' ha hf
  rw [hN] at hGb hGh
  -- a continuous representative of the solution
  have hs1' : (1 : ℝ≥0∞) ≤ s := by exact_mod_cast hs1.le
  have hsol := hU'.isWeakSolution ha (locallyIntegrableOn_of_memLp (Ω := U) hf hs1')
  obtain ⟨w, huw, hwh⟩ := hrep U _ 0 0 f u 0 hsol (ha.isEllipticCoeff aestronglyMeasurable_const
    (memLp_weakGrad hU'.1).aestronglyMeasurable) aestronglyMeasurable_zero
    (ae_of_all _ fun x ↦ by simp) le_rfl x₀ R hR subset_rfl (by simp) hf MemLp.zero
  have h84 : ball x₀ (R / 8) ⊆ ball x₀ (R / 4) := ball_subset_ball (by linarith)
  have hwc : ContinuousOn w (ball x₀ (R / 8)) := by
    exact (continuousOn_of_norm_sub_le hβ fun x hx y hy ↦
      (hwh x hx y hy).trans_eq (mul_right_comm _ _ _)).mono h84
  have huw8 : u =ᵐ[volume.restrict (ball x₀ (R / 8))] w :=
    ae_restrict_of_ae_restrict_of_subset h84 huw
  have hGc : ContinuousOn G (ball x₀ (R / 8)) :=
    continuousOn_of_norm_sub_le hα fun x hx y hy ↦
      (hGh x hx y hy).trans_eq (mul_right_comm _ _ _)
  -- its weak differential is continuous, hence classical
  have hVU : V ≤ U := ball_subset_ball (by linarith)
  have hD : ∀ x ∈ ball x₀ (R / 8), HasFDerivAt w (G x) x := fun x hx ↦
    (((hU'.1.hasWeakFDeriv_weakFDeriv le_rfl).mono hVU).congr_ae huw8
      hG).hasFDerivAt_of_continuousOn (Ω := V) hwc hGc hx
  refine ⟨w, huw8, ?_, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have h1 : ContDiffOn ℝ (0 + 1) w (ball x₀ (R / 8)) :=
      (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).2
        ⟨fun x hx ↦ (hD x hx).differentiableAt.differentiableWithinAt, by simp,
          contDiffOn_zero.2 (hGc.congr fun x hx ↦ (hD x hx).fderiv)⟩
    simpa using h1
  · rw [(hD x hx).fderiv]
    exact hGb x hx
  · rw [(hD x hx).fderiv, (hD y hy).fderiv]
    exact hGh x hx y hy

/-- **Solutions of quasilinear equations are in `C^{1,α}_loc`.** If `f` is in `L^s` near every point
of `Ω`, where `s > d`, then every weak solution of `−∇·a(∇u) = f` in `Ω` has a representative in
`C^{1,α}_loc(Ω)`. The exponent depends only on the dimension, on `s` and on the ellipticity
constants. -/
theorem exists_locally_contDiffHolderOn_one_of_isQuasilinearSolution (d : ℕ+) {s : ℝ≥0}
    (hs : 2 ≤ s) (hds : (d : ℝ) < s) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ (Ω : Opens (𝔼 d)) (a : (𝔼 d) → 𝔼 d) (f u : (𝔼 d) → ℝ),
      IsQuasilinearSolution Ω a f u → IsEllipticFlux lam Lam a →
      (∀ x ∈ Ω, ∃ r > 0, MemLp f s (volume.restrict (ball x r))) →
        ∃ w : (𝔼 d) → ℝ, u =ᵐ[volume.restrict (Ω : Set (𝔼 d))] w ∧ ContDiffHolderOn 1 α w Ω := by
  obtain ⟨α, C, hα, hα1, hC, hest⟩ := exists_contDiffOn_of_isQuasilinearSolution d hs hds hlam Lam
  refine ⟨α, hα, hα1, fun Ω a f u h ha hf ↦ ?_⟩
  have hloc : ∀ x₀ ∈ Ω, ∃ V ⊆ (Ω : Set (𝔼 d)), IsOpen V ∧ x₀ ∈ V ∧ ∃ g : (𝔼 d) → ℝ,
      ContDiffHolderOn 1 α g V ∧ u =ᵐ[volume.restrict V] g := by
    intro x₀ hx₀
    obtain ⟨r, hr, hfr⟩ := hf x₀ hx₀
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
    set R := min r ε
    have hR : 0 < R := lt_min hr hε
    have hRΩ : ball x₀ R ⊆ Ω := (ball_subset_ball (min_le_right _ _)).trans hεΩ
    obtain ⟨w, huw, hw, -, hwh⟩ := hest Ω a f u x₀ R hR hRΩ h ha
      (hfr.mono_measure (Measure.restrict_mono (ball_subset_ball (min_le_left _ _)) le_rfl))
    refine ⟨ball x₀ (R / 8), (ball_subset_ball (by linarith)).trans hRΩ, isOpen_ball,
      mem_ball_self (by positivity), w, (contDiffHolderOn_one_iff isOpen_ball hα).2
        ⟨hw, fun x hx ↦ ?_⟩, huw⟩
    have hN : 0 ≤ gradientDataNorm Ω f u s x₀ R := gradientDataNorm_nonneg hR.le
    refine ⟨C / R ^ α * gradientDataNorm Ω f u s x₀ R, by positivity, ball x₀ (R / 8),
      isOpen_ball.mem_nhds hx, fun y hy z hz ↦ (hwh y hy z hz).trans_eq ?_⟩
    rw [Real.div_rpow dist_nonneg hR.le]
    ring
  -- the local representatives fit together
  obtain ⟨v, huv, hv⟩ := exists_ae_eq_forall_eqOn Ω.isOpen fun x hx ↦ by
    obtain ⟨V, hVΩ, hV, hxV, g, hg, hug⟩ := hloc x hx
    exact ⟨V, hVΩ, hV, hxV, g, hg.1.continuousOn, hug⟩
  refine ⟨v, huv, ContDiffHolderOn.of_locally fun x hx ↦ ?_⟩
  obtain ⟨V, hVΩ, hV, hxV, g, hg, hug⟩ := hloc x hx
  exact ⟨V, hV, hxV, hg.congr hV (hv V hVΩ hV g hg.1.continuousOn hug)⟩

end EllipticRegularity
