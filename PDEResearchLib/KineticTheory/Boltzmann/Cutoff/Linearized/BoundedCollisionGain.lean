import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.SegmentGeometry
import PDEResearchLib.Toolkit.MeasureTheory.Kernels.SquareIntegrableKernel

/-! # Velocity changes of variables for bounded collision gain terms -/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal RealInnerProductSpace InnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- `postVel v vs σ` equals `postVel vs v σ`. -/
private theorem postVel_comm_inputs (v vs σ : Vel d) :
    postVel v vs σ = postVel vs v σ := by
  unfold postVel
  rw [add_comm v vs, norm_sub_rev]

/-- For fixed incoming velocity and scattering direction, integration in the partner
velocity controls the pushforward along the first outgoing velocity away from the
degenerate endpoint of the angle. -/
theorem lintegral_comp_postVel_partner_le_of_inner_ratio_ge {η : ℝ} (hη : -1 < η)
    (v : Vel d) {σ : Vel d} (hσ : ‖σ‖ = 1) (F : Vel d → ℝ≥0∞) :
    (∫⁻ vs in {vs : Vel d | vs ≠ v ∧ η ≤ ⟪vs - v, σ⟫ / ‖vs - v‖},
      F (postVel v vs σ)) ≤
      ENNReal.ofReal (((1 / 2 : ℝ) ^ (d - 1)) * (1 / 2 + 1 / 2 * η))⁻¹ * ∫⁻ w, F w := by
  let U : Set (Vel d) := {u | u ≠ 0 ∧ η ≤ ⟪u, σ⟫ / ‖u‖}
  have hU : MeasurableSet U :=
    (measurableSet_singleton 0).compl.inter (measurableSet_le measurable_const
      ((continuous_id.inner continuous_const).measurable.div continuous_norm.measurable))
  have h0 : (0 : Vel d) ∉ U := fun h => h.1 rfl
  let G (w : Vel d) := F (v + w)
  have h := lintegral_comp_smulAddNormSmul_le_of_inner_ratio_ge
    (volume : Measure (Vel d)) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) le_rfl hσ hU h0 hη (fun _ hu => hu.2) G
  rw [finrank_euclideanSpace_fin, lintegral_add_left_eq_self] at h
  let ν : Measure (Vel d) := volume
  have hmp := measurePreserving_sub_right ν v
  rw [← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subRight v)] at h
  refine Eq.trans_le ?_ h
  have hs : (fun vs : Vel d => vs - v) ⁻¹' U =
      {vs : Vel d | vs ≠ v ∧ η ≤ ⟪vs - v, σ⟫ / ‖vs - v‖} := by
    ext vs
    simp only [mem_preimage, U, mem_setOf_eq, sub_ne_zero]
  rw [hs]
  apply lintegral_congr
  intro vs
  unfold G
  rw [postVel_comm_inputs v vs, ← postVel_sub_eq_smulAddNormSmul]
  simp [add_sub_cancel]

/-- For the second outgoing velocity, the corresponding bound uses the opposite
scattering direction. -/
theorem lintegral_comp_postVelStar_partner_le_of_inner_ratio_ge {η : ℝ} (hη : -1 < η)
    (v : Vel d) {σ : Vel d} (hσ : ‖σ‖ = 1) (F : Vel d → ℝ≥0∞) :
    (∫⁻ vs in {vs : Vel d | vs ≠ v ∧ η ≤ ⟪v - vs, σ⟫ / ‖v - vs‖},
      F (postVelStar v vs σ)) ≤
      ENNReal.ofReal (((1 / 2 : ℝ) ^ (d - 1)) * (1 / 2 + 1 / 2 * η))⁻¹ * ∫⁻ w, F w := by
  have h := lintegral_comp_postVel_partner_le_of_inner_ratio_ge hη v
    (σ := -σ) (by simpa using hσ) F
  have hs (vs : Vel d) : ⟪vs - v, -σ⟫ / ‖vs - v‖ = ⟪v - vs, σ⟫ / ‖v - vs‖ := by
    rw [show vs - v = -(v - vs) by abel, inner_neg_left, inner_neg_right, neg_neg, norm_neg]
  have he (vs : Vel d) : postVel v vs (-σ) = postVelStar v vs σ := by
    simp [postVel, postVelStar, sub_eq_add_neg]
  simpa only [hs, he] using h

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1

/-- The selected outgoing velocity in a gain term with a fixed incoming first particle. -/
def gainPostVelocity (second : Bool) (x : Z) : Vel d :=
  if second then postVelStar x.1.1 x.1.2 x.2 else postVel x.1.1 x.1.2 x.2

/-- `gainPostVelocity (d := d) second` is measurable. -/
private theorem measurable_gainPostVelocity (second : Bool) :
    Measurable (gainPostVelocity (d := d) second) := by
  cases second
  · change Measurable (fun x : Z => postVel x.1.1 x.1.2 x.2)
    fun_prop
  · change Measurable (fun x : Z => postVelStar x.1.1 x.1.2 x.2)
    fun_prop

set_option maxHeartbeats 600000 in
/-- A bounded collision density supported in a velocity ball with scattering cosines
bounded away from both endpoints has a bounded joint gain density on the two velocity balls. -/
theorem map_gainPostVelocity_le_smul_restrict
    (_hd : 2 ≤ d) (second : Bool) {κ T : ℝ} (hκ : κ < 1)
    {W : Z → ℝ≥0∞} (hW : Measurable W) {C : ℝ≥0∞} (hCt : C ≠ ⊤)
    (hC : ∀ x, W x ≤ C)
    (hsupp : ∀ x, W x ≠ 0 → x.1.1 ∈ closedBall 0 T ∧
      gainPostVelocity second x ∈ closedBall 0 T ∧ x.1.2 ≠ x.1.1 ∧
      |⟪x.1.1 - x.1.2, (x.2 : Vel d)⟫ / ‖x.1.1 - x.1.2‖| ≤ κ) :
    let ν : Measure (Vel d) := volume
    let S := (closedBall (0 : Vel d) T) ×ˢ (closedBall (0 : Vel d) T)
    let J := ENNReal.ofReal (((1 / 2 : ℝ) ^ (d - 1)) * (1 / 2 + 1 / 2 * (-κ)))⁻¹
    (((ν.prod ν).prod (sphereMeasure d)).withDensity W).map
        (fun x => (x.1.1, gainPostVelocity second x)) ≤
      (C * J * sphereMeasure d univ) • (ν.prod ν).restrict S := by
  let ν : Measure (Vel d) := volume
  let ρ := sphereMeasure d
  let μ := (ν.prod ν).prod ρ
  let U := closedBall (0 : Vel d) T
  let S := U ×ˢ U
  let J := ENNReal.ofReal (((1 / 2 : ℝ) ^ (d - 1)) * (1 / 2 + 1 / 2 * (-κ)))⁻¹
  let V (x : Z) := (x.1.1, gainPostVelocity second x)
  have hV : Measurable V := measurable_fst.fst.prodMk (measurable_gainPostVelocity second)
  have hS : MeasurableSet S := measurableSet_closedBall.prod measurableSet_closedBall
  change ((μ.withDensity W).map V) ≤ (C * J * ρ univ) • (ν.prod ν).restrict S
  apply Measure.le_iff.2
  intro A hA
  let F : Vel d × Vel d → ℝ≥0∞ := (A ∩ S).indicator 1
  have hF : Measurable F := measurable_const.indicator (hA.inter hS)
  have hmap : ((μ.withDensity W).map V) A = ∫⁻ x, W x * F (V x) ∂μ := by
    rw [Measure.map_apply hV hA, ← lintegral_indicator_one (hA.preimage hV)]
    let I : Z → ℝ≥0∞ := (V ⁻¹' A).indicator 1
    have hI : Measurable I := measurable_one.indicator (hA.preimage hV)
    have he : (∫⁻ x, I x ∂μ.withDensity W) = ∫⁻ x, W x * I x ∂μ :=
      lintegral_withDensity_eq_lintegral_mul _ hW hI
    change (∫⁻ x, I x ∂μ.withDensity W) = _
    rw [he]
    apply lintegral_congr
    intro x
    by_cases hx : W x = 0
    · simp [hx]
    · have hy : V x ∈ S := ⟨(hsupp x hx).1, (hsupp x hx).2.1⟩
      by_cases hz : V x ∈ A
      · rw [show I x = (V ⁻¹' A).indicator 1 x from rfl,
          indicator_of_mem (show x ∈ V ⁻¹' A from hz)]
        simp only [F, Pi.one_apply, indicator_of_mem (show V x ∈ A ∩ S from ⟨hz, hy⟩)]
      · rw [show I x = (V ⁻¹' A).indicator 1 x from rfl,
          indicator_of_notMem (show x ∉ V ⁻¹' A from hz)]
        simp only [F, indicator_of_notMem (show V x ∉ A ∩ S from fun h => hz h.1)]
  rw [hmap, Measure.smul_apply, Measure.restrict_apply hA]
  have hWF : Measurable (fun x => W x * F (V x)) := hW.mul (hF.comp hV)
  have heSwap : (∫⁻ x, W x * F (V x) ∂μ) =
      ∫⁻ y : (sphere (0 : Vel d) 1) × (Vel d × Vel d),
        W y.swap * F (V y.swap) ∂ρ.prod (ν.prod ν) :=
    (lintegral_prod_swap (fun x => W x * F (V x))).symm
  rw [heSwap]
  have hswap : Measurable
      (fun y : (sphere (0 : Vel d) 1) × (Vel d × Vel d) => W y.swap * F (V y.swap)) :=
    hWF.comp measurable_swap
  rw [lintegral_prod _ hswap.aemeasurable]
  have hslice (σ : sphere (0 : Vel d) 1) :
      (∫⁻ y : Vel d × Vel d, W (y, σ) * F (V (y, σ)) ∂ν.prod ν) ≤
        C * J * ∫⁻ y : Vel d × Vel d, F y ∂ν.prod ν := by
    have hsec : Measurable (fun y : Vel d × Vel d => W (y, σ) * F (V (y, σ))) :=
      hWF.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_prod _ hsec.aemeasurable, lintegral_prod _ hF.aemeasurable,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hCt ENNReal.ofReal_ne_top)]
    apply lintegral_mono
    intro v
    let P (vs : Vel d) := if second then
      vs ≠ v ∧ -κ ≤ ⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖
      else vs ≠ v ∧ -κ ≤ ⟪vs - v, (σ : Vel d)⟫ / ‖vs - v‖
    have hP : MeasurableSet {vs | P vs} := by
      have hforw : Measurable (fun vs : Vel d => ⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) := by
        fun_prop
      have hback : Measurable (fun vs : Vel d => ⟪vs - v, (σ : Vel d)⟫ / ‖vs - v‖) := by
        fun_prop
      cases second
      · exact (measurableSet_singleton v).compl.inter (measurableSet_le measurable_const hback)
      · exact (measurableSet_singleton v).compl.inter (measurableSet_le measurable_const hforw)
    have hpoint (vs : Vel d) : W ((v, vs), σ) * F (V ((v, vs), σ)) ≤
        ({vs | P vs} : Set (Vel d)).indicator
          (fun vs => C * F (V ((v, vs), σ))) vs := by
      by_cases hzero : W ((v, vs), σ) = 0
      · simp [hzero]
      · have hs := hsupp ((v, vs), σ) hzero
        have hc := abs_le.mp hs.2.2.2
        have hre : P vs := by
          rcases second with _ | _
          · simp only [P, Bool.false_eq_true, if_false]
            refine ⟨hs.2.2.1, ?_⟩
            rw [show vs - v = -(v - vs) by abel, inner_neg_left, norm_neg, neg_div]
            linarith [hc.2]
          · exact ⟨hs.2.2.1, hc.1⟩
        rw [indicator_of_mem (show vs ∈ {vs | P vs} from hre)]
        exact mul_le_mul_left (hC _) _
    refine (lintegral_mono hpoint).trans ?_
    rw [lintegral_indicator hP, lintegral_const_mul' _ _ hCt]
    dsimp only []
    rw [mul_assoc]
    apply mul_le_mul_right
    have hη : -1 < -κ := by linarith
    cases second
    · exact lintegral_comp_postVel_partner_le_of_inner_ratio_ge hη v
        (norm_eq_of_mem_sphere σ) (fun w => F (v, w))
    · exact lintegral_comp_postVelStar_partner_le_of_inner_ratio_ge hη v
        (norm_eq_of_mem_sphere σ) (fun w => F (v, w))
  refine (lintegral_mono hslice).trans_eq ?_
  rw [lintegral_const, lintegral_indicator_one (hA.inter hS), smul_eq_mul]
  ac_rfl

/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure (Vel d))`. -/
local notation "H" => Lp ℝ 2 (volume : Measure (Vel d))

/-- A bounded collision gain with bounded velocity support and scattering cosines separated
from both endpoints is represented by a compact operator on velocity L². -/
theorem exists_compact_gain_pairing
    (hd : 2 ≤ d) (second : Bool) {κ T : ℝ} (hκ : κ < 1)
    {W : Z → ℝ≥0∞} (hW : Measurable W) {C : ℝ≥0∞} (hCt : C ≠ ⊤)
    (hC : ∀ x, W x ≤ C)
    (hsupp : ∀ x, W x ≠ 0 → x.1.1 ∈ closedBall 0 T ∧
      gainPostVelocity second x ∈ closedBall 0 T ∧ x.1.2 ≠ x.1.1 ∧
      |⟪x.1.1 - x.1.2, (x.2 : Vel d)⟫ / ‖x.1.1 - x.1.2‖| ≤ κ) :
    ∃ K : H →L[ℝ] H, IsCompactOperator K ∧ ∀ u v : H,
      ⟪v, K u⟫_ℝ = ∫ x : Z, v x.1.1 * u (gainPostVelocity second x)
        ∂((volume.prod volume).prod (sphereMeasure d)).withDensity W := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology H := MeasureTheory.Lp.SecondCountableTopology
  let ν : Measure (Vel d) := volume
  let U := closedBall (0 : Vel d) T
  let S := U ×ˢ U
  let μ := ((ν.prod ν).prod (sphereMeasure d)).withDensity W
  let V (x : Z) := (x.1.1, gainPostVelocity second x)
  have hV : Measurable V := measurable_fst.fst.prodMk (measurable_gainPostVelocity second)
  have hU : ν U ≠ ⊤ := measure_closedBall_lt_top.ne
  have hSt : (ν.prod ν) S ≠ ⊤ := by
    unfold S
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hU hU
  have hJ : (C * ENNReal.ofReal
      (((1 / 2 : ℝ) ^ (d - 1)) * (1 / 2 + 1 / 2 * (-κ)))⁻¹ * sphereMeasure d univ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hCt ENNReal.ofReal_ne_top) (measure_ne_top _ _)
  obtain ⟨K, hK, hpair⟩ := exists_compact_pairing_of_le_smul_restrict
    (measurableSet_closedBall.prod measurableSet_closedBall) hSt hJ
    (map_gainPostVelocity_le_smul_restrict hd second hκ hW hCt hC hsupp)
  refine ⟨K, hK, fun u v => (hpair u v).trans ?_⟩
  have hm : Measurable (fun y : Vel d × Vel d => v y.1 * u y.2) :=
    ((Lp.stronglyMeasurable v).measurable.comp measurable_fst).mul
      ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)
  exact integral_map hV.aemeasurable hm.aestronglyMeasurable

end KineticTheory.Boltzmann
