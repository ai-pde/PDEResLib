import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.SegmentMoments
import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.SegmentGeometry
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import PDEResearchLib.Toolkit.MeasureTheory.Lp.LpInterpolation

/-!
# Weighted velocity integrals at points on the collision segment

The angular bound at a fixed image point combines with the inverse Jacobian
bound to control the velocity integral of a function evaluated on the segment.
-/

open MeasureTheory Metric Set AffineMap PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- An angular bound after changing velocity variables controls the full
weighted integral at a collision segment point. The endpoint at the outgoing
velocity follows by Fatou for continuous nonnegative tests. -/
theorem lintegral_lintegral_mul_comp_lineMap_postVel_le {d : ℕ}
    {B : ℝ → ℝ → ℝ≥0∞} (hB : Measurable (Function.uncurry B))
    (hBfin : ∀ ρ t, B ρ t ≠ ⊤)
    (hzero : ∀ ρ t : ℝ, -1 ≤ t → t < 0 → B ρ t = 0) {A : ℝ≥0∞}
    (hA : ∀ a b : ℝ, 0 ≤ b → b < a → a + b = 1 → ∀ w : Vel d,
      ∫⁻ σ : sphere (0 : Vel d) 1,
        (let u := smulAddNormSmulInv a b (σ : Vel d) w
         B ‖u‖ (⟪u, (σ : Vel d)⟫ / ‖u‖)) ∂sphereMeasure d ≤ A)
    (vs : Vel d) {F : Vel d → ℝ≥0∞} (hF : Continuous F)
    {κ : ℝ} (hκ : κ ∈ Icc 0 1) :
    ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
        B ‖v - vs‖ (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
          F (lineMap v (postVel v vs σ) κ) ∂sphereMeasure d ≤
      2 ^ d * A * ∫⁻ w, F w := by
  let S := sphere (0 : Vel d) 1
  let W (v : Vel d) (σ : S) := B ‖v - vs‖ (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)
  let J (k : ℝ) (v : Vel d) (σ : S) := W v σ * F (lineMap v (postVel v vs σ) k)
  have hW : Measurable (Function.uncurry W) := by
    refine show Measurable (Function.uncurry B ∘ (fun p : Vel d × S =>
      (‖p.1 - vs‖, ⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖))) from hB.comp (by fun_prop)
  have hJ (k : ℝ) : Measurable (Function.uncurry (J k)) := by
    apply hW.mul
    apply hF.measurable.comp
    simp only [lineMap_apply_module']
    unfold postVel
    fun_prop
  have hinterior (k : ℝ) (hk : k ∈ Ico 0 1) :
      ∫⁻ v, ∫⁻ σ, J k v σ ∂sphereMeasure d ≤ 2 ^ d * A * ∫⁻ w, F w := by
    rw [lintegral_lintegral_swap (hJ k).aemeasurable]
    let U (σ : S) (w : Vel d) :=
      smulAddNormSmulInv (1 - k / 2) (k / 2) (σ : Vel d) (w - vs)
    let W' (w : Vel d) (σ : S) := B ‖U σ w‖ (⟪U σ w, (σ : Vel d)⟫ / ‖U σ w‖)
    have hU : Measurable (fun p : Vel d × S => U p.2 p.1) := by
      unfold U smulAddNormSmulInv
      fun_prop
    have hW' : Measurable (Function.uncurry W') := by
      refine show Measurable (Function.uncurry B ∘ (fun p : Vel d × S =>
        (‖U p.2 p.1‖, ⟪U p.2 p.1, (p.2 : Vel d)⟫ / ‖U p.2 p.1‖))) from
        hB.comp (hU.norm.prodMk ((hU.inner (by fun_prop)).div hU.norm))
    have hswap : AEMeasurable (Function.uncurry fun w σ => W' w σ * F w)
        (volume.prod (sphereMeasure d)) :=
      (hW'.mul (hF.measurable.comp measurable_fst)).aemeasurable
    calc
      _ ≤ ∫⁻ σ : S, 2 ^ d * (∫⁻ w : Vel d, W' w σ * F w) ∂sphereMeasure d := by
        apply lintegral_mono
        intro σ
        let H := {v : Vel d | 0 ≤ ⟪v - vs, (σ : Vel d)⟫}
        have hJzero : ∀ v ∉ H, J k v σ = 0 := by
          intro v hv
          have hneg : ⟪v - vs, (σ : Vel d)⟫ < 0 := lt_of_not_ge hv
          have hn : 0 < ‖v - vs‖ := norm_pos_iff.mpr (by
            intro hz
            simp [hz] at hneg)
          have hσ := norm_eq_of_mem_sphere σ
          have hlo := (abs_le.mp (abs_inner_div_norm_le_one (v - vs) hσ)).1
          simp [J, W, hzero _ _ hlo (div_neg_of_neg_of_pos hneg hn)]
        dsimp only
        rw [← setLIntegral_eq_of_support_subset (s := H) (fun v hv => by
          by_contra h
          exact hv (hJzero v h))]
        exact lintegral_kernel_mul_comp_lineMap_postVel_le (norm_eq_of_mem_sphere σ) hk vs B F
      _ = 2 ^ d * ∫⁻ w, (∫⁻ σ, W' w σ * F w ∂sphereMeasure d) := by
        rw [lintegral_const_mul' _ _ (by finiteness)]
        congr 1
        exact (lintegral_lintegral_swap hswap).symm
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_right _ (2 ^ d)
        rw [← lintegral_const_mul _ hF.measurable]
        apply lintegral_mono
        intro w
        dsimp only
        rw [lintegral_mul_const'' _ (by
          exact (hW'.comp (measurable_const.prodMk measurable_id)).aemeasurable)]
        have hw := hA (1 - k / 2) (k / 2)
          (by linarith [hk.1]) (by linarith [hk.2]) (by ring) (w - vs)
        exact mul_le_mul_left hw _
  by_cases he : κ = 1
  · subst κ
    let u (n : ℕ) : ℝ := 1 - ((n : ℝ) + 1)⁻¹
    have hu (n : ℕ) : u n ∈ Ico 0 1 := by
      have hn : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hn),
        sub_lt_self _ (inv_pos.mpr (by positivity))⟩
    have hlim : Filter.Tendsto u Filter.atTop (𝓝 (1 : ℝ)) := by
      have hdil : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop
      have hl := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hdil
      simpa only [u, sub_zero, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub hl
    let μ := (volume : Measure (Vel d)).prod (sphereMeasure d)
    have hlimJ (p : Vel d × S) :
        Filter.Tendsto (fun n => J (u n) p.1 p.2) Filter.atTop (𝓝 (J 1 p.1 p.2)) := by
      have hline : Continuous fun k : ℝ => lineMap p.1 (postVel p.1 vs p.2) k :=
        lineMap_continuous
      have hmul := ENNReal.continuous_const_mul (a := W p.1 p.2) (hBfin _ _)
      exact ((hmul.comp (hF.comp hline)).tendsto 1).comp hlim
    have hbound (n : ℕ) : ∫⁻ p : Vel d × S, J (u n) p.1 p.2 ∂μ ≤
        2 ^ d * A * ∫⁻ w, F w := by
      exact (lintegral_lintegral (hJ (u n)).aemeasurable).ge.trans (hinterior _ (hu n))
    change ∫⁻ v, ∫⁻ σ, J 1 v σ ∂sphereMeasure d ≤ _
    refine (lintegral_lintegral (hJ 1).aemeasurable).le.trans ?_
    calc
      _ = ∫⁻ p : Vel d × S, Filter.liminf (fun n => J (u n) p.1 p.2) Filter.atTop ∂μ :=
        lintegral_congr fun p => (hlimJ p).liminf_eq.symm
      _ ≤ _ := (lintegral_liminf_le fun n => hJ (u n)).trans
        (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hbound))
  · exact hinterior κ ⟨hκ.1, lt_of_le_of_ne hκ.2 he⟩

/-- A bound on weighted integrals of functions at a segment point gives
the corresponding weighted pairing estimate at two segment points. -/
theorem lintegral_lintegral_comp_lineMap_postVel_mul_le {d : ℕ} (vs : Vel d)
    (W : Vel d → sphere (0 : Vel d) 1 → ℝ≥0∞) (hW : Measurable (Function.uncurry W))
    {A : ℝ≥0∞}
    (hA : ∀ {k : ℝ}, k ∈ Icc 0 1 → ∀ {F : Vel d → ℝ≥0∞}, Continuous F →
      ∫⁻ v, ∫⁻ σ, W v σ * F (lineMap v (postVel v vs σ) k) ∂sphereMeasure d ≤
        A * ∫⁻ w, F w)
    {F G : Vel d → ℝ≥0∞} (hF : Continuous F) (hG : Continuous G)
    {k l : ℝ} (hk : k ∈ Icc 0 1) (hl : l ∈ Icc 0 1) :
    ∫⁻ v, ∫⁻ σ, W v σ *
        (F (lineMap v (postVel v vs σ) k) * G (lineMap v (postVel v vs σ) l))
        ∂sphereMeasure d ≤
      A * ((∫⁻ w, F w ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∫⁻ w, G w ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
  let S := sphere (0 : Vel d) 1
  let μ := (volume : Measure (Vel d)).prod (sphereMeasure d)
  let X (t : ℝ) (p : Vel d × S) := lineMap p.1 (postVel p.1 vs p.2) t
  have hX (t : ℝ) : Continuous (X t) := by
    unfold X postVel
    simp only [lineMap_apply_module']
    fun_prop
  let U : Vel d × S → ℝ≥0∞ := F ∘ X k
  let V : Vel d × S → ℝ≥0∞ := G ∘ X l
  have hU : Continuous U := hF.comp (hX k)
  have hV : Continuous V := hG.comp (hX l)
  have hhF : Continuous (fun w => F w ^ (2 : ℝ)) :=
    ENNReal.continuous_rpow_const.comp hF
  have hhG : Continuous (fun w => G w ^ (2 : ℝ)) :=
    ENNReal.continuous_rpow_const.comp hG
  have hM₁ : Measurable (fun p : Vel d × S => W p.1 p.2 * U p ^ (2 : ℝ)) :=
    hW.mul (hhF.measurable.comp (hX k).measurable)
  have hM₂ : Measurable (fun p : Vel d × S => W p.1 p.2 * V p ^ (2 : ℝ)) :=
    hW.mul (hhG.measurable.comp (hX l).measurable)
  have h₁ : ∫⁻ p : Vel d × S, W p.1 p.2 * U p ^ (2 : ℝ) ∂μ ≤
      A * ∫⁻ w, F w ^ (2 : ℝ) := (lintegral_lintegral hM₁.aemeasurable).ge.trans (hA hk hhF)
  have h₂ : ∫⁻ p : Vel d × S, W p.1 p.2 * V p ^ (2 : ℝ) ∂μ ≤
      A * ∫⁻ w, G w ^ (2 : ℝ) := (lintegral_lintegral hM₂.aemeasurable).ge.trans (hA hl hhG)
  have hM : Measurable (fun p : Vel d × S => W p.1 p.2 * (U p * V p)) :=
    hW.mul (hU.measurable.mul hV.measurable)
  refine (lintegral_lintegral hM.aemeasurable).le.trans
    ((Inequalities.lintegral_mul_mul_le (μ := μ) hW.aemeasurable
      hU.measurable.aemeasurable hV.measurable.aemeasurable).trans ?_)
  calc
    _ ≤ (A * ∫⁻ w, F w ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (A * ∫⁻ w, G w ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      gcongr <;> first | exact h₁ | exact h₂
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      rw [mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2)
        (by norm_num) (by norm_num)]
      norm_num

/-- Integrating the partner velocity gives the exact product of the
relative-velocity kernel mass and the test mass. This is the quadratic
integral in which the localized kinetic factor carries the `L²` norm in
He, Lemma 2.1, Step 1.1. -/
theorem lintegral_lintegral_relative_mul_comp_lineMap_postVel_eq {d : ℕ}
    (B : Vel d → sphere (0 : Vel d) 1 → ℝ≥0∞) (hB : Measurable (Function.uncurry B))
    (κ : ℝ) {F : Vel d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ vs : Vel d, ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
      B (v - vs) σ * F (lineMap v (postVel v vs σ) κ) ∂sphereMeasure d) =
      (∫⁻ u : Vel d, ∫⁻ σ, B u σ ∂sphereMeasure d) * ∫⁻ w : Vel d, F w := by
  let S := sphere (0 : Vel d) 1
  let ν := sphereMeasure d
  let μ := (volume : Measure (Vel d)).prod ν
  let T (p : Vel d × S) := smulAddNormSmul (1 - κ / 2) (κ / 2) (p.2 : Vel d) p.1
  let J (vs : Vel d) (p : Vel d × S) := B p.1 p.2 * F (vs + T p)
  have hT : Continuous T := by unfold T smulAddNormSmul; fun_prop
  have hJ : Measurable (Function.uncurry J) :=
    (hB.comp measurable_snd).mul (hF.comp (measurable_fst.add (hT.measurable.comp measurable_snd)))
  have hJ' (vs : Vel d) : Measurable (J vs) :=
    hJ.comp (measurable_const.prodMk measurable_id)
  have htrans (v vs : Vel d) (σ : S) :
      lineMap v (postVel v vs σ) κ = vs + T (v - vs, σ) := by
    unfold T
    rw [← lineMap_postVel_sub v vs (σ : Vel d) κ, add_sub_cancel]
  have hshift (vs : Vel d) :
      (∫⁻ v, ∫⁻ σ, B (v - vs) σ * F (lineMap v (postVel v vs σ) κ) ∂ν) =
        ∫⁻ p, J vs p ∂μ := by
    simp_rw [htrans]
    have hshift' := lintegral_add_left_eq_self (μ := (volume : Measure (Vel d)))
      (fun u : Vel d => ∫⁻ σ : S, J vs (u, σ) ∂ν) (-vs)
    change (∫⁻ v, ∫⁻ σ, J vs (v - vs, σ) ∂ν) = _
    calc
      _ = ∫⁻ u, ∫⁻ σ, J vs (u, σ) ∂ν := by
        simpa only [sub_eq_add_neg, add_comm (-vs)] using hshift'
      _ = _ := lintegral_lintegral (hJ' vs).aemeasurable
  refine (lintegral_congr hshift).trans ?_
  rw [lintegral_lintegral_swap hJ.aemeasurable]
  have hmass (p : Vel d × S) : ∫⁻ vs, J vs p = B p.1 p.2 * ∫⁻ w, F w := by
    unfold J
    have hm : Measurable (fun v : Vel d => F (v + T p)) :=
      hF.comp (measurable_id.add_const _)
    rw [lintegral_const_mul (B p.1 p.2) hm, lintegral_add_right_eq_self]
  simp_rw [hmass]
  change (∫⁻ p, Function.uncurry B p * (∫⁻ w, F w) ∂μ) = _
  rw [lintegral_mul_const _ hB]
  exact congrArg (fun x => x * ∫⁻ w, F w)
    (lintegral_lintegral (μ := (volume : Measure (Vel d))) (ν := ν) hB.aemeasurable).symm

/-- A bound uniform in the Taylor parameter can be integrated over the
unit segment before the collision variables. -/
theorem lintegral_lintegral_segmentParameter_le {d : ℕ}
    (G : ℝ → Vel d → sphere (0 : Vel d) 1 → ℝ≥0∞)
    (hG : Measurable (fun p : ℝ × Vel d × sphere (0 : Vel d) 1 => G p.1 p.2.1 p.2.2))
    {A : ℝ≥0∞} (hA : ∀ t ∈ Icc (0 : ℝ) 1,
      ∫⁻ v, ∫⁻ σ, G t v σ ∂sphereMeasure d ≤ A) :
    ∫⁻ v, ∫⁻ σ, (∫⁻ t in Icc (0 : ℝ) 1, G t v σ) ∂sphereMeasure d ≤ A := by
  let S := sphere (0 : Vel d) 1
  let μ := (volume : Measure (Vel d)).prod (sphereMeasure d)
  let τ := (volume : Measure ℝ).restrict (Icc 0 1)
  let F (t : ℝ) (p : Vel d × S) := G t p.1 p.2
  have hmeas : Measurable (Function.uncurry F) := hG
  have hF (t : ℝ) : Measurable (F t) := hmeas.comp (measurable_const.prodMk measurable_id)
  have hcomm (t : ℝ) : ∫⁻ p, F t p ∂μ = ∫⁻ v, ∫⁻ σ, G t v σ ∂sphereMeasure d :=
    (lintegral_lintegral (hF t).aemeasurable).symm
  have hsplit :
      (∫⁻ v, ∫⁻ σ, (∫⁻ t, G t v σ ∂τ) ∂sphereMeasure d) =
        ∫⁻ p : Vel d × S, (∫⁻ t, F t p ∂τ) ∂μ :=
    lintegral_lintegral
      ((measurable_swap_iff.mpr hmeas).lintegral_prod_right' (ν := τ)).aemeasurable
  change _ ≤ A
  calc
    _ = ∫⁻ p : Vel d × S, (∫⁻ t, F t p ∂τ) ∂μ := hsplit
    _ = ∫⁻ t, (∫⁻ p, F t p ∂μ) ∂τ :=
      (lintegral_lintegral_swap hmeas.aemeasurable).symm
    _ ≤ (∫⁻ _ : ℝ, A ∂τ) := by
      simp_rw [hcomm]
      exact setLIntegral_mono' measurableSet_Icc hA
    _ = _ := by simp [τ, Real.volume_Icc]

/-- If `‖σ‖ = 1`, then the norm of `postVel v vs σ - v` equals `‖v - vs‖ * Real.sqrt ((1 - ⟪v -
vs, σ⟫ / ‖v - vs‖) / 2)`. -/
private theorem norm_postVel_sub_eq_mul_sqrt {d : ℕ} (v vs : Vel d) {σ : Vel d}
    (hσ : ‖σ‖ = 1) :
    ‖postVel v vs σ - v‖ =
      ‖v - vs‖ * Real.sqrt ((1 - ⟪v - vs, σ⟫ / ‖v - vs‖) / 2) := by
  have hnonneg : 0 ≤ (1 - ⟪v - vs, σ⟫ / ‖v - vs‖) / 2 := by
    linarith [(abs_le.mp (abs_inner_div_norm_le_one (v - vs) hσ)).2]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [postVel_sub_self_eq_neg, norm_neg, norm_postVelStar_zero_sq_eq _ hσ, mul_pow,
    Real.sq_sqrt hnonneg]
  ring

/-- Small displacements in He (2.9), integrated against a nonnegative test
evaluated anywhere on the segment, with a constant uniform in that point. -/
theorem HasAngularTailBound.lintegral_lintegral_small_displacement_comp_postVel_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hd : 2 ≤ d) (hs : s < 1) (vs : Vel d) {r : ℝ} (hr : 0 < r)
    {F : Vel d → ℝ≥0∞} (hF : Continuous F) {κ : ℝ} (hκ : κ ∈ Icc 0 1) :
    ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
      (if ‖postVel v vs σ - v‖ ≤ r then
        ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
          (‖postVel v vs σ - v‖ ^ 2 * ‖v - vs‖ ^ (-2 * s))) else 0) *
      F (lineMap v (postVel v vs σ) κ) ∂sphereMeasure d ≤
      2 ^ d * (C * ENNReal.ofReal (2 ^ (1 - s) * angularMomentConst d s * r ^ (2 - 2 * s))) *
        ∫⁻ w, F w := by
  let B (u t : ℝ) : ℝ≥0∞ :=
    if u * Real.sqrt ((1 - t) / 2) ≤ r then
      ENNReal.ofReal (K.ang t * ((1 - t) / 2) * u ^ (2 - 2 * s)) else 0
  have hB : Measurable (Function.uncurry B) := by
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    · exact (((h.measurable_ang.comp measurable_snd).mul (by fun_prop)).mul
        (measurable_fst.pow_const _)).ennreal_ofReal
    · exact measurable_const
  have hfin (u t : ℝ) : B u t ≠ ⊤ := by unfold B; split_ifs <;> simp
  have hzero (u t : ℝ) (ht : -1 ≤ t) (ht' : t < 0) : B u t = 0 := by
    simp [B, hforward.ang_eq_zero ⟨ht, ht'⟩]
  let ψ (x : ℝ) : ℝ := if x ≤ r then 1 else 0
  have hψ (x : ℝ) : |ψ x| ≤ 1 := by unfold ψ; split_ifs <;> norm_num
  have hsmall (a b : ℝ) (hb : 0 ≤ b) (hba : b < a) (hab : a + b = 1) (w : Vel d) :
      ∫⁻ σ : sphere (0 : Vel d) 1,
        (let u := smulAddNormSmulInv a b (σ : Vel d) w
         B ‖u‖ (⟪u, (σ : Vel d)⟫ / ‖u‖)) ∂sphereMeasure d ≤
        C * ENNReal.ofReal (2 ^ (1 - s) * angularMomentConst d s * r ^ (2 - 2 * s)) := by
    have he := h.lintegral_sphere_smulAddNormSmulInv_le hforward hd hs hb hba hab w hψ
      (fun x hx => if_neg (not_le.mpr hx)) hr (r := 1) (by norm_num)
    simp only [div_one, mul_one] at he
    refine (lintegral_mono fun σ => ?_).trans he
    dsimp only [B, ψ]
    rw [one_mul]
    split_ifs <;> simp
  refine (lintegral_mono fun v => lintegral_mono fun σ => ?_).trans
    (lintegral_lintegral_mul_comp_lineMap_postVel_le hB hfin hzero hsmall vs hF hκ)
  gcongr
  rw [norm_postVel_sub_eq_mul_sqrt v vs (norm_eq_of_mem_sphere σ)]
  unfold B
  split_ifs
  · apply ENNReal.ofReal_le_ofReal
    set u := ‖v - vs‖
    set t := ⟪v - vs, (σ : Vel d)⟫ / u
    rw [mul_pow, Real.sq_sqrt (by
      have ht := (abs_le.mp (abs_inner_div_norm_le_one (v - vs) (norm_eq_of_mem_sphere σ))).2
      change t ≤ 1 at ht
      linarith)]
    rcases eq_or_lt_of_le (norm_nonneg (v - vs)) with hz | hz
    · have hzu : u = 0 := hz.symm
      simp [hzu, Real.zero_rpow (by linarith : 2 - 2 * s ≠ 0)]
    · change 0 < u at hz
      rw [show u ^ (2 - 2 * s) = u ^ 2 * u ^ (-2 * s) by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_add hz]
        norm_num [sub_eq_add_neg]]
      ring_nf
      exact le_rfl
  · rfl

/-- Large displacements in He (2.11), integrated against a nonnegative test
at any point on the segment, including the endpoint `postVel`. -/
theorem HasAngularTailBound.lintegral_lintegral_large_displacement_comp_postVel_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) (vs : Vel d) {r : ℝ} (hr : 0 < r)
    {F : Vel d → ℝ≥0∞} (hF : Continuous F) {κ : ℝ} (hκ : κ ∈ Icc 0 1) :
    ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
      (if r < ‖postVel v vs σ - v‖ then
        ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
          ‖v - vs‖ ^ (-2 * s)) else 0) *
      F (lineMap v (postVel v vs σ) κ) ∂sphereMeasure d ≤
      2 ^ d * (C * ENNReal.ofReal (2 ^ s * angularMomentConst d s * r ^ (-2 * s))) *
        ∫⁻ w, F w := by
  let B (u t : ℝ) : ℝ≥0∞ :=
    if r < u * Real.sqrt ((1 - t) / 2) then ENNReal.ofReal (K.ang t * u ^ (-2 * s)) else 0
  have hB : Measurable (Function.uncurry B) := by
    apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    · exact ((h.measurable_ang.comp measurable_snd).mul (measurable_fst.pow_const _)).ennreal_ofReal
    · exact measurable_const
  have hfin (u t : ℝ) : B u t ≠ ⊤ := by unfold B; split_ifs <;> simp
  have hzero (u t : ℝ) (ht : -1 ≤ t) (ht' : t < 0) : B u t = 0 := by
    simp [B, hforward.ang_eq_zero ⟨ht, ht'⟩]
  have hlarge (a b : ℝ) (hb : 0 ≤ b) (hba : b < a) (hab : a + b = 1) (w : Vel d) :=
    h.lintegral_sphere_smulAddNormSmulInv_gt_le hforward hd hs₀ hs hb hba hab w hr
  refine (lintegral_mono fun v => lintegral_mono fun σ => ?_).trans
    (lintegral_lintegral_mul_comp_lineMap_postVel_le hB hfin hzero hlarge vs hF hκ)
  rw [norm_postVel_sub_eq_mul_sqrt v vs (norm_eq_of_mem_sphere σ)]

set_option maxHeartbeats 400000 in
/-- The normalized minimum moment controls a test anywhere on the collision
segment. It is the sum of the small-displacement weight and the
large-displacement weight multiplied by `r²`. -/
theorem HasAngularTailBound.lintegral_lintegral_relative_min_comp_postVel_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) (vs : Vel d) {r : ℝ} (hr : 0 < r)
    {F : Vel d → ℝ≥0∞} (hF : Continuous F) {κ : ℝ} (hκ : κ ∈ Icc 0 1) :
    ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
      ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
          min (‖postVel v vs σ - v‖ ^ 2) (r ^ 2)) *
        (ENNReal.ofReal (‖v - vs‖ ^ (-2 * s)) * F (lineMap v (postVel v vs σ) κ))
        ∂sphereMeasure d ≤
      (2 ^ d * (C * ENNReal.ofReal
        ((2 ^ (1 - s) + 2 ^ s) * angularMomentConst d s * r ^ (2 - 2 * s)))) *
        ∫⁻ w, F w := by
  let S := sphere (0 : Vel d) 1
  let D (v : Vel d) (σ : S) := ‖postVel v vs σ - v‖
  let B (v : Vel d) (σ : S) := K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)
  let W (v : Vel d) := ‖v - vs‖ ^ (-2 * s)
  let P (v : Vel d) (σ : S) := F (lineMap v (postVel v vs σ) κ)
  let N (v : Vel d) (σ : S) :=
    (if D v σ ≤ r then ENNReal.ofReal (B v σ * (D v σ ^ 2 * W v)) else 0) * P v σ
  let L (v : Vel d) (σ : S) :=
    (if r < D v σ then ENNReal.ofReal (B v σ * W v) else 0) * P v σ
  let R := ENNReal.ofReal (r ^ 2)
  have hN : Measurable (Function.uncurry N) := by
    have hD : Measurable (Function.uncurry D) := by unfold D postVel; fun_prop
    have hB : Measurable (Function.uncurry B) := h.measurable_ang.comp (by fun_prop)
    have hW : Measurable W := (measurable_sub_const _).norm.pow_const _
    have hP : Measurable (Function.uncurry P) := by
      apply hF.measurable.comp
      simp only [lineMap_apply_module']
      unfold postVel
      fun_prop
    exact (Measurable.ite (measurableSet_le hD measurable_const)
      (hB.mul ((hD.pow_const _).mul (hW.comp measurable_fst))).ennreal_ofReal
      measurable_const).mul hP
  have hsplit (v : Vel d) (σ : S) :
      ENNReal.ofReal (B v σ * min (D v σ ^ 2) (r ^ 2)) *
        (ENNReal.ofReal (W v) * P v σ) = N v σ + R * L v σ := by
    have hB : 0 ≤ B v σ := K.ang_nonneg _
    by_cases hh : D v σ ≤ r
    · have hD : D v σ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh _
      simp only [N, L, if_pos hh, if_neg (not_lt_of_ge hh), zero_mul, mul_zero, add_zero,
        min_eq_left hD]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hB (sq_nonneg _))]
      congr 2
      ring
    · have hh' : r < D v σ := lt_of_not_ge hh
      have hD : r ^ 2 ≤ D v σ ^ 2 := pow_le_pow_left₀ hr.le hh'.le _
      simp only [N, L, R, if_neg hh, if_pos hh', zero_mul, zero_add, min_eq_right hD]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hB (sq_nonneg _)), ← mul_assoc,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 2
      ring
  have hn := h.lintegral_lintegral_small_displacement_comp_postVel_le hforward hd hs vs hr hF hκ
  have hl := h.lintegral_lintegral_large_displacement_comp_postVel_le
    hforward hd hs₀ hs vs hr hF hκ
  change (∫⁻ v, ∫⁻ σ, ENNReal.ofReal (B v σ * min (D v σ ^ 2) (r ^ 2)) *
      (ENNReal.ofReal (W v) * P v σ) ∂sphereMeasure d) ≤ _
  simp_rw [hsplit]
  have hR : R ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsum (v : Vel d) :
      (∫⁻ σ, N v σ + R * L v σ ∂sphereMeasure d) =
        (∫⁻ σ, N v σ ∂sphereMeasure d) + R * (∫⁻ σ, L v σ ∂sphereMeasure d) := by
    have hm : Measurable (fun σ : S => (v, σ)) := measurable_const.prodMk measurable_id
    have hNv : Measurable (N v) := by
      simpa only [Function.uncurry, Function.comp_def] using hN.comp hm
    exact (lintegral_add_left hNv (fun σ => R * L v σ)).trans
      (congrArg (fun x => (∫⁻ σ, N v σ ∂sphereMeasure d) + x)
        (lintegral_const_mul' (μ := sphereMeasure d) R (L v) hR))
  simp_rw [hsum]
  have hn' : Measurable (fun v => ∫⁻ σ, N v σ ∂sphereMeasure d) := hN.lintegral_prod_right'
  rw [lintegral_add_left hn', lintegral_const_mul' R _ hR]
  refine (add_le_add hn (mul_le_mul_right hl R)).trans_eq ?_
  have hpow : r ^ 2 * r ^ (-2 * s) = r ^ (2 - 2 * s) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]
    norm_num [sub_eq_add_neg]
  have h₁ : 0 ≤ 2 ^ (1 - s) * angularMomentConst d s * r ^ (2 - 2 * s) := by
    have := angularMomentConst_nonneg (d := d) hs
    positivity
  have h₂ : 0 ≤ r ^ 2 * (2 ^ s * angularMomentConst d s * r ^ (-2 * s)) := by
    have := angularMomentConst_nonneg (d := d) hs
    positivity
  unfold R
  calc
    _ = (2 ^ d * (C * (ENNReal.ofReal (2 ^ (1 - s) * angularMomentConst d s * r ^ (2 - 2 * s)) +
        ENNReal.ofReal (r ^ 2 * (2 ^ s * angularMomentConst d s * r ^ (-2 * s)))))) *
        ∫⁻ w, F w := by
      rw [ENNReal.ofReal_mul (sq_nonneg _)]
      simp only [mul_add, add_mul]
      congr 1
      ac_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_add h₁ h₂]
      have hscale : (2 : ℝ) ^ (1 - s) * angularMomentConst d s * r ^ (2 - 2 * s) +
          r ^ 2 * (2 ^ s * angularMomentConst d s * r ^ (-2 * s)) =
            (2 ^ (1 - s) + 2 ^ s) * angularMomentConst d s * r ^ (2 - 2 * s) := by
        calc
          _ = 2 ^ (1 - s) * angularMomentConst d s * r ^ (2 - 2 * s) +
              2 ^ s * angularMomentConst d s * (r ^ 2 * r ^ (-2 * s)) := by ring
          _ = _ := by rw [hpow]; ring
      rw [hscale]

/-- For an integrable radial majorant, the normalized minimum moment
costs its integral. Combined with translation of the partner velocity
this handles the quadratic integral with the kinetic factor in `L²`. -/
theorem HasAngularTailBound.lintegral_lintegral_relative_min_mul_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs : s < 1) {r : ℝ} (hr : 0 < r) (F : Vel d → ℝ≥0∞) :
    ∫⁻ z, ∫⁻ σ : sphere (0 : Vel d) 1,
      ENNReal.ofReal (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) *
        min (‖postVelStar z 0 σ‖ ^ 2) (r ^ 2)) *
        (ENNReal.ofReal (‖z‖ ^ (-2 * s)) * F z) ∂sphereMeasure d ≤
      (C * ENNReal.ofReal (angularMomentConst d s * r ^ (2 - 2 * s))) * ∫⁻ z, F z := by
  let A := C * ENNReal.ofReal (angularMomentConst d s * r ^ (2 - 2 * s))
  rw [← lintegral_const_mul' A F (by dsimp [A]; finiteness)]
  apply lintegral_mono
  intro z
  dsimp only
  rcases eq_or_ne z 0 with rfl | hz
  · have hzero (σ : sphere (0 : Vel d) 1) : postVelStar (0 : Vel d) 0 σ = 0 := by
      simp [postVelStar]
    simp [hzero, min_eq_left (sq_nonneg r)]
  · let f (σ : sphere (0 : Vel d) 1) := ENNReal.ofReal
      (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) * min (‖postVelStar z 0 σ‖ ^ 2) (r ^ 2))
    have hf : Measurable f := h.measurable_ang.comp (by fun_prop) |>.mul (by
      unfold postVelStar
      fun_prop) |>.ennreal_ofReal
    change (∫⁻ σ, f σ * (ENNReal.ofReal (‖z‖ ^ (-2 * s)) * F z) ∂sphereMeasure d) ≤ _
    rw [lintegral_mul_const _ hf]
    have h₀ := h.lintegral_sphere_min_postVelStar_le hd hs z hr
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hcancel : ENNReal.ofReal (‖z‖ ^ (2 * s)) * ENNReal.ofReal (‖z‖ ^ (-2 * s)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), show -2 * s = -(2 * s) by ring,
        ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    calc
      _ ≤ (C * ENNReal.ofReal (angularMomentConst d s * r ^ (2 - 2 * s) * ‖z‖ ^ (2 * s))) *
          (ENNReal.ofReal (‖z‖ ^ (-2 * s)) * F z) := mul_le_mul_left h₀ _
      _ = (A * (ENNReal.ofReal (‖z‖ ^ (2 * s)) * ENNReal.ofReal (‖z‖ ^ (-2 * s)))) *
          F z := by
        rw [ENNReal.ofReal_mul (mul_nonneg (angularMomentConst_nonneg (d := d) hs)
          (Real.rpow_nonneg hr.le _))]
        unfold A
        ac_rfl
      _ = _ := by rw [hcancel, mul_one]

end KineticTheory.Boltzmann.NonCutoff
