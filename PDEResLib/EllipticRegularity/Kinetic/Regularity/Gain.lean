import PDEResLib.EllipticRegularity.Kinetic.Equation.Cutoff
import PDEResLib.EllipticRegularity.Kinetic.Equation.Energy
import PDEResLib.EllipticRegularity.Kinetic.Trajectories.Kernel
import PDEResLib.EllipticRegularity.Kinetic.Trajectories.Representation
import PDEResLib.Toolkit.Calculus.Cutoffs.ConcentricBallCutoff
import PDEResLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-!
# Gain of integrability for kinetic subsolutions

The product of a subsolution with a cutoff is a subsolution on the whole space that vanishes at
early times. The trajectory inequality bounds it by averages of its velocity gradient, flux and
source, averages over trajectories map `L²` to `L^p` with `p > 2`, and the energy estimate bounds
the velocity gradient by the subsolution and the source on a larger ball.

## Main results

* `exists_isTest_ball`: cutoffs in phase space with bounds of the kinetic derivatives.
* `exists_eLpNorm_grad_le_of_isEllipticSub`: the energy estimate on balls.
* `exists_ae_ofReal_le_lintegral_trajectory`, `exists_eLpNorm_le_of_isKineticSub_univ`: the
  trajectory inequality and the gain of integrability for subsolutions on the whole space that
  vanish at early times.
* `exists_eLpNorm_le_of_isEllipticSub`: the gain of integrability on balls.
-/

open MeasureTheory Set Filter Topology Metric PDEResLib
open scoped ENNReal NNReal ContDiff Convolution

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- **Cutoffs between balls of phase space** inside `B_R`, with bounds of the velocity gradient and
of the transport derivative by `C / (r - ρ) ≥ 1`. -/
theorem exists_isTest_ball (d : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ r : ℝ, 0 ≤ ρ → ρ < r → r ≤ R → 1 ≤ C / (r - ρ) ∧
      ∃ η : Phase d → ℝ, IsTest (ball 0 r) η ∧ (∀ z ∈ ball 0 ρ, η z = 1) ∧
        (∀ z, η z ∈ Icc (0 : ℝ) 1) ∧ (∀ z, ‖vGrad η z‖ ≤ C / (r - ρ)) ∧
        ∀ z, |transport η z| ≤ C / (r - ρ) := by
  refine ⟨4 * (1 + |R|), by positivity, fun ρ r hρ h hR ↦ ?_⟩
  have hδ : 0 < r - ρ := sub_pos.2 h
  have hR' := le_abs_self R
  obtain ⟨η, h1, h2, h3, h4, h5, h6⟩ := exists_cutoff_ball_of_finiteDimensional (0 : Phase d) h
  have h7 : 4 / (r - ρ) ≤ 4 * (1 + |R|) / (r - ρ) := by gcongr; linarith [abs_nonneg R]
  refine ⟨(one_le_div hδ).2 (by linarith), η, ⟨h1, h2, h3⟩, h4, h5, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [vGrad, LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦
      ((fderiv ℝ η z).le_of_opNorm_le ((h6 z).trans h7) _).trans_eq (by simp [Prod.norm_def])
  · by_cases hz : z ∈ tsupport η
    · have h8 : ‖z‖ < r := by simpa using h3 hz
      have h9 : ‖z.2.2‖ ≤ 1 + |R| := by linarith [(norm_snd_le z.2).trans (norm_snd_le z)]
      exact ((fderiv ℝ η z).le_of_opNorm_le_of_le (h6 z) (b := 1 + |R|)
        (by simp [Prod.norm_def, h9])).trans_eq (by ring)
    · rw [transport_of_notMem_tsupport hz, abs_zero]
      positivity

/-! ### The velocity gradient on a smaller ball -/

/-- Functions that are locally in `L^p` on a ball are in `L^p` of smaller balls. -/
theorem memLp_ball_of_lt {V : Type*} [NormedAddCommGroup V] {p : ℝ≥0∞} {u : Phase d → V} {s r : ℝ}
    (hu : ∀ K ⊆ ball 0 r, IsCompact K → MemLp u p (volume.restrict K)) (h : s < r) :
    MemLp u p (volume.restrict (ball 0 s)) :=
  (hu _ (closedBall_subset_ball h) (isCompact_closedBall _ _)).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)

/-- The energy estimate with a cutoff between two balls, as an inequality for integrals. -/
private theorem exists_setIntegral_sq_grad_le (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s r : ℝ) (f G : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)),
      0 ≤ s → s < r → r ≤ R → IsEllipticSub (ball 0 r) lam Lam f H S G →
      (∀ᵐ z ∂volume.restrict (ball 0 r), 0 ≤ f z) → (∀ z, 0 ≤ G z) →
      MemLp f 2 (volume.restrict (ball 0 r)) → MemLp G 2 (volume.restrict (ball 0 r)) →
      ∫ z in ball 0 s, ‖H z‖ ^ 2 ≤
        C / (r - s) ^ 2 * ((∫ z in ball 0 r, f z ^ 2) + ∫ z in ball 0 r, G z ^ 2) := by
  obtain ⟨C, hC, hE⟩ := exists_energy_le (d := d) hlam Lam
  obtain ⟨L, -, hL⟩ := exists_isTest_ball d R
  refine ⟨C * (3 * L ^ 2), by positivity, fun s r f G H S hs hsr hrR h hf hG hfm hGm ↦ ?_⟩
  obtain ⟨h1, η, hη, hη1, hη01, hN, hT⟩ := hL s r hs hsr hrR
  have hi := (memLp_smul_of_support_left hη.hasCompactSupport
    (h.sub.memLp_grad _ hη.tsupport_subset hη.hasCompactSupport) hη.contDiff.continuous
      fun _ ↦ image_eq_zero_of_notMem_tsupport).integrable_norm_pow two_ne_zero
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hi
  refine ((setIntegral_congr_fun measurableSet_ball fun z hz ↦ by simp [hη1 z hz]).trans_le
    (setIntegral_le_integral hi (.of_forall fun z ↦ by positivity))).trans
      ((hE _ f G η H S isOpen_ball h hf hG (fun K hK _ ↦
        hGm.mono_measure (Measure.restrict_mono hK le_rfl)) hη).trans ?_)
  rw [mul_div_assoc, mul_assoc, ← integral_add hfm.integrable_sq hGm.integrable_sq, mul_div_assoc,
    ← div_pow, ← integral_const_mul (3 * _),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 r) fun z hz ↦ by
      have hz := fun h ↦ hz (hη.tsupport_subset h)
      simp [vGrad_of_notMem_tsupport hz, image_eq_zero_of_notMem_tsupport hz]]
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall fun z ↦ by positivity)
    ((hfm.integrable_sq.add hGm.integrable_sq).const_mul _) (.of_forall fun z ↦ ?_)) hC
  have h2 : η z ^ 2 ≤ 1 := pow_le_one₀ (hη01 z).1 (hη01 z).2
  have h3 : |η z * transport η z| ≤ 1 * (L / (r - s)) := by
    rw [abs_mul, abs_of_nonneg (hη01 z).1]
    exact mul_le_mul (hη01 z).2 (hT z) (abs_nonneg _) zero_le_one
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (hN z) 2
  have h5 := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans h1)
  have h6 : ‖vGrad η z‖ ^ 2 + |η z * transport η z| + η z ^ 2 ≤ 3 * (L / (r - s)) ^ 2 := by
    linarith
  exact (add_le_add (mul_le_mul_of_nonneg_left h6 (sq_nonneg (f z)))
    (mul_le_mul_of_nonneg_right (show _ ≤ 3 * (L / (r - s)) ^ 2 by linarith)
      (sq_nonneg (G z)))).trans_eq (by ring)

/-- **The energy estimate on balls**: the velocity gradient of a nonnegative subsolution on a
smaller ball is bounded in `L²` by the subsolution and the source on the larger ball. -/
theorem exists_eLpNorm_grad_le_of_isEllipticSub (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s r : ℝ) (f G : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)),
      0 ≤ s → s < r → r ≤ R → IsEllipticSub (ball 0 r) lam Lam f H S G →
      (∀ᵐ z ∂volume.restrict (ball 0 r), 0 ≤ f z) → (∀ z, 0 ≤ G z) →
      eLpNorm H 2 (volume.restrict (ball 0 s)) ≤ ENNReal.ofReal (C / (r - s)) *
        (eLpNorm f 2 (volume.restrict (ball 0 r)) + eLpNorm G 2 (volume.restrict (ball 0 r))) := by
  obtain ⟨C, hC, hE⟩ := exists_setIntegral_sq_grad_le d hlam Lam R
  refine ⟨C + 1, by positivity, fun s r f G H S hs hsr hrR h hf hG ↦ ?_⟩
  have hδ : 0 < r - s := sub_pos.2 hsr
  by_cases hfin : eLpNorm f 2 (volume.restrict (ball 0 r)) +
      eLpNorm G 2 (volume.restrict (ball 0 r)) = ⊤
  · rw [hfin, ENNReal.mul_top (by simpa using by positivity)]
    exact le_top
  obtain ⟨hf', hG'⟩ := ENNReal.add_ne_top.1 hfin
  have hfm := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hf'.lt_top
  have hGm := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hG'.lt_top
  have hHm := memLp_ball_of_lt h.sub.memLp_grad hsr
  have key := hE s r f G H S hs hsr hrR h hf hG hfm hGm
  rw [L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two hHm,
    L2Convergence.integral_sq_eq_sq_toReal_eLpNorm_two hfm,
    L2Convergence.integral_sq_eq_sq_toReal_eLpNorm_two hGm] at key
  rw [← ENNReal.ofReal_toReal hHm.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_add hf' hG']
  refine ENNReal.ofReal_le_ofReal (le_of_sq_le_sq (key.trans ?_) (by positivity))
  rw [mul_pow, div_pow]
  gcongr
  · nlinarith
  · nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := eLpNorm f 2 (volume.restrict (ball 0 r))))
      (ENNReal.toReal_nonneg (a := eLpNorm G 2 (volume.restrict (ball 0 r))))]

/-! ### Subsolutions on the whole space that vanish at early times -/

/-- **The trajectory inequality without the average term**: a subsolution on the whole space that
vanishes for `t ≤ -R` is bounded on `B_R` by averages of the gradient, the flux and the source. -/
theorem exists_ae_ofReal_le_lintegral_trajectory (d : ℕ) (R : ℝ) :
    ∃ R₀ C : ℝ, 0 ≤ C ∧ ∀ (F g : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)),
      IsKineticSub univ F H S g → (∀ z : Phase d, z.1 ≤ -R → F z = 0) →
      ∀ᵐ z ∂volume.restrict (ball 0 R), ENNReal.ofReal (F z) ≤ ENNReal.ofReal C *
        ∫⁻ c, (‖H (kmul z c)‖ₑ + ‖S (kmul z c)‖ₑ + ‖g (kmul z c)‖ₑ) ∂trajectoryMeasure d R₀ 1 := by
  let ψ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨C, hC, h⟩ := exists_ae_le_trajectory (ψ := ψ.normed volume) ψ.contDiff_normed
    ψ.nonneg_normed ψ.integral_normed ψ.tsupport_normed_eq.subset (2 * |R| + 1)
  refine ⟨2 * |R| + 1, C, hC, fun F g H S hF h0 ↦ ?_⟩
  have hc : Continuous fun q : Phase d × ℝ × _ ↦ kmul q.1 (trajectory q.2.1 q.2.2) :=
    contDiff_kmul.continuous.comp
      (continuous_fst.prodMk (contDiff_trajectory.continuous.comp continuous_snd))
  filter_upwards [h univ (ball 0 R) _ F g H S isOpen_univ measurableSet_ball
    (((isCompact_closedBall 0 R).prod (isCompact_Icc.prod (isCompact_closedBall 0 1))).image hc)
    (subset_univ _) hF (fun z hz σ hσ m hm ↦
      ⟨(z, σ, m), ⟨ball_subset_closedBall hz, hσ, hm⟩, rfl⟩) _ (by positivity) le_rfl,
    ae_restrict_mem measurableSet_ball] with z hz hzR
  have h1 : z.1 < R := (le_abs_self _).trans_lt ((norm_fst_le z).trans_lt (by simpa using hzR))
  have h2 := le_self_pow₀ (a := 2 * |R| + 1) (by linarith [abs_nonneg R]) four_ne_zero
  have h3 (m) : F (kmul z (trajectory (2 * |R| + 1) m)) = 0 := h0 _ <| by
    simp only [kmul, trajectory]
    linarith [le_abs_self R]
  simpa [h3] using hz

/-- The gradient, the flux and the source of a subsolution on the whole space are measurable. -/
theorem IsKineticSub.aemeasurable_eNorm_add {f g : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsKineticSub univ f H S g) :
    AEMeasurable (fun z ↦ ‖H z‖ₑ + ‖S z‖ₑ + ‖g z‖ₑ) volume := by
  have hm {V : Type} [NormedAddCommGroup V] {u : Phase d → V}
      (hu : ∀ K ⊆ univ, IsCompact K → IntegrableOn u K) : AEMeasurable (‖u ·‖ₑ) volume :=
    (locallyIntegrable_iff.2 fun K hK ↦ hu K (subset_univ K) hK).aestronglyMeasurable.eNorm
  have hL {V : Type} [NormedAddCommGroup V] {u : Phase d → V}
      (hu : ∀ K ⊆ univ, IsCompact K → MemLp u 2 (volume.restrict K)) :
      AEMeasurable (‖u ·‖ₑ) volume := hm fun K hK hKc ↦
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
    (hu K hK hKc).integrable one_le_two
  exact ((hL h.memLp_grad).add (hL h.memLp_flux)).add (hm h.integrableOn)

/-- **Gain of integrability for subsolutions on the whole space** that vanish for `t ≤ -R`. -/
theorem exists_eLpNorm_le_of_isKineticSub_univ (d : ℕ) :
    ∃ p : ℝ, 2 < p ∧ ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (F g : Phase d → ℝ)
      (H S : Phase d → EuclideanSpace ℝ (Fin d)), IsKineticSub univ F H S g →
      (∀ᵐ z ∂volume.restrict (ball 0 R), 0 ≤ F z) → (∀ z : Phase d, z.1 ≤ -R → F z = 0) →
      eLpNorm F (ENNReal.ofReal p) (volume.restrict (ball 0 R)) ≤ ENNReal.ofReal C *
        eLpNorm (fun z ↦ ‖H z‖ₑ + ‖S z‖ₑ + ‖g z‖ₑ) 2 volume := by
  obtain ⟨p, hp, hK⟩ := exists_eLpNorm_lintegral_trajectoryMeasure_le d
  refine ⟨p, hp, fun R ↦ ?_⟩
  obtain ⟨R₀, C₁, hC₁, h1⟩ := exists_ae_ofReal_le_lintegral_trajectory d R
  obtain ⟨C₂, hC₂, h2⟩ := hK R₀ 1
  refine ⟨C₁ * C₂, by positivity, fun F g H S h hF h0 ↦ ?_⟩
  have hFm : AEStronglyMeasurable F (volume.restrict (ball 0 R)) :=
    (h.memLp _ (subset_univ _) (isCompact_closedBall 0 R)).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  rw [ENNReal.ofReal_mul hC₁, mul_assoc]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ hFm ?_).trans (mul_le_mul_right
    ((eLpNorm_restrict_le _ _ _ _).trans
      (h2 _ h.aemeasurable_eNorm_add)) _)
  filter_upwards [h1 F g H S h h0, hF] with z hz hz0
  simpa [Real.eNorm_of_nonneg hz0] using hz

/-! ### The gain of integrability -/

/-- The size of the gradient, the flux and the source of the product of a subsolution with a cutoff
at one point. -/
private theorem norm_cutoff_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {H S N : V} {f G T η Lam L : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) (hG : 0 ≤ G) (hLam : 0 ≤ Lam)
    (hL : 1 ≤ L) (hS : ‖S‖ ≤ Lam * ‖H‖) (hN : ‖N‖ ≤ L) (hT : |T| ≤ L) :
    ‖η • H + f • N‖ + ‖η • S‖ + |η * (Lam * ‖H‖ + G) + f * T - inner ℝ S N| ≤
      3 * (1 + Lam) * L * (‖H‖ + |f| + G) := by
  have hη' {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : |η| * a ≤ b :=
    (mul_le_of_le_one_left ha ((abs_of_nonneg hη.1).trans_le hη.2)).trans h
  have hH := norm_nonneg H
  have h1 : ‖η • H + f • N‖ ≤ ‖H‖ + |f| * L := norm_add_le_of_le
    ((norm_smul η H).trans_le (hη' hH le_rfl)) ((norm_smul f N).trans_le (by gcongr; rfl))
  have h2 : ‖η • S‖ ≤ Lam * ‖H‖ := (norm_smul η S).trans_le (hη' (norm_nonneg _) hS)
  have h3 : |inner ℝ S N| ≤ Lam * ‖H‖ * L :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hS hN (norm_nonneg _) (by positivity))
  have h4 : |η * (Lam * ‖H‖ + G)| ≤ Lam * ‖H‖ + G := by
    rw [abs_mul]
    exact hη' (abs_nonneg _) (abs_of_nonneg (by positivity)).le
  have h5 : |f * T| ≤ |f| * L := by rw [abs_mul]; gcongr
  have h6 := abs_add_le (η * (Lam * ‖H‖ + G)) (f * T)
  have h7 := abs_sub (η * (Lam * ‖H‖ + G) + f * T) (inner ℝ S N)
  have h8 : 0 ≤ (L - 1) * ((1 + 2 * Lam) * ‖H‖ + G) := mul_nonneg (by linarith) (by positivity)
  have h9 : 0 ≤ L * (2 * ‖H‖ + (1 + 3 * Lam) * |f| + (2 + 3 * Lam) * G) := by positivity
  linarith

/-- Cutoffs between two balls for which the gradient, the flux and the source of the product with a
subsolution are bounded in `L²` by those of the subsolution. -/
private theorem exists_cutoff_eLpNorm_le (d : ℕ) {Lam : ℝ} (hLam : 0 ≤ Lam) (R : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ρ s r lam : ℝ) (f G : Phase d → ℝ)
      (H S : Phase d → EuclideanSpace ℝ (Fin d)), 0 < ρ → ρ < s → s < r → r ≤ R →
      IsEllipticSub (ball 0 r) lam Lam f H S G → (∀ z, 0 ≤ G z) →
      ∃ η : Phase d → ℝ, IsTest (ball 0 r) η ∧ (∀ z ∈ ball 0 ρ, η z = 1) ∧
        (∀ z, η z ∈ Icc (0 : ℝ) 1) ∧
        eLpNorm (fun z ↦ ‖η z • H z + f z • vGrad η z‖ₑ + ‖η z • S z‖ₑ +
          ‖η z * (Lam * ‖H z‖ + G z) + f z * transport η z - inner ℝ (S z) (vGrad η z)‖ₑ) 2 volume ≤
        ENNReal.ofReal (A / (s - ρ)) * (eLpNorm H 2 (volume.restrict (ball 0 s)) +
          eLpNorm f 2 (volume.restrict (ball 0 s)) + eLpNorm G 2 (volume.restrict (ball 0 s))) := by
  obtain ⟨L, hL0, hL⟩ := exists_isTest_ball d R
  refine ⟨3 * (1 + Lam) * L, by positivity, fun ρ s r lam f G H S hρ hρs hsr hrR h hG ↦ ?_⟩
  obtain ⟨h1, η, hη, hη1, hη01, hN, hT⟩ := hL ρ s hρ.le hρs (hsr.le.trans hrR)
  have hη' : IsTest (ball 0 r) η := { hη with
    tsupport_subset := hη.tsupport_subset.trans (ball_subset_ball hsr.le) }
  have hm := (h.sub.mul_cutoff hη' fun z ↦ (hη01 z).1).aemeasurable_eNorm_add
  refine ⟨η, hη', hη1, hη01, (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (c := ENNReal.ofReal _)
    (g := (ball 0 s).indicator fun z ↦ ‖H z‖ + ‖f z‖ + G z) 2 hm.aestronglyMeasurable ?_).trans
      (mul_le_mul_right ?_ _)⟩
  · filter_upwards [(ae_restrict_iff' measurableSet_ball).1 h.flux.upper] with z hz
    by_cases hzη : z ∈ tsupport η
    · have h0 : 0 ≤ ‖H z‖ + ‖f z‖ + G z := by have := hG z; positivity
      rw [indicator_of_mem (hη.tsupport_subset hzη), Real.eNorm_of_nonneg h0,
        ← ENNReal.ofReal_mul' h0, mul_div_assoc]
      simp only [eNorm_eq_self, ← ofReal_norm]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (norm_cutoff_le (hη01 z) (hG z) hLam h1
        (hz (hη'.tsupport_subset hzη)) (hN z) (hT z))
    · simp [vGrad_of_notMem_tsupport hzη, transport_of_notMem_tsupport hzη,
        image_eq_zero_of_notMem_tsupport hzη]
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
      ← eLpNorm_norm H (memLp_ball_of_lt h.sub.memLp_grad hsr).aestronglyMeasurable,
      ← eLpNorm_norm f (memLp_ball_of_lt h.sub.memLp hsr).aestronglyMeasurable]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add_left (eLpNorm_add_le one_le_two) _)

/-- **Gain of integrability**: on a smaller ball a nonnegative subsolution is in `L^p` for some
`p > 2`, with a bound by its `L²` norm on the larger ball. -/
theorem exists_eLpNorm_le_of_isEllipticSub (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) (R : ℝ) :
    ∃ p C γ : ℝ, 2 < p ∧ 0 < C ∧ 0 ≤ γ ∧ ∀ (ρ r : ℝ) (f G : Phase d → ℝ)
      (H S : Phase d → EuclideanSpace ℝ (Fin d)), 0 < ρ → ρ < r → r ≤ R →
      IsEllipticSub (ball 0 r) lam Lam f H S G → (∀ᵐ z ∂volume.restrict (ball 0 r), 0 ≤ f z) →
      (∀ z, 0 ≤ G z) → eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball 0 ρ)) ≤
        ENNReal.ofReal (C * (r - ρ) ^ (-γ)) * (eLpNorm f 2 (volume.restrict (ball 0 r)) +
          eLpNorm G 2 (volume.restrict (ball 0 r))) := by
  obtain ⟨p, hp, hK⟩ := exists_eLpNorm_le_of_isKineticSub_univ d
  obtain ⟨C₁, hC₁, h1⟩ := hK R
  obtain ⟨C₂, hC₂, h2⟩ := exists_eLpNorm_grad_le_of_isEllipticSub d hlam Lam R
  obtain ⟨A, hA, h3⟩ := exists_cutoff_eLpNorm_le d hLam R
  refine ⟨p, 4 * (C₁ * A * (C₂ + |R|)) + 1, 2, hp, by positivity, zero_le_two,
    fun ρ r f G H S hρ hρr hrR h hf hG ↦ ?_⟩
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ, 0 < δ ∧ r = ρ + δ + δ := ⟨(r - ρ) / 2, by linarith, by ring⟩
  obtain ⟨η, hη, hη1, hη01, h4⟩ :=
    h3 ρ (ρ + δ) _ lam f G H S hρ (by linarith) (by linarith) hrR h hG
  have h5 := h1 _ _ _ _ (h.sub.mul_cutoff hη fun z ↦ (hη01 z).1) (ae_restrict_of_ae <| by
      filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hf] with z hz
      by_cases hzη : z ∈ tsupport η
      · exact mul_nonneg (hη01 z).1 (hz (hη.tsupport_subset hzη))
      · simp [image_eq_zero_of_notMem_tsupport hzη]) fun z hz ↦ by
    have hzη : z ∉ tsupport η := fun hzη ↦ by
      have := (norm_fst_le z).trans_lt (mem_ball_zero_iff.1 (hη.tsupport_subset hzη))
      linarith [neg_abs_le z.1, Real.norm_eq_abs z.1]
    simp [image_eq_zero_of_notMem_tsupport hzη]
  have h6 := h2 (ρ + δ) _ f G H S (by linarith) (by linarith) hrR h hf hG
  have hμ := Measure.restrict_mono_set (volume : Measure (Phase d))
    (ball_subset_ball (x := 0) (show ρ + δ ≤ ρ + δ + δ by linarith))
  have h7 := add_le_add (eLpNorm_mono_measure (p := 2) f hμ) (eLpNorm_mono_measure (p := 2) G hμ)
  rw [add_sub_cancel_left] at h4 h6
  have hR : 1 ≤ |R| / δ := (one_le_div hδ).2 (by linarith [le_abs_self R])
  have hC : C₁ * (A / δ * (C₂ / δ + 1)) ≤
      (4 * (C₁ * A * (C₂ + |R|)) + 1) * (ρ + δ + δ - ρ) ^ (-2 : ℝ) := by
    rw [show ρ + δ + δ - ρ = 2 * δ by ring, Real.rpow_neg (by positivity), Real.rpow_two]
    calc _ ≤ C₁ * (A / δ * (C₂ / δ + |R| / δ)) := by gcongr
      _ = 4 * (C₁ * A * (C₂ + |R|)) * ((2 * δ) ^ 2)⁻¹ := by field_simp; ring
      _ ≤ _ := by gcongr; linarith
  refine (eLpNorm_congr_ae ((ae_restrict_mem measurableSet_ball).mono fun z hz ↦ by
    simp [hη1 z hz])).trans_le (((eLpNorm_mono_measure _ (Measure.restrict_mono
      (ball_subset_ball (show ρ ≤ R by linarith)) le_rfl)).trans h5).trans
        (le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)))
  rw [ENNReal.ofReal_mul hC₁, ENNReal.ofReal_mul (by positivity), mul_assoc, mul_assoc,
    ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
  rw [add_assoc] at h4
  exact mul_le_mul_right (h4.trans (mul_le_mul_right (add_le_add h6 h7) _)) _

end EllipticRegularity.Kinetic
