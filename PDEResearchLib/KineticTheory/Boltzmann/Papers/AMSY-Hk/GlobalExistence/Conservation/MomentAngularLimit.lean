import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Conservation.MomentRemainder
import PDEResearchLib.KineticTheory.Boltzmann.Conservation

/-! # Removing the velocity cutoff in a fixed pair's angular integral -/

open Filter MeasureTheory Metric PDEResLib
open scoped InnerProductSpace NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- Eventually along `atTop` in the variable `R : ℕ`, `angularRemainder K (hydroMomentTest R i : V
→ ℂ) v w σ` equals `angularRemainder K (fun x => (hydroPoly (0 : V) 1 i x : ℂ)) v w σ`. -/
private theorem angularRemainder_hydroMomentTest_eventually_eq (K : CollisionKernel 3)
    (i : HydroIdx 3) (v w : V) (σ : sphere (0 : V) 1) :
    ∀ᶠ R : ℕ in atTop, angularRemainder K (hydroMomentTest R i : V → ℂ) v w σ =
      angularRemainder K (fun x => (hydroPoly (0 : V) 1 i x : ℂ)) v w σ := by
  filter_upwards [hydroMomentTest_eventually_eq i v,
    hydroMomentTest_eventually_eq i (postVel v w σ)] with R hv hy
  rw [angularRemainder, angularRemainder, hv.eq_of_nhds, hy.eq_of_nhds, hv.fderiv_eq]

/-- The fixed-pair angular majorant used for the hydrodynamic moment cutoff,
including the momentum-transfer term. -/
def hydroMomentPairMajorant (K : CollisionKernel 3) (L M : ℝ) (v w : V) : ℝ :=
  (M + L * ‖v‖ + L) * (‖v - w‖ ^ 2 / 2) * momentumTransferCrossSection K (v - w) +
    (M + L * ‖v‖) * ‖momentumTransfer K (v - w)‖

/-- Assume `HasFiniteMomentumTransfer K`, `φ` is differentiable, `fderiv ℝ φ` is Lipschitz with
constant `L`, and `‖fderiv ℝ φ 0‖ ≤ M`. Then the norm of `(∫ σ, angularRemainder K φ v w σ
∂sphereMeasure 3) + fderiv ℝ φ v (momentumTransfer K (v - w))` is bounded above by
`hydroMomentPairMajorant K L M v w`. -/
private theorem norm_hydroMomentPair_le {K : CollisionKernel 3}
    (hK : HasFiniteMomentumTransfer K) {φ : V → ℂ} (hφ : Differentiable ℝ φ)
    {L : ℝ≥0} (hL : LipschitzWith L (fderiv ℝ φ)) {M : ℝ} (hM : ‖fderiv ℝ φ 0‖ ≤ M)
    (v w : V) :
    ‖(∫ σ, angularRemainder K φ v w σ ∂sphereMeasure 3) +
      fderiv ℝ φ v (momentumTransfer K (v - w))‖ ≤ hydroMomentPairMajorant K L M v w := by
  have hb := (hK.integrable_B_mul_one_sub (v - w)).const_mul
    ((M + (L : ℝ) * ‖v‖ + L) * (‖v - w‖ ^ 2 / 2))
  have hAng : ‖∫ σ, angularRemainder K φ v w σ ∂sphereMeasure 3‖ ≤
      (M + (L : ℝ) * ‖v‖ + L) * (‖v - w‖ ^ 2 / 2) *
        momentumTransferCrossSection K (v - w) := by
    rw [momentumTransferCrossSection, ← integral_const_mul]
    refine norm_integral_le_of_norm_le hb (ae_of_all _ fun σ => ?_)
    refine (norm_angularRemainder_le_of_lipschitz_fderiv K hφ hL hM v w σ).trans_eq ?_
    rw [postVel_sub_self_eq_neg, norm_neg, norm_postVelStar_zero_sq_eq _ (norm_eq_of_mem_sphere σ)]
    ring
  have hv : ‖fderiv ℝ φ v‖ ≤ M + (L : ℝ) * ‖v‖ := by
    have h := hL.dist_le_mul v 0
    rw [dist_eq_norm, dist_zero_right] at h
    have he : fderiv ℝ φ v = (fderiv ℝ φ v - fderiv ℝ φ 0) + fderiv ℝ φ 0 :=
      (sub_add_cancel _ _).symm
    exact (congrArg norm he).le.trans ((norm_add_le _ _).trans
      ((add_le_add h hM).trans_eq (add_comm _ _)))
  exact (norm_add_le _ _).trans (add_le_add hAng
    (((fderiv ℝ φ v).le_opNorm _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))))

/-- Removal of the velocity cutoff in the inner angular integral for the
collision invariants. The dominating function uses only finite momentum transfer. -/
theorem tendsto_integral_angularRemainder_hydroMomentTest {K : CollisionKernel 3}
    (hK : HasFiniteMomentumTransfer K) (i : HydroIdx 3) (v w : V) :
    Tendsto (fun R : ℕ =>
      ∫ σ, angularRemainder K (hydroMomentTest R i : V → ℂ) v w σ ∂sphereMeasure 3) atTop
      (𝓝 (∫ σ, angularRemainder K (fun x => (hydroPoly (0 : V) 1 i x : ℂ)) v w σ
        ∂sphereMeasure 3)) := by
  obtain ⟨L, hL⟩ := exists_lipschitz_fderiv_hydroMomentTest i
  let M := ‖fderiv ℝ (fun x => (hydroPoly (0 : V) 1 i x : ℂ)) 0‖
  let W (σ : sphere (0 : V) 1) :=
    K.B (v - w) σ * (1 - ⟪v - w, (σ : V)⟫_ℝ / ‖v - w‖)
  let C := (M + (L : ℝ) * ‖v‖ + L) * (‖v - w‖ ^ 2 / 2)
  have hW : Integrable W (sphereMeasure 3) := hK.integrable_B_mul_one_sub _
  apply tendsto_integral_filter_of_dominated_convergence (fun σ => C * W σ)
  · exact Eventually.of_forall fun R =>
      (hK.integrable_angularRemainder (hydroMomentTest R i).differentiable
        (SchwartzMap.norm_le_seminorm ℝ (hydroMomentTest R i)) (hL R) v w).aestronglyMeasurable
  · filter_upwards [hydroMomentTest_eventually_eq i 0] with R h0
    refine ae_of_all _ fun σ => ?_
    have hm : ‖fderiv ℝ (hydroMomentTest R i : V → ℂ) 0‖ ≤ M :=
      (congrArg norm h0.fderiv_eq).le
    refine (norm_angularRemainder_le_of_lipschitz_fderiv K
      (hydroMomentTest R i).differentiable (hL R) hm v w σ).trans_eq ?_
    rw [postVel_sub_self_eq_neg, norm_neg, norm_postVelStar_zero_sq_eq _ (norm_eq_of_mem_sphere σ)]
    dsimp [C, W]
    ring
  · exact hW.const_mul C
  · exact ae_of_all _ fun σ =>
      tendsto_const_nhds.congr' ((angularRemainder_hydroMomentTest_eventually_eq K i v w σ).mono
        fun _ h => h.symm)

/-- Velocity cutoff convergence for the weak collision functional under
integrability of its fixed-pair majorant. -/
theorem tendsto_weakCollision_hydroMomentTest_of_integrable {K : CollisionKernel 3}
    (hK : HasFiniteMomentumTransfer K) (hk : Measurable K.kin) (i : HydroIdx 3)
    {f : V → ℝ} (hf : AEMeasurable f)
    (hMajorant : ∀ L M : ℝ, 0 ≤ L → 0 ≤ M → Integrable
      (fun p : V × V => |f p.2 * f p.1| * hydroMomentPairMajorant K L M p.1 p.2)
        ((volume : Measure V).prod volume)) :
    Tendsto (fun R : ℕ => weakCollision K f f (hydroMomentTest R i : V → ℂ)) atTop
      (𝓝 (weakCollision K f f (fun v => (hydroPoly (0 : V) 1 i v : ℂ)))) := by
  let μ := (volume : Measure V).prod (volume : Measure V)
  let φ (R : ℕ) := (hydroMomentTest R i : V → ℂ)
  let ψ (v : V) := (hydroPoly (0 : V) 1 i v : ℂ)
  let g (a : V → ℂ) (p : V × V) :=
    (f p.2 * f p.1) • ((∫ σ, angularRemainder K a p.1 p.2 σ ∂sphereMeasure 3) +
      fderiv ℝ a p.1 (momentumTransfer K (p.1 - p.2)))
  obtain ⟨L, hL⟩ := exists_lipschitz_fderiv_hydroMomentTest i
  let M := ‖fderiv ℝ ψ 0‖
  let W (p : V × V) := |f p.2 * f p.1| * hydroMomentPairMajorant K L M p.1 p.2
  have hInt : Integrable W μ := hMajorant L M L.property (norm_nonneg _)
  have hm (R : ℕ) : AEStronglyMeasurable (g (φ R)) μ := by
    have hφ := (hydroMomentTest R i).continuous
    have hD := (hL R).continuous
    have hA : StronglyMeasurable (fun p : V × V =>
        ∫ σ, angularRemainder K (φ R) p.1 p.2 σ ∂sphereMeasure 3) :=
      (stronglyMeasurable_angularRemainder K hk hK.measurable_ang hφ hD).integral_prod_right'
    have hM : StronglyMeasurable (fun p : V × V =>
        fderiv ℝ (φ R) p.1 (momentumTransfer K (p.1 - p.2))) :=
      (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
        ((hD.comp continuous_fst).stronglyMeasurable.prodMk
          (((measurable_momentumTransfer K hk hK.measurable_ang).comp
            (measurable_fst.sub measurable_snd)).stronglyMeasurable))
    exact (hf.comp_snd.mul hf.comp_fst).aestronglyMeasurable.smul
      (hA.add hM).aestronglyMeasurable
  have hB : ∀ᶠ R : ℕ in atTop, ∀ᵐ p ∂μ, ‖g (φ R) p‖ ≤ W p := by
    filter_upwards [hydroMomentTest_eventually_eq i 0] with R h0
    refine ae_of_all _ fun p => ?_
    have hm₀ : ‖fderiv ℝ (φ R) 0‖ ≤ M := (congrArg norm h0.fderiv_eq).le
    change ‖(f p.2 * f p.1) • _‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_hydroMomentPair_le hK
      (hydroMomentTest R i).differentiable (hL R) hm₀ p.1 p.2) (abs_nonneg _)
  have hlim (p : V × V) : Tendsto (fun R => g (φ R) p) atTop (𝓝 (g ψ p)) := by
    have hDeriv : Tendsto (fun R : ℕ =>
        fderiv ℝ (φ R) p.1 (momentumTransfer K (p.1 - p.2))) atTop
        (𝓝 (fderiv ℝ ψ p.1 (momentumTransfer K (p.1 - p.2)))) := by
      apply tendsto_const_nhds.congr'
      exact (hydroMomentTest_eventually_eq i p.1).mono fun _ h =>
        congrArg (fun L : V →L[ℝ] ℂ => L (momentumTransfer K (p.1 - p.2))) h.fderiv_eq.symm
    exact tendsto_const_nhds.smul
      ((tendsto_integral_angularRemainder_hydroMomentTest hK i p.1 p.2).add hDeriv)
  have hConv := tendsto_integral_filter_of_dominated_convergence W
    (Eventually.of_forall hm) hB hInt (ae_of_all _ hlim)
  have hEq : ∀ᶠ R : ℕ in atTop, (∫ p, g (φ R) p ∂μ) = weakCollision K f f (φ R) := by
    filter_upwards [hB] with R hR
    rw [integral_prod _ (hInt.mono' (hm R) hR)]
    rfl
  have hgψ : Integrable (g ψ) μ := by
    refine hInt.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm (ae_of_all _ hlim)) ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 hB
    have hAll : ∀ᵐ p ∂μ, ∀ R : ℕ, N ≤ R → ‖g (φ R) p‖ ≤ W p :=
      ae_all_iff.2 fun R => by
        by_cases hR : N ≤ R
        · exact (hN R hR).mono fun _ h _ => h
        · exact ae_of_all _ fun _ h => (hR h).elim
    filter_upwards [hAll] with p hp
    exact le_of_tendsto (hlim p).norm ((eventually_ge_atTop N).mono fun R hR => hp R hR)
  rw [integral_prod _ hgψ] at hConv
  exact hConv.congr' hEq

/-- Hard potentials of order at most one need no more than the fourth
polynomial velocity moment for the localized conservation tests. -/
theorem exists_hydroMomentPairMajorant_le_bracket {K : CollisionKernel 3} {γ L M : ℝ}
    (hK : HasFiniteMomentumTransfer K) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ v w : V,
      hydroMomentPairMajorant K L M v w ≤ C * (bracket v ^ 4 * bracket w ^ 4) := by
  obtain ⟨A, hA, hCross⟩ := momentumTransferCrossSection_eq_mul_kin K
  obtain ⟨B, hB, hRem⟩ := hK.remainderWeight_le
  refine ⟨(M + 2 * L) * (6 * A + 6 * B), by positivity, fun v w => ?_⟩
  let z := v - w
  let b := bracket v * bracket w
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le (one_le_bracket _) (one_le_bracket _)
  have hv : ‖v‖ ≤ b := (norm_le_bracket v).trans
    (le_mul_of_one_le_right (le_of_lt (bracket_pos v)) (one_le_bracket w))
  have hw : ‖w‖ ≤ b := (norm_le_bracket w).trans
    (le_mul_of_one_le_left (le_of_lt (bracket_pos w)) (one_le_bracket v))
  have hz : ‖z‖ ≤ 2 * b := (norm_sub_le _ _).trans (by linarith)
  have hpow : ‖z‖ ^ γ ≤ 1 + ‖z‖ := by
    by_cases h : ‖z‖ ≤ 1
    · exact (Real.rpow_le_one (norm_nonneg _) h hγ).trans
        (le_add_of_nonneg_right (norm_nonneg _))
    · exact (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hγ₁ : ‖z‖ ^ γ ≤ ‖z‖).trans
          (le_add_of_nonneg_left zero_le_one)
  have hpow' : K.kin ‖z‖ ≤ 3 * b := by rw [hkin _ (norm_nonneg _)]; linarith
  have hz₀ : 0 ≤ ‖z‖ := norm_nonneg _
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  by_cases hzero : z = 0
  · change (M + L * ‖v‖ + L) * (‖z‖ ^ 2 / 2) * momentumTransferCrossSection K z +
      (M + L * ‖v‖) * ‖momentumTransfer K z‖ ≤ _
    rw [hzero]
    simp [momentumTransfer]
    positivity
  have hD : ‖momentumTransfer K z‖ ≤ 6 * B * b ^ 2 := by
    have hh := (norm_momentumTransfer_le hK hK (fun _ _ => le_rfl) z).trans
      (mul_le_mul_of_nonneg_left (hRem z) (inv_nonneg.2 hz₀))
    have hz₁ : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hzero
    calc
      _ ≤ B * (K.kin ‖z‖ * ‖z‖) := hh.trans_eq (by field_simp <;> ring)
      _ ≤ B * (3 * b * (2 * b)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hpow' hz hz₀ (by positivity)) hB
      _ = _ := by ring
  have hC : M + L * ‖v‖ + L ≤ (M + 2 * L) * b := by
    nlinarith [mul_le_mul_of_nonneg_left hv hL, mul_le_mul_of_nonneg_left hb hL,
      mul_le_mul_of_nonneg_left hb hM]
  have hZ : ‖z‖ ^ 2 / 2 ≤ 2 * b ^ 2 := by
    nlinarith [pow_le_pow_left₀ hz₀ hz 2]
  have hΛ : momentumTransferCrossSection K z ≤ A * (3 * b) := by
    rw [hCross _ hzero]
    exact mul_le_mul_of_nonneg_left hpow' hA
  have hFirst : (M + L * ‖v‖ + L) * (‖z‖ ^ 2 / 2) * momentumTransferCrossSection K z ≤
      (M + 2 * L) * (6 * A) * b ^ 4 := by
    have hP := mul_le_mul hC hZ (by positivity) (by positivity)
    exact (mul_le_mul hP hΛ (by rw [hCross _ hzero]; exact mul_nonneg hA (K.kin_nonneg _))
      (by positivity)).trans_eq (by ring)
  have hSecond : (M + L * ‖v‖) * ‖momentumTransfer K z‖ ≤
      (M + 2 * L) * (6 * B) * b ^ 4 := by
    have hb₄ : b ^ 3 ≤ b ^ 4 := pow_le_pow_right₀ hb (by norm_num)
    have hC' := (le_add_of_nonneg_right hL : M + L * ‖v‖ ≤ _).trans hC
    calc
      _ ≤ ((M + 2 * L) * b) * (6 * B * b ^ 2) :=
        mul_le_mul hC' hD (norm_nonneg _) (by positivity)
      _ = (M + 2 * L) * (6 * B) * b ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb₄ (by positivity)
  exact (add_le_add hFirst hSecond).trans_eq (by dsimp [b]; ring)

/-- If `K.kin` is measurable and `K.ang` is measurable, then `momentumTransferCrossSection K` is
measurable. -/
theorem measurable_momentumTransferCrossSection {K : CollisionKernel 3}
    (hk : Measurable K.kin) (hb : Measurable K.ang) :
    Measurable (momentumTransferCrossSection K) := by
  have hB : Measurable (fun p : V × sphere (0 : V) 1 => K.B p.1 p.2) :=
    K.measurable_B_comp hk hb measurable_fst (measurable_subtype_coe.comp measurable_snd)
  have hW : Measurable (fun p : V × sphere (0 : V) 1 => 1 - ⟪p.1, (p.2 : V)⟫_ℝ / ‖p.1‖) :=
    measurable_const.sub ((continuous_fst.inner
      (continuous_subtype_val.comp continuous_snd)).measurable.div
        (continuous_norm.comp continuous_fst).measurable)
  have h := (hB.mul hW).stronglyMeasurable.integral_prod_right' (ν := sphereMeasure 3)
  exact h.measurable

/-- A polynomial fourth moment makes the two-velocity majorant integrable
in the hard-potential range of Theorem 1.2. -/
theorem integrable_hydroMomentPairMajorant {K : CollisionKernel 3} {γ L M : ℝ}
    (hK : HasFiniteMomentumTransfer K) (hk : Measurable K.kin)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hL : 0 ≤ L) (hM : 0 ≤ M) {f : V → ℝ} (hf : AEMeasurable f)
    (h4 : Integrable (fun v => bracket v ^ 4 * f v)) :
    Integrable (fun p : V × V => |f p.2 * f p.1| * hydroMomentPairMajorant K L M p.1 p.2)
      ((volume : Measure V).prod volume) := by
  obtain ⟨C, hC, hB⟩ := exists_hydroMomentPairMajorant_le_bracket hK hγ hγ₁ hkin hL hM
  have hZ : Measurable (fun p : V × V => p.1 - p.2) := measurable_fst.sub measurable_snd
  let W (p : V × V) := hydroMomentPairMajorant K L M p.1 p.2
  have hW : Measurable W := by
    unfold W hydroMomentPairMajorant
    exact ((((measurable_const.add (measurable_const.mul measurable_fst.norm)).add
      measurable_const).mul ((hZ.norm.pow_const _).div_const _)).mul
        ((measurable_momentumTransferCrossSection hk hK.measurable_ang).comp hZ)).add
          ((measurable_const.add (measurable_const.mul measurable_fst.norm)).mul
            (((measurable_momentumTransfer K hk hK.measurable_ang).comp hZ).norm))
  have hW₀ (p : V × V) : 0 ≤ W p := by
    unfold W hydroMomentPairMajorant
    have hΛ : 0 ≤ momentumTransferCrossSection K (p.1 - p.2) :=
      integral_nonneg fun σ => mul_nonneg (K.B_nonneg _ _)
        (one_sub_inner_div_norm_nonneg _ (norm_eq_of_mem_sphere σ))
    positivity
  refine ((h4.norm.mul_prod h4.norm).const_mul C).mono'
    (((continuous_abs.measurable.comp_aemeasurable
      (hf.comp_snd.mul hf.comp_fst)).mul hW.aemeasurable).aestronglyMeasurable) ?_
  refine ae_of_all _ fun p => ?_
  change ‖|f p.2 * f p.1| * W p‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hW₀ p))]
  calc
    _ ≤ |f p.2 * f p.1| * (C * (bracket p.1 ^ 4 * bracket p.2 ^ 4)) :=
      mul_le_mul_of_nonneg_left (hB _ _) (abs_nonneg _)
    _ = _ := by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (bracket_pos _).le _)]
      ring

/-- The cutoff pairings are bounded uniformly by the square of the fourth moment. -/
theorem exists_norm_weakCollision_hydroMomentTest_le {K : CollisionKernel 3} {γ : ℝ}
    (hK : HasFiniteMomentumTransfer K) (hk : Measurable K.kin)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (i : HydroIdx 3) : ∃ C ≥ (0 : ℝ), ∀ᶠ R : ℕ in atTop, ∀ {f : V → ℝ},
      AEMeasurable f volume → Integrable (fun v => bracket v ^ 4 * f v) →
      ‖weakCollision K f f (hydroMomentTest R i : V → ℂ)‖ ≤
        C * (∫ v, ‖bracket v ^ 4 * f v‖) ^ 2 := by
  obtain ⟨L, hL⟩ := exists_lipschitz_fderiv_hydroMomentTest i
  let M := ‖fderiv ℝ (fun x => (hydroPoly (0 : V) 1 i x : ℂ)) 0‖
  have hM : 0 ≤ M := norm_nonneg _
  obtain ⟨C, hC, hBound⟩ :=
    exists_hydroMomentPairMajorant_le_bracket hK hγ hγ₁ hkin L.property hM
  refine ⟨C, hC, ?_⟩
  filter_upwards [hydroMomentTest_eventually_eq i 0] with R h0
  intro f hf h4
  let φ := (hydroMomentTest R i : V → ℂ)
  let μ := (volume : Measure V).prod (volume : Measure V)
  let g (p : V × V) := (f p.2 * f p.1) •
    ((∫ σ, angularRemainder K φ p.1 p.2 σ ∂sphereMeasure 3) +
      fderiv ℝ φ p.1 (momentumTransfer K (p.1 - p.2)))
  let a (v : V) := ‖bracket v ^ 4 * f v‖
  have hInt : Integrable (fun p : V × V => C * (a p.1 * a p.2)) μ :=
    (h4.norm.mul_prod h4.norm).const_mul C
  have hm : AEStronglyMeasurable g μ := by
    have hD := (hL R).continuous
    have hA : StronglyMeasurable (fun p : V × V =>
        ∫ σ, angularRemainder K φ p.1 p.2 σ ∂sphereMeasure 3) :=
      (stronglyMeasurable_angularRemainder K hk hK.measurable_ang
        (hydroMomentTest R i).continuous hD).integral_prod_right'
    have hB : StronglyMeasurable (fun p : V × V =>
        fderiv ℝ φ p.1 (momentumTransfer K (p.1 - p.2))) :=
      (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
        ((hD.comp continuous_fst).stronglyMeasurable.prodMk
          (((measurable_momentumTransfer K hk hK.measurable_ang).comp
            (measurable_fst.sub measurable_snd)).stronglyMeasurable))
    exact (hf.comp_snd.mul hf.comp_fst).aestronglyMeasurable.smul
      (hA.add hB).aestronglyMeasurable
  have hle : ∀ᵐ p ∂μ, ‖g p‖ ≤ C * (a p.1 * a p.2) := by
    refine ae_of_all _ fun p => ?_
    have hm₀ : ‖fderiv ℝ φ 0‖ ≤ M := (congrArg norm h0.fderiv_eq).le
    change ‖(f p.2 * f p.1) • _‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left ((norm_hydroMomentPair_le hK
      (hydroMomentTest R i).differentiable (hL R) hm₀ p.1 p.2).trans (hBound _ _))
      (abs_nonneg _)).trans_eq ?_
    simp only [a, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg (bracket_pos _).le _)]
    ring
  have hEq : weakCollision K f f φ = ∫ p, g p ∂μ := by
    rw [integral_prod _ (hInt.mono' hm hle)]
    rfl
  rw [hEq]
  refine (norm_integral_le_of_norm_le hInt hle).trans_eq ?_
  rw [integral_const_mul, integral_prod_mul, pow_two]

end KineticTheory.Boltzmann.AMSY
