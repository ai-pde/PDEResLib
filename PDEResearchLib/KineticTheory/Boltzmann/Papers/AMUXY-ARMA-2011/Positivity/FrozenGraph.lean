import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.SpatialWork
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.PhaseRenormalization

/-! # Positivity of the frozen iterate from its velocity-slice work estimate -/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff WeakSolutions

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "H" => PhaseL2 3 3
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
local notation "D" => VelocityDissipationSpace
local notation "W" => PlainCollisionGraph

private theorem measurable_phase_slice {f : ℝ → Phase → ℝ}
    (hf : Measurable (fun y : ℝ × Phase => f y.1 y.2)) (t : ℝ) : Measurable (f t) :=
  hf.comp (measurable_const.prodMk measurable_id)

theorem weightedVelocityEnergy_toReal_const_mul (p a : ℝ) (f : V → ℝ) :
    (weightedVelocityEnergy p (fun v => a * f v)).toReal = a ^ 2 *
      (weightedVelocityEnergy p f).toReal := by
  rw [weightedVelocityEnergy_eq_eLpNorm_sq, weightedVelocityEnergy_eq_eLpNorm_sq]
  have he : (fun v => bracket v ^ (p / 2) * (a * f v)) =
      a • (fun v => bracket v ^ (p / 2) * f v) := by ext v; simp [Pi.smul_apply]; ring
  rw [he, eLpNorm_const_smul, mul_pow, ENNReal.toReal_mul, ENNReal.toReal_pow,
    toReal_enorm, Real.norm_eq_abs, sq_abs]

private theorem graph_negativeWork_of_slice_bound
    {K : CollisionKernel 3} {s γ α κ w C : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hκ : 0 ≤ κ)
    (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s (γ / 2 - 0) →L[ℝ] ℝ)
    (Uφ : W K) (Q : StrongDual ℝ (W K)) (uV : V → L²) (UV : V → Hᵣ s w)
    (R : V → D K →ₗ[ℝ] Hᵣ s (γ / 2 - 0))
    (hJ' : ∀ x d, (weightedSobolevToL2 hK.s_pos.le (R x d).1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ (γ / 2 - 0) * (bracket x ^ (-α) * d.toL2 v) : ℝ) : ℂ)))
    {F G : Phase → ℝ}
    (hRep : (plainFieldL2 K Uφ : Phase → ℝ) =ᵐ[volume] fun z => spatialEnergyWeight α z * G z)
    (hf : Measurable (fun z => spatialEnergyWeight α z * G z))
    (hM : MemLp (fun z => bracket z.2 ^ (1 : ℝ) * (spatialEnergyWeight α z * G z)) 2 volume)
    (hEval : ∀ h : W K,
      let B (x : V) := Γ (uV x) (UV x) (R x (plainGraphSections K h x))
      Integrable B volume ∧ Q h = ∫ x, B x)
    (hRec : ∀ᵐ x : V, (uV x : V → ℝ) =ᵐ[volume] (fun v => F (x, v)) ∧
      ∃ v : L², (v : V → ℝ) =ᵐ[volume] (fun v => G (x, v)) ∧
        (UV x).1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ)))
    (hSlice : ∀ᵐ x : V, ∀ (u v : L²) (U : Hᵣ s w) (Z : Hᵣ s (γ / 2 - 0)),
      (u : V → ℝ) =ᵐ[volume] (fun v => F (x, v)) →
      (v : V → ℝ) =ᵐ[volume] (fun v => G (x, v)) →
      U.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) →
      (weightedSobolevToL2 hK.s_pos.le Z.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ (γ / 2 - 0) *
          ((bracket x ^ (-α)) ^ 2 * min (G (x, v)) 0) : ℝ) : ℂ)) →
      let E (p : ℝ) := (weightedVelocityEnergy p (fun v => min (G (x, v)) 0)).toReal
      Γ u U Z ≤ (bracket x ^ (-α)) ^ 2 * (C * E 0 + κ * E 2 - (3 * ‖α‖) * E 1)) :
    Q (plainNegativePart Uφ) +
      (∫ z, spatialPositivityPotential α κ z * min (spatialEnergyWeight α z * G z) 0 ^ 2) ≤
      C * ‖plainFieldL2 K Uφ ⊓ 0‖ ^ 2 := by
  let f (z : Phase) := spatialEnergyWeight α z * G z
  let n := plainNegativePart Uφ
  let g (z : Phase) := min (f z) 0
  have hneg : (plainFieldL2 K n : Phase → ℝ) =ᵐ[volume] g :=
    (ae_plainNegativePart_min Uφ).trans (hRep.mono fun z hz => congrArg (fun x : ℝ => min x 0) hz)
  have hneg' := ae_plainNegativePart_of_spatialEnergyWeight Uφ hRep
  have hgm : Measurable g := hf.min measurable_const
  have hg₂ := (Lp.memLp (plainFieldL2 K n)).ae_eq hneg
  have hMg : MemLp (fun z => bracket z.2 * g z) 2 volume := by
    have hm : Measurable (fun z : Phase => bracket z.2 * g z) :=
      (continuous_bracket.measurable.comp measurable_snd).mul hgm
    refine hM.of_le hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    change ‖bracket z.2 * min (f z) 0‖ ≤ ‖bracket z.2 ^ (1 : ℝ) * f z‖
    rw [Real.rpow_one, norm_mul, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rcases le_total (f z) 0 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, norm_zero]
      exact norm_nonneg _
  obtain ⟨hB, heB⟩ := hEval n
  have hpoint : ∀ᵐ x : V, let E (p : ℝ) := (weightedVelocityEnergy p (fun v => g (x, v))).toReal
      Γ (uV x) (UV x) (R x (plainGraphSections K n x)) ≤
        C * E 0 + κ * E 2 - (3 * ‖α‖) * E 1 := by
    filter_upwards [hRec, hSlice, ae_sections_of_ae_phase n hneg',
      Measure.ae_ae_of_ae_prod (hneg'.symm.trans hneg)] with x hx hc hs hg
    let k := plainGraphSections K n x
    let b := bracket x ^ (-α)
    obtain ⟨v, hv, hU⟩ := hx.2
    have hZ : (weightedSobolevToL2 hK.s_pos.le (R x k).1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ (γ / 2 - 0) * (b ^ 2 * min (G (x, v)) 0) : ℝ) : ℂ)) := by
      refine (hJ' x k).trans (hs.mono fun v hv => ?_)
      have he : k.toL2 v = b * min (G (x, v)) 0 := hv
      change ((bracket v ^ (γ / 2 - 0) * (b * k.toL2 v) : ℝ) : ℂ) = _
      rw [he, pow_two, ← mul_assoc b]
    have hb := hc (uV x) v (UV x) (R x k) hx.1 hv hU hZ
    have he (p : ℝ) : (weightedVelocityEnergy p (fun v => g (x, v))).toReal =
        b ^ 2 * (weightedVelocityEnergy p (fun v => min (G (x, v)) 0)).toReal := by
      rw [← velocityEnergy_congr hg]
      exact weightedVelocityEnergy_toReal_const_mul p b (fun v => min (G (x, v)) 0)
    simp only [he]
    simpa only [mul_sub, mul_add, mul_left_comm] using hb
  have hh := spatial_negativeWork_le hκ hgm hg₂ hMg hB hpoint
  rw [← heB] at hh
  have hnorm : (∫ z, g z ^ 2) = ‖plainFieldL2 K Uφ ⊓ 0‖ ^ 2 := by
    rw [← plainFieldL2_plainNegativePart, ← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hneg.mono fun z hz => by dsimp only; rw [Real.inner_apply, hz]; ring)
  rwa [hnorm] at hh

/-- A bound on the localized velocity work gives the sign of the iterate in the
same collision graph that represents the original compact weak equation. -/
theorem ae_nonneg_of_frozen_slice_bound
    {K : CollisionKernel 3} {s γ T ρ κ α a w w₀ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hT : 0 < T) (hκ : 0 ≤ κ) (hρT : 0 < ρ - κ * T) (hα : 3 / 2 < α)
    (hw : 0 ≤ w) (hw₀ : w ≤ w₀) (hD₀ : s + γ / 2 ≤ w₀) (hαw : α + 2 ≤ w₀)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (Γ : Icc (0 : ℝ) T → L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s (γ / 2 - 0) →L[ℝ] ℝ)
    (hΓ : ∀ t f g h, ‖Γ t f g h‖ ≤ A * ‖f‖ * ‖g‖ * ‖h‖)
    (hΓS : ∀ t (f g h : S), Γ t (f.toLp 2) (jH s w g) (jH s (γ / 2 - 0) h) =
      modifiedWeakCollision K ρ κ t f g h)
    (hΓm : ∀ {f : ℝ × V → L²} {g : ℝ × V → Hᵣ s w} {h : ℝ × V → Hᵣ s (γ / 2 - 0)},
      let μ := (volume.restrict (Ioo 0 T)).prod (volume : Measure V)
      AEStronglyMeasurable f μ → AEStronglyMeasurable g μ → AEStronglyMeasurable h μ →
      AEStronglyMeasurable (fun p => Γ (projIcc 0 T hT.le p.1) (f p) (g p) (h p)) μ)
    {F G : ℝ → Phase → ℝ} (hF : HasPolynomialVelocitySlices T a w F)
    (hG : HasPolynomialVelocitySlices T s w₀ G) {g₀ : Phase → ℝ} {u₀ : H}
    (hu₀ : (u₀ : Phase → ℝ) =ᵐ[volume] fun z => spatialEnergyWeight α z * g₀ z)
    (h₀ : 0 ≤ u₀)
    (hEq : HasPhaseWeakEquation 3 T g₀ G (fun φ =>
      compactModifiedCollision K ρ κ (fun y => F y.1 y.2) (fun y => G y.1 y.2) φ -
        ∫ t in Ioo 0 T, ∫ z, G t z * (κ * (1 + ‖z.2‖ ^ 2) * φ.toFun (t, z))))
    (hSlice : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      ∀ (u v : L²) (U : Hᵣ s w) (Z : Hᵣ s (γ / 2 - 0)),
      (u : V → ℝ) =ᵐ[volume] (fun v => F t (x, v)) →
      (v : V → ℝ) =ᵐ[volume] (fun v => G t (x, v)) →
      U.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) →
      (weightedSobolevToL2 hK.s_pos.le Z.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ (γ / 2 - 0) *
          ((bracket x ^ (-α)) ^ 2 * min (G t (x, v)) 0) : ℝ) : ℂ)) →
      let E (p : ℝ) := (weightedVelocityEnergy p (fun v => min (G t (x, v)) 0)).toReal
      Γ (projIcc 0 T hT.le t) u U Z ≤
        (bracket x ^ (-α)) ^ 2 * (C * E 0 + κ * E 2 - (3 * ‖α‖) * E 1)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ᵐ[volume] G t := by
  let ν := volume.restrict (Ioo 0 T)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
  let Ω := (ν.prod (volume : Measure Phase))
  let weight := spatialEnergyWeight α
  have hweight := contDiff_spatialEnergyWeight α
  have hpos (z : Phase) : 0 < weight z := Real.rpow_pos_of_pos (bracket_pos z.1) _
  let f (t : ℝ) (z : Phase) := weight z * G t z
  have hf : Measurable (fun y : ℝ × Phase => f y.1 y.2) :=
    (hweight.continuous.measurable.comp measurable_snd).mul hG.1
  have hfT := measurable_phase_slice hf
  obtain ⟨u, hu, hRep⟩ := hG.exists_memLp_spatialEnergyGraph hK hα hD₀ (by linarith)
  obtain ⟨B, hB, J, hJ, hJ'⟩ := exists_spatialEnergyGraphTest hK α
  let R (x : V) := bracket x ^ (-α) • J
  have hR (x : V) (d : D K) : ‖R x d‖ ≤ B * bracket x ^ (-α) * ‖d‖ := by
    dsimp only [R, LinearMap.smul_apply]
    rw [norm_smul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
    exact (mul_le_mul_of_nonneg_left (hJ d) (bracket_rpow_nonneg _ _)).trans_eq (by ring)
  obtain ⟨Q, uV, UV, hQ, hQEval, hQRep, hTest⟩ :=
    exists_polynomialModifiedCollisionSource hK hγ hT hκ hρT hα hw hA hB hweight R hR hJ'
      Γ hΓ hΓS hΓm hF (hG.mono le_rfl hw₀)
  obtain ⟨hGm, M, Cg, hCg, hGS⟩ := hG
  have hLoc : LocallyIntegrable (fun y : ℝ × Phase => G y.1 y.2) Ω :=
    locallyIntegrable_of_ae_velocityL2_bound (M := ENNReal.ofReal M) hGm ENNReal.ofReal_ne_top
      (hGS.mono fun _ ht => ht.mono fun _ hx => hx.1.eLpNorm_le le_rfl (by linarith))
  have hLocT : ∀ᵐ t ∂ν, LocallyIntegrable (G t) volume := by
    filter_upwards [hRep] with t hRep
    apply locallyIntegrable_iff.mpr
    intro sK hsK
    have hL : LocallyIntegrable (plainFieldL2 K (u t) : Phase → ℝ) volume :=
      (Lp.memLp (plainFieldL2 K (u t))).locallyIntegrable one_le_two
    have hi := (hweight.continuous.inv₀ fun z => (hpos z).ne').continuousOn (s := sK)
    refine ((hL.integrableOn_isCompact hsK).mul_continuousOn hi hsK).congr ?_
    exact (ae_restrict_of_ae hRep).mono fun z hz => by
      change plainFieldL2 K (u t) z * (weight z)⁻¹ = _
      rw [hz, mul_right_comm, mul_inv_cancel₀ (hpos z).ne', one_mul]
  have hMom (p : ℝ) (hp : p ≤ 2) :
      MemLp (fun y : ℝ × Phase => bracket y.2.2 ^ p * f y.1 y.2) 2 Ω := by
    have hbound : α + p ≤ w₀ := by linarith
    let M' := ‖velocitySobolevInclusion (a := 0) le_rfl hbound‖ * M
    have hM := memLp_spatialEnergyWeight_polynomial (T := T) hα hGm (memLp_const (μ := ν) M')
      (hGS.mono fun _ ht => ht.mono fun _ hx => hx.1.mono le_rfl hbound)
    exact hM.ae_eq (ae_of_all _ fun y => by dsimp only [f, weight]; ring)
  have hDₘ : MemLp (fun y : ℝ × Phase =>
      -(κ * (1 + ‖y.2.2‖ ^ 2)) * weight y.2 * G y.1 y.2) 2 Ω := by
    refine ((hMom 2 le_rfl).const_mul (-κ)).ae_eq (ae_of_all _ fun y => ?_)
    dsimp only [f]
    rw [Real.rpow_two, bracket_sq]
    ring
  have hd := sectionLp_ae_eq (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hDₘ
  have hEq' := isWeakSolution_of_frozen_collision_source hK hweight hpos hEq hLoc hLocT
    hQ hu₀ hRep hd hTest
  let m (v : V) := (3 * ‖α‖ + κ) * bracket v ^ 2
  have hMass : Integrable (fun y : ℝ × Phase => m y.2.2 * f y.1 y.2 ^ 2) Ω := by
    refine (((hMom 1 one_le_two).integrable_sq).const_mul (3 * ‖α‖ + κ)).congr
      (ae_of_all _ fun y => ?_)
    simp only [m, Real.rpow_one, mul_pow, mul_assoc]
  have hWork : ∀ᵐ t ∂ν, Q t (plainNegativePart (u t)) +
      (∫ z, spatialPositivityPotential α κ z * min (f t z) 0 ^ 2) ≤
      C * ‖plainFieldL2 K (u t) ⊓ 0‖ ^ 2 := by
    filter_upwards [hRep, hQEval, hQRep, hSlice,
      ae_memLp_prodMk_left (by norm_num) (hMom 1 one_le_two)] with t hRep hEval hRec hSlice hM
    have hJR (x : V) (d : D K) :
        (weightedSobolevToL2 hK.s_pos.le (R x d).1 : V → ℂ) =ᵐ[volume]
          (fun v => ((bracket v ^ (γ / 2 - 0) * (bracket x ^ (-α) * d.toL2 v) : ℝ) : ℂ)) := by
      simpa only [R, LinearMap.smul_apply, spatialEnergyWeight] using hJ' x d
    exact @graph_negativeWork_of_slice_bound K s γ α κ w C hK hκ (Γ (projIcc 0 T hT.le t))
      (u t) (Q t) (fun x => uV (t, x)) (fun x => UV (t, x))
      R hJR (F t) (G t) hRep (hfT t) hM hEval hRec hSlice
  have hm : Continuous m := (continuous_bracket.pow 2).const_mul _
  have hNonneg := ae_nonneg_of_renormalized_collision_work hK hT hC h₀
    (continuous_spatialPositivityPotential α κ) hm
    (abs_spatialPositivityPotential_le hκ α) hEq' hu hQ hf hRep hMass hWork
  filter_upwards [hNonneg, hRep] with t ht hRep
  filter_upwards [(Lp.coeFn_nonneg _).2 ht, hRep] with z hz he
  rw [he] at hz
  exact nonneg_of_mul_nonneg_right hz (hpos z)

end KineticTheory.Boltzmann.AMUXY.ARMA
