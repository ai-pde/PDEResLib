import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.GaussianSign
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.FrozenGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GaussianSliceUniform

/-! # Gaussian-class positivity from a diagonal velocity estimate -/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ENNReal SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

/-- The velocity weight of the middle input with no velocity factor in the spatial weight. -/
def positivityTrialWeight (s γ : ℝ) : ℝ := max (γ + 2 * s) 0 - γ / 2

/-- A common velocity weight for both signed inputs and the diagonal moment. -/
def positivityCoreWeight (s γ : ℝ) : ℝ :=
  max (positivityTrialWeight s γ) (max (s + γ / 2) (max (γ / 2) 0))

theorem positivityTrialWeight_nonneg {s γ : ℝ} (hs : 0 ≤ s) :
    0 ≤ positivityTrialWeight s γ := by
  unfold positivityTrialWeight
  by_cases hγ : 0 ≤ γ
  · linarith [le_max_left (γ + 2 * s) 0]
  · exact sub_nonneg.mpr ((by linarith : γ / 2 ≤ 0).trans (le_max_right _ _))

private theorem hasPolynomialVelocitySlices_gaussianProfile
    {T ρ κ ρ₀ a w M : ℝ} {F : ℝ → Phase → ℝ}
    (hT : 0 < T) (hκ : 0 ≤ κ) (hr : ρ < ρ₀) (ha : 0 ≤ a)
    (hm : Measurable (fun y : ℝ × Phase => F y.1 y.2))
    (hF : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound a (gaussianWeightedSlice ρ₀ (F t) x) M) :
    HasPolynomialVelocitySlices T a w (gaussianProfile ρ κ F) := by
  let ν := volume.restrict (Ioo 0 T)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
  obtain ⟨C, hC, hLift⟩ := exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    (ρ₁ := ρ - κ * T) (a := a) (m := a) le_rfl hr w
  let C₀ := ‖velocitySobolevInclusion (a := 0) ha (w := w) le_rfl‖
  refine ⟨(contDiff_gaussianGauge ρ κ).continuous.measurable.mul hm,
    C₀ * (C * M), fun _ => C * M, memLp_const _, ?_⟩
  filter_upwards [hF, ae_restrict_mem measurableSet_Ioo] with t ht hti
  have hh : ρ - κ * t ∈ Icc (ρ - κ * T) ρ :=
    ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left hti.2.le hκ) _,
      sub_le_self _ (mul_nonneg hκ hti.1.le)⟩
  filter_upwards [ht] with x hx
  have hG : WeightedVelocitySobolevBound a w (fun v => gaussianProfile ρ κ F t (x, v))
      (C * M) := by
    simpa only [WeightedVelocitySobolevBound, gaussianProfile_eq_gaussianWeightedSlice]
      using hLift _ hh hx
  exact ⟨hG.mono ha le_rfl, hG⟩

/-- The diagonal bound for a negative slice before applying the spatial weight. -/
def FrozenGaussianDiagonalBound (K : CollisionKernel 3) (s γ ρ κ C : ℝ)
    (F G : ℝ → Phase → ℝ) (t : ℝ) (x : V) : Prop :=
  let w := positivityTrialWeight s γ
  let W := positivityCoreWeight s γ
  ∀ (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s (γ / 2 - 0) →L[ℝ] ℝ),
  (∀ f g h : S, Γ (f.toLp 2) (jH s w g) (jH s (γ / 2 - 0) h) =
    modifiedWeakCollision K ρ κ t f g h) →
  ∀ (u v : L²) (Z : Hᵣ s W)
    (hw : w ≤ W) (hz : γ / 2 - 0 ≤ W),
  (u : V → ℝ) =ᵐ[volume] (fun v => gaussianProfile ρ κ F t (x, v)) →
  (v : V → ℝ) =ᵐ[volume] (fun v => min (gaussianProfile ρ κ G t (x, v)) 0) →
  Z.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) →
  let E (p : ℝ) :=
    (weightedVelocityEnergy p (fun v => min (gaussianProfile ρ κ G t (x, v)) 0)).toReal
  Γ u (velocitySobolevInclusion le_rfl hw Z) (velocitySobolevInclusion le_rfl hz Z) ≤
    C * E 0 + κ * E 2 - (3 * ‖(7 / 4 : ℝ)‖) * E 1

private theorem frozen_gaussian_slice_work
    {K : CollisionKernel 3} {s γ T ρ κ ρ₀ t N C : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hρT : 0 < ρ - κ * T) (htI : t ∈ Icc 0 T)
    (htρ : ρ - κ * t < ρ₀) {F G : ℝ → Phase → ℝ} {x : V}
    (hG : VelocitySobolevBound s (gaussianWeightedSlice ρ₀ (G t) x) N)
    (hp : ∀ᵐ v : V, 0 ≤ F t (x, v))
    (hm : Measurable (fun v : V => gaussianProfile ρ κ G t (x, v)))
    (Γ : L² →L[ℝ] Hᵣ s (positivityTrialWeight s γ) →L[ℝ] Hᵣ s (γ / 2 - 0) →L[ℝ] ℝ)
    (hΓ : ∀ f g h : S, Γ (f.toLp 2) (jH s (positivityTrialWeight s γ) g)
      (jH s (γ / 2 - 0) h) = modifiedWeakCollision K ρ κ t f g h)
    (hδ : FrozenGaussianDiagonalBound K s γ ρ κ C F G t x) :
    ∀ (u v : L²) (U : Hᵣ s (positivityTrialWeight s γ)) (Z : Hᵣ s (γ / 2 - 0)),
    (u : V → ℝ) =ᵐ[volume] (fun v => gaussianProfile ρ κ F t (x, v)) →
    (v : V → ℝ) =ᵐ[volume] (fun v => gaussianProfile ρ κ G t (x, v)) →
    U.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) →
    (weightedSobolevToL2 hK.s_pos.le Z.1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ (γ / 2 - 0) *
        ((bracket x ^ (-(7 / 4 : ℝ))) ^ 2 * min (gaussianProfile ρ κ G t (x, v)) 0) : ℝ) : ℂ)) →
    let E (p : ℝ) :=
      (weightedVelocityEnergy p (fun v => min (gaussianProfile ρ κ G t (x, v)) 0)).toReal
    Γ u U Z ≤ (bracket x ^ (-(7 / 4 : ℝ))) ^ 2 *
      (C * E 0 + κ * E 2 - (3 * ‖(7 / 4 : ℝ)‖) * E 1) := by
  let w := positivityTrialWeight s γ
  let W := positivityCoreWeight s γ
  let r := W - γ / 2
  let b := max 0 (s + γ / 2)
  have hwW : w ≤ W := le_max_left _ _
  have hmax := le_max_right w (max (s + γ / 2) (max (γ / 2) 0))
  have hzW : γ / 2 - 0 ≤ W := by
    rw [sub_zero]
    exact (le_max_left (γ / 2) 0).trans ((le_max_right _ _).trans hmax)
  have hW := (positivityTrialWeight_nonneg hK.s_pos.le).trans hwW
  have hr₀ : 0 ≤ r := by dsimp only [r]; linarith
  have hrW : γ / 2 - -r = W := by dsimp only [r]; ring
  obtain ⟨B, _, hLift⟩ := exists_weightedVelocitySobolev_of_gaussianSlice_mul_bracket
    (a := s) (b := s) le_rfl htρ r b
  intro u v U Z hu hv hU hZ
  let G' (v : V) := gaussianProfile ρ κ G t (x, v)
  have hGm : Measurable G' := hm
  have hUpos : 0 ≤ᵐ[volume] (u : V → ℝ) := by
    filter_upwards [hu, hp] with v hv h
    rw [hv]
    exact mul_nonneg (Real.exp_nonneg _) h
  have hLift' : WeightedVelocitySobolevBound s b (fun v => bracket v ^ r * G' v)
      (B * N) := by
    simpa only [G', gaussianProfile_eq_gaussianWeightedSlice] using hLift hG
  obtain ⟨vp, vn, P, N, hP, hN, hPd, hNd, hSign⟩ :=
    exists_modified_extension_sign_parts_le_zero hK hβ hκ hT₀ hρT htI
      (le_max_left _ _) (le_max_right _ _) hr₀ hW hrW hwW hzW Γ
      hΓ u hUpos hGm hLift'
  have hTest := modified_extension_test_negativePart_le hK.s_pos.le hwW hzW
    (Γ u) hv hP hN hU hPd hNd hZ hSign
  have hDiag := hδ Γ hΓ u vn N hwW hzW hu hN hNd
  exact hTest.trans (mul_le_mul_of_nonneg_left hDiag (sq_nonneg _))

private def PositivityCollisionFamily (K : CollisionKernel 3) {T : ℝ} (hT : 0 ≤ T)
    (ρ κ a b w z : ℝ) : Prop :=
  ∃ (A : ℝ), 0 ≤ A ∧
    ∃ Γ : Icc (0 : ℝ) T → L² →L[ℝ] Hᵣ a w →L[ℝ] Hᵣ b z →L[ℝ] ℝ,
      (∀ t f g h, ‖Γ t f g h‖ ≤ A * ‖f‖ * ‖g‖ * ‖h‖) ∧
      (∀ t (f g h : S), Γ t (f.toLp 2) (jH a w g) (jH b z h) =
        modifiedWeakCollision K ρ κ t f g h) ∧
      ∀ {f : ℝ × V → L²} {g : ℝ × V → Hᵣ a w} {h : ℝ × V → Hᵣ b z},
        let μ := (volume.restrict (Ioo 0 T)).prod (volume : Measure V)
        AEStronglyMeasurable f μ → AEStronglyMeasurable g μ → AEStronglyMeasurable h μ →
        AEStronglyMeasurable (fun p => Γ (projIcc 0 T hT p.1) (f p) (g p) (h p)) μ

private theorem exists_positivity_collision_family
    {K : CollisionKernel 3} {s γ T ρ κ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : AdmissibleGamma s γ) (hT : 0 < T) (hκ : 0 ≤ κ) (hρT : 0 < ρ - κ * T) :
    PositivityCollisionFamily K hT.le ρ κ s s (positivityTrialWeight s γ) (γ / 2 - 0) := by
  let z := γ / 2 - 0
  obtain ⟨A, hA, Γ, hΓ, hΓS, hΓm⟩ := exists_measurable_modifiedWeakCollision_extension (ℓ := -z)
    hK hγ hκ hT.le hρT (le_rfl : (0 : ℝ) ≤ 0) hK.s_pos.le
  have htime : Measurable (fun p : ℝ × V => projIcc 0 T hT.le p.1) :=
    continuous_projIcc.measurable.comp measurable_fst
  have hFam : PositivityCollisionFamily K hT.le ρ κ (s + 0) (s - 0)
      (-z + max (γ + 2 * s) 0) (- -z) :=
    ⟨A, hA, Γ, hΓ, hΓS, hΓm htime⟩
  have hwEq : -z + max (γ + 2 * s) 0 = positivityTrialWeight s γ := by
    dsimp only [z, positivityTrialWeight]
    ring
  simpa only [add_zero, sub_zero s, hwEq, neg_neg] using hFam

/-- A diagonal work bound for the negative velocity input propagates the sign
through the frozen physical equation in the Gaussian class. -/
theorem ae_nonneg_of_frozen_gaussian_diagonal
    {K : CollisionKernel 3} {s γ T ρ κ ρ₀ M N C : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hT : 0 < T) (hκ : 0 ≤ κ) (hρT : 0 < ρ - κ * T) (hr : ρ < ρ₀) (hC : 0 ≤ C)
    {F G : ℝ → Phase → ℝ} {g₀ : Phase → ℝ} (hEq : IsWeakFrozenSolutionF K T g₀ F G)
    (h₀ : 0 ≤ᵐ[volume] g₀)
    (h₀L : MemLp (fun z => spatialEnergyWeight (7 / 4) z *
      (gaussianGauge ρ κ (0, z) * g₀ z)) 2 volume)
    (hF : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound 0 (gaussianWeightedSlice ρ₀ (F t) x) M)
    (hG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ (G t) x) N)
    (hPos : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ᵐ[volume] F t)
    (hDiag : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      FrozenGaussianDiagonalBound K s γ ρ κ C F G t x) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ᵐ[volume] G t := by
  let ν := volume.restrict (Ioo 0 T)
  let α : ℝ := 7 / 4
  let z := γ / 2 - 0
  let w := positivityTrialWeight s γ
  let W := positivityCoreWeight s γ
  let w₀ := max W (α + 2)
  have hw : 0 ≤ w := positivityTrialWeight_nonneg hK.s_pos.le
  have hwW : w ≤ W := le_max_left _ _
  have hmax := le_max_right w (max (s + γ / 2) (max (γ / 2) 0))
  have hD : s + γ / 2 ≤ W := (le_max_left _ _).trans hmax
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith [(max_lt_iff.mp hγ).2]
  obtain ⟨A, hA, Γ, hΓ, hΓS, hΓm⟩ := exists_positivity_collision_family hK hγ hT hκ hρT
  let time := projIcc 0 T hT.le
  have hFP := hasPolynomialVelocitySlices_gaussianProfile (w := w) hT hκ hr le_rfl hEq.2.1 hF
  have hGP := hasPolynomialVelocitySlices_gaussianProfile (w := w₀)
    hT hκ hr hK.s_pos.le hEq.2.2.1 hG
  have hLoc := locallyIntegrable_gaussianProfile_of_sliceBounds hEq.2.2.1 hK.s_pos.le hr.le hκ hG
  let u₀ := h₀L.toLp _
  have hu₀ : 0 ≤ u₀ := by
    apply (Lp.coeFn_nonneg _).1
    filter_upwards [h₀, h₀L.coeFn_toLp] with z hz he
    change 0 ≤ u₀ z
    rw [he]
    exact mul_nonneg (bracket_rpow_nonneg _ _) (mul_nonneg (Real.exp_nonneg _) hz)
  have hSlicePos := hPos.mono fun t ht => Measure.ae_ae_of_ae_prod ht
  have hG' : ∀ᵐ t ∂ν, 0 ≤ᵐ[volume] gaussianProfile ρ κ G t := by
    refine ae_nonneg_of_frozen_slice_bound hK hγ hT hκ hρT (by norm_num : 3 / 2 < α)
      hw (hwW.trans (le_max_left _ _)) (hD.trans (le_max_left _ _)) (le_max_right _ _)
      hA hC Γ hΓ hΓS hΓm hFP hGP h₀L.coeFn_toLp hu₀
      (hEq.hasGaussianPhaseWeakEquation hLoc) ?_
    filter_upwards [hG, hDiag, hSlicePos, ae_restrict_mem measurableSet_Ioo] with t ht hdt hpt hti
    have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self hti
    have htρ : ρ - κ * t < ρ₀ := (sub_le_self ρ (mul_nonneg hκ htI.1)).trans_lt hr
    have htΓ (f g h : S) : Γ (time t) (f.toLp 2) (jH s w g) (jH s z h) =
        modifiedWeakCollision K ρ κ t f g h := by
      simpa only [show (time t : ℝ) = t from congrArg Subtype.val (projIcc_of_mem _ htI)]
        using hΓS (time t) f g h
    filter_upwards [ht, hdt, hpt] with x hx hδ hp
    have hm : Measurable (fun v : V => gaussianProfile ρ κ G t (x, v)) :=
      hGP.1.comp (show Measurable (fun v : V => (t, x, v)) by fun_prop)
    exact frozen_gaussian_slice_work hK hβ hκ hT.le hρT htI htρ hx hp hm (Γ (time t)) htΓ hδ
  filter_upwards [hG'] with t ht
  exact ht.mono fun z hz => nonneg_of_mul_nonneg_right hz (Real.exp_pos _)

end KineticTheory.Boltzmann.AMUXY.ARMA
