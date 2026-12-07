import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.LowerForms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalPolynomialLowerEnergy

/-! # Small-background uniqueness data for the polynomial equation -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal ProjectedSpace

/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- The real weighted jet space `WeightedJet.realSubmodule s m k`. -/
local notation "U[" s "," m "," k "]" => WeightedJet.realSubmodule s m k
/-- The space of square-integrable functions `Lp (WeightedBesselPotentialSpace.realSubmodule (Vel
3) s d) 2 μ`. -/
local notation "V[" s "," d "]" => Lp (WeightedBesselPotentialSpace.realSubmodule (Vel 3) s d) 2 μ
/-- The space of square-integrable functions `Lp (Lp ℝ 2 (volume : Measure (Vel 3))) 2 μ`. -/
local notation "Y" => Lp (Lp ℝ 2 (volume : Measure (Vel 3))) 2 μ

set_option synthInstance.maxHeartbeats 150000 in
/-- The normed additive group structure on `[s, d]`. -/
local instance (priority := 4000) lowerInstanceTrialNorm (s d : ℝ) :
    NormedAddCommGroup V[s, d] := Lp.instNormedAddCommGroup

set_option synthInstance.maxHeartbeats 150000 in
/-- The normed vector space structure over `ℝ` on `[s, d]`. -/
local instance (priority := 4000) lowerInstanceTrialScalar (s d : ℝ) :
    NormedSpace ℝ V[s, d] := Lp.instNormedSpace

set_option maxHeartbeats 875000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- A diagonal upper bound for the restored collision pairing gives a lower bound for the signed
forward lower-order form. -/
private theorem forwardLowerCollision_diagonal {K : CollisionKernel 3}
    {s γ w k M b : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (Q : RealWeightedCollisionForm K s γ w)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (hw : w ≤ derivativeWeight m₀ k none) (hk : 0 ≤ k - 2 * m₀)
    (R : ℕ) (hM : 0 ≤ M) (g : WeightedJet 0 m₀ k) (u : U[s, m₀, k + γ / 2]) :
    let H := phaseSignGelfandBetween μ hs (show w ≤ w + γ / 2 by linarith)
    let hd' := (show w + γ / 2 ≤ w + γ / 2 + 2 * s by linarith).trans he
    let U := forwardLowerInclusion hd' u
    let J := forwardLowerInclusion he
    let p := forwardRealInclusion hs (show k ≤ k + γ / 2 by linarith) u
    let C := integrateVelocityForm μ Q.pairing
    let G := lowerBackgroundComponent (s := 0) hd
    C (G (g + maxwellianState 0 m₀ k)) (J u) U +
      C (G p.val) (J ⟨maxwellianState s m₀ (k + γ / 2),
        maxwellianState_isReal s m₀ (k + γ / 2)⟩) U ≤ b * ‖H.ι U‖ ^ 2 →
    -(b * ‖H.ι U‖ ^ 2) ≤ forwardLowerCollision hs hγ Q hd he hw hk R M g u U := by
  intro H hd' U J p C G hbound
  have hSame : p.val.SameTopCoeffs u.val := fun n =>
    WeightedJet.toDistribution_coeff_inclusion hs (show k ≤ k + γ / 2 by linarith) u.val none n
  have hPivot : H.ι U = lowerRealPhasePivot hw p.val :=
    phaseSignGelfand_lowerPhaseEnergyComponent hs (by linarith) hw hd'
      p.property u.property hSame
  let z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk p.val)
  have hCut : 0 ≤ ⟪lowerRealPhasePivot hw z, H.ι U⟫_ℝ :=
    (lowerPolynomial_cutoff_nonneg hw R hk p.val p.property).trans_eq
      (congrArg (fun q => ⟪lowerRealPhasePivot hw z, q⟫_ℝ) hPivot.symm)
  let J₀ := lowerPhaseEnergyComponent (s := s) he
  have hCorr : polynomialLowerCorrection hs hγ Q hd he hw hk R M p.val U =
      C (G p.val) (J₀ (maxwellianState s m₀ (k + γ / 2))) U -
        M * H.j (lowerRealPhasePivot hw z) U := rfl
  have hRHS : forwardLowerCollision hs hγ Q hd he hw hk R M g u U =
      -(C (G (g + maxwellianState 0 m₀ k)) (J u) U +
        C (G p.val) (J ⟨maxwellianState s m₀ (k + γ / 2),
          maxwellianState_isReal s m₀ (k + γ / 2)⟩) U) +
        M * ⟪lowerRealPhasePivot hw z, H.ι U⟫_ℝ := by
    change -(C (G (g + maxwellianState 0 m₀ k)) (J u) U) -
        polynomialLowerCorrection hs hγ Q hd he hw hk R M p.val U = _
    have hj := H.j_apply (lowerRealPhasePivot hw z) U
    have hM₁ : J₀ (maxwellianState s m₀ (k + γ / 2)) =
        J ⟨maxwellianState s m₀ (k + γ / 2), maxwellianState_isReal s m₀ (k + γ / 2)⟩ := rfl
    let X := C (G (g + maxwellianState 0 m₀ k)) (J u) U
    let Y₀ := C (G p.val) (J₀ (maxwellianState s m₀ (k + γ / 2))) U
    let Y₁ := C (G p.val) (J ⟨maxwellianState s m₀ (k + γ / 2),
      maxwellianState_isReal s m₀ (k + γ / 2)⟩) U
    let Z := ⟪lowerRealPhasePivot hw z, H.ι U⟫_ℝ
    have he : polynomialLowerCorrection hs hγ Q hd he hw hk R M p.val U = Y₀ - M * Z :=
      hCorr.trans (congrArg (Y₀ - M * ·) hj)
    have hY : Y₀ = Y₁ := congrArg (fun b => C (G p.val) b U) hM₁
    exact (congrArg (-X - ·) he).trans (by linarith)
  exact (neg_le_neg hbound).trans ((le_add_of_nonneg_right (mul_nonneg hM hCut)).trans_eq hRHS.symm)

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Build a weaker triple for (S1) directly on the framework's solution space.
The lower pivot suffices because it determines the zeroth spatial component. -/
theorem exists_forwardWeakerTriple {K : CollisionKernel 3}
    {s γ k w : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w)
    (hweight : (24 : ℝ) ≤ w - (3 + γ) / 2)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ k + γ / 2 - 2 * (m₀ : ℝ))
    (hk₀ : 0 ≤ k - 2 * m₀)
    (htr : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k (some (.inl i)))
    (Q : WeightedL2DiagonalCoercivity K s γ w hs₀.le hγ.le) :
    let he' := he.trans (commonWeight_le m₀ (k + γ / 2) none)
    let hd' := (show w + γ / 2 ≤ w + γ / 2 + 2 * s by linarith).trans he'
    let hw' : w ≤ derivativeWeight m₀ k none :=
      (show w ≤ k - 2 * (m₀ : ℝ) by linarith).trans (commonWeight_le m₀ k none)
    ∃ ε > (0 : ℝ), ∀ {T : ℝ} (R : ℕ) {M : ℝ}, 0 ≤ M →
      ∀ (g : ℝ → WeightedJet 0 m₀ k),
        let ν := volume.restrict (Ioo 0 T)
        MemLp g ⊤ ν →
        (∀ᵐ t ∂ν, (g t).IsReal ∧ (g t).HasNonnegativeDensity ∧
          lowerBackgroundBound 0 hd * ‖g t‖ ≤ ε) →
        ∃ P : WeakerTriple U[s, m₀, k + γ / 2] V[s, w + γ / 2] Y T,
          P.incW = forwardLowerInclusion hd' ∧
          P.inc = (phaseSignGelfandBetween μ hs₀.le (show w ≤ w + γ / 2 by linarith)).ι ∧
          P.skewForm = forwardLowerSkew hs₀.le hγ.le htr ∧
          P.gardingForm = fun t =>
            forwardLowerCollision hs₀.le hγ.le Q.Q hd he' hw' hk₀ R M (g t) := by
  intro he' hd' hw'
  have hC := @exists_polynomialDifference_collision_diagonal K s γ k w B m₀
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw hweight hd he Q
  dsimp only at hC
  obtain ⟨ε, hε, b, hb, hC⟩ := hC
  refine ⟨ε, hε, ?_⟩
  intro T R M hM g ν hg hg₀
  let hwd : w ≤ w + γ / 2 := by linarith
  let H := phaseSignGelfandBetween μ hs₀.le hwd
  let I := forwardLowerInclusion (s := s) hd'
  let I₁ := forwardLowerInclusion (s := s) he'
  let D := (realVelocityInclusion (s := s) le_rfl
    (show w + γ / 2 ≤ w + γ / 2 + 2 * s by linarith)).compLpL 2 μ
  let C (t : ℝ) := forwardLowerCollision hs₀.le hγ.le Q.Q hd he' hw' hk₀ R M (g t)
  let L := forwardLowerSkew hs₀.le hγ.le htr
  let p := forwardRealInclusion (m₀ := m₀) hs₀.le (show k ≤ k + γ / 2 by linarith)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have hLp : MemLp C ⊤ ν := memLp_forwardLowerCollision hs₀.le hγ.le Q.Q hd he' hw' hk₀ R M hg
  have hDiag : ∀ᵐ t ∂ν, ∀ u, 0 * ‖I u‖ ^ 2 - b * ‖H.ι (I u)‖ ^ 2 ≤ C t u (I u) := by
    filter_upwards [hg₀] with t ht
    intro u
    have hu : (p u).val.SameTopCoeffs u.val := fun n =>
      WeightedJet.toDistribution_coeff_inclusion hs₀.le (show k ≤ k + γ / 2 by linarith)
        u.val none n
    have hU : D (I₁ u) = I u := lowerPhaseEnergyComponent_weight_comp _ he' u.val u.property
    have hh := hC (g t) (p u).val u.val ht.1 ht.2.1 ht.2.2 (p u).property u.property hu
    let E (v : V[s, w + γ / 2]) := (integrateVelocityForm μ Q.Q.pairing
      (lowerBackgroundComponent hd (g t + maxwellianState 0 m₀ k)) (I₁ u) +
      integrateVelocityForm μ Q.Q.pairing (lowerBackgroundComponent hd (p u).val)
        (lowerPhaseEnergyComponent he' (maxwellianState s m₀ (k + γ / 2)))) v
    have he : E (I u) ≤ b * ‖H.ι (I u)‖ ^ 2 :=
      (congrArg E hU.symm).le.trans (hh.trans_eq (congrArg (fun z => b * ‖H.ι z‖ ^ 2) hU))
    have h := forwardLowerCollision_diagonal hs₀.le hγ.le Q.Q hd he' hw' hk₀ R hM (g t) u he
    simpa only [zero_mul, zero_sub] using h
  let P : WeakerTriple U[s, m₀, k + γ / 2] V[s, w + γ / 2] Y T :=
    { incW := I
      incW_injective := forwardLowerInclusion_injective hd'
      inc := H.ι
      injective := H.injective
      denseRange := H.denseRange
      skewForm := L
      skewConst := 0
      skewConst_nonneg := le_rfl
      abs_skewForm_self_le := fun u => by
        change |L (I u) u| ≤ _
        have he : L (I u) u = 0 := forwardLowerSkew_diagonal hs₀.le hγ.le hd' hw' htr u
        exact (congrArg abs he).le.trans (by simp only [abs_zero, zero_mul, le_refl])
      gardingForm := C
      memLp_gardingForm := hLp
      gardingConst := 0
      gardingConst_nonneg := le_rfl
      gardingCoeff := fun _ => b
      integrableOn_gardingCoeff := (integrable_const b)
      gardingCoeff_nonneg := ae_of_all _ fun _ => hb
      garding := hDiag }
  exact ⟨P, rfl, rfl, rfl, rfl⟩

end KineticTheory.Boltzmann.AMSY
