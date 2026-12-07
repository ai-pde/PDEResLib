import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.VelocitySignLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.FrozenSignEnergy

/-! # The real phase-space pivot for the signed velocity test -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure V)`. -/
local notation "L" => Lp ℝ 2 (volume : Measure V)
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "J" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

/-- If `0 ≤ s`, then `velocitySignPivot s w hs (J s w (weightedSchwartzCLM (-w) φ))` equals
`φ.toLp 2`. -/
private theorem velocitySignPivot_schwartz_without_weight {s w : ℝ} (hs : 0 ≤ s) (φ : S) :
    velocitySignPivot s w hs (J s w (weightedSchwartzCLM (-w) φ)) = φ.toLp 2 := by
  let u := J s w (weightedSchwartzCLM (-w) φ)
  have hw (x : V) : bracket x ^ w * weightedSchwartzCLM (-w) φ x = φ x := by
    rw [weightedSchwartzCLM_apply, ← mul_assoc, ← Real.rpow_add (bracket_pos x), add_neg_cancel,
      Real.rpow_zero, one_mul]
  apply Lp.ext
  filter_upwards [ae_toL2_toBessel_eq_velocitySignPivot hs u,
    weightedVelocityProfile_ofSchwartz s w hs (weightedSchwartzCLM (-w) φ), φ.coeFn_toLp 2]
      with x h₀ h₁ h₂
  rw [h₂]
  exact Complex.ofReal_injective (h₀.symm.trans (h₁.trans (congrArg Complex.ofReal (hw x))))

/-- If `0 ≤ s`, then `(velocitySignPivot s w hs (J s w φ) : V → ℝ)` agrees with the map `fun v =>
bracket v ^ w * φ v` almost everywhere with respect to `volume`. -/
theorem ae_velocitySignPivot_of_schwartz {s w : ℝ} (hs : 0 ≤ s) (φ : S) :
    (velocitySignPivot s w hs (J s w φ) : V → ℝ) =ᵐ[volume]
      fun v => bracket v ^ w * φ v := by
  filter_upwards [ae_toL2_toBessel_eq_velocitySignPivot hs (J s w φ),
    weightedVelocityProfile_ofSchwartz s w hs φ] with v h₀ h₁
  exact Complex.ofReal_injective (h₀.symm.trans h₁)

/-- If `0 ≤ s`, then `velocitySignPivot s w hs` has dense range. -/
private theorem denseRange_velocitySignPivot {s w : ℝ} (hs : 0 ≤ s) :
    DenseRange (velocitySignPivot s w hs) := by
  apply Dense.mono (hd := SchwartzMap.denseRange_toLpCLM (E := V) (F := ℝ)
    (p := 2) ENNReal.ofNat_ne_top (μ := volume))
  rintro _ ⟨φ, rfl⟩
  exact ⟨J s w (weightedSchwartzCLM (-w) φ), velocitySignPivot_schwartz_without_weight hs φ⟩

/-- If `A` has dense range, then `A.compLpL 2 μ` has dense range. -/
private theorem denseRange_compLp_of_denseRange {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure X) (A : E →L[ℝ] F) (hA : DenseRange A) :
    DenseRange (A.compLpL 2 μ) := by
  let K := (A.compLpL 2 μ).toLinearMap.range.topologicalClosure
  intro u
  have hu : u ∈ K := by
    refine Lp.induction (p := 2) ENNReal.ofNat_ne_top (motive := fun v => v ∈ K) ?_ ?_
      (Submodule.isClosed_topologicalClosure _) u
    · intro c s hs hμs
      let g (z : F) : Lp F 2 μ := indicatorConstLp 2 hs hμs.ne z
      have hgc : Continuous g := by
        let C := Real.sqrt ((μ s).toReal)
        have hC : 0 ≤ C := Real.sqrt_nonneg _
        have hLip : LipschitzWith ⟨C, hC⟩ g := by
          apply LipschitzWith.of_dist_le_mul
          intro a b
          simp only [dist_eq_norm, g, indicatorConstLp_sub]
          change ‖indicatorConstLp 2 hs hμs.ne (a - b)‖ ≤ C * ‖a - b‖
          rw [norm_indicatorConstLp (p := 2) two_ne_zero ENNReal.ofNat_ne_top]
          simp [C, Real.sqrt_eq_rpow, Measure.real, mul_comm]
        exact hLip.continuous
      rw [Lp.simpleFunc.coe_indicatorConst]
      change g c ∈ K
      refine hA.induction_on c (Submodule.isClosed_topologicalClosure _ |>.preimage hgc) fun x => ?_
      refine Submodule.le_topologicalClosure _ ⟨indicatorConstLp 2 hs hμs.ne x, ?_⟩
      apply Lp.ext
      filter_upwards [A.coeFn_compLpL (indicatorConstLp 2 hs hμs.ne x),
        indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := x),
        indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := A x)]
        with t ht h₁ h₂
      change A.compLpL 2 μ (indicatorConstLp 2 hs hμs.ne x) t = _
      rw [ht, h₁, h₂]
      by_cases h : t ∈ s <;> simp [h]
    · exact fun _ _ _ _ _ hf hg => K.add_mem hf hg
  change u ∈ (↑K : Set (Lp F 2 μ)) at hu
  rw [Submodule.topologicalClosure_coe] at hu
  exact hu

/-- `Hᵣ s w` is complete. -/
instance realVelocitySign_complete (s w : ℝ) : CompleteSpace (Hᵣ s w) :=
  (WeightedBesselPotentialSpace.isClosed_realSubmodule (E := V) s w).isComplete.completeSpace_coe

/-- Gelfand triple with velocity (H^s) dissipation and the weighted
real (L²) pivot, integrated in the spatial variable. -/
def phaseSignGelfand {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {s w : ℝ} (hs : 0 ≤ s) :
    GelfandTriple (Lp (Hᵣ s w) 2 μ) (Lp L 2 μ) := by
  let A := velocitySignPivot s w hs
  refine ⟨A.compLpL 2 μ, ?_, denseRange_compLp_of_denseRange μ A
    (denseRange_velocitySignPivot hs)⟩
  intro u v h
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL u, A.coeFn_compLpL v] with x hx hy
  have hxy := congrArg (fun U : Lp L 2 μ => U x) h
  exact velocitySignPivot_injective hs (hx.symm.trans (hxy.trans hy))

set_option maxHeartbeats 550000 in
/-- The dissipation weight and the real energy weight may differ. The
inclusion of the higher-weight space has dense range in the energy pivot. -/
def phaseSignGelfandBetween {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {s w r : ℝ} (hs : 0 ≤ s) (hw : w ≤ r) :
    GelfandTriple (Lp (Hᵣ s r) 2 μ) (Lp L 2 μ) := by
  let P := velocitySignPivot s w hs
  let I := realVelocityInclusion (s := s) le_rfl hw
  let A := P.comp I
  have hi : Function.Injective I := by
    intro u v h
    apply Subtype.ext
    apply WeightedBesselPotentialSpace.toDistribution_injective
    have he := congrArg (fun x : Hᵣ s w => x.val.toDistribution) h
    change (spatialCollisionWeakInclusion le_rfl hw u.val).toDistribution =
      (spatialCollisionWeakInclusion le_rfl hw v.val).toDistribution at he
    rwa [toDistribution_spatialCollisionWeakInclusion,
      toDistribution_spatialCollisionWeakInclusion] at he
  have hd : DenseRange A := by
    apply Dense.mono (hd := SchwartzMap.denseRange_toLpCLM (E := V) (F := ℝ)
      (p := 2) ENNReal.ofNat_ne_top (μ := volume))
    rintro _ ⟨φ, rfl⟩
    refine ⟨J s r (weightedSchwartzCLM (-w) φ), ?_⟩
    change P (I (J s r (weightedSchwartzCLM (-w) φ))) = _
    rw [realVelocityInclusion_of_schwartz]
    exact velocitySignPivot_schwartz_without_weight hs φ
  refine ⟨A.compLpL 2 μ, ?_, denseRange_compLp_of_denseRange μ A hd⟩
  intro u v huv
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL u, A.coeFn_compLpL v] with x hx hy
  have hxy := congrArg (fun U : Lp L 2 μ => U x) huv
  exact hi (velocitySignPivot_injective hs (hx.symm.trans (hxy.trans hy)))

/-- If `0 < s` and `s < 1`, then the map `fun x => velocityNegativePart hs₀ hs (u x)` belongs to
$L^2$ with respect to `μ`. -/
private theorem memLp_velocityNegativePart {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s w : ℝ} (hs₀ : 0 < s) (hs : s < 1) (u : Lp (Hᵣ s w) 2 μ) :
    MemLp (fun x => velocityNegativePart hs₀ hs (u x)) 2 μ := by
  obtain ⟨C, hC, hB⟩ := exists_norm_velocityNegativePart_le (w := w) hs₀ hs
  exact ((Lp.memLp u).norm.const_mul C).of_le
    ((continuous_velocityNegativePart hs₀ hs).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u))
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
      exact hB _)

/-- Lifting the phase-space negative part preserves the velocity
regularity needed for the negative-part test. -/
def phaseNegativePart {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s w : ℝ} (hs₀ : 0 < s) (hs : s < 1) (u : Lp (Hᵣ s w) 2 μ) :
    Lp (Hᵣ s w) 2 μ :=
  (memLp_velocityNegativePart hs₀ hs u).toLp _

/-- If `0 < s` and `s < 1`, then `(phaseNegativePart hs₀ hs u : X → Hᵣ s w)` agrees with the map
`fun x => velocityNegativePart hs₀ hs (u x)` almost everywhere with respect to `μ`. -/
theorem coeFn_phaseNegativePart {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s w : ℝ} (hs₀ : 0 < s) (hs : s < 1) (u : Lp (Hᵣ s w) 2 μ) :
    (phaseNegativePart hs₀ hs u : X → Hᵣ s w) =ᵐ[μ] fun x => velocityNegativePart hs₀ hs (u x) :=
  (memLp_velocityNegativePart hs₀ hs u).coeFn_toLp

set_option maxHeartbeats 650000 in
/-- Assume `0 < s`, `s < 1`, and `w ≤ r`. Then `(phaseSignGelfandBetween μ hs₀.le hw).ι
(phaseNegativePart hs₀ hs u)` equals `fiberNegativePartL2 ((phaseSignGelfandBetween μ hs₀.le hw).ι
u)`. -/
theorem phaseSignGelfandBetween_negativePart {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s w r : ℝ} (hs₀ : 0 < s) (hs : s < 1) (hw : w ≤ r)
    (u : Lp (Hᵣ s r) 2 μ) :
    (phaseSignGelfandBetween μ hs₀.le hw).ι (phaseNegativePart hs₀ hs u) =
      fiberNegativePartL2 ((phaseSignGelfandBetween μ hs₀.le hw).ι u) := by
  let I := realVelocityInclusion (s := s) le_rfl hw
  let P := velocitySignPivot s w hs₀.le
  let A := P.comp I
  let T := A.compLpL 2 μ
  let N := phaseNegativePart hs₀ hs u
  change T N = fiberNegativePartL2 (T u)
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL N, A.coeFn_compLpL u, coeFn_phaseNegativePart hs₀ hs u,
    coeFn_fiberNegativePartL2 (T u)] with x hN hu hN' hf
  change T N x = fiberNegativePartL2 (T u) x
  have hpart : A (N x) = signedNegativePartL2 (A (u x)) := by
    change P (I (N x)) = signedNegativePartL2 (P (I (u x)))
    rw [hN', velocityNegativePart_weight_inclusion hs₀ hs hw, velocitySignPivot_negativePart]
  exact hN.trans (hpart.trans ((congrArg signedNegativePartL2 hu.symm).trans hf.symm))

/-- If `0 < s` and `s < 1`, then there exists `C : ℝ` such that `C` is nonnegative and for every
`u : Lp (Hᵣ s w) 2 μ`, the norm of `phaseNegativePart hs₀ hs u` is bounded above by `C * ‖u‖`. -/
theorem exists_norm_phaseNegativePart_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s w : ℝ} (hs₀ : 0 < s) (hs : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Lp (Hᵣ s w) 2 μ, ‖phaseNegativePart hs₀ hs u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, hB⟩ := exists_norm_velocityNegativePart_le (w := w) hs₀ hs
  refine ⟨C, hC, fun u => ?_⟩
  rw [Lp.norm_def, Lp.norm_def]
  unfold phaseNegativePart
  rw [eLpNorm_congr_ae (memLp_velocityNegativePart hs₀ hs u).coeFn_toLp]
  have hle : eLpNorm (fun x => velocityNegativePart hs₀ hs (u x)) 2 μ ≤
      eLpNorm (C • fun x => ‖u x‖) 2 μ := by
    apply eLpNorm_mono_ae
    filter_upwards with x
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
    exact hB _
  rw [eLpNorm_const_smul, eLpNorm_norm] at hle
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top (Lp.memLp u).eLpNorm_ne_top) hle
  simpa only [ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hC] using ht

/-- Assume `0 < s`, `s < 1`, and `u` converges to `v` at infinity. Then there exists `ns : ℕ → ℕ`
such that `ns` is strictly increasing and the map `fun n => phaseNegativePart hs₀ hs (u (ns n))`
converges to `phaseNegativePart hs₀ hs v` at infinity. -/
private theorem exists_subseq_phaseNegativePart_tendsto {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s w : ℝ} (hs₀ : 0 < s) (hs : s < 1)
    {u : ℕ → Lp (Hᵣ s w) 2 μ} {v : Lp (Hᵣ s w) 2 μ} (hu : Tendsto u atTop (𝓝 v)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ Tendsto (fun n => phaseNegativePart hs₀ hs (u (ns n)))
      atTop (𝓝 (phaseNegativePart hs₀ hs v)) := by
  have hElp : Tendsto (fun n => eLpNorm (⇑(u n) - ⇑v) 2 μ) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hu
  have hMeasure := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (fun n => (Lp.memLp (u n)).1) (Lp.memLp v).1 hElp
  obtain ⟨ns, hns, hae⟩ := hMeasure.exists_seq_tendsto_ae
  obtain ⟨C, hC, hbound⟩ := exists_norm_velocityNegativePart_le (w := w) hs₀ hs
  have ht := tendsto_eLpNorm_continuous_of_ae_and_growth
    (velocityNegativePart (w := w) hs₀ hs) (continuous_velocityNegativePart hs₀ hs) hC hbound
    (fun n => Lp.memLp (u (ns n))) (Lp.memLp v) hae (hElp.comp hns.tendsto_atTop)
  refine ⟨ns, hns, (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr ?_⟩
  convert ht using 1
  funext n
  exact eLpNorm_congr_ae ((memLp_velocityNegativePart hs₀ hs (u (ns n))).coeFn_toLp.sub
    (memLp_velocityNegativePart hs₀ hs v).coeFn_toLp)

/-- If `0 < s` and `s < 1`, then `phaseNegativePart (μ := μ) (w := w) hs₀ hs` is continuous. -/
theorem continuous_phaseNegativePart {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s w : ℝ} (hs₀ : 0 < s) (hs : s < 1) :
    Continuous (phaseNegativePart (μ := μ) (w := w) hs₀ hs) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  apply tendsto_of_seq_tendsto
  intro u hu
  by_contra hbad
  rw [Metric.tendsto_atTop] at hbad
  push Not at hbad
  obtain ⟨ε, hε, hεf⟩ := hbad
  have hfreq : ∃ᶠ n in atTop,
      ε ≤ dist (phaseNegativePart hs₀ hs (u n)) (phaseNegativePart hs₀ hs v) :=
    frequently_atTop.2 hεf
  obtain ⟨ns, hns, hn⟩ := exists_seq_forall_of_frequently hfreq
  obtain ⟨js, _, hj⟩ := exists_subseq_phaseNegativePart_tendsto hs₀ hs (hu.comp hns)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hj ε hε
  exact (not_lt_of_ge (hn (js M))) (hM M le_rfl)

end KineticTheory.Boltzmann.AMSY
