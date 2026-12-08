import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Moments.DifferentiatedSource
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Transport.MomentDifferentiation
/-! # Spatial weak derivatives of the hard-potential moment source -/
open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "A" => Fin 3 → ℕ
local notation "Ix" => PhaseDerivativeIndex
local notation "e" => fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))
/-- The time derivative of the moment predicted by the Boltzmann equation.
The flux requires one spatial derivative in addition to the chosen order. -/
def hardSpatialMomentSource
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N)
    {a : Fin 3 → ℕ} (ha : (∑ j, a j) < N) (i : MacroMomentIdx) (u : W K N) : Z :=
  let ψ := macroMomentDual i
  let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
  (-(spatialFluxDivergenceCLM ψ ha u)) +
    hK.linearizedSpatialMomentCLM (hhard.trilinear_range hK) ψ k u +
    hardQuadraticDualMomentCLM hK hhard hN k i u u
/-- A bounded bilinear map applied to the diagonal of a measurable time field is measurable. -/
private theorem aestronglyMeasurable_bilin_diagonal {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] E →L[ℝ] F) {f : ℝ → E} {μ : Measure ℝ}
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (fun t => B (f t) (f t)) μ :=
  B.continuous₂.comp_aestronglyMeasurable (hf.prodMk hf)
/-- The quadratic dual source `h(u(t), u(t))` is square integrable in time when `u` is in time `L²`
of the graph and essentially bounded in energy, by (6.6). -/
private theorem memLp_hardQuadraticDualMomentCLM_diagonal
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N)
    (k : Ix (derivativeOrders N 0)) (i : MacroMomentIdx)
    {μ : Measure ℝ} {u : ℝ → W K N} (hu : MemLp u 2 μ) {M : ℝ}
    (hM : ∀ᵐ t ∂μ, ‖(u t).toEnergy‖ ≤ M) :
    MemLp (fun t => hardQuadraticDualMomentCLM hK hhard hN k i (u t) (u t)) 2 μ := by
  let Q := hardQuadraticDualMomentCLM hK hhard hN k i
  let M' := ContinuousLinearMap.id ℝ (W K N) - spatialMacroPartCLM hK N
  let d (t : ℝ) := phaseCollisionNorm (M' (u t))
  let g (t : ℝ) := (spatialMacroCoefficientGradient (u t)).toReal
  have hm := M'.comp_memLp' hu
  have hd : MemLp d 2 μ := by
    apply hm.of_le_mul
      (continuous_phaseCollisionNorm.comp_aestronglyMeasurable hm.1) (c := 1)
    exact ae_of_all _ fun t => by
      change ‖d t‖ ≤ 1 * ‖M' (u t)‖
      have h : 0 ≤ d t := norm_nonneg _
      rw [Real.norm_of_nonneg h, one_mul]
      exact WithLp.norm_snd_le _ (M' (u t)).coordinates
  have hG : MemLp (g + d) 2 μ := (memLp_spatialMacroCoefficientGradient_toReal hu).add hd
  obtain ⟨C, hC, hBound⟩ := exists_enorm_hardQuadraticDualMomentCLM_self_le hK hhard hN i
  have hQm : AEStronglyMeasurable (fun t => Q (u t) (u t)) μ :=
    aestronglyMeasurable_bilin_diagonal Q hu.1
  refine hG.of_le_mul hQm (c := C.toReal * M) ?_
  filter_upwards [hM] with t ht
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hC (ENNReal.mul_ne_top enorm_ne_top
    (ENNReal.add_ne_top.mpr ⟨spatialMacroCoefficientGradient_ne_top (u t), enorm_ne_top⟩)))
      (hBound (u t) k)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add
    (spatialMacroCoefficientGradient_ne_top (u t)) enorm_ne_top, toReal_enorm] at h
  change ‖Q (u t) (u t)‖ ≤ C.toReal * (‖(u t).toEnergy‖ * (g t + d t)) at h
  have ht' : 0 ≤ g t + d t := add_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  calc
    _ ≤ C.toReal * (‖(u t).toEnergy‖ * (g t + d t)) := h
    _ = (C.toReal * ‖(u t).toEnergy‖) * (g t + d t) := (mul_assoc _ _ _).symm
    _ ≤ (C.toReal * M) * (g t + d t) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht ENNReal.toReal_nonneg) ht'
    _ = _ := congrArg ((C.toReal * M) * ·) (Real.norm_of_nonneg ht').symm
/-- The differentiated source of any locally bounded spatial solution is
square-integrable in time with values in spatial L². -/
theorem memLp_hardSpatialMomentSource
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N)
    {a : Fin 3 → ℕ} (ha : (∑ j, a j) < N) (i : MacroMomentIdx)
    {μ : Measure ℝ} {u : ℝ → W K N} (hu : MemLp u 2 μ) {M : ℝ}
    (hM : ∀ᵐ t ∂μ, ‖(u t).toEnergy‖ ≤ M) :
    MemLp (fun t => hardSpatialMomentSource hK hhard hN ha i (u t)) 2 μ := by
  unfold hardSpatialMomentSource
  dsimp only
  apply MemLp.add
  · apply MemLp.add
    · exact ((spatialFluxDivergenceCLM (macroMomentDual i) ha).comp_memLp' hu).neg
    · exact (hK.linearizedSpatialMomentCLM (hhard.trilinear_range hK) (macroMomentDual i)
        ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩).comp_memLp' hu
  · exact memLp_hardQuadraticDualMomentCLM_diagonal hK hhard hN _ i hu hM
private theorem hasWeakLineDeriv_momentSource_sum {d : V}
    {f l q f' l' q' : Lp ℝ 2 (volume : Measure V)}
    (hf : HasWeakLineDeriv volume ⊤ (f : V → ℝ) d (f' : V → ℝ))
    (hl : HasWeakLineDeriv volume ⊤ (l : V → ℝ) d (l' : V → ℝ))
    (hq : HasWeakLineDeriv volume ⊤ (q : V → ℝ) d (q' : V → ℝ)) :
    HasWeakLineDeriv volume ⊤ ((-f + l + q : Lp ℝ 2 volume) : V → ℝ) d
      ((-f' + l' + q' : Lp ℝ 2 volume) : V → ℝ) := by
  have hAdd (f g q : Lp ℝ 2 (volume : Measure V)) :
      ⇑(-f + g + q) =ᵐ[volume] -(⇑f : V → ℝ) + (⇑g : V → ℝ) + (⇑q : V → ℝ) :=
    (Lp.coeFn_add _ _).trans (((Lp.coeFn_add _ _).trans ((Lp.coeFn_neg _).add
      EventuallyEq.rfl)).add EventuallyEq.rfl)
  exact ((hf.neg.add hl).add hq).congr_ae
    (ae_restrict_of_ae (hAdd f l q).symm) (ae_restrict_of_ae (hAdd f' l' q').symm)
/-- The quadratic dual source satisfies the weak spatial derivative rule, by the Leibniz rule for
collision moments. -/
private theorem hasWeakLineDeriv_hardQuadraticDualMomentCLM {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N)
    {a : A} (ha : (∑ j, a j) < N) (j : Fin 3) (hb : (∑ k, (a + Pi.single j 1 : A) k) ≤ N)
    (i : MacroMomentIdx) (u : W K N) :
    let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
    let l : Ix (derivativeOrders N 0) :=
      ⟨momentSpatialIndex (a + Pi.single j 1), momentSpatialIndex_mem hb⟩
    HasWeakLineDeriv volume ⊤ (hardQuadraticDualMomentCLM hK hhard hN k i u u : V → ℝ) (e j)
      (hardQuadraticDualMomentCLM hK hhard hN l i u u : V → ℝ) := by
  intro k l
  let ψ := macroMomentDual i
  have h := hK.hasWeakLineDeriv_differentiatedCollisionMoment (hhard.trilinear_range hK) ψ u u
    (a := momentSpatialIndex a) ha j
  have hl : l.val = k.val + Pi.single (.inl j) 1 := momentSpatialIndex_add_single a j
  have hq := hardQuadraticDualMomentCLM_ae hK hhard hN k i u u
  have hq' := hardQuadraticDualMomentCLM_ae hK hhard hN l i u u
  have hq'' := hq'.trans (EventuallyEq.of_eq
    (congrArg (hK.differentiatedCollisionMoment (hhard.trilinear_range hK) ψ u u) hl))
  exact h.congr_ae (ae_restrict_of_ae hq.symm) (ae_restrict_of_ae hq''.symm)
section
attribute [local irreducible] hardQuadraticDualMomentCLM
  IsPowerLawNonCutoff.linearizedSpatialMomentCLM spatialFluxDivergenceCLM
/-- The three terms of the differentiated time source commute with weak
spatial differentiation on the solution graph. -/
theorem hasWeakLineDeriv_hardSpatialMomentSource
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N)
    {a : A} (ha : (∑ j, a j) < N) (j : Fin 3) (hb : (∑ k, (a + Pi.single j 1 : A) k) < N)
    (i : MacroMomentIdx) (u : W K N) :
    HasWeakLineDeriv volume ⊤ (hardSpatialMomentSource hK hhard hN ha i u : V → ℝ) (e j)
      (hardSpatialMomentSource hK hhard hN hb i u : V → ℝ) := by
  let ψ := macroMomentDual i
  let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
  let l : Ix (derivativeOrders N 0) :=
    ⟨momentSpatialIndex (a + Pi.single j 1), momentSpatialIndex_mem hb.le⟩
  unfold hardSpatialMomentSource
  dsimp only
  exact hasWeakLineDeriv_momentSource_sum
    (f := spatialFluxDivergenceCLM ψ ha u) (f' := spatialFluxDivergenceCLM ψ hb u)
    (l := hK.linearizedSpatialMomentCLM (hhard.trilinear_range hK) ψ k u)
    (l' := hK.linearizedSpatialMomentCLM (hhard.trilinear_range hK) ψ l u)
    (q := hardQuadraticDualMomentCLM hK hhard hN k i u u)
    (q' := hardQuadraticDualMomentCLM hK hhard hN l i u u)
    (hasWeakLineDeriv_spatialFluxDivergenceCLM u ψ ha j hb)
    (hK.hasWeakLineDeriv_linearizedSpatialMomentCLM (hhard.trilinear_range hK) ψ u ha j hb.le)
    (hasWeakLineDeriv_hardQuadraticDualMomentCLM hK hhard hN ha j hb.le i u)
end
end KineticTheory.Boltzmann.AMUXY.AA
