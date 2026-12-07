import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.FrozenDensityEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationPhaseEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationProfiles

/-! # The weak derivative of the successive difference (7.21) -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal

/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- Local notation for `(some (Sum.inl i) : SpatialDerivative)`. -/
local notation "a[" i "]" => (some (Sum.inl i) : SpatialDerivative)
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule (Vel 3)`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule (Vel 3)

/-- `L (u + z) - L (v + z)` equals `L (u - v)`. -/
private theorem map_sub_shared_add {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (u v z : E) : L (u + z) - L (v + z) = L (u - v) :=
  (L.map_sub (u + z) (v + z)).symm.trans (congrArg L (add_sub_add_right_eq_sub u v z))

/-- Assume `∀ g u v, C g (u + v) = C g u + C g v`, `∀ g g' u, C (g - g') u = C g u - C g' u`, and
`∀ g u v, C g (u - v) = C g u - C g v`. Then `C g (u + z) - C g'` preserves addition. -/
private theorem bilinear_sub_shared_add {E F G : Type*}
    [AddCommGroup E] [AddCommGroup F] [AddCommGroup G] (C : E → F → G)
    (ha : ∀ g u v, C g (u + v) = C g u + C g v)
    (hs₁ : ∀ g g' u, C (g - g') u = C g u - C g' u)
    (hs₂ : ∀ g u v, C g (u - v) = C g u - C g v)
    (g g' : E) (u v z : F) :
    C g (u + z) - C g' (v + z) = C g (u - v) + C (g - g') v + C (g - g') z := by
  simp only [ha, hs₁, hs₂]
  abel

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Subtracting two frozen problems with the same datum gives the
continuous diagonal, mixed, and Maxwellian-source terms of (7.21). -/
theorem frozenDifferenceEquation_memW {K : CollisionKernel 3}
    {s γ w k T : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < w) (hT : 0 < T)
    (Q : RealWeightedCollisionForm K s γ w)
    (hwk : w ≤ derivativeWeight m₀ k none)
    (htr : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k a[i])
    (hbg : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (f₀ : WeightedJet 0 m₀ k) (hf₀ : f₀.IsReal)
    (g g' f f' : ℝ → WeightedJet 0 m₀ k) (F F' : ℝ → WeightedJet s m₀ (k + γ / 2)) :
    let ν := volume.restrict (Ioo 0 T)
    let d := w + γ / 2
    let e := d + 2 * s
    let hwd : w ≤ d := by dsimp [d]; linarith
    let H := phaseSignGelfandBetween μ hs₀ hwd
    let D := (realVelocityInclusion (s := s) le_rfl (show d ≤ e by dsimp [e]; linarith))
      |>.compLpL 2 μ
    let J := lowerPhaseEnergyComponent he
    let G := lowerBackgroundComponent (s := 0) hbg
    let L := phaseTransport m₀ k w htr
    let C := integrateVelocityForm μ Q.pairing
    let M := maxwellianState 0 m₀ k
    let M₁ := maxwellianState s m₀ (k + γ / 2)
    let V (t : ℝ) := J (F t - F' t)
    let U (t : ℝ) := D (V t)
    let W (t : ℝ) := C (G (g t + M)) (V t) +
      C (G (g t - g' t)) (J (F' t)) + C (G (g t - g' t)) (J M₁) -
      H.j (L (f t - f' t))
    FrozenWeakEquation K T g f f₀ → FrozenWeakEquation K T g' f' f₀ →
    MemLp g ⊤ ν → MemLp g' ⊤ ν → MemLp f 2 ν → MemLp f' 2 ν →
    MemLp F 2 ν → MemLp F' 2 ν →
    (∀ᵐ t ∂ν, (g t).IsReal ∧ (f t).IsReal ∧ (F t).IsReal ∧ (f t).SameTopCoeffs (F t)) →
    (∀ᵐ t ∂ν, (g' t).IsReal ∧ (f' t).IsReal ∧ (F' t).IsReal ∧ (f' t).SameTopCoeffs (F' t)) →
    H.MemW 0 T 2 2 U W ∧ H.continuousRep 0 T U 0 = 0 ∧
      ∀ᵐ t ∂ν, H.ι (U t) = lowerRealPhasePivot hwk (f t - f' t) := by
  intro ν d e hwd H D J G L C M M₁ V U W heq heq' hg hg' hf hf' hF hF' hR hR'
  let U₁ (t : ℝ) := D (J (F t + M₁))
  let U₂ (t : ℝ) := D (J (F' t + M₁))
  let W₁ (t : ℝ) := C (G (g t + M)) (J (F t + M₁)) - H.j (L (f t + M))
  let W₂ (t : ℝ) := C (G (g' t + M)) (J (F' t + M₁)) - H.j (L (f' t + M))
  have h := frozenDensityEquation_memW hK hfwd hk hkin hs₀ hs hγ hγ₁ hw hT
    Q hwk htr hbg he f₀ hf₀ g f F heq hg hf hF hR
  have h' := frozenDensityEquation_memW hK hfwd hk hkin hs₀ hs hγ hγ₁ hw hT
    Q hwk htr hbg he f₀ hf₀ g' f' F' heq' hg' hf' hF' hR'
  change H.MemW 0 T 2 2 U₁ W₁ ∧ _ at h
  change H.MemW 0 T 2 2 U₂ W₂ ∧ _ at h'
  have hU : U₁ - U₂ = U := by
    funext t
    exact map_sub_shared_add (D.comp J) (F t) (F' t) M₁
  have hW : W₁ - W₂ = W := by
    funext t
    have hG := map_sub_shared_add G (g t) (g' t) M
    have hTr := map_sub_shared_add (H.j.comp L) (f t) (f' t) M
    have hSub (b b' : Lp (Hᵣ 0 d) ⊤ μ) (u : Lp (Hᵣ s e) 2 μ) :
        C (b - b') u = C b u - C b' u := by
      have hEq : C (b - b') = C b - C b' := map_sub C b b'
      exact congrArg (fun Q : Lp (Hᵣ s e) 2 μ →L[ℝ] StrongDual ℝ (Lp (Hᵣ s d) 2 μ) =>
        Q u) hEq
    have hC := bilinear_sub_shared_add (fun b u => C b u)
      (fun b u v => (C b).map_add u v)
      hSub
      (fun b u v => (C b).map_sub u v)
      (G (g t + M)) (G (g' t + M)) (J (F t)) (J (F' t)) (J M₁)
    have hc :
        C (G (g t + M)) (J (F t + M₁)) - C (G (g' t + M)) (J (F' t + M₁)) =
          C (G (g t + M)) (J (F t - F' t)) +
            C (G (g t - g' t)) (J (F' t)) + C (G (g t - g' t)) (J M₁) := by
      have h₁ := congrArg (C (G (g t + M))) (map_add J (F t) M₁)
      have h₂ := congrArg (C (G (g' t + M))) (map_add J (F' t) M₁)
      have h₃ := congrArg (C (G (g t + M))) (map_sub J (F t) (F' t)).symm
      have h₄ := congrArg (fun z => C z (J (F' t))) hG
      have h₅ := congrArg (fun z => C z (J M₁)) hG
      exact (congrArg₂ (· - ·) h₁ h₂).trans
        (hC.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) h₃ h₄) h₅))
    calc
      _ = (C (G (g t + M)) (J (F t + M₁)) - C (G (g' t + M)) (J (F' t + M₁))) -
          (H.j (L (f t + M)) - H.j (L (f' t + M))) := sub_sub_sub_comm _ _ _ _
      _ = _ := congrArg₂ (· - ·) hc hTr
  have hE := h.1.sub h'.1
  rw [hU, hW] at hE
  have hInit := initial_trace_sub hT h.1 h'.1
  rw [hU, h.2, h'.2, sub_self] at hInit
  refine ⟨hE, hInit, ?_⟩
  filter_upwards [hR, hR'] with t ht ht'
  have hde : d ≤ e := by dsimp [e]; linarith
  have hfr : (f t - f' t).IsReal := (WeightedJet.realSubmodule 0 m₀ k).sub_mem ht.2.1 ht'.2.1
  have hFr : (F t - F' t).IsReal := (WeightedJet.realSubmodule s m₀ (k + γ / 2)).sub_mem
    ht.2.2.1 ht'.2.2.1
  have hRep := ht.2.2.2.sub ht'.2.2.2
  change H.ι ((realVelocityInclusion (s := s) le_rfl hde).compLpL 2 μ
    (lowerPhaseEnergyComponent he (F t - F' t))) = _
  rw [lowerPhaseEnergyComponent_weight_comp hde he (F t - F' t) hFr]
  exact phaseSignGelfand_lowerPhaseEnergyComponent hs₀ hwd hwk (hde.trans he) hfr hFr hRep

end KineticTheory.Boltzmann.AMSY
