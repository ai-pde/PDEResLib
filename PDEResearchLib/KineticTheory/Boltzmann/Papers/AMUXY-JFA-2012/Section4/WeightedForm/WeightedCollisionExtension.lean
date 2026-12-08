import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.CoreCollisionLinearity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightAllocation.WeightedSpatialComponentBound

/-! # Density extension of the differentiated weighted collision form

Each weighted Leibniz term of Proposition 4.6 in [AMUXY12],

  `(f, g, h) ↦ ∫_x (T(∂^a f, ∂^b g, ∂^E μ^{1/2}), ⟨v⟩^p h) dx`,

is first bounded on the smooth core by `C (‖u‖ D(v)^{1/2} + D(u)^{1/2} ‖v‖) D(w)^{1/2}`, where
`u, v` are the lifts of `f, g` to the weighted graph `MixedDerivativeGraph K n ρ ℓ`, `w` is the lift
of `h` to the unweighted order-zero graph, and `D` is the collision part of the graph norm. This
file extends such a form by density to a continuous trilinear form on the graphs, with the same
bound, and combines it with the core estimate `exists_weightedPhaseComponent_le`.

## Main definitions

* `AMUXY.JFA.PlainCollisionGraph K`: the order-zero unweighted graph used for the test.
* `AMUXY.JFA.phaseCollisionNorm u`: the collision (dissipation) part of the graph norm.

## Main results

* `AMUXY.JFA.phaseDissipation_root_eq_coordinates`: `D(u)^{1/2}` is the norm of the collision
  coordinates.
* `AMUXY.JFA.core_weightedTerm_bound_of_profile`: a profile bound on smooth fields gives a real
  bound on the core.
* `IsPowerLawNonCutoff.exists_weightedTermForm_of_core_bound`: the continuous extension.
* `IsPowerLawNonCutoff.exists_weightedTermForm`: the extended single-term form of
  Proposition 4.6, for `n ≥ 6`, `ℓ ≥ n`, `|a| + |b| ≤ n` and `0 ≤ p ≤ ρ(ℓ - |β_b|)`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal ContDiff

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "S" => smoothCollisionCore
/-- The unweighted order-zero mixed graph for the collision test: `L²(ℝ⁶)` with the dissipation
`∫ |||h(x, ·)|||² dx`. -/
abbrev AMUXY.JFA.PlainCollisionGraph (K : CollisionKernel 3) := MixedDerivativeGraph K 0 0 0

/-- The collision part of the graph norm: the norm of the collision coordinates of `u`. -/
def AMUXY.JFA.phaseCollisionNorm {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3}
    {w : PhaseWeight 3 3} (u : PhaseDissipationSpace K I w) : ℝ := ‖u.coordinates.snd‖

local notation "D" => phaseCollisionNorm

/-- The dissipation root is the norm of the collision coordinates. -/
theorem AMUXY.JFA.phaseDissipation_root_eq_coordinates {K : CollisionKernel 3}
    {I : PhaseDerivativeSet 3 3} {w : PhaseWeight 3 3} (u : PhaseDissipationSpace K I w) :
    phaseDissipation K u.toEnergy ^ (1 / 2 : ℝ) = ‖u.coordinates.snd‖ₑ := by
  have h : (phaseDissipation K u.toEnergy).toReal = ‖u.coordinates.snd‖ ^ 2 := by
    have h₁ := u.norm_sq
    have h₂ : ‖u‖ ^ 2 = ‖u.toEnergy‖ ^ 2 + ‖u.coordinates.snd‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 u.coordinates
    linarith
  rw [← ENNReal.ofReal_toReal u.finite_dissipation, h, ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The pure dissipation norm is continuous on its energy graph. -/
theorem AMUXY.JFA.continuous_phaseCollisionNorm {K : CollisionKernel 3}
    {I : PhaseDerivativeSet 3 3} {w : PhaseWeight 3 3} :
    Continuous (fun u : PhaseDissipationSpace K I w => D u) :=
  ((WithLp.continuous_snd 2 _ _).comp PhaseDissipationSpace.coordinatesIsometry.continuous).norm

/-- One weighted Leibniz term as a trilinear map on the core:
`(f, g, h) ↦ phaseBackgroundPairing K (∂^E μ^{1/2}) (∂^a f) (∂^b g) (⟨v⟩^p h)`. -/
private def AMUXY.JFA.derivativeTermOnCore
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (a b : A) (p : ℝ) (E : List V) : S →ₗ[ℝ] S →ₗ[ℝ] S →ₗ[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ
    (fun f g => (hK.smoothPhaseCollisionLinear E f g).comp (smoothCollisionCoreWeight p))
    (fun f f' g => by simp only [map_add, LinearMap.add_apply, LinearMap.add_comp])
    (fun c f g => by simp only [map_smul, LinearMap.smul_apply, LinearMap.smul_comp])
    (fun f g g' => by simp only [map_add, LinearMap.add_comp])
    (fun c f g => by simp only [map_smul, LinearMap.smul_comp])).compl₁₂
      (smoothCollisionCoreDerivative a) (smoothCollisionCoreDerivative b)

/-- Evaluation of `derivativeTermOnCore`. -/
private theorem AMUXY.JFA.derivativeTermOnCore_apply {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (a b : A) (p : ℝ) (E : List V) (f g h : S) :
    derivativeTermOnCore hK a b p E f g h =
      phaseBackgroundPairing K (maxwellianDerivative E)
        (smoothPhaseDerivatives f a) (smoothPhaseDerivatives g b) (phaseBracketMul p h) := rfl

/-- For the lift `w` of a core test `h`, `‖|||h(x, ·)|||‖_{L²_x}` is the collision norm of `w`. -/
private theorem AMUXY.JFA.plainGraphSliceNorm_eq
    {K : CollisionKernel 3} (h : S) (w : PlainCollisionGraph K)
  (he : w.toEnergy.representative =ᵐ[volume] h) :
    eLpNorm (velocityDissipationProfile K h) 2 volume = ‖w.coordinates.snd‖ₑ := by
  let a : PhaseDerivativeIndex (derivativeOrders 0 0) := ⟨0, (derivativeOrders 0 0).zero_mem⟩
  have ha (b : PhaseDerivativeIndex (derivativeOrders 0 0)) : b = a := by
    apply Subtype.ext
    funext i
    have hs : (∑ i, b.val i) = 0 := Nat.eq_zero_of_le_zero b.property.1
    have hi := Finset.single_le_sum (f := b.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [hs] at hi
    exact Nat.eq_zero_of_le_zero hi
  have hW : phaseDissipation K w.toEnergy = sliceDissipation K (w.toEnergy.components a) := by
    unfold phaseDissipation
    exact Finset.sum_eq_single a (fun b _ hab => False.elim (hab (ha b))) (by simp)
  have hC : (w.toEnergy.components a : Phase → ℝ) = w.toEnergy.representative := by
    funext z
    let wt : PhaseWeight 3 3 := ContinuousWeight.bracketRpow V ∘
      fun i => (0 : ℝ) * polynomialWeightExponent 0 i
    rw [← phaseWeight_mul_componentRepresentative wt _ a z]
    change bracket z.2 ^ ((0 : ℝ) * polynomialWeightExponent 0 0) *
      phaseComponentRepresentative wt w.toEnergy.components 0 z =
      phaseComponentRepresentative wt w.toEnergy.components 0 z
    simp
  have hMeas : Measurable (w.toEnergy.components a : Phase → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  have hAE := velocityDissipationProfile_congr_ae K hMeas h.property.1.continuous.measurable
    ((Filter.EventuallyEq.of_eq hC).trans he)
  rw [← eLpNorm_congr_ae hAE, eLpNorm_velocityDissipationProfile, ← hW,
    phaseDissipation_root_eq_coordinates]

/-- The real core bound follows from a velocity profile estimate on the
weighted phase graph. -/
theorem AMUXY.JFA.core_weightedTerm_bound_of_profile {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ρ ℓ p : ℝ} {a b : A} (E : List V)
    (hprofile : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u v : MixedDerivativeGraph K n ρ ℓ)
      {f g h : Phase → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport g → HasCompactSupport h →
      IsSmoothGraphRepresentative u f → IsSmoothGraphRepresentative v g →
      ‖phaseBackgroundPairing K (maxwellianDerivative E) (smoothPhaseDerivatives f a)
        (smoothPhaseDerivatives g b) (phaseBracketMul p h)‖ₑ ≤
        C * (‖u.toEnergy‖ₑ * (phaseDissipation K v.toEnergy ^ (1 / 2 : ℝ)) +
          (phaseDissipation K u.toEnergy ^ (1 / 2 : ℝ)) * ‖v.toEnergy‖ₑ) *
          eLpNorm (velocityDissipationProfile K h) 2 volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g h : S,
      let u := hK.smoothGraphLinear n ρ ℓ f
      let v := hK.smoothGraphLinear n ρ ℓ g
      let w := hK.smoothGraphLinear 0 0 0 h
      ‖derivativeTermOnCore hK a b p E f g h‖ ≤
        C * (‖u.toEnergy‖ * D v + D u * ‖v.toEnergy‖) * D w := by
  obtain ⟨C, hC, h⟩ := hprofile
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun f g r => ?_⟩
  intro u v w
  have hu := (hK.smoothGraphLinear_spec n ρ ℓ f).2
  have hv := (hK.smoothGraphLinear_spec n ρ ℓ g).2
  have hw := (hK.smoothGraphLinear_spec 0 0 0 r).1
  have hb := h u v f.property.1 g.property.1 r.property.1 f.property.2 g.property.2
    r.property.2 hu hv
  change _ ≤ C * (‖u.toEnergy‖ₑ * (phaseDissipation K v.toEnergy ^ (1 / 2 : ℝ)) +
    (phaseDissipation K u.toEnergy ^ (1 / 2 : ℝ)) * ‖v.toEnergy‖ₑ) *
    eLpNorm (velocityDissipationProfile K r) 2 volume at hb
  rw [phaseDissipation_root_eq_coordinates, phaseDissipation_root_eq_coordinates,
    plainGraphSliceNorm_eq r w hw] at hb
  have hfin : C * (‖u.toEnergy‖ₑ * ‖v.coordinates.snd‖ₑ +
    ‖u.coordinates.snd‖ₑ * ‖v.toEnergy‖ₑ) * ‖w.coordinates.snd‖ₑ ≠ ⊤ := by finiteness
  rw [derivativeTermOnCore_apply]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness : ‖u.toEnergy‖ₑ *
    ‖v.coordinates.snd‖ₑ ≠ ⊤) (by finiteness : ‖u.coordinates.snd‖ₑ * ‖v.toEnergy‖ₑ ≠ ⊤),
    toReal_enorm, phaseCollisionNorm] using ENNReal.toReal_mono hfin hb

/-- Extend one weighted Leibniz term using a mixed bound on the smooth core. The extension is
unique since the lifts of the core are dense in the three graphs (soft range, `ρ ≥ 0`). -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedTermForm_of_core_bound
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {n : ℕ} {ρ ℓ p : ℝ} (hρ : 0 ≤ ρ) {a b : A} (E : List V)
    (hb₀ : ∃ C : ℝ, 0 ≤ C ∧ ∀ f g h : S,
      let u := hK.smoothGraphLinear n ρ ℓ f
      let v := hK.smoothGraphLinear n ρ ℓ g
      let w := hK.smoothGraphLinear 0 0 0 h
      ‖derivativeTermOnCore hK a b p E f g h‖ ≤
        C * (‖u.toEnergy‖ * D v + D u * ‖v.toEnergy‖) * D w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ F : MixedDerivativeGraph K n ρ ℓ →L[ℝ]
        MixedDerivativeGraph K n ρ ℓ →L[ℝ] PlainCollisionGraph K →L[ℝ] ℝ,
      (∀ u v w, ‖F u v w‖ ≤ C * (‖u.toEnergy‖ * D v + D u * ‖v.toEnergy‖) * D w) ∧
      ∀ f g h : S, F (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear n ρ ℓ g)
        (hK.smoothGraphLinear 0 0 0 h) =
        phaseBackgroundPairing K (maxwellianDerivative E) (smoothPhaseDerivatives f a)
          (smoothPhaseDerivatives g b) (phaseBracketMul p h)  := by
  obtain ⟨C, hC, hb⟩ := hb₀
  let L := hK.smoothGraphLinear n ρ ℓ
  let L₀ := hK.smoothGraphLinear 0 0 0
  have hL := hK.denseRange_smoothGraphLinear hsoft n hρ ℓ
  have hL₀ := hK.denseRange_smoothGraphLinear hsoft 0 (ρ := 0) (by norm_num) 0
  have hCoarse (f g h : S) :
      ‖derivativeTermOnCore hK a b p E f g h‖ ≤ 2 * C * ‖L f‖ * ‖L g‖ * ‖L₀ h‖ := by
    refine (hb f g h).trans ?_
    have hD (u : MixedDerivativeGraph K n ρ ℓ) : D u ≤ ‖u‖ :=
      WithLp.norm_snd_le _ u.coordinates
    have hD₀ (w : PlainCollisionGraph K) : D w ≤ ‖w‖ := WithLp.norm_snd_le _ w.coordinates
    calc
      _ ≤ C * (‖L f‖ * ‖L g‖ + ‖L f‖ * ‖L g‖) * ‖L₀ h‖ := by
        have h₁ := mul_le_mul (L f).norm_toEnergy_le (hD (L g))
          (norm_nonneg _) (norm_nonneg _)
        have h₂ := mul_le_mul (hD (L f)) (L g).norm_toEnergy_le
          (norm_nonneg _) (norm_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC)
          (hD₀ (L₀ h)) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨F, _, hF⟩ := exists_extend_trilinear_of_bound (derivativeTermOnCore hK a b p E)
    L L L₀ hL hL hL₀ (by positivity : 0 ≤ 2 * C) hCoarse
  refine ⟨C, hC, F, ?_, fun f g h => (hF f g h).trans (derivativeTermOnCore_apply hK a b p E f g h)⟩
  let X := MixedDerivativeGraph K n ρ ℓ
  let Q (u : X) (v : X) (w : PlainCollisionGraph K) := ‖F u v w‖ ≤
    C * (‖u.toEnergy‖ * D v + D u * ‖v.toEnergy‖) * D w
  let j (t : S × S × S) : X × X × PlainCollisionGraph K := (L t.1, L t.2.1, L₀ t.2.2)
  have hd : DenseRange j := hL.prodMap (hL.prodMap hL₀)
  have hP : IsClosed {t : X × X × PlainCollisionGraph K | Q t.1 t.2.1 t.2.2} := by
    apply isClosed_le
    · exact (((F.continuous.comp continuous_fst).clm_apply
        (continuous_fst.comp continuous_snd)).clm_apply
        (continuous_snd.comp continuous_snd)).norm
    · exact (continuous_const.mul
        (((PhaseDissipationSpace.toEnergy.continuous.comp continuous_fst).norm.mul
          (continuous_phaseCollisionNorm.comp (continuous_fst.comp continuous_snd))).add
          ((continuous_phaseCollisionNorm.comp continuous_fst).mul
            (PhaseDissipationSpace.toEnergy.continuous.comp
              (continuous_fst.comp continuous_snd)).norm))).mul
        (continuous_phaseCollisionNorm.comp (continuous_snd.comp continuous_snd))
  intro u v w
  exact hd.induction_on (p := fun t => Q t.1 t.2.1 t.2.2) (u, v, w) hP fun ⟨f, g, h⟩ => by
    change ‖F (L f) (L g) (L₀ h)‖ ≤ _
    rw [hF f g h]
    exact hb f g h

/-- A single weighted Leibniz term has a continuous extension to the
energy-dissipation graphs, retaining the mixed energy bound. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedTermForm
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {n : ℕ} {ρ ℓ p : ℝ} (hn : 6 ≤ n) (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    {a b : A} (hab : (∑ i, a i) + ∑ i, b i ≤ n)
    (hp₀ : 0 ≤ p) (hp : p ≤ ρ * polynomialWeightExponent ℓ b) (E : List V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ F : MixedDerivativeGraph K n ρ ℓ →L[ℝ]
        MixedDerivativeGraph K n ρ ℓ →L[ℝ] PlainCollisionGraph K →L[ℝ] ℝ,
      (∀ u v w, ‖F u v w‖ ≤ C * (‖u.toEnergy‖ * D v + D u * ‖v.toEnergy‖) * D w) ∧
      ∀ f g h : S, F (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear n ρ ℓ g)
        (hK.smoothGraphLinear 0 0 0 h) =
        phaseBackgroundPairing K (maxwellianDerivative E) (smoothPhaseDerivatives f a)
          (smoothPhaseDerivatives g b) (phaseBracketMul p h)  :=
  hK.exists_weightedTermForm_of_core_bound hsoft hρ E
    (core_weightedTerm_bound_of_profile hK E
      (hK.exists_weightedPhaseComponent_le hsoft hn hρ hℓ hab hp₀ hp E))

end KineticTheory.Boltzmann
