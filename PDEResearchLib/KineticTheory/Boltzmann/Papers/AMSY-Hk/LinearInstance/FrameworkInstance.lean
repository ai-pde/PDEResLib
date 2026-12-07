import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.Garding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.Transport
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.CollisionDiagonal

/-! # The framework instance for the exponentially weighted polynomial equation -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped ProjectedSpace ForwardFormInstances

/-- The real weighted jet space `WeightedJet.realSubmodule s m (k + γ / 2)`. -/
local notation "W[" s "," γ "," m "," k "]" => WeightedJet.realSubmodule s m (k + γ / 2)
/-- The forward energy subspace `forwardEnergySubmodule 0 m k`. -/
local notation "E[" m "," k "]" => forwardEnergySubmodule 0 m k
/-- The forward trial space `ForwardTrialSpace m k`. -/
local notation "V[" m "," k "]" => ForwardTrialSpace m k

attribute [local instance 4000] WeightedJet.realSubmoduleInnerProductSpace
  WeightedJet.realSubmoduleCompleteSpace

/-- If `Q` belongs to $L^2$ with respect to `volume.restrict (Ioo 0 T)`, then the map `fun t => -Q
t + A` belongs to $L^2$ with respect to `volume.restrict (Ioo 0 T)`. -/
theorem memLp_forward_gardingForm {F : Type*} [NormedAddCommGroup F] {T : ℝ}
    {Q : ℝ → F} (hQ : MemLp Q 2 (volume.restrict (Ioo 0 T))) (A : F) :
    MemLp (fun t => -Q t + A) 2 (volume.restrict (Ioo 0 T)) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  exact hQ.neg.add (memLp_const A)

/-- If `G` belongs to $L^2$ with respect to `volume.restrict (Ioo 0 T)`, then the map `fun t => Q
(G t) + A` belongs to $L^2$ with respect to `volume.restrict (Ioo 0 T)`. -/
private theorem memLp_map_add_const {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {G : ℝ → E} (hG : MemLp G 2 (volume.restrict (Ioo 0 T)))
    (Q : E →L[ℝ] F) (A : F) :
    MemLp (fun t => Q (G t) + A) 2 (volume.restrict (Ioo 0 T)) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  exact (Q.comp_memLp' hG).add (memLp_const A)

set_option maxHeartbeats 980000 in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
/-- The time-dependent collision form has the integrability of its background. -/
theorem memLp_forwardCollisionInTime {K : CollisionKernel 3} {s γ k T : ℝ} {m₀ : ℝ≥0}
    {hs : 0 ≤ s} {hγ : 0 ≤ γ} (Q : ForwardPolynomialCollision K s γ k m₀ hs hγ)
    {G : ℝ → W[s, γ, m₀, k]} (hG : MemLp G 2 (volume.restrict (Ioo 0 T))) :
    MemLp (fun t => Q.background (G t) + Q.maxwellian) 2 (volume.restrict (Ioo 0 T)) := by
  let X := W[s, γ, m₀, k]
  let Y := X →L[ℝ] V[m₀, k] →L[ℝ] ℝ
  let A : X →L[ℝ] Y := Q.background
  let B : Y := Q.maxwellian
  letI : NormedAddCommGroup Y := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ Y := ContinuousLinearMap.toNormedSpace
  have h := memLp_map_add_const hG A B
  refine MemLp.ae_eq ?_ h
  exact ae_of_all _ fun _ => rfl

/-- If `G` belongs to $L^2$ with respect to `volume.restrict (Ioo 0 T)`, then `fun t => 2 * A * ‖G
t‖ ^ 2` is integrable on `Ioo 0 T`. -/
private theorem integrable_forwardGardingCoeff {W : Type*} [NormedAddCommGroup W]
    {G : ℝ → W} {T A : ℝ} (hG : MemLp G 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun t => 2 * A * ‖G t‖ ^ 2) (Ioo 0 T) :=
  ((memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG).const_mul (2 * A)

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The coefficient from the physical collision diagonal is integrable on the finite horizon. -/
theorem integrable_forwardCollisionCoeff {s γ k T A : ℝ} {m₀ : ℝ≥0}
    {G : ℝ → W[s, γ, m₀, k]} (hG : MemLp G 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun t => 2 * A * ‖(G t).val‖ ^ 2) (Ioo 0 T) := by
  change IntegrableOn (fun t => 2 * A * ‖G t‖ ^ 2) (Ioo 0 T)
  exact integrable_forwardGardingCoeff hG

set_option maxHeartbeats 825000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The localized forward form satisfies the diagonal Gårding lower bound with an energy-norm
error. -/
theorem forward_gardingForm_diagonal {s γ k a β D M c T rate : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (hG : ForwardGardingBound hs hs₁ hγ hγ₁ R hk a β D M c)
    (hRate : rate ≤ 1) (Q : ℝ → W[s, γ, m₀, k] →L[ℝ] V[m₀, k] →L[ℝ] ℝ) (C : ℝ → ℝ) :
    let I := forwardTrialToDissipation m₀ k hs₁ hγ₁
    let L := forwardDissipationToEnergy m₀ k hs hγ
    let J := WeightedJet.inclusion (s := 0) (t := s) (m₀ := m₀) (k := k + γ / 2)
      (l := k + γ / 2) hs le_rfl
    let ν := volume.restrict (Ioo 0 T)
    (∀ᵐ t ∂ν, ∀ v : V[m₀, k],
      let u := I v
      Q t u v + a * (J u.val).energy + β * u.val.energy ≤ (D + C t) * ‖L u‖ ^ 2) →
    ∀ᵐ t ∂ν, ∀ v,
      c * ‖I v‖ ^ 2 - C t * ‖L (I v)‖ ^ 2 ≤
        (-Q t + forwardLocalizedForm hs hs₁ hγ hγ₁ R hk M rate) (I v) v := by
  intro I L J ν hDiag
  exact hDiag.mono fun t ht v => hG rate (C t) hRate (Q t) v (ht v)

/-- Assemble the framework problem from the skew and Gårding forms. -/
def assembleForwardData {V W H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (I : V →L[ℝ] W) (L : W →L[ℝ] H)
    (hi : Function.Injective (L.comp I)) (hd : DenseRange (L.comp I))
    (S : V →L[ℝ] H →L[ℝ] ℝ) (hS : ∀ v, S v (L (I v)) = 0)
    (A : ℝ → W →L[ℝ] V →L[ℝ] ℝ) (C : ℝ → ℝ)
    (hA : MemLp A 2 (volume.restrict (Ioo 0 T)))
    (hC : IntegrableOn C (Ioo 0 T)) (hC₀ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ C t)
    (hG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : V,
      c * ‖I v‖ ^ 2 - C t * ‖L (I v)‖ ^ 2 ≤ A t (I v) v) :
    LinearEvolutionData V W H :=
  { T := T
    T_pos := hT
    incVW := I
    incWH := L
    injective := hi
    denseRange := hd
    skewForm := S
    skewConst := 0
    skewConst_nonneg := le_rfl
    abs_skewForm_self_le := abs_apply_self_le_zero_of_skew (ι := L.comp I) hS
    gardingForm := A
    memLp_gardingForm := hA
    gardingConst := c
    gardingConst_pos := hc
    gardingCoeff := C
    integrableOn_gardingCoeff := hC
    gardingCoeff_nonneg := hC₀
    garding := hG }

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Linear evolution data on the forward trial, form, and pivot spaces. -/
abbrev ForwardEvolutionData (s γ k : ℝ) (m₀ : ℝ≥0) :=
  @LinearEvolutionData V[m₀, k] W[s, γ, m₀, k] E[m₀, k]
    (forwardTrialNorm m₀ k) (forwardTrialInner m₀ k) inferInstance
    (ProjectedSpace.instProjectedRealNorm s m₀ (k + γ / 2))
    (WeightedJet.realSubmoduleInnerProductSpace s m₀ (k + γ / 2)) inferInstance
    (forwardEnergySubmoduleNorm 0 m₀ k) (forwardEnergySubmoduleInner 0 m₀ k) inferInstance

/-- The abstract record has the inclusions, horizon and coefficients of the
specified forward equation. -/
def ForwardDataMatches {V W H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : LinearEvolutionData V W H) (T c : ℝ) (I : V →L[ℝ] W) (L : W →L[ℝ] H)
    (S : V →L[ℝ] H →L[ℝ] ℝ) (A : ℝ → W →L[ℝ] V →L[ℝ] ℝ) (C : ℝ → ℝ) : Prop :=
  P.T = T ∧ P.incVW = I ∧ P.incWH = L ∧ P.skewConst = 0 ∧ P.skewForm = S ∧
    P.gardingConst = c ∧ P.gardingCoeff = C ∧ P.gardingForm = A

/-- The prescribed inclusions and forms assemble into forward linear evolution data satisfying the
matching conditions. -/
private theorem exists_assembleForwardData {V W H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (I : V →L[ℝ] W) (L : W →L[ℝ] H)
    (hi : Function.Injective (L.comp I)) (hd : DenseRange (L.comp I))
    (S : V →L[ℝ] H →L[ℝ] ℝ) (hS : ∀ v, S v (L (I v)) = 0)
    (A : ℝ → W →L[ℝ] V →L[ℝ] ℝ) (C : ℝ → ℝ)
    (hA : MemLp A 2 (volume.restrict (Ioo 0 T)))
    (hC : IntegrableOn C (Ioo 0 T)) (hC₀ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ C t)
    (hG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : V,
      c * ‖I v‖ ^ 2 - C t * ‖L (I v)‖ ^ 2 ≤ A t (I v) v) :
    ∃ P : LinearEvolutionData V W H, ForwardDataMatches P T c I L S A C :=
  ⟨assembleForwardData hT hc I L hi hd S hS A C hA hC hC₀ hG,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The prescribed inclusions and forms assemble into forward linear evolution data satisfying the
matching conditions. -/
private theorem exists_forwardDataOfForms {s γ k : ℝ} {m₀ : ℝ≥0} {T c : ℝ}
    (hT : 0 < T) (hc : 0 < c)
    (I : V[m₀, k] →L[ℝ] W[s, γ, m₀, k])
    (L : W[s, γ, m₀, k] →L[ℝ] E[m₀, k])
    (hi : Function.Injective (L.comp I)) (hd : DenseRange (L.comp I))
    (S : V[m₀, k] →L[ℝ] E[m₀, k] →L[ℝ] ℝ)
    (hS : ∀ v, S v (L (I v)) = 0)
    (A : ℝ → W[s, γ, m₀, k] →L[ℝ] V[m₀, k] →L[ℝ] ℝ) (C : ℝ → ℝ)
    (hA : MemLp A 2 (volume.restrict (Ioo 0 T)))
    (hC : IntegrableOn C (Ioo 0 T)) (hC₀ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ C t)
    (hG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : V[m₀, k],
      c * ‖I v‖ ^ 2 - C t * ‖L (I v)‖ ^ 2 ≤ A t (I v) v) :
    ∃ P : ForwardEvolutionData s γ k m₀,
      @ForwardDataMatches V[m₀, k] W[s, γ, m₀, k] E[m₀, k]
        (forwardTrialNorm m₀ k) (forwardTrialInner m₀ k) inferInstance
        (ProjectedSpace.instProjectedRealNorm s m₀ (k + γ / 2))
        (WeightedJet.realSubmoduleInnerProductSpace s m₀ (k + γ / 2)) inferInstance
        (forwardEnergySubmoduleNorm 0 m₀ k) (forwardEnergySubmoduleInner 0 m₀ k) inferInstance
        P T c I L S A C := by
  let f := @exists_assembleForwardData V[m₀, k] W[s, γ, m₀, k] E[m₀, k]
    (forwardTrialNorm m₀ k) (forwardTrialInner m₀ k) inferInstance
    (ProjectedSpace.instProjectedRealNorm s m₀ (k + γ / 2))
    (WeightedJet.realSubmoduleInnerProductSpace s m₀ (k + γ / 2)) inferInstance
    (forwardEnergySubmoduleNorm 0 m₀ k) (forwardEnergySubmoduleInner 0 m₀ k) inferInstance
    T c hT hc
  let f₁ := f I
  let f₂ := f₁ L
  let f₃ := f₂ hi hd
  let f₄ := f₃ S
  let f₅ := f₄ hS
  let f₆ := f₅ A C
  let f₇ := f₆ hA
  let f₈ := f₇ hC hC₀
  let f₉ := f₈ hG
  exact f₉

set_option maxHeartbeats 960000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Assemble the concrete forward record from the Gårding form and its bounds,
keeping the inclusions and form projections available for the weak-equation proof. -/
theorem exists_forwardDataWithGardingForm {s γ k c T : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (hm : 1 ≤ 2 * (m₀ : ℝ)) (hT : 0 < T) (hc : 0 < c)
    (A : ℝ → W[s, γ, m₀, k] →L[ℝ] V[m₀, k] →L[ℝ] ℝ) (C : ℝ → ℝ)
    (hA : MemLp A 2 (volume.restrict (Ioo 0 T)))
    (hC : IntegrableOn C (Ioo 0 T)) (hC₀ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ C t)
    (hG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : V[m₀, k],
      let w := forwardTrialToDissipation m₀ k hs₁ hγ₁ v
      c * ‖w‖ ^ 2 - C t * ‖forwardDissipationToEnergy m₀ k hs hγ w‖ ^ 2 ≤ A t w v) :
    let I := forwardTrialToDissipation m₀ k hs₁ hγ₁
    let L := forwardDissipationToEnergy m₀ k hs hγ
    let S := forwardTransportForm (k := k) hm
    ∃ P : ForwardEvolutionData s γ k m₀,
      @ForwardDataMatches V[m₀, k] W[s, γ, m₀, k] E[m₀, k]
        (forwardTrialNorm m₀ k) (forwardTrialInner m₀ k) inferInstance
        (ProjectedSpace.instProjectedRealNorm s m₀ (k + γ / 2))
        (WeightedJet.realSubmoduleInnerProductSpace s m₀ (k + γ / 2)) inferInstance
        (forwardEnergySubmoduleNorm 0 m₀ k) (forwardEnergySubmoduleInner 0 m₀ k) inferInstance
        P T c I L S A C := by
  intro I L S
  have hI := forwardTrial_energy_inclusion m₀ k hs hs₁ hγ hγ₁
  have hS := @forwardTransportForm_diagonal s γ k m₀ hm hs hs₁ hγ hγ₁
  let f := @exists_forwardDataOfForms s γ k m₀ T c hT hc I L
  let f₁ := f hI.1 hI.2
  let f₂ := f₁ S hS
  let f₃ := f₂ A C hA hC hC₀
  exact f₃ hG

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The pointwise collision diagonal for an admissible background along a finite horizon. -/
def ForwardCollisionDiagonalInTime {s γ k a β D T : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (Q : ℝ → W[s, γ, m₀, k] →L[ℝ] V[m₀, k] →L[ℝ] ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : V[m₀, k],
    let u := forwardTrialToDissipation m₀ k hs₁ hγ₁ v
    let J := WeightedJet.inclusion (s := 0) (t := s) (m₀ := m₀) (k := k + γ / 2)
      (l := k + γ / 2) hs le_rfl
    Q t u v + a * (J u.val).energy + β * u.val.energy ≤
      (D + C t) * ‖forwardDissipationToEnergy m₀ k hs hγ u‖ ^ 2

set_option maxHeartbeats 775000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Apply the collision diagonal to a nonnegative small background on a finite horizon. -/
theorem ForwardCollisionDiagonalBound.in_time {K : CollisionKernel 3}
    {s γ k α β δ A D T : ℝ} {m₀ : ℝ≥0}
    {hs : 0 ≤ s} {hs₁ : s ≤ 1} {hγ : 0 ≤ γ} {hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ)}
    {Q : ForwardPolynomialCollision K s γ k m₀ hs hγ}
    (hQ : ForwardCollisionDiagonalBound hs hs₁ hγ hγ₁ Q α β δ A D)
    (G : ℝ → W[s, γ, m₀, k]) :
    let L := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    (∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (L (G t)).val.HasNonnegativeDensity ∧ ‖(L (G t)).val‖ ≤ δ) →
    @ForwardCollisionDiagonalInTime s γ k (α / 4) β D T m₀ hs hs₁ hγ hγ₁
      (fun t => Q.background (G t) + Q.maxwellian) (fun t => 2 * A * ‖(G t).val‖ ^ 2) := by
  intro L hG
  unfold ForwardCollisionDiagonalInTime
  filter_upwards [hG] with t ht
  intro v
  exact hQ (G t) v ht.1 ht.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Section 6 collision estimates give the forward diagonal on the trial space.
The smallness radius and the dissipation constants depend only on the kernel and weights. -/
theorem exists_framework_collision_diagonal {K : CollisionKernel 3}
    {s γ k a c C : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs : 0 < s) (hs₁ : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hm₀ : 4 * s < (m₀ : ℝ))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (hweight : (24 : ℝ) ≤ k - 2 * m₀ - (3 + γ) / 2)
    (hm : γ / 2 ≤ 3 * (m₀ : ℝ)) :
    ∃ δ α β A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < β ∧ 0 ≤ A ∧
      ∀ Q : ForwardPolynomialCollision K s γ k m₀ hs.le hγ.le,
        ∃ D, ForwardCollisionDiagonalBound hs.le hs₁.le hγ.le hm Q α β δ A D := by
  obtain ⟨δ, α, β, A, hδ, hα, hβ, hA, hαeq, hEnergy⟩ :=
    @exists_collision_energy_dissipation_bound K s γ k a c C m₀ B hK hfwd hk hkin
      hs hs₁ hγ hγ₁ ha hc hC hang hm₀ hw
  exact ⟨δ, α, β, A, hδ, hα, hβ, hA, fun Q =>
    @exists_forward_collision_diagonal K s γ k α β δ A B m₀
      hK hfwd hk hkin hs hs₁ hγ hγ₁ hw hweight hm hα hαeq hA hEnergy Q⟩

end KineticTheory.Boltzmann.AMSY
