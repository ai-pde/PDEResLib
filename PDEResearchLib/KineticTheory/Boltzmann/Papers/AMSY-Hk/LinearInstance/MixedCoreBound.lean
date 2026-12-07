import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.MixedPhysicalBounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.MixedForce
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.PhysicalCollision

/-! # The sharp mixed trial bound for the forward source -/

open MeasureTheory PDEResLib Set
open scoped NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped ProjectedSpace

/-- The real weighted jet space `WeightedJet.realSubmodule s m w`. -/
local notation "Y[" s "," m "," w "]" => WeightedJet.realSubmodule s m w
/-- The forward trial space `ForwardTrialSpace m k`. -/
local notation "V[" m "," k "]" => ForwardTrialSpace m k
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

set_option synthInstance.maxHeartbeats 150000

/-- Real phase jets whose top coefficients are Schwartz functions supported on finitely many
spatial modes. -/
private def phaseSchwartzCore {s k : ℝ} {m₀ : ℝ≥0} : Set Y[s, m₀, k] :=
  {u | ∃ A : Finset Modes, ∃ φ : Modes → S,
    HasSchwartzTopCoeffs u.val φ ∧ ∀ n ∉ A, φ n = 0}

/-- If `s ≤ 1`, then `phaseSchwartzCore (s := s) (k := k) (m₀ := m₀)` is dense. -/
private theorem dense_phaseSchwartzCore {s k : ℝ} {m₀ : ℝ≥0} (hs : s ≤ 1) :
    Dense (phaseSchwartzCore (s := s) (k := k) (m₀ := m₀)) := by
  have hm : (0 : ℝ) / 2 ≤ 3 * (m₀ : ℝ) := by linarith [m₀.coe_nonneg]
  have h := @dense_forward_dissipation_schwartz s 0 k m₀ hs hm
  have hk : k + (0 : ℝ) / 2 = k := by ring
  exact (congrArg (fun w => Dense (phaseSchwartzCore (s := s) (k := w) (m₀ := m₀))) hk).mp h

/-- If `u.SameTopCoeffs v`, then `u` equals `v`. -/
private theorem eq_of_sameTopCoeffs {s k : ℝ} {m₀ : ℝ≥0}
    {u v : WeightedJet s m₀ k} (h : u.SameTopCoeffs v) : u = v := by
  apply WeightedJet.component_none_injective s m₀ k
  exact phaseFourierCoeff_injective _ _ (funext fun n =>
    WeightedBesselPotentialSpace.toDistribution_injective (h n))

/-- Precomposition in the partner argument of the mixed trilinear pairing. -/
private def precompose_mixed_partner {E F G V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : E →L[ℝ] F →L[ℝ] V →L[ℝ] ℝ) (J : G →L[ℝ] F) :
    E →L[ℝ] G →L[ℝ] V →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ G F (V →L[ℝ] ℝ)).flip J).comp Q

set_option maxHeartbeats 800000 in
/-- Agreement of the mixed form with the physical adjoint moments on finite trial tests. -/
def MixedFormPhysicalIdentity (K : CollisionKernel 3) {s k d e : ℝ} {m₀ : ℝ≥0}
    (Q : Y[s, m₀, d] →L[ℝ] Y[s, m₀, e] →L[ℝ] V[m₀, k] →L[ℝ] ℝ)
    (L : Y[s, m₀, d] →L[ℝ] Y[0, m₀, k]) (J : Y[s, m₀, e] →L[ℝ] Y[s, m₀, d]) : Prop :=
  ∀ (f : Y[s, m₀, d]) (g : Y[s, m₀, e]) (v : V[m₀, k]) (D : Finset Modes) (ψ : Modes → S),
    HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).val ψ → (∀ n ∉ D, ψ n = 0) →
    Q f g v = (∑ n ∈ D, collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
      (L f).val.perturbation (L (J g)).val.perturbation).re

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
/-- Precomposing the mixed collision form yields a continuous real trilinear form satisfying the
physical pairing identity. -/
private theorem exists_precomposed_forward_form {K : CollisionKernel 3}
    {s γ k e : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hm₁ : 1 < (m₀ : ℝ)) (hms : 4 * s < (m₀ : ℝ)) (hw : 5 ≤ k - 2 * (m₀ : ℝ))
    (J : Y[s, m₀, e] →L[ℝ] Y[s, m₀, k + γ / 2]) :
    let d := k + γ / 2
    let L := forwardRealInclusion (m₀ := m₀) hs₀.le (show k ≤ d by dsimp [d]; linarith)
    ∃ Q : Y[s, m₀, d] →L[ℝ] Y[s, m₀, e] →L[ℝ] V[m₀, k] →L[ℝ] ℝ,
      MixedFormPhysicalIdentity K Q L J := by
  intro d L
  let makeCollision := @exists_forwardPolynomialCollision_eq_perturbation_moments K s γ k B m₀
    hK hfwd hk hs₀ hs hγ hγ₁ hkin hm₁ hms hw
  obtain ⟨P, hPhysical⟩ := makeCollision
  let W := Y[s, m₀, k + γ / 2]
  let G := Y[s, m₀, e]
  let V := V[m₀, k]
  let P₀ : W →L[ℝ] W →L[ℝ] V →L[ℝ] ℝ := P.background
  let A₀ : G →L[ℝ] W := J
  let Q : W →L[ℝ] G →L[ℝ] V →L[ℝ] ℝ := precompose_mixed_partner P₀ A₀
  refine ⟨Q, ?_⟩
  intro f g v D ψ hψ hD
  exact hPhysical f (J g) v D ψ hψ hD

set_option maxHeartbeats 880000 in
set_option backward.isDefEq.respectTransparency false in
/-- The mixed norm estimate on the phase Schwartz core gives the forward mixed core bound. -/
private theorem mixed_core_of_phase_schwartz {s d e k l C : ℝ} {m₀ : ℝ≥0}
    (hs : s ≤ 1) (Q : Y[s, m₀, d] →L[ℝ] Y[s, m₀, e] →L[ℝ] V[m₀, k] →L[ℝ] ℝ)
    (I : V[m₀, k] →L[ℝ] Y[s, m₀, d]) (T : Set V[m₀, k])
    (L : Y[s, m₀, d] →L[ℝ] Y[0, m₀, k]) (R : Y[s, m₀, e] →L[ℝ] Y[0, m₀, l])
    (h : ∀ f ∈ phaseSchwartzCore, ∀ g ∈ phaseSchwartzCore, ∀ v ∈ T,
      |Q f g v| ≤ C * (‖L f‖ * ‖g‖ + ‖f‖ * ‖R g‖) * ‖I v‖) :
    ForwardMixedCoreBound Q I T L R C := by
  let phase₀ := @phaseSchwartzCore s d m₀
  let phase₁ := @phaseSchwartzCore s e m₀
  have hd₀ : Dense phase₀ := @dense_phaseSchwartzCore s d m₀ hs
  have hd₁ : Dense phase₁ := @dense_phaseSchwartzCore s e m₀ hs
  let extend := @ForwardMixedCoreBound.of_dense_inputs
    Y[s, m₀, d] Y[s, m₀, e] V[m₀, k] Y[s, m₀, d] Y[0, m₀, k] Y[0, m₀, l]
    (forwardTrialNorm m₀ k) (forwardTrialScalar m₀ k)
    (ProjectedSpace.instProjectedRealNorm s m₀ d) (ProjectedSpace.instProjectedRealScalar s m₀ d)
    (ProjectedSpace.instProjectedRealNorm s m₀ d) (ProjectedSpace.instProjectedRealScalar s m₀ d)
    (ProjectedSpace.instProjectedRealNorm s m₀ e) (ProjectedSpace.instProjectedRealScalar s m₀ e)
    (ProjectedSpace.instProjectedRealNorm 0 m₀ k) (ProjectedSpace.instProjectedRealScalar 0 m₀ k)
    (ProjectedSpace.instProjectedRealNorm 0 m₀ l) (ProjectedSpace.instProjectedRealScalar 0 m₀ l)
  let extendForms := @extend Q I T L R C phase₀ phase₁
  let extendCore := extendForms hd₀ hd₁
  exact extendCore h

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two successive inclusions into the common phase space have the same underlying field. -/
private theorem same_phase_after_inclusions {s k d e l : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hkd : k ≤ d) (hde : d ≤ e) (hkl : k ≤ l) (hle : l ≤ e)
    (g : Y[s, m₀, e]) :
    let J := forwardRealInclusion (m₀ := m₀) le_rfl hde
    let L := forwardRealInclusion (m₀ := m₀) hs hkd
    let R := forwardRealInclusion (m₀ := m₀) hs hle
    let U := forwardRealInclusion (m₀ := m₀) le_rfl hkl
    (L (J g)).val = (U (R g)).val := by
  intro J L R U
  have hJ : (J g).val.SameTopCoeffs g.val := fun n =>
    g.val.toDistribution_coeff_inclusion le_rfl hde none n
  have hL : (L (J g)).val.SameTopCoeffs (J g).val := fun n =>
    (J g).val.toDistribution_coeff_inclusion hs hkd none n
  have hR : (R g).val.SameTopCoeffs g.val := fun n =>
    g.val.toDistribution_coeff_inclusion hs hle none n
  have hU : (U (R g)).val.SameTopCoeffs (R g).val := fun n =>
    (R g).val.toDistribution_coeff_inclusion le_rfl hkl none n
  exact eq_of_sameTopCoeffs fun n => ((hL n).trans (hJ n)).trans ((hU n).trans (hR n)).symm

set_option maxHeartbeats 650000 in
/-- Assume `p = q`, `value` equals `(∑ n ∈ D, collisionMoment K n (weightedAdjointModeTest m₀ k n
(ζ n)) f.perturbation p.perturbation).re`, and `|∑ n` belongs to `D, (collisionMoment K n
(weightedAdjointModeTest m₀ k n (ζ n)) f.perturbation q.perturbation).re| ≤ bound`. Then the
absolute value of `value` is bounded above by `bound`. -/
private theorem abs_le_of_collision_moment {K : CollisionKernel 3}
    {k : ℝ} {m₀ : ℝ≥0} (f p q : WeightedJet 0 m₀ k) (D : Finset Modes)
    (ζ : Modes → S) (value bound : ℝ) (hpq : p = q)
    (hValue : value = (∑ n ∈ D, collisionMoment K n (weightedAdjointModeTest m₀ k n (ζ n))
      f.perturbation p.perturbation).re)
    (hBound : |∑ n ∈ D, (collisionMoment K n (weightedAdjointModeTest m₀ k n (ζ n))
      f.perturbation q.perturbation).re| ≤ bound) : |value| ≤ bound := by
  subst p
  rw [hValue, Complex.re_sum]
  exact hBound

set_option maxHeartbeats 970000 in
set_option backward.isDefEq.respectTransparency false in
/-- A uniform mixed estimate on finite Schwartz data yields the forward mixed core bound. -/
private theorem mixed_core_from_finite_bound {K : CollisionKernel 3}
    {s γ k C : ℝ} {m₀ : ℝ≥0} (hs₀ : 0 < s) (hs : s ≤ 1) (hγ : 0 < γ)
    (hγ₀ : γ / 2 ≤ 3 * (m₀ : ℝ)) :
    let d := k + γ / 2
    let e := d + 2 * s + 2 * m₀
    let l := k + 2 * (m₀ : ℝ)
    let J := forwardRealInclusion (s := s) (t := s) (m₀ := m₀) le_rfl
      (show d ≤ e by dsimp [e]; linarith [m₀.coe_nonneg])
    let L := forwardRealInclusion (m₀ := m₀) hs₀.le (show k ≤ d by dsimp [d]; linarith)
    let R := forwardRealInclusion (m₀ := m₀) hs₀.le
      (show l ≤ e by dsimp [e, d, l]; linarith)
    let U := forwardRealInclusion (s := 0) (t := 0) (m₀ := m₀) le_rfl
      (show k ≤ l by dsimp [l]; linarith [m₀.coe_nonneg])
    let I := forwardTrialToDissipation m₀ k hs hγ₀
    let T : Set V[m₀, k] := {v | ∃ A : Finset Modes, ∃ ψ : Modes → S,
      HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).val ψ ∧
      ∀ n ∉ A, ψ n = 0}
    ∀ (Q : Y[s, m₀, d] →L[ℝ] Y[s, m₀, e] →L[ℝ] V[m₀, k] →L[ℝ] ℝ),
      MixedFormPhysicalIdentity K Q L J →
      (∀ (F H : Y[s, m₀, d]) (G : Y[s, m₀, e])
        (A₁ A₂ A₃ : Finset Modes) (φ ψ ζ : Modes → S),
        HasSchwartzTopCoeffs F.val φ → HasSchwartzTopCoeffs G.val ψ →
        HasSchwartzTopCoeffs H.val ζ →
        (∀ n ∉ A₁, φ n = 0) → (∀ n ∉ A₂, ψ n = 0) → (∀ n ∉ A₃, ζ n = 0) →
        |∑ n ∈ A₃, (collisionMoment K n (weightedAdjointModeTest m₀ k n (ζ n))
          (L F).val.perturbation (U (R G)).val.perturbation).re| ≤
          C * ((‖(L F).val‖ * ‖G.val‖ + ‖F.val‖ * ‖(R G).val‖) * ‖H.val‖)) →
      ForwardMixedCoreBound Q I T L R C := by
  intro d e l J L R U I T Q hQ hFinite
  let extend := @mixed_core_of_phase_schwartz s d e k l C m₀ hs
  let extendForms := extend Q I T L R
  refine extendForms ?_
  intro f hf g hg v hv
  obtain ⟨A, φ, hφ, hA⟩ := hf
  obtain ⟨B, ψ, hψ, hB⟩ := hg
  obtain ⟨D, ζ, hζ, hD⟩ := hv
  have hI : HasSchwartzTopCoeffs (I v).val ζ :=
    hasSchwartzTopCoeffs_inclusion hs (by linarith) hζ
  let path := @same_phase_after_inclusions s k d e l m₀ hs₀.le
    (by dsimp [d]; linarith) (by dsimp [e]; linarith [m₀.coe_nonneg])
    (by dsimp [l]; linarith [m₀.coe_nonneg]) (by dsimp [d, e, l]; linarith)
  have hLower : (L (J g)).val = (U (R g)).val := path g
  let formValue := hQ f g v D ζ hζ hD
  let finiteInputs := hFinite f (I v) g
  let finiteModes := finiteInputs A B D φ ψ ζ
  let bound := finiteModes hφ hψ hI hA hB hD
  have hBound := bound.trans_eq (mul_assoc C _ _).symm
  let compare := @abs_le_of_collision_moment K k m₀ (L f).val (L (J g)).val (U (R g)).val
    D ζ (Q f g v) (C * (‖L f‖ * ‖g‖ + ‖f‖ * ‖R g‖) * ‖I v‖)
  let identified := compare hLower formValue
  exact identified hBound


set_option maxHeartbeats 980000 in
set_option backward.isDefEq.respectTransparency false in
/-- The finite-mode physical bound controls the mixed form on the whole sharp
trial core, by density in the two collision inputs. -/
theorem exists_forward_mixedCoreBound {K : CollisionKernel 3} {s γ k : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hm₁ : 1 < (m₀ : ℝ)) (hms : 4 * s < (m₀ : ℝ))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ)) :
    let d := k + γ / 2
    let e := d + 2 * s + 2 * m₀
    let l := k + 2 * (m₀ : ℝ)
    let J := forwardRealInclusion (s := s) (t := s) (m₀ := m₀) le_rfl
      (show d ≤ e by dsimp [e]; linarith [m₀.coe_nonneg])
    let L := forwardRealInclusion (m₀ := m₀) hs₀.le (show k ≤ d by dsimp [d]; linarith)
    let R := forwardRealInclusion (m₀ := m₀) hs₀.le
      (show l ≤ e by dsimp [e, d, l]; linarith)
    let I := forwardTrialToDissipation m₀ k hs.le
      (show γ / 2 ≤ 3 * (m₀ : ℝ) by linarith)
    let T : Set V[m₀, k] := {v | ∃ A : Finset Modes, ∃ ψ : Modes → S,
      HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).val ψ ∧
      ∀ n ∉ A, ψ n = 0}
    ∃ (Q : Y[s, m₀, d] →L[ℝ] Y[s, m₀, e] →L[ℝ] V[m₀, k] →L[ℝ] ℝ) (C : ℝ),
      0 ≤ C ∧ ForwardMixedCoreBound Q I T L R C ∧
      MixedFormPhysicalIdentity K Q L J := by
  intro d e l J L R I T
  have hw₅ : 5 ≤ k - 2 * (m₀ : ℝ) := by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  let collision := @exists_precomposed_forward_form K s γ k e B m₀
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hm₁ hms hw₅
  let form := collision J
  obtain ⟨Q, hQ⟩ := form
  let finiteBound := @exists_finite_mixed_physical_bound K s γ k B m₀
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  obtain ⟨C, hC, hFinite⟩ := finiteBound
  refine ⟨Q, C, hC, ?_, hQ⟩
  let core := @mixed_core_from_finite_bound K s γ k C m₀ hs₀ hs.le hγ (by linarith)
  let coreForm := core Q hQ
  exact coreForm hFinite

end KineticTheory.Boltzmann.AMSY
