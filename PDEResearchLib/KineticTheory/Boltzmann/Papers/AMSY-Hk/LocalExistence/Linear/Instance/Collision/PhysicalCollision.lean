import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.GraphCore
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.Collision.SpatialCollisionModes
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.Collision.CollisionPairing
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.CollisionEnergyBound

/-! # The physical forward collision form by density -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "W[" s "," γ "," m "," k "]" => RealPhaseSobolev s m (k + γ / 2)
local notation "S" => 𝓢(Vel 3, ℂ)
/-- Integer frequency vectors for spatial Fourier modes on the three-torus. -/
private abbrev Modes := Fin 3 → ℤ

/-- `fun x : X × Y => Q x.1 x.2 v` is continuous. -/
private theorem continuous_forward_form_at {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (Q : X →L[ℝ] Y →L[ℝ] Z →L[ℝ] ℝ) (v : Z) :
    Continuous fun x : X × Y => Q x.1 x.2 v :=
  ((Q.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_const

/-- If `Q (g + M) u v = (∑ n ∈ D, A n).re` and `Q u M v = (∑ n ∈ D, B n).re`, then `Q g u v + (Q M
u v + Q u M v)` expands as the sum `∑ n ∈ D, (A n + B n).re`. -/
private theorem forward_form_maxwellian_sum {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Q : X →L[ℝ] X →L[ℝ] Z →L[ℝ] ℝ) (g u M : X) (v : Z)
    (D : Finset Modes) (A B : Modes → ℂ)
    (h₁ : Q (g + M) u v = (∑ n ∈ D, A n).re)
    (h₂ : Q u M v = (∑ n ∈ D, B n).re) :
    Q g u v + (Q M u v + Q u M v) = ∑ n ∈ D, (A n + B n).re := by
  rw [← add_assoc, ← show Q (g + M) u v = Q g u v + Q M u v by simp only [map_add, add_apply],
    h₁, h₂, ← Complex.add_re, ← Finset.sum_add_distrib, Complex.re_sum]

/-- Extend the fixed physical energy test from the smooth core of both collision inputs. -/
theorem forwardCollision_eq_moments_of_dense_core {K : CollisionKernel 3}
    {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (hm : γ / 2 ≤ 3 * (m₀ : ℝ))
    (Q : W[s, γ, m₀, k] →L[ℝ] W[s, γ, m₀, k] →L[ℝ] ForwardTrialSpace m₀ k →L[ℝ] ℝ)
    (v : ForwardTrialSpace m₀ k) (D : Finset Modes) (ψ : Modes → S) :
    let I := forwardRealInclusion (m₀ := m₀) hs₀ (show k ≤ k + γ / 2 by linarith)
    let R (g u : W[s, γ, m₀, k]) := (∑ n ∈ D,
      collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
        (I g).toComplex.perturbation (I u).toComplex.perturbation).re
    (∀ (g u : W[s, γ, m₀, k]) (A C : Finset Modes) (F G : Modes → S),
      HasSchwartzTopCoeffs g.toComplex F → (∀ n ∉ A, F n = 0) →
      HasSchwartzTopCoeffs u.toComplex G → (∀ n ∉ C, G n = 0) → Q g u v = R g u) →
    ∀ (g u : W[s, γ, m₀, k]), Q g u v = R g u := by
  intro I R hcore g u
  let X := W[s, γ, m₀, k]
  let P (f : X) := (I f).toComplex.derivative none
  have hP : Continuous P :=
    (PhaseSobolev.derivative none).continuous.comp (continuous_subtype_val.comp I.continuous)
  have hR (n : Modes) : Continuous fun x : X × X =>
      collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
        (I x.1).toComplex.perturbation (I x.2).toComplex.perturbation := by
    obtain ⟨C, hC⟩ := exists_continuous_frozen_collisionMoment hK hk hs hγ hγ₁ hkin hw
      n (weightedAdjointModeTest m₀ k n (ψ n))
    have hleft := (C.continuous.comp hP).comp (continuous_fst : Continuous (Prod.fst : X × X → X))
    have hright := hP.comp (continuous_snd : Continuous (Prod.snd : X × X → X))
    exact (hleft.clm_apply hright).congr fun x => (hC (P x.1) (P x.2)).2
  have hRc : Continuous fun x : X × X => R x.1 x.2 :=
    Complex.continuous_re.comp (continuous_finsetSum D fun n _ => hR n)
  have hQc : Continuous fun x : X × X => Q x.1 x.2 v :=
    @continuous_forward_form_at X X (ForwardTrialSpace m₀ k) _ _ _ _ _ _ Q v
  let U : Set X := {u | ∃ A : Finset Modes, ∃ F : Modes → S,
    HasSchwartzTopCoeffs u.toComplex F ∧ ∀ n ∉ A, F n = 0}
  have hU : Dense U := @dense_forward_dissipation_schwartz s γ k m₀ hs.le hm
  refine closure_minimal (s := U ×ˢ U) ?_ (isClosed_eq hQc hRc) ((hU.prod hU) (g, u))
  rintro ⟨a, b⟩ ⟨⟨A, F, hF, hF₀⟩, ⟨C, G, hG, hG₀⟩⟩
  exact hcore a b A C F G hF hF₀ hG hG₀

/-- The physical form with the Maxwellian added to the background is the frozen collision
moment, and with the Maxwellian as partner it is the Maxwellian source moment. -/
theorem forwardCollision_frozen_source_moments {K : CollisionKernel 3}
    {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    (Q : W[s, γ, m₀, k] →L[ℝ] W[s, γ, m₀, k] →L[ℝ] ForwardTrialSpace m₀ k →L[ℝ] ℝ)
    (hQ : let I := forwardRealInclusion (m₀ := m₀) hs₀ (show k ≤ k + γ / 2 by linarith)
      ∀ (g u : W[s, γ, m₀, k]) (v : ForwardTrialSpace m₀ k) (D : Finset Modes) (ψ : Modes → S),
        HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ → (∀ n ∉ D, ψ n = 0) →
        Q g u v = (∑ n ∈ D, collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
          (I g).toComplex.perturbation (I u).toComplex.perturbation).re)
    (g u : W[s, γ, m₀, k]) (v : ForwardTrialSpace m₀ k) (D : Finset Modes) (ψ : Modes → S)
    (hψ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ)
    (hD : ∀ n ∉ D, ψ n = 0) :
    let M : W[s, γ, m₀, k] :=
      RealPhaseSobolev.ofReal (maxwellianState s m₀ (k + γ / 2)) (maxwellianState_isReal _ _ _)
    let I := forwardRealInclusion (m₀ := m₀) hs₀ (show k ≤ k + γ / 2 by linarith)
    let f := (I u).toComplex
    let F := (I g).toComplex
    Q (g + M) u v = (∑ n ∈ D, collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
        F.density f.perturbation).re ∧
      Q u M v = (∑ n ∈ D, collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
        f.perturbation (fun _ => stdMaxwellian 3)).re := by
  intro M I f F
  let T n := weightedAdjointModeTest m₀ k n (ψ n)
  have hM : (I M).toComplex = maxwellianState 0 m₀ k :=
    inclusion_maxwellianState hs₀ (by linarith)
  have hGM : (I (g + M)).toComplex.perturbation = adjointDensity F := by
    have h : (I (g + M)).toComplex = F + maxwellianState 0 m₀ k := by
      rw [map_add]
      change F + (I M).toComplex = _
      rw [hM]
    rw [h]
    unfold PhaseSobolev.perturbation adjointDensity
    rw [map_add, maxwellianState_derivative_none]
    rfl
  have hμ : (I M).toComplex.perturbation =
      (fun x z => (velocityRepresentative (maxwellianPhase (derivativeWeight m₀ k none) x) z).re) :=
    by
      rw [hM]
      unfold PhaseSobolev.perturbation
      rw [maxwellianState_derivative_none]
      rfl
  have h₁ : Q (g + M) u v = (∑ n ∈ D, collisionMoment K n (T n) F.density f.perturbation).re := by
    refine (hQ (g + M) u v D ψ hψ hD).trans (congrArg Complex.re ?_)
    apply Finset.sum_congr rfl
    intro n _
    change collisionMoment K n (T n) (I (g + M)).toComplex.perturbation f.perturbation = _
    rw [hGM]
    exact adjointCollisionMoment_eq_of_density hK hk hkin hs hγ hγ₁ hw F f n (T n)
  have h₂ : Q u M v = (∑ n ∈ D,
      collisionMoment K n (T n) f.perturbation (fun _ => stdMaxwellian 3)).re := by
    refine (hQ u M v D ψ hψ hD).trans (congrArg Complex.re ?_)
    apply Finset.sum_congr rfl
    intro n _
    change collisionMoment K n (T n) f.perturbation (I M).toComplex.perturbation = _
    rw [hμ]
    exact collisionMoment_eq_Maxwellian_of_phase hK hk hs hγ hγ₁ hkin hw (f.derivative none) n (T n)
  exact ⟨h₁, h₂⟩

/-- Add the two linear Maxwellian terms to the physical collision moment identity. -/
theorem forwardSpatialCollisionAgreement_of_perturbation_moments {K : CollisionKernel 3}
    {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    (Q : W[s, γ, m₀, k] →L[ℝ] W[s, γ, m₀, k] →L[ℝ] ForwardTrialSpace m₀ k →L[ℝ] ℝ)
    (hQ : let I := forwardRealInclusion (m₀ := m₀) hs₀ (show k ≤ k + γ / 2 by linarith)
      ∀ (g u : W[s, γ, m₀, k]) (v : ForwardTrialSpace m₀ k) (D : Finset Modes) (ψ : Modes → S),
        HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ → (∀ n ∉ D, ψ n = 0) →
        Q g u v = (∑ n ∈ D, collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
          (I g).toComplex.perturbation (I u).toComplex.perturbation).re) :
    ForwardSpatialCollisionAgreement K hs₀ hγ Q := by
  unfold ForwardSpatialCollisionAgreement
  intro M g u v D ψ hψ hD I f F
  have h := forwardCollision_frozen_source_moments hK hk hs₀ hs hγ hγ₁ hkin hw Q hQ
    g u v D ψ hψ hD
  dsimp only at h
  exact @forward_form_maxwellian_sum W[s, γ, m₀, k] (ForwardTrialSpace m₀ k)
    _ _ _ _ Q g u M v D
    (fun n => collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n)) F.density f.perturbation)
    (fun n => collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n)) f.perturbation
      (fun _ => stdMaxwellian 3)) h.1 h.2

/-- Proposition 2.2 gives the forward collision form with a separate identity for the
perturbation pairing. -/
theorem exists_forwardPolynomialCollision_eq_perturbation_moments {K : CollisionKernel 3}
    {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hm₁ : 1 < (m₀ : ℝ)) (hms : 4 * s < (m₀ : ℝ)) (hw : 5 ≤ k - 2 * (m₀ : ℝ)) :
    let I := forwardRealInclusion (m₀ := m₀) hs₀.le (show k ≤ k + γ / 2 by linarith)
    ∃ Q : ForwardPolynomialCollision K s γ k m₀ hs₀.le hγ.le,
      ∀ (g u : W[s, γ, m₀, k]) (v : ForwardTrialSpace m₀ k) (D : Finset Modes) (ψ : Modes → S),
        HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ → (∀ n ∉ D, ψ n = 0) →
        Q.background g u v = (∑ n ∈ D, collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
          (I g).toComplex.perturbation (I u).toComplex.perturbation).re := by
  intro I
  let Rd (s w : ℝ) := WeightedBesselPotentialSpace.realSubmodule (Vel 3) s w
  let d (j : ℝ) := γ / 2 + 2 * s + max (k - j * (m₀ : ℝ) - 3 * m₀ + γ / 2) 0
  let F (w b z p : ℝ) : Prop :=
    ∃ Q : Rd 0 b →L[ℝ] Rd s z →L[ℝ] Rd 1 p →L[ℝ] ℂ, ∀ g u φ : 𝓢(Vel 3, ℝ),
      Q (WeightedBesselPotentialSpace.ofRealSchwartzₗ 0 b g)
        (WeightedBesselPotentialSpace.ofRealSchwartzₗ s z u)
        (WeightedBesselPotentialSpace.ofRealSchwartzₗ 1 p φ) =
      weakCollision K g u (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w))
        (φ.postcompCLM Complex.ofRealCLM))
  have hForms (j : ℝ) (hj : j = 0 ∨ j = 2) :
      d j ≤ k + γ / 2 - 2 * (m₀ : ℝ) ∧
      F (k - j * (m₀ : ℝ)) (k + γ / 2 - j * (m₀ : ℝ)) (d j)
        (k - j * (m₀ : ℝ) + 3 * m₀) :=
    exists_forward_velocity_energy_forms hK hfwd hs₀ hs hγ hγ₁ hm₁ hms hw hkin j hj
  have h₀ := (hForms 0 (Or.inl rfl)).2
  have h₂ := (hForms 2 (Or.inr rfl)).2
  have b₀ : k + γ / 2 - 0 * (m₀ : ℝ) = derivativeWeight m₀ (k + γ / 2) none := by
    simp [derivativeWeight, SpatialDerivative.order]
  have e₀ : k - 0 * (m₀ : ℝ) + 3 * m₀ = derivativeWeight m₀ (k + 3 * m₀) none := by
    simp [derivativeWeight, SpatialDerivative.order]
  have w₀ : k - 0 * (m₀ : ℝ) = k := by ring
  have e₂ : k - 2 * (m₀ : ℝ) + 3 * m₀ = k + 3 * m₀ - m₀ * 2 := by ring
  have h₀' : F k (derivativeWeight m₀ (k + γ / 2) none) (d 0)
      (derivativeWeight m₀ (k + 3 * m₀) none) := by
    let b := k + γ / 2 - 0 * (m₀ : ℝ)
    let p := k - 0 * (m₀ : ℝ) + 3 * m₀
    have h₀w := (congrArg (fun w => F w b (d 0) p) w₀).mp h₀
    have h₀b := (congrArg (fun b' => F k b' (d 0) p) b₀).mp h₀w
    exact (congrArg (F k (derivativeWeight m₀ (k + γ / 2) none) (d 0)) e₀).mp h₀b
  have h₂' : F (k - 2 * (m₀ : ℝ)) (k + γ / 2 - 2 * (m₀ : ℝ)) (d 2)
      (k + 3 * m₀ - m₀ * 2) :=
    (congrArg (F (k - 2 * (m₀ : ℝ)) (k + γ / 2 - 2 * (m₀ : ℝ)) (d 2)) e₂).mp h₂
  obtain ⟨Q₀, hQ₀⟩ := h₀'
  obtain ⟨Q₂, hQ₂⟩ := h₂'
  have hd₀ := (hForms 0 (Or.inl rfl)).1
  have hd₂ := (hForms 2 (Or.inr rfl)).1
  let Q := forwardSpatialCollision (k := k) hs₀.le hd₀ hd₂ Q₀ Q₂
  have hsmall : 9 / 2 < k - 2 * (m₀ : ℝ) := by linarith
  have htop := hsmall.trans_le (commonWeight_le m₀ k none)
  have hm : γ / 2 ≤ 3 * (m₀ : ℝ) := by linarith
  have hagree := forwardSpatialCollisionAgreement_of_perturbation_moments
    hK hk hs₀.le hs hγ.le hγ₁ hkin htop Q
  have hPhysical : ∀ (g u : W[s, γ, m₀, k]) (v : ForwardTrialSpace m₀ k)
      (D : Finset Modes) (ψ : Modes → S),
      HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ → (∀ n ∉ D, ψ n = 0) →
      Q g u v = (∑ n ∈ D, collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
        (I g).toComplex.perturbation (I u).toComplex.perturbation).re := by
    intro g u v D ψ hψ hD
    refine forwardCollision_eq_moments_of_dense_core hK hk hs₀.le hs hγ.le hγ₁ hkin htop hm
      Q v D ψ ?_ g u
    intro a b A C F G hF hF₀ hG hG₀
    exact forwardSpatialCollision_finite_eq_moments hK hfwd hk hs₀ hs hγ hγ₁ hkin
      (by linarith) hsmall hd₀ hd₂ Q₀ Q₂ hQ₀ hQ₂ a b v A C D F G ψ hF hF₀ hG hG₀ hψ hD
  exact ⟨(hagree hPhysical).toForwardPolynomialCollision, hPhysical⟩

/-- Proposition 2.2 supplies the physical collision part of the forward evolution form. -/
theorem exists_forwardPolynomialCollision {K : CollisionKernel 3}
    {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hm₁ : 1 < (m₀ : ℝ)) (hms : 4 * s < (m₀ : ℝ)) (hw : 5 ≤ k - 2 * (m₀ : ℝ)) :
    Nonempty (ForwardPolynomialCollision K s γ k m₀ hs₀.le hγ.le) := by
  obtain ⟨Q, _⟩ := exists_forwardPolynomialCollision_eq_perturbation_moments
    hK hfwd hk hs₀ hs hγ hγ₁ hkin hm₁ hms hw
  exact ⟨Q⟩

end KineticTheory.Boltzmann.AMSY
