import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.CoerciveFormSpace
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.FrameworkInstance
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.Collision.PhysicalCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.MixedForce
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.ForwardPhysicalTests
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.SeparatedTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.FrozenWeakEquation
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.CollisionEnergyBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.GraphCore
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.ForwardSolution

/-! # The frozen linear problem of Lemma 7.1 on the framework spaces

The trial, dissipation and energy spaces are those of `LinearInstance/`. The dissipation space
carries the norm `α ‖u‖²_{L²_{k+γ/2}} + β ‖u‖²_{(1.9)}` of the collision dissipation, so the
Gårding constant is one and the Maxwellian source is measured in the same norm. -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap InnerProductSpace RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "W[" s "," γ "," m "," k "]" => RealPhaseSobolev s m (k + γ / 2)
local notation "V[" m "," k "]" => ForwardTrialSpace m k
local notation "Modes" => (Fin 3 → ℤ)
local notation "S" => 𝓢(Vel 3, ℂ)

/-- The order-zero energy at the dissipation weight, as a real map into the energy pivot. -/
def frozenLowEnergy (s γ k : ℝ) (m₀ : ℝ≥0) (hs : 0 ≤ s) :
    W[s, γ, m₀, k] →L[ℝ] ForwardEnergySpace 0 m₀ (k + γ / 2) :=
  (realForwardEnergyEquiv 0 m₀ (k + γ / 2)).toContinuousLinearMap.comp
    (forwardRealInclusion hs le_rfl)

/-- The energy of the dissipation space, as a real map into its energy pivot. -/
def frozenHighEnergy (s γ k : ℝ) (m₀ : ℝ≥0) :
    W[s, γ, m₀, k] →L[ℝ] ForwardEnergySpace s m₀ (k + γ / 2) :=
  (realForwardEnergyEquiv s m₀ (k + γ / 2)).toContinuousLinearMap

/-- The squared norm of the low energy map is the order-zero energy at the dissipation weight. -/
theorem norm_sq_frozenLowEnergy {s γ k : ℝ} {m₀ : ℝ≥0} (hs : 0 ≤ s) (u : W[s, γ, m₀, k]) :
    ‖frozenLowEnergy s γ k m₀ hs u‖ ^ 2 =
      (PhaseSobolev.inclusion (s := 0) (t := s) (k := k + γ / 2) (l := k + γ / 2) hs le_rfl
        u.toComplex).energy :=
  norm_sq_realForwardEnergyEquiv _

/-- The squared norm of the high energy map is the energy of the dissipation space. -/
theorem norm_sq_frozenHighEnergy {s γ k : ℝ} {m₀ : ℝ≥0} (u : W[s, γ, m₀, k]) :
    ‖frozenHighEnergy s γ k m₀ u‖ ^ 2 = u.toComplex.energy :=
  norm_sq_realForwardEnergyEquiv _

/-- The dissipation norm controls the full norm of the dissipation space. -/
theorem frozen_norm_sq_le_energy (s γ k : ℝ) (m₀ : ℝ≥0) :
    ∃ N : ℝ, 0 < N ∧ ∀ x : W[s, γ, m₀, k], ‖x‖ ^ 2 ≤ N * ‖frozenHighEnergy s γ k m₀ x‖ ^ 2 := by
  obtain ⟨N, hN, hE⟩ := exists_norm_sq_le_energy (s := s) (m₀ := m₀) (k := k + γ / 2)
  refine ⟨N, zero_lt_one.trans_le hN, fun x => ?_⟩
  rw [norm_sq_frozenHighEnergy, ← RealPhaseSobolev.norm_toComplex]
  exact (hE x.toComplex).2

private theorem scaled_coercive {N β x e : ℝ} (hN : 0 < N) (hβ : 0 < β) (h : x ≤ N * e) :
    β / N * x ≤ β * e := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hN]
  nlinarith only [h, hβ]

/-- The collision dissipation `α ‖u‖²_{L²_{k+γ/2}} + β ‖u‖²_{(1.9)}` as a coercive form. -/
def frozenDissipationForm (s γ k α β : ℝ) (m₀ : ℝ≥0) (hs : 0 ≤ s) (hα : 0 ≤ α)
    (hβ : 0 < β) : CoerciveForm W[s, γ, m₀, k] :=
  let h := frozen_norm_sq_le_energy s γ k m₀
  CoerciveForm.ofTwo (frozenLowEnergy s γ k m₀ hs) (frozenHighEnergy s γ k m₀) α β
    (β / h.choose) hα (div_pos hβ h.choose_spec.1) fun x =>
      scaled_coercive h.choose_spec.1 hβ (h.choose_spec.2 x)

/-- The squared renormed dissipation norm is `α ‖u‖²_{L²_{k+γ/2}} + β ‖u‖²_{(1.9)}`. -/
theorem norm_sq_frozenDissipation {s γ k α β : ℝ} {m₀ : ℝ≥0} (hs : 0 ≤ s) (hα : 0 ≤ α)
    (hβ : 0 < β) (u : W[s, γ, m₀, k]) :
    ‖(frozenDissipationForm s γ k α β m₀ hs hα hβ).toSpace u‖ ^ 2 =
      α * (PhaseSobolev.inclusion (s := 0) (t := s) (k := k + γ / 2) (l := k + γ / 2) hs le_rfl
        u.toComplex).energy + β * u.toComplex.energy := by
  have hf : (frozenDissipationForm s γ k α β m₀ hs hα hβ).form =
      α • pulledInner (frozenLowEnergy s γ k m₀ hs) + β • pulledInner (frozenHighEnergy s γ k m₀) :=
    rfl
  rw [CoerciveForm.norm_sq_toSpace, hf]
  exact pulledInner_add_apply_self _ _ α β u (norm_sq_frozenLowEnergy hs u)
    (norm_sq_frozenHighEnergy u)

local notation "Mx[" s "," γ "," m "," k "]" =>
  RealPhaseSobolev.ofReal (maxwellianState s m (k + γ / 2)) (maxwellianState_isReal _ _ _)

/-- The physical form of `LinearInstance/` evaluates the weighted collision moments on the
Fourier–Schwartz trial core. -/
def FrozenFormMoments (K : CollisionKernel 3) {s γ k : ℝ} {m₀ : ℝ≥0} (hs₀ : 0 ≤ s) (hγ : 0 ≤ γ)
    (Q : W[s, γ, m₀, k] →L[ℝ] W[s, γ, m₀, k] →L[ℝ] V[m₀, k] →L[ℝ] ℝ) : Prop :=
  let I := forwardRealInclusion (m₀ := m₀) hs₀ (show k ≤ k + γ / 2 by linarith)
  ∀ (g u : W[s, γ, m₀, k]) (v : V[m₀, k]) (D : Finset Modes) (ψ : Modes → S),
    HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ → (∀ n ∉ D, ψ n = 0) →
    Q g u v = (∑ n ∈ D, collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
      (I g).toComplex.perturbation (I u).toComplex.perturbation).re

/-- The Fourier–Schwartz core of the trial space. -/
def frozenTrialCore (m₀ : ℝ≥0) (k : ℝ) : Set V[m₀, k] :=
  {v | ∃ A : Finset Modes, ∃ ψ : Modes → S,
    HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ ∧ ∀ n ∉ A, ψ n = 0}

/-- The frozen collision estimate of Lemma 7.1 is a Gårding inequality with constant one for
the collision dissipation norm. -/
theorem frozen_garding {K : CollisionKernel 3} {s γ k α β δ C : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (hm : γ / 2 ≤ 3 * (m₀ : ℝ))
    (hα : 0 ≤ α) (hβ : 0 < β) (hC : CollisionEnergyDissipationBound K hs₀ γ k δ α β C m₀)
    (Q : W[s, γ, m₀, k] →L[ℝ] W[s, γ, m₀, k] →L[ℝ] V[m₀, k] →L[ℝ] ℝ)
    (hQ : FrozenFormMoments K hs₀ hγ Q) (g : PhaseSobolev 0 m₀ k) (G : W[s, γ, m₀, k])
    (hgG : (forwardRealInclusion (m₀ := m₀) hs₀ (show k ≤ k + γ / 2 by linarith) G).toComplex = g)
    (hpos : g.HasNonnegativeDensity) (hsmall : ‖g.val‖ ≤ δ) (v : V[m₀, k]) :
    ‖(frozenDissipationForm s γ k α β m₀ hs₀ hα hβ).toSpace
        (forwardTrialToDissipation m₀ k hs.le hm v)‖ ^ 2 -
      C * (1 + ‖g.val‖ + (1 + ‖G.toComplex.val‖) ^ 2) *
        ‖forwardDissipationToEnergy m₀ k hs₀ hγ (forwardTrialToDissipation m₀ k hs.le hm v)‖ ^ 2 ≤
      -Q (G + Mx[s, γ, m₀, k]) (forwardTrialToDissipation m₀ k hs.le hm v) v := by
  have hkγ : k ≤ k + γ / 2 := le_add_of_nonneg_right (div_nonneg hγ zero_le_two)
  subst hgG
  have hgS : (forwardRealInclusion (m₀ := m₀) hs₀ hkγ
      G).toComplex.SameFunction G.toComplex := fun n =>
    PhaseSobolev.toDistribution_coeff_inclusion hs₀ hkγ
      G.toComplex none n
  let X := (frozenDissipationForm s γ k α β m₀ hs₀ hα hβ).toSpace
  let I := forwardTrialToDissipation (s := s) (γ := γ) m₀ k hs.le hm
  let L := forwardDissipationToEnergy (s := s) (γ := γ) m₀ k hs₀ hγ
  have hcont₁ : Continuous fun v : V[m₀, k] => ‖X (I v)‖ ^ 2 -
      C * (1 + ‖(forwardRealInclusion (m₀ := m₀) hs₀ hkγ
        G).toComplex.val‖ + (1 + ‖G.toComplex.val‖) ^ 2) * ‖L (I v)‖ ^ 2 :=
    ((X.continuous.comp I.continuous).norm.pow 2).sub
      (((L.continuous.comp I.continuous).norm.pow 2).const_mul _)
  let Qb := (Q (G + Mx[s, γ, m₀, k])).comp I
  have hB : Continuous fun v : V[m₀, k] => Qb v v := Qb.continuous.clm_apply continuous_id
  have hcont₂ : Continuous fun v : V[m₀, k] => -Q (G + Mx[s, γ, m₀, k]) (I v) v := hB.neg
  refine closure_minimal (s := frozenTrialCore m₀ k) ?_ (isClosed_le hcont₁ hcont₂)
    (dense_forwardTrial_schwartz m₀ k v)
  rintro w ⟨A, ψ, hψ, hψ₀⟩
  change ‖X (I w)‖ ^ 2 - C * (1 + ‖(forwardRealInclusion (m₀ := m₀) hs₀
    hkγ G).toComplex.val‖ + (1 + ‖G.toComplex.val‖) ^ 2) *
      ‖L (I w)‖ ^ 2 ≤ -Q (G + Mx[s, γ, m₀, k]) (I w) w
  have hψ' : HasSchwartzTopCoeffs (I w).toComplex ψ :=
    hasSchwartzTopCoeffs_inclusion hs.le (add_le_add (le_refl k) hm) hψ
  have hIu : (forwardRealInclusion (m₀ := m₀) hs₀ hkγ
      (I w)).toComplex.SameFunction (I w).toComplex := fun n =>
    PhaseSobolev.toDistribution_coeff_inclusion hs₀ hkγ
      (I w).toComplex none n
  have h₁ := hC _ _ G.toComplex (I w).toComplex hgS hIu G.isReal_toComplex
    (I w).isReal_toComplex hpos hsmall A ψ hψ' hψ₀
  have h₂ := (forwardCollision_frozen_source_moments hK hk hs₀ hs hγ hγ₁ hkin hw Q hQ
    G (I w) w A ψ hψ hψ₀).1
  have h₃ := h₂.trans (Complex.re_sum _ _)
  have hX : ‖X (I w)‖ ^ 2 = α * (PhaseSobolev.inclusion (s := 0) (t := s) (k := k + γ / 2)
      (l := k + γ / 2) hs₀ le_rfl (I w).toComplex).energy + β * (I w).toComplex.energy :=
    norm_sq_frozenDissipation hs₀ hα hβ (I w)
  have hL : ‖L (I w)‖ ^ 2 = (forwardRealInclusion (m₀ := m₀) hs₀
      hkγ (I w)).toComplex.energy :=
    norm_sq_realForwardEnergyEquiv _
  have hcL := congrArg (fun e => C * (1 + ‖(forwardRealInclusion (m₀ := m₀) hs₀
    hkγ G).toComplex.val‖ + (1 + ‖G.toComplex.val‖) ^ 2) * e) hL
  linarith only [h₁, h₃, hX, hcL]

/-- A quadratic bound for all multiples forces a nonnegative leading coefficient. -/
theorem nonneg_of_forall_mul_le {q a c : ℝ} (h : ∀ r : ℝ, r * q ≤ a + r ^ 2 * c) : 0 ≤ c := by
  by_contra hc
  push Not at hc
  set r := √((|a| + 1) / (-c))
  have hr : r ^ 2 = (|a| + 1) / (-c) := Real.sq_sqrt (div_nonneg (by positivity) (by linarith))
  have h₁ := h r
  have h₂ := h (-r)
  have hrc : r ^ 2 * c = -(|a| + 1) := by
    rw [hr, div_mul_eq_mul_div, div_eq_iff (by linarith)]
    ring
  rw [neg_sq, hrc] at h₂
  rw [hrc] at h₁
  linarith [le_abs_self a]

/-- A quadratic bound for all multiples gives the discriminant bound. -/
theorem sq_le_of_forall_mul_le {q a c : ℝ} (ha : 0 ≤ a)
    (h : ∀ r : ℝ, r * q ≤ a + r ^ 2 * c) : q ^ 2 ≤ 4 * a * c := by
  rcases (nonneg_of_forall_mul_le h).lt_or_eq with hc | hc
  · have h₁ := h (q / (2 * c))
    have e₁ : q / (2 * c) * q = 2 * (q ^ 2 / (4 * c)) := by field_simp; ring
    have e₂ : (q / (2 * c)) ^ 2 * c = q ^ 2 / (4 * c) := by field_simp; ring
    rw [e₁, e₂] at h₁
    have h₂ : q ^ 2 / (4 * c) ≤ a := by linarith
    rw [div_le_iff₀ (by positivity)] at h₂
    linarith
  · subst hc
    by_contra hq
    have hq' : 0 < q ^ 2 := by nlinarith
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq'
    have h₁ := h ((a + 1) / q ^ 2 * q)
    have e : (a + 1) / q ^ 2 * q * q = a + 1 := by field_simp
    rw [e] at h₁
    linarith

/-- Homogeneity of the squared norm of a linear map. -/
theorem sq_norm_map_smul {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : E →L[ℝ] F) (r : ℝ) (x : E) :
    ‖P (r • x)‖ ^ 2 = r ^ 2 * ‖P x‖ ^ 2 := by
  rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- Homogeneity of a trilinear form in its first argument. -/
theorem trilinear_smul_left {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (Q : E →L[ℝ] F →L[ℝ] G →L[ℝ] ℝ) (r : ℝ) (e : E) (f : F) (g : G) :
    Q (r • e) f g = r * Q e f g := by
  rw [map_smul]
  rfl

/-- The quadratic part of the Maxwellian source bound (7.2) for a background `G`. -/
def frozenSourceRest (s γ k α D : ℝ) (m₀ : ℝ≥0) (hs₀ : 0 ≤ s) (hγ : 0 ≤ γ)
    (G : W[s, γ, m₀, k]) : ℝ :=
  α / 256 * (PhaseSobolev.inclusion (s := 0) (t := s) (k := k + γ / 2) (l := k + γ / 2) hs₀
      le_rfl G.toComplex).energy +
    D * (forwardRealInclusion (m₀ := m₀) hs₀
      (le_add_of_nonneg_right (div_nonneg hγ zero_le_two)) G).toComplex.energy

/-- The source bound (7.2) on the modes of a Schwartz test, in the form proved in §7. -/
def FrozenSourceModesBound (K : CollisionKernel 3) (s γ k α D : ℝ) (m₀ : ℝ≥0)
    (hs₀ : 0 ≤ s) : Prop :=
  ∀ (g : PhaseSobolev 0 m₀ k) (G U : PhaseSobolev s m₀ (k + γ / 2)),
    g.SameFunction G → G.IsReal → ∀ (A : Finset Modes) (P : Modes → S),
      HasSchwartzTopCoeffs U P →
      (∑ n ∈ A, collisionMoment K n (weightedAdjointModeTest m₀ k n (P n))
        g.perturbation (fun _ => stdMaxwellian 3)).re ≤
        α / 2 * (PhaseSobolev.inclusion (s := 0) (t := s) (k := k + γ / 2) (l := k + γ / 2)
          hs₀ le_rfl U).energy + α / 256 * (PhaseSobolev.inclusion (s := 0) (t := s)
          (k := k + γ / 2) (l := k + γ / 2) hs₀ le_rfl G).energy + D * g.energy

/-- On the trial core, the Maxwellian source `Q(g, μ)` is bounded by the collision
dissipation norm of the test, with the constant of (7.2). -/
theorem abs_frozen_source_le {K : CollisionKernel 3} {s γ k α β D : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (hm : γ / 2 ≤ 3 * (m₀ : ℝ))
    (hα : 0 ≤ α) (hβ : 0 < β) (hSource : FrozenSourceModesBound K s γ k α D m₀ hs₀)
    (Q : W[s, γ, m₀, k] →L[ℝ] W[s, γ, m₀, k] →L[ℝ] V[m₀, k] →L[ℝ] ℝ)
    (hQ : FrozenFormMoments K hs₀ hγ Q) (G : W[s, γ, m₀, k]) (v : V[m₀, k])
    (hv : v ∈ frozenTrialCore m₀ k) :
    |Q G Mx[s, γ, m₀, k] v| ≤ √(2 * frozenSourceRest s γ k α D m₀ hs₀ hγ G) *
      ‖(frozenDissipationForm s γ k α β m₀ hs₀ hα hβ).toSpace
        (forwardTrialToDissipation m₀ k hs.le hm v)‖ := by
  obtain ⟨A, ψ, hψ, hψ₀⟩ := hv
  have hkγ : k ≤ k + γ / 2 := le_add_of_nonneg_right (div_nonneg hγ zero_le_two)
  let I := forwardTrialToDissipation (s := s) (γ := γ) m₀ k hs.le hm
  let i := forwardRealInclusion (m₀ := m₀) hs₀ hkγ
  let E := frozenLowEnergy s γ k m₀ hs₀
  let L := forwardDissipationToEnergy (s := s) (γ := γ) m₀ k hs₀ hγ
  let rest := frozenSourceRest s γ k α D m₀ hs₀ hγ G
  have hrest : rest = α / 256 * (PhaseSobolev.inclusion (s := 0) (t := s) (k := k + γ / 2)
      (l := k + γ / 2) hs₀ le_rfl G.toComplex).energy + D * (i G).toComplex.energy := rfl
  have hψ' : HasSchwartzTopCoeffs (I v).toComplex ψ :=
    hasSchwartzTopCoeffs_inclusion hs.le (add_le_add (le_refl k) hm) hψ
  have hJ : ‖E (I v)‖ ^ 2 = (PhaseSobolev.inclusion (s := 0) (t := s) (k := k + γ / 2)
      (l := k + γ / 2) hs₀ le_rfl (I v).toComplex).energy := norm_sq_frozenLowEnergy hs₀ (I v)
  have hkey (r : ℝ) : r * Q G Mx[s, γ, m₀, k] v ≤
      α / 2 * ‖E (I v)‖ ^ 2 + r ^ 2 * rest := by
    have h₂ := (forwardCollision_frozen_source_moments hK hk hs₀ hs hγ hγ₁ hkin hw Q hQ
      0 (r • G) v A ψ hψ hψ₀).2
    have hsame : (i (r • G)).toComplex.SameFunction (r • G).toComplex := fun n =>
      PhaseSobolev.toDistribution_coeff_inclusion hs₀ hkγ (r • G).toComplex none n
    have hS := hSource (i (r • G)).toComplex (r • G).toComplex (I v).toComplex hsame
      (r • G).isReal_toComplex A ψ hψ'
    have hlow : (PhaseSobolev.inclusion (s := 0) (t := s) (k := k + γ / 2) (l := k + γ / 2)
        hs₀ le_rfl (r • G).toComplex).energy = r ^ 2 * (PhaseSobolev.inclusion (s := 0) (t := s)
          (k := k + γ / 2) (l := k + γ / 2) hs₀ le_rfl G.toComplex).energy :=
      (norm_sq_frozenLowEnergy hs₀ (r • G)).symm.trans ((sq_norm_map_smul E r G).trans
        (congrArg (r ^ 2 * ·) (norm_sq_frozenLowEnergy hs₀ G)))
    have hhigh : (i (r • G)).toComplex.energy = r ^ 2 * (i G).toComplex.energy := by
      have e : ‖L (r • G)‖ ^ 2 = (i (r • G)).toComplex.energy :=
        norm_sq_realForwardEnergyEquiv _
      have e' : ‖L G‖ ^ 2 = (i G).toComplex.energy := norm_sq_realForwardEnergyEquiv _
      exact e.symm.trans ((sq_norm_map_smul L r G).trans (congrArg (r ^ 2 * ·) e'))
    have hlin : Q (r • G) Mx[s, γ, m₀, k] v = r * Q G Mx[s, γ, m₀, k] v :=
      trilinear_smul_left Q r G _ v
    have h₃ : Q (r • G) Mx[s, γ, m₀, k] v = _ := h₂
    have hl := congrArg (α / 256 * ·) hlow
    have hh := congrArg (D * ·) hhigh
    have hj := congrArg (α / 2 * ·) hJ
    have hr := (congrArg (r ^ 2 * ·) hrest).trans ((mul_add _ _ _).trans
      (congrArg₂ (· + ·) (mul_left_comm _ _ _) (mul_left_comm _ _ _)))
    exact hlin.symm.trans_le ((h₃.trans_le hS).trans_eq
      ((congrArg₂ (· + ·) (congrArg₂ (· + ·) hj.symm hl) hh).trans
        ((add_assoc _ _ _).trans (congrArg (_ + ·) hr.symm))))
  have ha : 0 ≤ α / 2 * ‖E (I v)‖ ^ 2 := mul_nonneg (div_nonneg hα zero_le_two) (sq_nonneg _)
  have hrest₀ : 0 ≤ rest := nonneg_of_forall_mul_le hkey
  have hsq := sq_le_of_forall_mul_le ha hkey
  have hX : ‖(frozenDissipationForm s γ k α β m₀ hs₀ hα hβ).toSpace (I v)‖ ^ 2 =
      α * ‖E (I v)‖ ^ 2 + β * (I v).toComplex.energy :=
    (norm_sq_frozenDissipation hs₀ hα hβ (I v)).trans
      (congrArg (fun t => α * t + β * (I v).toComplex.energy) hJ.symm)
  have he : 0 ≤ (I v).toComplex.energy :=
    le_of_le_of_eq (sq_nonneg _) (norm_sq_realForwardEnergyEquiv (I v))
  have hsq' : (Q G Mx[s, γ, m₀, k] v) ^ 2 ≤
      2 * rest * ‖(frozenDissipationForm s γ k α β m₀ hs₀ hα hβ).toSpace (I v)‖ ^ 2 := by
    have hX' := congrArg (2 * rest * ·) hX
    linarith only [hsq, hX', mul_nonneg (mul_nonneg hβ.le he) hrest₀]
  calc |Q G Mx[s, γ, m₀, k] v|
      ≤ √(2 * rest * ‖(frozenDissipationForm s γ k α β m₀ hs₀ hα hβ).toSpace (I v)‖ ^ 2) :=
        Real.abs_le_sqrt hsq'
    _ = _ := (Real.sqrt_mul (mul_nonneg zero_le_two hrest₀) _).trans
        (congrArg (√(2 * rest) * ·) (Real.sqrt_sq (norm_nonneg _)))

/-- The trial space is dense in the renormed dissipation space. -/
theorem denseRange_frozenTrial (s γ k α β : ℝ) (m₀ : ℝ≥0) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hm : γ / 2 ≤ 3 * (m₀ : ℝ)) (hα : 0 ≤ α) (hβ : 0 < β) :
    DenseRange ((frozenDissipationForm s γ k α β m₀ hs₀ hα hβ).toSpace.toContinuousLinearMap.comp
      (forwardTrialToDissipation m₀ k hs.le hm)) := by
  have hI : DenseRange fun v => forwardRealInclusion (m₀ := m₀) hs.le
      (add_le_add (le_refl k) hm) (forwardTrialToViscous m₀ k v) :=
    (denseRange_forwardRealInclusion (m₀ := m₀) hs.le (add_le_add (le_refl k) hm)).comp
      (denseRange_forwardTrialToViscous m₀ k)
      (forwardRealInclusion (m₀ := m₀) hs.le (add_le_add (le_refl k) hm)).continuous
  exact CoerciveForm.denseRange_toSpace_comp _ _ hI

/-- A form bounded by the norm of one factor and by a dense map in the other extends to the dual
of the target of the dense map. -/
theorem exists_dual_extension {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : E →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] W) (hJ : DenseRange J) {C : ℝ}
    (hT : ∀ e v, |T e v| ≤ C * ‖e‖ * ‖J v‖) :
    ∃ Φ : E →L[ℝ] StrongDual ℝ W, ∀ e v, Φ e (J v) = T e v := by
  let Q' : E →L[ℝ] ℝ →L[ℝ] V →L[ℝ] ℝ :=
    (ContinuousLinearMap.smulRightL ℝ ℝ (V →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ ℝ)).comp T
  have hQ' (e : E) (r : ℝ) (v : V) : Q' e r v = r * T e v := by
    simp [Q']
  have hb : ForwardMixedCoreBound Q' J Set.univ (ContinuousLinearMap.id ℝ E) (0 : ℝ →L[ℝ] ℝ)
      (max C 0) := by
    intro e r v _
    rw [hQ', abs_mul, ContinuousLinearMap.id_apply, zero_apply, norm_zero,
      mul_zero, add_zero, Real.norm_eq_abs]
    have h := (hT e v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left C 0) (norm_nonneg e)) (norm_nonneg (J v)))
    calc |r| * |T e v| ≤ |r| * (max C 0 * ‖e‖ * ‖J v‖) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg r)
      _ = _ := by ring
  obtain ⟨Φ, hΦ, -⟩ := exists_forwardMixedForce_of_core Q' J hJ dense_univ
    (ContinuousLinearMap.id ℝ E) 0 (le_max_right C 0) hb
  refine ⟨(ContinuousLinearMap.apply ℝ (StrongDual ℝ W) (1 : ℝ)).comp Φ, fun e v => ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, hΦ, hQ', one_mul]

/-- A squared norm bound for a linear map between inner product spaces, stated for any
function equal to the squared norm of the image. -/
theorem exists_sq_norm_map_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : E →L[ℝ] F) {f : E → ℝ}
    (hf : ∀ x, ‖P x‖ ^ 2 = f x) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, f x ≤ c * ‖x‖ ^ 2 := by
  refine ⟨‖P‖ ^ 2, sq_nonneg _, fun x => ?_⟩
  rw [← hf, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm x) 2

/-- The source bound (7.2) is dominated by the full norm of the background. -/
theorem frozenSourceRest_le {s γ k α D : ℝ} {m₀ : ℝ≥0} (hs₀ : 0 ≤ s) (hγ : 0 ≤ γ)
    (hα : 0 ≤ α) (hD : 0 ≤ D) :
    (∀ G, 0 ≤ frozenSourceRest s γ k α D m₀ hs₀ hγ G) ∧
      ∃ c : ℝ, 0 ≤ c ∧ ∀ G, frozenSourceRest s γ k α D m₀ hs₀ hγ G ≤ c * ‖G‖ ^ 2 := by
  have hkγ : k ≤ k + γ / 2 := le_add_of_nonneg_right (div_nonneg hγ zero_le_two)
  have e₁ (G : W[s, γ, m₀, k]) := norm_sq_frozenLowEnergy hs₀ G
  have e₂ (G : W[s, γ, m₀, k]) : ‖forwardDissipationToEnergy (s := s) (γ := γ) m₀ k hs₀ hγ G‖ ^ 2 =
      (forwardRealInclusion (m₀ := m₀) hs₀ hkγ G).toComplex.energy :=
    norm_sq_realForwardEnergyEquiv _
  obtain ⟨c₁, hc₁, h₁⟩ := exists_sq_norm_map_le (frozenLowEnergy s γ k m₀ hs₀) e₁
  obtain ⟨c₂, hc₂, h₂⟩ :=
    exists_sq_norm_map_le (forwardDissipationToEnergy (s := s) (γ := γ) m₀ k hs₀ hγ) e₂
  refine ⟨fun G => ?_, α / 256 * c₁ + D * c₂, by positivity, fun G => ?_⟩
  · have n₁ := le_of_le_of_eq (sq_nonneg _) (e₁ G)
    have n₂ := le_of_le_of_eq (sq_nonneg _) (e₂ G)
    exact add_nonneg (mul_nonneg (div_nonneg hα (by norm_num)) n₁) (mul_nonneg hD n₂)
  · have k₁ := mul_le_mul_of_nonneg_left (h₁ G) (div_nonneg hα (by norm_num : (0 : ℝ) ≤ 256))
    have k₂ := mul_le_mul_of_nonneg_left (h₂ G) hD
    change _ + _ ≤ _
    linarith only [k₁, k₂]

/-- The Maxwellian source `Q(g, μ)` extends to the dual of the dissipation space, with the
bound (7.2). -/
theorem exists_frozen_source {K : CollisionKernel 3} {s γ k α β D : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (hm : γ / 2 ≤ 3 * (m₀ : ℝ))
    (hα : 0 ≤ α) (hβ : 0 < β) (hD : 0 ≤ D) (hSource : FrozenSourceModesBound K s γ k α D m₀ hs₀)
    (Q : W[s, γ, m₀, k] →L[ℝ] W[s, γ, m₀, k] →L[ℝ] V[m₀, k] →L[ℝ] ℝ)
    (hQ : FrozenFormMoments K hs₀ hγ Q) :
    ∃ Sop : W[s, γ, m₀, k] →L[ℝ]
        StrongDual ℝ (frozenDissipationForm s γ k α β m₀ hs₀ hα hβ).Space,
      (∀ G v, Sop G ((frozenDissipationForm s γ k α β m₀ hs₀ hα hβ).toSpace
        (forwardTrialToDissipation m₀ k hs.le hm v)) = Q G Mx[s, γ, m₀, k] v) ∧
      ∀ G, ‖Sop G‖ ^ 2 ≤ 2 * frozenSourceRest s γ k α D m₀ hs₀ hγ G := by
  let X := (frozenDissipationForm s γ k α β m₀ hs₀ hα hβ).toSpace
  let J := X.toContinuousLinearMap.comp (forwardTrialToDissipation (s := s) (γ := γ) m₀ k hs.le hm)
  have hJd : DenseRange J := denseRange_frozenTrial s γ k α β m₀ hs₀ hs hm hα hβ
  let rest := frozenSourceRest s γ k α D m₀ hs₀ hγ
  have hfr := frozenSourceRest_le (k := k) (m₀ := m₀) hs₀ hγ hα hD
  obtain ⟨hrest₀, Kc, hKc, hrestK⟩ := hfr
  have hall (G : W[s, γ, m₀, k]) (v : V[m₀, k]) :
      |Q G Mx[s, γ, m₀, k] v| ≤ √(2 * rest G) * ‖J v‖ := by
    refine closure_minimal (s := frozenTrialCore m₀ k) (fun x hx => ?_)
      (isClosed_le (Q G Mx[s, γ, m₀, k]).continuous.abs
        (J.continuous.norm.const_mul _)) (dense_forwardTrial_schwartz m₀ k v)
    exact abs_frozen_source_le hK hk hs₀ hs hγ hγ₁ hkin hw hm hα hβ hSource Q hQ G x hx
  have hroot (G : W[s, γ, m₀, k]) : √(2 * rest G) ≤ √(2 * Kc) * ‖G‖ := by
    have h : rest G ≤ Kc * ‖G‖ ^ 2 := hrestK G
    rw [← Real.sqrt_sq (norm_nonneg G), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith only [h])
  let Qf := Q.flip Mx[s, γ, m₀, k]
  have hT (e : W[s, γ, m₀, k]) (v : V[m₀, k]) : |Qf e v| ≤ √(2 * Kc) * ‖e‖ * ‖J v‖ :=
    (hall e v).trans (mul_le_mul_of_nonneg_right (hroot e) (norm_nonneg _))
  have hext := exists_dual_extension Qf J hJd hT
  obtain ⟨Sop, hSop⟩ := hext
  have hSop' (G : W[s, γ, m₀, k]) (v : V[m₀, k]) :
      Sop G (J v) = Q G Mx[s, γ, m₀, k] v :=
    (hSop G v).trans (congrArg (fun f => f v) (ContinuousLinearMap.flip_apply Q G _))
  refine ⟨Sop, hSop', fun G => ?_⟩
  have hb : ‖Sop G‖ ≤ √(2 * rest G) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w => ?_
    refine hJd.induction_on w (isClosed_le (Sop G).continuous.norm
      (continuous_norm.const_mul _)) fun v => ?_
    rw [Real.norm_eq_abs]
    exact (le_of_eq (congrArg abs (hSop' G v))).trans (hall G v)
  calc ‖Sop G‖ ^ 2 ≤ √(2 * rest G) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = 2 * rest G := Real.sq_sqrt (mul_nonneg zero_le_two (hrest₀ G))

section Separated

variable {V₁ W₁ H₁ : Type*}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]

/-- A framework weak solution tested with a separated test `η(t) v`. -/
theorem LinearEvolutionData.IsWeakSolution.separated
    {P : LinearEvolutionData V₁ W₁ H₁} {z : H₁} {F : ℝ → StrongDual ℝ W₁} {u : ℝ → W₁}
    (hu : P.IsWeakSolution z F u) (η : 𝓢(ℝ, ℝ)) (hη : ∀ t, P.T ≤ t → η t = 0) (v : V₁) :
    (∫ t in Ioo 0 P.T, (-(deriv η t * ⟪P.incWH (u t), P.ι v⟫_ℝ) -
      η t * P.skewForm v (P.incWH (u t)) + η t * P.gardingForm t (u t) v)) =
      η 0 * ⟪z, P.ι v⟫_ℝ + ∫ t in Ioo 0 P.T, η t * F t (P.incVW v) := by
  let h : ℝ → V₁ := fun t => η t • v
  have hh : h ∈ TimeDependent.backwardTests V₁ P.T :=
    ⟨((η.smooth ⊤).smul contDiff_const).of_le (by norm_num), fun t ht => by
      simp only [h, hη t ht, zero_smul]⟩
  have hd (t : ℝ) : deriv h t = deriv η t • v :=
    deriv_smul_const (η.differentiableAt) v
  have hw := hu h hh
  simp only [LinearEvolutionData.dataFunctional, hd, h, map_smul, inner_smul_right,
    smul_apply, smul_eq_mul] at hw
  exact hw

end Separated

/-- The κ = 0 case of the separated test: the real residual identity gives the complex frozen
weak equation on that test. -/
theorem frozen_test_of_real_residual {K : CollisionKernel 3}
    {s γ k T : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g f : ℝ → PhaseSobolev 0 m₀ k) (f₀ : PhaseSobolev 0 m₀ k)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) (n : Modes) (η : 𝓢(ℝ, ℝ))
    (heq : ∀ ψ : S,
      (∫ t in Ioo 0 T, separatedAdjointResidual K 0 0 (g t) (f t) n ψ (η t) (deriv η t)) =
        η 0 * (f₀.moment n ψ).re + ∫ t in Ioo 0 T, η t *
          (collisionMoment K n ψ (g t).perturbation (fun _ => stdMaxwellian 3)).re)
    (φ : S) :
    (∫ t in Ioo 0 T, frozenPhaseTestResidual K n φ η (fun r => (g r).derivative none)
      t ((f t).derivative none)) =
      (η 0 : ℂ) * f₀.moment n φ + ∫ t in Ioo 0 T, (η t : ℂ) *
        collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3) := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have h := viscous_weak_test_of_real_residual hK hk hs hγ hγ₁ hkin hw g f f₀ hg hf n η heq φ
  let R (t : ℝ) := frozenPhaseTestResidual K n φ η (fun r => (g r).derivative none)
    t ((f t).derivative none)
  let M (t : ℝ) := (η t : ℂ) * collisionMoment K n φ (g t).perturbation
    (fun _ => stdMaxwellian 3)
  have he : viscousWeakIntegrand (K := K) 0 0 g f n φ η = fun t => M t - R t := by
    funext t
    have hm (ψ : S) : phaseMomentCLM _ n ψ ((f t).derivative none) = (f t).moment n ψ := rfl
    have hd : (fun x v => stdMaxwellian 3 v +
        (velocityRepresentative ((g t).derivative none x) v).re) = (g t).density := rfl
    have hp : (fun x v => (velocityRepresentative ((f t).derivative none x) v).re) =
        (f t).perturbation := rfl
    simp only [R, M, viscousWeakIntegrand, frozenSpatialResidual, frozenPhaseTestResidual, hm,
      hd, hp, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
    ring
  obtain ⟨P, hP, hPe⟩ := exists_memLp_frozen_complex_residual hK hk hs hγ hγ₁ hkin hw
    n φ η (PhaseSobolev.memLp_top_derivative hg)
  have hR : Integrable R ν :=
    (memLp_one_iff_integrable.1 ((ContinuousLinearMap.apply ℝ ℂ).memLp_of_bilin 1
      (PhaseSobolev.memLp_top_derivative hf) hP)).congr
      (ae_of_all _ fun t => hPe t ((f t).derivative none))
  obtain ⟨source, hS⟩ := exists_continuous_Maxwellian_sourceMoment hK hk hs hγ hγ₁ hkin hw n φ
  have hS₁ : Integrable (fun t => collisionMoment K n φ (g t).perturbation
      (fun _ => stdMaxwellian 3)) ν :=
    (source.integrable_comp ((PhaseSobolev.memLp_top_derivative hg).integrable
      (by norm_num))).congr (ae_of_all _ fun t => (hS ((g t).derivative none)).2)
  have hη : MemLp η ⊤ ν := memLp_top_of_bound η.continuous.aestronglyMeasurable
    (SchwartzMap.seminorm ℝ 0 0 η) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  have hM : Integrable M ν := (hS₁.mul_of_top_right hη.ofReal).congr (ae_of_all _ fun _ => rfl)
  rw [he] at h
  change (∫ t, (M - R) t ∂ν) + _ = 0 at h
  rw [integral_sub' hM hR] at h
  change (∫ t, R t ∂ν) = (η 0 : ℂ) * f₀.moment n φ + ∫ t, M t ∂ν
  linear_combination -h

/-- Rearranging the three separated sums of the framework integrand. -/
theorem sum_separated_combination {ι : Type*} (D : Finset ι) (M T C : ι → ℝ) (a b : ℝ) :
    (∑ j ∈ D, (-(b * M j) - a * (T j + C j))) =
      -(b * ∑ j ∈ D, M j) - a * ∑ j ∈ D, T j - a * ∑ j ∈ D, C j := by
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib]
  ring

/-- Fourier conjugation of the frozen spatial residual of a real field. -/
theorem frozenSpatialResidual_neg_conj (K : CollisionKernel 3) {m₀ : ℝ≥0} {k : ℝ}
    (κ lam : ℝ) (g f : PhaseSobolev 0 m₀ k) (hf : f.IsReal) (n : Modes) (φ : S) :
    frozenSpatialResidual K κ lam g f (-n) (SchwartzMap.conjCLM φ) =
      starRingEnd ℂ (frozenSpatialResidual K κ lam g f n φ) := by
  simp only [frozenSpatialResidual, transportTest_neg_conj, viscosityTest_conj,
    collisionMoment_neg_conj, PhaseSobolev.moment_neg_conj hf, map_sub, map_add, map_mul,
    map_ofNat, Complex.conj_ofReal]

/-- On a lifted separated test, the framework integrand of the frozen problem is twice the
real separated residual. -/
theorem frozen_framework_integrand_eq {K : CollisionKernel 3} {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (hm : γ / 2 ≤ 3 * (m₀ : ℝ))
    (hm₁ : 1 ≤ 2 * (m₀ : ℝ))
    (Q : W[s, γ, m₀, k] →L[ℝ] W[s, γ, m₀, k] →L[ℝ] V[m₀, k] →L[ℝ] ℝ)
    (hQ : FrozenFormMoments K hs₀ hγ Q) (n : Modes) (φ : S)
    (v : V[m₀, k]) (D : Finset Modes) (ψ : Modes → S)
    (hψ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ)
    (hD : ∀ j ∉ D, ψ j = 0)
    (hrep : ∀ L : Modes → S →ₗ[ℝ] ℂ, (∀ j z, L (-j) (SchwartzMap.conjCLM z) = star (L j z)) →
      (∑ j ∈ D, L j (weightedAdjointModeTest m₀ k j (ψ j))).re = 2 * (L n φ).re)
    (G w : W[s, γ, m₀, k]) (a b : ℝ) :
    -(b * ⟪forwardDissipationToEnergy m₀ k hs₀ hγ w, forwardDissipationToEnergy m₀ k hs₀ hγ
        (forwardTrialToDissipation m₀ k hs.le hm v)⟫_ℝ) -
      a * forwardTransportForm hm₁ v (forwardDissipationToEnergy m₀ k hs₀ hγ w) +
      a * -Q (G + Mx[s, γ, m₀, k]) w v =
    2 * separatedAdjointResidual K 0 0
      (forwardRealInclusion (m₀ := m₀) hs₀ (le_add_of_nonneg_right (div_nonneg hγ zero_le_two))
        G).toComplex
      (forwardRealInclusion (m₀ := m₀) hs₀ (le_add_of_nonneg_right (div_nonneg hγ zero_le_two))
        w).toComplex n φ a b := by
  have hkγ : k ≤ k + γ / 2 := le_add_of_nonneg_right (div_nonneg hγ zero_le_two)
  let Gc := (forwardRealInclusion (m₀ := m₀) hs₀ hkγ G).toComplex
  let fc := (forwardRealInclusion (m₀ := m₀) hs₀ hkγ w).toComplex
  have hf : fc.IsReal := RealPhaseSobolev.isReal_toComplex _
  have e₁ : ⟪forwardDissipationToEnergy m₀ k hs₀ hγ w, forwardDissipationToEnergy m₀ k hs₀ hγ
      (forwardTrialToDissipation m₀ k hs.le hm v)⟫_ℝ =
      ∑ j ∈ D, (fc.moment j (weightedAdjointModeTest m₀ k j (ψ j))).re :=
    forwardEnergy_inner_eq_moments hs₀ hs.le hγ hm w v D ψ hψ hD
  have e₂ : forwardTransportForm hm₁ v (forwardDissipationToEnergy m₀ k hs₀ hγ w) =
      ∑ j ∈ D, (fc.moment j (transportTest j (weightedAdjointModeTest m₀ k j (ψ j)))).re :=
    forwardTransportForm_eq_moments hm₁ hs₀ hγ w v D ψ hψ hD
  have e₃ : Q (G + Mx[s, γ, m₀, k]) w v = ∑ j ∈ D, (collisionMoment K j
      (weightedAdjointModeTest m₀ k j (ψ j)) Gc.density fc.perturbation).re :=
    (forwardCollision_frozen_source_moments hK hk hs₀ hs hγ hγ₁ hkin hw Q hQ
      G w v D ψ hψ hD).1.trans (Complex.re_sum _ _)
  let L (j : Modes) : S →ₗ[ℝ] ℂ :=
    ((-(b : ℂ)) • (separatedMomentOnTest fc j).toLinearMap +
      (-(a : ℂ)) • frozenSpatialResidualₗ (κ := 0) (lam := 0) hK hk hs hγ hγ₁ hkin hw
        Gc fc j).restrictScalars ℝ
  have hL (j : Modes) (z : S) :
      L j z = -(b : ℂ) * fc.moment j z + -(a : ℂ) * frozenSpatialResidual K 0 0 Gc fc j z :=
    congrArg (-(b : ℂ) * separatedMomentOnTest fc j z + -(a : ℂ) * ·)
      (frozenSpatialResidualₗ_apply hK hk hs hγ hγ₁ hkin hw Gc fc j z)
  have hconj (j : Modes) (z : S) : L (-j) (SchwartzMap.conjCLM z) = star (L j z) := by
    have h₁ := PhaseSobolev.moment_neg_conj hf j z
    have h₂ := frozenSpatialResidual_neg_conj K 0 0 Gc fc hf j z
    calc L (-j) (SchwartzMap.conjCLM z)
        = -(b : ℂ) * starRingEnd ℂ (fc.moment j z) +
          -(a : ℂ) * starRingEnd ℂ (frozenSpatialResidual K 0 0 Gc fc j z) := by
          rw [hL, h₁, h₂]
      _ = star (L j z) := by
          rw [hL]
          simp only [Complex.star_def, map_add, map_mul, map_neg, Complex.conj_ofReal]
  have hre (j : Modes) (z : S) : (L j z).re = -(b * (fc.moment j z).re) -
      a * ((fc.moment j (transportTest j z)).re +
        (collisionMoment K j z Gc.density fc.perturbation).re) := by
    rw [hL]
    simp only [frozenSpatialResidual, Complex.add_re, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero,
      mul_zero, zero_mul, sub_zero, neg_zero]
    ring
  have h : (∑ j ∈ D, (L j (weightedAdjointModeTest m₀ k j (ψ j))).re) = 2 * (L n φ).re :=
    (Complex.re_sum _ _).symm.trans (hrep L hconj)
  have h' := (Finset.sum_congr rfl fun j _ =>
    hre j (weightedAdjointModeTest m₀ k j (ψ j))).symm.trans h
  have hsum := sum_separated_combination D
    (fun j => (fc.moment j (weightedAdjointModeTest m₀ k j (ψ j))).re)
    (fun j => (fc.moment j (transportTest j (weightedAdjointModeTest m₀ k j (ψ j)))).re)
    (fun j => (collisionMoment K j (weightedAdjointModeTest m₀ k j (ψ j))
      Gc.density fc.perturbation).re) a b
  have hn : (L n φ).re = separatedAdjointResidual K 0 0 Gc fc n φ a b := by
    rw [hre]
    simp only [separatedAdjointResidual, frozenSpatialResidual, Complex.add_re,
      Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
    ring
  show -(b * ⟪forwardDissipationToEnergy m₀ k hs₀ hγ w, forwardDissipationToEnergy m₀ k hs₀ hγ
        (forwardTrialToDissipation m₀ k hs.le hm v)⟫_ℝ) -
      a * forwardTransportForm hm₁ v (forwardDissipationToEnergy m₀ k hs₀ hγ w) +
      a * -Q (G + Mx[s, γ, m₀, k]) w v = 2 * separatedAdjointResidual K 0 0 Gc fc n φ a b
  linear_combination (-b) * e₁ - a * e₂ - a * e₃ - hsum + h' + 2 * hn

/-- On a lifted separated test, the Maxwellian source of the frozen problem is twice the
separated source moment. -/
theorem frozen_framework_source_eq {K : CollisionKernel 3} {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    (Q : W[s, γ, m₀, k] →L[ℝ] W[s, γ, m₀, k] →L[ℝ] V[m₀, k] →L[ℝ] ℝ)
    (hQ : FrozenFormMoments K hs₀ hγ Q) (n : Modes) (φ : S)
    (v : V[m₀, k]) (D : Finset Modes) (ψ : Modes → S)
    (hψ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ)
    (hD : ∀ j ∉ D, ψ j = 0)
    (hrep : ∀ L : Modes → S →ₗ[ℝ] ℂ, (∀ j z, L (-j) (SchwartzMap.conjCLM z) = star (L j z)) →
      (∑ j ∈ D, L j (weightedAdjointModeTest m₀ k j (ψ j))).re = 2 * (L n φ).re)
    (G : W[s, γ, m₀, k]) :
    Q G Mx[s, γ, m₀, k] v = 2 * (collisionMoment K n φ
      (forwardRealInclusion (m₀ := m₀) hs₀ (le_add_of_nonneg_right (div_nonneg hγ zero_le_two))
        G).toComplex.perturbation (fun _ => stdMaxwellian 3)).re := by
  have hkγ : k ≤ k + γ / 2 := le_add_of_nonneg_right (div_nonneg hγ zero_le_two)
  let Gc := (forwardRealInclusion (m₀ := m₀) hs₀ hkγ G).toComplex
  have e : Q G Mx[s, γ, m₀, k] v = ∑ j ∈ D, (collisionMoment K j
      (weightedAdjointModeTest m₀ k j (ψ j)) Gc.perturbation (fun _ => stdMaxwellian 3)).re :=
    (forwardCollision_frozen_source_moments hK hk hs₀ hs hγ hγ₁ hkin hw Q hQ
      0 G v D ψ hψ hD).2.trans (Complex.re_sum _ _)
  let L (j : Modes) : S →ₗ[ℝ] ℂ :=
    (collisionMomentPhaseTestₗ hK hk hs hγ hγ₁ hkin hw j (Gc.derivative none)
      (maxwellianPhase _)).restrictScalars ℝ
  have hL (j : Modes) (z : S) :
      L j z = collisionMoment K j z Gc.perturbation (fun _ => stdMaxwellian 3) :=
    collisionMoment_eq_Maxwellian_of_phase hK hk hs hγ hγ₁ hkin hw _ j z
  have hconj (j : Modes) (z : S) : L (-j) (SchwartzMap.conjCLM z) = star (L j z) := by
    rw [hL, hL, collisionMoment_neg_conj]
    rfl
  have h : (∑ j ∈ D, (L j (weightedAdjointModeTest m₀ k j (ψ j))).re) = 2 * (L n φ).re :=
    (Complex.re_sum _ _).symm.trans (hrep L hconj)
  have h' := (Finset.sum_congr rfl fun j _ => congrArg Complex.re
    (hL j (weightedAdjointModeTest m₀ k j (ψ j)))).symm.trans (h.trans
      (congrArg (2 * Complex.re ·) (hL n φ)))
  exact e.trans h'

/-- On a lifted separated test, the pivot pairing of the datum is twice its separated moment. -/
theorem frozen_framework_datum_eq {s γ k : ℝ} {m₀ : ℝ≥0} (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : 0 ≤ γ) (hm : γ / 2 ≤ 3 * (m₀ : ℝ)) (f₀ : PhaseSobolev 0 m₀ k) (hf₀ : f₀.IsReal)
    (z : ForwardEnergySpace 0 m₀ k) (hz : z.val = weightedEnergyToRange 0 m₀ k f₀)
    (n : Modes) (φ : S) (v : V[m₀, k]) (D : Finset Modes) (ψ : Modes → S)
    (hψ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ)
    (hD : ∀ j ∉ D, ψ j = 0)
    (hrep : ∀ L : Modes → S →ₗ[ℝ] ℂ, (∀ j z, L (-j) (SchwartzMap.conjCLM z) = star (L j z)) →
      (∑ j ∈ D, L j (weightedAdjointModeTest m₀ k j (ψ j))).re = 2 * (L n φ).re) :
    ⟪z, forwardDissipationToEnergy (s := s) (γ := γ) m₀ k hs₀ hγ
      (forwardTrialToDissipation m₀ k hs.le hm v)⟫_ℝ = 2 * (f₀.moment n φ).re := by
  have e := forwardDatum_inner_eq_moments hs₀ hs.le hγ hm z f₀ hz v D ψ hψ hD
  let L (j : Modes) : S →ₗ[ℝ] ℂ := (separatedMomentOnTest f₀ j).toLinearMap.restrictScalars ℝ
  have hconj (j : Modes) (z : S) : L (-j) (SchwartzMap.conjCLM z) = star (L j z) :=
    PhaseSobolev.moment_neg_conj hf₀ j z
  have h := hrep L hconj
  rw [Complex.re_sum] at h
  exact e.trans h

/-- A framework weak solution of the frozen problem satisfies the real separated residual
identity of (7.4) on every test. -/
theorem frozen_real_residual_of_framework {K : CollisionKernel 3} {s γ k T α β : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs₀ : 0 ≤ s)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (hm : γ / 2 ≤ 3 * (m₀ : ℝ))
    (hm₁ : 1 ≤ 2 * (m₀ : ℝ)) (hα : 0 ≤ α) (hβ : 0 < β)
    (Q : W[s, γ, m₀, k] →L[ℝ] W[s, γ, m₀, k] →L[ℝ] V[m₀, k] →L[ℝ] ℝ)
    (hQ : FrozenFormMoments K hs₀ hγ Q)
    (P : LinearEvolutionData V[m₀, k] (frozenDissipationForm s γ k α β m₀ hs₀ hα hβ).Space
      (ForwardEnergySpace 0 m₀ k)) (hT : P.T = T)
    (hVW : ∀ v, P.incVW v = (frozenDissipationForm s γ k α β m₀ hs₀ hα hβ).toSpace
      (forwardTrialToDissipation m₀ k hs.le hm v))
    (hWH : ∀ w, P.incWH w = forwardDissipationToEnergy m₀ k hs₀ hγ
      ((frozenDissipationForm s γ k α β m₀ hs₀ hα hβ).toSpace.symm w))
    (hS : ∀ v e, P.skewForm v e = forwardTransportForm hm₁ v e)
    (Gr : ℝ → W[s, γ, m₀, k])
    (hA : ∀ t w v, P.gardingForm t w v = -Q (Gr t + Mx[s, γ, m₀, k])
      ((frozenDissipationForm s γ k α β m₀ hs₀ hα hβ).toSpace.symm w) v)
    (Fs : ℝ → StrongDual ℝ (frozenDissipationForm s γ k α β m₀ hs₀ hα hβ).Space)
    (hF : ∀ t v, Fs t ((frozenDissipationForm s γ k α β m₀ hs₀ hα hβ).toSpace
      (forwardTrialToDissipation m₀ k hs.le hm v)) = Q (Gr t) Mx[s, γ, m₀, k] v)
    (f₀ : PhaseSobolev 0 m₀ k) (hf₀ : f₀.IsReal) (z : ForwardEnergySpace 0 m₀ k)
    (hz : z.val = weightedEnergyToRange 0 m₀ k f₀)
    (u : ℝ → (frozenDissipationForm s γ k α β m₀ hs₀ hα hβ).Space)
    (hu : P.IsWeakSolution z Fs u) (g : ℝ → PhaseSobolev 0 m₀ k)
    (hgG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (forwardRealInclusion (m₀ := m₀) hs₀
      (le_add_of_nonneg_right (div_nonneg hγ zero_le_two)) (Gr t)).toComplex = g t)
    (n : Modes) (φ : S) (η : 𝓢(ℝ, ℝ)) (hηT : tsupport η ⊆ Iio T) :
    (∫ t in Ioo 0 T, separatedAdjointResidual K 0 0 (g t)
      (forwardRealInclusion (m₀ := m₀) hs₀ (le_add_of_nonneg_right (div_nonneg hγ zero_le_two))
        ((frozenDissipationForm s γ k α β m₀ hs₀ hα hβ).toSpace.symm (u t))).toComplex
      n φ (η t) (deriv η t)) =
      η 0 * (f₀.moment n φ).re + ∫ t in Ioo 0 T, η t *
        (collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)).re := by
  let X := (frozenDissipationForm s γ k α β m₀ hs₀ hα hβ).toSpace
  let I₀ := forwardTrialToDissipation (s := s) (γ := γ) m₀ k hs.le hm
  let L₀ := forwardDissipationToEnergy (s := s) (γ := γ) m₀ k hs₀ hγ
  have hrep₀ := exists_forwardTrial_represents_separated_moments m₀ k n φ
  obtain ⟨v, D, ψ, hψ, hD, hrep⟩ := hrep₀
  have hη0 (t : ℝ) (ht : T ≤ t) : η t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => (not_lt.2 ht) (hηT h)
  subst hT
  have hsep := LinearEvolutionData.IsWeakSolution.separated hu η hη0 v
  have hιv : P.ι v = L₀ (I₀ v) :=
    (P.ι_apply v).trans ((congrArg P.incWH (hVW v)).trans
      ((hWH _).trans (congrArg L₀ (X.symm_apply_apply _))))
  have hpt (t : ℝ) : -(deriv η t * ⟪P.incWH (u t), P.ι v⟫_ℝ) -
      η t * P.skewForm v (P.incWH (u t)) + η t * P.gardingForm t (u t) v =
      -(deriv η t * ⟪L₀ (X.symm (u t)), L₀ (I₀ v)⟫_ℝ) -
        η t * forwardTransportForm hm₁ v (L₀ (X.symm (u t))) +
        η t * -Q (Gr t + Mx[s, γ, m₀, k]) (X.symm (u t)) v := by
    have hi : ⟪P.incWH (u t), P.ι v⟫_ℝ = ⟪L₀ (X.symm (u t)), L₀ (I₀ v)⟫_ℝ :=
      congrArg₂ (fun a b => ⟪a, b⟫_ℝ) (hWH (u t)) hιv
    have hs' : P.skewForm v (P.incWH (u t)) =
        forwardTransportForm hm₁ v (L₀ (X.symm (u t))) :=
      (hS v _).trans (congrArg (forwardTransportForm hm₁ v) (hWH (u t)))
    have ha := hA t (u t) v
    linear_combination (-deriv η t) * hi - η t * hs' + η t * ha
  have hL : ∀ᵐ t ∂volume.restrict (Ioo 0 P.T), -(deriv η t * ⟪P.incWH (u t), P.ι v⟫_ℝ) -
      η t * P.skewForm v (P.incWH (u t)) + η t * P.gardingForm t (u t) v =
      2 * separatedAdjointResidual K 0 0 (g t)
        (forwardRealInclusion (m₀ := m₀) hs₀ (le_add_of_nonneg_right (div_nonneg hγ zero_le_two))
          (X.symm (u t))).toComplex n φ (η t) (deriv η t) := by
    filter_upwards [hgG] with t ht
    exact (hpt t).trans ((frozen_framework_integrand_eq hK hk hs₀ hs hγ hγ₁ hkin hw hm hm₁ Q hQ
      n φ v D ψ hψ hD hrep (Gr t) (X.symm (u t)) (η t) (deriv η t)).trans
      (congrArg (fun x => 2 * separatedAdjointResidual K 0 0 x _ n φ (η t) (deriv η t)) ht))
  have hR : ∀ᵐ t ∂volume.restrict (Ioo 0 P.T), η t * Fs t (P.incVW v) =
      2 * (η t * (collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)).re) := by
    filter_upwards [hgG] with t ht
    have hFv : Fs t (P.incVW v) =
        2 * (collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)).re :=
      ((congrArg (Fs t) (hVW v)).trans (hF t v)).trans
        ((frozen_framework_source_eq hK hk hs₀ hs hγ hγ₁ hkin hw Q hQ n φ v D ψ hψ hD hrep
          (Gr t)).trans (congrArg (fun x : PhaseSobolev 0 m₀ k =>
            2 * (collisionMoment K n φ x.perturbation (fun _ => stdMaxwellian 3)).re) ht))
    linear_combination η t * hFv
  have hz' : ⟪z, P.ι v⟫_ℝ = 2 * (f₀.moment n φ).re :=
    (congrArg (fun b => ⟪z, b⟫_ℝ) hιv).trans
      (frozen_framework_datum_eq hs₀ hs hγ hm f₀ hf₀ z hz n φ v D ψ hψ hD hrep)
  have I1 := integral_congr_ae hL
  have I2 := integral_const_mul (μ := volume.restrict (Ioo 0 P.T)) (2 : ℝ) fun t =>
    separatedAdjointResidual K 0 0 (g t)
      (forwardRealInclusion (m₀ := m₀) hs₀ (le_add_of_nonneg_right (div_nonneg hγ zero_le_two))
        (X.symm (u t))).toComplex n φ (η t) (deriv η t)
  have I3 := integral_congr_ae hR
  have I4 := integral_const_mul (μ := volume.restrict (Ioo 0 P.T)) (2 : ℝ) fun t =>
    η t * (collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)).re
  linear_combination (hsep - I1 - I2 + η 0 * hz' + I3 + I4) / 2

section Renormed

variable {V₁ W₀ W₁ H₁ : Type*}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]

/-- The framework problem on a renormed dissipation space `X : W₀ ≃ W₁`, with Gårding form
`-Q(G(t) + M)`, has a weak solution with the framework energy bounds. -/
theorem exists_renormed_weak_solution {T : ℝ} (hT : 0 < T) (X : W₀ ≃L[ℝ] W₁)
    (I₀ : V₁ →L[ℝ] W₀) (L₀ : W₀ →L[ℝ] H₁) (hi : Function.Injective (L₀.comp I₀))
    (hd : DenseRange (L₀.comp I₀)) (σ : V₁ →L[ℝ] H₁ →L[ℝ] ℝ) (hS : ∀ v, σ v (L₀ (I₀ v)) = 0)
    (Q : W₀ →L[ℝ] W₀ →L[ℝ] V₁ →L[ℝ] ℝ) (G : ℝ → W₀)
    (hG : MemLp G 2 (volume.restrict (Ioo 0 T))) (M : W₀) (C : ℝ → ℝ)
    (hC : IntegrableOn C (Ioo 0 T)) (hC₀ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ C t)
    (hGa : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v,
      ‖X (I₀ v)‖ ^ 2 - C t * ‖L₀ (I₀ v)‖ ^ 2 ≤ -Q (G t + M) (I₀ v) v)
    (F : ℝ → StrongDual ℝ W₁) (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) (z : H₁)
    {N B : ℝ} (hN : (∫ t in Ioo 0 T, C t) ≤ N) (hB : (∫ t in Ioo 0 T, ‖F t‖ ^ 2) ≤ B) :
    ∃ P : LinearEvolutionData V₁ W₁ H₁, P.T = T ∧ (∀ v, P.incVW v = X (I₀ v)) ∧
      (∀ w, P.incWH w = L₀ (X.symm w)) ∧ (∀ v e, P.skewForm v e = σ v e) ∧
      (∀ t w v, P.gardingForm t w v = -Q (G t + M) (X.symm w) v) ∧
      ∃ u : ℝ → W₁, P.IsWeakSolution z F u ∧ MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T),
          ‖L₀ (X.symm (u t))‖ ^ 2 ≤ (‖z‖ ^ 2 + B) * Real.exp (2 * N)) ∧
        (∫ t in Ioo 0 T, ‖u t‖ ^ 2) ≤ (‖z‖ ^ 2 + B) * Real.exp (2 * N) := by
  let J := X.toContinuousLinearMap.comp I₀
  let L := L₀.comp X.symm.toContinuousLinearMap
  have hLJ : L.comp J = L₀.comp I₀ := by
    ext v
    simp [L, J]
  let Qc : W₀ →L[ℝ] W₁ →L[ℝ] V₁ →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ W₁ W₀ (V₁ →L[ℝ] ℝ)).flip X.symm.toContinuousLinearMap).comp Q
  have hQc (a : W₀) (w : W₁) (v : V₁) : Qc a w v = Q a (X.symm w) v := rfl
  let A : ℝ → W₁ →L[ℝ] V₁ →L[ℝ] ℝ := fun t => -Qc (G t) + -Qc M
  haveI : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  letI : NormedAddCommGroup (W₁ →L[ℝ] V₁ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (W₁ →L[ℝ] V₁ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  have h₁ : MemLp (Qc ∘ G) 2 (volume.restrict (Ioo 0 T)) := Qc.comp_memLp' hG
  have hA : MemLp A 2 (volume.restrict (Ioo 0 T)) :=
    MemLp.ae_eq (ae_of_all _ fun _ => rfl) (h₁.neg.add (memLp_const (-Qc M)))
  have hAa (t : ℝ) (w : W₁) (v : V₁) : A t w v = -Q (G t + M) (X.symm w) v := by
    simp only [A, add_apply, neg_apply, hQc, map_add]
    ring
  have hJ (v : V₁) : X.symm (J v) = I₀ v := X.symm_apply_apply (I₀ v)
  have hGa' : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v,
      1 * ‖J v‖ ^ 2 - C t * ‖L (J v)‖ ^ 2 ≤ A t (J v) v := by
    filter_upwards [hGa] with t ht v
    have hL : L (J v) = L₀ (I₀ v) := congrArg L₀ (hJ v)
    rw [hAa, hJ, one_mul, hL]
    exact ht v
  have hi' : Function.Injective (L.comp J) := hLJ ▸ hi
  have hd' : DenseRange (L.comp J) := hLJ ▸ hd
  have hS' (v : V₁) : σ v (L (J v)) = 0 := (congrArg (σ v) (congrArg L₀ (hJ v))).trans (hS v)
  let P := assembleForwardData hT one_pos J L hi' hd' σ hS' A C hA hC hC₀ hGa'
  obtain ⟨u, hu, hH, hW⟩ := P.exists_weak_solution z hF
  have hE : P.energyBound z F ≤ (‖z‖ ^ 2 + B) * Real.exp (2 * N) := by
    have h := forward_energyBound_le_of_integral_budgets P z (F := F) rfl hN hB
    rwa [show P.gardingConst = 1 from rfl, div_one] at h
  refine ⟨P, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, hAa, u, hu, Lp.memLp u, ?_, ?_⟩
  · filter_upwards [hH] with t ht
    exact ht.trans hE
  · have h1 : P.gardingConst = 1 := rfl
    rw [h1, one_mul] at hW
    exact hW.trans hE

end Renormed

/-- The Gårding coefficient of Lemma 7.1 is integrable for square integrable backgrounds. -/
theorem integrableOn_frozen_coeff {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {T : ℝ} {g : ℝ → E₁} {G : ℝ → E₂} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (hG : MemLp G 2 (volume.restrict (Ioo 0 T))) (C : ℝ) :
    IntegrableOn (fun t => C * (1 + ‖g t‖ + (1 + ‖G t‖) ^ 2)) (Ioo 0 T) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have h₁ : Integrable (fun t => ‖g t‖) (volume.restrict (Ioo 0 T)) :=
    (hg.integrable one_le_two).norm
  have h₂ : Integrable (fun t => ‖G t‖) (volume.restrict (Ioo 0 T)) :=
    (hG.integrable one_le_two).norm
  have h₃ : Integrable (fun t => ‖G t‖ ^ 2) (volume.restrict (Ioo 0 T)) :=
    (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG
  have h := (((integrable_const (2 : ℝ)).add h₁).add (h₂.const_mul 2)).add h₃
  refine (h.const_mul C).congr (ae_of_all _ fun t => ?_)
  simp only [Pi.add_apply]
  ring

/-- Two fields with the same function as a third field are equal. -/
theorem PhaseSobolev.eq_of_sameFunction_of_sameFunction {s t k l : ℝ} {m₀ : ℝ≥0}
    {u v : PhaseSobolev s m₀ k} {w : PhaseSobolev t m₀ l} (hu : u.SameFunction w)
    (hv : v.SameFunction w) : u = v := by
  apply PhaseSobolev.derivative_none_injective s m₀ k
  exact phaseFourierCoeff_injective _ _ (funext fun n =>
    WeightedBesselPotentialSpace.toDistribution_injective ((hu n).trans (hv n).symm))

/-- A continuous linear image of a square integrable path is square integrable. -/
theorem memLp_two_clm_comp {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {ν : Measure ℝ} (A : E₁ →L[ℝ] E₂) {G : ℝ → E₁}
    (hG : MemLp G 2 ν) : MemLp (fun t => A (G t)) 2 ν :=
  A.comp_memLp' hG

/-- The squared norm of a continuous linear image of a square integrable path is integrable. -/
theorem integrable_sq_norm_clm_comp {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {ν : Measure ℝ} (A : E₁ →L[ℝ] E₂) {G : ℝ → E₁}
    (hG : MemLp G 2 ν) : Integrable (fun t => ‖A (G t)‖ ^ 2) ν :=
  (memLp_two_iff_integrable_sq_norm (memLp_two_clm_comp A hG).aestronglyMeasurable).1
    (memLp_two_clm_comp A hG)

/-- A source with `‖S G‖² ≤ 2 r(G)` has `∫ ‖S G(t)‖² ≤ 2 ∫ r(G(t))`. -/
theorem integral_sq_norm_dual_le {E₁ W₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] {T : ℝ} (Sop : E₁ →L[ℝ] StrongDual ℝ W₁)
    (r : E₁ → ℝ) (hr : ∀ G, ‖Sop G‖ ^ 2 ≤ 2 * r G) {G : ℝ → E₁}
    (hG : MemLp G 2 (volume.restrict (Ioo 0 T)))
    (hrI : Integrable (fun t => r (G t)) (volume.restrict (Ioo 0 T))) :
    (∫ t in Ioo 0 T, ‖Sop (G t)‖ ^ 2) ≤ 2 * ∫ t in Ioo 0 T, r (G t) :=
  (integral_mono_ae (integrable_sq_norm_clm_comp Sop hG) (hrI.const_mul 2)
    (ae_of_all _ fun t => hr (G t))).trans_eq (integral_const_mul 2 _)

/-- **Lemma 7.1** from the linear evolution framework: the frozen problem has a weak solution
with the forward energy bound. -/
theorem exists_frozen_linear_solution_of_framework {K : CollisionKernel 3}
    {s γ T k α β δ C D : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (hm : γ / 2 ≤ 3 * (m₀ : ℝ)) (hm₁ : 1 < (m₀ : ℝ)) (hms : 4 * s < (m₀ : ℝ))
    (hT : 0 < T) (hα : 0 ≤ α) (hβ : 0 < β) (hC₀ : 0 ≤ C) (hD₀ : 0 ≤ D)
    (hC : CollisionEnergyDissipationBound K hs₀.le γ k δ α β C m₀)
    (g : ℝ → PhaseSobolev 0 m₀ k) (G : ℝ → PhaseSobolev s m₀ (k + γ / 2))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) (hG : MemLp G 2 (volume.restrict (Ioo 0 T)))
    (hgG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (g t).SameFunction (G t) ∧
      (g t).IsReal ∧ (G t).IsReal ∧ (g t).HasNonnegativeDensity ∧ ‖(g t).val‖ ≤ δ)
    (f₀ : PhaseSobolev 0 m₀ k) (hf₀ : f₀.IsReal)
    (hSource : FrozenSourceModesBound K s γ k α D m₀ hs₀.le) :
    ∃ (f : ℝ → PhaseSobolev 0 m₀ k) (F : ℝ → PhaseSobolev s m₀ (k + γ / 2)),
      FrozenWeakEquation K T g f f₀ ∧ MemLp f ⊤ (volume.restrict (Ioo 0 T)) ∧
      MemLp F 2 (volume.restrict (Ioo 0 T)) ∧ (∀ t, (f t).IsReal) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).SameFunction (F t) ∧
        (f t).energy / 2 ≤ Real.exp (∫ τ in 0..T,
          2 * C * (1 + ‖(g τ).val‖ + (1 + ‖(G τ).val‖) ^ 2)) *
          (f₀.energy / 2 + ∫ τ in 0..T, α / 256 * (PhaseSobolev.inclusion (m₀ := m₀)
            (k := k + γ / 2) hs₀.le le_rfl (G τ)).energy + D * (g τ).energy)) ∧
      (∫ t in Ioo 0 T, α / 2 * (PhaseSobolev.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀.le
          le_rfl (F t)).energy + β * (F t).energy) ≤
        2 * (Real.exp (∫ τ in 0..T, 2 * C * (1 + ‖(g τ).val‖ + (1 + ‖(G τ).val‖) ^ 2)) *
          (f₀.energy / 2 + ∫ τ in 0..T, α / 256 * (PhaseSobolev.inclusion (m₀ := m₀)
            (k := k + γ / 2) hs₀.le le_rfl (G τ)).energy + D * (g τ).energy)) := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have hkγ : k ≤ k + γ / 2 := le_add_of_nonneg_right (div_nonneg hγ.le zero_le_two)
  have hw₀ : 9 / 2 < derivativeWeight m₀ k none := by
    linarith only [hw, le_max_left (4 + γ) (3 + γ + 2 * s), commonWeight_le m₀ k none, hγ]
  have hw₅ : 5 ≤ k - 2 * (m₀ : ℝ) := by
    linarith only [hw, le_max_left (4 + γ) (3 + γ + 2 * s), hγ]
  have hm₂ : 1 ≤ 2 * (m₀ : ℝ) := by linarith only [hm₁]
  have hob1 := exists_forwardPolynomialCollision_eq_perturbation_moments hK hfwd hk
    hs₀ hs hγ hγ₁ hkin hm₁ hms hw₅
  obtain ⟨Qp, hQp⟩ := hob1
  have hQ : FrozenFormMoments K hs₀.le hγ.le Qp.background := hQp
  -- the real background
  have hob2 := RealPhaseSobolev.exists_ae_eq_toComplex (ν := ν)
    (hgG.mono fun _ h => h.2.2.1)
  obtain ⟨Gr, hGr⟩ := hob2
  have hGrm : MemLp Gr 2 ν := by
    have hmeas : AEStronglyMeasurable Gr ν :=
      RealPhaseSobolev.isometry_toComplex.isEmbedding.aestronglyMeasurable_comp_iff.1
        (hG.1.congr hGr.symm)
    exact hG.of_le hmeas (hGr.mono fun t ht =>
      le_of_eq ((RealPhaseSobolev.norm_toComplex (Gr t)).symm.trans (congrArg norm ht)))
  let i := forwardRealInclusion (m₀ := m₀) hs₀.le hkγ
  have hgi : ∀ᵐ t ∂ν, (i (Gr t)).toComplex = g t := by
    filter_upwards [hgG, hGr] with t h₁ h₂
    have hS₁ : (i (Gr t)).toComplex.SameFunction (Gr t).toComplex := fun n =>
      PhaseSobolev.toDistribution_coeff_inclusion hs₀.le hkγ (Gr t).toComplex none n
    have hS₂ : (i (Gr t)).toComplex.SameFunction (G t) := h₂ ▸ hS₁
    exact PhaseSobolev.eq_of_sameFunction_of_sameFunction hS₂ h₁.1
  -- the framework problem
  let X := (frozenDissipationForm s γ k α β m₀ hs₀.le hα hβ).toSpace
  let I₀ := forwardTrialToDissipation (s := s) (γ := γ) m₀ k hs.le hm
  let L₀ := forwardDissipationToEnergy (s := s) (γ := γ) m₀ k hs₀.le hγ.le
  have hI := forwardTrial_energy_inclusion m₀ k hs₀.le hs.le hγ.le hm
  have hS := @forwardTransportForm_diagonal s γ k m₀ hm₂ hs₀.le hs.le hγ.le hm
  let coeff (t : ℝ) := C * (1 + ‖(g t).val‖ + (1 + ‖(Gr t).toComplex.val‖) ^ 2)
  have hcoeff : coeff =ᵐ[ν] fun t => C * (1 + ‖g t‖ + (1 + ‖G t‖) ^ 2) := by
    filter_upwards [hGr] with t ht
    exact congrArg (fun F : PhaseSobolev s m₀ (k + γ / 2) =>
      C * (1 + ‖(g t).val‖ + (1 + ‖F.val‖) ^ 2)) ht
  have hcoeffI : IntegrableOn coeff (Ioo 0 T) :=
    (integrableOn_frozen_coeff hg hG C).congr_fun_ae hcoeff.symm
  have hcoeff₀ : ∀ᵐ t ∂ν, 0 ≤ coeff t := ae_of_all _ fun t => mul_nonneg hC₀ (by positivity)
  have hGa : ∀ᵐ t ∂ν, ∀ v, ‖X (I₀ v)‖ ^ 2 - coeff t * ‖L₀ (I₀ v)‖ ^ 2 ≤
      -Qp.background (Gr t + Mx[s, γ, m₀, k]) (I₀ v) v := by
    filter_upwards [hgG, hgi] with t h₁ h₂ v
    exact frozen_garding hK hk hs₀.le hs hγ.le hγ₁ hkin hw₀ hm hα hβ hC Qp.background hQ
      (g t) (Gr t) h₂ h₁.2.2.2.1 h₁.2.2.2.2 v
  have hob3 := exists_frozen_source (β := β) hK hk hs₀.le hs hγ.le hγ₁ hkin hw₀
    hm hα hβ hD₀ hSource Qp.background hQ
  obtain ⟨Sop, hSop, hSopb⟩ := hob3
  let Fs (t : ℝ) := Sop (Gr t)
  have hFs : MemLp Fs 2 ν :=
    memLp_two_clm_comp (E₂ := StrongDual ℝ (frozenDissipationForm s γ k α β m₀ hs₀.le hα hβ).Space)
      Sop hGrm
  let z := realForwardEnergyEquiv 0 m₀ k (RealPhaseSobolev.ofReal f₀ hf₀)
  have hz : ‖z‖ ^ 2 = f₀.energy :=
    (norm_sq_realForwardEnergyEquiv _).trans (congrArg PhaseSobolev.energy
      (RealPhaseSobolev.toComplex_ofReal f₀ hf₀))
  -- the budgets
  let E := PhaseSobolev.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀.le le_rfl
  let b (t : ℝ) := α / 256 * (E (G t)).energy + D * (g t).energy
  have hIoo (f : ℝ → ℝ) : (∫ τ in 0..T, f τ) = ∫ τ in Ioo 0 T, f τ :=
    (intervalIntegral.integral_of_le hT.le).trans integral_Ioc_eq_integral_Ioo
  have hrest : (fun t => frozenSourceRest s γ k α D m₀ hs₀.le hγ.le (Gr t)) =ᵐ[ν] b := by
    filter_upwards [hGr, hgi] with t h₁ h₂
    exact congrArg₂ (fun (A : PhaseSobolev s m₀ (k + γ / 2)) (A' : PhaseSobolev 0 m₀ k) =>
      α / 256 * (E A).energy + D * A'.energy) h₁ h₂
  have hrestI : Integrable (fun t => frozenSourceRest s γ k α D m₀ hs₀.le hγ.le (Gr t)) ν :=
    (((integrable_sq_norm_clm_comp (frozenLowEnergy s γ k m₀ hs₀.le) hGrm).const_mul
      (α / 256)).add ((integrable_sq_norm_clm_comp L₀ hGrm).const_mul D)).congr
      (ae_of_all _ fun t => congrArg₂ (fun a a' => α / 256 * a + D * a')
        (norm_sq_frozenLowEnergy hs₀.le (Gr t)) (norm_sq_realForwardEnergyEquiv _))
  have hB : (∫ t in Ioo 0 T, ‖Fs t‖ ^ 2) ≤ 2 * ∫ τ in 0..T, b τ := by
    exact (integral_sq_norm_dual_le Sop _ hSopb hGrm hrestI).trans_eq
      (congrArg (fun x => 2 * x) ((integral_congr_ae hrest).trans (hIoo b).symm))
  have hN : (∫ t in Ioo 0 T, coeff t) ≤
      (∫ τ in 0..T, 2 * C * (1 + ‖(g τ).val‖ + (1 + ‖(G τ).val‖) ^ 2)) / 2 := by
    rw [integral_congr_ae hcoeff, hIoo]
    have e : (∫ τ in Ioo 0 T, 2 * C * (1 + ‖(g τ).val‖ + (1 + ‖(G τ).val‖) ^ 2)) =
        2 * ∫ τ in Ioo 0 T, C * (1 + ‖g τ‖ + (1 + ‖G τ‖) ^ 2) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun τ =>
        (by ring : 2 * C * (1 + ‖g τ‖ + (1 + ‖G τ‖) ^ 2) =
          2 * (C * (1 + ‖g τ‖ + (1 + ‖G τ‖) ^ 2))))
    rw [e]
    linarith only
  have hsol := exists_renormed_weak_solution hT X I₀ L₀ hI.1 hI.2 (forwardTransportForm hm₂) hS
    Qp.background Gr hGrm Mx[s, γ, m₀, k] coeff hcoeffI hcoeff₀ hGa Fs hFs z hN hB
  obtain ⟨P, hPT, hVW, hWH, hSk, hA, u, hu, hum, hH, hW⟩ := hsol
  -- the solution
  let w (t : ℝ) := X.symm (u t)
  let f (t : ℝ) := (i (w t)).toComplex
  let F (t : ℝ) := (w t).toComplex
  let M := Real.exp (∫ τ in 0..T, 2 * C * (1 + ‖(g τ).val‖ + (1 + ‖(G τ).val‖) ^ 2)) *
    (f₀.energy / 2 + ∫ τ in 0..T, b τ)
  have hbound : (‖z‖ ^ 2 + 2 * ∫ τ in 0..T, b τ) * Real.exp (2 *
      ((∫ τ in 0..T, 2 * C * (1 + ‖(g τ).val‖ + (1 + ‖(G τ).val‖) ^ 2)) / 2)) = 2 * M := by
    rw [hz, mul_div_cancel₀ _ two_ne_zero]
    ring
  have hFm : MemLp F 2 ν :=
    memLp_two_clm_comp (E₂ := PhaseSobolev s m₀ (k + γ / 2))
      ((RealPhaseSobolev.toComplexL s m₀ (k + γ / 2)).comp
      X.symm.toContinuousLinearMap) hum
  have henergy : ∀ᵐ t ∂ν, (f t).energy ≤ 2 * M := by
    filter_upwards [hH] with t ht
    have e : ‖L₀ (w t)‖ ^ 2 = (f t).energy := norm_sq_realForwardEnergyEquiv _
    rw [← hbound, ← e]
    exact ht
  have hfm : MemLp f ⊤ ν := by
    have hob4 := exists_norm_sq_le_energy (s := 0) (m₀ := m₀) (k := k)
    obtain ⟨C₀, hC₀, hE₀⟩ := hob4
    have hmeas : AEStronglyMeasurable f ν :=
      ((RealPhaseSobolev.toComplexL 0 m₀ k).comp (i.comp
        X.symm.toContinuousLinearMap)).continuous.comp_aestronglyMeasurable hum.1
    refine memLp_top_of_bound hmeas √(C₀ * (2 * M)) ?_
    filter_upwards [henergy] with t ht
    refine Real.le_sqrt_of_sq_le ((hE₀ (f t)).2.trans ?_)
    exact mul_le_mul_of_nonneg_left ht (by linarith only [hC₀])
  have hweak : FrozenWeakEquation K T g f f₀ := by
    intro n φ η _ hηT
    exact frozen_test_of_real_residual hK hk hkin hs hγ.le hγ₁ hw₀ g f f₀ hg
      (hfm.mono_exponent le_top) n η (fun ψ => frozen_real_residual_of_framework hK hk hs₀.le
        hs hγ.le hγ₁ hkin hw₀ hm hm₂ hα hβ Qp.background hQ P hPT hVW hWH hSk Gr hA Fs
        (fun t v => hSop (Gr t) v) f₀ hf₀ z rfl u hu g hgi n ψ η hηT) φ
  refine ⟨f, F, hweak, hfm, hFm, fun t => RealPhaseSobolev.isReal_toComplex _, ?_, ?_⟩
  · filter_upwards [henergy] with t ht
    refine ⟨fun n => PhaseSobolev.toDistribution_coeff_inclusion hs₀.le hkγ (F t) none n, ?_⟩
    change (f t).energy / 2 ≤ M
    linarith only [ht]
  · have hpt (t : ℝ) : ‖u t‖ ^ 2 = α * (E (F t)).energy + β * (F t).energy := by
      have e₁ : ‖u t‖ ^ 2 = ‖X (w t)‖ ^ 2 := congrArg (fun x => ‖x‖ ^ 2) (X.apply_symm_apply _).symm
      exact e₁.trans (norm_sq_frozenDissipation hs₀.le hα hβ (w t))
    have hnn (t : ℝ) : 0 ≤ (E (F t)).energy :=
      (sq_nonneg _).trans_eq (norm_sq_frozenLowEnergy hs₀.le (w t))
    have hnn' (t : ℝ) : 0 ≤ (F t).energy :=
      (sq_nonneg _).trans_eq (norm_sq_frozenHighEnergy (w t))
    have h := integral_mono_of_nonneg (ae_of_all _ fun t =>
        add_nonneg (mul_nonneg (div_nonneg hα zero_le_two) (hnn t))
          (mul_nonneg hβ.le (hnn' t)))
      ((memLp_two_iff_integrable_sq_norm hum.1).1 hum)
      (ae_of_all _ fun t => (show α / 2 * (E (F t)).energy + β * (F t).energy ≤
        α * (E (F t)).energy + β * (F t).energy by nlinarith only [hnn t, hα]).trans_eq
          (hpt t).symm)
    refine h.trans (hW.trans (le_of_eq hbound))

end KineticTheory.Boltzmann.AMSY
