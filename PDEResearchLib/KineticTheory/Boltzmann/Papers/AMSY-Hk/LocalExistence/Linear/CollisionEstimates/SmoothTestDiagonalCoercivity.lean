import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.FullDensityCommutator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.CollisionProfiles
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.Kernel

/-! # Integrated zeroth-order diagonal coercivity in the smooth adjoint estimate -/

section

/-! ## Second-derivative diagonal dissipation for smooth adjoint tests -/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "V" => Vel 3
local notation "H" => WeightedBesselPotentialSpace V ℂ
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "J" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM
local notation "Λ" => (Fin 3 → ℤ)
local notation "S" => 𝓢(V, ℂ)
local notation "Second" => Subtype (fun ij : Fin 3 × Fin 3 => Prod.fst ij ≤ Prod.snd ij)
local notation "N[" w "," p "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume
local notation "n[" w "," p "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume)

/-- The spatial diagonal estimate with the two velocity error profiles
kept separate for the adjoint at orders zero and two. -/
structure AdjointDiagonalProfileEstimate (K : CollisionKernel 3) (s γ w : ℝ)
    (hs : 0 ≤ s) where
  /-- The smallness threshold for the weighted `L¹` norm of the background. -/
  δ : ℝ
  /-- The coefficient of the weighted `L²` velocity term. -/
  α : ℝ
  /-- The coefficient of the fractional (`Hˢ`) term. -/
  β : ℝ
  /-- The constant of the lower-order error term. -/
  A : ℝ
  smallness_pos : 0 < δ
  velocity_pos : 0 < α
  velocity_eq : α = angularCosineLoss K 2 / 16
  fractional_pos : 0 < β
  error_pos : 0 < A
  estimate :
    let d := w + γ / 2
    let μ := J s d (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    ∀ (g : Position → Hᵣ s d) (f : Position → 𝓢(V, ℝ)) (M₀ M₁ : Position → ℝ),
      let F (x : Position) (v : V) := (velocityRepresentative
        (WeightedBesselPotentialSpace.inclusion ℂ hs (↑(μ + g x) : H s d 2)) v).re
      let u (x : Position) := weightedSchwartzCLM w (f x)
      let q (x : Position) : H s (γ / 2) 2 := WeightedBesselPotentialSpace.ofSchwartz (cS (u x))
      let E (x : Position) := (weakCollision K (F x) (f x) (cS (weightedSchwartzCLM w (u x)))).re
      let W (x : Position) := n[d,2,f x] ^ 2
      let P (x : Position) := n[γ,1,f x] * M₁ x * n[d,2,f x]
      let R (x : Position) := n[w,2,f x] ^ 2 + n[1 + γ,1,f x] * M₀ x * n[w,2,f x]
      (∀ᵐ x ∂volume, g x ∈ closure (J s d '' {g : 𝓢(V, ℝ) |
        (∀ v, 0 ≤ stdMaxwellian 3 v + g v) ∧ n[3 + γ + 2 * s,1,g] ≤ δ ∧
          n[w,2,g] ≤ M₀ x ∧ n[d,2,g] ≤ M₁ x})) →
      Integrable E → Integrable W → Integrable (fun x => ‖q x‖ ^ 2) →
      Integrable P → Integrable R →
      (∫ x, E x) + α * (∫ x, W x) + β * (∫ x, ‖q x‖ ^ 2) ≤
        (partnerAngularMoment K γ w).toReal * (∫ x, P x) + A * (∫ x, R x)

/-- The coercive profile estimate on the paper's spatial torus. -/
theorem exists_adjoint_diagonal_profile_estimate {K : CollisionKernel 3}
    {s γ w : ℝ} (hK : AMSYKernel K s γ)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w) :
    Nonempty (AdjointDiagonalProfileEstimate K s γ w hK.s_pos.le) := by
  obtain ⟨δ, α, β, A, hδ, hα, hβ, hA, hαeq, hdiag⟩ :=
    exists_integral_adjoint_collision_diagonal_profiles_le hK hw
  exact ⟨⟨δ, α, β, A, hδ, hα, hαeq, hβ, hA, hdiag (X := Position) volume⟩⟩

/-- The real realization of an almost everywhere real frozen velocity field. -/
def realFrozenSlice {s w : ℝ} (F : PhaseL2 s w) (x : Position) : Hᵣ s w := by
  classical
  exact if h : (F x).toDistribution.IsReal then ⟨F x, h⟩ else 0

theorem realFrozenSlice_eq_of_isReal {s w : ℝ} (F : PhaseL2 s w) {x : Position}
    (hx : (F x).toDistribution.IsReal) : (realFrozenSlice F x : H s w 2) = F x := by
  classical
  simp only [realFrozenSlice, dif_pos hx]

/-- An almost everywhere closure condition for real Sobolev representatives
transfers to the chosen frozen slices. -/
theorem ae_realFrozenSlice_mem_closure {s d : ℝ} (F : PhaseL2 s d)
    (hF : ∀ᵐ x : Position ∂volume, (F x).toDistribution.IsReal)
    (A : Position → Set (Hᵣ s d))
    (hA : ∀ᵐ x : Position ∂volume, ∃ z : Hᵣ s d,
      (z : H s d 2) = F x ∧ z ∈ closure (A x)) :
    ∀ᵐ x : Position ∂volume, realFrozenSlice F x ∈ closure (A x) := by
  filter_upwards [hF, hA] with x hx ⟨z, hz, hzA⟩
  have he : realFrozenSlice F x = z :=
    Subtype.ext ((realFrozenSlice_eq_of_isReal F hx).trans hz.symm)
  exact he.symm ▸ hzA

private theorem toDistribution_inclusion_real {s t k l : ℝ} {m₀ : ℝ≥0}
    {U : PhaseSobolev t m₀ l} (hU : U.IsReal) (hs : s ≤ t) (hk : k ≤ l) :
    (PhaseSobolev.inclusion hs hk U).IsReal := by
  intro a
  filter_upwards [U.toDistribution_derivative_inclusion hs hk a, hU a] with x hx hRx
  rwa [hx]

private theorem HasSchwartzTopCoeffs.of_inclusion {s t k l : ℝ} {m₀ : ℝ≥0}
    {U : PhaseSobolev t m₀ l} {P : Λ → S} (hP : HasSchwartzTopCoeffs U P)
    (hs : s ≤ t) (hk : k ≤ l) :
    HasSchwartzTopCoeffs (PhaseSobolev.inclusion hs hk U) P := by
  intro n
  rw [PhaseSobolev.toDistribution_coeff_inclusion]
  exact hP n

private theorem ae_second_diagonal_realFrozenSlice {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ B : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < k - 2 * (m₀ : ℝ)) :
    let w := k - 2 * (m₀ : ℝ)
    let d := w + γ / 2
    let e := d + 2 * s
    ∀ (Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ),
      (∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K w f g h) →
      ∀ (g : PhaseSobolev 0 m₀ k) (G U : PhaseSobolev s m₀ (k + γ / 2)),
        g.SameFunction G → G.IsReal → U.IsReal → ∀ (D : Finset Λ) (P : Λ → S),
          HasSchwartzTopCoeffs U P → (∀ n ∉ D, P n = 0) → ∀ ij : Second,
        let j : SpatialDerivative := some (.inr ij)
        let μ := stdMaxwellianPowerRealSchwartz 3 1 one_pos
        let M := J s d μ
        let F := adjointFrozenPhase G + maxwellianPhaseAt s d
        let u (x : Position) := realFrozenSlice (adjointFrozenPhase G) x
        let z (x : Position) := finiteSchwartzField D (fun n => j.symbol n • P n) x
        let f (x : Position) := (z x).postcompCLM Complex.reCLM
        let φ (x : Position) := cS (weightedSchwartzCLM w (weightedSchwartzCLM w (f x)))
        let v (x : Position) := WeightedBesselPotentialSpace.inclusion ℂ hs₀.le
          (↑(M + u x) : H s d 2)
        (fun x => (Q (F x) (WeightedBesselPotentialSpace.ofSchwartz (z x))
          (WeightedBesselPotentialSpace.ofSchwartz (z x))).re) =ᵐ[volume]
          (fun x : Position => (weakCollision K (fun z => (velocityRepresentative (v x) z).re)
            (f x) (φ x)).re) := by
  intro w d e Q hQ g G U hg hG hU D P hP hD ij j μ M F u z f φ v
  have hM : ∀ᵐ x : Position ∂volume, maxwellianPhaseAt s d x = (M : H s d 2) :=
    (memLp_const (M : H s d 2)).coeFn_toLp
  have hRep := ae_second_adjoint_diagonal_eq_weak hK hfwd hk hs₀ hs hγ hγ₁ hkin hw
    Q hQ g G U hg hG hU D P hP hD ij
  have hd : 9 / 2 < d := by dsimp [d, w]; linarith
  obtain ⟨J₀, hJ₀⟩ := exists_weighted_velocity_moment d hd
  filter_upwards [hRep, adjointFrozenPhase_isReal G hG, hM,
    Lp.coeFn_add (adjointFrozenPhase G) (maxwellianPhaseAt s d),
    ae_adjointFrozen_density_representation hs₀.le g G hg hG] with x hR hx hM' hAdd hDensity
  have h : v x = WeightedBesselPotentialSpace.inclusion ℂ hs₀.le (F x) := by
    dsimp only [v, F]
    rw [hAdd, Pi.add_apply, hM', add_comm]
    exact congrArg (WeightedBesselPotentialSpace.inclusion ℂ hs₀.le)
      (congrArg (· + (M : H s d 2)) (realFrozenSlice_eq_of_isReal (adjointFrozenPhase G) hx))
  let F₀ := WeightedBesselPotentialSpace.inclusion ℂ hs₀.le (F x)
  have hF₀ : MemLp (fun z => bracket z ^ (3 : ℕ) * (velocityRepresentative F₀ z).re) 1 volume :=
    (Lp.memLp (J₀ F₀)).ae_eq (hJ₀ F₀)
  have hrew := weakCollision_congr_weighted_moments hK hk hs hγ.le hγ₁ hkin
    hDensity Filter.EventuallyEq.rfl hF₀ (memLp_moment_schwartz (f x)) (φ x)
  change _ = (weakCollision K (fun z => (velocityRepresentative (v x) z).re) (f x) (φ x)).re
  rw [h, hrew]
  exact congrArg Complex.re hR

private theorem integral_sq_eq_of_profile_norm {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {p : X → ℝ} {a : ℝ} (hp : MemLp p 2 ν) (h0 : ∀ x, 0 ≤ p x)
    (ha : (eLpNorm p 2 ν).toReal = a) :
    (∫ x, p x ^ 2 ∂ν) = a ^ 2 := by
  have he := L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two hp
  rw [ha] at he
  simpa only [Real.norm_of_nonneg, h0] using he

/-- The weighted Lebesgue and Sobolev profiles of a smooth adjoint
test are the corresponding phase-space norms. -/
theorem adjoint_test_profiles {s γ k : ℝ} {m₀ : ℝ≥0} (hs₀ : 0 ≤ s)
    (h : PhaseSobolev 0 m₀ k) (U : PhaseSobolev s m₀ (k + γ / 2)) (hh : h.SameFunction U)
    (hU : U.IsReal) (D : Finset Λ) (P : Λ → S) (hP : HasSchwartzTopCoeffs U P)
    (hD : ∀ n ∉ D, P n = 0) (j : SpatialDerivative) :
    let w := derivativeWeight m₀ k j
    let d := w + γ / 2
    let f (x : Position) := (finiteSchwartzField D (fun n => j.symbol n • P n) x)
      |>.postcompCLM Complex.reCLM
    let U₀ := PhaseSobolev.inclusion hs₀ le_rfl U
    let q (x : Position) : H s (γ / 2) 2 :=
      WeightedBesselPotentialSpace.ofSchwartz (cS (weightedSchwartzCLM w (f x)))
    let Y (x : Position) := n[w,2,f x]
    let W (x : Position) := n[d,2,f x]
    MemLp Y 2 volume ∧ (eLpNorm Y 2 volume).toReal = ‖h.derivative j‖ ∧
      MemLp W 2 volume ∧ (eLpNorm W 2 volume).toReal = ‖U₀.derivative j‖ ∧
      Integrable (fun x => ‖q x‖ ^ 2) ∧ (∫ x, ‖q x‖ ^ 2) = ‖U.derivative j‖ ^ 2 := by
  intro w d f U₀ q Y W
  have hj' : derivativeWeight m₀ (k + γ / 2) j = d := by
    unfold d w derivativeWeight
    ring
  have hP₀ : HasSchwartzTopCoeffs U₀ P := hP.of_inclusion hs₀ le_rfl
  have hPh : HasSchwartzTopCoeffs h P := fun n => (hh n).trans (hP n)
  have hhR : h.IsReal := by
    intro a
    filter_upwards [hU a, hh.ae_derivative_toDistribution_eq a] with x hx he
    exact he.symm ▸ hx
  obtain ⟨hY, hYn⟩ := h.memLp_finiteSchwartz_weighted_two_profile hhR j D hPh hD
  obtain ⟨hW, hWn⟩ := U₀.memLp_finiteSchwartz_weighted_two_profile
    (toDistribution_inclusion_real hU hs₀ le_rfl) j D hP₀ hD
  rw [hj'] at hW
  nth_rw 1 [hj'] at hWn
  have hq : (fun x => ‖q x‖) =ᵐ[volume] (fun x => ‖U.derivative j x‖) := by
    exact U.ae_weightedSchwartz_dissipation_norm_eq hU j D hP hD
  have hqi : Integrable (fun x => ‖q x‖ ^ 2) :=
    ((memLp_two_iff_integrable_sq (Lp.memLp (U.derivative j)).norm.aestronglyMeasurable).mp
      (Lp.memLp (U.derivative j)).norm).congr (hq.symm.mono fun _ hx => congrArg (· ^ 2) hx)
  refine ⟨hY, hYn, hW, hWn, hqi, ?_⟩
  exact U.integral_weightedSchwartz_dissipation_eq hU j D hP hD

private theorem second_diagonal_rate_le {X P R A₀ B L M₀ M₁ Y W : ℝ}
    (hA₀ : 0 ≤ A₀) (hB : 0 ≤ B) (hL : 0 ≤ L) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hY : 0 ≤ Y) (hW : 0 ≤ W)
    (hX : X ≤ B * P + A₀ * R) (hP : P ≤ L * M₁ * Y * W) (hR : R ≤ (1 + L * M₀) * Y ^ 2) :
    let A := A₀ * (1 + L) + B * L
    X ≤ A * (1 + M₀) * Y ^ 2 + A * M₁ * Y * W := by
  intro A
  have hA1 : B * L ≤ A := le_add_of_nonneg_left (by positivity)
  have hA2 : A₀ * (1 + L * M₀) ≤ A * (1 + M₀) := by
    dsimp [A]
    nlinarith only [mul_nonneg hA₀ hL, mul_nonneg hB hL,
      mul_nonneg (mul_nonneg hB hL) hM₀, mul_nonneg hA₀ hM₀]
  nlinarith only [hX, mul_le_mul_of_nonneg_left hP hB, mul_le_mul_of_nonneg_left hR hA₀,
    mul_le_mul_of_nonneg_right hA1 (mul_nonneg (mul_nonneg hM₁ hY) hW),
    mul_le_mul_of_nonneg_right hA2 (sq_nonneg Y)]

private theorem second_diagonal_test_profiles {s γ k : ℝ} {m₀ : ℝ≥0} (hs₀ : 0 ≤ s)
    (h : PhaseSobolev 0 m₀ k) (U : PhaseSobolev s m₀ (k + γ / 2)) (hh : h.SameFunction U)
    (hU : U.IsReal) (D : Finset Λ) (P : Λ → S) (hP : HasSchwartzTopCoeffs U P)
    (hD : ∀ n ∉ D, P n = 0) (ij : Second) :
    let j : SpatialDerivative := some (.inr ij)
    let w := k - 2 * (m₀ : ℝ)
    let d := w + γ / 2
    let f (x : Position) := (finiteSchwartzField D (fun n => j.symbol n • P n) x)
      |>.postcompCLM Complex.reCLM
    let U₀ := PhaseSobolev.inclusion hs₀ le_rfl U
    let q (x : Position) : H s (γ / 2) 2 :=
      WeightedBesselPotentialSpace.ofSchwartz (cS (weightedSchwartzCLM w (f x)))
    let Y (x : Position) := n[w,2,f x]
    let W (x : Position) := n[d,2,f x]
    MemLp Y 2 volume ∧ (eLpNorm Y 2 volume).toReal = ‖h.derivative j‖ ∧
      MemLp W 2 volume ∧ (eLpNorm W 2 volume).toReal = ‖U₀.derivative j‖ ∧
      Integrable (fun x => ‖q x‖ ^ 2) ∧ (∫ x, ‖q x‖ ^ 2) = ‖U.derivative j‖ ^ 2 := by
  intro j w d f U₀ q Y W
  have hw : derivativeWeight m₀ k j = w := by
    simp [j, w, derivativeWeight, SpatialDerivative.order, mul_comm]
  simpa only [hw] using adjoint_test_profiles hs₀ h U hh hU D P hP hD j

private theorem integral_second_diagonal_of_profiles {K : CollisionKernel 3}
    {s γ w : ℝ} {hs : 0 ≤ s} (diag : AdjointDiagonalProfileEstimate K s γ w hs)
    (u : Position → Hᵣ s (w + γ / 2)) (f : Position → 𝓢(V, ℝ))
    {M₀ M₁ L Y W T : ℝ} (hL : 0 ≤ L) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hY₀ : 0 ≤ Y) (hW₀ : 0 ≤ W) :
    let d := w + γ / 2
    let μ := J s d (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    let q (x : Position) : H s (γ / 2) 2 :=
      WeightedBesselPotentialSpace.ofSchwartz (cS (weightedSchwartzCLM w (f x)))
    let E (x : Position) := (weakCollision K
      (fun z => (velocityRepresentative
        (WeightedBesselPotentialSpace.inclusion ℂ hs (↑(μ + u x) : H s d 2)) z).re)
      (f x) (cS (weightedSchwartzCLM w (weightedSchwartzCLM w (f x))))).re
    let P (x : Position) := n[γ,1,f x] * M₁ * n[d,2,f x]
    let R (x : Position) := n[w,2,f x] ^ 2 + n[1 + γ,1,f x] * M₀ * n[w,2,f x]
    let A := diag.A * (1 + L) + (partnerAngularMoment K γ w).toReal * L
    (∀ᵐ x ∂volume, u x ∈ closure (J s d '' {g : 𝓢(V, ℝ) |
      (∀ v, 0 ≤ stdMaxwellian 3 v + g v) ∧
        n[3 + γ + 2 * s,1,g] ≤ diag.δ ∧ n[w,2,g] ≤ M₀ ∧ n[d,2,g] ≤ M₁})) →
    Integrable E → Integrable (fun x => ‖q x‖ ^ 2) →
    (∫ x, ‖q x‖ ^ 2) = T ^ 2 →
    MemLp (fun x => n[w,2,f x]) 2 volume → MemLp (fun x => n[d,2,f x]) 2 volume →
    (eLpNorm (fun x => n[w,2,f x]) 2 volume).toReal = Y →
    (eLpNorm (fun x => n[d,2,f x]) 2 volume).toReal = W →
    Integrable P → Integrable R →
    (∫ x, P x) ≤ L * M₁ * Y * W →
    (∫ x, R x) ≤ (1 + L * M₀) * (∫ x, n[w,2,f x] ^ 2) →
    (∫ x, E x) + diag.α * W ^ 2 + diag.β * T ^ 2 ≤
      A * (1 + M₀) * Y ^ 2 + A * M₁ * Y * W := by
  intro d μ q E P R A hcl hEi hqi hq₂ hY hW hYn hWn hPi hRi hPb hRb
  have hY₂ := integral_sq_eq_of_profile_norm hY (fun _ => ENNReal.toReal_nonneg) hYn
  have hW₂ := integral_sq_eq_of_profile_norm hW (fun _ => ENNReal.toReal_nonneg) hWn
  have hwI := (memLp_two_iff_integrable_sq hW.aestronglyMeasurable).mp hW
  have hbnd := diag.estimate u f (fun _ => M₀) (fun _ => M₁) hcl hEi hwI hqi hPi hRi
  change (∫ x, E x) + diag.α * (∫ x, n[d,2,f x] ^ 2) + diag.β * (∫ x, ‖q x‖ ^ 2) ≤ _ at hbnd
  rw [hW₂, hq₂] at hbnd
  rw [hY₂] at hRb
  exact second_diagonal_rate_le diag.error_pos.le ENNReal.toReal_nonneg hL hM₀ hM₁
    hY₀ hW₀ hbnd hPb hRb

private def SecondDiagonalFiniteTest (K : CollisionKernel 3)
    {s : ℝ} (hs₀ : 0 ≤ s) (γ k : ℝ) (m₀ : ℝ≥0) (L : ℝ) : Prop :=
  let w := k - 2 * (m₀ : ℝ)
  let d := w + γ / 2
  ∀ (diag : AdjointDiagonalProfileEstimate K s γ w hs₀)
    (u : Position → Hᵣ s d) (h : PhaseSobolev 0 m₀ k) (U : PhaseSobolev s m₀ (k + γ / 2)),
      h.SameFunction U → U.IsReal → ∀ (D : Finset Λ) (P : Λ → S),
      HasSchwartzTopCoeffs U P → (∀ n ∉ D, P n = 0) →
      ∀ (ij : Second) {M₀ M₁ : ℝ}, 0 ≤ M₀ → 0 ≤ M₁ →
      let j : SpatialDerivative := some (.inr ij)
      let f (x : Position) := (finiteSchwartzField D (fun n => j.symbol n • P n) x)
        |>.postcompCLM Complex.reCLM
      let μ := J s d (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
      let E (x : Position) := (weakCollision K
        (fun z => (velocityRepresentative
          (WeightedBesselPotentialSpace.inclusion ℂ hs₀ (↑(μ + u x) : H s d 2)) z).re)
        (f x) (cS (weightedSchwartzCLM w (weightedSchwartzCLM w (f x))))).re
      let A := diag.A * (1 + L) + (partnerAngularMoment K γ w).toReal * L
      let U₀ := PhaseSobolev.inclusion hs₀ le_rfl U
      (∀ᵐ x ∂volume, u x ∈ closure (J s d '' {g : 𝓢(V, ℝ) |
        (∀ v, 0 ≤ stdMaxwellian 3 v + g v) ∧
          n[3 + γ + 2 * s,1,g] ≤ diag.δ ∧ n[w,2,g] ≤ M₀ ∧ n[d,2,g] ≤ M₁})) →
      Integrable E →
      (∫ x, E x) + diag.α * ‖U₀.derivative j‖ ^ 2 + diag.β * ‖U.derivative j‖ ^ 2 ≤
        A * (1 + M₀) * ‖h.derivative j‖ ^ 2 + A * M₁ * ‖h.derivative j‖ * ‖U₀.derivative j‖

private theorem second_diagonal_finite_test_le {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ : ℝ≥0} (hs₀ : 0 ≤ s) (hw : 5 / 2 + γ < k - 2 * (m₀ : ℝ)) :
    ∃ L : ℝ, 0 ≤ L ∧ SecondDiagonalFiniteTest K hs₀ γ k m₀ L := by
  obtain ⟨L, hL, herr⟩ := exists_integral_diagonal_errors_of_bounded_background hw
  refine ⟨L, hL, ?_⟩
  unfold SecondDiagonalFiniteTest
  intro w d diag u h U hh hU D P hP hD ij M₀ M₁ hM₀ hM₁ j f μ E A U₀ hcl hEi
  obtain ⟨hY, hYn, hW, hWn, hqi, hq₂⟩ :=
    second_diagonal_test_profiles hs₀ h U hh hU D P hP hD ij
  have hfin : ∀ᵐ x : Position ∂volume, N[w,2,f x] ≠ ⊤ :=
    ae_of_all _ fun x => weightedSchwartz_eLpNorm_ne_top _ _ (f x)
  have hf : Measurable (Function.uncurry (fun x v => f x v)) :=
    measurable_uncurry_real_finiteSchwartzField D (fun n => j.symbol n • P n)
  obtain ⟨hPi, hRi, hPb, hRb⟩ := herr (X := Position) volume
    (fun x (v : V) => f x v) hM₀ hM₁ hf hY hW hfin
  rw [hYn, hWn] at hPb
  exact integral_second_diagonal_of_profiles diag u f hL hM₀ hM₁
    (norm_nonneg (h.derivative j)) (norm_nonneg (U₀.derivative j))
    hcl hEi hqi hq₂ hY hW hYn hWn hPi hRi hPb hRb

/-- The continuous collision form used for one diagonal component. -/
abbrev AdjointDiagonalForm (s γ w : ℝ) :=
  H s (w + γ / 2) 2 →L[ℝ] H s (w + γ / 2 + 2 * s) 2 →L[ℝ] H s (w + γ / 2) 2 →L[ℝ] ℂ

/-- The spatially integrated smooth diagonal pairing, before subtracting
the commutators where a spatial derivative falls on the background. -/
def adjointDiagonalIntegral {s γ w : ℝ} (Q : AdjointDiagonalForm s γ w)
    (F : PhaseL2 s (w + γ / 2)) (D : Finset Λ) (P : Λ → S) : ℝ :=
  ∫ x : Position, (Q (F x) (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D P x))
    (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D P x))).re

/-- The second-derivative diagonal form on the Fourier coefficients of a test. -/
def adjointSecondDiagonalIntegral {s γ k : ℝ} {m₀ : ℝ≥0}
    (Q : AdjointDiagonalForm s γ (k - 2 * (m₀ : ℝ)))
    (G : PhaseSobolev s m₀ (k + γ / 2)) (D : Finset Λ) (P : Λ → S) (ij : Second) : ℝ :=
  adjointDiagonalIntegral Q (adjointFrozenPhase G + maxwellianPhaseAt _ _) D
    (fun n => SpatialDerivative.symbol (some (.inr ij)) n • P n)

/-- The integrated second-derivative diagonal bound in the energy,
weighted Lebesgue and fractional Sobolev norms of the smooth test. -/
def AdjointSecondDiagonalBound (K : CollisionKernel 3) {s : ℝ} (hs₀ : 0 ≤ s)
    (γ k : ℝ) (m₀ : ℝ≥0) (δ α β A : ℝ) : Prop :=
  let w := k - 2 * (m₀ : ℝ)
    ∀ (Q : AdjointDiagonalForm s γ w),
        (∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
          (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
            weightedCollisionFourierTest K w f g h) →
        ∀ (g h : PhaseSobolev 0 m₀ k) (G U : PhaseSobolev s m₀ (k + γ / 2)),
          g.SameFunction G → h.SameFunction U → G.IsReal → U.IsReal →
          g.HasNonnegativeDensity → ∀ (D : Finset Λ) (P : Λ → S),
          HasSchwartzTopCoeffs U P → (∀ n ∉ D, P n = 0) →
          ∀ {M₀ M₁ : ℝ}, 0 ≤ M₀ → 0 ≤ M₁ →
          (∀ᵐ x : Position ∂volume, n[3 + γ + 2 * s,1,g.perturbation x] < δ ∧
            n[w,2,g.perturbation x] < M₀ ∧ n[w + γ / 2,2,g.perturbation x] < M₁) →
          ∀ ij : Second, let j : SpatialDerivative := some (.inr ij)
          adjointSecondDiagonalIntegral Q G D P ij +
            α * ‖(PhaseSobolev.inclusion hs₀ le_rfl U).derivative j‖ ^ 2 +
            β * ‖U.derivative j‖ ^ 2 ≤ A * (1 + M₀) * ‖h.derivative j‖ ^ 2 +
              A * M₁ * ‖h.derivative j‖ * ‖(PhaseSobolev.inclusion hs₀ le_rfl U).derivative j‖

/-- Each second-derivative diagonal bound is expressed in the energy,
weighted order-zero dissipation and fractional phase Sobolev field norms. -/
theorem exists_integral_adjoint_second_diagonal_le {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ : ℝ≥0} (hK : AMSYKernel K s γ)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ)) :
    ∃ δ α β A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < β ∧ 0 < A ∧ α = angularCosineLoss K 2 / 16 ∧
      AdjointSecondDiagonalBound K hK.s_pos.le γ k m₀ δ α β A := by
  obtain ⟨⟨_, hKt⟩, hfwd, hk, hkin, hs₀, hs, hγ, hγ₁, ⟨_, _, _, _, _, _, _⟩⟩ := id hK
  let w := k - 2 * (m₀ : ℝ)
  let d := w + γ / 2
  obtain ⟨diag⟩ := exists_adjoint_diagonal_profile_estimate hK hw
  let δ := diag.δ
  let α := diag.α
  let β := diag.β
  let A₀ := diag.A
  have hw₀ : 9 / 2 < w := by dsimp [w]; linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hw' : 5 / 2 + γ < w := by dsimp [w]; linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  obtain ⟨L, hL, herr⟩ := second_diagonal_finite_test_le (K := K) hs₀.le hw'
  let B₀ := (partnerAngularMoment K γ w).toReal
  let A := A₀ * (1 + L) + B₀ * L
  have hB₀ : 0 ≤ B₀ := ENNReal.toReal_nonneg
  refine ⟨δ, α, β, A, diag.smallness_pos, diag.velocity_pos, diag.fractional_pos,
    by have := diag.error_pos; positivity, diag.velocity_eq, ?_⟩
  unfold AdjointSecondDiagonalBound
  intro wLocal Q hQ g h G U hg hh hG hU hpos D P hP hD M₀ M₁ hM₀ hM₁ hprofile ij j
  let F := adjointFrozenPhase G + maxwellianPhaseAt s d
  let z (x : Position) := finiteSchwartzField D (fun n => j.symbol n • P n) x
  let u (x : Position) := realFrozenSlice (adjointFrozenPhase G) x
  let f (x : Position) := (z x).postcompCLM Complex.reCLM
  let μ := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  let M := J s d μ
  let v (x : Position) := WeightedBesselPotentialSpace.inclusion ℂ hs₀.le (↑(M + u x) : H s d 2)
  let φ (x : Position) := cS (weightedSchwartzCLM w (weightedSchwartzCLM w (f x)))
  let E (x : Position) := (weakCollision K (fun z => (velocityRepresentative (v x) z).re)
    (f x) (φ x)).re
  have hclass := ae_adjointFrozenPhase_mem_coercivity_class hs₀.le hs hγ.le hw g G hg hG hpos
    (fun _ => M₀) (fun _ => M₁) hprofile
  have hcl := ae_realFrozenSlice_mem_closure (adjointFrozenPhase G)
    (adjointFrozenPhase_isReal G hG) _ hclass
  have hE := ae_second_diagonal_realFrozenSlice hKt hfwd hk hkin hs₀ hs hγ hγ₁ hw₀
    Q hQ g G U hg hG hU D P hP hD ij
  have hI : Integrable (fun x => Q (F x) (WeightedBesselPotentialSpace.ofSchwartz (z x))
      (WeightedBesselPotentialSpace.ofSchwartz (z x))) :=
    (integrable_and_integral_adjoint_collision_finite_tests hKt hfwd hs₀ hs hγ
      (le_of_lt (by linarith : 0 < w)) hkin Q hQ F D D
      (fun n => j.symbol n • P n) (fun n => j.symbol n • P n)).1
  have hEi : Integrable E := hI.re.congr hE
  have hb := herr diag u h U hh hU D P hP hD ij hM₀ hM₁ hcl hEi
  change (∫ x, E x) + _ + _ ≤ _ at hb
  unfold adjointSecondDiagonalIntegral adjointDiagonalIntegral
  rwa [← integral_congr_ae hE] at hb

end KineticTheory.Boltzmann.AMSY
end

end

section

/-! ## The zeroth spatial derivative in the smooth adjoint estimate -/

open MeasureTheory PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "V" => Vel 3
local notation "H" => WeightedBesselPotentialSpace V ℂ
local notation "S" => 𝓢(V, ℂ)
local notation "Λ" => (Fin 3 → ℤ)

private def adjointTopVelocityInclusion (s γ k : ℝ) (m₀ : ℝ≥0) :
    H s (derivativeWeight m₀ (k + γ / 2) none) 2 →L[ℂ] H s (k + γ / 2) 2 :=
  spatialCollisionWeakInclusion le_rfl (by simp [derivativeWeight, SpatialDerivative.order])

/-- The top Sobolev velocity component of the frozen perturbation. -/
def adjointTopPhase {s γ k : ℝ} {m₀ : ℝ≥0} (G : PhaseSobolev s m₀ (k + γ / 2)) :
    PhaseL2 s (k + γ / 2) :=
  (adjointTopVelocityInclusion s γ k m₀).compLpL 2 volume (G.derivative none)

theorem adjointTopPhase_toDistribution {s γ k : ℝ} {m₀ : ℝ≥0}
    (G : PhaseSobolev s m₀ (k + γ / 2)) :
    ∀ᵐ x : Position ∂volume, ((adjointTopPhase G) x).toDistribution =
      (G.derivative none x).toDistribution := by
  let J := adjointTopVelocityInclusion s γ k m₀
  filter_upwards [J.coeFn_compLpL (G.derivative none)] with x hx
  change ((J.compLpL 2 volume (G.derivative none)) x).toDistribution = _
  rw [hx]
  exact toDistribution_spatialCollisionWeakInclusion _ _ _

private theorem adjointTop_density_distributions {s γ k : ℝ} {m₀ : ℝ≥0}
    {g : PhaseSobolev 0 m₀ k} {G : PhaseSobolev s m₀ (k + γ / 2)}
    (hg : g.SameFunction G) (hG : G.IsReal) :
    let p := g.derivative none + maxwellianPhase (derivativeWeight m₀ k none)
    let F := adjointTopPhase G + maxwellianPhaseAt s (k + γ / 2)
    (∀ᵐ x : Position ∂volume, (p x).toDistribution = (F x).toDistribution) ∧
      (∀ᵐ x : Position ∂volume, (F x).toDistribution.IsReal) := by
  intro p F
  have hp := ae_toDistribution_add_maxwellianPhaseAt (g.derivative none)
  have hF := ae_toDistribution_add_maxwellianPhaseAt (adjointTopPhase G)
  refine ⟨?_, ?_⟩
  · filter_upwards [hp, hF, adjointTopPhase_toDistribution G,
      hg.ae_derivative_toDistribution_eq none] with x hpx hFx hdx hgx
    change (p x).toDistribution = _ at hpx
    change (F x).toDistribution = _ at hFx
    rw [hpx, hFx, hdx, hgx]
  · filter_upwards [hF, adjointTopPhase_toDistribution G, hG none] with x hFx hdx hx
    change (F x).toDistribution = _ at hFx
    rw [hFx, hdx]
    apply hx.add
    refine (TemperedDistribution.isReal_toTemperedDistribution_iff
      ((stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM
        Complex.ofRealCLM).hasTemperateGrowth).mpr ?_
    intro v
    simp [SchwartzMap.postcompCLM_apply]

/-- The zeroth collision moment sum has the undifferentiated diagonal
form, with the full frozen density, in the smooth adjoint equation. -/
theorem sum_top_adjoint_collisionMoment_eq {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ C : ℝ≥0} (hK : HasAngularTailBound K s C)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < k) :
    let d := k + γ / 2
    let e := d + 2 * s
    ∀ (Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ),
      (∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K k f g h) →
      ∀ (g h : PhaseSobolev 0 m₀ k) (G U : PhaseSobolev s m₀ (k + γ / 2)),
        g.SameFunction G → h.SameFunction U → G.IsReal → U.IsReal →
        ∀ (D : Finset Λ) (P : Λ → S), HasSchwartzTopCoeffs U P → (∀ n ∉ D, P n = 0) →
        let p := g.derivative none + maxwellianPhase (derivativeWeight m₀ k none)
        let F := adjointTopPhase G + maxwellianPhaseAt s d
        (∑ n ∈ D, collisionMoment K n (adjointComponentTest m₀ k none n (P n))
          (fun x v => (velocityRepresentative (p x) v).re) h.perturbation) =
          ∫ x : Position, Q (F x)
            (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D P x))
            (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D P x)) := by
  intro d e Q hQ g h G U hg hh hG hU D P hP hD p F
  obtain ⟨hp, hF⟩ := adjointTop_density_distributions hg hG
  have hnone (x : Position) :
      finiteSchwartzField D (fun n => SpatialDerivative.symbol none n • P n) x =
        finiteSchwartzField D P x := by simp only [SpatialDerivative.symbol, one_smul]
  have hf := (U.ae_real_finiteSchwartzField hU none D hP hD).mono (fun x hx => by
    simpa only [hnone x] using hx)
  have hq : ∀ᵐ x : Position ∂volume,
      (h.derivative none x).toDistribution = (finiteSchwartzField D P x : 𝓢'(V, ℂ)) := by
    filter_upwards [hh.ae_derivative_toDistribution_eq none,
      U.ae_derivative_finiteSchwartzField none D hP hD] with x hx hy
    rw [hx, hy, hnone, WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
  have hr : 9 / 2 < derivativeWeight m₀ k none := by
    simpa only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero]
      using hw
  have hd : 9 / 2 < d := by dsimp [d]; linarith
  have he : k = derivativeWeight m₀ k none := by simp [derivativeWeight, SpatialDerivative.order]
  have hk₀ : 0 ≤ k := by linarith
  have hb := sum_adjointComponent_collisionMoment_eq hK hfwd hk hs₀ hs hγ hγ₁ hs₀.le hr hd
    hk₀ hkin Q hQ p (h.derivative none) F none he D P hF hp hq hf
  simp only [SpatialDerivative.symbol, norm_one, one_pow, Complex.ofReal_one, one_smul] at hb
  exact hb

/-- The top diagonal form and the physical weak pairing agree at
almost every spatial position. -/
theorem ae_top_adjoint_diagonal_eq_weak {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ C : ℝ≥0} (hK : HasAngularTailBound K s C)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < k) :
    let d := k + γ / 2
    let e := d + 2 * s
    ∀ (Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ),
      (∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K k f g h) →
      ∀ (g : PhaseSobolev 0 m₀ k) (G U : PhaseSobolev s m₀ (k + γ / 2)),
        g.SameFunction G → G.IsReal → U.IsReal →
        ∀ (D : Finset Λ) (P : Λ → S), HasSchwartzTopCoeffs U P → (∀ n ∉ D, P n = 0) →
        let F := adjointTopPhase G + maxwellianPhaseAt s d
        let f (x : Position) := finiteSchwartzField D P x
        let z (x : Position) := (f x).postcompCLM Complex.reCLM
        let φ (x : Position) := (weightedSchwartzCLM k (weightedSchwartzCLM k (z x)))
          |>.postcompCLM Complex.ofRealCLM
        (fun x : Position => Q (F x) (WeightedBesselPotentialSpace.ofSchwartz (f x))
          (WeightedBesselPotentialSpace.ofSchwartz (f x))) =ᵐ[volume]
          (fun x : Position => weakCollision K (g.density x) (z x) (φ x)) := by
  intro d e Q hQ g G U hg hG hU D P hP hD F f z φ
  obtain ⟨hFdist, hF⟩ := adjointTop_density_distributions hg hG
  let p := g.derivative none + maxwellianPhase (derivativeWeight m₀ k none)
  let F₀ (x : Position) := WeightedBesselPotentialSpace.inclusion ℂ hs₀.le (F x)
  have hf := U.ae_real_finiteSchwartzField hU none D hP hD
  simp only [SpatialDerivative.symbol, one_smul] at hf
  have hd : 9 / 2 < d := by dsimp [d]; linarith
  have hp := ae_velocityRepresentative_add_maxwellianPhase
    (derivativeWeight m₀ k none) (g.derivative none)
  filter_upwards [hp, hFdist, hF, hf] with x hx hdist hre hfx
  have hDist : (p x).toDistribution = (F₀ x).toDistribution :=
    hdist.trans (WeightedBesselPotentialSpace.toDistribution_inclusion hs₀.le (F x)).symm
  have hR : (fun v => (velocityRepresentative (F₀ x) v).re) =ᵐ[volume] g.density x := by
    filter_upwards [velocityRepresentative_congr (p x) (F₀ x) hDist, hx] with v hv hgv
    exact (congrArg Complex.re hv).symm.trans hgv
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment d hd
  have hfz : (z x).postcompCLM Complex.ofRealCLM = f x := by
    ext v
    apply Complex.ext
    · simp [z, SchwartzMap.postcompCLM_apply]
    · simpa [z, SchwartzMap.postcompCLM_apply] using (hfx v).symm
  have hfQ (b : 𝓢(V, ℝ)) :
      Q ((WeightedBesselPotentialSpace.ofRealSchwartzₗ s d b :
          WeightedBesselPotentialSpace.realSubmodule V s d) : H s d 2)
        (WeightedBesselPotentialSpace.ofSchwartz (f x))
        (WeightedBesselPotentialSpace.ofSchwartz (f x)) =
        weakCollision K b (z x) (φ x) := by
    rw [← hfz]
    change Q (WeightedBesselPotentialSpace.ofSchwartz (b.postcompCLM Complex.ofRealCLM))
      (WeightedBesselPotentialSpace.ofSchwartz ((z x).postcompCLM Complex.ofRealCLM))
      (WeightedBesselPotentialSpace.ofSchwartz ((z x).postcompCLM Complex.ofRealCLM)) = _
    rw [hQ, weightedCollisionFourierTest_ofReal hK hfwd hs₀ hs hγ
      (le_of_lt (by linarith : 0 < k)) hkin]
  let T := (Q.flip (WeightedBesselPotentialSpace.ofSchwartz (f x))).flip
    (WeightedBesselPotentialSpace.ofSchwartz (f x))
  have he := continuousForm_eq_weakCollision_on_adjoint_tests hK hk hs hγ.le hγ₁ hkin
    hs₀.le hd (z x) (φ x) T hfQ ⟨F x, hre⟩
  exact he.trans (weakCollision_congr_weighted_moments hK hk hs hγ.le hγ₁ hkin
    hR Filter.EventuallyEq.rfl ((Lp.memLp (J (F₀ x))).ae_eq (hJ (F₀ x)))
    (memLp_moment_schwartz (z x)) (φ x))

end KineticTheory.Boltzmann.AMSY
end

end

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "V" => Vel 3
local notation "H" => WeightedBesselPotentialSpace V ℂ
local notation "J" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM
local notation "Λ" => (Fin 3 → ℤ)
local notation "S" => 𝓢(V, ℂ)
local notation "n[" w "," p "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume)

/-- The top Sobolev realization and the energy realization describe the same
real velocity distribution at almost every position. -/
theorem ae_adjointTopPhase_toDistribution_eq {s γ k : ℝ} {m₀ : ℝ≥0}
    {g : PhaseSobolev 0 m₀ k} {G : PhaseSobolev s m₀ (k + γ / 2)}
    (hg : g.SameFunction G) :
    ∀ᵐ x : Position ∂volume,
      (g.derivative none x).toDistribution = ((adjointTopPhase G) x).toDistribution := by
  filter_upwards [hg.ae_derivative_toDistribution_eq none,
    adjointTopPhase_toDistribution G] with x hx hG
  exact hx.trans hG.symm

theorem ae_adjointTopPhase_isReal {s γ k : ℝ} {m₀ : ℝ≥0}
    {G : PhaseSobolev s m₀ (k + γ / 2)} (hG : G.IsReal) :
    ∀ᵐ x : Position ∂volume, ((adjointTopPhase G) x).toDistribution.IsReal := by
  filter_upwards [adjointTopPhase_toDistribution G, hG none] with x hx hr
  exact hx.symm ▸ hr

private theorem ae_adjointTopDensity_eq_density {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs₀ : 0 ≤ s) {g : PhaseSobolev 0 m₀ k} {G : PhaseSobolev s m₀ (k + γ / 2)}
    (hg : g.SameFunction G) (hG : G.IsReal) :
    let d := k + γ / 2
    let μ := J s d (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    let u (x : Position) := realFrozenSlice (adjointTopPhase G) x
    let F (x : Position) :=
      WeightedBesselPotentialSpace.inclusion ℂ hs₀ (↑(μ + u x) : H s d 2)
    ∀ᵐ x : Position ∂volume,
      (fun v => (velocityRepresentative (F x) v).re) =ᵐ[volume] g.density x := by
  intro d μ u F
  let p := g.derivative none + maxwellianPhase (derivativeWeight m₀ k none)
  filter_upwards [ae_adjointTopPhase_toDistribution_eq hg,
    ae_adjointTopPhase_isReal hG, ae_toDistribution_add_maxwellianPhaseAt (g.derivative none),
    ae_velocityRepresentative_add_maxwellianPhase
      (derivativeWeight m₀ k none) (g.derivative none)] with x hx hRx hMx hrep
  have hF : (F x).toDistribution = (p x).toDistribution := by
    dsimp only [F]
    rw [WeightedBesselPotentialSpace.toDistribution_inclusion,
      show (p x).toDistribution = _ from hMx]
    change (μ.val + (u x).val).toDistribution = _
    rw [realFrozenSlice_eq_of_isReal (adjointTopPhase G) hRx, add_comm,
      WeightedBesselPotentialSpace.toDistribution_add, ← hx]
    rfl
  filter_upwards [velocityRepresentative_congr (F x) (p x) hF, hrep] with v hv hp
  exact (congrArg Complex.re hv).trans hp

private theorem ae_adjointTopDiagonal_realFrozenSlice {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ B : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hw : 9 / 2 < k)
    (Q : AdjointDiagonalForm s γ k)
    (hQ : ∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
      (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K k f g h)
    (g : PhaseSobolev 0 m₀ k) (G U : PhaseSobolev s m₀ (k + γ / 2))
    (hg : g.SameFunction G) (hG : G.IsReal) (hU : U.IsReal)
    (D : Finset Λ) (P : Λ → S) (hP : HasSchwartzTopCoeffs U P) (hD : ∀ n ∉ D, P n = 0) :
    let d := k + γ / 2
    let F := adjointTopPhase G + maxwellianPhaseAt s d
    let μ := J s d (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    let u (x : Position) := realFrozenSlice (adjointTopPhase G) x
    let v (x : Position) :=
      WeightedBesselPotentialSpace.inclusion ℂ hs₀.le (↑(μ + u x) : H s d 2)
    let z (x : Position) := finiteSchwartzField D P x
    let f (x : Position) := (z x).postcompCLM Complex.reCLM
    let φ (x : Position) := cS (weightedSchwartzCLM k (weightedSchwartzCLM k (f x)))
    (fun x : Position => (Q (F x) (WeightedBesselPotentialSpace.ofSchwartz (z x))
      (WeightedBesselPotentialSpace.ofSchwartz (z x))).re) =ᵐ[volume]
      (fun x : Position => (weakCollision K (fun v' => (velocityRepresentative (v x) v').re)
        (f x) (φ x)).re) := by
  intro d F μ u v z f φ
  have hd : 9 / 2 < d := by dsimp [d]; linarith
  obtain ⟨J₀, hJ₀⟩ := exists_weighted_velocity_moment d hd
  filter_upwards [ae_adjointTopDensity_eq_density hs₀.le hg hG,
    ae_top_adjoint_diagonal_eq_weak hK hfwd hk hs₀ hs hγ hγ₁ hkin hw
      Q hQ g G U hg hG hU D P hP hD] with x hDensity hEq
  have hF₀ : MemLp (fun z => bracket z ^ (3 : ℕ) * (velocityRepresentative (v x) z).re)
      1 volume := (Lp.memLp (J₀ (v x))).ae_eq (hJ₀ (v x))
  exact congrArg Complex.re (hEq.trans
    (weakCollision_congr_weighted_moments hK hk hs hγ.le hγ₁ hkin
      hDensity Filter.EventuallyEq.rfl hF₀ (memLp_moment_schwartz (f x)) (φ x)).symm)

private theorem top_diagonal_test_profiles {s γ k : ℝ} {m₀ : ℝ≥0} (hs₀ : 0 ≤ s)
    (h : PhaseSobolev 0 m₀ k) (U : PhaseSobolev s m₀ (k + γ / 2)) (hh : h.SameFunction U)
    (hU : U.IsReal) (D : Finset Λ) (P : Λ → S) (hP : HasSchwartzTopCoeffs U P)
    (hD : ∀ n ∉ D, P n = 0) :
    let f (x : Position) := (finiteSchwartzField D P x).postcompCLM Complex.reCLM
    let U₀ := PhaseSobolev.inclusion hs₀ le_rfl U
    let q (x : Position) : H s (γ / 2) 2 :=
      WeightedBesselPotentialSpace.ofSchwartz (cS (weightedSchwartzCLM k (f x)))
    let Y (x : Position) := n[k,2,f x]
    let W (x : Position) := n[k + γ / 2,2,f x]
    MemLp Y 2 volume ∧ (eLpNorm Y 2 volume).toReal = ‖h.derivative none‖ ∧
      MemLp W 2 volume ∧ (eLpNorm W 2 volume).toReal = ‖U₀.derivative none‖ ∧
      Integrable (fun x => ‖q x‖ ^ 2) ∧ (∫ x, ‖q x‖ ^ 2) = ‖U.derivative none‖ ^ 2 := by
  simpa only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero,
    SpatialDerivative.symbol, one_smul] using adjoint_test_profiles hs₀ h U hh hU D P hP hD none

/-- The undifferentiated adjoint diagonal estimate. Both background
velocity norms are allowed to vary in space with only square integrability. -/
def AdjointTopDiagonalBound (K : CollisionKernel 3) {s : ℝ} (hs₀ : 0 ≤ s)
    (γ k : ℝ) (m₀ : ℝ≥0) (δ α β A : ℝ) : Prop :=
  ∀ (Q : AdjointDiagonalForm s γ k),
    (∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
      (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K k f g h) →
    ∀ (g h : PhaseSobolev 0 m₀ k) (G U : PhaseSobolev s m₀ (k + γ / 2)),
      g.SameFunction G → h.SameFunction U → G.IsReal → U.IsReal → g.HasNonnegativeDensity →
      ∀ (D : Finset Λ) (P : Λ → S), HasSchwartzTopCoeffs U P → (∀ n ∉ D, P n = 0) →
      ∀ (M₀ M₁ : Position → ℝ), (∀ x, 0 ≤ M₀ x) → (∀ x, 0 ≤ M₁ x) →
      MemLp M₀ 2 volume → MemLp M₁ 2 volume →
      (∀ᵐ x : Position ∂volume, n[3 + γ + 2 * s,1,g.perturbation x] < δ ∧
        n[k,2,g.perturbation x] < M₀ x ∧ n[k + γ / 2,2,g.perturbation x] < M₁ x) →
      ∀ {M : ℝ}, 0 ≤ M →
      (∀ᵐ x : Position ∂volume,
        n[γ,1,(finiteSchwartzField D P x).postcompCLM Complex.reCLM] ≤ M ∧
        n[1 + γ,1,(finiteSchwartzField D P x).postcompCLM Complex.reCLM] ≤ M) →
      let U₀ := PhaseSobolev.inclusion hs₀ le_rfl U
      let F := adjointTopPhase G + maxwellianPhaseAt s (k + γ / 2)
      adjointDiagonalIntegral Q F D P + α * ‖U₀.derivative none‖ ^ 2 +
        β * ‖U.derivative none‖ ^ 2 ≤
          A * (‖h.derivative none‖ ^ 2 + M * (eLpNorm M₀ 2 volume).toReal * ‖h.derivative none‖ +
            M * (eLpNorm M₁ 2 volume).toReal * ‖U₀.derivative none‖)

private theorem top_diagonal_rate_le {X P R B A₀ a b c : ℝ}
    (hB : 0 ≤ B) (hA₀ : 0 ≤ A₀) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hX : X ≤ B * P + A₀ * R) (hP : P ≤ c) (hR : R ≤ a + b) :
    X ≤ (A₀ + B) * (a + b + c) := by
  nlinarith only [hX, mul_le_mul_of_nonneg_left hP hB, mul_le_mul_of_nonneg_left hR hA₀,
    mul_nonneg hA₀ hc, mul_nonneg hB ha, mul_nonneg hB hb]

private theorem integral_top_diagonal_of_profiles {K : CollisionKernel 3}
    {s γ k : ℝ} {hs₀ : 0 ≤ s} (diag : AdjointDiagonalProfileEstimate K s γ k hs₀)
    (u : Position → WeightedBesselPotentialSpace.realSubmodule V s (k + γ / 2))
    (f : Position → 𝓢(V, ℝ)) (M₀ M₁ : Position → ℝ)
    (hf : Measurable (Function.uncurry (fun x (v : V) => f x v)))
    (hM₀ : ∀ x, 0 ≤ M₀ x) (hM₁ : ∀ x, 0 ≤ M₁ x)
    (hM₀p : MemLp M₀ 2 volume) (hM₁p : MemLp M₁ 2 volume)
    {M Y W T : ℝ} (hM : 0 ≤ M) (hY₀ : 0 ≤ Y) (hW₀ : 0 ≤ W) :
    let d := k + γ / 2
    let μ := J s d (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    let E (x : Position) := (weakCollision K
      (fun v => (velocityRepresentative
        (WeightedBesselPotentialSpace.inclusion ℂ hs₀ (↑(μ + u x) : H s d 2)) v).re)
      (f x) (cS (weightedSchwartzCLM k (weightedSchwartzCLM k (f x))))).re
    let q (x : Position) : H s (γ / 2) 2 :=
      WeightedBesselPotentialSpace.ofSchwartz (cS (weightedSchwartzCLM k (f x)))
    (∀ᵐ x ∂volume, u x ∈ closure (J s d '' {g : 𝓢(V, ℝ) |
      (∀ v, 0 ≤ stdMaxwellian 3 v + g v) ∧ n[3 + γ + 2 * s,1,g] ≤ diag.δ ∧
        n[k,2,g] ≤ M₀ x ∧ n[d,2,g] ≤ M₁ x})) →
    Integrable E → Integrable (fun x => ‖q x‖ ^ 2) → (∫ x, ‖q x‖ ^ 2) = T ^ 2 →
    MemLp (fun x => n[k,2,f x]) 2 volume → MemLp (fun x => n[d,2,f x]) 2 volume →
    (eLpNorm (fun x => n[k,2,f x]) 2 volume).toReal = Y →
    (eLpNorm (fun x => n[d,2,f x]) 2 volume).toReal = W →
    (∀ᵐ x ∂volume, n[γ,1,f x] ≤ M ∧ n[1 + γ,1,f x] ≤ M) →
    (∫ x, E x) + diag.α * W ^ 2 + diag.β * T ^ 2 ≤
      (diag.A + (partnerAngularMoment K γ k).toReal) *
        (Y ^ 2 + M * (eLpNorm M₀ 2 volume).toReal * Y + M * (eLpNorm M₁ 2 volume).toReal * W) := by
  intro d μ E q hcl hEi hqi hq₂ hY hW hYn hWn hMom
  obtain ⟨hPi, hRi, hPb, hRb⟩ := integral_adjoint_diagonal_errors_of_profiles_le
    (X := Position) volume (fun x (v : V) => f x v) hf M₀ M₁ hM₀ hM₁ hY hW hM₀p hM₁p hMom
  have hWI := (memLp_two_iff_integrable_sq hW.aestronglyMeasurable).mp hW
  have hbound := diag.estimate u f M₀ M₁ hcl hEi hWI hqi hPi hRi
  have hsq (r : Position → ℝ) (hr : MemLp r 2 volume) (hr₀ : ∀ x, 0 ≤ r x) :
      (∫ x, r x ^ 2) = (eLpNorm r 2 volume).toReal ^ 2 := by
    simpa only [Real.norm_of_nonneg, hr₀] using
      L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two hr
  have hW₂ := (hsq _ hW (fun _ => ENNReal.toReal_nonneg)).trans
    (congrArg (· ^ (2 : ℕ)) hWn)
  have hY₂ := (hsq _ hY (fun _ => ENNReal.toReal_nonneg)).trans
    (congrArg (· ^ (2 : ℕ)) hYn)
  change (∫ x, E x) + diag.α * (∫ x, n[d,2,f x] ^ 2) + diag.β * (∫ x, ‖q x‖ ^ 2) ≤ _
    at hbound
  rw [hW₂, hq₂] at hbound
  rw [hWn] at hPb
  rw [hY₂, hYn] at hRb
  exact top_diagonal_rate_le ENNReal.toReal_nonneg diag.error_pos.le (sq_nonneg _)
    (by positivity) (by positivity) hbound hPb hRb

/-- Integrated diagonal coercivity of the top spatial component for a
smooth adjoint test with a nonnegative frozen density. -/
theorem exists_integral_adjoint_top_diagonal_le {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ : ℝ≥0} (hK : AMSYKernel K s γ)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k) :
    ∃ δ α β A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < β ∧ 0 < A ∧ α = angularCosineLoss K 2 / 16 ∧
      AdjointTopDiagonalBound K hK.s_pos.le γ k m₀ δ α β A := by
  obtain ⟨⟨_, hKt⟩, hfwd, hk, hkin, hs₀, hs, hγ, hγ₁, ⟨_, _, _, _, _, _, _⟩⟩ := id hK
  obtain ⟨diag⟩ := exists_adjoint_diagonal_profile_estimate hK hw
  let B₀ := (partnerAngularMoment K γ k).toReal
  have hB₀ : 0 ≤ B₀ := ENNReal.toReal_nonneg
  refine ⟨diag.δ, diag.α, diag.β, diag.A + B₀, diag.smallness_pos, diag.velocity_pos,
    diag.fractional_pos, add_pos_of_pos_of_nonneg diag.error_pos hB₀, diag.velocity_eq, ?_⟩
  unfold AdjointTopDiagonalBound
  intro Q hQ g h G U hg hh hG hU hpos D P hP hD M₀ M₁ hM₀ hM₁ hM₀p hM₁p hm M hM hMom U₀ F
  let d := k + γ / 2
  let u (x : Position) := realFrozenSlice (adjointTopPhase G) x
  let f (x : Position) := (finiteSchwartzField D P x).postcompCLM Complex.reCLM
  have hw₀ : 9 / 2 < k := by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hwd : k ≤ d := by dsimp [d]; linarith
  have hd : 3 / 2 + (3 + γ + 2 * s) < d := by
    dsimp [d]
    linarith [le_max_right (4 + γ) (3 + γ + 2 * s)]
  have hR := ae_adjointTopPhase_isReal hG
  have hclass := ae_frozen_phase_mem_coercivity_class hs₀.le hs hwd hd g (adjointTopPhase G)
    (ae_adjointTopPhase_toDistribution_eq hg) hR hpos M₀ M₁ hm
  have hcl := ae_realFrozenSlice_mem_closure (adjointTopPhase G) hR _ hclass
  have hEq := ae_adjointTopDiagonal_realFrozenSlice hKt hfwd hk hkin hs₀ hs hγ hγ₁ hw₀
    Q hQ g G U hg hG hU D P hP hD
  have hI := (integrable_and_integral_adjoint_collision_finite_tests hKt hfwd hs₀ hs hγ
    (show 0 ≤ k by linarith) hkin Q hQ F D D P P).1
  have hEi := hI.re.congr hEq
  obtain ⟨hY, hYn, hW, hWn, hqi, hq₂⟩ := top_diagonal_test_profiles hs₀.le h U hh hU D P hP hD
  have hf : Measurable (Function.uncurry (fun x (v : V) => f x v)) :=
    measurable_uncurry_real_finiteSchwartzField D P
  have hbound := integral_top_diagonal_of_profiles diag u f M₀ M₁ hf hM₀ hM₁ hM₀p hM₁p
    hM (norm_nonneg _) (norm_nonneg _) hcl hEi hqi hq₂ hY hW hYn hWn hMom
  unfold adjointDiagonalIntegral
  erw [integral_congr_ae hEq]
  exact hbound


/-- At the energy weight, the frozen perturbation's velocity norm has
the spatial L² bound of its undifferentiated component. -/
theorem PhaseSobolev.memLp_top_velocity_profile {k : ℝ} {m₀ : ℝ≥0}
    (g : PhaseSobolev 0 m₀ k) :
    MemLp (fun x : Position => n[k,2,g.perturbation x]) 2 volume ∧
      (eLpNorm (fun x : Position => n[k,2,g.perturbation x]) 2 volume).toReal ≤
        ‖g.derivative none‖ := by
  have hw : derivativeWeight m₀ k none = k := by simp [derivativeWeight, SpatialDerivative.order]
  have h := memLp_velocity_profile (g.derivative none)
  change MemLp (fun x : Position => n[derivativeWeight m₀ k none,2,g.perturbation x]) 2
      volume ∧
    (eLpNorm (fun x : Position => n[derivativeWeight m₀ k none,2,g.perturbation x])
      2 volume).toReal ≤ ‖g.derivative none‖ at h
  have he : (fun x : Position => n[derivativeWeight m₀ k none,2,g.perturbation x]) =
      (fun x : Position => n[k,2,g.perturbation x]) := by simp only [hw]
  rwa [he] at h

/-- At the dissipation weight, the frozen perturbation's velocity norm
is square-integrable by compatibility of the two realizations. -/
theorem PhaseSobolev.SameFunction.memLp_dissipation_velocity_profile {s γ k : ℝ} {m₀ : ℝ≥0}
    {g : PhaseSobolev 0 m₀ k} {G : PhaseSobolev s m₀ (k + γ / 2)}
    (hs₀ : 0 ≤ s) (hg : g.SameFunction G) :
    let G₀ := PhaseSobolev.inclusion hs₀ le_rfl G
    MemLp (fun x : Position => n[k + γ / 2,2,g.perturbation x]) 2 volume ∧
      (eLpNorm (fun x : Position => n[k + γ / 2,2,g.perturbation x]) 2 volume).toReal ≤
        ‖G₀.derivative none‖ := by
  intro G₀
  have hEq : (fun x : Position => n[k + γ / 2,2,G₀.perturbation x]) =ᵐ[volume]
      (fun x : Position => n[k + γ / 2,2,g.perturbation x]) := by
    filter_upwards [hg.ae_derivative_toDistribution_eq none,
      G.toDistribution_derivative_inclusion hs₀ le_rfl none] with x hx hu
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [velocityRepresentative_congr (G₀.derivative none x)
      (g.derivative none x) (hu.trans hx.symm)] with v hv
    exact congrArg (fun z : ℂ => bracket v ^ (k + γ / 2) * z.re) hv
  obtain ⟨hp, hb⟩ := G₀.memLp_top_velocity_profile
  exact ⟨hp.ae_eq hEq, (congrArg ENNReal.toReal (eLpNorm_congr_ae hEq)).symm.trans_le hb⟩

/-- A strict positive margin in a spatial L² velocity profile preserves
square integrability and adds at most one to the spatial norm. -/
theorem memLp_one_add_velocity_profile {M : Position → ℝ} (hM : MemLp M 2 volume) :
    MemLp (fun x => M x + 1) 2 volume ∧
      (eLpNorm (fun x => M x + 1) 2 volume).toReal ≤ (eLpNorm M 2 volume).toReal + 1 := by
  have h₁ : MemLp (fun _ : Position => (1 : ℝ)) 2 volume := memLp_const _
  refine ⟨hM.add h₁, ?_⟩
  have h := eLpNorm_add_le (p := 2) hM.aestronglyMeasurable h₁.aestronglyMeasurable (by norm_num)
  have hb := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hM.eLpNorm_ne_top, h₁.eLpNorm_ne_top⟩) h
  rw [ENNReal.toReal_add hM.eLpNorm_ne_top h₁.eLpNorm_ne_top,
    eLpNorm_const' (p := 2) (μ := volume) (1 : ℝ) (by norm_num) (by norm_num)] at hb
  change (eLpNorm (fun x => M x + 1) 2 volume).toReal ≤ _ at hb
  simpa only [measure_univ, ENNReal.one_rpow, enorm_one, one_mul, mul_one,
    ENNReal.toReal_one] using hb


theorem PhaseSobolev.norm_derivative_le {s k : ℝ} {m₀ : ℝ≥0}
    (u : PhaseSobolev s m₀ k) (a : SpatialDerivative) : ‖u.derivative a‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le u.val a

/-- Lowering velocity Sobolev order at a fixed weight contracts each spatial component. -/
theorem PhaseSobolev.norm_derivative_inclusion_order_le {s t k : ℝ} {m₀ : ℝ≥0}
    (hs : s ≤ t) (u : PhaseSobolev t m₀ k) (a : SpatialDerivative) :
    ‖(PhaseSobolev.inclusion hs le_rfl u).derivative a‖ ≤ ‖u.derivative a‖ := by
  let J₀ : H t (derivativeWeight m₀ k a) 2 →L[ℂ] H s (derivativeWeight m₀ k a) 2 :=
    WeightedBesselPotentialSpace.inclusion ℂ hs
  have hJ : ‖J₀‖ ≤ 1 := J₀.opNorm_le_bound zero_le_one fun z => by
    simpa only [one_mul] using WeightedBesselPotentialSpace.norm_inclusion_apply_le hs z
  let z := J₀.compLpL 2 volume (u.derivative a)
  have he : (PhaseSobolev.inclusion hs le_rfl u).derivative a = z := by
    apply Lp.ext
    filter_upwards [u.toDistribution_derivative_inclusion hs le_rfl a,
      J₀.coeFn_compLpL (u.derivative a)] with x hx hz
    rw [show z x = _ from hz]
    exact WeightedBesselPotentialSpace.toDistribution_injective
      (hx.trans (WeightedBesselPotentialSpace.toDistribution_inclusion hs _).symm)
  rw [he]
  exact (J₀.norm_compLp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hJ)


end KineticTheory.Boltzmann.AMSY
