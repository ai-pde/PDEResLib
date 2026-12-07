import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointCollisionBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.CollisionProfiles

/-! # Second-derivative diagonal dissipation for smooth adjoint tests -/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "J" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)
/-- Ordered pairs of coordinate indices for the distinct second derivatives. -/
local notation "Second" => Subtype (fun ij : Fin 3 × Fin 3 => Prod.fst ij ≤ Prod.snd ij)
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume`. -/
local notation "N[" w "," p "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume
/-- The weighted Lebesgue seminorm `ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f
v) p volume)`. -/
local notation "n[" w "," p "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume)

/-- The spatial diagonal estimate with the two velocity error profiles
kept separate for the adjoint at orders zero and two. -/
structure AdjointDiagonalProfileEstimate (K : CollisionKernel 3) (s γ w : ℝ)
    (hs : 0 ≤ s) where
  /-- The admissible smallness threshold for the frozen background. -/
  δ : ℝ
  /-- The coercivity coefficient of the velocity norm. -/
  α : ℝ
  /-- The coercivity coefficient of the fractional dissipation. -/
  β : ℝ
  /-- The constant multiplying the lower-order error. -/
  A : ℝ
  /-- `δ` is positive. -/
  smallness_pos : 0 < δ
  /-- `α` is positive. -/
  velocity_pos : 0 < α
  /-- `α` equals `angularCosineLoss K 2 / 16`. -/
  velocity_eq : α = angularCosineLoss K 2 / 16
  /-- `β` is positive. -/
  fractional_pos : 0 < β
  /-- `A` is positive. -/
  error_pos : 0 < A
  /-- The integrated second-order diagonal estimate bounds the collision and dissipative
  contributions by the two profile integrals. -/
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
    {s γ w a c C : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w) :
    Nonempty (AdjointDiagonalProfileEstimate K s γ w hs₀.le) := by
  obtain ⟨δ, α, β, A, hδ, hα, hβ, hA, hαeq, hdiag⟩ :=
    exists_integral_adjoint_collision_diagonal_profiles_le hK hfwd hk hkin hs₀ hs hγ hγ₁
      ha hc hC hang hw
  exact ⟨⟨δ, α, β, A, hδ, hα, hαeq, hβ, hA, hdiag (X := Position) volume⟩⟩

/-- The real realization of an almost everywhere real frozen velocity field. -/
def realFrozenSlice {s w : ℝ} (F : PhaseL2 s w) (x : Position) : Hᵣ s w := by
  classical
  exact if h : (F x).toDistribution.IsReal then ⟨F x, h⟩ else 0

/-- If `(F x).toDistribution.IsReal`, then `(realFrozenSlice F x : H s w 2)` equals `F x`. -/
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

/-- Lowering Sobolev regularity and velocity weight by inclusion preserves reality of the jet. -/
private theorem toDistribution_inclusion_real {s t k l : ℝ} {m₀ : ℝ≥0}
    {U : WeightedJet t m₀ l} (hU : U.IsReal) (hs : s ≤ t) (hk : k ≤ l) :
    (WeightedJet.inclusion hs hk U).IsReal := by
  intro a
  filter_upwards [U.toDistribution_component_inclusion hs hk a, hU a] with x hx hRx
  rwa [hx]

/-- Assume `P` represents the top spatial Fourier coefficients of `U` by Schwartz functions, `s ≤
t`, and `k ≤ l`. Then `P` represents the top spatial Fourier coefficients of
`WeightedJet.inclusion hs hk U` by Schwartz functions. -/
private theorem HasSchwartzTopCoeffs.of_inclusion {s t k l : ℝ} {m₀ : ℝ≥0}
    {U : WeightedJet t m₀ l} {P : Λ → S} (hP : HasSchwartzTopCoeffs U P)
    (hs : s ≤ t) (hk : k ≤ l) :
    HasSchwartzTopCoeffs (WeightedJet.inclusion hs hk U) P := by
  intro n
  rw [WeightedJet.toDistribution_coeff_inclusion]
  exact hP n

/-- The diagonal collision integrand agrees almost everywhere in position with the real part of
the weak collision pairing on its velocity slice. -/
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
      ∀ (g : WeightedJet 0 m₀ k) (G U : WeightedJet s m₀ (k + γ / 2)),
        g.SameTopCoeffs G → G.IsReal → U.IsReal → ∀ (D : Finset Λ) (P : Λ → S),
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

/-- Assume `p` belongs to $L^2$ with respect to `ν`, `∀ x, 0 ≤ p x`, and `(eLpNorm p 2 ν).toReal =
a`. Then `(∫ x, p x ^ 2 ∂ν)` equals `a ^ 2`. -/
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
    (h : WeightedJet 0 m₀ k) (U : WeightedJet s m₀ (k + γ / 2)) (hh : h.SameTopCoeffs U)
    (hU : U.IsReal) (D : Finset Λ) (P : Λ → S) (hP : HasSchwartzTopCoeffs U P)
    (hD : ∀ n ∉ D, P n = 0) (j : SpatialDerivative) :
    let w := derivativeWeight m₀ k j
    let d := w + γ / 2
    let f (x : Position) := (finiteSchwartzField D (fun n => j.symbol n • P n) x)
      |>.postcompCLM Complex.reCLM
    let U₀ := WeightedJet.inclusion hs₀ le_rfl U
    let q (x : Position) : H s (γ / 2) 2 :=
      WeightedBesselPotentialSpace.ofSchwartz (cS (weightedSchwartzCLM w (f x)))
    let Y (x : Position) := n[w,2,f x]
    let W (x : Position) := n[d,2,f x]
    MemLp Y 2 volume ∧ (eLpNorm Y 2 volume).toReal = ‖h.component j‖ ∧
      MemLp W 2 volume ∧ (eLpNorm W 2 volume).toReal = ‖U₀.component j‖ ∧
      Integrable (fun x => ‖q x‖ ^ 2) ∧ (∫ x, ‖q x‖ ^ 2) = ‖U.component j‖ ^ 2 := by
  intro w d f U₀ q Y W
  have hj' : derivativeWeight m₀ (k + γ / 2) j = d := by
    unfold d w derivativeWeight
    ring
  have hP₀ : HasSchwartzTopCoeffs U₀ P := hP.of_inclusion hs₀ le_rfl
  have hPh : HasSchwartzTopCoeffs h P := fun n => (hh n).trans (hP n)
  have hhR : h.IsReal := by
    intro a
    filter_upwards [hU a, hh.ae_component_toDistribution_eq a] with x hx he
    exact he.symm ▸ hx
  obtain ⟨hY, hYn⟩ := h.memLp_finiteSchwartz_weighted_two_profile hhR j D hPh hD
  obtain ⟨hW, hWn⟩ := U₀.memLp_finiteSchwartz_weighted_two_profile
    (toDistribution_inclusion_real hU hs₀ le_rfl) j D hP₀ hD
  rw [hj'] at hW
  nth_rw 1 [hj'] at hWn
  have hq : (fun x => ‖q x‖) =ᵐ[volume] (fun x => ‖U.component j x‖) := by
    exact U.ae_weightedSchwartz_dissipation_norm_eq hU j D hP hD
  have hqi : Integrable (fun x => ‖q x‖ ^ 2) :=
    ((memLp_two_iff_integrable_sq (Lp.memLp (U.component j)).norm.aestronglyMeasurable).mp
      (Lp.memLp (U.component j)).norm).congr (hq.symm.mono fun _ hx => congrArg (· ^ 2) hx)
  refine ⟨hY, hYn, hW, hWn, hqi, ?_⟩
  exact U.integral_weightedSchwartz_dissipation_eq hU j D hP hD

/-- The second-order diagonal rate is bounded by a multiple of the squared base norm and a mixed
product of the base and dissipative norms. -/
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

/-- The second-order diagonal test profiles are square integrable and recover the norms of the
corresponding jet components. -/
private theorem second_diagonal_test_profiles {s γ k : ℝ} {m₀ : ℝ≥0} (hs₀ : 0 ≤ s)
    (h : WeightedJet 0 m₀ k) (U : WeightedJet s m₀ (k + γ / 2)) (hh : h.SameTopCoeffs U)
    (hU : U.IsReal) (D : Finset Λ) (P : Λ → S) (hP : HasSchwartzTopCoeffs U P)
    (hD : ∀ n ∉ D, P n = 0) (ij : Second) :
    let j : SpatialDerivative := some (.inr ij)
    let w := k - 2 * (m₀ : ℝ)
    let d := w + γ / 2
    let f (x : Position) := (finiteSchwartzField D (fun n => j.symbol n • P n) x)
      |>.postcompCLM Complex.reCLM
    let U₀ := WeightedJet.inclusion hs₀ le_rfl U
    let q (x : Position) : H s (γ / 2) 2 :=
      WeightedBesselPotentialSpace.ofSchwartz (cS (weightedSchwartzCLM w (f x)))
    let Y (x : Position) := n[w,2,f x]
    let W (x : Position) := n[d,2,f x]
    MemLp Y 2 volume ∧ (eLpNorm Y 2 volume).toReal = ‖h.component j‖ ∧
      MemLp W 2 volume ∧ (eLpNorm W 2 volume).toReal = ‖U₀.component j‖ ∧
      Integrable (fun x => ‖q x‖ ^ 2) ∧ (∫ x, ‖q x‖ ^ 2) = ‖U.component j‖ ^ 2 := by
  intro j w d f U₀ q Y W
  have hw : derivativeWeight m₀ k j = w := by
    simp [j, w, derivativeWeight, SpatialDerivative.order, mul_comm]
  simpa only [hw] using adjoint_test_profiles hs₀ h U hh hU D P hP hD j

/-- Integrating the second-order diagonal profile estimate gives a bound in terms of the base and
mixed energy norms. -/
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

/-- The second-order diagonal estimate tested on real jets with finitely supported Schwartz
coefficients. -/
private def SecondDiagonalFiniteTest (K : CollisionKernel 3)
    {s : ℝ} (hs₀ : 0 ≤ s) (γ k : ℝ) (m₀ : ℝ≥0) (L : ℝ) : Prop :=
  let w := k - 2 * (m₀ : ℝ)
  let d := w + γ / 2
  ∀ (diag : AdjointDiagonalProfileEstimate K s γ w hs₀)
    (u : Position → Hᵣ s d) (h : WeightedJet 0 m₀ k) (U : WeightedJet s m₀ (k + γ / 2)),
      h.SameTopCoeffs U → U.IsReal → ∀ (D : Finset Λ) (P : Λ → S),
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
      let U₀ := WeightedJet.inclusion hs₀ le_rfl U
      (∀ᵐ x ∂volume, u x ∈ closure (J s d '' {g : 𝓢(V, ℝ) |
        (∀ v, 0 ≤ stdMaxwellian 3 v + g v) ∧
          n[3 + γ + 2 * s,1,g] ≤ diag.δ ∧ n[w,2,g] ≤ M₀ ∧ n[d,2,g] ≤ M₁})) →
      Integrable E →
      (∫ x, E x) + diag.α * ‖U₀.component j‖ ^ 2 + diag.β * ‖U.component j‖ ^ 2 ≤
        A * (1 + M₀) * ‖h.component j‖ ^ 2 + A * M₁ * ‖h.component j‖ * ‖U₀.component j‖

/-- If `0 ≤ s` and `5 / 2 + γ < k - 2 * (m₀ : ℝ)`, then there exists `L : ℝ` such that `L` is
nonnegative and `SecondDiagonalFiniteTest K hs₀ γ k m₀ L`. -/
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
    (norm_nonneg (h.component j)) (norm_nonneg (U₀.component j))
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
    (G : WeightedJet s m₀ (k + γ / 2)) (D : Finset Λ) (P : Λ → S) (ij : Second) : ℝ :=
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
        ∀ (g h : WeightedJet 0 m₀ k) (G U : WeightedJet s m₀ (k + γ / 2)),
          g.SameTopCoeffs G → h.SameTopCoeffs U → G.IsReal → U.IsReal →
          g.HasNonnegativeDensity → ∀ (D : Finset Λ) (P : Λ → S),
          HasSchwartzTopCoeffs U P → (∀ n ∉ D, P n = 0) →
          ∀ {M₀ M₁ : ℝ}, 0 ≤ M₀ → 0 ≤ M₁ →
          (∀ᵐ x : Position ∂volume, n[3 + γ + 2 * s,1,g.perturbation x] < δ ∧
            n[w,2,g.perturbation x] < M₀ ∧ n[w + γ / 2,2,g.perturbation x] < M₁) →
          ∀ ij : Second, let j : SpatialDerivative := some (.inr ij)
          adjointSecondDiagonalIntegral Q G D P ij +
            α * ‖(WeightedJet.inclusion hs₀ le_rfl U).component j‖ ^ 2 +
            β * ‖U.component j‖ ^ 2 ≤ A * (1 + M₀) * ‖h.component j‖ ^ 2 +
              A * M₁ * ‖h.component j‖ * ‖(WeightedJet.inclusion hs₀ le_rfl U).component j‖

/-- Each second-derivative diagonal bound is expressed in the energy,
weighted order-zero dissipation and fractional jet norms. -/
theorem exists_integral_adjoint_second_diagonal_le {K : CollisionKernel 3}
    {s γ k a c C : ℝ} {m₀ B : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ)) :
    ∃ δ α β A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < β ∧ 0 < A ∧ α = angularCosineLoss K 2 / 16 ∧
      AdjointSecondDiagonalBound K hs₀.le γ k m₀ δ α β A := by
  let w := k - 2 * (m₀ : ℝ)
  let d := w + γ / 2
  obtain ⟨diag⟩ := exists_adjoint_diagonal_profile_estimate hK hfwd hk hkin hs₀ hs hγ hγ₁
    ha hc hC hang hw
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
  have hE := ae_second_diagonal_realFrozenSlice hK hfwd hk hkin hs₀ hs hγ hγ₁ hw₀
    Q hQ g G U hg hG hU D P hP hD ij
  have hI : Integrable (fun x => Q (F x) (WeightedBesselPotentialSpace.ofSchwartz (z x))
      (WeightedBesselPotentialSpace.ofSchwartz (z x))) :=
    (integrable_and_integral_adjoint_collision_finite_tests hK hfwd hs₀ hs hγ
      (le_of_lt (by linarith : 0 < w)) hkin Q hQ F D D
      (fun n => j.symbol n • P n) (fun n => j.symbol n • P n)).1
  have hEi : Integrable E := hI.re.congr hE
  have hb := herr diag u h U hh hU D P hP hD ij hM₀ hM₁ hcl hEi
  change (∫ x, E x) + _ + _ ≤ _ at hb
  unfold adjointSecondDiagonalIntegral adjointDiagonalIntegral
  rwa [← integral_congr_ae hE] at hb

end KineticTheory.Boltzmann.AMSY
