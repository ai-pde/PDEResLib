import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointTopDiagonal
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointSecondDiagonal

/-! # Integrated zeroth-order diagonal coercivity in the smooth adjoint estimate -/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "J" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)
/-- The weighted Lebesgue seminorm `ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f
v) p volume)`. -/
local notation "n[" w "," p "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume)

/-- The top Sobolev realization and the energy realization describe the same
real velocity distribution at almost every position. -/
theorem ae_adjointTopPhase_toDistribution_eq {s γ k : ℝ} {m₀ : ℝ≥0}
    {g : WeightedJet 0 m₀ k} {G : WeightedJet s m₀ (k + γ / 2)}
    (hg : g.SameTopCoeffs G) :
    ∀ᵐ x : Position ∂volume,
      (g.component none x).toDistribution = ((adjointTopPhase G) x).toDistribution := by
  filter_upwards [hg.ae_component_toDistribution_eq none,
    adjointTopPhase_toDistribution G] with x hx hG
  exact hx.trans hG.symm

/-- If `G.IsReal`, then for almost every `x : Position` with respect to `volume`,
`((adjointTopPhase G) x).toDistribution.IsReal`. -/
theorem ae_adjointTopPhase_isReal {s γ k : ℝ} {m₀ : ℝ≥0}
    {G : WeightedJet s m₀ (k + γ / 2)} (hG : G.IsReal) :
    ∀ᵐ x : Position ∂volume, ((adjointTopPhase G) x).toDistribution.IsReal := by
  filter_upwards [adjointTopPhase_toDistribution G, hG none] with x hx hr
  exact hx.symm ▸ hr

/-- The top real density representative agrees almost everywhere in position and velocity with the
jet density. -/
private theorem ae_adjointTopDensity_eq_density {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs₀ : 0 ≤ s) {g : WeightedJet 0 m₀ k} {G : WeightedJet s m₀ (k + γ / 2)}
    (hg : g.SameTopCoeffs G) (hG : G.IsReal) :
    let d := k + γ / 2
    let μ := J s d (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    let u (x : Position) := realFrozenSlice (adjointTopPhase G) x
    let F (x : Position) :=
      WeightedBesselPotentialSpace.inclusion ℂ hs₀ (↑(μ + u x) : H s d 2)
    ∀ᵐ x : Position ∂volume,
      (fun v => (velocityRepresentative (F x) v).re) =ᵐ[volume] g.density x := by
  intro d μ u F
  let p := g.component none + maxwellianPhase (derivativeWeight m₀ k none)
  filter_upwards [ae_adjointTopPhase_toDistribution_eq hg,
    ae_adjointTopPhase_isReal hG, ae_toDistribution_add_maxwellianPhaseAt (g.component none),
    ae_velocityRepresentative_add_maxwellianPhase
      (derivativeWeight m₀ k none) (g.component none)] with x hx hRx hMx hrep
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

/-- The diagonal collision integrand agrees almost everywhere in position with the real part of
the weak collision pairing on its velocity slice. -/
private theorem ae_adjointTopDiagonal_realFrozenSlice {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ B : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hw : 9 / 2 < k)
    (Q : AdjointDiagonalForm s γ k)
    (hQ : ∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
      (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K k f g h)
    (g : WeightedJet 0 m₀ k) (G U : WeightedJet s m₀ (k + γ / 2))
    (hg : g.SameTopCoeffs G) (hG : G.IsReal) (hU : U.IsReal)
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

/-- The top diagonal profiles are square integrable and recover the norms of the zeroth jet
components. -/
private theorem top_diagonal_test_profiles {s γ k : ℝ} {m₀ : ℝ≥0} (hs₀ : 0 ≤ s)
    (h : WeightedJet 0 m₀ k) (U : WeightedJet s m₀ (k + γ / 2)) (hh : h.SameTopCoeffs U)
    (hU : U.IsReal) (D : Finset Λ) (P : Λ → S) (hP : HasSchwartzTopCoeffs U P)
    (hD : ∀ n ∉ D, P n = 0) :
    let f (x : Position) := (finiteSchwartzField D P x).postcompCLM Complex.reCLM
    let U₀ := WeightedJet.inclusion hs₀ le_rfl U
    let q (x : Position) : H s (γ / 2) 2 :=
      WeightedBesselPotentialSpace.ofSchwartz (cS (weightedSchwartzCLM k (f x)))
    let Y (x : Position) := n[k,2,f x]
    let W (x : Position) := n[k + γ / 2,2,f x]
    MemLp Y 2 volume ∧ (eLpNorm Y 2 volume).toReal = ‖h.component none‖ ∧
      MemLp W 2 volume ∧ (eLpNorm W 2 volume).toReal = ‖U₀.component none‖ ∧
      Integrable (fun x => ‖q x‖ ^ 2) ∧ (∫ x, ‖q x‖ ^ 2) = ‖U.component none‖ ^ 2 := by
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
    ∀ (g h : WeightedJet 0 m₀ k) (G U : WeightedJet s m₀ (k + γ / 2)),
      g.SameTopCoeffs G → h.SameTopCoeffs U → G.IsReal → U.IsReal → g.HasNonnegativeDensity →
      ∀ (D : Finset Λ) (P : Λ → S), HasSchwartzTopCoeffs U P → (∀ n ∉ D, P n = 0) →
      ∀ (M₀ M₁ : Position → ℝ), (∀ x, 0 ≤ M₀ x) → (∀ x, 0 ≤ M₁ x) →
      MemLp M₀ 2 volume → MemLp M₁ 2 volume →
      (∀ᵐ x : Position ∂volume, n[3 + γ + 2 * s,1,g.perturbation x] < δ ∧
        n[k,2,g.perturbation x] < M₀ x ∧ n[k + γ / 2,2,g.perturbation x] < M₁ x) →
      ∀ {M : ℝ}, 0 ≤ M →
      (∀ᵐ x : Position ∂volume,
        n[γ,1,(finiteSchwartzField D P x).postcompCLM Complex.reCLM] ≤ M ∧
        n[1 + γ,1,(finiteSchwartzField D P x).postcompCLM Complex.reCLM] ≤ M) →
      let U₀ := WeightedJet.inclusion hs₀ le_rfl U
      let F := adjointTopPhase G + maxwellianPhaseAt s (k + γ / 2)
      adjointDiagonalIntegral Q F D P + α * ‖U₀.component none‖ ^ 2 +
        β * ‖U.component none‖ ^ 2 ≤
          A * (‖h.component none‖ ^ 2 + M * (eLpNorm M₀ 2 volume).toReal * ‖h.component none‖ +
            M * (eLpNorm M₁ 2 volume).toReal * ‖U₀.component none‖)

/-- Assume `0 ≤ B`, `0 ≤ A₀`, `0 ≤ a`, `0 ≤ b`, `0 ≤ c`, `X ≤ B * P + A₀ * R`, `P ≤ c`, and `R ≤ a
+ b`. Then `X` is bounded above by `(A₀ + B) * (a + b + c)`. -/
private theorem top_diagonal_rate_le {X P R B A₀ a b c : ℝ}
    (hB : 0 ≤ B) (hA₀ : 0 ≤ A₀) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hX : X ≤ B * P + A₀ * R) (hP : P ≤ c) (hR : R ≤ a + b) :
    X ≤ (A₀ + B) * (a + b + c) := by
  nlinarith only [hX, mul_le_mul_of_nonneg_left hP hB, mul_le_mul_of_nonneg_left hR hA₀,
    mul_nonneg hA₀ hc, mul_nonneg hB ha, mul_nonneg hB hb]

/-- Integrating the top diagonal profile estimate bounds the collision and dissipation terms by
the velocity-profile norms. -/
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
    {s γ k a c C : ℝ} {m₀ B : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k) :
    ∃ δ α β A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < β ∧ 0 < A ∧ α = angularCosineLoss K 2 / 16 ∧
      AdjointTopDiagonalBound K hs₀.le γ k m₀ δ α β A := by
  obtain ⟨diag⟩ := exists_adjoint_diagonal_profile_estimate hK hfwd hk hkin hs₀ hs hγ hγ₁
    ha hc hC hang hw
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
  have hEq := ae_adjointTopDiagonal_realFrozenSlice hK hfwd hk hkin hs₀ hs hγ hγ₁ hw₀
    Q hQ g G U hg hG hU D P hP hD
  have hI := (integrable_and_integral_adjoint_collision_finite_tests hK hfwd hs₀ hs hγ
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
theorem WeightedJet.memLp_top_velocity_profile {k : ℝ} {m₀ : ℝ≥0}
    (g : WeightedJet 0 m₀ k) :
    MemLp (fun x : Position => n[k,2,g.perturbation x]) 2 volume ∧
      (eLpNorm (fun x : Position => n[k,2,g.perturbation x]) 2 volume).toReal ≤
        ‖g.component none‖ := by
  have hw : derivativeWeight m₀ k none = k := by simp [derivativeWeight, SpatialDerivative.order]
  have h := memLp_velocity_profile (g.component none)
  change MemLp (fun x : Position => n[derivativeWeight m₀ k none,2,g.perturbation x]) 2
      volume ∧
    (eLpNorm (fun x : Position => n[derivativeWeight m₀ k none,2,g.perturbation x])
      2 volume).toReal ≤ ‖g.component none‖ at h
  have he : (fun x : Position => n[derivativeWeight m₀ k none,2,g.perturbation x]) =
      (fun x : Position => n[k,2,g.perturbation x]) := by simp only [hw]
  rwa [he] at h

/-- At the dissipation weight, the frozen perturbation's velocity norm
is square-integrable by compatibility of the two realizations. -/
theorem WeightedJet.SameTopCoeffs.memLp_dissipation_velocity_profile {s γ k : ℝ} {m₀ : ℝ≥0}
    {g : WeightedJet 0 m₀ k} {G : WeightedJet s m₀ (k + γ / 2)}
    (hs₀ : 0 ≤ s) (hg : g.SameTopCoeffs G) :
    let G₀ := WeightedJet.inclusion hs₀ le_rfl G
    MemLp (fun x : Position => n[k + γ / 2,2,g.perturbation x]) 2 volume ∧
      (eLpNorm (fun x : Position => n[k + γ / 2,2,g.perturbation x]) 2 volume).toReal ≤
        ‖G₀.component none‖ := by
  intro G₀
  have hEq : (fun x : Position => n[k + γ / 2,2,G₀.perturbation x]) =ᵐ[volume]
      (fun x : Position => n[k + γ / 2,2,g.perturbation x]) := by
    filter_upwards [hg.ae_component_toDistribution_eq none,
      G.toDistribution_component_inclusion hs₀ le_rfl none] with x hx hu
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [velocityRepresentative_congr (G₀.component none x)
      (g.component none x) (hu.trans hx.symm)] with v hv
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


set_option synthInstance.maxHeartbeats 100000 in
/-- The norm of `u.component a` is bounded above by the norm of `u`. -/
theorem WeightedJet.norm_component_le {s k : ℝ} {m₀ : ℝ≥0}
    (u : WeightedJet s m₀ k) (a : SpatialDerivative) : ‖u.component a‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le u.val a

/-- Lowering velocity Sobolev order at a fixed weight contracts each spatial component. -/
theorem WeightedJet.norm_component_inclusion_order_le {s t k : ℝ} {m₀ : ℝ≥0}
    (hs : s ≤ t) (u : WeightedJet t m₀ k) (a : SpatialDerivative) :
    ‖(WeightedJet.inclusion hs le_rfl u).component a‖ ≤ ‖u.component a‖ := by
  let J₀ : H t (derivativeWeight m₀ k a) 2 →L[ℂ] H s (derivativeWeight m₀ k a) 2 :=
    WeightedBesselPotentialSpace.inclusion ℂ hs
  have hJ : ‖J₀‖ ≤ 1 := J₀.opNorm_le_bound zero_le_one fun z => by
    simpa only [one_mul] using WeightedBesselPotentialSpace.norm_inclusion_apply_le hs z
  let z := J₀.compLpL 2 volume (u.component a)
  have he : (WeightedJet.inclusion hs le_rfl u).component a = z := by
    apply Lp.ext
    filter_upwards [u.toDistribution_component_inclusion hs le_rfl a,
      J₀.coeFn_compLpL (u.component a)] with x hx hz
    rw [show z x = _ from hz]
    exact WeightedBesselPotentialSpace.toDistribution_injective
      (hx.trans (WeightedBesselPotentialSpace.toDistribution_inclusion hs _).symm)
  rw [he]
  exact (J₀.norm_compLp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hJ)


end KineticTheory.Boltzmann.AMSY
