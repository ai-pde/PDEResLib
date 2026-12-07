import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff

/-! # Weighted-space extension of the singular contribution in AMSY (3.13) -/

open MeasureTheory PDEResLib Metric Filter
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM

/-- The integrated mild odd commutator is controlled by the squared $L^2$ norm of the test and a
weighted $L^1$ norm of the background. -/
theorem exists_enorm_integral_mild_odd_commutator_le {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs : s < 1 / 2) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {a : ℝ → ℝ}, Measurable a → (∀ y, |a y| ≤ 1) →
      ∀ (F u : S),
        ‖∫ x, oddCommutatorIntegrand a F u u x ∂K.collisionMeasure‖ₑ ≤
          A * (eLpNorm u 2 volume) ^ 2 *
            eLpNorm (fun w => bracket w ^ (2 + γ) * F w) 1 volume := by
  obtain ⟨A, hA, hb⟩ := exists_enorm_integral_mild_odd_commutator_two_inputs_le hK hfwd hk hkin
    hs hγ hγ₁
  exact ⟨A, hA, fun ha hb' F u => by simpa only [pow_two, mul_assoc] using hb ha hb' F u u⟩

/-- The mild-regime integral (3.2) agrees with the tested commutator. -/
theorem weak_weight_commutator_eq_integral_mild {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ)
    (f g h : S) (hI : Integrable (weightCommutatorIntegrand k f g h) K.collisionMeasure) :
    weakCollision K f g (fun v => bracket v ^ k * h v) -
        weakCollision K f (fun v => bracket v ^ k * g v) h =
      ∫ x, weightCommutatorIntegrand k f g h x ∂K.collisionMeasure := by
  let D (y : (V × V) × (V × V)) :=
    f y.1.2 * g y.1.1 * h y.2.1 * (bracket y.2.1 ^ k - bracket y.1.1 ^ k)
  have hD (y : V × V) : D (y, y) = 0 := by simp [D]
  have hDI : Integrable (fun x : Z => D (collisionPair x)) K.collisionMeasure := hI
  have ht := tendsto_integral_collisionPair_angularTruncation K hk hK.measurable_ang hD hDI
  have hC := tendsto_cutoff_weight_commutator (k := k) hK hs₀ hs hγ hk hkin f g h
  apply tendsto_nhds_unique hC
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (cutoff_weight_commutator_eq_integral (k := k) hK hfwd hk hkin hγ.le hε f g h).symm

/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume`. -/
local notation "N[" p "," q "," f "]" => eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume
/-- Local notation for `MemLp (fun v : V => bracket v ^ (p : ℝ) * f v) q volume`. -/
local notation "WN[" p "," q "," f "]" => MemLp (fun v : V => bracket v ^ (p : ℝ) * f v) q volume

/-- `hf.toLp _` equals `weightedSchwartzToLp w p f`. -/
private theorem weightedLpSchwartz_eq {w : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : S)
    (hf : WN[w,p,f]) :
    hf.toLp _ = weightedSchwartzToLp w p f :=
  Lp.ext (hf.coeFn_toLp.trans (coeFn_weightedSchwartzToLp w p f).symm)

/-- `weightedLpIntersectionOfMemLp p q f h₁ h₂` equals `weightedSchwartzToIntersection p q f`. -/
private theorem weightedIntersectionSchwartz_eq {p q : ℝ} (f : S)
    (h₁ : WN[p,1,f]) (h₂ : WN[q,2,f]) :
    weightedLpIntersectionOfMemLp p q f h₁ h₂ = weightedSchwartzToIntersection p q f := by
  apply Subtype.ext
  change WithLp.toLp 1 (h₁.toLp _, h₂.toLp _) =
    WithLp.toLp 1 (weightedSchwartzToLp p 1 f, weightedSchwartzToLp q 2 f)
  rw [weightedLpSchwartz_eq f h₁, weightedLpSchwartz_eq f h₂]

/-- The extended norm of `weightedLpIntersectionOfMemLp p q f h₁ h₂` equals `N[p,1,f] + N[q,2,f]`.
-/
private theorem enorm_weightedLpIntersectionOfMemLp {p q : ℝ} (f : V → ℝ)
    (h₁ : WN[p,1,f]) (h₂ : WN[q,2,f]) :
    ‖weightedLpIntersectionOfMemLp p q f h₁ h₂‖ₑ = N[p,1,f] + N[q,2,f] := by
  apply (ENNReal.toReal_eq_toReal_iff' (by simp)
    (ENNReal.add_ne_top.mpr ⟨h₁.eLpNorm_ne_top, h₂.eLpNorm_ne_top⟩)).mp
  simpa only [toReal_enorm, ENNReal.toReal_add h₁.eLpNorm_ne_top h₂.eLpNorm_ne_top]
    using norm_weightedLpIntersectionOfMemLp p q f h₁ h₂

set_option maxHeartbeats 1000000 in
/-- Proposition 3.1 on the weighted spaces in the strongly singular regime.
The Sobolev input is the representative of the weighted second input. The
sum of the two forms agrees with the tested collision commutator on Schwartz. -/
theorem exists_strong_weight_commutator_extension {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 1 / 2 ≤ s) (hs : s < 1) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hweight : 9 / 2 + γ / 2 + 2 * s < k) :
    let t := (3 * s - 1) / 2
    let p := 3 + γ + 2 * s
    let l := γ / 2 + t - 1
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∃ Q : (f g h : V → ℝ) → WN[p,1,f] → WN[1,2,f] → WN[γ / 2,2,h] →
          Hᵣ t l → ℝ,
        (∀ {f g h : V → ℝ} (_hf : Measurable f) (_hg : Measurable g) (_hh : Measurable h)
          (hf₁ : WN[p,1,f]) (hf₂ : WN[1,2,f]) (hh₂ : WN[γ / 2,2,h]) (G : Hᵣ t l),
          ‖Q f g h hf₁ hf₂ hh₂ G‖ₑ ≤
            partnerAngularMoment K γ k * N[γ,1,g] * N[k + γ / 2,2,f] * N[γ / 2,2,h] +
            A * (N[1 + γ,1,g] * N[k,2,f] * N[0,2,h] +
              N[4 + γ,1,f] * N[k,2,g] * N[0,2,h] +
              N[γ,1,f] * N[k + γ / 2,2,g] * N[γ / 2,2,h] +
              (N[p,1,f] + N[1,2,f]) * ‖G‖ₑ * N[γ / 2,2,h])) ∧
        ∀ (f g h : S) (hf₁ : WN[p,1,f]) (hf₂ : WN[1,2,f]) (hh₂ : WN[γ / 2,2,h]),
          Q f g h hf₁ hf₂ hh₂ (jH t l (weightedSchwartzCLM k g)) =
            weakCollision K f g (fun v => bracket v ^ k * h v) -
              weakCollision K f (fun v => bracket v ^ k * g v) h := by
  intro t p l
  have hk₀ : 0 ≤ k := by linarith
  have hP : partnerAngularMoment K γ k ≠ ⊤ :=
    partnerAngularMoment_ne_top hK hfwd (by linarith) (by linarith)
  obtain ⟨R, hR, hr⟩ := exists_lintegral_regular_commutator_le hK hfwd hk hkin
    (by linarith) hs hγ₀ hγ₁ hweight
  obtain ⟨D, hD, Q, hQ, hEq⟩ := exists_odd_commutator_weighted_extension hK hfwd hk hkin
    hs₀ hs hγ₀.le (measurable_commutatorCosine k) (abs_commutatorCosine_le_one hk₀)
  let A := R + ENNReal.ofReal k * ENNReal.ofReal D
  refine ⟨A, by unfold A; finiteness,
    fun f g h hf₁ hf₂ hh₂ G => (∫ x, regularCommutatorIntegrand k f g h x ∂K.collisionMeasure) +
      k * Q (weightedLpIntersectionOfMemLp p 1 f hf₁ hf₂) G (hh₂.toLp _), ?_, ?_⟩
  · intro f g h hf hg hh hf₁ hf₂ hh₂ G
    let fL := weightedLpIntersectionOfMemLp p 1 f hf₁ hf₂
    let hL := hh₂.toLp _
    have hb := ENNReal.ofReal_le_ofReal (hQ fL G hL)
    have ho : ‖k * Q fL G hL‖ₑ ≤
        ENNReal.ofReal k * ENNReal.ofReal D * ((N[p,1,f] + N[1,2,f]) * ‖G‖ₑ * N[γ / 2,2,h]) := by
      have hhL : ‖hL‖ₑ = N[γ / 2,2,h] := Lp.enorm_toLp hh₂
      have hF := enorm_weightedLpIntersectionOfMemLp f hf₁ hf₂
      simp only [ENNReal.ofReal_mul hD, ENNReal.ofReal_mul (mul_nonneg hD (norm_nonneg _)),
        ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hD (norm_nonneg _)) (norm_nonneg _)),
        ofReal_norm] at hb
      rw [enorm_mul, ← ofReal_norm k, Real.norm_eq_abs, abs_of_nonneg hk₀]
      rw [← hhL, ← hF]
      simpa only [mul_assoc] using mul_le_mul_right hb (ENNReal.ofReal k)
    let X := N[1 + γ,1,g] * N[k,2,f] * N[0,2,h] +
      N[4 + γ,1,f] * N[k,2,g] * N[0,2,h] +
      N[γ,1,f] * N[k + γ / 2,2,g] * N[γ / 2,2,h]
    let Y := (N[p,1,f] + N[1,2,f]) * ‖G‖ₑ * N[γ / 2,2,h]
    let B := partnerAngularMoment K γ k * N[γ,1,g] * N[k + γ / 2,2,f] * N[γ / 2,2,h]
    have hreg := (enorm_integral_le_lintegral_enorm _).trans (hr hf hg hh)
    refine ((enorm_add_le _ _).trans (add_le_add hreg ho)).trans ?_
    change B + R * X + ENNReal.ofReal k * ENNReal.ofReal D * Y ≤ B + A * (X + Y)
    rw [show A = R + ENNReal.ofReal k * ENNReal.ofReal D by rfl, add_mul, ← add_assoc]
    exact add_le_add (add_le_add_right (mul_le_mul_right (le_add_right le_rfl) R) B)
      (mul_le_mul_right (le_add_left le_rfl) _)
  · intro f g h hf₁ hf₂ hh₂
    dsimp only
    rw [weightedIntersectionSchwartz_eq f hf₁ hf₂, weightedLpSchwartz_eq h hh₂, hEq]
    refine (weak_weight_commutator_eq_regular_add_odd hK hfwd hk hkin hs₀ hs hγ₀ hk₀ f g h ?_).symm
    have hN (u : S) (w : ℝ) (p : ℝ≥0∞) : N[w,p,u] ≠ ⊤ :=
      weightedSchwartz_eLpNorm_ne_top w p u
    have hB := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hP (hN g γ 1))
      (hN f (k + γ / 2) 2)) (hN h (γ / 2) 2)
    have hX := ENNReal.mul_ne_top (ENNReal.mul_ne_top (hN g (1 + γ) 1) (hN f k 2)) (hN h 0 2)
    have hY := ENNReal.mul_ne_top (ENNReal.mul_ne_top (hN f (4 + γ) 1) (hN g k 2)) (hN h 0 2)
    have hZ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (hN f γ 1) (hN g (k + γ / 2) 2))
      (hN h (γ / 2) 2)
    refine ⟨(measurable_regularCommutatorIntegrand k f.continuous.measurable
      g.continuous.measurable h.continuous.measurable).aestronglyMeasurable, ?_⟩
    apply hasFiniteIntegral_iff_enorm.mpr
    refine (hr f.continuous.measurable g.continuous.measurable h.continuous.measurable).trans_lt ?_
    exact (ENNReal.add_ne_top.mpr ⟨hB, ENNReal.mul_ne_top hR
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hX, hY⟩, hZ⟩)⟩).lt_top

end KineticTheory.Boltzmann.AMSY
