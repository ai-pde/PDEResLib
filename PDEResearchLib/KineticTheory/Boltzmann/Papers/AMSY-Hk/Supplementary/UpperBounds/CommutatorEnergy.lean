import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension

/-! # Put the odd weight commutator in collision-difference energy form -/

open MeasureTheory PDEResLib Metric Filter
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- Young's inequality for the odd diagonal commutator. Only the outgoing error
is split between a nonnegative background and the absolute perturbation. The
collision-difference term keeps the full nonnegative first input. -/
theorem abs_odd_diagonal_commutator_le {a : ℝ → ℝ} (ha : ∀ t, |a t| ≤ 1)
    (F u : 𝓢(V, ℝ)) (M g : V → ℝ) {η : ℝ} (hη : 0 < η)
    (x : Z) (hfwd : 0 ≤ ⟪x.1.1 - x.1.2, (x.2 : V)⟫)
    (hF : 0 ≤ F x.1.2) (hM : 0 ≤ M x.1.2) (hFg : F x.1.2 ≤ M x.1.2 + |g x.1.2|) :
    let p := postVel x.1.1 x.1.2 x.2
    let θ := deviationAngle (x.1.1 - x.1.2) x.2
    let W := bracket x.1.2
    let Y := bracket p
    |oddCommutatorIntegrand a F u u x| ≤
      η * (F x.1.2 * (u p - u x.1.1) ^ 2) +
      (4 / η + 9) * (θ ^ 2 * W ^ 6 * M x.1.2 * (u p ^ 2 / Y)) +
      (1 / η + 5) * (θ ^ 2 * W ^ 4 * |g x.1.2| * u p ^ 2) := by
  exact abs_odd_diagonal_commutatorOnFunctions_le ha F u M g hη x hfwd hF hM hFg

/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume`. -/
local notation "N[" p "," q "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume

/-- The odd part of (3.15) is controlled by an arbitrarily small fraction of
the collision-difference energy. When the background is the Maxwellian, the
first outgoing square is bounded by the unweighted norm for (gamma ≤ 1).
The perturbation uses only its (4 + gamma) moment, within the paper's
(3 + gamma + 2s) moment in the strongly singular regime. -/
theorem lintegral_odd_diagonal_commutator_le
    {K : CollisionKernel 3} {γ : ℝ} (hb : Measurable K.ang) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ)
    {a : ℝ → ℝ} (ha : ∀ t, |a t| ≤ 1) (F u : S) {M g : V → ℝ}
    (hM : Measurable M) (hg : Measurable g) (hF : ∀ v, 0 ≤ F v)
    (hM₀ : ∀ v, 0 ≤ M v) (hFg : ∀ v, F v ≤ M v + |g v|) {η : ℝ} (hη : 0 < η) :
    let J := ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)) * commutatorAngularMoment K 2
    (∫⁻ x, ‖oddCommutatorIntegrand a F u u x‖ₑ ∂K.collisionMeasure) ≤
      ENNReal.ofReal η * collisionDifferenceEnergyWith K F u +
      ENNReal.ofReal (4 / η + 9) * (J * N[γ / 2 - 1 / 2,2,u] ^ 2 * N[6 + γ,1,M]) +
      ENNReal.ofReal (1 / η + 5) * (J * N[γ / 2,2,u] ^ 2 * N[4 + γ,1,g]) := by
  exact lintegral_odd_diagonal_commutatorOnFunctions_le hb hfwd hk hkin hγ ha
    F.continuous.measurable u.continuous.measurable hM hg hF hM₀ hFg hη

/-- The odd diagonal bound on Schwartz inputs. -/
theorem abs_integral_odd_diagonal_commutator_le
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hstrong : 1 / 2 ≤ s) (hs : s < 1)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {a : ℝ → ℝ} (ha : ∀ t, |a t| ≤ 1) (F u : S) {M g : V → ℝ}
    (hM : Measurable M) (hg : Measurable g) (hF : ∀ v, 0 ≤ F v) (hM₀ : ∀ v, 0 ≤ M v)
    (hFg : ∀ v, F v ≤ M v + |g v|)
    (hMfin : N[6 + γ,1,M] ≠ ⊤) (hgfin : N[3 + γ + 2 * s,1,g] ≠ ⊤)
    (hE : collisionDifferenceEnergyWith K F u ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    let J := ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)) * commutatorAngularMoment K 2
    |∫ x, oddCommutatorIntegrand a F u u x ∂K.collisionMeasure| ≤
      η * (collisionDifferenceEnergyWith K F u).toReal +
      (4 / η + 9) * (J.toReal * N[0,2,u].toReal ^ 2 * N[6 + γ,1,M].toReal) +
      (1 / η + 5) * (J.toReal * N[γ / 2,2,u].toReal ^ 2 * N[3 + γ + 2 * s,1,g].toReal) := by
  exact abs_integral_odd_diagonal_commutatorOnFunctions_le hK hstrong hs hfwd hk hkin hγ hγ₁ ha
    F.continuous.measurable u.continuous.measurable hM hg hF hM₀ hFg hMfin hgfin
    (weightedSchwartz_eLpNorm_ne_top _ _ u) hE hη

/-- The tested weight commutator in energy form, as used in AMSY (4.24)–(4.25).
The constant `A` is chosen before the kernel. Its regular error is multiplied
by the second angular moment and the pure partner coefficient is exact. -/
theorem exists_enorm_weight_commutator_energy_le {γ k : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hweight : 9 / 2 ≤ k) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0},
      HasAngularTailBound K s C → IsForwardSupported K → Measurable K.kin →
      (∀ r ≥ 0, K.kin r = r ^ γ) → s < 1 → ∀ f g h : S,
      let u := weightedSchwartzCLM k g
      let M := commutatorAngularMoment K 2
      let J := ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)) * M
      ‖weakCollision K f g (fun v => bracket v ^ k * h v) - weakCollision K f u h‖ₑ ≤
        partnerAngularMoment K γ k * N[γ,1,g] * N[k + γ / 2,2,f] * N[γ / 2,2,h] +
        A * M * (N[1 + γ,1,g] * N[k,2,f] * N[0,2,h] +
          N[4 + γ,1,f] * N[k,2,g] * N[0,2,h] +
          N[γ,1,f] * N[k + γ / 2,2,g] * N[γ / 2,2,h]) +
        ENNReal.ofReal k * ((collisionDifferenceEnergyWith K (fun v => |f v|) u) ^ (1 / 2 : ℝ) *
          (J * N[γ / 2,2,h] ^ 2 * N[4 + γ,1,f]) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (5 / 2) * (J * N[γ / 2,2,u] ^ 2 * N[3 + γ,1,f] +
            J * N[γ / 2,2,h] ^ 2 * N[3 + γ,1,f])) := by
  obtain ⟨A, hA, hreg⟩ := exists_lintegral_regular_commutator_moment_le hγ.le hγ₁ hweight
  refine ⟨A, hA, ?_⟩
  intro K s C hK hfwd hk hkin hs f g h u M J
  have hk₀ : 0 ≤ k := by linarith
  have hM : M ≠ ⊤ := commutatorAngularMoment_ne_top hK hfwd
    (by norm_num) (by linarith : 2 * s < 2)
  have hP : partnerAngularMoment K γ k ≠ ⊤ :=
    ne_top_of_le_ne_top hM (partnerAngularMoment_le_second K (by linarith))
  have hreg' := hreg hK.measurable_ang hfwd hk hkin f.continuous.measurable
    g.continuous.measurable h.continuous.measurable
  have hn (f : S) (p : ℝ) (q : ℝ≥0∞) : N[p,q,f] ≠ ⊤ :=
    weightedSchwartz_eLpNorm_ne_top p q f
  have hm₁ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hP (hn g γ 1))
    (hn f (k + γ / 2) 2)) (hn h (γ / 2) 2)
  have hm₂ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (hn g (1 + γ) 1) (hn f k 2)) (hn h 0 2)
  have hm₃ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (hn f (4 + γ) 1) (hn g k 2)) (hn h 0 2)
  have hm₄ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (hn f γ 1) (hn g (k + γ / 2) 2))
    (hn h (γ / 2) 2)
  have hI : Integrable (regularCommutatorIntegrand k f g h) K.collisionMeasure := by
    refine ⟨(measurable_regularCommutatorIntegrand k f.continuous.measurable
      g.continuous.measurable h.continuous.measurable).aestronglyMeasurable, ?_⟩
    apply hasFiniteIntegral_iff_enorm.mpr
    exact hreg'.trans_lt (ENNReal.add_ne_top.mpr ⟨hm₁,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hA hM) (ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨hm₂, hm₃⟩, hm₄⟩)⟩).lt_top
  have ht := hK.of_order_le (le_max_left s (1 / 2))
  have he := weak_weight_commutator_eq_regular_add_odd ht hfwd hk hkin
    (le_max_right s (1 / 2)) (max_lt hs (by norm_num)) hγ hk₀ f g h hI
  have hu : (u : V → ℝ) = fun v => bracket v ^ k * g v := funext (weightedSchwartzCLM_apply k g)
  rw [hu, he]
  refine (enorm_add_le _ _).trans (add_le_add
    ((enorm_integral_le_lintegral_enorm _).trans hreg') ?_)
  rw [enorm_mul, ← ofReal_norm k, Real.norm_eq_abs, abs_of_nonneg hk₀]
  rw [← hu]
  exact mul_le_mul_right ((enorm_integral_le_lintegral_enorm _).trans
    (lintegral_odd_weight_commutator_energy_le hk hK.measurable_ang hfwd hkin hγ.le
      (abs_commutatorCosine_le_one hk₀) f u h)) _

end KineticTheory.Boltzmann.AMSY
