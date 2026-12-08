import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.MaxwellianDerivatives
import PDEResearchLib.Toolkit.MeasureTheory.Lp.WeightedLpIntersection

/-! # The tested weight commutator for a differentiated Maxwellian

In the proof of Proposition 4.6 of [AMUXY12] the weight `W^{ℓ-|β|}` is commuted with the
trilinear operator `T(f, ·, ∂^{β₃} μ^{1/2})` of (4.4), and the commutator is estimated through
Corollary 3.15. This file defines the tested commutator

  `(T(f, g, m), W^ℓ h) - (T(f, W^ℓ g, m), h)`,  `W^ℓ = ⟨v⟩^ℓ`,

and shows that at a positive angular cutoff it equals a single gain integral, the loss terms
cancelling. As the cutoff is removed these gain integrals converge to the commutator.

## Main definitions

* `AMUXY.JFA.backgroundWeightCommutator K ℓ m f g h`: the commutator above.
* `AMUXY.JFA.backgroundWeightGain ℓ m f g h`: the gain integrand
  `f_* g m'_* h' (⟨v'⟩^ℓ - ⟨v⟩^ℓ)`.

## Main results

* `AMUXY.JFA.testedCollisionT_cutoff_eq_incoming`: after reversal the cutoff pairing is
  `∫ f_* g (m'_* h' - m_* h) dμ`, with separately integrable gain and loss.
* `IsPowerLawNonCutoff.testedCollisionT_cutoff_commutator_eq`: at positive cutoff the commutator
  is the integral of `backgroundWeightGain`.
* `IsPowerLawNonCutoff.tendsto_backgroundWeightGain`: convergence of the gain integrals to the
  commutator for every Maxwellian derivative.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib
open scoped SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "P" => (V × V) × (V × V)
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)

/-- The difference of the two placements of the velocity weight:
`(T(f, g, m), ⟨v⟩^ℓ h) - (T(f, ⟨v⟩^ℓ g, m), h)`, i.e. the tested commutator
`([W^ℓ, T(f, ·, m)] g, h)` written with the symmetric background pairing. -/
def AMUXY.JFA.backgroundWeightCommutator (K : CollisionKernel 3) (ℓ : ℝ) (m f g h : S) : ℝ :=
  backgroundCollisionPairing K m f g (weightedSchwartzCLM ℓ h) -
    backgroundCollisionPairing K m f (weightedSchwartzCLM ℓ g) h

/-- The gain integrand with the two inputs at their incoming velocities:
`f(v_*) g(v) m(v'_*) h(v') (⟨v'⟩^ℓ - ⟨v⟩^ℓ)` at `x = ((v, v_*), σ)`. -/
def AMUXY.JFA.backgroundWeightGain (ℓ : ℝ) (m f g h : V → ℝ) (x : Z) : ℝ :=
  f x.1.2 * g x.1.1 * m (collisionPair x).2.2 * h (collisionPair x).2.1 *
    (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ)

/-- Collision reversal puts both perturbation inputs at incoming velocity.
The gain and loss are separately integrable at positive cutoff, and the cutoff pairing is
`testedCollisionT J f g m h = ∫ f_* g (m'_* h' - m_* h) dμ_J`. -/
theorem AMUXY.JFA.testedCollisionT_cutoff_eq_incoming {K : CollisionKernel 3} {s γ ε : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hε : 0 < ε) (m f g h : S) :
    let J := K.angularTruncation ε
    let W (x : Z) := f x.1.2 * g x.1.1 *
      (m (collisionPair x).2.2 * h (collisionPair x).2.1 - m x.1.2 * h x.1.1)
    Integrable W J.collisionMeasure ∧ testedCollisionT J f g m h = (∫ x, W x ∂J.collisionMeasure) ∧
      Integrable (fun x : Z => f x.1.2 * g x.1.1 *
        (m (collisionPair x).2.2 * h (collisionPair x).2.1)) J.collisionMeasure ∧
      Integrable (fun x : Z => f x.1.2 * g x.1.1 * (m x.1.2 * h x.1.1)) J.collisionMeasure := by
  intro J W
  let G (p : P) := f p.1.2 * g p.1.1 * (m p.2.2 * h p.2.1)
  let L (p : P) := f p.1.2 * g p.1.1 * (m p.1.2 * h p.1.1)
  have hG : Continuous G := by unfold G; fun_prop
  have hL : Continuous L := by unfold L; fun_prop
  obtain ⟨C, hC⟩ := hK.exists_angular_tail_bound
  have hIn := hC.integrable_incoming_schwartz_angularTruncation (by decide : 2 ≤ 3)
    (by simpa only [Nat.cast_ofNat] using hK.neg_three_lt_gamma) hk zero_le_one
    (fun r hr => by rw [hkin r hr, one_mul]) hε f g
  have hb := K.measurable_angularTruncation_ang hK.measurable_angular ε
  have haux {p : Z → ℝ} (hp : Measurable p) (hm : ∀ x : Z,
      ‖p x‖ ≤ SchwartzMap.seminorm ℝ 0 0 m * SchwartzMap.seminorm ℝ 0 0 h) :=
    hIn.mul_bdd hp.aestronglyMeasurable (ae_of_all _ hm)
  have hprod (u v : V) : ‖m u * h v‖ ≤
      SchwartzMap.seminorm ℝ 0 0 m * SchwartzMap.seminorm ℝ 0 0 h := by
    rw [norm_mul]
    exact mul_le_mul (SchwartzMap.norm_le_seminorm ℝ m u) (SchwartzMap.norm_le_seminorm ℝ h v)
      (norm_nonneg _) (apply_nonneg _ _)
  have hiG : Integrable (fun x : Z => G (collisionPair x)) J.collisionMeasure :=
    haux (by fun_prop) (fun x => hprod (collisionPair x).2.2 (collisionPair x).2.1)
  have hiL : Integrable (fun x : Z => L (collisionPair x)) J.collisionMeasure :=
    haux (by fun_prop) (fun x => hprod x.1.2 x.1.1)
  have hiG' := (integrable_comp_collisionPair_iff J hk hb hG.stronglyMeasurable).mp hiG
  have he (x : Z) : W x = G (collisionPair x) - L (collisionPair x) := by
    simp only [W, G, L, collisionPair, mul_sub]
  refine ⟨(hiG.sub hiL).congr (ae_of_all _ fun x => (he x).symm), ?_, hiG, hiL⟩
  unfold testedCollisionT
  simp_rw [he]
  rw [integral_sub hiG hiL, integral_comp_collisionPair_eq J hk hb hG.stronglyMeasurable,
    ← integral_sub hiG' hiL]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [G, L, sub_mul, perturbationInputDifference, collisionPair,
      Prod.fst_swap, Prod.snd_swap]

/-- At positive cutoff the commutator is exactly the gain with the weight
increment. The loss cancels before taking the angular limit: the loss term `f_* g m_* h ⟨v⟩^ℓ`
is the same for both placements of the weight. -/
theorem NonCutoff.IsPowerLawNonCutoff.testedCollisionT_cutoff_commutator_eq
    {K : CollisionKernel 3} {s γ ε : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hε : 0 < ε) (ℓ : ℝ) (m f g h : S) :
    let J := K.angularTruncation ε
    Integrable (backgroundWeightGain ℓ m f g h) J.collisionMeasure ∧
      testedCollisionT J f g m (weightedSchwartzCLM ℓ h) -
        testedCollisionT J f (weightedSchwartzCLM ℓ g) m h =
          ∫ x : Z, backgroundWeightGain ℓ m f g h x ∂J.collisionMeasure := by
  intro J
  obtain ⟨R, hR, hk, hkin, _, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  let Q := R.angularTruncation ε
  have he : J.collisionMeasure = Q.collisionMeasure :=
    collisionMeasure_congr_kin_of_pos (fun r hr => (hK.kinetic_power r hr).trans (hkin r
      hr.le).symm)
      (by simp only [J, Q, CollisionKernel.angularTruncation, hAng])
  have ⟨hi, h₁, _, _⟩ := testedCollisionT_cutoff_eq_incoming hR hk hkin hε m f g
    (weightedSchwartzCLM ℓ h)
  have ⟨hi', h₂, _, _⟩ := testedCollisionT_cutoff_eq_incoming hR hk hkin hε m f
    (weightedSchwartzCLM ℓ g) h
  simp only [testedCollisionT] at h₁ h₂ ⊢
  rw [he, h₁, h₂, ← integral_sub hi hi']
  have hP (x : Z) : f x.1.2 * g x.1.1 *
        (m (collisionPair x).2.2 * weightedSchwartzCLM ℓ h (collisionPair x).2.1 -
          m x.1.2 * weightedSchwartzCLM ℓ h x.1.1) -
      f x.1.2 * weightedSchwartzCLM ℓ g x.1.1 *
        (m (collisionPair x).2.2 * h (collisionPair x).2.1 - m x.1.2 * h x.1.1) =
          backgroundWeightGain ℓ m f g h x := by
    simp only [backgroundWeightGain, weightedSchwartzCLM_apply]
    ring
  exact ⟨(hi.sub hi').congr (ae_of_all _ hP), integral_congr_ae (ae_of_all _ hP)⟩

/-- The gain commutator converges to the common tested commutator for
each differentiated Maxwellian: as `ε → 0⁺`, the gain integrals for `K.angularTruncation ε` tend to
`backgroundWeightCommutator K ℓ m f g h` with `m = maxwellianDerivative E`. -/
theorem NonCutoff.IsPowerLawNonCutoff.tendsto_backgroundWeightGain
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (E : List V) (ℓ : ℝ) (f g h : S) :
    let m := maxwellianDerivative E
    Tendsto (fun ε => ∫ x : Z, backgroundWeightGain ℓ m f g h x
      ∂(K.angularTruncation ε).collisionMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 (backgroundWeightCommutator K ℓ m f g h)) := by
  intro m
  obtain ⟨A, hA, hm, hd⟩ := exists_maxwellianDerivative_bounds E
  unfold backgroundWeightCommutator
  refine ((hK.tendsto_testedCollisionT_cutoff m f g (weightedSchwartzCLM ℓ h) hA hm hd).sub
    (hK.tendsto_testedCollisionT_cutoff m f (weightedSchwartzCLM ℓ g) h hA hm hd)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hK.testedCollisionT_cutoff_commutator_eq hε ℓ m f g h).2

end KineticTheory.Boltzmann
