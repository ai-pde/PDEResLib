import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightAllocation.SmoothWeightedGraph

/-! # Allocation of the ordinary velocity derivatives in Proposition 4.6

The velocity profiles used in the spatial integration of Proposition 4.6 of [AMUXY12]
(`velocityH1ProfileBound`, `velocityH2ProfileBound`, `velocityLipProfileBound`) are sums of slice
`L²` norms of derivatives of `∂^a f` of order at most one, two and three. This file bounds them by
`phaseCoreSliceSum r f a`, the sum of the slice norms of all `∂^{a+j} f` with `|j| ≤ r`. On the
graph, these derivatives are components of the energy; when two more spatial derivatives are
available the Sobolev embedding in `x` gives a uniform bound.

## Main definitions

* `phaseCoreSliceSum r f a x = ∑_{|j| ≤ r} ‖∂^{a+j} f(x, ·)‖_{L²_v}`.

## Main results

* `velocityH1ProfileBound_le_coreSliceSum`, `velocityH2ProfileBound_le_coreSliceSum`,
  `velocityLipProfileBound_le_coreSliceSum`: the profiles are bounded by the core sums with
  `r = 1, 2, 3`.
* `eLpNorm_phaseCoreSliceSum_le`: `‖phaseCoreSliceSum r f a‖_{L²_x} ≤ c_r ‖u‖` when
  `|a| + r ≤ N` and all graph weights are nonnegative.
* `IsPowerLawNonCutoff.exists_phaseCoreSliceSum_ae_le`: for `|a| + r + 2 ≤ N`,
  `phaseCoreSliceSum r f a x ≤ C ‖u‖` for almost every `x`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "I" => PhaseDerivativeIndex
local notation "b" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The multi-index of one velocity coordinate derivative `∂_{v_j}`. -/
private def velocityCoordinate (j : Fin 3) : A := Pi.single (Sum.inr j) 1

/-- Sum of the ordinary slice norms of the extra derivative components.
The larger family including spatial derivatives uses the same total-order
budget as the velocity Sobolev majorants: `∑_{|j| ≤ r} ‖∂^{a+j} f(x, ·)‖_{L²_v}`. -/
def phaseCoreSliceSum (r : ℕ) (f : Phase → ℝ) (a : A) (x : V) : ℝ≥0∞ :=
  ∑ j : I (derivativeOrders r r), velocityL2Profile (smoothPhaseDerivatives f (a + j.val)) x

/-- The velocity order is at most the total order. -/
private theorem velocityOrder_le_totalOrder (a : A) : velocityOrder a ≤ ∑ i, a i := by
  rw [Fintype.sum_sum_type]
  exact Nat.le_add_left _ _

/-- The total order is additive. -/
private theorem phaseOrder_add (u v : A) : (∑ j, (u + v) j) = (∑ j, u j) + (∑ j, v j) := by
  simp only [Pi.add_apply, Finset.sum_add_distrib]

/-- A velocity coordinate derivative has order one. -/
private theorem phaseOrder_coordinate (j : Fin 3) : (∑ i, velocityCoordinate j i) = 1 := by
  simp [velocityCoordinate, Finset.sum_pi_single']

/-- An index of total order at most `n` belongs to `derivativeOrders n n`. -/
private theorem phaseOrder_mem {n : ℕ} {a : A} (ha : (∑ i, a i) ≤ n) :
    a ∈ (derivativeOrders n n).indices := ⟨ha, (velocityOrder_le_totalOrder a).trans ha⟩

/-- The phase vector of the velocity coordinate `j` is `(0, e_j)`. -/
private theorem phaseDirection_velocity (j : Fin 3) :
    (phaseDirection (Sum.inr j) : Phase) = (0, b j) := by
  simp [phaseDirection, EuclideanSpace.basisFun_apply]

/-- `∂_{v_j} ∂^a f = ∂^{a + e_{v_j}} f`. -/
private theorem phaseVelocityDerivative_eq_component {f : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (a : A) (j : Fin 3) :
    phaseDirectionalDerivative (0, b j) (smoothPhaseDerivatives f a) =
      smoothPhaseDerivatives f (a + velocityCoordinate j) := by
  funext z
  change fderiv ℝ (smoothPhaseDerivatives f a) z (0, b j) = _
  rw [← phaseDirection_velocity j, fderiv_smoothPhaseDerivatives hf]
  rfl

/-- Each summand is bounded by the whole core sum. -/
private theorem velocityL2Profile_le_coreSliceSum (r : ℕ) (f : Phase → ℝ) (a u : A)
    (hu : (∑ i, u i) ≤ r) (x : V) :
    velocityL2Profile (smoothPhaseDerivatives f (a + u)) x ≤ phaseCoreSliceSum r f a x := by
  let j : I (derivativeOrders r r) := ⟨u, phaseOrder_mem hu⟩
  let F (k : I (derivativeOrders r r)) :=
    velocityL2Profile (smoothPhaseDerivatives f (a + k.val)) x
  change F j ≤ ∑ k, F k
  exact Finset.single_le_sum (f := F) (fun _ _ => bot_le) (Finset.mem_univ j)

/-- Arithmetic used for the constant `4`. -/
private theorem one_add_three : (1 : ℝ≥0∞) + (3 : ℕ) = 4 := by norm_num

/-- The first-order slice majorant needs at most one more derivative:
`velocityH1ProfileBound (∂^a f) x ≤ 4 phaseCoreSliceSum 1 f a x`. -/
theorem velocityH1ProfileBound_le_coreSliceSum {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : A) (x : V) :
    velocityH1ProfileBound (smoothPhaseDerivatives f a) x ≤ 4 * phaseCoreSliceSum 1 f a x := by
  simp only [velocityH1ProfileBound, phaseVelocityDerivative_eq_component hf]
  have h₀ := velocityL2Profile_le_coreSliceSum 1 f a 0 (by simp) x
  simp only [add_zero] at h₀
  have h := add_le_add h₀ (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    velocityL2Profile_le_coreSliceSum 1 f a (velocityCoordinate j) (by
      rw [phaseOrder_coordinate]) x)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← one_add_mul, one_add_three] using h

/-- The `H²` majorant of `∂^{a+u} f` is bounded by the core sum of order `r ≥ |u| + 2`. -/
private theorem velocityH2ProfileBound_le_coreSliceSum_of_order {f : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (a u : A) (r : ℕ) (hu : (∑ i, u i) + 2 ≤ r) (x : V) :
    velocityH2ProfileBound (smoothPhaseDerivatives f (a + u)) x ≤ 4 * phaseCoreSliceSum r f a x
      := by
  simp only [velocityH2ProfileBound, phaseVelocityDerivative_eq_component hf, add_assoc]
  have h₀ := velocityL2Profile_le_coreSliceSum r f a u (by omega) x
  have h := add_le_add h₀ (Finset.sum_le_sum (s := Finset.univ) fun (j : Fin 3) _ =>
    velocityL2Profile_le_coreSliceSum r f a (u + (velocityCoordinate j + velocityCoordinate j)) (by
      simpa only [phaseOrder_add, phaseOrder_coordinate,
        show (1 : ℕ) + 1 = 2 by decide] using hu) x)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← one_add_mul, one_add_three] using h

/-- The high A2 branch needs at most two more velocity derivatives:
`velocityH2ProfileBound (∂^a f) x ≤ 4 phaseCoreSliceSum 2 f a x`. -/
theorem velocityH2ProfileBound_le_coreSliceSum {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : A) (x : V) :
    velocityH2ProfileBound (smoothPhaseDerivatives f a) x ≤ 4 * phaseCoreSliceSum 2 f a x := by
  simpa only [add_zero] using velocityH2ProfileBound_le_coreSliceSum_of_order hf a 0 2 (by simp) x

/-- The low and intermediate A2 branches need at most three more velocity derivatives:
`velocityLipProfileBound (∂^a f) x ≤ 16 phaseCoreSliceSum 3 f a x`. -/
theorem velocityLipProfileBound_le_coreSliceSum {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : A) (x : V) :
    velocityLipProfileBound (smoothPhaseDerivatives f a) x ≤ 16 * phaseCoreSliceSum 3 f a x := by
  simp only [velocityLipProfileBound, phaseVelocityDerivative_eq_component hf]
  have h₀ := velocityH2ProfileBound_le_coreSliceSum_of_order hf a 0 3 (by simp) x
  simp only [add_zero] at h₀
  have h := add_le_add h₀ (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    velocityH2ProfileBound_le_coreSliceSum_of_order hf a (velocityCoordinate j) 3 (by
      rw [phaseOrder_coordinate]) x)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, ← add_mul, show (4 : ℝ≥0∞) + (3 : ℕ) * 4 = 16 by norm_num] using h

/-- The raw-derivative spatial L² majorant is bounded by the full
weighted energy when all its component exponents are nonnegative:
`‖phaseCoreSliceSum r f a‖_{L²_x} ≤ #{|j| ≤ r} · ‖u‖`. -/
theorem eLpNorm_phaseCoreSliceSum_le {K : CollisionKernel 3} {N₀ r : ℕ} {ρ ℓ : ℝ}
    {a : A} (ha : (∑ i, a i) + r ≤ N₀) (hρ : 0 ≤ ρ) (hℓ : (N₀ : ℝ) ≤ ℓ)
    (u : MixedDerivativeGraph K N₀ ρ ℓ) {f : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f)
    (h : ∀ j : I (derivativeOrders N₀ N₀),
      mixedWeightedComponent u.toEnergy j.val 0 =ᵐ[volume]
        phaseBracketMul 0 (smoothPhaseDerivatives f j.val)) :
    eLpNorm (phaseCoreSliceSum r f a) 2 volume ≤
      (Fintype.card (I (derivativeOrders r r)) : ℕ) * ‖u.toEnergy‖ₑ := by
  let F (j : I (derivativeOrders r r)) := smoothPhaseDerivatives f (a + j.val)
  have hm (j : I (derivativeOrders r r)) : Measurable (F j) :=
    (contDiff_smoothPhaseDerivatives hf _).continuous.measurable
  have he : phaseCoreSliceSum r f a = ∑ j, velocityL2Profile (F j) := by
    funext x
    simp only [phaseCoreSliceSum, Finset.sum_apply, F]
  rw [he]
  refine (eLpNorm_sum_le (μ := (volume : Measure V)) (p := 2)
    (fun j _ => (measurable_velocityL2Profile (hm j)).aestronglyMeasurable) (by norm_num)).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : (∑ i, (a + j.val) i) ≤ N₀ := by
    rw [phaseOrder_add]
    exact (Nat.add_le_add_left j.property.1 _).trans ha
  let i : I (derivativeOrders N₀ N₀) := ⟨a + j.val, phaseOrder_mem hj⟩
  have hp : 0 ≤ ρ * polynomialWeightExponent ℓ i.val := by
    apply mul_nonneg hρ
    exact sub_nonneg.mpr ((by exact_mod_cast i.property.2 : (velocityOrder i.val : ℝ) ≤ N₀).trans
      hℓ)
  rw [eLpNorm_velocityL2Profile (hm j)]
  have hf₀ : phaseBracketMul 0 (smoothPhaseDerivatives f i.val) = F j := by
    funext z
    simp only [phaseBracketMul, Real.rpow_zero, one_mul, F, i]
  rw [← hf₀]
  exact enorm_phaseBracketMul_smoothPhaseDerivatives_le u f i (h i) hp

/-- Two more spatial derivatives give the essential supremum of every
ordinary derivative in the velocity-profile majorant: for `|a| + r + 2 ≤ N` the core sum is
bounded by `C ‖u‖` for almost every `x` (Sobolev embedding `H²(ℝ³_x) ⊂ L^∞`). -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_phaseCoreSliceSum_ae_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {N₀ r : ℕ} {ρ ℓ : ℝ} {a : A} (ha : (∑ i, a i) + r + 2 ≤ N₀)
    (hρ : 0 ≤ ρ) (hℓ : (N₀ : ℝ) ≤ ℓ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : MixedDerivativeGraph K N₀ ρ ℓ, ∀ {f : Phase → ℝ},
      ContDiff ℝ ∞ f → HasCompactSupport f →
      (∀ j : I (derivativeOrders N₀ N₀),
        mixedWeightedComponent u.toEnergy j.val 0 =ᵐ[volume]
          phaseBracketMul 0 (smoothPhaseDerivatives f j.val)) →
      ∀ᵐ x ∂(volume : Measure V), phaseCoreSliceSum r f a x ≤ C * ‖u.toEnergy‖ₑ := by
  have hIndex (j : I (derivativeOrders r r)) : (∑ i, (a + j.val) i) + 2 ≤ N₀ := by
    rw [phaseOrder_add]
    exact (Nat.add_le_add_right (Nat.add_le_add_left j.property.1 _) _).trans ha
  let i (j : I (derivativeOrders r r)) : I (derivativeOrders N₀ N₀) :=
    ⟨a + j.val, phaseOrder_mem ((Nat.le_add_right _ _).trans (hIndex j))⟩
  have hp (j : I (derivativeOrders r r)) :
      0 ≤ ρ * polynomialWeightExponent ℓ (a + j.val) := by
    apply mul_nonneg hρ
    have h : (velocityOrder (a + j.val) : ℝ) ≤ N₀ := by exact_mod_cast (i j).property.2
    exact sub_nonneg.mpr (h.trans hℓ)
  choose C hC hC' using fun j : I (derivativeOrders r r) =>
    hK.exists_smoothWeightedSlice_le hsoft (hIndex j) (hp j)
  refine ⟨∑ j, C j, ENNReal.sum_ne_top.mpr (fun j _ => hC j),
    fun u {f} hf hfc h => ?_⟩
  have hAE (j : I (derivativeOrders r r)) : ∀ᵐ x ∂(volume : Measure V),
      velocityL2Profile (smoothPhaseDerivatives f (a + j.val)) x ≤ C j * ‖u.toEnergy‖ₑ := by
    refine (hC' j u (h (i j)) hf hfc).mono fun x hx => ?_
    have he : phaseBracketMul 0 (smoothPhaseDerivatives f (a + j.val)) =
        smoothPhaseDerivatives f (a + j.val) := by
      funext z
      simp only [phaseBracketMul, Real.rpow_zero, one_mul]
    rw [he] at hx
    exact hx.1
  filter_upwards [ae_all_iff.mpr hAE] with x hx
  rw [phaseCoreSliceSum, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => hx j

end KineticTheory.Boltzmann.AMUXY.JFA
