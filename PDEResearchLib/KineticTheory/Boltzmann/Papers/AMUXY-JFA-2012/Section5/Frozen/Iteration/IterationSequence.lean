import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Bounds.GeometricTimeLimit

/-!
# Selecting frozen successors with contractive differences

An abstract form of the iteration: if every iterate in the ball has a successor whose difference
from it is at most half of the previous difference, then, starting from an initial point in half the
ball, a whole sequence can be chosen that stays in the ball and converges in the time-energy norm.
The bound `(r/2) ∑_{i<n} 2^{−i} ≤ r` keeps the iterates in the ball.

## Main results

* `exists_frozenIterationSequence`: the sequence and its strong limit.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "W" => PhaseDissipationSpace

/-- The radius `(r/2) ∑_{i<n} 2^{−i}` reached after `n` steps of the iteration. -/
private def iterationSize (r : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  (r * 2⁻¹) * ∑ i ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ i

/-- The radius after `n` steps stays below `r`, since the geometric sum is at most `2`. -/
private theorem iterationSize_le (r : ℝ≥0∞) (n : ℕ) : iterationSize r n ≤ r := by
  have h : (∑ i ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ i) ≤ 2 := by
    exact (ENNReal.sum_le_tsum (f := fun i : ℕ => (2⁻¹ : ℝ≥0∞) ^ i) _).trans_eq
      ENNReal.tsum_geometric_two
  exact (mul_le_mul' le_rfl h).trans_eq (by
    rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one])

/-- The radius after `n + 1` steps adds the contribution `(r/2) 2^{−n}` of the `n`-th difference. -/
private theorem iterationSize_succ (r : ℝ≥0∞) (n : ℕ) :
    iterationSize r (n + 1) = iterationSize r n + (r * 2⁻¹) * (2⁻¹ : ℝ≥0∞) ^ n := by
  simp only [iterationSize, Finset.sum_range_succ, mul_add]

/-- Complete an iteration in which a successor can be selected with a
contractive consecutive difference. The initial linear solution occupies
half the ball. All iterates stay in the ball and converge strongly in
the time energy norm. -/
theorem exists_frozenIterationSequence {K : CollisionKernel 3}
    {I : PhaseDerivativeSet 3 3} {weight : PhaseWeight 3 3} {μ : Measure ℝ}
    {r : ℝ≥0∞} (hr : r ≠ ⊤)
    (step : (ℝ → W K I weight) → (ℝ → W K I weight) → Prop)
    {g₁ : ℝ → W K I weight} (hg₁ : MemLp g₁ 2 μ) (h₀ : step 0 g₁)
    (h₁ : phaseTimeEnergySize μ g₁ ≤ r * 2⁻¹)
    (hStep : ∀ {f g : ℝ → W K I weight}, MemLp f 2 μ → MemLp g 2 μ →
      phaseTimeEnergySize μ f ≤ r → phaseTimeEnergySize μ g ≤ r → step f g →
      ∃ h, MemLp h 2 μ ∧ step g h ∧
        phaseTimeEnergySize μ (h - g) ≤ 2⁻¹ * phaseTimeEnergySize μ (g - f)) :
    ∃ (g : ℕ → ℝ → W K I weight) (u : Lp (W K I weight) 2 μ),
      g 0 = 0 ∧ g 1 = g₁ ∧ (∀ n, MemLp (g n) 2 μ) ∧
      (∀ n, step (g n) (g (n + 1))) ∧ (∀ n, phaseTimeEnergySize μ (g n) ≤ r) ∧
      Tendsto (fun n => phaseTimeEnergySize μ (g n - ⇑u)) atTop (𝓝 0) := by
  let Y := ℝ → W K I weight
  let S (n : ℕ) := {p : Y × Y // MemLp p.1 2 μ ∧ MemLp p.2 2 μ ∧ step p.1 p.2 ∧
    phaseTimeEnergySize μ p.1 ≤ iterationSize r n ∧
    phaseTimeEnergySize μ p.2 ≤ iterationSize r (n + 1) ∧
    phaseTimeEnergySize μ (p.2 - p.1) ≤ (r * 2⁻¹) * (2⁻¹ : ℝ≥0∞) ^ n}
  have hzero : phaseTimeEnergySize μ (0 : Y) = 0 := by
    unfold phaseTimeEnergySize
    have hz : (fun t : ℝ => ((0 : Y) t).toEnergy) = 0 := by funext t; exact map_zero _
    rw [hz, eLpNorm_zero, eLpNorm_zero, max_self]
  have hbase : phaseTimeEnergySize μ g₁ ≤ iterationSize r 1 := by
    simpa only [iterationSize, Finset.sum_range_one, pow_zero, mul_one] using h₁
  let s₀ : S 0 := ⟨(0, g₁), MemLp.zero, hg₁, h₀,
    le_trans (le_of_eq hzero) zero_le, hbase, by simpa using h₁⟩
  have hs (n : ℕ) (v : S n) : ∃ z : S (n + 1), z.val.1 = v.val.2 := by
    obtain ⟨hf, hg, hfg, hr₁, hr₂, hd⟩ := v.property
    obtain ⟨h, hh, hgh, hcontract⟩ := hStep hf hg (hr₁.trans (iterationSize_le r n))
      (hr₂.trans (iterationSize_le r (n + 1))) hfg
    have hδ : phaseTimeEnergySize μ (h - v.val.2) ≤
        (r * 2⁻¹) * (2⁻¹ : ℝ≥0∞) ^ (n + 1) :=
      hcontract.trans ((mul_le_mul' le_rfl hd).trans_eq (by rw [pow_succ]; ac_rfl))
    have hSize : phaseTimeEnergySize μ h ≤ iterationSize r ((n + 1) + 1) := by
      nth_rw 1 [← sub_add_cancel h v.val.2]
      exact (phaseTimeEnergySize_add_le (hh.sub hg) hg).trans
        ((add_le_add hδ hr₂).trans_eq (by rw [iterationSize_succ r (n + 1), add_comm]))
    exact ⟨⟨(v.val.2, h), hg, hh, hgh, hr₂, hSize, hδ⟩, rfl⟩
  let s : ∀ n, S n := Nat.rec s₀ (fun n v => (hs n v).choose)
  let g : ℕ → Y := fun n => match n with
    | 0 => 0
    | n + 1 => (s n).val.2
  have hprev (n : ℕ) : (s n).val.1 = g n := by
    cases n with
    | zero => rfl
    | succ n => exact (hs n (s n)).choose_spec
  have hg (n : ℕ) : MemLp (g n) 2 μ := by
    rw [← hprev]
    exact (s n).property.1
  have hdiff (n : ℕ) : phaseTimeEnergySize μ (g (n + 1) - g n) ≤
      (r * 2⁻¹) * (2⁻¹ : ℝ≥0∞) ^ n := by
    rw [← hprev]
    exact (s n).property.2.2.2.2.2
  obtain ⟨u, hu⟩ := exists_phaseTimeEnergyLimit hg (ENNReal.mul_ne_top hr (by norm_num))
    (by norm_num : (2⁻¹ : ℝ≥0∞) < 1) hdiff
  refine ⟨g, u, rfl, rfl, hg, fun n => ?_, fun n => ?_, hu⟩
  · rw [← hprev]
    exact (s n).property.2.2.1
  · rw [← hprev]
    exact (s n).property.2.2.2.1.trans (iterationSize_le r n)

end KineticTheory.Boltzmann.AMUXY.JFA
