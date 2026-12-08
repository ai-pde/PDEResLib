import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.VelocityCutoff

/-! # The energy and collision norm of one phase component

Each component `∂^α_β g` of an element of the energy-dissipation spaces of [AMUXY12] is measured
both in `L²(ℝ⁶)` and in the phase dissipation `∫ |||·(x, ·)|||² dx`. This file introduces the sum of
the two norms for a single phase function and shows that multiplication by a bounded function that
is uniformly Lipschitz in `v` is bounded for it in the soft range. Multipliers tending pointwise to
zero then give strong convergence to zero, the key step for the cutoff approximations.

## Main definitions

* `phaseComponentNorm K f = ‖f‖_{L²} + ‖Δf‖_{L²(collision)}`, the second term being
  `(∫ |||f(x, ·)|||² dx)^{1/2}`.

## Main results

* `phaseComponentNorm_ne_top`, `tendsto_phaseComponentNorm_zero_iff`: finiteness and convergence
  in terms of the two energies.
* `sq_velocityDifference_le`: `(q(x, w) - q(x, v))² ≤ max(B², (2A)²) min(|w - v|², 1)` for
  `|q| ≤ A`, `B`-Lipschitz in `v`.
* `IsPowerLawNonCutoff.exists_componentNorm_mul_le`: `‖q f‖ ≤ C ‖f‖` for such `q`.
* `IsPowerLawNonCutoff.componentNorm_mul_of_tendsto_zero`: `‖q_n f‖ → 0` when `q_n → 0`
  pointwise with uniform bounds.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal NNReal Topology

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Equivalent sum norm for the two coordinates of a single component: the `L²` norm of `f` plus
the `L²` norm of its collision increment vector, i.e. `(∫ |||f(x, ·)|||² dx)^{1/2}`. -/
def phaseComponentNorm (K : CollisionKernel 3) (f : Phase → ℝ) : ℝ≥0∞ :=
  eLpNorm f 2 volume + eLpNorm (phaseCollisionVector f) 2 (phaseCollisionMeasure K)

/-- Finite component norm is equivalent to square integrability and finite dissipation. -/
theorem phaseComponentNorm_ne_top {K : CollisionKernel 3} {f : Phase → ℝ}
    (hf : Measurable f) :
    phaseComponentNorm K f ≠ ⊤ ↔ MemLp f 2 volume ∧ sliceDissipation K f ≠ ⊤ := by
  rw [phaseComponentNorm, ENNReal.add_ne_top, sliceDissipation_eq_eLpNorm_sq K hf]
  exact and_congr ⟨fun h => ⟨hf.aestronglyMeasurable, h.lt_top⟩, MemLp.eLpNorm_ne_top⟩
    (by simp)

/-- Convergence in the sum norm is convergence in both component energies. -/
theorem tendsto_phaseComponentNorm_zero_iff {K : CollisionKernel 3} {f : ℕ → Phase → ℝ}
    (hf : ∀ n, Measurable (f n)) :
    Tendsto (fun n => phaseComponentNorm K (f n)) atTop (𝓝 0) ↔
      Tendsto (fun n => eLpNorm (f n) 2 volume) atTop (𝓝 0) ∧
        Tendsto (fun n => sliceDissipation K (f n)) atTop (𝓝 0) := by
  let L (n : ℕ) := eLpNorm (f n) 2 volume
  let D (n : ℕ) := eLpNorm (phaseCollisionVector (f n)) 2 (phaseCollisionMeasure K)
  simp_rw [phaseComponentNorm, sliceDissipation_eq_eLpNorm_sq K (hf _)]
  change Tendsto (fun n => L n + D n) atTop (𝓝 0) ↔
    Tendsto L atTop (𝓝 0) ∧ Tendsto (fun n => D n ^ 2) atTop (𝓝 0)
  constructor
  · intro h
    have hD := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun n => le_add_self)
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun n => le_self_add),
      by simpa [Function.comp_def] using
        (ENNReal.continuous_pow 2).continuousAt.tendsto.comp hD⟩
  · rintro ⟨hL, hD⟩
    have h := ENNReal.tendsto_zero_of_tendsto_rpow (by norm_num : (0 : ℝ) < 2)
      (by simpa only [ENNReal.rpow_two] using hD)
    simpa only [zero_add] using hL.add h

/-- The component norm satisfies the triangle inequality. -/
theorem phaseComponentNorm_add_le {K : CollisionKernel 3} {f g : Phase → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    phaseComponentNorm K (f + g) ≤ phaseComponentNorm K f + phaseComponentNorm K g := by
  have he : phaseCollisionVector (f + g) = phaseCollisionVector f + phaseCollisionVector g :=
    funext (phaseCollisionVector_add f g)
  unfold phaseComponentNorm
  rw [he, add_add_add_comm]
  exact add_le_add (eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable (by norm_num))
    (eLpNorm_add_le (measurable_phaseCollisionVector hf).aestronglyMeasurable
      (measurable_phaseCollisionVector hg).aestronglyMeasurable (by norm_num))

/-- Both component norms vanish on zero. -/
@[simp] theorem phaseComponentNorm_zero (K : CollisionKernel 3) :
    phaseComponentNorm K 0 = 0 := by
  have hzero : phaseCollisionVector (0 : Phase → ℝ) = 0 := by
    funext y
    apply WithLp.ofLp_injective
    simp [phaseCollisionVector]
  simp [phaseComponentNorm, hzero]

/-- A common bound for the amplitude and velocity Lipschitz constant
gives the displacement estimate used in the non-isotropic norm. -/
theorem sq_velocityDifference_le {q : Phase → ℝ} {A B : ℝ≥0}
    (hq : ∀ z, |q z| ≤ A)
    (hLip : ∀ x, LipschitzWith B (fun v : Vel 3 => q (x, v))) (x v w : Vel 3) :
    (q (x, w) - q (x, v)) ^ 2 ≤ max ((B : ℝ) ^ 2) ((2 * (A : ℝ)) ^ 2) * min (‖w - v‖ ^ 2) 1 := by
  have hsmall := (hLip x).dist_le_mul w v
  rw [Real.dist_eq, dist_eq_norm] at hsmall
  have hlarge := (abs_sub (q (x, w)) (q (x, v))).trans (add_le_add (hq _) (hq _))
  have hh₁ := pow_le_pow_left₀ (abs_nonneg _) hsmall 2
  have hh₂ := pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hlarge] :
    |q (x, w) - q (x, v)| ≤ 2 * (A : ℝ)) 2
  rw [mul_min_of_nonneg _ _ (le_max_of_le_left (sq_nonneg _))]
  rw [sq_abs, mul_pow] at hh₁
  rw [sq_abs] at hh₂
  exact le_min (hh₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    (by simpa only [mul_one] using hh₂.trans (le_max_right _ _))

/-- A bounded velocity-Lipschitz multiplier is bounded for the component norm. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_componentNorm_mul_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {q : Phase → ℝ} (hq : Measurable q) {A B : ℝ≥0}
    (hA : ∀ z, |q z| ≤ A)
    (hB : ∀ x, LipschitzWith B (fun v : Vel 3 => q (x, v))) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, Measurable f →
      phaseComponentNorm K (q * f) ≤ C * phaseComponentNorm K f := by
  obtain ⟨C, hC, hD⟩ := hK.exists_sliceDissipation_mul_le hsoft
  let M := max ((B : ℝ) ^ 2) ((2 * (A : ℝ)) ^ 2)
  have hM : 0 ≤ M := le_max_of_le_left (sq_nonneg _)
  let Q := 2 * (ENNReal.ofReal ((A : ℝ) ^ 2) + ENNReal.ofReal M * C)
  have hQ : Q ≠ ⊤ := by dsimp [Q]; finiteness
  refine ⟨(A : ℝ≥0∞) + Q ^ (1 / 2 : ℝ), ?_, ?_⟩
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.rpow_ne_top_of_nonneg
      (by norm_num) hQ⟩
  intro f hf
  let N := phaseComponentNorm K f
  have hL : eLpNorm (q * f) 2 volume ≤ (A : ℝ≥0∞) * N := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (g := f) (c := A) ?_ 2).trans ?_
    · filter_upwards with z
      rw [Pi.mul_apply, enorm_mul]
      have h : ‖q z‖ₑ ≤ (A : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (hA z)
      gcongr
    · exact mul_le_mul_right (show eLpNorm f 2 volume ≤ N from le_self_add) _
  have hDD : sliceDissipation K (q * f) ≤ Q * N ^ 2 := by
    refine (hD (q := q) (f := f) (A := (A : ℝ) ^ 2) (B := M)
      hq hf (sq_nonneg _) hM ?_ (sq_velocityDifference_le hA hB)).trans ?_
    · intro z
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA z) 2
    · simp only [Q]
      simp only [mul_assoc, add_mul, sliceDissipation_eq_eLpNorm_sq K hf]
      gcongr
      · exact le_add_self
      · exact le_self_add
  have hD' : eLpNorm (phaseCollisionVector (q * f)) 2 (phaseCollisionMeasure K) ≤
      Q ^ (1 / 2 : ℝ) * N := by
    rw [sliceDissipation_eq_eLpNorm_sq K (hq.mul hf)] at hDD
    have h := ENNReal.rpow_le_rpow hDD (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at h
  rw [phaseComponentNorm, add_mul]
  exact add_le_add hL hD'

/-- Multiplication by uniformly bounded velocity-Lipschitz fields preserves
finite component energy and converges strongly if the multipliers vanish pointwise. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.componentNorm_mul_of_tendsto_zero
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {f : Phase → ℝ} (hf : Measurable f) (hfin : phaseComponentNorm K f ≠ ⊤)
    {q : ℕ → Phase → ℝ} (hm : ∀ n, Measurable (q n)) {A B : ℝ≥0}
    (hq : ∀ n z, |q n z| ≤ A)
    (hLip : ∀ n x, LipschitzWith B (fun v : Vel 3 => q n (x, v)))
    (ht : ∀ z, Tendsto (fun n => q n z) atTop (𝓝 0)) :
    (∀ n, phaseComponentNorm K (q n * f) ≠ ⊤) ∧
      Tendsto (fun n => phaseComponentNorm K (q n * f)) atTop (𝓝 0) := by
  obtain ⟨hf₂, hfD⟩ := (phaseComponentNorm_ne_top hf).mp hfin
  let M := max ((B : ℝ) ^ 2) ((2 * (A : ℝ)) ^ 2)
  have hM : 0 ≤ M := le_max_of_le_left (sq_nonneg _)
  have hq₂ (n : ℕ) (z : Phase) : q n z ^ 2 ≤ (A : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hq n z) 2
  have hdiff n := sq_velocityDifference_le (hq n) (hLip n)
  have hqm n : Measurable (q n * f) := (hm n).mul hf
  have hD := tendsto_sliceDissipation_mul_of_tendsto_zero hK hsoft hf hf₂ hfD hm
    (sq_nonneg (A : ℝ)) hM hq₂ hdiff ht
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨C, hC, hBound⟩ := hK.exists_componentNorm_mul_le hsoft (hm n) (hq n) (hLip n)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hfin) (hBound hf)
  · refine (tendsto_phaseComponentNorm_zero_iff hqm).mpr ⟨?_, hD⟩
    refine tendsto_eLpNorm_zero_of_dominated (by norm_num)
      (fun n => (hqm n).aestronglyMeasurable) (hf₂.norm.const_mul (A : ℝ))
      (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hq n z) (norm_nonneg _)
    · simpa only [Pi.mul_apply, zero_mul] using (ht z).mul_const (f z)

end KineticTheory.Boltzmann.AMUXY.JFA
