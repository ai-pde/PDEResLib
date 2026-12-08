import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.ExpandingCutoff

/-! # Compact truncation in the ordinary weighted phase energy

This is the energy-space half of the truncation step in the density argument for the spaces of
[AMUXY12]: multiplying a weak derivative family by the expanding cutoff `χ_n` approximates every
weighted component `⟨v⟩^{p(a)} ∂^a g` in `L²(ℝ⁶)`, provided the weights decrease with the order. The
correction terms `(∂^b χ_n - δ_{b0}) ∂^{a-b} g` tend to zero by dominated convergence.

## Main results

* `weightedEnergy_cutoff`: convergence of each weighted component for antitone `p`.
* `ordinaryEnergy_cutoff`: the unweighted case.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
/-- Polynomial weight depending only on the velocity coordinate: `⟨v⟩^p`. -/
private def energyWeight (p : ℝ) (z : Phase) : ℝ := bracket z.2 ^ p

local notation "w" => energyWeight

/-- Decreasing the exponent preserves the weighted square-integrable domain. -/
private theorem memLp_bracket_lower {p q : ℝ} (hpq : p ≤ q) {f : Phase → ℝ}
    (hf : Measurable f) (h : MemLp (fun z => w q z * f z) 2 volume) :
    MemLp (fun z => w p z * f z) 2 volume :=
  h.of_le_mul (c := 1)
    (((continuous_bracket_rpow p).measurable.comp measurable_snd).mul hf).aestronglyMeasurable
    (ae_of_all _ fun z => by
      simp only [energyWeight, norm_mul, Real.norm_of_nonneg (bracket_rpow_pos z.2 _).le, one_mul]
      exact mul_le_mul_of_nonneg_right (bracket_rpow_mono hpq) (norm_nonneg _))

/-- Each cutoff correction vanishes in square norm by dominated convergence. -/
private theorem cutoffCorrection_tendsto_L2 (b : A) (r : ℝ) {f : Phase → ℝ}
    (hf : MemLp f 2 volume) :
    Tendsto (fun n => eLpNorm (fun z => r * phaseCutoffCorrection n b z * f z) 2 volume)
      atTop (𝓝 0) := by
  obtain ⟨M, _, hM, _⟩ := exists_phaseCutoffCorrection_bounds b
  have hm (n : ℕ) : AEStronglyMeasurable (fun z => r * phaseCutoffCorrection n b z * f z)
      (volume : Measure Phase) :=
    (aestronglyMeasurable_const.mul
      (((contDiff_phaseCutoffDerivatives n b).continuous.measurable.sub
        measurable_const).aestronglyMeasurable)).mul hf.1
  refine tendsto_eLpNorm_zero_of_dominated (by norm_num) hm
    (hf.norm.const_mul (|r| * (M : ℝ))) (fun n => ae_of_all _ fun z => ?_)
    (ae_of_all _ fun z => ?_)
  · simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM n z) (abs_nonneg _))
      (abs_nonneg _)
  · simpa only [mul_zero, zero_mul] using
      (((tendsto_phaseCutoffCorrection b z).const_mul r).mul_const (f z))

/-- The common phase cutoff approximates each weak derivative in its own
ordinary energy norm when the velocity weights decrease with order:
`‖⟨v⟩^{p(a)} (∂^a(χ_n g) - ∂^a g)‖_{L²} → 0`. -/
theorem weightedEnergy_cutoff {I : PhaseDerivativeSet 3 3} {p : A → ℝ}
    (hp : Antitone p) {D : A → Phase → ℝ} (hm : ∀ a, Measurable (D a))
    (hLp : ∀ a ∈ I.indices, MemLp (fun z => w (p a) z * D a z) 2 volume)
    (a : PhaseDerivativeIndex I) :
    let F (n : ℕ) := weakPhaseProduct (phaseCutoffDerivatives n) D a.val
    (∀ n, MemLp (fun z => w (p a.val) z * F n z) 2 volume ∧
      Measurable (F n) ∧ HasCompactSupport (F n)) ∧
      Tendsto (fun n => eLpNorm (fun z => w (p a.val) z * (F n z - D a.val z)) 2 volume)
        atTop (𝓝 0) := by
  intro F
  have hc (n : ℕ) : MemLp (fun z => w (p a.val) z * F n z) 2 volume ∧
      Measurable (F n) ∧ HasCompactSupport (F n) := by
    apply weakPhaseProduct_cases (C := fun _ : Unit => phaseCutoffDerivatives n) (D := D) a.val
      (P := fun G => MemLp (fun z => w (p a.val) z * G () z) 2 volume ∧
        Measurable (G ()) ∧ HasCompactSupport (G ()))
    · exact ⟨by simp, measurable_zero, HasCompactSupport.zero⟩
    · rintro G H ⟨hG, hGm, hGc⟩ ⟨hH, hHm, hHc⟩
      refine ⟨?_, hGm.add hHm, hGc.add hHc⟩
      have hEq : (fun z => w (p a.val) z * (G + H) () z) =
          (fun z => w (p a.val) z * G () z) + (fun z => w (p a.val) z * H () z) := by
        funext z
        exact mul_add _ _ _
      rw [hEq]
      exact hG.add hH
    · intro b c hca r
      let g (z : Phase) := w (p a.val) z * D c z
      have hg := memLp_bracket_lower (hp hca) (hm c) (hLp c (I.downward_closed hca a.property))
      have hC := hasCompactSupport_phaseCutoffDerivatives n b
      have hcont := (contDiff_phaseCutoffDerivatives n b).continuous
      obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hC
      have hmem : MemLp (fun z => phaseCutoffDerivatives n b z * g z) 2 volume :=
        hg.of_le_mul (c := M) (hcont.aestronglyMeasurable.mul hg.1)
          (ae_of_all _ fun z => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _))
      exact ⟨by simpa only [g, mul_left_comm, mul_comm, mul_assoc] using hmem.const_mul r,
        measurable_const.mul (hcont.measurable.mul (hm c)), hC.mul_right.mul_left⟩
  refine ⟨hc, ?_⟩
  simp_rw [show ∀ n z, F n z - D a.val z = weakPhaseProduct (phaseCutoffCorrection n) D a.val z
    from fun n z => weakPhaseProduct_sub _ _ _ _]
  let P (G : ℕ → Phase → ℝ) :=
    (∀ n, AEStronglyMeasurable (fun z => w (p a.val) z * G n z) (volume : Measure Phase)) ∧
      Tendsto (fun n => eLpNorm (fun z => w (p a.val) z * G n z) 2 volume) atTop (𝓝 0)
  have h : P (fun n => weakPhaseProduct (phaseCutoffCorrection n) D a.val) := by
    apply weakPhaseProduct_cases (C := phaseCutoffCorrection) (D := D) a.val (P := P)
    · simp only [P, Pi.zero_apply, mul_zero]
      change (∀ _ : ℕ, AEStronglyMeasurable (0 : Phase → ℝ) volume) ∧
        Tendsto (fun _ : ℕ => eLpNorm (0 : Phase → ℝ) 2 volume) atTop (𝓝 0)
      exact ⟨fun _ => aestronglyMeasurable_zero, by simp⟩
    · rintro G H ⟨hG, hGt⟩ ⟨hH, hHt⟩
      simp only [P, Pi.add_apply, mul_add]
      exact ⟨fun n => (hG n).add (hH n), tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds (by simpa only [zero_add] using hGt.add hHt) (fun _ => bot_le)
        (fun n => eLpNorm_add_le (hG n) (hH n) (by norm_num))⟩
    · intro b c hc r
      let g (z : Phase) := w (p a.val) z * D c z
      have hg : MemLp g 2 volume :=
        memLp_bracket_lower (hp hc) (hm c) (hLp c (I.downward_closed hc a.property))
      have he (n : ℕ) (z : Phase) : w (p a.val) z * (r * (phaseCutoffCorrection n b z * D c z)) =
          r * phaseCutoffCorrection n b z * g z := by dsimp [g]; ring
      simp only [P, he]
      exact ⟨fun n => (aestronglyMeasurable_const.mul
        (((contDiff_phaseCutoffDerivatives n b).continuous.measurable.sub
          measurable_const).aestronglyMeasurable)).mul hg.1, cutoffCorrection_tendsto_L2 b r hg⟩
  exact h.2

/-- The cutoff approximation for unweighted weak derivative components. -/
theorem ordinaryEnergy_cutoff {I : PhaseDerivativeSet 3 3} {D : A → Phase → ℝ}
    (hm : ∀ a, Measurable (D a)) (hLp : ∀ a ∈ I.indices, MemLp (D a) 2 volume)
    (a : PhaseDerivativeIndex I) :
    let F (n : ℕ) := weakPhaseProduct (phaseCutoffDerivatives n) D a.val
    (∀ n, MemLp (F n) 2 volume ∧ Measurable (F n) ∧ HasCompactSupport (F n)) ∧
      Tendsto (fun n => eLpNorm (F n - D a.val) 2 volume) atTop (𝓝 0) := by
  have h := weightedEnergy_cutoff (p := fun _ => 0) antitone_const hm (by
    intro b hb
    simpa only [energyWeight, Real.rpow_zero, one_mul] using hLp b hb) a
  intro F
  change (∀ n, MemLp (F n) 2 volume ∧ Measurable (F n) ∧ HasCompactSupport (F n)) ∧
    Tendsto (fun n => eLpNorm (fun z => F n z - D a.val z) 2 volume) atTop (𝓝 0)
  simpa only [F, energyWeight, Real.rpow_zero, one_mul] using h

end KineticTheory.Boltzmann.AMUXY.JFA
