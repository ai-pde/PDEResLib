import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.ComponentNorm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.ExpandingCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.WeightMultipliers

/-! # Cutoff approximation of a weighted weak derivative family

The first step of the density argument for the energy-dissipation spaces of [AMUXY12] is a
truncation: an element given by its weak derivatives `D a = ∂^a g` is multiplied by the expanding
cutoff `χ_n(z) = χ(z/(n+1))`. The derivatives of `χ_n g` are given by the Leibniz expansion
`∂^a(χ_n g) = ∑_{b ≤ a} C(a, b) ∂^b χ_n ∂^{a-b} g`, and every correction term
`(∂^b χ_n - δ_{b0}) ∂^{a-b} g`, with weight `⟨v⟩^{p(a)}`, tends to zero in the component norm. This
uses
that the weights are antitone (`p(a) ≤ p(a - b)`) and the multiplier estimates of `ComponentNorm`.

## Main results

* `IsPowerLawNonCutoff.cutoff_phaseDerivatives`: in the soft range and for antitone `p`, the
  truncated families are weak derivative families with compact support, and each weighted
  component converges in the component norm.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Multi-indices with three position coordinates and three velocity coordinates. -/
local notation "A" => PhaseMultiIndex 3 3
/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- The multipliers `r (∂^a χ_n - δ_{a0}) ⟨v⟩^p`, `p ≤ 0`, are bounded and uniformly Lipschitz in
`v`, and tend to zero pointwise. -/
private theorem correctionMultiplier_bounds (a : A) {p : ℝ} (hp : p ≤ 0) (r : ℝ) :
    let q := fun n (z : Phase) => r * phaseCutoffCorrection n a z * bracket z.2 ^ p
    ∃ B L : ℝ≥0, (∀ n, Measurable (q n)) ∧ (∀ n z, |q n z| ≤ B) ∧
      (∀ n x, LipschitzWith L (fun v : V => q n (x, v))) ∧
      ∀ z, Tendsto (fun n => q n z) atTop (𝓝 0) := by
  intro q
  obtain ⟨B, L, hB, hL⟩ := exists_phaseCutoffCorrection_bounds a
  let qV (v : V) := bracket v ^ p
  have hqV := lipschitzWith_bracket_rpow_nonpos hp
  have hq₁ (v : V) : |qV v| ≤ 1 := by
    rw [show qV v = bracket v ^ p from rfl, abs_of_pos (bracket_rpow_pos _ _)]
    simpa only [Real.rpow_zero] using bracket_rpow_mono (ξ := v) hp
  refine ⟨‖r‖₊ * B, ‖r‖₊ * (B * ‖p‖₊ + L), ?_, ?_, ?_, ?_⟩
  · intro n
    exact (measurable_const.mul (((contDiff_phaseCutoffDerivatives n a).continuous).measurable.sub
      measurable_const)).mul ((continuous_bracket_rpow p).measurable.comp measurable_snd)
  · intro n z
    change |r * phaseCutoffCorrection n a z * qV z.2| ≤ _
    simp only [abs_mul, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs]
    calc
      _ ≤ |r| * |phaseCutoffCorrection n a z| := mul_le_of_le_one_right (by positivity) (hq₁ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB _ _) (abs_nonneg _)
  · intro n x
    let f (v : V) := phaseCutoffCorrection n a (x, v)
    have hf (v w : V) : |f v - f w| ≤ (L : ℝ) * ‖v - w‖ := by
      have h := (hL n).dist_le_mul (x, v) (x, w)
      simpa [f, Real.dist_eq, dist_eq_norm, Prod.norm_def] using h
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    have hq := hqV.dist_le_mul v w
    rw [Real.dist_eq, dist_eq_norm] at hq
    have he : q n (x, v) - q n (x, w) =
        r * (f v * (qV v - qV w) + (f v - f w) * qV w) := by
      dsimp only [q, f, qV]
      ring
    rw [Real.dist_eq, he, abs_mul, dist_eq_norm]
    simp only [NNReal.coe_mul, NNReal.coe_add, coe_nnnorm, Real.norm_eq_abs]
    have h₁ := mul_le_mul (hB n (x, v)) hq (abs_nonneg _) B.coe_nonneg
    have h₂ := mul_le_mul (hf v w) (hq₁ w) (abs_nonneg _) (by positivity)
    rw [mul_one] at h₂
    calc
      _ ≤ |r| * (|f v| * |qV v - qV w| + |f v - f w| * |qV w|) := by
        simpa only [abs_mul] using mul_le_mul_of_nonneg_left
          (abs_add_le (f v * (qV v - qV w)) ((f v - f w) * qV w)) (abs_nonneg r)
      _ ≤ |r| * ((B : ℝ) * (|p| * ‖v - w‖) + (L : ℝ) * ‖v - w‖) :=
        mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (abs_nonneg _)
      _ = _ := by ring
  · intro z
    simpa only [zero_mul, mul_zero] using
      ((tendsto_phaseCutoffCorrection a z).const_mul r).mul_const (qV z.2)

/-- One expanding cutoff approximates all the weighted components of the phase
derivative graph in both ordinary and non-isotropic energy: with `F n = ∂(χ_n D)` the Leibniz
expansion, `‖⟨v⟩^{p(a)} (F n a - D a)‖ → 0` in the component norm for every graph index `a`. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.cutoff_phaseDerivatives
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {I : PhaseDerivativeSet 3 3} {p : A → ℝ} (hp : Antitone p)
    {D : A → Phase → ℝ} (hD : HasPhaseWeakDerivatives I D) (hm : ∀ a, Measurable (D a))
    (hfin : ∀ a ∈ I.indices, phaseComponentNorm K (fun z => bracket z.2 ^ p a * D a z) ≠ ⊤) :
    let F := fun n => weakPhaseProduct (phaseCutoffDerivatives n) D
    (∀ n, HasPhaseWeakDerivatives I (F n)) ∧
      (∀ n a, HasCompactSupport (F n a) ∧ Measurable (F n a)) ∧
      ∀ a ∈ I.indices,
        let W := fun n z => bracket z.2 ^ p a * (F n a z - D a z)
        (∀ n, phaseComponentNorm K (W n) ≠ ⊤) ∧
          Tendsto (fun n => phaseComponentNorm K (W n)) atTop (𝓝 0) := by
  classical
  intro F
  refine ⟨fun n => HasPhaseWeakDerivatives.weakPhaseProduct hD (contDiff_phaseCutoffDerivatives n)
    (fderiv_phaseCutoffDerivatives n), ?_, ?_⟩
  · have h (a : A) : ∀ n, HasCompactSupport (F n a) ∧ Measurable (F n a) := by
      apply weakPhaseProduct_cases (C := phaseCutoffDerivatives) (D := D) a
        (P := fun E => ∀ n, HasCompactSupport (E n) ∧ Measurable (E n))
      · exact fun _ => ⟨HasCompactSupport.zero, measurable_zero⟩
      · exact fun hf hg n => ⟨(hf n).1.add (hg n).1, (hf n).2.add (hg n).2⟩
      · intro b c _ r n
        exact ⟨((hasCompactSupport_phaseCutoffDerivatives n b).mul_right
          (f' := D c)).mul_left, measurable_const.mul
            (((contDiff_phaseCutoffDerivatives n b).continuous.measurable).mul (hm c))⟩
    exact fun n a => h a n
  · intro a ha W
    let u (z : Phase) := bracket z.2 ^ p a
    let P (E : ℕ → Phase → ℝ) : Prop :=
      (∀ n, Measurable (fun z => u z * E n z)) ∧
      (∀ n, phaseComponentNorm K (fun z => u z * E n z) ≠ ⊤) ∧
      Tendsto (fun n => phaseComponentNorm K (fun z => u z * E n z)) atTop (𝓝 0)
    have hW : P (fun n => weakPhaseProduct (phaseCutoffCorrection n) D a) := by
      apply weakPhaseProduct_cases a (P := P)
      · simp only [P, Pi.zero_apply, mul_zero]
        change (∀ _ : ℕ, Measurable (0 : Phase → ℝ)) ∧
          (∀ _ : ℕ, phaseComponentNorm K (0 : Phase → ℝ) ≠ ⊤) ∧
          Tendsto (fun _ : ℕ => phaseComponentNorm K 0) atTop (𝓝 0)
        simp [measurable_zero]
      · rintro E G ⟨hE, hEf, hEt⟩ ⟨hG, hGf, hGt⟩
        have he (n : ℕ) : (fun z => u z * (E + G) n z) =
            (fun z => u z * E n z) + (fun z => u z * G n z) := by
          funext z
          simp only [Pi.add_apply, mul_add]
        have hle n := phaseComponentNorm_add_le (K := K) (hE n) (hG n)
        refine ⟨fun n => he n ▸ (hE n).add (hG n), fun n => ?_, ?_⟩
        · rw [he]
          exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hEf n, hGf n⟩) (hle n)
        · simp_rw [he]
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa only [zero_add] using hEt.add hGt) (fun _ => bot_le) hle
      · intro b c hc r
        let Vc (z : Phase) := bracket z.2 ^ p c * D c z
        have hVc : Measurable Vc := ((continuous_bracket_rpow (p c)).measurable.comp
          measurable_snd).mul (hm c)
        obtain ⟨B, L, hq, hb, hl, ht⟩ := correctionMultiplier_bounds b
          (sub_nonpos.mpr (hp hc)) r
        have he (n : ℕ) : (fun z => u z * (r * (phaseCutoffCorrection n b z * D c z))) =
            (fun z => r * phaseCutoffCorrection n b z * bracket z.2 ^ (p a - p c)) * Vc := by
          funext z
          have hr := Real.rpow_add (bracket_pos z.2) (p a - p c) (p c)
          rw [sub_add_cancel] at hr
          simp only [u, Vc, Pi.mul_apply, hr]
          ring
        obtain ⟨h₁, h₂⟩ := hK.componentNorm_mul_of_tendsto_zero hsoft hVc
          (hfin c (I.downward_closed hc ha)) hq hb hl ht
        unfold P
        simp_rw [he]
        exact ⟨fun n => (hq n).mul hVc, h₁, h₂⟩
    have he (n : ℕ) (z : Phase) : F n a z - D a z =
        weakPhaseProduct (phaseCutoffCorrection n) D a z := weakPhaseProduct_sub _ _ _ _
    simpa only [W, he] using hW.2

end KineticTheory.Boltzmann.AMUXY.JFA
