import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Decompositions.GroupedWeakForm

/-!
# Bounding finite grouped collision sums by the four series
-/

open MeasureTheory
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- Each grouped finite sum is bounded by the series for that sector.
This is the comparison that permits uniform estimates via the Sobolev
square sums, with the extra low projections on the appropriate inputs. -/
theorem enorm_groupedWeakCollisionSum_le
    (χ : Besov.Cutoff (Vel d)) (K : CollisionKernel d)
    (φ : ℝ → ℝ) (φa : ℕ → ℝ → ℝ) (g h f : 𝓢(Vel d, ℂ)) (N : ℕ) :
    let M := Finset.range (N + 1)
    let S (p : ℕ) := M.filter (fun l => l < p + 5 ∧ p < l + 5)
    let U (p : ℕ) := M.filter (fun m => p ≤ m + 10 ∧ m ≤ p + 10)
    let P (m : 𝓢(Vel d, ℂ)) (u : 𝓢(Vel d, ℂ)) :=
      SchwartzMap.fourierMultiplierCLM ℂ (m : Vel d → ℂ) u
    let Q (ψ : ℝ → ℝ) (G H T : 𝓢(Vel d, ℂ)) :=
      signedWeakCollision K ψ (fun v => (G v).re) (fun v => (H v).re) T
    let hN := χ.schwartzLowOp N h
    let fN := χ.schwartzLowOp N f
    ‖groupedWeakCollisionSum χ K φ φa g h f N‖ₑ ≤
      (∑' k, ∑' l, if 5 ≤ k then
        ‖Q (φa (l + k)) (χ.schwartzBlockOp (l + k) g)
          (χ.schwartzBlockOp l h) (separatedOutputOp χ (l + k) fN)‖ₑ else 0) +
      (∑' l, if 5 ≤ l then
        ‖Q φ (χ.schwartzLowOp (l - 5) g)
          (χ.schwartzBlockOp l h) (separatedOutputOp χ l fN)‖ₑ else 0) +
      (∑' p, ‖Q φ (χ.schwartzBlockOp p g)
        (P (∑ l ∈ S p, χ.blockSchwartz l) h) (P (∑ m ∈ U p, χ.blockSchwartz m) f)‖ₑ) +
      (∑' k, ∑' m, if 5 ≤ k then
        ‖Q (φa (m + k)) (χ.schwartzBlockOp (m + k) g)
          (separatedOutputOp χ (m + k) hN) (χ.schwartzBlockOp m f)‖ₑ else 0) := by
  intro M S U P Q hN fN
  let L (m : 𝓢(Vel d, ℂ)) : 𝓢(Vel d, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (χ.lowSchwartz N : Vel d → ℂ) m
  have hP (m u : 𝓢(Vel d, ℂ)) : P (L m) u = P m (χ.schwartzLowOp N u) := by
    dsimp only [P, L, Besov.Cutoff.schwartzLowOp]
    rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
      m.hasTemperateGrowth (χ.lowSchwartz N).hasTemperateGrowth]
    congr 2
    funext v
    rw [SchwartzMap.smulLeftCLM_apply_apply (χ.lowSchwartz N).hasTemperateGrowth,
      smul_eq_mul]
    simp only [Pi.mul_apply, mul_comm]
  let A₁ l p := ‖Q (φa p) (χ.schwartzBlockOp p g) (χ.schwartzBlockOp l h)
    (separatedOutputOp χ p fN)‖ₑ
  let A₂ l := if 5 ≤ l then
    ‖Q φ (χ.schwartzLowOp (l - 5) g) (χ.schwartzBlockOp l h) (separatedOutputOp χ l fN)‖ₑ else 0
  let A₃ p := ‖Q φ (χ.schwartzBlockOp p g) (P (∑ l ∈ S p, χ.blockSchwartz l) h)
    (P (∑ m ∈ U p, χ.blockSchwartz m) f)‖ₑ
  let A₄ m p := ‖Q (φa p) (χ.schwartzBlockOp p g) (separatedOutputOp χ p hN)
    (χ.schwartzBlockOp m f)‖ₑ
  have h₁ : (∑ p ∈ M, ∑ l ∈ M.filter (fun l => l + 5 ≤ p), A₁ l p) ≤
      ∑' k, ∑' l, if 5 ≤ k then A₁ l (l + k) else 0 := sum_filter_gap_le_tsum M A₁
  have h₂ : (∑ l ∈ M.filter (fun l => 5 ≤ l), A₂ l) ≤ ∑' l, A₂ l := ENNReal.sum_le_tsum _
  have h₃ : (∑ p ∈ M, A₃ p) ≤ ∑' p, A₃ p := ENNReal.sum_le_tsum _
  have h₄ : (∑ p ∈ M, ∑ m ∈ M.filter (fun m => m + 10 < p), A₄ m p) ≤
      ∑' k, ∑' m, if 5 ≤ k then A₄ m (m + k) else 0 := by
    refine (sum_filter_gap_le_tsum (r := 11) M A₄).trans ?_
    exact ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun m => by
      by_cases hk : 11 ≤ k
      · simp [hk, show 5 ≤ k by omega]
      · simp [hk]
  have he :
      groupedWeakCollisionSum χ K φ φa g h f N =
        (∑ p ∈ M, ∑ l ∈ M.filter (fun l => l + 5 ≤ p),
          Q (φa p) (χ.schwartzBlockOp p g) (χ.schwartzBlockOp l h) (separatedOutputOp χ p fN)) +
        (∑ l ∈ M.filter (fun l => 5 ≤ l),
          Q φ (χ.schwartzLowOp (l - 5) g) (χ.schwartzBlockOp l h) (separatedOutputOp χ l fN)) +
        (∑ p ∈ M, Q φ (χ.schwartzBlockOp p g) (P (∑ l ∈ S p, χ.blockSchwartz l) h)
          (P (∑ m ∈ U p, χ.blockSchwartz m) f)) +
        (∑ p ∈ M, ∑ m ∈ M.filter (fun m => m + 10 < p),
          Q (φa p) (χ.schwartzBlockOp p g) (separatedOutputOp χ p hN) (χ.schwartzBlockOp m f)) := by
    simp only [groupedWeakCollisionSum, ← hP, fN, hN, P, Q, S, U, M, L,
      Besov.Cutoff.schwartzBlockOp, separatedOutputOp]
    simp only [Besov.Cutoff.schwartzLowOp]
  rw [he]
  refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun p _ =>
          enorm_sum_le _ _)).trans h₁
      · refine (enorm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun l hl => ?_).trans h₂
        dsimp only [A₂]
        rw [if_pos (Finset.mem_filter.mp hl).2]
    · exact (enorm_sum_le _ _).trans h₃
  · exact ((enorm_sum_le _ _).trans
      (Finset.sum_le_sum fun p _ => enorm_sum_le _ _)).trans h₄

end KineticTheory.Boltzmann
