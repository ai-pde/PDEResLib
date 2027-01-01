import PDEResLib.EllipticRegularity.Elliptic.SobolevRegularity.GradientComparison
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.LpComparison

/-!
# Higher integrability of gradients

Let `w₁, …, w_n` solve `−∇·(A₀ ∇wᵢ) = fᵢ − ∇·Fᵢ` with a constant matrix `A₀`, and suppose that the
data satisfy `∑ (|Fᵢ|² + R² |fᵢ|²) ≤ δ Φ + G`, where `Φ = ∑ |∇wᵢ|²` and `δ` is small. Then `Φ` is as
integrable as `G`. Equations with coefficients which are close to `A₀` have this form with data that
contain the solution, so the result applies to gradients as well as to second derivatives.

## Main results

* `isDoublingWith_volume`: the Lebesgue measure is doubling.
* `exists_lintegral_gradient_rpow_le`: the higher integrability.

## References

* L. A. Caffarelli, I. Peral, *On `W^{1,p}` estimates for elliptic equations in divergence form*,
  Comm. Pure Appl. Math. 51 (1998).
-/

open MeasureTheory TopologicalSpace Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- The Lebesgue measure on `ℝ^d` is doubling with the constant `2^d`. -/
theorem isDoublingWith_volume (d : ℕ+) :
    IsDoublingWith (volume : Measure (𝔼 d)) (2 ^ (d : ℕ)) where
  pos x r hr := (measure_closedBall_pos volume x hr).ne'
  ne_top x r := measure_closedBall_lt_top.ne
  two_mul_le x r hr := by
    refine le_of_eq ?_
    rw [Measure.addHaar_closedBall_mul volume x zero_le_two hr.le,
      Measure.addHaar_closedBall_center volume x r, finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    push_cast
    rfl

/-- Open and closed balls give the same restricted Lebesgue measure. -/
theorem volume_restrict_closedBall_eq (z : 𝔼 d) (r : ℝ) :
    volume.restrict (closedBall z r) = volume.restrict (ball z r) := by
  have : Nontrivial (𝔼 d) := by
    have : Nonempty (Fin d) := ⟨⟨0, d.pos⟩⟩
    infer_instance
  refine Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · rw [closedBall_sdiff_ball]
    exact Measure.addHaar_sphere volume z r
  · rw [sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]

/-- A ball contained in another ball has the smaller radius. -/
theorem radius_le_of_closedBall_subset {z x : 𝔼 d} {r R : ℝ} (hr : 0 < r)
    (h : closedBall z r ⊆ closedBall x R) : r ≤ R := by
  have : Nontrivial (𝔼 d) := by
    have : Nonempty (Fin d) := ⟨⟨0, d.pos⟩⟩
    infer_instance
  obtain ⟨v, hv⟩ := exists_norm_eq (𝔼 d) hr.le
  have h1 : z + v ∈ closedBall x R := h (by simp [hv])
  have h2 : z - v ∈ closedBall x R := h (by simp [hv])
  have h3 : dist (z + v) (z - v) = 2 * r := by
    rw [dist_eq_norm, show z + v - (z - v) = (2 : ℝ) • v by module, norm_smul, hv]
    norm_num
  linarith [dist_triangle_right (z + v) (z - v) x, mem_closedBall.1 h1, mem_closedBall.1 h2]

/-- **Higher integrability of gradients.** Let `wᵢ` solve `−∇·(A₀ ∇wᵢ) = fᵢ − ∇·Fᵢ` in
`B_{2R}(x₀)`, and let `Φ = ∑ |∇wᵢ|²`. If `∑ (|Fᵢ|² + R² |fᵢ|²) ≤ δ Φ + G` with a small `δ`, then
`∫_{B_R} Φ^s ≤ C (|B_{2R}| (⨍_{B_{2R}} Φ)^s + ∫_{B_{2R}} G^s)`. -/
theorem exists_lintegral_gradient_rpow_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {s : ℝ}
    (hs : 1 < s) :
    ∃ δ C : ℝ≥0, 0 < δ ∧ ∀ {ι : Type*} [Fintype ι] (A₀ : (𝔼 d) →L[ℝ] 𝔼 d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam → ∀ (x₀ : 𝔼 d) (R : ℝ)
      (F : ι → (𝔼 d) → 𝔼 d) (f w : ι → (𝔼 d) → ℝ) (G : (𝔼 d) → ℝ≥0∞), 0 < R →
      (∀ i, IsWeakSolution ⟨ball x₀ (2 * R), isOpen_ball⟩ (fun _ ↦ A₀) 0 (f i) (F i) (w i)) →
      (∀ i, MemLp (f i) 2 (volume.restrict (ball x₀ (2 * R)))) →
      (∀ i, MemLp (F i) 2 (volume.restrict (ball x₀ (2 * R)))) →
      AEMeasurable G (volume.restrict (ball x₀ (2 * R))) →
      (∀ᵐ x ∂volume.restrict (ball x₀ (2 * R)),
        ∑ i, (‖F i x‖ₑ ^ 2 + ENNReal.ofReal R ^ 2 * ‖f i x‖ₑ ^ 2) ≤
          δ * ∑ i, ‖weakFDeriv volume ⟨ball x₀ (2 * R), isOpen_ball⟩ (w i) x‖ₑ ^ 2 + G x) →
      ∫⁻ x in ball x₀ R,
          (∑ i, ‖weakFDeriv volume ⟨ball x₀ (2 * R), isOpen_ball⟩ (w i) x‖ₑ ^ 2) ^ s ≤
        C * (volume (ball x₀ (2 * R)) * ((volume (ball x₀ (2 * R)))⁻¹ * ∫⁻ x in ball x₀ (2 * R),
          ∑ i, ‖weakFDeriv volume ⟨ball x₀ (2 * R), isOpen_ball⟩ (w i) x‖ₑ ^ 2) ^ s +
            ∫⁻ x in ball x₀ (2 * R), G x ^ s) := by
  obtain ⟨C₀, hC₀, hcomp⟩ := exists_gradient_comparison d hlam Lam
  obtain ⟨δ, C, hδ, hmain⟩ := exists_lintegral_sum_rpow_le_of_comparison (2 ^ (d : ℕ)) hC₀ hs
  refine ⟨δ, C, hδ, fun {ι} _ A₀ hlow hup x₀ R F f w G hR hw hf hF hG hdata ↦ ?_⟩
  set Ω : Opens (𝔼 d) := ⟨ball x₀ (2 * R), isOpen_ball⟩ with hΩ
  have hLp : ∀ i, MemLp (weakFDeriv volume Ω (w i)) 2 (volume.restrict (ball x₀ (2 * R))) :=
    fun i ↦ (hw i).1.memLp_weakFDeriv le_rfl
  have key := hmain (μ := (volume : Measure (𝔼 d)))
    (fun i x ↦ ‖weakFDeriv volume Ω (w i) x‖ₑ ^ 2)
    (fun i x ↦ ‖F i x‖ₑ ^ 2 + ENNReal.ofReal R ^ 2 * ‖f i x‖ₑ ^ 2) G x₀ R (isDoublingWith_volume d)
    hR
  simp only [volume_restrict_closedBall_eq, Measure.addHaar_closedBall_eq_addHaar_ball] at key
  refine key (fun i ↦ (hLp i).aestronglyMeasurable.eNorm.pow_const 2)
    (fun i ↦ ((hF i).aestronglyMeasurable.eNorm.pow_const 2).add
      (((hf i).aestronglyMeasurable.eNorm.pow_const 2).const_mul _)) hG (fun i ↦ ?_) hdata
    fun i z r hr hzr ↦ ?_
  · exact ((eLpNorm_two_sq_eq_lintegral (hLp i).aestronglyMeasurable).symm.trans_lt
      (ENNReal.pow_lt_top (hLp i).eLpNorm_lt_top)).ne
  have hzr' : ball z (2 * r) ⊆ ball x₀ (2 * R) := by
    have h1 := interior_mono hzr
    rwa [interior_closedBall _ (by positivity), interior_closedBall _ (by positivity)] at h1
  have hrR : r ≤ R := by linarith [radius_le_of_closedBall_subset (by positivity) hzr]
  have hUΩ : (⟨ball z (2 * r), isOpen_ball⟩ : Opens (𝔼 d)) ≤ Ω := hzr'
  have hball : ball z r ⊆ ball z (2 * r) := ball_subset_ball (by linarith)
  have hres : volume.restrict (ball z (2 * r)) ≤ volume.restrict (ball x₀ (2 * R)) :=
    Measure.restrict_mono hzr' le_rfl
  obtain ⟨W, hWm, hW1, hW2⟩ := hcomp A₀ hlow hup z r (F i) (f i) (w i) hr ((hw i).mono hUΩ)
    ((hf i).mono_measure hres) ((hF i).mono_measure hres)
  have hDU := weakFDeriv_ae_eq_of_le (hw i).1 hUΩ
  refine ⟨W, hWm.mono_measure (Measure.restrict_mono hball le_rfl), ?_,
    (lintegral_mono_set hball).trans (hW2.trans ?_)⟩
  · filter_upwards [hW1, ae_restrict_of_ae_restrict_of_subset hball hDU] with x hx hx2
    rw [← hx2]
    refine hx.trans (add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl (lintegral_mono_ae ?_)))
      le_rfl)
    filter_upwards [hDU] with y hy
    rw [hy]
    gcongr
  · gcongr

end EllipticRegularity
