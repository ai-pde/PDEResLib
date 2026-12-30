import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Regularity
import PDEResLib.EllipticRegularity.Elliptic.Energy.Euclidean.Harnack

/-!
# The Harnack inequality for weak solutions

Nonnegative weak solutions of `−∇·(A ∇u) + b·∇u = f − ∇·F` with bounded measurable coefficients,
`f ∈ L^q` with `q > d/2` and `F ∈ L^s` with `s > d`, satisfy the Harnack inequality up to the size
`dataNorm f F q s x₀ R` of the data. The matrix `A` is not assumed to be symmetric.

## Main results

* `exists_ae_le_rpow_of_isWeakSubsolution_of_data`: the **local maximum principle** for
  subsolutions, with an average of an arbitrarily small power of the positive part.
* `exists_weakHarnack_of_isWeakSupersolution_of_data`: the **weak Harnack inequality** for
  nonnegative supersolutions, with some small exponent;
  `exists_weakHarnack_of_isWeakSupersolution` is the case `f = 0`, `F = 0`.
* `exists_harnack_of_isWeakSolution_of_data`: the **Harnack inequality** for nonnegative solutions;
  `exists_harnack_of_isWeakSolution` is the case `f = 0`, `F = 0`.
* `exists_harnack_of_isWeakSolution_of_continuousOn`: the Harnack inequality at every pair of points
  for a continuous representative.

## Implementation notes

The solution only has to be nonnegative on the ball. The constants depend on the dimension, `q`,
`s`, the ellipticity constants, a bound `κ` of `B R` and the ratio `σ < 1` of the radii.

## References

* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math.,
  1961.
* E. DiBenedetto, N. S. Trudinger, *Harnack inequalities for quasi-minima of variational integrals*,
  Ann. Inst. H. Poincaré Anal. Non Linéaire, 1984.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 8.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

/-- An inequality between continuous functions that holds almost everywhere on an open set holds at
every point of the set. -/
private theorem forall_le_of_ae_le {d : ℕ+} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {v w : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContinuousOn v U) (hw : ContinuousOn w U)
    (h : ∀ᵐ y ∂volume.restrict U, v y ≤ w y) : ∀ y ∈ U, v y ≤ w y := fun _ hy ↦
  max_eq_right_iff.1 (Measure.eqOn_open_of_ae_eq (μ := volume) (f := fun y ↦ max (v y) (w y))
    (h.mono fun _ ↦ max_eq_right) hU (hv.sup hw) hw hy)

/-- The constant in front of the size `N` of the data is moved outside. -/
private theorem mul_add_mul_le {C C' a N : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') (ha : 0 ≤ a)
    (hN : 0 ≤ N) : C * (a + C' * N) ≤ C * (1 + C') * (a + N) := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  linarith [mul_nonneg hC' ha]

/-- **The local maximum principle with a small exponent**: if `−∇·(A ∇u) + b·∇u ≤ f − ∇·F` in `Ω`,
`B_R(x₀) ⊆ Ω` and `0 < ε < 2`, then `u ≤ C ((⨍_{B_R} u₊^ε)^{1/ε} + dataNorm)` almost everywhere on
`B_{R/2}(x₀)`. -/
theorem exists_ae_le_rpow_of_isWeakSubsolution_of_data (d : ℕ+) {q s : ℝ≥0} (hq : 1 < q)
    (hdq : (d : ℝ) < 2 * q) (hs : 2 ≤ s) (hds : (d : ℝ) < s) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ), IsWeakSubsolution Ω A b f F u →
      IsEllipticCoeff Ω lam Lam A → AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x₀ R ⊆ Ω → B * R ≤ κ →
      MemLp f q (volume.restrict (ball x₀ R)) → MemLp F s (volume.restrict (ball x₀ R)) →
        ∀ᵐ y ∂volume.restrict (ball x₀ (R / 2)),
          u y ≤ C * (((⨍⁻ y' in ball x₀ R, ENNReal.ofReal (max (u y') 0 ^ ε) ∂volume) ^
            (1 / ε)).toReal + dataNorm f F q s x₀ R) := by
  obtain ⟨γ, C₂, hγ, hC₂, hDG⟩ :=
    exists_mem_dgPlusClassSource_of_isWeakSubsolution d hq hdq hs hlam Lam κ
  obtain ⟨C₁, hC₁, hmax⟩ := exists_ae_le_rpow_of_mem_dgPlusClassSource (d := d) one_lt_two hγ
    dataTau_nonneg (dataTau_le_one hq hdq hs) (dataTau_lt hdq hds) hε hε2
  refine ⟨C₁ * (1 + C₂), by positivity,
    fun Ω A b F f u B h hA hb hB hB0 x₀ R hR hΩ hκ hf hF ↦ ?_⟩
  have hN := dataNorm_nonneg (f := f) (F := F) (q := q) (s := s) (x := x₀) hR.le
  refine (hmax _ _ (by positivity) (dataBeta_pos hdq hds).le x₀ R hR u
    (hDG Ω A b F f u B h hA hb hB hB0 x₀ R hR hΩ hκ hf hF)).mono fun y hy ↦ hy.trans ?_
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne']
  exact mul_add_mul_le hC₁.le hC₂ ENNReal.toReal_nonneg hN

/-- **The weak Harnack inequality with data**: if `−∇·(A ∇u) + b·∇u ≥ f − ∇·F` in `Ω`,
`B_R(x₀) ⊆ Ω` and `u ≥ 0` on `B_R(x₀)`, then `(⨍_{B_{σR}} u^ε)^{1/ε} ≤ C (u + dataNorm)` almost
everywhere on `B_{σR}(x₀)`. -/
theorem exists_weakHarnack_of_isWeakSupersolution_of_data (d : ℕ+) {q s : ℝ≥0} (hq : 1 < q)
    (hdq : (d : ℝ) < 2 * q) (hs : 2 ≤ s) (hds : (d : ℝ) < s) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ), IsWeakSupersolution Ω A b f F u →
      IsEllipticCoeff Ω lam Lam A → AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x₀ R ⊆ Ω → B * R ≤ κ →
      MemLp f q (volume.restrict (ball x₀ R)) → MemLp F s (volume.restrict (ball x₀ R)) →
      (∀ᵐ y ∂volume.restrict (ball x₀ R), 0 ≤ u y) →
        ∀ᵐ y ∂volume.restrict (ball x₀ (σ * R)),
          (⨍⁻ y' in ball x₀ (σ * R), ENNReal.ofReal (u y' ^ ε) ∂volume) ^ (1 / ε) ≤
            ENNReal.ofReal (C * (u y + dataNorm f F q s x₀ R)) := by
  obtain ⟨γ, C₂, hγ, hC₂, hDG⟩ :=
    exists_mem_dgPlusClassSource_of_isWeakSubsolution d hq hdq hs hlam Lam κ
  obtain ⟨ε, C₁, hε, hε1, hC₁, hweak⟩ := exists_weakHarnack_of_neg_mem_dgPlusClassSource (d := d)
    one_lt_two hγ dataTau_nonneg (dataTau_le_one hq hdq hs) (dataTau_lt hdq hds) hσ hσ1
  refine ⟨ε, C₁ * (1 + C₂), hε, hε1, by positivity,
    fun Ω A b F f u B h hA hb hB hB0 x₀ R hR hΩ hκ hf hF hu0 ↦ ?_⟩
  have hN := dataNorm_nonneg (f := f) (F := F) (q := q) (s := s) (x := x₀) hR.le
  have hmem := hDG Ω A b (-F) (-f) (-u) B h.neg hA hb hB hB0 x₀ R hR hΩ hκ hf.neg hF.neg
  rw [dataNorm_neg] at hmem
  have hσR : ball x₀ (σ * R) ⊆ ball x₀ R := ball_subset_ball (by nlinarith)
  filter_upwards [hweak _ _ (by positivity) (dataBeta_pos hdq hds).le x₀ R hR u hmem hu0,
    ae_restrict_of_ae_restrict_of_subset hσR hu0] with y hy hy0
  refine hy.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne']
  exact mul_add_mul_le hC₁.le hC₂ hy0 hN

/-- **The weak Harnack inequality**: if `−∇·(A ∇u) + b·∇u ≥ 0` in `Ω`, `B_R(x₀) ⊆ Ω` and `u ≥ 0` on
`B_R(x₀)`, then `(⨍_{B_{σR}} u^ε)^{1/ε} ≤ C u` almost everywhere on `B_{σR}(x₀)`. -/
theorem exists_weakHarnack_of_isWeakSupersolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (B : ℝ), IsWeakSupersolution Ω A b 0 0 u → IsEllipticCoeff Ω lam Lam A →
      AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x₀ R ⊆ Ω → B * R ≤ κ →
      (∀ᵐ y ∂volume.restrict (ball x₀ R), 0 ≤ u y) →
        ∀ᵐ y ∂volume.restrict (ball x₀ (σ * R)),
          (⨍⁻ y' in ball x₀ (σ * R), ENNReal.ofReal (u y' ^ ε) ∂volume) ^ (1 / ε) ≤
            ENNReal.ofReal (C * u y) := by
  obtain ⟨h1, h2, h3, h4⟩ := exponent_zero_data d
  obtain ⟨ε, C, hε, hε1, hC, h⟩ :=
    exists_weakHarnack_of_isWeakSupersolution_of_data d h1 h2 h3 h4 hlam Lam κ hσ hσ1
  refine ⟨ε, C, hε, hε1, hC, fun Ω A b u B hu hA hb hB hB0 x₀ R hR hΩ hκ hu0 ↦ ?_⟩
  simpa using h Ω A b 0 0 u B hu hA hb hB hB0 x₀ R hR hΩ hκ MemLp.zero MemLp.zero hu0

/-- **The Harnack inequality with data**: if `−∇·(A ∇u) + b·∇u = f − ∇·F` in `Ω`, `B_R(x₀) ⊆ Ω` and
`u ≥ 0` on `B_R(x₀)`, then `u(y') ≤ C (u(y) + dataNorm)` for almost all `y`, `y'` in
`B_{σR}(x₀)`. -/
theorem exists_harnack_of_isWeakSolution_of_data (d : ℕ+) {q s : ℝ≥0} (hq : 1 < q)
    (hdq : (d : ℝ) < 2 * q) (hs : 2 ≤ s) (hds : (d : ℝ) < s) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ), IsWeakSolution Ω A b f F u →
      IsEllipticCoeff Ω lam Lam A → AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x₀ R ⊆ Ω → B * R ≤ κ →
      MemLp f q (volume.restrict (ball x₀ R)) → MemLp F s (volume.restrict (ball x₀ R)) →
      (∀ᵐ y ∂volume.restrict (ball x₀ R), 0 ≤ u y) →
        ∀ᵐ y ∂volume.restrict (ball x₀ (σ * R)), ∀ᵐ y' ∂volume.restrict (ball x₀ (σ * R)),
          u y' ≤ C * (u y + dataNorm f F q s x₀ R) := by
  obtain ⟨γ, C₂, hγ, hC₂, hDG⟩ := exists_mem_dgClassSource_of_isWeakSolution d hq hdq hs hlam Lam κ
  obtain ⟨C₁, hC₁, hhar⟩ := exists_harnack_of_mem_dgClassSource (d := d) one_lt_two hγ
    dataTau_nonneg (dataTau_le_one hq hdq hs) (dataTau_lt hdq hds) hσ hσ1
  refine ⟨C₁ * (1 + C₂), by positivity,
    fun Ω A b F f u B h hA hb hB hB0 x₀ R hR hΩ hκ hf hF hu0 ↦ ?_⟩
  have hN := dataNorm_nonneg (f := f) (F := F) (q := q) (s := s) (x := x₀) hR.le
  have hσR : ball x₀ (σ * R) ⊆ ball x₀ R := ball_subset_ball (by nlinarith)
  filter_upwards [hhar _ _ (by positivity) (dataBeta_pos hdq hds).le x₀ R hR u
      (hDG Ω A b F f u B h hA hb hB hB0 x₀ R hR hΩ hκ hf hF) hu0,
    ae_restrict_of_ae_restrict_of_subset hσR hu0] with y hy hy0
  refine hy.mono fun y' hy' ↦ hy'.trans ?_
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne']
  exact mul_add_mul_le hC₁.le hC₂ hy0 hN

/-- **The Harnack inequality**: if `−∇·(A ∇u) + b·∇u = 0` in `Ω`, `B_R(x₀) ⊆ Ω` and `u ≥ 0` on
`B_R(x₀)`, then `u(y') ≤ C u(y)` for almost all `y`, `y'` in `B_{σR}(x₀)`. -/
theorem exists_harnack_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (B : ℝ), IsWeakSolution Ω A b 0 0 u → IsEllipticCoeff Ω lam Lam A →
      AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x₀ R ⊆ Ω → B * R ≤ κ →
      (∀ᵐ y ∂volume.restrict (ball x₀ R), 0 ≤ u y) →
        ∀ᵐ y ∂volume.restrict (ball x₀ (σ * R)), ∀ᵐ y' ∂volume.restrict (ball x₀ (σ * R)),
          u y' ≤ C * u y := by
  obtain ⟨h1, h2, h3, h4⟩ := exponent_zero_data d
  obtain ⟨C, hC, h⟩ := exists_harnack_of_isWeakSolution_of_data d h1 h2 h3 h4 hlam Lam κ hσ hσ1
  refine ⟨C, hC, fun Ω A b u B hu hA hb hB hB0 x₀ R hR hΩ hκ hu0 ↦ ?_⟩
  simpa using h Ω A b 0 0 u B hu hA hb hB hB0 x₀ R hR hΩ hκ MemLp.zero MemLp.zero hu0

/-- **The Harnack inequality at every point**: if `−∇·(A ∇u) + b·∇u = f − ∇·F` in `Ω`,
`B_R(x₀) ⊆ Ω`, `u ≥ 0` on `B_R(x₀)` and `w` is a continuous representative of `u` on `B_R(x₀)`, then
`w(y') ≤ C (w(y) + dataNorm)` for all `y`, `y'` in `B_{σR}(x₀)`. -/
theorem exists_harnack_of_isWeakSolution_of_continuousOn (d : ℕ+) {q s : ℝ≥0} (hq : 1 < q)
    (hdq : (d : ℝ) < 2 * q) (hs : 2 ≤ s) (hds : (d : ℝ) < s) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ), IsWeakSolution Ω A b f F u →
      IsEllipticCoeff Ω lam Lam A → AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x₀ R ⊆ Ω → B * R ≤ κ →
      MemLp f q (volume.restrict (ball x₀ R)) → MemLp F s (volume.restrict (ball x₀ R)) →
      (∀ᵐ y ∂volume.restrict (ball x₀ R), 0 ≤ u y) →
      ∀ w : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn w (ball x₀ R) →
      u =ᵐ[volume.restrict (ball x₀ R)] w →
        ∀ y ∈ ball x₀ (σ * R), ∀ y' ∈ ball x₀ (σ * R),
          w y' ≤ C * (w y + dataNorm f F q s x₀ R) := by
  obtain ⟨C, hC, h⟩ := exists_harnack_of_isWeakSolution_of_data d hq hdq hs hds hlam Lam κ hσ hσ1
  refine ⟨C, hC, fun Ω A b F f u B hu hA hb hB hB0 x₀ R hR hΩ hκ hf hF hu0 w hw huw y hy y' hy' ↦
    ?_⟩
  have hσR : ball x₀ (σ * R) ⊆ ball x₀ R := ball_subset_ball (by nlinarith)
  have hw' := hw.mono hσR
  have huw' := ae_restrict_of_ae_restrict_of_subset hσR huw
  refine forall_le_of_ae_le isOpen_ball (v := fun _ ↦ w y')
    (w := fun y ↦ C * (w y + dataNorm f F q s x₀ R)) continuousOn_const
    (continuousOn_const.mul (hw'.add continuousOn_const)) ?_ y hy
  filter_upwards [h Ω A b F f u B hu hA hb hB hB0 x₀ R hR hΩ hκ hf hF hu0, huw'] with z hz hzw
  refine forall_le_of_ae_le isOpen_ball (w := fun _ ↦ C * (w z + dataNorm f F q s x₀ R)) hw'
    continuousOn_const ?_ y' hy'
  filter_upwards [hz, huw'] with z' hz' hzw'
  rwa [← hzw, ← hzw']

end EllipticRegularity
