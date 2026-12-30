import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.ClassSource
import PDEResLib.EllipticRegularity.Elliptic.Energy.Boundedness
import PDEResLib.EllipticRegularity.Elliptic.Energy.Oscillation

/-!
# Local boundedness and oscillation decay for weak solutions

The theorems of De Giorgi for the equation `−∇·(A ∇u) + b·∇u = f − ∇·F` with bounded measurable
coefficients, `f ∈ L^q` with `q > d/2` and `F ∈ L^s` with `s > d`.

## Main results

* `exists_ae_le_of_isWeakSubsolution_of_data`: **local boundedness** from above of weak
  subsolutions; `exists_ae_le_of_isWeakSubsolution` is the case `f = 0`, `F = 0`.
* `exists_ae_abs_le_of_isWeakSolution_of_data`: local boundedness of weak solutions;
  `exists_ae_abs_le_of_isWeakSolution` is the case `f = 0`, `F = 0`.
* `exists_oscillation_decay_of_isWeakSolution_of_data`: the oscillation of a weak solution on balls
  of radius `r` decays like `r^α`; `exists_oscillation_decay_of_isWeakSolution` is the case `f = 0`,
  `F = 0`.

## Implementation notes

The constants depend only on the dimension, on the exponents `q` and `s`, on the ellipticity
constants, and on a bound `κ` of `B R`, where `B` bounds the drift and `R` is the radius of the
ball. The data enters through `dataNorm`.

## References

* E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali multipli
  regolari*, Mem. Accad. Sci. Torino, 1957.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 8.
-/

open MeasureTheory TopologicalSpace Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

/-- An elementary inequality for the constants. -/
private theorem add_le_one_add_mul {a N C : ℝ} (ha : 0 ≤ a) (hN : 0 ≤ N) (hC : 0 ≤ C) :
    a + C * N ≤ (1 + C) * (a + N) := by
  nlinarith [mul_nonneg hC ha]

/-- Exponents that are admissible for zero data. -/
theorem exponent_zero_data (d : ℕ+) : 1 < ((d : ℝ≥0) + 1) ∧
    (d : ℝ) < 2 * ((d + 1 : ℝ≥0) : ℝ) ∧ 2 ≤ ((d : ℝ≥0) + 1) ∧ (d : ℝ) < ((d + 1 : ℝ≥0) : ℝ) := by
  have h : (1 : ℝ≥0) ≤ d := by exact_mod_cast d.pos
  have h' : (1 : ℝ) ≤ d := by exact_mod_cast d.pos
  refine ⟨by exact_mod_cast Nat.lt_add_of_pos_left d.pos, ?_, ?_, ?_⟩
  · push_cast
    linarith
  · rw [← one_add_one_eq_two]
    gcongr
  · push_cast
    linarith

/-- **Local boundedness of weak subsolutions with data**: if `−∇·(A ∇u) + b·∇u ≤ f − ∇·F` in `Ω`
and `B_R(x₀) ⊆ Ω`, then
`u ≤ k + C ((⨍_{B_R} (u − k)₊²)^{1/2} + R^{1 − d/s} ‖F‖_{L^s} + R^{2 − d/q} ‖f‖_{L^q})` a.e. in
`B_{R/2}(x₀)`, for every `k`. -/
theorem exists_ae_le_of_isWeakSubsolution_of_data (d : ℕ+) {q s : ℝ≥0} (hq : 1 < q)
    (hdq : (d : ℝ) < 2 * q) (hs : 2 ≤ s) (hds : (d : ℝ) < s) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ), IsWeakSubsolution Ω A b f F u →
      IsEllipticCoeff Ω lam Lam A → AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x₀ R ⊆ Ω → B * R ≤ κ →
      MemLp f q (volume.restrict (ball x₀ R)) → MemLp F s (volume.restrict (ball x₀ R)) →
      ∀ k : ℝ, ∀ᵐ y ∂volume.restrict (ball x₀ (R / 2)),
        u y ≤ k + C * (((⨍⁻ y' in ball x₀ R,
          ENNReal.ofReal (max (u y' - k) 0 ^ (2 : ℝ)) ∂volume) ^ (1 / (2 : ℝ))).toReal +
            dataNorm f F q s x₀ R) := by
  obtain ⟨γ, C₂, hγ, hC₂, hDG⟩ :=
    exists_memDGPlusSource_of_isWeakSubsolution d hq hdq hs hlam Lam κ
  obtain ⟨C₁, hC₁, hbd⟩ := ae_le_add_of_memDGPlusSource (euclideanEnergy d 2 one_lt_two) hγ
    dataTau_nonneg (dataTau_le_one hq hdq hs) (dataTau_lt hdq hds)
  refine ⟨C₁ * (1 + C₂), by positivity,
    fun Ω A b F f u B h hA hb hB hB0 x₀ R hR hΩ hκ hf hF k ↦ ?_⟩
  have hU : (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤ Ω := hΩ
  have hN := dataNorm_nonneg (f := f) (F := F) (q := q) (s := s) (x := x₀) hR.le
  have hD : (fun y ↦ ‖weakFDeriv volume Ω u y‖) =ᵐ[volume.restrict (ball x₀ R)]
      fun y ↦ ‖weakFDeriv volume ⟨ball x₀ R, isOpen_ball⟩ u y‖ := by
    filter_upwards [weakFDeriv_ae_eq_of_le h.1 hU] with y hy
    rw [hy]
  have hae := hbd _ (dataBeta d q s) (by positivity) (dataBeta_pos hdq hds).le x₀ R hR u _
    (mem_euclideanAdm (by simpa using h.1.mono_set hU))
    (hDG Ω A b F f u B h hA hb hB hB0 x₀ R hR hΩ hκ hf hF _ hD) k
  refine hae.mono fun y hy ↦ hy.trans ?_
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne', mul_assoc]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hC₁.le)
  exact add_le_one_add_mul ENNReal.toReal_nonneg hN hC₂

/-- **Local boundedness of weak subsolutions**: if `−∇·(A ∇u) + b·∇u ≤ 0` in `Ω` and
`B_R(x₀) ⊆ Ω`, then `u ≤ k + C (⨍_{B_R} (u − k)₊²)^{1/2}` a.e. in `B_{R/2}(x₀)`, for every `k`. -/
theorem exists_ae_le_of_isWeakSubsolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (B : ℝ), IsWeakSubsolution Ω A b 0 0 u → IsEllipticCoeff Ω lam Lam A →
      AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x₀ R ⊆ Ω → B * R ≤ κ → ∀ k : ℝ,
        ∀ᵐ y ∂volume.restrict (ball x₀ (R / 2)),
          u y ≤ k + C * ((⨍⁻ y' in ball x₀ R,
            ENNReal.ofReal (max (u y' - k) 0 ^ (2 : ℝ)) ∂volume) ^ (1 / (2 : ℝ))).toReal := by
  obtain ⟨h1, h2, h3, h4⟩ := exponent_zero_data d
  obtain ⟨C, hC, h⟩ := exists_ae_le_of_isWeakSubsolution_of_data d h1 h2 h3 h4 hlam Lam κ
  refine ⟨C, hC, fun Ω A b u B hu hA hb hB hB0 x₀ R hR hΩ hκ k ↦ ?_⟩
  simpa using h Ω A b 0 0 u B hu hA hb hB hB0 x₀ R hR hΩ hκ MemLp.zero MemLp.zero k

/-- **Local boundedness of weak solutions with data**: if `−∇·(A ∇u) + b·∇u = f − ∇·F` in `Ω` and
`B_R(x₀) ⊆ Ω`, then
`|u| ≤ C ((⨍_{B_R} |u|²)^{1/2} + R^{1 − d/s} ‖F‖_{L^s} + R^{2 − d/q} ‖f‖_{L^q})` a.e. in
`B_{R/2}(x₀)`. -/
theorem exists_ae_abs_le_of_isWeakSolution_of_data (d : ℕ+) {q s : ℝ≥0} (hq : 1 < q)
    (hdq : (d : ℝ) < 2 * q) (hs : 2 ≤ s) (hds : (d : ℝ) < s) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ), IsWeakSolution Ω A b f F u →
      IsEllipticCoeff Ω lam Lam A → AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x₀ R ⊆ Ω → B * R ≤ κ →
      MemLp f q (volume.restrict (ball x₀ R)) → MemLp F s (volume.restrict (ball x₀ R)) →
      ∀ᵐ y ∂volume.restrict (ball x₀ (R / 2)),
        |u y| ≤ C * (((⨍⁻ y' in ball x₀ R,
          ENNReal.ofReal (|u y'| ^ (2 : ℝ)) ∂volume) ^ (1 / (2 : ℝ))).toReal +
            dataNorm f F q s x₀ R) := by
  obtain ⟨γ, C₂, hγ, hC₂, hDG⟩ := exists_mem_dgClassSource_of_isWeakSolution d hq hdq hs hlam Lam κ
  obtain ⟨C₁, hC₁, hbd⟩ := ae_abs_le_of_mem_dgClassSource (euclideanEnergy d 2 one_lt_two) hγ
    dataTau_nonneg (dataTau_le_one hq hdq hs) (dataTau_lt hdq hds)
  refine ⟨C₁ * (1 + C₂), by positivity,
    fun Ω A b F f u B h hA hb hB hB0 x₀ R hR hΩ hκ hf hF ↦ ?_⟩
  have hN := dataNorm_nonneg (f := f) (F := F) (q := q) (s := s) (x := x₀) hR.le
  have hae := hbd _ (dataBeta d q s) (by positivity) (dataBeta_pos hdq hds).le x₀ R hR u
    (hDG Ω A b F f u B h hA hb hB hB0 x₀ R hR hΩ hκ hf hF)
  refine hae.mono fun y hy ↦ hy.trans ?_
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne', mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_one_add_mul ENNReal.toReal_nonneg hN hC₂) hC₁.le

/-- **Local boundedness of weak solutions**: if `−∇·(A ∇u) + b·∇u = 0` in `Ω` and `B_R(x₀) ⊆ Ω`,
then `|u| ≤ C (⨍_{B_R} |u|²)^{1/2}` a.e. in `B_{R/2}(x₀)`. -/
theorem exists_ae_abs_le_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (B : ℝ), IsWeakSolution Ω A b 0 0 u → IsEllipticCoeff Ω lam Lam A →
      AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x₀ R ⊆ Ω → B * R ≤ κ →
        ∀ᵐ y ∂volume.restrict (ball x₀ (R / 2)),
          |u y| ≤ C * ((⨍⁻ y' in ball x₀ R,
            ENNReal.ofReal (|u y'| ^ (2 : ℝ)) ∂volume) ^ (1 / (2 : ℝ))).toReal := by
  obtain ⟨h1, h2, h3, h4⟩ := exponent_zero_data d
  obtain ⟨C, hC, h⟩ := exists_ae_abs_le_of_isWeakSolution_of_data d h1 h2 h3 h4 hlam Lam κ
  refine ⟨C, hC, fun Ω A b u B hu hA hb hB hB0 x₀ R hR hΩ hκ ↦ ?_⟩
  simpa using h Ω A b 0 0 u B hu hA hb hB hB0 x₀ R hR hΩ hκ MemLp.zero MemLp.zero

/-- **Oscillation decay for weak solutions with data**: if `−∇·(A ∇u) + b·∇u = f − ∇·F` in `Ω`,
`B_R(x₀) ⊆ Ω` and `|u| ≤ M` in `B_R(x₀)`, then on every ball `B_r(x₀)` with `r ≤ R/2` the solution
is within `C (r/R)^α (M + R^{1 − d/s} ‖F‖_{L^s} + R^{2 − d/q} ‖f‖_{L^q})` of a constant. -/
theorem exists_oscillation_decay_of_isWeakSolution_of_data (d : ℕ+) {q s : ℝ≥0} (hq : 1 < q)
    (hdq : (d : ℝ) < 2 * q) (hs : 2 ≤ s) (hds : (d : ℝ) < s) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ), IsWeakSolution Ω A b f F u →
      IsEllipticCoeff Ω lam Lam A → AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x₀ R ⊆ Ω → B * R ≤ κ →
      MemLp f q (volume.restrict (ball x₀ R)) → MemLp F s (volume.restrict (ball x₀ R)) →
      ∀ M : ℝ, (∀ᵐ y ∂volume.restrict (ball x₀ R), |u y| ≤ M) → ∀ r, 0 < r → r ≤ R / 2 →
        ∃ c : ℝ, ∀ᵐ y ∂volume.restrict (ball x₀ r),
          |u y - c| ≤ C * (r / R) ^ α * (M + dataNorm f F q s x₀ R) := by
  obtain ⟨γ, C₂, hγ, hC₂, hDG⟩ := exists_mem_dgClassSource_of_isWeakSolution d hq hdq hs hlam Lam κ
  obtain ⟨α, C₁, hα, hC₁, hdec⟩ := exists_holder_dgClassSource (euclideanEnergy d 2 one_lt_two) hγ
    (dataBeta_pos hdq hds) dataTau_nonneg (dataTau_le_one hq hdq hs) (dataTau_lt hdq hds)
  refine ⟨α, C₁ * (1 + C₂), hα, by positivity,
    fun Ω A b F f u B h hA hb hB hB0 x₀ R hR hΩ hκ hf hF M hM r hr hrR ↦ ?_⟩
  have hN := dataNorm_nonneg (f := f) (F := F) (q := q) (s := s) (x := x₀) hR.le
  have hM0 : 0 ≤ M := by
    have : (ae (volume.restrict (ball x₀ R))).NeBot :=
      ae_restrict_neBot.2 (measure_ball_pos volume x₀ hR).ne'
    obtain ⟨y, hy⟩ := hM.exists
    exact (abs_nonneg _).trans hy
  obtain ⟨c, hc⟩ := hdec _ (by positivity) x₀ R hR u
    (hDG Ω A b F f u B h hA hb hB hB0 x₀ R hR hΩ hκ hf hF) M hM x₀
    (mem_ball_self (by positivity)) r hr hrR
  refine ⟨c, hc.mono fun y hy ↦ hy.trans ?_⟩
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne',
    show C₁ * (1 + C₂) * (r / R) ^ α * (M + dataNorm f F q s x₀ R) =
      C₁ * (r / R) ^ α * ((1 + C₂) * (M + dataNorm f F q s x₀ R)) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_one_add_mul hM0 hN hC₂) (by positivity)

/-- **Oscillation decay for weak solutions**: if `−∇·(A ∇u) + b·∇u = 0` in `Ω`, `B_{2s}(z) ⊆ Ω` and
`|u| ≤ M` in `B_s(z)`, then on every ball `B_r(z)` with `r ≤ s/2` the solution is within
`C (r/s)^α M` of a constant. -/
theorem exists_oscillation_decay_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (B : ℝ), IsWeakSolution Ω A b 0 0 u → IsEllipticCoeff Ω lam Lam A →
      AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (z : EuclideanSpace ℝ (Fin d)) (s : ℝ), 0 < s → ball z (2 * s) ⊆ Ω → B * (2 * s) ≤ κ →
      ∀ M : ℝ, (∀ᵐ y ∂volume.restrict (ball z s), |u y| ≤ M) → ∀ r, 0 < r → r ≤ s / 2 →
        ∃ c : ℝ, ∀ᵐ y ∂volume.restrict (ball z r), |u y - c| ≤ C * (r / s) ^ α * M := by
  obtain ⟨h1, h2, h3, h4⟩ := exponent_zero_data d
  obtain ⟨α, C, hα, hC, h⟩ :=
    exists_oscillation_decay_of_isWeakSolution_of_data d h1 h2 h3 h4 hlam Lam κ
  refine ⟨α, C, hα, hC, fun Ω A b u B hu hA hb hB hB0 z s hs hΩ hκ M hM r hr hrs ↦ ?_⟩
  simpa using h Ω A b 0 0 u B hu hA hb hB hB0 z s hs
    ((ball_subset_ball (by linarith)).trans hΩ)
    ((mul_le_mul_of_nonneg_left (by linarith) hB0).trans hκ) MemLp.zero MemLp.zero M hM r hr hrs

end EllipticRegularity
