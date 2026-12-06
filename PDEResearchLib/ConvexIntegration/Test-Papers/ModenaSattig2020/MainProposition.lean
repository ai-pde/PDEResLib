import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.MainTheorem
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.Proposition21.Main

/-!
# Convex integration with full dimensional concentration: the main results

Combining Proposition 2.1 (`mainProposition`, `Proposition21/Main.lean`) with the iteration of
Section 2 (`MainTheorem.lean`) gives, on `𝕋^d`, `d = n + 1`, for `p ∈ (1, ∞)`:

* `exists_weak_solution` (**Theorem 1.2**, (i)–(iv)) and `exists_weak_solution'` (with (iv'));
* `exists_weak_solution_zero_initial` (**Theorem 1.1**): non-uniqueness for the transport equation
  with `u ∈ C_t L^{p'} ∩ C_t W^{1,p̃}` incompressible and `ρ ∈ C_t L^p`, whenever
  `1/p + 1/p̃ > 1 + 1/d`.

The case `p = 1` (continuous fields) and Theorems 1.3, 1.4 are only sketched in Section 7 of the
paper and are not formalized.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.ModenaSattig

variable {n : ℕ}

/-- **Theorem 1.2** (with (iv)) for `p ∈ (1, d)`. -/
theorem exists_weak_solution {p p' : ℝ} (hp : 1 < p) (hpp' : 1 / p + 1 / p' = 1)
    (hpd : p < ((n + 1 : ℕ) : ℝ))
    {ρ₀ : ℝ → (Fin (n + 1) → ℝ) → ℝ} {u₀ : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hρ : IsSmoothPeriodic ρ₀) (hu : IsSmoothPeriodic u₀)
    (hmean : ∀ t, ∫ x, ρ₀ t x ∂(vol (Fin (n + 1))) = ∫ x, ρ₀ 0 x ∂(vol (Fin (n + 1))))
    (hdiv : ∀ t x, div (u₀ t) x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ) (u : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, MemLp (ρ t) (ENNReal.ofReal p) (vol (Fin (n + 1))))
      ∧ ContinuousLp ρ (ENNReal.ofReal p) (Icc 0 1)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, MemLp (u t) (ENNReal.ofReal p') (vol (Fin (n + 1))))
      ∧ ContinuousLp u (ENNReal.ofReal p') (Icc 0 1)
      ∧ (∀ pt : ℝ, 1 ≤ pt → 1 + 1 / ((n + 1 : ℕ) : ℝ) < 1 / p + 1 / pt →
          ContinuousW1p u (ENNReal.ofReal pt) (Icc 0 1))
      ∧ IsWeakSolution ρ u
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, residual ρ₀ u₀ t = 0 → ρ t = ρ₀ t ∧ u t = u₀ t)
      ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          eLpNorm (fun x => ρ t x - ρ₀ t x) (ENNReal.ofReal p) (vol (Fin (n + 1)))
            ≤ ENNReal.ofReal ε :=
  exists_weak_solution_of_mainProposition (mainProposition n) hp hpp' hpd hρ hu hmean hdiv hε

/-- **Theorem 1.2** (with (iv')) for `p ∈ (1, d)`. -/
theorem exists_weak_solution' {p p' : ℝ} (hp : 1 < p) (hpp' : 1 / p + 1 / p' = 1)
    (hpd : p < ((n + 1 : ℕ) : ℝ))
    {ρ₀ : ℝ → (Fin (n + 1) → ℝ) → ℝ} {u₀ : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hρ : IsSmoothPeriodic ρ₀) (hu : IsSmoothPeriodic u₀)
    (hmean : ∀ t, ∫ x, ρ₀ t x ∂(vol (Fin (n + 1))) = ∫ x, ρ₀ 0 x ∂(vol (Fin (n + 1))))
    (hdiv : ∀ t x, div (u₀ t) x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ) (u : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, MemLp (ρ t) (ENNReal.ofReal p) (vol (Fin (n + 1))))
      ∧ ContinuousLp ρ (ENNReal.ofReal p) (Icc 0 1)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, MemLp (u t) (ENNReal.ofReal p') (vol (Fin (n + 1))))
      ∧ ContinuousLp u (ENNReal.ofReal p') (Icc 0 1)
      ∧ (∀ pt : ℝ, 1 ≤ pt → 1 + 1 / ((n + 1 : ℕ) : ℝ) < 1 / p + 1 / pt →
          ContinuousW1p u (ENNReal.ofReal pt) (Icc 0 1))
      ∧ IsWeakSolution ρ u
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, residual ρ₀ u₀ t = 0 → ρ t = ρ₀ t ∧ u t = u₀ t)
      ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          eLpNorm (fun x => u t x - u₀ t x) (ENNReal.ofReal p') (vol (Fin (n + 1)))
            ≤ ENNReal.ofReal ε :=
  exists_weak_solution_of_mainProposition' (mainProposition n) hp hpp' hpd hρ hu hmean hdiv hε

/-- **Theorem 1.1** (non-uniqueness) for `p ∈ (1, ∞)` and `1/p + 1/p̃ > 1 + 1/d`. -/
theorem exists_weak_solution_zero_initial {p p' pt : ℝ} (hp : 1 < p)
    (hpp' : 1 / p + 1 / p' = 1) (hpt : 1 ≤ pt) (h12 : 1 + 1 / ((n + 1 : ℕ) : ℝ) < 1 / p + 1 / pt)
    {ρb : (Fin (n + 1) → ℝ) → ℝ} (hc : ContDiff ℝ ∞ ρb) (hper : IsPeriodic ρb)
    (h0 : ∫ x, ρb x ∂(vol (Fin (n + 1))) = 0) :
    ∃ (ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ) (u : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, MemLp (ρ t) (ENNReal.ofReal p) (vol (Fin (n + 1))))
      ∧ ContinuousLp ρ (ENNReal.ofReal p) (Icc 0 1)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, MemLp (u t) (ENNReal.ofReal p') (vol (Fin (n + 1))))
      ∧ ContinuousLp u (ENNReal.ofReal p') (Icc 0 1)
      ∧ ContinuousW1p u (ENNReal.ofReal pt) (Icc 0 1)
      ∧ IsWeakSolution ρ u ∧ ρ 0 = (fun _ => 0) ∧ ρ 1 = ρb
      ∧ IsWeakSolution (fun _ _ => (0 : ℝ)) u :=
  exists_weak_solution_zero_initial_of_mainProposition (mainProposition n) hp hpp' hpt h12 hc
    hper h0

end ConvexIntegration.ModenaSattig
