import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2018.MainTheorem
import PDEResearchLib.ConvexIntegration.Library.Transport.CorollaryTools

/-!
# Corollaries 1.3 and 1.4 of Modena–Székelyhidi

* `exists_weak_solution_zero_initial` (**Corollary 1.3**, non-uniqueness): for every smooth
  periodic `ρ̄₀` with zero mean there is a weak solution `(ρ, u)` of the transport equation with
  `u ∈ C([0,1]; W^{1,p̃} ∩ L^{p'})`, `ρ ∈ C([0,1]; L^p)`, `ρ(0) = 0` and `ρ(1) = ρ̄₀`; since
  `ρ ≡ 0` is also a weak solution for the same `u` (`IsWeakSolution.zero`), the Cauchy problem
  with zero initial datum has two distinct weak solutions whenever `ρ̄₀ ≠ 0`.
* `exists_weak_solution_nonconst_norm` (**Corollary 1.4**, non-renormalized solution): there is a
  weak solution whose `L^p` norm is not constant in time.

Both follow from Theorem 1.2 (`exists_weak_solution`) applied to `ρ̄(t, x) = χ(t) ρ̄₀(x)`.
-/

open MeasureTheory Set Torus
open scoped ContDiff ENNReal

namespace ConvexIntegration

/-- **Corollary 1.3** (non-uniqueness). -/
theorem exists_weak_solution_zero_initial {n : ℕ} (hn : 2 ≤ n) {p p' pt : ℝ} (hp : 1 < p)
    (hpp' : 1 / p + 1 / p' = 1) (hpt : 1 ≤ pt) (h12 : 1 + 1 / (n : ℝ) < 1 / p + 1 / pt)
    {ρb : (Fin (n + 1) → ℝ) → ℝ} (hc : ContDiff ℝ ∞ ρb) (hper : IsPeriodic ρb)
    (h0 : ∫ x, ρb x ∂(vol (Fin (n + 1))) = 0) :
    ∃ (ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ) (u : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, MemLp (ρ t) (ENNReal.ofReal p) (vol (Fin (n + 1))))
      ∧ ContinuousLp ρ (ENNReal.ofReal p) (Icc 0 1)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, MemLp (u t) (ENNReal.ofReal p') (vol (Fin (n + 1))))
      ∧ ContinuousLp u (ENNReal.ofReal p') (Icc 0 1)
      ∧ ContinuousW1p u (ENNReal.ofReal pt) (Icc 0 1)
      ∧ IsWeakSolution ρ u
      ∧ ρ 0 = (fun _ => 0)
      ∧ ρ 1 = ρb
      ∧ IsWeakSolution (fun _ _ => (0 : ℝ)) u := by
  obtain ⟨ρ, u, h₁, h₂, h₃, h₄, h₅, hsol, hρ0, hρ1, -⟩ :=
    exists_weak_solution hn hp hpp' hpt h12
      (isSmoothPeriodic_timeProduct contDiff_timeCutoff hc hper)
      (integral_timeProduct_eq timeCutoff h0) one_pos
  refine ⟨ρ, u, h₁, h₂, h₃, h₄, h₅, hsol, ?_, ?_, hsol.zero_of⟩
  · rw [hρ0, timeProduct_timeCutoff_zero]
  · rw [hρ1, timeProduct_timeCutoff_one]

/-- **Corollary 1.4** (non-renormalized solution): a weak solution whose `L^p` norm is not
constant in time (`‖ρ(0)‖_{L^p} = 0 ≠ ‖ρ(1)‖_{L^p}`). -/
theorem exists_weak_solution_nonconst_norm {n : ℕ} (hn : 2 ≤ n) {p p' pt : ℝ} (hp : 1 < p)
    (hpp' : 1 / p + 1 / p' = 1) (hpt : 1 ≤ pt) (h12 : 1 + 1 / (n : ℝ) < 1 / p + 1 / pt) :
    ∃ (ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ) (u : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, MemLp (ρ t) (ENNReal.ofReal p) (vol (Fin (n + 1))))
      ∧ ContinuousLp ρ (ENNReal.ofReal p) (Icc 0 1)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, MemLp (u t) (ENNReal.ofReal p') (vol (Fin (n + 1))))
      ∧ ContinuousLp u (ENNReal.ofReal p') (Icc 0 1)
      ∧ ContinuousW1p u (ENNReal.ofReal pt) (Icc 0 1)
      ∧ IsWeakSolution ρ u
      ∧ eLpNorm (ρ 0) (ENNReal.ofReal p) (vol (Fin (n + 1)))
          ≠ eLpNorm (ρ 1) (ENNReal.ofReal p) (vol (Fin (n + 1))) := by
  obtain ⟨P⟩ := Profile.exists_profile
  have hd : 1 ≤ n + 1 := Nat.succ_pos n
  obtain ⟨ρ, u, h₁, h₂, h₃, h₄, h₅, hsol, hρ0, hρ1, -⟩ :=
    exists_weak_solution_zero_initial hn hp hpp' hpt h12 (contDiff_modelDensity P hd)
      (isPeriodic_modelDensity P hd) (integral_modelDensity P hd (by omega))
  refine ⟨ρ, u, h₁, h₂, h₃, h₄, h₅, hsol, ?_⟩
  rw [hρ0, hρ1, eLpNorm_zero']
  exact (eLpNorm_modelDensity_ne_zero P hd
    (by simpa using (show (0 : ℝ) < p by linarith))).symm

end ConvexIntegration
