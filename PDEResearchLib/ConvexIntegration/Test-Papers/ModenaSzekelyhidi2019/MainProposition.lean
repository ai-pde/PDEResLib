import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.MainTheorem
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Mikado
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Proposition41.Main

/-!
# Non-renormalized solutions, IX: Proposition 4.1 and the unconditional statements

`NonRenormalized.mainProposition`: **Proposition 4.1** of Modena–Székelyhidi (2019), the one-step
improvement with the estimates (39a)–(39d) and the exact-preservation clause
(`NonRenormalized.MainProposition n`), proved in `Proposition41/`:

* `Flow/`: the two-time flow of a smooth periodic divergence-free field (`C^∞` jointly, by
  bootstrapping the `PDE` library's `C¹` flow theory through the variational system;
  `|det D_x X| = 1` by Liouville), and in `Proposition41/Flows.lean` the inverse flow maps `Φᵢ` of
  (53) as smooth families of volume-preserving diffeomorphisms, transported by `u₀`, with
  `‖DΦᵢ‖, ‖DΦᵢ⁻¹‖ ≤ 2` near `tᵢ` (71a);
* `Diffeo/`: the `Φ`-layer of Section 3 (Lemmas 3.2, 3.3, 3.4, 3.6, 3.9 with a diffeomorphism),
  reduced to the `Φ = id` results of the `ConvexIntegration` library, and its time-dependent
  version (`Torus.SFlow`, the transport identity);
* `Proposition41/`: the partition of unity `{ζᵢ}`, the cutoff `ψ` (54), the perturbations (55)
  (with the density coefficient `(DΦᵢ R₀)ⱼ`, which removes the term `R_flow`), the new defect
  (59)–(62), the continuity-defect equation, the estimates of Lemmas 5.3–6.7 and a sequential
  choice of the parameters `λ', μ', λ'', μ''` replacing (72)–(73).

With it, Theorems 1.1 and 1.2 hold unconditionally (`NonRenormalized.exists_weak_solution`,
`NonRenormalized.exists_weak_solution'`, `NonRenormalized.exists_weak_solution_zero_initial`).
-/

open MeasureTheory Set Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.NonRenormalized

/-- **Proposition 4.1** (Modena–Székelyhidi 2019), proved in `Proposition41/`. -/
theorem mainProposition (n : ℕ) (hn : 2 ≤ n) : MainProposition n :=
  mainProposition_holds n hn

variable {n : ℕ}

/-- **Theorem 1.2** (with (d)), unconditionally. -/
theorem exists_weak_solution (hn : 2 ≤ n) {ρ₀ : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {u₀ : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} (hρ : IsSmoothPeriodic ρ₀)
    (hu : IsSmoothPeriodic u₀)
    (hmean : ∀ t, ∫ x, ρ₀ t x ∂(vol (Fin (n + 1))) = ∫ x, ρ₀ 0 x ∂(vol (Fin (n + 1))))
    (hdiv : ∀ t x, div (u₀ t) x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ) (u : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
      HasRegularity ρ u ∧ IsWeakSolution ρ u
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, residual ρ₀ u₀ t = 0 → ρ t = ρ₀ t ∧ u t = u₀ t)
      ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          eLpNorm (fun x => ρ t x - ρ₀ t x) 1 (vol (Fin (n + 1))) ≤ ENNReal.ofReal ε := by
  obtain ⟨M, hM, hstep⟩ := mainProposition n hn
  exact exists_weak_solution_of_hasStep hn hM hstep hρ hu hmean hdiv hε

/-- **Theorem 1.2** (with (d')), unconditionally. -/
theorem exists_weak_solution' (hn : 2 ≤ n) {ρ₀ : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {u₀ : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} (hρ : IsSmoothPeriodic ρ₀)
    (hu : IsSmoothPeriodic u₀)
    (hmean : ∀ t, ∫ x, ρ₀ t x ∂(vol (Fin (n + 1))) = ∫ x, ρ₀ 0 x ∂(vol (Fin (n + 1))))
    (hdiv : ∀ t x, div (u₀ t) x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ) (u : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
      HasRegularity ρ u ∧ IsWeakSolution ρ u
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, residual ρ₀ u₀ t = 0 → ρ t = ρ₀ t ∧ u t = u₀ t)
      ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖u t x - u₀ t x‖ ≤ ε := by
  obtain ⟨M, hM, hstep⟩ := mainProposition n hn
  exact exists_weak_solution_of_hasStep' hn hM hstep hρ hu hmean hdiv hε

/-- **Theorem 1.1**, unconditionally. -/
theorem exists_weak_solution_zero_initial (hn : 2 ≤ n) {ρb : (Fin (n + 1) → ℝ) → ℝ}
    (hc : ContDiff ℝ ∞ ρb) (hper : IsPeriodic ρb) (h0 : ∫ x, ρb x ∂(vol (Fin (n + 1))) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ) (u : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
      HasRegularity ρ u ∧ IsWeakSolution ρ u
      ∧ ρ 0 = (fun _ => 0) ∧ ρ 1 = ρb
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖u t x‖ ≤ ε)
      ∧ IsWeakSolution (fun _ _ => (0 : ℝ)) u := by
  obtain ⟨M, hM, hstep⟩ := mainProposition n hn
  exact exists_weak_solution_zero_initial_of_hasStep hn hM hstep hc hper h0 hε

end ConvexIntegration.NonRenormalized
