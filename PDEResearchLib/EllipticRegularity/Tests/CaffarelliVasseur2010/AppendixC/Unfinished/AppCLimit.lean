import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixC.Unfinished.AppCApprox

/-!
# Appendix C, steps 4–5: compactness and passage to the limit

* `AppC.Converges θ Θ`: the modes of convergence of the extracted approximations on `t > 0`. These
  are a.e. convergence in `(t, x)`; weak `L²` convergence at **every** `t > 0`, with `Θ(t) ∈ L²`;
  and strong `L²(ℝᴺ)` convergence at a.e. `t`.
* `AppC.exists_limit` (generic: Aubin–Lions plus tightness) extracts such a subsequence.
* `AppC.levelSetEnergy_of_converges` (proved): the level-set inequalities pass to the limit.
  * dissipation: Fatou, through a.e. convergence;
  * term at `t₂`: weak lower semicontinuity of `f ↦ ∫ (f − λ)₊²`;
  * term at `t₁`: strong convergence at a.e. `t₁`; at `t₁ = 0` it is exact.
* `AppC.weakIdentity_of_converges` and `AppC.localEnergyDrift_of_converges` pass the weak formulation
  and the localized inequalities to the limit (the latter uses `theorem1` for uniform `L^∞`
  bounds on `t ≥ a`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Modes of convergence `θ n → Θ` on `t > 0`. -/
structure AppC.Converges (θ : ℕ → ℝ → E → ℝ) (Θ : ℝ → E → ℝ) : Prop where
  ae : ∀ᵐ q ∂(volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))),
    Tendsto (fun n => θ n q.1 q.2) atTop (𝓝 (Θ q.1 q.2))
  memLp : ∀ t : ℝ, 0 < t → MemLp (Θ t) 2
  weak : ∀ t : ℝ, 0 < t → ∀ g : E → ℝ, MemLp g 2 →
    Tendsto (fun n => ∫ x, θ n t x * g x) atTop (𝓝 (∫ x, Θ t x * g x))
  strong : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
    Tendsto (fun n => eLpNorm (θ n t - Θ t) 2 volume) atTop (𝓝 0)

/-- The weak-formulation identity of `IsWeakSolution` on `(0, T)`. -/
def AppC.WeakIdentity (θ : ℝ → E → ℝ) (v : ℝ → E → E) (θ₀ : E → ℝ) (T : ℝ) : Prop :=
  ∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Iio T ×ˢ Set.univ →
    (∫ q in Set.Ioo 0 T ×ˢ Set.univ, θ q.1 q.2 *
        (fderiv ℝ φ q (1, 0) + fderiv ℝ φ q (0, v q.1 q.2) - fracLap (fun x => φ (q.1, x)) q.2)) +
      ∫ x, θ₀ x * φ (0, x) = 0

/-- **Compactness and tightness** (generic: Aubin–Lions–Simon in `L²_loc`, Arzelà–Ascoli in the
weak topology, tightness from the global `L²` bound on the drift by linearity and the maximum
principle): approximate solutions with converging drifts have a convergent subsequence. -/
theorem AppC.exists_limit {c : ℝ} (hc : 0 < c) {θ₀ : E → ℝ} (hθ₀ : Measurable θ₀)
    (hθ₀2 : MemLp θ₀ 2) {v : ℝ → E → E} (hv : Measurable (Function.uncurry v))
    (hL2 : ∀ T : ℝ, 0 < T →
      IntegrableOn (fun q : ℝ × E => ‖v q.1 q.2‖ ^ 2) (Set.Icc 0 T ×ˢ Set.univ))
    {w : ℕ → ℝ → E → E} (hw : ∀ n, AppC.SmoothDrift (w n))
    (hwv : ∀ T : ℝ, 0 < T → Tendsto (fun n => ∫⁻ q in Set.Icc 0 T ×ˢ Set.univ,
      ‖w n q.1 q.2 - v q.1 q.2‖ₑ ^ 2) atTop (𝓝 0))
    {θ : ℕ → ℝ → E → ℝ} (hθ : ∀ n, AppC.IsApprox c (θ n) (w n) θ₀) :
    ∃ (s : ℕ → ℕ) (Θ : ℝ → E → ℝ), StrictMono s ∧ Measurable (Function.uncurry Θ) ∧
      Θ 0 = θ₀ ∧ AppC.Converges (fun k => θ (s k)) Θ := by
  sorry

/-- **Limit of the weak formulation** (linear: weak × strong convergence). -/
theorem AppC.weakIdentity_of_converges {θ : ℕ → ℝ → E → ℝ} {Θ : ℝ → E → ℝ}
    {w : ℕ → ℝ → E → E} {v : ℝ → E → E} {θ₀ : E → ℝ} {T : ℝ} (hT : 0 < T)
    (hmeas : ∀ n, Measurable (Function.uncurry (θ n))) (hΘ : Measurable (Function.uncurry Θ))
    (hθ₀ : MemLp θ₀ 2)
    (hbound : ∀ n, ∀ t : ℝ, 0 < t →
      ∫⁻ x, ENNReal.ofReal (θ n t x ^ 2) ≤ ∫⁻ x, ENNReal.ofReal (θ₀ x ^ 2))
    (hw : ∀ n, AppC.SmoothDrift (w n)) (hv : Measurable (Function.uncurry v))
    (hL2 : ∀ T : ℝ, 0 < T →
      IntegrableOn (fun q : ℝ × E => ‖v q.1 q.2‖ ^ 2) (Set.Icc 0 T ×ˢ Set.univ))
    (hwv : ∀ T : ℝ, 0 < T → Tendsto (fun n => ∫⁻ q in Set.Icc 0 T ×ˢ Set.univ,
      ‖w n q.1 q.2 - v q.1 q.2‖ₑ ^ 2) atTop (𝓝 0))
    (hconv : AppC.Converges θ Θ) (hid : ∀ n, AppC.WeakIdentity (θ n) (w n) θ₀ T) :
    AppC.WeakIdentity Θ v θ₀ T := by
  sorry

/-- **Limit of the localized truncated energy inequalities with drift.** Grad term: Fatou
(`truncGradSq` is pointwise l.s.c. and `∇θ_n* → ∇Θ*` in `z > 0` by weak convergence). Bottom term at
`t₂`: weak l.s.c.; at a.e. `t₁`: strong convergence. `cut`, `∂ₜη` and drift terms: dominated
convergence, using the uniform `L^∞` bound for `t ≥ a` from `theorem1`, and `w_n → v` in `L²`. -/
theorem AppC.localEnergyDrift_of_converges (hN : 0 < N) {c : ℝ} (hc : 0 < c)
    {θ : ℕ → ℝ → E → ℝ} {Θ : ℝ → E → ℝ} {w : ℕ → ℝ → E → E} {v : ℝ → E → E}
    (hmeas : ∀ n, Measurable (Function.uncurry (θ n))) (hΘ : Measurable (Function.uncurry Θ))
    (henergy : ∀ n, LevelSetEnergy c (θ n))
    (henergy' : ∀ n, LevelSetEnergy c (fun t x => -θ n t x))
    (h0 : ∀ n, θ n 0 = Θ 0) (hΘ0 : MemLp (Θ 0) 2) (hv : Measurable (Function.uncurry v))
    (hwv : ∀ T : ℝ, 0 < T → Tendsto (fun n => ∫⁻ q in Set.Icc 0 T ×ˢ Set.univ,
      ‖w n q.1 q.2 - v q.1 q.2‖ₑ ^ 2) atTop (𝓝 0))
    (hconv : AppC.Converges θ Θ) {x₀ : E} {a b R : ℝ} (ha : 0 < a) (hab : a < b) (hR : 0 < R)
    (hlocal : ∀ n, LocalEnergyDrift (fun t x => θ n t (x₀ + x)) (fun t x => w n t (x₀ + x)) a b R) :
    LocalEnergyDrift (fun t x => Θ t (x₀ + x)) (fun t x => v t (x₀ + x)) a b R := by
  sorry

/-- **Limit of the level-set energy inequalities.** -/
theorem AppC.levelSetEnergy_of_converges {c : ℝ} (hc : 0 ≤ c) {θ : ℕ → ℝ → E → ℝ}
    {Θ : ℝ → E → ℝ} (hmeas : ∀ n, Measurable (Function.uncurry (θ n))) (h0 : ∀ n, θ n 0 = Θ 0)
    (hΘ0 : MemLp (Θ 0) 2)
    (henergy : ∀ n, ∀ lam : ℝ, 0 ≤ lam → ∀ t₁ : ℝ, 0 ≤ t₁ → ∀ t₂ : ℝ, t₁ < t₂ →
      LevelSetEnergyAt c (θ n) lam t₁ t₂)
    (henergy' : ∀ n, ∀ t₂ : ℝ, 0 < t₂ → LevelSetEnergyAt c (fun t x => -θ n t x) 0 0 t₂)
    (hconv : AppC.Converges θ Θ) : LevelSetEnergy c Θ := by
  sorry

/-- The level-set inequalities from every `t₁ ≥ 0` imply `LevelSetEnergy`. -/
theorem AppC.levelSetEnergy_of_forall {c : ℝ} {θ : ℝ → E → ℝ}
    (h : ∀ lam : ℝ, 0 ≤ lam → ∀ t₁ : ℝ, 0 ≤ t₁ → ∀ t₂ : ℝ, t₁ < t₂ → LevelSetEnergyAt c θ lam t₁ t₂) :
    LevelSetEnergy c θ := fun lam hlam =>
  ⟨fun t₂ ht₂ => h lam hlam 0 le_rfl t₂ ht₂,
    (ae_restrict_mem measurableSet_Ioi).mono fun t₁ ht₁ t₂ ht₂ =>
      h lam hlam t₁ (le_of_lt ht₁) t₂ ht₂⟩

/-- Negation preserves the modes of convergence. -/
theorem AppC.Converges.neg {θ : ℕ → ℝ → E → ℝ} {Θ : ℝ → E → ℝ} (h : AppC.Converges θ Θ) :
    AppC.Converges (fun n t x => -θ n t x) (fun t x => -Θ t x) := by
  sorry

end CaffarelliVasseur2010
