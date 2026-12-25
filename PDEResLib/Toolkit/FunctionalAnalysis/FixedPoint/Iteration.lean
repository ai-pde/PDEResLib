import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.BoundedLift
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Iterations bounded in a strong norm and contracting in a weak norm

The abstract part of the iteration scheme of local existence proofs for nonlinear evolution
equations (Kato's scheme): iterates `fₙ` are built by solving a problem whose data depend on
`fₙ₋₁`; they stay in an invariant set and are uniformly bounded in a strong norm, while squared
differences of consecutive iterates contract geometrically in a weaker norm.

* `cauchySeq_of_sq_dist_le_contracting`: if `dist(fₙ, fₙ₊₁)² ≤ dₙ`, `d₀ ≤ C` and
  `dₙ₊₁ ≤ ρ dₙ` with `ρ < 1`, then `(fₙ)` is Cauchy.
* `exists_iterates_tendsto_of_contraction`: solvability of the step on an invariant set plus the
  contraction of the difference estimate gives an iteration sequence converging in the weak norm.
* `exists_tendsto_lift_of_contraction`: for iterates bounded in a Hilbert space `V` and contracting
  in `Y` through `I : V →L[ℝ] Y`, the limit lies in the image of `V` with the same bound, and in every
  closed set of `Y` containing the iterates.
* `eq_of_sq_norm_sub_le_contracting`: uniqueness from a self-contracting difference estimate.

Used by the local existence theorems of [11] (AMSY) and planned for the AMUXY papers.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace FixedPoint

/-- If the squared distances of consecutive terms are bounded by a sequence that contracts by a
factor `ρ < 1`, the sequence is Cauchy (with the ratio `√ρ`). -/
theorem cauchySeq_of_sq_dist_le_contracting {Y : Type*} [PseudoMetricSpace Y] {f : ℕ → Y}
    {ρ C : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) (hC : 0 ≤ C) (d : ℕ → ℝ)
    (hd : ∀ n, dist (f n) (f (n + 1)) ^ 2 ≤ d n)
    (h₀ : d 0 ≤ C) (hstep : ∀ n, d (n + 1) ≤ ρ * d n) : CauchySeq f := by
  have hbd (n : ℕ) : d n ≤ C * ρ ^ n := by
    induction n with
    | zero => simpa only [pow_zero, mul_one] using h₀
    | succ n ih =>
      calc
        _ ≤ ρ * (C * ρ ^ n) := (hstep n).trans (mul_le_mul_of_nonneg_left ih hρ₀)
        _ = _ := by rw [pow_succ]; ring
  apply cauchySeq_of_le_geometric (√ρ) (√C)
    ((Real.sqrt_lt_sqrt hρ₀ hρ).trans_eq Real.sqrt_one)
  intro n
  have hp : √(ρ ^ n) = (√ρ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hρ₀ _), ih, pow_succ]
  have h := Real.sqrt_le_sqrt ((hd n).trans (hbd n))
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_mul hC, hp] at h

/-- **The iteration converges.** Let `A` be invariant for the step relation (every `f ∈ A` has a
successor `g ∈ A` with `step f g`), let `D` bound the squared distances of the images `I f`, and let
`D` contract along consecutive steps by `ρ < 1`. Then there is an iteration sequence starting at
`f₀ ∈ A` whose images converge in the complete space `Y`. -/
theorem exists_iterates_tendsto_of_contraction {X Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    {A : Set X} {f₀ : X} (hf₀ : f₀ ∈ A) (step : X → X → Prop)
    (I : X → Y) (D : X → X → ℝ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (hex : ∀ f ∈ A, ∃ g ∈ A, step f g)
    (hdist : ∀ f ∈ A, ∀ g ∈ A, dist (I f) (I g) ^ 2 ≤ D f g)
    (hstep : ∀ f ∈ A, ∀ g ∈ A, ∀ h ∈ A, step f g → step g h → D g h ≤ ρ * D f g) :
    ∃ (f : ℕ → X) (y : Y), f 0 = f₀ ∧ (∀ n, f n ∈ A) ∧
      (∀ n, step (f n) (f (n + 1))) ∧ Tendsto (fun n => I (f n)) atTop (𝓝 y) := by
  classical
  let B := fun v : A => Classical.choose (hex v.val v.property)
  have hB (v : A) : B v ∈ A ∧ step v.val (B v) :=
    Classical.choose_spec (hex v.val v.property)
  let F : ℕ → A := Nat.rec ⟨f₀, hf₀⟩ fun _ v => ⟨B v, (hB v).1⟩
  let f (n : ℕ) := (F n).val
  have hf (n : ℕ) : f n ∈ A := (F n).property
  have hstep' (n : ℕ) : step (f n) (f (n + 1)) := (hB (F n)).2
  let d (n : ℕ) := D (f n) (f (n + 1))
  have hd (n : ℕ) : dist (I (f n)) (I (f (n + 1))) ^ 2 ≤ d n :=
    hdist _ (hf n) _ (hf (n + 1))
  have hd₀ : 0 ≤ d 0 := (sq_nonneg _).trans (hd 0)
  have hdstep (n : ℕ) : d (n + 1) ≤ ρ * d n :=
    hstep _ (hf n) _ (hf (n + 1)) _ (hf (n + 2)) (hstep' n) (hstep' (n + 1))
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_sq_dist_le_contracting hρ₀ hρ hd₀ d hd le_rfl hdstep)
  exact ⟨f, y, rfl, hf, hstep', hy⟩

/-- **The limit keeps the strong bound and the constraint.** Iterates bounded by `M` in a Hilbert
space `V`, whose images under `I : V →L[ℝ] Y` contract geometrically in squared norm and lie in a
closed set `S`, converge in `Y` to `I u` with `‖u‖ ≤ M` and `I u ∈ S`. -/
theorem exists_tendsto_lift_of_contraction
    {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (J : V →L[ℝ] Y) {f : ℕ → V} {ρ C M : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) (hC : 0 ≤ C) (hM : ∀ n, ‖f n‖ ≤ M)
    (d : ℕ → ℝ) (hd : ∀ n, ‖J (f n) - J (f (n + 1))‖ ^ 2 ≤ d n)
    (h₀ : d 0 ≤ C) (hstep : ∀ n, d (n + 1) ≤ ρ * d n)
    {S : Set Y} (hS : IsClosed S) (hf : ∀ n, J (f n) ∈ S) :
    ∃ u : V, Tendsto (fun n => J (f n)) atTop (𝓝 (J u)) ∧ ‖u‖ ≤ M ∧ J u ∈ S := by
  have h := cauchySeq_of_sq_dist_le_contracting (f := fun n => J (f n)) hρ₀ hρ hC d
    (fun n => by simpa only [dist_eq_norm] using hd n) h₀ hstep
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h
  obtain ⟨u, hu, hub⟩ := PDEResLib.exists_lift_of_tendsto_of_norm_le J hM hy
  exact ⟨u, hu.symm ▸ hy, hub, hu.symm ▸ hS.mem_of_tendsto hy (Eventually.of_forall hf)⟩

/-- **Uniqueness from a self-contracting estimate**: if `‖f − g‖² ≤ e` and `e ≤ ρ e` with `ρ < 1`,
then `f = g`. -/
theorem eq_of_sq_norm_sub_le_contracting {Y : Type*} [NormedAddCommGroup Y]
    {f g : Y} {ρ e : ℝ} (hρ : ρ < 1) (hD : ‖f - g‖ ^ 2 ≤ e) (h : e ≤ ρ * e) : f = g := by
  have he : e ≤ 0 := le_of_not_gt fun hp =>
    (not_lt_of_ge h) (mul_lt_of_lt_one_left hp hρ)
  have hz : ‖f - g‖ = 0 := by
    have hs := hD.trans he
    exact le_antisymm (le_of_sq_le_sq (by simpa only [zero_pow (by decide : 2 ≠ 0)] using hs)
      le_rfl) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

end FixedPoint
