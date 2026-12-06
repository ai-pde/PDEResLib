import PDEResearchLib.Galerkin.Abstract.Elliptic.GalerkinElliptic
import PDEResearchLib.Galerkin.Tests.Problem101.Problem101

/-!
# Problem 103 (Evans §7, Exercise 4): linear elliptic equations

`−∇·(Aᵀ∇u) + b·∇u + cu = f` in `Ω`, `u = 0` on `∂Ω`, with `A, b, c` bounded and measurable,
the bilinear form `B` coercive on `H¹₀(Ω)` (`B(v,v) ≥ α‖v‖²_{H¹}`, `α > 0`), and `f ∈ L²(Ω)`.

**Theorem** (`problem103`). There is a unique `u ∈ H¹₀(Ω)` with `B(u, v) = ∫_Ω f v` for all
`v ∈ H¹₀(Ω)`.

Proof by the Galerkin method (the abstract theorem `exists_unique_elliptic`) on the basis
of the Dirichlet triple, with the coefficients viewed as time-independent coefficients of the
general form (`ellipticForm_dirichlet`). For `Ω = ∅` everything is trivial.

Remarks: uniform ellipticity, boundedness and `C²` regularity of `Ω` are not needed (coercivity
is assumed) and are omitted; `Ω ⊆ ℝᵈ = EuclideanSpace ℝ (Fin d)` is open and `d ≥ 1`
(`[NeZero d]`).
-/

open MeasureTheory Set Filter Topology TopologicalSpace PDEResLib
open scoped InnerProductSpace RealInnerProductSpace

namespace GalerkinTests

open AbstractGalerkin

section Form

/-!
### The elliptic bilinear form

Reuses the Dirichlet setting and the form `dirichletForm`/`formCLM` of Problem 101, with
time-independent coefficients.

* `form103 A b c u v = ∫_Ω (∇u · A ∇v + (b · ∇u) v + c u v)`, and `form103_eq` identifies it
  with `dirichletForm` for constant-in-time coefficients;
* `ellipticForm_dirichlet` — with the coercivity assumption, `formCLM` is an `EllipticForm`.
-/

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))

/-- `B(u, v) = ∫_Ω (∇u · A ∇v + (b · ∇u) v + c u v)`. -/
noncomputable def form103 (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (u v : H10 Ω) : ℝ :=
  ∫ x in Ω, (∑ i, ∑ j, A x i j * u.1.partialDerivLp i le_rfl x * v.1.partialDerivLp j le_rfl x)
    + (∑ i, b x i * u.1.partialDerivLp i le_rfl x * v.1 x)
    + c x * u.1 x * v.1 x

theorem form103_eq (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ
    (Fin d) → Fin d → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (u v : H10 Ω) :
    form103 Ω A b c u v = dirichletForm Ω (fun _ => A) (fun _ => b) (fun _ => c) t u v :=
  rfl

/-- A coercive form is an `EllipticForm` (the time variable is frozen at `t = 0`). -/
theorem ellipticForm_dirichlet {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Λ α : ℝ} (h : Coefficients A b c Λ) (hα : 0 < α)
    (hcoer : ∀ v : H10 Ω, α * ‖v‖ ^ 2 ≤ dirichletForm Ω A b c 0 v v) :
    ∃ M, EllipticForm (formCLM Ω h 0) M α :=
  ⟨_, fun u v => parabilinform_bound _ _ (coeffsAt_bdd h 0 le_rfl) u v,
    fun v => hcoer v, hα⟩

end Form

section Theorem

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))

set_option synthInstance.maxHeartbeats 80000 in
/-- **Problem 103**: existence and uniqueness of weak solutions of coercive elliptic equations. -/
theorem problem103 [NeZero d] {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ} {Λ α : ℝ}
    (hmA : ∀ i j, Measurable fun x => A x i j) (hmb : ∀ i, Measurable fun x => b x i)
    (hmc : Measurable c) (hA : ∀ x i j, |A x i j| ≤ Λ) (hb : ∀ x i, |b x i| ≤ Λ)
    (hc : ∀ x, |c x| ≤ Λ) (hα : 0 < α)
    (hcoer : ∀ v : H10 Ω, α * ‖v‖ ^ 2 ≤ form103 Ω A b c v v) (f : L2 Ω) :
    ∃! u : H10 Ω, ∀ v : H10 Ω, form103 Ω A b c u v = ∫ x in Ω, f x * emb Ω v x := by
  have hcoef : Coefficients (fun _ => A) (fun _ => b) (fun _ => c) Λ :=
    ⟨fun i j => (hmA i j).comp measurable_snd, fun i => (hmb i).comp measurable_snd,
      hmc.comp measurable_snd, fun _ => hA, fun _ => hb, fun _ => hc⟩
  have e : ∀ v, toHinv Ω f v = ∫ x in Ω, f x * emb Ω v x := fun v => by
    rw [toHinv_apply, MeasureTheory.L2.inner_def]
    simp [mul_comm]
  simp only [← e, form103_eq Ω A b c 0, ← formCLM_apply Ω hcoef]
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty
  · obtain ⟨B⟩ := exists_basis_dirichlet Ω hne
    exact exists_unique_elliptic (ellipticForm_dirichlet Ω hcoef hα hcoer).choose_spec B.w B.dense _
  · haveI := (subsingleton_of_empty Ω hne).2
    exact ⟨0, fun v => by simp [Subsingleton.elim v 0, -HkZero.toLpCLM_apply],
      fun _ _ => Subsingleton.elim _ _⟩

end Theorem

end GalerkinTests
