import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Dirichlet.DirichletPrinciple
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Weak solutions of `−div(A Dv) = 0` with bounded measurable symmetric coefficients

For a bounded, measurable, symmetric, uniformly elliptic coefficient matrix `A` on an open set
`Ω ⊆ ℝᵈ = EuclideanSpace ℝ (Fin d)` (`λ|ξ|² ≤ A ξ·ξ ≤ Λ|ξ|²`), the coefficient form
`a(u,v) = ∫_Ω A Du·Dv` on `H¹(Ω)` (`WkpSpace volume Ω 2 1 ℝ`),
weak solutions with boundary value `g` (`v − g ∈ H¹₀(Ω)`, `a(v,φ) = 0` for `φ ∈ H¹₀`), the energy
estimate `∫|Dv|² ≤ (Λ/λ)² ∫|Dg|²`, and the Dirichlet principle: minimisers of `I(f) = a(f,f)` over
`{f : f − g ∈ H¹₀}` are weak solutions.
-/

open MeasureTheory Set Filter Topology TopologicalSpace PDEResLib
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Bounded measurable symmetric uniformly elliptic coefficients** `A = (a_{ij})`:
`λ Σξᵢ² ≤ Σ a_{ij} ξᵢ ξⱼ ≤ Λ Σξᵢ²`. -/
structure EllipticCoeffs (d : ℕ) (lam Lam : ℝ) where
  /-- The coefficients `a_{ij}(x)`. -/
  a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ
  /-- The coefficients are measurable. -/
  measurable : ∀ i j, Measurable (a i j)
  /-- The coefficient matrix is symmetric. -/
  symm : ∀ i j x, a i j x = a j i x
  /-- The ellipticity bound from below with constant `λ`. -/
  lower : ∀ x (ξ : Fin d → ℝ), lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j
  /-- The bound from above with constant `Λ`. -/
  upper : ∀ x (ξ : Fin d → ℝ), ∑ i, ∑ j, a i j x * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2

variable {lam Lam : ℝ} (A : EllipticCoeffs d lam Lam)

/-- The bilinear form `(ξ, η) ↦ Σ a_{ij}(x) ξᵢ ηⱼ` of the coefficient matrix at `x`. -/
private def EllipticCoeffs.bilin (x : EuclideanSpace ℝ (Fin d)) :
    LinearMap.BilinForm ℝ (Fin d → ℝ) := Matrix.toBilin' (.of fun i j ↦ A.a i j x)

private lemma EllipticCoeffs.bilin_apply (x : EuclideanSpace ℝ (Fin d)) (ξ η : Fin d → ℝ) :
    A.bilin x ξ η = ∑ i, ∑ j, A.a i j x * ξ i * η j := by
  simp [bilin, Matrix.toBilin'_apply, mul_comm]

private lemma EllipticCoeffs.bilin_isSymm (x : EuclideanSpace ℝ (Fin d)) :
    LinearMap.IsSymm (A.bilin x) :=
  ⟨fun ξ η ↦ (A.bilin_apply x ξ η).trans ((Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [A.symm]; ring)).trans (A.bilin_apply x η ξ).symm)⟩

include A in
/-- `λ ≤ Λ` in dimension `d ≥ 1`. -/
private lemma EllipticCoeffs.lam_le [NeZero d] : lam ≤ Lam := by
  simpa [Pi.single_apply] using (A.lower 0 (Pi.single 0 1)).trans (A.upper 0 (Pi.single 0 1))

/-- A bound `|Q(ξ)| ≤ M |ξ|²` for the quadratic form bounds the entries of the (symmetric) matrix:
`4 a_{ij} = Q(eᵢ + eⱼ) − Q(eᵢ − eⱼ)` and `|eᵢ + eⱼ|² + |eᵢ − eⱼ|² = 4`. -/
private lemma EllipticCoeffs.abs_le_of_abs_quad_le {x : EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hM : ∀ ξ : Fin d → ℝ, |A.bilin x ξ ξ| ≤ M * ∑ i, ξ i ^ 2) (i j : Fin d) :
    |A.a i j x| ≤ M := by
  set e : Fin d → Fin d → ℝ := fun i ↦ Pi.single i 1
  have hB (i j) : A.bilin x (e i) (e j) = A.a i j x := Matrix.toBilin'_single _ i j
  have he (i) : ∑ k, e i k ^ 2 = 1 := by simp [e, Pi.single_apply]
  have hN : ∑ k, (e i + e j) k ^ 2 + ∑ k, (e i - e j) k ^ 2 = 4 := by
    have h (k) : (e i + e j) k ^ 2 + (e i - e j) k ^ 2 = 2 * e i k ^ 2 + 2 * e j k ^ 2 := by
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ ↦ h k, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, he, he]
    norm_num
  have h1 := abs_le.1 (hM (e i + e j))
  have h2 := abs_le.1 (hM (e i - e j))
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hB, A.symm j i] at h1 h2
  exact _root_.abs_le.2 ⟨by linear_combination (h1.1 + h2.2 + M * hN) / 4,
    by linear_combination (h1.2 + h2.1 + M * hN) / 4⟩

/-- Entries are bounded by `Λ` (from the two-sided quadratic bounds). -/
theorem EllipticCoeffs.abs_le (hlam : 0 ≤ lam) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    |A.a i j x| ≤ Lam := by
  refine A.abs_le_of_abs_quad_le (fun ξ ↦ ?_) i j
  rw [bilin_apply, abs_of_nonneg ((by positivity : 0 ≤ lam * ∑ i, ξ i ^ 2).trans (A.lower x ξ))]
  exact A.upper x ξ

/-- Entry bound without `0 ≤ lam` assumption: `|a_{ij}(x)| ≤ |λ| + |Λ|`. -/
private lemma abs_le_gen (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    |A.a i j x| ≤ |lam| + |Lam| := by
  refine A.abs_le_of_abs_quad_le (fun ξ ↦ ?_) i j
  have hS : 0 ≤ ∑ i, ξ i ^ 2 := by positivity
  rw [A.bilin_apply]
  exact _root_.abs_le.2 ⟨by nlinarith [A.lower x ξ, neg_abs_le lam, abs_nonneg Lam],
    by nlinarith [A.upper x ξ, le_abs_self Lam, abs_nonneg lam]⟩

/-- From `b² ≤ p q`, `0 ≤ p ≤ L P` and `0 ≤ q ≤ L Q` follows `|b| ≤ L √P √Q`. -/
private lemma abs_le_mul_sqrt_mul_sqrt {b p q L P Q : ℝ} (h : b ^ 2 ≤ p * q) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hpP : p ≤ L * P) (hqQ : q ≤ L * Q) (hL : 0 ≤ L) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    |b| ≤ L * √P * √Q := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hP, Real.sq_sqrt hQ]
  exact (h.trans (mul_le_mul hpP hqQ hq (hp.trans hpP))).trans_eq (by ring)

/-- **Pointwise Cauchy–Schwarz for the `A`-form**: `|Σ a_{ij} ξⱼ ηᵢ| ≤ Λ |ξ| |η|`. -/
theorem EllipticCoeffs.abs_bilin_le [NeZero d] (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ (Fin d))
    (ξ η : Fin d → ℝ) :
    |∑ i, ∑ j, A.a i j x * ξ j * η i| ≤
      Lam * Real.sqrt (∑ i, ξ i ^ 2) * Real.sqrt (∑ i, η i ^ 2) := by
  have hpos (ξ : Fin d → ℝ) : 0 ≤ A.bilin x ξ ξ :=
    A.bilin_apply x ξ ξ ▸ (by positivity : 0 ≤ lam * ∑ i, ξ i ^ 2).trans (A.lower x ξ)
  have hup (ξ : Fin d → ℝ) := (A.bilin_apply x ξ ξ).trans_le (A.upper x ξ)
  have h := (A.bilin x).apply_sq_le_of_symm hpos (A.bilin_isSymm x) ξ η
  rw [← (A.bilin_isSymm x).eq, A.bilin_apply x η ξ] at h
  simp only [mul_right_comm _ (ξ _)]
  exact abs_le_mul_sqrt_mul_sqrt h (hpos ξ) (hpos η) (hup ξ) (hup η) (hlam.trans A.lam_le)
    (by positivity) (by positivity)

/-- The coefficient form `a(u,v) = ∫_Ω Σ a_{ij} ∂ⱼu ∂ᵢv`. -/
noncomputable def coeffForm (u v : WkpSpace volume Ω 2 1 ℝ) : ℝ :=
  ∑ i, ∑ j, ∫ x in Ω, A.a i j x * u.partialDerivLp j le_rfl x *
    v.partialDerivLp i le_rfl x

/-- Each integrand `a_{ij} ∂ⱼu ∂ᵢv` is integrable (no `hlam` needed). -/
theorem coeffForm_integrable (u v : WkpSpace volume Ω 2 1 ℝ) (i j : Fin d) :
    Integrable (fun x ↦ A.a i j x * u.partialDerivLp j le_rfl x *
      v.partialDerivLp i le_rfl x) (volume.restrict (Ω : Set _)) := by
  have hprod : Integrable (fun x ↦ u.partialDerivLp j le_rfl x *
      v.partialDerivLp i le_rfl x) (volume.restrict (Ω : Set _)) :=
    MemLp.integrable_mul (Lp.memLp (u.partialDerivLp j le_rfl))
      (Lp.memLp (v.partialDerivLp i le_rfl))
  have hmeas : AEStronglyMeasurable (A.a i j) (volume.restrict (Ω : Set _)) :=
    (A.measurable i j).aestronglyMeasurable
  have hbnd : ∀ᵐ x ∂(volume.restrict (Ω : Set _)), ‖A.a i j x‖ ≤ |lam| + |Lam| :=
    ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_le_gen A i j x
  exact (hprod.bdd_mul hmeas hbnd).congr (ae_of_all _ fun x ↦ by ring)

/-- `coeffForm A` is symmetric in its last two arguments. -/
theorem coeffForm_comm (u v : WkpSpace volume Ω 2 1 ℝ) : coeffForm A u v = coeffForm A v u := by
  simp only [coeffForm]
  rw [Finset.sum_comm]
  congr 1; ext i; congr 1; ext j
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have h : A.a j i y = A.a i j y := A.symm j i y
  dsimp only; rw [h]; ring

/-- `coeffForm` preserves addition in the second argument. -/
theorem coeffForm_add_right (u v w : WkpSpace volume Ω 2 1 ℝ) :
    coeffForm A u (v + w) = coeffForm A u v + coeffForm A u w := by
  unfold coeffForm
  simp only [WkpSpace.partialDerivLp_add]
  rw [← Finset.sum_add_distrib]
  congr 1; ext i; rw [← Finset.sum_add_distrib]; congr 1; ext j
  rw [← integral_add (coeffForm_integrable A u v i j) (coeffForm_integrable A u w i j)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (v.partialDerivLp i le_rfl) (w.partialDerivLp i le_rfl)] with y hy
  rw [hy, Pi.add_apply]; ring

/-- `coeffForm A u (c • w)` equals `c * coeffForm A u w`. -/
theorem coeffForm_smul_right (u : WkpSpace volume Ω 2 1 ℝ) (c : ℝ) (w : WkpSpace volume Ω 2 1 ℝ) :
    coeffForm A u (c • w) = c * coeffForm A u w := by
  unfold coeffForm
  simp only [WkpSpace.partialDerivLp_smul, Finset.mul_sum]
  congr 1; ext i; congr 1; ext j
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (w.partialDerivLp i le_rfl)] with y hy
  rw [hy, Pi.smul_apply, smul_eq_mul]; ring

/-- `coeffForm` preserves subtraction in the second argument. -/
theorem coeffForm_sub_right (u v w : WkpSpace volume Ω 2 1 ℝ) :
    coeffForm A u (v - w) = coeffForm A u v - coeffForm A u w := by
  have hsub : v - w = v + (-1 : ℝ) • w := by rw [neg_one_smul]; abel
  rw [hsub, coeffForm_add_right A u v ((-1 : ℝ) • w), coeffForm_smul_right A u (-1) w]; ring

/-- `a(u,u)` is the integral of the quadratic form. -/
private theorem coeffForm_self_eq_integral (u : WkpSpace volume Ω 2 1 ℝ) :
    coeffForm A u u = ∫ x in Ω, ∑ i, ∑ j, A.a i j x * u.partialDerivLp j le_rfl x *
      u.partialDerivLp i le_rfl x := by
  rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ coeffForm_integrable A u u i j]
  exact Finset.sum_congr rfl fun i _ ↦
    (integral_finsetSum _ fun j _ ↦ coeffForm_integrable A u u i j).symm

/-- The squares of the weak partial derivatives are integrable. -/
private theorem integrable_sq_partialDerivLp (u : WkpSpace volume Ω 2 1 ℝ) (i : Fin d) :
    Integrable (fun x ↦ (u.partialDerivLp i le_rfl x) ^ 2) (volume.restrict (Ω : Set _)) :=
  (Lp.memLp (u.partialDerivLp i le_rfl)).integrable_sq

/-- The Dirichlet energy is the integral of the sum of the squares. -/
private theorem dirichletEnergy_eq_integral (u : WkpSpace volume Ω 2 1 ℝ) :
    dirichletEnergy u = ∫ x in Ω, ∑ i, (u.partialDerivLp i le_rfl x) ^ 2 := by
  rw [dirichletEnergy_eq_sum, integral_finsetSum _ fun i _ ↦ integrable_sq_partialDerivLp u i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [sq])

/-- **Ellipticity integrated**: `λ ∫|Du|² ≤ a(u,u)`. -/
theorem le_coeffForm_self (u : WkpSpace volume Ω 2 1 ℝ) :
    lam * dirichletEnergy u ≤ coeffForm A u u := by
  rw [coeffForm_self_eq_integral, dirichletEnergy_eq_integral, ← integral_const_mul]
  refine integral_mono ((integrable_finsetSum _ fun i _ ↦
    integrable_sq_partialDerivLp u i).const_mul _) (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ coeffForm_integrable A u u i j) fun x ↦ ?_
  simpa only [mul_right_comm] using A.lower x fun i ↦ u.partialDerivLp i le_rfl x

/-- **Upper bound**: `a(u,u) ≤ Λ E(u)`. -/
theorem coeffForm_self_le (u : WkpSpace volume Ω 2 1 ℝ) :
    coeffForm A u u ≤ Lam * dirichletEnergy u := by
  rw [coeffForm_self_eq_integral, dirichletEnergy_eq_integral, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    coeffForm_integrable A u u i j) ((integrable_finsetSum _ fun i _ ↦
      integrable_sq_partialDerivLp u i).const_mul _) fun x ↦ ?_
  simpa only [mul_right_comm] using A.upper x fun i ↦ u.partialDerivLp i le_rfl x

/-- The coefficient form as a bilinear form on `H¹(Ω)`. -/
private noncomputable def coeffBilin : LinearMap.BilinForm ℝ (WkpSpace volume Ω 2 1 ℝ) :=
  LinearMap.mk₂ ℝ (coeffForm A)
    (fun u v w ↦ by simp only [coeffForm_comm A _ w, coeffForm_add_right])
    (fun c u w ↦ by simp only [coeffForm_comm A _ w, coeffForm_smul_right, smul_eq_mul])
    (coeffForm_add_right A) (fun c u w ↦ coeffForm_smul_right A u c w)

/-- **Boundedness**: `|a(u,v)| ≤ Λ √E(u) √E(v)` via integral-level Cauchy–Schwarz. -/
theorem abs_coeffForm_le [NeZero d] (hlam : 0 ≤ lam) (u v : WkpSpace volume Ω 2 1 ℝ) :
    |coeffForm A u v| ≤ Lam * Real.sqrt (dirichletEnergy u) * Real.sqrt (dirichletEnergy v) := by
  have hpos (w : WkpSpace volume Ω 2 1 ℝ) : 0 ≤ coeffForm A w w :=
    (mul_nonneg hlam (dirichletEnergy_nonneg w)).trans (le_coeffForm_self A w)
  exact abs_le_mul_sqrt_mul_sqrt
    ((coeffBilin A).apply_sq_le_of_symm hpos ⟨fun u v ↦ coeffForm_comm A u v⟩ u v) (hpos u) (hpos v)
    (coeffForm_self_le A u) (coeffForm_self_le A v) (hlam.trans A.lam_le)
    (dirichletEnergy_nonneg u) (dirichletEnergy_nonneg v)

/-- **Weak solution of `−div(A Dv) = 0` with boundary value `g`**: `v − g ∈ H¹₀(Ω)` and
`a(v, φ) = 0` for all `φ ∈ H¹₀(Ω)`. -/
def IsCoeffWeakSolution (g v : WkpSpace volume Ω 2 1 ℝ) : Prop :=
  v - g ∈ WkpZero volume Ω 2 1 ℝ ∧ ∀ φ ∈ WkpZero volume Ω 2 1 ℝ, coeffForm A v φ = 0

/-- **Energy estimate**: `∫|Dv|² ≤ (Λ/λ)² ∫|Dg|²`. -/
theorem IsCoeffWeakSolution.dirichletEnergy_le [NeZero d] (hlam : 0 < lam)
    {g v : WkpSpace volume Ω 2 1 ℝ}
    (hv : IsCoeffWeakSolution A g v) :
    dirichletEnergy v ≤ (Lam / lam) ^ 2 * dirichletEnergy g := by
  -- `a(v, v) ≤ a(g, g)`, since `a(v, v - g) = 0` and `a(v - g, v - g) ≥ 0`
  have h := hv.2 (v - g) hv.1
  have hpos := (mul_nonneg hlam.le (dirichletEnergy_nonneg (v - g))).trans
    (le_coeffForm_self A (v - g))
  rw [coeffForm_sub_right, coeffForm_comm A _ v, coeffForm_comm A _ g, h, coeffForm_sub_right,
    coeffForm_comm A g v] at hpos
  rw [coeffForm_sub_right] at h
  have hE := dirichletEnergy_nonneg g
  have hL : 1 ≤ Lam / lam := (one_le_div hlam).2 A.lam_le
  calc dirichletEnergy v ≤ Lam / lam * dirichletEnergy g := by
        rw [div_mul_eq_mul_div, le_div_iff₀' hlam]
        linarith [le_coeffForm_self A v, coeffForm_self_le A g]
    _ ≤ (Lam / lam) ^ 2 * dirichletEnergy g := by
        gcongr
        exact le_self_pow₀ hL two_ne_zero

/-- The energy functional `I(f) = a(f,f)`. -/
noncomputable def coeffEnergy (f : WkpSpace volume Ω 2 1 ℝ) : ℝ := coeffForm A f f

/-- **Minimiser of `I` over `{f : f − g ∈ H¹₀}`**. -/
def IsCoeffMinimizer (g v : WkpSpace volume Ω 2 1 ℝ) : Prop :=
  v - g ∈ WkpZero volume Ω 2 1 ℝ ∧
    ∀ f : WkpSpace volume Ω 2 1 ℝ, f - g ∈ WkpZero volume Ω 2 1 ℝ →
      coeffEnergy A v ≤ coeffEnergy A f

/-- **Dirichlet's principle**: a minimiser of `I` is a weak solution. -/
theorem IsCoeffMinimizer.isCoeffWeakSolution {g v : WkpSpace volume Ω 2 1 ℝ}
    (hv : IsCoeffMinimizer A g v) : IsCoeffWeakSolution A g v := by
  refine ⟨hv.1, fun φ hφ ↦ linear_coeff_eq_zero (M := coeffEnergy A φ) fun t ↦ ?_⟩
  have h := hv.2 (v + t • φ) (by
    rw [add_sub_right_comm]
    exact Submodule.add_mem _ hv.1 (Submodule.smul_mem _ t hφ))
  have hexp : coeffEnergy A (v + t • φ) =
      coeffEnergy A v + 2 * t * coeffForm A v φ + t ^ 2 * coeffEnergy A φ := by
    change coeffBilin A _ _ = _
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    change coeffForm A v v + t * coeffForm A φ v + t * (coeffForm A v φ + t * coeffForm A φ φ) = _
    rw [coeffForm_comm A φ v, coeffEnergy, coeffEnergy]
    ring
  linarith

end Elliptic
