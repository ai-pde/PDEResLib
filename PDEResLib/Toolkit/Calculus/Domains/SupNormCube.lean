import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The sup-norm cube in `ℝⁿ`

The open cube `{y ∈ ℝⁿ : ∀ i, |yᵢ| < a}` of `ℝⁿ = EuclideanSpace ℝ (Fin n)` (a ball of the sup
norm, not of the Euclidean norm), with the geometry used by barrier arguments on cubes.

## Main results

* `PDEResLib.openCube`, `PDEResLib.isOpen_openCube`, `PDEResLib.isBounded_openCube`,
  `PDEResLib.closure_openCube_subset`: the open cube and its closure in the closed cube.
* `PDEResLib.mem_frontier_openCube`: a boundary point has all coordinates in `[-a, a]` and some
  coordinate of absolute value exactly `a`;
  `PDEResLib.norm_sq_bounds_of_mem_frontier_openCube`: on the boundary `a² ≤ ‖y‖² ≤ n a²`.
-/

namespace PDEResLib

variable {n : ℕ}

/-- The open sup-norm cube `{y ∈ ℝⁿ : ∀ i, |yᵢ| < a}` (a sup-norm ball, not a Euclidean ball). -/
def openCube (n : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {y | ∀ i, |y i| < a}

/-- `y` belongs to `openCube n a` if and only if for every `i`, the absolute value of `y i` is
strictly less than `a`. -/
theorem mem_openCube {a : ℝ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ openCube n a ↔ ∀ i, |y i| < a := Iff.rfl

/-- `openCube n a` is open. -/
theorem isOpen_openCube (a : ℝ) : IsOpen (openCube n a) := by
  have : openCube n a = ⋂ i, {y : EuclideanSpace ℝ (Fin n) | |y i| < a} := by
    ext y; simp [openCube]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const

/-- `{y : EuclideanSpace ℝ (Fin n) | ∀ i, |y i| ≤ a}` is closed. -/
theorem isClosed_closedCube (a : ℝ) :
    IsClosed {y : EuclideanSpace ℝ (Fin n) | ∀ i, |y i| ≤ a} := by
  have : {y : EuclideanSpace ℝ (Fin n) | ∀ i, |y i| ≤ a} =
      ⋂ i, {y : EuclideanSpace ℝ (Fin n) | |y i| ≤ a} := by
    ext y; simp
  rw [this]
  exact isClosed_iInter fun i =>
    isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const

/-- The closure of `openCube n a` is contained in `{y : EuclideanSpace ℝ (Fin n) | ∀ i, |y i| ≤
a}`. -/
theorem closure_openCube_subset (a : ℝ) :
    closure (openCube n a) ⊆ {y : EuclideanSpace ℝ (Fin n) | ∀ i, |y i| ≤ a} :=
  closure_minimal (fun _ hy i => (hy i).le) (isClosed_closedCube a)

/-- On the closed cube `‖y‖² ≤ n a²`. -/
theorem norm_sq_le_of_forall_abs_le {a : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, |y i| ≤ a) : ‖y‖ ^ 2 ≤ (n : ℝ) * a ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i, y i ^ 2 ≤ ∑ _i : Fin n, a ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := hy i
        nlinarith [abs_nonneg (y i), sq_abs (y i)]
    _ = (n : ℝ) * a ^ 2 := by simp

/-- `openCube n a` is bounded. -/
theorem isBounded_openCube (a : ℝ) : Bornology.IsBounded (openCube n a) := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
    (r := Real.sqrt ((n : ℝ) * a ^ 2))).subset fun y hy => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact Real.le_sqrt_of_sq_le (norm_sq_le_of_forall_abs_le fun i => (hy i).le)

/-- **Boundary of the cube**: a point of `closure (openCube n a) \ openCube n a` has all
coordinates in `[-a, a]` and some coordinate of absolute value exactly `a`. -/
theorem mem_frontier_openCube {a : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closure (openCube n a) \ openCube n a) :
    (∀ i, |y i| ≤ a) ∧ ∃ i, |y i| = a := by
  have h1 := closure_openCube_subset a hy.1
  refine ⟨h1, ?_⟩
  by_contra h
  push Not at h
  exact hy.2 fun i => lt_of_le_of_ne (h1 i) (h i)

/-- On the boundary of the cube, `a² ≤ ‖y‖² ≤ n a²`. -/
theorem norm_sq_bounds_of_mem_frontier_openCube {a : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closure (openCube n a) \ openCube n a) :
    a ^ 2 ≤ ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ (n : ℝ) * a ^ 2 := by
  obtain ⟨h1, i, hi⟩ := mem_frontier_openCube hy
  refine ⟨?_, norm_sq_le_of_forall_abs_le h1⟩
  have h := PiLp.norm_apply_le y i
  rw [Real.norm_eq_abs, hi] at h
  have ha : 0 ≤ a := hi ▸ abs_nonneg _
  nlinarith [norm_nonneg y]

end PDEResLib
