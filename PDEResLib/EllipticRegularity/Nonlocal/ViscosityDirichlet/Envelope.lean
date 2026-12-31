import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Semicontinuous envelopes of bounded real functions

For a bounded function `F` on a topological space, `x ↦ limsup F (𝓝 x)` is the smallest upper
semicontinuous function above `F`, and `x ↦ liminf F (𝓝 x)` is the largest lower semicontinuous
function below `F`.

## Main results

* `upperSemicontinuous_limsup_nhds`, `le_limsup_nhds`, `limsup_nhds_le`: the upper envelope.
* `frequently_lt_of_lt_limsup_nhds`: the upper envelope is approached by values of `F`.
* `lowerSemicontinuous_liminf_nhds`, `liminf_nhds_le`, `le_liminf_nhds`,
  `frequently_lt_of_liminf_nhds_lt`: the same for the lower envelope.
-/

open Filter Topology

namespace EllipticRegularity

variable {X : Type*} [TopologicalSpace X] {F : X → ℝ} {m M : ℝ}

omit [TopologicalSpace X] in
/-- A function bounded above is bounded above along every filter. -/
theorem isBoundedUnder_le_of_forall_le (hM : ∀ x, F x ≤ M) (l : Filter X) :
    l.IsBoundedUnder (· ≤ ·) F :=
  isBoundedUnder_of ⟨M, hM⟩

omit [TopologicalSpace X] in
/-- A function bounded below is bounded below along every filter. -/
theorem isBoundedUnder_ge_of_forall_le (hm : ∀ x, m ≤ F x) (l : Filter X) :
    l.IsBoundedUnder (· ≥ ·) F :=
  isBoundedUnder_of ⟨m, hm⟩

/-- The upper envelope is above the function. -/
theorem le_limsup_nhds (hM : ∀ x, F x ≤ M) (x : X) : F x ≤ limsup F (𝓝 x) :=
  le_limsup_of_frequently_le (fun h ↦ h.self_of_nhds le_rfl) (isBoundedUnder_le_of_forall_le hM _)

/-- The upper envelope is at most `c` at `x` if the function is at most `c` near `x`. -/
theorem limsup_nhds_le (hm : ∀ x, m ≤ F x) {x : X} {c : ℝ} (h : ∀ᶠ y in 𝓝 x, F y ≤ c) :
    limsup F (𝓝 x) ≤ c :=
  limsup_le_of_le (isBoundedUnder_ge_of_forall_le hm _).isCoboundedUnder_le h

/-- **The upper envelope is upper semicontinuous**. -/
theorem upperSemicontinuous_limsup_nhds (hm : ∀ x, m ≤ F x) (hM : ∀ x, F x ≤ M) :
    UpperSemicontinuous fun x ↦ limsup F (𝓝 x) := fun x c hc ↦ by
  obtain ⟨c', h1, h2⟩ := exists_between hc
  have h3 := eventually_lt_of_limsup_lt h1 (isBoundedUnder_le_of_forall_le hM _)
  exact h3.eventually_nhds.mono fun y hy ↦
    (limsup_nhds_le hm (hy.mono fun _ h ↦ h.le)).trans_lt h2

/-- The upper envelope is approached by values of the function at nearby points. -/
theorem frequently_lt_of_lt_limsup_nhds (hm : ∀ x, m ≤ F x) {x : X} {c : ℝ}
    (h : c < limsup F (𝓝 x)) : ∃ᶠ y in 𝓝 x, c < F y :=
  frequently_lt_of_lt_limsup (isBoundedUnder_ge_of_forall_le hm _).isCoboundedUnder_le h

/-- The lower envelope is below the function. -/
theorem liminf_nhds_le (hm : ∀ x, m ≤ F x) (x : X) : liminf F (𝓝 x) ≤ F x :=
  liminf_le_of_frequently_le (fun h ↦ h.self_of_nhds le_rfl) (isBoundedUnder_ge_of_forall_le hm _)

/-- The lower envelope is at least `c` at `x` if the function is at least `c` near `x`. -/
theorem le_liminf_nhds (hM : ∀ x, F x ≤ M) {x : X} {c : ℝ} (h : ∀ᶠ y in 𝓝 x, c ≤ F y) :
    c ≤ liminf F (𝓝 x) :=
  le_liminf_of_le (isBoundedUnder_le_of_forall_le hM _).isCoboundedUnder_ge h

/-- **The lower envelope is lower semicontinuous**. -/
theorem lowerSemicontinuous_liminf_nhds (hm : ∀ x, m ≤ F x) (hM : ∀ x, F x ≤ M) :
    LowerSemicontinuous fun x ↦ liminf F (𝓝 x) := fun x c hc ↦ by
  obtain ⟨c', h1, h2⟩ := exists_between hc
  have h3 := eventually_lt_of_lt_liminf h2 (isBoundedUnder_ge_of_forall_le hm _)
  exact h3.eventually_nhds.mono fun y hy ↦
    h1.trans_le (le_liminf_nhds hM (hy.mono fun _ h ↦ h.le))

/-- The lower envelope is approached by values of the function at nearby points. -/
theorem frequently_lt_of_liminf_nhds_lt (hM : ∀ x, F x ≤ M) {x : X} {c : ℝ}
    (h : liminf F (𝓝 x) < c) : ∃ᶠ y in 𝓝 x, F y < c :=
  frequently_lt_of_liminf_lt (isBoundedUnder_le_of_forall_le hM _).isCoboundedUnder_ge h

end EllipticRegularity
