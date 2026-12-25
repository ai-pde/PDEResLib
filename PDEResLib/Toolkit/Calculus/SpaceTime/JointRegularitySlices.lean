import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Order.OrderClosed

/-!
# Slices of jointly regular functions on space–time sets

A source hypothesis of the form `u ∈ C²(Ω̄ × [0,∞))` is encoded as: `(x,t) ↦ u x t` is `C²` on an
open set `O ⊆ E × ℝ` containing the closed cylinder `closure Ω ×ˢ Ici 0`. The lemmas here extract
from such joint regularity the data used by the PDE library, which is organised around *time
slices* `u(·,t)` and *time derivatives* `∂ₜu(x,·)`:

* `JointRegularity.isOpen_slice`, `contDiffOn_slice`, `contDiffAt_slice`, `differentiableAt_slice`,
  `continuousOn_slice` — the slice `y ↦ f (y,t)` inherits the regularity of `f` on the open slice
  `{y | (y,t) ∈ O}`;
* `JointRegularity.hasDerivAt_snd_slice` — `∂ₜ f(x,t) = Df(x,t)(0,1)`, and
  `continuousOn_fderiv_apply` — directional derivatives of a `C¹` function are continuous;
* `JointRegularity.eq_of_continuousWithinAt_Ici` — a one-sided limit identifies the value at the
  endpoint (used to pass Dirichlet data from `∂Ω × (0,∞)` to `t = 0` by continuity).
-/

open Set Filter Topology

namespace JointRegularity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The slice `{y | (y,t) ∈ O}` of an open set `O ⊆ E × G` is open. -/
theorem isOpen_slice {O : Set (E × G)} (hO : IsOpen O) (t : G) :
    IsOpen {y : E | (y, t) ∈ O} :=
  hO.preimage (continuous_id.prodMk continuous_const)

/-- A `Cⁿ` function on `O ⊆ E × G` has `Cⁿ` slices `y ↦ f (y,t)` on the slice of `O`. -/
theorem contDiffOn_slice {n : WithTop ℕ∞} {f : E × G → F} {O : Set (E × G)}
    (hf : ContDiffOn 𝕜 n f O) (t : G) :
    ContDiffOn 𝕜 n (fun y => f (y, t)) {y : E | (y, t) ∈ O} :=
  ContDiffOn.comp hf (contDiffOn_id.prodMk contDiffOn_const) fun _ hy => hy

/-- A `Cⁿ` function on an open set `O ⊆ E × G` has slices `Cⁿ` at every point `x` with
`(x,t) ∈ O`. -/
theorem contDiffAt_slice {n : WithTop ℕ∞} {f : E × G → F} {O : Set (E × G)} (hO : IsOpen O)
    (hf : ContDiffOn 𝕜 n f O) {x : E} {t : G} (hx : (x, t) ∈ O) :
    ContDiffAt 𝕜 n (fun y => f (y, t)) x :=
  (contDiffOn_slice hf t).contDiffAt ((isOpen_slice hO t).mem_nhds hx)

/-- Slices of a `Cⁿ` function (`n ≠ 0`) on an open set are differentiable. -/
theorem differentiableAt_slice {n : WithTop ℕ∞} {f : E × G → F} {O : Set (E × G)}
    (hO : IsOpen O) (hf : ContDiffOn 𝕜 n f O) {x : E} {t : G} (hx : (x, t) ∈ O) (hn : n ≠ 0) :
    DifferentiableAt 𝕜 (fun y => f (y, t)) x :=
  (contDiffAt_slice hO hf hx).differentiableAt hn

/-- Slices of a continuous function on `S ⊆ E × G` are continuous on the slice of `S`. -/
theorem continuousOn_slice {f : E × G → F} {S : Set (E × G)} (hf : ContinuousOn f S) (t : G) :
    ContinuousOn (fun y => f (y, t)) {y : E | (y, t) ∈ S} :=
  hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy => hy

/-- Time slices `τ ↦ f (x, τ)` of a continuous function on `S` are continuous on the fibre. -/
theorem continuousOn_fst_slice {f : E × G → F} {S : Set (E × G)} (hf : ContinuousOn f S)
    (x : E) : ContinuousOn (fun τ => f (x, τ)) {τ : G | (x, τ) ∈ S} :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ hτ => hτ

/-- **Time derivative of a jointly differentiable function:** if `f` is `Cⁿ` (`n ≠ 0`) on an
open set `O ⊆ E × 𝕜` and `(x,t) ∈ O`, then `τ ↦ f (x,τ)` has derivative `Df(x,t)(0,1)`
at `t`. -/
theorem hasDerivAt_snd_slice {n : WithTop ℕ∞} {f : E × 𝕜 → F} {O : Set (E × 𝕜)} (hO : IsOpen O)
    (hf : ContDiffOn 𝕜 n f O) (hn : n ≠ 0) {x : E} {t : 𝕜} (hx : (x, t) ∈ O) :
    HasDerivAt (fun τ => f (x, τ)) (fderiv 𝕜 f (x, t) ((0 : E), (1 : 𝕜))) t := by
  have hd : HasFDerivAt f (fderiv 𝕜 f (x, t)) (x, t) :=
    ((hf.differentiableOn hn).differentiableAt (hO.mem_nhds hx)).hasFDerivAt
  have hc : HasDerivAt (fun τ : 𝕜 => ((x, τ) : E × 𝕜)) ((0 : E), (1 : 𝕜)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact HasFDerivAt.comp_hasDerivAt t hd hc

/-- Time slices `τ ↦ f (x, τ)` of a `Cⁿ` function (`n ≠ 0`) on an open set `O ⊆ E × 𝕜` are
differentiable at every `t` with `(x,t) ∈ O`. -/
theorem differentiableAt_snd_slice {n : WithTop ℕ∞} {f : E × 𝕜 → F} {O : Set (E × 𝕜)}
    (hO : IsOpen O) (hf : ContDiffOn 𝕜 n f O) (hn : n ≠ 0) {x : E} {t : 𝕜} (hx : (x, t) ∈ O) :
    DifferentiableAt 𝕜 (fun τ => f (x, τ)) t :=
  (hasDerivAt_snd_slice hO hf hn hx).differentiableAt

/-- **A non-differentiable time slice rules out joint `Cⁿ` regularity** (`n ≠ 0`): if
`τ ↦ f (x, τ)` is not differentiable at `t` and `(x,t) ∈ O` (open), then `f ∉ Cⁿ(O)`. -/
theorem not_contDiffOn_of_not_differentiableAt_snd_slice {n : WithTop ℕ∞} {f : E × 𝕜 → F}
    {O : Set (E × 𝕜)} (hO : IsOpen O) (hn : n ≠ 0) {x : E} {t : 𝕜} (hx : (x, t) ∈ O)
    (h : ¬ DifferentiableAt 𝕜 (fun τ => f (x, τ)) t) : ¬ ContDiffOn 𝕜 n f O :=
  fun hf => h (differentiableAt_snd_slice hO hf hn hx)

/-- Directional derivatives `p ↦ Df(p) v` of a `Cⁿ` function (`n ≥ 1`) on an open set are
continuous there. -/
theorem continuousOn_fderiv_apply {n : WithTop ℕ∞} {f : E → F} {O : Set E} (hO : IsOpen O)
    (hf : ContDiffOn 𝕜 n f O) (hn : 1 ≤ n) (v : E) :
    ContinuousOn (fun p => fderiv 𝕜 f p v) O :=
  (hf.continuousOn_fderiv_of_isOpen hO hn).clm_apply continuousOn_const

/-- **One-sided limits determine endpoint values.** If `f` is continuous at `a` within `Ici a`
and `f = c` on `Ioi a`, then `f a = c`. -/
theorem eq_of_continuousWithinAt_Ici {β : Type*} [LinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [DenselyOrdered β] [NoMaxOrder β] {α : Type*} [TopologicalSpace α]
    [T2Space α] {f : β → α} {a : β} {c : α} (hf : ContinuousWithinAt f (Ici a) a)
    (h : ∀ t, a < t → f t = c) : f a = c := by
  have h1 : Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
    hf.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h2 : Tendsto f (𝓝[>] a) (𝓝 c) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (h t ht).symm)
  exact tendsto_nhds_unique h1 h2

/-- **Constancy on `(a,∞)` extends to `[a,∞)`.** If `f` is continuous at `a` within `Ici a` and
takes a single value on `Ioi a`, then it takes that value on all of `Ici a` (used to extend an
energy identity proved for positive times to the initial time). -/
theorem eq_on_Ici_of_eq_on_Ioi {α : Type*} [TopologicalSpace α] [T2Space α] {f : ℝ → α}
    {a : ℝ} (hf : ContinuousWithinAt f (Ici a) a)
    (h : ∀ t₁ t₂ : ℝ, a < t₁ → a < t₂ → f t₁ = f t₂) :
    ∀ t₁ t₂ : ℝ, a ≤ t₁ → a ≤ t₂ → f t₁ = f t₂ := by
  have hc : ∀ t, a ≤ t → f t = f (a + 1) := by
    intro t ht
    rcases ht.lt_or_eq with ht | ht
    · exact h t (a + 1) ht (by linarith)
    · rw [← ht]
      exact eq_of_continuousWithinAt_Ici hf fun s hs => h s (a + 1) hs (by linarith)
  intro t₁ t₂ h₁ h₂
  rw [hc t₁ h₁, hc t₂ h₂]

end JointRegularity
