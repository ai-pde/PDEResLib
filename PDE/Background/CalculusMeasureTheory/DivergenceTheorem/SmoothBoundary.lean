import PDE.Background.CalculusMeasureTheory.DivergenceTheorem.GeneralizedDivergence

/-!
# `Cᵏ` and smooth boundaries in the cylinder-chart framework

The divergence-theorem framework (`GeneralizedDivergence`) models a `C¹` boundary by cylinder
charts: `HasC1Boundary Ω` says that every boundary point lies in the neighbourhood `c.U` of a
`CylinderChart Ω`, whose graph function `c.g` is `C¹`. Many problem statements ask for a
**`Cᵏ`** or **smooth** boundary instead. We record these as the same chart condition with the
graph function of regularity `k`:

* `HasCkBoundary k Ω` — every boundary point has a cylinder chart with `ContDiff ℝ k c.g`;
* `HasSmoothBoundary Ω = HasCkBoundary ∞ Ω` — the source phrase "bounded domain with smooth
  boundary";
* `HasCkBoundary.mono`, `HasCkBoundary.hasC1Boundary`, `HasSmoothBoundary.hasC1Boundary`,
  `hasCkBoundary_one_iff` — the regularity ladder, so that every result of the `C¹` divergence
  theory (Green's identities, trace inequalities, energy methods) applies verbatim to smooth
  domains.

`Laplace.BarrierND.HasC2Boundary` (`PDE/Basics/Laplace/BarrierExteriorSphereND.lean`) is the case
`k = 2` of `HasCkBoundary` (definitionally the same statement).
-/

open scoped ContDiff

namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

/-- **`Cᵏ` boundary**: every boundary point has a cylinder chart whose graph function is `Cᵏ`. -/
def HasCkBoundary (k : WithTop ℕ∞) (Ω : Set (EN m)) : Prop :=
  ∀ x₀ ∈ frontier Ω, ∃ c : CylinderChart Ω, ContDiff ℝ k c.g ∧ x₀ ∈ c.U

/-- **Smooth (`C^∞`) boundary**: every boundary point has a cylinder chart with a `C^∞` graph
function. -/
def HasSmoothBoundary (Ω : Set (EN m)) : Prop :=
  HasCkBoundary ∞ Ω

theorem HasCkBoundary.mono {k l : WithTop ℕ∞} (hlk : l ≤ k) (h : HasCkBoundary k Ω) :
    HasCkBoundary l Ω := fun x₀ hx₀ =>
  let ⟨c, hc, hx⟩ := h x₀ hx₀
  ⟨c, hc.of_le hlk, hx⟩

/-- A `Cᵏ` boundary is a `C¹` boundary in the sense of the divergence theorem. -/
theorem HasCkBoundary.hasC1Boundary {k : WithTop ℕ∞} (h : HasCkBoundary k Ω) :
    HasC1Boundary Ω := fun x₀ hx₀ =>
  let ⟨c, _, hx⟩ := h x₀ hx₀
  ⟨c, hx⟩

/-- A smooth boundary is a `C¹` boundary. -/
theorem HasSmoothBoundary.hasC1Boundary (h : HasSmoothBoundary Ω) : HasC1Boundary Ω :=
  HasCkBoundary.hasC1Boundary h

/-- A smooth boundary is a `Cᵏ` boundary for every finite or infinite `k : ℕ∞`. -/
theorem HasSmoothBoundary.hasCkBoundary (h : HasSmoothBoundary Ω) (k : ℕ∞) :
    HasCkBoundary k Ω :=
  HasCkBoundary.mono (WithTop.coe_le_coe.mpr le_top) h

/-- For `k = 1` the chart condition is exactly `HasC1Boundary` (the graph function of a cylinder
chart is `C¹` by definition). -/
theorem hasCkBoundary_one_iff : HasCkBoundary 1 Ω ↔ HasC1Boundary Ω :=
  ⟨HasCkBoundary.hasC1Boundary, fun h x₀ hx₀ =>
    let ⟨c, hx⟩ := h x₀ hx₀
    ⟨c, c.hg, hx⟩⟩

end GeneralizedDivergenceStandalone
