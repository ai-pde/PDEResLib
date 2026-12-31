import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Optimal transport: couplings, transport costs and the Wasserstein distance

For measures `μ` on `X` and `ν` on `Y`, a **coupling** (transport plan) is a measure `π` on `X × Y`
with marginals `μ` and `ν` (`OptimalTransport.IsCoupling μ ν π`). For a cost
`c : X × Y → ℝ≥0∞` the **transport cost** of `π` is `∫ c dπ` (`transportCost c π`), and the
**optimal cost** is the infimum over couplings (`optimalCost c μ ν`, the Kantorovich problem). A
coupling attaining it is **optimal** (`IsOptimal c μ ν π`).

On an extended metric space `X` and for `1 ≤ p < ∞`, the **`p`-Wasserstein distance** is

  `W_p(μ, ν) = (inf_π ∫ d(x, y)^p dπ(x, y))^{1/p}`   (`wasserstein p μ ν`, in `ℝ≥0∞`).

Basic couplings: the product coupling `μ ⊗ ν` (`isCoupling_prod`), the swapped coupling
(`IsCoupling.swap`), and the diagonal coupling `(id, id)_# μ` (`isCoupling_diag`). Hence
`optimalCost c ν μ = optimalCost (c ∘ swap) μ ν` (`optimalCost_swap`), `W_p` is symmetric
(`wasserstein_comm`), and `W_p(μ, μ) = 0` (`wasserstein_self`).

All costs and distances take values in `ℝ≥0∞`, so no integrability hypotheses are needed to state
them; infinite cost is recorded as `∞`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace OptimalTransport

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- `π` is a **coupling** of `μ` and `ν`: its marginals are `μ` and `ν`. -/
structure IsCoupling (μ : Measure X) (ν : Measure Y) (π : Measure (X × Y)) : Prop where
  /-- The first marginal is `μ`. -/
  map_fst : π.map Prod.fst = μ
  /-- The second marginal is `ν`. -/
  map_snd : π.map Prod.snd = ν

/-- The set `Π(μ, ν)` of couplings. -/
def couplings (μ : Measure X) (ν : Measure Y) : Set (Measure (X × Y)) := {π | IsCoupling μ ν π}

/-- The transport cost `∫ c dπ` of a plan `π`. -/
def transportCost (c : X × Y → ℝ≥0∞) (π : Measure (X × Y)) : ℝ≥0∞ := ∫⁻ z, c z ∂π

/-- The optimal (Kantorovich) cost `inf_{π ∈ Π(μ,ν)} ∫ c dπ`. -/
def optimalCost (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  ⨅ π ∈ couplings μ ν, transportCost c π

/-- `π` is an **optimal coupling** for the cost `c`. -/
structure IsOptimal (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) (π : Measure (X × Y)) :
    Prop where
  /-- `π` is a coupling of `μ` and `ν`. -/
  isCoupling : IsCoupling μ ν π
  /-- The transport cost of `π` is the optimal cost. -/
  cost_eq : transportCost c π = optimalCost c μ ν

/-- The optimal cost is at most the cost of any coupling. -/
theorem optimalCost_le {c : X × Y → ℝ≥0∞} {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    (hπ : IsCoupling μ ν π) : optimalCost c μ ν ≤ transportCost c π :=
  iInf₂_le π hπ

/-- A lower bound for the cost of every coupling is a lower bound for the optimal cost. -/
theorem le_optimalCost {c : X × Y → ℝ≥0∞} {μ : Measure X} {ν : Measure Y} {a : ℝ≥0∞}
    (h : ∀ π, IsCoupling μ ν π → a ≤ transportCost c π) : a ≤ optimalCost c μ ν :=
  le_iInf₂ fun π hπ ↦ h π hπ

/-! ### Basic couplings -/

/-- A coupling has the total mass of its first marginal. -/
theorem IsCoupling.measure_univ {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    (hπ : IsCoupling μ ν π) : π Set.univ = μ Set.univ := by
  rw [← hπ.map_fst, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]

/-- A coupling of a probability measure is a probability measure. -/
theorem IsCoupling.isProbabilityMeasure {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    [IsProbabilityMeasure μ] (hπ : IsCoupling μ ν π) : IsProbabilityMeasure π :=
  ⟨by rw [hπ.measure_univ]; exact MeasureTheory.measure_univ⟩

/-- The **product coupling** `μ ⊗ ν` of probability measures. -/
theorem isCoupling_prod (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsCoupling μ ν (μ.prod ν) :=
  ⟨Measure.map_fst_prod.trans (by rw [measure_univ, one_smul]),
    Measure.map_snd_prod.trans (by rw [measure_univ, one_smul])⟩

/-- Two probability measures have a coupling. -/
theorem couplings_nonempty (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : (couplings μ ν).Nonempty :=
  ⟨μ.prod ν, isCoupling_prod μ ν⟩

/-- Swapping the factors of a coupling. -/
theorem IsCoupling.swap {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    (hπ : IsCoupling μ ν π) : IsCoupling ν μ (π.map Prod.swap) := by
  constructor
  · rw [Measure.map_map measurable_fst measurable_swap]
    exact hπ.map_snd
  · rw [Measure.map_map measurable_snd measurable_swap]
    exact hπ.map_fst

/-- The cost of the swapped coupling is the cost with the arguments swapped. -/
theorem transportCost_map_swap (c : Y × X → ℝ≥0∞) (hc : Measurable c) (π : Measure (X × Y)) :
    transportCost c (π.map Prod.swap) = transportCost (fun z ↦ c z.swap) π := by
  rw [transportCost, lintegral_map hc measurable_swap]
  rfl

/-- `optimalCost c ν μ = optimalCost (c ∘ swap) μ ν` for measurable `c`. -/
theorem optimalCost_swap (c : Y × X → ℝ≥0∞) (hc : Measurable c) (μ : Measure X)
    (ν : Measure Y) : optimalCost c ν μ = optimalCost (fun z ↦ c z.swap) μ ν := by
  apply le_antisymm
  · refine le_optimalCost fun π hπ ↦ ?_
    rw [← transportCost_map_swap c hc]
    exact optimalCost_le hπ.swap
  · refine le_optimalCost fun π hπ ↦ ?_
    have h := optimalCost_le (c := fun z : X × Y ↦ c z.swap) hπ.swap
    rw [transportCost_map_swap (fun z : X × Y ↦ c z.swap) (hc.comp measurable_swap)] at h
    simpa only [Prod.swap_swap] using h

/-- The **diagonal coupling** `(id, id)_# μ` of `μ` with itself. -/
theorem isCoupling_diag (μ : Measure X) :
    IsCoupling μ μ (μ.map fun x ↦ (x, x)) := by
  have hm : Measurable fun x : X ↦ (x, x) := measurable_id.prodMk measurable_id
  constructor
  · rw [Measure.map_map measurable_fst hm]; exact Measure.map_id
  · rw [Measure.map_map measurable_snd hm]; exact Measure.map_id

/-! ### The Wasserstein distance -/

section Wasserstein

variable [PseudoEMetricSpace X]

/-- The cost `d(x, y)^p` (in `ℝ≥0∞`). -/
def distCost (p : ℝ) (z : X × X) : ℝ≥0∞ := edist z.1 z.2 ^ p

/-- The cost `d(x, y)^p` is measurable. -/
theorem measurable_distCost [OpensMeasurableSpace X] [SecondCountableTopology X] (p : ℝ) :
    Measurable (distCost p : X × X → ℝ≥0∞) :=
  measurable_edist.pow_const p

/-- The **`p`-Wasserstein distance** `W_p(μ, ν) = (inf_π ∫ d^p dπ)^{1/p}`, in `ℝ≥0∞`. -/
def wasserstein (p : ℝ) (μ ν : Measure X) : ℝ≥0∞ := optimalCost (distCost p) μ ν ^ (1 / p)

/-- `W_p(μ, μ) = 0` for `p > 0`. -/
theorem wasserstein_self {p : ℝ} (hp : 0 < p) (μ : Measure X)
    [OpensMeasurableSpace X] [SecondCountableTopology X] : wasserstein p μ μ = 0 := by
  have hm : Measurable fun x : X ↦ (x, x) := measurable_id.prodMk measurable_id
  have h0 : optimalCost (distCost p) μ μ = 0 := by
    refine le_antisymm ((optimalCost_le (isCoupling_diag μ)).trans_eq ?_) bot_le
    rw [transportCost, lintegral_map (measurable_distCost p) hm]
    simp [distCost, ENNReal.zero_rpow_of_pos hp]
  rw [wasserstein, h0, ENNReal.zero_rpow_of_pos (by positivity)]

/-- `W_p` is symmetric. -/
theorem wasserstein_comm (p : ℝ) (μ ν : Measure X) [OpensMeasurableSpace X]
    [SecondCountableTopology X] : wasserstein p μ ν = wasserstein p ν μ := by
  rw [wasserstein, wasserstein, optimalCost_swap _ (measurable_distCost p)]
  congr 2
  funext z
  simp [distCost, edist_comm]

end Wasserstein

end OptimalTransport
