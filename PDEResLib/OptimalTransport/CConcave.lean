import PDEResLib.OptimalTransport.CyclicalMonotone
import PDEResLib.OptimalTransport.Existence

/-!
# `c`-concave potentials and Kantorovich duality for bounded costs

For a cost `c : X × Y → ℝ` and a `c`-cyclically monotone set `Γ` with a base point `q₀ ∈ Γ`, the
**Rüschendorf potential** is

  `φ(x) = inf over chains q₀ = (x₀, y₀), (x₁, y₁), …, (x_N, y_N) in Γ of`
  `  Σ_{i<N} [c(x_{i+1}, y_i) − c(x_i, y_i)] + c(x, y_N) − c(x_N, y_N)`

(`cPotential`, built from the chain values `cChainVal`, mirroring Rockafellar's construction in
`PDEResLib.OptimalTransport.Rockafellar`), and its **`c`-transform** is
`φ^c(y) = inf_x (c(x, y) − φ(x))` (`cTransform`). For a cost with `0 ≤ c ≤ M`:

* `cPotential_le_add` — `φ(x) ≤ φ(x') + c(x, y') − c(x', y')` for `(x', y') ∈ Γ` (append a point
  to a chain);
* `cPotential_base` — `φ(x₀) = 0` (cyclic monotonicity closes the chain at `x₀`);
* `add_cTransform_le` and `add_cTransform_eq` — `φ(x) + φ^c(y) ≤ c(x, y)` everywhere, with
  equality on `Γ`; both functions are bounded by `M` and upper semicontinuous.

**Kantorovich duality for bounded continuous costs** (`exists_dual_pair_of_bounded`): on Polish
spaces, for probability measures `μ, ν` and a continuous cost `c : X × Y → ℝ≥0` bounded by `M`,
there is a bounded measurable pair `(φ, ψ = φ^c)` with `φ(x) + ψ(y) ≤ c(x, y)` everywhere and
`∫ φ dμ + ∫ ψ dν = optimalCost c μ ν`. The proof takes an optimal coupling `π`
(`exists_isOptimal`), whose support is `c`-cyclically monotone (`isCCyclicallyMonotone_support`);
the potentials built on `Γ = supp π` satisfy `φ ⊕ ψ = c` on `Γ`, hence `π`-a.e.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace OptimalTransport

/-! ### Chains and the Rüschendorf potential -/

section Chains

variable {X Y : Type*}

/-- The value at `x` of the chain `z₀, …, z_N` (`zᵢ = (xᵢ, yᵢ)`):
`Σ_{i<N} [c(x_{i+1}, y_i) − c(x_i, y_i)] + c(x, y_N) − c(x_N, y_N)`. -/
def cChainVal (c : X × Y → ℝ) {N : ℕ} (z : Fin (N + 1) → X × Y) (x : X) : ℝ :=
  ∑ i : Fin N, (c ((z i.succ).1, (z i.castSucc).2) - c (z i.castSucc)) +
    (c (x, (z (Fin.last N)).2) - c (z (Fin.last N)))

/-- Appending a point `q` to a chain. -/
theorem cChainVal_snoc (c : X × Y → ℝ) {N : ℕ} (z : Fin (N + 1) → X × Y) (q : X × Y) (x : X) :
    cChainVal c (Fin.snoc z q : Fin (N + 2) → X × Y) x =
      cChainVal c z q.1 + (c (x, q.2) - c q) := by
  simp only [cChainVal, Fin.sum_univ_castSucc (n := N), Fin.snoc_castSucc, Fin.succ_castSucc,
    Fin.succ_last, Fin.snoc_last]

/-- Closing a chain at its starting point gives the cyclic sum. -/
theorem cChainVal_cycle (c : X × Y → ℝ) {N : ℕ} (z : Fin (N + 1) → X × Y) :
    cChainVal c z (z 0).1 = ∑ i, (c ((z (i + 1)).1, (z i).2) - c (z i)) := by
  rw [Fin.sum_univ_castSucc, cChainVal, Fin.last_add_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.coeSucc_eq_succ]

/-- Only the last term of a chain value depends on `x`. -/
theorem cChainVal_sub (c : X × Y → ℝ) {N : ℕ} (z : Fin (N + 1) → X × Y) (x x' : X) :
    cChainVal c z x - cChainVal c z x' =
      c (x, (z (Fin.last N)).2) - c (x', (z (Fin.last N)).2) := by
  simp only [cChainVal]
  ring

/-- A chain in `Γ` closed at a base point of the cycle has nonnegative value. -/
theorem cChainVal_start_nonneg {c : X × Y → ℝ} {Γ : Set (X × Y)} (hΓ : IsCCyclicallyMonotone c Γ)
    {N : ℕ} {z : Fin (N + 1) → X × Y} (hz : ∀ i, z i ∈ Γ) : 0 ≤ cChainVal c z (z 0).1 := by
  rw [cChainVal_cycle, Finset.sum_sub_distrib, sub_nonneg]
  exact hΓ N z hz

/-- The chains in `Γ` starting at `q₀`. -/
def CChain (Γ : Set (X × Y)) (q₀ : X × Y) : Type _ :=
  Σ N : ℕ, {z : Fin (N + 1) → X × Y // (∀ i, z i ∈ Γ) ∧ z 0 = q₀}

/-- The one-point chain `q₀`. -/
def CChain.single {Γ : Set (X × Y)} {q₀ : X × Y} (hq₀ : q₀ ∈ Γ) : CChain Γ q₀ :=
  ⟨0, fun _ ↦ q₀, fun _ ↦ hq₀, rfl⟩

/-- Appending a point of `Γ` to a chain. -/
def CChain.snoc {Γ : Set (X × Y)} {q₀ : X × Y} (s : CChain Γ q₀) {q : X × Y} (hq : q ∈ Γ) :
    CChain Γ q₀ :=
  ⟨s.1 + 1, Fin.snoc s.2.val q, fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]; exact hq
      · rw [Fin.snoc_castSucc]; exact s.2.property.1 j,
    by simpa [Fin.snoc] using s.2.property.2⟩

/-- The **Rüschendorf potential**: the infimum of the chain values over chains in `Γ` from `q₀`. -/
def cPotential (c : X × Y → ℝ) (Γ : Set (X × Y)) (q₀ : X × Y) (x : X) : ℝ :=
  ⨅ s : CChain Γ q₀, cChainVal c s.2.val x

/-- The **`c`-transform** `φ^c(y) = inf_x (c(x, y) − φ(x))`. -/
def cTransform (c : X × Y → ℝ) (φ : X → ℝ) (y : Y) : ℝ := ⨅ x, (c (x, y) - φ x)

variable {c : X × Y → ℝ} {Γ : Set (X × Y)} {q₀ : X × Y} {M : ℝ}

/-- The value of a chain is bounded below by `-M` when `0 ≤ c ≤ M`. -/
theorem neg_le_cChainVal (hΓ : IsCCyclicallyMonotone c Γ) (hc0 : ∀ z, 0 ≤ c z)
    (hcM : ∀ z, c z ≤ M) (s : CChain Γ q₀) (x : X) : -M ≤ cChainVal c s.2.val x := by
  have h0 := cChainVal_start_nonneg hΓ s.2.property.1
  have hsub := cChainVal_sub c s.2.val x (s.2.val 0).1
  have h1 := hc0 (x, (s.2.val (Fin.last s.1)).2)
  have h2 := hcM ((s.2.val 0).1, (s.2.val (Fin.last s.1)).2)
  linarith

/-- The chain values at a point are bounded below. -/
theorem bddBelow_cChainVal (hΓ : IsCCyclicallyMonotone c Γ) (hc0 : ∀ z, 0 ≤ c z)
    (hcM : ∀ z, c z ≤ M) (x : X) : BddBelow (range fun s : CChain Γ q₀ ↦ cChainVal c s.2.val x) :=
  ⟨-M, by rintro _ ⟨s, rfl⟩; exact neg_le_cChainVal hΓ hc0 hcM s x⟩

/-- The potential is at most the value of the chain with one point. -/
theorem cPotential_le_single (hΓ : IsCCyclicallyMonotone c Γ) (hc0 : ∀ z, 0 ≤ c z)
    (hcM : ∀ z, c z ≤ M) (hq₀ : q₀ ∈ Γ) (x : X) :
    cPotential c Γ q₀ x ≤ c (x, q₀.2) - c q₀ := by
  refine (ciInf_le (bddBelow_cChainVal hΓ hc0 hcM x) (CChain.single hq₀)).trans_eq ?_
  simp [cChainVal, CChain.single]

/-- The potential is bounded below by `-M`. -/
theorem neg_le_cPotential (hΓ : IsCCyclicallyMonotone c Γ) (hc0 : ∀ z, 0 ≤ c z)
    (hcM : ∀ z, c z ≤ M) (hq₀ : q₀ ∈ Γ) (x : X) : -M ≤ cPotential c Γ q₀ x :=
  haveI : Nonempty (CChain Γ q₀) := ⟨CChain.single hq₀⟩
  le_ciInf fun s ↦ neg_le_cChainVal hΓ hc0 hcM s x

/-- The potential is bounded above by `M`. -/
theorem cPotential_le (hΓ : IsCCyclicallyMonotone c Γ) (hc0 : ∀ z, 0 ≤ c z)
    (hcM : ∀ z, c z ≤ M) (hq₀ : q₀ ∈ Γ) (x : X) : cPotential c Γ q₀ x ≤ M := by
  have h := cPotential_le_single hΓ hc0 hcM hq₀ x
  have h1 := hcM (x, q₀.2)
  have h2 := hc0 q₀
  linarith

/-- **Key inequality**: `φ(x) ≤ φ(x') + c(x, y') − c(x', y')` for `(x', y') ∈ Γ`. -/
theorem cPotential_le_add (hΓ : IsCCyclicallyMonotone c Γ) (hc0 : ∀ z, 0 ≤ c z)
    (hcM : ∀ z, c z ≤ M) (hq₀ : q₀ ∈ Γ) {q : X × Y} (hq : q ∈ Γ) (x : X) :
    cPotential c Γ q₀ x ≤ cPotential c Γ q₀ q.1 + (c (x, q.2) - c q) := by
  have : Nonempty (CChain Γ q₀) := ⟨CChain.single hq₀⟩
  have h : ∀ s : CChain Γ q₀, cPotential c Γ q₀ x - (c (x, q.2) - c q) ≤
      cChainVal c s.2.val q.1 := by
    intro s
    have h1 := ciInf_le (bddBelow_cChainVal hΓ hc0 hcM x) (s.snoc hq)
    have h2 : cChainVal c (s.snoc hq).2.val x = cChainVal c s.2.val q.1 + (c (x, q.2) - c q) :=
      cChainVal_snoc c s.2.val q x
    rw [h2] at h1
    change cPotential c Γ q₀ x ≤ _ at h1
    linarith
  have := le_ciInf h
  change cPotential c Γ q₀ x - (c (x, q.2) - c q) ≤ cPotential c Γ q₀ q.1 at this
  linarith

/-- `φ(x₀) = 0`. -/
theorem cPotential_base (hΓ : IsCCyclicallyMonotone c Γ) (hc0 : ∀ z, 0 ≤ c z)
    (hcM : ∀ z, c z ≤ M) (hq₀ : q₀ ∈ Γ) : cPotential c Γ q₀ q₀.1 = 0 := by
  have : Nonempty (CChain Γ q₀) := ⟨CChain.single hq₀⟩
  refine le_antisymm ((cPotential_le_single hΓ hc0 hcM hq₀ q₀.1).trans_eq (sub_self _)) ?_
  refine le_ciInf fun s ↦ ?_
  have h := cChainVal_start_nonneg hΓ s.2.property.1
  rwa [s.2.property.2] at h

/-- The values in the definition of the `c`-transform are bounded below. -/
theorem bddBelow_cTransform (hΓ : IsCCyclicallyMonotone c Γ) (hc0 : ∀ z, 0 ≤ c z)
    (hcM : ∀ z, c z ≤ M) (y : Y) :
    BddBelow (range fun x ↦ c (x, y) - cPotential c Γ q₀ x) := by
  by_cases hq₀ : q₀ ∈ Γ
  · refine ⟨-M, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h1 := hc0 (x, y)
    have h2 := cPotential_le hΓ hc0 hcM hq₀ x
    change -M ≤ c (x, y) - cPotential c Γ q₀ x
    linarith
  · have hE : IsEmpty (CChain Γ q₀) := ⟨fun s ↦ hq₀ (s.2.property.2 ▸ s.2.property.1 0)⟩
    refine ⟨-M, ?_⟩
    rintro _ ⟨x, rfl⟩
    have : cPotential c Γ q₀ x = 0 := Real.iInf_of_isEmpty _
    have h1 := hc0 (x, y)
    have h2 : 0 ≤ M := (hc0 (x, y)).trans (hcM (x, y))
    change -M ≤ c (x, y) - cPotential c Γ q₀ x
    rw [this]; linarith

/-- `φ(x) + φ^c(y) ≤ c(x, y)` everywhere. -/
theorem add_cTransform_le (hΓ : IsCCyclicallyMonotone c Γ) (hc0 : ∀ z, 0 ≤ c z)
    (hcM : ∀ z, c z ≤ M) (x : X) (y : Y) :
    cPotential c Γ q₀ x + cTransform c (cPotential c Γ q₀) y ≤ c (x, y) := by
  have h := ciInf_le (bddBelow_cTransform hΓ hc0 hcM (q₀ := q₀) y) x
  change cTransform c (cPotential c Γ q₀) y ≤ c (x, y) - cPotential c Γ q₀ x at h
  linarith

/-- Equality on `Γ`. -/
theorem add_cTransform_eq (hΓ : IsCCyclicallyMonotone c Γ) (hc0 : ∀ z, 0 ≤ c z)
    (hcM : ∀ z, c z ≤ M) (hq₀ : q₀ ∈ Γ) {q : X × Y} (hq : q ∈ Γ) :
    cPotential c Γ q₀ q.1 + cTransform c (cPotential c Γ q₀) q.2 = c q := by
  have : Nonempty X := ⟨q.1⟩
  refine le_antisymm (add_cTransform_le hΓ hc0 hcM q.1 q.2) ?_
  have h : c q - cPotential c Γ q₀ q.1 ≤ cTransform c (cPotential c Γ q₀) q.2 :=
    le_ciInf fun x ↦ by
      have := cPotential_le_add hΓ hc0 hcM hq₀ hq x
      linarith
  linarith

/-- The `c`-transform of the potential takes values in `[-M, M]`. -/
theorem cTransform_bounds (hΓ : IsCCyclicallyMonotone c Γ) (hc0 : ∀ z, 0 ≤ c z)
    (hcM : ∀ z, c z ≤ M) (hq₀ : q₀ ∈ Γ) (y : Y) :
    -M ≤ cTransform c (cPotential c Γ q₀) y ∧ cTransform c (cPotential c Γ q₀) y ≤ M := by
  have : Nonempty X := ⟨q₀.1⟩
  constructor
  · refine le_ciInf fun x ↦ ?_
    have h1 := hc0 (x, y)
    have h2 := cPotential_le hΓ hc0 hcM hq₀ x
    linarith
  · have h := ciInf_le (bddBelow_cTransform hΓ hc0 hcM (q₀ := q₀) y) q₀.1
    change cTransform c (cPotential c Γ q₀) y ≤ c (q₀.1, y) - cPotential c Γ q₀ q₀.1 at h
    rw [cPotential_base hΓ hc0 hcM hq₀, sub_zero] at h
    exact h.trans (hcM _)

section Topology

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The potential of a continuous cost is upper semicontinuous. -/
theorem upperSemicontinuous_cPotential (hc : Continuous c) (hΓ : IsCCyclicallyMonotone c Γ)
    (hc0 : ∀ z, 0 ≤ c z) (hcM : ∀ z, c z ≤ M) :
    UpperSemicontinuous (cPotential c Γ q₀) := by
  refine upperSemicontinuous_ciInf (bddBelow_cChainVal hΓ hc0 hcM) fun s ↦ ?_
  refine Continuous.upperSemicontinuous ?_
  unfold cChainVal
  fun_prop

/-- The `c`-transform of the potential of a continuous cost is upper semicontinuous. -/
theorem upperSemicontinuous_cTransform (hc : Continuous c) (hΓ : IsCCyclicallyMonotone c Γ)
    (hc0 : ∀ z, 0 ≤ c z) (hcM : ∀ z, c z ≤ M) :
    UpperSemicontinuous (cTransform c (cPotential c Γ q₀)) := by
  refine upperSemicontinuous_ciInf (bddBelow_cTransform hΓ hc0 hcM) fun x ↦ ?_
  refine Continuous.upperSemicontinuous ?_
  fun_prop

end Topology

end Chains

/-! ### Duality for bounded continuous costs -/

section Bounded

variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Kantorovich duality for a bounded continuous cost**, with a maximizing `c`-concave pair:
`∫ φ dμ + ∫ φ^c dν = inf_π ∫ c dπ`, with `φ(x) + φ^c(y) ≤ c(x, y)` everywhere. -/
theorem exists_dual_pair_of_bounded {c : X × Y → ℝ≥0} (hc : Continuous c) {M : ℝ≥0}
    (hM : ∀ z, c z ≤ M) (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ∃ (φ : X → ℝ) (ψ : Y → ℝ), Measurable φ ∧ Measurable ψ ∧ Integrable φ μ ∧
      Integrable ψ ν ∧ (∀ x, |φ x| ≤ M) ∧ (∀ y, |ψ y| ≤ M) ∧
      (∀ y, ψ y = ⨅ x, ((c (x, y) : ℝ) - φ x)) ∧
      (∀ x y, φ x + ψ y ≤ c (x, y)) ∧
      ENNReal.ofReal (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν) =
        optimalCost (fun w ↦ (c w : ℝ≥0∞)) μ ν := by
  set cr : X × Y → ℝ := fun z ↦ (c z : ℝ) with hcr
  have hcrc : Continuous cr := NNReal.continuous_coe.comp hc
  have hc0 : ∀ z, 0 ≤ cr z := fun z ↦ (c z).val_nonneg
  have hcM : ∀ z, cr z ≤ (M : ℝ) := fun z ↦ NNReal.coe_le_coe.mpr (hM z)
  -- an optimal coupling
  obtain ⟨π, hπ⟩ := exists_isOptimal (c := fun w ↦ (c w : ℝ≥0∞))
    (ENNReal.continuous_coe.comp hc).lowerSemicontinuous μ ν
  have : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
  have hfin : transportCost (fun w ↦ (c w : ℝ≥0∞)) π ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, (M : ℝ≥0∞) ∂π) ?_ ?_
    · rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.coe_ne_top
    · exact lintegral_mono fun z ↦ ENNReal.coe_le_coe.mpr (hM z)
  have hΓ : IsCCyclicallyMonotone cr π.support := isCCyclicallyMonotone_support hc hπ hfin
  obtain ⟨q₀, hq₀⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero π)
  set φ := cPotential cr π.support q₀ with hφ
  set ψ := cTransform cr φ with hψ
  have hφm : Measurable φ := (upperSemicontinuous_cPotential hcrc hΓ hc0 hcM).measurable
  have hψm : Measurable ψ := (upperSemicontinuous_cTransform hcrc hΓ hc0 hcM).measurable
  have hφb : ∀ x, ‖φ x‖ ≤ M := fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨neg_le_cPotential hΓ hc0 hcM hq₀ x, cPotential_le hΓ hc0 hcM hq₀ x⟩
  have hψb : ∀ y, ‖ψ y‖ ≤ M := fun y ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact cTransform_bounds hΓ hc0 hcM hq₀ y
  have hφi : Integrable φ μ :=
    Integrable.of_bound hφm.aestronglyMeasurable M (ae_of_all _ hφb)
  have hψi : Integrable ψ ν :=
    Integrable.of_bound hψm.aestronglyMeasurable M (ae_of_all _ hψb)
  refine ⟨φ, ψ, hφm, hψm, hφi, hψi, fun x ↦ by simpa [Real.norm_eq_abs] using hφb x,
    fun y ↦ by simpa [Real.norm_eq_abs] using hψb y, fun y ↦ rfl,
    fun x y ↦ add_cTransform_le hΓ hc0 hcM x y, ?_⟩
  -- the value of the pair
  have hcri : Integrable cr π :=
    Integrable.of_bound hcrc.aestronglyMeasurable M
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hc0 z)]; exact hcM z)
  have hφi' := hπ.isCoupling.map_fst ▸ hφi
  have hψi' := hπ.isCoupling.map_snd ▸ hψi
  have hφπ : Integrable (fun z : X × Y ↦ φ z.1) π := hφi'.comp_measurable measurable_fst
  have hψπ : Integrable (fun z : X × Y ↦ ψ z.2) π := hψi'.comp_measurable measurable_snd
  have hsum : ∫ x, φ x ∂μ + ∫ y, ψ y ∂ν = ∫ z, cr z ∂π := by
    rw [← hπ.isCoupling.map_fst, ← hπ.isCoupling.map_snd,
      integral_map measurable_fst.aemeasurable hφm.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hψm.aestronglyMeasurable,
      ← integral_add hφπ hψπ]
    refine integral_congr_ae ?_
    filter_upwards [Measure.support_mem_ae (μ := π)] with z hz
    exact add_cTransform_eq hΓ hc0 hcM hq₀ hz
  rw [hsum, ofReal_integral_eq_lintegral_ofReal hcri (ae_of_all _ hc0), ← hπ.cost_eq,
    transportCost]
  refine lintegral_congr fun z ↦ ?_
  exact ENNReal.ofReal_coe_nnreal

end Bounded

end OptimalTransport
