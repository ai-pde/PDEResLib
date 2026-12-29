import Mathlib.MeasureTheory.Measure.Prokhorov
import PDEResLib.Toolkit.MeasureTheory.Wasserstein.Basic

/-!
# Existence of optimal couplings

Let `X`, `Y` be Polish spaces with their Borel σ-algebras, `μ`, `ν` probability measures, and
`c : X × Y → ℝ≥0∞` a lower semicontinuous cost. Then the Kantorovich problem has a minimizer:

  `∃ π, IsOptimal c μ ν π`   (`OptimalTransport.exists_isOptimal`).

The proof is the direct method in the weak topology of `ProbabilityMeasure (X × Y)`:

* `isCompact_couplingSet` — the couplings of `μ` and `ν` form a compact set. They form a closed
  set, since the marginal maps are continuous (`ProbabilityMeasure.continuous_map`). They form a
  tight set, since each marginal is the single tight measure `μ` or `ν`
  (`isTightMeasureSet_singleton`, `IsTightMeasureSet.prodMk`). Prokhorov's theorem
  (`isCompact_closure_of_isTightMeasureSet`) then gives compactness.
* `lowerSemicontinuous_lintegral` — for a lower semicontinuous `c : Ω → ℝ≥0∞`, the map
  `π ↦ ∫ c dπ` is lower semicontinuous on `ProbabilityMeasure Ω`. The step functions
  `g_N(a) = ∑_{k < (N+1)²} (N+1)⁻¹ 𝟙[(k+1)/(N+1) < a]` satisfy `g_N ≤ id` and
  `a ≤ liminf_N g_N(a)` (`stepApprox_le`, `le_liminf_stepApprox`). By Fatou,
  `∫ c dπ = ⨆_N ∫ g_N ∘ c dπ`. Each `∫ g_N ∘ c dπ` is a finite positive combination of the masses
  `π{c > t}` of open sets, which are lower semicontinuous in `π` by the portmanteau theorem
  (`ProbabilityMeasure.le_liminf_measure_open_of_tendsto`).

For the Wasserstein cost `d(x, y)^p` on a Polish space this gives optimal couplings
(`exists_isOptimal_distCost`), so `W_p(μ, ν) = (∫ d^p dπ)^{1/p}` for some coupling `π`
(`exists_wasserstein_eq`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace OptimalTransport

/-! ### Step-function approximation from below -/

section Step

/-- The `k`-th step of `g_N`: `δ` if `(k+1) δ < a`, else `0`, with `δ = (N+1)⁻¹`. -/
def stepTerm (N k : ℕ) (a : ℝ≥0∞) : ℝ≥0∞ :=
  if ((k + 1 : ℕ) : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ < a then ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0

/-- Partial sums `∑_{k < j}` of the steps. -/
def stepSum (N j : ℕ) (a : ℝ≥0∞) : ℝ≥0∞ := ∑ k ∈ Finset.range j, stepTerm N k a

/-- The step approximation `g_N(a) = ∑_{k < (N+1)²} (N+1)⁻¹ 𝟙[(k+1)/(N+1) < a]`. -/
def stepApprox (N : ℕ) (a : ℝ≥0∞) : ℝ≥0∞ := stepSum N ((N + 1) ^ 2) a

/-- The step sum is at most `a` and at most `j / (N + 1)`. -/
theorem stepSum_le (N : ℕ) (a : ℝ≥0∞) (j : ℕ) :
    stepSum N j a ≤ a ∧ stepSum N j a ≤ (j : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  induction j with
  | zero => simp [stepSum]
  | succ j ih =>
    rw [stepSum, Finset.sum_range_succ, ← stepSum, stepTerm]
    split_ifs with h
    · have hle : stepSum N j a + ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤
          ((j + 1 : ℕ) : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        calc stepSum N j a + ((N + 1 : ℕ) : ℝ≥0∞)⁻¹
            ≤ (j : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ + ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
              gcongr; exact ih.2
          _ = ((j + 1 : ℕ) : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
              push_cast; ring
      exact ⟨hle.trans h.le, hle⟩
    · rw [add_zero]
      refine ⟨ih.1, ih.2.trans ?_⟩
      gcongr
      exact_mod_cast Nat.le_succ j

/-- The step approximation is at most the number itself. -/
theorem stepApprox_le (N : ℕ) (a : ℝ≥0∞) : stepApprox N a ≤ a := (stepSum_le N a _).1

/-- Below `a`, the step sum with `j` terms is `j / (N + 1)`. -/
theorem stepSum_eq (N : ℕ) (a : ℝ≥0∞) (j : ℕ)
    (h : (j : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ < a) :
    stepSum N j a = (j : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  induction j with
  | zero => simp [stepSum]
  | succ j ih =>
    have hj : (j : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ < a := by
      refine lt_of_le_of_lt ?_ h
      gcongr
      exact_mod_cast Nat.le_succ j
    rw [stepSum, Finset.sum_range_succ, ← stepSum, ih hj, stepTerm, ite_eq_left h]
    push_cast; ring

/-- The step sums increase with the number of terms. -/
theorem stepSum_mono (N : ℕ) (a : ℝ≥0∞) {i j : ℕ} (hij : i ≤ j) :
    stepSum N i a ≤ stepSum N j a := by
  unfold stepSum
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)

/-- The terms of the step approximation are measurable. -/
theorem measurable_stepTerm (N k : ℕ) : Measurable (stepTerm N k) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- The step approximation is measurable. -/
theorem measurable_stepApprox (N : ℕ) : Measurable (stepApprox N) := by
  unfold stepApprox stepSum
  exact Finset.measurable_sum _ fun k _ ↦ measurable_stepTerm N k

/-- Eventually in `N`, `r ≤ g_N(a)` whenever `r < a`. -/
theorem eventually_le_stepApprox {r a : ℝ≥0∞} (hra : r < a) :
    ∀ᶠ N in atTop, r ≤ stepApprox N a := by
  obtain ⟨r', hrr', hr'a⟩ := exists_between hra
  have hr'top : r' ≠ ⊤ := hr'a.ne_top
  have hrtop : r ≠ ⊤ := (hrr'.trans hr'a).ne_top
  set R := r.toReal with hR
  set R' := r'.toReal with hR'
  have hRR' : R < R' := (ENNReal.toReal_lt_toReal hrtop hr'top).mpr hrr'
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  refine eventually_atTop.2 ⟨max ⌈R⌉₊ ⌈(R' - R)⁻¹⌉₊, fun N hN ↦ ?_⟩
  have hN1 : R ≤ N := (Nat.le_ceil R).trans (by exact_mod_cast (le_max_left _ _).trans hN)
  have hN2 : (R' - R)⁻¹ ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hNpos : (0 : ℝ) < N + 1 := by positivity
  set j := ⌈((N : ℝ) + 1) * R⌉₊ with hj
  have hj1 : ((N : ℝ) + 1) * R ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < ((N : ℝ) + 1) * R + 1 := Nat.ceil_lt_add_one (by positivity)
  -- real-number bounds
  have hlow : R ≤ (j : ℝ) / ((N : ℝ) + 1) := by
    rw [le_div_iff₀ hNpos]; linarith
  have hδ : 1 / ((N : ℝ) + 1) ≤ R' - R := by
    rw [div_le_iff₀ hNpos]
    have hpos : 0 < R' - R := by linarith
    have := (inv_le_iff_one_le_mul₀' hpos).mp (hN2.trans (by linarith : (N : ℝ) ≤ N + 1))
    linarith
  have hhigh : (j : ℝ) / ((N : ℝ) + 1) ≤ R' := by
    rw [div_le_iff₀ hNpos]
    have : 1 ≤ (R' - R) * ((N : ℝ) + 1) := by rwa [div_le_iff₀ hNpos] at hδ
    nlinarith
  have hjM : j ≤ (N + 1) ^ 2 := by
    have : (j : ℝ) ≤ ((N + 1) ^ 2 : ℕ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  -- the ENNReal value of `j δ`
  have hjδ : (j : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((j : ℝ) / ((N : ℝ) + 1)) := by
    rw [ENNReal.ofReal_div_of_pos hNpos, ENNReal.ofReal_natCast, div_eq_mul_inv]
    congr 2
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hr_le : r ≤ (j : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [hjδ, ← ENNReal.ofReal_toReal hrtop]
    exact ENNReal.ofReal_le_ofReal hlow
  have hlt : (j : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ < a := by
    refine lt_of_le_of_lt ?_ hr'a
    rw [hjδ, ← ENNReal.ofReal_toReal hr'top]
    exact ENNReal.ofReal_le_ofReal hhigh
  calc r ≤ (j : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := hr_le
    _ = stepSum N j a := (stepSum_eq N a j hlt).symm
    _ ≤ stepApprox N a := stepSum_mono N a hjM

/-- The step approximations recover the number in the limit. -/
theorem le_liminf_stepApprox (a : ℝ≥0∞) : a ≤ liminf (fun N ↦ stepApprox N a) atTop := by
  by_contra h
  push Not at h
  obtain ⟨r, h1, h2⟩ := exists_between h
  exact absurd (le_liminf_of_le (by isBoundedDefault) (eventually_le_stepApprox h2))
    (not_le.2 h1)

end Step

/-! ### Lower semicontinuity of `π ↦ ∫ c dπ` -/

section Lsc

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]

omit [TopologicalSpace Ω] [OpensMeasurableSpace Ω] in
/-- The integral is the supremum of the integrals of the step approximations. -/
theorem lintegral_eq_iSup_stepApprox {c : Ω → ℝ≥0∞} (hc : Measurable c) (π : Measure Ω) :
    ∫⁻ x, c x ∂π = ⨆ N, ∫⁻ x, stepApprox N (c x) ∂π := by
  refine le_antisymm ?_ (iSup_le fun N ↦ lintegral_mono fun x ↦ stepApprox_le N (c x))
  calc ∫⁻ x, c x ∂π ≤ ∫⁻ x, liminf (fun N ↦ stepApprox N (c x)) atTop ∂π :=
        lintegral_mono fun x ↦ le_liminf_stepApprox (c x)
    _ ≤ liminf (fun N ↦ ∫⁻ x, stepApprox N (c x) ∂π) atTop :=
        lintegral_liminf_le fun N ↦ (measurable_stepApprox N).comp hc
    _ ≤ ⨆ N, ∫⁻ x, stepApprox N (c x) ∂π := le_trans liminf_le_limsup limsup_le_iSup

omit [TopologicalSpace Ω] [OpensMeasurableSpace Ω] in
/-- The integral of a step approximation is a finite sum of measures of superlevel sets. -/
theorem lintegral_stepApprox_eq {c : Ω → ℝ≥0∞} (hc : Measurable c) (π : Measure Ω) (N : ℕ) :
    ∫⁻ x, stepApprox N (c x) ∂π =
      ∑ k ∈ Finset.range ((N + 1) ^ 2), ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        π {x | ((k + 1 : ℕ) : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ < c x} := by
  unfold stepApprox stepSum
  rw [lintegral_finsetSum (f := fun k x ↦ stepTerm N k (c x)) _
    fun k _ ↦ (measurable_stepTerm N k).comp hc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hset : MeasurableSet {x | ((k + 1 : ℕ) : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ < c x} :=
    hc measurableSet_Ioi
  have hfun : (fun x ↦ stepTerm N k (c x)) =
      {x | ((k + 1 : ℕ) : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ < c x}.indicator
        fun _ ↦ ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    funext x
    simp only [stepTerm, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [hfun, lintegral_indicator_const hset]

variable [HasOuterApproxClosed Ω]

/-- `π ↦ π(G)` is lower semicontinuous on `ProbabilityMeasure Ω` for open `G` (portmanteau). -/
theorem lowerSemicontinuous_measure_open {G : Set Ω} (hG : IsOpen G) :
    LowerSemicontinuous fun π : ProbabilityMeasure Ω ↦ (π : Measure Ω) G :=
  lowerSemicontinuous_iff_le_liminf.2 fun _ ↦
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto (μs := id) tendsto_id hG

/-- **Lower semicontinuity of the cost**: for a lower semicontinuous `c : Ω → ℝ≥0∞`, the map
`π ↦ ∫ c dπ` is lower semicontinuous on `ProbabilityMeasure Ω`. -/
theorem lowerSemicontinuous_lintegral {c : Ω → ℝ≥0∞} (hc : LowerSemicontinuous c) :
    LowerSemicontinuous fun π : ProbabilityMeasure Ω ↦ ∫⁻ x, c x ∂(π : Measure Ω) := by
  have hcm : Measurable c := hc.measurable
  have hfun : (fun π : ProbabilityMeasure Ω ↦ ∫⁻ x, c x ∂(π : Measure Ω)) =
      fun π : ProbabilityMeasure Ω ↦
      ⨆ N, ∑ k ∈ Finset.range ((N + 1) ^ 2), ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        (π : Measure Ω) {x | ((k + 1 : ℕ) : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ < c x} := by
    funext π
    rw [lintegral_eq_iSup_stepApprox hcm]
    simp_rw [lintegral_stepApprox_eq hcm]
  rw [hfun]
  refine lowerSemicontinuous_iSup fun N ↦ lowerSemicontinuous_sum fun k _ ↦ ?_
  have hopen : IsOpen {x | ((k + 1 : ℕ) : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ < c x} :=
    lowerSemicontinuous_iff_isOpen_preimage.1 hc _
  have hδ : ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  exact (ENNReal.continuous_const_mul hδ).comp_lowerSemicontinuous
    (lowerSemicontinuous_measure_open hopen) fun a b hab ↦ mul_le_mul_right hab _

end Lsc

/-! ### Compactness of the set of couplings -/

section Couplings

variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The couplings of `μ` and `ν`, as a subset of `ProbabilityMeasure (X × Y)`. -/
def couplingSet (μ : Measure X) (ν : Measure Y) : Set (ProbabilityMeasure (X × Y)) :=
  {π | IsCoupling μ ν (π : Measure (X × Y))}

/-- The set of couplings is closed for weak convergence. -/
theorem isClosed_couplingSet (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsClosed (couplingSet μ ν) := by
  set μ' : ProbabilityMeasure X := ⟨μ, inferInstance⟩
  set ν' : ProbabilityMeasure Y := ⟨ν, inferInstance⟩
  have hset : couplingSet μ ν =
      (fun π : ProbabilityMeasure (X × Y) ↦
          π.map Prod.fst) ⁻¹' {μ'} ∩
        (fun π : ProbabilityMeasure (X × Y) ↦
          π.map Prod.snd) ⁻¹' {ν'} := by
    ext π
    simp only [couplingSet, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · simpa [μ'] using h1
      · simpa [ν'] using h2
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · have := congrArg (fun ρ : ProbabilityMeasure X ↦ (ρ : Measure X)) h1
        simpa [μ'] using this
      · have := congrArg (fun ρ : ProbabilityMeasure Y ↦ (ρ : Measure Y)) h2
        simpa [ν'] using this
  rw [hset]
  exact (isClosed_singleton.preimage (ProbabilityMeasure.continuous_map continuous_fst)).inter
    (isClosed_singleton.preimage (ProbabilityMeasure.continuous_map continuous_snd))

/-- The set of couplings is tight. -/
theorem isTightMeasureSet_couplingSet (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    IsTightMeasureSet {((π : ProbabilityMeasure (X × Y)) : Measure (X × Y)) |
      π ∈ couplingSet μ ν} := by
  refine IsTightMeasureSet.prodMk ?_ ?_
  · refine (isTightMeasureSet_singleton (μ := μ)).subset ?_
    rintro _ ⟨_, ⟨π, hπ, rfl⟩, rfl⟩
    exact hπ.map_fst
  · refine (isTightMeasureSet_singleton (μ := ν)).subset ?_
    rintro _ ⟨_, ⟨π, hπ, rfl⟩, rfl⟩
    exact hπ.map_snd

/-- **Compactness of couplings**: `Π(μ, ν)` is compact in the weak topology. -/
theorem isCompact_couplingSet (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsCompact (couplingSet μ ν) := by
  have h := isCompact_closure_of_isTightMeasureSet (isTightMeasureSet_couplingSet μ ν)
  rwa [(isClosed_couplingSet μ ν).closure_eq] at h

omit [TopologicalSpace X] [PolishSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y]
  [BorelSpace Y] in
/-- The set of couplings of two probability measures is nonempty. -/
theorem couplingSet_nonempty (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : (couplingSet μ ν).Nonempty :=
  ⟨⟨μ.prod ν, inferInstance⟩, isCoupling_prod μ ν⟩

/-! ### Existence of optimal couplings -/

/-- **Existence of optimal couplings** for a lower semicontinuous cost on Polish spaces. -/
theorem exists_isOptimal {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) (μ : Measure X)
    (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ π, IsOptimal c μ ν π := by
  obtain ⟨π₀, hπ₀, hmin⟩ := ((lowerSemicontinuous_lintegral hc).lowerSemicontinuousOn
    (couplingSet μ ν)).exists_isMinOn (couplingSet_nonempty μ ν) (isCompact_couplingSet μ ν)
  refine ⟨π₀, hπ₀, le_antisymm ?_ (optimalCost_le hπ₀)⟩
  refine le_optimalCost fun π hπ ↦ ?_
  have := hπ.isProbabilityMeasure
  exact hmin (a := ⟨π, inferInstance⟩) hπ

end Couplings

/-! ### The Wasserstein cost -/

section Wasserstein

variable {X : Type*} [PseudoEMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

omit [PolishSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The cost `d(x, y)^p` is continuous. -/
theorem continuous_distCost (p : ℝ) : Continuous (distCost p : X × X → ℝ≥0∞) :=
  ENNReal.continuous_rpow_const.comp continuous_edist

/-- Optimal couplings exist for the cost `d(x, y)^p` on a Polish space. -/
theorem exists_isOptimal_distCost (p : ℝ) (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : ∃ π, IsOptimal (distCost p) μ ν π :=
  exists_isOptimal (continuous_distCost p).lowerSemicontinuous μ ν

/-- `W_p(μ, ν) = (∫ d^p dπ)^{1/p}` for some coupling `π`. -/
theorem exists_wasserstein_eq (p : ℝ) (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ∃ π, IsCoupling μ ν π ∧ wasserstein p μ ν = transportCost (distCost p) π ^ (1 / p) := by
  obtain ⟨π, hπ⟩ := exists_isOptimal_distCost p μ ν
  exact ⟨π, hπ.isCoupling, by rw [wasserstein, hπ.cost_eq]⟩

end Wasserstein

end OptimalTransport
