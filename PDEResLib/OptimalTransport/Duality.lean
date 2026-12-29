import PDEResLib.OptimalTransport.CConcave

/-!
# Strong Kantorovich duality

For measures `μ` on `X`, `ν` on `Y` and a cost `c : X × Y → ℝ≥0∞`, the **dual value** is

  `dualValue c μ ν = sup { ∫ φ dμ + ∫ ψ dν : φ ∈ L¹(μ), ψ ∈ L¹(ν), φ(x) + ψ(y) ≤ c(x, y) }`

(`dualValue`, in `ℝ≥0∞`; the constraint is `ofReal (φ x + ψ y) ≤ c (x, y)` for all `x, y`). Weak
duality `dualValue ≤ optimalCost` (`dualValue_le_optimalCost`) is
`ofReal_integral_add_le_optimalCost`.

**Strong duality** (`optimalCost_eq_dualValue`): on Polish spaces, for probability measures and
every continuous cost `c : X × Y → ℝ≥0` (no integrability assumption; both sides may be `∞`),

  `inf_π ∫ c dπ = sup_{φ ⊕ ψ ≤ c} ∫ φ dμ + ∫ ψ dν`.

* For a **bounded** continuous cost the supremum is attained by a `c`-concave pair
  (`exists_dual_pair_of_bounded`, `PDEResLib.OptimalTransport.CConcave`).
* For a general continuous cost, the truncations `c_k = min(c, k)` satisfy
  `optimalCost c = sup_k optimalCost c_k` (`optimalCost_eq_iSup_trunc`). The optimal couplings
  `π_k` of the truncations have a cluster point `π` in the compact set of couplings
  (`isCompact_couplingSet`); lower semicontinuity of `π ↦ ∫ c_j dπ`
  (`lowerSemicontinuous_lintegral`) gives `∫ c_j dπ ≤ sup_k optimalCost c_k` for every `j`, and
  monotone convergence in `j` gives `∫ c dπ ≤ sup_k optimalCost c_k`. Dual pairs of `c_k` are
  admissible for `c`.

**Kantorovich–Rubinstein** (`wasserstein_one_eq_iSup`): on a Polish metric space,

  `W₁(μ, ν) = sup { ∫ f dμ − ∫ f dν : f 1-Lipschitz, integrable for μ and ν }`

for all probability measures (both sides may be `∞`). For the bounded metric `min(d, k)`, the
`c`-transform `ψ = φ^c` of a maximizing potential is `1`-Lipschitz and `φ ≤ −ψ`, so `f = −ψ`
does at least as well as the pair `(φ, ψ)`.

Not proved here: attainment of the dual supremum for unbounded costs (e.g. under an integrable
bound `c(x, y) ≤ a(x) + b(y)`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace OptimalTransport

/-! ### The dual value -/

section Dual

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The **dual (Kantorovich) value** `sup {∫ φ dμ + ∫ ψ dν : φ ⊕ ψ ≤ c}` over integrable pairs. -/
def dualValue (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  ⨆ (φ : X → ℝ) (ψ : Y → ℝ) (_ : Integrable φ μ) (_ : Integrable ψ ν)
    (_ : ∀ x y, ENNReal.ofReal (φ x + ψ y) ≤ c (x, y)),
      ENNReal.ofReal (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν)

/-- An admissible pair of potentials gives a lower bound for the dual value. -/
theorem le_dualValue {c : X × Y → ℝ≥0∞} {μ : Measure X} {ν : Measure Y} {φ : X → ℝ}
    {ψ : Y → ℝ} (hφ : Integrable φ μ) (hψ : Integrable ψ ν)
    (h : ∀ x y, ENNReal.ofReal (φ x + ψ y) ≤ c (x, y)) :
    ENNReal.ofReal (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν) ≤ dualValue c μ ν :=
  le_iSup_of_le φ <| le_iSup_of_le ψ <| le_iSup_of_le hφ <| le_iSup_of_le hψ <|
    le_iSup_of_le h le_rfl

/-- **Weak duality**. -/
theorem dualValue_le_optimalCost (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    dualValue c μ ν ≤ optimalCost c μ ν :=
  iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hφ ↦ iSup_le fun hψ ↦ iSup_le fun h ↦
    ofReal_integral_add_le_optimalCost hφ hψ h

/-- The dual value is monotone in the cost. -/
theorem dualValue_mono {c c' : X × Y → ℝ≥0∞} (hcc : ∀ z, c z ≤ c' z) (μ : Measure X)
    (ν : Measure Y) : dualValue c μ ν ≤ dualValue c' μ ν :=
  iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hφ ↦ iSup_le fun hψ ↦ iSup_le fun h ↦
    le_dualValue hφ hψ fun x y ↦ (h x y).trans (hcc (x, y))

end Dual

/-! ### Strong duality -/

section Strong

variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Strong duality for a bounded continuous cost.** -/
theorem optimalCost_eq_dualValue_of_bounded {c : X × Y → ℝ≥0} (hc : Continuous c) {M : ℝ≥0}
    (hM : ∀ z, c z ≤ M) (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    optimalCost (fun w ↦ (c w : ℝ≥0∞)) μ ν = dualValue (fun w ↦ (c w : ℝ≥0∞)) μ ν := by
  refine le_antisymm ?_ (dualValue_le_optimalCost _ μ ν)
  obtain ⟨φ, ψ, -, -, hφ, hψ, -, -, -, hle, heq⟩ := exists_dual_pair_of_bounded hc hM μ ν
  rw [← heq]
  refine le_dualValue hφ hψ fun x y ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hle x y)

end Strong

section Trunc

variable {X Y : Type*}

/-- The truncated cost `min(c, k)`. -/
def truncCost (c : X × Y → ℝ≥0) (k : ℕ) (z : X × Y) : ℝ≥0 := min (c z) k

/-- The truncated cost of a continuous cost is continuous. -/
theorem continuous_truncCost [TopologicalSpace X] [TopologicalSpace Y] {c : X × Y → ℝ≥0}
    (hc : Continuous c) (k : ℕ) :
    Continuous (truncCost c k) :=
  hc.min continuous_const

/-- The truncated cost at level `k` is at most `k`. -/
theorem truncCost_le (c : X × Y → ℝ≥0) (k : ℕ) (z : X × Y) : truncCost c k z ≤ k :=
  min_le_right _ _

/-- The truncated costs increase with the level. -/
theorem truncCost_mono (c : X × Y → ℝ≥0) {j k : ℕ} (hjk : j ≤ k) (z : X × Y) :
    truncCost c j z ≤ truncCost c k z :=
  min_le_min_left _ (by exact_mod_cast hjk)

/-- The supremum of the truncated costs is the cost. -/
theorem iSup_truncCost (c : X × Y → ℝ≥0) (z : X × Y) :
    ⨆ k : ℕ, (truncCost c k z : ℝ≥0∞) = c z := by
  refine le_antisymm (iSup_le fun k ↦ ENNReal.coe_le_coe.mpr (min_le_left _ _)) ?_
  refine le_iSup_of_le ⌈(c z : ℝ≥0)⌉₊ (ENNReal.coe_le_coe.mpr ?_)
  exact le_min le_rfl (Nat.le_ceil _)

end Trunc

section Strong

variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Truncation**: `inf_π ∫ c dπ = sup_k inf_π ∫ min(c, k) dπ` for a continuous cost. -/
theorem optimalCost_eq_iSup_trunc {c : X × Y → ℝ≥0} (hc : Continuous c) (μ : Measure X)
    (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    optimalCost (fun w ↦ (c w : ℝ≥0∞)) μ ν =
      ⨆ k : ℕ, optimalCost (fun w ↦ (truncCost c k w : ℝ≥0∞)) μ ν := by
  set L := ⨆ k : ℕ, optimalCost (fun w ↦ (truncCost c k w : ℝ≥0∞)) μ ν with hL
  refine le_antisymm ?_ (iSup_le fun k ↦ iInf₂_mono fun π _ ↦
    lintegral_mono fun z ↦ ENNReal.coe_le_coe.mpr (min_le_left _ _))
  -- optimal couplings of the truncations
  have hlsc : ∀ k : ℕ, LowerSemicontinuous fun w ↦ (truncCost c k w : ℝ≥0∞) := fun k ↦
    (ENNReal.continuous_coe.comp (continuous_truncCost hc k)).lowerSemicontinuous
  choose π hπ using fun k : ℕ ↦ exists_isOptimal (hlsc k) μ ν
  set u : ℕ → ProbabilityMeasure (X × Y) := fun k ↦
    ⟨π k, (hπ k).isCoupling.isProbabilityMeasure⟩ with hu
  have humem : ∀ k, u k ∈ couplingSet μ ν := fun k ↦ (hπ k).isCoupling
  obtain ⟨P, hP, hclus⟩ := (isCompact_couplingSet μ ν).exists_clusterPt
    (f := map u atTop) (tendsto_principal.mpr (Eventually.of_forall humem))
  -- `∫ c_j dP ≤ L` for every `j`
  have hj : ∀ j : ℕ, ∫⁻ z, (truncCost c j z : ℝ≥0∞) ∂(P : Measure (X × Y)) ≤ L := by
    intro j
    refine le_of_forall_lt fun r hr ↦ ?_
    have hev : ∀ᶠ Q : ProbabilityMeasure (X × Y) in 𝓝 P,
        r < ∫⁻ z, (truncCost c j z : ℝ≥0∞) ∂(Q : Measure (X × Y)) :=
      lowerSemicontinuous_lintegral (hlsc j) P r hr
    have hfreq := (frequently_map.mp (hclus.frequently hev)).and_eventually
      (eventually_ge_atTop j)
    obtain ⟨k, hrk, hjk⟩ := hfreq.exists
    calc r < ∫⁻ z, (truncCost c j z : ℝ≥0∞) ∂(π k) := hrk
      _ ≤ ∫⁻ z, (truncCost c k z : ℝ≥0∞) ∂(π k) :=
          lintegral_mono fun z ↦ ENNReal.coe_le_coe.mpr (truncCost_mono c hjk z)
      _ = optimalCost (fun w ↦ (truncCost c k w : ℝ≥0∞)) μ ν := (hπ k).cost_eq
      _ ≤ L := le_iSup_of_le k le_rfl
  -- monotone convergence
  have hmeas : ∀ j : ℕ, Measurable fun z ↦ (truncCost c j z : ℝ≥0∞) := fun j ↦
    (ENNReal.continuous_coe.comp (continuous_truncCost hc j)).measurable
  have hmono : Monotone fun (j : ℕ) (z : X × Y) ↦ (truncCost c j z : ℝ≥0∞) :=
    fun i j hij z ↦ ENNReal.coe_le_coe.mpr (truncCost_mono c hij z)
  calc optimalCost (fun w ↦ (c w : ℝ≥0∞)) μ ν
      ≤ transportCost (fun w ↦ (c w : ℝ≥0∞)) (P : Measure (X × Y)) := optimalCost_le hP
    _ = ⨆ j : ℕ, ∫⁻ z, (truncCost c j z : ℝ≥0∞) ∂(P : Measure (X × Y)) := by
        rw [transportCost, ← lintegral_iSup hmeas hmono]
        refine lintegral_congr fun z ↦ ?_
        exact (iSup_truncCost c z).symm
    _ ≤ L := iSup_le hj

/-- **Strong Kantorovich duality** for a continuous cost `c : X × Y → ℝ≥0` on Polish spaces:
`inf_π ∫ c dπ = sup_{φ ⊕ ψ ≤ c} ∫ φ dμ + ∫ ψ dν`. -/
theorem optimalCost_eq_dualValue {c : X × Y → ℝ≥0} (hc : Continuous c) (μ : Measure X)
    (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    optimalCost (fun w ↦ (c w : ℝ≥0∞)) μ ν = dualValue (fun w ↦ (c w : ℝ≥0∞)) μ ν := by
  refine le_antisymm ?_ (dualValue_le_optimalCost _ μ ν)
  rw [optimalCost_eq_iSup_trunc hc]
  refine iSup_le fun k ↦ ?_
  rw [optimalCost_eq_dualValue_of_bounded (continuous_truncCost hc k) (truncCost_le c k)]
  exact dualValue_mono (fun z ↦ ENNReal.coe_le_coe.mpr (min_le_left _ _)) μ ν

end Strong

/-! ### Kantorovich–Rubinstein -/

section KR

variable {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The distance as a cost. -/
def nndistCost (z : X × X) : ℝ≥0 := nnDist z.1 z.2

omit [PolishSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The distance cost with exponent `1` is the distance. -/
theorem distCost_one_eq : (distCost 1 : X × X → ℝ≥0∞) = fun z ↦ (nndistCost z : ℝ≥0∞) := by
  funext z
  rw [distCost, ENNReal.rpow_one, eDist_nnDist]
  rfl

/-- **Kantorovich–Rubinstein duality**: `W₁(μ, ν) = sup {∫ f dμ − ∫ f dν : f 1-Lipschitz}`. -/
theorem wasserstein_one_eq_iSup (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    wasserstein 1 μ ν = ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f) (_ : Integrable f μ)
      (_ : Integrable f ν), ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) := by
  have hW : wasserstein 1 μ ν = optimalCost (fun w ↦ (nndistCost w : ℝ≥0∞)) μ ν := by
    rw [wasserstein, div_one, ENNReal.rpow_one, distCost_one_eq]
  have hcont : Continuous (nndistCost : X × X → ℝ≥0) := continuous_nnDist
  rw [hW]
  apply le_antisymm
  · -- `≤`: dual pairs of the truncated distances yield `1`-Lipschitz functions
    rw [optimalCost_eq_iSup_trunc hcont]
    refine iSup_le fun k ↦ ?_
    obtain ⟨φ, ψ, -, hψm, hφ, hψ, hφb, hψb, hψeq, hle, heq⟩ :=
      exists_dual_pair_of_bounded (continuous_truncCost hcont k) (truncCost_le _ k) μ ν
    rw [← heq]
    -- `ψ` is `1`-Lipschitz
    have hd : ∀ x y y' : X, (truncCost nndistCost k (x, y) : ℝ) ≤
        (truncCost nndistCost k (x, y') : ℝ) + dist y y' := by
      intro x y y'
      simp only [truncCost, nndistCost, NNReal.coe_min, coe_nnDist, NNReal.coe_natCast]
      have := dist_triangle x y' y
      rw [dist_comm y' y] at this
      change min (dist x y) (k : ℝ) ≤ min (dist x y') (k : ℝ) + dist y y'
      rcases le_total (dist x y') k with h | h
      · rw [min_eq_left h]; exact (min_le_left _ _).trans this
      · rw [min_eq_right h]; linarith [min_le_right (dist x y) (k : ℝ), dist_nonneg (x := y)
          (y := y')]
    have hbdd : ∀ y, BddBelow (range fun x ↦ (truncCost nndistCost k (x, y) : ℝ) - φ x) :=
      fun y ↦ ⟨ψ y, by rintro _ ⟨x, rfl⟩; have := hle x y; simp only at this ⊢; linarith⟩
    have hlip : LipschitzWith 1 ψ := LipschitzWith.of_le_add fun y y' ↦ by
      rw [hψeq y, hψeq y']
      have : (⨅ x, ((truncCost nndistCost k (x, y) : ℝ) - φ x)) - dist y y' ≤
          ⨅ x, ((truncCost nndistCost k (x, y') : ℝ) - φ x) := by
        have : Nonempty X := ⟨y⟩
        refine le_ciInf fun x ↦ ?_
        have h1 : (⨅ x, ((truncCost nndistCost k (x, y) : ℝ) - φ x)) ≤
            (truncCost nndistCost k (x, y) : ℝ) - φ x := ciInf_le (hbdd y) x
        have h2 := hd x y y'
        linarith
      linarith
    have hfl : LipschitzWith 1 fun x ↦ -ψ x := hlip.neg
    have hψμ : Integrable ψ μ := Integrable.of_bound hψm.aestronglyMeasurable (k : ℝ)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hψb x)
    -- `φ ≤ −ψ`
    have hφψ : ∀ x, φ x ≤ -ψ x := fun x ↦ by
      have := hle x x
      have h0 : (truncCost nndistCost k (x, x) : ℝ) = 0 :=
        NNReal.coe_eq_zero.2 (le_antisymm ((min_le_left _ _).trans (nnDist_self x).le) zero_le)
      rw [h0] at this
      linarith
    refine le_iSup_of_le (fun x ↦ -ψ x) <| le_iSup_of_le hfl <| le_iSup_of_le hψμ.neg <|
      le_iSup_of_le hψ.neg (ENNReal.ofReal_le_ofReal ?_)
    have hint : ∫ x, φ x ∂μ ≤ ∫ x, -ψ x ∂μ := integral_mono hφ hψμ.neg hφψ
    rw [integral_neg] at hint
    change _ ≤ ∫ x, -ψ x ∂μ - ∫ x, -ψ x ∂ν
    rw [integral_neg, integral_neg]
    linarith
  · -- `≥`: weak duality with `(f, −f)`
    refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hfμ ↦ iSup_le fun hfν ↦ ?_
    have h := ofReal_integral_add_le_optimalCost (c := fun w ↦ (nndistCost w : ℝ≥0∞))
      hfμ hfν.neg fun x y ↦ by
        rw [← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [Pi.neg_apply, nndistCost, coe_nnDist, ← sub_eq_add_neg]
        exact (le_abs_self _).trans
          (by simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using! hf.dist_le_mul x y)
    simpa [integral_neg, sub_eq_add_neg] using h

end KR

end OptimalTransport
