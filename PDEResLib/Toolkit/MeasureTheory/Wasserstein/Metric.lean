import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import PDEResLib.Toolkit.MeasureTheory.Wasserstein.Basic

/-!
# The Wasserstein distance is a metric

On a standard Borel (pseudo-e)metric space `X` with Borel σ-algebra and for `1 ≤ p < ∞`, the
`p`-Wasserstein distance `W_p` (`OptimalTransport.wasserstein`, Basic.lean) between probability
measures satisfies:

* `exists_gluing` — the **gluing lemma**: couplings `π₁₂ ∈ Π(μ₁, μ₂)` and `π₂₃ ∈ Π(μ₂, μ₃)` are the
  `(1,2)`- and `(2,3)`-marginals of a probability measure `γ` on `(X × X) × X`, so the
  `(1,3)`-marginal of `γ` is a coupling of `μ₁` and `μ₃` (`isCoupling_glue`). The measure is
  `γ = π₁₂ ⊗ κ(x₂, ·)` with `κ` the disintegration of `π₂₃` along its first marginal
  (`Measure.condKernel`).
* `wasserstein_triangle` — the **triangle inequality**
  `W_p(μ₁, μ₃) ≤ W_p(μ₁, μ₂) + W_p(μ₂, μ₃)`: glue two couplings, then Minkowski's inequality in
  `L^p(γ)` (`ENNReal.lintegral_Lp_add_le`) applied to `d(x₁, x₃) ≤ d(x₁, x₂) + d(x₂, x₃)`.
* `wasserstein_mono` — **monotonicity in `p`**: `W_p ≤ W_q` for `0 < p ≤ q` (Jensen for probability
  measures, `eLpNorm'_le_eLpNorm'_of_exponent_le`).
* `eq_of_wasserstein_eq_zero` — **definiteness**: `W_p(μ, ν) = 0` forces `μ = ν`. For an
  `L`-Lipschitz `f ≥ 0` and any coupling, `∫ f dμ ≤ ∫ f dν + L ∫ d dπ`; with `W₁ ≤ W_p` this gives
  `∫ f dμ = ∫ f dν` for Lipschitz `f`. Thickened indicators are Lipschitz and converge to indicators
  of closed sets, so `μ` and `ν` agree on closed sets, hence everywhere.
* `WassersteinSpace p X` — probability measures on `X` with the extended metric `W_p`.

No existence of optimal couplings is used: the infima are approximated directly.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace OptimalTransport

variable {X : Type*} [MeasurableSpace X]

/-! ### The gluing lemma -/

section Gluing

variable [StandardBorelSpace X]

/-- The glued measure `γ = π₁₂ ⊗ κ(x₂, ·)`, `κ` the disintegration of `π₂₃`. -/
def glue (π₁₂ π₂₃ : Measure (X × X)) [IsFiniteMeasure π₂₃] [Nonempty X] :
    Measure ((X × X) × X) :=
  π₁₂ ⊗ₘ (π₂₃.condKernel.comap Prod.snd measurable_snd)

variable {μ₁ μ₂ μ₃ : Measure X} {π₁₂ π₂₃ : Measure (X × X)}

/-- The first pair of coordinates of the glued measure has law `π₁₂`. -/
theorem glue_map_fst [Nonempty X] [IsFiniteMeasure π₂₃] [SFinite π₁₂] :
    (glue π₁₂ π₂₃).map Prod.fst = π₁₂ :=
  Measure.fst_compProd π₁₂ _

/-- The last pair of coordinates of the glued measure has law `π₂₃`. -/
theorem glue_map_snd₂₃ [Nonempty X] [IsFiniteMeasure π₂₃] [SFinite π₁₂]
    (h₁₂ : π₁₂.map Prod.snd = μ₂) (h₂₃ : π₂₃.map Prod.fst = μ₂) :
    (glue π₁₂ π₂₃).map (fun z ↦ (z.1.2, z.2)) = π₂₃ := by
  have hg : Measurable fun z : (X × X) × X ↦ (z.1.2, z.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  set κ := π₂₃.condKernel with hκ
  ext s hs
  rw [Measure.map_apply hg hs, glue, Measure.compProd_apply (hg hs)]
  change ∫⁻ a, (fun b : X ↦ κ b (Prod.mk b ⁻¹' s)) (Prod.snd a) ∂π₁₂ = π₂₃ s
  rw [← lintegral_map (κ.measurable_kernel_prodMk_left hs) measurable_snd, h₁₂, ← h₂₃,
    ← Measure.compProd_apply hs]
  change (π₂₃.fst ⊗ₘ κ) s = π₂₃ s
  rw [π₂₃.disintegrate κ]

/-- **Gluing lemma.** -/
theorem exists_gluing [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁₂ : IsCoupling μ₁ μ₂ π₁₂) (h₂₃ : IsCoupling μ₂ μ₃ π₂₃) :
    ∃ γ : Measure ((X × X) × X), IsProbabilityMeasure γ ∧ γ.map Prod.fst = π₁₂ ∧
      γ.map (fun z ↦ (z.1.2, z.2)) = π₂₃ := by
  have := h₁₂.isProbabilityMeasure
  have := h₂₃.isProbabilityMeasure
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ₁
  refine ⟨glue π₁₂ π₂₃, ?_, glue_map_fst, glue_map_snd₂₃ h₁₂.map_snd h₂₃.map_fst⟩
  unfold glue
  infer_instance

omit [StandardBorelSpace X] in
/-- The `(1,3)`-marginal of a gluing is a coupling of `μ₁` and `μ₃`. -/
theorem isCoupling_glue {γ : Measure ((X × X) × X)} (h₁₂ : IsCoupling μ₁ μ₂ π₁₂)
    (h₂₃ : IsCoupling μ₂ μ₃ π₂₃) (hγ₁₂ : γ.map Prod.fst = π₁₂)
    (hγ₂₃ : γ.map (fun z ↦ (z.1.2, z.2)) = π₂₃) :
    IsCoupling μ₁ μ₃ (γ.map fun z ↦ (z.1.1, z.2)) := by
  have h13 : Measurable fun z : (X × X) × X ↦ (z.1.1, z.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h23 : Measurable fun z : (X × X) × X ↦ (z.1.2, z.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  constructor
  · rw [Measure.map_map measurable_fst h13, ← h₁₂.map_fst, ← hγ₁₂,
      Measure.map_map measurable_fst measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd h13, ← h₂₃.map_snd, ← hγ₂₃,
      Measure.map_map measurable_snd h23]
    rfl

end Gluing

/-! ### The infimum form of `W_p` -/

section Metric

variable [PseudoEMetricSpace X]

/-- `W_p(μ, ν) = inf_π (∫ d^p dπ)^{1/p}`. -/
theorem wasserstein_eq_iInf {p : ℝ} (hp : 0 < p) (μ ν : Measure X) :
    wasserstein p μ ν = ⨅ π ∈ couplings μ ν, transportCost (distCost p) π ^ (1 / p) := by
  rw [wasserstein, optimalCost]
  simp only [← ENNReal.orderIsoRpow_apply (1 / p) (by positivity : 0 < 1 / p), OrderIso.map_iInf]

/-- The Wasserstein distance is at most the `p`-th root of the cost of any coupling. -/
theorem wasserstein_le {p : ℝ} (hp : 0 < p) {μ ν : Measure X} {π : Measure (X × X)}
    (hπ : IsCoupling μ ν π) : wasserstein p μ ν ≤ transportCost (distCost p) π ^ (1 / p) := by
  rw [wasserstein_eq_iInf hp]
  exact iInf₂_le π hπ

variable [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- **Monotonicity in `p`**: `W_p ≤ W_q` for `0 < p ≤ q` (probability measures). -/
theorem wasserstein_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (μ ν : Measure X)
    [IsProbabilityMeasure μ] : wasserstein p μ ν ≤ wasserstein q μ ν := by
  rw [wasserstein_eq_iInf hp, wasserstein_eq_iInf (hp.trans_le hpq)]
  refine iInf₂_mono fun π hπ ↦ ?_
  have := hπ.isProbabilityMeasure
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le (f := fun z : X × X ↦ edist z.1 z.2) hp hpq π
    measurable_edist.aestronglyMeasurable
  simpa [eLpNorm', transportCost, distCost] using h

/-- **Triangle inequality** for `W_p`, `p ≥ 1`. -/
theorem wasserstein_triangle [StandardBorelSpace X] {p : ℝ} (hp : 1 ≤ p) (μ₁ μ₂ μ₃ : Measure X)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    wasserstein p μ₁ μ₃ ≤ wasserstein p μ₁ μ₂ + wasserstein p μ₂ μ₃ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [wasserstein_eq_iInf hp0 μ₁ μ₂, wasserstein_eq_iInf hp0 μ₂ μ₃]
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun π₂₃ h₂₃ ↦ le_iInf₂ fun π₁₂ h₁₂ ↦ ?_
  obtain ⟨γ, -, hγ₁₂, hγ₂₃⟩ := exists_gluing h₁₂ h₂₃
  have h13 : Measurable fun z : (X × X) × X ↦ (z.1.1, z.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h23 : Measurable fun z : (X × X) × X ↦ (z.1.2, z.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  set f : (X × X) × X → ℝ≥0∞ := fun z ↦ edist z.1.1 z.1.2 with hf
  set g : (X × X) × X → ℝ≥0∞ := fun z ↦ edist z.1.2 z.2 with hg
  have hfm : Measurable f := measurable_edist.comp measurable_fst
  have hgm : Measurable g := measurable_edist.comp h23
  have hcost₁₂ : transportCost (distCost p) π₁₂ = ∫⁻ z, f z ^ p ∂γ := by
    rw [transportCost, ← hγ₁₂, lintegral_map (measurable_distCost p) measurable_fst]
    rfl
  have hcost₂₃ : transportCost (distCost p) π₂₃ = ∫⁻ z, g z ^ p ∂γ := by
    rw [transportCost, ← hγ₂₃, lintegral_map (measurable_distCost p) h23]
    rfl
  calc wasserstein p μ₁ μ₃
      ≤ transportCost (distCost p) (γ.map fun z ↦ (z.1.1, z.2)) ^ (1 / p) :=
        wasserstein_le hp0 (isCoupling_glue h₁₂ h₂₃ hγ₁₂ hγ₂₃)
    _ = (∫⁻ z, edist z.1.1 z.2 ^ p ∂γ) ^ (1 / p) := by
        rw [transportCost, lintegral_map (measurable_distCost p) h13]
        rfl
    _ ≤ (∫⁻ z, (f + g) z ^ p ∂γ) ^ (1 / p) := by
        gcongr with z
        exact edist_triangle _ _ _
    _ ≤ (∫⁻ z, f z ^ p ∂γ) ^ (1 / p) + (∫⁻ z, g z ^ p ∂γ) ^ (1 / p) :=
        ENNReal.lintegral_Lp_add_le hfm.aemeasurable hgm.aemeasurable hp
    _ = _ := by rw [hcost₁₂, hcost₂₃]

end Metric

/-! ### Definiteness -/

section Definite

variable [PseudoEMetricSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- The triangle inequality for `ℝ≥0`, with values in `ℝ≥0∞`. -/
theorem coe_le_add_edist (a b : ℝ≥0) : (a : ℝ≥0∞) ≤ b + edist a b := by
  calc (a : ℝ≥0∞) ≤ ((b + (a - b) : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr le_add_tsub
    _ = b + ((a - b : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_add _ _
    _ ≤ b + edist a b := by
        gcongr
        rw [eDist_nnDist, ENNReal.coe_le_coe, NNReal.nnDist_eq]
        exact le_max_left _ _

/-- For an `L`-Lipschitz `f ≥ 0` and a coupling `π` of `μ, ν`:
`∫ f dμ ≤ ∫ f dν + L ∫ d dπ`. -/
theorem lintegral_le_add_of_lipschitzWith {μ ν : Measure X} {π : Measure (X × X)}
    (hπ : IsCoupling μ ν π) {K : ℝ≥0} {f : X → ℝ≥0} (hf : LipschitzWith K f) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν + K * transportCost (distCost 1) π := by
  have hfm : Measurable fun x ↦ (f x : ℝ≥0∞) := hf.continuous.measurable.coe_nnreal_ennreal
  have key : ∀ z : X × X, (f z.1 : ℝ≥0∞) ≤ f z.2 + K * distCost 1 z := fun z ↦ by
    simp only [distCost, ENNReal.rpow_one]
    exact (coe_le_add_edist (f z.1) (f z.2)).trans (add_le_add le_rfl (hf z.1 z.2))
  calc ∫⁻ x, f x ∂μ = ∫⁻ z, (f z.1 : ℝ≥0∞) ∂π := by
        rw [← hπ.map_fst, lintegral_map hfm measurable_fst]
    _ ≤ ∫⁻ z, ((f z.2 : ℝ≥0∞) + K * distCost 1 z) ∂π := lintegral_mono key
    _ = ∫⁻ z, (f z.2 : ℝ≥0∞) ∂π + K * ∫⁻ z, distCost 1 z ∂π := by
        rw [lintegral_add_left (f := fun z : X × X ↦ (f z.2 : ℝ≥0∞)) (hfm.comp measurable_snd),
          lintegral_const_mul _ (measurable_distCost 1)]
    _ = ∫⁻ x, f x ∂ν + K * transportCost (distCost 1) π := by
        rw [← hπ.map_snd, lintegral_map hfm measurable_snd]
        rfl

/-- If `W₁(μ, ν) = 0`, Lipschitz functions have equal integrals. -/
theorem lintegral_le_of_wasserstein_one_eq_zero {μ ν : Measure X} (h : wasserstein 1 μ ν = 0)
    {K : ℝ≥0} {f : X → ℝ≥0} (hf : LipschitzWith K f) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν := by
  have h0 : optimalCost (distCost 1) μ ν = 0 := by
    simpa [wasserstein] using h
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hK1 : (K : ℝ≥0∞) + 1 ≠ 0 := by positivity
  have hK1' : (K : ℝ≥0∞) + 1 ≠ ⊤ := by finiteness
  have hpos : (0 : ℝ≥0∞) < ε / ((K : ℝ≥0∞) + 1) :=
    ENNReal.div_pos (by exact_mod_cast hε.ne') hK1'
  rw [← h0, optimalCost] at hpos
  obtain ⟨π, hπ⟩ := iInf_lt_iff.mp hpos
  obtain ⟨hπc, hlt⟩ := iInf_lt_iff.mp hπ
  calc ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν + K * transportCost (distCost 1) π :=
        lintegral_le_add_of_lipschitzWith hπc hf
    _ ≤ ∫⁻ x, f x ∂ν + ((K : ℝ≥0∞) + 1) * (ε / ((K : ℝ≥0∞) + 1)) :=
        add_le_add le_rfl (mul_le_mul' le_self_add hlt.le)
    _ = ∫⁻ x, f x ∂ν + ε := by rw [ENNReal.mul_div_cancel hK1 hK1']

variable [BorelSpace X]

/-- **Definiteness**: `W_p(μ, ν) = 0` forces `μ = ν` (`p ≥ 1`, `μ` a probability measure). -/
theorem eq_of_wasserstein_eq_zero {p : ℝ} (hp : 1 ≤ p) {μ ν : Measure X}
    [IsProbabilityMeasure μ] (h : wasserstein p μ ν = 0) : μ = ν := by
  have h1 : wasserstein 1 μ ν = 0 :=
    le_antisymm ((wasserstein_mono one_pos hp μ ν).trans h.le) bot_le
  have h1' : wasserstein 1 ν μ = 0 := by rw [wasserstein_comm]; exact h1
  have hlip : ∀ {K : ℝ≥0} {f : X → ℝ≥0}, LipschitzWith K f →
      ∫⁻ x, f x ∂μ = ∫⁻ x, f x ∂ν := fun hf ↦
    le_antisymm (lintegral_le_of_wasserstein_one_eq_zero h1 hf)
      (lintegral_le_of_wasserstein_one_eq_zero h1' hf)
  have huniv : μ Set.univ = ν Set.univ := by
    have := hlip (LipschitzWith.const (α := X) (1 : ℝ≥0))
    simpa using this
  have : IsFiniteMeasure ν := ⟨by rw [← huniv]; exact measure_lt_top μ _⟩
  have hclosed : ∀ F : Set X, IsClosed F → μ F = ν F := by
    intro F hF
    have δpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
    have hlim := tendsto_lintegral_thickenedIndicator_of_isClosed μ hF δpos
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim' := tendsto_lintegral_thickenedIndicator_of_isClosed ν hF δpos
      tendsto_one_div_add_atTop_nhds_zero_nat
    have heq : ∀ n, ∫⁻ ω, (thickenedIndicator (δpos n) F ω : ℝ≥0∞) ∂μ =
        ∫⁻ ω, (thickenedIndicator (δpos n) F ω : ℝ≥0∞) ∂ν := fun n ↦
      hlip (lipschitzWith_thickenedIndicator (δpos n) F)
    simp_rw [heq] at hlim
    exact tendsto_nhds_unique hlim hlim'
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun F hF ↦ hclosed F hF) huniv
  rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]

end Definite

/-! ### The Wasserstein space -/

/-- Probability measures on `X` with the extended metric `W_p`. -/
def WassersteinSpace (_p : ℝ) (X : Type*) [MeasurableSpace X] : Type _ := ProbabilityMeasure X

namespace WassersteinSpace

variable [PseudoEMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
  {p : ℝ} [hp : Fact (1 ≤ p)]

/-- The underlying probability measure. -/
abbrev toMeasure (μ : WassersteinSpace p X) : Measure X := (show ProbabilityMeasure X from μ).val

/-- The elements of the Wasserstein space are probability measures. -/
instance (μ : WassersteinSpace p X) : IsProbabilityMeasure μ.toMeasure :=
  (show ProbabilityMeasure X from μ).property

/-- The Wasserstein distance makes the Wasserstein space an extended metric space. -/
instance : EMetricSpace (WassersteinSpace p X) where
  edist μ ν := wasserstein p μ.toMeasure ν.toMeasure
  edist_self μ := wasserstein_self (zero_lt_one.trans_le hp.out) _
  edist_comm μ ν := wasserstein_comm p _ _
  edist_triangle μ ν ρ := wasserstein_triangle hp.out _ _ _
  eq_of_edist_eq_zero {μ ν} h := by
    have h' := eq_of_wasserstein_eq_zero hp.out h
    exact Subtype.ext h'

/-- The distance of the Wasserstein space is the Wasserstein distance of the measures. -/
theorem edist_def (μ ν : WassersteinSpace p X) :
    edist μ ν = wasserstein p μ.toMeasure ν.toMeasure := rfl

end WassersteinSpace

end OptimalTransport
