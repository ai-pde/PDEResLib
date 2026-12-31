import PDEResLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.LpNorm
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Mikhlin.Basic

/-!
# Mikhlin multipliers as bounded operators on `L^p`

`Toolkit.Mikhlin.Basic` bounds `T_m f = 𝓕⁻(m · 𝓕 f)` on Schwartz functions. Here the bound is turned
into operators on `L^p` and on tempered distributions.

* `IsLpMultiplier p m C` — the symbol `m` makes `m · 𝓕 F` integrable and satisfies
  `‖𝓕⁻(m · 𝓕 F)‖_{L^p} ≤ C ‖F‖_{L^p}` for every Schwartz `F`;
* `lpCLM` — the unique continuous extension `T_m : L^p →L L^p` (`1 ≤ p < ∞`), from the dense
  embedding `𝓢 ↪ L^p` (`SchwartzMap.denseRange_toLpCLM`) and Mathlib's
  `LinearMap.extendOfNorm`; `lpCLM_toLp` (it is `𝓕⁻(m · 𝓕 F)` on Schwartz `F`),
  `norm_lpCLM_le` (`‖T_m‖ ≤ max C 0`);
* `coe_lpCLM` — for a symbol of temperate growth, `T_m f` is Mathlib's distributional multiplier
  `TemperedDistribution.fourierMultiplierCLM ℂ m f` (both sides are continuous in `f ∈ L^p` and
  agree on the dense set of Schwartz functions);
* `distLpNorm_fourierMultiplierCLM_le` — hence `‖m(D) u‖_{L^p} ≤ max C 1 · ‖u‖_{L^p}` for every
  tempered distribution `u` (`Besov.distLpNorm`);
* `exists_isLpMultiplier` / `exists_distLpNorm_fourierMultiplierCLM_le` — the Mikhlin theorem in
  these forms: a symbol smooth off `0` with `|ξ|^j ‖D^j m(ξ)‖ ≤ A_j` (`j ≤ n + 2`) is an `L^p`
  multiplier with a constant depending only on `n`, `p`, `A`.
-/

open MeasureTheory Filter Topology SymbolClassZero
open scoped FourierTransform ENNReal SchwartzMap ContDiff

noncomputable section

namespace Mikhlin

/-! ### `L^p` multipliers on a general space -/

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `m` is an `L^p` Fourier multiplier on Schwartz functions with constant `C`. -/
structure IsLpMultiplier (p : ℝ≥0∞) (m : V → ℂ) (C : ℝ) : Prop where
  /-- The product of the symbol with the Fourier transform of a Schwartz function is integrable. -/
  integrable : ∀ F : 𝓢(V, ℂ), Integrable (fun w ↦ m w * 𝓕 (F : V → ℂ) w)
  /-- The `L^p` bound with constant `C` on Schwartz functions. -/
  bound : ∀ F : 𝓢(V, ℂ), eLpNorm (𝓕⁻ (fun w ↦ m w * 𝓕 (F : V → ℂ) w)) p volume ≤
    ENNReal.ofReal C * eLpNorm (F : V → ℂ) p volume

variable {m : V → ℂ} {C : ℝ}

/-- The Fourier transform is additive on Schwartz functions. -/
theorem fourier_coe_add (F G : 𝓢(V, ℂ)) :
    𝓕 ((F + G : 𝓢(V, ℂ)) : V → ℂ) = 𝓕 (F : V → ℂ) + 𝓕 (G : V → ℂ) := by
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_add]
  rfl

/-- A constant factor comes out of the Fourier transform of a Schwartz function. -/
theorem fourier_coe_smul (c : ℂ) (F : 𝓢(V, ℂ)) :
    𝓕 ((c • F : 𝓢(V, ℂ)) : V → ℂ) = c • 𝓕 (F : V → ℂ) := by
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe, FourierTransform.fourier_smul]
  rfl

/-- A constant factor comes out of the inverse Fourier transform. -/
theorem fourierInv_const_smul (c : ℂ) (g : V → ℂ) : 𝓕⁻ (c • g) = c • 𝓕⁻ g := by
  ext x
  simp only [Real.fourierInv_eq, Pi.smul_apply]
  simp_rw [smul_comm _ c]
  exact integral_smul _ _

namespace IsLpMultiplier

/-- An `L^p` multiplier maps Schwartz functions into `L^p`. -/
theorem memLp (h : IsLpMultiplier p m C) (F : 𝓢(V, ℂ)) :
    MemLp (𝓕⁻ (fun w ↦ m w * 𝓕 (F : V → ℂ) w)) p volume :=
  ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').2
    ((h.bound F).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (F.eLpNorm_lt_top p volume))))

/-- The multiplier on Schwartz functions, with values in `L^p`. -/
def schwartzOp (h : IsLpMultiplier p m C) : 𝓢(V, ℂ) →ₗ[ℂ] Lp ℂ p (volume : Measure V) where
  toFun F := (h.memLp F).toLp _
  map_add' F G := by
    have hfun : 𝓕⁻ (fun w ↦ m w * 𝓕 ((F + G : 𝓢(V, ℂ)) : V → ℂ) w) =
        𝓕⁻ (fun w ↦ m w * 𝓕 (F : V → ℂ) w) + 𝓕⁻ (fun w ↦ m w * 𝓕 (G : V → ℂ) w) := by
      rw [← SymbolZeroKernel.fourierInv_add (h.integrable F) (h.integrable G)]
      congr 1
      funext w
      rw [fourier_coe_add, Pi.add_apply, Pi.add_apply, mul_add]
    simp_rw [hfun]
    exact MemLp.toLp_add _ _
  map_smul' c F := by
    have hfun : 𝓕⁻ (fun w ↦ m w * 𝓕 ((c • F : 𝓢(V, ℂ)) : V → ℂ) w) =
        c • 𝓕⁻ (fun w ↦ m w * 𝓕 (F : V → ℂ) w) := by
      rw [← fourierInv_const_smul]
      congr 1
      funext w
      rw [fourier_coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    simp_rw [hfun]
    exact MemLp.toLp_const_smul _ _

/-- The operator of an `L^p` multiplier on Schwartz functions. -/
theorem schwartzOp_apply (h : IsLpMultiplier p m C) (F : 𝓢(V, ℂ)) :
    h.schwartzOp F = (h.memLp F).toLp _ := rfl

/-- The operator of an `L^p` multiplier on Schwartz functions is bounded in `L^p`. -/
theorem norm_schwartzOp_le (h : IsLpMultiplier p m C) (F : 𝓢(V, ℂ)) :
    ‖h.schwartzOp F‖ ≤
      max C 0 * ‖(SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure V)).toLinearMap F‖ := by
  rw [schwartzOp_apply, Lp.norm_toLp, ContinuousLinearMap.coe_coe,
    SchwartzMap.toLpCLM_apply, SchwartzMap.norm_toLp,
    ← ENNReal.toReal_ofReal (le_max_right C 0), ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (F.eLpNorm_lt_top p volume).ne)
    ((h.bound F).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _))

/-- **The `L^p` operator** of an `L^p` multiplier: the continuous extension from Schwartz
functions. -/
def lpCLM (h : IsLpMultiplier p m C) :
    Lp ℂ p (volume : Measure V) →L[ℂ] Lp ℂ p (volume : Measure V) :=
  h.schwartzOp.extendOfNorm (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure V)).toLinearMap

/-- Schwartz functions are dense in `L^p` for `p < ∞`. -/
theorem denseRange_toLp (hp : p ≠ ⊤) :
    DenseRange (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure V)).toLinearMap :=
  SchwartzMap.denseRange_toLpCLM (E := V) (F := ℂ) hp

/-- The extension to `L^p` agrees with the multiplier on Schwartz functions. -/
theorem lpCLM_toLp (h : IsLpMultiplier p m C) (hp : p ≠ ⊤) (F : 𝓢(V, ℂ)) :
    h.lpCLM (F.toLp p) = (h.memLp F).toLp _ :=
  LinearMap.extendOfNorm_eq (denseRange_toLp hp) ⟨_, h.norm_schwartzOp_le⟩ F

/-- On Schwartz functions, `T_m F = 𝓕⁻(m · 𝓕 F)` almost everywhere. -/
theorem coeFn_lpCLM_toLp (h : IsLpMultiplier p m C) (hp : p ≠ ⊤) (F : 𝓢(V, ℂ)) :
    h.lpCLM (F.toLp p) =ᵐ[volume] 𝓕⁻ (fun w ↦ m w * 𝓕 (F : V → ℂ) w) := by
  rw [h.lpCLM_toLp hp]
  exact (h.memLp F).coeFn_toLp

/-- `‖T_m‖ ≤ max C 0`. -/
theorem norm_lpCLM_le (h : IsLpMultiplier p m C) (hp : p ≠ ⊤) : ‖h.lpCLM‖ ≤ max C 0 :=
  LinearMap.opNorm_extendOfNorm_le (f := h.schwartzOp)
    (e := (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure V)).toLinearMap) (denseRange_toLp hp)
    (le_max_right _ _) h.norm_schwartzOp_le

/-- For a temperate symbol, `T_m f` is Mathlib's distributional multiplier `m(D) f`. -/
theorem coe_lpCLM (h : IsLpMultiplier p m C) (hp : p ≠ ⊤) (hm : m.HasTemperateGrowth)
    (f : Lp ℂ p (volume : Measure V)) :
    ((h.lpCLM f : Lp ℂ p (volume : Measure V)) : 𝓢'(V, ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ m (f : 𝓢'(V, ℂ)) := by
  set ι := MeasureTheory.Lp.toTemperedDistributionCLM ℂ (volume : Measure V) p
  refine (denseRange_toLp hp).induction_on (p := fun f ↦
      ((h.lpCLM f : Lp ℂ p (volume : Measure V)) : 𝓢'(V, ℂ)) =
        TemperedDistribution.fourierMultiplierCLM ℂ m (f : 𝓢'(V, ℂ))) f
    (isClosed_eq (ι.continuous.comp h.lpCLM.continuous)
      ((TemperedDistribution.fourierMultiplierCLM ℂ m).continuous.comp ι.continuous)) ?_
  intro F
  simp only [ContinuousLinearMap.coe_coe, SchwartzMap.toLpCLM_apply]
  rw [h.lpCLM_toLp hp, MeasureTheory.Lp.toTemperedDistribution_toLp_eq,
    TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq hm]
  ext φ
  rw [MeasureTheory.Lp.toTemperedDistribution_apply,
    SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
  refine integral_congr_ae ?_
  filter_upwards [(h.memLp F).coeFn_toLp] with x hx
  rw [hx, FourierMultiplierL2ND.coe_fourierMultiplierCLM hm]

/-- `‖m(D) u‖_{L^p} ≤ max C 1 · ‖u‖_{L^p}` for every tempered distribution `u`. -/
theorem distLpNorm_fourierMultiplierCLM_le (h : IsLpMultiplier p m C) (hp : p ≠ ⊤)
    (hm : m.HasTemperateGrowth) (u : 𝓢'(V, ℂ)) :
    Besov.distLpNorm p (TemperedDistribution.fourierMultiplierCLM ℂ m u) ≤
      ENNReal.ofReal (max C 1) * Besov.distLpNorm p u := by
  by_cases hu : Besov.distLpNorm p u = ⊤
  · have hC : ENNReal.ofReal (max C 1) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact zero_lt_one.trans_le (le_max_right _ _)
    rw [hu, ENNReal.mul_top hC]
    exact le_top
  obtain ⟨f, rfl, hf⟩ := Besov.exists_eq_of_distLpNorm_ne_top hu
  rw [← h.coe_lpCLM hp hm, Besov.distLpNorm_coe, ← hf, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (zero_le_one.trans (le_max_right _ _))]
  refine ENNReal.ofReal_le_ofReal ((h.lpCLM.le_opNorm f).trans
    (mul_le_mul_of_nonneg_right ((h.norm_lpCLM_le hp).trans ?_) (norm_nonneg _)))
  exact max_le_max le_rfl zero_le_one

end IsLpMultiplier

end General

/-! ### Mikhlin symbols are `L^p` multipliers -/

variable {n : ℕ}

/-- A symbol of order zero times the Fourier transform of a Schwartz function is integrable. -/
theorem integrable_mul_fourier_of_isSymbolZero {m : EuclideanSpace ℝ (Fin n) → ℂ} {A : ℕ → ℝ}
    {N : ℕ} (hsm : ∀ w, w ≠ 0 → ContDiffAt ℝ ∞ m w) (hsym : IsSymbolZero N A m)
    (F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fun w ↦ m w * 𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ) w) := by
  have hFi : Integrable (𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).integrable
  have hmeas : Measurable m := measurable_of_continuousOn_compl_singleton 0
    fun w hw ↦ (hsm w hw).continuousAt.continuousWithinAt
  refine hFi.bdd_mul (c := max (A 0) ‖m 0‖) hmeas.aestronglyMeasurable
    (Eventually.of_forall fun w ↦ ?_)
  by_cases hw : w = 0
  · rw [hw]; exact le_max_right _ _
  · exact (IsSymbolZero.norm_le hsym hw).trans (le_max_left _ _)

/-- **Mikhlin's theorem, operator form.** Symbols smooth off `0` with
`|ξ|^j ‖D^j m(ξ)‖ ≤ A_j` (`j ≤ n + 2`) are `L^p` multipliers, `1 < p < ∞`, with a constant
depending only on `n`, `p`, `A`. -/
theorem exists_isLpMultiplier (hn : 0 < n) {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≠ ⊤)
    (A : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : EuclideanSpace ℝ (Fin n) → ℂ,
      (∀ w, w ≠ 0 → ContDiffAt ℝ ∞ m w) → IsSymbolZero (n + 2) A m → IsLpMultiplier p m C := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_fourierInv_mul_fourier_le hn hp1 hp2 A
  refine ⟨max C 0, le_max_right _ _, fun m hsm hsym ↦
    ⟨integrable_mul_fourier_of_isSymbolZero hsm hsym, fun F ↦ ?_⟩⟩
  exact (hC m hsm hsym F).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)

/-- **Mikhlin's theorem on tempered distributions**: for a temperate Mikhlin symbol `m`,
`‖m(D) u‖_{L^p} ≤ C ‖u‖_{L^p}` for every `u ∈ 𝓢'`, `1 < p < ∞`. -/
theorem exists_distLpNorm_fourierMultiplierCLM_le (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp2 : p ≠ ⊤) (A : ℕ → ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, m.HasTemperateGrowth →
      SymbolClassZero.IsSymbolZero (n + 2) A m → ∀ u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ),
        Besov.distLpNorm p (TemperedDistribution.fourierMultiplierCLM ℂ m u) ≤
          C * Besov.distLpNorm p u := by
  obtain ⟨C, hC0, hC⟩ := exists_isLpMultiplier hn hp1 hp2 A
  refine ⟨ENNReal.ofReal (max C 1), ENNReal.ofReal_ne_top, fun m hm hsym u ↦ ?_⟩
  exact (hC m (fun w _ ↦ hm.1.contDiffAt) hsym).distLpNorm_fourierMultiplierCLM_le hp2 hm u

end Mikhlin
