import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.PotentialBound
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Conjugate
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.RieszPotential

/-!
# The critical Sobolev embedding `W^{1,p} ↪ L^{p*}` under the cone condition

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `F` a real Banach space, `1 < p < n` and `p* = np/(n - p)` (`PDEResLib.sobolevConjugate`).
This file proves the Sobolev embedding at the critical exponent,
`‖f‖_{L^{p*}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})`, for open sets `Ω` with the cone condition
(`Sobolev/Domains/Cone/Basic.lean`). The constant depends only on `μ`, the cone constants `h, θ`
and `p`; `Ω` need not be bounded.

## Main results

* `PDEResLib.eLpNorm_sobolevConjugate_restrict_le_of_forall_finiteCone_subset`: cones with a
  **fixed axis** `c`, with the explicit constant
  `C = μ(B(h c/2, h r/2))^{-1/p} + 1 + h(‖c‖+r)/2 + Λ C_HLS`, where
  `Λ = 2^{3n+1} (‖c‖+r)^{2n} / (μ(B₁) r^{2n})` and `C_HLS = rieszPotentialConst μ 1 p` is the
  constant of the Hardy–Littlewood–Sobolev inequality for `I₁ : Lᵖ → L^{p*}`.
* `PDEResLib.exists_eLpNorm_sobolevConjugate_restrict_le_of_coneConditionOn`: the same under
  `ConeConditionOn U A h θ` (axis depending on the vertex).
* `PDEResLib.HasConeCondition.exists_eLpNorm_sobolevConjugate_le`: **`W^{1,p}(Ω) ↪ L^{p*}(Ω)`
  for open `Ω` with the cone condition**;
  `PDEResLib.MemWkp.memLp_sobolevConjugate_of_hasConeCondition` (membership) and
  `PDEResLib.HasConeCondition.exists_eLpNorm_sobolevConjugate_le_enorm` (the bundled space
  `W^{k,p}(Ω)`, `k ≥ 1`, inner-product `E`).
* `PDEResLib.lintegral_rieszKernel_mul_eq_rieszPotential`: the Riesz potential of order one of
  `Sobolev/Embeddings/Cone/RieszPotential.lean` (kernel `PDEResLib.rieszKernel`) is
  `PDEResLib.rieszPotential μ 1`.

## Implementation notes

`f = A_{h/2} f + (f - A_{h/2} f)` with the cone average `A_{h/2}`. The first term is bounded
pointwise and in `Lᵖ`, hence in `L^{p*}` by interpolation (as in the subcritical case,
`AveragingLp.lean`). The second is bounded pointwise by `Λ I₁(1_U ‖Df‖)`
(`PDEResLib.MemWkp.ae_enorm_sub_coneAverage_le_rieszPotential`), and the Hardy–Littlewood–Sobolev
inequality (`PDEResLib.eLpNorm_rieszPotential_le`) bounds `I₁ : Lᵖ → L^{p*}`. This replaces the
dyadic `L^q` summation of the subcritical case, which diverges at `q = p*`.
-/

open MeasureTheory Set Metric Filter Topology Module TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

section Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The Riesz potential of order one**: for `n = dim E ≥ 1`, the potential with the kernel
`PDEResLib.rieszKernel` (real power) is `PDEResLib.rieszPotential μ 1` (the kernels differ only on
the diagonal). -/
theorem lintegral_rieszKernel_mul_eq_rieszPotential [Nontrivial E] (g : E → ℝ≥0∞) (x : E) :
    ∫⁻ y, rieszKernel (x - y) * g y ∂μ = rieszPotential μ 1 g x := by
  refine lintegral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := μ) x)] with y hy
  have hxy : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hy))
  rw [rieszKernel, ← ofReal_norm, ← ENNReal.ofReal_rpow_of_pos hxy]

variable {F} in
/-- **Hardy–Littlewood–Sobolev for the differential**: for `f ∈ W^{1,p}(U; F)`, `1 < p < n`,
`1/q = 1/p - 1/n`, `‖I₁(1_U ‖Df‖)‖_{L^q} ≤ C_HLS ‖Df‖_{Lᵖ(U)}` with
`C_HLS = rieszPotentialConst μ 1 p`. -/
theorem MemWkp.eLpNorm_rieszPotential_indicator_weakFDeriv_le {U : Opens E} {f : E → F} {p q : ℝ≥0}
    (hf : MemWkp μ U p 1 f) (hp : 1 < p) (hn : 1 < finrank ℝ E)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - 1 / finrank ℝ E) :
    eLpNorm (rieszPotential μ 1 ((U : Set E).indicator fun z ↦ ‖weakFDeriv μ U f z‖ₑ)) q μ ≤
      rieszPotentialConst μ 1 p * eLpNorm (weakFDeriv μ U f) p (μ.restrict U) := by
  have hUm : MeasurableSet (U : Set E) := U.isOpen.measurableSet
  have hD := (hf.memLp_weakFDeriv le_rfl).aestronglyMeasurable
  rw [← eLpNorm_eNorm _ hD, ← eLpNorm_indicator_eq_eLpNorm_restrict hUm.nullMeasurableSet]
  exact eLpNorm_rieszPotential_le one_pos (by exact_mod_cast hn) hp hpq
    ((aemeasurable_indicator_iff hUm).2 hD.eNorm)

/-- **`W^{1,p}(U) ↪ L^{p*}(A)` for cones with a fixed axis, explicit constant.** Let `c ∈ E`,
`r, h > 0`, `1 < p < n = dim E`. For every open `U`, every measurable `A ⊆ U` with
`finiteCone x c h r ⊆ U` for all `x ∈ A`, and every `f ∈ W^{1,p}(U; F)`,
`‖f‖_{L^{p*}(A)} ≤ C (‖f‖_{Lᵖ(U)} + ‖Df‖_{Lᵖ(U)})` with
`C = μ(coneBall c r (h/2))^{-1/p} + 1 + h(‖c‖+r)/2 + Λ C_HLS`,
`Λ = 2^{3n+1} (‖c‖+r)^{2n} / (μ(B₁) r^{2n})`, `C_HLS = rieszPotentialConst μ 1 p`. -/
theorem eLpNorm_sobolevConjugate_restrict_le_of_forall_finiteCone_subset (c : E) {r h : ℝ}
    (hr : 0 < r) (hh : 0 < h) {p : ℝ≥0} (hp : 1 < p) (hpn : (p : ℝ) < finrank ℝ E)
    {U : Opens E} {A : Set E} {f : E → F} (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hcone : ∀ x ∈ A, finiteCone x c h r ⊆ U) (hf : MemWkp μ U p 1 f) :
    eLpNorm f (sobolevConjugate (finrank ℝ E) p) (μ.restrict A) ≤
      ((μ (coneBall c r (h / 2)))⁻¹ ^ (1 / (p : ℝ)) + 1 + ENNReal.ofReal (h / 2 * (‖c‖ + r)) +
        ENNReal.ofReal (2 ^ (3 * finrank ℝ E + 1) * (‖c‖ + r) ^ (2 * finrank ℝ E) /
          (μ.real (ball (0 : E) 1) * r ^ (2 * finrank ℝ E))) * rieszPotentialConst μ 1 p) *
        (eLpNorm f p (μ.restrict U) + eLpNorm (weakFDeriv μ U f) p (μ.restrict U)) := by
  have hpn' : p < (finrank ℝ E : ℝ≥0) := by exact_mod_cast hpn
  have hn1 : 1 < finrank ℝ E := by exact_mod_cast hp.trans hpn'
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp.le
  have hpq : (p : ℝ≥0∞) ≤ sobolevConjugate (finrank ℝ E) p := by
    exact_mod_cast (lt_sobolevConjugate hp0 hpn').le
  have hq0 : (sobolevConjugate (finrank ℝ E) p : ℝ≥0∞) ≠ 0 :=
    (zero_lt_one.trans_le (hp1.trans hpq)).ne'
  set q := sobolevConjugate (finrank ℝ E) p
  set T := coneAverage μ f c r (h / 2)
  set a := eLpNorm f p (μ.restrict U)
  set b := eLpNorm (weakFDeriv μ U f) p (μ.restrict U)
  set M := (μ (coneBall c r (h / 2)))⁻¹ ^ (1 / (p : ℝ))
  set K₁ := ENNReal.ofReal (h / 2 * (‖c‖ + r))
  set Λ := ENNReal.ofReal (2 ^ (3 * finrank ℝ E + 1) * (‖c‖ + r) ^ (2 * finrank ℝ E) /
    (μ.real (ball (0 : E) 1) * r ^ (2 * finrank ℝ E)))
  set V := rieszPotential μ 1 ((U : Set E).indicator fun z ↦ ‖weakFDeriv μ U f z‖ₑ)
  have hV : Measurable V := measurable_rieszPotential_of_aemeasurable
    ((aemeasurable_indicator_iff U.isOpen.measurableSet).2
      (hf.memLp_weakFDeriv le_rfl).aestronglyMeasurable.eNorm)
  have hT : eLpNorm T q (μ.restrict A) ≤ M * a + (a + K₁ * b) :=
    hf.eLpNorm_coneAverage_le μ F hp1 ENNReal.coe_ne_top hpq hr (half_pos hh) (half_lt_self hh) hA
      hAU hcone
  have hfT : AEStronglyMeasurable (f - T) (μ.restrict A) :=
    (hf.memLp.aestronglyMeasurable.mono_measure (Measure.restrict_mono hAU le_rfl)).sub
      (aestronglyMeasurable_coneAverage hf.memLp.aestronglyMeasurable hA fun x hx y hy ↦
        hcone x hx (add_mem_finiteCone_of_mem_coneBall (half_pos hh) (half_lt_self hh) hy))
  have hrest : eLpNorm (f - T) q (μ.restrict A) ≤ Λ * (rieszPotentialConst μ 1 p * b) :=
    calc eLpNorm (f - T) q (μ.restrict A)
        ≤ eLpNorm (fun x ↦ Λ * V x) q (μ.restrict A) :=
          eLpNorm_mono_eNorm_ae hfT
            (hf.ae_enorm_sub_coneAverage_le_rieszPotential hp1 ENNReal.coe_ne_top hn1 hr hh hA hAU
              hcone)
      _ ≤ eLpNorm (fun x ↦ Λ * V x) q μ := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = Λ * eLpNorm V q μ := eLpNorm_const_mul_ennreal ENNReal.ofReal_ne_top hV.aemeasurable hq0
          ENNReal.coe_ne_top
      _ ≤ _ := by
          gcongr
          exact hf.eLpNorm_rieszPotential_indicator_weakFDeriv_le μ hp hn1
            (by rw [one_div]; exact inv_sobolevConjugate hp0 hpn')
  calc eLpNorm f q (μ.restrict A) = eLpNorm (T + (f - T)) q (μ.restrict A) := by
        rw [add_sub_cancel]
    _ ≤ M * a + (a + K₁ * b) + Λ * (rieszPotentialConst μ 1 p * b) :=
        (eLpNorm_add_le (hp1.trans hpq)).trans (add_le_add hT hrest)
    _ ≤ M * a + (a + K₁ * b) + Λ * (rieszPotentialConst μ 1 p * b) +
          ((K₁ + Λ * rieszPotentialConst μ 1 p) * a + (M + 1) * b) := le_self_add
    _ = _ := by ring

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The constant of `eLpNorm_sobolevConjugate_restrict_le_of_forall_finiteCone_subset` is
finite. -/
private theorem coneCriticalConst_lt_top [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (c : E) {r h : ℝ} (hr : 0 < r) (hh : 0 < h) {p : ℝ≥0}
    (hp : 1 < p) (hpn : (p : ℝ) < finrank ℝ E) :
    (μ (coneBall c r (h / 2)))⁻¹ ^ (1 / (p : ℝ)) + 1 + ENNReal.ofReal (h / 2 * (‖c‖ + r)) +
      ENNReal.ofReal (2 ^ (3 * finrank ℝ E + 1) * (‖c‖ + r) ^ (2 * finrank ℝ E) /
        (μ.real (ball (0 : E) 1) * r ^ (2 * finrank ℝ E))) * rieszPotentialConst μ 1 p < ⊤ := by
  have hM : (μ (coneBall c r (h / 2)))⁻¹ ^ (1 / (p : ℝ)) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.inv_ne_top.2 (measure_coneBall_ne_zero μ c hr (half_pos hh)))
  have hC := rieszPotentialConst_lt_top (μ := μ) one_pos (show (1 : ℝ) < p by exact_mod_cast hp)
    (by rw [one_mul]; exact hpn)
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hM,
    ENNReal.one_lt_top⟩, ENNReal.ofReal_lt_top⟩, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC⟩

/-- **`W^{1,p}(U) ↪ L^{p*}(A)` under the cone condition.** Let `h, θ > 0` and `1 < p < n`.
There is `C < ∞`, depending only on `μ, h, θ, p`, such that for every open `U`, every
measurable `A ⊆ U` with `ConeConditionOn U A h θ` and every `f ∈ W^{1,p}(U; F)`,
`‖f‖_{L^{p*}(A)} ≤ C (‖f‖_{Lᵖ(U)} + ‖Df‖_{Lᵖ(U)})`. The constant does not depend on the size
of `U` or `A`. -/
theorem exists_eLpNorm_sobolevConjugate_restrict_le_of_coneConditionOn {h θ : ℝ} (hh : 0 < h)
    (hθ : 0 < θ) {p : ℝ≥0} (hp : 1 < p) (hpn : (p : ℝ) < finrank ℝ E) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (U : Opens E) (A : Set E) (f : E → F), MeasurableSet A →
      A ⊆ U → ConeConditionOn (U : Set E) A h θ → MemWkp μ U p 1 f →
      eLpNorm f (sobolevConjugate (finrank ℝ E) p) (μ.restrict A) ≤
        C * (eLpNorm f p (μ.restrict U) + eLpNorm (weakFDeriv μ U f) p (μ.restrict U)) := by
  have hq1 : (1 : ℝ≥0∞) ≤ sobolevConjugate (finrank ℝ E) p := by
    exact_mod_cast (hp.trans (lt_sobolevConjugate (zero_lt_one.trans hp)
      (by exact_mod_cast hpn))).le
  exact exists_eLpNorm_restrict_le_of_forall_axis hθ hq1 (fun U : Opens E ↦ (U : Set E)) fun d ↦
    ⟨_, coneCriticalConst_lt_top μ d (half_pos hθ) hh hp hpn, fun U A f hA hAU hcone hf ↦
      eLpNorm_sobolevConjugate_restrict_le_of_forall_finiteCone_subset μ F d (half_pos hθ) hh hp hpn
        hA hAU hcone hf⟩

/-- **The critical Sobolev embedding `W^{1,p}(Ω) ↪ L^{p*}(Ω)` on open sets with the cone
condition**, `1 < p < n`: there is `C < ∞` with
`‖f‖_{L^{p*}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})` for all `f ∈ W^{1,p}(Ω; F)`. The constant
depends only on `μ`, `p` and the cone constants of `Ω`; `Ω` need not be bounded. -/
theorem HasConeCondition.exists_eLpNorm_sobolevConjugate_le {Ω : Opens E}
    (hΩ : HasConeCondition (Ω : Set E)) {p : ℝ≥0} (hp : 1 < p) (hpn : (p : ℝ) < finrank ℝ E) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : E → F, MemWkp μ Ω p 1 f →
      eLpNorm f (sobolevConjugate (finrank ℝ E) p) (μ.restrict Ω) ≤
        C * (eLpNorm f p (μ.restrict Ω) + eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω)) := by
  obtain ⟨h, θ, hh, hθ, hc⟩ := hΩ
  obtain ⟨C, hC, hmain⟩ :=
    exists_eLpNorm_sobolevConjugate_restrict_le_of_coneConditionOn μ F hh hθ hp hpn
  exact ⟨C, hC, fun f hf ↦ hmain Ω Ω f Ω.isOpen.measurableSet subset_rfl hc hf⟩

/-- **`W^{1,p}(Ω) ⊆ L^{p*}(Ω)`** for open `Ω` with the cone condition and `1 < p < n`. -/
theorem MemWkp.memLp_sobolevConjugate_of_hasConeCondition {Ω : Opens E}
    (hΩ : HasConeCondition (Ω : Set E)) {p : ℝ≥0} (hp : 1 < p) (hpn : (p : ℝ) < finrank ℝ E)
    {f : E → F} (hf : MemWkp μ Ω p 1 f) :
    MemLp f (sobolevConjugate (finrank ℝ E) p) (μ.restrict Ω) := by
  obtain ⟨C, hC, hmain⟩ := hΩ.exists_eLpNorm_sobolevConjugate_le μ F hp hpn
  refine (memLp_iff_eLpNorm_of_ne_zero (ENNReal.coe_ne_zero.2
    (sobolevConjugate_pos (zero_lt_one.trans hp) (by exact_mod_cast hpn)).ne')).2
    ((hmain f hf).trans_lt (ENNReal.mul_lt_top hC ?_))
  exact ENNReal.add_lt_top.2 ⟨hf.memLp.eLpNorm_lt_top,
    (hf.memLp_weakFDeriv le_rfl).eLpNorm_lt_top⟩

end Sobolev

/-! ### The bundled space -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **`W^{k,p}(Ω) ↪ L^{p*}(Ω)` in the bundled space**, `k ≥ 1`, on an open set with the cone
condition, `1 < p < n`: there is `C < ∞` with `‖u‖_{L^{p*}(Ω)} ≤ C ‖u‖_{W^{k,p}(Ω)}`. -/
theorem HasConeCondition.exists_eLpNorm_sobolevConjugate_le_enorm {Ω : Opens E}
    (hΩ : HasConeCondition (Ω : Set E)) {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (hpn : (p : ℝ) < finrank ℝ E) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω p k F,
      eLpNorm u (sobolevConjugate (finrank ℝ E) p) (μ.restrict Ω) ≤ C * ‖u‖ₑ := by
  obtain ⟨C, hC, hmain⟩ := hΩ.exists_eLpNorm_sobolevConjugate_le μ F hp hpn
  refine ⟨2 * C, ENNReal.mul_lt_top ENNReal.ofNat_lt_top hC, fun u ↦ ?_⟩
  refine (hmain u (u.memWkp.of_le hk)).trans ?_
  rw [mul_comm 2 C, mul_assoc]
  gcongr
  exact u.eLpNorm_add_eLpNorm_weakFDeriv_le_enorm hk

end Bundled

end PDEResLib
