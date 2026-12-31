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
  set n := finrank ℝ E
  have hpn' : p < (n : ℝ≥0) := by exact_mod_cast hpn
  have hn2 : 2 ≤ n := by
    have : (1 : ℝ) < n := (show (1 : ℝ) < p by exact_mod_cast hp).trans hpn
    exact_mod_cast this
  set q : ℝ≥0 := sobolevConjugate n p
  have hp0 : (0 : ℝ≥0) < p := zero_lt_one.trans hp
  have hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - 1 / n := by
    rw [one_div]; exact inv_sobolevConjugate hp0 hpn'
  have hpq_le : (p : ℝ≥0∞) ≤ q := by exact_mod_cast (lt_sobolevConjugate hp0 hpn').le
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by
    simpa [q] using (sobolevConjugate_pos hp0 hpn').ne'
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp.le
  have hpt : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hpe0 : (p : ℝ≥0∞) ≠ 0 := by simpa using hp0.ne'
  -- the representative
  set g := hf.memLp.aestronglyMeasurable.mk f
  have hg : StronglyMeasurable g := hf.memLp.aestronglyMeasurable.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ.restrict U] g := hf.memLp.aestronglyMeasurable.ae_eq_mk
  have hgW : MemWkp μ U p 1 g := hf.congr_ae hfg
  have hUm : MeasurableSet (U : Set E) := U.isOpen.measurableSet
  rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hAU hfg),
    eLpNorm_congr_ae hfg, eLpNorm_congr_ae (weakFDeriv_congr_ae hfg)]
  set ρ := h / 2
  have hρ : 0 < ρ := half_pos hh
  set T := coneAverage μ g c r ρ
  have hT : StronglyMeasurable T := stronglyMeasurable_coneAverage hg c r ρ
  set a := eLpNorm g p (μ.restrict U)
  set b := eLpNorm (weakFDeriv μ U g) p (μ.restrict U)
  set M := (μ (coneBall c r ρ))⁻¹ ^ (1 / (p : ℝ))
  set K₁ := ENNReal.ofReal (ρ * (‖c‖ + r))
  set Λ := ENNReal.ofReal (2 ^ (3 * n + 1) * (‖c‖ + r) ^ (2 * n) /
    (μ.real (ball (0 : E) 1) * r ^ (2 * n)))
  set K₂ := Λ * rieszPotentialConst μ 1 p
  -- `‖g - A g‖_{Lᵖ(A)}`
  have hsub : eLpNorm (g - T) p (μ.restrict A) ≤ K₁ * b :=
    MemWkp.eLpNorm_sub_coneAverage_le μ F hgW hp1 hpt hr hρ (half_lt_self hh) hA hAU hcone
  -- the average term
  have hBU : ∀ x ∈ A, ∀ y ∈ coneBall c r ρ, x + y ∈ (U : Set E) := fun x hx y hy ↦
    hcone x hx (add_mem_finiteCone_of_mem_coneBall hρ (half_lt_self hh) hy)
  have hm : ∀ x ∈ A, ‖T x‖ₑ ≤ M * a := fun x hx ↦
    enorm_coneAverage_le hg.aestronglyMeasurable hr hρ (hBU x hx)
      (integrableOn_comp_add_of_memLp hp1 hgW.memLp
      (measure_coneBall_ne_top μ c r ρ) (hBU x hx)) hp1 hpt
  have hTp : eLpNorm T p (μ.restrict A) ≤ a + K₁ * b := by
    have hTg : T = g - (g - T) := by abel
    calc eLpNorm T p (μ.restrict A) = eLpNorm (g - (g - T)) p (μ.restrict A) := by rw [← hTg]
      _ ≤ eLpNorm g p (μ.restrict A) + eLpNorm (g - T) p (μ.restrict A) :=
          eLpNorm_sub_le hp1
      _ ≤ a + K₁ * b := add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono hAU le_rfl))
          hsub
  have hθ0 : 0 ≤ (p : ℝ≥0∞).toReal / (q : ℝ≥0∞).toReal := by positivity
  have hθ1 : (p : ℝ≥0∞).toReal / (q : ℝ≥0∞).toReal ≤ 1 :=
    div_le_one_of_le₀ (ENNReal.toReal_mono ENNReal.coe_ne_top hpq_le) (by positivity)
  have hTq : eLpNorm T q (μ.restrict A) ≤ M * a + (a + K₁ * b) := by
    refine (eLpNorm_restrict_le_of_forall_enorm_le hA hT.aestronglyMeasurable hpe0 hpt hpq_le
      hm).trans ?_
    refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hTp hθ0)).trans ?_
    exact rpow_mul_rpow_le_add _ _ hθ0 hθ1
  -- the potential term
  set G : E → ℝ≥0∞ := (U : Set E).indicator fun z ↦ ‖weakFDeriv μ U g z‖ₑ
  have hG : AEMeasurable G μ :=
    (aemeasurable_indicator_iff hUm).2
      (hgW.memLp_weakFDeriv le_rfl).aestronglyMeasurable.eNorm
  have hpot := hgW.ae_enorm_sub_coneAverage_le_rieszPotential hp1 hpt hn2 hr hh hA hAU hcone
  have hrest : eLpNorm (g - T) q (μ.restrict A) ≤ K₂ * b := by
    calc eLpNorm (g - T) q (μ.restrict A)
        ≤ eLpNorm (fun x ↦ Λ * rieszPotential μ 1 G x) q (μ.restrict A) := by
          refine eLpNorm_mono_eNorm_ae (by fun_prop) ?_
          filter_upwards [hpot] with x hx
          simp only [Pi.sub_apply, eNorm_eq_self]
          exact hx
      _ ≤ eLpNorm (fun x ↦ Λ * rieszPotential μ 1 G x) q μ :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = Λ * eLpNorm (rieszPotential μ 1 G) q μ :=
          eLpNorm_const_mul_ennreal ENNReal.ofReal_ne_top
            (measurable_rieszPotential_of_aemeasurable hG).aemeasurable hq0 ENNReal.coe_ne_top
      _ ≤ Λ * (rieszPotentialConst μ 1 p * eLpNorm G p μ) := by
          gcongr
          exact eLpNorm_rieszPotential_le one_pos (by exact_mod_cast hn2) hp hpq hG
      _ = K₂ * b := by
          rw [eLpNorm_indicator_eq_eLpNorm_restrict hUm.nullMeasurableSet,
            eLpNorm_eNorm _ (hgW.memLp_weakFDeriv le_rfl).aestronglyMeasurable, mul_assoc]
  -- conclusion
  have hgT : g = T + (g - T) := by abel
  calc eLpNorm g q (μ.restrict A) = eLpNorm (T + (g - T)) q (μ.restrict A) := by rw [← hgT]
    _ ≤ eLpNorm T q (μ.restrict A) + eLpNorm (g - T) q (μ.restrict A) :=
        eLpNorm_add_le
          (hp1.trans hpq_le)
    _ ≤ M * a + (a + K₁ * b) + K₂ * b := add_le_add hTq hrest
    _ = (M + 1) * a + (K₁ + K₂) * b := by ring
    _ ≤ (M + 1 + K₁ + K₂) * a + (M + 1 + K₁ + K₂) * b := by
        refine add_le_add (mul_le_mul' (le_self_add.trans le_self_add) le_rfl)
          (mul_le_mul' ?_ le_rfl)
        rw [add_assoc]; exact le_add_self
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
  obtain ⟨D, -, hD⟩ := exists_finset_forall_coneConditionOn (E := E) hθ
  set Cd : E → ℝ≥0∞ := fun d ↦ (μ (coneBall d (θ / 2) (h / 2)))⁻¹ ^ (1 / (p : ℝ)) + 1 +
    ENNReal.ofReal (h / 2 * (‖d‖ + θ / 2)) +
    ENNReal.ofReal (2 ^ (3 * finrank ℝ E + 1) * (‖d‖ + θ / 2) ^ (2 * finrank ℝ E) /
      (μ.real (ball (0 : E) 1) * (θ / 2) ^ (2 * finrank ℝ E))) * rieszPotentialConst μ 1 p
  refine ⟨∑ d ∈ D, Cd d, ENNReal.sum_lt_top.2 fun d _ ↦
    coneCriticalConst_lt_top μ d (half_pos hθ) hh hp hpn, fun U A f hA hAU hcone hf ↦ ?_⟩
  set B : E → Set E := fun d ↦ A ∩ {x | finiteCone x d h (θ / 2) ⊆ U}
  have hB : A ⊆ ⋃ d ∈ D, B d := fun x hx ↦ by
    obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 (hD U A h hcone hx)
    exact mem_iUnion₂.2 ⟨d, hd, hx, hxd⟩
  have hq1 : (1 : ℝ≥0∞) ≤ (sobolevConjugate (finrank ℝ E) p : ℝ≥0∞) := by
    have hp0 : (0 : ℝ≥0) < p := zero_lt_one.trans hp
    have := lt_sobolevConjugate hp0 (by exact_mod_cast hpn)
    exact_mod_cast (hp.trans this).le
  refine (eLpNorm_restrict_le_sum D B hB f hq1).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  exact eLpNorm_sobolevConjugate_restrict_le_of_forall_finiteCone_subset μ F d (half_pos hθ) hh
    hp hpn (hA.inter (isClosed_setOf_finiteCone_subset (U : Set E) d h (θ / 2)).measurableSet)
    (inter_subset_left.trans hAU) (fun x hx ↦ hx.2) hf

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
  have h₀ : eLpNorm u p (μ.restrict Ω) ≤ ‖u‖ₑ := by
    have := WkpSpace.homogeneousWkpENorm_le_enorm u (Nat.zero_le k)
    rwa [homogeneousWkpENorm_zero_order] at this
  have h₁ : eLpNorm (weakFDeriv μ Ω u) p (μ.restrict Ω) ≤ ‖u‖ₑ := by
    refine le_trans ?_ (WkpSpace.homogeneousWkpENorm_le_enorm u hk)
    rw [eLpNorm_weakFDeriv,
      homogeneousWkpENorm_of_exists ⟨_, u.memWkp.hasWeakFTaylorSeriesUpTo.of_le hk⟩]
    exact eLpNorm_mono (u.memWkp.memLp_weakIteratedFDeriv hk).aestronglyMeasurable fun x ↦
      FrobeniusMultilinear.norm_le_norm_toFrobenius _
  calc eLpNorm u (sobolevConjugate (finrank ℝ E) p) (μ.restrict Ω)
      ≤ C * (eLpNorm u p (μ.restrict Ω) + eLpNorm (weakFDeriv μ Ω u) p (μ.restrict Ω)) :=
        hmain u (u.memWkp.of_le hk)
    _ ≤ C * (‖u‖ₑ + ‖u‖ₑ) := by gcongr
    _ = 2 * C * ‖u‖ₑ := by ring

end Bundled

end PDEResLib
