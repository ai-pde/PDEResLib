import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevEmbeddingApparatus
import PDEResLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces
import PDEResLib.Toolkit.Calculus.Library.TaylorFormula

/-!
# Sobolev, Morrey and Hölder-type inequalities

* Gagliardo–Nirenberg–Sobolev: `Inequalities.gns_test` (`C¹_c(ℝᵈ)`, partial derivatives),
  the density transfer `Inequalities.eLpNorm_le_of_mem_closure_baseSet` to `W₀^{1,p}(U)`, the
  domain-independent Sobolev inequality `Inequalities.exists_eLpNorm_le_sum_weakDeriv_of_mem_WkpU0`,
  `W^{1,p}(ℝᵈ) ⊂ L^{p*}` (`memLp_sobolevConjugate_of_W1p_real`), the two-dimensional embedding
  `H¹₀ ⊂ L^q` (`exists_sobolev_embedding_H1U0_dim_two`), and the embedding on bounded Lipschitz
  domains (`Sobolev.exists_eLpNorm_le_enorm_W1p_of_hasLipschitzBoundary`);
* Morrey: `Morrey.exists_holder_bound_Wkp_euclidean`,
  `Morrey.exists_continuous_representative_of_test_approx`;
* Hölder-type inequalities: `Inequalities.abs_integral_mul_le`,
  `Inequalities.ScaleInvariant.eLpNorm_restrict_le_mul_measure_rpow`,
  `Inequalities.integral_sq_le_rpow_mul_measure_rpow`; the weak `Lᵖ` quasinorm `WeakLp.wnorm`
  with Chebyshev's inequality `WeakLp.wnorm_le_eLpNorm`;
* `L^r(ℝᵈ) ⊆ (W^{1,p}(ℝᵈ))^*` for `r = (p^*)' = dp/(dp − d + p)`:
  `Inequalities.exists_W1p_dual_functional`.

Adapted from the reference snapshot (sources cited per declaration).
-/

namespace Library

/-! ## L21: Sobolev, Morrey and Hölder-type inequalities -/
section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Inequalities

/-- The **Sobolev conjugate** `p* = np/(n − p)` of `p` in dimension `n` (meaningful for
`1 ≤ p < n`). Reference: `Inequalities.sobolevConjugate`
(`PDE/Inequalities/GagliardoNirenbergSobolev.lean`). -/
noncomputable def sobolevConjugate (n : ℕ) (p : ℝ) : ℝ := n * p / (n - p)

/-- [tbnode: ref:af5e06b195c0523c26a4058d] **Gagliardo–Nirenberg–Sobolev with partial
derivatives**: for `1 ≤ p < d` and `q = p* = dp/(d − p)` there is `C > 0` such that every
`φ ∈ C¹_c(ℝᵈ)` satisfies `‖φ‖_{L^{p*}(ℝᵈ)} ≤ C Σᵢ ‖∂ᵢφ‖_{L^p(ℝᵈ)}`.
Reference: `Inequalities.gns_test` (`PDE/Inequalities/GagliardoNirenbergSobolevWkp.lean`).
[uses: sobolevConjugate, Library.opNorm_le_sum_single] -/
theorem gns_test {d : ℕ} {p q : ℝ} (hp : 1 ≤ p) (hpd : p < d) (hq : q = sobolevConjugate d p) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      eLpNorm φ (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C *
          ∑ i, eLpNorm (fun y => fderiv ℝ φ y (Pi.single i 1)) (ENNReal.ofReal p) volume := by
  -- Adapted from reference `Inequalities.gns_test` / `gns_eLpNorm`
  -- (`PDE/Inequalities/GagliardoNirenbergSobolevWkp.lean`, `.../GagliardoNirenbergSobolev.lean`).
  subst hq
  have hp0 : 0 < p := by linarith
  have hdpos : (0 : ℝ) < d := lt_of_lt_of_le hp0 hpd.le
  have hn0 : 0 < Module.finrank ℝ (Fin d → ℝ) := by
    rw [Module.finrank_fin_fun]; exact_mod_cast hdpos
  have hq0 : 0 < sobolevConjugate d p := by
    unfold sobolevConjugate
    exact div_pos (mul_pos hdpos hp0) (by linarith)
  have hp1 : (1 : NNReal) ≤ p.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hp0.le]; simpa using hp
  have hp' : (((sobolevConjugate d p).toNNReal : NNReal) : ℝ)⁻¹ =
      ((p.toNNReal : NNReal) : ℝ)⁻¹ - (Module.finrank ℝ (Fin d → ℝ) : ℝ)⁻¹ := by
    rw [Real.coe_toNNReal _ hq0.le, Real.coe_toNNReal _ hp0.le, Module.finrank_fin_fun]
    unfold sobolevConjugate
    have hnp : (0 : ℝ) < d - p := by linarith
    field_simp
  set K : NNReal := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Fin d → ℝ)) p.toNNReal with hK
  refine ⟨(K : ℝ) + 1, by positivity, fun φ hφ hφc => ?_⟩
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure (Fin d → ℝ)) hφ hφc hp1 hn0 hp'
  have hcont : ∀ i : Fin d, Continuous fun y => fderiv ℝ φ y (Pi.single i 1) :=
    fun i => (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hop : ∀ L : (Fin d → ℝ) →L[ℝ] ℝ, ‖L‖ ≤ ∑ i, |L (Pi.single i 1)| := by
    intro L
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg _)
      fun w => ?_
    have hexp : L w = ∑ i, w i * L (Pi.single i 1) := by
      conv_lhs => rw [show w = ∑ i : Fin d, w i • Pi.single i (1 : ℝ) from by
        ext j; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
    rw [hexp, Real.norm_eq_abs]
    calc |∑ i, w i * L (Pi.single i 1)| ≤ ∑ i, |w i * L (Pi.single i 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |L (Pi.single i 1)| * ‖w‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have := norm_le_pi_norm w i
          simpa [Real.norm_eq_abs] using this
      _ = (∑ i, |L (Pi.single i 1)|) * ‖w‖ := by rw [Finset.sum_mul]
  have hp1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hfd : eLpNorm (fderiv ℝ φ) (ENNReal.ofReal p) volume ≤
      ∑ i, eLpNorm (fun y => fderiv ℝ φ y (Pi.single i 1)) (ENNReal.ofReal p) volume := by
    calc eLpNorm (fderiv ℝ φ) (ENNReal.ofReal p) volume
        = eLpNorm (fun y => ‖fderiv ℝ φ y‖) (ENNReal.ofReal p) volume :=
          (eLpNorm_norm _ (measurable_fderiv ℝ φ).aestronglyMeasurable).symm
      _ ≤ eLpNorm (∑ i, fun y => |fderiv ℝ φ y (Pi.single i 1)|) (ENNReal.ofReal p) volume := by
          refine eLpNorm_mono (measurable_fderiv ℝ φ).norm.aestronglyMeasurable fun y => ?_
          rw [Finset.sum_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm,
            abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
          exact hop _
      _ ≤ ∑ i, eLpNorm (fun y => |fderiv ℝ φ y (Pi.single i 1)|) (ENNReal.ofReal p) volume :=
          eLpNorm_sum_le hp1'
      _ = ∑ i, eLpNorm (fun y => fderiv ℝ φ y (Pi.single i 1)) (ENNReal.ofReal p) volume := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have : (fun y => |fderiv ℝ φ y (Pi.single i 1)|)
              = fun y => ‖fderiv ℝ φ y (Pi.single i 1)‖ := by
            funext y; simp [Real.norm_eq_abs]
          rw [this, eLpNorm_norm _ (hcont i).aestronglyMeasurable]
  have hKle : (K : ℝ≥0∞) ≤ ENNReal.ofReal ((K : ℝ) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc eLpNorm φ (ENNReal.ofReal (sobolevConjugate d p)) volume
      = eLpNorm φ (((sobolevConjugate d p).toNNReal : NNReal) : ℝ≥0∞) volume := rfl
    _ ≤ (K : ℝ≥0∞) * eLpNorm (fderiv ℝ φ) ((p.toNNReal : NNReal) : ℝ≥0∞) volume := h
    _ ≤ ENNReal.ofReal ((K : ℝ) + 1) *
          ∑ i, eLpNorm (fun y => fderiv ℝ φ y (Pi.single i 1)) (ENNReal.ofReal p) volume :=
        mul_le_mul' hKle hfd

/-- [tbnode: ref:01bb3da12cbae6fa463f30d2] **Density transfer to `W₀^{1,p}(U)`**: let `U ⊆ ℝᵈ`
be open, `p ≥ 1`, `q ∈ [0,∞]`, `C ∈ ℝ`. Suppose every `f ∈ W^{1,p}(U)` represented a.e. on `U` by
a test function `φ ∈ C_c^∞(U)` satisfies `‖φ‖_{L^q(U)} ≤ C Σᵢ ‖∂ᵢf‖_{L^p(U)}`. Then every `u` in
the `W^{1,p}`-closure of the test functions (i.e. `u ∈ W₀^{1,p}(U)`) satisfies
`‖u‖_{L^q(U)} ≤ C Σᵢ ‖∂ᵢu‖_{L^p(U)}`.
Reference: `Inequalities.eLpNorm_le_of_mem_closure_baseSet`
(`PDE/Inequalities/GagliardoNirenbergSobolevWkp.lean`).
[uses: Library.WkpU.tendsto_iff_all_derivELpNorm] -/
theorem eLpNorm_le_of_mem_closure_baseSet {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ≥0∞} {C : ℝ}
    (hC : ∀ f : WkpU d 1 p U hU, ∀ φ ∈ Cc_inftyU d U, ⇑f =ᵐ[μU d U] φ →
      eLpNorm φ q (μU d U) ≤ ENNReal.ofReal C *
        ∑ i, eLpNorm (WkpU.weakDeriv f 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) p (μU d U))
    {u : WkpU d 1 p U hU} (hu : u ∈ closure (WkpU0.baseSet d 1 p U hU)) :
    eLpNorm (u : (Fin d → ℝ) → ℝ) q (μU d U) ≤ ENNReal.ofReal C *
      ∑ i, eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) p (μU d U) := by
  -- Adapted from reference `Inequalities.eLpNorm_le_of_mem_closure_baseSet`
  -- (`PDE/Inequalities/GagliardoNirenbergSobolevWkp.lean`).
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  obtain ⟨f, hfb, hflim⟩ := mem_closure_iff_seq_limit.mp hu
  choose φ hφ hfφ using hfb
  -- `‖f_j − g‖_p → 0` implies `‖f_j‖_p → ‖g‖_p`
  have hconv : ∀ {F : ℕ → (Fin d → ℝ) → ℝ} {G : (Fin d → ℝ) → ℝ},
      (∀ j, AEStronglyMeasurable (F j) (μU d U)) → AEStronglyMeasurable G (μU d U) →
      eLpNorm G p (μU d U) ≠ ⊤ →
      Tendsto (fun j => eLpNorm (fun x => F j x - G x) p (μU d U)) atTop (𝓝 0) →
      Tendsto (fun j => eLpNorm (F j) p (μU d U)) atTop (𝓝 (eLpNorm G p (μU d U))) := by
    intro F G hF hG hGp h
    have hup : ∀ j, eLpNorm (F j) p (μU d U) ≤
        eLpNorm (fun x => F j x - G x) p (μU d U) + eLpNorm G p (μU d U) := by
      intro j
      have := eLpNorm_add_le (μ := μU d U) (f := F j - G) (g := G) hp1
      rwa [sub_add_cancel] at this
    have hlow : ∀ j, eLpNorm G p (μU d U) - eLpNorm (fun x => F j x - G x) p (μU d U) ≤
        eLpNorm (F j) p (μU d U) := by
      intro j
      rw [tsub_le_iff_right]
      have := eLpNorm_add_le (μ := μU d U) (f := F j) (g := G - F j) hp1
      rw [add_sub_cancel, eLpNorm_sub_comm] at this
      exact this
    have h1 : Tendsto (fun j => eLpNorm G p (μU d U) - eLpNorm (fun x => F j x - G x) p (μU d U))
        atTop (𝓝 (eLpNorm G p (μU d U))) := by
      have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := eLpNorm G p (μU d U))) h (Or.inl hGp)
      simpa using this
    have h2 : Tendsto (fun j => eLpNorm (fun x => F j x - G x) p (μU d U) + eLpNorm G p (μU d U))
        atTop (𝓝 (eLpNorm G p (μU d U))) := by
      have := h.add (tendsto_const_nhds (x := eLpNorm G p (μU d U)))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 hlow hup
  have hLp : Tendsto (fun j => eLpNorm (fun x => φ j x - (u : (Fin d → ℝ) → ℝ) x) p (μU d U))
      atTop (𝓝 0) := by
    refine (Sobolev.tendsto_eLpNorm_sub_of_tendsto hflim).congr fun j => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [hfφ j] with x hx
    simp only [hx]
  have hD : ∀ i : Fin d, Tendsto
      (fun j => eLpNorm (WkpU.weakDeriv (f j) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) p (μU d U))
      atTop (𝓝 (eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) p
        (μU d U))) := fun i =>
    hconv (fun j => (WkpU.weakDeriv_memLp (f j) 1 le_rfl _).aestronglyMeasurable)
      (WkpU.weakDeriv_memLp u 1 le_rfl _).aestronglyMeasurable (WkpU.weakDeriv_memLp u 1 le_rfl _).eLpNorm_ne_top
      (Sobolev.tendsto_eLpNorm_weakDeriv_sub_of_tendsto hflim i)
  have hmeas : ∀ j, AEStronglyMeasurable (φ j) (μU d U) :=
    fun j => (hφ j).2.2.continuous.aestronglyMeasurable
  have hTIM : TendstoInMeasure (μU d U) φ atTop (u : (Fin d → ℝ) → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 hLp
  obtain ⟨ns, hns, hae⟩ := hTIM.exists_seq_tendsto_ae
  have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := q) (fun j => hmeas (ns j))
    (u : (Fin d → ℝ) → ℝ) (aestronglyMeasurable_of_tendsto_ae atTop (fun j => hmeas (ns j)) hae) hae
  refine hlim.trans ?_
  have hsum : Tendsto (fun j => ENNReal.ofReal C * ∑ i,
      eLpNorm (WkpU.weakDeriv (f (ns j)) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) p (μU d U))
      atTop (𝓝 (ENNReal.ofReal C * ∑ i,
        eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) p (μU d U))) :=
    ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun i _ => (hD i).comp hns.tendsto_atTop)
      (Or.inr ENNReal.ofReal_ne_top)
  rw [← hsum.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun j =>
    hC (f (ns j)) (φ (ns j)) (hφ (ns j)) (hfφ (ns j)))

/-- **Sobolev inequality on `W₀^{1,p}(U)` with a domain-independent constant**: for
`1 ≤ p < d` there is `C > 0`, depending only on `d` and `p`, such that for **every** open
`U ⊆ ℝᵈ` and every `u ∈ W₀^{1,p}(U)`, `‖u‖_{L^{p*}(U)} ≤ C Σᵢ ‖∂ᵢu‖_{L^p(U)}`,
`p* = dp/(d − p)`.
Reuse: this is the standard Sobolev inequality on `W₀^{1,p}` (`H¹₀ ⊂ L^{2*}` for `p = 2`),
the input of every Stampacchia/De Giorgi/Moser iteration and of `L^{2*}` estimates for
Dirichlet problems; its constant is independent of `U`, which the stated bound records.
[uses: gns_test, eLpNorm_le_of_mem_closure_baseSet, Library.Sobolev.weakDeriv_testElem_ae] -/
theorem exists_eLpNorm_le_sum_weakDeriv_of_mem_WkpU0 {d : ℕ+} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) (hpd : p.toReal < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Fin d → ℝ)) (hU : IsOpen U) (u : WkpU d 1 p U hU),
      u ∈ WkpU0 d 1 p U hU →
        eLpNorm (u : (Fin d → ℝ) → ℝ) (ENNReal.ofReal (sobolevConjugate d p.toReal)) (μU d U) ≤
          ENNReal.ofReal C *
            ∑ i, eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) p
              (μU d U) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hpR : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpt hp1; simpa using this
  obtain ⟨C, hC0, hC⟩ := gns_test (d := (d : ℕ)) hpR hpd rfl
  refine ⟨C, hC0, fun U hU u hu => ?_⟩
  refine eLpNorm_le_of_mem_closure_baseSet (fun f φ hφ hfφ => ?_) hu
  have hfeq : f = Sobolev.testElem p hφ :=
    Sobolev.WkpU.ext_ae (hfφ.trans (Sobolev.testElem_coe p hφ).symm)
  subst hfeq
  have hφ1 : ContDiff ℝ 1 φ := hφ.2.2.of_le (by exact_mod_cast le_top)
  have h := hC φ hφ1 hφ.1
  rw [ENNReal.ofReal_toReal hpt] at h
  calc eLpNorm φ (ENNReal.ofReal (sobolevConjugate d p.toReal)) (μU d U)
      ≤ eLpNorm φ (ENNReal.ofReal (sobolevConjugate d p.toReal)) volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ _ := h
    _ = ENNReal.ofReal C * ∑ i, eLpNorm (WkpU.weakDeriv (Sobolev.testElem (hU := hU) p hφ) 1
          le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) p (μU d U) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [eLpNorm_congr_ae (Sobolev.weakDeriv_testElem_ae p hφ i)]
        unfold μU
        have hm : AEStronglyMeasurable (fun x => fderiv ℝ φ x (Pi.single i 1))
            (volume : Measure (Fin d → ℝ)) :=
          (hφ.2.2.continuous_fderiv (by simp)).clm_apply continuous_const |>.aestronglyMeasurable
        refine (eLpNorm_restrict_eq_of_support_subset hm ?_).symm
        exact (subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ _).trans hφ.2.1)

/-- [tbnode: ref:b97d3ed5841e09e9e60cddb0] **Hölder's inequality for the integral of a product**:
on any measure space `(α, μ)`, for Hölder conjugate exponents `p, q ∈ [1,∞]` and real
`f ∈ L^p(μ)`, `g ∈ L^q(μ)`, `|∫ f g dμ| ≤ ‖f‖_{L^p(μ)} ‖g‖_{L^q(μ)}`.
Reference: `Inequalities.abs_integral_mul_le` (`PDE/Inequalities/HolderSobolevPairing.lean`). -/
theorem abs_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] {f g : α → ℝ} (hf : MemLp f p μ) (hg : MemLp g q μ) :
    |∫ x, f x * g x ∂μ| ≤ (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := by
  have h1 : ‖∫ x, f x * g x ∂μ‖ ≤ (∫⁻ x, ENNReal.ofReal ‖f x * g x‖ ∂μ).toReal :=
    norm_integral_le_lintegral_norm _
  simp_rw [ofReal_norm] at h1
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have hm : AEStronglyMeasurable (fun x => f x * g x) μ :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  rw [← eLpNorm_one_eq_lintegral_eNorm hm, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) ?_
  have h := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) hf.aestronglyMeasurable hg.aestronglyMeasurable
  exact h

end Inequalities

namespace WeakLp

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]

/-- The **weak `Lᵖ` quasinorm** `‖F‖_{WL^p(μ)} = sup_{λ>0} λ · μ{‖F‖ > λ}^{1/p}` (in `ℝ≥0∞`).
Encoding: a supremum over real levels `λ > 0` with strict superlevel sets, so a bound
`wnorm F p μ ≤ B` unfolds to Chebyshev-type bounds `λ μ{‖F‖ > λ}^{1/p} ≤ B` at each level.
Mathlib has no weak-`Lᵖ` quasinorm at this commit.
Reference: `WeakLp.wnorm` (`PDE/Background/HarmonicAnalysis/WeakLpNorm.lean`). -/
noncomputable def wnorm (F : α → E) (p : ℝ) (μ : Measure α) : ℝ≥0∞ :=
  ⨆ (l : ℝ) (_ : 0 < l), ENNReal.ofReal l * μ {x | l < ‖F x‖} ^ (1 / p)

end WeakLp

namespace Morrey

/-- [tbnode: ref:69af8b6b5380dc802388d5dd] **Continuous representative of `W^{1,p}(ℝᵈ)`
functions, `p > d`**: for finite `p ≥ 1` with `p > d` and `u ∈ W^{1,p}(ℝᵈ)` there are test
functions `φⱼ ∈ C_c^∞(ℝᵈ)` representing Sobolev elements `fⱼ` with `fⱼ → u` in `W^{1,p}`, and a
continuous `ũ` with `ũ = u` a.e., such that `φⱼ → ũ` uniformly on `ℝᵈ`.
Reference: `Morrey.exists_continuous_representative_of_test_approx`
(`PDE/Inequalities/MorreyLocalEstimateWkp.lean`).
[uses: exists_holder_bound_Wkp_euclidean] -/
theorem exists_continuous_representative_of_test_approx {d : ℕ+} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (d : ℝ) < p.toReal) (u : WkpU d 1 p Set.univ isOpen_univ) :
    ∃ (ũ : (Fin d → ℝ) → ℝ) (f : ℕ → WkpU d 1 p Set.univ isOpen_univ)
      (φ : ℕ → (Fin d → ℝ) → ℝ),
      Continuous ũ ∧ ũ =ᵐ[μU d Set.univ] (u : (Fin d → ℝ) → ℝ) ∧ (∀ j, φ j ∈ Cc_infty d) ∧
      (∀ j, ⇑(f j) =ᵐ[μU d Set.univ] φ j) ∧ Tendsto f atTop (𝓝 u) ∧
      TendstoUniformly φ ũ atTop := by
  have hpt : p ≠ ⊤ := by
    intro h; rw [h, ENNReal.toReal_top] at hp
    exact absurd hp (not_lt.mpr (Nat.cast_nonneg _))
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  -- approximating test functions
  have hu : u ∈ closure (WkpU0.baseSet d 1 p Set.univ isOpen_univ) := Sobolev.mem_WkpU0_univ hpt u
  obtain ⟨f, hfb, hflim⟩ := mem_closure_iff_seq_limit.mp hu
  choose φ hφ hfφ using hfb
  -- the sup bound for differences
  obtain ⟨C, hC0, hC⟩ := exists_abs_le_norm_of_ae_eq_test (d := d) hp
  have hdiff : ∀ j k x, |φ j x - φ k x| ≤ C * ‖f j - f k‖ := by
    intro j k x
    have hmem : φ j - φ k ∈ Cc_infty d := Submodule.sub_mem _ (hφ j) (hφ k)
    have hae : ⇑(f j - f k) =ᵐ[μU d Set.univ] (φ j - φ k) := by
      filter_upwards [Sobolev.WkpU.coeFn_sub' (f j) (f k), hfφ j, hfφ k] with y h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    exact hC (f j - f k) (φ j - φ k) hmem hae x
  -- uniform Cauchy
  have hcauchy : UniformCauchySeqOn φ atTop Set.univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hflim.cauchySeq (ε / (C + 1))
      (div_pos hε (by linarith))
    refine ⟨N, fun m hm n hn x _ => ?_⟩
    rw [Real.dist_eq]
    calc |φ m x - φ n x| ≤ C * ‖f m - f n‖ := hdiff m n x
      _ ≤ C * (ε / (C + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC0
          have h := hN m hm n hn
          rw [dist_eq_norm] at h
          exact h.le
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  -- pointwise limits
  have hpw : ∀ x, ∃ l : ℝ, Tendsto (fun j => φ j x) atTop (𝓝 l) := by
    intro x
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hcauchy ε hε
    exact ⟨N, fun m hm n hn => hN m hm n hn x (mem_univ x)⟩
  choose ũ hũ using hpw
  have hunif : TendstoUniformly φ ũ atTop :=
    tendstoUniformlyOn_univ.mp (hcauchy.tendstoUniformlyOn_of_tendsto fun x _ => hũ x)
  have hcont : Continuous ũ :=
    hunif.continuous (Eventually.of_forall fun j => (hφ j).2.2.continuous).frequently
  -- a.e. identification: an a.e. convergent subsequence of the `Lᵖ`-convergent `φ_j`
  have hLp : Tendsto (fun j => eLpNorm (fun x => φ j x - (u : (Fin d → ℝ) → ℝ) x) p
      (μU d Set.univ)) atTop (𝓝 0) := by
    refine (Sobolev.tendsto_eLpNorm_sub_of_tendsto hflim).congr fun j => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [hfφ j] with x hx
    simp only [hx]
  have hTIM : TendstoInMeasure (μU d Set.univ) φ atTop (u : (Fin d → ℝ) → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 hLp
  obtain ⟨ns, hns, hae⟩ := hTIM.exists_seq_tendsto_ae
  have hae' : ũ =ᵐ[μU d Set.univ] (u : (Fin d → ℝ) → ℝ) := by
    filter_upwards [hae] with x hx
    exact tendsto_nhds_unique ((hũ x).comp hns.tendsto_atTop) hx
  exact ⟨ũ, f, φ, hcont, hae', hφ, hfφ, hflim, hunif⟩

end Morrey

namespace Sobolev

open GeneralizedDivergenceStandalone Bornology

end Sobolev
end

end Library

/-! ### Morrey: `W^{1,p} ↪ L^∞` on bounded Lipschitz domains for `d < p < ∞` -/

namespace Library

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace Sobolev

open GeneralizedDivergenceStandalone Bornology

end Sobolev
end

section
open MeasureTheory Set Bornology
open scoped ENNReal

namespace Inequalities

end Inequalities

end

section
open MeasureTheory Set HolderSpace
open scoped ENNReal

namespace Morrey

end Morrey

end

end Library

namespace Library

section
open MeasureTheory Set
open scoped ENNReal

namespace Inequalities

end Inequalities

end

end Library

/-! ### Hardy's inequality on `ℝᵈ`, `d ≥ 3` -/

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Inequalities

end Inequalities

end Library

namespace Library

/-! ### Morrey: the Hölder bound on cone-condition domains and on bounded Lipschitz domains -/

section
open MeasureTheory Set Filter Topology Metric Bornology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

end Library

namespace Library

section

open MeasureTheory Filter Topology
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

end

section

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal

namespace Inequalities

end Inequalities

namespace Morrey

end Morrey

end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Inequalities

end Inequalities

end

end Library

namespace Library

section
open MeasureTheory
open scoped ENNReal

namespace Inequalities

/-- [tbnode: ref:4dcff65c433744a4a724b234] **Cauchy–Schwarz for integrals**: on any measure space
`(α, μ)`, for `f, g ∈ L²(μ)`, `|∫ f g dμ| ≤ ‖f‖_{L²(μ)} ‖g‖_{L²(μ)}` (norms as
`(eLpNorm · 2 μ).toReal`); the node is the case `μ = ` Lebesgue measure on `ℝᵈ`.
The `p = q = 2` case of Hölder's inequality `Library.Inequalities.abs_integral_mul_le`.
Reference: `Sobolev.abs_integral_mul_le_l2norm` (`PDE/Regularity/Elliptic/SemilinearH2WholeSpace.lean`,
lines 297–309; `l2norm g = (eLpNorm g 2 μ).toReal`).
[uses: Library.Inequalities.abs_integral_mul_le] -/
theorem abs_integral_mul_le_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal :=
  abs_integral_mul_le hf hg

end Inequalities

end

end Library

namespace Library

section
open MeasureTheory
open scoped ENNReal

namespace Inequalities

end Inequalities

end

end Library

namespace Library

section
open MeasureTheory Set Filter

end

end Library

namespace Library

namespace Inequalities

end Inequalities

section
open MeasureTheory

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Module
open scoped ENNReal NNReal

namespace Inequalities

end Inequalities

end

end Library

namespace Library

open MeasureTheory
open scoped ENNReal NNReal

namespace Sobolev

end Sobolev

end Library

namespace Library

section
open MeasureTheory Function Set
open scoped ENNReal

namespace Inequalities

end Inequalities

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Inequalities

end Inequalities

end

end Library

namespace Library

open MeasureTheory
open scoped ENNReal

namespace Sobolev

end Sobolev

end Library
