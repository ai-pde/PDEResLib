import PDE.Inequalities.GagliardoNirenbergSobolev
import PDE.Inequalities.MorreyInequalityWkp
import PDE.FunctionSpaces.SobolevSpace.ContDiffCompactSupportWkp

/-!
# The Gagliardo–Nirenberg–Sobolev inequality in `W^{1,p}(ℝᵈ)` and `W₀^{1,p}(U)`

Extension of the `C¹_c` Gagliardo–Nirenberg–Sobolev inequality
(`PDE/Inequalities/GagliardoNirenbergSobolev.lean`) to Sobolev functions by density
(`pde_latex/PDE/FunctionSpaces/SobolevSpace/SobolevInequalities.tex`). On `ℝᵈ = Fin d → ℝ` the gradient is
measured through the partial derivatives: for `1 ≤ p < d` and `p* = dp/(d−p)`,

* `Inequalities.gns_test` — `‖φ‖_{L^{p*}} ≤ C ∑ᵢ ‖∂ᵢφ‖_{L^p}` for `φ ∈ C¹_c(ℝᵈ)` (from the
  `C¹_c` inequality and `‖Dφ(x)‖ ≤ ∑ᵢ |∂ᵢφ(x)|`, `Inequalities.opNorm_le_sum_abs`);
* `Inequalities.eLpNorm_le_sum_of_forall_contDiff` — any bound
  `‖φ‖_{L^q} ≤ C ‖Dφ‖_{L^p}` valid for all `φ ∈ C¹_c(ℝᵈ)` extends to
  `‖u‖_{L^q} ≤ C ∑ᵢ ‖∂ᵢu‖_{L^p}` for all `u ∈ W^{1,p}(ℝᵈ)` (`1 ≤ p < ∞`), `∂ᵢu` the weak
  derivatives; conversely `Inequalities.eLpNorm_le_fderiv_of_forall_Wkp` restricts a bound assumed
  on `W^{1,r}(ℝᵈ)` to `C¹_c` functions (with `‖Dφ‖` and constant `d C`);
* `Inequalities.gns_Wkp` — `‖u‖_{L^{p*}} ≤ C ∑ᵢ ‖∂ᵢu‖_{L^p}` for every `u ∈ W^{1,p}(ℝᵈ)`;
* `Inequalities.gns_WkpU0` — for bounded open `U` and `0 < q ≤ p*`, the Poincaré–Sobolev bound
  `‖u‖_{L^q(U)} ≤ C ∑ᵢ ‖∂ᵢu‖_{L^p(U)}` for every `u ∈ W₀^{1,p}(U)`.

**Density argument** (`Inequalities.eLpNorm_le_of_mem_closure_baseSet`). `W₀^{1,p}(U)` is the
closure of the classes of test functions `C_c^∞(U)`; `W^{1,p}(ℝᵈ) = W₀^{1,p}(ℝᵈ)`
(`Sobolev.mem_Wkp0`). Given `u` in the closure, pick test elements `f_j → u` in `W^{1,p}`; then
`f_j → u` in `L^p`, so a subsequence converges a.e., and the weak derivatives converge in `L^p`.
The bound for the test functions passes to the limit by lower semicontinuity of the `L^q` norm
under a.e. convergence (`eLpNorm_lim_le_liminf_eLpNorm`) and continuity of the `L^p` norms
(`Inequalities.tendsto_eLpNorm_of_tendsto_sub`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Inequalities

/-! ## Operator norm versus partial derivatives on `Fin d → ℝ` -/

/-- For a linear functional `L` on `ℝᵈ` (sup norm), `‖L‖ ≤ ∑ᵢ |L eᵢ|`. -/
theorem opNorm_le_sum_abs {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i, |L (Pi.single i 1)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
    fun w ↦ ?_
  have hexp : L w = ∑ i, w i * L (Pi.single i 1) := by
    conv_lhs => rw [show w = ∑ i : Fin d, w i • Pi.single i (1 : ℝ) from by
      ext j; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  rw [hexp, Real.norm_eq_abs]
  calc |∑ i, w i * L (Pi.single i 1)| ≤ ∑ i, |w i * L (Pi.single i 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |L (Pi.single i 1)| * ‖w‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have := norm_le_pi_norm w i
        simpa [Real.norm_eq_abs] using this
    _ = (∑ i, |L (Pi.single i 1)|) * ‖w‖ := by rw [Finset.sum_mul]

/-- `‖Dφ‖_{L^p} ≤ ∑ᵢ ‖∂ᵢφ‖_{L^p}` for `C¹` functions on `ℝᵈ` (`p ≥ 1`). -/
theorem eLpNorm_fderiv_le_sum {d : ℕ} {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure (Fin d → ℝ)) :
    eLpNorm (fderiv ℝ φ) p μ ≤ ∑ i, eLpNorm (fun y ↦ fderiv ℝ φ y (Pi.single i 1)) p μ := by
  have hcont : ∀ i : Fin d, Continuous fun y ↦ fderiv ℝ φ y (Pi.single i 1) :=
    fun i ↦ (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  calc eLpNorm (fderiv ℝ φ) p μ
      = eLpNorm (fun y ↦ ‖fderiv ℝ φ y‖) p μ := (eLpNorm_norm _ (by fun_prop)).symm
    _ ≤ eLpNorm (∑ i, fun y ↦ |fderiv ℝ φ y (Pi.single i 1)|) p μ := by
        refine eLpNorm_mono (by fun_prop) fun y ↦ ?_
        rw [Finset.sum_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm,
          abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)]
        exact opNorm_le_sum_abs _
    _ ≤ ∑ i, eLpNorm (fun y ↦ |fderiv ℝ φ y (Pi.single i 1)|) p μ :=
        eLpNorm_sum_le hp
    _ = ∑ i, eLpNorm (fun y ↦ fderiv ℝ φ y (Pi.single i 1)) p μ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have : (fun y ↦ |fderiv ℝ φ y (Pi.single i 1)|)
            = fun y ↦ ‖fderiv ℝ φ y (Pi.single i 1)‖ := by
          funext y; simp [Real.norm_eq_abs]
        rw [this, eLpNorm_norm _ (by fun_prop)]

/-- `∑ᵢ ‖∂ᵢφ‖_{L^r} ≤ d ‖Dφ‖_{L^r}` on `ℝᵈ` (each `|∂ᵢφ(x)| ≤ ‖Dφ(x)‖`). -/
theorem sum_eLpNorm_partial_le {d : ℕ} (φ : (Fin d → ℝ) → ℝ) (r : ℝ≥0∞)
    (μ : Measure (Fin d → ℝ)) :
    ∑ i, eLpNorm (fun y ↦ fderiv ℝ φ y (Pi.single i 1)) r μ ≤ d * eLpNorm (fderiv ℝ φ) r μ := by
  have h : ∀ i : Fin d, eLpNorm (fun y ↦ fderiv ℝ φ y (Pi.single i 1)) r μ
      ≤ eLpNorm (fderiv ℝ φ) r μ := by
    intro i
    refine eLpNorm_mono (by fun_prop) fun y ↦ ?_
    calc ‖fderiv ℝ φ y (Pi.single i 1)‖
        ≤ ‖fderiv ℝ φ y‖ * ‖(Pi.single i 1 : Fin d → ℝ)‖ := (fderiv ℝ φ y).le_opNorm _
      _ = ‖fderiv ℝ φ y‖ := by rw [Pi.norm_single, norm_one, mul_one]
  calc ∑ i, eLpNorm (fun y ↦ fderiv ℝ φ y (Pi.single i 1)) r μ
      ≤ ∑ _i : Fin d, eLpNorm (fderiv ℝ φ) r μ := Finset.sum_le_sum fun i _ ↦ h i
    _ = d * eLpNorm (fderiv ℝ φ) r μ := by
      simp [Finset.sum_const, Finset.card_univ]

/-! ## GNS for `C¹_c` functions on `Fin d → ℝ`, gradient by partial derivatives -/

/-- **GNS on `ℝᵈ` with partial derivatives**: for `1 ≤ p < d` and `q = p*` there is `C > 0` with
`‖φ‖_{L^{p*}} ≤ C ∑ᵢ ‖∂ᵢφ‖_{L^p}` for all `φ ∈ C¹_c(ℝᵈ)`. -/
theorem gns_test {d : ℕ} {p q : ℝ} (hp : 1 ≤ p) (hpd : p < d) (hq : q = sobolevConjugate d p) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      eLpNorm φ (ENNReal.ofReal q) volume
        ≤ ENNReal.ofReal C
          * ∑ i, eLpNorm (fun y ↦ fderiv ℝ φ y (Pi.single i 1)) (ENNReal.ofReal p) volume := by
  subst hq
  obtain ⟨C, hC, h⟩ := gns_eLpNorm (E := Fin d → ℝ) volume hp (by rwa [Module.finrank_fin_fun])
    (by rw [Module.finrank_fin_fun])
  refine ⟨C, hC, fun φ hφ h2φ ↦ ?_⟩
  refine (h φ hφ h2φ).trans ?_
  gcongr
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  exact eLpNorm_fderiv_le_sum hφ hp1 volume

/-- **Poincaré–Sobolev on a bounded set, with partial derivatives**: for `1 ≤ p < d`,
`0 < q ≤ p*` and bounded `U`, there is `C > 0` with `‖φ‖_{L^q} ≤ C ∑ᵢ ‖∂ᵢφ‖_{L^p}` for all `C¹`
functions `φ` supported in `U`. -/
theorem gns_test_bounded {d : ℕ} {U : Set (Fin d → ℝ)} (hUb : Bornology.IsBounded U) {p q : ℝ}
    (hp : 1 ≤ p) (hpd : p < d) (hq0 : 0 < q) (hq : q ≤ sobolevConjugate d p) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ U →
      eLpNorm φ (ENNReal.ofReal q) volume
        ≤ ENNReal.ofReal C
          * ∑ i, eLpNorm (fun y ↦ fderiv ℝ φ y (Pi.single i 1)) (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, h⟩ := gns_le_eLpNorm (E := Fin d → ℝ) volume hUb hp
    (by rwa [Module.finrank_fin_fun]) hq0 (by rwa [Module.finrank_fin_fun])
  refine ⟨C, hC, fun φ hφ hsupp ↦ ?_⟩
  refine (h φ hφ (subset_tsupport φ |>.trans hsupp)).trans ?_
  gcongr
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  exact eLpNorm_fderiv_le_sum hφ hp1 volume

/-! ## Convergence of `L^p` norms -/

/-- If `‖f_j − g‖_p → 0` then `‖f_j‖_p → ‖g‖_p` (`p ≥ 1`, `‖g‖_p < ∞`). -/
theorem tendsto_eLpNorm_of_tendsto_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ j, AEStronglyMeasurable (f j) μ) (hg : AEStronglyMeasurable g μ)
    (hgp : eLpNorm g p μ ≠ ⊤)
    (h : Tendsto (fun j ↦ eLpNorm (f j - g) p μ) atTop (𝓝 0)) :
    Tendsto (fun j ↦ eLpNorm (f j) p μ) atTop (𝓝 (eLpNorm g p μ)) := by
  have hup : ∀ j, eLpNorm (f j) p μ ≤ eLpNorm (f j - g) p μ + eLpNorm g p μ := by
    intro j
    have := eLpNorm_add_le (μ := μ) (f := f j - g) (g := g) hp
    rwa [sub_add_cancel] at this
  have hlow : ∀ j, eLpNorm g p μ - eLpNorm (f j - g) p μ ≤ eLpNorm (f j) p μ := by
    intro j
    rw [tsub_le_iff_right]
    have := eLpNorm_add_le (μ := μ) (f := f j) (g := g - f j) hp
    rwa [add_sub_cancel, eLpNorm_sub_comm] at this
  have h1 : Tendsto (fun j ↦ eLpNorm g p μ - eLpNorm (f j - g) p μ) atTop
      (𝓝 (eLpNorm g p μ)) := by
    have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := eLpNorm g p μ)) h (Or.inl hgp)
    simpa using this
  have h2 : Tendsto (fun j ↦ eLpNorm (f j - g) p μ + eLpNorm g p μ) atTop
      (𝓝 (eLpNorm g p μ)) := by
    have := h.add (tendsto_const_nhds (x := eLpNorm g p μ))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 hlow hup

/-! ## Density transfer in `W^{1,p}(U)` -/

variable {d : ℕ+}

/-- The `L^p` norm of the weak derivative of `f − g` is the `L^p` norm of the difference of the
weak derivatives. -/
theorem derivELpNorm_sub_eq {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f g : WkpU d 1 p U hU) (i : Fin d) :
    WkpU.derivELpNorm (f - g) 1 (fun _ ↦ i)
      = eLpNorm ((WkpU.weakDeriv f 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ)
          - (WkpU.weakDeriv g 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ)) p (μU d U) := by
  have h1le : ((1 : ℕ+) : ℕ) ≤ 1 := le_rfl
  have h : WkpU.derivELpNorm (f - g) 1 (fun _ ↦ i)
      = ENNReal.ofReal ‖WkpU.derivtoLp f 1 h1le (fun _ ↦ i)
          - WkpU.derivtoLp g 1 h1le (fun _ ↦ i)‖ :=
    WkpU.derivELpNorm_sub_eq_derivtoLp_norm f g 1 h1le (fun _ ↦ i)
  rw [h, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (WkpU.derivtoLp f 1 h1le (fun _ ↦ i))
      (WkpU.derivtoLp g 1 h1le (fun _ ↦ i)),
    (WkpU.weakDeriv_memLp f 1 h1le (fun _ ↦ i)).coeFn_toLp,
    (WkpU.weakDeriv_memLp g 1 h1le (fun _ ↦ i)).coeFn_toLp] with x h1 h2 h3
  have e2 : (WkpU.derivtoLp f 1 h1le (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x
      = (WkpU.weakDeriv f 1 h1le (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x := h2
  have e3 : (WkpU.derivtoLp g 1 h1le (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x
      = (WkpU.weakDeriv g 1 h1le (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x := h3
  rw [h1, Pi.sub_apply, Pi.sub_apply, e2, e3]

/-- **Density transfer.** If every Sobolev element `f ∈ W^{1,p}(U)` represented by a test
function `φ ∈ C_c^∞(U)` satisfies `‖φ‖_{L^q} ≤ C ∑ᵢ ‖∂ᵢf‖_{L^p}`, then the same bound holds for
every `u` in the closure of such elements (i.e. in `W₀^{1,p}(U)`), with the weak derivatives of
`u`. -/
theorem eLpNorm_le_of_mem_closure_baseSet {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {q : ℝ≥0∞} {C : ℝ}
    (hC : ∀ f : WkpU d 1 p U hU, ∀ φ ∈ Cc_inftyU d U, ⇑f =ᵐ[μU d U] φ →
      eLpNorm φ q (μU d U) ≤ ENNReal.ofReal C
        * ∑ i, eLpNorm (WkpU.weakDeriv f 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) p (μU d U))
    {u : WkpU d 1 p U hU} (hu : u ∈ closure (WkpU0.baseSet d 1 p U hU)) :
    eLpNorm (u : (Fin d → ℝ) → ℝ) q (μU d U) ≤ ENNReal.ofReal C
      * ∑ i, eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) p (μU d U) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  obtain ⟨f, hfb, hflim⟩ := mem_closure_iff_seq_limit.mp hu
  choose φ hφ hfφ using hfb
  -- `L^p` convergence of the representatives
  have hLp : Tendsto (fun j ↦ eLpNorm (φ j - (u : (Fin d → ℝ) → ℝ)) p (μU d U)) atTop
      (𝓝 0) := by
    have h := (WkpU.tendsto_iff_all_derivELpNorm.mp hflim) ⟨0, Nat.succ_pos 1⟩ Fin.elim0
    refine h.congr fun j ↦ ?_
    simp only [WkpU.derivELpNorm]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Sobolev.WkpU.coeFn_sub' (f j) u, hfφ j] with x hx1 hx2
    rw [hx1, hx2]; rfl
  -- convergence of the derivative norms
  have hD : ∀ i : Fin d, Tendsto
      (fun j ↦ eLpNorm (WkpU.weakDeriv (f j) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) p (μU d U))
      atTop (𝓝 (eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) p (μU d U))) := by
    intro i
    have h := (WkpU.tendsto_iff_all_derivELpNorm.mp hflim) ⟨1, by omega⟩ (fun _ ↦ i)
    have h' : Tendsto (fun j ↦ eLpNorm
        ((WkpU.weakDeriv (f j) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ)
          - (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ)) p (μU d U)) atTop
        (𝓝 0) := by
      refine h.congr fun j ↦ ?_
      exact derivELpNorm_sub_eq (f j) u i
    exact tendsto_eLpNorm_of_tendsto_sub hp1 (fun j ↦ (WkpU.weakDeriv_memLp (f j) 1 le_rfl _).aestronglyMeasurable)
      (WkpU.weakDeriv_memLp u 1 le_rfl _).aestronglyMeasurable (WkpU.weakDeriv_memLp u 1 le_rfl _).eLpNorm_ne_top h'
  -- an a.e. convergent subsequence
  have hmeas : ∀ j, AEStronglyMeasurable (φ j) (μU d U) :=
    fun j ↦ (hφ j).2.2.continuous.aestronglyMeasurable
  have hTIM : TendstoInMeasure (μU d U) φ atTop (u : (Fin d → ℝ) → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 hLp
  obtain ⟨ns, hns, hae⟩ := hTIM.exists_seq_tendsto_ae
  -- lower semicontinuity of the `L^q` norm
  have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := q) (fun j ↦ hmeas (ns j))
    (u : (Fin d → ℝ) → ℝ) (WkpU.aestronglyMeasurable u) hae
  refine hlim.trans ?_
  have hsum : Tendsto (fun j ↦ ENNReal.ofReal C * ∑ i,
      eLpNorm (WkpU.weakDeriv (f (ns j)) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) p (μU d U))
      atTop (𝓝 (ENNReal.ofReal C * ∑ i,
        eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) p (μU d U))) :=
    ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun i _ ↦ (hD i).comp hns.tendsto_atTop)
      (Or.inr ENNReal.ofReal_ne_top)
  rw [← hsum.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun j ↦
    hC (f (ns j)) (φ (ns j)) (hφ (ns j)) (hfφ (ns j)))

/-! ## GNS in `W^{1,p}(ℝᵈ)` -/

/-- **From a `C¹_c` bound to a `W^{1,p}(ℝᵈ)` bound.** If `‖φ‖_{L^q} ≤ C ‖Dφ‖_{L^p}` for all
`φ ∈ C¹_c(ℝᵈ)` (`1 ≤ p < ∞`), then `‖u‖_{L^q} ≤ C ∑ᵢ ‖∂ᵢu‖_{L^p}` for all `u ∈ W^{1,p}(ℝᵈ)`. -/
theorem eLpNorm_le_sum_of_forall_contDiff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) {q : ℝ≥0∞}
    {C : ℝ} (hC : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      eLpNorm φ q volume ≤ ENNReal.ofReal C * eLpNorm (fderiv ℝ φ) p volume)
    (u : WkpU d 1 p Set.univ isOpen_univ) :
    eLpNorm (u : (Fin d → ℝ) → ℝ) q (μU d Set.univ) ≤ ENNReal.ofReal C * ∑ i,
      eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) p (μU d Set.univ) := by
  refine eLpNorm_le_of_mem_closure_baseSet (C := C) ?_ (Sobolev.mem_Wkp0 hpt u)
  intro f φ hφ hf
  have hμ : μU d Set.univ = volume := Measure.restrict_univ
  have hμ' : ∀ (g : (Fin d → ℝ) → ℝ) (r : ℝ≥0∞), eLpNorm g r (μU d Set.univ) = eLpNorm g r volume :=
    fun g r ↦ by rw [hμ]
  have hφ1 : ContDiff ℝ 1 φ := hφ.2.2.of_le (WithTop.coe_le_coe.mpr le_top)
  have h1 := hC φ hφ1 hφ.1
  rw [hμ' φ]
  refine h1.trans ?_
  refine mul_le_mul_of_nonneg_left ((eLpNorm_fderiv_le_sum hφ1 Fact.out volume).trans ?_) zero_le
  refine Finset.sum_le_sum fun i _ ↦ le_of_eq ?_
  rw [eLpNorm_congr_ae (Morrey.weakDeriv_ae_eq_of_ae_eq_test f hφ hf i), hμ']

/-- **Restriction of a `W^{1,r}(ℝᵈ)` bound to `C¹_c` functions.** If
`‖v‖_{L^q} ≤ C ∑ᵢ ‖∂ᵢv‖_{L^r}` for all `v ∈ W^{1,r}(ℝᵈ)`, then every `φ ∈ C¹_c(ℝᵈ)` satisfies
`‖φ‖_{L^q} ≤ (C d) ‖Dφ‖_{L^r}`. -/
theorem eLpNorm_le_fderiv_of_forall_Wkp {r q : ℝ≥0∞} {C : ℝ}
    (hC : ∀ v : WkpU d 1 r Set.univ isOpen_univ,
      eLpNorm (v : (Fin d → ℝ) → ℝ) q (μU d Set.univ) ≤ ENNReal.ofReal C * ∑ i,
        eLpNorm (WkpU.weakDeriv v 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) r (μU d Set.univ))
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    eLpNorm φ q volume ≤ ENNReal.ofReal (C * d) * eLpNorm (fderiv ℝ φ) r volume := by
  have hμ : μU d Set.univ = volume := Measure.restrict_univ
  have hμ' : ∀ (g : (Fin d → ℝ) → ℝ) (s : ℝ≥0∞), eLpNorm g s (μU d Set.univ) = eLpNorm g s volume :=
    fun g s ↦ by rw [hμ]
  have h := hC (Sobolev.contDiffElem r hφ hφc)
  rw [eLpNorm_congr_ae (Sobolev.contDiffElem_coe r hφ hφc), hμ' φ] at h
  refine h.trans ?_
  have h2 : ∑ i, eLpNorm (WkpU.weakDeriv (Sobolev.contDiffElem r hφ hφc) 1 le_rfl (fun _ ↦ i) :
      (Fin d → ℝ) → ℝ) r (μU d Set.univ) ≤ d * eLpNorm (fderiv ℝ φ) r volume := by
    refine le_trans (le_of_eq ?_) (sum_eLpNorm_partial_le φ r volume)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eLpNorm_congr_ae (Sobolev.weakDeriv_contDiffElem_ae r hφ hφc i), hμ']
  calc ENNReal.ofReal C * ∑ i, eLpNorm (WkpU.weakDeriv (Sobolev.contDiffElem r hφ hφc) 1 le_rfl
        (fun _ ↦ i) : (Fin d → ℝ) → ℝ) r (μU d Set.univ)
      ≤ ENNReal.ofReal C * (d * eLpNorm (fderiv ℝ φ) r volume) :=
        mul_le_mul_of_nonneg_left h2 zero_le
    _ = ENNReal.ofReal (C * d) * eLpNorm (fderiv ℝ φ) r volume := by
      rw [ENNReal.ofReal_mul' (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]

/-- **Gagliardo–Nirenberg–Sobolev in `W^{1,p}(ℝᵈ)`**, `1 ≤ p < d`: there is `C = C(d,p)` with
`‖u‖_{L^{p*}(ℝᵈ)} ≤ C ∑ᵢ ‖∂ᵢu‖_{L^p(ℝᵈ)}` for every `u ∈ W^{1,p}(ℝᵈ)`, `p* = dp/(d−p)`. -/
theorem gns_Wkp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (hpd : p.toReal < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WkpU d 1 p Set.univ isOpen_univ,
      eLpNorm (u : (Fin d → ℝ) → ℝ) (ENNReal.ofReal (sobolevConjugate d p.toReal))
          (μU d Set.univ)
        ≤ ENNReal.ofReal C * ∑ i,
          eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) p (μU d Set.univ) := by
  have hp1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpt (Fact.out : (1 : ℝ≥0∞) ≤ p)
    simpa using this
  obtain ⟨C, hC, h⟩ := gns_eLpNorm (E := Fin d → ℝ) volume hp1 (by rwa [Module.finrank_fin_fun])
    (q := sobolevConjugate d p.toReal) (by rw [Module.finrank_fin_fun])
  refine ⟨C, hC, fun u ↦ eLpNorm_le_sum_of_forall_contDiff hpt (fun φ hφ h2φ ↦ ?_) u⟩
  have h1 := h φ hφ h2φ
  rwa [ENNReal.ofReal_toReal hpt] at h1

/-! ## Poincaré–Sobolev in `W₀^{1,p}(U)`, `U` bounded -/

/-- For `φ` with `tsupport φ ⊆ U`, `L^r` norms over `U` and over `ℝᵈ` agree. -/
theorem eLpNorm_restrict_eq_of_tsupport_subset {U : Set (Fin d → ℝ)} {φ : (Fin d → ℝ) → ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hsupp : tsupport φ ⊆ U) (r : ℝ≥0∞) :
    eLpNorm φ r (μU d U) = eLpNorm φ r volume :=
  eLpNorm_restrict_eq_of_support_subset hφ ((subset_tsupport φ).trans hsupp)

/-- For `φ` with `tsupport φ ⊆ U`, `L^r` norms of the partial derivatives over `U` and over `ℝᵈ`
agree. -/
theorem eLpNorm_restrict_fderiv_eq_of_tsupport_subset {U : Set (Fin d → ℝ)}
    {φ : (Fin d → ℝ) → ℝ} (hsupp : tsupport φ ⊆ U) (r : ℝ≥0∞) (i : Fin d) :
    eLpNorm (fun y ↦ fderiv ℝ φ y (Pi.single i 1)) r (μU d U)
      = eLpNorm (fun y ↦ fderiv ℝ φ y (Pi.single i 1)) r volume := by
  refine eLpNorm_restrict_eq_of_support_subset (by fun_prop) ?_
  intro y hy
  have hy' : y ∈ tsupport φ := by
    by_contra hnot
    have h0 : fderiv ℝ φ y = 0 := by
      by_contra h
      exact hnot (support_fderiv_subset ℝ (Function.mem_support.mpr h))
    exact hy (by simp [h0])
  exact hsupp hy'

/-- **Poincaré–Sobolev in `W₀^{1,p}(U)`**, `U ⊂ ℝᵈ` bounded and open, `1 ≤ p < d`,
`0 < q ≤ p* = dp/(d−p)`: there is `C = C(U,p,q)` with
`‖u‖_{L^q(U)} ≤ C ∑ᵢ ‖∂ᵢu‖_{L^p(U)}` for every `u ∈ W₀^{1,p}(U)`. -/
theorem gns_WkpU0 {U : Set (Fin d → ℝ)} {hU : IsOpen U} (hUb : Bornology.IsBounded U)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (hpd : p.toReal < d) {q : ℝ} (hq0 : 0 < q)
    (hq : q ≤ sobolevConjugate d p.toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WkpU0 d 1 p U hU,
      eLpNorm (u.val : (Fin d → ℝ) → ℝ) (ENNReal.ofReal q) (μU d U)
        ≤ ENNReal.ofReal C * ∑ i,
          eLpNorm (WkpU.weakDeriv u.val 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) p (μU d U) := by
  have hp1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpt (Fact.out : (1 : ℝ≥0∞) ≤ p)
    simpa using this
  obtain ⟨C, hC, h⟩ := gns_test_bounded (d := d) hUb hp1 hpd hq0 hq
  refine ⟨C, hC, fun u ↦ ?_⟩
  refine eLpNorm_le_of_mem_closure_baseSet (C := C) ?_ u.property
  intro f φ hφ hf
  have h1 := h φ (hφ.2.2.of_le (WithTop.coe_le_coe.mpr le_top)) hφ.2.1
  rw [ENNReal.ofReal_toReal hpt] at h1
  rw [eLpNorm_restrict_eq_of_tsupport_subset hφ.2.2.continuous.aestronglyMeasurable hφ.2.1]
  refine h1.trans ?_
  gcongr with i
  rw [eLpNorm_congr_ae (Morrey.weakDeriv_ae_eq_of_ae_eq_test f hφ hf i),
    eLpNorm_restrict_fderiv_eq_of_tsupport_subset hφ.2.1]

end Inequalities
