import PDE.Inequalities.MorreyInequalityCc
import PDE.FunctionSpaces.SobolevSpace.TestFunctionsDenseWkp

/-!
# Morrey's inequality in `W^{1,p}(ℝⁿ)`, `p > n`: `‖u‖_{L^∞} ≤ C ‖u‖_{W^{1,p}}`

Starting from the `C¹_c` bound `Morrey.exists_sup_bound` (on `EuclideanSpace ℝ (Fin n)`), we

1. rewrite it with `eLpNorm`s (`Morrey.exists_sup_bound_eLpNorm`);
2. transfer it to test functions on `Fin n → ℝ` (the library's model of `ℝⁿ`), replacing the
   Euclidean norm of the gradient by the sum of the partial derivatives
   (`Morrey.exists_abs_le_of_test`), and hence bound `sup |φ|` by the `W^{1,p}` norm of the
   Sobolev element represented by `φ` (`Morrey.exists_abs_le_norm_of_ae_eq_test`);
3. extend to all `u ∈ W^{1,p}(ℝⁿ)` by density of test functions (`Sobolev.mem_Wkp0`) and a.e.
   convergence of a subsequence (`Morrey.exists_eLpNorm_top_le_norm`):
   `‖u‖_{L^∞(ℝⁿ)} ≤ C(n,p) ‖u‖_{W^{1,p}(ℝⁿ)}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Morrey

/-! ## The `C¹_c` bound with `eLpNorm`s -/

/-- `Morrey.exists_sup_bound` with the `L^p` norms written as `eLpNorm`s. -/
theorem exists_sup_bound_eLpNorm {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      ∀ x, |u x| ≤ C * ((eLpNorm u (ENNReal.ofReal p) volume).toReal +
        (eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p) volume).toReal) := by
  obtain ⟨C, hC0, hC⟩ := exists_sup_bound hn hp
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  refine ⟨C, hC0, fun u hu huc x => ?_⟩
  have h := hC u hu huc x
  have hconv : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Continuous g → HasCompactSupport g →
      (eLpNorm g (ENNReal.ofReal p) volume).toReal = (∫ y, |g y| ^ p) ^ (1 / p) := by
    intro g hg hgc
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by simpa using hp0) ENNReal.ofReal_ne_top
      (hg.memLp_of_hasCompactSupport hgc), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hp0.le, one_div]
    simp only [Real.norm_eq_abs]
  rw [hconv u hu.continuous huc, hconv _ (hu.continuous_fderiv one_ne_zero).norm
    (huc.fderiv (𝕜 := ℝ)).norm]
  simpa [abs_norm] using h

/-! ## Transfer to test functions on `Fin d → ℝ` -/

variable {d : ℕ+}

/-- The identification `ℝᵈ ≃ EuclideanSpace ℝ (Fin d)` (as a continuous linear equivalence,
`⇑L = WithLp.ofLp`). -/
noncomputable abbrev eucl (d : ℕ+) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)

/-- The Euclidean operator norm of `D(φ ∘ L)` is at most the sum of the partial derivatives. -/
theorem norm_fderiv_comp_eucl_le (φ : (Fin d → ℝ) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (φ ∘ eucl d) z‖ ≤ ∑ i, |fderiv ℝ φ (eucl d z) (Pi.single i 1)| := by
  rw [(eucl d).comp_right_fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg _) fun w => ?_
  rw [ContinuousLinearMap.comp_apply, Real.norm_eq_abs]
  set y := eucl d z
  have hexp : fderiv ℝ φ y ((eucl d : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)) w)
      = ∑ i, ((eucl d : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)) w) i *
          fderiv ℝ φ y (Pi.single i 1) := by
    conv_lhs => rw [show ((eucl d : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)) w)
      = ∑ i : Fin d, ((eucl d : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)) w) i • Pi.single i (1 : ℝ)
      from by ext j; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [hexp]
  calc |∑ i, ((eucl d : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)) w) i * fderiv ℝ φ y (Pi.single i 1)|
      ≤ ∑ i, |((eucl d : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)) w) i * fderiv ℝ φ y (Pi.single i 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |fderiv ℝ φ y (Pi.single i 1)| * ‖w‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have := PiLp.norm_apply_le w i
        simpa [Real.norm_eq_abs] using this
    _ = (∑ i, |fderiv ℝ φ y (Pi.single i 1)|) * ‖w‖ := by rw [Finset.sum_mul]

/-- **Morrey's bound for test functions on `ℝᵈ`**: for `p > d` there is `C = C(d,p)` with
`|φ x| ≤ C (‖φ‖_p + ∑ᵢ ‖∂ᵢφ‖_p)` for all `φ ∈ C_c^∞(ℝᵈ)` and all `x`. -/
theorem exists_abs_le_of_test {p : ℝ} (hp : (d : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ ∈ Cc_infty d, ∀ x : Fin d → ℝ,
      |φ x| ≤ C * ((eLpNorm φ (ENNReal.ofReal p) volume).toReal +
        ∑ i, (eLpNorm (fun y => fderiv ℝ φ y (Pi.single i 1)) (ENNReal.ofReal p) volume).toReal) := by
  obtain ⟨C, hC0, hC⟩ := exists_sup_bound_eLpNorm d.pos hp
  refine ⟨C, hC0, fun φ hφ x => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.2.2.of_le (WithTop.coe_le_coe.mpr le_top)
  set v : EuclideanSpace ℝ (Fin d) → ℝ := φ ∘ eucl d with hv
  have hv1 : ContDiff ℝ 1 v := hφ1.comp (eucl d).contDiff
  have hvc : HasCompactSupport v := hφ.1.comp_homeomorph (eucl d).toHomeomorph
  have hmp : MeasurePreserving (eucl d) volume volume := PiLp.volume_preserving_ofLp (Fin d)
  have hx : φ x = v (WithLp.toLp 2 x) := rfl
  have h := hC v hv1 hvc (WithLp.toLp 2 x)
  rw [← hx] at h
  refine h.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC0.le
  have hcont : ∀ i : Fin d, Continuous fun y => fderiv ℝ φ y (Pi.single i 1) :=
    fun i => (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : ∀ i : Fin d, HasCompactSupport fun y => fderiv ℝ φ y (Pi.single i 1) :=
    fun i => (hφ.1.fderiv (𝕜 := ℝ)).comp_left
      (g := fun T : (Fin d → ℝ) →L[ℝ] ℝ => T (Pi.single i 1)) rfl
  have hfin : ∀ i, eLpNorm (fun y => fderiv ℝ φ y (Pi.single i 1)) (ENNReal.ofReal p) volume ≠ ⊤ :=
    fun i => ((hcont i).memLp_of_hasCompactSupport (hcs i)).eLpNorm_ne_top
  -- first term: the `L^p` norms agree
  have h1 : eLpNorm v (ENNReal.ofReal p) volume = eLpNorm φ (ENNReal.ofReal p) volume :=
    eLpNorm_comp_measurePreserving hφ1.continuous.aestronglyMeasurable hmp
  -- second term: `‖Dv‖ ≤ ∑ |∂ᵢφ ∘ L|`
  have h2 : eLpNorm (fun z => ‖fderiv ℝ v z‖) (ENNReal.ofReal p) volume
      ≤ ∑ i, eLpNorm (fun y => fderiv ℝ φ y (Pi.single i 1)) (ENNReal.ofReal p) volume := by
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_trans (by exact_mod_cast d.pos) hp.le)
    calc eLpNorm (fun z => ‖fderiv ℝ v z‖) (ENNReal.ofReal p) volume
        ≤ eLpNorm (∑ i, fun z => |fderiv ℝ φ (eucl d z) (Pi.single i 1)|) (ENNReal.ofReal p) volume := by
          refine eLpNorm_mono fun z => ?_
          rw [Finset.sum_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm,
            abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
          exact norm_fderiv_comp_eucl_le φ z
      _ ≤ ∑ i, eLpNorm (fun z => |fderiv ℝ φ (eucl d z) (Pi.single i 1)|) (ENNReal.ofReal p) volume :=
          eLpNorm_sum_le (fun i _ => ((hcont i).comp (eucl d).continuous).abs.aestronglyMeasurable) hp1
      _ = ∑ i, eLpNorm (fun y => fderiv ℝ φ y (Pi.single i 1)) (ENNReal.ofReal p) volume := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have habs : (fun z : EuclideanSpace ℝ (Fin d) => |fderiv ℝ φ (eucl d z) (Pi.single i 1)|)
              = fun z => ‖((fun y => fderiv ℝ φ y (Pi.single i 1)) ∘ eucl d) z‖ := by
            funext z; simp [Real.norm_eq_abs]
          rw [habs, eLpNorm_norm]
          exact eLpNorm_comp_measurePreserving (hcont i).aestronglyMeasurable hmp
  rw [h1]
  refine add_le_add le_rfl ?_
  rw [← ENNReal.toReal_sum (fun i _ => hfin i)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => hfin i) h2

/-! ## Sobolev elements represented by test functions -/

/-- For `f ∈ W^{1,p}(U)` a.e. equal to a test function `φ`, the weak derivatives of `f` are the
classical partial derivatives of `φ`. -/
theorem weakDeriv_ae_eq_of_ae_eq_test {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
    (f : WkpU d 1 p U hU) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U)
    (hf : ⇑f =ᵐ[μU d U] φ) (i : Fin d) :
    (WkpU.weakDeriv f 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => fderiv ℝ φ x (Pi.single i 1) := by
  have hDCc := FderivCcinfty (fun _ : Fin 1 => i) hφ
  have hIs : IsWeakMultiDerivU U (fun _ : Fin 1 => i) f.val
      (Sobolev.testClass (U := U) hDCc.2.2.continuous hDCc.1) :=
    isWeakMultiDerivU_one_of_Cc hU hφ (fun _ => i) hf
      (Sobolev.testClass_coe hDCc.2.2.continuous hDCc.1)
  have huniq := WeakmultiderivU_unique hU (fun _ : Fin 1 => i) f.val
    (WkpU.hasWeakDeriv f 1 le_rfl (fun _ => i))
    (Sobolev.testClass (U := U) hDCc.2.2.continuous hDCc.1) hIs
  refine huniq.trans ((Sobolev.testClass_coe hDCc.2.2.continuous hDCc.1).trans
    (.of_forall fun x => ?_))
  dsimp only
  rw [iteratedFDeriv_one_apply]
  rfl

/-- Each component `L^p` norm is bounded by the `W^{1,p}` norm (real form). -/
theorem toReal_eLpNorm_le_norm {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : WkpU d 1 p U hU) :
    (eLpNorm (f : (Fin d → ℝ) → ℝ) p (μU d U)).toReal ≤ ‖f‖ := by
  have h := WkpU.derivELpNorm_zero_le_eNorm f
  have h' := ENNReal.toReal_mono (WkpU.eNorm_ne_top f) h
  exact h'

theorem toReal_eLpNorm_weakDeriv_le_norm {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (f : WkpU d 1 p U hU) (i : Fin d) :
    (eLpNorm (WkpU.weakDeriv f 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) p (μU d U)).toReal ≤ ‖f‖ := by
  have h := WkpU.derivELpNorm_le_eNorm f 1 le_rfl (fun _ => i)
  have h' := ENNReal.toReal_mono (WkpU.eNorm_ne_top f) h
  have heq := WkpU.eLpNorm_weakDeriv_eq f 1 le_rfl (fun _ => i)
  rw [← heq] at h'
  exact h'

/-- **Morrey's bound for Sobolev elements represented by test functions**: for `p > d` there is
`C = C(d,p)` such that `|φ x| ≤ C ‖f‖_{W^{1,p}}` whenever `f ∈ W^{1,p}(ℝᵈ)` is a.e. equal to
`φ ∈ C_c^∞(ℝᵈ)`. -/
theorem exists_abs_le_norm_of_ae_eq_test {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (d : ℝ) < p.toReal) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : WkpU d 1 p Set.univ isOpen_univ, ∀ φ ∈ Cc_infty d,
      ⇑f =ᵐ[μU d Set.univ] φ → ∀ x, |φ x| ≤ C * ‖f‖ := by
  have hpt : p ≠ ⊤ := by
    intro h; rw [h, ENNReal.toReal_top] at hp
    exact absurd hp (not_lt.mpr (Nat.cast_nonneg _))
  obtain ⟨C, hC0, hC⟩ := exists_abs_le_of_test (d := d) hp
  refine ⟨C * (1 + d), by positivity, fun f φ hφ hf x => ?_⟩
  have hφp : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hpt
  have h := hC φ hφ x
  rw [hφp] at h
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0.le
  have hμ : μU d Set.univ = volume := Measure.restrict_univ
  have hμ' : ∀ g : (Fin d → ℝ) → ℝ, eLpNorm g p (μU d Set.univ) = eLpNorm g p volume :=
    fun g => by rw [hμ]
  have h1 : (eLpNorm φ p volume).toReal ≤ ‖f‖ := by
    have := toReal_eLpNorm_le_norm f
    rwa [eLpNorm_congr_ae hf, hμ' φ] at this
  have h2 : ∀ i, (eLpNorm (fun y => fderiv ℝ φ y (Pi.single i 1)) p volume).toReal ≤ ‖f‖ := by
    intro i
    have := toReal_eLpNorm_weakDeriv_le_norm f i
    rwa [eLpNorm_congr_ae (weakDeriv_ae_eq_of_ae_eq_test f hφ hf i), hμ' _] at this
  calc (eLpNorm φ p volume).toReal +
        ∑ i, (eLpNorm (fun y => fderiv ℝ φ y (Pi.single i 1)) p volume).toReal
      ≤ ‖f‖ + ∑ _i : Fin d, ‖f‖ := add_le_add h1 (Finset.sum_le_sum fun i _ => h2 i)
    _ = (1 + d) * ‖f‖ := by simp [Finset.sum_const, Finset.card_univ]; ring

/-! ## Morrey's inequality in `W^{1,p}(ℝᵈ)` -/

/-- **Morrey's inequality in `W^{1,p}(ℝᵈ)`**, `p > d`: there is `C = C(d,p)` with
`‖u‖_{L^∞(ℝᵈ)} ≤ C ‖u‖_{W^{1,p}(ℝᵈ)}` for every `u ∈ W^{1,p}(ℝᵈ)`. -/
theorem exists_eLpNorm_top_le_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (d : ℝ) < p.toReal) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WkpU d 1 p Set.univ isOpen_univ,
      eLpNorm (u : (Fin d → ℝ) → ℝ) ⊤ (μU d Set.univ) ≤ ENNReal.ofReal (C * ‖u‖) := by
  have hpt : p ≠ ⊤ := by
    intro h; rw [h, ENNReal.toReal_top] at hp
    exact absurd hp (not_lt.mpr (Nat.cast_nonneg _))
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  obtain ⟨C, hC0, hC⟩ := exists_abs_le_norm_of_ae_eq_test (d := d) hp
  refine ⟨C, hC0, fun u => ?_⟩
  -- approximating test functions
  have hu : u ∈ closure (WkpU0.baseSet d 1 p Set.univ isOpen_univ) := Sobolev.mem_Wkp0 hpt u
  obtain ⟨f, hfb, hflim⟩ := mem_closure_iff_seq_limit.mp hu
  choose φ hφ hfφ using hfb
  -- `L^p` convergence of the representatives
  have hLp : Tendsto (fun j => eLpNorm (φ j - (u : (Fin d → ℝ) → ℝ)) p (μU d Set.univ)) atTop (𝓝 0) := by
    have h := (WkpU.tendsto_iff_all_derivELpNorm.mp hflim) ⟨0, Nat.succ_pos 1⟩ Fin.elim0
    refine h.congr fun j => ?_
    simp only [WkpU.derivELpNorm]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Sobolev.WkpU.coeFn_sub' (f j) u, hfφ j] with x hx1 hx2
    rw [hx1, hx2]; rfl
  have hmeas : ∀ j, AEStronglyMeasurable (φ j) (μU d Set.univ) :=
    fun j => (hφ j).2.2.continuous.aestronglyMeasurable
  have hTIM : TendstoInMeasure (μU d Set.univ) φ atTop (u : (Fin d → ℝ) → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 hmeas (WkpU.aestronglyMeasurable u) hLp
  obtain ⟨ns, hns, hae⟩ := hTIM.exists_seq_tendsto_ae
  -- convergence of the norms
  have hnorm : Tendsto (fun i => C * ‖f (ns i)‖) atTop (𝓝 (C * ‖u‖)) :=
    (hflim.norm.comp hns.tendsto_atTop).const_mul C
  -- a.e. bound
  have hbound : ∀ᵐ x ∂(μU d Set.univ), ‖(u : (Fin d → ℝ) → ℝ) x‖ ≤ C * ‖u‖ := by
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs]
    exact le_of_tendsto_of_tendsto hx.abs hnorm
      (Eventually.of_forall fun i => hC (f (ns i)) (φ (ns i)) (hφ (ns i)) (hfφ (ns i)) x)
  have h := eLpNorm_le_of_ae_bound (p := ⊤) hbound
  simpa using h

end Morrey
