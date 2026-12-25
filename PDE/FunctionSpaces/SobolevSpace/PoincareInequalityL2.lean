import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PDE.FunctionSpaces.SobolevSpace.LinftyPoincare

/-!
# The `L²` Poincaré (Friedrichs) inequality on `H¹₀(U)` for bounded `U`

For a bounded open set `U ⊆ ℝᵈ` contained in the slab `{|x₀| ≤ R}` and `u ∈ H¹₀(U)`,
`‖u‖_{L²(U)} ≤ 2R ‖∂₀u‖_{L²(U)}`. Consequently `‖u‖²_{L²} ≤ C_P Σₛ ‖∂ₛu‖²_{L²}` with
`C_P = (2R)²`, the form in which the Lax–Milgram/weak-solution files use the inequality.

The proof mirrors `PDE/FunctionSpaces/SobolevSpace/LinftyPoincare.lean`:

* one-dimensional Friedrichs inequality `∫ g² ≤ (2R)² ∫ g'²` for a `C¹` function vanishing
  outside `[-R, R]` (FTC from `-R` plus Cauchy–Schwarz on `[-R, t]`),
* for a test function `φ ∈ C_c^∞(U)`, apply it along every line `t ↦ φ(update x 0 t)` and
  integrate in the remaining variables with `MeasureTheory.lmarginal` (Fubini for `Measure.pi`),
* pass from `C_c^∞` representatives to their closure `H¹₀(U)` (the inequality is a closed
  condition, since `WkpU.toLp` and `WkpU.derivtoLp` are `1`-Lipschitz).

## Main declarations

* `Sobolev.integral_sq_le_of_hasDerivAt_of_eq_zero_outside` — the one-dimensional inequality.
* `Sobolev.integral_sq_le_of_tsupport_subset_slab` — `∫ φ² ≤ (2R)² ∫ (∂₀φ)²` on `ℝᵈ`.
* `Sobolev.norm_toLp_le_of_baseSet_L2`, `Sobolev.norm_toLp_le_of_mem_H1U0` — the `L²` bound for
  test-function representatives and for all of `H¹₀(U)`.
* `Sobolev.exists_poincare_const_sq` — `∃ C_P ≥ 0, ∀ u ∈ H¹₀(U), ‖u‖² ≤ C_P Σₛ ‖∂ₛu‖²` for
  bounded `U` (the hypothesis form of `Elliptic.existsUnique_weakSolution`).
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ### One-dimensional Friedrichs inequality -/

/-- Points outside `[-R, R]` have `|t| > R`. -/
theorem lt_abs_of_notMem_Icc {R t : ℝ} (ht : t ∉ Icc (-R) R) : R < |t| := by
  rw [mem_Icc, not_and_or] at ht
  exact lt_abs.mpr (ht.elim (fun h => Or.inr (by linarith [not_le.mp h]))
    (fun h => Or.inl (not_le.mp h)))

/-- A continuous function on `ℝ` vanishing outside `[-R, R]` is integrable. -/
theorem integrable_of_eq_zero_outside {h : ℝ → ℝ} (hc : Continuous h) {R : ℝ}
    (h0 : ∀ t, R < |t| → h t = 0) : Integrable h :=
  hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc fun t ht => h0 t (lt_abs_of_notMem_Icc ht))

/-- **Cauchy–Schwarz for interval integrals**: `(∫_a^b g)² ≤ (b − a) ∫_a^b g²`
(cf. `Poincare.sq_intervalIntegral_le`). -/
theorem sq_intervalIntegral_le' {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun s => g s ^ 2) volume a b) :
    (∫ s in a..b, g s) ^ 2 ≤ (b - a) * ∫ s in a..b, g s ^ 2 := by
  by_cases h : a = b; · subst h; simp
  set I := ∫ s in a..b, g s; set I2 := ∫ s in a..b, g s ^ 2; set L := b - a
  have hL_pos : 0 < L := by linarith [lt_of_le_of_ne hab h]
  have expand : ∀ c, ∫ s in a..b, (g s - c) ^ 2 = I2 - 2 * c * I + c ^ 2 * L := by
    intro c
    have : ∫ s in a..b, (g s - c) ^ 2 = ∫ s in a..b, (g s ^ 2 - 2 * c * g s + c ^ 2) := by
      congr 1; ext s; ring
    rw [this, intervalIntegral.integral_add (hg2.sub (hg.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hg2 (hg.const_mul _), intervalIntegral.integral_const_mul]
    simp [intervalIntegral.integral_const, smul_eq_mul]; ring
  have key := intervalIntegral.integral_nonneg (μ := volume) hab (fun s _ => sq_nonneg (g s - I / L))
  rw [expand] at key
  nlinarith [sq_nonneg I,
    show L * (I2 - 2 * (I / L) * I + (I / L) ^ 2 * L) = L * I2 - I ^ 2 from by field_simp; ring]

/-- **One-dimensional Friedrichs inequality**: if `g` is differentiable with continuous derivative
`g'`, and both vanish outside `[-R, R]`, then `∫ g² ≤ (2R)² ∫ g'²`. -/
theorem integral_sq_le_of_hasDerivAt_of_eq_zero_outside {g g' : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') {R : ℝ} (hR : 0 ≤ R)
    (h0 : ∀ t, R < |t| → g t = 0) (h0' : ∀ t, R < |t| → g' t = 0) :
    ∫ t, g t ^ 2 ≤ (2 * R) ^ 2 * ∫ t, g' t ^ 2 := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  -- g(-R) = 0 by continuity
  have hg_neg_R : g (-R) = 0 := by
    have hclosed : IsClosed (g ⁻¹' {0}) := isClosed_singleton.preimage hgc
    suffices h : Iic (-R) ⊆ g ⁻¹' {0} from mem_singleton_iff.mp (h (mem_Iic.mpr le_rfl))
    rw [← closure_Iio]
    refine closure_minimal (fun t (ht : t < -R) =>
      mem_preimage.mpr (mem_singleton_iff.mpr (h0 t ?_))) hclosed
    have : t < 0 := lt_of_lt_of_le ht (neg_nonpos.mpr hR)
    rw [abs_of_neg this]; linarith
  set I := ∫ t in (-R)..R, g' t ^ 2 with hI
  have hRR : -R ≤ R := by linarith
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hRR (fun t _ => sq_nonneg _)
  -- pointwise bound on `[-R, R]`
  have hpt : ∀ t ∈ Icc (-R) R, g t ^ 2 ≤ 2 * R * I := by
    intro t ht
    have hint : IntervalIntegrable g' volume (-R) t := hg'.intervalIntegrable _ _
    have hftc : ∫ s in (-R)..t, g' s = g t - g (-R) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg s) hint
    rw [hg_neg_R, sub_zero] at hftc
    rw [← hftc]
    have hnn : 0 ≤ ∫ s in (-R)..t, g' s ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith [ht.1]) (fun s _ => sq_nonneg _)
    calc (∫ s in (-R)..t, g' s) ^ 2
        ≤ (t - (-R)) * ∫ s in (-R)..t, g' s ^ 2 :=
          sq_intervalIntegral_le' (by linarith [ht.1]) hint ((hg'.pow 2).intervalIntegrable _ _)
      _ ≤ 2 * R * I := by
          apply mul_le_mul (by linarith [ht.2]) _ hnn (by linarith)
          exact intervalIntegral.integral_mono_interval le_rfl (by linarith [ht.1]) ht.2
            (ae_of_all _ fun s => sq_nonneg _) ((hg'.pow 2).intervalIntegrable _ _)
  -- reduce both sides to `[-R, R]`
  have hsupp : ∀ t, t ∉ Icc (-R) R → g t ^ 2 = 0 := fun t ht => by
    rw [h0 t (lt_abs_of_notMem_Icc ht), zero_pow two_ne_zero]
  have hsupp' : ∀ t, t ∉ Icc (-R) R → g' t ^ 2 = 0 := fun t ht => by
    rw [h0' t (lt_abs_of_notMem_Icc ht), zero_pow two_ne_zero]
  have h1 : ∫ t, g t ^ 2 = ∫ t in Icc (-R) R, g t ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
  have h2 : ∫ t, g' t ^ 2 = I := by
    rw [hI, intervalIntegral.integral_of_le hRR, ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp').symm
  rw [h1, h2]
  calc ∫ t in Icc (-R) R, g t ^ 2
      ≤ ∫ t in Icc (-R) R, 2 * R * I :=
        setIntegral_mono_on ((hgc.pow 2).integrableOn_Icc) continuous_const.integrableOn_Icc
          measurableSet_Icc hpt
    _ = (R - (-R)) * (2 * R * I) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hRR, smul_eq_mul]
    _ = (2 * R) ^ 2 * I := by ring

/-! ### Lines through `ℝᵈ` along the first coordinate -/

/-- The map `t ↦ update x 0 t` has derivative `e₀ = Pi.single 0 1`. -/
theorem hasDerivAt_update (x : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update x 0 s) (Pi.single (0 : Fin d) (1 : ℝ)) t := by
  rw [hasDerivAt_pi]
  intro i
  by_cases hi : i = 0
  · subst hi
    simp only [Function.update_self, Pi.single_eq_same]
    exact hasDerivAt_id t
  · simp only [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    exact hasDerivAt_const t (x i)

/-- Outside `tsupport φ`, the directional derivative `∂₀φ` vanishes. -/
theorem fderiv_apply_eq_zero_of_notMem_tsupport {φ : (Fin d → ℝ) → ℝ} {y : Fin d → ℝ}
    (hy : y ∉ tsupport φ) : fderiv ℝ φ y (Pi.single 0 1) = 0 := by
  have h0 : fderiv ℝ φ y = 0 := by
    by_contra h; exact hy (support_fderiv_subset ℝ h)
  rw [h0]; rfl

/-- **Friedrichs along a line**: for `C¹` `φ` with `tsupport φ ⊆ {|x₀| ≤ R}` and any `x`,
`∫ φ(x + t e₀)² dt ≤ (2R)² ∫ (∂₀φ)(x + t e₀)² dt`. -/
theorem integral_update_sq_le_of_tsupport_subset_slab {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {R : ℝ} (hR : 0 ≤ R) (hsupp : tsupport φ ⊆ {x | |x 0| ≤ R}) (x : Fin d → ℝ) :
    ∫ t, φ (update x 0 t) ^ 2
      ≤ (2 * R) ^ 2 * ∫ t, (fderiv ℝ φ (update x 0 t) (Pi.single 0 1)) ^ 2 := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hF : Continuous (fun t : ℝ => update x 0 t) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_update x t).continuousAt
  have hout : ∀ t, R < |t| → update x 0 t ∉ tsupport φ := fun t ht hmem => by
    have := hsupp hmem
    simp only [mem_setOf_eq, Function.update_self] at this
    exact not_le.mpr ht this
  apply integral_sq_le_of_hasDerivAt_of_eq_zero_outside
    (g' := fun t => fderiv ℝ φ (update x 0 t) (Pi.single 0 1)) _ _ hR
  · intro t ht; exact image_eq_zero_of_notMem_tsupport (hout t ht)
  · intro t ht; exact fderiv_apply_eq_zero_of_notMem_tsupport (hout t ht)
  · intro t
    exact (hdiff _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x t)
  · exact ((hφ.continuous_fderiv one_ne_zero).comp hF).clm_apply continuous_const

/-! ### Fubini along the first coordinate -/

/-- **Fubini along coordinate `0`** (via `MeasureTheory.lmarginal`): if for every `x` the line
integrals satisfy `∫ F(x + t e₀) dt ≤ c ∫ G(x + t e₀) dt`, then `∫ F ≤ c ∫ G` on `ℝᵈ`. -/
theorem lintegral_le_of_lintegral_update_le {F G : (Fin d → ℝ) → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) {c : ℝ≥0∞}
    (h : ∀ x, ∫⁻ t, F (update x 0 t) ≤ c * ∫⁻ t, G (update x 0 t)) :
    ∫⁻ x, F x ≤ c * ∫⁻ x, G x := by
  have hG' : Measurable (fun x => c * G x) := hG.const_mul c
  rw [← lintegral_const_mul c hG]
  have hu : (Finset.univ : Finset (Fin d)) = insert 0 (Finset.univ.erase 0) :=
    (Finset.insert_erase (Finset.mem_univ _)).symm
  have e1 : ∫⁻ x, F x = (∫⋯∫⁻_Finset.univ, F) 0 := lintegral_eq_lmarginal_univ 0
  have e2 : ∫⁻ x, c * G x = (∫⋯∫⁻_Finset.univ, fun x => c * G x) 0 := lintegral_eq_lmarginal_univ 0
  rw [e1, e2, hu, lmarginal_insert' _ hF (Finset.notMem_erase _ _),
    lmarginal_insert' _ hG' (Finset.notMem_erase _ _)]
  apply lmarginal_mono
  intro x
  simp only
  rw [lintegral_const_mul c (f := fun t => G (update x 0 t)) (hG.comp (measurable_update x))]
  exact h x

set_option maxHeartbeats 1000000 in
/-- **`L²` Friedrichs inequality for test functions in a slab**: if `φ ∈ C¹` has compact support
inside `{|x₀| ≤ R}`, then `∫ φ² ≤ (2R)² ∫ (∂₀φ)²`. -/
theorem integral_sq_le_of_tsupport_subset_slab {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) {R : ℝ} (hR : 0 ≤ R) (hsupp : tsupport φ ⊆ {x | |x 0| ≤ R}) :
    ∫ x, φ x ^ 2 ≤ (2 * R) ^ 2 * ∫ x, (fderiv ℝ φ x (Pi.single 0 1)) ^ 2 := by
  set Dφ : (Fin d → ℝ) → ℝ := fun x => fderiv ℝ φ x (Pi.single 0 1) with hDφ
  have hφcont : Continuous φ := hφ.continuous
  have hDφcont : Continuous Dφ := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDφc : HasCompactSupport Dφ := hφc.fderiv_apply ℝ (Pi.single 0 1)
  -- integrability on `ℝᵈ`
  have hφ2 : Integrable (fun x => φ x ^ 2) :=
    (hφcont.pow 2).integrable_of_hasCompactSupport (hφc.comp_left (zero_pow two_ne_zero))
  have hDφ2 : Integrable (fun x => Dφ x ^ 2) :=
    (hDφcont.pow 2).integrable_of_hasCompactSupport (hDφc.comp_left (zero_pow two_ne_zero))
  -- integrability of the line slices
  have hout : ∀ x t, R < |t| → update x 0 t ∉ tsupport φ := fun x t ht hmem => by
    have := hsupp hmem
    simp only [mem_setOf_eq, Function.update_self] at this
    exact not_le.mpr ht this
  have hF : ∀ x : Fin d → ℝ, Continuous (fun t : ℝ => update x 0 t) := fun x =>
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_update x t).continuousAt
  have hslice : ∀ x, Integrable (fun t => φ (update x 0 t) ^ 2) := fun x =>
    integrable_of_eq_zero_outside ((hφcont.comp (hF x)).pow 2) (R := R) fun t ht => by
      rw [image_eq_zero_of_notMem_tsupport (hout x t ht), zero_pow two_ne_zero]
  have hslice' : ∀ x, Integrable (fun t => Dφ (update x 0 t) ^ 2) := fun x =>
    integrable_of_eq_zero_outside ((hDφcont.comp (hF x)).pow 2) (R := R) fun t ht => by
      show fderiv ℝ φ (update x 0 t) (Pi.single 0 1) ^ 2 = 0
      rw [fderiv_apply_eq_zero_of_notMem_tsupport (hout x t ht), zero_pow two_ne_zero]
  -- pass to `lintegral`s of `ENNReal.ofReal`
  set F : (Fin d → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (φ x ^ 2) with hF_def
  set G : (Fin d → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (Dφ x ^ 2) with hG_def
  have hFm : Measurable F := (hφcont.pow 2).measurable.ennreal_ofReal
  have hGm : Measurable G := (hDφcont.pow 2).measurable.ennreal_ofReal
  have hF_int : ∫⁻ x, F x = ENNReal.ofReal (∫ x, φ x ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hφ2 (ae_of_all _ fun x => sq_nonneg _)).symm
  have hG_int : ∫⁻ x, G x = ENNReal.ofReal (∫ x, Dφ x ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hDφ2 (ae_of_all _ fun x => sq_nonneg _)).symm
  have key : ∫⁻ x, F x ≤ ENNReal.ofReal ((2 * R) ^ 2) * ∫⁻ x, G x := by
    apply lintegral_le_of_lintegral_update_le hFm hGm
    intro x
    have h1 : ∫⁻ t, F (update x 0 t) = ENNReal.ofReal (∫ t, φ (update x 0 t) ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal (hslice x) (ae_of_all _ fun t => sq_nonneg _)).symm
    have h2 : ∫⁻ t, G (update x 0 t) = ENNReal.ofReal (∫ t, Dφ (update x 0 t) ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal (hslice' x) (ae_of_all _ fun t => sq_nonneg _)).symm
    rw [h1, h2, ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_update_sq_le_of_tsupport_subset_slab hφ hR hsupp x)
  rw [hF_int, hG_int, ← ENNReal.ofReal_mul (sq_nonneg _)] at key
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun x => sq_nonneg _))).mp key

/-! ### The inequality on `H¹₀(U)` -/

/-- The first weak derivative of an element of `H¹(U)` with a `C_c^∞` representative `φ` is
`∂₀φ` a.e. on `U` (the `p = 2` analogue of `Sobolev.derivtoLp_ae_eq_of_repr`). -/
theorem derivtoLp_ae_eq_of_repr_L2 {f : WkpU d 1 2 U hU} {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) (hrepr : ⇑f =ᵐ[μU d U] φ) :
    ((WkpU.derivtoLp f 1 le_rfl (fun _ => (0 : Fin d)) : Lp ℝ 2 (μU d U)) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => fderiv ℝ φ x (Pi.single 0 1) := by
  set s : Fin 1 → Fin d := fun _ => 0
  have h1 : ((WkpU.derivtoLp f 1 le_rfl s : Lp ℝ 2 (μU d U)) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (WkpU.weakDeriv f 1 le_rfl s : (Fin d → ℝ) → ℝ) :=
    (WkpU.weakDeriv_memLp f 1 le_rfl s).coeFn_toLp
  have hDφ := FderivCcinfty s hφ
  set Dφ_class : Lp_locU d 1 U := ccClass (U := U) hDφ.2.2.continuous hDφ.1
  have hIs : IsWeakMultiDerivU U s f.val Dφ_class :=
    isWeakMultiDerivU_one_of_Cc hU hφ s hrepr (ccClass_coe hDφ.2.2.continuous hDφ.1)
  have h2 : (WkpU.weakDeriv f 1 le_rfl s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (Dφ_class : (Fin d → ℝ) → ℝ) :=
    WeakmultiderivU_unique hU s f.val (WkpU.hasWeakDeriv f 1 le_rfl s) Dφ_class hIs
  have h3 : (Dφ_class : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (fun x => fderiv ℝ φ x (Pi.single 0 1)) := by
    have := ccClass_coe (U := U) hDφ.2.2.continuous hDφ.1
    refine this.trans (ae_of_all _ fun y => ?_)
    show (iteratedFDeriv ℝ 1 φ y) (unitSeq s) = fderiv ℝ φ y (Pi.single 0 1)
    rw [iteratedFDeriv_one_apply]
    simp [unitSeq, s]
  exact h1.trans (h2.trans h3)

/-- The squared `L²(U)` norm of an `Lp` element with representative `ψ` supported in `U` is
`∫_{ℝᵈ} ψ²`. -/
theorem norm_sq_eq_integral_of_ae_eq {g : Lp ℝ 2 (μU d U)} {ψ : (Fin d → ℝ) → ℝ}
    (hg : (g : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] ψ) (hψ : ∀ x, x ∉ U → ψ x = 0) :
    ‖g‖ ^ 2 = ∫ x, ψ x ^ 2 := by
  have hmem : MemLp ψ 2 (μU d U) := (memLp_congr_ae hg).mp (Lp.memLp g)
  rw [Lp.norm_def, eLpNorm_congr_ae hg]
  have h1 : (eLpNorm ψ 2 (μU d U)).toReal ^ 2 = ∫ x, ψ x * ψ x ∂(μU d U) := by
    rw [← eLpNorm_sq_toReal_mul ψ hmem, ← ENNReal.toReal_rpow, Real.rpow_two]
  rw [h1]
  have h2 : ∫ x, ψ x * ψ x ∂(μU d U) = ∫ x in U, ψ x ^ 2 :=
    integral_congr_ae (ae_of_all _ fun x => (sq (ψ x)).symm)
  rw [h2]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [hψ x hx, zero_pow two_ne_zero]

set_option maxHeartbeats 400000 in
/-- **`L²` Poincaré for test-function representatives**: `‖f‖_{L²} ≤ 2R ‖∂₀f‖_{L²}` when
`U ⊆ {|x₀| ≤ R}`. -/
theorem norm_toLp_le_of_baseSet_L2 {R : ℝ} (hR : 0 ≤ R) (hUR : U ⊆ {x | |x 0| ≤ R})
    {f : WkpU d 1 2 U hU} (hf : f ∈ WkpU0.baseSet d 1 2 U hU) :
    ‖WkpU.toLp f‖ ≤ 2 * R * ‖WkpU.derivtoLp f 1 le_rfl (fun _ => (0 : Fin d))‖ := by
  obtain ⟨φ, hφ, hrepr⟩ := hf
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.2.2.of_le (by exact_mod_cast le_top)
  have hφ_supp : ∀ x, x ∉ U → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.1 h))
  have hDφ_supp : ∀ x, x ∉ U → fderiv ℝ φ x (Pi.single 0 1) = 0 := fun x hx =>
    fderiv_apply_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.1 h))
  -- the two `L²` norms as integrals over `ℝᵈ`
  have hA : ‖WkpU.toLp f‖ ^ 2 = ∫ x, φ x ^ 2 :=
    norm_sq_eq_integral_of_ae_eq ((WkpU.memLp f).coeFn_toLp.trans hrepr) hφ_supp
  have hB : ‖WkpU.derivtoLp f 1 le_rfl (fun _ => (0 : Fin d))‖ ^ 2
      = ∫ x, (fderiv ℝ φ x (Pi.single 0 1)) ^ 2 :=
    norm_sq_eq_integral_of_ae_eq (derivtoLp_ae_eq_of_repr_L2 hφ hrepr) hDφ_supp
  have hmain := integral_sq_le_of_tsupport_subset_slab hφ_c1 hφ.1 hR (hφ.2.1.trans hUR)
  have hsq : ‖WkpU.toLp f‖ ^ 2
      ≤ (2 * R * ‖WkpU.derivtoLp f 1 le_rfl (fun _ => (0 : Fin d))‖) ^ 2 := by
    rw [mul_pow, hA, hB]; exact hmain
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) hR) (norm_nonneg _)) two_ne_zero).mp hsq

set_option maxHeartbeats 400000 in
/-- **`L²` Poincaré on `H¹₀(U)`**: `‖u‖_{L²} ≤ 2R ‖∂₀u‖_{L²}` for `U ⊆ {|x₀| ≤ R}`. -/
theorem norm_toLp_le_of_mem_H1U0 {R : ℝ} (hR : 0 ≤ R) (hUR : U ⊆ {x | |x 0| ≤ R})
    {u : WkpU d 1 2 U hU} (hu : u ∈ H1U0 d U hU) :
    ‖WkpU.toLp u‖ ≤ 2 * R * ‖WkpU.derivtoLp u 1 le_rfl (fun _ => (0 : Fin d))‖ := by
  set s : Fin 1 → Fin d := fun _ => 0
  have h_cont_toLp : Continuous (fun v : WkpU d 1 2 U hU => WkpU.toLp v) := by
    rw [Metric.continuous_iff]; intro v ε hε
    exact ⟨ε, hε, fun w hw => by
      calc dist (WkpU.toLp w) (WkpU.toLp v)
          = ‖WkpU.toLp w - WkpU.toLp v‖ := dist_eq_norm _ _
        _ = ‖WkpU.toLp (w - v)‖ := by rw [← WkpU.toLp_sub]
        _ ≤ ‖w - v‖ := WkpU.norm_toLp_le _
        _ = dist w v := (dist_eq_norm _ _).symm
        _ < ε := hw⟩
  have h_cont_deriv : Continuous (fun v : WkpU d 1 2 U hU => WkpU.derivtoLp v 1 le_rfl s) := by
    have huc : UniformContinuous (fun f : WkpU d 1 2 U hU =>
        WkpU.derivtoLp f 1 le_rfl s) :=
      LipschitzWith.uniformContinuous (K := 1) fun f g => by
        rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
            dist_eq_norm, dist_eq_norm, ← WkpU.derivToLp_sub f g 1 le_rfl s]
        exact ENNReal.ofReal_le_ofReal (WkpU.norm_derivtoLp_le (f - g) 1 le_rfl s)
    exact huc.continuous
  exact closure_minimal (fun v hv => norm_toLp_le_of_baseSet_L2 hR hUR hv)
    (isClosed_le h_cont_toLp.norm (continuous_const.mul h_cont_deriv.norm)) hu

/-- **`L²` Poincaré inequality on `H¹₀(U)`, `U` bounded**: there is `C_P ≥ 0` (namely `(2R)²` for
`U ⊆ {|x₀| ≤ R}`) with `‖u‖²_{L²(U)} ≤ C_P Σₛ ‖∂ₛu‖²_{L²(U)}` for all `u ∈ H¹₀(U)`, where the sum
runs over the first-order multi-indices `s : Fin 1 → Fin d` (this is `∫ |∇u|²`). This is the
hypothesis form used by `Elliptic.existsUnique_weakSolution`. -/
theorem exists_poincare_const_sq (hb : Bornology.IsBounded U) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ u : H1U0 d U hU, ‖WkpU.toLp u.val‖ ^ 2
      ≤ Cp * ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2 := by
  obtain ⟨R, hR, hUR⟩ := exists_slab_of_isBounded hb
  refine ⟨(2 * R) ^ 2, sq_nonneg _, fun u => ?_⟩
  have h1 := norm_toLp_le_of_mem_H1U0 hR hUR u.property
  set F : (Fin 1 → Fin d) → ℝ := fun s => ‖WkpU.derivtoLp u.val 1 (le_refl 1) s‖ ^ 2 with hF
  have h2 : F (fun _ => 0) ≤ ∑ s, F s :=
    Finset.single_le_sum (f := F) (fun s _ => by rw [hF]; exact sq_nonneg _) (Finset.mem_univ _)
  calc ‖WkpU.toLp u.val‖ ^ 2
      ≤ (2 * R * ‖WkpU.derivtoLp u.val 1 le_rfl (fun _ => (0 : Fin d))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (2 * R) ^ 2 * F (fun _ => 0) := by rw [mul_pow]; rfl
    _ ≤ (2 * R) ^ 2 * ∑ s, F s := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

/-- **`L²` Poincaré inequality on `H¹₀(U)`, `U` bounded, norm form**: `∃ C > 0`,
`‖u‖_{L²} ≤ C Σₛ ‖∂ₛu‖_{L²}` for all `u ∈ H¹₀(U)`. -/
theorem exists_poincare_const (hb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H1U0 d U hU,
      ‖WkpU.toLp u.val‖ ≤ C * ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val 1 le_rfl s‖ := by
  obtain ⟨R, hR, hUR⟩ := exists_slab_of_isBounded hb
  refine ⟨2 * R + 1, by linarith, fun u => ?_⟩
  have h1 := norm_toLp_le_of_mem_H1U0 hR hUR u.property
  set F : (Fin 1 → Fin d) → ℝ := fun s => ‖WkpU.derivtoLp u.val 1 le_rfl s‖ with hF
  have h2 : F (fun _ => 0) ≤ ∑ s, F s :=
    Finset.single_le_sum (f := F) (fun s _ => by rw [hF]; exact norm_nonneg _) (Finset.mem_univ _)
  have hsum_nn : 0 ≤ ∑ s, F s := Finset.sum_nonneg fun s _ => norm_nonneg _
  calc ‖WkpU.toLp u.val‖
      ≤ 2 * R * F (fun _ => 0) := h1
    _ ≤ 2 * R * ∑ s, F s := mul_le_mul_of_nonneg_left h2 (by linarith)
    _ ≤ (2 * R + 1) * ∑ s, F s := mul_le_mul_of_nonneg_right (by linarith) hsum_nn

end Sobolev
