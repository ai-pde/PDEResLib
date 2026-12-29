import PDEResLib.KineticTheory.Implosion.MicroLinear.Helpers

/-!
# Iterated integrals over phase space and the transport identity

* Integrals over phase space as iterated integrals: `integral_integral_add`,
  `integral_integral_sq_eq`.
* `Background.transport_ibp`: the pairing of the transport term with `g` in the weighted `L²` norm,
  computed by integration by parts in `X` and `V`.
* `pdXV_mulX_pdXV_ml`: a Leibniz rule for a weight that depends only on `X`.
* `ddPoly`: polynomials of degree three in the velocity, and their integrals against `mu`.

BCGJVY §6 (arXiv 2602.05981).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

open PDEResLib (bracket bracket_le_one_add bracket_pos contDiff_bracket_rpow continuous_bracket
  hasFDerivAt_bracket_rpow measurable_ofReal_bracket norm_le_bracket one_le_bracket)

namespace KineticTheory.Implosion

open FluidEquations.CompressibleEuler.Implosion (div3)

/-! ### Iterated integrals over phase space -/

/-- A continuous phase-space function with finite iterated absolute integral is integrable on
`ℝ³ × ℝ³`. -/
theorem integrable_uncurry_of_lintegral {F : PhaseFn}
    (hF : Continuous fun p : Vel 3 × Vel 3 ↦ F p.1 p.2)
    (hfin : ∫⁻ X, ∫⁻ V, ENNReal.ofReal |F X V| < ⊤) :
    Integrable (fun p : Vel 3 × Vel 3 ↦ F p.1 p.2) (volume.prod volume) := by
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hF.eNorm.aemeasurable]
  simpa [Real.eNorm_eq_ofReal_abs] using hfin

/-- Linearity of iterated integrals of integrable phase-space functions. -/
theorem integral_integral_add {F G : PhaseFn}
    (hF : Integrable (fun p : Vel 3 × Vel 3 ↦ F p.1 p.2) (volume.prod volume))
    (hG : Integrable (fun p : Vel 3 × Vel 3 ↦ G p.1 p.2) (volume.prod volume)) :
    ∫ X, ∫ V, (F X V + G X V) = (∫ X, ∫ V, F X V) + ∫ X, ∫ V, G X V := by
  rw [← integral_prod (fun p : Vel 3 × Vel 3 ↦ F p.1 p.2 + G p.1 p.2) (hF.add hG),
    ← integral_prod _ hF, ← integral_prod _ hG, integral_add hF hG]

/-- `|∫∫ F| ≤ ∫⁻∫⁻ |F|`. -/
theorem ofReal_abs_integral_integral_le' (F : PhaseFn) :
    ENNReal.ofReal |∫ X, ∫ V, F X V| ≤ ∫⁻ X, ∫⁻ V, ENNReal.ofReal |F X V| := by
  have h := ofReal_abs_integral_integral_le (w := fun _ ↦ 1) (fun _ ↦ zero_le_one) F
  simpa using h

/-- `YNormSq` as an iterated integral. -/
theorem YNormSq_eq_lintegral (η : ℝ) (g : PhaseFn) :
    YNormSq η g = ∫⁻ X, ∫⁻ V, ENNReal.ofReal (bracket X ^ η * g X V ^ 2) := by
  unfold YNormSq
  refine lintegral_congr fun X ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun V ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (bracket_pos X).le _)]

/-- `∫∫ ⟨X⟩^η g² = ‖g‖²_{Y_η}`. -/
theorem integral_integral_sq_eq {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) :
    ∫ X, ∫ V, bracket X ^ η * g X V ^ 2 = (YNormSq η g).toReal := by
  have hc : Continuous fun p : Vel 3 × Vel 3 ↦ bracket p.1 ^ η * g p.1 p.2 ^ 2 :=
    ((continuous_bracket.rpow_const fun X ↦ Or.inl (bracket_pos X).ne').comp continuous_fst).mul
      (hg.1.continuous.pow 2)
  have hnn : ∀ (X : Vel 3) V, 0 ≤ bracket X ^ η * g X V ^ 2 :=
    fun X V ↦ mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (sq_nonneg _)
  have hfin : ∫⁻ X, ∫⁻ V, ENNReal.ofReal |bracket X ^ η * g X V ^ 2| < ⊤ := by
    simp_rw [abs_of_nonneg (hnn _ _), ← YNormSq_eq_lintegral]; exact YNormSq_lt_top_ml hg
  have hi := integrable_uncurry_of_lintegral (F := fun X V ↦ bracket X ^ η * g X V ^ 2) hc hfin
  have e1 := integral_prod _ hi
  have e2 := integral_eq_lintegral_of_nonneg_ae (μ := volume.prod volume)
    (Filter.Eventually.of_forall fun p : Vel 3 × Vel 3 ↦ hnn p.1 p.2) hc.aestronglyMeasurable
  have e3 := lintegral_prod (μ := (volume : Measure (Vel 3))) (ν := (volume : Measure (Vel 3)))
    _ (ENNReal.measurable_ofReal.comp hc.measurable).aemeasurable
  simp only [Function.comp_apply] at e1 e2 e3
  rw [← e1, e2, e3, YNormSq_eq_lintegral]

open PhaseCalc in
/-- Leibniz rule for `∂^a_X ∂^b_V (w ∂^α_X ∂^β_V g)`, `w = w(X)`. -/
theorem pdXV_mulX_pdXV_ml {w : Vel 3 → ℝ} (hw : ContDiff ℝ ∞ w) {g : PhaseFn} (hg : Sm g)
    (α β a b : MI) (X V : Vel 3) :
    pdXV a b (mulX w (pdXV α β g)) X V =
      ∑ j : Fin (([], lX a) :: partsNE (lX a)).length,
        dXL (([], lX a) :: partsNE (lX a))[j.val].1 w X *
          pdXV (α + cnt (([], lX a) :: partsNE (lX a))[j.val].2) (β + b) g X V := by
  have hh : Sm (pdXV α β g) := by rw [pdXV_eq hg]; exact hg.ddLs _
  have hh' : Sm (pdXV α (β + b) g) := by rw [pdXV_eq hg]; exact hg.ddLs _
  have hev : ∀ (M : List (List (Fin 3) × List (Fin 3))) (F : List (Fin 3) × List (Fin 3) →
      PhaseFn), (M.map F).sum X V = (M.map fun p ↦ F p X V).sum := by
    intro M F
    induction M with
    | nil => rfl
    | cons p M ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
  rw [Fin.sum_univ_fun_getElem (([], lX a) :: partsNE (lX a))
    (fun p ↦ dXL p.1 w X * pdXV (α + cnt p.2) (β + b) g X V)]
  rw [pdXV_eq (hh.mulX hw), lst_eq, ddL_append, ddL_eV_mulX (hw.differentiable (by simp)) hh,
    ddL_eV_pdXV hg, cnt_lX,
    ddL_mulX hw hh', ddL_eX_pdXV hg, cnt_lX, Pi.add_apply, Pi.add_apply, hev, List.map_cons,
    List.sum_cons]
  congr 1
  · simp [mulX, dXL, cnt_lX]
  · congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    simp only [mulX]
    rw [ddL_eX_pdXV hg]


/-- Finiteness of an iterated lower integral dominated by a finite sum of finite ones. -/
theorem lintegral_lintegral_lt_top_of_sum_ml {ι : Type*} (S : Finset ι) (f : ι → PhaseFn)
    (hf : ∀ i, Continuous fun p : Vel 3 × Vel 3 ↦ f i p.1 p.2) (hf0 : ∀ i X V, 0 ≤ f i X V)
    (hfin : ∀ i ∈ S, ∫⁻ X, ∫⁻ V, ENNReal.ofReal (f i X V) < ⊤) (F : PhaseFn)
    (hF : ∀ X V, F X V ≤ ∑ i ∈ S, f i X V) :
    ∫⁻ X, ∫⁻ V, ENNReal.ofReal (F X V) < ⊤ := by
  have hm : ∀ i, Measurable fun p : Vel 3 × Vel 3 ↦ ENNReal.ofReal (f i p.1 p.2) :=
    fun i ↦ ENNReal.measurable_ofReal.comp (hf i).measurable
  calc ∫⁻ X, ∫⁻ V, ENNReal.ofReal (F X V)
      ≤ ∫⁻ X, ∫⁻ V, ∑ i ∈ S, ENNReal.ofReal (f i X V) := by
        refine lintegral_mono fun X ↦ lintegral_mono fun V ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hf0 i X V]
        exact ENNReal.ofReal_le_ofReal (hF X V)
    _ = ∑ i ∈ S, ∫⁻ X, ∫⁻ V, ENNReal.ofReal (f i X V) := by
        rw [← lintegral_finsetSum' S fun i _ ↦ (hm i).lintegral_prod_right'.aemeasurable]
        refine lintegral_congr fun X ↦ ?_
        exact lintegral_finsetSum' S fun i _ ↦
          ((hm i).comp measurable_prodMk_left).aemeasurable
    _ < ⊤ := ENNReal.sum_lt_top.2 hfin

/-- **Euler's identity** `∫ ∇H(X)·X dX = −3 ∫ H` on `ℝ³`, for `C¹` integrable `H` with `X·∇H`
integrable (from the scaling `∫ H(λX) dX = λ⁻³ ∫ H`, the fundamental theorem of calculus in `λ`
and Fubini on `[1, 2] × ℝ³`). -/
theorem integral_fderiv_apply_self_eq_neg_three_mul_integral {H : Vel 3 → ℝ} (hH : ContDiff ℝ 1 H)
    (hHi : Integrable H) (hK : Integrable fun X ↦ fderiv ℝ H X X) :
    ∫ X, fderiv ℝ H X X = -3 * ∫ X, H X := by
  set K : Vel 3 → ℝ := fun X ↦ fderiv ℝ H X X with hK_def
  have hdiff : Differentiable ℝ H := hH.differentiable (by norm_num)
  have hcont : Continuous (fderiv ℝ H) := hH.continuous_fderiv (by norm_num)
  have hscH : ∀ t : ℝ, 0 < t → ∫ X, H (t • X) = (t ^ 3)⁻¹ * ∫ X, H X := by
    intro t ht
    rw [Measure.integral_comp_smul, finrank_euclideanSpace_fin, abs_of_pos (by positivity),
      smul_eq_mul]
  have hscK : ∀ t : ℝ, 0 < t → ∫ X, K (t • X) = (t ^ 3)⁻¹ * ∫ X, K X := by
    intro t ht
    rw [Measure.integral_comp_smul, finrank_euclideanSpace_fin, abs_of_pos (by positivity),
      smul_eq_mul]
  set f : ℝ → Vel 3 → ℝ := fun t X ↦ fderiv ℝ H (t • X) X with hf_def
  have hfK : ∀ t : ℝ, t ≠ 0 → ∀ X, f t X = t⁻¹ * K (t • X) := by
    intro t ht X
    simp only [hf_def, hK_def, map_smul, smul_eq_mul]
    field_simp
  have hfc : Continuous (Function.uncurry f) :=
    (hcont.comp (continuous_fst.smul continuous_snd)).clm_apply continuous_snd
  -- the fundamental theorem of calculus along `t ↦ t X`
  have hftc : ∀ X, H ((2 : ℝ) • X) - H X = ∫ t in Ioc (1 : ℝ) 2, f t X := by
    intro X
    rw [← intervalIntegral.integral_of_le (by norm_num)]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ H (t • X))
      (f' := fun t ↦ f t X) (a := 1) (b := 2) (fun t _ ↦ ?_) ?_
    · rw [h, one_smul]
    · have h1 := (hdiff (t • X)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const X)
      simpa [hf_def, Function.comp_def] using h1
    · exact (hfc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  -- Fubini on `(1, 2] × ℝ³`
  have hint : Integrable (Function.uncurry f) ((volume.restrict (Ioc (1 : ℝ) 2)).prod volume) := by
    rw [integrable_prod_iff hfc.aestronglyMeasurable]
    refine ⟨(ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht ↦ ?_),
      ?_⟩
    · have ht0 : t ≠ 0 := by linarith [ht.1]
      have := (hK.comp_smul ht0).const_mul t⁻¹
      refine this.congr (Filter.Eventually.of_forall fun X ↦ ?_)
      simp only [Function.uncurry_apply_pair, hfK t ht0 X]
    · have hc : Integrable (fun t : ℝ ↦ (t ^ 4)⁻¹ * ∫ X, ‖K X‖)
          (volume.restrict (Ioc (1 : ℝ) 2)) := by
        refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
        refine ContinuousOn.mul ?_ continuousOn_const
        exact (continuousOn_pow 4).inv₀ fun t ht ↦ by
          have : (1 : ℝ) ≤ t := ht.1
          positivity
      refine hc.congr ((ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall fun t ht ↦ ?_))
      have ht0 : 0 < t := by linarith [ht.1]
      have e : ∀ X, ‖Function.uncurry f (t, X)‖ = t⁻¹ * ‖K (t • X)‖ := by
        intro X
        rw [Function.uncurry_apply_pair, hfK t ht0.ne' X, norm_mul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 ht0)]
      simp_rw [e]
      rw [integral_const_mul, Measure.integral_comp_smul volume (fun X ↦ ‖K X‖),
        finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul]
      field_simp
  have hswap := integral_integral_swap (f := f) hint
  have hL : ∫ X, (H ((2 : ℝ) • X) - H X) = ((2 : ℝ) ^ 3)⁻¹ * (∫ X, H X) - ∫ X, H X := by
    rw [integral_sub (hHi.comp_smul (by norm_num)) hHi, hscH 2 (by norm_num)]
  have hR : ∫ t in Ioc (1 : ℝ) 2, ∫ X, f t X = (7 / 24) * ∫ X, K X := by
    have e : ∀ t ∈ Ioc (1 : ℝ) 2, ∫ X, f t X = (t ^ 4)⁻¹ * ∫ X, K X := by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      simp_rw [hfK t ht0.ne']
      rw [integral_const_mul, hscK t ht0]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioc e, integral_mul_const,
      ← intervalIntegral.integral_of_le (by norm_num)]
    have h4 : ∀ t : ℝ, (t ^ 4)⁻¹ = t ^ (-4 : ℤ) := fun t ↦ by
      rw [zpow_neg, zpow_ofNat]
    simp_rw [h4]
    rw [integral_zpow (Or.inr ⟨by norm_num, by
      rw [Set.uIcc_of_le (by norm_num)]; exact fun h ↦ by linarith [h.1]⟩)]
    norm_num
  simp_rw [hftc] at hL
  rw [← hswap, hR] at hL
  linarith


/-- Finiteness of `∫∫ |F|` from a pointwise bound `|F| ≤ a A + b Σᵢ Bᵢ`. -/
theorem lintegral_abs_lt_top_of_le_ml (F A : PhaseFn) (Bf : Fin 3 → PhaseFn) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : Continuous fun p : Vel 3 × Vel 3 ↦ A p.1 p.2)
    (hB : ∀ i, Continuous fun p : Vel 3 × Vel 3 ↦ Bf i p.1 p.2)
    (hA0 : ∀ X V, 0 ≤ A X V) (hB0 : ∀ i X V, 0 ≤ Bf i X V)
    (hAf : ∫⁻ X, ∫⁻ V, ENNReal.ofReal (A X V) < ⊤)
    (hBf : ∀ i, ∫⁻ X, ∫⁻ V, ENNReal.ofReal (Bf i X V) < ⊤)
    (hF : ∀ X V, |F X V| ≤ a * A X V + b * ∑ i, Bf i X V) :
    ∫⁻ X, ∫⁻ V, ENNReal.ofReal |F X V| < ⊤ := by
  set f : Option (Fin 3) → PhaseFn := fun o ↦ match o with
    | none => fun X V ↦ a * A X V
    | some i => fun X V ↦ b * Bf i X V
  have hfin : ∀ (c : ℝ) (H : PhaseFn), 0 ≤ c → ∫⁻ X, ∫⁻ V, ENNReal.ofReal (H X V) < ⊤ →
      ∫⁻ X, ∫⁻ V, ENNReal.ofReal (c * H X V) < ⊤ := by
    intro c H hc hH
    simp_rw [ENNReal.ofReal_mul hc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH
  refine lintegral_lintegral_lt_top_of_sum_ml Finset.univ f (fun o ↦ ?_) (fun o X V ↦ ?_)
    (fun o _ ↦ ?_) _ (fun X V ↦ ?_)
  · rcases o with _ | i
    · exact continuous_const.mul hA
    · exact continuous_const.mul (hB i)
  · rcases o with _ | i
    · exact mul_nonneg ha (hA0 X V)
    · exact mul_nonneg hb (hB0 i X V)
  · rcases o with _ | i
    · exact hfin a A ha hAf
    · exact hfin b (Bf i) hb (hBf i)
  · rw [Fintype.sum_option]
    simp only [f, Finset.mul_sum] at hF ⊢
    exact hF X V

/-- `|a · L u| ≤ ½ w² a² + (3/2) Σᵢ (L eᵢ)²` whenever `‖u‖ ≤ w`. -/
theorem abs_mul_clm_le_ml (L : Vel 3 →L[ℝ] ℝ) (a : ℝ) {u : Vel 3} {w : ℝ} (hu : ‖u‖ ≤ w) :
    |a * L u| ≤ 1 / 2 * (w ^ 2 * a ^ 2) +
      3 / 2 * ∑ i : Fin 3, (L (EuclideanSpace.single i 1)) ^ 2 := by
  have h1 : |L u| ≤ ‖L‖ * w :=
    (by rw [← Real.norm_eq_abs]; exact L.le_opNorm u : |L u| ≤ ‖L‖ * ‖u‖).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  have h2 := norm_clm_sq_le L
  have h3 : |a * L u| ≤ |a| * (‖L‖ * w) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have h4 : |a| * (‖L‖ * w) ≤ 1 / 2 * (w ^ 2 * a ^ 2) + 1 / 2 * ‖L‖ ^ 2 := by
    nlinarith [sq_nonneg (|a| * w - ‖L‖), sq_abs a]
  linarith

/-- `|a · L u| ≤ ½ a² + (3/2) w² Σᵢ (L eᵢ)²` whenever `‖u‖ ≤ w`. -/
theorem abs_mul_clm_le_ml' (L : Vel 3 →L[ℝ] ℝ) (a : ℝ) {u : Vel 3} {w : ℝ} (hu : ‖u‖ ≤ w) :
    |a * L u| ≤ 1 / 2 * a ^ 2 +
      3 / 2 * (w ^ 2 * ∑ i : Fin 3, (L (EuclideanSpace.single i 1)) ^ 2) := by
  have hw : 0 ≤ w := (norm_nonneg _).trans hu
  have h1 : |L u| ≤ ‖L‖ * w :=
    (by rw [← Real.norm_eq_abs]; exact L.le_opNorm u : |L u| ≤ ‖L‖ * ‖u‖).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  have h2 := norm_clm_sq_le L
  have h3 : |a * L u| ≤ |a| * (‖L‖ * w) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have h4 : |a| * (‖L‖ * w) ≤ 1 / 2 * a ^ 2 + 1 / 2 * (w ^ 2 * ‖L‖ ^ 2) := by
    nlinarith [sq_nonneg (|a| - ‖L‖ * w), sq_abs a]
  have h5 : w ^ 2 * ‖L‖ ^ 2 ≤ w ^ 2 * (3 * ∑ i : Fin 3, (L (EuclideanSpace.single i 1)) ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg w)
  linarith

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

/-- A continuous function bounded by one of the three integrable majorants is integrable on phase
space (step in the proof of `transport_ibp`). -/
private theorem transport_ibp_hint
    {A : PhaseFn} {BX BV : Fin 3 → PhaseFn}
    (hAf : ∫⁻ X, ∫⁻ V, ENNReal.ofReal (A X V) < ⊤)
    (hBXf : ∀ i, ∫⁻ X, ∫⁻ V, ENNReal.ofReal (BX i X V) < ⊤)
    (hBVf : ∀ i, ∫⁻ X, ∫⁻ V, ENNReal.ofReal (BV i X V) < ⊤)
    (hAc : Continuous fun p : Vel 3 × Vel 3 ↦ A p.1 p.2)
    (hBXc : ∀ i, Continuous fun p : Vel 3 × Vel 3 ↦ BX i p.1 p.2)
    (hBVc : ∀ i, Continuous fun p : Vel 3 × Vel 3 ↦ BV i p.1 p.2) (hA0 : ∀ X V, 0 ≤ A X V)
    (hBX0 : ∀ i X V, 0 ≤ BX i X V) (hBV0 : ∀ i X V, 0 ≤ BV i X V) :
    ∀ F : PhaseFn, Continuous (fun p : Vel 3 × Vel 3 ↦ F p.1 p.2) → (∀ X V, |F X V| ≤ 1 / 2 * A X V
    + 3 / 2 * ∑ i, BX i X V) ∨ (∀ X V, |F X V| ≤ 1 / 2 * A X V + 3 / 2 * ∑ i, BV i X V) ∨ (∀ X V, |F
    X V| ≤ A X V) → Integrable (fun p : Vel 3 × Vel 3 ↦ F p.1 p.2) (volume.prod volume) := by
  intro F hFc hF
  refine integrable_uncurry_of_lintegral hFc ?_
  rcases hF with hF | hF | hF
  · exact lintegral_abs_lt_top_of_le_ml F A BX (by norm_num) (by norm_num) hAc hBXc hA0 hBX0
      hAf hBXf hF
  · exact lintegral_abs_lt_top_of_le_ml F A BV (by norm_num) (by norm_num) hAc hBVc hA0 hBV0
      hAf hBVf hF
  · exact lintegral_abs_lt_top_of_le_ml F A BX (a := 1) (b := 0) zero_le_one le_rfl hAc hBXc
      hA0 hBX0 hAf hBXf (fun X V ↦ by rw [zero_mul, add_zero, one_mul]; exact hF X V)

/-- Integrability of `P2` on phase space (step in the proof of `transport_ibp`). -/
private theorem transport_ibp_hI2 {η : ℝ} {g : PhaseFn} {G : Vel 3 × Vel 3 → ℝ}
    (hG_def : G = fun p ↦ g p.1 p.2) {DG : Vel 3 × Vel 3 → (Vel 3 × Vel 3 →L[ℝ] ℝ)}
    (hDG_def : DG = fderiv ℝ G) (hJc : Continuous fun X : Vel 3 ↦ bracket X ^ η)
    (hgc : Continuous fun p : Vel 3 × Vel 3 ↦ g p.1 p.2) {P2 : PhaseFn}
    (hP2 : P2 = fun X V ↦ bracket X ^ η * (g X V * DG (X, V) (X, 0))) {A : PhaseFn}
    (hA : A = fun X V ↦ bracket X ^ η * bracket V ^ 2 * g X V ^ 2) {BX : Fin 3 → PhaseFn}
    (hBX : BX = fun i X V ↦ bracket X ^ (η + 2) * DG (X, V) (EuclideanSpace.single i 1, 0) ^ 2)
    {BV : Fin 3 → PhaseFn}
    (hBV_def : BV = fun i X V ↦ bracket X ^ η * DG (X, V) (0, EuclideanSpace.single i 1) ^ 2)
    (hDGc' : Continuous fun p : Vel 3 × Vel 3 ↦ DG (p.1, p.2))
    (hJ2 : ∀ X : Vel 3, bracket X ^ η * bracket X ^ 2 = bracket X ^ (η + 2))
    (hLX : ∀ X V u, DG (X, V) (u, 0) = ((DG (X, V)).comp (ContinuousLinearMap.inl ℝ (Vel 3) (Vel
    3))) u)
    (hint : ∀ F : PhaseFn, Continuous (fun p : Vel 3 × Vel 3 ↦ F p.1 p.2) → (∀ X V, |F X V| ≤ 1 / 2
    * A X V + 3 / 2 * ∑ i, BX i X V) ∨ (∀ X V, |F X V| ≤ 1 / 2 * A X V + 3 / 2 * ∑ i, BV i X V) ∨ (∀
    X V, |F X V| ≤ A X V) → Integrable (fun p : Vel 3 × Vel 3 ↦ F p.1 p.2) (volume.prod volume))
    (hJ0 : ∀ X : Vel 3, 0 ≤ bracket X ^ η)
    (hgA : ∀ (X : Vel 3) V, bracket X ^ η * g X V ^ 2 ≤ A X V) :
    Integrable (fun p : Vel 3 × Vel 3 ↦ P2 p.1 p.2) (volume.prod volume) := by
  subst hBV_def hBX hA hP2 hDG_def hG_def
  set G : Vel 3 × Vel 3 → ℝ := fun p ↦ g p.1 p.2 with hG_def
  set DG : Vel 3 × Vel 3 → (Vel 3 × Vel 3 →L[ℝ] ℝ) := fderiv ℝ G with hDG_def
  set P2 : PhaseFn := fun X V ↦ bracket X ^ η * (g X V * DG (X, V) (X, 0)) with hP2
  set A : PhaseFn := fun X V ↦ bracket X ^ η * bracket V ^ 2 * g X V ^ 2 with hA
  set BX : Fin 3 → PhaseFn :=
    fun i X V ↦ bracket X ^ (η + 2) * DG (X, V) (EuclideanSpace.single i 1,
      0) ^ 2 with hBX
  set BV : Fin 3 → PhaseFn :=
    fun i X V ↦ bracket X ^ η * DG (X, V) (0, EuclideanSpace.single i 1) ^ 2
      with hBV_def
  refine hint P2 ((hJc.comp continuous_fst).mul (hgc.mul (hDGc'.clm_apply
    (continuous_fst.prodMk continuous_const)))) (Or.inl fun X V ↦ ?_)
  have h := abs_mul_clm_le_ml' ((DG (X, V)).comp (ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3)))
    (g X V) (norm_le_bracket X)
  simp only [← hLX] at h
  simp only [hP2, hA, hBX]
  rw [abs_mul, abs_of_nonneg (hJ0 X)]
  refine (mul_le_mul_of_nonneg_left h (hJ0 X)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (le_of_eq ?_)
  · have := hgA X V
    simp only [hA] at this
    nlinarith
  · simp_rw [← hJ2 X]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Integrability of `P5` on phase space (step in the proof of `transport_ibp`). -/
private theorem transport_ibp_hI5 {η : ℝ} {g : PhaseFn} {G : Vel 3 × Vel 3 → ℝ}
    (hG_def : G = fun p ↦ g p.1 p.2) {DG : Vel 3 × Vel 3 → (Vel 3 × Vel 3 →L[ℝ] ℝ)}
    (hDG_def : DG = fderiv ℝ G) (hJc : Continuous fun X : Vel 3 ↦ bracket X ^ η)
    (hgc : Continuous fun p : Vel 3 × Vel 3 ↦ g p.1 p.2) {P5 : PhaseFn}
    (hP5 : P5 = fun X V ↦ bracket X ^ η * (⟪V, X⟫ / bracket X ^ 2 * g X V ^ 2)) {A : PhaseFn}
    (hA : A = fun X V ↦ bracket X ^ η * bracket V ^ 2 * g X V ^ 2) {BX : Fin 3 → PhaseFn}
    (hBX_def : BX = fun i X V ↦ bracket X ^ (η + 2) * DG (X, V) (EuclideanSpace.single i 1, 0) ^ 2)
    {BV : Fin 3 → PhaseFn}
    (hBV_def : BV = fun i X V ↦ bracket X ^ η * DG (X, V) (0, EuclideanSpace.single i 1) ^ 2)
    (hint : ∀ F : PhaseFn, Continuous (fun p : Vel 3 × Vel 3 ↦ F p.1 p.2) → (∀ X V, |F X V| ≤ 1 / 2
    * A X V + 3 / 2 * ∑ i, BX i X V) ∨ (∀ X V, |F X V| ≤ 1 / 2 * A X V + 3 / 2 * ∑ i, BV i X V) ∨ (∀
    X V, |F X V| ≤ A X V) → Integrable (fun p : Vel 3 × Vel 3 ↦ F p.1 p.2) (volume.prod volume))
    (hJ0 : ∀ X : Vel 3, 0 ≤ bracket X ^ η) (hJ2pos : ∀ X : Vel 3, 0 < bracket X ^ 2) :
    Integrable (fun p : Vel 3 × Vel 3 ↦ P5 p.1 p.2) (volume.prod volume) := by
  subst hBV_def hBX_def hA hP5 hDG_def hG_def
  set G : Vel 3 × Vel 3 → ℝ := fun p ↦ g p.1 p.2 with hG_def
  set DG : Vel 3 × Vel 3 → (Vel 3 × Vel 3 →L[ℝ] ℝ) := fderiv ℝ G with hDG_def
  set P5 : PhaseFn := fun X V ↦ bracket X ^ η * (⟪V, X⟫ / bracket X ^ 2 * g X V ^ 2) with hP5
  set A : PhaseFn := fun X V ↦ bracket X ^ η * bracket V ^ 2 * g X V ^ 2 with hA
  set BX : Fin 3 → PhaseFn :=
    fun i X V ↦ bracket X ^ (η + 2) * DG (X, V) (EuclideanSpace.single i 1,
      0) ^ 2 with hBX_def
  set BV : Fin 3 → PhaseFn :=
    fun i X V ↦ bracket X ^ η * DG (X, V) (0, EuclideanSpace.single i 1) ^ 2
      with hBV_def
  refine hint P5 ((hJc.comp continuous_fst).mul (((continuous_snd.inner continuous_fst).div
    (((continuous_bracket (E := Vel 3)).comp continuous_fst).pow 2) fun p ↦ (hJ2pos p.1).ne').mul
    (hgc.pow 2))) (Or.inr (Or.inr fun X V ↦ ?_))
  have h1 : |⟪V, X⟫| / bracket X ^ 2 ≤ bracket V ^ 2 := by
    rw [div_le_iff₀ (hJ2pos X)]
    have h2 := abs_real_inner_le_norm V X
    have h3 := norm_le_bracket V
    have h4 := norm_le_bracket X
    have h5 := one_le_bracket V
    have h6 := one_le_bracket X
    calc |⟪V, X⟫| ≤ ‖V‖ * ‖X‖ := h2
      _ ≤ bracket V * bracket X := mul_le_mul h3 h4 (norm_nonneg _) (bracket_pos V).le
      _ ≤ bracket V ^ 2 * bracket X ^ 2 := by
        have hv : bracket V ≤ bracket V ^ 2 := by nlinarith
        have hx : bracket X ≤ bracket X ^ 2 := by nlinarith
        exact mul_le_mul hv hx (bracket_pos X).le (by positivity)
  simp only [hP5, hA]
  rw [abs_mul, abs_of_nonneg (hJ0 X), abs_mul, abs_div, abs_of_pos (hJ2pos X),
    abs_of_nonneg (sq_nonneg (g X V))]
  have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (g X V))
  calc bracket X ^ η * (|⟪V, X⟫| / bracket X ^ 2 * g X V ^ 2) ≤ bracket X ^ η * (bracket V ^ 2 *
      g X V ^ 2) :=
        mul_le_mul_of_nonneg_left this (hJ0 X)
    _ = _ := by ring

/-- Integrability of `P6` on phase space (step in the proof of `transport_ibp`). -/
private theorem transport_ibp_hI6 {η : ℝ} {g : PhaseFn} {G : Vel 3 × Vel 3 → ℝ}
    (hG_def : G = fun p ↦ g p.1 p.2) {DG : Vel 3 × Vel 3 → (Vel 3 × Vel 3 →L[ℝ] ℝ)}
    (hDG_def : DG = fderiv ℝ G) (hJc : Continuous fun X : Vel 3 ↦ bracket X ^ η)
    (hgc : Continuous fun p : Vel 3 × Vel 3 ↦ g p.1 p.2) {P6 : PhaseFn}
    (hP6 : P6 = fun X V ↦ bracket X ^ η * (‖X‖ ^ 2 / bracket X ^ 2 * g X V ^ 2)) {A : PhaseFn}
    (hA_def : A = fun X V ↦ bracket X ^ η * bracket V ^ 2 * g X V ^ 2) {BX : Fin 3 → PhaseFn}
    (hBX_def : BX = fun i X V ↦ bracket X ^ (η + 2) * DG (X, V) (EuclideanSpace.single i 1, 0) ^ 2)
    {BV : Fin 3 → PhaseFn}
    (hBV_def : BV = fun i X V ↦ bracket X ^ η * DG (X, V) (0, EuclideanSpace.single i 1) ^ 2)
    (hint : ∀ F : PhaseFn, Continuous (fun p : Vel 3 × Vel 3 ↦ F p.1 p.2) → (∀ X V, |F X V| ≤ 1 / 2
    * A X V + 3 / 2 * ∑ i, BX i X V) ∨ (∀ X V, |F X V| ≤ 1 / 2 * A X V + 3 / 2 * ∑ i, BV i X V) ∨ (∀
    X V, |F X V| ≤ A X V) → Integrable (fun p : Vel 3 × Vel 3 ↦ F p.1 p.2) (volume.prod volume))
    (hJ0 : ∀ X : Vel 3, 0 ≤ bracket X ^ η)
    (hgA : ∀ (X : Vel 3) V, bracket X ^ η * g X V ^ 2 ≤ A X V)
    (hJ2pos : ∀ X : Vel 3, 0 < bracket X ^ 2) :
    Integrable (fun p : Vel 3 × Vel 3 ↦ P6 p.1 p.2) (volume.prod volume) := by
  subst hBV_def hBX_def hA_def hP6 hDG_def hG_def
  set G : Vel 3 × Vel 3 → ℝ := fun p ↦ g p.1 p.2 with hG_def
  set DG : Vel 3 × Vel 3 → (Vel 3 × Vel 3 →L[ℝ] ℝ) := fderiv ℝ G with hDG_def
  set P6 : PhaseFn := fun X V ↦ bracket X ^ η * (‖X‖ ^ 2 / bracket X ^ 2 * g X V ^ 2) with hP6
  set A : PhaseFn := fun X V ↦ bracket X ^ η * bracket V ^ 2 * g X V ^ 2 with hA_def
  set BX : Fin 3 → PhaseFn :=
    fun i X V ↦ bracket X ^ (η + 2) * DG (X, V) (EuclideanSpace.single i 1,
      0) ^ 2 with hBX_def
  set BV : Fin 3 → PhaseFn :=
    fun i X V ↦ bracket X ^ η * DG (X, V) (0, EuclideanSpace.single i 1) ^ 2
      with hBV_def
  refine hint P6 ((hJc.comp continuous_fst).mul
    ((((continuous_norm.comp continuous_fst).pow 2).div
    (((continuous_bracket (E := Vel 3)).comp continuous_fst).pow 2) fun p ↦ (hJ2pos p.1).ne').mul
    (hgc.pow 2))) (Or.inr (Or.inr fun X V ↦ ?_))
  have h1 : ‖X‖ ^ 2 / bracket X ^ 2 ≤ 1 := by
    rw [div_le_one (hJ2pos X)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket X) 2
  simp only [hP6]
  rw [abs_of_nonneg (mul_nonneg (hJ0 X) (mul_nonneg (div_nonneg (sq_nonneg _)
    (hJ2pos X).le) (sq_nonneg _)))]
  refine le_trans ?_ (hgA X V)
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg (g X V))) (hJ0 X)
  rwa [one_mul] at this

/-- Integration by parts in `X` for `P1`, for almost every `V` (step in the proof of
`transport_ibp`). -/
private theorem transport_ibp_hI1ae {η : ℝ} {g : PhaseFn}
    {DG : Vel 3 × Vel 3 → (Vel 3 × Vel 3 →L[ℝ] ℝ)}
    (hdX : ∀ X V, HasFDerivAt (fun Y ↦ g Y V) ((DG (X, V)).comp (ContinuousLinearMap.inl ℝ (Vel 3)
    (Vel 3))) X) {P1 : PhaseFn} (hP1 : P1 = fun X V ↦ bracket X ^ η * (g X V * DG (X, V) (V, 0)))
    {P4 : PhaseFn} (hP4 : P4 = fun X V ↦ bracket X ^ η * g X V ^ 2) {P5 : PhaseFn}
    (hP5 : P5 = fun X V ↦ bracket X ^ η * (⟪V, X⟫ / bracket X ^ 2 * g X V ^ 2))
    (hI1 : Integrable (fun p : Vel 3 × Vel 3 ↦ P1 p.1 p.2) (volume.prod volume))
    (hI4 : Integrable (fun p : Vel 3 × Vel 3 ↦ P4 p.1 p.2) (volume.prod volume))
    (hI5 : Integrable (fun p : Vel 3 × Vel 3 ↦ P5 p.1 p.2) (volume.prod volume))
    (hfd : ∀ (ξ : Vel 3), HasFDerivAt (fun Y ↦ bracket Y ^ η) ((η * bracket ξ ^ η / bracket ξ ^ 2) •
    (innerSL ℝ : Vel 3 → Vel 3 →L[ℝ] ℝ) ξ) ξ) :
    ∀ᵐ V ∂(volume : Measure (Vel 3)), ∫ X, P1 X V = -(η / 2) * ∫ X, P5 X V := by
  filter_upwards [hI1.prod_left_ae, hI4.prod_left_ae, hI5.prod_left_ae] with V h1 h4 h5
  replace h1 : Integrable (fun X ↦ P1 X V) := h1
  replace h4 : Integrable (fun X ↦ P4 X V) := h4
  replace h5 : Integrable (fun X ↦ P5 X V) := h5
  have hgd : ∀ X, HasFDerivAt (fun Y ↦ 1 / 2 * (g Y V * g Y V)) _ X := fun X ↦
    ((hdX X V).mul (hdX X V)).const_mul (1 / 2)
  have e1 : ∀ X, fderiv ℝ (fun Y : Vel 3 ↦ bracket Y ^ η) X V * (1 / 2 * (g X V * g X V)) =
      η / 2 * P5 X V := by
    intro X
    rw [(hfd X).fderiv]
    simp only [hP5, smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm X V]
    ring
  have e2 : ∀ X : Vel 3, bracket X ^ η * fderiv ℝ (fun Y ↦ 1 / 2 * (g Y V * g Y V)) X V =
      P1 X V := by
    intro X
    rw [(hgd X).fderiv]
    simp only [hP1, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, smul_eq_mul]
    ring
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun X : Vel 3 ↦ bracket X ^ η) (g := fun Y ↦ 1 / 2 * (g Y V * g Y V)) (v := V)
    (μ := volume)
    ((h5.const_mul (η / 2)).congr (Filter.Eventually.of_forall fun X ↦ (e1 X).symm))
    (h1.congr (Filter.Eventually.of_forall fun X ↦ (e2 X).symm))
    ((h4.const_mul (1 / 2)).congr (Filter.Eventually.of_forall fun X ↦ by simp only [hP4]; ring))
    (fun X _ ↦ (hfd X).differentiableAt) (fun X _ ↦ (hgd X).differentiableAt)
  simp_rw [e1, e2] at key
  rw [key, integral_const_mul]; ring

/-- Integration by parts in `X` for `P2`, for almost every `V` (step in the proof of
`transport_ibp`). -/
private theorem transport_ibp_hI2ae {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g)
    {DG : Vel 3 × Vel 3 → (Vel 3 × Vel 3 →L[ℝ] ℝ)}
    (hdX : ∀ X V, HasFDerivAt (fun Y ↦ g Y V) ((DG (X, V)).comp (ContinuousLinearMap.inl ℝ (Vel 3)
    (Vel 3))) X) {P2 : PhaseFn} (hP2 : P2 = fun X V ↦ bracket X ^ η * (g X V * DG (X, V) (X, 0)))
    {P4 : PhaseFn} (hP4 : P4 = fun X V ↦ bracket X ^ η * g X V ^ 2) {P6 : PhaseFn}
    (hP6 : P6 = fun X V ↦ bracket X ^ η * (‖X‖ ^ 2 / bracket X ^ 2 * g X V ^ 2))
    (hI2 : Integrable (fun p : Vel 3 × Vel 3 ↦ P2 p.1 p.2) (volume.prod volume))
    (hI4 : Integrable (fun p : Vel 3 × Vel 3 ↦ P4 p.1 p.2) (volume.prod volume))
    (hI6 : Integrable (fun p : Vel 3 × Vel 3 ↦ P6 p.1 p.2) (volume.prod volume))
    (hfd : ∀ (ξ : Vel 3), HasFDerivAt (fun Y ↦ bracket Y ^ η) ((η * bracket ξ ^ η / bracket ξ ^ 2) •
    (innerSL ℝ : Vel 3 → Vel 3 →L[ℝ] ℝ) ξ) ξ) :
    ∀ᵐ V ∂(volume : Measure (Vel 3)), ∫ X, P2 X V = -(3 / 2) * (∫ X, P4 X V) - η / 2 * ∫ X, P6 X V
    := by
  filter_upwards [hI2.prod_left_ae, hI4.prod_left_ae, hI6.prod_left_ae] with V h2 h4 h6
  replace h2 : Integrable (fun X ↦ P2 X V) := h2
  replace h4 : Integrable (fun X ↦ P4 X V) := h4
  replace h6 : Integrable (fun X ↦ P6 X V) := h6
  have hHd : ∀ X, HasFDerivAt (fun Y : Vel 3 ↦ 1 / 2 * (bracket Y ^ η * (g Y V * g Y V))) _ X :=
    fun X ↦
    ((hfd X).mul ((hdX X V).mul (hdX X V))).const_mul (1 / 2)
  have hgV : ContDiff ℝ ∞ (fun Y ↦ g Y V) := hg.1.comp (contDiff_id.prodMk contDiff_const)
  have hHs : ContDiff ℝ 1 (fun Y : Vel 3 ↦ 1 / 2 * (bracket Y ^ η * (g Y V * g Y V))) :=
    (contDiff_const.mul ((contDiff_bracket_rpow η).mul (hgV.mul hgV))).of_le
      (by exact_mod_cast le_top)
  have eK : ∀ X : Vel 3, fderiv ℝ (fun Y : Vel 3 ↦ 1 / 2 * (bracket Y ^ η * (g Y V *
      g Y V))) X X =
      P2 X V + η / 2 * P6 X V := by
    intro X
    rw [(hHd X).fderiv]
    simp only [hP2, hP6, smul_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul,
      innerSL_apply_apply, real_inner_self_eq_norm_sq, Pi.mul_apply]
    ring
  have eH : ∀ X : Vel 3, 1 / 2 * (bracket X ^ η * (g X V * g X V)) = 1 / 2 * P4 X V := fun X ↦ by
    simp only [hP4]; ring
  have key := integral_fderiv_apply_self_eq_neg_three_mul_integral hHs
    ((h4.const_mul (1 / 2)).congr (Filter.Eventually.of_forall fun X ↦ (eH X).symm))
    ((h2.add (h6.const_mul (η / 2))).congr (Filter.Eventually.of_forall fun X ↦ (eK X).symm))
  have k1 : ∫ X : Vel 3, fderiv ℝ (fun Y : Vel 3 ↦ 1 / 2 * (bracket Y ^ η * (g Y V *
      g Y V))) X X =
      (∫ X, P2 X V) + η / 2 * ∫ X, P6 X V := by
    rw [integral_congr_ae (Filter.Eventually.of_forall eK), integral_add h2 (h6.const_mul _),
      integral_const_mul]
  have k2 : ∫ X : Vel 3, 1 / 2 * (bracket X ^ η * (g X V * g X V)) = 1 / 2 * ∫ X, P4 X V := by
    rw [integral_congr_ae (Filter.Eventually.of_forall eH), integral_const_mul]
  rw [k1, k2] at key
  linarith

/-- Integration by parts in `V` for `P3`, for almost every `X` (step in the proof of
`transport_ibp`). -/
private theorem transport_ibp_hI3ae {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g)
    {DG : Vel 3 × Vel 3 → (Vel 3 × Vel 3 →L[ℝ] ℝ)}
    (hdV : ∀ X V, HasFDerivAt (g X) ((DG (X, V)).comp (ContinuousLinearMap.inr ℝ (Vel 3) (Vel 3)))
    V) {P3 : PhaseFn} (hP3 : P3 = fun X V ↦ bracket X ^ η * (g X V * DG (X, V) (0, V)))
    {P4 : PhaseFn} (hP4 : P4 = fun X V ↦ bracket X ^ η * g X V ^ 2)
    (hI3 : Integrable (fun p : Vel 3 × Vel 3 ↦ P3 p.1 p.2) (volume.prod volume))
    (hI4 : Integrable (fun p : Vel 3 × Vel 3 ↦ P4 p.1 p.2) (volume.prod volume)) :
    ∀ᵐ X ∂(volume : Measure (Vel 3)), ∫ V, P3 X V = -(3 / 2) * ∫ V, P4 X V := by
  filter_upwards [hI3.prod_right_ae, hI4.prod_right_ae] with X h3 h4
  replace h3 : Integrable (fun V ↦ P3 X V) := h3
  replace h4 : Integrable (fun V ↦ P4 X V) := h4
  have hhd : ∀ V, HasFDerivAt (fun W ↦ 1 / 2 * (bracket X ^ η * (g X W * g X W))) _ V := fun V ↦
    (((hdV X V).mul (hdV X V)).const_mul (bracket X ^ η)).const_mul (1 / 2)
  have hgX : ContDiff ℝ ∞ (g X) := hg.1.comp (contDiff_const.prodMk contDiff_id)
  have hhs : ContDiff ℝ 1 (fun W ↦ 1 / 2 * (bracket X ^ η * (g X W * g X W))) :=
    (contDiff_const.mul (contDiff_const.mul (hgX.mul hgX))).of_le (by exact_mod_cast le_top)
  have eK : ∀ V, fderiv ℝ (fun W ↦ 1 / 2 * (bracket X ^ η * (g X W * g X W))) V V = P3 X V := by
    intro V
    rw [(hhd V).fderiv]
    simp only [hP3, smul_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, smul_eq_mul]
    ring
  have eH : ∀ V, 1 / 2 * (bracket X ^ η * (g X V * g X V)) = 1 / 2 * P4 X V := fun V ↦ by
    simp only [hP4]; ring
  have key := integral_fderiv_apply_self_eq_neg_three_mul_integral hhs
    ((h4.const_mul (1 / 2)).congr (Filter.Eventually.of_forall fun V ↦ (eH V).symm))
    (h3.congr (Filter.Eventually.of_forall fun V ↦ (eK V).symm))
  simp_rw [eK, eH] at key
  rw [key, integral_const_mul]; ring

/-- The left-hand side in terms of the integrals of `P1`, `P2`, `P3` and `P4` (step in the proof of
`transport_ibp`). -/
private theorem transport_ibp_hL {η : ℝ} {g : PhaseFn} {G : Vel 3 × Vel 3 → ℝ}
    (hG_def : G = fun p ↦ g p.1 p.2) {DG : Vel 3 × Vel 3 → (Vel 3 × Vel 3 →L[ℝ] ℝ)}
    (hDG_def : DG = fderiv ℝ G) {P1 : PhaseFn}
    (hP1 : P1 = fun X V ↦ bracket X ^ η * (g X V * DG (X, V) (V, 0))) {P2 : PhaseFn}
    (hP2 : P2 = fun X V ↦ bracket X ^ η * (g X V * DG (X, V) (X, 0))) {P3 : PhaseFn}
    (hP3 : P3 = fun X V ↦ bracket X ^ η * (g X V * DG (X, V) (0, V))) {P4 : PhaseFn}
    (hP4 : P4 = fun X V ↦ bracket X ^ η * g X V ^ 2)
    (hI1 : Integrable (fun p : Vel 3 × Vel 3 ↦ P1 p.1 p.2) (volume.prod volume))
    (hI2 : Integrable (fun p : Vel 3 × Vel 3 ↦ P2 p.1 p.2) (volume.prod volume))
    (hI3 : Integrable (fun p : Vel 3 × Vel 3 ↦ P3 p.1 p.2) (volume.prod volume))
    (hI4 : Integrable (fun p : Vel 3 × Vel 3 ↦ P4 p.1 p.2) (volume.prod volume)) {I : PhaseFn → ℝ}
    (hI_def : I = fun P ↦ ∫ p : Vel 3 × Vel 3, P p.1 p.2 ∂(volume.prod volume))
    (hT : ∀ X V, B.transport g X V = DG (X, V) (V, 0) + B.cx * DG (X, V) (X, 0) + B.cv * DG (X, V)
    (0, V)) : ∫ X : Vel 3, bracket X ^ η * ∫ V : Vel 3, (B.transport g X V - 3 / 2 * B.cv * g X V) *
    g X V = I P1 + B.cx * I P2 + B.cv * I P3 - 3 / 2 * B.cv * I P4 := by
  subst hI_def hP4 hP3 hP2 hP1 hDG_def hG_def
  set G : Vel 3 × Vel 3 → ℝ := fun p ↦ g p.1 p.2 with hG_def
  set DG : Vel 3 × Vel 3 → (Vel 3 × Vel 3 →L[ℝ] ℝ) := fderiv ℝ G with hDG_def
  set P1 : PhaseFn := fun X V ↦ bracket X ^ η * (g X V * DG (X, V) (V, 0)) with hP1
  set P2 : PhaseFn := fun X V ↦ bracket X ^ η * (g X V * DG (X, V) (X, 0)) with hP2
  set P3 : PhaseFn := fun X V ↦ bracket X ^ η * (g X V * DG (X, V) (0, V)) with hP3
  set P4 : PhaseFn := fun X V ↦ bracket X ^ η * g X V ^ 2 with hP4
  set I : PhaseFn → ℝ := fun P ↦ ∫ p : Vel 3 × Vel 3, P p.1 p.2 ∂(volume.prod volume) with hI_def
  have hpt : ∀ (X : Vel 3) V, bracket X ^ η * ((B.transport g X V - 3 / 2 * B.cv * g X V) *
      g X V) =
      P1 X V + B.cx * P2 X V + B.cv * P3 X V - 3 / 2 * B.cv * P4 X V := by
    intro X V
    rw [hT]; simp only [hP1, hP2, hP3, hP4]; ring
  have hQ0 : Integrable (fun p : Vel 3 × Vel 3 ↦ P1 p.1 p.2 + B.cx * P2 p.1 p.2)
      (volume.prod volume) := hI1.add (hI2.const_mul B.cx)
  have hQ1 : Integrable (fun p : Vel 3 × Vel 3 ↦ P1 p.1 p.2 + B.cx * P2 p.1 p.2 +
      B.cv * P3 p.1 p.2) (volume.prod volume) := hQ0.add (hI3.const_mul B.cv)
  have hQ : Integrable (fun p : Vel 3 × Vel 3 ↦ P1 p.1 p.2 + B.cx * P2 p.1 p.2 +
      B.cv * P3 p.1 p.2 - 3 / 2 * B.cv * P4 p.1 p.2) (volume.prod volume) :=
    hQ1.sub (hI4.const_mul (3 / 2 * B.cv))
  calc _ = ∫ X : Vel 3, ∫ V : Vel 3,
        (P1 X V + B.cx * P2 X V + B.cv * P3 X V - 3 / 2 * B.cv * P4 X V) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
        simp only
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ hpt X V)
    _ = ∫ p : Vel 3 × Vel 3, (P1 p.1 p.2 + B.cx * P2 p.1 p.2 + B.cv * P3 p.1 p.2 -
        3 / 2 * B.cv * P4 p.1 p.2) ∂(volume.prod volume) := (integral_prod _ hQ).symm
    _ = _ := by
        rw [integral_sub hQ1 (hI4.const_mul _),
          integral_add hQ0 (hI3.const_mul _),
          integral_add hI1 (hI2.const_mul _), integral_const_mul, integral_const_mul,
          integral_const_mul]

/-- The right-hand side in terms of the integrals of `P4`, `P5` and `P6` (step in the proof of
`transport_ibp`). -/
private theorem transport_ibp_hR {η : ℝ} {g P4 : PhaseFn}
    (hP4 : P4 = fun X V ↦ bracket X ^ η * g X V ^ 2) {P5 : PhaseFn}
    (hP5 : P5 = fun X V ↦ bracket X ^ η * (⟪V, X⟫ / bracket X ^ 2 * g X V ^ 2)) {P6 : PhaseFn}
    (hP6 : P6 = fun X V ↦ bracket X ^ η * (‖X‖ ^ 2 / bracket X ^ 2 * g X V ^ 2))
    (hI4 : Integrable (fun p : Vel 3 × Vel 3 ↦ P4 p.1 p.2) (volume.prod volume))
    (hI5 : Integrable (fun p : Vel 3 × Vel 3 ↦ P5 p.1 p.2) (volume.prod volume))
    (hI6 : Integrable (fun p : Vel 3 × Vel 3 ↦ P6 p.1 p.2) (volume.prod volume)) {I : PhaseFn → ℝ}
    (hI_def : I = fun P ↦ ∫ p : Vel 3 × Vel 3, P p.1 p.2 ∂(volume.prod volume)) : ∫ X : Vel 3, ∫ V :
    Vel 3, bracket X ^ η * ((6 * B.cv + 3 * B.cx + η * B.cx * (‖X‖ ^ 2 / bracket X ^ 2) + η * (⟪V,
    X⟫ / bracket X ^ 2)) * g X V ^ 2) =
        (6 * B.cv + 3 * B.cx) * I P4 + η * B.cx * I P6 + η * I P5 := by
  subst hI_def hP6 hP5 hP4
  set P4 : PhaseFn := fun X V ↦ bracket X ^ η * g X V ^ 2 with hP4
  set P5 : PhaseFn := fun X V ↦ bracket X ^ η * (⟪V, X⟫ / bracket X ^ 2 * g X V ^ 2) with hP5
  set P6 : PhaseFn := fun X V ↦ bracket X ^ η * (‖X‖ ^ 2 / bracket X ^ 2 * g X V ^ 2) with hP6
  set I : PhaseFn → ℝ := fun P ↦ ∫ p : Vel 3 × Vel 3, P p.1 p.2 ∂(volume.prod volume) with hI_def
  have hpt : ∀ (X : Vel 3) V, bracket X ^ η * ((6 * B.cv + 3 * B.cx +
      η * B.cx * (‖X‖ ^ 2 / bracket X ^ 2) + η * (⟪V, X⟫ / bracket X ^ 2)) * g X V ^ 2) =
      (6 * B.cv + 3 * B.cx) * P4 X V + η * B.cx * P6 X V + η * P5 X V := by
    intro X V; simp only [hP4, hP5, hP6]; ring
  have hQ1 : Integrable (fun p : Vel 3 × Vel 3 ↦ (6 * B.cv + 3 * B.cx) * P4 p.1 p.2 +
      η * B.cx * P6 p.1 p.2) (volume.prod volume) :=
    (hI4.const_mul (6 * B.cv + 3 * B.cx)).add (hI6.const_mul (η * B.cx))
  have hQ : Integrable (fun p : Vel 3 × Vel 3 ↦ (6 * B.cv + 3 * B.cx) * P4 p.1 p.2 +
      η * B.cx * P6 p.1 p.2 + η * P5 p.1 p.2) (volume.prod volume) :=
    hQ1.add (hI5.const_mul η)
  calc _ = ∫ X : Vel 3, ∫ V : Vel 3,
        ((6 * B.cv + 3 * B.cx) * P4 X V + η * B.cx * P6 X V + η * P5 X V) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
        exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ hpt X V)
    _ = ∫ p : Vel 3 × Vel 3, ((6 * B.cv + 3 * B.cx) * P4 p.1 p.2 + η * B.cx * P6 p.1 p.2 +
        η * P5 p.1 p.2) ∂(volume.prod volume) := (integral_prod _ hQ).symm
    _ = _ := by
        rw [integral_add hQ1 (hI5.const_mul _),
          integral_add (hI4.const_mul _) (hI6.const_mul _), integral_const_mul,
          integral_const_mul, integral_const_mul]

/-- **Integration by parts for the transport operator** (proof of BCGJVY Lemma 6.6):
`⟨(T − (3/2)c̄_v) g, g⟩_{Y_η} = −½ ∬ (6c̄_v + 3c̄_x + ηc̄_x|X|²⟨X⟩⁻² + η V·X ⟨X⟩⁻²) ⟨X⟩^η g²`,
from `∬ ⟨X⟩^η T(g²) = −∬ [div_X(⟨X⟩^η (V + c̄_x X)) + div_V(⟨X⟩^η c̄_v V)] g²`.
A calculus identity (Fubini and integration by parts in `X` and in `V`, the boundary terms
vanishing by the decay built into `IsPhaseRegular`). -/
theorem transport_ibp {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) :
    ∫ X, bracket X ^ η * ∫ V, (B.transport g X V - 3 / 2 * B.cv * g X V) * g X V =
      -(1 / 2) * ∫ X, ∫ V, bracket X ^ η * ((6 * B.cv + 3 * B.cx + η * B.cx * (‖X‖ ^ 2 /
          bracket X ^ 2) +
        η * (⟪V, X⟫ / bracket X ^ 2)) * g X V ^ 2) := by
  set G : Vel 3 × Vel 3 → ℝ := fun p ↦ g p.1 p.2 with hG_def
  have hGs : ContDiff ℝ ∞ G := hg.1
  set DG : Vel 3 × Vel 3 → (Vel 3 × Vel 3 →L[ℝ] ℝ) := fderiv ℝ G with hDG_def
  have hDGc : Continuous DG := hGs.continuous_fderiv (by simp)
  have hGd : ∀ p, HasFDerivAt G (DG p) p := fun p ↦ (hGs.differentiable (by simp) p).hasFDerivAt
  have hdX : ∀ X V, HasFDerivAt (fun Y ↦ g Y V)
      ((DG (X, V)).comp (ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3))) X := by
    intro X V
    have hin : HasFDerivAt (fun Z : Vel 3 ↦ (Z, V))
        (ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3)) X :=
      (hasFDerivAt_id X).prodMk (hasFDerivAt_const V X)
    exact (hGd (X, V)).comp X hin
  have hdV : ∀ X V, HasFDerivAt (g X)
      ((DG (X, V)).comp (ContinuousLinearMap.inr ℝ (Vel 3) (Vel 3))) V := by
    intro X V
    have hin : HasFDerivAt (fun Z : Vel 3 ↦ (X, Z))
        (ContinuousLinearMap.inr ℝ (Vel 3) (Vel 3)) V :=
      (hasFDerivAt_const X V).prodMk (hasFDerivAt_id V)
    exact (hGd (X, V)).comp V hin
  have hJc : Continuous fun X : Vel 3 ↦ bracket X ^ η :=
    continuous_bracket.rpow_const fun X ↦ Or.inl (bracket_pos X).ne'
  have hgc : Continuous fun p : Vel 3 × Vel 3 ↦ g p.1 p.2 := hg.1.continuous
  -- the pieces
  set P1 : PhaseFn := fun X V ↦ bracket X ^ η * (g X V * DG (X, V) (V, 0)) with hP1
  set P2 : PhaseFn := fun X V ↦ bracket X ^ η * (g X V * DG (X, V) (X, 0)) with hP2
  set P3 : PhaseFn := fun X V ↦ bracket X ^ η * (g X V * DG (X, V) (0, V)) with hP3
  set P4 : PhaseFn := fun X V ↦ bracket X ^ η * g X V ^ 2 with hP4
  set P5 : PhaseFn := fun X V ↦ bracket X ^ η * (⟪V, X⟫ / bracket X ^ 2 * g X V ^ 2) with hP5
  set P6 : PhaseFn := fun X V ↦ bracket X ^ η * (‖X‖ ^ 2 / bracket X ^ 2 * g X V ^ 2) with hP6
  -- the finite weighted norms
  set A : PhaseFn := fun X V ↦ bracket X ^ η * bracket V ^ 2 * g X V ^ 2 with hA
  set BX : Fin 3 → PhaseFn := fun i X V ↦
    bracket X ^ (η + 2) * DG (X, V) (EuclideanSpace.single i 1, 0) ^ 2 with hBX
  set BV : Fin 3 → PhaseFn := fun i X V ↦
    bracket X ^ η * DG (X, V) (0, EuclideanSpace.single i 1) ^ 2 with hBV
  have hAf : ∫⁻ X, ∫⁻ V, ENNReal.ofReal (A X V) < ⊤ := by
    have h := hg.2 0 0 2
    simpa [FMAux.miabs_zero, pdXV_zero_ml] using h
  have hpdX : ∀ i X V, pdXV (Pi.single i 1) 0 g X V = DG (X, V) (EuclideanSpace.single i 1, 0) := by
    intro i X V
    have h1 : pdXV (Pi.single i 1) 0 g = pdX i g := by fin_cases i <;> simp [pdXV]
    rw [h1]
    change fderiv ℝ (fun Y ↦ g Y V) X (EuclideanSpace.single i 1) = _
    rw [(hdX X V).fderiv]; rfl
  have hpdV : ∀ i X V, pdXV 0 (Pi.single i 1) g X V = DG (X, V) (0, EuclideanSpace.single i 1) := by
    intro i X V
    rw [pdXV_single_ml]
    change fderiv ℝ (g X) V (EuclideanSpace.single i 1) = _
    rw [(hdV X V).fderiv]; rfl
  have habs1 : ∀ i : Fin 3, MI.abs (Pi.single i 1) = 1 := by
    intro i; fin_cases i <;> simp [MI.abs]
  have hBXf : ∀ i, ∫⁻ X, ∫⁻ V, ENNReal.ofReal (BX i X V) < ⊤ := by
    intro i
    have h := hg.2 (Pi.single i 1) 0 0
    simp only [hpdX, habs1, pow_zero, mul_one, Nat.cast_one] at h
    exact h
  have hBVf : ∀ i, ∫⁻ X, ∫⁻ V, ENNReal.ofReal (BV i X V) < ⊤ := by
    intro i
    have h := hg.2 0 (Pi.single i 1) 0
    simp only [hpdV, FMAux.miabs_zero, pow_zero, mul_one, Nat.cast_zero, mul_zero, add_zero] at h
    exact h
  -- continuity
  have hDGc' : Continuous fun p : Vel 3 × Vel 3 ↦ DG (p.1, p.2) := hDGc
  have hAc : Continuous fun p : Vel 3 × Vel 3 ↦ A p.1 p.2 :=
    ((hJc.comp continuous_fst).mul ((continuous_bracket.comp continuous_snd).pow 2)).mul
      (hgc.pow 2)
  have hBXc : ∀ i, Continuous fun p : Vel 3 × Vel 3 ↦ BX i p.1 p.2 := fun i ↦
    (((continuous_bracket.rpow_const fun X ↦ Or.inl (bracket_pos X).ne').comp
      continuous_fst).mul ((hDGc'.clm_apply continuous_const).pow 2))
  have hBVc : ∀ i, Continuous fun p : Vel 3 × Vel 3 ↦ BV i p.1 p.2 := fun i ↦
    ((hJc.comp continuous_fst).mul ((hDGc'.clm_apply continuous_const).pow 2))
  have hA0 : ∀ X V, 0 ≤ A X V := fun X V ↦ mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (bracket_pos X).le _) (pow_nonneg (bracket_pos V).le _)) (sq_nonneg _)
  have hBX0 : ∀ i X V, 0 ≤ BX i X V := fun i X V ↦
    mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (sq_nonneg _)
  have hBV0 : ∀ i X V, 0 ≤ BV i X V := fun i X V ↦
    mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (sq_nonneg _)
  have hJJ : ∀ X : Vel 3, bracket X ^ η ≤ bracket X ^ (η + 2) := fun X ↦
    Real.rpow_le_rpow_of_exponent_le (one_le_bracket X) (by linarith)
  have hJ2 : ∀ X : Vel 3, bracket X ^ η * bracket X ^ 2 = bracket X ^ (η + 2) := fun X ↦ by
    rw [Real.rpow_add (bracket_pos X), Real.rpow_two]
  have hLX : ∀ X V u, DG (X, V) (u, 0) =
      ((DG (X, V)).comp (ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3))) u := fun _ _ _ ↦ rfl
  have hLV : ∀ X V u, DG (X, V) (0, u) =
      ((DG (X, V)).comp (ContinuousLinearMap.inr ℝ (Vel 3) (Vel 3))) u := fun _ _ _ ↦ rfl
  have hVJ : ∀ V : Vel 3, 1 ≤ bracket V ^ 2 := fun V ↦ one_le_pow₀ (one_le_bracket V)
  -- integrability on phase space
  have hint : ∀ F : PhaseFn, Continuous (fun p : Vel 3 × Vel 3 ↦ F p.1 p.2) → (∀ X V, |F X V| ≤ 1 /
      2 * A X V + 3 / 2 * ∑ i, BX i X V) ∨ (∀ X V, |F X V| ≤ 1 / 2 * A X V + 3 / 2 * ∑ i, BV i X V)
      ∨ (∀ X V, |F X V| ≤ A X V) → Integrable (fun p : Vel 3 × Vel 3 ↦ F p.1 p.2) (volume.prod
      volume) := transport_ibp_hint hAf hBXf hBVf hAc hBXc hBVc hA0 hBX0 hBV0
  have hJ0 : ∀ X : Vel 3, 0 ≤ bracket X ^ η := fun X ↦ Real.rpow_nonneg (bracket_pos X).le _
  have hI1 : Integrable (fun p : Vel 3 × Vel 3 ↦ P1 p.1 p.2) (volume.prod volume) := by
    refine hint P1 ((hJc.comp continuous_fst).mul (hgc.mul (hDGc'.clm_apply
      (continuous_snd.prodMk continuous_const)))) (Or.inl fun X V ↦ ?_)
    have h := abs_mul_clm_le_ml ((DG (X, V)).comp (ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3)))
      (g X V) (norm_le_bracket V)
    rw [← hLX] at h
    simp only [← hLX] at h
    simp only [hP1, hA, hBX]
    rw [abs_mul, abs_of_nonneg (hJ0 X)]
    refine (mul_le_mul_of_nonneg_left h (hJ0 X)).trans ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (le_of_eq (by ring)) (Finset.sum_le_sum fun i _ ↦ ?_)
    nlinarith [hJJ X, sq_nonneg (DG (X, V) (EuclideanSpace.single i 1, 0))]
  have hgA : ∀ (X : Vel 3) V, bracket X ^ η * g X V ^ 2 ≤ A X V := fun X V ↦ by
    simp only [hA]
    have := mul_le_mul_of_nonneg_left (hVJ V) (mul_nonneg (hJ0 X) (sq_nonneg (g X V)))
    nlinarith
  have hI2 : Integrable (fun p : Vel 3 × Vel 3 ↦ P2 p.1 p.2) (volume.prod volume) :=
      transport_ibp_hI2 rfl rfl hJc hgc hP2 hA hBX rfl hDGc' hJ2 hLX hint hJ0 hgA
  have hI3 : Integrable (fun p : Vel 3 × Vel 3 ↦ P3 p.1 p.2) (volume.prod volume) := by
    refine hint P3 ((hJc.comp continuous_fst).mul (hgc.mul (hDGc'.clm_apply
      (continuous_const.prodMk continuous_snd)))) (Or.inr (Or.inl fun X V ↦ ?_))
    have h := abs_mul_clm_le_ml ((DG (X, V)).comp (ContinuousLinearMap.inr ℝ (Vel 3) (Vel 3)))
      (g X V) (norm_le_bracket V)
    simp only [← hLV] at h
    simp only [hP3, hA, hBV]
    rw [abs_mul, abs_of_nonneg (hJ0 X)]
    refine (mul_le_mul_of_nonneg_left h (hJ0 X)).trans (le_of_eq ?_)
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hI4 : Integrable (fun p : Vel 3 × Vel 3 ↦ P4 p.1 p.2) (volume.prod volume) := by
    refine hint P4 ((hJc.comp continuous_fst).mul (hgc.pow 2)) (Or.inr (Or.inr fun X V ↦ ?_))
    rw [abs_of_nonneg (mul_nonneg (hJ0 X) (sq_nonneg _))]
    exact hgA X V
  have hJ2pos : ∀ X : Vel 3, 0 < bracket X ^ 2 := fun X ↦ pow_pos (bracket_pos X) 2
  have hI5 : Integrable (fun p : Vel 3 × Vel 3 ↦ P5 p.1 p.2) (volume.prod volume) :=
      transport_ibp_hI5 rfl rfl hJc hgc hP5 hA rfl rfl hint hJ0 hJ2pos
  have hI6 : Integrable (fun p : Vel 3 × Vel 3 ↦ P6 p.1 p.2) (volume.prod volume) :=
      transport_ibp_hI6 rfl rfl hJc hgc hP6 rfl rfl rfl hint hJ0 hgA hJ2pos
  -- the three integrations by parts
  have hfd := hasFDerivAt_bracket_rpow (E := Vel 3) η
  have hI1ae : ∀ᵐ V ∂(volume : Measure (Vel 3)), ∫ X, P1 X V = -(η / 2) * ∫ X, P5 X V :=
      transport_ibp_hI1ae hdX hP1 hP4 hP5 hI1 hI4 hI5 hfd
  have hI2ae : ∀ᵐ V ∂(volume : Measure (Vel 3)), ∫ X, P2 X V = -(3 / 2) * (∫ X, P4 X V) - η / 2 * ∫
      X, P6 X V := transport_ibp_hI2ae hg hdX hP2 hP4 hP6 hI2 hI4 hI6 hfd
  have hI3ae : ∀ᵐ X ∂(volume : Measure (Vel 3)), ∫ V, P3 X V = -(3 / 2) * ∫ V, P4 X V :=
      transport_ibp_hI3ae hg hdV hP3 hP4 hI3 hI4
  -- assembling on phase space
  set I : PhaseFn → ℝ := fun P ↦ ∫ p : Vel 3 × Vel 3, P p.1 p.2 ∂(volume.prod volume) with hIdef
  have hVX : ∀ P : PhaseFn, Integrable (fun p : Vel 3 × Vel 3 ↦ P p.1 p.2) (volume.prod volume) →
      ∫ V : Vel 3, ∫ X : Vel 3, P X V = I P := fun P hP ↦ (integral_prod_symm _ hP).symm
  have hXV : ∀ P : PhaseFn, Integrable (fun p : Vel 3 × Vel 3 ↦ P p.1 p.2) (volume.prod volume) →
      ∫ X : Vel 3, ∫ V : Vel 3, P X V = I P := fun P hP ↦ (integral_prod _ hP).symm
  have e1 : I P1 = -(η / 2) * I P5 := by
    rw [← hVX P1 hI1, ← hVX P5 hI5, integral_congr_ae hI1ae, integral_const_mul]
  have e2 : I P2 = -(3 / 2) * I P4 - η / 2 * I P6 := by
    have h4 : Integrable (fun V ↦ ∫ X, P4 X V) := hI4.integral_prod_right
    have h6 : Integrable (fun V ↦ ∫ X, P6 X V) := hI6.integral_prod_right
    rw [← hVX P2 hI2, ← hVX P4 hI4, ← hVX P6 hI6, integral_congr_ae hI2ae,
      integral_sub (h4.const_mul _) (h6.const_mul _), integral_const_mul, integral_const_mul]
  have e3 : I P3 = -(3 / 2) * I P4 := by
    rw [← hXV P3 hI3, ← hXV P4 hI4, integral_congr_ae hI3ae, integral_const_mul]
  have hT : ∀ X V, B.transport g X V =
      DG (X, V) (V, 0) + B.cx * DG (X, V) (X, 0) + B.cv * DG (X, V) (0, V) := by
    intro X V
    simp only [transport]
    rw [(hdX X V).fderiv, (hdV X V).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply]
    have h1 : ((V + B.cx • X, (0 : Vel 3)) : Vel 3 × Vel 3) = (V, 0) + B.cx • (X, 0) := by
      ext <;> simp
    have h2 : (((0 : Vel 3), B.cv • V) : Vel 3 × Vel 3) = B.cv • (0, V) := by ext <;> simp
    rw [h1, h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hL : ∫ X : Vel 3, bracket X ^ η * ∫ V : Vel 3, (B.transport g X V - 3 / 2 * B.cv * g X V) * g
      X V = I P1 + B.cx * I P2 + B.cv * I P3 - 3 / 2 * B.cv * I P4 := transport_ibp_hL B rfl rfl hP1
      hP2 hP3 hP4 hI1 hI2 hI3 hI4 rfl hT
  have hR : ∫ X : Vel 3, ∫ V : Vel 3, bracket X ^ η * ((6 * B.cv + 3 * B.cx + η * B.cx * (‖X‖ ^ 2 /
      bracket X ^ 2) + η * (⟪V, X⟫ / bracket X ^ 2)) * g X V ^ 2) = (6 * B.cv + 3 * B.cx) * I P4 + η
      * B.cx * I P6 + η * I P5 := transport_ibp_hR B hP4 hP5 hP6 hI4 hI5 hI6 rfl
  change ∫ X : Vel 3, bracket X ^ η * ∫ V : Vel 3, (B.transport g X V - 3 / 2 * B.cv * g X V) *
      g X V = -(1 / 2) * ∫ X : Vel 3, ∫ V : Vel 3, bracket X ^ η * ((6 * B.cv + 3 * B.cx +
        η * B.cx * (‖X‖ ^ 2 / bracket X ^ 2) + η * (⟪V, X⟫ / bracket X ^ 2)) * g X V ^ 2)
  rw [hL, hR, e1, e2, e3]
  ring

end Background

/-- The cubic polynomials `b₀ + ⟪b₁, u⟫ + b₂|u|² + |u|²⟪b₃, u⟫ + ⟪u, B₄u⟫` (the `V̊`-structure of
`2d_M + d̃_M`). -/
def ddPoly (b0 : ℝ) (b1 : Vel 3) (b2 : ℝ) (b3 : Vel 3) (B4 : Vel 3 →L[ℝ] Vel 3) (u : Vel 3) : ℝ :=
  b0 + ⟪b1, u⟫ + b2 * ‖u‖ ^ 2 + ‖u‖ ^ 2 * ⟪b3, u⟫ + ⟪u, B4 u⟫

/-- `ddPoly b0 b1 b2 b3 B4` is continuous and grows at most polynomially in velocity. -/
theorem polyGrowth_ddPoly (b0 : ℝ) (b1 : Vel 3) (b2 : ℝ) (b3 : Vel 3) (B4 : Vel 3 →L[ℝ] Vel 3) :
    PolyGrowth (ddPoly b0 b1 b2 b3 B4) := by
  unfold ddPoly
  have h4 : PolyGrowth fun u : Vel 3 ↦ B4 u :=
    ⟨B4.continuous, ‖B4‖, 1, fun u ↦ by
      rw [pow_one]
      exact (B4.le_opNorm u).trans (by gcongr; linarith [norm_nonneg u])⟩
  have hid : PolyGrowth fun u : Vel 3 ↦ u := PolyGrowth.id
  have hn : PolyGrowth fun u : Vel 3 ↦ ‖u‖ ^ 2 := hid.norm.pow 2
  exact ((((PolyGrowth.const b0).add ((PolyGrowth.const b1).inner hid)).add
    ((PolyGrowth.const b2).mul hn)).add (hn.mul ((PolyGrowth.const b3).inner hid))).add
    (hid.inner h4)

/-- **Moments of `ddPoly`**: `∫ ddPoly(b; u) q(u) µ(u) du` is linear in the coefficients. -/
theorem integral_ddPoly_mu {q : Vel 3 → ℝ} (hq : PolyGrowth q) :
    ∃ (μ0 μ2 : ℝ) (v1 v3 : Vel 3) (T : (Vel 3 →L[ℝ] Vel 3) →L[ℝ] ℝ), ∀ b0 b1 b2 b3 B4,
      ∫ u, ddPoly b0 b1 b2 b3 B4 u * (q u * mu u) =
        b0 * μ0 + ⟪b1, v1⟫ + b2 * μ2 + ⟪b3, v3⟫ + T B4 := by
  have hθ : (0 : ℝ) < 3 / 5 := by norm_num
  have hI : ∀ {f : Vel 3 → ℝ}, PolyGrowth f → Integrable fun u ↦ f u * (q u * mu u) := by
    intro f hf
    refine ((hf.mul hq).integrable_maxwellian_mul (ρ := 1) (u := 0) hθ).congr
      (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [mu]; ring
  have hIv : ∀ {f : Vel 3 → ℝ}, PolyGrowth f → Integrable fun u ↦ (f u * (q u * mu u)) • u := by
    intro f hf
    refine (((hf.mul hq).smul PolyGrowth.id).integrable_maxwellian_smul (ρ := 1) (u := 0)
      hθ).congr (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [mu, smul_smul]; ring_nf
  have hid : PolyGrowth fun u : Vel 3 ↦ u := PolyGrowth.id
  have hn : PolyGrowth fun u : Vel 3 ↦ ‖u‖ ^ 2 := hid.norm.pow 2
  have hQ : ∀ B4 : Vel 3 →L[ℝ] Vel 3, PolyGrowth fun u : Vel 3 ↦ ⟪u, B4 u⟫ := fun B4 ↦
    hid.inner ⟨B4.continuous, ‖B4‖, 1, fun u ↦ by
      rw [pow_one]
      exact (B4.le_opNorm u).trans (by gcongr; linarith [norm_nonneg u])⟩
  set Tl : (Vel 3 →L[ℝ] Vel 3) →ₗ[ℝ] ℝ :=
    { toFun := fun B4 ↦ ∫ u, ⟪u, B4 u⟫ * (q u * mu u)
      map_add' := fun A B ↦ by
        simp only [add_apply, inner_add_right, add_mul]
        exact integral_add (hI (hQ A)) (hI (hQ B))
      map_smul' := fun c A ↦ by
        simp only [smul_apply, real_inner_smul_right, mul_assoc,
          integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  refine ⟨∫ u, q u * mu u, ∫ u, ‖u‖ ^ 2 * (q u * mu u), ∫ u, (q u * mu u) • u,
    ∫ u, (‖u‖ ^ 2 * (q u * mu u)) • u, LinearMap.toContinuousLinearMap Tl,
    fun b0 b1 b2 b3 B4 ↦ ?_⟩
  have i0 := hI (PolyGrowth.const b0)
  have i1 := hI ((PolyGrowth.const b1).inner hid)
  have i2 := hI ((PolyGrowth.const b2).mul hn)
  have i3 := hI (hn.mul ((PolyGrowth.const b3).inner hid))
  have i4 := hI (hQ B4)
  have e : ∀ u, ddPoly b0 b1 b2 b3 B4 u * (q u * mu u) =
      b0 * (q u * mu u) + ⟪b1, u⟫ * (q u * mu u) + b2 * ‖u‖ ^ 2 * (q u * mu u) +
        ‖u‖ ^ 2 * ⟪b3, u⟫ * (q u * mu u) + ⟪u, B4 u⟫ * (q u * mu u) := fun u ↦ by
    unfold ddPoly; ring
  simp_rw [e]
  have j1 : Integrable fun u ↦ b0 * (q u * mu u) + ⟪b1, u⟫ * (q u * mu u) := i0.add i1
  have j2 : Integrable fun u ↦ b0 * (q u * mu u) + ⟪b1, u⟫ * (q u * mu u) +
      b2 * ‖u‖ ^ 2 * (q u * mu u) := j1.add i2
  have j3 : Integrable fun u ↦ b0 * (q u * mu u) + ⟪b1, u⟫ * (q u * mu u) +
      b2 * ‖u‖ ^ 2 * (q u * mu u) + ‖u‖ ^ 2 * ⟪b3, u⟫ * (q u * mu u) := j2.add i3
  rw [integral_add j3 i4, integral_add j2 i3, integral_add j1 i2, integral_add i0 i1]
  have h1 : ∫ u, ⟪b1, u⟫ * (q u * mu u) = ⟪b1, ∫ u, (q u * mu u) • u⟫ := by
    have hv := hIv (PolyGrowth.const (1 : ℝ))
    simp only [one_mul] at hv
    rw [← integral_inner hv]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
      simp only [real_inner_smul_right]; ring)
  have h3 : ∫ u, ‖u‖ ^ 2 * ⟪b3, u⟫ * (q u * mu u) = ⟪b3, ∫ u, (‖u‖ ^ 2 * (q u * mu u)) • u⟫ := by
    rw [← integral_inner (hIv hn)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
      simp only [real_inner_smul_right]; ring)
  rw [h1, h3]
  simp only [mul_assoc, integral_const_mul]
  rfl

end KineticTheory.Implosion
