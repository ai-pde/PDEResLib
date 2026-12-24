import PDEResLib.KineticTheory.Landau.Implosion.LocalExistence.Theorem101
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket

/-!
# Local well-posedness: Lemma 10.4 (BCGJVY App. C.4)

Part of `KineticTheory/Equations/Landau/Implosion/LocalExistence.lean`. Auxiliary calculus on phase space
(`lwp_*`) and Lemma 10.4: the weighted diffusion `deltaW` (10.24), `deltaW_inner`,
`deltaW_inner_k` (10.25a)–(10.25b).
-/

open MeasureTheory Real Set Filter Topology
open PDEResLib (bracket bracket_pos contDiff_bracket contDiff_bracket_rpow)
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion (div3 velField)

section Augmented

variable {γ : ℝ} {hγ : 0 ≤ γ} {hc : LandauCoercive γ} {ht : LandauTrilinear γ} {B : Background}
  {Wt : SpatialWeight} {P : Parameters B (landau γ hγ hc ht)}
variable (H : MacroStability B (landau γ hγ hc ht) Wt P) {B' : Background} {ε₀ gflag : ℝ}
  {W1 : ℝ → MacroField}

/-! ### Calculus on phase space (auxiliary) -/

/-- `∂_{Xᵢ} f` as a directional derivative on phase space. -/
theorem lwp_pdX_eq {f : PhaseFn} (hf : Differentiable ℝ (fun p : Vel 3 × Vel 3 => f p.1 p.2))
    (i : Fin 3) (X V : Vel 3) :
    pdX i f X V = fderiv ℝ (fun p : Vel 3 × Vel 3 => f p.1 p.2) (X, V)
      (EuclideanSpace.single i 1, 0) := by
  have h := ((hf (X, V)).hasFDerivAt.comp X (hasFDerivAt_prodMk_left (𝕜 := ℝ) X V)).fderiv
  unfold pdX
  exact congrArg (fun L : Vel 3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) h

/-- `∂_{Vᵢ} f` as a directional derivative on phase space. -/
theorem lwp_pdV_eq {f : PhaseFn} (hf : Differentiable ℝ (fun p : Vel 3 × Vel 3 => f p.1 p.2))
    (i : Fin 3) (X V : Vel 3) :
    pdV i f X V = fderiv ℝ (fun p : Vel 3 × Vel 3 => f p.1 p.2) (X, V)
      (0, EuclideanSpace.single i 1) := by
  have h := ((hf (X, V)).hasFDerivAt.comp V (hasFDerivAt_prodMk_right (𝕜 := ℝ) X V)).fderiv
  unfold pdV
  exact congrArg (fun L : Vel 3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) h

/-- If `f` is smooth, then the map `fun p => fderiv ℝ f p u` is smooth. -/
theorem lwp_contDiff_fderiv_apply {f : Vel 3 × Vel 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (u : Vel 3 × Vel 3) : ContDiff ℝ ∞ (fun p => fderiv ℝ f p u) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- `miPairs 1` equals `{((0 : MI), (0 : MI)), (Pi.single 0 1, 0), (Pi.single 1 1, 0), (Pi.single
2 1, 0), (0, Pi.single 0 1), (0, Pi.single 1 1), (0, Pi.single 2 1)}`. -/
theorem lwp_miPairs_one : miPairs 1 = {((0 : MI), (0 : MI)),
    (Pi.single 0 1, 0), (Pi.single 1 1, 0), (Pi.single 2 1, 0),
    (0, Pi.single 0 1), (0, Pi.single 1 1), (0, Pi.single 2 1)} := by
  ext ⟨α, β⟩
  simp only [PhaseCalc.mem_miPairs, MI.abs, Fin.sum_univ_three, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, funext_iff, Fin.forall_fin_succ]
  simp [Pi.single_apply]
  omega

/-- `(fun p : Vel 3 × Vel 3 => bracket p.1 ^ η)` is continuous. -/
theorem lwp_continuous_bracket_rpow (η : ℝ) :
    Continuous (fun p : Vel 3 × Vel 3 => bracket p.1 ^ η) :=
  (contDiff_bracket_rpow η).continuous.comp continuous_fst

/-- `‖g‖²_{Y_η}` as a phase-space integral, for continuous compactly supported `g`. -/
theorem lwp_YNormSq_eq {g : PhaseFn} (η : ℝ)
    (hg : Continuous (fun p : Vel 3 × Vel 3 => g p.1 p.2))
    (hgs : HasCompactSupport (fun p : Vel 3 × Vel 3 => g p.1 p.2)) :
    YNormSq η g = ENNReal.ofReal (∫ p : Vel 3 × Vel 3, bracket p.1 ^ η * g p.1 p.2 ^ 2) := by
  have hc : Continuous (fun p : Vel 3 × Vel 3 => bracket p.1 ^ η * g p.1 p.2 ^ 2) :=
    (lwp_continuous_bracket_rpow η).mul (hg.pow 2)
  have hs : HasCompactSupport (fun p : Vel 3 × Vel 3 => bracket p.1 ^ η * g p.1 p.2 ^ 2) :=
    (hgs.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)).mul_left
  have hint : Integrable (fun p : Vel 3 × Vel 3 => bracket p.1 ^ η * g p.1 p.2 ^ 2) :=
    hc.integrable_of_hasCompactSupport hs
  have hnn : ∀ p : Vel 3 × Vel 3, 0 ≤ bracket p.1 ^ η * g p.1 p.2 ^ 2 := fun p =>
    mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (sq_nonneg _)
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
  unfold YNormSq
  rw [show (volume : Measure (Vel 3 × Vel 3)) = volume.prod volume from rfl,
    lintegral_prod (fun p : Vel 3 × Vel 3 => ENNReal.ofReal (bracket p.1 ^ η * g p.1 p.2 ^ 2))
      (ENNReal.measurable_ofReal.comp hc.measurable).aemeasurable]
  refine lintegral_congr fun X => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun V => ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (bracket_pos _).le _)]

/-- `MI.fact (Pi.single i 1)` equals one. -/
theorem lwp_fact_single (i : Fin 3) : MI.fact (Pi.single i 1) = 1 := by
  fin_cases i <;> simp [MI.fact, Fin.prod_univ_three]

/-- `MI.fact 0` equals one. -/
theorem lwp_fact_zero : MI.fact 0 = 1 := by simp [MI.fact]

/-- If `0 ≤ ν`, then `Background.yCoeff ν k α β` is nonnegative. -/
theorem lwp_yCoeff_nonneg {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) (α β : MI) :
    0 ≤ Background.yCoeff ν k α β := by
  unfold Background.yCoeff
  exact mul_nonneg (zpow_nonneg hν _) (by positivity)

/-- If `0 ≤ ν` and `∀ p ∈ miPairs k, YNormSq η (B'.Dab Wt s p.1 p.2 g) ≠ ⊤`, then `(B'.YkNormSq Wt
s ν k η g).toReal` expands as the sum `∑ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 * (YNormSq η
(B'.Dab Wt s p.1 p.2 g)).toReal`. -/
theorem lwp_YkNormSq_toReal (B' : Background) (Wt : SpatialWeight) (s : ℝ) {ν : ℝ} (hν : 0 ≤ ν)
    (k : ℕ) (η : ℝ) (g : PhaseFn)
    (hfin : ∀ p ∈ miPairs k, YNormSq η (B'.Dab Wt s p.1 p.2 g) ≠ ⊤) :
    (B'.YkNormSq Wt s ν k η g).toReal =
      ∑ p ∈ miPairs k,
        Background.yCoeff ν k p.1 p.2 * (YNormSq η (B'.Dab Wt s p.1 p.2 g)).toReal := by
  unfold Background.YkNormSq
  rw [ENNReal.toReal_sum (fun p hp => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin p hp))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (lwp_yCoeff_nonneg hν _ _ _)]

/-! ### Lemma 10.4: the weighted diffusion -/

/-- The weighted Laplacian (10.24):
`Δ_W F = −ν⁻¹⟨X⟩²⟨V̊⟩⁴F + Σ_{|α₁|+|β₁|=1} ⟨X⟩^{1−η̄}⟨V̊⟩² ∂^{α₁}_X∂^{β₁}_V(φ₁^{2|α₁|} C̄_s^{2|β₁|}
⟨X⟩^{η̄} ∂^{α₁}_X∂^{β₁}_V(⟨X⟩⟨V̊⟩²F))`. -/
def deltaW (B' : Background) (Wt : SpatialWeight) (s ν : ℝ) (F : PhaseFn) : PhaseFn :=
  fun X V =>
    -ν⁻¹ * bracket X ^ 2 * bracket (B'.Vring s X V) ^ 4 * F X V +
      bracket X ^ (1 - etaBar B'.r) * bracket (B'.Vring s X V) ^ 2 *
        ∑ i : Fin 3,
          (pdX i (fun Y W => Wt.φ Y ^ 2 * bracket Y ^ etaBar B'.r *
              pdX i (fun Y' W' => bracket Y' * bracket (B'.Vring s Y' W') ^ 2 * F Y' W') Y W) X V +
            pdV i (fun Y W => B'.Cs s Y ^ 2 * bracket Y ^ etaBar B'.r *
              pdV i (fun Y' W' => bracket Y' * bracket (B'.Vring s Y' W') ^ 2 * F Y' W') Y W) X V)

/-- The weight `⟨X⟩⟨V̊⟩² h` of Lemma 10.4 ((C.37)). -/
def diffWeight (B' : Background) (s : ℝ) (h : PhaseFn) : PhaseFn :=
  fun X V => bracket X * bracket (B'.Vring s X V) ^ 2 * h X V

/-- **BCGJVY Lemma 10.4, (10.25a)** (integration by parts, App. C.4): for smooth compactly
supported `h`, `⟨Δ_W h, h⟩_{Y_{η̄}} = −‖⟨X⟩⟨V̊⟩²h‖²_{Y¹_{η̄}}`. -/
theorem deltaW_inner (B' : Background) (Wt : SpatialWeight) (s ν : ℝ) (hν : 0 < ν)
    (h : PhaseFn) (hh : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vel 3 × Vel 3 => h p.1 p.2))
    (hsupp : HasCompactSupport (fun p : Vel 3 × Vel 3 => h p.1 p.2)) :
    B'.YkInner Wt s ν 0 (etaBar B'.r) (deltaW B' Wt s ν h) h =
      -(B'.YkNormSq Wt s ν 1 (etaBar B'.r) (diffWeight B' s h)).toReal := by
  set η := etaBar B'.r with hη
  set q := diffWeight B' s h with hqdef
  have hq : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => q p.1 p.2) :=
    ((contDiff_bracket.comp contDiff_fst).mul
      ((contDiff_bracket.comp (Background.SpAux.contDiff_Vring B' s)).pow 2)).mul hh
  have hqs : HasCompactSupport (fun p : Vel 3 × Vel 3 => q p.1 p.2) := hsupp.mul_left
  have hqd : Differentiable ℝ (fun p : Vel 3 × Vel 3 => q p.1 p.2) := hq.differentiable (by simp)
  set eX : Fin 3 → Vel 3 × Vel 3 := fun i => (EuclideanSpace.single i 1, 0) with heX
  set eV : Fin 3 → Vel 3 × Vel 3 := fun i => (0, EuclideanSpace.single i 1) with heV
  set dq : Vel 3 × Vel 3 → Vel 3 × Vel 3 → ℝ :=
    fun u p => fderiv ℝ (fun p : Vel 3 × Vel 3 => q p.1 p.2) p u with hdqdef
  have hdq : ∀ u, ContDiff ℝ ∞ (dq u) := fun u => lwp_contDiff_fderiv_apply hq u
  have hdqs : ∀ u, HasCompactSupport (dq u) := fun u => hqs.fderiv_apply (𝕜 := ℝ) u
  set a : Vel 3 → ℝ := fun X => Wt.φ X ^ 2 * bracket X ^ η with ha_def
  set b : Vel 3 → ℝ := fun X => B'.Cs s X ^ 2 * bracket X ^ η with hb_def
  have ha : ContDiff ℝ ∞ a := (Wt.contDiff.pow 2).mul (contDiff_bracket_rpow η)
  have hb : ContDiff ℝ ∞ b :=
    ((Background.SpAux.contDiff_Cs B' s).pow 2).mul (contDiff_bracket_rpow η)
  set A : Fin 3 → Vel 3 × Vel 3 → ℝ := fun i p => a p.1 * dq (eX i) p with hA_def
  set Bf : Fin 3 → Vel 3 × Vel 3 → ℝ := fun i p => b p.1 * dq (eV i) p with hB_def
  have hA : ∀ i, ContDiff ℝ ∞ (A i) := fun i => (ha.comp contDiff_fst).mul (hdq _)
  have hB : ∀ i, ContDiff ℝ ∞ (Bf i) := fun i => (hb.comp contDiff_fst).mul (hdq _)
  have hpdXq : ∀ i X V, pdX i q X V = dq (eX i) (X, V) := fun i X V => lwp_pdX_eq hqd i X V
  have hpdVq : ∀ i X V, pdV i q X V = dq (eV i) (X, V) := fun i X V => lwp_pdV_eq hqd i X V
  have hpdXA : ∀ i X V, pdX i (fun Y W => Wt.φ Y ^ 2 * bracket Y ^ η * pdX i q Y W) X V =
      fderiv ℝ (A i) (X, V) (eX i) := by
    intro i X V
    have : (fun Y W => Wt.φ Y ^ 2 * bracket Y ^ η * pdX i q Y W) = fun Y W => A i (Y, W) := by
      funext Y W; simp only [hA_def, ha_def, hpdXq]
    rw [this]; exact lwp_pdX_eq ((hA i).differentiable (by simp)) i X V
  have hpdVB : ∀ i X V, pdV i (fun Y W => B'.Cs s Y ^ 2 * bracket Y ^ η * pdV i q Y W) X V =
      fderiv ℝ (Bf i) (X, V) (eV i) := by
    intro i X V
    have : (fun Y W => B'.Cs s Y ^ 2 * bracket Y ^ η * pdV i q Y W) = fun Y W => Bf i (Y, W) := by
      funext Y W; simp only [hB_def, hb_def, hpdVq]
    rw [this]; exact lwp_pdV_eq ((hB i).differentiable (by simp)) i X V
  have hpt : ∀ (X : Vel 3) V, bracket X ^ η * (deltaW B' Wt s ν h X V * h X V) =
      -ν⁻¹ * (bracket X ^ η * q X V ^ 2) + q X V *
        ∑ i, (fderiv ℝ (A i) (X, V) (eX i) + fderiv ℝ (Bf i) (X, V) (eV i)) := by
    intro X V
    set S := ∑ i, (fderiv ℝ (A i) (X, V) (eX i) + fderiv ℝ (Bf i) (X, V) (eV i)) with hS
    have hdW : deltaW B' Wt s ν h X V = -ν⁻¹ * bracket X ^ 2 * bracket (B'.Vring s X V) ^ 4 *
        h X V +
        bracket X ^ (1 - η) * bracket (B'.Vring s X V) ^ 2 * S := by
      show -ν⁻¹ * bracket X ^ 2 * bracket (B'.Vring s X V) ^ 4 * h X V +
        bracket X ^ (1 - η) * bracket (B'.Vring s X V) ^ 2 *
          ∑ i : Fin 3, (pdX i (fun Y W => Wt.φ Y ^ 2 * bracket Y ^ η * pdX i q Y W) X V +
            pdV i (fun Y W => B'.Cs s Y ^ 2 * bracket Y ^ η * pdV i q Y W) X V) = _
      simp only [hpdXA, hpdVB, hS]
    have hj : bracket X ^ η * bracket X ^ (1 - η) = bracket X := by
      rw [← Real.rpow_add (bracket_pos X)]; simp
    have hqX : q X V = bracket X * bracket (B'.Vring s X V) ^ 2 * h X V := rfl
    rw [hdW, hqX]
    linear_combination (bracket (B'.Vring s X V) ^ 2 * h X V * S) * hj
  -- continuity and integrability on phase space
  have hqc : Continuous (fun p : Vel 3 × Vel 3 => q p.1 p.2) := hq.continuous
  have hfA : ∀ i, Continuous (fun p => fderiv ℝ (A i) p (eX i)) := fun i =>
    (lwp_contDiff_fderiv_apply (hA i) _).continuous
  have hfB : ∀ i, Continuous (fun p => fderiv ℝ (Bf i) p (eV i)) := fun i =>
    (lwp_contDiff_fderiv_apply (hB i) _).continuous
  have hq2s : HasCompactSupport (fun p : Vel 3 × Vel 3 => q p.1 p.2 ^ 2) :=
    hqs.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
  have hI0 : Integrable (fun p : Vel 3 × Vel 3 => bracket p.1 ^ η * q p.1 p.2 ^ 2) :=
    ((lwp_continuous_bracket_rpow η).mul (hqc.pow 2)).integrable_of_hasCompactSupport hq2s.mul_left
  have hIA : ∀ i, Integrable (fun p : Vel 3 × Vel 3 => q p.1 p.2 * fderiv ℝ (A i) p (eX i)) :=
    fun i => (hqc.mul (hfA i)).integrable_of_hasCompactSupport hqs.mul_right
  have hIB : ∀ i, Integrable (fun p : Vel 3 × Vel 3 => q p.1 p.2 * fderiv ℝ (Bf i) p (eV i)) :=
    fun i => (hqc.mul (hfB i)).integrable_of_hasCompactSupport hqs.mul_right
  -- the left-hand side as a phase-space integral
  have hL : B'.YkInner Wt s ν 0 η (deltaW B' Wt s ν h) h =
      -ν⁻¹ * (∫ p : Vel 3 × Vel 3, bracket p.1 ^ η * q p.1 p.2 ^ 2) +
        ∑ i, ((∫ p : Vel 3 × Vel 3, q p.1 p.2 * fderiv ℝ (A i) p (eX i)) +
          ∫ p : Vel 3 × Vel 3, q p.1 p.2 * fderiv ℝ (Bf i) p (eV i)) := by
    have h0 : B'.YkInner Wt s ν 0 η (deltaW B' Wt s ν h) h =
        ∫ X, bracket X ^ η * ∫ V, deltaW B' Wt s ν h X V * h X V := by
      simp [Background.YkInner, miPairs_zero_ml, Background.Dab, Implosion.pdXV_zero_ml,
          Implosion.Background.FMAux.miabs_zero,
        Background.yCoeff, lwp_fact_zero]
    rw [h0]
    have hsum : Integrable (fun p : Vel 3 × Vel 3 => ∑ i, (q p.1 p.2 * fderiv ℝ (A i) p (eX i) +
        q p.1 p.2 * fderiv ℝ (Bf i) p (eV i))) :=
      integrable_finsetSum _ fun i _ => (hIA i).add (hIB i)
    have hGi : Integrable (fun p : Vel 3 × Vel 3 => -ν⁻¹ * (bracket p.1 ^ η * q p.1 p.2 ^ 2) + ∑ i,
        (q p.1 p.2 * fderiv ℝ (A i) p (eX i) + q p.1 p.2 * fderiv ℝ (Bf i) p (eV i))) :=
      (hI0.const_mul (-ν⁻¹)).add hsum
    have h1 : ∫ X, bracket X ^ η * ∫ V, deltaW B' Wt s ν h X V * h X V =
        ∫ p : Vel 3 × Vel 3, (-ν⁻¹ * (bracket p.1 ^ η * q p.1 p.2 ^ 2) + ∑ i,
          (q p.1 p.2 * fderiv ℝ (A i) p (eX i) + q p.1 p.2 * fderiv ℝ (Bf i) p (eV i))) := by
      rw [show (volume : Measure (Vel 3 × Vel 3)) = volume.prod volume from rfl,
        integral_prod _ hGi]
      refine integral_congr_ae (Eventually.of_forall fun X => ?_)
      simp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun V => ?_)
      simp only [hpt, Finset.mul_sum, mul_add]
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin 3)), Integrable (fun p : Vel 3 × Vel 3 =>
        q p.1 p.2 * fderiv ℝ (A i) p (eX i) + q p.1 p.2 * fderiv ℝ (Bf i) p (eV i)) :=
      fun i _ => (hIA i).add (hIB i)
    rw [h1, integral_add (hI0.const_mul _) hsum, integral_const_mul, integral_finsetSum _ hi]
    congr 1
    exact Finset.sum_congr rfl fun i _ => integral_add (hIA i) (hIB i)
  -- integration by parts
  haveI : (volume : Measure (Vel 3 × Vel 3)).IsAddHaarMeasure := by
    rw [show (volume : Measure (Vel 3 × Vel 3)) = volume.prod volume from rfl]; infer_instance
  have hibpA : ∀ i, ∫ p : Vel 3 × Vel 3, q p.1 p.2 * fderiv ℝ (A i) p (eX i) =
      -∫ p : Vel 3 × Vel 3, bracket p.1 ^ η * (Wt.φ p.1 * dq (eX i) p) ^ 2 := by
    intro i
    have hAc : Continuous (A i) := (hA i).continuous
    have hAs : HasCompactSupport (A i) := (hdqs _).mul_left
    have hderiv : Integrable (fun p : Vel 3 × Vel 3 =>
        fderiv ℝ (fun z : Vel 3 × Vel 3 => q z.1 z.2) p (eX i) * A i p) :=
      (((hdq (eX i)).continuous.mul hAc).integrable_of_hasCompactSupport hAs.mul_left)
    have hprod : Integrable (fun p : Vel 3 × Vel 3 => q p.1 p.2 * A i p) :=
      (hqc.mul hAc).integrable_of_hasCompactSupport hAs.mul_left
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hderiv (hIA i) hprod
      (fun x _ => hqd x) (fun x _ => ((hA i).differentiable (by simp)) x)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [hA_def, ha_def, hdqdef]
    ring
  have hibpB : ∀ i, ∫ p : Vel 3 × Vel 3, q p.1 p.2 * fderiv ℝ (Bf i) p (eV i) =
      -∫ p : Vel 3 × Vel 3, bracket p.1 ^ η * (B'.Cs s p.1 * dq (eV i) p) ^ 2 := by
    intro i
    have hBc : Continuous (Bf i) := (hB i).continuous
    have hBs : HasCompactSupport (Bf i) := (hdqs _).mul_left
    have hderiv : Integrable (fun p : Vel 3 × Vel 3 =>
        fderiv ℝ (fun z : Vel 3 × Vel 3 => q z.1 z.2) p (eV i) * Bf i p) :=
      (((hdq (eV i)).continuous.mul hBc).integrable_of_hasCompactSupport hBs.mul_left)
    have hprod : Integrable (fun p : Vel 3 × Vel 3 => q p.1 p.2 * Bf i p) :=
      (hqc.mul hBc).integrable_of_hasCompactSupport hBs.mul_left
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hderiv (hIB i) hprod
      (fun x _ => hqd x) (fun x _ => ((hB i).differentiable (by simp)) x)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [hB_def, hb_def, hdqdef]
    ring
  -- the right-hand side
  have hnn : ∀ (p : Vel 3 × Vel 3) (x : ℝ), 0 ≤ bracket p.1 ^ η * x ^ 2 := fun p x =>
    mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (sq_nonneg _)
  have hY0 : YNormSq η (B'.Dab Wt s 0 0 q) =
      ENNReal.ofReal (∫ p : Vel 3 × Vel 3, bracket p.1 ^ η * q p.1 p.2 ^ 2) := by
    have : B'.Dab Wt s 0 0 q = q := by
      funext X V; simp [Background.Dab, Implosion.pdXV_zero_ml,
          Implosion.Background.FMAux.miabs_zero]
    rw [this]; exact lwp_YNormSq_eq η hqc hqs
  have hYX : ∀ i : Fin 3, YNormSq η (B'.Dab Wt s (Pi.single i 1) 0 q) =
      ENNReal.ofReal (∫ p : Vel 3 × Vel 3, bracket p.1 ^ η * (Wt.φ p.1 * dq (eX i) p) ^ 2) := by
    intro i
    have : B'.Dab Wt s (Pi.single i 1) 0 q = fun X V => Wt.φ X * dq (eX i) (X, V) := by
      funext X V
      simp [Background.Dab, Implosion.Background.tt_pdXV_single,
          Implosion.Background.tt_abs_single, Implosion.Background.FMAux.miabs_zero, hpdXq]
    rw [this]
    exact lwp_YNormSq_eq η ((Wt.contDiff.continuous.comp continuous_fst).mul
      (hdq _).continuous) (hdqs _).mul_left
  have hYV : ∀ i : Fin 3, YNormSq η (B'.Dab Wt s 0 (Pi.single i 1) q) =
      ENNReal.ofReal (∫ p : Vel 3 × Vel 3, bracket p.1 ^ η * (B'.Cs s p.1 * dq (eV i) p) ^ 2) := by
    intro i
    have : B'.Dab Wt s 0 (Pi.single i 1) q = fun X V => B'.Cs s X * dq (eV i) (X, V) := by
      funext X V
      simp [Background.Dab, Implosion.pdXV_single_ml, Implosion.Background.tt_abs_single,
          Implosion.Background.FMAux.miabs_zero, hpdVq]
    rw [this]
    exact lwp_YNormSq_eq η (((Background.SpAux.contDiff_Cs B' s).continuous.comp continuous_fst).mul
      (hdq _).continuous) (hdqs _).mul_left
  have hfin : ∀ p ∈ miPairs 1, YNormSq η (B'.Dab Wt s p.1 p.2 q) ≠ ⊤ := by
    intro p hp
    rw [lwp_miPairs_one] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hY0, hYX, hYV, ENNReal.ofReal_ne_top, ne_eq, not_false_eq_true]
  have hY0' : (YNormSq η (B'.Dab Wt s 0 0 q)).toReal =
      ∫ p : Vel 3 × Vel 3, bracket p.1 ^ η * q p.1 p.2 ^ 2 := by
    rw [hY0, ENNReal.toReal_ofReal (integral_nonneg fun p => hnn p _)]
  have hYX' : ∀ i : Fin 3, (YNormSq η (B'.Dab Wt s (Pi.single i 1) 0 q)).toReal =
      ∫ p : Vel 3 × Vel 3, bracket p.1 ^ η * (Wt.φ p.1 * dq (eX i) p) ^ 2 := fun i => by
    rw [hYX, ENNReal.toReal_ofReal (integral_nonneg fun p => hnn p _)]
  have hYV' : ∀ i : Fin 3, (YNormSq η (B'.Dab Wt s 0 (Pi.single i 1) q)).toReal =
      ∫ p : Vel 3 × Vel 3, bracket p.1 ^ η * (B'.Cs s p.1 * dq (eV i) p) ^ 2 := fun i => by
    rw [hYV, ENNReal.toReal_ofReal (integral_nonneg fun p => hnn p _)]
  have hc0 : Background.yCoeff ν 1 0 0 = ν⁻¹ := by
    simp [Background.yCoeff, Implosion.Background.FMAux.miabs_zero, lwp_fact_zero]
  have hcX : ∀ i : Fin 3, Background.yCoeff ν 1 (Pi.single i 1) 0 = 1 := fun i => by
    simp [Background.yCoeff, Implosion.Background.FMAux.miabs_zero,
        Implosion.Background.tt_abs_single, lwp_fact_single]
  have hcV : ∀ i : Fin 3, Background.yCoeff ν 1 0 (Pi.single i 1) = 1 := fun i => by
    simp [Background.yCoeff, Implosion.Background.FMAux.miabs_zero,
        Implosion.Background.tt_abs_single, lwp_fact_zero]
  rw [lwp_YkNormSq_toReal B' Wt s hν.le 1 η q hfin, lwp_miPairs_one,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, hL]
  simp only [hY0', hYX', hYV', hc0, hcX, hcV, hibpA, hibpB, Fin.sum_univ_three]
  ring

/-- (10.25b) for `k ≥ 1` (BCGJVY App. C.4): the commutators `[D_{α,β}, Δ_W]` are lower order,
`|⟨[D_{α,β}, Δ_W] h, D_{α,β} h⟩| ≤ ¼‖⟨X⟩⟨V̊⟩²h‖²_{Y^{k+1}_{η̄}} + C_k ‖⟨X⟩⟨V̊⟩²h‖²_{Y^k_{η̄}}`
(derivatives of `φ₁, C̄_s, ⟨X⟩, ⟨V̊⟩`, Lemma C.2/Corollary C.3), summed with (10.25a) for each
`D_{α,β} h`. -/
theorem deltaW_inner_k_pos (B : Background) (Wt : SpatialWeight) (ν : ℝ) (hν : 0 < ν)
    (hν1 : ν ≤ 1) (k : ℕ) (hk : 0 < k) : ∃ Ck : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
      ∀ h : PhaseFn, ContDiff ℝ (⊤ : ℕ∞) (fun p : Vel 3 × Vel 3 => h p.1 p.2) →
      HasCompactSupport (fun p : Vel 3 × Vel 3 => h p.1 p.2) →
      B'.YkInner Wt s ν k (etaBar B'.r) (deltaW B' Wt s ν h) h ≤
        -(1 / 2) * (B'.YkNormSq Wt s ν (k + 1) (etaBar B'.r) (diffWeight B' s h)).toReal +
          Ck * (B'.YkNormSq Wt s ν k (etaBar B'.r) (diffWeight B' s h)).toReal := by
  sorry

/-- **BCGJVY Lemma 10.4, (10.25b)**: `⟨Δ_W h, h⟩_{Yᵏ_{η̄}} ≤ −½‖⟨X⟩⟨V̊⟩²h‖²_{Y^{k+1}_{η̄}} +
C_k 1_{k>0} ‖⟨X⟩⟨V̊⟩²h‖²_{Yᵏ_{η̄}}` (`C_k` depends on `ν`). -/
theorem deltaW_inner_k (B : Background) (Wt : SpatialWeight) (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (k : ℕ) : ∃ Ck : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ h : PhaseFn,
      ContDiff ℝ (⊤ : ℕ∞) (fun p : Vel 3 × Vel 3 => h p.1 p.2) →
      HasCompactSupport (fun p : Vel 3 × Vel 3 => h p.1 p.2) →
      B'.YkInner Wt s ν k (etaBar B'.r) (deltaW B' Wt s ν h) h ≤
        -(1 / 2) * (B'.YkNormSq Wt s ν (k + 1) (etaBar B'.r) (diffWeight B' s h)).toReal +
          (if k = 0 then 0 else
            Ck * (B'.YkNormSq Wt s ν k (etaBar B'.r) (diffWeight B' s h)).toReal) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, fun B' _ s _ h hh hsupp => ?_⟩
    rw [deltaW_inner B' Wt s ν hν h hh hsupp, if_pos rfl, add_zero]
    have := ENNReal.toReal_nonneg
      (a := B'.YkNormSq Wt s ν (0 + 1) (etaBar B'.r) (diffWeight B' s h))
    linarith
  · obtain ⟨Ck, hCk⟩ := deltaW_inner_k_pos B Wt ν hν hν1 k hk
    exact ⟨Ck, fun B' hB s hs h hh hsupp => by
      rw [if_neg hk.ne']; exact hCk B' hB s hs h hh hsupp⟩

end Augmented

end KineticTheory.Landau.Implosion

end
