import PDEResearchLib.KineticTheory.Landau.Implosion.LocalExistence.Lemma105
import PDEResearchLib.KineticTheory.Landau.NonDivergence

/-!
# Local well-posedness: the supersolution barrier of the comparison principle (BCGJVY §10.5)

Part of `KineticTheory/Equations/Landau/Implosion/LocalExistence.lean`, upstream of `Comparison.lean`.
The weight `Φ(X, V) = ⟨X⟩⟨V⟩^{−p}` (`cmpWeight`) is a strict supersolution of the self-similar
Landau equation linearized at `F = M + M₁^{1/2}G` (`G` small in `Y^{k_L}_{η̄}`) up to a
multiple of itself: `e Q(F, Φ) < λΦ + (c̄_x X + V)·∇_XΦ + c̄_v V·∇_VΦ` for `e ∈ [1, E]`
(`cmp_barrier_super`). This is the `κ e^{λs}Φ` perturbation of the minimum principle
(`landau_comparison_barrier`).
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_pos bracket_rpow_eq contDiff_bracket_rpow one_le_bracket)

/-! ### Coefficient bounds (also used by `BarrierAux.lean`, `Barrier.lean`) -/

/-- **The slice `L²` norm against the critical weight**:
`‖G(X, ·)‖_{L²_V} ≲ C̄_s³ ‖G‖_{Y^{k_L}_{η̄}}`
(from `lwp_slice_L2_le` and `C̄_s ≳ ⟨X⟩^{1−r}`, as in `diffMatrix_perturb_le`). -/
theorem cmp_wL2_slice_le (B : Background) (Wt : SpatialWeight) {ν : ℝ} (hν : 0 < ν)
    (hν1 : ν ≤ 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ G : PhaseFn,
      IsPhaseRegular (etaBar B.r) G → ∀ X : Vel 3,
        wL2 0 (B'.Cs s X) (B'.Ubar X) (G X) ≤
          K * B'.Cs s X ^ 3 * B'.YkNorm Wt s ν kL (etaBar B.r) G := by
  obtain ⟨cb, Kb, hcb, -, hb⟩ := Background.SpAux.Cs_bounds B
  obtain ⟨Ce, hCe0, hCe⟩ := lwp_slice_L2_le Wt (etaBar B.r) hν hν1 (k := kL) kL_ge.1
  refine ⟨√Ce * cb⁻¹ ^ 3, by positivity, fun B' hB s hs G hG X => ?_⟩
  set c := B'.Cs s X with hc_def
  have hc : 0 < c := B'.Cs_pos s X
  set J := bracket X with hJdef
  have hJ : 0 < J := bracket_pos X
  have hYfin := (lwp_YkNormSq_lt_top B Wt ν kL _ B' hB s hs G hG).ne
  have hw : wL2 0 c (B'.Ubar X) (G X) ≤ √Ce * √(J ^ (-(etaBar B.r + 3))) *
      B'.YkNorm Wt s ν kL (etaBar B.r) G := by
    have hint := hCe B' s G hG.1 X
    have e : wL2 0 c (B'.Ubar X) (G X) = √((∫⁻ V, ENNReal.ofReal (G X V ^ 2)).toReal) := by
      simp [wL2]
    rw [e, Background.YkNorm, ← Real.sqrt_mul hCe0, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYfin) hint
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
    exact h2
  set t := J ^ (B.r - 1) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hJ _
  have hlow : cb * t⁻¹ ≤ c := by
    have := (hb B' hB s X).1
    rwa [show -B.r + 1 = -(B.r - 1) by ring, Real.rpow_neg hJ.le] at this
  have hcrit : t ^ 3 * √(J ^ (-(etaBar B.r + 3))) = 1 := by
    have e : J ^ (-(etaBar B.r + 3)) = ((t ^ 3) ^ 2)⁻¹ := by
      rw [ht, etaBar, show -(-3 + 6 * (B.r - 1) + 3) = (B.r - 1) * (-6 : ℝ) by ring,
        Real.rpow_mul hJ.le, Real.rpow_neg (Real.rpow_nonneg hJ.le _), ← pow_mul]
      norm_num
    rw [e, Real.sqrt_inv, Real.sqrt_sq (by positivity), mul_inv_cancel₀ (by positivity)]
  have hq : √(J ^ (-(etaBar B.r + 3))) ≤ cb⁻¹ ^ 3 * c ^ 3 := by
    have h1 : t⁻¹ ≤ cb⁻¹ * c := by
      rw [le_inv_mul_iff₀ hcb]; exact hlow
    have h2 : √(J ^ (-(etaBar B.r + 3))) = (t⁻¹) ^ 3 := by
      rw [inv_pow]; exact eq_inv_of_mul_eq_one_right hcrit
    rw [h2, ← mul_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 ht0.le) h1 3
  have hY := Real.sqrt_nonneg (B'.YkNormSq Wt s ν kL (etaBar B.r) G).toReal
  have hY' : 0 ≤ B'.YkNorm Wt s ν kL (etaBar B.r) G := hY
  refine hw.trans ?_
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg Ce)) hY'
  refine this.trans (le_of_eq ?_)
  ring

/-- `c³ M₁^{1/2}` is Schwartz. -/
theorem cmp_isSchwartzFn_sqrtM1loc {c : ℝ} (hc : 0 < c) (u : Vel 3) :
    IsSchwartzFn fun W => c ^ 3 * √(M1loc c u W) := by
  have h := isSchwartzFn_comp_add (isSchwartzFn_comp_smul Implosion.CollWt.isSchwartzFn_sqrtMu
    (inv_ne_zero hc.ne')) (-u)
  have h3 := isSchwartzFn_const_mul h (c ^ 3 * √((c ^ 3)⁻¹))
  convert h3 using 1
  funext W
  have e : W = u + c • ringV c u W := (add_smul_ringV hc.ne' u W).symm
  have e2 : c⁻¹ • (W + -u) = ringV c u W := by simp [ringV, sub_eq_add_neg]
  simp only [e2]
  conv_lhs => rw [e, sqrt_M1loc_add_smul hc]
  ring

/-- `‖c³ M₁^{1/2}‖_{L²} = c³`. -/
theorem cmp_wL2_sqrtM1loc {c : ℝ} (hc : 0 < c) (u : Vel 3) :
    wL2 0 c u (fun W => c ^ 3 * √(M1loc c u W)) = c ^ 3 := by
  have hθ : (0 : ℝ) < 3 / 5 * c ^ 2 := by positivity
  have e : ∀ W, (c ^ 3 * √(M1loc c u W)) ^ 2 = (c ^ 3) ^ 2 * M1loc c u W := fun W => by
    rw [mul_pow, Real.sq_sqrt (by unfold M1loc; exact (maxwellian_pos one_pos hθ W).le)]
  have hi : Integrable fun W => (c ^ 3) ^ 2 * M1loc c u W :=
    (integrable_maxwellian (ρ := 1) (u := u) hθ).const_mul _
  simp only [wL2, mul_zero, neg_zero, Real.rpow_zero, one_mul, e]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun W => by
    have := (maxwellian_pos (u := u) one_pos hθ W).le
    simp only [Pi.zero_apply]; unfold M1loc; positivity),
    integral_const_mul, M1loc, integral_maxwellian hθ, mul_one,
    ENNReal.toReal_ofReal (by positivity), Real.sqrt_sq (by positivity)]

/-- `x ↦ A[f](x) e` is `C²` for Schwartz `f`. -/
theorem cmp_contDiff_diffMatrix {γ : ℝ} (hγ : 0 ≤ γ) {f : Vel 3 → ℝ} (hf : IsSchwartzFn f)
    (e : Vel 3) : ContDiff ℝ 2 fun x => diffMatrix γ f x e := by
  obtain ⟨φ, rfl⟩ := hf
  have h : (fun x => diffMatrix γ φ x e) = fun x => diffCLM γ φ x e :=
    funext fun x => diffMatrix_eq_diffCLM (by linarith) φ x e
  rw [h]
  have hT := hasTemperateGrowth_diffCLM (γ := γ) (by linarith) φ
  have h2 : ContDiff ℝ ∞ fun x => diffCLM γ φ x e := hT.1.clm_apply contDiff_const
  exact h2.of_le (WithTop.coe_le_coe.2 le_top)

/-- `A[f + g] = A[f] + A[g]`. -/
theorem cmp_diffMatrix_add {γ : ℝ} (hγ : 0 ≤ γ) (hγ2 : γ ≤ 2) {f g : Vel 3 → ℝ}
    (hf : IsSchwartzFn f) (hg : IsSchwartzFn g) (e : Vel 3) :
    (fun x => diffMatrix γ (fun W => f W + g W) x e) =
      (fun x => diffMatrix γ f x e) + fun x => diffMatrix γ g x e := by
  funext x
  simp only [Pi.add_apply, diffMatrix, add_smul]
  exact integral_add (lwp_integrable_kernel hγ hγ2 hf x e) (lwp_integrable_kernel hγ hγ2 hg x e)

/-- `M = M₁^{1/2} · (C̄_s³ M₁^{1/2})`. -/
theorem cmp_M_eq_sqrt (B' : Background) (s : ℝ) (X W : Vel 3) :
    B'.M s X W = √(M1loc (B'.Cs s X) (B'.Ubar X) W) *
      (B'.Cs s X ^ 3 * √(M1loc (B'.Cs s X) (B'.Ubar X) W)) := by
  have hθ : (0 : ℝ) < 3 / 5 * B'.Cs s X ^ 2 := by have := B'.Cs_pos s X; positivity
  have h0 : 0 ≤ M1loc (B'.Cs s X) (B'.Ubar X) W := by
    unfold M1loc; exact (maxwellian_pos (d := 3) one_pos hθ (u := B'.Ubar X) W).le
  rw [mul_left_comm, Real.mul_self_sqrt h0]
  simp only [Background.M, Background.rhoS, Background.thetaS, M1loc, maxwellian]
  ring

/-- **The zeroth-order coefficient** (BCGJVY (10.79)): `|∇·b[F]| ≲ C̄_s^{γ+3}⟨V̊⟩^γ` for
`F = M + M₁^{1/2}G`, `‖G‖_{Y^{k_L}_{η̄}} ≤ 1`; from `abs_divergence_drift_le` and (5.3), `i = 2`
(`deriv_diffMatrix_sqrtM1_le`). -/
theorem cmp_divb_le {γ : ℝ} (hγ : 0 ≤ γ) (hγ2 : γ ≤ 2) (B : Background) (Wt : SpatialWeight)
    {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
      ∀ G : PhaseFn, IsPhaseRegular (etaBar B.r) G →
      B'.YkNorm Wt s ν kL (etaBar B.r) G ≤ 1 → ∀ X V,
        |divergence (drift γ (fun W => B'.M s X W + √(B'.M1 s X W) * G X W)) V| ≤
          K * B'.Cs s X ^ (γ + 3) * bracket (B'.Vring s X V) ^ γ := by
  obtain ⟨C₅, hC₅⟩ := deriv_diffMatrix_sqrtM1_le hγ 0 le_rfl 2 le_rfl
  obtain ⟨Kw, hKw0, hKw⟩ := cmp_wL2_slice_le B Wt hν hν1
  refine ⟨3 * (3 * (|C₅| * (1 + Kw))), by positivity, fun B' hB s hs G hG hGn X V => ?_⟩
  set c := B'.Cs s X with hcdef
  have hc : 0 < c := B'.Cs_pos s X
  set u := B'.Ubar X
  set F₁ : Vel 3 → ℝ := fun W => √(M1loc c u W) * (c ^ 3 * √(M1loc c u W)) with hF₁
  set F₂ : Vel 3 → ℝ := fun W => √(M1loc c u W) * G X W with hF₂
  have hF : (fun W => B'.M s X W + √(B'.M1 s X W) * G X W) = fun W => F₁ W + F₂ W := by
    funext W; rw [cmp_M_eq_sqrt]; rfl
  have hS1 : IsSchwartzFn F₁ := by
    have : F₁ = B'.M s X := funext fun W => (cmp_M_eq_sqrt B' s X W).symm
    rw [this]; exact B'.isSchwartzFn_M s X
  have hS2 : IsSchwartzFn F₂ := B'.isSchwartzFn_sqrtM1_mul s X (hG.schwartzFn X)
  have hS : IsSchwartzFn fun W => F₁ W + F₂ W := by
    obtain ⟨φ₁, h₁⟩ := hS1; obtain ⟨φ₂, h₂⟩ := hS2
    exact ⟨φ₁ + φ₂, by funext W; simp [← h₁, ← h₂]⟩
  obtain ⟨φ, hφ⟩ := hS
  rw [hF]
  have hwt : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * (fun W => F₁ W + F₂ W) w := by
    rw [← hφ]; exact integrable_weight_mul_schwartz φ (by linarith)
  have hdiv := abs_divergence_drift_le (d := 3) hγ
    (hφ ▸ φ.continuous.aestronglyMeasurable) hwt
    (fun j => cmp_contDiff_diffMatrix hγ ⟨φ, hφ⟩ _) V
  refine hdiv.trans ?_
  have hY := hKw B' hB s hs G hG X
  have hw2 : wL2 0 c u (G X) ≤ Kw * c ^ 3 := by
    refine hY.trans ?_
    calc Kw * c ^ 3 * B'.YkNorm Wt s ν kL (etaBar B.r) G ≤ Kw * c ^ 3 * 1 := by gcongr
      _ = _ := mul_one _
  have hj : ∀ j : Fin 3,
      ‖iteratedFDeriv ℝ 2 (fun x => diffMatrix γ (fun W => F₁ W + F₂ W) x
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) V‖ ≤
        |C₅| * (1 + Kw) * c ^ (γ + 3) * bracket (B'.Vring s X V) ^ γ := by
    intro j
    set e := EuclideanSpace.basisFun (Fin 3) ℝ j
    have he : ‖e‖ ≤ 1 := by
      rw [(EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 j]
    rw [cmp_diffMatrix_add hγ hγ2 hS1 hS2,
      iteratedFDeriv_add_apply (cmp_contDiff_diffMatrix hγ hS1 e).contDiffAt
        (cmp_contDiff_diffMatrix hγ hS2 e).contDiffAt]
    have h1 := hC₅ c hc u _ (cmp_isSchwartzFn_sqrtM1loc hc u) V e he
    have h2 := hC₅ c hc u _ (hG.schwartzFn X) V e he
    rw [cmp_wL2_sqrtM1loc hc u] at h1
    have ex : γ + 2 - ((2 : ℕ) : ℝ) = γ := by push_cast; ring
    rw [ex] at h1 h2
    have hring : ringV c u V = B'.Vring s X V := rfl
    rw [hring] at h1 h2
    set J := bracket (B'.Vring s X V) ^ γ
    have hJ0 : 0 ≤ J := Real.rpow_nonneg (bracket_pos _).le _
    have hcγ : 0 ≤ c ^ γ := Real.rpow_nonneg hc.le _
    have hc3 : c ^ γ * c ^ 3 = c ^ (γ + 3) := by
      rw [Real.rpow_add hc, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hwn : 0 ≤ wL2 0 c u (G X) := wL2_nonneg _ _ _ _
    calc _ ≤ ‖iteratedFDeriv ℝ 2 (fun x => diffMatrix γ F₁ x e) V‖ +
          ‖iteratedFDeriv ℝ 2 (fun x => diffMatrix γ F₂ x e) V‖ := norm_add_le _ _
      _ ≤ C₅ * c ^ 3 * c ^ γ * J + C₅ * wL2 0 c u (G X) * c ^ γ * J := add_le_add h1 h2
      _ ≤ |C₅| * c ^ 3 * c ^ γ * J + |C₅| * (Kw * c ^ 3) * c ^ γ * J := by
          have hA : C₅ * c ^ 3 ≤ |C₅| * c ^ 3 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          have hB : C₅ * wL2 0 c u (G X) ≤ |C₅| * (Kw * c ^ 3) :=
            (mul_le_mul_of_nonneg_right (le_abs_self _) hwn).trans
              (mul_le_mul_of_nonneg_left hw2 (abs_nonneg _))
          exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hcγ) hJ0)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hcγ) hJ0)
      _ = |C₅| * (1 + Kw) * (c ^ γ * c ^ 3) * J := by ring
      _ = _ := by rw [hc3]
  calc (3 : ℕ) * ∑ j : Fin 3, ‖iteratedFDeriv ℝ 2 (fun x => diffMatrix γ (fun W => F₁ W + F₂ W) x
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) V‖
      ≤ (3 : ℕ) * ∑ _j : Fin 3, |C₅| * (1 + Kw) * c ^ (γ + 3) * bracket (B'.Vring s X V) ^ γ := by
        gcongr with j; exact hj j
    _ = _ := by simp; ring

/-- The barrier weight `Φ(X, V) = ⟨X⟩⟨V⟩^{−p}` of the comparison principle. -/
def cmpWeight (p : ℝ) (X V : Vel 3) : ℝ := bracket X * bracket V ^ (-p)

/-- `⟪(I − ẑ⊗ẑ)ξ, ξ⟫ ≤ ‖ξ‖²`. -/
theorem cmp_inner_perpProj_le (z ξ : Vel 3) : ⟪perpProj z ξ, ξ⟫ ≤ ‖ξ‖ ^ 2 := by
  simp only [perpProj, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have : 0 ≤ ⟪z, ξ⟫ / ‖z‖ ^ 2 * ⟪z, ξ⟫ := by
    rw [div_mul_eq_mul_div]; exact div_nonneg (mul_self_nonneg _) (sq_nonneg _)
  linarith

/-! ### The quadratic form `Σ` -/

/-- `⟪(I − ẑ⊗ẑ)ξ, ξ⟫ = ‖ξ‖² − ⟪z, ξ⟫²/‖z‖²`. -/
theorem cmp_inner_perpProj_eq (z ξ : Vel 3) :
    ⟪perpProj z ξ, ξ⟫ = ‖ξ‖ ^ 2 - ⟪z, ξ⟫ ^ 2 / ‖z‖ ^ 2 := by
  simp only [perpProj, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- **Trace lower bound for `Σ`**: `Σᵢ eᵢᵀΣeᵢ ≥ 2c^{γ+5}⟨V̊⟩^{γ+2}` (the two tangential
eigenvalues). -/
theorem cmp_sum_sigmaForm_ge {γ c : ℝ} (hc : 0 ≤ c) (u V : Vel 3) :
    2 * (c ^ (γ + 5) * bracket (ringV c u V) ^ (γ + 2)) ≤
      ∑ i : Fin 3, sigmaForm γ c u V (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  set z := ringV c u V with hz
  set b := EuclideanSpace.basisFun (Fin 3) ℝ with hbdef
  have hb : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hj : 0 ≤ bracket z ^ γ := Real.rpow_nonneg (bracket_pos z).le _
  have hj2 : 0 ≤ bracket z ^ (γ + 2) := Real.rpow_nonneg (bracket_pos z).le _
  have hc5 : 0 ≤ c ^ (γ + 5) := Real.rpow_nonneg hc _
  have hpar : ∑ i, ⟪z, b i⟫ ^ 2 = ‖z‖ ^ 2 := by
    have := b.sum_inner_mul_inner z z
    rw [real_inner_self_eq_norm_sq] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq, real_inner_comm (b i) z]
  have hP : 2 ≤ ∑ i, ⟪perpProj z (b i), b i⟫ := by
    simp_rw [cmp_inner_perpProj_eq, hb, one_pow]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hpar]
    have : ‖z‖ ^ 2 / ‖z‖ ^ 2 ≤ 1 := div_self_le_one _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    linarith
  have hterm : ∀ i, c ^ (γ + 5) * bracket z ^ (γ + 2) * ⟪perpProj z (b i), b i⟫ ≤
      sigmaForm γ c u V (b i) := by
    intro i
    have h1 := cmp_inner_perpProj_le z (b i)
    have h0 : 0 ≤ bracket z ^ γ * (‖b i‖ ^ 2 - ⟪perpProj z (b i), b i⟫) :=
      mul_nonneg hj (by linarith)
    unfold sigmaForm
    rw [← hz]
    nlinarith [mul_nonneg hc5 h0]
  calc 2 * (c ^ (γ + 5) * bracket z ^ (γ + 2))
      ≤ c ^ (γ + 5) * bracket z ^ (γ + 2) * ∑ i, ⟪perpProj z (b i), b i⟫ := by
        rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hP (mul_nonneg hc5 hj2)
    _ = ∑ i, c ^ (γ + 5) * bracket z ^ (γ + 2) * ⟪perpProj z (b i), b i⟫ := by
        rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i

/-- **`VᵀΣV`**: `VᵀΣV ≤ c^{γ+5}(⟨V̊⟩^γ|V|² + ⟨V̊⟩^{γ+2}|Ū|²)` (the component of `V`
orthogonal to `V̊ ∥ V − Ū` is that of `Ū`). -/
theorem cmp_sigmaForm_self_le {γ c : ℝ} (hc : 0 < c) (u V : Vel 3) :
    sigmaForm γ c u V V ≤ c ^ (γ + 5) * (bracket (ringV c u V) ^ γ * ‖V‖ ^ 2 +
      bracket (ringV c u V) ^ (γ + 2) * ‖u‖ ^ 2) := by
  set z := ringV c u V with hz
  have hV : V = u + c • z := (add_smul_ringV hc.ne' u V).symm
  have hPV : ⟪perpProj z V, V⟫ ≤ ‖u‖ ^ 2 := by
    rw [cmp_inner_perpProj_eq]
    by_cases hz0 : z = 0
    · have hVu : V = u := by rw [hV, hz0, smul_zero, add_zero]
      have := div_nonneg (sq_nonneg ⟪z, V⟫) (sq_nonneg ‖z‖)
      rw [← hVu]; linarith
    · have hn : 0 < ‖z‖ ^ 2 := by positivity
      have e1 : ‖V‖ ^ 2 = ‖u‖ ^ 2 + 2 * c * ⟪z, u⟫ + c ^ 2 * ‖z‖ ^ 2 := by
        rw [hV, norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow,
          sq_abs, real_inner_comm]
        ring
      have e2 : ⟪z, V⟫ = ⟪z, u⟫ + c * ‖z‖ ^ 2 := by
        rw [hV, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      rw [e1, e2]
      have e3 : (⟪z, u⟫ + c * ‖z‖ ^ 2) ^ 2 / ‖z‖ ^ 2 =
          ⟪z, u⟫ ^ 2 / ‖z‖ ^ 2 + 2 * c * ⟪z, u⟫ + c ^ 2 * ‖z‖ ^ 2 := by
        field_simp; ring
      rw [e3]
      have := div_nonneg (sq_nonneg ⟪z, u⟫) hn.le
      linarith
  have hj : 0 ≤ bracket z ^ γ := Real.rpow_nonneg (bracket_pos z).le _
  have hj2 : 0 ≤ bracket z ^ (γ + 2) := Real.rpow_nonneg (bracket_pos z).le _
  have hc5 : 0 ≤ c ^ (γ + 5) := Real.rpow_nonneg hc.le _
  have h0 := inner_perpProj_self_nonneg z V
  unfold sigmaForm
  rw [← hz]
  have : bracket z ^ γ * (‖V‖ ^ 2 - ⟪perpProj z V, V⟫) + bracket z ^ (γ + 2) * ⟪perpProj z V, V⟫ ≤
      bracket z ^ γ * ‖V‖ ^ 2 + bracket z ^ (γ + 2) * ‖u‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hPV hj2, mul_nonneg hj h0]
  exact mul_le_mul_of_nonneg_left this hc5

/-! ### The weight `⟨V⟩^{−p}` -/

/-- `cmpWeight p X` is given pointwise by `fun W => bracket X * (1 + ‖W‖ ^ 2) ^ (-p / 2)`. -/
theorem cmpWeight_eq (p : ℝ) (X : Vel 3) :
    cmpWeight p X = fun W => bracket X * (1 + ‖W‖ ^ 2) ^ (-p / 2) := by
  funext W; rw [cmpWeight, bracket_rpow_eq]

/-- The derivative of `(1 + |y|²)^a`. -/
theorem cmp_hasFDerivAt_pow (a : ℝ) (x : Vel 3) :
    HasFDerivAt (fun y : Vel 3 => (1 + ‖y‖ ^ 2) ^ a)
      ((a * (1 + ‖x‖ ^ 2) ^ (a - 1) * 2) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : Vel 3 => 1 + ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
    have := ((hasFDerivAt_id x).norm_sq).const_add 1
    simpa using this
  have h2 := h1.rpow_const (p := a) (Or.inl (by positivity))
  refine h2.congr_fderiv ?_
  ext k
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- **The Hessian of `J⟨V⟩^{−p}`**:
`∂_k∂_e(J⟨·⟩^{−p})(V) = pJ⟨V⟩^{−p−4}((p+2)⟪V,k⟫⟪e,V⟫ − ⟨V⟩²⟪e,k⟫)`. -/
theorem cmp_hess (p J : ℝ) (e V k : Vel 3) :
    fderiv ℝ (fun x => fderiv ℝ (fun W : Vel 3 => J * (1 + ‖W‖ ^ 2) ^ (-p / 2)) x e) V k =
      p * J * (1 + ‖V‖ ^ 2) ^ (-p / 2 - 2) *
        ((p + 2) * ⟪V, k⟫ * ⟪e, V⟫ - (1 + ‖V‖ ^ 2) * ⟪e, k⟫) := by
  have h1 : (fun x => fderiv ℝ (fun W : Vel 3 => J * (1 + ‖W‖ ^ 2) ^ (-p / 2)) x e) =
      fun x => (-p * J) * (1 + ‖x‖ ^ 2) ^ (-p / 2 - 1) * ⟪e, x⟫ := by
    funext x
    rw [((cmp_hasFDerivAt_pow (-p / 2) x).const_mul J).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm]
    ring
  have h2 : HasFDerivAt (fun x => (-p * J) * (1 + ‖x‖ ^ 2) ^ (-p / 2 - 1) * ⟪e, x⟫) _ V :=
    ((cmp_hasFDerivAt_pow (-p / 2 - 1) V).const_mul (-p * J)).mul (innerSL ℝ e).hasFDerivAt
  rw [h1, h2.fderiv]
  have hN : 0 < 1 + ‖V‖ ^ 2 := by positivity
  have e1 : (1 + ‖V‖ ^ 2) ^ (-p / 2 - 1) = (1 + ‖V‖ ^ 2) ^ (-p / 2 - 2) * (1 + ‖V‖ ^ 2) := by
    rw [show -p / 2 - 1 = (-p / 2 - 2) + 1 by ring, Real.rpow_add hN, Real.rpow_one]
  have e2 : -p / 2 - 1 - 1 = -p / 2 - 2 := by ring
  simp only [add_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, e2]
  rw [e1]
  ring

/-- **The transport of `Φ = ⟨X⟩⟨V⟩^{−p}`**: for `a ≥ 0`, `b ≤ 0`, `p ≥ 0`,
`∇_XΦ·(aX + V) + ∇_VΦ·(bV) ≥ −⟨V⟩^{−p}|V|`. -/
theorem cmp_transport_ge {p : ℝ} (hp : 0 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0)
    (X V : Vel 3) :
    -(bracket V ^ (-p) * ‖V‖) ≤ fderiv ℝ (fun Y => cmpWeight p Y V) X (a • X + V) +
      fderiv ℝ (cmpWeight p X) V (b • V) := by
  have hNX : 0 < 1 + ‖X‖ ^ 2 := by positivity
  have hNV : 0 < 1 + ‖V‖ ^ 2 := by positivity
  set ρ := bracket V ^ (-p) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (bracket_pos V).le _
  -- the `X`-derivative
  have hjX : (fun Y => cmpWeight p Y V) = fun Y => ρ * (1 + ‖Y‖ ^ 2) ^ (1 / 2 : ℝ) := by
    funext Y; rw [cmpWeight, bracket, Real.sqrt_eq_rpow, mul_comm]
  have hTX : fderiv ℝ (fun Y => cmpWeight p Y V) X (a • X + V) =
      ρ * ((1 + ‖X‖ ^ 2) ^ (1 / 2 - 1 : ℝ) * (a * ‖X‖ ^ 2 + ⟪X, V⟫)) := by
    rw [hjX, ((cmp_hasFDerivAt_pow (1 / 2) X).const_mul ρ).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hJinv : (1 + ‖X‖ ^ 2) ^ (1 / 2 - 1 : ℝ) = (bracket X)⁻¹ := by
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hNX.le, bracket,
      Real.sqrt_eq_rpow]
  have hXJ : ‖X‖ ≤ bracket X := by
    unfold bracket; exact Real.le_sqrt_of_sq_le (by linarith)
  have hJ := bracket_pos X
  have hTX' : -(ρ * ‖V‖) ≤ fderiv ℝ (fun Y => cmpWeight p Y V) X (a • X + V) := by
    rw [hTX, hJinv]
    have h1 : -(‖X‖ * ‖V‖) ≤ a * ‖X‖ ^ 2 + ⟪X, V⟫ := by
      have := neg_abs_le ⟪X, V⟫
      have := abs_real_inner_le_norm X V
      nlinarith [mul_nonneg ha (sq_nonneg ‖X‖)]
    have h2 : (bracket X)⁻¹ * ‖X‖ ≤ 1 := by rw [inv_mul_le_one₀ hJ]; exact hXJ
    have h3 : -‖V‖ ≤ (bracket X)⁻¹ * (a * ‖X‖ ^ 2 + ⟪X, V⟫) := by
      have h4 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hJ.le)
      have h5 := mul_le_mul_of_nonneg_right h2 (norm_nonneg V)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hρ0]
  -- the `V`-derivative
  have hTV : 0 ≤ fderiv ℝ (cmpWeight p X) V (b • V) := by
    rw [cmpWeight_eq, ((cmp_hasFDerivAt_pow (-p / 2) V).const_mul (bracket X)).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      inner_smul_right, real_inner_self_eq_norm_sq]
    have h0 : 0 ≤ (1 + ‖V‖ ^ 2) ^ (-p / 2 - 1) := Real.rpow_nonneg hNV.le _
    have h1 : 0 ≤ -p * b := by nlinarith
    have : bracket X * (-p / 2 * (1 + ‖V‖ ^ 2) ^ (-p / 2 - 1) * 2 * (b * ‖V‖ ^ 2)) =
        bracket X * (1 + ‖V‖ ^ 2) ^ (-p / 2 - 1) * (-p * b) * ‖V‖ ^ 2 := by ring
    rw [this]
    have := hJ.le
    positivity
  linarith

/-- `c^{γ+5}⟨V̊⟩^{γ+2} = (c^{γ+3}⟨V̊⟩^γ)(c² + |V − Ū|²)` and
`c^{γ+5}⟨V̊⟩^γ = (c^{γ+3}⟨V̊⟩^γ)c²`. -/
theorem cmp_rpow_split {γ c : ℝ} (hc : 0 < c) (u V : Vel 3) :
    c ^ (γ + 5) * bracket (ringV c u V) ^ (γ + 2) =
        c ^ (γ + 3) * bracket (ringV c u V) ^ γ * (c ^ 2 + ‖V - u‖ ^ 2) ∧
      c ^ (γ + 5) * bracket (ringV c u V) ^ γ = c ^ (γ + 3) * bracket (ringV c u V) ^ γ * c ^ 2 :=
          by
  have hj := bracket_pos (ringV c u V)
  have e5 : c ^ (γ + 5) = c ^ (γ + 3) * c ^ 2 := by
    rw [show γ + 5 = (γ + 3) + 2 by ring, Real.rpow_add hc,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have ej : bracket (ringV c u V) ^ (γ + 2) = bracket (ringV c u V) ^ γ *
      bracket (ringV c u V) ^ 2 := by
    rw [Real.rpow_add hj, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have ej2 : c ^ 2 * bracket (ringV c u V) ^ 2 = c ^ 2 + ‖V - u‖ ^ 2 := by
    have h1 : bracket (ringV c u V) ^ 2 = 1 + ‖ringV c u V‖ ^ 2 := by
      unfold bracket; rw [Real.sq_sqrt (by positivity)]
    have h2 : V - u = c • ringV c u V := by
      rw [ringV, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    rw [h1, h2, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    ring
  refine ⟨?_, by rw [e5]; ring⟩
  rw [e5, ej, ← ej2]
  ring

/-- **The collision term of the barrier weight** (non-divergence form, Lemma 10.5 and Lemma 5.1):
for `F = M + M₁^{1/2}G` in the small class and `p ≥ 0`, with `N = ⟨V⟩²`,
`L = C̄_s^{γ+3}⟨V̊⟩^γ` and `S = C̄_s² + |V − Ū|²`,
`Q(F, ⟨X⟩⟨·⟩^{−p})(V) ≤ ⟨X⟩N^{−p/2−2} L ((3/2)C₀p(p+2)(C̄_s²|V|² + S|Ū|²) − pNS/C₀ + K_d N²)`. -/
theorem cmp_collision_weight_le {γ : ℝ} (hγ : 0 ≤ γ) (B : Background) (Wt : SpatialWeight)
    (hadm : Admissible γ B.r) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ ζ C₀ Kd : ℝ, 0 < ζ ∧ ζ < 1 ∧ 0 < C₀ ∧ 0 ≤ Kd ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
      ∀ G : PhaseFn, IsPhaseRegular (etaBar B.r) G → B'.YkNorm Wt s ν kL (etaBar B.r) G ≤ ζ →
      ∀ p, 0 ≤ p → ∀ X V : Vel 3,
        collision γ (fun W => B'.M s X W + √(B'.M1 s X W) * G X W) (cmpWeight p X) V ≤
          bracket X * (1 + ‖V‖ ^ 2) ^ (-p / 2 - 2) *
            (B'.Cs s X ^ (γ + 3) * bracket (B'.Vring s X V) ^ γ) *
            (3 / 2 * C₀ * (p * (p + 2)) * (B'.Cs s X ^ 2 * ‖V‖ ^ 2 +
                (B'.Cs s X ^ 2 + ‖V - B'.Ubar X‖ ^ 2) * ‖B'.Ubar X‖ ^ 2) -
              p * (1 + ‖V‖ ^ 2) * (B'.Cs s X ^ 2 + ‖V - B'.Ubar X‖ ^ 2) / C₀ +
              Kd * (1 + ‖V‖ ^ 2) ^ 2) := by
  obtain ⟨ζ₀, hζ₀, hζ₀1, hpar⟩ := parabolicity hγ B Wt hadm ν hν hν1
  obtain ⟨C₀, hC₀1, hcomp⟩ := diffMatrix_M_comparable hγ
  obtain ⟨Kd, hKd0, hKd⟩ := cmp_divb_le hγ hadm.le_two B Wt hν hν1
  have hC₀ : 0 < C₀ := by linarith
  refine ⟨ζ₀, C₀, Kd, hζ₀, hζ₀1, hC₀, hKd0, fun B' hB s hs G hG hGn p hp X V => ?_⟩
  set c := B'.Cs s X with hcdef
  have hc : 0 < c := B'.Cs_pos s X
  set u := B'.Ubar X with hudef
  set j := bracket (B'.Vring s X V) with hjdef
  have hj1 : 1 ≤ j := one_le_bracket _
  have hring : ringV c u V = B'.Vring s X V := rfl
  set J := bracket X with hJdef
  have hJ : 0 < J := bracket_pos X
  set N := 1 + ‖V‖ ^ 2 with hNdef
  have hN : 0 < N := by positivity
  set m := N ^ (-p / 2 - 2) with hmdef
  have hm : 0 < m := Real.rpow_pos_of_pos hN _
  set F : Vel 3 → ℝ := fun W => B'.M s X W + √(B'.M1 s X W) * G X W with hFdef
  have hFS : IsSchwartzFn F := by
    obtain ⟨φ₁, h₁⟩ := B'.isSchwartzFn_M s X
    obtain ⟨φ₂, h₂⟩ := B'.isSchwartzFn_sqrtM1_mul s X (hG.schwartzFn X)
    refine ⟨φ₁ + φ₂, funext fun W => ?_⟩
    rw [show (φ₁ + φ₂) W = φ₁ W + φ₂ W from rfl, congrFun h₁ W, congrFun h₂ W]
  obtain ⟨φ, hφ⟩ := hFS
  set g : Vel 3 → ℝ := fun W => J * (1 + ‖W‖ ^ 2) ^ (-p / 2) with hgdef
  have hgw : cmpWeight p X = g := cmpWeight_eq p X
  have hC2 : ContDiff ℝ 2 g := by
    rw [← hgw]
    exact (contDiff_const.mul (contDiff_bracket_rpow (-p))).of_le
      (WithTop.coe_le_coe.2 le_top)
  rw [hgw]
  have hFd : Differentiable ℝ F := hφ ▸ φ.differentiable
  have hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * F w := by
    rw [← hφ]; exact integrable_weight_mul_schwartz φ (by linarith)
  have hgi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * ‖gradient F w‖ := by
    rw [← hφ]; exact integrable_weight_mul_norm_gradient_schwartz φ (by linarith)
  have hQ := collision_eq_nondiv (d := 3) hγ hFd hfi hgi hC2 V
  have hfm : AEStronglyMeasurable F := hFd.continuous.aestronglyMeasurable
  have hfi' : Integrable fun w => (1 + ‖w - 0‖) ^ (γ + 2) * F w := by simpa using hfi
  set A : Vel 3 → Vel 3 := diffMatrix γ F V with hAdef
  have hAlin : A = diffCLM γ φ V := by
    funext ξ; rw [hAdef, ← hφ]; exact diffMatrix_eq_diffCLM (by linarith) φ V ξ
  have hterm : ∀ e : Vel 3, ⟪A (gradient (fun x => fderiv ℝ g x e) V), e⟫ =
      p * J * m * ((p + 2) * ⟪V, A e⟫ * ⟪e, V⟫ - N * ⟪e, A e⟫) := by
    intro e
    rw [hAdef, inner_diffMatrix_comm (by linarith) hfm hfi', inner_gradient_left, hgdef,
      cmp_hess]
  simp_rw [hterm] at hQ
  have hsum : ∑ i : Fin 3, ⟪V, A (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫ *
      ⟪EuclideanSpace.basisFun (Fin 3) ℝ i, V⟫ = ⟪V, A V⟫ := by
    rw [hAlin, Background.inner_clm_self]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [EuclideanSpace.basisFun_apply]
    rw [mul_comm]
    congr 1; exact real_inner_comm _ _
  obtain ⟨P1, hP1def⟩ : ∃ x, x = ⟪V, A V⟫ := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ x, x = ∑ i : Fin 3, ⟪EuclideanSpace.basisFun (Fin 3) ℝ i,
    A (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫ := ⟨_, rfl⟩
  have hgV : g V = J * m * N ^ 2 := by
    have e : m * N ^ 2 = N ^ (-p / 2) := by
      rw [hmdef, ← Real.rpow_natCast N 2, ← Real.rpow_add hN]
      congr 1; push_cast; ring
    rw [mul_assoc, e]
  set D := divergence (drift γ F) V with hDdef
  have hQ' : collision γ F g V = J * m * (p * (p + 2) * P1 - p * N * T - N ^ 2 * D) := by
    rw [hQ, hP1def, hTdef, hgV, ← hsum]
    have hs : ∀ (a b t : Fin 3 → ℝ), ∑ i, p * J * m * ((p + 2) * a i * b i - N * t i) =
        p * J * m * ((p + 2) * ∑ i, a i * b i - N * ∑ i, t i) := by
      intro a b t
      simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs (fun i => ⟪V, A (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫)
      (fun i => ⟪EuclideanSpace.basisFun (Fin 3) ℝ i, V⟫)
      (fun i => ⟪EuclideanSpace.basisFun (Fin 3) ℝ i, A (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫)]
    ring
  set L := c ^ (γ + 3) * bracket (B'.Vring s X V) ^ γ with hLdef
  set S := c ^ 2 + ‖V - u‖ ^ 2 with hSdef
  obtain ⟨hsplit1, hsplit2⟩ := cmp_rpow_split (γ := γ) hc u V
  rw [hring] at hsplit1 hsplit2
  have hMloc : B'.M s X = Mloc c u := rfl
  have hP1 : P1 ≤ 3 / 2 * C₀ * (L * (c ^ 2 * ‖V‖ ^ 2 + S * ‖u‖ ^ 2)) := by
    have h1 := (hpar B' hB s hs G hG hGn X V V).2
    have h2 := (hcomp c hc u V V).2
    rw [← hMloc] at h2
    have h3 := cmp_sigmaForm_self_le (γ := γ) hc u V
    rw [hring] at h3
    have hP : P1 = ⟪diffMatrix γ F V V, V⟫ := by rw [hP1def, hAdef, real_inner_comm]
    have e : c ^ (γ + 5) * (bracket (B'.Vring s X V) ^ γ * ‖V‖ ^ 2 +
        bracket (B'.Vring s X V) ^ (γ + 2) * ‖u‖ ^ 2) =
        L * (c ^ 2 * ‖V‖ ^ 2 + S * ‖u‖ ^ 2) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, hsplit1, hsplit2]; ring
    rw [hP]
    calc _ ≤ 3 / 2 * ⟪diffMatrix γ (B'.M s X) V V, V⟫ := h1
      _ ≤ 3 / 2 * (C₀ * sigmaForm γ c u V V) := by linarith
      _ ≤ 3 / 2 * (C₀ * (c ^ (γ + 5) * (bracket (B'.Vring s X V) ^ γ * ‖V‖ ^ 2 +
          bracket (B'.Vring s X V) ^ (γ + 2) * ‖u‖ ^ 2))) := by gcongr
      _ = _ := by rw [e]; ring
  have hT : L * S / C₀ ≤ T := by
    have hb : ∀ i : Fin 3,
        sigmaForm γ c u V (EuclideanSpace.basisFun (Fin 3) ℝ i) / (2 * C₀) ≤
          ⟪EuclideanSpace.basisFun (Fin 3) ℝ i, A (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫ := by
      intro i
      set e := EuclideanSpace.basisFun (Fin 3) ℝ i
      have h1 := (hpar B' hB s hs G hG hGn X V e).1
      have h2 := (hcomp c hc u V e).1
      rw [← hMloc] at h2
      rw [real_inner_comm]
      have : sigmaForm γ c u V e / (2 * C₀) = 1 / 2 * (sigmaForm γ c u V e / C₀) := by
        field_simp
      rw [this]; linarith
    have hs2 := cmp_sum_sigmaForm_ge (γ := γ) hc.le u V
    rw [hring, hsplit1] at hs2
    calc L * S / C₀ = 2 * (L * S) / (2 * C₀) := by field_simp
      _ ≤ (∑ i : Fin 3, sigmaForm γ c u V (EuclideanSpace.basisFun (Fin 3) ℝ i)) / (2 * C₀) := by
          gcongr
      _ = ∑ i : Fin 3, sigmaForm γ c u V (EuclideanSpace.basisFun (Fin 3) ℝ i) / (2 * C₀) :=
          Finset.sum_div _ _ _
      _ ≤ T := by rw [hTdef]; exact Finset.sum_le_sum fun i _ => hb i
  have hD : -D ≤ Kd * L := by
    have h := hKd B' hB s hs G hG (hGn.trans hζ₀1.le) X V
    have := neg_abs_le D
    rw [hLdef, ← mul_assoc]; linarith
  have key : p * (p + 2) * P1 - p * N * T - N ^ 2 * D ≤
      L * (3 / 2 * C₀ * (p * (p + 2)) * (c ^ 2 * ‖V‖ ^ 2 + S * ‖u‖ ^ 2) -
        p * N * S / C₀ + Kd * N ^ 2) := by
    have a1 := mul_le_mul_of_nonneg_left hP1 (by positivity : 0 ≤ p * (p + 2))
    have a2 := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ p * N)
    have a4 := mul_le_mul_of_nonneg_left hD (sq_nonneg N)
    have e1 : p * N * (L * S / C₀) = L * (p * N * S / C₀) := by ring
    rw [e1] at a2
    linear_combination a1 + a2 + a4
  calc collision γ F g V = J * m * (p * (p + 2) * P1 - p * N * T - N ^ 2 * D) := hQ'
    _ ≤ J * m * (L * (3 / 2 * C₀ * (p * (p + 2)) * (c ^ 2 * ‖V‖ ^ 2 + S * ‖u‖ ^ 2) -
        p * N * S / C₀ + Kd * N ^ 2)) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-! ### Scalar bounds for the two velocity regimes -/

/-- `c²⟨V̊⟩² = c² + |V − Ū|²` and `c^{γ+3}⟨V̊⟩^γ = c³(c⟨V̊⟩)^γ`. -/
theorem cmp_cj {γ c : ℝ} (hc : 0 < c) (u V : Vel 3) :
    (c * bracket (ringV c u V)) ^ 2 = c ^ 2 + ‖V - u‖ ^ 2 ∧
      c ^ (γ + 3) * bracket (ringV c u V) ^ γ = c ^ 3 * (c * bracket (ringV c u V)) ^ γ := by
  have hj := bracket_pos (ringV c u V)
  constructor
  · have h1 : bracket (ringV c u V) ^ 2 = 1 + ‖ringV c u V‖ ^ 2 := by
      unfold bracket; rw [Real.sq_sqrt (by positivity)]
    have h2 : V - u = c • ringV c u V := by
      rw [ringV, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    rw [mul_pow, h1, h2, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    ring
  · rw [Real.mul_rpow hc.le hj.le, Real.rpow_add hc,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring

/-- `x^γ ≤ 1 + x²` for `x ≥ 0`, `0 ≤ γ ≤ 2`. -/
theorem cmp_rpow_le_one_add_sq {x γ : ℝ} (hx : 0 ≤ x) (hγ : 0 ≤ γ) (hγ2 : γ ≤ 2) :
    x ^ γ ≤ 1 + x ^ 2 := by
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx h hγ
    nlinarith [sq_nonneg x]
  · have h1 : x ^ γ ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hγ2
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    linarith

/-- **The bracket for large velocities**: with `p = 8C₀(K_d + 1)`, `c ≤ K`, `|Ū| ≤ U₀`,
`v = |V| ≥ 2U₀ + 2` and `v ≥ (3/2)C₀p(p+2)C_b + 1`, the bracket of `cmp_collision_weight_le` is
`≤ −⟨V⟩⁴`. (`d = |V − Ū|`, `uu = |Ū|`.) -/
theorem cmp_bracket_large {C₀ Kd p K U₀ c v uu d Cb : ℝ} (hC₀ : 0 < C₀) (hKd : 0 ≤ Kd)
    (hp : p = 8 * C₀ * (Kd + 1)) (hc0 : 0 ≤ c) (hcK : c ≤ K) (hu0 : 0 ≤ uu) (huU : uu ≤ U₀)
    (hv : 2 * U₀ + 2 ≤ v) (hd1 : v - uu ≤ d) (hd2 : d ≤ v + uu)
    (hCb : Cb = K ^ 2 + U₀ ^ 2 * (K ^ 2 + 2 + 2 * U₀ ^ 2))
    (hR : 3 / 2 * C₀ * (p * (p + 2)) * Cb + 1 ≤ v) :
    3 / 2 * C₀ * (p * (p + 2)) * (c ^ 2 * v ^ 2 + (c ^ 2 + d ^ 2) * uu ^ 2) -
      p * (1 + v ^ 2) * (c ^ 2 + d ^ 2) / C₀ + Kd * (1 + v ^ 2) ^ 2 ≤ -(1 + v ^ 2) ^ 2 := by
  have hU0 : 0 ≤ U₀ := hu0.trans huU
  have hv0 : 0 ≤ v := by linarith
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  set N := 1 + v ^ 2 with hN
  have hv2 := sq_nonneg v
  have hN1 : 1 ≤ N := by linarith
  have hvN : v ≤ N := by have := sq_nonneg (v - 1); nlinarith
  have hv2N : v ^ 2 ≤ N := by linarith
  -- `c² + d² ≥ N/4`
  have hd3 : v / 2 + 1 ≤ d := by linarith
  have hdd : (v / 2 + 1) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hd3 2
  have hS : N / 4 ≤ c ^ 2 + d ^ 2 := by
    have := sq_nonneg c
    have e : (v / 2 + 1) ^ 2 = v ^ 2 / 4 + v + 1 := by ring
    rw [e] at hdd; linarith
  have hgood : 2 * (Kd + 1) * N ^ 2 ≤ p * N * (c ^ 2 + d ^ 2) / C₀ := by
    calc 2 * (Kd + 1) * N ^ 2 = p * N * (N / 4) / C₀ := by rw [hp]; field_simp; ring
      _ ≤ p * N * (c ^ 2 + d ^ 2) / C₀ := by gcongr
  -- the bad terms
  have hc2 : c ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hc0 hcK 2
  have huu2 : uu ^ 2 ≤ U₀ ^ 2 := pow_le_pow_left₀ hu0 huU 2
  have hd0 : 0 ≤ d := by linarith
  have hd5 : d ^ 2 ≤ (v + U₀) ^ 2 := pow_le_pow_left₀ hd0 (by linarith) 2
  have hd4 : d ^ 2 ≤ 2 * v ^ 2 + 2 * U₀ ^ 2 := by
    have := sq_nonneg (v - U₀)
    have e : (v + U₀) ^ 2 = 2 * v ^ 2 + 2 * U₀ ^ 2 - (v - U₀) ^ 2 := by ring
    linarith
  have hbad : c ^ 2 * v ^ 2 + (c ^ 2 + d ^ 2) * uu ^ 2 ≤ Cb * N := by
    have h1 : c ^ 2 * v ^ 2 ≤ K ^ 2 * N :=
      mul_le_mul hc2 hv2N (sq_nonneg _) (sq_nonneg _)
    have h2 : (c ^ 2 + d ^ 2) * uu ^ 2 ≤ (K ^ 2 + 2 * v ^ 2 + 2 * U₀ ^ 2) * U₀ ^ 2 :=
      mul_le_mul (by linarith) huu2 (sq_nonneg _) (by positivity)
    have h4 : K ^ 2 + 2 * v ^ 2 + 2 * U₀ ^ 2 ≤ (K ^ 2 + 2 + 2 * U₀ ^ 2) * N := by
      have a := mul_le_mul_of_nonneg_left hN1 (sq_nonneg K)
      have b := mul_le_mul_of_nonneg_left hN1 (sq_nonneg U₀)
      have e : (K ^ 2 + 2 + 2 * U₀ ^ 2) * N = K ^ 2 * N + 2 * N + 2 * (U₀ ^ 2 * N) := by ring
      rw [e]; linarith
    have h3 := mul_le_mul_of_nonneg_right h4 (sq_nonneg U₀)
    rw [hCb]
    have e : (K ^ 2 + U₀ ^ 2 * (K ^ 2 + 2 + 2 * U₀ ^ 2)) * N =
        K ^ 2 * N + (K ^ 2 + 2 + 2 * U₀ ^ 2) * N * U₀ ^ 2 := by ring
    rw [e]; linarith
  have hA0 : 0 ≤ 3 / 2 * C₀ * (p * (p + 2)) := by positivity
  have hb2 : 3 / 2 * C₀ * (p * (p + 2)) * (c ^ 2 * v ^ 2 + (c ^ 2 + d ^ 2) * uu ^ 2) ≤
      N ^ 2 := by
    calc _ ≤ 3 / 2 * C₀ * (p * (p + 2)) * (Cb * N) := mul_le_mul_of_nonneg_left hbad hA0
      _ = (3 / 2 * C₀ * (p * (p + 2)) * Cb) * N := by ring
      _ ≤ N * N := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = N ^ 2 := by ring
  have hKdN : 0 ≤ Kd * N ^ 2 := by positivity
  linear_combination hb2 + hgood + hKdN

/-- **The bracket for bounded velocities**: for `|V| ≤ R`, the bracket of
`cmp_collision_weight_le` is bounded by a constant. -/
theorem cmp_bracket_small {C₀ Kd p K U₀ c v uu d R : ℝ} (hC₀ : 0 < C₀) (hp : 0 ≤ p)
    (hc0 : 0 ≤ c) (hcK : c ≤ K) (hu0 : 0 ≤ uu) (huU : uu ≤ U₀) (hv0 : 0 ≤ v) (hvR : v ≤ R)
    (hd0 : 0 ≤ d) (hd2 : d ≤ v + uu) :
    3 / 2 * C₀ * (p * (p + 2)) * (c ^ 2 * v ^ 2 + (c ^ 2 + d ^ 2) * uu ^ 2) -
      p * (1 + v ^ 2) * (c ^ 2 + d ^ 2) / C₀ + Kd * (1 + v ^ 2) ^ 2 ≤
    3 / 2 * C₀ * (p * (p + 2)) * (K ^ 2 * R ^ 2 + (K ^ 2 + 2 * R ^ 2 + 2 * U₀ ^ 2) * U₀ ^ 2) +
      |Kd| * (1 + R ^ 2) ^ 2 := by
  have hU0 : 0 ≤ U₀ := hu0.trans huU
  have hc2 : c ^ 2 ≤ K ^ 2 := by nlinarith
  have huu2 : uu ^ 2 ≤ U₀ ^ 2 := by nlinarith
  have hv2 : v ^ 2 ≤ R ^ 2 := by nlinarith
  have hd4 : d ^ 2 ≤ 2 * R ^ 2 + 2 * U₀ ^ 2 := by nlinarith [sq_nonneg (v - uu)]
  have h1 : c ^ 2 * v ^ 2 + (c ^ 2 + d ^ 2) * uu ^ 2 ≤
      K ^ 2 * R ^ 2 + (K ^ 2 + 2 * R ^ 2 + 2 * U₀ ^ 2) * U₀ ^ 2 :=
    add_le_add (mul_le_mul hc2 hv2 (sq_nonneg _) (sq_nonneg _))
      (mul_le_mul (by linarith) huu2 (sq_nonneg _) (by positivity))
  have h2 : 0 ≤ p * (1 + v ^ 2) * (c ^ 2 + d ^ 2) / C₀ := by positivity
  have h3 : Kd * (1 + v ^ 2) ^ 2 ≤ |Kd| * (1 + R ^ 2) ^ 2 := by
    have : (1 + v ^ 2) ^ 2 ≤ (1 + R ^ 2) ^ 2 := by
      have := sq_nonneg v
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc Kd * (1 + v ^ 2) ^ 2 ≤ |Kd| * (1 + v ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left this (abs_nonneg _)
  have hA0 : 0 ≤ 3 / 2 * C₀ * (p * (p + 2)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hA0]

/-- **Diffusion beats transport for large velocities**: if `c ≥ c₀⟨X⟩^{1−r}` with `r < 4/3`,
`c⟨V̊⟩ ≥ |V|/2` and `|V| ≥ 2 max(1, (2/c₀³)²)`, then `c^{γ+3}⟨V̊⟩^γ⟨X⟩ ≥ |V|` (`γ ≥ 3/2`). -/
theorem cmp_L_ge {γ r c₀ c j J v : ℝ} (hγ : 3 / 2 ≤ γ) (hr : r < 4 / 3) (hc₀ : 0 < c₀)
    (hJ : 1 ≤ J) (hc : c₀ * J ^ (-r + 1) ≤ c) (hj : 0 ≤ j) (hcj : v / 2 ≤ c * j)
    (hv : 2 * max 1 ((2 / c₀ ^ 3) ^ 2) ≤ v) :
    v ≤ c ^ 3 * (c * j) ^ γ * J := by
  set x := v / 2 with hx
  have hx1 : 1 ≤ x := by have := le_max_left 1 ((2 / c₀ ^ 3) ^ 2); linarith
  have hx2 : (2 / c₀ ^ 3) ^ 2 ≤ x := by have := le_max_right 1 ((2 / c₀ ^ 3) ^ 2); linarith
  have hx0 : 0 < x := by linarith
  set t := J ^ (-r + 1) with ht
  have hJ0 : 0 < J := by linarith
  have ht0 : 0 < t := Real.rpow_pos_of_pos hJ0 _
  have hc0 : 0 < c := lt_of_lt_of_le (mul_pos hc₀ ht0) hc
  -- `x^γ ≥ x · 2/c₀³`
  have hxγ : x * (2 / c₀ ^ 3) ≤ (c * j) ^ γ := by
    have h1 : x ^ γ ≤ (c * j) ^ γ := Real.rpow_le_rpow hx0.le hcj (by linarith)
    have h2 : x ^ γ = x * x ^ (γ - 1) := by
      rw [← Real.rpow_one_add' hx0.le (by linarith)]; congr 1; ring
    have h3 : x ^ (1 / 2 : ℝ) ≤ x ^ (γ - 1) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h4 : 2 / c₀ ^ 3 ≤ x ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc 2 / c₀ ^ 3 = √((2 / c₀ ^ 3) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ √x := Real.sqrt_le_sqrt hx2
    have h5 := mul_le_mul_of_nonneg_left (h4.trans h3) hx0.le
    rw [← h2] at h5
    linarith
  -- `c³J ≥ c₀³`
  have htJ : 1 ≤ t ^ 3 * J := by
    have e : t ^ 3 * J = J ^ ((-r + 1) * 3 + 1) := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hJ0.le, Real.rpow_add hJ0, Real.rpow_one]
      norm_num
    rw [e]; exact Real.one_le_rpow hJ (by linarith)
  have hc3 : (c₀ * t) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by positivity) hc 3
  have hcJ : c₀ ^ 3 ≤ c ^ 3 * J := by
    calc c₀ ^ 3 = c₀ ^ 3 * 1 := (mul_one _).symm
      _ ≤ c₀ ^ 3 * (t ^ 3 * J) := mul_le_mul_of_nonneg_left htJ (by positivity)
      _ = (c₀ * t) ^ 3 * J := by ring
      _ ≤ c ^ 3 * J := mul_le_mul_of_nonneg_right hc3 hJ0.le
  have hcj0 : 0 ≤ (c * j) ^ γ := Real.rpow_nonneg (by positivity) _
  calc v = c₀ ^ 3 * (x * (2 / c₀ ^ 3)) := by rw [hx]; field_simp
    _ ≤ (c ^ 3 * J) * (c * j) ^ γ := mul_le_mul hcJ hxγ (by positivity) (by positivity)
    _ = _ := by ring

/-- The closing scalar step for large velocities. -/
theorem cmp_final_large {Qc e lam J m N2 v T : ℝ} (h1 : Qc ≤ -(m * N2 * v)) (hv0 : 0 ≤ v)
    (hm : 0 < m) (hN2 : 0 < N2) (he : 1 ≤ e) (hlam : 0 < lam) (hJ : 0 < J)
    (htr : -(m * N2 * v) ≤ T) : e * Qc < lam * (J * (m * N2)) + T := by
  have h0 : 0 ≤ m * N2 * v := by positivity
  have hq0 : Qc ≤ 0 := by linarith
  have h2 : e * Qc ≤ 1 * Qc := mul_le_mul_of_nonpos_right he hq0
  have h3 : 0 < lam * (J * (m * N2)) := by positivity
  linarith

/-- The closing scalar step for bounded velocities. -/
theorem cmp_final_small {Qc e E L₀ I₀ R J m N2 v T : ℝ} (h1 : Qc ≤ J * m * (L₀ * I₀))
    (hL₀ : 0 ≤ L₀) (hI₀ : 0 ≤ I₀) (he : 1 ≤ e) (heE : e ≤ E) (hJ : 1 ≤ J) (hm : 0 < m)
    (hN : 1 ≤ N2) (hv0 : 0 ≤ v) (hvR : v < R) (htr : -(m * N2 * v) ≤ T) :
    e * Qc < (|E| * L₀ * I₀ + R + 1) * (J * (m * N2)) + T := by
  have hJ0 : 0 < J := by linarith
  have hQ0 : 0 ≤ J * m * (L₀ * I₀) := by positivity
  have hE : e ≤ |E| := heE.trans (le_abs_self E)
  have h2 : e * Qc ≤ |E| * (J * m * (L₀ * I₀)) :=
    calc e * Qc ≤ e * (J * m * (L₀ * I₀)) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right hE hQ0
  have h3 : |E| * (J * m * (L₀ * I₀)) ≤ |E| * L₀ * I₀ * (J * (m * N2)) := by
    have h0 : 0 ≤ |E| * L₀ * I₀ * J * m := by positivity
    have := mul_le_mul_of_nonneg_left hN h0
    have e1 : |E| * (J * m * (L₀ * I₀)) = |E| * L₀ * I₀ * J * m * 1 := by ring
    have e2 : |E| * L₀ * I₀ * (J * (m * N2)) = |E| * L₀ * I₀ * J * m * N2 := by ring
    linarith
  have hmN : 0 < m * N2 := mul_pos hm (by linarith)
  have h4 : (R + 1) * (m * N2) ≤ (R + 1) * (J * (m * N2)) := by
    have := mul_le_mul_of_nonneg_right hJ hmN.le
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5 : m * N2 * v < (R + 1) * (m * N2) := by
    rw [mul_comm (R + 1)]; exact mul_lt_mul_of_pos_left (by linarith) hmN
  have e2 : (|E| * L₀ * I₀ + R + 1) * (J * (m * N2)) =
      |E| * L₀ * I₀ * (J * (m * N2)) + (R + 1) * (J * (m * N2)) := by ring
  linarith

/-- **The supersolution barrier** (BCGJVY §10.5, comparison step): there are `ζ > 0` and `p > 0`
such that for every `E` there is `λ` with
`e Q(F, Φ(X, ·))(V) < λΦ + ∇_XΦ·(c̄_x X + V) + ∇_VΦ·(c̄_v V)` for `F = M + M₁^{1/2}G`,
`‖G‖_{Y^{k_L}_{η̄}} ≤ ζ`, `e ∈ [1, E]`, uniformly over siblings, `s ≥ 0` and `(X, V)`.
(For `|V|` large the diffusion `−p tr A[F]/⟨V⟩²` beats `∇·b[F]`, the radial term
`p(p+2)⟪A[F]V, V⟫/⟨V⟩⁴` and the transport `|V|/⟨X⟩` of `⟨X⟩`; bounded velocities are absorbed
by `λ`.) -/
theorem cmp_barrier_super {γ : ℝ} (hγ : 0 ≤ γ) (B : Background) (Wt : SpatialWeight)
    (hadm : Admissible γ B.r) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ ζ p : ℝ, 0 < ζ ∧ 0 < p ∧ ∀ E : ℝ, ∃ lam : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
      ∀ G : PhaseFn, IsPhaseRegular (etaBar B.r) G → B'.YkNorm Wt s ν kL (etaBar B.r) G ≤ ζ →
      ∀ e ∈ Icc (1 : ℝ) E, ∀ X V : Vel 3,
        e * collision γ (fun W => B'.M s X W + √(B'.M1 s X W) * G X W) (cmpWeight p X) V <
          lam * cmpWeight p X V + fderiv ℝ (fun Y => cmpWeight p Y V) X (B'.cx • X + V) +
            fderiv ℝ (cmpWeight p X) V (B'.cv • V) := by
  obtain ⟨ζ, C₀, Kd, hζ, -, hC₀, hKd0, hQ⟩ := cmp_collision_weight_le hγ B Wt hadm hν hν1
  obtain ⟨c₀, K, hc₀, hK, hb⟩ := Background.SpAux.Cs_bounds B
  obtain ⟨Ku, hKu0, hU⟩ := Background.SpAux.Ubar_le B
  have hγ32 : 3 / 2 ≤ γ := by linarith [hadm.sqrt3_lt, sqrt_three_gt]
  have hr43 := hadm.r_lt_four_thirds
  set U₀ := Ku * K with hU₀
  have hU00 : 0 ≤ U₀ := by positivity
  set p := 8 * C₀ * (Kd + 1) with hpdef
  have hp : 0 < p := by positivity
  set Cb := K ^ 2 + U₀ ^ 2 * (K ^ 2 + 2 + 2 * U₀ ^ 2) with hCb
  set R := max (max (2 * U₀ + 2) (3 / 2 * C₀ * (p * (p + 2)) * Cb + 1))
    (2 * max 1 ((2 / c₀ ^ 3) ^ 2)) with hRdef
  have hR1 : 2 * U₀ + 2 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR2 : 3 / 2 * C₀ * (p * (p + 2)) * Cb + 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR3 : 2 * max 1 ((2 / c₀ ^ 3) ^ 2) ≤ R := le_max_right _ _
  have hR0 : 0 < R := by linarith
  refine ⟨ζ, p, hζ, hp, fun E => ?_⟩
  set L₀ := K ^ 3 * (1 + (K ^ 2 + 2 * R ^ 2 + 2 * U₀ ^ 2)) with hL₀
  set I₀ := 3 / 2 * C₀ * (p * (p + 2)) * (K ^ 2 * R ^ 2 + (K ^ 2 + 2 * R ^ 2 + 2 * U₀ ^ 2) *
    U₀ ^ 2) + |Kd| * (1 + R ^ 2) ^ 2 with hI₀
  have hL₀0 : 0 ≤ L₀ := by positivity
  have hI₀0 : 0 ≤ I₀ := by positivity
  refine ⟨|E| * L₀ * I₀ + R + 1, fun B' hB s hs G hG hGn e he X V => ?_⟩
  have hQb := hQ B' hB s hs G hG hGn p hp.le X V
  have hr1 : 1 < B'.r := B'.P.one_lt_r
  have hcx : 0 ≤ B'.cx := by show 0 ≤ 1 / B'.r; positivity
  have hcv : B'.cv ≤ 0 := by
    show 1 / B'.r - 1 ≤ 0
    rw [sub_nonpos, div_le_one (by linarith)]; linarith
  have htr := cmp_transport_ge hp.le hcx hcv X V
  set c := B'.Cs s X with hcdef
  have hc : 0 < c := B'.Cs_pos s X
  set u := B'.Ubar X with hudef
  have hring : ringV c u V = B'.Vring s X V := rfl
  obtain ⟨hcj2, hLsplit⟩ := cmp_cj (γ := γ) hc u V
  rw [hring] at hcj2 hLsplit
  set j := bracket (B'.Vring s X V) with hjdef
  have hj0 : 0 ≤ j := (bracket_pos _).le
  set J := bracket X with hJdef
  have hJ1 : 1 ≤ J := one_le_bracket X
  set v := ‖V‖ with hvdef
  set d := ‖V - u‖ with hddef
  set N := 1 + v ^ 2 with hNdef
  have hN : 0 < N := by positivity
  set m := N ^ (-p / 2 - 2) with hmdef
  have hm : 0 < m := Real.rpow_pos_of_pos hN _
  set L := c ^ (γ + 3) * j ^ γ with hLdef
  have hL0 : 0 ≤ L := by positivity
  set I := 3 / 2 * C₀ * (p * (p + 2)) * (c ^ 2 * v ^ 2 + (c ^ 2 + d ^ 2) * ‖u‖ ^ 2) -
    p * N * (c ^ 2 + d ^ 2) / C₀ + Kd * N ^ 2 with hIdef
  have hρ : bracket V ^ (-p) = m * N ^ 2 := by
    rw [bracket_rpow_eq, hmdef, ← Real.rpow_natCast N 2, ← Real.rpow_add hN]
    congr 1; push_cast; ring
  have hΦ : cmpWeight p X V = J * (m * N ^ 2) := by rw [cmpWeight, hρ]
  rw [hρ] at htr
  rw [hΦ, add_assoc]
  -- bounds on the background
  have hcK : c ≤ K := (hb B' hB s X).2 hs
  have hclow : c₀ * J ^ (-B.r + 1) ≤ c := (hb B' hB s X).1
  have huU : ‖u‖ ≤ U₀ := by
    calc ‖u‖ ≤ Ku * c := hU B' hB s X
      _ ≤ Ku * K := mul_le_mul_of_nonneg_left hcK hKu0
  have hd1 : v - ‖u‖ ≤ d := norm_sub_norm_le V u
  have hd2 : d ≤ v + ‖u‖ := norm_sub_le V u
  have hd0 : 0 ≤ d := norm_nonneg _
  have hv0 : 0 ≤ v := norm_nonneg _
  have hcj0 : 0 ≤ c * j := by positivity
  have hcjd : d ≤ c * j := by
    have h : d ^ 2 ≤ (c * j) ^ 2 := by rw [hcj2]; have := sq_nonneg c; linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero hcj0 h
  have he1 : 1 ≤ e := he.1
  have hmN : 0 < m * N ^ 2 := by positivity
  set Qc := collision γ (fun W => B'.M s X W + √(B'.M1 s X W) * G X W) (cmpWeight p X) V
    with hQc
  rcases le_or_gt R v with hvR | hvR
  · -- large velocities: the diffusion wins
    have hI : I ≤ -N ^ 2 := cmp_bracket_large hC₀ hKd0 rfl hc.le hcK (norm_nonneg _) huU
      (hR1.trans hvR) hd1 hd2 hCb (hR2.trans hvR)
    have hLJ : v ≤ L * J := by
      rw [hLsplit]
      refine cmp_L_ge hγ32 hr43 hc₀ hJ1 hclow hj0 ?_ (hR3.trans hvR)
      have : v / 2 + 1 ≤ d := by linarith
      linarith
    have h1 : Qc ≤ -(m * N ^ 2 * v) := by
      have a := mul_le_mul_of_nonneg_left hI (by positivity : (0 : ℝ) ≤ J * m * L)
      have b := mul_le_mul_of_nonneg_left hLJ hmN.le
      have e : J * m * L * -N ^ 2 = -(m * N ^ 2 * (L * J)) := by ring
      linarith
    exact cmp_final_large h1 hv0 hm (by positivity) he1 (by positivity) (by linarith) htr
  · -- bounded velocities: absorbed by `λ`
    have hI : I ≤ I₀ := cmp_bracket_small hC₀ hp.le hc.le hcK (norm_nonneg _) huU hv0
      hvR.le hd0 hd2
    have hL : L ≤ L₀ := by
      rw [hLsplit]
      have h1 := cmp_rpow_le_one_add_sq hcj0 (by linarith : 0 ≤ γ) hadm.le_two
      have h2 : (c * j) ^ 2 ≤ K ^ 2 + 2 * R ^ 2 + 2 * U₀ ^ 2 := by
        rw [hcj2]
        have hd5 : d ^ 2 ≤ (v + U₀) ^ 2 := pow_le_pow_left₀ hd0 (by linarith) 2
        have hc5 : c ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hc.le hcK 2
        have hv5 : v ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hv0 hvR.le 2
        have := sq_nonneg (v - U₀)
        have e : (v + U₀) ^ 2 = 2 * v ^ 2 + 2 * U₀ ^ 2 - (v - U₀) ^ 2 := by ring
        linarith
      have h3 : c ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ hc.le hcK 3
      calc c ^ 3 * (c * j) ^ γ ≤ c ^ 3 * (1 + (c * j) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ K ^ 3 * (1 + (K ^ 2 + 2 * R ^ 2 + 2 * U₀ ^ 2)) :=
            mul_le_mul h3 (by linarith) (by positivity) (by positivity)
    have h1 : Qc ≤ J * m * (L₀ * I₀) := by
      refine hQb.trans ?_
      have a1 : L * I ≤ L * I₀ := mul_le_mul_of_nonneg_left hI hL0
      have a2 : L * I₀ ≤ L₀ * I₀ := mul_le_mul_of_nonneg_right hL hI₀0
      have := mul_le_mul_of_nonneg_left (a1.trans a2) (by positivity : (0 : ℝ) ≤ J * m)
      have e : J * m * L * I = J * m * (L * I) := by ring
      linarith
    exact cmp_final_small h1 hL₀0 hI₀0 he1 he.2 hJ1 hm
      (one_le_pow₀ (by linarith [sq_nonneg v])) hv0 hvR htr

end KineticTheory.Landau.Implosion

end
