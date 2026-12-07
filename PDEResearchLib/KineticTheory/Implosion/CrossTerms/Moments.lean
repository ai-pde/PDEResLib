import PDEResearchLib.KineticTheory.Implosion.MicroLinear.PairingSplit
import PDEResearchLib.KineticTheory.Implosion.MicroLinear.ProjTransport
import PDEResearchLib.KineticTheory.Implosion.Spaces.WeightedElliptic

/-!
# Cross terms: derivatives of the moments `I₁`, `I₂` (BCGJVY (3.14), (7.2), (C.11))

Part of `KineticTheory/Implosion/CrossTerms.lean`. The moments of the transport of `g`,
`μᵢ(g)(X) = ∫ V·∇_X(M₁^{1/2}g)(X, V) pᵢ(V̊) dV` (`muMom`), are `0`, `κ^{1/2}I₁`, `(3κ/√6)I₂ − …`
(3.14). Writing `V·∇_X(M₁^{1/2}g) pᵢ(V̊) = Σⱼ ∂ⱼg · VⱼΦᵢ + g · (V·∇_X M₁^{1/2}) pᵢ(V̊)` and
differentiating under the integral (Leibniz), every term except `Σⱼ ∫ D^α(∂ⱼg) VⱼΦᵢ` pairs some
`D_{a,0}g`, `|a| ≤ |α|`, with a kernel `K` such that
`|K| ≲ ⟨X⟩⁻¹(1 + |V| + C̄_s⟨V̊⟩)⟨V̊⟩^N M₁^{1/2}`, and
`|∫ D_{a,0}g · K| ≲ (∫ Λ (D_{a,0}g)²)^{1/2}` by (6.1b)
(`exists_abs_integral_mul_le_of_abs_le_kerW`).

Main results: `CrossAux.mu_core` (the commutator estimate), `CrossAux.moment_comm` (Lemma 7.2's
(3.14) + (C.11)).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

open PDEResLib (bracket bracket_le_one_add bracket_pos continuous_bracket norm_le_bracket
  one_le_bracket)

namespace KineticTheory.Implosion


namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

/-- The macro forcing by the micro part, `(−I₁, −I₂, I₂)(g)` (3.11), (7.1). -/
def microForcing (s : ℝ) (g : PhaseFn) : MacroField :=
  fun X => (-B.momentI1 s g X, -B.momentI2 s g X, B.momentI2 s g X)

/-- `‖D^{≤m} f(X, ·)‖²_{L²_V}` (2.25). -/
def DleL2Sq (s : ℝ) (m : ℕ) (f : PhaseFn) (X : Vel 3) : ℝ :=
  ∑ p ∈ miPairs m, (l2NormSq (B.Dab Wt s p.1 p.2 f X)).toReal

/-- `‖D^{≤m} f(X, ·)‖²_σ`. -/
def DleSigmaSq (s : ℝ) (m : ℕ) (f : PhaseFn) (X : Vel 3) : ℝ :=
  ∑ p ∈ miPairs m, (B.sigmaNormSq Q s X (B.Dab Wt s p.1 p.2 f X)).toReal

/-- `Σ_{|a|+|b| ≤ m} ∫ Λ (D_{a,b} f)² dV`, the measurable surrogate of `DleSigmaSq` (`∫ Λ h² ≲
‖h‖²_σ`, `lintegral_lam_le_sigma`). -/
def DleLamSq (s : ℝ) (m : ℕ) (f : PhaseFn) (X : Vel 3) : ℝ :=
  ∑ p ∈ miPairs m, (∫⁻ V, ENNReal.ofReal (B.Lam Q s X V * B.Dab Wt s p.1 p.2 f X V ^ 2)).toReal

namespace CrossAux

open SymCalc PhaseCalc

/-! ### Symbols -/

/-- `VⱼΦᵢ` is a symbol of order `C̄_s⟨V̊⟩³M₁^{1/2}`. -/
theorem gsym_VPhi (i : Fin 5) (k : Fin 3) :
    GaussSym B Wt (fun j X V => j.1.Cs j.2 X * jv j X V ^ 3 * √(j.1.M1 j.2 X V))
      (fun j => mulV k (j.1.basis i j.2)) :=
  (((SymCalc.gsym_coordV B Wt k).mul (gsym_basis B Wt i)).congr_order fun _ _ _ _ => by ring).congr
    fun _ _ _ _ => rfl

/-- The kernel `Hᵢ = (V·∇_X M₁^{1/2}) pᵢ(V̊)`. -/
def Hk (B' : Background) (s : ℝ) (i : Fin 5) : PhaseFn := fun X V =>
  (∑ k : Fin 3, V k * pdX k (fun Y W => √(B'.M1 s Y W)) X V) * refPoly i (B'.Vring s X V)

/-- `Hᵢ` is a symbol of order `φ₁⁻¹C̄_s⟨V̊⟩⁵M₁^{1/2}`. -/
theorem gsym_Hk (i : Fin 5) :
    GaussSym B Wt (fun j X V => (Wt.φ X)⁻¹ * j.1.Cs j.2 X * jv j X V ^ 5 * √(j.1.M1 j.2 X V))
      (fun j => Hk j.1 j.2 i) := by
  have hd : ∀ k : Fin 3, GaussSym B Wt (fun j X V => √(j.1.M1 j.2 X V) / gX Wt j X V)
      (fun j => pdX k (fun Y W => √(j.1.M1 j.2 Y W))) := fun k =>
    (gsym_sqrtM1 B Wt).pdX k fun j _ X V => by
      have := phi_pos Wt X; have := jv_pos j X V; simp only [gX]; positivity
  have hs := PhaseSpace.IsSymbol.sum Finset.univ fun k (_ : k ∈ Finset.univ) =>
    (SymCalc.gsym_coordV B Wt k).mul (hd k)
  have h := (hs.mul (gsym_refPoly B Wt i)).congr_order (m' := fun j X V =>
    (Wt.φ X)⁻¹ * j.1.Cs j.2 X * jv j X V ^ 5 * √(j.1.M1 j.2 X V)) fun j _ X V => by
      have := phi_pos Wt X; have := jv_pos j X V
      simp only [gX]
      field_simp
  exact h.congr fun j _ X V => rfl

/-! ### Local polynomial bounds and differentiation under the velocity integral -/

/-- A global bound `|D_{a,0}G| ≤ K⟨V̊⟩ⁿM₁^{1/2}` gives `|∂^a_X G(Y, W)| ≲ ⟨W⟩ⁿ` locally uniformly
in `Y` (as `FMAux.basis_poly_bound`). -/
theorem local_poly (B' : Background) {s : ℝ} (G : PhaseFn) (a : MI) {K : ℝ} {n : ℕ}
    (hD : ∀ Y V, |B'.Dab Wt s a 0 G Y V| ≤ K * bracket (B'.Vring s Y V) ^ n * √(B'.M1 s Y V))
    (X₀ : Vel 3) : ∃ C, ∀ Y ∈ Metric.ball X₀ 1, ∀ W, |pdXV a 0 G Y W| ≤ C * bracket W ^ n := by
  have hφpos : ∀ X, 0 < Wt.φ X := phi_pos Wt
  obtain ⟨cφ, hcφ, hφ⟩ := FMAux.lower_on_ball Wt.contDiff.continuous hφpos X₀
  obtain ⟨cC, hcC, hCs⟩ := FMAux.lower_on_ball (SpAux.contDiff_Cs B' s).continuous
    (fun X => B'.Cs_pos s X) X₀
  obtain ⟨U, hU⟩ := (isCompact_closedBall X₀ 1).exists_bound_of_continuousOn
    (f := B'.Ubar) B'.P.contDiff_vel.continuous.continuousOn
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU X₀ (Metric.mem_closedBall_self zero_le_one))
  set A := 1 + cC⁻¹ + cC⁻¹ * U
  set Mb := √(cC⁻¹ ^ 3 * muConst)
  set K' : ℝ := max K 0
  refine ⟨K' * A ^ n * Mb / cφ ^ a.abs, fun Y hY W => ?_⟩
  have hC := B'.Cs_pos s Y
  have hφY := hφpos Y
  have h1 : |B'.Dab Wt s a 0 G Y W| ≤ K' * bracket (B'.Vring s Y W) ^ n * √(B'.M1 s Y W) :=
    (hD Y W).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left K 0)
      (pow_nonneg (bracket_pos _).le _)) (Real.sqrt_nonneg _))
  have hUY : ‖B'.Ubar Y‖ ≤ U := hU Y (Metric.ball_subset_closedBall hY)
  have hJ1 := one_le_bracket W
  have hnW := norm_le_bracket W
  have hVr : bracket (B'.Vring s Y W) ≤ A * bracket W := by
    have hn : ‖B'.Vring s Y W‖ ≤ cC⁻¹ * (‖W‖ + U) := by
      rw [Vring, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hC]
      have k1 : (B'.Cs s Y)⁻¹ ≤ cC⁻¹ := inv_anti₀ hcC (hCs Y hY)
      have k2 : ‖W - B'.Ubar Y‖ ≤ ‖W‖ + U := (norm_sub_le _ _).trans (by linarith)
      exact mul_le_mul k1 k2 (norm_nonneg _) (inv_nonneg.2 hcC.le)
    have hcinv : 0 ≤ cC⁻¹ := inv_nonneg.2 hcC.le
    calc bracket (B'.Vring s Y W) ≤ 1 + cC⁻¹ * (‖W‖ + U) :=
          (bracket_le_one_add _).trans (by linarith)
      _ ≤ A * bracket W := by
          simp only [A]
          nlinarith [mul_le_mul_of_nonneg_left hnW hcinv,
            mul_le_mul_of_nonneg_left hJ1 (mul_nonneg hcinv hU0)]
  have hM : √(B'.M1 s Y W) ≤ Mb := by
    refine Real.sqrt_le_sqrt ?_
    rw [B'.M1_eq_mu]
    have hcc : (B'.Cs s Y)⁻¹ ≤ cC⁻¹ := inv_anti₀ hcC (hCs Y hY)
    have hmu := FMAux.mu_le (B'.Vring s Y W)
    have hmu0 : 0 ≤ mu (B'.Vring s Y W) := by unfold mu maxwellian; positivity
    exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 hC.le) hcc 3) hmu hmu0 (by positivity)
  have hA0 : 0 ≤ A := by positivity
  have hK0 : 0 ≤ K' := le_max_right _ _
  have hDab : |B'.Dab Wt s a 0 G Y W| = Wt.φ Y ^ a.abs * |pdXV a 0 G Y W| := by
    rw [Dab, abs_mul, abs_mul, abs_of_pos (pow_pos hφY _), FMAux.miabs_zero, pow_zero, abs_one,
      mul_one]
  have hden : cφ ^ a.abs ≤ Wt.φ Y ^ a.abs := by gcongr; exact hφ Y hY
  have hpos : 0 < cφ ^ a.abs := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  calc |pdXV a 0 G Y W| * cφ ^ a.abs ≤ |pdXV a 0 G Y W| * Wt.φ Y ^ a.abs := by gcongr
    _ = |B'.Dab Wt s a 0 G Y W| := by rw [hDab]; ring
    _ ≤ K' * bracket (B'.Vring s Y W) ^ n * √(B'.M1 s Y W) := h1
    _ ≤ K' * (A * bracket W) ^ n * Mb := by
        gcongr
        exact (bracket_pos _).le
    _ = K' * A ^ n * Mb * bracket W ^ n := by rw [mul_pow]; ring

/-- Integrability of `D_{a,0}f · D_{b,0}G` in `V`. -/
theorem integrable_Dab_mul' (B' : Background) (s : ℝ) {η : ℝ} {f G : PhaseFn}
    (hf : IsPhaseRegular η f) (hG : Sm G) (n : ℕ)
    (hGb : ∀ (X₀ : Vel 3) (a : MI), ∃ C, ∀ Y ∈ Metric.ball X₀ 1, ∀ W,
      |pdXV a 0 G Y W| ≤ C * bracket W ^ (2 * a.abs + n)) (X : Vel 3) (a b : MI) :
    Integrable (fun W => B'.Dab Wt s a 0 f X W * B'.Dab Wt s b 0 G X W) := by
  obtain ⟨C, hC⟩ := hGb X b
  have hc : Continuous (fun W => pdXV b 0 G X W) := by
    rw [pdXV_eq hG]
    exact (hG.ddLs _).continuous.comp (continuous_const.prodMk continuous_id)
  have h := (FMAux.integrable_pdXV_mul hf X a 0 hc
    (fun W => hC X (Metric.mem_ball_self one_pos) W)).const_mul
    (Wt.φ X ^ a.abs * B'.Cs s X ^ MI.abs 0 * (Wt.φ X ^ b.abs * B'.Cs s X ^ MI.abs 0))
  refine h.congr (Filter.Eventually.of_forall fun W => ?_)
  simp only [Dab]; ring

/-- **Leibniz under the velocity integral** (`FMAux.coef_split` for a general `G`):
`φ₁^{|l|} ∂^l ∫ f G dV = ∫ D_{l,0}f · G + Σ_{(p₁, p₂), p₂ ≠ ∅} ∫ D_{p₁,0}f · D_{p₂,0}G`. -/
theorem pair_split (B' : Background) (s : ℝ) {η : ℝ} {f G : PhaseFn}
    (hf : IsPhaseRegular η f) (hG : Sm G) (n : ℕ)
    (hGb : ∀ (X₀ : Vel 3) (a : MI), ∃ C, ∀ Y ∈ Metric.ball X₀ 1, ∀ W,
      |pdXV a 0 G Y W| ≤ C * bracket W ^ (2 * a.abs + n)) (l : List (Fin 3)) (X : Vel 3) :
    Wt.φ X ^ l.length * dXL l (FMAux.Iv fun Y W => f Y W * G Y W) X =
      (∫ W, B'.Dab Wt s (cnt l) 0 f X W * G X W) +
      ∫ W, ∑ j : Fin (partsNR l).length, B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 f X W *
        B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 G X W := by
  have hfS : Sm f := hf.1
  have hL := FMAux.LDX_mul' hf hG n hGb
  rw [hL.dXL_Iv, FMAux.Iv, ← integral_const_mul]
  have hD0 : ∀ W, B'.Dab Wt s 0 0 G X W = G X W := fun W => by rw [FMAux.Dab_zero]
  have i1 : Integrable (fun W => B'.Dab Wt s (cnt l) 0 f X W * G X W) := by
    have h := integrable_Dab_mul' Wt B' s hf hG n hGb X (cnt l) 0
    simpa only [hD0] using h
  have i2 : Integrable (fun W => ∑ j : Fin (partsNR l).length,
      B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 f X W *
        B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 G X W) :=
    integrable_finsetSum _ fun j _ => integrable_Dab_mul' Wt B' s hf hG n hGb X _ _
  have hS : Sm (fun Y W => f Y W * G Y W) := hfS.mul hG
  rw [← integral_add i1 i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  show Wt.φ X ^ l.length * ddL (l.map eX) (fun Y W => f Y W * G Y W) X W = _
  have hfW := FMAux.contDiff_sliceX hfS W
  have hGW := FMAux.contDiff_sliceX hG W
  rw [FMAux.ddL_eX_slice hS]
  beta_reduce
  rw [FMAux.dXL_mul hfW hGW, mul_add,
    ← Fin.sum_univ_fun_getElem (partsNR l)
      (fun p => dXL p.1 (fun Y => f Y W) X * dXL p.2 (fun Y => G Y W) X),
    Finset.mul_sum]
  congr 1
  · simp only [Dab, miabs_cnt, FMAux.miabs_zero, pow_zero, mul_one,
      ← FMAux.dXL_slice_eq hfS l X W]
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hc := FMAux.cnt_le_of_parts (List.getElem_mem j.2)
    simp only [Dab, FMAux.miabs_zero, pow_zero, mul_one, ← FMAux.dXL_slice_eq hfS _ X W,
      ← FMAux.dXL_slice_eq hG _ X W]
    rw [← hc, pow_add]
    ring

/-! ### Cauchy–Schwarz against the dissipation weight `Λ` -/

/-- The kernel class: `⟨X⟩⁻¹(1 + |V| + C̄_s⟨V̊⟩)⟨V̊⟩^N M₁^{1/2}`. -/
def kerW (B' : Background) (s : ℝ) (N : ℕ) (X V : Vel 3) : ℝ :=
  (bracket X)⁻¹ * (1 + ‖V‖ + B'.Cs s X * bracket (B'.Vring s X V)) * bracket (B'.Vring s X V) ^ N *
    √(B'.M1 s X V)

/-- `kerW B' s N X V` is nonnegative. -/
theorem kerW_nonneg (B' : Background) (s : ℝ) (N : ℕ) (X V : Vel 3) : 0 ≤ kerW B' s N X V := by
  have := bracket_pos X; have := B'.Cs_pos s X; have := bracket_pos (B'.Vring s X V)
  unfold kerW; positivity

/-- If `N ≤ N'`, then `kerW B' s N X V` is bounded above by `kerW B' s N' X V`. -/
theorem kerW_mono (B' : Background) (s : ℝ) {N N' : ℕ} (h : N ≤ N') (X V : Vel 3) :
    kerW B' s N X V ≤ kerW B' s N' X V := by
  have := bracket_pos X; have := B'.Cs_pos s X; have := bracket_pos (B'.Vring s X V)
  unfold kerW
  gcongr
  exact one_le_bracket _

/-- **Kernel Cauchy–Schwarz** ((6.1b)): if `|K| ≤ A ⟨X⟩⁻¹(1 + |V| + C̄_s⟨V̊⟩)⟨V̊⟩^N M₁^{1/2}`, then
`|∫ F K dV| ≤ C A (∫ Λ F² dV)^{1/2}`, uniformly over siblings, `s ≥ 0` and `X`. -/
theorem exists_abs_integral_mul_le_of_abs_le_kerW (hQ : TransportAdmissible Q B.r) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X (F K : Vel 3 → ℝ), Continuous F → Continuous K →
      ∀ A : ℝ, 0 ≤ A → (∀ V, |K V| ≤ A * kerW B' s N X V) →
      (∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * F V ^ 2)) < ⊤ →
      |∫ V, F V * K V| ≤
        C * A * √(∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * F V ^ 2)).toReal := by
  obtain ⟨CΛ, hCΛ⟩ := B.lam_interp_linear Q hQ
  set Iμ := ∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * N) * mu w)
  have hIμ : Iμ < ⊤ := FMAux.lintegral_bracket_pow_mu_lt_top N
  set C0 := max CΛ 0
  refine ⟨C0 * √Iμ.toReal, by positivity, fun B' hB' s hs X F K hF hK A hA hKb hL => ?_⟩
  set Λ := fun V => B'.Lam Q s X V
  set w := fun V => bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V)
  have hΛ : ∀ V, 0 < Λ V := fun V => B'.Lam_pos_pt Q s X V
  have hw : ∀ V, 0 ≤ w V := fun V => by
    have := bracket_pos (B'.Vring s X V); positivity
  -- pointwise bound
  have hpt : ∀ V, |F V * K V| ≤ A * C0 * (√(Λ V * F V ^ 2) * √(w V ^ 2)) := by
    intro V
    have h1 := hCΛ B' hB' s hs X V
    rw [Real.rpow_neg_one] at h1
    have h2 : CΛ * B'.Lam Q s X V ^ (1 / 2 : ℝ) ≤ C0 * √(Λ V) := by
      rw [← Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    have h3 : |K V| ≤ A * (C0 * √(Λ V) * w V) := by
      refine (hKb V).trans (mul_le_mul_of_nonneg_left ?_ hA)
      unfold kerW
      have := hw V
      calc (bracket X)⁻¹ * (1 + ‖V‖ + B'.Cs s X * bracket (B'.Vring s X V)) *
            bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V)
          = ((bracket X)⁻¹ * (1 + ‖V‖ + B'.Cs s X * bracket (B'.Vring s X V))) * w V := by
            simp only [w]; ring
        _ ≤ C0 * √(Λ V) * w V := mul_le_mul_of_nonneg_right (h1.trans h2) (hw V)
    rw [Real.sqrt_mul (hΛ V).le, Real.sqrt_sq_eq_abs, Real.sqrt_sq (hw V), abs_mul]
    calc |F V| * |K V| ≤ |F V| * (A * (C0 * √(Λ V) * w V)) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = _ := by ring
  have hcont1 : Continuous fun V => Λ V * F V ^ 2 :=
    ((B'.continuous_Lam_ml Q s).comp (continuous_const.prodMk continuous_id)).mul (hF.pow 2)
  have hcont2 : Continuous fun V => w V ^ 2 := by
    have : Continuous fun V => B'.Vring s X V := FMAux.continuous_Vring_slice B' s X
    have hM : Continuous fun V => √(B'.M1 s X V) := by
      unfold M1 maxwellian; fun_prop
    exact ((continuous_bracket.comp this).pow N |>.mul hM).pow 2
  have key : ENNReal.ofReal |∫ V, F V * K V| ≤ ENNReal.ofReal (A * C0) *
      ((∫⁻ V, ENNReal.ofReal (Λ V * F V ^ 2)) ^ (1 / 2 : ℝ) *
        (∫⁻ V, ENNReal.ofReal (w V ^ 2)) ^ (1 / 2 : ℝ)) := by
    calc ENNReal.ofReal |∫ V, F V * K V| = ‖∫ V, F V * K V‖ₑ :=
          (Real.enorm_eq_ofReal_abs _).symm
      _ ≤ ∫⁻ V, ‖F V * K V‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ V, ENNReal.ofReal (A * C0) * (ENNReal.ofReal (Λ V * F V ^ 2) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (w V ^ 2) ^ (1 / 2 : ℝ)) := by
          refine lintegral_mono fun V => ?_
          rw [Real.enorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (by have := hΛ V; positivity) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (by have := hΛ V; positivity) _),
            ← ENNReal.ofReal_mul (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
          exact ENNReal.ofReal_le_ofReal (hpt V)
      _ = ENNReal.ofReal (A * C0) * ∫⁻ V, ENNReal.ofReal (Λ V * F V ^ 2) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (w V ^ 2) ^ (1 / 2 : ℝ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          gcongr
          exact ENNReal.lintegral_mul_norm_pow_le
            (ENNReal.measurable_ofReal.comp hcont1.measurable).aemeasurable
            (ENNReal.measurable_ofReal.comp hcont2.measurable).aemeasurable
            (by norm_num) (by norm_num) (by norm_num)
  have hW : ∫⁻ V, ENNReal.ofReal (w V ^ 2) = Iμ := FMAux.lintegral_Vring_sqrtM1 B' s X N
  rw [hW] at key
  set L := ∫⁻ V, ENNReal.ofReal (Λ V * F V ^ 2)
  have hL' : L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hL.ne).symm
  have hI' : Iμ = ENNReal.ofReal Iμ.toReal := (ENNReal.ofReal_toReal hIμ.ne).symm
  rw [hL', hI', ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  refine key.trans (le_of_eq ?_)
  ring

/-! ### Bounds on the kernels `VⱼΦᵢ`, `Hᵢ` -/

/-- Derivatives of a velocity coordinate times a basis mode satisfy a Gaussian bound with
polynomial exponent `2 * b.abs + 3`, uniformly over sibling backgrounds and nonnegative times. -/
theorem Dab_VPhi_le (i : Fin 5) (k : Fin 3) (b : MI) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' →
    ∀ s, 0 ≤ s → ∀ X V, |B'.Dab Wt s b 0 (mulV k (B'.basis i s)) X V| ≤
      K * (B'.Cs s X * bracket (B'.Vring s X V) ^ (2 * b.abs + 3) * √(B'.M1 s X V)) := by
  obtain ⟨C, hC, h⟩ := GaussSym.Dab_le (gsym_VPhi B Wt i k) b 0
  refine ⟨C, hC, fun B' hB' s hs X V => (h B' hB' s hs X V).trans (le_of_eq ?_)⟩
  simp only [FMAux.miabs_zero, zero_add, jv, vr]; ring

/-- Derivatives of `Hk` satisfy a Gaussian bound with polynomial exponent `2 * b.abs + 5` and the
inverse spatial weight, uniformly over sibling backgrounds and nonnegative times. -/
theorem Dab_Hk_le (i : Fin 5) (b : MI) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' →
    ∀ s, 0 ≤ s → ∀ X V, |B'.Dab Wt s b 0 (Hk B' s i) X V| ≤
      K * ((Wt.φ X)⁻¹ * B'.Cs s X * bracket (B'.Vring s X V) ^ (2 * b.abs + 5) *
        √(B'.M1 s X V)) := by
  obtain ⟨C, hC, h⟩ := GaussSym.Dab_le (gsym_Hk B Wt i) b 0
  refine ⟨C, hC, fun B' hB' s hs X V => (h B' hB' s hs X V).trans (le_of_eq ?_)⟩
  simp only [FMAux.miabs_zero, zero_add, jv, vr]; ring

include Wt in
/-- If `0 ≤ s` and `B.Sibling B'`, then `mulV k (B'.basis i s)` is jointly smooth. -/
theorem sm_VPhi {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) (i : Fin 5)
    (k : Fin 3) : Sm (mulV k (B'.basis i s)) :=
  (gsym_VPhi B Wt i k).smooth (B', s) ⟨hB', hs⟩

include Wt in
/-- If `0 ≤ s` and `B.Sibling B'`, then `Hk B' s i` is jointly smooth. -/
theorem sm_Hk {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) (i : Fin 5) :
    Sm (Hk B' s i) :=
  (gsym_Hk B Wt i).smooth (B', s) ⟨hB', hs⟩

/-- `φ₁⁻¹C̄_s⟨V̊⟩ⁿM₁^{1/2}` is in the kernel class. -/
theorem phi_inv_le_kerW {cφ : ℝ} (hcφ : 0 < cφ) (hφ : ∀ X, cφ * bracket X ≤ Wt.φ X)
    (B' : Background) (s : ℝ) (n : ℕ) (X V : Vel 3) :
    (Wt.φ X)⁻¹ * B'.Cs s X * bracket (B'.Vring s X V) ^ n * √(B'.M1 s X V) ≤
      cφ⁻¹ * kerW B' s n X V := by
  have hJ := bracket_pos X
  have hC := B'.Cs_pos s X
  have hj := one_le_bracket (B'.Vring s X V)
  have hφ' : (Wt.φ X)⁻¹ ≤ cφ⁻¹ * (bracket X)⁻¹ := by
    rw [← mul_inv]; exact inv_anti₀ (by positivity) (hφ X)
  have hc1 : B'.Cs s X ≤ 1 + ‖V‖ + B'.Cs s X * bracket (B'.Vring s X V) := by
    nlinarith [norm_nonneg V]
  unfold kerW
  calc (Wt.φ X)⁻¹ * B'.Cs s X * bracket (B'.Vring s X V) ^ n * √(B'.M1 s X V)
      ≤ (cφ⁻¹ * (bracket X)⁻¹) * (1 + ‖V‖ + B'.Cs s X * bracket (B'.Vring s X V)) *
          bracket (B'.Vring s X V) ^ n * √(B'.M1 s X V) := by gcongr
    _ = _ := by ring

include Wt in
/-- If `0 ≤ s` and `B.Sibling B'`, then for every `(X₀ : Vel 3) (a : MI)`, there exists `C` such
that for every `Y ∈ Metric.ball X₀ 1`, for every `W`, the absolute value of `pdXV a 0 (mulV k
(B'.basis i s)) Y W` is bounded above by `C * bracket W ^ (2 * a.abs + 5)`. -/
theorem hGb_VPhi {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) (i : Fin 5)
    (k : Fin 3) : ∀ (X₀ : Vel 3) (a : MI), ∃ C, ∀ Y ∈ Metric.ball X₀ 1, ∀ W,
      |pdXV a 0 (mulV k (B'.basis i s)) Y W| ≤ C * bracket W ^ (2 * a.abs + 5) := by
  intro X₀ a
  obtain ⟨K, hK, h⟩ := Dab_VPhi_le B Wt i k a
  obtain ⟨c, Kc, hc, hKc, hb⟩ := SpAux.Cs_bounds B
  refine local_poly Wt B' _ a (K := K * Kc) (fun Y V => (h B' hB' s hs Y V).trans ?_) X₀
  have hj := one_le_bracket (B'.Vring s Y V)
  have hCs := (hb B' hB' s Y).2 hs
  have := B'.Cs_pos s Y
  calc K * (B'.Cs s Y * bracket (B'.Vring s Y V) ^ (2 * a.abs + 3) * √(B'.M1 s Y V))
      ≤ K * (Kc * bracket (B'.Vring s Y V) ^ (2 * a.abs + 5) * √(B'.M1 s Y V)) := by
        gcongr
        omega
    _ = _ := by ring

include Wt in
/-- If `0 ≤ s` and `B.Sibling B'`, then for every `(X₀ : Vel 3) (a : MI)`, there exists `C` such
that for every `Y ∈ Metric.ball X₀ 1`, for every `W`, the absolute value of `pdXV a 0 (Hk B' s i)
Y W` is bounded above by `C * bracket W ^ (2 * a.abs + 5)`. -/
theorem hGb_Hk {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) (i : Fin 5) :
    ∀ (X₀ : Vel 3) (a : MI), ∃ C, ∀ Y ∈ Metric.ball X₀ 1, ∀ W,
      |pdXV a 0 (Hk B' s i) Y W| ≤ C * bracket W ^ (2 * a.abs + 5) := by
  intro X₀ a
  obtain ⟨K, hK, h⟩ := Dab_Hk_le B Wt i a
  obtain ⟨c, Kc, hc, hKc, hb⟩ := SpAux.Cs_bounds B
  obtain ⟨cφ, Cφ, C1, hcφ, -, hφ⟩ := SpAux.phi_bounds Wt
  refine local_poly Wt B' _ a (K := K * cφ⁻¹ * Kc) (fun Y V => (h B' hB' s hs Y V).trans ?_) X₀
  have hCs := (hb B' hB' s Y).2 hs
  have := B'.Cs_pos s Y
  have hJ := one_le_bracket Y
  have hφ' : (Wt.φ Y)⁻¹ ≤ cφ⁻¹ := by
    refine inv_anti₀ hcφ ((le_mul_of_one_le_right hcφ.le hJ).trans (hφ Y).1)
  have hφ0 : 0 ≤ (Wt.φ Y)⁻¹ := inv_nonneg.2 (phi_pos Wt Y).le
  have := bracket_pos (B'.Vring s Y V)
  calc K * ((Wt.φ Y)⁻¹ * B'.Cs s Y * bracket (B'.Vring s Y V) ^ (2 * a.abs + 5) * √(B'.M1 s Y V))
      ≤ K * (cφ⁻¹ * Kc * bracket (B'.Vring s Y V) ^ (2 * a.abs + 5) * √(B'.M1 s Y V)) := by
        gcongr
    _ = _ := by ring

/-! ### The moments `μᵢ` -/

/-- `μᵢ(g)(X) = ∫ V·∇_X(M₁^{1/2}g) pᵢ(V̊) dV`. -/
def muMom (B' : Background) (s : ℝ) (g : PhaseFn) (i : Fin 5) (X : Vel 3) : ℝ :=
  ∫ V, freeTransport (fun Y W => √(B'.M1 s Y W) * g Y W) X V * refPoly i (B'.Vring s X V)

/-- `V·∇_X(M₁^{1/2}g) pᵢ(V̊) = Σⱼ ∂ⱼg · VⱼΦᵢ + g Hᵢ`. -/
theorem ft_decomp (B' : Background) (s : ℝ) {g : PhaseFn} (hg : Sm g) (i : Fin 5) (X V : Vel 3) :
    freeTransport (fun Y W => √(B'.M1 s Y W) * g Y W) X V * refPoly i (B'.Vring s X V) =
      ∑ k, pdX k g X V * mulV k (B'.basis i s) X V + g X V * Hk B' s i X V := by
  have hM := FMAux.sm_sqrtM1 B' s
  have hd : ∀ k : Fin 3, pdX k (fun Y W => √(B'.M1 s Y W) * g Y W) X V =
      √(B'.M1 s X V) * pdX k g X V + g X V * pdX k (fun Y W => √(B'.M1 s Y W)) X V := by
    intro k
    have h1 := ((FMAux.contDiff_sliceX hM V).differentiable (by simp)) X
    have h2 := ((FMAux.contDiff_sliceX hg V).differentiable (by simp)) X
    simp only [pdX]
    rw [fderiv_fun_mul h1 h2]
    simp only [add_apply, smul_apply, smul_eq_mul]
  rw [freeTransport_eq_sum]
  simp only [hd, Hk, mulV, basis]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### Elementary calculus facts -/

/-- If `g` is jointly smooth, then `pdXV (Pi.single k 1) 0 g` equals the spatial partial
derivative of `g` in direction `k`. -/
theorem pdXV_single_X {g : PhaseFn} (hg : Sm g) (k : Fin 3) :
    pdXV (Pi.single k 1) 0 g = pdX k g := by
  have h := pdXV_pdX hg 0 0 k
  rw [zero_add, pdXV_zero_ml] at h
  exact h.symm

/-- `D_{a,0}(∂ₖg) = φ₁⁻¹ D_{a+eₖ,0} g`. -/
theorem Dab_pdX (B' : Background) (s : ℝ) {g : PhaseFn} (hg : Sm g) (a : MI) (k : Fin 3)
    (X V : Vel 3) :
    B'.Dab Wt s a 0 (pdX k g) X V = (Wt.φ X)⁻¹ * B'.Dab Wt s (a + Pi.single k 1) 0 g X V := by
  have hφ := (phi_pos Wt X).ne'
  simp only [Dab, pdXV_pdX hg, abs_add_single, pow_succ]
  field_simp

include Wt in
/-- `μᵢ = Σⱼ ∫ ∂ⱼg · VⱼΦᵢ + ∫ g Hᵢ`. -/
theorem muMom_split {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {η : ℝ}
    {g : PhaseFn} (hg : IsPhaseRegular η g) (i : Fin 5) :
    muMom B' s g i = fun X =>
      ∑ k, FMAux.Iv (fun Y W => pdX k g Y W * mulV k (B'.basis i s) Y W) X +
        FMAux.Iv (fun Y W => g Y W * Hk B' s i Y W) X := by
  funext X
  have hk : ∀ k, Integrable (fun W => pdX k g X W * mulV k (B'.basis i s) X W) := fun k =>
    (FMAux.LDX_mul' (PairSplit.isPhaseRegular_pdX hg k) (sm_VPhi B Wt hB' hs i k) 5
      (hGb_VPhi B Wt hB' hs i k)).integrable X
  have hH : Integrable (fun W => g X W * Hk B' s i X W) :=
    (FMAux.LDX_mul' hg (sm_Hk B Wt hB' hs i) 5 (hGb_Hk B Wt hB' hs i)).integrable X
  unfold muMom FMAux.Iv
  simp_rw [ft_decomp B' s hg.1 i X]
  rw [integral_add (integrable_finsetSum _ fun k _ => hk k) hH,
    integral_finsetSum _ fun k _ => hk k]

/-! ### `∫ Λ h²` against the dissipation norm -/

/-- If `g` belongs to the phase regularity class of spatial weight exponent `η`, then `∫⁻ V,
ENNReal.ofReal (B'.Lam Q s X V * B'.Dab Wt s a b g X V ^ 2)` is finite. -/
theorem lam_lt_top (B' : Background) (s : ℝ) {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g)
    (a b : MI) (X : Vel 3) :
    ∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * B'.Dab Wt s a b g X V ^ 2) < ⊤ := by
  obtain ⟨C, -, hC⟩ := lintegral_lam_le_sigma Q
  have hS := FMAux.isSchwartzFn_Dab_reg B' Wt s hg a b X
  refine (hC B' s X _ hS).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Q.dissNormSq_lt_top hS)

/-- `‖D^{≤m}g‖²_Λ ≲ ‖D^{≤m}g‖²_σ` pointwise in `X`. -/
theorem DleLamSq_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (B' : Background) (s : ℝ) (m : ℕ) {η : ℝ}
    {g : PhaseFn}, IsPhaseRegular η g → ∀ X, B'.DleLamSq Q Wt s m g X ≤
      C * B'.DleSigmaSq Q Wt s m g X := by
  obtain ⟨C, hC, hlam⟩ := lintegral_lam_le_sigma Q
  refine ⟨C, hC.le, fun B' s m η g hg X => ?_⟩
  unfold DleLamSq DleSigmaSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have hS := FMAux.isSchwartzFn_Dab_reg B' Wt s hg p.1 p.2 X
  have hσ : B'.sigmaNormSq Q s X (B'.Dab Wt s p.1 p.2 g X) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Q.dissNormSq_lt_top hS)
  have h := hlam B' s X _ hS
  rw [← ENNReal.toReal_ofReal hC.le, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hσ).ne h

/-- If `p.1.abs + p.2.abs ≤ m`, then `(∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * B'.Dab Wt s p.1 p.2
g X V ^ 2)).toReal` is bounded above by `B'.DleLamSq Q Wt s m g X`. -/
theorem lam_le_DleLamSq (B' : Background) (s : ℝ) {m : ℕ} (g : PhaseFn) {p : MI × MI}
    (hp : p.1.abs + p.2.abs ≤ m) (X : Vel 3) :
    (∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * B'.Dab Wt s p.1 p.2 g X V ^ 2)).toReal ≤
      B'.DleLamSq Q Wt s m g X :=
  Finset.single_le_sum (f := fun p : MI × MI =>
    (∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * B'.Dab Wt s p.1 p.2 g X V ^ 2)).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (mem_miPairs.2 hp)

/-- `B'.DleLamSq Q Wt s m g X` is nonnegative. -/
theorem DleLamSq_nonneg (B' : Background) (s : ℝ) (m : ℕ) (g : PhaseFn) (X : Vel 3) :
    0 ≤ B'.DleLamSq Q Wt s m g X :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- If `m ≤ m'`, then `B'.DleLamSq Q Wt s m g X` is bounded above by `B'.DleLamSq Q Wt s m' g X`.
-/
theorem DleLamSq_mono (B' : Background) (s : ℝ) {m m' : ℕ} (h : m ≤ m') (g : PhaseFn)
    (X : Vel 3) : B'.DleLamSq Q Wt s m g X ≤ B'.DleLamSq Q Wt s m' g X :=
  Finset.sum_le_sum_of_subset_of_nonneg (FMAux.miPairs_mono h)
    fun _ _ _ => ENNReal.toReal_nonneg

/-- **A finite sum of kernel pairings**: `|∫ Σⱼ Fⱼ Kⱼ| ≤ C n A √D` when `|Kⱼ| ≤ A kerW` and
`∫ Λ Fⱼ² ≤ D`. -/
theorem sum_kernel_le (hQ : TransportAdmissible Q B.r) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X (n : ℕ) (F K : Fin n → Vel 3 → ℝ),
      (∀ j, Continuous (F j)) → (∀ j, Continuous (K j)) →
      (∀ j, Integrable fun V => F j V * K j V) → ∀ A : ℝ, 0 ≤ A →
      (∀ j V, |K j V| ≤ A * kerW B' s N X V) → ∀ D : ℝ,
      (∀ j, ∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * F j V ^ 2) < ⊤) →
      (∀ j, (∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * F j V ^ 2)).toReal ≤ D) →
      |∫ V, ∑ j, F j V * K j V| ≤ C * n * A * √D := by
  obtain ⟨C, hC, hcs⟩ := exists_abs_integral_mul_le_of_abs_le_kerW B Q hQ N
  refine ⟨C, hC, fun B' hB' s hs X n F K hF hK hFK A hA hKb D hfin hD => ?_⟩
  rw [integral_finsetSum _ fun j _ => hFK j]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |∫ V, F j V * K j V| ≤ ∑ _j : Fin n, C * A * √D := by
        refine Finset.sum_le_sum fun j _ => (hcs B' hB' s hs X (F j) (K j) (hF j) (hK j) A hA
          (hKb j) (hfin j)).trans ?_
        gcongr
        exact hD j
    _ = _ := by simp; ring

/-! ### The lower-order terms of the Leibniz expansion of `μᵢ` -/

/-- `(cnt (partsNR l)[j.1].1).abs + 1` is bounded above by `l.length` and `(cnt (partsNR
l)[j.1].2).abs` is bounded above by `l.length`. -/
theorem parts_len (l : List (Fin 3)) (j : Fin (partsNR l).length) :
    (cnt (partsNR l)[j.1].1).abs + 1 ≤ l.length ∧ (cnt (partsNR l)[j.1].2).abs ≤ l.length := by
  obtain ⟨-, h2, h3⟩ := partsNR_spec l _ (List.getElem_mem j.2)
  have e := congrArg MI.abs h2
  rw [miabs_add, miabs_cnt, miabs_cnt, miabs_cnt] at e
  rw [miabs_cnt, miabs_cnt]
  omega

/-- `((partsNR l).length : ℝ)` is bounded above by `2 ^ l.length`. -/
theorem parts_card (l : List (Fin 3)) : ((partsNR l).length : ℝ) ≤ 2 ^ l.length := by
  have := length_partsNR l
  have h : (partsNR l).length ≤ 2 ^ l.length := by omega
  exact_mod_cast h

/-- The terms of the Leibniz expansion of `∫ ∂ₖg · VₖΦᵢ` with at least one derivative on `VₖΦᵢ`. -/
theorem partsG_le (hQ : TransportAdmissible Q B.r) (l : List (Fin 3)) (i : Fin 5) (k : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (η : ℝ) (g : PhaseFn),
      IsPhaseRegular η g → ∀ X,
      |∫ W, ∑ j : Fin (partsNR l).length, B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 (pdX k g) X W *
        B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 (mulV k (B'.basis i s)) X W| ≤
        C * √(B'.DleLamSq Q Wt s l.length g X) := by
  obtain ⟨Ccs, hCcs, hsum⟩ := sum_kernel_le B Q hQ (2 * l.length + 5)
  choose K hK0 hK using fun b : MI => Dab_VPhi_le B Wt i k b
  set KG := ∑ p ∈ miPairs l.length, K p.1
  have hKG0 : 0 ≤ KG := Finset.sum_nonneg fun p _ => hK0 p.1
  obtain ⟨cφ, Cφ, C1, hcφ, -, hφ⟩ := SpAux.phi_bounds Wt
  refine ⟨Ccs * 2 ^ l.length * (KG * cφ⁻¹), by positivity, fun B' hB' s hs η g hg X => ?_⟩
  set F : Fin (partsNR l).length → Vel 3 → ℝ := fun j V =>
    B'.Dab Wt s (cnt (partsNR l)[j.1].1 + Pi.single k 1) 0 g X V
  set Kf : Fin (partsNR l).length → Vel 3 → ℝ := fun j V =>
    (Wt.φ X)⁻¹ * B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 (mulV k (B'.basis i s)) X V
  have hGS := sm_VPhi B Wt hB' hs i k
  have e : ∀ W, ∑ j : Fin (partsNR l).length, B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 (pdX k g) X W *
      B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 (mulV k (B'.basis i s)) X W = ∑ j, F j W * Kf j W := by
    intro W
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F, Kf, Dab_pdX Wt B' s hg.1]
    ring
  simp_rw [e]
  have hD0 := DleLamSq_nonneg Q Wt B' s l.length g X
  have hint : ∀ j, Integrable fun V => F j V * Kf j V := by
    intro j
    have h := integrable_Dab_mul' Wt B' s (PairSplit.isPhaseRegular_pdX hg k) hGS 5 (hGb_VPhi B Wt
        hB' hs i k) X
      (cnt (partsNR l)[j.1].1) (cnt (partsNR l)[j.1].2)
    refine h.congr (Filter.Eventually.of_forall fun W => ?_)
    simp only [F, Kf, Dab_pdX Wt B' s hg.1]
    ring
  have hker : ∀ j V, |Kf j V| ≤ KG * cφ⁻¹ * kerW B' s (2 * l.length + 5) X V := by
    intro j V
    have hb := (parts_len l j).2
    have hφ0 : 0 ≤ (Wt.φ X)⁻¹ := inv_nonneg.2 (phi_pos Wt X).le
    have hKb : K (cnt (partsNR l)[j.1].2) ≤ KG := Finset.single_le_sum
      (f := fun p : MI × MI => K p.1) (fun p _ => hK0 p.1) (a := (cnt (partsNR l)[j.1].2, 0))
      (mem_miPairs.2 (by simpa [FMAux.miabs_zero] using hb))
    have h1 := hK (cnt (partsNR l)[j.1].2) B' hB' s hs X V
    have h2 := phi_inv_le_kerW Wt hcφ (fun X => (hφ X).1) B' s
      (2 * (cnt (partsNR l)[j.1].2).abs + 3) X V
    have h3 := kerW_mono B' s (N := 2 * (cnt (partsNR l)[j.1].2).abs + 3) (N' := 2 * l.length + 5)
      (by omega) X V
    have h4 := kerW_nonneg B' s (2 * (cnt (partsNR l)[j.1].2).abs + 3) X V
    simp only [Kf]
    rw [abs_mul, abs_of_nonneg hφ0]
    calc (Wt.φ X)⁻¹ * |B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 (mulV k (B'.basis i s)) X V|
        ≤ (Wt.φ X)⁻¹ * (K (cnt (partsNR l)[j.1].2) * (B'.Cs s X *
            bracket (B'.Vring s X V) ^ (2 * (cnt (partsNR l)[j.1].2).abs + 3) *
              √(B'.M1 s X V))) := mul_le_mul_of_nonneg_left h1 hφ0
      _ = K (cnt (partsNR l)[j.1].2) * ((Wt.φ X)⁻¹ * B'.Cs s X *
            bracket (B'.Vring s X V) ^ (2 * (cnt (partsNR l)[j.1].2).abs + 3) *
              √(B'.M1 s X V)) := by ring
      _ ≤ KG * (cφ⁻¹ * kerW B' s (2 * l.length + 5) X V) := by
          refine mul_le_mul hKb (h2.trans (mul_le_mul_of_nonneg_left h3
            (inv_nonneg.2 hcφ.le))) ?_ hKG0
          have := phi_pos Wt X; have := B'.Cs_pos s X
          have := bracket_pos (B'.Vring s X V)
          positivity
      _ = _ := by ring
  have hlam : ∀ j, (∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * F j V ^ 2)).toReal ≤
      B'.DleLamSq Q Wt s l.length g X := by
    intro j
    have h := (parts_len l j).1
    refine lam_le_DleLamSq Q Wt B' s g (p := (cnt (partsNR l)[j.1].1 + Pi.single k 1, 0)) ?_ X
    show (cnt (partsNR l)[j.1].1 + Pi.single k 1).abs + MI.abs 0 ≤ l.length
    rw [abs_add_single, FMAux.miabs_zero]
    omega
  have hmain := hsum B' hB' s hs X (partsNR l).length F Kf
    (fun j => FMAux.cont_Dab_slice B' Wt s _ 0 hg.1 X)
    (fun j => continuous_const.mul (FMAux.cont_Dab_slice B' Wt s _ 0 hGS X)) hint
    (KG * cφ⁻¹) (by positivity) hker _ (fun j => lam_lt_top Q Wt B' s hg _ 0 X) hlam
  refine hmain.trans ?_
  have hn := parts_card l
  gcongr

/-- The terms of the Leibniz expansion of `∫ g Hᵢ` with at least one derivative on `Hᵢ`. -/
theorem partsH_le (hQ : TransportAdmissible Q B.r) (l : List (Fin 3)) (i : Fin 5) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (η : ℝ) (g : PhaseFn),
      IsPhaseRegular η g → ∀ X,
      |∫ W, ∑ j : Fin (partsNR l).length, B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 g X W *
        B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 (Hk B' s i) X W| ≤
        C * √(B'.DleLamSq Q Wt s l.length g X) := by
  obtain ⟨Ccs, hCcs, hsum⟩ := sum_kernel_le B Q hQ (2 * l.length + 5)
  choose K hK0 hK using fun b : MI => Dab_Hk_le B Wt i b
  set KG := ∑ p ∈ miPairs l.length, K p.1
  have hKG0 : 0 ≤ KG := Finset.sum_nonneg fun p _ => hK0 p.1
  obtain ⟨cφ, Cφ, C1, hcφ, -, hφ⟩ := SpAux.phi_bounds Wt
  refine ⟨Ccs * 2 ^ l.length * (KG * cφ⁻¹), by positivity, fun B' hB' s hs η g hg X => ?_⟩
  set F : Fin (partsNR l).length → Vel 3 → ℝ := fun j V =>
    B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 g X V
  set Kf : Fin (partsNR l).length → Vel 3 → ℝ := fun j V =>
    B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 (Hk B' s i) X V
  have hGS := sm_Hk B Wt hB' hs i
  have hint : ∀ j, Integrable fun V => F j V * Kf j V := fun j =>
    integrable_Dab_mul' Wt B' s hg hGS 5 (hGb_Hk B Wt hB' hs i) X _ _
  have hker : ∀ j V, |Kf j V| ≤ KG * cφ⁻¹ * kerW B' s (2 * l.length + 5) X V := by
    intro j V
    have hb := (parts_len l j).2
    have hKb : K (cnt (partsNR l)[j.1].2) ≤ KG := Finset.single_le_sum
      (f := fun p : MI × MI => K p.1) (fun p _ => hK0 p.1) (a := (cnt (partsNR l)[j.1].2, 0))
      (mem_miPairs.2 (by simpa [FMAux.miabs_zero] using hb))
    have h1 := hK (cnt (partsNR l)[j.1].2) B' hB' s hs X V
    have h2 := phi_inv_le_kerW Wt hcφ (fun X => (hφ X).1) B' s
      (2 * (cnt (partsNR l)[j.1].2).abs + 5) X V
    have h3 := kerW_mono B' s (N := 2 * (cnt (partsNR l)[j.1].2).abs + 5)
      (N' := 2 * l.length + 5) (by omega) X V
    calc |Kf j V| ≤ K (cnt (partsNR l)[j.1].2) * ((Wt.φ X)⁻¹ * B'.Cs s X *
            bracket (B'.Vring s X V) ^ (2 * (cnt (partsNR l)[j.1].2).abs + 5) *
              √(B'.M1 s X V)) := h1
      _ ≤ KG * (cφ⁻¹ * kerW B' s (2 * l.length + 5) X V) := by
          refine mul_le_mul hKb (h2.trans (mul_le_mul_of_nonneg_left h3
            (inv_nonneg.2 hcφ.le))) ?_ hKG0
          have := phi_pos Wt X; have := B'.Cs_pos s X
          have := bracket_pos (B'.Vring s X V)
          positivity
      _ = _ := by ring
  have hlam : ∀ j, (∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * F j V ^ 2)).toReal ≤
      B'.DleLamSq Q Wt s l.length g X := by
    intro j
    have h := (parts_len l j).1
    refine lam_le_DleLamSq Q Wt B' s g (p := (cnt (partsNR l)[j.1].1, 0)) ?_ X
    show (cnt (partsNR l)[j.1].1).abs + MI.abs 0 ≤ l.length
    rw [FMAux.miabs_zero]
    omega
  have hmain := hsum B' hB' s hs X (partsNR l).length F Kf
    (fun j => FMAux.cont_Dab_slice B' Wt s _ 0 hg.1 X)
    (fun j => FMAux.cont_Dab_slice B' Wt s _ 0 hGS X) hint
    (KG * cφ⁻¹) (by positivity) hker _ (fun j => lam_lt_top Q Wt B' s hg _ 0 X) hlam
  refine hmain.trans ?_
  have hn := parts_card l
  have hD0 := DleLamSq_nonneg Q Wt B' s l.length g X
  gcongr

/-- `|∫ D_{a,0}g · Hᵢ| ≲ (∫ Λ (D_{a,0}g)²)^{1/2}`. -/
theorem termH_le (hQ : TransportAdmissible Q B.r) (i : Fin 5) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (η : ℝ) (g : PhaseFn),
      IsPhaseRegular η g → ∀ X (a : MI) (m : ℕ), a.abs ≤ m →
      |∫ W, B'.Dab Wt s a 0 g X W * Hk B' s i X W| ≤ C * √(B'.DleLamSq Q Wt s m g X) := by
  obtain ⟨Ccs, hCcs, hcs⟩ := exists_abs_integral_mul_le_of_abs_le_kerW B Q hQ 5
  obtain ⟨K, hK0, hK⟩ := Dab_Hk_le B Wt i 0
  obtain ⟨cφ, Cφ, C1, hcφ, -, hφ⟩ := SpAux.phi_bounds Wt
  refine ⟨Ccs * (K * cφ⁻¹), by positivity, fun B' hB' s hs η g hg X a m ham => ?_⟩
  have hGS := sm_Hk B Wt hB' hs i
  have hker : ∀ V, |Hk B' s i X V| ≤ K * cφ⁻¹ * kerW B' s 5 X V := by
    intro V
    have h1 := hK B' hB' s hs X V
    rw [FMAux.Dab_zero, FMAux.miabs_zero] at h1
    have h2 := phi_inv_le_kerW Wt hcφ (fun X => (hφ X).1) B' s 5 X V
    calc |Hk B' s i X V| ≤ K * ((Wt.φ X)⁻¹ * B'.Cs s X * bracket (B'.Vring s X V) ^ (2 * 0 + 5) *
          √(B'.M1 s X V)) := h1
      _ ≤ K * (cφ⁻¹ * kerW B' s 5 X V) := mul_le_mul_of_nonneg_left h2 hK0
      _ = _ := by ring
  have h := hcs B' hB' s hs X _ _ (FMAux.cont_Dab_slice B' Wt s a 0 hg.1 X)
    ((FMAux.contDiff_slice hGS X).continuous) (K * cφ⁻¹) (by positivity) hker
    (lam_lt_top Q Wt B' s hg a 0 X)
  refine h.trans ?_
  have hl := lam_le_DleLamSq Q Wt B' s g (p := (a, 0)) (m := m)
    (by show a.abs + MI.abs 0 ≤ m; rw [FMAux.miabs_zero]; omega) X
  have : 0 ≤ Ccs * (K * cφ⁻¹) := by positivity
  calc Ccs * (K * cφ⁻¹) * √(∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V *
        B'.Dab Wt s a 0 g X V ^ 2)).toReal ≤ Ccs * (K * cφ⁻¹) *
        √(B'.DleLamSq Q Wt s m g X) := by gcongr
    _ = _ := rfl

/-! ### The commutator estimate for the moments -/

/-- **(7.2b)/(C.11) for `μᵢ`**: `φ₁^{|l|} ∂^l μᵢ(g) = Σⱼ ∫ D_{l,0}(∂ⱼg) · VⱼΦᵢ dV + E`,
`|E| ≲ (Σ_{|a| ≤ |l|} ∫ Λ (D_a g)²)^{1/2}`. -/
theorem mu_core (hQ : TransportAdmissible Q B.r) (l : List (Fin 3)) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (η : ℝ) (g : PhaseFn), IsPhaseRegular η g →
      ∀ (i : Fin 5) X,
      |Wt.φ X ^ l.length * dXL l (muMom B' s g i) X -
          ∑ k : Fin 3, ∫ W, B'.Dab Wt s (cnt l) 0 (pdX k g) X W * mulV k (B'.basis i s) X W| ≤
        C * √(B'.DleLamSq Q Wt s l.length g X) := by
  choose CG hCG0 hCG using fun (i : Fin 5) (k : Fin 3) => partsG_le B Q Wt hQ l i k
  choose CH hCH0 hCH using fun i : Fin 5 => partsH_le B Q Wt hQ l i
  choose CT hCT0 hCT using fun i : Fin 5 => termH_le B Q Wt hQ i
  set C := ∑ i, ((∑ k, CG i k) + CH i + CT i)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hCG0 i k
    linarith [hCH0 i, hCT0 i]
  refine ⟨C, hC0, fun B' hB' s hs η g hg i X => ?_⟩
  have hLk : ∀ k, FMAux.LDX (fun Y W => pdX k g Y W * mulV k (B'.basis i s) Y W) := fun k =>
    FMAux.LDX_mul' (PairSplit.isPhaseRegular_pdX hg k) (sm_VPhi B Wt hB' hs i k) 5 (hGb_VPhi B Wt
        hB' hs i k)
  have hLH : FMAux.LDX (fun Y W => g Y W * Hk B' s i Y W) :=
    FMAux.LDX_mul' hg (sm_Hk B Wt hB' hs i) 5 (hGb_Hk B Wt hB' hs i)
  have hsum : ContDiff ℝ ∞ (fun X => ∑ k : Fin 3,
      FMAux.Iv (fun Y W => pdX k g Y W * mulV k (B'.basis i s) Y W) X) :=
    ContDiff.sum fun k _ => (hLk k).contDiff
  rw [muMom_split B Wt hB' hs hg i, WEAux.dXL_add hsum hLH.contDiff,
    WEAux.dXL_finsum _ (fun k => (hLk k).contDiff)]
  simp only
  rw [mul_add, Finset.mul_sum]
  simp only [pair_split Wt B' s (PairSplit.isPhaseRegular_pdX hg _) (sm_VPhi B Wt hB' hs i _) 5
    (hGb_VPhi B Wt hB' hs i _) l X, pair_split Wt B' s hg (sm_Hk B Wt hB' hs i) 5
    (hGb_Hk B Wt hB' hs i) l X]
  rw [Finset.sum_add_distrib]
  set PG := fun k : Fin 3 => ∫ W, ∑ j : Fin (partsNR l).length,
    B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 (pdX k g) X W *
      B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 (mulV k (B'.basis i s)) X W
  set PH := ∫ W, ∑ j : Fin (partsNR l).length, B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 g X W *
      B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 (Hk B' s i) X W
  set TH := ∫ W, B'.Dab Wt s (cnt l) 0 g X W * Hk B' s i X W
  set M := ∑ k : Fin 3, ∫ W, B'.Dab Wt s (cnt l) 0 (pdX k g) X W * mulV k (B'.basis i s) X W
  set D := √(B'.DleLamSq Q Wt s l.length g X)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have e : M + ∑ k, PG k + (TH + PH) - M = ∑ k, PG k + TH + PH := by ring
  rw [e]
  have h1 : |∑ k, PG k| ≤ (∑ k, CG i k) * D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => hCG i k B' hB' s hs η g hg X
  have h2 : |TH| ≤ CT i * D := hCT i B' hB' s hs η g hg X (cnt l) l.length (by rw [miabs_cnt])
  have h3 : |PH| ≤ CH i * D := hCH i B' hB' s hs η g hg X
  have hCi : (∑ k, CG i k) + CH i + CT i ≤ C :=
    Finset.single_le_sum (f := fun i => (∑ k, CG i k) + CH i + CT i) (fun i _ => by
      have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hCG0 i k
      linarith [hCH0 i, hCT0 i]) (Finset.mem_univ i)
  calc |∑ k, PG k + TH + PH| ≤ |∑ k, PG k| + |TH| + |PH| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ ((∑ k, CG i k) + CH i + CT i) * D := by nlinarith
    _ ≤ C * D := mul_le_mul_of_nonneg_right hCi hD0

/-! ### The main term -/

/-- `|Σⱼ ∫ D_{l,0}(∂ⱼg) · VⱼΦᵢ| ≲ (Σ_{|a| ≤ |l|+1} ∫ Λ (D_a g)²)^{1/2}`: the main term loses one
derivative. -/
theorem main_le (hQ : TransportAdmissible Q B.r) (l : List (Fin 3)) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (η : ℝ) (g : PhaseFn), IsPhaseRegular η g →
      ∀ (i : Fin 5) X,
      |∑ k : Fin 3, ∫ W, B'.Dab Wt s (cnt l) 0 (pdX k g) X W * mulV k (B'.basis i s) X W| ≤
        C * √(B'.DleLamSq Q Wt s (l.length + 1) g X) := by
  obtain ⟨Ccs, hCcs, hcs⟩ := exists_abs_integral_mul_le_of_abs_le_kerW B Q hQ 3
  choose K hK0 hK using fun (i : Fin 5) (k : Fin 3) => Dab_VPhi_le B Wt i k 0
  set KG := ∑ i, ∑ k, K i k
  have hKG0 : 0 ≤ KG := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hK0 i k
  obtain ⟨cφ, Cφ, C1, hcφ, -, hφ⟩ := SpAux.phi_bounds Wt
  refine ⟨3 * (Ccs * (KG * cφ⁻¹)), by positivity, fun B' hB' s hs η g hg i X => ?_⟩
  have hterm : ∀ k : Fin 3, |∫ W, B'.Dab Wt s (cnt l) 0 (pdX k g) X W *
      mulV k (B'.basis i s) X W| ≤ Ccs * (KG * cφ⁻¹) *
        √(B'.DleLamSq Q Wt s (l.length + 1) g X) := by
    intro k
    have hGS := sm_VPhi B Wt hB' hs i k
    have e : ∀ W, B'.Dab Wt s (cnt l) 0 (pdX k g) X W * mulV k (B'.basis i s) X W =
        B'.Dab Wt s (cnt l + Pi.single k 1) 0 g X W *
          ((Wt.φ X)⁻¹ * mulV k (B'.basis i s) X W) := fun W => by
      rw [Dab_pdX Wt B' s hg.1]; ring
    simp_rw [e]
    have hKik : K i k ≤ KG := (Finset.single_le_sum (f := fun k => K i k)
      (fun k _ => hK0 i k) (Finset.mem_univ k)).trans (Finset.single_le_sum
        (f := fun i => ∑ k, K i k) (fun i _ => Finset.sum_nonneg fun k _ => hK0 i k)
        (Finset.mem_univ i))
    have hker : ∀ V, |(Wt.φ X)⁻¹ * mulV k (B'.basis i s) X V| ≤
        KG * cφ⁻¹ * kerW B' s 3 X V := by
      intro V
      have h1 := hK i k B' hB' s hs X V
      rw [FMAux.Dab_zero, FMAux.miabs_zero] at h1
      have h2 := phi_inv_le_kerW Wt hcφ (fun X => (hφ X).1) B' s 3 X V
      have hφ0 : 0 ≤ (Wt.φ X)⁻¹ := inv_nonneg.2 (phi_pos Wt X).le
      rw [abs_mul, abs_of_nonneg hφ0]
      calc (Wt.φ X)⁻¹ * |mulV k (B'.basis i s) X V|
          ≤ (Wt.φ X)⁻¹ * (K i k * (B'.Cs s X * bracket (B'.Vring s X V) ^ (2 * 0 + 3) *
              √(B'.M1 s X V))) := mul_le_mul_of_nonneg_left h1 hφ0
        _ = K i k * ((Wt.φ X)⁻¹ * B'.Cs s X * bracket (B'.Vring s X V) ^ 3 *
              √(B'.M1 s X V)) := by ring
        _ ≤ KG * (cφ⁻¹ * kerW B' s 3 X V) := by
            refine mul_le_mul hKik h2 ?_ hKG0
            have := phi_pos Wt X; have := B'.Cs_pos s X
            have := bracket_pos (B'.Vring s X V)
            positivity
        _ = _ := by ring
    have h := hcs B' hB' s hs X (fun W => B'.Dab Wt s (cnt l + Pi.single k 1) 0 g X W)
      (fun W => (Wt.φ X)⁻¹ * mulV k (B'.basis i s) X W)
      (FMAux.cont_Dab_slice B' Wt s (cnt l + Pi.single k 1) 0 hg.1 X)
      (continuous_const.mul (FMAux.contDiff_slice hGS X).continuous) (KG * cφ⁻¹)
      (by positivity) hker (lam_lt_top Q Wt B' s hg (cnt l + Pi.single k 1) 0 X)
    refine h.trans ?_
    have hl := lam_le_DleLamSq Q Wt B' s g (p := (cnt l + Pi.single k 1, 0))
      (m := l.length + 1) (by
        show (cnt l + Pi.single k 1).abs + MI.abs 0 ≤ l.length + 1
        rw [abs_add_single, FMAux.miabs_zero, miabs_cnt]) X
    have : 0 ≤ Ccs * (KG * cφ⁻¹) := by positivity
    calc Ccs * (KG * cφ⁻¹) * √(∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V *
          B'.Dab Wt s (cnt l + Pi.single k 1) 0 g X V ^ 2)).toReal ≤ Ccs * (KG * cφ⁻¹) *
          √(B'.DleLamSq Q Wt s (l.length + 1) g X) := by gcongr
      _ = _ := rfl
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |∫ W, B'.Dab Wt s (cnt l) 0 (pdX k g) X W * mulV k (B'.basis i s) X W|
      ≤ ∑ _k : Fin 3, Ccs * (KG * cφ⁻¹) * √(B'.DleLamSq Q Wt s (l.length + 1) g X) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = _ := by simp; ring

/-- `V·∇_X D_{α,0}g = Σⱼ Vⱼ D_{α,0}(∂ⱼg) + |α| φ₁⁻¹ (V·∇φ₁) D_{α,0}g`. -/
theorem ft_Dab (B' : Background) (s : ℝ) {g : PhaseFn} (hg : Sm g) (α : MI) (X V : Vel 3) :
    freeTransport (B'.Dab Wt s α 0 g) X V = ∑ k, V k * B'.Dab Wt s α 0 (pdX k g) X V +
      B'.Dab Wt s α 0 g X V * (α.abs * (Wt.φ X)⁻¹ * fderiv ℝ Wt.φ X V) := by
  have hφ := (phi_pos Wt X).ne'
  have hS : Sm (pdXV α 0 g) := by rw [pdXV_eq hg]; exact hg.ddLs _
  have hu : DifferentiableAt ℝ (fun Y => Wt.φ Y ^ α.abs) X :=
    ((Wt.contDiff.pow _).differentiable (by simp)) X
  have hv : DifferentiableAt ℝ (fun Y => pdXV α 0 g Y V) X :=
    ((FMAux.contDiff_sliceX hS V).differentiable (by simp)) X
  have hft : fderiv ℝ (fun Y => pdXV α 0 g Y V) X V =
      ∑ k, V k * pdXV α 0 (pdX k g) X V := by
    have := freeTransport_eq_sum (pdXV α 0 g) X V
    unfold freeTransport at this
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pdX_eq hS, dd_eX_pdXV hg, pdXV_pdX hg]
  have e : (fun Y => B'.Dab Wt s α 0 g Y V) =
      fun Y => Wt.φ Y ^ α.abs * pdXV α 0 g Y V := by
    funext Y; simp only [Dab, FMAux.miabs_zero, pow_zero, mul_one]
  unfold freeTransport
  rw [e, fderiv_fun_mul hu hv, fderiv_fun_pow _ (Wt.contDiff.differentiable (by simp) X)]
  simp only [add_apply, smul_apply, smul_eq_mul, hft, Dab, FMAux.miabs_zero, pow_zero,
    mul_one, nsmul_eq_mul]
  rw [Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · rcases Nat.eq_zero_or_pos α.abs with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨n, hn⟩ : ∃ n, α.abs = n + 1 := ⟨α.abs - 1, by omega⟩
      rw [hn, Nat.add_sub_cancel, pow_succ]
      field_simp

/-- **The main term is the transport of `D_{α,0}g`** up to the commutator with `φ₁^{|α|}`:
`|∫ V·∇_X(D_{α,0}g) Φᵢ − Σⱼ ∫ D_{α,0}(∂ⱼg) VⱼΦᵢ| ≲ (Σ_{|a| ≤ |α|} ∫ Λ (D_a g)²)^{1/2}`. -/
theorem main_comm (hQ : TransportAdmissible Q B.r) (α : MI) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (η : ℝ) (g : PhaseFn), IsPhaseRegular η g →
      ∀ (i : Fin 5) X,
      Integrable (fun V => freeTransport (B'.Dab Wt s α 0 g) X V * B'.basis i s X V) ∧
      |(∫ V, freeTransport (B'.Dab Wt s α 0 g) X V * B'.basis i s X V) -
          ∑ k : Fin 3, ∫ W, B'.Dab Wt s α 0 (pdX k g) X W * mulV k (B'.basis i s) X W| ≤
        C * √(B'.DleLamSq Q Wt s α.abs g X) := by
  obtain ⟨Ccs, hCcs, hcs⟩ := exists_abs_integral_mul_le_of_abs_le_kerW B Q hQ 4
  choose K hK0 hK using fun i : Fin 5 => FMAux.Dab_basis_le B Wt i 0 0
  set KG := ∑ i, K i
  have hKG0 : 0 ≤ KG := Finset.sum_nonneg fun i _ => hK0 i
  obtain ⟨cφ, Cφ, C1, hcφ, hC1, hφ⟩ := SpAux.phi_bounds Wt
  refine ⟨Ccs * (α.abs * C1 * KG * cφ⁻¹), by positivity, fun B' hB' s hs η g hg i X => ?_⟩
  have hΦS := FMAux.sm_basis B' i s
  set c : Vel 3 → ℝ := fun V => α.abs * (Wt.φ X)⁻¹ * fderiv ℝ Wt.φ X V
  have hc : ∀ V, c V = ∑ j : Fin 3, (α.abs * (Wt.φ X)⁻¹ *
      fderiv ℝ Wt.φ X (EuclideanSpace.single j 1)) * V j := by
    intro V
    simp only [c]
    conv_lhs => rw [Background.vec_eq_sum V, map_sum]
    simp only [map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hA : ∀ k : Fin 3, Integrable fun W =>
      B'.Dab Wt s α 0 (pdX k g) X W * mulV k (B'.basis i s) X W := fun k => by
    have h := integrable_Dab_mul' Wt B' s (PairSplit.isPhaseRegular_pdX hg k) (sm_VPhi B Wt hB' hs
        i k) 5
      (hGb_VPhi B Wt hB' hs i k) X α 0
    simpa only [FMAux.Dab_zero] using h
  have hB : Integrable fun W => B'.Dab Wt s α 0 g X W * (c W * B'.basis i s X W) := by
    have hj : ∀ j : Fin 3, Integrable fun W =>
        B'.Dab Wt s α 0 g X W * mulV j (B'.basis i s) X W := fun j => by
      have h := integrable_Dab_mul' Wt B' s hg (sm_VPhi B Wt hB' hs i j) 5
        (hGb_VPhi B Wt hB' hs i j) X α 0
      simpa only [FMAux.Dab_zero] using h
    refine (integrable_finsetSum Finset.univ fun j _ => (hj j).const_mul
      (α.abs * (Wt.φ X)⁻¹ * fderiv ℝ Wt.φ X (EuclideanSpace.single j 1))).congr
      (Filter.Eventually.of_forall fun W => ?_)
    simp only [hc, mulV, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hpt : ∀ V, freeTransport (B'.Dab Wt s α 0 g) X V * B'.basis i s X V =
      ∑ k, B'.Dab Wt s α 0 (pdX k g) X V * mulV k (B'.basis i s) X V +
        B'.Dab Wt s α 0 g X V * (c V * B'.basis i s X V) := by
    intro V
    rw [ft_Dab Wt B' s hg.1, add_mul, Finset.sum_mul]
    simp only [mulV, c]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · ring
  have hint : Integrable (fun V => freeTransport (B'.Dab Wt s α 0 g) X V * B'.basis i s X V) :=
    ((integrable_finsetSum _ fun k _ => hA k).add hB).congr
      (Filter.Eventually.of_forall fun V => (hpt V).symm)
  refine ⟨hint, ?_⟩
  simp_rw [hpt]
  rw [integral_add (integrable_finsetSum _ fun k _ => hA k) hB,
    integral_finsetSum _ fun k _ => hA k, add_sub_cancel_left]
  have hker : ∀ V, |c V * B'.basis i s X V| ≤ α.abs * C1 * KG * cφ⁻¹ * kerW B' s 4 X V := by
    intro V
    have h1 := hK i B' hB' s hs X V
    rw [FMAux.Dab_zero, FMAux.miabs_zero] at h1
    have hKi : K i ≤ KG := Finset.single_le_sum (f := K) (fun i _ => hK0 i) (Finset.mem_univ i)
    have hJ := bracket_pos X
    have hφ' : (Wt.φ X)⁻¹ ≤ cφ⁻¹ * (bracket X)⁻¹ := by
      rw [← mul_inv]; exact inv_anti₀ (by positivity) (hφ X).1
    have hd : |fderiv ℝ Wt.φ X V| ≤ C1 * ‖V‖ := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ Wt.φ X).le_opNorm V).trans
        (mul_le_mul_of_nonneg_right (hφ X).2.2 (norm_nonneg _))
    have hj := bracket_pos (B'.Vring s X V)
    have hCs := B'.Cs_pos s X
    have hV : ‖V‖ ≤ 1 + ‖V‖ + B'.Cs s X * bracket (B'.Vring s X V) := by
      nlinarith [norm_nonneg V]
    have hφ0 : 0 ≤ (Wt.φ X)⁻¹ := inv_nonneg.2 (phi_pos Wt X).le
    simp only [c]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hφ0]
    unfold kerW
    calc (α.abs : ℝ) * (Wt.φ X)⁻¹ * |fderiv ℝ Wt.φ X V| * |B'.basis i s X V|
        ≤ α.abs * (cφ⁻¹ * (bracket X)⁻¹) * (C1 * (1 + ‖V‖ + B'.Cs s X * bracket (B'.Vring s X V))) *
          (KG * bracket (B'.Vring s X V) ^ 4 * √(B'.M1 s X V)) := by
          gcongr
          · exact hd.trans (mul_le_mul_of_nonneg_left hV hC1)
          · refine h1.trans ?_
            simp only [add_zero]
            gcongr
      _ = _ := by ring
  refine (hcs B' hB' s hs X (fun W => B'.Dab Wt s α 0 g X W) (fun W => c W * B'.basis i s X W)
    (FMAux.cont_Dab_slice B' Wt s α 0 hg.1 X)
    ((continuous_const.mul ((fderiv ℝ Wt.φ X).continuous)).mul
      (FMAux.contDiff_slice hΦS X).continuous) _ (by positivity) hker
    (lam_lt_top Q Wt B' s hg α 0 X)).trans ?_
  have hl := lam_le_DleLamSq Q Wt B' s g (p := (α, 0)) (m := α.abs)
    (by show α.abs + MI.abs 0 ≤ α.abs; rw [FMAux.miabs_zero, add_zero]) X
  have : 0 ≤ Ccs * (α.abs * C1 * KG * cφ⁻¹) := by positivity
  calc Ccs * (α.abs * C1 * KG * cφ⁻¹) * √(∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V *
        B'.Dab Wt s α 0 g X V ^ 2)).toReal ≤ Ccs * (α.abs * C1 * KG * cφ⁻¹) *
        √(B'.DleLamSq Q Wt s α.abs g X) := by gcongr
    _ = _ := rfl

/-! ### The moment identities (3.14) -/

/-- If `u` is jointly smooth and `v` is jointly smooth, then `pdX k (fun Y W => u Y W * v Y W) X
V` equals `u X V * pdX k v X V + v X V * pdX k u X V`. -/
theorem pdX_mul {u v : PhaseFn} (hu : Sm u) (hv : Sm v) (k : Fin 3) (X V : Vel 3) :
    pdX k (fun Y W => u Y W * v Y W) X V = u X V * pdX k v X V + v X V * pdX k u X V := by
  have h1 := ((FMAux.contDiff_sliceX hu V).differentiable (by simp)) X
  have h2 := ((FMAux.contDiff_sliceX hv V).differentiable (by simp)) X
  simp only [pdX]
  rw [fderiv_fun_mul h1 h2]
  simp only [add_apply, smul_apply, smul_eq_mul]

include Wt in
/-- The domination hypothesis of `pairV_transport_micro` for phase-regular `g`. -/
theorem hdom_of_regular (B' : Background) {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) (X : Vel 3) :
    ∃ ε > 0, ∃ G : Vel 3 → ℝ, Integrable (fun V => bracket V ^ 3 * G V) ∧
      ∀ Y ∈ Metric.ball X ε, ∀ V,
        ‖fderiv ℝ (fun Z => √(B'.M1 s Z V) * g Z V) Y‖ ≤ G V := by
  have hM := FMAux.sm_sqrtM1 B' s
  have hb0 : (fun Y W => √(B'.M1 s Y W)) = B'.basis 0 s := by
    funext Y W; simp [basis, refPoly]
  have hbS := FMAux.sm_basis B' 0 s
  obtain ⟨C0, hC0⟩ := FMAux.basis_poly_bound B' Wt 0 hs X 0 0
  choose Ck hCk using fun k : Fin 3 => FMAux.basis_poly_bound B' Wt 0 hs X (Pi.single k 1) 0
  obtain ⟨D0, hD0⟩ := hg.locUnif X 1 13 0 0
  choose Dk hDk using fun k : Fin 3 => hg.locUnif X 1 13 (Pi.single k 1) 0
  set A := ∑ k : Fin 3, (|C0| * |Dk k| + |D0| * |Ck k|)
  refine ⟨1, one_pos, fun V => A * (bracket V ^ 7)⁻¹, ?_, fun Y hY V => ?_⟩
  · refine (MomentsBridge.integrable_inv_bracket_pow_four.const_mul A).congr
      (Filter.Eventually.of_forall fun V => ?_)
    have := bracket_pos V
    simp only
    field_simp
  have hJ := bracket_pos V
  have hJ1 := one_le_bracket V
  refine (FMAux.norm_clm_le_sum _).trans ?_
  show _ ≤ A * (bracket V ^ 7)⁻¹
  rw [show A * (bracket V ^ 7)⁻¹ = ∑ k : Fin 3, (|C0| * |Dk k| + |D0| * |Ck k|) *
      (bracket V ^ 7)⁻¹ by
    rw [← Finset.sum_mul]]
  refine Finset.sum_le_sum fun k _ => ?_
  have e : fderiv ℝ (fun Z => √(B'.M1 s Z V) * g Z V) Y (EuclideanSpace.single k 1) =
      pdX k (fun Y W => √(B'.M1 s Y W) * g Y W) Y V := rfl
  rw [e, pdX_mul hM hg.1, hb0]
  have h1 : |√(B'.M1 s Y V)| ≤ |C0| * bracket V ^ 6 := by
    have := hC0 Y hY V
    rw [pdXV_zero_ml, ← hb0] at this
    refine this.trans ?_
    simp only [FMAux.miabs_zero]
    gcongr
    · exact le_abs_self _
    · norm_num
  have h2 : |pdX k (B'.basis 0 s) Y V| ≤ |Ck k| * bracket V ^ 6 := by
    have := hCk k Y hY V
    rw [pdXV_single_X hbS] at this
    refine this.trans ?_
    simp only [MI.abs, Pi.single_apply]
    gcongr
    · exact le_abs_self _
    · exact le_of_eq (by simp [Finset.sum_ite_eq'])
  have h3 : |g Y V| ≤ |D0| * (bracket V ^ 13)⁻¹ := by
    have := hD0 Y hY V
    rw [pdXV_zero_ml] at this
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith [le_abs_self D0]
  have h4 : |pdX k g Y V| ≤ |Dk k| * (bracket V ^ 13)⁻¹ := by
    have := hDk k Y hY V
    rw [pdXV_single_X hg.1] at this
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith [le_abs_self (Dk k)]
  have e13 : bracket V ^ 6 * (bracket V ^ 13)⁻¹ = (bracket V ^ 7)⁻¹ := by
    field_simp
  calc |√(B'.M1 s Y V) * pdX k g Y V + g Y V * pdX k (B'.basis 0 s) Y V|
      ≤ |√(B'.M1 s Y V)| * |pdX k g Y V| + |g Y V| * |pdX k (B'.basis 0 s) Y V| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ (|C0| * bracket V ^ 6) * (|Dk k| * (bracket V ^ 13)⁻¹) +
          (|D0| * (bracket V ^ 13)⁻¹) * (|Ck k| * bracket V ^ 6) := by
        gcongr
    _ = (|C0| * |Dk k| + |D0| * |Ck k|) * (bracket V ^ 7)⁻¹ := by rw [← e13]; ring

include Wt in
/-- (3.14) for phase-regular micro `g`: `μ₀ = 0`, `μ_{j+1} = κ^{1/2}I₁,ⱼ`, `μ₄ = (3κ/√6)I₂`
(`pairV_transport_micro`). -/
theorem muMom_micro (B' : Background) {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) (hm : B'.projMicro s g = g) (Y : Vel 3) :
    muMom B' s g 0 Y = 0 ∧ muMom B' s g 1 Y = √kappa * B'.momentI1 s g Y 0 ∧
    muMom B' s g 2 Y = √kappa * B'.momentI1 s g Y 1 ∧
    muMom B' s g 3 Y = √kappa * B'.momentI1 s g Y 2 ∧
    muMom B' s g 4 Y = 3 * kappa / √6 * B'.momentI2 s g Y := by
  have hS : IsSmoothSchwartzV g := ⟨hg.1, fun X => hg.schwartzFn X⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := B'.pairV_transport_micro s hS hm Y
    (hdom_of_regular Wt B' hs hg Y)
  have e : ∀ i, pairV (fun V => (√(B'.M1 s Y V))⁻¹ *
      fderiv ℝ (fun Y => √(B'.M1 s Y V) * g Y V) Y V) (B'.basis i s Y) = muMom B' s g i Y := by
    intro i
    unfold pairV muMom freeTransport
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    have := (Real.sqrt_pos.2 (B'.M1_pos s Y V)).ne'
    simp only [basis]
    field_simp
  rw [e 0] at h0; rw [e 1] at h1; rw [e 2] at h2; rw [e 3] at h3; rw [e 4] at h4
  exact ⟨h0, h1, h2, h3, h4⟩

include Wt in
/-- Assume `0 ≤ s`, `g` belongs to the phase regularity class of spatial weight exponent `η`, and
`B.Sibling B'`. Then `muMom B' s g i` is smooth. -/
theorem contDiff_muMom {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {η : ℝ}
    {g : PhaseFn} (hg : IsPhaseRegular η g) (i : Fin 5) : ContDiff ℝ ∞ (muMom B' s g i) := by
  rw [muMom_split B Wt hB' hs hg i]
  exact (ContDiff.sum fun k _ => (FMAux.LDX_mul' (PairSplit.isPhaseRegular_pdX hg k) (sm_VPhi B Wt
      hB' hs i k) 5
    (hGb_VPhi B Wt hB' hs i k)).contDiff).add
    (FMAux.LDX_mul' hg (sm_Hk B Wt hB' hs i) 5 (hGb_Hk B Wt hB' hs i)).contDiff

/-- `∂^α_X` of an `X`-only function. -/
theorem pdXV_liftX {w : Vel 3 → ℝ} (hw : ContDiff ℝ ∞ w) (α : MI) :
    pdXV α 0 (PhaseCalc.liftX w) = PhaseCalc.liftX (PhaseCalc.dXL (PhaseCalc.lX α) w) := by
  rw [PhaseCalc.pdXV_eq (PhaseCalc.Sm.liftX hw), PhaseCalc.lst_eq,
    show PhaseCalc.lX 0 = [] from rfl, List.map_nil, List.append_nil,
    PhaseCalc.ddL_liftX hw]

/-- `D_{α,0}` of a function of `X` alone. -/
theorem Dab_lift (B' : Background) (s : ℝ) {w : Vel 3 → ℝ} (hw : ContDiff ℝ ∞ w) (α : MI)
    (X V : Vel 3) : B'.Dab Wt s α 0 (fun Y _ => w Y) X V = Wt.φ X ^ α.abs * dXL (lX α) w X := by
  have h := congrFun (congrFun (pdXV_liftX hw α) X) V
  simp only [Dab, FMAux.miabs_zero, pow_zero, mul_one]
  exact congrArg _ h

/-- If `w` is smooth, then `dXL l (fun X => c * w X)` is given pointwise by `fun X => c * dXL l w
X`. -/
theorem dXL_const_mul {w : Vel 3 → ℝ} (hw : ContDiff ℝ ∞ w) (c : ℝ) (l : List (Fin 3)) :
    dXL l (fun X => c * w X) = fun X => c * dXL l w X := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext X
    show fderiv ℝ (dXL l (fun X => c * w X)) X (EuclideanSpace.single i 1) =
      c * fderiv ℝ (dXL l w) X (EuclideanSpace.single i 1)
    rw [ih, fderiv_const_mul (((contDiff_dXL hw l).differentiable (by simp)) X)]
    rfl

/-! ### Lemma 7.2: (3.14) differentiated and (C.11) -/

/-- **Helper (BCGJVY (3.14) differentiated, and (C.11)).** For micro `g`,
`D^α_X⟨M₁^{−1/2}V·∇_X(M₁^{1/2}g), Φᵢ⟩_V = ⟨V·∇_X D^α_X g, Φᵢ⟩_V + O(‖D^{≤|α|}g‖_σ)`, where by
(3.14) the left side is `0`, `κ^{1/2} D^α I₁` and `(3κ/√6) D^α I₂` for `i = 0`, `1..3`, `4`:
the commutators of `D^α_X` with `⟨·, Φᵢ⟩_V`, with `φ₁^{|α|}` and with `d̃_M` cost
`⟨X⟩⁻¹C̄_s⟨V̊⟩³|D^{≤|α|}g|` ((C.11), (C.16), (7.2b)), and `⟨X⟩⁻¹C̄_s⟨V̊⟩ ≲ Λ^{1/2}` (6.1b). Stated
for an arbitrary combination `Σᵢ aᵢΦᵢ`. Differentiating the moments under the integral uses the
locally uniform `V`-decay of `IsPhaseRegular` (`PhaseEmbedding.locUnif_bound`).

Proof: `muMom_micro` ((3.14)), `mu_core` (Leibniz under the integral), `main_comm` (the
commutator with `φ₁^{|α|}`), `DleLamSq_le` (`∫ Λ h² ≲ ‖h‖²_σ`). -/
theorem moment_comm (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)
    (hQ : TransportAdmissible Q B.r) (α : MI) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular (etaBar B.r) g →
      B'.projMicro s g = g → ∀ X (a : Fin 5 → ℝ),
      |a 1 * (√kappa * B'.Dab Wt s α 0 (fun Y _ => B'.momentI1 s g Y 0) X 0) +
          a 2 * (√kappa * B'.Dab Wt s α 0 (fun Y _ => B'.momentI1 s g Y 1) X 0) +
          a 3 * (√kappa * B'.Dab Wt s α 0 (fun Y _ => B'.momentI1 s g Y 2) X 0) +
          a 4 * (3 * kappa / √6 * B'.Dab Wt s α 0 (fun Y _ => B'.momentI2 s g Y) X 0) -
          ∫ V, freeTransport (B'.Dab Wt s α 0 g) X V * ∑ i, a i * B'.basis i s X V| ≤
        C * √(∑ i, a i ^ 2) * √(B'.DleSigmaSq Q Wt s α.abs g X) := by
  obtain ⟨Cc, hCc0, hcore⟩ := mu_core B Q Wt hQ (lX α)
  obtain ⟨Cm, hCm0, hmain⟩ := main_comm B Q Wt hQ α
  obtain ⟨Cσ, hCσ0, hσ⟩ := DleLamSq_le Q Wt
  refine ⟨√5 * (Cc + Cm) * √Cσ, by positivity, fun B' hB' s hs g hg hm X a => ?_⟩
  have hl : (lX α).length = α.abs := length_lX α
  have hc : cnt (lX α) = α := cnt_lX α
  set T : Fin 5 → ℝ := fun i => Wt.φ X ^ α.abs * dXL (lX α) (muMom B' s g i) X
  set I : Fin 5 → ℝ := fun i =>
    ∫ V, freeTransport (B'.Dab Wt s α 0 g) X V * B'.basis i s X V
  set D := √(B'.DleLamSq Q Wt s α.abs g X)
  have hmc := fun i => contDiff_muMom B Wt hB' hs hg i
  have hmic := muMom_micro Wt B' hs hg hm
  have hk : √kappa ≠ 0 := by unfold kappa; positivity
  have h6 : 3 * kappa / √6 ≠ 0 := by unfold kappa; positivity
  -- the moments as `μᵢ`
  have hDI1 : ∀ (j : Fin 3) (i : Fin 5), (∀ Y, muMom B' s g i Y = √kappa * B'.momentI1 s g Y j) →
      √kappa * B'.Dab Wt s α 0 (fun Y _ => B'.momentI1 s g Y j) X 0 = T i := by
    intro j i hji
    have e : (fun Y (_ : Vel 3) => B'.momentI1 s g Y j) =
        fun Y _ => (√kappa)⁻¹ * muMom B' s g i Y := by
      funext Y _; rw [hji Y]; field_simp
    rw [e, Dab_lift Wt B' s (contDiff_const.mul (hmc i)) α X 0,
      dXL_const_mul (hmc i)]
    simp only [T]; field_simp
  have hI2 : (fun Y (_ : Vel 3) => B'.momentI2 s g Y) =
      fun Y _ => (3 * kappa / √6)⁻¹ * muMom B' s g 4 Y := by
    have hκ : kappa ≠ 0 := by unfold kappa; norm_num
    funext Y _; rw [(hmic Y).2.2.2.2]; field_simp
  have hDI2 : 3 * kappa / √6 * B'.Dab Wt s α 0 (fun Y _ => B'.momentI2 s g Y) X 0 = T 4 := by
    rw [hI2, Dab_lift Wt B' s (contDiff_const.mul (hmc _)) α X 0,
      dXL_const_mul (hmc _)]
    have hκ : kappa ≠ 0 := by unfold kappa; norm_num
    simp only [T]; field_simp
  have hT0 : T 0 = 0 := by
    have e : muMom B' s g 0 = fun _ => 0 * muMom B' s g 0 X := by
      funext Y; rw [(hmic Y).1, zero_mul]
    simp only [T]
    rw [e, dXL_const_mul contDiff_const]
    ring
  have hLHS : a 1 * (√kappa * B'.Dab Wt s α 0 (fun Y _ => B'.momentI1 s g Y 0) X 0) +
      a 2 * (√kappa * B'.Dab Wt s α 0 (fun Y _ => B'.momentI1 s g Y 1) X 0) +
      a 3 * (√kappa * B'.Dab Wt s α 0 (fun Y _ => B'.momentI1 s g Y 2) X 0) +
      a 4 * (3 * kappa / √6 * B'.Dab Wt s α 0 (fun Y _ => B'.momentI2 s g Y) X 0) =
      ∑ i, a i * T i := by
    rw [hDI1 0 1 fun Y => (hmic Y).2.1, hDI1 1 2 fun Y => (hmic Y).2.2.1,
      hDI1 2 3 fun Y => (hmic Y).2.2.2.1, hDI2, Fin.sum_univ_five, hT0]
    ring
  have hRHS : ∫ V, freeTransport (B'.Dab Wt s α 0 g) X V * ∑ i, a i * B'.basis i s X V =
      ∑ i, a i * I i := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => ((hmain B' hB' s hs _ g hg i X).1.const_mul (a i)).congr
      (Filter.Eventually.of_forall fun V => by ring)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V => by ring)
  have hTI : ∀ i, |T i - I i| ≤ (Cc + Cm) * D := by
    intro i
    have h1 := hcore B' hB' s hs _ g hg i X
    have h2 := (hmain B' hB' s hs _ g hg i X).2
    rw [hl, hc] at h1
    simp only [T, I, D] at h1 h2 ⊢
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith
  rw [hLHS, hRHS, ← Finset.sum_sub_distrib]
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hsa : ∑ i, |a i| ≤ √5 * √(∑ i, a i ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 5 => (1 : ℝ))
      (fun i => |a i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sq_abs] at this
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by push_cast at this; linarith)
  have hDσ : D ≤ √Cσ * √(B'.DleSigmaSq Q Wt s α.abs g X) := by
    rw [← Real.sqrt_mul hCσ0]
    exact Real.sqrt_le_sqrt (hσ B' s α.abs hg X)
  calc |∑ i, (a i * T i - a i * I i)| ≤ ∑ i, |a i| * ((Cc + Cm) * D) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (hTI i) (abs_nonneg _)
    _ = (∑ i, |a i|) * ((Cc + Cm) * D) := by rw [Finset.sum_mul]
    _ ≤ (√5 * √(∑ i, a i ^ 2)) * ((Cc + Cm) * (√Cσ * √(B'.DleSigmaSq Q Wt s α.abs g X))) := by
        gcongr
    _ = _ := by ring

end CrossAux

end Background

end KineticTheory.Implosion

end
