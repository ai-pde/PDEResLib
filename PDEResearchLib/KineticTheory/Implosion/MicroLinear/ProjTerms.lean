import PDEResearchLib.KineticTheory.Implosion.MicroLinear.Transport
import PDEResearchLib.KineticTheory.Implosion.Calculus.SymbolCalculus

/-!
# Macro projections against Gaussian test functions (helpers for §6.4)

BCGJVY §6.4 (arXiv 2602.05981). For a phase-regular `g` and test functions `Gᵢ` with Gaussian
`X`-derivative bounds `|D_{a,0}Gᵢ| ≤ c(X) ⟨V̊⟩^N M₁^{1/2}`, the macro function
`H = Σᵢ ⟨g, Gᵢ⟩_V Φᵢ` satisfies, pointwise in `X`,

  `|⟨D_{α,β}H, u⟩_V|² ≲ c(X)² C̄_s^{−2(γ+3)θ} (Σ_{|q|≤|α|} ∫ Λ^θ |D_q g|²) ∫ Λ^θ u²`

(`sq_pairing_macro_le`): all derivatives of the moments `⟨g, Gᵢ⟩_V` fall on `g` (Leibniz under the
integral, `coef_split_G`) or on `Gᵢ`, and each velocity pairing is estimated by Cauchy–Schwarz with
the weights `Λ^{±θ}` (`sq_integral_le_lam`) and the Gaussian moment `∫ Λ^{−θ}⟨V̊⟩^{2N}M₁ ≤
C̄_s^{−(γ+3)θ} ∫⟨w⟩^{2N}µ` (`lintegral_sq_div_lam_le`). With `Gᵢ = d̃_M Φᵢ` this gives (6.16)
without the commutator (C.12) and without the micro condition.
-/

open MeasureTheory Real Set Finset
open PDEResLib (bracket bracket_pos continuous_bracket measurable_ofReal_bracket one_le_bracket)
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open FluidEquations.CompressibleEuler.Implosion (div3)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

/-! ### Velocity pairings with the weights `Λ^{±θ}` -/

/-- The Gaussian moment `∫ ⟨w⟩^{2N} µ(w) dw`. -/
def gaussMom (N : ℕ) : ℝ≥0∞ := ∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * N) * mu w)

/-- `gaussMom N` is finite. -/
theorem gaussMom_lt_top (N : ℕ) : gaussMom N < ⊤ := FMAux.lintegral_bracket_pow_mu_lt_top N

/-- `B.Lam Q s X V` is positive. -/
theorem Lam_pos_pt (s : ℝ) (X V : Vel 3) : 0 < B.Lam Q s X V := by
  unfold Lam
  exact mul_pos (Real.rpow_pos_of_pos (B.Cs_pos s X) _) (Real.rpow_pos_of_pos (bracket_pos _) _)

/-- `C̄_s^{(γ+3)θ} ≤ Λ^θ` (as `⟨V̊⟩ ≥ 1`). -/
theorem Cs_rpow_le_Lam_rpow {θ : ℝ} (hθ : 0 ≤ Q.gain * θ) (s : ℝ) (X V : Vel 3) :
    B.Cs s X ^ ((Q.γ + 3) * θ) ≤ B.Lam Q s X V ^ θ := by
  rw [SpAux.Lam_rpow]
  exact le_mul_of_one_le_right (Real.rpow_nonneg (B.Cs_pos s X).le _)
    (Real.one_le_rpow (one_le_bracket _) hθ)

/-- **The Gaussian moment against `Λ^{−θ}`**: if `|ψ| ≤ c ⟨V̊⟩^N M₁^{1/2}`, then
`∫ ψ²/Λ^θ ≤ c² C̄_s^{−(γ+3)θ} ∫⟨w⟩^{2N}µ`. -/
theorem lintegral_sq_div_lam_le {θ : ℝ} (hθ : 0 ≤ Q.gain * θ) (s : ℝ) (X : Vel 3) (N : ℕ)
    {c : ℝ} {ψ : Vel 3 → ℝ}
    (hψ : ∀ W, |ψ W| ≤ c * (bracket (B.Vring s X W) ^ N * √(B.M1 s X W))) :
    ∫⁻ W, ENNReal.ofReal (ψ W ^ 2 / B.Lam Q s X W ^ θ) ≤
      ENNReal.ofReal (c ^ 2 / B.Cs s X ^ ((Q.γ + 3) * θ)) * gaussMom N := by
  have hC : 0 < B.Cs s X ^ ((Q.γ + 3) * θ) := Real.rpow_pos_of_pos (B.Cs_pos s X) _
  rw [gaussMom, ← FMAux.lintegral_Vring_sqrtM1 B s X N,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun W => ?_
  rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg c) hC.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hL := B.Cs_rpow_le_Lam_rpow Q hθ s X W
  have h2 : ψ W ^ 2 ≤ c ^ 2 * (bracket (B.Vring s X W) ^ N * √(B.M1 s X W)) ^ 2 := by
    rw [← mul_pow, ← sq_abs (ψ W)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hψ W) 2
  calc ψ W ^ 2 / B.Lam Q s X W ^ θ ≤ ψ W ^ 2 / B.Cs s X ^ ((Q.γ + 3) * θ) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hC hL
    _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right h2 hC.le

/-- The map `fun W => B.Lam Q s X W ^ θ` is continuous. -/
theorem continuous_Lam_rpow_slice (s : ℝ) (X : Vel 3) (θ : ℝ) :
    Continuous fun W => B.Lam Q s X W ^ θ :=
  ((B.continuous_Lam_ml Q s).comp (continuous_const.prodMk continuous_id)).rpow_const
    fun W => Or.inl (B.Lam_pos_pt Q s X W).ne'

/-- **Cauchy–Schwarz with the weights `Λ^{±θ}`**:
`|∫ u ψ|² ≤ (∫ Λ^θ u²)(∫ ψ²/Λ^θ)`. -/
theorem sq_integral_le_lam (θ s : ℝ) (X : Vel 3) {u ψ : Vel 3 → ℝ} (hu : Continuous u)
    (hψ : Continuous ψ) :
    ENNReal.ofReal ((∫ W, u W * ψ W) ^ 2) ≤
      (∫⁻ W, ENNReal.ofReal (B.Lam Q s X W ^ θ * u W ^ 2)) *
        ∫⁻ W, ENNReal.ofReal (ψ W ^ 2 / B.Lam Q s X W ^ θ) := by
  set L : Vel 3 → ℝ := fun W => B.Lam Q s X W ^ θ with hLdef
  have hLp : ∀ W, 0 < L W := fun W => Real.rpow_pos_of_pos (B.Lam_pos_pt Q s X W) θ
  have hLc : Continuous L := B.continuous_Lam_rpow_slice Q s X θ
  have hsq : ∀ W, 0 < √(L W) := fun W => Real.sqrt_pos.2 (hLp W)
  have e : ∫ W, u W * ψ W = ∫ W, (√(L W) * u W) * (ψ W / √(L W)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun W => by
      have := (hsq W).ne'; field_simp)
  rw [e]
  refine (FMAux.ofReal_sq_integral_mul_le (hLc.sqrt.mul hu)
    (hψ.div hLc.sqrt fun W => (hsq W).ne')).trans (le_of_eq ?_)
  congr 1
  · refine lintegral_congr fun W => ?_
    show ENNReal.ofReal ((√(L W) * u W) ^ 2) = _
    rw [mul_pow, Real.sq_sqrt (hLp W).le]
  · refine lintegral_congr fun W => ?_
    show ENNReal.ofReal ((ψ W / √(L W)) ^ 2) = _
    rw [div_pow, Real.sq_sqrt (hLp W).le]

/-- **Cauchy–Schwarz with the weights `Λ^{±θ}` for finite sums**:
`|∫ Σₜ uₜ ψₜ|² ≤ #S Σₜ (∫ Λ^θ uₜ²)(∫ ψₜ²/Λ^θ)`. -/
theorem sq_integral_sum_le_lam {ι : Type*} (S : Finset ι) (θ s : ℝ) (X : Vel 3)
    {u ψ : ι → Vel 3 → ℝ} (hu : ∀ t, Continuous (u t)) (hψ : ∀ t, Continuous (ψ t)) :
    ENNReal.ofReal ((∫ W, ∑ t ∈ S, u t W * ψ t W) ^ 2) ≤ (S.card : ℝ≥0∞) *
      ∑ t ∈ S, (∫⁻ W, ENNReal.ofReal (B.Lam Q s X W ^ θ * u t W ^ 2)) *
        ∫⁻ W, ENNReal.ofReal (ψ t W ^ 2 / B.Lam Q s X W ^ θ) := by
  set L : Vel 3 → ℝ := fun W => B.Lam Q s X W ^ θ with hLdef
  have hLp : ∀ W, 0 < L W := fun W => Real.rpow_pos_of_pos (B.Lam_pos_pt Q s X W) θ
  have hLc : Continuous L := B.continuous_Lam_rpow_slice Q s X θ
  have hsq : ∀ W, 0 < √(L W) := fun W => Real.sqrt_pos.2 (hLp W)
  have e : ∫ W, ∑ t ∈ S, u t W * ψ t W =
      ∫ W, ∑ t ∈ S, (√(L W) * u t W) * (ψ t W / √(L W)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun W => Finset.sum_congr rfl fun t _ => by
      have := (hsq W).ne'; field_simp)
  rw [e]
  refine (FMAux.ofReal_sq_integral_sum_le S _ _ (fun t => hLc.sqrt.mul (hu t))
    (fun t => (hψ t).div hLc.sqrt fun W => (hsq W).ne')).trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  · refine lintegral_congr fun W => ?_
    show ENNReal.ofReal ((√(L W) * u t W) ^ 2) = _
    rw [mul_pow, Real.sq_sqrt (hLp W).le]
  · refine lintegral_congr fun W => ?_
    show ENNReal.ofReal ((ψ t W / √(L W)) ^ 2) = _
    rw [div_pow, Real.sq_sqrt (hLp W).le]

/-! ### Moments against test functions with polynomial bounds -/

namespace FMAux

open PhaseCalc

/-- Locally uniform polynomial bounds on the `X`-derivatives of a test function (the hypothesis
of `LDX_mul`). -/
def LocPoly (G : PhaseFn) : Prop :=
  ∀ (X₀ : Vel 3) (a : MI), ∃ C, ∀ Y ∈ Metric.ball X₀ 1, ∀ W,
    |pdXV a 0 G Y W| ≤ C * bracket W ^ (2 * (a.abs + 2))

/-- Assume `f` belongs to the phase regularity class of spatial weight exponent `η`, `G` is
jointly smooth, and `G` has locally uniform polynomial velocity bounds on its derivatives. Then
`fun W => B'.Dab Wt s a 0 f X W * B'.Dab Wt s b 0 G X W` is integrable. -/
theorem integrable_Dab_mul_G (B' : Background) (Wt : SpatialWeight) (s : ℝ) {η : ℝ}
    {f G : PhaseFn} (hf : IsPhaseRegular η f) (hG : Sm G) (hGb : LocPoly G) (X : Vel 3)
    (a b : MI) : Integrable (fun W => B'.Dab Wt s a 0 f X W * B'.Dab Wt s b 0 G X W) := by
  obtain ⟨C, hC⟩ := hGb X b
  have hc : Continuous (fun W => pdXV b 0 G X W) := by
    rw [pdXV_eq hG]
    exact (hG.ddLs _).continuous.comp (continuous_const.prodMk continuous_id)
  have h := (integrable_pdXV_mul hf X a 0 hc
    (fun W => hC X (Metric.mem_ball_self one_pos) W)).const_mul
    (Wt.φ X ^ a.abs * B'.Cs s X ^ MI.abs 0 * (Wt.φ X ^ b.abs * B'.Cs s X ^ MI.abs 0))
  refine h.congr (Filter.Eventually.of_forall fun W => ?_)
  simp only [Dab]; ring

/-- `φ₁^{|l|} ∂^l ⟨f, G⟩_V = ⟨D_{l,0} f, G⟩_V + Σ (lower order)` (`coef_split` for a general
test function `G`). -/
theorem coef_split_G (B' : Background) (Wt : SpatialWeight) (s : ℝ) {η : ℝ}
    {f G : PhaseFn} (hf : IsPhaseRegular η f) (hG : Sm G) (hGb : LocPoly G) (l : List (Fin 3))
    (X : Vel 3) :
    Wt.φ X ^ l.length * dXL l (Iv fun Y W => f Y W * G Y W) X =
      (∫ W, B'.Dab Wt s (cnt l) 0 f X W * G X W) +
      ∫ W, ∑ j : Fin (partsNR l).length, B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 f X W *
        B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 G X W := by
  have hfS : Sm f := hf.1
  have hL := LDX_mul hf hG hGb
  rw [hL.dXL_Iv, Iv, ← integral_const_mul]
  have hD0 : ∀ W, B'.Dab Wt s 0 0 G X W = G X W := fun W => by rw [Dab_zero]
  have i1 : Integrable (fun W => B'.Dab Wt s (cnt l) 0 f X W * G X W) := by
    have h := integrable_Dab_mul_G B' Wt s hf hG hGb X (cnt l) 0
    simpa only [hD0] using h
  have i2 : Integrable (fun W => ∑ j : Fin (partsNR l).length,
      B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 f X W *
        B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 G X W) :=
    integrable_finsetSum _ fun j _ => integrable_Dab_mul_G B' Wt s hf hG hGb X _ _
  have hS : Sm (fun Y W => f Y W * G Y W) := hfS.mul hG
  rw [← integral_add i1 i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  show Wt.φ X ^ l.length * ddL (l.map eX) (fun Y W => f Y W * G Y W) X W = _
  have hfW := contDiff_sliceX hfS W
  have hGW := contDiff_sliceX hG W
  rw [ddL_eX_slice hS]
  beta_reduce
  rw [dXL_mul hfW hGW, mul_add,
    ← Fin.sum_univ_fun_getElem (partsNR l)
      (fun p => dXL p.1 (fun Y => f Y W) X * dXL p.2 (fun Y => G Y W) X),
    Finset.mul_sum]
  congr 1
  · simp only [Dab, miabs_cnt, miabs_zero, pow_zero, mul_one, ← dXL_slice_eq hfS l X W]
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hc := cnt_le_of_parts (List.getElem_mem j.2)
    simp only [Dab, miabs_zero, pow_zero, mul_one, ← dXL_slice_eq hfS _ X W,
      ← dXL_slice_eq hG _ X W]
    rw [← hc, pow_add]
    ring

/-- Gaussian `X`-derivative bounds imply local polynomial bounds. -/
theorem locPoly_of_gauss (B' : Background) (Wt : SpatialWeight) (s : ℝ) {G : PhaseFn}
    {w : Vel 3 → ℝ} (hw : Continuous w)
    (hb : ∀ a : MI, ∃ K : ℝ, ∃ N : ℕ, ∀ X W,
      |B'.Dab Wt s a 0 G X W| ≤ K * w X * (bracket (B'.Vring s X W) ^ N * √(B'.M1 s X W))) :
    LocPoly G := by
  intro X₀ a
  obtain ⟨K, N, hK⟩ := hb a
  have hφpos : ∀ X, 0 < Wt.φ X := by
    obtain ⟨c, C, hc, h⟩ := Wt.comparable
    exact fun X => lt_of_lt_of_le (mul_pos hc (bracket_pos X)) (h X).1
  obtain ⟨cφ, hcφ, hφ⟩ := lower_on_ball Wt.contDiff.continuous hφpos X₀
  obtain ⟨cC, hcC, hCs⟩ := lower_on_ball (SpAux.contDiff_Cs B' s).continuous
    (fun X => B'.Cs_pos s X) X₀
  obtain ⟨Wm, hWm⟩ := (isCompact_closedBall X₀ 1).exists_bound_of_continuousOn hw.continuousOn
  obtain ⟨Cμ, hCμ⟩ := bracket_pow_sqrt_mu_le N
  set C₀ := |K| * Wm * (√(cC⁻¹ ^ 3) * Cμ) / cφ ^ a.abs
  have hWm0 : 0 ≤ Wm := (norm_nonneg _).trans (hWm X₀ (Metric.mem_closedBall_self zero_le_one))
  have hCμ0 : 0 ≤ Cμ :=
    (mul_nonneg (pow_nonneg (bracket_pos (0 : Vel 3)).le N) (Real.sqrt_nonneg _)).trans
      (hCμ 0)
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨C₀, fun Y hY W => ?_⟩
  have hφY := hφpos Y
  have hC := B'.Cs_pos s Y
  have h1 := hK Y W
  have hwY : |w Y| ≤ Wm := by
    have := hWm Y (Metric.ball_subset_closedBall hY); rwa [Real.norm_eq_abs] at this
  have hM : bracket (B'.Vring s Y W) ^ N * √(B'.M1 s Y W) ≤ √(cC⁻¹ ^ 3) * Cμ := by
    rw [B'.M1_eq_mu, Real.sqrt_mul (pow_nonneg (inv_nonneg.2 hC.le) 3), mul_left_comm]
    have hcc : (B'.Cs s Y)⁻¹ ≤ cC⁻¹ := inv_anti₀ hcC (hCs Y hY)
    exact mul_le_mul (Real.sqrt_le_sqrt (pow_le_pow_left₀ (inv_nonneg.2 hC.le) hcc 3))
      (hCμ _) (mul_nonneg (pow_nonneg (bracket_pos _).le _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hDab : |B'.Dab Wt s a 0 G Y W| = Wt.φ Y ^ a.abs * |pdXV a 0 G Y W| := by
    rw [Dab, miabs_zero, pow_zero, mul_one, abs_mul, abs_of_pos (by positivity)]
  have hden : cφ ^ a.abs ≤ Wt.φ Y ^ a.abs := pow_le_pow_left₀ hcφ.le (hφ Y hY) _
  have hpos : 0 < cφ ^ a.abs := by positivity
  have hJ1 : 1 ≤ bracket W ^ (2 * (a.abs + 2)) := one_le_pow₀ (one_le_bracket W)
  refine le_trans ?_ (le_mul_of_one_le_right hC₀ hJ1)
  simp only [C₀]
  rw [le_div_iff₀ hpos]
  have hJM : 0 ≤ bracket (B'.Vring s Y W) ^ N * √(B'.M1 s Y W) :=
    mul_nonneg (pow_nonneg (bracket_pos _).le _) (Real.sqrt_nonneg _)
  calc |pdXV a 0 G Y W| * cφ ^ a.abs ≤ |pdXV a 0 G Y W| * Wt.φ Y ^ a.abs := by gcongr
    _ = |B'.Dab Wt s a 0 G Y W| := by rw [hDab]; ring
    _ ≤ K * w Y * (bracket (B'.Vring s Y W) ^ N * √(B'.M1 s Y W)) := h1
    _ ≤ |K| * |w Y| * (bracket (B'.Vring s Y W) ^ N * √(B'.M1 s Y W)) :=
        mul_le_mul_of_nonneg_right (by rw [← abs_mul]; exact le_abs_self _) hJM
    _ ≤ |K| * Wm * (√(cC⁻¹ ^ 3) * Cμ) := by gcongr

end FMAux

open PhaseCalc FMAux in
/-- **The derivatives of a moment**: if `|D_{a,0}G| ≤ c ⟨V̊⟩^N M₁^{1/2}` for `|a| ≤ |l|`, then
`|φ₁^{|l|}∂^l⟨f, G⟩_V|² ≤ (2 + 2·4^{|l|}) c² C̄_s^{−(γ+3)θ} Iμ_N Σ_{|q|≤|l|} ∫Λ^θ|D_q f|²`. -/
theorem coef_sq_le {θ : ℝ} (hθ : 0 ≤ Q.gain * θ) (B' : Background) (s : ℝ) {η : ℝ}
    {f G : PhaseFn} (hf : IsPhaseRegular η f) (hG : Sm G) (hGb : LocPoly G)
    (l : List (Fin 3)) (X : Vel 3) (N : ℕ) {c : ℝ}
    (hc : ∀ a : MI, a.abs ≤ l.length → ∀ W,
      |B'.Dab Wt s a 0 G X W| ≤ c * (bracket (B'.Vring s X W) ^ N * √(B'.M1 s X W))) :
    ENNReal.ofReal ((Wt.φ X ^ l.length * dXL l (Iv fun Y W => f Y W * G Y W) X) ^ 2) ≤
      ENNReal.ofReal ((2 + 2 * 4 ^ l.length) * (c ^ 2 / B'.Cs s X ^ ((Q.γ + 3) * θ))) *
        gaussMom N * ∑ q ∈ miPairs l.length,
          ∫⁻ W, ENNReal.ofReal (B'.Lam Q s X W ^ θ * B'.Dab Wt s q.1 q.2 f X W ^ 2) := by
  set S := ∑ q ∈ miPairs l.length,
    ∫⁻ W, ENNReal.ofReal (B'.Lam Q s X W ^ θ * B'.Dab Wt s q.1 q.2 f X W ^ 2) with hSdef
  set x : ℝ := c ^ 2 / B'.Cs s X ^ ((Q.γ + 3) * θ) with hx
  set E := ENNReal.ofReal x * gaussMom N with hE
  have hfS : Sm f := hf.1
  have hA : ∀ a : MI, a.abs ≤ l.length →
      ∫⁻ W, ENNReal.ofReal (B'.Lam Q s X W ^ θ * B'.Dab Wt s a 0 f X W ^ 2) ≤ S := by
    intro a ha
    have hmem : (a, (0 : MI)) ∈ miPairs l.length :=
      mem_miPairs.2 (show a.abs + MI.abs 0 ≤ l.length by rw [miabs_zero]; omega)
    have h := Finset.single_le_sum (f := fun q : MI × MI => ∫⁻ W, ENNReal.ofReal
      (B'.Lam Q s X W ^ θ * B'.Dab Wt s q.1 q.2 f X W ^ 2)) (fun _ _ => zero_le) hmem
    rw [hSdef]
    exact h
  have hψ : ∀ a : MI, a.abs ≤ l.length →
      ∫⁻ W, ENNReal.ofReal (B'.Dab Wt s a 0 G X W ^ 2 / B'.Lam Q s X W ^ θ) ≤ E :=
    fun a ha => B'.lintegral_sq_div_lam_le Q hθ s X N (hc a ha)
  rw [coef_split_G B' Wt s hf hG hGb l X]
  refine (ofReal_sq_add_le _ _).trans ?_
  have h1 : ENNReal.ofReal ((∫ W, B'.Dab Wt s (cnt l) 0 f X W * G X W) ^ 2) ≤ S * E := by
    refine (B'.sq_integral_le_lam Q θ s X (cont_Dab_slice B' Wt s _ 0 hfS X)
      (contDiff_slice hG X).continuous).trans ?_
    gcongr
    · exact hA (cnt l) (by rw [miabs_cnt])
    · have := hψ 0 (by rw [miabs_zero]; omega)
      simpa only [Dab_zero] using this
  have hN : (partsNR l).length * (partsNR l).length ≤ 4 ^ l.length := by
    have h := length_partsNR l
    rw [show 4 ^ l.length = 2 ^ l.length * 2 ^ l.length by rw [← mul_pow]; norm_num]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h2 : ENNReal.ofReal ((∫ W, ∑ j : Fin (partsNR l).length,
      B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 f X W *
        B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 G X W) ^ 2) ≤
      ((4 ^ l.length : ℕ) : ℝ≥0∞) * (S * E) := by
    refine (B'.sq_integral_sum_le_lam Q Finset.univ θ s X
      (fun j => cont_Dab_slice B' Wt s _ 0 hfS X)
      (fun j => cont_Dab_slice B' Wt s _ 0 hG X)).trans ?_
    calc ((Finset.univ : Finset (Fin (partsNR l).length)).card : ℝ≥0∞) *
          ∑ j : Fin (partsNR l).length, (∫⁻ W, ENNReal.ofReal (B'.Lam Q s X W ^ θ *
            B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 f X W ^ 2)) *
            ∫⁻ W, ENNReal.ofReal (B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 G X W ^ 2 /
              B'.Lam Q s X W ^ θ)
        ≤ ((partsNR l).length : ℝ≥0∞) * ∑ _j : Fin (partsNR l).length, S * E := by
          rw [Finset.card_univ, Fintype.card_fin]
          gcongr with j
          · have hc' := cnt_le_of_parts (List.getElem_mem j.2)
            exact hA _ (by omega)
          · have hc' := cnt_le_of_parts (List.getElem_mem j.2)
            exact hψ _ (by omega)
      _ = (((partsNR l).length * (partsNR l).length : ℕ) : ℝ≥0∞) * (S * E) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ _ := by gcongr
  calc 2 * ENNReal.ofReal ((∫ W, B'.Dab Wt s (cnt l) 0 f X W * G X W) ^ 2) +
        2 * ENNReal.ofReal ((∫ W, ∑ j : Fin (partsNR l).length,
          B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 f X W *
            B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 G X W) ^ 2)
      ≤ 2 * (S * E) + 2 * (((4 ^ l.length : ℕ) : ℝ≥0∞) * (S * E)) := by gcongr
    _ = ENNReal.ofReal ((2 + 2 * 4 ^ l.length) * x) * gaussMom N * S := by
        rw [ENNReal.ofReal_mul (by positivity), hE]
        have e : ENNReal.ofReal (2 + 2 * 4 ^ l.length) = 2 + 2 * ((4 ^ l.length : ℕ) : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num)]
          push_cast
          rw [ENNReal.ofReal_pow (by norm_num)]
          norm_num
        rw [e]
        ring

/-! ### `D_{α,β}` of a macro function with moment coefficients -/

open PhaseCalc in
/-- The index lists of the Leibniz expansion of `D_{α,β}(w(X) Φ)`: the full list `lX α` on `w`
(`none`) and the proper splittings `partsNR (lX α)` (`some j`). -/
def lstPart (α : MI) : Option (Fin (partsNR (lX α)).length) → List (Fin 3) × MI
  | none => (lX α, 0)
  | some j => ((partsNR (lX α))[j.1].1, cnt (partsNR (lX α))[j.1].2)

open PhaseCalc in
/-- `(lstPart α o).1.length + (lstPart α o).2.abs` equals `α.abs`. -/
theorem lstPart_abs (α : MI) (o : Option (Fin (partsNR (lX α)).length)) :
    (lstPart α o).1.length + (lstPart α o).2.abs = α.abs := by
  rcases o with _ | j
  · simp [lstPart, length_lX, FMAux.miabs_zero]
  · have h := FMAux.cnt_le_of_parts (List.getElem_mem j.2)
    simp only [lstPart]
    rw [← miabs_cnt, h, length_lX]

open PhaseCalc in
/-- `Dab_mulX_eq` as one sum over `Option`. -/
theorem Dab_mulX_option (B' : Background) (s : ℝ) {w : Vel 3 → ℝ} (hw : ContDiff ℝ ∞ w)
    {g : PhaseFn} (hg : Sm g) (α β : MI) (X V : Vel 3) :
    B'.Dab Wt s α β (mulX w g) X V = ∑ o, (Wt.φ X ^ (lstPart α o).1.length *
      dXL (lstPart α o).1 w X) * B'.Dab Wt s (lstPart α o).2 β g X V := by
  rw [FMAux.Dab_mulX_eq B' Wt s hw hg, Fintype.sum_option]
  simp only [lstPart, length_lX]

open PhaseCalc FMAux in
/-- **The velocity pairing of `D_{α,β}` of a macro function with moment coefficients**
(pointwise in `X`): for `H = Σᵢ ⟨g, Gᵢ⟩_V Φᵢ` with `|D_{a,0}Gᵢ| ≤ c ⟨V̊⟩^N M₁^{1/2}`
(`|a| ≤ |α|`), `|⟨D_{α,β}H, u⟩_V|² ≤ K c² C̄_s^{−2(γ+3)θ} Iμ_N Iμ_{M} (Σ_{|q|≤|α|} ∫Λ^θ|D_q g|²)
∫Λ^θ u²`, `M = 2(|α| + |β| + 2)`, uniformly over siblings and `s ≥ 0`. -/
theorem sq_pairing_macro_le {θ : ℝ} (hθ : 0 ≤ Q.gain * θ) (α β : MI) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (η : ℝ) (g : PhaseFn),
      IsPhaseRegular η g → ∀ G : Fin 5 → PhaseFn, (∀ i, Sm (G i)) → (∀ i, LocPoly (G i)) →
      ∀ (X : Vel 3) (N : ℕ) (c : ℝ), (∀ i (a : MI), a.abs ≤ α.abs → ∀ W,
        |B'.Dab Wt s a 0 (G i) X W| ≤ c * (bracket (B'.Vring s X W) ^ N * √(B'.M1 s X W))) →
      ∀ u : Vel 3 → ℝ, Continuous u →
      ENNReal.ofReal ((∫ V, B'.Dab Wt s α β (fun Y V => ∑ i,
          Iv (fun Y W => g Y W * G i Y W) Y * B'.basis i s Y V) X V * u V) ^ 2) ≤
        ENNReal.ofReal (K * (c ^ 2 / (B'.Cs s X ^ ((Q.γ + 3) * θ)) ^ 2)) * gaussMom N *
          gaussMom (2 * (α.abs + β.abs + 2)) *
          (∑ q ∈ miPairs α.abs, ∫⁻ W, ENNReal.ofReal
            (B'.Lam Q s X W ^ θ * B'.Dab Wt s q.1 q.2 g X W ^ 2)) *
          ∫⁻ W, ENNReal.ofReal (B'.Lam Q s X W ^ θ * u W ^ 2) := by
  set ι := Fin 5 × Option (Fin (partsNR (lX α)).length)
  choose KΦ hKΦ0 hKΦ using fun t : ι => Dab_basis_le B Wt t.1 (lstPart α t.2).2 β
  set KB := ∑ t : ι, KΦ t
  have hKB : ∀ t, KΦ t ≤ KB := fun t =>
    Finset.single_le_sum (f := KΦ) (fun t _ => hKΦ0 t) (Finset.mem_univ t)
  have hKB0 : 0 ≤ KB := Finset.sum_nonneg fun t _ => hKΦ0 t
  set M := 2 * (α.abs + β.abs + 2)
  set cd : ℝ := (Fintype.card ι : ℝ)
  refine ⟨cd * cd * (2 + 2 * 4 ^ α.abs) * KB ^ 2, by positivity,
    fun B' hB' s hs η g hg G hGs hGb X N c hc u hu => ?_⟩
  have hgS : Sm g := hg.1
  have hci : ∀ i, ContDiff ℝ ∞ (Iv fun Y W => g Y W * G i Y W) := fun i =>
    (LDX_mul hg (hGs i) (hGb i)).contDiff
  set coef : ι → ℝ := fun t => Wt.φ X ^ (lstPart α t.2).1.length *
    dXL (lstPart α t.2).1 (Iv fun Y W => g Y W * G t.1 Y W) X with hcoef
  set ψ : ι → Vel 3 → ℝ := fun t V => coef t *
    B'.Dab Wt s (lstPart α t.2).2 β (B'.basis t.1 s) X V with hψ
  have hexp : ∀ V, B'.Dab Wt s α β (fun Y V => ∑ i,
      Iv (fun Y W => g Y W * G i Y W) Y * B'.basis i s Y V) X V = ∑ t : ι, ψ t V := by
    intro V
    have hsm : ∀ i, Sm (mulX (Iv fun Y W => g Y W * G i Y W) (B'.basis i s)) :=
      fun i => (sm_basis B' i s).mulX (hci i)
    have e : (fun Y V => ∑ i, Iv (fun Y W => g Y W * G i Y W) Y * B'.basis i s Y V) =
        fun Y V => ∑ i, mulX (Iv fun Y W => g Y W * G i Y W) (B'.basis i s) Y V := rfl
    rw [e, Dab_finsum B' Wt s Finset.univ hsm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [B'.Dab_mulX_option Wt s (hci i) (sm_basis B' i s)]
  have hint : ∫ V, B'.Dab Wt s α β (fun Y V => ∑ i,
      Iv (fun Y W => g Y W * G i Y W) Y * B'.basis i s Y V) X V * u V =
      ∫ V, ∑ t : ι, u V * ψ t V :=
    integral_congr_ae (Filter.Eventually.of_forall fun V => by
      simp only
      rw [hexp, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by ring)
  rw [hint]
  have hψc : ∀ t, Continuous (ψ t) := fun t =>
    continuous_const.mul (cont_Dab_slice B' Wt s _ β (sm_basis B' t.1 s) X)
  set A := ∫⁻ W, ENNReal.ofReal (B'.Lam Q s X W ^ θ * u W ^ 2)
  set S := ∑ q ∈ miPairs α.abs, ∫⁻ W, ENNReal.ofReal
    (B'.Lam Q s X W ^ θ * B'.Dab Wt s q.1 q.2 g X W ^ 2)
  set x : ℝ := c ^ 2 / B'.Cs s X ^ ((Q.γ + 3) * θ)
  set y : ℝ := KB ^ 2 / B'.Cs s X ^ ((Q.γ + 3) * θ)
  have hCθ : 0 < B'.Cs s X ^ ((Q.γ + 3) * θ) := Real.rpow_pos_of_pos (B'.Cs_pos s X) _
  -- each term
  have hterm : ∀ t : ι, ∫⁻ W, ENNReal.ofReal (ψ t W ^ 2 / B'.Lam Q s X W ^ θ) ≤
      ENNReal.ofReal ((2 + 2 * 4 ^ α.abs) * x) * gaussMom N * S *
        (ENNReal.ofReal y * gaussMom M) := by
    intro t
    have hl := lstPart_abs α t.2
    have hb : ∀ W, |ψ t W| ≤ (|coef t| * KB) * (bracket (B'.Vring s X W) ^ M * √(B'.M1 s X W)) := by
      intro W
      have h1 := hKΦ t B' hB' s hs X W
      have hJ1 : 1 ≤ bracket (B'.Vring s X W) := one_le_bracket _
      have hJ : bracket (B'.Vring s X W) ^ (2 * ((lstPart α t.2).2.abs + β.abs + 2)) ≤
          bracket (B'.Vring s X W) ^ M := pow_le_pow_right₀ hJ1 (by omega)
      rw [hψ, abs_mul]
      calc |coef t| * |B'.Dab Wt s (lstPart α t.2).2 β (B'.basis t.1 s) X W|
          ≤ |coef t| * (KB * bracket (B'.Vring s X W) ^ M * √(B'.M1 s X W)) := by
            gcongr
            refine h1.trans ?_
            gcongr
            · exact hKB t
      _ = _ := by ring
    refine (B'.lintegral_sq_div_lam_le Q hθ s X M hb).trans ?_
    have hc2 := coef_sq_le Q Wt hθ B' s hg (hGs t.1) (hGb t.1) (lstPart α t.2).1 X N
      (c := c) (fun a ha W => hc t.1 a (by omega) W)
    have hS : ∑ q ∈ miPairs (lstPart α t.2).1.length, ∫⁻ W, ENNReal.ofReal
        (B'.Lam Q s X W ^ θ * B'.Dab Wt s q.1 q.2 g X W ^ 2) ≤ S :=
      Finset.sum_le_sum_of_subset (miPairs_mono (by omega))
    have h4 : (2 + 2 * 4 ^ (lstPart α t.2).1.length : ℝ) * x ≤ (2 + 2 * 4 ^ α.abs) * x := by
      gcongr
      · norm_num
      · omega
    rw [show (|coef t| * KB) ^ 2 / B'.Cs s X ^ ((Q.γ + 3) * θ) = coef t ^ 2 * y by
      rw [mul_pow, sq_abs]; ring, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
    gcongr
    refine hc2.trans ?_
    gcongr
  refine (B'.sq_integral_sum_le_lam Q Finset.univ θ s X (fun _ => hu) hψc).trans ?_
  calc ((Finset.univ : Finset ι).card : ℝ≥0∞) * ∑ t : ι, A *
        ∫⁻ W, ENNReal.ofReal (ψ t W ^ 2 / B'.Lam Q s X W ^ θ)
      ≤ ((Finset.univ : Finset ι).card : ℝ≥0∞) * ∑ _t : ι, A *
        (ENNReal.ofReal ((2 + 2 * 4 ^ α.abs) * x) * gaussMom N * S *
          (ENNReal.ofReal y * gaussMom M)) := by
        gcongr with t; exact hterm t
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have ecd : ((Fintype.card ι : ℕ) : ℝ≥0∞) = ENNReal.ofReal cd := by
          rw [ENNReal.ofReal_natCast]
        rw [ecd, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have e2 : ENNReal.ofReal (cd * cd * (2 + 2 * 4 ^ α.abs) * KB ^ 2 *
            (c ^ 2 / (B'.Cs s X ^ ((Q.γ + 3) * θ)) ^ 2)) =
            ENNReal.ofReal (cd * cd) * (ENNReal.ofReal ((2 + 2 * 4 ^ α.abs) * x) *
              ENNReal.ofReal y) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [x, y]
          field_simp
        rw [e2]
        ring

/-! ### `d_M`, `d̃_M` in the symbol calculus -/

open SymCalc in
/-- The test functions `d̃_M Φᵢ`: `|D_{a,0}(d̃_M Φᵢ)| ≤ K C̄_s⟨X⟩⁻¹ ⟨V̊⟩^{2|a|+5} M₁^{1/2}`. -/
theorem dMt_basis_gauss (i : Fin 5) (a : MI) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s,
    0 ≤ s → ∀ X W, |B'.Dab Wt s a 0 (fun Y W => B'.dMtilde s Y W * B'.basis i s Y W) X W| ≤
      K * (B'.Cs s X * (bracket X)⁻¹) * (bracket (B'.Vring s X W) ^ (2 * a.abs + 5) *
          √(B'.M1 s X W)) := by
  obtain ⟨C, hC, h⟩ := GaussSym.Dab_le
    ((scale_basic_to_gauss B Wt (sym_dMtilde B Wt)).mul (gsym_basis B Wt i)) a 0
  refine ⟨C, hC, fun B' hB' s hs X W => (h B' hB' s hs X W).trans (le_of_eq ?_)⟩
  simp only [jv, vr, FMAux.miabs_zero, zero_add]
  ring

open SymCalc PhaseCalc in
/-- `fun Y W => B'.dMtilde s Y W * B'.basis i s Y W` is jointly smooth. -/
theorem sm_dMt_basis (B' : Background) (i : Fin 5) (s : ℝ) :
    Sm (fun Y W => B'.dMtilde s Y W * B'.basis i s Y W) :=
  (SpAux.sm_dMtilde B' s).mul (FMAux.sm_basis B' i s)

include Wt in
/-- If `0 ≤ s` and `B.Sibling B'`, then `fun Y W => B'.dMtilde s Y W * B'.basis i s Y W` has
locally uniform polynomial velocity bounds on its derivatives. -/
theorem locPoly_dMt_basis {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s)
    (i : Fin 5) : FMAux.LocPoly (fun Y W => B'.dMtilde s Y W * B'.basis i s Y W) := by
  refine FMAux.locPoly_of_gauss B' Wt s (w := fun X => B'.Cs s X * (bracket X)⁻¹)
    (((SpAux.contDiff_Cs B' s).continuous).mul
      (continuous_bracket.inv₀ fun X => (bracket_pos X).ne')) fun a => ?_
  obtain ⟨K, -, hK⟩ := B.dMt_basis_gauss Wt i a
  exact ⟨K, 2 * a.abs + 5, fun X W => (hK B' hB' s hs X W).trans (le_of_eq (by ring))⟩

/-! ### Integration in `X` -/

/-- **Integrating a pointwise bound** `|F(X)|² ≤ K S(X) A(X)`:
`|∫ ⟨X⟩^η F| ≤ K^{1/2} (∫⟨X⟩^η S)^{1/2} (∫⟨X⟩^η A)^{1/2}`. -/
theorem ofReal_abs_integral_le_of_sq (η : ℝ) {F : Vel 3 → ℝ} {S A : Vel 3 → ℝ≥0∞}
    (hS : Measurable S) (hA : Measurable A) {K : ℝ≥0∞}
    (hF : ∀ X, ENNReal.ofReal (F X ^ 2) ≤ K * S X * A X) :
    ENNReal.ofReal |∫ X, bracket X ^ η * F X| ≤ K ^ (1 / 2 : ℝ) *
      ((∫⁻ X, ENNReal.ofReal (bracket X ^ η) * S X) ^ (1 / 2 : ℝ) *
        (∫⁻ X, ENNReal.ofReal (bracket X ^ η) * A X) ^ (1 / 2 : ℝ)) := by
  have hw : Measurable fun X : Vel 3 => ENNReal.ofReal (bracket X ^ η) :=
      measurable_ofReal_bracket η
  rw [← Real.norm_eq_abs, ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hpt : ∀ X : Vel 3, ‖bracket X ^ η * F X‖ₑ ≤ K ^ (1 / 2 : ℝ) *
      ((ENNReal.ofReal (bracket X ^ η) * S X) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (bracket X ^ η) * A X) ^ (1 / 2 : ℝ)) := by
    intro X
    have hJ : 0 ≤ bracket X ^ η := Real.rpow_nonneg (bracket_pos X).le _
    rw [enorm_mul, Real.enorm_eq_ofReal hJ, Real.enorm_eq_ofReal_abs]
    have h1 : ENNReal.ofReal |F X| = ENNReal.ofReal (F X ^ 2) ^ (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq_eq_abs]
    rw [h1]
    calc ENNReal.ofReal (bracket X ^ η) * ENNReal.ofReal (F X ^ 2) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (bracket X ^ η) * (K * S X * A X) ^ (1 / 2 : ℝ) := by
          gcongr; exact hF X
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          set wh := ENNReal.ofReal (bracket X ^ η) ^ (1 / 2 : ℝ) with hwh
          have h2 : ENNReal.ofReal (bracket X ^ η) = wh * wh := by
            rw [hwh, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
          rw [h2]
          ring
  refine (lintegral_mono hpt).trans ?_
  have hm : Measurable fun X => (ENNReal.ofReal (bracket X ^ η) * S X) ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal (bracket X ^ η) * A X) ^ (1 / 2 : ℝ) :=
    ((hw.mul hS).pow_const _).mul ((hw.mul hA).pow_const _)
  rw [lintegral_const_mul _ hm]
  gcongr
  exact ENNReal.lintegral_mul_norm_pow_le (hw.mul hS).aemeasurable (hw.mul hA).aemeasurable
    (by norm_num) (by norm_num) (by norm_num)

/-- If `0 ≤ x`, then `ENNReal.ofReal x ^ (1 / 2 : ℝ)` equals the nonnegative extended-real value
of `√x`. -/
theorem ofReal_rpow_half {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal x ^ (1 / 2 : ℝ) = ENNReal.ofReal (√x) := by
  rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.sqrt_eq_rpow]

/-- **Summed interpolation**: `Σ_{q ∈ T} ∫⟨X⟩^η ∫ Λ^θ |D_q g|² ≤ #T C^θ N^{1−θ} L^θ`, with `N`, `L`
the sums of `‖D_q g‖²_{Y_η}`, `‖D_q g‖²_{Y_{Λ,η}}` over `T' ⊇ T`. -/
theorem sum_lintegral_lam_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (B' : Background) (s η : ℝ), 0 ≤ s → ∀ g, IsPhaseRegular η g →
    ∀ T T' : Finset (MI × MI), T ⊆ T' →
    ∑ q ∈ T, ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
        ∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V ^ θ * B'.Dab Wt s q.1 q.2 g X V ^ 2) ≤
      ENNReal.ofReal (T.card * C ^ θ *
        (∑ q ∈ T', (YNormSq η (B'.Dab Wt s q.1 q.2 g)).toReal) ^ (1 - θ) *
        (∑ q ∈ T', (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal) ^ θ) := by
  obtain ⟨C, hC, hI⟩ := lintegral_lam_rpow_le Q
  refine ⟨C, hC, fun B' s η hs g hg T T' hT => ?_⟩
  set N := ∑ q ∈ T', (YNormSq η (B'.Dab Wt s q.1 q.2 g)).toReal
  set L := ∑ q ∈ T', (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hterm : ∀ q ∈ T, ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
      ∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V ^ θ * B'.Dab Wt s q.1 q.2 g X V ^ 2) ≤
      ENNReal.ofReal (C ^ θ * N ^ (1 - θ) * L ^ θ) := by
    intro q hq
    have hgq := B'.isPhaseRegular_Dab Wt hg hs q.1 q.2
    refine (hI B' s η θ h0 h1 _ hgq).trans ?_
    have hY : YNormSq η (B'.Dab Wt s q.1 q.2 g) ≤ ENNReal.ofReal N := by
      rw [← ENNReal.ofReal_toReal (YNormSq_lt_top_ml hgq).ne]
      exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum
        (f := fun q : MI × MI => (YNormSq η (B'.Dab Wt s q.1 q.2 g)).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (hT hq))
    have hLq : B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g) ≤ ENNReal.ofReal L := by
      rw [← ENNReal.ofReal_toReal (B'.YLamNormSq_lt_top_ml Q hgq hs).ne]
      exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum
        (f := fun q : MI × MI => (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (hT hq))
    calc YNormSq η (B'.Dab Wt s q.1 q.2 g) ^ (1 - θ) *
          (ENNReal.ofReal C * B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)) ^ θ
        ≤ ENNReal.ofReal N ^ (1 - θ) * (ENNReal.ofReal C * ENNReal.ofReal L) ^ θ := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul hC.le, ENNReal.ofReal_rpow_of_nonneg hN0 (by linarith),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) h0.le,
            ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hC.le hL0]
          ring_nf
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  ring_nf

end Background

end KineticTheory.Implosion
