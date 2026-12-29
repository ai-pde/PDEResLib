import PDEResLib.KineticTheory.Landau.Implosion.LocalExistence.Comparison
import PDEResLib.KineticTheory.Implosion.Bootstrap.Theorem92.FixedPoint

/-!
# Local well-posedness: the barrier computation, auxiliary bounds (BCGJVY §10.5)

Part of `KineticTheory/Landau/Implosion/LocalExistence.lean`. The micro-error relative to `M`
(`lwp_errorM_le`), the transport of the barrier (`gaussBarrier_transport_eq`,
`gaussBarrier_transport_coeff_le`), slice bounds and the quadratic form `Σ`.
-/

open PDEResLib (bracket bracket_pos norm_le_bracket one_le_bracket)
open MeasureTheory Real Set Filter Topology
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
open SliceEmb (seE seE_update seInd seInd_insert seInd_empty seInd_abs se_sq_sum_le
  se_lintegral_affine)

/-! ### The barrier computation (BCGJVY §10.5) -/

/-- Bound of the polynomial part of the error by powers of `n` (step in the proof of
`lwp_errorM_le`). -/
private theorem lwp_errorM_le_hpoly (B' : Background) (s : ℝ) (X V : Vel 3) {C : ℝ}
    (hC_def : C = B'.Cs s X) (hC : 0 < C) {U : Vel 3} (hU_def : U = B'.Ubar X) {w : Vel 3}
    (hw_def : w = V - U) {P : ℝ} (hP_def : P = B'.errorC s X - 1 / 3 * div3 B'.Ubar X) {G : Vel 3}
    (hG_def : G = gradient (B'.Cs s) X) {E : Vel 3} (hE_def : E = B'.errorU s X)
    {D : Vel 3 →L[ℝ] Vel 3} (hD_def : D = fderiv ℝ B'.Ubar X) {n : ℝ} (hn_def : n = ‖w‖)
    (hn0 : 0 ≤ n) : |C * (P + B'.cv) * n ^ 2 + ⟪G, w⟫ * n ^ 2 - C * ⟪C • ((3 : ℝ) • G - E), w⟫ - C *
    B'.cv * n ^ 2 + C * ⟪w, D w⟫| ≤ C * |P| * n ^ 2 + ‖G‖ * n ^ 3 + C * C * (3 * ‖G‖ + ‖E‖) * n + C
    * ‖D‖ * n ^ 2 := by
  subst hn_def hD_def hE_def hG_def hP_def hw_def hU_def hC_def
  set C : ℝ := B'.Cs s X with hC_def
  set U : Vel 3 := B'.Ubar X with hU_def
  set w : Vel 3 := V - U with hw_def
  set P : ℝ := B'.errorC s X - 1 / 3 * div3 B'.Ubar X with hP_def
  set G : Vel 3 := gradient (B'.Cs s) X with hG_def
  set E : Vel 3 := B'.errorU s X with hE_def
  set D : Vel 3 →L[ℝ] Vel 3 := fderiv ℝ B'.Ubar X with hD_def
  set n : ℝ := ‖w‖ with hn_def
  have e : C * (P + B'.cv) * n ^ 2 + ⟪G, w⟫ * n ^ 2 -
      C * ⟪C • ((3 : ℝ) • G - E), w⟫ - C * B'.cv * n ^ 2 + C * ⟪w, D w⟫ =
      C * P * n ^ 2 + ⟪G, w⟫ * n ^ 2 - C * C * ⟪(3 : ℝ) • G - E, w⟫ + C * ⟪w, D w⟫ := by
    rw [real_inner_smul_left]; ring
  rw [e]
  have h1 : |⟪G, w⟫| ≤ ‖G‖ * n := abs_real_inner_le_norm _ _
  have h2 : |⟪(3 : ℝ) • G - E, w⟫| ≤ (3 * ‖G‖ + ‖E‖) * n := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  have h3 : |⟪w, D w⟫| ≤ ‖D‖ * n ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := D.le_opNorm w
    calc n * ‖D w‖ ≤ n * (‖D‖ * n) := by gcongr
      _ = _ := by ring
  generalize ⟪G, w⟫ = x1 at h1 ⊢
  generalize ⟪(3 : ℝ) • G - E, w⟫ = x2 at h2 ⊢
  generalize ⟪w, D w⟫ = x3 at h3 ⊢
  have hCC : 0 ≤ C * C := by positivity
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have a3 := abs_le.mp h3
  have aP := abs_le.mp (le_refl |P|)
  have hPa := neg_abs_le P
  have hPb := le_abs_self P
  rw [abs_le]
  have hn2 := pow_nonneg hn0 2
  constructor
  · have := mul_le_mul_of_nonneg_right a1.1 hn2
    have := mul_le_mul_of_nonneg_left a2.2 hCC
    have := mul_le_mul_of_nonneg_left a3.1 hC.le
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPa hC.le) hn2
    have e3 : ‖G‖ * n * n ^ 2 = ‖G‖ * n ^ 3 := by ring
    linarith
  · have := mul_le_mul_of_nonneg_right a1.2 hn2
    have := mul_le_mul_of_nonneg_left a2.1 hCC
    have := mul_le_mul_of_nonneg_left a3.2 hC.le
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPb hC.le) hn2
    have e3 : ‖G‖ * n * n ^ 2 = ‖G‖ * n ^ 3 := by ring
    linarith

/-- **The micro-error relative to `M`** (BCGJVY Lemma C.9, (A.1)):
`|E_M| ≲ ⟨X⟩⁻¹ C̄_s ⟨V̊⟩³ M`, uniformly over siblings and `s ≥ 0`. From the closed form
`errorM_eq_poly`, `Ċ₀ = C̄_s(E_C − ⅓∇·Ū + c̄_v)` (`errorC_formula`), `e = C̄_s(3∇C̄_s − E_U)`
(`errorU_formula`; the `c̄_v` terms cancel), and the profile bounds `|E_C| + |E_U| + |∇Ū| ≲
⟨X⟩^{−r}`, `|∇C̄_s| ≲ C̄_s⟨X⟩⁻¹`, `⟨X⟩^{−r} ≲ ⟨X⟩⁻¹ C̄_s`. -/
theorem lwp_errorM_le (B : Background) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
    ∀ X V, |B'.errorM s X V| ≤
      K * (bracket X ^ (-1 : ℝ) * B'.Cs s X * bracket (B'.Vring s X V) ^ 3) * B'.M s X V := by
  obtain ⟨cb, Kb, hcb, hKb, hb⟩ := Background.SpAux.Cs_bounds B
  obtain ⟨KC, hKC0, hKC⟩ := Background.SpAux.Cs_fderiv_le B
  obtain ⟨KE, hKE⟩ := B.errorC_errorU_deriv_le 0
  obtain ⟨KU, hKU⟩ := B.P.vel_decay 1
  have hr := B.P.one_lt_r
  set KE' := max KE 0
  set KU' := max KU 0
  refine ⟨5 / 3 * ((KE' + 4 * KU') * cb⁻¹ + KC + 3 * KC + KE' * cb⁻¹), by positivity,
    fun B' hB s hs X V ↦ ?_⟩
  have hB' := Background.SpAux.sibling_eq B hB
  set C := B'.Cs s X with hCdef
  have hC : 0 < C := B'.Cs_pos s X
  set U := B'.Ubar X
  set w := V - U with hw
  set J := bracket X with hJdef
  have hJ : 0 < J := bracket_pos X
  set j := bracket (B'.Vring s X V) with hjdef
  have hj1 : 1 ≤ j := one_le_bracket _
  have hwj : ‖w‖ ≤ C * j := by
    have e : w = C • B'.Vring s X V := by
      rw [Background.Vring, smul_smul, mul_inv_cancel₀ hC.ne', one_smul]
    rw [e, norm_smul, Real.norm_of_nonneg hC.le]
    exact mul_le_mul_of_nonneg_left (norm_le_bracket _) hC.le
  -- the profile bounds at `(s, X)`
  have hEC : |B'.errorC s X| ≤ KE' * J ^ (-B.r) ∧ ‖B'.errorU s X‖ ≤ KE' * J ^ (-B.r) := by
    have h := hKE B'.R0 B'.one_le_R0 s hs X
    rw [← hB', norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at h
    have hi : Set.indicator {Y : Vel 3 | B'.Rs s ≤ ‖Y‖} (1 : Vel 3 → ℝ) X ≤ 1 := by
      by_cases hm : X ∈ {Y : Vel 3 | B'.Rs s ≤ ‖Y‖} <;> simp [hm]
    have hi0 : 0 ≤ Set.indicator {Y : Vel 3 | B'.Rs s ≤ ‖Y‖} (1 : Vel 3 → ℝ) X :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hJr : 0 ≤ J ^ (-B.r) := (Real.rpow_pos_of_pos hJ _).le
    have h2 : KE * J ^ (-B.r - ((0 : ℕ) : ℝ)) *
        Set.indicator {Y : Vel 3 | B'.Rs s ≤ ‖Y‖} (1 : Vel 3 → ℝ) X ≤ KE' * J ^ (-B.r) := by
      rw [Nat.cast_zero, sub_zero]
      calc KE * J ^ (-B.r) * Set.indicator {Y : Vel 3 | B'.Rs s ≤ ‖Y‖} (1 : Vel 3 → ℝ) X
          ≤ KE' * J ^ (-B.r) * Set.indicator {Y : Vel 3 | B'.Rs s ≤ ‖Y‖} (1 : Vel 3 → ℝ) X := by
            gcongr; exact le_max_left _ _
        _ ≤ KE' * J ^ (-B.r) * 1 := by gcongr
        _ = _ := mul_one _
    rw [Real.norm_eq_abs] at h
    constructor <;> linarith [norm_nonneg (B'.errorU s X), abs_nonneg (B'.errorC s X)]
  have hDU : ‖fderiv ℝ B'.Ubar X‖ ≤ KU' * J ^ (-B.r) := by
    have hU : B'.Ubar = velField B.P.U := by
      funext Y
      simp [Background.Ubar, FluidEquations.CompressibleEuler.Implosion.ImplodingProfile.vel,
        hB.1]
    have h := hKU X
    rw [hU, ← norm_iteratedFDeriv_one]
    refine h.trans ?_
    have e : -B.P.r + 1 - ((1 : ℕ) : ℝ) = -B.r := by push_cast; simp [Background.r]
    rw [e]
    gcongr
    exact le_max_left _ _
  have hdiv : |div3 B'.Ubar X| ≤ 3 * ‖fderiv ℝ B'.Ubar X‖ := by
    rw [B'.div3_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin 3, |⟪EuclideanSpace.single j (1 : ℝ),
          fderiv ℝ B'.Ubar X (EuclideanSpace.single j (1 : ℝ))⟫|
        ≤ ∑ _j : Fin 3, ‖fderiv ℝ B'.Ubar X‖ := by
          refine Finset.sum_le_sum fun j _ ↦ (abs_real_inner_le_norm _ _).trans ?_
          rw [show ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 by simp, one_mul]
          refine ((fderiv ℝ B'.Ubar X).le_opNorm _).trans ?_
          rw [show ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 by simp, mul_one]
      _ = 3 * ‖fderiv ℝ B'.Ubar X‖ := by simp
  have hgC : ‖gradient (B'.Cs s) X‖ ≤ KC * C * J⁻¹ := by
    rw [gradient, LinearIsometryEquiv.norm_map]; exact hKC B' hB s hs X
  -- `⟨X⟩^{−r} ≤ c⁻¹ ⟨X⟩⁻¹ C̄_s`
  have hJr : J ^ (-B.r) ≤ cb⁻¹ * (J ^ (-1 : ℝ) * C) := by
    have h1 := (hb B' hB s X).1
    have e : J ^ (-B.r) = J ^ (-1 : ℝ) * J ^ (-B.r + 1) := by
      rw [← Real.rpow_add hJ]; ring_nf
    rw [e]
    have hJm : 0 ≤ J ^ (-1 : ℝ) := (Real.rpow_pos_of_pos hJ _).le
    have h2 : J ^ (-B.r + 1) ≤ cb⁻¹ * C := by
      rw [inv_mul_eq_div, le_div_iff₀ hcb]; linarith
    calc J ^ (-1 : ℝ) * J ^ (-B.r + 1) ≤ J ^ (-1 : ℝ) * (cb⁻¹ * C) := by gcongr
      _ = _ := by ring
  -- the closed form
  have hEM := B'.errorM_eq_poly s X V
  have hM : maxwellian (B'.rhoS s X) (B'.Ubar X) (B'.thetaS s X) V = B'.M s X V := rfl
  rw [hM] at hEM
  have hcdot : B'.cdot0 s X = C * (B'.errorC s X - 1 / 3 * div3 B'.Ubar X + B'.cv) := by
    have h := B'.errorC_formula s X
    rw [← hCdef] at h
    rw [h]
    field_simp
    ring
  have heV : B'.eVec X = C • ((3 : ℝ) • gradient (B'.Cs s) X - B'.errorU s X) := by
    rw [B'.errorU_formula, ← hCdef, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hC.ne', one_smul]
  have hS : ∑ j : Fin 3, ⟪EuclideanSpace.single j (1 : ℝ), w⟫ *
      ⟪fderiv ℝ B'.Ubar X (EuclideanSpace.single j (1 : ℝ)), w⟫ =
        ⟪w, fderiv ℝ B'.Ubar X w⟫ := (Background.inner_clm_self _ w).symm
  rw [hcdot, heV, hS, ← hCdef] at hEM
  -- bound the polynomial
  set P := B'.errorC s X - 1 / 3 * div3 B'.Ubar X with hPdef
  have hP : |P| ≤ (KE' + KU') * J ^ (-B.r) := by
    have h1 := abs_sub (B'.errorC s X) (1 / 3 * div3 B'.Ubar X)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at h1
    have h2 := hEC.1
    have h3 : 1 / 3 * |div3 B'.Ubar X| ≤ KU' * J ^ (-B.r) := by linarith
    linarith
  set G := gradient (B'.Cs s) X
  set E := B'.errorU s X
  set D := fderiv ℝ B'.Ubar X
  set n := ‖w‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg w
  have hpoly : |C * (P + B'.cv) * n ^ 2 + ⟪G, w⟫ * n ^ 2 - C * ⟪C • ((3 : ℝ) • G - E), w⟫ - C *
      B'.cv * n ^ 2 + C * ⟪w, D w⟫| ≤ C * |P| * n ^ 2 + ‖G‖ * n ^ 3 + C * C * (3 * ‖G‖ + ‖E‖) * n +
      C * ‖D‖ * n ^ 2 := lwp_errorM_le_hpoly B' s X V rfl hC rfl rfl rfl rfl rfl rfl rfl hn0
  -- assemble
  have hm : J ^ (-1 : ℝ) = J⁻¹ := Real.rpow_neg_one J
  set m := J ^ (-1 : ℝ) with hmdef
  have hm0 : 0 ≤ m := (Real.rpow_pos_of_pos hJ _).le
  set T := m * C * j ^ 3 with hT
  have hT0 : 0 ≤ T := by positivity
  have hJr0 : 0 ≤ J ^ (-B.r) := (Real.rpow_pos_of_pos hJ _).le
  have hcb0 : 0 ≤ cb⁻¹ := (inv_pos.2 hcb).le
  have hj0 : 0 ≤ j := by linarith
  have hj23 : j ^ 2 ≤ j ^ 3 := pow_le_pow_right₀ hj1 (by norm_num)
  have hj13 : j ≤ j ^ 3 := by
    calc j = j ^ 1 := (pow_one j).symm
      _ ≤ j ^ 3 := pow_le_pow_right₀ hj1 (by norm_num)
  have hn2 : n ^ 2 ≤ C ^ 2 * j ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hn0 hwj 2
  have hn3 : n ^ 3 ≤ C ^ 3 * j ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hn0 hwj 3
  have hG' : ‖G‖ ≤ KC * C * m := by rw [hm]; exact hgC
  have hE' : ‖E‖ ≤ KE' * (cb⁻¹ * (m * C)) := hEC.2.trans (by gcongr)
  have hD' : ‖D‖ ≤ KU' * (cb⁻¹ * (m * C)) := hDU.trans (by gcongr)
  have hP' : |P| ≤ (KE' + KU') * (cb⁻¹ * (m * C)) := hP.trans (by gcongr)
  have t1 : C * |P| * n ^ 2 ≤ C ^ 3 * ((KE' + KU') * cb⁻¹) * T := by
    calc C * |P| * n ^ 2 ≤ C * ((KE' + KU') * (cb⁻¹ * (m * C))) * (C ^ 2 * j ^ 2) := by
          gcongr
      _ = C ^ 3 * ((KE' + KU') * cb⁻¹) * (m * C * j ^ 2) := by ring
      _ ≤ _ := by rw [hT]; gcongr
  have t2 : ‖G‖ * n ^ 3 ≤ C ^ 3 * KC * T := by
    calc ‖G‖ * n ^ 3 ≤ (KC * C * m) * (C ^ 3 * j ^ 3) := by gcongr
      _ = _ := by ring
  have t3 : C * C * (3 * ‖G‖ + ‖E‖) * n ≤ C ^ 3 * (3 * KC + KE' * cb⁻¹) * T := by
    calc C * C * (3 * ‖G‖ + ‖E‖) * n ≤
          C * C * (3 * (KC * C * m) + KE' * (cb⁻¹ * (m * C))) * (C * j) := by gcongr
      _ = C ^ 3 * (3 * KC + KE' * cb⁻¹) * (m * C * j) := by ring
      _ ≤ _ := by rw [hT]; gcongr
  have t4 : C * ‖D‖ * n ^ 2 ≤ C ^ 3 * (KU' * cb⁻¹) * T := by
    calc C * ‖D‖ * n ^ 2 ≤ C * (KU' * (cb⁻¹ * (m * C))) * (C ^ 2 * j ^ 2) := by gcongr
      _ = C ^ 3 * (KU' * cb⁻¹) * (m * C * j ^ 2) := by ring
      _ ≤ _ := by rw [hT]; gcongr
  have hKU0 : 0 ≤ KU' := le_max_right _ _
  have hC3 : 0 ≤ C ^ 3 * T := by positivity
  have htot : |C * (P + B'.cv) * n ^ 2 + ⟪G, w⟫ * n ^ 2 -
      C * ⟪C • ((3 : ℝ) • G - E), w⟫ - C * B'.cv * n ^ 2 + C * ⟪w, D w⟫| ≤
      C ^ 3 * ((KE' + 4 * KU') * cb⁻¹ + KC + 3 * KC + KE' * cb⁻¹) * T := by
    refine hpoly.trans ((add_le_add (add_le_add (add_le_add t1 t2) t3) t4).trans ?_)
    have hk : (KE' + KU') * cb⁻¹ + KC + (3 * KC + KE' * cb⁻¹) + KU' * cb⁻¹ ≤
        (KE' + 4 * KU') * cb⁻¹ + KC + 3 * KC + KE' * cb⁻¹ := by
      have := mul_nonneg hKU0 hcb0
      linarith
    calc C ^ 3 * ((KE' + KU') * cb⁻¹) * T + C ^ 3 * KC * T +
          C ^ 3 * (3 * KC + KE' * cb⁻¹) * T + C ^ 3 * (KU' * cb⁻¹) * T
        = C ^ 3 * T * ((KE' + KU') * cb⁻¹ + KC + (3 * KC + KE' * cb⁻¹) + KU' * cb⁻¹) := by ring
      _ ≤ C ^ 3 * T * ((KE' + 4 * KU') * cb⁻¹ + KC + 3 * KC + KE' * cb⁻¹) :=
          mul_le_mul_of_nonneg_left hk hC3
      _ = _ := by ring
  have hMpos : 0 < B'.M s X V := by
    rw [B'.M_eq_mu]; exact maxwellian_pos one_pos (by norm_num) _
  rw [hEM, abs_mul, abs_mul, abs_of_pos hMpos, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 5 / 3), abs_of_pos (by positivity : (0 : ℝ) < C⁻¹ ^ 3)]
  have hCi : C⁻¹ ^ 3 * C ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hC.ne', one_pow]
  have hM0 := hMpos.le
  calc B'.M s X V * (5 / 3 * C⁻¹ ^ 3 * |C * (P + B'.cv) * n ^ 2 + ⟪G, w⟫ * n ^ 2 -
        C * ⟪C • ((3 : ℝ) • G - E), w⟫ - C * B'.cv * n ^ 2 + C * ⟪w, D w⟫|)
      ≤ B'.M s X V * (5 / 3 * C⁻¹ ^ 3 *
          (C ^ 3 * ((KE' + 4 * KU') * cb⁻¹ + KC + 3 * KC + KE' * cb⁻¹) * T)) := by gcongr
    _ = 5 / 3 * ((KE' + 4 * KU') * cb⁻¹ + KC + 3 * KC + KE' * cb⁻¹) * T * B'.M s X V := by
        rw [show 5 / 3 * C⁻¹ ^ 3 * (C ^ 3 * ((KE' + 4 * KU') * cb⁻¹ + KC + 3 * KC +
          KE' * cb⁻¹) * T) = 5 / 3 * (C⁻¹ ^ 3 * C ^ 3) * ((KE' + 4 * KU') * cb⁻¹ + KC +
          3 * KC + KE' * cb⁻¹) * T by ring, hCi]
        ring

/-- **The transport of the barrier** (exact): with `a_X = c̄_x X + V`,
`(∂_s + T)ψ = ψ (−bω ε_s⁻¹ − l ⟪X, a_X⟫/⟨X⟩² + a E_M/M)` (the terms `I₁, I₂, I₃` of BCGJVY
§10.5). -/
theorem gaussBarrier_transport_eq (Q : CollisionOperator) (B' : Background) {ε₀ c b l a : ℝ}
    (hε₀ : 0 < ε₀) (hc : 0 < c) (hb : 0 ≤ b) (hl : 0 ≤ l) (ha : 1 ≤ a)
    (hω : 0 ≤ omega Q.γ B'.r) (s : ℝ) (X V : Vel 3) :
    deriv (fun τ ↦ gaussBarrier Q B' ε₀ c b l a τ X V) s +
        fderiv ℝ (fun Y ↦ gaussBarrier Q B' ε₀ c b l a s Y V) X (B'.cx • X + V) +
        fderiv ℝ (gaussBarrier Q B' ε₀ c b l a s X) V (B'.cv • V) =
      gaussBarrier Q B' ε₀ c b l a s X V * (-(b * omega Q.γ B'.r * (B'.eps Q ε₀ s)⁻¹) -
        l * ⟪X, B'.cx • X + V⟫ / bracket X ^ 2 + a * (B'.errorM s X V / B'.M s X V)) := by
  set om := omega Q.γ B'.r with homdef
  set aX := B'.cx • X + V with haX
  set aV := B'.cv • V with haV
  have hsm := (gaussBarrier_props Q B' hε₀ hc hb hl ha hω).1
  have hdiff : DifferentiableAt ℝ (unc3 (gaussBarrier Q B' ε₀ c b l a)) (s, X, V) :=
    hsm.differentiable (by simp) _
  have hss : deriv (fun τ ↦ gaussBarrier Q B' ε₀ c b l a τ X V) s +
      fderiv ℝ (fun Y ↦ gaussBarrier Q B' ε₀ c b l a s Y V) X aX +
      fderiv ℝ (gaussBarrier Q B' ε₀ c b l a s X) V aV =
      ssDeriv B'.cx B'.cv (gaussBarrier Q B' ε₀ c b l a) s X V := rfl
  rw [hss, ssDeriv_eq_line hdiff]
  -- the factors along the line
  have hMpos : ∀ τ Y W, 0 < B'.M τ Y W := fun τ Y W ↦ by
    rw [B'.M_eq_mu]; exact maxwellian_pos one_pos (by norm_num) _
  set e : ℝ → ℝ := fun t ↦ (B'.eps Q ε₀ (s + t))⁻¹ with he
  have he' : e = fun t ↦ ε₀⁻¹ * Real.exp (om * (s + t)) := by
    funext t
    change (B'.eps Q ε₀ (s + t))⁻¹ = _
    rw [Background.eps, mul_inv, ← Real.exp_neg, neg_neg]
  have hE : HasDerivAt (fun t ↦ Real.exp (b * (ε₀⁻¹ - e t)))
      (Real.exp (b * (ε₀⁻¹ - e 0)) * (b * -(om * e 0))) 0 := by
    have h1 : HasDerivAt e (ε₀⁻¹ * (Real.exp (om * (s + 0)) * om)) 0 := by
      rw [he']
      refine HasDerivAt.const_mul _ ?_
      have := ((hasDerivAt_id (0 : ℝ)).const_add s).const_mul om
      simpa using this.exp
    have h2 : e 0 = ε₀⁻¹ * Real.exp (om * (s + 0)) := by rw [he']
    have := ((h1.const_sub ε₀⁻¹).const_mul b).exp
    convert this using 2
    rw [h2]; ring
  set q : ℝ → ℝ := fun t ↦ 1 + ‖X + t • aX‖ ^ 2 with hq
  have hq0 : ∀ t, 0 < q t := fun t ↦ by positivity
  have hJ : HasDerivAt (fun t : ℝ ↦ bracket (X + t • aX) ^ (-l))
      (2 * ⟪X, aX⟫ / (2 * √(q 0)) * (-l) * √(q 0) ^ (-l - 1)) 0 := by
    have h1 : HasDerivAt q (2 * ⟪X, aX⟫) 0 := by
      have h := (hasDerivAt_line X aX).norm_sq.const_add 1
      have e : (2 : ℝ) * ⟪X + (0 : ℝ) • aX, aX⟫ = 2 * ⟪X, aX⟫ := by simp
      rw [e] at h
      exact h
    have h2 := h1.sqrt (hq0 0).ne'
    have h3 := h2.rpow_const (p := -l) (Or.inl (Real.sqrt_pos.2 (hq0 0)).ne')
    convert h3 using 1
    funext t; simp [hq, bracket]
  have hMl : HasDerivAt (fun t ↦ B'.M (s + t) (X + t • aX) (V + t • aV)) (B'.errorM s X V) 0 := by
    have hd : DifferentiableAt ℝ (unc3 B'.M) (s, X, V) :=
      B'.contDiff_M3.differentiable (by simp) _
    have heq : B'.errorM s X V = ssDeriv B'.cx B'.cv B'.M s X V := rfl
    rw [heq, ssDeriv_eq_line hd]
    have hγl : HasDerivAt (fun t : ℝ ↦ (s + t, X + t • aX, V + t • aV)) (1, aX, aV) 0 :=
      (hasDerivAt_shift s).prodMk ((hasDerivAt_line X aX).prodMk (hasDerivAt_line V aV))
    exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγl (by simp)).differentiableAt.hasDerivAt
  have hm := hMl.rpow_const (p := a) (Or.inr ha)
  have hprod := ((hE.const_mul c).mul hJ).mul hm
  have hfun : (fun t ↦ gaussBarrier Q B' ε₀ c b l a (s + t) (X + t • aX) (V + t • aV)) =
      fun t ↦ c * Real.exp (b * (ε₀⁻¹ - e t)) * bracket (X + t • aX) ^ (-l) *
        B'.M (s + t) (X + t • aX) (V + t • aV) ^ a := by
    funext t; simp [gaussBarrier, he]
  have hprod' : HasDerivAt (fun t ↦ c * Real.exp (b * (ε₀⁻¹ - e t)) * bracket (X + t • aX) ^ (-l) *
      B'.M (s + t) (X + t • aX) (V + t • aV) ^ a) _ 0 := hprod
  rw [hfun, hprod'.deriv]
  -- simplify at `t = 0`
  simp only [Pi.mul_apply, zero_smul, add_zero]
  have hjb : √(q 0) = bracket X := by simp [hq, bracket]
  have he0 : e 0 = (B'.eps Q ε₀ s)⁻¹ := by simp [he]
  rw [hjb, he0]
  have hJp : 0 < bracket X := bracket_pos X
  have hM0 := hMpos s X V
  have hpow1 : B'.M s X V ^ (a - 1) = B'.M s X V ^ a / B'.M s X V := by
    rw [Real.rpow_sub hM0, Real.rpow_one]
  have hpowl : bracket X ^ (-l - 1) = bracket X ^ (-l) / bracket X := by
    rw [Real.rpow_sub hJp, Real.rpow_one]
  rw [hpow1, hpowl]
  simp only [gaussBarrier]
  field_simp
  ring

/-- Assume `0 ≤ x`, `0 ≤ p`, and `p ≤ 1`. Then `x ^ p` is bounded above by `1 + x`. -/
theorem lwp_rpow_le_one_add {x p : ℝ} (hx : 0 ≤ x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    x ^ p ≤ 1 + x := by
  rcases le_or_gt x 1 with h | h
  · have := Real.rpow_le_one hx h hp0; linarith
  · have := Real.rpow_le_rpow_of_exponent_le h.le hp1
    rw [Real.rpow_one] at this; linarith

/-- **The transport coefficients of the barrier are `≲ a(1 + Λ)`** (BCGJVY §10.5, bounds on `I₁`,
`I₃` with Lemma 6.1): `−l⟪X, c̄_x X + V⟫/⟨X⟩² + a E_M/M ≤ K a (1 + Λ)` for `l ≤ 100`, `a ≥ 1`. -/
theorem gaussBarrier_transport_coeff_le (B : Background) (Q : CollisionOperator)
    (hQ : TransportAdmissible Q B.r) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
      ∀ X V : Vel 3, ∀ l ∈ Icc (0 : ℝ) 100, ∀ a, 1 ≤ a →
        -(l * ⟪X, B'.cx • X + V⟫ / bracket X ^ 2) + a * (B'.errorM s X V / B'.M s X V) ≤
          K * a * (1 + B'.Lam Q s X V) := by
  obtain ⟨KE, hKE0, hKE⟩ := lwp_errorM_le B
  obtain ⟨C₂, hC₂⟩ := B.lam_interp_cubic Q hQ
  obtain ⟨C₁, hC₁⟩ := B.lam_interp_linear Q hQ
  have hg3 := hQ.three_lt_gain
  refine ⟨100 + 100 * |C₁| + KE * |C₂|, by positivity, fun B' hB s hs X V l hl a ha ↦ ?_⟩
  set L := B'.Lam Q s X V with hLdef
  have hL0 : 0 ≤ L := B'.Lam_nonneg_ml Q s X V
  have hJ : 0 < bracket X := bracket_pos X
  have hMpos : 0 < B'.M s X V := by
    rw [B'.M_eq_mu]; exact maxwellian_pos one_pos (by norm_num) _
  have hr1 : 1 < B'.r := by
    have : B'.r = B.r := by simp [Background.r, hB.1]
    rw [this]; exact B.P.one_lt_r
  have hcx0 : 0 ≤ B'.cx := by simp only [Background.cx]; positivity
  have hcx1 : B'.cx ≤ 1 := by
    simp only [Background.cx]; rw [div_le_one (by linarith)]; linarith
  -- the spatial weight
  have hXX : ‖X‖ ≤ bracket X := norm_le_bracket X
  have hlin := hC₁ B' hB s hs X V
  have hjm : bracket X ^ (-1 : ℝ) = (bracket X)⁻¹ := Real.rpow_neg_one _
  have hV : ‖V‖ / bracket X ≤ |C₁| * (1 + L) := by
    have h1 : ‖V‖ / bracket X ≤ bracket X ^ (-1 : ℝ) *
        (1 + ‖V‖ + B'.Cs s X * bracket (B'.Vring s X V)) := by
      rw [hjm, div_eq_inv_mul]
      have := B'.Cs_pos s X
      have := (bracket_pos (B'.Vring s X V)).le
      gcongr
      linarith [mul_nonneg (B'.Cs_pos s X).le (bracket_pos (B'.Vring s X V)).le]
    refine h1.trans (hlin.trans ?_)
    calc C₁ * L ^ (1 / 2 : ℝ) ≤ |C₁| * L ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hL0 _)
      _ ≤ _ := by gcongr; exact lwp_rpow_le_one_add hL0 (by norm_num) (by norm_num)
  have hlX : |l * ⟪X, B'.cx • X + V⟫ / bracket X ^ 2| ≤ 100 * (1 + |C₁| * (1 + L)) := by
    have hin : |⟪X, B'.cx • X + V⟫| ≤ bracket X ^ 2 * B'.cx + bracket X * ‖V‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h1 : ‖B'.cx • X + V‖ ≤ B'.cx * ‖X‖ + ‖V‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hcx0]
      calc ‖X‖ * ‖B'.cx • X + V‖ ≤ bracket X * (B'.cx * bracket X + ‖V‖) := by
            gcongr; exact h1.trans (by gcongr)
        _ = _ := by ring
    rw [abs_div, abs_mul, abs_of_nonneg hl.1, abs_of_pos (by positivity : 0 < bracket X ^ 2),
      div_le_iff₀ (by positivity)]
    have hq : |⟪X, B'.cx • X + V⟫| ≤ bracket X ^ 2 * (1 + |C₁| * (1 + L)) := by
      have h3 : bracket X * ‖V‖ ≤ bracket X ^ 2 * (|C₁| * (1 + L)) := by
        have := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ bracket X ^ 2)
        rwa [show bracket X ^ 2 * (‖V‖ / bracket X) = bracket X * ‖V‖ by field_simp] at this
      nlinarith
    calc l * |⟪X, B'.cx • X + V⟫| ≤ 100 * (bracket X ^ 2 * (1 + |C₁| * (1 + L))) :=
          mul_le_mul hl.2 hq (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  -- the micro-error
  have hEM : |B'.errorM s X V / B'.M s X V| ≤ KE * |C₂| * (1 + L) := by
    have h1 := hKE B' hB s hs X V
    obtain ⟨-, h3⟩ := hC₂ B' hB s hs X V
    rw [abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]
    have h4 : C₂ * L ^ (3 / Q.gain) ≤ |C₂| * (1 + L) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hL0 _)).trans
        (mul_le_mul_of_nonneg_left (lwp_rpow_le_one_add hL0 (by positivity)
          (by rw [div_le_one (by linarith)]; linarith)) (abs_nonneg _))
    calc |B'.errorM s X V| ≤ KE * (bracket X ^ (-1 : ℝ) * B'.Cs s X *
          bracket (B'.Vring s X V) ^ 3) * B'.M s X V := h1
      _ ≤ KE * (|C₂| * (1 + L)) * B'.M s X V :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h3.trans h4) hKE0) hMpos.le
      _ = _ := by ring
  have hab := abs_le.mp hlX
  have hab2 := abs_le.mp hEM
  have h1L : 0 ≤ 1 + L := by linarith
  have e1 : a * (B'.errorM s X V / B'.M s X V) ≤ a * (KE * |C₂| * (1 + L)) :=
    mul_le_mul_of_nonneg_left hab2.2 (by linarith)
  have e2 : 100 * (1 + |C₁| * (1 + L)) ≤ a * (100 * (1 + |C₁|) * (1 + L)) := by
    have : 100 * (1 + |C₁| * (1 + L)) ≤ 100 * (1 + |C₁|) * (1 + L) := by
      nlinarith [abs_nonneg C₁]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 100 * (1 + |C₁|)) h1L]
  nlinarith [hab.1]

/-- `ξᵀΣξ ≤ c^{γ+5}⟨V̊⟩^{γ+2}|ξ|²`. -/
theorem lwp_sigmaForm_le {γ : ℝ} (c : ℝ) (hc : 0 ≤ c) (u V ξ : Vel 3) :
    sigmaForm γ c u V ξ ≤ c ^ (γ + 5) * bracket (ringV c u V) ^ (γ + 2) * ‖ξ‖ ^ 2 := by
  have hj : 1 ≤ bracket (ringV c u V) := one_le_bracket _
  have h1 : bracket (ringV c u V) ^ γ ≤ bracket (ringV c u V) ^ (γ + 2) :=
    Real.rpow_le_rpow_of_exponent_le hj (by linarith)
  have hp0 := inner_perpProj_self_nonneg (ringV c u V) ξ
  have hp1 := cmp_inner_perpProj_le (ringV c u V) ξ
  have hc' : 0 ≤ c ^ (γ + 5) := Real.rpow_nonneg hc _
  unfold sigmaForm
  have : bracket (ringV c u V) ^ γ * (‖ξ‖ ^ 2 - ⟪perpProj (ringV c u V) ξ, ξ⟫) ≤
      bracket (ringV c u V) ^ (γ + 2) * (‖ξ‖ ^ 2 - ⟪perpProj (ringV c u V) ξ, ξ⟫) :=
    mul_le_mul_of_nonneg_right h1 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left this hc']

/-- `(V − Ū)ᵀΣ(V − Ū) = c^{γ+7}⟨V̊⟩^γ|V̊|²`. -/
theorem lwp_sigmaForm_radial {γ : ℝ} {c : ℝ} (hc : 0 < c) (u V : Vel 3) :
    sigmaForm γ c u V (V - u) =
      c ^ (γ + 5) * c ^ 2 * (bracket (ringV c u V) ^ γ * ‖ringV c u V‖ ^ 2) := by
  have e : V - u = c • ringV c u V := by
    rw [ringV, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  rw [e, sigmaForm_smul_right]
  simp only [sigmaForm, perpProj_self, inner_zero_left, sub_zero, mul_zero, add_zero]
  ring

end Augmented

end KineticTheory.Landau.Implosion

end
