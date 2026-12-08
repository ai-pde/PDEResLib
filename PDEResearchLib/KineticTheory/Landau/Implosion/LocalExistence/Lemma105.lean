import PDEResearchLib.KineticTheory.Landau.Implosion.CollisionEnergy.LocalMaxwellian
import PDEResearchLib.KineticTheory.Landau.Implosion.Parameters
import PDEResearchLib.KineticTheory.Landau.Implosion.SliceEmbedding
import PDEResearchLib.KineticTheory.Landau.Implosion.Instance

/-!
# Local well-posedness: Lemma 10.5 and the phase-space embedding

Part of `KineticTheory/Equations/Landau/Implosion/LocalExistence.lean`. Kernel bounds, the weighted
Sobolev embedding in `X` (`lwp_slice_L2_le`), the pointwise embedding in phase space
`phase_pointwise_le`, `diffMatrix_perturb_le` and Lemma 10.5 (`parabolicity`).
-/

open MeasureTheory Real Set Filter Topology
open PDEResLib (bracket bracket_pos)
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

/-! ### Lemma 10.5: parabolicity -/

/-- The norm of `perpProj z w` is bounded above by `2 * ‖w‖`. -/
theorem lwp_norm_perpProj_le (z w : Vel 3) : ‖perpProj z w‖ ≤ 2 * ‖w‖ := by
  by_cases hz : z = 0
  · simp only [perpProj, hz, inner_zero_left, zero_div, smul_zero, sub_zero]
    linarith [norm_nonneg w]
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  unfold perpProj
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖z‖ ^ 2)]
  have h := abs_real_inner_le_norm z w
  have : |⟪z, w⟫| / ‖z‖ ^ 2 * ‖z‖ ≤ ‖w‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- If `0 ≤ γ` and `γ ≤ 2`, then the norm of `kernel γ z w` is bounded above by `2 * ‖w‖ * (1 +
‖z‖ ^ 4)`. -/
theorem lwp_norm_kernel_le {γ : ℝ} (hγ : 0 ≤ γ) (hγ2 : γ ≤ 2) (z w : Vel 3) :
    ‖kernel γ z w‖ ≤ 2 * ‖w‖ * (1 + ‖z‖ ^ 4) := by
  unfold kernel
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have h1 : ‖z‖ ^ (γ + 2) ≤ 1 + ‖z‖ ^ 4 := by
    rcases le_total ‖z‖ 1 with h | h
    · have := Real.rpow_le_one (norm_nonneg z) h (by linarith : (0 : ℝ) ≤ γ + 2)
      nlinarith [pow_nonneg (norm_nonneg z) 4]
    · have := Real.rpow_le_rpow_of_exponent_le h (by linarith : γ + 2 ≤ (4 : ℝ))
      rw [show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      linarith
  have h2 := lwp_norm_perpProj_le z w
  calc ‖z‖ ^ (γ + 2) * ‖perpProj z w‖ ≤ (1 + ‖z‖ ^ 4) * (2 * ‖w‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- `(fun vs : Vel 3 => kernel γ (v - vs) w)` is measurable. -/
theorem lwp_measurable_kernel (γ : ℝ) (v w : Vel 3) :
    Measurable (fun vs : Vel 3 => kernel γ (v - vs) w) := by
  unfold kernel perpProj; fun_prop

/-- Assume `0 ≤ γ`, `γ ≤ 2`, and `f` is a Schwartz function. Then `fun vs => f vs • kernel γ (v -
vs) w` is integrable. -/
theorem lwp_integrable_kernel {γ : ℝ} (hγ : 0 ≤ γ) (hγ2 : γ ≤ 2) {f : Vel 3 → ℝ}
    (hf : IsSchwartzFn f) (v w : Vel 3) :
    Integrable (fun vs => f vs • kernel γ (v - vs) w) := by
  obtain ⟨φ, rfl⟩ := hf
  refine Integrable.mono' (((φ.integrable.norm).const_mul (2 * ‖w‖ * (1 + 8 * ‖v‖ ^ 4))).add
      ((φ.integrable_pow_mul volume 4).const_mul (16 * ‖w‖)))
    (φ.continuous.aestronglyMeasurable.smul (lwp_measurable_kernel γ v w).aestronglyMeasurable)
    (Eventually.of_forall fun vs => ?_)
  rw [norm_smul]
  have hk := lwp_norm_kernel_le hγ hγ2 (v - vs) w
  have h4 : ‖v - vs‖ ^ 4 ≤ 8 * (‖v‖ ^ 4 + ‖vs‖ ^ 4) := by
    have h := norm_sub_le v vs
    have hv := norm_nonneg v; have hvs := norm_nonneg vs
    calc ‖v - vs‖ ^ 4 ≤ (‖v‖ + ‖vs‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h 4
      _ ≤ 8 * (‖v‖ ^ 4 + ‖vs‖ ^ 4) := by
        nlinarith [sq_nonneg (‖v‖ - ‖vs‖), sq_nonneg (‖v‖ + ‖vs‖), mul_nonneg hv hvs,
          sq_nonneg (‖v‖ ^ 2 - ‖vs‖ ^ 2)]
  have hφ := norm_nonneg (φ vs)
  have hw := norm_nonneg w
  calc ‖φ vs‖ * ‖kernel γ (v - vs) w‖ ≤ ‖φ vs‖ * (2 * ‖w‖ * (1 + ‖v - vs‖ ^ 4)) :=
        mul_le_mul_of_nonneg_left hk hφ
    _ ≤ ‖φ vs‖ * (2 * ‖w‖ * (1 + 8 * (‖v‖ ^ 4 + ‖vs‖ ^ 4))) := by gcongr
    _ = 2 * ‖w‖ * (1 + 8 * ‖v‖ ^ 4) * ‖φ vs‖ + 16 * ‖w‖ * (‖vs‖ ^ 4 * ‖φ vs‖) := by ring

/-! ### A weighted Sobolev embedding in `X` (for Lemma 10.5)

The cube argument (`SliceEmb.seE`, `SliceEmb.seInd`, `SliceEmb.se_pointwise_cube`,
`SliceEmb.se_cube_weight`, …) is in `SliceEmbedding.lean`; this file formerly contained an
identical copy with the prefix `lwp`. -/

/-- **Weighted Sobolev embedding in `X`** (with the critical rescaling `⟨X⟩`): for smooth `G`,
`∫ |G(X₀, V)|² dV ≲ ⟨X₀⟩^{−(η+3)} ‖G‖²_{Yᵏ_η}` (`k ≥ 3`, `ν ≤ 1`) (`SliceEmb.se_slice_L2_le`). -/
theorem lwp_slice_L2_le (Wt : SpatialWeight) (η : ℝ) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {k : ℕ} (hk : 3 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (B' : Background) (s : ℝ) (G : PhaseFn),
      PhaseCalc.Sm G → ∀ X₀ : Vel 3,
        ∫⁻ V, ENNReal.ofReal (G X₀ V ^ 2) ≤
          ENNReal.ofReal (C * bracket X₀ ^ (-(η + 3))) * B'.YkNormSq Wt s ν k η G :=
  SliceEmb.se_slice_L2_le Wt η hν hν1 hk

open SliceEmb (seE seE_update seInd seInd_insert seInd_empty seInd_abs se_sq_sum_le
  se_lintegral_affine)

/-- `dd (eᵢ in V)` after `∂^α_X ∂^β_V`. -/
theorem lwp_dd_eV_pdXV {g : PhaseFn} (hg : PhaseCalc.Sm g) (α β : MI) (i : Fin 3) :
    PhaseCalc.dd (PhaseCalc.eV i) (pdXV α β g) = pdXV α (β + Pi.single i 1) g := by
  rw [PhaseCalc.pdXV_eq hg, PhaseCalc.pdXV_eq hg, ← PhaseCalc.ddL_cons,
    PhaseCalc.ddL_perm hg (PhaseCalc.lst_perm_V2 α β i)]

/-- Moving along `Vᵢ` in the rescaled coordinates. -/
theorem lwp_hasDerivAt_PV {G : PhaseFn} (hG : PhaseCalc.Sm G) (β : MI) (X V₀ : Vel 3) (c : ℝ)
    (y : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => pdXV 0 β G X (V₀ + c • seE (Function.update y i s)))
      (c * pdXV 0 (β + Pi.single i 1) G X (V₀ + c • seE (Function.update y i t))) t := by
  have hS : PhaseCalc.Sm (pdXV 0 β G) := by
    rw [PhaseCalc.pdXV_eq hG]; exact hG.ddLs _
  set p : ℝ → Vel 3 × Vel 3 := fun s => (X, V₀ + c • seE (Function.update y i s)) with hp
  have hp' : p = fun s => (X, V₀ + c • seE y + (s - y i) • (c • EuclideanSpace.single i 1)) := by
    funext s; simp only [hp, seE_update, smul_add, smul_comm c (s - y i)]; abel_nf
  have hpd : HasDerivAt p ((0 : Vel 3), (c • EuclideanSpace.single i (1 : ℝ) : Vel 3)) t := by
    rw [hp']
    refine HasDerivAt.prodMk (hasDerivAt_const _ _) ?_
    have h1 : HasDerivAt (fun s : ℝ => (s - y i) • (c • EuclideanSpace.single i (1 : ℝ) : Vel 3))
        ((1 : ℝ) • (c • EuclideanSpace.single i (1 : ℝ) : Vel 3)) t :=
      ((hasDerivAt_id t).sub_const (y i)).smul_const _
    rw [one_smul] at h1
    exact h1.const_add _
  have hd := ((hS.diff (p t)).hasFDerivAt).comp_hasDerivAt t hpd
  have e : fderiv ℝ (PhaseCalc.jt (pdXV 0 β G)) (p t)
      ((0 : Vel 3), (c • EuclideanSpace.single i (1 : ℝ) : Vel 3)) =
      c * pdXV 0 (β + Pi.single i 1) G X (V₀ + c • seE (Function.update y i t)) := by
    have : ((0 : Vel 3), (c • EuclideanSpace.single i (1 : ℝ) : Vel 3)) = c • PhaseCalc.eV i := by
      simp [PhaseCalc.eV]
    rw [this, map_smul, smul_eq_mul, ← lwp_dd_eV_pdXV hG]
    rfl
  rw [e] at hd
  exact hd

/-- **Pointwise bound on a rescaled velocity cube**: `|G(X, V₀)|² ≤ 8 Σ_T ∫_{[0,1]³} c^{2|T|}
|∂^T_V G(X, V₀ + c y)|² dy`. -/
theorem lwp_pointwise_cubeV {G : PhaseFn} (hG : PhaseCalc.Sm G) (X V₀ : Vel 3) (c : ℝ) :
    ‖G X V₀‖ₑ ^ 2 ≤ 8 * ∑ T : Finset (Fin 3), ∫⁻ y in Set.Icc (0 : Fin 3 → ℝ) 1,
      ‖c ^ T.card * pdXV 0 (seInd T) G X (V₀ + c • seE y)‖ₑ ^ 2 := by
  set D : Finset (Fin 3) → (Fin 3 → ℝ) → ℝ :=
    fun T y => c ^ T.card * pdXV 0 (seInd T) G X (V₀ + c • seE y) with hD
  have hS : ∀ β : MI, PhaseCalc.Sm (pdXV 0 β G) := fun β => by
    rw [PhaseCalc.pdXV_eq hG]; exact hG.ddLs _
  have hc : ∀ T, Continuous (D T) := fun T => by
    refine continuous_const.mul ?_
    have h1 : Continuous fun y : Fin 3 → ℝ => (X, V₀ + c • seE y) := by fun_prop
    exact (hS (seInd T)).continuous.comp h1
  have hd : ∀ T i, i ∉ T → ∀ (y : Fin 3 → ℝ) (t : ℝ),
      HasDerivAt (fun s => D T (Function.update y i s)) (D (insert i T) (Function.update y i t))
        t := by
    intro T i hi y t
    have h := (lwp_hasDerivAt_PV hG (seInd T) X V₀ c y i t).const_mul (c ^ T.card)
    simp only [hD, Finset.card_insert_of_notMem hi, seInd_insert hi]
    rw [show c ^ (T.card + 1) * pdXV 0 (seInd T + Pi.single i 1) G X
        (V₀ + c • seE (Function.update y i t)) = c ^ T.card * (c * pdXV 0 (seInd T +
          Pi.single i 1) G X (V₀ + c • seE (Function.update y i t))) by ring]
    exact h
  have h0 := PDEResLib.enorm_le_sum_setLIntegral_Icc_of_family D hc hd 0
  rw [zero_add] at h0
  have hD0 : D ∅ 0 = G X V₀ := by
    simp [hD, seInd_empty, pdXV]
  rw [hD0] at h0
  have hm : ∀ T, Measurable fun y => ‖D T y‖ₑ := fun T => (hc T).measurable.enorm
  calc ‖G X V₀‖ₑ ^ 2 ≤ (∑ T : Finset (Fin 3), ∫⁻ y in Set.Icc (0 : Fin 3 → ℝ) 1,
        ‖D T y‖ₑ) ^ 2 := by gcongr
    _ ≤ (Finset.univ : Finset (Finset (Fin 3))).card * ∑ T : Finset (Fin 3),
        (∫⁻ y in Set.Icc (0 : Fin 3 → ℝ) 1, ‖D T y‖ₑ) ^ 2 := se_sq_sum_le _ _
    _ ≤ 8 * ∑ T : Finset (Fin 3), ∫⁻ y in Set.Icc (0 : Fin 3 → ℝ) 1, ‖D T y‖ₑ ^ 2 := by
        have hcard : ((Finset.univ : Finset (Finset (Fin 3))).card : ℝ≥0∞) = 8 := by
          simp [Finset.card_univ, Fintype.card_finset]
        rw [hcard]
        gcongr with T
        have hvol : (volume.restrict (Set.Icc (0 : Fin 3 → ℝ) 1)) Set.univ ≤ 1 := by
          rw [Measure.restrict_apply_univ, ← zero_add (1 : Fin 3 → ℝ),
            PDEResLib.volume_Icc_add_one]
        have := PDEResLib.lintegral_le_sqrt_lintegral_sq hvol (hm T).aemeasurable
        calc (∫⁻ y in Set.Icc (0 : Fin 3 → ℝ) 1, ‖D T y‖ₑ) ^ 2
            ≤ ((∫⁻ y in Set.Icc (0 : Fin 3 → ℝ) 1, ‖D T y‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
              gcongr
          _ = _ := by
              rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- `‖g‖²_{Y^{k'}_η}` with `ν = 1` is bounded by `‖g‖²_{Y^k_η}` with `ν ≤ 1`, `k' ≤ k`. -/
theorem lwp_YkNormSq_one_le (B' : Background) (Wt : SpatialWeight) (s : ℝ) {ν : ℝ} (hν : 0 < ν)
    (hν1 : ν ≤ 1) {k' k : ℕ} (hk : k' ≤ k) (η : ℝ) (g : PhaseFn) :
    B'.YkNormSq Wt s 1 k' η g ≤ B'.YkNormSq Wt s ν k η g := by
  unfold Background.YkNormSq
  have hsub : miPairs k' ⊆ miPairs k := fun q hq =>
    PhaseCalc.mem_miPairs.2 ((PhaseCalc.mem_miPairs.1 hq).trans hk)
  refine (Finset.sum_le_sum fun q hq => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => bot_le)
  gcongr ?_ * _
  refine ENNReal.ofReal_le_ofReal ?_
  unfold Background.yCoeff
  rw [one_zpow, one_mul]
  have hq' := PhaseCalc.mem_miPairs.1 hq
  exact le_mul_of_one_le_left (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (one_le_zpow_of_nonpos₀ hν hν1 (by omega))

/-- **Weighted Sobolev embedding in phase space** (pointwise, with the critical rescaling
`V ∼ C̄_s(X)`): for `k ≥ 6`, `0 < ν ≤ 1`, `|G(X, V)|² ≲ ⟨X⟩^{−(η+3)} C̄_s(X)^{−3} ‖G‖²_{Yᵏ_η}`,
uniformly over siblings and `s ≥ 0`. From the pointwise bound on the velocity cube
`V + C̄_s(X)[0,1]³` (`lwp_pointwise_cubeV`) and the slice embedding
`‖D_{0,β}G(X)‖²_{L²_V} ≲ ⟨X⟩^{−(η+3)}‖G‖²_{Y^{|β|+3}_η}` (`SliceEmb.slice_Dab_L2_le`). -/
theorem phase_pointwise_le (B : Background) (Wt : SpatialWeight) (η : ℝ) {ν : ℝ} (hν : 0 < ν)
    (hν1 : ν ≤ 1) {k : ℕ} (hk : 6 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
      ∀ G : PhaseFn, PhaseCalc.Sm G → ∀ X V,
        ENNReal.ofReal (G X V ^ 2) ≤
          ENNReal.ofReal (C * bracket X ^ (-(η + 3)) * (B'.Cs s X ^ 3)⁻¹) *
            B'.YkNormSq Wt s ν k η G := by
  choose K hK0 hK using fun T : Finset (Fin 3) => SliceEmb.slice_Dab_L2_le B Wt η 0 (seInd T)
  set Ks := ∑ T, K T with hKs
  have hKs0 : 0 ≤ Ks := Finset.sum_nonneg fun T _ => hK0 T
  refine ⟨8 * 8 * Ks, by positivity, fun B' hB s hs G hG X V₀ => ?_⟩
  set c := B'.Cs s X with hcdef
  have hc := B'.Cs_pos s X
  have hJ := bracket_pos X
  set j := bracket X ^ (-(η + 3)) with hj
  have hj0 : 0 ≤ j := Real.rpow_nonneg hJ.le _
  set Y := B'.YkNormSq Wt s ν k η G with hY
  have h1 := lwp_pointwise_cubeV hG X V₀ c
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] at h1
  refine h1.trans ?_
  have hT : ∀ T : Finset (Fin 3), ∫⁻ y in Set.Icc (0 : Fin 3 → ℝ) 1,
      ‖c ^ T.card * pdXV 0 (seInd T) G X (V₀ + c • seE y)‖ₑ ^ 2 ≤
        ENNReal.ofReal ((c ^ 3)⁻¹ * (Ks * j)) * Y := by
    intro T
    have hD : ∀ V, c ^ T.card * pdXV 0 (seInd T) G X V = B'.Dab Wt s 0 (seInd T) G X V := by
      intro V; simp only [hcdef, Background.Dab, Implosion.Background.FMAux.miabs_zero, pow_zero,
          one_mul, seInd_abs]
    have hcard : (0 : MI).abs + (seInd T).abs + 3 ≤ k := by
      have := Finset.card_le_univ T
      simp only [Implosion.Background.FMAux.miabs_zero, seInd_abs, Fintype.card_fin] at this ⊢
      omega
    calc ∫⁻ y in Set.Icc (0 : Fin 3 → ℝ) 1,
          ‖c ^ T.card * pdXV 0 (seInd T) G X (V₀ + c • seE y)‖ₑ ^ 2
        ≤ ∫⁻ y, ENNReal.ofReal (B'.Dab Wt s 0 (seInd T) G X (V₀ + c • seE y) ^ 2) := by
          refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
          refine lintegral_congr fun y => ?_
          rw [hD, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      _ = ENNReal.ofReal (c ^ 3)⁻¹ * ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s 0 (seInd T) G X V ^ 2) :=
          se_lintegral_affine (fun V => ENNReal.ofReal (B'.Dab Wt s 0 (seInd T) G X V ^ 2)) V₀
            hc
      _ ≤ ENNReal.ofReal (c ^ 3)⁻¹ * (ENNReal.ofReal (K T * j) *
            B'.YkNormSq Wt s 1 ((0 : MI).abs + (seInd T).abs + 3) η G) := by
          gcongr
          exact hK T B' hB s hs G hG X
      _ ≤ ENNReal.ofReal (c ^ 3)⁻¹ * (ENNReal.ofReal (Ks * j) * Y) := by
          gcongr
          · exact Finset.single_le_sum (f := K) (fun T _ => hK0 T) (Finset.mem_univ T)
          · exact lwp_YkNormSq_one_le B' Wt s hν hν1 hcard η G
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hcard : ((Finset.univ : Finset (Finset (Fin 3))).card : ℝ≥0∞) = 8 := by
    simp [Finset.card_univ, Fintype.card_finset]
  calc 8 * ∑ T : Finset (Fin 3), ∫⁻ y in Set.Icc (0 : Fin 3 → ℝ) 1,
        ‖c ^ T.card * pdXV 0 (seInd T) G X (V₀ + c • seE y)‖ₑ ^ 2
      ≤ 8 * ∑ _T : Finset (Fin 3), ENNReal.ofReal ((c ^ 3)⁻¹ * (Ks * j)) * Y := by
        gcongr with T; exact hT T
    _ = ENNReal.ofReal (8 * 8 * Ks * j * (c ^ 3)⁻¹) * Y := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc, ← mul_assoc]
        congr 1
        rw [show (8 : ℝ≥0∞) * 8 = ENNReal.ofReal (8 * 8) by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

/-- `‖G‖²_{Yᵏ_η}` is finite for phase-regular `G` (at times `s ≥ 0`, siblings of `B`). -/
theorem lwp_YkNormSq_lt_top (B : Background) (Wt : SpatialWeight) (ν : ℝ) (k : ℕ) (η : ℝ) :
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ G : PhaseFn, IsPhaseRegular η G →
      B'.YkNormSq Wt s ν k η G < ⊤ := by
  obtain ⟨cb, Kb, hcb, hKb, hb⟩ := Background.SpAux.Cs_bounds B
  obtain ⟨c, Cφ, hc, hφ⟩ := Wt.comparable
  intro B' hB s hs G hG
  unfold Background.YkNormSq
  refine ENNReal.sum_lt_top.2 fun p _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  obtain ⟨α, β⟩ := p
  have hint := hG.2 α β 0
  set M : ℝ := Cφ ^ (2 * α.abs) * Kb ^ (2 * β.abs) with hM
  have hCφ : 0 ≤ Cφ := by
    have h := hφ 0; have := bracket_pos (0 : Vel 3)
    have h1 : c * bracket (0 : Vel 3) ≤ Cφ * bracket (0 : Vel 3) := h.1.trans h.2
    nlinarith
  have hM0 : 0 ≤ M := by positivity
  unfold YNormSq
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := M)) hint)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun X => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun V => ?_
  have hJ := bracket_pos X
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hJ.le _), ← ENNReal.ofReal_mul hM0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hφX : 0 ≤ Wt.φ X := le_trans (by positivity) (hφ X).1
  have hCs := B'.Cs_pos s X
  have h1 : Wt.φ X ^ (2 * α.abs) ≤ Cφ ^ (2 * α.abs) * bracket X ^ (2 * α.abs) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hφX (hφ X).2 _
  have h2 : B'.Cs s X ^ (2 * β.abs) ≤ Kb ^ (2 * β.abs) :=
    pow_le_pow_left₀ hCs.le ((hb B' hB s X).2 hs) _
  have e : bracket X ^ (η + ((2 * α.abs : ℕ) : ℝ)) = bracket X ^ η * bracket X ^ (2 * α.abs) := by
    rw [Real.rpow_add hJ, Real.rpow_natCast]
  simp only [Background.Dab, pow_zero, mul_one]
  push_cast at e ⊢
  rw [e]
  have hP := sq_nonneg (pdXV α β G X V)
  have hJη := Real.rpow_nonneg hJ.le η
  calc bracket X ^ η * (Wt.φ X ^ α.abs * B'.Cs s X ^ β.abs * pdXV α β G X V) ^ 2
      = bracket X ^ η * (Wt.φ X ^ (2 * α.abs) * B'.Cs s X ^ (2 * β.abs)) *
          pdXV α β G X V ^ 2 := by ring
    _ ≤ bracket X ^ η * ((Cφ ^ (2 * α.abs) * bracket X ^ (2 * α.abs)) * Kb ^ (2 * β.abs)) *
          pdXV α β G X V ^ 2 := by gcongr
    _ = _ := by rw [hM]; ring

/-- **The perturbation of the diffusion matrix** (Lemma 5.1, (5.2a)–(5.2b), at the local
Maxwellian, with the Sobolev embedding in `X`): `|⟨A[M₁^{1/2}G]ξ, ξ⟩| ≲ ‖G‖_{Y^{k_L}_{η̄}}
⟨A[M]ξ, ξ⟩`. The factor `C̄_s^{−3}` of (5.2a) is compensated by the critical weight `⟨X⟩^{η̄}`:
`‖G(X, ·)‖_{L²_{⟨V̊⟩^N}} ≲ ⟨X⟩^{−(η̄+3)/2} ‖G‖_{Y^{k_L}_{η̄}} = ⟨X⟩^{−3(r−1)} ‖G‖`. -/
theorem diffMatrix_perturb_le {γ : ℝ} (hγ : 0 ≤ γ) (B : Background) (Wt : SpatialWeight)
    (hadm : Admissible γ B.r) (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ G : PhaseFn,
      IsPhaseRegular (etaBar B.r) G → ∀ X V ξ : Vel 3,
        |⟪diffMatrix γ (fun W => √(B'.M1 s X W) * G X W) V ξ, ξ⟫| ≤
          C * B'.YkNorm Wt s ν kL (etaBar B.r) G * ⟪diffMatrix γ (B'.M s X) V ξ, ξ⟫ := by
  obtain ⟨C₁, hC₁⟩ := diffMatrix_sqrtM1_le hγ 0 le_rfl
  obtain ⟨C₀, hC₀1, hC₀⟩ := diffMatrix_M_comparable hγ
  obtain ⟨cb, Kb, hcb, -, hb⟩ := Background.SpAux.Cs_bounds B
  obtain ⟨Ce, hCe0, hCe⟩ := lwp_slice_L2_le Wt (etaBar B.r) hν hν1 (k := kL) kL_ge.1
  refine ⟨|C₁| * cb⁻¹ ^ 3 * √Ce * C₀, by positivity, fun B' hB s hs G hG X V ξ => ?_⟩
  set c := B'.Cs s X with hc_def
  have hc : 0 < c := B'.Cs_pos s X
  set u := B'.Ubar X
  set J := bracket X with hJdef
  have hJ : 0 < J := bracket_pos X
  set Y := B'.YkNormSq Wt s ν kL (etaBar B.r) G with hYdef
  have hYfin : Y ≠ ⊤ := (lwp_YkNormSq_lt_top B Wt ν kL _ B' hB s hs G hG).ne
  -- (5.2a) and (5.2b)
  have h1 := hC₁ c hc u (G X) (hG.schwartzFn X) V ξ
  have hA : 0 ≤ ⟪diffMatrix γ (B'.M s X) V ξ, ξ⟫ := by
    have hM : IsSchwartzFn (B'.M s X) := B'.isSchwartzFn_M s X
    unfold diffMatrix
    rw [real_inner_comm, ← integral_inner (lwp_integrable_kernel hγ hadm.le_two hM V ξ)]
    refine integral_nonneg fun vs => ?_
    rw [real_inner_smul_right, real_inner_comm]
    have hMn : 0 ≤ B'.M s X vs := by
      rw [B'.M_eq_mu]; exact (maxwellian_pos one_pos (by norm_num) _).le
    exact mul_nonneg hMn (inner_kernel_self_nonneg γ _ ξ)
  have hσ0 : 0 ≤ sigmaForm γ c u V ξ := by
    have h := (hC₀ c hc u V ξ).2
    have e : B'.M s X = Mloc c u := rfl
    rw [← e] at h
    nlinarith
  have hσ : sigmaForm γ c u V ξ ≤ C₀ * ⟪diffMatrix γ (B'.M s X) V ξ, ξ⟫ := by
    have := (hC₀ c hc u V ξ).1
    rw [div_le_iff₀ (by linarith)] at this
    have e : B'.M s X = Mloc c u := rfl
    rw [e]; linarith
  -- the slice norm
  have hw : wL2 0 c u (G X) ≤ √Ce * √(J ^ (-(etaBar B.r + 3))) * B'.YkNorm Wt s ν kL
      (etaBar B.r) G := by
    have hint := hCe B' s G hG.1 X
    have e : wL2 0 c u (G X) = √((∫⁻ V, ENNReal.ofReal (G X V ^ 2)).toReal) := by
      simp [wL2]
    rw [e, Background.YkNorm, ← Real.sqrt_mul hCe0, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYfin) hint
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
    exact h2
  -- `C̄_s^{−3}` against the critical weight
  set t := J ^ (B.r - 1) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hJ _
  have hcinv : c⁻¹ ^ 3 ≤ cb⁻¹ ^ 3 * t ^ 3 := by
    have hlow : cb * t⁻¹ ≤ c := by
      have := (hb B' hB s X).1
      rwa [show -B.r + 1 = -(B.r - 1) by ring, Real.rpow_neg hJ.le] at this
    have : c⁻¹ ≤ cb⁻¹ * t := by
      have h := inv_anti₀ (by positivity) hlow
      rwa [mul_inv, inv_inv] at h
    rw [← mul_pow]; exact pow_le_pow_left₀ (inv_nonneg.2 hc.le) this 3
  have hcrit : t ^ 3 * √(J ^ (-(etaBar B.r + 3))) = 1 := by
    have e : J ^ (-(etaBar B.r + 3)) = ((t ^ 3) ^ 2)⁻¹ := by
      rw [ht, etaBar, show -(-3 + 6 * (B.r - 1) + 3) = (B.r - 1) * (-6 : ℝ) by ring,
        Real.rpow_mul hJ.le, Real.rpow_neg (Real.rpow_nonneg hJ.le _), ← pow_mul]
      norm_num
    rw [e, Real.sqrt_inv, Real.sqrt_sq (by positivity), mul_inv_cancel₀ (by positivity)]
  have hYn : 0 ≤ B'.YkNorm Wt s ν kL (etaBar B.r) G := Real.sqrt_nonneg _
  have e1 : (fun W => √(B'.M1 s X W) * G X W) = fun W => √(M1loc c u W) * G X W := rfl
  rw [e1]
  have hwn : 0 ≤ wL2 0 c u (G X) := Real.sqrt_nonneg _
  calc |⟪diffMatrix γ (fun W => √(M1loc c u W) * G X W) V ξ, ξ⟫|
      ≤ C₁ * c⁻¹ ^ 3 * wL2 0 c u (G X) * sigmaForm γ c u V ξ := h1
    _ ≤ |C₁| * c⁻¹ ^ 3 * wL2 0 c u (G X) * sigmaForm γ c u V ξ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_abs_self C₁) (pow_nonneg (inv_nonneg.2 hc.le) 3)) hwn) hσ0
    _ ≤ |C₁| * (cb⁻¹ ^ 3 * t ^ 3) *
          (√Ce * √(J ^ (-(etaBar B.r + 3))) * B'.YkNorm Wt s ν kL (etaBar B.r) G) *
          (C₀ * ⟪diffMatrix γ (B'.M s X) V ξ, ξ⟫) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hcinv (abs_nonneg _)) hw hwn
          (mul_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg (inv_nonneg.2 hcb.le) 3)
            (pow_nonneg ht0.le 3)))) hσ hσ0
          (mul_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg (inv_nonneg.2 hcb.le) 3)
            (pow_nonneg ht0.le 3)))
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hYn))
    _ = _ := by
        generalize ⟪diffMatrix γ (B'.M s X) V ξ, ξ⟫ = a
        generalize B'.YkNorm Wt s ν kL (etaBar B.r) G = y
        generalize hq : √(J ^ (-(etaBar B.r + 3))) = q at hcrit
        generalize t ^ 3 = t3 at hcrit
        linear_combination (|C₁| * cb⁻¹ ^ 3 * √Ce * C₀ * y * a) * hcrit

/-- **BCGJVY Lemma 10.5** (parabolicity): for `‖G̃‖_{Y^{k_L}_{η̄}} ≤ ζ₀`,
`½ A[M] ⪯ A[M + M₁^{1/2} G̃] ⪯ (3/2) A[M]`. -/
theorem parabolicity {γ : ℝ} (hγ : 0 ≤ γ) (B : Background) (Wt : SpatialWeight)
    (hadm : Admissible γ B.r) (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ ζ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ < 1 ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ G : PhaseFn,
      IsPhaseRegular (etaBar B.r) G → B'.YkNorm Wt s ν kL (etaBar B.r) G ≤ ζ₀ →
      ∀ X V ξ : Vel 3,
        1 / 2 * ⟪diffMatrix γ (B'.M s X) V ξ, ξ⟫ ≤
          ⟪diffMatrix γ (fun W => B'.M s X W + √(B'.M1 s X W) * G X W) V ξ, ξ⟫ ∧
        ⟪diffMatrix γ (fun W => B'.M s X W + √(B'.M1 s X W) * G X W) V ξ, ξ⟫ ≤
          3 / 2 * ⟪diffMatrix γ (B'.M s X) V ξ, ξ⟫ := by
  obtain ⟨C, hC0, hCb⟩ := diffMatrix_perturb_le hγ B Wt hadm ν hν hν1
  have hγ2 := hadm.le_two
  refine ⟨1 / (2 * C + 2), by positivity, by rw [div_lt_one (by positivity)]; linarith,
    fun B' hB s hs G hG hGn X V ξ => ?_⟩
  have hM : IsSchwartzFn (B'.M s X) := B'.isSchwartzFn_M s X
  have hGS : IsSchwartzFn (fun W => √(B'.M1 s X W) * G X W) :=
    B'.isSchwartzFn_sqrtM1_mul s X (hG.schwartzFn X)
  have hadd : diffMatrix γ (fun W => B'.M s X W + √(B'.M1 s X W) * G X W) V ξ =
      diffMatrix γ (B'.M s X) V ξ + diffMatrix γ (fun W => √(B'.M1 s X W) * G X W) V ξ := by
    unfold diffMatrix
    simp_rw [add_smul]
    exact integral_add (lwp_integrable_kernel hγ hγ2 hM V ξ) (lwp_integrable_kernel hγ hγ2 hGS V ξ)
  have ha : 0 ≤ ⟪diffMatrix γ (B'.M s X) V ξ, ξ⟫ := by
    unfold diffMatrix
    rw [real_inner_comm, ← integral_inner (lwp_integrable_kernel hγ hγ2 hM V ξ)]
    refine integral_nonneg fun vs => ?_
    rw [real_inner_smul_right, real_inner_comm]
    have hMn : 0 ≤ B'.M s X vs := by
      rw [B'.M_eq_mu]; exact (maxwellian_pos one_pos (by norm_num) _).le
    exact mul_nonneg hMn (inner_kernel_self_nonneg γ _ ξ)
  have hp := hCb B' hB s hs G hG X V ξ
  have hYn : 0 ≤ B'.YkNorm Wt s ν kL (etaBar B.r) G := Real.sqrt_nonneg _
  have hsmall : C * B'.YkNorm Wt s ν kL (etaBar B.r) G ≤ 1 / 2 := by
    calc C * B'.YkNorm Wt s ν kL (etaBar B.r) G ≤ C * (1 / (2 * C + 2)) :=
          mul_le_mul_of_nonneg_left hGn hC0
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hp' : |⟪diffMatrix γ (fun W => √(B'.M1 s X W) * G X W) V ξ, ξ⟫| ≤
      1 / 2 * ⟪diffMatrix γ (B'.M s X) V ξ, ξ⟫ :=
    hp.trans (mul_le_mul_of_nonneg_right hsmall ha)
  rw [hadd, inner_add_left]
  constructor <;> linarith [abs_le.mp hp']

end Augmented

end KineticTheory.Landau.Implosion

end
