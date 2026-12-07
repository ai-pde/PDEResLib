import PDEResearchLib.KineticTheory.Landau.Implosion.CollisionEnergy.L55Coords
import PDEResearchLib.KineticTheory.Landau.Implosion.MicroCollision
import PDEResearchLib.KineticTheory.Landau.Implosion.SliceEmbedding

/-!
# Theorem 8.1 (proof, part 1): coefficients and the weighted embeddings in `X`

Namespace `T81`: the profile bound, the coefficients of the `Yᵏ` norms, single terms and
monotonicity of the `Yᵏ` norms, the weighted Sobolev embeddings in `X` (BCGJVY Lemma B.4, (B.7b)
`sup_Dab_l2_le`, (B.7c) `sup_Dab_sigma_le`).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_le_add_norm_sub bracket_le_one_add bracket_pos contDiff_bracket_rpow
  one_add_norm_le_bracket one_add_norm_rpow_le_bracket one_le_bracket)

variable {γ : ℝ}

/-- The standard orthonormal coordinate basis of velocity space. -/
local notation "𝔟" => EuclideanSpace.basisFun (Fin 3) ℝ

/-! ### Theorem 8.1: the proof

The estimates (8.2a), (8.2b) follow the paper: Lemma 5.5 / `abs_integral_nonlinColl_le` give the
pointwise-in-`X` bound (8.5) (`slice_bound`); the profile bound `⟨X⟩^η C̄_s^{−3} ≲
⟨X⟩^{(η+η₁+η₂+3)/2}` (`profile_bound`) and Hölder in `X` (`lintegral_ofReal_le_mul_sqrt_mul_sqrt`)
reduce each
term to a weighted sup of the lower-order factor, controlled by the embeddings (B.7b), (B.7c)
(`sup_Dab_l2_le`, `sup_Dab_sigma_le`, proved below), and the coefficient
bookkeeping `yCoeff_le_fact'` closes the sums (`low_core`, `high_core`). -/

namespace T81

open Filter KineticTheory.Implosion.PhaseCalc
open scoped ContDiff

variable (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ) (B : Background)
  (Wt : SpatialWeight)

/-- The profile bound `⟨X⟩^η C̄_s^{−3} ≲ ⟨X⟩^{(η + η₁ + η₂ + 3)/2}` for `η + η̄ ≤ η₁ + η₂`. -/
theorem profile_bound {η η₁ η₂ : ℝ} (hsum : η + etaBar B.r ≤ η₁ + η₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s X,
      bracket X ^ η * (B'.Cs s X)⁻¹ ^ 3 ≤ K * bracket X ^ ((η + η₁ + η₂ + 3) / 2) := by
  obtain ⟨c, Kc, hc0, -, hb⟩ := Background.SpAux.Cs_bounds B
  refine ⟨c⁻¹ ^ 3, by positivity, fun B' hB' s X => ?_⟩
  have hJ := bracket_pos X
  have hJ1 := one_le_bracket X
  have hcs := B'.Cs_pos s X
  have h1 := (hb B' hB' s X).1
  have hlow : 0 < c * bracket X ^ (-B.r + 1) := by positivity
  have h2 : (B'.Cs s X)⁻¹ ≤ c⁻¹ * bracket X ^ (B.r - 1) := by
    rw [inv_le_comm₀ hcs (by positivity), mul_inv, inv_inv, ← Real.rpow_neg hJ.le]
    calc c * bracket X ^ (-(B.r - 1)) = c * bracket X ^ (-B.r + 1) := by ring_nf
      _ ≤ _ := h1
  have h3 : (B'.Cs s X)⁻¹ ^ 3 ≤ c⁻¹ ^ 3 * bracket X ^ (3 * (B.r - 1)) := by
    calc (B'.Cs s X)⁻¹ ^ 3 ≤ (c⁻¹ * bracket X ^ (B.r - 1)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h2 3
      _ = c⁻¹ ^ 3 * bracket X ^ (3 * (B.r - 1)) := by
          rw [mul_pow, ← Real.rpow_natCast (bracket X ^ (B.r - 1)), ← Real.rpow_mul hJ.le]
          push_cast; ring_nf
  have h4 : bracket X ^ (η + 3 * (B.r - 1)) ≤ bracket X ^ ((η + η₁ + η₂ + 3) / 2) := by
    refine Real.rpow_le_rpow_of_exponent_le hJ1 ?_
    unfold etaBar at hsum; linarith
  calc bracket X ^ η * (B'.Cs s X)⁻¹ ^ 3 ≤ bracket X ^ η * (c⁻¹ ^ 3 * bracket X ^ (3 * (B.r -
      1))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = c⁻¹ ^ 3 * bracket X ^ (η + 3 * (B.r - 1)) := by rw [Real.rpow_add hJ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-! #### The coefficients of the `Yᵏ` norms -/

/-- Assume `0 < ν`, `ν ≤ 1`, `k' ≤ k`, and `p ∈ miPairs k'`. Then `Background.yCoeff 1 k' p.1 p.2`
is bounded above by `Background.yCoeff ν k p.1 p.2`. -/
theorem yCoeff_one_le {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) {k' k : ℕ} (hk : k' ≤ k)
    {p : MI × MI} (hp : p ∈ miPairs k') :
    Background.yCoeff 1 k' p.1 p.2 ≤ Background.yCoeff ν k p.1 p.2 := by
  rw [PhaseCalc.mem_miPairs] at hp
  unfold Background.yCoeff
  rw [one_zpow, one_mul]
  have h1 : 1 ≤ ν ^ ((p.1.abs + p.2.abs : ℤ) - k) :=
    one_le_zpow_of_nonpos₀ hν hν1 (by omega)
  have h2 : (0 : ℝ) ≤ (p.1.abs.factorial : ℝ) / p.1.fact := by positivity
  nlinarith

/-! #### Single terms and monotonicity of the `Yᵏ` norms -/

/-- Assume `c ≠ ⊤`, `ENNReal.ofReal a * b ≤ c`, and `0 ≤ a`. Then `√a * √b.toReal` is bounded
above by `√c.toReal`. -/
theorem sqrt_toReal_mul_le {a : ℝ} {b c : ℝ≥0∞} (hc : c ≠ ⊤) (h : ENNReal.ofReal a * b ≤ c)
    (ha : 0 ≤ a) : √a * √b.toReal ≤ √c.toReal := by
  have hb : b ≠ ⊤ ∨ a = 0 := by
    by_cases ha0 : a = 0
    · exact Or.inr ha0
    · left; intro hb; rw [hb, ENNReal.mul_top (by simpa using lt_of_le_of_ne ha (Ne.symm ha0))]
        at h; exact hc (top_le_iff.1 h)
  rcases hb with hb | ha0
  · rw [← Real.sqrt_mul ha]
    refine Real.sqrt_le_sqrt ?_
    have := ENNReal.toReal_mono hc h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] at this
  · rw [ha0, Real.sqrt_zero, zero_mul]; exact Real.sqrt_nonneg _

/-- Assume `0 < ν`, `B'.YkLamNormSq (landau γ hγ hc ht) Wt s ν k η g ≠ ⊤`, and `p ∈ miPairs k`.
Then `√(Background.yCoeff ν k p.1 p.2) * √(B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1
p.2 g)).toReal` is bounded above by `B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η g`. -/
theorem sqrt_yC_mul_YLam_le (B' : Background) (s : ℝ) {ν : ℝ} (hν : 0 < ν) (k : ℕ) (η : ℝ)
    (g : PhaseFn) (hfin : B'.YkLamNormSq (landau γ hγ hc ht) Wt s ν k η g ≠ ⊤)
    {p : MI × MI} (hp : p ∈ miPairs k) :
    √(Background.yCoeff ν k p.1 p.2) *
      √(B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 g)).toReal ≤
      B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η g := by
  refine sqrt_toReal_mul_le hfin ?_ (Implosion.Background.yCoeff_nonneg_ml hν k p.1 p.2)
  unfold Background.YkLamNormSq
  exact Finset.single_le_sum (f := fun p : MI × MI => ENNReal.ofReal
    (Background.yCoeff ν k p.1 p.2) * B'.YLamNormSq (landau γ hγ hc ht) s η
      (B'.Dab Wt s p.1 p.2 g)) (fun _ _ => zero_le) hp

/-- Assume `0 < ν`, `B'.YkNormSq Wt s ν k η f ≠ ⊤`, and `p ∈ miPairs k`. Then `√(Background.yCoeff
ν k p.1 p.2) * √(YNormSq η (B'.Dab Wt s p.1 p.2 f)).toReal` is bounded above by `B'.YkNorm Wt s ν
k η f`. -/
theorem sqrt_yC_mul_Y_le (B' : Background) (s : ℝ) {ν : ℝ} (hν : 0 < ν) (k : ℕ) (η : ℝ)
    (f : PhaseFn) (hfin : B'.YkNormSq Wt s ν k η f ≠ ⊤) {p : MI × MI} (hp : p ∈ miPairs k) :
    √(Background.yCoeff ν k p.1 p.2) * √(YNormSq η (B'.Dab Wt s p.1 p.2 f)).toReal ≤
      B'.YkNorm Wt s ν k η f := by
  refine sqrt_toReal_mul_le hfin ?_ (Implosion.Background.yCoeff_nonneg_ml hν k p.1 p.2)
  unfold Background.YkNormSq
  exact Finset.single_le_sum (f := fun p : MI × MI => ENNReal.ofReal
    (Background.yCoeff ν k p.1 p.2) * YNormSq η (B'.Dab Wt s p.1 p.2 f)) (fun _ _ => zero_le) hp

/-- Assume `0 < ν`, `ν ≤ 1`, `k' ≤ k`, and `B'.YkNormSq Wt s ν k η f ≠ ⊤`. Then `B'.YkNorm Wt s 1
k' η f` is bounded above by `B'.YkNorm Wt s ν k η f`. -/
theorem YkNorm_mono (B' : Background) (s : ℝ) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) {k' k : ℕ}
    (hk : k' ≤ k) (η : ℝ) (f : PhaseFn) (hfin : B'.YkNormSq Wt s ν k η f ≠ ⊤) :
    B'.YkNorm Wt s 1 k' η f ≤ B'.YkNorm Wt s ν k η f := by
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin ?_)
  unfold Background.YkNormSq
  calc ∑ p ∈ miPairs k', ENNReal.ofReal (Background.yCoeff 1 k' p.1 p.2) *
        YNormSq η (B'.Dab Wt s p.1 p.2 f)
      ≤ ∑ p ∈ miPairs k', ENNReal.ofReal (Background.yCoeff ν k p.1 p.2) *
        YNormSq η (B'.Dab Wt s p.1 p.2 f) := Finset.sum_le_sum fun p hp =>
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (yCoeff_one_le hν hν1 hk hp)) zero_le
    _ ≤ _ := Finset.sum_le_sum_of_subset (Implosion.Background.FMAux.miPairs_mono hk)

/-- Assume `0 < ν`, `ν ≤ 1`, `k' ≤ k`, and `B'.YkLamNormSq (landau γ hγ hc ht) Wt s ν k η g ≠ ⊤`.
Then `B'.YkLamNorm (landau γ hγ hc ht) Wt s 1 k' η g` is bounded above by `B'.YkLamNorm (landau γ
hγ hc ht) Wt s ν k η g`. -/
theorem YkLamNorm_mono (B' : Background) (s : ℝ) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) {k' k : ℕ}
    (hk : k' ≤ k) (η : ℝ) (g : PhaseFn)
    (hfin : B'.YkLamNormSq (landau γ hγ hc ht) Wt s ν k η g ≠ ⊤) :
    B'.YkLamNorm (landau γ hγ hc ht) Wt s 1 k' η g ≤
      B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η g := by
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin ?_)
  unfold Background.YkLamNormSq
  calc ∑ p ∈ miPairs k', ENNReal.ofReal (Background.yCoeff 1 k' p.1 p.2) *
        B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 g)
      ≤ ∑ p ∈ miPairs k', ENNReal.ofReal (Background.yCoeff ν k p.1 p.2) *
        B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 g) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal (yCoeff_one_le hν hν1 hk hp)) zero_le
    _ ≤ _ := Finset.sum_le_sum_of_subset (Implosion.Background.FMAux.miPairs_mono hk)

/-- `‖·‖_{Y^k_η}` is finite on phase-regular functions (`φ₁ ≲ ⟨X⟩`, `C̄_s ≲ 1`). -/
theorem YkNormSq_lt_top (B : Background) {η : ℝ} {f : PhaseFn} (hf : IsPhaseRegular η f)
    (B' : Background) (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) (ν : ℝ) (k : ℕ) :
    B'.YkNormSq Wt s ν k η f < ⊤ := by
  obtain ⟨cφ, Cφ, hcφ, hφ⟩ := Wt.comparable
  obtain ⟨c0, Kc, hc0, hKc, hb⟩ := Background.SpAux.Cs_bounds B
  unfold Background.YkNormSq
  refine ENNReal.sum_lt_top.2 fun p _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hfin := hf.2 p.1 p.2 0
  set M : ℝ := (|Cφ| ^ p.1.abs * Kc ^ p.2.abs) ^ 2
  refine lt_of_le_of_lt (b := ENNReal.ofReal M * ∫⁻ X, ∫⁻ V, ENNReal.ofReal
    (bracket X ^ (η + 2 * p.1.abs) * bracket V ^ 0 * pdXV p.1 p.2 f X V ^ 2)) ?_
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  unfold YNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun X => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun V => ?_
  have hJ := bracket_pos X
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hJ.le _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hφX : 0 < Wt.φ X := lt_of_lt_of_le (mul_pos hcφ hJ) (hφ X).1
  have h1 : Wt.φ X ≤ |Cφ| * bracket X := (hφ X).2.trans (by gcongr; exact le_abs_self _)
  have h2 : B'.Cs s X ≤ Kc := (hb B' hB' s X).2 hs
  have hc := B'.Cs_pos s X
  have e1 : (Wt.φ X ^ p.1.abs * B'.Cs s X ^ p.2.abs) ^ 2 ≤
      (|Cφ| ^ p.1.abs * Kc ^ p.2.abs) ^ 2 * (bracket X ^ p.1.abs) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc Wt.φ X ^ p.1.abs * B'.Cs s X ^ p.2.abs ≤ (|Cφ| * bracket X) ^ p.1.abs * Kc ^ p.2.abs := by
          gcongr
      _ = _ := by rw [mul_pow]; ring
  have e2 : bracket X ^ η * (bracket X ^ p.1.abs) ^ 2 = bracket X ^ (η + 2 * p.1.abs) := by
    rw [Real.rpow_add hJ, ← pow_mul, ← Real.rpow_natCast]; push_cast; ring_nf
  show bracket X ^ η * (Wt.φ X ^ p.1.abs * B'.Cs s X ^ p.2.abs * pdXV p.1 p.2 f X V) ^ 2 ≤
    M * (bracket X ^ (η + 2 * p.1.abs) * bracket V ^ 0 * pdXV p.1 p.2 f X V ^ 2)
  rw [← e2, pow_zero, mul_one, mul_pow]
  have := sq_nonneg (pdXV p.1 p.2 f X V)
  have hJη : 0 ≤ bracket X ^ η := by positivity
  calc bracket X ^ η * ((Wt.φ X ^ p.1.abs * B'.Cs s X ^ p.2.abs) ^ 2 * pdXV p.1 p.2 f X V ^ 2)
      ≤ bracket X ^ η * (((|Cφ| ^ p.1.abs * Kc ^ p.2.abs) ^ 2 * (bracket X ^ p.1.abs) ^ 2) *
          pdXV p.1 p.2 f X V ^ 2) := by gcongr
    _ = _ := by ring

/-! #### The weighted Sobolev embeddings in `X` (BCGJVY Lemma B.4) -/

/-- **BCGJVY (B.7b)** (weighted Sobolev embedding in `X`, uniformly over siblings and
`s ≥ 0`): `⟨X⟩^{(η+3)/2} ‖D_{α,β} f(X)‖_{L²(V)} ≲ ‖f‖_{Y^{|α|+|β|+3}_η}` (`ν = 1`); the square
root of `SliceEmb.slice_Dab_L2_le`. -/
theorem sup_Dab_l2_le (η : ℝ) (α β : MI) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
    ∀ f, IsPhaseRegular η f → ∀ X,
      bracket X ^ ((η + 3) / 2) * l2Norm (B'.Dab Wt s α β f X) ≤
        K * B'.YkNorm Wt s 1 (α.abs + β.abs + 3) η f := by
  obtain ⟨K, hK0, hK⟩ := SliceEmb.slice_Dab_L2_le B Wt η α β
  refine ⟨√K, Real.sqrt_nonneg _, fun B' hB' s hs f hf X => ?_⟩
  have hfin := YkNormSq_lt_top Wt B hf B' hB' hs 1 (α.abs + β.abs + 3)
  have h := hK B' hB' s hs f hf.1 X
  have hJ := bracket_pos X
  set Y := B'.YkNormSq Wt s 1 (α.abs + β.abs + 3) η f
  have h2 : (l2NormSq (B'.Dab Wt s α β f X)).toReal ≤ K * bracket X ^ (-(η + 3)) * Y.toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have hid : bracket X ^ ((η + 3) / 2) * √(bracket X ^ (-(η + 3))) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.rpow_add hJ]
    ring_nf
    exact Real.rpow_zero _
  unfold l2Norm Background.YkNorm
  calc bracket X ^ ((η + 3) / 2) * √(l2NormSq (B'.Dab Wt s α β f X)).toReal
      ≤ bracket X ^ ((η + 3) / 2) * √(K * bracket X ^ (-(η + 3)) * Y.toReal) := by gcongr
    _ = √K * √Y.toReal * (bracket X ^ ((η + 3) / 2) * √(bracket X ^ (-(η + 3)))) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hK0]; ring
    _ = √K * √Y.toReal := by rw [hid, mul_one]


omit hc ht B Wt in
include hγ in
/-- Measurability of `X ↦ ‖G(X)‖²_σ` for smooth `G` (the integrand is jointly continuous). -/
theorem measurable_sigmaLocSq_slice (B' : Background) (s : ℝ) {G : PhaseFn}
    (hG : Sm G) : Measurable fun X => sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (G X) := by
  have hCc : Continuous fun X => B'.Cs s X := (Background.SpAux.contDiff_Cs B' s).continuous
  have hUc : Continuous B'.Ubar := B'.contDiff_Ubar.continuous
  have hMm : Measurable (maxwellian (d := 3) 1 (0 : Vel 3) (3 / 5 : ℝ)) :=
    continuous_maxwellian.measurable
  have hMi : Integrable fun w : Vel 3 =>
      (1 + ‖w‖) ^ (γ + 2) * maxwellian (d := 3) 1 (0 : Vel 3) (3 / 5 : ℝ) w :=
    integrable_weight_mul_maxwellian (by norm_num) (by linarith)
  set ξ : Vel 3 × Vel 3 → Vel 3 := fun p => B'.Cs s p.1 •
    ∑ k, L55.Dv k G p.1 (B'.Ubar p.1 + B'.Cs s p.1 • p.2) • 𝔟 k with hξdef
  have hgrad : ∀ X v, gradient (fun W => G X (B'.Ubar X + B'.Cs s X • W)) v = ξ (X, v) := by
    intro X v
    have e : (fun W => G X (B'.Ubar X + B'.Cs s X • W)) =
        fun W => G X (B'.Cs s X • W + B'.Ubar X) := funext fun W => by rw [add_comm]
    have h1 := gradient_comp_smul (B'.Cs s X) (fun y => G X (y + B'.Ubar X)) v
    rw [e, h1, gradient_comp_add_right, L55.vec_eq_sum (gradient (G X) _)]
    simp only [hξdef]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [L55.inner_gradient_basis X hG, add_comm]
  have hDc : ∀ k, Continuous (jt (L55.Dv k G)) := fun k => (hG.deriv _).continuous
  have hin : Continuous fun p : Vel 3 × Vel 3 => (p.1, B'.Ubar p.1 + B'.Cs s p.1 • p.2) :=
    continuous_fst.prodMk ((hUc.comp continuous_fst).add
      ((hCc.comp continuous_fst).smul continuous_snd))
  have hξ : Continuous ξ :=
    (hCc.comp continuous_fst).smul (continuous_finsetSum _ fun k _ =>
      ((hDc k).comp hin).smul continuous_const)
  have hA : ∀ η : Vel 3 × Vel 3 → Vel 3, Continuous η →
      Continuous fun p => diffMatrix γ mu p.2 (η p) := by
    intro η hη
    have e : (fun p : Vel 3 × Vel 3 => diffMatrix γ mu p.2 (η p)) = fun p =>
        ∑ j, ⟪EuclideanSpace.basisFun (Fin 3) ℝ j, η p⟫ •
          diffMatrix γ mu p.2 (EuclideanSpace.basisFun (Fin 3) ℝ j) :=
      funext fun p => diffMatrix_eq_sum_basis (by linarith) hMm.aestronglyMeasurable hMi p.2 (η p)
    rw [e]
    refine continuous_finsetSum _ fun j _ => ?_
    have hc : Continuous fun p : Vel 3 × Vel 3 =>
        diffMatrix γ mu p.2 (EuclideanSpace.basisFun (Fin 3) ℝ j) :=
      (contDiff_diffMatrix (by linarith) hMm.aestronglyMeasurable hMi _).continuous.comp
        continuous_snd
    exact ((continuous_const (y := EuclideanSpace.basisFun (Fin 3) ℝ j)).inner (𝕜 := ℝ)
      hη).smul hc
  have hGc : Continuous fun p : Vel 3 × Vel 3 => G p.1 (B'.Ubar p.1 + B'.Cs s p.1 • p.2) :=
    hG.continuous.comp hin
  have hF : Continuous fun p : Vel 3 × Vel 3 => ⟪diffMatrix γ mu p.2 (ξ p), ξ p⟫ +
      kappa2 ^ 2 * ⟪diffMatrix γ mu p.2 p.2, p.2⟫ *
        G p.1 (B'.Ubar p.1 + B'.Cs s p.1 • p.2) ^ 2 :=
    ((hA ξ hξ).inner (𝕜 := ℝ) hξ).add ((continuous_const.mul ((hA _ continuous_snd).inner
      (𝕜 := ℝ) continuous_snd)).mul (hGc.pow 2))
  have hm := hF.measurable.ennreal_ofReal.lintegral_prod_right' (ν := volume)
  unfold sigmaLocSq landauDissNormSq
  refine (hCc.measurable.pow_const _).ennreal_ofReal.mul ?_
  convert hm using 3 with X v
  simp only [hgrad]

/-- If `G` is jointly smooth, then the map `fun X => l2NormSq (G X)` is measurable. -/
theorem measurable_l2NormSq_slice {G : PhaseFn} (hG : Sm G) :
    Measurable fun X => l2NormSq (G X) := by
  unfold l2NormSq
  have : Measurable (Function.uncurry fun X V => ENNReal.ofReal (G X V ^ 2)) :=
    ((hG.continuous.pow 2).measurable).ennreal_ofReal
  exact this.lintegral_prod_right'

/-! #### The weighted embedding (B.7c) -/

omit hc ht B Wt in
include hγ in
/-- The upper half of (5.8) in `ℝ≥0∞`, for every `h`: `‖h‖²_σ ≲ ∫ Λ (h² + c²|∇h|²)`. -/
theorem sigmaLocSq_le_lam : ∃ C : ℝ, 0 < C ∧ ∀ c, 0 < c → ∀ (u : Vel 3) (h : Vel 3 → ℝ),
    sigmaLocSq γ c u h ≤ ENNReal.ofReal C *
      ∫⁻ V, ENNReal.ofReal (LamLoc γ c u V * (h V ^ 2 + c ^ 2 * ‖fderiv ℝ h V‖ ^ 2)) := by
  obtain ⟨C₁, hC₁, hH1⟩ := landauDissNormSq_le_weight hγ
  refine ⟨C₁ * 2 ^ ((γ + 2) / 2), by positivity, fun c hc u h => ?_⟩
  set G : Vel 3 → ℝ≥0∞ := fun V => ENNReal.ofReal (bracket (ringV c u V) ^ (γ + 2) *
    (h V ^ 2 + c ^ 2 * ‖fderiv ℝ h V‖ ^ 2)) with hG
  have h1 : landauDissNormSq γ (fun W => h (u + c • W)) ≤
      ENNReal.ofReal C₁ * (ENNReal.ofReal (2 ^ ((γ + 2) / 2)) * ∫⁻ W, G (u + c • W)) := by
    refine (hH1 _).trans (mul_le_mul_right ?_ _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun W => ?_
    rw [hG]
    simp only []
    rw [← ENNReal.ofReal_mul (by positivity), ringV_add_smul hc.ne', norm_fderiv_comp_affine,
      abs_of_pos hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw := one_add_norm_rpow_le_bracket (p := γ + 2) (by linarith) W
    have h0 : 0 ≤ h (u + c • W) ^ 2 + (c * ‖fderiv ℝ h (u + c • W)‖) ^ 2 := by positivity
    calc (1 + ‖W‖) ^ (γ + 2) * (h (u + c • W) ^ 2 + (c * ‖fderiv ℝ h (u + c • W)‖) ^ 2)
        ≤ (2 ^ ((γ + 2) / 2) * bracket W ^ (γ + 2)) *
          (h (u + c • W) ^ 2 + (c * ‖fderiv ℝ h (u + c • W)‖) ^ 2) :=
          mul_le_mul_of_nonneg_right hw h0
      _ = _ := by ring
  rw [lintegral_comp_add_smul u hc G] at h1
  have e6 : c ^ (γ + 6) = c ^ (γ + 3) * c ^ 3 := by
    rw [show γ + 6 = (γ + 3) + ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add_natCast hc.ne']
  unfold sigmaLocSq
  calc ENNReal.ofReal (c ^ (γ + 6)) * landauDissNormSq γ (fun W => h (u + c • W))
      ≤ ENNReal.ofReal (c ^ (γ + 6)) * (ENNReal.ofReal C₁ * (ENNReal.ofReal (2 ^ ((γ + 2) / 2)) *
          (ENNReal.ofReal ((c ^ 3)⁻¹) * ∫⁻ V, G V))) := mul_le_mul_right h1 _
    _ = ENNReal.ofReal (C₁ * 2 ^ ((γ + 2) / 2)) * (ENNReal.ofReal (c ^ (γ + 3)) * ∫⁻ V, G V) := by
        have hcc : ENNReal.ofReal (c ^ 3) * ENNReal.ofReal ((c ^ 3)⁻¹) = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
            ENNReal.ofReal_one]
        rw [e6, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC₁.le]
        calc _ = ENNReal.ofReal C₁ * ENNReal.ofReal (2 ^ ((γ + 2) / 2)) *
              (ENNReal.ofReal (c ^ (γ + 3)) * ∫⁻ V, G V) *
                (ENNReal.ofReal (c ^ 3) * ENNReal.ofReal ((c ^ 3)⁻¹)) := by ring
          _ = _ := by rw [hcc, mul_one]
    _ = _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine lintegral_congr fun V => ?_
        rw [hG, ← ENNReal.ofReal_mul (by positivity)]
        unfold LamLoc
        ring_nf

omit hc ht B Wt in
include hγ in
/-- The lower half of (5.8): `∫ Λ h² ≲ ‖h‖²_σ` (Schwartz `h`). -/
theorem lam_le_sigmaLocSq : ∃ C : ℝ, 0 < C ∧ ∀ c, 0 < c → ∀ (u : Vel 3) (h : Vel 3 → ℝ),
    IsSchwartzFn h →
      ∫⁻ V, ENNReal.ofReal (LamLoc γ c u V * h V ^ 2) ≤ ENNReal.ofReal C * sigmaLocSq γ c u h := by
  obtain ⟨C, hC, hgain⟩ := landau_gain_le hγ
  refine ⟨C, hC, fun c hc u h hh => ?_⟩
  set G : Vel 3 → ℝ≥0∞ := fun V => ENNReal.ofReal (bracket (ringV c u V) ^ (γ + 2) * h V ^ 2)
    with hG
  have hS : IsSchwartzFn fun W => h (u + c • W) := by
    have h1 := isSchwartzFn_comp_smul (isSchwartzFn_comp_add hh u) hc.ne'
    simpa [add_comm] using h1
  have h1 := hgain _ hS
  have hcv : ∫⁻ W, G (u + c • W) = ∫⁻ W, ENNReal.ofReal (bracket W ^ (γ + 2) * h (u + c • W) ^ 2) :=
      by
    refine lintegral_congr fun W => ?_
    rw [hG]; simp only [ringV_add_smul hc.ne']
  rw [← hcv, lintegral_comp_add_smul u hc G] at h1
  have e6 : c ^ (γ + 6) = c ^ (γ + 3) * c ^ 3 := by
    rw [show γ + 6 = (γ + 3) + ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add_natCast hc.ne']
  have hI : ∫⁻ V, ENNReal.ofReal (LamLoc γ c u V * h V ^ 2) =
      ENNReal.ofReal (c ^ (γ + 3)) * ∫⁻ V, G V := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun V => ?_
    rw [hG, ← ENNReal.ofReal_mul (by positivity)]
    unfold LamLoc
    ring_nf
  have hG3 : ∫⁻ V, G V = ENNReal.ofReal (c ^ 3) * (ENNReal.ofReal ((c ^ 3)⁻¹) * ∫⁻ V, G V) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one, one_mul]
  unfold sigmaLocSq
  rw [hI, hG3]
  calc ENNReal.ofReal (c ^ (γ + 3)) * (ENNReal.ofReal (c ^ 3) *
        (ENNReal.ofReal ((c ^ 3)⁻¹) * ∫⁻ V, G V))
      ≤ ENNReal.ofReal (c ^ (γ + 3)) * (ENNReal.ofReal (c ^ 3) *
          (ENNReal.ofReal C * landauDissNormSq γ fun W => h (u + c • W))) := by gcongr
    _ = _ := by
        rw [e6, ENNReal.ofReal_mul (by positivity)]
        ring

omit hγ hc ht Wt in

omit hγ hc ht Wt in
/-- `C̄_s(X) ≍ C̄_s(X₀)` for `‖X − X₀‖ ≤ ⟨X₀⟩/2`, uniformly over siblings and `s ≥ 0`. -/
theorem Cs_cube : ∃ a : ℝ, 1 ≤ a ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X₀ X : Vel 3,
    ‖X - X₀‖ ≤ bracket X₀ / 2 → B'.Cs s X₀ ≤ a * B'.Cs s X ∧ B'.Cs s X ≤ a * B'.Cs s X₀ := by
  obtain ⟨c, C, hc, h⟩ := B.Cs_comparable
  have hr := B.P.one_lt_r
  refine ⟨max 1 (C * 2 ^ (B.r - 1) / c), le_max_left _ _, fun B' hB s hs X₀ X hX => ?_⟩
  have hJ0 := bracket_pos X₀
  have hJ := bracket_pos X
  have h1 := bracket_le_add_norm_sub X X₀
  have h2 := bracket_le_add_norm_sub X₀ X
  rw [norm_sub_rev] at h2
  have hXX0 : bracket X₀ / 2 ≤ bracket X := by linarith
  have hX0X : bracket X / 2 ≤ bracket X₀ := by linarith
  rw [Implosion.Background.SpAux.sibling_eq B hB]
  set B'' := B.withR0 B'.R0 B'.one_le_R0
  have hR := (h B'.R0 B'.one_le_R0 s hs X₀)
  have hR' := (h B'.R0 B'.one_le_R0 s hs X)
  set R := B''.Rs s ^ (-B.r + 1)
  have hR0 : 0 ≤ R := Real.rpow_nonneg (by
    simp only [B'', Background.Rs, Background.withR0]
    have := B'.one_le_R0; positivity) _
  have hw : ∀ Y Z : Vel 3, bracket Y / 2 ≤ bracket Z →
      bracket Z ^ (-B.r + 1) ≤ 2 ^ (B.r - 1) * bracket Y ^ (-B.r + 1) := by
    intro Y Z hYZ
    have hY := bracket_pos Y
    calc bracket Z ^ (-B.r + 1) ≤ (bracket Y / 2) ^ (-B.r + 1) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hYZ (by linarith)
      _ = 2 ^ (B.r - 1) * bracket Y ^ (-B.r + 1) := by
          rw [Real.div_rpow hY.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
          ring_nf
  have hA : C * 2 ^ (B.r - 1) / c ≤ max 1 (C * 2 ^ (B.r - 1) / c) := le_max_right _ _
  have hp : 1 ≤ (2 : ℝ) ^ (B.r - 1) := Real.one_le_rpow (by norm_num) (by linarith)
  have hC0 : 0 ≤ C := by
    have := hR.1.trans hR.2
    have hw0 : 0 < bracket X₀ ^ (-B.r + 1) + R := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith
  have key : ∀ Y Z : Vel 3, bracket Y / 2 ≤ bracket Z →
      c * (bracket Y ^ (-B.r + 1) + R) ≤ B''.Cs s Y →
      B''.Cs s Z ≤ C * (bracket Z ^ (-B.r + 1) + R) →
      B''.Cs s Z ≤ max 1 (C * 2 ^ (B.r - 1) / c) * B''.Cs s Y := by
    intro Y Z hYZ hlow hup
    have hY := bracket_pos Y
    have hwYZ := hw Y Z hYZ
    have hCY : 0 < B''.Cs s Y := B''.Cs_pos s Y
    calc B''.Cs s Z ≤ C * (bracket Z ^ (-B.r + 1) + R) := hup
      _ ≤ C * (2 ^ (B.r - 1) * (bracket Y ^ (-B.r + 1) + R)) := by
          gcongr
          nlinarith
      _ = C * 2 ^ (B.r - 1) / c * (c * (bracket Y ^ (-B.r + 1) + R)) := by field_simp
      _ ≤ C * 2 ^ (B.r - 1) / c * B''.Cs s Y := by gcongr
      _ ≤ _ := by gcongr
  exact ⟨key X X₀ hX0X hR'.1 hR.2, key X₀ X hXX0 hR.1 hR'.2⟩

omit hc ht Wt in
include hγ in
/-- `Λ(X₀, ·) ≲ Λ(X, ·)` for `‖X − X₀‖ ≤ ⟨X₀⟩/2`, uniformly over siblings and `s ≥ 0`. -/
theorem lam_cube : ∃ CΛ : ℝ, 0 ≤ CΛ ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X₀ X V : Vel 3,
    ‖X - X₀‖ ≤ bracket X₀ / 2 →
      LamLoc γ (B'.Cs s X₀) (B'.Ubar X₀) V ≤ CΛ * LamLoc γ (B'.Cs s X) (B'.Ubar X) V := by
  obtain ⟨a, ha, hcube⟩ := Cs_cube B
  obtain ⟨KU, hKU, hU⟩ := Background.SpAux.Ubar_le B
  set M := √2 * (1 + a + KU * (a + 1))
  refine ⟨a ^ (γ + 3) * M ^ (γ + 2), by positivity, fun B' hB s hs X₀ X V hX => ?_⟩
  obtain ⟨h1, h2⟩ := hcube B' hB s hs X₀ X hX
  set C₀ := B'.Cs s X₀
  set C₁ := B'.Cs s X
  have hC₀ : 0 < C₀ := B'.Cs_pos s X₀
  have hC₁ : 0 < C₁ := B'.Cs_pos s X
  have hU₀ := hU B' hB s X₀
  have hU₁ := hU B' hB s X
  set w₀ := ringV C₀ (B'.Ubar X₀) V
  set w₁ := ringV C₁ (B'.Ubar X) V
  have hn₀ : ‖w₀‖ = ‖V - B'.Ubar X₀‖ / C₀ := by
    simp [w₀, ringV, norm_smul, abs_of_pos hC₀, div_eq_inv_mul]
  have hn₁ : ‖w₁‖ = ‖V - B'.Ubar X‖ / C₁ := by
    simp [w₁, ringV, norm_smul, abs_of_pos hC₁, div_eq_inv_mul]
  have hjw : bracket w₀ ≤ M * bracket w₁ := by
    have e1 : bracket w₀ ≤ 1 + ‖w₀‖ := bracket_le_one_add w₀
    have e2 : 1 + ‖w₁‖ ≤ √2 * bracket w₁ := one_add_norm_le_bracket w₁
    have e3 : ‖V - B'.Ubar X₀‖ ≤ ‖V - B'.Ubar X‖ + KU * C₁ + KU * C₀ := by
      have := norm_sub_le_norm_sub_add_norm_sub V (B'.Ubar X) (B'.Ubar X₀)
      have := norm_sub_le (B'.Ubar X) (B'.Ubar X₀)
      linarith
    have e4 : ‖w₀‖ ≤ a * ‖w₁‖ + KU * (a + 1) := by
      rw [hn₀, hn₁, div_le_iff₀ hC₀]
      have : ‖V - B'.Ubar X‖ ≤ a * (‖V - B'.Ubar X‖ / C₁) * C₀ := by
        rw [mul_comm a, mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hC₁]
        nlinarith [norm_nonneg (V - B'.Ubar X)]
      nlinarith [norm_nonneg (V - B'.Ubar X)]
    have hw1 := norm_nonneg w₁
    have hs2 : 1 ≤ √2 := by rw [Real.le_sqrt] <;> norm_num
    calc bracket w₀ ≤ 1 + ‖w₀‖ := e1
      _ ≤ (1 + a + KU * (a + 1)) * (1 + ‖w₁‖) := by
          nlinarith [mul_nonneg (mul_nonneg hKU (by linarith : (0 : ℝ) ≤ a + 1)) hw1]
      _ ≤ (1 + a + KU * (a + 1)) * (√2 * bracket w₁) := by gcongr
      _ = M * bracket w₁ := by ring
  unfold LamLoc
  have hJ₀ := bracket_pos w₀
  calc C₀ ^ (γ + 3) * bracket w₀ ^ (γ + 2) ≤ (a * C₁) ^ (γ + 3) * (M * bracket w₁) ^ (γ + 2) := by
        gcongr
    _ = _ := by
        rw [Real.mul_rpow (by positivity) hC₁.le, Real.mul_rpow (by positivity)
          (bracket_pos w₁).le]
        ring

omit hc ht B Wt in
/-- `V ↦ Λ(X, V)` is continuous. -/
theorem continuous_lamLoc_slice (B' : Background) (s : ℝ) (X : Vel 3) :
    Continuous fun V => LamLoc γ (B'.Cs s X) (B'.Ubar X) V := by
  have e : (fun V => LamLoc γ (B'.Cs s X) (B'.Ubar X) V) = fun V =>
      B'.Cs s X ^ (γ + 3) * bracket ((B'.Cs s X)⁻¹ • (V - B'.Ubar X)) ^ (γ + 2) := rfl
  rw [e]
  exact continuous_const.mul ((contDiff_bracket_rpow (γ + 2)).continuous.comp
    (by fun_prop : Continuous fun V : Vel 3 => (B'.Cs s X)⁻¹ • (V - B'.Ubar X)))

include hγ in
/-- One term of (B.7c): `∫ Λ(X₀) |D_{α,β'} g(X₀)|² ≲ ⟨X₀⟩^{−(η+3)} ‖g‖²_{Y^{n+4}_{Λ,η}}` for
`|α| + |β'| ≤ n + 1`. -/
theorem lam_slice_le (η : ℝ) (α β' : MI) (n : ℕ) (hn : α.abs + β'.abs ≤ n + 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g → ∀ X₀,
      ∫⁻ V, ENNReal.ofReal (LamLoc γ (B'.Cs s X₀) (B'.Ubar X₀) V *
          B'.Dab Wt s α β' g X₀ V ^ 2) ≤
        ENNReal.ofReal (K * bracket X₀ ^ (-(η + 3))) *
          B'.YkLamNormSq (landau γ hγ hc ht) Wt s 1 (n + 4) η g := by
  obtain ⟨CE, hCE0, hCE⟩ := SliceEmb.se_slice_weighted_le Wt η
  obtain ⟨CΛ, hCΛ0, hCΛ⟩ := lam_cube hγ B
  obtain ⟨CL, hCL, hlow⟩ := lam_le_sigmaLocSq hγ
  have hT : ∀ T : Finset (Fin 3), (SliceEmb.seInd T, (0 : MI)).1.abs +
      (SliceEmb.seInd T, (0 : MI)).2.abs + (α.abs + β'.abs) ≤ n + 4 := fun T => by
    have := Finset.card_le_univ T
    simp only [SliceEmb.seInd_abs, Implosion.Background.FMAux.miabs_zero,
      Fintype.card_fin] at this ⊢
    omega
  choose A hA0 hA using fun T : Finset (Fin 3) =>
    SliceEmb.sq_Dab_Dab_le B Wt α β' (SliceEmb.seInd T, 0) (hT T)
  set At : ℝ := ∑ T : Finset (Fin 3), A T
  have hAt : ∀ T, A T ≤ At := fun T =>
    Finset.single_le_sum (f := A) (fun T _ => hA0 T) (Finset.mem_univ T)
  have hAt0 : 0 ≤ At := Finset.sum_nonneg fun T _ => hA0 T
  have hACL : 0 ≤ At * CL := mul_nonneg hAt0 hCL.le
  refine ⟨CE * CΛ * (At * CL * 8), mul_nonneg (mul_nonneg hCE0 hCΛ0) (by positivity),
    fun B' hB s hs g hg X₀ => ?_⟩
  set L := landau γ hγ hc ht
  set ψ : Vel 3 → Vel 3 → ℝ := fun X V => LamLoc γ (B'.Cs s X) (B'.Ubar X) V with hψ
  have hψ0 : ∀ X V, 0 ≤ ψ X V := fun X V => by
    simp only [hψ, LamLoc]
    exact mul_nonneg (Real.rpow_nonneg (B'.Cs_pos s X).le _)
      (Real.rpow_nonneg (bracket_pos _).le _)
  have hG : PhaseCalc.Sm (B'.Dab Wt s α β' g) := Background.SpAux.contDiff_Dab B' Wt s α β' hg.1
  have h1 := hCE B' s _ hG ψ CΛ hCΛ0 X₀ (continuous_lamLoc_slice B' s X₀)
    (fun X V hX => hCΛ B' hB s hs X₀ X V hX) hψ0
  refine h1.trans ?_
  -- each `T`-term
  have hDq : ∀ q : MI × MI, IsPhaseRegular η (B'.Dab Wt s q.1 q.2 g) := fun q =>
    Background.isPhaseRegular_Dab B' Wt hg hs q.1 q.2
  have hmV : ∀ (q : MI × MI) (X : Vel 3), Measurable fun V =>
      ENNReal.ofReal (ψ X V * B'.Dab Wt s q.1 q.2 g X V ^ 2) := fun q X =>
    (((continuous_lamLoc_slice B' s X).mul
      (((Background.SpAux.continuous_Dab B' Wt s q.1 q.2 hg.1).comp
        (continuous_const.prodMk continuous_id)).pow 2)).measurable).ennreal_ofReal
  have hmX : ∀ q : MI × MI, Measurable fun X => ENNReal.ofReal (bracket X ^ η) *
      sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s q.1 q.2 g X) := fun q =>
    (ENNReal.measurable_ofReal.comp
      ((contDiff_bracket_rpow η).continuous.measurable)).mul
      (T81.measurable_sigmaLocSq_slice hγ B' s (hDq q).1)
  have hsum : ∑ q ∈ miPairs (n + 4), B'.YLamNormSq L s η (B'.Dab Wt s q.1 q.2 g) ≤
      B'.YkLamNormSq L Wt s 1 (n + 4) η g := by
    unfold Background.YkLamNormSq
    refine Finset.sum_le_sum fun q _ => ?_
    calc B'.YLamNormSq L s η (B'.Dab Wt s q.1 q.2 g)
        = 1 * B'.YLamNormSq L s η (B'.Dab Wt s q.1 q.2 g) := (one_mul _).symm
      _ ≤ _ := by
          gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (SliceEmb.se_one_le_yCoeff_one _ q.1 q.2)
  have hterm : ∀ T : Finset (Fin 3), ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal
      (ψ X V * B'.Dab Wt s (SliceEmb.seInd T) 0 (B'.Dab Wt s α β' g) X V ^ 2) ≤
      ENNReal.ofReal (At * CL) * B'.YkLamNormSq L Wt s 1 (n + 4) η g := by
    intro T
    calc ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal
          (ψ X V * B'.Dab Wt s (SliceEmb.seInd T) 0 (B'.Dab Wt s α β' g) X V ^ 2)
        ≤ ∫⁻ X, ENNReal.ofReal (At * CL) * ∑ q ∈ miPairs (n + 4), ENNReal.ofReal (bracket X ^ η) *
            sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s q.1 q.2 g X) := by
          refine lintegral_mono fun X => ?_
          calc ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal
                (ψ X V * B'.Dab Wt s (SliceEmb.seInd T) 0 (B'.Dab Wt s α β' g) X V ^ 2)
              ≤ ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal At * ∑ q ∈ miPairs (n + 4),
                  ∫⁻ V, ENNReal.ofReal (ψ X V * B'.Dab Wt s q.1 q.2 g X V ^ 2)) := by
                refine mul_le_mul_right ?_ _
                rw [← lintegral_finsetSum _ fun q _ => hmV q X,
                  ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                refine lintegral_mono fun V => ?_
                rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => mul_nonneg (hψ0 X V) (sq_nonneg _),
                  ← ENNReal.ofReal_mul hAt0]
                refine ENNReal.ofReal_le_ofReal ?_
                have h := hA T B' hB s hs g hg.1 X V
                have hAT : A T * ∑ q ∈ miPairs (n + 4), B'.Dab Wt s q.1 q.2 g X V ^ 2 ≤
                    At * ∑ q ∈ miPairs (n + 4), B'.Dab Wt s q.1 q.2 g X V ^ 2 :=
                  mul_le_mul_of_nonneg_right (hAt T) (Finset.sum_nonneg fun q _ => sq_nonneg _)
                rw [← Finset.mul_sum]
                calc ψ X V * B'.Dab Wt s (SliceEmb.seInd T) 0 (B'.Dab Wt s α β' g) X V ^ 2
                    ≤ ψ X V * (At * ∑ q ∈ miPairs (n + 4), B'.Dab Wt s q.1 q.2 g X V ^ 2) :=
                      mul_le_mul_of_nonneg_left (h.trans hAT) (hψ0 X V)
                  _ = _ := by ring
            _ ≤ ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal At * ∑ q ∈ miPairs (n + 4),
                  ENNReal.ofReal CL * sigmaLocSq γ (B'.Cs s X) (B'.Ubar X)
                    (B'.Dab Wt s q.1 q.2 g X)) := by
                gcongr with q
                exact hlow _ (B'.Cs_pos s X) _ _ ((hDq q).schwartzFn X)
            _ = _ := by
                rw [ENNReal.ofReal_mul hAt0]
                simp only [Finset.mul_sum]
                refine Finset.sum_congr rfl fun q _ => ?_
                ring
      _ = ENNReal.ofReal (At * CL) * ∑ q ∈ miPairs (n + 4),
            B'.YLamNormSq L s η (B'.Dab Wt s q.1 q.2 g) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum _ fun q _ => hmX q]
          congr 1
      _ ≤ _ := mul_le_mul_right hsum _
  calc ENNReal.ofReal (CE * CΛ * bracket X₀ ^ (-(η + 3))) * ∑ T : Finset (Fin 3),
        ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal
          (ψ X V * B'.Dab Wt s (SliceEmb.seInd T) 0 (B'.Dab Wt s α β' g) X V ^ 2)
      ≤ ENNReal.ofReal (CE * CΛ * bracket X₀ ^ (-(η + 3))) * ∑ _T : Finset (Fin 3),
          ENNReal.ofReal (At * CL) * B'.YkLamNormSq L Wt s 1 (n + 4) η g := by
        gcongr with T
        exact hterm T
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
        congr 1
        have hJ0 := bracket_pos X₀
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
          (mul_nonneg (mul_nonneg hCE0 hCΛ0) (Real.rpow_nonneg hJ0.le _)),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hCE0 hCΛ0)
            (Real.rpow_nonneg hJ0.le _)) (Nat.cast_nonneg _))]
        congr 1
        push_cast
        ring

include hγ in
/-- **BCGJVY (B.7c)**, with (8.6): `⟨X⟩^{(η+3)/2} ‖D_{α,β} g(X)‖_σ ≲ ‖g‖_{Y^{|α|+|β|+4}_{Λ,η}}`
(`ν = 1`). Proof: `‖h‖²_σ ≲ ∫ Λ(h² + |C̄_s∇_V h|²)` (`sigmaLocSq_le_lam`), `C̄_s∂_{Vᵢ}D_{α,β} =
D_{α,β+eᵢ}`, and the weighted embedding `lam_slice_le` (`Λ(X₀, ·) ≲ Λ(X, ·)` on the cube of side
`⟨X₀⟩/4`, `lam_cube`; `∫ Λ h² ≲ ‖h‖²_σ`, `lam_le_sigmaLocSq`). -/
theorem sup_Dab_sigma_le (η : ℝ) (α β : MI) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' →
    ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g → ∀ X,
      bracket X ^ ((η + 3) / 2) * sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s α β g X) ≤
        K * B'.YkLamNorm (landau γ hγ hc ht) Wt s 1 (α.abs + β.abs + 4) η g := by
  set n := α.abs + β.abs with hn
  obtain ⟨CU, hCU, hup⟩ := sigmaLocSq_le_lam hγ
  obtain ⟨K0, hK00, hK0⟩ := lam_slice_le hγ hc ht B Wt η α β n (by omega)
  choose Ki hKi0 hKi using fun i : Fin 3 => lam_slice_le hγ hc ht B Wt η α (β + Pi.single i 1)
    n (by rw [PhaseCalc.abs_add_single]; omega)
  set Kt : ℝ := CU * 3 * (K0 + ∑ i, Ki i)
  have hKt : 0 ≤ Kt := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hKi0 i
    positivity
  refine ⟨√Kt, Real.sqrt_nonneg _, fun B' hB s hs g hg X₀ => ?_⟩
  set L := landau γ hγ hc ht
  have hJ := bracket_pos X₀
  set C₀ := B'.Cs s X₀
  have hC₀ := B'.Cs_pos s X₀
  set Λ₀ : Vel 3 → ℝ := fun V => LamLoc γ C₀ (B'.Ubar X₀) V with hΛ₀
  have hΛ0 : ∀ V, 0 ≤ Λ₀ V := fun V => by
    simp only [hΛ₀, LamLoc]
    exact mul_nonneg (Real.rpow_nonneg hC₀.le _)
      (Real.rpow_nonneg (bracket_pos _).le _)
  have hSm : PhaseCalc.Sm g := hg.1
  have hSmP : ∀ β' : MI, PhaseCalc.Sm (pdXV α β' g) := fun β' => by
    rw [PhaseCalc.pdXV_eq hSm]; exact hSm.ddLs _
  have hdiff : ∀ (β' : MI) (X : Vel 3), Differentiable ℝ (pdXV α β' g X) := fun β' X =>
    ((hSmP β').comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hpdV : ∀ i : Fin 3, pdV i (pdXV α β g) = pdXV α (β + Pi.single i 1) g := by
    intro i
    have h := PhaseCalc.ddL_eV_pdXV hSm [i] α β
    rw [PhaseCalc.pdV_eq (hSmP β)]
    simpa [PhaseCalc.ddL, PhaseCalc.cnt_cons, PhaseCalc.cnt_nil] using h
  -- the pointwise bound on the σ-integrand
  have hpt : ∀ V, Λ₀ V * (B'.Dab Wt s α β g X₀ V ^ 2 +
      C₀ ^ 2 * ‖fderiv ℝ (B'.Dab Wt s α β g X₀) V‖ ^ 2) ≤
      3 * (Λ₀ V * B'.Dab Wt s α β g X₀ V ^ 2 +
        ∑ i : Fin 3, Λ₀ V * B'.Dab Wt s α (β + Pi.single i 1) g X₀ V ^ 2) := by
    intro V
    set A := Wt.φ X₀ ^ α.abs * C₀ ^ β.abs with hA
    have hDab : B'.Dab Wt s α β g X₀ = fun V => A * pdXV α β g X₀ V := rfl
    have hfd : ‖fderiv ℝ (B'.Dab Wt s α β g X₀) V‖ = |A| * ‖fderiv ℝ (pdXV α β g X₀) V‖ := by
      rw [hDab, fderiv_const_mul (hdiff β X₀ V), norm_smul, Real.norm_eq_abs]
    have hN := norm_clm_sq_le (fderiv ℝ (pdXV α β g X₀) V)
    have hPi : ∀ i : Fin 3, fderiv ℝ (pdXV α β g X₀) V (EuclideanSpace.single i 1) =
        pdXV α (β + Pi.single i 1) g X₀ V := fun i => by rw [← hpdV i]; rfl
    simp only [hPi] at hN
    have hDi : ∀ i : Fin 3, B'.Dab Wt s α (β + Pi.single i 1) g X₀ V =
        C₀ * (A * pdXV α (β + Pi.single i 1) g X₀ V) := fun i => by
      simp only [Background.Dab, PhaseCalc.abs_add_single, pow_succ, hA, C₀]; ring
    simp only [hDi]
    rw [hfd, mul_pow, sq_abs]
    have hΛ := hΛ0 V
    have hD0 := sq_nonneg (B'.Dab Wt s α β g X₀ V)
    have e : ∑ i : Fin 3, Λ₀ V * (C₀ * (A * pdXV α (β + Pi.single i 1) g X₀ V)) ^ 2 =
        Λ₀ V * (C₀ ^ 2 * A ^ 2) * ∑ i : Fin 3, pdXV α (β + Pi.single i 1) g X₀ V ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    have hCA : 0 ≤ Λ₀ V * (C₀ ^ 2 * A ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hN hCA]
  -- the squared estimate
  have hm : ∀ β' : MI, Measurable fun V =>
      ENNReal.ofReal (Λ₀ V * B'.Dab Wt s α β' g X₀ V ^ 2) := fun β' =>
    (((continuous_lamLoc_slice B' s X₀).mul
      ((Background.SpAux.continuous_Dab B' Wt s α β' hSm).comp
        (continuous_const.prodMk continuous_id) |>.pow 2)).measurable).ennreal_ofReal
  have hsq : sigmaLocSq γ C₀ (B'.Ubar X₀) (B'.Dab Wt s α β g X₀) ≤
      ENNReal.ofReal (Kt * bracket X₀ ^ (-(η + 3))) * B'.YkLamNormSq L Wt s 1 (n + 4) η g := by
    refine (hup C₀ hC₀ _ _).trans ?_
    calc ENNReal.ofReal CU * ∫⁻ V, ENNReal.ofReal (Λ₀ V * (B'.Dab Wt s α β g X₀ V ^ 2 +
          C₀ ^ 2 * ‖fderiv ℝ (B'.Dab Wt s α β g X₀) V‖ ^ 2))
        ≤ ENNReal.ofReal CU * ∫⁻ V, ENNReal.ofReal 3 *
            (ENNReal.ofReal (Λ₀ V * B'.Dab Wt s α β g X₀ V ^ 2) + ∑ i : Fin 3,
              ENNReal.ofReal (Λ₀ V * B'.Dab Wt s α (β + Pi.single i 1) g X₀ V ^ 2)) := by
          gcongr with V
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hΛ0 V) (sq_nonneg _),
            ← ENNReal.ofReal_add (mul_nonneg (hΛ0 V) (sq_nonneg _))
              (Finset.sum_nonneg fun i _ => mul_nonneg (hΛ0 V) (sq_nonneg _)),
            ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (hpt V)
      _ = ENNReal.ofReal CU * (ENNReal.ofReal 3 * ((∫⁻ V, ENNReal.ofReal
            (Λ₀ V * B'.Dab Wt s α β g X₀ V ^ 2)) + ∑ i : Fin 3, ∫⁻ V,
              ENNReal.ofReal (Λ₀ V * B'.Dab Wt s α (β + Pi.single i 1) g X₀ V ^ 2))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hm β),
            lintegral_finsetSum _ fun i _ => hm _]
      _ ≤ ENNReal.ofReal CU * (ENNReal.ofReal 3 *
            (ENNReal.ofReal (K0 * bracket X₀ ^ (-(η + 3))) * B'.YkLamNormSq L Wt s 1 (n + 4) η g +
              ∑ i : Fin 3, ENNReal.ofReal (Ki i * bracket X₀ ^ (-(η + 3))) *
                B'.YkLamNormSq L Wt s 1 (n + 4) η g)) := by
          gcongr with i
          · exact hK0 B' hB s hs g hg X₀
          · exact hKi i B' hB s hs g hg X₀
      _ = _ := by
          have hJ0 := Real.rpow_nonneg hJ.le (-(η + 3))
          have hk : ∀ i ∈ Finset.univ, 0 ≤ Ki i * bracket X₀ ^ (-(η + 3)) := fun i _ =>
            mul_nonneg (hKi0 i) hJ0
          rw [← Finset.sum_mul, ← add_mul, ← ENNReal.ofReal_sum_of_nonneg hk,
            ← ENNReal.ofReal_add (mul_nonneg hK00 hJ0) (Finset.sum_nonneg hk),
            ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hCU.le,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [← Finset.sum_mul]
          simp only [Kt]
          ring
  -- take square roots
  have hfin := YkLamNormSq_lt_top hγ hc ht Wt hg B' hs 1 (n + 4)
  set Y := B'.YkLamNormSq L Wt s 1 (n + 4) η g
  have h2 : (sigmaLocSq γ C₀ (B'.Ubar X₀) (B'.Dab Wt s α β g X₀)).toReal ≤
      Kt * bracket X₀ ^ (-(η + 3)) * Y.toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) hsq
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have hid : bracket X₀ ^ ((η + 3) / 2) * √(bracket X₀ ^ (-(η + 3))) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.rpow_add hJ]
    ring_nf
    exact Real.rpow_zero _
  unfold sigmaLoc Background.YkLamNorm
  calc bracket X₀ ^ ((η + 3) / 2) * √(sigmaLocSq γ C₀ (B'.Ubar X₀) (B'.Dab Wt s α β g X₀)).toReal
      ≤ bracket X₀ ^ ((η + 3) / 2) * √(Kt * bracket X₀ ^ (-(η + 3)) * Y.toReal) := by gcongr
    _ = √Kt * √Y.toReal * (bracket X₀ ^ ((η + 3) / 2) * √(bracket X₀ ^ (-(η + 3)))) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hKt]; ring
    _ = √Kt * √Y.toReal := by rw [hid, mul_one]

/-! ### Shared helpers (also used by `Lemma65.lean`) -/

/-- `N(f, g)(X, ·) h` is integrable for Schwartz slices. -/
theorem integrable_nonlinColl_mul (B' : Background) (s : ℝ) (X : Vel 3) {f g : PhaseFn}
    {h : Vel 3 → ℝ} (hf : IsSchwartzFn (f X)) (hg : IsSchwartzFn (g X)) (hh : IsSchwartzFn h) :
    Integrable fun V => B'.nonlinColl (landau γ hγ hc ht) s f g X V * h V := by
  have hcs := B'.Cs_pos s X
  have e : (fun V => B'.nonlinColl (landau γ hγ hc ht) s f g X V * h V) =
      fun V => ∑ i, Nloc γ (B'.Cs s X) (B'.Ubar X) i (f X) (g X) V * h V := by
    funext V
    rw [← Finset.sum_mul, ← nonlinLoc_eq_sum hγ hcs (B'.Ubar X) hf hg V]; rfl
  rw [e]
  exact integrable_finsetSum _ fun i _ => integrable_Nloc_mul hγ hcs _ hf hg hh i

omit hγ hc ht B Wt in
/-- Assume `∀ i, b.1 i ≤ p.1 i`, `∀ i, b.2 i ≤ p.2 i`, and `b ≠ p`. Then `b.1.abs + b.2.abs` is
strictly less than `p.1.abs + p.2.abs`. -/
theorem abs_lt_of_ne {b p : MI × MI} (h1 : ∀ i, b.1 i ≤ p.1 i) (h2 : ∀ i, b.2 i ≤ p.2 i)
    (hne : b ≠ p) : b.1.abs + b.2.abs < p.1.abs + p.2.abs := by
  have l1 : b.1.abs ≤ p.1.abs := Finset.sum_le_sum fun i _ => h1 i
  have l2 : b.2.abs ≤ p.2.abs := Finset.sum_le_sum fun i _ => h2 i
  by_contra hc
  have e1 : b.1.abs = p.1.abs := by omega
  have e2 : b.2.abs = p.2.abs := by omega
  have f1 : b.1 = p.1 := funext fun i => by
    have := (Finset.sum_eq_sum_iff_of_le fun i _ => h1 i).1 e1 i (Finset.mem_univ _)
    exact this
  have f2 : b.2 = p.2 := funext fun i => by
    have := (Finset.sum_eq_sum_iff_of_le fun i _ => h2 i).1 e2 i (Finset.mem_univ _)
    exact this
  exact hne (Prod.ext f1 f2)

end T81

end KineticTheory.Landau.Implosion
