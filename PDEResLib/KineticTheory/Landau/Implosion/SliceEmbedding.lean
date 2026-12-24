import PDEResLib.KineticTheory.Implosion.Spaces
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.UnitCubeBound
import Mathlib.Algebra.Order.Chebyshev
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket

/-!
# A weighted Sobolev embedding in `X` (BCGJVY (B.7b))

BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981.

The pointwise-in-`X` embedding with the critical rescaling `⟨X⟩`: on the cube of side `⟨X₀⟩/4`
around `X₀`, the one-dimensional fundamental theorem of calculus in each coordinate
(`Toolkit/FunctionSpaces/Sobolev/Embeddings/SobolevInequality/UnitCubeBound.lean`) and the
comparability `φ₁ ≍ ⟨X⟩ ≍ ⟨X₀⟩` give

* `se_slice_L2_le`: `‖G(X₀)‖²_{L²_V} ≲ ⟨X₀⟩^{−(η+3)} ‖G‖²_{Y^k_η}` (`k ≥ 3`, `ν ≤ 1`);
* `YkNormSq_Dab_le`: `‖D_{α,β} f‖²_{Y^m_η} ≲ ‖f‖²_{Y^{|α|+|β|+m}_η}` (`ν = 1`; Corollary C.3,
  `Background.Dab_comp`);
* `slice_Dab_L2_le`: their combination, `‖D_{α,β} f(X₀)‖²_{L²_V} ≲ ⟨X₀⟩^{−(η+3)}
  ‖f‖²_{Y^{|α|+|β|+3}_η}`, uniformly over siblings and `s ≥ 0` — BCGJVY (B.7b), used for
  `T81.sup_Dab_l2_le` in `CollisionEnergy.lean`.

The first part (`seE`, `seInd`, `se_pointwise_cube`, `se_cube_weight`, `se_slice_L2_le`, …) is
also used by `LocalExistence.lean` (`lwp_slice_L2_le`, `lwp_pointwise_cubeV`), which formerly had
its own copy with the prefix `lwp`.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion.SliceEmb

open KineticTheory.Implosion
open PDEResLib (bracket bracket_le_add_norm_sub bracket_pos contDiff_bracket_rpow)

/-! ### A weighted Sobolev embedding in `X` (for Lemma 10.5) -/

open scoped NNReal in
/-- `(Σ aᵢ)² ≤ #s Σ aᵢ²` in `ℝ≥0∞`. -/
theorem se_sq_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  by_cases h : ∃ i ∈ s, f i = ⊤
  · obtain ⟨i, hi, hfi⟩ := h
    have hc : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.2 ⟨i, hi⟩)
    have : ∑ i ∈ s, f i ^ 2 = ⊤ := ENNReal.sum_eq_top.2 ⟨i, hi, by simp [hfi]⟩
    rw [this, ENNReal.mul_top hc]
    exact le_top
  · push Not at h
    have e1 : ∑ i ∈ s, f i = ((∑ i ∈ s, (f i).toNNReal : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.ofNNReal_finsetSum]
      exact Finset.sum_congr rfl fun i hi => (ENNReal.coe_toNNReal (h i hi)).symm
    have e2 : ∑ i ∈ s, f i ^ 2 = ((∑ i ∈ s, (f i).toNNReal ^ 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.ofNNReal_finsetSum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ENNReal.coe_pow, ENNReal.coe_toNNReal (h i hi)]
    rw [e1, e2]
    have := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => (f i).toNNReal)
    exact_mod_cast this

/-- The coordinate isomorphism `ℝ^{Fin 3} → ℝ³`. -/
def seE : (Fin 3 → ℝ) →L[ℝ] Vel 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- `seE y` equals `WithLp.toLp 2 y`. -/
theorem seE_apply (y : Fin 3 → ℝ) : seE y = WithLp.toLp 2 y := rfl

/-- `seE (Pi.single i 1)` equals `EuclideanSpace.single i 1`. -/
theorem seE_single (i : Fin 3) : seE (Pi.single i 1) = EuclideanSpace.single i 1 := by
  ext j; simp [seE_apply]

/-- `seE (Function.update y i s)` equals `seE y + (s - y i) • EuclideanSpace.single i 1`. -/
theorem seE_update (y : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) :
    seE (Function.update y i s) = seE y + (s - y i) • EuclideanSpace.single i 1 := by
  ext j
  simp only [seE_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    Function.update_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · ring

/-- If `y ∈ Icc (0 : Fin 3 → ℝ) 1`, then the norm of `seE y` is bounded above by `2`. -/
theorem norm_seE_le {y : Fin 3 → ℝ} (hy : y ∈ Icc (0 : Fin 3 → ℝ) 1) :
    ‖seE y‖ ≤ 2 := by
  have hb : ∀ i, |y i| ≤ 1 := fun i => by
    have h1 : (0 : ℝ) ≤ y i := hy.1 i
    have h2 : y i ≤ 1 := hy.2 i
    rw [abs_le]; constructor <;> linarith
  rw [EuclideanSpace.norm_eq]
  have : ∑ i, ‖(seE y) i‖ ^ 2 ≤ 4 := by
    simp only [seE_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    nlinarith [sq_abs (y 0), sq_abs (y 1), sq_abs (y 2), hb 0, hb 1, hb 2,
      abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2)]
  calc √(∑ i, ‖(seE y) i‖ ^ 2) ≤ √4 := Real.sqrt_le_sqrt this
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The indicator multi-index of `T ⊆ {0, 1, 2}`. -/
def seInd (T : Finset (Fin 3)) : MI := fun j => if j ∈ T then 1 else 0

/-- `seInd ∅` vanishes. -/
theorem seInd_empty : seInd ∅ = 0 := by funext j; simp [seInd]

/-- If `i` lies outside `T`, then `seInd (insert i T)` equals `seInd T + Pi.single i 1`. -/
theorem seInd_insert {T : Finset (Fin 3)} {i : Fin 3} (hi : i ∉ T) :
    seInd (insert i T) = seInd T + Pi.single i 1 := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [seInd, hi]
  · simp [seInd, hj]

/-- `(seInd T).abs` equals `T.card`. -/
theorem seInd_abs (T : Finset (Fin 3)) : (seInd T).abs = T.card := by
  simp only [MI.abs, seInd]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]

/-- `(seInd T).fact` equals one. -/
theorem seInd_fact (T : Finset (Fin 3)) : (seInd T).fact = 1 := by
  simp only [MI.fact, seInd]
  exact Finset.prod_eq_one fun j _ => by split_ifs <;> rfl

/-- Moving along `Xᵢ` in the rescaled coordinates. -/
theorem se_hasDerivAt_P {G : PhaseFn} (hG : PhaseCalc.Sm G) (α : MI) (X₀ V : Vel 3) (L : ℝ)
    (y : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => pdXV α 0 G (X₀ + L • seE (Function.update y i s)) V)
      (L * pdXV (α + Pi.single i 1) 0 G (X₀ + L • seE (Function.update y i t)) V) t := by
  have hS : PhaseCalc.Sm (pdXV α 0 G) := by
    rw [PhaseCalc.pdXV_eq hG]; exact hG.ddLs _
  set c : ℝ → Vel 3 × Vel 3 := fun s => (X₀ + L • seE (Function.update y i s), V) with hc
  have hc' : c = fun s => (X₀ + L • seE y + (s - y i) • (L • EuclideanSpace.single i 1), V) := by
    funext s; simp only [hc, seE_update, smul_add, smul_comm L (s - y i)]; abel_nf
  have hcd : HasDerivAt c ((L • EuclideanSpace.single i (1 : ℝ) : Vel 3), (0 : Vel 3)) t := by
    rw [hc']
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    have h1 : HasDerivAt (fun s : ℝ => (s - y i) • (L • EuclideanSpace.single i (1 : ℝ) : Vel 3))
        ((1 : ℝ) • (L • EuclideanSpace.single i (1 : ℝ) : Vel 3)) t :=
      ((hasDerivAt_id t).sub_const (y i)).smul_const _
    rw [one_smul] at h1
    exact h1.const_add _
  have hd := ((hS.diff (c t)).hasFDerivAt).comp_hasDerivAt t hcd
  have e : fderiv ℝ (PhaseCalc.jt (pdXV α 0 G)) (c t)
      ((L • EuclideanSpace.single i (1 : ℝ) : Vel 3), (0 : Vel 3)) =
      L * pdXV (α + Pi.single i 1) 0 G (X₀ + L • seE (Function.update y i t)) V := by
    have : ((L • EuclideanSpace.single i (1 : ℝ) : Vel 3), (0 : Vel 3)) = L • PhaseCalc.eX i := by
      simp [PhaseCalc.eX]
    rw [this, map_smul, smul_eq_mul, ← PhaseCalc.dd_eX_pdXV hG]
    rfl
  rw [e] at hd
  exact hd

/-- **Pointwise bound on a rescaled cube**: `|G(X₀, V)|² ≤ 8 Σ_T ∫_{[0,1]³} L^{2|T|}
|∂_T G(X₀ + L y, V)|² dy`. -/
theorem se_pointwise_cube {G : PhaseFn} (hG : PhaseCalc.Sm G) (X₀ V : Vel 3) (L : ℝ) :
    ‖G X₀ V‖ₑ ^ 2 ≤ 8 * ∑ T : Finset (Fin 3), ∫⁻ y in Icc (0 : Fin 3 → ℝ) 1,
      ‖L ^ T.card * pdXV (seInd T) 0 G (X₀ + L • seE y) V‖ₑ ^ 2 := by
  set D : Finset (Fin 3) → (Fin 3 → ℝ) → ℝ :=
    fun T y => L ^ T.card * pdXV (seInd T) 0 G (X₀ + L • seE y) V with hD
  have hS : ∀ α : MI, PhaseCalc.Sm (pdXV α 0 G) := fun α => by
    rw [PhaseCalc.pdXV_eq hG]; exact hG.ddLs _
  have hc : ∀ T, Continuous (D T) := fun T => by
    refine continuous_const.mul ?_
    have h1 : Continuous fun y : Fin 3 → ℝ => (X₀ + L • seE y, V) := by fun_prop
    exact (hS (seInd T)).continuous.comp h1
  have hd : ∀ T i, i ∉ T → ∀ (y : Fin 3 → ℝ) (t : ℝ),
      HasDerivAt (fun s => D T (Function.update y i s)) (D (insert i T) (Function.update y i t))
        t := by
    intro T i hi y t
    have h := (se_hasDerivAt_P hG (seInd T) X₀ V L y i t).const_mul (L ^ T.card)
    simp only [hD, Finset.card_insert_of_notMem hi, seInd_insert hi]
    rw [show L ^ (T.card + 1) * pdXV (seInd T + Pi.single i 1) 0 G
        (X₀ + L • seE (Function.update y i t)) V = L ^ T.card * (L * pdXV (seInd T +
          Pi.single i 1) 0 G (X₀ + L • seE (Function.update y i t)) V) by ring]
    exact h
  have h0 := PDEResLib.enorm_le_sum_setLIntegral_Icc_of_family D hc hd 0
  rw [zero_add] at h0
  have hD0 : D ∅ 0 = G X₀ V := by
    simp [hD, seInd_empty, pdXV]
  rw [hD0] at h0
  have hm : ∀ T, Measurable fun y => ‖D T y‖ₑ := fun T => (hc T).measurable.enorm
  calc ‖G X₀ V‖ₑ ^ 2 ≤ (∑ T : Finset (Fin 3), ∫⁻ y in Icc (0 : Fin 3 → ℝ) 1,
        ‖D T y‖ₑ) ^ 2 := by gcongr
    _ ≤ (Finset.univ : Finset (Finset (Fin 3))).card * ∑ T : Finset (Fin 3),
        (∫⁻ y in Icc (0 : Fin 3 → ℝ) 1, ‖D T y‖ₑ) ^ 2 := se_sq_sum_le _ _
    _ ≤ 8 * ∑ T : Finset (Fin 3), ∫⁻ y in Icc (0 : Fin 3 → ℝ) 1, ‖D T y‖ₑ ^ 2 := by
        have hcard : ((Finset.univ : Finset (Finset (Fin 3))).card : ℝ≥0∞) = 8 := by
          simp [Finset.card_univ, Fintype.card_finset]
        rw [hcard]
        gcongr with T
        have hvol : (volume.restrict (Icc (0 : Fin 3 → ℝ) 1)) univ ≤ 1 := by
          rw [Measure.restrict_apply_univ, ← zero_add (1 : Fin 3 → ℝ),
            PDEResLib.volume_Icc_add_one]
        have := PDEResLib.lintegral_le_sqrt_lintegral_sq hvol (hm T).aemeasurable
        calc (∫⁻ y in Icc (0 : Fin 3 → ℝ) 1, ‖D T y‖ₑ) ^ 2
            ≤ ((∫⁻ y in Icc (0 : Fin 3 → ℝ) 1, ‖D T y‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
              gcongr
          _ = _ := by
              rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- The weight ratio on the rescaled cube. -/
theorem se_cube_weight (Wt : SpatialWeight) {c Cφ : ℝ} (hc : 0 < c)
    (hφ : ∀ X, c * bracket X ≤ Wt.φ X ∧ Wt.φ X ≤ Cφ * bracket X) (η : ℝ) (X₀ : Vel 3)
    {y : Fin 3 → ℝ} (hy : y ∈ Icc (0 : Fin 3 → ℝ) 1) {n : ℕ} (hn : n ≤ 3) :
    (bracket X₀ / 4) ^ (2 * n) ≤ 2 ^ |η| * (1 + (2 * c)⁻¹) ^ 6 * bracket X₀ ^ (-η) *
      (bracket (X₀ + (bracket X₀ / 4) • seE y) ^ η * Wt.φ (X₀ + (bracket X₀ / 4) • seE y) ^ (2 *
          n)) := by
  set L := bracket X₀ / 4 with hL
  set X := X₀ + L • seE y with hX
  have hJ0 := bracket_pos X₀
  have hJ := bracket_pos X
  have hL0 : 0 < L := by positivity
  have hd : ‖X - X₀‖ ≤ bracket X₀ / 2 := by
    rw [hX, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hL0]
    have := norm_seE_le hy
    nlinarith
  have h1 := bracket_le_add_norm_sub X₀ X
  have h2 := bracket_le_add_norm_sub X X₀
  rw [norm_sub_rev] at h1
  have hlow : bracket X₀ / 2 ≤ bracket X := by linarith
  have hup : bracket X ≤ 2 * bracket X₀ := by linarith
  -- the spatial weight
  have hφX : 2 * c * L ≤ Wt.φ X := by
    have := (hφ X).1
    nlinarith
  have hφ0 : 0 ≤ Wt.φ X := le_trans (by positivity) hφX
  have hLφ : L ≤ (1 + (2 * c)⁻¹) * Wt.φ X := by
    have : L ≤ (2 * c)⁻¹ * Wt.φ X := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
    nlinarith
  have hpow : L ^ (2 * n) ≤ (1 + (2 * c)⁻¹) ^ 6 * Wt.φ X ^ (2 * n) := by
    calc L ^ (2 * n) ≤ ((1 + (2 * c)⁻¹) * Wt.φ X) ^ (2 * n) := by gcongr
      _ = (1 + (2 * c)⁻¹) ^ (2 * n) * Wt.φ X ^ (2 * n) := mul_pow _ _ _
      _ ≤ (1 + (2 * c)⁻¹) ^ 6 * Wt.φ X ^ (2 * n) := by
          gcongr
          · exact le_add_of_nonneg_right (by positivity)
          · omega
  -- the power weight
  have hratio : 1 ≤ 2 ^ |η| * (bracket X₀ ^ (-η) * bracket X ^ η) := by
    have e : bracket X₀ ^ (-η) * bracket X ^ η = (bracket X / bracket X₀) ^ η := by
      rw [Real.div_rpow hJ.le hJ0.le, Real.rpow_neg hJ0.le]; ring
    rw [e]
    have hr1 : 1 / 2 ≤ bracket X / bracket X₀ := by rw [le_div_iff₀ hJ0]; linarith
    have hr2 : bracket X / bracket X₀ ≤ 2 := by rw [div_le_iff₀ hJ0]; linarith
    have hrp : 0 < bracket X / bracket X₀ := by positivity
    rcases le_total 0 η with hη | hη
    · have : (1 / 2 : ℝ) ^ η ≤ (bracket X / bracket X₀) ^ η :=
        Real.rpow_le_rpow (by norm_num) hr1 hη
      rw [abs_of_nonneg hη]
      calc (1 : ℝ) = 2 ^ η * (1 / 2) ^ η := by
            rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        _ ≤ _ := by gcongr
    · have : (2 : ℝ) ^ η ≤ (bracket X / bracket X₀) ^ η := Real.rpow_le_rpow_of_nonpos hrp hr2 hη
      rw [abs_of_nonpos hη, Real.rpow_neg (by norm_num)]
      calc (1 : ℝ) = (2 ^ η)⁻¹ * 2 ^ η := by
            rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne']
        _ ≤ _ := by gcongr
  have hφn : 0 ≤ Wt.φ X ^ (2 * n) := pow_nonneg hφ0 _
  calc L ^ (2 * n) ≤ (1 + (2 * c)⁻¹) ^ 6 * Wt.φ X ^ (2 * n) := hpow
    _ ≤ (1 + (2 * c)⁻¹) ^ 6 * Wt.φ X ^ (2 * n) * (2 ^ |η| * (bracket X₀ ^ (-η) * bracket X ^ η)) :=
        le_mul_of_one_le_right (by positivity) hratio
    _ = _ := by ring

/-- Change of variables `y ↦ X₀ + L y` from `ℝ^{Fin 3}` to `ℝ³`. -/
theorem se_lintegral_affine (F : Vel 3 → ℝ≥0∞) (X₀ : Vel 3) {L : ℝ} (hL : 0 < L) :
    ∫⁻ y : Fin 3 → ℝ, F (X₀ + L • seE y) = ENNReal.ofReal (L ^ 3)⁻¹ * ∫⁻ X, F X := by
  have h1 : ∫⁻ y : Fin 3 → ℝ, F (X₀ + L • seE y) = ∫⁻ Z : Vel 3, F (X₀ + L • Z) :=
    (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding (fun Z => F (X₀ + L • Z))
  have h2 : ∫⁻ Z : Vel 3, F (X₀ + L • Z) =
      ∫⁻ W, F (X₀ + W) ∂(Measure.map (fun x : Vel 3 => L • x) volume) :=
    (lintegral_map_equiv (fun W => F (X₀ + W)) (MeasurableEquiv.smul₀ L hL.ne')).symm
  rw [h1, h2, Measure.map_addHaar_smul _ hL.ne', lintegral_smul_measure,
    lintegral_add_left_eq_self (fun X => F X) X₀, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.2 (pow_pos hL 3)), smul_eq_mul]

/-- Assume `0 < ν`, `ν ≤ 1`, `α.abs + β.abs ≤ k`, and `α.fact = 1`. Then `1` is bounded above by
`Background.yCoeff ν k α β`. -/
theorem se_one_le_yCoeff {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) {k : ℕ} {α β : MI}
    (h : α.abs + β.abs ≤ k) (hα : α.fact = 1) : 1 ≤ Background.yCoeff ν k α β := by
  unfold Background.yCoeff
  rw [hα, Nat.cast_one, div_one]
  have h1 : 1 ≤ ν ^ ((α.abs + β.abs : ℤ) - k) :=
    one_le_zpow_of_nonpos₀ hν hν1 (by omega)
  have h2 : (1 : ℝ) ≤ (α.abs.factorial : ℝ) := Nat.one_le_cast.2 (Nat.factorial_pos _)
  exact one_le_mul_of_one_le_of_one_le h1 h2

/-- **Weighted Sobolev embedding in `X`** (with the critical rescaling `⟨X⟩`): for smooth `G`,
`∫ |G(X₀, V)|² dV ≲ ⟨X₀⟩^{−(η+3)} ‖G‖²_{Yᵏ_η}` (`k ≥ 3`, `ν ≤ 1`). -/
theorem se_slice_L2_le (Wt : SpatialWeight) (η : ℝ) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {k : ℕ} (hk : 3 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (B' : Background) (s : ℝ) (G : PhaseFn),
      PhaseCalc.Sm G → ∀ X₀ : Vel 3,
        ∫⁻ V, ENNReal.ofReal (G X₀ V ^ 2) ≤
          ENNReal.ofReal (C * bracket X₀ ^ (-(η + 3))) * B'.YkNormSq Wt s ν k η G := by
  obtain ⟨c, Cφ, hc, hφ⟩ := Wt.comparable
  set K : ℝ := 2 ^ |η| * (1 + (2 * c)⁻¹) ^ 6 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨8 * 8 * 64 * K, by positivity, fun B' s G hG X₀ => ?_⟩
  set L := bracket X₀ / 4 with hL
  have hJ0 := bracket_pos X₀
  have hL0 : 0 < L := by positivity
  set cube := Icc (0 : Fin 3 → ℝ) 1
  have hS : ∀ α : MI, PhaseCalc.Sm (pdXV α 0 G) := fun α => by
    rw [PhaseCalc.pdXV_eq hG]; exact hG.ddLs _
  set D : Finset (Fin 3) → Vel 3 → (Fin 3 → ℝ) → ℝ≥0∞ := fun T V y =>
    ‖L ^ T.card * pdXV (seInd T) 0 G (X₀ + L • seE y) V‖ₑ ^ 2 with hD
  have hDc : ∀ T, Continuous (Function.uncurry (D T)) := fun T => by
    have h1 : Continuous fun p : Vel 3 × (Fin 3 → ℝ) => (X₀ + L • seE p.2, p.1) := by fun_prop
    exact (ENNReal.continuous_pow 2).comp
      ((continuous_const.mul ((hS (seInd T)).continuous.comp h1)).enorm)
  have hDm : ∀ T, Measurable fun V => ∫⁻ y in cube, D T V y := fun T =>
    (hDc T).measurable.lintegral_prod_right'
  -- the weighted integrand of `Y_η`
  set Fy : Finset (Fin 3) → Vel 3 → ℝ≥0∞ := fun T X => ENNReal.ofReal (bracket X ^ η) *
    ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s (seInd T) 0 G X V ^ 2) with hFy
  -- step 1: the pointwise bound integrated in `V`
  have step1 : ∫⁻ V, ENNReal.ofReal (G X₀ V ^ 2) ≤
      8 * ∑ T : Finset (Fin 3), ∫⁻ V, ∫⁻ y in cube, D T V y := by
    calc ∫⁻ V, ENNReal.ofReal (G X₀ V ^ 2)
        ≤ ∫⁻ V, 8 * ∑ T : Finset (Fin 3), ∫⁻ y in cube, D T V y := by
          refine lintegral_mono fun V => ?_
          have h := se_pointwise_cube hG X₀ V L
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] at h
          exact h
      _ = 8 * ∑ T : Finset (Fin 3), ∫⁻ V, ∫⁻ y in cube, D T V y := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun T _ => hDm T),
            lintegral_finsetSum _ fun T _ => hDm T]
  -- step 2: each term
  have step2 : ∀ T : Finset (Fin 3), ∫⁻ V, ∫⁻ y in cube, D T V y ≤
      ENNReal.ofReal (K * bracket X₀ ^ (-η)) * ENNReal.ofReal (L ^ 3)⁻¹ * ∫⁻ X, Fy T X := by
    intro T
    have hn : T.card ≤ 3 := by simpa using Finset.card_le_univ T
    rw [lintegral_lintegral_swap (hDc T).measurable.aemeasurable]
    calc ∫⁻ y in cube, ∫⁻ V, D T V y
        ≤ ∫⁻ y in cube, ENNReal.ofReal (K * bracket X₀ ^ (-η)) * Fy T (X₀ + L • seE y) := by
          refine setLIntegral_mono' measurableSet_Icc fun y hy => ?_
          set X := X₀ + L • seE y
          have hw := se_cube_weight Wt hc hφ η X₀ hy hn
          rw [hFy]
          simp only []
          rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hK0 (Real.rpow_nonneg hJ0.le _)),
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun V => ?_
          rw [hD]
          simp only []
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg hJ0.le _))
              (Real.rpow_nonneg (bracket_pos _).le _))]
          refine ENNReal.ofReal_le_ofReal ?_
          have hDab : B'.Dab Wt s (seInd T) 0 G X V =
              Wt.φ X ^ T.card * pdXV (seInd T) 0 G X V := by
            simp only [Background.Dab, seInd_abs, Implosion.Background.FMAux.miabs_zero, pow_zero,
                mul_one]
          rw [hDab, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm T.card 2]
          have hP := sq_nonneg (pdXV (seInd T) 0 G X V)
          calc L ^ (2 * T.card) * pdXV (seInd T) 0 G X V ^ 2
              ≤ (K * bracket X₀ ^ (-η) * (bracket X ^ η * Wt.φ X ^ (2 * T.card))) *
                  pdXV (seInd T) 0 G X V ^ 2 := by
                gcongr
            _ = _ := by ring
      _ ≤ ∫⁻ y, ENNReal.ofReal (K * bracket X₀ ^ (-η)) * Fy T (X₀ + L • seE y) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (K * bracket X₀ ^ (-η)) * ∫⁻ y, Fy T (X₀ + L • seE y) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = _ := by rw [se_lintegral_affine (Fy T) X₀ hL0, ← mul_assoc]
  -- step 3: `Y_η` of one derivative is bounded by `Yᵏ_η`
  have step3 : ∀ T : Finset (Fin 3), ∫⁻ X, Fy T X ≤ B'.YkNormSq Wt s ν k η G := by
    intro T
    have hn : T.card ≤ 3 := by simpa using Finset.card_le_univ T
    have hmem : (seInd T, (0 : MI)) ∈ miPairs k := by
      rw [PhaseCalc.mem_miPairs]; simp only [seInd_abs, Background.FMAux.miabs_zero]; omega
    have hY : ∫⁻ X, Fy T X = YNormSq η (B'.Dab Wt s (seInd T) 0 G) := rfl
    rw [hY]
    unfold Background.YkNormSq
    refine le_trans ?_ (Finset.single_le_sum (f := fun p : MI × MI =>
      ENNReal.ofReal (Background.yCoeff ν k p.1 p.2) * YNormSq η (B'.Dab Wt s p.1 p.2 G))
      (fun _ _ => bot_le) hmem)
    have h1 : 1 ≤ Background.yCoeff ν k (seInd T) 0 :=
      se_one_le_yCoeff hν hν1
        (by simp only [seInd_abs, Background.FMAux.miabs_zero]; omega) (seInd_fact T)
    calc YNormSq η (B'.Dab Wt s (seInd T) 0 G)
        = 1 * YNormSq η (B'.Dab Wt s (seInd T) 0 G) := (one_mul _).symm
      _ ≤ _ := by
          gcongr
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1
  -- assembly
  have hcard : ((Finset.univ : Finset (Finset (Fin 3))).card : ℝ≥0∞) = 8 := by
    simp [Finset.card_univ, Fintype.card_finset]
  calc ∫⁻ V, ENNReal.ofReal (G X₀ V ^ 2)
      ≤ 8 * ∑ T : Finset (Fin 3), ∫⁻ V, ∫⁻ y in cube, D T V y := step1
    _ ≤ 8 * ∑ _T : Finset (Fin 3), ENNReal.ofReal (K * bracket X₀ ^ (-η)) *
          ENNReal.ofReal (L ^ 3)⁻¹ * B'.YkNormSq Wt s ν k η G := by
        gcongr with T
        exact (step2 T).trans (by gcongr; exact step3 T)
    _ = ENNReal.ofReal (8 * 8 * (K * bracket X₀ ^ (-η) * (L ^ 3)⁻¹)) *
          B'.YkNormSq Wt s ν k η G := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard,
          ← ENNReal.ofReal_mul (mul_nonneg hK0 (Real.rpow_nonneg hJ0.le _)),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8 * 8)]
        norm_num
        ring
    _ = _ := by
        congr 2
        have h3 : (L ^ 3)⁻¹ = 64 * bracket X₀ ^ (-(3 : ℝ)) := by
          rw [hL, Real.rpow_neg hJ0.le, div_pow, inv_div]
          norm_num
          ring
        rw [h3, neg_add, Real.rpow_add hJ0]
        ring

/-- **Weighted Sobolev embedding in `X`** (BCGJVY (B.7a), in the form used for (B.7c)): if the
velocity weight `ψ ≥ 0` satisfies `ψ(X₀, V) ≤ C_ψ ψ(X, V)` for `‖X − X₀‖ ≤ ⟨X₀⟩/2`, then
`∫ ψ(X₀, V)|G(X₀, V)|² dV ≲ C_ψ ⟨X₀⟩^{−(η+3)} Σ_T ∫ ⟨X⟩^η ∫ ψ |D_{T,0} G|²` (`T ⊆ {0, 1, 2}`,
`∂_T = Π_{i ∈ T} ∂_{Xᵢ}`). -/
theorem se_slice_weighted_le (Wt : SpatialWeight) (η : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (B' : Background) (s : ℝ) (G : PhaseFn), PhaseCalc.Sm G →
    ∀ (ψ : Vel 3 → Vel 3 → ℝ) (Cψ : ℝ), 0 ≤ Cψ → ∀ X₀ : Vel 3, Continuous (ψ X₀) →
      (∀ X V, ‖X - X₀‖ ≤ bracket X₀ / 2 → ψ X₀ V ≤ Cψ * ψ X V) → (∀ X V, 0 ≤ ψ X V) →
        ∫⁻ V, ENNReal.ofReal (ψ X₀ V * G X₀ V ^ 2) ≤
          ENNReal.ofReal (C * Cψ * bracket X₀ ^ (-(η + 3))) * ∑ T : Finset (Fin 3),
            ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
              ∫⁻ V, ENNReal.ofReal (ψ X V * B'.Dab Wt s (seInd T) 0 G X V ^ 2) := by
  obtain ⟨c, Cφ, hc, hφ⟩ := Wt.comparable
  set K : ℝ := 2 ^ |η| * (1 + (2 * c)⁻¹) ^ 6 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨8 * 64 * K, by positivity, fun B' s G hG ψ Cψ hCψ X₀ hψc hψ hψ0 => ?_⟩
  set L := bracket X₀ / 4 with hL
  have hJ0 := bracket_pos X₀
  have hL0 : 0 < L := by positivity
  set cube := Icc (0 : Fin 3 → ℝ) 1
  have hS : ∀ α : MI, PhaseCalc.Sm (pdXV α 0 G) := fun α => by
    rw [PhaseCalc.pdXV_eq hG]; exact hG.ddLs _
  set D : Finset (Fin 3) → Vel 3 → (Fin 3 → ℝ) → ℝ≥0∞ := fun T V y =>
    ENNReal.ofReal (ψ X₀ V) * ‖L ^ T.card * pdXV (seInd T) 0 G (X₀ + L • seE y) V‖ₑ ^ 2
    with hD
  have hDc : ∀ T, Measurable (Function.uncurry (D T)) := fun T => by
    have h1 : Continuous fun p : Vel 3 × (Fin 3 → ℝ) => (X₀ + L • seE p.2, p.1) := by fun_prop
    exact (ENNReal.measurable_ofReal.comp (hψc.measurable.comp measurable_fst)).mul
      ((ENNReal.continuous_pow 2).comp
        ((continuous_const.mul ((hS (seInd T)).continuous.comp h1)).enorm)).measurable
  have hDm : ∀ T, Measurable fun V => ∫⁻ y in cube, D T V y := fun T =>
    (hDc T).lintegral_prod_right'
  set Fy : Finset (Fin 3) → Vel 3 → ℝ≥0∞ := fun T X => ENNReal.ofReal (bracket X ^ η) *
    ∫⁻ V, ENNReal.ofReal (ψ X V * B'.Dab Wt s (seInd T) 0 G X V ^ 2) with hFy
  -- step 1
  have step1 : ∫⁻ V, ENNReal.ofReal (ψ X₀ V * G X₀ V ^ 2) ≤
      8 * ∑ T : Finset (Fin 3), ∫⁻ V, ∫⁻ y in cube, D T V y := by
    calc ∫⁻ V, ENNReal.ofReal (ψ X₀ V * G X₀ V ^ 2)
        ≤ ∫⁻ V, 8 * ∑ T : Finset (Fin 3), ∫⁻ y in cube, D T V y := by
          refine lintegral_mono fun V => ?_
          have h := se_pointwise_cube hG X₀ V L
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] at h
          rw [ENNReal.ofReal_mul (hψ0 X₀ V)]
          calc ENNReal.ofReal (ψ X₀ V) * ENNReal.ofReal (G X₀ V ^ 2)
              ≤ ENNReal.ofReal (ψ X₀ V) * (8 * ∑ T : Finset (Fin 3), ∫⁻ y in cube,
                ‖L ^ T.card * pdXV (seInd T) 0 G (X₀ + L • seE y) V‖ₑ ^ 2) :=
                mul_le_mul_right h _
            _ = _ := by
                rw [mul_left_comm, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun T _ => ?_
                rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = 8 * ∑ T : Finset (Fin 3), ∫⁻ V, ∫⁻ y in cube, D T V y := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun T _ => hDm T),
            lintegral_finsetSum _ fun T _ => hDm T]
  -- step 2
  have step2 : ∀ T : Finset (Fin 3), ∫⁻ V, ∫⁻ y in cube, D T V y ≤
      ENNReal.ofReal (K * bracket X₀ ^ (-η) * Cψ) * ENNReal.ofReal (L ^ 3)⁻¹ * ∫⁻ X, Fy T X := by
    intro T
    have hn : T.card ≤ 3 := by simpa using Finset.card_le_univ T
    rw [lintegral_lintegral_swap (hDc T).aemeasurable]
    have hKJ : 0 ≤ K * bracket X₀ ^ (-η) * Cψ := by positivity
    calc ∫⁻ y in cube, ∫⁻ V, D T V y
        ≤ ∫⁻ y in cube, ENNReal.ofReal (K * bracket X₀ ^ (-η) * Cψ) * Fy T (X₀ + L • seE y) := by
          refine setLIntegral_mono' measurableSet_Icc fun y hy => ?_
          set X := X₀ + L • seE y
          have hw := se_cube_weight Wt hc hφ η X₀ hy hn
          have hXX : ‖X - X₀‖ ≤ bracket X₀ / 2 := by
            simp only [X, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hL0]
            have := norm_seE_le hy
            rw [hL]; nlinarith
          rw [hFy]
          simp only []
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun V => ?_
          rw [hD]
          simp only []
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
            ← ENNReal.ofReal_mul (hψ0 _ _), ← ENNReal.ofReal_mul (by
              have := hψ0 X V; have := bracket_pos X; positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hDab : B'.Dab Wt s (seInd T) 0 G X V =
              Wt.φ X ^ T.card * pdXV (seInd T) 0 G X V := by
            simp only [Background.Dab, seInd_abs, Implosion.Background.FMAux.miabs_zero, pow_zero,
                mul_one]
          rw [hDab, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm T.card 2]
          have hP := sq_nonneg (pdXV (seInd T) 0 G X V)
          have hψX := hψ X V hXX
          have hψX0 := hψ0 X₀ V
          calc ψ X₀ V * (L ^ (2 * T.card) * pdXV (seInd T) 0 G X V ^ 2)
              ≤ (Cψ * ψ X V) * ((K * bracket X₀ ^ (-η) * (bracket X ^ η * Wt.φ X ^ (2 * T.card))) *
                  pdXV (seInd T) 0 G X V ^ 2) :=
                mul_le_mul hψX (mul_le_mul_of_nonneg_right hw hP) (by positivity)
                  (mul_nonneg hCψ (hψ0 X V))
            _ = _ := by ring
      _ ≤ ∫⁻ y, ENNReal.ofReal (K * bracket X₀ ^ (-η) * Cψ) * Fy T (X₀ + L • seE y) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (K * bracket X₀ ^ (-η) * Cψ) * ∫⁻ y, Fy T (X₀ + L • seE y) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = _ := by rw [se_lintegral_affine (Fy T) X₀ hL0, ← mul_assoc]
  -- assembly
  calc ∫⁻ V, ENNReal.ofReal (ψ X₀ V * G X₀ V ^ 2)
      ≤ 8 * ∑ T : Finset (Fin 3), ∫⁻ V, ∫⁻ y in cube, D T V y := step1
    _ ≤ 8 * ∑ T : Finset (Fin 3), ENNReal.ofReal (K * bracket X₀ ^ (-η) * Cψ) *
          ENNReal.ofReal (L ^ 3)⁻¹ * ∫⁻ X, Fy T X := by
        gcongr with T
        exact step2 T
    _ = ENNReal.ofReal (8 * (K * bracket X₀ ^ (-η) * Cψ * (L ^ 3)⁻¹)) *
          ∑ T : Finset (Fin 3), ∫⁻ X, Fy T X := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        have hA : 0 ≤ K * bracket X₀ ^ (-η) * Cψ := by positivity
        rw [show ENNReal.ofReal (8 * (K * bracket X₀ ^ (-η) * Cψ * (L ^ 3)⁻¹)) =
            8 * (ENNReal.ofReal (K * bracket X₀ ^ (-η) * Cψ) * ENNReal.ofReal (L ^ 3)⁻¹) by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_mul hA]]
        ring
    _ = _ := by
        congr 2
        have h3 : (L ^ 3)⁻¹ = 64 * bracket X₀ ^ (-(3 : ℝ)) := by
          rw [hL, Real.rpow_neg hJ0.le, div_pow, inv_div]
          norm_num
          ring
        rw [h3, neg_add, Real.rpow_add hJ0]
        ring

/-- `1 ≤ yCoeff 1 k α β`. -/
theorem se_one_le_yCoeff_one (k : ℕ) (α β : MI) : 1 ≤ Background.yCoeff 1 k α β := by
  unfold Background.yCoeff
  rw [one_zpow, one_mul, le_div_iff₀ (by unfold MI.fact; positivity), one_mul]
  exact_mod_cast Nat.prod_factorial_dvd_factorial_sum Finset.univ α |> Nat.le_of_dvd
    (Nat.factorial_pos _)

/-- Pointwise form of Corollary C.3: `|D_p D_{α,β} f|² ≤ A Σ_{|q| ≤ n} |D_q f|²` for
`|p| + |α| + |β| ≤ n`, uniformly over siblings and `s ≥ 0`. -/
theorem sq_Dab_Dab_le (B : Background) (Wt : SpatialWeight) (α β : MI) (p : MI × MI) {n : ℕ}
    (hn : p.1.abs + p.2.abs + (α.abs + β.abs) ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f : PhaseFn, PhaseCalc.Sm f →
      ∀ X V, B'.Dab Wt s p.1 p.2 (B'.Dab Wt s α β f) X V ^ 2 ≤
        A * ∑ q ∈ miPairs n, B'.Dab Wt s q.1 q.2 f X V ^ 2 := by
  classical
  obtain ⟨C, hC⟩ := Background.Dab_comp B Wt p.1 p.2 α β
  set M := miPairs n
  refine ⟨(1 + |C|) ^ 2 * M.card, by positivity, fun B' hB' s hs f hf X V => ?_⟩
  set S := ∑ q ∈ M, |B'.Dab Wt s q.1 q.2 f X V| with hS
  have hnp : (p.1 + α).abs + (p.2 + β).abs ≤ n := by
    rw [PhaseCalc.miabs_add, PhaseCalc.miabs_add]; omega
  have h1 := hC B' hB' s hs f hf X V
  have h2 : ∑ q ∈ miPairs ((p.1 + α).abs + (p.2 + β).abs),
      (if (q.1 ≤ p.1 + α ∧ q.1 ≠ p.1 + α ∧ q.2 ≤ p.2 + β) then |B'.Dab Wt s q.1 q.2 f X V|
        else 0) ≤ S := by
    refine (Finset.sum_le_sum fun q _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun q hq => PhaseCalc.mem_miPairs.2 ((PhaseCalc.mem_miPairs.1 hq).trans hnp))
      fun q _ _ => abs_nonneg _)
    split_ifs
    · exact le_rfl
    · exact abs_nonneg _
  have hmem : ((p.1 + α, p.2 + β) : MI × MI) ∈ M := PhaseCalc.mem_miPairs.2 hnp
  have h3 : |B'.Dab Wt s (p.1 + α) (p.2 + β) f X V| ≤ S := by
    rw [hS]
    let terms : MI × MI → ℝ := fun q => |B'.Dab Wt s q.1 q.2 f X V|
    change terms (p.1 + α, p.2 + β) ≤ ∑ q ∈ M, terms q
    exact Finset.single_le_sum (f := terms) (fun q _ => abs_nonneg _) hmem
  have h6 : 0 ≤ ∑ q ∈ miPairs ((p.1 + α).abs + (p.2 + β).abs),
      (if (q.1 ≤ p.1 + α ∧ q.1 ≠ p.1 + α ∧ q.2 ≤ p.2 + β) then
        |B'.Dab Wt s q.1 q.2 f X V| else 0) :=
    Finset.sum_nonneg fun q _ => by split_ifs <;> positivity
  have h5 := mul_le_mul (le_abs_self C) h2 h6 (abs_nonneg C)
  have h4 : |B'.Dab Wt s p.1 p.2 (B'.Dab Wt s α β f) X V| ≤ (1 + |C|) * S := by
    have := abs_sub_abs_le_abs_sub (B'.Dab Wt s p.1 p.2 (B'.Dab Wt s α β f) X V)
      (B'.Dab Wt s (p.1 + α) (p.2 + β) f X V)
    linarith
  have h7 : S ^ 2 ≤ M.card * ∑ q ∈ M, B'.Dab Wt s q.1 q.2 f X V ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := M) (f := fun q => |B'.Dab Wt s q.1 q.2 f X V|)
    simpa only [sq_abs] using this
  calc B'.Dab Wt s p.1 p.2 (B'.Dab Wt s α β f) X V ^ 2
      = |B'.Dab Wt s p.1 p.2 (B'.Dab Wt s α β f) X V| ^ 2 := (sq_abs _).symm
    _ ≤ ((1 + |C|) * S) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
    _ = (1 + |C|) ^ 2 * S ^ 2 := mul_pow _ _ _
    _ ≤ (1 + |C|) ^ 2 * (M.card * ∑ q ∈ M, B'.Dab Wt s q.1 q.2 f X V ^ 2) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := by ring

/-- **`D_{α,β}` is bounded from `Y^{|α|+|β|+m}_η` to `Y^m_η`** (`ν = 1`), uniformly over siblings
and `s ≥ 0` (Corollary C.3, `Background.Dab_comp`). -/
theorem YkNormSq_Dab_le (B : Background) (Wt : SpatialWeight) (η : ℝ) (α β : MI) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f : PhaseFn, PhaseCalc.Sm f →
      B'.YkNormSq Wt s 1 m η (B'.Dab Wt s α β f) ≤
        ENNReal.ofReal K * B'.YkNormSq Wt s 1 (α.abs + β.abs + m) η f := by
  classical
  set n := α.abs + β.abs + m with hn
  choose C hC using fun p : MI × MI => Background.Dab_comp B Wt p.1 p.2 α β
  set M := miPairs n
  set A : MI × MI → ℝ := fun p => (1 + |C p|) ^ 2 * M.card with hA
  have hA0 : ∀ p, 0 ≤ A p := fun p => by positivity
  refine ⟨∑ p ∈ miPairs m, Background.yCoeff 1 m p.1 p.2 * A p,
    Finset.sum_nonneg fun p _ => mul_nonneg (le_trans zero_le_one (se_one_le_yCoeff_one _ _ _))
      (hA0 p), fun B' hB' s hs f hf => ?_⟩
  -- the pointwise bound
  have hpt : ∀ p ∈ miPairs m, ∀ X V, B'.Dab Wt s p.1 p.2 (B'.Dab Wt s α β f) X V ^ 2 ≤
      A p * ∑ q ∈ M, B'.Dab Wt s q.1 q.2 f X V ^ 2 := by
    intro p hp X V
    have hpm := PhaseCalc.mem_miPairs.1 hp
    set S := ∑ q ∈ M, |B'.Dab Wt s q.1 q.2 f X V| with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun q _ => abs_nonneg _
    have hnp : (p.1 + α).abs + (p.2 + β).abs ≤ n := by
      rw [PhaseCalc.miabs_add, PhaseCalc.miabs_add]; omega
    have h1 := hC p B' hB' s hs f hf X V
    have h2 : ∑ q ∈ miPairs ((p.1 + α).abs + (p.2 + β).abs),
        (if (q.1 ≤ p.1 + α ∧ q.1 ≠ p.1 + α ∧ q.2 ≤ p.2 + β) then |B'.Dab Wt s q.1 q.2 f X V|
          else 0) ≤ S := by
      refine (Finset.sum_le_sum fun q _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun q hq => PhaseCalc.mem_miPairs.2 ((PhaseCalc.mem_miPairs.1 hq).trans hnp))
        fun q _ _ => abs_nonneg _)
      split_ifs
      · exact le_rfl
      · exact abs_nonneg _
    have hmem : ((p.1 + α, p.2 + β) : MI × MI) ∈ M := PhaseCalc.mem_miPairs.2 hnp
    have h3 : |B'.Dab Wt s (p.1 + α) (p.2 + β) f X V| ≤ S := by
      rw [hS]
      let terms : MI × MI → ℝ := fun q => |B'.Dab Wt s q.1 q.2 f X V|
      change terms (p.1 + α, p.2 + β) ≤ ∑ q ∈ M, terms q
      exact Finset.single_le_sum (f := terms) (fun q _ => abs_nonneg _) hmem
    have h4 : |B'.Dab Wt s p.1 p.2 (B'.Dab Wt s α β f) X V| ≤ (1 + |C p|) * S := by
      have := abs_sub_abs_le_abs_sub (B'.Dab Wt s p.1 p.2 (B'.Dab Wt s α β f) X V)
        (B'.Dab Wt s (p.1 + α) (p.2 + β) f X V)
      have h5 : C p * ∑ q ∈ miPairs ((p.1 + α).abs + (p.2 + β).abs),
          (if (q.1 ≤ p.1 + α ∧ q.1 ≠ p.1 + α ∧ q.2 ≤ p.2 + β) then
            |B'.Dab Wt s q.1 q.2 f X V| else 0) ≤ |C p| * S := by
        have h6 : 0 ≤ ∑ q ∈ miPairs ((p.1 + α).abs + (p.2 + β).abs),
            (if (q.1 ≤ p.1 + α ∧ q.1 ≠ p.1 + α ∧ q.2 ≤ p.2 + β) then
              |B'.Dab Wt s q.1 q.2 f X V| else 0) :=
          Finset.sum_nonneg fun q _ => by split_ifs <;> positivity
        calc _ ≤ |C p| * ∑ q ∈ miPairs ((p.1 + α).abs + (p.2 + β).abs),
              (if (q.1 ≤ p.1 + α ∧ q.1 ≠ p.1 + α ∧ q.2 ≤ p.2 + β) then
                |B'.Dab Wt s q.1 q.2 f X V| else 0) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) h6
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      linarith
    have h7 : S ^ 2 ≤ M.card * ∑ q ∈ M, B'.Dab Wt s q.1 q.2 f X V ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := M) (f := fun q => |B'.Dab Wt s q.1 q.2 f X V|)
      simpa only [sq_abs] using this
    calc B'.Dab Wt s p.1 p.2 (B'.Dab Wt s α β f) X V ^ 2
        = |B'.Dab Wt s p.1 p.2 (B'.Dab Wt s α β f) X V| ^ 2 := (sq_abs _).symm
      _ ≤ ((1 + |C p|) * S) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
      _ = (1 + |C p|) ^ 2 * S ^ 2 := mul_pow _ _ _
      _ ≤ (1 + |C p|) ^ 2 * (M.card * ∑ q ∈ M, B'.Dab Wt s q.1 q.2 f X V ^ 2) :=
          mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = _ := by rw [hA]; ring
  -- integration
  have hc : ∀ q : MI × MI, Continuous fun x : Vel 3 × Vel 3 => B'.Dab Wt s q.1 q.2 f x.1 x.2 :=
    fun q => Background.SpAux.continuous_Dab B' Wt s q.1 q.2 hf
  have hmV : ∀ (q : MI × MI) (X : Vel 3),
      Measurable fun V => ENNReal.ofReal (B'.Dab Wt s q.1 q.2 f X V ^ 2) := fun q X =>
    (((hc q).pow 2).measurable.ennreal_ofReal.comp (measurable_const.prodMk measurable_id) :)
  have hmX : ∀ q : MI × MI, Measurable fun X => ENNReal.ofReal (bracket X ^ η) *
      ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s q.1 q.2 f X V ^ 2) := fun q =>
    (ENNReal.measurable_ofReal.comp
      ((contDiff_bracket_rpow η).continuous.measurable)).mul
      (((hc q).pow 2).measurable.ennreal_ofReal.lintegral_prod_right')
  have hY : ∀ p ∈ miPairs m, YNormSq η (B'.Dab Wt s p.1 p.2 (B'.Dab Wt s α β f)) ≤
      ENNReal.ofReal (A p) * ∑ q ∈ M, YNormSq η (B'.Dab Wt s q.1 q.2 f) := by
    intro p hp
    unfold YNormSq
    calc ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
          ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (B'.Dab Wt s α β f) X V ^ 2)
        ≤ ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal (A p) *
          ∑ q ∈ M, ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s q.1 q.2 f X V ^ 2)) := by
          refine lintegral_mono fun X => mul_le_mul_right ?_ _
          rw [← lintegral_finsetSum _ fun q _ => hmV q X,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun V => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => sq_nonneg _,
            ← ENNReal.ofReal_mul (hA0 p)]
          exact ENNReal.ofReal_le_ofReal (hpt p hp X V)
      _ = ENNReal.ofReal (A p) * ∑ q ∈ M, ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
          ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s q.1 q.2 f X V ^ 2) := by
          rw [← lintegral_finsetSum _ fun q _ => hmX q,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun X => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
  have hsum : ∑ q ∈ M, YNormSq η (B'.Dab Wt s q.1 q.2 f) ≤ B'.YkNormSq Wt s 1 n η f := by
    unfold Background.YkNormSq
    refine Finset.sum_le_sum fun q _ => ?_
    calc YNormSq η (B'.Dab Wt s q.1 q.2 f) = 1 * YNormSq η (B'.Dab Wt s q.1 q.2 f) :=
          (one_mul _).symm
      _ ≤ _ := by
          gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (se_one_le_yCoeff_one n q.1 q.2)
  unfold Background.YkNormSq
  calc ∑ p ∈ miPairs m, ENNReal.ofReal (Background.yCoeff 1 m p.1 p.2) *
        YNormSq η (B'.Dab Wt s p.1 p.2 (B'.Dab Wt s α β f))
      ≤ ∑ p ∈ miPairs m, ENNReal.ofReal (Background.yCoeff 1 m p.1 p.2) *
          (ENNReal.ofReal (A p) * B'.YkNormSq Wt s 1 n η f) :=
        Finset.sum_le_sum fun p hp => mul_le_mul_right ((hY p hp).trans
          (mul_le_mul_right hsum _)) _
    _ = ENNReal.ofReal (∑ p ∈ miPairs m, Background.yCoeff 1 m p.1 p.2 * A p) *
          B'.YkNormSq Wt s 1 n η f := by
        rw [ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg
          (le_trans zero_le_one (se_one_le_yCoeff_one _ _ _)) (hA0 p), Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [ENNReal.ofReal_mul (le_trans zero_le_one (se_one_le_yCoeff_one _ _ _)), mul_assoc]
    _ = _ := rfl

/-- **BCGJVY (B.7b)** (squared, in `ℝ≥0∞`): `‖D_{α,β} f(X₀)‖²_{L²_V} ≲
⟨X₀⟩^{−(η+3)} ‖f‖²_{Y^{|α|+|β|+3}_η}` (`ν = 1`), uniformly over siblings and `s ≥ 0`. -/
theorem slice_Dab_L2_le (B : Background) (Wt : SpatialWeight) (η : ℝ) (α β : MI) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f : PhaseFn, PhaseCalc.Sm f →
      ∀ X₀ : Vel 3, ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s α β f X₀ V ^ 2) ≤
        ENNReal.ofReal (K * bracket X₀ ^ (-(η + 3))) *
          B'.YkNormSq Wt s 1 (α.abs + β.abs + 3) η f := by
  obtain ⟨C, hC0, hC⟩ := se_slice_L2_le Wt η one_pos le_rfl (k := 3) le_rfl
  obtain ⟨K, hK0, hK⟩ := YkNormSq_Dab_le B Wt η α β 3
  refine ⟨C * K, mul_nonneg hC0 hK0, fun B' hB' s hs f hf X₀ => ?_⟩
  have hD : PhaseCalc.Sm (B'.Dab Wt s α β f) :=
    Background.SpAux.contDiff_Dab B' Wt s α β hf
  refine (hC B' s _ hD X₀).trans ?_
  have hJ := bracket_pos X₀
  calc ENNReal.ofReal (C * bracket X₀ ^ (-(η + 3))) * B'.YkNormSq Wt s 1 3 η (B'.Dab Wt s α β f)
      ≤ ENNReal.ofReal (C * bracket X₀ ^ (-(η + 3))) *
          (ENNReal.ofReal K * B'.YkNormSq Wt s 1 (α.abs + β.abs + 3) η f) :=
        mul_le_mul_right (hK B' hB' s hs f hf) _
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

end KineticTheory.Landau.Implosion.SliceEmb

end
