import PDEResLib.KineticTheory.Implosion.MicroLinear.MacroForcing

/-!
# Cross terms: auxiliary bounds on `F_M` and the loss of derivatives (BCGJVY §7)

Part of `KineticTheory/Implosion/CrossTerms/All.lean` (see there for the overview and status).
Negation, `‖F_M(W)‖_{Y^k_η} ≲ ‖W‖_{X^k_η}` for even `k`, the top-order cross term, (6.8c) with
absolute values and Lemma C.13 at odd order (`CrossAux.YkNorm_FM_le_odd`).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos contDiff_bracket_rpow measurable_ofReal_bracket)

namespace Background

namespace CrossAux

/-! ### Negation (the estimates of (6.8c) are one-sided; `W ↦ −W` gives the absolute value) -/

/-- If `∀ h, T (-h) = -T h`, then `T^[n] (-h)` equals `-T^[n] h`. -/
theorem iter_neg {T : PhaseFn → PhaseFn} (hT : ∀ h, T (-h) = -T h) (n : ℕ) (h : PhaseFn) :
    T^[n] (-h) = -T^[n] h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hT, ih]

/-- `pdXV` commutes with negation. -/
theorem pdXV_neg (α β : MI) (g : PhaseFn) : pdXV α β (-g) = -pdXV α β g := by
  have hX : ∀ i (h : PhaseFn), pdX i (-h) = -pdX i h := fun i h ↦ by
    funext X V
    simp only [pdX, Pi.neg_apply]
    rw [fderiv_fun_neg]; rfl
  have hV : ∀ i (h : PhaseFn), pdV i (-h) = -pdV i h := fun i h ↦ by
    funext X V
    simp only [pdV, Pi.neg_apply]
    rw [fderiv_neg]; rfl
  simp only [pdXV, iter_neg (hX _), iter_neg (hV _)]

/-- `B'.Dab` commutes with negation. -/
theorem Dab_neg (B' : Background) (Wt : SpatialWeight) (s : ℝ) (α β : MI) (g : PhaseFn) :
    B'.Dab Wt s α β (-g) = -B'.Dab Wt s α β g := by
  funext X V; simp only [Dab, pdXV_neg, Pi.neg_apply, mul_neg]

/-- `B'.projMicro` commutes with negation. -/
theorem projMicro_neg (B' : Background) (s : ℝ) (f : PhaseFn) :
    B'.projMicro s (-f) = -B'.projMicro s f := by
  funext X V
  simp only [projMicro, projMacro, pairV, Pi.neg_apply, neg_mul, integral_neg,
    Finset.sum_neg_distrib]
  ring

/-- `B'.YkInner` commutes with negation. -/
theorem YkInner_neg (B' : Background) (Wt : SpatialWeight) (s ν : ℝ) (k : ℕ) (η : ℝ)
    (f g : PhaseFn) : B'.YkInner Wt s ν k η (-f) g = -B'.YkInner Wt s ν k η f g := by
  simp only [YkInner, Dab_neg, Pi.neg_apply, neg_mul, integral_neg, mul_neg,
    Finset.sum_neg_distrib]

/-- `B'.FM` commutes with negation. -/
theorem FM_neg (B' : Background) (s : ℝ) (W : MacroField) : B'.FM s (-W) = -B'.FM s W := by
  funext X V
  simp only [FM, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, PiLp.neg_apply]
  ring

/-- `B'.YkNorm Wt s ν k η (-g)` equals `B'.YkNorm Wt s ν k η g`. -/
theorem YkNorm_neg (B' : Background) (Wt : SpatialWeight) (s ν : ℝ) (k : ℕ) (η : ℝ)
    (g : PhaseFn) : B'.YkNorm Wt s ν k η (-g) = B'.YkNorm Wt s ν k η g := by
  simp only [YkNorm, YkNormSq, YNormSq, Dab_neg, Pi.neg_apply, neg_sq]

/-- If `W` is a regular macro field at weight exponent `η`, then `-W` is a regular macro field at
weight exponent `η`. -/
theorem isMacroRegular_neg {η : ℝ} {W : MacroField} (hW : IsMacroRegular η W) :
    IsMacroRegular η (-W) :=
  ⟨hW.1.neg, fun n ↦ by simpa only [iteratedFDeriv_neg_apply, norm_neg] using hW.2 n⟩

/-! ### `‖F_M(W)‖_{Y^k_η} ≲ ‖W‖_{X^k_η}` for even `k` -/

/-- `‖F_M(W)‖²_{Y^0_η} = ∫ ⟨X⟩^η Σᵢ cᵢ(W)²` (orthonormality of the basis). -/
theorem YkNormSq_zero_FM (B' : Background) (Wt : SpatialWeight) (s ν η : ℝ) {W : MacroField}
    (hW : ContDiff ℝ ∞ W) :
    (B'.YkNormSq Wt s ν 0 η (B'.FM s W)).toReal =
      ∫ X, bracket X ^ η * ∑ i, FMAux.wc W i X ^ 2 := by
  have hy : yCoeff ν 0 (0 : MI) (0 : MI) = 1 := by simp [yCoeff, FMAux.miabs_zero, MI.fact]
  have hpt : ∀ X : Vel 3, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V,
      ENNReal.ofReal (B'.FM s W X V ^ 2) =
      ENNReal.ofReal (bracket X ^ η * ∑ i, FMAux.wc W i X ^ 2) := by
    intro X
    simp_rw [B'.FM_eq_sum s W X]
    rw [FMAux.lintegral_sum_basis_sq B' (fmCoef (W X)) s X,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (bracket_pos X).le _)]
    rfl
  rw [YkNormSq, miPairs_zero_ml, Finset.sum_singleton, hy, ENNReal.ofReal_one, one_mul,
    Background.FMAux.Dab_zero B' Wt s, YNormSq, lintegral_congr hpt,
    integral_eq_lintegral_of_nonneg_ae]
  · exact Filter.Eventually.of_forall fun X ↦ mul_nonneg (Real.rpow_nonneg
      (bracket_pos X).le _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · exact ((contDiff_bracket_rpow η).continuous.mul (continuous_finsetSum _ fun i _ ↦
      ((FMAux.contDiff_wc hW i).continuous.pow 2))).aestronglyMeasurable

/-- `‖W‖²_{X^0_η} = (3/5)(1 + ϖ) ∫ ⟨X⟩^η Σᵢ cᵢ(W)²`. -/
theorem XnInner_zero (Wt : SpatialWeight) (η ϖ : ℝ) {W : MacroField} (hW : ContDiff ℝ ∞ W) :
    XnInner Wt 0 η ϖ W W = 3 / 5 * (1 + ϖ) * ∫ X, bracket X ^ η * ∑ i, FMAux.wc W i X ^ 2 := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  have h := FMAux.topPair_eq hW 0 X
  simp only [mul_zero] at h
  beta_reduce
  rw [h, FMAux.macroPair_eq]
  have e : ∀ i, lapIter 0 (FMAux.wc W i) X = FMAux.wc W i X := fun i ↦ rfl
  simp only [e, mul_zero, pow_zero]
  ring

/-- **`‖F_M(W)‖_{Y^k_η} ≲ ‖W‖_{X^k_η}` for even `k`** (Lemma C.13 for `k ≥ 2`; orthonormality
for `k = 0`). -/
theorem YkNorm_FM_le_even (B : Background) (Wt : SpatialWeight) {ν : ℝ} (hν : 0 < ν) {k : ℕ}
    (hk : Even k) (η ϖ : ℝ) (hϖ : 0 < ϖ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W →
      B'.YkNorm Wt s ν k η (B'.FM s W) ≤ C * XnNorm Wt k η ϖ W := by
  obtain ⟨m, rfl⟩ := hk
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨√(5 / 3), Real.sqrt_nonneg _, fun B' _ s _ W hW ↦ ?_⟩
    simp only [Nat.add_zero]
    rw [YkNorm, YkNormSq_zero_FM B' Wt s ν η hW.1, XnNorm, XnInner_zero Wt η ϖ hW.1,
      ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    have hI : 0 ≤ ∫ X, bracket X ^ η * ∑ i, FMAux.wc W i X ^ 2 :=
      integral_nonneg fun X ↦ mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith
  · obtain ⟨c, C, _, hC⟩ := B.YNorm_FM_comparable Wt ν hν m hm η ϖ hϖ
    refine ⟨max C 0, le_max_right _ _, fun B' hB' s hs W hW ↦ ?_⟩
    rw [← two_mul]
    refine (hC B' hB' s hs W hW).2.trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)

/-! ### The top-order cross term costs one derivative of `F` -/

/-- Assume `0 < ν`, `ν ≤ 1`, and `q ∈ miPairs n`. Then `1` is bounded above by `yCoeff ν n q.1
q.2`. -/
theorem one_le_yCoeff {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) {n : ℕ} {q : MI × MI}
    (hq : q ∈ miPairs n) : 1 ≤ yCoeff ν n q.1 q.2 := by
  have hqn := mem_miPairs_iff_ml.1 hq
  unfold yCoeff
  have h1 : 1 ≤ ν ^ ((q.1.abs + q.2.abs : ℤ) - n) := one_le_zpow_of_nonpos₀ hν hν1 (by omega)
  have hpos : (0 : ℝ) < q.1.fact := by
    exact_mod_cast Nat.pos_of_ne_zero (by
      unfold MI.fact; exact Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.factorial_ne_zero _)
  have h2 : (1 : ℝ) ≤ (q.1.abs.factorial : ℝ) / q.1.fact := by
    rw [le_div_iff₀ hpos, one_mul]; exact_mod_cast MI.fact_le_factorial_abs q.1
  nlinarith

/-- `D_{α,0}(V·∇_X f) = Σⱼ Vⱼ φ₁⁻¹ D_{α+eⱼ,0} f`. -/
theorem Dab_freeTransport (B' : Background) (Wt : SpatialWeight) (s : ℝ) {f : PhaseFn}
    (hf : PhaseCalc.Sm f) (α : MI) (X V : Vel 3) (hφ : Wt.φ X ≠ 0) :
    B'.Dab Wt s α 0 (freeTransport f) X V =
      ∑ j : Fin 3, V j * (Wt.φ X)⁻¹ * B'.Dab Wt s (α + Pi.single j 1) 0 f X V := by
  have hd : ∀ j, PhaseCalc.Sm (pdX j f) := fun j ↦ by
    rw [PhaseCalc.pdX_eq hf]; exact hf.deriv _
  have hm : ∀ j, PhaseCalc.Sm (PhaseCalc.mulV j (pdX j f)) := fun j ↦ (hd j).mulV j
  rw [PhaseCalc.freeTransport_eq_mulV]
  simp only [Dab]
  rw [PhaseCalc.pdXV_add ((hm 0).add (hm 1)) (hm 2), PhaseCalc.pdXV_add (hm 0) (hm 1),
    PhaseCalc.pdXV_mulV (hd 0), PhaseCalc.pdXV_mulV (hd 1), PhaseCalc.pdXV_mulV (hd 2)]
  simp only [PhaseCalc.pdXV_pdX hf, Fin.sum_univ_three, Pi.add_apply, Pi.zero_apply,
    Nat.cast_zero, zero_smul,
    add_zero, PhaseCalc.mulV, PhaseCalc.abs_add_single, pow_succ]
  field_simp

/-- Pointwise bound of `D_α` of the free transport of `F` by `S` (step in the proof of
`crossTop_le`). -/
private theorem crossTop_le_hft {Wt : SpatialWeight} {k : ℕ} {cφ Cφ C1φ : ℝ} (hcφ : 0 < cφ)
    (hφb : ∀ (X : Vel 3), cφ * bracket X ≤ Wt.φ X ∧ Wt.φ X ≤ Cφ * bracket X ∧ ‖fderiv ℝ Wt.φ X‖ ≤
    C1φ) {B' : Background} {s : ℝ} {F : PhaseFn} (hF : PhaseSpace.Sm F) {S : PhaseFn}
    (hS : S = fun X V ↦ ∑ q ∈ miPairs (k + 1), |B'.Dab Wt s q.1 q.2 F X V|) {p : MI × MI}
    (hpk : p.1.abs = k) {X : Vel 3} (V : Vel 3) (hJ : 0 < bracket X) (hφ : 0 < Wt.φ X) :
    |B'.Dab Wt s p.1 0 (freeTransport F) X V| ≤
        3 * ‖V‖ * (cφ⁻¹ * bracket X ^ (-1 : ℝ)) * S X V := by
  rw [Dab_freeTransport B' Wt s hF p.1 X V hφ.ne']
  have hφi : (Wt.φ X)⁻¹ ≤ cφ⁻¹ * bracket X ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← mul_inv]
    exact inv_anti₀ (by positivity) (hφb X).1
  have hj : ∀ j : Fin 3, |V j * (Wt.φ X)⁻¹ * B'.Dab Wt s (p.1 + Pi.single j 1) 0 F X V| ≤
      ‖V‖ * (cφ⁻¹ * bracket X ^ (-1 : ℝ)) * S X V := by
    intro j
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hφ)]
    have hVj : |V j| ≤ ‖V‖ := Real.norm_eq_abs (V j) ▸ PiLp.norm_apply_le V j
    have hq : (p.1 + Pi.single j 1, (0 : MI)) ∈ miPairs (k + 1) := mem_miPairs_iff_ml.2 (by
      simp only [PhaseCalc.abs_add_single, FMAux.miabs_zero]; omega)
    have hDS : |B'.Dab Wt s (p.1 + Pi.single j 1) 0 F X V| ≤ S X V := by
      rw [hS]
      have := Finset.single_le_sum (f := fun q : MI × MI ↦ |B'.Dab Wt s q.1 q.2 F X V|)
        (fun _ _ ↦ abs_nonneg _) hq
      exact this
    exact mul_le_mul (mul_le_mul hVj hφi (inv_pos.2 hφ).le (norm_nonneg _)) hDS
      (abs_nonneg _) (mul_nonneg (norm_nonneg _) (by positivity))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : Fin 3, |V j * (Wt.φ X)⁻¹ * B'.Dab Wt s (p.1 + Pi.single j 1) 0 F X V|
      ≤ ∑ _j : Fin 3, ‖V‖ * (cφ⁻¹ * bracket X ^ (-1 : ℝ)) * S X V :=
        Finset.sum_le_sum fun j _ ↦ hj j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-- Bound of the weighted dual norm of `G` by the `Y^{k+1}` norm of `F` (step in the proof of
`crossTop_le`). -/
private theorem crossTop_le_hIG {Q : CollisionOperator} {Wt : SpatialWeight} {k : ℕ} (η : ℝ) {ν : ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) {A N : ℝ} (hN0 : 0 ≤ N) {B' : Background} {s : ℝ} {F G : PhaseFn}
    (hGsq : ∀ X V, G X V ^ 2 / B'.Lam Q s X V ≤ A ^ 2 * N * ∑ q ∈ miPairs (k + 1), B'.Dab Wt s q.1
    q.2 F X V ^ 2)
    (hmeasq : ∀ q : MI × MI, Measurable fun x : Vel 3 × Vel 3 ↦ ENNReal.ofReal (B'.Dab Wt s q.1 q.2
    F x.1 x.2 ^ 2)) : ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal (G X V ^ 2 /
    B'.Lam Q s X V) ≤ ENNReal.ofReal (A ^ 2 * N) * B'.YkNormSq Wt s ν (k + 1) η F := by
  calc _ ≤ ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal (A ^ 2 * N) *
        ∑ q ∈ miPairs (k + 1), ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s q.1 q.2 F X V ^ 2)) := by
        refine lintegral_mono fun X ↦ mul_le_mul_right ?_ _
        have hmV : ∀ q : MI × MI, AEMeasurable (fun V ↦
            ENNReal.ofReal (B'.Dab Wt s q.1 q.2 F X V ^ 2)) :=
          fun q ↦ ((hmeasq q).comp measurable_prodMk_left).aemeasurable
        rw [← lintegral_finsetSum' _ (fun q _ ↦ hmV q),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun V ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
          ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hN0)]
        exact ENNReal.ofReal_le_ofReal (hGsq X V)
    _ = ENNReal.ofReal (A ^ 2 * N) *
        ∑ q ∈ miPairs (k + 1), YNormSq η (B'.Dab Wt s q.1 q.2 F) := by
        have hpt : ∀ X : Vel 3, ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal (A ^ 2 * N) *
            ∑ q ∈ miPairs (k + 1), ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s q.1 q.2 F X V ^ 2)) =
            ∑ q ∈ miPairs (k + 1), ENNReal.ofReal (A ^ 2 * N) * (ENNReal.ofReal (bracket X ^ η) *
              ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s q.1 q.2 F X V ^ 2)) := by
          intro X
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ by ring
        have hmX : ∀ q : MI × MI, AEMeasurable (fun X ↦ ENNReal.ofReal (A ^ 2 * N) *
            (ENNReal.ofReal (bracket X ^ η) *
              ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s q.1 q.2 F X V ^ 2))) :=
          fun q ↦ (((measurable_ofReal_bracket η).mul
            (hmeasq q).lintegral_prod_right').const_mul _).aemeasurable
        rw [lintegral_congr hpt, lintegral_finsetSum' _ (fun q _ ↦ hmX q), Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl
    _ ≤ _ := by
        rw [YkNormSq]
        gcongr with q hq
        calc YNormSq η (B'.Dab Wt s q.1 q.2 F)
            = 1 * YNormSq η (B'.Dab Wt s q.1 q.2 F) := (one_mul _).symm
          _ ≤ _ := by
              gcongr
              exact ENNReal.one_le_ofReal.2 (one_le_yCoeff hν hν1 hq)

/-- Bound of each term of the sum over `miPairs k` (step in the proof of `crossTop_le`). -/
private theorem crossTop_le_hbound {Q : CollisionOperator} {Wt : SpatialWeight} {k : ℕ} {η ν : ℝ}
    (hν : 0 ≤ ν) {K : ℝ} (hK0 : 0 ≤ K) {B' : Background} {s : ℝ} {F g : PhaseFn} {N₁ L : ℝ}
    (hL : L = B'.YkLamNorm Q Wt s ν k η g) (hN₁0 : 0 ≤ N₁) (hL0 : 0 ≤ L)
    (hterm : ∀ p ∈ miPairs k, p.1.abs = k → |∫ X, bracket X ^ η * ∫ V, freeTransport (B'.Dab Wt s
    p.1 0 F) X V * B'.Dab Wt s p.1 0 g X V| ≤ K * N₁ * √((B'.YLamNormSq Q s η (B'.Dab Wt s p.1 0
    g)).toReal))
    (hLsq : B'.YkLamNorm Q Wt s ν k η g ^ 2 = ∑ p ∈ miPairs k, yCoeff ν k p.1 p.2 * (B'.YLamNormSq Q
    s η (B'.Dab Wt s p.1 p.2 g)).toReal) :
    ∀ p ∈ miPairs k, |if p.1.abs = k ∧ p.2 = 0 then ((p.1.abs.factorial : ℝ) / p.1.fact) * ∫ X,
    bracket X ^ η * ∫ V, freeTransport (B'.Dab Wt s p.1 0 F) X V * B'.Dab Wt s p.1 0 g X V else 0| ≤
    K * √(k.factorial : ℝ) * L * N₁ := by
  intro p hp
  split_ifs with hc
  · obtain ⟨hpk, hp2⟩ := hc
    have hfn : 0 < p.1.fact := Nat.pos_of_ne_zero (by
      unfold MI.fact; exact Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.factorial_ne_zero _)
    have hfact : (0 : ℝ) < p.1.fact := by exact_mod_cast hfn
    have hfact1 : (1 : ℝ) ≤ p.1.fact := by exact_mod_cast hfn
    obtain ⟨c, hcdef⟩ : ∃ c, c = ((p.1.abs.factorial : ℝ) / p.1.fact) := ⟨_, rfl⟩
    rw [← hcdef]
    have hc0 : 0 ≤ c := hcdef ▸ by positivity
    have hck : c ≤ k.factorial := by
      rw [hcdef, div_le_iff₀ hfact, hpk]
      nlinarith [Nat.cast_nonneg (α := ℝ) k.factorial]
    have hy : yCoeff ν k p.1 p.2 = c := by
      unfold yCoeff
      rw [hcdef, hp2]
      simp only [FMAux.miabs_zero, Nat.cast_zero, add_zero, hpk, sub_self, zpow_zero, one_mul]
    set l := (B'.YLamNormSq Q s η (B'.Dab Wt s p.1 0 g)).toReal with hl
    have hl0 : 0 ≤ l := ENNReal.toReal_nonneg
    have hcl : c * l ≤ L ^ 2 := by
      rw [hL, hLsq, ← hy]
      have := Finset.single_le_sum (f := fun q : MI × MI ↦ yCoeff ν k q.1 q.2 *
        (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal)
        (fun q _ ↦ mul_nonneg (yCoeff_nonneg_ml hν k q.1 q.2) ENNReal.toReal_nonneg) hp
      simpa only [hp2] using this
    have hsq : c * √l ≤ √(k.factorial : ℝ) * L := by
      have e : c * √l = √c * √(c * l) := by
        rw [Real.sqrt_mul hc0, ← mul_assoc, Real.mul_self_sqrt hc0]
      rw [e]
      exact mul_le_mul (Real.sqrt_le_sqrt hck) ((Real.sqrt_le_sqrt hcl).trans
        (Real.sqrt_sq hL0).le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [abs_mul, abs_of_nonneg hc0]
    calc c * |∫ X, bracket X ^ η * ∫ V, freeTransport (B'.Dab Wt s p.1 0 F) X V *
          B'.Dab Wt s p.1 0 g X V| ≤ c * (K * N₁ * √l) :=
          mul_le_mul_of_nonneg_left (hterm p hp hpk) hc0
      _ = K * N₁ * (c * √l) := by ring
      _ ≤ K * N₁ * (√(k.factorial : ℝ) * L) :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg hK0 hN₁0)
      _ = _ := by ring
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hK0 (Real.sqrt_nonneg _)) hL0) hN₁0

/-- **The top-order cross term loses one derivative of `F`**:
`|Σ_{|α|=k} |α|!/α! ∬ (V·∇_X D_{α,0}F) D_{α,0}g ⟨X⟩^η| ≲ ‖g‖_{Y^k_{Λ,η}} ‖F‖_{Y^{k+1}_η}`
((C.9), `|V|⟨X⟩⁻¹ + ⟨X⟩⁻¹C̄_s⟨V̊⟩ ≲ Λ^{1/2}` (6.1b)). -/
theorem crossTop_le (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)
    (hQ : TransportAdmissible Q B.r) (k : ℕ) (η : ℝ) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ F : PhaseFn, PhaseCalc.Sm F →
      B'.YkNormSq Wt s ν (k + 1) η F < ⊤ → ∀ g, IsPhaseRegular η g →
      |B'.crossTop Wt s k η F g| ≤
        C * B'.YkLamNorm Q Wt s ν k η g * B'.YkNorm Wt s ν (k + 1) η F := by
  have hcom := fun p : MI × MI ↦ commutator_freeTransport B Wt p.1 0
  choose Cc hCc using hcom
  obtain ⟨Cm, hCm⟩ : ∃ Cm, Cm = ∑ p ∈ miPairs k, |Cc p| := ⟨_, rfl⟩
  have hCm0 : 0 ≤ Cm := hCm ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨CΛ, hCΛ⟩ := lam_interp_linear B Q hQ
  obtain ⟨cφ, Cφ, C1φ, hcφ, -, hφb⟩ := SpAux.phi_bounds Wt
  obtain ⟨Cp, hCp, hpair⟩ := abs_pairing_le_lam Q
  obtain ⟨A, hA⟩ : ∃ A, A = |CΛ| * (Cm + 3 / cφ) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ by positivity
  obtain ⟨N, hN⟩ : ∃ N, N = ((miPairs (k + 1)).card : ℝ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ Nat.cast_nonneg _
  obtain ⟨K, hK⟩ : ∃ K, K = A * √N * √Cp := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ by positivity
  refine ⟨((miPairs k).card : ℝ) * K * √(k.factorial : ℝ), by positivity, ?_⟩
  intro B' hB' s hs F hF hfin g hg
  set N₁ := B'.YkNorm Wt s ν (k + 1) η F with hN₁
  set L := B'.YkLamNorm Q Wt s ν k η g with hL
  have hN₁0 : 0 ≤ N₁ := Real.sqrt_nonneg _
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hφpos : ∀ X, 0 < Wt.φ X := fun X ↦
    lt_of_lt_of_le (mul_pos hcφ (bracket_pos X)) (hφb X).1
  obtain ⟨S, hS⟩ : ∃ S : PhaseFn,
      S = fun X V ↦ ∑ q ∈ miPairs (k + 1), |B'.Dab Wt s q.1 q.2 F X V| :=
    ⟨_, rfl⟩
  have hS0 : ∀ X V, 0 ≤ S X V := fun X V ↦ hS ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨G, hG⟩ : ∃ G : PhaseFn, G = fun X V ↦ A * B'.Lam Q s X V ^ (1 / 2 : ℝ) * S X V :=
    ⟨_, rfl⟩
  have hDc : ∀ q : MI × MI, Continuous fun x : Vel 3 × Vel 3 ↦ B'.Dab Wt s q.1 q.2 F x.1 x.2 :=
    fun q ↦ SpAux.continuous_Dab B' Wt s q.1 q.2 hF
  have hSc : Continuous fun x : Vel 3 × Vel 3 ↦ S x.1 x.2 := by
    rw [hS]; exact continuous_finsetSum _ fun q _ ↦ (hDc q).abs
  have hGc : Continuous fun x : Vel 3 × Vel 3 ↦ G x.1 x.2 := by
    rw [hG]
    exact (continuous_const.mul ((B'.continuous_Lam_ml Q s).rpow_const
      fun _ ↦ Or.inr (by norm_num))).mul
      hSc
  -- the pointwise bound on `V·∇_X D_{α,0} F`
  have hptw : ∀ p ∈ miPairs k, p.1.abs = k → ∀ X V,
      |freeTransport (B'.Dab Wt s p.1 0 F) X V| ≤ G X V := by
    intro p hp hpk X V
    have hJ := bracket_pos X
    have hφ := hφpos X
    have h1 := hCc p B' hB' s hs F hF X V
    have hsub : miPairs (p.1.abs + (0 : MI).abs) ⊆ miPairs (k + 1) := fun q hq ↦ by
      have := mem_miPairs_iff_ml.1 hq
      exact mem_miPairs_iff_ml.2 (by simp only [FMAux.miabs_zero] at this; omega)
    have hfil : (∑ q ∈ miPairs (p.1.abs + (0 : MI).abs),
        if q.1.abs + q.2.abs = p.1.abs + (0 : MI).abs then
          |B'.Dab Wt s q.1 q.2 F X V| else 0) ≤ S X V := by
      calc _ ≤ ∑ q ∈ miPairs (p.1.abs + (0 : MI).abs), |B'.Dab Wt s q.1 q.2 F X V| :=
            Finset.sum_le_sum fun q _ ↦ by split_ifs <;> simp
        _ ≤ S X V := by
            rw [hS]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
    have hCcp : Cc p ≤ Cm := hCm ▸ (le_abs_self _).trans
      (Finset.single_le_sum (f := fun p ↦ |Cc p|) (fun _ _ ↦ abs_nonneg _) hp)
    have hcomm : |freeTransport (B'.Dab Wt s p.1 0 F) X V - B'.Dab Wt s p.1 0 (freeTransport F) X V|
        ≤ Cm * B'.Cs s X * bracket X ^ (-1 : ℝ) * bracket (B'.Vring s X V) * S X V := by
      have hc0 : 0 ≤ B'.Cs s X * bracket X ^ (-1 : ℝ) * bracket (B'.Vring s X V) :=
        mul_nonneg (mul_nonneg (B'.Cs_pos s X).le (Real.rpow_nonneg hJ.le _))
          (bracket_pos _).le
      have hT0 : 0 ≤ (∑ q ∈ miPairs (p.1.abs + (0 : MI).abs),
          if q.1.abs + q.2.abs = p.1.abs + (0 : MI).abs then
            |B'.Dab Wt s q.1 q.2 F X V| else 0) :=
        Finset.sum_nonneg fun q _ ↦ by split_ifs <;> simp
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hCcp hc0) hfil hT0 (mul_nonneg hCm0 hc0)
      linarith
    have hft : |B'.Dab Wt s p.1 0 (freeTransport F) X V| ≤ 3 * ‖V‖ * (cφ⁻¹ * bracket X ^ (-1 : ℝ)) *
        S X V := crossTop_le_hft hcφ hφb hF hS hpk V hJ hφ
    have hlam := hCΛ B' hB' s hs X V
    have hS := hS0 X V
    have hJm : 0 ≤ bracket X ^ (-1 : ℝ) := Real.rpow_nonneg hJ.le _
    have hVr := bracket_pos (B'.Vring s X V)
    have hCsp := B'.Cs_pos s X
    have hci : 0 ≤ cφ⁻¹ := (inv_pos.2 hcφ).le
    have hL12 : 0 ≤ B'.Lam Q s X V ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (B'.Lam_nonneg_ml Q s X V) _
    calc |freeTransport (B'.Dab Wt s p.1 0 F) X V|
        ≤ |freeTransport (B'.Dab Wt s p.1 0 F) X V - B'.Dab Wt s p.1 0 (freeTransport F) X V| +
          |B'.Dab Wt s p.1 0 (freeTransport F) X V| := by
          linarith [abs_sub_abs_le_abs_sub (freeTransport (B'.Dab Wt s p.1 0 F) X V)
            (B'.Dab Wt s p.1 0 (freeTransport F) X V)]
      _ ≤ Cm * B'.Cs s X * bracket X ^ (-1 : ℝ) * bracket (B'.Vring s X V) * S X V +
          3 * ‖V‖ * (cφ⁻¹ * bracket X ^ (-1 : ℝ)) * S X V := add_le_add hcomm hft
      _ ≤ (Cm + 3 / cφ) * (bracket X ^ (-1 : ℝ) * (1 + ‖V‖ + B'.Cs s X *
          bracket (B'.Vring s X V))) *
          S X V := by
          have hm1 : 0 ≤ bracket X ^ (-1 : ℝ) * S X V := mul_nonneg hJm hS
          have e : (Cm + 3 / cφ) * (bracket X ^ (-1 : ℝ) * (1 + ‖V‖ + B'.Cs s X *
              bracket (B'.Vring s X V))) * S X V =
              Cm * B'.Cs s X * bracket X ^ (-1 : ℝ) * bracket (B'.Vring s X V) * S X V +
              3 * ‖V‖ * (cφ⁻¹ * bracket X ^ (-1 : ℝ)) * S X V +
              (Cm * (bracket X ^ (-1 : ℝ) * S X V) * (1 + ‖V‖) + 3 * cφ⁻¹ *
                (bracket X ^ (-1 : ℝ) * S X V) * (1 + B'.Cs s X * bracket (B'.Vring s X V))) := by
            ring
          have h0 : 0 ≤ Cm * (bracket X ^ (-1 : ℝ) * S X V) * (1 + ‖V‖) + 3 * cφ⁻¹ *
              (bracket X ^ (-1 : ℝ) * S X V) * (1 + B'.Cs s X * bracket (B'.Vring s X V)) :=
            add_nonneg (mul_nonneg (mul_nonneg hCm0 hm1) (by positivity))
              (mul_nonneg (mul_nonneg (by positivity) hm1) (by positivity))
          rw [e]; linarith
      _ ≤ (Cm + 3 / cφ) * (|CΛ| * B'.Lam Q s X V ^ (1 / 2 : ℝ)) * S X V := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hS
          exact hlam.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hL12)
      _ = G X V := by rw [hG, hA]; ring
  -- the `G`-integral
  have hGsq : ∀ X V, G X V ^ 2 / B'.Lam Q s X V ≤
      A ^ 2 * N * ∑ q ∈ miPairs (k + 1), B'.Dab Wt s q.1 q.2 F X V ^ 2 := by
    intro X V
    have hL := B'.Lam_pos_pt Q s X V
    have e : G X V ^ 2 / B'.Lam Q s X V = A ^ 2 * S X V ^ 2 := by
      rw [hG]
      simp only
      rw [mul_pow, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hL.le]
      field_simp
    have hS2 : S X V ^ 2 ≤ N * ∑ q ∈ miPairs (k + 1), B'.Dab Wt s q.1 q.2 F X V ^ 2 := by
      rw [hS, hN]
      have := sq_sum_le_card_mul_sum_sq (s := miPairs (k + 1))
        (f := fun q : MI × MI ↦ |B'.Dab Wt s q.1 q.2 F X V|)
      simpa only [sq_abs] using this
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left hS2 (sq_nonneg A)
  have hmeasq : ∀ q : MI × MI, Measurable fun x : Vel 3 × Vel 3 ↦
      ENNReal.ofReal (B'.Dab Wt s q.1 q.2 F x.1 x.2 ^ 2) :=
    fun q ↦ ENNReal.measurable_ofReal.comp ((hDc q).pow 2).measurable
  have hIG : ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal (G X V ^ 2 / B'.Lam Q s X
      V) ≤ ENNReal.ofReal (A ^ 2 * N) * B'.YkNormSq Wt s ν (k + 1) η F := crossTop_le_hIG η hν hν1
      hN0 hGsq hmeasq
  have hfinN : B'.YkNormSq Wt s ν (k + 1) η F = ENNReal.ofReal (N₁ ^ 2) := by
    rw [hN₁, YkNorm, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne]
  -- the terms
  have hterm : ∀ p ∈ miPairs k, p.1.abs = k →
      |∫ X, bracket X ^ η * ∫ V, freeTransport (B'.Dab Wt s p.1 0 F) X V * B'.Dab Wt s p.1 0 g X V|
        ≤ K * N₁ * √((B'.YLamNormSq Q s η (B'.Dab Wt s p.1 0 g)).toReal) := by
    intro p hp hpk
    have hgp := B'.isPhaseRegular_Dab Wt hg hs p.1 0
    have h1 := hpair B' s η _ G _ hgp hGc (hptw p hp hpk)
    have hl := B'.YLamNormSq_lt_top_ml Q hgp hs
    obtain ⟨l, hl'⟩ : ∃ l, l = (B'.YLamNormSq Q s η (B'.Dab Wt s p.1 0 g)).toReal := ⟨_, rfl⟩
    rw [← hl']
    have hl0 : 0 ≤ l := hl' ▸ ENNReal.toReal_nonneg
    have h2 : ENNReal.ofReal |∫ X, bracket X ^ η * ∫ V, freeTransport (B'.Dab Wt s p.1 0 F) X V *
        B'.Dab Wt s p.1 0 g X V| ≤ ENNReal.ofReal (A ^ 2 * N * N₁ ^ 2) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (Cp * l) ^ (1 / 2 : ℝ) := by
      refine h1.trans (mul_le_mul' (ENNReal.rpow_le_rpow (hIG.trans (le_of_eq ?_))
        (by norm_num)) (le_of_eq ?_))
      · rw [hfinN, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hN0)]
      · rw [ENNReal.ofReal_mul hCp.le, hl', ENNReal.ofReal_toReal hl.ne]
    have hx : 0 ≤ A ^ 2 * N * N₁ ^ 2 := mul_nonneg (mul_nonneg (sq_nonneg _) hN0) (sq_nonneg _)
    have hy : 0 ≤ Cp * l := mul_nonneg hCp.le hl0
    rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hy (by norm_num),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hx _), ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      show A ^ 2 * N * N₁ ^ 2 = (A * N₁) ^ 2 * N by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg hA0 hN₁0), Real.sqrt_mul hCp.le] at h2
    refine h2.trans (le_of_eq ?_)
    rw [hK]; ring
  -- summation
  obtain ⟨-, hLsq⟩ := B'.YkNorm_sq_eq Q Wt hg hs hν.le k
  have hbound : ∀ p ∈ miPairs k, |if p.1.abs = k ∧ p.2 = 0 then ((p.1.abs.factorial : ℝ) / p.1.fact)
      * ∫ X, bracket X ^ η * ∫ V, freeTransport (B'.Dab Wt s p.1 0 F) X V * B'.Dab Wt s p.1 0 g X V
      else 0| ≤ K * √(k.factorial : ℝ) * L * N₁ :=
        crossTop_le_hbound hν.le hK0 hL hN₁0 hL0 hterm hLsq
  unfold crossTop
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hbound).trans (le_of_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-! ### (6.8c) with absolute values, and the loss-of-derivative bookkeeping -/

/-- `|⟨P_m[(2d_M + d̃_M) F_M(W)], g⟩_{Y^k_η}| ≲ ‖g‖_{Y^k_{Λ,η}} ‖F_M(W)‖_{Y^k_η}` ((6.8c) applied
to `±W`). -/
theorem abs_YkInner_dM_le (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)
    (hQ : TransportAdmissible Q B.r) (k : ℕ) (η : ℝ) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W →
      ∀ g, IsPhaseRegular η g → B'.projMicro s g = g →
      |B'.YkInner Wt s ν k η (B'.projMicro s fun X V ↦
          (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) g| ≤
        C * B'.YkLamNorm Q Wt s ν k η g * B'.YkNorm Wt s ν k η (B'.FM s W) := by
  obtain ⟨C1, hC1⟩ := B.macro_dM_estimate Q Wt hQ k η ν hν hν1
  refine ⟨|C1|, abs_nonneg _, fun B' hB' s hs W hW g hg hm ↦ ?_⟩
  have hneg : (fun X V ↦ (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s (-W) X V) =
      -(fun X V ↦ (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) := by
    funext X V; simp only [FM_neg, Pi.neg_apply, mul_neg]
  have h1 := hC1 B' hB' s hs W hW g hg hm
  have h2 := hC1 B' hB' s hs (-W) (isMacroRegular_neg hW) g hg hm
  rw [hneg, projMicro_neg, YkInner_neg, FM_neg, YkNorm_neg] at h2
  have hLN : 0 ≤ B'.YkLamNorm Q Wt s ν k η g * B'.YkNorm Wt s ν k η (B'.FM s W) :=
    mul_nonneg (B'.YkLamNorm_nonneg_ml Q Wt s ν k η g) (B'.YkNorm_nonneg_ml Wt s ν k η _)
  have h3 : C1 * B'.YkLamNorm Q Wt s ν k η g * B'.YkNorm Wt s ν k η (B'.FM s W) ≤
      |C1| * B'.YkLamNorm Q Wt s ν k η g * B'.YkNorm Wt s ν k η (B'.FM s W) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hLN
  rw [abs_le]
  constructor <;> linarith

/-- `‖g‖_{Y^k_η} ≤ ‖g‖_{Y^{k+1}_η}` for `ν ≤ 1` (the coefficients satisfy
`ν^{|α|+|β|−k} = ν · ν^{|α|+|β|−k−1}`). -/
theorem YkNorm_le_succ (B' : Background) (Wt : SpatialWeight) (s : ℝ) {ν : ℝ} (hν : 0 < ν)
    (hν1 : ν ≤ 1) (k : ℕ) (η : ℝ) {g : PhaseFn} (hfin : B'.YkNormSq Wt s ν (k + 1) η g ≠ ⊤) :
    B'.YkNorm Wt s ν k η g ≤ B'.YkNorm Wt s ν (k + 1) η g := by
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin ?_)
  have hsub : miPairs k ⊆ miPairs (k + 1) := fun q hq ↦
    mem_miPairs_iff_ml.2 ((mem_miPairs_iff_ml.1 hq).trans (Nat.le_succ k))
  refine (Finset.sum_le_sum fun q _ ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by simp)
  gcongr ?_ * _
  refine ENNReal.ofReal_le_ofReal ?_
  unfold yCoeff
  refine mul_le_mul_of_nonneg_right (zpow_le_zpow_right_of_le_one₀ hν hν1 (by push_cast; omega))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- `‖F_M(W)‖_{Y^n_η} < ∞` for macro-regular `W`. -/
theorem YkNormSq_FM_lt_top (B' : Background) (Wt : SpatialWeight) {s : ℝ} (hs : 0 ≤ s)
    (ν : ℝ) (n : ℕ) {η : ℝ} {W : MacroField} (hW : IsMacroRegular η W) :
    B'.YkNormSq Wt s ν n η (B'.FM s W) < ⊤ :=
  ENNReal.sum_lt_top.2 fun q _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (B'.YNormSq_Dab_FM_lt_top Wt hW hs q.1 q.2)

/-! ### Lemma C.13 at odd order -/

/-- If `f` is smooth, then `fderiv ℝ (lapIter k (fun Y ↦ L (f Y))) X v` equals `L (fderiv ℝ
(lapIter k f) X v)`. -/
theorem fderiv_lapIter_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {f : Vel 3 → F}
    (hf : ContDiff ℝ ∞ f) (k : ℕ) (X v : Vel 3) :
    fderiv ℝ (lapIter k (fun Y ↦ L (f Y))) X v = L (fderiv ℝ (lapIter k f) X v) := by
  rw [FMAux.lapIter_clm L hf k]
  have hd := (LapAux.contDiff_lapIter hf k).differentiable (by simp) X
  rw [show (fun X ↦ L (lapIter k f X)) = L ∘ lapIter k f from rfl,
    (L.hasFDerivAt.comp X hd.hasFDerivAt).fderiv]
  rfl

/-- The odd top-order pairing in the coordinates of `F_M`. -/
theorem topPair_odd_eq {W : MacroField} (hW : ContDiff ℝ ∞ W) (k : ℕ) (X : Vel 3) :
    topPair (2 * k + 1) W W X = 3 / 5 * ∑ c : Fin 3, ∑ i,
      fderiv ℝ (lapIter k (FMAux.wc W i)) X (EuclideanSpace.single c 1) ^ 2 := by
  have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
  simp only [topPair, ite_eq_right hodd, show (2 * k + 1) / 2 = k by omega, macroPair]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h1 := fderiv_lapIter_clm (ContinuousLinearMap.fst ℝ (Vel 3) (ℝ × ℝ)) hW k X
    (EuclideanSpace.single c 1)
  have h2 := fderiv_lapIter_clm ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ))) hW k X (EuclideanSpace.single c 1)
  have h3 := fderiv_lapIter_clm ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ))) hW k X (EuclideanSpace.single c 1)
  have hw : ∀ i, fderiv ℝ (lapIter k (FMAux.wc W i)) X (EuclideanSpace.single c 1) =
      fmCoef (fderiv ℝ (lapIter k W) X (EuclideanSpace.single c 1)) i := fun i ↦
    fderiv_lapIter_clm (FMAux.fmL i) hW k X _
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coe_snd', Function.comp_apply] at h1 h2 h3
  simp only [h1, h2, h3, hw, real_inner_self_eq_norm_sq, FMAux.sum_fmCoef_sq]
  ring

/-- `WEAux.G 1 f X` expands as the sum `∑ c : Fin 3, fderiv ℝ f X (EuclideanSpace.single c 1) ^
2`. -/
theorem G_one (f : Vel 3 → ℝ) (X : Vel 3) :
    WEAux.G 1 f X = ∑ c : Fin 3, fderiv ℝ f X (EuclideanSpace.single c 1) ^ 2 := by
  unfold WEAux.G
  rw [← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
  rfl

/-- **Upper bound of Lemma C.13 at odd order `2k + 1`** (as lower integrals). -/
theorem upper_odd (B : Background) (Wt : SpatialWeight) (ν : ℝ) (k : ℕ) (η ϖ : ℝ)
    (hϖ : 0 < ϖ) :
    ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W →
      B'.YkNormSq Wt s ν (2 * k + 1) η (B'.FM s W) ≤ ENNReal.ofReal Cu *
        ∫⁻ X, ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * (2 * k + 1)) *
          topPair (2 * k + 1) W W X + ϖ * macroPair id id W W X)) := by
  obtain ⟨Ku, hKu0, hKu⟩ := FMAux.FM_Dab_L2_le B Wt (2 * k + 1)
  obtain ⟨KE, hKE0, hKE⟩ := WEAux.we_general Wt η (2 * k)
  have hKE' : ∀ u : Vel 3 → ℝ, ContDiff ℝ ∞ u →
      ∫⁻ X, ENNReal.ofReal (bracket X ^ η * FMAux.En Wt (2 * k + 1) u X) ≤ ENNReal.ofReal KE *
        ∫⁻ X, ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * (2 * k + 1)) *
          WEAux.G 1 (lapIter k u) X + u X ^ 2)) := by
    intro u hu
    have h := hKE u hu
    rwa [show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - 2 * k = 1 by omega] at h
  set Y := ∑ p ∈ miPairs (2 * k + 1), |yCoeff ν (2 * k + 1) p.1 p.2| with hY
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set cϖ := 5 / 3 * max 1 ϖ⁻¹ with hcϖ
  have hcϖ0 : 0 ≤ cϖ := by positivity
  refine ⟨Y * (Ku * (KE * cϖ)), by positivity, fun B' hB' s hs W hW ↦ ?_⟩
  have hcW := hW.1
  set n := 2 * k + 1
  set I : Vel 3 → ℝ := fun X ↦ bracket X ^ η * (Wt.φ X ^ (2 * n) * topPair n W W X +
    ϖ * macroPair id id W W X) with hI
  set G := ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
    ENNReal.ofReal (Ku * ∑ i, FMAux.En Wt n (FMAux.wc W i) X) with hG
  have h1 : B'.YkNormSq Wt s ν n η (B'.FM s W) ≤ ENNReal.ofReal Y * G := by
    unfold YkNormSq
    rw [hY, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    gcongr
    · exact le_abs_self _
    · unfold YNormSq
      exact lintegral_mono fun X ↦ by gcongr; exact hKu B' hB' s hs W hcW X p hp
  have hEn : ∀ i, Measurable fun X ↦ ENNReal.ofReal (bracket X ^ η *
      FMAux.En Wt n (FMAux.wc W i) X) :=
    fun i ↦ ENNReal.measurable_ofReal.comp ((contDiff_bracket_rpow η).continuous.mul
      (FMAux.continuous_En Wt _ (FMAux.contDiff_wc hcW i))).measurable
  have h2 : G = ENNReal.ofReal Ku * ∑ i, ∫⁻ X, ENNReal.ofReal (bracket X ^ η *
      FMAux.En Wt n (FMAux.wc W i) X) := by
    rw [hG, ← lintegral_finsetSum _ fun i _ ↦ hEn i, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    refine lintegral_congr fun X ↦ ?_
    have hJ := Real.rpow_nonneg (bracket_pos X).le η
    rw [← ENNReal.ofReal_mul hJ,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg hJ (FMAux.En_nonneg _ _ _ _),
      ← ENNReal.ofReal_mul hKu0]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hR : ∀ i, Measurable fun X ↦ ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * n) *
      WEAux.G 1 (lapIter k (FMAux.wc W i)) X + FMAux.wc W i X ^ 2)) := fun i ↦
    ENNReal.measurable_ofReal.comp ((contDiff_bracket_rpow η).continuous.mul
      (((Wt.contDiff.continuous.pow _).mul (WEAux.continuous_G
        (FMAux.contDiff_lapIter_wc hcW k i) 1)).add
        ((FMAux.contDiff_wc hcW i).continuous.pow 2))).measurable
  have h3 : ∑ i, ∫⁻ X, ENNReal.ofReal (bracket X ^ η * FMAux.En Wt n (FMAux.wc W i) X) ≤
      ENNReal.ofReal KE * ∫⁻ X, ENNReal.ofReal (cϖ * I X) := by
    calc ∑ i, ∫⁻ X, ENNReal.ofReal (bracket X ^ η * FMAux.En Wt n (FMAux.wc W i) X)
        ≤ ∑ i, ENNReal.ofReal KE * ∫⁻ X, ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * n) *
          WEAux.G 1 (lapIter k (FMAux.wc W i)) X + FMAux.wc W i X ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hKE' _ (FMAux.contDiff_wc hcW i)
      _ = ENNReal.ofReal KE * ∫⁻ X, ∑ i, ENNReal.ofReal (bracket X ^ η *
          (Wt.φ X ^ (2 * n) * WEAux.G 1 (lapIter k (FMAux.wc W i)) X +
            FMAux.wc W i X ^ 2)) := by
          rw [← Finset.mul_sum, lintegral_finsetSum _ fun i _ ↦ hR i]
      _ ≤ _ := by
          gcongr with X
          have hJ := Real.rpow_nonneg (bracket_pos X).le η
          have hφ0 : 0 ≤ Wt.φ X ^ (2 * n) := by
            obtain ⟨c, C, hc, h⟩ := Wt.comparable
            exact pow_nonneg (le_trans (by have := bracket_pos X; positivity) (h X).1) _
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by
            have := WEAux.G_nonneg 1 (lapIter k (FMAux.wc W i)) X; positivity]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hI]
          simp only
          rw [topPair_odd_eq hcW, FMAux.macroPair_eq]
          set A := ∑ i, WEAux.G 1 (lapIter k (FMAux.wc W i)) X
          set Bs := ∑ i, FMAux.wc W i X ^ 2
          have hAe : ∑ c : Fin 3, ∑ i, fderiv ℝ (lapIter k (FMAux.wc W i)) X
              (EuclideanSpace.single c 1) ^ 2 = A := by
            simp only [A, G_one]; exact Finset.sum_comm
          rw [hAe]
          have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ WEAux.G_nonneg _ _ _
          have hB0 : 0 ≤ Bs := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have e : ∑ i, bracket X ^ η * (Wt.φ X ^ (2 * n) * WEAux.G 1 (lapIter k (FMAux.wc W i)) X +
              FMAux.wc W i X ^ 2) = bracket X ^ η * (Wt.φ X ^ (2 * n) * A + Bs) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [e]
          have hm1 : (1 : ℝ) ≤ max 1 ϖ⁻¹ := le_max_left _ _
          have hm2 : ϖ⁻¹ ≤ max 1 ϖ⁻¹ := le_max_right _ _
          have hBs : Bs ≤ max 1 ϖ⁻¹ * (ϖ * Bs) := by
            calc Bs = ϖ⁻¹ * (ϖ * Bs) := by field_simp
              _ ≤ _ := by gcongr
          rw [hcϖ]
          have hφA : 0 ≤ Wt.φ X ^ (2 * n) * A := mul_nonneg hφ0 hA0
          nlinarith [mul_le_mul_of_nonneg_left hm1 hφA, mul_nonneg hJ hφA,
            mul_le_mul_of_nonneg_left hBs hJ,
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm1 hφA) hJ]
  have hI0 : ∫⁻ X, ENNReal.ofReal (cϖ * I X) = ENNReal.ofReal cϖ *
      ∫⁻ X, ENNReal.ofReal (I X) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun X ↦ ?_
    rw [ENNReal.ofReal_mul hcϖ0]
  calc _ ≤ ENNReal.ofReal Y * G := h1
    _ ≤ ENNReal.ofReal Y * (ENNReal.ofReal Ku * (ENNReal.ofReal KE *
        (ENNReal.ofReal cϖ * ∫⁻ X, ENNReal.ofReal (I X)))) := by
        rw [h2, ← hI0]; gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul hY0, ENNReal.ofReal_mul hKu0, ENNReal.ofReal_mul hKE0]
        ring

/-- The odd-order `X^{2k+1}_η` integrand is nonnegative and integrable for macro-regular `W`. -/
theorem integrand_facts_odd (Wt : SpatialWeight) (k : ℕ) (η ϖ : ℝ) (hϖ : 0 ≤ ϖ)
    {W : MacroField} (hW : IsMacroRegular η W) :
    (∀ X, 0 ≤ bracket X ^ η * (Wt.φ X ^ (2 * (2 * k + 1)) * topPair (2 * k + 1) W W X +
      ϖ * macroPair id id W W X)) ∧
    Integrable (fun X ↦ bracket X ^ η * (Wt.φ X ^ (2 * (2 * k + 1)) * topPair (2 * k + 1) W W X +
      ϖ * macroPair id id W W X)) := by
  obtain ⟨cφ, Cφ, C1, hcφ, hC1, hφ⟩ := SpAux.phi_bounds Wt
  set Cp := max Cφ 0 with hCp
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  set Lm := ∑ j, ‖FMAux.fmL j‖ with hLm
  have hLm0 : 0 ≤ Lm := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hcW := hW.1
  set n := 2 * k + 1
  have hT : ∀ X, topPair n W W X = 3 / 5 * ∑ c : Fin 3, ∑ i,
      fderiv ℝ (lapIter k (FMAux.wc W i)) X (EuclideanSpace.single c 1) ^ 2 :=
    topPair_odd_eq hcW k
  have hM : ∀ X, macroPair id id W W X = 3 / 5 * ∑ i, FMAux.wc W i X ^ 2 :=
    FMAux.macroPair_eq W
  have hnn : ∀ X : Vel 3, 0 ≤ bracket X ^ η * (Wt.φ X ^ (2 * n) * topPair n W W X +
      ϖ * macroPair id id W W X) := by
    intro X
    rw [hT, hM]
    have hφ0 : 0 ≤ Wt.φ X := le_trans (mul_nonneg hcφ.le (bracket_pos X).le) (hφ X).1
    have := Real.rpow_nonneg (bracket_pos X).le η
    positivity
  refine ⟨hnn, ?_⟩
  have hdc : ∀ i (c : Fin 3), Continuous fun X ↦
      fderiv ℝ (lapIter k (FMAux.wc W i)) X (EuclideanSpace.single c 1) := fun i c ↦
    ((FMAux.contDiff_lapIter_wc hcW k i).continuous_fderiv (by simp)).clm_apply
      continuous_const
  have hcont : Continuous (fun X ↦ bracket X ^ η * (Wt.φ X ^ (2 * n) *
      topPair n W W X + ϖ * macroPair id id W W X)) := by
    have hmacro : Continuous (macroPair id id W W) := by
      have hsum : Continuous (fun X ↦ ∑ i, FMAux.wc W i X ^ 2) :=
        continuous_finsetSum Finset.univ fun i _ ↦ by
          exact ((FMAux.contDiff_wc hcW i).continuous.pow 2)
      have he := funext hM
      rw [he]
      exact continuous_const.mul hsum
    simp_rw [hT]
    exact (contDiff_bracket_rpow η).continuous.mul (((Wt.contDiff.continuous.pow _).mul
      (continuous_const.mul (continuous_finsetSum _ fun c _ ↦ continuous_finsetSum _
        fun i _ ↦ (hdc i c).pow 2))).add (continuous_const.mul hmacro))
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)]
  set c1 := Cp ^ (2 * n) * (9 * Lm ^ 2 * 9 ^ k) with hc1
  set c2 := ϖ * (3 * Lm ^ 2) with hc2
  have hc10 : 0 ≤ c1 := by rw [hc1]; positivity
  have hc20 : 0 ≤ c2 := by rw [hc2]; positivity
  have hpt : ∀ X : Vel 3, bracket X ^ η * (Wt.φ X ^ (2 * n) * topPair n W W X +
      ϖ * macroPair id id W W X) ≤
      c1 * (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n W X‖ ^ 2) +
      c2 * (bracket X ^ (η + 2 * ((0 : ℕ) : ℝ)) * ‖iteratedFDeriv ℝ 0 W X‖ ^ 2) := by
    intro X
    have hJ := bracket_pos X
    have hJη := Real.rpow_nonneg hJ.le η
    have hφ0 : 0 ≤ Wt.φ X := le_trans (mul_nonneg hcφ.le hJ.le) (hφ X).1
    have hφX : Wt.φ X ^ (2 * n) ≤ Cp ^ (2 * n) * bracket X ^ (2 * n) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hφ0 ((hφ X).2.1.trans (by gcongr; exact le_max_left _ _)) _
    have hTb : topPair n W W X ≤ 9 * Lm ^ 2 * 9 ^ k * ‖iteratedFDeriv ℝ n W X‖ ^ 2 := by
      rw [hT]
      have hv : ‖fderiv ℝ (lapIter k W) X‖ ≤ 3 ^ k * ‖iteratedFDeriv ℝ n W X‖ := by
        have := LapAux.norm_iteratedFDeriv_lapIter_le hcW k 1 X
        rwa [norm_iteratedFDeriv_one, show 1 + 2 * k = n by omega] at this
      have hi : ∀ i (c : Fin 3), fderiv ℝ (lapIter k (FMAux.wc W i)) X
          (EuclideanSpace.single c 1) ^ 2 ≤ Lm ^ 2 * (3 ^ k * ‖iteratedFDeriv ℝ n W X‖) ^ 2 := by
        intro i c
        have e := fderiv_lapIter_clm (FMAux.fmL i) hcW k X (EuclideanSpace.single c 1)
        have e' : fderiv ℝ (lapIter k (FMAux.wc W i)) X (EuclideanSpace.single c 1) =
            fmCoef (fderiv ℝ (lapIter k W) X (EuclideanSpace.single c 1)) i := e
        rw [e', ← sq_abs, ← mul_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ((FMAux.abs_fmCoef_le i _).trans
          (mul_le_mul_of_nonneg_left ?_ hLm0)) 2
        refine ((fderiv ℝ (lapIter k W) X).le_opNorm _).trans ?_
        simpa using hv
      calc 3 / 5 * ∑ c : Fin 3, ∑ i, fderiv ℝ (lapIter k (FMAux.wc W i)) X
            (EuclideanSpace.single c 1) ^ 2 ≤ 3 / 5 * ∑ _c : Fin 3, ∑ _i : Fin 5,
            Lm ^ 2 * (3 ^ k * ‖iteratedFDeriv ℝ n W X‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦
              Finset.sum_le_sum fun i _ ↦ hi i c) (by norm_num)
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [mul_pow, ← pow_mul, show ((3 : ℝ) ^ (k * 2)) = 9 ^ k by
              rw [mul_comm, pow_mul]; norm_num]
            push_cast; ring
    have hMb : macroPair id id W W X ≤ 3 * Lm ^ 2 * ‖iteratedFDeriv ℝ 0 W X‖ ^ 2 := by
      rw [hM, norm_iteratedFDeriv_zero]
      have hi : ∀ i, FMAux.wc W i X ^ 2 ≤ (Lm * ‖W X‖) ^ 2 := fun i ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (FMAux.abs_fmCoef_le i _) 2
      calc 3 / 5 * ∑ i, FMAux.wc W i X ^ 2 ≤ 3 / 5 * ∑ _i : Fin 5, (Lm * ‖W X‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hi i) (by norm_num)
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have e1 : bracket X ^ (η + 2 * (n : ℝ)) = bracket X ^ η * bracket X ^ (2 * n) := by
      rw [Real.rpow_add hJ, ← Real.rpow_natCast]; congr 2; push_cast; ring
    have e2 : bracket X ^ (η + 2 * ((0 : ℕ) : ℝ)) = bracket X ^ η := by simp
    rw [e1, e2]
    have hT0 : 0 ≤ topPair n W W X := by rw [hT]; positivity
    calc bracket X ^ η * (Wt.φ X ^ (2 * n) * topPair n W W X + ϖ * macroPair id id W W X)
        ≤ bracket X ^ η * ((Cp ^ (2 * n) * bracket X ^ (2 * n)) *
          (9 * Lm ^ 2 * 9 ^ k * ‖iteratedFDeriv ℝ n W X‖ ^ 2) +
          ϖ * (3 * Lm ^ 2 * ‖iteratedFDeriv ℝ 0 W X‖ ^ 2)) := by gcongr
      _ = _ := by rw [hc1, hc2]; ring
  have hm : Measurable (fun X : Vel 3 ↦ ENNReal.ofReal
      (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n W X‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (((contDiff_bracket_rpow _).continuous.mul
      ((hcW.continuous_iteratedFDeriv (BDn.natCast_le_top _)).norm.pow 2)).measurable)
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * n) * topPair n W W X +
        ϖ * macroPair id id W W X))
      ≤ ∫⁻ X, (ENNReal.ofReal c1 * ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
          ‖iteratedFDeriv ℝ n W X‖ ^ 2) + ENNReal.ofReal c2 *
          ENNReal.ofReal (bracket X ^ (η + 2 * ((0 : ℕ) : ℝ)) * ‖iteratedFDeriv ℝ 0 W X‖ ^ 2)) := by
        refine lintegral_mono fun X ↦ ?_
        have hJ := bracket_pos X
        rw [← ENNReal.ofReal_mul hc10, ← ENNReal.ofReal_mul hc20,
          ← ENNReal.ofReal_add (mul_nonneg hc10 (by positivity))
            (mul_nonneg hc20 (by positivity))]
        exact ENNReal.ofReal_le_ofReal (hpt X)
    _ < ⊤ := by
        rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hW.2 n),
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hW.2 0)⟩

/-- **Lemma C.13 at odd order `k + 1`** (upper bound). For even `k`,
`‖F_M(W)‖_{Y^{k+1}_η} ≲ ‖W‖_{X^{k+1}_η}`, uniformly in `s ≥ 0` and `R₀`: as for even orders,
`D_{α,β}F_M(W) = Σᵢ Σ_{γ ≤ α} (φ₁^{|γ|}∂^γ cᵢ(W)) D_{α−γ,β}Φᵢ` with `‖D_{α',β}Φᵢ‖_{L²_V} ≲ 1`
((C.20), (C.24)), and the weighted elliptic estimate
`Σ_{|γ| ≤ 2n+1} ‖φ₁^{|γ|}∂^γ w‖_{L²_η} ≲ ‖φ₁^{2n+1}∇Δⁿw‖_{L²_η} + ‖w‖_{L²_η}` (integration by parts
against the weights `φ₁^{2j}⟨X⟩^η`, (4.4a)). -/
theorem YkNorm_FM_le_odd (B : Background) (Wt : SpatialWeight) {ν : ℝ} (hν : 0 < ν) {k : ℕ}
    (hk : Even k) (η ϖ : ℝ) (hϖ : 0 < ϖ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W →
      B'.YkNorm Wt s ν (k + 1) η (B'.FM s W) ≤ C * XnNorm Wt (k + 1) η ϖ W := by
  have _ := hν
  obtain ⟨m, rfl⟩ := hk
  obtain ⟨Cu, hCu0, hCu⟩ := upper_odd B Wt ν m η ϖ hϖ
  refine ⟨√Cu, Real.sqrt_nonneg _, fun B' hB' s hs W hW ↦ ?_⟩
  rw [show m + m + 1 = 2 * m + 1 by ring]
  obtain ⟨hnn, hint⟩ := integrand_facts_odd Wt m η ϖ hϖ.le hW
  set Xi := XnInner Wt (2 * m + 1) η ϖ W W with hXi
  have hXl : ENNReal.ofReal Xi = ∫⁻ X, ENNReal.ofReal (bracket X ^ η *
      (Wt.φ X ^ (2 * (2 * m + 1)) * topPair (2 * m + 1) W W X + ϖ * macroPair id id W W X)) :=
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)
  set Y := B'.YkNormSq Wt s ν (2 * m + 1) η (B'.FM s W) with hY
  have hYu : Y ≤ ENNReal.ofReal (Cu * Xi) := by
    rw [ENNReal.ofReal_mul hCu0, hXl]; exact hCu B' hB' s hs W hW
  have hY1 : Y.toReal ≤ Cu * Xi :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCu0 (integral_nonneg hnn)) hYu
  change √Y.toReal ≤ √Cu * √Xi
  rw [← Real.sqrt_mul hCu0]
  exact Real.sqrt_le_sqrt hY1

end CrossAux

end Background

end KineticTheory.Implosion

end
