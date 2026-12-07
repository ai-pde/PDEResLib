import PDEResearchLib.KineticTheory.Landau.Implosion.CollisionEnergy.T81Embedding
import PDEResearchLib.KineticTheory.Landau.Implosion.CollisionEnergy.L55Commutator

/-!
# Theorem 8.1 (BCGJVY §8)

The pointwise-in-`X` estimate (8.5) (`T81.slice_bound`), `T81.low_core`, `T81.high_core`, and

* `nonlinear_low` (8.2a), `nonlinear_high` (8.2b);
* `landau_nonlinear`: the field `CollisionYEstimates.nonlinear`.

(8.4a), (8.4b) (`nonlinear_macro`, `nonlinear_macro'`) and `landauYEstimates` are in
`T81Macro.lean` (moved there 2026-11-16).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_pos bracket_rpow_split continuous_bracket one_le_bracket)

variable {γ : ℝ}

/-- The standard orthonormal coordinate basis of velocity space. -/
local notation "𝔟" => EuclideanSpace.basisFun (Fin 3) ℝ

namespace T81


open Filter KineticTheory.Implosion.PhaseCalc
open scoped ContDiff

variable (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ) (B : Background)
  (Wt : SpatialWeight)

/-! #### The pointwise-in-`X` estimate (8.5) -/

omit hγ hc ht B Wt in
/-- If `η' ≤ η` and `f` belongs to the phase regularity class of spatial weight exponent `η`, then
`f` belongs to the phase regularity class of spatial weight exponent `η'`. -/
theorem isPhaseRegular_mono {η η' : ℝ} (h : η' ≤ η) {f : PhaseFn} (hf : IsPhaseRegular η f) :
    IsPhaseRegular η' f := by
  refine ⟨hf.1, fun α β m => lt_of_le_of_lt (lintegral_mono fun X => lintegral_mono fun V =>
    ENNReal.ofReal_le_ofReal ?_) (hf.2 α β m)⟩
  have hJ := one_le_bracket X
  have h1 : bracket X ^ (η' + 2 * α.abs) ≤ bracket X ^ (η + 2 * α.abs) :=
    Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
  have := sq_nonneg (pdXV α β f X V)
  have h2 : 0 ≤ bracket V ^ m := pow_nonneg (bracket_pos V).le m
  gcongr

/-- If `g` belongs to the phase regularity class of spatial weight exponent `η`, then `B'.Dab Wt s
α β g X` is a Schwartz function. -/
theorem isSchwartzFn_Dab_slice {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (B' : Background)
    (s : ℝ) (α β : MI) (X : Vel 3) : IsSchwartzFn (B'.Dab Wt s α β g X) := by
  have hL := L55.locDecay_of_phaseRegular hg
  have e : B'.Dab Wt s α β g X = fun V => L55.wt B' Wt s (PhaseEmbedding.idxList α β) X *
      PhaseCalc.ddL ((PhaseEmbedding.idxList α β).map PhaseEmbedding.ed) g X V :=
    funext fun V => L55.Dab_eq_wt_ddL Wt hg.1 B' s α β X V
  rw [e]
  exact isSchwartzFn_const_mul (L55.isSchwartzFn_of_locDecay (L55.locDecay_ddL hL _) X) _

/-- **(8.5)**: at every `X`, `|⟨D_{α,β}N(f, g), D_{α,β}h⟩_V| ≲ Σ C̄_s^{−3} ‖D_{α₁,β₁}f‖_{L²}
‖D_{α₂,β₂}g‖_σ ‖D_{α,β}h‖_σ` over the Leibniz pairs (Lemma 5.4 for the main term, Lemma 5.5 for
the commutator). -/
theorem slice_bound (α β : MI) {η₁ η₂ η : ℝ} : ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
    ∀ f g h : PhaseFn, IsPhaseRegular η₁ f → IsPhaseRegular η₂ g → IsPhaseRegular η h → ∀ X,
      |∫ V, B'.Dab Wt s α β (B'.nonlinColl (landau γ hγ hc ht) s f g) X V *
          B'.Dab Wt s α β h X V| ≤
        C * ∑ q ∈ leibnizPairs α β, (B'.Cs s X)⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 f X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s q.2.1 q.2.2 g X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s α β h X) := by
  obtain ⟨C₁, hC₁⟩ := commutator_nonlinColl_right hγ hc ht B Wt α β (η := min η₁ η₂)
  obtain ⟨C₂, hC₂0, hC₂⟩ := abs_integral_nonlinColl_le hγ
  refine ⟨|C₁| + C₂, by positivity, fun B' hB' s hs f g h hf hg hh X => ?_⟩
  have hf' := isPhaseRegular_mono (min_le_left η₁ η₂) hf
  have hg' := isPhaseRegular_mono (min_le_right η₁ η₂) hg
  have hfX := L55.isSchwartzFn_of_locDecay (L55.locDecay_of_phaseRegular hf) X
  have hDg := isSchwartzFn_Dab_slice Wt hg B' s α β X
  have hDh := isSchwartzFn_Dab_slice Wt hh B' s α β X
  set c := B'.Cs s X
  set u := B'.Ubar X
  set T : (MI × MI) × (MI × MI) → ℝ := fun q => c⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 f X) *
    sigmaLoc γ c u (B'.Dab Wt s q.2.1 q.2.2 g X) * sigmaLoc γ c u (B'.Dab Wt s α β h X)
  have hT0 : ∀ q, 0 ≤ T q := fun q => by
    have := Real.sqrt_nonneg (l2NormSq (B'.Dab Wt s q.1.1 q.1.2 f X)).toReal
    have := Real.sqrt_nonneg (sigmaLocSq γ c u (B'.Dab Wt s q.2.1 q.2.2 g X)).toReal
    have := Real.sqrt_nonneg (sigmaLocSq γ c u (B'.Dab Wt s α β h X)).toReal
    have := B'.Cs_pos s X
    simp only [T]; unfold l2Norm sigmaLoc; positivity
  have hsum0 : 0 ≤ ∑ q ∈ leibnizPairs α β, T q := Finset.sum_nonneg fun q _ => hT0 q
  -- the main term
  have hq₀ : (((0 : MI), (0 : MI)), (α, β)) ∈ leibnizPairs α β := by
    simp only [leibnizPairs, Finset.mem_filter, Finset.mem_product, PhaseCalc.mem_miPairs]
    refine ⟨⟨by simp [MI.abs], le_rfl⟩, fun i => by simp⟩
  have hI : |∫ V, B'.nonlinColl (landau γ hγ hc ht) s f (B'.Dab Wt s α β g) X V *
      B'.Dab Wt s α β h X V| ≤ C₂ * ∑ q ∈ leibnizPairs α β, T q := by
    refine (hC₂ hc ht B' s X f (B'.Dab Wt s α β g) (B'.Dab Wt s α β h X) hfX hDg hDh).trans ?_
    have e : C₂ * c⁻¹ ^ 3 * l2Norm (f X) * sigmaLoc γ c u (B'.Dab Wt s α β g X) *
        sigmaLoc γ c u (B'.Dab Wt s α β h X) = C₂ * T (((0 : MI), (0 : MI)), (α, β)) := by
      simp only [T, L55.Dab_zero]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun q _ => hT0 q) hq₀) hC₂0
  have hII : |∫ V, (B'.Dab Wt s α β (B'.nonlinColl (landau γ hγ hc ht) s f g) X V -
      B'.nonlinColl (landau γ hγ hc ht) s f (B'.Dab Wt s α β g) X V) *
        B'.Dab Wt s α β h X V| ≤ |C₁| * ∑ q ∈ leibnizPairs α β, T q := by
    refine (hC₁ B' hB' s hs f g hf' hg' _ hDh X).trans ?_
    calc C₁ * ∑ q ∈ (leibnizPairs α β).filter (fun q => q.2 ≠ (α, β)), T q
        ≤ |C₁| * ∑ q ∈ (leibnizPairs α β).filter (fun q => q.2 ≠ (α, β)), T q :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Finset.sum_nonneg fun q _ => hT0 q)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun q _ _ => hT0 q) (abs_nonneg _)
  by_cases hA : Integrable fun V => B'.Dab Wt s α β (B'.nonlinColl (landau γ hγ hc ht) s f g) X V *
      B'.Dab Wt s α β h X V
  · have hB := integrable_nonlinColl_mul hγ hc ht B' s X (g := B'.Dab Wt s α β g) hfX hDg hDh
    have e : ∫ V, B'.Dab Wt s α β (B'.nonlinColl (landau γ hγ hc ht) s f g) X V *
        B'.Dab Wt s α β h X V =
        (∫ V, (B'.Dab Wt s α β (B'.nonlinColl (landau γ hγ hc ht) s f g) X V -
          B'.nonlinColl (landau γ hγ hc ht) s f (B'.Dab Wt s α β g) X V) *
            B'.Dab Wt s α β h X V) +
        ∫ V, B'.nonlinColl (landau γ hγ hc ht) s f (B'.Dab Wt s α β g) X V *
          B'.Dab Wt s α β h X V := by
      have hAB : Integrable fun V =>
          (B'.Dab Wt s α β (B'.nonlinColl (landau γ hγ hc ht) s f g) X V -
            B'.nonlinColl (landau γ hγ hc ht) s f (B'.Dab Wt s α β g) X V) *
              B'.Dab Wt s α β h X V := by
        refine (hA.sub hB).congr (Eventually.of_forall fun V => ?_)
        simp only [Pi.sub_apply]; ring
      rw [← integral_add hAB hB]
      congr 1; funext V; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    calc _ ≤ |C₁| * ∑ q ∈ leibnizPairs α β, T q + C₂ * ∑ q ∈ leibnizPairs α β, T q :=
          add_le_add hII hI
      _ = _ := by ring
  · rw [integral_undef hA, abs_zero]; positivity

/-- Cauchy–Schwarz in `X` for a pointwise product bound. -/
theorem lintegral_ofReal_le_mul_sqrt_mul_sqrt {F1 F2 Z : Vel 3 → ℝ} (h1 : ∀ X, 0 ≤ F1 X)
    (h2 : ∀ X, 0 ≤ F2 X) (m1 : Measurable F1) (m2 : Measurable F2) {S : ℝ} (hS : 0 ≤ S)
    (hZ : ∀ X, Z X ≤ S * F1 X * F2 X)
    (f1 : (∫⁻ X, ENNReal.ofReal (F1 X ^ 2)) ≠ ⊤) (f2 : (∫⁻ X, ENNReal.ofReal (F2 X ^ 2)) ≠ ⊤) :
    (∫⁻ X, ENNReal.ofReal (Z X)) ≤ ENNReal.ofReal
      (S * √(∫⁻ X, ENNReal.ofReal (F1 X ^ 2)).toReal *
        √(∫⁻ X, ENNReal.ofReal (F2 X ^ 2)).toReal) := by
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (f := fun X => ENNReal.ofReal (F1 X)) (g := fun X => ENNReal.ofReal (F2 X))
    m1.ennreal_ofReal.aemeasurable m2.ennreal_ofReal.aemeasurable
  have e1 : ∀ F : Vel 3 → ℝ, (∀ X, 0 ≤ F X) →
      (∫⁻ X, ENNReal.ofReal (F X) ^ (2 : ℝ)) = ∫⁻ X, ENNReal.ofReal (F X ^ 2) := fun F hF => by
    refine lintegral_congr fun X => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (hF X) (by norm_num)]; norm_cast
  rw [e1 F1 h1, e1 F2 h2] at hH
  have hle : (∫⁻ X, ENNReal.ofReal (Z X)) ≤ ENNReal.ofReal S *
      ((∫⁻ X, ENNReal.ofReal (F1 X ^ 2)) ^ (1 / (2 : ℝ)) *
        (∫⁻ X, ENNReal.ofReal (F2 X ^ 2)) ^ (1 / (2 : ℝ))) := by
    calc (∫⁻ X, ENNReal.ofReal (Z X))
        ≤ ∫⁻ X, ENNReal.ofReal S * (ENNReal.ofReal (F1 X) * ENNReal.ofReal (F2 X)) :=
          lintegral_mono fun X => by
            rw [← ENNReal.ofReal_mul (h1 X), ← ENNReal.ofReal_mul hS]
            exact ENNReal.ofReal_le_ofReal ((hZ X).trans (le_of_eq (by ring)))
      _ = ENNReal.ofReal S * ∫⁻ X, ENNReal.ofReal (F1 X) * ENNReal.ofReal (F2 X) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_of_nonneg_left hH zero_le
  have hfin : ENNReal.ofReal S * ((∫⁻ X, ENNReal.ofReal (F1 X ^ 2)) ^ (1 / (2 : ℝ)) *
      (∫⁻ X, ENNReal.ofReal (F2 X ^ 2)) ^ (1 / (2 : ℝ))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) f1)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) f2))
  refine hle.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hS, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_assoc]


omit hγ hc ht B in
/-- If `g` is jointly smooth, then `B'.Dab Wt s α β g` is jointly smooth. -/
theorem sm_Dab (B' : Background) (s : ℝ) {g : PhaseFn} (hg : Sm g) (α β : MI) :
    Sm (B'.Dab Wt s α β g) := by
  have e : B'.Dab Wt s α β g = (fun X (_ : Vel 3) => Wt.φ X ^ α.abs * B'.Cs s X ^ β.abs) *
      pdXV α β g := by
    funext X V; rfl
  rw [e, pdXV_eq hg]
  exact L55.sm_mul (((Wt.contDiff.pow _).mul ((Background.SpAux.contDiff_Cs B' s).pow _)).comp
    contDiff_fst) (hg.ddLs _)

omit hc ht B Wt in
include hγ in
/-- If `G X` is a Schwartz function, then `sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (G X)` is finite.
-/
theorem sigmaLocSq_slice_ne_top (B' : Background) (s : ℝ) {G : PhaseFn} (X : Vel 3)
    (hG : IsSchwartzFn (G X)) : sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (G X) ≠ ⊤ := by
  have h := landauDissNormSq_lt_top hγ (isSchwartzFn_ref hG (B'.Cs_pos s X).ne' (B'.Ubar X))
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.ne

omit B Wt in
/-- `∫⁻ (⟨X⟩^{η/2} ‖G(X)‖_σ)² = ‖G‖²_{Y_{Λ,η}}`. -/
theorem lintegral_sigma_sq (B' : Background) (s η : ℝ) {G : PhaseFn}
    (hG : ∀ X, IsSchwartzFn (G X)) :
    (∫⁻ X, ENNReal.ofReal ((bracket X ^ (η / 2) * sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (G X)) ^ 2)) =
      B'.YLamNormSq (landau γ hγ hc ht) s η G := by
  unfold Background.YLamNormSq
  refine lintegral_congr fun X => ?_
  have hJ := bracket_pos X
  rw [sigmaNormSq_landau, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hJ.le, sigmaLoc,
    Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal (sigmaLocSq_slice_ne_top hγ B' s X (hG X))]
  congr 2; push_cast; ring_nf

omit hγ hc ht B in
/-- If `∀ X, l2NormSq (F X) ≠ ⊤`, then `(∫⁻ X, ENNReal.ofReal ((bracket X ^ (η / 2) * l2Norm (F
X)) ^ 2))` equals `YNormSq η F`. -/
theorem lintegral_l2_sq (η : ℝ) {F : PhaseFn} (hF : ∀ X, l2NormSq (F X) ≠ ⊤) :
    (∫⁻ X, ENNReal.ofReal ((bracket X ^ (η / 2) * l2Norm (F X)) ^ 2)) = YNormSq η F := by
  unfold YNormSq
  refine lintegral_congr fun X => ?_
  have hJ := bracket_pos X
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hJ.le, l2Norm,
    Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal (hF X)]
  congr 2; push_cast; ring_nf

omit B in
/-- If `g` belongs to the phase regularity class of spatial weight exponent `η` and `0 ≤ s`, then
`B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s q.1 q.2 g)` is finite. -/
theorem YLam_single_ne_top {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (B' : Background)
    {s : ℝ} (hs : 0 ≤ s) (q : MI × MI) :
    B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s q.1 q.2 g) ≠ ⊤ := by
  have hfin := YkLamNormSq_lt_top hγ hc ht Wt hg B' hs 1 (q.1.abs + q.2.abs)
  have hq : q ∈ miPairs (q.1.abs + q.2.abs) := by rw [PhaseCalc.mem_miPairs]
  have h1 := Implosion.Background.CrossAux.one_le_yCoeff (ν := 1) one_pos le_rfl hq
  refine ne_top_of_le_ne_top hfin.ne ?_
  unfold Background.YkLamNormSq
  refine le_trans ?_ (Finset.single_le_sum (f := fun p : MI × MI => ENNReal.ofReal
    (Background.yCoeff 1 (q.1.abs + q.2.abs) p.1 p.2) * B'.YLamNormSq (landau γ hγ hc ht) s η
      (B'.Dab Wt s p.1 p.2 g)) (fun _ _ => zero_le) hq)
  calc B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s q.1 q.2 g)
      = 1 * B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s q.1 q.2 g) := (one_mul _).symm
    _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1

omit hγ hc ht in
/-- Assume `f` belongs to the phase regularity class of spatial weight exponent `η`, `0 ≤ s`, and
`B.Sibling B'`. Then `YNormSq η (B'.Dab Wt s q.1 q.2 f)` is finite. -/
theorem Y_single_ne_top {η : ℝ} {f : PhaseFn} (hf : IsPhaseRegular η f) (B' : Background)
    (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) (q : MI × MI) :
    YNormSq η (B'.Dab Wt s q.1 q.2 f) ≠ ⊤ := by
  have hfin := YkNormSq_lt_top Wt B hf B' hB' hs 1 (q.1.abs + q.2.abs)
  have hq : q ∈ miPairs (q.1.abs + q.2.abs) := by rw [PhaseCalc.mem_miPairs]
  have h1 := Implosion.Background.CrossAux.one_le_yCoeff (ν := 1) one_pos le_rfl hq
  refine ne_top_of_le_ne_top hfin.ne ?_
  unfold Background.YkNormSq
  refine le_trans ?_ (Finset.single_le_sum (f := fun p : MI × MI => ENNReal.ofReal
    (Background.yCoeff 1 (q.1.abs + q.2.abs) p.1 p.2) * YNormSq η (B'.Dab Wt s p.1 p.2 f))
      (fun _ _ => zero_le) hq)
  calc YNormSq η (B'.Dab Wt s q.1 q.2 f) = 1 * YNormSq η (B'.Dab Wt s q.1 q.2 f) :=
        (one_mul _).symm
    _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1

/-- **The `X`-integral of a term of (8.5), `f` in `L∞_X`** (case `|α₁| + |β₁| ≤ k_L − 3`). -/
theorem termA {η η₁ η₂ : ℝ} (hsum : η + etaBar B.r ≤ η₁ + η₂) (a b p : MI × MI) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g h : PhaseFn,
      IsPhaseRegular η₁ f → IsPhaseRegular η₂ g → IsPhaseRegular η h →
      (∫⁻ X, ENNReal.ofReal (bracket X ^ η * ((B'.Cs s X)⁻¹ ^ 3 *
        l2Norm (B'.Dab Wt s a.1 a.2 f X) *
        sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) *
        sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X)))) ≤
      ENNReal.ofReal (K * B'.YkNorm Wt s 1 (a.1.abs + a.2.abs + 3) η₁ f *
        √(B'.YLamNormSq (landau γ hγ hc ht) s η₂ (B'.Dab Wt s b.1 b.2 g)).toReal *
        √(B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 h)).toReal) := by
  obtain ⟨Kp, hKp0, hKp⟩ := profile_bound B hsum
  obtain ⟨Ks, hKs0, hKs⟩ := sup_Dab_l2_le B Wt η₁ a.1 a.2
  refine ⟨Kp * Ks, by positivity, fun B' hB' s hs f g h hf hg hh => ?_⟩
  set Nf := B'.YkNorm Wt s 1 (a.1.abs + a.2.abs + 3) η₁ f
  have hNf : 0 ≤ Nf := Real.sqrt_nonneg _
  have hgS : ∀ X, IsSchwartzFn (B'.Dab Wt s b.1 b.2 g X) := fun X =>
    isSchwartzFn_Dab_slice Wt hg B' s b.1 b.2 X
  have hhS : ∀ X, IsSchwartzFn (B'.Dab Wt s p.1 p.2 h X) := fun X =>
    isSchwartzFn_Dab_slice Wt hh B' s p.1 p.2 X
  set F1 : Vel 3 → ℝ := fun X => bracket X ^ (η₂ / 2) *
    sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X)
  set F2 : Vel 3 → ℝ := fun X => bracket X ^ (η / 2) *
    sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X)
  have hJc : ∀ e : ℝ, Continuous fun X : Vel 3 => bracket X ^ e := fun e =>
    continuous_bracket.rpow_const fun X => Or.inl (bracket_pos X).ne'
  have m1 : Measurable F1 := (hJc _).measurable.mul (measurable_sigmaLocSq_slice hγ B' s
    (sm_Dab Wt B' s hg.1 b.1 b.2)).ennreal_toReal.sqrt
  have m2 : Measurable F2 := (hJc _).measurable.mul (measurable_sigmaLocSq_slice hγ B' s
    (sm_Dab Wt B' s hh.1 p.1 p.2)).ennreal_toReal.sqrt
  have e1 := lintegral_sigma_sq hγ hc ht B' s η₂ hgS
  have e2 := lintegral_sigma_sq hγ hc ht B' s η hhS
  have f1 := YLam_single_ne_top hγ hc ht Wt hg B' hs b
  have f2 := YLam_single_ne_top hγ hc ht Wt hh B' hs p
  have hZ : ∀ X : Vel 3, bracket X ^ η * ((B'.Cs s X)⁻¹ ^ 3 * l2Norm (B'.Dab Wt s a.1 a.2 f X) *
      sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) *
      sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X)) ≤
      Kp * Ks * Nf * F1 X * F2 X := by
    intro X
    have hJ := bracket_pos X
    have hσb : 0 ≤ sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) :=
      Real.sqrt_nonneg _
    have hσp : 0 ≤ sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X) :=
      Real.sqrt_nonneg _
    have hl : 0 ≤ l2Norm (B'.Dab Wt s a.1 a.2 f X) := Real.sqrt_nonneg _
    have hp := hKp B' hB' s X
    have hs' := hKs B' hB' s hs f hf X
    calc bracket X ^ η * ((B'.Cs s X)⁻¹ ^ 3 * l2Norm (B'.Dab Wt s a.1 a.2 f X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X))
        = (bracket X ^ η * (B'.Cs s X)⁻¹ ^ 3) * (l2Norm (B'.Dab Wt s a.1 a.2 f X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X)) := by ring
      _ ≤ (Kp * bracket X ^ ((η + η₁ + η₂ + 3) / 2)) * (l2Norm (B'.Dab Wt s a.1 a.2 f X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X)) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
      _ = Kp * (bracket X ^ ((η₁ + 3) / 2) * l2Norm (B'.Dab Wt s a.1 a.2 f X)) * F1 X * F2 X := by
          rw [bracket_rpow_split]; simp only [F1, F2]; ring
      _ ≤ Kp * (Ks * Nf) * F1 X * F2 X := by
          have : 0 ≤ F1 X := mul_nonneg (Real.rpow_nonneg hJ.le _) hσb
          have : 0 ≤ F2 X := mul_nonneg (Real.rpow_nonneg hJ.le _) hσp
          gcongr
      _ = _ := by ring
  have key := lintegral_ofReal_le_mul_sqrt_mul_sqrt (F1 := F1) (F2 := F2)
    (fun X => mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _)
      (Real.sqrt_nonneg _))
    (fun X => mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _)
      (Real.sqrt_nonneg _)) m1 m2 (S := Kp * Ks * Nf) (by positivity) hZ
    (by rw [e1]; exact f1) (by rw [e2]; exact f2)
  rw [e1, e2] at key
  refine key.trans (le_of_eq ?_)
  congr 1

/-- **The `X`-integral of a term of (8.5), `g` in `L∞_X`** (case `|α₂| + |β₂|` small). -/
theorem termB {η η₁ η₂ : ℝ} (hsum : η + etaBar B.r ≤ η₁ + η₂) (a b p : MI × MI) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g h : PhaseFn,
      IsPhaseRegular η₁ f → IsPhaseRegular η₂ g → IsPhaseRegular η h →
      (∫⁻ X, ENNReal.ofReal (bracket X ^ η * ((B'.Cs s X)⁻¹ ^ 3 *
        l2Norm (B'.Dab Wt s a.1 a.2 f X) *
        sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) *
        sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X)))) ≤
      ENNReal.ofReal (K * B'.YkLamNorm (landau γ hγ hc ht) Wt s 1 (b.1.abs + b.2.abs + 4) η₂ g *
        √(YNormSq η₁ (B'.Dab Wt s a.1 a.2 f)).toReal *
        √(B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 h)).toReal) := by
  obtain ⟨Kp, hKp0, hKp⟩ := profile_bound B hsum
  obtain ⟨Ks, hKs0, hKs⟩ := sup_Dab_sigma_le hγ hc ht B Wt η₂ b.1 b.2
  refine ⟨Kp * Ks, by positivity, fun B' hB' s hs f g h hf hg hh => ?_⟩
  set Ng := B'.YkLamNorm (landau γ hγ hc ht) Wt s 1 (b.1.abs + b.2.abs + 4) η₂ g
  have hNg : 0 ≤ Ng := Real.sqrt_nonneg _
  have hfS : ∀ X, IsSchwartzFn (B'.Dab Wt s a.1 a.2 f X) := fun X =>
    isSchwartzFn_Dab_slice Wt hf B' s a.1 a.2 X
  have hhS : ∀ X, IsSchwartzFn (B'.Dab Wt s p.1 p.2 h X) := fun X =>
    isSchwartzFn_Dab_slice Wt hh B' s p.1 p.2 X
  set F1 : Vel 3 → ℝ := fun X => bracket X ^ (η₁ / 2) * l2Norm (B'.Dab Wt s a.1 a.2 f X)
  set F2 : Vel 3 → ℝ := fun X => bracket X ^ (η / 2) *
    sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X)
  have hJc : ∀ e : ℝ, Continuous fun X : Vel 3 => bracket X ^ e := fun e =>
    continuous_bracket.rpow_const fun X => Or.inl (bracket_pos X).ne'
  have m1 : Measurable F1 := (hJc _).measurable.mul
    (measurable_l2NormSq_slice (sm_Dab Wt B' s hf.1 a.1 a.2)).ennreal_toReal.sqrt
  have m2 : Measurable F2 := (hJc _).measurable.mul (measurable_sigmaLocSq_slice hγ B' s
    (sm_Dab Wt B' s hh.1 p.1 p.2)).ennreal_toReal.sqrt
  have e1 := lintegral_l2_sq η₁ (F := B'.Dab Wt s a.1 a.2 f) fun X =>
    L55.lintegral_sq_ne_top (hfS X)
  have e2 := lintegral_sigma_sq hγ hc ht B' s η hhS
  have f1 := Y_single_ne_top B Wt hf B' hB' hs a
  have f2 := YLam_single_ne_top hγ hc ht Wt hh B' hs p
  have hZ : ∀ X : Vel 3, bracket X ^ η * ((B'.Cs s X)⁻¹ ^ 3 * l2Norm (B'.Dab Wt s a.1 a.2 f X) *
      sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) *
      sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X)) ≤
      Kp * Ks * Ng * F1 X * F2 X := by
    intro X
    have hJ := bracket_pos X
    have hσb : 0 ≤ sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) :=
      Real.sqrt_nonneg _
    have hσp : 0 ≤ sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X) :=
      Real.sqrt_nonneg _
    have hl : 0 ≤ l2Norm (B'.Dab Wt s a.1 a.2 f X) := Real.sqrt_nonneg _
    have hp := hKp B' hB' s X
    have hs' := hKs B' hB' s hs g hg X
    have hsplit : bracket X ^ ((η + η₁ + η₂ + 3) / 2) =
        bracket X ^ ((η₂ + 3) / 2) * bracket X ^ (η₁ / 2) * bracket X ^ (η / 2) := by
      rw [← bracket_rpow_split]; congr 1; ring
    calc bracket X ^ η * ((B'.Cs s X)⁻¹ ^ 3 * l2Norm (B'.Dab Wt s a.1 a.2 f X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X))
        = (bracket X ^ η * (B'.Cs s X)⁻¹ ^ 3) * (l2Norm (B'.Dab Wt s a.1 a.2 f X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X)) := by ring
      _ ≤ (Kp * bracket X ^ ((η + η₁ + η₂ + 3) / 2)) * (l2Norm (B'.Dab Wt s a.1 a.2 f X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X)) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
      _ = Kp * (bracket X ^ ((η₂ + 3) / 2) *
            sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X)) * F1 X * F2 X := by
          rw [hsplit]; simp only [F1, F2]; ring
      _ ≤ Kp * (Ks * Ng) * F1 X * F2 X := by
          have : 0 ≤ F1 X := mul_nonneg (Real.rpow_nonneg hJ.le _) hl
          have : 0 ≤ F2 X := mul_nonneg (Real.rpow_nonneg hJ.le _) hσp
          gcongr
      _ = _ := by ring
  have key := lintegral_ofReal_le_mul_sqrt_mul_sqrt (F1 := F1) (F2 := F2)
    (fun X => mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _)
      (Real.sqrt_nonneg _))
    (fun X => mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _)
      (Real.sqrt_nonneg _)) m1 m2 (S := Kp * Ks * Ng) (by positivity) hZ
    (by rw [e1]; exact f1) (by rw [e2]; exact f2)
  rw [e1, e2] at key
  refine key.trans (le_of_eq ?_)
  congr 1

/-- An integral bounded through a pointwise bound by finitely many terms with bounded
`L¹`-norms. -/
theorem abs_integral_le_of_pointwise {F : Vel 3 → ℝ} {ι : Type*} (S : Finset ι)
    {Z : ι → Vel 3 → ℝ} (hZ0 : ∀ i X, 0 ≤ Z i X) (hZm : ∀ i, Measurable (Z i)) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ X, |F X| ≤ C * ∑ i ∈ S, Z i X) {b : ι → ℝ} (hb0 : ∀ i, 0 ≤ b i)
    (hb : ∀ i ∈ S, (∫⁻ X, ENNReal.ofReal (Z i X)) ≤ ENNReal.ofReal (b i)) :
    |∫ X, F X| ≤ C * ∑ i ∈ S, b i := by
  have h1 := norm_integral_le_lintegral_norm (μ := volume) F
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have h2 : (∫⁻ X, ENNReal.ofReal ‖F X‖) ≤ ENNReal.ofReal (C * ∑ i ∈ S, b i) := by
    calc (∫⁻ X, ENNReal.ofReal ‖F X‖)
        ≤ ∫⁻ X, ENNReal.ofReal C * ∑ i ∈ S, ENNReal.ofReal (Z i X) :=
          lintegral_mono fun X => by
            rw [Real.norm_eq_abs, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hZ0 i X,
              ← ENNReal.ofReal_mul hC]
            exact ENNReal.ofReal_le_ofReal (h X)
      _ = ENNReal.ofReal C * ∑ i ∈ S, ∫⁻ X, ENNReal.ofReal (Z i X) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum' _ fun i _ => (hZm i).ennreal_ofReal.aemeasurable]
      _ ≤ ENNReal.ofReal C * ∑ i ∈ S, ENNReal.ofReal (b i) := by
          gcongr with i hi; exact hb i hi
      _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hb0 i, ← ENNReal.ofReal_mul hC]
  have hb' : 0 ≤ C * ∑ i ∈ S, b i := mul_nonneg hC (Finset.sum_nonneg fun i _ => hb0 i)
  calc (∫⁻ X, ENNReal.ofReal ‖F X‖).toReal ≤ (ENNReal.ofReal (C * ∑ i ∈ S, b i)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    _ = _ := ENNReal.toReal_ofReal hb'


omit hc ht B in
include hγ in
/-- Assume `f` is jointly smooth, `g` is jointly smooth, and `h` is jointly smooth. Then the map
`fun X => bracket X ^ η * ((B'.Cs s X)⁻¹ ^ 3 * l2Norm (B'.Dab Wt s a.1 a.2 f X) * sigmaLoc γ
(B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) * sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt
s p.1 p.2 h X))` is measurable. -/
theorem measurable_Zterm (B' : Background) (s η : ℝ) {f g h : PhaseFn} (hf : Sm f) (hg : Sm g)
    (hh : Sm h) (a b p : MI × MI) :
    Measurable fun X => bracket X ^ η * ((B'.Cs s X)⁻¹ ^ 3 * l2Norm (B'.Dab Wt s a.1 a.2 f X) *
      sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) *
      sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X)) := by
  have hJc : Continuous fun X : Vel 3 => bracket X ^ η :=
    continuous_bracket.rpow_const fun X => Or.inl (bracket_pos X).ne'
  have hc3 : Continuous fun X => (B'.Cs s X)⁻¹ ^ 3 :=
    ((L55.contDiff_Cs_inv B' s).pow 3).continuous
  exact hJc.measurable.mul (((hc3.measurable.mul
    (measurable_l2NormSq_slice (sm_Dab Wt B' s hf a.1 a.2)).ennreal_toReal.sqrt).mul
    (measurable_sigmaLocSq_slice hγ B' s (sm_Dab Wt B' s hg b.1 b.2)).ennreal_toReal.sqrt).mul
    (measurable_sigmaLocSq_slice hγ B' s (sm_Dab Wt B' s hh p.1 p.2)).ennreal_toReal.sqrt)

omit hγ hc ht B Wt in
/-- Assume `0 < ν`, `ν ≤ 1`, and `(q.1.abs + q.2.abs : ℤ) - k' ≤ (p.1.abs + p.2.abs : ℤ) - k`.
Then `Background.yCoeff ν k p.1 p.2` is bounded above by `(p.1.abs.factorial : ℝ) *
Background.yCoeff ν k' q.1 q.2`. -/
theorem yCoeff_le_fact' {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) {k k' : ℕ} {p q : MI × MI}
    (hexp : (q.1.abs + q.2.abs : ℤ) - k' ≤ (p.1.abs + p.2.abs : ℤ) - k) :
    Background.yCoeff ν k p.1 p.2 ≤ (p.1.abs.factorial : ℝ) * Background.yCoeff ν k' q.1 q.2 := by
  unfold Background.yCoeff
  have hz : ν ^ ((p.1.abs + p.2.abs : ℤ) - k) ≤ ν ^ ((q.1.abs + q.2.abs : ℤ) - k') :=
    zpow_le_zpow_right_of_le_one₀ hν hν1 hexp
  have h2 : (p.1.abs.factorial : ℝ) / p.1.fact ≤ p.1.abs.factorial := by
    refine div_le_self (by positivity) ?_
    unfold MI.fact; exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2
      fun i _ => Nat.factorial_ne_zero _)
  have h3 : (1 : ℝ) ≤ (q.1.abs.factorial : ℝ) / q.1.fact := by
    rw [le_div_iff₀ (by unfold MI.fact; positivity), one_mul]
    exact_mod_cast Nat.prod_factorial_dvd_factorial_sum Finset.univ q.1 |> Nat.le_of_dvd
      (Nat.factorial_pos _)
  have hzq : 0 ≤ ν ^ ((q.1.abs + q.2.abs : ℤ) - k') := zpow_nonneg hν.le _
  calc ν ^ ((p.1.abs + p.2.abs : ℤ) - k) * ((p.1.abs.factorial : ℝ) / p.1.fact)
      ≤ ν ^ ((q.1.abs + q.2.abs : ℤ) - k') * p.1.abs.factorial :=
        mul_le_mul hz h2 (by positivity) hzq
    _ ≤ ν ^ ((q.1.abs + q.2.abs : ℤ) - k') * (p.1.abs.factorial *
          ((q.1.abs.factorial : ℝ) / q.1.fact)) := by
        gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) p.1.abs.factorial]
    _ = _ := by ring

omit hγ hc ht B Wt in
/-- Assume `0 ≤ A`, `0 ≤ Bc`, `0 ≤ M`, `0 ≤ x`, `0 ≤ y`, and `A ≤ M * Bc`. Then `A * x * y` is
bounded above by `√M * (√Bc * x) * (√A * y)`. -/
theorem coef_split {A Bc M x y : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ Bc) (hM : 0 ≤ M) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (h : A ≤ M * Bc) : A * x * y ≤ √M * (√Bc * x) * (√A * y) := by
  have h1 : √A ≤ √M * √Bc := by rw [← Real.sqrt_mul hM]; exact Real.sqrt_le_sqrt h
  have hA' : A = √A * √A := (Real.mul_self_sqrt hA).symm
  calc A * x * y = √A * (√A * x * y) := by
        conv_lhs => rw [hA']
        ring
    _ ≤ (√M * √Bc) * (√A * x * y) := by gcongr
    _ = _ := by ring

omit hγ hc ht B Wt in
/-- If `a ≤ k`, then `(a.factorial : ℝ)` is bounded above by `k.factorial`. -/
theorem fact_le_of_le {a k : ℕ} (h : a ≤ k) : (a.factorial : ℝ) ≤ k.factorial := by
  exact_mod_cast Nat.factorial_le h

/-- The bound of a term `q` of (8.5) after the `X`-integration: `f` (case `|α₁| + |β₁| ≤ k_L − 3`)
or `g` in `L∞_X`. -/
def bnd (KL : ℕ) (B' : Background) (s η η₁ η₂ : ℝ) (f g h : PhaseFn) (KA KB : ℝ)
    (p : MI × MI) (q : (MI × MI) × (MI × MI)) : ℝ :=
  if q.1.1.abs + q.1.2.abs + 3 ≤ KL then
    KA * B'.YkNorm Wt s 1 (q.1.1.abs + q.1.2.abs + 3) η₁ f *
      √(B'.YLamNormSq (landau γ hγ hc ht) s η₂ (B'.Dab Wt s q.2.1 q.2.2 g)).toReal *
      √(B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 h)).toReal
  else
    KB * B'.YkLamNorm (landau γ hγ hc ht) Wt s 1 (q.2.1.abs + q.2.2.abs + 4) η₂ g *
      √(YNormSq η₁ (B'.Dab Wt s q.1.1 q.1.2 f)).toReal *
      √(B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 h)).toReal

/-- **The `X`-integral of (8.5) for one `(α, β)`.** -/
theorem inner_p_bound (KL : ℕ) {η η₁ η₂ : ℝ} (hsum : η + etaBar B.r ≤ η₁ + η₂) (p : MI × MI) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∃ KA KB : (MI × MI) × (MI × MI) → ℝ, (∀ q, 0 ≤ KA q ∧ 0 ≤ KB q) ∧
      ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g h : PhaseFn,
      IsPhaseRegular η₁ f → IsPhaseRegular η₂ g → IsPhaseRegular η h →
      |∫ X, bracket X ^ η * ∫ V, B'.Dab Wt s p.1 p.2 (B'.nonlinColl (landau γ hγ hc ht) s f g) X V *
          B'.Dab Wt s p.1 p.2 h X V| ≤
        Cs * ∑ q ∈ leibnizPairs p.1 p.2,
          bnd hγ hc ht Wt KL B' s η η₁ η₂ f g h (KA q) (KB q) p q := by
  obtain ⟨Cs, hCs0, hCs⟩ := slice_bound hγ hc ht B Wt p.1 p.2 (η₁ := η₁) (η₂ := η₂) (η := η)
  choose KA hKA0 hKA using fun q : (MI × MI) × (MI × MI) =>
    termA hγ hc ht B Wt hsum q.1 q.2 p
  choose KB hKB0 hKB using fun q : (MI × MI) × (MI × MI) =>
    termB hγ hc ht B Wt hsum q.1 q.2 p
  refine ⟨Cs, hCs0, KA, KB, fun q => ⟨hKA0 q, hKB0 q⟩, fun B' hB' s hs f g h hf hg hh => ?_⟩
  set Z : (MI × MI) × (MI × MI) → Vel 3 → ℝ := fun q X => bracket X ^ η *
    ((B'.Cs s X)⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 f X) *
      sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s q.2.1 q.2.2 g X) *
      sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X))
  have hZ0 : ∀ q X, 0 ≤ Z q X := fun q X => by
    have := Real.sqrt_nonneg (l2NormSq (B'.Dab Wt s q.1.1 q.1.2 f X)).toReal
    have := Real.sqrt_nonneg
      (sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s q.2.1 q.2.2 g X)).toReal
    have := Real.sqrt_nonneg
      (sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X)).toReal
    have := bracket_pos X
    have := B'.Cs_pos s X
    simp only [Z]; unfold l2Norm sigmaLoc; positivity
  refine abs_integral_le_of_pointwise _ hZ0
    (fun q => measurable_Zterm hγ Wt B' s η hf.1 hg.1 hh.1 q.1 q.2 p) hCs0 (fun X => ?_)
    (b := fun q => bnd hγ hc ht Wt KL B' s η η₁ η₂ f g h (KA q) (KB q) p q) (fun q => ?_)
    (fun q _ => ?_)
  · have h1 := hCs B' hB' s hs f g h hf hg hh X
    have hJ := (Real.rpow_pos_of_pos (bracket_pos X) η).le
    rw [abs_mul, abs_of_nonneg hJ, Finset.mul_sum]
    calc bracket X ^ η * |∫ V, B'.Dab Wt s p.1 p.2 (B'.nonlinColl (landau γ hγ hc ht) s f g) X V *
          B'.Dab Wt s p.1 p.2 h X V|
        ≤ bracket X ^ η * (Cs * ∑ q ∈ leibnizPairs p.1 p.2, (B'.Cs s X)⁻¹ ^ 3 *
          l2Norm (B'.Dab Wt s q.1.1 q.1.2 f X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s q.2.1 q.2.2 g X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X)) :=
          mul_le_mul_of_nonneg_left h1 hJ
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [Z]; ring
  · unfold bnd
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hKA0 q) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hKB0 q) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · unfold bnd
    split_ifs
    · exact hKA q B' hB' s hs f g h hf hg hh
    · exact hKB q B' hB' s hs f g h hf hg hh

omit hγ hc ht B Wt in
/-- If `q ∈ leibnizPairs α β`, then `q.1.1.abs + q.1.2.abs + (q.2.1.abs + q.2.2.abs)` is bounded
above by `α.abs + β.abs` and `(∀ i, q.1.1 i ≤ α i ∧ q.1.2 i ≤ β i ∧ q.2.1 i ≤ α i ∧ q.2.2 i ≤ β
i)`. -/
theorem abs_le_of_leibniz {α β : MI} {q : (MI × MI) × (MI × MI)} (hq : q ∈ leibnizPairs α β) :
    q.1.1.abs + q.1.2.abs + (q.2.1.abs + q.2.2.abs) ≤ α.abs + β.abs ∧
      (∀ i, q.1.1 i ≤ α i ∧ q.1.2 i ≤ β i ∧ q.2.1 i ≤ α i ∧ q.2.2 i ≤ β i) := by
  simp only [leibnizPairs, Finset.mem_filter] at hq
  obtain ⟨-, h⟩ := hq
  refine ⟨?_, fun i => ⟨by have := h i; omega, by have := h i; omega, by have := h i; omega,
    by have := h i; omega⟩⟩
  have h1 : q.1.1.abs + q.2.1.abs ≤ α.abs := by
    unfold MI.abs; rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (h i).1
  have h2 : q.1.2.abs + q.2.2.abs ≤ β.abs := by
    unfold MI.abs; rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (h i).2
  omega

/-- **One term of (8.2a)** after the coefficient bookkeeping. -/
theorem term_low {KL : ℕ} (hKL : KL = 22) {η η₁ η₂ : ℝ} {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {k : ℕ} (hk : k ≤ KL)
    {p : MI × MI} (hp : p ∈ miPairs k) {q : (MI × MI) × (MI × MI)}
    (hq : q ∈ leibnizPairs p.1 p.2) {KA KB : ℝ} (hKA : 0 ≤ KA) (hKB : 0 ≤ KB)
    (B' : Background) (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {f g h : PhaseFn}
    (hf : IsPhaseRegular η₁ f) (hg : IsPhaseRegular η₂ g) (hh : IsPhaseRegular η h)
    {M : ℝ} (hM : ∀ n ≤ KL, (n.factorial : ℝ) ≤ M) :
    Background.yCoeff ν k p.1 p.2 * bnd hγ hc ht Wt KL B' s η η₁ η₂ f g h KA KB p q ≤
      (KA + KB) * √M * B'.YkNorm Wt s ν KL η₁ f *
        B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η₂ g *
        B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h := by
  obtain ⟨hab, -⟩ := abs_le_of_leibniz hq
  have hpk := (PhaseCalc.mem_miPairs).1 hp
  have hpos := Implosion.Background.yCoeff_nonneg_ml hν k p.1 p.2
  set Nf := B'.YkNorm Wt s ν KL η₁ f
  set Ng := B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η₂ g
  set Nh := B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h
  have hNf : 0 ≤ Nf := Real.sqrt_nonneg _
  have hNg : 0 ≤ Ng := Real.sqrt_nonneg _
  have hNh : 0 ≤ Nh := Real.sqrt_nonneg _
  have hfinf := (YkNormSq_lt_top Wt B hf B' hB' hs ν KL).ne
  have hfing := (YkLamNormSq_lt_top hγ hc ht Wt hg B' hs ν k).ne
  have hfinh := (YkLamNormSq_lt_top hγ hc ht Wt hh B' hs ν k).ne
  have hH := sqrt_yC_mul_YLam_le hγ hc ht Wt B' s hν k η h hfinh hp
  have hfact : (p.1.abs.factorial : ℝ) ≤ M := hM _ (by omega)
  have hsq : √(p.1.abs.factorial : ℝ) ≤ √M := Real.sqrt_le_sqrt hfact
  have hsM : 0 ≤ √M := Real.sqrt_nonneg _
  unfold bnd
  split_ifs with hcase
  · -- `f` in `L∞_X`
    have hNf1 : B'.YkNorm Wt s 1 (q.1.1.abs + q.1.2.abs + 3) η₁ f ≤ Nf :=
      YkNorm_mono Wt B' s hν hν1 hcase η₁ f hfinf
    have hb : q.2 ∈ miPairs k := by rw [PhaseCalc.mem_miPairs]; omega
    have hG := sqrt_yC_mul_YLam_le hγ hc ht Wt B' s hν k η₂ g hfing hb
    have hc1 := yCoeff_le_fact' (p := p) (q := q.2) (k := k) (k' := k) hν hν1 (by omega)
    have hsplit := coef_split hpos (Implosion.Background.yCoeff_nonneg_ml hν k q.2.1 q.2.2)
        (Nat.cast_nonneg _)
      (Real.sqrt_nonneg (B'.YLamNormSq (landau γ hγ hc ht) s η₂ (B'.Dab Wt s q.2.1 q.2.2 g)).toReal)
      (Real.sqrt_nonneg (B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 h)).toReal) hc1
    have hNf1' : 0 ≤ B'.YkNorm Wt s 1 (q.1.1.abs + q.1.2.abs + 3) η₁ f := Real.sqrt_nonneg _
    calc Background.yCoeff ν k p.1 p.2 * (KA * B'.YkNorm Wt s 1 (q.1.1.abs + q.1.2.abs + 3) η₁ f *
          √(B'.YLamNormSq (landau γ hγ hc ht) s η₂ (B'.Dab Wt s q.2.1 q.2.2 g)).toReal *
          √(B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 h)).toReal)
        = KA * B'.YkNorm Wt s 1 (q.1.1.abs + q.1.2.abs + 3) η₁ f *
          (Background.yCoeff ν k p.1 p.2 *
          √(B'.YLamNormSq (landau γ hγ hc ht) s η₂ (B'.Dab Wt s q.2.1 q.2.2 g)).toReal *
          √(B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 h)).toReal) := by ring
      _ ≤ KA * Nf * (√(p.1.abs.factorial : ℝ) * Ng * Nh) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hNf1 hKA) (hsplit.trans ?_)
            (mul_nonneg (mul_nonneg (Implosion.Background.yCoeff_nonneg_ml hν k p.1 p.2)
                (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _)) (mul_nonneg hKA hNf)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hG (Real.sqrt_nonneg _)) hH
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (mul_nonneg (Real.sqrt_nonneg _) hNg)
      _ ≤ KA * Nf * (√M * Ng * Nh) := by
          have := mul_nonneg hNg hNh
          have := mul_nonneg hKA hNf
          nlinarith [mul_le_mul_of_nonneg_right hsq this]
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hKB hsM) hNf) (mul_nonneg hNg hNh)]
  · -- `g` in `L∞_X`
    have hb4 : q.2.1.abs + q.2.2.abs + 4 ≤ k := by omega
    have hNg1 : B'.YkLamNorm (landau γ hγ hc ht) Wt s 1 (q.2.1.abs + q.2.2.abs + 4) η₂ g ≤ Ng :=
      YkLamNorm_mono hγ hc ht Wt B' s hν hν1 hb4 η₂ g hfing
    have ha : q.1 ∈ miPairs KL := by rw [PhaseCalc.mem_miPairs]; omega
    have hF := sqrt_yC_mul_Y_le Wt B' s hν KL η₁ f hfinf ha
    have hc1 := yCoeff_le_fact' (p := p) (q := q.1) (k := k) (k' := KL) hν hν1
      (by omega)
    have hsplit := coef_split hpos (Implosion.Background.yCoeff_nonneg_ml hν KL q.1.1 q.1.2)
        (Nat.cast_nonneg _)
      (Real.sqrt_nonneg (YNormSq η₁ (B'.Dab Wt s q.1.1 q.1.2 f)).toReal)
      (Real.sqrt_nonneg (B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 h)).toReal) hc1
    have hNg1' : 0 ≤ B'.YkLamNorm (landau γ hγ hc ht) Wt s 1 (q.2.1.abs + q.2.2.abs + 4) η₂ g :=
      Real.sqrt_nonneg _
    calc Background.yCoeff ν k p.1 p.2 * (KB *
          B'.YkLamNorm (landau γ hγ hc ht) Wt s 1 (q.2.1.abs + q.2.2.abs + 4) η₂ g *
          √(YNormSq η₁ (B'.Dab Wt s q.1.1 q.1.2 f)).toReal *
          √(B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 h)).toReal)
        = KB * B'.YkLamNorm (landau γ hγ hc ht) Wt s 1 (q.2.1.abs + q.2.2.abs + 4) η₂ g *
          (Background.yCoeff ν k p.1 p.2 *
          √(YNormSq η₁ (B'.Dab Wt s q.1.1 q.1.2 f)).toReal *
          √(B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 h)).toReal) := by ring
      _ ≤ KB * Ng * (√(p.1.abs.factorial : ℝ) * Nf * Nh) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hNg1 hKB) (hsplit.trans ?_)
            (mul_nonneg (mul_nonneg (Implosion.Background.yCoeff_nonneg_ml hν k p.1 p.2)
                (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _)) (mul_nonneg hKB hNg)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg _)) hH
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (mul_nonneg (Real.sqrt_nonneg _) hNf)
      _ ≤ KB * Ng * (√M * Nf * Nh) := by
          have := mul_nonneg hNf hNh
          have := mul_nonneg hKB hNg
          nlinarith [mul_le_mul_of_nonneg_right hsq this]
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hKA hsM) hNf) (mul_nonneg hNg hNh)]

/-- **BCGJVY (8.2a), core**: for `k ≤ k_L`,
`|⟨N(f, g), h⟩_{Y^k_η}| ≤ C̄_N ‖f‖_{Y^{k_L}_{η₁}} ‖g‖_{Y^k_{Λ,η₂}} ‖h‖_{Y^k_{Λ,η}}`. -/
theorem low_core {η η₁ η₂ : ℝ} (hsum : η + etaBar B.r ≤ η₁ + η₂) {ν : ℝ} (hν : 0 < ν)
    (hν1 : ν ≤ 1) :
    ∃ CN : ℝ, ∀ k, k ≤ kL → ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g h, IsPhaseRegular η₁ f →
      IsPhaseRegular η₂ g → IsPhaseRegular η h →
      |B'.YkInner Wt s ν k η (B'.nonlinColl (landau γ hγ hc ht) s f g) h| ≤
        CN * B'.YkNorm Wt s ν kL η₁ f * B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η₂ g *
          B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h := by
  generalize hKL : kL = KL
  have hKL22 : KL = 22 := hKL ▸ kL_eq
  choose Cs hCs0 KA KB hK0 hbd using fun p : MI × MI => inner_p_bound hγ hc ht B Wt KL hsum p
  set M : ℝ := (KL.factorial : ℝ)
  have hM : ∀ n ≤ KL, (n.factorial : ℝ) ≤ M := fun n hn => fact_le_of_le hn
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  refine ⟨∑ p ∈ miPairs KL, Cs p * ∑ q ∈ leibnizPairs p.1 p.2, (KA p q + KB p q) * √M,
    fun k hk B' hB' s hs f g h hf hg hh => ?_⟩
  set N := B'.YkNorm Wt s ν KL η₁ f * B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η₂ g *
    B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h with hNdef
  have hN : 0 ≤ N := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)
  have hterm : ∀ p ∈ miPairs KL, 0 ≤ Cs p * ∑ q ∈ leibnizPairs p.1 p.2,
      (KA p q + KB p q) * √M := fun p _ => mul_nonneg (hCs0 p) (Finset.sum_nonneg fun q _ =>
        mul_nonneg (add_nonneg (hK0 p q).1 (hK0 p q).2) (Real.sqrt_nonneg _))
  unfold Background.YkInner
  calc |∑ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 * ∫ X, bracket X ^ η *
        ∫ V, B'.Dab Wt s p.1 p.2 (B'.nonlinColl (landau γ hγ hc ht) s f g) X V *
          B'.Dab Wt s p.1 p.2 h X V|
      ≤ ∑ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 * (Cs p * ∑ q ∈ leibnizPairs p.1 p.2,
          bnd hγ hc ht Wt KL B' s η η₁ η₂ f g h (KA p q) (KB p q) p q) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        rw [abs_mul, abs_of_nonneg (Implosion.Background.yCoeff_nonneg_ml hν k p.1 p.2)]
        exact mul_le_mul_of_nonneg_left (hbd p B' hB' s hs f g h hf hg hh)
          (Implosion.Background.yCoeff_nonneg_ml hν k p.1 p.2)
    _ = ∑ p ∈ miPairs k, Cs p * ∑ q ∈ leibnizPairs p.1 p.2, Background.yCoeff ν k p.1 p.2 *
          bnd hγ hc ht Wt KL B' s η η₁ η₂ f g h (KA p q) (KB p q) p q := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
    _ ≤ ∑ p ∈ miPairs k, Cs p * ∑ q ∈ leibnizPairs p.1 p.2, (KA p q + KB p q) * √M * N := by
        refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun q hq => ?_) (hCs0 p)
        have := term_low hγ hc ht B Wt hKL22 hν hν1 hk hp hq (hK0 p q).1 (hK0 p q).2 B' hB' hs
          hf hg hh hM
        refine this.trans (le_of_eq ?_)
        rw [hNdef]; ring
    _ = ∑ p ∈ miPairs k, (Cs p * ∑ q ∈ leibnizPairs p.1 p.2, (KA p q + KB p q) * √M) * N := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [mul_assoc, Finset.sum_mul]
    _ ≤ ∑ p ∈ miPairs KL, (Cs p * ∑ q ∈ leibnizPairs p.1 p.2, (KA p q + KB p q) * √M) * N :=
        Finset.sum_le_sum_of_subset_of_nonneg (Implosion.Background.FMAux.miPairs_mono hk) fun p hp
            _ =>
          mul_nonneg (hterm p hp) hN
    _ = _ := by rw [← Finset.sum_mul, hNdef]; ring

omit hγ hc ht B in
/-- Assume `0 < ν`, `ν ≤ 1`, `k' ≤ k`, and `B'.YkNormSq Wt s ν k η f ≠ ⊤`. Then `B'.YkNorm Wt s ν
k' η f` is bounded above by `B'.YkNorm Wt s ν k η f`. -/
theorem YkNorm_mono_k (B' : Background) (s : ℝ) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) {k' k : ℕ}
    (hk : k' ≤ k) (η : ℝ) (f : PhaseFn) (hfin : B'.YkNormSq Wt s ν k η f ≠ ⊤) :
    B'.YkNorm Wt s ν k' η f ≤ B'.YkNorm Wt s ν k η f := by
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin ?_)
  unfold Background.YkNormSq
  calc ∑ p ∈ miPairs k', ENNReal.ofReal (Background.yCoeff ν k' p.1 p.2) *
        YNormSq η (B'.Dab Wt s p.1 p.2 f)
      ≤ ∑ p ∈ miPairs k', ENNReal.ofReal (Background.yCoeff ν k p.1 p.2) *
        YNormSq η (B'.Dab Wt s p.1 p.2 f) := Finset.sum_le_sum fun p hp => by
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
          unfold Background.yCoeff
          have : ν ^ ((p.1.abs + p.2.abs : ℤ) - k') ≤ ν ^ ((p.1.abs + p.2.abs : ℤ) - k) :=
            zpow_le_zpow_right_of_le_one₀ hν hν1 (by omega)
          exact mul_le_mul_of_nonneg_right this (by positivity)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Implosion.Background.FMAux.miPairs_mono hk)

omit B in
/-- Assume `0 < ν`, `ν ≤ 1`, `1 ≤ k`, and `B'.YkLamNormSq (landau γ hγ hc ht) Wt s ν k η g ≠ ⊤`.
Then `B'.YkLamNorm (landau γ hγ hc ht) Wt s ν (k - 1) η g` is bounded above by `B'.YkLamNorm
(landau γ hγ hc ht) Wt s ν k η g`. -/
theorem YkLamNorm_pred_le (B' : Background) (s : ℝ) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (η : ℝ) (g : PhaseFn)
    (hfin : B'.YkLamNormSq (landau γ hγ hc ht) Wt s ν k η g ≠ ⊤) :
    B'.YkLamNorm (landau γ hγ hc ht) Wt s ν (k - 1) η g ≤
      B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η g := by
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin ?_)
  refine (YkLamNormSq_pred_le B' (landau γ hγ hc ht) Wt s hν hk η g).trans ?_
  calc ENNReal.ofReal ν * B'.YkLamNormSq (landau γ hγ hc ht) Wt s ν k η g
      ≤ 1 * B'.YkLamNormSq (landau γ hγ hc ht) Wt s ν k η g := by
        gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hν1
    _ = _ := one_mul _

/-- **One term of (8.2b)** after the coefficient bookkeeping. -/
theorem term_high {KL : ℕ} (hKL : KL = 22) {η η₁ η₂ : ℝ} {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {k : ℕ} (hk : KL < k) {p : MI × MI} (hp : p ∈ miPairs k) {q : (MI × MI) × (MI × MI)}
    (hq : q ∈ leibnizPairs p.1 p.2) {KA KB : ℝ} (hKA : 0 ≤ KA) (hKB : 0 ≤ KB)
    (B' : Background) (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {f g h : PhaseFn}
    (hf : IsPhaseRegular η₁ f) (hg : IsPhaseRegular η₂ g) (hh : IsPhaseRegular η h)
    {M : ℝ} (hM : ∀ n ≤ k, (n.factorial : ℝ) ≤ M) :
    Background.yCoeff ν k p.1 p.2 * bnd hγ hc ht Wt KL B' s η η₁ η₂ f g h KA KB p q ≤
      KA * (B'.YkNorm Wt s ν KL η₁ f * B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η₂ g *
        B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h) +
      (KA + KB) * √M * (B'.YkNorm Wt s ν k η₁ f *
        B'.YkLamNorm (landau γ hγ hc ht) Wt s ν (k - 1) η₂ g *
        B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h) := by
  obtain ⟨hab, hcomp⟩ := abs_le_of_leibniz hq
  have hpk := (PhaseCalc.mem_miPairs).1 hp
  have hpos := Implosion.Background.yCoeff_nonneg_ml hν k p.1 p.2
  set NfL := B'.YkNorm Wt s ν KL η₁ f
  set Nf := B'.YkNorm Wt s ν k η₁ f
  set Ng := B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η₂ g
  set Ng' := B'.YkLamNorm (landau γ hγ hc ht) Wt s ν (k - 1) η₂ g
  set Nh := B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h
  have hNfL : 0 ≤ NfL := Real.sqrt_nonneg _
  have hNf : 0 ≤ Nf := Real.sqrt_nonneg _
  have hNg : 0 ≤ Ng := Real.sqrt_nonneg _
  have hNg' : 0 ≤ Ng' := Real.sqrt_nonneg _
  have hNh : 0 ≤ Nh := Real.sqrt_nonneg _
  have hfinf := (YkNormSq_lt_top Wt B hf B' hB' hs ν k).ne
  have hfinf' := (YkNormSq_lt_top Wt B hf B' hB' hs ν KL).ne
  have hfing := (YkLamNormSq_lt_top hγ hc ht Wt hg B' hs ν k).ne
  have hfing' := (YkLamNormSq_lt_top hγ hc ht Wt hg B' hs ν (k - 1)).ne
  have hfinh := (YkLamNormSq_lt_top hγ hc ht Wt hh B' hs ν k).ne
  have hH := sqrt_yC_mul_YLam_le hγ hc ht Wt B' s hν k η h hfinh hp
  have hfact : (p.1.abs.factorial : ℝ) ≤ M := hM _ (by omega)
  have hsq : √(p.1.abs.factorial : ℝ) ≤ √M := Real.sqrt_le_sqrt hfact
  have hsM : 0 ≤ √M := Real.sqrt_nonneg _
  have hA2 : 0 ≤ Nf * Ng' * Nh := mul_nonneg (mul_nonneg hNf hNg') hNh
  have hA1 : 0 ≤ NfL * Ng * Nh := mul_nonneg (mul_nonneg hNfL hNg) hNh
  unfold bnd
  by_cases hmain : q.2 = p
  · -- the main term `(α₂, β₂) = (α, β)`: `f` in `L∞_X`, all derivatives on `g`
    have ha0 : q.1.1.abs + q.1.2.abs = 0 := by
      have : q.2.1.abs + q.2.2.abs = p.1.abs + p.2.abs := by rw [hmain]
      omega
    have hcase : q.1.1.abs + q.1.2.abs + 3 ≤ KL := by omega
    rw [if_pos hcase]
    have hNf1 : B'.YkNorm Wt s 1 (q.1.1.abs + q.1.2.abs + 3) η₁ f ≤ NfL :=
      YkNorm_mono Wt B' s hν hν1 hcase η₁ f hfinf'
    have hb : q.2 ∈ miPairs k := by rw [hmain]; exact hp
    have hG := sqrt_yC_mul_YLam_le hγ hc ht Wt B' s hν k η₂ g hfing hb
    have hc1 : Background.yCoeff ν k p.1 p.2 ≤ 1 * Background.yCoeff ν k q.2.1 q.2.2 := by
      rw [hmain, one_mul]
    have hsplit := coef_split hpos (Implosion.Background.yCoeff_nonneg_ml hν k q.2.1 q.2.2)
        zero_le_one
      (Real.sqrt_nonneg (B'.YLamNormSq (landau γ hγ hc ht) s η₂ (B'.Dab Wt s q.2.1 q.2.2 g)).toReal)
      (Real.sqrt_nonneg (B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 h)).toReal) hc1
    rw [Real.sqrt_one, one_mul] at hsplit
    have hNf1' : 0 ≤ B'.YkNorm Wt s 1 (q.1.1.abs + q.1.2.abs + 3) η₁ f := Real.sqrt_nonneg _
    calc Background.yCoeff ν k p.1 p.2 * (KA * B'.YkNorm Wt s 1 (q.1.1.abs + q.1.2.abs + 3) η₁ f *
          √(B'.YLamNormSq (landau γ hγ hc ht) s η₂ (B'.Dab Wt s q.2.1 q.2.2 g)).toReal *
          √(B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 h)).toReal)
        = KA * B'.YkNorm Wt s 1 (q.1.1.abs + q.1.2.abs + 3) η₁ f *
          (Background.yCoeff ν k p.1 p.2 *
          √(B'.YLamNormSq (landau γ hγ hc ht) s η₂ (B'.Dab Wt s q.2.1 q.2.2 g)).toReal *
          √(B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 h)).toReal) := by ring
      _ ≤ KA * NfL * (Ng * Nh) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hNf1 hKA) (hsplit.trans ?_)
            (mul_nonneg (mul_nonneg hpos (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
            (mul_nonneg hKA hNfL)
          exact mul_le_mul hG hH (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hNg
      _ = KA * (NfL * Ng * Nh) := by ring
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (mul_nonneg (add_nonneg hKA hKB) hsM) hA2)
  · -- a commutator term: `|α₂| + |β₂| < |α| + |β|`
    have hlt := abs_lt_of_ne (fun i => (hcomp i).2.2.1) (fun i => (hcomp i).2.2.2) hmain
    split_ifs with hcase
    · have hNf1 : B'.YkNorm Wt s 1 (q.1.1.abs + q.1.2.abs + 3) η₁ f ≤ Nf :=
        YkNorm_mono Wt B' s hν hν1 (by omega) η₁ f hfinf
      have hb : q.2 ∈ miPairs (k - 1) := by rw [PhaseCalc.mem_miPairs]; omega
      have hG := sqrt_yC_mul_YLam_le hγ hc ht Wt B' s hν (k - 1) η₂ g hfing' hb
      have hc1 := yCoeff_le_fact' (p := p) (q := q.2) (k := k) (k' := k - 1) hν hν1
        (by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; omega)
      have hsplit := coef_split hpos (Implosion.Background.yCoeff_nonneg_ml hν (k - 1) q.2.1 q.2.2)
          (Nat.cast_nonneg _)
        (Real.sqrt_nonneg
          (B'.YLamNormSq (landau γ hγ hc ht) s η₂ (B'.Dab Wt s q.2.1 q.2.2 g)).toReal)
        (Real.sqrt_nonneg
          (B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 h)).toReal) hc1
      calc Background.yCoeff ν k p.1 p.2 * (KA *
            B'.YkNorm Wt s 1 (q.1.1.abs + q.1.2.abs + 3) η₁ f *
            √(B'.YLamNormSq (landau γ hγ hc ht) s η₂ (B'.Dab Wt s q.2.1 q.2.2 g)).toReal *
            √(B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 h)).toReal)
          = KA * B'.YkNorm Wt s 1 (q.1.1.abs + q.1.2.abs + 3) η₁ f *
            (Background.yCoeff ν k p.1 p.2 *
            √(B'.YLamNormSq (landau γ hγ hc ht) s η₂ (B'.Dab Wt s q.2.1 q.2.2 g)).toReal *
            √(B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 h)).toReal) := by ring
        _ ≤ KA * Nf * (√(p.1.abs.factorial : ℝ) * Ng' * Nh) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hNf1 hKA) (hsplit.trans ?_)
              (mul_nonneg (mul_nonneg hpos (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
              (mul_nonneg hKA hNf)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hG (Real.sqrt_nonneg _)) hH
              (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
              (mul_nonneg (Real.sqrt_nonneg _) hNg')
        _ ≤ KA * Nf * (√M * Ng' * Nh) := by
            have := mul_nonneg hNg' hNh
            have := mul_nonneg hKA hNf
            nlinarith [mul_le_mul_of_nonneg_right hsq this]
        _ ≤ (KA + KB) * √M * (Nf * Ng' * Nh) := by
            nlinarith [mul_nonneg (mul_nonneg hKB hsM) hA2]
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hKA hA1)
    · have hb4 : q.2.1.abs + q.2.2.abs + 4 ≤ k - 1 := by omega
      have hNg1 : B'.YkLamNorm (landau γ hγ hc ht) Wt s 1 (q.2.1.abs + q.2.2.abs + 4) η₂ g ≤ Ng' :=
        YkLamNorm_mono hγ hc ht Wt B' s hν hν1 hb4 η₂ g hfing'
      have ha : q.1 ∈ miPairs k := by rw [PhaseCalc.mem_miPairs]; omega
      have hF := sqrt_yC_mul_Y_le Wt B' s hν k η₁ f hfinf ha
      have hc1 := yCoeff_le_fact' (p := p) (q := q.1) (k := k) (k' := k) hν hν1
        (by omega)
      have hsplit := coef_split hpos (Implosion.Background.yCoeff_nonneg_ml hν k q.1.1 q.1.2)
          (Nat.cast_nonneg _)
        (Real.sqrt_nonneg (YNormSq η₁ (B'.Dab Wt s q.1.1 q.1.2 f)).toReal)
        (Real.sqrt_nonneg
          (B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 h)).toReal) hc1
      calc Background.yCoeff ν k p.1 p.2 * (KB *
            B'.YkLamNorm (landau γ hγ hc ht) Wt s 1 (q.2.1.abs + q.2.2.abs + 4) η₂ g *
            √(YNormSq η₁ (B'.Dab Wt s q.1.1 q.1.2 f)).toReal *
            √(B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 h)).toReal)
          = KB * B'.YkLamNorm (landau γ hγ hc ht) Wt s 1 (q.2.1.abs + q.2.2.abs + 4) η₂ g *
            (Background.yCoeff ν k p.1 p.2 *
            √(YNormSq η₁ (B'.Dab Wt s q.1.1 q.1.2 f)).toReal *
            √(B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 h)).toReal) := by ring
        _ ≤ KB * Ng' * (√(p.1.abs.factorial : ℝ) * Nf * Nh) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hNg1 hKB) (hsplit.trans ?_)
              (mul_nonneg (mul_nonneg hpos (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
              (mul_nonneg hKB hNg')
            exact mul_le_mul (mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg _)) hH
              (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
              (mul_nonneg (Real.sqrt_nonneg _) hNf)
        _ ≤ KB * Ng' * (√M * Nf * Nh) := by
            have := mul_nonneg hNf hNh
            have := mul_nonneg hKB hNg'
            nlinarith [mul_le_mul_of_nonneg_right hsq this]
        _ ≤ (KA + KB) * √M * (Nf * Ng' * Nh) := by
            nlinarith [mul_nonneg (mul_nonneg hKA hsM) hA2]
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hKA hA1)

/-- **Core of (8.2b)**: both bounds of Theorem 8.1 for `k > k_L`. -/
theorem high_core {η η₁ η₂ : ℝ} (hsum : η + etaBar B.r ≤ η₁ + η₂) {ν : ℝ} (hν : 0 < ν)
    (hν1 : ν ≤ 1) (k : ℕ) (hk : kL < k) :
    ∃ CN Ck : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g h, IsPhaseRegular η₁ f →
      IsPhaseRegular η₂ g → IsPhaseRegular η h →
      |B'.YkInner Wt s ν k η (B'.nonlinColl (landau γ hγ hc ht) s f g) h| ≤
          (CN * B'.YkNorm Wt s ν kL η₁ f * B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η₂ g +
            Ck * B'.YkNorm Wt s ν k η₁ f *
              B'.YkLamNorm (landau γ hγ hc ht) Wt s ν (k - 1) η₂ g) *
            B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h ∧
      |B'.YkInner Wt s ν k η (B'.nonlinColl (landau γ hγ hc ht) s f g) h| ≤
          Ck * B'.YkNorm Wt s ν k η₁ f * B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η₂ g *
            B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h := by
  generalize hKL : kL = KL at hk ⊢
  have hKL22 : KL = 22 := hKL ▸ kL_eq
  choose Cs hCs0 KA KB hK0 hbd using fun p : MI × MI => inner_p_bound hγ hc ht B Wt KL hsum p
  set M : ℝ := (k.factorial : ℝ)
  have hM : ∀ n ≤ k, (n.factorial : ℝ) ≤ M := fun n hn => fact_le_of_le hn
  set CN := ∑ p ∈ miPairs k, Cs p * ∑ q ∈ leibnizPairs p.1 p.2, KA p q
  set C0 := ∑ p ∈ miPairs k, Cs p * ∑ q ∈ leibnizPairs p.1 p.2, (KA p q + KB p q) * √M
  have hCN : 0 ≤ CN := Finset.sum_nonneg fun p _ =>
    mul_nonneg (hCs0 p) (Finset.sum_nonneg fun q _ => (hK0 p q).1)
  have hC0 : 0 ≤ C0 := Finset.sum_nonneg fun p _ => mul_nonneg (hCs0 p)
    (Finset.sum_nonneg fun q _ =>
      mul_nonneg (add_nonneg (hK0 p q).1 (hK0 p q).2) (Real.sqrt_nonneg _))
  refine ⟨CN, CN + C0, fun B' hB' s hs f g h hf hg hh => ?_⟩
  set NfL := B'.YkNorm Wt s ν KL η₁ f
  set Nf := B'.YkNorm Wt s ν k η₁ f
  set Ng := B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η₂ g
  set Ng' := B'.YkLamNorm (landau γ hγ hc ht) Wt s ν (k - 1) η₂ g
  set Nh := B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h
  have hNfL : 0 ≤ NfL := Real.sqrt_nonneg _
  have hNf : 0 ≤ Nf := Real.sqrt_nonneg _
  have hNg : 0 ≤ Ng := Real.sqrt_nonneg _
  have hNg' : 0 ≤ Ng' := Real.sqrt_nonneg _
  have hNh : 0 ≤ Nh := Real.sqrt_nonneg _
  have hfL : NfL ≤ Nf := YkNorm_mono_k Wt B' s hν hν1 hk.le η₁ f
    (YkNormSq_lt_top Wt B hf B' hB' hs ν k).ne
  have hg' : Ng' ≤ Ng := YkLamNorm_pred_le hγ hc ht Wt B' s hν hν1 (by omega) η₂ g
    (YkLamNormSq_lt_top hγ hc ht Wt hg B' hs ν k).ne
  have key : |B'.YkInner Wt s ν k η (B'.nonlinColl (landau γ hγ hc ht) s f g) h| ≤
      CN * (NfL * Ng * Nh) + C0 * (Nf * Ng' * Nh) := by
    unfold Background.YkInner
    calc |∑ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 * ∫ X, bracket X ^ η *
          ∫ V, B'.Dab Wt s p.1 p.2 (B'.nonlinColl (landau γ hγ hc ht) s f g) X V *
            B'.Dab Wt s p.1 p.2 h X V|
        ≤ ∑ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 * (Cs p * ∑ q ∈ leibnizPairs p.1 p.2,
            bnd hγ hc ht Wt KL B' s η η₁ η₂ f g h (KA p q) (KB p q) p q) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
          rw [abs_mul, abs_of_nonneg (Implosion.Background.yCoeff_nonneg_ml hν k p.1 p.2)]
          exact mul_le_mul_of_nonneg_left (hbd p B' hB' s hs f g h hf hg hh)
            (Implosion.Background.yCoeff_nonneg_ml hν k p.1 p.2)
      _ = ∑ p ∈ miPairs k, Cs p * ∑ q ∈ leibnizPairs p.1 p.2, Background.yCoeff ν k p.1 p.2 *
            bnd hγ hc ht Wt KL B' s η η₁ η₂ f g h (KA p q) (KB p q) p q := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
      _ ≤ ∑ p ∈ miPairs k, Cs p * ∑ q ∈ leibnizPairs p.1 p.2,
            (KA p q * (NfL * Ng * Nh) + (KA p q + KB p q) * √M * (Nf * Ng' * Nh)) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun q hq => term_high hγ hc ht B Wt hKL22 hν hν1 hk hp hq
              (hK0 p q).1 (hK0 p q).2 B' hB' hs hf hg hh hM) (hCs0 p)
      _ = CN * (NfL * Ng * Nh) + C0 * (Nf * Ng' * Nh) := by
          simp only [CN, C0, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_add]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl
            fun q _ => by ring) (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl
            fun q _ => by ring)
  have hA := mul_nonneg (mul_nonneg hNfL hNg) hNh
  have hB := mul_nonneg (mul_nonneg hNf hNg') hNh
  refine ⟨key.trans ?_, key.trans ?_⟩
  · have : C0 * (Nf * Ng' * Nh) ≤ (CN + C0) * (Nf * Ng' * Nh) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCN) hB
    nlinarith
  · have e1 : NfL * Ng * Nh ≤ Nf * Ng * Nh :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfL hNg) hNh
    have e2 : Nf * Ng' * Nh ≤ Nf * Ng * Nh :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg' hNf) hNh
    have := mul_le_mul_of_nonneg_left e1 hCN
    have := mul_le_mul_of_nonneg_left e2 hC0
    nlinarith

end T81

/-! ### Theorem 8.1 -/

section Theorem81

variable (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ) (B : Background)
  (Wt : SpatialWeight)

/-- The exponent window of Theorem 8.1: `η, η₁, η₂ ∈ [η_, η̄]`, `η₁ + η₂ ≥ η + η̄`. -/
def EtaWindow (r etaLow η η₁ η₂ : ℝ) : Prop :=
  η ∈ Icc etaLow (etaBar r) ∧ η₁ ∈ Icc etaLow (etaBar r) ∧ η₂ ∈ Icc etaLow (etaBar r) ∧
    η + etaBar r ≤ η₁ + η₂

/-- **BCGJVY Theorem 8.1, (8.2a)**: for `k ≤ k_L`,
`|⟨N(f, g), h⟩_{Y^k_η}| ≤ C̄_N ‖f‖_{Y^{k_L}_{η₁}} ‖g‖_{Y^k_{Λ,η₂}} ‖h‖_{Y^k_{Λ,η}}`, with `η_`
satisfying (8.1). -/
theorem nonlinear_low (hadm : Admissible γ B.r) {etaLow : ℝ} (h1 : etaLow < etaBar B.r)
    (h2 : etaBar B.r - etaLow ≤ (1 + omega γ B.r) * B.r / 2) (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    {η η₁ η₂ : ℝ} (hw : EtaWindow B.r etaLow η η₁ η₂) :
    ∃ CN : ℝ, ∀ k, k ≤ kL → ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g h, IsPhaseRegular η₁ f →
      IsPhaseRegular η₂ g → IsPhaseRegular η h →
      |B'.YkInner Wt s ν k η (B'.nonlinColl (landau γ hγ hc ht) s f g) h| ≤
        CN * B'.YkNorm Wt s ν kL η₁ f * B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η₂ g *
          B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h := by
  have _ := hadm; have _ := h1; have _ := h2
  exact T81.low_core hγ hc ht B Wt hw.2.2.2 hν hν1

/-- **BCGJVY Theorem 8.1, (8.2b)**: for `k > k_L`,
`|⟨N(f, g), h⟩_{Y^k_η}| ≤ (C̄_N ‖f‖_{Y^{k_L}_{η₁}} ‖g‖_{Y^k_{Λ,η₂}} + C_k ‖f‖_{Y^k_{η₁}}
‖g‖_{Y^{k−1}_{Λ,η₂}}) ‖h‖_{Y^k_{Λ,η}} ≤ C_k ‖f‖_{Y^k_{η₁}} ‖g‖_{Y^k_{Λ,η₂}} ‖h‖_{Y^k_{Λ,η}}`. -/
theorem nonlinear_high (hadm : Admissible γ B.r) {etaLow : ℝ} (h1 : etaLow < etaBar B.r)
    (h2 : etaBar B.r - etaLow ≤ (1 + omega γ B.r) * B.r / 2) (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    {η η₁ η₂ : ℝ} (hw : EtaWindow B.r etaLow η η₁ η₂) (k : ℕ) (hk : kL < k) :
    ∃ CN Ck : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g h, IsPhaseRegular η₁ f →
      IsPhaseRegular η₂ g → IsPhaseRegular η h →
      |B'.YkInner Wt s ν k η (B'.nonlinColl (landau γ hγ hc ht) s f g) h| ≤
          (CN * B'.YkNorm Wt s ν kL η₁ f * B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η₂ g +
            Ck * B'.YkNorm Wt s ν k η₁ f *
              B'.YkLamNorm (landau γ hγ hc ht) Wt s ν (k - 1) η₂ g) *
            B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h ∧
      |B'.YkInner Wt s ν k η (B'.nonlinColl (landau γ hγ hc ht) s f g) h| ≤
          Ck * B'.YkNorm Wt s ν k η₁ f * B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η₂ g *
            B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h := by
  have _ := hadm; have _ := h1; have _ := h2
  exact T81.high_core hγ hc ht B Wt hw.2.2.2 hν hν1 k hk

/-- **Theorem 8.1 in the form of `CollisionYEstimates.nonlinear`** (proved from (8.2a), (8.2b)):
`|⟨N(f, g), h⟩_{Y^k_η}| ≤ C ‖f‖_{Y^{max(k, k_L)}_{η₁}} ‖g‖_{Y^k_{Λ,η₂}} ‖h‖_{Y^k_{Λ,η}}`. -/
theorem landau_nonlinear (hadm : Admissible γ B.r) {etaLow : ℝ} (h1 : etaLow < etaBar B.r)
    (h2 : etaBar B.r - etaLow ≤ (1 + omega γ B.r) * B.r / 2) :
    ∀ (ν : ℝ), 0 < ν → ν ≤ 1 → ∀ (k : ℕ) (η η₁ η₂ : ℝ),
    η ∈ Icc etaLow (etaBar B.r) → η₁ ∈ Icc etaLow (etaBar B.r) →
    η₂ ∈ Icc etaLow (etaBar B.r) → η + etaBar B.r ≤ η₁ + η₂ →
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g h, IsPhaseRegular η₁ f →
      IsPhaseRegular η₂ g → IsPhaseRegular η h →
      |B'.YkInner Wt s ν k η (B'.nonlinColl (landau γ hγ hc ht) s f g) h| ≤
        C * B'.YkNorm Wt s ν (max k 22) η₁ f *
          B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η₂ g *
          B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h := by
  intro ν hν hν1 k η η₁ η₂ hη hη₁ hη₂ hsum
  have hw : EtaWindow B.r etaLow η η₁ η₂ := ⟨hη, hη₁, hη₂, hsum⟩
  by_cases hk : k ≤ kL
  · obtain ⟨CN, hCN⟩ := nonlinear_low hγ hc ht B Wt hadm h1 h2 ν hν hν1 hw
    refine ⟨CN, fun B' hB s hs f g h hf hg hh => ?_⟩
    have hmax : max k 22 = kL := by rw [kL_eq] at hk ⊢; exact max_eq_right hk
    rw [hmax]
    exact hCN k hk B' hB s hs f g h hf hg hh
  · rw [not_le] at hk
    obtain ⟨CN, Ck, hC⟩ := nonlinear_high hγ hc ht B Wt hadm h1 h2 ν hν hν1 hw k hk
    refine ⟨Ck, fun B' hB s hs f g h hf hg hh => ?_⟩
    have hmax : max k 22 = k := by rw [kL_eq] at hk; exact max_eq_left hk.le
    rw [hmax]
    exact (hC B' hB s hs f g h hf hg hh).2

end Theorem81

end KineticTheory.Landau.Implosion
