import PDEResearchLib.KineticTheory.Landau.Implosion.CollisionEnergy.Theorem81
import PDEResearchLib.KineticTheory.Implosion.Spaces.ProjMacroRep
import PDEResearchLib.KineticTheory.Landau.Implosion.CollisionEnergy.Lemma65

/-!
# Theorem 8.1, the macroscopic estimates (8.4a), (8.4b) (BCGJVY §8)

BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981.

For macroscopic `g = P_M g`, `‖D_{α,β} g‖_σ ≲ C̄_s^{(γ+3)/2} (S_{|α|+|β|} g)^{1/2}` with
`S_n g(X) = Σ_{|p| ≤ n} ‖D_p g(X)‖²_{L²_V}` (`PMRep.sigma_Dab_projMacro_le`, from (C.27)). Inserted
into the pointwise estimate (8.5) (`slice_bound`), with `‖h‖_{L²} ≲ C̄_s^{−(γ+3)/2}‖h‖_σ`
(`l2_le_sigma`, from (5.8)) for (8.4a), Hölder in `X` and the embeddings (B.7b), (B.7c) on the
factor with fewer derivatives, this gives:

* `macro_core_a` (8.4a), `macro_core_b` (8.4b) (the latter, as printed, with `f`, `g` at `η_`
  and `h` at `η ≤ η̄`, via the profile bound `⟨X⟩^η C̄_s^{(γ−3)/2} ≲ ⟨X⟩^{(η+2η_+3)/2}`,
  `profile_bound_macro`, under (8.1));
* `nonlinear_macro_proof`, `nonlinear_macro'_proof`: the same with the argument lists of
  `nonlinear_macro`, `nonlinear_macro'`;
* `nonlinear_macro` (8.4a), `nonlinear_macro'` (8.4b), `landauYEstimates` (the
  `CollisionYEstimates` of the Landau instance, Lemma 6.5 + Theorem 8.1; all fields proved), moved
  here from `Theorem81.lean` (they are downstream of the above and of `Lemma65.lean`).

The constants depend on `k`, `ν` and the exponents (BCGJVY: `≲_k`). Since `ν ≤ 1`, all
coefficients `ν^{|α|+|β|−k}|α|!/α!` of `Y^k` are `≥ 1`, so single terms are bounded by the full
norms without loss (`lint_l2_le`, `lint_sigma_le`, `lint_Gn_le`).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_pos bracket_rpow_split contDiff_bracket_rpow continuous_bracket
  one_le_bracket)

variable {γ : ℝ}

namespace T81

open KineticTheory.Implosion.PhaseCalc

variable (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ) (B : Background)
  (Wt : SpatialWeight)

/-! ### Hölder with a weighted sup -/

omit hγ hc ht B Wt in
/-- Hölder in `X` after bounding one factor by its sup: if `Z ≤ K A F₁ F₂`, `A ≤ M`,
`‖F₁‖_{L²} ≤ N₁`, `‖F₂‖_{L²} ≤ N₂`, then `∫ Z ≤ K M N₁ N₂`. -/
theorem lintegral_ofReal_le_mul_mul_mul {Z A F1 F2 : Vel 3 → ℝ} (hA0 : ∀ X, 0 ≤ A X)
    (h1 : ∀ X, 0 ≤ F1 X)
    (h2 : ∀ X, 0 ≤ F2 X) (m1 : Measurable F1) (m2 : Measurable F2) {K M N1 N2 : ℝ}
    (hK : 0 ≤ K) (hM : ∀ X, A X ≤ M) (hZ : ∀ X, Z X ≤ K * A X * F1 X * F2 X)
    (hN1 : 0 ≤ N1) (hN2 : 0 ≤ N2)
    (f1 : (∫⁻ X, ENNReal.ofReal (F1 X ^ 2)) ≤ ENNReal.ofReal (N1 ^ 2))
    (f2 : (∫⁻ X, ENNReal.ofReal (F2 X ^ 2)) ≤ ENNReal.ofReal (N2 ^ 2)) :
    (∫⁻ X, ENNReal.ofReal (Z X)) ≤ ENNReal.ofReal (K * M * N1 * N2) := by
  have hM0 : 0 ≤ M := (hA0 0).trans (hM 0)
  have hZ' : ∀ X, Z X ≤ (K * M) * F1 X * F2 X := fun X => (hZ X).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM X) hK) (h1 X)) (h2 X))
  have key := lintegral_ofReal_le_mul_sqrt_mul_sqrt h1 h2 m1 m2 (mul_nonneg hK hM0) hZ'
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top f1) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top f2)
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have hs : ∀ {I : ℝ≥0∞} {N : ℝ}, 0 ≤ N → I ≤ ENNReal.ofReal (N ^ 2) → √I.toReal ≤ N := by
    intro I N hN hI
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
    rw [ENNReal.toReal_ofReal (sq_nonneg N)] at this
    calc √I.toReal ≤ √(N ^ 2) := Real.sqrt_le_sqrt this
      _ = N := Real.sqrt_sq hN
  have s1 := hs hN1 f1
  have s2 := hs hN2 f2
  have : 0 ≤ K * M := mul_nonneg hK hM0
  exact mul_le_mul (mul_le_mul_of_nonneg_left s1 this) s2 (Real.sqrt_nonneg _)
    (mul_nonneg this hN1)

/-! ### Single terms against the full norms (`ν ≤ 1`) -/

omit hγ hc ht B Wt in
/-- If `I ≠ ⊤`, then the nonnegative extended-real value of `√I.toReal ^ 2` equals `I`. -/
theorem ofReal_sq_sqrt_toReal {I : ℝ≥0∞} (hI : I ≠ ⊤) : ENNReal.ofReal (√I.toReal ^ 2) = I := by
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hI]

omit B in
/-- `∫ (⟨X⟩^{η/2} ‖D_p g‖_σ)² ≤ ‖g‖²_{Y^k_{Λ,η}}` for `p ∈ miPairs k`, `ν ≤ 1`. -/
theorem lint_sigma_le (B' : Background) {s : ℝ} (hs : 0 ≤ s) {ν : ℝ} (hν : 0 < ν)
    (hν1 : ν ≤ 1) {k : ℕ} {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) {p : MI × MI}
    (hp : p ∈ miPairs k) :
    (∫⁻ X, ENNReal.ofReal ((bracket X ^ (η / 2) *
      sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 g X)) ^ 2)) ≤
      ENNReal.ofReal (B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η g ^ 2) := by
  rw [lintegral_sigma_sq hγ hc ht B' s η fun X => isSchwartzFn_Dab_slice Wt hg B' s p.1 p.2 X]
  have hfin := (YkLamNormSq_lt_top hγ hc ht Wt hg B' hs ν k).ne
  unfold Background.YkLamNorm
  rw [ofReal_sq_sqrt_toReal hfin]
  unfold Background.YkLamNormSq
  refine le_trans ?_ (Finset.single_le_sum (f := fun p : MI × MI => ENNReal.ofReal
    (Background.yCoeff ν k p.1 p.2) * B'.YLamNormSq (landau γ hγ hc ht) s η
      (B'.Dab Wt s p.1 p.2 g)) (fun _ _ => zero_le) hp)
  refine le_mul_of_one_le_left zero_le ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Implosion.Background.CrossAux.one_le_yCoeff hν hν1 hp)

omit hγ hc ht in
/-- `∫ (⟨X⟩^{η/2} ‖D_p f‖_{L²})² ≤ ‖f‖²_{Y^k_η}` for `p ∈ miPairs k`, `ν ≤ 1`. -/
theorem lint_l2_le (B' : Background) (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {ν : ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) {k : ℕ} {η : ℝ} {f : PhaseFn} (hf : IsPhaseRegular η f)
    {p : MI × MI} (hp : p ∈ miPairs k) :
    (∫⁻ X, ENNReal.ofReal ((bracket X ^ (η / 2) * l2Norm (B'.Dab Wt s p.1 p.2 f X)) ^ 2)) ≤
      ENNReal.ofReal (B'.YkNorm Wt s ν k η f ^ 2) := by
  rw [lintegral_l2_sq η fun X => L55.lintegral_sq_ne_top
    (isSchwartzFn_Dab_slice Wt hf B' s p.1 p.2 X)]
  have hfin := (YkNormSq_lt_top Wt B hf B' hB' hs ν k).ne
  unfold Background.YkNorm
  rw [ofReal_sq_sqrt_toReal hfin]
  unfold Background.YkNormSq
  refine le_trans ?_ (Finset.single_le_sum (f := fun p : MI × MI => ENNReal.ofReal
    (Background.yCoeff ν k p.1 p.2) * YNormSq η (B'.Dab Wt s p.1 p.2 f))
      (fun _ _ => zero_le) hp)
  refine le_mul_of_one_le_left zero_le ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Implosion.Background.CrossAux.one_le_yCoeff hν hν1 hp)

/-! ### The function `G_n = (S_n g)^{1/2}` -/

/-- `G_n g(X) = (Σ_{|p| ≤ n} ‖D_p g(X)‖²_{L²_V})^{1/2}`. -/
def Gn (B' : Background) (s : ℝ) (n : ℕ) (g : PhaseFn) (X : Vel 3) : ℝ :=
  √(PMRep.Sn B' Wt s n g X).toReal

omit hγ hc ht B in
/-- `Gn Wt B' s n g X` is nonnegative. -/
theorem Gn_nonneg (B' : Background) (s : ℝ) (n : ℕ) (g : PhaseFn) (X : Vel 3) :
    0 ≤ Gn Wt B' s n g X := Real.sqrt_nonneg _

omit hγ hc ht B in
/-- If `g` belongs to the phase regularity class of spatial weight exponent `η`, then `PMRep.Sn B'
Wt s n g X` is finite. -/
theorem Sn_ne_top (B' : Background) (s : ℝ) (n : ℕ) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) (X : Vel 3) : PMRep.Sn B' Wt s n g X ≠ ⊤ := by
  unfold PMRep.Sn
  exact (ENNReal.sum_lt_top.2 fun p _ => (L55.lintegral_sq_ne_top
    (isSchwartzFn_Dab_slice Wt hg B' s p.1 p.2 X)).lt_top).ne

omit hγ hc ht B in
/-- If `g` is jointly smooth, then `Gn Wt B' s n g` is measurable. -/
theorem measurable_Gn (B' : Background) (s : ℝ) (n : ℕ) {g : PhaseFn} (hg : Sm g) :
    Measurable (Gn Wt B' s n g) := by
  have h : Measurable fun X => PMRep.Sn B' Wt s n g X := by
    unfold PMRep.Sn
    exact Finset.measurable_sum _ fun p _ =>
      measurable_l2NormSq_slice (sm_Dab Wt B' s hg p.1 p.2)
  exact h.ennreal_toReal.sqrt

omit hγ hc ht in
/-- `∫ (⟨X⟩^{η/2} G_n g)² ≤ ‖g‖²_{Y^k_η}` for `n ≤ k`, `ν ≤ 1`. -/
theorem lint_Gn_le (B' : Background) (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {ν : ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) {n k : ℕ} (hnk : n ≤ k) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) :
    (∫⁻ X, ENNReal.ofReal ((bracket X ^ (η / 2) * Gn Wt B' s n g X) ^ 2)) ≤
      ENNReal.ofReal (B'.YkNorm Wt s ν k η g ^ 2) := by
  have hfin := (YkNormSq_lt_top Wt B hg B' hB' hs ν k).ne
  unfold Background.YkNorm
  rw [ofReal_sq_sqrt_toReal hfin]
  have e : ∀ X : Vel 3, ENNReal.ofReal ((bracket X ^ (η / 2) * Gn Wt B' s n g X) ^ 2) =
      ∑ p ∈ miPairs n, ENNReal.ofReal (bracket X ^ η) *
        ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 g X V ^ 2) := by
    intro X
    have hJ := bracket_pos X
    rw [mul_pow, Gn, ENNReal.ofReal_mul (by positivity), ofReal_sq_sqrt_toReal
      (Sn_ne_top Wt B' s n hg X), ← Real.rpow_natCast, ← Real.rpow_mul hJ.le, PMRep.Sn,
      Finset.mul_sum]
    congr 3; push_cast; ring_nf
  simp_rw [e]
  rw [lintegral_finsetSum' _ fun p _ => (ENNReal.measurable_ofReal.comp
    (contDiff_bracket_rpow η).continuous.measurable).mul
      (measurable_l2NormSq_slice (sm_Dab Wt B' s hg.1 p.1 p.2)) |>.aemeasurable]
  unfold Background.YkNormSq
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Implosion.Background.FMAux.miPairs_mono hnk)
    fun _ _ _ => zero_le).trans (Finset.sum_le_sum fun p hp => ?_)
  refine le_mul_of_one_le_left zero_le ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Implosion.Background.CrossAux.one_le_yCoeff hν hν1 hp)

omit hγ hc ht B Wt in
/-- If `∀ i, 0 ≤ a i`, then `√(∑ i ∈ S, a i)` is bounded above by `∑ i ∈ S, √(a i)`. -/
theorem sqrt_sum_le_sum_sqrt {ι : Type*} (S : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    √(∑ i ∈ S, a i) ≤ ∑ i ∈ S, √(a i) := by
  have h0 : 0 ≤ ∑ i ∈ S, √(a i) := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  rw [Real.sqrt_le_left h0]
  calc ∑ i ∈ S, a i = ∑ i ∈ S, √(a i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => (Real.sq_sqrt (ha i)).symm
    _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => Real.sqrt_nonneg _

omit hγ hc ht in
/-- **(B.7b) for `G_n`**: `⟨X⟩^{(η+3)/2} G_n g(X) ≲ ‖g‖_{Y^m_η}` for `n + 3 ≤ m`. -/
theorem sup_Gn_le (η : ℝ) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' →
    ∀ s, 0 ≤ s → ∀ m, n + 3 ≤ m → ∀ {ν : ℝ}, 0 < ν → ν ≤ 1 → ∀ g, IsPhaseRegular η g → ∀ X,
      bracket X ^ ((η + 3) / 2) * Gn Wt B' s n g X ≤ K * B'.YkNorm Wt s ν m η g := by
  choose K hK0 hK using fun p : MI × MI => sup_Dab_l2_le B Wt η p.1 p.2
  refine ⟨∑ p ∈ miPairs n, K p, Finset.sum_nonneg fun p _ => hK0 p,
    fun B' hB' s hs m hnm ν hν hν1 g hg X => ?_⟩
  have hJ := bracket_pos X
  have hJ0 : 0 ≤ bracket X ^ ((η + 3) / 2) := by positivity
  have hG : Gn Wt B' s n g X ≤ ∑ p ∈ miPairs n, l2Norm (B'.Dab Wt s p.1 p.2 g X) := by
    unfold Gn PMRep.Sn
    rw [ENNReal.toReal_sum fun p _ => L55.lintegral_sq_ne_top
      (isSchwartzFn_Dab_slice Wt hg B' s p.1 p.2 X)]
    exact sqrt_sum_le_sum_sqrt _ _ fun p => ENNReal.toReal_nonneg
  have hfin := (YkNormSq_lt_top Wt B hg B' hB' hs ν m).ne
  calc bracket X ^ ((η + 3) / 2) * Gn Wt B' s n g X
      ≤ bracket X ^ ((η + 3) / 2) * ∑ p ∈ miPairs n, l2Norm (B'.Dab Wt s p.1 p.2 g X) :=
        mul_le_mul_of_nonneg_left hG hJ0
    _ = ∑ p ∈ miPairs n, bracket X ^ ((η + 3) / 2) * l2Norm (B'.Dab Wt s p.1 p.2 g X) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ p ∈ miPairs n, K p * B'.YkNorm Wt s ν m η g := Finset.sum_le_sum fun p hp => by
        refine (hK p B' hB' s hs g hg X).trans (mul_le_mul_of_nonneg_left ?_ (hK0 p))
        exact YkNorm_mono Wt B' s hν hν1 (by rw [PhaseCalc.mem_miPairs] at hp; omega) η g hfin
    _ = _ := (Finset.sum_mul _ _ _).symm

/-! ### Pointwise bounds: `L²` against `σ`, and the macroscopic `σ` bound -/

omit hc ht B Wt in
include hγ in
/-- `C̄^{(γ+3)/2} ‖h‖_{L²} ≲ ‖h‖_σ` (lower half of (5.8): `∫ Λ h² ≲ ‖h‖²_σ`, `Λ ≥ c^{γ+3}`). -/
theorem l2_le_sigma : ∃ K : ℝ, 0 ≤ K ∧ ∀ c, 0 < c → ∀ (u : Vel 3) (h : Vel 3 → ℝ),
    IsSchwartzFn h → c ^ ((γ + 3) / 2) * l2Norm h ≤ K * sigmaLoc γ c u h := by
  obtain ⟨C, hC, hlam⟩ := lam_le_sigmaLocSq hγ
  refine ⟨√C, Real.sqrt_nonneg _, fun c hc u h hh => ?_⟩
  have hfin : sigmaLocSq γ c u h ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (landauDissNormSq_lt_top hγ (isSchwartzFn_ref hh hc.ne' u)).ne
  have h1 : ENNReal.ofReal (c ^ (γ + 3)) * l2NormSq h ≤
      ENNReal.ofReal C * sigmaLocSq γ c u h := by
    refine le_trans ?_ (hlam c hc u h hh)
    unfold l2NormSq
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun V => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    unfold LamLoc
    have hj : 1 ≤ bracket (ringV c u V) ^ (γ + 2) :=
      Real.one_le_rpow (one_le_bracket _) (by linarith)
    have : 0 ≤ c ^ (γ + 3) := by positivity
    nlinarith
  have hl2 : l2NormSq h ≠ ⊤ := L55.lintegral_sq_ne_top hh
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hC.le] at h2
  have e : c ^ ((γ + 3) / 2) = √(c ^ (γ + 3)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hc.le]; ring_nf
  unfold l2Norm sigmaLoc
  rw [e, ← Real.sqrt_mul (Real.rpow_nonneg hc.le _), ← Real.sqrt_mul hC.le]
  exact Real.sqrt_le_sqrt h2

include hγ hc ht in
/-- **The macroscopic `σ` bound** (BCGJVY proof of (8.4), (C.27)): for `g = P_M g`,
`‖D_b g(X)‖_σ ≲ C̄_s^{(γ+3)/2} G_{|b|} g(X)`. -/
theorem sigma_macro_le (b : MI × MI) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
    ∀ {η : ℝ} (g : PhaseFn), IsPhaseRegular η g → B'.projMacro s g = g → ∀ X,
      sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) ≤
        K * (B'.Cs s X ^ ((γ + 3) / 2) * Gn Wt B' s (b.1.abs + b.2.abs) g X) := by
  obtain ⟨C, hC0, hC⟩ := PMRep.sigma_Dab_projMacro_le B (landau γ hγ hc ht) Wt b.1 b.2
  refine ⟨√C, Real.sqrt_nonneg _, fun B' hB' s hs η g hg hmac X => ?_⟩
  have h := hC B' hB' s hs η g hg X
  rw [hmac, sigmaNormSq_landau, landau_γ] at h
  have hcs := B'.Cs_pos s X
  have hSn := Sn_ne_top Wt B' s (b.1.abs + b.2.abs) hg X
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) hSn) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hcs.le _)] at h2
  have e : B'.Cs s X ^ ((γ + 3) / 2) = √(B'.Cs s X ^ (γ + 3)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hcs.le]; ring_nf
  unfold sigmaLoc Gn
  rw [e, ← Real.sqrt_mul (Real.rpow_nonneg hcs.le _), ← Real.sqrt_mul hC0]
  refine Real.sqrt_le_sqrt (h2.trans (le_of_eq ?_))
  ring

omit hγ hc ht Wt in
/-- The profile bound of (8.4b): `⟨X⟩^η C̄_s^{−3} C̄_s^{(γ+3)/2} ≲ ⟨X⟩^{(η+2η_+3)/2}` when
`η̄ − η_ ≤ (1 + ω) r/2` and `η ≤ η̄` (`C̄_s ≳ ⟨X⟩^{1−r}`, `γ ≤ 2`). BCGJVY end of §8: the
exponent condition is `2η_ ≥ η + η̄ − r(1 + ω)`, since `η̄ − r(1 + ω) = (3 − γ)(r − 1) − 3`. -/
theorem profile_bound_macro (hadm : Admissible γ B.r) {ηl η : ℝ}
    (hηl : etaBar B.r - ηl ≤ (1 + omega γ B.r) * B.r / 2) (hη : η ≤ etaBar B.r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s X,
      bracket X ^ η * (B'.Cs s X)⁻¹ ^ 3 * B'.Cs s X ^ ((γ + 3) / 2) ≤
        K * bracket X ^ ((η + ηl + ηl + 3) / 2) := by
  obtain ⟨c, Kc, hc0, -, hb⟩ := Background.SpAux.Cs_bounds B
  have hro := hadm.r_mul_one_add_omega
  have hex : (3 - γ) / 2 * (B.r - 1) + (η - ηl - ηl - 3) / 2 ≤ 0 := by
    have e : (1 + omega γ B.r) * B.r / 2 = (γ + 3) * (B.r - 1) / 2 := by rw [← hro]; ring
    rw [e] at hηl; unfold etaBar at hηl hη; nlinarith
  have hγ2 := hadm.le_two
  set e := (γ - 3) / 2 with he_def
  have he : e ≤ 0 := by rw [he_def]; linarith
  refine ⟨c ^ e, (Real.rpow_pos_of_pos hc0 _).le, fun B' hB' s X => ?_⟩
  have hJ := bracket_pos X
  have hJ1 := one_le_bracket X
  have hcs := B'.Cs_pos s X
  have h1 := (hb B' hB' s X).1
  have e1 : (B'.Cs s X)⁻¹ ^ 3 * B'.Cs s X ^ ((γ + 3) / 2) = B'.Cs s X ^ e := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hcs.le, ← Real.rpow_add hcs, he_def]
    congr 1; push_cast; ring
  have e2 : B'.Cs s X ^ e ≤ (c * bracket X ^ (-B.r + 1)) ^ e :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h1 he
  rw [Real.mul_rpow hc0.le (by positivity), ← Real.rpow_mul hJ.le] at e2
  have hee : (-B.r + 1) * e = (3 - γ) / 2 * (B.r - 1) := by rw [he_def]; ring
  have e3 : bracket X ^ η * bracket X ^ ((-B.r + 1) * e) ≤ bracket X ^ ((η + ηl + ηl + 3) / 2) := by
    rw [← Real.rpow_add hJ]
    exact Real.rpow_le_rpow_of_exponent_le hJ1 (by rw [hee]; linarith)
  calc bracket X ^ η * (B'.Cs s X)⁻¹ ^ 3 * B'.Cs s X ^ ((γ + 3) / 2)
      = bracket X ^ η * B'.Cs s X ^ e := by rw [mul_assoc, e1]
    _ ≤ bracket X ^ η * (c ^ e * bracket X ^ ((-B.r + 1) * e)) :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
    _ = c ^ e * (bracket X ^ η * bracket X ^ ((-B.r + 1) * e)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e3 (by positivity)


/-! ### The `X`-integral of one term of (8.5) -/

/-- **One term of (8.5) for (8.4a)** (`g = P_M g`, `|a| + |b| ≤ k`, `p ∈ miPairs k`): the sup is
taken on `f` (in `σ`, (B.7c)) if `|a| + 4 ≤ k`, otherwise on `g` (in `L²`, (B.7b)). -/
theorem termMa {η η₁ η₂ : ℝ} (hsum : η + etaBar B.r ≤ η₁ + η₂) (k : ℕ) (a b p : MI × MI) :
    ∃ K : ℝ, 0 ≤ K ∧ (a.1.abs + a.2.abs + (b.1.abs + b.2.abs) ≤ k → p ∈ miPairs k → 8 ≤ k →
      ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ {ν : ℝ}, 0 < ν → ν ≤ 1 → ∀ f g h : PhaseFn,
      IsPhaseRegular η₁ f → IsPhaseRegular η₂ g → IsPhaseRegular η h → B'.projMacro s g = g →
      (∫⁻ X, ENNReal.ofReal (bracket X ^ η * ((B'.Cs s X)⁻¹ ^ 3 *
        l2Norm (B'.Dab Wt s a.1 a.2 f X) *
        sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) *
        sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X)))) ≤
      ENNReal.ofReal (K * B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η₁ f *
        B'.YkNorm Wt s ν k η₂ g * B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h)) := by
  set nb := b.1.abs + b.2.abs
  obtain ⟨K1, hK10, hK1⟩ := l2_le_sigma hγ
  obtain ⟨K2, hK20, hK2⟩ := sigma_macro_le hγ hc ht B Wt b
  obtain ⟨Kp, hKp0, hKp⟩ := profile_bound B hsum
  obtain ⟨KA, hKA0, hKA⟩ := sup_Dab_sigma_le hγ hc ht B Wt η₁ a.1 a.2
  obtain ⟨KB, hKB0, hKB⟩ := sup_Gn_le B Wt η₂ nb
  refine ⟨Kp * K1 * K2 * (KA + KB), by positivity,
    fun hab hp hk8 B' hB' s hs ν hν hν1 f g h hf hg hh hmac => ?_⟩
  have hJc : ∀ e : ℝ, Continuous fun X : Vel 3 => bracket X ^ e := fun e =>
    continuous_bracket.rpow_const fun X => Or.inl (bracket_pos X).ne'
  set σf : Vel 3 → ℝ := fun X => sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s a.1 a.2 f X)
  set σh : Vel 3 → ℝ := fun X => sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X)
  set G := Gn Wt B' s nb g
  set Nf := B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η₁ f
  set Ng := B'.YkNorm Wt s ν k η₂ g
  set Nh := B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h
  have hNf : 0 ≤ Nf := Real.sqrt_nonneg _
  have hNg : 0 ≤ Ng := Real.sqrt_nonneg _
  have hNh : 0 ≤ Nh := Real.sqrt_nonneg _
  have hσf0 : ∀ X, 0 ≤ σf X := fun X => Real.sqrt_nonneg _
  have hσh0 : ∀ X, 0 ≤ σh X := fun X => Real.sqrt_nonneg _
  have hG0 : ∀ X, 0 ≤ G X := fun X => Gn_nonneg Wt B' s nb g X
  have mσf : Measurable σf := (measurable_sigmaLocSq_slice hγ B' s
    (sm_Dab Wt B' s hf.1 a.1 a.2)).ennreal_toReal.sqrt
  have mσh : Measurable σh := (measurable_sigmaLocSq_slice hγ B' s
    (sm_Dab Wt B' s hh.1 p.1 p.2)).ennreal_toReal.sqrt
  have mG : Measurable G := measurable_Gn Wt B' s nb hg.1
  have ha : a ∈ miPairs k := PhaseCalc.mem_miPairs.2 (by omega)
  have hpt : ∀ X : Vel 3, bracket X ^ η * ((B'.Cs s X)⁻¹ ^ 3 * l2Norm (B'.Dab Wt s a.1 a.2 f X) *
      sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) * σh X) ≤
      Kp * K1 * K2 * bracket X ^ ((η + η₁ + η₂ + 3) / 2) * σf X * G X * σh X := by
    intro X
    have hcs := B'.Cs_pos s X
    have hl : 0 ≤ l2Norm (B'.Dab Wt s a.1 a.2 f X) := Real.sqrt_nonneg _
    have h1 : B'.Cs s X ^ ((γ + 3) / 2) * l2Norm (B'.Dab Wt s a.1 a.2 f X) ≤ K1 * σf X :=
      hK1 (B'.Cs s X) hcs (B'.Ubar X) _ (isSchwartzFn_Dab_slice Wt hf B' s a.1 a.2 X)
    have h2 : sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) ≤
        K2 * (B'.Cs s X ^ ((γ + 3) / 2) * G X) := hK2 B' hB' s hs g hg hmac X
    have hp' := hKp B' hB' s X
    have hc3 : 0 ≤ (B'.Cs s X)⁻¹ ^ 3 := by positivity
    have hcp : 0 ≤ B'.Cs s X ^ ((γ + 3) / 2) := Real.rpow_nonneg hcs.le _
    have e1 : l2Norm (B'.Dab Wt s a.1 a.2 f X) *
        sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) ≤
        K1 * K2 * σf X * G X := by
      calc l2Norm (B'.Dab Wt s a.1 a.2 f X) *
            sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X)
          ≤ l2Norm (B'.Dab Wt s a.1 a.2 f X) *
              (K2 * (B'.Cs s X ^ ((γ + 3) / 2) * G X)) := mul_le_mul_of_nonneg_left h2 hl
        _ = K2 * G X * (B'.Cs s X ^ ((γ + 3) / 2) * l2Norm (B'.Dab Wt s a.1 a.2 f X)) := by
            ring
        _ ≤ K2 * G X * (K1 * σf X) := by
            have := hG0 X
            exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hK20 this)
        _ = _ := by ring
    have hJ := bracket_pos X
    calc bracket X ^ η * ((B'.Cs s X)⁻¹ ^ 3 * l2Norm (B'.Dab Wt s a.1 a.2 f X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) * σh X)
        = (bracket X ^ η * (B'.Cs s X)⁻¹ ^ 3) * (l2Norm (B'.Dab Wt s a.1 a.2 f X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X)) * σh X := by ring
      _ ≤ (Kp * bracket X ^ ((η + η₁ + η₂ + 3) / 2)) * (K1 * K2 * σf X * G X) * σh X := by
          have := hσf0 X; have := hG0 X; have := hσh0 X
          have := mul_nonneg hl (Real.sqrt_nonneg
            (sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X)).toReal)
          gcongr
      _ = _ := by ring
  have hK0 : 0 ≤ Kp * K1 * K2 := by positivity
  have f2 := lint_sigma_le hγ hc ht Wt B' hs hν hν1 hh hp
  by_cases hcase : a.1.abs + a.2.abs + 4 ≤ k
  · -- sup on `f`
    have hfin := (YkLamNormSq_lt_top hγ hc ht Wt hf B' hs ν k).ne
    have hM : ∀ X : Vel 3, bracket X ^ ((η₁ + 3) / 2) * σf X ≤ KA * Nf := fun X =>
      (hKA B' hB' s hs f hf X).trans (mul_le_mul_of_nonneg_left
        (YkLamNorm_mono hγ hc ht Wt B' s hν hν1 hcase η₁ f hfin) hKA0)
    have key := lintegral_ofReal_le_mul_mul_mul (A := fun X => bracket X ^ ((η₁ + 3) / 2) * σf X)
      (F1 := fun X => bracket X ^ (η₂ / 2) * G X) (F2 := fun X => bracket X ^ (η / 2) * σh X)
      (fun X => mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (hσf0 X))
      (fun X => mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (hG0 X))
      (fun X => mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (hσh0 X))
      ((hJc _).measurable.mul mG) ((hJc _).measurable.mul mσh) hK0 hM
      (fun X => (hpt X).trans (le_of_eq (by rw [bracket_rpow_split]; ring))) hNg hNh
      (lint_Gn_le B Wt B' hB' hs hν hν1 (by omega) hg) f2
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    have : KA * Nf ≤ (KA + KB) * Nf := mul_le_mul_of_nonneg_right (by linarith) hNf
    have := mul_le_mul_of_nonneg_left this hK0
    have := mul_nonneg hNg hNh
    nlinarith
  · -- sup on `g`
    have hb3 : nb + 3 ≤ k := by omega
    have hfin := (YkNormSq_lt_top Wt B hg B' hB' hs ν k).ne
    have hM : ∀ X : Vel 3, bracket X ^ ((η₂ + 3) / 2) * G X ≤ KB * Ng := fun X =>
      hKB B' hB' s hs k hb3 hν hν1 g hg X
    have key := lintegral_ofReal_le_mul_mul_mul (A := fun X => bracket X ^ ((η₂ + 3) / 2) * G X)
      (F1 := fun X => bracket X ^ (η₁ / 2) * σf X) (F2 := fun X => bracket X ^ (η / 2) * σh X)
      (fun X => mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (hG0 X))
      (fun X => mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (hσf0 X))
      (fun X => mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (hσh0 X))
      ((hJc _).measurable.mul mσf) ((hJc _).measurable.mul mσh) hK0 hM
      (fun X => (hpt X).trans (le_of_eq (by
        rw [show (η + η₁ + η₂ + 3) / 2 = (η + η₂ + η₁ + 3) / 2 by ring, bracket_rpow_split]; ring)))
      hNf hNh (lint_sigma_le hγ hc ht Wt B' hs hν hν1 hf ha) f2
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    have : KB * Ng ≤ (KA + KB) * Ng := mul_le_mul_of_nonneg_right (by linarith) hNg
    have := mul_le_mul_of_nonneg_left this hK0
    have := mul_nonneg hNf hNh
    nlinarith


/-- **One term of (8.5) for (8.4b)** (`f`, `g` at `η_`, `h` at `η ≤ η̄`, `g = P_M g`,
`|a| + |b| ≤ k`): the integrand is `≲ ⟨X⟩^{(η+2η_+3)/2} ‖D_a f‖_{L²} G_{|b|} g ‖D_p h‖_σ`
(`sigma_macro_le`, `profile_bound_macro`); the sup is taken on `f` if `|a| + 7 ≤ k`, otherwise
on `g`, both in `L²` ((B.7b)) at order `k − 4` and weight `η_`. -/
theorem termMb (hadm : Admissible γ B.r) {ηl η : ℝ}
    (hηl : etaBar B.r - ηl ≤ (1 + omega γ B.r) * B.r / 2) (hη : η ≤ etaBar B.r) (k : ℕ)
    (a b p : MI × MI) :
    ∃ K : ℝ, 0 ≤ K ∧ (a.1.abs + a.2.abs + (b.1.abs + b.2.abs) ≤ k → p ∈ miPairs k → 14 ≤ k →
      ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ {ν : ℝ}, 0 < ν → ν ≤ 1 → ∀ f g h : PhaseFn,
      IsPhaseRegular ηl f → IsPhaseRegular ηl g → IsPhaseRegular η h → B'.projMacro s g = g →
      (∫⁻ X, ENNReal.ofReal (bracket X ^ η * ((B'.Cs s X)⁻¹ ^ 3 *
        l2Norm (B'.Dab Wt s a.1 a.2 f X) *
        sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) *
        sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X)))) ≤
      ENNReal.ofReal (K * (B'.YkNorm Wt s ν (k - 4) ηl f * B'.YkNorm Wt s ν k ηl g +
          B'.YkNorm Wt s ν k ηl f * B'.YkNorm Wt s ν (k - 4) ηl g) *
        B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h)) := by
  set nb := b.1.abs + b.2.abs
  obtain ⟨K2, hK20, hK2⟩ := sigma_macro_le hγ hc ht B Wt b
  obtain ⟨Kq, hKq0, hKq⟩ := profile_bound_macro B hadm hηl hη
  obtain ⟨KA, hKA0, hKA⟩ := sup_Dab_l2_le B Wt ηl a.1 a.2
  obtain ⟨KB, hKB0, hKB⟩ := sup_Gn_le B Wt ηl nb
  refine ⟨Kq * K2 * (KA + KB), by positivity,
    fun hab hp hk14 B' hB' s hs ν hν hν1 f g h hf hg hh hmac => ?_⟩
  have hJc : ∀ e : ℝ, Continuous fun X : Vel 3 => bracket X ^ e := fun e =>
    continuous_bracket.rpow_const fun X => Or.inl (bracket_pos X).ne'
  have hJ0 : ∀ (e : ℝ) (X : Vel 3), 0 ≤ bracket X ^ e := fun e X =>
    Real.rpow_nonneg (bracket_pos X).le _
  set lf : Vel 3 → ℝ := fun X => l2Norm (B'.Dab Wt s a.1 a.2 f X)
  set σh : Vel 3 → ℝ := fun X => sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X)
  set G := Gn Wt B' s nb g
  set Nf' := B'.YkNorm Wt s ν (k - 4) ηl f
  set Ng' := B'.YkNorm Wt s ν (k - 4) ηl g
  set Nf := B'.YkNorm Wt s ν k ηl f
  set Ng := B'.YkNorm Wt s ν k ηl g
  set Nh := B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h
  have hNf' : 0 ≤ Nf' := Real.sqrt_nonneg _
  have hNg' : 0 ≤ Ng' := Real.sqrt_nonneg _
  have hNf : 0 ≤ Nf := Real.sqrt_nonneg _
  have hNg : 0 ≤ Ng := Real.sqrt_nonneg _
  have hNh : 0 ≤ Nh := Real.sqrt_nonneg _
  have hlf0 : ∀ X, 0 ≤ lf X := fun X => Real.sqrt_nonneg _
  have hσh0 : ∀ X, 0 ≤ σh X := fun X => Real.sqrt_nonneg _
  have hG0 : ∀ X, 0 ≤ G X := fun X => Gn_nonneg Wt B' s nb g X
  have mlf : Measurable lf :=
    (measurable_l2NormSq_slice (sm_Dab Wt B' s hf.1 a.1 a.2)).ennreal_toReal.sqrt
  have mσh : Measurable σh := (measurable_sigmaLocSq_slice hγ B' s
    (sm_Dab Wt B' s hh.1 p.1 p.2)).ennreal_toReal.sqrt
  have mG : Measurable G := measurable_Gn Wt B' s nb hg.1
  have ha : a ∈ miPairs k := PhaseCalc.mem_miPairs.2 (by omega)
  have hpt : ∀ X : Vel 3, bracket X ^ η * ((B'.Cs s X)⁻¹ ^ 3 * lf X *
      sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) * σh X) ≤
      Kq * K2 * bracket X ^ ((η + ηl + ηl + 3) / 2) * lf X * G X * σh X := by
    intro X
    have hcs := B'.Cs_pos s X
    have h2 : sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) ≤
        K2 * (B'.Cs s X ^ ((γ + 3) / 2) * G X) := hK2 B' hB' s hs g hg hmac X
    have hq : bracket X ^ η * (B'.Cs s X)⁻¹ ^ 3 * B'.Cs s X ^ ((γ + 3) / 2) ≤
        Kq * bracket X ^ ((η + ηl + ηl + 3) / 2) := hKq B' hB' s X
    have hc3 : 0 ≤ bracket X ^ η * (B'.Cs s X)⁻¹ ^ 3 := mul_nonneg (hJ0 η X) (by positivity)
    have := hlf0 X; have := hG0 X; have := hσh0 X
    calc bracket X ^ η * ((B'.Cs s X)⁻¹ ^ 3 * lf X *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) * σh X)
        = (bracket X ^ η * (B'.Cs s X)⁻¹ ^ 3) * lf X *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s b.1 b.2 g X) * σh X := by ring
      _ ≤ (bracket X ^ η * (B'.Cs s X)⁻¹ ^ 3) * lf X *
          (K2 * (B'.Cs s X ^ ((γ + 3) / 2) * G X)) * σh X := by gcongr
      _ = K2 * (bracket X ^ η * (B'.Cs s X)⁻¹ ^ 3 * B'.Cs s X ^ ((γ + 3) / 2)) *
          lf X * G X * σh X := by ring
      _ ≤ K2 * (Kq * bracket X ^ ((η + ηl + ηl + 3) / 2)) * lf X * G X * σh X := by
          have h3 := mul_nonneg (mul_nonneg (hlf0 X) (hG0 X)) (hσh0 X)
          linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hK20) h3]
      _ = _ := by ring
  have hK0 : 0 ≤ Kq * K2 := by positivity
  have f2 := lint_sigma_le hγ hc ht Wt B' hs hν hν1 hh hp
  have hsplit : ∀ X : Vel 3, bracket X ^ ((η + ηl + ηl + 3) / 2) =
      bracket X ^ ((ηl + 3) / 2) * bracket X ^ (ηl / 2) * bracket X ^ (η / 2) := fun X =>
    bracket_rpow_split X η ηl ηl
  by_cases hcase : a.1.abs + a.2.abs + 7 ≤ k
  · -- sup on `f`
    have hfin := (YkNormSq_lt_top Wt B hf B' hB' hs ν (k - 4)).ne
    have hM : ∀ X : Vel 3, bracket X ^ ((ηl + 3) / 2) * lf X ≤ KA * Nf' := fun X =>
      (hKA B' hB' s hs f hf X).trans (mul_le_mul_of_nonneg_left
        (YkNorm_mono Wt B' s hν hν1 (by omega) ηl f hfin) hKA0)
    have key := lintegral_ofReal_le_mul_mul_mul (A := fun X => bracket X ^ ((ηl + 3) / 2) * lf X)
      (F1 := fun X => bracket X ^ (ηl / 2) * G X) (F2 := fun X => bracket X ^ (η / 2) * σh X)
      (fun X => mul_nonneg (hJ0 _ X) (hlf0 X)) (fun X => mul_nonneg (hJ0 _ X) (hG0 X))
      (fun X => mul_nonneg (hJ0 _ X) (hσh0 X))
      ((hJc _).measurable.mul mG) ((hJc _).measurable.mul mσh) hK0 hM
      (fun X => (hpt X).trans (le_of_eq (by rw [hsplit]; ring))) hNg hNh
      (lint_Gn_le B Wt B' hB' hs hν hν1 (by omega) hg) f2
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : KA * Nf' * Ng ≤ (KA + KB) * (Nf' * Ng + Nf * Ng') := by
      have := mul_nonneg hNf hNg'; have := mul_nonneg hNf' hNg
      nlinarith
    have := mul_le_mul_of_nonneg_left e1 hK0
    have := mul_le_mul_of_nonneg_right this hNh
    nlinarith
  · -- sup on `g`
    have hb : nb + 3 ≤ k - 4 := by omega
    have hM : ∀ X : Vel 3, bracket X ^ ((ηl + 3) / 2) * G X ≤ KB * Ng' := fun X =>
      hKB B' hB' s hs (k - 4) hb hν hν1 g hg X
    have key := lintegral_ofReal_le_mul_mul_mul (A := fun X => bracket X ^ ((ηl + 3) / 2) * G X)
      (F1 := fun X => bracket X ^ (ηl / 2) * lf X) (F2 := fun X => bracket X ^ (η / 2) * σh X)
      (fun X => mul_nonneg (hJ0 _ X) (hG0 X)) (fun X => mul_nonneg (hJ0 _ X) (hlf0 X))
      (fun X => mul_nonneg (hJ0 _ X) (hσh0 X))
      ((hJc _).measurable.mul mlf) ((hJc _).measurable.mul mσh) hK0 hM
      (fun X => (hpt X).trans (le_of_eq (by rw [hsplit]; ring))) hNf hNh
      (lint_l2_le B Wt B' hB' hs hν hν1 hf ha) f2
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : KB * Ng' * Nf ≤ (KA + KB) * (Nf' * Ng + Nf * Ng') := by
      have := mul_nonneg hNf hNg'; have := mul_nonneg hNf' hNg
      nlinarith
    have := mul_le_mul_of_nonneg_left e1 hK0
    have := mul_le_mul_of_nonneg_right this hNh
    nlinarith


/-! ### Summation: (8.4a), (8.4b) -/

/-- **The `X`-integral of (8.5) for one `(α, β) = p`**, for any bounds `bd q` of the `X`-integrals
of the terms (from `slice_bound`, as `inner_p_bound`). -/
theorem inner_p_gen (p : MI × MI) {η η₁ η₂ : ℝ} : ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ B', B.Sibling B' →
    ∀ s, 0 ≤ s → ∀ f g h : PhaseFn, IsPhaseRegular η₁ f → IsPhaseRegular η₂ g →
      IsPhaseRegular η h → ∀ bd : (MI × MI) × (MI × MI) → ℝ, (∀ q, 0 ≤ bd q) →
      (∀ q ∈ leibnizPairs p.1 p.2, (∫⁻ X, ENNReal.ofReal (bracket X ^ η *
        ((B'.Cs s X)⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 f X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s q.2.1 q.2.2 g X) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 h X)))) ≤
        ENNReal.ofReal (bd q)) →
      |∫ X, bracket X ^ η * ∫ V, B'.Dab Wt s p.1 p.2 (B'.nonlinColl (landau γ hγ hc ht) s f g) X V *
          B'.Dab Wt s p.1 p.2 h X V| ≤ Cs * ∑ q ∈ leibnizPairs p.1 p.2, bd q := by
  obtain ⟨Cs, hCs0, hCs⟩ := slice_bound hγ hc ht B Wt p.1 p.2 (η₁ := η₁) (η₂ := η₂) (η := η)
  refine ⟨Cs, hCs0, fun B' hB' s hs f g h hf hg hh bd hbd0 hbd => ?_⟩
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
    hbd0 hbd
  have h1 := hCs B' hB' s hs f g h hf hg hh X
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

/-- **(8.4a), core**: for `g = P_M g` and `k ≥ k_L`,
`|⟨N(f, g), h⟩_{Y^k_η}| ≲ ‖f‖_{Y^k_{Λ,η₁}} ‖g‖_{Y^k_{η₂}} ‖h‖_{Y^k_{Λ,η}}`. -/
theorem macro_core_a {η η₁ η₂ : ℝ} (hsum : η + etaBar B.r ≤ η₁ + η₂) {ν : ℝ} (hν : 0 < ν)
    (hν1 : ν ≤ 1) (k : ℕ) (hk : kL ≤ k) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g h, IsPhaseRegular η₁ f →
      IsPhaseRegular η₂ g → IsPhaseRegular η h → B'.projMacro s g = g →
      |B'.YkInner Wt s ν k η (B'.nonlinColl (landau γ hγ hc ht) s f g) h| ≤
        C * B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η₁ f * B'.YkNorm Wt s ν k η₂ g *
          B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h := by
  have hk8 : 8 ≤ k := by rw [kL_eq] at hk; omega
  choose Cs hCs0 hCs using fun p : MI × MI =>
    inner_p_gen hγ hc ht B Wt p (η := η) (η₁ := η₁) (η₂ := η₂)
  choose K hK0 hK using fun x : ((MI × MI) × (MI × MI)) × (MI × MI) =>
    termMa hγ hc ht B Wt hsum k x.1.1 x.1.2 x.2
  refine ⟨∑ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 *
    (Cs p * ∑ q ∈ leibnizPairs p.1 p.2, K (q, p)),
    fun B' hB' s hs f g h hf hg hh hmac => ?_⟩
  set N := B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η₁ f * B'.YkNorm Wt s ν k η₂ g *
    B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h with hNdef
  have hN : 0 ≤ N := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)
  unfold Background.YkInner
  calc |∑ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 * ∫ X, bracket X ^ η *
        ∫ V, B'.Dab Wt s p.1 p.2 (B'.nonlinColl (landau γ hγ hc ht) s f g) X V *
          B'.Dab Wt s p.1 p.2 h X V|
      ≤ ∑ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 *
          (Cs p * ∑ q ∈ leibnizPairs p.1 p.2, K (q, p) * N) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        rw [abs_mul, abs_of_nonneg (Implosion.Background.yCoeff_nonneg_ml hν k p.1 p.2)]
        refine mul_le_mul_of_nonneg_left ?_ (Implosion.Background.yCoeff_nonneg_ml hν k p.1 p.2)
        refine hCs p B' hB' s hs f g h hf hg hh (fun q => K (q, p) * N)
          (fun q => mul_nonneg (hK0 _) hN) fun q hq => ?_
        have hl := (abs_le_of_leibniz hq).1
        have hpk := PhaseCalc.mem_miPairs.1 hp
        refine (hK (q, p) (by
          show q.1.1.abs + q.1.2.abs + (q.2.1.abs + q.2.2.abs) ≤ k; omega) hp hk8 B' hB' s hs
          hν hν1 f g h hf hg hh hmac).trans
          (le_of_eq ?_)
        rw [hNdef]; ring_nf
    _ = _ := by
        rw [mul_assoc, mul_assoc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_mul, hNdef]; ring

/-- **(8.4b), core**: for `g = P_M g`, `k ≥ k_L`, `η̄ − η_ ≤ (1 + ω)r/2` and `η ≤ η̄`,
`|⟨N(f, g), h⟩_{Y^k_η}| ≲ (‖f‖_{Y^{k−4}_{η_}} ‖g‖_{Y^k_{η_}} + ‖f‖_{Y^k_{η_}} ‖g‖_{Y^{k−4}_{η_}})
‖h‖_{Y^k_{Λ,η}}`. -/
theorem macro_core_b (hadm : Admissible γ B.r) {ηl η : ℝ}
    (hηl : etaBar B.r - ηl ≤ (1 + omega γ B.r) * B.r / 2) (hη : η ≤ etaBar B.r) {ν : ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) (k : ℕ) (hk : kL ≤ k) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g h, IsPhaseRegular ηl f →
      IsPhaseRegular ηl g → IsPhaseRegular η h → B'.projMacro s g = g →
      |B'.YkInner Wt s ν k η (B'.nonlinColl (landau γ hγ hc ht) s f g) h| ≤
        C * (B'.YkNorm Wt s ν (k - 4) ηl f * B'.YkNorm Wt s ν k ηl g +
          B'.YkNorm Wt s ν k ηl f * B'.YkNorm Wt s ν (k - 4) ηl g) *
          B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h := by
  have hk14 : 14 ≤ k := by rw [kL_eq] at hk; omega
  choose Cs hCs0 hCs using fun p : MI × MI =>
    inner_p_gen hγ hc ht B Wt p (η := η) (η₁ := ηl) (η₂ := ηl)
  choose K hK0 hK using fun x : ((MI × MI) × (MI × MI)) × (MI × MI) =>
    termMb hγ hc ht B Wt hadm hηl hη k x.1.1 x.1.2 x.2
  refine ⟨∑ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 *
    (Cs p * ∑ q ∈ leibnizPairs p.1 p.2, K (q, p)),
    fun B' hB' s hs f g h hf hg hh hmac => ?_⟩
  set N := (B'.YkNorm Wt s ν (k - 4) ηl f * B'.YkNorm Wt s ν k ηl g +
    B'.YkNorm Wt s ν k ηl f * B'.YkNorm Wt s ν (k - 4) ηl g) *
    B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h with hNdef
  have hN : 0 ≤ N := mul_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    (Real.sqrt_nonneg _)
  unfold Background.YkInner
  calc |∑ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 * ∫ X, bracket X ^ η *
        ∫ V, B'.Dab Wt s p.1 p.2 (B'.nonlinColl (landau γ hγ hc ht) s f g) X V *
          B'.Dab Wt s p.1 p.2 h X V|
      ≤ ∑ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 *
          (Cs p * ∑ q ∈ leibnizPairs p.1 p.2, K (q, p) * N) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        rw [abs_mul, abs_of_nonneg (Implosion.Background.yCoeff_nonneg_ml hν k p.1 p.2)]
        refine mul_le_mul_of_nonneg_left ?_ (Implosion.Background.yCoeff_nonneg_ml hν k p.1 p.2)
        refine hCs p B' hB' s hs f g h hf hg hh (fun q => K (q, p) * N)
          (fun q => mul_nonneg (hK0 _) hN) fun q hq => ?_
        have hl := (abs_le_of_leibniz hq).1
        have hpk := PhaseCalc.mem_miPairs.1 hp
        refine (hK (q, p) (by
          show q.1.1.abs + q.1.2.abs + (q.2.1.abs + q.2.2.abs) ≤ k; omega) hp hk14 B' hB' s hs
          hν hν1 f g h hf hg hh hmac).trans
          (le_of_eq ?_)
        rw [hNdef]; ring_nf
    _ = _ := by
        rw [mul_assoc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_mul, hNdef]; ring

/-- **BCGJVY (8.4a)** with the argument list of `nonlinear_macro`. -/
theorem nonlinear_macro_proof (hadm : Admissible γ B.r) {etaLow : ℝ} (h1 : etaLow < etaBar B.r)
    (h2 : etaBar B.r - etaLow ≤ (1 + omega γ B.r) * B.r / 2) (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    {η η₁ η₂ : ℝ} (hw : EtaWindow B.r etaLow η η₁ η₂) (k : ℕ) (hk : kL ≤ k) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g h, IsPhaseRegular η₁ f →
      IsPhaseRegular η₂ g → IsPhaseRegular η h → B'.projMacro s g = g →
      |B'.YkInner Wt s ν k η (B'.nonlinColl (landau γ hγ hc ht) s f g) h| ≤
        C * B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η₁ f * B'.YkNorm Wt s ν k η₂ g *
          B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h := by
  have _ := hadm; have _ := h1; have _ := h2
  exact macro_core_a hγ hc ht B Wt hw.2.2.2 hν hν1 k hk

/-- **BCGJVY (8.4b)** (as printed: `f`, `g` at `η_`, `h` at `η ∈ [η_, η̄]`) with the argument
list of `nonlinear_macro'`. -/
theorem nonlinear_macro'_proof (hadm : Admissible γ B.r) {etaLow : ℝ}
    (h1 : etaLow < etaBar B.r) (h2 : etaBar B.r - etaLow ≤ (1 + omega γ B.r) * B.r / 2)
    (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) {η : ℝ} (hη : η ∈ Icc etaLow (etaBar B.r)) (k : ℕ)
    (hk : kL ≤ k) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g h, IsPhaseRegular etaLow f →
      IsPhaseRegular etaLow g → IsPhaseRegular η h → B'.projMacro s g = g →
      |B'.YkInner Wt s ν k η (B'.nonlinColl (landau γ hγ hc ht) s f g) h| ≤
        C * (B'.YkNorm Wt s ν (k - 4) etaLow f * B'.YkNorm Wt s ν k etaLow g +
          B'.YkNorm Wt s ν k etaLow f * B'.YkNorm Wt s ν (k - 4) etaLow g) *
          B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h := by
  have _ := h1
  exact macro_core_b hγ hc ht B Wt hadm h2 hη.2 hν hν1 k hk


end T81

/-! ### Theorem 8.1, (8.4a)–(8.4b), and the `Y`-norm estimates of the Landau instance

(Moved here from `Theorem81.lean`: they are downstream of the macro estimates above and of
Lemma 6.5, `Lemma65.lean`.) -/

section Theorem81

variable (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ) (B : Background)
  (Wt : SpatialWeight)

/-- **BCGJVY Theorem 8.1, (8.4a)**: if `g = P_M g` and `k ≥ k_L`,
`|⟨N(f, g), h⟩_{Y^k_η}| ≲_k ‖f‖_{Y^k_{Λ,η₁}} ‖g‖_{Y^k_{η₂}} ‖h‖_{Y^k_{Λ,η}}`. -/
theorem nonlinear_macro (hadm : Admissible γ B.r) {etaLow : ℝ} (h1 : etaLow < etaBar B.r)
    (h2 : etaBar B.r - etaLow ≤ (1 + omega γ B.r) * B.r / 2) (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    {η η₁ η₂ : ℝ} (hw : EtaWindow B.r etaLow η η₁ η₂) (k : ℕ) (hk : kL ≤ k) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g h, IsPhaseRegular η₁ f →
      IsPhaseRegular η₂ g → IsPhaseRegular η h → B'.projMacro s g = g →
      |B'.YkInner Wt s ν k η (B'.nonlinColl (landau γ hγ hc ht) s f g) h| ≤
        C * B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η₁ f * B'.YkNorm Wt s ν k η₂ g *
          B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h := by
  exact T81.nonlinear_macro_proof hγ hc ht B Wt hadm h1 h2 ν hν hν1 hw k hk

/-- **BCGJVY Theorem 8.1, (8.4b)** (as printed): if `g = P_M g`, `k ≥ k_L` and `η ∈ [η_, η̄]`,
`|⟨N(f, g), h⟩_{Y^k_η}| ≲_k (‖f‖_{Y^{k−4}_{η_}} ‖g‖_{Y^k_{η_}} + ‖f‖_{Y^k_{η_}} ‖g‖_{Y^{k−4}_{η_}})
‖h‖_{Y^k_{Λ,η}}` (the exponent condition `2η_ ≥ η + η̄ − r(1 + ω)` follows from (8.1)). -/
theorem nonlinear_macro' (hadm : Admissible γ B.r) {etaLow : ℝ} (h1 : etaLow < etaBar B.r)
    (h2 : etaBar B.r - etaLow ≤ (1 + omega γ B.r) * B.r / 2) (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    {η : ℝ} (hη : η ∈ Icc etaLow (etaBar B.r)) (k : ℕ) (hk : kL ≤ k) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g h, IsPhaseRegular etaLow f →
      IsPhaseRegular etaLow g → IsPhaseRegular η h → B'.projMacro s g = g →
      |B'.YkInner Wt s ν k η (B'.nonlinColl (landau γ hγ hc ht) s f g) h| ≤
        C * (B'.YkNorm Wt s ν (k - 4) etaLow f * B'.YkNorm Wt s ν k etaLow g +
          B'.YkNorm Wt s ν k etaLow f * B'.YkNorm Wt s ν (k - 4) etaLow g) *
          B'.YkLamNorm (landau γ hγ hc ht) Wt s ν k η h := by
  exact T81.nonlinear_macro'_proof hγ hc ht B Wt hadm h1 h2 ν hν hν1 hη k hk

/-- **The `Y`-norm estimates of the Landau instance** (BCGJVY Lemma 6.5 and Theorem 8.1), for a
decay exponent `η_` in the window (8.1). The macro bounds (8.4a)–(8.4b) (fields
`nonlinear_macro`, `nonlinear_macro'`, added 2026-11-16) are supplied by `nonlinear_macro`,
`nonlinear_macro'`. -/
def landauYEstimates (hadm : Admissible γ B.r) (etaLow : ℝ) (h1 : etaLow < etaBar B.r)
    (h2 : etaBar B.r - etaLow ≤ (1 + omega γ B.r) * B.r / 2) :
    B.CollisionYEstimates (landau γ hγ hc ht) Wt where
  Cγ := hc.const
  Cγ_pos := hc.const_pos
  hk_coercive := landau_hk_coercive hγ hc ht B Wt
  etaLow := etaLow
  etaLow_lt := h1
  etaLow_ge := h2
  nonlinear := landau_nonlinear hγ hc ht B Wt hadm h1 h2
  nonlinear_macro ν hν hν1 k η η₁ η₂ hk hη hη₁ hη₂ hsum :=
    nonlinear_macro hγ hc ht B Wt hadm h1 h2 ν hν hν1 ⟨hη, hη₁, hη₂, hsum⟩ k
      (by rw [kL_eq]; exact hk)
  nonlinear_macro' ν hν hν1 k η hk hη :=
    nonlinear_macro' hγ hc ht B Wt hadm h1 h2 ν hν hν1 hη k (by rw [kL_eq]; exact hk)

/-- Assume `etaLow < etaBar B.r`, `etaBar B.r - etaLow ≤ (1 + omega γ B.r) * B.r / 2`, and
`Admissible γ B.r`. Then `(landauYEstimates hγ hc ht B Wt hadm etaLow h1 h2).etaLow` equals
`etaLow`. -/
@[simp] theorem landauYEstimates_etaLow (hadm : Admissible γ B.r) (etaLow : ℝ)
    (h1 : etaLow < etaBar B.r) (h2 : etaBar B.r - etaLow ≤ (1 + omega γ B.r) * B.r / 2) :
    (landauYEstimates hγ hc ht B Wt hadm etaLow h1 h2).etaLow = etaLow := rfl

end Theorem81

end KineticTheory.Landau.Implosion
