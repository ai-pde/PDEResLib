import PDEResLib.KineticTheory.Implosion.CrossTerms.TopIBPGlue
import PDEResLib.KineticTheory.Implosion.CrossTerms.TopIBPKernel

/-!
# Top-order cross terms: one multi-index (BCGJVY Lemma 7.2, (7.10), (7.11))

Part of the proof of `CrossAux.top_cross_ibp` (`CrossTerms/Main.lean`). For a multi-index `α`,
`TopIBP.alpha_term`:
`∫ ⟨X⟩^η Σᵢ aᵢ φ₁^{|α|}∂^α cᵢ(mf) = ∬ ⟨X⟩^η (V·∇_X D_{α,0}F_M) D_{α,0}g + O(J)`,
where `aᵢ = φ₁^{|α|}∂^α cᵢ(W)`, `cᵢ(mf) = −μᵢ(g)` are the coefficients of the micro forcing and
`J = ∫ ⟨X⟩^η E_{|α|}(c(W))^{1/2} ‖D^{≤|α|}g‖_Λ`. Writing `D_{α,0}F_M = G + R`, `G = Σᵢ aᵢΦᵢ`:
`Σᵢ aᵢ φ₁^{|α|}∂^αμᵢ = ∫ (V·∇_X D_{α,0}g) G + O(J)` (`mom_comm`), `∫ (V·∇_X R) D_{α,0}g = O(J)`
(`ft_rem_le`), and `∫ ⟨X⟩^η ∫ V·∇_X(D_{α,0}g G) = −∫ (V·∇⟨X⟩^η) ∫ D_{α,0}g G = O(J)` (one
integration by parts in `X`, after differentiating under the velocity integral).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos contDiff_bracket_rpow measurable_ofReal_bracket one_le_bracket)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

namespace TopIBP

open PhaseCalc CrossAux

local notation "ê" i => (EuclideanSpace.single i (1 : ℝ) : Vel 3)

/-- If `h` is jointly smooth, then `(fun p : Vel 3 × Vel 3 ↦ freeTransport h p.1 p.2)` is
continuous. -/
theorem cont_ft {h : PhaseFn} (hh : Sm h) :
    Continuous (fun p : Vel 3 × Vel 3 ↦ freeTransport h p.1 p.2) := by
  have e : (fun p : Vel 3 × Vel 3 ↦ freeTransport h p.1 p.2) =
      fun p ↦ ∑ k : Fin 3, p.2 k * pdX k h p.1 p.2 :=
    funext fun p ↦ freeTransport_eq_sum h p.1 p.2
  rw [e]
  refine continuous_finsetSum _ fun k _ ↦ (contDiff_coordV k).continuous.mul ?_
  rw [pdX_eq hh k]
  exact (hh.deriv _).continuous

/-- If `h` is jointly smooth, then the map `fun V ↦ freeTransport h X V` is continuous. -/
theorem cont_ft_slice {h : PhaseFn} (hh : Sm h) (X : Vel 3) :
    Continuous (fun V ↦ freeTransport h X V) :=
  (cont_ft hh).comp (continuous_const.prodMk continuous_id)

/-- If `h` is jointly smooth, then `h X` is continuous. -/
theorem cont_slice {h : PhaseFn} (hh : Sm h) (X : Vel 3) : Continuous (h X) :=
  hh.continuous.comp (continuous_const.prodMk continuous_id)

/-- `kerW ≲ ⟨V̊⟩^{N+1} M₁^{1/2}` for `s ≥ 0`. -/
theorem kerW_le_wG (N : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X V,
    kerW B' s N X V ≤ K * wG B' s (N + 1) X V := by
  obtain ⟨KV, hKV, hV⟩ := norm_V_le' B
  obtain ⟨c, Kc, hc, hKc, hb⟩ := SpAux.Cs_bounds B
  refine ⟨1 + KV + Kc, by positivity, fun B' hB' s hs X V ↦ ?_⟩
  have hJ1 := one_le_bracket X
  have hj1 := one_le_bracket (B'.Vring s X V)
  have hM := Real.sqrt_nonneg (B'.M1 s X V)
  have hCs := (hb B' hB' s X).2 hs
  have hCp := B'.Cs_pos s X
  have hVb := hV B' hB' s hs X V
  have hinv : (bracket X)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ1
  have h1 : 1 + ‖V‖ + B'.Cs s X * bracket (B'.Vring s X V) ≤
      (1 + KV + Kc) * bracket (B'.Vring s X V) := by nlinarith
  unfold kerW wG
  rw [pow_succ]
  calc (bracket X)⁻¹ * (1 + ‖V‖ + B'.Cs s X * bracket (B'.Vring s X V)) *
        bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V)
      ≤ 1 * ((1 + KV + Kc) * bracket (B'.Vring s X V)) * bracket (B'.Vring s X V) ^ N *
          √(B'.M1 s X V) := by
        gcongr
    _ = _ := by ring

/-- If `f` belongs to the phase regularity class of spatial weight exponent `η`, then `∫⁻ X,
ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal (f X V ^ 2)` is finite. -/
theorem lint_YN {η : ℝ} {f : PhaseFn} (hf : IsPhaseRegular η f) :
    ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal (f X V ^ 2) < ⊤ :=
  YNormSq_lt_top_ml hf

include Wt in
/-- The micro forcing has coefficients `cᵢ(mf) = −μᵢ(g)` (`μ₀ = 0` for micro `g`). -/
theorem wc_mf_eq {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {η : ℝ}
    {g : PhaseFn} (hg : IsPhaseRegular η g) (hm : B'.projMicro s g = g) (i : Fin 5) :
    FMAux.wc (B'.microForcing s g) i = fun X ↦ (-1) * CrossAux.muMom B' s g i X := by
  rw [CrossAux.wc_microForcing B Wt hB' hs hg i]
  funext X
  have h0 := (CrossAux.muMom_micro Wt B' hs hg hm X).1
  simp only [Fin.sum_univ_five, CrossAux.mfM]
  fin_cases i <;> simp [h0]

/-- If `m ≤ m'`, then `FMAux.En Wt m u X` is bounded above by `FMAux.En Wt m' u X`. -/
theorem En_mono (u : Vel 3 → ℝ) (X : Vel 3) {m m' : ℕ} (h : m ≤ m') :
    FMAux.En Wt m u X ≤ FMAux.En Wt m' u X :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- If `m ≤ m'`, then `PW Wt m W X` is bounded above by `PW Wt m' W X`. -/
theorem PW_mono (W : MacroField) (X : Vel 3) {m m' : ℕ} (h : m ≤ m') :
    PW Wt m W X ≤ PW Wt m' W X :=
  Finset.sum_le_sum fun _ _ ↦ En_mono Wt _ X h

/-- If `f` is jointly smooth and `G` is jointly smooth, then `pdX j (fun Y W ↦ W j * (f Y W * G Y
W)) X V` equals `pdX j f X V * (V j * G X V) + f X V * (V j * pdX j G X V)`. -/
theorem pdX_mul3 {f G : PhaseFn} (hf : Sm f) (hG : Sm G) (j : Fin 3) (X V : Vel 3) :
    pdX j (fun Y W ↦ W j * (f Y W * G Y W)) X V =
      pdX j f X V * (V j * G X V) + f X V * (V j * pdX j G X V) := by
  have hfW : DifferentiableAt ℝ (fun Y ↦ f Y V) X :=
    ((FMAux.contDiff_sliceX hf V).differentiable (by simp)) X
  have hGW : DifferentiableAt ℝ (fun Y ↦ G Y V) X :=
    ((FMAux.contDiff_sliceX hG V).differentiable (by simp)) X
  have hfg : DifferentiableAt ℝ (fun Y ↦ f Y V * G Y V) X := hfW.mul hGW
  change fderiv ℝ (fun Y ↦ V j * (f Y V * G Y V)) X (ê j) = _
  rw [fderiv_const_mul hfg, fderiv_fun_mul hfW hGW]
  simp only [smul_apply, add_apply, smul_eq_mul, pdX]
  ring

/-- If `W` is smooth, then `pdX j (Gt Wt B' s W α) X V` expands as the sum `∑ i, (dX (ê j) (aC Wt
W α i) X * B'.basis i s X V + aC Wt W α i X * pdX j (B'.basis i s) X V)`. -/
theorem pdX_Gt (B' : Background) (s : ℝ) {W : MacroField} (hW : ContDiff ℝ ∞ W) (α : MI)
    (j : Fin 3) (X V : Vel 3) :
    pdX j (Gt Wt B' s W α) X V = ∑ i, (dX (ê j) (aC Wt W α i) X * B'.basis i s X V +
      aC Wt W α i X * pdX j (B'.basis i s) X V) := by
  have hΦW : ∀ i, DifferentiableAt ℝ (fun Y ↦ B'.basis i s Y V) X := fun i ↦
    ((FMAux.contDiff_sliceX (FMAux.sm_basis B' i s) V).differentiable (by simp)) X
  have haD : ∀ i, DifferentiableAt ℝ (aC Wt W α i) X := fun i ↦
    ((contDiff_aC Wt hW α i).differentiable (by simp)) X
  change fderiv ℝ (fun Y ↦ ∑ i, aC Wt W α i Y * B'.basis i s Y V) X (ê j) = _
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin 5)),
      DifferentiableAt ℝ (fun Y ↦ aC Wt W α i Y * B'.basis i s Y V) X :=
    fun i _ ↦ (haD i).mul (hΦW i)
  rw [fderiv_fun_sum hp, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_fun_mul (haD i) (hΦW i)]
  simp only [smul_apply, add_apply, smul_eq_mul, pdX,
    dX]
  ring

/-- `aC Wt W α i` is given pointwise by `fun Y ↦ Wt.φ Y ^ (lX α).length * dXL (lX α) (FMAux.wc W
i) Y`. -/
theorem aC_eq (W : MacroField) (α : MI) (i : Fin 5) :
    aC Wt W α i = fun Y ↦ Wt.φ Y ^ (lX α).length * dXL (lX α) (FMAux.wc W i) Y := by
  funext Y; simp only [aC, length_lX]

/-- If `a - b = c - d` and `|c| ≤ J`, then the absolute value of `b` is bounded above by `|a| + J
+ |d|`. -/
theorem abs_aux {a b c d J : ℝ} (h : a - b = c - d) (hc : |c| ≤ J) :
    |b| ≤ |a| + J + |d| := by
  have e : b = a - c + d := by linarith
  rw [e]
  calc |a - c + d| ≤ |a - c| + |d| := abs_add_le _ _
    _ ≤ |a| + |c| + |d| := by gcongr; exact abs_sub _ _
    _ ≤ |a| + J + |d| := by gcongr

/-- `P1` as a sum of the coefficients `aC` times the moments of `freeTransport f` against the basis
(step in the proof of `alpha_term`). -/
private theorem alpha_term_hP1eq (α : MI) {B' : Background} {s : ℝ} (W : MacroField) (g : PhaseFn)
    {f : PhaseFn} (hf_def : f = B'.Dab Wt s α 0 g) {G : Vel 3 → Vel 3 → ℝ}
    (hG_def : G = Gt Wt B' s W α) {P1 : Vel 3 → ℝ}
    (hP1_def : P1 = fun X ↦ ∫ V, freeTransport f X V * G X V)
    (hTfΦ : ∀ i X, Integrable fun V ↦ freeTransport f X V * B'.basis i s X V) :
    ∀ X, P1 X = ∑ i, aC Wt W α i X * ∫ V, freeTransport f X V * B'.basis i s X V := by
  subst hP1_def hG_def hf_def
  set f : PhaseFn := B'.Dab Wt s α 0 g with hf_def
  set G : Vel 3 → Vel 3 → ℝ := Gt Wt B' s W α with hG_def
  set P1 : Vel 3 → ℝ := fun X ↦ ∫ V, freeTransport f X V * G X V with hP1_def
  exact fun X ↦ by
    have e : P1 X = ∫ V, ∑ i, aC Wt W α i X * (freeTransport f X V * B'.basis i s X V) :=
      integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by
        simp only [G, Gt, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring)
    rw [e, integral_finsetSum _ fun i _ ↦ (hTfΦ i X).const_mul (aC Wt W α i X)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

/-- `S1` and `P1` differ by at most a constant times `√(PWm X) * √(Pg X)` (step in the proof of
`alpha_term`). -/
private theorem alpha_term_he1 {B : Background} {Q : CollisionOperator} {α : MI} {η : ℝ} {m : ℕ}
    (hm_def : m = α.abs) {Cmc : ℝ}
    (hmc : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (η : ℝ) (g : PhaseFn),
    IsPhaseRegular η g → ∀ (i : Fin 5) (X : Vel 3), Integrable (fun V ↦ freeTransport (B'.Dab Wt s α
    0 g) X V * B'.basis i s X V) volume ∧ |Wt.φ X ^ α.abs * dXL (lX α) (muMom B' s g i) X - ∫ V :
    Vel 3, freeTransport (B'.Dab Wt s α 0 g) X V * B'.basis i s X V| ≤ Cmc * √(B'.DleLamSq Q Wt s
    α.abs g X)) {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {W : MacroField}
    {g : PhaseFn} (hg : IsPhaseRegular η g) {f : PhaseFn} (hf_def : f = B'.Dab Wt s α 0 g)
    {G : Vel 3 → Vel 3 → ℝ} (hG_def : G = Gt Wt B' s W α) {PWm : Vel 3 → ℝ}
    (hPWm_def : PWm = PW Wt m W) {Pg : Vel 3 → ℝ} (hPg_def : Pg = B'.DleLamSq Q Wt s m g)
    (ha_le : ∀ i X, |aC Wt W α i X| ≤ √(PWm X)) {S1 : Vel 3 → ℝ}
    (hS1_def : S1 = fun X ↦ ∑ i, aC Wt W α i X * (Wt.φ X ^ m * dXL (lX α) (CrossAux.muMom B' s g i)
    X)) {P1 : Vel 3 → ℝ} (hP1_def : P1 = fun X ↦ ∫ V, freeTransport f X V * G X V)
    (hP1eq : ∀ X, P1 X = ∑ i, aC Wt W α i X * ∫ V, freeTransport f X V * B'.basis i s X V) :
    ∀ X, |S1 X - P1 X| ≤ 5 * Cmc * (√(PWm X) * √(Pg X)) := by
  subst hP1_def hS1_def hPg_def hPWm_def hG_def hf_def hm_def
  set m : ℕ := α.abs with hm_def
  set f : PhaseFn := B'.Dab Wt s α 0 g with hf_def
  set G : Vel 3 → Vel 3 → ℝ := Gt Wt B' s W α with hG_def
  set PWm : Vel 3 → ℝ := PW Wt m W with hPWm_def
  set Pg : Vel 3 → ℝ := B'.DleLamSq Q Wt s m g with hPg_def
  set S1 : Vel 3 → ℝ := fun X ↦ ∑ i, aC Wt W α i X * (Wt.φ X ^ m * dXL (lX α) (CrossAux.muMom B' s g
      i) X) with hS1_def
  set P1 : Vel 3 → ℝ := fun X ↦ ∫ V, freeTransport f X V * G X V with hP1_def
  exact fun X ↦ by
    rw [hP1eq X]
    simp only [S1]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |aC Wt W α i X * (Wt.φ X ^ m * dXL (lX α) (CrossAux.muMom B' s g i) X) -
          aC Wt W α i X * ∫ V, freeTransport f X V * B'.basis i s X V|
        ≤ ∑ _i : Fin 5, √(PWm X) * (Cmc * √(Pg X)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← mul_sub, abs_mul]
          exact mul_le_mul (ha_le i X) (hmc B' hB' s hs η g hg i X).2 (abs_nonneg _)
            (Real.sqrt_nonneg _)
      _ = _ := by simp; ring

/-- The remainder `R2` is at most a constant times `√(PWm X) * √(Pg X)` (step in the proof of
`alpha_term`). -/
private theorem alpha_term_he2 {B : Background} {Q : CollisionOperator} {α : MI} {m : ℕ}
    (hm_def : m = α.abs) {N : ℕ} (hN_def : N = 2 * (α.abs + 1 + 2)) {Cr : ℝ} (hCr0 : 0 ≤ Cr)
    {Ccs : ℝ} (hCcs0 : 0 ≤ Ccs)
    (hcs : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (X : Vel 3) (F K : Vel 3 → ℝ),
    Continuous F → Continuous K → ∀ (A : ℝ), 0 ≤ A → (∀ (V : Vel 3), |K V| ≤ A * kerW B' s N X V) →
    ∫⁻ V : Vel 3, ENNReal.ofReal (B'.Lam Q s X V * F V ^ 2) < ⊤ → |∫ V : Vel 3, F V * K V| ≤ Ccs * A
    * √(∫⁻ V : Vel 3, ENNReal.ofReal (B'.Lam Q s X V * F V ^ 2)).toReal) {B' : Background}
    (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {W : MacroField} (g : PhaseFn) {f : PhaseFn}
    (hf_def : f = B'.Dab Wt s α 0 g) (hfS : Sm f) {G : Vel 3 → Vel 3 → ℝ}
    (hG_def : G = Gt Wt B' s W α) (hRS : Sm (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V - G X V))
    {PWm : Vel 3 → ℝ} (hPWm_def : PWm = PW Wt m W) {Pg : Vel 3 → ℝ}
    (hPg_def : Pg = B'.DleLamSq Q Wt s m g)
    (hlam : ∀ X, (∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * f X V ^ 2)).toReal ≤ Pg X)
    (hlamf : ∀ X, ∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * f X V ^ 2) < ⊤)
    (hTRb : ∀ X V, |freeTransport (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V - G X V) X V| ≤ Cr *
    √(PWm X) * kerW B' s N X V) {R2 : Vel 3 → ℝ}
    (hR2_def : R2 = fun X ↦ ∫ V, f X V * freeTransport (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V -
    G X V) X V) : ∀ X, |R2 X| ≤ Ccs * Cr * (√(PWm X) * √(Pg X)) := by
  subst hR2_def hPg_def hPWm_def hG_def hf_def hN_def hm_def
  set m : ℕ := α.abs with hm_def
  set N : ℕ := 2 * (α.abs + 1 + 2) with hN_def
  set f : PhaseFn := B'.Dab Wt s α 0 g with hf_def
  set G : Vel 3 → Vel 3 → ℝ := Gt Wt B' s W α with hG_def
  set PWm : Vel 3 → ℝ := PW Wt m W with hPWm_def
  set Pg : Vel 3 → ℝ := B'.DleLamSq Q Wt s m g with hPg_def
  set R2 : Vel 3 → ℝ := fun X ↦ ∫ V,
    f X V * freeTransport (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V
      - G X V) X V with hR2_def
  exact fun X ↦ by
    have h := hcs B' hB' s hs X (f X) (fun V ↦ freeTransport
      (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V - G X V) X V)
      (cont_slice hfS X) (cont_ft_slice hRS X) (Cr * √(PWm X)) (by positivity)
      (fun V ↦ (hTRb X V).trans (le_of_eq (by ring))) (hlamf X)
    refine h.trans ?_
    have := Real.sqrt_le_sqrt (hlam X)
    calc Ccs * (Cr * √(PWm X)) *
          √(∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * f X V ^ 2)).toReal
        ≤ Ccs * (Cr * √(PWm X)) * √(Pg X) := by gcongr
      _ = _ := by ring

/-- Integrability in `V` of `f` times the free transport of `D_α (FM W) - G` (step in the proof of
`alpha_term`). -/
private theorem alpha_term_hR2int {B : Background} {α : MI} {η : ℝ} {m : ℕ} (hm_def : m = α.abs)
    {N : ℕ} (hN_def : N = 2 * (α.abs + 1 + 2)) {Cr : ℝ} (hCr0 : 0 ≤ Cr) {Kk : ℝ} (hKk0 : 0 ≤ Kk)
    (hKk : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (X V : Vel 3), kerW B' s N X V ≤
    Kk * wG B' s (N + 1) X V) {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s)
    {W : MacroField} (g : PhaseFn) {f : PhaseFn} (hf_def : f = B'.Dab Wt s α 0 g)
    (hf : IsPhaseRegular η (B'.Dab Wt s α 0 g)) (hfS : Sm f) {G : Vel 3 → Vel 3 → ℝ}
    (hG_def : G = Gt Wt B' s W α) (hRS : Sm (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V - G X V))
    {PWm : Vel 3 → ℝ} (hPWm_def : PWm = PW Wt m W)
    (hTRb : ∀ X V, |freeTransport (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V - G X V) X V| ≤ Cr *
    √(PWm X) * kerW B' s N X V) :
    ∀ X, Integrable fun V ↦ f X V * freeTransport (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V - G X
    V) X V := by
  subst hPWm_def hG_def hf_def hN_def hm_def
  set m : ℕ := α.abs with hm_def
  set N : ℕ := 2 * (α.abs + 1 + 2) with hN_def
  set f : PhaseFn := B'.Dab Wt s α 0 g with hf_def
  set G : Vel 3 → Vel 3 → ℝ := Gt Wt B' s W α with hG_def
  set PWm : Vel 3 → ℝ := PW Wt m W with hPWm_def
  exact fun X ↦
    (integrable_mul_and_abs_integral_mul_le B' s (N + 1) X (cont_slice hfS X) (cont_ft_slice hRS X)
      (A := Cr * √(PWm X) * Kk) (by positivity) (fun V ↦ (hTRb X V).trans (by
        have := hKk B' hB' s hs X V
        have : 0 ≤ Cr * √(PWm X) := by positivity
        calc Cr * √(PWm X) * kerW B' s N X V ≤ Cr * √(PWm X) * (Kk * wG B' s (N + 1) X V) :=
              by gcongr
          _ = _ := by ring)) (l2_lt_top hf X)).1

/-- The fields `H j` satisfy the regularity condition `FMAux.LDX` (step in the proof of
`alpha_term`). -/
private theorem alpha_term_hHL {B : Background} {α : MI} {η : ℝ} {B' : Background}
    (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {W : MacroField} (g : PhaseFn) {f : PhaseFn}
    (hf_def : f = B'.Dab Wt s α 0 g) (hf : IsPhaseRegular η (B'.Dab Wt s α 0 g))
    {G : Vel 3 → Vel 3 → ℝ} (hG_def : G = Gt Wt B' s W α) (hac : ∀ i, ContDiff ℝ ∞ (aC Wt W α i))
    {H : Fin 3 → PhaseFn} (hH_def : H = fun j X V ↦ V j * (f X V * G X V)) :
        ∀ j, FMAux.LDX (H j) := by
  subst hH_def hG_def hf_def
  set f : PhaseFn := B'.Dab Wt s α 0 g with hf_def
  set G : Vel 3 → Vel 3 → ℝ := Gt Wt B' s W α with hG_def
  set H : Fin 3 → PhaseFn := fun j X V ↦ V j * (f X V * G X V) with hH_def
  exact fun j ↦ by
    have h := LDX.sum5 (F := fun i X V ↦ aC Wt W α i X * (f X V * mulV j (B'.basis i s) X V))
      (fun i ↦ LDX.mulX' (hac i) (FMAux.LDX_mul' hf (CrossAux.sm_VPhi B Wt hB' hs i j) 5
        (CrossAux.hGb_VPhi B Wt hB' hs i j)))
    have e : H j = fun X V ↦ ∑ i, aC Wt W α i X * (f X V * mulV j (B'.basis i s) X V) := by
      funext X V
      simp only [H, G, Gt, mulV, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e]; exact h

/-- Pointwise bound of `V j * G X V` by the weight `wG` with one more power (step in the proof of
`alpha_term`). -/
private theorem alpha_term_hVG {B : Background} {α : MI} {m : ℕ} (hm_def : m = α.abs) {N : ℕ}
    (hN_def : N = 2 * (α.abs + 1 + 2)) {Kb : ℝ}
    (hKb : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (i : Fin 5) (t : MI), t.abs ≤
    α.abs + 1 → ∀ (X V : Vel 3), |B'.Dab Wt s t 0 (B'.basis i s) X V| ≤ Kb * wG B' s (2 * (α.abs + 1
    + 2)) X V) {KV : ℝ} (hKV0 : 0 ≤ KV)
    (hKV : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (X V : Vel 3), ‖V‖ ≤ KV *
    bracket (B'.Vring s X V)) {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s)
    {W : MacroField} {G : Vel 3 → Vel 3 → ℝ} (hG_def : G = Gt Wt B' s W α) {PWm : Vel 3 → ℝ}
    (hPWm_def : PWm = PW Wt m W) (ha_le : ∀ i X, |aC Wt W α i X| ≤ √(PWm X)) :
    ∀ X V (j : Fin 3), |V j * G X V| ≤ (5 * KV * Kb * √(PWm X)) * wG B' s (N + 1) X V := by
  subst hPWm_def hG_def hN_def hm_def
  set m : ℕ := α.abs with hm_def
  set N : ℕ := 2 * (α.abs + 1 + 2) with hN_def
  set G : Vel 3 → Vel 3 → ℝ := Gt Wt B' s W α with hG_def
  set PWm : Vel 3 → ℝ := PW Wt m W with hPWm_def
  exact fun X V j ↦ by
    have hVj : |V j| ≤ KV * bracket (B'.Vring s X V) :=
      (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le V j : |V j| ≤ ‖V‖).trans
        (hKV B' hB' s hs X V)
    have hG : |G X V| ≤ 5 * (√(PWm X) * (Kb * wG B' s N X V)) := by
      simp only [G, Gt]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |aC Wt W α i X * B'.basis i s X V|
          ≤ ∑ _i : Fin 5, √(PWm X) * (Kb * wG B' s N X V) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            have hb := hKb B' hB' s hs i 0 (by simp [FMAux.miabs_zero]) X V
            rw [FMAux.Dab_zero] at hb
            exact mul_le_mul (ha_le i X) hb (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = _ := by simp
    have hw : wG B' s (N + 1) X V = bracket (B'.Vring s X V) * wG B' s N X V := by
      simp only [wG]; ring
    rw [abs_mul, hw]
    have := bracket_pos (B'.Vring s X V)
    calc |V j| * |G X V| ≤ (KV * bracket (B'.Vring s X V)) * (5 * (√(PWm X) * (Kb *
          wG B' s N X V))) := mul_le_mul hVj hG (abs_nonneg _) (by positivity)
      _ = _ := by ring

include Wt in
/-- Bound of the velocity integrals `Iv j` by `√(PWm X)` and the `L²` norm of `f X` (step in the
proof of `alpha_term`). -/
private theorem alpha_term_hIvb (α : MI) {η : ℝ} {m : ℕ} (hm_def : m = α.abs) {N : ℕ}
    (hN_def : N = 2 * (α.abs + 1 + 2)) {Kb : ℝ} (hKb0 : 0 ≤ Kb) {KV : ℝ} (hKV0 : 0 ≤ KV)
    {B' : Background} {s : ℝ} (W : MacroField) (g : PhaseFn) {f : PhaseFn}
    (hf_def : f = B'.Dab Wt s α 0 g) (hf : IsPhaseRegular η (B'.Dab Wt s α 0 g)) (hfS : Sm f)
    {G : Vel 3 → Vel 3 → ℝ} (hG_def : G = Gt Wt B' s W α) (hGS : Sm G) {PWm : Vel 3 → ℝ}
    (hPWm_def : PWm = PW Wt m W) {H : Fin 3 → PhaseFn}
    (hH_def : H = fun j X V ↦ V j * (f X V * G X V)) {Iv : Fin 3 → Vel 3 → ℝ}
    (hIv_def : Iv = fun j ↦ FMAux.Iv (H j))
    (hVG : ∀ X V (j : Fin 3), |V j * G X V| ≤ (5 * KV * Kb * √(PWm X)) * wG B' s (N + 1) X V) :
    ∀ j X, |Iv j X| ≤ (5 * KV * Kb * √(PWm X)) * √(Iμ (N + 1)) * √(∫⁻ V, ENNReal.ofReal (f X V ^
    2)).toReal := by
  subst hIv_def hH_def hPWm_def hG_def hf_def hN_def hm_def
  set m : ℕ := α.abs with hm_def
  set N : ℕ := 2 * (α.abs + 1 + 2) with hN_def
  set f : PhaseFn := B'.Dab Wt s α 0 g with hf_def
  set G : Vel 3 → Vel 3 → ℝ := Gt Wt B' s W α with hG_def
  set PWm : Vel 3 → ℝ := PW Wt m W with hPWm_def
  set H : Fin 3 → PhaseFn := fun j X V ↦ V j * (f X V * G X V) with hH_def
  set Iv : Fin 3 → Vel 3 → ℝ := fun j ↦ FMAux.Iv (H j) with hIv_def
  exact fun j X ↦ by
    have hKc : Continuous fun V : Vel 3 ↦ V j * G X V :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.mul (cont_slice hGS X)
    have h := (integrable_mul_and_abs_integral_mul_le B' s (N + 1) X (K := fun V ↦ V j * G X V)
      (cont_slice hfS X) hKc
      (by positivity) (fun V ↦ hVG X V j) (l2_lt_top hf X)).2
    refine le_of_eq_of_le ?_ h
    simp only [Iv, FMAux.Iv, H]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    ring

/-- Pointwise bound of `V j` times the `X`-derivative of `G` (step in the proof of `alpha_term`). -/
private theorem alpha_term_hpdG {B : Background} {α : MI} {m : ℕ} (hm_def : m = α.abs) {N : ℕ}
    (hN_def : N = 2 * (α.abs + 1 + 2)) {Kb : ℝ}
    (hKb : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (i : Fin 5) (t : MI), t.abs ≤
    α.abs + 1 → ∀ (X V : Vel 3), |B'.Dab Wt s t 0 (B'.basis i s) X V| ≤ Kb * wG B' s (2 * (α.abs + 1
    + 2)) X V) {KV : ℝ} (hKV0 : 0 ≤ KV)
    (hKV : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (X V : Vel 3), ‖V‖ ≤ KV *
    bracket (B'.Vring s X V)) {cφ Cφ C1 : ℝ} (hcφ : 0 < cφ) (hC1 : 0 ≤ C1)
    (hφb : ∀ (X : Vel 3), cφ * bracket X ≤ Wt.φ X ∧ Wt.φ X ≤ Cφ * bracket X ∧ ‖fderiv ℝ Wt.φ X‖ ≤
    C1) {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {W : MacroField}
    (hWc : ContDiff ℝ ∞ W) {G : Vel 3 → Vel 3 → ℝ}
    (hG_def : G = Gt Wt B' s W α) (hΦ : ∀ i, Sm (B'.basis i s)) {PWm : Vel 3 → ℝ}
    (hPWm_def : PWm = PW Wt m W) (hφpos : ∀ X, 0 < Wt.φ X)
    (ha_le : ∀ i X, |aC Wt W α i X| ≤ √(PWm X)) (hφinv : ∀ X, (Wt.φ X)⁻¹ ≤ cφ⁻¹) {PW1 : Vel 3 → ℝ}
    (hPW1_def : PW1 = PW Wt (m + 1) W) (hPW01 : ∀ X, √(PWm X) ≤ √(PW1 X)) :
    ∀ j X V, |V j * pdX j G X V| ≤ (5 * KV * Kb * (cφ⁻¹ * ((m + 1) * C1 + 2))) * √(PW1 X) * wG B' s
    (N + 1) X V := by
  subst hPW1_def hPWm_def hG_def hN_def hm_def
  set m : ℕ := α.abs with hm_def
  set N : ℕ := 2 * (α.abs + 1 + 2) with hN_def
  set G : Vel 3 → Vel 3 → ℝ := Gt Wt B' s W α with hG_def
  set PWm : Vel 3 → ℝ := PW Wt m W with hPWm_def
  set PW1 : Vel 3 → ℝ := PW Wt (m + 1) W with hPW1_def
  intro j X V
  have hVj : |V j| ≤ KV * bracket (B'.Vring s X V) :=
    (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le V j : |V j| ≤ ‖V‖).trans
      (hKV B' hB' s hs X V)
  have hw : wG B' s (N + 1) X V = bracket (B'.Vring s X V) * wG B' s N X V := by
    simp only [wG]; ring
  have hw0 := wG_nonneg B' s N X V
  have hci : 0 ≤ cφ⁻¹ := inv_nonneg.2 hcφ.le
  have hterm : ∀ i : Fin 5, |dX (ê j) (aC Wt W α i) X * B'.basis i s X V +
      aC Wt W α i X * pdX j (B'.basis i s) X V| ≤
      cφ⁻¹ * ((m + 1) * C1 + 2) * √(PW1 X) * (Kb * wG B' s N X V) := by
    intro i
    have hEi : √(FMAux.En Wt (m + 1) (FMAux.wc W i) X) ≤ √(PW1 X) := Real.sqrt_le_sqrt
      (Finset.single_le_sum (f := fun i ↦ FMAux.En Wt (m + 1) (FMAux.wc W i) X)
        (fun i _ ↦ FMAux.En_nonneg _ _ _ _) (Finset.mem_univ i))
    have hda : |dX (ê j) (aC Wt W α i) X| ≤ cφ⁻¹ * (((m + 1 : ℕ) : ℝ) * C1 + 1) *
        √(PW1 X) := by
      rw [aC_eq]
      refine (abs_dX_coef_le Wt hC1 (fun X ↦ (hφb X).2.2) (FMAux.contDiff_wc hWc i)
        (lX α) (m := m + 1) (by rw [length_lX]; omega) j X).trans ?_
      have := hφinv X
      have := Real.sqrt_nonneg (FMAux.En Wt (m + 1) (FMAux.wc W i) X)
      calc (Wt.φ X)⁻¹ * ((((m + 1 : ℕ) : ℝ) * C1 + 1) *
            √(FMAux.En Wt (m + 1) (FMAux.wc W i) X))
          ≤ cφ⁻¹ * ((((m + 1 : ℕ) : ℝ) * C1 + 1) * √(PW1 X)) := by gcongr
        _ = _ := by ring
    have hpΦ : pdX j (B'.basis i s) X V =
        (Wt.φ X)⁻¹ * B'.Dab Wt s (0 + Pi.single j 1) 0 (B'.basis i s) X V := by
      have h := CrossAux.Dab_pdX Wt B' s (hΦ i) 0 j X V
      rwa [FMAux.Dab_zero] at h
    have hb0 := hKb B' hB' s hs i 0 (by simp [FMAux.miabs_zero]) X V
    rw [FMAux.Dab_zero] at hb0
    have hb1 := hKb B' hB' s hs i (0 + Pi.single j 1)
      (by rw [abs_add_single, FMAux.miabs_zero]; omega) X V
    have hpΦb : |pdX j (B'.basis i s) X V| ≤ cφ⁻¹ * (Kb * wG B' s N X V) := by
      rw [hpΦ, abs_mul, abs_of_pos (inv_pos.2 (hφpos X))]
      exact mul_le_mul (hφinv X) hb1 (abs_nonneg _) hci
    have ha := (ha_le i X).trans (hPW01 X)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    push_cast at hda
    calc |dX (ê j) (aC Wt W α i) X| * |B'.basis i s X V| +
          |aC Wt W α i X| * |pdX j (B'.basis i s) X V|
        ≤ (cφ⁻¹ * ((m + 1) * C1 + 1) * √(PW1 X)) * (Kb * wG B' s N X V) +
          √(PW1 X) * (cφ⁻¹ * (Kb * wG B' s N X V)) := by
          gcongr
        _ = _ := by ring
  rw [pdX_Gt Wt B' s hWc α j X V, abs_mul, hw]
  have hs5 : |∑ i, (dX (ê j) (aC Wt W α i) X * B'.basis i s X V +
      aC Wt W α i X * pdX j (B'.basis i s) X V)| ≤
      5 * (cφ⁻¹ * ((m + 1) * C1 + 2) * √(PW1 X) * (Kb * wG B' s N X V)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin 5, cφ⁻¹ * ((m + 1) * C1 + 2) * √(PW1 X) * (Kb * wG B' s N X V) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = _ := by simp
  have := bracket_pos (B'.Vring s X V)
  calc |V j| * |∑ i, (dX (ê j) (aC Wt W α i) X * B'.basis i s X V +
        aC Wt W α i X * pdX j (B'.basis i s) X V)|
      ≤ (KV * bracket (B'.Vring s X V)) *
        (5 * (cφ⁻¹ * ((m + 1) * C1 + 2) * √(PW1 X) * (Kb * wG B' s N X V))) :=
        mul_le_mul hVj hs5 (abs_nonneg _) (by positivity)
    _ = _ := by ring

include Wt in
/-- Bound of the `X`-derivative of `Iv j` by `√(PW1 X)` and `√(Qe j X)` (step in the proof of
`alpha_term`). -/
private theorem alpha_term_hdIvb (α : MI) {η : ℝ} {m : ℕ} (hm_def : m = α.abs) {N : ℕ}
    (hN_def : N = 2 * (α.abs + 1 + 2)) {Kb : ℝ} (hKb0 : 0 ≤ Kb) {KV : ℝ} (hKV0 : 0 ≤ KV) {cφ C1 : ℝ}
    (hcφ : 0 < cφ) (hC1 : 0 ≤ C1) {B' : Background} {s : ℝ} (W : MacroField) (g : PhaseFn)
    {f : PhaseFn} (hf_def : f = B'.Dab Wt s α 0 g) (hf : IsPhaseRegular η (B'.Dab Wt s α 0 g))
    (hfS : Sm f) {G : Vel 3 → Vel 3 → ℝ} (hG_def : G = Gt Wt B' s W α) (hGS : Sm G)
    {PWm : Vel 3 → ℝ} (hPWm_def : PWm = PW Wt m W) {H : Fin 3 → PhaseFn}
    (hH_def : H = fun j X V ↦ V j * (f X V * G X V)) {Iv : Fin 3 → Vel 3 → ℝ}
    (hIv_def : Iv = fun j ↦ FMAux.Iv (H j)) (hdIv : ∀ j X, dX (ê j) (Iv j) X = ∫ V, pdX j (H j) X V)
    (hVG : ∀ X V (j : Fin 3), |V j * G X V| ≤ (5 * KV * Kb * √(PWm X)) * wG B' s (N + 1) X V)
    {PW1 : Vel 3 → ℝ} (hPW1_def : PW1 = PW Wt (m + 1) W) (hPW01 : ∀ X, √(PWm X) ≤ √(PW1 X))
    (hpdG : ∀ j X V, |V j * pdX j G X V| ≤ (5 * KV * Kb * (cφ⁻¹ * ((m + 1) * C1 + 2))) * √(PW1 X) *
    wG B' s (N + 1) X V) {Qe : Fin 3 → Vel 3 → ℝ≥0∞}
    (hQe_def : Qe = fun j X ↦ (∫⁻ V, ENNReal.ofReal (pdX j f X V ^ 2)) + ∫⁻ V, ENNReal.ofReal (f X V
    ^ 2)) (hpfS : ∀ j, Sm (pdX j f)) (hpfR : ∀ j, IsPhaseRegular η (pdX j f))
    (hQefin : ∀ j X, Qe j X < ⊤) {K3 : ℝ}
    (hK3_def : K3 = (5 * KV * Kb + 5 * KV * Kb * (cφ⁻¹ * ((m + 1) * C1 + 2))) * √(Iμ (N + 1))) :
    ∀ j X, |dX (ê j) (Iv j) X| ≤ K3 * (√(PW1 X) * √((Qe j X).toReal)) := by
  subst hK3_def hQe_def hPW1_def hIv_def hH_def hPWm_def hG_def hf_def hN_def hm_def
  set m : ℕ := α.abs with hm_def
  set N : ℕ := 2 * (α.abs + 1 + 2) with hN_def
  set f : PhaseFn := B'.Dab Wt s α 0 g with hf_def
  set G : Vel 3 → Vel 3 → ℝ := Gt Wt B' s W α with hG_def
  set PWm : Vel 3 → ℝ := PW Wt m W with hPWm_def
  set H : Fin 3 → PhaseFn := fun j X V ↦ V j * (f X V * G X V) with hH_def
  set Iv : Fin 3 → Vel 3 → ℝ := fun j ↦ FMAux.Iv (H j) with hIv_def
  set PW1 : Vel 3 → ℝ := PW Wt (m + 1) W with hPW1_def
  set Qe : Fin 3 → Vel 3 → ℝ≥0∞ := fun j X ↦ (∫⁻ V, ENNReal.ofReal (pdX j f X V ^ 2)) + ∫⁻ V,
      ENNReal.ofReal (f X V ^ 2) with hQe_def
  set K3 : ℝ := (5 * KV * Kb + 5 * KV * Kb * (cφ⁻¹ * ((m + 1) * C1 + 2))) *
    √(Iμ (N + 1)) with hK3_def
  intro j X
  have hq1 : √(∫⁻ V, ENNReal.ofReal (pdX j f X V ^ 2)).toReal ≤ √((Qe j X).toReal) :=
    Real.sqrt_le_sqrt (ENNReal.toReal_mono (hQefin j X).ne le_self_add)
  have hq2 : √(∫⁻ V, ENNReal.ofReal (f X V ^ 2)).toReal ≤ √((Qe j X).toReal) :=
    Real.sqrt_le_sqrt (ENNReal.toReal_mono (hQefin j X).ne le_add_self)
  have hKc1 : Continuous fun V : Vel 3 ↦ V j * G X V :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.mul (cont_slice hGS X)
  have hKc2 : Continuous fun V : Vel 3 ↦ V j * pdX j G X V :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.mul
      (cont_slice (by rw [pdX_eq hGS j]; exact hGS.deriv _) X)
  have g1 := integrable_mul_and_abs_integral_mul_le B' s (N + 1) X (K := fun V ↦ V j * G X V)
    (cont_slice (hpfS j) X)
    hKc1 (by positivity) (fun V ↦ hVG X V j) (l2_lt_top (hpfR j) X)
  have g2 := integrable_mul_and_abs_integral_mul_le B' s (N + 1) X
    (K := fun V ↦ V j * pdX j G X V) (cont_slice hfS X)
    hKc2 (by positivity) (fun V ↦ hpdG j X V) (l2_lt_top hf X)
  rw [hdIv]
  have e : ∫ V, pdX j (H j) X V = (∫ V, pdX j f X V * (V j * G X V)) +
      ∫ V, f X V * (V j * pdX j G X V) := by
    rw [← integral_add g1.1 g2.1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ pdX_mul3 hfS hGS j X V)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hI := Real.sqrt_nonneg (Iμ (N + 1))
  have hP1' := hPW01 X
  calc |∫ V, pdX j f X V * (V j * G X V)| + |∫ V, f X V * (V j * pdX j G X V)|
      ≤ 5 * KV * Kb * √(PW1 X) * √(Iμ (N + 1)) * √((Qe j X).toReal) +
        (5 * KV * Kb * (cφ⁻¹ * ((m + 1) * C1 + 2))) * √(PW1 X) * √(Iμ (N + 1)) *
          √((Qe j X).toReal) := by
        refine add_le_add (g1.2.trans ?_) (g2.2.trans ?_)
        · gcongr
        · gcongr
    _ = _ := by simp only [K3]; ring

include Wt in
/-- Integrability of the weight times the derivative of `Iv j` (step in the proof of `alpha_term`).
-/
private theorem alpha_term_ie3 (α : MI) {η : ℝ} {m : ℕ} (hm_def : m = α.abs) {N : ℕ}
    (hN_def : N = 2 * (α.abs + 1 + 2)) (Kb KV cφ C1 : ℝ) (B' : Background) (s : ℝ) {W : MacroField}
    (hW : IsMacroRegular η W) (g : PhaseFn) {f : PhaseFn} (hf_def : f = B'.Dab Wt s α 0 g)
    {G : Vel 3 → Vel 3 → ℝ} (hG_def : G = Gt Wt B' s W α) (hJpos : ∀ X : Vel 3, 0 < bracket X ^ η)
    {H : Fin 3 → PhaseFn} (hH_def : H = fun j X V ↦ V j * (f X V * G X V)) {Iv : Fin 3 → Vel 3 → ℝ}
    (hIv_def : Iv = fun j ↦ FMAux.Iv (H j)) (hIvc : ∀ j, ContDiff ℝ ∞ (Iv j)) {PW1 : Vel 3 → ℝ}
    (hPW1_def : PW1 = PW Wt (m + 1) W) {Qe : Fin 3 → Vel 3 → ℝ≥0∞}
    (hQe_def : Qe = fun j X ↦ (∫⁻ V, ENNReal.ofReal (pdX j f X V ^ 2)) + ∫⁻ V, ENNReal.ofReal (f X V
    ^ 2)) {K3 : ℝ}
    (hK3_def : K3 = (5 * KV * Kb + 5 * KV * Kb * (cφ⁻¹ * ((m + 1) * C1 + 2))) * √(Iμ (N + 1)))
    (hK3 : 0 ≤ K3) (hdIvb : ∀ j X, |dX (ê j) (Iv j) X| ≤ K3 * (√(PW1 X) * √((Qe j X).toReal)))
    (hJc : ContDiff ℝ ∞ (fun X : Vel 3 ↦ bracket X ^ η))
    (hQeint : ∀ j, ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * Qe j X < ⊤) (hPW1m : Measurable PW1) :
    ∀ j, Integrable (fun X ↦ bracket X ^ η * dX (ê j) (Iv j) X) := by
  subst hK3_def hQe_def hPW1_def hIv_def hH_def hG_def hf_def hN_def hm_def
  set m : ℕ := α.abs with hm_def
  set N : ℕ := 2 * (α.abs + 1 + 2) with hN_def
  set f : PhaseFn := B'.Dab Wt s α 0 g with hf_def
  set G : Vel 3 → Vel 3 → ℝ := Gt Wt B' s W α with hG_def
  set H : Fin 3 → PhaseFn := fun j X V ↦ V j * (f X V * G X V) with hH_def
  set Iv : Fin 3 → Vel 3 → ℝ := fun j ↦ FMAux.Iv (H j) with hIv_def
  set PW1 : Vel 3 → ℝ := PW Wt (m + 1) W with hPW1_def
  set Qe : Fin 3 → Vel 3 → ℝ≥0∞ := fun j X ↦ (∫⁻ V, ENNReal.ofReal (pdX j f X V ^ 2)) + ∫⁻ V,
      ENNReal.ofReal (f X V ^ 2) with hQe_def
  set K3 : ℝ := (5 * KV * Kb + 5 * KV * Kb * (cφ⁻¹ * ((m + 1) * C1 + 2))) *
    √(Iμ (N + 1)) with hK3_def
  exact fun j ↦
    integrable_of_bd (P := PW1) (Qe := Qe j)
      (hJc.continuous.mul (contDiff_dX (hIvc j) _).continuous).aestronglyMeasurable hPW1m
      (PW_nonneg Wt (m + 1) W) (lint_PW_lt_top Wt (m + 1) hW) (hQeint j) hK3 fun X ↦ by
        rw [abs_mul, abs_of_pos (hJpos X)]
        calc bracket X ^ η * |dX (ê j) (Iv j) X| ≤ bracket X ^ η * (K3 * (√(PW1 X) *
              √((Qe j X).toReal))) := mul_le_mul_of_nonneg_left (hdIvb j X) (hJpos X).le
          _ = _ := by ring

include Wt in
/-- Integrability of the derivative of the weight times `Iv j` (step in the proof of `alpha_term`).
-/
private theorem alpha_term_ie3' (α : MI) {η : ℝ} {m : ℕ} (hm_def : m = α.abs) {N : ℕ}
    (hN_def : N = 2 * (α.abs + 1 + 2)) {Kb : ℝ} (hKb0 : 0 ≤ Kb) {KV : ℝ} (hKV0 : 0 ≤ KV)
    (B' : Background) (s : ℝ) {W : MacroField} (hW : IsMacroRegular η W) (g : PhaseFn) {f : PhaseFn}
    (hf_def : f = B'.Dab Wt s α 0 g) (hf : IsPhaseRegular η (B'.Dab Wt s α 0 g))
    {G : Vel 3 → Vel 3 → ℝ} (hG_def : G = Gt Wt B' s W α) {PWm : Vel 3 → ℝ}
    (hPWm_def : PWm = PW Wt m W) (hPW0 : ∀ X, 0 ≤ PWm X) (hJpos : ∀ X : Vel 3, 0 < bracket X ^ η)
    {H : Fin 3 → PhaseFn} (hH_def : H = fun j X V ↦ V j * (f X V * G X V)) {Iv : Fin 3 → Vel 3 → ℝ}
    (hIv_def : Iv = fun j ↦ FMAux.Iv (H j)) (hIvc : ∀ j, ContDiff ℝ ∞ (Iv j))

    (hIvb' : ∀ j X, |Iv j X| ≤ (5 * KV * Kb * √(Iμ (N + 1))) * (√(PWm X) * √((∫⁻ V, ENNReal.ofReal
    (f X V ^ 2)).toReal)))
    (hJm : ∀ (j : Fin 3) X, |dX (ê j) (fun X ↦ bracket X ^ η) X| ≤ |η| * bracket X ^ (η - 1))
    (hJm' : ∀ X : Vel 3, bracket X ^ (η - 1) ≤ bracket X ^ η)
    (hJc : ContDiff ℝ ∞ (fun X : Vel 3 ↦ bracket X ^ η))
    (hPWmm : Measurable PWm) :
    ∀ j, Integrable (fun X ↦ dX (ê j) (fun X ↦ bracket X ^ η) X * Iv j X) := by
  subst hIv_def hH_def hPWm_def hG_def hf_def hN_def hm_def
  set m : ℕ := α.abs with hm_def
  set N : ℕ := 2 * (α.abs + 1 + 2) with hN_def
  set f : PhaseFn := B'.Dab Wt s α 0 g with hf_def
  set G : Vel 3 → Vel 3 → ℝ := Gt Wt B' s W α with hG_def
  set PWm : Vel 3 → ℝ := PW Wt m W with hPWm_def
  set H : Fin 3 → PhaseFn := fun j X V ↦ V j * (f X V * G X V) with hH_def
  set Iv : Fin 3 → Vel 3 → ℝ := fun j ↦ FMAux.Iv (H j) with hIv_def
  set Qe : Fin 3 → Vel 3 → ℝ≥0∞ := fun j X ↦ (∫⁻ V, ENNReal.ofReal (pdX j f X V ^ 2)) + ∫⁻ V,
      ENNReal.ofReal (f X V ^ 2) with hQe_def
  set Qf : Vel 3 → ℝ≥0∞ := fun X ↦ ∫⁻ V, ENNReal.ofReal (f X V ^ 2) with hQf_def
  exact fun j ↦
    integrable_of_bd (P := PWm) (Qe := Qf)
      ((contDiff_dX hJc _).continuous.mul (hIvc j).continuous).aestronglyMeasurable hPWmm
      hPW0 (lint_PW_lt_top Wt m hW) (lint_YN hf) (C := |η| * (5 * KV * Kb * √(Iμ (N + 1))))
      (by positivity) fun X ↦ by
        rw [abs_mul]
        calc |dX (ê j) (fun X ↦ bracket X ^ η) X| * |Iv j X|
            ≤ (|η| * bracket X ^ η) * ((5 * KV * Kb * √(Iμ (N + 1))) *
              (√(PWm X) * √((Qf X).toReal))) :=
              mul_le_mul ((hJm j X).trans (mul_le_mul_of_nonneg_left (hJm' X) (abs_nonneg _)))
                (hIvb' j X) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (hJpos X).le)
          _ = _ := by ring

/-- Integrability of the weight times `Iv j / φ` (step in the proof of `alpha_term`). -/
private theorem alpha_term_ie3'' (α : MI) {η : ℝ} {m : ℕ} (hm_def : m = α.abs) {N : ℕ}
    (hN_def : N = 2 * (α.abs + 1 + 2)) {Kb : ℝ} (hKb0 : 0 ≤ Kb) {KV : ℝ} (hKV0 : 0 ≤ KV) {cφ : ℝ}
    (hcφ : 0 < cφ) (B' : Background) (s : ℝ) {W : MacroField} (hW : IsMacroRegular η W)
    (g : PhaseFn) {f : PhaseFn} (hf_def : f = B'.Dab Wt s α 0 g)
    (hf : IsPhaseRegular η (B'.Dab Wt s α 0 g)) {G : Vel 3 → Vel 3 → ℝ}
    (hG_def : G = Gt Wt B' s W α) {PWm : Vel 3 → ℝ} (hPWm_def : PWm = PW Wt m W)
    (hPW0 : ∀ X, 0 ≤ PWm X) (hJpos : ∀ X : Vel 3, 0 < bracket X ^ η) (hφpos : ∀ X, 0 < Wt.φ X)
    {H : Fin 3 → PhaseFn} (hH_def : H = fun j X V ↦ V j * (f X V * G X V)) {Iv : Fin 3 → Vel 3 → ℝ}
    (hIv_def : Iv = fun j ↦ FMAux.Iv (H j)) (hIvc : ∀ j, ContDiff ℝ ∞ (Iv j))
    (hφinv : ∀ X, (Wt.φ X)⁻¹ ≤ cφ⁻¹)
    (hIvb' : ∀ j X, |Iv j X| ≤ (5 * KV * Kb * √(Iμ (N + 1))) * (√(PWm X) * √((∫⁻ V, ENNReal.ofReal
    (f X V ^ 2)).toReal))) (hJc : ContDiff ℝ ∞ (fun X : Vel 3 ↦ bracket X ^ η))
    (hPWmm : Measurable PWm)
    (hK1 : 0 ≤ 5 * KV * Kb * √(Iμ (N + 1))) :
    ∀ j, Integrable (fun X ↦ bracket X ^ η * Iv j X / Wt.φ X) := by
  subst hIv_def hH_def hPWm_def hG_def hf_def hN_def hm_def
  set m : ℕ := α.abs with hm_def
  set N : ℕ := 2 * (α.abs + 1 + 2) with hN_def
  set f : PhaseFn := B'.Dab Wt s α 0 g with hf_def
  set G : Vel 3 → Vel 3 → ℝ := Gt Wt B' s W α with hG_def
  set PWm : Vel 3 → ℝ := PW Wt m W with hPWm_def
  set H : Fin 3 → PhaseFn := fun j X V ↦ V j * (f X V * G X V) with hH_def
  set Iv : Fin 3 → Vel 3 → ℝ := fun j ↦ FMAux.Iv (H j) with hIv_def
  set Qe : Fin 3 → Vel 3 → ℝ≥0∞ := fun j X ↦ (∫⁻ V, ENNReal.ofReal (pdX j f X V ^ 2)) + ∫⁻ V,
      ENNReal.ofReal (f X V ^ 2) with hQe_def
  set Qf : Vel 3 → ℝ≥0∞ := fun X ↦ ∫⁻ V, ENNReal.ofReal (f X V ^ 2) with hQf_def
  exact fun j ↦
    integrable_of_bd (P := PWm) (Qe := Qf)
      ((hJc.continuous.mul (hIvc j).continuous).div Wt.contDiff.continuous
        fun X ↦ (hφpos X).ne').aestronglyMeasurable hPWmm
      hPW0 (lint_PW_lt_top Wt m hW) (lint_YN hf) (C := cφ⁻¹ * (5 * KV * Kb * √(Iμ (N + 1))))
      (by positivity) fun X ↦ by
        rw [abs_div, abs_mul, abs_of_pos (hJpos X), abs_of_pos (hφpos X), div_eq_mul_inv]
        calc bracket X ^ η * |Iv j X| * (Wt.φ X)⁻¹
            ≤ bracket X ^ η * ((5 * KV * Kb * √(Iμ (N + 1))) *
              (√(PWm X) * √((Qf X).toReal))) * cφ⁻¹ := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hIvb' j X) (hJpos X).le) (hφinv X)
                (inv_nonneg.2 (hφpos X).le) (mul_nonneg (hJpos X).le (mul_nonneg hK1
                  (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
          _ = _ := by ring

/-- Bound of the term in which the derivative falls on the weight `bracket X ^ η` (step in the proof
of `alpha_term`). -/
private theorem alpha_term_hBd {B : Background} {Q : CollisionOperator} {α : MI} {η : ℝ} {m : ℕ}
    (hm_def : m = α.abs) {N : ℕ} (hN_def : N = 2 * (α.abs + 1 + 2)) {Ccs : ℝ} (hCcs0 : 0 ≤ Ccs)
    (hcs : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (X : Vel 3) (F K : Vel 3 → ℝ),
    Continuous F → Continuous K → ∀ (A : ℝ), 0 ≤ A → (∀ (V : Vel 3), |K V| ≤ A * kerW B' s N X V) →
    ∫⁻ V : Vel 3, ENNReal.ofReal (B'.Lam Q s X V * F V ^ 2) < ⊤ → |∫ V : Vel 3, F V * K V| ≤ Ccs * A
    * √(∫⁻ V : Vel 3, ENNReal.ofReal (B'.Lam Q s X V * F V ^ 2)).toReal) {Kb : ℝ} (hKb0 : 0 ≤ Kb)
    (hKb : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (i : Fin 5) (t : MI), t.abs ≤
    α.abs + 1 → ∀ (X V : Vel 3), |B'.Dab Wt s t 0 (B'.basis i s) X V| ≤ Kb * wG B' s (2 * (α.abs + 1
    + 2)) X V) {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {W : MacroField}
    (g : PhaseFn) {f : PhaseFn} (hf_def : f = B'.Dab Wt s α 0 g) (hfS : Sm f)
    {G : Vel 3 → Vel 3 → ℝ} (hG_def : G = Gt Wt B' s W α) (hGS : Sm G) {PWm : Vel 3 → ℝ}
    (hPWm_def : PWm = PW Wt m W) {Pg : Vel 3 → ℝ} (hPg_def : Pg = B'.DleLamSq Q Wt s m g)
    (ha_le : ∀ i X, |aC Wt W α i X| ≤ √(PWm X))
    (hlam : ∀ X, (∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * f X V ^ 2)).toReal ≤ Pg X)
    (hlamf : ∀ X, ∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * f X V ^ 2) < ⊤) {H : Fin 3 → PhaseFn}
    (hH_def : H = fun j X V ↦ V j * (f X V * G X V)) {Iv : Fin 3 → Vel 3 → ℝ}
    (hIv : Iv = fun j ↦ FMAux.Iv (H j))
    (hJm : ∀ (j : Fin 3) X, |dX (ê j) (fun X ↦ bracket X ^ η) X| ≤ |η| * bracket X ^ (η - 1))
    (hJ1 : ∀ X : Vel 3, bracket X ^ (η - 1) * bracket X = bracket X ^ η) :
    ∀ X : Vel 3, |∑ j, dX (ê j) (fun X ↦ bracket X ^ η) X * Iv j X| ≤ 3 * (|η| * (Ccs * (5 * Kb))) *
    (bracket X ^ η * (√(PWm X) * √(Pg X))) := by
  subst hIv hH_def hPg_def hPWm_def hG_def hf_def hN_def hm_def
  set m : ℕ := α.abs with hm_def
  set N : ℕ := 2 * (α.abs + 1 + 2) with hN_def
  set f : PhaseFn := B'.Dab Wt s α 0 g with hf_def
  set G : Vel 3 → Vel 3 → ℝ := Gt Wt B' s W α with hG_def
  set PWm : Vel 3 → ℝ := PW Wt m W with hPWm_def
  set Pg : Vel 3 → ℝ := B'.DleLamSq Q Wt s m g with hPg_def
  set H : Fin 3 → PhaseFn := fun j X V ↦ V j * (f X V * G X V) with hH_def
  set Iv : Fin 3 → Vel 3 → ℝ := fun j ↦ FMAux.Iv (H j) with hIv
  intro X
  have hIv : ∀ j, |Iv j X| ≤ Ccs * (5 * Kb * √(PWm X) * bracket X) * √(Pg X) := by
    intro j
    have hKb' : ∀ V, |V j * G X V| ≤ (5 * Kb * √(PWm X) * bracket X) * kerW B' s N X V := by
      intro V
      have hVj : |V j| ≤ ‖V‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le V j
      have hG : |G X V| ≤ 5 * (√(PWm X) * (Kb * wG B' s N X V)) := by
        simp only [G, Gt]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i, |aC Wt W α i X * B'.basis i s X V|
            ≤ ∑ _i : Fin 5, √(PWm X) * (Kb * wG B' s N X V) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul]
              have hb := hKb B' hB' s hs i 0 (by simp [FMAux.miabs_zero]) X V
              rw [FMAux.Dab_zero] at hb
              exact mul_le_mul (ha_le i X) hb (abs_nonneg _) (Real.sqrt_nonneg _)
          _ = _ := by simp
      have hk := wG_le_kerW B' s N X V
      have hw0 := wG_nonneg B' s N X V
      rw [abs_mul]
      calc |V j| * |G X V| ≤ ‖V‖ * (5 * (√(PWm X) * (Kb * wG B' s N X V))) :=
            mul_le_mul hVj hG (abs_nonneg _) (norm_nonneg _)
        _ ≤ (1 + ‖V‖) * (5 * (√(PWm X) * (Kb * wG B' s N X V))) := by
            gcongr; linarith
        _ = (5 * Kb * √(PWm X)) * ((1 + ‖V‖) * wG B' s N X V) := by ring
        _ ≤ (5 * Kb * √(PWm X)) * (bracket X * kerW B' s N X V) := by gcongr
        _ = _ := by ring
    have hKc1 : Continuous fun V : Vel 3 ↦ V j * G X V :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.mul (cont_slice hGS X)
    have h := hcs B' hB' s hs X (f X) (fun V ↦ V j * G X V) (cont_slice hfS X) hKc1
      (5 * Kb * √(PWm X) * bracket X) (by have := bracket_pos X; positivity) hKb' (hlamf X)
    have e : Iv j X = ∫ V, f X V * (V j * G X V) := by
      simp only [Iv, FMAux.Iv, H]
      exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by ring)
    rw [e]
    refine h.trans ?_
    have hs := Real.sqrt_le_sqrt (hlam X)
    have hj := bracket_pos X
    exact mul_le_mul_of_nonneg_left hs (mul_nonneg hCcs0 (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) hKb0) (Real.sqrt_nonneg _)) hj.le))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |dX (ê j) (fun X ↦ bracket X ^ η) X * Iv j X|
      ≤ ∑ _j : Fin 3, |η| * bracket X ^ (η - 1) * (Ccs * (5 * Kb * √(PWm X) * bracket X) *
        √(Pg X)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (hJm j X) (hIv j) (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (bracket_pos X).le _))
    _ = 3 * (|η| * (Ccs * (5 * Kb))) * ((bracket X ^ (η - 1) * bracket X) *
        (√(PWm X) * √(Pg X))) := by simp; ring
    _ = _ := by rw [hJ1]

/-- The macroscopic sum over the basis equals `-S1` (step in the proof of `alpha_term`). -/
private theorem alpha_term_hb_eq {B : Background} (α : MI) {η : ℝ} {m : ℕ} (hm_def : m = α.abs)
    {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) (W : MacroField) {g : PhaseFn}
    (hg : IsPhaseRegular η g) (hm : B'.projMicro s g = g) {S1 : Vel 3 → ℝ}
    (hS1_def : S1 = fun X ↦ ∑ i, aC Wt W α i X * (Wt.φ X ^ m * dXL (lX α) (CrossAux.muMom B' s g i)
    X)) :
    ∀ X, ∑ i, aC Wt W α i X * (Wt.φ X ^ m * dXL (lX α) (FMAux.wc (B'.microForcing s g) i) X) = -S1 X
    := by
  subst hS1_def hm_def
  set m : ℕ := α.abs with hm_def
  set S1 : Vel 3 → ℝ := fun X ↦ ∑ i, aC Wt W α i X * (Wt.φ X ^ m * dXL (lX α) (CrossAux.muMom B' s g
      i) X) with hS1_def
  intro X
  simp only [S1, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [wc_mf_eq B Wt hB' hs hg hm i,
    CrossAux.dXL_const_mul (CrossAux.contDiff_muMom B Wt hB' hs hg i) (-1) (lX α)]
  ring

/-- The pairing of the transport term with `f` is `Q1 + R2` (step in the proof of `alpha_term`). -/
private theorem alpha_term_hB0 {α : MI} {B' : Background} {s : ℝ} {W : MacroField} (g : PhaseFn)
    {f : PhaseFn} (hf_def : f = B'.Dab Wt s α 0 g) (hFS : Sm (B'.Dab Wt s α 0 (B'.FM s W)))
    {G : Vel 3 → Vel 3 → ℝ} (hG_def : G = Gt Wt B' s W α) (hGS : Sm G) {R2 : Vel 3 → ℝ}
    (hR2_def : R2 = fun X ↦ ∫ V, f X V * freeTransport (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V -
    G X V) X V)
    (hR2int : ∀ X, Integrable fun V ↦ f X V * freeTransport (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X
    V - G X V) X V) {Q1 : Vel 3 → ℝ} (hQ1_def : Q1 = fun X ↦ ∫ V, f X V * freeTransport G X V)
    (hQ1int : ∀ X, Integrable fun V ↦ f X V * freeTransport G X V) :
    ∀ X, (∫ V, freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V * f X V) = Q1 X + R2 X := by
  subst hQ1_def hR2_def hG_def hf_def
  set f : PhaseFn := B'.Dab Wt s α 0 g with hf_def
  set G : Vel 3 → Vel 3 → ℝ := Gt Wt B' s W α with hG_def
  set R2 : Vel 3 → ℝ := fun X ↦ ∫ V,
    f X V * freeTransport (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V
      - G X V) X V with hR2_def
  set Q1 : Vel 3 → ℝ := fun X ↦ ∫ V, f X V * freeTransport G X V with hQ1_def
  intro X
  rw [show Q1 X + R2 X = ∫ V, (f X V * freeTransport G X V + f X V * freeTransport
    (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V - G X V) X V) from
    (integral_add (hQ1int X) (hR2int X)).symm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  simp only
  rw [ft_sub hFS hGS X V]; ring

/-- Integrability of the weighted macroscopic sum (step in the proof of `alpha_term`). -/
private theorem alpha_term_iA {B : Background} {Q : CollisionOperator}
    (hQ : TransportAdmissible Q B.r) (α : MI) {η : ℝ} {m : ℕ} (hm_def : m = α.abs)
    {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s)
    {W : MacroField} (hW : IsMacroRegular η W) {g : PhaseFn} (hg : IsPhaseRegular η g) : Integrable
    fun X ↦ bracket X ^ η * ∑ i, aC Wt W α i X * (Wt.φ X ^ m * dXL (lX α) (FMAux.wc (B'.microForcing
    s g) i) X) := by
  subst hm_def
  set m : ℕ := α.abs with hm_def
  set N : ℕ := 2 * (α.abs + 1 + 2) with hN_def
  have one_c : Continuous fun _ : Vel 3 ↦ (1 : ℝ) := continuous_const
  have one_b : ∀ X : Vel 3, |(fun _ : Vel 3 ↦ (1 : ℝ)) X| ≤ 1 := fun X ↦ by simp
  refine (integrable_finsetSum Finset.univ fun i _ ↦
    intP' Wt (wreg_wc Wt hW i) (wreg_mf B Q Wt hQ hB' hs hg i) (lX α) (lX α)
      (N := m + m) (by rw [length_lX]) one_c one_b).congr
    (Filter.Eventually.of_forall fun X ↦ ?_)
  simp only [Finset.mul_sum, aC]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_add]; ring

/-- The macroscopic sum and the transport pairing differ by at most a constant times `Jl`, after
integration by parts (step in the proof of `alpha_term`). -/
private theorem alpha_term_final4 {B : Background} {Q : CollisionOperator}
    {α : MI} {η : ℝ} {m : ℕ} (hm_def : m = α.abs) {N : ℕ}
    (hN : N = 2 * (α.abs + 1 + 2)) {Cmc : ℝ} (hCmc0 : 0 ≤ Cmc)
    {Cr : ℝ} (hCr0 : 0 ≤ Cr)
    {Ccs : ℝ} (hCcs0 : 0 ≤ Ccs)
    (hcs : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (X : Vel 3) (F K : Vel 3 → ℝ),
    Continuous F → Continuous K → ∀ (A : ℝ), 0 ≤ A → (∀ (V : Vel 3), |K V| ≤ A * kerW B' s N X V) →
    ∫⁻ V : Vel 3, ENNReal.ofReal (B'.Lam Q s X V * F V ^ 2) < ⊤ → |∫ V : Vel 3, F V * K V| ≤ Ccs * A
    * √(∫⁻ V : Vel 3, ENNReal.ofReal (B'.Lam Q s X V * F V ^ 2)).toReal) {Kb : ℝ} (hKb0 : 0 ≤ Kb)
    {Kk : ℝ}
    (hKk : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (X V : Vel 3), kerW B' s N X V ≤
    Kk * wG B' s (N + 1) X V) {KV : ℝ}
    {cφ C1 : ℝ}
    {B' : Background} {s : ℝ} (hs : 0 ≤ s) {W : MacroField}
    (hW : IsMacroRegular η W) {g : PhaseFn} (hg : IsPhaseRegular η g)
    {f : PhaseFn}
    (hfdef : f = B'.Dab Wt s α 0 g) (hfS : Sm f) (hFS : Sm (B'.Dab Wt s α 0 (B'.FM s W)))
    {G : Vel 3 → Vel 3 → ℝ} (hGdef : G = Gt Wt B' s W α) (hGS : Sm G)
    (hRS : Sm (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V - G X V))
    {PWm : Vel 3 → ℝ} (hPWm : PWm = PW Wt m W)
    {Pg : Vel 3 → ℝ} (hPg : Pg = B'.DleLamSq Q Wt s m g) (hPW0 : ∀ X, 0 ≤ PWm X)
    (hPg0 : ∀ X, 0 ≤ Pg X) (hJpos : ∀ X : Vel 3, 0 < bracket X ^ η)
    (ha_le : ∀ i X, |aC Wt W α i X| ≤ √(PWm X))
    (hlam : ∀ X, (∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * f X V ^ 2)).toReal ≤ Pg X)
    (hlamf : ∀ X, ∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * f X V ^ 2) < ⊤) {S1 : Vel 3 → ℝ}
    (hS1 : S1 = fun X ↦ ∑ i, aC Wt W α i X * (Wt.φ X ^ m * dXL (lX α) (CrossAux.muMom B' s g i) X))
    {P1 : Vel 3 → ℝ} (hP1 : P1 = fun X ↦ ∫ V, freeTransport f X V * G X V)
    (hTfΦ : ∀ i X, Integrable fun V ↦ freeTransport f X V * B'.basis i s X V)
    (hTfG : ∀ X, Integrable fun V ↦ freeTransport f X V * G X V)
    (hP1eq : ∀ X, P1 X = ∑ i, aC Wt W α i X * ∫ V, freeTransport f X V * B'.basis i s X V)
    (he1 : ∀ X, |S1 X - P1 X| ≤ 5 * Cmc * (√(PWm X) * √(Pg X)))
    (hTRb : ∀ X V, |freeTransport (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V - G X V) X V| ≤ Cr *
    √(PWm X) * kerW B' s N X V) {R2 : Vel 3 → ℝ}
    (hR2 : R2 = fun X ↦ ∫ V, f X V * freeTransport (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V - G X
    V) X V) (he2 : ∀ X, |R2 X| ≤ Ccs * Cr * (√(PWm X) * √(Pg X)))
    (hR2int : ∀ X, Integrable fun V ↦ f X V * freeTransport (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X
    V - G X V) X V) {H : Fin 3 → PhaseFn} (hH : H = fun j X V ↦ V j * (f X V * G X V))
    (hHL : ∀ j, FMAux.LDX (H j)) {Iv : Fin 3 → Vel 3 → ℝ} (hIv : Iv = fun j ↦ FMAux.Iv (H j))
    (hIvc : ∀ j, ContDiff ℝ ∞ (Iv j)) (hdIv : ∀ j X, dX (ê j) (Iv j) X = ∫ V, pdX j (H j) X V)
    (hpdXint : ∀ j X, Integrable (pdX j (H j) X)) {Q1 : Vel 3 → ℝ}
    (hQ1 : Q1 = fun X ↦ ∫ V, f X V * freeTransport G X V)
    (hQ1int : ∀ X, Integrable fun V ↦ f X V * freeTransport G X V)
    (hsumId : ∀ X, ∑ j, dX (ê j) (Iv j) X = P1 X + Q1 X)
    (hVG : ∀ X V (j : Fin 3), |V j * G X V| ≤ (5 * KV * Kb * √(PWm X)) * wG B' s (N + 1) X V)
    (hIvb : ∀ j X, |Iv j X| ≤ (5 * KV * Kb * √(PWm X)) * √(Iμ (N + 1)) * √(∫⁻ V, ENNReal.ofReal (f X
    V ^ 2)).toReal) {PW1 : Vel 3 → ℝ}
    (hPW1 : PW1 = PW Wt (m + 1) W) (hPW01 : ∀ X, √(PWm X) ≤ √(PW1 X))
    (hpdG : ∀ j X V, |V j * pdX j G X V| ≤ (5 * KV * Kb * (cφ⁻¹ * ((m + 1) * C1 + 2))) * √(PW1 X) *
    wG B' s (N + 1) X V) {Qe : Fin 3 → Vel 3 → ℝ≥0∞}
    (hQe : Qe = fun j X ↦ (∫⁻ V, ENNReal.ofReal (pdX j f X V ^ 2)) + ∫⁻ V, ENNReal.ofReal (f X V ^
    2)) (hpfS : ∀ j, Sm (pdX j f)) (hpfR : ∀ j, IsPhaseRegular η (pdX j f))
    (hQefin : ∀ j X, Qe j X < ⊤) {K3 : ℝ}
    (hK3_def : K3 = (5 * KV * Kb + 5 * KV * Kb * (cφ⁻¹ * ((m + 1) * C1 + 2))) * √(Iμ (N + 1)))
    (hK3 : 0 ≤ K3) (hdIvb : ∀ j X, |dX (ê j) (Iv j) X| ≤ K3 * (√(PW1 X) * √((Qe j X).toReal)))
    (hIvb' : ∀ j X, |Iv j X| ≤ (5 * KV * Kb * √(Iμ (N + 1))) * (√(PWm X) * √((∫⁻ V, ENNReal.ofReal
    (f X V ^ 2)).toReal)))
    (hJc : ContDiff ℝ ∞ (fun X : Vel 3 ↦ bracket X ^ η)) {Qf : Vel 3 → ℝ≥0∞}
    (hQf : Qf = fun X ↦ ∫⁻ V, ENNReal.ofReal (f X V ^ 2)) (hQfm : Measurable Qf)
    (hQem : ∀ j, Measurable (fun X ↦ ∫⁻ V, ENNReal.ofReal (pdX j f X V ^ 2)))
    (hQeint : ∀ j, ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * Qe j X < ⊤) (hPW1m : Measurable PW1)
    (hPWmm : Measurable PWm) (ie3 : ∀ j, Integrable (fun X ↦ bracket X ^ η * dX (ê j) (Iv j) X))
    (hK1 : 0 ≤ 5 * KV * Kb * √(Iμ (N + 1)))
    (ie3' : ∀ j, Integrable (fun X ↦ dX (ê j) (fun X ↦ bracket X ^ η) X * Iv j X))
    (ie3'' : ∀ j, Integrable (fun X ↦ bracket X ^ η * Iv j X / Wt.φ X))
    (hibp : ∀ j, ∫ X, bracket X ^ η * dX (ê j) (Iv j) X = -∫ X, dX (ê j) (fun X ↦ bracket X ^ η) X *
    Iv j X)
    (hBd : ∀ X : Vel 3, |∑ j, dX (ê j) (fun X ↦ bracket X ^ η) X * Iv j X| ≤ 3 * (|η| * (Ccs * (5 *
    Kb))) * (bracket X ^ η * (√(PWm X) * √(Pg X))))
    (hb_eq : ∀ X, ∑ i, aC Wt W α i X * (Wt.φ X ^ m * dXL (lX α) (FMAux.wc (B'.microForcing s g) i)
    X) = -S1 X)
    (hB0 : ∀ X, (∫ V, freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V * f X V) = Q1 X + R2 X)
    {Jd : Vel 3 → ℝ} (hJd : Jd = fun X ↦ bracket X ^ η * (√(PWm X) * √(Pg X))) (iJd : Integrable Jd)
    (iA : Integrable fun X ↦ bracket X ^ η * ∑ i, aC Wt W α i X * (Wt.φ X ^ m * dXL (lX α) (FMAux.wc
    (B'.microForcing s g) i) X)) : |(∫ X : Vel 3, bracket X ^ η * ∑ i, aC Wt W α i X * (Wt.φ X ^ m *
    dXL (lX α) (FMAux.wc (B'.microForcing s g) i) X)) - ∫ X : Vel 3, bracket X ^ η * ∫ V : Vel 3,
    freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V * f X V| ≤ (5 * Cmc + Ccs * Cr + 3 * (|η| * (Ccs
    * (5 * Kb)))) * (Jl Q Wt B' s η m W g).toReal := by
  subst hJd hQf hK3_def hQe hPW1 hQ1 hIv hH hR2 hP1 hS1 hPg hPWm hGdef hfdef hN hm_def
  set m : ℕ := α.abs with hm_def
  set N : ℕ := 2 * (α.abs + 1 + 2) with hN
  set f : PhaseFn := B'.Dab Wt s α 0 g with hfdef
  set G : Vel 3 → Vel 3 → ℝ := Gt Wt B' s W α with hGdef
  set PWm : Vel 3 → ℝ := PW Wt m W with hPWm
  set Pg : Vel 3 → ℝ := B'.DleLamSq Q Wt s m g with hPg
  set S1 : Vel 3 → ℝ := fun X ↦ ∑ i, aC Wt W α i X * (Wt.φ X ^ m * dXL (lX α) (CrossAux.muMom B' s g
      i) X) with hS1
  set P1 : Vel 3 → ℝ := fun X ↦ ∫ V, freeTransport f X V * G X V with hP1
  set R2 : Vel 3 → ℝ := fun X ↦ ∫ V,
    f X V * freeTransport (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V
      - G X V) X V with hR2
  set H : Fin 3 → PhaseFn := fun j X V ↦ V j * (f X V * G X V) with hH
  set Iv : Fin 3 → Vel 3 → ℝ := fun j ↦ FMAux.Iv (H j) with hIv
  set Q1 : Vel 3 → ℝ := fun X ↦ ∫ V, f X V * freeTransport G X V with hQ1
  set PW1 : Vel 3 → ℝ := PW Wt (m + 1) W with hPW1
  set Qe : Fin 3 → Vel 3 → ℝ≥0∞ := fun j X ↦ (∫⁻ V, ENNReal.ofReal (pdX j f X V ^ 2)) + ∫⁻ V,
      ENNReal.ofReal (f X V ^ 2) with hQe
  set K3 : ℝ := (5 * KV * Kb + 5 * KV * Kb * (cφ⁻¹ * ((m + 1) * C1 + 2))) *
    √(Iμ (N + 1)) with hK3_def
  set Qf : Vel 3 → ℝ≥0∞ := fun X ↦ ∫⁻ V, ENNReal.ofReal (f X V ^ 2) with hQf
  set Jd : Vel 3 → ℝ := fun X ↦ bracket X ^ η * (√(PWm X) * √(Pg X)) with hJd
  have hBm : AEStronglyMeasurable
      (fun X ↦ ∫ V, freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V * f X V) := by
    have hc : Continuous fun p : Vel 3 × Vel 3 ↦
        freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) p.1 p.2 * f p.1 p.2 :=
      (cont_ft hFS).mul hfS.continuous
    exact hc.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have ie3s : Integrable fun X ↦ bracket X ^ η * ∑ j, dX (ê j) (Iv j) X :=
    (integrable_finsetSum Finset.univ fun j _ ↦ ie3 j).congr
      (Filter.Eventually.of_forall fun X ↦ by simp only [Finset.mul_sum])
  have hid : ∀ X : Vel 3, (bracket X ^ η * ∑ i, aC Wt W α i X *
      (Wt.φ X ^ m * dXL (lX α) (FMAux.wc (B'.microForcing s g) i) X)) -
      bracket X ^ η * ∫ V, freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V * f X V =
      bracket X ^ η * (-(S1 X - P1 X) - R2 X) - bracket X ^ η * ∑ j, dX (ê j) (Iv j) X := by
    intro X
    rw [hb_eq, hB0, hsumId]; ring
  have he12 : ∀ X : Vel 3, |bracket X ^ η * (-(S1 X - P1 X) - R2 X)| ≤ (5 * Cmc + Ccs * Cr) *
      Jd X := by
    intro X
    rw [abs_mul, abs_of_pos (hJpos X)]
    have h1 := he1 X
    have h2 := he2 X
    have : |-(S1 X - P1 X) - R2 X| ≤ |S1 X - P1 X| + |R2 X| := by
      rw [show -(S1 X - P1 X) - R2 X = -((S1 X - P1 X) + R2 X) by ring, abs_neg]
      exact abs_add_le _ _
    calc bracket X ^ η * |-(S1 X - P1 X) - R2 X| ≤ bracket X ^ η * (5 * Cmc * (√(PWm X) * √(Pg X)) +
          Ccs * Cr * (√(PWm X) * √(Pg X))) :=
          mul_le_mul_of_nonneg_left (by linarith) (hJpos X).le
      _ = _ := by simp only [Jd]; ring
  have iBf : Integrable fun X ↦ bracket X ^ η *
      ∫ V, freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V * f X V := by
    refine (iA.norm.add ((iJd.const_mul (5 * Cmc + Ccs * Cr)).add ie3s.norm)).mono'
      (hJc.continuous.aestronglyMeasurable.mul hBm) (Filter.Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_aux (hid X) (he12 X)).trans (le_of_eq ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    exact add_assoc _ _ _
  have ie12 : Integrable fun X ↦ bracket X ^ η * (-(S1 X - P1 X) - R2 X) :=
    ((iA.sub iBf).add ie3s).congr (Filter.Eventually.of_forall fun X ↦ by
      simp only [Pi.add_apply, Pi.sub_apply]; rw [hid X]; ring)
  have he3 : ∫ X, bracket X ^ η * ∑ j, dX (ê j) (Iv j) X =
      -∫ X, ∑ j, dX (ê j) (fun X ↦ bracket X ^ η) X * Iv j X := by
    rw [integral_finsetSum _ fun j _ ↦ ie3' j, ← Finset.sum_neg_distrib]
    simp only [← hibp]
    rw [← integral_finsetSum _ fun j _ ↦ ie3 j]
    exact integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by
      simp only [Finset.mul_sum])
  rw [← integral_sub iA iBf, integral_congr_ae (Filter.Eventually.of_forall hid),
    integral_sub ie12 ie3s, he3, sub_neg_eq_add]
  have hc1 : 0 ≤ 5 * Cmc + Ccs * Cr := add_nonneg (mul_nonneg (by norm_num) hCmc0)
    (mul_nonneg hCcs0 hCr0)
  have hc2 : 0 ≤ 3 * (|η| * (Ccs * (5 * Kb))) := mul_nonneg (by norm_num)
    (mul_nonneg (abs_nonneg _) (mul_nonneg hCcs0 (mul_nonneg (by norm_num) hKb0)))
  have j1 : |∫ X, bracket X ^ η * (-(S1 X - P1 X) - R2 X)| ≤
      (5 * Cmc + Ccs * Cr) * (Jl Q Wt B' s η m W g).toReal :=
    abs_int_le_Jl Q Wt B' hs m hW hg (F := fun X ↦ bracket X ^ η * (-(S1 X - P1 X) - R2 X)) hc1
      he12
  have j2 : |∫ X, ∑ j, dX (ê j) (fun X ↦ bracket X ^ η) X * Iv j X| ≤
      3 * (|η| * (Ccs * (5 * Kb))) * (Jl Q Wt B' s η m W g).toReal :=
    abs_int_le_Jl Q Wt B' hs m hW hg
      (F := fun X ↦ ∑ j, dX (ê j) (fun X ↦ bracket X ^ η) X * Iv j X) hc2 hBd
  refine (abs_add_le _ _).trans ?_
  calc _ ≤ (5 * Cmc + Ccs * Cr) * (Jl Q Wt B' s η m W g).toReal +
        3 * (|η| * (Ccs * (5 * Kb))) * (Jl Q Wt B' s η m W g).toReal := add_le_add j1 j2
    _ = _ := by ring

/-- **One multi-index of the top-order cross term.** -/
theorem alpha_term (hQ : TransportAdmissible Q B.r) (α : MI) (η : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W →
      ∀ g, IsPhaseRegular η g → B'.projMicro s g = g →
      |(∫ X : Vel 3, bracket X ^ η * ∑ i, aC Wt W α i X *
          (Wt.φ X ^ α.abs * dXL (lX α) (FMAux.wc (B'.microForcing s g) i) X)) -
        ∫ X : Vel 3, bracket X ^ η * ∫ V, freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V *
          B'.Dab Wt s α 0 g X V| ≤ C * (Jl Q Wt B' s η α.abs W g).toReal := by
  set m := α.abs with hm_def
  set N := 2 * (α.abs + 1 + 2) with hN
  obtain ⟨Cmc, hCmc0, hmc⟩ := mom_comm B Q Wt hQ α
  obtain ⟨Cr, hCr0, hr⟩ := ft_rem_le B Wt α
  obtain ⟨Ccs, hCcs0, hcs⟩ := CrossAux.exists_abs_integral_mul_le_of_abs_le_kerW B Q hQ N
  obtain ⟨Kb, hKb0, hKb⟩ := basis_le B Wt (α.abs + 1)
  obtain ⟨Kk, hKk0, hKk⟩ := kerW_le_wG B N
  obtain ⟨KV, hKV0, hKV⟩ := norm_V_le' B
  obtain ⟨cφ, Cφ, C1, hcφ, hC1, hφb⟩ := SpAux.phi_bounds Wt
  refine ⟨5 * Cmc + Ccs * Cr + 3 * (|η| * (Ccs * (5 * Kb))), by positivity,
    fun B' hB' s hs W hW g hg hm ↦ ?_⟩
  -- notation
  have hWc := hW.1
  have hf : IsPhaseRegular η (B'.Dab Wt s α 0 g) := B'.isPhaseRegular_Dab Wt hg hs α 0
  set f := B'.Dab Wt s α 0 g with hfdef
  have hfS : Sm f := hf.1
  have hFS : Sm (B'.Dab Wt s α 0 (B'.FM s W)) :=
    SpAux.contDiff_Dab B' Wt s α 0 (FMAux.sm_FM B' s hWc)
  set G := Gt Wt B' s W α with hGdef
  have hGS : Sm G := sm_Gt Wt B' s hWc α
  have hRS : Sm (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V - G X V) := hFS.sub hGS
  have hΦ : ∀ i, Sm (B'.basis i s) := fun i ↦ FMAux.sm_basis B' i s
  have hac : ∀ i, ContDiff ℝ ∞ (aC Wt W α i) := fun i ↦ contDiff_aC Wt hWc α i
  set PWm := PW Wt m W with hPWm
  set Pg := B'.DleLamSq Q Wt s m g with hPg
  have hPW0 : ∀ X, 0 ≤ PWm X := PW_nonneg Wt m W
  have hPg0 : ∀ X, 0 ≤ Pg X := CrossAux.DleLamSq_nonneg Q Wt B' s m g
  have hJpos : ∀ X : Vel 3, 0 < bracket X ^ η := fun X ↦ Real.rpow_pos_of_pos (bracket_pos X) η
  have hφpos : ∀ X, 0 < Wt.φ X := WEAux.phi_pos Wt
  -- `|aᵢ| ≤ PW^{1/2}`
  have ha_le : ∀ i X, |aC Wt W α i X| ≤ √(PWm X) := fun i X ↦ by
    have h := abs_phi_dXL_le_sqrt_En Wt (FMAux.wc W i) X (l := lX α) (m := m)
      (by rw [length_lX])
    rw [length_lX] at h
    refine h.trans (Real.sqrt_le_sqrt ?_)
    exact Finset.single_le_sum (f := fun i ↦ FMAux.En Wt m (FMAux.wc W i) X)
      (fun i _ ↦ FMAux.En_nonneg _ _ _ _) (Finset.mem_univ i)
  -- `∫ Λ f² ≤ ‖D^{≤m}g‖²_Λ`
  have hlam : ∀ X, (∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * f X V ^ 2)).toReal ≤ Pg X :=
    fun X ↦ CrossAux.lam_le_DleLamSq Q Wt B' s g (p := (α, 0)) (m := m)
      (by change α.abs + MI.abs 0 ≤ m; rw [FMAux.miabs_zero]; omega) X
  have hlamf : ∀ X, ∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * f X V ^ 2) < ⊤ := fun X ↦
    CrossAux.lam_lt_top Q Wt B' s hg α 0 X
  ------------------------------------------------------------------
  -- (e1): Lemma 7.2 at the point `X`
  set S1 : Vel 3 → ℝ := fun X ↦ ∑ i, aC Wt W α i X *
    (Wt.φ X ^ m * dXL (lX α) (CrossAux.muMom B' s g i) X) with hS1
  set P1 : Vel 3 → ℝ := fun X ↦ ∫ V, freeTransport f X V * G X V with hP1
  have hTfΦ : ∀ i X, Integrable fun V ↦ freeTransport f X V * B'.basis i s X V := fun i X ↦
    (hmc B' hB' s hs η g hg i X).1
  have hTfG : ∀ X, Integrable fun V ↦ freeTransport f X V * G X V := fun X ↦ by
    refine (integrable_finsetSum Finset.univ fun i _ ↦
      (hTfΦ i X).const_mul (aC Wt W α i X)).congr
      (Filter.Eventually.of_forall fun V ↦ ?_)
    simp only [G, Gt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hP1eq : ∀ X, P1 X = ∑ i, aC Wt W α i X * ∫ V, freeTransport f X V * B'.basis i s X V :=
      alpha_term_hP1eq Wt α W g rfl rfl rfl hTfΦ
  have he1 : ∀ X, |S1 X - P1 X| ≤ 5 * Cmc * (√(PWm X) * √(Pg X)) := alpha_term_he1 Wt rfl hmc hB' hs
      hg rfl rfl rfl rfl ha_le rfl rfl hP1eq
  ------------------------------------------------------------------
  -- (e2): the remainder
  have hTRb : ∀ X V, |freeTransport (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V - G X V) X V|
      ≤ Cr * √(PWm X) * kerW B' s N X V := fun X V ↦
    (hr B' hB' s hs W hWc X V).trans (le_of_eq rfl)
  set R2 : Vel 3 → ℝ := fun X ↦ ∫ V, f X V * freeTransport
    (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V - G X V) X V with hR2
  have he2 : ∀ X, |R2 X| ≤ Ccs * Cr * (√(PWm X) * √(Pg X)) := alpha_term_he2 Wt rfl rfl hCr0 hCcs0
      hcs hB' hs g rfl hfS rfl hRS rfl rfl hlam hlamf hTRb rfl
  have hR2int : ∀ X, Integrable fun V ↦ f X V * freeTransport (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W)
      X V - G X V) X V := alpha_term_hR2int Wt rfl rfl hCr0 hKk0 hKk hB' hs g rfl hf hfS rfl hRS rfl
      hTRb
  ------------------------------------------------------------------
  -- (e3): the integration by parts
  set H : Fin 3 → PhaseFn := fun j X V ↦ V j * (f X V * G X V) with hH
  have hHL : ∀ j, FMAux.LDX (H j) := alpha_term_hHL Wt hB' hs g rfl hf rfl hac rfl
  set Iv : Fin 3 → Vel 3 → ℝ := fun j ↦ FMAux.Iv (H j) with hIv
  have hIvc : ∀ j, ContDiff ℝ ∞ (Iv j) := fun j ↦ (hHL j).contDiff
  have hdIv : ∀ j X, dX (ê j) (Iv j) X = ∫ V, pdX j (H j) X V := fun j X ↦ by
    have h := (hHL j).dXL_Iv [j]
    have e : ddL ([j].map eX) (H j) = pdX j (H j) := by rw [pdX_eq (hHL j).1 j]; rfl
    rw [e] at h
    exact congrFun h X
  have hpdXint : ∀ j X, Integrable (pdX j (H j) X) := fun j X ↦ by
    rw [pdX_eq (hHL j).1 j]; exact ((hHL j).dd j).integrable X
  set Q1 : Vel 3 → ℝ := fun X ↦ ∫ V, f X V * freeTransport G X V with hQ1
  have hQ1int : ∀ X, Integrable fun V ↦ f X V * freeTransport G X V := fun X ↦ by
    have hs1 : Integrable fun V ↦ ∑ j, pdX j (H j) X V :=
      integrable_finsetSum _ fun j _ ↦ hpdXint j X
    refine (hs1.sub (hTfG X)).congr (Filter.Eventually.of_forall fun V ↦ ?_)
    simp only [Pi.sub_apply]
    rw [sum_pdX_H hfS hGS X V]; ring
  have hsumId : ∀ X, ∑ j, dX (ê j) (Iv j) X = P1 X + Q1 X := fun X ↦ by
    simp only [hdIv]
    rw [← integral_finsetSum _ fun j _ ↦ hpdXint j X,
      show P1 X + Q1 X = ∫ V, (freeTransport f X V * G X V + f X V * freeTransport G X V) from
        (integral_add (hTfG X) (hQ1int X)).symm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ sum_pdX_H hfS hGS X V)
  -- bounds on `Iv` and its derivative (velocity Cauchy–Schwarz)
  have hVG : ∀ X V (j : Fin 3), |V j * G X V| ≤ (5 * KV * Kb * √(PWm X)) * wG B' s (N + 1) X V :=
      alpha_term_hVG Wt rfl rfl hKb hKV0 hKV hB' hs rfl rfl ha_le
  have hIvb : ∀ j X, |Iv j X| ≤ (5 * KV * Kb * √(PWm X)) * √(Iμ (N + 1)) * √(∫⁻ V, ENNReal.ofReal (f
      X V ^ 2)).toReal := alpha_term_hIvb Wt α rfl rfl hKb0 hKV0 W g rfl hf hfS rfl hGS rfl rfl rfl
      hVG
  -- the derivative of `Iv` (for integrability only)
  have hφinv : ∀ X, (Wt.φ X)⁻¹ ≤ cφ⁻¹ := fun X ↦ inv_anti₀ hcφ
    ((le_mul_of_one_le_right hcφ.le (one_le_bracket X)).trans (hφb X).1)
  set PW1 := PW Wt (m + 1) W with hPW1
  have hPW01 : ∀ X, √(PWm X) ≤ √(PW1 X) := fun X ↦
    Real.sqrt_le_sqrt (PW_mono Wt W X (Nat.le_succ m))
  have hpdG : ∀ j X V, |V j * pdX j G X V| ≤ (5 * KV * Kb * (cφ⁻¹ * ((m + 1) * C1 + 2))) * √(PW1 X)
      * wG B' s (N + 1) X V := alpha_term_hpdG Wt rfl rfl hKb hKV0 hKV hcφ hC1 hφb hB' hs hWc
      rfl hΦ rfl hφpos ha_le hφinv rfl hPW01
  set Qe : Fin 3 → Vel 3 → ℝ≥0∞ := fun j X ↦ (∫⁻ V, ENNReal.ofReal (pdX j f X V ^ 2)) +
    ∫⁻ V, ENNReal.ofReal (f X V ^ 2) with hQe
  have hpfS : ∀ j, Sm (pdX j f) := fun j ↦ by rw [pdX_eq hfS j]; exact hfS.deriv _
  have hpfR : ∀ j, IsPhaseRegular η (pdX j f) := fun j ↦ PairSplit.isPhaseRegular_pdX hf j
  have hQefin : ∀ j X, Qe j X < ⊤ := fun j X ↦
    ENNReal.add_lt_top.2 ⟨l2_lt_top (hpfR j) X, l2_lt_top hf X⟩
  set K3 := (5 * KV * Kb + 5 * KV * Kb * (cφ⁻¹ * ((m + 1) * C1 + 2))) * √(Iμ (N + 1))
  have hK3 : 0 ≤ K3 := by positivity
  have hdIvb : ∀ j X, |dX (ê j) (Iv j) X| ≤ K3 * (√(PW1 X) * √((Qe j X).toReal)) := alpha_term_hdIvb
      Wt α rfl rfl hKb0 hKV0 hcφ hC1 W g rfl hf hfS rfl hGS rfl rfl rfl hdIv hVG rfl hPW01 hpdG rfl
      hpfS hpfR hQefin rfl
  have hIvb' : ∀ j X, |Iv j X| ≤ (5 * KV * Kb * √(Iμ (N + 1))) *
      (√(PWm X) * √((∫⁻ V, ENNReal.ofReal (f X V ^ 2)).toReal)) := fun j X ↦
    (hIvb j X).trans (le_of_eq (by ring))
  have hJm : ∀ (j : Fin 3) X, |dX (ê j) (fun X ↦ bracket X ^ η) X| ≤ |η| * bracket X ^ (η - 1) :=
    fun j X ↦ WEAux.abs_dX_bracket_rpow_le η X (norm_single_le j)
  have hJm' : ∀ X : Vel 3, bracket X ^ (η - 1) ≤ bracket X ^ η := fun X ↦
    Real.rpow_le_rpow_of_exponent_le (one_le_bracket X) (by linarith)
  have hJ1 : ∀ X : Vel 3, bracket X ^ (η - 1) * bracket X = bracket X ^ η := fun X ↦ by
    rw [Real.rpow_sub_one (bracket_pos X).ne', div_mul_cancel₀ _ (bracket_pos X).ne']
  have hJc : ContDiff ℝ ∞ (fun X : Vel 3 ↦ bracket X ^ η) := contDiff_bracket_rpow η
  set Qf : Vel 3 → ℝ≥0∞ := fun X ↦ ∫⁻ V, ENNReal.ofReal (f X V ^ 2) with hQf
  have hQfm : Measurable Qf :=
    (ENNReal.measurable_ofReal.comp (hfS.continuous.pow 2).measurable).lintegral_prod_right'
  have hQem : ∀ j, Measurable (fun X ↦ ∫⁻ V, ENNReal.ofReal (pdX j f X V ^ 2)) := fun j ↦
    (ENNReal.measurable_ofReal.comp ((hpfS j).continuous.pow 2).measurable).lintegral_prod_right'
  have hQeint : ∀ j, ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * Qe j X < ⊤ := fun j ↦ by
    simp only [Qe, mul_add]
    have hm1 : Measurable fun X ↦ ENNReal.ofReal (bracket X ^ η) *
        ∫⁻ V, ENNReal.ofReal (pdX j f X V ^ 2) := (measurable_ofReal_bracket η).mul (hQem j)
    rw [lintegral_add_left hm1]
    exact ENNReal.add_lt_top.2 ⟨lint_YN (hpfR j), lint_YN hf⟩
  have hPW1m : Measurable PW1 := (continuous_PW Wt (m + 1) hWc).measurable
  have hPWmm : Measurable PWm := (continuous_PW Wt m hWc).measurable
  -- the integrability conditions of the integration by parts
  have ie3 : ∀ j, Integrable (fun X ↦ bracket X ^ η * dX (ê j) (Iv j) X) := alpha_term_ie3 Wt α rfl
      rfl Kb KV cφ C1 B' s hW g rfl rfl hJpos rfl rfl hIvc rfl rfl rfl hK3 hdIvb hJc hQeint hPW1m
  have hK1 : 0 ≤ 5 * KV * Kb * √(Iμ (N + 1)) := by positivity
  have ie3' : ∀ j, Integrable (fun X ↦ dX (ê j) (fun X ↦ bracket X ^ η) X * Iv j X) :=
      alpha_term_ie3' Wt α rfl rfl hKb0 hKV0 B' s hW g rfl hf rfl rfl hPW0 hJpos rfl rfl hIvc
      hIvb' hJm hJm' hJc hPWmm
  have ie3'' : ∀ j, Integrable (fun X ↦ bracket X ^ η * Iv j X / Wt.φ X) := alpha_term_ie3'' Wt α
      rfl rfl hKb0 hKV0 hcφ B' s hW g rfl hf rfl rfl hPW0 hJpos hφpos rfl rfl hIvc hφinv hIvb'
      hJc hPWmm hK1
  have hibp : ∀ j, ∫ X, bracket X ^ η * dX (ê j) (Iv j) X =
      -∫ X, dX (ê j) (fun X ↦ bracket X ^ η) X * Iv j X := fun j ↦
    ibp_w Wt hJc (hIvc j) (norm_single_le j) (ie3 j) (ie3' j) (ie3'' j)
  -- the boundary term
  have hBd : ∀ X : Vel 3, |∑ j, dX (ê j) (fun X ↦ bracket X ^ η) X * Iv j X| ≤ 3 * (|η| * (Ccs * (5
      * Kb))) * (bracket X ^ η * (√(PWm X) * √(Pg X))) := alpha_term_hBd Wt rfl rfl hCcs0 hcs hKb0
      hKb hB' hs g rfl hfS rfl hGS rfl rfl ha_le hlam hlamf rfl hIv hJm hJ1
  -- assembling
  have hb_eq : ∀ X, ∑ i, aC Wt W α i X * (Wt.φ X ^ m * dXL (lX α) (FMAux.wc (B'.microForcing s g) i)
      X) = -S1 X := alpha_term_hb_eq Wt α rfl hB' hs W hg hm rfl
  have hB0 : ∀ X, (∫ V, freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V * f X V) = Q1 X + R2 X :=
      alpha_term_hB0 Wt g rfl hFS rfl hGS rfl hR2int rfl hQ1int
  set Jd : Vel 3 → ℝ := fun X ↦ bracket X ^ η * (√(PWm X) * √(Pg X)) with hJd
  have iJd : Integrable Jd :=
    integrable_of_bd (P := PWm) (Qe := fun X ↦ ENNReal.ofReal (Pg X)) (C := 1)
      ((hJc.continuous.measurable.mul (hPWmm.sqrt.mul
        (measurable_DleLamSq Q Wt B' s m hg.1).sqrt)).aestronglyMeasurable) hPWmm hPW0
      (lint_PW_lt_top Wt m hW) (by
        simp_rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (bracket_pos _).le _)]
        exact lint_Lam_lt_top Q Wt B' hs m hg) zero_le_one fun X ↦ by
        rw [ENNReal.toReal_ofReal (hPg0 X), one_mul, abs_of_nonneg (mul_nonneg (hJpos X).le
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))]
  have iA : Integrable fun X ↦ bracket X ^ η * ∑ i, aC Wt W α i X * (Wt.φ X ^ m * dXL (lX α)
      (FMAux.wc (B'.microForcing s g) i) X) := alpha_term_iA Wt hQ α rfl hB' hs hW hg
  exact alpha_term_final4 Wt hm_def hN hCmc0 hCr0 hCcs0 hcs hKb0 hKk hs hW hg hfdef hfS hFS hGdef
    hGS hRS hPWm hPg hPW0 hPg0 hJpos ha_le hlam hlamf hS1 hP1 hTfΦ hTfG hP1eq he1 hTRb hR2 he2
    hR2int hH hHL hIv hIvc hdIv
      hpdXint hQ1 hQ1int hsumId hVG hIvb hPW1 hPW01 hpdG hQe hpfS hpfR hQefin rfl hK3 hdIvb
      hIvb' hJc hQf hQfm hQem hQeint hPW1m hPWmm ie3 hK1 ie3' ie3'' hibp hBd hb_eq hB0
      hJd iJd iA

end TopIBP

end Background

end KineticTheory.Implosion
