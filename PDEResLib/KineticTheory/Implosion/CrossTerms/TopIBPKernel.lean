import PDEResLib.KineticTheory.Implosion.CrossTerms.TopIBPCalc
import PDEResLib.KineticTheory.Implosion.CrossTerms.Moments

/-!
# Top-order cross terms: pointwise velocity bounds (BCGJVY Lemma 7.2, (7.11))

Part of the proof of `CrossAux.top_cross_ibp` (`CrossTerms/Main.lean`). For a multi-index `α`,
`|α| = m`, the coefficients `aᵢ = φ₁^m ∂^α cᵢ(W)` of the top part `G = Σᵢ aᵢ Φᵢ` of `D_{α,0}F_M(W)`:

* `TopIBP.mom_comm`: `|Σᵢ aᵢ φ₁^m ∂^α μᵢ(g) − ∫ V·∇_X(D_{α,0}g) Σᵢ aᵢΦᵢ| ≲ |a| ‖D^{≤m}g‖_Λ`
  ((3.14), (C.11); `mu_core`, `main_comm` at any weight `η`);
* `TopIBP.ft_rem_le`: the remainder `R = D_{α,0}F_M − G` has
  `|V·∇_X R| ≲ E_m(c)^{1/2} ⟨X⟩⁻¹(1 + |V| + C̄_s⟨V̊⟩)⟨V̊⟩^N M₁^{1/2}` ((7.11));
* `TopIBP.integrable_mul_and_abs_integral_mul_le`: Cauchy–Schwarz in `V` against `⟨V̊⟩^N M₁^{1/2}`.
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos continuous_bracket one_le_bracket)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

namespace TopIBP

open PhaseCalc CrossAux

local notation "ê" i => (EuclideanSpace.single i (1 : ℝ) : Vel 3)

/-! ### Velocity integrals -/

/-- If `f` belongs to the phase regularity class of spatial weight exponent `η`, then `∫⁻ V,
ENNReal.ofReal (f X V ^ 2)` is finite. -/
theorem l2_lt_top {η : ℝ} {f : PhaseFn} (hf : IsPhaseRegular η f) (X : Vel 3) :
    ∫⁻ V, ENNReal.ofReal (f X V ^ 2) < ⊤ := by
  obtain ⟨φ, hφ⟩ := hf.schwartzFn X
  obtain ⟨C, hC⟩ := φ.decay 0 0
  have hi : Integrable (fun V ↦ f X V * f X V) := by
    rw [← hφ]
    exact φ.integrable.bdd_mul φ.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by simpa using hC.2 v)
  have h2 : Integrable (fun V ↦ f X V ^ 2) := hi.congr
    (Filter.Eventually.of_forall fun V ↦ by ring)
  exact h2.lintegral_lt_top

/-- The Gaussian weight `⟨V̊⟩^N M₁^{1/2}`. -/
def wG (B' : Background) (s : ℝ) (N : ℕ) (X V : Vel 3) : ℝ :=
  bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V)

/-- `wG B' s N X V` is nonnegative. -/
theorem wG_nonneg (B' : Background) (s : ℝ) (N : ℕ) (X V : Vel 3) : 0 ≤ wG B' s N X V := by
  have := bracket_pos (B'.Vring s X V); unfold wG; positivity

/-- `wG B' s N X` is continuous. -/
theorem continuous_wG (B' : Background) (s : ℝ) (N : ℕ) (X : Vel 3) :
    Continuous (wG B' s N X) := by
  have : Continuous fun V ↦ B'.Vring s X V := FMAux.continuous_Vring_slice B' s X
  have hM : Continuous fun V ↦ √(B'.M1 s X V) := by
    unfold M1 maxwellian; fun_prop
  exact ((continuous_bracket.comp this).pow N).mul hM

/-- The constant `∫ ⟨w⟩^{2N} μ(w) dw`. -/
def Iμ (N : ℕ) : ℝ := (∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * N) * mu w)).toReal

/-- **Cauchy–Schwarz against the Gaussian weight**: if `|K| ≤ A ⟨V̊⟩^N M₁^{1/2}`, then `F K` is
integrable and `|∫ F K| ≤ A Iμ^{1/2} ‖F‖_{L²_V}`. -/
theorem integrable_mul_and_abs_integral_mul_le (B' : Background) (s : ℝ) (N : ℕ) (X : Vel 3)
    {F K : Vel 3 → ℝ}
    (hF : Continuous F) (hK : Continuous K) {A : ℝ} (hA : 0 ≤ A)
    (hKb : ∀ V, |K V| ≤ A * wG B' s N X V) (hL : ∫⁻ V, ENNReal.ofReal (F V ^ 2) < ⊤) :
    Integrable (fun V ↦ F V * K V) ∧ |∫ V, F V * K V| ≤
      A * √(Iμ N) * √(∫⁻ V, ENNReal.ofReal (F V ^ 2)).toReal := by
  have hIμ := FMAux.lintegral_bracket_pow_mu_lt_top N
  have hW : ∫⁻ V, ENNReal.ofReal (wG B' s N X V ^ 2) =
      ∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * N) * mu w) :=
    FMAux.lintegral_Vring_sqrtM1 B' s X N
  have hc1 : Continuous fun V ↦ F V ^ 2 := hF.pow 2
  have hc2 : Continuous fun V ↦ wG B' s N X V ^ 2 := (continuous_wG B' s N X).pow 2
  have key : ∫⁻ V, ‖F V * K V‖ₑ ≤ ENNReal.ofReal A *
      ((∫⁻ V, ENNReal.ofReal (F V ^ 2)) ^ (1 / 2 : ℝ) *
        (∫⁻ V, ENNReal.ofReal (wG B' s N X V ^ 2)) ^ (1 / 2 : ℝ)) := by
    calc ∫⁻ V, ‖F V * K V‖ₑ ≤ ∫⁻ V, ENNReal.ofReal A *
          (ENNReal.ofReal (F V ^ 2) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (wG B' s N X V ^ 2) ^ (1 / 2 : ℝ)) := by
          refine lintegral_mono fun V ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (sq_nonneg _) _),
            ← ENNReal.ofReal_mul hA, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
            Real.sqrt_sq_eq_abs, Real.sqrt_sq (wG_nonneg B' s N X V)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_mul]
          calc |F V| * |K V| ≤ |F V| * (A * wG B' s N X V) :=
                mul_le_mul_of_nonneg_left (hKb V) (abs_nonneg _)
            _ = _ := by ring
      _ = ENNReal.ofReal A * ∫⁻ V, ENNReal.ofReal (F V ^ 2) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (wG B' s N X V ^ 2) ^ (1 / 2 : ℝ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          gcongr
          exact ENNReal.lintegral_mul_norm_pow_le
            (ENNReal.measurable_ofReal.comp hc1.measurable).aemeasurable
            (ENNReal.measurable_ofReal.comp hc2.measurable).aemeasurable
            (by norm_num) (by norm_num) (by norm_num)
  rw [hW] at key
  set L := ∫⁻ V, ENNReal.ofReal (F V ^ 2)
  set I := ∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * N) * mu w)
  have hfin : ∫⁻ V, ‖F V * K V‖ₑ < ⊤ := key.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hL.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hIμ.ne)))
  refine ⟨⟨(hF.mul hK).aestronglyMeasurable, hfin⟩, ?_⟩
  have hL' : L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hL.ne).symm
  have hI' : I = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hIμ.ne).symm
  rw [hL', hI', ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← ENNReal.ofReal_mul hA, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at key
  have h2 : ENNReal.ofReal |∫ V, F V * K V| ≤ ENNReal.ofReal (A * (√L.toReal * √I.toReal)) :=
    calc ENNReal.ofReal |∫ V, F V * K V| = ‖∫ V, F V * K V‖ₑ :=
          (Real.eNorm_eq_ofReal_abs _).symm
      _ ≤ ∫⁻ V, ‖F V * K V‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ _ := key
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  refine h2.trans (le_of_eq ?_)
  simp only [Iμ, I]; ring

/-! ### Uniform velocity bounds -/

/-- `|V| ≲ ⟨V̊⟩` for `s ≥ 0`. -/
theorem norm_V_le' : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X V,
    ‖V‖ ≤ K * bracket (B'.Vring s X V) := by
  obtain ⟨KV, hKV, hV⟩ := SpAux.norm_V_le B
  obtain ⟨c, Kc, hc, hKc, hb⟩ := SpAux.Cs_bounds B
  refine ⟨KV * Kc, by positivity, fun B' hB' s hs X V ↦ (hV B' hB' s X V).trans ?_⟩
  have := (hb B' hB' s X).2 hs
  have := bracket_pos (B'.Vring s X V)
  calc KV * B'.Cs s X * bracket (B'.Vring s X V) ≤ KV * Kc * bracket (B'.Vring s X V) := by gcongr
    _ = _ := rfl

/-- `(1 + |V|) ⟨V̊⟩^N M₁^{1/2} ≤ ⟨X⟩ · kerW`. -/
theorem wG_le_kerW (B' : Background) (s : ℝ) (N : ℕ) (X V : Vel 3) :
    (1 + ‖V‖) * wG B' s N X V ≤ bracket X * kerW B' s N X V := by
  have hJ := bracket_pos X
  have hw := wG_nonneg B' s N X V
  have hC := B'.Cs_pos s X
  have hj := bracket_pos (B'.Vring s X V)
  unfold kerW
  have e : bracket X * ((bracket X)⁻¹ * (1 + ‖V‖ + B'.Cs s X * bracket (B'.Vring s X V)) *
      bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V)) =
      (1 + ‖V‖ + B'.Cs s X * bracket (B'.Vring s X V)) * wG B' s N X V := by
    unfold wG; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hw

/-- Gaussian bounds on `D_{t,0}Φᵢ`, `|t| ≤ n`, with a common exponent. -/
theorem basis_le (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (i : Fin 5)
    (t : MI), t.abs ≤ n → ∀ X V, |B'.Dab Wt s t 0 (B'.basis i s) X V| ≤
      K * wG B' s (2 * (n + 2)) X V := by
  have hb := fun p : Fin 5 × (MI × MI) ↦ FMAux.Dab_basis_le B Wt p.1 p.2.1 0
  choose K hK0 hK using hb
  set S := ∑ p ∈ (Finset.univ : Finset (Fin 5)) ×ˢ miPairs n, K p
  refine ⟨S, Finset.sum_nonneg fun p _ ↦ hK0 p, fun B' hB' s hs i t ht X V ↦ ?_⟩
  have hmem : (i, (t, (0 : MI))) ∈ (Finset.univ : Finset (Fin 5)) ×ˢ miPairs n := by
    simp [mem_miPairs, FMAux.miabs_zero, ht]
  have h := hK (i, (t, 0)) B' hB' s hs X V
  simp only [FMAux.miabs_zero, add_zero] at h
  refine h.trans ?_
  have hKS : K (i, (t, 0)) ≤ S := Finset.single_le_sum (f := K) (fun p _ ↦ hK0 p) hmem
  have hw : bracket (B'.Vring s X V) ^ (2 * (t.abs + 2)) * √(B'.M1 s X V) ≤
      wG B' s (2 * (n + 2)) X V := by
    unfold wG; gcongr; exact one_le_bracket _
  calc K (i, (t, 0)) * bracket (B'.Vring s X V) ^ (2 * (t.abs + 2)) * √(B'.M1 s X V)
      = K (i, (t, 0)) * (bracket (B'.Vring s X V) ^ (2 * (t.abs + 2)) * √(B'.M1 s X V)) := by ring
    _ ≤ S * wG B' s (2 * (n + 2)) X V := mul_le_mul hKS hw (by
        have := bracket_pos (B'.Vring s X V); positivity) ((hK0 _).trans hKS)

/-! ### The free transport of products -/

/-- If `w` is differentiable and `h` is jointly smooth, then `freeTransport (fun Y W ↦ w Y * h Y W)
X V` equals `fderiv ℝ w X V * h X V + w X * freeTransport h X V`. -/
theorem ft_mulX {w : Vel 3 → ℝ} (hw : Differentiable ℝ w) {h : PhaseFn} (hh : Sm h) (X V : Vel 3) :
    freeTransport (fun Y W ↦ w Y * h Y W) X V =
      fderiv ℝ w X V * h X V + w X * freeTransport h X V := by
  have hhW : DifferentiableAt ℝ (fun Y ↦ h Y V) X :=
    ((FMAux.contDiff_sliceX hh V).differentiable (by simp)) X
  unfold freeTransport
  rw [fderiv_fun_mul (hw X) hhW]
  simp [smul_eq_mul]; ring

/-- If `∀ i, Sm (F i)`, then `freeTransport (fun Y W ↦ ∑ i ∈ S, F i Y W) X V` expands as the sum
`∑ i ∈ S, freeTransport (F i) X V`. -/
theorem ft_finsum {ι : Type*} (S : Finset ι) {F : ι → PhaseFn} (hF : ∀ i, Sm (F i))
    (X V : Vel 3) :
    freeTransport (fun Y W ↦ ∑ i ∈ S, F i Y W) X V = ∑ i ∈ S, freeTransport (F i) X V := by
  unfold freeTransport
  rw [fderiv_fun_sum fun i _ ↦ ((FMAux.contDiff_sliceX (hF i) V).differentiable (by simp)) X]
  simp

/-- If `F` is jointly smooth and `G` is jointly smooth, then `freeTransport (fun Y W ↦ F Y W - G
Y W) X V` equals `freeTransport F X V - freeTransport G X V`. -/
theorem ft_sub {F G : PhaseFn} (hF : Sm F) (hG : Sm G) (X V : Vel 3) :
    freeTransport (fun Y W ↦ F Y W - G Y W) X V = freeTransport F X V - freeTransport G X V := by
  unfold freeTransport
  rw [fderiv_fun_sub (((FMAux.contDiff_sliceX hF V).differentiable (by simp)) X)
    (((FMAux.contDiff_sliceX hG V).differentiable (by simp)) X)]
  rfl

/-- The absolute value of `fderiv ℝ w X V` is bounded above by `‖V‖ * ∑ l : Fin 3, |dX (ê l) w
X|`. -/
theorem abs_fderiv_le {w : Vel 3 → ℝ} (X V : Vel 3) :
    |fderiv ℝ w X V| ≤ ‖V‖ * ∑ l : Fin 3, |dX (ê l) w X| := by
  conv_lhs => rw [Background.vec_eq_sum V, map_sum]
  simp only [map_smul, smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le V l

/-- `|∂ₗ(φ₁^L ∂^t c)| ≤ φ₁⁻¹ (L C₁ + 1) E_m(c)^{1/2}` for `L = |t| < m`. -/
theorem abs_dX_coef_le {C1 : ℝ} (hC1 : 0 ≤ C1) (hφ1 : ∀ X, ‖fderiv ℝ Wt.φ X‖ ≤ C1)
    {c : Vel 3 → ℝ} (hc : ContDiff ℝ ∞ c) (t : List (Fin 3)) {m : ℕ} (htm : t.length < m)
    (l : Fin 3) (X : Vel 3) :
    |dX (ê l) (fun Y ↦ Wt.φ Y ^ t.length * dXL t c Y) X| ≤
      (Wt.φ X)⁻¹ * ((m * C1 + 1) * √(FMAux.En Wt m c X)) := by
  have hφ := WEAux.phi_pos Wt X
  have hd : |dX (ê l) Wt.φ X| ≤ C1 := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ Wt.φ X).le_opNorm _).trans
      ((mul_le_mul (hφ1 X) (norm_single_le l) (norm_nonneg _) hC1).trans (by simp))
  rw [WEAux.dX_mul ((Wt.contDiff.pow _).differentiable (by simp)) ((contDiff_dXL hc
    t).differentiable (by simp)), WEAux.dX_pow (Wt.contDiff.differentiable (by simp)),
    dXL_cons']
  have e1 := abs_phi_dXL_le_sqrt_En Wt c X (l := t) (m := m) htm.le
  have e2 := abs_phi_dXL_le_sqrt_En Wt c X (l := l :: t) (m := m) (by simp; omega)
  simp only [List.length_cons] at e2
  set E := √(FMAux.En Wt m c X)
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have k1 : (t.length : ℝ) * Wt.φ X ^ (t.length - 1) * dX (ê l) Wt.φ X * dXL t c X =
      (Wt.φ X)⁻¹ * (t.length * dX (ê l) Wt.φ X * (Wt.φ X ^ t.length * dXL t c X)) := by
    rcases Nat.eq_zero_or_pos t.length with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨L, hL⟩ : ∃ L, t.length = L + 1 := ⟨t.length - 1, by omega⟩
      rw [hL, Nat.add_sub_cancel, pow_succ]; push_cast; field_simp
  have k2 : Wt.φ X ^ t.length * dXL (l :: t) c X =
      (Wt.φ X)⁻¹ * (Wt.φ X ^ (t.length + 1) * dXL (l :: t) c X) := by
    rw [pow_succ]; field_simp
  rw [show (t.length : ℝ) * Wt.φ X ^ (t.length - 1) * dX (ê l) Wt.φ X * dXL t c X +
      Wt.φ X ^ t.length * dXL (l :: t) c X =
      (↑t.length * Wt.φ X ^ (t.length - 1) * dX (ê l) Wt.φ X) * dXL t c X +
      Wt.φ X ^ t.length * dXL (l :: t) c X by ring, k1, k2, ← mul_add, abs_mul,
    abs_of_pos (inv_pos.2 hφ)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hφ).le
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hm : (t.length : ℝ) ≤ m := by exact_mod_cast htm.le
  calc ↑t.length * |dX (ê l) Wt.φ X| * |Wt.φ X ^ t.length * dXL t c X| +
        |Wt.φ X ^ (t.length + 1) * dXL (l :: t) c X| ≤ m * C1 * E + E := by
        gcongr
    _ = _ := by ring


/-- `|V·∇_X D_{β,0}Φᵢ| ≲ φ₁⁻¹ |V| ⟨V̊⟩^N M₁^{1/2}` for `|β| + 1 ≤ n`. -/
theorem ft_basis_le (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (i : Fin 5)
    (β : MI), β.abs + 1 ≤ n → ∀ X V, |freeTransport (B'.Dab Wt s β 0 (B'.basis i s)) X V| ≤
      (Wt.φ X)⁻¹ * ‖V‖ * (K * wG B' s (2 * (n + 2)) X V) := by
  obtain ⟨Kb, hKb0, hKb⟩ := basis_le B Wt n
  obtain ⟨cφ, Cφ, C1, hcφ, hC1, hφ⟩ := SpAux.phi_bounds Wt
  refine ⟨Kb * (3 + n * C1), by positivity, fun B' hB' s hs i β hβ X V ↦ ?_⟩
  have hΦ := FMAux.sm_basis B' i s
  have hφX := WEAux.phi_pos Wt X
  set w := wG B' s (2 * (n + 2)) X V
  have hw : 0 ≤ w := wG_nonneg _ _ _ _ _
  rw [CrossAux.ft_Dab Wt B' s hΦ β X V]
  simp only [CrossAux.Dab_pdX Wt B' s hΦ]
  have h1 : ∀ k : Fin 3, |V k * ((Wt.φ X)⁻¹ * B'.Dab Wt s (β + Pi.single k 1) 0
      (B'.basis i s) X V)| ≤ (Wt.φ X)⁻¹ * ‖V‖ * (Kb * w) := by
    intro k
    have hk := hKb B' hB' s hs i (β + Pi.single k 1) (by rw [abs_add_single]; omega) X V
    have hVk : |V k| ≤ ‖V‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le V k
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hφX)]
    calc |V k| * ((Wt.φ X)⁻¹ * |B'.Dab Wt s (β + Pi.single k 1) 0 (B'.basis i s) X V|)
        ≤ ‖V‖ * ((Wt.φ X)⁻¹ * (Kb * w)) := by gcongr
      _ = _ := by ring
  have h2 : |B'.Dab Wt s β 0 (B'.basis i s) X V * (↑β.abs * (Wt.φ X)⁻¹ * fderiv ℝ Wt.φ X V)| ≤
      (Wt.φ X)⁻¹ * ‖V‖ * (Kb * w) * (n * C1) := by
    have hb := hKb B' hB' s hs i β (by omega) X V
    have hd : |fderiv ℝ Wt.φ X V| ≤ C1 * ‖V‖ := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ Wt.φ X).le_opNorm V).trans
        (mul_le_mul_of_nonneg_right (hφ X).2.2 (norm_nonneg _))
    have hβn : (β.abs : ℝ) ≤ n := by exact_mod_cast (by omega : β.abs ≤ n)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) β.abs),
      abs_of_pos (inv_pos.2 hφX)]
    calc |B'.Dab Wt s β 0 (B'.basis i s) X V| * (↑β.abs * (Wt.φ X)⁻¹ * |fderiv ℝ Wt.φ X V|)
        ≤ (Kb * w) * (n * (Wt.φ X)⁻¹ * (C1 * ‖V‖)) := by gcongr
      _ = _ := by ring
  calc |∑ k : Fin 3, V k * ((Wt.φ X)⁻¹ * B'.Dab Wt s (β + Pi.single k 1) 0 (B'.basis i s) X V) +
        B'.Dab Wt s β 0 (B'.basis i s) X V * (↑β.abs * (Wt.φ X)⁻¹ * fderiv ℝ Wt.φ X V)|
      ≤ ∑ _k : Fin 3, (Wt.φ X)⁻¹ * ‖V‖ * (Kb * w) + (Wt.φ X)⁻¹ * ‖V‖ * (Kb * w) * (n * C1) :=
        (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ ↦ h1 k)) h2)
    _ = _ := by simp; ring

/-! ### The top part `G = Σᵢ aᵢΦᵢ` of `D_{α,0}F_M` and the remainder -/

/-- `aᵢ = φ₁^{|α|} ∂^α cᵢ(W)`. -/
def aC (W : MacroField) (α : MI) (i : Fin 5) (X : Vel 3) : ℝ :=
  Wt.φ X ^ α.abs * dXL (lX α) (FMAux.wc W i) X

/-- `G = Σᵢ aᵢ Φᵢ`. -/
def Gt (B' : Background) (s : ℝ) (W : MacroField) (α : MI) (X V : Vel 3) : ℝ :=
  ∑ i, aC Wt W α i X * B'.basis i s X V

/-- If `W` is smooth, then `aC Wt W α i` is smooth. -/
theorem contDiff_aC {W : MacroField} (hW : ContDiff ℝ ∞ W) (α : MI) (i : Fin 5) :
    ContDiff ℝ ∞ (aC Wt W α i) :=
  (Wt.contDiff.pow _).mul (contDiff_dXL (FMAux.contDiff_wc hW i) _)

/-- If `W` is smooth, then `Gt Wt B' s W α` is jointly smooth. -/
theorem sm_Gt (B' : Background) (s : ℝ) {W : MacroField} (hW : ContDiff ℝ ∞ W) (α : MI) :
    Sm (Gt Wt B' s W α) := by
  change ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 ↦ ∑ i, aC Wt W α i p.1 * B'.basis i s p.1 p.2)
  exact ContDiff.sum fun i _ ↦ ((contDiff_aC Wt hW α i).comp contDiff_fst).mul
    (FMAux.sm_basis B' i s)

/-- The remainder `D_{α,0}F_M − G` as a sum over the splittings of `lX α`. -/
theorem rem_eq (B' : Background) (s : ℝ) {W : MacroField} (hW : ContDiff ℝ ∞ W) (α : MI) :
    (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V - Gt Wt B' s W α X V) = fun X V ↦
      ∑ i : Fin 5, ∑ j : Fin (partsNR (lX α)).length,
        (Wt.φ X ^ ((partsNR (lX α))[j.val]).1.length *
          dXL ((partsNR (lX α))[j.val]).1 (FMAux.wc W i) X) *
        B'.Dab Wt s (cnt ((partsNR (lX α))[j.val]).2) 0 (B'.basis i s) X V := by
  funext X V
  have hS : ∀ i, Sm (mulX (FMAux.wc W i) (B'.basis i s)) := fun i ↦
    (FMAux.sm_basis B' i s).mulX (FMAux.contDiff_wc hW i)
  rw [FMAux.FM_eq_mulX, FMAux.Dab_finsum B' Wt s Finset.univ hS α 0 X V, Gt,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FMAux.Dab_mulX_eq B' Wt s (FMAux.contDiff_wc hW i) (FMAux.sm_basis B' i s) α 0 X V,
    FMAux.Dab_zero]
  simp only [aC]; ring

/-- **(7.11), pointwise**: `|V·∇_X(D_{α,0}F_M − G)| ≲ E_m(c)^{1/2} · kerW`, `m = |α|`. -/
theorem ft_rem_le (α : MI) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
    ∀ W : MacroField, ContDiff ℝ ∞ W → ∀ X V,
      |freeTransport (fun X V ↦ B'.Dab Wt s α 0 (B'.FM s W) X V - Gt Wt B' s W α X V) X V| ≤
        C * √(∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X) *
          kerW B' s (2 * (α.abs + 1 + 2)) X V := by
  set m := α.abs with hm
  obtain ⟨Kb, hKb0, hKb⟩ := basis_le B Wt (m + 1)
  obtain ⟨Kf, hKf0, hKf⟩ := ft_basis_le B Wt (m + 1)
  obtain ⟨cφ, Cφ, C1, hcφ, hC1, hφ⟩ := SpAux.phi_bounds Wt
  set A := cφ⁻¹ * (3 * (m * C1 + 1) * Kb + Kf)
  refine ⟨5 * 2 ^ m * A, by positivity, fun B' hB' s hs W hW X V ↦ ?_⟩
  set N := 2 * (m + 1 + 2)
  set P := partsNR (lX α)
  set E := √(∑ i, FMAux.En Wt m (FMAux.wc W i) X)
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hφX := WEAux.phi_pos Wt X
  have hJ := bracket_pos X
  have hk := kerW_nonneg B' s N X V
  have hEi : ∀ i, √(FMAux.En Wt m (FMAux.wc W i) X) ≤ E := fun i ↦ Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun i ↦ FMAux.En Wt m (FMAux.wc W i) X)
      (fun i _ ↦ FMAux.En_nonneg _ _ _ _) (Finset.mem_univ i))
  have hβc : ∀ (i : Fin 5) (t : List (Fin 3)),
      ContDiff ℝ ∞ (fun Y ↦ Wt.φ Y ^ t.length * dXL t (FMAux.wc W i) Y) := fun i t ↦
    (Wt.contDiff.pow _).mul (contDiff_dXL (FMAux.contDiff_wc hW i) t)
  have hΨ : ∀ (i : Fin 5) (t : MI), Sm (B'.Dab Wt s t 0 (B'.basis i s)) := fun i t ↦
    SpAux.contDiff_Dab B' Wt s t 0 (FMAux.sm_basis B' i s)
  have hterm : ∀ (i : Fin 5) (j : Fin P.length),
      |freeTransport (fun Y W' ↦
      (Wt.φ Y ^ (P[j.val]).1.length * dXL (P[j.val]).1 (FMAux.wc W i) Y) *
        B'.Dab Wt s (cnt (P[j.val]).2) 0 (B'.basis i s) Y W') X V| ≤ A * E * kerW B' s N X V := by
    intro i j
    obtain ⟨-, h2, h3⟩ := partsNR_spec (lX α) _ (List.getElem_mem j.isLt)
    rw [length_lX] at h3
    have hab := congrArg MI.abs h2
    rw [miabs_add, miabs_cnt, miabs_cnt, cnt_lX] at hab
    set t := (P[j.val]).1
    set β := cnt (P[j.val]).2
    have hβ : β.abs + 1 ≤ m + 1 := by simp only [β]; rw [miabs_cnt]; omega
    rw [ft_mulX ((hβc i t).differentiable (by simp)) (hΨ i β)]
    have e1 : |fderiv ℝ (fun Y ↦ Wt.φ Y ^ t.length * dXL t (FMAux.wc W i) Y) X V| ≤
        ‖V‖ * (3 * ((Wt.φ X)⁻¹ * ((m * C1 + 1) * E))) := by
      refine (abs_fderiv_le X V).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      calc ∑ l : Fin 3, |dX (ê l) (fun Y ↦ Wt.φ Y ^ t.length * dXL t (FMAux.wc W i) Y) X|
          ≤ ∑ _l : Fin 3, (Wt.φ X)⁻¹ * ((m * C1 + 1) * E) := by
            refine Finset.sum_le_sum fun l _ ↦ (abs_dX_coef_le Wt hC1 (fun X ↦ (hφ X).2.2)
              (FMAux.contDiff_wc hW i) t h3 l X).trans ?_
            gcongr; exact hEi i
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have e2 : |B'.Dab Wt s β 0 (B'.basis i s) X V| ≤ Kb * wG B' s N X V :=
      hKb B' hB' s hs i β (by omega) X V
    have e3 : |Wt.φ X ^ t.length * dXL t (FMAux.wc W i) X| ≤ E :=
      (abs_phi_dXL_le_sqrt_En Wt _ X (m := m) h3.le).trans (hEi i)
    have e4 := hKf B' hB' s hs i β hβ X V
    have hw := wG_nonneg B' s N X V
    have hker := wG_le_kerW B' s N X V
    have hφi : (Wt.φ X)⁻¹ ≤ cφ⁻¹ * (bracket X)⁻¹ := by
      rw [← mul_inv]; exact inv_anti₀ (by positivity) (hφ X).1
    have hVw : ‖V‖ * wG B' s N X V ≤ bracket X * kerW B' s N X V := by
      have := norm_nonneg V; nlinarith
    calc |fderiv ℝ (fun Y ↦ Wt.φ Y ^ t.length * dXL t (FMAux.wc W i) Y) X V *
          B'.Dab Wt s β 0 (B'.basis i s) X V +
          Wt.φ X ^ t.length * dXL t (FMAux.wc W i) X *
            freeTransport (B'.Dab Wt s β 0 (B'.basis i s)) X V|
        ≤ ‖V‖ * (3 * ((Wt.φ X)⁻¹ * ((m * C1 + 1) * E))) * (Kb * wG B' s N X V) +
          E * ((Wt.φ X)⁻¹ * ‖V‖ * (Kf * wG B' s N X V)) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
          · exact mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
          · exact mul_le_mul e3 e4 (abs_nonneg _) hE
      _ = (Wt.φ X)⁻¹ * (‖V‖ * wG B' s N X V) * ((3 * (m * C1 + 1) * Kb + Kf) * E) := by ring
      _ ≤ (cφ⁻¹ * (bracket X)⁻¹) * (bracket X * kerW B' s N X V) *
          ((3 * (m * C1 + 1) * Kb + Kf) * E) := by gcongr
      _ = A * E * kerW B' s N X V := by simp only [A]; field_simp
  have hsm : ∀ i, Sm (fun Y W' ↦ ∑ j : Fin P.length,
      (Wt.φ Y ^ (P[j.val]).1.length * dXL (P[j.val]).1 (FMAux.wc W i) Y) *
        B'.Dab Wt s (cnt (P[j.val]).2) 0 (B'.basis i s) Y W') := fun i ↦ by
    change ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 ↦ ∑ j : Fin P.length,
      (Wt.φ p.1 ^ (P[j.val]).1.length * dXL (P[j.val]).1 (FMAux.wc W i) p.1) *
        B'.Dab Wt s (cnt (P[j.val]).2) 0 (B'.basis i s) p.1 p.2)
    exact ContDiff.sum fun j _ ↦ ((hβc i _).comp contDiff_fst).mul (hΨ i _)
  rw [rem_eq Wt B' s hW α, ft_finsum _ hsm]
  have hP : (P.length : ℝ) ≤ 2 ^ m := by
    have := CrossAux.parts_card (lX α); rwa [length_lX] at this
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin 5, |freeTransport (fun Y W' ↦ ∑ j : Fin P.length,
        (Wt.φ Y ^ (P[j.val]).1.length * dXL (P[j.val]).1 (FMAux.wc W i) Y) *
          B'.Dab Wt s (cnt (P[j.val]).2) 0 (B'.basis i s) Y W') X V|
      ≤ ∑ _i : Fin 5, ∑ _j : Fin P.length, A * E * kerW B' s N X V := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [ft_finsum (F := fun (j : Fin P.length) Y W' ↦
          (Wt.φ Y ^ (P[j.val]).1.length * dXL (P[j.val]).1 (FMAux.wc W i) Y) *
            B'.Dab Wt s (cnt (P[j.val]).2) 0 (B'.basis i s) Y W') _
          (fun j ↦ (hΨ i (cnt (P[j.val]).2)).mulX (hβc i (P[j.val]).1))]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm i j)
    _ = 5 * P.length * (A * E * kerW B' s N X V) := by simp [Finset.sum_const]; ring
    _ ≤ 5 * 2 ^ m * (A * E * kerW B' s N X V) := by
        have : 0 ≤ A * E * kerW B' s N X V := by positivity
        gcongr
    _ = _ := by ring

/-! ### Lemma 7.2 at a general weight -/

/-- **(3.14) differentiated and (C.11)** (as `CrossAux.moment_comm`, at any weight `η` and with the
`Λ`-norm): `|φ₁^m ∂^α μᵢ − ∫ V·∇_X(D_{α,0}g) Φᵢ| ≲ ‖D^{≤m}g‖_Λ`. -/
theorem mom_comm (hQ : TransportAdmissible Q B.r) (α : MI) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (η : ℝ) (g : PhaseFn), IsPhaseRegular η g →
      ∀ (i : Fin 5) X,
      Integrable (fun V ↦ freeTransport (B'.Dab Wt s α 0 g) X V * B'.basis i s X V) ∧
      |Wt.φ X ^ α.abs * dXL (lX α) (CrossAux.muMom B' s g i) X -
          ∫ V, freeTransport (B'.Dab Wt s α 0 g) X V * B'.basis i s X V| ≤
        C * √(B'.DleLamSq Q Wt s α.abs g X) := by
  obtain ⟨Cc, hCc0, hcore⟩ := CrossAux.mu_core B Q Wt hQ (lX α)
  obtain ⟨Cm, hCm0, hmain⟩ := CrossAux.main_comm B Q Wt hQ α
  refine ⟨Cc + Cm, by positivity, fun B' hB' s hs η g hg i X ↦ ?_⟩
  refine ⟨(hmain B' hB' s hs η g hg i X).1, ?_⟩
  have h1 := hcore B' hB' s hs η g hg i X
  have h2 := (hmain B' hB' s hs η g hg i X).2
  rw [length_lX, cnt_lX] at h1
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith

end TopIBP

end Background

end KineticTheory.Implosion
