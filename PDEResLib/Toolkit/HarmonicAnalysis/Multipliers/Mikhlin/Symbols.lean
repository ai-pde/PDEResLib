import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Symbols.SymbolClassZero
import PDEResLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.BesselSymbol

/-!
# Mikhlin symbols built from the Bessel weight `(1 + ‖ξ‖²)^{σ/2}`

We show that the following smooth symbols are symbols of order `0` in pde_ai's sense
(`SymbolClassZero.IsSymbolZero N A m`: `‖ξ‖^j ‖D^j m(ξ)‖ ≤ A_j`, `j ≤ N`), for every `N`:

* `isSymbolZero_bessel_neg` — the negative Bessel weight `(1 + ‖ξ‖²)^{−t/2}`, `t ≥ 0`;
* `isSymbolZero_inner_mul_bessel` — the derivative symbol divided by the Bessel weight,
  `⟪ξ, v⟫ (1 + ‖ξ‖²)^{−1/2}`.

They also have temperate growth (`hasTemperateGrowth_bessel_neg`, …), so they are Fourier
multipliers on `𝓢'` in Mathlib's sense, and the Mikhlin theorem
(`Mikhlin.exists_eLpNorm_fourierInv_mul_fourier_le`) applies to them.

## Method

`isSymbolZero_of_dilation` is a general criterion. Let `a` be smooth, and suppose the dilates
`η ↦ a(R η)`, `R ≥ 1`, have derivatives bounded on the unit sphere uniformly in `R`. Then `a` is a
symbol of order `0`. Near the origin we use compactness of the unit ball. For `‖ξ‖ ≥ 1` we take
`R = ‖ξ‖`, `η = ξ / R`; then `D^j a(ξ) = R^{−j} D^j[a(R ·)](η)` gives `‖ξ‖^j ‖D^j a(ξ)‖ ≤ B`.

For the two symbols, the dilates are products of the family `(ε + ‖η‖²)^{σ/2}` with
`ε = R^{−2} ∈ (0, 1]`, times bounded constants and the linear map `⟪·, v⟫`.
pde_ai already has uniform-in-`ε` derivative bounds for this family on `1 ≤ ‖η‖ ≤ 4`, proved by
Faà di Bruno and compactness (`Besov.Cutoff.exists_bound_iteratedFDeriv_rpowSymbol`).
-/

open SymbolClassZero Set Besov.Cutoff
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Mikhlin

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The dilation criterion -/

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- **Dilation criterion.** A smooth function whose dilates `η ↦ a(Rη)`, `R ≥ 1`, have derivatives
up to order `N` bounded on the unit sphere uniformly in `R` is a symbol of order `0`. -/
theorem isSymbolZero_of_dilation [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : V → ℂ} (ha : ContDiff ℝ ∞ a) (N : ℕ)
    (hdil : ∀ j ≤ N, ∃ B, ∀ R : ℝ, 1 ≤ R → ∀ η : V, ‖η‖ = 1 →
      ‖iteratedFDeriv ℝ j (fun η ↦ a (R • η)) η‖ ≤ B) :
    ∃ A : ℕ → ℝ, IsSymbolZero N A a := by
  obtain ⟨B, hB⟩ := Besov.exists_bound_forall_le
    (P := fun j C ↦ j ≤ N → ∀ R : ℝ, 1 ≤ R → ∀ η : V, ‖η‖ = 1 →
      ‖iteratedFDeriv ℝ j (fun η ↦ a (R • η)) η‖ ≤ C)
    (fun j C C' hle hP hj R hR η hη ↦ (hP hj R hR η hη).trans hle)
    (fun j ↦ by
      by_cases hj : j ≤ N
      · obtain ⟨B, hB⟩ := hdil j hj
        exact ⟨B, fun _ ↦ hB⟩
      · exact ⟨0, fun h ↦ absurd h hj⟩) N
  obtain ⟨M, hM⟩ := Besov.exists_bound_forall_le
    (P := fun j C ↦ ∀ w ∈ Metric.closedBall (0 : V) 1, ‖iteratedFDeriv ℝ j a w‖ ≤ C)
    (fun j C C' hle hP w hw ↦ (hP w hw).trans hle)
    (fun j ↦ (isCompact_closedBall (0 : V) 1).exists_bound_of_continuousOn
      (ha.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn) N
  refine ⟨fun _ ↦ max B M, (ha.of_le (by exact_mod_cast le_top)).contDiffOn, ?_⟩
  intro j hj w hw
  rw [iteratedFDerivWithin_of_isOpen j isOpen_compl_singleton (mem_punctured hw)]
  rcases le_or_gt ‖w‖ 1 with hw1 | hw1
  · have hp : ‖w‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg w) hw1
    calc ‖w‖ ^ j * ‖iteratedFDeriv ℝ j a w‖ ≤ 1 * ‖iteratedFDeriv ℝ j a w‖ :=
          mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ ≤ M := by rw [one_mul]; exact hM j hj w (mem_closedBall_zero_iff.mpr hw1)
      _ ≤ max B M := le_max_right _ _
  · set R := ‖w‖ with hRdef
    have hR0 : 0 < R := by linarith
    set g : V → ℂ := fun η ↦ a (R • η) with hg
    have hgc : ContDiff ℝ ∞ g := ha.comp (contDiff_const_smul R)
    set L : V →L[ℝ] V := R⁻¹ • ContinuousLinearMap.id ℝ V with hL
    have hLn : ‖L‖ ≤ R⁻¹ := by
      rw [hL, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hR0.le) ContinuousLinearMap.norm_id_le
    have hfun : a = g ∘ L := by
      funext x
      simp [hg, hL, smul_smul, mul_inv_cancel₀ hR0.ne']
    have hη : ‖L w‖ = 1 := by
      simp only [hL, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR0.le)]
      rw [← hRdef, inv_mul_cancel₀ hR0.ne']
    have hD : iteratedFDeriv ℝ j a w =
        (iteratedFDeriv ℝ j g (L w)).compContinuousLinearMap fun _ ↦ L := by
      conv_lhs => rw [hfun]
      exact L.iteratedFDeriv_comp_right hgc w (by exact_mod_cast le_top)
    have hgb : ‖iteratedFDeriv ℝ j g (L w)‖ ≤ B := hB j hj hj R hw1.le _ hη
    have hB0 : 0 ≤ B := (norm_nonneg _).trans hgb
    calc ‖w‖ ^ j * ‖iteratedFDeriv ℝ j a w‖
        ≤ R ^ j * (‖iteratedFDeriv ℝ j g (L w)‖ * ∏ _ : Fin j, ‖L‖) := by
          rw [hD]
          exact mul_le_mul_of_nonneg_left
            (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (by positivity)
      _ ≤ R ^ j * (B * R⁻¹ ^ j) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          gcongr
      _ = B := by
          rw [inv_pow, mul_comm B, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR0.ne'), one_mul]
      _ ≤ max B M := le_max_left _ _

/-! ### Two bound lemmas -/

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
/-- Leibniz bound for a product with uniformly bounded derivatives. -/
theorem norm_iteratedFDeriv_mul_le_of_bounds [NormedSpace ℝ V] {f g : V → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (j : ℕ) (η : V) {Cf Cg : ℝ}
    (hCf : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f η‖ ≤ Cf)
    (hCg : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g η‖ ≤ Cg) :
    ‖iteratedFDeriv ℝ j (fun x ↦ f x * g x) η‖ ≤ 2 ^ j * Cf * Cg := by
  have hCf0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf 0 (Nat.zero_le _))
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0 (Nat.zero_le _))
  refine (norm_iteratedFDeriv_mul_le hf hg η (by exact_mod_cast le_top)).trans ?_
  calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f η‖ *
        ‖iteratedFDeriv ℝ (j - i) g η‖
      ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cf * Cg := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        gcongr
        · exact hCf i hi'
        · exact hCg (j - i) (Nat.sub_le _ _)
    _ = 2 ^ j * Cf * Cg := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose j

/-- The family `(ε + ‖η‖²)^{σ/2}`, `0 < ε ≤ 1`, has derivatives up to order `n` bounded on the
unit sphere uniformly in `ε` (pde_ai's `Besov.Cutoff.exists_bound_iteratedFDeriv_rpowSymbol`). -/
theorem exists_bound_rpowSymbol_sphere (σ : ℝ) (n : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ i ≤ n, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ η : V, ‖η‖ = 1 →
      ‖iteratedFDeriv ℝ i (rpowSymbol σ ε) η‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_iteratedFDeriv_rpowSymbol (V := V) σ n
  exact ⟨B, hB0, fun i hi ε hε0 hε1 η hη ↦ hB i hi ε hε0 hε1 η (by rw [hη])
    (by rw [hη]; norm_num)⟩

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
/-- Dilation identity `(1 + ‖Rη‖²)^{σ/2} = R^σ (R^{−2} + ‖η‖²)^{σ/2}`. -/
theorem one_add_norm_smul_sq_rpow [NormedSpace ℝ V] (σ : ℝ) {R : ℝ} (hR : 0 < R) (η : V) :
    (1 + ‖R • η‖ ^ 2) ^ (σ / 2) = R ^ σ * ((R ^ 2)⁻¹ + ‖η‖ ^ 2) ^ (σ / 2) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have h1 : 1 + ‖R • η‖ ^ 2 = R ^ 2 * ((R ^ 2)⁻¹ + ‖η‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, mul_add, mul_inv_cancel₀ hR2.ne', mul_pow]
  rw [h1, Real.mul_rpow hR2.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
  congr 2
  push_cast
  ring

omit [FiniteDimensional ℝ V] in
/-- The regularized power symbol is smooth. -/
theorem contDiff_rpowSymbol' (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (rpowSymbol (V := V) σ ε) :=
  contDiff_rpowSymbol σ hε

/-! ### (a) The negative Bessel weight -/

omit [FiniteDimensional ℝ V] in
/-- The Bessel symbol `(1 + ‖ξ‖²)^{-t/2}` has temperate growth. -/
theorem hasTemperateGrowth_bessel_neg (t : ℝ) :
    (fun ξ : V ↦ (((1 + ‖ξ‖ ^ 2) ^ (-t / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
  Function.HasTemperateGrowth.comp Complex.ofRealCLM.hasTemperateGrowth
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow V (-t / 2))


/-- `(1 + ‖ξ‖²)^{−t/2}`, `t ≥ 0`, is a symbol of order `0`. -/
theorem isSymbolZero_bessel_neg {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    ∃ A : ℕ → ℝ, IsSymbolZero N A (fun ξ : V ↦ (((1 + ‖ξ‖ ^ 2) ^ (-t / 2) : ℝ) : ℂ)) := by
  have ha : ContDiff ℝ ∞ (fun ξ : V ↦ (((1 + ‖ξ‖ ^ 2) ^ (-t / 2) : ℝ) : ℂ)) :=
    (hasTemperateGrowth_bessel_neg t).1
  refine isSymbolZero_of_dilation ha N fun j hj ↦ ?_
  obtain ⟨B, hB0, hB⟩ := exists_bound_rpowSymbol_sphere (V := V) (-t) N
  refine ⟨B, fun R hR η hη ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have hε0 : 0 < (R ^ 2)⁻¹ := by positivity
  have hε1 : (R ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hR)
  have hfun : (fun η : V ↦ (((1 + ‖R • η‖ ^ 2) ^ (-t / 2) : ℝ) : ℂ)) =
      (R ^ (-t) : ℝ) • rpowSymbol (V := V) (-t) (R ^ 2)⁻¹ := by
    funext η
    rw [Pi.smul_apply, rpowSymbol, Complex.real_smul, one_add_norm_smul_sq_rpow _ hR0,
      Complex.ofReal_mul]
  have hc : |R ^ (-t)| ≤ 1 := by
    rw [abs_of_pos (Real.rpow_pos_of_pos hR0 _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
  rw [hfun, iteratedFDeriv_const_smul_apply
    ((contDiff_rpowSymbol' (-t) hε0).contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul,
    Real.norm_eq_abs]
  calc |R ^ (-t)| * ‖iteratedFDeriv ℝ j (rpowSymbol (-t) (R ^ 2)⁻¹) η‖ ≤ 1 * B :=
        mul_le_mul hc (hB j hj _ hε0 hε1 η hη) (norm_nonneg _) zero_le_one
    _ = B := one_mul B

/-! ### (b) The derivative symbol over the Bessel weight -/

omit [FiniteDimensional ℝ V] in
/-- The symbol `⟪ξ, v⟫ (1 + ‖ξ‖²)^{-1/2}` has temperate growth. -/
theorem hasTemperateGrowth_inner_mul_bessel (v : V) :
    (fun ξ : V ↦ ((⟪ξ, v⟫ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth := by
  have hinner : (fun ξ : V ↦ ⟪ξ, v⟫).HasTemperateGrowth := by
    have h : (fun ξ : V ↦ ⟪ξ, v⟫) = fun ξ ↦ innerSL ℝ v ξ :=
      funext fun ξ ↦ by rw [innerSL_apply_apply, real_inner_comm]
    rw [h]
    exact (innerSL ℝ v).hasTemperateGrowth
  exact Function.HasTemperateGrowth.comp Complex.ofRealCLM.hasTemperateGrowth
    (hinner.mul (Function.hasTemperateGrowth_one_add_norm_sq_rpow V (-1 / 2)))


/-- `⟪ξ, v⟫ (1 + ‖ξ‖²)^{−1/2}` is a symbol of order `0`. -/
theorem isSymbolZero_inner_mul_bessel (v : V) (N : ℕ) :
    ∃ A : ℕ → ℝ, IsSymbolZero N A
      (fun ξ : V ↦ ((⟪ξ, v⟫ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) := by
  set lin : V → ℂ := fun η ↦ ((⟪η, v⟫ : ℝ) : ℂ) with hlin
  have hlinc : ContDiff ℝ ∞ lin :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)
  have ha : ContDiff ℝ ∞
      (fun ξ : V ↦ ((⟪ξ, v⟫ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) :=
    (hasTemperateGrowth_inner_mul_bessel v).1
  refine isSymbolZero_of_dilation ha N fun j hj ↦ ?_
  obtain ⟨B, hB0, hB⟩ := exists_bound_rpowSymbol_sphere (V := V) (-1) N
  obtain ⟨Clin, hClin⟩ := Besov.exists_bound_forall_le
    (P := fun i C ↦ ∀ η ∈ Metric.sphere (0 : V) 1, ‖iteratedFDeriv ℝ i lin η‖ ≤ C)
    (fun i C C' hle hP η hη ↦ (hP η hη).trans hle)
    (fun i ↦ (isCompact_sphere (0 : V) 1).exists_bound_of_continuousOn
      (hlinc.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn) N
  refine ⟨2 ^ j * Clin * B, fun R hR η hη ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have hε0 : 0 < (R ^ 2)⁻¹ := by positivity
  have hε1 : (R ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hR)
  have hfun : (fun η : V ↦ ((⟪R • η, v⟫ * (1 + ‖R • η‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) =
      fun η ↦ lin η * rpowSymbol (V := V) (-1) (R ^ 2)⁻¹ η := by
    funext η
    have hrr : R * R ^ (-1 : ℝ) = 1 := by
      rw [Real.rpow_neg_one, mul_inv_cancel₀ hR0.ne']
    have hreal : ⟪R • η, v⟫ * (1 + ‖R • η‖ ^ 2) ^ (-1 / 2 : ℝ) =
        ⟪η, v⟫ * ((R ^ 2)⁻¹ + ‖η‖ ^ 2) ^ (-1 / 2 : ℝ) := by
      rw [real_inner_smul_left, one_add_norm_smul_sq_rpow _ hR0]
      calc R * ⟪η, v⟫ * (R ^ (-1 : ℝ) * ((R ^ 2)⁻¹ + ‖η‖ ^ 2) ^ (-1 / 2 : ℝ))
          = (R * R ^ (-1 : ℝ)) * (⟪η, v⟫ * ((R ^ 2)⁻¹ + ‖η‖ ^ 2) ^ (-1 / 2 : ℝ)) := by ring
        _ = _ := by rw [hrr, one_mul]
    simp only [hlin, rpowSymbol]
    rw [hreal, Complex.ofReal_mul]
  change ‖iteratedFDeriv ℝ j
      (fun η : V ↦ ((⟪R • η, v⟫ * (1 + ‖R • η‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) η‖ ≤ _
  rw [hfun]
  exact norm_iteratedFDeriv_mul_le_of_bounds hlinc (contDiff_rpowSymbol' (-1) hε0) j η
    (fun i hi ↦ hClin i (hi.trans hj) η (mem_sphere_zero_iff_norm.mpr hη))
    (fun i hi ↦ hB i (hi.trans hj) _ hε0 hε1 η hη)

end Mikhlin
