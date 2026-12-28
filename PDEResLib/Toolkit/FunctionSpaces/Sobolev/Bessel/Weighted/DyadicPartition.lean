import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Products.MultiplicationCommutator
import PDEResLib.Toolkit.FunctionSpaces.Besov.Space.L2
import PDEResLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.BesselSymbol

/-!
# Dyadic decomposition in the space variable and the weights `⟨v⟩^ℓ`

The blocks `θ_j = χ.block j` of a dyadic cutoff `χ : Besov.Cutoff E` (built in
`Toolkit/FunctionSpaces/Besov/LittlewoodPaley/Dyadic.lean` for the frequency side) are used here
as a smooth partition of unity **in the space variable** `v` (not in frequency):

  `1 = ∑_{j ≥ 0} θ_j(v)`,  `θ_0 = χ` on the ball `‖v‖ < 2`,
  `θ_{j+1} = θ_1(2^{−j} ·)` on the annulus `2^j < ‖v‖ < 2^{j+2}`.

This is the decomposition `P_{−1} = ψ`, `P_j = ϕ(2^{−j} ·)` of L.-B. He, *Sharp bounds
for Boltzmann and Landau collision operators* (Ann. Sci. ÉNS 2018), (1.33), with He's `P_j`
our `θ_{j+1}` (no separate partition of unity is introduced). On the support of `θ_j` the
weight `⟨v⟩ = (1 + ‖v‖²)^{1/2}` is comparable to `2^j`, which gives:

* `bracket_rpow_le_of_block_ne_zero`, `two_rpow_le_of_block_ne_zero`:
  `⟨v⟩^ℓ ≤ 4^{|ℓ|} 2^{jℓ}` and `2^{jℓ} ≤ 4^{|ℓ|} ⟨v⟩^ℓ` on `supp θ_j`, every real `ℓ`;
* `tsum_weight_sq_mul_enorm_block_sq_le`,
  `ofReal_bracket_rpow_le_tsum_weight_sq_mul_enorm_block_sq`:
  pointwise, `∑_j 2^{2jℓ} |θ_j(v)|² ≈ ⟨v⟩^{2ℓ}`;
* `exists_tsum_weight_mul_eLpNorm_block_smul_sq_le`,
  `exists_eLpNorm_bracket_smul_sq_le_tsum_weight_mul_eLpNorm_block_smul`
  (**the weighted `L²` profile**, He's Theorem 5.1 for `m = 0`):
  `∑_j 2^{2jℓ} ‖θ_j f‖²_{L²} ≈ ‖⟨v⟩^ℓ f‖²_{L²}` for every measurable `f`;
* `exists_norm_ofSchwartz_smulLeftCLM_besselBlockSchwartz_le` and the distributional
  `exists_norm_ofMemSobolev_smulLeftCLM_besselBlockSchwartz_le` (**weighted cutoffs are uniform
  multipliers on `H^s`**): `‖θ_j ⟨v⟩^σ u‖_{H^s} ≤ C 2^{jσ} ‖u‖_{H^s}` with `C` independent of `j`,
  all real `σ, s` — the fact that `2^{k(l+1)} ϕ(2^{−k} v) ⟨v⟩^{−(l+1)}` is uniformly in the class of
  He's Lemma 5.2, used in the proof of He's Theorem 5.1 and in (2.16). Here `θ_j ⟨v⟩^σ` is
  `χ.besselBlockSchwartz σ j` (the symbol of `Δ_j J^σ` of the Besov theory, read in `v`), whose
  Fourier transform has weighted `L¹` norms `≲ 2^{jσ}`
  (`exists_lintegral_bracket_rpow_mul_enorm_fourier_besselBlockSchwartz_le`, via the uniform
  seminorm bounds of `Besov/LittlewoodPaley/BesselSymbol.lean` and the dilation identity
  `lintegral_mul_enorm_fourier_comp_smul`); `besselBlockSchwartz_zero` is the case `σ = 0`.

The commutator `[⟨D⟩^m, θ_j]` is `Sobolev/Bessel/Products/MultiplicationCommutator.lean`.
-/

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (χ : Besov.Cutoff E)

open Besov.Cutoff (weight)

/-! ### The weight on a dyadic annulus -/

/-- Comparison of real powers: if `b ≤ c a` and `a ≤ c b` with `c ≥ 1`, then
`b^ℓ ≤ c^{|ℓ|} a^ℓ`. -/
theorem rpow_le_rpow_abs_mul_rpow {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 1 ≤ c)
    (hba : b ≤ c * a) (hab : a ≤ c * b) (ℓ : ℝ) : b ^ ℓ ≤ c ^ |ℓ| * a ^ ℓ := by
  have hc0 : 0 < c := one_pos.trans_le hc
  rcases le_total 0 ℓ with hℓ | hℓ
  · rw [abs_of_nonneg hℓ, ← Real.mul_rpow hc0.le ha.le]
    exact Real.rpow_le_rpow hb.le hba hℓ
  · have h1 : a / c ≤ b := (div_le_iff₀ hc0).2 (by linarith)
    calc b ^ ℓ ≤ (a / c) ^ ℓ := Real.rpow_le_rpow_of_nonpos (div_pos ha hc0) h1 hℓ
      _ = c ^ |ℓ| * a ^ ℓ := by
          rw [Real.div_rpow ha.le hc0.le, abs_of_nonpos hℓ, Real.rpow_neg hc0.le, div_eq_mul_inv,
            mul_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On `supp θ_j`: `2^j ≤ 2 ⟨v⟩`. -/
theorem two_pow_le_two_mul_bracket_of_block_ne_zero {j : ℕ} {v : E} (h : χ.block j v ≠ 0) :
    (2 : ℝ) ^ j ≤ 2 * bracket v := by
  rcases j with _ | i
  · simpa using (one_le_bracket v).trans (le_mul_of_one_le_left (bracket_pos v).le one_le_two)
  · have h1 := χ.lt_norm_of_block_ne_zero (by omega) h
    simp only [add_tsub_cancel_right] at h1
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (h1.le.trans (norm_le_bracket v)) zero_le_two

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On `supp θ_j`: `⟨v⟩ ≤ 4 · 2^j`. -/
theorem bracket_le_four_mul_two_pow_of_block_ne_zero {j : ℕ} {v : E} (h : χ.block j v ≠ 0) :
    bracket v ≤ 4 * 2 ^ j := by
  have h1 := χ.norm_lt_of_block_ne_zero h
  have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  calc bracket v ≤ 1 + ‖v‖ := bracket_le_one_add v
    _ ≤ 2 ^ j + 2 * 2 ^ j := by rw [pow_succ] at h1; linarith
    _ ≤ 4 * 2 ^ j := by linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On `supp θ_j`: `⟨v⟩^ℓ ≤ 4^{|ℓ|} 2^{jℓ}`, every real `ℓ`. -/
theorem bracket_rpow_le_of_block_ne_zero (ℓ : ℝ) {j : ℕ} {v : E} (h : χ.block j v ≠ 0) :
    bracket v ^ ℓ ≤ 4 ^ |ℓ| * (2 : ℝ) ^ (ℓ * j) := by
  have h1 := two_pow_le_two_mul_bracket_of_block_ne_zero χ h
  have h2 := bracket_le_four_mul_two_pow_of_block_ne_zero χ h
  rw [mul_comm ℓ, Real.rpow_mul zero_le_two, Real.rpow_natCast]
  exact rpow_le_rpow_abs_mul_rpow (pow_pos two_pos j) (bracket_pos v) (by norm_num) h2
    (h1.trans (by linarith [bracket_pos v])) ℓ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On `supp θ_j`: `2^{jℓ} ≤ 4^{|ℓ|} ⟨v⟩^ℓ`, every real `ℓ`. -/
theorem two_rpow_le_of_block_ne_zero (ℓ : ℝ) {j : ℕ} {v : E} (h : χ.block j v ≠ 0) :
    (2 : ℝ) ^ (ℓ * j) ≤ 4 ^ |ℓ| * bracket v ^ ℓ := by
  have h1 := two_pow_le_two_mul_bracket_of_block_ne_zero χ h
  have h2 := bracket_le_four_mul_two_pow_of_block_ne_zero χ h
  rw [mul_comm ℓ, Real.rpow_mul zero_le_two, Real.rpow_natCast]
  exact rpow_le_rpow_abs_mul_rpow (bracket_pos v) (pow_pos two_pos j) (by norm_num)
    (h1.trans (by linarith [bracket_pos v])) h2 ℓ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `(bracket v ^ ℓ) ^ 2` equals `bracket v ^ (2 * ℓ)`. -/
theorem sq_bracket_rpow (ℓ : ℝ) (v : E) : (bracket v ^ ℓ) ^ 2 = bracket v ^ (2 * ℓ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos v).le]
  norm_num [mul_comm]

/-! ### Pointwise square sums -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- `∑_j 2^{2jℓ} |θ_j(v)|² ≤ 3 (2 M_χ)² 16^{|ℓ|} ⟨v⟩^{2ℓ}`. -/
theorem tsum_weight_sq_mul_enorm_block_sq_le (ℓ : ℝ) (v : E) :
    ∑' j, weight ℓ j ^ 2 * ‖(χ.block j v : ℂ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (16 ^ |ℓ| * bracket v ^ (2 * ℓ)) *
        (3 * ENNReal.ofReal ((2 * χ.supNorm) ^ 2)) := by
  have hpt : ∀ j, weight ℓ j ^ 2 * ‖(χ.block j v : ℂ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (16 ^ |ℓ| * bracket v ^ (2 * ℓ)) * ‖(χ.block j v : ℂ)‖ₑ ^ 2 := fun j ↦ by
    by_cases h : χ.block j v = 0
    · simp [h]
    refine mul_le_mul_left ?_ _
    have h1 := two_rpow_le_of_block_ne_zero χ ℓ h
    rw [weight, ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((2 : ℝ) ^ (ℓ * j)) ^ 2 ≤ (4 ^ |ℓ| * bracket v ^ ℓ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = 16 ^ |ℓ| * bracket v ^ (2 * ℓ) := by
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (bracket v ^ ℓ),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (bracket_pos v).le,
            show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          push_cast
          ring_nf
  calc ∑' j, weight ℓ j ^ 2 * ‖(χ.block j v : ℂ)‖ₑ ^ 2
      ≤ ∑' j, ENNReal.ofReal (16 ^ |ℓ| * bracket v ^ (2 * ℓ)) * ‖(χ.block j v : ℂ)‖ₑ ^ 2 :=
        ENNReal.tsum_le_tsum hpt
    _ = ENNReal.ofReal (16 ^ |ℓ| * bracket v ^ (2 * ℓ)) * ∑' j, ‖(χ.block j v : ℂ)‖ₑ ^ 2 :=
        ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_right (χ.tsum_enorm_block_sq_le v) _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `⟨v⟩^{2ℓ} ≤ 3 · 16^{|ℓ|} ∑_j 2^{2jℓ} |θ_j(v)|²`. -/
theorem ofReal_bracket_rpow_le_tsum_weight_sq_mul_enorm_block_sq (ℓ : ℝ) (v : E) :
    ENNReal.ofReal (bracket v ^ (2 * ℓ)) ≤
      3 * ENNReal.ofReal (16 ^ |ℓ|) * ∑' j, weight ℓ j ^ 2 * ‖(χ.block j v : ℂ)‖ₑ ^ 2 := by
  have hpt : ∀ j, ENNReal.ofReal (bracket v ^ (2 * ℓ)) * ‖(χ.block j v : ℂ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (16 ^ |ℓ|) * (weight ℓ j ^ 2 * ‖(χ.block j v : ℂ)‖ₑ ^ 2) := fun j ↦ by
    by_cases h : χ.block j v = 0
    · simp [h]
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    have h1 := bracket_rpow_le_of_block_ne_zero χ ℓ h
    rw [weight, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc bracket v ^ (2 * ℓ) = (bracket v ^ ℓ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos v).le]
          push_cast
          ring_nf
      _ ≤ (4 ^ |ℓ| * (2 : ℝ) ^ (ℓ * j)) ^ 2 :=
          pow_le_pow_left₀ (bracket_rpow_pos v ℓ).le h1 2
      _ = 16 ^ |ℓ| * ((2 : ℝ) ^ (ℓ * j)) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (4 ^ |ℓ|), ← Real.rpow_mul (by norm_num),
            show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          push_cast
          ring_nf
  calc ENNReal.ofReal (bracket v ^ (2 * ℓ))
      ≤ ENNReal.ofReal (bracket v ^ (2 * ℓ)) * (3 * ∑' j, ‖(χ.block j v : ℂ)‖ₑ ^ 2) :=
        le_mul_of_one_le_right zero_le (χ.one_le_three_mul_tsum_enorm_block_sq v)
    _ = 3 * ∑' j, ENNReal.ofReal (bracket v ^ (2 * ℓ)) * ‖(χ.block j v : ℂ)‖ₑ ^ 2 := by
        rw [ENNReal.tsum_mul_left]
        ring
    _ ≤ 3 * ∑' j, ENNReal.ofReal (16 ^ |ℓ|) * (weight ℓ j ^ 2 * ‖(χ.block j v : ℂ)‖ₑ ^ 2) :=
        mul_le_mul_right (ENNReal.tsum_le_tsum hpt) _
    _ = _ := by rw [ENNReal.tsum_mul_left, mul_assoc]

/-! ### The weighted `L²` profile -/

section L2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `∑_j (2^{jℓ} ‖θ_j f‖_{L²})² = ∫ (∑_j 2^{2jℓ} |θ_j|²) ‖f‖²`. -/
theorem tsum_weight_mul_eLpNorm_block_smul_sq (ℓ : ℝ) {f : E → F}
    (hf : AEStronglyMeasurable f) :
    ∑' j, (weight ℓ j * eLpNorm (fun v ↦ χ.block j v • f v) 2 volume) ^ 2 =
      ∫⁻ v, (∑' j, weight ℓ j ^ 2 * ‖(χ.block j v : ℂ)‖ₑ ^ 2) * ‖f v‖ₑ ^ 2 := by
  have hterm : ∀ j, (weight ℓ j * eLpNorm (fun v ↦ χ.block j v • f v) 2 volume) ^ 2 =
      ∫⁻ v, weight ℓ j ^ 2 * ‖(χ.block j v : ℂ)‖ₑ ^ 2 * ‖f v‖ₑ ^ 2 := fun j ↦ by
    have hm : AEStronglyMeasurable (fun v ↦ χ.block j v • f v) volume :=
      (χ.contDiff_block j).continuous.aestronglyMeasurable.smul hf
    rw [mul_pow, eLpNorm_two_sq (by fun_prop), ← lintegral_const_mul' _ _ (by simp [weight])]
    refine lintegral_congr fun v ↦ ?_
    rw [enorm_smul, mul_pow, ← mul_assoc]
    congr 2
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  simp_rw [hterm, ← ENNReal.tsum_mul_right]
  rw [lintegral_tsum fun j ↦ ?_]
  have hθ : Measurable fun v ↦ ‖(χ.block j v : ℂ)‖ₑ :=
    (Complex.measurable_ofReal.comp (χ.contDiff_block j).continuous.measurable).enorm
  exact (measurable_const.mul (hθ.pow_const 2)).aemeasurable.mul (hf.enorm.pow_const 2)

/-- **Weighted `L²` profile, upper bound** (He 2018, Theorem 5.1 with `m = 0`):
`∑_j 2^{2jℓ} ‖θ_j f‖²_{L²} ≤ C ‖⟨v⟩^ℓ f‖²_{L²}` for every measurable `f`. -/
theorem exists_tsum_weight_mul_eLpNorm_block_smul_sq_le (ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : E → F, AEStronglyMeasurable f →
      ∑' j, (weight ℓ j * eLpNorm (fun v ↦ χ.block j v • f v) 2 volume) ^ 2 ≤
        C * eLpNorm (fun v ↦ bracket v ^ ℓ • f v) 2 volume ^ 2 := by
  refine ⟨ENNReal.ofReal (16 ^ |ℓ|) * (3 * ENNReal.ofReal ((2 * χ.supNorm) ^ 2)),
    by finiteness, fun f hf ↦ ?_⟩
  have hm : AEStronglyMeasurable (fun v ↦ bracket v ^ ℓ • f v) volume :=
    (continuous_bracket_rpow ℓ).aestronglyMeasurable.smul hf
  rw [tsum_weight_mul_eLpNorm_block_smul_sq χ ℓ hf, eLpNorm_two_sq (by fun_prop),
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun v ↦ ?_
  refine (mul_le_mul_left (tsum_weight_sq_mul_enorm_block_sq_le χ ℓ v) _).trans_eq ?_
  rw [enorm_smul, Real.enorm_eq_ofReal (bracket_rpow_pos v ℓ).le, mul_pow (ENNReal.ofReal _),
    ← ENNReal.ofReal_pow (bracket_rpow_pos v ℓ).le, sq_bracket_rpow,
    ENNReal.ofReal_mul (by positivity)]
  ring

/-- **Weighted `L²` profile, lower bound** (He 2018, Theorem 5.1 with `m = 0`):
`‖⟨v⟩^ℓ f‖²_{L²} ≤ C ∑_j 2^{2jℓ} ‖θ_j f‖²_{L²}` for every measurable `f`. -/
theorem exists_eLpNorm_bracket_smul_sq_le_tsum_weight_mul_eLpNorm_block_smul (ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : E → F, AEStronglyMeasurable f →
      eLpNorm (fun v ↦ bracket v ^ ℓ • f v) 2 volume ^ 2 ≤
        C * ∑' j, (weight ℓ j * eLpNorm (fun v ↦ χ.block j v • f v) 2 volume) ^ 2 := by
  refine ⟨3 * ENNReal.ofReal (16 ^ |ℓ|), by finiteness, fun f hf ↦ ?_⟩
  rw [tsum_weight_mul_eLpNorm_block_smul_sq χ ℓ hf,
    eLpNorm_two_sq ((continuous_bracket_rpow ℓ).aestronglyMeasurable.fun_smul hf),
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun v ↦ ?_
  rw [enorm_smul, Real.enorm_eq_ofReal (bracket_rpow_pos v ℓ).le, mul_pow (ENNReal.ofReal _),
    ← ENNReal.ofReal_pow (bracket_rpow_pos v ℓ).le, sq_bracket_rpow, ← mul_assoc]
  exact mul_le_mul_left (ofReal_bracket_rpow_le_tsum_weight_sq_mul_enorm_block_sq χ ℓ v) _

end L2

/-! ### Weighted dyadic cutoffs as uniform multipliers on `H^s` -/

/-- The weighted `L¹` norm of the Fourier transform is controlled by finitely many Schwartz
seminorms: `∫ ⟨u⟩^a |𝓕m(u)| du ≤ C ∑_{i ∈ s} p_i(m)`. -/
theorem exists_lintegral_bracket_rpow_mul_enorm_fourier_le_seminorm (a : ℝ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ m : 𝓢(E, ℂ),
      ∫⁻ u, ENNReal.ofReal (bracket u ^ a) * ‖𝓕 (m : E → ℂ) u‖ₑ ≤
        ENNReal.ofReal (C * ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 m) := by
  set T : 𝓢(E, ℂ) →L[ℝ] Lp ℂ 1 (volume : Measure E) :=
    (SchwartzMap.toLpCLM ℝ ℂ 1 volume).comp
      (((SchwartzMap.smulLeftCLM ℂ (bracketWeight a : E → ℂ)).restrictScalars ℝ).comp
        (FourierTransform.fourierCLM ℝ 𝓢(E, ℂ)))
  obtain ⟨s, C, hC0, hC⟩ := SchwartzMap.exists_finset_seminorm_bound T
  refine ⟨s, C, hC0, fun m ↦ ?_⟩
  set g := SchwartzMap.smulLeftCLM ℂ (bracketWeight a : E → ℂ) (𝓕 m)
  have hTm : ‖T m‖ = ‖g.toLp 1 (volume : Measure E)‖ := rfl
  have hfin : eLpNorm (g : E → ℂ) 1 volume ≠ ⊤ := (g.memLp 1 one_ne_zero volume).eLpNorm_ne_top
  have e : ∫⁻ u, ENNReal.ofReal (bracket u ^ a) * ‖𝓕 (m : E → ℂ) u‖ₑ =
      eLpNorm (g : E → ℂ) 1 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm g.continuous.aestronglyMeasurable]
    refine lintegral_congr fun u ↦ ?_
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight a), enorm_smul,
      ← ofReal_norm (bracketWeight a u), norm_bracketWeight, SchwartzMap.fourier_coe]
  rw [e, ← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := hC m
  rwa [hTm, SchwartzMap.norm_toLp] at h

/-- **Uniform Fourier bound for the weighted dyadic cutoffs** `θ_j ⟨v⟩^σ`
(`χ.besselBlockSchwartz σ j`), every real `σ` and `a ≥ 0`:
`∫ ⟨ζ⟩^a |𝓕(θ_j ⟨·⟩^σ)(ζ)| dζ ≤ C 2^{jσ}`. -/
theorem exists_lintegral_bracket_rpow_mul_enorm_fourier_besselBlockSchwartz_le (σ : ℝ) {a : ℝ}
    (ha : 0 ≤ a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ,
      ∫⁻ ζ, ENNReal.ofReal (bracket ζ ^ a) * ‖𝓕 (χ.besselBlockSchwartz σ j : E → ℂ) ζ‖ₑ ≤
        C * weight σ j := by
  obtain ⟨s, C, hC0, hC⟩ := exists_lintegral_bracket_rpow_mul_enorm_fourier_le_seminorm (E := E) a
  choose B hB using χ.exists_seminorm_blockRpow_le σ
  set M : 𝓢(E, ℂ) → ℝ≥0∞ := fun m ↦ ∫⁻ ζ, ENNReal.ofReal (bracket ζ ^ a) * ‖𝓕 (m : E → ℂ) ζ‖ₑ
  set C₁ : ℝ≥0∞ := ENNReal.ofReal (C * ∑ i ∈ s, B i.1 i.2)
  have hM : ∀ ε (hε : 0 < ε), ε ≤ 1 → M (χ.blockRpow σ hε 1) ≤ C₁ := fun ε hε hε1 ↦
    (hC _).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hB i.1 i.2 ε hε hε1) hC0))
  refine ⟨M (χ.besselBlockSchwartz σ 0) + ENNReal.ofReal ((2 : ℝ) ^ |σ|) * C₁,
    ?_, fun j ↦ ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨(hC _).trans_lt ENNReal.ofReal_lt_top |>.ne, by finiteness⟩
  rcases j with _ | k
  · simp only [weight, CharP.cast_eq_zero, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
    exact le_self_add
  set N : ℝ := (2 : ℝ) ^ k with hN
  have hN0 : 0 < N := by positivity
  have hε : (0 : ℝ) < (N ^ 2)⁻¹ := by positivity
  have hε1 : (N ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ one_le_two))
  have hfun : (χ.besselBlockSchwartz σ (k + 1) : E → ℂ) =
      fun v ↦ ((N ^ σ : ℝ) : ℂ) • (χ.blockRpow σ hε 1 : E → ℂ) (N⁻¹ • v) := by
    funext v
    rw [χ.besselBlockSchwartz_succ_apply σ k v, smul_eq_mul]
  have hF : ∀ ζ, 𝓕 (χ.besselBlockSchwartz σ (k + 1) : E → ℂ) ζ =
      ((N ^ σ : ℝ) : ℂ) • 𝓕 (fun v ↦ (χ.blockRpow σ hε 1 : E → ℂ) (N⁻¹ • v)) ζ := fun ζ ↦ by
    rw [hfun, FourierSchwartz.fourier_const_smul_apply]
  calc M (χ.besselBlockSchwartz σ (k + 1))
      = ENNReal.ofReal (N ^ σ) * ∫⁻ ζ, ENNReal.ofReal (bracket ζ ^ a) *
          ‖𝓕 (fun v ↦ (χ.blockRpow σ hε 1 : E → ℂ) (N⁻¹ • v)) ζ‖ₑ := by
        simp only [M, hF, enorm_smul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ζ ↦ ?_
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        ring
    _ = ENNReal.ofReal (N ^ σ) * ∫⁻ u, ENNReal.ofReal (bracket (N⁻¹ • u) ^ a) *
          ‖𝓕 (χ.blockRpow σ hε 1 : E → ℂ) u‖ₑ := by
        rw [lintegral_mul_enorm_fourier_comp_smul _ _ hN0]
    _ ≤ ENNReal.ofReal (N ^ σ) * M (χ.blockRpow σ hε 1) := by
        refine mul_le_mul_right (lintegral_mono fun u ↦ mul_le_mul_left
          (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (bracket_pos _).le
            (bracket_smul_le ?_ u) ha)) _) _
        rw [abs_of_pos (inv_pos.2 hN0)]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    _ ≤ C₁ * (ENNReal.ofReal ((2 : ℝ) ^ |σ|) * weight σ (k + 1)) := by
        rw [mul_comm]
        refine mul_le_mul' (hM _ hε hε1) ?_
        rw [weight, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hN, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        push_cast
        nlinarith [le_abs_self σ, neg_abs_le σ]
    _ = ENNReal.ofReal ((2 : ℝ) ^ |σ|) * C₁ * weight σ (k + 1) := by ring
    _ ≤ _ := mul_le_mul_left le_add_self _

/-- The Bochner form of `exists_lintegral_bracket_rpow_mul_enorm_fourier_besselBlockSchwartz_le`,
as it enters the multiplier bound on `H^s`:
`∫ (1 + |ζ|²)^{|s|/2} |𝓕(θ_j ⟨·⟩^σ)(ζ)| dζ ≤ C 2^{jσ}`. -/
theorem exists_integral_one_add_norm_sq_rpow_mul_norm_fourier_besselBlockSchwartz_le (σ s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (|s| / 2) *
      ‖𝓕 (χ.besselBlockSchwartz σ j : E → ℂ) ζ‖ ≤ C * (2 : ℝ) ^ (σ * j) := by
  obtain ⟨C, hC, hCb⟩ := exists_lintegral_bracket_rpow_mul_enorm_fourier_besselBlockSchwartz_le χ
    σ (abs_nonneg s)
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun j ↦ ?_⟩
  have hint := integrable_one_add_norm_sq_rpow_mul_norm |s| (𝓕 (χ.besselBlockSchwartz σ j))
  have e : ENNReal.ofReal (∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (|s| / 2) *
      ‖𝓕 (χ.besselBlockSchwartz σ j : E → ℂ) ζ‖) =
      ∫⁻ ζ, ENNReal.ofReal (bracket ζ ^ |s|) * ‖𝓕 (χ.besselBlockSchwartz σ j : E → ℂ) ζ‖ₑ := by
    simp only [← SchwartzMap.fourier_coe] at hint ⊢
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ζ ↦ by positivity)]
    refine lintegral_congr fun ζ ↦ ?_
    rw [ENNReal.ofReal_mul (by positivity), ofReal_norm, bracket_rpow_eq]
  have h := hCb j
  rw [← e] at h
  have h2 := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hC (by simp [weight]))).2 h
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun ζ ↦ by positivity), ENNReal.toReal_mul,
    weight, ENNReal.toReal_ofReal (by positivity)] at h2

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Weighted dyadic cutoffs are uniform multipliers on `H^s`** (He 2018, Lemma 5.2 for
`2^{−jσ} θ_j ⟨v⟩^σ`): `‖θ_j ⟨v⟩^σ f‖_{H^s} ≤ C 2^{jσ} ‖f‖_{H^s}` for Schwartz `f`, all real `σ, s`,
with `C` independent of `j`. -/
theorem exists_norm_ofSchwartz_smulLeftCLM_besselBlockSchwartz_le (σ s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (f : 𝓢(E, F)),
      ‖(BesselPotentialSpace.ofSchwartz
          (SchwartzMap.smulLeftCLM F (χ.besselBlockSchwartz σ j : E → ℂ) f) :
          BesselPotentialSpace E F s 2)‖ ≤
        C * (2 : ℝ) ^ (σ * j) *
          ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F s 2)‖ := by
  obtain ⟨C, hC, hCb⟩ :=
    exists_integral_one_add_norm_sq_rpow_mul_norm_fourier_besselBlockSchwartz_le χ σ s
  refine ⟨2 ^ (|s| / 2) * C, by positivity, fun j f ↦ ?_⟩
  refine (BesselPotentialSpace.norm_ofSchwartz_smulLeftCLM_le _ f).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hCb j) (by positivity)

/-- The distributional form of `exists_norm_ofSchwartz_smulLeftCLM_besselBlockSchwartz_le`:
`‖θ_j ⟨v⟩^σ u‖_{H^s} ≤ C 2^{jσ} ‖u‖_{H^s}` for every `u ∈ H^s`. -/
theorem exists_norm_ofMemSobolev_smulLeftCLM_besselBlockSchwartz_le (σ s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) {u : 𝓢'(E, F)} (hu : TemperedDistribution.MemSobolev s 2 u),
      ‖(BesselPotentialSpace.ofMemSobolev (BesselPotentialSpace.memSobolev_smulLeftCLM_schwartz
          (χ.besselBlockSchwartz σ j) hu) : BesselPotentialSpace E F s 2)‖ ≤
        C * (2 : ℝ) ^ (σ * j) * ‖(BesselPotentialSpace.ofMemSobolev hu :
          BesselPotentialSpace E F s 2)‖ := by
  obtain ⟨C, hC, hCb⟩ :=
    exists_integral_one_add_norm_sq_rpow_mul_norm_fourier_besselBlockSchwartz_le χ σ s
  refine ⟨2 ^ (|s| / 2) * C, by positivity, fun j u hu ↦ ?_⟩
  refine (BesselPotentialSpace.norm_ofMemSobolev_smulLeftCLM_schwartz_le _ hu).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hCb j) (by positivity)

omit [MeasurableSpace E] [BorelSpace E] in
/-- `θ_j ⟨v⟩^0 = θ_j`. -/
theorem besselBlockSchwartz_zero (j : ℕ) : χ.besselBlockSchwartz 0 j = χ.blockSchwartz j := by
  ext v
  simp

end PDEResLib
