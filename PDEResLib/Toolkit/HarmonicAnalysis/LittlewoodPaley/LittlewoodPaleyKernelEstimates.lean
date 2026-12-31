import PDEResLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleySquareFunction
import PDEResLib.Toolkit.Calculus.Series.DyadicGeometricSums

/-!
# Kernel estimates for the Littlewood–Paley kernels `ψ_k(x) = 2^{kd} ψ(2^k x)`

Let `ψ ∈ 𝓢(V, ℂ)` on a finite-dimensional real inner product space `V` of dimension `d`. We prove
the scalar (ℓ¹-in-`k`) Calderón–Zygmund kernel estimates for the family `(ψ_k)_{k ∈ ℤ}`
(`LittlewoodPaleySquare.dilatedKernel ψ k`):

* `norm_fderiv_dilatedKernel_le`: `‖∇ψ_k(x)‖ ≤ C 2^{k(d+1)} (1 + 2^k‖x‖)^{−N}` (Schwartz decay of
  `∇ψ`);
* `norm_dilatedKernel_sub_le`: for `2‖y‖ ≤ ‖x‖`,
  `‖ψ_k(x − y) − ψ_k(x)‖ ≤ ‖y‖ C 2^{k(d+1)} (1 + 2^k ‖x‖/2)^{−N}` (mean value inequality on
  `closedBall x ‖y‖`);
* `tsum_enorm_dilatedKernel_sub_le`: `∑_k ‖ψ_k(x − y) − ψ_k(x)‖ ≤ C ‖y‖ / ‖x‖^{d+1}` for
  `2‖y‖ ≤ ‖x‖` (the dyadic sum `DyadicSums.tsum_zpow_mul_div_one_add_pow_le`);
* `lintegral_compl_ball_inv_norm_pow_le`: `∫_{‖x‖ > R} ‖x‖^{−d−1} dx ≤ 2^{d+1} |B(0,1)| / R` (dyadic
  shells);
* `exists_hormander_bound` (**Hörmander condition**): there is `C < ∞` with
  `∫_{‖x − c‖ > 2r} ∑_k ‖ψ_k(x − y) − ψ_k(x − c)‖ dx ≤ C` whenever `‖y − c‖ ≤ r`.

These are the kernel estimates `∑_k |∇ψ_k(x)|² ≲ |x|^{−2d−2}` of the weak-type `(1,1)` proof for the
Littlewood–Paley square function, in the (larger) ℓ¹ form, which suffices because
`(∑ a_k²)^{1/2} ≤ ∑ a_k`.
-/

open MeasureTheory SchwartzMap Metric
open scoped ENNReal

noncomputable section

namespace LittlewoodPaleySquare

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Decay of the gradient of a Schwartz function -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- Schwartz decay of the gradient: `‖∇ψ(y)‖ (1 + ‖y‖)^N ≤ C`. -/
theorem exists_norm_fderiv_mul_one_add_pow_le [NormedSpace ℝ V] (ψ : 𝓢(V, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : V, ‖fderiv ℝ ψ y‖ * (1 + ‖y‖) ^ N ≤ C := by
  refine ⟨2 ^ N * (Finset.Iic (N, 1)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) ψ,
    by positivity, fun y ↦ ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 1)) (k := N) (n := 1)
    le_rfl le_rfl ψ y
  rw [norm_iteratedFDeriv_one] at h
  linarith [h]

/-- `2^{kd} · 2^k = 2^{k(d+1)}`. -/
theorem two_zpow_mul_two_zpow (k : ℤ) (d : ℕ) :
    (2 : ℝ) ^ (k * d) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k * (d + 1)) := by
  rw [← zpow_add₀ two_ne_zero]; congr 1; ring

omit [MeasurableSpace V] [BorelSpace V] in
/-- The gradient of the dilated kernel: `∇ψ_k(x) = 2^{kd} 2^k (∇ψ)(2^k x)`. -/
theorem fderiv_dilatedKernel (ψ : 𝓢(V, ℂ)) (k : ℤ) (x : V) :
    fderiv ℝ (dilatedKernel ψ k) x =
      (((2 : ℝ) ^ (k * Module.finrank ℝ V) : ℝ) : ℂ) •
        ((2 : ℝ) ^ k • fderiv ℝ ψ ((2 : ℝ) ^ k • x)) := by
  rw [coe_dilatedKernel]
  have hd : DifferentiableAt ℝ (fun x : V ↦ ψ ((2 : ℝ) ^ k • x)) x :=
    ψ.differentiableAt.comp x (differentiableAt_id.const_smul _)
  rw [fderiv_const_mul hd, fderiv_comp_smul]

omit [MeasurableSpace V] [BorelSpace V] in
/-- **Gradient decay of the dilated kernels**:
`‖∇ψ_k(x)‖ ≤ C 2^{k(d+1)} / (1 + 2^k ‖x‖)^N`. -/
theorem norm_fderiv_dilatedKernel_le (ψ : 𝓢(V, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℤ) (x : V),
      ‖fderiv ℝ (dilatedKernel ψ k) x‖ ≤
        C * (2 : ℝ) ^ (k * (Module.finrank ℝ V + 1)) / (1 + 2 ^ k * ‖x‖) ^ N := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_fderiv_mul_one_add_pow_le ψ N
  refine ⟨C, hC0, fun k x ↦ ?_⟩
  rw [fderiv_dilatedKernel, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (zpow_pos two_pos _), abs_of_pos (zpow_pos two_pos _),
    ← mul_assoc, two_zpow_mul_two_zpow]
  have hy := hC ((2 : ℝ) ^ k • x)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos two_pos _)] at hy
  have hpos : (0 : ℝ) < (1 + 2 ^ k * ‖x‖) ^ N := by positivity
  rw [le_div_iff₀ hpos]
  calc (2 : ℝ) ^ (k * (Module.finrank ℝ V + 1)) * ‖fderiv ℝ ψ ((2 : ℝ) ^ k • x)‖ *
        (1 + 2 ^ k * ‖x‖) ^ N
      = (2 : ℝ) ^ (k * (Module.finrank ℝ V + 1)) *
          (‖fderiv ℝ ψ ((2 : ℝ) ^ k • x)‖ * (1 + 2 ^ k * ‖x‖) ^ N) := by ring
    _ ≤ (2 : ℝ) ^ (k * (Module.finrank ℝ V + 1)) * C := by gcongr
    _ = C * (2 : ℝ) ^ (k * (Module.finrank ℝ V + 1)) := mul_comm _ _

/-! ### The difference estimate -/

omit [MeasurableSpace V] [BorelSpace V] in
/-- **Mean value estimate**: for `2‖y‖ ≤ ‖x‖`,
`‖ψ_k(x − y) − ψ_k(x)‖ ≤ ‖y‖ · C 2^{k(d+1)} / (1 + 2^k ‖x‖/2)^N`. -/
theorem norm_dilatedKernel_sub_le (ψ : 𝓢(V, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℤ) (x y : V), 2 * ‖y‖ ≤ ‖x‖ →
      ‖dilatedKernel ψ k (x - y) - dilatedKernel ψ k x‖ ≤
        ‖y‖ * (C * (2 : ℝ) ^ (k * (Module.finrank ℝ V + 1)) / (1 + 2 ^ k * (‖x‖ / 2)) ^ N) := by
  obtain ⟨C, hC0, hC⟩ := norm_fderiv_dilatedKernel_le ψ N
  refine ⟨C, hC0, fun k x y hxy ↦ ?_⟩
  set B : ℝ := C * (2 : ℝ) ^ (k * (Module.finrank ℝ V + 1)) / (1 + 2 ^ k * (‖x‖ / 2)) ^ N
  have hbound : ∀ z ∈ closedBall x ‖y‖, ‖fderiv ℝ (dilatedKernel ψ k) z‖ ≤ B := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hz2 : ‖x‖ / 2 ≤ ‖z‖ := by
      have h1 := norm_sub_norm_le x z
      rw [norm_sub_rev] at h1
      linarith
    refine (hC k z).trans ?_
    have h2k : (0 : ℝ) < 2 ^ k := zpow_pos two_pos _
    have h1 : (0 : ℝ) < 1 + 2 ^ k * (‖x‖ / 2) := by positivity
    have h2 : 1 + 2 ^ k * (‖x‖ / 2) ≤ 1 + 2 ^ k * ‖z‖ := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ h1.le h2 N)
  have hdiff : ∀ z ∈ closedBall x ‖y‖, DifferentiableAt ℝ (dilatedKernel ψ k) z :=
    fun z _ ↦ (dilatedKernel ψ k).differentiableAt
  have hmem : x - y ∈ closedBall x ‖y‖ := by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
  have h := (convex_closedBall x ‖y‖).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (mem_closedBall_self (norm_nonneg y)) hmem
  rw [sub_sub_cancel_left, norm_neg] at h
  linarith [h]

omit [MeasurableSpace V] [BorelSpace V] in
/-- **Summed difference estimate**: for `x ≠ 0`, `2‖y‖ ≤ ‖x‖`,
`∑_k ‖ψ_k(x − y) − ψ_k(x)‖ ≤ C ‖y‖ / ‖x‖^{d+1}`. -/
theorem tsum_enorm_dilatedKernel_sub_le (ψ : 𝓢(V, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : V, x ≠ 0 → 2 * ‖y‖ ≤ ‖x‖ →
      ∑' k : ℤ, ‖dilatedKernel ψ k (x - y) - dilatedKernel ψ k x‖ₑ ≤
        ENNReal.ofReal (C * ‖y‖ / ‖x‖ ^ (Module.finrank ℝ V + 1)) := by
  set d := Module.finrank ℝ V
  obtain ⟨C, hC0, hC⟩ := norm_dilatedKernel_sub_le ψ (d + 2)
  refine ⟨4 * 2 ^ (d + 1) * C, by positivity, fun x y hx hxy ↦ ?_⟩
  have hρ : 0 < ‖x‖ / 2 := by positivity
  have hsum : ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (k * (d + 1)) / (1 + 2 ^ k * (‖x‖ / 2)) ^ (d + 2))
      ≤ ENNReal.ofReal (4 / (‖x‖ / 2) ^ (d + 1)) := by
    have := DyadicSums.tsum_zpow_mul_div_one_add_pow_le (m := d + 1) (N := d + 2)
      (Nat.succ_pos d) (Nat.lt_succ_self _) hρ
    push_cast at this
    exact this
  calc ∑' k : ℤ, ‖dilatedKernel ψ k (x - y) - dilatedKernel ψ k x‖ₑ
      ≤ ∑' k : ℤ, ENNReal.ofReal (C * ‖y‖) *
          ENNReal.ofReal ((2 : ℝ) ^ (k * (d + 1)) / (1 + 2 ^ k * (‖x‖ / 2)) ^ (d + 2)) := by
        refine tsum_le_tsum fun k ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((hC k x y hxy).trans (le_of_eq ?_))
        ring
    _ = ENNReal.ofReal (C * ‖y‖) *
          ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (k * (d + 1)) / (1 + 2 ^ k * (‖x‖ / 2)) ^ (d + 2)) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (C * ‖y‖) * ENNReal.ofReal (4 / (‖x‖ / 2) ^ (d + 1)) := by gcongr
    _ = ENNReal.ofReal (4 * 2 ^ (d + 1) * C * ‖y‖ / ‖x‖ ^ (d + 1)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hx' : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
        rw [div_pow]
        field_simp

/-! ### The shell integral `∫_{‖x‖ > R} ‖x‖^{−d−1} dx ≤ 2^{d+1} |B(0,1)| / R` -/

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Every `x` with `‖x‖ > R > 0` lies in a dyadic shell `2^m R < ‖x‖ ≤ 2^{m+1} R`. -/
theorem exists_mem_shell {R : ℝ} (hR : 0 < R) {x : V} (hx : R < ‖x‖) :
    ∃ m : ℕ, 2 ^ m * R < ‖x‖ ∧ ‖x‖ ≤ 2 ^ (m + 1) * R := by
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (x := ‖x‖ / R) (y := (2 : ℝ))
    (by rw [le_div_iff₀ hR, one_mul]; exact hx.le) one_lt_two
  rcases eq_or_lt_of_le hm1 with heq | hlt
  · -- `‖x‖ = 2^m R`: use the shell `m - 1` (and `m ≥ 1` since `‖x‖ > R`)
    rw [eq_div_iff hR.ne'] at heq
    rcases m with _ | m
    · exfalso
      rw [pow_zero, one_mul] at heq
      exact absurd heq hx.ne
    · refine ⟨m, ?_, ?_⟩
      · rw [← heq, pow_succ]
        have : (0 : ℝ) < 2 ^ m * R := by positivity
        linarith
      · rw [← heq]
  · refine ⟨m, (lt_div_iff₀ hR).mp hlt, ((div_lt_iff₀ hR).mp hm2).le⟩

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The dyadic shell `{2^m R < ‖x‖ ≤ 2^{m+1} R}` is contained in `closedBall 0 (2^{m+1} R)`. -/
theorem shell_subset_closedBall (R : ℝ) (m : ℕ) :
    {x : V | 2 ^ m * R < ‖x‖ ∧ ‖x‖ ≤ 2 ^ (m + 1) * R} ⊆ closedBall (0 : V) (2 ^ (m + 1) * R) := by
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact hx.2

/-- **Shell integral**: `∫_{‖x‖ > R} ‖x‖^{−(d+1)} dx ≤ 2^{d+1} |B(0,1)| / R`. -/
theorem lintegral_compl_ball_inv_norm_pow_le {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in {x : V | R < ‖x‖}, ENNReal.ofReal (1 / ‖x‖ ^ (Module.finrank ℝ V + 1)) ≤
      ENNReal.ofReal (2 ^ (Module.finrank ℝ V + 1) / R) * volume (ball (0 : V) 1) := by
  set d := Module.finrank ℝ V
  set S : ℕ → Set V := fun m ↦ {x : V | 2 ^ m * R < ‖x‖ ∧ ‖x‖ ≤ 2 ^ (m + 1) * R}
  have hcover : {x : V | R < ‖x‖} ⊆ ⋃ m, S m := fun x hx ↦ by
    obtain ⟨m, h1, h2⟩ := exists_mem_shell hR hx
    exact Set.mem_iUnion.mpr ⟨m, h1, h2⟩
  -- the integral over one shell
  have hshell : ∀ m : ℕ, ∫⁻ x in S m, ENNReal.ofReal (1 / ‖x‖ ^ (d + 1)) ≤
      ENNReal.ofReal (2 ^ d / R * (1 / 2) ^ m) * volume (ball (0 : V) 1) := by
    intro m
    have hRm : (0 : ℝ) < 2 ^ m * R := by positivity
    calc ∫⁻ x in S m, ENNReal.ofReal (1 / ‖x‖ ^ (d + 1))
        ≤ ∫⁻ _ in S m, ENNReal.ofReal (1 / (2 ^ m * R) ^ (d + 1)) := by
          refine setLIntegral_mono measurable_const fun x hx ↦ ?_
          refine ENNReal.ofReal_le_ofReal ?_
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hRm.le hx.1.le _)
      _ = ENNReal.ofReal (1 / (2 ^ m * R) ^ (d + 1)) * volume (S m) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (1 / (2 ^ m * R) ^ (d + 1)) *
          volume (closedBall (0 : V) (2 ^ (m + 1) * R)) :=
          by gcongr; exact shell_subset_closedBall R m
      _ = ENNReal.ofReal (1 / (2 ^ m * R) ^ (d + 1)) *
            (ENNReal.ofReal ((2 ^ (m + 1) * R) ^ d) * volume (ball (0 : V) 1)) := by
          rw [Measure.addHaar_closedBall volume 0 (by positivity)]
      _ = ENNReal.ofReal (2 ^ d / R * (1 / 2) ^ m) * volume (ball (0 : V) 1) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [one_div_pow, one_div]
          field_simp
          ring
  calc ∫⁻ x in {x : V | R < ‖x‖}, ENNReal.ofReal (1 / ‖x‖ ^ (d + 1))
      ≤ ∫⁻ x in ⋃ m, S m, ENNReal.ofReal (1 / ‖x‖ ^ (d + 1)) := lintegral_mono_set hcover
    _ ≤ ∑' m, ∫⁻ x in S m, ENNReal.ofReal (1 / ‖x‖ ^ (d + 1)) := lintegral_iUnion_le _ _
    _ ≤ ∑' m, ENNReal.ofReal (2 ^ d / R * (1 / 2) ^ m) * volume (ball (0 : V) 1) :=
        tsum_le_tsum hshell
    _ = ENNReal.ofReal (2 ^ d / R) * (∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ m) * volume (ball (0 : V) 1) := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
        congr 1
        refine tsum_congr fun m ↦ ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
          DyadicSums.ofReal_half]
    _ = ENNReal.ofReal (2 ^ (d + 1) / R) * volume (ball (0 : V) 1) := by
        rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [pow_succ]; ring

/-! ### The Hörmander condition -/

/-- **Hörmander condition** (centered form): there is `C < ∞` with
`∫_{‖x‖ > 2r} ∑_k ‖ψ_k(x − y) − ψ_k(x)‖ dx ≤ C` whenever `‖y‖ ≤ r`, `r > 0`. -/
theorem exists_hormander_bound_zero (ψ : 𝓢(V, ℂ)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (y : V) (r : ℝ), 0 < r → ‖y‖ ≤ r →
      ∫⁻ x in {x : V | 2 * r < ‖x‖},
        ∑' k : ℤ, ‖dilatedKernel ψ k (x - y) - dilatedKernel ψ k x‖ₑ ≤ C := by
  set d := Module.finrank ℝ V
  obtain ⟨C, hC0, hC⟩ := tsum_enorm_dilatedKernel_sub_le ψ
  refine ⟨ENNReal.ofReal (C * 2 ^ d) * volume (ball (0 : V) 1),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne, fun y r hr hy ↦ ?_⟩
  have h2r : (0 : ℝ) < 2 * r := by positivity
  calc ∫⁻ x in {x : V | 2 * r < ‖x‖},
        ∑' k : ℤ, ‖dilatedKernel ψ k (x - y) - dilatedKernel ψ k x‖ₑ
      ≤ ∫⁻ x in {x : V | 2 * r < ‖x‖},
          ENNReal.ofReal (C * r) * ENNReal.ofReal (1 / ‖x‖ ^ (d + 1)) := by
        refine setLIntegral_mono (by fun_prop) fun x hx ↦ ?_
        have hx : 2 * r < ‖x‖ := hx
        have hx0 : x ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hx; linarith
        refine (hC x y hx0 (by linarith)).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_one_div, mul_div_assoc, mul_div_assoc]
        gcongr
    _ = ENNReal.ofReal (C * r) *
          ∫⁻ x in {x : V | 2 * r < ‖x‖}, ENNReal.ofReal (1 / ‖x‖ ^ (d + 1)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C * r) *
          (ENNReal.ofReal (2 ^ (d + 1) / (2 * r)) * volume (ball (0 : V) 1)) := by
        gcongr
        exact lintegral_compl_ball_inv_norm_pow_le h2r
    _ = ENNReal.ofReal (C * 2 ^ d) * volume (ball (0 : V) 1) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp
        ring

/-- **Hörmander condition**: there is `C < ∞` such that for every center `c`, radius `r > 0` and
`y` with `‖y − c‖ ≤ r`,
`∫_{‖x − c‖ > 2r} ∑_k ‖ψ_k(x − y) − ψ_k(x − c)‖ dx ≤ C`. -/
theorem exists_hormander_bound (ψ : 𝓢(V, ℂ)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (c y : V) (r : ℝ), 0 < r → ‖y - c‖ ≤ r →
      ∫⁻ x in {x : V | 2 * r < ‖x - c‖},
        ∑' k : ℤ, ‖dilatedKernel ψ k (x - y) - dilatedKernel ψ k (x - c)‖ₑ ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_hormander_bound_zero ψ
  refine ⟨C, hC, fun c y r hr hy ↦ ?_⟩
  set F : V → ℝ≥0∞ := fun z ↦
    {z : V | 2 * r < ‖z‖}.indicator
      (fun z ↦ ∑' k : ℤ, ‖dilatedKernel ψ k (z - (y - c)) - dilatedKernel ψ k z‖ₑ) z
  have hmeas : MeasurableSet {x : V | 2 * r < ‖x - c‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hmeas' : MeasurableSet {z : V | 2 * r < ‖z‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  have heq : ∀ x : V,
      {x : V | 2 * r < ‖x - c‖}.indicator
        (fun x ↦ ∑' k : ℤ, ‖dilatedKernel ψ k (x - y) - dilatedKernel ψ k (x - c)‖ₑ) x =
      F (x - c) := by
    intro x
    simp only [F, Set.indicator, Set.mem_ofPred_eq]
    have : x - c - (y - c) = x - y := by abel
    rw [this]
  calc ∫⁻ x in {x : V | 2 * r < ‖x - c‖},
        ∑' k : ℤ, ‖dilatedKernel ψ k (x - y) - dilatedKernel ψ k (x - c)‖ₑ
      = ∫⁻ x, F (x - c) := by
        rw [← lintegral_indicator hmeas]
        exact lintegral_congr heq
    _ = ∫⁻ z, F z := lintegral_sub_right_eq_self F c
    _ = ∫⁻ z in {z : V | 2 * r < ‖z‖},
          ∑' k : ℤ, ‖dilatedKernel ψ k (z - (y - c)) - dilatedKernel ψ k z‖ₑ :=
        lintegral_indicator hmeas' _
    _ ≤ C := h (y - c) r hr hy

end LittlewoodPaleySquare

end
