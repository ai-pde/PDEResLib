import
  PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicEnergyBounds

/-! # Gaussian estimates for the mixed linearized collision term

The Maxwellian convolution of a relative power, and the even Gaussian remainder of the mixed
collision term.
-/

open MeasureTheory PDEResLib
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- The standard Maxwellian in dimension `d`. -/
local notation "M" => stdMaxwellian d

/-- Convolving the standard Maxwellian with the relative power `|v - w|^γ`,
`γ > -d`, costs the velocity weight `⟨w⟩^γ`. -/
theorem exists_lintegral_norm_sub_rpow_mul_stdMaxwellian_le (γ : ℝ) (hγ : -(d : ℝ) < γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ w : Vel d,
      (∫⁻ v, ENNReal.ofReal (‖v - w‖ ^ γ * stdMaxwellian d v)) ≤
        C * ENNReal.ofReal (bracket w ^ γ) := by
  obtain ⟨A, hA, hbound⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le
    (E := Vel d) γ 0 0 (by simpa only [finrank_euclideanSpace_fin] using hγ)
    (ρ := 1 / 2) (by norm_num)
  let c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨ENNReal.ofReal c * A, by finiteness, fun w => ?_⟩
  let F (v : Vel d) := ENNReal.ofReal (‖v - w‖ ^ γ * stdMaxwellian d v)
  change (∫⁻ v, F v) ≤ _
  rw [← lintegral_add_right_eq_self F w]
  have he (z : Vel d) : F (z + w) =
      ENNReal.ofReal c * ENNReal.ofReal (‖z‖ ^ γ * Real.exp (-(1 / 2 * ‖z + w‖ ^ 2))) := by
    rw [← ENNReal.ofReal_mul hc]
    have hExp : -(‖z + w‖ ^ 2) / 2 = -(1 / 2 * ‖z + w‖ ^ 2) := by ring
    simp only [F, add_sub_cancel_right, stdMaxwellian_def, hExp, c]
    congr 1
    ring
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
  apply mul_le_mul_right
  simpa only [Real.rpow_zero, mul_one, add_zero] using hbound w

/-- `M x ^ a` equals `((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ a * Real.exp (-(a / 2 * ‖x‖ ^ 2))`. -/
private theorem stdMaxwellian_rpow_eq_exp (a : ℝ) (x : Vel d) :
    M x ^ a = ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ a *
      Real.exp (-(a / 2 * ‖x‖ ^ 2)) := by
  rw [stdMaxwellian_def, Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
  congr 2
  ring

/-- Assume `⟪x - y, h⟫ = 0`, `‖h‖ ≤ ‖x - y‖`, `|e| ≤ 1`, and `|f| ≤ 1`. Then `‖x‖ ^ 2 + ‖y‖ ^ 2`
is bounded above by `10 * (‖x + e • h‖ ^ 2 + ‖y + f • h‖ ^ 2)`. -/
private theorem shifted_sq_sum_le {x y h : Vel d} (horth : ⟪x - y, h⟫ = 0)
    (hsize : ‖h‖ ≤ ‖x - y‖) {e f : ℝ} (he : |e| ≤ 1) (hf : |f| ≤ 1) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 10 * (‖x + e • h‖ ^ 2 + ‖y + f • h‖ ^ 2) := by
  let u := x + e • h
  let v := y + f • h
  have hdiff : u - v = (x - y) + (e - f) • h := by dsimp [u, v]; module
  have hnorm : ‖x - y‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [hdiff, norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have huv : ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have hh : ‖h‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
    ((pow_le_pow_left₀ (norm_nonneg _) hsize 2).trans hnorm).trans huv
  have hx : ‖x‖ ≤ ‖u‖ + ‖h‖ := by
    have he' : x = u - e • h := by dsimp [u]; abel
    rw [he']
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) he
  have hy : ‖y‖ ≤ ‖v‖ + ‖h‖ := by
    have hf' : y = v - f • h := by dsimp [v]; abel
    rw [hf']
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hf
  have hxs := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hys := pow_le_pow_left₀ (norm_nonneg _) hy 2
  change ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 10 * (‖u‖ ^ 2 + ‖v‖ ^ 2)
  nlinarith [sq_nonneg (‖u‖ - ‖h‖), sq_nonneg (‖v‖ - ‖h‖)]

/-- A product of shifted Maxwellian powers is bounded by a Gaussian in the two velocity variables.
-/
private theorem maxwellian_cross_shift_le {x y h : Vel d} (horth : ⟪x - y, h⟫ = 0)
    (hsize : ‖h‖ ≤ ‖x - y‖) {e f : ℝ} (he : |e| ≤ 1) (hf : |f| ≤ 1)
    {a b : ℝ} (ha : 1 / 4 ≤ a) (hb : 1 / 4 ≤ b) :
    M (x + e • h) ^ a * M (y + f • h) ^ b ≤
      ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ a *
      ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ b *
        Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / 80) := by
  have hgeom := shifted_sq_sum_le horth hsize he hf
  rw [stdMaxwellian_rpow_eq_exp, stdMaxwellian_rpow_eq_exp]
  rw [show ∀ A B a b : ℝ, (A * Real.exp a) * (B * Real.exp b) =
    A * B * Real.exp (a + b) by intros; rw [Real.exp_add]; ring]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg ‖x + e • h‖),
    mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg ‖y + f • h‖)]

/-- `min (‖h + h‖ ^ 2) 1` is bounded above by `4 * min (‖h‖ ^ 2) 1`. -/
private theorem min_norm_add_self_sq_le (h : Vel d) :
    min (‖h + h‖ ^ 2) 1 ≤ 4 * min (‖h‖ ^ 2) 1 := by
  rw [← two_smul ℝ h, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rcases le_total (‖h‖ ^ 2) 1 with hle | hle
  · rw [min_eq_left hle]
    exact (min_le_left _ _).trans_eq (by ring)
  · rw [min_eq_right hle]
    exact (min_le_right _ _).trans (by norm_num)

/-- The quarter-power difference across a symmetric displacement `x ± h`. -/
private theorem quarter_shift_sub_sq_le {A : ℝ} (hA : 0 ≤ A)
    (hdiff : ∀ v w : Vel d, (M w ^ (1 / 4 : ℝ) - M v ^ (1 / 4 : ℝ)) ^ 2 ≤
      A * min (‖w - v‖ ^ 2) 1 * (M w ^ (1 / 4 : ℝ) + M v ^ (1 / 4 : ℝ))) (x h : Vel d) :
    (M (x + h) ^ (1 / 4 : ℝ) - M (x - h) ^ (1 / 4 : ℝ)) ^ 2 ≤
      4 * A * min (‖h‖ ^ 2) 1 * (M (x + h) ^ (1 / 4 : ℝ) + M (x - h) ^ (1 / 4 : ℝ)) := by
  have hh := hdiff (x - h) (x + h)
  rw [show x + h - (x - h) = h + h by abel] at hh
  refine hh.trans ?_
  have hM (z : Vel d) : 0 ≤ M z ^ (1 / 4 : ℝ) := Real.rpow_nonneg (stdMaxwellian_pos z).le _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_norm_add_self_sq_le h) hA)
    (add_nonneg (hM _) (hM _))).trans_eq ?_
  ring

/-- The four mixed quarter/half products in the even remainder share one
Gaussian bound. -/
private theorem maxwellian_quarter_half_shift_le {x y h : Vel d} (horth : ⟪x - y, h⟫ = 0)
    (hsize : ‖h‖ ≤ ‖x - y‖) {e f a b : ℝ} (he : |e| ≤ 1) (hf : |f| ≤ 1)
    (hab : a = 1 / 4 ∧ b = 1 / 2 ∨ a = 1 / 2 ∧ b = 1 / 4) :
    M (x + e • h) ^ a * M (y + f • h) ^ b ≤
      ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ (1 / 4 : ℝ) *
        ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ (1 / 2 : ℝ) *
          Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / 80) := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact maxwellian_cross_shift_le horth hsize he hf (by norm_num) (by norm_num)
  · rw [mul_comm (((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ (1 / 4 : ℝ))]
    exact maxwellian_cross_shift_le horth hsize he hf (by norm_num) (by norm_num)

/-- The even part of the mixed Gaussian product differs from its value at
zero displacement by a square displacement times a wider Gaussian. -/
theorem exists_abs_even_maxwellian_cross_sub_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y h : Vel n, ⟪x - y, h⟫ = 0 → ‖h‖ ≤ ‖x - y‖ →
      |(stdMaxwellian n (x + h) ^ (1 / 2 : ℝ) * stdMaxwellian n (y + h) ^ (1 / 2 : ℝ) +
        stdMaxwellian n (x - h) ^ (1 / 2 : ℝ) * stdMaxwellian n (y - h) ^ (1 / 2 : ℝ)) / 2 -
        stdMaxwellian n x ^ (1 / 2 : ℝ) * stdMaxwellian n y ^ (1 / 2 : ℝ)| ≤
      C * min (‖h‖ ^ 2) 1 * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / 80) := by
  obtain ⟨A, hA, hdiff⟩ := exists_stdMaxwellian_rpow_sub_sq_le_min
    (d := n) (a := 1 / 4) (by norm_num)
  let c : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  let L := c ^ (1 / 4 : ℝ) * c ^ (1 / 2 : ℝ)
  refine ⟨16 * A * L + c, by dsimp [L, c]; positivity, fun x y h horth hsize => ?_⟩
  let a := stdMaxwellian n (x + h) ^ (1 / 4 : ℝ)
  let b := stdMaxwellian n (y + h) ^ (1 / 4 : ℝ)
  let u := stdMaxwellian n (x - h) ^ (1 / 4 : ℝ)
  let v := stdMaxwellian n (y - h) ^ (1 / 4 : ℝ)
  let P₀ := stdMaxwellian n x ^ (1 / 2 : ℝ) * stdMaxwellian n y ^ (1 / 2 : ℝ)
  let R := Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / 80)
  let w := min (‖h‖ ^ 2) 1
  have ha0 : 0 ≤ a := Real.rpow_nonneg (stdMaxwellian_pos _).le _
  have hb0 : 0 ≤ b := Real.rpow_nonneg (stdMaxwellian_pos _).le _
  have hu0 : 0 ≤ u := Real.rpow_nonneg (stdMaxwellian_pos _).le _
  have hv0 : 0 ≤ v := Real.rpow_nonneg (stdMaxwellian_pos _).le _
  have hw : 0 ≤ w := le_min (sq_nonneg _) zero_le_one
  have hs (z : Vel n) :
      (stdMaxwellian n z ^ (1 / 4 : ℝ)) ^ 2 = stdMaxwellian n z ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (stdMaxwellian_pos z).le]
    norm_num
  have hx : (a - u) ^ 2 ≤ 4 * A * w * (a + u) := quarter_shift_sub_sq_le hA hdiff x h
  have hy : (b - v) ^ 2 ≤ 4 * A * w * (b + v) := quarter_shift_sub_sq_le hA hdiff y h
  have hcross (e f p q : ℝ) (he : |e| ≤ 1) (hf : |f| ≤ 1)
      (hpq : p = 1 / 4 ∧ q = 1 / 2 ∨ p = 1 / 2 ∧ q = 1 / 4) :
      stdMaxwellian n (x + e • h) ^ p * stdMaxwellian n (y + f • h) ^ q ≤ L * R :=
    maxwellian_quarter_half_shift_le horth hsize he hf hpq
  have hone : |(1 : ℝ)| ≤ 1 := by norm_num
  have hneg : |(-1 : ℝ)| ≤ 1 := by norm_num
  have hsub (z : Vel n) : z + (-1 : ℝ) • h = z - h := by rw [neg_one_smul, sub_eq_add_neg]
  have h₁ : a * b ^ 2 ≤ L * R := by
    simpa only [a, b, hs, one_smul] using hcross 1 1 _ _ hone hone (.inl ⟨rfl, rfl⟩)
  have h₂ : u * b ^ 2 ≤ L * R := by
    simpa only [u, b, hs, one_smul, hsub] using hcross (-1) 1 _ _ hneg hone (.inl ⟨rfl, rfl⟩)
  have h₃ : u ^ 2 * b ≤ L * R := by
    simpa only [u, b, hs, one_smul, hsub] using hcross (-1) 1 _ _ hneg hone (.inr ⟨rfl, rfl⟩)
  have h₄ : u ^ 2 * v ≤ L * R := by
    simpa only [u, v, hs, hsub] using hcross (-1) (-1) _ _ hneg hneg (.inr ⟨rfl, rfl⟩)
  have hsum : (a * b - u * v) ^ 2 ≤ 32 * A * w * (L * R) := by
    have hsplit : (a * b - u * v) ^ 2 ≤
        2 * ((a - u) ^ 2 * b ^ 2 + u ^ 2 * (b - v) ^ 2) := by
      have h := sq_nonneg ((a - u) * b - u * (b - v))
      linear_combination 1 * h
    have hp := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hx (sq_nonneg b))
        (mul_le_mul_of_nonneg_left hy (sq_nonneg u))) (show 0 ≤ (2 : ℝ) by norm_num)
    have ht : 2 * (4 * A * w * (a + u) * b ^ 2 + u ^ 2 * (4 * A * w * (b + v))) =
        (8 * A * w) * (a * b ^ 2 + u * b ^ 2 + u ^ 2 * b + u ^ 2 * v) := by ring
    rw [ht] at hp
    refine hsplit.trans (hp.trans ?_)
    have h := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄)
      (show 0 ≤ 8 * A * w by positivity)
    refine h.trans_eq ?_
    ring
  have hP : P₀ ≤ c * R := by
    have h := maxwellian_cross_shift_le horth hsize
      (e := 0) (f := 0) (by norm_num) (by norm_num) (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num)
    have hc : c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) = c := by
      rw [← Real.rpow_add (by dsimp [c]; positivity),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    change P₀ ≤ c * R
    rw [← hc]
    simpa only [P₀, R, c, zero_smul, add_zero] using h
  have hmid : a * b * (u * v) = P₀ * Real.exp (-(‖h‖ ^ 2 / 2)) := by
    dsimp only [a, b, u, v, P₀]
    simp only [stdMaxwellian_rpow_eq_exp]
    change (c ^ (1 / 4 : ℝ) * _) * (c ^ (1 / 4 : ℝ) * _) *
      ((c ^ (1 / 4 : ℝ) * _) * (c ^ (1 / 4 : ℝ) * _)) =
      ((c ^ (1 / 2 : ℝ) * _) * (c ^ (1 / 2 : ℝ) * _)) * _
    have hc : c ^ (1 / 4 : ℝ) * c ^ (1 / 4 : ℝ) = c ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (by dsimp [c]; positivity)]
      norm_num
    have hcollect (k₁ k₂ k₃ k₄ a b t u : ℝ) :
        (k₁ * Real.exp a) * (k₂ * Real.exp b) *
          ((k₃ * Real.exp t) * (k₄ * Real.exp u)) =
        ((k₁ * k₂) * (k₃ * k₄)) * Real.exp ((a + b) + (t + u)) := by
      simp only [Real.exp_add]
      ring
    rw [hcollect, hc]
    have hcollect' (k a b t : ℝ) :
        ((k * Real.exp a) * (k * Real.exp b)) * Real.exp t =
        (k * k) * Real.exp (a + b + t) := by
      simp only [Real.exp_add]
      ring
    rw [hcollect']
    congr 2
    simp only [norm_add_sq_real, norm_sub_sq_real]
    ring
  have hew : 1 - Real.exp (-(‖h‖ ^ 2 / 2)) ≤ w := by
    refine le_min ?_ (sub_le_self _ (Real.exp_nonneg _))
    have hexp := Real.add_one_le_exp (-(‖h‖ ^ 2 / 2))
    nlinarith [sq_nonneg ‖h‖]
  have hew₀ : 0 ≤ 1 - Real.exp (-(‖h‖ ^ 2 / 2)) := by
    rw [sub_nonneg, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (by positivity))
  have hP₀ : 0 ≤ P₀ := mul_nonneg (Real.rpow_nonneg (stdMaxwellian_pos _).le _)
    (Real.rpow_nonneg (stdMaxwellian_pos _).le _)
  have hform : (stdMaxwellian n (x + h) ^ (1 / 2 : ℝ) * stdMaxwellian n (y + h) ^ (1 / 2 : ℝ) +
        stdMaxwellian n (x - h) ^ (1 / 2 : ℝ) *
          stdMaxwellian n (y - h) ^ (1 / 2 : ℝ)) / 2 - P₀ =
      (a * b - u * v) ^ 2 / 2 - P₀ * (1 - Real.exp (-(‖h‖ ^ 2 / 2))) := by
    rw [← hs (x + h), ← hs (y + h), ← hs (x - h), ← hs (y - h)]
    change (a ^ 2 * b ^ 2 + u ^ 2 * v ^ 2) / 2 - P₀ = _
    linear_combination hmid
  change |(_ + _) / 2 - P₀| ≤ _
  rw [hform]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (a * b - u * v) ^ 2 / 2),
    abs_of_nonneg (mul_nonneg hP₀ hew₀)]
  have hE := mul_le_mul hP hew hew₀ (by dsimp [c, R]; positivity)
  have hh := add_le_add (div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)) hE
  refine hh.trans_eq ?_
  change _ = (16 * A * L + c) * w * R
  ring

end KineticTheory.Boltzmann
