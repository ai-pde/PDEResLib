import PDEResLib.ConvexIntegration.Operators.DivergenceAlgebra
import PDEResLib.ConvexIntegration.Operators.BilinearAntidivergenceBounds
import PDEResLib.ConvexIntegration.Operators.AntidivergenceParam
import PDEResLib.ConvexIntegration.Transport.SpaceTime
import PDEResLib.ConvexIntegration.Torus.LpTools
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Very fast directional oscillations and the bilinear antidivergence `R_N` (Sections 3.4, 4.1)

The space-time Mikado functions of Modena–Sattig carry a very fast oscillating factor
`ψʲ(ν x)`, where `ψʲ` has zero mean, unit `L²` norm and does not depend on `xⱼ`. We take
`ψʲ(x) = √2 cos(2π x_σ)` for a coordinate `σ ≠ j`; then all antiderivatives are explicit:

  `oscPrim m θ k t = (2π m)^{−k} cos(2π m t + θ − k π/2)`,

the `k`-th primitive of `cos(2π m t + θ)` (`hasDerivAt_oscPrim_succ`), bounded by `m^{−k}`.
`oscDir σ m θ k x = oscPrim m θ k (x σ)` is its directional version on `𝕋^d`.

For this oscillation the bilinear antidivergence `R_N` of (3.7) becomes, with
`∂_σ^k = pdIter σ k` and `G_k = oscDir σ m θ k`,

  `R_N f = (Σ_{k<N} (−1)^k ∂_σ^k f · G_{k+1}) e_σ + antidiv ((−1)^N ∂_σ^N f · G_N)`,

using the library's `antidiv` (which needs no Calderón–Zygmund theory). Main results:
* `div_dirAntidiv` (**Lemma 3.5(i)**): `div R_N f = f G₀ − ⨍ f G₀`;
* `eLpNorm_dirAntidiv_le` (**(3.10)**): `‖R_N f‖_{L^p} ≤ Σ_{k<N} m^{−k−1} ‖∂_σ^k f‖_{L^p}
  + 2 d m^{−N} ‖∂_σ^N f‖_{L^p}`;
* `eLpNorm_pd_dirAntidiv_le`: the analogous bound for `∂ᵢ R_N f` (replacing Lemma 3.5(ii));
* `eLpNorm_pdIter_mul_le`: the Leibniz bound `‖∂_σ^k (b h)‖_{L^p} ≤ 2^k B H Λ^k` when
  `|∂_σ^i b| ≤ B` and `‖∂_σ^i h‖_{L^p} ≤ H Λ^i` for `i ≤ k` (`Λ ≥ 1`).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration

/-! ### The one-dimensional oscillation and its primitives -/

/-- `oscPrim m θ k t = (2π m)^{−k} cos(2π m t + θ − k π/2)`. -/
noncomputable def oscPrim (m : ℕ) (θ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (2 * Real.pi * m)⁻¹ ^ k * Real.cos (2 * Real.pi * m * t + θ - k * (Real.pi / 2))

section oscPrim

variable {m : ℕ} {θ : ℝ}

/-- `oscPrim m θ k` is smooth. -/
theorem contDiff_oscPrim (m : ℕ) (θ : ℝ) (k : ℕ) : ContDiff ℝ ∞ (oscPrim m θ k) := by
  unfold oscPrim; fun_prop

/-- `oscPrim m θ k` has period `1`. -/
theorem oscPrim_periodic (m : ℕ) (θ : ℝ) (k : ℕ) : Function.Periodic (oscPrim m θ k) 1 := by
  intro t
  unfold oscPrim
  have : 2 * Real.pi * m * (t + 1) + θ - k * (Real.pi / 2)
      = (2 * Real.pi * m * t + θ - k * (Real.pi / 2)) + m * (2 * Real.pi) := by ring
  rw [this, Real.cos_add_nat_mul_two_pi]

/-- The derivative of `oscPrim m θ k` at `t` is `(2 * Real.pi * m)⁻¹ ^ k * (-Real.sin (2 * Real.pi
* m * t + θ - k * (Real.pi / 2)) * (2 * Real.pi * m))`. -/
theorem hasDerivAt_oscPrim_aux (m : ℕ) (θ : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (oscPrim m θ k) ((2 * Real.pi * m)⁻¹ ^ k *
      (-Real.sin (2 * Real.pi * m * t + θ - k * (Real.pi / 2)) * (2 * Real.pi * m))) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * m * t + θ - k * (Real.pi / 2))
      (2 * Real.pi * m) t := by
    simpa using (((hasDerivAt_id t).const_mul (2 * Real.pi * m)).add_const θ).sub_const
      ((k : ℝ) * (Real.pi / 2))
  exact h1.cos.const_mul _

/-- `(oscPrim m θ (k+1))' = oscPrim m θ k`. -/
theorem hasDerivAt_oscPrim_succ (hm : m ≠ 0) (k : ℕ) (t : ℝ) :
    HasDerivAt (oscPrim m θ (k + 1)) (oscPrim m θ k t) t := by
  convert hasDerivAt_oscPrim_aux m θ (k + 1) t using 1
  have hm' : (2 * Real.pi * m) ≠ 0 := by
    have : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    positivity
  unfold oscPrim
  have : 2 * Real.pi * m * t + θ - ((k + 1 : ℕ) : ℝ) * (Real.pi / 2)
      = (2 * Real.pi * m * t + θ - k * (Real.pi / 2)) - Real.pi / 2 := by push_cast; ring
  rw [this, Real.sin_sub_pi_div_two, pow_succ]
  field_simp

/-- `(oscPrim m θ k)' = 2π m · oscPrim m (θ + π/2) k`. -/
theorem hasDerivAt_oscPrim (m : ℕ) (θ : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (oscPrim m θ k) (2 * Real.pi * m * oscPrim m (θ + Real.pi / 2) k t) t := by
  convert hasDerivAt_oscPrim_aux m θ k t using 1
  unfold oscPrim
  have : 2 * Real.pi * m * t + (θ + Real.pi / 2) - k * (Real.pi / 2)
      = (2 * Real.pi * m * t + θ - k * (Real.pi / 2)) + Real.pi / 2 := by ring
  rw [this, Real.cos_add_pi_div_two]
  ring

/-- If `m ≠ 0`, then the absolute value of `oscPrim m θ k t` is bounded above by `((m : ℝ)⁻¹) ^
k`. -/
theorem abs_oscPrim_le (hm : m ≠ 0) (k : ℕ) (t : ℝ) : |oscPrim m θ k t| ≤ ((m : ℝ)⁻¹) ^ k := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h1 : (2 * Real.pi * m)⁻¹ ≤ (m : ℝ)⁻¹ := by
    apply inv_anti₀ hm0
    nlinarith [Real.two_le_pi]
  unfold oscPrim
  rw [abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi * m)⁻¹)]
  calc (2 * Real.pi * m)⁻¹ ^ k * |Real.cos _| ≤ (2 * Real.pi * m)⁻¹ ^ k * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
    _ ≤ (m : ℝ)⁻¹ ^ k := by rw [mul_one]; exact pow_le_pow_left₀ (by positivity) h1 k

/-- `oscPrim m 0 0 t = cos(2π m t)`. -/
theorem oscPrim_zero_zero (m : ℕ) (t : ℝ) : oscPrim m 0 0 t = Real.cos (2 * Real.pi * m * t) := by
  simp [oscPrim]

/-- `2 cos²(2π m t) − 1 = cos(2π (2m) t)`. -/
theorem two_mul_oscPrim_sq_sub_one (m : ℕ) (t : ℝ) :
    2 * oscPrim m 0 0 t ^ 2 - 1 = oscPrim (2 * m) 0 0 t := by
  rw [oscPrim_zero_zero, oscPrim_zero_zero, ← Real.cos_two_mul]
  congr 1; push_cast; ring

/-- `∫ t in Ico (0 : ℝ) 1, g t` is the integral `∫ t in (0 : ℝ)..1, g t`. -/
theorem setIntegral_Ico_eq_intervalIntegral (g : ℝ → ℝ) :
    ∫ t in Ico (0 : ℝ) 1, g t = ∫ t in (0 : ℝ)..1, g t := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioc]

/-- If `m ≠ 0`, then `∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * m * t)` vanishes. -/
theorem intervalIntegral_cos_mul (hm : m ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * m * t) = 0 := by
  have hc : (2 * Real.pi * m) ≠ 0 := by
    have : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    positivity
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hc, integral_cos]
  have : 2 * Real.pi * m * 1 = ((2 * m : ℕ) : ℝ) * Real.pi := by push_cast; ring
  rw [this, Real.sin_nat_mul_pi]
  simp

/-- `∫₀¹ cos(2π m t) dt = 0` and `∫₀¹ 2 cos²(2π m t) dt = 1` for `m ≠ 0`. -/
theorem integral_oscPrim_zero_zero (hm : m ≠ 0) :
    ∫ t in Ico (0 : ℝ) 1, oscPrim m 0 0 t = 0 := by
  rw [setIntegral_Ico_eq_intervalIntegral]
  simp_rw [oscPrim_zero_zero]
  exact intervalIntegral_cos_mul hm

/-- If `m ≠ 0`, then `∫ t in Ico (0 : ℝ) 1, 2 * oscPrim m 0 0 t ^ 2` equals one. -/
theorem integral_two_mul_oscPrim_sq (hm : m ≠ 0) :
    ∫ t in Ico (0 : ℝ) 1, 2 * oscPrim m 0 0 t ^ 2 = 1 := by
  rw [setIntegral_Ico_eq_intervalIntegral]
  have : ∀ t, 2 * oscPrim m 0 0 t ^ 2 = 1 + Real.cos (2 * Real.pi * ((2 * m : ℕ) : ℝ) * t) := by
    intro t
    rw [← oscPrim_zero_zero, ← two_mul_oscPrim_sq_sub_one]; ring
  simp_rw [this]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral_cos_mul (by omega)]
  simp

end oscPrim


/-! ### Directional oscillations on the torus -/

variable {d : ℕ}

/-- `oscDir σ m θ k x = oscPrim m θ k (x σ)`. -/
noncomputable def oscDir (σ : Fin d) (m : ℕ) (θ : ℝ) (k : ℕ) (x : Fin d → ℝ) : ℝ :=
  oscPrim m θ k (x σ)

/-- Partial derivatives of a function of one coordinate. -/
theorem pd_comp_apply {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (i σ : Fin d)
    (x : Fin d → ℝ) :
    pd i (fun y => g (y σ)) x = g' (x σ) * (Pi.single i (1 : ℝ) : Fin d → ℝ) σ := by
  have h := (hg (x σ)).comp_hasFDerivAt (f := fun y : Fin d → ℝ => y σ) x
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin d => ℝ) σ x)
  rw [pd_apply, show (fun y : Fin d → ℝ => g (y σ)) = g ∘ fun y => y σ from rfl, h.fderiv]
  simp

section oscDir

variable {σ : Fin d} {m : ℕ} {θ : ℝ}

/-- `oscDir σ m θ k` is smooth. -/
theorem contDiff_oscDir (σ : Fin d) (m : ℕ) (θ : ℝ) (k : ℕ) : ContDiff ℝ ∞ (oscDir σ m θ k) :=
  (contDiff_oscPrim m θ k).comp (contDiff_apply ℝ (fun _ => ℝ) σ)

/-- `oscDir σ m θ k` is periodic. -/
theorem isPeriodic_oscDir (σ : Fin d) (m : ℕ) (θ : ℝ) (k : ℕ) : IsPeriodic (oscDir σ m θ k) := by
  intro z x
  have h := ((oscPrim_periodic m θ k).int_mul (z σ)) (x σ)
  simp only [oscDir, latticePt, Pi.add_apply]
  simpa using h

/-- If `m ≠ 0`, then the partial derivative of `oscDir σ m θ (k + 1)` in direction `σ` equals
`oscDir σ m θ k`. -/
theorem pd_oscDir_succ (hm : m ≠ 0) (k : ℕ) : pd σ (oscDir σ m θ (k + 1)) = oscDir σ m θ k := by
  funext x
  rw [show oscDir σ m θ (k + 1) = fun y => oscPrim m θ (k + 1) (y σ) from rfl,
    pd_comp_apply (hasDerivAt_oscPrim_succ hm k) σ σ x]
  simp [oscDir]

/-- The partial derivative of `oscDir σ m θ k` in direction `σ` is given pointwise by `fun x => 2
* Real.pi * m * oscDir σ m (θ + Real.pi / 2) k x`. -/
theorem pd_oscDir_self (k : ℕ) :
    pd σ (oscDir σ m θ k) = fun x => 2 * Real.pi * m * oscDir σ m (θ + Real.pi / 2) k x := by
  funext x
  rw [show oscDir σ m θ k = fun y => oscPrim m θ k (y σ) from rfl,
    pd_comp_apply (hasDerivAt_oscPrim m θ k) σ σ x]
  simp [oscDir]

/-- If `i ≠ σ`, then the partial derivative of `oscDir σ m θ k` in direction `i` vanishes. -/
theorem pd_oscDir_of_ne {i : Fin d} (hi : i ≠ σ) (k : ℕ) : pd i (oscDir σ m θ k) = 0 := by
  funext x
  rw [show oscDir σ m θ k = fun y => oscPrim m θ k (y σ) from rfl,
    pd_comp_apply (hasDerivAt_oscPrim m θ k) i σ x]
  simp [Ne.symm hi]

/-- If `m ≠ 0`, then the absolute value of `oscDir σ m θ k x` is bounded above by `((m : ℝ)⁻¹) ^
k`. -/
theorem abs_oscDir_le (hm : m ≠ 0) (k : ℕ) (x : Fin d → ℝ) :
    |oscDir σ m θ k x| ≤ ((m : ℝ)⁻¹) ^ k := abs_oscPrim_le hm k _

/-- `|∂ᵢ G_k| ≤ 2π m · m^{−k}` for every direction `i`. -/
theorem abs_pd_oscDir_le (hm : m ≠ 0) (i : Fin d) (k : ℕ) (x : Fin d → ℝ) :
    |pd i (oscDir σ m θ k) x| ≤ 2 * Real.pi * m * ((m : ℝ)⁻¹) ^ k := by
  rw [show oscDir σ m θ k = fun y => oscPrim m θ k (y σ) from rfl,
    pd_comp_apply (hasDerivAt_oscPrim m θ k) i σ x]
  have h1 : |(Pi.single i (1 : ℝ) : Fin d → ℝ) σ| ≤ 1 := by
    rw [Pi.single_apply]; split_ifs <;> simp
  have h2 := abs_oscPrim_le (θ := θ + Real.pi / 2) hm k (x σ)
  have h3 : (0 : ℝ) ≤ 2 * Real.pi * m := by positivity
  rw [abs_mul, abs_mul, abs_of_nonneg h3]
  calc 2 * Real.pi * m * |oscPrim m (θ + Real.pi / 2) k (x σ)| * |(Pi.single i (1 : ℝ) : Fin d → ℝ) σ|
      ≤ 2 * Real.pi * m * |oscPrim m (θ + Real.pi / 2) k (x σ)| * 1 := by gcongr
    _ ≤ 2 * Real.pi * m * ((m : ℝ)⁻¹) ^ k := by rw [mul_one]; gcongr

end oscDir

/-! ### Iterated directional derivatives -/

/-- `∂_σ^k f`. -/
noncomputable def pdIter (σ : Fin d) (k : ℕ) (f : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  (pd σ)^[k] f

section pdIter

variable {σ : Fin d} {f : (Fin d → ℝ) → ℝ}

/-- `pdIter σ 0 f` equals `f`. -/
theorem pdIter_zero (σ : Fin d) (f : (Fin d → ℝ) → ℝ) : pdIter σ 0 f = f := rfl

/-- `pdIter σ (k + 1) f` equals the partial derivative of `pdIter σ k f` in direction `σ`. -/
theorem pdIter_succ (σ : Fin d) (k : ℕ) (f : (Fin d → ℝ) → ℝ) :
    pdIter σ (k + 1) f = pd σ (pdIter σ k f) := Function.iterate_succ_apply' _ _ _

/-- `pdIter σ (k + 1) f` equals `pdIter σ k (pd σ f)`. -/
theorem pdIter_succ' (σ : Fin d) (k : ℕ) (f : (Fin d → ℝ) → ℝ) :
    pdIter σ (k + 1) f = pdIter σ k (pd σ f) := Function.iterate_succ_apply _ _ _

/-- If `f` is smooth, then `pdIter σ k f` is smooth. -/
theorem contDiff_pdIter (hf : ContDiff ℝ ∞ f) (k : ℕ) : ContDiff ℝ ∞ (pdIter σ k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [pdIter_succ]; exact contDiff_pd_smooth ih σ

/-- If `f` is periodic, then `ConvexIntegration.pdIter σ k f` is periodic. -/
theorem IsPeriodic.pdIter (hf : IsPeriodic f) (k : ℕ) : IsPeriodic (ConvexIntegration.pdIter σ k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [pdIter_succ]; exact ih.pd σ

/-- If `F` is smooth and periodic, then the map `fun t => ConvexIntegration.pdIter σ k (F t)` is
smooth and periodic. -/
theorem _root_.ConvexIntegration.IsSmoothPeriodic.pdIter {F : ℝ → (Fin d → ℝ) → ℝ}
    (hF : IsSmoothPeriodic F) (σ : Fin d) (k : ℕ) :
    IsSmoothPeriodic fun t => ConvexIntegration.pdIter σ k (F t) := by
  induction k with
  | zero => exact hF
  | succ k ih => simp_rw [pdIter_succ]; exact ih.pd σ

/-- If `f` is twice continuously differentiable, then `pd i (pd j f) x` equals `fderiv ℝ (fderiv ℝ
f) x (Pi.single i 1) (Pi.single j 1)`. -/
theorem pd_pd_eq_fderiv_fderiv (hf : ContDiff ℝ 2 f) (i j : Fin d) (x : Fin d → ℝ) :
    pd i (pd j f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have h := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Fin d → ℝ)).hasFDerivAt.comp x hd
  have he : pd j f = (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Fin d → ℝ)) ∘ fderiv ℝ f := by
    funext y; rfl
  rw [pd_apply, he, h.fderiv]
  rfl

/-- Partial derivatives of a `C²` function commute. -/
theorem pd_comm (hf : ContDiff ℝ 2 f) (i j : Fin d) : pd i (pd j f) = pd j (pd i f) := by
  funext x
  rw [pd_pd_eq_fderiv_fderiv hf, pd_pd_eq_fderiv_fderiv hf]
  exact ContDiffAt.isSymmSndFDerivAt (hf.contDiffAt (x := x)) (by simp) _ _

/-- If `f` is smooth, then the partial derivative of `pdIter σ k f` in direction `i` equals
`pdIter σ k (pd i f)`. -/
theorem pd_pdIter_comm (hf : ContDiff ℝ ∞ f) (i : Fin d) (k : ℕ) :
    pd i (pdIter σ k f) = pdIter σ k (pd i f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pdIter_succ, pdIter_succ, ← ih,
      pd_comm ((contDiff_pdIter hf k).of_le (by norm_cast))]

/-- If `f` is smooth and `g` is smooth, then `pdIter σ k` preserves addition. -/
theorem pdIter_add {g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    pdIter σ k (f + g) = pdIter σ k f + pdIter σ k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pdIter_succ, pdIter_succ, pdIter_succ, ih,
      pd_add ((contDiff_pdIter hf k).differentiable (by simp))
        ((contDiff_pdIter hg k).differentiable (by simp))]

/-- **Leibniz bound**: if `|∂_σ^i b| ≤ B` and `‖∂_σ^i h‖_{L^p} ≤ H Λ^i` for `i ≤ k`, with
`Λ ≥ 1`, then `‖∂_σ^k (b h)‖_{L^p} ≤ 2^k B H Λ^k`. -/
theorem eLpNorm_pdIter_mul_le {b h : (Fin d → ℝ) → ℝ} (hb : ContDiff ℝ ∞ b) (hbp : IsPeriodic b)
    (hh : ContDiff ℝ ∞ h) {p : ℝ≥0∞} (hp : 1 ≤ p) (k : ℕ) {B H Λ : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H) (hΛ : 1 ≤ Λ)
    (hbB : ∀ i ≤ k, ∀ x, |pdIter σ i b x| ≤ B)
    (hhH : ∀ i ≤ k, eLpNorm (pdIter σ i h) p (vol (Fin d)) ≤ ENNReal.ofReal (H * Λ ^ i)) :
    eLpNorm (pdIter σ k fun x => b x * h x) p (vol (Fin d))
      ≤ ENNReal.ofReal (2 ^ k * B * H * Λ ^ k) := by
  induction k generalizing b h H with
  | zero =>
    have h0 := eLpNorm_mul_le_of_abs_le_of_continuous (F := h) hbp hb.continuous hh.continuous hB (fun x => hbB 0 le_rfl x) p
    have h1 : eLpNorm h p (vol (Fin d)) ≤ ENNReal.ofReal H := by simpa [pdIter_zero] using hhH 0 le_rfl
    calc eLpNorm (pdIter σ 0 fun x => b x * h x) p (vol (Fin d))
        ≤ ENNReal.ofReal B * eLpNorm h p (vol (Fin d)) := h0
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal H := by gcongr
      _ = ENNReal.ofReal (2 ^ 0 * B * H * Λ ^ 0) := by
        rw [← ENNReal.ofReal_mul hB]; congr 1; ring
  | succ k ih =>
    have hbd : Differentiable ℝ b := hb.differentiable (by simp)
    have hhd : Differentiable ℝ h := hh.differentiable (by simp)
    have hpb := contDiff_pd_smooth hb σ
    have hph := contDiff_pd_smooth hh σ
    have hΛ0 : 0 ≤ Λ := by linarith
    have e : (pdIter σ (k + 1) fun x => b x * h x)
        = pdIter σ k (fun x => pd σ b x * h x) + pdIter σ k (fun x => b x * pd σ h x) := by
      rw [pdIter_succ', show (fun x => b x * h x) = b * h from rfl, pd_mul hbd hhd]
      exact pdIter_add (hpb.mul hh) (hb.mul hph) k
    rw [e]
    have h1 := ih hpb (hbp.pd σ) hh hH
      (fun i hi x => by rw [← pdIter_succ']; exact hbB (i + 1) (by omega) x)
      (fun i hi => hhH i (by omega))
    have h2 := ih hb hbp hph (mul_nonneg hH hΛ0) (H := H * Λ)
      (fun i hi x => hbB i (by omega) x)
      (fun i hi => by
        rw [← pdIter_succ']
        calc _ ≤ _ := hhH (i + 1) (by omega)
          _ = _ := by ring_nf)
    have hX : 0 ≤ 2 ^ k * B * H * Λ ^ k := by positivity
    calc eLpNorm (pdIter σ k (fun x => pd σ b x * h x) + pdIter σ k (fun x => b x * pd σ h x)) p
          (vol (Fin d))
        ≤ eLpNorm (pdIter σ k fun x => pd σ b x * h x) p (vol (Fin d))
          + eLpNorm (pdIter σ k fun x => b x * pd σ h x) p (vol (Fin d)) :=
          eLpNorm_add_le hp
      _ ≤ ENNReal.ofReal (2 ^ k * B * H * Λ ^ k) + ENNReal.ofReal (2 ^ k * B * (H * Λ) * Λ ^ k) :=
          add_le_add h1 h2
      _ = ENNReal.ofReal (2 ^ k * B * H * Λ ^ k + 2 ^ k * B * (H * Λ) * Λ ^ k) :=
          (ENNReal.ofReal_add hX (by positivity)).symm
      _ ≤ ENNReal.ofReal (2 ^ (k + 1) * B * H * Λ ^ (k + 1)) := by
          apply ENNReal.ofReal_le_ofReal
          have := mul_le_mul_of_nonneg_left hΛ hX
          rw [pow_succ, pow_succ]
          nlinarith

end pdIter

/-! ### The directional bilinear antidivergence `R_N` -/

/-- `R_N f = (Σ_{k<N} (−1)^k ∂_σ^k f · G_{k+1}) e_σ + antidiv ((−1)^N ∂_σ^N f · G_N)`, the
bilinear antidivergence (3.7) of `f` and the oscillation `G₀ = cos(2π m x_σ + θ)`. -/
noncomputable def dirAntidiv (σ : Fin d) (m : ℕ) (θ : ℝ) (N : ℕ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * pdIter σ k f x * oscDir σ m θ (k + 1) x) • unitVec σ
    + antidiv (fun y => (-1 : ℝ) ^ N * pdIter σ N f y * oscDir σ m θ N y) x

/-! #### Auxiliary lemmas -/

/-- If `g` is differentiable, then the partial derivative of `fun x => g x • v` in direction `i`
is given pointwise by `fun x => pd i g x • v`. -/
theorem pd_smul_const {g : (Fin d → ℝ) → ℝ} (hg : Differentiable ℝ g) (v : Fin d → ℝ) (i : Fin d) :
    pd i (fun x => g x • v) = fun x => pd i g x • v := by
  funext x
  simp only [pd_apply]
  rw [fderiv_smul_const (hg x)]
  simp

/-- The divergence of `fun x => g x • unitVec σ` equals the partial derivative of `g` in direction
`σ`. -/
theorem div_smul_unitVec {g : (Fin d → ℝ) → ℝ} (σ : Fin d) :
    div (fun x => g x • unitVec σ) = pd σ g := by
  funext x
  unfold div
  rw [Finset.sum_eq_single σ]
  · have : (fun y => (g y • unitVec σ) σ) = g := by funext y; simp
    rw [this]
  · intro i _ hi
    have : (fun y => (g y • unitVec σ) i) = fun _ => 0 := by funext y; simp [hi]
    rw [this, pd_const]; rfl
  · intro h; exact absurd (Finset.mem_univ σ) h

/-- If `u` is differentiable and `v` is differentiable, then `pd i (fun y => c * u y * v y) x`
equals `c * (pd i u x * v x + u x * pd i v x)`. -/
theorem pd_const_mul_mul {u v : (Fin d → ℝ) → ℝ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (c : ℝ) (i : Fin d) (x : Fin d → ℝ) :
    pd i (fun y => c * u y * v y) x = c * (pd i u x * v x + u x * pd i v x) := by
  have e : (fun y => c * u y * v y) = c • (u * v) := by funext y; simp [mul_assoc]
  rw [e, pd_const_smul (hu.mul hv), pd_mul hu hv]
  rfl

/-- Assume `φ` is periodic, `φ` is continuous, `0 ≤ K`, and `∀ x, |φ x| ≤ K`. Then the $L^{p}$
seminorm of `fun x => (-1 : ℝ) ^ k * u x * φ x` for `vol (Fin d)` is bounded above by
`ENNReal.ofReal K * eLpNorm u p (vol (Fin d))`. -/
theorem eLpNorm_sign_mul_le {u φ : (Fin d → ℝ) → ℝ} (hφ : IsPeriodic φ) (hφc : Continuous φ)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |φ x| ≤ K) (k : ℕ) (p : ℝ≥0∞) :
    PDEResLib.eLpNormWithoutMeasurability (fun x => (-1 : ℝ) ^ k * u x * φ x) p (vol (Fin d))
      ≤ ENNReal.ofReal K * PDEResLib.eLpNormWithoutMeasurability u p (vol (Fin d)) := by
  have e : (fun x => (-1 : ℝ) ^ k * u x * φ x) = fun x => ((-1 : ℝ) ^ k * φ x) * u x := by
    funext x; ring
  rw [e]
  refine eLpNorm_mul_le_of_abs_le (φ := fun x => (-1 : ℝ) ^ k * φ x) (fun z x => by simp only [hφ z x])
    (continuous_const.mul hφc)
    hK0 (fun x => ?_) p
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hK x

private theorem eLpNorm_sign_mul_le_of_continuous {u φ : (Fin d → ℝ) → ℝ}
    (hφ : IsPeriodic φ) (hφc : Continuous φ) (hu : Continuous u)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |φ x| ≤ K) (k : ℕ) (p : ℝ≥0∞) :
    eLpNorm (fun x => (-1 : ℝ) ^ k * u x * φ x) p (vol (Fin d))
      ≤ ENNReal.ofReal K * eLpNorm u p (vol (Fin d)) := by
  have hm : AEStronglyMeasurable (fun x => (-1 : ℝ) ^ k * u x * φ x) (vol (Fin d)) :=
    ((continuous_const.mul hu).mul hφc).aestronglyMeasurable
  simpa only [PDEResLib.eLpNormWithoutMeasurability_eq hm,
    PDEResLib.eLpNormWithoutMeasurability_eq hu.aestronglyMeasurable] using
    eLpNorm_sign_mul_le (u := u) hφ hφc hK0 hK k p

/-- If `m ≠ 0`, then the nonnegative extended-real value of `((m : ℝ)⁻¹) ^ k` equals `((m :
ℝ≥0∞)⁻¹) ^ k`. -/
theorem ofReal_inv_natCast_pow {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    ENNReal.ofReal (((m : ℝ)⁻¹) ^ k) = ((m : ℝ≥0∞)⁻¹) ^ k := by
  have : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos this, ENNReal.ofReal_natCast]

/-- The $L^{p}$ seminorm of `fun x => g x • unitVec σ` for `vol (Fin d)` is bounded above by the
$L^{p}$ seminorm of `g` for `vol (Fin d)`. -/
theorem eLpNorm_smul_unitVec_le (g : (Fin d → ℝ) → ℝ) (σ : Fin d) (p : ℝ≥0∞) :
    PDEResLib.eLpNormWithoutMeasurability (fun x => g x • unitVec σ) p (vol (Fin d)) ≤ PDEResLib.eLpNormWithoutMeasurability g p (vol (Fin d)) := by
  refine PDEResLib.eLpNormWithoutMeasurability_mono_eNorm_ae (Eventually.of_forall fun x => ?_)
  rw [← ofReal_norm, ← ofReal_norm, norm_smul]
  apply ENNReal.ofReal_le_ofReal
  have : ‖(unitVec σ : Fin d → ℝ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      rw [unitVec_apply]; split_ifs <;> simp
  exact mul_le_of_le_one_right (norm_nonneg _) this

private theorem eLpNorm_smul_unitVec_le_of_continuous {g : (Fin d → ℝ) → ℝ}
    (hg : Continuous g) (σ : Fin d) (p : ℝ≥0∞) :
    eLpNorm (fun x => g x • unitVec σ) p (vol (Fin d)) ≤ eLpNorm g p (vol (Fin d)) := by
  have hm : AEStronglyMeasurable (fun x => g x • unitVec σ) (vol (Fin d)) :=
    (hg.smul continuous_const).aestronglyMeasurable
  simpa only [PDEResLib.eLpNormWithoutMeasurability_eq hm,
    PDEResLib.eLpNormWithoutMeasurability_eq hg.aestronglyMeasurable] using eLpNorm_smul_unitVec_le g σ p

/-- Assume `u` is continuous, `v` is continuous, and `1 ≤ p`. Then the $L^{p}$ seminorm of `fun x
=> u x + v x` for `vol (Fin d)` is bounded above by `eLpNorm u p (vol (Fin d)) + eLpNorm v p (vol
(Fin d))`. -/
theorem eLpNorm_fun_add_le {u v : (Fin d → ℝ) → ℝ} (hu : Continuous u) (hv : Continuous v)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => u x + v x) p (vol (Fin d))
      ≤ eLpNorm u p (vol (Fin d)) + eLpNorm v p (vol (Fin d)) :=
  eLpNorm_add_le hp

section dirAntidiv

variable {σ : Fin d} {m : ℕ} {θ : ℝ} {N : ℕ} {f : (Fin d → ℝ) → ℝ}

/-- If `f` is smooth, then the map `fun x => c * pdIter σ k f x * oscDir σ m θ j x` is smooth. -/
theorem contDiff_dirTerm (hf : ContDiff ℝ ∞ f) (c : ℝ) (k j : ℕ) :
    ContDiff ℝ ∞ (fun x => c * pdIter σ k f x * oscDir σ m θ j x) :=
  (contDiff_const.mul (contDiff_pdIter hf k)).mul (contDiff_oscDir σ m θ j)

/-- If `f` is periodic, then the map `fun x => c * pdIter σ k f x * oscDir σ m θ j x` is periodic.
-/
theorem isPeriodic_dirTerm (hf : IsPeriodic f) (c : ℝ) (k j : ℕ) :
    IsPeriodic (fun x => c * pdIter σ k f x * oscDir σ m θ j x) :=
  ((IsPeriodic.const c).mul (IsPeriodic.pdIter hf k)).mul (isPeriodic_oscDir σ m θ j)

/-- If `f` is smooth, then `(fun x => ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * pdIter σ k f x * oscDir
σ m θ (k + 1) x)` is smooth. -/
theorem contDiff_dirSum (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ k * pdIter σ k f x * oscDir σ m θ (k + 1) x) :=
  ContDiff.sum fun k _ => contDiff_dirTerm hf _ k (k + 1)

/-- `dirAntidiv σ m θ N f` equals `(fun x => (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * pdIter σ k f x
* oscDir σ m θ (k + 1) x) • unitVec σ) + antidiv (fun y => (-1 : ℝ) ^ N * pdIter σ N f y * oscDir
σ m θ N y)`. -/
theorem dirAntidiv_eq (σ : Fin d) (m : ℕ) (θ : ℝ) (N : ℕ) (f : (Fin d → ℝ) → ℝ) :
    dirAntidiv σ m θ N f
      = (fun x => (∑ k ∈ Finset.range N,
          (-1 : ℝ) ^ k * pdIter σ k f x * oscDir σ m θ (k + 1) x) • unitVec σ)
        + antidiv (fun y => (-1 : ℝ) ^ N * pdIter σ N f y * oscDir σ m θ N y) := rfl

/-- If `f` is smooth, then `dirAntidiv σ m θ N f` is smooth. -/
theorem contDiff_dirAntidiv (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dirAntidiv σ m θ N f) := by
  rw [dirAntidiv_eq]
  exact ((contDiff_dirSum hf).smul contDiff_const).add
    (contDiff_antidiv_smooth (contDiff_dirTerm hf _ N N))

/-- If `f` is periodic and `f` is smooth, then `ConvexIntegration.dirAntidiv σ m θ N f` is
periodic. -/
theorem IsPeriodic.dirAntidiv (hf : IsPeriodic f) (hfc : ContDiff ℝ ∞ f) :
    IsPeriodic (ConvexIntegration.dirAntidiv σ m θ N f) := by
  rw [dirAntidiv_eq]
  have hS : IsPeriodic (fun x => ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ k * ConvexIntegration.pdIter σ k f x * oscDir σ m θ (k + 1) x) :=
    IsPeriodic.sum _ fun k _ => isPeriodic_dirTerm hf _ k (k + 1)
  exact (hS.comp' fun a => a • unitVec σ).add
    ((isPeriodic_dirTerm hf _ N N).antidiv (contDiff_dirTerm hfc _ N N).continuous)

/-- If `F` is smooth and periodic, then the map `fun t => dirAntidiv σ m θ N (F t)` is smooth and
periodic. -/
theorem isSmoothPeriodic_dirAntidiv {F : ℝ → (Fin d → ℝ) → ℝ} (hF : IsSmoothPeriodic F) :
    IsSmoothPeriodic fun t => dirAntidiv σ m θ N (F t) := by
  have hT : ∀ (c : ℝ) (k j : ℕ), IsSmoothPeriodic fun t x =>
      c * pdIter σ k (F t) x * oscDir σ m θ j x := fun c k j =>
    ((IsSmoothPeriodic.const c).mul (hF.pdIter σ k)).mul
      (IsSmoothPeriodic.ofSpace (contDiff_oscDir σ m θ j) (isPeriodic_oscDir σ m θ j))
  have hS : IsSmoothPeriodic fun t x => ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ k * pdIter σ k (F t) x * oscDir σ m θ (k + 1) x :=
    IsSmoothPeriodic.sum _ fun k _ => hT _ k (k + 1)
  have hH := hT ((-1 : ℝ) ^ N) N N
  have hA : IsSmoothPeriodic fun t x =>
      antidiv (fun y => (-1 : ℝ) ^ N * pdIter σ N (F t) y * oscDir σ m θ N y) x :=
    ⟨contDiff_antidiv_param (H := fun t y => (-1 : ℝ) ^ N * pdIter σ N (F t) y *
      oscDir σ m θ N y) hH.contDiff, fun t => (hH.periodic t).antidiv (hH.continuous_slice t)⟩
  exact (hS.smul (IsSmoothPeriodic.const (unitVec σ))).add hA

/-- `R_0 f = antidiv (f G₀)`. -/
theorem dirAntidiv_zero (f : (Fin d → ℝ) → ℝ) :
    dirAntidiv σ m θ 0 f = antidiv fun y => f y * oscDir σ m θ 0 y := by
  funext x
  simp [dirAntidiv, pdIter_zero]

/-- Integration by parts: `∫ (−1)^N ∂_σ^N f · G_N = ∫ f G₀`. -/
theorem integral_pdIter_mul_oscDir {n : ℕ} {σ : Fin (n + 1)} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : IsPeriodic f) (hfc : ContDiff ℝ ∞ f) (hm : m ≠ 0) (N : ℕ) :
    ∫ y, (-1 : ℝ) ^ N * pdIter σ N f y * oscDir σ m θ N y ∂(vol (Fin (n + 1)))
      = ∫ y, f y * oscDir σ m θ 0 y ∂(vol (Fin (n + 1))) := by
  induction N with
  | zero => simp [pdIter_zero]
  | succ N ih =>
    rw [← ih]
    have hibp := integral_mul_pd (f := pdIter σ N f) (g := oscDir σ m θ (N + 1))
      ((contDiff_pdIter hfc N).of_le (by norm_cast))
      ((contDiff_oscDir σ m θ (N + 1)).of_le (by norm_cast))
      (IsPeriodic.pdIter hf N) (isPeriodic_oscDir σ m θ (N + 1)) σ
    rw [pd_oscDir_succ hm, ← pdIter_succ] at hibp
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_const_mul, hibp, pow_succ]
    ring

/-- **Lemma 3.5(i)**: `div R_N f = f G₀ − ⨍ f G₀`. -/
theorem div_dirAntidiv {n : ℕ} {σ : Fin (n + 1)} {f : (Fin (n + 1) → ℝ) → ℝ} (hf : IsPeriodic f)
    (hfc : ContDiff ℝ ∞ f) (hm : m ≠ 0) (N : ℕ) :
    div (dirAntidiv σ m θ N f)
      = fun x => f x * oscDir σ m θ 0 x - ∫ y, f y * oscDir σ m θ 0 y ∂(vol (Fin (n + 1))) := by
  have hh := contDiff_dirTerm (σ := σ) (m := m) (θ := θ) hfc ((-1 : ℝ) ^ N) N N
  have hhp := isPeriodic_dirTerm (σ := σ) (m := m) (θ := θ) hf ((-1 : ℝ) ^ N) N N
  have hS := contDiff_dirSum (σ := σ) (m := m) (θ := θ) (N := N) hfc
  have hSd : Differentiable ℝ (fun x => (∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ k * pdIter σ k f x * oscDir σ m θ (k + 1) x) • unitVec σ) :=
    (hS.smul contDiff_const).differentiable (by simp)
  rw [dirAntidiv_eq, div_add hSd ((contDiff_antidiv_smooth hh).differentiable (by simp)),
    div_smul_unitVec,
    div_antidiv hhp (hh.of_le (by norm_cast)), integral_pdIter_mul_oscDir hf hfc hm N,
    pd_sum _ (fun k _ => (contDiff_dirTerm hfc _ k (k + 1)).differentiable (by simp))]
  funext x
  simp only [Pi.add_apply, Pi.sub_apply]
  have hterm : ∀ k, pd σ (fun x => (-1 : ℝ) ^ k * pdIter σ k f x * oscDir σ m θ (k + 1) x) x
      = (-1 : ℝ) ^ k * pdIter σ k f x * oscDir σ m θ k x
        - (-1 : ℝ) ^ (k + 1) * pdIter σ (k + 1) f x * oscDir σ m θ (k + 1) x := by
    intro k
    rw [pd_const_mul_mul ((contDiff_pdIter hfc k).differentiable (by simp))
      ((contDiff_oscDir σ m θ (k + 1)).differentiable (by simp)), ← pdIter_succ,
      pd_oscDir_succ hm]
    ring
  rw [Finset.sum_congr rfl fun k _ => hterm k,
    Finset.sum_range_sub' (fun k => (-1 : ℝ) ^ k * pdIter σ k f x * oscDir σ m θ k x)]
  simp only [pow_zero, one_mul, pdIter_zero]
  ring

/-- **(3.10)**: `‖R_N f‖_{L^p} ≤ Σ_{k<N} m^{−k−1} ‖∂_σ^k f‖_{L^p} + 2 d m^{−N} ‖∂_σ^N f‖_{L^p}`. -/
theorem eLpNorm_dirAntidiv_le (hf : IsPeriodic f) (hfc : ContDiff ℝ ∞ f) (hm : m ≠ 0)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (N : ℕ) :
    eLpNorm (dirAntidiv σ m θ N f) p (vol (Fin d))
      ≤ ∑ k ∈ Finset.range N, ((m : ℝ≥0∞)⁻¹) ^ (k + 1) * eLpNorm (pdIter σ k f) p (vol (Fin d))
        + 2 * d * ((m : ℝ≥0∞)⁻¹) ^ N * eLpNorm (pdIter σ N f) p (vol (Fin d)) := by
  have hh := contDiff_dirTerm (σ := σ) (m := m) (θ := θ) hfc ((-1 : ℝ) ^ N) N N
  have hhp := isPeriodic_dirTerm (σ := σ) (m := m) (θ := θ) hf ((-1 : ℝ) ^ N) N N
  have hS := contDiff_dirSum (σ := σ) (m := m) (θ := θ) (N := N) hfc
  have hG : ∀ j, ∀ x, |oscDir σ m θ j x| ≤ ((m : ℝ)⁻¹) ^ j := fun j x => abs_oscDir_le hm j x
  rw [dirAntidiv_eq]
  refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
  · refine (eLpNorm_smul_unitVec_le_of_continuous hS.continuous σ p).trans ?_
    refine (eLpNorm_fun_sum_le _ (fun k _ => (contDiff_dirTerm hfc _ k (k + 1)).continuous)
      hp).trans ?_
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← ofReal_inv_natCast_pow hm]
    exact eLpNorm_sign_mul_le_of_continuous (isPeriodic_oscDir σ m θ (k + 1))
      (contDiff_oscDir σ m θ (k + 1)).continuous (contDiff_pdIter hfc k).continuous
      (by positivity) (hG (k + 1)) k p
  · refine (eLpNorm_le_sum_eLpNorm_apply (continuous_antidiv hh.continuous) hp).trans ?_
    have hN : eLpNorm (fun y => (-1 : ℝ) ^ N * pdIter σ N f y * oscDir σ m θ N y) p (vol (Fin d))
        ≤ ((m : ℝ≥0∞)⁻¹) ^ N * eLpNorm (pdIter σ N f) p (vol (Fin d)) := by
      rw [← ofReal_inv_natCast_pow hm]
      exact eLpNorm_sign_mul_le_of_continuous (isPeriodic_oscDir σ m θ N)
        (contDiff_oscDir σ m θ N).continuous (contDiff_pdIter hfc N).continuous
        (by positivity) (hG N) N p
    calc ∑ j, eLpNorm (fun x => antidiv
          (fun y => (-1 : ℝ) ^ N * pdIter σ N f y * oscDir σ m θ N y) x j) p (vol (Fin d))
        ≤ ∑ _j : Fin d, 2 * eLpNorm
          (fun y => (-1 : ℝ) ^ N * pdIter σ N f y * oscDir σ m θ N y) p (vol (Fin d)) :=
          Finset.sum_le_sum fun j _ => eLpNorm_antidiv_apply_le hhp hh.continuous hp hp' j
      _ = d * (2 * eLpNorm
          (fun y => (-1 : ℝ) ^ N * pdIter σ N f y * oscDir σ m θ N y) p (vol (Fin d))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ d * (2 * (((m : ℝ≥0∞)⁻¹) ^ N * eLpNorm (pdIter σ N f) p (vol (Fin d)))) := by
          gcongr
      _ = _ := by ring

/-- Derivative bound: with `S_k = ‖∂_σ^k f‖_{L^p}` and `T_k = ‖∂_σ^k ∂ᵢ f‖_{L^p}`,
`‖∂ᵢ R_N f‖_{L^p} ≤ Σ_{k<N} m^{−k−1} (T_k + 2π m S_k) + 2 d m^{−N} (T_N + (1 + 2π m) S_N)`. -/
theorem eLpNorm_pd_dirAntidiv_le (hf : IsPeriodic f) (hfc : ContDiff ℝ ∞ f) (hm : m ≠ 0)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (N : ℕ) (i : Fin d) :
    eLpNorm (pd i (dirAntidiv σ m θ N f)) p (vol (Fin d))
      ≤ ∑ k ∈ Finset.range N, ((m : ℝ≥0∞)⁻¹) ^ (k + 1) *
          (eLpNorm (pdIter σ k (pd i f)) p (vol (Fin d))
            + ENNReal.ofReal (2 * Real.pi * m) * eLpNorm (pdIter σ k f) p (vol (Fin d)))
        + 2 * d * ((m : ℝ≥0∞)⁻¹) ^ N *
          (eLpNorm (pdIter σ N (pd i f)) p (vol (Fin d))
            + ENNReal.ofReal (1 + 2 * Real.pi * m) * eLpNorm (pdIter σ N f) p (vol (Fin d))) := by
  have hh := contDiff_dirTerm (σ := σ) (m := m) (θ := θ) hfc ((-1 : ℝ) ^ N) N N
  have hhp := isPeriodic_dirTerm (σ := σ) (m := m) (θ := θ) hf ((-1 : ℝ) ^ N) N N
  have hS := contDiff_dirSum (σ := σ) (m := m) (θ := θ) (N := N) hfc
  have hSd : Differentiable ℝ (fun x => (∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ k * pdIter σ k f x * oscDir σ m θ (k + 1) x) • unitVec σ) :=
    (hS.smul contDiff_const).differentiable (by simp)
  have hAd := (contDiff_antidiv_smooth hh).differentiable (by simp)
  have hfi := contDiff_pd_smooth hfc i
  have hG : ∀ j, ∀ x, |oscDir σ m θ j x| ≤ ((m : ℝ)⁻¹) ^ j := fun j x => abs_oscDir_le hm j x
  have hm0 : (0 : ℝ) ≤ 2 * Real.pi * m := by positivity
  -- bounds for the two kinds of terms
  have hA : ∀ j k : ℕ, eLpNorm (fun x => (-1 : ℝ) ^ k * pdIter σ k (pd i f) x * oscDir σ m θ j x)
      p (vol (Fin d)) ≤ ((m : ℝ≥0∞)⁻¹) ^ j * eLpNorm (pdIter σ k (pd i f)) p (vol (Fin d)) := by
    intro j k
    rw [← ofReal_inv_natCast_pow hm]
    exact eLpNorm_sign_mul_le_of_continuous (isPeriodic_oscDir σ m θ j)
      (contDiff_oscDir σ m θ j).continuous (contDiff_pdIter hfi k).continuous (by positivity) (hG j) k p
  have hB : ∀ j k : ℕ, eLpNorm (fun x => (-1 : ℝ) ^ k * pdIter σ k f x * pd i (oscDir σ m θ j) x)
      p (vol (Fin d)) ≤ ENNReal.ofReal (2 * Real.pi * m) * ((m : ℝ≥0∞)⁻¹) ^ j
        * eLpNorm (pdIter σ k f) p (vol (Fin d)) := by
    intro j k
    rw [← ofReal_inv_natCast_pow hm, ← ENNReal.ofReal_mul hm0]
    exact eLpNorm_sign_mul_le_of_continuous ((isPeriodic_oscDir σ m θ j).pd i)
      (contDiff_pd_smooth (contDiff_oscDir σ m θ j) i).continuous (contDiff_pdIter hfc k).continuous (by positivity)
      (fun x => abs_pd_oscDir_le hm i j x) k p
  have hcA : ∀ j k : ℕ, Continuous
      (fun x => (-1 : ℝ) ^ k * pdIter σ k (pd i f) x * oscDir σ m θ j x) := fun j k =>
    (contDiff_dirTerm hfi _ k j).continuous
  have hcB : ∀ j k : ℕ, Continuous
      (fun x => (-1 : ℝ) ^ k * pdIter σ k f x * pd i (oscDir σ m θ j) x) := fun j k =>
    ((continuous_const.mul (contDiff_pdIter hfc k).continuous).mul
      (contDiff_pd_smooth (contDiff_oscDir σ m θ j) i).continuous)
  -- the derivative of a single term
  have hterm : ∀ (k j : ℕ) (x : Fin d → ℝ),
      pd i (fun x => (-1 : ℝ) ^ k * pdIter σ k f x * oscDir σ m θ j x) x
        = (-1 : ℝ) ^ k * pdIter σ k (pd i f) x * oscDir σ m θ j x
          + (-1 : ℝ) ^ k * pdIter σ k f x * pd i (oscDir σ m θ j) x := by
    intro k j x
    rw [pd_const_mul_mul ((contDiff_pdIter hfc k).differentiable (by simp))
      ((contDiff_oscDir σ m θ j).differentiable (by simp)), pd_pdIter_comm hfc]
    ring
  rw [dirAntidiv_eq, pd_add hSd hAd, pd_smul_const (hS.differentiable (by simp)),
    pd_sum _ (fun k _ => (contDiff_dirTerm hfc _ k (k + 1)).differentiable (by simp))]
  simp_rw [hterm]
  have hc2 : Continuous (pd i (antidiv
      fun y => (-1 : ℝ) ^ N * pdIter σ N f y * oscDir σ m θ N y)) :=
    (contDiff_pd_smooth (contDiff_antidiv_smooth hh) i).continuous
  refine (eLpNorm_add_le hp).trans
    (add_le_add ?_ ?_)
  · refine (eLpNorm_smul_unitVec_le_of_continuous
      (continuous_finsetSum _ fun k _ => (hcA (k + 1) k).add (hcB (k + 1) k)) σ p).trans ?_
    refine (eLpNorm_fun_sum_le _ (fun k _ => (hcA (k + 1) k).add (hcB (k + 1) k)) hp).trans ?_
    refine Finset.sum_le_sum fun k _ => ?_
    refine (eLpNorm_fun_add_le (hcA (k + 1) k) (hcB (k + 1) k) hp).trans ?_
    calc _ ≤ ((m : ℝ≥0∞)⁻¹) ^ (k + 1) * eLpNorm (pdIter σ k (pd i f)) p (vol (Fin d))
          + ENNReal.ofReal (2 * Real.pi * m) * ((m : ℝ≥0∞)⁻¹) ^ (k + 1)
            * eLpNorm (pdIter σ k f) p (vol (Fin d)) := add_le_add (hA _ _) (hB _ _)
      _ = _ := by ring
  · have hcoord : ∀ j : Fin d, (fun x => pd i (antidiv
        fun y => (-1 : ℝ) ^ N * pdIter σ N f y * oscDir σ m θ N y) x j)
        = pd i (fun x => antidiv
          (fun y => (-1 : ℝ) ^ N * pdIter σ N f y * oscDir σ m θ N y) x j) := by
      intro j; funext x; exact pd_apply_coord hAd i j x
    refine (eLpNorm_le_sum_eLpNorm_apply hc2 hp).trans ?_
    simp_rw [hcoord]
    have hpdh : pd i (fun y => (-1 : ℝ) ^ N * pdIter σ N f y * oscDir σ m θ N y)
        = fun x => (-1 : ℝ) ^ N * pdIter σ N (pd i f) x * oscDir σ m θ N x
          + (-1 : ℝ) ^ N * pdIter σ N f x * pd i (oscDir σ m θ N) x := by
      funext x; exact hterm N N x
    have hN : eLpNorm (fun y => (-1 : ℝ) ^ N * pdIter σ N f y * oscDir σ m θ N y) p (vol (Fin d))
        ≤ ((m : ℝ≥0∞)⁻¹) ^ N * eLpNorm (pdIter σ N f) p (vol (Fin d)) := by
      rw [← ofReal_inv_natCast_pow hm]
      exact eLpNorm_sign_mul_le_of_continuous (isPeriodic_oscDir σ m θ N)
        (contDiff_oscDir σ m θ N).continuous (contDiff_pdIter hfc N).continuous
        (by positivity) (hG N) N p
    have hN' : eLpNorm (pd i fun y => (-1 : ℝ) ^ N * pdIter σ N f y * oscDir σ m θ N y) p
        (vol (Fin d)) ≤ ((m : ℝ≥0∞)⁻¹) ^ N * eLpNorm (pdIter σ N (pd i f)) p (vol (Fin d))
          + ENNReal.ofReal (2 * Real.pi * m) * ((m : ℝ≥0∞)⁻¹) ^ N
            * eLpNorm (pdIter σ N f) p (vol (Fin d)) := by
      rw [hpdh]
      exact (eLpNorm_fun_add_le (hcA N N) (hcB N N) hp).trans (add_le_add (hA _ _) (hB _ _))
    calc ∑ j, eLpNorm (pd i fun x => antidiv
          (fun y => (-1 : ℝ) ^ N * pdIter σ N f y * oscDir σ m θ N y) x j) p (vol (Fin d))
        ≤ ∑ _j : Fin d, 2 * (eLpNorm
            (fun y => (-1 : ℝ) ^ N * pdIter σ N f y * oscDir σ m θ N y) p (vol (Fin d))
          + eLpNorm (pd i fun y => (-1 : ℝ) ^ N * pdIter σ N f y * oscDir σ m θ N y) p
            (vol (Fin d))) :=
          Finset.sum_le_sum fun j _ =>
            eLpNorm_pd_antidiv_apply_le hhp (hh.of_le (by norm_cast)) hp hp' i j
      _ = d * (2 * (eLpNorm
            (fun y => (-1 : ℝ) ^ N * pdIter σ N f y * oscDir σ m θ N y) p (vol (Fin d))
          + eLpNorm (pd i fun y => (-1 : ℝ) ^ N * pdIter σ N f y * oscDir σ m θ N y) p
            (vol (Fin d)))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ d * (2 * (((m : ℝ≥0∞)⁻¹) ^ N * eLpNorm (pdIter σ N f) p (vol (Fin d))
          + (((m : ℝ≥0∞)⁻¹) ^ N * eLpNorm (pdIter σ N (pd i f)) p (vol (Fin d))
          + ENNReal.ofReal (2 * Real.pi * m) * ((m : ℝ≥0∞)⁻¹) ^ N
            * eLpNorm (pdIter σ N f) p (vol (Fin d))))) := by
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_add zero_le_one hm0, ENNReal.ofReal_one]
          ring

end dirAntidiv

end ConvexIntegration
