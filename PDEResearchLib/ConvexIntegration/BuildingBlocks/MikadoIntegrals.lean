import PDEResearchLib.ConvexIntegration.BuildingBlocks.Mikado
import PDEResearchLib.ConvexIntegration.Torus.LpReal
import PDEResearchLib.ConvexIntegration.Torus.Integration
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Mikado densities and fields, II: integrals and `L^r` norms

The pipe is a product of one-dimensional factors, so integrals over the torus factor over the
coordinates (`integral_cube_prod`). This gives Proposition 4.1(a),(b) of Modena–Székelyhidi:

* `integral_pipe` : `∫_𝕋 pipe = 0` (`d ≥ 2`), hence `∫ Θ = 0`, `∫ W = 0`;
* `integral_pipe_sq` : `∫_𝕋 pipe² = μ^{−(d−1)}`, hence `∫ Θ^j_μ W^j_μ = eⱼ` when `a + b = d − 1`
  (`integral_density_mul_field`);
* `integral_abs_pipe_rpow` : `∫_𝕋 |pipe|^r = (μ⁻¹ ‖φ‖_{L^r}^r)^{d−1}`, hence
  `‖Θ^j_μ‖_{L^r} = μ^{a − (d−1)/r} ‖φ‖_{L^r}^{d−1}` (`eLpNorm_density`) and likewise for `W`.
-/

open MeasureTheory Set Torus
open scoped ContDiff ENNReal

namespace ConvexIntegration

variable {d : ℕ}

/-! ### Product integrals on the cube -/

/-- `vol (Fin d)` equals `Measure.pi fun _ : Fin d => (volume : Measure ℝ).restrict (Ico (0 : ℝ)
1)`. -/
theorem vol_eq_pi :
    vol (Fin d) = Measure.pi fun _ : Fin d => (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1) := by
  rw [vol, cube, volume_pi, Measure.restrict_pi_pi]

/-- `∫_{[0,1)^d} ∏ᵢ gᵢ(xᵢ) dx = ∏ᵢ ∫₀¹ gᵢ`. -/
theorem integral_cube_prod (g : Fin d → ℝ → ℝ) :
    ∫ x, ∏ i, g i (x i) ∂(vol (Fin d)) = ∏ i, ∫ t in Ico (0 : ℝ) 1, g i t := by
  rw [vol_eq_pi]
  exact integral_fintype_prod_eq_prod g

/-- `∏ᵢ (if i = j then 1 else c) = c^{d−1}`. -/
theorem prod_ite_one (c : ℝ) (j : Fin d) : (∏ i : Fin d, if i = j then 1 else c) = c ^ (d - 1) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [if_true, one_mul]
  rw [Finset.prod_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

/-! ### One-dimensional factors -/

section factors

variable (P : Profile) {μ : ℝ}

/-- `∫ t in Ico (0 : ℝ) 1, g t` is the integral `∫ t in Icc (0 : ℝ) 1, g t`. -/
theorem integral_Ico_eq_integral_Icc (g : ℝ → ℝ) :
    ∫ t in Ico (0 : ℝ) 1, g t = ∫ t in Icc (0 : ℝ) 1, g t :=
  (integral_Icc_eq_integral_Ico' (by simp)).symm

/-- `∫₀¹ G (pbump μ φ (t − c)) dt = ∫₀¹ G (pbump μ φ t) dt` (periodicity). -/
theorem integral_Icc_comp_pbump_sub (φ : ℝ → ℝ) (c : ℝ) (G : ℝ → ℝ) :
    ∫ t in Icc (0 : ℝ) 1, G (pbump μ φ (t - c)) = ∫ t in Icc (0 : ℝ) 1, G (pbump μ φ t) := by
  rw [setIntegral_Icc_eq_intervalIntegral, setIntegral_Icc_eq_intervalIntegral,
    intervalIntegral.integral_comp_sub_right (fun t => G (pbump μ φ t)) c]
  have hper : Function.Periodic (fun t => G (pbump μ φ t)) 1 := (pbump.periodic μ φ).comp G
  have := hper.intervalIntegral_add_eq (0 - c) 0
  rw [zero_add] at this
  rw [← this]
  congr 1
  ring

/-- `∫₀¹ G (pipeFactor P μ j i t) dt = G 1` if `i = j`, and `μ⁻¹ ∫_ℝ G ∘ φ` otherwise. -/
theorem integral_Ico_pipeFactor (hμ : 2 ≤ μ) (j i : Fin d) {G : ℝ → ℝ} (hG : Continuous G)
    (hG0 : G 0 = 0) :
    ∫ t in Ico (0 : ℝ) 1, G (pipeFactor P μ j i t)
      = if i = j then G 1 else μ⁻¹ * ∫ s, G (P.φ s) := by
  split_ifs with hij
  · subst hij
    simp only [pipeFactor_self]
    rw [integral_const]
    simp [measureReal_def]
  · simp only [pipeFactor_of_ne P μ hij]
    rw [integral_Ico_eq_integral_Icc, integral_Icc_comp_pbump_sub P.φ _ G]
    exact pbump.integral_Icc_comp P.continuous P.support_subset (by linarith) hG hG0

end factors

/-! ### Integrals of the pipe -/

section pipeIntegrals

variable (P : Profile) {μ : ℝ}

/-- `∫_𝕋 pipe = 0` for `d ≥ 2`. -/
theorem integral_pipe (hd : 2 ≤ d) (hμ : 2 ≤ μ) (j : Fin d) :
    ∫ x, pipe P μ j x ∂(vol (Fin d)) = 0 := by
  unfold pipe
  rw [integral_cube_prod]
  obtain ⟨i, hi⟩ : ∃ i : Fin d, i ≠ j := by
    haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
    exact exists_ne j
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have := integral_Ico_pipeFactor P hμ j i (G := fun t => t) continuous_id rfl
  rw [this, if_neg hi]
  simp [P.integral_eq_zero]

/-- `∫_𝕋 pipe² = μ^{−(d−1)}`. -/
theorem integral_pipe_sq (hμ : 2 ≤ μ) (j : Fin d) :
    ∫ x, pipe P μ j x ^ 2 ∂(vol (Fin d)) = (μ⁻¹) ^ (d - 1) := by
  unfold pipe
  simp_rw [← Finset.prod_pow]
  rw [integral_cube_prod (fun i t => pipeFactor P μ j i t ^ 2)]
  have : ∀ i, ∫ t in Ico (0 : ℝ) 1, pipeFactor P μ j i t ^ 2 = if i = j then 1 else μ⁻¹ := by
    intro i
    rw [integral_Ico_pipeFactor P hμ j i (G := fun t => t ^ 2) (continuous_pow 2) (by simp)]
    by_cases hij : i = j <;> simp [hij, P.integral_sq_eq_one]
  simp_rw [this]
  exact prod_ite_one _ j

/-- `∫_𝕋 |pipe|^r = (μ⁻¹ ∫_ℝ |φ|^r)^{d−1}` for `r ≥ 0`. -/
theorem integral_abs_pipe_rpow (hμ : 2 ≤ μ) (j : Fin d) {r : ℝ} (hr : 0 < r) :
    ∫ x, |pipe P μ j x| ^ r ∂(vol (Fin d)) = (μ⁻¹ * ∫ s, |P.φ s| ^ r) ^ (d - 1) := by
  unfold pipe
  have hprod : ∀ x : Fin d → ℝ, |∏ i, pipeFactor P μ j i (x i)| ^ r
      = ∏ i, |pipeFactor P μ j i (x i)| ^ r := by
    intro x
    rw [Finset.abs_prod, Real.finsetProd_rpow _ _ fun i _ => abs_nonneg _]
  simp_rw [hprod]
  rw [integral_cube_prod (fun i t => |pipeFactor P μ j i t| ^ r)]
  have : ∀ i, ∫ t in Ico (0 : ℝ) 1, |pipeFactor P μ j i t| ^ r
      = if i = j then 1 else μ⁻¹ * ∫ s, |P.φ s| ^ r := by
    intro i
    rw [integral_Ico_pipeFactor P hμ j i (G := fun t => |t| ^ r)
      (continuous_abs.rpow_const fun _ => Or.inr hr.le) (by simp [Real.zero_rpow hr.ne'])]
    by_cases hij : i = j <;> simp [hij, Real.one_rpow]
  simp_rw [this]
  exact prod_ite_one _ j

end pipeIntegrals

/-! ### Integrals of the Mikado density and field -/

section mikadoIntegrals

variable (P : Profile) {μ a b : ℝ}

/-- If `2 ≤ d` and `2 ≤ μ`, then `∫ x, mikadoDensity P a μ j x ∂(vol (Fin d))` vanishes. -/
theorem integral_density (hd : 2 ≤ d) (hμ : 2 ≤ μ) (j : Fin d) :
    ∫ x, mikadoDensity P a μ j x ∂(vol (Fin d)) = 0 := by
  unfold mikadoDensity
  rw [integral_const_mul, integral_pipe P hd hμ j, mul_zero]

/-- If `2 ≤ d` and `2 ≤ μ`, then `∫ x, mikadoField P b μ j x i ∂(vol (Fin d))` vanishes. -/
theorem integral_field_apply (hd : 2 ≤ d) (hμ : 2 ≤ μ) (j i : Fin d) :
    ∫ x, mikadoField P b μ j x i ∂(vol (Fin d)) = 0 := by
  unfold mikadoField
  simp only [Pi.smul_apply, smul_eq_mul]
  have : (fun x => μ ^ b * pipe P μ j x * unitVec j i)
      = fun x => (μ ^ b * unitVec j i) * pipe P μ j x := by funext x; ring
  rw [this, integral_const_mul, integral_pipe P hd hμ j, mul_zero]

/-- **`∫ Θ^j_μ W^j_μ = eⱼ`** when `a + b = d − 1`. -/
theorem integral_density_mul_field (hμ : 2 ≤ μ) (hab : a + b = d - 1) (hd : 1 ≤ d) (j i : Fin d) :
    ∫ x, mikadoDensity P a μ j x * mikadoField P b μ j x i ∂(vol (Fin d))
      = if i = j then 1 else 0 := by
  have hμ0 : 0 < μ := by linarith
  unfold mikadoDensity mikadoField
  simp only [Pi.smul_apply, smul_eq_mul]
  have : (fun x => μ ^ a * pipe P μ j x * (μ ^ b * pipe P μ j x * unitVec j i))
      = fun x => (μ ^ a * μ ^ b * unitVec j i) * pipe P μ j x ^ 2 := by funext x; ring
  rw [this, integral_const_mul, integral_pipe_sq P hμ j, ← Real.rpow_add hμ0, hab]
  have hcast : ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd]; simp
  rw [hcast, Real.rpow_natCast, inv_pow, mul_assoc, mul_comm (unitVec j i), ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hμ0.ne'), one_mul, unitVec_apply]

/-- `‖Θ^j_μ‖_{L^r} = μ^a (μ⁻¹ ‖φ‖_{L^r}^r)^{(d−1)/r}` for real `r ≥ 1`. -/
theorem eLpNorm_density (hμ : 2 ≤ μ) (j : Fin d) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (mikadoDensity P a μ j) (ENNReal.ofReal r) (vol (Fin d))
      = ENNReal.ofReal (μ ^ a * (μ⁻¹ * ∫ s, |P.φ s| ^ r) ^ ((d - 1 : ℕ) / r)) := by
  have hμ0 : 0 < μ := by linarith
  have hr0 : 0 < r := by linarith
  rw [eLpNorm_ofReal_eq (contDiff_mikadoDensity P hμ a j).continuous hr]
  have hint : ∀ x, |mikadoDensity P a μ j x| ^ r = μ ^ (a * r) * |pipe P μ j x| ^ r := by
    intro x
    unfold mikadoDensity
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hμ0 a), Real.mul_rpow (Real.rpow_pos_of_pos hμ0 a).le
      (abs_nonneg _), ← Real.rpow_mul hμ0.le]
  simp_rw [hint]
  rw [integral_const_mul, integral_abs_pipe_rpow P hμ j hr0]
  have hc0 : 0 ≤ μ⁻¹ * ∫ s, |P.φ s| ^ r :=
    mul_nonneg (inv_nonneg.2 hμ0.le) (integral_nonneg fun s => Real.rpow_nonneg (abs_nonneg _) _)
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hμ0.le _) (pow_nonneg hc0 _))
    (by positivity)]
  congr 1
  rw [Real.mul_rpow (Real.rpow_nonneg hμ0.le _) (pow_nonneg hc0 _), ← Real.rpow_mul hμ0.le,
    ← Real.rpow_natCast, ← Real.rpow_mul hc0]
  congr 1 <;> congr 1 <;> field_simp

/-- `‖W^j_μ · eⱼ‖_{L^r} = μ^b (μ⁻¹ ‖φ‖_{L^r}^r)^{(d−1)/r}`; the other components vanish. -/
theorem eLpNorm_field_apply (hμ : 2 ≤ μ) (j i : Fin d) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (fun x => mikadoField P b μ j x i) (ENNReal.ofReal r) (vol (Fin d))
      = if i = j then ENNReal.ofReal (μ ^ b * (μ⁻¹ * ∫ s, |P.φ s| ^ r) ^ ((d - 1 : ℕ) / r))
        else 0 := by
  split_ifs with hij
  · subst hij
    have : (fun x => mikadoField P b μ i x i) = mikadoDensity P b μ i := by
      funext x; simp [mikadoField, mikadoDensity]
    rw [this]
    exact eLpNorm_density P hμ i hr
  · have : (fun x => mikadoField P b μ j x i) = fun _ => 0 := by
      funext x; simp [mikadoField, hij]
    rw [this]
    simp

end mikadoIntegrals

end ConvexIntegration
