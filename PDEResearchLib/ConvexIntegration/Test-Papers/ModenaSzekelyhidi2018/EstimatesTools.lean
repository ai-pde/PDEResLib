import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2018.EstimatesPrelim
import PDEResearchLib.ConvexIntegration.Library.Torus.LpTools
import PDEResearchLib.ConvexIntegration.Library.Transport.SmoothFamilies
import PDEResearchLib.ConvexIntegration.Library.Torus.SmoothPowers

/-!
# Tools for the quantitative estimates of Modena–Székelyhidi

Generic facts used by the estimates of Sections 4.3 and 5 of the paper:

* `Torus.eLpNorm_le_sum_eLpNorm_apply`: `‖F‖_{L^p} ≤ Σᵢ ‖Fᵢ‖_{L^p}` for vector fields;
* `Torus.pd_apply_coord`: the partial derivative of a vector field is computed componentwise;
* `IsSmoothPeriodic.fderiv_slice`, `IsSmoothPeriodic.exists_bound_fderiv`: uniform bounds on
  the spatial differential of a smooth periodic space-time function;
* `Torus.eLpNorm_spow_le`, `Torus.eLpNorm_apow_le`: `‖spow(1/p)(f)‖_{L^p} ≤ ‖f‖_{L¹}^{1/p}`;
* `Setup.reparam`: changing the parameters `λ, μ` of a `Setup` (all the "slow" objects
  `cΘ, cW, q, …` are unchanged, definitionally);
* the exact `L^r` norms of the building blocks `Θ^j_μ(λ·)`, `(W^j_μ)ⱼ(λ·)` and their derivatives,
  in terms of the profile constants `Setup.cp`, `Setup.cp'`, `Setup.c1`, ….
-/

open MeasureTheory Set Torus Filter Topology
open scoped ContDiff ENNReal


namespace ConvexIntegration

namespace IsSmoothPeriodic

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ → (ι → ℝ) → E}

end IsSmoothPeriodic

namespace ModenaSzekelyhidi.Setup

variable {n : ℕ} (S : Setup n)

/-! ### Changing the parameters `λ, μ` -/

/-- The setup with the same slow data and new parameters `λ = l`, `μ = m`. -/
def reparam (l : ℕ) (hl : l ≠ 0) (m : ℝ) (hm : 2 * ((n + 1 : ℕ) : ℝ) < m) : Setup n :=
  { S with lam := l, lam_ne := hl, μ := m, μ_gt := hm }

section reparam

variable (l : ℕ) (hl : l ≠ 0) (m : ℝ) (hm : 2 * ((n + 1 : ℕ) : ℝ) < m)

@[simp] theorem reparam_lam : (S.reparam l hl m hm).lam = l := rfl
@[simp] theorem reparam_μ : (S.reparam l hl m hm).μ = m := rfl
@[simp] theorem reparam_p : (S.reparam l hl m hm).p = S.p := rfl
@[simp] theorem reparam_p' : (S.reparam l hl m hm).p' = S.p' := rfl
@[simp] theorem reparam_η : (S.reparam l hl m hm).η = S.η := rfl
@[simp] theorem reparam_δ : (S.reparam l hl m hm).δ = S.δ := rfl
@[simp] theorem reparam_σ : (S.reparam l hl m hm).σ = S.σ := rfl
@[simp] theorem reparam_ψ : (S.reparam l hl m hm).ψ = S.ψ := rfl
@[simp] theorem reparam_P : (S.reparam l hl m hm).P = S.P := rfl
@[simp] theorem reparam_ρ₀ : (S.reparam l hl m hm).ρ₀ = S.ρ₀ := rfl
@[simp] theorem reparam_u₀ : (S.reparam l hl m hm).u₀ = S.u₀ := rfl
@[simp] theorem reparam_R₀ : (S.reparam l hl m hm).R₀ = S.R₀ := rfl
@[simp] theorem reparam_ε : (S.reparam l hl m hm).ε = S.ε := rfl
@[simp] theorem reparam_a : (S.reparam l hl m hm).a = S.a := rfl
@[simp] theorem reparam_b : (S.reparam l hl m hm).b = S.b := rfl
@[simp] theorem reparam_cΘ : (S.reparam l hl m hm).cΘ = S.cΘ := rfl
@[simp] theorem reparam_cW : (S.reparam l hl m hm).cW = S.cW := rfl
@[simp] theorem reparam_q : (S.reparam l hl m hm).q = S.q := rfl

end reparam

/-! ### The profile constants -/

/-- `c_r = (∫|φ|^r)^{(d−1)/r}`, the `L^r` norm of the normalized Mikado blocks. -/
noncomputable def cr (r : ℝ) : ℝ := (∫ s, |S.P.φ s| ^ r) ^ ((n : ℝ) / r)

/-- `c_p`. -/
noncomputable def cp : ℝ := S.cr S.p

/-- `c_{p'}`. -/
noncomputable def cp' : ℝ := S.cr S.p'

/-- `c₁ = (∫|φ|)^{d−1}`, a bound for the `L¹` norms of the Mikado blocks. -/
noncomputable def c1 : ℝ := (∫ s, |S.P.φ s|) ^ n

/-- `c'_r = (∫|φ'|^r)^{1/r} (∫|φ|^r)^{(d−2)/r}`, from the `L^r` norm of `∂ᵢ pipe`. -/
noncomputable def cr' (r : ℝ) : ℝ :=
  (∫ s, |deriv S.P.φ s| ^ r) ^ (1 / r) * (∫ s, |S.P.φ s| ^ r) ^ (((n : ℝ) - 1) / r)

theorem integral_abs_rpow_nonneg (r : ℝ) : 0 ≤ ∫ s, |S.P.φ s| ^ r :=
  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

theorem cr_nonneg (r : ℝ) : 0 ≤ S.cr r := Real.rpow_nonneg (S.integral_abs_rpow_nonneg r) _

theorem cp_nonneg : 0 ≤ S.cp := S.cr_nonneg _

theorem cp'_nonneg : 0 ≤ S.cp' := S.cr_nonneg _

theorem c1_nonneg : 0 ≤ S.c1 := pow_nonneg (integral_nonneg fun _ => abs_nonneg _) _

theorem cr'_nonneg (r : ℝ) : 0 ≤ S.cr' r :=
  mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)
    (Real.rpow_nonneg (S.integral_abs_rpow_nonneg r) _)

theorem one_le_μ : 1 ≤ S.μ := by linarith [S.two_le_μ]

theorem a_eq : S.a = (n : ℝ) / S.p := by simp [a]

theorem b_eq : S.b = (n : ℝ) / S.p' := by simp [b]

theorem a_le : S.a ≤ n := by
  rw [a_eq]
  exact div_le_self (Nat.cast_nonneg n) S.one_lt_p.le

theorem one_lt_p' : 1 < S.p' := by
  have h := S.conj
  have hp : 0 < 1 / S.p := one_div_pos.2 S.p_pos
  have : 1 / S.p' < 1 := by linarith
  rw [div_lt_one S.p'_pos] at this
  exact this

theorem b_le : S.b ≤ n := by
  rw [b_eq]
  exact div_le_self (Nat.cast_nonneg n) S.one_lt_p'.le

/-! ### `L^r` norms of the building blocks -/

/-- `‖Θ^j_μ(λ·)‖_{L^r} = μ^a (μ⁻¹ ∫|φ|^r)^{(d−1)/r}`. -/
theorem eLpNorm_Θlam {r : ℝ} (hr : 1 ≤ r) (j : Fin (n + 1)) :
    eLpNorm (S.Θlam j) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      = ENNReal.ofReal (S.μ ^ S.a * (S.μ⁻¹ * ∫ s, |S.P.φ s| ^ r) ^ ((n : ℝ) / r)) := by
  unfold Θlam
  rw [eLpNorm_nsmul (IsPeriodic.mikadoDensity S.P S.a S.μ j) S.lam_ne ENNReal.ofReal_ne_top,
    eLpNorm_density S.P S.two_le_μ j hr]
  simp

/-- `‖Θ^j_μ(λ·)‖_{L^p} = c_p`. -/
theorem eLpNorm_Θlam_p (j : Fin (n + 1)) :
    eLpNorm (S.Θlam j) (ENNReal.ofReal S.p) (vol (Fin (n + 1))) = ENNReal.ofReal S.cp := by
  rw [S.eLpNorm_Θlam S.one_lt_p.le j, rpow_mul_inv_mul_rpow S.μ_pos (S.integral_abs_rpow_nonneg _),
    a_eq, sub_self, Real.rpow_zero, one_mul]
  rfl

/-- `‖Θ^j_μ(λ·)‖_{L¹} ≤ c₁` (uniformly in `μ ≥ 1`). -/
theorem eLpNorm_Θlam_one_le (j : Fin (n + 1)) :
    eLpNorm (S.Θlam j) 1 (vol (Fin (n + 1))) ≤ ENNReal.ofReal S.c1 := by
  have h := S.eLpNorm_Θlam le_rfl j
  rw [ENNReal.ofReal_one] at h
  rw [h]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Real.rpow_one, div_one]
  rw [rpow_mul_inv_mul_rpow S.μ_pos (integral_nonneg fun _ => abs_nonneg _), Real.rpow_natCast]
  calc S.μ ^ (S.a - n) * (∫ s, |S.P.φ s|) ^ n ≤ 1 * (∫ s, |S.P.φ s|) ^ n := by
        gcongr
        exact Real.rpow_le_one_of_one_le_of_nonpos S.one_le_μ (by linarith [S.a_le])
    _ = S.c1 := one_mul _

/-- `∫ |Θ^j_μ| ≤ c₁`. -/
theorem integral_abs_density_le (j : Fin (n + 1)) :
    ∫ x, |mikadoDensity S.P S.a S.μ j x| ∂(vol (Fin (n + 1))) ≤ S.c1 := by
  have h := S.eLpNorm_Θlam_one_le j
  unfold Θlam at h
  rw [eLpNorm_nsmul (IsPeriodic.mikadoDensity S.P S.a S.μ j) S.lam_ne ENNReal.one_ne_top,
    Torus.eLpNorm_one_eq (contDiff_mikadoDensity S.P S.two_le_μ S.a j).continuous] at h
  exact (ENNReal.ofReal_le_ofReal_iff S.c1_nonneg).1 h

theorem gW_eq_density (j : Fin (n + 1)) : S.gW j = mikadoDensity S.P S.b S.μ j := rfl

/-- `‖(W^j_μ)ⱼ‖_{L^r} = μ^b (μ⁻¹ ∫|φ|^r)^{(d−1)/r}`. -/
theorem eLpNorm_gW {r : ℝ} (hr : 1 ≤ r) (j : Fin (n + 1)) :
    eLpNorm (S.gW j) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      = ENNReal.ofReal (S.μ ^ S.b * (S.μ⁻¹ * ∫ s, |S.P.φ s| ^ r) ^ ((n : ℝ) / r)) := by
  rw [gW_eq_density, eLpNorm_density S.P S.two_le_μ j hr]
  simp

/-- `‖(W^j_μ)ⱼ(λ·)‖_{L^r} = μ^b (μ⁻¹ ∫|φ|^r)^{(d−1)/r}`. -/
theorem eLpNorm_gWlam {r : ℝ} (hr : 1 ≤ r) (j : Fin (n + 1)) :
    eLpNorm (fun x => S.gW j ((S.lam : ℝ) • x)) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      = ENNReal.ofReal (S.μ ^ S.b * (S.μ⁻¹ * ∫ s, |S.P.φ s| ^ r) ^ ((n : ℝ) / r)) := by
  rw [eLpNorm_nsmul (S.gW_periodic j) S.lam_ne ENNReal.ofReal_ne_top, S.eLpNorm_gW hr j]

/-- `‖(W^j_μ)ⱼ(λ·)‖_{L^{p'}} = c_{p'}`. -/
theorem eLpNorm_gWlam_p' (j : Fin (n + 1)) :
    eLpNorm (fun x => S.gW j ((S.lam : ℝ) • x)) (ENNReal.ofReal S.p') (vol (Fin (n + 1)))
      = ENNReal.ofReal S.cp' := by
  rw [S.eLpNorm_gWlam S.one_lt_p'.le j,
    rpow_mul_inv_mul_rpow S.μ_pos (S.integral_abs_rpow_nonneg _), b_eq, sub_self, Real.rpow_zero,
    one_mul]
  rfl

/-- `‖(W^j_μ)ⱼ‖_{L^{p'}} = c_{p'}`. -/
theorem eLpNorm_gW_p' (j : Fin (n + 1)) :
    eLpNorm (S.gW j) (ENNReal.ofReal S.p') (vol (Fin (n + 1))) = ENNReal.ofReal S.cp' := by
  rw [S.eLpNorm_gW S.one_lt_p'.le j,
    rpow_mul_inv_mul_rpow S.μ_pos (S.integral_abs_rpow_nonneg _), b_eq, sub_self, Real.rpow_zero,
    one_mul]
  rfl

/-- `‖(W^j_μ)ⱼ(λ·)‖_{L¹} ≤ c₁`. -/
theorem eLpNorm_gWlam_one_le (j : Fin (n + 1)) :
    eLpNorm (fun x => S.gW j ((S.lam : ℝ) • x)) 1 (vol (Fin (n + 1))) ≤ ENNReal.ofReal S.c1 := by
  have h := S.eLpNorm_gWlam le_rfl j
  rw [ENNReal.ofReal_one] at h
  rw [h]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Real.rpow_one, div_one]
  rw [rpow_mul_inv_mul_rpow S.μ_pos (integral_nonneg fun _ => abs_nonneg _), Real.rpow_natCast]
  calc S.μ ^ (S.b - n) * (∫ s, |S.P.φ s|) ^ n ≤ 1 * (∫ s, |S.P.φ s|) ^ n := by
        gcongr
        exact Real.rpow_le_one_of_one_le_of_nonpos S.one_le_μ (by linarith [S.b_le])
    _ = S.c1 := one_mul _

/-- `‖(W^j_μ)ⱼ‖_{L¹} ≤ c₁`. -/
theorem eLpNorm_gW_one_le (j : Fin (n + 1)) :
    eLpNorm (S.gW j) 1 (vol (Fin (n + 1))) ≤ ENNReal.ofReal S.c1 := by
  have h := S.eLpNorm_gWlam_one_le j
  rwa [eLpNorm_nsmul (S.gW_periodic j) S.lam_ne ENNReal.one_ne_top] at h

/-- `∫ |(W^j_μ)ⱼ| ≤ c₁`. -/
theorem integral_abs_gW_le (j : Fin (n + 1)) :
    ∫ x, |S.gW j x| ∂(vol (Fin (n + 1))) ≤ S.c1 := by
  have h := S.eLpNorm_gW_one_le j
  rw [Torus.eLpNorm_one_eq (S.gW_contDiff j).continuous] at h
  exact (ENNReal.ofReal_le_ofReal_iff S.c1_nonneg).1 h

/-- The `L^r` norm of `Θ^j_μ(λ·)` and `(W^j_μ)ⱼ(λ·)` in power form: `μ^(a − n/r) c_r`. -/
theorem eLpNorm_Θlam_eq_rpow {r : ℝ} (hr : 1 ≤ r) (j : Fin (n + 1)) :
    eLpNorm (S.Θlam j) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      = ENNReal.ofReal (S.μ ^ (S.a - (n : ℝ) / r) * S.cr r) := by
  rw [S.eLpNorm_Θlam hr j, rpow_mul_inv_mul_rpow S.μ_pos (S.integral_abs_rpow_nonneg _)]
  rfl

theorem eLpNorm_gWlam_eq_rpow {r : ℝ} (hr : 1 ≤ r) (j : Fin (n + 1)) :
    eLpNorm (fun x => S.gW j ((S.lam : ℝ) • x)) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      = ENNReal.ofReal (S.μ ^ (S.b - (n : ℝ) / r) * S.cr r) := by
  rw [S.eLpNorm_gWlam hr j, rpow_mul_inv_mul_rpow S.μ_pos (S.integral_abs_rpow_nonneg _)]
  rfl

theorem eLpNorm_gW_eq_rpow {r : ℝ} (hr : 1 ≤ r) (j : Fin (n + 1)) :
    eLpNorm (S.gW j) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      = ENNReal.ofReal (S.μ ^ (S.b - (n : ℝ) / r) * S.cr r) := by
  rw [S.eLpNorm_gW hr j, rpow_mul_inv_mul_rpow S.μ_pos (S.integral_abs_rpow_nonneg _)]
  rfl

/-! ### Derivatives of the building blocks -/

theorem pd_gW_self (j : Fin (n + 1)) : pd j (S.gW j) = 0 :=
  pd_mikadoDensity_self S.P S.two_le_μ j

theorem pd_gW_eq (i j : Fin (n + 1)) : pd i (S.gW j) = (S.μ ^ S.b) • pd i (pipe S.P S.μ j) :=
  pd_mikadoDensity S.P S.two_le_μ i j

/-- `‖∂ᵢ (W^j_μ)ⱼ‖_{L^r} = μ^(b + 1 − n/r) c'_r` for `i ≠ j`. -/
theorem eLpNorm_pd_gW_of_ne {i j : Fin (n + 1)} (hij : i ≠ j) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (pd i (S.gW j)) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      = ENNReal.ofReal (S.μ ^ (S.b + 1 - (n : ℝ) / r) * S.cr' r) :=
  eLpNorm_pd_mikadoDensity S.P (by have := S.two_le_n; omega) S.two_le_μ hij hr

end ModenaSzekelyhidi.Setup

end ConvexIntegration
