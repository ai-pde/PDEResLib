import PDEResLib.EllipticRegularity.Nonlocal.Equation.DirichletSpace

/-!
# The nonlocal form on the energy space

The form of `L_K` is a bounded bilinear form on `H^s(ℝᵈ)`, and satisfies Gårding's inequality. For
symmetric kernels it is coercive on the energy space of the Dirichlet problem.

## Main definitions

* `nonlocalFormCLM hs hK`: the form as a bounded bilinear form on `H^s(ℝᵈ)`.

## Main results

* `integrable_nonlocalIntegrand_of_hasGlobalEnergy`: absolute convergence on `H^s(ℝᵈ)`.
* `gagliardoSq_le_nonlocalForm`: **Gårding's inequality**
  `(lam/4) [v]² ≤ E(v, v) + (A/lam) ∫ v²`.

## References

* M. Felsinger, M. Kassmann, P. Voigt, *The Dirichlet problem for nonlocal operators*, Math. Z. 279
  (2015).
-/

open MeasureTheory Metric Set Filter PDEResLib TopologicalSpace
open scoped ENNReal Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s lam Lam A : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {u v φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The majorant of the form on `H^s(ℝᵈ)`. -/
theorem abs_nonlocalIntegrand_le_ae (hK : IsNonlocalKernel s lam Lam A K) (u φ : E → ℝ) :
    ∀ᵐ z : E × E ∂volume.prod volume, |nonlocalIntegrand K u φ z| ≤
      (Lam + 1) * ((u z.1 - u z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) +
      Lam * ((φ z.1 - φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) +
      (φ z.1 ^ 2 + φ z.2 ^ 2) * kernelDrift s K z := by
  filter_upwards [hK.ae_bounds] with z hz
  exact abs_nonlocalIntegrand_le (by positivity) (kernelDrift_nonneg s K z) hK.lam_pos hz.1 hz.2.1
    hz.2.2.1 hz.2.2.2 (sq_sub_eq_kernelDrift_mul s K z).le

/-- **Absolute convergence of the form** on `H^s(ℝᵈ)`. -/
theorem integrable_nonlocalIntegrand_of_hasGlobalEnergy (hK : IsNonlocalKernel s lam Lam A K)
    (hu : HasGlobalEnergy s u) (hφ : HasGlobalEnergy s φ) :
    Integrable (nonlocalIntegrand K u φ) (volume.prod volume) :=
  (((hu.integrable_sq_sub.const_mul _).add (hφ.integrable_sq_sub.const_mul _)).add
    (integrable_add_sq_mul_kernelDrift hK hφ.memLp).1).mono'
    (aestronglyMeasurable_nonlocalIntegrand hK.measurable hu.memLp.aestronglyMeasurable
      hφ.memLp.aestronglyMeasurable) (abs_nonlocalIntegrand_le_ae hK u φ)

/-- A quadratic bound for the form on `H^s(ℝᵈ)`. -/
theorem abs_nonlocalForm_le_add (hK : IsNonlocalKernel s lam Lam A K)
    (hu : HasGlobalEnergy s u) (hφ : HasGlobalEnergy s φ) :
    |nonlocalForm K u φ| ≤ 1 / 2 * ((Lam + 1) * gagliardoSq s u + Lam * gagliardoSq s φ +
      2 * A * ∫ x, φ x ^ 2) := by
  obtain ⟨h1, h2⟩ := integrable_add_sq_mul_kernelDrift hK hφ.memLp
  have h3 : Integrable (fun z : E × E ↦
      (Lam + 1) * ((u z.1 - u z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) +
        Lam * ((φ z.1 - φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))) (volume.prod volume) :=
    (hu.integrable_sq_sub.const_mul _).add (hφ.integrable_sq_sub.const_mul _)
  rw [nonlocalForm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) (by norm_num)
  refine (integral_mono_ae (integrable_nonlocalIntegrand_of_hasGlobalEnergy hK hu hφ).abs
    (h3.add h1) (abs_nonlocalIntegrand_le_ae hK u φ)).trans ?_
  rw [integral_add' h3 h1, integral_add (hu.integrable_sq_sub.const_mul _)
    (hφ.integrable_sq_sub.const_mul _), integral_const_mul, integral_const_mul]
  exact add_le_add le_rfl h2

/-- The pointwise form of Gårding's inequality. -/
theorem mul_sq_sub_le_nonlocalIntegrand {k T a b K₁ K₂ : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k)
    (h1 : lam * k ≤ K₁) (h2 : lam * k ≤ K₂) (hT : 0 ≤ T) (hD : (K₁ - K₂) ^ 2 ≤ T * k) :
    lam / 2 * ((a - b) ^ 2 * k) ≤ (a - b) * (a * K₁ - b * K₂) + (a ^ 2 + b ^ 2) * T / lam := by
  have h3 : lam * k * (a - b) ^ 2 ≤ (K₁ + K₂) / 2 * (a - b) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h4 := (abs_le.1 (abs_half_mul_mul_le hlam hk hT hD (a - b) (a + b))).1
  have h5 : T * (a + b) ^ 2 / (8 * lam) ≤ (a ^ 2 + b ^ 2) * T / lam := by
    have h6 : T * (a + b) ^ 2 ≤ T * (2 * (a ^ 2 + b ^ 2)) := by
      gcongr
      exact add_sq_le
    rw [div_le_div_iff₀ (by positivity) hlam]
    nlinarith [mul_nonneg hT (by positivity : 0 ≤ a ^ 2 + b ^ 2)]
  linarith

/-- Integrated form of a pointwise lower bound of the integrand of the form, with a symmetric error
term `D`. -/
theorem mul_gagliardoSq_le_of_ae_le (hu : Integrable (nonlocalIntegrand K u v) (volume.prod volume))
    (hv : Integrable (fun z : E × E ↦ (v z.1 - v z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
      (volume.prod volume)) {D : E × E → ℝ} (hsymm : ∀ z, D z.swap = D z)
    (hD : Integrable (fun z : E × E ↦ v z.1 ^ 2 * D z) (volume.prod volume))
    (h : ∀ᵐ z ∂(volume.prod volume : Measure (E × E)),
      lam / 2 * ((v z.1 - v z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) ≤
        nonlocalIntegrand K u v z + lam⁻¹ * ((v z.1 ^ 2 + v z.2 ^ 2) * D z)) :
    lam / 4 * gagliardoSq s v ≤
      nonlocalForm K u v + lam⁻¹ * ∫ z : E × E, v z.1 ^ 2 * D z ∂(volume.prod volume) := by
  have e : (fun z : E × E ↦ (v z.1 ^ 2 + v z.2 ^ 2) * D z) = fun z ↦
      v z.1 ^ 2 * D z + v z.swap.1 ^ 2 * D z.swap := by
    simp only [hsymm, Prod.fst_swap, add_mul]
  have hD' : Integrable (fun z : E × E ↦ (v z.1 ^ 2 + v z.2 ^ 2) * D z) (volume.prod volume) := by
    rw [e]
    exact hD.add hD.swap
  have h1 := integral_mono_ae (hv.const_mul _) (hu.add (hD'.const_mul _)) h
  rw [integral_const_mul, integral_add' hu (hD'.const_mul _), integral_const_mul, e,
    integral_add_swap hD] at h1
  rw [nonlocalForm, gagliardoSq]
  linarith

/-- **Gårding's inequality**: `(lam/4) [v]² ≤ E(v, v) + (A/lam) ∫ v²` for `v ∈ H^s(ℝᵈ)`. -/
theorem gagliardoSq_le_nonlocalForm (hK : IsNonlocalKernel s lam Lam A K)
    (hv : HasGlobalEnergy s v) :
    lam / 4 * gagliardoSq s v ≤ nonlocalForm K v v + A / lam * ∫ x, v x ^ 2 := by
  refine (mul_gagliardoSq_le_of_ae_le (integrable_nonlocalIntegrand_of_hasGlobalEnergy hK hv hv)
    hv.integrable_sq_sub (kernelDrift_swap s K) (integrable_sq_mul_kernelDrift hK hv.memLp)
    (hK.ae_bounds.mono fun z hz ↦ ?_)).trans ?_
  · rw [nonlocalIntegrand, inv_mul_eq_div]
    exact mul_sq_sub_le_nonlocalIntegrand hK.lam_pos (by positivity) hz.1 hz.2.1
      (kernelDrift_nonneg s K z) (sq_sub_eq_kernelDrift_mul s K z).le
  · rw [div_eq_inv_mul, mul_assoc]
    have := inv_nonneg.2 hK.lam_pos.le
    gcongr
    exact integral_sq_mul_kernelDrift_le hK hv.memLp

/-- For symmetric kernels the form is nonnegative and controls the energy:
`(lam/2) [v]² ≤ E(v, v)`. -/
theorem gagliardoSq_le_nonlocalForm_of_symm (hK : IsNonlocalKernel s lam Lam A K)
    (hsymm : ∀ x y, K x y = K y x) (hv : HasGlobalEnergy s v) :
    lam / 2 * gagliardoSq s v ≤ nonlocalForm K v v := by
  rw [nonlocalForm, gagliardoSq, div_eq_inv_mul, one_div, mul_assoc, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae (hv.integrable_sq_sub.const_mul _)
    (integrable_nonlocalIntegrand_of_hasGlobalEnergy hK hv hv) ?_) (by norm_num)
  filter_upwards [hK.ae_bounds] with z hz
  rw [nonlocalIntegrand, hsymm z.2 z.1]
  have := mul_le_mul_of_nonneg_left hz.1 (sq_nonneg (v z.1 - v z.2))
  linarith

/-! ### The bounded bilinear form -/

/-- The form is additive in the first argument, on `H^s(ℝᵈ)`. -/
theorem nonlocalForm_add_left (hK : IsNonlocalKernel s lam Lam A K) (hu : HasGlobalEnergy s u)
    (hv : HasGlobalEnergy s v) (hφ : HasGlobalEnergy s φ) :
    nonlocalForm K (u + v) φ = nonlocalForm K u φ + nonlocalForm K v φ :=
  nonlocalForm_add_left_of_integrable (integrable_nonlocalIntegrand_of_hasGlobalEnergy hK hu hφ)
    (integrable_nonlocalIntegrand_of_hasGlobalEnergy hK hv hφ)

/-- The form is additive in the second argument, on `H^s(ℝᵈ)`. -/
theorem nonlocalForm_add_right (hK : IsNonlocalKernel s lam Lam A K) (hu : HasGlobalEnergy s u)
    (hφ : HasGlobalEnergy s φ) (hψ : HasGlobalEnergy s ψ) :
    nonlocalForm K u (φ + ψ) = nonlocalForm K u φ + nonlocalForm K u ψ :=
  nonlocalForm_add_right_of_integrable (integrable_nonlocalIntegrand_of_hasGlobalEnergy hK hu hφ)
    (integrable_nonlocalIntegrand_of_hasGlobalEnergy hK hu hψ)

/-- A bilinear map bounded by `C (‖u‖² + ‖v‖²)` is bounded by `2 C ‖u‖ ‖v‖`. -/
theorem _root_.LinearMap.abs_le_two_mul_of_abs_le_add_sq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {C : ℝ}
    (hB : ∀ u v, |B u v| ≤ C * (‖u‖ ^ 2 + ‖v‖ ^ 2)) (u v : V) : |B u v| ≤ 2 * C * ‖u‖ * ‖v‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hu' := norm_pos_iff.2 hu
  have hv' := norm_pos_iff.2 hv
  have h := hB (‖u‖⁻¹ • u) (‖v‖⁻¹ • v)
  rw [norm_smul, norm_smul, norm_inv, norm_inv, norm_norm, norm_norm, inv_mul_cancel₀ hu'.ne',
    inv_mul_cancel₀ hv'.ne', map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    abs_mul, abs_mul, abs_of_pos (inv_pos.2 hu'), abs_of_pos (inv_pos.2 hv'),
    inv_mul_le_iff₀ hv', inv_mul_le_iff₀ hu'] at h
  linarith

/-- Sums in `H^s(ℝᵈ)` are pointwise a.e. -/
theorem coeFn_add_globalEnergySpace (u v : GlobalEnergySpace d s) :
    ((u + v : GlobalEnergySpace d s) : E → ℝ) =ᵐ[volume] (u : E → ℝ) + (v : E → ℝ) :=
  ae_restrict_coe_top.1 (Lp.coeFn_add u.toLp v.toLp)

/-- Multiples in `H^s(ℝᵈ)` are pointwise a.e. -/
theorem coeFn_smul_globalEnergySpace (c : ℝ) (u : GlobalEnergySpace d s) :
    ((c • u : GlobalEnergySpace d s) : E → ℝ) =ᵐ[volume] fun x ↦ c * (u : E → ℝ) x :=
  ae_restrict_coe_top.1 (Lp.coeFn_smul c u.toLp)

/-- The form as a bilinear map on the Hilbert space `H^s(ℝᵈ)`. -/
def nonlocalFormₗ (hs : s ∈ Ioo (0 : ℝ) 1) (hK : IsNonlocalKernel s lam Lam A K) :
    GlobalEnergySpace d s →ₗ[ℝ] GlobalEnergySpace d s →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u φ ↦ nonlocalForm K u φ)
    (fun u v φ ↦ by
      rw [nonlocalForm_congr_ae_left (coeFn_add_globalEnergySpace u v),
        nonlocalForm_add_left hK (hasGlobalEnergy_coe hs u) (hasGlobalEnergy_coe hs v)
          (hasGlobalEnergy_coe hs φ)])
    (fun c u φ ↦ by
      rw [nonlocalForm_congr_ae_left (coeFn_smul_globalEnergySpace c u)]
      exact nonlocalForm_const_mul_left K u φ c)
    (fun u φ ψ ↦ by
      rw [nonlocalForm_congr_ae_right (coeFn_add_globalEnergySpace φ ψ),
        nonlocalForm_add_right hK (hasGlobalEnergy_coe hs u) (hasGlobalEnergy_coe hs φ)
          (hasGlobalEnergy_coe hs ψ)])
    (fun c u φ ↦ by
      rw [nonlocalForm_congr_ae_right (coeFn_smul_globalEnergySpace c φ)]
      exact nonlocalForm_const_mul_right K u φ c)

/-- The quadratic bound of the form in the norm of `H^s(ℝᵈ)`. -/
theorem abs_nonlocalFormₗ_le (hs : s ∈ Ioo (0 : ℝ) 1) (hK : IsNonlocalKernel s lam Lam A K)
    (u φ : GlobalEnergySpace d s) :
    |nonlocalFormₗ hs hK u φ| ≤ (|Lam| + 1 + A) * (‖u‖ ^ 2 + ‖φ‖ ^ 2) := by
  refine (abs_nonlocalForm_le_add hK (hasGlobalEnergy_coe hs u) (hasGlobalEnergy_coe hs φ)).trans ?_
  have h1 := gagliardoSq_le_norm_sq hs u
  have h2 := gagliardoSq_le_norm_sq hs φ
  have h3 := integral_sq_le_norm_sq hs φ
  have h4 : (Lam + 1) * gagliardoSq s u ≤ (|Lam| + 1) * ‖u‖ ^ 2 :=
    mul_le_mul (by linarith [le_abs_self Lam]) h1 (gagliardoSq_nonneg s _) (by positivity)
  have h5 : Lam * gagliardoSq s φ ≤ |Lam| * ‖φ‖ ^ 2 :=
    mul_le_mul (le_abs_self Lam) h2 (gagliardoSq_nonneg s _) (abs_nonneg _)
  have h6 := mul_le_mul_of_nonneg_left h3 hK.drift_nonneg
  have h7 : 0 ≤ (|Lam| + 1) * ‖φ‖ ^ 2 := by positivity
  have h8 : 0 ≤ (|Lam| + 1) * ‖u‖ ^ 2 := by positivity
  have h9 : 0 ≤ A * ‖u‖ ^ 2 := mul_nonneg hK.drift_nonneg (sq_nonneg _)
  nlinarith [sq_nonneg ‖φ‖]

/-- **The form as a bounded bilinear form** on the Hilbert space `H^s(ℝᵈ)`. -/
def nonlocalFormCLM (hs : s ∈ Ioo (0 : ℝ) 1) (hK : IsNonlocalKernel s lam Lam A K) :
    GlobalEnergySpace d s →L[ℝ] GlobalEnergySpace d s →L[ℝ] ℝ :=
  (nonlocalFormₗ hs hK).mkContinuous₂ (2 * (|Lam| + 1 + A)) fun u φ ↦
    (nonlocalFormₗ hs hK).abs_le_two_mul_of_abs_le_add_sq (abs_nonlocalFormₗ_le hs hK) u φ

/-- The bounded bilinear form is `nonlocalForm`. -/
theorem nonlocalFormCLM_apply (hs : s ∈ Ioo (0 : ℝ) 1) (hK : IsNonlocalKernel s lam Lam A K)
    (u φ : GlobalEnergySpace d s) : nonlocalFormCLM hs hK u φ = nonlocalForm K u φ := rfl

end EllipticRegularity
