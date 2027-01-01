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

/-- The relative antisymmetric part is symmetric. -/
theorem kernelDrift_swap (s : ℝ) (K : E → E → ℝ) (z : E × E) :
    kernelDrift s K z.swap = kernelDrift s K z := by
  simp only [kernelDrift, Prod.fst_swap, Prod.snd_swap]
  rw [norm_sub_rev, ← neg_sub (K z.1 z.2), neg_sq]

/-- `∬ (g(x)² + g(y)²) (K(x, y) − K(y, x))² |x − y|^{d+2s}` converges and is at most
`2 A ∫ g²`. -/
theorem integrable_add_sq_mul_kernelDrift (hK : IsNonlocalKernel s lam Lam A K) {g : E → ℝ}
    (hg : MemLp g 2 volume) :
    Integrable (fun z : E × E ↦ (g z.1 ^ 2 + g z.2 ^ 2) * kernelDrift s K z)
        (volume.prod volume) ∧
      ∫ z : E × E, (g z.1 ^ 2 + g z.2 ^ 2) * kernelDrift s K z ∂(volume.prod volume) ≤
        2 * A * ∫ x, g x ^ 2 := by
  have h1 := integrable_sq_mul_kernelDrift hK hg
  have e : (fun z : E × E ↦ g z.2 ^ 2 * kernelDrift s K z) =
      (fun z : E × E ↦ g z.1 ^ 2 * kernelDrift s K z) ∘ Prod.swap := by
    funext z
    simp only [Function.comp_apply, kernelDrift_swap, Prod.fst_swap]
  have h2 : Integrable (fun z : E × E ↦ g z.2 ^ 2 * kernelDrift s K z) (volume.prod volume) := by
    rw [e]
    exact h1.swap
  have h3 : ∫ z : E × E, g z.2 ^ 2 * kernelDrift s K z ∂(volume.prod volume) =
      ∫ z : E × E, g z.1 ^ 2 * kernelDrift s K z ∂(volume.prod volume) := by
    rw [e]
    exact integral_prod_swap (μ := (volume : Measure E)) (ν := (volume : Measure E))
      fun z : E × E ↦ g z.1 ^ 2 * kernelDrift s K z
  simp only [add_mul]
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, h3]
  linarith [integral_sq_mul_kernelDrift_le hK hg]

/-- The pointwise bounds of the kernel at `(x, y)` and `(y, x)`. -/
theorem IsNonlocalKernel.ae_bounds (hK : IsNonlocalKernel s lam Lam A K) :
    ∀ᵐ z : E × E ∂volume.prod volume,
      lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) ≤ K z.1 z.2 ∧
      lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) ≤ K z.2 z.1 ∧
      K z.1 z.2 ≤ Lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) ∧
      K z.2 z.1 ≤ Lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) := by
  filter_upwards [hK.lower, hK.transpose.lower, hK.upper, hK.transpose.upper] with z h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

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
  have e : (a - b) * (a * K₁ - b * K₂) =
      (K₁ + K₂) / 2 * (a - b) ^ 2 + (K₁ - K₂) / 2 * ((a - b) * (a + b)) := by ring
  have h3 : lam * k * (a - b) ^ 2 ≤ (K₁ + K₂) / 2 * (a - b) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h4 : -((K₁ - K₂) / 2 * ((a - b) * (a + b))) ≤
      lam / 2 * ((a - b) ^ 2 * k) + (a ^ 2 + b ^ 2) * T / lam := by
    have h5 : ((K₁ - K₂) / 2 * ((a - b) * (a + b))) ^ 2 ≤
        (lam / 2 * ((a - b) ^ 2 * k)) * ((a ^ 2 + b ^ 2) * T / lam) := by
      have h6 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := add_sq_le
      calc ((K₁ - K₂) / 2 * ((a - b) * (a + b))) ^ 2 =
          (K₁ - K₂) ^ 2 * ((a - b) ^ 2 * (a + b) ^ 2) / 4 := by ring
        _ ≤ (T * k) * ((a - b) ^ 2 * (2 * (a ^ 2 + b ^ 2))) / 4 := by gcongr
        _ = _ := by field_simp; ring
    have hP : 0 ≤ lam / 2 * ((a - b) ^ 2 * k) := by positivity
    have hQ : 0 ≤ (a ^ 2 + b ^ 2) * T / lam := by positivity
    refine (neg_le_abs _).trans (abs_le_of_sq_le_sq ?_ (add_nonneg hP hQ))
    nlinarith [mul_nonneg hP hQ, sq_nonneg (lam / 2 * ((a - b) ^ 2 * k)),
      sq_nonneg ((a ^ 2 + b ^ 2) * T / lam)]
  rw [e]
  linarith

/-- **Gårding's inequality**: `(lam/4) [v]² ≤ E(v, v) + (A/lam) ∫ v²` for `v ∈ H^s(ℝᵈ)`. -/
theorem gagliardoSq_le_nonlocalForm (hK : IsNonlocalKernel s lam Lam A K)
    (hv : HasGlobalEnergy s v) :
    lam / 4 * gagliardoSq s v ≤ nonlocalForm K v v + A / lam * ∫ x, v x ^ 2 := by
  obtain ⟨h1, h2⟩ := integrable_add_sq_mul_kernelDrift hK hv.memLp
  have hi := integrable_nonlocalIntegrand_of_hasGlobalEnergy hK hv hv
  have h3 : ∫ z : E × E, lam / 2 * ((v z.1 - v z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
      ∂(volume.prod volume) ≤ ∫ z : E × E, (nonlocalIntegrand K v v z +
        lam⁻¹ * ((v z.1 ^ 2 + v z.2 ^ 2) * kernelDrift s K z)) ∂(volume.prod volume) := by
    refine integral_mono_ae (hv.integrable_sq_sub.const_mul _) (hi.add (h1.const_mul _)) ?_
    filter_upwards [hK.ae_bounds] with z hz
    have := mul_sq_sub_le_nonlocalIntegrand (a := v z.1) (b := v z.2) hK.lam_pos
      (by positivity) hz.1 hz.2.1 (kernelDrift_nonneg s K z) (sq_sub_eq_kernelDrift_mul s K z).le
    rw [nonlocalIntegrand, inv_mul_eq_div]
    exact this
  rw [integral_const_mul, integral_add hi (h1.const_mul _), integral_const_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hK.lam_pos.le)
  have h5 : lam⁻¹ * (2 * A * ∫ x, v x ^ 2) = 2 * (A / lam * ∫ x, v x ^ 2) := by ring
  rw [h5] at h4
  rw [nonlocalForm, gagliardoSq]
  linarith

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

/-- The form depends only on the a.e. class of the second argument. -/
theorem nonlocalForm_congr_ae_right (h : φ =ᵐ[volume] ψ) (K : E → E → ℝ) (u : E → ℝ) :
    nonlocalForm K u φ = nonlocalForm K u ψ := by
  unfold nonlocalForm nonlocalIntegrand
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with z h1 h2
  rw [h1, h2]

/-- The form is additive in the first argument, on `H^s(ℝᵈ)`. -/
theorem nonlocalForm_add_left (hK : IsNonlocalKernel s lam Lam A K) (hu : HasGlobalEnergy s u)
    (hv : HasGlobalEnergy s v) (hφ : HasGlobalEnergy s φ) :
    nonlocalForm K (u + v) φ = nonlocalForm K u φ + nonlocalForm K v φ := by
  unfold nonlocalForm
  rw [← mul_add, ← integral_add (integrable_nonlocalIntegrand_of_hasGlobalEnergy hK hu hφ)
    (integrable_nonlocalIntegrand_of_hasGlobalEnergy hK hv hφ)]
  congr 2
  funext z
  simp only [nonlocalIntegrand, Pi.add_apply]
  ring

/-- The form is additive in the second argument, on `H^s(ℝᵈ)`. -/
theorem nonlocalForm_add_right (hK : IsNonlocalKernel s lam Lam A K) (hu : HasGlobalEnergy s u)
    (hφ : HasGlobalEnergy s φ) (hψ : HasGlobalEnergy s ψ) :
    nonlocalForm K u (φ + ψ) = nonlocalForm K u φ + nonlocalForm K u ψ := by
  unfold nonlocalForm
  rw [← mul_add, ← integral_add (integrable_nonlocalIntegrand_of_hasGlobalEnergy hK hu hφ)
    (integrable_nonlocalIntegrand_of_hasGlobalEnergy hK hu hψ)]
  congr 2
  funext z
  simp only [nonlocalIntegrand, Pi.add_apply]
  ring

/-- The form is homogeneous in the first argument. -/
theorem nonlocalForm_const_mul_left (K : E → E → ℝ) (u φ : E → ℝ) (c : ℝ) :
    nonlocalForm K (fun x ↦ c * u x) φ = c * nonlocalForm K u φ := by
  have e : nonlocalIntegrand K (fun x ↦ c * u x) φ = fun z ↦ c * nonlocalIntegrand K u φ z := by
    funext z
    simp only [nonlocalIntegrand]
    ring
  unfold nonlocalForm
  rw [e, integral_const_mul]
  ring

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
