import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.Basic
import PDEResLib.Toolkit.FunctionalAnalysis.Duality.DualityExistence
import PDEResLib.Toolkit.ODE.GronwallIntegral

/-!
# Existence by duality for evolution equations (time layer)

The time layer of the duality existence method (Lions' transposition method). A linear evolution
problem `∂ₜ g + A(t) g = S` on `(a, b)` with values in a real Hilbert space `H` is solved in
`L²(a, b; H)` by testing against objects `φ` whose time profiles `h φ : ℝ → H` solve the backward
adjoint problem with final value `h φ (b) = 0`; the adjoint image `P* φ = −∂ₜ h φ + A(t)* h φ`
lies in `L²(a, b; H)`. The a priori estimate for the adjoint is a **backward energy estimate**:
the integrated form

  `‖h t‖² + α ∫ₜᵇ N ≤ λ ∫ₜᵇ ‖h‖² + 2 ∫ₜᵇ ⟪P* φ, h⟫`,   `t ∈ [a, b]`,

of `−½ d/dt ‖h‖² + α N ≤ ⟪P* φ, h⟫ + (λ/2) ‖h‖²` (`N ≥ 0` a dissipation) gives, by Grönwall's
inequality backward in time, `sup ‖h‖ + (α ∫ₐᵇ N)^{1/2} ≲ ‖P* φ‖_{L²(a, b; H)}`. A data
functional bounded by `‖h φ (a)‖ + (α ∫ₐᵇ N)^{1/2}` is then represented by some `g ∈ L²(a, b; H)`
through the abstract duality principle (`LinearMap.exists_inner_eq_of_norm_le`).

## Main definitions

* `PDEResLib.TimeDependent.backwardEnergyConst a b λ = 2 √(b − a) e^{λ⁺ (b − a)}`.

## Main results

* `TimeDependent.norm_le_of_backward_energy_le`: the backward energy estimate.
* `TimeDependent.exists_inner_eq_of_backward_energy_le`: existence of a solution
  `g ∈ L²(a, b; H)` with `⟪g, P* φ⟫ = ℓ φ` for all `φ`.
* `TimeDependent.ae_eq_add_integral_of_forall_integral_mul_deriv_eq`: the sense of the initial
  datum (du Bois-Reymond): if `−∫ₐᵇ q η' = η(a) c + ∫ₐᵇ w η` for all smooth `η` vanishing on
  `[b, ∞)`, then `q t = c + ∫ₐᵗ w` for a.e. `t ∈ (a, b)`.

## References

* J.-L. Lions, *Équations différentielles opérationnelles et problèmes aux limites*, 1961.
* R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *Uncertainty principle and kinetic
  equations*, J. Funct. Anal. 255 (2008), Prop. 8.1 and p. 2035;
  *Global existence and full regularity of the Boltzmann equation without angular cutoff*,
  Comm. Math. Phys. 304 (2011), Thm. 4.2.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ContDiff ENNReal Interval

noncomputable section

namespace PDEResLib

/-! ### Grönwall's inequality for the right side and with a dissipation -/

/-- **Grönwall's inequality for the right side**: if `φ t ≤ C + ∫_a^t β φ` on `[a, b]`, with
`β ≥ 0` a.e. integrable and `β φ` integrable, then also `C + ∫_a^t β φ ≤ C exp (∫_a^t β)`. -/
theorem add_integral_mul_le_mul_exp_of_le {φ β : ℝ → ℝ} {a b C : ℝ}
    (hβ : IntervalIntegrable β volume a b) (hβ0 : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβφ : IntervalIntegrable (fun s ↦ β s * φ s) volume a b)
    (hφ : ∀ t ∈ Icc a b, φ t ≤ C + ∫ s in a..t, β s * φ s) {t : ℝ} (ht : t ∈ Icc a b) :
    C + ∫ s in a..t, β s * φ s ≤ C * Real.exp (∫ s in a..t, β s) := by
  have hβΦ : IntervalIntegrable (fun s ↦ β s * (C + ∫ r in a..s, β r * φ r)) volume a b :=
    hβ.mul_continuousOn (continuousOn_const.add
      (intervalIntegral.continuousOn_primitive_interval' hβφ left_mem_uIcc))
  refine le_mul_exp_of_le_add_integral_mul_const hβ hβ0 hβΦ (fun τ hτ ↦ ?_) ht
  have hs : uIcc a τ ⊆ uIcc a b := uIcc_subset_uIcc_left (Icc_subset_uIcc hτ)
  refine add_le_add_right (intervalIntegral.integral_mono_ae_restrict hτ.1 (hβφ.mono_set hs)
    (hβΦ.mono_set hs) ?_) C
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hτ.2) hβ0,
    ae_restrict_mem measurableSet_Icc] with s h0 hsτ
  exact mul_le_mul_of_nonneg_left (hφ s ⟨hsτ.1, hsτ.2.trans hτ.2⟩) h0

/-- **Energy inequality with a dissipation** (Grönwall). Let `E` be continuous on `[a, b]` with
`E s ≤ K + ∫_a^s e`, `K ≥ 0`, and `e + D ≤ S + β E` a.e. on `(a, b)` with `D, S, β ≥ 0`
integrable. Then `E t + ∫_a^t D ≤ (K + ∫_a^b S) exp (∫_a^b β)` for `t ∈ [a, b]`. -/
theorem add_integral_le_mul_exp_of_ae_add_le {E e D S β : ℝ → ℝ} {a b K : ℝ} (hK : 0 ≤ K)
    (hEc : ContinuousOn E (Icc a b)) (he : IntervalIntegrable e volume a b)
    (hD : IntervalIntegrable D volume a b) (hS : IntervalIntegrable S volume a b)
    (hβ : IntervalIntegrable β volume a b) (hD0 : ∀ s, 0 ≤ D s) (hS0 : ∀ s, 0 ≤ S s)
    (hβ0 : ∀ᵐ s ∂volume.restrict (Ioo a b), 0 ≤ β s)
    (hE : ∀ s ∈ Icc a b, E s ≤ K + ∫ r in a..s, e r)
    (hle : ∀ᵐ s ∂volume.restrict (Ioo a b), e s + D s ≤ S s + β s * E s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    E t + ∫ s in a..t, D s ≤ (K + ∫ s in a..b, S s) * Real.exp (∫ s in a..b, β s) := by
  have hab := ht.1.trans ht.2
  have hβE : IntervalIntegrable (fun s ↦ β s * E s) volume a b :=
    hβ.mul_continuousOn (by rwa [uIcc_of_le hab])
  rw [restrict_Ioo_eq_restrict_Icc] at hle hβ0
  have h1 : ∀ τ ∈ Icc a b,
      E τ + ∫ s in a..τ, D s ≤ K + (∫ s in a..b, S s) + ∫ s in a..τ, β s * E s := fun τ hτ ↦ by
    have hs : uIcc a τ ⊆ uIcc a b := uIcc_subset_uIcc_left (Icc_subset_uIcc hτ)
    have h2 := intervalIntegral.integral_mono_ae_restrict hτ.1
      ((he.add hD).mono_set hs) ((hS.add hβE).mono_set hs)
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hτ.2) hle)
    rw [intervalIntegral.integral_add (he.mono_set hs) (hD.mono_set hs),
      intervalIntegral.integral_add (hS.mono_set hs) (hβE.mono_set hs)] at h2
    linarith [hE τ hτ, intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2 (ae_of_all _ hS0)
      hS]
  have h3 := add_integral_mul_le_mul_exp_of_le hβ hβ0 hβE (fun τ hτ ↦ (le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hτ.1 fun s _ ↦ hD0 s)).trans (h1 τ hτ)) ht
  refine ((h1 t ht).trans h3).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (add_nonneg hK (intervalIntegral.integral_nonneg hab fun s _ ↦ hS0 s)))
  exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hβ0) hβ

namespace TimeDependent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The constant of the backward energy estimate on `[a, b]` with Gårding constant `λ`:
`2 √L e^{λ⁺ L}`, `L = b − a`, `λ⁺ = max λ 0`. -/
def backwardEnergyConst (a b lam : ℝ) : ℝ :=
  2 * √(b - a) * Real.exp (max lam 0 * (b - a))

/-- `backwardEnergyConst a b lam` is nonnegative. -/
theorem backwardEnergyConst_nonneg (a b lam : ℝ) : 0 ≤ backwardEnergyConst a b lam := by
  unfold backwardEnergyConst; positivity

/-- The backward Grönwall bound: `‖h t‖² + α ∫ₜᵇ N ≤ C₀ e^{λ⁺ (b − a)}` on `[a, b]`, where
`C₀ = 2 S ∫ₐᵇ ‖f‖` and `S` bounds `‖h‖` on `[a, b]`. -/
private theorem sq_norm_add_le_of_backward_energy_le {a b α lam S : ℝ} (hα : 0 ≤ α)
    {h f : ℝ → H} {N : ℝ → ℝ} (hh : ContinuousOn h (Icc a b))
    (hf : IntegrableOn (fun s ↦ ‖f s‖) (Ioo a b)) (hS : ∀ t ∈ Icc a b, ‖h t‖ ≤ S)
    (hN : ∀ s ∈ Icc a b, 0 ≤ N s)
    (hE : ∀ t ∈ Icc a b, ‖h t‖ ^ 2 + α * (∫ s in t..b, N s) ≤
      lam * (∫ s in t..b, ‖h s‖ ^ 2) + 2 * ∫ s in t..b, ⟪f s, h s⟫) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖h t‖ ^ 2 + α * (∫ s in t..b, N s) ≤
      2 * S * (∫ s in Ioo a b, ‖f s‖) * Real.exp (max lam 0 * (b - a)) := by
  set μ := max lam 0
  set C₀ := 2 * S * ∫ s in Ioo a b, ‖f s‖
  have hμ : 0 ≤ μ := le_max_right _ _
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS t ht)
  have hC₀ : 0 ≤ C₀ := by positivity
  -- in the reversed time `r = b - t`
  have h1 : ∀ r ∈ Icc 0 (b - a), ‖h (b - r)‖ ^ 2 + α * (∫ s in (b - r)..b, N s) ≤
      C₀ + ∫ s in 0..r, μ * ‖h (b - s)‖ ^ 2 := fun r hr ↦ by
    have hr' : b - r ∈ Icc a b := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hfh := abs_intervalIntegral_le_setIntegral (g := fun s ↦ ⟪f s, h s⟫) (hf.const_mul S)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ (abs_real_inner_le_norm _ _).trans
        (by rw [mul_comm]; gcongr; exact hS s (Ioo_subset_Icc_self hs)))
      hr' ⟨hr'.1.trans hr'.2, le_rfl⟩
    rw [integral_const_mul] at hfh
    have hI : 0 ≤ ∫ s in (b - r)..b, ‖h s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hr'.2 fun _ _ ↦ by positivity
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun s ↦ ‖h s‖ ^ 2), sub_zero]
    linarith [hE _ hr', mul_le_mul_of_nonneg_right (le_max_left lam 0) hI, le_abs_self
      (∫ s in (b - r)..b, ⟪f s, h s⟫)]
  have hc : ContinuousOn (fun r ↦ μ * ‖h (b - r)‖ ^ 2) (Icc 0 (b - a)) :=
    continuousOn_const.mul ((hh.comp (by fun_prop) fun r hr ↦
      ⟨by linarith [hr.2], by linarith [hr.1]⟩).norm.pow 2)
  have htr : b - t ∈ Icc 0 (b - a) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h2 := (h1 _ htr).trans (add_integral_mul_le_mul_exp_of_le (β := fun _ ↦ μ)
    intervalIntegrable_const (ae_of_all _ fun _ ↦ hμ)
    (hc.intervalIntegrable_of_Icc (by linarith [ht.1, ht.2])) (fun r hr ↦ (le_add_of_nonneg_right
      (mul_nonneg hα (intervalIntegral.integral_nonneg (by linarith [hr.1]) fun s hs ↦
        hN s ⟨by linarith [hr.2, hs.1], hs.2⟩))).trans (h1 r hr)) htr)
  rw [sub_sub_cancel, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₀)
  simpa [mul_comm] using mul_le_mul_of_nonneg_left htr.2 hμ

/-- **Backward energy estimate** (Grönwall's inequality backward in time). If for every
`t ∈ [a, b]`

  `‖h t‖² + α ∫ₜᵇ N ≤ λ ∫ₜᵇ ‖h‖² + 2 ∫ₜᵇ ⟪f, h⟫`

(the integrated form of `−½ d/dt ‖h‖² + α N ≤ ⟪f, h⟫ + (λ/2) ‖h‖²` with `h(b) = 0`), with `h`
continuous on `[a, b]`, `f ∈ L²(a, b; H)`, `α ≥ 0` and `N ≥ 0` on `[a, b]`, then
`‖h t‖ ≤ K ‖f‖_{L²(a, b; H)}` on `[a, b]` and `(α ∫ₐᵇ N)^{1/2} ≤ K ‖f‖_{L²(a, b; H)}`, with
`K = backwardEnergyConst a b λ = 2 √(b − a) e^{λ⁺ (b − a)}`. No integrability of `N` is
assumed. -/
theorem norm_le_of_backward_energy_le {a b α lam : ℝ} (hab : a ≤ b) (hα : 0 ≤ α)
    {h f : ℝ → H} {N : ℝ → ℝ} (hh : ContinuousOn h (Icc a b))
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hN : ∀ s ∈ Icc a b, 0 ≤ N s)
    (hE : ∀ t ∈ Icc a b, ‖h t‖ ^ 2 + α * (∫ s in t..b, N s) ≤
      lam * (∫ s in t..b, ‖h s‖ ^ 2) + 2 * ∫ s in t..b, ⟪f s, h s⟫) :
    (∀ t ∈ Icc a b, ‖h t‖ ≤ backwardEnergyConst a b lam *
        (eLpNorm f 2 (volume.restrict (Ioo a b))).toReal) ∧
      √(α * ∫ s in a..b, N s) ≤ backwardEnergyConst a b lam *
        (eLpNorm f 2 (volume.restrict (Ioo a b))).toReal := by
  set F := (eLpNorm f 2 (volume.restrict (Ioo a b))).toReal
  have hKF : 0 ≤ backwardEnergyConst a b lam * F :=
    mul_nonneg (backwardEnergyConst_nonneg a b lam) ENNReal.toReal_nonneg
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hh.norm
  have hP : ∫ s in Ioo a b, ‖f s‖ ≤ √(b - a) * F := by
    have := setIntegral_norm_le_eLpNorm hab one_le_two hf
    rw [Real.sqrt_eq_rpow]; convert this using 3; norm_num
  have h1 : ∀ t ∈ Icc a b, ‖h t‖ ^ 2 + α * (∫ s in t..b, N s) ≤
      ‖h t₀‖ * (backwardEnergyConst a b lam * F) := fun t ht ↦ by
    refine (sq_norm_add_le_of_backward_energy_le hα hh (hf.integrable one_le_two).norm
      (fun t ht ↦ hmax ht) hN hE ht).trans ?_
    calc _ ≤ 2 * ‖h t₀‖ * (√(b - a) * F) * Real.exp (max lam 0 * (b - a)) := by gcongr
      _ = _ := by rw [backwardEnergyConst]; ring
  have h0 : ∀ t ∈ Icc a b, 0 ≤ α * ∫ s in t..b, N s := fun t ht ↦
    mul_nonneg hα (intervalIntegral.integral_nonneg ht.2 fun s hs ↦ hN s ⟨ht.1.trans hs.1, hs.2⟩)
  have hS : ‖h t₀‖ ≤ backwardEnergyConst a b lam * F := by
    nlinarith [h1 t₀ ht₀, h0 t₀ ht₀, norm_nonneg (h t₀)]
  refine ⟨fun t ht ↦ (hmax ht).trans hS, (Real.sqrt_le_left hKF).2 ?_⟩
  nlinarith [h1 a ⟨le_rfl, hab⟩, sq_nonneg ‖h a‖, mul_le_mul_of_nonneg_right hS hKF]

/-- **Existence by duality for a linear evolution equation** (Lions' transposition method; very
weak solutions). Test objects `φ ∈ V` carry a time profile `h φ : ℝ → H`, continuous on `[a, b]`
(typically the solution of the backward adjoint problem with `h φ (b) = 0`), and an adjoint image
`Pstar φ ∈ L²(a, b; H)` (`= −∂ₜ h φ + A(t)* h φ`). If the backward energy inequality holds for
every `φ` and the data functional satisfies `|ℓ φ| ≤ M (‖h φ (a)‖ + (α ∫ₐᵇ N φ)^{1/2})`, there is
`g ∈ L²(a, b; H)` with `⟪g, Pstar φ⟫_{L²(a, b; H)} = ℓ φ` for all `φ` and
`‖g‖ ≤ 2 K M`, `K = backwardEnergyConst a b λ`. The map `φ ↦ h φ` need not be linear. -/
theorem exists_inner_eq_of_backward_energy_le [CompleteSpace H] {a b α lam M : ℝ} (hab : a ≤ b)
    (hα : 0 ≤ α) (hM : 0 ≤ M) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (h : V → ℝ → H) (Pstar : V →ₗ[ℝ] Lp H 2 (volume.restrict (Ioo a b))) (N : V → ℝ → ℝ)
    (hh : ∀ φ, ContinuousOn (h φ) (Icc a b)) (hN : ∀ φ, ∀ s ∈ Icc a b, 0 ≤ N φ s)
    (hE : ∀ φ, ∀ t ∈ Icc a b, ‖h φ t‖ ^ 2 + α * (∫ s in t..b, N φ s) ≤
      lam * (∫ s in t..b, ‖h φ s‖ ^ 2) + 2 * ∫ s in t..b, ⟪(Pstar φ : ℝ → H) s, h φ s⟫)
    (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ∀ φ, |ℓ φ| ≤ M * (‖h φ a‖ + √(α * ∫ s in a..b, N φ s))) :
    ∃ g : Lp H 2 (volume.restrict (Ioo a b)),
      (∀ φ, ⟪g, Pstar φ⟫ = ℓ φ) ∧ ‖g‖ ≤ 2 * backwardEnergyConst a b lam * M := by
  have hK := backwardEnergyConst_nonneg a b lam
  refine LinearMap.exists_inner_eq_of_norm_le Pstar ℓ (by positivity) fun φ ↦ ?_
  obtain ⟨h1, h2⟩ := norm_le_of_backward_energy_le hab hα (hh φ) (Lp.memLp (Pstar φ)) (hN φ)
    (hE φ)
  rw [← Lp.norm_def] at h1 h2
  calc |ℓ φ| ≤ M * (‖h φ a‖ + √(α * ∫ s in a..b, N φ s)) := hℓ φ
    _ ≤ M * (backwardEnergyConst a b lam * ‖Pstar φ‖ +
        backwardEnergyConst a b lam * ‖Pstar φ‖) := by
      gcongr; exact h1 a ⟨le_rfl, hab⟩
    _ = 2 * backwardEnergyConst a b lam * M * ‖Pstar φ‖ := by ring

/-- For `f ∈ L²(a, b; E')`, `v ∈ E` and `η` continuous, `t ↦ f(t)(v) η(t)` is integrable. -/
theorem integrableOn_apply_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    {f : ℝ → StrongDual ℝ E} (hf : MemLp f 2 (volume.restrict (Ioo a b))) (v : E) {η : ℝ → ℝ}
    (hη : Continuous η) : IntegrableOn (fun t ↦ f t v * η t) (Ioo a b) :=
  IntegrableOn.mul_continuousOn_of_subset
    ((hf.integrable one_le_two).apply_continuousLinearMap v) hη.continuousOn measurableSet_Ioo
    isCompact_Icc Ioo_subset_Icc_self

/-- For `g ∈ L²(a, b; E)`, `a ≤ b`, the function `‖g‖²` is interval integrable on `[a, b]`. -/
theorem intervalIntegrable_norm_sq {E : Type*} [NormedAddCommGroup E] {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → E} (hg : MemLp g 2 (volume.restrict (Ioo a b))) :
    IntervalIntegrable (fun s ↦ ‖g s‖ ^ 2) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg)

/-- **Initial value of a very weak solution** (du Bois-Reymond lemma with a boundary term). Let `q`
be locally integrable and `w` integrable on `(a, b)`. If `−∫ₐᵇ q η' = η(a) c + ∫ₐᵇ w η` for every
smooth `η` vanishing on `[b, ∞)`, then `q t = c + ∫ₐᵗ w` for a.e. `t ∈ (a, b)`: `q` has an
absolutely continuous representative with value `c` at `a` (applied to `q t = ⟨g(t), ψ⟩`, this is
the sense of the initial datum of a very weak solution, AMUXY 2008 JFA p. 2035). -/
theorem ae_eq_add_integral_of_forall_integral_mul_deriv_eq {a b c : ℝ} {q w : ℝ → ℝ}
    (hq : LocallyIntegrableOn q (Ioo a b)) (hw : IntegrableOn w (Ioo a b))
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ t, b ≤ t → η t = 0) →
      -∫ t in Ioo a b, q t * deriv η t = η a * c + ∫ t in Ioo a b, w t * η t) :
    ∀ᵐ t ∂(volume.restrict (Ioo a b)), q t = c + ∫ s in a..t, w s := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty (not_lt.2 hba)]
  set R : ℝ → ℝ := fun t ↦ c + ∫ s in a..t, w s
  have hwi : IntervalIntegrable w volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hw
  have hRac : AbsolutelyContinuousOnInterval R a b := by
    simpa [AbsolutelyContinuousOnInterval, R] using
      hwi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hRc : ContinuousOn R (Ioo a b) :=
    (uIcc_of_le hab.le ▸ hRac.continuousOn).mono Ioo_subset_Icc_self
  have hD := hq.sub (hRc.locallyIntegrableOn measurableSet_Ioo)
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine (isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hD fun g hg hgc hgU ↦ ?_).mono
    fun t ht htI ↦ sub_eq_zero.1 (ht htI)
  -- the test function `η = ∫_b^· g`, with `η' = g`, `η = 0` on `[b, ∞)`
  have hg0 : ∀ t, t ∉ Ioo a b → g t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun h' ↦ ht (hgU h')
  set η : ℝ → ℝ := fun t ↦ ∫ s in b..t, g s
  have hη' (t : ℝ) : HasDerivAt η (g t) t :=
    (hg.continuous.integral_hasStrictDerivAt b t).hasDerivAt
  have hdη : deriv η = g := funext fun t ↦ (hη' t).deriv
  have hηb : ∀ t, b ≤ t → η t = 0 := fun t ht ↦ by
    refine (intervalIntegral.integral_congr (g := 0) fun s hs ↦ hg0 s fun hs' ↦ ?_).trans (by simp)
    exact (not_lt.2 (uIcc_of_le ht ▸ hs).1) hs'.2
  have hηs : ContDiff ℝ ∞ η :=
    contDiff_infty_iff_deriv.2 ⟨fun t ↦ (hη' t).differentiableAt, hdη ▸ hg⟩
  have key := h η hηs hηb
  -- integration by parts: `∫ₐᵇ R g = −c η(a) − ∫ₐᵇ w η`
  have hIBP := hRac.integral_mul_deriv_eq_deriv_mul
    (hηs.of_le (mod_cast le_top)).contDiffOn.absolutelyContinuousOnInterval
  have hdR : ∫ x in a..b, deriv R x * η x = ∫ x in a..b, w x * η x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hwi.ae_hasDerivAt_integral] with x hx hxI
    rw [((hx (uIoc_subset_uIcc hxI) a left_mem_uIcc).const_add c).deriv]
  rw [hdR, hdη, hηb b le_rfl,
    intervalIntegral_eq_setIntegral_Ioo hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le] at hIBP
  have hint {F : ℝ → ℝ} (hF : LocallyIntegrableOn F (Ioo a b)) :
      IntegrableOn (fun x ↦ F x * g x) (Ioo a b) :=
    ((integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right _ _).trans (subset_tsupport g))).1
        ((hF.integrableOn_compact_subset hgU hgc).mul_continuousOn hg.continuous.continuousOn
          hgc)).integrableOn
  rw [hdη] at key
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b)
    fun x hx ↦ (by simp [hg0 x hx])]
  simp only [smul_eq_mul, mul_comm (g _), Pi.sub_apply, sub_mul]
  rw [integral_sub (hint hq) (hint (hRc.locallyIntegrableOn measurableSet_Ioo)), hIBP]
  simp only [R, intervalIntegral.integral_same]
  linarith

end TimeDependent

end PDEResLib
