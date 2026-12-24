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

namespace PDEResLib.TimeDependent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The constant of the backward energy estimate on `[a, b]` with Gårding constant `λ`:
`2 √L e^{λ⁺ L}`, `L = b − a`, `λ⁺ = max λ 0`. -/
def backwardEnergyConst (a b lam : ℝ) : ℝ :=
  2 * √(b - a) * Real.exp (max lam 0 * (b - a))

/-- `backwardEnergyConst a b lam` is nonnegative. -/
theorem backwardEnergyConst_nonneg (a b lam : ℝ) : 0 ≤ backwardEnergyConst a b lam := by
  unfold backwardEnergyConst; positivity

/-- The pointwise backward Grönwall bound: `‖h t‖² ≤ C₀ e^{λ⁺ (b − t)}` on `[a, b]`, where
`C₀ = 2 S ∫ₐᵇ ‖f‖` and `S` bounds `‖h‖` on `[a, b]`. -/
private theorem sq_norm_le_of_backward_energy_le {a b α lam S : ℝ} (hα : 0 ≤ α)
    {h f : ℝ → H} {N : ℝ → ℝ} (hh : ContinuousOn h (Icc a b))
    (hf : IntegrableOn (fun s => ‖f s‖) (Ioo a b)) (hS : ∀ t ∈ Icc a b, ‖h t‖ ≤ S)
    (hN : ∀ s ∈ Icc a b, 0 ≤ N s)
    (hE : ∀ t ∈ Icc a b, ‖h t‖ ^ 2 + α * (∫ s in t..b, N s) ≤
      lam * (∫ s in t..b, ‖h s‖ ^ 2) + 2 * ∫ s in t..b, ⟪f s, h s⟫) :
    (∀ t ∈ Icc a b, ‖h t‖ ^ 2 + α * (∫ s in t..b, N s) ≤
      max lam 0 * (∫ s in t..b, ‖h s‖ ^ 2) + 2 * S * ∫ s in Ioo a b, ‖f s‖) ∧
    ∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤
      2 * S * (∫ s in Ioo a b, ‖f s‖) * Real.exp (max lam 0 * (b - t)) := by
  set μ := max lam 0
  set C₀ := 2 * S * ∫ s in Ioo a b, ‖f s‖
  have hμ : 0 ≤ μ := le_max_right _ _
  have hlμ : lam ≤ μ := le_max_left _ _
  have h1 : ∀ t ∈ Icc a b, ‖h t‖ ^ 2 + α * (∫ s in t..b, N s) ≤
      μ * (∫ s in t..b, ‖h s‖ ^ 2) + C₀ := fun t ht => by
    have hI : 0 ≤ ∫ s in t..b, ‖h s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht.2 fun _ _ => by positivity
    have hfh : |∫ s in t..b, ⟪f s, h s⟫| ≤ ∫ s in Ioo a b, S * ‖f s‖ :=
      abs_intervalIntegral_le_setIntegral (hf.const_mul S)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
          (abs_real_inner_le_norm _ _).trans (by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hS s (Ioo_subset_Icc_self hs)) (norm_nonneg _)))
        ht ⟨ht.1.trans ht.2, le_rfl⟩
    rw [integral_const_mul] at hfh
    have h2 : 2 * ∫ s in t..b, ⟪f s, h s⟫ ≤ C₀ := by
      simp only [C₀]; linarith [le_abs_self (∫ s in t..b, ⟪f s, h s⟫)]
    linarith [hE t ht, mul_le_mul_of_nonneg_right hlμ hI]
  refine ⟨h1, fun t ht => ?_⟩
  -- Grönwall's inequality for `ψ r = ‖h (-r)‖²` on `[-b, -a]`
  have hψc : ContinuousOn (fun r => μ * ‖h (-r)‖ ^ 2) (Icc (-b) (-a)) :=
    continuousOn_const.mul ((hh.norm.pow 2).comp continuousOn_neg fun r hr =>
      ⟨le_neg.1 hr.2, neg_le.1 hr.1⟩)
  have hG := le_mul_exp_of_le_add_integral_mul_const (φ := fun r => ‖h (-r)‖ ^ 2)
    (β := fun _ => μ) (C := C₀) (a := -b) (b := -a) intervalIntegrable_const
    (Eventually.of_forall fun _ => hμ)
    ((hψc.mono (uIcc_subset_Icc ⟨le_rfl, ?_⟩ ⟨?_, le_rfl⟩)).intervalIntegrable)
    (fun r hr => by
      have hr' : -r ∈ Icc a b := ⟨le_neg.1 hr.2, neg_le.1 hr.1⟩
      have hN0 : 0 ≤ ∫ s in -r..b, N s :=
        intervalIntegral.integral_nonneg hr'.2 fun s hs => hN s ⟨hr'.1.trans hs.1, hs.2⟩
      have e : ∫ s in -b..r, μ * ‖h (-s)‖ ^ 2 = μ * (∫ s in -r..b, ‖h s‖ ^ 2) := by
        rw [intervalIntegral.integral_comp_neg (fun s => μ * ‖h s‖ ^ 2), neg_neg,
          intervalIntegral.integral_const_mul]
      have h3 := h1 (-r) hr'
      rw [e]
      linarith [mul_nonneg hα hN0])
    (t := -t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  · simp only [neg_neg, intervalIntegral.integral_const, smul_eq_mul] at hG
    convert hG using 3; ring
  · linarith [ht.1, ht.2]
  · linarith [ht.1, ht.2]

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
  set K := backwardEnergyConst a b lam
  set μ := max lam 0
  have hμ : 0 ≤ μ := le_max_right _ _
  have hK : K = 2 * √(b - a) * Real.exp (μ * (b - a)) := rfl
  have hKF : 0 ≤ K * F := mul_nonneg (backwardEnergyConst_nonneg a b lam) ENNReal.toReal_nonneg
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hh.norm
  have hS : ∀ t ∈ Icc a b, ‖h t‖ ≤ ‖h t₀‖ := fun t ht => hmax ht
  have hS0 : 0 ≤ ‖h t₀‖ := norm_nonneg _
  set S := ‖h t₀‖
  set P := ∫ s in Ioo a b, ‖f s‖
  have hP : P ≤ √(b - a) * F := by
    have := setIntegral_norm_le_eLpNorm hab one_le_two hf
    rw [Real.sqrt_eq_rpow]; convert this using 3; norm_num
  have hP0 : 0 ≤ P := setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _
  obtain ⟨h1, h2⟩ := sq_norm_le_of_backward_energy_le hα hh (hf.integrable one_le_two).norm hS hN
    hE
  have hC : 2 * S * P * Real.exp (μ * (b - a)) ≤ S * (K * F) := by
    rw [hK]
    calc 2 * S * P * Real.exp (μ * (b - a)) ≤ 2 * S * (√(b - a) * F) * Real.exp (μ * (b - a)) :=
          by gcongr
      _ = _ := by ring
  have hSK : S ≤ K * F := by
    have h3 : S ^ 2 ≤ S * (K * F) := (h2 t₀ ht₀).trans (le_trans (by
      gcongr; exact ht₀.1) hC)
    nlinarith
  refine ⟨fun t ht => (hS t ht).trans hSK, ?_⟩
  -- `λ⁺ ∫ₐᵇ ‖h‖² ≤ C₀ (e^{λ⁺ (b − a)} − 1)`, `C₀ = 2 S P`
  set C₀ := 2 * S * P
  have hint : μ * (∫ s in a..b, ‖h s‖ ^ 2) ≤ C₀ * (Real.exp (μ * (b - a)) - 1) := by
    have hderiv : ∀ s ∈ uIcc a b, HasDerivAt (fun s => -C₀ * Real.exp (μ * (b - s)))
        (μ * (C₀ * Real.exp (μ * (b - s)))) s := fun s _ => by
      have h0 : HasDerivAt (fun s => μ * (b - s)) (μ * (0 - 1)) s :=
        ((hasDerivAt_const s b).sub (hasDerivAt_id' s)).const_mul μ
      exact (h0.exp.const_mul (-C₀)).congr_deriv (by ring)
    have hcont : Continuous fun s => μ * (C₀ * Real.exp (μ * (b - s))) := by fun_prop
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.integral_mono_on hab
      (((hh.norm.pow 2).const_smul μ).intervalIntegrable_of_Icc hab)
      (hcont.intervalIntegrable _ _) fun s hs => ?_).trans_eq ?_
    · exact mul_le_mul_of_nonneg_left (h2 s hs) hμ
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
      simp only [sub_self, mul_zero, Real.exp_zero]; ring
  have hN' : α * (∫ s in a..b, N s) ≤ (K * F) ^ 2 := by
    have := h1 a ⟨le_rfl, hab⟩
    have hexp : 0 ≤ Real.exp (μ * (b - a)) := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right hSK (mul_nonneg (mul_nonneg hP0 hexp) zero_le_two)]
  calc √(α * ∫ s in a..b, N s) ≤ √((K * F) ^ 2) := Real.sqrt_le_sqrt hN'
    _ = K * F := Real.sqrt_sq hKF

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
  refine LinearMap.exists_inner_eq_of_norm_le Pstar ℓ (by positivity) fun φ => ?_
  obtain ⟨h1, h2⟩ := norm_le_of_backward_energy_le hab hα (hh φ) (Lp.memLp (Pstar φ)) (hN φ)
    (hE φ)
  rw [← Lp.norm_def] at h1 h2
  calc |ℓ φ| ≤ M * (‖h φ a‖ + √(α * ∫ s in a..b, N φ s)) := hℓ φ
    _ ≤ M * (backwardEnergyConst a b lam * ‖Pstar φ‖ +
        backwardEnergyConst a b lam * ‖Pstar φ‖) := by
      gcongr; exact h1 a ⟨le_rfl, hab⟩
    _ = 2 * backwardEnergyConst a b lam * M * ‖Pstar φ‖ := by ring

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
  set R : ℝ → ℝ := fun t => ∫ s in a..t, w s
  have hwi : IntervalIntegrable w volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hw
  have hRac : AbsolutelyContinuousOnInterval R a b :=
    hwi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hRc : ContinuousOn (fun t => c + R t) (Icc a b) :=
    continuousOn_const.add (f := fun _ => c) (g := R) (by
      simpa only [uIcc_of_le hab.le] using hRac.continuousOn)
  have hD : LocallyIntegrableOn (fun t => q t - (c + R t)) (Ioo a b) :=
    hq.sub ((hRc.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine (isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hD fun g hg hgc hgU => ?_).mono
    fun t ht htI => sub_eq_zero.1 (ht htI)
  -- the test function `η = ∫_b^· g`, with `η' = g`, `η = 0` on `[b, ∞)`
  have hg0 : ∀ t, t ∉ Ioo a b → g t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h' => ht (hgU h')
  set η : ℝ → ℝ := fun t => ∫ s in b..t, g s
  have hη' : ∀ t, HasDerivAt η (g t) t := fun t =>
    (hg.continuous.integral_hasStrictDerivAt b t).hasDerivAt
  have hdη : deriv η = g := funext fun t => (hη' t).deriv
  have hηb : ∀ t, b ≤ t → η t = 0 := fun t ht => by
    simp only [η]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => hg0 s fun hs' => ?_]
    · simp
    rw [uIcc_of_le ht] at hs; exact (not_lt.2 hs.1) hs'.2
  have hηs : ContDiff ℝ ∞ η :=
    contDiff_infty_iff_deriv.2 ⟨fun t => (hη' t).differentiableAt, hdη ▸ hg⟩
  have key := h η hηs hηb
  rw [hdη] at key
  -- integration by parts: `∫ₐᵇ (c + R) g = −c η(a) − ∫ₐᵇ w η`
  have hηac : AbsolutelyContinuousOnInterval η a b :=
    (hηs.of_le (mod_cast le_top)).contDiffOn.absolutelyContinuousOnInterval
  have hIBP := hRac.integral_mul_deriv_eq_deriv_mul hηac
  have hRa : R a = 0 := intervalIntegral.integral_same
  rw [hdη, hηb b le_rfl, mul_zero, zero_sub, hRa, zero_mul, neg_zero, zero_sub] at hIBP
  have hdR : ∫ x in a..b, deriv R x * η x = ∫ x in a..b, w x * η x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hwi.ae_hasDerivAt_integral] with x hx hxI
    rw [(hx (uIoc_subset_uIcc hxI) a left_mem_uIcc).deriv]
  have hg1 : ∫ x in a..b, g x = -η a := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hη' x)
      (hg.continuous.intervalIntegrable _ _), hηb b le_rfl, zero_sub]
  have hcR : ∫ x in a..b, (c + R x) * g x = -(η a * c) - ∫ x in a..b, w x * η x := by
    simp only [add_mul]
    rw [intervalIntegral.integral_add ((hg.continuous.intervalIntegrable _ _).const_mul c)
      (ContinuousOn.intervalIntegrable (u := fun x => R x * g x)
        (hRac.continuousOn.mul hg.continuous.continuousOn)),
      intervalIntegral.integral_const_mul, hg1, hIBP, hdR]
    ring
  -- conclusion
  have hint : ∀ F : ℝ → ℝ, IntegrableOn F (tsupport g) →
      IntegrableOn (fun x => g x * F x) (Ioo a b) := fun F hF =>
    ((integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_left _ _).trans (subset_tsupport g))).1
        (hF.continuousOn_mul hg.continuous.continuousOn hgc)).integrableOn
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => (by simp [hg0 x hx])]
  simp only [smul_eq_mul, mul_sub]
  rw [integral_sub (hint q (hq.integrableOn_compact_subset hgU hgc))
    (hint _ ((hRc.mono (hgU.trans Ioo_subset_Icc_self)).integrableOn_compact hgc))]
  have e1 : ∫ x in Ioo a b, g x * q x = -(η a * c + ∫ x in Ioo a b, w x * η x) := by
    rw [← key, neg_neg]; exact integral_congr_ae (ae_of_all _ fun x => mul_comm (g x) (q x))
  have e2 : ∫ x in Ioo a b, g x * (c + R x) = -(η a * c) - ∫ x in Ioo a b, w x * η x := by
    rw [← intervalIntegral_eq_setIntegral_Ioo hab.le, ← intervalIntegral_eq_setIntegral_Ioo hab.le,
      ← hcR]
    exact intervalIntegral.integral_congr fun x _ => mul_comm _ _
  rw [e1, e2]; ring

end PDEResLib.TimeDependent
