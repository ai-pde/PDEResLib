import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import PDEResearchLib.Toolkit.FunctionalAnalysis.Distributions.TestFunctionPairing

/-!
# Taylor-subtracted extensions of `|x|^{-λ}`

For `λ > d` the function `x ↦ ‖x‖^{-λ}` on `ℝᵈ` is not locally integrable at the origin. Given
an integer `k > λ − d − 1` and `a > 0`, the *Taylor-subtracted extension* is

  `⟨F_a^k, φ⟩ = ∫_{‖x‖ ≤ a} (φ(x) − P^k_φ(x)) ‖x‖^{-λ} dx + ∫_{‖x‖ > a} φ(x) ‖x‖^{-λ} dx`,

where `P^k_φ(x) = Σ_{j ≤ k} (1/j!) D^jφ(0)[x, …, x]` is the Taylor polynomial of `φ` of degree `k`
at `0` (in the iterated-Fréchet-derivative form, equal to the multi-index sum
`Σ_{|α| ≤ k} ∂^αφ(0) x^α / α!`).

## Main declarations

* `taylorPoly`, `taylorExt` — `P^k_φ` and `F_a^k φ`;
* `norm_sub_taylorPoly_le` — Taylor's bound `|φ(x) − P^k_φ(x)| ≤ M ‖x‖^{k+1}/(k+1)!` with
  `M = sup ‖D^{k+1}φ‖` (via the one-variable Lagrange remainder along the ray `t ↦ tx`);
* `integrableOn_taylorSub` — the inner integrand is integrable on `‖x‖ ≤ a` (uses `k+1 > λ − d`);
* `integrableOn_outer` — the outer integrand is integrable on `‖x‖ > a`;
* `taylorExt_add`, `taylorExt_smul` — `F_a^k` is linear on `C_c^∞(ℝᵈ)`;
* `abs_taylorExt_le` — the continuity estimate
  `|⟨F_a^k, φ⟩| ≤ C_{a,d,k,λ} sup ‖D^{k+1}φ‖ + (∫_{K ∩ {‖x‖ > a}} ‖x‖^{-λ}) sup |φ|`
  for `supp φ ⊆ K`;
* `taylorExt_eq_of_notMem_tsupport` — `F_a^k` agrees with `‖x‖^{-λ}` on `ℝᵈ ∖ {0}`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace PDEResLib.TaylorSubtractedExtension

open PDEResLib.TestFunctionPairing

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The Taylor polynomial of degree `k` of `φ` at `0`:
`P^k_φ(x) = Σ_{j ≤ k} (1/j!) D^jφ(0)[x, …, x]`. -/
noncomputable def taylorPoly (k : ℕ) (φ : E → ℝ) (x : E) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), ((j.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ j φ 0 (fun _ => x)

/-- The Taylor-subtracted extension `F_a^k` of `‖x‖^{-λ}`, as a functional on test functions. -/
noncomputable def taylorExt (lam : ℝ) (k : ℕ) (a : ℝ) (φ : E → ℝ) : ℝ :=
  (∫ x in Metric.closedBall (0 : E) a, (φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam)) +
    ∫ x in (Metric.closedBall (0 : E) a)ᶜ, φ x * ‖x‖ ^ (-lam)

/-! ## Taylor's bound along rays -/

/-- Derivatives of `φ` along the ray `t ↦ t x`: `(d/dt)^j φ(t x) = D^jφ(t x)[x, …, x]`. -/
theorem iteratedDeriv_ray {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : E) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun s : ℝ => φ (s • x)) t = iteratedFDeriv ℝ j φ (t • x) (fun _ => x) := by
  set L : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ x with hL
  have hfun : (fun s : ℝ => φ (s • x)) = φ ∘ L := by
    funext s
    simp [hL, ContinuousLinearMap.toSpanSingleton_apply]
  rw [hfun, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_right hφ t (WithTop.coe_le_coe.mpr le_top),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [hL, ContinuousLinearMap.toSpanSingleton_apply]

/-- **Taylor's bound**: `|φ(x) − P^k_φ(x)| ≤ M ‖x‖^{k+1} / (k+1)!` when `‖D^{k+1}φ‖ ≤ M`. -/
theorem norm_sub_taylorPoly_le {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (k : ℕ) {M : ℝ}
    (hM : ∀ y, ‖iteratedFDeriv ℝ (k + 1) φ y‖ ≤ M) (x : E) :
    |φ x - taylorPoly k φ x| ≤ M * ‖x‖ ^ (k + 1) / (k + 1).factorial := by
  set g : ℝ → ℝ := fun s => φ (s • x) with hg_def
  have hg : ContDiff ℝ ∞ g := hφ.comp (contDiff_id.smul contDiff_const)
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hU : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := by
    rw [hI]; exact uniqueDiffOn_Icc zero_lt_one
  have hwithin : ∀ j : ℕ, ∀ s ∈ uIcc (0 : ℝ) 1,
      iteratedDerivWithin j g (uIcc 0 1) s = iteratedDeriv j g s := fun j s hs =>
    iteratedDerivWithin_eq_iteratedDeriv hU (hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt hs
  have hcd : ContDiffOn ℝ k g (uIcc 0 1) := (hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k g (uIcc 0 1)) (uIoo 0 1) := by
    have h1 : Differentiable ℝ (iteratedDeriv k g) :=
      hg.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top k))
    refine h1.differentiableOn.congr fun s hs => hwithin k s ?_
    rw [uIoo_of_le zero_le_one] at hs
    rw [hI]
    exact Ioo_subset_Icc_self hs
  obtain ⟨x', hx', heq⟩ :=
    taylor_mean_remainder_lagrange (f := g) (x₀ := 0) (x := 1) (n := k) zero_ne_one hcd hdiff
  have h0I : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by rw [hI]; exact ⟨le_rfl, zero_le_one⟩
  have hpoly : taylorWithinEval g k (uIcc 0 1) 0 1 = taylorPoly k φ x := by
    rw [taylor_within_apply, taylorPoly]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hwithin j 0 h0I, hg_def, iteratedDeriv_ray hφ x j 0]
    simp
  have hx'I : x' ∈ uIcc (0 : ℝ) 1 := by
    rw [uIoo_of_le zero_le_one] at hx'
    rw [hI]
    exact Ioo_subset_Icc_self hx'
  have hrem : iteratedDerivWithin (k + 1) g (uIcc 0 1) x' =
      iteratedFDeriv ℝ (k + 1) φ (x' • x) (fun _ => x) := by
    rw [hwithin (k + 1) x' hx'I, hg_def, iteratedDeriv_ray hφ x (k + 1) x']
  have hbound : ‖iteratedFDeriv ℝ (k + 1) φ (x' • x) (fun _ => x)‖ ≤ M * ‖x‖ ^ (k + 1) := by
    calc ‖iteratedFDeriv ℝ (k + 1) φ (x' • x) (fun _ => x)‖
        ≤ ‖iteratedFDeriv ℝ (k + 1) φ (x' • x)‖ * ∏ _i : Fin (k + 1), ‖x‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ (k + 1) φ (x' • x)‖ * ‖x‖ ^ (k + 1) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ M * ‖x‖ ^ (k + 1) := mul_le_mul_of_nonneg_right (hM _) (by positivity)
  have hg1 : g 1 = φ x := by simp [hg_def]
  rw [hg1, hpoly] at heq
  rw [heq, hrem]
  have hfact : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
  rw [sub_zero, one_pow, mul_one, abs_div, abs_of_pos hfact]
  exact div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using hbound) hfact.le

/-! ## Integrability -/

/-- `‖x‖^μ` is integrable on balls of `ℝᵈ` when `μ > −d`. -/
theorem integrableOn_norm_rpow_ball (hd : 1 ≤ d) {μ : ℝ} (hμ : -(d : ℝ) < μ) (a : ℝ) :
    IntegrableOn (fun x : E => ‖x‖ ^ μ) (Metric.ball (0 : E) a) := by
  haveI : Nontrivial E := by
    refine nontrivial_of_ne (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) 0 ?_
    intro h
    have := congrArg (fun v : E => v ⟨0, hd⟩) h
    simp at this
  have key := MeasureTheory.integrableOn_fun_norm_addHaar (volume : Measure E)
    (f := fun s : ℝ => s ^ μ) (r := a)
  refine key.mpr ?_
  have hexp : -1 < ((d : ℝ) - 1) + μ := by linarith
  have h1 : IntegrableOn (fun y : ℝ => y ^ (((d : ℝ) - 1) + μ)) (Ioo 0 a) := by
    rcases le_or_gt 0 a with ha | ha
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mp
        (intervalIntegral.intervalIntegrable_rpow' hexp)
    · rw [Ioo_eq_empty (by linarith)]
      exact integrableOn_empty
  refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioo
  have hy0 : 0 < y := hy.1
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  rw [Real.rpow_add hy0, ← Real.rpow_natCast, Nat.cast_pred hd]

/-- `taylorPoly k φ` is continuous. -/
theorem continuous_taylorPoly (k : ℕ) (φ : E → ℝ) : Continuous (taylorPoly k φ) := by
  unfold taylorPoly
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul
    ((iteratedFDeriv ℝ j φ 0).coe_continuous.comp (continuous_pi fun _ => continuous_id))

/-- Pointwise bound for the inner integrand: `|φ − P^k_φ| ‖x‖^{-λ} ≤ (M/(k+1)!) ‖x‖^{k+1−λ}`. -/
theorem norm_taylorSub_mul_le {lam : ℝ} (hlam : 0 < lam) {k : ℕ} {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {M : ℝ} (hM : ∀ y, ‖iteratedFDeriv ℝ (k + 1) φ y‖ ≤ M) (x : E) :
    ‖(φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam)‖ ≤
      M / (k + 1).factorial * ‖x‖ ^ ((k + 1 : ℝ) - lam) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  by_cases hx : x = 0
  · subst hx
    rw [norm_zero, Real.zero_rpow (neg_ne_zero.mpr hlam.ne'), mul_zero, norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
  · have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    calc |φ x - taylorPoly k φ x| * ‖x‖ ^ (-lam)
        ≤ (M * ‖x‖ ^ (k + 1) / (k + 1).factorial) * ‖x‖ ^ (-lam) :=
          mul_le_mul_of_nonneg_right (norm_sub_taylorPoly_le hφ k hM x)
            (Real.rpow_nonneg (norm_nonneg x) _)
      _ = M / (k + 1).factorial * ‖x‖ ^ ((k + 1 : ℝ) - lam) := by
          rw [sub_eq_add_neg, Real.rpow_add hx0, ← Real.rpow_natCast]
          push_cast
          ring

/-- **Integrability of the Taylor-subtracted integrand** on `‖x‖ ≤ a`, for `k + 1 > λ − d`. -/
theorem integrableOn_taylorSub (hd : 1 ≤ d) {lam : ℝ} (hlam : (d : ℝ) < lam) {k : ℕ}
    (hk : lam - d < k + 1) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (a : ℝ) :
    IntegrableOn (fun x : E => (φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam))
      (Metric.closedBall (0 : E) a) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, ‖iteratedFDeriv ℝ (k + 1) φ y‖ ≤ M :=
    (hsupp.iteratedFDeriv (k + 1)).exists_bound_of_continuous
      (hφ.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
  have hker : IntegrableOn (fun x : E => M / (k + 1).factorial * ‖x‖ ^ ((k + 1 : ℝ) - lam))
      (Metric.closedBall (0 : E) a) :=
    ((integrableOn_norm_rpow_ball hd (by linarith) (a + 1)).mono_set
      (Metric.closedBall_subset_ball (lt_add_one a))).const_mul _
  refine Integrable.mono' hker ?_ (ae_of_all _ fun x => norm_taylorSub_mul_le (by linarith) hφ hM x)
  exact ((hφ.continuous.sub (continuous_taylorPoly k φ)).measurable.mul
    (measurable_norm.pow_const _)).aestronglyMeasurable

/-- **Integrability of the outer integrand** `φ ‖x‖^{-λ}` on `‖x‖ > a`, `a > 0`. -/
theorem integrableOn_outer {lam : ℝ} (hlam : 0 ≤ lam) {φ : E → ℝ} (hφc : Continuous φ)
    (hsupp : HasCompactSupport φ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : E => φ x * ‖x‖ ^ (-lam)) (Metric.closedBall (0 : E) a)ᶜ := by
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hφc
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hmeas : AEStronglyMeasurable (fun x : E => φ x * ‖x‖ ^ (-lam)) volume :=
    (hφc.measurable.mul (measurable_norm.pow_const _)).aestronglyMeasurable
  have hsub : IntegrableOn (fun x : E => φ x * ‖x‖ ^ (-lam))
      (tsupport φ ∩ (Metric.closedBall (0 : E) a)ᶜ) := by
    apply Measure.integrableOn_of_bounded (M := M * a ^ (-lam))
    · exact (lt_of_le_of_lt (measure_mono inter_subset_left) hsupp.isCompact.measure_lt_top).ne
    · exact hmeas
    · refine (ae_restrict_iff' ((isClosed_tsupport φ).measurableSet.inter
        measurableSet_closedBall.compl)).mpr (ae_of_all _ fun x hx => ?_)
      have hxa : a ≤ ‖x‖ := by
        have := hx.2
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at this
        exact this.le
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hM x)
        (Real.rpow_le_rpow_of_nonpos ha hxa (by linarith)) (Real.rpow_nonneg (norm_nonneg x) _) hM0
  have hdecomp : (Metric.closedBall (0 : E) a)ᶜ =
      (tsupport φ ∩ (Metric.closedBall (0 : E) a)ᶜ) ∪
        ((tsupport φ)ᶜ ∩ (Metric.closedBall (0 : E) a)ᶜ) := by
    rw [← union_inter_distrib_right, union_compl_self, univ_inter]
  rw [hdecomp]
  refine hsub.union ?_
  refine (integrableOn_zero (μ := volume)).congr_fun (fun x hx => ?_)
    ((isClosed_tsupport φ).measurableSet.compl.inter measurableSet_closedBall.compl)
  simp [image_eq_zero_of_notMem_tsupport hx.1]

/-! ## Linearity -/

/-- If `φ` is smooth and `ψ` is smooth, then `taylorPoly k (φ + ψ) x` equals `taylorPoly k φ x +
taylorPoly k ψ x`. -/
theorem taylorPoly_add {k : ℕ} {φ ψ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (x : E) : taylorPoly k (φ + ψ) x = taylorPoly k φ x + taylorPoly k ψ x := by
  unfold taylorPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_add_apply (hφ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    (hψ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt, add_apply]
  ring

/-- If `φ` is smooth, then `taylorPoly k (c • φ) x` equals `c * taylorPoly k φ x`. -/
theorem taylorPoly_smul {k : ℕ} {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (x : E) :
    taylorPoly k (c • φ) x = c * taylorPoly k φ x := by
  unfold taylorPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_const_smul_apply (hφ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
    smul_apply, smul_eq_mul]
  ring

/-- **`F_a^k` is additive** on `C_c^∞(ℝᵈ)`. -/
theorem taylorExt_add (hd : 1 ≤ d) {lam : ℝ} (hlam : (d : ℝ) < lam) {k : ℕ}
    (hk : lam - d < k + 1) {φ ψ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ) {a : ℝ} (ha : 0 < a) :
    taylorExt lam k a (φ + ψ) = taylorExt lam k a φ + taylorExt lam k a ψ := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := integrableOn_taylorSub hd hlam hk hφ hφs a
  have h2 := integrableOn_taylorSub hd hlam hk hψ hψs a
  have h3 := integrableOn_outer (lam := lam) (by linarith) hφ.continuous hφs ha
  have h4 := integrableOn_outer (lam := lam) (by linarith) hψ.continuous hψs ha
  have e1 : (fun x : E => ((φ + ψ) x - taylorPoly k (φ + ψ) x) * ‖x‖ ^ (-lam)) =
      fun x => (φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam) +
        (ψ x - taylorPoly k ψ x) * ‖x‖ ^ (-lam) := by
    funext x
    rw [taylorPoly_add hφ hψ, Pi.add_apply]
    ring
  have e2 : (fun x : E => (φ + ψ) x * ‖x‖ ^ (-lam)) =
      fun x => φ x * ‖x‖ ^ (-lam) + ψ x * ‖x‖ ^ (-lam) := by
    funext x
    rw [Pi.add_apply]
    ring
  unfold taylorExt
  rw [e1, e2, integral_add h1 h2, integral_add h3 h4]
  ring

/-- **`F_a^k` is homogeneous** on `C_c^∞(ℝᵈ)`. -/
theorem taylorExt_smul {lam : ℝ} {k : ℕ} {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (a : ℝ) :
    taylorExt lam k a (c • φ) = c * taylorExt lam k a φ := by
  have e1 : (fun x : E => ((c • φ) x - taylorPoly k (c • φ) x) * ‖x‖ ^ (-lam)) =
      fun x => c * ((φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam)) := by
    funext x
    rw [taylorPoly_smul hφ, Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : (fun x : E => (c • φ) x * ‖x‖ ^ (-lam)) = fun x => c * (φ x * ‖x‖ ^ (-lam)) := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  unfold taylorExt
  rw [e1, e2, integral_const_mul, integral_const_mul]
  ring

/-! ## The continuity estimate -/

/-- **Continuity estimate** for `F_a^k`: with `‖D^{k+1}φ‖ ≤ M` and `|φ| ≤ M₀`,
`|⟨F_a^k, φ⟩| ≤ (∫_{‖x‖≤a} ‖x‖^{k+1−λ} / (k+1)!) M + (∫_{supp φ ∩ {‖x‖>a}} ‖x‖^{-λ}) M₀`. -/
theorem abs_taylorExt_le (hd : 1 ≤ d) {lam : ℝ} (hlam : (d : ℝ) < lam) {k : ℕ}
    (hk : lam - d < k + 1) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {a : ℝ} (ha : 0 < a) {M M₀ : ℝ} (hM : ∀ y, ‖iteratedFDeriv ℝ (k + 1) φ y‖ ≤ M)
    (hM₀ : ∀ y, |φ y| ≤ M₀) :
    |taylorExt lam k a φ| ≤
      (∫ x in Metric.closedBall (0 : E) a, ‖x‖ ^ ((k + 1 : ℝ) - lam)) / (k + 1).factorial * M +
        (∫ x in tsupport φ ∩ (Metric.closedBall (0 : E) a)ᶜ, ‖x‖ ^ (-lam)) * M₀ := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hM₀0 : 0 ≤ M₀ := le_trans (abs_nonneg _) (hM₀ 0)
  -- inner term
  have hker : IntegrableOn (fun x : E => ‖x‖ ^ ((k + 1 : ℝ) - lam)) (Metric.closedBall (0 : E) a) :=
    (integrableOn_norm_rpow_ball hd (by linarith) (a + 1)).mono_set
      (Metric.closedBall_subset_ball (lt_add_one a))
  have hinner : ‖∫ x in Metric.closedBall (0 : E) a, (φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam)‖ ≤
      (∫ x in Metric.closedBall (0 : E) a, ‖x‖ ^ ((k + 1 : ℝ) - lam)) / (k + 1).factorial * M := by
    have h := norm_integral_le_of_norm_le (hker.const_mul (M / (k + 1).factorial))
      (ae_of_all _ fun x => norm_taylorSub_mul_le (by linarith) hφ hM x)
    rw [integral_const_mul] at h
    calc _ ≤ M / (k + 1).factorial *
          ∫ x in Metric.closedBall (0 : E) a, ‖x‖ ^ ((k + 1 : ℝ) - lam) := h
      _ = _ := by ring
  -- outer term: restrict to the support
  have hK : MeasurableSet (tsupport φ ∩ (Metric.closedBall (0 : E) a)ᶜ) :=
    (isClosed_tsupport φ).measurableSet.inter measurableSet_closedBall.compl
  have houter_eq : ∫ x in (Metric.closedBall (0 : E) a)ᶜ, φ x * ‖x‖ ^ (-lam) =
      ∫ x in tsupport φ ∩ (Metric.closedBall (0 : E) a)ᶜ, φ x * ‖x‖ ^ (-lam) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_closedBall.compl
      inter_subset_right fun x hx => ?_
    have hx' : x ∉ tsupport φ := fun h => hx.2 ⟨h, hx.1⟩
    rw [image_eq_zero_of_notMem_tsupport hx', zero_mul]
  have hkerK : IntegrableOn (fun x : E => ‖x‖ ^ (-lam))
      (tsupport φ ∩ (Metric.closedBall (0 : E) a)ᶜ) := by
    apply Measure.integrableOn_of_bounded (M := a ^ (-lam))
    · exact (lt_of_le_of_lt (measure_mono inter_subset_left) hsupp.isCompact.measure_lt_top).ne
    · exact (measurable_norm.pow_const _).aestronglyMeasurable
    · refine (ae_restrict_iff' hK).mpr (ae_of_all _ fun x hx => ?_)
      have hxa : a ≤ ‖x‖ := by
        have := hx.2
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at this
        exact this.le
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
      exact Real.rpow_le_rpow_of_nonpos ha hxa (by linarith)
  have houter : ‖∫ x in tsupport φ ∩ (Metric.closedBall (0 : E) a)ᶜ, φ x * ‖x‖ ^ (-lam)‖ ≤
      (∫ x in tsupport φ ∩ (Metric.closedBall (0 : E) a)ᶜ, ‖x‖ ^ (-lam)) * M₀ := by
    have hbd : ∀ x : E, ‖φ x * ‖x‖ ^ (-lam)‖ ≤ M₀ * ‖x‖ ^ (-lam) := by
      intro x
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
      exact mul_le_mul_of_nonneg_right (hM₀ x) (Real.rpow_nonneg (norm_nonneg x) _)
    have h := norm_integral_le_of_norm_le (hkerK.const_mul M₀) (ae_of_all _ hbd)
    rw [integral_const_mul] at h
    calc _ ≤ M₀ * ∫ x in tsupport φ ∩ (Metric.closedBall (0 : E) a)ᶜ, ‖x‖ ^ (-lam) := h
      _ = _ := by ring
  unfold taylorExt
  rw [houter_eq]
  calc |(∫ x in Metric.closedBall (0 : E) a, (φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam)) +
        ∫ x in tsupport φ ∩ (Metric.closedBall (0 : E) a)ᶜ, φ x * ‖x‖ ^ (-lam)|
      ≤ |∫ x in Metric.closedBall (0 : E) a, (φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam)| +
        |∫ x in tsupport φ ∩ (Metric.closedBall (0 : E) a)ᶜ, φ x * ‖x‖ ^ (-lam)| := abs_add_le _ _
    _ ≤ _ := add_le_add (by simpa [Real.norm_eq_abs] using hinner)
        (by simpa [Real.norm_eq_abs] using houter)

/-! ## Agreement with `‖x‖^{-λ}` away from the origin -/

/-- **`F_a^k` extends `‖x‖^{-λ}`**: for a test function `φ` vanishing near `0`,
`⟨F_a^k, φ⟩ = ∫ φ ‖x‖^{-λ}`. -/
theorem taylorExt_eq_of_notMem_tsupport {lam : ℝ} (k : ℕ) {φ : E → ℝ} (hφc : Continuous φ)
    (hsupp : HasCompactSupport φ) (h0 : (0 : E) ∉ tsupport φ) (a : ℝ) :
    taylorExt lam k a φ = ∫ x, φ x * ‖x‖ ^ (-lam) := by
  have hP : ∀ x, taylorPoly k φ x = 0 := by
    intro x
    unfold taylorPoly
    refine Finset.sum_eq_zero fun j _ => ?_
    have : iteratedFDeriv ℝ j φ 0 = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => h0 (tsupport_iteratedFDeriv_subset j h)
    rw [this]
    simp
  have hcont : Continuous (fun x : E => φ x * ‖x‖ ^ (-lam)) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have hev : (fun x : E => φ x * ‖x‖ ^ (-lam)) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h0] with y hy
        simp [hy]
      exact continuousAt_const.congr hev.symm
    · exact hφc.continuousAt.mul ((Real.continuousAt_rpow_const ‖x‖ (-lam)
        (Or.inl (norm_ne_zero_iff.mpr hx))).comp continuous_norm.continuousAt)
  have hint : Integrable (fun x : E => φ x * ‖x‖ ^ (-lam)) :=
    hcont.integrable_of_hasCompactSupport hsupp.mul_right
  unfold taylorExt
  simp_rw [hP, sub_zero]
  exact integral_add_compl measurableSet_closedBall hint

end PDEResLib.TaylorSubtractedExtension
