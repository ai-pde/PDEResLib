import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import PDEResLib.Toolkit.FunctionalAnalysis.Distributions.TestFunctionPairing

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

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The Taylor polynomial of degree `k` of `φ` at `0`:
`P^k_φ(x) = Σ_{j ≤ k} (1/j!) D^jφ(0)[x, …, x]`. -/
noncomputable def taylorPoly (k : ℕ) (φ : E → ℝ) (x : E) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), ((j.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ j φ 0 (fun _ ↦ x)

/-- The Taylor-subtracted extension `F_a^k` of `‖x‖^{-λ}`, as a functional on test functions. -/
noncomputable def taylorExt (lam : ℝ) (k : ℕ) (a : ℝ) (φ : E → ℝ) : ℝ :=
  (∫ x in Metric.closedBall (0 : E) a, (φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam)) +
    ∫ x in (Metric.closedBall (0 : E) a)ᶜ, φ x * ‖x‖ ^ (-lam)

/-! ## Taylor's bound along rays -/

/-- Derivatives of `φ` along the ray `t ↦ t x`: `(d/dt)^j φ(t x) = D^jφ(t x)[x, …, x]`. -/
theorem iteratedDeriv_ray {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : E) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun s : ℝ ↦ φ (s • x)) t = iteratedFDeriv ℝ j φ (t • x) (fun _ ↦ x) := by
  have hfun : (fun s : ℝ ↦ φ (s • x)) = φ ∘ ContinuousLinearMap.toSpanSingleton ℝ x := by
    ext s; simp
  rw [hfun, iteratedDeriv_eq_iteratedFDeriv, ContinuousLinearMap.iteratedFDeriv_comp_right _ hφ t
    (WithTop.coe_le_coe.mpr le_top), ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp

/-- **Taylor's bound**: `|φ(x) − P^k_φ(x)| ≤ M ‖x‖^{k+1} / (k+1)!` when `‖D^{k+1}φ‖ ≤ M`. -/
theorem norm_sub_taylorPoly_le {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (k : ℕ) {M : ℝ}
    (hM : ∀ y, ‖iteratedFDeriv ℝ (k + 1) φ y‖ ≤ M) (x : E) :
    |φ x - taylorPoly k φ x| ≤ M * ‖x‖ ^ (k + 1) / (k + 1).factorial := by
  set g : ℝ → ℝ := fun s ↦ φ (s • x) with hg_def
  have hg : ContDiff ℝ ∞ g := hφ.comp (contDiff_id.smul contDiff_const)
  have h0 : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := left_mem_uIcc
  obtain ⟨t, -, ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x₀ := 0) (x := 1)
    (n := k) zero_ne_one (hg.of_le (by exact_mod_cast le_top)).contDiffOn
  have hpoly : taylorWithinEval g k (uIcc 0 1) 0 1 = taylorPoly k φ x := by
    rw [taylor_within_apply, taylorPoly]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
      (hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt h0, hg_def, iteratedDeriv_ray hφ x j 0]
    simp
  rw [hpoly, hg_def, iteratedDeriv_ray hφ x (k + 1) t] at ht
  simp only [one_smul, sub_zero, one_pow, mul_one] at ht
  rw [ht, abs_div, Nat.abs_cast]
  gcongr
  refine ((iteratedFDeriv ℝ (k + 1) φ (t • x)).le_of_opNorm_le (hM _) _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ## Integrability -/

/-- `‖x‖^μ` is integrable on balls of `ℝᵈ` when `μ > −d`. -/
theorem integrableOn_norm_rpow_ball (hd : 1 ≤ d) {μ : ℝ} (hμ : -(d : ℝ) < μ) (a : ℝ) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ μ) (Metric.ball (0 : E) a) := by
  have : Nontrivial E := nontrivial_of_ne (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) 0 (by simp)
  rcases le_or_gt a 0 with ha | ha
  · simp [Metric.ball_eq_empty.2 ha]
  refine (integrableOn_fun_norm_addHaar (volume : Measure E) (f := fun s : ℝ ↦ s ^ μ)).mpr
    (((intervalIntegral.integrableOn_Ioo_rpow_iff ha).2
      (by linarith : -1 < (d : ℝ) - 1 + μ)).congr_fun (fun y hy ↦ ?_) measurableSet_Ioo)
  beta_reduce
  rw [finrank_euclideanSpace_fin, smul_eq_mul, Real.rpow_add hy.1, ← Real.rpow_natCast,
    Nat.cast_pred hd]

/-- `taylorPoly k φ` is continuous. -/
theorem continuous_taylorPoly (k : ℕ) (φ : E → ℝ) : Continuous (taylorPoly k φ) := by
  unfold taylorPoly
  fun_prop

/-- Pointwise bound for the inner integrand: `|φ − P^k_φ| ‖x‖^{-λ} ≤ (M/(k+1)!) ‖x‖^{k+1−λ}`. -/
theorem norm_taylorSub_mul_le {lam : ℝ} (hlam : lam ≠ 0) {k : ℕ} {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {M : ℝ} (hM : ∀ y, ‖iteratedFDeriv ℝ (k + 1) φ y‖ ≤ M) (x : E) :
    ‖(φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam)‖ ≤
      M / (k + 1).factorial * ‖x‖ ^ ((k + 1 : ℝ) - lam) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  obtain rfl | hx := eq_or_ne x 0
  · rw [norm_zero, Real.zero_rpow (neg_ne_zero.mpr hlam), mul_zero]
    positivity
  · refine (mul_le_mul_of_nonneg_right (norm_sub_taylorPoly_le hφ k hM x)
      (by positivity)).trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add (norm_pos_iff.mpr hx), ← Real.rpow_natCast]
    push_cast
    ring

/-- **Integrability of the Taylor-subtracted integrand** on `‖x‖ ≤ a`, for `k + 1 > λ − d`. -/
theorem integrableOn_taylorSub (hd : 1 ≤ d) {lam : ℝ} (hlam : (d : ℝ) < lam) {k : ℕ}
    (hk : lam - d < k + 1) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (a : ℝ) :
    IntegrableOn (fun x : E ↦ (φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam))
      (Metric.closedBall (0 : E) a) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, ‖iteratedFDeriv ℝ (k + 1) φ y‖ ≤ M :=
    (hsupp.iteratedFDeriv (k + 1)).exists_bound_of_continuous
      (hφ.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
  have hker : IntegrableOn (fun x : E ↦ M / (k + 1).factorial * ‖x‖ ^ ((k + 1 : ℝ) - lam))
      (Metric.closedBall (0 : E) a) :=
    ((integrableOn_norm_rpow_ball hd (by linarith) (a + 1)).mono_set
      (Metric.closedBall_subset_ball (lt_add_one a))).const_mul _
  refine Integrable.mono' hker ?_ (ae_of_all _ fun x ↦ norm_taylorSub_mul_le (by linarith) hφ hM x)
  exact ((hφ.continuous.sub (continuous_taylorPoly k φ)).measurable.mul
    (measurable_norm.pow_const _)).aestronglyMeasurable

/-- **Integrability of the outer integrand** `φ ‖x‖^{-λ}` on `‖x‖ > a`, `a > 0`. -/
theorem integrableOn_outer {lam : ℝ} (hlam : 0 ≤ lam) {φ : E → ℝ} (hφc : Continuous φ)
    (hsupp : HasCompactSupport φ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : E ↦ φ x * ‖x‖ ^ (-lam)) (Metric.closedBall (0 : E) a)ᶜ := by
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hφc
  have hsub : IntegrableOn (fun x : E ↦ φ x * ‖x‖ ^ (-lam))
      (tsupport φ ∩ (Metric.closedBall (0 : E) a)ᶜ) := by
    refine Measure.integrableOn_of_bounded (M := M * a ^ (-lam))
      ((measure_mono inter_subset_left).trans_lt hsupp.isCompact.measure_lt_top).ne
      (hφc.measurable.mul (measurable_norm.pow_const _)).aestronglyMeasurable
      (ae_restrict_of_forall_mem ((isClosed_tsupport φ).measurableSet.inter
        measurableSet_closedBall.compl) fun x hx ↦ ?_)
    have hxa : a < ‖x‖ := by simpa using hx.2
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    exact mul_le_mul (hM x) (Real.rpow_le_rpow_of_nonpos ha hxa.le (by linarith))
      (by positivity) ((norm_nonneg _).trans (hM 0))
  exact hsub.of_forall_sdiff_eq_zero measurableSet_closedBall.compl fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx.2 ⟨h, hx.1⟩]

/-! ## Linearity -/

/-- If `φ` is smooth and `ψ` is smooth, then `taylorPoly k (φ + ψ) x` equals `taylorPoly k φ x +
taylorPoly k ψ x`. -/
theorem taylorPoly_add {k : ℕ} {φ ψ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (x : E) : taylorPoly k (φ + ψ) x = taylorPoly k φ x + taylorPoly k ψ x := by
  unfold taylorPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedFDeriv_add_apply (hφ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    (hψ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt, add_apply]
  ring

/-- If `φ` is smooth, then `taylorPoly k (c • φ) x` equals `c * taylorPoly k φ x`. -/
theorem taylorPoly_smul {k : ℕ} {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (x : E) :
    taylorPoly k (c • φ) x = c * taylorPoly k φ x := by
  unfold taylorPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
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
  simp only [taylorExt, taylorPoly_add hφ hψ, Pi.add_apply, add_sub_add_comm, add_mul]
  rw [integral_add h1 h2, integral_add h3 h4, add_add_add_comm]

/-- **`F_a^k` is homogeneous** on `C_c^∞(ℝᵈ)`. -/
theorem taylorExt_smul {lam : ℝ} {k : ℕ} {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (a : ℝ) :
    taylorExt lam k a (c • φ) = c * taylorExt lam k a φ := by
  simp only [taylorExt, taylorPoly_smul hφ, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_assoc,
    integral_const_mul, ← mul_add]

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
  have hker : IntegrableOn (fun x : E ↦ ‖x‖ ^ ((k + 1 : ℝ) - lam)) (Metric.closedBall (0 : E) a) :=
    (integrableOn_norm_rpow_ball hd (by linarith) (a + 1)).mono_set
      (Metric.closedBall_subset_ball (lt_add_one a))
  have hK : MeasurableSet (tsupport φ ∩ (Metric.closedBall (0 : E) a)ᶜ) :=
    (isClosed_tsupport φ).measurableSet.inter measurableSet_closedBall.compl
  have hkerK : IntegrableOn (fun x : E ↦ ‖x‖ ^ (-lam))
      (tsupport φ ∩ (Metric.closedBall (0 : E) a)ᶜ) := by
    refine Measure.integrableOn_of_bounded (M := a ^ (-lam))
      ((measure_mono inter_subset_left).trans_lt hsupp.isCompact.measure_lt_top).ne
      (measurable_norm.pow_const _).aestronglyMeasurable
      ((ae_restrict_iff' hK).2 (ae_of_all _ fun x hx ↦ ?_))
    have hxa : a < ‖x‖ := by simpa using hx.2
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos ha hxa.le (by linarith)
  -- the outer integrand vanishes off the support
  have houter : ∫ x in (Metric.closedBall (0 : E) a)ᶜ, φ x * ‖x‖ ^ (-lam) =
      ∫ x in tsupport φ ∩ (Metric.closedBall (0 : E) a)ᶜ, φ x * ‖x‖ ^ (-lam) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_closedBall.compl
      inter_subset_right fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx.2 ⟨h, hx.1⟩, zero_mul]
  rw [taylorExt, houter]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have h := norm_integral_le_of_norm_le (hker.const_mul (M / (k + 1).factorial))
      (ae_of_all _ fun x ↦ norm_taylorSub_mul_le (by linarith) hφ hM x)
    rw [integral_const_mul] at h
    exact h.trans_eq (by ring)
  · have h := norm_integral_le_of_norm_le (f := fun x : E ↦ φ x * ‖x‖ ^ (-lam))
      (hkerK.const_mul M₀) (ae_of_all _ fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
        exact mul_le_mul_of_nonneg_right (hM₀ x) (by positivity))
    rw [integral_const_mul] at h
    exact h.trans_eq (mul_comm _ _)

/-! ## Agreement with `‖x‖^{-λ}` away from the origin -/

/-- For a test function vanishing near `0`, all derivatives at `0` vanish and `P^k_φ = 0`. -/
theorem taylorPoly_eq_zero_of_notMem_tsupport (k : ℕ) {φ : E → ℝ} (h0 : (0 : E) ∉ tsupport φ)
    (x : E) : taylorPoly k φ x = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ h0 (tsupport_iteratedFDeriv_subset j h)]
    simp

/-- **`F_a^k` extends `‖x‖^{-λ}`**: for a test function `φ` vanishing near `0`,
`⟨F_a^k, φ⟩ = ∫ φ ‖x‖^{-λ}`. -/
theorem taylorExt_eq_of_notMem_tsupport {lam : ℝ} (k : ℕ) {φ : E → ℝ} (hφc : Continuous φ)
    (hsupp : HasCompactSupport φ) (h0 : (0 : E) ∉ tsupport φ) (a : ℝ) :
    taylorExt lam k a φ = ∫ x, φ x * ‖x‖ ^ (-lam) := by
  have hcont : Continuous (fun x : E ↦ φ x * ‖x‖ ^ (-lam)) := by
    refine continuous_of_tsupport fun x hx ↦ hφc.continuousAt.mul ((Real.continuousAt_rpow_const
      ‖x‖ (-lam) (Or.inl (norm_ne_zero_iff.mpr ?_))).comp continuous_norm.continuousAt)
    rintro rfl
    exact h0 (tsupport_mul_subset_left hx)
  simp_rw [taylorExt, taylorPoly_eq_zero_of_notMem_tsupport k h0, sub_zero]
  exact integral_add_compl measurableSet_closedBall
    (hcont.integrable_of_hasCompactSupport hsupp.mul_right)

end PDEResLib.TaylorSubtractedExtension
