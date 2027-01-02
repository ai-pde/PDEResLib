import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Generator
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The resolvent of a `C₀`-semigroup

Let `T` be a `C₀`-semigroup with `‖T t‖ ≤ M e^{ωt}` and generator `A`. For real `λ > ω` the
Laplace transform

  `R(λ) x = ∫₀^∞ e^{−λt} T t x dt`

converges, and `R(λ)` is the inverse of `λ − A`.

## Main statements

* `integrableOn_resolvent`, `norm_resolvent_le`: convergence and `‖R(λ) x‖ ≤ M/(λ − ω) ‖x‖`;
* `resolventCLM`: `R(λ)` as a bounded operator;
* `resolvent_mem_domain`, `smul_sub_generator_resolvent`, `resolvent_smul_sub_generator`:
  `R(λ) X ⊆ D(A)`, `(λ − A) R(λ) = 1` and `R(λ) (λ − A) = 1` on `D(A)`;
* `norm_resolventCLM_pow_le`: `‖R(λ)ⁿ‖ ≤ M/(λ − ω)ⁿ`;
* `resolvent_sub_resolvent`: the resolvent identity;
* `eq_of_generator_eq`: a `C₀`-semigroup is determined by its generator.

pde_ai's `SemigroupLaplaceTransform.lean` treats the contraction case of the domain statement.
-/

open Filter Topology Set MeasureTheory

noncomputable section

namespace C0Semigroup

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]

variable (T : C0Semigroup 𝕜 X)

/-- The Laplace transform `R(λ) x = ∫₀^∞ e^{−λt} T t x dt` (meaningful for `λ` above the growth
bound; the Bochner integral is `0` otherwise). -/
def resolvent (lam : ℝ) (x : X) : X :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • T t x

variable {T} {M ω lam : ℝ}

/-! ### Auxiliary lemmas -/

omit [CompleteSpace X] in
/-- `((r : 𝕜)) • y` equals `r • y`. -/
private theorem ofReal_smul_eq (r : ℝ) (y : X) : ((r : 𝕜)) • y = r • y := by
  rw [← RCLike.algebraMap_eq_ofReal, algebraMap_smul]

omit [CompleteSpace X] in
/-- `‖∫₀^∞ g‖ ≤ C / b` when `‖g t‖ ≤ C e^{−bt}` for `t > 0`. -/
theorem _root_.norm_setIntegral_Ioi_le_of_norm_le_exp {g : ℝ → X} {C b : ℝ} (hb : 0 < b)
    (hg : ∀ t, 0 < t → ‖g t‖ ≤ C * Real.exp (-(b * t))) :
    ‖∫ t in Ioi (0 : ℝ), g t‖ ≤ C / b := by
  have hint : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(b * t))) (Ioi 0) := by
    simpa only [neg_mul, IntegrableOn] using (exp_neg_integrableOn_Ioi 0 hb).const_mul C
  refine (norm_integral_le_of_norm_le hint ?_).trans (le_of_eq ?_)
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hg t ht
  · rw [integral_const_mul]
    have h := integral_exp_mul_Ioi (a := -b) (by linarith) 0
    simp only [mul_zero, Real.exp_zero, neg_mul] at h
    rw [h]
    field_simp

omit [CompleteSpace X] in
/-- `Real.exp (-(lam * t)) * (C * Real.exp (ω * t))` equals `C * Real.exp (-((lam - ω) * t))`. -/
private theorem norm_exp_smul_le {C t : ℝ} {y : X} (h : ‖y‖ ≤ C * Real.exp (ω * t)) :
    ‖Real.exp (-(lam * t)) • y‖ ≤ C * Real.exp (-((lam - ω) * t)) := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    show -((lam - ω) * t) = -(lam * t) + ω * t by ring, Real.exp_add]
  exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (by ring)

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- If `T.IsBound M ω` and `0 ≤ t`, then the norm of `Real.exp (-(lam * t)) • T t x` is bounded
above by `M * ‖x‖ * Real.exp (-((lam - ω) * t))`. -/
private theorem norm_integrand_le (hT : T.IsBound M ω) (x : X) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖Real.exp (-(lam * t)) • T t x‖ ≤ M * ‖x‖ * Real.exp (-((lam - ω) * t)) :=
  norm_exp_smul_le ((hT.norm_apply_le ht x).trans_eq (mul_right_comm _ _ _))

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- If `T.IsBound M ω` and `ω < lam`, then `fun t ↦ Real.exp (-(lam * t)) • T t x` is integrable
on `Ioi 0`. -/
theorem integrableOn_resolvent (hT : T.IsBound M ω) (hlam : ω < lam) (x : X) :
    IntegrableOn (fun t ↦ Real.exp (-(lam * t)) • T t x) (Ioi 0) := by
  have hb : 0 < lam - ω := sub_pos.2 hlam
  have hint : IntegrableOn (fun t : ℝ ↦ M * ‖x‖ * Real.exp (-((lam - ω) * t))) (Ioi 0) := by
    simpa only [neg_mul, IntegrableOn] using (exp_neg_integrableOn_Ioi 0 hb).const_mul (M * ‖x‖)
  refine hint.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ norm_integrand_le hT x (le_of_lt ht))
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.smul
    ((T.continuousOn_apply x).mono Ioi_subset_Ici_self)

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- If `T.IsBound M ω` and `ω < lam`, then the norm of `T.resolvent lam x` is bounded above by `M
/ (lam - ω) * ‖x‖`. -/
theorem norm_resolvent_le (hT : T.IsBound M ω) (hlam : ω < lam) (x : X) :
    ‖T.resolvent lam x‖ ≤ M / (lam - ω) * ‖x‖ := by
  have h := norm_setIntegral_Ioi_le_of_norm_le_exp (g := fun t ↦ Real.exp (-(lam * t)) • T t x)
    (sub_pos.2 hlam) fun t ht ↦ norm_integrand_le hT x ht.le
  calc ‖T.resolvent lam x‖ ≤ M * ‖x‖ / (lam - ω) := h
    _ = M / (lam - ω) * ‖x‖ := by ring

/-- `R(λ)` as a bounded `𝕜`-linear operator, for `λ > ω`. -/
def resolventCLM (hT : T.IsBound M ω) (hlam : ω < lam) : X →L[𝕜] X :=
  LinearMap.mkContinuous
    { toFun := T.resolvent lam
      map_add' := fun x y ↦ by
        rw [resolvent, resolvent, resolvent, ← integral_add (integrableOn_resolvent hT hlam x)
          (integrableOn_resolvent hT hlam y)]
        simp
      map_smul' := fun c x ↦ by
        simp only [resolvent, _root_.map_smul, RingHom.id_apply]
        rw [← integral_smul]
        congr 1
        funext t
        exact smul_comm _ _ _ }
    (M / (lam - ω)) fun x ↦ norm_resolvent_le hT hlam x

omit [CompleteSpace X] in
/-- If `T.IsBound M ω` and `ω < lam`, then `T.resolventCLM hT hlam x` equals `T.resolvent lam x`.
-/
@[simp] theorem resolventCLM_apply (hT : T.IsBound M ω) (hlam : ω < lam) (x : X) :
    T.resolventCLM hT hlam x = T.resolvent lam x := rfl

omit [CompleteSpace X] in
/-- `‖R(λ)‖ ≤ M / (λ − ω)`. -/
theorem norm_resolventCLM_le (hT : T.IsBound M ω) (hlam : ω < lam) :
    ‖T.resolventCLM hT hlam‖ ≤ M / (lam - ω) :=
  ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hT.nonneg (sub_pos.2 hlam).le)
    (norm_resolvent_le hT hlam)

/-- The resolvent commutes with the semigroup: `T s (R(λ) x) = R(λ) (T s x)`. -/
theorem apply_resolvent_comm (hT : T.IsBound M ω) (hlam : ω < lam) {s : ℝ} (hs : 0 ≤ s)
    (x : X) : T s (T.resolvent lam x) = T.resolvent lam (T s x) := by
  rw [resolvent, resolvent, ← (T s).integral_comp_comm (integrableOn_resolvent hT hlam x)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [ContinuousLinearMap.map_smul_of_tower, ← T.map_add_apply hs (le_of_lt ht),
    ← T.map_add_apply (le_of_lt ht) hs, add_comm]

/-! ### Rescaling and the generator -/

omit [CompleteSpace X] in
/-- If `A x = z` for `T`, then `x` has generator value `z − μ x` for `e^{−μt} T t`. -/
theorem HasGenAt.rescale {μ : ℝ} {y z : X} (hg : T.HasGenAt y z) :
    (T.rescale μ).HasGenAt y (z - μ • y) := by
  have hd : HasDerivAt (fun h : ℝ ↦ Real.exp (-(μ * h))) (-μ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul μ).neg.exp
  have he : Tendsto (fun h : ℝ ↦ Real.exp (-(μ * h))) (𝓝[>] 0) (𝓝 1) := by
    simpa using hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun h : ℝ ↦ h⁻¹ * (Real.exp (-(μ * h)) - 1)) (𝓝[>] 0) (𝓝 (-μ)) := by
    simpa using hd.tendsto_slope_zero_right
  have hsum := (he.smul hg).add (hc.smul_const y)
  rw [one_smul, neg_smul, ← sub_eq_add_neg] at hsum
  refine hsum.congr' (Eventually.of_forall fun h ↦ ?_)
  simp only
  rw [rescale_apply, ofReal_smul_eq]
  module

omit [CompleteSpace X] in
/-- If the infinitesimal generator takes `y` to `w`, then the infinitesimal generator takes `y` to
`w + μ • y`. -/
private theorem hasGenAt_of_rescale {μ : ℝ} {y w : X} (hw : (T.rescale μ).HasGenAt y w) :
    T.HasGenAt y (w + μ • y) := by
  have h2 := HasGenAt.rescale (T := T.rescale μ) (μ := -μ) hw
  have heq : ∀ h : ℝ, (T.rescale μ).rescale (-μ) h y = T h y := by
    intro h
    rw [rescale_apply, rescale_apply, smul_smul, ← RCLike.ofReal_mul, ← Real.exp_add]
    simp
  simpa only [HasGenAt, heq, neg_smul, sub_neg_eq_add] using h2

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- `T.rescale μ t y` equals `Real.exp (-(μ * t)) • T t y`. -/
private theorem rescale_apply_real (μ t : ℝ) (y : X) :
    T.rescale μ t y = Real.exp (-(μ * t)) • T t y := by
  rw [rescale_apply, ofReal_smul_eq]

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- If `T.IsBound M ω` and `ω < lam`, then the map `fun r ↦ T.rescale lam r y` converges to `0`
at infinity. -/
private theorem tendsto_rescale_zero (hT : T.IsBound M ω) (hlam : ω < lam) (y : X) :
    Tendsto (fun r ↦ T.rescale lam r y) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-((lam - ω) * r))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (sub_pos.2 hlam)))
  refine squeeze_zero' (Eventually.of_forall fun r ↦ norm_nonneg _) ?_
    (by simpa using hexp.const_mul (M * ‖y‖))
  filter_upwards [eventually_ge_atTop 0] with r hr
  simpa [rescale_apply_real] using norm_integrand_le hT y hr

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- If `T.IsBound M ω` and `ω < lam`, then `(fun r ↦ ∫ s in (0 : ℝ)..r, T.rescale lam s y)`
converges to `T.resolvent lam y` at infinity. -/
private theorem tendsto_integral_rescale (hT : T.IsBound M ω) (hlam : ω < lam) (y : X) :
    Tendsto (fun r ↦ ∫ s in (0 : ℝ)..r, T.rescale lam s y) atTop (𝓝 (T.resolvent lam y)) := by
  simp only [rescale_apply_real]
  exact intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_resolvent hT hlam y) tendsto_id

/-- `R(λ) x ∈ D(A)` and `A R(λ) x = λ R(λ) x − x`, by passing to the limit `r → ∞` in
`A ∫₀ʳ e^{−λs} T s x ds = e^{−λr} T r x − x + λ ∫₀ʳ e^{−λs} T s x ds` (closed graph). -/
private theorem resolvent_spec (hT : T.IsBound M ω) (hlam : ω < lam) (x : X) :
    ∃ h : T.resolvent lam x ∈ T.generator.domain,
      T.generator ⟨_, h⟩ = lam • T.resolvent lam x - x := by
  have hG : ∀ r : ℝ, 0 ≤ r → T.HasGenAt (∫ s in (0 : ℝ)..r, T.rescale lam s x)
      (T.rescale lam r x - x + lam • ∫ s in (0 : ℝ)..r, T.rescale lam s x) := by
    intro r hr
    have h1 := (T.rescale lam).hasGenAt_generator ⟨_, (T.rescale lam).integral_mem_domain x hr⟩
    rw [(T.rescale lam).generator_integral x hr] at h1
    exact hasGenAt_of_rescale h1
  have hlimG := tendsto_integral_rescale hT hlam x
  have hlimA := ((tendsto_rescale_zero hT hlam x).sub_const x).add (hlimG.const_smul lam)
  have hmem : (T.resolvent lam x, 0 - x + lam • T.resolvent lam x) ∈ T.generator.graph := by
    refine T.isClosed_generator.mem_of_tendsto (hlimG.prodMk_nhds hlimA) ?_
    filter_upwards [eventually_ge_atTop 0] with r hr
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
    exact ⟨⟨_, T.mem_domain_of_hasGenAt (hG r hr)⟩, rfl,
      T.generator_eq_of_hasGenAt _ (hG r hr)⟩
  obtain ⟨⟨y, hyD⟩, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).1 hmem
  obtain rfl : y = T.resolvent lam x := hy1
  exact ⟨hyD, hy2.trans (by simp only [zero_sub]; abel)⟩

/-- If `T.IsBound M ω` and `ω < lam`, then `T.resolvent lam x` belongs to `T.generator.domain`. -/
theorem resolvent_mem_domain (hT : T.IsBound M ω) (hlam : ω < lam) (x : X) :
    T.resolvent lam x ∈ T.generator.domain :=
  (resolvent_spec hT hlam x).fst

/-- `(λ − A) R(λ) x = x`. -/
theorem smul_sub_generator_resolvent (hT : T.IsBound M ω) (hlam : ω < lam) (x : X) :
    lam • T.resolvent lam x - T.generator ⟨_, resolvent_mem_domain hT hlam x⟩ = x := by
  rw [(resolvent_spec hT hlam x).snd, sub_sub_cancel]

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- `T.resolvent` commutes with negation. -/
private theorem resolvent_neg (y : X) : T.resolvent lam (-y) = -T.resolvent lam y := by
  simp only [resolvent, _root_.map_neg, smul_neg, integral_neg]

/-- `R(λ) (λ − A) x = x` for `x ∈ D(A)`. -/
theorem resolvent_smul_sub_generator (hT : T.IsBound M ω) (hlam : ω < lam)
    (x : T.generator.domain) : T.resolvent lam (lam • (x : X) - T.generator x) = x := by
  have hS : (T.rescale lam).HasGenAt x (T.generator x - lam • (x : X)) :=
    HasGenAt.rescale (T.hasGenAt_generator x)
  have hdom := (T.rescale lam).mem_domain_of_hasGenAt hS
  have hgen := (T.rescale lam).generator_eq_of_hasGenAt hdom hS
  have hL := (tendsto_rescale_zero hT hlam (x : X)).sub_const (x : X)
  have hR := tendsto_integral_rescale hT hlam (T.generator x - lam • (x : X))
  have heq : T.resolvent lam (T.generator x - lam • (x : X)) = 0 - (x : X) := by
    refine tendsto_nhds_unique (hR.congr' ?_) hL
    filter_upwards [eventually_ge_atTop 0] with r hr
    exact (hgen ▸ (T.rescale lam).sub_eq_integral ⟨x, hdom⟩ hr).symm
  rw [show lam • (x : X) - T.generator x = -(T.generator x - lam • (x : X)) by abel,
    resolvent_neg, heq, zero_sub, neg_neg]

/-- **Identification of the generator.** Let `T` satisfy `‖T t‖ ≤ M e^{ωt}` and let the generator of
`T` extend `A`. If `λ − A` is onto for one `λ > ω`, then the generator is `A`. -/
theorem generator_eq_of_forall_hasGenAt (hT : T.IsBound M ω) (hlam : ω < lam) {A : X →ₗ.[𝕜] X}
    (hA : ∀ z : A.domain, T.HasGenAt z (A z))
    (hrange : ∀ y : X, ∃ z : A.domain, lam • (z : X) - A z = y) : T.generator = A := by
  have hmem (z : A.domain) := T.mem_domain_of_hasGenAt (hA z)
  have hgen (z : A.domain) := T.generator_eq_of_hasGenAt (hmem z) (hA z)
  refine LinearPMap.ext (le_antisymm (fun x hx ↦ ?_) fun x hx ↦ hmem ⟨x, hx⟩)
    fun x _ hx ↦ hgen ⟨x, hx⟩
  obtain ⟨z, hz⟩ := hrange (lam • x - T.generator ⟨x, hx⟩)
  have h := T.resolvent_smul_sub_generator hT hlam ⟨x, hx⟩
  rw [← hz, ← hgen, T.resolvent_smul_sub_generator hT hlam ⟨z, hmem z⟩] at h
  exact (show (z : X) = x from h) ▸ z.2


/-! ### The power bound, by iterating a bound for the orbit `t ↦ T t y` -/

/-- If `‖T t y‖ ≤ C e^{ωt}` for all `t ≥ 0`, then `‖T s R(λ) y‖ ≤ C / (λ - ω) e^{ωs}`. -/
private theorem norm_apply_resolvent_le (hT : T.IsBound M ω) (hlam : ω < lam) {y : X} {C : ℝ}
    (hC : ∀ t, 0 ≤ t → ‖T t y‖ ≤ C * Real.exp (ω * t)) {s : ℝ} (hs : 0 ≤ s) :
    ‖T s (T.resolvent lam y)‖ ≤ C / (lam - ω) * Real.exp (ω * s) := by
  rw [apply_resolvent_comm hT hlam hs, resolvent]
  refine (norm_setIntegral_Ioi_le_of_norm_le_exp (C := C * Real.exp (ω * s)) (sub_pos.2 hlam)
    fun t ht ↦ norm_exp_smul_le ?_).trans_eq (by ring)
  rw [← T.map_add_apply ht.le hs, mul_assoc, ← Real.exp_add, ← mul_add, add_comm s]
  exact hC _ (by positivity)

/-- The Hille–Yosida bound `‖R(λ)ⁿ‖ ≤ M / (λ - ω)ⁿ` for the powers of the resolvent. -/
theorem norm_resolventCLM_pow_le (hT : T.IsBound M ω) (hlam : ω < lam) (n : ℕ) :
    ‖(T.resolventCLM hT hlam) ^ n‖ ≤ M / (lam - ω) ^ n := by
  have hind (k : ℕ) (y : X) : ∀ s, 0 ≤ s →
      ‖T s ((T.resolventCLM hT hlam ^ k) y)‖ ≤ M * ‖y‖ / (lam - ω) ^ k * Real.exp (ω * s) := by
    induction k with
    | zero => simpa [mul_right_comm] using fun s hs ↦ hT.norm_apply_le hs y
    | succ k ih =>
      rw [pow_succ', pow_succ, ← div_div]
      exact fun s hs ↦ norm_apply_resolvent_le hT hlam ih hs
  refine ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg hT.nonneg (pow_nonneg (sub_pos.2 hlam).le n)) fun y ↦ ?_
  simpa [mul_div_right_comm] using hind n y 0 le_rfl

/-- The resolvent identity `R(λ) x − R(μ) x = (μ − λ) R(λ) R(μ) x`. -/
theorem resolvent_sub_resolvent (hT : T.IsBound M ω) {mu : ℝ} (hlam : ω < lam) (hmu : ω < mu)
    (x : X) :
    T.resolvent lam x - T.resolvent mu x = (mu - lam) • T.resolvent lam (T.resolvent mu x) := by
  set y := T.resolvent mu x
  have hy := resolvent_mem_domain hT hmu x
  have hx : x = (lam • y - T.generator ⟨y, hy⟩) + (mu - lam) • y := by
    linear_combination (norm := module) -smul_sub_generator_resolvent hT hmu x
  have hR := resolvent_smul_sub_generator hT hlam ⟨y, hy⟩
  have hlin : T.resolvent lam x =
      T.resolvent lam (lam • y - T.generator ⟨y, hy⟩) + (mu - lam) • T.resolvent lam y := by
    conv_lhs => rw [hx]
    rw [← resolventCLM_apply hT hlam, _root_.map_add, ContinuousLinearMap.map_smul_of_tower]
    rfl
  rw [hlin, hR]
  abel

/-- The lower bound `(λ − ω) ‖x‖ ≤ M ‖(λ − A) x‖` on `D(A)`. -/
theorem norm_le_norm_smul_sub_generator (hT : T.IsBound M ω) (hlam : ω < lam)
    (x : T.generator.domain) : (lam - ω) * ‖(x : X)‖ ≤ M * ‖lam • (x : X) - T.generator x‖ := by
  have h := norm_resolvent_le hT hlam (lam • (x : X) - T.generator x)
  rwa [resolvent_smul_sub_generator hT hlam x, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hlam),
    mul_comm] at h

/-- The range of `R(λ)` is dense: it contains `D(A)`. -/
theorem dense_range_resolvent (hT : T.IsBound M ω) (hlam : ω < lam) :
    Dense (range (T.resolvent lam)) := by
  refine T.dense_domain.mono fun x hx ↦ ⟨lam • x - T.generator ⟨x, hx⟩, ?_⟩
  exact resolvent_smul_sub_generator hT hlam ⟨x, hx⟩

/-! ### Uniqueness -/

omit [CompleteSpace X] in
/-- **Product rule for strongly differentiable operator families.** For `s ↦ B s (u s)`, it is
enough that `s ↦ B s (u s₀)` is differentiable, that `B` is locally bounded and that
`s ↦ B s u'` is continuous at `s₀`; norm differentiability of `B` (as in
`HasDerivWithinAt.clm_apply`) is not needed. This is the situation of `C₀`-semigroups. -/
theorem _root_.HasDerivWithinAt.clm_apply_of_bounded {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] {B : ℝ → X →L[𝕜] Y} {u : ℝ → X}
    {s₀ C : ℝ} {I : Set ℝ} {b : Y} {u' : X} (hB : HasDerivWithinAt (fun s ↦ B s (u s₀)) b I s₀)
    (hu : HasDerivWithinAt u u' I s₀) (hbd : ∀ᶠ s in 𝓝[I] s₀, ‖B s‖ ≤ C)
    (hc : Tendsto (fun s ↦ B s u') (𝓝[I] s₀) (𝓝 (B s₀ u'))) :
    HasDerivWithinAt (fun s ↦ B s (u s)) (b + B s₀ u') I s₀ := by
  rw [hasDerivWithinAt_iff_isLittleO] at hB hu ⊢
  have h2 : (fun s ↦ B s (u s - u s₀ - (s - s₀) • u')) =o[𝓝[I] s₀] fun s ↦ s - s₀ :=
    (Asymptotics.IsBigO.of_bound C
      (hbd.mono fun s hs ↦ (B s).le_of_opNorm_le hs _)).trans_isLittleO hu
  have hz : (fun s ↦ B s u' - B s₀ u') =o[𝓝[I] s₀] (fun _ ↦ (1 : ℝ)) := by
    simpa using hc.sub_const (B s₀ u')
  have h3 : (fun s ↦ (s - s₀) • (B s u' - B s₀ u')) =o[𝓝[I] s₀] fun s ↦ s - s₀ := by
    simpa using (Asymptotics.isBigO_refl (fun s ↦ s - s₀) _).smul_isLittleO hz
  refine ((hB.add h2).add h3).congr_left fun s ↦ ?_
  simp only [_root_.map_sub, ContinuousLinearMap.map_smul_of_tower]
  module

/-- **Derivative of `r ↦ T (t − r) (u r)`** at `s < t`: if `u` has the derivative `u'` at `s` and
`u s ∈ D(A)`, it is `T (t − s) (u' − A (u s))`. -/
theorem hasDerivWithinAt_sub_apply (T : C0Semigroup 𝕜 X) {t s : ℝ} (hs : s < t) {I : Set ℝ}
    {u : ℝ → X} {u' : X} (hu : HasDerivWithinAt u u' I s) (hus : u s ∈ T.generator.domain) :
    HasDerivWithinAt (fun r ↦ T (t - r) (u r)) (T (t - s) (u' - T.generator ⟨u s, hus⟩)) I s := by
  obtain ⟨M, ω, hM, hω, hT⟩ := T.exists_isBound
  have hB := ((T.hasDerivAt_apply ⟨u s, hus⟩ (sub_pos.2 hs)).comp_const_sub t s).hasDerivWithinAt
    (s := I)
  have hc := ((T.continuousOn_apply u').continuousAt (Ici_mem_nhds (sub_pos.2 hs))).comp
    (f := fun r ↦ t - r) (by fun_prop)
  refine (hB.clm_apply_of_bounded hu (C := M * Real.exp (ω * (t - s + 1))) ?_
    (hc.tendsto.mono_left nhdsWithin_le_nhds)).congr_deriv (by rw [_root_.map_sub]; abel)
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (sub_one_lt s) hs)] with r hr
  refine (hT _ (sub_nonneg.2 hr.2.le)).trans ?_
  gcongr
  linarith [hr.1]

/-- A bounded map intertwining the generators on the source domain also
intertwines their semigroups. -/
theorem comp_eq_of_generator_intertwines
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y] (S : C0Semigroup 𝕜 Y)
    (T : C0Semigroup 𝕜 X) (i : X →L[𝕜] Y)
    (hi : ∀ x : T.generator.domain, ∃ hx : i x ∈ S.generator.domain,
      S.generator ⟨i x, hx⟩ = i (T.generator x))
    {t : ℝ} (ht : 0 ≤ t) : (S t).comp i = i.comp (T t) := by
  have key : ∀ x ∈ T.generator.domain, S t (i x) = i (T t x) := by
    intro x hx
    let F (s : ℝ) := S (t - s) (i (T s x))
    have hc : ContinuousOn F (Icc 0 t) :=
      S.continuousOn_uncurry.comp (f := fun s ↦ (t - s, i (T s x)))
        ((continuousOn_const.sub continuousOn_id).prodMk
          (i.continuous.comp_continuousOn ((T.continuousOn_apply x).mono Icc_subset_Ici_self)))
        fun s hs ↦ ⟨sub_nonneg.mpr hs.2, mem_univ _⟩
    have hd : ∀ s ∈ Ico 0 t, HasDerivWithinAt F 0 (Ici s) s := by
      intro s hs
      obtain ⟨hz, he⟩ := hi ⟨T s x, T.apply_mem_domain hx hs.1⟩
      have hu := (T.hasDerivWithinAt_apply ⟨x, hx⟩ hs.1).mono (Ici_subset_Ici.2 hs.1)
      refine (S.hasDerivWithinAt_sub_apply (u := fun r ↦ i (T r x)) hs.2
        ((i.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s hu) hz).congr_deriv ?_
      rw [he, T.generator_apply_apply ⟨x, hx⟩ hs.1]
      simp
    simpa [F] using (constant_of_has_deriv_right_zero hc hd t ⟨ht, le_rfl⟩).symm
  have heq := Continuous.ext_on T.dense_domain ((S t).comp i).continuous
    (i.comp (T t)).continuous key
  exact ContinuousLinearMap.ext (congrFun heq)

/-- **Uniqueness.** Two `C₀`-semigroups with the same generator coincide on `[0, ∞)`. -/
theorem eq_of_generator_eq (S T : C0Semigroup 𝕜 X) (h : S.generator = T.generator) {t : ℝ}
    (ht : 0 ≤ t) : S t = T t := by
  have hi (x : T.generator.domain) : ∃ hx : (x : X) ∈ S.generator.domain,
      S.generator ⟨x, hx⟩ = T.generator x := by
    have hx : (x : X) ∈ S.generator.domain := h.symm ▸ x.property
    exact ⟨hx, (LinearPMap.ext_iff.1 h).2 (hf := hx) (hg := x.property)⟩
  simpa using comp_eq_of_generator_intertwines S T (ContinuousLinearMap.id 𝕜 X) hi ht

end C0Semigroup
