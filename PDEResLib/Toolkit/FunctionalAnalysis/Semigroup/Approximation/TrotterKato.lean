import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Resolvent
import PDEResLib.Toolkit.FunctionalAnalysis.Operators.StrongConvergence

/-!
# The Trotter–Kato approximation theorem

Let `S i` and `T` be `C₀`-semigroups on a Banach space with a common bound `‖·‖ ≤ M e^{ωt}`.
Strong convergence of the resolvents `R(λ, A i) → R(λ, A)` at one `λ > ω` is equivalent to strong
convergence `S i t → T t`, uniformly for `t` in compact intervals.

## Main results

* `C0Semigroup.tendsto_resolvent_iff_tendstoUniformlyOn`: **the Trotter–Kato approximation
  theorem**, with the two directions `C0Semigroup.tendstoUniformlyOn_of_tendsto_resolvent` and
  `C0Semigroup.tendsto_resolvent_of_tendstoUniformlyOn` (the latter at every `λ > ω`);
* `C0Semigroup.tendsto_resolvent_of_hasCore`, `C0Semigroup.tendstoUniformlyOn_of_hasCore`:
  convergence of the generators on a core of `A` implies both;
* `C0Semigroup.tendsto_resolvent_of_hasGenAt`, `C0Semigroup.tendstoUniformlyOn_of_hasGenAt`: the
  same with the core replaced by a set `D` for which `{λ x − A x : x ∈ D}` is dense, stated with
  `HasGenAt` (used for rescaled semigroups in the product formulas);
* `C0Semigroup.dense_of_hasCore`, `C0Semigroup.dense_smul_sub_generator_of_hasCore`: a core `D` and
  `(λ − A) D` are dense;
* `C0Semigroup.resolvent_apply_sub_eq_integral`: the variation identity
  `R_S (S t − T t) R_T x = ∫₀ᵗ S (t − s) (R_S − R_T) T s x ds` for two semigroups.

## Implementation notes

All results hold along an arbitrary filter. A uniform operator bound makes the families
equicontinuous, so strong convergence extends from dense sets and is uniform on compact sets
(`Toolkit/FunctionalAnalysis/Operators/StrongConvergence.lean`); no dominated convergence is used.

## References

* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer 1983, §3.4.
* K.-J. Engel, R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Springer 2000,
  §III.4.
* H. F. Trotter, *Approximation of semi-groups of operators*, Pacific J. Math. 8 (1958).
* T. Kato, *Remarks on pseudo-resolvents and infinitesimal generators of semi-groups*, Proc. Japan
  Acad. 35 (1959).
-/

open Filter Topology Set MeasureTheory

noncomputable section

namespace C0Semigroup

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]

/-! ### The variation identity -/

section Variation

variable {S T : C0Semigroup 𝕜 X} {M ω M' ω' lam : ℝ}

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- `‖S t‖ ≤ M e^{|ω| τ}` for `t ∈ [0, τ]`. -/
theorem IsBound.norm_le_of_mem_Icc (hS : S.IsBound M ω) {τ t : ℝ} (ht : t ∈ Icc 0 τ) :
    ‖S t‖ ≤ M * Real.exp (|ω| * τ) := by
  refine (hS t ht.1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hS.nonneg)
  exact (mul_le_mul_of_nonneg_right (le_abs_self ω) ht.1).trans
    (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg ω))

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- `‖S (t − r)‖ ≤ M e^{|ω| t}` for `r ∈ [0, t]`. -/
theorem IsBound.norm_apply_sub_le (hS : S.IsBound M ω) {t r : ℝ} (hr : r ∈ Icc 0 t) :
    ‖S (t - r)‖ ≤ M * Real.exp (|ω| * t) :=
  hS.norm_le_of_mem_Icc ⟨sub_nonneg.2 hr.2, by linarith [hr.1]⟩

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- `s ↦ S (t − s) (u s)` is continuous on `[0, t]` for `u` continuous on `[0, t]`. -/
theorem continuousOn_apply_sub_apply {u : ℝ → X} {t : ℝ} (hu : ContinuousOn u (Icc 0 t)) :
    ContinuousOn (fun s ↦ S (t - s) (u s)) (Icc 0 t) :=
  S.continuousOn_uncurry.comp (f := fun s ↦ (t - s, u s))
    ((continuousOn_const.sub continuousOn_id).prodMk hu)
    fun _ hs ↦ ⟨sub_nonneg.2 hs.2, mem_univ _⟩

/-- The derivative of `s ↦ S (t − s) R_S T s R_T x` on `(0, t)`. -/
private theorem hasDerivAt_variation (hS : S.IsBound M ω) (hT : T.IsBound M' ω')
    (hlamS : ω < lam) (hlamT : ω' < lam) (x : X) {t s : ℝ} (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun r ↦ S (t - r) (S.resolvent lam (T r (T.resolvent lam x))))
      (S (t - s) (T.resolvent lam (T s x) - S.resolvent lam (T s x))) s := by
  have hts : 0 < t - s := sub_pos.2 hs.2
  set y := T.resolvent lam x
  have hy : y ∈ T.generator.domain := resolvent_mem_domain hT hlamT x
  set RS := S.resolventCLM hS hlamS
  have hz : RS (T s y) ∈ S.generator.domain := resolvent_mem_domain hS hlamS _
  have hB := ((S.hasDerivAt_apply ⟨_, hz⟩ hts).comp_const_sub t s).hasDerivWithinAt
    (s := univ)
  have hu := (RS.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (T.hasDerivAt_apply ⟨y, hy⟩ hs.1)
  have hbd : ∀ᶠ r in 𝓝[univ] s, ‖S (t - r)‖ ≤ M * Real.exp (|ω| * t) := by
    rw [nhdsWithin_univ]
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact hS.norm_apply_sub_le (Ioo_subset_Icc_self hr)
  have hc : Tendsto (fun r ↦ S (t - r) (RS (T s (T.generator ⟨y, hy⟩)))) (𝓝[univ] s)
      (𝓝 (S (t - s) (RS (T s (T.generator ⟨y, hy⟩))))) := by
    rw [nhdsWithin_univ]
    exact ((S.continuousOn_apply _).continuousAt (Ici_mem_nhds hts)).tendsto.comp
      ((continuous_const.sub continuous_id).tendsto s)
  have hprod := (hB.clm_apply_of_bounded hu.hasDerivWithinAt hbd hc).hasDerivAt univ_mem
  convert hprod using 1
  · rfl
  have hAS : S.generator ⟨_, hz⟩ = lam • RS (T s y) - T s y :=
    (sub_sub_cancel _ _).symm.trans
      (congrArg (lam • RS (T s y) - ·) (smul_sub_generator_resolvent hS hlamS (T s y)))
  have hAT : T.generator ⟨y, hy⟩ = lam • y - x :=
    (sub_sub_cancel _ _).symm.trans
      (congrArg (lam • y - ·) (smul_sub_generator_resolvent hT hlamT x))
  rw [hAS, hAT, ← apply_resolvent_comm hT hlamT hs.1.le x]
  simp only [ContinuousLinearMap.coe_restrictScalars', map_sub,
    ContinuousLinearMap.map_smul_of_tower, RS, resolventCLM_apply]
  module

/-- **Variation identity** for two `C₀`-semigroups `S`, `T` with resolvents `R_S`, `R_T`:
`R_S (S t − T t) R_T x = ∫₀ᵗ S (t − s) (R_S − R_T) T s x ds`. -/
theorem resolvent_apply_sub_eq_integral (hS : S.IsBound M ω) (hT : T.IsBound M' ω')
    (hlamS : ω < lam) (hlamT : ω' < lam) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    S.resolvent lam (S t (T.resolvent lam x) - T t (T.resolvent lam x)) =
      ∫ s in (0 : ℝ)..t, S (t - s) (S.resolvent lam (T s x) - T.resolvent lam (T s x)) := by
  set RS := S.resolventCLM hS hlamS
  set RT := T.resolventCLM hT hlamT
  have hTx : ContinuousOn (fun s ↦ T s x) (Icc 0 t) :=
    (T.continuousOn_apply x).mono Icc_subset_Ici_self
  have hF : ContinuousOn (fun r ↦ S (t - r) (RS (T r (RT x)))) (Icc 0 t) :=
    continuousOn_apply_sub_apply (RS.continuous.comp_continuousOn
      ((T.continuousOn_apply _).mono Icc_subset_Ici_self))
  have hf' : ContinuousOn (fun s ↦ S (t - s) (RT (T s x) - RS (T s x))) (Icc 0 t) :=
    continuousOn_apply_sub_apply ((RT.continuous.comp_continuousOn hTx).sub
      (RS.continuous.comp_continuousOn hTx))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF
    (fun s hs ↦ hasDerivAt_variation hS hT hlamS hlamT x hs)
    (hf'.intervalIntegrable_of_Icc ht)
  simp only [RS, RT, resolventCLM_apply, sub_self, map_zero_apply] at hint
  have hneg : ∀ s, S (t - s) (S.resolvent lam (T s x) - T.resolvent lam (T s x)) =
      -S (t - s) (T.resolvent lam (T s x) - S.resolvent lam (T s x)) := fun s ↦ by
    rw [← map_neg, neg_sub]
  simp_rw [hneg]
  rw [intervalIntegral.integral_neg, hint, sub_zero, apply_resolvent_comm hS hlamS ht, neg_sub]
  exact map_sub RS _ _

end Variation

/-! ### The approximation theorem -/

section Approximation

variable {ι : Type*} {l : Filter ι} {S : ι → C0Semigroup 𝕜 X} {T : C0Semigroup 𝕜 X}
  {M ω lam : ℝ}

/-- Step 1: `R_i (S i t − T t) R x → 0` uniformly for `t ∈ [0, τ]` (variation identity and
uniform convergence of `R_i → R` on the compact orbit `{T s x : s ∈ [0, τ]}`). -/
private theorem tendstoUniformlyOn_resolvent_sub_resolvent (hS : ∀ i, (S i).IsBound M ω)
    (hT : T.IsBound M ω) (hlam : ω < lam)
    (h : ∀ x, Tendsto (fun i ↦ (S i).resolvent lam x) l (𝓝 (T.resolvent lam x))) (x : X)
    (τ : ℝ) :
    TendstoUniformlyOn (fun i t ↦ (S i).resolvent lam (S i t (T.resolvent lam x) -
      T t (T.resolvent lam x))) 0 l (Icc 0 τ) := by
  set C := M * Real.exp (|ω| * τ)
  have hC : 0 ≤ C := mul_nonneg hT.nonneg (Real.exp_pos _).le
  have hK : IsCompact ((fun s ↦ T s x) '' Icc 0 τ) :=
    isCompact_Icc.image_of_continuousOn ((T.continuousOn_apply x).mono Icc_subset_Ici_self)
  have hR := ContinuousLinearMap.tendstoUniformlyOn_apply_of_isCompact
    (fun i ↦ norm_resolventCLM_le (hS i) hlam) h hK
  rw [Metric.tendstoUniformlyOn_iff] at hR ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (C * |τ|)
  filter_upwards [hR δ hδ] with i hi t ht
  rw [Pi.zero_apply, dist_zero_left, resolvent_apply_sub_eq_integral (hS i) hT hlam hlam x ht.1]
  refine ((intervalIntegral.norm_integral_le_of_norm_le_const (C := C * δ) fun s hs ↦ ?_).trans
    ?_).trans_lt hδε
  · rw [uIoc_of_le ht.1] at hs
    have hd := hi _ (mem_image_of_mem _ ⟨hs.1.le, hs.2.trans ht.2⟩)
    rw [dist_comm, dist_eq_norm] at hd
    exact ((S i (t - s)).le_of_opNorm_le ((hS i).norm_le_of_mem_Icc
      ⟨sub_nonneg.2 hs.2, by linarith [hs.1, ht.2]⟩) _).trans (mul_le_mul_of_nonneg_left hd.le hC)
  · rw [sub_zero, mul_right_comm]
    gcongr
    exacts [ht.1, ht.2]

/-- Step 2: `R_i (S i t − T t) y → 0` uniformly for `t ∈ [0, τ]`, for every `y`. -/
private theorem tendstoUniformlyOn_resolvent_sub (hS : ∀ i, (S i).IsBound M ω)
    (hT : T.IsBound M ω) (hlam : ω < lam)
    (h : ∀ x, Tendsto (fun i ↦ (S i).resolvent lam x) l (𝓝 (T.resolvent lam x))) (y : X)
    (τ : ℝ) :
    TendstoUniformlyOn (fun i t ↦ (S i).resolvent lam (S i t y - T t y)) 0 l (Icc 0 τ) := by
  set C := M * Real.exp (|ω| * τ)
  have hC : 0 ≤ C := mul_nonneg hT.nonneg (Real.exp_pos _).le
  have hK : 0 ≤ M / (lam - ω) := div_nonneg hT.nonneg (sub_pos.2 hlam).le
  have := ContinuousLinearMap.tendstoUniformlyOn_apply_of_dense
    (G := fun i t ↦ (S i).resolventCLM (hS i) hlam ∘L (S i t - T t)) (G' := fun _ ↦ 0)
    (C := M / (lam - ω) * (C + C)) (fun i t ht ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (norm_resolventCLM_le (hS i) hlam) ((norm_sub_le _ _).trans
        (add_le_add ((hS i).norm_le_of_mem_Icc ht) (hT.norm_le_of_mem_Icc ht)))
        (norm_nonneg _) hK))
    (fun _ _ ↦ by simpa using mul_nonneg hK (add_nonneg hC hC))
    (dense_range_resolvent hT hlam) (by
      rintro _ ⟨x, rfl⟩
      exact tendstoUniformlyOn_resolvent_sub_resolvent hS hT hlam h x τ) y
  exact this

/-- Step 3: `S i t → T t` uniformly on `[0, τ]` at points of the range of `R(λ)`. -/
private theorem tendstoUniformlyOn_apply_resolvent (hS : ∀ i, (S i).IsBound M ω)
    (hT : T.IsBound M ω) (hlam : ω < lam)
    (h : ∀ x, Tendsto (fun i ↦ (S i).resolvent lam x) l (𝓝 (T.resolvent lam x))) (z : X)
    (τ : ℝ) :
    TendstoUniformlyOn (fun i t ↦ S i t (T.resolvent lam z)) (fun t ↦ T t (T.resolvent lam z))
      l (Icc 0 τ) := by
  set R := T.resolventCLM hT hlam
  have hK : IsCompact ((fun s ↦ T s z) '' Icc 0 τ) :=
    isCompact_Icc.image_of_continuousOn ((T.continuousOn_apply z).mono Icc_subset_Ici_self)
  have h1 : Tendsto (fun i ↦ M * Real.exp (|ω| * τ) * ‖R z - (S i).resolvent lam z‖) l (𝓝 0) := by
    simpa [R] using ((h z).const_sub (R z)).norm.const_mul (M * Real.exp (|ω| * τ))
  have h2 : TendstoUniformlyOn (fun i t ↦ S i t (R z - (S i).resolvent lam z)) 0 l (Icc 0 τ) :=
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ (h1.eventually_lt_const hε).mono fun i hi t ht ↦ by
      simpa [-map_sub] using ((S i t).le_of_opNorm_le ((hS i).norm_le_of_mem_Icc ht) _).trans_lt hi
  have h3 := ((ContinuousLinearMap.tendstoUniformlyOn_apply_of_isCompact
    (fun i ↦ norm_resolventCLM_le (hS i) hlam) h hK).comp fun t ↦ T t z).mono
      (subset_preimage_image _ _)
  refine ((h2.add (tendstoUniformlyOn_resolvent_sub hS hT hlam h z τ)).add h3).congr
    (.of_forall fun i t ht ↦ ?_) |>.congr_right fun t ht ↦ ?_
  · have hc := apply_resolvent_comm (hS i) hlam ht.1 z
    simp only [Pi.add_apply, Function.comp_apply, ← resolventCLM_apply (hS i) hlam, map_sub] at hc ⊢
    rw [hc]
    simp [R]
  · simpa using (apply_resolvent_comm hT hlam ht.1 z).symm

/-- **Trotter–Kato approximation theorem**, resolvent to semigroup. Let `S i`, `T` be
`C₀`-semigroups with `‖S i t‖, ‖T t‖ ≤ M e^{ωt}`. If `R(λ, A i) x → R(λ, A) x` for every `x`
at one `λ > ω`, then `S i t x → T t x` uniformly for `t` in compact intervals. -/
theorem tendstoUniformlyOn_of_tendsto_resolvent (hS : ∀ i, (S i).IsBound M ω)
    (hT : T.IsBound M ω) (hlam : ω < lam)
    (h : ∀ x, Tendsto (fun i ↦ (S i).resolvent lam x) l (𝓝 (T.resolvent lam x))) (x : X)
    (τ : ℝ) : TendstoUniformlyOn (fun i t ↦ S i t x) (fun t ↦ T t x) l (Icc 0 τ) := by
  refine ContinuousLinearMap.tendstoUniformlyOn_apply_of_dense (G := fun i t ↦ S i t)
    (G' := fun t ↦ T t) (C := M * Real.exp (|ω| * τ))
    (fun i _ ht ↦ (hS i).norm_le_of_mem_Icc ht) (fun _ ht ↦ hT.norm_le_of_mem_Icc ht)
    (dense_range_resolvent hT hlam) ?_ x
  rintro _ ⟨z, rfl⟩
  exact tendstoUniformlyOn_apply_resolvent hS hT hlam h z τ

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- Semigroup to resolvent: if `S i t x → T t x` uniformly for `t` in compact intervals, then
`R(λ, A i) x → R(λ, A) x` for every `λ > ω` (split the Laplace integral at a large time). -/
theorem tendsto_resolvent_of_tendstoUniformlyOn (hS : ∀ i, (S i).IsBound M ω)
    (hT : T.IsBound M ω)
    (h : ∀ x τ, TendstoUniformlyOn (fun i t ↦ S i t x) (fun t ↦ T t x) l (Icc 0 τ))
    (hlam : ω < lam) (x : X) :
    Tendsto (fun i ↦ (S i).resolvent lam x) l (𝓝 (T.resolvent lam x)) := by
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ lam = ω + 2 * b := ⟨(lam - ω) / 2, by linarith, by ring⟩
  have hM := hT.nonneg
  have htail : Tendsto (fun τ ↦ 2 * M * ‖x‖ * Real.exp (-(b * τ))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop hb))).const_mul (2 * M * ‖x‖)
    simpa [Function.comp_def] using this
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨τ, hτ, -⟩ := ((htail.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε * b / 2))).and
    (eventually_ge_atTop 0)).exists
  set η := ε * b / 2 / Real.exp (|ω| * τ) with hη
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h x τ) η (by positivity)] with i hi
  rw [dist_eq_norm, resolvent, resolvent, ← integral_sub (integrableOn_resolvent (hS i) hlam x)
    (integrableOn_resolvent hT hlam x)]
  refine (norm_setIntegral_Ioi_le_of_norm_le_exp (C := ε * b / 2) hb fun t ht ↦ ?_).trans_lt ?_
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases le_or_gt t τ with htτ | htτ
    · have hd := hi t ⟨ht.le, htτ⟩
      rw [dist_comm, dist_eq_norm] at hd
      have he : Real.exp (-((ω + 2 * b) * t)) ≤ Real.exp (-(b * t)) * Real.exp (|ω| * τ) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 : -ω * t ≤ |ω| * t := mul_le_mul_of_nonneg_right (neg_le_abs ω) ht.le
        nlinarith [mul_le_mul_of_nonneg_left htτ (abs_nonneg ω)]
      calc Real.exp (-((ω + 2 * b) * t)) * ‖S i t x - T t x‖
          ≤ Real.exp (-(b * t)) * Real.exp (|ω| * τ) * η :=
            mul_le_mul he hd.le (norm_nonneg _) (by positivity)
        _ = ε * b / 2 * Real.exp (-(b * t)) := by rw [hη]; field_simp
    · have hexp : Real.exp (-((ω + 2 * b) * t)) * Real.exp (ω * t) =
          Real.exp (-(b * t)) * Real.exp (-(b * t)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (-((ω + 2 * b) * t)) * ‖S i t x - T t x‖
          ≤ Real.exp (-((ω + 2 * b) * t)) * (2 * M * Real.exp (ω * t) * ‖x‖) := by
            gcongr
            linarith [norm_sub_le (S i t x) (T t x), (hS i).norm_apply_le ht.le x,
              hT.norm_apply_le ht.le x]
        _ = 2 * M * ‖x‖ * Real.exp (-(b * t)) * Real.exp (-(b * t)) := by
            rw [show ∀ a c : ℝ, a * (2 * M * c * ‖x‖) = 2 * M * ‖x‖ * (a * c) from
              fun a c ↦ by ring, hexp]
            ring
        _ ≤ 2 * M * ‖x‖ * Real.exp (-(b * τ)) * Real.exp (-(b * t)) := by gcongr
        _ ≤ ε * b / 2 * Real.exp (-(b * t)) := by gcongr
  · simpa [show ε * b / 2 / b = ε / 2 by field_simp] using half_lt_self hε

/-- **Trotter–Kato approximation theorem.** For `C₀`-semigroups with a common bound
`‖S i t‖, ‖T t‖ ≤ M e^{ωt}` and `λ > ω`, strong convergence of the resolvents at `λ` is equivalent
to strong convergence of the semigroups, uniformly for `t` in compact intervals. -/
theorem tendsto_resolvent_iff_tendstoUniformlyOn (hS : ∀ i, (S i).IsBound M ω)
    (hT : T.IsBound M ω) (hlam : ω < lam) :
    (∀ x, Tendsto (fun i ↦ (S i).resolvent lam x) l (𝓝 (T.resolvent lam x))) ↔
      ∀ x τ, TendstoUniformlyOn (fun i t ↦ S i t x) (fun t ↦ T t x) l (Icc 0 τ) :=
  ⟨fun h ↦ tendstoUniformlyOn_of_tendsto_resolvent hS hT hlam h,
    fun h ↦ tendsto_resolvent_of_tendstoUniformlyOn hS hT h hlam⟩

/-! ### Convergence of the generators on a core -/

/-- The graph of the generator lies in the closure of the graph of its restriction to a core. -/
theorem mem_closure_graph_domRestrict_of_hasCore {D : Submodule 𝕜 X}
    (hD : T.generator.HasCore D) (x : T.generator.domain) :
    ((x : X), T.generator x) ∈ closure ((T.generator.domRestrict D).graph : Set (X × X)) := by
  have hcl := (T.isClosed_generator.isClosable.leIsClosable
    (LinearPMap.domRestrict_le : T.generator.domRestrict D ≤ _)).graph_closure_eq_closure_graph
  rw [hD.closure_eq] at hcl
  rw [← Submodule.topologicalClosure_coe, hcl]
  exact T.generator.mem_graph x

/-- A core of the generator is dense. -/
theorem dense_of_hasCore {D : Submodule 𝕜 X} (hD : T.generator.HasCore D) :
    Dense (D : Set X) := by
  refine dense_closure.1 (T.dense_domain.mono fun x hx ↦ ?_)
  refine map_mem_closure (f := Prod.fst) continuous_fst
    (mem_closure_graph_domRestrict_of_hasCore hD ⟨x, hx⟩) ?_
  rintro ⟨u, v⟩ huv
  obtain ⟨w, hwu, -⟩ := (LinearPMap.mem_graph_iff _).1 huv
  exact hwu ▸ (Submodule.mem_inf.1 w.property).1

/-- If `D` is a core of the generator `A` and `λ > ω`, then `(λ − A) D` is dense. -/
theorem dense_smul_sub_generator_of_hasCore (hT : T.IsBound M ω) (hlam : ω < lam)
    {D : Submodule 𝕜 X} (hD : T.generator.HasCore D) :
    Dense {y | ∃ (x : X) (hx : x ∈ D), lam • x - T.generator ⟨x, hD.le_domain hx⟩ = y} := by
  intro y
  rw [← smul_sub_generator_resolvent hT hlam y]
  refine map_mem_closure (f := fun p : X × X ↦ lam • p.1 - p.2) (by fun_prop)
    (mem_closure_graph_domRestrict_of_hasCore hD ⟨_, resolvent_mem_domain hT hlam y⟩) ?_
  rintro ⟨u, v⟩ huv
  obtain ⟨w, hwu, hwv⟩ := (LinearPMap.mem_graph_iff _).1 huv
  refine ⟨w, (Submodule.mem_inf.1 w.property).1, ?_⟩
  simp only at hwu hwv ⊢
  rw [← hwu, ← hwv]
  rfl

/-- If `z` is the value of the generator of `T` at `x`, then `R(lam) (lam x - z) = x`. -/
theorem HasGenAt.resolvent_smul_sub (hT : T.IsBound M ω) (hlam : ω < lam) {x z : X}
    (h : T.HasGenAt x z) : T.resolvent lam (lam • x - z) = x := by
  have hx := T.mem_domain_of_hasGenAt h
  rw [← T.generator_eq_of_hasGenAt hx h]
  exact resolvent_smul_sub_generator hT hlam ⟨x, hx⟩

/-- **Trotter–Kato, generator form.** Let `D` be a set such that `{λ x − A x : x ∈ D}` is dense,
and for `x ∈ D` let `A x = z` with eventually `x ∈ D(A i)` and `A i x → z`. Then
`R(λ, A i) x → R(λ, A) x` for every `x`. -/
theorem tendsto_resolvent_of_hasGenAt (hS : ∀ i, (S i).IsBound M ω) (hT : T.IsBound M ω)
    {D : Set X} (hdense : Dense {y | ∃ x ∈ D, ∃ z, T.HasGenAt x z ∧ lam • x - z = y})
    (hA : ∀ x ∈ D, ∃ z, T.HasGenAt x z ∧ ∃ y : ι → X, (∀ᶠ i in l, (S i).HasGenAt x (y i)) ∧
      Tendsto y l (𝓝 z))
    (hlam : ω < lam) (x : X) :
    Tendsto (fun i ↦ (S i).resolvent lam x) l (𝓝 (T.resolvent lam x)) := by
  refine ContinuousLinearMap.tendsto_apply_of_dense
    (T := fun i ↦ (S i).resolventCLM (hS i) hlam) (T' := T.resolventCLM hT hlam)
    (fun i ↦ norm_resolventCLM_le (hS i) hlam) hdense ?_ x
  rintro _ ⟨w, hw, Az, hTz, rfl⟩
  obtain ⟨z', hz', y, hy, hlim⟩ := hA w hw
  rw [hz'.unique hTz] at hlim
  have hR0 : Tendsto (fun i ↦ (S i).resolventCLM (hS i) hlam (y i - Az)) l (𝓝 0) :=
    squeeze_zero_norm (fun i ↦ ((S i).resolventCLM (hS i) hlam).le_of_opNorm_le
      (norm_resolventCLM_le (hS i) hlam) _)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hlim).const_mul (M / (lam - ω)))
  rw [resolventCLM_apply, hTz.resolvent_smul_sub hT hlam, ← add_zero w]
  refine (hR0.const_add w).congr' (hy.mono fun i hi ↦ ?_)
  nth_rw 1 [← hi.resolvent_smul_sub (hS i) hlam]
  rw [← resolventCLM_apply (hS i) hlam, ← _root_.map_add]
  simp

/-- Trotter–Kato, generator form, for the semigroups: under the hypotheses of
`tendsto_resolvent_of_hasGenAt`, `S i t x → T t x` uniformly for `t` in compact intervals. -/
theorem tendstoUniformlyOn_of_hasGenAt (hS : ∀ i, (S i).IsBound M ω) (hT : T.IsBound M ω)
    (hlam : ω < lam) {D : Set X}
    (hdense : Dense {y | ∃ x ∈ D, ∃ z, T.HasGenAt x z ∧ lam • x - z = y})
    (hA : ∀ x ∈ D, ∃ z, T.HasGenAt x z ∧ ∃ y : ι → X, (∀ᶠ i in l, (S i).HasGenAt x (y i)) ∧
      Tendsto y l (𝓝 z))
    (x : X) (τ : ℝ) : TendstoUniformlyOn (fun i t ↦ S i t x) (fun t ↦ T t x) l (Icc 0 τ) :=
  tendstoUniformlyOn_of_tendsto_resolvent hS hT hlam
    (tendsto_resolvent_of_hasGenAt hS hT hdense hA hlam) x τ

/-- Convergence of the generators on a core gives convergence of the resolvents: if `D` is a
core of `A`, and for `x ∈ D` eventually `x ∈ D(A i)` with `A i x → A x`, then
`R(λ, A i) x → R(λ, A) x` for every `x` and every `λ > ω`. -/
theorem tendsto_resolvent_of_hasCore (hS : ∀ i, (S i).IsBound M ω) (hT : T.IsBound M ω)
    {D : Submodule 𝕜 X} (hD : T.generator.HasCore D)
    (hA : ∀ x (hx : x ∈ D), ∃ y : ι → X, (∀ᶠ i in l, (S i).HasGenAt x (y i)) ∧
      Tendsto y l (𝓝 (T.generator ⟨x, hD.le_domain hx⟩)))
    (hlam : ω < lam) (x : X) :
    Tendsto (fun i ↦ (S i).resolvent lam x) l (𝓝 (T.resolvent lam x)) := by
  refine tendsto_resolvent_of_hasGenAt hS hT (D := D)
    ((dense_smul_sub_generator_of_hasCore hT hlam hD).mono ?_)
    (fun x hx ↦ ⟨_, T.hasGenAt_generator ⟨x, hD.le_domain hx⟩, hA x hx⟩) hlam x
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx, _, T.hasGenAt_generator ⟨x, hD.le_domain hx⟩, rfl⟩

/-- Convergence of the generators on a core gives strong convergence of the semigroups, uniformly
for `t` in compact intervals. -/
theorem tendstoUniformlyOn_of_hasCore (hS : ∀ i, (S i).IsBound M ω) (hT : T.IsBound M ω)
    {D : Submodule 𝕜 X} (hD : T.generator.HasCore D)
    (hA : ∀ x (hx : x ∈ D), ∃ y : ι → X, (∀ᶠ i in l, (S i).HasGenAt x (y i)) ∧
      Tendsto y l (𝓝 (T.generator ⟨x, hD.le_domain hx⟩)))
    (x : X) (τ : ℝ) : TendstoUniformlyOn (fun i t ↦ S i t x) (fun t ↦ T t x) l (Icc 0 τ) :=
  tendstoUniformlyOn_of_tendsto_resolvent hS hT (lt_add_one ω)
    (tendsto_resolvent_of_hasCore hS hT hD hA (lt_add_one ω)) x τ

end Approximation

end C0Semigroup
