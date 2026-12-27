import PDEResLib.ConvexIntegration.BuildingBlocks.MovingBump
import PDEResLib.ConvexIntegration.Operators.DirectionalAntidiv
import PDEResLib.ConvexIntegration.Operators.ImprovedHolder
import PDEResLib.ConvexIntegration.Transport.SmoothFamilies
import PDEResLib.ConvexIntegration.Torus.EstimateTools
import PDEResLib.ConvexIntegration.Scheme.StepEstimatesLp

/-!
# Estimates for concentrated bumps (generic tools)

`L¹` bounds on the product bumps `gbump` and on functions dominated by them, the Leibniz bound
for `∂_σ^k (b · gbump)`, `L¹` bounds for the antidivergence of vector fields and for the
directional antidivergence `R_N` in terms of oscillation sums, and small facts on bump profiles
(squares, updated profile families). Extracted from Modena–Sattig 2020, Section 5.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration

section generic

variable {d : ℕ}

/-- If `∀ i, IsBumpProfile (ψs i)` and `g` is a bump profile, then for every `i`, `Function.update
ψs i₀ g i` is a bump profile. -/
theorem isBumpProfile_update {ψs : Fin d → ℝ → ℝ} (h : ∀ i, IsBumpProfile (ψs i)) {g : ℝ → ℝ}
    (hg : IsBumpProfile g) (i₀ : Fin d) : ∀ i, IsBumpProfile (Function.update ψs i₀ g i) := by
  intro i
  by_cases hi : i = i₀
  · subst hi; rw [Function.update_self]; exact hg
  · rw [Function.update_of_ne hi]; exact h i

/-- If `∀ i s, |ψs i s| ≤ K` and `∀ s, |g s| ≤ K`, then for every `i s`, the absolute value of
`Function.update ψs i₀ g i s` is bounded above by `K`. -/
theorem abs_update_le {ψs : Fin d → ℝ → ℝ} {K : ℝ} (h : ∀ i s, |ψs i s| ≤ K) {g : ℝ → ℝ}
    (hg : ∀ s, |g s| ≤ K) (i₀ : Fin d) : ∀ i s, |Function.update ψs i₀ g i s| ≤ K := by
  intro i s
  by_cases hi : i = i₀
  · subst hi; rw [Function.update_self]; exact hg s
  · rw [Function.update_of_ne hi]; exact h i s

/-- `gbump ψs μ lam c x ^ 2` equals `gbump (fun i s => ψs i s ^ 2) μ lam c x`. -/
theorem gbump_sq (ψs : Fin d → ℝ → ℝ) (μ lam : ℝ) (c x : Fin d → ℝ) :
    gbump ψs μ lam c x ^ 2 = gbump (fun i s => ψs i s ^ 2) μ lam c x := by
  simp only [gbump, pbump, Finset.prod_pow]

/-- If `φ` is a bump profile, then the map `fun s => φ s ^ 2` is a bump profile. -/
theorem IsBumpProfile.sq {φ : ℝ → ℝ} (h : IsBumpProfile φ) : IsBumpProfile fun s => φ s ^ 2 :=
  ⟨h.smooth.pow 2, fun s hs => h.support s fun h0 => hs (by rw [h0]; ring)⟩

/-- `L¹` bound of a bump. -/
theorem eLpNorm_gbump_one_le {ψs : Fin d → ℝ → ℝ} (hψ : ∀ i, IsBumpProfile (ψs i)) {μ : ℝ}
    (hμ : 2 ≤ μ) {lam : ℕ} (hlam : lam ≠ 0) (c : Fin d → ℝ) {K : ℝ} (hK : ∀ i s, |ψs i s| ≤ K) :
    eLpNorm (gbump ψs μ lam c) 1 (vol (Fin d)) ≤ ENNReal.ofReal (μ ^ (-(d : ℝ)) * K ^ d) := by
  have h := eLpNorm_gbump_le hψ hμ hlam c (r := 1) le_rfl hK
  rwa [ENNReal.ofReal_one, div_one] at h

/-- `L¹` bound of a function dominated by a bump. -/
theorem eLpNorm_le_of_abs_le_mul_gbump {ψs : Fin d → ℝ → ℝ} (hψ : ∀ i, IsBumpProfile (ψs i))
    {μ : ℝ} (hμ : 2 ≤ μ) {lam : ℕ} (hlam : lam ≠ 0) (c : Fin d → ℝ) {K : ℝ}
    (hK : ∀ i s, |ψs i s| ≤ K) {f : (Fin d → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ y, |f y| ≤ M * |gbump ψs μ lam c y|) :
    PDEResLib.eLpNormWithoutMeasurability f 1 (vol (Fin d)) ≤ ENNReal.ofReal (M * (μ ^ (-(d : ℝ)) * K ^ d)) := by
  have hb : AEStronglyMeasurable (gbump ψs μ lam c) (vol (Fin d)) :=
    (contDiff_gbump hψ hμ _ c).continuous.aestronglyMeasurable
  calc PDEResLib.eLpNormWithoutMeasurability f 1 (vol (Fin d))
      ≤ ENNReal.ofReal M * PDEResLib.eLpNormWithoutMeasurability (gbump ψs μ lam c) 1 (vol (Fin d)) :=
        PDEResLib.eLpNormWithoutMeasurability_le_mul_of_ae_le_mul
          (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hf y)
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (μ ^ (-(d : ℝ)) * K ^ d) := by
        rw [PDEResLib.eLpNormWithoutMeasurability_eq hb]
        gcongr
        exact eLpNorm_gbump_one_le hψ hμ hlam c hK
    _ = _ := (ENNReal.ofReal_mul hM).symm

/-- If `f` is smooth, then `pdIter σ k (fun y => c * f y)` is given pointwise by `fun y => c *
pdIter σ k f y`. -/
theorem pdIter_const_mul {σ : Fin d} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ)
    (k : ℕ) : pdIter σ k (fun y => c * f y) = fun y => c * pdIter σ k f y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pdIter_succ, pdIter_succ, ih]
    exact pd_const_smul ((contDiff_pdIter hf k).differentiable (by simp)) c σ

/-- `‖∂_σ^k (b · gbump)‖_{L¹} ≤ 2^k B μ^{−d} K^d (λμ)^k` (Leibniz). -/
theorem eLpNorm_pdIter_mul_gbump_le {ψs : Fin d → ℝ → ℝ} (hψ : ∀ i, IsBumpProfile (ψs i))
    {μ : ℝ} (hμ : 2 ≤ μ) {lam : ℕ} (hlam : lam ≠ 0) (hΛ : 1 ≤ (lam : ℝ) * μ) (c : Fin d → ℝ)
    (σ : Fin d) {N : ℕ} {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ i s, |ψs i s| ≤ K)
    (hKd : ∀ m ≤ N, ∀ s, |deriv^[m] (ψs σ) s| ≤ K)
    {b : (Fin d → ℝ) → ℝ} (hb : ContDiff ℝ ∞ b) (hbp : IsPeriodic b) {Bb : ℝ} (hBb : 0 ≤ Bb)
    (hbB : ∀ i ≤ N, ∀ x, |pdIter σ i b x| ≤ Bb) {k : ℕ} (hk : k ≤ N) :
    eLpNorm (pdIter σ k fun y => b y * gbump ψs μ lam c y) 1 (vol (Fin d))
      ≤ ENNReal.ofReal (2 ^ k * Bb * (μ ^ (-(d : ℝ)) * K ^ d) * ((lam : ℝ) * μ) ^ k) := by
  have hμ0 : 0 < μ := by linarith
  have hH : 0 ≤ μ ^ (-(d : ℝ)) * K ^ d := by positivity
  refine eLpNorm_pdIter_mul_le hb hbp (contDiff_gbump hψ hμ _ c) le_rfl k hBb hH hΛ
    (fun i hi x => hbB i (hi.trans hk) x) fun i hi => ?_
  have e : pdIter σ i (gbump ψs μ lam c) = fun x => ((lam : ℝ) * μ) ^ i *
      gbump (Function.update ψs σ (deriv^[i] (ψs σ))) μ lam c x :=
    iterate_pd_gbump hψ hμ _ c σ i
  rw [e]
  have hL : 0 ≤ ((lam : ℝ) * μ) ^ i := by positivity
  have h := eLpNorm_le_of_abs_le_mul_gbump
    (isBumpProfile_update hψ ((hψ σ).iterate_deriv i) σ) hμ hlam c
    (abs_update_le hK (hKd i (hi.trans hk)) σ) hL (f := fun x => ((lam : ℝ) * μ) ^ i *
      gbump (Function.update ψs σ (deriv^[i] (ψs σ))) μ lam c x)
    (fun y => by rw [abs_mul, abs_of_nonneg hL])
  have hm : AEStronglyMeasurable (fun x => ((lam : ℝ) * μ) ^ i *
      gbump (Function.update ψs σ (deriv^[i] (ψs σ))) μ lam c x) (vol (Fin d)) :=
    (continuous_const.mul (contDiff_gbump
      (isBumpProfile_update hψ ((hψ σ).iterate_deriv i) σ) hμ _ c).continuous).aestronglyMeasurable
  rw [PDEResLib.eLpNormWithoutMeasurability_eq hm] at h
  refine h.trans (le_of_eq ?_)
  congr 1; ring

/-- `‖Σⱼ Fⱼ‖_{L^p} ≤ Σⱼ ‖Fⱼ‖_{L^p}` for continuous vector fields. -/
theorem eLpNorm_fun_sum_le' {E : Type*} [NormedAddCommGroup E] {δ : Type*} (s : Finset δ)
    {F : δ → (Fin d → ℝ) → E} (hF : ∀ j ∈ s, Continuous (F j)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => ∑ j ∈ s, F j x) p (vol (Fin d)) ≤ ∑ j ∈ s, eLpNorm (F j) p (vol (Fin d)) := by
  have : (fun x => ∑ j ∈ s, F j x) = ∑ j ∈ s, F j := by funext x; simp [Finset.sum_apply]
  rw [this]
  exact eLpNorm_sum_le hp

/-- Summing `L¹`-type bounds. -/
theorem eLpNorm_fun_sum_le_ofReal {E : Type*} [NormedAddCommGroup E] {δ : Type*} [Fintype δ]
    {F : δ → (Fin d → ℝ) → E} (hF : ∀ j, Continuous (F j)) {X : ℝ}
    (hX : ∀ j, eLpNorm (F j) 1 (vol (Fin d)) ≤ ENNReal.ofReal X) :
    eLpNorm (fun x => ∑ j, F j x) 1 (vol (Fin d)) ≤ ENNReal.ofReal (Fintype.card δ * X) := by
  refine (eLpNorm_fun_sum_le' Finset.univ (fun j _ => hF j) le_rfl).trans ?_
  calc ∑ j, eLpNorm (F j) 1 (vol (Fin d)) ≤ ∑ _j : δ, ENNReal.ofReal X :=
        Finset.sum_le_sum fun j _ => hX j
    _ = ENNReal.ofReal (Fintype.card δ * X) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        by_cases hX0 : 0 ≤ X
        · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        · push Not at hX0
          rw [ENNReal.ofReal_of_nonpos hX0.le, ENNReal.ofReal_of_nonpos
            (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hX0.le), mul_zero]

/-- `‖antidiv h‖_{L¹} ≤ 2d ‖h‖_{L¹}`. -/
theorem eLpNorm_antidiv_le_ofReal {h : (Fin d → ℝ) → ℝ} (hh : IsPeriodic h) (hc : Continuous h)
    {X : ℝ} (hX : 0 ≤ X) (hb : eLpNorm h 1 (vol (Fin d)) ≤ ENNReal.ofReal X) :
    eLpNorm (antidiv h) 1 (vol (Fin d)) ≤ ENNReal.ofReal (d * (2 * X)) := by
  refine (eLpNorm_le_sum_eLpNorm_apply (continuous_antidiv hc) le_rfl).trans
    (sum_fin_le_ofReal (by positivity) fun k => ?_)
  refine (eLpNorm_antidiv_apply_le hh hc le_rfl ENNReal.one_ne_top k).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  gcongr

/-- (3.10) in `oscErr` form: if `‖∂_σ^k F‖_{L¹} ≤ A Λ^k` for `k ≤ N`, then
`‖R_N(F)‖_{L¹} ≤ 2d (A/Λ) (Σ_{k<N} (Λ/m)^{k+1} + Λ^{N+1}/m^N)`. -/
theorem eLpNorm_dirAntidiv_le_ofReal {n : ℕ} {σ : Fin (n + 1)} {m : ℕ} (hm : m ≠ 0) {θ : ℝ}
    {N : ℕ} {F : (Fin (n + 1) → ℝ) → ℝ} (hF : IsPeriodic F) (hFc : ContDiff ℝ ∞ F) {A Λ : ℝ}
    (hA : 0 ≤ A) (hΛ : 0 < Λ)
    (hb : ∀ k ≤ N, eLpNorm (pdIter σ k F) 1 (vol (Fin (n + 1))) ≤ ENNReal.ofReal (A * Λ ^ k)) :
    eLpNorm (dirAntidiv σ m θ N F) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (2 * ((n + 1 : ℕ) : ℝ) * (A / Λ) *
          (∑ k ∈ Finset.range N, (Λ / m) ^ (k + 1) + Λ ^ (N + 1) / (m : ℝ) ^ N)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hd : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  refine (eLpNorm_dirAntidiv_le hF hFc hm le_rfl ENNReal.one_ne_top N).trans ?_
  have h1 : ∀ k ∈ Finset.range N, ((m : ℝ≥0∞)⁻¹) ^ (k + 1)
      * eLpNorm (pdIter σ k F) 1 (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal ((A / Λ) * (Λ / m) ^ (k + 1)) := by
    intro k hk
    rw [← ofReal_inv_natCast_pow hm]
    calc ENNReal.ofReal (((m : ℝ)⁻¹) ^ (k + 1)) * eLpNorm (pdIter σ k F) 1 (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (((m : ℝ)⁻¹) ^ (k + 1)) * ENNReal.ofReal (A * Λ ^ k) := by
          gcongr; exact hb k (Finset.mem_range.1 hk).le
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
          ring
  have h2 : 2 * ((n + 1 : ℕ) : ℝ≥0∞) * ((m : ℝ≥0∞)⁻¹) ^ N
      * eLpNorm (pdIter σ N F) 1 (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (2 * ((n + 1 : ℕ) : ℝ) * ((A / Λ) * (Λ ^ (N + 1) / (m : ℝ) ^ N))) := by
    rw [← ofReal_inv_natCast_pow hm]
    calc 2 * ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (((m : ℝ)⁻¹) ^ N)
          * eLpNorm (pdIter σ N F) 1 (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (2 * ((n + 1 : ℕ) : ℝ)) * ENNReal.ofReal (((m : ℝ)⁻¹) ^ N)
          * ENNReal.ofReal (A * Λ ^ N) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
          gcongr; exact hb N le_rfl
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [inv_pow]
          field_simp
          ring
  have hS : 0 ≤ ∑ k ∈ Finset.range N, (A / Λ) * (Λ / m) ^ (k + 1) :=
    Finset.sum_nonneg fun k _ => by positivity
  calc _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal ((A / Λ) * (Λ / m) ^ (k + 1))
        + ENNReal.ofReal (2 * ((n + 1 : ℕ) : ℝ) * ((A / Λ) * (Λ ^ (N + 1) / (m : ℝ) ^ N))) :=
        add_le_add (Finset.sum_le_sum h1) h2
    _ = ENNReal.ofReal (∑ k ∈ Finset.range N, (A / Λ) * (Λ / m) ^ (k + 1)
          + 2 * ((n + 1 : ℕ) : ℝ) * ((A / Λ) * (Λ ^ (N + 1) / (m : ℝ) ^ N))) := by
        rw [ENNReal.ofReal_add hS (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_add, Finset.mul_sum]
        have hAL : 0 ≤ A / Λ := by positivity
        refine add_le_add (Finset.sum_le_sum fun k _ => ?_) (le_of_eq (by ring))
        have h0 : 0 ≤ A / Λ * (Λ / m) ^ (k + 1) := by positivity
        calc A / Λ * (Λ / m) ^ (k + 1) = 1 * (A / Λ * (Λ / m) ^ (k + 1)) := by ring
          _ ≤ (2 * ((n + 1 : ℕ) : ℝ)) * (A / Λ * (Λ / m) ^ (k + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) h0
          _ = _ := by ring

end generic

/-- Uniform bound of finitely many smooth periodic families on `[0, 1]`. -/
theorem exists_bound_fintype {ι α : Type*} [Fintype ι] [Fintype α]
    {F : α → ℝ → (ι → ℝ) → ℝ} (hF : ∀ a, IsSmoothPeriodic (F a)) :
    ∃ C, 0 ≤ C ∧ ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |F a t x| ≤ C := by
  choose C hC0 hC using fun a => (hF a).exists_bound_nonneg 0 1
  refine ⟨∑ a, C a, Finset.sum_nonneg fun a _ => hC0 a, fun a t ht x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC a t ht x).trans (Finset.single_le_sum (fun a _ => hC0 a) (Finset.mem_univ a))

/-- The norm of `(unitVec j : Fin d → ℝ)` is bounded above by `1`. -/
theorem norm_unitVec_le {d : ℕ} (j : Fin d) : ‖(unitVec j : Fin d → ℝ)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [unitVec_apply]; split_ifs <;> simp


end ConvexIntegration
