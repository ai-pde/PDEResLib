import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Proposition41.Setup
import PDEResearchLib.ConvexIntegration.Library.Scheme.ParameterLimits

/-!
# Assembling Proposition 4.1 (Section 7)

* `exists_stepData`: given `(ρ₀, u₀, R₀)`, `η`, `δ`, the step data exist: the cutoff `ψ`
  (`exists_defectCutoff`), the two-time flow of `u₀` (`exists_isTwoTimeFlow`), and a time scale
  `τ = 1/N` so small that `‖DΦₖ‖, ‖DΦₖ⁻¹‖ ≤ 2` on the support of `ζₖ`
  (`IsTwoTimeFlow.exists_normD_le_two`, the choice (71a));
* `exists_params`: the parameters can be chosen sequentially — `λ'`, then `μ'`, then `λ''`, then
  `μ''` — so that all error terms are small (this replaces the exponents `α, β, γ` of (72)–(73));
* `StepData.exists_stepEstimates`: from the continuity-defect equation and the estimates of
  `Equation.lean`, `Estimates.lean`, `EstimatesDefect.lean` (taken here as hypotheses), the new
  state satisfies the estimates (39a)–(39d) with the universal constant
  `Mconst P n = 2 (4 d ‖φ‖_{L¹}ⁿ + 1) + 4 ‖pipe‖_∞`, and the exact-preservation clause.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.NonRenormalized

/-- The universal constant `M` of Proposition 4.1. -/
noncomputable def Mconst (P : Profile) (n : ℕ) : ℝ :=
  2 * (4 * ((n + 1 : ℕ) : ℝ) * cΘ P n + 1) + 4 * pipeMax P (n + 1)

theorem Mconst_pos (P : Profile) (n : ℕ) : 0 < Mconst P n := by
  have h1 := cΘ_nonneg P (n := n)
  have h2 := pipeMax_nonneg P (n + 1)
  unfold Mconst
  positivity

/-! ### The step data exist -/

theorem exists_stepData {n : ℕ} (hn : 2 ≤ n) (P : Profile) (s₀ : ClassicalDefect (Fin (n + 1)))
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ D : StepData n, D.P = P ∧ D.s₀ = s₀ ∧ D.η = η ∧ D.δ = δ := by
  obtain ⟨ψ⟩ := exists_defectCutoff s₀.R_smooth hδ
  obtain ⟨ũ, X, -, -, hũeq, hX⟩ := exists_isTwoTimeFlow s₀.u_smooth s₀.sol.divFree (-2) 3
  obtain ⟨ε, hε, hεb⟩ := hX.exists_normD_le_two (-1) 2
  set N : ℕ := ⌈1 / ε⌉₊ + 1 with hN
  have hN0 : 0 < N := Nat.succ_pos _
  have hNε : 1 / (N : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (N : ℝ) := by
      rw [hN]; push_cast; linarith [Nat.le_ceil (1 / ε)]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
    rw [div_le_iff₀ hNpos]
    rw [div_le_iff₀ hε] at h1
    linarith
  refine ⟨⟨hn, P, s₀, η, hη, δ, hδ, ψ, N, hN0, ũ, X, hũeq, hX, ?_⟩, rfl, rfl, rfl, rfl⟩
  intro k hk t ht
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
  have hs : tk N k ∈ Icc (-1 : ℝ) 2 := by
    unfold tk
    constructor
    · have : 0 ≤ ((k : ℝ) + 1 / 2) / N := by positivity
      linarith
    · rw [div_le_iff₀ hNpos]; linarith
  have htI := mem_Ioo_of_zeta_ne_zero hN0 hk ht
  have hdist := abs_sub_le_of_zeta_ne_zero hN0 ht
  exact hεb (tk N k) hs t (Ioo_subset_Icc_self htI) (hdist.trans hNε)

/-! ### Choice of the parameters -/

theorem tendsto_Sw (P : Profile) {n : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < n) (l : ℕ) :
    Tendsto (fun μ : ℝ => Sw P n p l μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hnp : 0 < (n : ℝ) / p := div_pos (by linarith) hp0
  have hexp : 1 - (n : ℝ) / p < 0 := by
    rw [sub_neg, one_lt_div hp0]; exact hpn
  set B := ∫ s, |P.φ s| ^ p with hB
  have hB0 : 0 ≤ B := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have h1 : Tendsto (fun μ : ℝ => (μ⁻¹ * B) ^ ((n : ℝ) / p)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hnp).mul_const (B ^ ((n : ℝ) / p))
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with μ hμ
    rw [Real.mul_rpow (inv_nonneg.2 hμ.le) hB0, Real.inv_rpow hμ.le, Real.rpow_neg hμ.le]
  have h2 : Tendsto (fun μ : ℝ => μ ^ (1 - (n : ℝ) / p)) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (neg_pos.2 hexp)
    simpa using h
  have h := (h1.const_mul ((n + 1 : ℕ) : ℝ)).add
    ((h2.mul_const (cpd P n p)).const_mul (((n + 1 : ℕ) : ℝ) ^ 2 * l))
  simp only [mul_zero, zero_mul, add_zero] at h
  refine h.congr fun μ => ?_
  simp only [Sw]; ring

/-- **The sequential choice of `λ', μ', λ'', μ''`.** -/
theorem exists_params (P : Profile) {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < n)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ (l : Fin 2 → ℕ) (m : Fin 2 → ℝ), (∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) ∧ (∀ i, l i ≠ 0) ∧
      (l 0 : ℝ)⁻¹ ≤ ε₁ ∧ (l 1 : ℝ)⁻¹ ≤ ε₁ ∧ m 0 ^ (-(n : ℝ)) ≤ ε₁ ∧ m 1 ^ (-(n : ℝ)) ≤ ε₁ ∧
      (l 0 : ℝ) * Kint P n (m 0) / (l 1 : ℝ) ≤ ε₁ ∧
      Sw P n p (l 0) (m 0) ≤ ε₂ ∧ Sw P n p (l 1) (m 1) ≤ ε₂ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpow : Tendsto (fun μ : ℝ => μ ^ (-(n : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop hn0
  -- `λ'`
  obtain ⟨l₀, hl₀, hl₀ε, -⟩ := exists_nat_inv_le hε₁ 0
  -- `μ'`
  obtain ⟨m₀, hm₀1, hm₀2, hm₀3⟩ : ∃ μ : ℝ, 2 * ((n + 1 : ℕ) : ℝ) < μ ∧ μ ^ (-(n : ℝ)) ≤ ε₁ ∧
      Sw P n p l₀ μ ≤ ε₂ :=
    ((eventually_gt_atTop _).and ((hpow.eventually (ge_mem_nhds hε₁)).and
      ((tendsto_Sw P hp1 hpn l₀).eventually (ge_mem_nhds hε₂)))).exists.imp fun _ h => ⟨h.1, h.2⟩
  -- `λ''`
  obtain ⟨l₁, hl₁, hl₁ε, hl₁K⟩ := exists_nat_inv_le hε₁ ((l₀ : ℝ) * Kint P n m₀)
  -- `μ''`
  obtain ⟨m₁, hm₁1, hm₁2, hm₁3⟩ : ∃ μ : ℝ, 2 * ((n + 1 : ℕ) : ℝ) < μ ∧ μ ^ (-(n : ℝ)) ≤ ε₁ ∧
      Sw P n p l₁ μ ≤ ε₂ :=
    ((eventually_gt_atTop _).and ((hpow.eventually (ge_mem_nhds hε₁)).and
      ((tendsto_Sw P hp1 hpn l₁).eventually (ge_mem_nhds hε₂)))).exists.imp fun _ h => ⟨h.1, h.2⟩
  refine ⟨![l₀, l₁], ![m₀, m₁], fun i => ?_, fun i => ?_, ?_⟩
  · fin_cases i
    · exact hm₀1
    · exact hm₁1
  · fin_cases i
    · exact hl₀
    · exact hl₁
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨hl₀ε, hl₁ε, hm₀2, hm₁2, hl₁K, hm₀3, hm₁3⟩

/-! ### From the estimates to Proposition 4.1 -/

namespace StepData

variable {n : ℕ} (D : StepData n)

/-- **Proposition 4.1 for the step data `D`**, assuming the continuity-defect equation and the
estimates of Sections 5–6. -/
theorem exists_stepEstimates {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hsol : ∀ (l : Fin 2 → ℕ) (m : Fin 2 → ℝ), (∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) →
      (∀ i, l i ≠ 0) → IsClassicalDefectSolution (D.ρ₁ l m) (D.u₁ l m) (D.R₁ l m))
    (hϑ : ∃ K, 0 ≤ K ∧ ∀ (l : Fin 2 → ℕ) (m : Fin 2 → ℝ),
      (∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) → (∀ i, l i ≠ 0) → ∀ t ∈ Icc (0 : ℝ) 1,
        (eLpNorm (D.ϑ l m t) 1 (vol (Fin (n + 1)))).toReal
          ≤ D.η * D.ψ.ψ t * (4 * ((n + 1 : ℕ) : ℝ) * cΘ D.P n * D.N0 t
            + K * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹)))
    (hϑc : ∀ (l : Fin 2 → ℕ) (m : Fin 2 → ℝ), (∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) → ∀ t,
      |D.ϑc l m t| ≤ (eLpNorm (D.ϑ l m t) 1 (vol (Fin (n + 1)))).toReal)
    (hw : ∃ K, 0 ≤ K ∧ ∀ (l : Fin 2 → ℕ) (m : Fin 2 → ℝ),
      (∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) → (∀ i, l i ≠ 0) → ∀ p : ℝ, 1 ≤ p →
        ∀ t ∈ Icc (0 : ℝ) 1, w1pNorm (ENNReal.ofReal p) (D.w l m t)
          ≤ K * (Sw D.P n p (l 0) (m 0) + Sw D.P n p (l 1) (m 1)))
    (hR : ∃ K, 0 ≤ K ∧ ∀ (l : Fin 2 → ℕ) (m : Fin 2 → ℝ),
      (∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) → (∀ i, l i ≠ 0) → ∀ t ∈ Icc (0 : ℝ) 1,
        (eLpNorm (D.R₁ l m t) 1 (vol (Fin (n + 1)))).toReal
          ≤ D.δ / 4 + K * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹ + m 0 ^ (-(n : ℝ)) + m 1 ^ (-(n : ℝ))
            + (l 0 : ℝ) * Kint D.P n (m 0) / (l 1 : ℝ))) :
    ∃ s₁ : ClassicalDefect (Fin (n + 1)),
      StepEstimates (ENNReal.ofReal p) (Mconst D.P n) D.η D.δ D.s₀ s₁ := by
  obtain ⟨Ka, hKa0, hKa⟩ := hϑ
  obtain ⟨Kc, hKc0, hKc⟩ := hw
  obtain ⟨Kd, hKd0, hKd⟩ := hR
  have hη := D.η_pos
  have hδ := D.δ_pos
  have hmψ := D.ψ.m_pos
  set ε₁ : ℝ := min (D.ψ.m / (2 * (Ka + 1))) (3 * D.δ / (4 * 5 * (Kd + 1))) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (by positivity) (by positivity)
  set ε₂ : ℝ := D.δ / (2 * (Kc + 1)) with hε₂
  have hε₂0 : 0 < ε₂ := by positivity
  obtain ⟨l, m, hm, hl, hl0, hl1, hm0, hm1, hK, hS0, hS1⟩ :=
    exists_params D.P D.hn hp1 hpn hε₁0 hε₂0
  have hE : Ka * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹) ≤ D.ψ.m := by
    have h1 : ε₁ ≤ D.ψ.m / (2 * (Ka + 1)) := min_le_left _ _
    have h2 : Ka * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹) ≤ (Ka + 1) * (2 * ε₁) := by
      have : 0 ≤ (l 0 : ℝ)⁻¹ := by positivity
      have : 0 ≤ (l 1 : ℝ)⁻¹ := by positivity
      nlinarith
    have h3 : (Ka + 1) * (2 * ε₁) ≤ D.ψ.m := by
      calc (Ka + 1) * (2 * ε₁) ≤ (Ka + 1) * (2 * (D.ψ.m / (2 * (Ka + 1)))) := by gcongr
        _ = D.ψ.m := by field_simp
    linarith
  set c : ℝ := 4 * ((n + 1 : ℕ) : ℝ) * cΘ D.P n with hc
  have hc0 : 0 ≤ c := by have := cΘ_nonneg D.P (n := n); positivity
  refine ⟨⟨D.ρ₁ l m, D.u₁ l m, D.R₁ l m, hsol l m hm hl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- (39a)
    intro t ht
    show (eLpNorm (fun x => D.ρ₁ l m t x - D.s₀.ρ t x) 1 (vol (Fin (n + 1)))).toReal
      ≤ Mconst D.P n * D.η * D.N0 t
    have e : (fun x => D.ρ₁ l m t x - D.s₀.ρ t x) = fun x => D.ϑ l m t x + D.ϑc l m t := by
      funext x; simp only [ρ₁]; ring
    rw [e]
    have hϑs := D.ϑ_smooth (l := l) hm
    have hfin : eLpNorm (D.ϑ l m t) 1 (vol (Fin (n + 1))) ≠ ⊤ :=
      (hϑs.periodic t).eLpNorm_ne_top (hϑs.continuous_slice t) 1
    have htri : eLpNorm (fun x => D.ϑ l m t x + D.ϑc l m t) 1 (vol (Fin (n + 1)))
        ≤ eLpNorm (D.ϑ l m t) 1 (vol (Fin (n + 1))) + ENNReal.ofReal |D.ϑc l m t| := by
      refine (eLpNorm_add_le (hϑs.continuous_slice t).aestronglyMeasurable
        aestronglyMeasurable_const le_rfl).trans ?_
      gcongr
      exact eLpNorm_le_of_forall_le fun _ => le_of_eq (Real.norm_eq_abs _)
    have h1 : (eLpNorm (fun x => D.ϑ l m t x + D.ϑc l m t) 1 (vol (Fin (n + 1)))).toReal
        ≤ (eLpNorm (D.ϑ l m t) 1 (vol (Fin (n + 1)))).toReal + |D.ϑc l m t| := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) htri
      rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (abs_nonneg _)]
        at this
    have h2 := hϑc l m hm t
    have h3 := hKa l m hm hl t ht
    have hN0 : 0 ≤ D.N0 t := ENNReal.toReal_nonneg
    have hψ0 := D.ψ.nonneg t
    have hψ1 := D.ψ.le_one t
    -- `‖ϑ(t)‖ ≤ η (c + 1) N0(t)`
    have h4 : (eLpNorm (D.ϑ l m t) 1 (vol (Fin (n + 1)))).toReal ≤ D.η * (c + 1) * D.N0 t := by
      by_cases hψ : D.ψ.ψ t = 0
      · rw [hψ, mul_zero, zero_mul] at h3
        have : 0 ≤ D.η * (c + 1) * D.N0 t := by positivity
        linarith
      · have hm' : D.ψ.m ≤ D.N0 t := D.ψ.lower t hψ
        calc (eLpNorm (D.ϑ l m t) 1 (vol (Fin (n + 1)))).toReal
            ≤ D.η * D.ψ.ψ t * (c * D.N0 t + Ka * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹)) := h3
          _ ≤ D.η * 1 * (c * D.N0 t + D.N0 t) := by gcongr; linarith
          _ = D.η * (c + 1) * D.N0 t := by ring
    have hpm : 0 ≤ 4 * pipeMax D.P (n + 1) := by have := pipeMax_nonneg D.P (n + 1); positivity
    calc (eLpNorm (fun x => D.ϑ l m t x + D.ϑc l m t) 1 (vol (Fin (n + 1)))).toReal
        ≤ 2 * (D.η * (c + 1) * D.N0 t) := by linarith
      _ ≤ Mconst D.P n * D.η * D.N0 t := by
          unfold Mconst
          rw [← hc]
          have : 0 ≤ 4 * pipeMax D.P (n + 1) * D.η * D.N0 t := by positivity
          nlinarith
  · -- (39b)
    intro t ht x
    show ‖D.u₁ l m t x - D.s₀.u t x‖ ≤ Mconst D.P n * D.η⁻¹
    have e : D.u₁ l m t x - D.s₀.u t x = D.w l m t x := by simp [u₁]
    rw [e]
    refine (D.norm_w_le l m ht x).trans ?_
    unfold Mconst
    rw [div_eq_mul_inv]
    have : 0 ≤ 2 * (4 * ((n + 1 : ℕ) : ℝ) * cΘ D.P n + 1) := by
      have := cΘ_nonneg D.P (n := n); positivity
    have : 0 ≤ D.η⁻¹ := by positivity
    nlinarith
  · -- (39c)
    intro t ht
    show w1pNorm (ENNReal.ofReal p) (fun x => D.u₁ l m t x - D.s₀.u t x) ≤ D.δ
    have e : (fun x => D.u₁ l m t x - D.s₀.u t x) = D.w l m t := by funext x; simp [u₁]
    rw [e]
    refine (hKc l m hm hl p hp1 t ht).trans ?_
    calc Kc * (Sw D.P n p (l 0) (m 0) + Sw D.P n p (l 1) (m 1))
        ≤ (Kc + 1) * (2 * ε₂) := by nlinarith
      _ = D.δ := by rw [hε₂]; field_simp
  · -- (39d)
    intro t ht
    refine (hKd l m hm hl t ht).trans ?_
    have h1 : ε₁ ≤ 3 * D.δ / (4 * 5 * (Kd + 1)) := min_le_right _ _
    have hsum : (l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹ + m 0 ^ (-(n : ℝ)) + m 1 ^ (-(n : ℝ))
        + (l 0 : ℝ) * Kint D.P n (m 0) / (l 1 : ℝ) ≤ 5 * ε₁ := by linarith
    have hpos : 0 ≤ (l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹ + m 0 ^ (-(n : ℝ)) + m 1 ^ (-(n : ℝ))
        + (l 0 : ℝ) * Kint D.P n (m 0) / (l 1 : ℝ) := by
      have hk0 : 0 ≤ Kint D.P n (m 0) :=
        Finset.sum_nonneg fun j _ => add_nonneg (supNorm_nonneg _) (supNorm_nonneg _)
      have hm00 : 0 ≤ m 0 ^ (-(n : ℝ)) :=
        Real.rpow_nonneg (by linarith [two_le_m hm 0]) _
      have hm10 : 0 ≤ m 1 ^ (-(n : ℝ)) :=
        Real.rpow_nonneg (by linarith [two_le_m hm 1]) _
      positivity
    calc D.δ / 4 + Kd * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹ + m 0 ^ (-(n : ℝ)) + m 1 ^ (-(n : ℝ))
          + (l 0 : ℝ) * Kint D.P n (m 0) / (l 1 : ℝ))
        ≤ D.δ / 4 + (Kd + 1) * (5 * ε₁) := by gcongr; linarith
      _ ≤ D.δ / 4 + (Kd + 1) * (5 * (3 * D.δ / (4 * 5 * (Kd + 1)))) := by gcongr
      _ = D.δ := by field_simp; ring
  · -- exact preservation
    intro t _ h; exact D.ρ₁_eq l m h
  · intro t _ h; exact D.u₁_eq l m h
  · intro t _ h; exact D.R₁_eq_zero l m h

end StepData

end ConvexIntegration.NonRenormalized
