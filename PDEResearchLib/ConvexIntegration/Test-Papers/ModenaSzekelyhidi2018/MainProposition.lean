import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2018.Assembly
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2018.PerturbationEstimates
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2018.SobolevEstimates
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2018.DefectEstimates

/-!
# Proposition 3.1 of Modena–Székelyhidi

`main_proposition`: in dimension `d = n + 1 ≥ 3`, for `1 < p < ∞`, `1/p + 1/p' = 1`, `1 ≤ p̃` with

  `(d − 1)/p' + 1 < (d − 1)/p̃`    (condition (12) of the paper: `1/p + 1/p̃ > 1 + 1/(d−1)`)

there is a constant `M > 0` such that every smooth solution `(ρ₀, u₀, R₀)` of the
continuity-defect equation can be improved to `(ρ₁, u₁, R₁)` satisfying the estimates
`StepEstimatesLp (ofReal p) (ofReal p') (ofReal p̃) M η δ σ`, for all `η, δ, σ > 0`
(`ConvexIntegration.HasStepLp`).

The proof assembles the pieces built in the previous files: for `σ ≥ 1/2` the trivial step
suffices (`stepEstimatesLp_self`); otherwise one chooses a time cutoff, forms the base `Setup`,
extracts once and for all the uniform constants of the slow coefficients, chooses the oscillation
`λ` (so that all `1/λ` error terms are small) and then the concentration `μ` (so that all
`μ^{−γ}` error terms are small), and verifies the eight fields of `StepEstimatesLp` from the
estimates (E1)–(E11).
-/

open MeasureTheory Set Torus Filter Topology
open scoped ContDiff ENNReal

namespace ConvexIntegration.ModenaSzekelyhidi

/-- The profile constant `(∫|φ|^r)^{(d−1)/r}`, the `L^r` norm of the normalized Mikado blocks. -/
noncomputable def profileConst (P : Profile) (n : ℕ) (r : ℝ) : ℝ :=
  (∫ s, |P.φ s| ^ r) ^ ((n : ℝ) / r)

theorem profileConst_nonneg (P : Profile) (n : ℕ) (r : ℝ) : 0 ≤ profileConst P n r :=
  Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _

/-- The constant `M` of Proposition 3.1: `M = 2 d (c_p + c_{p'}) + 2`. -/
noncomputable def Mconst (P : Profile) (n : ℕ) (p p' : ℝ) : ℝ :=
  2 * (((n : ℝ) + 1) * (profileConst P n p + profileConst P n p')) + 2

theorem Mconst_pos (P : Profile) (n : ℕ) (p p' : ℝ) : 0 < Mconst P n p p' := by
  unfold Mconst
  have := profileConst_nonneg P n p
  have := profileConst_nonneg P n p'
  positivity

/-- Condition (12) of the paper, `1/p + 1/p̃ > 1 + 1/(d−1)`, in the form used here. -/
theorem condition12 {n : ℕ} (hn : 1 ≤ n) {p p' pt : ℝ} (hpp' : 1 / p + 1 / p' = 1)
    (h : 1 + 1 / (n : ℝ) < 1 / p + 1 / pt) : (n : ℝ) / p' + 1 < (n : ℝ) / pt := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 1 / p' = 1 - 1 / p := by linarith
  have h2 : (n : ℝ) / p' = n * (1 / p') := by ring
  have h3 : (n : ℝ) / pt = n * (1 / pt) := by ring
  rw [h2, h3, h1]
  have := mul_lt_mul_of_pos_left h hn0
  rw [mul_add, mul_one_div_cancel hn0.ne'] at this
  nlinarith

/-- **Proposition 3.1** (Modena–Székelyhidi). -/
theorem main_proposition {n : ℕ} (hn : 2 ≤ n) {p p' pt : ℝ} (hp : 1 < p)
    (hpp' : 1 / p + 1 / p' = 1) (hpt : 1 ≤ pt) (h12 : (n : ℝ) / p' + 1 < (n : ℝ) / pt) :
    ∃ M, 0 < M ∧
      HasStepLp (Fin (n + 1)) (ENNReal.ofReal p) (ENNReal.ofReal p') (ENNReal.ofReal pt) M := by
  obtain ⟨P⟩ := Profile.exists_profile
  refine ⟨Mconst P n p p', Mconst_pos P n p p', ?_⟩
  intro η δ σ hη hδ hσ ρ₀ u₀ R₀ sol
  by_cases hσ' : 1 / 2 ≤ σ
  · exact ⟨ρ₀, u₀, R₀, sol,
      stepEstimatesLp_self _ _ _ (Mconst_pos P n p p').le hη.le hδ.le hσ' ρ₀ u₀ R₀⟩
  push Not at hσ'
  obtain ⟨ψ⟩ := exists_timeCutoff hσ hσ'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith only [hn1]
  have hd0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hdr0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [hn1]
  /- the base setup, with `λ = 1` and `μ = 2d + 1`; it is made opaque, and the data
  `p, p', η, δ, σ, P, ρ₀, u₀, R₀` are replaced by its fields -/
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : Setup n, S₀.p = p ∧ S₀.p' = p' ∧ S₀.η = η ∧ S₀.δ = δ ∧ S₀.σ = σ
      ∧ S₀.P = P ∧ S₀.ρ₀ = ρ₀ ∧ S₀.u₀ = u₀ ∧ S₀.R₀ = R₀ :=
    ⟨{ two_le_n := hn, p := p, p' := p', one_lt_p := hp, conj := hpp', η := η, δ := δ, σ := σ,
       η_pos := hη, δ_pos := hδ, σ_pos := hσ, σ_lt := hσ', ψ := ψ, P := P, ρ₀ := ρ₀, u₀ := u₀,
       R₀ := R₀, sol := sol, lam := 1, lam_ne := one_ne_zero, μ := 2 * ((n + 1 : ℕ) : ℝ) + 1,
       μ_gt := by linarith }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hS₀
  have hp0 : 0 < S₀.p := by linarith only [hp]
  have hp'1 : 1 < S₀.p' := S₀.one_lt_p'
  have hp'0 : 0 < S₀.p' := by linarith only [hp'1]
  have hS₀η0 : 0 < S₀.η := S₀.η_pos
  have hS₀p0 : 0 < S₀.p := S₀.p_pos
  have hS₀p'0 : 0 < S₀.p' := S₀.p'_pos
  have hcp : 0 ≤ S₀.cp := S₀.cp_nonneg
  have hcp' : 0 ≤ S₀.cp' := S₀.cp'_nonneg
  have hc1 : 0 ≤ S₀.c1 := S₀.c1_nonneg
  have hcr : 0 ≤ S₀.cr pt := S₀.cr_nonneg pt
  have hcr' : 0 ≤ S₀.cr' pt := S₀.cr'_nonneg pt
  have hε0 : 0 < S₀.ε := S₀.ε_pos
  /- the uniform constants of the slow coefficients -/
  obtain ⟨K₁, hK₁0, hK₁⟩ := S₀.exists_bound_cΘ
  obtain ⟨K₂, hK₂0, hK₂⟩ := S₀.exists_bound_cW
  obtain ⟨K₃, hK₃0, hK₃⟩ := S₀.exists_bound_c1Norm_pd_cW
  obtain ⟨K₄, hK₄0, hK₄⟩ := S₀.exists_bound_cW_pd
  obtain ⟨K₅, hK₅0, hK₅⟩ := S₀.exists_bound_c2Norm_pd_cW
  obtain ⟨K₆, hK₆0, hK₆⟩ := S₀.exists_bound_c1Norm_pd_q
  obtain ⟨K₇, hK₇0, hK₇⟩ := S₀.exists_bound_slow
  obtain ⟨m, hm, hmR⟩ := S₀.exists_lower_bound_L1
  obtain ⟨KR, hKR0, hKR⟩ := sol.R_smooth.exists_bound_nonneg 0 1
  /- choice of `λ`: all `1/λ` error terms small -/
  have T₁ : Tendsto (fun l : ℕ => ((n + 1 : ℕ) : ℝ) * S₀.cp * errP S₀.p K₁ l
      + ((n + 1 : ℕ) : ℝ) * (2 * K₁ / (l : ℝ)) * S₀.c1) atTop
      (𝓝 (((n + 1 : ℕ) : ℝ) * S₀.cp * 0 + ((n + 1 : ℕ) : ℝ) * 0 * S₀.c1)) :=
    ((tendsto_errP hS₀p0 K₁).const_mul _).add
      (((tendsto_const_div_nat _).const_mul _).mul_const _)
  simp only [mul_zero, zero_mul, add_zero] at T₁
  have ev₁ := eventually_le_of_tendsto_zero T₁
    (c := (((n + 1 : ℕ) : ℝ) * S₀.cp + 1) * m ^ (1 / S₀.p)) (by positivity)
  have T₂ : Tendsto (fun l : ℕ => ((n + 1 : ℕ) : ℝ) * S₀.cp' * errP S₀.p' K₂ l
      + ((n + 1 : ℕ) : ℝ) ^ 2 * (4 * K₃) * S₀.cp' / (l : ℝ)) atTop
      (𝓝 (((n + 1 : ℕ) : ℝ) * S₀.cp' * 0 + 0)) :=
    ((tendsto_errP hS₀p'0 K₂).const_mul _).add (tendsto_const_div_nat _)
  simp only [mul_zero, add_zero] at T₂
  have ev₂ := eventually_le_of_tendsto_zero T₂
    (c := (((n + 1 : ℕ) : ℝ) * S₀.cp' + 1) * m ^ (1 / S₀.p')) (by positivity)
  have T₃ : Tendsto (fun l : ℕ => ((n : ℝ) + 1) ^ 2 * (8 * K₆) / (l : ℝ)
      + ((n : ℝ) + 1) * (K₇ * (S₀.η⁻¹ * ((n + 1 : ℕ) : ℝ) ^ 2 * (4 * K₃) * S₀.cp' / (l : ℝ))
          + S₀.η * ((n + 1 : ℕ) : ℝ) * (2 * K₁ / (l : ℝ)) * S₀.c1 * K₇
          + (S₀.η * ((n + 1 : ℕ) : ℝ) * S₀.cp * KR ^ (1 / S₀.p)
              + S₀.η * ((n + 1 : ℕ) : ℝ) * S₀.cp * errP S₀.p K₁ l)
            * (S₀.η⁻¹ * ((n + 1 : ℕ) : ℝ) ^ 2 * (4 * K₃) * S₀.cp' / (l : ℝ))
          + S₀.η * ((n + 1 : ℕ) : ℝ) * (2 * K₁ / (l : ℝ)) * S₀.c1
            * (S₀.η⁻¹ * ((n + 1 : ℕ) : ℝ) * S₀.cp' * KR ^ (1 / S₀.p')
              + S₀.η⁻¹ * ((n + 1 : ℕ) : ℝ) * S₀.cp' * errP S₀.p' K₂ l)
          + S₀.η * ((n + 1 : ℕ) : ℝ) * (2 * K₁ / (l : ℝ)) * S₀.c1
            * (S₀.η⁻¹ * ((n + 1 : ℕ) : ℝ) ^ 2 * (4 * K₃) * S₀.cp' / (l : ℝ)))) atTop
      (𝓝 (0 + ((n : ℝ) + 1) * (K₇ * 0
          + S₀.η * ((n + 1 : ℕ) : ℝ) * 0 * S₀.c1 * K₇
          + (S₀.η * ((n + 1 : ℕ) : ℝ) * S₀.cp * KR ^ (1 / S₀.p)
              + S₀.η * ((n + 1 : ℕ) : ℝ) * S₀.cp * 0) * 0
          + S₀.η * ((n + 1 : ℕ) : ℝ) * 0 * S₀.c1
            * (S₀.η⁻¹ * ((n + 1 : ℕ) : ℝ) * S₀.cp' * KR ^ (1 / S₀.p')
              + S₀.η⁻¹ * ((n + 1 : ℕ) : ℝ) * S₀.cp' * 0)
          + S₀.η * ((n + 1 : ℕ) : ℝ) * 0 * S₀.c1 * 0))) :=
    (tendsto_const_div_nat _).add
      (((((((tendsto_const_div_nat _).const_mul K₇).add
        ((((tendsto_const_div_nat _).const_mul _).mul_const S₀.c1).mul_const K₇)).add
        ((tendsto_const_nhds.add ((tendsto_errP hS₀p0 K₁).const_mul _)).mul
          (tendsto_const_div_nat _))).add
        ((((tendsto_const_div_nat _).const_mul _).mul_const S₀.c1).mul
          (tendsto_const_nhds.add ((tendsto_errP hS₀p'0 K₂).const_mul _)))).add
        ((((tendsto_const_div_nat _).const_mul _).mul_const S₀.c1).mul
          (tendsto_const_div_nat _))).const_mul _)
  simp only [mul_zero, zero_mul, add_zero, zero_add] at T₃
  have ev₃ := eventually_le_of_tendsto_zero T₃ (c := S₀.δ / 4) (by positivity)
  obtain ⟨l, hl0, h1, h2, h3⟩ := ((eventually_ne_atTop 0).and (ev₁.and (ev₂.and ev₃))).exists
  simp only [errP] at h1 h2 h3
  have hl0' : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero hl0
  /- choice of `μ`: all `μ^{−γ}` error terms small -/
  have hb : S₀.b = (n : ℝ) / S₀.p' := S₀.b_eq
  have ha : S₀.a = (n : ℝ) / S₀.p := S₀.a_eq
  have he₁ : S₀.b - (n : ℝ) / pt < 0 := by rw [hb]; linarith only [h12]
  have he₂ : S₀.b + 1 - (n : ℝ) / pt < 0 := by rw [hb]; linarith only [h12]
  have he₃ : S₀.a - (n : ℝ) < 0 := by rw [ha]; linarith only [div_lt_self hn0 hp]
  have he₄ : S₀.b - (n : ℝ) < 0 := by rw [hb]; linarith only [div_lt_self hn0 hp'1]
  have T₄ : Tendsto (fun μ : ℝ =>
      S₀.η⁻¹ * ((n : ℝ) + 1) * (1 + ((n : ℝ) + 1)) * K₄ * (μ ^ (S₀.b - (n : ℝ) / pt) * S₀.cr pt)
        + S₀.η⁻¹ * ((n : ℝ) + 1) ^ 2 * K₄ * (l : ℝ)
          * (μ ^ (S₀.b + 1 - (n : ℝ) / pt) * S₀.cr' pt)
      + (S₀.η⁻¹ * ((n : ℝ) + 1) ^ 2 * (4 * K₅) * (μ ^ (S₀.b - (n : ℝ) / pt) * S₀.cr pt)
        + S₀.η⁻¹ * ((n : ℝ) + 1) ^ 3 * (16 * K₅)
          * (μ ^ (S₀.b - (n : ℝ) / pt) * S₀.cr pt
            + μ ^ (S₀.b + 1 - (n : ℝ) / pt) * S₀.cr' pt))) atTop
      (𝓝 (S₀.η⁻¹ * ((n : ℝ) + 1) * (1 + ((n : ℝ) + 1)) * K₄ * (0 * S₀.cr pt)
        + S₀.η⁻¹ * ((n : ℝ) + 1) ^ 2 * K₄ * (l : ℝ) * (0 * S₀.cr' pt)
      + (S₀.η⁻¹ * ((n : ℝ) + 1) ^ 2 * (4 * K₅) * (0 * S₀.cr pt)
        + S₀.η⁻¹ * ((n : ℝ) + 1) ^ 3 * (16 * K₅) * (0 * S₀.cr pt + 0 * S₀.cr' pt)))) :=
    ((((tendsto_rpow_atTop_of_neg he₁).mul_const _).const_mul _).add
      (((tendsto_rpow_atTop_of_neg he₂).mul_const _).const_mul _)).add
      ((((tendsto_rpow_atTop_of_neg he₁).mul_const _).const_mul _).add
        ((((tendsto_rpow_atTop_of_neg he₁).mul_const _).add
          ((tendsto_rpow_atTop_of_neg he₂).mul_const _)).const_mul _))
  simp only [zero_mul, mul_zero, add_zero] at T₄
  have ev₄ := eventually_le_of_tendsto_zero T₄ (c := S₀.δ) hδ
  have T₅ : Tendsto (fun μ : ℝ =>
      (4 * S₀.η * ((n : ℝ) + 1) ^ 2 * K₇ * S₀.c1 + S₀.η * ((n : ℝ) + 1) ^ 2 * K₇ ^ 2 * S₀.c1)
          * μ ^ (S₀.a - (n : ℝ))
        + S₀.η⁻¹ * ((n : ℝ) + 1) * K₇ ^ 2 * S₀.c1 * μ ^ (S₀.b - (n : ℝ))) atTop (𝓝 (0 + 0)) :=
    (tendsto_const_mul_rpow_atTop _ he₃).add (tendsto_const_mul_rpow_atTop _ he₄)
  simp only [add_zero] at T₅
  have ev₅ := eventually_le_of_tendsto_zero T₅ (c := S₀.δ / 4) (by positivity)
  obtain ⟨μ, hμ, h4, h5⟩ :=
    ((eventually_gt_atTop (2 * ((n + 1 : ℕ) : ℝ))).and (ev₄.and ev₅)).exists
  have hμ0 : 0 < μ := by linarith only [hμ, hd0]
  /- the setup with the chosen parameters -/
  set S : Setup n := S₀.reparam l hl0 μ hμ with hS
  have hSη0 : 0 < S.η := S.η_pos
  have hSp0 : 0 < S.p := S.p_pos
  have hSp'0 : 0 < S.p' := S.p'_pos
  have hSlam : (0 : ℝ) < S.lam := S.lam_pos
  have hScp : 0 ≤ S.cp := S.cp_nonneg
  have hScp' : 0 ≤ S.cp' := S.cp'_nonneg
  have hSc1 : 0 ≤ S.c1 := S.c1_nonneg
  have hSε : 0 < S.ε := S.ε_pos
  have hSμ : 0 < S.μ := S.μ_pos
  have hK₇' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |S.ρ₀ t x| ≤ K₇ ∧ ‖S.u₀ t x‖ ≤ K₇ :=
    fun t ht x => ⟨(hK₇ t ht 0 x).2.2.2.2, (hK₇ t ht 0 x).2.2.2.1⟩
  have hMp : 2 * (((n + 1 : ℕ) : ℝ) * S.cp) + 1 ≤ Mconst S₀.P n S₀.p S₀.p' := by
    show 2 * (((n + 1 : ℕ) : ℝ) * profileConst S₀.P n S₀.p) + 1
      ≤ 2 * (((n : ℝ) + 1) * (profileConst S₀.P n S₀.p + profileConst S₀.P n S₀.p')) + 2
    push_cast
    linarith only [mul_nonneg hdr0 (profileConst_nonneg S₀.P n S₀.p')]
  have hMp' : 2 * (((n + 1 : ℕ) : ℝ) * S.cp') + 1 ≤ Mconst S₀.P n S₀.p S₀.p' := by
    show 2 * (((n + 1 : ℕ) : ℝ) * profileConst S₀.P n S₀.p') + 1
      ≤ 2 * (((n : ℝ) + 1) * (profileConst S₀.P n S₀.p + profileConst S₀.P n S₀.p')) + 2
    push_cast
    linarith only [mul_nonneg hdr0 (profileConst_nonneg S₀.P n S₀.p)]
  have hε : 2 * S₀.ε ≤ S₀.δ / 4 := by
    show 2 * (S₀.δ / (4 * ((n + 1 : ℕ) : ℝ))) ≤ S₀.δ / 4
    rw [show 2 * (S₀.δ / (4 * ((n + 1 : ℕ) : ℝ))) = S₀.δ / (2 * ((n + 1 : ℕ) : ℝ)) by ring]
    refine div_le_div_of_nonneg_left hδ.le (by norm_num) ?_
    push_cast; linarith only [hn1]
  /- the core of the defect estimate -/
  have hcore : ∀ t ∈ Icc (0 : ℝ) 1, ∀ N : ℝ≥0∞,
      eLpNorm (S.Rψ t) 1 (vol (Fin (n + 1))) ≤ N →
      eLpNorm (S.R₁ t) 1 (vol (Fin (n + 1))) ≤ N + ENNReal.ofReal S₀.δ := by
    intro t ht N hN
    refine (S.eLpNorm_R₁_le t).trans ?_
    have hQ := S.eLpNorm_Rquadr_le hK₆0 hK₆ ht
    have hX := S.eLpNorm_Rχ_le t
    have hL := S.eLpNorm_Rlinear_le hK₇0 hK₇ ht
    have hϑ := Setup.le_ofReal_of_le_rpow (by positivity) (by positivity) hKR0 hSp0
      (S.eLpNorm_ϑ_le hK₁0 hK₁ ht) (S.eLpNorm_R₀_le (hKR t ht))
    have hw := Setup.le_ofReal_of_le_rpow (by positivity) (by positivity) hKR0 hSp'0
      (S.eLpNorm_w_le hK₂0 hK₂ ht) (S.eLpNorm_R₀_le (hKR t ht))
    have hc := S.abs_ϑc_le hK₁0 (fun t ht j x => (hK₁ t ht j x).2) ht
    have hwc := S.eLpNorm_wc_le hK₃0 hK₃ ht
    have hC := S.eLpNorm_Rcorr_le hK₇0 (by positivity) (by positivity) (by positivity)
      (by positivity) hK₇' ht hϑ hw hc hwc
    rw [hS] at hQ hX hL hC
    simp only [Setup.reparam_lam, Setup.reparam_μ, Setup.reparam_p, Setup.reparam_p',
      Setup.reparam_η, Setup.reparam_ε, Setup.reparam_a, Setup.reparam_b, Setup.reparam_cp,
      Setup.reparam_cp', Setup.reparam_c1] at hQ hX hL hC
    exact Setup.defect_assemble (by positivity) (by positivity) (by positivity) (by positivity)
      hQ hX hN hL hC h3 hε h5 (by linarith only [hδ])
  /- the step -/
  refine ⟨S.ρ₁, S.u₁, S.R₁, S.isClassicalDefectSolution, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (26a) on `I_{σ/2}`
    intro t ht
    have ht' := mem_Iσ.1 ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [ht'.1, hσ], by linarith only [ht'.2, hσ]⟩
    refine S.ρ_le_of_bounds (by positivity) hK₁0 hm.le (S.eLpNorm_ϑ_le hK₁0 hK₁ ht01)
      (S.abs_ϑc_le hK₁0 (fun t ht j x => (hK₁ t ht j x).2) ht01) hMp ?_
    rcases S.small_or_large t with hs | ⟨x, j, hx⟩
    · exact Or.inl ⟨S.ϑ_eq_zero_of_small hs, S.ϑc_eq_zero_of_small hs⟩
    · exact Or.inr ⟨hmR t ht01 j x hx, h1⟩
  · -- (26a) off `I_{σ/2}`
    intro t ht
    exact S.ρ₁_eq_of_ψ_eq_zero (S.ψ_eq_zero_of_notMem ht)
  · -- (26b) on `I_{σ/2}`
    intro t ht
    have ht' := mem_Iσ.1 ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [ht'.1, hσ], by linarith only [ht'.2, hσ]⟩
    refine S.u_le_of_bounds (by positivity) hK₃0 hm.le (S.eLpNorm_w_le hK₂0 hK₂ ht01)
      (S.eLpNorm_wc_le hK₃0 hK₃ ht01) hMp' ?_
    rcases S.small_or_large t with hs | ⟨x, j, hx⟩
    · exact Or.inl ⟨S.w_eq_zero_of_small hs, S.wc_eq_zero_of_small hs⟩
    · exact Or.inr ⟨hmR t ht01 j x hx, h2⟩
  · -- (26b) off `I_{σ/2}`
    intro t ht
    exact S.u₁_eq_of_ψ_eq_zero (S.ψ_eq_zero_of_notMem ht)
  · -- (26c)
    intro t
    show w1pNorm (ENNReal.ofReal pt) (fun x => S.u₁ t x - S.u₀ t x) ≤ S₀.δ
    by_cases ht : t ∈ Ioo (S₀.σ / 2) (1 - S₀.σ / 2)
    · have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [ht.1, hσ], by linarith only [ht.2, hσ]⟩
      rw [S.u₁_sub_u₀ t]
      have hpt1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal pt := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpt
      refine (w1pNorm_add_le hpt1 ((S.w_smooth.contDiff_slice t).of_le (by exact_mod_cast le_top))
        ((S.wc_smooth.contDiff_slice t).of_le (by exact_mod_cast le_top))
        (S.w_smooth.periodic t) (S.wc_smooth.periodic t)).trans ?_
      have hw4 := S.w1pNorm_w_le hpt hK₄0 hK₄ ht01
      have hwc4 := S.w1pNorm_wc_le hpt hK₅0 hK₅ ht01
      rw [hS] at hw4 hwc4
      simp only [Setup.reparam_lam, Setup.reparam_μ, Setup.reparam_η, Setup.reparam_b,
        Setup.reparam_cr, Setup.reparam_cr'] at hw4 hwc4
      exact (add_le_add hw4 hwc4).trans h4
    · rw [S.u₁_eq_of_ψ_eq_zero (S.ψ_eq_zero_of_notMem ht)]
      simp only [sub_self]
      rw [w1pNorm_zero_fun]
      exact hδ.le
  · -- (26d) on `I_σ`
    intro t ht
    have ht' := mem_Iσ.1 ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [ht'.1, hσ], by linarith only [ht'.2, hσ]⟩
    have hΨ : S.Rψ t = 0 := S.Rψ_eq_zero ⟨ht'.1.le, ht'.2.le⟩
    have h := hcore t ht01 0 (by rw [hΨ]; simp)
    rw [zero_add] at h
    exact ENNReal.toReal_le_of_le_ofReal hδ.le h
  · -- (26d) on `I_{σ/2}`
    intro t ht
    have ht' := mem_Iσ.1 ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [ht'.1, hσ], by linarith only [ht'.2, hσ]⟩
    exact Setup.toReal_le_of_le_add_ofReal hδ.le (S.eLpNorm_R₀_ne_top t 1)
      (hcore t ht01 _ (S.eLpNorm_Rψ_le t))
  · -- (26d) off `I_{σ/2}`
    intro t ht
    rw [S.R₁_eq_of_notMem ht]
    exact le_rfl

end ConvexIntegration.ModenaSzekelyhidi
