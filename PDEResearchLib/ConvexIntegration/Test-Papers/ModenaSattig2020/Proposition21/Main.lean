import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.Proposition21.Equation
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.Proposition21.EstimatesDefect
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.Proposition21.Parameters

/-!
# Proof of Proposition 2.1 (Section 6)

`Base.exists_stepEstimates`: for base data whose order `N` satisfies `NGood`, the parameters
`μ = λ^α`, `ν = λ^γ`, `ω = λ^β` with `λ` large give a new state `(ρ₁, u₁, R₁)` satisfying all the
estimates (2.3a)–(2.3d) and the exact-preservation clause. For (2.3a)/(2.3b) the error terms are
absorbed by `(M/2) η ‖R₀(t)‖^{1/p}` using the lower bound `m` of `exists_lower_bound` at the times
where the perturbation is active (Section 6.3); elsewhere the state is unchanged.

`mainProposition`: **Proposition 2.1** (`MainProposition n`) for every `n`, with
`M = Mconst P n` for a fixed profile `P`.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.ModenaSattig

section helpers

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

theorem toReal_eLpNorm_add_le' {f g : (Fin (n + 1) → ℝ) → E} (hf : Continuous f)
    (hg : Continuous g) (hfp : IsPeriodic f) (hgp : IsPeriodic g) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (eLpNorm (fun x => f x + g x) p (vol (Fin (n + 1)))).toReal
      ≤ (eLpNorm f p (vol (Fin (n + 1)))).toReal + (eLpNorm g p (vol (Fin (n + 1)))).toReal := by
  rw [← ENNReal.toReal_add (hfp.eLpNorm_ne_top hf p) (hgp.eLpNorm_ne_top hg p)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfp.eLpNorm_ne_top hf p,
    hgp.eLpNorm_ne_top hg p⟩) (eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable hp)

theorem toReal_eLpNorm_const' (c : ℝ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    (eLpNorm (fun _ : Fin (n + 1) → ℝ => c) p (vol (Fin (n + 1)))).toReal = |c| := by
  rw [eLpNorm_const _ hp (by simp), vol_univ]
  simp

end helpers

namespace Base

variable {n : ℕ} (B : Base n)

theorem small_of_R₀_eq_zero {t : ℝ} (h : B.R₀ t = 0) : ∀ x j, |B.R₀ t x j| ≤ B.ε := by
  intro x j; rw [h]; simp [B.ε_pos.le]

/-- **The estimates (2.3a)–(2.3d) and exact preservation for a suitable choice of `λ`.** -/
theorem exists_stepEstimates (hN : B.NGood) :
    ∃ Q : Params n, StepEstimates (ENNReal.ofReal B.p) (ENNReal.ofReal B.p')
      (ENNReal.ofReal B.pt) (Mconst B.P n) B.η B.δ B.s₀
      ⟨B.ρ₁ Q, B.u₁ Q, B.R₁ Q, B.isClassicalDefectSolution Q⟩ := by
  obtain ⟨C1, hC1, hϑ⟩ := B.exists_ϑ_bound
  obtain ⟨C2, hC2, hq⟩ := B.exists_q_bound
  obtain ⟨C3, hC3, hϑc⟩ := B.exists_ϑc_bound
  obtain ⟨C4, hC4, hqc⟩ := B.exists_qc_bound
  obtain ⟨C5, hC5, hw⟩ := B.exists_w_bound
  obtain ⟨C6, hC6, hwc⟩ := B.exists_wc_bound
  obtain ⟨C7, hC7, hww⟩ := B.exists_w_w1p_bound
  obtain ⟨C8, hC8, hwcw⟩ := B.exists_wc_w1p_bound
  obtain ⟨D2, hD2, hR2⟩ := B.exists_Rtime₁_bound
  obtain ⟨D3, hD3, hR3⟩ := B.exists_Rquadr₁_bound
  obtain ⟨D4, hD4, hR4⟩ := B.exists_Rquadr₂_bound
  obtain ⟨D5, hD5, hR5⟩ := B.exists_Rlin_bound
  obtain ⟨D6, hD6, hR6⟩ := B.exists_Rtime₂_bound
  obtain ⟨D7, hD7, hR7⟩ := B.exists_Rq_bound
  obtain ⟨D8, hD8, hR8⟩ := B.exists_Rcorr_bound
  obtain ⟨m, hm0, hm⟩ := exists_lower_bound B.s₀ B.ε_pos
  have hM := Mconst_pos B.P n
  have hη := B.η_pos
  have hδ := B.δ_pos
  have hp := B.p_pos
  have hp' := B.p'_pos
  -- thresholds
  set Tρ : ℝ := Mconst B.P n / 2 * B.η * m ^ B.p⁻¹ with hTρ
  set Tu : ℝ := Mconst B.P n / 2 * B.η⁻¹ * m ^ B.p'⁻¹ with hTu
  have hTρ0 : 0 < Tρ := by positivity
  have hTu0 : 0 < Tu := by positivity
  -- the error terms as functions of `x = λ`
  set Wx : ℝ → ℝ := fun x => (x * x ^ B.αe + x ^ B.γe) / (x ^ B.αe) ^ (1 + B.ϵ) with hWx
  set Eρ : ℝ → ℝ := fun x => C1 * x ^ (-B.p⁻¹) + C3 * (x ^ B.αe) ^ (-B.b)
    + C2 * (x ^ B.αe) ^ B.b / x ^ B.βe + C4 / x ^ B.βe with hEρ
  set Eu : ℝ → ℝ := fun x => C5 * x ^ (-B.p'⁻¹) + C6 * B.oscX x with hEu
  set Ew : ℝ → ℝ := fun x => C7 * Wx x + C8 * Wx x * B.oscX x with hEw
  set ER : ℝ → ℝ := fun x => D2 / x ^ B.βe + D3 * (x * x ^ B.αe / x ^ B.γe) + D4 / x
    + D5 * ((x ^ B.αe) ^ (-B.a) + (x ^ B.αe) ^ (-B.b))
    + D6 * (x ^ B.βe / (x ^ B.αe) ^ B.b) * B.oscX x + D7 * (x ^ B.αe) ^ B.b / x ^ B.βe
    + D8 * (1 + (x ^ B.αe) ^ B.b / x ^ B.βe) * B.oscX x with hER
  have hosc := B.tendsto_oscX hN
  have hμω := B.tendsto_μω
  have hiω := B.tendsto_inv_ω
  have hdiv : ∀ C : ℝ, Tendsto (fun x : ℝ => C / x ^ B.βe) atTop (𝓝 0) := fun C => by
    have := hiω.const_mul C
    rw [mul_zero] at this
    exact this.congr fun x => by ring
  have hmul : ∀ C : ℝ, Tendsto (fun x : ℝ => C * (x ^ B.αe) ^ B.b / x ^ B.βe) atTop (𝓝 0) :=
    fun C => by
      have := hμω.const_mul C
      rw [mul_zero] at this
      exact this.congr fun x => by ring
  have hEρt : Tendsto Eρ atTop (𝓝 0) := by
    have := (((tendsto_rpow_atTop_of_neg (neg_lt_zero.2 (inv_pos.2 hp))).const_mul C1).add
      ((B.tendsto_μ_neg B.b_pos).const_mul C3)).add (hmul C2) |>.add (hdiv C4)
    simpa using this
  have hEut : Tendsto Eu atTop (𝓝 0) := by
    have := ((tendsto_rpow_atTop_of_neg (neg_lt_zero.2 (inv_pos.2 hp'))).const_mul C5).add
      (hosc.const_mul C6)
    simpa using this
  have hEwt : Tendsto Ew atTop (𝓝 0) := by
    have := (B.tendsto_wX.const_mul C7).add ((B.tendsto_wX.const_mul C8).mul hosc)
    rw [show (0 : ℝ) = C7 * 0 + C8 * 0 * 0 by ring]
    exact this
  have hERt : Tendsto ER atTop (𝓝 0) := by
    have h1 := hdiv D2
    have h2 := B.tendsto_lamμν.const_mul D3
    have h3 : Tendsto (fun x : ℝ => D4 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h4 := ((B.tendsto_μ_neg B.a_pos).add (B.tendsto_μ_neg B.b_pos)).const_mul D5
    have h5 := (B.tendsto_ωμ_oscX hN).const_mul D6
    have h6 := hmul D7
    have h7 := ((tendsto_const_nhds (x := (1 : ℝ))).add hμω).const_mul D8 |>.mul hosc
    have := ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7)
    simpa [hER, mul_assoc] using this
  -- compose with `λ ∈ ℕ → ∞` and pick `λ`
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have ev := ((((((eventually_le_of_tendsto_zero (hEρt.comp hnat) hTρ0).and
    (eventually_le_of_tendsto_zero (hEut.comp hnat) hTu0)).and
    (eventually_le_of_tendsto_zero (hEwt.comp hnat) hδ)).and
    (eventually_le_of_tendsto_zero (hERt.comp hnat) (half_pos hδ))).and
    (eventually_ne_atTop 0)).and
    ((B.tendsto_μ.comp hnat).eventually_gt_atTop (2 * ((n + 1 : ℕ) : ℝ))))
  obtain ⟨L, ⟨⟨⟨⟨⟨hLρ, hLu⟩, hLw⟩, hLR⟩, hL0⟩, hLμ⟩⟩ := ev.exists
  simp only [Function.comp] at hLρ hLu hLw hLR hLμ
  set Q := B.mkParams L hL0 hLμ with hQ
  have hν : (Q.ν : ℝ) = (L : ℝ) ^ B.γe := B.mkParams_ν L hL0 hLμ
  have hosc' : B.oscErr Q = B.oscX L := B.oscErr_mkParams L hL0 hLμ
  have hlam : (Q.lam : ℝ) = L := rfl
  have hμ : Q.μ = (L : ℝ) ^ B.αe := rfl
  have hom : Q.om = (L : ℝ) ^ B.βe := rfl
  refine ⟨Q, ?_⟩
  have hpr : (ENNReal.ofReal B.p).toReal = B.p := ENNReal.toReal_ofReal hp.le
  have hpr' : (ENNReal.ofReal B.p').toReal = B.p' := ENNReal.toReal_ofReal hp'.le
  have hp1 : 1 ≤ ENNReal.ofReal B.p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal B.one_lt_p.le
  have hp1' : 1 ≤ ENNReal.ofReal B.p' := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal B.one_lt_p'.le
  have hpt1 : 1 ≤ ENNReal.ofReal B.pt := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal B.one_le_pt
  have hϑs := B.ϑ_smooth Q
  have hqs := B.q_smooth Q
  have hws := B.w_smooth Q
  have hwcs := B.wc_smooth Q
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht h => ?_,
    fun t ht h => ?_, fun t ht h => ?_⟩
  · -- (2.3a)
    show (eLpNorm (fun x => B.ρ₁ Q t x - B.ρ₀ t x) (ENNReal.ofReal B.p)
      (vol (Fin (n + 1)))).toReal ≤ _
    rw [hpr]
    have hN0 : 0 ≤ (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal := ENNReal.toReal_nonneg
    by_cases hs : ∀ x j, |B.R₀ t x j| ≤ B.ε
    · rw [B.ρ₁_eq_of_small Q hs]
      simp only [sub_self, eLpNorm_zero', ENNReal.toReal_zero]
      positivity
    push Not at hs
    obtain ⟨x₀, j₀, hx₀⟩ := hs
    have hmt := hm t ht x₀ j₀ hx₀
    have e : (fun x => B.ρ₁ Q t x - B.ρ₀ t x)
        = fun x => ((B.ϑ Q t x + B.ϑc Q t) + B.q Q t x) + B.qc Q t := by
      funext x; simp only [ρ₁]; ring
    rw [e]
    have hc := fun c : ℝ => (continuous_const : Continuous fun _ : Fin (n + 1) → ℝ => c)
    have hcp := fun c : ℝ => (IsPeriodic.const c : IsPeriodic fun _ : Fin (n + 1) → ℝ => c)
    have c0 : Continuous fun x => B.ϑ Q t x := hϑs.continuous_slice t
    have p0 : IsPeriodic fun x => B.ϑ Q t x := hϑs.periodic t
    have h2 := toReal_eLpNorm_add_le' c0 (hc (B.ϑc Q t)) p0 (hcp _) hp1
    have c1 : Continuous fun x => B.ϑ Q t x + B.ϑc Q t := c0.add (hc _)
    have p1 : IsPeriodic fun x => B.ϑ Q t x + B.ϑc Q t := p0.add (hcp _)
    have h1 := toReal_eLpNorm_add_le' c1 (hqs.continuous_slice t) p1 (hqs.periodic t) hp1
    have c2 : Continuous fun x => B.ϑ Q t x + B.ϑc Q t + B.q Q t x :=
      c1.add (hqs.continuous_slice t)
    have p2 : IsPeriodic fun x => B.ϑ Q t x + B.ϑc Q t + B.q Q t x := p1.add (hqs.periodic t)
    have h3 := toReal_eLpNorm_add_le' c2 (hc (B.qc Q t)) p2 (hcp _) hp1
    rw [toReal_eLpNorm_const' _ (by positivity)] at h2 h3
    have b1 := hϑ Q t ht
    have b2 := hq Q t ht
    have b3 := hϑc Q t ht
    have b4 := hqc Q t ht
    have hmono : m ^ B.p⁻¹ ≤ (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ B.p⁻¹ :=
      Real.rpow_le_rpow hm0.le hmt (inv_nonneg.2 hp.le)
    have hTle : Tρ ≤ Mconst B.P n / 2 * B.η *
        (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ B.p⁻¹ := by
      rw [hTρ]; gcongr
    have hLρ' : C1 * (Q.lam : ℝ) ^ (-B.p⁻¹) + C3 * Q.μ ^ (-B.b) + C2 * Q.μ ^ B.b / Q.om
        + C4 / Q.om ≤ Tρ := hLρ
    have hsplit : Mconst B.P n * B.η * (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ B.p⁻¹
        = Mconst B.P n / 2 * B.η * (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ B.p⁻¹
          + Mconst B.P n / 2 * B.η * (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ B.p⁻¹ := by
      ring
    rw [hsplit]
    linarith
  · -- (2.3b)
    show (eLpNorm (fun x => B.u₁ Q t x - B.u₀ t x) (ENNReal.ofReal B.p')
      (vol (Fin (n + 1)))).toReal ≤ _
    rw [hpr']
    by_cases hs : ∀ x j, |B.R₀ t x j| ≤ B.ε
    · rw [B.u₁_eq_of_small Q hs]
      simp only [sub_self, eLpNorm_zero', ENNReal.toReal_zero]
      have hη' := inv_pos.2 hη
      have : 0 ≤ (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal := ENNReal.toReal_nonneg
      positivity
    push Not at hs
    obtain ⟨x₀, j₀, hx₀⟩ := hs
    have hmt := hm t ht x₀ j₀ hx₀
    have e : (fun x => B.u₁ Q t x - B.u₀ t x) = fun x => B.w Q t x + B.wc Q t x := by
      funext x; simp only [u₁]; abel
    rw [e]
    have h1 := toReal_eLpNorm_add_le' (hws.continuous_slice t) (hwcs.continuous_slice t)
      (hws.periodic t) (hwcs.periodic t) hp1'
    have b1 := hw Q t ht
    have b2 := hwc Q t ht
    rw [hosc'] at b2
    have hmono : m ^ B.p'⁻¹ ≤ (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ B.p'⁻¹ :=
      Real.rpow_le_rpow hm0.le hmt (inv_nonneg.2 hp'.le)
    have hTle : Tu ≤ Mconst B.P n / 2 * B.η⁻¹ *
        (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ B.p'⁻¹ := by
      rw [hTu]; have := inv_pos.2 hη; gcongr
    have hLu' : C5 * (Q.lam : ℝ) ^ (-B.p'⁻¹) + C6 * B.oscX L ≤ Tu := hLu
    have hsplit : Mconst B.P n * B.η⁻¹ * (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ B.p'⁻¹
        = Mconst B.P n / 2 * B.η⁻¹ * (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ B.p'⁻¹
          + Mconst B.P n / 2 * B.η⁻¹ * (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ B.p'⁻¹ := by
      ring
    rw [hsplit]
    linarith
  · -- (2.3c)
    show w1pNorm (ENNReal.ofReal B.pt) (fun x => B.u₁ Q t x - B.u₀ t x) ≤ B.δ
    have e : (fun x => B.u₁ Q t x - B.u₀ t x) = fun x => B.w Q t x + B.wc Q t x := by
      funext x; simp only [u₁]; abel
    rw [e]
    have h1 := w1pNorm_add_le hpt1 ((hws.contDiff_slice t).of_le (by exact_mod_cast le_top))
      ((hwcs.contDiff_slice t).of_le (by exact_mod_cast le_top)) (hws.periodic t) (hwcs.periodic t)
    have b1 := hww Q t ht
    have b2 := hwcw Q t ht
    rw [hosc', hν] at b2
    rw [hν] at b1
    have hLw' : C7 * (((Q.lam : ℝ) * Q.μ + (L : ℝ) ^ B.γe) / Q.μ ^ (1 + B.ϵ))
        + C8 * (((Q.lam : ℝ) * Q.μ + (L : ℝ) ^ B.γe) / Q.μ ^ (1 + B.ϵ)) * B.oscX L ≤ B.δ := hLw
    have e1 : C7 * ((Q.lam : ℝ) * Q.μ + (L : ℝ) ^ B.γe) / Q.μ ^ (1 + B.ϵ)
        = C7 * (((Q.lam : ℝ) * Q.μ + (L : ℝ) ^ B.γe) / Q.μ ^ (1 + B.ϵ)) := by ring
    have e2 : C8 * ((Q.lam : ℝ) * Q.μ + (L : ℝ) ^ B.γe) / Q.μ ^ (1 + B.ϵ) * B.oscX L
        = C8 * (((Q.lam : ℝ) * Q.μ + (L : ℝ) ^ B.γe) / Q.μ ^ (1 + B.ϵ)) * B.oscX L := by ring
    rw [e1] at b1; rw [e2] at b2
    linarith
  · -- (2.3d)
    show (eLpNorm (B.R₁ Q t) 1 (vol (Fin (n + 1)))).toReal ≤ B.δ
    have hRχs := B.Rχ_smooth
    have h1s := B.Rtime₁_smooth Q
    have h2s := B.Rquadr₁_smooth Q
    have h3s := B.Rquadr₂_smooth Q
    have h4s := B.Rlin_smooth Q
    have h5s := B.Rtime₂_smooth Q
    have h6s := B.Rq_smooth Q
    have h7s := B.Rcorr_smooth Q
    have e : B.R₁ Q t = -(fun x => ((((((B.Rχ t x + B.Rtime₁ Q t x) + B.Rquadr₁ Q t x)
        + B.Rquadr₂ Q t x) + B.Rlin Q t x) + B.Rtime₂ Q t x) + B.Rq Q t x) + B.Rcorr Q t x) := by
      funext x; rfl
    rw [e, eLpNorm_neg]
    have c0 : Continuous fun x => B.Rχ t x := hRχs.continuous_slice t
    have p0 : IsPeriodic fun x => B.Rχ t x := hRχs.periodic t
    have k1 := toReal_eLpNorm_add_le' c0 (h1s.continuous_slice t) p0 (h1s.periodic t) le_rfl
    have c1 : Continuous fun x => B.Rχ t x + B.Rtime₁ Q t x := c0.add (h1s.continuous_slice t)
    have p1 : IsPeriodic fun x => B.Rχ t x + B.Rtime₁ Q t x := p0.add (h1s.periodic t)
    have k2 := toReal_eLpNorm_add_le' c1 (h2s.continuous_slice t) p1 (h2s.periodic t) le_rfl
    have c2 : Continuous fun x => B.Rχ t x + B.Rtime₁ Q t x + B.Rquadr₁ Q t x :=
      c1.add (h2s.continuous_slice t)
    have p2 : IsPeriodic fun x => B.Rχ t x + B.Rtime₁ Q t x + B.Rquadr₁ Q t x :=
      p1.add (h2s.periodic t)
    have k3 := toReal_eLpNorm_add_le' c2 (h3s.continuous_slice t) p2 (h3s.periodic t) le_rfl
    have c3 : Continuous fun x => B.Rχ t x + B.Rtime₁ Q t x + B.Rquadr₁ Q t x
        + B.Rquadr₂ Q t x := c2.add (h3s.continuous_slice t)
    have p3 : IsPeriodic fun x => B.Rχ t x + B.Rtime₁ Q t x + B.Rquadr₁ Q t x
        + B.Rquadr₂ Q t x := p2.add (h3s.periodic t)
    have k4 := toReal_eLpNorm_add_le' c3 (h4s.continuous_slice t) p3 (h4s.periodic t) le_rfl
    have c4 : Continuous fun x => B.Rχ t x + B.Rtime₁ Q t x + B.Rquadr₁ Q t x
        + B.Rquadr₂ Q t x + B.Rlin Q t x := c3.add (h4s.continuous_slice t)
    have p4 : IsPeriodic fun x => B.Rχ t x + B.Rtime₁ Q t x + B.Rquadr₁ Q t x
        + B.Rquadr₂ Q t x + B.Rlin Q t x := p3.add (h4s.periodic t)
    have k5 := toReal_eLpNorm_add_le' c4 (h5s.continuous_slice t) p4 (h5s.periodic t) le_rfl
    have c5 : Continuous fun x => B.Rχ t x + B.Rtime₁ Q t x + B.Rquadr₁ Q t x
        + B.Rquadr₂ Q t x + B.Rlin Q t x + B.Rtime₂ Q t x := c4.add (h5s.continuous_slice t)
    have p5 : IsPeriodic fun x => B.Rχ t x + B.Rtime₁ Q t x + B.Rquadr₁ Q t x
        + B.Rquadr₂ Q t x + B.Rlin Q t x + B.Rtime₂ Q t x := p4.add (h5s.periodic t)
    have k6 := toReal_eLpNorm_add_le' c5 (h6s.continuous_slice t) p5 (h6s.periodic t) le_rfl
    have c6 : Continuous fun x => B.Rχ t x + B.Rtime₁ Q t x + B.Rquadr₁ Q t x
        + B.Rquadr₂ Q t x + B.Rlin Q t x + B.Rtime₂ Q t x + B.Rq Q t x :=
      c5.add (h6s.continuous_slice t)
    have p6 : IsPeriodic fun x => B.Rχ t x + B.Rtime₁ Q t x + B.Rquadr₁ Q t x
        + B.Rquadr₂ Q t x + B.Rlin Q t x + B.Rtime₂ Q t x + B.Rq Q t x :=
      p5.add (h6s.periodic t)
    have k7 := toReal_eLpNorm_add_le' c6 (h7s.continuous_slice t) p6 (h7s.periodic t) le_rfl
    have b0 := B.Rχ_bound t
    have b1 := hR2 Q t ht
    have b2 := hR3 Q t ht
    have b3 := hR4 Q t ht
    have b4 := hR5 Q t ht
    have b5 := hR6 Q t ht
    have b6 := hR7 Q t ht
    have b7 := hR8 Q t ht
    rw [hν] at b2
    rw [hosc'] at b5 b7
    have hLR' : D2 / Q.om + D3 * ((Q.lam : ℝ) * Q.μ / (L : ℝ) ^ B.γe) + D4 / Q.lam
        + D5 * (Q.μ ^ (-B.a) + Q.μ ^ (-B.b)) + D6 * (Q.om / Q.μ ^ B.b) * B.oscX L
        + D7 * Q.μ ^ B.b / Q.om + D8 * (1 + Q.μ ^ B.b / Q.om) * B.oscX L ≤ B.δ / 2 := hLR
    linarith
  · -- `ρ₁ = ρ₀` where `R₀ = 0`
    exact B.ρ₁_eq_of_small Q (B.small_of_R₀_eq_zero h)
  · exact B.u₁_eq_of_small Q (B.small_of_R₀_eq_zero h)
  · exact B.R₁_eq Q h

end Base

/-- **Proposition 2.1** for `p ∈ (1, ∞)`, with `M = Mconst P n` for a fixed profile `P`. -/
theorem mainProposition (n : ℕ) : MainProposition n := by
  obtain ⟨P⟩ := Profile.exists_profile
  refine ⟨Mconst P n, Mconst_pos P n,
    fun p p' pt hp hpp' hpt h12 η δ hη hδ s₀ => ?_⟩
  have hn : 1 ≤ n := by
    by_contra h0
    have h0 : n = 0 := by omega
    subst h0
    have h1 : 1 / p < 1 := (div_lt_one (by linarith)).2 hp
    have h2 : 1 / pt ≤ 1 := (div_le_one (by linarith)).2 hpt
    norm_num at h12
    rw [one_div] at h1 h2
    linarith
  let B₀ : Base n := ⟨hn, p, p', pt, hp, hpp', hpt, h12, η, δ, hη, hδ, P, 0, s₀⟩
  obtain ⟨N, hN⟩ := B₀.exists_NGood_order
  let B : Base n := ⟨hn, p, p', pt, hp, hpp', hpt, h12, η, δ, hη, hδ, P, N, s₀⟩
  have hNG : B.NGood := hN
  obtain ⟨Q, hQ⟩ := B.exists_stepEstimates hNG
  exact ⟨_, hQ⟩

end ConvexIntegration.ModenaSattig
