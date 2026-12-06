import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2018.PerturbationDiv

/-!
# The new defect field `R₁` (Section 5.1 of Modena–Székelyhidi)

With `qⱼ = ψ² ζ(R₀,ⱼ)² R₀,ⱼ` and `θwⱼ = μ^{a+b} pipe²` (so that `Θ^j_μ W^j_μ = θwⱼ eⱼ`), the key
algebraic identity (Proposition 4.1(c) plus `spow · apow = ζ² r`) is

  `ϑ w = Σⱼ qⱼ θwⱼ(λ·) eⱼ`   (`Setup.ϑ_smul_w`),

hence `ϑ w − R₀ = Σⱼ qⱼ (θwⱼ(λ·) − 1) eⱼ + R_χ + R_ψ` (`Setup.ϑ_smul_w_sub_R₀`) with
`R_χ = ψ² Σⱼ (ζ(R₀,ⱼ)² − 1) R₀,ⱼ eⱼ` and `R_ψ = (ψ² − 1) R₀`. The new defect field is

  `−R₁ = R_quadr + R_χ + R_ψ + R_linear + R_corr`

with `R_quadr = Σⱼ bilinearAntidiv (∂ⱼ qⱼ) (θwⱼ(λ·) − 1)`,
`R_linear = antidiv (∂ₜϑ + ϑ_c') + ϑ u₀ + ρ₀ w` and
`R_corr = ρ₀ w_c + ϑ_c u₀ + ϑ w_c + ϑ_c w + ϑ_c w_c`. This file defines these objects and proves
that they are smooth periodic in space-time; the continuity-defect equation is proved in
`DefectEquation.lean`.
-/

open MeasureTheory Set Torus Filter
open scoped ContDiff

namespace ConvexIntegration.ModenaSzekelyhidi.Setup

variable {n : ℕ} (S : Setup n)

/-! ### The coefficients `qⱼ` and the profiles `θwⱼ` -/

/-- `qⱼ(t,x) = ψ(t)² ζ(R₀,ⱼ)² R₀,ⱼ(t,x)`. -/
noncomputable def q (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  S.ψ.ψ t ^ 2 * coeffCutoff S.ε_pos (S.R₀ t x j) ^ 2 * S.R₀ t x j

/-- `θwⱼ = μ^a μ^b pipe²`, the scalar profile of `Θ^j_μ W^j_μ = θwⱼ eⱼ`. -/
noncomputable def θw (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ :=
  S.μ ^ S.a * S.μ ^ S.b * pipe S.P S.μ j x ^ 2

theorem θw_eq_mikadoQuad (j : Fin (n + 1)) : S.θw j = mikadoQuad S.P S.a S.b S.μ j := rfl

theorem density_smul_field_eq (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    mikadoDensity S.P S.a S.μ j x • mikadoField S.P S.b S.μ j x = S.θw j x • unitVec j :=
  mikadoDensity_smul_mikadoField S.P j x

theorem Θlam_smul_Wlam (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    S.Θlam j x • S.Wlam j x = S.θw j ((S.lam : ℝ) • x) • unitVec j :=
  S.density_smul_field_eq j _

theorem Θlam_mul_Wlam_apply_of_ne {j k : Fin (n + 1)} (hjk : j ≠ k) (x : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : S.Θlam j x * S.Wlam k x i = 0 :=
  mikadoDensity_mul_mikadoField_eq_zero S.P S.three_le_d S.μ_gt S.a S.b hjk _ i

theorem cΘ_mul_cW (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) :
    S.cΘ j t x * S.cW j t x = S.q j t x := by
  unfold cΘ cW q
  have := spow_mul_apow S.ε_pos S.conj (S.R₀ t x j)
  calc S.ψ.ψ t * spow (1 / S.p) S.ε_pos (S.R₀ t x j)
        * (S.ψ.ψ t * apow (1 / S.p') S.ε_pos (S.R₀ t x j))
      = S.ψ.ψ t ^ 2 * (spow (1 / S.p) S.ε_pos (S.R₀ t x j)
          * apow (1 / S.p') S.ε_pos (S.R₀ t x j)) := by ring
    _ = S.ψ.ψ t ^ 2 * coeffCutoff S.ε_pos (S.R₀ t x j) ^ 2 * S.R₀ t x j := by rw [this]; ring

/-- **The quadratic identity** `ϑ w = Σⱼ qⱼ θwⱼ(λ·) eⱼ`. -/
theorem ϑ_smul_w (t : ℝ) (x : Fin (n + 1) → ℝ) :
    S.ϑ t x • S.w t x = ∑ j, S.q j t x • (S.θw j ((S.lam : ℝ) • x) • unitVec j) := by
  unfold ϑ w
  rw [smul_smul, mul_right_comm, mul_inv_cancel₀ S.η_pos.ne', one_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum, Finset.sum_eq_single j]
  · rw [smul_smul, show S.cΘ j t x * S.Θlam j x * S.cW j t x
      = (S.cΘ j t x * S.cW j t x) * S.Θlam j x by ring, ← smul_smul, S.Θlam_smul_Wlam,
      S.cΘ_mul_cW]
  · intro k _ hkj
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [show S.cΘ j t x * S.Θlam j x * (S.cW k t x * S.Wlam k x i)
      = S.cΘ j t x * S.cW k t x * (S.Θlam j x * S.Wlam k x i) by ring,
      S.Θlam_mul_Wlam_apply_of_ne (Ne.symm hkj) x i, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

/-! ### The pieces of the new defect field -/

/-- `R_χ = ψ² Σⱼ (ζ(R₀,ⱼ)² − 1) R₀,ⱼ eⱼ`. -/
noncomputable def Rχ (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  S.ψ.ψ t ^ 2 • ∑ j, ((coeffCutoff S.ε_pos (S.R₀ t x j) ^ 2 - 1) * S.R₀ t x j) • unitVec j

/-- `R_ψ = (ψ² − 1) R₀`. -/
noncomputable def Rψ (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  (S.ψ.ψ t ^ 2 - 1) • S.R₀ t x

/-- `R_quadr = Σⱼ bilinearAntidiv (∂ⱼ qⱼ) (θwⱼ(λ·) − 1)`. -/
noncomputable def Rquadr (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  ∑ j, bilinearAntidiv (pd j (S.q j t)) (fun y => S.θw j ((S.lam : ℝ) • y) - 1) x

/-- `R_linear = antidiv (∂ₜϑ + ϑ_c') + ϑ u₀ + ρ₀ w`. -/
noncomputable def Rlinear (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  antidiv (fun y => dt S.ϑ t y + deriv S.ϑc t) x + S.ϑ t x • S.u₀ t x + S.ρ₀ t x • S.w t x

/-- `R_corr = ρ₀ w_c + ϑ_c u₀ + ϑ w_c + ϑ_c w + ϑ_c w_c`. -/
noncomputable def Rcorr (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  S.ρ₀ t x • S.wc t x + S.ϑc t • S.u₀ t x + S.ϑ t x • S.wc t x + S.ϑc t • S.w t x
    + S.ϑc t • S.wc t x

/-- `−R₁ = R_quadr + R_χ + R_ψ + R_linear + R_corr`. -/
noncomputable def R₁ (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  -(S.Rquadr t x + S.Rχ t x + S.Rψ t x + S.Rlinear t x + S.Rcorr t x)

/-- **Decomposition of `ϑ w − R₀`**. -/
theorem ϑ_smul_w_sub_R₀ (t : ℝ) (x : Fin (n + 1) → ℝ) :
    S.ϑ t x • S.w t x - S.R₀ t x
      = ∑ j, S.q j t x • ((S.θw j ((S.lam : ℝ) • x) - 1) • unitVec j) + S.Rχ t x + S.Rψ t x := by
  rw [S.ϑ_smul_w]
  funext i
  simp only [Rχ, Rψ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, unitVec_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  unfold q
  ring

/-! ### Smoothness -/

theorem q_smooth (j : Fin (n + 1)) : IsSmoothPeriodic (S.q j) := by
  have h1 : IsSmoothPeriodic fun t (_ : Fin (n + 1) → ℝ) => S.ψ.ψ t ^ 2 :=
    IsSmoothPeriodic.ofTime (S.ψ.smooth.pow 2)
  have h2 : IsSmoothPeriodic fun t x => coeffCutoff S.ε_pos (S.R₀ t x j) ^ 2 :=
    { contDiff := ((coeffCutoff.contDiff S.ε_pos).comp (S.R₀_apply_smooth j).contDiff).pow 2
      periodic := fun t => ((S.R₀_apply_smooth j).periodic t).comp'
        (fun r => coeffCutoff S.ε_pos r ^ 2) }
  exact (h1.mul h2).mul (S.R₀_apply_smooth j)

theorem θw_contDiff (j : Fin (n + 1)) : ContDiff ℝ ∞ (S.θw j) :=
  contDiff_mikadoQuad S.P S.two_le_μ j

theorem θw_periodic (j : Fin (n + 1)) : IsPeriodic (S.θw j) := isPeriodic_mikadoQuad S.P j

theorem θwlam_sub_one_contDiff (j : Fin (n + 1)) :
    ContDiff ℝ ∞ fun y => S.θw j ((S.lam : ℝ) • y) - 1 :=
  ((S.θw_contDiff j).comp (contDiff_const_smul _)).sub contDiff_const

theorem θwlam_sub_one_periodic (j : Fin (n + 1)) :
    IsPeriodic fun y => S.θw j ((S.lam : ℝ) • y) - 1 := fun m x => by
  have h := ((S.θw_periodic j).nsmul S.lam) m x
  beta_reduce at h ⊢
  rw [h]

theorem Rχ_smooth : IsSmoothPeriodic S.Rχ := by
  have h1 : IsSmoothPeriodic fun t (_ : Fin (n + 1) → ℝ) => S.ψ.ψ t ^ 2 :=
    IsSmoothPeriodic.ofTime (S.ψ.smooth.pow 2)
  refine h1.smul (IsSmoothPeriodic.sum Finset.univ fun j _ => ?_)
  have h2 : IsSmoothPeriodic fun t x => (coeffCutoff S.ε_pos (S.R₀ t x j) ^ 2 - 1) * S.R₀ t x j :=
    { contDiff := ((((coeffCutoff.contDiff S.ε_pos).comp (S.R₀_apply_smooth j).contDiff).pow 2).sub
        contDiff_const).mul (S.R₀_apply_smooth j).contDiff
      periodic := fun t m x => by
        have h := (S.R₀_apply_smooth j).periodic t m x
        beta_reduce at h ⊢
        rw [h] }
  exact h2.smul (IsSmoothPeriodic.const (unitVec j))

theorem Rψ_smooth : IsSmoothPeriodic S.Rψ :=
  (IsSmoothPeriodic.ofTime (S.ψ.smooth.pow 2 |>.sub contDiff_const)).smul S.sol.R_smooth

theorem Rquadr_smooth : IsSmoothPeriodic S.Rquadr := by
  refine IsSmoothPeriodic.sum Finset.univ fun j _ => ?_
  exact
    { contDiff := contDiff_bilinearAntidiv_param (F := fun t => pd j (S.q j t))
        (H := fun _ y => S.θw j ((S.lam : ℝ) • y) - 1) ((S.q_smooth j).pd j).contDiff
        ((S.θwlam_sub_one_contDiff j).comp contDiff_snd)
      periodic := fun t => (((S.q_smooth j).periodic t).pd j).bilinearAntidiv
        ((contDiff_pd_smooth ((S.q_smooth j).contDiff_slice t) j).of_le
          (by exact_mod_cast le_top))
        (S.θwlam_sub_one_periodic j) (S.θwlam_sub_one_contDiff j).continuous }

theorem deriv_ϑc_contDiff : ContDiff ℝ ∞ (deriv S.ϑc) := by
  have h : ContDiff ℝ (∞ + 1) S.ϑc := by simpa using S.ϑc_contDiff
  exact h.deriv'

theorem Rlinear_smooth : IsSmoothPeriodic S.Rlinear := by
  have hH : IsSmoothPeriodic fun t y => dt S.ϑ t y + deriv S.ϑc t :=
    S.ϑ_smooth.dt.add (IsSmoothPeriodic.ofTime S.deriv_ϑc_contDiff)
  have h1 : IsSmoothPeriodic fun t x => antidiv (fun y => dt S.ϑ t y + deriv S.ϑc t) x :=
    { contDiff := contDiff_antidiv_param (H := fun t y => dt S.ϑ t y + deriv S.ϑc t) hH.contDiff
      periodic := fun t => (hH.periodic t).antidiv (hH.continuous_slice t) }
  exact (h1.add (S.ϑ_smooth.smul S.sol.u_smooth)).add (S.sol.ρ_smooth.smul S.w_smooth)

theorem Rcorr_smooth : IsSmoothPeriodic S.Rcorr :=
  ((((S.sol.ρ_smooth.smul S.wc_smooth).add (S.ϑc_smooth.smul S.sol.u_smooth)).add
    (S.ϑ_smooth.smul S.wc_smooth)).add (S.ϑc_smooth.smul S.w_smooth)).add
    (S.ϑc_smooth.smul S.wc_smooth)

theorem R₁_smooth : IsSmoothPeriodic S.R₁ :=
  ((((S.Rquadr_smooth.add S.Rχ_smooth).add S.Rψ_smooth).add S.Rlinear_smooth).add
    S.Rcorr_smooth).neg

end ConvexIntegration.ModenaSzekelyhidi.Setup
