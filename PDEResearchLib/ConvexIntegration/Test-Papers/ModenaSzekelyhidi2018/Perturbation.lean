import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.Cutoffs
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.MikadoDerivatives
import PDEResearchLib.ConvexIntegration.Library.Operators.AntidivergenceParam
import PDEResearchLib.ConvexIntegration.Library.Operators.BilinearAntidivergenceBounds
import PDEResearchLib.ConvexIntegration.Library.Transport.WeakSolution
import PDEResearchLib.ConvexIntegration.Library.Transport.SmoothFamilies

/-!
# The perturbations `ϑ, ϑ_c, w, w_c` (Section 4.2 of Modena–Székelyhidi)

All data of one step of the scheme are packaged in `Setup n` (the dimension is `d = n + 1 ≥ 3`):
exponents `p, p'` with `1/p + 1/p' = 1`, parameters `η, δ, σ`, a time cutoff `ψ`, a profile `P`,
a smooth solution `(ρ₀, u₀, R₀)` of the continuity-defect equation, the oscillation `λ ∈ ℕ` and the
concentration `μ > 2d`. With `a = (d−1)/p`, `b = (d−1)/p'` and `ε = δ/(4d)`, the perturbations are

  `ϑ(t,x) = η Σⱼ ψ(t) spow(1/p)(R₀,ⱼ(t,x)) Θ^j_μ(λx)`,   `ϑ_c(t) = −∫_𝕋 ϑ(t,·)`,
  `w(t,x) = η⁻¹ Σⱼ ψ(t) apow(1/p')(R₀,ⱼ(t,x)) W^j_μ(λx)`,
  `w_c(t,x) = −η⁻¹ Σⱼ bilinearAntidiv (∂ⱼ cWⱼ(t,·)) ((W^j_μ)ⱼ(λ·)) (x)`,

and `ρ₁ = ρ₀ + ϑ + ϑ_c`, `u₁ = u₀ + w + w_c`. This file proves that all of them are smooth periodic
in space-time (`Setup.ρ₁_smooth`, `Setup.u₁_smooth`) and vanish outside the time window
`(σ/2, 1 − σ/2)` (`Setup.ρ₁_eq_of_ψ_eq_zero`, `Setup.u₁_eq_of_ψ_eq_zero`). The divergence-free
property of `u₁` is proved in `PerturbationDiv.lean`.
-/

open MeasureTheory Set Torus Filter
open scoped ContDiff ENNReal

namespace Torus

variable {d : ℕ}

end Torus

namespace ConvexIntegration

/-! ### Smoothness of `t ↦ ∫_𝕋 F(t, x) dx` -/

namespace IsSmoothPeriodic

variable {ι : Type*} [Fintype ι]

end IsSmoothPeriodic

namespace ModenaSzekelyhidi

/-- All the data of one step of the convex-integration scheme in dimension `d = n + 1 ≥ 3`. -/
structure Setup (n : ℕ) where
  two_le_n : 2 ≤ n
  /-- the exponent `p ∈ (1, ∞)` -/
  p : ℝ
  /-- the conjugate exponent `p'` -/
  p' : ℝ
  one_lt_p : 1 < p
  conj : 1 / p + 1 / p' = 1
  η : ℝ
  δ : ℝ
  σ : ℝ
  η_pos : 0 < η
  δ_pos : 0 < δ
  σ_pos : 0 < σ
  σ_lt : σ < 1 / 2
  /-- the time cutoff `ψ` -/
  ψ : TimeCutoff σ
  /-- the one-dimensional profile of the Mikado flows -/
  P : Profile
  ρ₀ : ℝ → (Fin (n + 1) → ℝ) → ℝ
  u₀ : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ
  R₀ : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ
  sol : IsClassicalDefectSolution ρ₀ u₀ R₀
  /-- the oscillation parameter `λ` -/
  lam : ℕ
  lam_ne : lam ≠ 0
  /-- the concentration parameter `μ > 2d` -/
  μ : ℝ
  μ_gt : 2 * ((n + 1 : ℕ) : ℝ) < μ

namespace Setup

variable {n : ℕ} (S : Setup n)

/-! ### Derived parameters -/

/-- `ε = δ / (4d)`. -/
noncomputable def ε : ℝ := S.δ / (4 * ((n + 1 : ℕ) : ℝ))

theorem ε_pos : 0 < S.ε := by
  unfold ε
  have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
  exact div_pos S.δ_pos (by linarith)

/-- `a = (d − 1)/p`. -/
noncomputable def a : ℝ := (((n + 1 : ℕ) : ℝ) - 1) / S.p

/-- `b = (d − 1)/p'`. -/
noncomputable def b : ℝ := (((n + 1 : ℕ) : ℝ) - 1) / S.p'

theorem a_add_b : S.a + S.b = ((n + 1 : ℕ) : ℝ) - 1 := by
  unfold a b
  calc (((n + 1 : ℕ) : ℝ) - 1) / S.p + (((n + 1 : ℕ) : ℝ) - 1) / S.p'
      = (((n + 1 : ℕ) : ℝ) - 1) * (1 / S.p + 1 / S.p') := by ring
    _ = ((n + 1 : ℕ) : ℝ) - 1 := by rw [S.conj, mul_one]

theorem p_pos : 0 < S.p := by linarith [S.one_lt_p]

theorem p'_pos : 0 < S.p' := by
  have h := S.conj
  have hp : 0 < 1 / S.p := one_div_pos.2 S.p_pos
  have : 0 < 1 / S.p' := by linarith [show 1 / S.p < 1 from (div_lt_one S.p_pos).2 S.one_lt_p]
  exact one_div_pos.1 this

theorem one_le_d (_ : Setup n) : 1 ≤ n + 1 := Nat.succ_pos n

theorem two_le_d (S : Setup n) : 2 ≤ n + 1 := by have := S.two_le_n; omega

theorem three_le_d (S : Setup n) : 3 ≤ n + 1 := by have := S.two_le_n; omega

theorem two_le_μ : 2 ≤ S.μ := by
  have h := S.μ_gt
  have : (2 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast S.one_le_d
    linarith
  linarith

theorem μ_pos : 0 < S.μ := by linarith [S.two_le_μ]

theorem lam_pos : (0 : ℝ) < S.lam := by exact_mod_cast Nat.pos_of_ne_zero S.lam_ne

/-! ### The coefficients and the oscillating building blocks -/

/-- `cΘⱼ(t,x) = ψ(t) · spow(1/p)(R₀,ⱼ(t,x))`. -/
noncomputable def cΘ (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  S.ψ.ψ t * spow (1 / S.p) S.ε_pos (S.R₀ t x j)

/-- `cWⱼ(t,x) = ψ(t) · apow(1/p')(R₀,ⱼ(t,x))`. -/
noncomputable def cW (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  S.ψ.ψ t * apow (1 / S.p') S.ε_pos (S.R₀ t x j)

/-- `Θ^j_μ(λ x)`. -/
noncomputable def Θlam (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ :=
  mikadoDensity S.P S.a S.μ j ((S.lam : ℝ) • x)

/-- `W^j_μ(λ x)`. -/
noncomputable def Wlam (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  mikadoField S.P S.b S.μ j ((S.lam : ℝ) • x)

/-- The scalar profile `(W^j_μ)ⱼ = μ^b pipe` of the Mikado field. -/
noncomputable def gW (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ :=
  S.μ ^ S.b * pipe S.P S.μ j x

theorem Wlam_eq (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    S.Wlam j x = S.gW j ((S.lam : ℝ) • x) • unitVec j := rfl

/-! ### The perturbations -/

/-- `ϑ(t,x) = η Σⱼ cΘⱼ(t,x) Θ^j_μ(λx)`. -/
noncomputable def ϑ (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  S.η * ∑ j, S.cΘ j t x * S.Θlam j x

/-- `ϑ_c(t) = −∫_𝕋 ϑ(t, x) dx`. -/
noncomputable def ϑc (t : ℝ) : ℝ := -∫ x, S.ϑ t x ∂(vol (Fin (n + 1)))

/-- `w(t,x) = η⁻¹ Σⱼ cWⱼ(t,x) W^j_μ(λx)`. -/
noncomputable def w (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  S.η⁻¹ • ∑ j, S.cW j t x • S.Wlam j x

/-- `w_c(t,x) = −η⁻¹ Σⱼ bilinearAntidiv (∂ⱼ cWⱼ(t,·)) ((W^j_μ)ⱼ(λ·)) x`. -/
noncomputable def wc (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  -(S.η⁻¹) • ∑ j, bilinearAntidiv (pd j (S.cW j t)) (fun y => S.gW j ((S.lam : ℝ) • y)) x

/-- `ρ₁ = ρ₀ + ϑ + ϑ_c`. -/
noncomputable def ρ₁ (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ := S.ρ₀ t x + S.ϑ t x + S.ϑc t

/-- `u₁ = u₀ + w + w_c`. -/
noncomputable def u₁ (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  S.u₀ t x + S.w t x + S.wc t x

/-! ### Smoothness -/

theorem ψ_smoothPeriodic : IsSmoothPeriodic fun t (_ : Fin (n + 1) → ℝ) => S.ψ.ψ t :=
  IsSmoothPeriodic.ofTime S.ψ.smooth

theorem R₀_apply_smooth (j : Fin (n + 1)) : IsSmoothPeriodic fun t x => S.R₀ t x j :=
  S.sol.R_smooth.apply j

theorem cΘ_smooth (j : Fin (n + 1)) : IsSmoothPeriodic (S.cΘ j) := by
  have h : IsSmoothPeriodic fun t x => spow (1 / S.p) S.ε_pos (S.R₀ t x j) :=
    { contDiff := (contDiff_spow S.ε_pos (1 / S.p)).comp (S.R₀_apply_smooth j).contDiff
      periodic := fun t => ((S.R₀_apply_smooth j).periodic t).comp' _ }
  exact S.ψ_smoothPeriodic.mul h

theorem cW_smooth (j : Fin (n + 1)) : IsSmoothPeriodic (S.cW j) := by
  have h : IsSmoothPeriodic fun t x => apow (1 / S.p') S.ε_pos (S.R₀ t x j) :=
    { contDiff := (contDiff_apow S.ε_pos (1 / S.p')).comp (S.R₀_apply_smooth j).contDiff
      periodic := fun t => ((S.R₀_apply_smooth j).periodic t).comp' _ }
  exact S.ψ_smoothPeriodic.mul h

theorem Θlam_contDiff (j : Fin (n + 1)) : ContDiff ℝ ∞ (S.Θlam j) :=
  (contDiff_mikadoDensity S.P S.two_le_μ S.a j).comp (contDiff_const_smul _)

theorem Θlam_periodic (j : Fin (n + 1)) : IsPeriodic (S.Θlam j) :=
  (IsPeriodic.mikadoDensity S.P S.a S.μ j).nsmul S.lam

theorem Θlam_smooth (j : Fin (n + 1)) : IsSmoothPeriodic fun (_ : ℝ) x => S.Θlam j x :=
  IsSmoothPeriodic.ofSpace (S.Θlam_contDiff j) (S.Θlam_periodic j)

theorem Wlam_contDiff (j : Fin (n + 1)) : ContDiff ℝ ∞ (S.Wlam j) :=
  (contDiff_mikadoField S.P S.two_le_μ S.b j).comp (contDiff_const_smul _)

theorem Wlam_periodic (j : Fin (n + 1)) : IsPeriodic (S.Wlam j) :=
  (IsPeriodic.mikadoField S.P S.b S.μ j).nsmul S.lam

theorem Wlam_smooth (j : Fin (n + 1)) : IsSmoothPeriodic fun (_ : ℝ) x => S.Wlam j x :=
  IsSmoothPeriodic.ofSpace (S.Wlam_contDiff j) (S.Wlam_periodic j)

theorem gW_contDiff (j : Fin (n + 1)) : ContDiff ℝ ∞ (S.gW j) :=
  (contDiff_pipe S.P S.two_le_μ j).const_smul (S.μ ^ S.b)

theorem gW_periodic (j : Fin (n + 1)) : IsPeriodic (S.gW j) :=
  (IsPeriodic.pipe S.P S.μ j).smul (S.μ ^ S.b)

theorem gWlam_contDiff (j : Fin (n + 1)) : ContDiff ℝ ∞ fun y => S.gW j ((S.lam : ℝ) • y) :=
  (S.gW_contDiff j).comp (contDiff_const_smul _)

theorem gWlam_periodic (j : Fin (n + 1)) : IsPeriodic fun y => S.gW j ((S.lam : ℝ) • y) :=
  (S.gW_periodic j).nsmul S.lam

theorem ϑ_smooth : IsSmoothPeriodic S.ϑ :=
  IsSmoothPeriodic.const_smul S.η (IsSmoothPeriodic.sum Finset.univ fun j _ =>
    (S.cΘ_smooth j).mul (S.Θlam_smooth j))

theorem ϑc_contDiff : ContDiff ℝ ∞ S.ϑc :=
  (S.ϑ_smooth.contDiff_integral).neg

theorem ϑc_smooth : IsSmoothPeriodic fun t (_ : Fin (n + 1) → ℝ) => S.ϑc t :=
  IsSmoothPeriodic.ofTime S.ϑc_contDiff

theorem w_smooth : IsSmoothPeriodic S.w :=
  IsSmoothPeriodic.const_smul S.η⁻¹ (IsSmoothPeriodic.sum Finset.univ fun j _ =>
    (S.cW_smooth j).smul (S.Wlam_smooth j))

/-- The joint smoothness of `(t, x) ↦ ∂ⱼ cWⱼ(t, x)`. -/
theorem pd_cW_smooth (j : Fin (n + 1)) : IsSmoothPeriodic fun t x => pd j (S.cW j t) x :=
  (S.cW_smooth j).pd j

theorem wc_smooth : IsSmoothPeriodic S.wc := by
  refine IsSmoothPeriodic.const_smul (-(S.η⁻¹)) (IsSmoothPeriodic.sum Finset.univ fun j _ => ?_)
  exact
    { contDiff := contDiff_bilinearAntidiv_param (F := fun t => pd j (S.cW j t))
        (H := fun _ y => S.gW j ((S.lam : ℝ) • y)) (S.pd_cW_smooth j).contDiff
        ((S.gWlam_contDiff j).comp contDiff_snd)
      periodic := fun t => ((S.pd_cW_smooth j).periodic t).bilinearAntidiv
        ((contDiff_pd_smooth ((S.cW_smooth j).contDiff_slice t) j).of_le
          (by exact_mod_cast le_top))
        (S.gWlam_periodic j) (S.gWlam_contDiff j).continuous }

theorem ρ₁_smooth : IsSmoothPeriodic S.ρ₁ :=
  (S.sol.ρ_smooth.add S.ϑ_smooth).add S.ϑc_smooth

theorem u₁_smooth : IsSmoothPeriodic S.u₁ :=
  (S.sol.u_smooth.add S.w_smooth).add S.wc_smooth

/-! ### Vanishing outside the time window -/

theorem cΘ_eq_zero {t : ℝ} (ht : S.ψ.ψ t = 0) (j : Fin (n + 1)) : S.cΘ j t = 0 := by
  funext x; simp [cΘ, ht]

theorem cW_eq_zero {t : ℝ} (ht : S.ψ.ψ t = 0) (j : Fin (n + 1)) : S.cW j t = 0 := by
  funext x; simp [cW, ht]

theorem ϑ_eq_zero {t : ℝ} (ht : S.ψ.ψ t = 0) : S.ϑ t = 0 := by
  funext x; simp [ϑ, cΘ, ht]

theorem ϑc_eq_zero {t : ℝ} (ht : S.ψ.ψ t = 0) : S.ϑc t = 0 := by
  simp [ϑc, S.ϑ_eq_zero ht]

theorem w_eq_zero {t : ℝ} (ht : S.ψ.ψ t = 0) : S.w t = 0 := by
  funext x; simp [w, cW, ht]

theorem wc_eq_zero {t : ℝ} (ht : S.ψ.ψ t = 0) : S.wc t = 0 := by
  funext x
  have h1 : ∀ j, pd j (S.cW j t) = fun _ => (0 : ℝ) := fun j => by
    rw [S.cW_eq_zero ht j]; exact pd_const 0 j
  simp only [wc, h1, bilinearAntidiv_zero_fun]
  simp

theorem ρ₁_eq_of_ψ_eq_zero {t : ℝ} (ht : S.ψ.ψ t = 0) : S.ρ₁ t = S.ρ₀ t := by
  funext x; simp [ρ₁, S.ϑ_eq_zero ht, S.ϑc_eq_zero ht]

theorem u₁_eq_of_ψ_eq_zero {t : ℝ} (ht : S.ψ.ψ t = 0) : S.u₁ t = S.u₀ t := by
  funext x; simp [u₁, S.w_eq_zero ht, S.wc_eq_zero ht]

theorem ψ_eq_zero_of_notMem {t : ℝ} (ht : t ∉ Ioo (S.σ / 2) (1 - S.σ / 2)) : S.ψ.ψ t = 0 :=
  S.ψ.eq_zero t ht

end Setup

end ModenaSzekelyhidi

end ConvexIntegration
