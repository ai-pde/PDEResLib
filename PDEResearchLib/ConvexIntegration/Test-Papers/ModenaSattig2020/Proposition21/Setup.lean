import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.Step
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.MovingBump
import PDEResearchLib.ConvexIntegration.Library.Operators.DirectionalAntidiv
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.Cutoffs
import PDEResearchLib.ConvexIntegration.Library.Torus.SmoothPowers
import PDEResearchLib.ConvexIntegration.Library.Transport.SmoothFamilies
import PDEResearchLib.ConvexIntegration.Library.Torus.EstimateTools

/-!
# The construction of Proposition 2.1 (Sections 4.1, 4.2, 5.1)

All data of one step are split into
* `Base n`: everything fixed before the oscillation parameters are chosen — the dimension
  `d = n + 1 ≥ 2`, the exponents `p ∈ (1,∞)`, `p'`, `p̃` with condition (2.2), `η, δ > 0`, the
  profile `P`, the order `N` of the bilinear antidivergence, and the old state
  `s₀ = (ρ₀, u₀, R₀)`;
* `Params n`: the free parameters `λ ∈ ℕ` (fast oscillation), `μ > 2d` (concentration),
  `ω > 0` (phase speed) and `ν = λ νr` (very fast oscillation, a multiple of `λ`).

Constants in the estimates depend only on `Base`, so they are uniform in `Params`.

With `a = d/p`, `b = d/p'` (`a + b = d`), the cutoff level `ε = δ/(4d)`, the 2018 smooth powers
`spow`, `apow` (`ModenaSzekelyhidi/Cutoffs.lean`) and the directions `σ j = j + 1 ≠ j`:

* coefficients `aⱼ = η spow(1/p)(R₀ⱼ)`, `bⱼ = η⁻¹ apow(1/p')(R₀ⱼ)` (`cA`, `cB`), with
  `aⱼ bⱼ = χⱼ² R₀ⱼ`;
* the moving bump `Φⱼ(t,x) = ∏ᵢ pbump μ φ (λ xᵢ − (λ ω t + j/d) δᵢⱼ)` (`Phi`, from `gbump`), the
  oscillation `ψⱼ(x) = √2 cos(2π ν x_{σ j})` (`psi`), and the space-time Mikado functions
  `Θⱼ = μ^a Φⱼ ψⱼ`, `Wⱼ = μ^b Φⱼ ψⱼ eⱼ`, `Qⱼ = ω⁻¹ μ^a μ^b Φⱼ² ψⱼ²` (Section 4.1);
* the perturbations `ϑ, ϑ_c, q, q_c, w, w_c` and `ρ₁ = ρ₀ + ϑ + ϑ_c + q + q_c`,
  `u₁ = u₀ + w + w_c` (Section 4.2), with `w_c = −√2 Σⱼ R_N(fⱼ)`, `fⱼ = ∂ⱼ(bⱼ μ^b Φⱼ)`;
* the defect pieces `R_χ, R_time,1, R_quadr,1, R_quadr,2, R_lin, R_time,2, R_q, R_corr` and
  `R₁ = −(sum)` (Section 5).

This file proves that every object is smooth and periodic in space-time.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.ModenaSattig

/-- The data of Proposition 2.1 fixed before the choice of the oscillation parameters. -/
structure Base (n : ℕ) where
  one_le_n : 1 ≤ n
  p : ℝ
  p' : ℝ
  pt : ℝ
  one_lt_p : 1 < p
  conj : 1 / p + 1 / p' = 1
  one_le_pt : 1 ≤ pt
  cond : 1 + 1 / ((n + 1 : ℕ) : ℝ) < 1 / p + 1 / pt
  η : ℝ
  δ : ℝ
  η_pos : 0 < η
  δ_pos : 0 < δ
  /-- the one-dimensional profile of the bumps -/
  P : Profile
  /-- the order of the bilinear antidivergence `R_N` -/
  N : ℕ
  /-- the old state `(ρ₀, u₀, R₀)` -/
  s₀ : ClassicalDefect (Fin (n + 1))

/-- The free oscillation parameters. -/
structure Params (n : ℕ) where
  lam : ℕ
  lam_ne : lam ≠ 0
  νr : ℕ
  νr_ne : νr ≠ 0
  μ : ℝ
  μ_gt : 2 * ((n + 1 : ℕ) : ℝ) < μ
  /-- the phase speed `ω` -/
  om : ℝ
  om_pos : 0 < om

namespace Params

variable {n : ℕ} (Q : Params n)

/-- `ν = λ νr`. -/
def ν : ℕ := Q.lam * Q.νr

theorem ν_ne : Q.ν ≠ 0 := Nat.mul_ne_zero Q.lam_ne Q.νr_ne

theorem two_ν_ne : 2 * Q.ν ≠ 0 := Nat.mul_ne_zero two_ne_zero Q.ν_ne

theorem two_le_μ : 2 ≤ Q.μ := by
  have h := Q.μ_gt
  have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  linarith

theorem μ_pos : 0 < Q.μ := by linarith [Q.two_le_μ]

theorem one_le_μ : 1 ≤ Q.μ := by linarith [Q.two_le_μ]

theorem lam_pos : (0 : ℝ) < Q.lam := by exact_mod_cast Nat.pos_of_ne_zero Q.lam_ne

theorem one_le_lam : (1 : ℝ) ≤ Q.lam := by exact_mod_cast Nat.one_le_iff_ne_zero.2 Q.lam_ne

end Params

namespace Base

variable {n : ℕ} (B : Base n) (Q : Params n)

/-! ### Derived constants -/

/-- `d` as a real number. -/
noncomputable def dR (_ : Base n) : ℝ := ((n + 1 : ℕ) : ℝ)

theorem dR_pos : 0 < B.dR := by unfold dR; exact_mod_cast Nat.succ_pos n

theorem two_le_dR : 2 ≤ B.dR := by
  unfold dR; have := B.one_le_n; exact_mod_cast (show 2 ≤ n + 1 by omega)

theorem p_pos : 0 < B.p := by linarith [B.one_lt_p]

theorem p'_pos : 0 < B.p' := by
  have h := B.conj
  have : 0 < 1 / B.p' := by
    linarith [show 1 / B.p < 1 from (div_lt_one B.p_pos).2 B.one_lt_p]
  exact one_div_pos.1 this

theorem one_lt_p' : 1 < B.p' := by
  have h := B.conj
  have : 1 / B.p' < 1 := by linarith [one_div_pos.2 B.p_pos]
  exact (div_lt_one B.p'_pos).1 this

/-- `a = d/p`. -/
noncomputable def a : ℝ := B.dR / B.p

/-- `b = d/p'`. -/
noncomputable def b : ℝ := B.dR / B.p'

theorem a_pos : 0 < B.a := div_pos B.dR_pos B.p_pos

theorem b_pos : 0 < B.b := div_pos B.dR_pos B.p'_pos

theorem a_add_b : B.a + B.b = B.dR := by
  unfold a b
  calc B.dR / B.p + B.dR / B.p' = B.dR * (1 / B.p + 1 / B.p') := by ring
    _ = B.dR := by rw [B.conj, mul_one]

/-- The cutoff level `ε = δ/(4d)`. -/
noncomputable def ε : ℝ := B.δ / (4 * B.dR)

theorem ε_pos : 0 < B.ε := div_pos B.δ_pos (by linarith [B.dR_pos])

/-- The old state. -/
abbrev ρ₀ : ℝ → (Fin (n + 1) → ℝ) → ℝ := B.s₀.ρ
abbrev u₀ : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := B.s₀.u
abbrev R₀ : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := B.s₀.R

/-- The direction of the very fast oscillation of the `j`-th Mikado: `σ j = j + 1 ≠ j`. -/
def σ (_ : Base n) (j : Fin (n + 1)) : Fin (n + 1) := j + 1

theorem σ_ne (j : Fin (n + 1)) : B.σ j ≠ j := by
  have h1 := B.one_le_n
  intro h
  have h2 := congrArg Fin.val h
  simp only [σ, Fin.val_add, Fin.val_one'] at h2
  rw [Nat.one_mod_eq_one.2 (by omega)] at h2
  rcases Nat.lt_or_ge (j.val + 1) (n + 1) with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at h2
    omega
  · have hj : j.val + 1 = n + 1 := by have := j.2; omega
    rw [hj, Nat.mod_self] at h2
    omega

/-! ### Coefficients -/

/-- `aⱼ(t,x) = η · spow(1/p)(R₀ⱼ(t,x))`. -/
noncomputable def cA (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  B.η * spow (1 / B.p) B.ε_pos (B.R₀ t x j)

/-- `bⱼ(t,x) = η⁻¹ · apow(1/p')(R₀ⱼ(t,x))`. -/
noncomputable def cB (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  B.η⁻¹ * apow (1 / B.p') B.ε_pos (B.R₀ t x j)

/-! ### The space-time Mikado functions (Section 4.1) -/

/-- The profile family of the bumps: `φ` in every slot. -/
def φs (B : Base n) : Fin (n + 1) → ℝ → ℝ := fun _ => B.P.φ

/-- The moving bump `Φⱼ(t, x) = ∏ᵢ pbump μ φ (λ xᵢ − (λ ω t + j/d) δᵢⱼ)`. -/
noncomputable def Phi (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  gbump B.φs Q.μ Q.lam (mshift (Q.lam * Q.om) t j) x

/-- The bump with the `j`-th slot differentiated (`∂ⱼ Φⱼ = λ μ Φ'ⱼ`, `∂ₜ Φⱼ = −λ ω μ Φ'ⱼ`). -/
noncomputable def PhiD (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  gbump (Function.update B.φs j (deriv B.P.φ)) Q.μ Q.lam (mshift (Q.lam * Q.om) t j) x

/-- The very fast oscillation `ψⱼ(x) = √2 cos(2π ν x_{σ j})`. -/
noncomputable def psi (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ :=
  Real.sqrt 2 * oscDir (B.σ j) Q.ν 0 0 x

/-- The Mikado density `Θⱼ = μ^a Φⱼ ψⱼ`. -/
noncomputable def Θ (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  Q.μ ^ B.a * B.Phi Q j t x * B.psi Q j x

/-- The scalar Mikado field `μ^b Φⱼ ψⱼ`. -/
noncomputable def gW (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  Q.μ ^ B.b * B.Phi Q j t x * B.psi Q j x

/-- The Mikado field `Wⱼ = μ^b Φⱼ ψⱼ eⱼ`. -/
noncomputable def W (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  B.gW Q j t x • unitVec j

/-- The quadratic corrector `Qⱼ = ω⁻¹ μ^a μ^b Φⱼ² ψⱼ²` (`= ω⁻¹ Θⱼ (Wⱼ)ⱼ`). -/
noncomputable def Qcor (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  Q.om⁻¹ * (Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t x ^ 2 * B.psi Q j x ^ 2

/-! ### The perturbations (Section 4.2) -/

/-- `ϑ = Σⱼ aⱼ Θⱼ`. -/
noncomputable def ϑ (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ := ∑ j, B.cA j t x * B.Θ Q j t x

/-- `w = Σⱼ bⱼ Wⱼ`. -/
noncomputable def w (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  ∑ j, B.cB j t x • B.W Q j t x

/-- `q = Σⱼ aⱼ bⱼ Qⱼ`. -/
noncomputable def q (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j, B.cA j t x * B.cB j t x * B.Qcor Q j t x

/-- `ϑ_c(t) = −∫ ϑ(t)`. -/
noncomputable def ϑc (t : ℝ) : ℝ := -∫ x, B.ϑ Q t x ∂(vol (Fin (n + 1)))

/-- `q_c(t) = −∫ q(t)`. -/
noncomputable def qc (t : ℝ) : ℝ := -∫ x, B.q Q t x ∂(vol (Fin (n + 1)))

/-- `fⱼ = ∂ⱼ (bⱼ μ^b Φⱼ)`, so that `div w = Σⱼ fⱼ ψⱼ`. -/
noncomputable def fW (j : Fin (n + 1)) (t : ℝ) : (Fin (n + 1) → ℝ) → ℝ :=
  pd j fun x => B.cB j t x * (Q.μ ^ B.b * B.Phi Q j t x)

/-- `w_c = −√2 Σⱼ R_N(fⱼ, cos(2π ν x_{σ j}))`, cancelling `div w`. -/
noncomputable def wc (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  -∑ j, Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N (B.fW Q j t) x

/-- `ρ₁ = ρ₀ + ϑ + ϑ_c + q + q_c`. -/
noncomputable def ρ₁ (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  B.ρ₀ t x + B.ϑ Q t x + B.ϑc Q t + B.q Q t x + B.qc Q t

/-- `u₁ = u₀ + w + w_c`. -/
noncomputable def u₁ (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  B.u₀ t x + B.w Q t x + B.wc Q t x

/-! ### The new defect field (Section 5) -/

/-- `aⱼ bⱼ` as a space-time function. -/
noncomputable def cAB (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  B.cA j t x * B.cB j t x

/-- (5.2) `R_χ = Σⱼ (aⱼ bⱼ − R₀ⱼ) eⱼ = −Σⱼ (1 − χⱼ²) R₀ⱼ eⱼ`. -/
noncomputable def Rχ (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  ∑ j, (B.cAB j t x - B.R₀ t x j) • unitVec j

/-- (5.5) `R_time,1 = antidiv (Σⱼ ∂ₜ(aⱼ bⱼ) Qⱼ)`. -/
noncomputable def Rtime₁ (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  antidiv (fun y => ∑ j, dt (B.cAB j) t y * B.Qcor Q j t y) x

/-- (5.7), first part: `R_quadr,1 = Σⱼ R₁(∂ⱼ(aⱼbⱼ) μ^a μ^b Φⱼ², cos(4π ν x_{σ j}))`. -/
noncomputable def Rquadr₁ (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  ∑ j, dirAntidiv (B.σ j) (2 * Q.ν) 0 1
    (fun y => pd j (B.cAB j t) y * ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2)) x

/-- (5.7), second part: `R_quadr,2 = Σⱼ bilinearAntidiv (∂ⱼ(aⱼbⱼ)) (μ^a μ^b Φⱼ² − 1)`. -/
noncomputable def Rquadr₂ (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  ∑ j, bilinearAntidiv (pd j (B.cAB j t))
    (fun y => (Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2 - 1) x

/-- (5.11) `R_lin = antidiv (Σⱼ (∂ₜ aⱼ) Θⱼ) + ϑ u₀ + ρ₀ w`. -/
noncomputable def Rlin (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  antidiv (fun y => ∑ j, dt (B.cA j) t y * B.Θ Q j t y) x + B.ϑ Q t x • B.u₀ t x
    + B.ρ₀ t x • B.w Q t x

/-- (5.12) `R_time,2 = √2 Σⱼ R_N(−λ ω μ μ^a aⱼ Φ'ⱼ, cos(2π ν x_{σ j}))`, whose divergence is
`Σⱼ aⱼ ∂ₜΘⱼ` up to its mean. -/
noncomputable def Rtime₂ (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  ∑ j, Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N
    (fun y => -(Q.lam * Q.om * Q.μ) * Q.μ ^ B.a * B.cA j t y * B.PhiD Q j t y) x

/-- (5.15) `R_q = q (u₀ + w)`. -/
noncomputable def Rq (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  B.q Q t x • (B.u₀ t x + B.w Q t x)

/-- (5.17) `R_corr = (ρ₀ + ϑ + q) w_c`. -/
noncomputable def Rcorr (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  (B.ρ₀ t x + B.ϑ Q t x + B.q Q t x) • B.wc Q t x

/-- `−R₁ = R_χ + R_time,1 + R_quadr,1 + R_quadr,2 + R_lin + R_time,2 + R_q + R_corr`. -/
noncomputable def R₁ (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  -(B.Rχ t x + B.Rtime₁ Q t x + B.Rquadr₁ Q t x + B.Rquadr₂ Q t x + B.Rlin Q t x
    + B.Rtime₂ Q t x + B.Rq Q t x + B.Rcorr Q t x)

/-! ### Smoothness -/

theorem R₀_apply_smooth (j : Fin (n + 1)) : IsSmoothPeriodic fun t x => B.R₀ t x j :=
  B.s₀.R_smooth.apply j

theorem cA_smooth (j : Fin (n + 1)) : IsSmoothPeriodic (B.cA j) := by
  have h : IsSmoothPeriodic fun t x => spow (1 / B.p) B.ε_pos (B.R₀ t x j) :=
    { contDiff := (contDiff_spow B.ε_pos (1 / B.p)).comp (B.R₀_apply_smooth j).contDiff
      periodic := fun t => ((B.R₀_apply_smooth j).periodic t).comp' _ }
  exact h.const_smul B.η

theorem cB_smooth (j : Fin (n + 1)) : IsSmoothPeriodic (B.cB j) := by
  have h : IsSmoothPeriodic fun t x => apow (1 / B.p') B.ε_pos (B.R₀ t x j) :=
    { contDiff := (contDiff_apow B.ε_pos (1 / B.p')).comp (B.R₀_apply_smooth j).contDiff
      periodic := fun t => ((B.R₀_apply_smooth j).periodic t).comp' _ }
  exact h.const_smul B.η⁻¹

theorem cAB_smooth (j : Fin (n + 1)) : IsSmoothPeriodic (B.cAB j) :=
  (B.cA_smooth j).mul (B.cB_smooth j)

theorem φs_bump : ∀ i, IsBumpProfile (B.φs i) := fun _ => Profile.isBumpProfile B.P

theorem φsD_bump (j : Fin (n + 1)) :
    ∀ i, IsBumpProfile (Function.update B.φs j (deriv B.P.φ) i) := by
  intro i
  by_cases h : i = j
  · subst h; rw [Function.update_self]; exact (Profile.isBumpProfile B.P).deriv
  · rw [Function.update_of_ne h]; exact Profile.isBumpProfile B.P

theorem Phi_smooth (j : Fin (n + 1)) : IsSmoothPeriodic (B.Phi Q j) :=
  isSmoothPeriodic_gbump B.φs_bump Q.two_le_μ Q.lam (contDiff_mshift _ j)

theorem PhiD_smooth (j : Fin (n + 1)) : IsSmoothPeriodic (B.PhiD Q j) :=
  isSmoothPeriodic_gbump (B.φsD_bump j) Q.two_le_μ Q.lam (contDiff_mshift _ j)

theorem psi_contDiff (j : Fin (n + 1)) : ContDiff ℝ ∞ (B.psi Q j) :=
  (contDiff_oscDir _ _ _ _).const_smul (Real.sqrt 2)

theorem psi_periodic (j : Fin (n + 1)) : IsPeriodic (B.psi Q j) :=
  (isPeriodic_oscDir _ _ _ _).smul (Real.sqrt 2)

theorem psi_smooth (j : Fin (n + 1)) : IsSmoothPeriodic fun (_ : ℝ) x => B.psi Q j x :=
  IsSmoothPeriodic.ofSpace (B.psi_contDiff Q j) (B.psi_periodic Q j)

theorem Θ_smooth (j : Fin (n + 1)) : IsSmoothPeriodic (B.Θ Q j) :=
  (((B.Phi_smooth Q j).const_smul (Q.μ ^ B.a))).mul (B.psi_smooth Q j)

theorem gW_smooth (j : Fin (n + 1)) : IsSmoothPeriodic (B.gW Q j) :=
  (((B.Phi_smooth Q j).const_smul (Q.μ ^ B.b))).mul (B.psi_smooth Q j)

theorem W_smooth (j : Fin (n + 1)) : IsSmoothPeriodic (B.W Q j) :=
  (B.gW_smooth Q j).smul (IsSmoothPeriodic.const (unitVec j))

theorem Qcor_smooth (j : Fin (n + 1)) : IsSmoothPeriodic (B.Qcor Q j) := by
  have h1 := ((B.Phi_smooth Q j).mul (B.Phi_smooth Q j)).const_smul
    (Q.om⁻¹ * (Q.μ ^ B.a * Q.μ ^ B.b))
  have h2 := (B.psi_smooth Q j).mul (B.psi_smooth Q j)
  have e : B.Qcor Q j = fun t x => (Q.om⁻¹ * (Q.μ ^ B.a * Q.μ ^ B.b)) •
      (B.Phi Q j t x * B.Phi Q j t x) * (B.psi Q j x * B.psi Q j x) := by
    funext t x; simp only [Qcor, smul_eq_mul]; ring
  rw [e]; exact h1.mul h2

theorem ϑ_smooth : IsSmoothPeriodic (B.ϑ Q) :=
  IsSmoothPeriodic.sum Finset.univ fun j _ => (B.cA_smooth j).mul (B.Θ_smooth Q j)

theorem w_smooth : IsSmoothPeriodic (B.w Q) :=
  IsSmoothPeriodic.sum Finset.univ fun j _ => (B.cB_smooth j).smul (B.W_smooth Q j)

theorem q_smooth : IsSmoothPeriodic (B.q Q) :=
  IsSmoothPeriodic.sum Finset.univ fun j _ => (B.cAB_smooth j).mul (B.Qcor_smooth Q j)

theorem ϑc_contDiff : ContDiff ℝ ∞ (B.ϑc Q) := (B.ϑ_smooth Q).contDiff_integral.neg

theorem qc_contDiff : ContDiff ℝ ∞ (B.qc Q) := (B.q_smooth Q).contDiff_integral.neg

theorem ϑc_smooth : IsSmoothPeriodic fun t (_ : Fin (n + 1) → ℝ) => B.ϑc Q t :=
  IsSmoothPeriodic.ofTime (B.ϑc_contDiff Q)

theorem qc_smooth : IsSmoothPeriodic fun t (_ : Fin (n + 1) → ℝ) => B.qc Q t :=
  IsSmoothPeriodic.ofTime (B.qc_contDiff Q)

theorem fW_smooth (j : Fin (n + 1)) : IsSmoothPeriodic fun t => B.fW Q j t :=
  ((B.cB_smooth j).mul ((B.Phi_smooth Q j).const_smul (Q.μ ^ B.b))).pd j

theorem wc_smooth : IsSmoothPeriodic (B.wc Q) := by
  have h := IsSmoothPeriodic.sum Finset.univ fun j (_ : j ∈ Finset.univ) =>
    (isSmoothPeriodic_dirAntidiv (σ := B.σ j) (m := Q.ν) (θ := 0) (N := B.N)
      (B.fW_smooth Q j)).const_smul (Real.sqrt 2)
  exact h.neg

theorem ρ₁_smooth : IsSmoothPeriodic (B.ρ₁ Q) :=
  (((B.s₀.ρ_smooth.add (B.ϑ_smooth Q)).add (B.ϑc_smooth Q)).add (B.q_smooth Q)).add
    (B.qc_smooth Q)

theorem u₁_smooth : IsSmoothPeriodic (B.u₁ Q) :=
  (B.s₀.u_smooth.add (B.w_smooth Q)).add (B.wc_smooth Q)

/-- Antidivergence of a smooth periodic family. -/
theorem _root_.ConvexIntegration.IsSmoothPeriodic.antidiv {d : ℕ}
    {H : ℝ → (Fin d → ℝ) → ℝ} (hH : IsSmoothPeriodic H) :
    IsSmoothPeriodic fun t x => antidiv (H t) x :=
  { contDiff := contDiff_antidiv_param hH.contDiff
    periodic := fun t => (hH.periodic t).antidiv (hH.continuous_slice t) }

theorem Rχ_smooth : IsSmoothPeriodic B.Rχ :=
  IsSmoothPeriodic.sum Finset.univ fun j _ =>
    ((B.cAB_smooth j).sub (B.R₀_apply_smooth j)).smul (IsSmoothPeriodic.const (unitVec j))

theorem Rtime₁_smooth : IsSmoothPeriodic (B.Rtime₁ Q) :=
  (IsSmoothPeriodic.sum Finset.univ fun j _ =>
    (B.cAB_smooth j).dt.mul (B.Qcor_smooth Q j)).antidiv

theorem Phi_sq_smooth (j : Fin (n + 1)) (c : ℝ) :
    IsSmoothPeriodic fun t y => c * B.Phi Q j t y ^ 2 := by
  have h := ((B.Phi_smooth Q j).mul (B.Phi_smooth Q j)).const_smul c
  have e : (fun t y => c * B.Phi Q j t y ^ 2) = fun t y => c • (B.Phi Q j t y * B.Phi Q j t y) := by
    funext t y; simp only [smul_eq_mul]; ring
  rw [e]; exact h

theorem Rquadr₁_smooth : IsSmoothPeriodic (B.Rquadr₁ Q) :=
  IsSmoothPeriodic.sum Finset.univ fun j _ =>
    isSmoothPeriodic_dirAntidiv (((B.cAB_smooth j).pd j).mul
      (B.Phi_sq_smooth Q j (Q.μ ^ B.a * Q.μ ^ B.b)))

theorem Rquadr₂_smooth : IsSmoothPeriodic (B.Rquadr₂ Q) := by
  refine IsSmoothPeriodic.sum Finset.univ fun j _ => ?_
  have hF := (B.cAB_smooth j).pd j
  have hH := (B.Phi_sq_smooth Q j (Q.μ ^ B.a * Q.μ ^ B.b)).sub (IsSmoothPeriodic.const (1 : ℝ))
  exact
    { contDiff := contDiff_bilinearAntidiv_param hF.contDiff hH.contDiff
      periodic := fun t => (hF.periodic t).bilinearAntidiv
        ((hF.contDiff_slice t).of_le (by exact_mod_cast le_top)) (hH.periodic t)
        (hH.continuous_slice t) }

theorem Rlin_smooth : IsSmoothPeriodic (B.Rlin Q) :=
  (((IsSmoothPeriodic.sum Finset.univ fun j _ =>
    (B.cA_smooth j).dt.mul (B.Θ_smooth Q j)).antidiv).add
    ((B.ϑ_smooth Q).smul B.s₀.u_smooth)).add (B.s₀.ρ_smooth.smul (B.w_smooth Q))

theorem Rtime₂_smooth : IsSmoothPeriodic (B.Rtime₂ Q) := by
  refine IsSmoothPeriodic.sum Finset.univ fun j _ => ?_
  have hF : IsSmoothPeriodic fun t y =>
      -(Q.lam * Q.om * Q.μ) * Q.μ ^ B.a * B.cA j t y * B.PhiD Q j t y :=
    ((B.cA_smooth j).const_smul (-(Q.lam * Q.om * Q.μ) * Q.μ ^ B.a)).mul (B.PhiD_smooth Q j)
  exact (isSmoothPeriodic_dirAntidiv hF).const_smul (Real.sqrt 2)

theorem Rq_smooth : IsSmoothPeriodic (B.Rq Q) :=
  (B.q_smooth Q).smul (B.s₀.u_smooth.add (B.w_smooth Q))

theorem Rcorr_smooth : IsSmoothPeriodic (B.Rcorr Q) :=
  ((B.s₀.ρ_smooth.add (B.ϑ_smooth Q)).add (B.q_smooth Q)).smul (B.wc_smooth Q)

theorem R₁_smooth : IsSmoothPeriodic (B.R₁ Q) :=
  ((((((B.Rχ_smooth.add (B.Rtime₁_smooth Q)).add (B.Rquadr₁_smooth Q)).add
    (B.Rquadr₂_smooth Q)).add (B.Rlin_smooth Q)).add (B.Rtime₂_smooth Q)).add
    (B.Rq_smooth Q)).add (B.Rcorr_smooth Q) |>.neg

/-! ### Constants of the estimates -/

/-- `ϵ = d/p̃ − d/p' − 1 > 0` (4.11). -/
noncomputable def ϵ : ℝ := B.dR / B.pt - B.b - 1

theorem ϵ_pos : 0 < B.ϵ := by
  have h := B.cond
  have hd := B.dR_pos
  have h1 : 1 / B.p' = 1 - 1 / B.p := by linarith [B.conj]
  have e1 : B.dR / B.p' = B.dR * (1 - 1 / B.p) := by rw [div_eq_mul_one_div, h1]
  have e2 : B.dR / B.pt = B.dR * (1 / B.pt) := by ring
  have e3 : B.dR * (1 / B.dR) = 1 := mul_one_div_cancel hd.ne'
  have hpos : 0 < B.dR * (1 / B.p + 1 / B.pt - 1 - 1 / B.dR) := by
    refine mul_pos hd ?_
    have : 1 / B.dR = 1 / ((n + 1 : ℕ) : ℝ) := rfl
    linarith
  unfold ϵ b
  rw [e1, e2]
  nlinarith

/-- The error of the bilinear antidivergence `R_N` against the very fast oscillation:
`Σ_{k=1}^{N} (λμ/ν)^k + (λμ)^{N+1}/ν^N`. -/
noncomputable def oscErr : ℝ :=
  ∑ k ∈ Finset.range B.N, ((Q.lam : ℝ) * Q.μ / Q.ν) ^ (k + 1)
    + ((Q.lam : ℝ) * Q.μ) ^ (B.N + 1) / (Q.ν : ℝ) ^ B.N

end Base

/-- `K_φ = max(1, ‖φ‖_∞)` (the 2019 `phiMax`). -/
noncomputable def Kφ (P : Profile) : ℝ := max 1 (phiMax P)

theorem one_le_Kφ (P : Profile) : 1 ≤ Kφ P := le_max_left _ _

theorem abs_φ_le_Kφ (P : Profile) (s : ℝ) : |P.φ s| ≤ Kφ P :=
  (abs_φ_le P s).trans (le_max_right _ _)

/-- **The constant `M` of Proposition 2.1** (4.12): `M = 2 d √2 K_φ^d`, independent of
`p, p̃, η, δ`. -/
noncomputable def Mconst (P : Profile) (n : ℕ) : ℝ :=
  2 * ((n + 1 : ℕ) : ℝ) * Real.sqrt 2 * Kφ P ^ (n + 1)

theorem Mconst_pos (P : Profile) (n : ℕ) : 0 < Mconst P n := by
  unfold Mconst
  have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have h2 : 0 < Kφ P := lt_of_lt_of_le one_pos (one_le_Kφ P)
  positivity



end ConvexIntegration.ModenaSattig
