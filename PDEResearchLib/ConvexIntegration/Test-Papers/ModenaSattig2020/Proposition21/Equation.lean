import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.Proposition21.EquationTools

/-!
# The new state solves the continuity-defect equation (Sections 4.2, 5, 6.2)

For the construction of `Proposition21/Setup.lean`:

* `div_u₁`: `u₁ = u₀ + w + w_c` is divergence free, because `div w = √2 Σⱼ fⱼ cos(2πν x_{σ j})`
  and `div w_c = −√2 Σⱼ (fⱼ cos(2πν x_{σ j}) − ⨍ …)` with vanishing means (`fⱼ` is an
  `xⱼ`-derivative and the oscillation does not depend on `xⱼ`);
* `isClassicalDefectSolution`: `∂ₜρ₁ + div(ρ₁ u₁) = −div R₁`. This is the decomposition (5.1):
  each line is the divergence of a piece of `R₁` up to its spatial mean, using the cancellation
  `∂ₜQⱼ + div(Θⱼ Wⱼ) = 0` (4.15), the disjointness `Θᵢ Wⱼ = 0` for `i ≠ j` (4.14,
  `gbump_mul_gbump_eq_zero`) and `aⱼbⱼ = R₀ⱼ − (R_χ)ⱼ`; the remaining function of `t` alone
  vanishes because both sides have zero spatial mean;
* exact preservation (Section 6.2): where all `|R₀ⱼ(t,·)| ≤ ε` the perturbations vanish at time
  `t` (`ρ₁_eq_of_small`, `u₁_eq_of_small`), and where `R₀(t) = 0` also `R₁(t) = 0` (`R₁_eq`),
  because the coefficients `spow`, `apow` vanish near `0` together with their time derivatives.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.ModenaSattig.Base

variable {n : ℕ} (B : Base n) (Q : Params n)

theorem div_u₁ (t : ℝ) (x : Fin (n + 1) → ℝ) : div (B.u₁ Q t) x = 0 :=
  Prop21.div_u₁_eq B Q t x

/-- **(ρ₁, u₁, R₁) solves the continuity-defect equation (2.1).** -/
theorem isClassicalDefectSolution : IsClassicalDefectSolution (B.ρ₁ Q) (B.u₁ Q) (B.R₁ Q) where
  ρ_smooth := B.ρ₁_smooth Q
  u_smooth := B.u₁_smooth Q
  R_smooth := B.R₁_smooth Q
  eq := Prop21.defect_eq B Q
  divFree := B.div_u₁ Q

/-- If all components of `R₀(t)` are at most `ε` in absolute value, the density is unchanged. -/
theorem ρ₁_eq_of_small {t : ℝ} (h : ∀ x j, |B.R₀ t x j| ≤ B.ε) : B.ρ₁ Q t = B.ρ₀ t := by
  funext x
  simp [ρ₁, Prop21.ϑ_eq_zero Q h, Prop21.q_eq_zero Q h, Prop21.ϑc_eq_zero Q h,
    Prop21.qc_eq_zero Q h]

/-- If all components of `R₀(t)` are at most `ε` in absolute value, the field is unchanged. -/
theorem u₁_eq_of_small {t : ℝ} (h : ∀ x j, |B.R₀ t x j| ≤ B.ε) : B.u₁ Q t = B.u₀ t := by
  funext x
  simp [u₁, Prop21.w_eq_zero Q h, Prop21.wc_eq_zero Q h]

/-- `R₀(t) = 0 ⇒ R₁(t) = 0`. -/
theorem R₁_eq {t : ℝ} (h : B.R₀ t = 0) : B.R₁ Q t = 0 :=
  Prop21.R₁_eq_zero Q h

end ConvexIntegration.ModenaSattig.Base
