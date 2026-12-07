import PDEResearchLib.KineticTheory.Implosion.EnergyIdentity
import PDEResearchLib.KineticTheory.Implosion.CrossTerms.Moments
import PDEResearchLib.KineticTheory.Implosion.MicroLinear.Theorem63

/-!
# Nonlinear stability: parameters and the macroscopic interface (BCGJVY §2.5.1, §9.1)

Part of `KineticTheory/Implosion/Bootstrap.lean` (see there for the overview). The parameters
(`ell`, `ellR`, `Parameters`), macro families and symmetry (`IsRotInvariant`,
`IsRadialMacro`, `IsMacroFamily`, `iterDtW`), `errorMacro`, `residual`,
`YCoerciveAt`, `NuAdmissible`, Theorem 6.3 at a given `ν` (`Lmic_estimate_at_bs`), the
macroscopic input `MacroStability`, the energies (9.37), the system (9.39) (`IsSystem`,
`IsSystemOn`), `InitialSmall` (9.10), `SolutionBounds` and `InputBounds`.
-/

open MeasureTheory Real Set Finset Metric
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket one_le_bracket)

/-! ### Parameters (2.33), (2.42), (2.43), (9.6), (9.9) -/

/-- `ℓ = 10⁻⁴` (2.33a). -/
def ell : ℝ := 1 / 10000

/-- `ℓ_r = c̄_x/ω` (2.43a). -/
def ellR (γ r : ℝ) : ℝ := 1 / r / omega γ r

/-- For `γ ≤ 2` and `1 < r < 3 − √3`, `ω < 1/7` (BCGJVY Remark 2.5 gives `ω < 0.06`). This is
what makes the window (2.42) for the decay exponent non-empty. -/
theorem omega_lt_one_seventh {γ r : ℝ} (hγ : γ ≤ 2) (hr1 : 1 < r) (hr : r < 3 - √3) :
    omega γ r < 1 / 7 := by
  have h3 : (46 : ℝ) / 27 < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr0 : 0 < r := by linarith
  have h1 : 0 < 1 - 1 / r := by rw [sub_pos, div_lt_one hr0]; exact hr1
  have h2 : γ * (1 - 1 / r) ≤ 2 * (1 - 1 / r) := mul_le_mul_of_nonneg_right hγ h1.le
  have h5 : 27 / 7 < 5 / r := by rw [lt_div_iff₀ hr0]; linarith
  have he : omega γ r = γ * (1 - 1 / r) + 2 - 3 / r := by unfold omega; field_simp; ring
  rw [he]
  have : 2 * (1 - 1 / r) + 2 - 3 / r = 4 - 5 / r := by ring
  linarith

/-- With `ε₀ = δ`, `R₀ = δ^{−ℓ_r}`: `R_s = R₀ e^{s/r} = ε_s^{−ℓ_r}` (2.43b). -/
theorem Rs_eq_eps_rpow {γ r δ : ℝ} (hδ : 0 < δ) (hω : omega γ r ≠ 0) (s : ℝ) :
    δ ^ (-ellR γ r) * Real.exp (s / r) = (δ * Real.exp (-(omega γ r * s))) ^ (-ellR γ r) := by
  rw [Real.mul_rpow hδ.le (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2
  unfold ellR
  field_simp

/-- The parameters of the stability argument (BCGJVY §2.5.1, (9.6), (9.9)): the regularity index
`k` (4.36), the `Y`-norm parameter `ν` (Theorem 6.3), the decay exponent `η_` and the rates
`ω < λ₁ < λ_{η_}`, `(2/3 − ℓ)ω < λ_s < λ_u < (2/3)ω`. -/
structure Parameters (B : Background) (Q : CollisionOperator) where
  /-- The integer specifying the derivative order in the macro energy estimates. -/
  k : ℕ
  /-- The small positive parameter bounded above by one in the iteration. -/
  ν : ℝ
  /-- `ν` is positive. -/
  ν_pos : 0 < ν
  /-- `ν` is bounded above by `1`. -/
  ν_le_one : ν ≤ 1
  /-- `omega Q.γ B.r` is positive. -/
  omega_pos : 0 < omega Q.γ B.r
  /-- The lower spatial weight exponent used alongside the upper exponent. -/
  etaLow : ℝ
  /-- `4 * omega Q.γ B.r * B.r` is strictly less than `etaBar B.r - etaLow`. -/
  etaLow_gt : 4 * omega Q.γ B.r * B.r < etaBar B.r - etaLow
  /-- `etaBar B.r - etaLow` is strictly less than `(1 + omega Q.γ B.r) * B.r / 2`. -/
  etaLow_lt : etaBar B.r - etaLow < (1 + omega Q.γ B.r) * B.r / 2
  /-- The spectral rate between the background rate and the decay rate at the lower weight. -/
  lam1 : ℝ
  /-- The lower of the two rates separating the stable and unstable estimates. -/
  lamS : ℝ
  /-- The upper of the two rates separating the stable and unstable estimates. -/
  lamU : ℝ
  /-- `omega Q.γ B.r` is strictly less than `lam1`. -/
  lam1_gt : omega Q.γ B.r < lam1
  /-- `lam1` is strictly less than `B.lamEta etaLow`. -/
  lam1_lt : lam1 < B.lamEta etaLow
  /-- `(2 / 3 - ell) * omega Q.γ B.r` is strictly less than `lamS`. -/
  lamS_gt : (2 / 3 - ell) * omega Q.γ B.r < lamS
  /-- `lamS` is strictly less than `lamU`. -/
  lamS_lt : lamS < lamU
  /-- `lamU` is strictly less than `2 / 3 * omega Q.γ B.r`. -/
  lamU_lt : lamU < 2 / 3 * omega Q.γ B.r

/-! ### Macro families and symmetry -/

/-- Rotation-invariant phase-space functions, `g(RX, RV) = g(X, V)` (the radial symmetry of the
construction; implicit in BCGJVY, whose `Xⁿ_η` consist of radial fields (4.6)). -/
def IsRotInvariant (g : PhaseFn) : Prop :=
  ∀ (R : Vel 3 ≃ₗᵢ[ℝ] Vel 3) X V, g (R X) (R V) = g X V

/-- Radially symmetric macro fields: `U(RX) = R U(X)`, `P(RX) = P(X)`, `B(RX) = B(X)`. -/
def IsRadialMacro (W : MacroField) : Prop :=
  ∀ (R : Vel 3 ≃ₗᵢ[ℝ] Vel 3) X, W (R X) = (R (W X).1, (W X).2.1, (W X).2.2)

/-- The `j`-th time derivative `∂_s^j W(s)` of a family of macro fields (pointwise in `X`;
`iterDtW 1 = dtW`). Used in the uniform bounds `MacroStability.SolutionBounds` of all orders in
time. -/
def iterDtW (j : ℕ) (W : ℝ → MacroField) (s : ℝ) : MacroField :=
  fun X => iteratedDeriv j (fun τ => W τ X) s

/-- Smooth families of radial macro fields with finite `Xⁿ_η` norms, whose time derivatives
`∂_s^j W(s)`, `s ≥ 0`, all have finite `Xⁿ_η` norms (the last clause added 2026-11-17, design
fix 1, user decision: `XnNorm` reads `0` on an infinite norm, so bounds on `‖∂_s^j W(s)‖` such as
`SolutionBounds`, `InputBounds`, `A2_uniform` are void without it). -/
def IsMacroFamily (η : ℝ) (W : ℝ → MacroField) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => W p.1 p.2) ∧
    (∀ s, IsMacroRegular η (W s) ∧ IsRadialMacro (W s)) ∧
    ∀ (j : ℕ) (s : ℝ), 0 ≤ s → IsMacroRegular η (iterDtW j W s)

-- `iterDtF` (time derivatives of phase-space families) moved to `Spaces/Basic.lean`.

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

/-- The macro forcing by the profile error, `(C̄_s³E_U, C̄_s³E_P, 0)` (3.11). -/
def errorMacro (s : ℝ) : MacroField :=
  fun X => (B.Cs s X ^ 3 • B.errorU s X, B.Cs s X ^ 3 * B.errorP s X, 0)

/-- The residual of the perturbation equation (2.23b). -/
def residual (ε₀ : ℝ) (Ft : ℝ → PhaseFn) (s : ℝ) : PhaseFn := fun X V =>
  deriv (fun τ => Ft τ X V) s + B.transport (Ft s) X V + (B.dM s X V - 3 / 2 * B.cv) * Ft s X V -
    (B.eps Q ε₀ s)⁻¹ * (B.linColl Q s (Ft s) X V + B.nonlinColl Q s (Ft s) (Ft s) X V) +
    (√(B.M1 s X V))⁻¹ * B.errorM s X V

/-- **Lemma 6.5's coercivity at a given `ν`** (order `k`, weight `η`, constant `C̄_γ = Cγ`):
`⟨L_M g, g⟩_{Y^k_η} ≤ −(C̄_γ/4)‖g‖²_{Y^k_{Λ,η}} + C̄_γ‖P_M g‖²_{Y^k_{Λ,η}}`, the conclusion of
`CollisionYEstimates.hk_coercive` at this `ν`. BCGJVY's condition `ν ≤ ν_k` of Theorem 6.3
(`Lmic_estimate`, with `ν_k` the threshold of `hk_coercive`) is used only through it. -/
def YCoerciveAt (Cγ ν : ℝ) (k : ℕ) (η : ℝ) : Prop :=
  ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
    B'.YkInner Wt s ν k η (B'.linColl Q s g) g ≤
      -(Cγ / 4) * (B'.YkLamNormSq Q Wt s ν k η g).toReal +
        Cγ * (B'.YkLamNormSq Q Wt s ν k η (B'.projMacro s g)).toReal

/-- `r < 3/2` (from the profile field `ImplodingProfile.r_lt : r < 3 − √3`); used for (6.8e)
(`error_estimate`) and (A.6) (`XnNorm_error_le`) in Propositions 9.5–9.6. -/
theorem r_lt_three_halves : B.r < 3 / 2 := B.P.r_lt_three_halves

end Background

/-- **The parameter condition `ν ≤ ν_k`** of the energy argument of Propositions 9.5–9.6
(BCGJVY Theorem 6.3 with `ν_k` from Lemma 6.5, (9.9)): Lemma 6.5's coercivity holds at `P.ν` in
`Y^{2k+2}_{η_}` and `Y^{2k+2}_{η̄}`, the norms of the energies (9.37), with constant `Cγ = C̄_γ`.
For a given `CollisionYEstimates` `E` it holds with `Cγ = E.Cγ` as soon as `P.ν` is below the
two thresholds of `E.hk_coercive (2k+2) η_`, `E.hk_coercive (2k+2) η̄`. -/
def Parameters.NuAdmissible {B : Background} {Q : CollisionOperator} (P : Parameters B Q)
    (Wt : SpatialWeight) (Cγ : ℝ) : Prop :=
  B.YCoerciveAt Q Wt Cγ P.ν (2 * P.k + 2) P.etaLow ∧
    B.YCoerciveAt Q Wt Cγ P.ν (2 * P.k + 2) (etaBar B.r)

/-- **Theorem 6.3, (6.8a), at a given `ν`** (for Propositions 9.5–9.6 at `ν = P.ν`):
`Lmic_estimate` with Lemma 6.5 replaced by its conclusion `YCoerciveAt` at this `ν`
(`Lmic_estimate` only provides some threshold `ν_k` from `CollisionYEstimates.hk_coercive`,
unrelated to `P.ν`; `Parameters.NuAdmissible` gives `YCoerciveAt` at `P.ν` directly). -/
theorem Background.Lmic_estimate_at_bs (B : Background) (Q : CollisionOperator)
    (Wt : SpatialWeight) (hQ : TransportAdmissible Q B.r) {Cγ ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (k : ℕ) {η : ℝ} (hη : η ≤ etaBar B.r) (hY : B.YCoerciveAt Q Wt Cγ ν k η) :
    ∃ C : ℝ, ∀ B', B.Sibling B' →
      ∀ ε₀, 0 < ε₀ → ∀ g : ℝ → PhaseFn, IsRegularFamily η g →
      (∀ s, 0 ≤ s → B'.projMicro s (g s) = g s) → ∀ s, 0 < s →
        B'.YkInner Wt s ν k η
            (fun X V => deriv (fun τ => g τ X V) s - B'.Lmic Q ε₀ s (g s) X V) (g s) ≥
          1 / 2 * deriv (fun τ => (B'.YkNormSq Wt τ ν k η (g τ)).toReal) s +
            B.cx / 2 * (etaBar B.r - η) * B'.YkNorm Wt s ν k η (g s) ^ 2 +
            Cγ / (4 * B'.eps Q ε₀ s) * B'.YkLamNorm Q Wt s ν k η (g s) ^ 2 -
            C * B'.YkNorm Wt s ν k η (g s) ^ (2 * (1 - Q.theta)) *
              B'.YkLamNorm Q Wt s ν k η (g s) ^ (2 * Q.theta) -
            C * B'.YkNorm Wt s ν k η (g s) * B'.YkLamNorm Q Wt s ν k η (g s) := by
  obtain ⟨C1, hC1⟩ := B.transport_estimate_k Q Wt hQ k hη ν hν hν1
  obtain ⟨C2, hC2⟩ := B.projMacro_transport_estimate Q Wt hQ k η ν hν hν1
  obtain ⟨C3, hC3⟩ := B.projMacro_dM_estimate Q Wt hQ k η ν hν hν1
  refine ⟨|C1| + |C2| + |C3|, fun B' hB ε₀ hε₀ g hg hm s hs => ?_⟩
  have hgs := hg.isPhaseRegular s
  have hms := hm s hs.le
  have hrr : B'.r = B.r := by simp only [Background.r, hB.1]
  have hcv : B'.cv = B.cv := by simp only [Background.cv, hrr]
  rw [B'.Lmic_pairing_split Q Wt hg hs ε₀ ν k, hcv]
  set N := B'.YkNorm Wt s ν k η (g s)
  set L := B'.YkLamNorm Q Wt s ν k η (g s)
  have hN : 0 ≤ N := B'.YkNorm_nonneg_ml Wt _ _ _ _ _
  have hL : 0 ≤ L := B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _
  set P := N ^ (2 * (1 - Q.theta)) * L ^ (2 * Q.theta)
  have hP : 0 ≤ P := mul_nonneg (Real.rpow_nonneg hN _) (Real.rpow_nonneg hL _)
  have hNL : 0 ≤ N * L := mul_nonneg hN hL
  have h1 := hC1 B' hB g hg s hs
  have h2 := hC2 B' hB s hs.le (g s) hgs hms
  have h3 := abs_le.mp (hC3 B' hB s hs.le (g s) hgs hms)
  have h4 := hY B' hB s hs.le (g s) hgs
  rw [B'.projMacro_eq_zero_of_micro hms, Background.YkLamNormSq_zero_fn, ENNReal.toReal_zero,
    mul_zero, add_zero] at h4
  have hε : 0 < B'.eps Q ε₀ s := mul_pos hε₀ (Real.exp_pos _)
  have hL2 : (B'.YkLamNormSq Q Wt s ν k η (g s)).toReal = L ^ 2 :=
    (Real.sq_sqrt ENNReal.toReal_nonneg).symm
  rw [hL2] at h4
  have h5 : -((B'.eps Q ε₀ s)⁻¹ * B'.YkInner Wt s ν k η (B'.linColl Q s (g s)) (g s)) ≥
      Cγ / (4 * B'.eps Q ε₀ s) * L ^ 2 := by
    have hi := inv_pos.mpr hε
    have := mul_le_mul_of_nonneg_left h4 hi.le
    rw [show Cγ / (4 * B'.eps Q ε₀ s) = (B'.eps Q ε₀ s)⁻¹ * (Cγ / 4) by field_simp]
    linarith
  have hc1 : C1 * P ≤ |C1| * P := mul_le_mul_of_nonneg_right (le_abs_self _) hP
  have hc1' : C1 * N * L ≤ |C1| * (N * L) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hNL
  have hc2 : C2 * N * L ≤ |C2| * (N * L) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hNL
  have hc3 : C3 * P ≤ |C3| * P := mul_le_mul_of_nonneg_right (le_abs_self _) hP
  have hP' : C1 * N ^ (2 * (1 - Q.theta)) * L ^ (2 * Q.theta) = C1 * P := by ring
  have hP3 : C3 * N ^ (2 * (1 - Q.theta)) * L ^ (2 * Q.theta) = C3 * P := by ring
  rw [hP'] at h1
  rw [hP3] at h3
  have e1 : (|C1| + |C2| + |C3|) * P ≥ |C1| * P + |C3| * P := by
    nlinarith [abs_nonneg C2]
  have e2 : (|C1| + |C2| + |C3|) * N * L ≥ |C1| * (N * L) + |C2| * (N * L) := by
    nlinarith [abs_nonneg C3]
  have hP4 : (|C1| + |C2| + |C3|) * N ^ (2 * (1 - Q.theta)) * L ^ (2 * Q.theta) =
      (|C1| + |C2| + |C3|) * P := by ring
  rw [hP4]
  linarith [h3.1]

/-- **The macroscopic input of the fixed-point route** (part B), at the parameters `P`.

* `LEs B' s` is the linearized Euler operator `L_{E,s}` (3.9c) of the sibling `B'` (it depends on
  `R₀` through `C̄_s`), characterized by the moment identity (3.11) (`macro_identity`; derived in
  BCGJVY Appendix A.2); `LE` is its limit (3.10); `K` the compact operator `K_k` (Prop. 4.6,
  (4.36)); `A₂` the map (9.4)–(9.5).
* `K` is a linear map (it was an arbitrary map `MacroField → MacroField`; then the additivity
  needed for the reformulation §10.1 and the local well-posedness of (10.1) with `g = 1` failed
  for pathological `K`). Its range is a finite-dimensional space of regular radial fields, and
  it is smoothing `X⁰_{η_} → X^{2k+6}_{η_}` (BCGJVY Prop. 4.6 (c); part B constructs `K_k` as the
  finite-rank operator `finRankOp`, see `LinearStability.compact_perturbation`).
* `ϖ n η` are the constants of `Xⁿ_η` (4.6); `ϖZ` the constant `ϖ'_{k+1}` of `Z^{2k+2}` (9.7).
* `R01` is the threshold `R₀₁` of the weight condition (4.2a): part B's estimates (4.5a)–(4.5c),
  (4.18) hold only for `R₀ ≥ R₀₁` (part B `Phi1Weight.R01`, `coercivity`,
  `coercivity_critical`). `coercive_Z` and `critical` are therefore required only for siblings
  with `R01 ≤ B'.R0`; Theorem 9.2 takes `R₀ = δ^{−ℓ_r}` (2.43a), so this only costs smallness of
  `δ` (`MacroStability.exists_delta_R01`). (Before 2026-11-16 both fields quantified over all
  siblings, `R₀ ≥ 1`, which part B does not provide.) -/
structure MacroStability (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)
    (P : Parameters B Q) where
  /-- The energy weight as a function of the derivative order and spatial weight exponent. -/
  ϖ : ℕ → ℝ → ℝ
  /-- The weights of the `X`-norms are positive (BCGJVY choose `ϖ > 0`; without it the energy
  does not control the norms, and `YNorm_FM_comparable` needs `0 < ϖ`). -/
  ϖ_pos : ∀ n η, 0 < ϖ n η
  /-- The energy weight used for the auxiliary space. -/
  ϖZ : ℝ
  /-- `ϖZ` is positive. -/
  ϖZ_pos : 0 < ϖZ
  /-- The time-dependent linearized Euler operator for the given background. -/
  LEs : Background → ℝ → MacroField → MacroField
  /-- The autonomous linearized Euler operator on macro fields. -/
  LE : MacroField → MacroField
  /-- The compact part `K_k` (Prop. 4.6), a linear map. -/
  K : MacroField →ₗ[ℝ] MacroField
  /-- `K_k` has finite rank (part B's construction, `finRankOp`). -/
  K_finiteRank : FiniteDimensional ℝ (LinearMap.range K)
  /-- `K_k` is smoothing: its values are regular radial fields (Prop. 4.6 (a), (c)). -/
  K_regular : ∀ f, IsMacroRegular (etaBar B.r) (K f) ∧ IsRadialMacro (K f)
  /-- Prop. 4.6 (c): `‖K_k f‖_{X^{2k+6}_{η_}} ≲ ‖f‖_{X⁰_{η_}}` on regular fields. -/
  K_bound : ∃ C : ℝ, ∀ f, IsMacroRegular (etaBar B.r) f →
    XnNorm Wt (2 * P.k + 6) P.etaLow (ϖ (2 * P.k + 6) P.etaLow) (K f) ≤
      C * XnNorm Wt 0 P.etaLow (ϖ 0 P.etaLow) f
  /-- The time-dependent correction operator applied to a macro family. -/
  A2 : (ℝ → MacroField) → ℝ → MacroField
  /-- The threshold `R₀₁` of (4.2a) above which part B's coercivity estimates hold. -/
  R01 : ℝ
  /-- `1` is bounded above by `R01`. -/
  one_le_R01 : 1 ≤ R01
  /-- (3.11): the hydrodynamic fields of any smooth `F̃` satisfy
  `∂_s F_E(F̃) − L_{E,s} F_E(F̃) − (−I₁, −I₂, I₂)(P_m F̃) + (C̄_s³E_U, C̄_s³E_P, 0) =
  F_E(residual of (2.23b))`. -/
  macro_identity : ∀ B', B.Sibling B' → ∀ (ε₀ : ℝ) (Ft : ℝ → PhaseFn),
    IsRegularFamily (etaBar B.r) Ft →
    ∀ s, 0 < s → ∀ X,
      deriv (fun τ => B'.FE τ (Ft τ) X) s - LEs B' s (B'.FE s (Ft s)) X -
          B'.microForcing s (B'.projMicro s (Ft s)) X + B'.errorMacro s X =
        B'.FE s (B'.residual Q ε₀ Ft s) X
  /-- (9.8) (from Theorem 4.2 and Proposition 4.6): `⟨(L_{E,s} − K_k) f, f⟩_Z ≤ −λ₁ ‖f‖²_Z`, for
  `R₀ ≥ R₀₁`. -/
  coercive_Z : ∀ B', B.Sibling B' → R01 ≤ B'.R0 → ∀ s, 0 ≤ s → ∀ f,
    IsMacroRegular (etaBar B.r) f →
    IsRadialMacro f →
    XnInner Wt (2 * P.k + 2) P.etaLow (ϖ (2 * P.k + 2) P.etaLow) (LEs B' s f - K f) f +
        ϖZ * XnInner Wt (2 * P.k) P.etaLow (ϖ (2 * P.k) P.etaLow) (LEs B' s f - K f) f ≤
      -P.lam1 * (XnInner Wt (2 * P.k + 2) P.etaLow (ϖ (2 * P.k + 2) P.etaLow) f f +
        ϖZ * XnInner Wt (2 * P.k) P.etaLow (ϖ (2 * P.k) P.etaLow) f f)
  /-- (4.18) in `X^{2k}_{η_}` alone (part B `compact_perturbation`, `CompactData.dissip`), used in
  (9.61a) of Proposition 9.5: `⟨(L_{E,s} − K_k) f, f⟩_{X^{2k}_{η_}} ≤ −λ₁ ‖f‖²_{X^{2k}_{η_}}`, for
  `R₀ ≥ R₀₁` (`λ₁ < λ_{η_}`). -/
  coercive_low : ∀ B', B.Sibling B' → R01 ≤ B'.R0 → ∀ s, 0 ≤ s → ∀ f,
    IsMacroRegular (etaBar B.r) f → IsRadialMacro f →
    XnInner Wt (2 * P.k) P.etaLow (ϖ (2 * P.k) P.etaLow) (LEs B' s f - K f) f ≤
      -P.lam1 * XnInner Wt (2 * P.k) P.etaLow (ϖ (2 * P.k) P.etaLow) f f
  /-- (4.5c), **corrected** (part B `coercivity_critical`): at the critical exponent there is no
  damping, only lower-order errors,
  `⟨L_{E,s} f, f⟩_{X^{2k+2}_{η̄}} ≤ C ∫ (⟨X⟩^{η̄−r} + R_s^{−r+1}⟨X⟩^{η̄−1}) |f|²` for `R₀ ≥ R₀₁`.
  BCGJVY's (4.5c) has only the first term; for the modified profile `C̄_s = R_s^{−r+1}` in the far
  field (2.14a) the error of (4.16) also contains `R_s^{−r+1}⟨X⟩^{−1}` (erratum found in part B).
  The extra term is harmless in Proposition 9.5: it is `≤ R_s^{−r+1}‖f‖²_{X⁰_{η̄}}` and
  `∫₀^∞ R_s^{−r+1} ds < ∞` (`integral_Rs_rpow_le`), so the Grönwall argument for (9.44c)
  absorbs it. -/
  critical : ∃ C : ℝ, ∀ B', B.Sibling B' → R01 ≤ B'.R0 → ∀ s, 0 ≤ s → ∀ f,
    IsMacroRegular (etaBar B.r) f → IsRadialMacro f →
    XnInner Wt (2 * P.k + 2) (etaBar B.r) (ϖ (2 * P.k + 2) (etaBar B.r)) (LEs B' s f) f ≤
      C * ∫ X, (bracket X ^ (etaBar B.r - B.r) + B'.Rs s ^ (-B.r + 1) * bracket X ^ (etaBar B.r -
          1)) *
        (‖(f X).1‖ ^ 2 + (f X).2.1 ^ 2 + (f X).2.2 ^ 2)
  /-- Proposition 4.10 at **even** orders `n = 2m` (part B `LEs_sub_LE_le` proves the even orders
  only; Propositions 9.5–9.6 use `n = 2k, 2k + 2`):
  `‖(L_{E,s} − L_E) f‖_{X^{2m}_η} ≲ R_s^{−r+(η−η_)/2} ‖f‖_{X^{2m+1}_η}`. -/
  error : ∀ (m : ℕ) (η : ℝ), η ∈ Icc P.etaLow (etaBar B.r) → ∃ C : ℝ, ∀ B', B.Sibling B' →
    ∀ s, 0 ≤ s → ∀ f, IsMacroRegular (etaBar B.r) f → IsRadialMacro f →
      XnNorm Wt (2 * m) η (ϖ (2 * m) η) (LEs B' s f - LE f) ≤
        C * B'.Rs s ^ (-B.r + (η - P.etaLow) / 2) * XnNorm Wt (2 * m + 1) η (ϖ (2 * m + 1) η) f
  /-- (9.43a): `W₂ = A₂(W₁)` solves `∂_s W₂ = L_E W₂ + K_k W₁`; it is a macro family with
  locally uniform bounds (`IsMacroFamilyLoc`, added 2026-11-16: the energy identity for
  `‖W₁ + W₂‖²_{X^{2k+2}_{η̄}}` in (9.44c) differentiates `W₂` in `s` under the integral). Its
  `IsMacroFamily` clause includes the regularity of all `∂_s^j W₂(s)`, `s ≥ 0` (the former field
  `A2_regular`, folded into the class 2026-11-17). -/
  A2_solves : ∀ W1, IsMacroFamily (etaBar B.r) W1 →
    IsMacroFamily (etaBar B.r) (A2 W1) ∧ IsMacroFamilyLoc (etaBar B.r) (A2 W1) ∧
    ∀ s, 0 < s → ∀ X,
    HasDerivAt (fun τ => A2 W1 τ X) (LE (A2 W1 s) X + K (W1 s) X) s
  /-- Lemma 9.8: `‖A₂(W₁)(s)‖_{X^{2k+6}_{η_}} ≲ e^{−λ_s s} sup_{s'} e^{(2/3)ωs'}
  ‖W₁(s')‖_{X^{2k}_{η_}}`. -/
  A2_bound : ∃ C : ℝ, ∀ W1, IsMacroFamily (etaBar B.r) W1 → ∀ M : ℝ,
    (∀ s, 0 ≤ s → Real.exp (2 / 3 * omega Q.γ B.r * s) *
      XnNorm Wt (2 * P.k) P.etaLow (ϖ (2 * P.k) P.etaLow) (W1 s) ≤ M) →
    ∀ s, 0 ≤ s → XnNorm Wt (2 * P.k + 6) P.etaLow (ϖ (2 * P.k + 6) P.etaLow) (A2 W1 s) ≤
      C * Real.exp (-(P.lamS * s)) * M
  /-- (9.44a), first bound: `‖W₂(0)‖_{Xⁿ_{η̄}} ≲ₙ δ^{2/3}` on the ball of `Y` (9.36). -/
  A2_initial : ∀ n : ℕ, ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ W1, IsMacroFamily (etaBar B.r) W1 →
    (∀ s, 0 ≤ s → XnNorm Wt (2 * P.k) P.etaLow (ϖ (2 * P.k) P.etaLow) (W1 s) ≤
      (δ * Real.exp (-(omega Q.γ B.r * s))) ^ (2 / 3 : ℝ)) →
    XnNorm Wt n (etaBar B.r) (ϖ n (etaBar B.r)) (A2 W1 0) ≤ C * δ ^ (2 / 3 : ℝ)
  /-- **Uniform higher-order bounds on `W₂` and its time derivatives** over the ball (9.36)
  (inputs with `e^{(2/3)ωs}‖W₁(s)‖_{X^{2k}_{η_}} ≤ 1`; the decay weight was added 2026-11-17 by
  user decision: without it the field is not provable, see `exists_bridgeA2`), on finite time
  intervals: for every space order `n`, time order `j` and `T`, and bounds `M_i` on the lower
  time derivatives `‖∂_s^i W₁(s)‖_{X⁰_{η̄}}`,
  `i < j`, on `[0, T]`, `‖∂_s^j W₂(s)‖_{Xⁿ_{η̄}} ≤ C(n, j, T, M)` for `s ∈ [0, T]`. From (9.4) and
  (9.43a): `e^{sL_E}` is bounded on `Xⁿ_{η̄}` for finite `s` by (4.5c), `W₂(0)` is bounded by
  (9.44a), `K_k` has finite rank with regular range and is bounded by `‖W₁‖_{X⁰_{η_}}`
  (cf. (10.8)), and `∂_s^j W₂ = L_E ∂_s^{j−1} W₂ + K_k ∂_s^{j−1} W₁` involves the input only
  through `∂_s^i W₁`, `i < j`, in `X⁰` (so for `j ≤ 1` no condition beyond the ball is used).
  Added 2026-11-16 for `j ≤ 1`, extended to all `j` in integration round 4: `W₁ = F_E(F̃) − W₂`
  in the reformulation §10.1, so the bounds on all time derivatives of the output `W₁` that the
  fixed-point iteration needs (`MacroStability.SolutionBounds`) require them for `W₂`. The norms
  are finite: `∂_s^i W₁(s)`, `∂_s^j W₂(s)` (`s ≥ 0`) are macro-regular by the last clause of
  `IsMacroFamily` (since 2026-11-17; this excludes the counterexample W14-BR5, where a
  non-integrable `∂_s^i W₁(s)` made the hypothesis `≤ Min i` vacuous). -/
  A2_uniform : ∀ (n j : ℕ) (T : ℝ) (Min : ℕ → ℝ), ∃ C : ℝ,
    ∀ W1, IsMacroFamily (etaBar B.r) W1 →
    (∀ s, 0 ≤ s → Real.exp (2 / 3 * omega Q.γ B.r * s) *
      XnNorm Wt (2 * P.k) P.etaLow (ϖ (2 * P.k) P.etaLow) (W1 s) ≤ 1) →
    (∀ i < j, ∀ s ∈ Icc 0 T,
      XnNorm Wt 0 (etaBar B.r) (ϖ 0 (etaBar B.r)) (iterDtW i W1 s) ≤ Min i) →
    ∀ s ∈ Icc 0 T, XnNorm Wt n (etaBar B.r) (ϖ n (etaBar B.r)) (iterDtW j (A2 W1) s) ≤ C
  /-- **`L_E` is linear** (3.10), in the restricted form available for an operator built from
  `fderiv` (additive only on differentiable fields; `IsMacroRegular` includes `C^∞`). Added
  2026-11-17 (user decision): Proposition 9.6 (`fixedPoint_contraction`) needs the difference of
  two systems to satisfy the linear equation with `L_E` applied to the difference. -/
  LE_sub : ∀ f g, IsMacroRegular (etaBar B.r) f → IsMacroRegular (etaBar B.r) g →
    LE (f - g) = LE f - LE g
  /-- **`A₂` is linear** (9.4)–(9.5), in the restricted form: additive on macro families whose
  `X^{2k}_{η_}` norms decay like `e^{−(2/3)ωs}` (the class of Lemma 9.8; the unstable correction
  `∫₀^∞ e^{−s'L_E} Q K W₁(s') ds'` is a genuine integral only on decaying inputs). Added
  2026-11-17 (user decision): Proposition 9.6 (`fixedPoint_contraction`) needs
  `A₂(Ŵᵃ) − A₂(Ŵᵇ) = A₂(Ŵᵃ − Ŵᵇ)`, to be bounded by `A2_bound` applied to `Ŵᵃ − Ŵᵇ`. -/
  A2_sub : ∀ Wa Wb, IsMacroFamily (etaBar B.r) Wa → IsMacroFamily (etaBar B.r) Wb →
    (∃ M, ∀ s, 0 ≤ s → Real.exp (2 / 3 * omega Q.γ B.r * s) *
        XnNorm Wt (2 * P.k) P.etaLow (ϖ (2 * P.k) P.etaLow) (Wa s) ≤ M) →
    (∃ M, ∀ s, 0 ≤ s → Real.exp (2 / 3 * omega Q.γ B.r * s) *
        XnNorm Wt (2 * P.k) P.etaLow (ϖ (2 * P.k) P.etaLow) (Wb s) ≤ M) →
    ∀ s, 0 ≤ s → A2 (fun τ => Wa τ - Wb τ) s = A2 Wa s - A2 Wb s

namespace MacroStability

variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}
  (H : MacroStability B Q Wt P)

/-- `‖f‖²_{Z^{2k+2}} = ‖f‖²_{X^{2k+2}_{η_}} + ϖ' ‖f‖²_{X^{2k}_{η_}}` (9.7a). -/
def ZNormSq (f : MacroField) : ℝ :=
  XnInner Wt (2 * P.k + 2) P.etaLow (H.ϖ (2 * P.k + 2) P.etaLow) f f +
    H.ϖZ * XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) f f

/-- **The `Z^{2k+2}` energy identity** (BCGJVY (9.49)): along a macro family with locally
uniform bounds (`IsMacroFamilyLoc`, from `EnergyIdentity.lean`),
`d/ds ‖W‖²_{Z^{2k+2}} = 2(⟨∂_s W, W⟩_{X^{2k+2}_{η_}} + ϖ'⟨∂_s W, W⟩_{X^{2k}_{η_}})`. -/
theorem hasDerivAt_ZNormSq_bs {W : ℝ → MacroField} (hW : IsMacroFamilyLoc P.etaLow W)
    (s : ℝ) :
    HasDerivAt (fun τ => H.ZNormSq (W τ))
      (2 * (XnInner Wt (2 * P.k + 2) P.etaLow (H.ϖ (2 * P.k + 2) P.etaLow) (dtW W s) (W s) +
        H.ϖZ * XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (dtW W s) (W s))) s := by
  have e : 2 * P.k + 2 = 2 * (P.k + 1) := by ring
  have h1 := hasDerivAt_XnInner_even Wt (P.k + 1) (H.ϖ (2 * P.k + 2) P.etaLow) hW s
  have h2 := hasDerivAt_XnInner_even Wt P.k (H.ϖ (2 * P.k) P.etaLow) hW s
  rw [← e] at h1
  exact (h1.add (h2.const_mul H.ϖZ)).congr_deriv (by ring)

/-- `IsMacroFamilyLoc` is monotone in the decay exponent (`⟨X⟩ ≥ 1`); `IsSystem` provides it at
`η̄`, the `Z`-energy identity uses it at `η_ ≤ η̄`. -/
theorem _root_.KineticTheory.Implosion.IsMacroFamilyLoc.mono_eta {η η' : ℝ} (h : η ≤ η')
    {W : ℝ → MacroField} (hW : IsMacroFamilyLoc η' W) : IsMacroFamilyLoc η W := by
  refine ⟨hW.1, fun T n => lt_of_le_of_lt (lintegral_mono fun X => ?_) (hW.2 T n)⟩
  refine iSup₂_mono fun s _ => ENNReal.ofReal_le_ofReal ?_
  have hj : 1 ≤ bracket X := one_le_bracket X
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hj (by linarith))
    (by positivity)

/-- `‖W‖_{Xⁿ_η}` with the constants of `H`. -/
def X (n : ℕ) (η : ℝ) (W : MacroField) : ℝ := XnNorm Wt n η (H.ϖ n η) W

/-- `E_{k+1,η_}(W₁, F̃_m) = κ ‖W₁‖²_{Z^{2k+2}} + ‖F̃_m‖²_{Y^{2k+2}_{η_}}` (9.37a). -/
def energyLow (B' : Background) (s : ℝ) (W1 : MacroField) (Fm : PhaseFn) : ℝ :=
  kappa * H.ZNormSq W1 + B'.YkNorm Wt s P.ν (2 * P.k + 2) P.etaLow Fm ^ 2

/-- `E_{k+1,η̄}(W, F̃_m) = κ ‖W‖²_{X^{2k+2}_{η̄}} + ‖F̃_m‖²_{Y^{2k+2}_{η̄}}` (9.37b). -/
def energyBar (B' : Background) (s : ℝ) (W : MacroField) (Fm : PhaseFn) : ℝ :=
  kappa * H.X (2 * P.k + 2) (etaBar B.r) W ^ 2 +
    B'.YkNorm Wt s P.ν (2 * P.k + 2) (etaBar B.r) Fm ^ 2

/-- **The system (9.39)** with input `Ŵ₁` (output `(W₁, F̃_m)`), for the sibling `B'` and `ε₀`:
`∂_s W₁ = (L_{E,s} − K_k)W₁ + (L_{E,s} − L_E)W₂ − (I₁, I₂, −I₂)(F̃_m) − (C̄_s³E_U, C̄_s³E_P, 0)`,
`∂_s F̃_m = L_mic F̃_m − P_m[(V·∇_X + 2d_M + d̃_M)F̃_M] + ε_s⁻¹N(F̃, F̃) − P_m[M₁^{−1/2}E_M]`,
`W₂ = A₂(Ŵ₁)`, `F̃_M = F_M(W₁ + W₂)` (the OUTPUT `W₁`: with the input `Ŵ₁` the micro forcing
`P_m[V·∇_X F_M(Ŵ₁)]` loses a derivative of `Ŵ₁` and Propositions 9.5–9.6 fail; the extracted text
of (9.39b) is ambiguous here), `F̃ = F̃_m + F̃_M`. With `Ŵ₁ = W₁` this is (9.3).

The last conjunct `IsMacroFamilyLoc (etaBar B'.r) W1` (added 2026-11-16) is the time regularity
of `W₁` needed for the energy identity `d/ds‖W₁‖²_Z = 2⟨∂_sW₁, W₁⟩_Z` (9.49)
(`MacroStability.hasDerivAt_ZNormSq_bs`); `IsMacroFamily` alone does not give it. (The micro
side needs nothing new: `IsRegularFamily` has locally uniform bounds.) -/
def IsSystem (B' : Background) (ε₀ : ℝ) (W1hat W1 : ℝ → MacroField) (Fm : ℝ → PhaseFn) :
    Prop :=
  IsMacroFamily (etaBar B'.r) W1 ∧ IsRegularFamily (etaBar B'.r) Fm ∧
  (∀ s, 0 ≤ s → B'.projMicro s (Fm s) = Fm s ∧ IsRotInvariant (Fm s)) ∧
  (∀ s, 0 < s →
    (∀ X, HasDerivAt (fun τ => W1 τ X)
      (H.LEs B' s (W1 s) X - H.K (W1 s) X + (H.LEs B' s (H.A2 W1hat s) X - H.LE (H.A2 W1hat s) X)
        + B'.microForcing s (Fm s) X - B'.errorMacro s X) s) ∧
    ∀ X V, HasDerivAt (fun τ => Fm τ X V)
      (B'.Lmic Q ε₀ s (Fm s) X V - B'.macroForcing s (B'.FM s (W1 s + H.A2 W1hat s)) X V +
        (B'.eps Q ε₀ s)⁻¹ * B'.nonlinColl Q s (fun Y W => Fm s Y W + B'.FM s (W1 s +
          H.A2 W1hat s) Y W) (fun Y W => Fm s Y W + B'.FM s (W1 s + H.A2 W1hat s) Y W) X V -
        B'.errorForcing s X V) s) ∧
  IsMacroFamilyLoc (etaBar B'.r) W1

/-- **The system (9.39) on a finite interval `[0, T)`**: as `IsSystem`, with the equations
required only for `s ∈ (0, T)` and the micro/rotation conditions only for `s ∈ [0, T)` (the
regularity conditions are those of `IsSystem`: families on all of `ℝ`; a solution on `[0, T)`
of the persistence-of-regularity class is, on each `[0, T']`, `T' < T`, the restriction of such
a family). This is the setting of the bootstrap of BCGJVY §9.5 (`fixedPoint_invariant_on`). -/
def IsSystemOn (B' : Background) (ε₀ : ℝ) (W1hat W1 : ℝ → MacroField) (Fm : ℝ → PhaseFn)
    (T : ℝ) : Prop :=
  IsMacroFamily (etaBar B'.r) W1 ∧ IsRegularFamily (etaBar B'.r) Fm ∧
  (∀ s ∈ Ico 0 T, B'.projMicro s (Fm s) = Fm s ∧ IsRotInvariant (Fm s)) ∧
  (∀ s ∈ Ioo 0 T,
    (∀ X, HasDerivAt (fun τ => W1 τ X)
      (H.LEs B' s (W1 s) X - H.K (W1 s) X + (H.LEs B' s (H.A2 W1hat s) X - H.LE (H.A2 W1hat s) X)
        + B'.microForcing s (Fm s) X - B'.errorMacro s X) s) ∧
    ∀ X V, HasDerivAt (fun τ => Fm τ X V)
      (B'.Lmic Q ε₀ s (Fm s) X V - B'.macroForcing s (B'.FM s (W1 s + H.A2 W1hat s)) X V +
        (B'.eps Q ε₀ s)⁻¹ * B'.nonlinColl Q s (fun Y W => Fm s Y W + B'.FM s (W1 s +
          H.A2 W1hat s) Y W) (fun Y W => Fm s Y W + B'.FM s (W1 s + H.A2 W1hat s) Y W) X V -
        B'.errorForcing s X V) s) ∧
  IsMacroFamilyLoc (etaBar B'.r) W1

/-- A global solution of (9.39) solves it on every `[0, T)`. -/
theorem IsSystem.isSystemOn {B' : Background} {ε₀ : ℝ} {W1hat W1 : ℝ → MacroField}
    {Fm : ℝ → PhaseFn} (h : H.IsSystem B' ε₀ W1hat W1 Fm) (T : ℝ) :
    H.IsSystemOn B' ε₀ W1hat W1 Fm T :=
  ⟨h.1, h.2.1, fun s hs => h.2.2.1 s hs.1, fun s hs => h.2.2.2.1 s hs.1, h.2.2.2.2⟩

/-- The initial smallness (9.10) at scale `δ`. -/
def InitialSmall (B' : Background) (δ : ℝ) (W1in : MacroField) (Fmin : PhaseFn) : Prop :=
  H.X (2 * P.k + 2) P.etaLow W1in + B'.YkNorm Wt 0 P.ν (2 * P.k + 2) P.etaLow Fmin <
      δ ^ (1 / 2 : ℝ) ∧
    H.X (2 * P.k + 2) (etaBar B.r) W1in + B'.YkNorm Wt 0 P.ν (2 * P.k + 2) (etaBar B.r) Fmin <
      δ ^ (2 * ell) ∧
    H.X (2 * P.k) P.etaLow W1in < δ ^ (2 / 3 + ell)

/-- **Uniform higher-order bounds in space and time** for a solution `(W₁, F̃_m)` of (9.39), with
bound function `C_b(n, j, T)`: for `s ∈ [0, T]`,
`‖∂_s^j W₁(s)‖_{Xⁿ_{η̄}} + ‖∂_s^j F̃_m(s)‖_{Yⁿ_{η̄}} ≤ C_b(n, j, T)` (BCGJVY §10.2.4–10.2.5, the
uniform energy estimates (10.77) of the scheme for (10.1), Remark 10.3, and the equation for the
time derivatives). The solvability hypothesis `hsolve` of
`exists_fixedPoint_bs`/`nonlinear_stability` asks for these for every input `Ŵ₁` of the ball
(9.36) that obeys the same bounds (`InputBounds`), with one `C_b` chosen before `Ŵ₁` (added
2026-11-16 for `j ≤ 1`; all `j` since integration round 4): Propositions 9.5–9.6 control only
finitely many norms, and without uniform bounds in every order, in space and in time, the limit
of the fixed-point iteration need not be a macro family (`C^∞` in `(s, X)`, all `Xⁿ` norms
finite). -/
def SolutionBounds (B' : Background) (Cb : ℕ → ℕ → ℝ → ℝ) (W1 : ℝ → MacroField)
    (Fm : ℝ → PhaseFn) : Prop :=
  ∀ (n j : ℕ) (T : ℝ), ∀ s ∈ Icc 0 T,
    H.X n (etaBar B.r) (iterDtW j W1 s) + B'.YkNorm Wt s P.ν n (etaBar B.r) (iterDtF j Fm s) ≤
      Cb n j T

/-- **The input bounds** matching `SolutionBounds`: `‖∂_s^j Ŵ₁(s)‖_{Xⁿ_{η̄}} ≤ C_b(n, j, T)` for
`s ∈ [0, T]`. Time derivatives of order `j ≥ 2` of the output of (9.39) depend on those of the
input (through `∂_s^j W₂ = L_E ∂_s^{j−1}W₂ + K_k ∂_s^{j−1}Ŵ₁`), so bounds on them cannot be
uniform over the whole ball (9.36); they are uniform over the inputs obeying these bounds, which
the iteration preserves (`SolutionBounds.inputBounds`). -/
def InputBounds (Cb : ℕ → ℕ → ℝ → ℝ) (W1hat : ℝ → MacroField) : Prop :=
  ∀ (n j : ℕ) (T : ℝ), ∀ s ∈ Icc 0 T, H.X n (etaBar B.r) (iterDtW j W1hat s) ≤ Cb n j T

/-- The output of (9.39) obeys the input bounds with the same bound function (so the iterates of
the fixed-point map stay in the class of admissible inputs). -/
theorem SolutionBounds.inputBounds {B' : Background} {Cb : ℕ → ℕ → ℝ → ℝ}
    {W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (h : H.SolutionBounds B' Cb W1 Fm) :
    H.InputBounds Cb W1 := fun n j T s hs =>
  le_trans (le_add_of_nonneg_right (B'.YkNorm_nonneg_ml Wt _ _ _ _ _)) (h n j T s hs)

end MacroStability

end KineticTheory.Implosion

end
