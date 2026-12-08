import PDEResearchLib.KineticTheory.Landau.Implosion.Construction.RegularFamily.RfFamilyMicro
import PDEResearchLib.KineticTheory.Landau.Implosion.Construction.RegularFamily.ResidualExact
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaBar.BarMacro

/-!
# Construction (BCGJVY §10.1): the reformulation (10.1) ⇒ (9.39), auxiliary results

Part of `KineticTheory/Equations/Landau/Implosion/Construction.lean`, upstream of `Solution.lean`.
Ingredients of `isSystemOn_of_augmented`: a solution `F̃` of (10.1) with `g = 1` is, on `[0, T']`,
the restriction of a rotation-invariant regular family `G` (persistence clause of `LWPHolds`,
`rf_exists_family`), and `W₁ = F_E(G) − A₂(Ŵ₁)`, `F̃_m = P_m G` solve (9.39).

The framework-level facts about `F_E`, `P_m` of regular families (statements about the
decomposition of part C, not about Landau):
* `rf_FE_family` — `F_E` of a rotation-invariant regular family is a macro family with locally
  uniform bounds (proved: `RfFamilyJoint/Bounds/Coef/FE.lean`, `AugmentedDt.lean`;
  differentiation under `∫ dV`, Cauchy–Schwarz against `M₁^{1/2}pᵢ(V̊)`, rotation equivariance);
* `rf_projMicro_family` — `P_m` maps regular families to regular families and preserves rotation
  invariance (proved: `RfFamilyMicro.lean`);
* `rf_projMicro_residual_exact` — **Lemma 6.2 for families, exactly** (not modulo the
  macroscopic subspace as `projMicro_residual_bs`). The difference from `projMicro_residual_bs`
  is the identity `P_M[∂_s h − L_mic h] = 0` for micro regular families `h` (with the corrected
  `L_mic` (6.7a): `P_M[M₁^{−1/2}A'(M₁^{1/2}h)] = 0`, `A' = ∂_s + c̄_x X·∇_X + c̄_v V·∇_V` maps
  `span{pᵢ(V̊)}` into itself), plus `P_M L_M = 0`, `P_M N = 0`. Without it the micro equation of
  (9.39) for `P_m G` is only known up to an element `Σᵢ cᵢ(s, X)Φᵢ` of the macroscopic subspace.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion

/-! ### Rotation invariance -/

/-- If `f` is rotation invariant and `g` is rotation invariant, then `fun X V => f X V + g X V` is
rotation invariant. -/
theorem rf_isRotInvariant_add {f g : PhaseFn} (hf : IsRotInvariant f) (hg : IsRotInvariant g) :
    IsRotInvariant (fun X V => f X V + g X V) := fun R X V => by
  simp only [hf R X V, hg R X V]

/-- If `W` is a radially symmetric macroscopic field, then `-W` is a radially symmetric
macroscopic field. -/
theorem rf_isRadialMacro_neg {W : MacroField} (hW : IsRadialMacro W) : IsRadialMacro (-W) :=
  fun R X => by simp only [Pi.neg_apply, hW R X, Prod.neg_mk, Prod.fst_neg, Prod.snd_neg, map_neg]

/-- **`F_M` of a radial field is rotation invariant**: `C̄_s`, `M₁` are radial,
`Ū(RX) = RŪ(X)`, so `V̊(RX, RV) = RV̊(X, V)`; `Φ₀`, `Φ₄` are invariant and
`Σᵢ Uᵢ Φᵢ ∝ ⟪U, V̊⟫M₁^{1/2}` is invariant for `U(RX) = RU(X)`. -/
theorem rf_FM_rot {B' : Background} {W : MacroField}
    (hW : IsRadialMacro W) (s : ℝ) : IsRotInvariant (B'.FM s W) := by
  intro R X V
  have hM1 : B'.M1 s (R X) (R V) = B'.M1 s X V := by
    rw [B'.M1_eq_mu, B'.M1_eq_mu, Cs_rot, Vring_rot, mu_eq_gauss]
    simp [gauss]
  have hinner : ∀ u v : Vel 3, u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = ⟪u, v⟫ := by
    intro u v
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    ring
  set v := B'.Vring s X V
  set u := (W X).1
  have h1 := hinner (R u) (R v)
  have h2 := hinner u v
  rw [LinearIsometryEquiv.inner_map_map] at h1
  simp only [Background.FM, Background.basis, refPoly, hW R X, Vring_rot, hM1,
    LinearIsometryEquiv.norm_map]
  linear_combination (√kappa * √kappa * √(B'.M1 s X V)) * (h1 - h2)

/-! ### Framework-level helpers -/

/-- **`F_E` of a regular family** (framework; proved in `RfFamily*.lean`, `AugmentedDt.lean`,
`rf_FE_family_of`): for a rotation-invariant regular family `G`, `s ↦ F_E(G(s))` is a macro
family with locally uniform bounds. (`F_E(g)(X)` is a `V`-moment of `g(X, ·)` against
`M₁^{1/2}pᵢ(V̊)`, whose `X`-derivatives cost `⟨X⟩⁻¹` each and whose `s`-derivative is
bounded; Cauchy–Schwarz gives `⟨X⟩^{η+2n}|∇ⁿF_E(g)|² ≲ Σ_{k≤n} ⟨X⟩^{η+2k}‖∇ᵏ_X g(X, ·)‖²_{L²_V}`;
radial by the change of variables `V = RW`.)

**All time derivatives are needed** (since 2026-11-17, user decision, `IsRegularFamily` bounds
every `∂_s^j`; the persistence clause of `LWPHolds` gives this class). The earlier version, with
the class bounding only `∂_s^{≤1}` (locally uniformly in `s`), was false (W14-D13), while
`IsMacroFamily` asks for `C^∞` in `(s, X)`. Counterexample:
`G(s, X, V) = h(X) Σₖ aₖ(s) b(|V| − k)` (`h` radial Schwartz, `b` a bump in `(−¼, ¼)`, so `G` is
smooth, rotation invariant, locally a single term), `aₖ(s) = εₖ ψ((s − 2⁻ᵏ)/rₖ)` with
`rₖ = exp(−eᵏ)`, `εₖ = rₖ e^{−k²}`: the `j ≤ 1` bounds are
`Σₖ e^{−2k²} poly(k) < ∞`, but the mass moment `∫ G √M₁ dV` (a combination of the components of
`F_E(G)`) has second `s`-derivative `≳ e^{−k²} e^{eᵏ} e^{−Ck²} → ∞` at `s = 2⁻ᵏ → 0`, so it is not
`C²`. -/
theorem rf_FE_family {B B' : Background} (hB : B.Sibling B') {G : ℝ → PhaseFn}
    (hG : IsRegularFamily (etaBar B.r) G) (hrot : ∀ s, IsRotInvariant (G s)) :
    IsMacroFamily (etaBar B.r) (fun s => B'.FE s (G s)) ∧
      IsMacroFamilyLoc (etaBar B.r) (fun s => B'.FE s (G s)) :=
  rf_FE_family_of B' hG hrot

/-- **`P_m` of a regular family** (framework; proved in `RfFamilyMicro.lean`,
`rf_projMicro_regular`): `s ↦ P_m G(s) = G(s) − F_M(F_E G(s))` is a regular family, rotation
invariant if `G` is (`P_m G = G + Σᵢ(−cᵢ)Φᵢ` with the coefficients of `RfFamilyCoef.lean`).

**All time derivatives are needed** (class of 2026-11-17). The earlier version with the class
bounding only `∂_s^{≤1}` was false (W14-D13; same counterexample as `rf_FE_family`: if
`P_m G` and `G` were jointly smooth, so would be `F_M(F_E G)` and hence its coefficients `F_E G`,
by evaluation at five velocities where the `Φᵢ(s, X, ·)` are independent). -/
theorem rf_projMicro_family {B B' : Background} (hB : B.Sibling B') {G : ℝ → PhaseFn}
    (hG : IsRegularFamily (etaBar B.r) G) (hrot : ∀ s, IsRotInvariant (G s)) :
    IsRegularFamily (etaBar B.r) (fun s => B'.projMicro s (G s)) ∧
      ∀ s, IsRotInvariant (B'.projMicro s (G s)) := by
  refine ⟨rf_projMicro_regular B' hG, fun s => ?_⟩
  have hS : ∀ X, IsSchwartzFn (G s X) := (hG.isPhaseRegular s).schwartzFn
  have e : B'.projMicro s (G s) = fun X V => G s X V + B'.FM s (-B'.FE s (G s)) X V := by
    funext X V
    rw [Background.projMicro, ← B'.FM_FE s hS]
    simp only [Background.FM, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, PiLp.neg_apply]
    ring
  rw [e]
  exact rf_isRotInvariant_add (hrot s)
    (rf_FM_rot (rf_isRadialMacro_neg (rf_FE_rot B' (hrot s) s)) s)

/-- **Lemma 6.2 for families, exactly** (framework; proved in `ResidualExact.lean`): for a regular
family `G` and
`s > 0`, `P_m` of the residual of (2.23b) is
`∂_s P_m G − [L_mic P_m G − P_m[(V·∇_X + 2d_M + d̃_M)P_M G] + ε_s⁻¹N(G, G) − P_m[M₁^{−1/2}E_M]]`
(`projMicro_residual_bs` without the macroscopic remainder; see the module docstring). -/
theorem rf_projMicro_residual_exact (Q : CollisionOperator) {B B' : Background}
    (hB : B.Sibling B') {ε₀ : ℝ} {G : ℝ → PhaseFn} (hG : IsRegularFamily (etaBar B.r) G)
    {s : ℝ} (hs : 0 < s) (X V : Vel 3) :
    B'.projMicro s (B'.residual Q ε₀ G s) X V =
      deriv (fun τ => B'.projMicro τ (G τ) X V) s -
        (B'.Lmic Q ε₀ s (B'.projMicro s (G s)) X V -
          B'.macroForcing s (B'.projMacro s (G s)) X V +
          (B'.eps Q ε₀ s)⁻¹ * B'.nonlinColl Q s (G s) (G s) X V - B'.errorForcing s X V) :=
  ResExact.projMicro_residual_exact_re B' Q hG hs X V

/-! ### Elementary closure properties -/

/-- `∂_s^j (W + (−W')) = ∂_s^j W + (−∂_s^j W')` for jointly smooth families. -/
theorem rf_iterDtW_add_neg {W W' : ℝ → MacroField}
    (hW : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => W p.1 p.2))
    (hW' : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => W' p.1 p.2)) (j : ℕ) (s : ℝ) :
    iterDtW j (fun τ => W τ + -W' τ) s = iterDtW j W s + -iterDtW j W' s := by
  funext X
  have h1 : ContDiffAt ℝ j (fun τ => W τ X) s :=
    ((hW.comp (contDiff_id.prodMk contDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top)).contDiffAt
  have h2 : ContDiffAt ℝ j (fun τ => -W' τ X) s :=
    ((hW'.comp (contDiff_id.prodMk contDiff_const)).neg.of_le
      (WithTop.coe_le_coe.2 le_top)).contDiffAt
  simp only [iterDtW, Pi.add_apply, Pi.neg_apply]
  rw [iteratedDeriv_fun_add h1 h2, iteratedDeriv_fun_neg]

/-- **Macro families are closed under `W + (−W')`** (all clauses, incl. the time derivatives). -/
theorem rf_isMacroFamily_add_neg {η : ℝ} {W W' : ℝ → MacroField} (hW : IsMacroFamily η W)
    (hW' : IsMacroFamily η W') : IsMacroFamily η (fun s => W s + -W' s) := by
  refine ⟨hW.1.add hW'.1.neg, fun s => ⟨Background.isMacroRegular_add_bs (hW.2.1 s).1
      (Background.CrossAux.isMacroRegular_neg (hW'.2.1 s).1),
    Implosion.MacroStability.isRadialMacro_add_bs (hW.2.1 s).2 (rf_isRadialMacro_neg (hW'.2.1
        s).2)⟩, fun j s hs => ?_⟩
  rw [rf_iterDtW_add_neg hW.1 hW'.1]
  exact Background.isMacroRegular_add_bs (hW.2.2 j s hs)
    (Background.CrossAux.isMacroRegular_neg (hW'.2.2 j s hs))

/-- The constant family of a phase-regular function is a regular family (all time derivatives of
order `≥ 1` vanish). -/
theorem rf_isRegularFamily_const {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) :
    IsRegularFamily η (fun _ => g) := by
  refine ⟨hg.1.comp contDiff_snd, fun T α β m j => ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun X => lintegral_mono fun V => iSup₂_le fun s _ => ?_)
    (hg.2 α β m)
  rcases j with _ | j
  · simp
  · have h0 : iteratedDeriv (j + 1) (fun _ : ℝ => pdXV α β g X V) s = 0 := by
      simp [iteratedDeriv_succ']
    simp [h0]

/-! ### The regular family of a solution of (10.1) -/

section Family

variable {γ : ℝ} {hγ : 0 ≤ γ} {hc : LandauCoercive γ} {ht : LandauTrilinear γ} {B : Background}
  {Wt : SpatialWeight} {Par : Parameters B (landau γ hγ hc ht)}
  (H : MacroStability B (landau γ hγ hc ht) Wt Par)

/-- **The regular family of a solution** (persistence of regularity, `LWPHolds`): a solution of
(10.1) with `g = 1` on `[0, T)` in the class `≤ ζ₁`, from a phase-regular rotation-invariant
datum, agrees on `[0, T')` (and near each `s ∈ (0, T')`) with a rotation-invariant regular family
`G` (`IsRegularFamily`, all time derivatives) with `G(0) = F̃(0)`. (For `T ≤ 0` the constant
family of the datum.) -/
theorem rf_exists_family {ζ₁ ζ₂ c Cb : ℝ} (hL : LWPHolds H ζ₁ ζ₂ c Cb) {B' : Background}
    (hB : B.Sibling B') {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1) {W1hat : ℝ → MacroField}
    (hW1hat : IsMacroFamily (etaBar B.r) W1hat)
    (hball : ∀ s, 0 ≤ s → H.X (2 * Par.k) Par.etaLow (W1hat s) <
      (B'.eps (landau γ hγ hc ht) ε₀ s) ^ (2 / 3 : ℝ))
    {T : ℝ} {Ft : ℝ → PhaseFn} (hsol : IsAugmentedSolutionOn H B' ε₀ 1 W1hat T Ft)
    (hcl : ∀ s ∈ Ico 0 T, ykL Wt B' Par s (Ft s) ≤ ζ₁)
    (hreg0 : IsPhaseRegular (etaBar B.r) (Ft 0)) (hrot0 : IsRotInvariant (Ft 0))
    {T' : ℝ} (hT' : T' < T) :
    ∃ G : ℝ → PhaseFn, IsRegularFamily (etaBar B.r) G ∧ (∀ s, IsRotInvariant (G s)) ∧
      G 0 = Ft 0 ∧ (∀ s ∈ Ico 0 T', G s = Ft s) ∧ ∀ s ∈ Ioo 0 T', ∀ᶠ τ in 𝓝 s, G τ = Ft τ := by
  by_cases hT : 0 < T
  · obtain ⟨-, -, -, -, hwp, -⟩ := hL
    obtain ⟨-, -, -, hpers⟩ := hwp 1 (Or.inr rfl) ε₀ hε₀ hε₁ B' hB W1hat hW1hat
      (fun _ => hball)
    obtain ⟨G, hG, hGF, hGrot⟩ := hpers T Ft hsol hcl (max T' 0) (max_lt hT' hT)
    refine ⟨G, hG, hGrot hrot0, hGF 0 ⟨le_rfl, le_max_right _ _⟩,
      fun s hs => hGF s ⟨hs.1, hs.2.le.trans (le_max_left _ _)⟩, fun s hs => ?_⟩
    filter_upwards [Ioo_mem_nhds hs.1 (lt_of_lt_of_le hs.2 (le_max_left T' 0))] with τ hτ
    exact hGF τ ⟨hτ.1.le, hτ.2.le⟩
  · refine ⟨fun _ => Ft 0, rf_isRegularFamily_const hreg0, fun _ => hrot0, rfl,
      fun s hs => absurd hT (not_not.2 (by linarith [hs.1, hs.2])), fun s hs => ?_⟩
    exact absurd hT (not_not.2 (by linarith [hs.1, hs.2]))

end Family

end KineticTheory.Landau.Implosion

end
