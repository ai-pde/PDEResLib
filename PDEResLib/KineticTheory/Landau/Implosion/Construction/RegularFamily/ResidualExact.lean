import PDEResLib.KineticTheory.Landau.Implosion.Bridge.MomentIdentity.MacroResidual

/-!
# Lemma 6.2 for regular families, exactly (auxiliary for `rf_projMicro_residual_exact`)

BCGJVY (arXiv 2602.05981), Lemma 6.2. `projMicro_residual_rm` (`Bootstrap/Setup/ResidualMicro.lean`)
gives, for a regular family `G`, the identity `P_m R = e + Σᵢ cᵢ Φᵢ` at `(s, X)`, where `R` is the
residual of (2.23b) and `e` the right-hand side of (6.7b) for `P_m G`. Here `cᵢ = 0`
(`projMicro_residual_exact_re`): pairing with `Φₖ`, `⟨P_m R, Φₖ⟩ = 0` and `⟨e, Φₖ⟩ = 0`
(`pair_rhs_basis`).

This file imports only `Bridge/MomentIdentity/MacroMicro.lean`,
`Bridge/MomentIdentity/MacroResidual.lean` (home of `MacroId.residual_moment`), not
`Bridge/MomentIdentity/MacroIdentity.lean`: the latter reaches
`FluidEquations.Euler.Compressible.Implosion.LinearStability.Main`, whose
`FluidEquations.CompressibleEuler.Implosion.Background` makes `Background` ambiguous in the
construction files (`open FluidEquations.CompressibleEuler.Implosion`).

Proof of `⟨e, Φₖ⟩ = 0`. Freeze the macroscopic part: with a cutoff `χ = 1` on `B(X, 1)`,
`G̃(τ) = G(τ) + F_M(−χ F_E(G(s)))` is a regular family (`isMacroRegular_of_compact`) with
`G̃(s) = P_m G(s)` on `B(X, 1)`. The moment identity of the residual of `G̃` against
`Φₖ = M₁^{1/2}pₖ(V̊)` (`MacroId.residual_moment`) has all moments of `G̃(s)` vanishing near `X`, so
`⟨R(G̃), Φₖ⟩ = ∂_s⟨G, Φₖ⟩ + ⟨V·∇_X(M₁^{1/2}P_m G), pₖ(V̊)⟩ + ⟨E_M, pₖ(V̊)⟩`. Pointwise,
`e = R(G̃) − Σᵢ ∂_s⟨G, Φᵢ⟩Φᵢ − P_M[(V·∇_X − d̃_M)P_m G] + P_m[…] + ε_s⁻¹(N(g, g) − N(G, G))
− P_M[M₁^{−1/2}E_M]`, and `M₁^{1/2}(V·∇_X − d̃_M)g = V·∇_X(M₁^{1/2}g)`: everything cancels.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open MacroId (qpsi vMom tMom residual_moment)

namespace ResExact

/-! ### The basis polynomials as quadratic weights -/

/-- The coefficients of `pₖ = qpsi (bα k) (bβ k) (bγ k)`. -/
def bα : Fin 5 → ℝ := ![1, 0, 0, 0, -3 / √6]

/-- The five vector coefficients of the hydrodynamic basis in normalized velocity coordinates. -/
def bβ : Fin 5 → Vel 3 := ![0, √kappa • EuclideanSpace.single 0 1,
  √kappa • EuclideanSpace.single 1 1, √kappa • EuclideanSpace.single 2 1, 0]

/-- The five scalar quadratic coefficients of the hydrodynamic basis. -/
def bγ : Fin 5 → ℝ := ![0, 0, 0, 0, kappa / √6]

/-- `refPoly k v` equals `qpsi (bα k) (bβ k) (bγ k) v`. -/
theorem refPoly_eq_qpsi (k : Fin 5) (v : Vel 3) :
    refPoly k v = qpsi (bα k) (bβ k) (bγ k) v := by
  fin_cases k <;>
    simp [refPoly, qpsi, bα, bβ, bγ, inner_smul_left, EuclideanSpace.inner_single_left]
  ring

variable (B : Background)

/-- `B.basis k τ Y V` equals `√(B.M1 τ Y V) * qpsi (bα k) (bβ k) (bγ k) (B.Vring τ Y V)`. -/
theorem basis_eq_qpsi (k : Fin 5) (τ : ℝ) (Y V : Vel 3) :
    B.basis k τ Y V = √(B.M1 τ Y V) * qpsi (bα k) (bβ k) (bγ k) (B.Vring τ Y V) := by
  rw [Background.basis, refPoly_eq_qpsi, mul_comm]

/-! ### Elementary facts on `F_M`, `F_E`, `P_m` -/

/-- `B.FM τ 0 Y U` vanishes. -/
theorem FM_zero (τ : ℝ) (Y U : Vel 3) : B.FM τ 0 Y U = 0 := by
  simp [Background.FM]

/-- `F_M(W)` at `Y` depends only on `W(Y)`, linearly. -/
theorem FM_of_eq_neg {W W' : MacroField} {Y : Vel 3} (h : W Y = -W' Y) (τ : ℝ) (U : Vel 3) :
    B.FM τ W Y U = -B.FM τ W' Y U := by
  simp only [Background.FM, h, Prod.fst_neg, Prod.snd_neg, PiLp.neg_apply]; ring

/-- `Background.fmCoef` commutes with negation. -/
theorem fmCoef_neg (v : Vel 3 × ℝ × ℝ) (i : Fin 5) :
    Background.fmCoef (-v) i = -Background.fmCoef v i := by
  fin_cases i <;> simp [Background.fmCoef] <;> ring

/-- The coordinates of `F_E(g)` are the moments `⟨g, Φᵢ⟩`. -/
theorem fmCoef_FE {s : ℝ} {g : PhaseFn} (hg : ∀ Y, IsSchwartzFn (g Y)) (Y : Vel 3) (i : Fin 5) :
    Background.fmCoef (B.FE s g Y) i = pairV (g Y) (B.basis i s Y) := by
  rw [← B.pairV_FM s (B.FE s g) Y i, B.FM_FE s hg]
  exact B.pairV_sum_basis (fun j ↦ pairV (g Y) (B.basis j s Y)) s Y i

/-- `∫ (P_m f) Φₖ = 0` whenever the integrand is integrable. -/
theorem integral_projMicro_basis {s : ℝ} {f : PhaseFn} {X : Vel 3} {k : Fin 5}
    (hi : Integrable (fun V ↦ B.projMicro s f X V * B.basis k s X V)) :
    ∫ V, B.projMicro s f X V * B.basis k s X V = 0 := by
  have hM := B.integrable_sum_basis_mul_bs s X (fun i ↦ pairV (f X) (B.basis i s X)) k
  have e : ∀ V, B.projMicro s f X V * B.basis k s X V = f X V * B.basis k s X V -
      (∑ i, pairV (f X) (B.basis i s X) * B.basis i s X V) * B.basis k s X V := fun V ↦ by
    simp only [Background.projMicro, Background.projMacro]; ring
  have hf : Integrable (fun V ↦ f X V * B.basis k s X V) :=
    (hi.add hM).congr (Eventually.of_forall fun V ↦ by simp only [Pi.add_apply]; rw [e V]; ring)
  have h2 : ∫ V, (∑ i, pairV (f X) (B.basis i s X) * B.basis i s X V) * B.basis k s X V =
      ∫ V, f X V * B.basis k s X V :=
    B.pairV_sum_basis (fun i ↦ pairV (f X) (B.basis i s X)) s X k
  simp_rw [e]
  rw [integral_sub hf hM, h2, sub_self]

/-- `N(f, f)Φₖ` is integrable with integral `0` (conservation). -/
theorem nonlin_basis (Q : CollisionOperator) (s : ℝ) {f : PhaseFn} (X : Vel 3)
    (hf : IsSchwartzFn (f X)) (k : Fin 5) :
    Integrable (fun V ↦ B.nonlinColl Q s f f X V * B.basis k s X V) ∧
      ∫ V, B.nonlinColl Q s f f X V * B.basis k s X V = 0 := by
  obtain ⟨h1, h2⟩ := B.pairV_nonlinSym_bs Q s X hf hf k
  have e : ∀ V, B.nonlinColl Q s f f X V * B.basis k s X V = 1 / 2 *
      ((B.nonlinColl Q s f f X V + B.nonlinColl Q s f f X V) * B.basis k s X V) := fun V ↦ by
    ring
  refine ⟨(h1.const_mul (1 / 2)).congr (Eventually.of_forall fun V ↦ (e V).symm), ?_⟩
  simp_rw [e]
  rw [integral_const_mul]
  have h2' : ∫ V, (B.nonlinColl Q s f f X V + B.nonlinColl Q s f f X V) * B.basis k s X V = 0 :=
    h2
  rw [h2', mul_zero]

/-! ### The right-hand side of (6.7b) -/

/-- The right-hand side `e` of (6.7b) for `P_m G` at `(s, X, V)`, moved to the left:
`∂_s P_m G − [L_mic P_m G − P_m[(V·∇_X + 2d_M + d̃_M)P_M G] + ε_s⁻¹N(G, G) − P_m[M₁^{−1/2}E_M]]`. -/
def rhs (Q : CollisionOperator) (ε₀ : ℝ) (G : ℝ → PhaseFn) (s : ℝ) (X V : Vel 3) : ℝ :=
  deriv (fun τ ↦ B.projMicro τ (G τ) X V) s -
    (B.Lmic Q ε₀ s (B.projMicro s (G s)) X V -
      B.macroForcing s (B.projMacro s (G s)) X V +
      (B.eps Q ε₀ s)⁻¹ * B.nonlinColl Q s (G s) (G s) X V - B.errorForcing s X V)

/-- Time derivative of the microscopic projection as a difference with the basis terms (step in the
proof of `pair_rhs_basis`). -/
private theorem pair_rhs_basis_hdiff {B : Background} {η : ℝ} {G : ℝ → PhaseFn}
    (hG : IsRegularFamily η G) {s : ℝ} {X : Vel 3} {χ : ContDiffBump X}
    (hχ_def : χ = ⟨1, 2, one_pos, one_lt_two⟩) {w : MacroField}
    (hw_def : w = (⇑χ) • (-(B.FE s (G s)))) {Gt : ℝ → PhaseFn}
    (hGtdef : Gt = fun τ Y U ↦ G τ Y U + B.FM τ w Y U) {A : Fin 5 → ℝ → ℝ}
    (hA_def : A = fun i τ ↦ pairV (G τ X) (B.basis i τ X)) (hAd : ∀ i, DifferentiableAt ℝ (A i) s)
    (hcoef : ∀ i, Background.fmCoef (w X) i = -A i s) :
    ∀ V, deriv (fun τ ↦ B.projMicro τ (G τ) X V) s = deriv (fun τ ↦ Gt τ X V) s - ∑ i, deriv (A i) s
    * B.basis i s X V := by
  subst hA_def hGtdef hw_def hχ_def
  set χ : ContDiffBump X := ⟨1, 2, one_pos, one_lt_two⟩ with hχ_def
  set w : MacroField := (⇑χ) • (-(B.FE s (G s))) with hw_def
  set Gt : ℝ → PhaseFn := fun τ Y U ↦ G τ Y U + B.FM τ w Y U with hGtdef
  set A : Fin 5 → ℝ → ℝ := fun i τ ↦ pairV (G τ X) (B.basis i τ X) with hA_def
  intro V
  have hGd := (Background.diff3_rm hG.1 s X V).1
  have hΦd : ∀ i, DifferentiableAt ℝ (fun τ ↦ B.basis i τ X V) s := fun i ↦
    B.differentiableAt_basis_time_bs i s X V
  have hP : HasDerivAt (fun τ ↦ B.projMicro τ (G τ) X V) (deriv (fun τ ↦ G τ X V) s -
      ∑ i, (deriv (A i) s * B.basis i s X V + A i s * deriv (fun τ ↦ B.basis i τ X V) s)) s :=
    hGd.hasDerivAt.sub (HasDerivAt.fun_sum fun i _ ↦
      (hAd i).hasDerivAt.mul ((hΦd i).hasDerivAt))
  have hT : HasDerivAt (fun τ ↦ Gt τ X V) (deriv (fun τ ↦ G τ X V) s +
      ∑ i, Background.fmCoef (w X) i * deriv (fun τ ↦ B.basis i τ X V) s) s := by
    refine (hGd.hasDerivAt.add (HasDerivAt.fun_sum fun i _ ↦
      (hΦd i).hasDerivAt.const_mul (Background.fmCoef (w X) i))).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ ?_)
    simp only [hGtdef]
    rw [B.FM_eq_sum]
    rfl
  rw [hP.deriv, hT.deriv]
  simp only [hcoef, neg_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  ring

/-- The space derivative of `√M₁ * G̃`, times `ψ`, in terms of the basis function (step in the proof
of `pair_rhs_basis`). -/
private theorem pair_rhs_basis_hPaV {B : Background} {η : ℝ} {s : ℝ} {X : Vel 3}
    {k : Fin 5} {Gt : ℝ → PhaseFn}
    (hGt : IsRegularFamily η Gt) {g : Vel 3 → Vel 3 → ℝ} (hgX : g X = Gt s X)
    (hev : ∀ U, (fun Y ↦ g Y U) =ᶠ[𝓝 X] fun Y ↦ Gt s Y U) {ψ : Vel 3 → ℝ}
    (hψ : ψ = qpsi (bα k) (bβ k) (bγ k)) {Pa : PhaseFn}
    (hPa : Pa = fun Y W ↦ freeTransport g Y W - B.dMtilde s Y W * g Y W) :
    ∀ V, fderiv ℝ (fun Y ↦ √(B.M1 s Y V) * Gt s Y V) X V * ψ (B.Vring s X V) = Pa X V * B.basis k s
    X V := by
  intro V
  have hm : HasFDerivAt (fun Y ↦ B.M1 s Y V) (fderiv ℝ (fun Y ↦ B.M1 s Y V) X) X :=
    ((B.contDiff_M1.comp ((contDiff_const (c := s)).prodMk (contDiff_id.prodMk
      (contDiff_const (c := V))))).differentiable (by simp) X).hasFDerivAt
  have hf : HasFDerivAt (fun Y ↦ Gt s Y V) (fderiv ℝ (fun Y ↦ Gt s Y V) X) X :=
    (Background.diff3_rm hGt.1 s X V).2.1.hasFDerivAt
  have hm1 := B.M1_pos s X V
  have hsq := hm.sqrt hm1.ne'
  have hlog := hm.log hm1.ne'
  have hft : freeTransport g X V = fderiv ℝ (fun Y ↦ Gt s Y V) X V := by
    unfold freeTransport; rw [(hev V).fderiv_eq]
  have hdmt : B.dMtilde s X V =
      -(1 / 2) * ((B.M1 s X V)⁻¹ * fderiv ℝ (fun Y ↦ B.M1 s Y V) X V) := by
    have h := hlog.fderiv
    simp only [Background.dMtilde, freeTransport]
    rw [h]
    simp
  have hgXV : g X V = Gt s X V := congrFun hgX V
  have hprod : HasFDerivAt (fun Y ↦ √(B.M1 s Y V) * Gt s Y V) _ X := hsq.mul hf
  rw [hprod.fderiv]
  simp only [hPa]
  rw [hft, hdmt, hgXV, basis_eq_qpsi]
  simp only [add_apply, smul_apply, smul_eq_mul, hψ]
  have hq := Real.sqrt_pos.2 hm1
  have hinv : (B.M1 s X V)⁻¹ = (√(B.M1 s X V) ^ 2)⁻¹ := by rw [Real.sq_sqrt hm1.le]
  rw [hinv]
  field_simp
  ring

/-- **`⟨e, Φₖ⟩ = 0`** for the right-hand side `e` of (6.7b) of a regular family (see the module
docstring), provided `eΦₖ` is integrable. -/
theorem pair_rhs_basis (Q : CollisionOperator) {η ε₀ : ℝ} {G : ℝ → PhaseFn}
    (hG : IsRegularFamily η G) {s : ℝ} (hs : 0 ≤ s) (X : Vel 3) (k : Fin 5)
    (hi : Integrable (fun V ↦ rhs B Q ε₀ G s X V * B.basis k s X V)) :
    ∫ V, rhs B Q ε₀ G s X V * B.basis k s X V = 0 := by
  have hs0 : 0 ≤ s := hs
  have hGr : ∀ τ, IsPhaseRegular η (G τ) := hG.isPhaseRegular
  have hGS : ∀ τ Y, IsSchwartzFn (G τ Y) := fun τ Y ↦ (hGr τ).schwartzFn Y
  -- the frozen macroscopic part, cut off near `X`
  let χ : ContDiffBump X := ⟨1, 2, one_pos, one_lt_two⟩
  set w : MacroField := (⇑χ) • (-(B.FE s (G s))) with hw
  have hwc : ContDiff ℝ ∞ w :=
    χ.contDiff.smul (MacroId.contDiff_FE' B hs0 (hGr s)).neg
  have hwk : HasCompactSupport w := χ.hasCompactSupport.smul_right
  have hwr : IsMacroRegular η w := isMacroRegular_of_compact hwc hwk η
  have hball : ∀ Y ∈ Metric.ball X 1, w Y = -B.FE s (G s) Y := fun Y hY ↦ by
    change χ Y • (-B.FE s (G s) Y) = _
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hY), one_smul]
  set Gt : ℝ → PhaseFn := fun τ Y U ↦ G τ Y U + B.FM τ w Y U with hGtdef
  have hGt : IsRegularFamily η Gt := B.isRegularFamily_add_FM_bs hG hwr
  set g := B.projMicro s (G s) with hg
  have hgt : ∀ Y ∈ Metric.ball X 1, ∀ U, Gt s Y U = g Y U := fun Y hY U ↦ by
    simp only [hGtdef, hg, Background.projMicro]
    rw [FM_of_eq_neg B (hball Y hY) s U, B.FM_FE s (hGS s)]; ring
  have hX1 : X ∈ Metric.ball X 1 := Metric.mem_ball_self one_pos
  have hgX : g X = Gt s X := funext fun U ↦ (hgt X hX1 U).symm
  have hev : ∀ U, (fun Y ↦ g Y U) =ᶠ[𝓝 X] fun Y ↦ Gt s Y U := fun U ↦ by
    filter_upwards [Metric.ball_mem_nhds X one_pos] with Y hY using (hgt Y hY U).symm
  have hgS : IsSchwartzFn (g X) := hgX ▸ (hGt.isPhaseRegular s).schwartzFn X
  -- the moments of `G̃(s)` vanish near `X`
  have hp0 : ∀ Y ∈ Metric.ball X 1, ∀ i, pairV (Gt s Y) (B.basis i s Y) = 0 := by
    intro Y hY i
    have h := B.pairV_add_FM_rm (hGS s Y) i s w Y
    rw [hball Y hY, fmCoef_neg, fmCoef_FE B (hGS s)] at h
    exact h.trans (add_neg_cancel _)
  have hv0 : ∀ (α : ℝ) (β : Vel 3) (γ : ℝ), ∀ Y ∈ Metric.ball X 1,
      vMom B s (Gt s) (qpsi α β γ) Y = 0 := by
    intro α β γ Y hY
    obtain ⟨d, hd⟩ := MacroId.sqrtM1_qpsi_eq B α β γ
    have e : ∀ V, √(B.M1 s Y V) * Gt s Y V * qpsi α β γ (B.Vring s Y V) =
        ∑ i, d i * (Gt s Y V * B.basis i s Y V) := fun V ↦ by
      rw [mul_right_comm, hd, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hint : ∀ i, Integrable (fun V ↦ Gt s Y V * B.basis i s Y V) := fun i ↦
      B.integrable_mul_basis_of_schwartz ((hGt.isPhaseRegular s).schwartzFn Y) i s Y
    simp only [vMom]
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ ↦ (hint i).const_mul (d i)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul]
    have h := hp0 Y hY i
    unfold pairV at h
    rw [h, mul_zero]
  have hv0X : ∀ (α : ℝ) (β : Vel 3) (γ : ℝ), vMom B s (Gt s) (qpsi α β γ) X = 0 :=
    fun α β γ ↦ hv0 α β γ X hX1
  have hfd : ∀ (α : ℝ) (β : Vel 3) (γ : ℝ), fderiv ℝ (vMom B s (Gt s) (qpsi α β γ)) X = 0 := by
    intro α β γ
    have h : vMom B s (Gt s) (qpsi α β γ) =ᶠ[𝓝 X] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds X one_pos] with Y hY using hv0 α β γ Y hY
    rw [h.fderiv_eq]
    exact fderiv_const_apply 0
  -- the time derivatives
  set ψ := qpsi (bα k) (bβ k) (bγ k) with hψ
  set A : Fin 5 → ℝ → ℝ := fun i τ ↦ pairV (G τ X) (B.basis i τ X) with hA
  have hv1 : ∀ τ, vMom B τ (Gt τ) ψ X = A k τ + Background.fmCoef (w X) k := fun τ ↦ by
    have h := B.pairV_add_FM_rm (hGS τ X) k τ w X
    refine Eq.trans ?_ h
    simp only [vMom, pairV, hGtdef]
    refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
    simp only [basis_eq_qpsi, hψ]
    ring
  have hdv : deriv (fun τ ↦ vMom B τ (Gt τ) ψ X) s = deriv (A k) s := by
    rw [show (fun τ ↦ vMom B τ (Gt τ) ψ X) = fun τ ↦ A k τ + Background.fmCoef (w X) k from
      funext hv1, deriv_add_const]
  have hW0 : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 ↦ (fun _ : ℝ ↦ (0 : MacroField)) p.1 p.2) :=
    contDiff_const
  have hAd : ∀ i, DifferentiableAt ℝ (A i) s := fun i ↦ by
    have h := B.differentiableAt_moment_time_rm hG (W := fun _ : ℝ ↦ (0 : MacroField)) hW0 i s X
    simpa only [FM_zero, add_zero] using h
  have hcoef : ∀ i, Background.fmCoef (w X) i = -A i s := fun i ↦ by
    rw [hball X hX1, fmCoef_neg, fmCoef_FE B (hGS s)]
  have hdiff : ∀ V, deriv (fun τ ↦ B.projMicro τ (G τ) X V) s = deriv (fun τ ↦ Gt τ X V) s - ∑ i,
      deriv (A i) s * B.basis i s X V := pair_rhs_basis_hdiff hG rfl rfl hGtdef rfl hAd hcoef
  -- the free transport of the micro part: `M₁^{1/2}(V·∇_X − d̃_M)g = V·∇_X(M₁^{1/2}g)`
  set Pa : PhaseFn := fun Y W ↦ freeTransport g Y W - B.dMtilde s Y W * g Y W with hPa
  have hPaV : ∀ V, fderiv ℝ (fun Y ↦ √(B.M1 s Y V) * Gt s Y V) X V * ψ (B.Vring s X V) = Pa X V *
      B.basis k s X V := pair_rhs_basis_hPaV hGt hgX hev hψ hPa
  -- `G̃(s)` and `g` agree near `X`
  have hgXV : ∀ V, Gt s X V = g X V := fun V ↦ (congrFun hgX V).symm
  have htr : ∀ V, B.transport (Gt s) X V = B.transport g X V := fun V ↦ by
    simp only [Background.transport]; rw [(hev V).fderiv_eq, hgX]
  have hlin : ∀ V, B.linColl Q s (Gt s) X V = B.linColl Q s g X V := fun V ↦ by
    simp only [Background.linColl]; rw [hgX]
  have hnl : ∀ V, B.nonlinColl Q s (Gt s) (Gt s) X V = B.nonlinColl Q s g g X V := fun V ↦ by
    simp only [Background.nonlinColl]; rw [hgX]
  -- the pointwise decomposition of `e`
  set Qf : PhaseFn := fun Y W ↦ freeTransport (B.projMacro s (G s)) Y W +
    (2 * B.dM s Y W + B.dMtilde s Y W) * B.projMacro s (G s) Y W with hQf
  set Ef : PhaseFn := fun Y W ↦ (√(B.M1 s Y W))⁻¹ * B.errorM s Y W with hEf
  set ε := (B.eps Q ε₀ s)⁻¹ with hε
  have hpt : ∀ V, rhs B Q ε₀ G s X V = B.residual Q ε₀ Gt s X V -
      ∑ i, deriv (A i) s * B.basis i s X V - B.projMacro s Pa X V + B.projMicro s Qf X V +
      ε * (B.nonlinColl Q s g g X V - B.nonlinColl Q s (G s) (G s) X V) -
      B.projMacro s Ef X V := by
    intro V
    have e1 : B.Lmic Q ε₀ s g X V = ε * B.linColl Q s g X V -
        (B.transport g X V + (B.dM s X V - 3 / 2 * B.cv) * g X V) + B.projMacro s Pa X V := rfl
    have e2 : B.macroForcing s (B.projMacro s (G s)) X V = B.projMicro s Qf X V := rfl
    have e3 : B.errorForcing s X V = Ef X V - B.projMacro s Ef X V := rfl
    have e4 : B.residual Q ε₀ Gt s X V = deriv (fun τ ↦ Gt τ X V) s + B.transport (Gt s) X V +
        (B.dM s X V - 3 / 2 * B.cv) * Gt s X V -
        ε * (B.linColl Q s (Gt s) X V + B.nonlinColl Q s (Gt s) (Gt s) X V) + Ef X V := rfl
    simp only [rhs]
    rw [e1, e2, e3, e4, hdiff V, htr V, hlin V, hnl V, hgXV V]
    ring
  -- integrability of the pieces
  obtain ⟨iR, eR⟩ := residual_moment B Q ε₀ hGt hs X (bα k) (bβ k) (bγ k)
  have i1 : Integrable (fun V ↦ B.residual Q ε₀ Gt s X V * B.basis k s X V) :=
    iR.congr (Eventually.of_forall fun V ↦ by simp only [basis_eq_qpsi]; ring)
  have i2 := B.integrable_sum_basis_mul_bs s X (fun i ↦ deriv (A i) s) k
  have i3 : Integrable (fun V ↦ B.projMacro s Pa X V * B.basis k s X V) :=
    B.integrable_sum_basis_mul_bs s X (fun i ↦ pairV (Pa X) (B.basis i s X)) k
  obtain ⟨i5, v5⟩ := nonlin_basis B Q s X hgS k
  obtain ⟨i6, v6⟩ := nonlin_basis B Q s X (hGS s X) k
  have i7 : Integrable (fun V ↦ B.projMacro s Ef X V * B.basis k s X V) :=
    B.integrable_sum_basis_mul_bs s X (fun i ↦ pairV (Ef X) (B.basis i s X)) k
  have i4 : Integrable (fun V ↦ B.projMicro s Qf X V * B.basis k s X V) := by
    refine (((((hi.sub i1).add i2).add i3).sub ((i5.sub i6).const_mul ε)).add i7).congr
      (Eventually.of_forall fun V ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hpt V]
    ring
  -- the values
  have v1 : ∫ V, B.residual Q ε₀ Gt s X V * B.basis k s X V =
      deriv (A k) s + tMom B s (Gt s) ψ X + ∫ V, B.errorM s X V * ψ (B.Vring s X V) := by
    rw [integral_congr_ae (Eventually.of_forall fun V ↦ show
      B.residual Q ε₀ Gt s X V * B.basis k s X V =
        √(B.M1 s X V) * B.residual Q ε₀ Gt s X V * qpsi (bα k) (bβ k) (bγ k) (B.Vring s X V)
      by rw [basis_eq_qpsi]; ring), eR]
    simp only [hv0X, hfd, zero_apply, mul_zero, add_zero]
    simp only [← hψ, hdv]
  have v2 : ∫ V, (∑ i, deriv (A i) s * B.basis i s X V) * B.basis k s X V = deriv (A k) s :=
    B.pairV_sum_basis (fun i ↦ deriv (A i) s) s X k
  have v3 : ∫ V, B.projMacro s Pa X V * B.basis k s X V = pairV (Pa X) (B.basis k s X) :=
    B.pairV_sum_basis (fun i ↦ pairV (Pa X) (B.basis i s X)) s X k
  have v4 := integral_projMicro_basis B i4
  have v7 : ∫ V, B.projMacro s Ef X V * B.basis k s X V = pairV (Ef X) (B.basis k s X) :=
    B.pairV_sum_basis (fun i ↦ pairV (Ef X) (B.basis i s X)) s X k
  have vt : tMom B s (Gt s) ψ X = pairV (Pa X) (B.basis k s X) :=
    integral_congr_ae (Eventually.of_forall hPaV)
  have ve : ∫ V, B.errorM s X V * ψ (B.Vring s X V) = pairV (Ef X) (B.basis k s X) := by
    refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
    have hq : √(B.M1 s X V) ≠ 0 := (Real.sqrt_pos.2 (B.M1_pos s X V)).ne'
    simp only [hEf, basis_eq_qpsi, hψ]
    field_simp
  calc ∫ V, rhs B Q ε₀ G s X V * B.basis k s X V
      = ∫ V, (B.residual Q ε₀ Gt s X V * B.basis k s X V -
          (∑ i, deriv (A i) s * B.basis i s X V) * B.basis k s X V -
          B.projMacro s Pa X V * B.basis k s X V + B.projMicro s Qf X V * B.basis k s X V +
          ε * (B.nonlinColl Q s g g X V * B.basis k s X V -
            B.nonlinColl Q s (G s) (G s) X V * B.basis k s X V) -
          B.projMacro s Ef X V * B.basis k s X V) :=
        integral_congr_ae (Eventually.of_forall fun V ↦ by simp only [hpt V]; ring)
    _ = 0 := by
        have j1 : Integrable (fun V ↦ B.residual Q ε₀ Gt s X V * B.basis k s X V -
            (∑ i, deriv (A i) s * B.basis i s X V) * B.basis k s X V) := i1.sub i2
        have j2 : Integrable (fun V ↦ B.residual Q ε₀ Gt s X V * B.basis k s X V -
            (∑ i, deriv (A i) s * B.basis i s X V) * B.basis k s X V -
            B.projMacro s Pa X V * B.basis k s X V) := j1.sub i3
        have j3 : Integrable (fun V ↦ B.residual Q ε₀ Gt s X V * B.basis k s X V -
            (∑ i, deriv (A i) s * B.basis i s X V) * B.basis k s X V -
            B.projMacro s Pa X V * B.basis k s X V + B.projMicro s Qf X V * B.basis k s X V) :=
          j2.add i4
        have j56 : Integrable (fun V ↦ B.nonlinColl Q s g g X V * B.basis k s X V -
            B.nonlinColl Q s (G s) (G s) X V * B.basis k s X V) := i5.sub i6
        have j4 : Integrable (fun V ↦ ε * (B.nonlinColl Q s g g X V * B.basis k s X V -
            B.nonlinColl Q s (G s) (G s) X V * B.basis k s X V)) := j56.const_mul ε
        have j5 : Integrable (fun V ↦ B.residual Q ε₀ Gt s X V * B.basis k s X V -
            (∑ i, deriv (A i) s * B.basis i s X V) * B.basis k s X V -
            B.projMacro s Pa X V * B.basis k s X V + B.projMicro s Qf X V * B.basis k s X V +
            ε * (B.nonlinColl Q s g g X V * B.basis k s X V -
              B.nonlinColl Q s (G s) (G s) X V * B.basis k s X V)) := j3.add j4
        rw [integral_sub j5 i7, integral_add j3 j4, integral_add j2 i4, integral_sub j1 i3,
          integral_sub i1 i2, integral_const_mul, integral_sub i5 i6, v1, v2, v3, v4, v5, v6,
          v7, vt, ve]
        ring

/-- **Lemma 6.2 for regular families, exactly**: the remainder `Σᵢ cᵢΦᵢ` of
`projMicro_residual_rm` vanishes (pair with `Φₖ`: `⟨P_m R, Φₖ⟩ = 0`, `⟨e, Φₖ⟩ = 0`). -/
theorem projMicro_residual_exact_re (Q : CollisionOperator) {η ε₀ : ℝ} {G : ℝ → PhaseFn}
    (hG : IsRegularFamily η G) {s : ℝ} (hs : 0 < s) (X V : Vel 3) :
    B.projMicro s (B.residual Q ε₀ G s) X V = rhs B Q ε₀ G s X V := by
  have hW0 : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 ↦ (fun _ : ℝ ↦ (0 : MacroField)) p.1 p.2) :=
    contDiff_const
  have hF0 : G = fun τ Y U ↦ G τ Y U + B.FM τ ((fun _ : ℝ ↦ (0 : MacroField)) τ) Y U := by
    funext τ Y U; rw [FM_zero, add_zero]
  obtain ⟨c, hc⟩ := B.projMicro_residual_rm Q (ε₀ := ε₀) hG hW0 hF0 s X
  have hc' : ∀ U, B.projMicro s (B.residual Q ε₀ G s) X U =
      rhs B Q ε₀ G s X U + ∑ i, c i * B.basis i s X U := fun U ↦ hc U
  have hck : ∀ k, c k = 0 := by
    intro k
    -- `RΦₖ` is integrable (the moment identity for `G`)
    obtain ⟨iR, -⟩ := residual_moment B Q ε₀ hG hs.le X (bα k) (bβ k) (bγ k)
    have i1 : Integrable (fun U ↦ B.residual Q ε₀ G s X U * B.basis k s X U) :=
      iR.congr (Eventually.of_forall fun U ↦ by simp only [basis_eq_qpsi]; ring)
    have hM := B.integrable_sum_basis_mul_bs s X
      (fun i ↦ pairV (B.residual Q ε₀ G s X) (B.basis i s X)) k
    have iP : Integrable (fun U ↦ B.projMicro s (B.residual Q ε₀ G s) X U * B.basis k s X U) :=
      (i1.sub hM).congr (Eventually.of_forall fun U ↦ by
        simp only [Pi.sub_apply, Background.projMicro, Background.projMacro]; ring)
    have iC := B.integrable_sum_basis_mul_bs s X c k
    have ie : Integrable (fun U ↦ rhs B Q ε₀ G s X U * B.basis k s X U) :=
      (iP.sub iC).congr (Eventually.of_forall fun U ↦ by
        simp only [Pi.sub_apply, hc' U]; ring)
    have h0 := pair_rhs_basis B Q hG hs.le X k ie
    have hP0 := integral_projMicro_basis B iP
    have hC : ∫ U, (∑ i, c i * B.basis i s X U) * B.basis k s X U = c k :=
      B.pairV_sum_basis c s X k
    have e : ∀ U, B.projMicro s (B.residual Q ε₀ G s) X U * B.basis k s X U =
        rhs B Q ε₀ G s X U * B.basis k s X U +
          (∑ i, c i * B.basis i s X U) * B.basis k s X U := fun U ↦ by rw [hc' U]; ring
    have ie' : Integrable (fun U ↦ rhs B Q ε₀ G s X U * B.basis k s X U) := ie
    rw [integral_congr_ae (Eventually.of_forall e), integral_add ie' iC, h0, hC,
      zero_add] at hP0
    exact hP0
  rw [hc' V]
  simp [hck]

end ResExact

end KineticTheory.Landau.Implosion

end
