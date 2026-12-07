import PDEResearchLib.KineticTheory.Implosion.MicroLinear.Transport
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.RegularTime
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.LinBasis
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.BasisTransport
import PDEResearchLib.KineticTheory.Implosion.Calculus.SymbolCalculusTime

/-!
# Lemma 6.2 modulo the macroscopic subspace (auxiliary for `Bootstrap/Setup/SystemAux.lean`)

BCGJVY (arXiv 2602.05981), proof of Lemma 6.2. For `F̃(τ) = F̃_m(τ) + F_M(W(τ))` with `F̃_m` a
regular family and `W` smooth, the micro part of the residual of (2.23b) equals
`∂_s P_m F̃ − [L_mic P_m F̃ − P_m[(V·∇_X + 2d_M + d̃_M)P_M F̃] + ε_s⁻¹N(F̃, F̃)
− P_m[M₁^{−1/2}E_M]]` up to `Σᵢ cᵢΦᵢ` (`projMicro_residual_rm`, with the residual written out).
Ingredients:

* the moments `aᵢ(τ, Y) = ⟨F̃(τ, Y), Φᵢ(τ, Y)⟩` are differentiable in `τ` (`hasDerivAt_moment_time`,
  with the time-uniform bounds of regular families) and in `Y` (`FMAux.LDX_mul`), using the bounds
  of `Φᵢ` on time windows (`SymCalcT.basis_time_bound`);
* `L_M` ignores macroscopic parts (`Background.linColl_sub_macro_lb`, from `L_MΦᵢ = 0`);
* `A'Φᵢ − (d_M + d̃_M + (3/2)c̄_v)Φᵢ ∈ span{Φⱼ}` (`Background.basis_ss_span_bt`).
-/

open MeasureTheory Real Set Finset
open scoped ContDiff

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos one_le_bracket)

namespace Background

variable (B : Background)

/-! ### Bounds on the basis at fixed times -/

/-- There exists `K : ℝ` such that `K` is nonnegative and for every `τ ∈ Icc (-T) T`, for every `Y
V`, the absolute value of `pdXV α 0 (B.basis i τ) Y V` is bounded above by `K`. -/
theorem basis_le_rm (i : Fin 5) (T : ℝ) (α : MI) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ τ ∈ Icc (-T) T, ∀ Y V, |pdXV α 0 (B.basis i τ) Y V| ≤ K := by
  obtain ⟨K, a, hK, ha, h⟩ := SymCalcT.basis_time_bound B T i α 0 0 (by norm_num)
  refine ⟨K, hK, fun τ hτ Y V => ?_⟩
  have h1 := h τ hτ Y V
  rw [iteratedDeriv_zero] at h1
  refine h1.trans ?_
  have e1 : (bracket Y)⁻¹ ^ α.abs ≤ 1 :=
    pow_le_one₀ (by have := bracket_pos Y; positivity)
      (inv_le_one_of_one_le₀ (one_le_bracket Y))
  have e2 : Real.exp (-(a * ‖V - B.Ubar Y‖ ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := sq_nonneg ‖V - B.Ubar Y‖; nlinarith)
  calc K * (bracket Y)⁻¹ ^ α.abs * Real.exp (-(a * ‖V - B.Ubar Y‖ ^ 2)) ≤ K * 1 * 1 := by
        gcongr
    _ = K := by ring

/-- There exists `K : ℝ` such that `K` is nonnegative and for every `τ ∈ Icc (-T) T`, for every `Y
V`, the absolute value of `deriv (fun σ => B.basis i σ Y V) τ` is bounded above by `K`. -/
theorem dbasis_le_rm (i : Fin 5) (T : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ τ ∈ Icc (-T) T, ∀ Y V, |deriv (fun σ => B.basis i σ Y V) τ| ≤ K := by
  obtain ⟨K, a, hK, ha, h⟩ := SymCalcT.basis_time_bound B T i 0 0 1 le_rfl
  refine ⟨K, hK, fun τ hτ Y V => ?_⟩
  have h1 := h τ hτ Y V
  rw [iteratedDeriv_one] at h1
  simp only [pdXV] at h1
  refine h1.trans ?_
  have e2 : Real.exp (-(a * ‖V - B.Ubar Y‖ ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := sq_nonneg ‖V - B.Ubar Y‖; nlinarith)
  calc K * (bracket Y)⁻¹ ^ (0 : MI).abs * Real.exp (-(a * ‖V - B.Ubar Y‖ ^ 2)) ≤ K * 1 * 1 := by
        gcongr
        simp [MI.abs]
    _ = K := by ring

/-- `B.FM s W X` is a Schwartz function. -/
theorem isSchwartzFn_FM_rm (s : ℝ) (W : MacroField) (X : Vel 3) :
    IsSchwartzFn (B.FM s W X) := by
  have h : B.FM s W X = ∑ i, fmCoef (W X) i • B.basis i s X := by
    funext V; rw [FM_eq_sum]; simp
  rw [h]
  refine Finset.induction_on (s := Finset.univ) ?_ ?_
  · exact ⟨0, rfl⟩
  · intro i S hi ih
    rw [Finset.sum_insert hi]
    exact ((B.isSchwartzFn_basis_lb i s X).smul_lb _).add_lb ih

/-! ### The moments `⟨F̃_m + F_M(W), Φᵢ⟩` -/

/-- The moment splits into the `F̃_m`-moment and the coordinate `cᵢ(W)`. -/
theorem pairV_add_FM_rm {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) (i : Fin 5) (τ : ℝ)
    (W : MacroField) (X : Vel 3) :
    pairV (fun U => f U + B.FM τ W X U) (B.basis i τ X) =
      (∫ V, f V * B.basis i τ X V) + fmCoef (W X) i := by
  rw [← B.pairV_FM τ W X i]
  unfold pairV
  simp only [add_mul]
  exact integral_add (B.integrable_mul_basis_of_schwartz hf i τ X) (B.integrable_FM_mul τ W X i)

/-- **Time-differentiability of the moments** of `F̃_m + F_M(W)` at fixed `X`. -/
theorem differentiableAt_moment_time_rm {η : ℝ} {Fm : ℝ → PhaseFn}
    (hFm : IsRegularFamily η Fm) {W : ℝ → MacroField}
    (hW : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => W p.1 p.2)) (i : Fin 5) (s : ℝ) (X : Vel 3) :
    DifferentiableAt ℝ (fun τ => pairV (fun U => Fm τ X U + B.FM τ (W τ) X U)
      (B.basis i τ X)) s := by
  have e : (fun τ => pairV (fun U => Fm τ X U + B.FM τ (W τ) X U) (B.basis i τ X)) =
      fun τ => (∫ V, Fm τ X V * B.basis i τ X V) + fmCoef (W τ X) i := funext fun τ =>
    B.pairV_add_FM_rm ((hFm.isPhaseRegular τ).schwartzFn X) i τ (W τ) X
  rw [e]
  obtain ⟨K₁, hK₁, h₁⟩ := B.basis_le_rm i (|s| + 1) 0
  obtain ⟨K₂, hK₂, h₂⟩ := B.dbasis_le_rm i (|s| + 1)
  have hball : ∀ τ ∈ Metric.ball s 1, τ ∈ Icc (-(|s| + 1)) (|s| + 1) := fun τ hτ => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    constructor <;> cases abs_cases s <;> linarith
  have hm := hasDerivAt_moment_time hFm (G := fun τ => B.basis i τ) (SymCalcT.smT_basis B i)
    (K := max K₁ K₂) (N := 0) fun τ hτ V => by
      refine ⟨?_, ?_⟩
      · have := h₁ τ (hball τ hτ) X V
        simp only [pdXV] at this
        rw [pow_zero, mul_one]; exact this.trans (le_max_left _ _)
      · rw [pow_zero, mul_one]; exact (h₂ τ (hball τ hτ) X V).trans (le_max_right _ _)
  have hc : DifferentiableAt ℝ (fun τ => fmCoef (W τ X) i) s := by
    have hWX : DifferentiableAt ℝ (fun τ => W τ X) s :=
      ((hW.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) s
    exact (fmCoefL_bs i).differentiableAt.comp s hWX
  exact hm.differentiableAt.add hc

/-- **Space-differentiability of the moments** of `F̃_m(s) + F_M(W(s))`. -/
theorem differentiableAt_moment_space_rm {η : ℝ} {Fm : ℝ → PhaseFn}
    (hFm : IsRegularFamily η Fm) {W : ℝ → MacroField}
    (hW : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => W p.1 p.2)) (i : Fin 5) (s : ℝ) (X : Vel 3) :
    DifferentiableAt ℝ (fun Y => pairV (fun U => Fm s Y U + B.FM s (W s) Y U)
      (B.basis i s Y)) X := by
  have e : (fun Y => pairV (fun U => Fm s Y U + B.FM s (W s) Y U) (B.basis i s Y)) =
      fun Y => FMAux.Iv (fun Y V => Fm s Y V * B.basis i s Y V) Y + fmCoef (W s Y) i :=
    funext fun Y => B.pairV_add_FM_rm ((hFm.isPhaseRegular s).schwartzFn Y) i s (W s) Y
  rw [e]
  have hGb : ∀ (X₀ : Vel 3) (a : MI), ∃ C, ∀ Y ∈ Metric.ball X₀ 1, ∀ W,
      |pdXV a 0 (B.basis i s) Y W| ≤ C * bracket W ^ (2 * (a.abs + 2)) := fun X₀ a => by
    obtain ⟨K, hK, h⟩ := B.basis_le_rm i |s| a
    refine ⟨K, fun Y _ V => (h s ⟨neg_abs_le s, le_abs_self s⟩ Y V).trans ?_⟩
    exact le_mul_of_one_le_right hK (one_le_pow₀ (one_le_bracket V))
  have hL := FMAux.LDX_mul (hFm.isPhaseRegular s) (FMAux.sm_basis B i s) hGb
  have hc : DifferentiableAt ℝ (fun Y => fmCoef (W s Y) i) X := by
    have hWX : DifferentiableAt ℝ (fun Y => W s Y) X :=
      ((hW.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) X
    exact (fmCoefL_bs i).differentiableAt.comp X hWX
  exact (hL.differentiable X).add hc

/-! ### The identity -/

/-- `(τ, Y, U) ↦ F_M(W(τ))(Y, U)` is smooth. -/
theorem contDiff_FM_rm {W : ℝ → MacroField}
    (hW : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => W p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => B.FM p.1 (W p.1) p.2.1 p.2.2) := by
  have e : (fun p : ℝ × Vel 3 × Vel 3 => B.FM p.1 (W p.1) p.2.1 p.2.2) = fun p =>
      ∑ i, fmCoef (W p.1 p.2.1) i * B.basis i p.1 p.2.1 p.2.2 :=
    funext fun p => B.FM_eq_sum _ _ _ _
  rw [e]
  exact ContDiff.sum fun i _ => ((fmCoefL_bs i).contDiff.comp
    (hW.comp (contDiff_fst.prodMk contDiff_snd.fst))).mul (SymCalcT.smT_basis B i)

/-- If `(fun p : ℝ × Vel 3 × Vel 3 => G p.1 p.2.1 p.2.2)` is smooth, then `fun τ => G τ X V` is
differentiable at `s` and `fun Y => G s Y V` is differentiable at `X` and `G s X` is
differentiable at `V`. -/
theorem diff3_rm {G : ℝ → PhaseFn}
    (hG : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => G p.1 p.2.1 p.2.2)) (s : ℝ) (X V : Vel 3) :
    DifferentiableAt ℝ (fun τ => G τ X V) s ∧ DifferentiableAt ℝ (fun Y => G s Y V) X ∧
      DifferentiableAt ℝ (G s X) V :=
  ⟨((hG.comp (contDiff_id.prodMk (contDiff_const (c := (X, V))))).differentiable
      (by simp)) s,
    ((hG.comp ((contDiff_const (c := s)).prodMk (contDiff_id.prodMk
      (contDiff_const (c := V))))).differentiable (by simp)) X,
    ((hG.comp ((contDiff_const (c := s)).prodMk ((contDiff_const (c := X)).prodMk
      contDiff_id))).differentiable (by simp)) V⟩

/-- **BCGJVY Lemma 6.2 modulo the macroscopic subspace**, for `F̃ = F̃_m + F_M(W)` (given as `F`
with `hF`) and the residual of (2.23b) written out (the definition of `Background.residual`). -/
theorem projMicro_residual_rm (Q : CollisionOperator) {η ε₀ : ℝ} {Fm : ℝ → PhaseFn}
    {W : ℝ → MacroField} (hFm : IsRegularFamily η Fm)
    (hW : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => W p.1 p.2)) {F : ℝ → PhaseFn}
    (hF : F = fun τ Y U => Fm τ Y U + B.FM τ (W τ) Y U) (s : ℝ) (X : Vel 3) :
    ∃ c : Fin 5 → ℝ, ∀ V,
      B.projMicro s (fun Y U => deriv (fun τ => F τ Y U) s + B.transport (F s) Y U +
          (B.dM s Y U - 3 / 2 * B.cv) * F s Y U -
          (B.eps Q ε₀ s)⁻¹ * (B.linColl Q s (F s) Y U + B.nonlinColl Q s (F s) (F s) Y U) +
          (√(B.M1 s Y U))⁻¹ * B.errorM s Y U) X V =
        deriv (fun τ => B.projMicro τ (F τ) X V) s -
          (B.Lmic Q ε₀ s (B.projMicro s (F s)) X V - B.macroForcing s (B.projMacro s (F s)) X V +
            (B.eps Q ε₀ s)⁻¹ * B.nonlinColl Q s (F s) (F s) X V - B.errorForcing s X V) +
        ∑ i, c i * B.basis i s X V := by
  have hFsm : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => F p.1 p.2.1 p.2.2) := by
    rw [hF]; exact hFm.1.add (B.contDiff_FM_rm hW)
  set a : Fin 5 → ℝ → Vel 3 → ℝ := fun i τ Y => pairV (F τ Y) (B.basis i τ Y) with hadef
  have hat : ∀ i, DifferentiableAt ℝ (fun τ => a i τ X) s := fun i => by
    simp only [hadef, hF]; exact B.differentiableAt_moment_time_rm hFm hW i s X
  have hax : ∀ i, DifferentiableAt ℝ (fun Y => a i s Y) X := fun i => by
    simp only [hadef, hF]; exact B.differentiableAt_moment_space_rm hFm hW i s X
  have hΦ := fun i => diff3_rm (SymCalcT.smT_basis B i) s X
  choose d hd using fun i => B.basis_ss_span_bt i s X
  set g := B.projMicro s (F s) with hg
  set h := B.projMacro s (F s) with hh
  set R : PhaseFn := fun Y U => deriv (fun τ => F τ Y U) s + B.transport (F s) Y U +
    (B.dM s Y U - 3 / 2 * B.cv) * F s Y U -
    (B.eps Q ε₀ s)⁻¹ * (B.linColl Q s (F s) Y U + B.nonlinColl Q s (F s) (F s) Y U) +
    (√(B.M1 s Y U))⁻¹ * B.errorM s Y U with hR
  set Pa : PhaseFn := fun Y W => freeTransport g Y W - B.dMtilde s Y W * g Y W
  set Qf : PhaseFn := fun Y W => freeTransport h Y W + (2 * B.dM s Y W + B.dMtilde s Y W) * h Y W
  set Ef : PhaseFn := fun Y W => (√(B.M1 s Y W))⁻¹ * B.errorM s Y W
  refine ⟨fun j => -pairV (R X) (B.basis j s X) + deriv (fun τ => a j τ X) s +
    B.cx * fderiv ℝ (a j s) X X + (∑ i, a i s X * d i j) + pairV (Pa X) (B.basis j s X) +
    pairV (Qf X) (B.basis j s X) + pairV (Ef X) (B.basis j s X), fun V => ?_⟩
  obtain ⟨hFt, hFx, hFv⟩ := diff3_rm hFsm s X V
  -- the time derivative of `P_m F̃`
  have hD : HasDerivAt (fun τ => B.projMicro τ (F τ) X V) (deriv (fun τ => F τ X V) s -
      ∑ i, (deriv (fun τ => a i τ X) s * B.basis i s X V +
        a i s X * deriv (fun τ => B.basis i τ X V) s)) s :=
    hFt.hasDerivAt.sub (HasDerivAt.fun_sum fun i _ =>
      (hat i).hasDerivAt.mul ((hΦ i V).1.hasDerivAt))
  -- `L_M` ignores the macroscopic part
  have hSch : IsSchwartzFn (F s X) := by
    have : F s X = Fm s X + B.FM s (W s) X := by rw [hF]; rfl
    rw [this]; exact ((hFm.isPhaseRegular s).schwartzFn X).add_lb (B.isSchwartzFn_FM_rm s (W s) X)
  have hL : B.linColl Q s g X V = B.linColl Q s (F s) X V :=
    B.linColl_sub_macro_lb Q s hSch (fun i => a i s X) (fun _ => rfl) V
  -- derivatives of `P_M F̃ = Σᵢ aᵢ Φᵢ`
  have hhx : HasFDerivAt (fun Y => h Y V) (∑ i, (a i s X • fderiv ℝ (fun Y => B.basis i s Y V) X +
      B.basis i s X V • fderiv ℝ (a i s) X)) X :=
    HasFDerivAt.fun_sum fun i _ => (hax i).hasFDerivAt.mul (hΦ i V).2.1.hasFDerivAt
  have hhv : HasFDerivAt (h X) (∑ i, a i s X • fderiv ℝ (B.basis i s X) V) V :=
    HasFDerivAt.fun_sum fun i _ => ((hΦ i V).2.2.hasFDerivAt).const_mul (a i s X)
  have hgx : fderiv ℝ (fun Y => g Y V) X = fderiv ℝ (fun Y => F s Y V) X -
      ∑ i, (a i s X • fderiv ℝ (fun Y => B.basis i s Y V) X +
        B.basis i s X V • fderiv ℝ (a i s) X) := (hFx.hasFDerivAt.sub hhx).fderiv
  have hgv : fderiv ℝ (g X) V = fderiv ℝ (F s X) V -
      ∑ i, a i s X • fderiv ℝ (B.basis i s X) V := (hFv.hasFDerivAt.sub hhv).fderiv
  have hft : freeTransport h X V = (∑ i, (a i s X • fderiv ℝ (fun Y => B.basis i s Y V) X +
      B.basis i s X V • fderiv ℝ (a i s) X)) V := by
    unfold freeTransport; rw [hhx.fderiv]
  have hss : ∑ i, a i s X * (deriv (fun τ => B.basis i τ X V) s +
      B.cx * fderiv ℝ (fun Y => B.basis i s Y V) X X + B.cv * fderiv ℝ (B.basis i s X) V V -
      (B.dM s X V + B.dMtilde s X V + 3 / 2 * B.cv) * B.basis i s X V) =
      ∑ i, a i s X * ∑ j, d i j * B.basis j s X V :=
    Finset.sum_congr rfl fun i _ => by rw [hd i V]
  rw [show B.projMicro s R X V = R X V - ∑ j, pairV (R X) (B.basis j s X) * B.basis j s X V
    from rfl, hD.deriv,
    show B.Lmic Q ε₀ s g X V = (B.eps Q ε₀ s)⁻¹ * B.linColl Q s g X V -
      (B.transport g X V + (B.dM s X V - 3 / 2 * B.cv) * g X V) +
      ∑ j, pairV (Pa X) (B.basis j s X) * B.basis j s X V from rfl,
    show B.macroForcing s h X V = Qf X V - ∑ j, pairV (Qf X) (B.basis j s X) * B.basis j s X V
      from rfl,
    show B.errorForcing s X V = Ef X V - ∑ j, pairV (Ef X) (B.basis j s X) * B.basis j s X V
      from rfl, hL]
  have hgX : g X V = F s X V - h X V := rfl
  have hhX : h X V = ∑ i, a i s X * B.basis i s X V := rfl
  have eR : R X V = deriv (fun τ => F τ X V) s + (fderiv ℝ (fun Y => F s Y V) X (V + B.cx • X) +
      fderiv ℝ (F s X) V (B.cv • V)) + (B.dM s X V - 3 / 2 * B.cv) * F s X V -
      (B.eps Q ε₀ s)⁻¹ * (B.linColl Q s (F s) X V + B.nonlinColl Q s (F s) (F s) X V) +
      (√(B.M1 s X V))⁻¹ * B.errorM s X V := rfl
  have eTg : B.transport g X V = fderiv ℝ (fun Y => g Y V) X (V + B.cx • X) +
      fderiv ℝ (g X) V (B.cv • V) := rfl
  have eQ : Qf X V = freeTransport h X V + (2 * B.dM s X V + B.dMtilde s X V) * h X V := rfl
  have eE : Ef X V = (√(B.M1 s X V))⁻¹ * B.errorM s X V := rfl
  set A1 := ∑ i, a i s X * fderiv ℝ (fun Y => B.basis i s Y V) X V
  set A2 := ∑ i, a i s X * fderiv ℝ (fun Y => B.basis i s Y V) X X
  set B1 := ∑ i, B.basis i s X V * fderiv ℝ (a i s) X V
  set B2 := ∑ i, B.basis i s X V * fderiv ℝ (a i s) X X
  set C1 := ∑ i, a i s X * fderiv ℝ (B.basis i s X) V V
  set D1 := ∑ i, deriv (fun τ => a i τ X) s * B.basis i s X V
  set D2 := ∑ i, a i s X * deriv (fun τ => B.basis i τ X V) s
  set H := ∑ i, a i s X * B.basis i s X V
  have e1 : ∀ v : Vel 3, (∑ i, (a i s X • fderiv ℝ (fun Y => B.basis i s Y V) X +
      B.basis i s X V • fderiv ℝ (a i s) X)) v = ∑ i, a i s X *
        fderiv ℝ (fun Y => B.basis i s Y V) X v + ∑ i, B.basis i s X V * fderiv ℝ (a i s) X v := by
    intro v
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib]
  have e1' : (∑ i, (a i s X • fderiv ℝ (fun Y => B.basis i s Y V) X +
      B.basis i s X V • fderiv ℝ (a i s) X)) (V + B.cx • X) = A1 + B.cx * A2 + B1 + B.cx * B2 := by
    rw [e1]
    simp only [map_add, map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib, A1, A2, B1, B2,
      Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : (∑ i, a i s X • fderiv ℝ (B.basis i s X) V) (B.cv • V) = B.cv * C1 := by
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      map_smul, C1, Finset.mul_sum]
  have e4 : ∑ i, (deriv (fun τ => a i τ X) s * B.basis i s X V +
      a i s X * deriv (fun τ => B.basis i τ X V) s) = D1 + D2 := Finset.sum_add_distrib
  have hss' : D2 + B.cx * A2 + B.cv * C1 - (B.dM s X V + B.dMtilde s X V + 3 / 2 * B.cv) * H =
      ∑ j, (∑ i, a i s X * d i j) * B.basis j s X V := by
    have hdd : ∑ i, a i s X * ∑ j, d i j * B.basis j s X V =
        ∑ j, (∑ i, a i s X * d i j) * B.basis j s X V := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [← hdd, ← hss]
    simp only [D2, A2, C1, H, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e5 : ∑ j, (-pairV (R X) (B.basis j s X) + deriv (fun τ => a j τ X) s +
      B.cx * fderiv ℝ (a j s) X X + (∑ i, a i s X * d i j) + pairV (Pa X) (B.basis j s X) +
      pairV (Qf X) (B.basis j s X) + pairV (Ef X) (B.basis j s X)) * B.basis j s X V =
      -(∑ j, pairV (R X) (B.basis j s X) * B.basis j s X V) + D1 + B.cx * B2 +
        (∑ j, (∑ i, a i s X * d i j) * B.basis j s X V) +
        (∑ j, pairV (Pa X) (B.basis j s X) * B.basis j s X V) +
        (∑ j, pairV (Qf X) (B.basis j s X) * B.basis j s X V) +
        (∑ j, pairV (Ef X) (B.basis j s X) * B.basis j s X V) := by
    simp only [D1, B2, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e6 : fderiv ℝ (fun Y => F s Y V) X (V + B.cx • X) =
      fderiv ℝ (fun Y => F s Y V) X V + B.cx * fderiv ℝ (fun Y => F s Y V) X X := by
    rw [map_add, map_smul, smul_eq_mul]
  have e7 : fderiv ℝ (F s X) V (B.cv • V) = B.cv * fderiv ℝ (F s X) V V := by
    rw [map_smul, smul_eq_mul]
  rw [eR, eTg, hgx, hgv, eQ, hft, eE, hgX, hhX, sub_apply, sub_apply, e1', e2, e4, e5, e6, e7,
    e1 V]
  linear_combination hss'

end Background

end KineticTheory.Implosion
