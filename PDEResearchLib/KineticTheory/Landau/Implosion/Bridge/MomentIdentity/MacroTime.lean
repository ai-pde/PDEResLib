import PDEResearchLib.KineticTheory.Landau.Implosion.Bridge.MomentIdentity.MacroMoments
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.RegularTime
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.BasisTransport
import PDEResearchLib.KineticTheory.Implosion.Calculus.SymbolCalculusTime
import PDEResearchLib.KineticTheory.Implosion.MicroLinear.Helpers

/-!
# The moment identity (3.11): the time derivative of the moments

For a regular family `F̃` and a quadratic weight `ψ(w) = α + β·w + γ|w|²` (`qpsi`),
`τ ↦ ∫ M₁^{1/2}F̃ ψ(V̊)` is differentiable (`hasDerivAt_moment_time` with the weight
`M₁^{1/2}ψ(V̊) ∈ span{Φᵢ}`) and, since `∂_s V̊ = −(∂_sC̄_s/C̄_s) V̊`,

  `∫ ∂_s(M₁^{1/2}F̃) ψ(V̊) = ∂_s ∫ M₁^{1/2}F̃ ψ(V̊) + (∂_sC̄_s/C̄_s) ∫ M₁^{1/2}F̃ (β·V̊ + 2γ|V̊|²)`

(`time_moment`).
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion.MacroId

open KineticTheory.Implosion
open PDEResLib (bracket bracket_pos)

variable (B : KineticTheory.Implosion.Background)

/-- The quadratic weight `α + β·w + γ|w|²`. -/
def qpsi (α : ℝ) (β : Vel 3) (γ : ℝ) (w : Vel 3) : ℝ := α + ⟪β, w⟫ + γ * ‖w‖ ^ 2

/-- `qpsi α β γ` is continuous and grows at most polynomially in velocity. -/
theorem polyGrowth_qpsi (α : ℝ) (β : Vel 3) (γ : ℝ) : PolyGrowth (qpsi α β γ) := by
  unfold qpsi; poly_growth

/-- `qpsi α β γ` is smooth. -/
theorem contDiff_qpsi (α : ℝ) (β : Vel 3) (γ : ℝ) : ContDiff ℝ ∞ (qpsi α β γ) := by
  unfold qpsi
  exact (contDiff_const.add ((innerSL ℝ β).contDiff)).add
    (contDiff_const.mul (contDiff_norm_sq ℝ))

/-- `qpsi 0 (EuclideanSpace.single j 1) 0` is given pointwise by `fun w => w j`. -/
theorem qpsi_coord (j : Fin 3) :
    qpsi 0 (EuclideanSpace.single j 1) 0 = fun w => w j := by
  funext w; simp [qpsi, EuclideanSpace.inner_single_left]

/-- `qpsi 0 0 (1 / 3)` is given pointwise by `fun w => ‖w‖ ^ 2 / 3`. -/
theorem qpsi_P : qpsi 0 0 (1 / 3) = fun w => ‖w‖ ^ 2 / 3 := by
  funext w; simp [qpsi]; ring

/-- `qpsi 1 0 0` is given pointwise by `fun _ => 1`. -/
theorem qpsi_one : qpsi 1 0 0 = fun _ => 1 := by
  funext w; simp [qpsi]

/-- `M₁^{1/2}ψ(V̊)` is a constant combination of the basis `Φᵢ`. -/
theorem sqrtM1_qpsi_eq (α : ℝ) (β : Vel 3) (γ : ℝ) : ∃ d : Fin 5 → ℝ, ∀ τ Y V,
    √(B.M1 τ Y V) * qpsi α β γ (B.Vring τ Y V) = ∑ i, d i * B.basis i τ Y V := by
  obtain ⟨d, hd⟩ := quad_span_bt α β γ
  refine ⟨d, fun τ Y V => ?_⟩
  rw [qpsi, hd, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Background.basis]; ring

/-- `τ ↦ V̊(τ, X, V)` has derivative `−(∂_sC̄_s/C̄_s) V̊`. -/
theorem hasDerivAt_Vring_time (s : ℝ) (X V : Vel 3) :
    HasDerivAt (fun τ => B.Vring τ X V)
      (-(deriv (fun τ => B.Cs τ X) s / B.Cs s X) • B.Vring s X V) s := by
  have hC := B.Cs_pos s X
  have hd : HasDerivAt (fun τ => B.Cs τ X) (deriv (fun τ => B.Cs τ X) s) s :=
    (B.hasDerivAt_Cs_time s X).differentiableAt.hasDerivAt
  have hi := (hd.inv hC.ne').smul_const (V - B.Ubar X)
  refine hi.congr_deriv ?_
  rw [Background.Vring, smul_smul]
  congr 1
  field_simp

/-- `τ ↦ ψ(V̊(τ, X, V))` has derivative `−(∂_sC̄_s/C̄_s)(β·V̊ + 2γ|V̊|²)`. -/
theorem hasDerivAt_qpsi_time (α : ℝ) (β : Vel 3) (γ : ℝ) (s : ℝ) (X V : Vel 3) :
    HasDerivAt (fun τ => qpsi α β γ (B.Vring τ X V))
      (-(deriv (fun τ => B.Cs τ X) s / B.Cs s X) * qpsi 0 β (2 * γ) (B.Vring s X V)) s := by
  have hv := hasDerivAt_Vring_time B s X V
  have h1 : HasDerivAt (fun τ => ⟪β, B.Vring τ X V⟫) _ s :=
    ((innerSL ℝ β).hasFDerivAt.comp_hasDerivAt s hv)
  have h2 := hv.norm_sq
  refine ((hasDerivAt_const s α).add h1).add (h2.const_mul γ) |>.congr_deriv ?_
  simp only [qpsi, innerSL_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Uniform bounds of `M₁^{1/2}ψ(V̊)` and its time derivative near `s`. -/
theorem qweight_time_bound (α : ℝ) (β : Vel 3) (γ : ℝ) (s : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ τ ∈ Metric.ball s 1, ∀ Y V,
      |√(B.M1 τ Y V) * qpsi α β γ (B.Vring τ Y V)| ≤ K ∧
      |deriv (fun σ => √(B.M1 σ Y V) * qpsi α β γ (B.Vring σ Y V)) τ| ≤ K := by
  obtain ⟨d, hd⟩ := sqrtM1_qpsi_eq B α β γ
  have hb : ∀ i : Fin 5, ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Icc (-(|s| + 1)) (|s| + 1), ∀ Y V,
      |B.basis i τ Y V| ≤ K ∧ |deriv (fun σ => B.basis i σ Y V) τ| ≤ K := by
    intro i
    obtain ⟨K0, a0, hK0, ha0, h0⟩ := SymCalcT.basis_time_bound B (|s| + 1) i 0 0 0 (by norm_num)
    obtain ⟨K1, a1, hK1, ha1, h1⟩ := SymCalcT.basis_time_bound B (|s| + 1) i 0 0 1 le_rfl
    refine ⟨K0 + K1, by positivity, fun τ hτ Y V => ⟨?_, ?_⟩⟩
    · have h := h0 τ hτ Y V
      simp only [iteratedDeriv_zero, pdXV] at h
      have e : Real.exp (-(a0 * ‖V - B.Ubar Y‖ ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by have := sq_nonneg ‖V - B.Ubar Y‖; nlinarith)
      calc |B.basis i τ Y V| ≤ K0 * (bracket Y)⁻¹ ^ (0 : MI).abs *
            Real.exp (-(a0 * ‖V - B.Ubar Y‖ ^ 2)) := h
        _ ≤ K0 * 1 * 1 := by gcongr; simp [MI.abs]
        _ ≤ K0 + K1 := by linarith
    · have h := h1 τ hτ Y V
      simp only [iteratedDeriv_one, pdXV] at h
      have e : Real.exp (-(a1 * ‖V - B.Ubar Y‖ ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by have := sq_nonneg ‖V - B.Ubar Y‖; nlinarith)
      calc |deriv (fun σ => B.basis i σ Y V) τ| ≤ K1 * (bracket Y)⁻¹ ^ (0 : MI).abs *
            Real.exp (-(a1 * ‖V - B.Ubar Y‖ ^ 2)) := h
        _ ≤ K1 * 1 * 1 := by gcongr; simp [MI.abs]
        _ ≤ K0 + K1 := by linarith
  choose K hK0 hK using hb
  refine ⟨∑ i, |d i| * K i, Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hK0 i),
    fun τ hτ Y V => ?_⟩
  have hτ' : τ ∈ Icc (-(|s| + 1)) (|s| + 1) := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    constructor <;> cases abs_cases s <;> linarith
  have hdf : ∀ i, DifferentiableAt ℝ (fun σ => B.basis i σ Y V) τ := fun i =>
    (PhaseCalc.hasDerivAt_T (SymCalcT.smT_basis B i) τ Y V).differentiableAt
  have e : (fun σ => √(B.M1 σ Y V) * qpsi α β γ (B.Vring σ Y V)) =
      fun σ => ∑ i, d i * B.basis i σ Y V := funext fun σ => hd σ Y V
  rw [e, hd]
  rw [deriv_fun_sum fun i _ => (hdf i).const_mul (d i)]
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hK i τ hτ' Y V).1 (abs_nonneg _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [deriv_const_mul _ (hdf i), abs_mul]
    exact mul_le_mul_of_nonneg_left (hK i τ hτ' Y V).2 (abs_nonneg _)

/-- `(τ, Y, V) ↦ M₁^{1/2}ψ(V̊)` is smooth. -/
theorem contDiff_qweight (α : ℝ) (β : Vel 3) (γ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 =>
      √(B.M1 p.1 p.2.1 p.2.2) * qpsi α β γ (B.Vring p.1 p.2.1 p.2.2)) := by
  have hV : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => B.Vring p.1 p.2.1 p.2.2) := by
    unfold Background.Vring
    exact (B.contDiff_Cs3.inv fun p => (B.Cs_pos _ _).ne').smul
      (contDiff_snd.snd.sub (B.contDiff_Ubar.comp contDiff_snd.fst))
  exact B.contDiff_sqrtM1.mul ((contDiff_qpsi α β γ).comp hV)

/-- **The time derivative of the moments** (see the module docstring). -/
theorem time_moment {η : ℝ} {Ft : ℝ → PhaseFn} (hF : IsRegularFamily η Ft) (s : ℝ)
    (X : Vel 3) (α : ℝ) (β : Vel 3) (γ : ℝ) :
    DifferentiableAt ℝ (fun τ => vMom B τ (Ft τ) (qpsi α β γ) X) s ∧
    Integrable (fun V => deriv (fun τ => √(B.M1 τ X V) * Ft τ X V) s *
      qpsi α β γ (B.Vring s X V)) ∧
    ∫ V, deriv (fun τ => √(B.M1 τ X V) * Ft τ X V) s * qpsi α β γ (B.Vring s X V) =
      deriv (fun τ => vMom B τ (Ft τ) (qpsi α β γ) X) s +
        deriv (fun τ => B.Cs τ X) s / B.Cs s X * vMom B s (Ft s) (qpsi 0 β (2 * γ)) X := by
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → PhaseFn,
      G = fun τ Y V => √(B.M1 τ Y V) * qpsi α β γ (B.Vring τ Y V) := ⟨_, rfl⟩
  have hGS : PhaseCalc.SmT G := by rw [hGdef]; exact contDiff_qweight B α β γ
  have hG : ∀ τ Y V, G τ Y V = √(B.M1 τ Y V) * qpsi α β γ (B.Vring τ Y V) := fun _ _ _ => by
    rw [hGdef]
  obtain ⟨K, hK0, hK⟩ := qweight_time_bound B α β γ s
  have hKG : ∀ τ ∈ Metric.ball s 1, ∀ V, |G τ X V| ≤ K ∧
      |deriv (fun σ => G σ X V) τ| ≤ K := by
    intro τ hτ V
    have e : (fun σ => G σ X V) = fun σ => √(B.M1 σ X V) * qpsi α β γ (B.Vring σ X V) :=
      funext fun σ => hG σ X V
    rw [hG, e]; exact hK τ hτ X V
  have hm := hasDerivAt_moment_time hF (G := G) hGS (K := K) (N := 0)
    fun τ hτ V => by simp only [pow_zero, mul_one]; exact hKG τ hτ V
  have hS : PhaseCalc.SmT Ft := hF.1
  have e1 : (fun τ => vMom B τ (Ft τ) (qpsi α β γ) X) = fun τ => ∫ V, Ft τ X V * G τ X V := by
    funext τ; simp only [vMom, hG]; congr 1; funext V; ring
  rw [e1]
  set a := deriv (fun τ => B.Cs τ X) s / B.Cs s X
  have hdF : ∀ V, HasDerivAt (fun τ => Ft τ X V) (deriv (fun τ => Ft τ X V) s) s := fun V =>
    (PhaseCalc.hasDerivAt_T hS s X V).differentiableAt.hasDerivAt
  have hsqS : PhaseCalc.SmT (fun τ Y V => √(B.M1 τ Y V)) := B.contDiff_sqrtM1
  have hdM : ∀ V, HasDerivAt (fun τ => √(B.M1 τ X V)) (deriv (fun τ => √(B.M1 τ X V)) s) s :=
    fun V => (PhaseCalc.hasDerivAt_T hsqS s X V).differentiableAt.hasDerivAt
  have hpt : ∀ V, deriv (fun σ => Ft σ X V) s * G s X V + Ft s X V *
      deriv (fun σ => G σ X V) s =
      deriv (fun τ => √(B.M1 τ X V) * Ft τ X V) s * qpsi α β γ (B.Vring s X V) -
        a * (√(B.M1 s X V) * Ft s X V * qpsi 0 β (2 * γ) (B.Vring s X V)) := by
    intro V
    have e : (fun σ => G σ X V) = fun σ => √(B.M1 σ X V) * qpsi α β γ (B.Vring σ X V) :=
      funext fun σ => hG σ X V
    have h2 : deriv (fun σ => G σ X V) s = deriv (fun τ => √(B.M1 τ X V)) s *
        qpsi α β γ (B.Vring s X V) + √(B.M1 s X V) * (-(deriv (fun τ => B.Cs τ X) s /
          B.Cs s X) * qpsi 0 β (2 * γ) (B.Vring s X V)) := by
      rw [e]; exact ((hdM V).fun_mul (hasDerivAt_qpsi_time B α β γ s X V)).deriv
    have h1 : deriv (fun τ => √(B.M1 τ X V) * Ft τ X V) s = _ :=
      ((hdM V).fun_mul (hdF V)).deriv
    rw [h1, h2, hG]; ring
  have i2 : Integrable (fun V => √(B.M1 s X V) * Ft s X V * qpsi 0 β (2 * γ) (B.Vring s X V)) :=
    integrable_sqrtM1_mul_poly B ((hF.isPhaseRegular s).schwartzFn X) (polyGrowth_qpsi _ _ _)
  -- integrability of the derivative integrand
  obtain ⟨C0, hC0⟩ := hF.locUnif_time (|s| + 1) X 1 4 0 0 0 (Nat.zero_le 1)
  obtain ⟨C1, hC1⟩ := hF.locUnif_time (|s| + 1) X 1 4 0 0 1 le_rfl
  have hsI : s ∈ Icc (-(|s| + 1)) (|s| + 1) := by
    constructor <;> cases abs_cases s <;> linarith
  have hs1 : s ∈ Metric.ball s 1 := Metric.mem_ball_self one_pos
  have cG : Continuous fun V => G s X V := (hGS.slice s).continuous.comp
    (continuous_const.prodMk continuous_id)
  have cdG : Continuous fun V => deriv (fun σ => G σ X V) s :=
    ((hGS.dts s).slice s).continuous.comp (continuous_const.prodMk continuous_id)
  have cF : Continuous fun V => Ft s X V := (hS.slice s).continuous.comp
    (continuous_const.prodMk continuous_id)
  have cdF : Continuous fun V => deriv (fun σ => Ft σ X V) s :=
    ((hS.dts s).slice s).continuous.comp (continuous_const.prodMk continuous_id)
  have hp0 : ∀ (f : PhaseFn) Y W, pdXV 0 0 f Y W = f Y W := fun f Y W => by simp [pdXV]
  have i1 : Integrable (fun V => deriv (fun σ => Ft σ X V) s * G s X V + Ft s X V *
      deriv (fun σ => G σ X V) s) := by
    refine Integrable.mono' (MomentsBridge.integrable_inv_bracket_pow_four.const_mul (C1 * K + C0 *
        K))
      ((cdF.mul cG).add (cF.mul cdG)).aestronglyMeasurable (Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have b0 := hC0 s hsI X (Metric.mem_ball_self one_pos) V
    have b1 := hC1 s hsI X (Metric.mem_ball_self one_pos) V
    simp only [iteratedDeriv_zero, iteratedDeriv_one, hp0] at b0 b1
    have e1 := abs_mul_le_bracket4_RT (N := 0) (bracket_pos V) b1
      (by simpa using (hKG s hs1 V).1)
    have e2 := abs_mul_le_bracket4_RT (N := 0) (bracket_pos V) b0
      (by simpa using (hKG s hs1 V).2)
    rw [add_mul]
    exact add_le_add e1 e2
  have hD : Integrable (fun V => deriv (fun τ => √(B.M1 τ X V) * Ft τ X V) s *
      qpsi α β γ (B.Vring s X V)) := by
    refine (i1.add (i2.const_mul a)).congr (Eventually.of_forall fun V => ?_)
    simp only [Pi.add_apply]; rw [hpt V]; ring
  refine ⟨hm.differentiableAt, hD, ?_⟩
  rw [hm.deriv]
  simp_rw [hpt]
  rw [integral_sub hD (i2.const_mul a), integral_const_mul]
  simp only [vMom]
  ring

end KineticTheory.Landau.Implosion.MacroId
