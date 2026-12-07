import PDEResearchLib.KineticTheory.Implosion.Calculus.VelocityScaling
import PDEResearchLib.KineticTheory.Implosion.Spaces.Basic

/-!
# Scaling transfer from the reference Gaussian `µ` to the local Maxwellians `M(s, X, ·)`

BCGJVY (arXiv 2602.05981) §2.2–§2.4, §6: every velocity estimate at the local Maxwellian
`M = µ(V̊)`, `V̊ = (V − Ū)/C̄_s` (2.17), is the corresponding estimate at the reference Gaussian
`µ = M_{1,0,3/5}` (2.16) after the change of variables `V = Ū + C̄_s V̊`. This file instantiates the
generic tool `KineticTheory/Implosion/Calculus/VelocityScaling.lean` (`VelScaling.resc`,
`ScaleHomogeneous`, `transfer_le`) for the framework objects of
`KineticTheory/Implosion/Decomposition.lean` and `Spaces/Basic.lean`, for an abstract
`Q : CollisionOperator`.

## Conventions

* The local frame at `(s, X)` is `u = Ū(X)`, `c = C̄_s(s, X)`; the rescaling of a velocity function
  is `B.rescV s X h = h(Ū + C̄_s ·)` (an `abbrev` for `VelScaling.resc (B.Ubar X) (B.Cs s X) h`,
  so all `VelScaling` lemmas apply), and `B.Vring s X V = toRef (B.Ubar X) (B.Cs s X) V`
  (`Vring_eq_toRef`, `rfl`).
* Operators on phase-space functions are rescaled slice-wise: `B.rescV s X (g X)`.
* Homogeneity degrees are real (`C̄_s ^ (p : ℝ)`).

## Main statements

* Pointwise transfer (function identities at the frame):
  `rescV_M` (`M(Ū + C̄_s W) = µ(W)`), `rescV_M1`, `rescV_sqrtM1_mul`,
  `rescV_basis` (`Φᵢ(Ū + C̄_s W) = C̄_s^{−3/2} Φᵢ^µ(W)`),
  `rescV_projMacro`, `rescV_projMicro` (`(P_M g)̊ = P_M^µ g̊`, `(P_m g)̊ = P_m^µ g̊`),
  `rescV_linColl` (`(L_M g)̊ = C̄_s^{γ+3} L_µ g̊`, from `scaledLin_eq`),
  `rescV_nonlinColl` (`N(f, g)̊ = C̄_s^{γ+3/2} Γ(f̊, g̊)`), and the operator-level
  `CollisionOperator.resc_Q` (`Q(f, g)(u + cW) = c^{γ+3} Q(f̊, g̊)(W)`).
* Integrals/norms: `integral_eq_local` (`∫ F dV = C̄_s³ ∫ F̊ dW`), `lintegral_eq_local`,
  `pairV_eq_local`, `sigmaNormSq_eq_local` (definitional), `l2NormSq_eq_local`.
* Homogeneity instances (`ScaleHomogeneous` at scale `C̄_s(s, X)`):
  `scaleHom_linCollPair` (`∫ L_M g · g`, degree `γ + 6`), `scaleHom_nonlinCollPair`
  (`∫ N(f, g) h`, degree `γ + 9/2`), `scaleHomENN_sigmaNormSq` (degree `γ + 6`),
  `scaleHom_sigmaNormSq` (real part), `scaleHom_sigmaNorm` (degree `(γ + 6)/2`),
  `scaleHom_sigmaNormSq_projMicro` (`‖P_m g‖²_σ`, degree `γ + 6`), `scaleHomENN_l2NormSq`
  (degree `3`), `scaleHom_l2Norm` (degree `3/2`), `scaleHomENN_LamL2` (`∫⁻ Λ h²`, degree
  `3 + (γ + 3)`).
* Applications: BCGJVY Lemma 6.4 for every `Q : CollisionOperator` follows from `Q.coercive` in
  three lines (example below), and Guo's trilinear bound at every `(s, X)` follows the same way,
  with the exact factor `C̄_s^{−3}` for the plain `L²(dV)` norm and the σ-norm (2.28).

## How to use

To prove a local estimate `Φ_{s,X}(g) ≤ K' Ψ_{s,X}(g)` from a reference estimate at `µ`:
1. take the homogeneity instances of both sides from this file (or build them: closure lemmas
   `ScaleHomogeneous.mul/add/abs/sqrt/comp`, `ScaleHomogeneousENN.toReal`);
2. apply `ScaleHomogeneous.transfer_le (B.Cs_pos s X) hΦ hΨ href hx hRx`, where `href` is the
   reference estimate, `hx` the class membership, `hRx` that of the rescaled input (usually
   `B.isSchwartzFn_rescV s X hg`). The output is `Φ x ≤ K * C̄_s^(p − q) * Ψ x`; when `p = q` use
   `transfer_le_of_deg_eq`.

Worked example (BCGJVY Lemma 6.4 for a general `Q`, the whole proof):
```
  obtain ⟨C, hC, hcoer⟩ := Q.refLin_coercive
  exact ⟨C, hC, fun s X g hg => (B.scaleHom_linCollPair Q s X).transfer_le_of_deg_eq
    (B.Cs_pos s X) ((B.scaleHom_sigmaNormSq_projMicro Q s X).mono fun _ _ => trivial) hcoer hg
    (B.isSchwartzFn_rescV s X hg)⟩
```
-/

open MeasureTheory Real
open scoped ENNReal

noncomputable section

namespace KineticTheory.Implosion

open VelScaling
open PDEResLib (bracket)

/-! ### Schwartz functions and the collision operator under rescaling -/

/-- Schwartz functions are stable under `f ↦ f(u + c ·)`, `c ≠ 0`. -/
theorem isSchwartzFn_resc {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) (u : Vel 3) {c : ℝ}
    (hc : c ≠ 0) : IsSchwartzFn (resc u c f) := by
  have h := isSchwartzFn_comp_smul (isSchwartzFn_comp_add hf u) hc
  convert h using 1
  funext W; simp [add_comm]

/-- **Collision transfer**: `Q(f, g)(u + c W) = c^{γ+3} Q(f̊, g̊)(W)` for Schwartz `f`, `g` and
`c > 0` (from `dilation` and `translation`). -/
theorem CollisionOperator.resc_Q (Q : CollisionOperator) {f g : Vel 3 → ℝ} (hf : IsSchwartzFn f)
    (hg : IsSchwartzFn g) (u : Vel 3) {c : ℝ} (hc : 0 < c) :
    resc u c (Q.Q f g) = fun W => c ^ (Q.γ + 3) * Q.Q (resc u c f) (resc u c g) W := by
  funext W
  have e : ∀ k : Vel 3 → ℝ, resc u c k = fun w => (fun y => k (y + u)) (c • w) := fun k => by
    funext w; simp [add_comm]
  rw [e f, e g, Q.dilation (isSchwartzFn_comp_add hf u) (isSchwartzFn_comp_add hg u) c hc W,
    ← mul_assoc, ← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero, one_mul,
    Q.translation hf hg u (c • W), resc_apply, add_comm]

/-- `C^3 C^a = C^{a+3}`. -/
theorem pow_three_mul_rpow {C : ℝ} (hC : 0 < C) (a : ℝ) : C ^ 3 * C ^ a = C ^ (a + 3) := by
  rw [← Real.rpow_natCast C 3, ← Real.rpow_add hC]; norm_num; ring_nf

/-- `C^a C^{−3/2} = C^{a − 3/2}` in the form `C^a √(C⁻³)`. -/
theorem rpow_mul_sqrt_inv_pow_three {C : ℝ} (hC : 0 < C) (a : ℝ) :
    C ^ a * √(C⁻¹ ^ 3) = C ^ (a - 3 / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    Real.inv_rpow hC.le, ← Real.rpow_neg hC.le, ← Real.rpow_add hC]
  congr 1; push_cast; ring

namespace Background

variable (B : Background) (Q : CollisionOperator)

/-! ### The local frame -/

/-- The local-frame rescaling at `(s, X)`: `h̊ = h(Ū(X) + C̄_s(s, X) ·)`. -/
abbrev rescV (s : ℝ) (X : Vel 3) (h : Vel 3 → ℝ) : Vel 3 → ℝ := resc (B.Ubar X) (B.Cs s X) h

/-- `B.rescV s X h W` equals `h (B.Ubar X + B.Cs s X • W)`. -/
@[simp] theorem rescV_apply (s : ℝ) (X : Vel 3) (h : Vel 3 → ℝ) (W : Vel 3) :
    B.rescV s X h W = h (B.Ubar X + B.Cs s X • W) := rfl

/-- `B.Vring s X V` equals `toRef (B.Ubar X) (B.Cs s X) V`. -/
theorem Vring_eq_toRef (s : ℝ) (X V : Vel 3) :
    B.Vring s X V = toRef (B.Ubar X) (B.Cs s X) V := rfl

/-- `B.Vring s X (B.Ubar X + B.Cs s X • W)` equals `W`. -/
@[simp] theorem Vring_add_smul (s : ℝ) (X W : Vel 3) :
    B.Vring s X (B.Ubar X + B.Cs s X • W) = W :=
  toRef_add_smul (B.Cs_pos s X).ne' W

/-- If `h` is a Schwartz function, then `B.rescV s X h` is a Schwartz function. -/
theorem isSchwartzFn_rescV (s : ℝ) (X : Vel 3) {h : Vel 3 → ℝ} (hh : IsSchwartzFn h) :
    IsSchwartzFn (B.rescV s X h) :=
  isSchwartzFn_resc hh _ (B.Cs_pos s X).ne'

/-- `M(Ū + C̄_s W) = µ(W)`. -/
theorem rescV_M (s : ℝ) (X : Vel 3) : B.rescV s X (B.M s X) = mu :=
  funext fun W => by rw [rescV_apply, M_eq_mu, Vring_add_smul]

/-- `M₁(Ū + C̄_s W) = C̄_s⁻³ µ(W)`. -/
theorem rescV_M1 (s : ℝ) (X : Vel 3) :
    B.rescV s X (B.M1 s X) = fun W => (B.Cs s X)⁻¹ ^ 3 * mu W :=
  funext fun W => by rw [rescV_apply, M1_eq_mu, Vring_add_smul]

/-- `(M₁^{1/2} h)(Ū + C̄_s W) = C̄_s^{−3/2} µ^{1/2}(W) h̊(W)`. -/
theorem rescV_sqrtM1_mul (s : ℝ) (X : Vel 3) (h : Vel 3 → ℝ) :
    B.rescV s X (fun V => √(B.M1 s X V) * h V) =
      fun W => √((B.Cs s X)⁻¹ ^ 3) * (√(mu W) * B.rescV s X h W) := by
  have hC := B.Cs_pos s X
  funext W
  have h1 := congrFun (B.rescV_M1 s X) W
  simp only [rescV_apply] at h1 ⊢
  rw [h1, Real.sqrt_mul (by positivity)]
  ring

/-- `Φᵢ(Ū + C̄_s W) = C̄_s^{−3/2} Φᵢ^µ(W)` ((2.17b), (2.20)). -/
theorem rescV_basis (i : Fin 5) (s : ℝ) (X : Vel 3) :
    B.rescV s X (B.basis i s X) = fun W => √((B.Cs s X)⁻¹ ^ 3) * refBasis i W := by
  have hC := B.Cs_pos s X
  funext W
  simp only [rescV_apply, basis, refBasis, Vring_add_smul]
  rw [B.M1_eq_mu, Vring_add_smul, Real.sqrt_mul (by positivity)]
  ring

/-! ### Integrals at the local frame -/

/-- `∫ F(V) dV = C̄_s³ ∫ F(Ū + C̄_s W) dW`. -/
theorem integral_eq_local (s : ℝ) (X : Vel 3) (F : Vel 3 → ℝ) :
    ∫ V, F V = B.Cs s X ^ 3 * ∫ W, B.rescV s X F W :=
  integral_eq_mul_integral_resc (B.Cs_pos s X) _ F

/-- `∫⁻ G(V) dV = C̄_s³ ∫⁻ G(Ū + C̄_s W) dW`. -/
theorem lintegral_eq_local (s : ℝ) (X : Vel 3) (G : Vel 3 → ℝ≥0∞) :
    ∫⁻ V, G V = ENNReal.ofReal (B.Cs s X ^ 3) * ∫⁻ W, resc (B.Ubar X) (B.Cs s X) G W :=
  lintegral_eq_mul_lintegral_resc (B.Cs_pos s X) _ G

/-- `⟨f, h⟩_V = C̄_s³ ⟨f̊, h̊⟩_V`. -/
theorem pairV_eq_local (s : ℝ) (X : Vel 3) (f h : Vel 3 → ℝ) :
    pairV f h = B.Cs s X ^ 3 * pairV (B.rescV s X f) (B.rescV s X h) :=
  B.integral_eq_local s X _

/-- `‖h‖²_σ = C̄_s^{γ+6} ‖h̊‖²_{σ,µ}` (2.28) (definitional). -/
theorem sigmaNormSq_eq_local (s : ℝ) (X : Vel 3) (h : Vel 3 → ℝ) :
    B.sigmaNormSq Q s X h = ENNReal.ofReal (B.Cs s X ^ (Q.γ + 6)) * Q.dissNormSq (B.rescV s X h) :=
  rfl

/-- `‖h‖²_{L²} = C̄_s³ ‖h̊‖²_{L²}`. -/
theorem l2NormSq_eq_local (s : ℝ) (X : Vel 3) (h : Vel 3 → ℝ) :
    l2NormSq h = ENNReal.ofReal (B.Cs s X ^ 3) * l2NormSq (B.rescV s X h) :=
  B.lintegral_eq_local s X _

/-! ### Projections -/

/-- `⟨f, Φᵢ⟩_V = C̄_s^{3/2} ⟨f̊, Φᵢ^µ⟩_V`, in the form `C̄_s^{−3/2} C̄_s³ ∫ f̊ Φᵢ^µ`. -/
theorem pairV_basis_eq (s : ℝ) (X : Vel 3) (f : Vel 3 → ℝ) (i : Fin 5) :
    pairV f (B.basis i s X) =
      √((B.Cs s X)⁻¹ ^ 3) * B.Cs s X ^ 3 * ∫ W, B.rescV s X f W * refBasis i W := by
  rw [B.pairV_eq_local s X, pairV, B.rescV_basis, ← integral_const_mul]
  simp only [← integral_const_mul]
  congr 1; funext W; ring

/-- `(P_M g)(Ū + C̄_s ·) = P_M^µ g̊`. -/
theorem rescV_projMacro (s : ℝ) (g : PhaseFn) (X : Vel 3) :
    B.rescV s X (B.projMacro s g X) = refProjMacro (B.rescV s X (g X)) := by
  have hC := B.Cs_pos s X
  have hsq : √((B.Cs s X)⁻¹ ^ 3) * B.Cs s X ^ 3 * √((B.Cs s X)⁻¹ ^ 3) = 1 := by
    rw [mul_comm, ← mul_assoc, Real.mul_self_sqrt (by positivity), inv_pow,
      inv_mul_cancel₀ (by positivity)]
  funext W
  simp only [rescV_apply, projMacro, refProjMacro]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb := congrFun (B.rescV_basis i s X) W
  simp only [rescV_apply] at hb
  rw [B.pairV_basis_eq s X (g X) i, hb]
  simp only [rescV_apply]
  linear_combination (∫ W, g X (B.Ubar X + B.Cs s X • W) * refBasis i W) * refBasis i W * hsq

/-- `(P_m g)(Ū + C̄_s ·) = P_m^µ g̊`. -/
theorem rescV_projMicro (s : ℝ) (g : PhaseFn) (X : Vel 3) :
    B.rescV s X (B.projMicro s g X) = refProjMicro (B.rescV s X (g X)) := by
  funext W
  have h := congrFun (B.rescV_projMacro s g X) W
  simp only [rescV_apply] at h ⊢
  rw [projMicro, refProjMicro, ← h]
  rfl

/-! ### The collision operators -/

/-- **`L_M` in transfer form** (`scaledLin_eq`): `(L_M g)(Ū + C̄_s W) = C̄_s^{γ+3} (L_µ g̊)(W)`;
only the slice `g X` needs to be Schwartz. -/
theorem rescV_linColl (s : ℝ) (X : Vel 3) {g : PhaseFn} (hg : IsSchwartzFn (g X)) :
    B.rescV s X (B.linColl Q s g X) =
      fun W => B.Cs s X ^ (Q.γ + 3) * Q.refLin (B.rescV s X (g X)) W := by
  funext W
  have h := B.scaledLin_eq Q s (g := fun _ => g X) (fun _ => hg) X (B.Ubar X + B.Cs s X • W)
  rw [Vring_add_smul] at h
  exact h

/-- **`N` in transfer form**: `N(f, g)(Ū + C̄_s W) = C̄_s^{γ+3} C̄_s^{−3/2} Γ(f̊, g̊)(W)`. -/
theorem rescV_nonlinColl (s : ℝ) (X : Vel 3) {f g : PhaseFn} (hf : IsSchwartzFn (f X))
    (hg : IsSchwartzFn (g X)) :
    B.rescV s X (B.nonlinColl Q s f g X) = fun W =>
      B.Cs s X ^ (Q.γ + 3) * √((B.Cs s X)⁻¹ ^ 3) *
        Q.refGamma (B.rescV s X (f X)) (B.rescV s X (g X)) W := by
  have hC := B.Cs_pos s X
  set a := √((B.Cs s X)⁻¹ ^ 3) with ha
  have ha0 : 0 < a := by positivity
  have hfr : IsSchwartzFn (fun w => √(mu w) * B.rescV s X (f X) w) :=
    isSchwartzFn_sqrt_mu_mul (B.isSchwartzFn_rescV s X hf)
  have hgr : IsSchwartzFn (a • fun w => √(mu w) * B.rescV s X (g X) w) :=
    isSchwartzFn_const_mul (isSchwartzFn_sqrt_mu_mul (B.isSchwartzFn_rescV s X hg)) a
  have hQ : B.rescV s X (Q.Q (fun W => √(B.M1 s X W) * f X W) fun W => √(B.M1 s X W) * g X W) =
      fun W => B.Cs s X ^ (Q.γ + 3) * Q.Q (B.rescV s X fun W => √(B.M1 s X W) * f X W)
        (B.rescV s X fun W => √(B.M1 s X W) * g X W) W :=
    Q.resc_Q (B.isSchwartzFn_sqrtM1_mul s X hf) (B.isSchwartzFn_sqrtM1_mul s X hg) (B.Ubar X) hC
  have e : ∀ k : Vel 3 → ℝ, B.rescV s X (fun W => √(B.M1 s X W) * k W) =
      a • fun w => √(mu w) * B.rescV s X k w := fun k => by
    rw [B.rescV_sqrtM1_mul s X k]; rfl
  rw [e, e, Q.smul_left a hfr hgr,
    Q.smul_right a hfr (isSchwartzFn_sqrt_mu_mul (B.isSchwartzFn_rescV s X hg))] at hQ
  funext W
  have hW := congrFun hQ W
  have hM := congrFun (B.rescV_M1 s X) W
  simp only [rescV_apply, Pi.smul_apply, smul_eq_mul] at hW hM ⊢
  rw [nonlinColl, hW, hM, Real.sqrt_mul (by positivity), CollisionOperator.refGamma, mul_inv]
  simp only [rescV_apply]
  have hmu : 0 < √(mu W) := Real.sqrt_pos.2 (by
    unfold mu; exact maxwellian_pos one_pos (by norm_num) W)
  field_simp
  rw [ha, one_div, inv_pow]

/-! ### Homogeneity instances at the frame `(s, X)` -/

/-- `h ↦ ‖h‖²_σ` is homogeneous of degree `γ + 6` (definitional). -/
theorem scaleHomENN_sigmaNormSq (s : ℝ) (X : Vel 3) :
    ScaleHomogeneousENN (fun _ => True) (B.rescV s X) (B.Cs s X) (Q.γ + 6)
      (B.sigmaNormSq Q s X) Q.dissNormSq := fun _ _ => rfl

/-- The map `fun h => (B.sigmaNormSq Q s X h).toReal` on the map `fun _ => True` scales with
exponent `Q.γ + 6` into the map `fun h => (Q.dissNormSq h).toReal` under the rescaling `B.rescV s
X` with factor `B.Cs s X`. -/
theorem scaleHom_sigmaNormSq (s : ℝ) (X : Vel 3) :
    ScaleHomogeneous (fun _ => True) (B.rescV s X) (B.Cs s X) (Q.γ + 6)
      (fun h => (B.sigmaNormSq Q s X h).toReal) (fun h => (Q.dissNormSq h).toReal) :=
  (B.scaleHomENN_sigmaNormSq Q s X).toReal (B.Cs_pos s X)

/-- `h ↦ ‖h‖_σ` is homogeneous of degree `(γ + 6)/2`. -/
theorem scaleHom_sigmaNorm (s : ℝ) (X : Vel 3) :
    ScaleHomogeneous (fun _ => True) (B.rescV s X) (B.Cs s X) ((Q.γ + 6) / 2)
      (fun h => √(B.sigmaNormSq Q s X h).toReal) Q.dissNorm :=
  (B.scaleHom_sigmaNormSq Q s X).sqrt (B.Cs_pos s X)

/-- `g ↦ ‖P_m g(X)‖²_σ` is homogeneous of degree `γ + 6`, with reference `‖P_m^µ ·‖²_{σ,µ}`. -/
theorem scaleHom_sigmaNormSq_projMicro (s : ℝ) (X : Vel 3) :
    ScaleHomogeneous (fun _ : PhaseFn => True) (fun g => B.rescV s X (g X)) (B.Cs s X) (Q.γ + 6)
      (fun g => (B.sigmaNormSq Q s X (B.projMicro s g X)).toReal)
      (fun h => (Q.dissNormSq (refProjMicro h)).toReal) :=
  (B.scaleHom_sigmaNormSq Q s X).comp fun g _ => ⟨trivial, B.rescV_projMicro s g X⟩

/-- `h ↦ ‖h‖²_{L²}` is homogeneous of degree `3`. -/
theorem scaleHomENN_l2NormSq (s : ℝ) (X : Vel 3) :
    ScaleHomogeneousENN (fun _ => True) (B.rescV s X) (B.Cs s X) 3 l2NormSq l2NormSq :=
  fun h _ => by rw [B.l2NormSq_eq_local s X h, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

/-- `h ↦ ‖h‖_{L²}` is homogeneous of degree `3/2`. -/
theorem scaleHom_l2Norm (s : ℝ) (X : Vel 3) :
    ScaleHomogeneous (fun _ => True) (B.rescV s X) (B.Cs s X) (3 / 2) l2Norm l2Norm :=
  ((B.scaleHomENN_l2NormSq s X).toReal (B.Cs_pos s X)).sqrt (B.Cs_pos s X)

/-- The `Λ`-weighted `L²` norm `∫⁻ Λ h²`, `Λ = C̄_s^{γ+3} ⟨V̊⟩^{gain}` (5.7), is homogeneous of
degree `3 + (γ + 3)`, with reference `∫⁻ ⟨W⟩^{gain} h²` (an instance of
`scaleHomogeneousENN_weightedL2`). -/
theorem scaleHomENN_LamL2 (s : ℝ) (X : Vel 3) :
    ScaleHomogeneousENN (fun _ => True) (B.rescV s X) (B.Cs s X) ((3 : ℕ) + (Q.γ + 3))
      (fun h => ∫⁻ V, ENNReal.ofReal (B.Lam Q s X V * h V ^ 2))
      (fun h => ∫⁻ W, ENNReal.ofReal (bracket W ^ Q.gain * h W ^ 2)) :=
  scaleHomogeneousENN_weightedL2 (B.Cs_pos s X) _ fun W => by rw [Lam, Vring_add_smul]

/-- `g ↦ ∫ L_M g · g dV` is homogeneous of degree `γ + 6` (on Schwartz slices), with reference
`h ↦ ∫ L_µ h · h`. -/
theorem scaleHom_linCollPair (s : ℝ) (X : Vel 3) :
    ScaleHomogeneous (fun g : PhaseFn => IsSchwartzFn (g X)) (fun g => B.rescV s X (g X))
      (B.Cs s X) (Q.γ + 6) (fun g => ∫ V, B.linColl Q s g X V * g X V)
      (fun h => ∫ W, Q.refLin h W * h W) := fun g hg => by
  have hL := B.rescV_linColl Q s X hg
  dsimp only
  rw [B.integral_eq_local s X]
  have e : B.rescV s X (fun V => B.linColl Q s g X V * g X V) = fun W =>
      B.Cs s X ^ (Q.γ + 3) * (Q.refLin (B.rescV s X (g X)) W * B.rescV s X (g X) W) := by
    funext W
    have h1 := congrFun hL W
    simp only [rescV_apply] at h1 ⊢
    rw [h1]; ring
  rw [e, integral_const_mul, ← mul_assoc, pow_three_mul_rpow (B.Cs_pos s X),
    show Q.γ + 3 + 3 = Q.γ + 6 by ring]

/-- `(f, g, h) ↦ ∫ N(f, g) h dV` is homogeneous of degree `γ + 9/2` (on Schwartz slices), with
reference `∫ Γ(f, g) h`. -/
theorem scaleHom_nonlinCollPair (s : ℝ) (X : Vel 3) :
    ScaleHomogeneous
      (fun x : PhaseFn × PhaseFn × PhaseFn =>
        IsSchwartzFn (x.1 X) ∧ IsSchwartzFn (x.2.1 X) ∧ IsSchwartzFn (x.2.2 X))
      (fun x => (B.rescV s X (x.1 X), B.rescV s X (x.2.1 X), B.rescV s X (x.2.2 X)))
      (B.Cs s X) (Q.γ + 9 / 2) (fun x => ∫ V, B.nonlinColl Q s x.1 x.2.1 X V * x.2.2 X V)
      (fun y => ∫ W, Q.refGamma y.1 y.2.1 W * y.2.2 W) := fun x hx => by
  have hC := B.Cs_pos s X
  have hN := B.rescV_nonlinColl Q s X hx.1 hx.2.1
  dsimp only
  rw [B.integral_eq_local s X]
  have e : B.rescV s X (fun V => B.nonlinColl Q s x.1 x.2.1 X V * x.2.2 X V) = fun W =>
      B.Cs s X ^ (Q.γ + 3) * √((B.Cs s X)⁻¹ ^ 3) *
        (Q.refGamma (B.rescV s X (x.1 X)) (B.rescV s X (x.2.1 X)) W * B.rescV s X (x.2.2 X) W) := by
    funext W
    have h1 := congrFun hN W
    simp only [rescV_apply] at h1 ⊢
    rw [h1]; ring
  rw [e, integral_const_mul, ← mul_assoc, rpow_mul_sqrt_inv_pow_three hC,
    pow_three_mul_rpow hC]
  congr 2; ring

/-! ### Demonstrations -/

end Background

end KineticTheory.Implosion

end
