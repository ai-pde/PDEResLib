import PDEResearchLib.FluidEquations.Euler.Compressible.LocalExistence.EuclideanHs.Coefficients
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Isentropic Euler and its sound-speed form: the classical equivalence

Isentropic compressible Euler with pressure `p(ρ) = κ ρ^γ` (`κ > 0`, `γ > 1`), in conservative form,

  `∂ₜρ + div(ρu) = 0`,   `∂ₜ(ρu) + div(ρ u ⊗ u) + ∇p(ρ) = 0`,

is, where `ρ > 0`, equivalent to the symmetric system for `σ = 2c/(γ − 1)`,
`c = √(p'(ρ)) = √(κγ) ρ^δ`, `δ = (γ − 1)/2`:

  `∂ₜσ + u·∇σ + δ σ div u = 0`,   `∂ₜu + (u·∇)u + δ σ ∇σ = 0`,

which is `∂ₜU + Σₖ Aₖ(U) ∂ₖU = 0` for `U = (σ, u)` with the matrices `eulerMatrix`. This file proves
both equivalences pointwise, for functions differentiable in `t` and in `x` separately at the
point.

## Main definitions

* `dt f t x = ∂ₜf(t, x)`, `dx f t x k = ∂ₖf(t, x)`;
* `IsEulerAt κ γ ρ u t x` (conservative form), `IsSoundSystemAt γ σ u t x`;
* `soundVar κ γ ρ = √(κγ) ρ^δ / δ` and its inverse `densityOf κ γ σ`;
* `state σ u = (σ, u) : ℝ → ℝⁿ → ℝ^{n+1}`.

## Main statements

* `isEulerAt_iff_isSoundSystemAt` — Euler for `ρ > 0` ⇔ the sound-speed system for `soundVar ρ`;
* `isSoundSystemAt_iff_isEulerAt` — the sound-speed system where `σ > 0` nearby ⇔ Euler for
  `densityOf σ`;
* `isSoundSystemAt_iff_matrix` — the sound-speed system is `∂ₜU + Σₖ Aₖ(U) ∂ₖU = 0`.
-/

open HyperbolicEquations HyperbolicEquations.Quasilinear Matrix Topology

noncomputable section

namespace FluidEquations.CompressibleEuler

variable {n : ℕ}

/-! ### Partial derivatives -/

/-- The time derivative `∂ₜf(t, x)`. -/
def dt (f : ℝ → Sp n → ℝ) (t : ℝ) (x : Sp n) : ℝ := deriv (fun τ => f τ x) t

/-- The space derivative `∂ₖf(t, x)`. -/
def dx (f : ℝ → Sp n → ℝ) (t : ℝ) (x : Sp n) (k : Fin n) : ℝ := fderiv ℝ (f t) x (ek k)

section Calculus

variable {f g : ℝ → Sp n → ℝ} {t : ℝ} {x : Sp n}

/-- If `fun τ => f τ x` is differentiable at `t` and `fun τ => g τ x` is differentiable at `t`,
then `dt (fun τ y => f τ y * g τ y) t x` equals `dt f t x * g t x + f t x * dt g t x`. -/
theorem dt_mul (hf : DifferentiableAt ℝ (fun τ => f τ x) t)
    (hg : DifferentiableAt ℝ (fun τ => g τ x) t) :
    dt (fun τ y => f τ y * g τ y) t x = dt f t x * g t x + f t x * dt g t x := by
  simp only [dt]
  rw [deriv_fun_mul hf hg]

/-- If `f t` is differentiable at `x` and `g t` is differentiable at `x`, then `dx (fun τ y => f τ
y * g τ y) t x k` equals `dx f t x k * g t x + f t x * dx g t x k`. -/
theorem dx_mul (hf : DifferentiableAt ℝ (f t) x) (hg : DifferentiableAt ℝ (g t) x) (k : Fin n) :
    dx (fun τ y => f τ y * g τ y) t x k = dx f t x k * g t x + f t x * dx g t x k := by
  simp only [dx]
  rw [fderiv_fun_mul hf hg]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- If `fun τ => f τ x` is differentiable at `t` and `0 < f t x`, then `dt (fun τ y => c * f τ y ^
p) t x` equals `c * (p * f t x ^ (p - 1) * dt f t x)`. -/
theorem dt_const_mul_rpow (c p : ℝ) (hf : DifferentiableAt ℝ (fun τ => f τ x) t)
    (hpos : 0 < f t x) :
    dt (fun τ y => c * f τ y ^ p) t x = c * (p * f t x ^ (p - 1) * dt f t x) := by
  simp only [dt]
  rw [((hf.hasDerivAt.rpow_const (Or.inl hpos.ne')).const_mul c).deriv]
  ring

/-- If `f t` is differentiable at `x` and `0 < f t x`, then `dx (fun τ y => c * f τ y ^ p) t x k`
equals `c * (p * f t x ^ (p - 1) * dx f t x k)`. -/
theorem dx_const_mul_rpow (c p : ℝ) (hf : DifferentiableAt ℝ (f t) x) (hpos : 0 < f t x)
    (k : Fin n) :
    dx (fun τ y => c * f τ y ^ p) t x k = c * (p * f t x ^ (p - 1) * dx f t x k) := by
  simp only [dx]
  rw [((hf.hasFDerivAt.rpow_const (Or.inl hpos.ne')).const_mul c).fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]

end Calculus

/-! ### The equations -/

/-- Isentropic Euler with pressure `κ ρ^γ`, in conservative form, holds at `(t, x)`. -/
def IsEulerAt (κ γ : ℝ) (ρ : ℝ → Sp n → ℝ) (u : ℝ → Sp n → Fin n → ℝ) (t : ℝ) (x : Sp n) :
    Prop :=
  dt ρ t x + ∑ k, dx (fun τ y => ρ τ y * u τ y k) t x k = 0 ∧
  ∀ i, dt (fun τ y => ρ τ y * u τ y i) t x +
      ∑ k, dx (fun τ y => ρ τ y * u τ y k * u τ y i) t x k +
      dx (fun τ y => κ * ρ τ y ^ γ) t x i = 0

/-- The sound-speed system `∂ₜσ + u·∇σ + δσ div u = 0`, `∂ₜu + (u·∇)u + δσ∇σ = 0` holds at
`(t, x)`. -/
def IsSoundSystemAt (γ : ℝ) (σ : ℝ → Sp n → ℝ) (u : ℝ → Sp n → Fin n → ℝ) (t : ℝ) (x : Sp n) :
    Prop :=
  dt σ t x + ∑ k, u t x k * dx σ t x k +
      delta γ * σ t x * ∑ k, dx (fun τ y => u τ y k) t x k = 0 ∧
  ∀ i, dt (fun τ y => u τ y i) t x + ∑ k, u t x k * dx (fun τ y => u τ y i) t x k +
      delta γ * σ t x * dx σ t x i = 0

/-- The sound-speed variable `σ = 2c/(γ − 1) = √(κγ) ρ^δ / δ`. -/
def soundVar (κ γ ρ : ℝ) : ℝ := √(κ * γ) / delta γ * ρ ^ delta γ

/-- The density recovered from the sound-speed variable: `ρ = (δσ/√(κγ))^{1/δ}`. -/
def densityOf (κ γ σ : ℝ) : ℝ := (σ / (√(κ * γ) / delta γ)) ^ (delta γ)⁻¹

section Equivalence

variable {κ γ : ℝ}

/-- If `1 < γ`, then `delta γ` is positive. -/
theorem delta_pos (hγ : 1 < γ) : 0 < delta γ := by unfold delta; linarith

/-- If `0 < κ` and `1 < γ`, then `√(κ * γ) / delta γ` is positive. -/
theorem soundConst_pos (hκ : 0 < κ) (hγ : 1 < γ) : 0 < √(κ * γ) / delta γ :=
  div_pos (Real.sqrt_pos.2 (mul_pos hκ (by linarith))) (delta_pos hγ)

/-- Assume `0 < κ`, `1 < γ`, and `0 ≤ σ`. Then `soundVar κ γ (densityOf κ γ σ)` equals `σ`. -/
theorem soundVar_densityOf (hκ : 0 < κ) (hγ : 1 < γ) {σ : ℝ} (hσ : 0 ≤ σ) :
    soundVar κ γ (densityOf κ γ σ) = σ := by
  have hA := soundConst_pos hκ hγ
  rw [soundVar, densityOf, Real.rpow_inv_rpow (div_nonneg hσ hA.le) (delta_pos hγ).ne']
  have := (delta_pos hγ).ne'
  field_simp

/-- Assume `0 < κ`, `1 < γ`, and `0 < σ`. Then `densityOf κ γ σ` is positive. -/
theorem densityOf_pos (hκ : 0 < κ) (hγ : 1 < γ) {σ : ℝ} (hσ : 0 < σ) : 0 < densityOf κ γ σ :=
  Real.rpow_pos_of_pos (div_pos hσ (soundConst_pos hκ hγ)) _

/-- **Euler ⇔ sound-speed system** at a point where `ρ > 0`. -/
theorem isEulerAt_iff_isSoundSystemAt (hκ : 0 < κ) (hγ : 1 < γ) {ρ : ℝ → Sp n → ℝ}
    {u : ℝ → Sp n → Fin n → ℝ} {t : ℝ} {x : Sp n} (hρ : 0 < ρ t x)
    (hρt : DifferentiableAt ℝ (fun τ => ρ τ x) t) (hρx : DifferentiableAt ℝ (ρ t) x)
    (hut : ∀ i, DifferentiableAt ℝ (fun τ => u τ x i) t)
    (hux : ∀ i, DifferentiableAt ℝ (fun y => u t y i) x) :
    IsEulerAt κ γ ρ u t x ↔ IsSoundSystemAt γ (fun τ y => soundVar κ γ (ρ τ y)) u t x := by
  set δ := delta γ with hδ
  set A := √(κ * γ) / δ with hA
  set R := ρ t x
  set P := R ^ (δ - 1)
  have hδpos : 0 < δ := delta_pos hγ
  have hP : 0 < P := Real.rpow_pos_of_pos hρ _
  have hRδ : R ^ δ = R * P := by
    show R ^ δ = R * R ^ (δ - 1)
    rw [Real.rpow_sub_one hρ.ne']; field_simp
  have hRγ : R ^ (γ - 1) = R * (R * P ^ 2) := by
    have : γ - 1 = δ + δ := by rw [hδ, delta]; ring
    rw [this, Real.rpow_add hρ, hRδ]; ring
  have hAδ : (A * δ) ^ 2 = κ * γ := by
    rw [hA, div_mul_cancel₀ _ hδpos.ne', Real.sq_sqrt (mul_pos hκ (by linarith)).le]
  have hAδpos : 0 < A * δ := mul_pos (soundConst_pos hκ hγ) hδpos
  have hσval : soundVar κ γ R = A * (R * P) := by
    show A * R ^ δ = _
    rw [hRδ]
  -- derivatives
  have eσt : dt (fun τ y => soundVar κ γ (ρ τ y)) t x = A * (δ * P * dt ρ t x) :=
    dt_const_mul_rpow A δ hρt hρ
  have eσx : ∀ k, dx (fun τ y => soundVar κ γ (ρ τ y)) t x k = A * (δ * P * dx ρ t x k) :=
    dx_const_mul_rpow A δ hρx hρ
  have e1 : ∀ k, dx (fun τ y => ρ τ y * u τ y k) t x k =
      dx ρ t x k * u t x k + R * dx (fun τ y => u τ y k) t x k := fun k => dx_mul hρx (hux k) k
  have e2 : ∀ i, dt (fun τ y => ρ τ y * u τ y i) t x =
      dt ρ t x * u t x i + R * dt (fun τ y => u τ y i) t x := fun i => dt_mul hρt (hut i)
  have e3 : ∀ k i, dx (fun τ y => ρ τ y * u τ y k * u τ y i) t x k =
      (dx ρ t x k * u t x k + R * dx (fun τ y => u τ y k) t x k) * u t x i +
        R * u t x k * dx (fun τ y => u τ y i) t x k := fun k i => by
    rw [dx_mul (f := fun τ y => ρ τ y * u τ y k) (g := fun τ y => u τ y i) (hρx.mul (hux k))
      (hux i) k, e1]
  have e4 : ∀ i, dx (fun τ y => κ * ρ τ y ^ γ) t x i = κ * (γ * R ^ (γ - 1) * dx ρ t x i) :=
    dx_const_mul_rpow κ γ hρx hρ
  -- the identities
  set M := dt ρ t x + ∑ k, dx (fun τ y => ρ τ y * u τ y k) t x k with hM
  set S := fun i => dt (fun τ y => u τ y i) t x + ∑ k, u t x k * dx (fun τ y => u τ y i) t x k +
      δ * soundVar κ γ R * dx (fun τ y => soundVar κ γ (ρ τ y)) t x i with hS
  have hmass : dt (fun τ y => soundVar κ γ (ρ τ y)) t x +
      ∑ k, u t x k * dx (fun τ y => soundVar κ γ (ρ τ y)) t x k +
      δ * soundVar κ γ (ρ t x) * ∑ k, dx (fun τ y => u τ y k) t x k = (A * δ * P) * M := by
    rw [hM, eσt, hσval]
    simp only [eσx, e1, mul_add, Finset.mul_sum]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      ring
  have hmom : ∀ i, dt (fun τ y => ρ τ y * u τ y i) t x +
      ∑ k, dx (fun τ y => ρ τ y * u τ y k * u τ y i) t x k +
      dx (fun τ y => κ * ρ τ y ^ γ) t x i = u t x i * M + R * S i := by
    intro i
    rw [hM, hS]
    simp only [e2, e3, e4, eσx, hσval, hRγ, mul_add, Finset.mul_sum, e1]
    have hsum : ∀ k, (dx ρ t x k * u t x k + R * dx (fun τ y => u τ y k) t x k) * u t x i +
        R * u t x k * dx (fun τ y => u τ y i) t x k =
        u t x i * (dx ρ t x k * u t x k) + u t x i * (R * dx (fun τ y => u τ y k) t x k) +
          R * (u t x k * dx (fun τ y => u τ y i) t x k) := fun k => by ring
    simp only [hsum, Finset.sum_add_distrib]
    linear_combination (-(R ^ 2 * P ^ 2 * dx ρ t x i)) * hAδ
  have hE : IsEulerAt κ γ ρ u t x ↔ (M = 0 ∧ ∀ i, u t x i * M + R * S i = 0) := by
    unfold IsEulerAt
    exact and_congr Iff.rfl (forall_congr' fun i => by rw [hmom i])
  have hSo : IsSoundSystemAt γ (fun τ y => soundVar κ γ (ρ τ y)) u t x ↔
      (A * δ * P * M = 0 ∧ ∀ i, S i = 0) := by
    unfold IsSoundSystemAt
    exact and_congr (by rw [hmass]) (forall_congr' fun i => Iff.rfl)
  rw [hE, hSo]
  have hc : A * δ * P ≠ 0 := (mul_pos hAδpos hP).ne'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h1, mul_zero], fun i => ?_⟩
    have := h2 i
    rw [h1, mul_zero, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left hρ.ne'
  · rintro ⟨h1, h2⟩
    have hM0 : M = 0 := (mul_eq_zero.1 h1).resolve_left hc
    exact ⟨hM0, fun i => by rw [hM0, h2 i]; ring⟩

/-- **Sound-speed system ⇔ Euler** where the sound-speed variable is positive near the point (in
`t` and in `x` separately), with `ρ = densityOf κ γ σ`. -/
theorem isSoundSystemAt_iff_isEulerAt (hκ : 0 < κ) (hγ : 1 < γ) {σ : ℝ → Sp n → ℝ}
    {u : ℝ → Sp n → Fin n → ℝ} {t : ℝ} {x : Sp n} (hσt0 : ∀ᶠ τ in 𝓝 t, 0 < σ τ x)
    (hσx0 : ∀ᶠ y in 𝓝 x, 0 < σ t y)
    (hσt : DifferentiableAt ℝ (fun τ => σ τ x) t) (hσx : DifferentiableAt ℝ (σ t) x)
    (hut : ∀ i, DifferentiableAt ℝ (fun τ => u τ x i) t)
    (hux : ∀ i, DifferentiableAt ℝ (fun y => u t y i) x) :
    IsSoundSystemAt γ σ u t x ↔ IsEulerAt κ γ (fun τ y => densityOf κ γ (σ τ y)) u t x := by
  have hA := soundConst_pos hκ hγ
  have hpos : 0 < σ t x := hσt0.self_of_nhds
  have hd : ∀ {z : ℝ}, 0 < z → DifferentiableAt ℝ (fun w : ℝ => densityOf κ γ w) z :=
    fun hz => ((differentiableAt_id.div_const _).rpow_const
      (Or.inl (div_pos hz hA).ne'))
  rw [isEulerAt_iff_isSoundSystemAt (ρ := fun τ y => densityOf κ γ (σ τ y)) hκ hγ
    (densityOf_pos hκ hγ hpos)
    (DifferentiableAt.comp (g := fun w => densityOf κ γ w) t (hd hpos) hσt)
    (DifferentiableAt.comp (g := fun w => densityOf κ γ w) x (hd hpos) hσx) hut hux]
  have e0 : soundVar κ γ (densityOf κ γ (σ t x)) = σ t x := soundVar_densityOf hκ hγ hpos.le
  have et : dt (fun τ y => soundVar κ γ (densityOf κ γ (σ τ y))) t x = dt σ t x := by
    simp only [dt]
    exact Filter.EventuallyEq.deriv_eq (hσt0.mono fun τ hτ => soundVar_densityOf hκ hγ hτ.le)
  have ex : ∀ k, dx (fun τ y => soundVar κ γ (densityOf κ γ (σ τ y))) t x k = dx σ t x k := by
    intro k
    simp only [dx]
    rw [Filter.EventuallyEq.fderiv_eq (hσx0.mono fun y hy => soundVar_densityOf hκ hγ hy.le)]
  unfold IsSoundSystemAt
  simp only [et, ex, e0]

/-! ### Matrix form -/

/-- The state `U = (σ, u)`. -/
def state (σ : ℝ → Sp n → ℝ) (u : ℝ → Sp n → Fin n → ℝ) (τ : ℝ) (y : Sp n) :
    Fin (n + 1) → ℝ :=
  Fin.cons (σ τ y) (u τ y)

/-- The sound-speed system is `∂ₜU + Σₖ Aₖ(U) ∂ₖU = 0` with `Aₖ = eulerMatrix`. -/
theorem isSoundSystemAt_iff_matrix (σ : ℝ → Sp n → ℝ) (u : ℝ → Sp n → Fin n → ℝ) (t : ℝ)
    (x : Sp n) :
    IsSoundSystemAt γ σ u t x ↔ ∀ c : Fin (n + 1),
      dt (fun τ y => state σ u τ y c) t x +
        ∑ k, (eulerMatrix γ (σ t x) (u t x) k *ᵥ fun c' => dx (fun τ y => state σ u τ y c') t x k)
          c = 0 := by
  have e0 : dt (fun τ y => state σ u τ y 0) t x + ∑ k, (eulerMatrix γ (σ t x) (u t x) k *ᵥ
      fun c' => dx (fun τ y => state σ u τ y c') t x k) 0 =
      dt σ t x + ∑ k, u t x k * dx σ t x k +
        delta γ * σ t x * ∑ k, dx (fun τ y => u τ y k) t x k := by
    simp only [eulerMatrix_mulVec_zero, state, Fin.cons_zero, Fin.cons_succ]
    rw [Finset.sum_add_distrib, Finset.mul_sum, ← add_assoc]
  have es : ∀ i : Fin n, dt (fun τ y => state σ u τ y i.succ) t x +
      ∑ k, (eulerMatrix γ (σ t x) (u t x) k *ᵥ
        fun c' => dx (fun τ y => state σ u τ y c') t x k) i.succ =
      dt (fun τ y => u τ y i) t x + ∑ k, u t x k * dx (fun τ y => u τ y i) t x k +
        delta γ * σ t x * dx σ t x i := fun i => by
    simp only [eulerMatrix_mulVec_succ, state, Fin.cons_zero, Fin.cons_succ, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← add_assoc]
  unfold IsSoundSystemAt
  rw [Fin.forall_fin_succ, e0]
  simp only [es]

end Equivalence

end FluidEquations.CompressibleEuler

end
