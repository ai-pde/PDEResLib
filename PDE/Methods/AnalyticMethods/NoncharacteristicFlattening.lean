import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import PDE.Background.Calculus.SecondDirectionalDerivativeC2

/-!
# The noncharacteristic condition for a curved initial hypersurface

Following Evans §3.2.3: for a fully nonlinear first-order equation `F(Du, u, x) = 0` in `ℝⁿ`
with data on a hypersurface `Γ`, the **characteristic direction** at the jet `(p⁰, z⁰, x⁰)` is
`D_pF(p⁰, z⁰, x⁰)`, and `Γ` is **noncharacteristic** at `x⁰` when this direction is transverse
to `Γ`, i.e. `D_pF(p⁰, z⁰, x⁰) · ν(x⁰) ≠ 0` for a (unit) normal `ν(x⁰)` (Evans (36)).

When `Γ` is *flat* near `x⁰`, `Γ ⊆ {xₙ = 0}`, the normal is `eₙ` and the condition is
`F_{pₙ}(p⁰, z⁰, x⁰) ≠ 0` (Evans (33)).  When `Γ` is not flat, Evans flattens it by a `C¹` change
of variables `y = Φ(x)`, `x = Ψ(y)` with `Φ(Γ ∩ V) ⊆ {yₙ = 0}`; the unknown `v = u ∘ Ψ` solves
the transformed equation `G(q, w, y) = F((DΦ(Ψ y))ᵀ q, w, Ψ y)` (Evans (35)), and the flat
condition `G_{qₙ} ≠ 0` for `G` is, by the chain rule, exactly (36).

Everything is formulated on `EuclideanSpace ℝ (Fin n)`:

* `charDir F p z x = ∇_p F(p, z, x)` (the gradient in `p`), with `⟪charDir, v⟫ = D_pF · v`
  (`inner_charDir`);
* `IsNoncharacteristicAt F p z x ν : ⟪D_pF, ν⟫ ≠ 0`; independence of the sign/scale of `ν`
  (`isNoncharacteristicAt_smul_iff`, `isNoncharacteristicAt_neg_iff`); the tangent-space reading
  `⟪D_pF, ν⟫ = 0 ↔ D_pF ∈ (ℝ ∙ ν)ᗮ` (`inner_charDir_eq_zero_iff_mem_orthogonal`);
* the flat case `ν = eᵢ`: `IsNoncharacteristicAt … (single i 1) ↔ ∂F/∂pᵢ ≠ 0`
  (`isNoncharacteristicAt_single_iff`);
* `flattenedEq F Φ Ψ q w y = F ((DΦ(Ψ y))* q, w, Ψ y)`, the transformed equation, and the
  chain-rule computation `∂G/∂qᵢ = ⟪D_pF, ∇Φⁱ(x⁰)⟫` (`fderiv_flattenedEq_single`);
* the gradient `∇Φⁱ(x⁰)` of the flattening coordinate is orthogonal to every curve in
  `Γ ∩ V ⊆ {Φⁱ = 0}` through `x⁰`, i.e. it is a normal to `Γ` (`inner_gradient_coord_tangent`);
* **Evans (36)** (`isNoncharacteristicAt_iff_flattened`): for any normal `ν = c • ∇Φⁱ(x⁰)`,
  `c ≠ 0`, the flat noncharacteristic condition for the transformed equation is equivalent to
  `⟪D_pF(p⁰, z⁰, x⁰), ν⟫ ≠ 0`;
* the **curve tangent space** `curveTangentSpace Γ x₀` (velocities of curves in `Γ` through
  `x₀`) and, for a `C¹` local inverse pair `Φ, Ψ` straightening `Γ` near `x₀`
  (`x ∈ Γ ↔ Φⁱ x = 0` near `x₀`): every vector orthogonal to the tangent space is a multiple of
  `∇Φⁱ(x₀)` (`eq_smul_gradient_coord_of_orthogonal`), the tangent space is `{q : ⟪q, ν⟫ = 0}`
  for any nonzero normal `ν` (`curveTangentSpace_eq_of_orthogonal`), and Evans (36) holds for
  any nonzero normal defined intrinsically (`isNoncharacteristicAt_iff_flattened_of_orthogonal`).
-/

open InnerProductSpace Topology Filter

namespace NoncharacteristicSurface

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-! ## The characteristic direction and the noncharacteristic condition -/

/-- The characteristic direction `D_pF(p, z, x)`: the gradient of `F` in its first argument. -/
noncomputable def charDir (F : 𝔼 → ℝ → 𝔼 → ℝ) (p : 𝔼) (z : ℝ) (x : 𝔼) : 𝔼 :=
  gradient (fun p => F p z x) p

/-- `D_pF · v` is the directional derivative of `F` in `p`. -/
theorem inner_charDir (F : 𝔼 → ℝ → 𝔼 → ℝ) (p : 𝔼) (z : ℝ) (x : 𝔼) (v : 𝔼) :
    ⟪charDir F p z x, v⟫ = fderiv ℝ (fun p => F p z x) p v := by
  unfold charDir
  rw [← toDual_apply_apply (𝕜 := ℝ), toDual_gradient]

/-- **Noncharacteristic condition** for a hypersurface with normal `ν` at the jet `(p, z, x)`:
`D_pF(p, z, x) · ν ≠ 0` (Evans (36)). -/
def IsNoncharacteristicAt (F : 𝔼 → ℝ → 𝔼 → ℝ) (p : 𝔼) (z : ℝ) (x : 𝔼) (ν : 𝔼) : Prop :=
  ⟪charDir F p z x, ν⟫ ≠ 0

/-- The condition does not depend on the scale of the normal. -/
theorem isNoncharacteristicAt_smul_iff (F : 𝔼 → ℝ → 𝔼 → ℝ) (p : 𝔼) (z : ℝ) (x : 𝔼) {c : ℝ}
    (hc : c ≠ 0) (ν : 𝔼) :
    IsNoncharacteristicAt F p z x (c • ν) ↔ IsNoncharacteristicAt F p z x ν := by
  unfold IsNoncharacteristicAt
  rw [inner_smul_right, mul_ne_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩

/-- The condition does not depend on the sign of the normal. -/
theorem isNoncharacteristicAt_neg_iff (F : 𝔼 → ℝ → 𝔼 → ℝ) (p : 𝔼) (z : ℝ) (x : 𝔼) (ν : 𝔼) :
    IsNoncharacteristicAt F p z x (-ν) ↔ IsNoncharacteristicAt F p z x ν := by
  unfold IsNoncharacteristicAt
  rw [inner_neg_right, neg_ne_zero]

/-- The tangent space `{q : ⟪q, ν⟫ = 0}` is `(ℝ ∙ ν)ᗮ`; the characteristic direction is
tangent to `Γ` exactly when `D_pF · ν = 0`. -/
theorem inner_charDir_eq_zero_iff_mem_orthogonal (F : 𝔼 → ℝ → 𝔼 → ℝ) (p : 𝔼) (z : ℝ) (x : 𝔼)
    (ν : 𝔼) : ⟪charDir F p z x, ν⟫ = 0 ↔ charDir F p z x ∈ (ℝ ∙ ν)ᗮ :=
  (Submodule.mem_orthogonal_singleton_iff_inner_left).symm

/-- Noncharacteristic means: the characteristic direction is **not** tangent to `Γ`. -/
theorem isNoncharacteristicAt_iff_not_mem_orthogonal (F : 𝔼 → ℝ → 𝔼 → ℝ) (p : 𝔼) (z : ℝ)
    (x : 𝔼) (ν : 𝔼) :
    IsNoncharacteristicAt F p z x ν ↔ charDir F p z x ∉ (ℝ ∙ ν)ᗮ :=
  not_congr (inner_charDir_eq_zero_iff_mem_orthogonal F p z x ν)

/-- **Flat case** (Evans (33)): for the normal `eᵢ` to the coordinate hyperplane `{xᵢ = 0}`, the
noncharacteristic condition is `∂F/∂pᵢ(p, z, x) ≠ 0`. -/
theorem isNoncharacteristicAt_single_iff (F : 𝔼 → ℝ → 𝔼 → ℝ) (p : 𝔼) (z : ℝ) (x : 𝔼)
    (i : Fin n) :
    IsNoncharacteristicAt F p z x (EuclideanSpace.single i 1) ↔
      fderiv ℝ (fun p => F p z x) p (EuclideanSpace.single i 1) ≠ 0 := by
  unfold IsNoncharacteristicAt
  rw [inner_charDir]

/-! ## Flattening the hypersurface -/

/-- **The transformed equation** (Evans (35)): with `y = Φ(x)`, `x = Ψ(y)` and `v = u ∘ Ψ`, the
gradient of `u` is `p = (DΦ(x))ᵀ q` where `q = Dv(y)`, so `F(Du, u, x) = 0` becomes
`G(Dv, v, y) = 0` with `G(q, w, y) = F((DΦ(Ψ y))* q, w, Ψ y)`. -/
noncomputable def flattenedEq (F : 𝔼 → ℝ → 𝔼 → ℝ) (Φ Ψ : 𝔼 → 𝔼) (q : 𝔼) (w : ℝ) (y : 𝔼) : ℝ :=
  F (ContinuousLinearMap.adjoint (fderiv ℝ Φ (Ψ y)) q) w (Ψ y)

/-- The derivative of the transformed equation in `q`, in the direction `v`:
`D_qG(q, w, y) v = D_pF(p, w, x) ((DΦ(x))* v)` with `x = Ψ y`, `p = (DΦ(x))* q`. -/
theorem fderiv_flattenedEq (F : 𝔼 → ℝ → 𝔼 → ℝ) (Φ Ψ : 𝔼 → 𝔼) (q : 𝔼) (w : ℝ) (y : 𝔼)
    (hF : DifferentiableAt ℝ (fun p => F p w (Ψ y))
      (ContinuousLinearMap.adjoint (fderiv ℝ Φ (Ψ y)) q)) (v : 𝔼) :
    fderiv ℝ (fun q => flattenedEq F Φ Ψ q w y) q v =
      ⟪charDir F (ContinuousLinearMap.adjoint (fderiv ℝ Φ (Ψ y)) q) w (Ψ y),
        ContinuousLinearMap.adjoint (fderiv ℝ Φ (Ψ y)) v⟫ := by
  set A := ContinuousLinearMap.adjoint (fderiv ℝ Φ (Ψ y)) with hA
  have hcomp : (fun q => flattenedEq F Φ Ψ q w y) = (fun p => F p w (Ψ y)) ∘ A := rfl
  rw [hcomp, fderiv_comp q hF A.differentiableAt, A.fderiv, ContinuousLinearMap.comp_apply,
    inner_charDir]

/-- The `i`-th component of `DΦ(x) d` is the derivative of the coordinate `Φⁱ = x ↦ Φ x i`, i.e.
`⟪∇Φⁱ(x), d⟫`. -/
theorem fderiv_apply_coord {Φ : 𝔼 → 𝔼} {x : 𝔼} (hΦ : DifferentiableAt ℝ Φ x) (i : Fin n)
    (d : 𝔼) : fderiv ℝ Φ x d i = ⟪gradient (fun x => Φ x i) x, d⟫ := by
  rw [← toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
  have hcomp : (fun x => Φ x i) = (PiLp.proj 2 (fun _ : Fin n => ℝ) i : 𝔼 →L[ℝ] ℝ) ∘ Φ := rfl
  rw [hcomp, fderiv_comp x (PiLp.proj 2 (fun _ : Fin n => ℝ) i).differentiableAt hΦ,
    ContinuousLinearMap.fderiv]
  rfl

/-- **Chain rule for the flattened normal derivative:** `∂G/∂qᵢ(q, w, y) = ⟪D_pF(p, w, x), ∇Φⁱ(x)⟫`
with `x = Ψ y`, `p = (DΦ(x))* q`. -/
theorem fderiv_flattenedEq_single (F : 𝔼 → ℝ → 𝔼 → ℝ) {Φ : 𝔼 → 𝔼} (Ψ : 𝔼 → 𝔼) (q : 𝔼) (w : ℝ)
    (y : 𝔼) (hΦ : DifferentiableAt ℝ Φ (Ψ y))
    (hF : DifferentiableAt ℝ (fun p => F p w (Ψ y))
      (ContinuousLinearMap.adjoint (fderiv ℝ Φ (Ψ y)) q)) (i : Fin n) :
    fderiv ℝ (fun q => flattenedEq F Φ Ψ q w y) q (EuclideanSpace.single i 1) =
      ⟪charDir F (ContinuousLinearMap.adjoint (fderiv ℝ Φ (Ψ y)) q) w (Ψ y),
        gradient (fun x => Φ x i) (Ψ y)⟫ := by
  rw [fderiv_flattenedEq F Φ Ψ q w y hF, ContinuousLinearMap.adjoint_inner_right,
    EuclideanSpace.inner_single_right, fderiv_apply_coord hΦ]
  simp only [conj_trivial, one_mul]
  exact real_inner_comm _ _

/-- **`∇Φⁱ(x⁰)` is normal to `Γ`.** If the flattening coordinate `Φⁱ` vanishes along a curve
`γ` in `Γ` through `x⁰ = γ 0`, then `∇Φⁱ(x⁰)` is orthogonal to the tangent vector `γ'(0)`. -/
theorem inner_gradient_coord_tangent {Φ : 𝔼 → 𝔼} {γ : ℝ → 𝔼} {γ' : 𝔼}
    (hΦ : DifferentiableAt ℝ Φ (γ 0)) (hγ : HasDerivAt γ γ' 0) (i : Fin n)
    (hΓ : ∀ᶠ t in nhds 0, Φ (γ t) i = 0) :
    ⟪gradient (fun x => Φ x i) (γ 0), γ'⟫ = 0 := by
  have hcoord : DifferentiableAt ℝ (fun x => Φ x i) (γ 0) := by
    have hcomp : (fun x => Φ x i) = (PiLp.proj 2 (fun _ : Fin n => ℝ) i : 𝔼 →L[ℝ] ℝ) ∘ Φ := rfl
    rw [hcomp]
    exact (PiLp.proj 2 (fun _ : Fin n => ℝ) i).differentiableAt.comp _ hΦ
  have h1 : HasDerivAt (fun t => Φ (γ t) i)
      (fderiv ℝ (fun x => Φ x i) (γ 0) γ') 0 :=
    hcoord.hasFDerivAt.comp_hasDerivAt 0 hγ
  have h2 : HasDerivAt (fun t => Φ (γ t) i) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hΓ.mono fun t ht => ht)
  have h3 := h1.unique h2
  rw [← toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
  exact h3

/-- **Evans (36).** Let `Φ` flatten `Γ` near `x⁰ = Ψ y⁰` (so that `∇Φⁱ(x⁰)` is a normal to `Γ`
at `x⁰`, by `inner_gradient_coord_tangent`), let `ν = c • ∇Φⁱ(x⁰)` be a normal (e.g. the unit
normal, `c = ‖∇Φⁱ(x⁰)‖⁻¹`), and let `p⁰ = (DΦ(x⁰))* q⁰`.  Then the flat noncharacteristic
condition `G_{qᵢ}(q⁰, z⁰, y⁰) ≠ 0` for the transformed equation holds iff
`D_pF(p⁰, z⁰, x⁰) · ν ≠ 0`. -/
theorem isNoncharacteristicAt_iff_flattened (F : 𝔼 → ℝ → 𝔼 → ℝ) {Φ : 𝔼 → 𝔼} (Ψ : 𝔼 → 𝔼)
    (q : 𝔼) (z : ℝ) (y : 𝔼) (hΦ : DifferentiableAt ℝ Φ (Ψ y))
    (hF : DifferentiableAt ℝ (fun p => F p z (Ψ y))
      (ContinuousLinearMap.adjoint (fderiv ℝ Φ (Ψ y)) q)) (i : Fin n) {c : ℝ} (hc : c ≠ 0)
    {ν : 𝔼} (hν : ν = c • gradient (fun x => Φ x i) (Ψ y)) :
    IsNoncharacteristicAt F (ContinuousLinearMap.adjoint (fderiv ℝ Φ (Ψ y)) q) z (Ψ y) ν ↔
      fderiv ℝ (fun q => flattenedEq F Φ Ψ q z y) q (EuclideanSpace.single i 1) ≠ 0 := by
  rw [hν, isNoncharacteristicAt_smul_iff F _ _ _ hc, fderiv_flattenedEq_single F Ψ q z y hΦ hF i]
  rfl

/-! ## The curve tangent space and local inverses -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **(curve) tangent space** of a set `Γ` at `x₀`: the velocities `γ'(0)` of differentiable
curves `γ` with `γ 0 = x₀` lying in `Γ` for `t` near `0`. -/
def curveTangentSpace (Γ : Set E) (x₀ : E) : Set E :=
  {v | ∃ γ : ℝ → E, γ 0 = x₀ ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Γ}

theorem mem_curveTangentSpace {Γ : Set E} {x₀ v : E} :
    v ∈ curveTangentSpace Γ x₀ ↔
      ∃ γ : ℝ → E, γ 0 = x₀ ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Γ := Iff.rfl

/-- Chain rule for a local left inverse: if `Ψ ∘ Φ = id` near `x₀` and both maps are
differentiable, then `DΨ(Φ x₀) ∘ DΦ(x₀) = id`. -/
theorem fderiv_comp_fderiv_eq_id_of_eventually {Φ : E → F} {Ψ : F → E} {x₀ : E}
    (hΦ : DifferentiableAt ℝ Φ x₀) (hΨ : DifferentiableAt ℝ Ψ (Φ x₀))
    (h : ∀ᶠ x in 𝓝 x₀, Ψ (Φ x) = x) :
    (fderiv ℝ Ψ (Φ x₀)).comp (fderiv ℝ Φ x₀) = ContinuousLinearMap.id ℝ E := by
  have h1 : fderiv ℝ (Ψ ∘ Φ) x₀ = (fderiv ℝ Ψ (Φ x₀)).comp (fderiv ℝ Φ x₀) :=
    fderiv_comp x₀ hΨ hΦ
  have h2 : fderiv ℝ (Ψ ∘ Φ) x₀ = fderiv ℝ id x₀ :=
    Filter.EventuallyEq.fderiv_eq (by filter_upwards [h] with x hx using hx)
  rw [← h1, h2, fderiv_id]

/-- Velocity of the image curve `t ↦ Ψ (y₀ + t • w)` at `t = 0`: `DΨ(y₀) w`. -/
theorem hasDerivAt_comp_const_add_smul {Ψ : F → E} {y₀ : F} (hΨ : DifferentiableAt ℝ Ψ y₀)
    (w : F) : HasDerivAt (fun t : ℝ => Ψ (y₀ + t • w)) (fderiv ℝ Ψ y₀ w) 0 := by
  have h0 : HasFDerivAt Ψ (fderiv ℝ Ψ y₀) ((fun t : ℝ => y₀ + t • w) 0) := by
    simpa using hΨ.hasFDerivAt
  exact h0.comp_hasDerivAt 0 (DirectionalDerivative.hasDerivAt_line y₀ w 0)

end General

/-- `(DΦ(x))* eᵢ = ∇Φⁱ(x)`: the adjoint of the Jacobian applied to the `i`-th basis vector is the
gradient of the `i`-th coordinate function. -/
theorem adjoint_fderiv_single {Φ : 𝔼 → 𝔼} {x : 𝔼} (hΦ : DifferentiableAt ℝ Φ x) (i : Fin n) :
    ContinuousLinearMap.adjoint (fderiv ℝ Φ x) (EuclideanSpace.single i 1) =
      gradient (fun x => Φ x i) x := by
  apply ext_inner_right ℝ
  intro d
  rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_single_left,
    fderiv_apply_coord hΦ]
  simp

/-- The gradient of the coordinate function `x ↦ xᵢ` is `eᵢ`. -/
theorem gradient_coord (i : Fin n) (x : 𝔼) :
    gradient (fun x : 𝔼 => x i) x = EuclideanSpace.single i 1 := by
  have h := adjoint_fderiv_single (Φ := fun x : 𝔼 => x) differentiableAt_id i (x := x)
  simpa [fderiv_fun_id, ContinuousLinearMap.adjoint_id] using h.symm

/-! ## Curves in a straightened hypersurface -/

/-- If `Φ` straightens `Γ` near `x₀ ∈ Γ` (`x ∈ Γ ↔ Φⁱ x = 0` near `x₀`) and `Ψ = Φ⁻¹` near
`y₀ = Φ x₀`, then for every `w` with `wᵢ = 0` the curve `t ↦ Ψ(y₀ + t • w)` lies in `Γ` for `t`
near `0`. -/
theorem eventually_mem_of_flattening {Φ Ψ : 𝔼 → 𝔼} {Γ : Set 𝔼} {x₀ : 𝔼} {i : Fin n}
    (hx₀ : x₀ ∈ Γ) (hΨc : ContinuousAt Ψ (Φ x₀))
    (hΦΨ : ∀ᶠ y in 𝓝 (Φ x₀), Φ (Ψ y) = y) (hflat : ∀ᶠ x in 𝓝 x₀, x ∈ Γ ↔ Φ x i = 0)
    (hΨΦ₀ : Ψ (Φ x₀) = x₀) {w : 𝔼} (hw : w i = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Ψ (Φ x₀ + t • w) ∈ Γ := by
  have hline : Tendsto (fun t : ℝ => Φ x₀ + t • w) (𝓝 0) (𝓝 (Φ x₀)) := by
    have := (DirectionalDerivative.hasDerivAt_line (Φ x₀) w 0).continuousAt.tendsto
    simpa using this
  have hcurve : Tendsto (fun t : ℝ => Ψ (Φ x₀ + t • w)) (𝓝 0) (𝓝 x₀) := by
    have := hΨc.tendsto.comp hline
    rwa [hΨΦ₀] at this
  have h0 : Φ x₀ i = 0 := (hflat.self_of_nhds).mp hx₀
  filter_upwards [hline.eventually hΦΨ, hcurve.eventually hflat] with t ht1 ht2
  rw [ht2, ht1]
  simp [hw, h0]

/-- Every vector `v` with `⟪∇Φⁱ(x₀), v⟫ = 0` is the velocity of a curve in `Γ` through `x₀`:
`t ↦ Ψ(Φ x₀ + t • DΦ(x₀) v)`. -/
theorem mem_curveTangentSpace_of_inner_gradient_eq_zero {Φ Ψ : 𝔼 → 𝔼} {Γ : Set 𝔼} {x₀ : 𝔼}
    {i : Fin n} (hx₀ : x₀ ∈ Γ)
    (hΦ : DifferentiableAt ℝ Φ x₀) (hΨ : DifferentiableAt ℝ Ψ (Φ x₀))
    (hΨΦ : ∀ᶠ x in 𝓝 x₀, Ψ (Φ x) = x) (hΦΨ : ∀ᶠ y in 𝓝 (Φ x₀), Φ (Ψ y) = y)
    (hflat : ∀ᶠ x in 𝓝 x₀, x ∈ Γ ↔ Φ x i = 0) {v : 𝔼}
    (hv : ⟪gradient (fun x => Φ x i) x₀, v⟫ = 0) : v ∈ curveTangentSpace Γ x₀ := by
  have hΨΦ₀ : Ψ (Φ x₀) = x₀ := hΨΦ.self_of_nhds
  refine mem_curveTangentSpace.mpr
    ⟨fun t => Ψ (Φ x₀ + t • fderiv ℝ Φ x₀ v), by simpa using hΨΦ₀, ?_, ?_⟩
  · have h := hasDerivAt_comp_const_add_smul hΨ (fderiv ℝ Φ x₀ v)
    have hid : fderiv ℝ Ψ (Φ x₀) (fderiv ℝ Φ x₀ v) = v := by
      have := congrArg (fun L : 𝔼 →L[ℝ] 𝔼 => L v)
        (fderiv_comp_fderiv_eq_id_of_eventually hΦ hΨ hΨΦ)
      simpa using this
    rwa [hid] at h
  · apply eventually_mem_of_flattening hx₀ hΨ.continuousAt hΦΨ hflat hΨΦ₀
    rw [fderiv_apply_coord hΦ, hv]

/-- The flattening gradient `∇Φⁱ(x₀)` is orthogonal to the curve tangent space of `Γ` at `x₀`
(it only needs `Γ ⊆ {Φⁱ = 0}` near `x₀`). -/
theorem inner_gradient_coord_eq_zero_of_mem {Φ : 𝔼 → 𝔼} {Γ : Set 𝔼} {x₀ : 𝔼} {i : Fin n}
    (hΦ : DifferentiableAt ℝ Φ x₀)
    (hflat : ∀ᶠ x in 𝓝 x₀, x ∈ Γ → Φ x i = 0) {v : 𝔼} (hv : v ∈ curveTangentSpace Γ x₀) :
    ⟪gradient (fun x => Φ x i) x₀, v⟫ = 0 := by
  obtain ⟨γ, hγ0, hγ, hγΓ⟩ := hv
  subst hγ0
  apply inner_gradient_coord_tangent hΦ hγ i
  filter_upwards [hγ.continuousAt.tendsto.eventually hflat, hγΓ] with t ht1 ht2
  exact ht1 ht2

/-- **A normal to a straightened hypersurface is a multiple of `∇Φⁱ(x₀)`.** If `ν` is orthogonal
to every curve velocity in `Γ` at `x₀`, then `ν = c • ∇Φⁱ(x₀)` with `c = ⟪ν, DΨ(y₀) eᵢ⟫`. -/
theorem eq_smul_gradient_coord_of_orthogonal {Φ Ψ : 𝔼 → 𝔼} {Γ : Set 𝔼} {x₀ : 𝔼} {i : Fin n}
    (hx₀ : x₀ ∈ Γ)
    (hΦ : DifferentiableAt ℝ Φ x₀) (hΨ : DifferentiableAt ℝ Ψ (Φ x₀))
    (hΨΦ : ∀ᶠ x in 𝓝 x₀, Ψ (Φ x) = x) (hΦΨ : ∀ᶠ y in 𝓝 (Φ x₀), Φ (Ψ y) = y)
    (hflat : ∀ᶠ x in 𝓝 x₀, x ∈ Γ ↔ Φ x i = 0) {ν : 𝔼}
    (hν : ∀ v ∈ curveTangentSpace Γ x₀, ⟪v, ν⟫ = 0) :
    ν = ⟪ν, fderiv ℝ Ψ (Φ x₀) (EuclideanSpace.single i 1)⟫ •
      gradient (fun x => Φ x i) x₀ := by
  set A := fderiv ℝ Φ x₀ with hA
  set B := fderiv ℝ Ψ (Φ x₀) with hB
  have hBA : B.comp A = ContinuousLinearMap.id ℝ 𝔼 :=
    fderiv_comp_fderiv_eq_id_of_eventually hΦ hΨ hΨΦ
  have hadj : (ContinuousLinearMap.adjoint A).comp (ContinuousLinearMap.adjoint B) =
      ContinuousLinearMap.id ℝ 𝔼 := by
    rw [← ContinuousLinearMap.adjoint_comp B A, hBA, ContinuousLinearMap.adjoint_id]
  have hΨΦ₀ : Ψ (Φ x₀) = x₀ := hΨΦ.self_of_nhds
  -- `B* ν` is a multiple of `eᵢ`
  have hBν : ContinuousLinearMap.adjoint B ν =
      (ContinuousLinearMap.adjoint B ν) i • EuclideanSpace.single i 1 := by
    apply PiLp.ext
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · have hmem : B (EuclideanSpace.single j 1) ∈ curveTangentSpace Γ x₀ := by
        refine mem_curveTangentSpace.mpr
          ⟨fun t => Ψ (Φ x₀ + t • EuclideanSpace.single j 1), by simpa using hΨΦ₀,
          hasDerivAt_comp_const_add_smul hΨ _, ?_⟩
        exact eventually_mem_of_flattening hx₀ hΨ.continuousAt hΦΨ hflat hΨΦ₀
          (by simp [EuclideanSpace.single, hj])
      have h0 : ⟪ContinuousLinearMap.adjoint B ν, EuclideanSpace.single j 1⟫ = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
        exact hν _ hmem
      rw [EuclideanSpace.inner_single_right] at h0
      simp only [conj_trivial, one_mul] at h0
      simp [h0, EuclideanSpace.single, hj]
  have hν' : ν = ContinuousLinearMap.adjoint A (ContinuousLinearMap.adjoint B ν) := by
    have := congrArg (fun L : 𝔼 →L[ℝ] 𝔼 => L ν) hadj
    simpa using this.symm
  have hc : (ContinuousLinearMap.adjoint B ν) i = ⟪ν, B (EuclideanSpace.single i 1)⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    simp [EuclideanSpace.inner_single_right]
  have key : ν = (ContinuousLinearMap.adjoint B ν) i • gradient (fun x => Φ x i) x₀ := by
    conv_lhs => rw [hν', hBν]
    rw [map_smul, adjoint_fderiv_single hΦ i]
  rwa [hc] at key


/-- A nonzero normal to a straightened hypersurface is a nonzero multiple of `∇Φⁱ(x₀)`. -/
theorem exists_smul_gradient_coord_of_orthogonal {Φ Ψ : 𝔼 → 𝔼} {Γ : Set 𝔼} {x₀ : 𝔼}
    {i : Fin n} (hx₀ : x₀ ∈ Γ)
    (hΦ : DifferentiableAt ℝ Φ x₀) (hΨ : DifferentiableAt ℝ Ψ (Φ x₀))
    (hΨΦ : ∀ᶠ x in 𝓝 x₀, Ψ (Φ x) = x) (hΦΨ : ∀ᶠ y in 𝓝 (Φ x₀), Φ (Ψ y) = y)
    (hflat : ∀ᶠ x in 𝓝 x₀, x ∈ Γ ↔ Φ x i = 0) {ν : 𝔼} (hν0 : ν ≠ 0)
    (hν : ∀ v ∈ curveTangentSpace Γ x₀, ⟪v, ν⟫ = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ν = c • gradient (fun x => Φ x i) x₀ := by
  have h := eq_smul_gradient_coord_of_orthogonal hx₀ hΦ hΨ hΨΦ hΦΨ hflat hν
  refine ⟨_, ?_, h⟩
  rintro hc
  rw [hc, zero_smul] at h
  exact hν0 h

/-- **The tangent space of a straightened hypersurface is `{q : ⟪q, ν⟫ = 0}`** for any nonzero
normal `ν` (the source's "`T_{x⁰}Γ = {q : q · ν(x⁰) = 0}`"). -/
theorem curveTangentSpace_eq_of_orthogonal {Φ Ψ : 𝔼 → 𝔼} {Γ : Set 𝔼} {x₀ : 𝔼} {i : Fin n}
    (hx₀ : x₀ ∈ Γ)
    (hΦ : DifferentiableAt ℝ Φ x₀) (hΨ : DifferentiableAt ℝ Ψ (Φ x₀))
    (hΨΦ : ∀ᶠ x in 𝓝 x₀, Ψ (Φ x) = x) (hΦΨ : ∀ᶠ y in 𝓝 (Φ x₀), Φ (Ψ y) = y)
    (hflat : ∀ᶠ x in 𝓝 x₀, x ∈ Γ ↔ Φ x i = 0) {ν : 𝔼} (hν0 : ν ≠ 0)
    (hν : ∀ v ∈ curveTangentSpace Γ x₀, ⟪v, ν⟫ = 0) :
    curveTangentSpace Γ x₀ = {q | ⟪q, ν⟫ = 0} := by
  obtain ⟨c, hc, hνc⟩ := exists_smul_gradient_coord_of_orthogonal hx₀ hΦ hΨ hΨΦ hΦΨ hflat hν0 hν
  ext q
  constructor
  · exact hν q
  · intro hq
    apply mem_curveTangentSpace_of_inner_gradient_eq_zero hx₀ hΦ hΨ hΨΦ hΦΨ hflat
    have hq' : ⟪q, ν⟫ = 0 := hq
    rw [hνc, inner_smul_right, mul_eq_zero] at hq'
    rw [real_inner_comm]
    exact hq'.resolve_left hc

/-- **Evans (36), intrinsic form.** Let `Φ, Ψ` be a `C¹` local inverse pair straightening `Γ`
near `x⁰ ∈ Γ` (`x ∈ Γ ↔ Φⁱ x = 0` near `x⁰`), let `p⁰ = (DΦ(x⁰))* q⁰`, and let `ν ≠ 0` be any
normal to `Γ` at `x⁰` (orthogonal to every curve velocity in `Γ` at `x⁰`).  Then the
noncharacteristic condition `⟪D_pF(p⁰, z⁰, x⁰), ν⟫ ≠ 0` holds iff the flat condition
`G_{qᵢ}(q⁰, z⁰, y⁰) ≠ 0`, `y⁰ = Φ(x⁰)`, holds for the transformed equation
`G(q, w, y) = F((DΦ(Ψ y))* q, w, Ψ y)`. -/
theorem isNoncharacteristicAt_iff_flattened_of_orthogonal (F : 𝔼 → ℝ → 𝔼 → ℝ) {Φ Ψ : 𝔼 → 𝔼}
    {Γ : Set 𝔼} {x₀ : 𝔼} {i : Fin n} (hx₀ : x₀ ∈ Γ)
    (hΦ : DifferentiableAt ℝ Φ x₀) (hΨ : DifferentiableAt ℝ Ψ (Φ x₀))
    (hΨΦ : ∀ᶠ x in 𝓝 x₀, Ψ (Φ x) = x) (hΦΨ : ∀ᶠ y in 𝓝 (Φ x₀), Φ (Ψ y) = y)
    (hflat : ∀ᶠ x in 𝓝 x₀, x ∈ Γ ↔ Φ x i = 0) (q : 𝔼) (z : ℝ)
    (hF : DifferentiableAt ℝ (fun p => F p z x₀) (ContinuousLinearMap.adjoint (fderiv ℝ Φ x₀) q))
    {ν : 𝔼} (hν0 : ν ≠ 0) (hν : ∀ v ∈ curveTangentSpace Γ x₀, ⟪v, ν⟫ = 0) :
    IsNoncharacteristicAt F (ContinuousLinearMap.adjoint (fderiv ℝ Φ x₀) q) z x₀ ν ↔
      fderiv ℝ (fun q => flattenedEq F Φ Ψ q z (Φ x₀)) q (EuclideanSpace.single i 1) ≠ 0 := by
  have hΨΦ₀ : Ψ (Φ x₀) = x₀ := hΨΦ.self_of_nhds
  obtain ⟨c, hc, hνc⟩ := exists_smul_gradient_coord_of_orthogonal hx₀ hΦ hΨ hΨΦ hΦΨ hflat hν0 hν
  have hΦ' : DifferentiableAt ℝ Φ (Ψ (Φ x₀)) := by rwa [hΨΦ₀]
  have hF' : DifferentiableAt ℝ (fun p => F p z (Ψ (Φ x₀)))
      (ContinuousLinearMap.adjoint (fderiv ℝ Φ (Ψ (Φ x₀))) q) := by rwa [hΨΦ₀]
  have key := isNoncharacteristicAt_iff_flattened F Ψ q z (Φ x₀) hΦ' hF' i hc (ν := ν)
    (by rw [hΨΦ₀]; exact hνc)
  rwa [hΨΦ₀] at key

end NoncharacteristicSurface
