import PDEResearchLib.ConvexIntegration.Torus.SmoothNorms
import PDEResearchLib.ConvexIntegration.Torus.Calculus
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Volume-preserving diffeomorphisms of the torus

The convex-integration schemes with *Lagrangian* (flow-map) corrections — Modena–Székelyhidi
(Calc. Var. 2019), Modena–Sattig, and the Euler/Navier–Stokes schemes of Buckmaster, De Lellis,
Isett, Székelyhidi, Vicol — compose fast-oscillating building blocks with diffeomorphisms
`Φ : 𝕋^d → 𝕋^d` that preserve the volume (inverse flow maps of divergence-free fields). This
folder provides the corresponding toolkit, generic in `Φ`, on top of the "`Φ = id`" results of the
`ConvexIntegration` library.

`Torus.SDiff ι` is the type of **volume-preserving smooth diffeomorphisms** of `𝕋^ι`, modelled
(like all functions on the torus in the library) on `ℝ^ι = ι → ℝ`:

* a smooth bijection `Φ` of `ℝ^ι` with smooth inverse `Ψ = Φ.invFun`,
* commuting with the lattice: `Φ (x + k) = Φ x + k` for `k ∈ ℤ^ι`,
* with `|det DΦ| = 1`.

(The name follows the usual notation `SDiff(M)` for volume-preserving diffeomorphisms.)

Main declarations:

* `SDiff.refl`, `SDiff.symm`, `SDiff.trans`, `SDiff.translate`: the group structure and the
  translations;
* `SDiff.fderiv_invFun_comp_fderiv`, `SDiff.fderiv_comp_fderiv_invFun`: `DΨ(Φ x) ∘ DΦ(x) = id`,
  i.e. `(DΦ(x))⁻¹ = DΨ(Φ x)` — in this formulation the cofactor bound of Lemma 3.1 of
  Modena–Székelyhidi (2019) is replaced by the data `‖DΨ‖_{C⁰}` (`SDiff.normDinv`);
* `SDiff.isPeriodic_fderiv`, `SDiff.norm_fderiv_le`: `DΦ` is periodic and bounded by
  `SDiff.normD = ‖DΦ‖_{C⁰}`;
* `SDiff.measurePreserving`: `Φ` preserves Lebesgue measure on `ℝ^ι` (from `|det DΦ| = 1` and
  Mathlib's change-of-variables formula `lintegral_image_eq_lintegral_abs_det_fderiv_mul`);
* `SDiff.apply_vadd`: `Φ` commutes with the action of the lattice, the input for the
  fundamental-domain arguments of `Diffeo/Integral.lean`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Torus

/-! ### Determinants of continuous linear endomorphisms -/

section det

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `(f.comp g).det` equals `f.det * g.det`. -/
theorem det_clm_comp (f g : E →L[ℝ] E) : (f.comp g).det = f.det * g.det :=
  LinearMap.det_comp (f : E →ₗ[ℝ] E) (g : E →ₗ[ℝ] E)

/-- `(ContinuousLinearMap.id ℝ E).det` equals one. -/
theorem det_clm_id : (ContinuousLinearMap.id ℝ E).det = 1 := by
  simp [ContinuousLinearMap.det]

end det

variable {ι : Type*} [Fintype ι]

/-- A **volume-preserving smooth diffeomorphism of the torus** `𝕋^ι`: a smooth bijection of `ℝ^ι`
with smooth inverse, commuting with the translations by `ℤ^ι`, with `|det DΦ| = 1`. -/
structure SDiff (ι : Type*) [Fintype ι] where
  /-- the map `Φ` -/
  toFun : (ι → ℝ) → ι → ℝ
  /-- the inverse map `Ψ = Φ⁻¹` -/
  invFun : (ι → ℝ) → ι → ℝ
  /-- For every `x`, `invFun (toFun x)` equals `x`. -/
  left_inv : ∀ x, invFun (toFun x) = x
  /-- For every `y`, `toFun (invFun y)` equals `y`. -/
  right_inv : ∀ y, toFun (invFun y) = y
  /-- `toFun` is smooth. -/
  contDiff_toFun : ContDiff ℝ ∞ toFun
  /-- `invFun` is smooth. -/
  contDiff_invFun : ContDiff ℝ ∞ invFun
  /-- For every `(x : ι → ℝ) (m : ι → ℤ)`, `toFun (x + latticePt m)` equals `toFun x + latticePt
  m`. -/
  toFun_add_latticePt : ∀ (x : ι → ℝ) (m : ι → ℤ), toFun (x + latticePt m) = toFun x + latticePt m
  /-- For every `x`, the absolute value of `(fderiv ℝ toFun x).det` equals one. -/
  abs_det_fderiv : ∀ x, |(fderiv ℝ toFun x).det| = 1

namespace SDiff

/-- Elements of `SDiff ι` can be evaluated as functions of type `(ι → ℝ) → ι → ℝ`. -/
instance : CoeFun (SDiff ι) fun _ => (ι → ℝ) → ι → ℝ := ⟨SDiff.toFun⟩

variable (Φ : SDiff ι)

/-- `Φ.invFun (Φ x)` equals `x`. -/
@[simp] theorem invFun_apply (x : ι → ℝ) : Φ.invFun (Φ x) = x := Φ.left_inv x

/-- `Φ (Φ.invFun y)` equals `y`. -/
@[simp] theorem apply_invFun (y : ι → ℝ) : Φ (Φ.invFun y) = y := Φ.right_inv y

/-- `Φ` is smooth. -/
theorem contDiff : ContDiff ℝ ∞ Φ := Φ.contDiff_toFun

/-- `Φ` is differentiable. -/
theorem differentiable : Differentiable ℝ Φ := Φ.contDiff.differentiable (by simp)

/-- `Φ` is continuous. -/
theorem continuous : Continuous Φ := Φ.contDiff.continuous

/-- `Φ.invFun` is differentiable. -/
theorem differentiable_invFun : Differentiable ℝ Φ.invFun :=
  Φ.contDiff_invFun.differentiable (by simp)

/-- `Φ.invFun` is continuous. -/
theorem continuous_invFun : Continuous Φ.invFun := Φ.contDiff_invFun.continuous

/-- `Φ` is injective. -/
theorem injective : Function.Injective Φ := Function.LeftInverse.injective Φ.left_inv

/-- `Φ` is surjective. -/
theorem surjective : Function.Surjective Φ := Function.RightInverse.surjective Φ.right_inv

/-- `Φ (x + latticePt m)` equals `Φ x + latticePt m`. -/
theorem apply_add_latticePt (x : ι → ℝ) (m : ι → ℤ) : Φ (x + latticePt m) = Φ x + latticePt m :=
  Φ.toFun_add_latticePt x m

/-- `Φ.invFun (y + latticePt m)` equals `Φ.invFun y + latticePt m`. -/
theorem invFun_add_latticePt (y : ι → ℝ) (m : ι → ℤ) :
    Φ.invFun (y + latticePt m) = Φ.invFun y + latticePt m := by
  apply Φ.injective
  rw [apply_invFun, apply_add_latticePt, apply_invFun]

/-! ### Derivatives -/

/-- `DΨ(Φ x) ∘ DΦ(x) = id`. -/
theorem fderiv_invFun_comp_fderiv (x : ι → ℝ) :
    (fderiv ℝ Φ.invFun (Φ x)).comp (fderiv ℝ Φ x) = ContinuousLinearMap.id ℝ (ι → ℝ) := by
  have h := fderiv_comp x (Φ.differentiable_invFun (Φ x)) (Φ.differentiable x)
  have hid : Φ.invFun ∘ Φ = id := funext Φ.left_inv
  rw [hid, fderiv_id] at h
  exact h.symm

/-- `DΦ(Ψ y) ∘ DΨ(y) = id`. -/
theorem fderiv_comp_fderiv_invFun (y : ι → ℝ) :
    (fderiv ℝ Φ (Φ.invFun y)).comp (fderiv ℝ Φ.invFun y) = ContinuousLinearMap.id ℝ (ι → ℝ) := by
  have h := fderiv_comp y (Φ.differentiable (Φ.invFun y)) (Φ.differentiable_invFun y)
  have hid : Φ ∘ Φ.invFun = id := funext Φ.right_inv
  rw [hid, fderiv_id] at h
  exact h.symm

/-- `DΨ(Φ x) (DΦ(x) v) = v`. -/
theorem fderiv_invFun_fderiv_apply (x v : ι → ℝ) :
    fderiv ℝ Φ.invFun (Φ x) (fderiv ℝ Φ x v) = v := by
  have := congrArg (fun L : (ι → ℝ) →L[ℝ] (ι → ℝ) => L v) (Φ.fderiv_invFun_comp_fderiv x)
  simpa using this

/-- `|det DΨ| = 1`. -/
theorem abs_det_fderiv_invFun (y : ι → ℝ) : |(fderiv ℝ Φ.invFun y).det| = 1 := by
  have h := congrArg ContinuousLinearMap.det (Φ.fderiv_comp_fderiv_invFun y)
  rw [det_clm_comp, det_clm_id] at h
  have h' := congrArg abs h
  rw [abs_mul, Φ.abs_det_fderiv, one_mul, abs_one] at h'
  exact h'

/-- `DΦ` is periodic. -/
theorem isPeriodic_fderiv : IsPeriodic (fderiv ℝ Φ) := fun m x => by
  have h1 : fderiv ℝ (fun y => Φ (y + latticePt m)) x = fderiv ℝ Φ (x + latticePt m) :=
    fderiv_comp_add_right _
  have h2 : (fun y => Φ (y + latticePt m)) = fun y => Φ y + latticePt m :=
    funext fun y => Φ.apply_add_latticePt y m
  rw [h2, fderiv_add_const] at h1
  exact h1.symm

/-- The Fréchet derivative of `Φ` is continuous. -/
theorem continuous_fderiv : Continuous (fderiv ℝ Φ) := Φ.contDiff.continuous_fderiv (by simp)

/-- `‖DΦ‖_{C⁰} = sup_x ‖DΦ(x)‖`. -/
noncomputable def normD : ℝ := supNorm (fderiv ℝ Φ)

/-- `Φ.normD` is nonnegative. -/
theorem normD_nonneg : 0 ≤ Φ.normD := supNorm_nonneg _

/-- The norm of `fderiv ℝ Φ x` is bounded above by `Φ.normD`. -/
theorem norm_fderiv_le (x : ι → ℝ) : ‖fderiv ℝ Φ x‖ ≤ Φ.normD :=
  Φ.isPeriodic_fderiv.norm_le_supNorm Φ.continuous_fderiv x

/-! ### The group structure -/

/-- The inverse diffeomorphism `Ψ = Φ⁻¹`. -/
def symm : SDiff ι where
  toFun := Φ.invFun
  invFun := Φ
  left_inv := Φ.right_inv
  right_inv := Φ.left_inv
  contDiff_toFun := Φ.contDiff_invFun
  contDiff_invFun := Φ.contDiff_toFun
  toFun_add_latticePt := Φ.invFun_add_latticePt
  abs_det_fderiv := Φ.abs_det_fderiv_invFun

/-- `Φ.symm y` equals `Φ.invFun y`. -/
@[simp] theorem symm_apply (y : ι → ℝ) : Φ.symm y = Φ.invFun y := rfl

/-- `Φ.symm.invFun` equals `Φ.toFun`. -/
@[simp] theorem symm_invFun : Φ.symm.invFun = Φ.toFun := rfl

/-- `Φ.symm.symm` equals `Φ`. -/
@[simp] theorem symm_symm : Φ.symm.symm = Φ := rfl

/-- `‖DΨ‖_{C⁰} = ‖(DΦ)⁻¹‖_{C⁰}`. -/
noncomputable def normDinv : ℝ := Φ.symm.normD

/-- `Φ.normDinv` is nonnegative. -/
theorem normDinv_nonneg : 0 ≤ Φ.normDinv := Φ.symm.normD_nonneg

/-- The norm of `fderiv ℝ Φ.invFun y` is bounded above by `Φ.normDinv`. -/
theorem norm_fderiv_invFun_le (y : ι → ℝ) : ‖fderiv ℝ Φ.invFun y‖ ≤ Φ.normDinv :=
  Φ.symm.norm_fderiv_le y

/-- The identity. -/
protected def refl (ι : Type*) [Fintype ι] : SDiff ι where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  contDiff_toFun := contDiff_id
  contDiff_invFun := contDiff_id
  toFun_add_latticePt _ _ := rfl
  abs_det_fderiv x := by rw [fderiv_id, det_clm_id, abs_one]

/-- `SDiff.refl ι x` equals `x`. -/
@[simp] theorem refl_apply (x : ι → ℝ) : SDiff.refl ι x = x := rfl

/-- `(SDiff.refl ι).invFun` equals `id`. -/
@[simp] theorem refl_invFun : (SDiff.refl ι).invFun = id := rfl

/-- The composition `Φ' ∘ Φ`. -/
def trans (Φ' : SDiff ι) : SDiff ι where
  toFun x := Φ' (Φ x)
  invFun y := Φ.invFun (Φ'.invFun y)
  left_inv x := by simp
  right_inv y := by simp
  contDiff_toFun := Φ'.contDiff.comp Φ.contDiff
  contDiff_invFun := Φ.contDiff_invFun.comp Φ'.contDiff_invFun
  toFun_add_latticePt x m := by
    show Φ' (Φ (x + latticePt m)) = Φ' (Φ x) + latticePt m
    rw [Φ.apply_add_latticePt, Φ'.apply_add_latticePt]
  abs_det_fderiv x := by
    have h : fderiv ℝ (fun x => Φ' (Φ x)) x = (fderiv ℝ Φ' (Φ x)).comp (fderiv ℝ Φ x) :=
      fderiv_comp x (Φ'.differentiable (Φ x)) (Φ.differentiable x)
    rw [h, det_clm_comp, abs_mul, Φ'.abs_det_fderiv, Φ.abs_det_fderiv, one_mul]

/-- `Φ.trans Φ' x` equals `Φ' (Φ x)`. -/
@[simp] theorem trans_apply (Φ' : SDiff ι) (x : ι → ℝ) : Φ.trans Φ' x = Φ' (Φ x) := rfl

/-- The translation `x ↦ x + a`. -/
def translate (a : ι → ℝ) : SDiff ι where
  toFun x := x + a
  invFun y := y - a
  left_inv x := by simp
  right_inv y := by simp
  contDiff_toFun := contDiff_id.add contDiff_const
  contDiff_invFun := contDiff_id.sub contDiff_const
  toFun_add_latticePt x m := by abel
  abs_det_fderiv x := by
    rw [fderiv_add_const, fderiv_fun_id, det_clm_id, abs_one]

/-- `SDiff.translate a x` equals `x + a`. -/
@[simp] theorem translate_apply (a x : ι → ℝ) : SDiff.translate a x = x + a := rfl

/-! ### Measure preservation -/

/-- `Φ` as a homeomorphism of `ℝ^ι`. -/
def toHomeomorph : (ι → ℝ) ≃ₜ (ι → ℝ) where
  toFun := Φ
  invFun := Φ.invFun
  left_inv := Φ.left_inv
  right_inv := Φ.right_inv
  continuous_toFun := Φ.continuous
  continuous_invFun := Φ.continuous_invFun

/-- `Φ` as a measurable equivalence of `ℝ^ι`. -/
noncomputable def toMeasurableEquiv : (ι → ℝ) ≃ᵐ (ι → ℝ) := Φ.toHomeomorph.toMeasurableEquiv

/-- The underlying function of `Φ.toMeasurableEquiv` equals `Φ`. -/
@[simp] theorem coe_toMeasurableEquiv : ⇑Φ.toMeasurableEquiv = Φ := rfl

/-- `Φ` is measurable. -/
theorem measurable : Measurable Φ := Φ.continuous.measurable

/-- `Φ` is a measurable embedding. -/
theorem measurableEmbedding : MeasurableEmbedding Φ := Φ.toMeasurableEquiv.measurableEmbedding

/-- `|Φ(s)| = |s|` (change of variables with `|det DΦ| = 1`). -/
theorem volume_image {s : Set (ι → ℝ)} (hs : MeasurableSet s) : volume (Φ '' s) = volume s := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun x _ => (Φ.differentiable x).hasFDerivAt.hasFDerivWithinAt) Φ.injective.injOn
    (fun _ => (1 : ℝ≥0∞))
  simp only [Φ.abs_det_fderiv, ENNReal.ofReal_one, mul_one] at h
  rwa [setLIntegral_one, setLIntegral_one] at h

/-- The inverse `Ψ` preserves Lebesgue measure. -/
theorem measurePreserving_invFun : MeasurePreserving Φ.invFun volume volume := by
  refine ⟨Φ.continuous_invFun.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply Φ.continuous_invFun.measurable hs]
  have : Φ.invFun ⁻¹' s = Φ '' s := by
    ext x
    constructor
    · intro hx; exact ⟨Φ.invFun x, hx, Φ.right_inv x⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  rw [this, Φ.volume_image hs]

/-- **`Φ` preserves Lebesgue measure.** -/
theorem measurePreserving : MeasurePreserving Φ volume volume :=
  Φ.symm.measurePreserving_invFun

/-! ### The lattice action -/

/-- `Φ` commutes with the action of the lattice `ℤ^ι`. -/
theorem apply_vadd (z : lattice ι) (x : ι → ℝ) : Φ (z +ᵥ x) = z +ᵥ Φ x := by
  obtain ⟨m, hm⟩ := mem_lattice_iff.1 z.2
  rw [lattice_vadd_eq, lattice_vadd_eq, hm, add_comm, Φ.apply_add_latticePt, add_comm]

/-- The composition of a periodic function with `Φ` is periodic. -/
theorem isPeriodic_comp {α : Type*} {f : (ι → ℝ) → α} (hf : IsPeriodic f) :
    IsPeriodic fun x => f (Φ x) := fun m x => by
  simp only [Φ.apply_add_latticePt, hf m]

end SDiff

end Torus
