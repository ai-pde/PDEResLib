import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Second derivatives along lines of a `C²` function

For `U : E → F` of class `C²` and a line `s ↦ p + s • v`:

* `DirectionalDerivative.hasDerivAt_comp_line` — `d/ds U(p + s v) = DU(p + s v) v`;
* `DirectionalDerivative.hasDerivAt_fderiv_comp_line_apply` —
  `d/ds [DU(p + s v) v] = D²U(p + s v) v v`;
* `DirectionalDerivative.deriv_deriv_comp_line` — hence
  `(d/ds)² U(p + s v) = D²U(p + s v) v v`, where `D²U = fderiv ℝ (fderiv ℝ U)`;
* `DirectionalDerivative.continuous_fderiv_fderiv_apply` — `p ↦ D²U(p) v w` is continuous.

Specialised to `U : ℝ × ℝ × ℝ → F` and the coordinate directions
(`deriv_deriv_slice_fst`, `deriv_deriv_slice_snd`, `deriv_deriv_slice_trd`): the iterated partial
derivatives `∂ₓ²U`, `∂ᵧ²U`, `∂ₜ²U` computed slice-wise (`deriv (deriv (fun ξ => U (ξ, y, t))) x`,
…) are the second Fréchet derivative applied to the coordinate vectors, hence **jointly
continuous** in `(x, y, t)`. This is the bridge between the slice-derivative formalism of the
`PDE.Basics` modules and joint `C²` regularity, used e.g. for compatibility conditions at
`∂Ω × {t = 0}`.
-/

open Filter Topology

namespace DirectionalDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasDerivAt_line (p v : E) (s : ℝ) : HasDerivAt (fun s : ℝ => p + s • v) v s :=
  (((hasDerivAt_id s).smul_const v).const_add p).congr_deriv (one_smul ℝ v)

theorem hasDerivAt_comp_line {U : E → F} (hU : Differentiable ℝ U) (p v : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ => U (p + s • v)) (fderiv ℝ U (p + s • v) v) s :=
  (hU _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line p v s)

theorem deriv_comp_line {U : E → F} (hU : Differentiable ℝ U) (p v : E) :
    deriv (fun s : ℝ => U (p + s • v)) = fun s => fderiv ℝ U (p + s • v) v :=
  funext fun s => (hasDerivAt_comp_line hU p v s).deriv

theorem contDiff_one_fderiv {U : E → F} (hU : ContDiff ℝ 2 U) : ContDiff ℝ 1 (fderiv ℝ U) :=
  ((contDiff_succ_iff_fderiv (n := 1)).mp hU).2.2

theorem hasDerivAt_fderiv_comp_line_apply {U : E → F} (hU : ContDiff ℝ 2 U) (p v : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ U (p + s • v) v)
      (fderiv ℝ (fderiv ℝ U) (p + s • v) v v) s := by
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ U (p + s • v))
      (fderiv ℝ (fderiv ℝ U) (p + s • v) v) s :=
    hasDerivAt_comp_line ((contDiff_one_fderiv hU).differentiable one_ne_zero) p v s
  have := h2.clm_apply (hasDerivAt_const s v)
  rw [map_zero, add_zero] at this
  exact this

/-- `(d/ds)² U(p + s v) = D²U(p + s v) v v` for `U ∈ C²`. -/
theorem deriv_deriv_comp_line {U : E → F} (hU : ContDiff ℝ 2 U) (p v : E) (s : ℝ) :
    deriv (deriv (fun s : ℝ => U (p + s • v))) s = fderiv ℝ (fderiv ℝ U) (p + s • v) v v := by
  rw [deriv_comp_line (hU.differentiable (by norm_num)) p v]
  exact (hasDerivAt_fderiv_comp_line_apply hU p v s).deriv

/-- `p ↦ D²U(p) v w` is continuous for `U ∈ C²`. -/
theorem continuous_fderiv_fderiv_apply {U : E → F} (hU : ContDiff ℝ 2 U) (v w : E) :
    Continuous fun p => fderiv ℝ (fderiv ℝ U) p v w :=
  (((contDiff_one_fderiv hU).continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply
    continuous_const

/-! ### Coordinate slices of a function of three real variables -/

section Slices

variable {U : ℝ × ℝ × ℝ → F}

theorem deriv_deriv_slice_fst (hU : ContDiff ℝ 2 U) (x y t : ℝ) :
    deriv (deriv (fun ξ => U (ξ, y, t))) x
      = fderiv ℝ (fderiv ℝ U) (x, y, t) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  have e : (fun ξ : ℝ => U (ξ, y, t))
      = fun ξ => U (((0 : ℝ), y, t) + ξ • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) := by
    funext ξ; congr 1; ext <;> simp
  have e2 : ((0 : ℝ), y, t) + x • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (x, y, t) := by ext <;> simp
  rw [e, deriv_deriv_comp_line hU, e2]

theorem deriv_deriv_slice_snd (hU : ContDiff ℝ 2 U) (x y t : ℝ) :
    deriv (deriv (fun η => U (x, η, t))) y
      = fderiv ℝ (fderiv ℝ U) (x, y, t) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
  have e : (fun η : ℝ => U (x, η, t))
      = fun η => U ((x, (0 : ℝ), t) + η • ((0 : ℝ), (1 : ℝ), (0 : ℝ))) := by
    funext η; congr 1; ext <;> simp
  have e2 : (x, (0 : ℝ), t) + y • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = (x, y, t) := by ext <;> simp
  rw [e, deriv_deriv_comp_line hU, e2]

theorem deriv_deriv_slice_trd (hU : ContDiff ℝ 2 U) (x y t : ℝ) :
    deriv (deriv (fun τ => U (x, y, τ))) t
      = fderiv ℝ (fderiv ℝ U) (x, y, t) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
  have e : (fun τ : ℝ => U (x, y, τ))
      = fun τ => U ((x, y, (0 : ℝ)) + τ • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) := by
    funext τ; congr 1; ext <;> simp
  have e2 : (x, y, (0 : ℝ)) + t • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = (x, y, t) := by ext <;> simp
  rw [e, deriv_deriv_comp_line hU, e2]

end Slices

end DirectionalDerivative
