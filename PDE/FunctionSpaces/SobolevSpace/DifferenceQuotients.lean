import PDE.FunctionSpaces.SobolevSpace.HkSpaces

/-!
# Tangential Difference Quotients and Invariance of `W₀^{k,p}`

Ingredients of the boundary `H²`-regularity argument (Evans §6.3.2) in a flattened boundary
chart `U = {x_n > 0}`:

* `translate h k φ x = φ(x + h e_k)` and the difference quotient
  `diffQuot h k φ x = (φ(x + h e_k) − φ(x)) / h`;
* the **tangential** directions `k ≠ n` leave the half-space invariant, so `translate`, `diffQuot`
  and the operator `tangentialOp ζ h k φ = −D_k^{−h}(ζ² D_k^h φ)` map `C_c^∞(U)` into itself
  (`tangentialOp_mem_Cc_inftyU`);
* the **closure argument**: a map `T` on `W^{k,p}(U)` which is continuous on `W₀^{k,p}(U)` and
  sends the generating set (functions a.e. equal to a test function) into `W₀^{k,p}(U)` preserves
  `W₀^{k,p}(U) = closure C_c^∞(U)` (`WkpU0.mem_of_continuousOn`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

/-! ## Translations and difference quotients of functions on `ℝᵈ` -/

/-- Translation by `h e_k`: `translate h k φ x = φ (x + h e_k)`. -/
def translate (h : ℝ) (k : Fin d) (φ : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  fun x => φ (x + Pi.single k h)

/-- The difference quotient `D_k^h φ (x) = (φ(x + h e_k) − φ(x)) / h`. -/
noncomputable def diffQuot (h : ℝ) (k : Fin d) (φ : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  fun x => h⁻¹ * (φ (x + Pi.single k h) - φ x)

/-- The operator `φ ↦ −D_k^{−h}(ζ² D_k^h φ)` of the boundary regularity proof. -/
noncomputable def tangentialOp (ζ : (Fin d → ℝ) → ℝ) (h : ℝ) (k : Fin d) (φ : (Fin d → ℝ) → ℝ) :
    (Fin d → ℝ) → ℝ :=
  fun x => -(diffQuot (-h) k (fun y => ζ y ^ 2 * diffQuot h k φ y) x)

theorem translate_eq_comp (h : ℝ) (k : Fin d) (φ : (Fin d → ℝ) → ℝ) :
    translate h k φ = φ ∘ (Homeomorph.addRight (Pi.single k h : Fin d → ℝ)) := rfl

theorem diffQuot_eq (h : ℝ) (k : Fin d) (φ : (Fin d → ℝ) → ℝ) :
    diffQuot h k φ = (fun _ => h⁻¹) * (translate h k φ - φ) := rfl

theorem contDiff_translate {m : WithTop ℕ∞} {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ m φ)
    (h : ℝ) (k : Fin d) : ContDiff ℝ m (translate h k φ) :=
  hφ.comp (contDiff_id.add contDiff_const)

theorem contDiff_diffQuot {m : WithTop ℕ∞} {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ m φ)
    (h : ℝ) (k : Fin d) : ContDiff ℝ m (diffQuot h k φ) :=
  contDiff_const.mul ((contDiff_translate hφ h k).sub hφ)

theorem hasCompactSupport_translate {φ : (Fin d → ℝ) → ℝ} (hφ : HasCompactSupport φ)
    (h : ℝ) (k : Fin d) : HasCompactSupport (translate h k φ) := by
  rw [translate_eq_comp]
  exact hφ.comp_homeomorph _

theorem hasCompactSupport_diffQuot {φ : (Fin d → ℝ) → ℝ} (hφ : HasCompactSupport φ)
    (h : ℝ) (k : Fin d) : HasCompactSupport (diffQuot h k φ) := by
  rw [diffQuot_eq]
  exact ((hasCompactSupport_translate hφ h k).sub hφ).mul_left

theorem tsupport_translate_subset (h : ℝ) (k : Fin d) (φ : (Fin d → ℝ) → ℝ) :
    tsupport (translate h k φ) ⊆ (fun x => x + Pi.single k h) ⁻¹' tsupport φ := by
  refine closure_minimal ?_ ((isClosed_tsupport φ).preimage (continuous_id.add continuous_const))
  intro x hx
  exact subset_tsupport φ hx

theorem tsupport_sub_subset (f g : (Fin d → ℝ) → ℝ) :
    tsupport (f - g) ⊆ tsupport f ∪ tsupport g :=
  closure_minimal ((Function.support_sub f g).trans
    (union_subset_union (subset_tsupport f) (subset_tsupport g)))
    ((isClosed_tsupport f).union (isClosed_tsupport g))

theorem tsupport_diffQuot_subset (h : ℝ) (k : Fin d) (φ : (Fin d → ℝ) → ℝ) :
    tsupport (diffQuot h k φ) ⊆ (fun x => x + Pi.single k h) ⁻¹' tsupport φ ∪ tsupport φ := by
  rw [diffQuot_eq]
  exact (tsupport_mul_subset_right).trans
    ((tsupport_sub_subset _ _).trans (union_subset_union (tsupport_translate_subset h k φ) le_rfl))

/-! ## The flattened boundary chart `{x_n > 0}` and tangential directions -/

/-- The open half-space `{x : x_n > 0}` (flattened boundary chart). -/
def halfSpace (d : ℕ+) (n : Fin d) : Set (Fin d → ℝ) := {x | 0 < x n}

theorem isOpen_halfSpace (d : ℕ+) (n : Fin d) : IsOpen (halfSpace d n) :=
  isOpen_lt continuous_const (continuous_apply n)

/-- Translation in a tangential direction `k ≠ n` preserves the half-space. -/
theorem add_single_mem_halfSpace_iff {n k : Fin d} (hk : k ≠ n) (h : ℝ) (x : Fin d → ℝ) :
    x + Pi.single k h ∈ halfSpace d n ↔ x ∈ halfSpace d n := by
  simp only [halfSpace, mem_setOf_eq, Pi.add_apply, Pi.single_eq_of_ne hk.symm, add_zero]

theorem translate_mem_Cc_inftyU {n k : Fin d} (hk : k ≠ n) (h : ℝ) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d (halfSpace d n)) : translate h k φ ∈ Cc_inftyU d (halfSpace d n) := by
  obtain ⟨hc, hsub, hsm⟩ := hφ
  refine ⟨hasCompactSupport_translate hc h k, ?_, contDiff_translate hsm h k⟩
  intro x hx
  have := hsub (tsupport_translate_subset h k φ hx)
  exact (add_single_mem_halfSpace_iff hk h x).mp this

theorem diffQuot_mem_Cc_inftyU {n k : Fin d} (hk : k ≠ n) (h : ℝ) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d (halfSpace d n)) : diffQuot h k φ ∈ Cc_inftyU d (halfSpace d n) := by
  obtain ⟨hc, hsub, hsm⟩ := hφ
  refine ⟨hasCompactSupport_diffQuot hc h k, ?_, contDiff_diffQuot hsm h k⟩
  intro x hx
  rcases tsupport_diffQuot_subset h k φ hx with hx' | hx'
  · exact (add_single_mem_halfSpace_iff hk h x).mp (hsub hx')
  · exact hsub hx'

/-- Multiplication by a smooth function preserves `C_c^∞(U)`. -/
theorem smooth_mul_mem_Cc_inftyU' {U : Set (Fin d → ℝ)} {ζ : (Fin d → ℝ) → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    (fun x => ζ x * φ x) ∈ Cc_inftyU d U := by
  obtain ⟨hc, hsub, hsm⟩ := hφ
  exact ⟨hc.mul_left, tsupport_mul_subset_right.trans hsub, hζ.mul hsm⟩

/-- **Support bookkeeping of the boundary regularity proof**: for a tangential direction `k ≠ n`
and `ζ` smooth, `−D_k^{−h}(ζ² D_k^h φ) ∈ C_c^∞({x_n > 0})` whenever `φ ∈ C_c^∞({x_n > 0})`. -/
theorem tangentialOp_mem_Cc_inftyU {n k : Fin d} (hk : k ≠ n) {ζ : (Fin d → ℝ) → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (h : ℝ) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d (halfSpace d n)) :
    tangentialOp ζ h k φ ∈ Cc_inftyU d (halfSpace d n) := by
  have h1 := diffQuot_mem_Cc_inftyU hk h hφ
  have h2 := smooth_mul_mem_Cc_inftyU' (U := halfSpace d n) (hζ.pow 2) h1
  have h3 := diffQuot_mem_Cc_inftyU hk (-h) h2
  exact (Cc_inftyU d (halfSpace d n)).neg_mem h3

/-! ## Invariance of `W₀^{k,p}(U)` under maps continuous on it -/

/-- **Closure argument**: if `T : W^{k,p}(U) → W^{k,p}(U)` is continuous on `W₀^{k,p}(U)` and maps
every Sobolev function a.e. equal to a test function into `W₀^{k,p}(U)`, then `T` maps
`W₀^{k,p}(U) = closure C_c^∞(U)` into itself. -/
theorem WkpU0.mem_of_continuousOn {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (Fin d → ℝ)}
    {hU : IsOpen U} {T : WkpU d k p U hU → WkpU d k p U hU}
    (hT : ContinuousOn T (WkpU0 d k p U hU : Set (WkpU d k p U hU)))
    (hbase : ∀ f ∈ WkpU0.baseSet d k p U hU, T f ∈ WkpU0 d k p U hU)
    {u : WkpU d k p U hU} (hu : u ∈ WkpU0 d k p U hU) : T u ∈ WkpU0 d k p U hU := by
  have hcl : (WkpU0 d k p U hU : Set (WkpU d k p U hU)) = closure (WkpU0.baseSet d k p U hU) := rfl
  have h1 : T '' closure (WkpU0.baseSet d k p U hU) ⊆ closure (T '' WkpU0.baseSet d k p U hU) := by
    rw [hcl] at hT
    exact hT.image_closure
  have h2 : closure (T '' WkpU0.baseSet d k p U hU) ⊆ (WkpU0 d k p U hU : Set (WkpU d k p U hU)) := by
    refine closure_minimal ?_ (by rw [hcl]; exact isClosed_closure)
    rintro _ ⟨f, hf, rfl⟩
    exact hbase f hf
  exact h2 (h1 ⟨u, hu, rfl⟩)

end Sobolev
