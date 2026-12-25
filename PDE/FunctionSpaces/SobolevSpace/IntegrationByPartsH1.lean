import PDE.FunctionSpaces.SobolevSpace.SobolevSpaces
import PDE.Background.FunctionalAnalysis.TestFunctionPairingND
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Integration by Parts in `H¹(ℝᵈ)`

For `u, v ∈ H¹(ℝᵈ) = W^{1,2}(ℝᵈ)` (library type `Wkp d 1 2`),

`∫ u ∂ᵢv = − ∫ (∂ᵢu) v`,

where `∂ᵢ` denotes the weak derivative. The proof follows the standard density argument: for
smooth compactly supported functions the identity is classical integration by parts
(`integral_mul_dirDeriv_eq_neg`), and both sides are continuous in the `H¹` topology (they are
`L²` inner products), so the identity passes to the closure.

Density of `C_c^∞(ℝᵈ)` in `H¹(ℝᵈ)` (Evans §5.3, global approximation) is not yet available in the
library and is taken as the explicit hypothesis `H1CcDense d`.

## Main declarations

* `partialDeriv i φ x = ∂ᵢφ(x)` for smooth `φ`.
* `H1CcDense d` — density of `C_c^∞` in `H¹(ℝᵈ)` in the `L²`-norm form used here.
* `inner_toLp_partialDeriv_eq_neg` — classical integration by parts as an `L²` inner product
  identity for test functions.
* `inner_derivtoLp_eq_neg`, `integral_mul_weakDeriv_eq_neg` — **integration by parts in `H¹`**.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
open PDE.Background.FunctionalAnalysis.TestFunctionPairingND

namespace Sobolev

variable {d : ℕ+}

/-- On the whole space the restricted measure `μU d univ` is Lebesgue measure. -/
theorem μU_univ (d : ℕ+) : μU d univ = volume := Measure.restrict_univ

instance : IsFiniteMeasureOnCompacts (μU d univ) := by
  rw [μU_univ]; infer_instance

instance : (μU d univ).IsAddHaarMeasure := by
  rw [μU_univ]; infer_instance

/-- The `i`-th partial derivative of a (differentiable) function on `ℝᵈ`. -/
noncomputable def partialDeriv (i : Fin d) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ φ x (Pi.single i 1)

theorem Cc_inftyU_univ_iff (φ : (Fin d → ℝ) → ℝ) :
    φ ∈ Cc_inftyU d univ ↔ HasCompactSupport φ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := by
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, subset_univ _, h3⟩

theorem contDiff_partialDeriv {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d univ) (i : Fin d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialDeriv i φ) :=
  contDiff_dirDeriv_infty hφ.2.2 _

theorem hasCompactSupport_partialDeriv {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d univ)
    (i : Fin d) : HasCompactSupport (partialDeriv i φ) :=
  hasCompactSupport_dirDeriv hφ.1 _

theorem partialDeriv_mem_Cc_inftyU {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d univ) (i : Fin d) :
    partialDeriv i φ ∈ Cc_inftyU d univ :=
  ⟨hasCompactSupport_partialDeriv hφ i, subset_univ _, contDiff_partialDeriv hφ i⟩

theorem memLp_of_mem_Cc_inftyU {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d univ) (p : ℝ≥0∞) :
    MemLp φ p (μU d univ) :=
  hφ.2.2.continuous.memLp_of_hasCompactSupport (μ := μU d univ) hφ.1

theorem memLp_partialDeriv {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d univ) (i : Fin d)
    (p : ℝ≥0∞) : MemLp (partialDeriv i φ) p (μU d univ) :=
  memLp_of_mem_Cc_inftyU (partialDeriv_mem_Cc_inftyU hφ i) p

/-- **Density of `C_c^∞(ℝᵈ)` in `H¹(ℝᵈ)`** (Evans §5.3.2, given material): every `u ∈ H¹(ℝᵈ)` is
approximated arbitrarily well, in `L²` together with all first weak derivatives, by smooth
compactly supported functions. -/
def H1CcDense (d : ℕ+) : Prop :=
  ∀ (u : Wkp d 1 2) (ε : ℝ), 0 < ε → ∃ (φ : (Fin d → ℝ) → ℝ) (hφ : φ ∈ Cc_inftyU d univ),
    ‖WkpU.toLp u - (memLp_of_mem_Cc_inftyU hφ 2).toLp φ‖ < ε ∧
    ∀ i : Fin d, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i) -
      (memLp_partialDeriv hφ i 2).toLp (partialDeriv i φ)‖ < ε

/-- Classical integration by parts for test functions, as an `L²` inner-product identity:
`⟪φ, ∂ᵢψ⟫ = −⟪∂ᵢφ, ψ⟫`. -/
theorem inner_toLp_partialDeriv_eq_neg {φ ψ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d univ)
    (hψ : ψ ∈ Cc_inftyU d univ) (i : Fin d) :
    ⟪(memLp_of_mem_Cc_inftyU hφ 2).toLp φ, (memLp_partialDeriv hψ i 2).toLp (partialDeriv i ψ)⟫_ℝ
      = - ⟪(memLp_partialDeriv hφ i 2).toLp (partialDeriv i φ),
          (memLp_of_mem_Cc_inftyU hψ 2).toLp ψ⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  rw [integral_congr_ae (show (fun a => ⟪((memLp_of_mem_Cc_inftyU hφ 2).toLp φ : (Fin d → ℝ) → ℝ) a,
      ((memLp_partialDeriv hψ i 2).toLp (partialDeriv i ψ) : (Fin d → ℝ) → ℝ) a⟫_ℝ) =ᵐ[μU d univ]
      (fun a => ⟪φ a, partialDeriv i ψ a⟫_ℝ) from by
        filter_upwards [(memLp_of_mem_Cc_inftyU hφ 2).coeFn_toLp,
          (memLp_partialDeriv hψ i 2).coeFn_toLp] with x h1 h2; rw [h1, h2])]
  rw [integral_congr_ae (show (fun a => ⟪((memLp_partialDeriv hφ i 2).toLp (partialDeriv i φ) : (Fin d → ℝ) → ℝ) a,
      ((memLp_of_mem_Cc_inftyU hψ 2).toLp ψ : (Fin d → ℝ) → ℝ) a⟫_ℝ) =ᵐ[μU d univ]
      (fun a => ⟪partialDeriv i φ a, ψ a⟫_ℝ) from by
        filter_upwards [(memLp_partialDeriv hφ i 2).coeFn_toLp,
          (memLp_of_mem_Cc_inftyU hψ 2).coeFn_toLp] with x h1 h2; rw [h1, h2])]
  simp only [Real.inner_apply, partialDeriv]
  exact integral_mul_dirDeriv_eq_neg isOpen_univ
    (hφ.2.2.of_le (by exact_mod_cast le_top)).contDiffOn
    (hψ.2.2.of_le (by exact_mod_cast le_top))
    hψ.1 (subset_univ _) _

/-- **Integration by parts in `H¹(ℝᵈ)`** (inner-product form): for `u, v ∈ H¹(ℝᵈ)`,
`⟪u, ∂ᵢv⟫_{L²} = −⟪∂ᵢu, v⟫_{L²}`. -/
theorem inner_derivtoLp_eq_neg (hdens : H1CcDense d) (u v : Wkp d 1 2) (i : Fin d) :
    ⟪WkpU.toLp u, WkpU.derivtoLp v 1 le_rfl (fun _ => i)⟫_ℝ =
      - ⟪WkpU.derivtoLp u 1 le_rfl (fun _ => i), WkpU.toLp v⟫_ℝ := by
  set U := WkpU.toLp u
  set DU := WkpU.derivtoLp u 1 le_rfl (fun _ => i)
  set V := WkpU.toLp v
  set DV := WkpU.derivtoLp v 1 le_rfl (fun _ => i)
  set S := ⟪U, DV⟫_ℝ + ⟪DU, V⟫_ℝ
  suffices hS : S = 0 by linarith
  by_contra hne
  have hSpos : (0 : ℝ) < |S| := abs_pos.mpr hne
  set C := ‖U‖ + ‖DU‖ + ‖V‖ + ‖DV‖ + 2
  have hC_pos : (0 : ℝ) < C := by positivity
  set ε₀ := min (|S| / (2 * C)) 1
  have hε₀_pos : 0 < ε₀ := lt_min (div_pos hSpos (by positivity)) one_pos
  have hε₀_le1 : ε₀ ≤ 1 := min_le_right _ _
  have hε₀_le : ε₀ ≤ |S| / (2 * C) := min_le_left _ _
  obtain ⟨φ, hφ, hφu, hφdu⟩ := hdens u ε₀ hε₀_pos
  obtain ⟨ψ, hψ, hψv, hψdv⟩ := hdens v ε₀ hε₀_pos
  set Φ := (memLp_of_mem_Cc_inftyU hφ 2).toLp φ
  set DΦ := (memLp_partialDeriv hφ i 2).toLp (partialDeriv i φ)
  set Ψ := (memLp_of_mem_Cc_inftyU hψ 2).toLp ψ
  set DΨ := (memLp_partialDeriv hψ i 2).toLp (partialDeriv i ψ)
  have hclassical : ⟪Φ, DΨ⟫_ℝ + ⟪DΦ, Ψ⟫_ℝ = 0 := by
    linarith [inner_toLp_partialDeriv_eq_neg hφ hψ i]
  have hS_eq : S = (⟪U - Φ, DV⟫_ℝ + ⟪Φ, DV - DΨ⟫_ℝ) +
      (⟪DU - DΦ, V⟫_ℝ + ⟪DΦ, V - Ψ⟫_ℝ) := by
    simp only [inner_sub_left, inner_sub_right]; linarith
  have hΦ_norm : ‖Φ‖ ≤ ‖U‖ + ε₀ := by linarith [norm_le_insert' Φ U, norm_sub_rev Φ U]
  have hDΦ_norm : ‖DΦ‖ ≤ ‖DU‖ + ε₀ := by
    linarith [norm_le_insert' DΦ DU, norm_sub_rev DΦ DU, hφdu i]
  have b1 : |⟪U - Φ, DV⟫_ℝ| ≤ ε₀ * ‖DV‖ :=
    le_trans (abs_real_inner_le_norm _ _)
      (mul_le_mul_of_nonneg_right hφu.le (norm_nonneg _))
  have b2 : |⟪Φ, DV - DΨ⟫_ℝ| ≤ (‖U‖ + ε₀) * ε₀ :=
    le_trans (abs_real_inner_le_norm _ _)
      (mul_le_mul hΦ_norm (hψdv i).le (norm_nonneg _) (by positivity))
  have b3 : |⟪DU - DΦ, V⟫_ℝ| ≤ ε₀ * ‖V‖ :=
    le_trans (abs_real_inner_le_norm _ _)
      (mul_le_mul_of_nonneg_right (hφdu i).le (norm_nonneg _))
  have b4 : |⟪DΦ, V - Ψ⟫_ℝ| ≤ (‖DU‖ + ε₀) * ε₀ :=
    le_trans (abs_real_inner_le_norm _ _)
      (mul_le_mul hDΦ_norm hψv.le (norm_nonneg _) (by positivity))
  have hS_le : |S| ≤ ε₀ * C := by
    rw [hS_eq]
    have t1 := abs_add_le (⟪U - Φ, DV⟫_ℝ + ⟪Φ, DV - DΨ⟫_ℝ)
      (⟪DU - DΦ, V⟫_ℝ + ⟪DΦ, V - Ψ⟫_ℝ)
    have t2 := abs_add_le (⟪U - Φ, DV⟫_ℝ) (⟪Φ, DV - DΨ⟫_ℝ)
    have t3 := abs_add_le (⟪DU - DΦ, V⟫_ℝ) (⟪DΦ, V - Ψ⟫_ℝ)
    nlinarith
  have hε₀C_le : ε₀ * (2 * C) ≤ |S| := by
    rwa [le_div_iff₀ (by positivity : (0:ℝ) < 2 * C)] at hε₀_le
  linarith

/-- **Integration by parts in `H¹(ℝᵈ)`** (integral form): for `u, v ∈ H¹(ℝᵈ)`,
`∫ u ∂ᵢv dx = − ∫ (∂ᵢu) v dx`. -/
theorem integral_mul_weakDeriv_eq_neg (hdens : H1CcDense d) (u v : Wkp d 1 2) (i : Fin d) :
    ∫ x, (u.val.val : (Fin d → ℝ) → ℝ) x *
        (WkpU.weakDeriv v 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x ∂(μU d univ) =
      - ∫ x, (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x *
        (v.val.val : (Fin d → ℝ) → ℝ) x ∂(μU d univ) := by
  have step2 := inner_derivtoLp_eq_neg hdens u v i
  rw [L2.inner_def, L2.inner_def] at step2
  rw [integral_congr_ae (show (fun x => ⟪(WkpU.toLp u : (Fin d → ℝ) → ℝ) x,
      (WkpU.derivtoLp v 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x⟫_ℝ) =ᵐ[μU d univ]
      (fun x => (u.val.val : (Fin d → ℝ) → ℝ) x *
        (WkpU.weakDeriv v 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x) from by
    filter_upwards [(WkpU.memLp u).coeFn_toLp,
      (WkpU.weakDeriv_memLp v 1 le_rfl (fun _ => i)).coeFn_toLp] with x h1 h2
    rw [show (WkpU.toLp u : (Fin d → ℝ) → ℝ) x =
          ((WkpU.memLp u).toLp u.val.val : (Fin d → ℝ) → ℝ) x from rfl,
        show (WkpU.derivtoLp v 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x =
          ((WkpU.weakDeriv_memLp v 1 le_rfl (fun _ => i)).toLp
            (WkpU.weakDeriv v 1 le_rfl (fun _ => i)) : (Fin d → ℝ) → ℝ) x from rfl]
    rw [h1, h2, Real.inner_apply])] at step2
  rw [integral_congr_ae (show (fun x => ⟪(WkpU.derivtoLp u 1 le_rfl (fun _ => i) :
      (Fin d → ℝ) → ℝ) x, (WkpU.toLp v : (Fin d → ℝ) → ℝ) x⟫_ℝ) =ᵐ[μU d univ]
      (fun x => (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x *
        (v.val.val : (Fin d → ℝ) → ℝ) x) from by
    filter_upwards [(WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).coeFn_toLp,
      (WkpU.memLp v).coeFn_toLp] with x h1 h2
    rw [show (WkpU.derivtoLp u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x =
          ((WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).toLp
            (WkpU.weakDeriv u 1 le_rfl (fun _ => i)) : (Fin d → ℝ) → ℝ) x from rfl,
        show (WkpU.toLp v : (Fin d → ℝ) → ℝ) x =
          ((WkpU.memLp v).toLp v.val.val : (Fin d → ℝ) → ℝ) x from rfl]
    rw [h1, h2, Real.inner_apply])] at step2
  exact step2

end Sobolev
