import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.GaussianSpace
import PDEResearchLib.KineticTheory.Foundations.Hydrodynamics

/-!
# The null space of `L(µ)` and its orthogonal projection in the Gaussian space

In the conjugated variable the null space of `L(µ)` is `span{µ^{1/2}, v µ^{1/2}, |v|² µ^{1/2}}`
(AMSY §4.1). The library's orthonormal basis `macroBasis 0 1 i` (`Φᵢ = pᵢ µ^{1/2}` with
`pᵢ = 1, vⱼ, (|v|² - d)/√(2d)`) spans it. This file transfers the basis and the macroscopic
projection `macroProj 0 1` to the complex space `L²(ℝᵈ; ℂ)`.

AMSY writes the projection as `π h = Σ_{ϕ ∈ Ker L(µ)} (∫ h ϕ) ϕ`; this is the formula below once
the sum runs over an orthonormal basis of the null space.

## Main definitions

* `macroBasisL2 i`: `Φᵢ` as an element of `L²(ℝᵈ; ℂ)`;
* `macroSubspace d`: the null space `span_ℂ {Φᵢ}`;
* `macroProjL2`: `Π g = Σᵢ ⟪Φᵢ, g⟫ Φᵢ`.

## Main results

* `macroProjL2_eq_starProjection`: `Π` is the orthogonal projection onto `macroSubspace d`;
* `coeFn_macroProjL2`: `Π g` is `macroProj 0 1` applied to the real and imaginary parts of `g`.
-/

open MeasureTheory PDEResLib Complex
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : ℕ}

/-- The macroscopic basis function `Φᵢ = pᵢ µ^{1/2}` as an element of `L²(ℝᵈ; ℂ)`. -/
def macroBasisL2 (i : HydroIdx d) : GaussianVelocitySpace d :=
  ((memLp_macroBasis (u := (0 : Vel d)) one_pos i).ofReal (K := ℂ)).toLp _

/-- The underlying function of `macroBasisL2 i` agrees with the map `fun v => (macroBasis 0 1 i v
: ℂ)` almost everywhere with respect to `volume`. -/
theorem coeFn_macroBasisL2 (i : HydroIdx d) :
    ⇑(macroBasisL2 i) =ᵐ[volume] fun v => (macroBasis 0 1 i v : ℂ) :=
  MemLp.coeFn_toLp _

/-- `⟪macroBasisL2 i, g⟫_ℂ` is the integral `∫ v, (macroBasis 0 1 i v : ℂ) * g v`. -/
theorem inner_macroBasisL2_left (i : HydroIdx d) (g : GaussianVelocitySpace d) :
    ⟪macroBasisL2 i, g⟫_ℂ = ∫ v, (macroBasis 0 1 i v : ℂ) * g v := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_macroBasisL2 i] with v hv
  rw [hv, RCLike.inner_apply, conj_ofReal, mul_comm]

/-- Orthonormality of the `Φᵢ` in `L²(ℝᵈ; ℂ)`. -/
theorem inner_macroBasisL2 (hd : 0 < d) (i j : HydroIdx d) :
    ⟪macroBasisL2 i, macroBasisL2 j⟫_ℂ = if i = j then 1 else 0 := by
  rw [inner_macroBasisL2_left]
  have he : (fun v => (macroBasis 0 1 i v : ℂ) * macroBasisL2 j v) =ᵐ[volume]
      fun v => ((macroBasis 0 1 i v * macroBasis 0 1 j v : ℝ) : ℂ) := by
    filter_upwards [coeFn_macroBasisL2 j] with v hv
    rw [hv, ofReal_mul]
  rw [integral_congr_ae he, integral_complex_ofReal, integral_macroBasis_mul_macroBasis one_pos hd]
  split_ifs <;> simp

/-- The null space `span_ℂ {Φᵢ}` of `L(µ)` in the conjugated variable. -/
def macroSubspace (d : ℕ) : Submodule ℂ (GaussianVelocitySpace d) :=
  Submodule.span ℂ (Set.range (macroBasisL2 (d := d)))

/-- `macroSubspace d` is finite dimensional over `ℂ`. -/
instance : FiniteDimensional ℂ (macroSubspace d) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- The macroscopic projection `Π g = Σᵢ ⟪Φᵢ, g⟫ Φᵢ` on `L²(ℝᵈ; ℂ)`. -/
def macroProjL2 : GaussianVelocitySpace d →L[ℂ] GaussianVelocitySpace d :=
  ∑ i, (innerSL ℂ (macroBasisL2 i)).smulRight (macroBasisL2 i)

/-- The macroscopic projection of `g` expands as the sum `∑ i, ⟪macroBasisL2 i, g⟫_ℂ •
macroBasisL2 i`. -/
theorem macroProjL2_apply (g : GaussianVelocitySpace d) :
    macroProjL2 g = ∑ i, ⟪macroBasisL2 i, g⟫_ℂ • macroBasisL2 i := by
  simp [macroProjL2]

/-- The macroscopic projection of `g` belongs to `macroSubspace d`. -/
theorem macroProjL2_mem (g : GaussianVelocitySpace d) : macroProjL2 g ∈ macroSubspace d := by
  rw [macroProjL2_apply]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- If `0 < d`, then `⟪macroBasisL2 j, macroProjL2 g⟫_ℂ` equals `⟪macroBasisL2 j, g⟫_ℂ`. -/
theorem inner_macroBasisL2_macroProjL2 (hd : 0 < d) (j : HydroIdx d)
    (g : GaussianVelocitySpace d) :
    ⟪macroBasisL2 j, macroProjL2 g⟫_ℂ = ⟪macroBasisL2 j, g⟫_ℂ := by
  rw [macroProjL2_apply, inner_sum]
  simp_rw [inner_smul_right, inner_macroBasisL2 hd, mul_ite, mul_one, mul_zero]
  simp

/-- `g - Π g` is orthogonal to the null space. -/
theorem inner_sub_macroProjL2_eq_zero (hd : 0 < d) (g : GaussianVelocitySpace d)
    {w : GaussianVelocitySpace d} (hw : w ∈ macroSubspace d) :
    ⟪g - macroProjL2 g, w⟫_ℂ = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j, rfl⟩ := hw
    rw [← inner_conj_symm, inner_sub_right, inner_macroBasisL2_macroProjL2 hd, sub_self,
      map_zero]
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- `Π` is the orthogonal projection onto the null space. -/
theorem macroProjL2_eq_starProjection (hd : 0 < d) (g : GaussianVelocitySpace d) :
    macroProjL2 g = (macroSubspace d).starProjection g :=
  (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (macroProjL2_mem g)
    fun _ hw => inner_sub_macroProjL2_eq_zero hd g hw).symm

/-- If `0 < d`, then the macroscopic projection of `g` equals `g` if and only if `g` belongs to
`macroSubspace d`. -/
theorem macroProjL2_eq_self_iff (hd : 0 < d) {g : GaussianVelocitySpace d} :
    macroProjL2 g = g ↔ g ∈ macroSubspace d := by
  rw [macroProjL2_eq_starProjection hd, Submodule.starProjection_eq_self_iff]

/-- The coefficients of `Π g` are those of `macroProj` on the real and imaginary parts. -/
theorem inner_macroBasisL2_eq (i : HydroIdx d) (g : GaussianVelocitySpace d) :
    ⟪macroBasisL2 i, g⟫_ℂ = ((∫ v, (g v).re * macroBasis 0 1 i v : ℝ) : ℂ) +
      ((∫ v, (g v).im * macroBasis 0 1 i v : ℝ) : ℂ) * I := by
  rw [inner_macroBasisL2_left]
  have hi : Integrable fun v => (macroBasis 0 1 i v : ℂ) * g v :=
    ((memLp_macroBasis (u := (0 : Vel d)) one_pos i).ofReal (K := ℂ)).integrable_mul
      (Lp.memLp g)
  have hre := integral_re hi
  have him := integral_im hi
  simp only [RCLike.re_to_complex, RCLike.im_to_complex] at hre him
  apply Complex.ext
  · rw [← hre]
    simp [mul_comm]
  · rw [← him]
    simp [mul_comm]

/-- `Π g = macroProj (re g) + i macroProj (im g)` almost everywhere. -/
theorem coeFn_macroProjL2 (g : GaussianVelocitySpace d) :
    ⇑(macroProjL2 g) =ᵐ[volume] fun v => (macroProj 0 1 (fun w => (g w).re) v : ℂ) +
      (macroProj 0 1 (fun w => (g w).im) v : ℂ) * I := by
  rw [macroProjL2_apply]
  have hsum := Lp.coeFn_finsetSum Finset.univ
    (fun i : HydroIdx d => ⟪macroBasisL2 i, g⟫_ℂ • macroBasisL2 i)
  have hsm : ∀ᵐ v ∂volume, ∀ i : HydroIdx d,
      (⟪macroBasisL2 i, g⟫_ℂ • macroBasisL2 i : GaussianVelocitySpace d) v =
        ⟪macroBasisL2 i, g⟫_ℂ * (macroBasis 0 1 i v : ℂ) := by
    rw [ae_all_iff]
    intro i
    filter_upwards [Lp.coeFn_smul ⟪macroBasisL2 i, g⟫_ℂ (macroBasisL2 i),
      coeFn_macroBasisL2 i] with v h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [hsum, hsm] with v h1 h2
  rw [h1, Finset.sum_apply]
  simp_rw [h2, inner_macroBasisL2_eq]
  simp only [macroProj]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end KineticTheory.Boltzmann.AMSY
