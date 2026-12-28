import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.PartialDeriv
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Measure.ScaleInvariant

/-!
# Dirichlet eigenvalues of the `p`-Laplacian: the lower bound `λ ≥ C_{p,d} |Ω|^{-p/d}`

Weak formulation of the Dirichlet eigenvalue problem for the `p`-Laplacian on an open set
`Ω ⊂ ℝᵈ = EuclideanSpace ℝ (Fin d)` (`1 < p < ∞`),

  `−div(|∇u|^{p−2} ∇u) = λ |u|^{p−2} u` in `Ω`, `u = 0` on `∂Ω`,

and the scale-invariant lower bound for its eigenvalues (lecture-note Problem 1.4.3 of
`USTC_PDE2_Spring2026_CN`, `pde_latex/problems/graduate_train/problem_1357.tex`).

* `∂ᵢu = weakPartialDerivSingle volume Ω i u` is the weak partial derivative of
  `u ∈ W^{1,p}(Ω)` (`WkpSpace volume Ω p 1 ℝ`), `gradSq u = ∑ᵢ (∂ᵢu)² = |∇u|²`,
  `gradNorm u = |∇u|`;
* `Elliptic.PLaplace.pFlux u φ = |∇u|^{p−2} ∇u · ∇φ` (as `(|∇u|²)^{(p−2)/2} ∑ᵢ ∂ᵢu ∂ᵢφ`; since
  `0 ^ y = 0` for `y ≠ 0` in `Real.rpow`, this is `0` where `∇u = 0`, which is the usual
  convention for `p < 2`), `pSource u φ = |u|^{p−2} u φ`;
* `Elliptic.PLaplace.IsWeakEigenpair λ u`: `u ∈ W₀^{1,p}(Ω)` and
  `∫_Ω |∇u|^{p−2} ∇u · ∇φ = λ ∫_Ω |u|^{p−2} u φ` for every `φ ∈ W₀^{1,p}(Ω)`;
* `Elliptic.PLaplace.energy_identity`: testing with `φ = u` gives `∫_Ω |∇u|^p = λ ∫_Ω |u|^p`;
* `Elliptic.PLaplace.exists_eigenvalue_lower_bound`: for `1 < p < ∞` (any `d ≥ 1`) there is
  `C = C_{p,d} > 0` such that every bounded open `Ω` and every eigenpair `(λ, u)` with `u ≠ 0`
  satisfy `C |Ω|^{-p/d} ≤ λ`. The proof combines the energy identity (Rayleigh quotient
  `λ = ‖∇u‖_p^p / ‖u‖_p^p`) with the scale-invariant Poincaré–Sobolev inequality
  `exists_eLpNorm_le_measure_rpow_mul_of_memWkpZero`.
-/

open MeasureTheory Set TopologicalSpace PDEResLib
open scoped ENNReal

namespace Elliptic.PLaplace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞}

/-! ## The weak formulation -/

/-- `|∇u|² = ∑ᵢ (∂ᵢu)²`. -/
noncomputable def gradSq (u : WkpSpace volume Ω p 1 ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, weakPartialDerivSingle volume Ω i u x ^ 2

/-- `|∇u| = (∑ᵢ (∂ᵢu)²)^{1/2}`. -/
noncomputable def gradNorm (u : WkpSpace volume Ω p 1 ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (gradSq u x)

/-- `|∇u|^{p−2} ∇u · ∇φ = (|∇u|²)^{(p−2)/2} ∑ᵢ ∂ᵢu ∂ᵢφ` (equal to `0` where `∇u = 0`). -/
noncomputable def pFlux (u φ : WkpSpace volume Ω p 1 ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gradSq u x ^ ((p.toReal - 2) / 2) *
    ∑ i, weakPartialDerivSingle volume Ω i u x * weakPartialDerivSingle volume Ω i φ x

/-- `|u|^{p−2} u φ`. -/
noncomputable def pSource (u φ : WkpSpace volume Ω p 1 ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |u x| ^ (p.toReal - 2) * u x * φ x

/-- **Weak Dirichlet eigenpair of the `p`-Laplacian**: `u ∈ W₀^{1,p}(Ω)` and
`∫_Ω |∇u|^{p−2} ∇u · ∇φ = λ ∫_Ω |u|^{p−2} u φ` for every `φ ∈ W₀^{1,p}(Ω)`. -/
def IsWeakEigenpair [Fact (1 ≤ p)] (lam : ℝ) (u : WkpZero volume Ω p 1 ℝ) : Prop :=
  ∀ φ : WkpZero volume Ω p 1 ℝ,
    ∫ x in Ω, pFlux u.val φ.val x = lam * ∫ x in Ω, pSource u.val φ.val x

/-- `gradSq u x` is nonnegative. -/
theorem gradSq_nonneg (u : WkpSpace volume Ω p 1 ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gradSq u x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `gradNorm u x` is nonnegative. -/
theorem gradNorm_nonneg (u : WkpSpace volume Ω p 1 ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gradNorm u x :=
  Real.sqrt_nonneg _

/-- `|∇u|² = |∇u| ^ 2`. -/
theorem gradNorm_sq (u : WkpSpace volume Ω p 1 ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradNorm u x ^ 2 = gradSq u x :=
  Real.sq_sqrt (gradSq_nonneg u x)

/-- The flux written with the Euclidean gradient norm:
`|∇u|^{p−2} ∇u · ∇φ = |∇u| ^ (p − 2) * ∑ᵢ ∂ᵢu ∂ᵢφ` where `|∇u| = √(∑ᵢ (∂ᵢu)²)`
(bridge between the `(|∇u|²)^{(p−2)/2}` form of `pFlux` and the textbook expression). -/
theorem pFlux_eq_gradNorm_rpow (u φ : WkpSpace volume Ω p 1 ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pFlux u φ x = gradNorm u x ^ (p.toReal - 2) *
      ∑ i, weakPartialDerivSingle volume Ω i u x * weakPartialDerivSingle volume Ω i φ x := by
  unfold pFlux gradNorm
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (gradSq_nonneg u x)]
  congr 2; ring

/-- The weak eigenpair condition spelled out with the Euclidean gradient norm
`|∇u| = √(∑ᵢ (∂ᵢu)²)`: `∫_Ω |∇u|^{p−2} ∑ᵢ ∂ᵢu ∂ᵢφ = λ ∫_Ω |u|^{p−2} u φ` for all
`φ ∈ W₀^{1,p}(Ω)`. -/
theorem isWeakEigenpair_iff_gradNorm [Fact (1 ≤ p)] (lam : ℝ) (u : WkpZero volume Ω p 1 ℝ) :
    IsWeakEigenpair lam u ↔
      ∀ φ : WkpZero volume Ω p 1 ℝ,
        ∫ x in Ω, gradNorm u.val x ^ (p.toReal - 2) *
            ∑ i, weakPartialDerivSingle volume Ω i u.val x * weakPartialDerivSingle volume Ω i φ.val x
          = lam * ∫ x in Ω, pSource u.val φ.val x := by
  simp only [IsWeakEigenpair, pFlux_eq_gradNorm_rpow]

/-! ## The energy identity -/

/-- `|∇u|^{p−2} ∇u · ∇u = |∇u|^p`. -/
theorem pFlux_self (hp0 : p.toReal ≠ 0) (u : WkpSpace volume Ω p 1 ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : pFlux u u x = gradSq u x ^ (p.toReal / 2) := by
  unfold pFlux
  have hS : ∑ i, weakPartialDerivSingle volume Ω i u x * weakPartialDerivSingle volume Ω i u x
      = gradSq u x := by
    unfold gradSq
    exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  rw [hS]
  have h := Real.rpow_add' (gradSq_nonneg u x) (y := (p.toReal - 2) / 2) (z := 1)
    (by intro h; apply hp0; linarith)
  rw [Real.rpow_one] at h
  rw [← h]
  congr 1; ring

/-- `|u|^{p−2} u · u = |u|^p`. -/
theorem pSource_self (hp0 : p.toReal ≠ 0) (u : WkpSpace volume Ω p 1 ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : pSource u u x = |u x| ^ p.toReal := by
  unfold pSource
  have h2 : u x * u x = |u x| ^ (2 : ℝ) := by
    rw [Real.rpow_two, sq_abs, sq]
  rw [mul_assoc, h2, ← Real.rpow_add' (abs_nonneg _) (by rw [sub_add_cancel]; exact hp0),
    sub_add_cancel]

/-- **Energy identity**: testing the weak formulation with `φ = u` gives
`∫_Ω |∇u|^p = λ ∫_Ω |u|^p`. -/
theorem energy_identity [Fact (1 ≤ p)] (hp0 : p.toReal ≠ 0) {lam : ℝ}
    {u : WkpZero volume Ω p 1 ℝ} (h : IsWeakEigenpair lam u) :
    ∫ x in Ω, gradSq u.val x ^ (p.toReal / 2) = lam * ∫ x in Ω, |u.val x| ^ p.toReal := by
  have h1 := h u
  simp_rw [pFlux_self hp0, pSource_self hp0] at h1
  exact h1

/-! ## Norms of `u` and `∇u` -/

/-- `∫_Ω |u|^p = ‖u‖_{L^p(Ω)}^p`. -/
theorem integral_abs_rpow (hp0 : p.toReal ≠ 0) (hpt : p ≠ ⊤) (u : WkpSpace volume Ω p 1 ℝ) :
    ∫ x in Ω, |u x| ^ p.toReal
      = (eLpNorm (u : EuclideanSpace ℝ (Fin d) → ℝ) p
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ^ p.toReal := by
  have hp0' : p ≠ 0 := fun h ↦ hp0 (by simp [h])
  rw [MemLp.eLpNorm_eq_integral_rpow_norm hp0' hpt (Lp.memLp u.toLp)]
  have hnn : 0 ≤ ∫ a in Ω, ‖u a‖ ^ p.toReal := integral_nonneg fun a ↦ by positivity
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), Real.rpow_inv_rpow hnn hp0]
  simp only [Real.norm_eq_abs]

/-- `|∂ᵢu| ≤ |∇u|` pointwise. -/
theorem abs_pd_le_gradNorm (u : WkpSpace volume Ω p 1 ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : |weakPartialDerivSingle volume Ω i u x| ≤ gradNorm u x := by
  unfold gradNorm
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun j ↦ weakPartialDerivSingle volume Ω j u x ^ 2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- `|∇u| ≤ ∑ᵢ |∂ᵢu|` pointwise. -/
theorem gradNorm_le_sum_abs (u : WkpSpace volume Ω p 1 ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradNorm u x ≤ ∑ i, |weakPartialDerivSingle volume Ω i u x| := by
  unfold gradNorm
  rw [Real.sqrt_le_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  unfold gradSq
  set q := fun i ↦ weakPartialDerivSingle volume Ω i u x
  calc ∑ i, q i ^ 2 = ∑ i, |q i| * |q i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← sq, sq_abs]
    _ ≤ ∑ i, |q i| * ∑ j, |q j| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact Finset.single_le_sum (f := fun j ↦ |q j|) (fun j _ ↦ abs_nonneg _)
          (Finset.mem_univ i)
    _ = (∑ i, |q i|) ^ 2 := by rw [sq, Finset.sum_mul]

/-- `∂ᵢu ∈ L^p(Ω)`. -/
theorem memLp_pd (u : WkpSpace volume Ω p 1 ℝ) (i : Fin d) :
    MemLp (weakPartialDerivSingle volume Ω i u) p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  u.memWkp.memLp_weakPartialDeriv (by simp)

/-- `weakPartialDerivSingle volume Ω i u` is almost everywhere strongly measurable with respect to
`volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))`. -/
theorem aestronglyMeasurable_pd (u : WkpSpace volume Ω p 1 ℝ) (i : Fin d) :
    AEStronglyMeasurable (weakPartialDerivSingle volume Ω i u)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (memLp_pd u i).aestronglyMeasurable

/-- `gradNorm u` is almost everywhere strongly measurable with respect to `volume.restrict (Ω :
Set (EuclideanSpace ℝ (Fin d)))`. -/
theorem aestronglyMeasurable_gradNorm (u : WkpSpace volume Ω p 1 ℝ) :
    AEStronglyMeasurable (gradNorm u) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  unfold gradNorm gradSq
  refine Real.continuous_sqrt.comp_aestronglyMeasurable ?_
  exact Finset.aestronglyMeasurable_fun_sum
    (f := fun i x ↦ weakPartialDerivSingle volume Ω i u x ^ 2) _
    fun i _ ↦ (aestronglyMeasurable_pd u i).pow 2

/-- `|∇u| ∈ L^p(Ω)`. -/
theorem memLp_gradNorm (u : WkpSpace volume Ω p 1 ℝ) :
    MemLp (gradNorm u) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hsum : MemLp (fun x ↦ ∑ i, |weakPartialDerivSingle volume Ω i u x|) p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    memLp_finsetSum _ fun i _ ↦ (memLp_pd u i).abs
  refine hsum.of_le (aestronglyMeasurable_gradNorm u) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (gradNorm_nonneg u x),
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  exact gradNorm_le_sum_abs u x

/-- `‖∂ᵢu‖_{L^p(Ω)} ≤ ‖∇u‖_{L^p(Ω)}`. -/
theorem eLpNorm_pd_le (u : WkpSpace volume Ω p 1 ℝ) (i : Fin d) :
    eLpNorm (weakPartialDerivSingle volume Ω i u) p
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      ≤ eLpNorm (gradNorm u) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine eLpNorm_mono (aestronglyMeasurable_pd u i) fun x ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (gradNorm_nonneg u x)]
  exact abs_pd_le_gradNorm u i x

/-- `∫_Ω |∇u|^p = ‖∇u‖_{L^p(Ω)}^p`. -/
theorem integral_gradSq_rpow (hp0 : p.toReal ≠ 0) (hpt : p ≠ ⊤) (u : WkpSpace volume Ω p 1 ℝ) :
    ∫ x in Ω, gradSq u x ^ (p.toReal / 2)
      = (eLpNorm (gradNorm u) p
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ^ p.toReal := by
  have hp0' : p ≠ 0 := fun h ↦ hp0 (by simp [h])
  have hpt' : ∀ x, ‖gradNorm u x‖ ^ p.toReal = gradSq u x ^ (p.toReal / 2) := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (gradNorm_nonneg u x), gradNorm, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (gradSq_nonneg u x)]
    congr 1; ring
  rw [MemLp.eLpNorm_eq_integral_rpow_norm hp0' hpt (memLp_gradNorm u)]
  have hnn : 0 ≤ ∫ a in Ω, ‖gradNorm u a‖ ^ p.toReal := integral_nonneg fun a ↦ by positivity
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), Real.rpow_inv_rpow hnn hp0]
  exact (integral_congr_ae (Filter.Eventually.of_forall hpt')).symm

/-- A nonzero element of `W₀^{1,p}(Ω)` has nonzero `L^p(Ω)` norm. -/
theorem eLpNorm_ne_zero_of_ne_zero [Fact (1 ≤ p)] (hp0 : p ≠ 0) {u : WkpZero volume Ω p 1 ℝ}
    (hu : u ≠ 0) :
    eLpNorm (u.val : EuclideanSpace ℝ (Fin d) → ℝ) p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≠ 0 := by
  intro h
  have h0 : (u.val.toLp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 :=
    (eLpNorm_eq_zero_iff hp0).mp h
  have h1 : u.val.toLp = 0 := Lp.eq_zero_iff_ae_eq_zero.2 h0
  exact hu (Subtype.ext (WkpSpace.toLp_injective h1))

/-! ## The eigenvalue bound -/

/-- `‖Du‖_{L^p(Ω)} ≤ Σᵢ ‖∂ᵢu‖_{L^p(Ω)}` (`1 ≤ p`), with the weak differential measured in the
operator norm. -/
theorem eLpNorm_weakIteratedFDeriv_one_le_sum [Fact (1 ≤ p)] (u : WkpSpace volume Ω p 1 ℝ) :
    eLpNorm (weakIteratedFDeriv volume Ω 1 u) p
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      ≤ ∑ i, eLpNorm (weakPartialDerivSingle volume Ω i u) p
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  set g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ |weakPartialDerivSingle volume Ω i u x|
  have h1 : eLpNorm (weakIteratedFDeriv volume Ω 1 u) p
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      ≤ eLpNorm (∑ i, g i) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine eLpNorm_mono_ae (u.memWkp.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable ?_
    filter_upwards [ae_all_iff.2 fun i ↦ u.memWkp.weakPartialDeriv_single_ae_eq le_rfl i]
      with x hx
    refine (norm_le_sum_norm_apply_single_fin_one _).trans (le_of_eq ?_)
    rw [Finset.sum_apply, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hx i, Real.norm_eq_abs]
  have hsum := eLpNorm_sum_le (f := g) (s := Finset.univ) (μ := volume.restrict Ω)
    (Fact.out : 1 ≤ p)
  refine h1.trans (hsum.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
  have he : g i = fun x ↦ ‖weakPartialDerivSingle volume Ω i u x‖ := by
    funext x
    rw [Real.norm_eq_abs]
  rw [he, eLpNorm_norm _ (aestronglyMeasurable_pd u i)]

/-- **Lower bound for Dirichlet eigenvalues of the `p`-Laplacian** (`1 < p < ∞`, any dimension
`d ≥ 1`): there is `C = C_{p,d} > 0` such that for every bounded open `Ω ⊂ ℝᵈ`, every weak
Dirichlet eigenpair `(λ, u)` with `u ≠ 0` satisfies `λ ≥ C |Ω|^{-p/d}`. -/
theorem exists_eigenvalue_lower_bound (d : ℕ) [NeZero d] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) (hp1 : 1 < p.toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
      ∀ (lam : ℝ) (u : WkpZero volume Ω p 1 ℝ), IsWeakEigenpair lam u → u ≠ 0 →
        C * (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (-(p.toReal / (d : ℝ)))
          ≤ lam := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  obtain ⟨A₀, hP⟩ := exists_eLpNorm_le_measure_rpow_mul_of_memWkpZero
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (F := ℝ)
    (by rw [hfin]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  set A : ℝ := (A₀ : ℝ) + 1 with hAdef
  have hA : 0 < A := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hp0 : 0 < p.toReal := lt_trans one_pos hp1
  have hp0' : p ≠ 0 := (ENNReal.toReal_pos_iff.mp hp0).1.ne'
  set C : ℝ := (A * (d : ℝ)) ^ (-p.toReal) with hCdef
  have hAd : 0 < A * (d : ℝ) := by positivity
  refine ⟨C, Real.rpow_pos_of_pos hAd _, fun Ω hΩb lam u hEig hne ↦ ?_⟩
  -- notation
  set N := eLpNorm (u.val : EuclideanSpace ℝ (Fin d) → ℝ) p
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) with hN
  set G := eLpNorm (gradNorm u.val) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
    with hG
  set V := volume (Ω : Set (EuclideanSpace ℝ (Fin d))) with hV
  have hN0 : N ≠ 0 := eLpNorm_ne_zero_of_ne_zero hp0' hne
  have hNt : N ≠ ⊤ := (Lp.memLp u.val.toLp).eLpNorm_ne_top
  have hGt : G ≠ ⊤ := (memLp_gradNorm u.val).eLpNorm_ne_top
  have hVt : V ≠ ⊤ := hΩb.measure_lt_top.ne
  -- Poincaré–Sobolev with the Euclidean gradient norm
  have hsum : ∑ i, eLpNorm (weakPartialDerivSingle volume Ω i u.val) p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤ (d : ℝ≥0∞) * G := by
    calc ∑ i, eLpNorm (weakPartialDerivSingle volume Ω i u.val) p
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        ≤ ∑ _i : Fin d, G := Finset.sum_le_sum fun i _ ↦ eLpNorm_pd_le u.val i
      _ = (d : ℝ≥0∞) * G := by simp [Finset.sum_const, Finset.card_univ]
  have hA₀ : ((A₀ : ℝ≥0∞)) ≤ ENNReal.ofReal A := by
    rw [hAdef, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hNle : N ≤ ENNReal.ofReal A * V ^ (1 / (d : ℝ)) * ((d : ℝ≥0∞) * G) := by
    have h := hP Ω hVt (p := p) Fact.out u.val u.property
    rw [hfin] at h
    refine h.trans ?_
    gcongr
    exact (eLpNorm_weakIteratedFDeriv_one_le_sum u.val).trans hsum
  have hRt : ENNReal.ofReal A * V ^ (1 / (d : ℝ)) * ((d : ℝ≥0∞) * G) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hGt)
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hVt
  -- pass to real numbers
  set n := N.toReal with hn
  set g := G.toReal with hg
  set v := V.toReal with hv
  have hnpos : 0 < n := ENNReal.toReal_pos hN0 hNt
  have hg0 : 0 ≤ g := ENNReal.toReal_nonneg
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hle : n ≤ A * v ^ (1 / (d : ℝ)) * ((d : ℝ) * g) := by
    have := ENNReal.toReal_mono hRt hNle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA.le,
      ← ENNReal.toReal_rpow, ENNReal.toReal_natCast] at this
  -- energy identity: `g^p = λ n^p`
  have hEnergy : g ^ p.toReal = lam * n ^ p.toReal := by
    have h := energy_identity hp0.ne' hEig
    rwa [integral_gradSq_rpow hp0.ne' hpt, integral_abs_rpow hp0.ne' hpt] at h
  -- `|Ω| > 0`
  have hvpos : 0 < v := by
    rcases hv0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, Real.zero_rpow (by positivity), mul_zero, zero_mul] at hle
      exact absurd hle (not_le.mpr hnpos)
  -- conclude
  have hX : n ^ p.toReal ≤ A ^ p.toReal * v ^ (p.toReal / (d : ℝ))
      * ((d : ℝ) ^ p.toReal * g ^ p.toReal) := by
    have h := Real.rpow_le_rpow hnpos.le hle hp0.le
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hA.le (by positivity),
      Real.mul_rpow (by positivity) hg0, ← Real.rpow_mul hvpos.le] at h
    convert h using 4
    ring
  have hC' : C * (A ^ p.toReal * (d : ℝ) ^ p.toReal) = 1 := by
    rw [hCdef, ← Real.mul_rpow hA.le hdpos.le, Real.rpow_neg hAd.le,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hAd _).ne']
  have hv' : v ^ (-(p.toReal / (d : ℝ))) * v ^ (p.toReal / (d : ℝ)) = 1 := by
    rw [Real.rpow_neg hvpos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hvpos _).ne']
  have key : C * v ^ (-(p.toReal / (d : ℝ))) * n ^ p.toReal ≤ lam * n ^ p.toReal := by
    rw [← hEnergy]
    have hCv : 0 ≤ C * v ^ (-(p.toReal / (d : ℝ))) := by positivity
    calc C * v ^ (-(p.toReal / (d : ℝ))) * n ^ p.toReal
        ≤ C * v ^ (-(p.toReal / (d : ℝ))) * (A ^ p.toReal * v ^ (p.toReal / (d : ℝ))
            * ((d : ℝ) ^ p.toReal * g ^ p.toReal)) := mul_le_mul_of_nonneg_left hX hCv
      _ = (C * (A ^ p.toReal * (d : ℝ) ^ p.toReal))
            * (v ^ (-(p.toReal / (d : ℝ))) * v ^ (p.toReal / (d : ℝ))) * g ^ p.toReal := by
          ring
      _ = g ^ p.toReal := by rw [hC', hv', one_mul, one_mul]
  exact le_of_mul_le_mul_right key (Real.rpow_pos_of_pos hnpos _)

end Elliptic.PLaplace
