import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.DivergenceFormWeakSolution
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.LaxMilgramVariants

/-!
# Lax–Milgram for `−div(A Du) + c u = f` on a closed subspace of `H¹(Ω)`

For an open set `Ω ⊆ ℝᵈ = EuclideanSpace ℝ (Fin d)` (`d ≥ 1`), bounded measurable symmetric
uniformly elliptic coefficients `A` (`EllipticCoeffs d λ Λ`) and a measurable potential `c` with
`0 < c₀ ≤ c ≤ C₁`, the form

  `a(u, v) = ∫_Ω A Du·Dv + ∫_Ω c u v = coeffForm A u v + weightForm c u v`

on `H¹(Ω) = WkpSpace volume Ω 2 1 ℝ` is bounded (`abs_mixedForm_le`, constant `Λ + C₁`) and
coercive (`mixedForm_self_ge`, constant `min λ c₀`). Hence for every closed subspace `V ⊆ H¹(Ω)`
(encoding mixed Dirichlet/Neumann boundary conditions, e.g. functions vanishing on a part of the
boundary) and `f ∈ L²(Ω)` there is a unique `u ∈ V` with `a(u, v) = ∫_Ω f v` for all `v ∈ V`
(`existsUnique_mixedWeakSolution`, from `Elliptic.existsUnique_of_isCoercive_on`).
-/

open MeasureTheory Set Filter Topology InnerProductSpace TopologicalSpace PDEResLib
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}

/-- The weighted `L²` form `∫_Ω c u v` on `H¹(Ω)`. -/
noncomputable def weightForm (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (u v : WkpSpace volume Ω 2 1 ℝ) : ℝ :=
  ∫ x in Ω, c x * u.toLp x * v.toLp x

/-- The form `a(u, v) = ∫_Ω A Du·Dv + ∫_Ω c u v`. -/
noncomputable def mixedForm (A : EllipticCoeffs d lam Lam) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (u v : WkpSpace volume Ω 2 1 ℝ) : ℝ :=
  coeffForm A u v + weightForm c u v

/-- `u` is the weak solution in the closed subspace `V`: `u ∈ V` and `a(u, v) = ∫_Ω f v` for all
`v ∈ V`. -/
def IsMixedWeakSolution (A : EllipticCoeffs d lam Lam) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Submodule ℝ (WkpSpace volume Ω 2 1 ℝ))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : WkpSpace volume Ω 2 1 ℝ) : Prop :=
  u ∈ V ∧ ∀ v ∈ V, mixedForm A c u v = ⟪f, v.toLp⟫_ℝ

/-- If `c` is almost everywhere strongly measurable and `∀ x, |c x| ≤ C₁`, then `weightForm`
preserves addition in the second argument. -/
private theorem weightForm_add_right {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcm : AEStronglyMeasurable c (volume.restrict ↑Ω))
    {C₁ : ℝ} (hc : ∀ x, |c x| ≤ C₁) (u v w : WkpSpace volume Ω 2 1 ℝ) :
    weightForm c u (v + w) = weightForm c u v + weightForm c u w := by
  simp only [weightForm, WkpSpace.toLp_add]
  rw [← integral_add (coeff_integrable c hcm hc _ _ (Lp.memLp u.toLp)
    (Lp.memLp v.toLp))
    (coeff_integrable c hcm hc _ _ (Lp.memLp u.toLp) (Lp.memLp w.toLp))]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add v.toLp w.toLp] with x hx
  rw [hx, Pi.add_apply]; ring

/-- `weightForm c u (r • v)` equals `r * weightForm c u v`. -/
private theorem weightForm_smul_right (c : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (u v : WkpSpace volume Ω 2 1 ℝ) : weightForm c u (r • v) = r * weightForm c u v := by
  simp only [weightForm, WkpSpace.toLp_smul]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul r v.toLp] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]; ring

/-- `weightForm c` is symmetric in its last two arguments. -/
private theorem weightForm_comm (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (u v : WkpSpace volume Ω 2 1 ℝ) : weightForm c u v = weightForm c v u := by
  simp only [weightForm]
  congr 1; ext x; ring

/-- If `c` is measurable and `∀ x, |c x| ≤ C₁`, then the absolute value of `weightForm c u v` is
bounded above by `C₁ * ‖u‖ * ‖v‖`. -/
private theorem abs_weightForm_le {c : EuclideanSpace ℝ (Fin d) → ℝ} (hcm : Measurable c)
    {C₁ : ℝ} (hc : ∀ x, |c x| ≤ C₁) (u v : WkpSpace volume Ω 2 1 ℝ) :
    |weightForm c u v| ≤ C₁ * ‖u‖ * ‖v‖ := by
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (hc 0)
  refine (coeff_integral_bound_Lp c hcm.aestronglyMeasurable hc u.toLp v.toLp).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul u.norm_toLp_le v.norm_toLp_le (norm_nonneg _) (norm_nonneg _)) hC₁

/-- The square root of `dirichletEnergy u` is bounded above by the norm of `u`. -/
private lemma sqrt_dirichletEnergy_le (u : WkpSpace volume Ω 2 1 ℝ) :
    Real.sqrt (dirichletEnergy u) ≤ ‖u‖ :=
  calc Real.sqrt (dirichletEnergy u)
      ≤ Real.sqrt (‖u‖ ^ 2) := Real.sqrt_le_sqrt (by
        linarith [norm_sq_eq_toLp_add_dirichletEnergy u, sq_nonneg (‖u.toLp‖)])
    _ = ‖u‖ := Real.sqrt_sq (norm_nonneg u)

/-- **Boundedness**: `|a(u,v)| ≤ (Λ + C₁) ‖u‖ ‖v‖`. -/
theorem abs_mixedForm_le [NeZero d] (A : EllipticCoeffs d lam Lam) (hlam : 0 ≤ lam)
    {c : EuclideanSpace ℝ (Fin d) → ℝ} (hcm : Measurable c) {C₁ : ℝ} (hc : ∀ x, |c x| ≤ C₁)
    (u v : WkpSpace volume Ω 2 1 ℝ) :
    |mixedForm A c u v| ≤ (Lam + C₁) * ‖u‖ * ‖v‖ := by
  unfold mixedForm
  have hLam_nn : 0 ≤ Lam := by
    set ξ : Fin d → ℝ := fun _ ↦ 1
    have h1 := A.upper 0 ξ
    have h2 := A.lower 0 ξ
    have hS : (0 : ℝ) < ∑ i : Fin d, ξ i ^ 2 := by
      simp only [ξ, one_pow]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
      exact Nat.cast_pos.mpr (NeZero.pos d)
    nlinarith
  calc |coeffForm A u v + weightForm c u v|
      ≤ |coeffForm A u v| + |weightForm c u v| := abs_add_le _ _
    _ ≤ Lam * Real.sqrt (dirichletEnergy u) * Real.sqrt (dirichletEnergy v) +
        C₁ * ‖u‖ * ‖v‖ :=
        add_le_add (abs_coeffForm_le A hlam u v) (abs_weightForm_le hcm hc u v)
    _ ≤ Lam * ‖u‖ * ‖v‖ + C₁ * ‖u‖ * ‖v‖ := by
        have : Lam * Real.sqrt (dirichletEnergy u) * Real.sqrt (dirichletEnergy v)
            ≤ Lam * ‖u‖ * ‖v‖ :=
          calc Lam * Real.sqrt (dirichletEnergy u) * Real.sqrt (dirichletEnergy v)
              ≤ Lam * ‖u‖ * Real.sqrt (dirichletEnergy v) := by
                gcongr; exact sqrt_dirichletEnergy_le u
            _ ≤ Lam * ‖u‖ * ‖v‖ := by gcongr; exact sqrt_dirichletEnergy_le v
        linarith
    _ = (Lam + C₁) * ‖u‖ * ‖v‖ := by ring

/-- **Coercivity**: `a(u,u) ≥ min λ c₀ ‖u‖²` for `c ≥ c₀ > 0`. -/
theorem mixedForm_self_ge (A : EllipticCoeffs d lam Lam)
    {c : EuclideanSpace ℝ (Fin d) → ℝ} (hcm : AEStronglyMeasurable c (volume.restrict ↑Ω))
    {c₀ C₁ : ℝ} (hc₀ : 0 < c₀)
    (hc : ∀ x, c₀ ≤ c x ∧ c x ≤ C₁) (u : WkpSpace volume Ω 2 1 ℝ) :
    min lam c₀ * ‖u‖ ^ 2 ≤ mixedForm A c u u := by
  unfold mixedForm
  have hcoeff := le_coeffForm_self A u
  set φ := u.toLp
  have hC₁ : ∀ x, |c x| ≤ C₁ :=
    fun x ↦ abs_le.mpr ⟨by linarith [(hc x).1, (hc x).2, hc₀], (hc x).2⟩
  have hweight : c₀ * ‖φ‖ ^ 2 ≤ weightForm c u u := by
    rw [norm_sq_eq_integral_mul_self, ← integral_const_mul]
    unfold weightForm
    apply integral_mono_ae
    · exact (MemLp.integrable_mul (Lp.memLp φ) (Lp.memLp φ)).const_mul _
    · exact coeff_integrable c hcm hC₁ _ _ (Lp.memLp φ) (Lp.memLp φ)
    · exact ae_of_all _ fun x ↦ by
        nlinarith [(hc x).1, mul_self_nonneg (φ x)]
  rw [norm_sq_eq_toLp_add_dirichletEnergy u]
  calc min lam c₀ * (‖φ‖ ^ 2 + dirichletEnergy u)
      = min lam c₀ * ‖φ‖ ^ 2 + min lam c₀ * dirichletEnergy u := by ring
    _ ≤ c₀ * ‖φ‖ ^ 2 + lam * dirichletEnergy u :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (dirichletEnergy_nonneg u))
    _ ≤ weightForm c u u + coeffForm A u u := add_le_add hweight hcoeff
    _ = coeffForm A u u + weightForm c u u := add_comm _ _

/-- If `c` is measurable and `∀ x, |c x| ≤ C₁`, then `mixedForm` preserves addition in the second
argument. -/
private theorem mixedForm_add_right (A : EllipticCoeffs d lam Lam)
    {c : EuclideanSpace ℝ (Fin d) → ℝ} (hcm : Measurable c) {C₁ : ℝ} (hc : ∀ x, |c x| ≤ C₁)
    (u v w : WkpSpace volume Ω 2 1 ℝ) :
    mixedForm A c u (v + w) = mixedForm A c u v + mixedForm A c u w := by
  simp only [mixedForm, coeffForm_add_right, weightForm_add_right hcm.aestronglyMeasurable hc]; ring

/-- `mixedForm A c u (r • v)` equals `r * mixedForm A c u v`. -/
private theorem mixedForm_smul_right (A : EllipticCoeffs d lam Lam)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) (u v : WkpSpace volume Ω 2 1 ℝ) :
    mixedForm A c u (r • v) = r * mixedForm A c u v := by
  simp only [mixedForm, coeffForm_smul_right, weightForm_smul_right]; ring

/-- `mixedForm A c` is symmetric in its last two arguments. -/
private theorem mixedForm_comm (A : EllipticCoeffs d lam Lam)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (u v : WkpSpace volume Ω 2 1 ℝ) :
    mixedForm A c u v = mixedForm A c v u := by
  rw [mixedForm, mixedForm, coeffForm_comm, weightForm_comm]

/-- The form `a(u, v) = ∫_Ω A Du·Dv + ∫_Ω c u v` as a continuous bilinear map on `H¹(Ω)`. -/
noncomputable def mixedBilin [NeZero d] (A : EllipticCoeffs d lam Lam) (hlam : 0 ≤ lam)
    {c : EuclideanSpace ℝ (Fin d) → ℝ} (hcm : Measurable c) {C₁ : ℝ} (hc : ∀ x, |c x| ≤ C₁) :
    WkpSpace volume Ω 2 1 ℝ →L[ℝ] WkpSpace volume Ω 2 1 ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ mixedForm A c u v
          map_add' := mixedForm_add_right A hcm hc u
          map_smul' := fun r v ↦ mixedForm_smul_right A c r u v }
      map_add' := fun u u' ↦ LinearMap.ext fun v ↦ by
        change mixedForm A c (u + u') v = mixedForm A c u v + mixedForm A c u' v
        rw [mixedForm_comm, mixedForm_add_right A hcm hc, mixedForm_comm A c v u,
          mixedForm_comm A c v u']
      map_smul' := fun r u ↦ LinearMap.ext fun v ↦ by
        change mixedForm A c (r • u) v = r * mixedForm A c u v
        rw [mixedForm_comm, mixedForm_smul_right, mixedForm_comm A c v u] }
    (Lam + C₁)
    (fun u v ↦ by
      change ‖mixedForm A c u v‖ ≤ _
      rw [Real.norm_eq_abs]
      exact abs_mixedForm_le A hlam hcm hc u v)

/-- **Existence and uniqueness** of the weak solution in a closed subspace `V ⊆ H¹(Ω)`
(Lax–Milgram on `V`). -/
theorem existsUnique_mixedWeakSolution [NeZero d] (A : EllipticCoeffs d lam Lam)
    (hlam : 0 < lam) {c : EuclideanSpace ℝ (Fin d) → ℝ} (hcm : Measurable c) {c₀ C₁ : ℝ}
    (hc₀ : 0 < c₀) (hc : ∀ x, c₀ ≤ c x ∧ c x ≤ C₁) (V : Submodule ℝ (WkpSpace volume Ω 2 1 ℝ))
    (hV : IsClosed (V : Set (WkpSpace volume Ω 2 1 ℝ)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! u : WkpSpace volume Ω 2 1 ℝ, IsMixedWeakSolution A c V f u := by
  have hcabs : ∀ x, |c x| ≤ C₁ :=
    fun x ↦ abs_le.mpr ⟨by linarith [(hc x).1, (hc x).2, hc₀], (hc x).2⟩
  have h := existsUnique_of_isCoercive_on (mixedBilin A hlam.le hcm hcabs) V hV
    (lt_min hlam hc₀) (fun v _ ↦ mixedForm_self_ge A hcm.aestronglyMeasurable hc₀ hc v) 0
    ((innerSL ℝ f).comp (WkpSpace.toLpCLM ℝ volume Ω 2 1 ℝ))
  simp only [sub_zero] at h
  exact h

end Elliptic
