import PDEResearchLib.KineticTheory.Foundations.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.JointLp
import PDEResearchLib.Toolkit.MeasureTheory.Convolution.ApproximateIdentity

/-!
# Position translations on phase `L²`

Translations `(x, y) ↦ (x - h, y)` in the position variable act on `L²(ℝᵈₓ × Y; E)` as a strongly
continuous group of linear isometries, and on the real phase pivot `L²(ℝᵈ × ℝᵈ)` as unitary
operators with adjoint `τ_{-h}`. They are the basis of position mollification
(`PositionConvolution.lean`) on every transport energy space.

## Main definitions and results

* `translatePosition`: `(x, y) ↦ (x - h, y)`.
* `translatePositionLp`: the translation on `L²(ℝᵈₓ × Y; E)`, a linear isometry.
* `continuous_translatePositionLp`, `translatePositionLp_add`, `translatePositionLp_zero`.
* `inner_translatePositionLp`: `τ_h* = τ_{-h}` on the phase pivot.

## Implementation notes

Generalized from the `d = 3` translations of the AMUXY JFA formalization. Strong continuity uses
the Toolkit's continuity of translations in `Lᵖ(ℝᵈ; L²(Y; E))` through `lpUncurry`.
-/

open Filter MeasureTheory PDEResLib TimeDependent TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory

variable {d : ℕ}

/-- Position translation `(x, y) ↦ (x - h, y)`; the second variable is fixed. -/
def translatePosition {Y : Type*} (h : Vel d) (z : Vel d × Y) : Vel d × Y :=
  (z.1 - h, z.2)

/-- Position translation preserves the product measure. -/
theorem translatePosition_measurePreserving {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] (h : Vel d) :
    MeasurePreserving (translatePosition h) ((volume : Measure (Vel d)).prod ν)
      ((volume : Measure (Vel d)).prod ν) :=
  (measurePreserving_sub_right volume h).prod (MeasurePreserving.id ν)

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Position translation on `L²(ℝᵈₓ × Y; E)`, a linear isometry. -/
def translatePositionLp (ν : Measure Y) [SFinite ν] (h : Vel d) :
    Lp E 2 ((volume : Measure (Vel d)).prod ν) →ₗᵢ[ℝ] Lp E 2 ((volume : Measure (Vel d)).prod ν) :=
  Lp.compMeasurePreservingₗᵢ ℝ (translatePosition h : Vel d × Y → Vel d × Y)
    (translatePosition_measurePreserving ν h)

/-- The translate is represented by the translated representative. -/
theorem coeFn_translatePositionLp (ν : Measure Y) [SFinite ν] (h : Vel d)
    (f : Lp E 2 ((volume : Measure (Vel d)).prod ν)) :
    (translatePositionLp ν h f : Vel d × Y → E) =ᵐ[(volume : Measure (Vel d)).prod ν]
      f ∘ translatePosition h :=
  Lp.coeFn_compMeasurePreserving f (translatePosition_measurePreserving ν h)

/-- Translations are strongly continuous at zero on `L²(ℝᵈₓ × Y; E)`. -/
theorem tendsto_norm_translatePositionLp_sub [CompleteSpace E] [SeparableSpace E]
    (ν : Measure Y) [SFinite ν] [MeasureTheory.IsSeparable ν]
    (u : Lp E 2 ((volume : Measure (Vel d)).prod ν)) :
    Tendsto (fun h => ‖translatePositionLp ν h u - u‖) (𝓝 0) (𝓝 0) := by
  let e : Lp E 2 ((volume : Measure (Vel d)).prod ν) ≃ₗᵢ[ℝ]
      Lp (Lp E 2 ν) 2 (volume : Measure (Vel d)) :=
    (lpUncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).symm
  have he (h : Vel d) :
      e (translatePositionLp ν h u) =ᵐ[volume] fun x => e u (x - h) := by
    apply EventuallyEq.symm
    apply (ae_eq_lpUncurry_symm_iff ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) _).2
    have hmp := measurePreserving_sub_right (volume : Measure (Vel d)) h
    have hu := hmp.quasiMeasurePreserving.ae (lpUncurry_symm_apply_ae ℝ (by norm_num) u)
    filter_upwards [hu, Measure.ae_ae_of_ae_prod (coeFn_translatePositionLp ν h u)]
      with x hx hs
    have hr : (fun y => translatePositionLp ν h u (x, y)) =ᵐ[ν] fun y => u (x - h, y) := hs
    exact hx.trans hr.symm
  have hn (h : Vel d) : ‖translatePositionLp ν h u - u‖ =
      (eLpNorm (fun x => e u (x - h) - e u x) 2 volume).toReal := by
    rw [← e.norm_map, map_sub, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae
      ((Lp.coeFn_sub _ _).trans ((he h).sub EventuallyEq.rfl)))
  simp_rw [hn]
  have hl := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp
    (tendsto_eLpNorm_comp_sub_sub (by norm_num) (by norm_num) (Lp.memLp (e u)))
  rw [ENNReal.toReal_zero] at hl
  exact hl

/-- Position translations compose by adding their displacements. -/
theorem translatePositionLp_add (ν : Measure Y) [SFinite ν] (h k : Vel d)
    (f : Lp E 2 ((volume : Measure (Vel d)).prod ν)) :
    translatePositionLp ν (h + k) f = translatePositionLp ν h (translatePositionLp ν k f) := by
  apply Lp.ext
  have hmp := translatePosition_measurePreserving ν h
  have he := hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_translatePositionLp ν k f)
  filter_upwards [coeFn_translatePositionLp ν (h + k) f,
    coeFn_translatePositionLp ν h (translatePositionLp ν k f), he] with z h₀ h₁ h₂
  refine h₀.trans ((show f (translatePosition (h + k) z) =
    f (translatePosition k (translatePosition h z)) by
      simp only [translatePosition, sub_sub]).trans (h₂.symm.trans h₁.symm))

/-- The zero translation is the identity. -/
@[simp] theorem translatePositionLp_zero (ν : Measure Y) [SFinite ν]
    (f : Lp E 2 ((volume : Measure (Vel d)).prod ν)) : translatePositionLp ν 0 f = f := by
  apply Lp.ext
  refine (coeFn_translatePositionLp ν 0 f).mono fun z hz => ?_
  rw [hz]
  simp [translatePosition]

/-- Translations are strongly continuous on `L²(ℝᵈₓ × Y; E)`. -/
theorem continuous_translatePositionLp [CompleteSpace E] [SeparableSpace E]
    (ν : Measure Y) [SFinite ν] [MeasureTheory.IsSeparable ν]
    (f : Lp E 2 ((volume : Measure (Vel d)).prod ν)) :
    Continuous (fun h => translatePositionLp ν h f) := by
  rw [continuous_iff_continuousAt]
  intro h
  have ht : Tendsto (fun k : Vel d => k - h) (𝓝 h) (𝓝 0) := by
    rw [show (0 : Vel d) = h - h from (sub_self h).symm]
    exact continuousAt_id.sub continuousAt_const
  have h0 := tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_norm_translatePositionLp_sub ν f)
  have he (k : Vel d) : translatePositionLp ν k f =
      translatePositionLp ν h (translatePositionLp ν (k - h) f) := by
    rw [← translatePositionLp_add, add_sub_cancel]
  rw [show (fun k => translatePositionLp ν k f) =
    fun k => translatePositionLp ν h (translatePositionLp ν (k - h) f) from funext he]
  change Tendsto (fun k => translatePositionLp ν h (translatePositionLp ν (k - h) f))
    (𝓝 h) (𝓝 (translatePositionLp ν h (translatePositionLp ν (h - h) f)))
  rw [sub_self, translatePositionLp_zero]
  exact (translatePositionLp ν h).continuous.continuousAt.tendsto.comp (h0.comp ht)

local notation "L²" => Lp ℝ 2 (volume : Measure (Vel d × Vel d))

/-- Translation by `h` and by `-h` are adjoint on the phase pivot (the change of variables
`x ↦ x + h`). -/
theorem inner_translatePositionLp (h : Vel d) (u v : L²) :
    ⟪translatePositionLp (volume : Measure (Vel d)) h u, v⟫ =
      ⟪u, translatePositionLp (volume : Measure (Vel d)) (-h) v⟫ := by
  have hb := translatePosition_measurePreserving (volume : Measure (Vel d)) (-h)
  have he : MeasurableEmbedding (translatePosition (-h) : Vel d × Vel d → Vel d × Vel d) := by
    rw [show (translatePosition (-h) : Vel d × Vel d → Vel d × Vel d) =
        (fun z => z + (h, 0)) from funext fun z => by
      rcases z with ⟨a, b⟩
      simp [translatePosition, Prod.mk_add_mk]]
    exact (MeasurableEquiv.addRight (h, (0 : Vel d))).measurableEmbedding
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  calc
    _ = ∫ z : Vel d × Vel d, u (translatePosition h z) * v z := by
      apply integral_congr_ae
      filter_upwards [coeFn_translatePositionLp (volume : Measure (Vel d)) h u] with z hz
      rw [Real.inner_apply, hz, Function.comp_apply]
    _ = ∫ z : Vel d × Vel d, u z * v (translatePosition (-h) z) := by
      have ha := hb.integral_comp he (fun z => u (translatePosition h z) * v z)
      refine ha.symm.trans ?_
      exact integral_congr_ae (ae_of_all _ fun z => by
        simp only [translatePosition, sub_neg_eq_add, add_sub_cancel_right])
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [coeFn_translatePositionLp (volume : Measure (Vel d)) (-h) v] with z hz
      rw [Real.inner_apply, hz, Function.comp_apply]

end KineticTheory
