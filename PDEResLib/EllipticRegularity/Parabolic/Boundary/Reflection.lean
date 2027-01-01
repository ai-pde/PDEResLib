import PDEResLib.EllipticRegularity.Elliptic.Boundary.BoundaryValues
import PDEResLib.EllipticRegularity.Elliptic.Boundary.ReflectedEquation
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Regularity.Cylinder
import PDEResLib.EllipticRegularity.Parabolic.Schauder.ClassicalSolutions

/-!
# Reflection of parabolic solutions across a flat lateral boundary

The weak form of a parabolic equation is a divergence identity in the space-time: with the field
`P = (−u, A ∇u)` it reads `∫ (Dφ(P) − f φ) = 0`. Hence the reflection across the hyperplane
`{ℓ = c}` of the space acts on it as a reflection of the space-time `ℝ × E` that does not change the
time. The odd extension of a solution with zero lateral boundary values is a solution on both sides.

## Main definitions

* `spaceReflectGlue`: the gluing of a function on `{c < ℓ(x)}` with the reflection in space of
  another one.

## Main results

* `isWeakSolution_spaceReflectGlue`: the odd extension of a function of class `C^{2,1}` with zero
  lateral boundary values is a weak solution, for a constant matrix which is invariant under the
  reflection.
-/

open MeasureTheory TopologicalSpace Set Filter Metric
open scoped Distributions Topology ContDiff ENNReal

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ℓ : E →L[ℝ] ℝ} {v : E}

/-- The linear form `ℓ` of the space as a linear form of the space-time. -/
def spaceForm (ℓ : E →L[ℝ] ℝ) : ℝ × E →L[ℝ] ℝ := ℓ.comp (ContinuousLinearMap.snd ℝ ℝ E)

/-- The value of the linear form of the space-time. -/
@[simp]
theorem spaceForm_apply (y : ℝ × E) : spaceForm ℓ y = ℓ y.2 := rfl

/-- A direction of the space with `ℓ v = 1`, as a direction of the space-time. -/
theorem spaceForm_dir (hv : ℓ v = 1) : spaceForm ℓ ((0 : ℝ), v) = 1 := hv

/-- The reflection of the space-time acts on the space only. -/
theorem hyperplaneReflection_spaceForm (hv : ℓ v = 1) (c : ℝ) (y : ℝ × E) :
    hyperplaneReflection (spaceForm ℓ) (spaceForm_dir hv) c y =
      (y.1, hyperplaneReflection ℓ hv c y.2) := by
  rw [hyperplaneReflection_apply, hyperplaneReflection_apply]
  ext <;> simp

/-- The **gluing in space** of a function on `{c < ℓ(x)}` with the reflection of another one. -/
def spaceReflectGlue {G : Type*} (ℓ : E →L[ℝ] ℝ) (hv : ℓ v = 1) (c : ℝ) (g₁ g₂ : ℝ × E → G)
    (y : ℝ × E) : G :=
  reflectGlue ℓ hv c (fun x ↦ g₁ (y.1, x)) (fun x ↦ g₂ (y.1, x)) y.2

/-- The gluing in space as a gluing in the space-time. -/
theorem spaceReflectGlue_eq {G : Type*} (hv : ℓ v = 1) (c : ℝ) (g₁ g₂ : ℝ × E → G) :
    spaceReflectGlue ℓ hv c g₁ g₂ = reflectGlue (spaceForm ℓ) (spaceForm_dir hv) c g₁ g₂ := by
  funext y
  rcases lt_or_ge c (ℓ y.2) with h | h
  · rw [spaceReflectGlue, reflectGlue_of_lt hv h,
      reflectGlue_of_lt _ (show c < spaceForm ℓ y from h)]
  · rw [spaceReflectGlue, reflectGlue_of_le hv h,
      reflectGlue_of_le _ (show spaceForm ℓ y ≤ c from h),
      hyperplaneReflection_spaceForm]

/-- The glued function above the hyperplane. -/
theorem spaceReflectGlue_of_lt {G : Type*} (hv : ℓ v = 1) {c : ℝ} {g₁ g₂ : ℝ × E → G} {y : ℝ × E}
    (hy : c < ℓ y.2) : spaceReflectGlue ℓ hv c g₁ g₂ y = g₁ y :=
  reflectGlue_of_lt hv hy

/-- The glued function below the hyperplane. -/
theorem spaceReflectGlue_of_le {G : Type*} (hv : ℓ v = 1) {c : ℝ} {g₁ g₂ : ℝ × E → G} {y : ℝ × E}
    (hy : ℓ y.2 ≤ c) :
    spaceReflectGlue ℓ hv c g₁ g₂ y = g₂ (y.1, hyperplaneReflection ℓ hv c y.2) :=
  reflectGlue_of_le hv hy

variable [FiniteDimensional ℝ E]

/-- The gradient of the odd extension. If `A₀` is invariant under the reflection, then the flux of
the odd extension is the reflected flux. -/
theorem apply_gradOf_comp_reflectionLinear {A₀ : E →L[ℝ] E} (hv : ℓ v = 1)
    (hrefl : reflectCoeff ℓ v A₀ = A₀) (p : E →L[ℝ] ℝ) :
    A₀ (gradOf (-p.comp (reflectionLinear ℓ v))) = -reflectionLinear ℓ v (A₀ (gradOf p)) := by
  rw [gradOf, toDual_symm_neg_comp_reflectionLinear, map_neg]
  nth_rewrite 1 [← hrefl]
  rw [reflectCoeff_apply, reflectionAdjoint_self hv, gradOf]

variable [MeasurableSpace E] [BorelSpace E]

/-- The gluing in space of functions in `L^p` is in `L^p`. -/
theorem memLp_spaceReflectGlue {F : Type*} [NormedAddCommGroup F] (hv : ℓ v = 1) {c : ℝ}
    {Q Q' : Opens (ℝ × E)}
    (hQ : ∀ y ∈ Q', ℓ y.2 ≤ c → (y.1, hyperplaneReflection ℓ hv c y.2) ∈ Q) (hQQ : Q' ≤ Q)
    {p : ℝ≥0∞} {g₁ g₂ : ℝ × E → F}
    (h₁ : MemLp g₁ p (volume.restrict (Q ⊓ halfSpace (spaceForm ℓ) c : Opens (ℝ × E))))
    (h₂ : MemLp g₂ p (volume.restrict (Q ⊓ halfSpace (spaceForm ℓ) c : Opens (ℝ × E)))) :
    MemLp (spaceReflectGlue ℓ hv c g₁ g₂) p (volume.restrict Q') := by
  rw [spaceReflectGlue_eq]
  refine memLp_reflectGlue (ℓ := spaceForm ℓ) (v := (0, v)) (spaceForm_dir hv) (fun y hy hyc ↦ ?_)
    hQQ h₁ h₂
  rw [hyperplaneReflection_spaceForm hv]
  exact hQ y hy hyc

/-- **The weak form as a divergence identity.** With the field `P = (−u, A ∇u)` the difference of
the two sides of the weak formulation is `∫ (Dφ(P) − f φ)`. -/
theorem weakForm_sub_dataForm_eq {Q : Opens (ℝ × E)} {A : ℝ × E → E →L[ℝ] E} {f u : ℝ × E → ℝ}
    {Du : ℝ × E → E →L[ℝ] ℝ} (hP : IntegrableOn (fun y ↦ (-u y, A y (gradOf (Du y)))) Q)
    (hf : IntegrableOn f Q) (φ : 𝓓(Q, ℝ)) : weakForm Q A 0 u Du φ - dataForm Q f 0 φ =
      ∫ y in Q, (fderiv ℝ φ y (-u y, A y (gradOf (Du y))) + -f y * φ y) := by
  have split : ∀ (y : ℝ × E) (a : ℝ) (p : E),
      fderiv ℝ φ y (a, p) = a * fderiv ℝ φ y (1, 0) + fderiv ℝ φ y (0, p) := fun y a p ↦ by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [weakForm, dataForm, ← integral_sub]
  · congr 1 with y
    simp only [split y (-u y), Pi.zero_apply, map_zero, Prod.mk_zero_zero]
    ring
  · refine (integrableOn_pairing hP (q := fun _ ↦ 0) integrableOn_zero φ.contDiff
      φ.hasCompactSupport).congr (.of_forall fun y ↦ ?_)
    simp only [split y (-u y), Pi.zero_apply, map_zero]
    ring
  · refine (integrableOn_pairing (P := fun _ ↦ 0) integrableOn_zero hf φ.contDiff
      φ.hasCompactSupport).congr (.of_forall fun y ↦ ?_)
    simp only [Pi.zero_apply, map_zero, Prod.mk_zero_zero]
    ring

/-- The weak identity for the odd extension, if the weak identity holds above the hyperplane. -/
private theorem weakForm_spaceReflectGlue (hv : ℓ v = 1) {A₀ : E →L[ℝ] E}
    (hrefl : reflectCoeff ℓ v A₀ = A₀) {c : ℝ} {Q Q' : Opens (ℝ × E)}
    (hVfin : IsFiniteMeasure
      (volume.restrict (Q ⊓ halfSpace (spaceForm ℓ) c : Opens (ℝ × E)) : Measure (ℝ × E)))
    (hfin : IsFiniteMeasure (volume.restrict (Q' : Set (ℝ × E))))
    (hQ : ∀ y ∈ Q', ℓ y.2 ≤ c → (y.1, hyperplaneReflection ℓ hv c y.2) ∈ Q) (hQQ : Q' ≤ Q)
    {g w : ℝ × E → ℝ} {Dw : ℝ × E → E →L[ℝ] ℝ}
    (mw : MemLp w 2 (volume.restrict (Q ⊓ halfSpace (spaceForm ℓ) c : Opens (ℝ × E))))
    (mD : MemLp Dw 2 (volume.restrict (Q ⊓ halfSpace (spaceForm ℓ) c : Opens (ℝ × E))))
    (mg : MemLp g 2 (volume.restrict (Q ⊓ halfSpace (spaceForm ℓ) c : Opens (ℝ × E))))
    (h : ∀ ψ : 𝓓(Q ⊓ halfSpace (spaceForm ℓ) c, ℝ),
      weakForm (Q ⊓ halfSpace (spaceForm ℓ) c) (fun _ ↦ A₀) 0 w Dw ψ =
      dataForm (Q ⊓ halfSpace (spaceForm ℓ) c) g 0 ψ) (φ : 𝓓(Q', ℝ)) :
    weakForm Q' (fun _ ↦ A₀) 0 (spaceReflectGlue ℓ hv c w fun y ↦ -w y)
        (spaceReflectGlue ℓ hv c Dw fun y ↦ -(Dw y).comp (reflectionLinear ℓ v)) φ =
      dataForm Q' (spaceReflectGlue ℓ hv c g fun y ↦ -g y) 0 φ := by
  have hv' := spaceForm_dir hv
  have hfield : ∀ {W : Opens (ℝ × E)} {h : ℝ × E → ℝ} {Dh : ℝ × E → E →L[ℝ] ℝ},
      IsFiniteMeasure (volume.restrict (W : Set (ℝ × E))) → MemLp h 2 (volume.restrict W) →
      MemLp Dh 2 (volume.restrict W) →
      IntegrableOn (fun y ↦ (-h y, A₀ (gradOf (Dh y)))) W := fun _ mh mDh ↦
    (mh.neg.integrable one_le_two).prodMk ((ContinuousLinearMap.comp_memLp' (A₀.comp
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        mDh).integrable one_le_two)
  have mw' : MemLp (spaceReflectGlue ℓ hv c w fun y ↦ -w y) 2 (volume.restrict Q') :=
    memLp_spaceReflectGlue hv hQ hQQ mw mw.neg
  have mD' : MemLp (spaceReflectGlue ℓ hv c Dw fun y ↦ -(Dw y).comp (reflectionLinear ℓ v)) 2
      (volume.restrict Q') := memLp_spaceReflectGlue hv hQ hQQ mD
    (((ContinuousLinearMap.compL ℝ E E ℝ).flip (reflectionLinear ℓ v)).comp_memLp' mD).neg
  have mg' : MemLp (spaceReflectGlue ℓ hv c g fun y ↦ -g y) 2 (volume.restrict Q') :=
    memLp_spaceReflectGlue hv hQ hQQ mg mg.neg
  have iP := hfield hVfin mw mD
  have ig := mg.integrable one_le_two
  rw [← sub_eq_zero, weakForm_sub_dataForm_eq (hfield hfin mw' mD') (mg'.integrable one_le_two),
    ← integral_reflectGlue_eq_zero hv' (fun y hy hyc ↦ by
      rw [hyperplaneReflection_spaceForm hv]; exact hQ y hy hyc) hQQ iP (q := fun y ↦ -g y)
      ig.neg (fun ψ ↦ by rw [← weakForm_sub_dataForm_eq iP ig ψ, sub_eq_zero, h ψ]) φ]
  congr 1 with y
  rcases lt_or_ge c (ℓ y.2) with hy | hy
  · simp only [spaceReflectGlue_of_lt hv hy, reflectGlue_of_lt hv' (x := y) hy]
  · simp only [spaceReflectGlue_of_le hv hy, reflectGlue_of_le hv' (x := y) hy,
      apply_gradOf_comp_reflectionLinear hv hrefl, hyperplaneReflection_spaceForm hv,
      reflectionLinear_apply]
    congr 2
    ext <;> simp

/-- **The odd extension of a parabolic solution.** Let `w` be of class `C^{2,1}` on the part of the
cylinder `(T₀, T₁) × B_ρ(z)` above the hyperplane `{ℓ = c}`, bounded together with its gradient and
with `∂ₜw − tr(A₀ D²w)`, and let `w(t, ·)` tend to zero at the hyperplane. If the constant matrix
`A₀` is invariant under the reflection, then the odd extension of `w` is a weak solution. -/
theorem isWeakSolution_spaceReflectGlue {z : E} {ρ ρ' c T₀ T₁ S K G : ℝ} (hv : ℓ v = 1)
    {A₀ : E →L[ℝ] E} (hrefl : reflectCoeff ℓ v A₀ = A₀) (hρ : ρ' ≤ ρ)
    (hB : ∀ x ∈ ball z ρ', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ ball z ρ) {w : ℝ × E → ℝ}
    {U : Set (ℝ × E)} (hU : IsOpen U) (hw : IsC21On w U)
    (hsub : ∀ t ∈ Ioo T₀ T₁, ∀ x ∈ ball z ρ, c < ℓ x → (t, x) ∈ U)
    (hS : ∀ t ∈ Ioo T₀ T₁, ∀ x ∈ ball z ρ, c < ℓ x → |w (t, x)| ≤ S)
    (hK : ∀ t ∈ Ioo T₀ T₁, ∀ x ∈ ball z ρ, c < ℓ x → ‖spaceFDeriv w (t, x)‖ ≤ K)
    (hG : ∀ t ∈ Ioo T₀ T₁, ∀ x ∈ ball z ρ, c < ℓ x →
      |timeDeriv w (t, x) - hessianTrace A₀ (spaceFDeriv (spaceFDeriv w) (t, x))| ≤ G)
    (h0 : ∀ t ∈ Ioo T₀ T₁, ∀ x ∈ ball z ρ, ℓ x = c →
      Tendsto (fun x ↦ w (t, x)) (𝓝[halfSpace ℓ c] x) (𝓝 0)) :
    IsWeakSolution T₀ T₁ ⟨ball z ρ', isOpen_ball⟩ (fun _ ↦ A₀) 0
      (spaceReflectGlue ℓ hv c
        (fun y ↦ timeDeriv w y - hessianTrace A₀ (spaceFDeriv (spaceFDeriv w) y))
        fun y ↦ -(timeDeriv w y - hessianTrace A₀ (spaceFDeriv (spaceFDeriv w) y))) 0
      (spaceReflectGlue ℓ hv c w fun y ↦ -w y)
      (spaceReflectGlue ℓ hv c (spaceFDeriv w)
        fun y ↦ -(spaceFDeriv w y).comp (reflectionLinear ℓ v)) := by
  set g : ℝ × E → ℝ := fun y ↦ timeDeriv w y - hessianTrace A₀ (spaceFDeriv (spaceFDeriv w) y)
  set Q := timeCylinder T₀ T₁ ⟨ball z ρ, isOpen_ball⟩
  set Q' := timeCylinder T₀ T₁ ⟨ball z ρ', isOpen_ball⟩
  set V : Opens (ℝ × E) := Q ⊓ halfSpace (spaceForm ℓ) c
  have hVU : (V : Set (ℝ × E)) ⊆ U := fun y hy ↦ hsub y.1 hy.1.1 y.2 hy.1.2 hy.2
  have hBB : Q' ≤ Q := timeCylinder_mono le_rfl le_rfl (ball_subset_ball hρ)
  have hQB : ∀ y ∈ Q', ℓ y.2 ≤ c → (y.1, hyperplaneReflection ℓ hv c y.2) ∈ Q :=
    fun y hy hyc ↦ ⟨hy.1, hB y.2 hy.2 hyc⟩
  have hVm := V.isOpen.measurableSet
  have hVb : ∀ {P : ℝ × E → Prop}, (∀ t ∈ Ioo T₀ T₁, ∀ x ∈ ball z ρ, c < ℓ x → P (t, x)) →
      ∀ᵐ y ∂volume.restrict (V : Set (ℝ × E)), P y := fun h ↦
    ae_restrict_of_forall_mem hVm fun y hy ↦ h y.1 hy.1.1 y.2 hy.1.2 hy.2
  have hQfin : ∀ r, volume (timeCylinder T₀ T₁ ⟨ball z r, isOpen_ball⟩ : Set (ℝ × E)) ≠ ⊤ :=
    fun r ↦ ((isBounded_Ioo T₀ T₁).prod isBounded_ball).measure_lt_top.ne
  have hfin : IsFiniteMeasure (volume.restrict (V : Set (ℝ × E))) :=
    isFiniteMeasure_restrict.2 (measure_ne_top_of_subset inter_subset_left (hQfin ρ))
  have hfin' : IsFiniteMeasure (volume.restrict (Q' : Set (ℝ × E))) :=
    isFiniteMeasure_restrict.2 (hQfin ρ')
  -- the integrability of the data
  have mw : MemLp w 2 (volume.restrict (V : Set (ℝ × E))) :=
    .of_bound ((hw.continuousOn.mono hVU).aestronglyMeasurable hVm) S (hVb hS)
  have mD : MemLp (spaceFDeriv w) 2 (volume.restrict (V : Set (ℝ × E))) :=
    .of_bound ((hw.continuousOn_spaceFDeriv.mono hVU).aestronglyMeasurable hVm) K (hVb hK)
  have mg : MemLp g 2 (volume.restrict (V : Set (ℝ × E))) :=
    .of_bound (((hw.continuousOn_timeDeriv_sub_hessianTrace A₀).mono hVU).aestronglyMeasurable
      hVm) G (hVb hG)
  refine ⟨⟨memLp_spaceReflectGlue hv hQB hBB mw mw.neg, memLp_spaceReflectGlue hv hQB hBB mD
    (((ContinuousLinearMap.compL ℝ E E ℝ).flip (reflectionLinear ℓ v)).comp_memLp' mD).neg, ?_⟩,
    fun φ ↦ ?_⟩
  · -- the time slices
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hasWeakFDeriv_reflectGlue_of_tendsto_zero (V := ⟨ball z ρ, isOpen_ball⟩)
      (V' := ⟨ball z ρ', isOpen_ball⟩) hv (convex_ball z ρ) measure_ball_lt_top.ne hB
      (ball_subset_ball hρ)
      (((hw.contDiffOn_slice hU t).mono fun x (hx : x ∈ ball z ρ ∩ halfSpace ℓ c) ↦
        hsub t ht x hx.1 hx.2).of_le one_le_two)
      (fun x hx ↦ hS t ht x hx.1 hx.2) (fun x hx ↦ hK t ht x hx.1 hx.2) (h0 t ht)
  · exact weakForm_spaceReflectGlue hv hrefl (hVfin := hfin) (hfin := hfin') hQB hBB mw mD mg
      (hw.weakForm_eq_dataForm hU A₀ hVU) φ

end EllipticRegularity.Parabolic
