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
  have h1 : gradOf (-p.comp (reflectionLinear ℓ v)) = -reflectionAdjoint ℓ v (gradOf p) := by
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_gradOf, inner_neg_left, inner_reflectionAdjoint, inner_gradOf]
    rfl
  rw [h1, map_neg]
  nth_rewrite 1 [← hrefl]
  rw [reflectCoeff_apply, reflectionAdjoint_self hv]

variable [MeasurableSpace E] [BorelSpace E]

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
    with hg
  set Q := timeCylinder T₀ T₁ ⟨ball z ρ, isOpen_ball⟩ with hQ
  set Q' := timeCylinder T₀ T₁ ⟨ball z ρ', isOpen_ball⟩ with hQ'
  have hv' := spaceForm_dir hv
  set V : Opens (ℝ × E) := Q ⊓ halfSpace (spaceForm ℓ) c with hV
  have hVU : (V : Set (ℝ × E)) ⊆ U := fun y hy ↦ hsub y.1 hy.1.1 y.2 hy.1.2 hy.2
  have hBB : Q' ≤ Q := timeCylinder_mono le_rfl le_rfl (ball_subset_ball hρ)
  have hQB : ∀ y ∈ Q', spaceForm ℓ y ≤ c → hyperplaneReflection (spaceForm ℓ) hv' c y ∈ Q :=
    fun y hy hyc ↦ by
      rw [hyperplaneReflection_spaceForm hv]
      exact ⟨hy.1, hB y.2 hy.2 hyc⟩
  have hVm := V.isOpen.measurableSet
  have hfin : IsFiniteMeasure (volume.restrict (V : Set (ℝ × E))) := by
    refine isFiniteMeasure_restrict.2 (measure_ne_top_of_subset inter_subset_left ?_)
    exact ((isBounded_Ioo T₀ T₁).prod isBounded_ball).measure_lt_top.ne
  -- the integrability of the data
  have mw : MemLp w 2 (volume.restrict (V : Set (ℝ × E))) :=
    .of_bound ((hw.continuousOn.mono hVU).aestronglyMeasurable hVm) S
      ((ae_restrict_iff' hVm).2 (ae_of_all _ fun y hy ↦ hS y.1 hy.1.1 y.2 hy.1.2 hy.2))
  have mD : MemLp (spaceFDeriv w) 2 (volume.restrict (V : Set (ℝ × E))) :=
    .of_bound ((hw.continuousOn_spaceFDeriv.mono hVU).aestronglyMeasurable hVm) K
      ((ae_restrict_iff' hVm).2 (ae_of_all _ fun y hy ↦ hK y.1 hy.1.1 y.2 hy.1.2 hy.2))
  have hgc : ContinuousOn g U := by
    refine hw.continuousOn_timeDeriv.sub (continuousOn_finsetSum _ fun i _ ↦ ?_)
    exact (hw.continuousOn_spaceFDeriv_two.clm_apply continuousOn_const).clm_apply
      continuousOn_const
  have mg : MemLp g 2 (volume.restrict (V : Set (ℝ × E))) :=
    .of_bound ((hgc.mono hVU).aestronglyMeasurable hVm) G
      ((ae_restrict_iff' hVm).2 (ae_of_all _ fun y hy ↦ hG y.1 hy.1.1 y.2 hy.1.2 hy.2))
  have mF : MemLp (fun y ↦ A₀ (gradOf (spaceFDeriv w y))) 2 (volume.restrict (V : Set (ℝ × E))) :=
    A₀.comp_memLp' ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap.comp_memLp' mD)
  have hfin' : IsFiniteMeasure (volume.restrict (Q' : Set (ℝ × E))) := by
    refine isFiniteMeasure_restrict.2 ?_
    exact ((isBounded_Ioo T₀ T₁).prod isBounded_ball).measure_lt_top.ne
  have mDT : MemLp (fun y ↦ -(spaceFDeriv w y).comp (reflectionLinear ℓ v)) 2
      (volume.restrict (V : Set (ℝ × E))) :=
    (((ContinuousLinearMap.compL ℝ E E ℝ).flip (reflectionLinear ℓ v)).comp_memLp' mD).neg
  have mw' : MemLp (spaceReflectGlue ℓ hv c w fun y ↦ -w y) 2 (volume.restrict (Q' : Set _)) := by
    rw [spaceReflectGlue_eq]
    exact memLp_reflectGlue hv' hQB hBB mw mw.neg
  have mD' : MemLp (spaceReflectGlue ℓ hv c (spaceFDeriv w)
      fun y ↦ -(spaceFDeriv w y).comp (reflectionLinear ℓ v)) 2 (volume.restrict (Q' : Set _)) := by
    rw [spaceReflectGlue_eq]
    exact memLp_reflectGlue hv' hQB hBB mD mDT
  have mg' : MemLp (spaceReflectGlue ℓ hv c g fun y ↦ -g y) 2 (volume.restrict (Q' : Set _)) := by
    rw [spaceReflectGlue_eq]
    exact memLp_reflectGlue hv' hQB hBB mg mg.neg
  refine ⟨⟨mw', mD', ?_⟩, fun φ ↦ ?_⟩
  · -- the time slices
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    set B : Opens E := ⟨ball z ρ, isOpen_ball⟩ with hBdef
    have hBfin : volume (B : Set E) ≠ ⊤ := measure_ball_lt_top.ne
    have hd : ∀ x ∈ (B : Set E) ∩ halfSpace ℓ c, DifferentiableAt ℝ (fun x ↦ w (t, x)) x :=
      fun x hx ↦ hw.differentiableAt_space (t, x) (hsub t ht x hx.1 hx.2)
    have h1 : MemWkp volume B 2 1 ((halfSpace ℓ c : Set E).indicator fun x ↦ w (t, x)) :=
      memWkp_indicator_of_tendsto_zero (convex_ball z ρ) hBfin hd (fun x hx ↦ hS t ht x hx.1 hx.2)
        (fun x hx ↦ hK t ht x hx.1 hx.2) (h0 t ht)
    have hBH : ((B ⊓ halfSpace ℓ c : Opens E) : Set E) ⊆ {x | (t, x) ∈ U} := fun x hx ↦
      hsub t ht x hx.1 hx.2
    have hBm := (B ⊓ halfSpace ℓ c).isOpen.measurableSet
    have hBf : IsFiniteMeasure (volume.restrict ((B ⊓ halfSpace ℓ c : Opens E) : Set E)) :=
      isFiniteMeasure_restrict.2 (measure_ne_top_of_subset inter_subset_left hBfin)
    have c1 : ContinuousOn (fun x ↦ w (t, x)) (B ⊓ halfSpace ℓ c : Opens E) :=
      hw.continuousOn.comp (by fun_prop) hBH
    have c2 : ContinuousOn (fun x ↦ spaceFDeriv w (t, x)) (B ⊓ halfSpace ℓ c : Opens E) :=
      hw.continuousOn_spaceFDeriv.comp (by fun_prop) hBH
    have i1 : IntegrableOn (fun x ↦ w (t, x)) (B ⊓ halfSpace ℓ c : Opens E) :=
      (MemLp.of_bound (p := 1) (c1.aestronglyMeasurable hBm) S ((ae_restrict_iff' hBm).2
        (ae_of_all _ fun x hx ↦ hS t ht x hx.1 hx.2))).integrable le_rfl
    have i2 : IntegrableOn (fun x ↦ spaceFDeriv w (t, x)) (B ⊓ halfSpace ℓ c : Opens E) :=
      (MemLp.of_bound (p := 1) (c2.aestronglyMeasurable hBm) K ((ae_restrict_iff' hBm).2
        (ae_of_all _ fun x hx ↦ hK t ht x hx.1 hx.2))).integrable le_rfl
    have h2 : HasWeakFDeriv volume (B ⊓ halfSpace ℓ c) (fun x ↦ w (t, x))
        fun x ↦ spaceFDeriv w (t, x) :=
      ⟨i2.locallyIntegrableOn, fun e ↦ hasWeakLineDeriv_of_hasLineDerivAt c1
        (c2.clm_apply continuousOn_const) fun x hx ↦ (hd x hx).hasFDerivAt.hasLineDerivAt e⟩
    have h3 : HasWeakFDeriv volume B ((halfSpace ℓ c : Set E).indicator fun x ↦ w (t, x))
        ((halfSpace ℓ c : Set E).indicator fun x ↦ spaceFDeriv w (t, x)) := by
      refine (hasWeakFDeriv_indicator_halfSpace hv h1).congr_ae .rfl ?_
      have h4 := (ae_restrict_iff' hBm).1 h2.weakFDeriv_ae_eq
      rw [Filter.EventuallyEq, ae_restrict_iff' B.isOpen.measurableSet]
      filter_upwards [h4] with x hx hxB
      by_cases hxH : x ∈ (halfSpace ℓ c : Set E)
      · rw [indicator_of_mem hxH, indicator_of_mem hxH, hx ⟨hxB, hxH⟩]
      · rw [indicator_of_notMem hxH, indicator_of_notMem hxH]
    exact hasWeakFDeriv_reflectGlue hv (B' := ⟨ball z ρ', isOpen_ball⟩) hB (ball_subset_ball hρ)
      i1 i2 h3
  · -- the weak identity
    set P : ℝ × E → ℝ × E := fun y ↦ (-w y, A₀ (gradOf (spaceFDeriv w y))) with hP
    have iP : IntegrableOn P V := (mw.neg.integrable one_le_two).prodMk (mF.integrable one_le_two)
    have ig0 : IntegrableOn g V := mg.integrable one_le_two
    have ig : IntegrableOn (fun y ↦ -g y) V := ig0.neg
    have split : ∀ (ψ : ℝ × E → ℝ) (y : ℝ × E) (a : ℝ) (p : E),
        fderiv ℝ ψ y (a, p) = a * fderiv ℝ ψ y (1, 0) + fderiv ℝ ψ y (0, p) := fun ψ y a p ↦ by
      rw [← smul_eq_mul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    have hid : ∀ ψ : 𝓓(V, ℝ), ∫ y in V, (fderiv ℝ ψ y (P y) + -g y * ψ y) = 0 := fun ψ ↦ by
      have h1 := hw.weakForm_eq_dataForm hU A₀ hVU ψ
      have j1 := integrableOn_pairing iP (q := fun _ ↦ 0) integrableOn_zero ψ.contDiff
        ψ.hasCompactSupport
      have j2 := integrableOn_pairing (P := fun _ ↦ 0) integrableOn_zero ig0 ψ.contDiff
        ψ.hasCompactSupport
      rw [weakForm, dataForm, ← sub_eq_zero, ← integral_sub] at h1
      · refine Eq.trans ?_ h1
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp only [hP, split _ _ (-w y), Pi.zero_apply, map_zero, Prod.mk_zero_zero]
        ring
      · refine j1.congr (.of_forall fun y ↦ ?_)
        simp only [hP, split _ _ (-w y), Pi.zero_apply, map_zero]
        ring
      · refine j2.congr (.of_forall fun y ↦ ?_)
        simp only [Pi.zero_apply, map_zero, Prod.mk_zero_zero]
        ring
    have h1 := integral_reflectGlue_eq_zero hv' hQB hBB iP ig hid φ
    have jP : IntegrableOn (reflectGlue (spaceForm ℓ) hv' c P
        fun y ↦ -reflectionLinear (spaceForm ℓ) (0, v) (P y)) Q' :=
      integrableOn_reflectGlue hv' hQB hBB iP
        ((reflectionLinear (spaceForm ℓ) ((0 : ℝ), v)).integrable_comp iP).neg
    have jg := mg'.integrable one_le_two
    -- the fields of the odd extension
    have hPr : ∀ y, reflectGlue (spaceForm ℓ) hv' c P
        (fun y ↦ -reflectionLinear (spaceForm ℓ) (0, v) (P y)) y =
        (-spaceReflectGlue ℓ hv c w (fun y ↦ -w y) y,
          A₀ (gradOf (spaceReflectGlue ℓ hv c (spaceFDeriv w)
            (fun y ↦ -(spaceFDeriv w y).comp (reflectionLinear ℓ v)) y))) := fun y ↦ by
      rcases lt_or_ge c (ℓ y.2) with hy | hy
      · rw [reflectGlue_of_lt hv' (show c < spaceForm ℓ y from hy), spaceReflectGlue_of_lt hv hy,
          spaceReflectGlue_of_lt hv hy]
      · rw [reflectGlue_of_le hv' (show spaceForm ℓ y ≤ c from hy), spaceReflectGlue_of_le hv hy,
          spaceReflectGlue_of_le hv hy, apply_gradOf_comp_reflectionLinear hv hrefl,
          hyperplaneReflection_spaceForm hv, reflectionLinear_apply, reflectionLinear_apply]
        ext <;> simp [hP]
    have hqr : reflectGlue (spaceForm ℓ) hv' c (fun y ↦ -g y) (fun y ↦ - -g y) =
        fun y ↦ -spaceReflectGlue ℓ hv c g (fun y ↦ -g y) y := by
      funext y
      rcases lt_or_ge c (ℓ y.2) with hy | hy
      · rw [reflectGlue_of_lt hv' (show c < spaceForm ℓ y from hy), spaceReflectGlue_of_lt hv hy]
      · rw [reflectGlue_of_le hv' (show spaceForm ℓ y ≤ c from hy), spaceReflectGlue_of_le hv hy,
          hyperplaneReflection_spaceForm hv]
    have j1 := integrableOn_pairing jP (q := fun _ ↦ 0) integrableOn_zero φ.contDiff
      φ.hasCompactSupport
    have j2 := integrableOn_pairing (P := fun _ ↦ 0) integrableOn_zero jg φ.contDiff
      φ.hasCompactSupport
    rw [hqr] at h1
    simp only [hPr] at h1 j1
    rw [weakForm, dataForm, ← sub_eq_zero, ← integral_sub]
    · refine Eq.trans ?_ h1
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [split _ _ (-spaceReflectGlue ℓ hv c w (fun y ↦ -w y) y), Pi.zero_apply, map_zero,
        Prod.mk_zero_zero]
      ring
    · refine j1.congr (.of_forall fun y ↦ ?_)
      simp only [split _ _ (-spaceReflectGlue ℓ hv c w (fun y ↦ -w y) y), Pi.zero_apply, map_zero]
      ring
    · refine j2.congr (.of_forall fun y ↦ ?_)
      simp only [Pi.zero_apply, map_zero, Prod.mk_zero_zero]
      ring

end EllipticRegularity.Parabolic
