import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.FormContinuity
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.VelocitySpace

/-! # The AMUXY JFA 2012 global collision form on the velocity graph domain -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- The velocity dissipation space. -/
local notation "D" => VelocityDissipationSpace

/-- A velocity input for the evolution form has finite ordinary (L^2)
and finite collision-vector energy. -/
private structure AMUXY.JFA.GlobalFormInput (K : CollisionKernel 3) (f : V → ℝ) : Prop where
  measurable : Measurable f
  /-- `f` belongs to $L^2$ with respect to `volume`. -/
  memLp : MemLp f 2 volume
  /-- `nonIsotropicEnergy K f` is finite. -/
  energy : nonIsotropicEnergy K f ≠ ⊤

/-- A measurable function that equals an admissible input almost everywhere is an admissible input.
-/
private theorem AMUXY.JFA.GlobalFormInput.congr_ae {K : CollisionKernel 3} {f g : V → ℝ}
    (hf : GlobalFormInput K f) (hg : Measurable g) (h : f =ᵐ[volume] g) :
    GlobalFormInput K g := by
  refine ⟨hg, hf.memLp.ae_eq h, ?_⟩
  rw [nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq K hg,
    ← eLpNorm_congr_ae (velocityCollisionVector_congr_ae K h),
    ← nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq K hf.measurable]
  exact hf.energy

/-- An element of the velocity dissipation space is an admissible input for the collision form. -/
private theorem AMUXY.JFA.graphInput {K : CollisionKernel 3} (u : D K) :
    GlobalFormInput K (u.toL2 : V → ℝ) :=
  ⟨u.measurable_toL2, Lp.memLp u.toL2, u.finite_dissipation⟩

/-- The collision form does not depend on the representatives of its arguments. -/
private theorem AMUXY.JFA.collisionForm_ae {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {f g h f' g' h' : V → ℝ}
    (hf : GlobalFormInput K f) (hg : GlobalFormInput K g) (hh : GlobalFormInput K h)
    (hf' : Measurable f') (hg' : Measurable g') (hh' : Measurable h')
    (h₁ : f =ᵐ[volume] f') (h₂ : g =ᵐ[volume] g') (h₃ : h =ᵐ[volume] h') :
    collisionForm K f g h = collisionForm K f' g' h' := by
  have hzero {u v : V → ℝ} (hu : Measurable u) (hv : Measurable v) (H : u =ᵐ[volume] v) :
      nonIsotropicEnergy K (u - v) ^ (1 / 2 : ℝ) = 0 := by
    have h := (H.sub EventuallyEq.rfl).trans (by simp : v - v =ᵐ[volume] 0)
    rw [nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq K (hu.sub hv),
      eLpNorm_congr_ae (velocityCollisionVector_congr_ae K h),
      ← nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq K
        (show Measurable (0 : V → ℝ) from measurable_const)]
    simp [nonIsotropicEnergy]
  have hnorm : eLpNorm (f - f') 2 volume = 0 := by
    have he := (h₁.sub EventuallyEq.rfl).trans (by simp : f' - f' =ᵐ[volume] 0)
    rw [eLpNorm_congr_ae he, eLpNorm_zero]
  have I₁ := hf.congr_ae hf' h₁
  have I₂ := hg.congr_ae hg' h₂
  have I₃ := hh.congr_ae hh' h₃
  refine tendsto_nhds_unique tendsto_const_nhds
    (hK.tendsto_collisionForm_of_tendsto_sub hγ (l := atTop (α := ℕ))
      (F := fun _ ↦ f) (G := fun _ ↦ g) (H := fun _ ↦ h)
      hf' hg' hh' I₁.memLp I₂.memLp I₃.memLp I₁.energy I₂.energy I₃.energy
      (fun _ ↦ ⟨hf.measurable, hf.memLp, hf.energy⟩)
      (fun _ ↦ ⟨hg.measurable, hg.memLp, hg.energy⟩)
      (fun _ ↦ ⟨hh.measurable, hh.memLp, hh.energy⟩) ?_ ?_ ?_ ?_)
  · simpa only [hnorm] using tendsto_const_nhds
  · simpa only [hzero hf.measurable hf' h₁] using tendsto_const_nhds
  · simpa only [hzero hg.measurable hg' h₂] using tendsto_const_nhds
  · simpa only [hzero hh.measurable hh' h₃] using tendsto_const_nhds

/-- The collision form is bounded on the velocity dissipation space. -/
private theorem AMUXY.JFA.collisionForm_graph_bound {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v w : D K),
      ‖collisionForm K u.toL2 v.toL2 w.toL2‖ ≤ C * ‖u‖ * ‖v‖ * ‖w‖ := by
  obtain ⟨A, hA, hbound⟩ := hK.exists_collisionForm_le_one_sided_product hγ
  refine ⟨2 * A.toReal, by positivity, fun u v w ↦ ?_⟩
  have h := hbound u.measurable_toL2 v.measurable_toL2 w.measurable_toL2
    (Lp.memLp u.toL2) u.finite_dissipation v.finite_dissipation w.finite_dissipation
  rw [u.collisionRoot_eq, v.collisionRoot_eq, w.collisionRoot_eq, ← Lp.eNorm_def] at h
  have huFin : ‖u.val.snd‖ₑ ≠ ⊤ := eNorm_ne_top
  have hu₂Fin : ‖u.toL2‖ₑ ≠ ⊤ := eNorm_ne_top
  have hfin := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hA (ENNReal.add_ne_top.mpr ⟨huFin, hu₂Fin⟩))
      (show ‖v.val.snd‖ₑ ≠ ⊤ from eNorm_ne_top)) (show ‖w.val.snd‖ₑ ≠ ⊤ from eNorm_ne_top)
  have hR := ENNReal.toReal_mono hfin h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add huFin hu₂Fin, toReal_eNorm] at hR
  refine hR.trans ?_
  have hu₁ : ‖u.toL2‖ ≤ ‖u‖ := WithLp.norm_fst_le _ u.val
  have hu₂ : ‖u.val.snd‖ ≤ ‖u‖ := WithLp.norm_snd_le _ u.val
  have hv : ‖v.val.snd‖ ≤ ‖v‖ := WithLp.norm_snd_le _ v.val
  have hw : ‖w.val.snd‖ ≤ ‖w‖ := WithLp.norm_snd_le _ w.val
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hu₂ hu₁)
    ENNReal.toReal_nonneg) hv (norm_nonneg _) (by positivity)) hw (norm_nonneg _)
    (by positivity)).trans_eq ?_
  ring

/-- The collision form on the velocity dissipation space. -/
private def AMUXY.JFA.graphPairing (K : CollisionKernel 3) (u v w : D K) : ℝ :=
  collisionForm K u.toL2 v.toL2 w.toL2

/-- The difference of two values of the collision form, split into three terms. -/
private theorem AMUXY.JFA.graphPairing_sub {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (u v w u' v' w' : D K) :
    graphPairing K u v w - graphPairing K u' v' w' =
      graphPairing K (u - u') v w + graphPairing K u' (v - v') w +
        graphPairing K u' v' (w - w') := by
  have h := hK.collisionForm_sub_eq hγ u.measurable_toL2 v.measurable_toL2 w.measurable_toL2
    u'.measurable_toL2 v'.measurable_toL2 w'.measurable_toL2
    (Lp.memLp u.toL2) (Lp.memLp v.toL2) (Lp.memLp w.toL2)
    (Lp.memLp u'.toL2) (Lp.memLp v'.toL2) (Lp.memLp w'.toL2)
    u.finite_dissipation v.finite_dissipation w.finite_dissipation
    u'.finite_dissipation v'.finite_dissipation w'.finite_dissipation
  change _ = _ + _ + _ at h
  have h₁ (x y : D K) : ((x - y).toL2 : V → ℝ) =ᵐ[volume] ⇑x.toL2 - ⇑y.toL2 :=
    Lp.coeFn_sub x.toL2 y.toL2
  have H₁ := collisionForm_ae hK hγ (graphInput (u - u')) (graphInput v) (graphInput w)
    (u.measurable_toL2.sub u'.measurable_toL2) v.measurable_toL2 w.measurable_toL2
    (h₁ u u') EventuallyEq.rfl EventuallyEq.rfl
  have H₂ := collisionForm_ae hK hγ (graphInput u') (graphInput (v - v')) (graphInput w)
    u'.measurable_toL2 (v.measurable_toL2.sub v'.measurable_toL2) w.measurable_toL2
    EventuallyEq.rfl (h₁ v v') EventuallyEq.rfl
  have H₃ := collisionForm_ae hK hγ (graphInput u') (graphInput v') (graphInput (w - w'))
    u'.measurable_toL2 v'.measurable_toL2 (w.measurable_toL2.sub w'.measurable_toL2)
    EventuallyEq.rfl EventuallyEq.rfl (h₁ w w')
  simpa only [graphPairing, H₁, H₂, H₃] using h

/-- The collision form is homogeneous in each argument. -/
private theorem AMUXY.JFA.graphPairing_smul {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (c : ℝ) (u v w : D K) :
    graphPairing K (c • u) v w = c * graphPairing K u v w ∧
    graphPairing K u (c • v) w = c * graphPairing K u v w ∧
    graphPairing K u v (c • w) = c * graphPairing K u v w := by
  have h := hK.collisionForm_smul hγ c
    u.measurable_toL2 v.measurable_toL2 w.measurable_toL2
    (Lp.memLp u.toL2) (Lp.memLp v.toL2) (Lp.memLp w.toL2)
    u.finite_dissipation v.finite_dissipation w.finite_dissipation
  have ha (x : D K) : ((c • x).toL2 : V → ℝ) =ᵐ[volume] c • ⇑x.toL2 :=
    Lp.coeFn_smul c x.toL2
  refine ⟨?_, ?_, ?_⟩
  · exact (collisionForm_ae hK hγ (graphInput (c • u)) (graphInput v) (graphInput w)
      (u.measurable_toL2.const_smul c) v.measurable_toL2 w.measurable_toL2
      (ha u) EventuallyEq.rfl EventuallyEq.rfl).trans h.1
  · exact (collisionForm_ae hK hγ (graphInput u) (graphInput (c • v)) (graphInput w)
      u.measurable_toL2 (v.measurable_toL2.const_smul c) w.measurable_toL2
      EventuallyEq.rfl (ha v) EventuallyEq.rfl).trans h.2.1
  · exact (collisionForm_ae hK hγ (graphInput u) (graphInput v) (graphInput (c • w))
      u.measurable_toL2 v.measurable_toL2 (w.measurable_toL2.const_smul c)
      EventuallyEq.rfl EventuallyEq.rfl (ha w)).trans h.2.2

/-- The collision form is additive in each argument. -/
private theorem AMUXY.JFA.graphPairing_add {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (u v w u' v' w' : D K) :
    graphPairing K (u + u') v w = graphPairing K u v w + graphPairing K u' v w ∧
    graphPairing K u (v + v') w = graphPairing K u v w + graphPairing K u v' w ∧
    graphPairing K u v (w + w') = graphPairing K u v w + graphPairing K u v w' := by
  have hz (x y z : D K) := graphPairing_smul hK hγ 0 x y z
  have h₁ := graphPairing_sub hK hγ (u + u') v w u' v w
  have h₂ := graphPairing_sub hK hγ u (v + v') w u v' w
  have h₃ := graphPairing_sub hK hγ u v (w + w') u v w'
  simp only [zero_smul, zero_mul] at hz
  simp only [add_sub_cancel_right, sub_self, (hz u' v w).2.1, (hz u' v w).2.2,
    add_zero] at h₁
  simp only [add_sub_cancel_right, sub_self, (hz u (v + v') w).1, (hz u v' w).2.2,
    zero_add, add_zero] at h₂
  simp only [add_sub_cancel_right, sub_self, (hz u v (w + w')).1, (hz u v (w + w')).2.1,
    zero_add] at h₃
  exact ⟨eq_add_of_sub_eq h₁, eq_add_of_sub_eq h₂, eq_add_of_sub_eq h₃⟩

/-- The collision form as a multilinear map on the velocity dissipation space. -/
private def AMUXY.JFA.globalCollisionMultilinear {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ D K) ℝ where
  toFun x := graphPairing K (x 0) (x 1) (x 2)
  map_update_add' x i u v := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have h01 : (0 : Fin 3) ≠ 1 := by omega
    have h02 : (0 : Fin 3) ≠ 2 := by omega
    have h12 : (1 : Fin 3) ≠ 2 := by omega
    rcases hi with rfl | rfl | rfl
    · simp only [Function.update_self, Function.update_of_ne h01.symm,
        Function.update_of_ne h02.symm]
      exact (graphPairing_add hK hγ u (x 1) (x 2) v u u).1
    · simp only [Function.update_self, Function.update_of_ne h01, Function.update_of_ne h12.symm]
      exact (graphPairing_add hK hγ (x 0) u (x 2) u v u).2.1
    · simp only [Function.update_self, Function.update_of_ne h02, Function.update_of_ne h12]
      exact (graphPairing_add hK hγ (x 0) (x 1) u u u v).2.2
  map_update_smul' x i c u := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have h01 : (0 : Fin 3) ≠ 1 := by omega
    have h02 : (0 : Fin 3) ≠ 2 := by omega
    have h12 : (1 : Fin 3) ≠ 2 := by omega
    rcases hi with rfl | rfl | rfl
    · simp only [Function.update_self, Function.update_of_ne h01.symm,
        Function.update_of_ne h02.symm]
      exact (graphPairing_smul hK hγ c u (x 1) (x 2)).1
    · simp only [Function.update_self, Function.update_of_ne h01, Function.update_of_ne h12.symm]
      exact (graphPairing_smul hK hγ c (x 0) u (x 2)).2.1
    · simp only [Function.update_self, Function.update_of_ne h02, Function.update_of_ne h12]
      exact (graphPairing_smul hK hγ c (x 0) (x 1) u).2.2

/-- AMUXY JFA 2012, Theorem 1.2. The same collision form bundled as a
continuous trilinear map on the velocity dissipation graph of the evolution. -/
def NonCutoff.IsPowerLawNonCutoff.globalCollisionForm
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ D K) ℝ := by
  let B := collisionForm_graph_bound hK hγ
  let C := B.choose
  have hC := B.choose_spec.2
  refine (globalCollisionMultilinear hK hγ).mkContinuous C (fun x ↦ ?_)
  rw [Fin.prod_univ_three]
  simpa only [globalCollisionMultilinear, MultilinearMap.coe_mk, graphPairing, C, B, mul_assoc]
    using hC (x 0) (x 1) (x 2)

/-- The continuous form evaluates to the same velocity pairing. -/
theorem NonCutoff.IsPowerLawNonCutoff.globalCollisionForm_apply
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (x : Fin 3 → D K) :
    hK.globalCollisionForm hγ x = collisionForm K (x 0).toL2 (x 1).toL2 (x 2).toL2 := rfl

/-- The global collision form agrees with its velocity expression on
measurable representatives of its three graph inputs. -/
theorem NonCutoff.IsPowerLawNonCutoff.globalCollisionForm_eq_of_ae
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (x : Fin 3 → D K) {f : Fin 3 → V → ℝ} (hf : ∀ i, Measurable (f i))
    (he : ∀ i, ((x i).toL2 : V → ℝ) =ᵐ[volume] f i) :
    hK.globalCollisionForm hγ x = collisionForm K (f 0) (f 1) (f 2) := by
  rw [hK.globalCollisionForm_apply]
  exact collisionForm_ae hK hγ (graphInput (x 0)) (graphInput (x 1)) (graphInput (x 2))
    (hf 0) (hf 1) (hf 2) (he 0) (he 1) (he 2)

/-- AMUXY JFA 2012, Theorem 1.2. The bundled form agrees with the weak
collision pairing whenever its three velocity representatives are Schwartz. -/
theorem NonCutoff.IsPowerLawNonCutoff.globalCollisionForm_eq_smoothPairing
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (x : Fin 3 → D K)
    (F : Fin 3 → SchwartzMap V ℝ) (hF : ∀ i, ((x i).toL2 : V → ℝ) =ᵐ[volume] F i) :
    hK.globalCollisionForm hγ x = smoothCollisionPairing K (F 0) (F 1) (F 2) := by
  rw [hK.globalCollisionForm_apply]
  exact (collisionForm_ae hK hγ (graphInput (x 0)) (graphInput (x 1)) (graphInput (x 2))
    (F 0).continuous.measurable (F 1).continuous.measurable (F 2).continuous.measurable
    (hF 0) (hF 1) (hF 2)).trans
      (hK.collisionForm_eq_smoothCollisionPairing (F 0) (F 1) (F 2)
        (hK.tendsto_symmetricPairing_schwartz (F 0) (F 1) (F 2)))

end KineticTheory.Boltzmann
