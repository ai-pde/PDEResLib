import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Spatial.SpatialTrilinearDerivative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.VelocityTruncation

/-!
# Test linearity of the spatial pairing

The spatial derivative pairing of Proposition 4.3 is defined slicewise, as an integral in `x` of
velocity forms, and then extended to pure `X⁰` tests by a limit. To pass to the limit one needs that
it is linear in the test slot. This file proves linearity at the level of velocity slices and of the
spatial integral.

## Main results

* `velocityDissipation_ext_toL2`: the collision increment vector is determined by the `L²`
  coordinate.
* `ae_velocitySlice_sub`, `ae_velocitySlice_congr_ae`: velocity sections respect differences and
  almost everywhere equality.
* `spatialCollisionPairing_sub_slot`, `spatialCollisionPairing_sub_test`: linearity of the
  integrated form in each slot.
* `IsPowerLawNonCutoff.spatialCollisionDerivativePairing_sub_test`: linearity of the full Leibniz
  pairing in the test.
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "D" => VelocityDissipationSpace

/-- The collision increment vector is determined by the ordinary L² coordinate. -/
theorem AMUXY.JFA.velocityDissipation_ext_toL2 {K : CollisionKernel 3} {u v : D K}
    (h : u.toL2 = v.toL2) : u = v := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  refine Prod.ext h (Lp.ext ?_)
  have hu : ⇑u.val.snd =ᵐ[K.collisionMeasure] velocityCollisionVector u.toL2 := u.property
  have hv : ⇑v.val.snd =ᵐ[K.collisionMeasure] velocityCollisionVector v.toL2 := v.property
  exact hu.trans (h.symm ▸ hv).symm

/-- A difference of phase fields with finite dissipation has finite dissipation. -/
theorem AMUXY.JFA.sliceDissipation_sub_ne_top {K : CollisionKernel 3} {f g : Phase → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfD : sliceDissipation K f ≠ ⊤) (hgD : sliceDissipation K g ≠ ⊤) :
    sliceDissipation K (f - g) ≠ ⊤ := by
  apply (memLp_phaseCollisionVector_iff K (hf.sub hg)).1
  rw [phaseCollisionVector_sub]
  exact ((memLp_phaseCollisionVector_iff K hf).2 hfD).sub
    ((memLp_phaseCollisionVector_iff K hg).2 hgD)

/-- Almost everywhere, velocity sections preserve differences on the phase graph. -/
theorem AMUXY.JFA.ae_velocitySlice_sub {K : CollisionKernel 3} {f g : Phase → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume)
    (hfD : sliceDissipation K f ≠ ⊤) (hgD : sliceDissipation K g ≠ ⊤) :
    ∀ᵐ x ∂(volume : Measure V), velocitySlice K (f - g) x =
      velocitySlice K f x - velocitySlice K g x := by
  have hfg := sliceDissipation_sub_ne_top hf hg hfD hgD
  filter_upwards [ae_velocitySlice_toL2_ae_eq hf₂
    (memLp_sliceCollisionVector_of_sliceDissipation hf hfD),
    ae_velocitySlice_toL2_ae_eq hg₂ (memLp_sliceCollisionVector_of_sliceDissipation hg hgD),
    ae_velocitySlice_toL2_ae_eq (hf₂.sub hg₂)
      (memLp_sliceCollisionVector_of_sliceDissipation (hf.sub hg) hfg)] with x hx hy hxy
  apply velocityDissipation_ext_toL2
  refine Lp.ext (hxy.trans ?_)
  exact (hx.sub hy).symm.trans (Lp.coeFn_sub _ _).symm

/-- Almost-everywhere agreement of phase representatives gives the same
velocity graph sections almost everywhere in position. -/
theorem AMUXY.JFA.ae_velocitySlice_congr_ae {K : CollisionKernel 3} {f g : Phase → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₂ : MemLp f 2 volume)
    (hfD : sliceDissipation K f ≠ ⊤) (hfg : f =ᵐ[volume] g) :
    velocitySlice K f =ᵐ[volume] velocitySlice K g := by
  have hg₂ := hf₂.ae_eq hfg
  have hgD : sliceDissipation K g ≠ ⊤ := by
    rw [sliceDissipation_eq_eLpNorm_sq K hg,
      ← eLpNorm_congr_ae (phaseCollisionVector_congr_ae K hfg),
      ← sliceDissipation_eq_eLpNorm_sq K hf]
    exact hfD
  have hXY : ∀ᵐ x ∂(volume : Measure V),
      (fun v => f (x, v)) =ᵐ[volume] fun v => g (x, v) :=
    Measure.ae_ae_of_ae_prod hfg
  filter_upwards [ae_velocitySlice_toL2_ae_eq hf₂
    (memLp_sliceCollisionVector_of_sliceDissipation hf hfD),
    ae_velocitySlice_toL2_ae_eq hg₂ (memLp_sliceCollisionVector_of_sliceDissipation hg hgD),
    hXY] with x hx hy hxy
  exact velocityDissipation_ext_toL2 (Lp.ext (hx.trans (hxy.trans hy.symm)))

/-- Subtracting two inputs in any slot of the spatial collision pairing
subtracts the corresponding integrable pairings. -/
theorem AMUXY.JFA.spatialCollisionPairing_sub_slot {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (F : Fin 3 → Phase → ℝ) (i : Fin 3) {u v : Phase → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hu₂ : MemLp u 2 volume) (hv₂ : MemLp v 2 volume)
    (huD : sliceDissipation K u ≠ ⊤) (hvD : sliceDissipation K v ≠ ⊤)
    (hI : ∀ w ∈ ({u, v} : Set (Phase → ℝ)),
      let G := Function.update F i w
      Integrable (spatialCollisionIntegrand hK hγ (G 0) (G 1) (G 2)) volume) :
    let P (w : Phase → ℝ) :=
      let G := Function.update F i w
      spatialCollisionPairing hK hγ (G 0) (G 1) (G 2)
    P (u - v) = P u - P v := by
  dsimp only
  unfold spatialCollisionPairing
  rw [← integral_sub (hI u (by simp)) (hI v (by simp))]
  apply integral_congr_ae
  filter_upwards [ae_velocitySlice_sub hu hv hu₂ hv₂ huD hvD] with x hx
  let A (w : Phase → ℝ) (j : Fin 3) := velocitySlice K (Function.update F i w j) x
  have he (w : Phase → ℝ) : A w =
      Function.update (fun j => velocitySlice K (F j) x) i (velocitySlice K w x) := by
    funext j
    by_cases hj : j = i <;> simp [A, hj, Function.update]
  have hA (w : Phase → ℝ) : ![A w 0, A w 1, A w 2] = A w := by
    funext j
    fin_cases j <;> rfl
  let B := (hK.globalCollisionForm hγ).toMultilinearMap
  change B ![A (u - v) 0, A (u - v) 1, A (u - v) 2] =
    B ![A u 0, A u 1, A u 2] - B ![A v 0, A v 1, A v 2]
  rw [hA, hA, hA, he, he, he, hx]
  exact B.map_update_sub
    (fun j => velocitySlice K (F j) x) i (velocitySlice K u x) (velocitySlice K v x)

/-- The spatially integrated form is linear in the test slot wherever the
two pairings on the right are integrable. -/
theorem AMUXY.JFA.spatialCollisionPairing_sub_test {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (f g : Phase → ℝ)
    {h h' : Phase → ℝ} (hh : Measurable h) (hh' : Measurable h')
    (h₂ : MemLp h 2 volume) (h₂' : MemLp h' 2 volume)
    (hD : sliceDissipation K h ≠ ⊤) (hD' : sliceDissipation K h' ≠ ⊤)
    (hi : Integrable (spatialCollisionIntegrand hK hγ f g h) volume)
    (hi' : Integrable (spatialCollisionIntegrand hK hγ f g h') volume) :
    spatialCollisionPairing hK hγ f g (h - h') =
      spatialCollisionPairing hK hγ f g h - spatialCollisionPairing hK hγ f g h' := by
  unfold spatialCollisionPairing
  rw [← integral_sub hi hi']
  apply integral_congr_ae
  filter_upwards [ae_velocitySlice_sub hh hh' h₂ h₂' hD hD'] with x hx
  unfold spatialCollisionIntegrand
  rw [hx]
  let F := velocitySlice K f x
  let G := velocitySlice K g x
  have he (w : D K) : Function.update (![F, G, 0] : Fin 3 → D K) 2 w = ![F, G, w] := by
    funext i
    fin_cases i <;> rfl
  let T := (hK.globalCollisionForm hγ).toMultilinearMap
  change T ![F, G, velocitySlice K h x - velocitySlice K h' x] =
    T ![F, G, velocitySlice K h x] - T ![F, G, velocitySlice K h' x]
  simpa only [he] using T.map_update_sub ![F, G, 0] 2
    (velocitySlice K h x) (velocitySlice K h' x)

/-- Subtracting two tests subtracts their full spatial Leibniz pairings. -/
theorem NonCutoff.IsPowerLawNonCutoff.spatialCollisionDerivativePairing_sub_test
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (f g : SpatialDissipationSpace K N) (a : PhaseDerivativeIndex (derivativeOrders N 0))
    {h h' : Phase → ℝ} (hh : Measurable h) (hh' : Measurable h')
    (h₂ : MemLp h 2 volume) (h₂' : MemLp h' 2 volume)
    (hD : sliceDissipation K h ≠ ⊤) (hD' : sliceDissipation K h' ≠ ⊤) :
    spatialCollisionDerivativePairing hK hγ f g a (h - h') =
      spatialCollisionDerivativePairing hK hγ f g a h -
        spatialCollisionDerivativePairing hK hγ f g a h' := by
  obtain ⟨C, hC, hC'⟩ := hK.exists_spatialCollisionPairing_components_le hsoft hγ
  unfold spatialCollisionDerivativePairing
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  let i : PhaseDerivativeIndex (derivativeOrders N 0) :=
    ⟨b, (derivativeOrders N 0).downward_closed (Finset.mem_Iic.mp hb) a.property⟩
  let j : PhaseDerivativeIndex (derivativeOrders N 0) :=
    ⟨a.val - b, (derivativeOrders N 0).downward_closed (tsub_le_self) a.property⟩
  have he : i.val + j.val = a.val := by
    funext k
    exact Nat.add_sub_of_le (Finset.mem_Iic.mp hb k)
  have horder : (∑ k, (i.val + j.val) k) ≤ N := by rw [he]; exact a.property.1
  let F := spatialComponents f.toEnergy i.val
  let G := spatialComponents g.toEnergy j.val
  have hI {q : Phase → ℝ} (hq : Measurable q) (hq₂ : MemLp q 2 volume)
      (hqD : sliceDissipation K q ≠ ⊤) :
      Integrable (spatialCollisionIntegrand hK hγ F G q) volume := by
    have hfD := ne_top_of_le_ne_top f.finite_dissipation (sliceDissipation_spatialComponents_le f i)
    have hgD := ne_top_of_le_ne_top g.finite_dissipation (sliceDissipation_spatialComponents_le g j)
    refine ⟨aestronglyMeasurable_spatialCollisionIntegrand hK hγ
      (measurable_spatialComponents f.toEnergy i.val) (measurable_spatialComponents g.toEnergy
        j.val)
      hq (memLp_spatialComponents f.toEnergy i) (memLp_spatialComponents g.toEnergy j) hq₂
      hfD hgD hqD, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    have hf' := f.finite_dissipation
    have hg' := g.finite_dissipation
    exact (hC' hN f g i j horder hq hq₂ hqD).trans_lt (by finiteness)
  rw [spatialCollisionPairing_sub_test hK hγ F G hh hh' h₂ h₂' hD hD'
    (hI hh h₂ hD) (hI hh' h₂' hD'), mul_sub]

end KineticTheory.Boltzmann
