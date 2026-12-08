import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.LocalExistence
import Mathlib.MeasureTheory.Function.Floor

/-!
# A single measurable field for all finite solution horizons

The physical weak equation is stated for a function `g(t, x, v)` jointly measurable in all
variables. The global solution of Theorem 1.4 is constructed on every finite interval; this file
chooses one jointly measurable representative of its order-zero field valid on all intervals
`(0, S)` at once: at time `t` it uses the representative chosen on `(0, ⌈t⌉ + 1)`.

## Main results

* `exists_globalSpatialJointRepresentative`: the common representative.
-/

open Filter MeasureTheory PDEResLib Set

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))

/-- A locally square-integrable spatial graph field has one jointly
measurable representative on all positive time intervals. -/
theorem exists_globalSpatialJointRepresentative {K : CollisionKernel 3} {N : ℕ}
    {u : ℝ → W K N} (hu : ∀ T > 0, MemLp u 2 (volume.restrict (Ioo 0 T))) :
    ∃ g : ℝ × Phase → ℝ, Measurable g ∧
      ∀ T > 0, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (u t).toEnergy.representative =ᵐ[volume] fun z => g (t, z) := by
  classical
  have hLocal (n : ℕ) := exists_spatialJointRepresentative (hu ((n : ℝ) + 1) (by positivity))
  choose g hg hRep using hLocal
  let G (z : ℝ × Phase) := g ⌈z.1⌉₊ z
  have hG : Measurable G := by
    intro s hs
    have he : G ⁻¹' s = ⋃ n : ℕ, (fun z : ℝ × Phase => ⌈z.1⌉₊) ⁻¹' {n} ∩ g n ⁻¹' s := by
      ext z
      simp [G]
    rw [he]
    exact MeasurableSet.iUnion fun n => ((Nat.measurable_ceil.comp measurable_fst)
      (measurableSet_singleton n)).inter (hg n hs)
  refine ⟨G, hG, fun T _ => ?_⟩
  let S (n : ℕ) := Ioo 0 T ∩ {t : ℝ | ⌈t⌉₊ = n}
  have hCover : (⋃ n, S n) = Ioo 0 T := by
    ext t
    simp [S]
  rw [← hCover, ae_restrict_iUnion_iff]
  intro n
  have hSub : S n ⊆ Ioo 0 ((n : ℝ) + 1) := by
    intro t ht
    have hn : ⌈t⌉₊ = n := ht.2
    have hle : t ≤ n := by rw [← hn]; exact Nat.le_ceil t
    exact ⟨ht.1.1, by linarith⟩
  have hS : MeasurableSet (S n) := measurableSet_Ioo.inter (Nat.measurable_ceil
    (measurableSet_singleton n))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub (hRep n),
    ae_restrict_mem (μ := (volume : Measure ℝ)) hS] with t ht htn
  have hn : ⌈t⌉₊ = n := htn.2
  simpa only [G, hn] using ht

end KineticTheory.Boltzmann.AMUXY.JFA
