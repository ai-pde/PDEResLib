import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.RealFiniteFourierRange

/-! # The finite spatial modes used for removal of viscosity -/

open Filter PDEResLib
open scoped Topology

namespace KineticTheory.Boltzmann.AMSY

local notation "Λ" => (Fin 3 → ℤ)

/-- The symmetric finite box of spatial frequencies `{n : ‖n‖_∞ ≤ N}`. -/
noncomputable def spatialModeBox (N : ℕ) : Finset Λ := by
  classical
  exact ((Finset.univ : Finset (Fin 3)).pi (fun _ => Finset.Icc (-(N : ℤ)) (N : ℤ))).image
    (fun f i => f i (Finset.mem_univ i))

theorem mem_spatialModeBox {N : ℕ} {n : Λ} :
    n ∈ spatialModeBox N ↔ ∀ i : Fin 3, -(N : ℤ) ≤ n i ∧ n i ≤ (N : ℤ) := by
  classical
  unfold spatialModeBox
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    exact Finset.mem_Icc.mp (Finset.mem_pi.mp hf i (Finset.mem_univ i))
  · intro h
    exact ⟨fun i _ => n i, Finset.mem_pi.mpr fun i _ => Finset.mem_Icc.mpr (h i), rfl⟩

theorem neg_mem_spatialModeBox {N : ℕ} {n : Λ} (hn : n ∈ spatialModeBox N) :
    -n ∈ spatialModeBox N :=
  mem_spatialModeBox.mpr fun i =>
    ⟨neg_le_neg (mem_spatialModeBox.mp hn i).2,
      by
        change -(n i) ≤ (N : ℤ)
        simpa only [neg_neg] using neg_le_neg (mem_spatialModeBox.mp hn i).1⟩

theorem eventually_mem_spatialModeBox (n : Λ) : ∀ᶠ N : ℕ in atTop, n ∈ spatialModeBox N := by
  let M := ∑ i : Fin 3, (n i).natAbs
  filter_upwards [eventually_ge_atTop M] with N hN
  refine mem_spatialModeBox.2 fun i => ?_
  have hi : (n i).natAbs ≤ N :=
    (Finset.single_le_sum (s := Finset.univ) (f := fun j => (n j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hN
  have hi' : ((n i).natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hi
  rw [Int.natCast_natAbs] at hi'
  exact abs_le.mp hi'

end KineticTheory.Boltzmann.AMSY
