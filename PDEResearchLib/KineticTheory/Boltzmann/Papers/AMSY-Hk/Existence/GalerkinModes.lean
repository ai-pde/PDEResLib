import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointFiniteSupport

/-! # The finite spatial modes used for removal of viscosity -/

open Filter PDEResLib
open scoped Topology

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)

/-- The symmetric finite box of spatial frequencies for the Galerkin equation. -/
noncomputable def galerkinModes (N : ℕ) : Finset Λ := by
  classical
  exact ((Finset.univ : Finset (Fin 3)).pi (fun _ => Finset.Icc (-(N : ℤ)) (N : ℤ))).image
    (fun f i => f i (Finset.mem_univ i))

/-- `n` belongs to `galerkinModes N` if and only if for every `i : Fin 3`, `-(N : ℤ)` is bounded
above by `n i` and `n i` is bounded above by `(N : ℤ)`. -/
theorem mem_galerkinModes {N : ℕ} {n : Λ} :
    n ∈ galerkinModes N ↔ ∀ i : Fin 3, -(N : ℤ) ≤ n i ∧ n i ≤ (N : ℤ) := by
  classical
  unfold galerkinModes
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    exact Finset.mem_Icc.mp (Finset.mem_pi.mp hf i (Finset.mem_univ i))
  · intro h
    exact ⟨fun i _ => n i, Finset.mem_pi.mpr fun i _ => Finset.mem_Icc.mpr (h i), rfl⟩

/-- `(0 : Λ)` belongs to `galerkinModes N`. -/
theorem zero_mem_galerkinModes (N : ℕ) : (0 : Λ) ∈ galerkinModes N :=
  mem_galerkinModes.mpr fun _ => ⟨neg_nonpos.mpr (Int.natCast_nonneg _), Int.natCast_nonneg _⟩

/-- If `n ∈ galerkinModes N`, then `-n` belongs to `galerkinModes N`. -/
theorem neg_mem_galerkinModes {N : ℕ} {n : Λ} (hn : n ∈ galerkinModes N) :
    -n ∈ galerkinModes N :=
  mem_galerkinModes.mpr fun i =>
    ⟨neg_le_neg (mem_galerkinModes.mp hn i).2,
      by
        change -(n i) ≤ (N : ℤ)
        simpa only [neg_neg] using neg_le_neg (mem_galerkinModes.mp hn i).1⟩

/-- Eventually along `atTop` in the variable `N : ℕ`, `n` belongs to `galerkinModes N`. -/
theorem eventually_mem_galerkinModes (n : Λ) : ∀ᶠ N : ℕ in atTop, n ∈ galerkinModes N := by
  let M := ∑ i : Fin 3, (n i).natAbs
  filter_upwards [eventually_ge_atTop M] with N hN
  refine mem_galerkinModes.2 fun i => ?_
  have hi : (n i).natAbs ≤ N :=
    (Finset.single_le_sum (s := Finset.univ) (f := fun j => (n j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hN
  have hi' : ((n i).natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hi
  rw [Int.natCast_natAbs] at hi'
  exact abs_le.mp hi'

/-- A positive regularization parameter tending to zero along the same
sequence as the spatial projections. -/
noncomputable def galerkinViscosity (N : ℕ) : ℝ := 1 / (1 + (N : ℝ))

/-- `galerkinViscosity N` is positive. -/
theorem galerkinViscosity_pos (N : ℕ) : 0 < galerkinViscosity N := by
  unfold galerkinViscosity
  positivity

/-- `galerkinViscosity` converges to `0` at infinity. -/
theorem tendsto_galerkinViscosity : Tendsto galerkinViscosity atTop (𝓝 0) := by
  refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun N => ?_
  unfold galerkinViscosity
  rw [add_comm]

end KineticTheory.Boltzmann.AMSY
