import Mathlib.Geometry.Manifold.PartitionOfUnity
open MeasureTheory
open ENNReal


/-! ## Compactly supported smooth test functions -/


/-! ## Locally Lp function spaces -/

/-- Lebesgue measure restricted to the spatial set `U`. -/
noncomputable def μU (d : ℕ+) (U : Set (Fin d → ℝ)) : Measure (Fin d → ℝ) :=
  volume.restrict U

/-- Functions locally in `Lᵖ` on an open set `U ⊆ ℝᵈ`: those lying in `Lᵖ(C)` for every
    compact `C ⊆ U`. -/
noncomputable def Lp_locU (d : ℕ+) (p : ℝ≥0∞) (U : Set (Fin d → ℝ)) :
    Submodule ℝ ((Fin d → ℝ) →ₘ[μU d U] ℝ) where
  carrier := {f | ∀ (C : Set (Fin d → ℝ)), IsCompact C → C ⊆ U → MemLp f p (volume.restrict C)}

  zero_mem' _C _hC hCU :=
    (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
      AEEqFun.coeFn_zero)).2 MemLp.zero

  add_mem' hf hg C hC hCU :=
    (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
      (AEEqFun.coeFn_add _ _))).2 (MemLp.add (hf C hC hCU) (hg C hC hCU))

  smul_mem' a f hf C hC hCU :=
    (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
      (AEEqFun.coeFn_smul a f))).2 (MemLp.const_smul (hf C hC hCU) a)


/-- Functions locally in `Lᵖ` on all of `ℝᵈ`, as the special case `U = Set.univ`. -/
noncomputable abbrev Lp_loc (d : ℕ+) (p : ℝ≥0∞) : Submodule ℝ ((Fin d → ℝ) →ₘ[volume.restrict Set.univ] ℝ) :=
  Lp_locU d p Set.univ


/-- Membership in `Lp_loc` unfolds to: `MemLp f p (volume.restrict C)` for every compact `C`. -/
@[simp]
lemma mem_Lp_loc_iff {d : ℕ+} {p : ℝ≥0∞} {f : (Fin d → ℝ) →ₘ[μU d Set.univ] ℝ} :
    f ∈ Lp_loc d p ↔ ∀ C : Set (Fin d → ℝ), IsCompact C → MemLp f p (volume.restrict C) := by
  simp only [Lp_loc, Lp_locU]
  constructor
  · intro h C hC; exact h C hC (Set.subset_univ _)
  · intro h C hC _; exact h C hC


/-! ## Local integrability -/
