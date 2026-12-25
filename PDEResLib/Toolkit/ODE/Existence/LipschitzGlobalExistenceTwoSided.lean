import PDEResLib.Toolkit.ODE.Existence.LipschitzGlobalExistence

/-!
# Two-sided global existence for globally Lipschitz autonomous fields

Companion to `pde_latex/PDE/Methods/ODEMethods/LipschitzGlobalExistenceTwoSided.tex`.

`ODE.exists_forall_hasDerivAt_of_lipschitzWith`: for a globally Lipschitz field `f` on a Banach
space, the autonomous equation `x' = f x`, `x t₀ = x₀` has a solution on **all of `ℝ`**, with a
genuine (two-sided) derivative at every time.  It is obtained by gluing the forward solution on
`[t₀, ∞)` (`ODE.exists_forall_hasDerivWithinAt_Ici_of_lipschitzWith`) with the time-reversed
forward solution of `y' = -f y` on `(-∞, t₀]`.
-/

open Set Filter Topology
open scoped NNReal

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The negative of a Lipschitz field is Lipschitz with the same constant. -/
theorem lipschitzWith_neg_field {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith K (fun x => -f x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_neg_neg]
  exact hf.dist_le_mul x y

/-- **Global two-sided existence** for a globally Lipschitz autonomous field: `x' = f x`,
`x t₀ = x₀` has a solution defined and differentiable on all of `ℝ`. -/
theorem exists_forall_hasDerivAt_of_lipschitzWith [CompleteSpace E] {f : E → E} {K : ℝ≥0}
    (hf : LipschitzWith K f) (x₀ : E) (t₀ : ℝ) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t, HasDerivAt α (f (α t)) t := by
  obtain ⟨β, hβ0, hβ⟩ := exists_forall_hasDerivWithinAt_Ici_of_lipschitzWith hf x₀ t₀
  obtain ⟨γ, hγ0, hγ⟩ :=
    exists_forall_hasDerivWithinAt_Ici_of_lipschitzWith (lipschitzWith_neg_field hf) x₀ (-t₀)
  set α : ℝ → E := fun t => if t₀ ≤ t then β t else γ (-t) with hα
  have hαβ : ∀ t, t₀ ≤ t → α t = β t := fun t ht => by simp [hα, ht]
  have hαγ : ∀ t, t ≤ t₀ → α t = γ (-t) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [hα, hβ0, hγ0]
    · simp [hα, not_le.mpr hlt]
  refine ⟨α, by simp [hα, hβ0], fun t => ?_⟩
  -- the left piece `t ↦ γ (-t)` solves `x' = f x` on `(-∞, t₀]`
  have hleft : ∀ t, t ≤ t₀ → HasDerivWithinAt (fun s => γ (-s)) (f (γ (-t))) (Iic t₀) t := by
    intro t ht
    have hneg : HasDerivWithinAt (fun s : ℝ => -s) (-1 : ℝ) (Iic t₀) t :=
      (hasDerivAt_neg t).hasDerivWithinAt
    have hmaps : MapsTo (fun s : ℝ => -s) (Iic t₀) (Ici (-t₀)) := fun s hs => by
      simp only [mem_Iic] at hs; simp only [mem_Ici]; linarith
    have hg : HasDerivWithinAt γ (-f (γ (-t))) (Ici (-t₀)) (-t) :=
      hγ (-t) (by simp only [mem_Ici]; linarith)
    have h := hg.scomp t hneg hmaps
    have heq : (-1 : ℝ) • (-f (γ (-t))) = f (γ (-t)) := by simp
    rw [heq] at h
    exact h
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · -- `t < t₀`
    have h := (hleft t hlt.le).hasDerivAt (Iic_mem_nhds hlt)
    have hev : (fun s => γ (-s)) =ᶠ[𝓝 t] α := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact (hαγ s (le_of_lt hs)).symm
    rw [hαγ t hlt.le]
    exact h.congr_of_eventuallyEq hev.symm
  · -- `t = t₀`: glue the one-sided derivatives
    have hR : HasDerivWithinAt α (f (α t)) (Ici t) t := by
      have h := hβ t (mem_Ici.mpr le_rfl)
      rw [← hαβ t le_rfl] at h
      exact h.congr (fun s hs => hαβ s hs) (hαβ t le_rfl)
    have hL : HasDerivWithinAt α (f (α t)) (Iic t) t := by
      have h := hleft t le_rfl
      rw [← hαγ t le_rfl] at h
      exact h.congr (fun s hs => hαγ s hs) (hαγ t le_rfl)
    have h := hL.union hR
    rw [Iic_union_Ici] at h
    exact h.hasDerivAt univ_mem
  · -- `t > t₀`
    have h := (hβ t (le_of_lt hgt)).hasDerivAt (Ici_mem_nhds hgt)
    have hev : β =ᶠ[𝓝 t] α := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact (hαβ s (le_of_lt hs)).symm
    rw [hαβ t hgt.le]
    exact h.congr_of_eventuallyEq hev.symm

end ODE
