import PDEResearchLib.Toolkit.FunctionSpaces.BMO.Basic

/-!
# Helpers for Corollary 4: BMO seminorms of vector-valued functions

* `thm3_seminorm_clm_comp_le` — `‖L ∘ f‖_BMO ≤ 2 ‖L‖ ‖f‖_BMO` for a continuous linear map `L`;
* `thm3_seminorm_sum_le` — `‖∑ₖ fₖ‖_BMO ≤ ∑ₖ ‖fₖ‖_BMO`.
-/

open MeasureTheory

noncomputable section

namespace CaffarelliVasseur2010

open BMO

variable {n : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- `‖L ∘ f‖_BMO ≤ 2 ‖L‖ ‖f‖_BMO` for a continuous linear map `L` and `f` integrable on cubes. -/
theorem thm3_seminorm_clm_comp_le (L : F →L[ℝ] G) {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ∀ c r, 0 < r → IntegrableOn f (cube c r)) :
    seminorm (fun x => L (f x)) ≤ 2 * ‖L‖ₑ * seminorm f := by
  refine seminormOn_le_of_forall fun c r hr _ => ?_
  set m := ⨍ y in cube c r, f y
  calc meanOsc (fun x => L (f x)) (cube c r)
      ≤ 2 * ⨍⁻ x in cube c r, ‖L (f x) - L m‖ₑ ∂volume :=
        meanOsc_le_two_mul (volume_cube_ne_top c r) (L.integrable_comp (hf c r hr)) (L m)
    _ ≤ 2 * ⨍⁻ x in cube c r, ‖L‖ₑ * ‖f x - m‖ₑ ∂volume := by
        gcongr
        refine ae_of_all _ fun x => ?_
        simp only [← map_sub]; exact L.le_opENorm _
    _ = 2 * ‖L‖ₑ * meanOsc f (cube c r) := by
        rw [setLAverage_eq, lintegral_const_mul' _ _ enorm_ne_top, mul_div_assoc, ← mul_assoc,
          meanOsc, setLAverage_eq]
    _ ≤ 2 * ‖L‖ₑ * seminorm f := by gcongr; exact meanOsc_le_seminormOn hr (Set.subset_univ _)

/-- `‖∑ₖ fₖ‖_BMO ≤ ∑ₖ ‖fₖ‖_BMO` for functions integrable on cubes. -/
theorem thm3_seminorm_sum_le {ι : Type*} (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin n) → F}
    (hf : ∀ k ∈ s, ∀ c r, 0 < r → IntegrableOn (f k) (cube c r)) :
    seminorm (fun x => ∑ k ∈ s, f k x) ≤ ∑ k ∈ s, seminorm (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (seminormOn_const (0 : F)).le
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs : ∀ c r, 0 < r → IntegrableOn (fun x => ∑ k ∈ s, f k x) (cube c r) :=
      fun c r hr => integrable_finsetSum _ fun k hk =>
        hf k (Finset.mem_insert_of_mem hk) c r hr
    calc seminorm (fun x => f a x + ∑ k ∈ s, f k x)
        = seminorm (f a + fun x => ∑ k ∈ s, f k x) := rfl
      _ ≤ seminorm (f a) + seminorm (fun x => ∑ k ∈ s, f k x) :=
        seminormOn_add_le (fun c r hr _ => hf a (Finset.mem_insert_self a s) c r hr)
          (fun c r hr _ => hs c r hr)
      _ ≤ _ := by gcongr; exact ih fun k hk => hf k (Finset.mem_insert_of_mem hk)

end CaffarelliVasseur2010
