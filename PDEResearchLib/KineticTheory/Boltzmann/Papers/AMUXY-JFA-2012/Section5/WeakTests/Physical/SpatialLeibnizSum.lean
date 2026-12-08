import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Spatial.SpatialTrilinearDerivative

/-!
# Pascal's identity for the spatial collision Leibniz sum

The spatial Leibniz expansion `∂^α_x Γ(f, g) = ∑_{β≤α} C(α, β) Γ(∂^β_x f, ∂^{α−β}_x g)` uses the
product `C(α, β)` of coordinate binomial coefficients. This file proves the multi-index Pascal rule
that makes the expansion compatible with adding one spatial derivative, which is the inductive step
for the integration by parts in `SpatialCollisionAdjoint`.

## Main results

* `sum_phaseLeibnizCoefficient_add_single`: the Leibniz sum for `α + eᵢ` is obtained from the sum
  for `α` by differentiating each input in turn.
-/

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "I" => Fin 3 ⊕ Fin 3
local notation "C" => phaseLeibnizCoefficient

/-- The Leibniz coefficient `C(α, β)` vanishes unless `β ≤ α`. -/
private theorem phaseLeibnizCoefficient_eq_zero {a b : A} (h : ¬ b ≤ a) : C a b = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, a i < b i := by
    by_contra! hi
    exact h hi
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)

/-- Pascal's rule for multi-indices: `C(α + eᵢ, β) = C(α, β − eᵢ) + C(α, β)`, with the first term
absent when `βᵢ = 0`. -/
private theorem phaseLeibnizCoefficient_add_single (a b : A) (i : I) :
    C (a + Pi.single i 1) b =
      (if b i = 0 then 0 else C a (b - Pi.single i 1)) + C a b := by
  unfold phaseLeibnizCoefficient
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i,
    Fintype.prod_eq_mul_prod_compl i]
  have ha : ∏ j ∈ ({i}ᶜ : Finset I), ((a + Pi.single i 1 : A) j).choose (b j) =
      ∏ j ∈ ({i}ᶜ : Finset I), (a j).choose (b j) :=
    Finset.prod_congr rfl fun j hj => by
      have hji : j ≠ i := by simpa using hj
      simp [hji]
  have hb : ∏ j ∈ ({i}ᶜ : Finset I), (a j).choose ((b - Pi.single i 1 : A) j) =
      ∏ j ∈ ({i}ᶜ : Finset I), (a j).choose (b j) :=
    Finset.prod_congr rfl fun j hj => by
      have hji : j ≠ i := by simpa using hj
      simp [hji]
  rw [ha, hb]
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]
  split_ifs with h
  · simp [h]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [hm, Nat.choose_succ_succ', Nat.succ_sub_one, add_mul]

/-- Reindexing `β ↦ β + eᵢ` in the first half of Pascal's rule. -/
private theorem sum_shift_phaseLeibnizCoefficient (B : A → A → ℝ) (a : A) (i : I) :
    (∑ b ∈ Finset.Iic (a + Pi.single i 1),
      (if b i = 0 then 0 else (C a (b - Pi.single i 1) : ℝ)) *
        B b (a + Pi.single i 1 - b)) =
    ∑ b ∈ Finset.Iic a, (C a b : ℝ) * B (b + Pi.single i 1) (a - b) := by
  let e : A := Pi.single i 1
  rw [show (∑ b ∈ Finset.Iic (a + e),
      (if b i = 0 then 0 else (C a (b - e) : ℝ)) * B b (a + e - b)) =
      ∑ b ∈ (Finset.Iic (a + e)).filter (fun b => b i ≠ 0),
        (C a (b - e) : ℝ) * B b (a + e - b) by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b i = 0 <;> simp [hb]]
  symm
  refine Finset.sum_nbij' (· + e) (· - e) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (add_le_add_left
      (Finset.mem_Iic.mp hb) e), ?_⟩
    simp [e]
  · intro b hb
    obtain ⟨hb, hbi⟩ := Finset.mem_filter.mp hb
    rw [Finset.mem_Iic] at hb ⊢
    intro j
    have h := hb j
    simp only [Pi.sub_apply, Pi.add_apply] at h ⊢
    by_cases hj : j = i
    · subst j
      dsimp only [e] at h ⊢
      simp only [Pi.single_eq_same] at h ⊢
      omega
    · simpa [e, hj] using h
  · intro b _
    exact add_tsub_cancel_right b e
  · intro b hb
    apply tsub_add_cancel_of_le
    intro j
    by_cases hj : j = i
    · subst j
      simpa [e] using Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hb).2
    · simp [e, hj]
  · intro b _
    rw [add_tsub_cancel_right, add_tsub_add_eq_tsub_right]

/-- Incrementing the tested spatial index adds a derivative to each input
in turn, with the two weighted sums recombining by Pascal's rule. -/
theorem sum_phaseLeibnizCoefficient_add_single (B : A → A → ℝ) (a : A) (i : I) :
    (∑ b ∈ Finset.Iic a, (C a b : ℝ) * B (b + Pi.single i 1) (a - b)) +
      (∑ b ∈ Finset.Iic a, (C a b : ℝ) * B b (a - b + Pi.single i 1)) =
    ∑ b ∈ Finset.Iic (a + Pi.single i 1),
      (C (a + Pi.single i 1) b : ℝ) * B b (a + Pi.single i 1 - b) := by
  let e : A := Pi.single i 1
  simp_rw [phaseLeibnizCoefficient_add_single, Nat.cast_add, Nat.cast_ite, Nat.cast_zero,
    add_mul, Finset.sum_add_distrib]
  rw [sum_shift_phaseLeibnizCoefficient]
  refine congrArg (fun x : ℝ => (∑ b ∈ Finset.Iic a, (C a b : ℝ) * B (b + e) (a - b)) + x) ?_
  have hsub : Finset.Iic a ⊆ Finset.Iic (a + e) :=
    fun b hb => Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hb).trans le_self_add)
  rw [← Finset.sum_subset hsub fun b _ hb => by
    rw [phaseLeibnizCoefficient_eq_zero (fun h => hb (Finset.mem_Iic.mpr h)), Nat.cast_zero,
      zero_mul]]
  refine Finset.sum_congr rfl fun b hb => ?_
  have h : a + e - b = a - b + e := by
    funext j
    have hj : b j ≤ a j := Finset.mem_Iic.mp hb j
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  rw [h]

end KineticTheory.Boltzmann.AMUXY.JFA
