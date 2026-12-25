import PDE.Equations.Elliptic.DivergenceForm.DriftCoercivity
import PDE.FunctionSpaces.SobolevSpace.PoincareInequalityL2

/-!
# Well-posedness of `−Σ∂ᵢ(aᵢⱼ∂ⱼu) + cu = f` on a small ball

For continuous coefficients `aᵢⱼ, c` on `ℝᵈ` with `Σᵢⱼ aᵢⱼ(x)ξᵢξⱼ ≥ θ|ξ|²` (no sign condition on
`c`), the Dirichlet problem `Lu = f` in `B_δ`, `u = 0` on `∂B_δ`, has a unique weak solution
`u ∈ H¹₀(B_δ)` for every `f ∈ L²(B_δ)` once the Euclidean ball `B_δ = {Σ xᵢ² < δ²}` is small
enough (`existsUnique_weakSolution_euclidBall_small`). The mechanism is the **scaled Poincaré
inequality** `‖u‖²_{L²(B_δ)} ≤ (2δ)² ‖Du‖²_{L²(B_δ)}` on `H¹₀(B_δ)` (`poincare_sq_of_subset_slab`,
valid for any set inside the slab `|x₀| ≤ δ`): with `|c| ≤ M` on the unit ball,
`B(u,u) ≥ θ‖Du‖² − M‖u‖² ≥ (θ − 4Mδ²)‖Du‖²`, which is coercive for `4Mδ² < θ`.

Since the library's coefficient bookkeeping (`ParabolicCoeffs.IsBounded`) asks for global bounds,
the continuous coefficients are first **clamped** to the closed unit ball (`clampCoeffs`, indicator
functions); by `parabilinform_congr_on` this does not change the bilinear form on `B_δ ⊆ B̄₁`.
-/

open MeasureTheory Filter ParabolicCoeffs
open scoped InnerProductSpace

namespace Elliptic

variable {d : ℕ+}

/-! ### The Euclidean ball -/

/-- The open Euclidean ball of radius `δ` centred at the origin, `{x | Σᵢ xᵢ² < δ²}`. -/
def euclidBall (d : ℕ+) (δ : ℝ) : Set (Fin d → ℝ) := {x | ∑ i, x i ^ 2 < δ ^ 2}

theorem isOpen_euclidBall (δ : ℝ) : IsOpen (euclidBall d δ) :=
  isOpen_lt (continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2) continuous_const

theorem sq_apply_lt_of_mem_euclidBall {δ : ℝ} {x : Fin d → ℝ} (hx : x ∈ euclidBall d δ)
    (i : Fin d) : x i ^ 2 < δ ^ 2 :=
  lt_of_le_of_lt (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)) hx

theorem abs_apply_lt_of_mem_euclidBall {δ : ℝ} {x : Fin d → ℝ}
    (hx : x ∈ euclidBall d δ) (i : Fin d) : |x i| < |δ| :=
  sq_lt_sq.mp (sq_apply_lt_of_mem_euclidBall hx i)

theorem euclidBall_subset_slab {δ : ℝ} (hδ : 0 ≤ δ) :
    euclidBall d δ ⊆ {x | |x 0| ≤ δ} := fun x hx => by
  have h := abs_apply_lt_of_mem_euclidBall hx 0
  rw [abs_of_nonneg hδ] at h
  exact h.le

theorem euclidBall_subset_closedBall (δ : ℝ) :
    euclidBall d δ ⊆ Metric.closedBall (0 : Fin d → ℝ) |δ| := by
  intro x hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg δ)]
  intro i
  rw [Real.norm_eq_abs]
  exact (abs_apply_lt_of_mem_euclidBall hx i).le

theorem isBounded_euclidBall (δ : ℝ) : Bornology.IsBounded (euclidBall d δ) :=
  Metric.isBounded_closedBall.subset (euclidBall_subset_closedBall δ)

/-! ### Scaled Poincaré inequality -/

variable {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- **Poincaré inequality with explicit constant** for a set inside the slab `|x₀| ≤ R`:
`‖u‖²_{L²} ≤ (2R)² Σₛ ‖∂ₛu‖²_{L²}` for all `u ∈ H¹₀(U)`. -/
theorem poincare_sq_of_subset_slab {R : ℝ} (hR : 0 ≤ R) (hUR : U ⊆ {x | |x 0| ≤ R})
    (u : H1U0 d U hU) :
    ‖WkpU.toLp u.val‖ ^ 2
      ≤ (2 * R) ^ 2 * ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2 := by
  have h1 := Sobolev.norm_toLp_le_of_mem_H1U0 hR hUR u.property
  set F : (Fin 1 → Fin d) → ℝ := fun s => ‖WkpU.derivtoLp u.val 1 (le_refl 1) s‖ ^ 2 with hF
  have h2 : F (fun _ => 0) ≤ ∑ s, F s :=
    Finset.single_le_sum (f := F) (fun s _ => by rw [hF]; exact sq_nonneg _) (Finset.mem_univ _)
  calc ‖WkpU.toLp u.val‖ ^ 2
      ≤ (2 * R * ‖WkpU.derivtoLp u.val 1 le_rfl (fun _ => (0 : Fin d))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (2 * R) ^ 2 * F (fun _ => 0) := by rw [mul_pow]; rfl
    _ ≤ (2 * R) ^ 2 * ∑ s, F s := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

/-! ### Clamping coefficients to a measurable set -/

/-- The coefficients of `P` restricted to `K` (extended by `0` off `K`). -/
noncomputable def clampCoeffs (P : ParabolicCoeffs d) (K : Set (Fin d → ℝ))
    (hK : MeasurableSet K) : ParabolicCoeffs d where
  a i j := K.indicator (P.a i j)
  b i := K.indicator (P.b i)
  c := K.indicator P.c
  aMeasurable i j := (P.aMeasurable i j).indicator hK
  bMeasurable i := (P.bMeasurable i).indicator hK
  cMeasurable := P.cMeasurable.indicator hK

theorem clampCoeffs_isBounded (P : ParabolicCoeffs d) (K : Set (Fin d → ℝ))
    (hK : MeasurableSet K) {M : ℝ} (hM0 : 0 ≤ M)
    (hMa : ∀ i j, ∀ x ∈ K, |P.a i j x| ≤ M) (hMb : ∀ i, ∀ x ∈ K, |P.b i x| ≤ M)
    (hMc : ∀ x ∈ K, |P.c x| ≤ M) : (clampCoeffs P K hK).IsBounded M := by
  refine ⟨fun i j x => ?_, fun i x => ?_, fun x => ?_⟩
  · show |K.indicator (P.a i j) x| ≤ M
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]; exact hMa i j x hx
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact hM0
  · show |K.indicator (P.b i) x| ≤ M
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]; exact hMb i x hx
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact hM0
  · show |K.indicator P.c x| ≤ M
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]; exact hMc x hx
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact hM0

/-- On `U ⊆ K` the clamped form agrees with the original one. -/
theorem parabilinform_clampCoeffs (P : ParabolicCoeffs d) {K : Set (Fin d → ℝ)}
    (hK : MeasurableSet K) (hUK : U ⊆ K) (u v : H1U0 d U hU) :
    parabilinform (clampCoeffs P K hK) u v = parabilinform P u v :=
  parabilinform_congr_on _ _ (fun _ _ _ hx => Set.indicator_of_mem (hUK hx) _)
    (fun _ _ hx => Set.indicator_of_mem (hUK hx) _) (fun _ hx => Set.indicator_of_mem (hUK hx) _)
    u v

/-! ### Small-ball well-posedness -/

set_option maxHeartbeats 800000 in
/-- **Well-posedness on a small ball.** Let `Lu = −Σ∂ᵢ(aᵢⱼ∂ⱼu) + cu` have continuous coefficients
on `ℝᵈ` (no drift), uniformly elliptic with constant `θ > 0` at every point. Then there is `δ > 0`
such that for every `f ∈ L²(B_δ)` the problem `Lu = f` in `B_δ`, `u = 0` on `∂B_δ` has a unique
weak solution `u ∈ H¹₀(B_δ)`, where `B_δ = {Σ xᵢ² < δ²}`. -/
theorem existsUnique_weakSolution_euclidBall_small (P : ParabolicCoeffs d)
    (hcont_a : ∀ i j, Continuous (P.a i j)) (hcont_c : Continuous P.c)
    (hb0 : ∀ i x, P.b i x = 0) {θ : ℝ} (hθ : 0 < θ)
    (hell : ∀ x (ξ : Fin d → ℝ), θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, P.a i j x * ξ i * ξ j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : Lp ℝ 2 (μU d (euclidBall d δ)),
      ∃! u : H1U0 d (euclidBall d δ) (isOpen_euclidBall δ), IsWeakSolution P f u := by
  -- bounds on the closed unit ball
  set K : Set (Fin d → ℝ) := Metric.closedBall 0 1 with hKdef
  have hKc : IsCompact K := isCompact_closedBall 0 1
  have hKm : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  obtain ⟨Ma, hMa⟩ := hKc.exists_bound_of_continuousOn
    (f := fun x => fun i j => P.a i j x)
    (continuous_pi fun i => continuous_pi fun j => hcont_a i j).continuousOn
  obtain ⟨Mc, hMc⟩ := hKc.exists_bound_of_continuousOn hcont_c.continuousOn
  set M : ℝ := |Ma| + |Mc| with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hMa' : ∀ i j, ∀ x ∈ K, |P.a i j x| ≤ M := by
    intro i j x hx
    have h1 := hMa x hx
    have h2 : ‖P.a i j x‖ ≤ ‖fun i j => P.a i j x‖ :=
      (norm_le_pi_norm (fun j => P.a i j x) j).trans (norm_le_pi_norm (fun i j => P.a i j x) i)
    rw [Real.norm_eq_abs] at h2
    have : |Ma| + 0 ≤ M := by rw [hMdef]; linarith [abs_nonneg Mc]
    linarith [le_abs_self Ma]
  have hMc' : ∀ x ∈ K, |P.c x| ≤ M := by
    intro x hx
    have h1 := hMc x hx
    rw [Real.norm_eq_abs] at h1
    linarith [le_abs_self Mc, abs_nonneg Ma]
  -- the radius
  set δ : ℝ := min (1 / 2) (θ / (2 * (M + 1))) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ θ / (2 * (M + 1)) := min_le_right _ _
  have hδ1' : δ ≤ 1 := by linarith
  have hkey : M * (2 * δ) ^ 2 < θ := by
    have hM1 : 0 < M + 1 := by linarith
    have hδθ : δ * (2 * (M + 1)) ≤ θ := by
      rwa [le_div_iff₀ (by positivity)] at hδ2
    have h4 : M * (2 * δ) ^ 2 = 4 * δ * δ * M := by ring
    rw [h4]
    have hfrac : M / (M + 1) < 1 := (div_lt_one hM1).mpr (by linarith)
    have hfrac0 : 0 ≤ M / (M + 1) := div_nonneg hM0 hM1.le
    calc 4 * δ * δ * M = (δ * (2 * (M + 1))) * (2 * δ) * (M / (M + 1)) := by
          field_simp
          ring
        _ ≤ θ * (2 * δ) * (M / (M + 1)) := by gcongr
        _ ≤ θ * 1 * (M / (M + 1)) := by gcongr; linarith
        _ < θ := by
          rw [mul_one]
          calc θ * (M / (M + 1)) < θ * 1 := mul_lt_mul_of_pos_left hfrac hθ
            _ = θ := mul_one θ
  refine ⟨δ, hδ0, fun f => ?_⟩
  have hU : IsOpen (euclidBall d δ) := isOpen_euclidBall δ
  have hUK : euclidBall d δ ⊆ K := (euclidBall_subset_closedBall δ).trans
    (Metric.closedBall_subset_closedBall (by rw [abs_of_nonneg hδ0.le]; exact hδ1'))
  -- the clamped operator
  set P' := clampCoeffs P K hKm with hP'
  have hM' : P'.IsBounded M :=
    clampCoeffs_isBounded P K hKm hM0 hMa'
      (fun i x _ => by rw [hb0 i x, abs_zero]; exact hM0) hMc'
  have hdf : IsDriftFree P' := fun i x => by
    show K.indicator (P.b i) x = 0
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]; exact hb0 i x
    · exact Set.indicator_of_notMem hx _
  have hell' : P'.IsUniformlyParabolic (euclidBall d δ) θ := by
    refine ⟨hθ, ?_⟩
    have hmem : ∀ᵐ x ∂(μU d (euclidBall d δ)), x ∈ euclidBall d δ :=
      ae_restrict_mem hU.measurableSet
    filter_upwards [hmem] with x hx ξ
    have h : ∀ i j, P'.a i j x = P.a i j x := fun i j =>
      Set.indicator_of_mem (hUK hx) (P.a i j)
    simp only [h]
    exact hell x ξ
  have hc' : ∀ᵐ x ∂(μU d (euclidBall d δ)), -M ≤ P'.c x :=
      Filter.Eventually.of_forall fun x => by
    show -M ≤ K.indicator P.c x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]; exact (abs_le.mp (hMc' x hx)).1
    · rw [Set.indicator_of_notMem hx]; linarith
  have hPoin := poincare_sq_of_subset_slab (hU := hU) hδ0.le (euclidBall_subset_slab hδ0.le)
  have hEU := existsUnique_weakSolutionDual_of_potential_ge (hU := hU) P' hM' hdf hell'
    (sq_nonneg (2 * δ)) hPoin hM0 hkey hc' (L2ToHinvCLM f)
  refine (existsUnique_congr fun u => ?_).mp hEU
  rw [isWeakSolutionDual_L2ToHinvCLM]
  unfold IsWeakSolution
  exact forall_congr' fun v => by rw [parabilinform_clampCoeffs P hKm hUK u v]

end Elliptic
