import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Harnack

/-!
# The strong maximum principle

A weak subsolution of `−∇·(A ∇u) + b·∇u ≤ 0` in a connected open set that reaches its essential
supremum at an interior point is constant. The coefficients are only bounded and measurable.

## Main results

* `IsWeakSubsolution.ae_eq_of_ae_le`: the **strong maximum principle**.
* `IsWeakSupersolution.ae_eq_of_ae_ge`: the strong minimum principle for supersolutions.

## Implementation notes

"The value `M` is reached at `x₀`" means that `{u > m}` has positive measure in every ball around
`x₀`, for every `m < M`. The weak Harnack inequality for `M − u` shows that the set of these points
is open, and it is closed in `Ω`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Section 8.7.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ+} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
  {lam Lam B M : ℝ}

/-- A nonnegative supersolution whose essential infimum near `x` is zero vanishes near `x`. -/
private theorem ae_eq_zero_of_frequently_lt (hu : IsWeakSupersolution Ω A b 0 0 u)
    (hA : IsEllipticCoeff Ω lam Lam A) (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B)
    {x : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) (hΩ : ball x R ⊆ Ω)
    (hu0 : ∀ᵐ y ∂volume.restrict (ball x R), 0 ≤ u y)
    (hx : ∀ η, 0 < η → ∃ᵐ y ∂volume.restrict (ball x (1 / 2 * R)), u y < η) :
    ∀ᵐ y ∂volume.restrict (ball x (1 / 2 * R)), u y = 0 := by
  obtain ⟨ε, C, hε, -, hC, h⟩ := exists_weakHarnack_of_isWeakSupersolution d hA.lam_pos Lam
    (max B 0 * R) (σ := 1 / 2) (by norm_num) (by norm_num)
  have hw := h Ω A b u (max B 0) hu hA hb (hB.mono fun y hy ↦ hy.trans (le_max_left _ _))
    (le_max_right _ _) x R hR hΩ le_rfl hu0
  have hR2 : 0 < 1 / 2 * R := by positivity
  have hsub : ball x (1 / 2 * R) ⊆ ball x R := ball_subset_ball (by linarith)
  have hum : AEMeasurable u (volume.restrict (ball x (1 / 2 * R))) :=
    (hu.1.memLp.aestronglyMeasurable.aemeasurable).mono_measure
      (Measure.restrict_mono (hsub.trans hΩ) le_rfl)
  set I := (⨍⁻ y' in ball x (1 / 2 * R), ENNReal.ofReal (u y' ^ ε) ∂volume) ^ (1 / ε) with hI
  have hI0 : I = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_) zero_le
    obtain ⟨y, hy, hyI⟩ := ((hx (η / C) (by positivity)).and_eventually hw).exists
    rw [zero_add]
    refine hyI.trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    calc C * u y ≤ C * (η / C) := by gcongr
      _ = η := by field_simp
  have hint : ∫⁻ y' in ball x (1 / 2 * R), ENNReal.ofReal (u y' ^ ε) = 0 := by
    rw [hI, ENNReal.rpow_eq_zero_iff, setLAverage_eq] at hI0
    rcases hI0 with ⟨h0, -⟩ | ⟨-, h0⟩
    · exact (ENNReal.div_eq_zero_iff.1 h0).resolve_right measure_ball_lt_top.ne
    · exact absurd h0 (by have := one_div_pos.2 hε; linarith)
  rw [lintegral_eq_zero_iff' (hum.pow_const ε).ennreal_ofReal] at hint
  filter_upwards [hint, ae_restrict_of_ae_restrict_of_subset hsub hu0] with y hy hy0
  by_contra hne
  have h1 : 0 < u y ^ ε := Real.rpow_pos_of_pos (lt_of_le_of_ne hy0 (Ne.symm hne)) ε
  exact (ENNReal.ofReal_pos.2 h1).ne' hy

/-- **The strong minimum principle**: a supersolution of `−∇·(A ∇u) + b·∇u ≥ 0` in a connected open
set `Ω` with `u ≥ M`, such that `M` is the essential infimum of `u` near some point of `Ω`, is
equal to `M` almost everywhere. -/
theorem IsWeakSupersolution.ae_eq_of_ae_ge (hu : IsWeakSupersolution Ω A b 0 0 u)
    (hA : IsEllipticCoeff Ω lam Lam A) (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B)
    (hΩ : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hM : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), M ≤ u x)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Ω)
    (h : ∀ r, 0 < r → ∀ m, M < m → ∃ᵐ y ∂volume.restrict (ball x₀ r), u y < m) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), u x = M := by
  -- the points near which `M` is the essential infimum
  set T : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ r, 0 < r → ∀ m, M < m → ∃ᵐ y ∂volume.restrict (ball x r), u y < m} with hT
  -- the points near which `u = M`
  set S : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∃ r, 0 < r ∧ ∀ᵐ y ∂volume.restrict (ball x r), u y = M} with hS
  have hTS : ∀ x ∈ Ω, x ∈ T → x ∈ S := by
    intro x hxΩ hxT
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
    have hU : (⟨ball x R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤ Ω := hRΩ
    have hv := (hu.mono hU).sub_const (c := M) measure_ball_lt_top.ne
    refine ⟨1 / 2 * R, by positivity, ?_⟩
    refine (ae_eq_zero_of_frequently_lt hv (hA.mono hU)
      (hb.mono_measure (Measure.restrict_mono hU le_rfl))
      (ae_restrict_of_ae_restrict_of_subset hU hB) hR subset_rfl
      ((ae_restrict_of_ae_restrict_of_subset hRΩ hM).mono fun y hy ↦ sub_nonneg.2 hy)
      fun η hη ↦ ?_).mono fun y hy ↦ sub_eq_zero.1 hy
    exact (hxT _ (by positivity) (M + η) (by linarith)).mono fun y hy ↦ by linarith
  have hSo : IsOpen S := by
    refine Metric.isOpen_iff.2 fun x ⟨r, hr, hx⟩ ↦ ⟨r, hr, fun z hz ↦ ?_⟩
    refine ⟨r - dist z x, sub_pos.2 hz, ae_restrict_of_ae_restrict_of_subset ?_ hx⟩
    exact ball_subset_ball' (by linarith)
  have hTo : IsOpen Tᶜ := by
    refine Metric.isOpen_iff.2 fun x hx ↦ ?_
    simp only [hT, mem_compl_iff, mem_ofPred_eq, not_forall, not_frequently] at hx
    obtain ⟨r, hr, m, hm, hx⟩ := hx
    refine ⟨r, hr, fun z hz hzT ↦ ?_⟩
    have hsub : ball z (r - dist z x) ⊆ ball x r := ball_subset_ball' (by linarith)
    exact hzT _ (sub_pos.2 hz) m hm (ae_restrict_of_ae_restrict_of_subset hsub hx)
  have hΩS : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ S := by
    refine hΩ.subset_left_of_subset_union hSo hTo ?_ (fun x hx ↦ ?_) ⟨x₀, hx₀, hTS x₀ hx₀ h⟩
    · refine Set.disjoint_left.2 fun x ⟨r, hr, hx⟩ hxT ↦ hxT fun ρ hρ m hm ↦ ?_
      intro hall
      have hmin : 0 < min r ρ := lt_min hr hρ
      have h1 := ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_left r ρ)) hx
      have h2 := ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_right r ρ)) hall
      have : NeBot (ae (volume.restrict (ball x (min r ρ)))) :=
        ae_restrict_neBot.2 (measure_ball_pos _ _ hmin).ne'
      obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
      exact hy2 (hy1.trans_lt hm)
    · by_cases hxT : x ∈ T
      · exact .inl (hTS x hx hxT)
      · exact .inr hxT
  exact ae_restrict_of_forall_ball Ω.isOpen.measurableSet hΩS

/-- **The strong maximum principle**: a subsolution of `−∇·(A ∇u) + b·∇u ≤ 0` in a connected open
set `Ω` with `u ≤ M`, such that `M` is the essential supremum of `u` near some point of `Ω`, is
equal to `M` almost everywhere. -/
theorem IsWeakSubsolution.ae_eq_of_ae_le (hu : IsWeakSubsolution Ω A b 0 0 u)
    (hA : IsEllipticCoeff Ω lam Lam A) (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B)
    (hΩ : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hM : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), u x ≤ M)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Ω)
    (h : ∀ r, 0 < r → ∀ m, m < M → ∃ᵐ y ∂volume.restrict (ball x₀ r), m < u y) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), u x = M := by
  have hneg : IsWeakSupersolution Ω A b 0 0 (-u) := by simpa using hu.neg
  refine (hneg.ae_eq_of_ae_ge (M := -M) hA hb hB hΩ (hM.mono fun y hy ↦ neg_le_neg hy) hx₀
    fun r hr m hm ↦ ?_).mono fun y hy ↦ neg_injective hy
  exact (h r hr (-m) (by linarith)).mono fun y hy ↦ by
    simp only [Pi.neg_apply]
    linarith

end EllipticRegularity
