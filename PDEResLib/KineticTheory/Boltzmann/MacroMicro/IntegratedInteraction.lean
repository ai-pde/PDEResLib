import PDEResLib.KineticTheory.Boltzmann.MacroMicro.MomentInteractionTime
import PDEResLib.KineticTheory.Boltzmann.MacroMicro.InteractionEnergy

/-! # Integrated macroscopic interaction estimate for a row of moments -/

open Filter MeasureTheory PDEResLib Set TopologicalSpace
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

local notation "L" => Lp ℝ 2 μ

/-- Integrating the macroscopic row estimate replaces the time derivative
by the two endpoint pairings. This uses only weak first spatial derivatives
of the moment and the macroscopic coefficient. -/
theorem integral_momentInteraction_row_energy {I : Type*} [Fintype I]
    {a b t ε : ℝ} (hat : a ≤ t) (htb : t < b) (hε : 0 < ε)
    (v : I → E) (P Q p q DP DQ S F : I → ℝ → L)
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict (Ioo a b)))
    (hq : ∀ i, MemLp (q i) 2 (volume.restrict (Ioo a b)))
    (hDP : ∀ i, MemLp (DP i) 2 (volume.restrict (Ioo a b)))
    (hDQ : ∀ i, MemLp (DQ i) 2 (volume.restrict (Ioo a b)))
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict (Ioo a b)))
    (hP : ∀ i, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, P i y - P i x = ∫ τ in x..y, p i τ)
    (hQ : ∀ i, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, Q i y - Q i x = ∫ τ in x..y, q i τ)
    (hD : ∀ i, ∀ᵐ x ∂volume.restrict (Ioo a b),
      HasWeakLineDeriv μ ⊤ (P i x : E → ℝ) (v i) (DP i x) ∧
        HasWeakLineDeriv μ ⊤ (Q i x : E → ℝ) (v i) (DQ i x))
    (hDa : ∀ i, HasWeakLineDeriv μ ⊤ (Q i a : E → ℝ) (v i) (DQ i a))
    (hDt : ∀ i, HasWeakLineDeriv μ ⊤ (Q i t : E → ℝ) (v i) (DQ i t))
    (heq : ∀ᵐ x ∂volume.restrict (Ioo a b), ∀ i, S i x = F i x - p i x)
    (hcoer : ∀ᵐ x ∂volume.restrict (Ioo a b),
      (∑ i, ‖DQ i x‖ ^ 2) ≤ ∑ i, ⟪S i x, DQ i x⟫) :
    let J (x : ℝ) := ∑ i, ⟪P i x, DQ i x⟫
    J t - J a + (1 / 2 : ℝ) * (∫ x in a..t, ∑ i, ‖DQ i x‖ ^ 2) ≤
      ∫ x in a..t, (1 / 2 : ℝ) * (∑ i, ‖F i x‖ ^ 2) +
        (4 * ε)⁻¹ * (∑ i, ‖DP i x‖ ^ 2) + ε * ∑ i, ‖q i x‖ ^ 2 := by
  intro J
  let ν := volume.restrict (Ioc a t)
  have hν : ν ≤ volume.restrict (Ioo a b) :=
    Measure.restrict_mono (Ioc_subset_Ioo_right htb) le_rfl
  let A (i : I) (x : ℝ) := ⟪p i x, DQ i x⟫ - ⟪DP i x, q i x⟫
  let B (f : I → ℝ → L) (x : ℝ) := ∑ i, ‖f i x‖ ^ 2
  have hBi (f : I → ℝ → L) (hf : ∀ i, MemLp (f i) 2 (volume.restrict (Ioo a b))) :
      Integrable (B f) ν := by
    apply integrable_finsetSum
    intro i _
    have h := (hf i).mono_measure hν
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hInner {f g : ℝ → L} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
      Integrable (fun x => ⟪f x, g x⟫) ν :=
    memLp_one_iff_integrable.mp ((innerSL ℝ : L →L[ℝ] L →L[ℝ] ℝ).memLp_of_bilin 1 hf hg)
  have hA (i : I) : Integrable (A i) ν :=
    (hInner ((hp i).mono_measure hν) ((hDQ i).mono_measure hν)).sub
      (hInner ((hDP i).mono_measure hν) ((hq i).mono_measure hν))
  have hASum : Integrable (fun x => ∑ i, A i x) ν := integrable_finsetSum _ fun i _ => hA i
  have hInt : (∫ x, ∑ i, A i x ∂ν) = J t - J a := by
    rw [integral_finsetSum _ (fun i _ => hA i)]
    unfold J
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := integral_momentInteraction_deriv (μ := μ) (v := v i) le_rfl hat htb
      (hp i) (hq i) (hDP i) (hDQ i) (hP i) (hQ i) (hD i) (hDa i) (hDt i)
    rw [intervalIntegral.integral_of_le hat] at h
    exact h
  have hRow : ∀ᵐ x ∂ν, (∑ i, A i x) + (1 / 2 : ℝ) * B DQ x ≤
      (1 / 2 : ℝ) * B F x + (4 * ε)⁻¹ * B DP x + ε * B q x := by
    filter_upwards [ae_mono hν heq, ae_mono hν hcoer] with x hx hC
    exact macroInteraction_row_energy hε (fun i => DQ i x) (fun i => S i x) (fun i => F i x)
      (fun i => p i x) (fun i => DP i x) (fun i => q i x) hx hC
  have hL := hASum.add ((hBi DQ hDQ).const_mul (1 / 2))
  have hR := (((hBi F hF).const_mul (1 / 2)).add ((hBi DP hDP).const_mul ((4 * ε)⁻¹))).add
    ((hBi q hq).const_mul ε)
  have h := integral_mono_ae hL hR hRow
  change (∫ x, (∑ i, A i x) + (1 / 2 : ℝ) * B DQ x ∂ν) ≤ _ at h
  rw [integral_add hASum ((hBi DQ hDQ).const_mul (1 / 2)), hInt, integral_const_mul] at h
  simp only [intervalIntegral.integral_of_le hat]
  exact h

/-- The interaction row applies to almost-everywhere time representatives.
The continuous primitive is used for the product rule, and the endpoint
at the initial time uses the given initial moment and gradient. -/
theorem ae_integral_momentInteraction_row_energy {I : Type*} [Fintype I]
    {a b ε : ℝ} (hε : 0 < ε)
    (v : I → E) (P Q p q DP DQ S F : I → ℝ → L) (P₀ Q₀ DQ₀ : I → L)
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict (Ioo a b)))
    (hq : ∀ i, MemLp (q i) 2 (volume.restrict (Ioo a b)))
    (hDP : ∀ i, MemLp (DP i) 2 (volume.restrict (Ioo a b)))
    (hDQ : ∀ i, MemLp (DQ i) 2 (volume.restrict (Ioo a b)))
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict (Ioo a b)))
    (hP : ∀ i, ∀ᵐ t ∂volume.restrict (Ioo a b), P i t = P₀ i + ∫ τ in a..t, p i τ)
    (hQ : ∀ i, ∀ᵐ t ∂volume.restrict (Ioo a b), Q i t = Q₀ i + ∫ τ in a..t, q i τ)
    (hD : ∀ i, ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasWeakLineDeriv μ ⊤ (P i t : E → ℝ) (v i) (DP i t) ∧
        HasWeakLineDeriv μ ⊤ (Q i t : E → ℝ) (v i) (DQ i t))
    (hDa : ∀ i, HasWeakLineDeriv μ ⊤ (Q₀ i : E → ℝ) (v i) (DQ₀ i))
    (heq : ∀ᵐ x ∂volume.restrict (Ioo a b), ∀ i, S i x = F i x - p i x)
    (hcoer : ∀ᵐ x ∂volume.restrict (Ioo a b),
      (∑ i, ‖DQ i x‖ ^ 2) ≤ ∑ i, ⟪S i x, DQ i x⟫) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      (∑ i, ⟪P i t, DQ i t⟫) - (∑ i, ⟪P₀ i, DQ₀ i⟫) +
        (1 / 2 : ℝ) * (∫ x in a..t, ∑ i, ‖DQ i x‖ ^ 2) ≤
      ∫ x in a..t, (1 / 2 : ℝ) * (∑ i, ‖F i x‖ ^ 2) +
        (4 * ε)⁻¹ * (∑ i, ‖DP i x‖ ^ 2) + ε * ∑ i, ‖q i x‖ ^ 2 := by
  let P' (i : I) (t : ℝ) := P₀ i + ∫ τ in a..t, p i τ
  let Q' (i : I) (t : ℝ) := Q₀ i + ∫ τ in a..t, q i τ
  let DQ' (i : I) (t : ℝ) := if t = a then DQ₀ i else DQ i t
  have hDQae : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ i, DQ' i t = DQ i t := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht i
    exact if_neg ht.aestronglyMeasurable.ne'
  have hPi {f : ℝ → L} (hf : IntegrableOn f (Ioo a b)) {t : ℝ} (ht : t ∈ Icc a b) :
      IntervalIntegrable f volume a t := by
    have hf' : IntegrableOn f (Icc a b) := by
      rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
      exact hf
    have hsub : uIcc a t ⊆ Icc a b := by
      rw [uIcc_of_le ht.aestronglyMeasurable]
      exact Icc_subset_Icc_right ht.eLpNorm_lt_top
    exact (hf'.mono_set hsub).intervalIntegrable
  have hP' (i : I) (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) :
      P' i t - P' i s = ∫ τ in s..t, p i τ := by
    unfold P'
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
      (hPi ((hp i).integrable one_le_two) ht) (hPi ((hp i).integrable one_le_two) hs)]
  have hQ' (i : I) (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) :
      Q' i t - Q' i s = ∫ τ in s..t, q i τ := by
    unfold Q'
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
      (hPi ((hq i).integrable one_le_two) ht) (hPi ((hq i).integrable one_le_two) hs)]
  have hD' (i : I) : ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasWeakLineDeriv μ ⊤ (P' i t : E → ℝ) (v i) (DP i t) ∧
        HasWeakLineDeriv μ ⊤ (Q' i t : E → ℝ) (v i) (DQ' i t) := by
    filter_upwards [hD i, hP i, hQ i, hDQae] with t ht hPt hQt hq'
    have hp' : P' i t = P i t := hPt.symm
    have hq'' : Q' i t = Q i t := hQt.symm
    rw [hq' i, hp', hq'']
    exact ht
  have hDQ' (i : I) : MemLp (DQ' i) 2 (volume.restrict (Ioo a b)) :=
    (hDQ i).ae_eq (hDQae.mono fun t ht => (ht i).symm)
  have hDa' (i : I) : HasWeakLineDeriv μ ⊤ (Q' i a : E → ℝ) (v i) (DQ' i a) := by
    simpa only [Q', DQ', intervalIntegral.integral_same, add_zero, if_true] using hDa i
  have hC' : ∀ᵐ x ∂volume.restrict (Ioo a b), (∑ i, ‖DQ' i x‖ ^ 2) ≤ ∑ i, ⟪S i x, DQ' i x⟫ := by
    filter_upwards [hDQae, hcoer] with t ht hc
    simp only [ht, hc]
  filter_upwards [ae_all_iff.mpr hD', ae_all_iff.mpr hP, hDQae,
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht hPt hDt htI
  have h := integral_momentInteraction_row_energy htI.1.le htI.2 hε v P' Q' p q DP DQ' S F
    hp hq hDP hDQ' hF hP' hQ' hD' hDa' (fun i => (ht i).eLpNorm_lt_top) heq hC'
  have hI : (∫ x in a..t, ∑ i, ‖DQ' i x‖ ^ 2) = ∫ x in a..t, ∑ i, ‖DQ i x‖ ^ 2 := by
    simp only [intervalIntegral.integral_of_le htI.1.le]
    apply integral_congr_ae
    have hsub : volume.restrict (Ioc a t) ≤ volume.restrict (Ioo a b) :=
      Measure.restrict_mono (Ioc_subset_Ioo_right htI.2) le_rfl
    filter_upwards [ae_mono hsub hDQae] with x hx
    simp only [hx]
  have hT : (∑ i, ⟪P' i t, DQ' i t⟫) = ∑ i, ⟪P i t, DQ i t⟫ :=
    Finset.sum_congr rfl fun i _ => congrArg₂ (fun f g : L => ⟪f, g⟫) (hPt i).symm (hDt i)
  have h₀ : (∑ i, ⟪P' i a, DQ' i a⟫) = ∑ i, ⟪P₀ i, DQ₀ i⟫ := by
    simp only [P', DQ', intervalIntegral.integral_same, add_zero, if_true]
  simpa only [hI, hT, h₀] using h

end KineticTheory.Boltzmann
