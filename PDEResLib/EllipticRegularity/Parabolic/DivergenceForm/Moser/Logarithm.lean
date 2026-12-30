import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Energy
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Moser.Composition

/-!
# The logarithmic estimate for parabolic equations

If `H` is convex and nondecreasing with `H'' ≥ (H')²`, then `v = H ∘ u` satisfies
`∂ₜv − ∇·(A ∇v) + b·∇v + ⟪A ∇v, ∇v⟫ ≤ 0` for every subsolution `u`. The gradient of `v` is
controlled without any norm of `v` on the right side. The main example is `H(s) = −log(−s)`, applied
to `s = −u` for a positive supersolution `u`.

## Main results

* `IsWeakSubsolution.exists_forall_log_energy_le`: the estimate
  `∫ η² v(t₂) + (lam/2) ∫∫ η² |∇v|² ≤ ∫ η² v(t₁) + ∫∫ (C₁ |∇η|² + C₂ η²)` between two times.

## References

* J. Moser, *A Harnack inequality for parabolic differential equations*, Communications on Pure and
  Applied Mathematics 17 (1964), 101–134.
-/

open MeasureTheory TopologicalSpace Set
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {T₀ T₁ lam Lam B : ℝ} {Ω : Opens E}
  {A : ℝ × E → E →L[ℝ] E} {b : ℝ × E → E} {u : ℝ × E → ℝ} {Du : ℝ × E → E →L[ℝ] ℝ}
  {G g g' H : ℝ → ℝ} {a N : ℝ} {η : E → ℝ}

/-- The pointwise lower bound of the tested equation. -/
private theorem ae_log_tested_ge (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b)
    (haN : a ≤ N) (hg0 : ∀ t ∈ Icc a N, 0 ≤ g t) (hga : g a = 0)
    (hgg : ∀ t ∈ Icc a N, g t ^ 2 ≤ g' t)
    (huN : ∀ᵐ z ∂volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E)), u z ≤ N)
    (hη : ContDiff ℝ ∞ η) (hη0 : ∀ x, 0 ≤ η x) :
    ∀ᵐ z ∂volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E)),
      lam / 2 * (η z.2 ^ 2 * ‖g (clampTo a N (u z)) • Du z‖ ^ 2) -
        (4 * Lam ^ 2 / lam * ‖fderiv ℝ η z.2‖ ^ 2 + B ^ 2 / lam * η z.2 ^ 2) ≤
      (η z.2 ^ 2 • (g' (clampTo a N (u z)) • {z | a < u z ∧ u z ≤ N}.indicator Du z) +
        g (clampTo a N (u z)) • fderiv ℝ (fun x ↦ η x ^ 2) z.2) (A z (gradOf (Du z))) +
        Du z (b z) * (η z.2 ^ 2 * g (clampTo a N (u z))) := by
  have hDψ (x : E) : fderiv ℝ (fun x ↦ η x ^ 2) x = (2 * η x) • fderiv ℝ η x := by
    simpa using fderiv_fun_pow 2 (hη.differentiable (by simp) x)
  filter_upwards [hA.lower, hA.upper, hA.drift_le, huN] with z hl hU hBz hz
  have hlam := hA.lam_pos
  rw [hDψ]
  by_cases hza : a < u z
  · have hmem : u z ∈ Icc a N := ⟨hza.le, hz⟩
    have hDz : {z | a < u z ∧ u z ≤ N}.indicator Du z = Du z :=
      indicator_of_mem (show z ∈ {z | a < u z ∧ u z ≤ N} from ⟨hza, hz⟩) _
    rw [hDz, clampTo_of_mem hmem]
    set γ := g (u z)
    have hγ : 0 ≤ γ := hg0 _ hmem
    set X := gradOf (Du z)
    have hn : ‖γ • Du z‖ = γ * ‖X‖ := by rw [norm_smul, Real.norm_of_nonneg hγ, norm_gradOf]
    have hP0 : lam * ‖X‖ ^ 2 ≤ Du z (A z X) := by
      rw [← inner_gradOf, real_inner_comm]
      exact hl X
    have hP : lam * (γ * ‖X‖) ^ 2 ≤ g' (u z) * Du z (A z X) := by
      calc lam * (γ * ‖X‖) ^ 2 = γ ^ 2 * (lam * ‖X‖ ^ 2) := by ring
        _ ≤ g' (u z) * Du z (A z X) :=
            mul_le_mul (hgg _ hmem) hP0 (by positivity) ((sq_nonneg _).trans (hgg _ hmem))
    have hQ : -(‖fderiv ℝ η z.2‖ * (Lam * (γ * ‖X‖))) ≤ γ * fderiv ℝ η z.2 (A z X) := by
      have h1 : -(‖fderiv ℝ η z.2‖ * (Lam * ‖X‖)) ≤ fderiv ℝ η z.2 (A z X) :=
        (abs_le.1 (((fderiv ℝ η z.2).le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((A z).le_of_opNorm_le hU X) (norm_nonneg _)))).1
      calc -(‖fderiv ℝ η z.2‖ * (Lam * (γ * ‖X‖))) =
            γ * -(‖fderiv ℝ η z.2‖ * (Lam * ‖X‖)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hγ
    have hR : -(γ * ‖X‖ * B) ≤ γ * Du z (b z) := by
      have h1 : -(‖X‖ * B) ≤ Du z (b z) := by
        rw [norm_gradOf]
        exact (abs_le.1 (((Du z).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hBz (norm_nonneg _)))).1
      calc -(γ * ‖X‖ * B) = γ * -(‖X‖ * B) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hγ
    have h2 := young_absorb hlam (hη0 z.2) zero_le_one hP hQ hR
    rw [hn]
    simp only [add_apply, smul_apply, smul_eq_mul, one_pow, mul_one, one_mul] at h2 ⊢
    linarith
  · have hc : clampTo a N (u z) = a := by
      rw [clampTo, max_eq_right (not_lt.1 hza), min_eq_left haN]
    have hDz : {z | a < u z ∧ u z ≤ N}.indicator Du z = 0 :=
      indicator_of_notMem (fun h : z ∈ {z | a < u z ∧ u z ≤ N} ↦ hza h.1) _
    rw [hDz, hc, hga]
    have h1 : 0 ≤ 4 * Lam ^ 2 / lam * ‖fderiv ℝ η z.2‖ ^ 2 + B ^ 2 / lam * η z.2 ^ 2 := by
      positivity
    simp only [smul_zero, zero_smul, add_zero, zero_apply, norm_zero, mul_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub]
    linarith

/-- The two integrands of the logarithmic estimate are integrable. -/
private theorem log_energy_integrable {v : ℝ × E → ℝ} {Dv : ℝ × E → E →L[ℝ] ℝ}
    (hv : MemL2H1 T₀ T₁ Ω v Dv) (hQ : volume (timeCylinder T₀ T₁ Ω : Set (ℝ × E)) ≠ ⊤)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (c₀ c₁ c₂ : ℝ) :
    Integrable (fun z : ℝ × E ↦ c₀ * (η z.2 ^ 2 * ‖Dv z‖ ^ 2))
      (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) ∧
    Integrable (fun z : ℝ × E ↦ c₁ * ‖fderiv ℝ η z.2‖ ^ 2 + c₂ * η z.2 ^ 2)
      (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) := by
  have hfin : IsFiniteMeasure (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) :=
    isFiniteMeasure_restrict.2 hQ
  have hηD : Continuous fun x ↦ ‖fderiv ℝ η x‖ := (hη.continuous_fderiv (by simp)).norm
  have hc : Continuous fun x ↦ c₁ * ‖fderiv ℝ η x‖ ^ 2 + c₂ * η x ^ 2 :=
    ((hηD.pow 2).const_mul _).add ((hη.continuous.pow 2).const_mul _)
  have hcc : HasCompactSupport fun x ↦ c₁ * ‖fderiv ℝ η x‖ ^ 2 + c₂ * η x ^ 2 := by
    refine HasCompactSupport.intro hηc.isCompact fun x hx ↦ ?_
    have h1 : fderiv ℝ η x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      hx (tsupport_fderiv_subset ℝ h)
    simp [h1, image_eq_zero_of_notMem_tsupport hx]
  have hη2 : Continuous fun x ↦ η x ^ 2 := hη.continuous.pow 2
  have hη2c : HasCompactSupport fun x ↦ η x ^ 2 := hηc.comp_left (g := fun y ↦ y ^ 2) (by simp)
  obtain ⟨M, hM⟩ := hη2c.exists_bound_of_continuous hη2
  obtain ⟨M', hM'⟩ := hcc.exists_bound_of_continuous hc
  exact ⟨Integrable.const_mul (Integrable.bdd_mul hv.memLp_deriv.norm.integrable_sq (hη2.comp
    continuous_snd).aestronglyMeasurable (.of_forall fun z ↦ hM z.2)) c₀,
    Integrable.of_bound (hc.comp continuous_snd).aestronglyMeasurable M'
      (.of_forall fun z ↦ hM' z.2)⟩

/-- **The logarithmic estimate**: let `G` be convex and nondecreasing on `[a, N]` with
`G' = g`, `g' = G''`, `g² ≤ g'` and `g(a) = 0`, let `H` be its affine extension, and let `u ≤ N` be
a subsolution. Then `v = H ∘ u`, with `∇v = g(κ(u)) ∇u`, satisfies
`∫ η² v(t₂) + (lam/2) ∫∫ η² |∇v|² ≤ ∫ η² v(t₁) + ∫∫ (4 Lam²/lam |∇η|² + B²/lam η²)` for almost all
pairs of times `t₁ ≤ t₂`. -/
theorem IsWeakSubsolution.exists_forall_log_energy_le
    (h : IsWeakSubsolution T₀ T₁ Ω A b 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b)
    (hQ : volume (timeCylinder T₀ T₁ Ω : Set (ℝ × E)) ≠ ⊤) (haN : a ≤ N)
    (hH : IsConvexExtension G g a N H) (hg : ∀ t ∈ Icc a N, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc a N)) (hg0 : ∀ t ∈ Icc a N, 0 ≤ g t) (hga : g a = 0)
    (hgg : ∀ t ∈ Icc a N, g t ^ 2 ≤ g' t)
    (huN : ∀ᵐ z ∂volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E)), u z ≤ N)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω)
    (hη0 : ∀ x, 0 ≤ η x) :
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → (∫ x in Ω, η x ^ 2 * H (u (t₂, x))) +
        ∫ z in Ioc t₁ t₂ ×ˢ (Ω : Set E),
          lam / 2 * (η z.2 ^ 2 * ‖g (clampTo a N (u z)) • Du z‖ ^ 2) ≤
        (∫ x in Ω, η x ^ 2 * H (u (t₁, x))) + ∫ z in Ioc t₁ t₂ ×ˢ (Ω : Set E),
          (4 * Lam ^ 2 / lam * ‖fderiv ℝ η z.2‖ ^ 2 + B ^ 2 / lam * η z.2 ^ 2) := by
  have hfin : IsFiniteMeasure (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) :=
    isFiniteMeasure_restrict.2 hQ
  have hgc : ContinuousOn g (Icc a N) := fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  have hg'0 : ∀ t ∈ Icc a N, 0 ≤ g' t := fun t ht ↦ (sq_nonneg _).trans (hgg t ht)
  have hw := h.1.comp_clampTo hQ haN hg hg'
  have hv := h.1.comp_isConvexExtension hQ haN hH hgc
  have hs : Function.support (fun x ↦ η x ^ 2) ⊆ Function.support η := fun x hx hx0 ↦
    hx (by simp [hx0])
  obtain ⟨hK, S, hS, hST, hle⟩ := exists_forall_slice_le (H := H)
    (P := fun z ↦ Du z (b z)) (R := fun z ↦ A z (gradOf (Du z))) (ζ := fun x ↦ η x ^ 2)
    h.1.memLp (h.1.memLp_drift hA) (h.1.memLp_flux hA) h.integral_tested_le hw
    (fun z ↦ hg0 _ (clampTo_mem haN _)) (fun z y ↦ hH.add_mul_sub_le haN hg hg'0 (u z) y)
    (memLp_one_iff_integrable.1 (hv.memLp.mono_exponent one_le_two)) (hη.pow 2) (hηc.mono hs)
    ((closure_mono hs).trans hηΩ) fun x ↦ sq_nonneg _
  obtain ⟨i1, i2⟩ := log_energy_integrable hv hQ hη hηc (lam / 2) (4 * Lam ^ 2 / lam)
    (B ^ 2 / lam)
  refine ⟨S, hS, hST, fun t₁ h1 t₂ h2 h12 ↦ ?_⟩
  have hsub : Ioc t₁ t₂ ×ˢ (Ω : Set E) ⊆ timeCylinder T₀ T₁ Ω := prod_mono (fun t ht ↦
    ⟨(hST h1).1.trans ht.1, ht.2.trans_lt (hST h2).2⟩) Subset.rfl
  have h3 := hle t₁ h1 t₂ h2 h12
  have hm := Measure.restrict_mono hsub (le_refl (volume : Measure (ℝ × E)))
  have h4 := integral_mono_ae ((i1.mono_measure hm).sub (i2.mono_measure hm)) (hK.mono_set hsub)
    (ae_restrict_of_ae_restrict_of_subset hsub
      (ae_log_tested_ge (Du := Du) hA haN hg0 hga hgg huN hη hη0))
  have h5 := integral_sub (i1.mono_measure hm) (i2.mono_measure hm)
  simp only [Pi.sub_apply] at h4
  linarith

end EllipticRegularity.Parabolic
