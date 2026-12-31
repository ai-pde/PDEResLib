import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.Restriction
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.ZeroTrace
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Support

/-!
# The weak maximum principle

A weak subsolution of `−∇·(A ∇u) + b·∇u ≤ 0` in an open set `Ω` of finite measure, with
`u ≤ M` on the boundary, satisfies `u ≤ M` in `Ω`. The drift `b` is bounded, of any size.

## Main results

* `IsWeakSubsolution.ae_le_of_memWkpZero`: the **weak maximum principle**.
* `IsWeakSolution.ae_eq_of_memWkpZero_sub`: **uniqueness** for the Dirichlet problem.

## Implementation notes

The condition `u ≤ M` on the boundary means that `(u − M)⁺ ∈ H¹₀(Ω)`. If `u ≤ k` fails, then the
equation tested with `(u − k)⁺` and Sobolev's inequality give a lower bound, independent of `k`, for
the measure of the set `{u > k, ∇u ≠ 0}`. This set shrinks to a null set when `k` increases to the
essential supremum of `u`, because `∇u = 0` almost everywhere on every level set.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Theorem 8.1.
-/

open MeasureTheory TopologicalSpace Filter Set Module
open scoped ENNReal NNReal Topology

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {A : E → E →L[ℝ] E} {b : E → E} {f : E → ℝ}
  {F : E → E} {u v : E → ℝ} {lam Lam B M : ℝ}

/-- **Sobolev's inequality with some exponent `r > 2`** on `H¹₀(Ω)`, for `Ω` of finite measure. -/
theorem exists_two_lt_sobolev [Nontrivial E] (hΩ : volume (Ω : Set E) ≠ ⊤) :
    ∃ (r : ℝ≥0) (S : ℝ≥0∞), 2 < r ∧ S ≠ ⊤ ∧ ∀ v : E → ℝ, MemWkpZero volume Ω 2 1 v →
      eLpNorm v r (volume.restrict Ω) ≤
        S * eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω) := by
  have hn : 0 < finrank ℝ E := finrank_pos
  have hn1 : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  set n : ℝ := (finrank ℝ E : ℝ)
  set r : ℝ≥0 := ⟨4 * n / (2 * n - 1), div_nonneg (by linarith) (by linarith)⟩ with hr
  have hrc : (r : ℝ) = 4 * n / (2 * n - 1) := rfl
  have hr2 : (2 : ℝ) < r := by
    rw [hrc, lt_div_iff₀ (by linarith)]
    linarith
  have hrinv : 1 / (r : ℝ) = 1 / 2 - 1 / (4 * n) := by
    have h1 : 2 * n - 1 ≠ 0 := by linarith
    have h2 : n ≠ 0 := by linarith
    rw [hrc]
    field_simp
    ring
  have h4 : 1 / (4 * n) = 1 / n / 4 := by ring
  have h5 : 0 < 1 / n := by positivity
  obtain ⟨S, hS⟩ := exists_eLpNorm_le_measure_rpow_mul_of_exponents (volume : Measure E) (p := 2)
    (r := r) one_le_two (by exact_mod_cast (by linarith : (1 : ℝ) ≤ r)) hn (by
      change 1 / ((2 : ℝ≥0) : ℝ) - 1 / n < 1 / (r : ℝ)
      rw [hrinv, h4]
      push_cast
      linarith)
  refine ⟨r, S * volume (Ω : Set E) ^ (1 / n + 1 / (r : ℝ) - 1 / ((2 : ℝ≥0) : ℝ)),
    by exact_mod_cast hr2, ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ?_ hΩ), fun v hv ↦ ?_⟩
  · rw [hrinv, h4]
    push_cast
    linarith
  · refine (hS Ω hΩ v (by exact_mod_cast hv) Ω ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx hx'
      exact absurd hx hx'
    · rw [eLpNorm_weakFDeriv]
      rfl

/-- If `u ≤ k` fails for some `k ≥ M`, then `{u > k, ∇u ≠ 0}` is not small. -/
private theorem exists_forall_ae_le_of_measure_lt [Nontrivial E] (hΩ : volume (Ω : Set E) ≠ ⊤)
    (h : IsWeakSubsolution Ω A b 0 0 u) (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω)) (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B)
    (hM : MemWkpZero volume Ω 2 1 fun x ↦ max (u x - M) 0) :
    ∃ (C : ℝ≥0∞) (θ : ℝ), C ≠ ⊤ ∧ 0 < θ ∧ ∀ k, M ≤ k →
      C * volume.restrict (Ω : Set E) {x | k < u x ∧ weakFDeriv volume Ω u x ≠ 0} ^ θ <
        ENNReal.ofReal lam → ∀ᵐ x ∂volume.restrict (Ω : Set E), u x ≤ k := by
  obtain ⟨r, S, hr, hSt, hS⟩ := exists_two_lt_sobolev hΩ
  have hr' : (2 : ℝ) < r := by exact_mod_cast hr
  refine ⟨ENNReal.ofReal B * S, 1 / 2 - 1 / (r : ℝ), ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt,
    sub_pos.2 (one_div_lt_one_div_of_lt two_pos hr'), fun k hk hlt ↦ ?_⟩
  set ν := volume.restrict (Ω : Set E)
  set Γ : Set E := {x | k < u x ∧ weakFDeriv volume Ω u x ≠ 0} with hΓ
  have hDu : AEStronglyMeasurable (weakFDeriv volume Ω u) ν :=
    (h.1.memLp_weakFDeriv le_rfl).aestronglyMeasurable
  have hΓm : NullMeasurableSet Γ ν :=
    (nullMeasurableSet_lt aemeasurable_const h.1.aestronglyMeasurable.aemeasurable).inter
      hDu.nullMeasurableSet_support
  -- the test function
  set v : E → ℝ := fun x ↦ max (u x - k) 0 with hv
  have hvW : MemWkp volume Ω 2 1 v := h.1.posPart_sub_const_of_measure_ne_top hΩ k
  have hvZ : MemWkpZero volume Ω 2 1 v :=
    MemWkpZero.of_nonneg_of_le one_le_two ENNReal.ofNat_ne_top hvW hM
      (ae_of_all _ fun x ↦ le_max_right _ _)
      (ae_of_all _ fun x ↦ max_le_max (by linarith) le_rfl)
  have hDv : weakFDeriv volume Ω v =ᵐ[ν] {x | k < u x}.indicator (weakFDeriv volume Ω u) :=
    ((h.1.hasWeakFDeriv_weakFDeriv le_rfl).posPart_sub_const k).weakFDeriv_ae_eq
  have hDvL := hvW.memLp_weakFDeriv le_rfl
  have htest := h.integral_le_of_memWkpZero (r := 2) (q := 2) (S := 1) (fun v _ ↦ by simp) hA hb hB
    MemLp.zero MemLp.zero hvZ (ae_of_all _ fun x ↦ le_max_right _ _)
  simp only [Pi.zero_apply, map_zero, mul_zero, add_zero, integral_zero] at htest
  -- the energy inequality
  have hI1 : Integrable (fun x ↦ ‖weakFDeriv volume Ω v x‖ ^ 2) ν :=
    hDvL.integrable_norm_pow two_ne_zero
  have hI2 : Integrable (fun x ↦ ‖weakFDeriv volume Ω v x‖ * v x) ν :=
    hDvL.norm.integrable_mul hvW.memLp
  have hI3 : Integrable (fun x ↦ weakFDeriv volume Ω v x (A x (weakGrad Ω u x)) +
      v x * weakFDeriv volume Ω u x (b x)) ν :=
    (memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1 hDvL
      (hA.memLp_flux h.1))).add (hvW.memLp.integrable_mul (memLp_drift hb hB h.1))
  have henergy : lam * ∫ x, ‖weakFDeriv volume Ω v x‖ ^ 2 ∂ν ≤
      B * ∫ x, ‖weakFDeriv volume Ω v x‖ * v x ∂ν := by
    have h1 : ∫ x, (lam * ‖weakFDeriv volume Ω v x‖ ^ 2 -
        B * (‖weakFDeriv volume Ω v x‖ * v x)) ∂ν ≤ 0 := by
      refine le_trans (integral_mono_ae ((hI1.const_mul lam).sub (hI2.const_mul B)) hI3 ?_) htest
      filter_upwards [hDv, hA.lower, hB] with x h2 h3 h4
      by_cases hx : k < u x
      · rw [indicator_of_mem (show x ∈ {x | k < u x} from hx)] at h2
        rw [h2]
        have h5 := h3 (weakGrad Ω u x)
        rw [real_inner_comm, inner_weakGrad, norm_weakGrad] at h5
        have hv0 : 0 ≤ v x := le_max_right _ _
        have h6 : -(‖weakFDeriv volume Ω u x‖ * B) ≤ weakFDeriv volume Ω u x (b x) := by
          refine (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le
            (((weakFDeriv volume Ω u x).le_opNorm (b x)).trans ?_))).1
          gcongr
        have h7 := mul_le_mul_of_nonneg_left h6 hv0
        linarith
      · rw [indicator_of_notMem (show x ∉ {x | k < u x} from hx)] at h2
        have hvx : v x = 0 := max_eq_right (by linarith)
        simp [h2, hvx]
    rw [integral_sub (hI1.const_mul lam) (hI2.const_mul B), integral_const_mul,
      integral_const_mul] at h1
    linarith
  -- in terms of norms
  set N := eLpNorm (weakFDeriv volume Ω v) 2 ν with hN
  have hNt : N ≠ ⊤ := hDvL.eLpNorm_ne_top
  have hN2 : ENNReal.ofReal (∫ x, ‖weakFDeriv volume Ω v x‖ ^ 2 ∂ν) = N ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal hI1 (ae_of_all _ fun x ↦ by positivity), hN,
      eLpNorm_two_sq hDvL.aestronglyMeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hN1 : ENNReal.ofReal (∫ x, ‖weakFDeriv volume Ω v x‖ * v x ∂ν) ≤
      N * (S * N * ν Γ ^ (1 / 2 - 1 / (r : ℝ))) := by
    have hw : AEStronglyMeasurable (Γ.indicator v) ν :=
      hvW.aestronglyMeasurable.indicator₀ hΓm
    have h1 : ENNReal.ofReal (∫ x, ‖weakFDeriv volume Ω v x‖ * v x ∂ν) ≤
        N * eLpNorm (Γ.indicator v) 2 ν := by
      rw [ofReal_integral_eq_lintegral_ofReal hI2 (ae_of_all _ fun x ↦
        mul_nonneg (norm_nonneg _) (le_max_right _ _))]
      have h2 : eLpNorm (Γ.indicator v • weakFDeriv volume Ω v) 1 ν ≤
          eLpNorm (Γ.indicator v) 2 ν * N :=
        eLpNorm_smul_le_mul_eLpNorm hw hDvL.aestronglyMeasurable
      rw [mul_comm N]
      refine le_trans ?_ h2
      rw [eLpNorm_one_eq_lintegral_eNorm (hw.smul hDvL.aestronglyMeasurable)]
      refine lintegral_mono_ae ?_
      filter_upwards [hDv] with x hx
      by_cases hxΓ : x ∈ Γ
      · rw [Pi.smul_apply', indicator_of_mem hxΓ, ← ofReal_norm, norm_smul, mul_comm,
          Real.norm_of_nonneg (le_max_right _ _)]
      · have h0 : ‖weakFDeriv volume Ω v x‖ * v x = 0 := by
          by_cases hk : k < u x
          · have h2 : weakFDeriv volume Ω u x = 0 := by_contra fun h2 ↦ hxΓ ⟨hk, h2⟩
            rw [hx, indicator_of_mem (show x ∈ {x | k < u x} from hk), h2, norm_zero, zero_mul]
          · rw [show v x = 0 from max_eq_right (by linarith), mul_zero]
        rw [h0, ENNReal.ofReal_zero]
        exact zero_le
    refine h1.trans (mul_le_mul' le_rfl ?_)
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hΓm]
    have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := ν.restrict Γ) (p := 2) (q := r)
      (by exact_mod_cast hr.le) hvW.aestronglyMeasurable.restrict
    rw [Measure.restrict_apply_univ] at h2
    refine h2.trans ?_
    have h3 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [h3, ENNReal.coe_toReal]
    gcongr
    exact (eLpNorm_mono_measure v Measure.restrict_le_self).trans (hS v hvZ)
  -- hence `∇v = 0`
  have hN0 : N = 0 := by
    by_contra hne
    have h1 : ENNReal.ofReal lam * N ^ 2 ≤
        ENNReal.ofReal B * (N * (S * N * ν Γ ^ (1 / 2 - 1 / (r : ℝ)))) := by
      rw [← hN2, ← ENNReal.ofReal_mul hA.lam_pos.le]
      refine (ENNReal.ofReal_le_ofReal henergy).trans ?_
      rw [ENNReal.ofReal_mul hB0]
      gcongr
    have h2 : ENNReal.ofReal lam * N ^ 2 ≤
        ENNReal.ofReal B * S * ν Γ ^ (1 / 2 - 1 / (r : ℝ)) * N ^ 2 := by
      refine h1.trans_eq ?_
      ring
    exact hlt.not_ge ((ENNReal.mul_le_mul_iff_left (pow_ne_zero 2 hne)
      (ENNReal.pow_ne_top hNt)).1 h2)
  have hv0 : eLpNorm v r ν = 0 := le_antisymm ((hS v hvZ).trans_eq (by rw [← hN, hN0, mul_zero]))
    zero_le
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by
    have : r ≠ 0 := (two_pos.trans hr).ne'
    exact_mod_cast this
  filter_upwards [(eLpNorm_eq_zero_iff hr0).1 hv0] with x hx
  have : u x - k ≤ v x := le_max_left _ _
  rw [hx, Pi.zero_apply] at this
  linarith

/-- **The weak maximum principle**: a weak subsolution of `−∇·(A ∇u) + b·∇u ≤ 0` in an open set `Ω`
of finite measure, with `(u − M)⁺ ∈ H¹₀(Ω)`, satisfies `u ≤ M` almost everywhere. -/
theorem IsWeakSubsolution.ae_le_of_memWkpZero [Nontrivial E] (hΩ : volume (Ω : Set E) ≠ ⊤)
    (h : IsWeakSubsolution Ω A b 0 0 u) (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B)
    (hM : MemWkpZero volume Ω 2 1 fun x ↦ max (u x - M) 0) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), u x ≤ M := by
  obtain ⟨C, θ, hC, hθ, hsmall⟩ := exists_forall_ae_le_of_measure_lt hΩ h hA hb (le_max_right B 0)
    (hB.mono fun x hx ↦ hx.trans (le_max_left _ _)) hM
  set ν := volume.restrict (Ω : Set E) with hν
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hΩ
  set P : ℝ → Prop := fun k ↦ ∀ᵐ x ∂ν, u x ≤ k with hP
  set Γ : ℝ → Set E := fun k ↦ {x | k < u x ∧ weakFDeriv volume Ω u x ≠ 0} with hΓ
  have hΓm (k : ℝ) : NullMeasurableSet (Γ k) ν :=
    (nullMeasurableSet_lt aemeasurable_const h.1.aestronglyMeasurable.aemeasurable).inter
      (h.1.memLp_weakFDeriv le_rfl).aestronglyMeasurable.nullMeasurableSet_support
  -- if the sets shrink to a null set along a sequence of levels, then `u ≤ k` for one of them
  have key (k : ℕ → ℝ) (hk : Monotone k) (hkM : ∀ n, M ≤ k n) (h0 : ν (⋂ n, Γ (k n)) = 0) :
      ∃ n, P (k n) := by
    have h1 : Tendsto (fun n ↦ ν (Γ (k n))) atTop (𝓝 0) := by
      rw [← h0]
      exact tendsto_measure_iInter_atTop (fun n ↦ hΓm (k n))
        (fun m n hmn x hx ↦ ⟨(hk hmn).trans_lt hx.1, hx.2⟩) ⟨0, measure_ne_top _ _⟩
    have h2 : Tendsto (fun n ↦ C * ν (Γ (k n)) ^ θ) atTop (𝓝 0) := by
      have h3 := ENNReal.Tendsto.const_mul (a := C)
        ((ENNReal.continuous_rpow_const (y := θ)).tendsto 0 |>.comp h1) (.inr hC)
      simpa [ENNReal.zero_rpow_of_pos hθ] using h3
    obtain ⟨n, hn⟩ := (h2.eventually_lt_const (ENNReal.ofReal_pos.2 hA.lam_pos)).exists
    exact ⟨n, hsmall (k n) (hkM n) hn⟩
  by_contra hPM
  set K : Set ℝ := {k | M ≤ k ∧ P k} with hK
  have hKb : BddBelow K := ⟨M, fun k hk ↦ hk.1⟩
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · -- `u` is not bounded from above
    obtain ⟨n, hn⟩ := key (fun n ↦ M + n) (fun m n hmn ↦ by simpa using hmn) (fun n ↦ by simp) (by
      refine measure_mono_null (fun x hx ↦ ?_) measure_empty
      obtain ⟨n, hn⟩ := exists_nat_ge (u x - M)
      have := (mem_iInter.1 hx n).1
      exact absurd this (by linarith))
    exact hKe.subset (show M + (n : ℝ) ∈ K from ⟨by simp, hn⟩)
  · set L := sInf K with hL
    have hPL : P L := by
      obtain ⟨k, -, hkL, hkK⟩ := exists_seq_tendsto_sInf hKn hKb
      filter_upwards [ae_all_iff.2 fun n ↦ (hkK n).2] with x hx
      exact ge_of_tendsto' hkL hx
    have hML : M < L := lt_of_le_of_ne (le_csInf hKn fun k hk ↦ hk.1) fun hML ↦
      hPM (by rw [hML]; exact hPL)
    set k : ℕ → ℝ := fun n ↦ L - (L - M) / ((n : ℝ) + 1) with hk
    have hLM : 0 < L - M := sub_pos.2 hML
    have hklt (n : ℕ) : k n < L := sub_lt_self _ (by positivity)
    have hkM (n : ℕ) : M ≤ k n := by
      have : (L - M) / ((n : ℝ) + 1) ≤ L - M :=
        div_le_self hLM.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      simp only [hk]
      linarith
    have hklim : Tendsto k atTop (𝓝 L) := by
      simpa [hk, div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (L - M)).const_sub L
    obtain ⟨n, hn⟩ := key k (fun m n hmn ↦ by simp only [hk]; gcongr) hkM (by
      refine measure_mono_null (t := {x | ¬(u x ≤ L ∧ (u x = L → weakFDeriv volume Ω u x = 0))})
        (fun x hx ↦ ?_) (ae_iff.1 (hPL.and (h.1.ae_weakFDeriv_eq_zero_of_eq L)))
      rintro ⟨h1, h2⟩
      have h3 : L ≤ u x := le_of_tendsto' hklim fun n ↦ (mem_iInter.1 hx n).1.le
      exact (mem_iInter.1 hx 0).2 (h2 (le_antisymm h1 h3)))
    exact (csInf_le hKb ⟨hkM n, hn⟩).not_gt (hklt n)

/-- The difference of two weak solutions with the same data is a weak solution without data. -/
theorem IsWeakSolution.sub_of_same_data (hu : IsWeakSolution Ω A b f F u)
    (hv : IsWeakSolution Ω A b f F v) (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) :
    IsWeakSolution Ω A b 0 0 fun x ↦ u x - v x := by
  refine ⟨hu.1.sub hv.1, fun φ ↦ ?_⟩
  have hφ : MemLp φ 2 (volume.restrict (Ω : Set E)) :=
    (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _
  have hDφ : MemLp (fderiv ℝ φ) 2 (volume.restrict (Ω : Set E)) :=
    ((φ.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv ℝ)).restrict _
  have hint {w : E → ℝ} (hw : MemWkp volume Ω 2 1 w) :
      Integrable (fun x ↦ fderiv ℝ φ x (A x (weakGrad Ω w x)) +
        weakFDeriv volume Ω w x (b x) * φ x) (volume.restrict (Ω : Set E)) :=
    (memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1 hDφ
      (hA.memLp_flux hw))).add ((memLp_drift hb hB hw).integrable_mul hφ)
  have h1 : weakForm Ω A b (fun x ↦ u x - v x) φ = weakForm Ω A b u φ - weakForm Ω A b v φ := by
    rw [weakForm, weakForm, weakForm, ← integral_sub (hint hu.1) (hint hv.1)]
    refine integral_congr_ae ?_
    filter_upwards [((hu.1.hasWeakFDeriv_weakFDeriv le_rfl).sub
      (hv.1.hasWeakFDeriv_weakFDeriv le_rfl)).weakFDeriv_ae_eq] with x hx
    have hx' : weakFDeriv volume Ω (fun x ↦ u x - v x) x =
        weakFDeriv volume Ω u x - weakFDeriv volume Ω v x := hx
    simp only [weakGrad, hx', map_sub, sub_apply]
    ring
  rw [h1, hu.2 φ, hv.2 φ, sub_self]
  simp [dataForm]

/-- **Uniqueness for the Dirichlet problem**: two weak solutions of `−∇·(A ∇u) + b·∇u = f − ∇·F` in
an open set `Ω` of finite measure, whose difference is in `H¹₀(Ω)`, are equal almost everywhere. -/
theorem IsWeakSolution.ae_eq_of_memWkpZero_sub [Nontrivial E] (hΩ : volume (Ω : Set E) ≠ ⊤)
    (hu : IsWeakSolution Ω A b f F u) (hv : IsWeakSolution Ω A b f F v)
    (hA : IsEllipticCoeff Ω lam Lam A) (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B)
    (huv : MemWkpZero volume Ω 2 1 fun x ↦ u x - v x) : u =ᵐ[volume.restrict (Ω : Set E)] v := by
  have hw := hu.sub_of_same_data hv hA hb hB
  have hw' : IsWeakSolution Ω A b 0 0 (-fun x ↦ u x - v x) := by simpa using hw.neg
  have h1 := hw.isWeakSubsolution.ae_le_of_memWkpZero (M := 0) hΩ hA hb hB
    (by simpa using huv.posPart one_le_two ENNReal.ofNat_ne_top)
  have h2 := hw'.isWeakSubsolution.ae_le_of_memWkpZero (M := 0) hΩ hA hb hB
    (by simpa using huv.neg.posPart one_le_two ENNReal.ofNat_ne_top)
  filter_upwards [h1, h2] with x h3 h4
  simp only [Pi.neg_apply] at h4
  linarith

end EllipticRegularity
