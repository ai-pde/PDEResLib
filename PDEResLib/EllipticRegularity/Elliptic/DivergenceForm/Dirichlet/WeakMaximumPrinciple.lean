import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.Restriction
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.ZeroTrace
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Support
import PDEResLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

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
open scoped ENNReal NNReal Topology Distributions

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
  obtain ⟨s, h1, h2⟩ := exists_between (max_lt (sub_lt_self _ (by positivity)) (by norm_num) :
    max (1 / 2 - 1 / n) 0 < (1 / 2 : ℝ))
  have hs0 : 0 < s := (le_max_right _ _).trans_lt h1
  replace h1 := (le_max_left _ _).trans_lt h1
  set r : ℝ≥0 := ⟨s⁻¹, by positivity⟩ with hr
  have hrs : 1 / (r : ℝ) = s := by rw [one_div]; exact inv_inv s
  have hr2 : (2 : ℝ) < r := (lt_inv_comm₀ two_pos hs0).2 (h2.trans_eq (one_div 2))
  obtain ⟨S, hS⟩ := exists_eLpNorm_le_measure_rpow_mul_of_exponents (volume : Measure E) (p := 2)
    (r := r) one_le_two (by exact_mod_cast (by linarith : (1 : ℝ) ≤ r)) hn (by rwa [hrs])
  refine ⟨r, S * volume (Ω : Set E) ^ (1 / n + 1 / (r : ℝ) - 1 / ((2 : ℝ≥0) : ℝ)),
    by exact_mod_cast hr2, ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ?_ hΩ), fun v hv ↦ ?_⟩
  · rw [hrs, NNReal.coe_ofNat]
    linarith
  · refine (hS Ω hΩ v (by exact_mod_cast hv) Ω ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx hx'
      exact absurd hx hx'
    · rw [eLpNorm_weakFDeriv]
      rfl

/-- The equation tested with `v = (u − k)₊ ∈ H¹₀(Ω)`: `lam ∫ |∇v|² ≤ B ∫ |∇v| v`. -/
private theorem integral_sq_weakFDeriv_posPart_le (hΩ : volume (Ω : Set E) ≠ ⊤)
    (h : IsWeakSubsolution Ω A b 0 0 u) (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) {k : ℝ}
    (hk : MemWkpZero volume Ω 2 1 fun x ↦ max (u x - k) 0) :
    lam * ∫ x in Ω, ‖weakFDeriv volume Ω (fun x ↦ max (u x - k) 0) x‖ ^ 2 ≤
      B * ∫ x in Ω, ‖weakFDeriv volume Ω (fun x ↦ max (u x - k) 0) x‖ * max (u x - k) 0 := by
  have hvW := h.1.posPart_sub_const_of_measure_ne_top hΩ k
  have hDvL := hvW.memLp_weakFDeriv le_rfl
  have htest := h.integral_le_of_memWkpZero (r := 2) (q := 2) (S := 1) (fun v _ ↦ by simp) hA hb hB
    MemLp.zero MemLp.zero hk (ae_of_all _ fun x ↦ le_max_right _ _)
  simp only [Pi.zero_apply, map_zero, mul_zero, add_zero, integral_zero] at htest
  have hI1 := (hDvL.integrable_norm_pow two_ne_zero).const_mul lam
  have hI2 := (hDvL.norm.integrable_mul hvW.memLp).const_mul B
  rw [← integral_const_mul, ← integral_const_mul, ← sub_nonpos]
  refine (integral_sub hI1 hI2).symm.trans_le ((integral_mono_ae (hI1.sub hI2)
    ((memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1 hDvL
      (hA.memLp_flux h.1))).add (hvW.memLp.integrable_mul (memLp_drift hb hB h.1))) ?_).trans htest)
  filter_upwards [h.1.weakFDeriv_posPart_sub_const k, hA.ae_mul_sq_le_weakFDeriv_apply u, hB]
    with x h2 h3 h4
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, h2]
  by_cases hx : k < u x
  · have h6 := (abs_le.1 ((weakFDeriv volume Ω u x).le_opNorm_of_le h4)).1
    rw [indicator_of_mem (show x ∈ {x | k < u x} from hx)]
    change _ ≤ weakFDeriv volume Ω u x (A x (weakGrad Ω u x)) + _
    linarith [mul_le_mul_of_nonneg_left h6 (le_max_right (u x - k) 0)]
  · simp [hx, max_eq_right (sub_nonpos.2 (not_lt.1 hx))]

/-- **Hölder's inequality with the measure of a set** off which the product vanishes:
`∫ ‖f‖ v ≤ ‖f‖₂ ‖v‖_r ν(Γ)^{1/2 − 1/r}` for `r ≥ 2` and `v ≥ 0`, if `f = 0` or `v = 0` off `Γ`. -/
private theorem integral_norm_mul_le_rpow_measure {X V : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] [NormedAddCommGroup V] {r : ℝ≥0} (hr : (2 : ℝ≥0∞) ≤ r)
    {Γ : Set X} {f : X → V} {v : X → ℝ} (hf : MemLp f 2 ν) (hv : MemLp v 2 ν) (hv0 : ∀ x, 0 ≤ v x)
    (hvr : eLpNorm v r ν ≠ ⊤) (h0 : ∀ᵐ x ∂ν, x ∉ Γ → f x = 0 ∨ v x = 0) :
    ∫ x, ‖f x‖ * v x ∂ν ≤ (eLpNorm f 2 ν).toReal * (eLpNorm v r ν).toReal *
      (ν Γ ^ (1 / 2 - 1 / (r : ℝ))).toReal := by
  have h1 := L2Convergence.integral_abs_mul_le (hf.norm.restrict Γ) (hv.restrict Γ)
  simp only [abs_norm, abs_of_nonneg (hv0 _)] at h1
  rw [eLpNorm_norm f hf.aestronglyMeasurable.restrict] at h1
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := Γ)
    (h0.mono fun x hx hxΓ ↦ by rcases hx hxΓ with h | h <;> simp [h]), mul_assoc,
    ← ENNReal.toReal_mul]
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  refine h1.trans (mul_le_mul (ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure f Measure.restrict_le_self)) (ENNReal.toReal_mono (ENNReal.mul_ne_top hvr
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le two_pos hr'))
        (measure_ne_top _ _))) ?_) ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr hv.aestronglyMeasurable.restrict).trans ?_
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, ENNReal.coe_toReal]
  exact mul_le_mul' (eLpNorm_mono_measure v Measure.restrict_le_self) le_rfl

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
  refine ⟨ENNReal.ofReal B * S, 1 / 2 - 1 / (r : ℝ), ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt,
    sub_pos.2 (one_div_lt_one_div_of_lt two_pos (by exact_mod_cast hr)), fun k hk hlt ↦ ?_⟩
  have hθ : 0 ≤ 1 / 2 - 1 / (r : ℝ) :=
    (sub_pos.2 (one_div_lt_one_div_of_lt two_pos (by exact_mod_cast hr))).le
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hΩ
  set ν := volume.restrict (Ω : Set E)
  set Γ : Set E := {x | k < u x ∧ weakFDeriv volume Ω u x ≠ 0}
  have hvW := h.1.posPart_sub_const_of_measure_ne_top hΩ k
  have hvZ : MemWkpZero volume Ω 2 1 fun x ↦ max (u x - k) 0 :=
    MemWkpZero.of_nonneg_of_le one_le_two ENNReal.ofNat_ne_top hvW hM
      (ae_of_all _ fun x ↦ le_max_right _ _)
      (ae_of_all _ fun x ↦ max_le_max (by linarith) le_rfl)
  have henergy := integral_sq_weakFDeriv_posPart_le hΩ h hA hb hB hvZ
  set v : E → ℝ := fun x ↦ max (u x - k) 0
  have hDvL := hvW.memLp_weakFDeriv le_rfl
  have hv0 (x) : 0 ≤ v x := le_max_right _ _
  -- the integral of `|∇v| v` is over the set `Γ` only
  have hCS := integral_norm_mul_le_rpow_measure (r := r) (Γ := Γ) (by exact_mod_cast hr.le) hDvL
    hvW.memLp hv0 ((hS v hvZ).trans_lt (ENNReal.mul_lt_top hSt.lt_top hDvL.eLpNorm_lt_top)).ne (by
      filter_upwards [h.1.weakFDeriv_posPart_sub_const k] with x hx hxΓ
      by_cases hk : k < u x
      · have h3 : weakFDeriv volume Ω u x = 0 := by_contra fun h2 ↦ hxΓ ⟨hk, h2⟩
        exact .inl (by simp [v, hx, h3])
      · exact .inr (max_eq_right (sub_nonpos.2 (not_lt.1 hk))))
  have hSv := ENNReal.toReal_mono (ENNReal.mul_ne_top hSt hDvL.eLpNorm_ne_top) (hS v hvZ)
  rw [ENNReal.toReal_mul] at hSv
  have hlt' := ENNReal.toReal_lt_of_lt_ofReal hlt
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0] at hlt'
  rw [L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two hDvL] at henergy
  -- hence `∇v = 0`
  have hN0 : (eLpNorm (weakFDeriv volume Ω v) 2 ν).toReal = 0 := by
    by_contra hne
    set N := (eLpNorm (weakFDeriv volume Ω v) 2 ν).toReal
    have h1 : 0 < N ^ 2 := by positivity
    have h2 := henergy.trans (mul_le_mul_of_nonneg_left (hCS.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hSv ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)) hB0)
    linarith [mul_pos (sub_pos.2 hlt') h1]
  have hvr : eLpNorm v r ν = 0 := by
    refine le_antisymm ((hS v hvZ).trans_eq ?_) zero_le
    rw [((ENNReal.toReal_eq_zero_iff _).1 hN0).resolve_right hDvL.eLpNorm_ne_top, mul_zero]
  filter_upwards [(eLpNorm_eq_zero_iff (by exact_mod_cast (two_pos.trans hr).ne')).1 hvr] with x hx
  have h3 : u x - k ≤ 0 := (le_max_left (u x - k) 0).trans_eq hx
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
  by_contra hPM
  -- levels `k n` that increase to the essential supremum `L ∈ (M, ∞]` of `u`
  set L := essSup (fun x ↦ (u x : EReal)) ν
  have hL : ∀ᵐ x ∂ν, (u x : EReal) ≤ L := ae_le_essSup
  have hML : (M : EReal) < L := by
    by_contra hML
    exact hPM (hL.mono fun x hx ↦ EReal.coe_le_coe_iff.1 (hx.trans (not_lt.1 hML)))
  obtain ⟨k, hk, hkM, hkL⟩ := exists_seq_strictMono_tendsto' hML
  lift k to ℕ → ℝ using fun n ↦ ⟨(hkM n).2.ne_top, (hkM n).1.ne_bot⟩
  set Γ : ℕ → Set E := fun n ↦ {x | k n < u x ∧ weakFDeriv volume Ω u x ≠ 0}
  have h0 : ν (⋂ n, Γ n) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_)
      (ae_iff.1 (hL.and (h.1.ae_weakFDeriv_eq_zero_of_eq L.toReal)))
    rintro ⟨h1, h2⟩
    have h3 : L ≤ u x :=
      le_of_tendsto' hkL fun n ↦ EReal.coe_le_coe_iff.2 (mem_iInter.1 hx n).1.le
    exact (mem_iInter.1 hx 0).2 (h2 (by rw [← le_antisymm h1 h3, EReal.toReal_coe]))
  have h1 : Tendsto (fun n ↦ ν (Γ n)) atTop (𝓝 0) := by
    rw [← h0]
    exact tendsto_measure_iInter_atTop (fun n ↦ (nullMeasurableSet_lt aemeasurable_const
      h.1.aestronglyMeasurable.aemeasurable).inter
        (h.1.memLp_weakFDeriv le_rfl).aestronglyMeasurable.nullMeasurableSet_support)
      (fun m n hmn x hx ↦ ⟨(EReal.coe_le_coe_iff.1 (hk.monotone hmn)).trans_lt hx.1, hx.2⟩)
      ⟨0, measure_ne_top _ _⟩
  have h2 : Tendsto (fun n ↦ C * ν (Γ n) ^ θ) atTop (𝓝 0) := by
    have h3 := ENNReal.Tendsto.const_mul (a := C)
      ((ENNReal.continuous_rpow_const (y := θ)).tendsto 0 |>.comp h1) (.inr hC)
    simpa [ENNReal.zero_rpow_of_pos hθ] using h3
  obtain ⟨n, hn⟩ := (h2.eventually_lt_const (ENNReal.ofReal_pos.2 hA.lam_pos)).exists
  exact (essSup_le_of_ae_le _ ((hsmall (k n) (EReal.coe_le_coe_iff.1 (hkM n).1.le) hn).mono
    fun x hx ↦ EReal.coe_le_coe_iff.2 hx)).not_gt (hkM n).2

/-- The weak formulation is linear in the solution. -/
theorem weakForm_add_const_mul (hu : MemWkp volume Ω 2 1 u) (hv : MemWkp volume Ω 2 1 v) (c : ℝ)
    (hA : IsEllipticCoeff Ω lam Lam A) (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (φ : 𝓓(Ω, ℝ)) :
    weakForm Ω A b (fun x ↦ u x + c * v x) φ = weakForm Ω A b u φ + c * weakForm Ω A b v φ := by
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
  rw [weakForm, weakForm, weakForm, ← integral_const_mul,
    ← integral_add (hint hu) ((hint hv).const_mul c)]
  refine integral_congr_ae ?_
  filter_upwards [((hu.hasWeakFDeriv_weakFDeriv le_rfl).add
    ((hv.hasWeakFDeriv_weakFDeriv le_rfl).const_smul c)).weakFDeriv_ae_eq] with x hx
  have hx' : weakFDeriv volume Ω (fun x ↦ u x + c * v x) x =
      weakFDeriv volume Ω u x + c • weakFDeriv volume Ω v x := hx
  simp only [weakGrad, hx', map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The difference of two weak solutions with the same data is a weak solution without data. -/
theorem IsWeakSolution.sub_of_same_data (hu : IsWeakSolution Ω A b f F u)
    (hv : IsWeakSolution Ω A b f F v) (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) :
    IsWeakSolution Ω A b 0 0 fun x ↦ u x - v x := by
  have h1 := weakForm_add_const_mul hu.1 hv.1 (-1) hA hb hB
  simp only [neg_one_mul, ← sub_eq_add_neg] at h1
  exact ⟨hu.1.sub hv.1, fun φ ↦ by rw [h1, hu.2 φ, hv.2 φ, sub_self]; simp [dataForm]⟩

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
