import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Spectral.Bridge

/-!
# The spectral inclusion `e^{tσ(A)} ⊆ σ(T t)`

For a `C₀`-semigroup on a complex Banach space with generator `A`, and `t ≥ 0`,

  `e^{tz} − T t = (z − A) B_t = B_t (z − A)` on `D(A)`,   `B_t x = ∫₀ᵗ e^{z(t−s)} T s x ds`,

so invertibility of `e^{tz} − T t` forces `z ∈ ρ(A)`. Eigenvalues map to eigenvalues.

## Main statements

* `exp_mem_spectrum`: `z ∈ σ(A) → e^{tz} ∈ σ(T t)`;
* `apply_eq_exp_smul_of_eigen`: `A x = z x → T t x = e^{tz} x`.

## Proof

The complex rescaling `U s = e^{−zs} T s` (`cRescale`, in `SpectralBridge`) is again a
`C₀`-semigroup, whose generator is `A − z` on the same domain (`hasGenAt_cRescale`,
`hasGenAt_of_cRescale`). Batch 1's identities
`U t x − x = ∫₀ᵗ U s (A − z) x ds` (`x ∈ D(A)`) and `(A − z) ∫₀ᵗ U s y ds = U t y − y` then give
the two factorizations with `B_t = e^{zt} ∫₀ᵗ U s ds`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace C0Semigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {T : C0Semigroup ℂ X} {z : ℂ} {t : ℝ}

/-! ### The operator `∫₀ᵗ U s ds` -/

/-- `y ↦ ∫₀ᵗ U s y ds` as a bounded operator. -/
private def intOp (U : C0Semigroup ℂ X) (t : ℝ) (ht : 0 ≤ t) : X →L[ℂ] X :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun y => ∫ s in (0 : ℝ)..t, U s y
      map_add' := fun y y' => by
        show ∫ s in (0 : ℝ)..t, U s (y + y') =
          (∫ s in (0 : ℝ)..t, U s y) + ∫ s in (0 : ℝ)..t, U s y'
        rw [← intervalIntegral.integral_add (U.intervalIntegrable_apply le_rfl ht y)
          (U.intervalIntegrable_apply le_rfl ht y')]
        exact intervalIntegral.integral_congr fun s _ => (U s).map_add y y'
      map_smul' := fun c y => by
        show ∫ s in (0 : ℝ)..t, U s (c • y) = c • ∫ s in (0 : ℝ)..t, U s y
        rw [← intervalIntegral.integral_smul]
        exact intervalIntegral.integral_congr fun s _ => (U s).map_smul c y } (by
    obtain ⟨M, ω, hM, hω, hU⟩ := U.exists_isBound
    refine ⟨M * Real.exp (ω * t) * t, fun y => ?_⟩
    have hb : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖U s y‖ ≤ M * Real.exp (ω * t) * ‖y‖ := by
      intro s hs
      rw [uIoc_of_le ht] at hs
      refine (hU.norm_apply_le hs.1.le y).trans ?_
      have he := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hω)
      have hM0 : 0 ≤ M := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hM0) (norm_nonneg y)
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    show ‖∫ s in (0 : ℝ)..t, U s y‖ ≤ _
    rw [sub_zero, abs_of_nonneg ht] at this
    linarith)

/-- If `0 ≤ t`, then `intOp U t ht y` is the integral `∫ s in (0 : ℝ)..t, U s y`. -/
private theorem intOp_apply (U : C0Semigroup ℂ X) (ht : 0 ≤ t) (y : X) :
    intOp U t ht y = ∫ s in (0 : ℝ)..t, U s y := rfl

/-! ### The two factorizations -/

/-- `(z − A)(e^{zt} ∫₀ᵗ U s y ds) = e^{zt} y − T t y`, with membership in `D(A)`. -/
private theorem hasGenAt_B (ht : 0 ≤ t) (y : X) :
    T.HasGenAt (Complex.exp (z * (t : ℂ)) • intOp (T.cRescale z) t ht y)
      (z • (Complex.exp (z * (t : ℂ)) • intOp (T.cRescale z) t ht y) -
        (Complex.exp (z * (t : ℂ)) • y - T t y)) := by
  set U := T.cRescale z
  have hU : U.HasGenAt (∫ s in (0 : ℝ)..t, U s y) (U t y - y) := by
    have h := U.hasGenAt_generator ⟨_, U.integral_mem_domain y ht⟩
    rwa [U.generator_integral y ht] at h
  have hT := (hasGenAt_of_cRescale hU).smul (Complex.exp (z * (t : ℂ)))
  rw [intOp_apply]
  convert hT using 1
  have hUt : U t y = Complex.exp (-(z * (t : ℂ))) • T t y := rfl
  have he : Complex.exp (z * (t : ℂ)) * Complex.exp (-(z * (t : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  have key : Complex.exp (z * (t : ℂ)) • Complex.exp (-(z * (t : ℂ))) • T t y = T t y := by
    rw [smul_smul, he, one_smul]
  rw [hUt, smul_add, smul_sub, key, smul_comm z (Complex.exp (z * (t : ℂ)))]
  abel

/-- `e^{zt} ∫₀ᵗ U s (z x − A x) ds = e^{zt} x − T t x` for `x ∈ D(A)`. -/
private theorem B_sub_generator (ht : 0 ≤ t) (x : T.generator.domain) :
    Complex.exp (z * (t : ℂ)) • intOp (T.cRescale z) t ht (z • (x : X) - T.generator x) =
      Complex.exp (z * (t : ℂ)) • (x : X) - T t x := by
  set U := T.cRescale z
  have hgen : U.HasGenAt x (T.generator x - z • (x : X)) :=
    hasGenAt_cRescale (T.hasGenAt_generator x)
  have hmem : (x : X) ∈ U.generator.domain := U.mem_domain_of_hasGenAt hgen
  have hsub := U.sub_eq_integral ⟨x, hmem⟩ ht
  rw [U.generator_eq_of_hasGenAt hmem hgen] at hsub
  have hneg : z • (x : X) - T.generator x = -(T.generator x - z • (x : X)) := by abel
  rw [hneg, map_neg, intOp_apply, ← hsub]
  have hUt : U t x = Complex.exp (-(z * (t : ℂ))) • T t x := rfl
  have he : Complex.exp (z * (t : ℂ)) * Complex.exp (-(z * (t : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [hUt, neg_sub, smul_sub, smul_smul, he, one_smul]

/-- `T t` commutes with `∫₀ᵗ U s ds`. -/
private theorem intOp_commute (ht : 0 ≤ t) (y : X) :
    intOp (T.cRescale z) t ht (T t y) = T t (intOp (T.cRescale z) t ht y) := by
  rw [intOp_apply, intOp_apply,
    ← (T t).intervalIntegral_comp_comm ((T.cRescale z).intervalIntegrable_apply le_rfl ht y)]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  show Complex.exp (-(z * (s : ℂ))) • T s (T t y) = T t (Complex.exp (-(z * (s : ℂ))) • T s y)
  rw [map_smul, ← map_add_apply T hs.1 ht, ← map_add_apply T ht hs.1, add_comm]

/-- **Spectral inclusion.** -/
theorem exp_mem_spectrum (hz : z ∈ Spectral.spectrum T.generator) (ht : 0 ≤ t) :
    Complex.exp ((t : ℂ) * z) ∈ spectrum ℂ (T t) := by
  by_contra hw
  rw [spectrum.notMem_iff] at hw
  obtain ⟨u, hu⟩ := hw
  set w := Complex.exp ((t : ℂ) * z)
  have hwz : Complex.exp (z * (t : ℂ)) = w := by rw [mul_comm]
  set D : X →L[ℂ] X := algebraMap ℂ (X →L[ℂ] X) w - T t
  have hD : ∀ v, D v = w • v - T t v := fun v => by
    simp [D, Algebra.algebraMap_eq_smul_one]
  set W : X →L[ℂ] X := ↑u⁻¹
  have hDW : D * W = 1 := by rw [← hu]; exact u.mul_inv
  have hWD : W * D = 1 := by rw [← hu]; exact u.inv_mul
  set B : X →L[ℂ] X := Complex.exp (z * (t : ℂ)) • intOp (T.cRescale z) t ht
  have hB : ∀ v, B v = Complex.exp (z * (t : ℂ)) • intOp (T.cRescale z) t ht v := fun _ => rfl
  -- `B` commutes with `D`, hence with `W`.
  have hBD : B * D = D * B := by
    ext v
    show B (D v) = D (B v)
    rw [hD, hD, hB, hB, map_sub, map_smul, intOp_commute, smul_sub, smul_comm w,
      ContinuousLinearMap.map_smul]
  have hWB : W * B = B * W := by
    calc W * B = W * B * (D * W) := by rw [hDW, mul_one]
      _ = W * (B * D) * W := by simp only [mul_assoc]
      _ = W * (D * B) * W := by rw [hBD]
      _ = (W * D) * B * W := by simp only [mul_assoc]
      _ = B * W := by rw [hWD, one_mul]
  have hWBv : ∀ v, W (B v) = B (W v) := fun v => by
    exact congrArg (fun L : X →L[ℂ] X => L v) hWB
  have hDWv : ∀ v, D (W v) = v := fun v => by
    exact congrArg (fun L : X →L[ℂ] X => L v) hDW
  have hWDv : ∀ v, W (D v) = v := fun v => by
    exact congrArg (fun L : X →L[ℂ] X => L v) hWD
  apply hz
  refine ⟨B * W, fun y => ?_, fun x => ?_⟩
  · have hg := hasGenAt_B (T := T) (z := z) ht (W y)
    have hmem := T.mem_domain_of_hasGenAt hg
    have hRy : (B * W) y = Complex.exp (z * (t : ℂ)) • intOp (T.cRescale z) t ht (W y) := rfl
    refine ⟨hRy ▸ hmem, ?_⟩
    have hval := T.generator_eq_of_hasGenAt hmem hg
    have hcongr : T.generator ⟨(B * W) y, hRy ▸ hmem⟩ =
        T.generator ⟨Complex.exp (z * (t : ℂ)) • intOp (T.cRescale z) t ht (W y), hmem⟩ := by
      congr 1
    rw [hcongr, hval, hRy, sub_sub_cancel, hwz, ← hD, hDWv]
  · have h1 := B_sub_generator (T := T) (z := z) ht x
    show B (W (z • (x : X) - T.generator x)) = x
    rw [← hWBv, hB, h1, hwz, ← hD, hWDv]

/-- Eigenvectors of the generator are eigenvectors of the semigroup. -/
theorem apply_eq_exp_smul_of_eigen (x : T.generator.domain) (hx : T.generator x = z • (x : X))
    (ht : 0 ≤ t) : T t x = Complex.exp ((t : ℂ) * z) • (x : X) := by
  set U := T.cRescale z
  have hgen : U.HasGenAt x 0 := by
    have h := hasGenAt_cRescale (z := z) (T.hasGenAt_generator x)
    rwa [hx, sub_self] at h
  have hmem : (x : X) ∈ U.generator.domain := U.mem_domain_of_hasGenAt hgen
  have hsub := U.sub_eq_integral ⟨x, hmem⟩ ht
  rw [U.generator_eq_of_hasGenAt hmem hgen] at hsub
  simp only [ContinuousLinearMap.map_zero, intervalIntegral.integral_zero] at hsub
  have hUt : U t x = Complex.exp (-(z * (t : ℂ))) • T t x := rfl
  rw [sub_eq_zero, hUt] at hsub
  have he : Complex.exp ((t : ℂ) * z) * Complex.exp (-(z * (t : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp [mul_comm]
  calc T t x = Complex.exp ((t : ℂ) * z) • (Complex.exp (-(z * (t : ℂ))) • T t x) := by
        rw [smul_smul, he, one_smul]
    _ = Complex.exp ((t : ℂ) * z) • (x : X) := by rw [hsub]

end C0Semigroup
