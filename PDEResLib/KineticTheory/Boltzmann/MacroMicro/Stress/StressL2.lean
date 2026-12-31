import PDEResLib.KineticTheory.Boltzmann.MacroMicro.Stress.StressPairing

/-! # The momentum stress pairing on spatial L² -/

open Filter MeasureTheory PDEResLib Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

local notation "L" => Lp ℝ 2 μ

/-- The combination of diagonal and off-diagonal moment rows on L². -/
def macroMomentumStressL2 (r : MacroMomentIdx → L) (i j : Fin 3) : L :=
  if j = i then (3 : ℝ) • r (macroDiagonalIdx i) - ∑ k, r (macroDiagonalIdx k)
  else if j = i + 1 then r (macroCyclicIdx i) else r (macroCyclicIdx j)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- Taking a combination of bounded moment maps gives a bounded stress map. -/
def macroMomentumStressCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : MacroMomentIdx → F →L[ℝ] L) (i j : Fin 3) : F →L[ℝ] L :=
  if j = i then (3 : ℝ) • r (macroDiagonalIdx i) - ∑ k, r (macroDiagonalIdx k)
  else if j = i + 1 then r (macroCyclicIdx i) else r (macroCyclicIdx j)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- The bundled stress operator has the values of `macroMomentumStressL2`. -/
theorem macroMomentumStressCLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : MacroMomentIdx → F →L[ℝ] L) (i j : Fin 3) (u : F) :
    macroMomentumStressCLM r i j u = macroMomentumStressL2 (fun k ↦ r k u) i j := by
  unfold macroMomentumStressCLM macroMomentumStressL2
  split_ifs
  · simp only [sub_apply, smul_apply, sum_apply]
  all_goals rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- Each momentum stress uses at most six times the bound on the
individual moment norms. -/
theorem enorm_macroMomentumStressL2_le (r : MacroMomentIdx → L) (i j : Fin 3)
    {B : ℝ≥0∞} (hB : ∀ k, ‖r k‖ₑ ≤ B) : ‖macroMomentumStressL2 r i j‖ₑ ≤ 6 * B := by
  unfold macroMomentumStressL2
  split_ifs with h h'
  · have hd : ‖(3 : ℝ) • r (macroDiagonalIdx i)‖ₑ ≤ 3 * B := by
      refine eNorm_smul_le.trans ?_
      rw [show ‖(3 : ℝ)‖ₑ = 3 by
        rw [← ofReal_norm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num]
      exact mul_le_mul' le_rfl (hB _)
    have hs : ‖∑ k, r (macroDiagonalIdx k)‖ₑ ≤ 3 * B := by
      refine (eNorm_sum_le _ _).trans ?_
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] using
        (Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hB (macroDiagonalIdx k))
    have hs' : ‖-(∑ k, r (macroDiagonalIdx k))‖ₑ ≤ 3 * B := by rw [eNorm_neg]; exact hs
    rw [sub_eq_add_neg]
    exact (eNorm_add_le_of_le hd hs').trans_eq (by ring)
  · refine (hB _).trans ?_
    simpa only [one_mul] using mul_le_mul' (by norm_num : (1 : ℝ≥0∞) ≤ 6) (le_rfl (a := B))
  · refine (hB _).trans ?_
    simpa only [one_mul] using mul_le_mul' (by norm_num : (1 : ℝ≥0∞) ≤ 6) (le_rfl (a := B))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- The stress in `L²` is given pointwise by `macroMomentumStress`. -/
theorem macroMomentumStressL2_apply_ae (r : MacroMomentIdx → L) (i j : Fin 3) :
    (macroMomentumStressL2 r i j : E → ℝ) =ᵐ[μ] fun x ↦
      macroMomentumStress (fun k ↦ r k x) i j := by
  unfold macroMomentumStressL2 macroMomentumStress
  split_ifs with h h'
  · let d := r (macroDiagonalIdx i)
    let D (k : Fin 3) := r (macroDiagonalIdx k)
    filter_upwards [Lp.coeFn_sub ((3 : ℝ) • d) (∑ k, D k),
      Lp.coeFn_smul (3 : ℝ) d, Lp.coeFn_finsetSum Finset.univ D] with x hx hy hz
    simp only [hx, hy, hz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, D, d]
  · exact EventuallyEq.rfl
  · exact EventuallyEq.rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- The stress is compatible with differences of the moments. -/
theorem macroMomentumStressL2_sub (r s : MacroMomentIdx → L) (i j : Fin 3) :
    macroMomentumStressL2 (fun k ↦ r k - s k) i j =
      macroMomentumStressL2 r i j - macroMomentumStressL2 s i j := by
  unfold macroMomentumStressL2
  split_ifs
  · simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  all_goals rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- The stress is square integrable in time when the moments are. -/
theorem memLp_macroMomentumStressL2 {ν : Measure ℝ} {r : MacroMomentIdx → ℝ → L}
    (hr : ∀ k, MemLp (r k) 2 ν) (i j : Fin 3) :
    MemLp (fun t ↦ macroMomentumStressL2 (fun k ↦ r k t) i j) 2 ν := by
  unfold macroMomentumStressL2
  by_cases h : j = i
  · simp only [h, ite_true]
    exact ((hr (macroDiagonalIdx i)).const_smul (3 : ℝ)).sub
      (memLp_finsetSum _ fun k _ ↦ hr (macroDiagonalIdx k))
  · simp only [h, ite_false]
    by_cases h' : j = i + 1
    · simp only [h', ite_true]
      exact hr (macroCyclicIdx i)
    · simp only [h', ite_false]
      exact hr (macroCyclicIdx j)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- The linear stress combination commutes with time primitives of the
total tested moments. -/
theorem ae_macroMomentumStressL2_primitive {a b : ℝ} {r p : MacroMomentIdx → ℝ → L}
    {r₀ : MacroMomentIdx → L} (i j : Fin 3)
    (hp : ∀ k, MemLp (p k) 2 (volume.restrict (Ioo a b)))
    (hPrim : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo a b), r k t = r₀ k + ∫ τ in a..t, p k τ) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      macroMomentumStressL2 (fun k ↦ r k t) i j = macroMomentumStressL2 r₀ i j +
        ∫ τ in a..t, macroMomentumStressL2 (fun k ↦ p k τ) i j := by
  filter_upwards [ae_all_iff.mpr hPrim, ae_restrict_mem (μ := (volume : Measure ℝ))
    measurableSet_Ioo]
    with t ht htI
  unfold macroMomentumStressL2
  by_cases h : j = i
  · simp only [h, ite_true, ht, smul_add, Finset.sum_add_distrib]
    have hI₀ (k : Fin 3) : IntegrableOn (p (macroDiagonalIdx k)) (Ioo a t) := by
      have h : IntegrableOn (p (macroDiagonalIdx k)) (Ioo a b) := (hp _).integrable one_le_two
      exact h.mono_set (Ioo_subset_Ioo_right htI.2.le)
    have hI (k : Fin 3) : IntervalIntegrable (p (macroDiagonalIdx k)) volume a t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le htI.1.le).mpr (hI₀ k)
    have hSub : (∫ x in a..t, (3 : ℝ) • p (macroDiagonalIdx i) x - ∑ k, p (macroDiagonalIdx k) x) =
        (3 : ℝ) • (∫ x in a..t, p (macroDiagonalIdx i) x) -
          ∑ k, ∫ x in a..t, p (macroDiagonalIdx k) x := by
      have hi₂ : IntervalIntegrable (fun x ↦ ∑ k, p (macroDiagonalIdx k) x) volume a t :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le htI.1.le).mpr
          (integrable_finsetSum _ fun k _ ↦ hI₀ k)
      have h := intervalIntegral.integral_sub ((hI i).smul (3 : ℝ)) hi₂
      change (∫ x in a..t, (3 : ℝ) • p (macroDiagonalIdx i) x - ∑ k, p (macroDiagonalIdx k) x) =
        (∫ x in a..t, (3 : ℝ) • p (macroDiagonalIdx i) x) -
          ∫ x in a..t, ∑ k, p (macroDiagonalIdx k) x at h
      rw [h, intervalIntegral.integral_smul, intervalIntegral.integral_finsetSum (fun k _ ↦ hI k)]
    rw [hSub]
    abel
  · simp only [h, ite_false]
    by_cases h' : j = i + 1
    · simp only [h', ite_true, ht]
    · simp only [h', ite_false, ht]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [InnerProductSpace ℝ E] in
/-- Taking the momentum stress preserves the weak spatial derivative. -/
theorem hasWeakLineDeriv_macroMomentumStressL2 [NormedSpace ℝ E] {r s : MacroMomentIdx → L} {d : E}
    (h : ∀ k, HasWeakLineDeriv μ ⊤ (r k : E → ℝ) d (s k : E → ℝ)) (i j : Fin 3) :
    HasWeakLineDeriv μ ⊤ (macroMomentumStressL2 r i j : E → ℝ) d
      (macroMomentumStressL2 s i j : E → ℝ) := by
  have hR := macroMomentumStressL2_apply_ae r i j
  have hS := macroMomentumStressL2_apply_ae s i j
  refine HasWeakLineDeriv.congr_ae ?_ (ae_restrict_of_ae hR.symm) (ae_restrict_of_ae hS.symm)
  unfold macroMomentumStress
  by_cases hij : j = i
  · simp only [hij, ite_true]
    exact ((h (macroDiagonalIdx i)).const_smul (3 : ℝ)).sub
      (hasWeakLineDeriv_finset_sum _ (fun k (_ : k ∈ Finset.univ) ↦ h (macroDiagonalIdx k)))
  · simp only [hij, ite_false]
    by_cases h' : j = i + 1
    · simpa only [h', ite_true] using h (macroCyclicIdx i)
    · simpa only [h', ite_false] using h (macroCyclicIdx j)

/-- Weak first derivatives in spatial L² suffice for the coercive
momentum stress identity. -/
theorem sum_inner_macroMomentumStressL2_ge {b : Fin 3 → L} (g S : Fin 3 → Fin 3 → L)
    (hB : ∀ i, MemWkp μ ⊤ 2 1 (b i : E → ℝ)) (d : Fin 3 → E)
    (hD : ∀ i j, HasWeakLineDeriv μ ⊤ (b i : E → ℝ) (d j) (g i j : E → ℝ))
    (hS : ∀ i j, (S i j : E → ℝ) =ᵐ[μ] fun x ↦
      g i j x + g j i x + if j = i then g i i x - ∑ k, g k k x else 0) :
    (∑ i, ∑ j, ‖g i j‖ ^ 2) ≤ ∑ i, ∑ j, ⟪S i j, g i j⟫ := by
  let D (i j : Fin 3) (x : E) := weakFDeriv μ ⊤ (b i : E → ℝ) x (d j)
  have hG (i j : Fin 3) : D i j =ᵐ[μ] g i j := by
    have h' := ((hB i).hasWeakFDeriv_weakFDeriv le_rfl).2 (d j)
    simpa only [restrict_top_eq] using h'.ae_eq (hD i j)
  have hInt := integral_macroMomentumStress_gradient hB d
  have he (i j : Fin 3) :
      ⟪S i j, g i j⟫ =
        ∫ x, (D i j x + D j i x + (if j = i then D i i x - ∑ k, D k k x else 0)) * D i j x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hS i j, hG i j, hG j i, ae_all_iff.mpr (fun k ↦ hG k k)] with x hx hij hji
      hdiag
    change ⟪S i j x, g i j x⟫ = _
    simp only [Real.inner_apply, hx, hij, hji, hdiag]
  have hn (i j : Fin 3) : (∫ x, D i j x ^ 2 ∂μ) = ‖g i j‖ ^ 2 := by
    calc
      _ = ∫ x, (g i j x) ^ 2 ∂μ :=
        integral_congr_ae ((hG i j).mono fun x hx ↦ congrArg (· ^ (2 : ℕ)) hx)
      _ = _ := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        simp only [Real.inner_apply, pow_two]
  simp_rw [he]
  change _ ≤ ∑ i, ∑ j, ∫ x,
    (D i j x + D j i x + (if j = i then D i i x - ∑ k, D k k x else 0)) * D i j x ∂μ
  rw [hInt]
  change _ ≤ (∑ i, ∑ j, ∫ x, D i j x ^ 2 ∂μ) + ∑ i, ∫ x, D i i x ^ 2 ∂μ
  simp_rw [hn]
  exact le_add_of_nonneg_right (by positivity)

end KineticTheory.Boltzmann
