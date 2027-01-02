import PDEResLib.Toolkit.HarmonicAnalysis.Riesz.RieszTransform
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Mikhlin.LpOperator

/-!
# Riesz transforms and the Leray projection on `L^p`

The Riesz symbols `−i ξ_j / |ξ|` (`RieszTransform.rieszSymbol`), their smoothness off `0`
(`contDiffAt_rieszSymbol`), their order-`0` symbol property (`exists_isSymbolZero_rieszSymbol`)
and the `L²` Riesz transforms `RieszTransform.riesz` are in
`Toolkit/HarmonicAnalysis/RieszTransform.lean`; the two symbol facts are re-exported here under
their old names `RieszTransform.contDiffAt_rieszSymbol`,
`RieszTransform.exists_isSymbolZero_rieszSymbol`.

For `n ≥ 1` and `1 < p < ∞`:

* `isLpMultiplier_riesz` — the Riesz symbols are `L^p` multipliers with a common constant, by the
  Mikhlin theorem (they are symbols of order `0`);
* `riesz` — the Riesz transform `R_j : L^p →L L^p`, with `coeFn_riesz_toLp`
  (`R_j F = 𝓕⁻(−i ξ_j/|ξ| · 𝓕 F)` on Schwartz `F`) and `norm_riesz_le`;
* `riesz_two_eq_rieszCLM` / `riesz_two_apply` — for `p = 2` it is the `L²` Riesz transform
  `RieszTransform.rieszCLM` / `RieszTransform.riesz` (both are continuous and agree on the dense
  subspace of Schwartz functions, where both equal `𝓕⁻(−i ξ_j/|ξ| · 𝓕 F)`);
* `isLpMultiplier_leray` — the Leray projection symbols `δ_{jk} − ξ_jξ_k/|ξ|²` are `L^p`
  multipliers, by the Mikhlin theorem (they are homogeneous of degree `0`);
* `leray` — the components `P_{jk} : L^p →L L^p` of the Leray projection
  `(P u)_j = ∑_k P_{jk} u_k`, with `coeFn_leray_toLp` and `norm_leray_le`;
* `leraySymbol_eq` — the symbol identity `δ_{jk} − ξ_jξ_k/|ξ|² = δ_{jk} + r_j(ξ) r_k(ξ)` with the
  Riesz symbols `r_j`, i.e. `P = I + R ⊗ R` on the symbol level.

The operator identity `P_{jk} = δ_{jk} + R_j R_k` on `L^p` is not proved here: it needs the
composition rule `T_a T_b = T_{ab}` for the `L^p` extensions, which is not yet available.
-/

open MeasureTheory Filter Topology SymbolClassZero
open scoped FourierTransform ENNReal SchwartzMap ContDiff

noncomputable section

namespace Mikhlin

variable {n : ℕ}

/-- Enlarging the constant of an `L^p` multiplier. -/
theorem IsLpMultiplier.mono {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p : ℝ≥0∞} {m : V → ℂ} {C C' : ℝ}
    (h : IsLpMultiplier p m C) (hCC' : C ≤ C') : IsLpMultiplier p m C' :=
  ⟨h.integrable, fun F ↦ (h.bound F).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCC') _)⟩

/-! ### Riesz transforms -/

/- The smoothness and symbol-class facts for the Riesz symbols live in `RieszTransform`; their
old names in `Mikhlin` are kept as aliases. -/
export RieszTransform (contDiffAt_rieszSymbol exists_isSymbolZero_rieszSymbol)

/-- A finite family of `Lᵖ` multipliers has a common constant. -/
theorem IsLpMultiplier.exists_forall_of_finite {ι V : Type*} [Finite ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {p : ℝ≥0∞} {m : ι → V → ℂ} (h : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ IsLpMultiplier p (m i) C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, IsLpMultiplier p (m i) C := by
  choose C hC0 hC using h
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  exact ⟨max B 0, le_max_right _ _, fun i ↦ (hC i).mono ((hB ⟨i, rfl⟩).trans (le_max_left _ _))⟩

open RieszTransform (rieszSymbol rieszCLM rieszCLM_apply)

/-- The Riesz symbols are `L^p` multipliers with a common constant. -/
theorem isLpMultiplier_riesz (hn : 0 < n) {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : Fin n, IsLpMultiplier p (rieszSymbol j).m C := by
  refine IsLpMultiplier.exists_forall_of_finite fun j ↦ ?_
  obtain ⟨A, hA⟩ := exists_isSymbolZero_rieszSymbol j (n + 2)
  obtain ⟨C, hC0, hC⟩ := exists_isLpMultiplier hn hp1 hp2 A
  exact ⟨C, hC0, hC _ (fun ξ hξ ↦ contDiffAt_rieszSymbol j hξ) hA⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Riesz transform `R_j` on `L^p`, `1 < p < ∞`. -/
def riesz (hn : 0 < n) (hp1 : 1 < p) (hp2 : p ≠ ⊤) (j : Fin n) :
    Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  ((isLpMultiplier_riesz hn hp1 hp2).choose_spec.2 j).lpCLM

/-- On Schwartz functions, `R_j F = 𝓕⁻(−i ξ_j/|ξ| · 𝓕 F)`. -/
theorem coeFn_riesz_toLp (hn : 0 < n) (hp1 : 1 < p) (hp2 : p ≠ ⊤) (j : Fin n)
    (F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    riesz hn hp1 hp2 j (F.toLp p) =ᵐ[volume]
      𝓕⁻ (fun w ↦ (rieszSymbol j).m w * 𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ) w) :=
  ((isLpMultiplier_riesz hn hp1 hp2).choose_spec.2 j).coeFn_lpCLM_toLp hp2 F

/-- The Riesz transforms are bounded on `L^p` with a common constant. -/
theorem norm_riesz_le (hn : 0 < n) (hp1 : 1 < p) (hp2 : p ≠ ⊤) :
    ∃ C : ℝ, ∀ j : Fin n, ‖riesz hn hp1 hp2 j‖ ≤ C :=
  ⟨_, fun j ↦ ((isLpMultiplier_riesz hn hp1 hp2).choose_spec.2 j).norm_lpCLM_le hp2⟩

/-- **For `p = 2` the `L^p` Riesz transform is the `L²` Riesz transform**, as continuous linear
maps: both are continuous on `L²` and agree with `𝓕⁻(−i ξ_j/|ξ| · 𝓕 F)` on the dense subspace of
Schwartz functions. -/
theorem riesz_two_eq_rieszCLM (hn : 0 < n) (hp1 : 1 < (2 : ℝ≥0∞)) (hp2 : (2 : ℝ≥0∞) ≠ ⊤)
    (j : Fin n) : riesz hn hp1 hp2 j = rieszCLM j := by
  ext1 f
  refine (IsLpMultiplier.denseRange_toLp (V := EuclideanSpace ℝ (Fin n)) hp2).induction_on
    (p := fun f ↦ riesz hn hp1 hp2 j f = rieszCLM j f) f
    (isClosed_eq (riesz hn hp1 hp2 j).continuous (rieszCLM j).continuous) ?_
  intro F
  simp only [ContinuousLinearMap.coe_coe, SchwartzMap.toLpCLM_apply, rieszCLM_apply]
  exact Lp.ext ((coeFn_riesz_toLp hn hp1 hp2 j F).trans (RieszTransform.coeFn_riesz_toLp j F).symm)

/-- For `p = 2`, `Mikhlin.riesz` applied to `f ∈ L²` is the `L²` Riesz transform
`RieszTransform.riesz j f`. -/
theorem riesz_two_apply (hn : 0 < n) (hp1 : 1 < (2 : ℝ≥0∞)) (hp2 : (2 : ℝ≥0∞) ≠ ⊤) (j : Fin n)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    riesz hn hp1 hp2 j f = RieszTransform.riesz j f := by
  rw [riesz_two_eq_rieszCLM, rieszCLM_apply]

/-! ### The Leray projection -/

/-- The symbol `δ_{jk} − ξ_jξ_k/|ξ|²` of the Leray projection. -/
def leraySymbol (j k : Fin n) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (((if j = k then 1 else 0) - CZLaplacianSchwartz.symbol j k ξ : ℝ) : ℂ)

/-- **`P = I + R ⊗ R`** on the symbol level: `δ_{jk} − ξ_jξ_k/|ξ|² = δ_{jk} + r_j(ξ) r_k(ξ)`. -/
theorem leraySymbol_eq (j k : Fin n) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    leraySymbol j k ξ =
      (if j = k then 1 else 0) + (rieszSymbol j).m ξ * (rieszSymbol k).m ξ := by
  have hn0 : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hξ
  have hsq : ∑ i, ξ i ^ 2 = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  simp only [leraySymbol, CZLaplacianSchwartz.symbol, rieszSymbol, hsq]
  split_ifs <;> push_cast <;> field_simp <;> rw [Complex.I_sq] <;> ring

/-- Fourier inversion for Schwartz functions. -/
theorem fourierInv_fourier_coe (F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    𝓕⁻ (𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ)) = F := by
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
    FourierTransform.fourierInv_fourier_eq]

/-- The Leray symbols are `L^p` multipliers with a common constant. -/
theorem isLpMultiplier_leray (hn : 0 < n) {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j k : Fin n, IsLpMultiplier p (leraySymbol j k) C := by
  obtain ⟨C, hC0, hC⟩ := IsLpMultiplier.exists_forall_of_finite (p := p)
    (m := fun q : Fin n × Fin n ↦ leraySymbol q.1 q.2) fun ⟨j, k⟩ ↦ by
      have hsm {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) : ContDiffAt ℝ ∞ (leraySymbol j k) ξ :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
          (contDiffAt_const.sub (CZLaplacianSchwartz.contDiffAt_symbol j k hξ))
      obtain ⟨A, hA⟩ := isSymbolZero_of_homogeneous (a := leraySymbol j k) (n + 2)
        (fun ξ hξ ↦ ((hsm hξ).of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt)
        fun t ht ξ ↦ by rw [leraySymbol, leraySymbol, CZLaplacianSchwartz.symbol_smul j k ht.ne']
      obtain ⟨C, hC0, hC⟩ := exists_isLpMultiplier hn hp1 hp2 A
      exact ⟨C, hC0, hC _ (fun ξ hξ ↦ hsm hξ) hA⟩
  exact ⟨C, hC0, fun j k ↦ hC (j, k)⟩

/-- The component `P_{jk}` of the Leray projection on `L^p`, `1 < p < ∞`. -/
def leray (hn : 0 < n) (hp1 : 1 < p) (hp2 : p ≠ ⊤) (j k : Fin n) :
    Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  ((isLpMultiplier_leray hn hp1 hp2).choose_spec.2 j k).lpCLM

/-- On Schwartz functions, `P_{jk} F = 𝓕⁻((δ_{jk} − ξ_jξ_k/|ξ|²) 𝓕 F)`. -/
theorem coeFn_leray_toLp (hn : 0 < n) (hp1 : 1 < p) (hp2 : p ≠ ⊤) (j k : Fin n)
    (F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    leray hn hp1 hp2 j k (F.toLp p) =ᵐ[volume]
      𝓕⁻ (fun w ↦ leraySymbol j k w * 𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ) w) :=
  ((isLpMultiplier_leray hn hp1 hp2).choose_spec.2 j k).coeFn_lpCLM_toLp hp2 F

/-- The Leray components are bounded on `L^p` with a common constant. -/
theorem norm_leray_le (hn : 0 < n) (hp1 : 1 < p) (hp2 : p ≠ ⊤) :
    ∃ C : ℝ, ∀ j k : Fin n, ‖leray hn hp1 hp2 j k‖ ≤ C :=
  ⟨_, fun j k ↦ ((isLpMultiplier_leray hn hp1 hp2).choose_spec.2 j k).norm_lpCLM_le hp2⟩

end Mikhlin
