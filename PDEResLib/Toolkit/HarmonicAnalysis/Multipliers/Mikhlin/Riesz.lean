import PDEResLib.Toolkit.HarmonicAnalysis.Riesz.RieszTransform
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Mikhlin.LpOperator

/-!
# Riesz transforms and the Leray projection on `L^p`

The Riesz symbols `−i ξ_j / |ξ|` (`RieszTransform.rieszSymbol`), their smoothness off `0`
(`contDiffAt_rieszSymbol`), their order-`0` symbol property (`exists_isSymbolZero_rieszSymbol`)
and the `L²` Riesz transforms `RieszTransform.riesz` are in
`Toolkit/HarmonicAnalysis/RieszTransform.lean`; the two symbol facts are re-exported here under
their old names `Mikhlin.contDiffAt_rieszSymbol`, `Mikhlin.exists_isSymbolZero_rieszSymbol`.

For `n ≥ 1` and `1 < p < ∞`:

* `isLpMultiplier_riesz` — the Riesz symbols are `L^p` multipliers with a common constant, by the
  Mikhlin theorem (they are symbols of order `0`);
* `riesz` — the Riesz transform `R_j : L^p →L L^p`, with `coeFn_riesz_toLp`
  (`R_j F = 𝓕⁻(−i ξ_j/|ξ| · 𝓕 F)` on Schwartz `F`) and `norm_riesz_le`;
* `riesz_two_eq_rieszCLM` / `riesz_two_apply` — for `p = 2` it is the `L²` Riesz transform
  `RieszTransform.rieszCLM` / `RieszTransform.riesz` (both are continuous and agree on the dense
  subspace of Schwartz functions, where both equal `𝓕⁻(−i ξ_j/|ξ| · 𝓕 F)`);
* `isLpMultiplier_leray` — the Leray projection symbols `δ_{jk} − ξ_jξ_k/|ξ|²` are `L^p`
  multipliers. The `ξ_jξ_k/|ξ|²` part reuses the existing bound
  `BoundedMultiplierLp.exists_eLpNorm_symbol_le`, and `δ_{jk}` is Fourier inversion;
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
  ⟨h.integrable, fun F => (h.bound F).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCC') _)⟩

/-! ### Riesz transforms -/

/- The smoothness and symbol-class facts for the Riesz symbols live in `RieszTransform`; their
old names in `Mikhlin` are kept as aliases. -/
export RieszTransform (contDiffAt_rieszSymbol exists_isSymbolZero_rieszSymbol)

open RieszTransform (rieszSymbol rieszCLM rieszCLM_apply)

/-- The Riesz symbols are `L^p` multipliers with a common constant. -/
theorem isLpMultiplier_riesz (hn : 0 < n) {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : Fin n, IsLpMultiplier p (rieszSymbol j).m C := by
  have hj : ∀ j : Fin n, ∃ C : ℝ, 0 ≤ C ∧ IsLpMultiplier p (rieszSymbol j).m C := by
    intro j
    obtain ⟨A, hA⟩ := exists_isSymbolZero_rieszSymbol j (n + 2)
    obtain ⟨C, hC0, hC⟩ := exists_isLpMultiplier hn hp1 hp2 A
    exact ⟨C, hC0, hC _ (fun ξ hξ => contDiffAt_rieszSymbol j hξ) hA⟩
  choose C hC0 hC using hj
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC0 j, fun j => (hC j).mono ?_⟩
  exact Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ j)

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
      𝓕⁻ (fun w => (rieszSymbol j).m w * 𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ) w) :=
  ((isLpMultiplier_riesz hn hp1 hp2).choose_spec.2 j).coeFn_lpCLM_toLp hp2 F

/-- The Riesz transforms are bounded on `L^p` with a common constant. -/
theorem norm_riesz_le (hn : 0 < n) (hp1 : 1 < p) (hp2 : p ≠ ⊤) :
    ∃ C : ℝ, ∀ j : Fin n, ‖riesz hn hp1 hp2 j‖ ≤ C :=
  ⟨_, fun j => ((isLpMultiplier_riesz hn hp1 hp2).choose_spec.2 j).norm_lpCLM_le hp2⟩

/-- **For `p = 2` the `L^p` Riesz transform is the `L²` Riesz transform**, as continuous linear
maps: both are continuous on `L²` and agree with `𝓕⁻(−i ξ_j/|ξ| · 𝓕 F)` on the dense subspace of
Schwartz functions. -/
theorem riesz_two_eq_rieszCLM (hn : 0 < n) (hp1 : 1 < (2 : ℝ≥0∞)) (hp2 : (2 : ℝ≥0∞) ≠ ⊤)
    (j : Fin n) : riesz hn hp1 hp2 j = rieszCLM j := by
  ext1 f
  refine (IsLpMultiplier.denseRange_toLp (V := EuclideanSpace ℝ (Fin n)) hp2).induction_on
    (p := fun f => riesz hn hp1 hp2 j f = rieszCLM j f) f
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
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  simp only [leraySymbol, CZLaplacianSchwartz.symbol, rieszSymbol, hsq]
  split_ifs <;> push_cast <;> field_simp <;> rw [Complex.I_sq] <;> ring

theorem fourierInv_fourier_coe (F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    𝓕⁻ (𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ)) = F := by
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
    FourierTransform.fourierInv_fourier_eq]

/-- The Leray symbols are `L^p` multipliers with a common constant (reusing the bound for
`ξ_jξ_k/|ξ|²`). -/
theorem isLpMultiplier_leray (hn : 0 < n) {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j k : Fin n, IsLpMultiplier p (leraySymbol j k) C := by
  have hjk : ∀ j k : Fin n, ∃ C : ℝ, 0 ≤ C ∧ IsLpMultiplier p (leraySymbol j k) C := by
    intro j k
    obtain ⟨C, hC⟩ := BoundedMultiplierLp.exists_eLpNorm_symbol_le hn j k hp1 hp2
    set s := CZLaplacianSchwartz.symbol j k with hs
    have hsm : Measurable s := BoundedMultiplierLp.measurable_symbol j k
    have hsb : ∀ w, |s w| ≤ 1 := CZLaplacianSchwartz.abs_symbol_le_one j k
    set δ : ℝ := if j = k then 1 else 0 with hδ
    have hδb : |δ| ≤ 1 := by rw [hδ]; split_ifs <;> simp
    have hlb : ∀ w, |δ - s w| ≤ 2 := fun w =>
      (abs_sub _ _).trans (by linarith [hsb w])
    have hlm : Measurable fun w => δ - s w := measurable_const.sub hsm
    refine ⟨1 + max C 0, by positivity,
      ⟨fun F => integrable_mul_fourier hlm hlb F, fun F => ?_⟩⟩
    have hFi : Integrable (𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ)) := by
      rw [← SchwartzMap.fourier_coe]; exact (𝓕 F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).integrable
    have hsi := integrable_mul_fourier hsm hsb F
    have hsplit : 𝓕⁻ (fun w => leraySymbol j k w * 𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ) w) =
        (δ : ℂ) • (F : EuclideanSpace ℝ (Fin n) → ℂ) -
          𝓕⁻ (fun w => ((s w : ℝ) : ℂ) * 𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ) w) := by
      have hfun : (fun w => leraySymbol j k w * 𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ) w) =
          (δ : ℂ) • 𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ) -
            fun w => ((s w : ℝ) : ℂ) * 𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ) w := by
        funext w
        simp only [leraySymbol, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hδ, hs]
        push_cast
        ring
      rw [hfun, SymbolZeroKernel.fourierInv_sub (hFi.smul _) hsi, fourierInv_const_smul,
        fourierInv_fourier_coe]
    rw [hsplit]
    have hδF : eLpNorm ((δ : ℂ) • (F : EuclideanSpace ℝ (Fin n) → ℂ)) p volume ≤
        eLpNorm (F : EuclideanSpace ℝ (Fin n) → ℂ) p volume := by
      rw [eLpNorm_const_smul]
      refine mul_le_of_le_one_left bot_le ?_
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_one.mpr hδb
    calc eLpNorm ((δ : ℂ) • (F : EuclideanSpace ℝ (Fin n) → ℂ) -
          𝓕⁻ (fun w => ((s w : ℝ) : ℂ) * 𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ) w)) p volume
        ≤ eLpNorm ((δ : ℂ) • (F : EuclideanSpace ℝ (Fin n) → ℂ)) p volume +
            eLpNorm (𝓕⁻ (fun w => ((s w : ℝ) : ℂ) *
              𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ) w)) p volume :=
          eLpNorm_sub_le (F.continuous.aestronglyMeasurable.const_smul _)
            (FourierCutoffApproxIdentity.continuous_fourierInv hsi).aestronglyMeasurable
            hp1.le
      _ ≤ eLpNorm (F : EuclideanSpace ℝ (Fin n) → ℂ) p volume +
            ENNReal.ofReal (max C 0) * eLpNorm (F : EuclideanSpace ℝ (Fin n) → ℂ) p volume :=
          add_le_add hδF ((hC F).trans
            (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _))
      _ = ENNReal.ofReal (1 + max C 0) * eLpNorm (F : EuclideanSpace ℝ (Fin n) → ℂ) p volume := by
          rw [ENNReal.ofReal_add zero_le_one (le_max_right _ _), ENNReal.ofReal_one, add_mul,
            one_mul]
  choose C hC0 hC using hjk
  refine ⟨∑ j, ∑ k, C j k, Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hC0 j k,
    fun j k => (hC j k).mono ?_⟩
  calc C j k ≤ ∑ k', C j k' := Finset.single_le_sum (fun i _ => hC0 j i) (Finset.mem_univ k)
    _ ≤ ∑ j', ∑ k', C j' k' := Finset.single_le_sum (f := fun j' => ∑ k', C j' k')
        (fun i _ => Finset.sum_nonneg fun k' _ => hC0 i k') (Finset.mem_univ j)

/-- The component `P_{jk}` of the Leray projection on `L^p`, `1 < p < ∞`. -/
def leray (hn : 0 < n) (hp1 : 1 < p) (hp2 : p ≠ ⊤) (j k : Fin n) :
    Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  ((isLpMultiplier_leray hn hp1 hp2).choose_spec.2 j k).lpCLM

/-- On Schwartz functions, `P_{jk} F = 𝓕⁻((δ_{jk} − ξ_jξ_k/|ξ|²) 𝓕 F)`. -/
theorem coeFn_leray_toLp (hn : 0 < n) (hp1 : 1 < p) (hp2 : p ≠ ⊤) (j k : Fin n)
    (F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    leray hn hp1 hp2 j k (F.toLp p) =ᵐ[volume]
      𝓕⁻ (fun w => leraySymbol j k w * 𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ) w) :=
  ((isLpMultiplier_leray hn hp1 hp2).choose_spec.2 j k).coeFn_lpCLM_toLp hp2 F

/-- The Leray components are bounded on `L^p` with a common constant. -/
theorem norm_leray_le (hn : 0 < n) (hp1 : 1 < p) (hp2 : p ≠ ⊤) :
    ∃ C : ℝ, ∀ j k : Fin n, ‖leray hn hp1 hp2 j k‖ ≤ C :=
  ⟨_, fun j k => ((isLpMultiplier_leray hn hp1 hp2).choose_spec.2 j k).norm_lpCLM_le hp2⟩

end Mikhlin
