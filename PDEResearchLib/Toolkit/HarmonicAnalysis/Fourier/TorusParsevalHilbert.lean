import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Parseval's identity on the torus for Hilbert-space-valued `L²` functions

Let `H` be a complex Hilbert space. On `UnitAddTorus d` with its normalized Haar measure, the
Fourier coefficients `mFourierCoeff f k = ∫ e^{-2πi⟪k, x⟫} f(x) dx ∈ H` of `f ∈ L²(𝕋ᵈ; H)` satisfy

  `Σₖ ‖f̂(k)‖² = ‖f‖²_{L²(𝕋ᵈ; H)}`.

Mathlib proves the scalar case `H = ℂ` (`UnitAddTorus.hasSum_sq_mFourierCoeff`) through the Hilbert
basis `UnitAddTorus.mFourierBasis`. Here `L²(𝕋ᵈ; H)` is written as the Hilbert sum of the closed
subspaces `{x ↦ e^{2πi⟪k, x⟫} h : h ∈ H}`, `k ∈ ℤᵈ`, without choosing a basis of `H`.

## Main definitions

* `UnitAddTorus.mFourierModeLp k : H →ₗᵢ[ℂ] L²(𝕋ᵈ; H)`, `h ↦ (x ↦ e^{2πi⟪k, x⟫} h)`.

## Main results

* `UnitAddTorus.isHilbertSum_mFourierModeLp`: `L²(𝕋ᵈ; H)` is the Hilbert sum of the
  `mFourierModeLp k`;
* `UnitAddTorus.inner_mFourierModeLp_left`: `⟪mFourierModeLp k h, f⟫ = ⟪h, f̂(k)⟫`;
* `UnitAddTorus.hasSum_sq_norm_mFourierCoeff`, `UnitAddTorus.tsum_enorm_sq_mFourierCoeff`:
  Parseval's identity `Σₖ ‖f̂(k)‖² = ‖f‖²`.

## Implementation notes

As in Mathlib's `Mathlib/Analysis/Fourier/AddCircleMulti.lean`, the normalized Haar measure on
`UnitAddCircle` is a local instance, so `volume` on `UnitAddTorus d` is a probability measure.
Density of the modes is reduced to the scalar case through the maps `g ↦ g • h`, and to
indicator functions through `MeasureTheory.Lp.induction`.
-/

open MeasureTheory Set Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

/-- The normalized Haar measure on `ℝ / ℤ`, as in Mathlib's `AddCircleMulti`. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- `(volume : Measure UnitAddCircle)` has total mass one. -/
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace PDEResLib

variable {d : Type*} [Fintype d]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The space of square-integrable functions `Lp ℂ 2 (volume : Measure (UnitAddTorus d))`. -/
local notation "L²ℂ" => Lp ℂ 2 (volume : Measure (UnitAddTorus d))
/-- The space of square-integrable functions `Lp H 2 (volume : Measure (UnitAddTorus d))`. -/
local notation "L²H" => Lp H 2 (volume : Measure (UnitAddTorus d))

omit [CompleteSpace H] in
/-- `⟪g • h, g' • h'⟫ = ⟪g, g'⟫ ⟪h, h'⟫` for `g, g' ∈ L²(𝕋ᵈ)` and `h, h' ∈ H`. -/
private theorem inner_toSpanSingleton_compLp (g g' : L²ℂ) (h h' : H) :
    ⟪(ContinuousLinearMap.toSpanSingleton ℂ h).compLp g,
      (ContinuousLinearMap.toSpanSingleton ℂ h').compLp g'⟫_ℂ = ⟪g, g'⟫_ℂ * ⟪h, h'⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ h).coeFn_compLp g,
    (ContinuousLinearMap.toSpanSingleton ℂ h').coeFn_compLp g'] with x hx hx'
  rw [hx, hx', ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.toSpanSingleton_apply, inner_smul_left, inner_smul_right,
    RCLike.inner_apply, ← mul_assoc, mul_comm (conj (g x))]

/-- The Fourier mode `h ↦ (x ↦ e^{2πi⟪k, x⟫} h)` as a linear isometry `H → L²(𝕋ᵈ; H)`. -/
def _root_.UnitAddTorus.mFourierModeLp (k : d → ℤ) : H →ₗᵢ[ℂ] L²H :=
  LinearMap.isometryOfInner
    { toFun := fun h => (ContinuousLinearMap.toSpanSingleton ℂ h).compLp
        (UnitAddTorus.mFourierLp 2 k)
      map_add' := fun h h' => by
        rw [ContinuousLinearMap.toSpanSingleton_add, ContinuousLinearMap.add_compLp]
      map_smul' := fun c h => by
        rw [ContinuousLinearMap.toSpanSingleton_smul, ContinuousLinearMap.smul_compLp]
        rfl }
    fun h h' => by
      change ⟪(ContinuousLinearMap.toSpanSingleton ℂ h).compLp _,
        (ContinuousLinearMap.toSpanSingleton ℂ h').compLp _⟫_ℂ = _
      rw [inner_toSpanSingleton_compLp, inner_self_eq_norm_sq_to_K,
        UnitAddTorus.orthonormal_mFourier.1 k]
      simp

omit [CompleteSpace H] in
/-- `UnitAddTorus.mFourierModeLp k h` equals `(ContinuousLinearMap.toSpanSingleton ℂ h).compLp
(UnitAddTorus.mFourierLp 2 k)`. -/
theorem _root_.UnitAddTorus.mFourierModeLp_apply (k : d → ℤ) (h : H) :
    UnitAddTorus.mFourierModeLp k h =
      (ContinuousLinearMap.toSpanSingleton ℂ h).compLp (UnitAddTorus.mFourierLp 2 k) :=
  rfl

/-- Pairing a Fourier mode with `f ∈ L²(𝕋ᵈ; H)` gives the Fourier coefficient:
`⟪mFourierModeLp k h, f⟫ = ⟪h, f̂(k)⟫`. -/
theorem _root_.UnitAddTorus.inner_mFourierModeLp_left (k : d → ℤ) (h : H) (f : L²H) :
    ⟪UnitAddTorus.mFourierModeLp k h, f⟫_ℂ = ⟪h, UnitAddTorus.mFourierCoeff (⇑f) k⟫_ℂ := by
  have hint : Integrable (fun x => UnitAddTorus.mFourier (-k) x • f x) := by
    refine ((Lp.memLp f).integrable one_le_two).norm.mono'
      ((UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable f)) (ae_of_all _ fun x => ?_)
    rw [norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    exact ((UnitAddTorus.mFourier (-k)).norm_coe_le_norm x).trans
      UnitAddTorus.mFourier_norm.le
  rw [UnitAddTorus.mFourierModeLp_apply, L2.inner_def, UnitAddTorus.mFourierCoeff,
    ← innerSL_apply_apply ℂ, ← (innerSL ℂ h).integral_comp_comm hint]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ h).coeFn_compLp
    (UnitAddTorus.mFourierLp 2 k), UnitAddTorus.coeFn_mFourierLp 2 k] with x hx hk
  rw [hx, hk, ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, inner_smul_left,
    inner_smul_right, UnitAddTorus.mFourier_neg]

omit [CompleteSpace H] in
/-- The Fourier modes for different frequencies are orthogonal. -/
theorem _root_.UnitAddTorus.orthogonalFamily_mFourierModeLp :
    OrthogonalFamily ℂ (fun _ : d → ℤ => H) UnitAddTorus.mFourierModeLp := by
  intro k l hkl h h'
  change ⟪(ContinuousLinearMap.toSpanSingleton ℂ h).compLp _,
    (ContinuousLinearMap.toSpanSingleton ℂ h').compLp _⟫_ℂ = 0
  rw [inner_toSpanSingleton_compLp, UnitAddTorus.orthonormal_mFourier.2 hkl, zero_mul]

omit [CompleteSpace H] in
/-- The Fourier modes span a dense subspace of `L²(𝕋ᵈ; H)`. -/
theorem _root_.UnitAddTorus.top_le_closure_iSup_range_mFourierModeLp :
    ⊤ ≤ (⨆ k : d → ℤ, LinearMap.range
      (UnitAddTorus.mFourierModeLp (H := H) k).toLinearMap).topologicalClosure := by
  set S := ⨆ k : d → ℤ, LinearMap.range (UnitAddTorus.mFourierModeLp (H := H) k).toLinearMap
  set K := S.topologicalClosure
  have hscalar (h : H) (g : L²ℂ) : (ContinuousLinearMap.toSpanSingleton ℂ h).compLp g ∈ K := by
    let T : L²ℂ →L[ℂ] L²H := (ContinuousLinearMap.toSpanSingleton ℂ h).compLpL 2 volume
    let P : Submodule ℂ L²ℂ := K.comap (T : L²ℂ →ₗ[ℂ] L²H)
    have hspan : span ℂ (range (UnitAddTorus.mFourierLp (d := d) 2)) ≤ P := by
      refine span_le.2 ?_
      rintro _ ⟨k, rfl⟩
      refine S.le_topologicalClosure ?_
      exact (le_iSup (fun k => LinearMap.range
        (UnitAddTorus.mFourierModeLp (H := H) k).toLinearMap) k) ⟨h, rfl⟩
    have hclosed : IsClosed (P : Set L²ℂ) :=
      S.isClosed_topologicalClosure.preimage T.continuous
    have htop := (Submodule.topologicalClosure_minimal _ hspan hclosed)
    rw [UnitAddTorus.span_mFourierLp_closure_eq_top (by simp)] at htop
    exact htop (Submodule.mem_top (x := g))
  intro f _
  refine Lp.induction (p := 2) ENNReal.ofNat_ne_top (motive := fun f => f ∈ K) ?_ ?_ ?_ f
  · intro c s hs hμs
    convert hscalar c (indicatorConstLp 2 hs hμs.ne (1 : ℂ)) using 1
    rw [Lp.simpleFunc.coe_indicatorConst]
    refine Lp.ext ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c),
      (ContinuousLinearMap.toSpanSingleton ℂ c).coeFn_compLp
        (indicatorConstLp 2 hs hμs.ne (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := (1 : ℂ))] with
      x hx hTx h1x
    rw [hx, hTx, h1x, ContinuousLinearMap.toSpanSingleton_apply]
    by_cases hxs : x ∈ s <;> simp [hxs]
  · exact fun _ _ _ _ _ hf hg => K.add_mem hf hg
  · exact S.isClosed_topologicalClosure

/-- `L²(𝕋ᵈ; H)` is the Hilbert sum of the Fourier modes `x ↦ e^{2πi⟪k, x⟫} h`, `k ∈ ℤᵈ`. -/
theorem _root_.UnitAddTorus.isHilbertSum_mFourierModeLp :
    IsHilbertSum ℂ (fun _ : d → ℤ => H) UnitAddTorus.mFourierModeLp :=
  IsHilbertSum.mk UnitAddTorus.orthogonalFamily_mFourierModeLp
    UnitAddTorus.top_le_closure_iSup_range_mFourierModeLp

/-- The coordinates of `f ∈ L²(𝕋ᵈ; H)` in the Hilbert sum of Fourier modes are its Fourier
coefficients. -/
theorem _root_.UnitAddTorus.isHilbertSum_mFourierModeLp_linearIsometryEquiv_apply (f : L²H)
    (k : d → ℤ) :
    UnitAddTorus.isHilbertSum_mFourierModeLp.linearIsometryEquiv f k =
      UnitAddTorus.mFourierCoeff (⇑f) k := by
  classical
  set L := (UnitAddTorus.isHilbertSum_mFourierModeLp (d := d) (H := H)).linearIsometryEquiv
  refine ext_inner_left ℂ fun h => ?_
  rw [show ⟪h, L f k⟫_ℂ = ⟪lp.single 2 k h, L f⟫_ℂ from (lp.inner_single_left k h (L f)).symm,
    ← L.apply_symm_apply (lp.single 2 k h), L.inner_map_map,
    IsHilbertSum.linearIsometryEquiv_symm_apply_single,
    UnitAddTorus.inner_mFourierModeLp_left]

/-- **Parseval's identity** for `f ∈ L²(𝕋ᵈ; H)`: `Σₖ ‖f̂(k)‖² = ‖f‖²`. -/
theorem _root_.UnitAddTorus.hasSum_sq_norm_mFourierCoeff (f : L²H) :
    HasSum (fun k => ‖UnitAddTorus.mFourierCoeff (⇑f) k‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num)
    (UnitAddTorus.isHilbertSum_mFourierModeLp.linearIsometryEquiv f)
  simpa [UnitAddTorus.isHilbertSum_mFourierModeLp_linearIsometryEquiv_apply,
    Real.rpow_natCast] using h

/-- **Parseval's identity** for `f ∈ L²(𝕋ᵈ; H)` in `ℝ≥0∞`: `Σₖ ‖f̂(k)‖ₑ² = ‖f‖ₑ²`. -/
theorem _root_.UnitAddTorus.tsum_enorm_sq_mFourierCoeff (f : L²H) :
    ∑' k, ‖UnitAddTorus.mFourierCoeff (⇑f) k‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
  have h := UnitAddTorus.hasSum_sq_norm_mFourierCoeff f
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, h.tsum_eq] using
    (ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) h.summable).symm

end PDEResLib
