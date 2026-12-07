import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.TorusParsevalHilbert
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Torus.Embedding

/-! # The Hilbert-valued torus embedding used in AMSY Proposition 3.4 -/

open MeasureTheory PDEResLib
open scoped ENNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : Type*} [Fintype d] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The space of square-integrable functions `Lp H 2 (volume : Measure (UnitAddTorus d))`. -/
local notation "L²" => Lp H 2 (volume : Measure (UnitAddTorus d))

/-- The continuous torus function consisting of a single Fourier mode with amplitude `u`. -/
private def continuousMode (n : d → ℤ) (u : H) : C(UnitAddTorus d, H) where
  toFun := fun x => UnitAddTorus.mFourier n x • u
  continuous_toFun := (UnitAddTorus.mFourier n).continuous.smul continuous_const

omit [CompleteSpace H] in
/-- The norm of `continuousMode n u` is bounded above by the norm of `u`. -/
private theorem norm_continuousMode_le (n : d → ℤ) (u : H) :
    ‖continuousMode n u‖ ≤ ‖u‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
  have h : ‖UnitAddTorus.mFourier n x‖ ≤ 1 := by
    simpa only [UnitAddTorus.mFourier_norm] using
      ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier n) x
  exact (norm_smul _ _).le.trans (mul_le_of_le_one_left (norm_nonneg _) h)

omit [CompleteSpace H] in
/-- `ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus d)) ℂ (continuousMode n u)` equals
`UnitAddTorus.mFourierModeLp n u`. -/
private theorem toLp_continuousMode (n : d → ℤ) (u : H) :
    ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus d)) ℂ (continuousMode n u) =
      UnitAddTorus.mFourierModeLp n u := by
  apply Lp.ext
  rw [UnitAddTorus.mFourierModeLp_apply]
  filter_upwards [ContinuousMap.coeFn_toLp volume (𝕜 := ℂ) (p := 2) (continuousMode n u),
    (ContinuousLinearMap.toSpanSingleton ℂ u).coeFn_compLp (UnitAddTorus.mFourierLp 2 n),
    UnitAddTorus.coeFn_mFourierLp 2 n] with x hx hx' hx''
  rw [hx, hx', hx'', ContinuousLinearMap.toSpanSingleton_apply]
  rfl

/-- Hilbert-valued Sobolev embedding on the normalized torus. The scalar
Sobolev constant also bounds the continuous representative in the Hilbert-valued case. -/
theorem exists_continuousMap_of_summable_spatialSobolev {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s) (f : L²)
    (hf : Summable fun n : d → ℤ =>
      TorusSobolev.bracket n ^ (2 * s) * ‖UnitAddTorus.mFourierCoeff (⇑f) n‖ ^ 2) :
    ∃ u : C(UnitAddTorus d, H), (f : UnitAddTorus d → H) =ᵐ[volume] u ∧
      ‖u‖ ≤ TorusSobolev.sobolevConst d s *
        Real.sqrt (∑' n : d → ℤ,
          TorusSobolev.bracket n ^ (2 * s) * ‖UnitAddTorus.mFourierCoeff (⇑f) n‖ ^ 2) := by
  classical
  let c (n : d → ℤ) := UnitAddTorus.mFourierCoeff (⇑f) n
  let b (n : d → ℤ) : ℂ := (‖c n‖ : ℝ)
  have hb (n : d → ℤ) : ‖b n‖ = ‖c n‖ := by simp [b]
  let v : TorusSobolev d s := TorusSobolev.ofCoeff b (by simpa only [hb] using hf)
  have hc (n : d → ℤ) : ‖v.coeff n‖ = ‖c n‖ := by
    rw [show v.coeff n = b n from TorusSobolev.coeff_ofCoeff _ _ _, hb]
  have hv : ‖v‖ =
      Real.sqrt (∑' n : d → ℤ, TorusSobolev.bracket n ^ (2 * s) * ‖c n‖ ^ 2) := by
    simp_rw [← hc]
    rw [← TorusSobolev.norm_sq_eq v, Real.sqrt_sq (norm_nonneg _)]
  have hsum : Summable (fun n => ‖c n‖) := by
    simpa only [hc] using TorusSobolev.summable_norm_coeff hs v
  let M (n : d → ℤ) := continuousMode n (c n)
  have hM : Summable (fun n => ‖M n‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_continuousMode_le n (c n))
  let u := ∑' n, M n
  have hU : HasSum M u := (Summable.of_norm hM).hasSum
  refine ⟨u, ?_, ?_⟩
  · let V := UnitAddTorus.isHilbertSum_mFourierModeLp (d := d) (H := H)
    let U := V.linearIsometryEquiv
    have h1 := (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus d)) ℂ).hasSum hU
    have h2 := (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top (U f)).map
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap U.symm.continuous
    change HasSum (fun n => U.symm (lp.single 2 n (U f n))) (U.symm (U f)) at h2
    have he (n : d → ℤ) : U.symm (lp.single 2 n (U f n)) =
        ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus d)) ℂ (M n) := by
      rw [V.linearIsometryEquiv_symm_apply_single, toLp_continuousMode]
      congr 1
      exact UnitAddTorus.isHilbertSum_mFourierModeLp_linearIsometryEquiv_apply f n
    simp_rw [he, U.symm_apply_apply] at h2
    rw [← h1.unique h2]
    exact ContinuousMap.coeFn_toLp volume (𝕜 := ℂ) (p := 2) u
  · calc
      ‖u‖ ≤ ∑' n, ‖M n‖ := norm_tsum_le_tsum_norm hM
      _ ≤ ∑' n, ‖c n‖ := hM.tsum_le_tsum (fun n => norm_continuousMode_le n _) hsum
      _ = TorusSobolev.wiener v := by simp only [TorusSobolev.wiener, hc]
      _ ≤ _ := by rw [← hv]; exact TorusSobolev.wiener_le hs v

end KineticTheory.Boltzmann.AMSY
