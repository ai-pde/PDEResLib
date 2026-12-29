import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Torus.L2
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Torus.Bracket
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.TorusParsevalHilbert

/-!
# The Sobolev embedding `Hˢ(𝕋ᵈ) ⊂ C(𝕋ᵈ)` for `s > d/2`

For `s > d/2` the Fourier coefficients of `u ∈ Hˢ(𝕋ᵈ) = PDEResLib.TorusSobolev d s` are absolutely
summable (Cauchy–Schwarz with the lattice sum `Σ ⟨k⟩^{−2s} < ∞`), so the Fourier series converges
absolutely and uniformly to a continuous function.

## Main definitions

* `TorusSobolev.sobolevConst d s = (Σₖ ⟨k⟩^{−2s})^{1/2}`, the embedding constant;
* `TorusSobolev.wiener u = Σₖ |û(k)|`, the Wiener-algebra norm (meaningful when the series
  converges, e.g. for `s > d/2`);
* `TorusSobolev.toC hs : Hˢ →L C(𝕋ᵈ)` for `s > d/2`, `toC u = Σₖ û(k) e_k`.

## Main statements

* `summable_norm_coeff`, `wiener_le`: `Σ |û(k)| ≤ sobolevConst d s ‖u‖_{Hˢ}`;
* `norm_toC_le`: `‖u‖_∞ ≤ sobolevConst d s ‖u‖_{Hˢ}`;
* `mFourierCoeff_toC`: the Fourier coefficients of `toC u` are `û(k)`;
* `toLp_toC`: `toC u` is a continuous representative of `toL2 u ∈ L²`;
* `toC_inclusion`, `toC_ofEq`: compatibility with the inclusions and with equal exponents;
* `PDEResLib.exists_continuousMap_of_summable_spatialSobolev`: the Hilbert-valued embedding, for
  `f ∈ L²(𝕋ᵈ; H)` with `H` a complex Hilbert space, with the same constant.
-/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace PDEResLib

namespace TorusSobolev

variable {d : Type*} [Fintype d]

variable (d) in
/-- `sobolevConst d s = (Σₖ ⟨k⟩^{−2s})^{1/2}`, finite for `s > d/2`. -/
def sobolevConst (s : ℝ) : ℝ := Real.sqrt (∑' k : d → ℤ, bracket k ^ (-2 * s))

/-- The embedding constant is nonnegative. -/
theorem sobolevConst_nonneg (s : ℝ) : 0 ≤ sobolevConst d s := Real.sqrt_nonneg _

/-- `Σₖ ⟨k⟩^{−2s} < ∞` for `s > d/2`. -/
theorem summable_rpow_bracket_neg_two_mul {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s) :
    Summable fun k : d → ℤ ↦ bracket k ^ (-2 * s) := by
  have h : (Fintype.card d : ℝ) < 2 * s := by linarith
  simpa only [neg_mul] using summable_rpow_bracket_neg h

variable {s : ℝ}

/-- The Wiener norm `Σₖ |û(k)|`. -/
def wiener (u : TorusSobolev d s) : ℝ := ∑' k, ‖coeff u k‖

/-- The Wiener norm is nonnegative. -/
theorem wiener_nonneg (u : TorusSobolev d s) : 0 ≤ wiener u := tsum_nonneg fun _ ↦ norm_nonneg _

/-- `(bracket k ^ (-s)) ^ (2 : ℝ)` equals `bracket k ^ (-2 * s)`. -/
private theorem rpow_neg_sq (k : d → ℤ) :
    (bracket k ^ (-s)) ^ (2 : ℝ) = bracket k ^ (-2 * s) := by
  rw [← Real.rpow_mul (bracket_pos k).le]; ring_nf

/-- `(bracket k ^ s * ‖coeff u k‖) ^ (2 : ℝ)` equals `bracket k ^ (2 * s) * ‖coeff u k‖ ^ 2`. -/
private theorem weighted_sq (u : TorusSobolev d s) (k : d → ℤ) :
    (bracket k ^ s * ‖coeff u k‖) ^ (2 : ℝ) = bracket k ^ (2 * s) * ‖coeff u k‖ ^ 2 := by
  rw [Real.rpow_two, mul_pow, rpow_bracket_sq]

/-- `bracket k ^ (-s) * (bracket k ^ s * ‖coeff u k‖)` equals the norm of `coeff u k`. -/
private theorem weighted_mul (u : TorusSobolev d s) (k : d → ℤ) :
    bracket k ^ (-s) * (bracket k ^ s * ‖coeff u k‖) = ‖coeff u k‖ := by
  rw [← mul_assoc, ← Real.rpow_add (bracket_pos k)]; simp

/-- If `(Fintype.card d : ℝ) / 2 < s`, then the map `fun k ↦ ‖coeff u k‖` is summable and `∑' k,
‖coeff u k‖` is bounded above by `sobolevConst d s * ‖u‖`. -/
private theorem cs (hs : (Fintype.card d : ℝ) / 2 < s) (u : TorusSobolev d s) :
    (Summable fun k ↦ ‖coeff u k‖) ∧ ∑' k, ‖coeff u k‖ ≤ sobolevConst d s * ‖u‖ := by
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg (Real.HolderConjugate.two_two)
    (f := fun k ↦ bracket k ^ (-s)) (g := fun k ↦ bracket k ^ s * ‖coeff u k‖)
    (fun k ↦ (rpow_bracket_pos k _).le)
    (fun k ↦ mul_nonneg (rpow_bracket_pos k _).le (norm_nonneg _))
    (by simpa only [rpow_neg_sq] using summable_rpow_bracket_neg_two_mul hs)
    (by simpa only [weighted_sq] using summable_norm_sq u)
  simp only [weighted_mul, rpow_neg_sq, weighted_sq] at h
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  rw [← norm_sq_eq, sobolevConst, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-- For `s > d/2` the coefficients of `u ∈ Hˢ` are absolutely summable. -/
theorem summable_norm_coeff (hs : (Fintype.card d : ℝ) / 2 < s) (u : TorusSobolev d s) :
    Summable fun k ↦ ‖coeff u k‖ :=
  (cs hs u).1

/-- `Σ |û(k)| ≤ sobolevConst d s ‖u‖_{Hˢ}` (Cauchy–Schwarz). -/
theorem wiener_le (hs : (Fintype.card d : ℝ) / 2 < s) (u : TorusSobolev d s) :
    wiener u ≤ sobolevConst d s * ‖u‖ :=
  (cs hs u).2

/-- For `s > d/2` the Fourier series `Σₖ û(k) e_k` converges absolutely in `C(𝕋ᵈ)`. -/
theorem summable_coeff_smul_mFourier (hs : (Fintype.card d : ℝ) / 2 < s) (u : TorusSobolev d s) :
    Summable fun k ↦ coeff u k • mFourier k :=
  .of_norm (by simpa only [norm_smul, mFourier_norm, mul_one] using summable_norm_coeff hs u)

/-- **Sobolev embedding** `Hˢ(𝕋ᵈ) ⊂ C(𝕋ᵈ)` for `s > d/2`: `u ↦ Σₖ û(k) e_k`. -/
def toC (hs : (Fintype.card d : ℝ) / 2 < s) : TorusSobolev d s →L[ℂ] C(UnitAddTorus d, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∑' k, coeff u k • mFourier k
      map_add' := fun u v ↦ by
        rw [← (summable_coeff_smul_mFourier hs u).tsum_add (summable_coeff_smul_mFourier hs v)]
        refine tsum_congr fun k ↦ ?_
        ext x
        simp only [coeff_add, add_apply, smul_apply, smul_eq_mul,
          add_mul]
      map_smul' := fun c u ↦ by
        simp only [coeff_smul, mul_smul, RingHom.id_apply]
        exact Summable.tsum_const_smul c (summable_coeff_smul_mFourier hs u) }
    (sobolevConst d s) fun u ↦ by
      refine (norm_tsum_le_tsum_norm ?_).trans ?_
      · simpa only [norm_smul, mFourier_norm, mul_one] using summable_norm_coeff hs u
      · simp only [norm_smul, mFourier_norm, mul_one]
        exact wiener_le hs u

/-- `toC u = Σₖ û(k) e_k` in `C(𝕋ᵈ)`. -/
theorem toC_eq_tsum (hs : (Fintype.card d : ℝ) / 2 < s) (u : TorusSobolev d s) :
    toC hs u = ∑' k, coeff u k • mFourier k := rfl

/-- `(toC u)(x) = Σₖ û(k) e^{2πi k·x}`. -/
theorem toC_apply (hs : (Fintype.card d : ℝ) / 2 < s) (u : TorusSobolev d s) (x : UnitAddTorus d) :
    toC hs u x = ∑' k, coeff u k * mFourier k x := by
  have h := (ContinuousMap.evalCLM ℂ x).hasSum
    (summable_coeff_smul_mFourier hs u).hasSum
  simp only [ContinuousMap.evalCLM_apply, smul_apply, smul_eq_mul] at h
  exact h.tsum_eq.symm

/-- The Fourier series of `u` converges uniformly to `toC u`. -/
theorem hasSum_toC (hs : (Fintype.card d : ℝ) / 2 < s) (u : TorusSobolev d s) :
    HasSum (fun k ↦ coeff u k • mFourier k) (toC hs u) :=
  (summable_coeff_smul_mFourier hs u).hasSum

/-- `‖u‖_∞ ≤ Σ |û(k)| ≤ sobolevConst d s ‖u‖_{Hˢ}`. -/
theorem norm_toC_le_wiener (hs : (Fintype.card d : ℝ) / 2 < s) (u : TorusSobolev d s) :
    ‖toC hs u‖ ≤ wiener u := by
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · simpa only [norm_smul, mFourier_norm, mul_one] using summable_norm_coeff hs u
  · simp only [norm_smul, mFourier_norm, mul_one, wiener, le_refl]

/-- **Sobolev embedding**: `‖u‖_∞ ≤ sobolevConst d s ‖u‖_{Hˢ}` for `s > d/2`. -/
theorem norm_toC_le (hs : (Fintype.card d : ℝ) / 2 < s) (u : TorusSobolev d s) :
    ‖toC hs u‖ ≤ sobolevConst d s * ‖u‖ :=
  (norm_toC_le_wiener hs u).trans (wiener_le hs u)

/-- `s > d/2` implies `s ≥ 0`. -/
theorem nonneg_of_half_card_lt (hs : (Fintype.card d : ℝ) / 2 < s) : 0 ≤ s := by
  have : (0 : ℝ) ≤ Fintype.card d := Nat.cast_nonneg _
  linarith

/-- `toC u` is a continuous representative of `toL2 u ∈ L²(𝕋ᵈ)`. -/
theorem toLp_toC (hs : (Fintype.card d : ℝ) / 2 < s) (u : TorusSobolev d s) :
    ContinuousMap.toLp (E := ℂ) 2 volume ℂ (toC hs u) = toL2 (nonneg_of_half_card_lt hs) u := by
  have h1 := (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ).hasSum
    (hasSum_toC hs u)
  have h2 := hasSum_mFourier_series_L2 (toL2 (nonneg_of_half_card_lt hs) u)
  simp only [mFourierCoeff_toL2] at h2
  simp only [map_smul] at h1
  exact h1.unique h2

/-- The Fourier coefficients of `toC u` are `û(k)`. -/
theorem mFourierCoeff_toC (hs : (Fintype.card d : ℝ) / 2 < s) (u : TorusSobolev d s)
    (k : d → ℤ) : mFourierCoeff (toC hs u) k = coeff u k := by
  rw [← mFourierCoeff_toLp, toLp_toC hs u, mFourierCoeff_toL2]

/-- `Hˢ → C(𝕋ᵈ)` is injective. -/
theorem toC_injective (hs : (Fintype.card d : ℝ) / 2 < s) :
    Function.Injective (toC (d := d) hs) := fun u v h ↦ by
  ext k
  rw [← mFourierCoeff_toC hs, ← mFourierCoeff_toC hs, h]

/-- Compatibility of `toC` with the inclusions: the continuous function of `u ∈ Hˢ` does not
depend on the space `Hᵗ ⊃ Hˢ` (`t > d/2`) it is viewed in. -/
theorem toC_inclusion {t : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s)
    (ht : (Fintype.card d : ℝ) / 2 < t) (h : t ≤ s) (u : TorusSobolev d s) :
    toC ht (inclusion h u) = toC hs u := by
  simp only [toC_eq_tsum, coeff_inclusion]

/-- Compatibility of `toC` with the identification `ofEq` of equal exponents. -/
theorem toC_ofEq {t : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s) (ht : (Fintype.card d : ℝ) / 2 < t)
    (h : s = t) (u : TorusSobolev d s) : toC ht (ofEq h u) = toC hs u := by
  simp only [toC_eq_tsum, coeff_ofEq]

end TorusSobolev

end PDEResLib

/-! ### The Hilbert-valued embedding -/

namespace PDEResLib

section HilbertValued

open scoped TorusSobolev

variable {d : Type*} [Fintype d] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "L²" => Lp H 2 (volume : Measure (UnitAddTorus d))

/-- The Fourier mode `e_n u` as a continuous function on the torus. -/
private def continuousMode (n : d → ℤ) (u : H) : C(UnitAddTorus d, H) where
  toFun := fun x ↦ UnitAddTorus.mFourier n x • u
  continuous_toFun := (UnitAddTorus.mFourier n).continuous.smul continuous_const

omit [CompleteSpace H] in
/-- The Fourier mode `e_n u` is bounded by `‖u‖`. -/
private theorem norm_continuousMode_le (n : d → ℤ) (u : H) :
    ‖continuousMode n u‖ ≤ ‖u‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_
  have h : ‖UnitAddTorus.mFourier n x‖ ≤ 1 := by
    simpa only [UnitAddTorus.mFourier_norm] using
      ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier n) x
  exact (norm_smul _ _).le.trans (mul_le_of_le_one_left (norm_nonneg _) h)

omit [CompleteSpace H] in
/-- The continuous Fourier mode and the `L²` Fourier mode agree. -/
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

/-- **Hilbert-valued Sobolev embedding** on the normalized torus: for `s > d/2`, an
`f ∈ L²(𝕋ᵈ; H)` with `Σ ⟨n⟩^{2s} ‖f̂(n)‖² < ∞` has a continuous representative `u`, and the scalar
Sobolev constant bounds it: `‖u‖_∞ ≤ sobolevConst d s (Σ ⟨n⟩^{2s} ‖f̂(n)‖²)^{1/2}`. -/
theorem exists_continuousMap_of_summable_spatialSobolev {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s) (f : L²)
    (hf : Summable fun n : d → ℤ ↦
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
  have hsum : Summable (fun n ↦ ‖c n‖) := by
    simpa only [hc] using TorusSobolev.summable_norm_coeff hs v
  let M (n : d → ℤ) := continuousMode n (c n)
  have hM : Summable (fun n ↦ ‖M n‖) :=
    hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_continuousMode_le n (c n))
  let u := ∑' n, M n
  have hU : HasSum M u := (Summable.of_norm hM).hasSum
  refine ⟨u, ?_, ?_⟩
  · let V := UnitAddTorus.isHilbertSum_mFourierModeLp (d := d) (H := H)
    let U := V.linearIsometryEquiv
    have h1 := (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus d)) ℂ).hasSum hU
    have h2 := (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top (U f)).map
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap U.symm.continuous
    change HasSum (fun n ↦ U.symm (lp.single 2 n (U f n))) (U.symm (U f)) at h2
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
      _ ≤ ∑' n, ‖c n‖ := hM.tsum_le_tsum (fun n ↦ norm_continuousMode_le n _) hsum
      _ = TorusSobolev.wiener v := by simp only [TorusSobolev.wiener, hc]
      _ ≤ _ := by rw [← hv]; exact TorusSobolev.wiener_le hs v

end HilbertValued

end PDEResLib
