import PDEResLib.HyperbolicEquations.SymmetricSystems.Quasilinear.LocalExistence.Uniqueness

/-!
# Quasilinear systems: pointwise values and the classical equation

For `v ∈ Hˢ(ℝⁿ; ℂᵐ)`, `s > n/2`, the pointwise values `(Re 𝓕⁻vᵢ(x))ᵢ ∈ ℝᵐ` (`pointwise`; `𝓕⁻vᵢ` is
the continuous representative `BesselPotentialSpace.toZeroAtInfty`), the
classical operator `Σₖ Aₖ(U)∂ₖU` (`classicalOp`), and classical solutions on `[0, T] × ℝⁿ`
(`IsClassicalSolution`).

## Main statements

* `pointwise_incl`, `pointwise_injective` (real fields), `exists_abs_pointwise_le`,
  `contDiff_pointwise`, `fderiv_pointwise_apply` (`s > n/2 + 1`);
* `pointwise_quasiOp` — `quasiOp` acts on pointwise values as `classicalOp`;
* `IsClassicalSolution.mono`, `IsQuasiSolution.mono` — restriction to shorter intervals.
-/

open MeasureTheory Set Filter Topology PDEResLib PDEResLib.BesselPotentialSpace Matrix

noncomputable section

namespace HyperbolicEquations.Quasilinear

variable {n m : ℕ} (a : AffineCoeff n m) {s r : ℝ}

/-- If `(n : ℝ) / 2 + 1 < s`, then `(n : ℝ) / 2` is strictly less than `s`. -/
theorem half_lt_of_half_add_one_lt (hs : (n : ℝ) / 2 + 1 < s) : (n : ℝ) / 2 < s := by linarith

/-! ### Pointwise values -/

/-- The continuous representative of a real element equals its real part. -/
private theorem toZeroAtInfty_eq_ofReal_re {t : ℝ}
    (ht : (Module.finrank ℝ (Sp n) : ℝ) < 2 * t) {F : PDEResLib.BesselPotentialSpace (Sp n) ℂ t 2}
    (hF : IsReal F) (x : Sp n) :
    toZeroAtInfty (E := Sp n) ℂ ht F x = ((toZeroAtInfty (E := Sp n) ℂ ht F x).re : ℂ) :=
  Complex.ext rfl (by rw [hF.im_toZeroAtInfty_eq_zero ht x, Complex.ofReal_im])

/-- The value at `x` of the continuous representative, `Hʳ(ℝⁿ; ℂ) →L[ℂ] ℂ` (`r > n/2`). -/
def evalAt {r : ℝ} (hr : (n : ℝ) / 2 < r) (x : Sp n) :
    PDEResLib.BesselPotentialSpace (Sp n) ℂ r 2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ toZeroAtInfty (E := Sp n) ℂ (finrank_lt (n := n) hr) F x
      map_add' := fun F G ↦ by simp
      map_smul' := fun c F ↦ by simp }
    (sobolevEmbeddingConst (Sp n) r).toReal fun F ↦
      norm_fourierInv_fourierRep_le (finrank_lt (n := n) hr) F x

/-- If `(n : ℝ) / 2 < r`, then `evalAt hr x F` equals `toZeroAtInfty (E := Sp n) ℂ (finrank_lt (n
:= n) hr) F x`. -/
theorem evalAt_apply {r : ℝ} (hr : (n : ℝ) / 2 < r) (x : Sp n)
    (F : PDEResLib.BesselPotentialSpace (Sp n) ℂ r 2) : evalAt hr x F =
    toZeroAtInfty (E := Sp n) ℂ (finrank_lt (n := n) hr) F x :=
  rfl

variable (n m) in
/-- The pointwise values `x ↦ (Re 𝓕⁻vᵢ(x))ᵢ` of a field `v ∈ Hˢ`, `s > n/2`. -/
def pointwise (hs : (n : ℝ) / 2 < s) (v : 𝐇[n, m] s) (x : Sp n) : Fin m → ℝ :=
  fun i ↦ (toZeroAtInfty (E := Sp n) ℂ (finrank_lt (n := n) hs) (component i v) x).re

/-- Assume `(n : ℝ) / 2 < t`, `(n : ℝ) / 2 < s`, and `t ≤ s`. Then `pointwise n m ht (inclusion _
h v)` equals `pointwise n m hs v`. -/
theorem pointwise_incl {t : ℝ} (ht : (n : ℝ) / 2 < t) (hs : (n : ℝ) / 2 < s) (h : t ≤ s)
    (v : 𝐇[n, m] s) : pointwise n m ht (inclusion _ h v) = pointwise n m hs v := by
  funext x i
  simp only [pointwise, component_inclusion, toZeroAtInfty_inclusion (finrank_lt (n := n) hs)]

/-- Assume `(n : ℝ) / 2 < s`, `v` is real, `w` is real, and `pointwise n m hs v = pointwise n m hs
w`. Then `v` equals `w`. -/
theorem pointwise_injective (hs : (n : ℝ) / 2 < s) {v w : 𝐇[n, m] s} (hv : IsRealVector v)
    (hw : IsRealVector w) (h : pointwise n m hs v = pointwise n m hs w) : v = w := by
  refine ext_component fun i ↦ toZeroAtInfty_injective (finrank_lt (n := n) hs) ?_
  ext x
  have hx : (toZeroAtInfty (E := Sp n) ℂ (finrank_lt (n := n) hs) (component i v) x).re =
      (toZeroAtInfty (E := Sp n) ℂ (finrank_lt (n := n) hs) (component i w) x).re :=
    congrFun (congrFun h x) i
  rw [toZeroAtInfty_eq_ofReal_re _ (hv i), toZeroAtInfty_eq_ofReal_re _ (hw i), hx]

/-- `|Re 𝓕⁻vᵢ(x)| ≤ C_{n,r} ‖vᵢ‖_{Hʳ}`. -/
theorem abs_re_toZeroAtInfty_le {r : ℝ} (hr : (n : ℝ) / 2 < r)
    (F : PDEResLib.BesselPotentialSpace (Sp n) ℂ r 2) (x : Sp n) :
    |(toZeroAtInfty (E := Sp n) ℂ (finrank_lt (n := n) hr) F x).re| ≤
        (sobolevEmbeddingConst (Sp n) r).toReal * ‖F‖ :=
  (Complex.abs_re_le_norm _).trans (norm_fourierInv_fourierRep_le (finrank_lt (n := n) hr) F x)

/-- If `(n : ℝ) / 2 < s`, then there exists `C : ℝ` such that `C` is nonnegative and for every `(v
: 𝐇[n, m] s) (x : Sp n) (i : Fin m)`, the absolute value of `pointwise n m hs v x i` is bounded
above by `C * ‖v‖`. -/
theorem exists_abs_pointwise_le (hs : (n : ℝ) / 2 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : 𝐇[n, m] s) (x : Sp n) (i : Fin m),
      |pointwise n m hs v x i| ≤ C * ‖v‖ :=
  ⟨(sobolevEmbeddingConst (Sp n) s).toReal, ENNReal.toReal_nonneg, fun v x i ↦
    (abs_re_toZeroAtInfty_le hs _ x).trans
      (mul_le_mul_of_nonneg_left (norm_component_le v i) ENNReal.toReal_nonneg)⟩

/-- If `(n : ℝ) / 2 + 1 < r`, then `toZeroAtInfty (E := Sp n) ℂ (finrank_lt (n := n)
(half_lt_of_half_add_one_lt hr)) F` is continuously differentiable. -/
theorem contDiff_toZeroAtInfty_one {r : ℝ} (hr : (n : ℝ) / 2 + 1 < r)
    (F : PDEResLib.BesselPotentialSpace (Sp n) ℂ r 2) :
    ContDiff ℝ 1
        (toZeroAtInfty (E := Sp n) ℂ (finrank_lt (n := n) (half_lt_of_half_add_one_lt hr)) F) :=
  contDiff_toZeroAtInfty _ F (n := 1)
    (by simpa using finrank_lt (n := n) (r := r - 1) (by linarith))

/-- If `(n : ℝ) / 2 + 1 < s`, then `pointwise n m (half_lt_of_half_add_one_lt hs) v` is
continuously differentiable. -/
theorem contDiff_pointwise (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) :
    ContDiff ℝ 1 (pointwise n m (half_lt_of_half_add_one_lt hs) v) :=
  contDiff_pi.2 fun _ ↦ Complex.reCLM.contDiff.comp (contDiff_toZeroAtInfty_one hs _)

/-- The partial derivatives of the pointwise values. -/
theorem fderiv_pointwise_apply (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s)
    (x e : Sp n) (i : Fin m) :
    fderiv ℝ (pointwise n m (half_lt_of_half_add_one_lt hs) v) x e i =
      (toZeroAtInfty (E := Sp n) ℂ (finrank_lt (n := n) (r := s - 1) (by linarith))
        (lineDerivCLM ℂ e (component i v)) x).re := by
  have hf := ((contDiff_pointwise hs v).differentiable one_ne_zero x).hasFDerivAt
  have hi := (hasFDerivAt_pi'.1 hf) i
  have hg := ((contDiff_toZeroAtInfty_one hs (component i v)).differentiable one_ne_zero
    x).hasFDerivAt
  have hc := Complex.reCLM.hasFDerivAt.comp x hg
  have heq := hi.unique hc
  have := congrArg (fun L : Sp n →L[ℝ] ℝ ↦ L e) heq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at this
  rw [this, Complex.reCLM_apply,
    fderiv_toZeroAtInfty (finrank_lt (n := n) (r := s - 1) (by linarith))]

/-! ### The classical equation -/

/-- The coefficient matrix `Aₖ(U) = A⁰ₖ + Σⱼ Uⱼ Aʲₖ` at a state `U ∈ ℝᵐ`. -/
def AffineCoeff.eval (k : Fin n) (U : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  a.A0 k + ∑ j, U j • a.A1 k j

/-- `Σₖ Aₖ(U(x)) ∂ₖU(x)`. -/
def classicalOp (U : Sp n → Fin m → ℝ) (x : Sp n) : Fin m → ℝ :=
  ∑ k, a.eval k (U x) *ᵥ fun l ↦ fderiv ℝ (fun y ↦ U y l) x (ek k)

/-- `quasiOp` acts on pointwise values as `classicalOp`. -/
theorem pointwise_quasiOp (hr : (n : ℝ) / 2 < r) (hrs : r ≤ s) {v : 𝐇[n, m] s}
    (hv : IsRealVector v) {u : 𝐇[n, m] (r + 1)} (hu : IsRealVector u) (x : Sp n) :
    pointwise n m hr (quasiOp a hr hrs v u) x =
      ∑ k, a.eval k (pointwise n m (hr.trans_le hrs) v x) *ᵥ
        fun l ↦ fderiv ℝ (fun y ↦ pointwise n m (by linarith) u y l) x (ek k) := by
  have hr1 : (n : ℝ) / 2 + 1 < r + 1 := by linarith
  have hd : (Module.finrank ℝ (Sp n) : ℝ) < 2 * (r + 1 - 1) :=
    finrank_lt (n := n) (r := r + 1 - 1) (by linarith)
  have hrr : r ≤ r + 1 - 1 := by linarith
  have hD : ∀ k l, fderiv ℝ (fun y ↦ pointwise n m (half_lt_of_half_add_one_lt hr1) u y l) x
      (ek k) = (toZeroAtInfty (E := Sp n) ℂ hd (lineDerivCLM ℂ (ek k) (component l u)) x).re := by
    intro k l
    have h := fderiv_pointwise_apply hr1 u x (ek k) l
    have hfd := ((hasFDerivAt_pi'.1
      ((contDiff_pointwise hr1 u).differentiable one_ne_zero x).hasFDerivAt) l).fderiv
    rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, h]
  have hU : ∀ k l, toZeroAtInfty (E := Sp n) ℂ (finrank_lt (n := n) hr) (inclusion ℂ hrr
      (lineDerivCLM ℂ (ek k) (component l u))) x
      = (fderiv ℝ (fun y ↦ pointwise n m (half_lt_of_half_add_one_lt hr1) u y l) x (ek k) :
        ℂ) := by
    intro k l
    rw [toZeroAtInfty_inclusion hd (finrank_lt (n := n) hr) hrr, hD]
    exact toZeroAtInfty_eq_ofReal_re hd ((hu l).lineDerivCLM _) x
  have hV : ∀ j, toZeroAtInfty (E := Sp n) ℂ (finrank_lt (n := n) hr)
    (inclusion ℂ hrs (component j v)) x
      = (pointwise n m (hr.trans_le hrs) v x j : ℂ) := by
    intro j
    rw [toZeroAtInfty_inclusion (finrank_lt (n := n) (hr.trans_le hrs))
      (finrank_lt (n := n) hr) hrs]
    exact toZeroAtInfty_eq_ofReal_re _ (hv j) x
  funext i
  change ((evalAt hr x) (component i (quasiOp a hr hrs v u))).re = _
  rw [quasiOp_apply, map_add, comp_opConst, comp_opVar]
  simp only [map_add, map_sum, map_smul]
  simp only [evalAt_apply, toZeroAtInfty_bilinMulCLM, ContinuousLinearMap.mul_apply', hU, hV]
  simp only [smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add,
    Complex.ofReal_re, Finset.sum_apply, Matrix.mulVec, dotProduct, AffineCoeff.eval,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- `U : ℝ → ℝⁿ → ℝᵐ` solves `∂ₜU + Σₖ Aₖ(U)∂ₖU = 0` classically on `[0, T] × ℝⁿ`: continuous in
`t` on `[0, T]`, and on `(0, T)` differentiable in `x` and in `t` with the equation holding. -/
def IsClassicalSolution (T : ℝ) (U : ℝ → Sp n → Fin m → ℝ) : Prop :=
  (∀ x, ContinuousOn (fun t ↦ U t x) (Icc 0 T)) ∧
  ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (U t) x ∧
    HasDerivAt (fun τ ↦ U τ x) (-classicalOp a (U t) x) t

/-- Restriction to a shorter time interval preserves the classical solution property. -/
theorem IsClassicalSolution.mono {T T' : ℝ} (hT' : T' ≤ T) {U : ℝ → Sp n → Fin m → ℝ}
    (h : IsClassicalSolution a T U) : IsClassicalSolution a T' U := by
  refine ⟨fun x ↦ (h.1 x).mono (Icc_subset_Icc_right hT'), fun t ht x ↦ ?_⟩
  exact h.2 t (Ioo_subset_Ioo_right hT' ht) x

/-- Restriction to a shorter time interval preserves the quasilinear solution property and initial
data. -/
theorem IsQuasiSolution.mono (hs : (n : ℝ) / 2 + 1 < s) {T T' : ℝ} (hT' : T' ≤ T)
    {u₀ : 𝐇ᵣ[n, m] s} {u : ℝ → 𝐇ᵣ[n, m] s} (h : IsQuasiSolution a hs u₀ T u) :
    IsQuasiSolution a hs u₀ T' u := by
  obtain ⟨⟨h1, h2, h3⟩, R, hR⟩ := h
  have hsub : Ioc 0 T' ⊆ Ioc 0 T := Ioc_subset_Ioc_right hT'
  refine ⟨⟨h1.mono_measure (Measure.restrict_mono hsub le_rfl), h2.mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub h3⟩, R, ae_restrict_of_ae_restrict_of_subset hsub hR⟩

end HyperbolicEquations.Quasilinear

end
