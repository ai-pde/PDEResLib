import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Torus.Lift
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDeriv

/-!
# First-order weak derivatives of periodic lifts

The bridge, at first order, between derivatives on the torus (Fourier multiplication by `2πi kⱼ`,
`TorusSobolev.partialDeriv`) and the weak derivatives of the Sobolev core (`HasWeakLineDeriv`) of
the periodic lift `ũ = u ∘ π` (`π = TorusSobolev.toTorus : EuclideanSpace ℝ d → 𝕋ᵈ`).

## Main statements

* `hasWeakLineDeriv_comp_toTorus`: if `ĝ(k) = 2πi kⱼ f̂(k)` for `f, g ∈ L²(𝕋ᵈ)`, then `g̃` is the
  weak derivative `∂ⱼ f̃` on every open `Ω ⊆ ℝᵈ`.
* `mFourierCoeff_eq_of_hasWeakLineDeriv`: conversely, if `g̃ = ∂ⱼ f̃` weakly on an open set
  containing the closed unit cube (`f, g` integrable on the torus), then `ĝ(k) = 2πi kⱼ f̂(k)`;
  and `hasWeakLineDeriv_comp_toTorus_iff` combines the two.
* `exists_eq_comp_toTorus_of_hasWeakLineDeriv`: a weak derivative `h ∈ L²(Ω)` of the lift of
  `f ∈ L²(𝕋ᵈ)`, on an open `Ω` containing the closed unit cube, is itself a periodic lift:
  `h = g̃` a.e. on `Ω` with `ĝ(k) = 2πi kⱼ f̂(k)`.
* `hasWeakLineDeriv_toL2_partialDeriv`: for `u ∈ Hˢ(𝕋ᵈ)`, `s ≥ 1`, the lift of
  `TorusSobolev.partialDeriv j u` is the weak derivative `∂ⱼ` of the lift of `u`.

## Implementation notes

* The forward direction tests against `φ ∈ 𝓓(Ω)`: by unfolding (`integral_eq_integral_sum_cellRep`)
  `∫ ∂ⱼφ · f̃ = ⟪A, f⟫_{L²(𝕋ᵈ)}` and `∫ φ · g̃ = ⟪B, g⟫` for the (real, bounded) periodizations
  `A`, `B` of `∂ⱼφ`, `φ`; integration by parts on `ℝᵈ` gives `Â(k) = 2πi kⱼ B̂(k)`, and Parseval
  concludes.
* The converse tests against `χ e^{-2πi k·x}`, where `χ` is a smooth function supported near the
  unit cube whose integer translates sum to `1` (a product of telescoping one-dimensional bumps).
  Then `∑_z ∂ⱼχ(· + z) = 0`, and unfolding turns the integrals over `ℝᵈ` into Fourier
  coefficients.
-/

noncomputable section

open MeasureTheory Set UnitAddTorus TopologicalSpace Distributions Filter
open scoped ENNReal ComplexConjugate InnerProductSpace ContDiff Topology

namespace PDEResLib

namespace TorusSobolev

variable {d : Type*} [Fintype d]

/-! ### Characters on `ℝᵈ` -/

/-- The phase `x ↦ 2πi n·x` as a continuous linear functional. -/
private def phase (n : d → ℤ) : EuclideanSpace ℝ d →L[ℝ] ℂ :=
  ∑ i, (2 * Real.pi * Complex.I * (n i : ℂ)) • (Complex.ofRealCLM.comp (EuclideanSpace.proj i))

/-- `phase n x` expands as the sum `∑ i, 2 * Real.pi * Complex.I * (n i : ℂ) * (x i : ℂ)`. -/
private theorem phase_apply (n : d → ℤ) (x : EuclideanSpace ℝ d) :
    phase n x = ∑ i, 2 * Real.pi * Complex.I * (n i : ℂ) * (x i : ℂ) := by
  simp [phase]

/-- `phase n (EuclideanSpace.single j 1)` equals `2 * Real.pi * Complex.I * (n j : ℂ)`. -/
private theorem phase_single [DecidableEq d] (n : d → ℤ) (j : d) :
    phase n (EuclideanSpace.single j 1) = 2 * Real.pi * Complex.I * (n j : ℂ) := by
  simp [phase_apply, apply_ite (fun r : ℝ ↦ (r : ℂ)), mul_ite]

/-- `mFourier n (toTorus x)` equals `Complex.exp (phase n x)`. -/
private theorem mFourier_toTorus_eq (n : d → ℤ) (x : EuclideanSpace ℝ d) :
    mFourier n (toTorus x) = Complex.exp (phase n x) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, toTorus_apply,
    AddCircle.fourier_coe_apply,
    ← Complex.exp_sum, phase_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

/-- The lift of the Fourier mode `e_n` is `x ↦ e^{2πi n·x}`. -/
theorem mFourier_toTorus (n : d → ℤ) (x : EuclideanSpace ℝ d) :
    mFourier n (toTorus x) =
      Complex.exp (∑ i, 2 * Real.pi * Complex.I * (n i : ℂ) * (x i : ℂ)) := by
  rw [mFourier_toTorus_eq, phase_apply]

/-- The Fréchet derivative of `fun y ↦ mFourier n (toTorus y)` at `x` is `mFourier n (toTorus x)
• phase n`. -/
private theorem hasFDerivAt_mFourier_toTorus (n : d → ℤ) (x : EuclideanSpace ℝ d) :
    HasFDerivAt (fun y ↦ mFourier n (toTorus y)) (mFourier n (toTorus x) • phase n) x := by
  simp only [mFourier_toTorus_eq]
  exact (phase n).hasFDerivAt.cexp

/-- The lift of a Fourier mode is smooth. -/
theorem contDiff_mFourier_toTorus (n : d → ℤ) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ d ↦ mFourier n (toTorus x) := by
  simp only [mFourier_toTorus_eq]
  exact Complex.contDiff_exp.comp (phase n).contDiff

/-- `∂ⱼ e^{2πi n·x} = 2πi nⱼ e^{2πi n·x}`. -/
theorem fderiv_mFourier_toTorus_single [DecidableEq d] (n : d → ℤ) (j : d)
    (x : EuclideanSpace ℝ d) :
    fderiv ℝ (fun y ↦ mFourier n (toTorus y)) x (EuclideanSpace.single j 1) =
      2 * Real.pi * Complex.I * (n j : ℂ) * mFourier n (toTorus x) := by
  rw [(hasFDerivAt_mFourier_toTorus n x).fderiv, smul_apply, phase_single,
    smul_eq_mul, mul_comm]

/-! ### A periodic partition of unity -/

section Cutoff

variable (ε : ℝ)

/-- A smooth step, `0` on `(-∞, -ε]` and `1` on `[ε, ∞)`. -/
private def step (t : ℝ) : ℝ := Real.smoothTransition ((t + ε) / (2 * ε))

/-- The bump `step t - step (t - 1)`, supported in `[-ε, 1 + ε]`, with integer translates summing
to `1`. -/
private def bump (t : ℝ) : ℝ := step ε t - step ε (t - 1)

/-- The cutoff `χ(x) = Πᵢ bump(xᵢ)`. -/
private def cutoff (x : EuclideanSpace ℝ d) : ℝ := ∏ i, bump ε (x i)

variable {ε}

/-- If `0 < ε` and `t ≤ -ε`, then `step ε t` vanishes. -/
private theorem step_of_le (hε : 0 < ε) {t : ℝ} (ht : t ≤ -ε) : step ε t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- If `0 < ε` and `ε ≤ t`, then `step ε t` equals one. -/
private theorem step_of_ge (hε : 0 < ε) {t : ℝ} (ht : ε ≤ t) : step ε t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- `bump ε` is smooth. -/
private theorem contDiff_bump : ContDiff ℝ ∞ (bump ε) := by
  have h : ContDiff ℝ ∞ (step ε) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  exact h.sub (h.comp (contDiff_id.sub contDiff_const))

/-- If `0 < ε` and `t` lies outside `Ioo (-ε) (1 + ε)`, then `bump ε t` vanishes. -/
private theorem bump_eq_zero (hε : 0 < ε) {t : ℝ} (ht : t ∉ Ioo (-ε) (1 + ε)) : bump ε t = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with ht | ht
  · rw [bump, step_of_le hε ht, step_of_le hε (by linarith), sub_zero]
  · rw [bump, step_of_ge hε (by linarith), step_of_ge hε (by linarith), sub_self]

/-- Assume `0 < ε`, `ε ≤ 1 / 2`, and `t ∈ Ioo (-1 / 2 : ℝ) (3 / 2)`. Then `∑ k` belongs to `({-1,
0, 1} : Finset ℤ), bump ε (t + k) = 1`. -/
private theorem sum_bump (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {t : ℝ}
    (ht : t ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) :
    ∑ k ∈ ({-1, 0, 1} : Finset ℤ), bump ε (t + k) = 1 := by
  rw [mem_Ioo] at ht
  have e : ∑ k ∈ ({-1, 0, 1} : Finset ℤ), bump ε (t + k) = step ε (t + 1) - step ε (t - 2) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [bump, Int.cast_neg, Int.cast_one, Int.cast_zero, add_zero]
    rw [show t + -1 - 1 = t - 2 by ring, show t + -1 = t - 1 by ring, show t + 1 - 1 = t by ring]
    ring
  rw [e, step_of_ge hε (by linarith : ε ≤ t + 1), step_of_le hε (by linarith : t - 2 ≤ -ε)]
  ring

/-- The cells meeting the support of `χ`. -/
private def cutoffCells : Finset (d → ℤ) := by
  classical exact Fintype.piFinset fun _ ↦ ({-1, 0, 1} : Finset ℤ)

/-- `cutoff (d := d) ε` is smooth. -/
private theorem contDiff_cutoff : ContDiff ℝ ∞ (cutoff (d := d) ε) :=
  contDiff_prod fun i _ ↦ contDiff_bump.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

omit [Fintype d] in
/-- Closed boxes are compact. -/
private theorem isCompact_box (a b : ℝ) :
    IsCompact {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Icc a b} := by
  have h := (isCompact_univ_pi fun _ : d ↦ isCompact_Icc (a := a) (b := b)).image
    (PiLp.continuous_toLp 2 fun _ : d ↦ ℝ)
  convert h using 1
  ext x
  constructor
  · intro hx
    exact ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact hy i (mem_univ i)

omit [Fintype d] in
/-- `{x : EuclideanSpace ℝ d | ∀ i, x i ∈ Icc a b}` is closed. -/
private theorem isClosed_box (a b : ℝ) :
    IsClosed {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Icc a b} := by
  rw [ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

/-- If `0 < ε` and `cutoff ε x ≠ 0`, then `x i` belongs to `Ioo (-ε) (1 + ε)`. -/
private theorem cutoff_ne_zero (hε : 0 < ε) {x : EuclideanSpace ℝ d} (hx : cutoff ε x ≠ 0)
    (i : d) : x i ∈ Ioo (-ε) (1 + ε) := by
  by_contra h
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i) (bump_eq_zero hε h))

/-- If `0 < ε`, then the topological support of `cutoff (d := d) ε` is contained in `{x | ∀ i, x i
∈ Icc (-ε) (1 + ε)}`. -/
private theorem tsupport_cutoff_subset (hε : 0 < ε) :
    tsupport (cutoff (d := d) ε) ⊆ {x | ∀ i, x i ∈ Icc (-ε) (1 + ε)} :=
  closure_minimal (fun _ hx i ↦ Ioo_subset_Icc_self (cutoff_ne_zero hε hx i)) (isClosed_box _ _)

/-- If `0 < ε`, then `cutoff (d := d) ε` has compact support. -/
private theorem hasCompactSupport_cutoff (hε : 0 < ε) : HasCompactSupport (cutoff (d := d) ε) :=
  (isCompact_box _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_cutoff_subset hε)

/-- If `0 < ε` and `ε ≤ 1 / 2`, then `cellIndex x` belongs to `cutoffCells`. -/
private theorem cellIndex_mem_cutoffCells (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    {x : EuclideanSpace ℝ d} (hx : x ∈ tsupport (cutoff (d := d) ε)) :
    cellIndex x ∈ cutoffCells := by
  classical
  have h := tsupport_cutoff_subset hε hx
  simp only [cutoffCells, Fintype.mem_piFinset, cellIndex]
  intro i
  have hi := h i
  rw [mem_Icc] at hi
  have h1 : -1 < ⌈x i⌉ := Int.lt_ceil.2 (by push_cast; linarith)
  have h2 : ⌈x i⌉ ≤ 2 := Int.ceil_le.2 (by push_cast; linarith)
  have : ⌈x i⌉ - 1 = -1 ∨ ⌈x i⌉ - 1 = 0 ∨ ⌈x i⌉ - 1 = 1 := by omega
  simpa using this

/-- Assume `0 < ε`, `ε ≤ 1 / 2`, and `∀ i, y i ∈ Ioo (-1 / 2 : ℝ) (3 / 2)`. Then `∑ z` belongs to
`cutoffCells, cutoff ε (y + PoissonSummation.latticePt z) = 1`. -/
private theorem sum_cutoff (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {y : EuclideanSpace ℝ d}
    (hy : ∀ i, y i ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) :
    ∑ z ∈ cutoffCells, cutoff ε (y + PoissonSummation.latticePt z) = 1 := by
  classical
  simp only [cutoff, cutoffCells, PiLp.add_apply, PoissonSummation.latticePt_apply]
  rw [← Finset.prod_univ_sum (fun _ ↦ ({-1, 0, 1} : Finset ℤ))
    (fun i (k : ℤ) ↦ bump ε (y i + k))]
  exact Finset.prod_eq_one fun i _ ↦ sum_bump hε hε' (hy i)

/-- The translates of `χ` sum to `1` on the unit cell. -/
private theorem sum_cutoff_cellRep (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (θ : UnitAddTorus d) :
    ∑ z ∈ cutoffCells, cutoff ε (cellRep θ + PoissonSummation.latticePt z) = 1 :=
  sum_cutoff hε hε' fun i ↦ by
    have := cellRep_mem θ i
    rw [mem_Ioc] at this
    exact ⟨by linarith, by linarith⟩

/-- The derivatives of the translates of `χ` sum to `0` on the unit cell. -/
private theorem sum_fderiv_cutoff_cellRep (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (θ : UnitAddTorus d)
    (v : EuclideanSpace ℝ d) :
    ∑ z ∈ cutoffCells, fderiv ℝ (cutoff ε) (cellRep θ + PoissonSummation.latticePt z) v = 0 := by
  have hU : IsOpen {y : EuclideanSpace ℝ d | ∀ i, y i ∈ Ioo (-1 / 2 : ℝ) (3 / 2)} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  have hθ : cellRep θ ∈ {y : EuclideanSpace ℝ d | ∀ i, y i ∈ Ioo (-1 / 2 : ℝ) (3 / 2)} :=
    fun i ↦ by
      have := cellRep_mem θ i
      rw [mem_Ioc] at this
      exact ⟨by linarith, by linarith⟩
  have hev : (fun y ↦ ∑ z ∈ cutoffCells, cutoff ε (y + PoissonSummation.latticePt z))
      =ᶠ[𝓝 (cellRep θ)] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (hU.mem_nhds hθ) fun y hy ↦ sum_cutoff hε hε' hy
  have hd : ∀ z ∈ (cutoffCells : Finset (d → ℤ)),
      DifferentiableAt ℝ (fun y ↦ cutoff ε (y + PoissonSummation.latticePt z)) (cellRep θ) :=
    fun z _ ↦
      ((contDiff_cutoff.differentiable (by simp)).comp (differentiable_id.add_const _)) _
  have h := hev.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_sum hd, fderiv_fun_const] at h
  simp only [fderiv_comp_add_right] at h
  have := congrArg (fun L : EuclideanSpace ℝ d →L[ℝ] ℝ ↦ L v) h
  simpa using this

/-- `χ` as a test function on an open set containing `[-ε, 1 + ε]ᵈ`. -/
private def cutoffTest (hε : 0 < ε) {Ω : Opens (EuclideanSpace ℝ d)}
    (hΩ : {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Icc (-ε) (1 + ε)} ⊆ Ω) : 𝓓(Ω, ℝ) :=
  ⟨cutoff ε, contDiff_cutoff, hasCompactSupport_cutoff hε,
    (tsupport_cutoff_subset hε).trans hΩ⟩

omit [Fintype d] in
/-- An open set containing the closed unit cube contains a box `[-ε, 1 + ε]ᵈ`, `0 < ε ≤ 1/2`. -/
private theorem exists_box_subset [Finite d] {Ω : Set (EuclideanSpace ℝ d)} (hΩ : IsOpen Ω)
    (h : {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Icc (0 : ℝ) 1} ⊆ Ω) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Icc (-ε) (1 + ε)} ⊆ Ω := by
  have := Fintype.ofFinite d
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_box (d := d) 0 1).exists_thickening_subset_open hΩ h
  set c : ℝ := Fintype.card d + 1
  have hc : 0 < c := by positivity
  refine ⟨min (1 / 2) (δ / (2 * c)), by positivity, min_le_left _ _, fun x hx ↦ hsub ?_⟩
  set ε := min (1 / 2) (δ / (2 * c))
  have hεδ : ε ≤ δ / (2 * c) := min_le_right _ _
  set y : EuclideanSpace ℝ d := WithLp.toLp 2 fun i ↦ max 0 (min 1 (x i))
  have hy : y ∈ {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Icc (0 : ℝ) 1} := fun i ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine Metric.mem_thickening_iff.2 ⟨y, hy, ?_⟩
  have hcoord : ∀ i, ‖(x - y) i‖ ≤ ε := fun i ↦ by
    have := hx i
    rw [mem_Icc] at this
    simp only [PiLp.sub_apply, y, Real.norm_eq_abs, abs_le]
    constructor
    · rcases le_total (x i) 1 with h1 | h1
      · rw [min_eq_right h1]; rcases le_total 0 (x i) with h0 | h0
        · rw [max_eq_right h0]; linarith [(show 0 ≤ ε by positivity)]
        · rw [max_eq_left h0]; linarith
      · rw [min_eq_left h1, max_eq_right zero_le_one]; linarith [(show 0 ≤ ε by positivity)]
    · rcases le_total (x i) 1 with h1 | h1
      · rw [min_eq_right h1]; rcases le_total 0 (x i) with h0 | h0
        · rw [max_eq_right h0]; linarith [(show 0 ≤ ε by positivity)]
        · rw [max_eq_left h0]; linarith [(show 0 ≤ ε by positivity)]
      · rw [min_eq_left h1, max_eq_right zero_le_one]; linarith
  rw [dist_eq_norm]
  calc ‖x - y‖ ≤ ∑ i, ‖(x - y) i‖ := by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    _ ≤ ∑ _i : d, ε := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = Fintype.card d * ε := by simp
    _ ≤ c * (δ / (2 * c)) := by
        gcongr
        · linarith
    _ < δ := by field_simp; linarith

end Cutoff

/-! ### Unfolding against a periodic factor -/

/-- `L²(𝕋ᵈ)` for the normalised Haar measure. -/
local notation "L²(𝕋)" => Lp ℂ 2 (volume : Measure (UnitAddTorus d))

/-- `fun θ ↦ mFourier m θ` is integrable with respect to `volume`. -/
private theorem integrable_mFourier (m : d → ℤ) : Integrable (fun θ ↦ mFourier m θ) volume :=
  (memLp_top_of_bound (mFourier m).continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun θ ↦
      ((mFourier m).norm_coe_le_norm θ).trans_eq mFourier_norm)).integrable le_top

/-- The lift of an integrable function on the torus is locally integrable on every set. -/
theorem locallyIntegrableOn_comp_toTorus {F : UnitAddTorus d → ℂ} (hF : Integrable F)
    (s : Set (EuclideanSpace ℝ d)) : LocallyIntegrableOn (F ∘ toTorus) s volume :=
  (locallyIntegrable_comp_toTorus hF).locallyIntegrableOn s

/-- If `fun x ↦ ρ x • H (toTorus x)` is integrable and `∀ x, ρ x ≠ 0 → cellIndex x ∈ S`, then `∫
x, ρ x • H (toTorus x)` is the integral `∫ θ, (∑ z ∈ S, ρ (cellRep θ + PoissonSummation.latticePt
z)) • H θ`. -/
private theorem integral_smul_comp_toTorus {ρ : EuclideanSpace ℝ d → ℝ}
    {H : UnitAddTorus d → ℂ} (hint : Integrable fun x ↦ ρ x • H (toTorus x))
    {S : Finset (d → ℤ)} (hS : ∀ x, ρ x ≠ 0 → cellIndex x ∈ S) :
    ∫ x, ρ x • H (toTorus x) =
      ∫ θ, (∑ z ∈ S, ρ (cellRep θ + PoissonSummation.latticePt z)) • H θ := by
  rw [integral_eq_integral_sum_cellRep hint fun x hx ↦ hS x (left_ne_zero_of_smul hx)]
  simp only [toTorus_add_latticePt, toTorus_cellRep, Finset.sum_smul]

/-- **Pairing a lift with a compactly supported function**: for `ρ` continuous with compact
support, `∫ ρ f̃ = Σₘ conj(∫ ρ e^{-2πi m·x} dx) f̂(m)` (unfolding and Parseval). -/
private theorem integral_smul_comp_toTorus_eq_tsum {ρ : EuclideanSpace ℝ d → ℝ}
    (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (hint : ∀ F : UnitAddTorus d → ℂ, Integrable F → Integrable fun x ↦ ρ x • F (toTorus x))
    (f : L²(𝕋)) :
    ∫ x, ρ x • f (toTorus x) = ∑' m, conj (∫ x, ρ x • mFourier (-m) (toTorus x)) *
      mFourierCoeff (f : UnitAddTorus d → ℂ) m := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hc.isCompact.isBounded
  obtain ⟨S, hS⟩ := exists_finset_cellIndex_mem (d := d) R
  have hS' : ∀ x, ρ x ≠ 0 → cellIndex x ∈ S := fun x hx ↦
    hS x (by simpa using hR (subset_tsupport ρ hx))
  set P : UnitAddTorus d → ℂ :=
    fun θ ↦ ((∑ z ∈ S, ρ (cellRep θ + PoissonSummation.latticePt z) : ℝ) : ℂ)
  obtain ⟨C, hC⟩ := hρ.bounded_above_of_compact_support hc
  have hPm : Measurable P := Complex.measurable_ofReal.comp (Finset.measurable_sum S fun z _ ↦
    hρ.measurable.comp (measurableEmbedding_cellRep.measurable.add_const _))
  have hP : MemLp P 2 volume := MemLp.of_bound hPm.aestronglyMeasurable (S.card * C)
    (Eventually.of_forall fun θ ↦ by
      simp only [P, Complex.norm_real]
      refine (norm_sum_le _ _).trans ?_
      simpa using Finset.sum_le_card_nsmul S _ C fun z _ ↦ hC _)
  have hf : Integrable (f : UnitAddTorus d → ℂ) := (Lp.memLp f).integrable one_le_two
  rw [integral_smul_comp_toTorus (hint _ hf) hS']
  have h1 : ∫ θ, (∑ z ∈ S, ρ (cellRep θ + PoissonSummation.latticePt z)) • f θ =
      ⟪hP.toLp P, f⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ((hP.coeFn_toLp).mono fun θ hθ ↦ ?_)
    simp only [hθ, P, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul]
    ring
  rw [h1, inner_eq_tsum_mFourierCoeff]
  refine tsum_congr fun m ↦ ?_
  congr 2
  rw [integral_smul_comp_toTorus (hint _ (integrable_mFourier (-m))) hS']
  unfold mFourierCoeff
  refine integral_congr_ae ((hP.coeFn_toLp).mono fun θ hθ ↦ ?_)
  simp only [hθ, P, Complex.real_smul, smul_eq_mul]
  ring

/-- If `F` is integrable, then `fun x ↦ φ x • F (toTorus x)` is integrable. -/
private theorem hint_testFunction {Ω : Opens (EuclideanSpace ℝ d)} (φ : 𝓓(Ω, ℝ))
    (F : UnitAddTorus d → ℂ) (hF : Integrable F) :
    Integrable fun x ↦ φ x • F (toTorus x) :=
  TestFunction.integrable_smul φ (locallyIntegrableOn_comp_toTorus hF _)

/-- If `F` is integrable, then `fun x ↦ fderiv ℝ φ x v • F (toTorus x)` is integrable. -/
private theorem hint_fderiv_testFunction {Ω : Opens (EuclideanSpace ℝ d)} (φ : 𝓓(Ω, ℝ))
    (v : EuclideanSpace ℝ d) (F : UnitAddTorus d → ℂ) (hF : Integrable F) :
    Integrable fun x ↦ fderiv ℝ φ x v • F (toTorus x) :=
  integrable_fderiv_testFunction_smul φ v (locallyIntegrableOn_comp_toTorus hF _)

/-! ### From the torus to weak derivatives -/

variable [DecidableEq d]

/-- **Fourier derivatives are weak derivatives**: if `ĝ(k) = 2πi kⱼ f̂(k)` for `f, g ∈ L²(𝕋ᵈ)`, then
the lift `g̃` is the weak derivative `∂ⱼ f̃` of the lift `f̃` on every open `Ω ⊆ ℝᵈ`. -/
theorem hasWeakLineDeriv_comp_toTorus {f g : L²(𝕋)} {j : d}
    (h : ∀ m, mFourierCoeff (g : UnitAddTorus d → ℂ) m =
      2 * Real.pi * Complex.I * (m j : ℂ) * mFourierCoeff (f : UnitAddTorus d → ℂ) m)
    (Ω : Opens (EuclideanSpace ℝ d)) :
    HasWeakLineDeriv volume Ω ((f : UnitAddTorus d → ℂ) ∘ toTorus) (EuclideanSpace.single j 1)
      ((g : UnitAddTorus d → ℂ) ∘ toTorus) := by
  have hf : Integrable (f : UnitAddTorus d → ℂ) := (Lp.memLp f).integrable one_le_two
  have hg : Integrable (g : UnitAddTorus d → ℂ) := (Lp.memLp g).integrable one_le_two
  refine ⟨locallyIntegrableOn_comp_toTorus hf _, locallyIntegrableOn_comp_toTorus hg _,
    fun φ ↦ ?_⟩
  set v : EuclideanSpace ℝ d := EuclideanSpace.single j 1
  rw [setIntegral_fderiv_testFunction_smul_eq_integral, setIntegral_testFunction_smul_eq_integral]
  have hφ : Continuous (φ : EuclideanSpace ℝ d → ℝ) := φ.contDiff.continuous
  have hdφ : Continuous fun x ↦ fderiv ℝ φ x v :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  simp only [Function.comp_apply]
  rw [integral_smul_comp_toTorus_eq_tsum hdφ (φ.hasCompactSupport.fderiv_apply ℝ v)
      (hint_fderiv_testFunction φ v) f,
    integral_smul_comp_toTorus_eq_tsum hφ φ.hasCompactSupport (hint_testFunction φ) g,
    ← tsum_neg]
  refine tsum_congr fun m ↦ ?_
  -- integration by parts on `ℝᵈ` against the character `e^{-2πi m·x}`
  have hibp := integral_fderiv_testFunction_smul_eq_neg (μ := volume)
    ((contDiff_mFourier_toTorus (-m)).contDiffOn.of_le (by exact_mod_cast le_top)) φ v
  rw [setIntegral_fderiv_testFunction_smul_eq_integral,
    setIntegral_testFunction_smul_eq_integral] at hibp
  simp only [fderiv_mFourier_toTorus_single, v, Pi.neg_apply, Int.cast_neg] at hibp
  have e : (fun x ↦ φ x • (2 * Real.pi * Complex.I * -(m j : ℂ) * mFourier (-m) (toTorus x))) =
      fun x ↦ (2 * Real.pi * Complex.I * -(m j : ℂ)) * (φ x • mFourier (-m) (toTorus x)) := by
    funext x; rw [mul_smul_comm]
  rw [e, integral_const_mul] at hibp
  rw [hibp, h m]
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
  ring

/-- **Fourier derivatives on `Hˢ(𝕋ᵈ)` are weak derivatives**: for `u ∈ Hˢ(𝕋ᵈ)`, `s ≥ 1`, the lift
of `∂ⱼ u = partialDeriv j u ∈ H^{s-1}` is the weak derivative `∂ⱼ` of the lift of `u`, on every
open `Ω ⊆ ℝᵈ`. -/
theorem hasWeakLineDeriv_toL2_partialDeriv {s : ℝ} (hs : 1 ≤ s) (u : TorusSobolev d s) (j : d)
    (Ω : Opens (EuclideanSpace ℝ d)) :
    HasWeakLineDeriv volume Ω ((toL2 (by linarith) u : UnitAddTorus d → ℂ) ∘ toTorus)
      (EuclideanSpace.single j 1)
      ((toL2 (by linarith) (partialDeriv j u) : UnitAddTorus d → ℂ) ∘ toTorus) :=
  hasWeakLineDeriv_comp_toTorus (fun m ↦ by
    rw [mFourierCoeff_toL2, mFourierCoeff_toL2, coeff_partialDeriv]) Ω

/-! ### From weak derivatives to the torus -/

omit [DecidableEq d] in
/-- The product rule for a weak derivative and a smooth complex function. -/
private theorem hasWeakLineDeriv_mul {Ω : Opens (EuclideanSpace ℝ d)} {μ : Measure _}
    {f h e : EuclideanSpace ℝ d → ℂ} {v : EuclideanSpace ℝ d} (he : ContDiff ℝ ∞ e)
    (hf : HasWeakLineDeriv μ Ω f v h) :
    HasWeakLineDeriv μ Ω (fun x ↦ e x * f x) v (fun x ↦ e x * h x + fderiv ℝ e x v * f x) := by
  have hre : ContDiff ℝ ∞ fun x ↦ (e x).re := Complex.reCLM.contDiff.comp he
  have him : ContDiff ℝ ∞ fun x ↦ (e x).im := Complex.imCLM.contDiff.comp he
  have h3 := (hf.contDiff_smul hre).add ((hf.contDiff_smul him).const_smul Complex.I)
  have hd : ∀ (L : ℂ →L[ℝ] ℝ) x, fderiv ℝ (fun y ↦ L (e y)) x v = L (fderiv ℝ e x v) := by
    intro L x
    have := (L.hasFDerivAt.comp x ((he.differentiable (by simp)) x).hasFDerivAt).fderiv
    rw [show (fun y ↦ L (e y)) = ⇑L ∘ e from rfl, this]
    rfl
  have key : ∀ z w : ℂ, (z.re : ℂ) * w + Complex.I * ((z.im : ℂ) * w) = z * w := fun z w ↦ by
    conv_rhs => rw [← Complex.re_add_im z]
    ring
  convert h3 using 1
  · funext x
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, key]
  · funext x
    have h1 := hd Complex.reCLM x
    have h2 := hd Complex.imCLM x
    simp only [Complex.reCLM_apply, Complex.imCLM_apply] at h1 h2
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, h1, h2]
    rw [← key (e x) (h x), ← key (fderiv ℝ e x v) (f x)]
    ring

/-- Testing a weak derivative of a lift against `χ e^{-2πi m·x}`. -/
private theorem mul_mFourierCoeff_eq_integral {F : UnitAddTorus d → ℂ} (hF : Integrable F)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {Ω : Opens (EuclideanSpace ℝ d)}
    (hΩ : {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Icc (-ε) (1 + ε)} ⊆ Ω) {j : d}
    {h : EuclideanSpace ℝ d → ℂ}
    (hh : HasWeakLineDeriv volume Ω (F ∘ toTorus) (EuclideanSpace.single j 1) h) (m : d → ℤ) :
    2 * Real.pi * Complex.I * (m j : ℂ) * mFourierCoeff F m =
      ∫ x, cutoff ε x • (mFourier (-m) (toTorus x) * h x) := by
  set v : EuclideanSpace ℝ d := EuclideanSpace.single j 1
  set χ := cutoffTest hε hΩ
  have hχ : ∀ x, χ x = cutoff ε x := fun _ ↦ rfl
  have hχd : ∀ x, fderiv ℝ χ x = fderiv ℝ (cutoff ε) x := fun _ ↦ rfl
  have hp := (hasWeakLineDeriv_mul (contDiff_mFourier_toTorus (-m)) hh).2.2 χ
  rw [setIntegral_fderiv_testFunction_smul_eq_integral,
    setIntegral_testFunction_smul_eq_integral] at hp
  set H : UnitAddTorus d → ℂ := fun θ ↦ mFourier (-m) θ * F θ
  have hH : Integrable H := hF.bdd_mul (mFourier (-m)).continuous.aestronglyMeasurable
    (Eventually.of_forall fun θ ↦ ((mFourier (-m)).norm_coe_le_norm θ).trans_eq mFourier_norm)
  have hS : ∀ x, x ∈ tsupport (cutoff (d := d) ε) → cellIndex x ∈ cutoffCells :=
    fun x hx ↦ cellIndex_mem_cutoffCells hε hε' hx
  -- the left side vanishes
  have hL : ∫ x, fderiv ℝ χ x v • (mFourier (-m) (toTorus x) * (F ∘ toTorus) x) = 0 := by
    have := integral_smul_comp_toTorus (H := H) (hint_fderiv_testFunction χ v H hH)
      (S := cutoffCells) fun x hx ↦ hS x (by
        by_contra hx'
        exact hx (by rw [hχd, fderiv_of_notMem_tsupport ℝ hx']; rfl))
    simp only [hχd, sum_fderiv_cutoff_cellRep hε hε', zero_smul, integral_zero] at this
    exact this
  -- the cutoff reproduces the Fourier coefficient
  have hC : ∫ x, χ x • H (toTorus x) = mFourierCoeff F m := by
    rw [integral_smul_comp_toTorus (hint_testFunction χ H hH) (S := cutoffCells) fun x hx ↦
      hS x (subset_tsupport _ hx)]
    simp only [hχ, sum_cutoff_cellRep hε hε', one_smul, H]
    rfl
  have hloc : LocallyIntegrableOn (fun x ↦ mFourier (-m) (toTorus x) * h x) Ω volume :=
    hh.2.1.continuousOn_mul (contDiff_mFourier_toTorus (-m)).continuous.continuousOn
      Ω.isOpen.isLocallyClosed
  have e2 : (fun x ↦ χ x • (mFourier (-m) (toTorus x) * h x +
      fderiv ℝ (fun y ↦ mFourier (-m) (toTorus y)) x v * (F ∘ toTorus) x)) =
      fun x ↦ χ x • (mFourier (-m) (toTorus x) * h x) +
        (2 * Real.pi * Complex.I * -(m j : ℂ)) * (χ x • H (toTorus x)) := by
    funext x
    simp only [v, fderiv_mFourier_toTorus_single, Pi.neg_apply, Int.cast_neg, Function.comp_apply,
      H, smul_add, mul_smul_comm]
    ring_nf
  rw [hL, e2, integral_add (TestFunction.integrable_smul χ hloc)
    ((hint_testFunction χ H hH).const_mul _), integral_const_mul, hC] at hp
  simp only [hχ] at hp
  linear_combination -hp

omit [DecidableEq d] in
/-- The cutoff reproduces Fourier coefficients of lifts. -/
private theorem mFourierCoeff_aux {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {G : UnitAddTorus d → ℂ}
    (hG : Integrable G)
    (m : d → ℤ) : ∫ x, cutoff ε x • (mFourier (-m) (toTorus x) * G (toTorus x)) =
      mFourierCoeff G m := by
  set H : UnitAddTorus d → ℂ := fun θ ↦ mFourier (-m) θ * G θ
  have hH : Integrable H := hG.bdd_mul (mFourier (-m)).continuous.aestronglyMeasurable
    (Eventually.of_forall fun θ ↦ ((mFourier (-m)).norm_coe_le_norm θ).trans_eq mFourier_norm)
  have hint : Integrable fun x ↦ cutoff ε x • H (toTorus x) :=
    TestFunction.integrable_smul (cutoffTest (Ω := ⊤) hε (subset_univ _))
      (locallyIntegrableOn_comp_toTorus hH _)
  change ∫ x, cutoff ε x • H (toTorus x) = _
  rw [integral_smul_comp_toTorus hint (S := cutoffCells) fun x hx ↦
    cellIndex_mem_cutoffCells hε hε' (subset_tsupport _ hx)]
  simp only [sum_cutoff_cellRep hε hε', one_smul, H]
  rfl

/-- **Weak derivatives of lifts are Fourier derivatives**: if the lift `g̃` of an integrable `g` is
the weak derivative `∂ⱼ f̃` of the lift of an integrable `f`, on an open set containing the closed
unit cube, then `ĝ(k) = 2πi kⱼ f̂(k)`. -/
theorem mFourierCoeff_eq_of_hasWeakLineDeriv {F G : UnitAddTorus d → ℂ} (hF : Integrable F)
    (hG : Integrable G) {Ω : Opens (EuclideanSpace ℝ d)}
    (hΩ : {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Icc (0 : ℝ) 1} ⊆ Ω) {j : d}
    (h : HasWeakLineDeriv volume Ω (F ∘ toTorus) (EuclideanSpace.single j 1) (G ∘ toTorus))
    (m : d → ℤ) :
    mFourierCoeff G m = 2 * Real.pi * Complex.I * (m j : ℂ) * mFourierCoeff F m := by
  obtain ⟨ε, hε, hε', hΩε⟩ := exists_box_subset Ω.isOpen hΩ
  rw [mul_mFourierCoeff_eq_integral hF hε hε' hΩε h m]
  exact (mFourierCoeff_aux hε hε' hG m).symm

/-- **The first-order bridge**: for `f, g ∈ L²(𝕋ᵈ)` and an open `Ω ⊆ ℝᵈ` containing the closed unit
cube, `g̃ = ∂ⱼ f̃` weakly on `Ω` iff `ĝ(k) = 2πi kⱼ f̂(k)` for all `k`. -/
theorem hasWeakLineDeriv_comp_toTorus_iff {f g : L²(𝕋)} {Ω : Opens (EuclideanSpace ℝ d)}
    (hΩ : {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Icc (0 : ℝ) 1} ⊆ Ω) {j : d} :
    HasWeakLineDeriv volume Ω ((f : UnitAddTorus d → ℂ) ∘ toTorus) (EuclideanSpace.single j 1)
        ((g : UnitAddTorus d → ℂ) ∘ toTorus) ↔
      ∀ m, mFourierCoeff (g : UnitAddTorus d → ℂ) m =
        2 * Real.pi * Complex.I * (m j : ℂ) * mFourierCoeff (f : UnitAddTorus d → ℂ) m :=
  ⟨fun h ↦ mFourierCoeff_eq_of_hasWeakLineDeriv ((Lp.memLp f).integrable one_le_two)
    ((Lp.memLp g).integrable one_le_two) hΩ h, fun h ↦ hasWeakLineDeriv_comp_toTorus h Ω⟩

/-- **Weak derivatives of lifts are periodic**: if `h ∈ L²(Ω)` is the weak derivative `∂ⱼ f̃` of the
lift of `f ∈ L²(𝕋ᵈ)` on an open `Ω` containing the closed unit cube, then `h` is a.e. on `Ω` the
lift of `g ∈ L²(𝕋ᵈ)` with `ĝ(k) = 2πi kⱼ f̂(k)`. -/
theorem exists_eq_comp_toTorus_of_hasWeakLineDeriv {f : L²(𝕋)} {Ω : Opens (EuclideanSpace ℝ d)}
    (hΩ : {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Icc (0 : ℝ) 1} ⊆ Ω) {j : d}
    {h : EuclideanSpace ℝ d → ℂ}
    (hh : HasWeakLineDeriv volume Ω ((f : UnitAddTorus d → ℂ) ∘ toTorus)
      (EuclideanSpace.single j 1) h)
    (h2 : MemLp h 2 (volume.restrict Ω)) :
    ∃ g : L²(𝕋), (∀ m, mFourierCoeff (g : UnitAddTorus d → ℂ) m =
        2 * Real.pi * Complex.I * (m j : ℂ) * mFourierCoeff (f : UnitAddTorus d → ℂ) m) ∧
      h =ᵐ[volume.restrict Ω] (g : UnitAddTorus d → ℂ) ∘ toTorus := by
  obtain ⟨ε, hε, hε', hΩε⟩ := exists_box_subset Ω.isOpen hΩ
  set K : EuclideanSpace ℝ d → ℂ := fun x ↦ cutoff ε x • h x
  obtain ⟨C, hC⟩ := (contDiff_cutoff (d := d) (ε := ε)).continuous.bounded_above_of_compact_support
    (hasCompactSupport_cutoff hε)
  have hsupp : ∀ x, K x ≠ 0 → x ∈ (Ω : Set (EuclideanSpace ℝ d)) := fun x hx ↦
    hΩε (tsupport_cutoff_subset hε (subset_tsupport _ (left_ne_zero_of_smul hx)))
  have hK : MemLp K 2 volume := by
    have hKΩ : K = (Ω : Set (EuclideanSpace ℝ d)).indicator K := by
      funext x
      by_cases hx : K x = 0
      · rw [hx]; exact (indicator_apply_eq_zero.2 fun _ ↦ hx).symm
      · rw [indicator_of_mem (hsupp x hx)]
    rw [hKΩ, memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet]
    exact h2.of_le_mul
      (contDiff_cutoff.continuous.aestronglyMeasurable.smul h2.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by rw [norm_smul]; gcongr; exact hC x)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1
    (hasCompactSupport_cutoff (d := d) hε).isCompact.isBounded
  obtain ⟨g, hg⟩ := exists_mFourierCoeff_eq_integral hK (R := R) fun x hx ↦ by
    simpa using hR (subset_tsupport _ (left_ne_zero_of_smul hx))
  have hcoef : ∀ m, mFourierCoeff (g : UnitAddTorus d → ℂ) m =
      2 * Real.pi * Complex.I * (m j : ℂ) * mFourierCoeff (f : UnitAddTorus d → ℂ) m := by
    intro m
    rw [hg m, mul_mFourierCoeff_eq_integral ((Lp.memLp f).integrable one_le_two) hε hε' hΩε hh m]
    simp only [K, mul_smul_comm]
  exact ⟨g, hcoef, hh.ae_eq (hasWeakLineDeriv_comp_toTorus hcoef Ω)⟩

end TorusSobolev

end PDEResLib
