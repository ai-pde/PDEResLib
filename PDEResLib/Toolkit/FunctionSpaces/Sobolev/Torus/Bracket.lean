import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Torus.Basic
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.PoissonSummation
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Symbols.PeetreInequality

/-!
# Lattice sums and inequalities for the Japanese bracket `⟨k⟩` on `ℤᵈ`

The elementary estimates on the lattice `ℤᵈ` behind the Sobolev embedding, the product and the
commutator estimates on `Hˢ(𝕋ᵈ)` (`PDEResLib.TorusSobolev`). Here `⟨k⟩ = (1 + |k|²)^{1/2}`
(`TorusSobolev.bracket`).

## Main statements

* `TorusSobolev.summable_rpow_bracket_neg`: `Σₖ ⟨k⟩^{−r} < ∞` for `r > d`;
* `TorusSobolev.bracket_le_add`: `⟨k⟩ ≤ ⟨m⟩ + ⟨k − m⟩`, and `abs_bracket_sub_le`:
  `|⟨k⟩ − ⟨m⟩| ≤ ⟨k − m⟩`;
* `TorusSobolev.rpow_bracket_le_add`: `⟨k⟩ˢ ≤ 2ˢ (⟨m⟩ˢ + ⟨k − m⟩ˢ)` for `s ≥ 0`;
* `TorusSobolev.rpow_bracket_le_mul` (Peetre): `⟨k⟩ˢ ≤ 2^{|s|/2} ⟨m⟩ˢ ⟨k − m⟩^{|s|}` for all `s`;
* `TorusSobolev.abs_rpow_bracket_sub_le` (the commutator bound):
  `|⟨k⟩ˢ − ⟨m⟩ˢ| ≤ s 2ˢ ⟨k − m⟩ (⟨k − m⟩^{s−1} + ⟨m⟩^{s−1})` for `s ≥ 1`.

## Implementation notes

`ℤᵈ` is embedded in `EuclideanSpace ℝ d` by `PoissonSummation.latticePt`, with
`|k| = ‖latticePt k‖` (`normSq_eq_norm_latticePt_sq`). The lattice sum is Mathlib's
`ZLattice.summable_norm_rpow` for the lattice `PoissonSummation.Λ` (through
`PoissonSummation.latticeEquiv` and `PoissonSummation.finrank_Λ`), and Peetre's inequality is
`Peetre.peetre`. The triangle inequality, the bound for `⟨k⟩ˢ` and the commutator bound are those
of the bracket on `ℝᵈ` (`Sobolev/Bessel/Bracket.lean`).
-/

noncomputable section

open Filter

namespace PDEResLib

namespace TorusSobolev

variable {d : Type*} [Fintype d]

/-- `|k|² = ‖k‖²` for `k` viewed as a point of `ℝᵈ` (`PoissonSummation.latticePt`). -/
theorem normSq_eq_norm_latticePt_sq (k : d → ℤ) :
    normSq k = ‖PoissonSummation.latticePt k‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, normSq]
  simp [PoissonSummation.latticePt_apply, Real.norm_eq_abs, sq_abs]

/-- `⟨k⟩ = (1 + ‖k‖²)^{1/2}` for `k` viewed as a point of `ℝᵈ`. -/
theorem bracket_eq_sqrt_norm (k : d → ℤ) :
    bracket k = Real.sqrt (1 + ‖PoissonSummation.latticePt k‖ ^ 2) := by
  rw [bracket, normSq_eq_norm_latticePt_sq]

/-- `⟨k⟩` is the Japanese bracket of `k` viewed as a point of `ℝᵈ`. -/
theorem bracket_eq_bracket_latticePt (k : d → ℤ) :
    bracket k = PDEResLib.bracket (PoissonSummation.latticePt k) :=
  bracket_eq_sqrt_norm k

omit [Fintype d] in
/-- `k ↦ k`, `ℤᵈ → ℝᵈ`, respects differences. -/
theorem latticePt_sub (k m : d → ℤ) : PoissonSummation.latticePt (k - m) =
    PoissonSummation.latticePt k - PoissonSummation.latticePt m := by
  ext i; simp

/-- `|k − m|² = |m − k|²`. -/
theorem normSq_sub_comm (k m : d → ℤ) : normSq (k - m) = normSq (m - k) := by
  unfold normSq
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.sub_apply, Int.cast_sub]
  ring

/-- `⟨k − m⟩ = ⟨m − k⟩`. -/
theorem bracket_sub_comm (k m : d → ℤ) : bracket (k - m) = bracket (m - k) := by
  rw [bracket, bracket, normSq_sub_comm]

/-- `⟨k⟩ˢ = (1 + ‖k‖²)^{s/2}`. -/
private theorem rpow_bracket_eq_half (k : d → ℤ) (s : ℝ) :
    (1 + ‖PoissonSummation.latticePt k‖ ^ 2) ^ (s / 2) = bracket k ^ s := by
  rw [bracket_eq_sqrt_norm, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- **Lattice sums**: `Σₖ ⟨k⟩^{−r} < ∞` for `r > d`. -/
theorem summable_rpow_bracket_neg {r : ℝ} (hr : (Fintype.card d : ℝ) < r) :
    Summable fun k : d → ℤ ↦ bracket k ^ (-r) := by
  have hΛ := ZLattice.summable_norm_rpow (PoissonSummation.Λ (ι := d)) (-r)
    (by rw [PoissonSummation.finrank_Λ]; linarith)
  have hZ : Summable fun m : d → ℤ ↦ ‖PoissonSummation.latticePt m‖ ^ (-r) := by
    have := hΛ.comp_injective (PoissonSummation.latticeEquiv (ι := d)).injective
    simpa [Function.comp_def] using this
  refine Summable.of_norm_bounded_eventually hZ ?_
  filter_upwards [(Set.finite_singleton (0 : d → ℤ)).compl_mem_cofinite] with k hk
  have hk0 : k ≠ 0 := hk
  have hpos : 0 < ‖PoissonSummation.latticePt k‖ := by
    refine norm_pos_iff.2 fun h0 ↦ hk0 ?_
    ext i
    have := congrArg (fun x : EuclideanSpace ℝ d ↦ x i) h0
    simpa using this
  rw [Real.norm_of_nonneg (rpow_bracket_pos k _).le]
  have hd : (0 : ℝ) ≤ Fintype.card d := Nat.cast_nonneg _
  refine Real.rpow_le_rpow_of_nonpos hpos ?_ (by linarith)
  rw [bracket_eq_sqrt_norm]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- `|k| ≤ ⟨k⟩`. -/
theorem sqrt_normSq_le_bracket (k : d → ℤ) : Real.sqrt (normSq k) ≤ bracket k := by
  exact Real.sqrt_le_sqrt (by linarith)

/-- `⟨k⟩ ≤ ⟨m⟩ + |k − m| ≤ ⟨m⟩ + ⟨k − m⟩`. -/
theorem bracket_le_add (k m : d → ℤ) : bracket k ≤ bracket m + bracket (k - m) := by
  simpa only [bracket_eq_bracket_latticePt, latticePt_sub] using
    PDEResLib.bracket_le_add _ _

/-- `|⟨k⟩ − ⟨m⟩| ≤ ⟨k − m⟩`. -/
theorem abs_bracket_sub_le (k m : d → ℤ) : |bracket k - bracket m| ≤ bracket (k - m) := by
  simpa only [bracket_eq_bracket_latticePt, latticePt_sub] using
    PDEResLib.abs_bracket_sub_le _ _

/-- `⟨k⟩ˢ ≤ 2ˢ (⟨m⟩ˢ + ⟨k − m⟩ˢ)` for `s ≥ 0`. -/
theorem rpow_bracket_le_add (k m : d → ℤ) {s : ℝ} (hs : 0 ≤ s) :
    bracket k ^ s ≤ 2 ^ s * (bracket m ^ s + bracket (k - m) ^ s) := by
  simpa only [bracket_eq_bracket_latticePt, latticePt_sub] using
    PDEResLib.rpow_bracket_le_add _ _ hs

/-- **Peetre's inequality** for brackets: `⟨k⟩ˢ ≤ 2^{|s|/2} ⟨m⟩ˢ ⟨k − m⟩^{|s|}`. -/
theorem rpow_bracket_le_mul (k m : d → ℤ) (s : ℝ) :
    bracket k ^ s ≤ 2 ^ (|s| / 2) * bracket m ^ s * bracket (k - m) ^ |s| := by
  have h := Peetre.peetre (PoissonSummation.latticePt k) (PoissonSummation.latticePt m) (s / 2)
  rw [← latticePt_sub, abs_div, abs_two, rpow_bracket_eq_half k, show -(s / 2) = (-s) / 2 by ring,
    rpow_bracket_eq_half m, rpow_bracket_eq_half (k - m), Real.rpow_neg (bracket_pos m).le] at h
  have hm := rpow_bracket_pos m s
  rw [mul_inv_le_iff₀ hm] at h
  linarith

/-- The commutator bound: `|⟨k⟩ˢ − ⟨m⟩ˢ| ≤ s 2ˢ ⟨k − m⟩ (⟨k − m⟩^{s−1} + ⟨m⟩^{s−1})` for `s ≥ 1`
(the bound on `ℝᵈ`, `PDEResLib.abs_rpow_bracket_sub_le`). -/
theorem abs_rpow_bracket_sub_le (k m : d → ℤ) {s : ℝ} (hs : 1 ≤ s) :
    |bracket k ^ s - bracket m ^ s|
      ≤ s * 2 ^ s * bracket (k - m) * (bracket (k - m) ^ (s - 1) + bracket m ^ (s - 1)) := by
  simpa only [bracket_eq_bracket_latticePt, latticePt_sub] using
    PDEResLib.abs_rpow_bracket_sub_le _ _ hs

end TorusSobolev

end PDEResLib
