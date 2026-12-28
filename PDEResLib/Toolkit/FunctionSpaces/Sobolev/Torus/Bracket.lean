import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Torus.Basic
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.PoissonSummation
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Symbols.PeetreInequality
import PDEResLib.Toolkit.FunctionalInequalities.Elementary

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
`Peetre.peetre`.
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
  have hlat : PoissonSummation.latticePt (k - m) =
      PoissonSummation.latticePt k - PoissonSummation.latticePt m := by
    ext i; simp
  have htri : ‖PoissonSummation.latticePt k‖
      ≤ ‖PoissonSummation.latticePt m‖ + ‖PoissonSummation.latticePt (k - m)‖ := by
    rw [hlat]
    calc ‖PoissonSummation.latticePt k‖
        = ‖PoissonSummation.latticePt m +
            (PoissonSummation.latticePt k - PoissonSummation.latticePt m)‖ := by
          congr 1; abel
      _ ≤ _ := norm_add_le _ _
  set x := ‖PoissonSummation.latticePt m‖
  set y := ‖PoissonSummation.latticePt (k - m)‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hy' : y ≤ bracket (k - m) := by
    rw [bracket_eq_sqrt_norm]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hxs : x ≤ Real.sqrt (1 + x ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  calc bracket k = Real.sqrt (1 + ‖PoissonSummation.latticePt k‖ ^ 2) := bracket_eq_sqrt_norm k
    _ ≤ Real.sqrt (1 + (x + y) ^ 2) := by
        gcongr
    _ ≤ Real.sqrt (1 + x ^ 2) + y := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hxs hy]
    _ ≤ bracket m + bracket (k - m) := by
        rw [bracket_eq_sqrt_norm m]; linarith

/-- `|⟨k⟩ − ⟨m⟩| ≤ ⟨k − m⟩`. -/
theorem abs_bracket_sub_le (k m : d → ℤ) : |bracket k - bracket m| ≤ bracket (k - m) := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [bracket_le_add k m]
  · have := bracket_le_add m k
    rw [bracket_sub_comm] at this
    linarith

/-- `⟨k⟩ˢ ≤ 2ˢ (⟨m⟩ˢ + ⟨k − m⟩ˢ)` for `s ≥ 0`. -/
theorem rpow_bracket_le_add (k m : d → ℤ) {s : ℝ} (hs : 0 ≤ s) :
    bracket k ^ s ≤ 2 ^ s * (bracket m ^ s + bracket (k - m) ^ s) := by
  calc bracket k ^ s ≤ (bracket m + bracket (k - m)) ^ s :=
        Real.rpow_le_rpow (bracket_pos k).le (bracket_le_add k m) hs
    _ ≤ 2 ^ s * (bracket m ^ s + bracket (k - m) ^ s) :=
        add_rpow_le_two_rpow_mul (bracket_pos m).le (bracket_pos _).le hs

/-- **Peetre's inequality** for brackets: `⟨k⟩ˢ ≤ 2^{|s|/2} ⟨m⟩ˢ ⟨k − m⟩^{|s|}`. -/
theorem rpow_bracket_le_mul (k m : d → ℤ) (s : ℝ) :
    bracket k ^ s ≤ 2 ^ (|s| / 2) * bracket m ^ s * bracket (k - m) ^ |s| := by
  have hlat : PoissonSummation.latticePt (k - m) =
      PoissonSummation.latticePt k - PoissonSummation.latticePt m := by
    ext i; simp
  have h := Peetre.peetre (PoissonSummation.latticePt k) (PoissonSummation.latticePt m) (s / 2)
  rw [← hlat, abs_div, abs_two, rpow_bracket_eq_half k, show -(s / 2) = (-s) / 2 by ring,
    rpow_bracket_eq_half m, rpow_bracket_eq_half (k - m), Real.rpow_neg (bracket_pos m).le] at h
  have hm := rpow_bracket_pos m s
  rw [mul_inv_le_iff₀ hm] at h
  linarith

/-- The commutator bound: `|⟨k⟩ˢ − ⟨m⟩ˢ| ≤ s 2ˢ ⟨k − m⟩ (⟨k − m⟩^{s−1} + ⟨m⟩^{s−1})` for `s ≥ 1`
(mean value theorem for `x ↦ xˢ`, then `bracket_le_add`). -/
theorem abs_rpow_bracket_sub_le (k m : d → ℤ) {s : ℝ} (hs : 1 ≤ s) :
    |bracket k ^ s - bracket m ^ s|
      ≤ s * 2 ^ s * bracket (k - m) * (bracket (k - m) ^ (s - 1) + bracket m ^ (s - 1)) := by
  have hs0 : 0 ≤ s - 1 := by linarith
  have hd := abs_bracket_sub_le k m
  have hkm := bracket_pos (k - m)
  -- `max ⟨k⟩ ⟨m⟩ ≤ ⟨m⟩ + ⟨k − m⟩`
  have hmax : max (bracket k) (bracket m) ≤ bracket m + bracket (k - m) :=
    max_le (bracket_le_add k m) (by linarith)
  have hpow : max (bracket k) (bracket m) ^ (s - 1)
      ≤ 2 ^ s * (bracket (k - m) ^ (s - 1) + bracket m ^ (s - 1)) := by
    calc max (bracket k) (bracket m) ^ (s - 1) ≤ (bracket m + bracket (k - m)) ^ (s - 1) :=
          Real.rpow_le_rpow (le_max_of_le_left (bracket_pos k).le) hmax hs0
      _ ≤ 2 ^ (s - 1) * (bracket m ^ (s - 1) + bracket (k - m) ^ (s - 1)) :=
          add_rpow_le_two_rpow_mul (bracket_pos m).le hkm.le hs0
      _ ≤ 2 ^ s * (bracket (k - m) ^ (s - 1) + bracket m ^ (s - 1)) := by
          rw [add_comm (bracket m ^ (s - 1))]
          have h2 : (2 : ℝ) ^ (s - 1) ≤ 2 ^ s :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          have h3 : 0 ≤ bracket (k - m) ^ (s - 1) + bracket m ^ (s - 1) := by
            have := rpow_bracket_pos (k - m) (s - 1); have := rpow_bracket_pos m (s - 1)
            linarith
          exact mul_le_mul_of_nonneg_right h2 h3
  have hmvt : |bracket k ^ s - bracket m ^ s|
      ≤ s * max (bracket k) (bracket m) ^ (s - 1) * |bracket k - bracket m| := by
    rcases le_total (bracket m) (bracket k) with h | h
    · rw [max_eq_left h, abs_of_nonneg (by linarith : 0 ≤ bracket k - bracket m),
        abs_of_nonneg
          (by linarith [Real.rpow_le_rpow (bracket_pos m).le h (by linarith : (0:ℝ) ≤ s)])]
      exact rpow_sub_rpow_le_mul (bracket_pos m) h hs
    · rw [max_eq_right h, abs_sub_comm, abs_sub_comm (bracket k),
        abs_of_nonneg (by linarith : 0 ≤ bracket m - bracket k),
        abs_of_nonneg
          (by linarith [Real.rpow_le_rpow (bracket_pos k).le h (by linarith : (0:ℝ) ≤ s)])]
      exact rpow_sub_rpow_le_mul (bracket_pos k) h hs
  have hM : 0 ≤ max (bracket k) (bracket m) ^ (s - 1) :=
    Real.rpow_nonneg (le_max_of_le_left (bracket_pos k).le) _
  have hs' : 0 ≤ s := by linarith
  calc |bracket k ^ s - bracket m ^ s|
      ≤ s * max (bracket k) (bracket m) ^ (s - 1) * |bracket k - bracket m| := hmvt
    _ ≤ s * max (bracket k) (bracket m) ^ (s - 1) * bracket (k - m) := by gcongr
    _ ≤ s * (2 ^ s * (bracket (k - m) ^ (s - 1) + bracket m ^ (s - 1))) * bracket (k - m) := by
        gcongr
    _ = s * 2 ^ s * bracket (k - m) * (bracket (k - m) ^ (s - 1) + bracket m ^ (s - 1)) := by
        ring

end TorusSobolev

end PDEResLib
