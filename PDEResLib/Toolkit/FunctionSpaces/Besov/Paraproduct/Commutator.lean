import PDEResLib.Toolkit.FunctionSpaces.Besov.Paraproduct.Support
import PDEResLib.Toolkit.FunctionSpaces.Besov.Paraproduct.Moments
import PDEResLib.Toolkit.FunctionSpaces.Besov.Space.Complete

/-!
# The commutator estimate `[Δ_j, f] ∂g` in `B^s_{p,q}`

For `s > 0`, `1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, a direction `e`, and `C¹` functions `f, g` with
`f, g ∈ L^p ∩ L^∞`, `∇f, ∇g ∈ L^∞`, `∇g ∈ L^p`:

  `‖(2^{js} ‖Δ_j(f ∂_e g) − f Δ_j ∂_e g‖_{L^p})_j‖_{ℓ^q}
     ≤ C |e| (‖∇f‖_∞ ‖g‖_{B^s_{p,q}} + ‖f‖_{B^s_{p,q}} ‖∇g‖_∞)`   (`exists_commutator_le`).

This is the estimate behind energy estimates in Besov spaces for transport and symmetric
hyperbolic systems (Bahouri–Chemin–Danchin, Lemma 2.100): applying `Δ_j` to
`∂_t U + Σ_k A_k(U) ∂_k U = 0` produces exactly these commutators.

Proof. Write `G = ∂_e g`, `H = Δ̃_j G` (`nearPart`) and `S = S_{j−3}` (`lowPart`). Then
`G − H = S G + (G − S_{j+2} G)` and

  `Δ_j(fG) − fΔ_jG = [Δ_j(fH) − fΔ_jH] + Δ_j(Sf · SG) + Δ_j(Sf · (G − S_{j+2}G))`
    `+ Δ_j((f − Sf)(G − H)) − f(Δ_jG − Δ_jH)`.

The second, third and fifth terms vanish by spectral support (`conv_mul_conv_eq_zero`, the
third through `S_N G → G`; the fifth on `𝓢'` via `blockOp_blockOp`). The first is bounded by
`2^{−j} ‖∇f‖_∞ ‖H‖_p ≲ |e| ‖∇f‖_∞ ∑_{|c − j| ≤ 3} 2^{c−j}‖Δ_c g‖_p`
(`exists_commutator_blockFn_le`, `blockFn_fderiv`, `exists_fderiv_blockFn_le`), the fourth by
`‖f − Sf‖_p ‖G‖_∞ ≤ |e| ‖∇g‖_∞ ∑_{k ≥ j − 2} ‖Δ_k f‖_p`. Weighted by `2^{js}`, the first is a
window sum of `(2^{cs}‖Δ_c g‖_p)_c` and the second an `ℓ¹ ⋆ ℓ^q` convolution with the kernel
`2^{−ds}` (`s > 0`), bounded via Minkowski's inequality for series in `ℓ^q`.

## Helper lemmas (namespace `Besov.Commutator`)

* `ℓ^q(ℕ)`: `eLpNorm_count_tsum_le` (Minkowski for series), `eLpNorm_count_le_of_injOn`,
  `tailSeq`, `eLpNorm_count_window3_le`;
* functions: `convolutionExists_schwartz`, `blockFn_apply_add/sub/finsetSum`, `ofFun_add/sub/
  finsetSum`, `enorm_le_eLpNorm_top_of_continuous`;
* spectral: `blockFn_lowFn_mul_lowFn`, `blockFn_lowFn_mul_blockFn`, `blockOp_blockOp_eq_zero`,
  `eLpNorm_blockFn_sub_nearPart`, `eLpNorm_blockFn_lowFn_mul_high`;
* one frequency: `eLpNorm_commutator_le_near`, `eLpNorm_sub_lowPart_le`,
  `eLpNorm_nearPart_le_window`.
-/

open MeasureTheory SchwartzMap Filter Topology PDEResLib
open scoped FourierTransform ENNReal Convolution

noncomputable section

namespace Besov

namespace Commutator

/-! ### `ℓ^q(ℕ)` lemmas: Minkowski for series, injective reindexing, tails -/

section Seq

variable {q : ℝ≥0∞}

/-- **Minkowski's inequality for series in `ℓ^q`**: `‖∑_d u_d‖_{ℓ^q} ≤ ∑_d ‖u_d‖_{ℓ^q}`. -/
theorem eLpNorm_count_tsum_le (u : ℕ → ℕ → ℝ≥0∞) (hq : 1 ≤ q) :
    eLpNorm (fun j => ∑' d, u d j) q Measure.count ≤ ∑' d, eLpNorm (u d) q Measure.count := by
  set S := ∑' d, eLpNorm (u d) q Measure.count with hSdef
  rcases eq_or_ne S ∞ with hS | hS
  · rw [hS]; exact le_top
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hle : ∀ d j, u d j ≤ eLpNorm (u d) q Measure.count := fun d j => by
    simpa using enorm_le_eLpNorm_count (u d) j hq0
  have hfin : ∀ j, ∑' d, u d j ≠ ∞ := fun j =>
    ne_top_of_le_ne_top hS (ENNReal.tsum_le_tsum fun d => hle d j)
  refine eLpNorm_count_le_of_le_add (b := fun n j => ∑ d ∈ Finset.range n, u d j)
    (c := fun n j => ∑' d, u (d + n) j) (N := 0) (fun n j => ?_) (fun j => ?_) (fun n _ => ?_)
  · exact (ENNReal.summable.hasSum.sum_range_add.tsum_eq).le
  · exact ENNReal.tendsto_sum_nat_add (fun d => u d j) (hfin j)
  · have hfun : (fun j => ∑ d ∈ Finset.range n, u d j) = ∑ d ∈ Finset.range n, u d := by
      funext j; simp
    rw [hfun]
    refine (eLpNorm_sum_le (μ := Measure.count) hq).trans ?_
    exact ENNReal.sum_le_tsum _

/-- Comparison of `ℓ^q` norms through a map that is injective where `b` lives. -/
theorem eLpNorm_count_le_of_injOn (a b : ℕ → ℝ≥0∞) (σ : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hσ : ∀ i j, P i → P j → σ i = σ j → i = j) (h : ∀ j, b j ≤ if P j then a (σ j) else 0) :
    eLpNorm b q Measure.count ≤ eLpNorm a q Measure.count := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have ha : AEStronglyMeasurable a Measure.count :=
      (Measurable.of_discrete (f := a)).aestronglyMeasurable
    have hb : AEStronglyMeasurable b Measure.count :=
      (Measurable.of_discrete (f := b)).aestronglyMeasurable
    rw [eLpNorm_exponent_zero ha, eLpNorm_exponent_zero hb]
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [eLpNorm_count_top, eLpNorm_count_top]
    refine iSup_le fun j => (h j).trans ?_
    split_ifs
    · exact le_iSup a (σ j)
    · exact bot_le
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  rw [eLpNorm_count_eq _ hq0 hqt, eLpNorm_count_eq _ hq0 hqt]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc ∑' j, b j ^ q.toReal
      ≤ ∑' j, {j | P j}.indicator (fun j => a (σ j) ^ q.toReal) j := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        refine (ENNReal.rpow_le_rpow (h j) hr.le).trans ?_
        by_cases hj : P j
        · simp [hj]
        · simp [hj, ENNReal.zero_rpow_of_pos hr]
    _ = ∑' j : {j | P j}, a (σ j) ^ q.toReal := (tsum_subtype _ _).symm
    _ ≤ ∑' k, a k ^ q.toReal := by
        refine ENNReal.tsum_comp_le_tsum_of_injective (f := fun j : {j | P j} => σ j) ?_
          (fun k => a k ^ q.toReal)
        intro i j hij
        exact Subtype.ext (hσ i j i.2 j.2 hij)

/-- The tail sequence `d ↦ a_{j + d − 2}` (`d ≥ 2 − j`), used for `∑_{k ≥ j − 2} a_k`. -/
def tailSeq (a : ℕ → ℝ≥0∞) (j d : ℕ) : ℝ≥0∞ := if 2 ≤ j + d then a (j + d - 2) else 0

/-- The $L^{q}$ seminorm of `fun j => tailSeq a j d` for `Measure.count` is bounded above by the
$L^{q}$ seminorm of `a` for `Measure.count`. -/
theorem eLpNorm_count_tailSeq_le (a : ℕ → ℝ≥0∞) (d : ℕ) :
    eLpNorm (fun j => tailSeq a j d) q Measure.count ≤ eLpNorm a q Measure.count :=
  eLpNorm_count_le_of_injOn a _ (fun j => j + d - 2) (fun j => 2 ≤ j + d)
    (fun i j hi hj hij => by omega) fun j => le_rfl

/-- Three nested windows: `‖(∑_{a ∈ W j} ∑_{b ∈ W a} ∑_{c ∈ W b} B_c)_j‖_{ℓ^q} ≤ 27 ‖B‖_{ℓ^q}`. -/
theorem eLpNorm_count_window3_le (B : ℕ → ℝ≥0∞) (hq : 1 ≤ q) :
    eLpNorm (fun j => ∑ a ∈ Cutoff.window j, ∑ b ∈ Cutoff.window a, ∑ c ∈ Cutoff.window b, B c)
      q Measure.count ≤ 27 * eLpNorm B q Measure.count := by
  calc _ ≤ 3 * eLpNorm (fun a => ∑ b ∈ Cutoff.window a, ∑ c ∈ Cutoff.window b, B c)
          q Measure.count := eLpNorm_count_window_le (fun a => _) hq
    _ ≤ 3 * (3 * eLpNorm (fun b => ∑ c ∈ Cutoff.window b, B c) q Measure.count) := by
        gcongr; exact eLpNorm_count_window_le (fun b => _) hq
    _ ≤ 3 * (3 * (3 * eLpNorm B q Measure.count)) := by
        gcongr; exact eLpNorm_count_window_le B hq
    _ = 27 * eLpNorm B q Measure.count := by ring

end Seq

/-! ### Linearity of blocks, `ofFun` calculus, pointwise bounds -/

section Fun

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (χ : Cutoff V) {r p : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ p)]

/-- The convolution of a Schwartz kernel with an `L^r` function exists everywhere. -/
theorem convolutionExists_schwartz (φ : 𝓢(V, ℂ)) {h : V → ℂ} (hh : MemLp h r volume) :
    ConvolutionExists (φ : V → ℂ) h (ContinuousLinearMap.mul ℂ ℂ) volume := by
  intro x
  have hr : r⁻¹ ≤ 1 := ENNReal.inv_le_one.2 Fact.out
  haveI : ENNReal.HolderTriple (1 - r⁻¹)⁻¹ r 1 :=
    ⟨by rw [inv_inv, inv_one, tsub_add_cancel_of_le hr]⟩
  have h1 : MemLp (fun t => h (x - t)) r volume :=
    hh.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have h2 := (φ.memLp (1 - r⁻¹)⁻¹ volume).fun_mul (r := 1) h1
  simpa [ConvolutionExistsAt] using memLp_one_iff_integrable.1 h2

/-- Assume `h₁` belongs to $L^{r}$ with respect to `volume` and `h₂` belongs to $L^{r}$ with
respect to `volume`. Then `χ.blockFn j (fun y => h₁ y + h₂ y) x` equals `χ.blockFn j h₁ x +
χ.blockFn j h₂ x`. -/
theorem blockFn_apply_add (j : ℕ) {h₁ h₂ : V → ℂ} (h1 : MemLp h₁ r volume)
    (h2 : MemLp h₂ r volume) (x : V) :
    χ.blockFn j (fun y => h₁ y + h₂ y) x = χ.blockFn j h₁ x + χ.blockFn j h₂ x :=
  (convolutionExists_schwartz (𝓕⁻ (χ.blockSchwartz j)) h1 x).distrib_add
    (convolutionExists_schwartz _ h2 x)

/-- Assume `h₁` belongs to $L^{r}$ with respect to `volume` and `h₂` belongs to $L^{r}$ with
respect to `volume`. Then `χ.blockFn j (fun y => h₁ y - h₂ y) x` equals `χ.blockFn j h₁ x -
χ.blockFn j h₂ x`. -/
theorem blockFn_apply_sub (j : ℕ) {h₁ h₂ : V → ℂ} (h1 : MemLp h₁ r volume)
    (h2 : MemLp h₂ r volume) (x : V) :
    χ.blockFn j (fun y => h₁ y - h₂ y) x = χ.blockFn j h₁ x - χ.blockFn j h₂ x := by
  have e1 := convolutionExists_schwartz (𝓕⁻ (χ.blockSchwartz j)) h1 x
  have e2 := convolutionExists_schwartz (𝓕⁻ (χ.blockSchwartz j)) h2 x
  simp only [Cutoff.blockFn, Cutoff.kernel, convolution_def, ConvolutionExistsAt,
    ContinuousLinearMap.mul_apply'] at e1 e2 ⊢
  rw [← integral_sub e1 e2]
  congr 1; funext t; ring

/-- If `∀ i ∈ s, MemLp (F i) r volume`, then `χ.blockFn j (fun y => ∑ i ∈ s, F i y) x` expands as
the sum `∑ i ∈ s, χ.blockFn j (F i) x`. -/
theorem blockFn_apply_finsetSum {ι : Type*} (j : ℕ) (s : Finset ι) {F : ι → V → ℂ}
    (hF : ∀ i ∈ s, MemLp (F i) r volume) (x : V) :
    χ.blockFn j (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, χ.blockFn j (F i) x := by
  have e := fun i (hi : i ∈ s) =>
    convolutionExists_schwartz (𝓕⁻ (χ.blockSchwartz j)) (hF i hi) x
  simp only [Cutoff.blockFn, Cutoff.kernel, convolution_def, ConvolutionExistsAt,
    ContinuousLinearMap.mul_apply', Finset.mul_sum] at e ⊢
  exact integral_finsetSum s e

/-- `χ.blockFn j (fun _ => 0)` vanishes. -/
theorem blockFn_zero (j : ℕ) : χ.blockFn j (fun _ => 0) = 0 :=
  convolution_zero

/-- `χ.lowPart j h x` expands as the sum `∑ i ∈ Finset.range (j - 2), χ.blockFn i h x`. -/
theorem lowPart_apply (j : ℕ) (h : V → ℂ) (x : V) :
    χ.lowPart j h x = ∑ i ∈ Finset.range (j - 2), χ.blockFn i h x := by
  simp [Cutoff.lowPart]

/-- `χ.nearPart j h x` expands as the sum `∑ i ∈ Finset.Icc (j - 2) (j + 2), χ.blockFn i h x`. -/
theorem nearPart_apply (j : ℕ) (h : V → ℂ) (x : V) :
    χ.nearPart j h x = ∑ i ∈ Finset.Icc (j - 2) (j + 2), χ.blockFn i h x := by
  simp [Cutoff.nearPart]

/-- If `j < 3`, then `χ.lowPart j h` vanishes. -/
theorem lowPart_eq_zero {j : ℕ} (hj : j < 3) (h : V → ℂ) : χ.lowPart j h = 0 := by
  funext x
  rw [lowPart_apply, show j - 2 = 0 by omega]
  simp

/-- If `3 ≤ j` and `h` belongs to $L^{r}$ with respect to `volume`, then `χ.lowPart j h` equals
`χ.lowFn (j - 3) h`. -/
theorem lowPart_eq_lowFn {j : ℕ} (hj : 3 ≤ j) {h : V → ℂ} (hh : MemLp h r volume) :
    χ.lowPart j h = χ.lowFn (j - 3) h := by
  funext x
  rw [lowPart_apply, show j - 2 = j - 3 + 1 by omega, χ.sum_range_blockFn _ hh]

/-- If `h` belongs to $L^{r}$ with respect to `volume`, then `χ.lowPart j h x + χ.nearPart j h x`
equals `χ.lowFn (j + 2) h x`. -/
theorem lowPart_add_nearPart (j : ℕ) {h : V → ℂ} (hh : MemLp h r volume) (x : V) :
    χ.lowPart j h x + χ.nearPart j h x = χ.lowFn (j + 2) h x := by
  rw [lowPart_apply, nearPart_apply, ← χ.sum_range_blockFn _ hh,
    show Finset.Icc (j - 2) (j + 2) = Finset.Ico (j - 2) (j + 2 + 1) by ext; simp,
    Finset.sum_range_add_sum_Ico _ (by omega)]

/-- If `h` belongs to $L^{r}$ with respect to `volume`, then `χ.lowPart j h` belongs to $L^{r}$
with respect to `volume`. -/
theorem memLp_lowPart (j : ℕ) {h : V → ℂ} (hh : MemLp h r volume) :
    MemLp (χ.lowPart j h) r volume :=
  memLp_finsetSum' _ fun i _ => χ.memLp_blockFn i hh

/-- If `h` belongs to $L^{r}$ with respect to `volume`, then `χ.nearPart j h` belongs to $L^{r}$
with respect to `volume`. -/
theorem memLp_nearPart (j : ℕ) {h : V → ℂ} (hh : MemLp h r volume) :
    MemLp (χ.nearPart j h) r volume :=
  memLp_finsetSum' _ fun i _ => χ.memLp_blockFn i hh

/-- `‖Δ̃_j h‖_{L^r} ≤ 5 C_χ ‖h‖_{L^r}`. -/
theorem eLpNorm_nearPart_le (j : ℕ) {h : V → ℂ} (hh : MemLp h r volume) :
    eLpNorm (χ.nearPart j h) r volume ≤ 5 * χ.blockConst * eLpNorm h r volume := by
  refine (eLpNorm_sum_le (μ := volume) Fact.out).trans ?_
  calc ∑ i ∈ Finset.Icc (j - 2) (j + 2), eLpNorm (χ.blockFn i h) r volume
      ≤ ∑ i ∈ Finset.Icc (j - 2) (j + 2), χ.blockConst * eLpNorm h r volume :=
        Finset.sum_le_sum fun i _ => χ.eLpNorm_blockFn_le i hh
    _ = (Finset.Icc (j - 2) (j + 2)).card * (χ.blockConst * eLpNorm h r volume) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 5 * (χ.blockConst * eLpNorm h r volume) := by
        gcongr
        have : (Finset.Icc (j - 2) (j + 2)).card ≤ 5 := by simp; omega
        exact_mod_cast this
    _ = 5 * χ.blockConst * eLpNorm h r volume := by ring

omit [Fact (1 ≤ r)] in
/-- Hölder with an `L^∞` factor on the left. -/
theorem eLpNorm_mul_le_top_mul {a h : V → ℂ} (hh : AEStronglyMeasurable h volume) :
    eLpNormWithoutMeasurability (fun x => a x * h x) r volume ≤
      eLpNormWithoutMeasurability a ⊤ volume * eLpNormWithoutMeasurability h r volume := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [eLpNormWithoutMeasurability]
  rw [eLpNormWithoutMeasurability_top]
  rcases eq_or_ne r ∞ with rfl | hrt
  · simp only [eLpNormWithoutMeasurability_top, eLpNormEssSup_eq_essSup_eNorm, eNorm_mul]
    exact ENNReal.essSup_mul_le (‖a ·‖ₑ) (‖h ·‖ₑ)
  by_cases ha : eLpNormEssSup a volume = ∞
  · by_cases hz : h =ᵐ[volume] 0
    · have hprod : (fun x => a x * h x) =ᵐ[volume] 0 := hz.mono fun x hx => by
        simp [hx]
      rw [eLpNormWithoutMeasurability_congr_ae hprod, eLpNormWithoutMeasurability_zero]
      exact bot_le
    · have hh0 : eLpNormWithoutMeasurability h r volume ≠ 0 := by
        rwa [eLpNormWithoutMeasurability_eq hh, ne_eq, eLpNorm_eq_zero_iff hr0]
      simpa [ha, ENNReal.top_mul, hh0] using
        (le_top : eLpNormWithoutMeasurability (fun x => a x * h x) r volume ≤ ∞)
  exact eLpNormWithoutMeasurability_le_mul ha hr0 hrt <|
    (eNorm_ae_le_eLpNormEssSup a volume).mono fun x hx => by
      rw [eNorm_mul]
      exact mul_le_mul_left hx _

omit [Fact (1 ≤ r)] in
/-- Hölder with an `L^∞` factor on the right. -/
theorem eLpNorm_mul_le_mul_top {a h : V → ℂ} (ha : AEStronglyMeasurable a volume) :
    eLpNormWithoutMeasurability (fun x => a x * h x) r volume ≤
      eLpNormWithoutMeasurability a r volume * eLpNormWithoutMeasurability h ⊤ volume := by
  simpa only [mul_comm] using (eLpNorm_mul_le_top_mul (a := h) (r := r) ha)

omit [Fact (1 ≤ r)] in
/-- Assume `a` belongs to $L^\infty$ with respect to `volume` and `h` belongs to $L^{r}$ with
respect to `volume`. Then the map `fun x => a x * h x` belongs to $L^{r}$ with respect to
`volume`. -/
theorem memLp_mul_top {a h : V → ℂ} (ha : MemLp a ⊤ volume) (hh : MemLp h r volume) :
    MemLp (fun x => a x * h x) r volume :=
  ha.fun_mul hh

/-- A continuous function is bounded everywhere by its essential supremum. -/
theorem enorm_le_eLpNorm_top_of_continuous {E : Type*} [NormedAddCommGroup E] {F : V → E}
    (hF : Continuous F) (x : V) : ‖F x‖ₑ ≤ eLpNorm F ⊤ volume := by
  set M := eLpNorm F ⊤ volume
  have hU : IsOpen {x | M < ‖F x‖ₑ} := isOpen_lt continuous_const hF.enorm
  have h0 : volume {x | M < ‖F x‖ₑ} = 0 := by
    have h := enorm_ae_le_eLpNormEssSup F volume
    rw [ae_iff] at h
    simpa only [M, eLpNorm_exponent_top hF.aestronglyMeasurable, not_le] using h
  have hempty := (hU.measure_eq_zero_iff volume).1 h0
  by_contra hx
  have : x ∈ {x | M < ‖F x‖ₑ} := not_le.1 hx
  rw [hempty] at this
  exact this

/-! #### `ofFun` calculus -/

/-- Assume `f` belongs to $L^{p}$ with respect to `volume`, `g` belongs to $L^{p}$ with respect to
`volume`, and `f = g`. Then `ofFun p hf` equals `ofFun p hg`. -/
theorem ofFun_congr {f g : V → ℂ} (hf : MemLp f p volume) (hg : MemLp g p volume) (h : f = g) :
    ofFun p hf = ofFun p hg := by
  subst h; rfl

/-- If `f` belongs to $L^{p}$ with respect to `volume` and `g` belongs to $L^{p}$ with respect to
`volume`, then `ofFun p (hf.add hg)` equals `ofFun p hf + ofFun p hg`. -/
theorem ofFun_add {f g : V → ℂ} (hf : MemLp f p volume) (hg : MemLp g p volume) :
    ofFun p (hf.add hg) = ofFun p hf + ofFun p hg := by
  unfold ofFun
  rw [MemLp.toLp_add hf hg]
  exact coe_Lp_add _ _

/-- If `f` belongs to $L^{p}$ with respect to `volume` and `g` belongs to $L^{p}$ with respect to
`volume`, then `ofFun p (hf.sub hg)` equals `ofFun p hf - ofFun p hg`. -/
theorem ofFun_sub {f g : V → ℂ} (hf : MemLp f p volume) (hg : MemLp g p volume) :
    ofFun p (hf.sub hg) = ofFun p hf - ofFun p hg := by
  unfold ofFun
  rw [MemLp.toLp_sub hf hg]
  exact coe_Lp_sub _ _

/-- If `∀ i, MemLp (F i) p volume` and `(∑ i ∈ s, F i)` belongs to $L^{p}$ with respect to
`volume`, then `ofFun p h` expands as the sum `∑ i ∈ s, ofFun p (hF i)`. -/
theorem ofFun_finsetSum {ι : Type*} [DecidableEq ι] (s : Finset ι) {F : ι → V → ℂ}
    (hF : ∀ i, MemLp (F i) p volume) (h : MemLp (∑ i ∈ s, F i) p volume) :
    ofFun p h = ∑ i ∈ s, ofFun p (hF i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact coe_Lp_zero
  | insert a s ha ih =>
    have hs : MemLp (∑ i ∈ s, F i) p volume := memLp_finsetSum' _ fun i _ => hF i
    rw [ofFun_congr h ((hF a).add hs) (Finset.sum_insert ha), ofFun_add (hF a) hs, ih hs,
      Finset.sum_insert ha]

end Fun

/-! ### Spectral support: the vanishing pieces of the commutator -/

section Spectral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (χ : Cutoff V) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `Δ_{m+3}(S_m a · S_m b) = 0`: the product has frequencies `< 2^{m+2}`. -/
theorem blockFn_lowFn_mul_lowFn (m : ℕ) {a b : V → ℂ} (ha : MemLp a ⊤ volume)
    (hb : MemLp b ⊤ volume) :
    χ.blockFn (m + 3) (fun y => χ.lowFn m a y * χ.lowFn m b y) = 0 := by
  refine conv_mul_conv_eq_zero (χ.blockSchwartz (m + 3)) (χ.lowSchwartz m) (χ.lowSchwartz m)
    ha hb fun ξ η => ?_
  simp only [Cutoff.blockSchwartz_apply, Cutoff.lowSchwartz_apply]
  by_cases h1 : χ.low m ξ = 0
  · simp [h1]
  by_cases h2 : χ.low m η = 0
  · simp [h2]
  have e1 : ‖ξ‖ < 2 ^ (m + 1) := lt_of_not_ge fun h => h1 (χ.low_eq_zero h)
  have e2 : ‖η‖ < 2 ^ (m + 1) := lt_of_not_ge fun h => h2 (χ.low_eq_zero h)
  have : χ.block (m + 2 + 1) (ξ + η) = 0 := by
    apply χ.block_succ_eq_zero_of_le
    have := norm_add_le ξ η
    have e : (2 : ℝ) ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    linarith
  simp [this]

/-- `Δ_{m+3}(S_m a · Δ_i b) = 0` for `i ≥ m + 6`: the product has frequencies `> 2^{m+4}`. -/
theorem blockFn_lowFn_mul_blockFn (m : ℕ) {i : ℕ} (hi : m + 6 ≤ i) {a b : V → ℂ}
    (ha : MemLp a ⊤ volume) (hb : MemLp b ⊤ volume) :
    χ.blockFn (m + 3) (fun y => χ.lowFn m a y * χ.blockFn i b y) = 0 := by
  refine conv_mul_conv_eq_zero (χ.blockSchwartz (m + 3)) (χ.lowSchwartz m) (χ.blockSchwartz i)
    ha hb fun ξ η => ?_
  simp only [Cutoff.blockSchwartz_apply, Cutoff.lowSchwartz_apply]
  by_cases h1 : χ.low m ξ = 0
  · simp [h1]
  by_cases h2 : χ.block i η = 0
  · simp [h2]
  have e1 : ‖ξ‖ < 2 ^ (m + 1) := lt_of_not_ge fun h => h1 (χ.low_eq_zero h)
  have e2 := χ.lt_norm_of_block_ne_zero (by omega) h2
  have e3 : (2 : ℝ) ^ (m + 5) ≤ 2 ^ (i - 1) := pow_le_pow_right₀ one_le_two (by omega)
  have : χ.block (m + 3) (ξ + η) = 0 := by
    apply χ.block_eq_zero_of_le
    have := norm_sub_le (ξ + η) ξ
    rw [add_sub_cancel_left] at this
    have e4 : (2 : ℝ) ^ (m + 3 + 1) = 8 * 2 ^ (m + 1) := by ring
    have e5 : (2 : ℝ) ^ (m + 5) = 16 * 2 ^ (m + 1) := by ring
    have : (0 : ℝ) < 2 ^ (m + 1) := by positivity
    linarith
  simp [this]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- If `i + 2 ≤ j`, then `χ.block i ξ * χ.block j ξ` vanishes. -/
theorem block_mul_block_eq_zero {i j : ℕ} (hij : i + 2 ≤ j) (ξ : V) :
    χ.block i ξ * χ.block j ξ = 0 := by
  by_cases h1 : χ.block i ξ = 0
  · simp [h1]
  by_cases h2 : χ.block j ξ = 0
  · simp [h2]
  exfalso
  have e1 := χ.norm_lt_of_block_ne_zero h1
  have e2 := χ.lt_norm_of_block_ne_zero (by omega) h2
  have : (2 : ℝ) ^ (i + 1) ≤ 2 ^ (j - 1) := pow_le_pow_right₀ one_le_two (by omega)
  linarith

/-- `Δ_j Δ_i = 0` on `𝓢'` for `i ∉ W j`. -/
theorem blockOp_blockOp_eq_zero {i j : ℕ} (hij : i ∉ Cutoff.window j) (u : 𝓢'(V, ℂ)) :
    χ.blockOp j (χ.blockOp i u) = 0 := by
  rw [Cutoff.blockOp_blockOp χ χ j i u]
  have : ((χ.blockSchwartz i : V → ℂ) * (χ.blockSchwartz j : V → ℂ)) = fun _ => (0 : ℂ) := by
    funext ξ
    simp only [Pi.mul_apply, Cutoff.blockSchwartz_apply]
    rw [Cutoff.mem_window_iff] at hij
    rw [← Complex.ofReal_mul]
    rcases (by omega : i + 2 ≤ j ∨ j + 2 ≤ i) with h | h
    · rw [block_mul_block_eq_zero χ h]; simp
    · rw [mul_comm, block_mul_block_eq_zero χ h]; simp
  rw [this, TemperedDistribution.fourierMultiplierCLM_const]
  simp

/-- `Δ_j G = Δ_j Δ̃_j G` in `L^p`: `‖Δ_j G − Δ_j Δ̃_j G‖_{L^p} = 0`. -/
theorem eLpNorm_blockFn_sub_nearPart (j : ℕ) {G : V → ℂ} (hG : MemLp G p volume) :
    eLpNorm (fun x => χ.blockFn j G x - χ.blockFn j (χ.nearPart j G) x) p volume = 0 := by
  have hH := memLp_nearPart χ j hG
  have hfun : (fun x => χ.blockFn j G x - χ.blockFn j (χ.nearPart j G) x) =
      χ.blockFn j (G - χ.nearPart j G) := by
    funext x; exact (blockFn_apply_sub χ j hG hH x).symm
  have hsum : ofFun p hH = ∑ i ∈ Finset.Icc (j - 2) (j + 2), ofFun p (χ.memLp_blockFn i hG) :=
    ofFun_finsetSum (F := fun i => χ.blockFn i G) _ (fun i => χ.memLp_blockFn i hG) hH
  rw [hfun, ← χ.distLpNorm_blockOp_ofFun j (hG.sub hH), ofFun_sub hG hH, hsum]
  simp only [← χ.blockOp_ofFun _ hG]
  set u := ofFun p hG
  have hW : Cutoff.window j ⊆ Finset.Icc (j - 2) (j + 2) := by
    intro i hi
    rw [Cutoff.mem_window_iff] at hi
    simp only [Finset.mem_Icc]; omega
  rw [map_sub, map_sum, ← Finset.sum_sdiff hW, Finset.sum_eq_zero fun i hi =>
    blockOp_blockOp_eq_zero χ (Finset.mem_sdiff.1 hi).2 u, zero_add,
    Cutoff.blockOp_sum_window χ χ j u, map_sum, sub_self, distLpNorm_zero]

/-- `Δ_{m+3}(S_m a · (G − S_{m+5} G)) = 0` in `L^p`: limit of the vanishing finite pieces. -/
theorem eLpNorm_blockFn_lowFn_mul_high (hp : p ≠ ⊤) (m : ℕ) {a G : V → ℂ}
    (ha : MemLp a ⊤ volume) (hG : MemLp G p volume) (hGi : MemLp G ⊤ volume) :
    eLpNorm (χ.blockFn (m + 3) (fun y => χ.lowFn m a y * (G y - χ.lowFn (m + 5) G y)))
      p volume = 0 := by
  have hA : MemLp (χ.lowFn m a) ⊤ volume := χ.memLp_lowFn m ha
  have hbound : ∀ N, m + 5 ≤ N →
      eLpNorm (χ.blockFn (m + 3) (fun y => χ.lowFn m a y * (G y - χ.lowFn (m + 5) G y)))
        p volume ≤ χ.blockConst * eLpNorm (χ.lowFn m a) ⊤ volume *
          eLpNorm (χ.lowFn N G - G) p volume := by
    intro N hN
    have hG1 : MemLp (fun y => G y - χ.lowFn N G y) p volume := hG.sub (χ.memLp_lowFn N hG)
    have hblk : ∀ i, MemLp (fun y => χ.lowFn m a y * χ.blockFn i G y) p volume :=
      fun i => memLp_mul_top hA (χ.memLp_blockFn i hG)
    have hfun : χ.blockFn (m + 3) (fun y => χ.lowFn m a y * (G y - χ.lowFn (m + 5) G y)) =
        χ.blockFn (m + 3) (fun y => χ.lowFn m a y * (G y - χ.lowFn N G y)) := by
      funext x
      have e : (fun y => χ.lowFn m a y * (G y - χ.lowFn (m + 5) G y)) =
          fun y => χ.lowFn m a y * (G y - χ.lowFn N G y) +
            ∑ i ∈ Finset.Ico (m + 5 + 1) (N + 1), χ.lowFn m a y * χ.blockFn i G y := by
        funext y
        rw [← Finset.mul_sum, ← mul_add, ← χ.sum_range_blockFn N hG y,
          ← χ.sum_range_blockFn (m + 5) hG y,
          ← Finset.sum_range_add_sum_Ico _ (show m + 5 + 1 ≤ N + 1 by omega)]
        ring
      rw [e, blockFn_apply_add χ _ (memLp_mul_top hA hG1)
          (memLp_finsetSum _ fun i _ => hblk i) x,
        blockFn_apply_finsetSum χ _ _ (fun i _ => hblk i) x,
        Finset.sum_eq_zero fun i hi => ?_, add_zero]
      rw [Finset.mem_Ico] at hi
      rw [blockFn_lowFn_mul_blockFn χ m (by omega) ha hGi]
      rfl
    rw [hfun]
    refine (χ.eLpNorm_blockFn_le _ (memLp_mul_top hA hG1)).trans ?_
    rw [mul_assoc]
    gcongr
    have hAm := hA.aestronglyMeasurable
    have hGm := hG1.aestronglyMeasurable
    have hprod := eLpNorm_mul_le_top_mul (a := χ.lowFn m a) (r := p) hGm
    have hprodM : AEStronglyMeasurable (fun x => χ.lowFn m a x * (G x - χ.lowFn N G x))
        volume := hAm.mul hGm
    rw [eLpNormWithoutMeasurability_eq hprodM, eLpNormWithoutMeasurability_eq hAm,
      eLpNormWithoutMeasurability_eq hGm] at hprod
    refine hprod.trans_eq ?_
    congr 1
    exact eLpNorm_sub_comm G _ p volume
  have hfin : χ.blockConst * eLpNorm (χ.lowFn m a) ⊤ volume ≠ ⊤ :=
    ENNReal.mul_ne_top χ.blockConst_ne_top hA.eLpNorm_ne_top
  have ht := ENNReal.Tendsto.const_mul (χ.tendsto_lowFn hp hG) (Or.inr hfin)
  rw [mul_zero] at ht
  exact le_antisymm (ge_of_tendsto ht (eventually_atTop.2 ⟨m + 5, hbound⟩)) bot_le

end Spectral

/-! ### The commutator at a fixed frequency -/

section Block

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (χ : Cutoff V) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `Δ_j(S_{j−3} f · S_{j−3} G) = 0` (trivially for `j ≤ 2`, where `S_{j−3} = 0`). -/
theorem blockFn_lowPart_mul_lowPart (j : ℕ) {f G : V → ℂ} (hfi : MemLp f ⊤ volume)
    (hGi : MemLp G ⊤ volume) :
    χ.blockFn j (fun y => χ.lowPart j f y * χ.lowPart j G y) = 0 := by
  rcases Nat.lt_or_ge j 3 with hj | hj
  · simpa [lowPart_eq_zero χ hj] using blockFn_zero χ j
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
    rw [lowPart_eq_lowFn χ hj hfi, lowPart_eq_lowFn χ hj hGi, show m + 3 - 3 = m by omega]
    exact blockFn_lowFn_mul_lowFn χ m hfi hGi

/-- `Δ_j(S_{j−3} f · (G − S_{j+2} G)) = 0` almost everywhere. -/
theorem blockFn_lowPart_mul_high_ae (hp : p ≠ ⊤) (j : ℕ) {f G : V → ℂ}
    (hfi : MemLp f ⊤ volume) (hG : MemLp G p volume) (hGi : MemLp G ⊤ volume) :
    χ.blockFn j (fun y => χ.lowPart j f y * (G y - χ.lowFn (j + 2) G y)) =ᵐ[volume] 0 := by
  rcases Nat.lt_or_ge j 3 with hj | hj
  · refine Filter.EventuallyEq.of_eq ?_
    simpa [lowPart_eq_zero χ hj] using blockFn_zero χ j
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
    refine (eLpNorm_eq_zero_iff (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne').1 ?_
    rw [lowPart_eq_lowFn χ hj hfi, show m + 3 - 3 = m by omega]
    exact eLpNorm_blockFn_lowFn_mul_high χ hp m hfi hG hGi

/-- **The commutator at frequency `2^j`.** With `H = Δ̃_j G`:
`‖Δ_j(fG) − fΔ_jG‖_p ≤ ‖Δ_j(fH) − fΔ_jH‖_p + C_χ ‖f − S_{j−3}f‖_p (1 + 5C_χ) ‖G‖_∞`.

Proof: `G − H = S_{j−3}G + (G − S_{j+2}G)`; the pieces `Δ_j(S_{j−3}f · (G − H))` and
`f(Δ_jG − Δ_jH)` vanish by spectral support, and `(f − S_{j−3}f)(G − H)` is estimated
crudely. -/
theorem eLpNorm_commutator_le_near (hp : p ≠ ⊤) (j : ℕ) {f G : V → ℂ}
    (hfi : MemLp f ⊤ volume) (hf : MemLp f p volume) (hG : MemLp G p volume)
    (hGi : MemLp G ⊤ volume) :
    eLpNorm (fun x => χ.blockFn j (fun y => f y * G y) x - f x * χ.blockFn j G x) p volume ≤
      eLpNorm (fun x => χ.blockFn j (fun y => f y * χ.nearPart j G y) x -
          f x * χ.blockFn j (χ.nearPart j G) x) p volume +
        χ.blockConst * eLpNorm (fun x => f x - χ.lowPart j f x) p volume *
          ((1 + 5 * χ.blockConst) * eLpNorm G ⊤ volume) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set H := χ.nearPart j G with hHdef
  set Fl := χ.lowPart j f with hFldef
  set Gl := χ.lowPart j G with hGldef
  set Gh : V → ℂ := fun y => G y - χ.lowFn (j + 2) G y with hGhdef
  set Fh : V → ℂ := fun y => f y - Fl y with hFhdef
  set D : V → ℂ := fun y => G y - H y with hDdef
  have hH : MemLp H p volume := memLp_nearPart χ j hG
  have hHi : MemLp H ⊤ volume := memLp_nearPart χ j hGi
  have hFli : MemLp Fl ⊤ volume := memLp_lowPart χ j hfi
  have hFl : MemLp Fl p volume := memLp_lowPart χ j hf
  have hGl : MemLp Gl p volume := memLp_lowPart χ j hG
  have hGh : MemLp Gh p volume := hG.sub (χ.memLp_lowFn _ hG)
  have hFh : MemLp Fh p volume := hf.sub hFl
  have hD : MemLp D p volume := hG.sub hH
  have hDi : MemLp D ⊤ volume := hGi.sub hHi
  have hDdec : ∀ y, D y = Gl y + Gh y := fun y => by
    have := lowPart_add_nearPart χ j hG y
    simp only [hDdef, hGhdef, ← this]
    ring
  -- the three pieces
  set T1 : V → ℂ := fun x => χ.blockFn j (fun y => f y * H y) x - f x * χ.blockFn j H x
  set T4 : V → ℂ := χ.blockFn j (fun y => Fh y * D y)
  set Z : V → ℂ := fun x => χ.blockFn j (fun y => Fl y * Gl y) x +
    χ.blockFn j (fun y => Fl y * Gh y) x - f x * (χ.blockFn j G x - χ.blockFn j H x)
  have hR : (fun x => χ.blockFn j (fun y => f y * G y) x - f x * χ.blockFn j G x) =
      T1 + T4 + Z := by
    funext x
    have e1 : (fun y => f y * G y) = fun y => f y * H y + f y * D y := by
      funext y; simp only [hDdef]; ring
    have e2 : (fun y => f y * D y) =
        fun y => (Fl y * Gl y + Fl y * Gh y) + Fh y * D y := by
      funext y; rw [hDdec y]; simp only [hFhdef]; ring
    have hfD : MemLp (fun y => f y * D y) p volume := memLp_mul_top hfi hD
    have hFlGl : MemLp (fun y => Fl y * Gl y) p volume := memLp_mul_top hFli hGl
    have hFlGh : MemLp (fun y => Fl y * Gh y) p volume := memLp_mul_top hFli hGh
    have hFhD : MemLp (fun y => Fh y * D y) p volume := hFh.fun_mul hDi
    rw [e1, blockFn_apply_add χ j (memLp_mul_top hfi hH) hfD x, e2,
      blockFn_apply_add χ j (h₁ := fun y => Fl y * Gl y + Fl y * Gh y) (hFlGl.add hFlGh) hFhD x,
      blockFn_apply_add χ j hFlGl hFlGh x]
    simp only [Pi.add_apply, T1, T4, Z]
    ring
  have hZ : Z =ᵐ[volume] 0 := by
    have h1 : χ.blockFn j (fun y => Fl y * Gl y) = 0 := blockFn_lowPart_mul_lowPart χ j hfi hGi
    have h2 : χ.blockFn j (fun y => Fl y * Gh y) =ᵐ[volume] 0 :=
      blockFn_lowPart_mul_high_ae χ hp j hfi hG hGi
    have h3 : (fun x => χ.blockFn j G x - χ.blockFn j H x) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff hp0).1
        (eLpNorm_blockFn_sub_nearPart χ j hG)
    filter_upwards [h2, h3] with x hx2 hx3
    simp only [Z, Pi.zero_apply]
    rw [show χ.blockFn j G x - χ.blockFn j H x = 0 from hx3,
      show χ.blockFn j (fun y => Fl y * Gh y) x = 0 from hx2, h1]
    simp
  have hFhD : MemLp (fun y => Fh y * D y) p volume := hFh.fun_mul hDi
  have hT4 : eLpNorm T4 p volume ≤
      χ.blockConst * eLpNorm Fh p volume * ((1 + 5 * χ.blockConst) * eLpNorm G ⊤ volume) := by
    refine (χ.eLpNorm_blockFn_le j hFhD).trans ?_
    rw [mul_assoc]
    gcongr
    have hm := hFh.aestronglyMeasurable
    have hDm := hDi.aestronglyMeasurable
    have hprod := eLpNorm_mul_le_mul_top (h := D) (r := p) hm
    have hprodM : AEStronglyMeasurable (fun x => Fh x * D x) volume := hm.mul hDm
    rw [eLpNormWithoutMeasurability_eq hprodM, eLpNormWithoutMeasurability_eq hDm,
      eLpNormWithoutMeasurability_eq hm] at hprod
    refine hprod.trans ?_
    gcongr
    calc eLpNorm D ⊤ volume ≤ eLpNorm G ⊤ volume + eLpNorm H ⊤ volume :=
          eLpNorm_sub_le (f := G) (g := H) (μ := volume) le_top
      _ ≤ eLpNorm G ⊤ volume + 5 * χ.blockConst * eLpNorm G ⊤ volume := by
          gcongr; exact eLpNorm_nearPart_le χ j hGi
      _ = (1 + 5 * χ.blockConst) * eLpNorm G ⊤ volume := by ring
  have hR' : eLpNorm (T1 + T4 + Z) p volume = eLpNorm (T1 + T4) p volume :=
    eLpNorm_congr_ae (by simpa using (EventuallyEq.rfl : (T1 + T4) =ᵐ[volume] (T1 + T4)).add hZ)
  rw [hR, hR']
  exact (eLpNorm_add_le (f := T1) (g := T4) (μ := volume) hp1).trans (add_le_add le_rfl hT4)

end Block

/-! ### Summing the blocks -/

section Sum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (χ : Cutoff V) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **High part of `f`**: `‖f − S_{j−3} f‖_{L^p} ≤ ∑_{k ≥ j − 2} ‖Δ_k f‖_{L^p}` (`p < ∞`). -/
theorem eLpNorm_sub_lowPart_le (hp : p ≠ ⊤) (j : ℕ) {f : V → ℂ} (hf : MemLp f p volume) :
    eLpNorm (fun x => f x - χ.lowPart j f x) p volume ≤
      ∑' d, tailSeq (fun k => eLpNorm (χ.blockFn k f) p volume) j d := by
  set α : ℕ → ℝ≥0∞ := fun k => eLpNorm (χ.blockFn k f) p volume
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hbound : ∀ N, j ≤ N → eLpNorm (fun x => f x - χ.lowPart j f x) p volume ≤
      eLpNorm (χ.lowFn N f - f) p volume + ∑' d, tailSeq α j d := by
    intro N hN
    have hdec : (fun x => f x - χ.lowPart j f x) = (fun x => f x - χ.lowFn N f x) +
        ∑ i ∈ Finset.Ico (j - 2) (N + 1), χ.blockFn i f := by
      funext x
      rw [Pi.add_apply, Finset.sum_apply, ← χ.sum_range_blockFn N hf x, lowPart_apply,
        ← Finset.sum_range_add_sum_Ico _ (show j - 2 ≤ N + 1 by omega)]
      ring
    rw [hdec]
    refine (eLpNorm_add_le (μ := volume) hp1).trans ?_
    gcongr
    · exact (eLpNorm_sub_comm f _ p volume).le
    · refine (eLpNorm_sum_le (μ := volume) hp1).trans ?_
      calc ∑ i ∈ Finset.Ico (j - 2) (N + 1), α i
          = ∑ i ∈ Finset.Ico (j - 2) (N + 1), tailSeq α j (i + 2 - j) :=
            Finset.sum_congr rfl fun i hi => by
              rw [Finset.mem_Ico] at hi
              simp only [tailSeq]
              rw [if_pos (by omega), show j + (i + 2 - j) - 2 = i by omega]
        _ = ∑ d ∈ (Finset.Ico (j - 2) (N + 1)).image (fun i => i + 2 - j), tailSeq α j d :=
            (Finset.sum_image fun i hi k hk h => by
              simp only [Finset.coe_Ico, Set.mem_Ico] at hi hk; omega).symm
        _ ≤ ∑' d, tailSeq α j d := ENNReal.sum_le_tsum _
  have ht := (χ.tendsto_lowFn hp hf).add (tendsto_const_nhds (x := ∑' d, tailSeq α j d))
  rw [zero_add] at ht
  exact ge_of_tendsto ht (eventually_atTop.2 ⟨j, hbound⟩)

/-- `‖Δ̃_j G‖_{L^p} ≤ ∑_{a ∈ W j} ∑_{b ∈ W a} ‖Δ_b G‖_{L^p}`. -/
theorem eLpNorm_nearPart_le_window (j : ℕ) {G : V → ℂ} (hG : MemLp G p volume) :
    eLpNorm (χ.nearPart j G) p volume ≤
      ∑ a ∈ Cutoff.window j, ∑ b ∈ Cutoff.window a, eLpNorm (χ.blockFn b G) p volume := by
  refine (eLpNorm_sum_le (μ := volume) Fact.out).trans ?_
  set x : ℕ → ℝ≥0∞ := fun b => eLpNorm (χ.blockFn b G) p volume
  set S := (Cutoff.window j).sigma fun a => Cutoff.window a
  calc ∑ i ∈ Finset.Icc (j - 2) (j + 2), x i ≤ ∑ u ∈ S.image Sigma.snd, x u := by
        refine Finset.sum_le_sum_of_subset fun i hi => ?_
        rw [Finset.mem_Icc] at hi
        rw [Finset.mem_image]
        refine ⟨⟨if i + 1 ≤ j then j - 1 else if j + 1 ≤ i then j + 1 else j, i⟩, ?_, rfl⟩
        rw [Finset.mem_sigma, Cutoff.mem_window_iff, Cutoff.mem_window_iff]
        dsimp only
        split_ifs <;> omega
    _ ≤ ∑ u ∈ S, x u.2 := Finset.sum_image_le_of_nonneg fun _ _ => bot_le
    _ = ∑ a ∈ Cutoff.window j, ∑ b ∈ Cutoff.window a, x b := Finset.sum_sigma _ _ _

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Weights along three nested windows: `2^{js} 2^{−j} 2^b ≤ 4 · 2^{3|s|} 2^{cs}`. -/
theorem weight_mul_le_of_window {s : ℝ} {j a b c : ℕ} (ha : a ∈ Cutoff.window j)
    (hb : b ∈ Cutoff.window a) (hc : c ∈ Cutoff.window b) :
    Cutoff.weight s j * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ))) *
        ENNReal.ofReal ((2 : ℝ) ^ (b : ℝ)) ≤
      4 * ENNReal.ofReal ((2 : ℝ) ^ |s|) ^ 3 * Cutoff.weight s c := by
  have hw : Cutoff.weight s j ≤ ENNReal.ofReal ((2 : ℝ) ^ |s|) ^ 3 * Cutoff.weight s c := by
    calc Cutoff.weight s j ≤ ENNReal.ofReal ((2 : ℝ) ^ |s|) * Cutoff.weight s a :=
          Cutoff.weight_le_of_mem_window ha
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ |s|) * (ENNReal.ofReal ((2 : ℝ) ^ |s|) *
            (ENNReal.ofReal ((2 : ℝ) ^ |s|) * Cutoff.weight s c)) := by
          gcongr
          exact (Cutoff.weight_le_of_mem_window hb).trans
            (mul_le_mul_right (Cutoff.weight_le_of_mem_window hc) _)
      _ = _ := by ring
  have h2 : ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ))) * ENNReal.ofReal ((2 : ℝ) ^ (b : ℝ)) ≤ 4 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
    have hjb : (b : ℝ) ≤ j + 2 := by
      rw [Cutoff.mem_window_iff] at ha hb
      exact_mod_cast (by omega : b ≤ j + 2)
    calc ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) + b)) ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 : ℝ)) :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      _ = 4 := by norm_num
  calc Cutoff.weight s j * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ))) *
        ENNReal.ofReal ((2 : ℝ) ^ (b : ℝ))
      = Cutoff.weight s j * (ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ))) *
          ENNReal.ofReal ((2 : ℝ) ^ (b : ℝ))) := by ring
    _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ |s|) ^ 3 * Cutoff.weight s c) * 4 := by gcongr
    _ = _ := by ring

/-- Weights on the tail: `2^{js} a_{j+d−2} = 2^{2s} 2^{−ds} (2^{ks} a_k)_{k = j+d−2}`. -/
theorem weight_mul_tailSeq (s : ℝ) (α : ℕ → ℝ≥0∞) (j d : ℕ) :
    Cutoff.weight s j * tailSeq α j d = ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) *
      (Cutoff.weight (-s) d * tailSeq (fun k => Cutoff.weight s k * α k) j d) := by
  simp only [tailSeq]
  split_ifs with h
  · have hw : Cutoff.weight s j = ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) *
        (Cutoff.weight (-s) d * Cutoff.weight s (j + d - 2)) := by
      simp only [Cutoff.weight]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, Nat.cast_sub h]
      congr 2
      push_cast
      ring
    rw [hw]; ring
  · simp

/-- `∑_d 2^{−ds} = ‖(2^{−ds})_d‖_{ℓ¹}`. -/
theorem tsum_weight_neg (s : ℝ) : ∑' d, Cutoff.weight (-s) d = Cutoff.geomConst s 1 := by
  rw [Cutoff.geomConst, eLpNorm_count_eq _ one_ne_zero ENNReal.one_ne_top]
  simp

end Sum

end Commutator

namespace Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (χ : Cutoff V) {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Commutator estimate.** -/
theorem exists_commutator_le (hs : 0 < s) (hp : p ≠ ⊤) (hq : 1 ≤ q) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (e : V) {f g : V → ℂ}, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      ∀ (hf : MemLp f p volume), MemLp f ⊤ volume → MemLp (fun x => fderiv ℝ f x) ⊤ volume →
      ∀ (hg : MemLp g p volume), MemLp g ⊤ volume → MemLp (fun x => fderiv ℝ g x) p volume →
      MemLp (fun x => fderiv ℝ g x) ⊤ volume →
      eLpNorm (fun j : ℕ => weight s j *
          eLpNorm (fun x => χ.blockFn j (fun y => f y * fderiv ℝ g y e) x -
            f x * χ.blockFn j (fun y => fderiv ℝ g y e) x) p volume) q Measure.count ≤
        C * ‖e‖ₑ * (eLpNorm (fun x => fderiv ℝ f x) ⊤ volume * χ.besovNorm s p q (ofFun p hg) +
          χ.besovNorm s p q (ofFun p hf) * eLpNorm (fun x => fderiv ℝ g x) ⊤ volume) := by
  obtain ⟨Cc, hCc, hcomm⟩ := χ.exists_commutator_blockFn_le (r := p)
  obtain ⟨Cd, hCd, hder⟩ := χ.exists_fderiv_blockFn_le (r := p)
  have hB : χ.blockConst ≠ ⊤ := χ.blockConst_ne_top
  set B := χ.blockConst with hBdef
  set w := ENNReal.ofReal ((2 : ℝ) ^ |s|) with hwdef
  set K₁ := Cc * Cd * (4 * w ^ 3) * 27 with hK₁
  set K₂ := B * (1 + 5 * B) * ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) * geomConst s 1 with hK₂
  have hgeom := geomConst_ne_top hs 1
  refine ⟨K₁ + K₂, by finiteness, ?_⟩
  intro e f g hfC hgC hf hfi hdf hg hgi hdgp hdgi
  set G : V → ℂ := fun y => fderiv ℝ g y e with hGdef
  set Lf := eLpNorm (fun x => fderiv ℝ f x) ⊤ volume with hLfdef
  set Lg := eLpNorm (fun x => fderiv ℝ g x) ⊤ volume with hLgdef
  have hGp : MemLp G p volume := (ContinuousLinearMap.apply ℝ ℂ e).comp_memLp' hdgp
  have hGi : MemLp G ⊤ volume := (ContinuousLinearMap.apply ℝ ℂ e).comp_memLp' hdgi
  have hGinf : eLpNorm G ⊤ volume ≤ ‖e‖ₑ * Lg := by
    have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (p := ⊤) (μ := volume) (f := G)
      (g := fun x => fderiv ℝ g x) (c := ‖e‖₊) hGi.aestronglyMeasurable (ae_of_all _ fun x => by
        calc ‖G x‖ ≤ ‖fderiv ℝ g x‖ * ‖e‖ := (fderiv ℝ g x).le_opNorm e
          _ = ‖e‖₊ * ‖fderiv ℝ g x‖ := by rw [coe_nnnorm, mul_comm])
    exact h.trans_eq (by rw [ENNReal.smul_def, smul_eq_mul, enorm_eq_nnnorm])
  have hpt : ∀ x, ‖fderiv ℝ f x‖ ≤ Lf.toReal := fun x => by
    have h := Commutator.enorm_le_eLpNorm_top_of_continuous (hfC.continuous_fderiv one_ne_zero) x
    have h' := ENNReal.toReal_mono hdf.eLpNorm_ne_top h
    rwa [toReal_enorm] at h'
  have hfd : Differentiable ℝ f := hfC.differentiable one_ne_zero
  set α : ℕ → ℝ≥0∞ := fun k => eLpNorm (χ.blockFn k f) p volume with hαdef
  set β : ℕ → ℝ≥0∞ := fun k => eLpNorm (χ.blockFn k g) p volume with hβdef
  set Af : ℕ → ℝ≥0∞ := fun k => weight s k * α k with hAfdef
  set Bg : ℕ → ℝ≥0∞ := fun k => weight s k * β k with hBgdef
  have hbf : χ.besovNorm s p q (ofFun p hf) = eLpNorm Af q Measure.count := by
    rw [besovNorm]; congr 1; funext k
    simp only [besovSeq, χ.distLpNorm_blockOp_ofFun k hf, Af, α]
  have hbg : χ.besovNorm s p q (ofFun p hg) = eLpNorm Bg q Measure.count := by
    rw [besovNorm]; congr 1; funext k
    simp only [besovSeq, χ.distLpNorm_blockOp_ofFun k hg, Bg, β]
  rw [hbf, hbg]
  -- the derivative blocks
  have hblkG : ∀ b, eLpNorm (χ.blockFn b G) p volume ≤
      Cd * ENNReal.ofReal ((2 : ℝ) ^ (b : ℝ)) * ‖e‖ₑ * ∑ c ∈ window b, β c := by
    intro b
    rw [χ.blockFn_fderiv b e hgC hg hGp]
    exact (hder b e hg).2
  -- the bound at frequency `2^j`
  set k₁ := Cc * Cd * (4 * w ^ 3) * ‖e‖ₑ * Lf with hk₁
  set k₂ := B * (1 + 5 * B) * ‖e‖ₑ * Lg * ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) with hk₂
  have hj : ∀ j, weight s j * eLpNorm (fun x => χ.blockFn j (fun y => f y * G y) x -
      f x * χ.blockFn j G x) p volume ≤
        k₁ * ∑ a ∈ window j, ∑ b ∈ window a, ∑ c ∈ window b, Bg c +
          k₂ * ∑' d, weight (-s) d * Commutator.tailSeq Af j d := by
    intro j
    have hcore := Commutator.eLpNorm_commutator_le_near χ hp j hfi hf hGp hGi
    have hT1 := hcomm j hfd hfi hpt (Commutator.memLp_nearPart χ j hGp)
    rw [ENNReal.ofReal_toReal hdf.eLpNorm_ne_top] at hT1
    have hH := Commutator.eLpNorm_nearPart_le_window χ j hGp
    have htail := Commutator.eLpNorm_sub_lowPart_le χ hp j hf
    have hfirst : weight s j * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ))) *
        eLpNorm (χ.nearPart j G) p volume ≤
          Cd * (4 * w ^ 3) * ‖e‖ₑ * ∑ a ∈ window j, ∑ b ∈ window a, ∑ c ∈ window b, Bg c := by
      calc _ ≤ weight s j * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ))) *
            ∑ a ∈ window j, ∑ b ∈ window a,
              Cd * ENNReal.ofReal ((2 : ℝ) ^ (b : ℝ)) * ‖e‖ₑ * ∑ c ∈ window b, β c := by
            gcongr
            exact hH.trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hblkG b)
        _ = ∑ a ∈ window j, ∑ b ∈ window a, ∑ c ∈ window b, Cd * ‖e‖ₑ *
              ((weight s j * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ))) *
                ENNReal.ofReal ((2 : ℝ) ^ (b : ℝ))) * β c) := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => by ring
        _ ≤ ∑ a ∈ window j, ∑ b ∈ window a, ∑ c ∈ window b, Cd * ‖e‖ₑ *
              ((4 * w ^ 3 * weight s c) * β c) := by
            refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
              Finset.sum_le_sum fun c hc => ?_
            have := Commutator.weight_mul_le_of_window (s := s) ha hb hc
            gcongr
        _ = _ := by
            simp only [Finset.mul_sum, Bg]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => by ring
    have hsecond : weight s j * ∑' d, Commutator.tailSeq α j d =
        ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) * ∑' d, weight (-s) d * Commutator.tailSeq Af j d := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun d => Commutator.weight_mul_tailSeq s α j d
    calc _ ≤ weight s j * (Cc * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ))) * Lf *
            eLpNorm (χ.nearPart j G) p volume +
          B * (∑' d, Commutator.tailSeq α j d) * ((1 + 5 * B) * (‖e‖ₑ * Lg))) := by
          gcongr
          exact hcore.trans (add_le_add hT1 (by gcongr))
      _ = Cc * Lf * (weight s j * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ))) *
            eLpNorm (χ.nearPart j G) p volume) +
          B * (1 + 5 * B) * ‖e‖ₑ * Lg * (weight s j * ∑' d, Commutator.tailSeq α j d) := by
          ring
      _ ≤ Cc * Lf * (Cd * (4 * w ^ 3) * ‖e‖ₑ *
            ∑ a ∈ window j, ∑ b ∈ window a, ∑ c ∈ window b, Bg c) +
          B * (1 + 5 * B) * ‖e‖ₑ * Lg * (ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) *
            ∑' d, weight (-s) d * Commutator.tailSeq Af j d) := by
          rw [hsecond]; gcongr
      _ = _ := by ring
  -- summing in `ℓ^q`
  have htailq : eLpNorm (fun j => ∑' d, weight (-s) d * Commutator.tailSeq Af j d) q
      Measure.count ≤ geomConst s 1 * eLpNorm Af q Measure.count := by
    calc _ ≤ ∑' d, eLpNorm (fun j => weight (-s) d * Commutator.tailSeq Af j d) q
          Measure.count := Commutator.eLpNorm_count_tsum_le _ hq
      _ = ∑' d, weight (-s) d * eLpNorm (fun j => Commutator.tailSeq Af j d) q Measure.count :=
          tsum_congr fun d => eLpNorm_count_const_mul _ _
      _ ≤ ∑' d, weight (-s) d * eLpNorm Af q Measure.count :=
          ENNReal.tsum_le_tsum fun d => by
            gcongr; exact Commutator.eLpNorm_count_tailSeq_le Af d
      _ = _ := by rw [ENNReal.tsum_mul_right, Commutator.tsum_weight_neg]
  calc _ ≤ eLpNorm ((fun j => k₁ * ∑ a ∈ window j, ∑ b ∈ window a, ∑ c ∈ window b, Bg c) +
          fun j => k₂ * ∑' d, weight (-s) d * Commutator.tailSeq Af j d) q Measure.count :=
        eLpNorm_mono_eNorm (Measurable.of_discrete.aestronglyMeasurable)
          fun j => by simpa using hj j
    _ ≤ eLpNorm (fun j => k₁ * ∑ a ∈ window j, ∑ b ∈ window a, ∑ c ∈ window b, Bg c) q
          Measure.count +
        eLpNorm (fun j => k₂ * ∑' d, weight (-s) d * Commutator.tailSeq Af j d) q
          Measure.count := eLpNorm_add_le hq
    _ ≤ k₁ * (27 * eLpNorm Bg q Measure.count) +
        k₂ * (geomConst s 1 * eLpNorm Af q Measure.count) := by
        rw [eLpNorm_count_const_mul, eLpNorm_count_const_mul]
        gcongr
        exact Commutator.eLpNorm_count_window3_le Bg hq
    _ = K₁ * ‖e‖ₑ * (Lf * eLpNorm Bg q Measure.count) +
        K₂ * ‖e‖ₑ * (eLpNorm Af q Measure.count * Lg) := by ring
    _ ≤ (K₁ + K₂) * ‖e‖ₑ * (Lf * eLpNorm Bg q Measure.count) +
        (K₁ + K₂) * ‖e‖ₑ * (eLpNorm Af q Measure.count * Lg) := by
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = _ := by ring

end Cutoff

end Besov

end
