import PDEResLib.KineticTheory.Implosion.Spaces.ProfileBounds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Cutoff density (DOCSTRING PLACEHOLDER)
-/

open MeasureTheory Real Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace Laplacian

noncomputable section

namespace KineticTheory.Implosion.CutoffDensity

open PDEResLib (bracket bracket_pos continuous_bracket continuous_bracket_rpow one_le_bracket)
open KineticTheory.Implosion.Background.SpAux (SymbFam cutoff_deriv)
open KineticTheory.Implosion.Background.LapAux (contDiff_laplacian lapIter_succ contDiff_lapIter
  norm_iteratedFDeriv_laplacian_le norm_iteratedFDeriv_lapIter_le norm_lapIter_le)

/-! ### 1. Dominated convergence with integrands vanishing on large balls -/

section Tail

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E}

/-- `{x : E | R ≤ ‖x‖}` is measurable. -/
theorem measurableSet_tail (R : ℝ) : MeasurableSet {x : E | R ≤ ‖x‖} :=
  (isClosed_le continuous_const continuous_norm).measurableSet

/-- **Tails of a finite integral vanish**: `∫_{|x| ≥ R} H → 0` (no measurability of `H`). -/
theorem tendsto_setLIntegral_tail {H : E → ℝ≥0∞} (hH : ∫⁻ x, H x ∂μ ≠ ⊤) :
    Tendsto (fun R : ℝ => ∫⁻ x in {x | R ≤ ‖x‖}, H x ∂μ) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := μ.withDensity H)
    (s := fun R : ℝ => {x : E | R ≤ ‖x‖}) (fun R => (measurableSet_tail R).nullMeasurableSet)
    (fun R R' h x hx => le_trans h hx) ⟨0, by
      rw [withDensity_apply _ (measurableSet_tail 0)]
      exact ne_top_of_le_ne_top hH (setLIntegral_le_lintegral _ _)⟩
  have hI : (⋂ R : ℝ, {x : E | R ≤ ‖x‖}) = ∅ := by
    ext x
    simp only [mem_iInter, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact ⟨‖x‖ + 1, by linarith⟩
  rw [hI, measure_empty] at h
  refine h.congr fun R => ?_
  simp [withDensity_apply _ (measurableSet_tail R)]

/-- **Dominated convergence for integrands vanishing on `{|x| < R}`** (`ℝ≥0∞`-valued, no
measurability needed): `F_R ≤ H`, `∫ H < ∞`, `F_R = 0` on `{|x| < R}` give `∫ F_R → 0`. -/
theorem tendsto_lintegral_of_vanish {F : ℝ → E → ℝ≥0∞} {H : E → ℝ≥0∞}
    (hH : ∫⁻ x, H x ∂μ ≠ ⊤) (hle : ∀ᶠ R in atTop, ∀ x, F R x ≤ H x)
    (h0 : ∀ᶠ R in atTop, ∀ x, ‖x‖ < R → F R x = 0) :
    Tendsto (fun R => ∫⁻ x, F R x ∂μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_setLIntegral_tail hH) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hle, h0] with R h1 h2
  calc ∫⁻ x, F R x ∂μ ≤ ∫⁻ x, {x | R ≤ ‖x‖}.indicator H x ∂μ := lintegral_mono fun x => by
        by_cases hx : R ≤ ‖x‖
        · rw [indicator_of_mem (s := {x | R ≤ ‖x‖}) hx]; exact h1 x
        · rw [h2 x (not_le.1 hx)]; exact zero_le
    _ = _ := lintegral_indicator (measurableSet_tail R) H

/-- **Dominated convergence for integrands vanishing on `{|x| < R}`** (real-valued, no
measurability needed): `|F_R| ≤ G`, `∫ G < ∞`, `F_R = 0` on `{|x| < R}` give `∫ F_R → 0`. -/
theorem tendsto_integral_of_vanish {F : ℝ → E → ℝ} {G : E → ℝ}
    (hG : ∫⁻ x, ENNReal.ofReal (G x) ∂μ ≠ ⊤) (hle : ∀ᶠ R in atTop, ∀ x, |F R x| ≤ G x)
    (h0 : ∀ᶠ R in atTop, ∀ x, ‖x‖ < R → F R x = 0) :
    Tendsto (fun R => ∫ x, F R x ∂μ) atTop (𝓝 0) := by
  have hL : Tendsto (fun R => ∫⁻ x, ENNReal.ofReal ‖F R x‖ ∂μ) atTop (𝓝 0) :=
    tendsto_lintegral_of_vanish hG
      (hle.mono fun R h x => ENNReal.ofReal_le_ofReal ((Real.norm_eq_abs _).trans_le (h x)))
      (h0.mono fun R h x hx => by rw [h x hx, norm_zero, ENNReal.ofReal_zero])
  have hT := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL
  rw [ENNReal.toReal_zero] at hT
  exact squeeze_zero_norm (fun R => norm_integral_le_lintegral_norm _) hT

omit [NormedAddCommGroup E] [OpensMeasurableSpace E] in
/-- **Dominated convergence with eventually-equal integrands**: `|F_R| ≤ G ∈ L¹` and, for every
`x`, `F_R(x) = F₀(x)` for `R` large, give `∫ F_R → ∫ F₀`. -/
theorem tendsto_integral_of_eventuallyEq {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → E → ℝ} {F₀ G : E → ℝ} (hG : Integrable G μ)
    (hm : ∀ᶠ R in l, AEStronglyMeasurable (F R) μ) (hle : ∀ᶠ R in l, ∀ x, |F R x| ≤ G x)
    (heq : ∀ x, ∀ᶠ R in l, F R x = F₀ x) :
    Tendsto (fun R => ∫ x, F R x ∂μ) l (𝓝 (∫ x, F₀ x ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence G hm
    (hle.mono fun _ h => Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (h x)) hG
    (Eventually.of_forall fun x => tendsto_const_nhds.congr' ((heq x).mono fun _ h => h.symm))

end Tail

/-! ### 2. Cutoffs -/

/-- A **cutoff profile** on `ℝ^d`: smooth, `0 ≤ χ ≤ 1`, `χ = 1` on the closed unit ball, `χ = 0`
off the open ball of radius `2`. -/
structure XCutoff (d : ℕ) where
  /-- The profile. -/
  χ : Vel d → ℝ
  /-- `χ` is smooth. -/
  contDiff : ContDiff ℝ ∞ χ
  /-- For every `x`, `χ x` is nonnegative. -/
  nonneg : ∀ x, 0 ≤ χ x
  /-- For every `x`, `χ x` is bounded above by `1`. -/
  le_one : ∀ x, χ x ≤ 1
  /-- For every `x`, if the norm of `x` is bounded above by `1`, then `χ x` equals one. -/
  eq_one : ∀ x, ‖x‖ ≤ 1 → χ x = 1
  /-- For every `x`, if `2` is bounded above by the norm of `x`, then `χ x` vanishes. -/
  eq_zero : ∀ x, 2 ≤ ‖x‖ → χ x = 0

/-- The standard cutoff (a `ContDiffBump` with radii `1, 2`, as in `Landau/CoercivityDensity`). -/
def XCutoff.std (d : ℕ) : XCutoff d where
  χ := (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : Vel d))
  contDiff := ContDiffBump.contDiff _
  nonneg _ := ContDiffBump.nonneg _
  le_one _ := ContDiffBump.le_one _
  eq_one x hx := ContDiffBump.one_of_mem_closedBall _ (by simpa using hx)
  eq_zero x hx := ContDiffBump.zero_of_le_dist _ (by simpa using hx)

/-- A distinguished element on `XCutoff d`. -/
instance (d : ℕ) : Inhabited (XCutoff d) := ⟨XCutoff.std d⟩

namespace XCutoff

variable {d : ℕ} (c : XCutoff d)

/-- The rescaled cutoff `χ_R(x) = χ(x/R)`. -/
def cut (R : ℝ) (x : Vel d) : ℝ := c.χ (R⁻¹ • x)

/-- `c.cut R` is smooth. -/
theorem contDiff_cut (R : ℝ) : ContDiff ℝ ∞ (c.cut R) :=
  c.contDiff.comp (contDiff_const_smul _)

/-- `c.cut R x` is nonnegative. -/
theorem cut_nonneg (R : ℝ) (x : Vel d) : 0 ≤ c.cut R x := c.nonneg _

/-- `c.cut R x` is bounded above by `1`. -/
theorem cut_le_one (R : ℝ) (x : Vel d) : c.cut R x ≤ 1 := c.le_one _

/-- The absolute value of `c.cut R x - 1` is bounded above by `1`. -/
theorem abs_cut_sub_one_le (R : ℝ) (x : Vel d) : |c.cut R x - 1| ≤ 1 :=
  abs_le.2 ⟨by linarith [c.cut_nonneg R x], by linarith [c.cut_le_one R x]⟩

/-- If `0 < R` and `‖x‖ ≤ R`, then `c.cut R x` equals one. -/
theorem cut_eq_one {R : ℝ} (hR : 0 < R) {x : Vel d} (hx : ‖x‖ ≤ R) : c.cut R x = 1 := by
  refine c.eq_one _ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
  exact hx

/-- If `0 < R` and `2 * R ≤ ‖x‖`, then `c.cut R x` vanishes. -/
theorem cut_eq_zero {R : ℝ} (hR : 0 < R) {x : Vel d} (hx : 2 * R ≤ ‖x‖) : c.cut R x = 0 := by
  refine c.eq_zero _ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, le_inv_mul_iff₀ hR]
  linarith

/-- If `0 < R`, then `c.cut R` has compact support. -/
theorem hasCompactSupport_cut {R : ℝ} (hR : 0 < R) : HasCompactSupport (c.cut R) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Vel d) (2 * R)) fun x hx => by
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact c.cut_eq_zero hR hx.le

/-- `χ_R = 1` near every `x` with `|x| < R`. -/
theorem cut_eventuallyEq_one {R : ℝ} {x : Vel d} (hx : ‖x‖ < R) :
    c.cut R =ᶠ[𝓝 x] fun _ => 1 := by
  have hR : 0 < R := (norm_nonneg x).trans_lt hx
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
  exact c.cut_eq_one hR (le_of_lt hy)

/-- `χ` is locally constant off the annulus `1 ≤ |y| ≤ 2`. -/
theorem locConst (y : Vel d) (hy : ‖y‖ < 1 ∨ 2 < ‖y‖) : ∃ a, c.χ =ᶠ[𝓝 y] fun _ => a := by
  rcases hy with hy | hy
  · refine ⟨1, ?_⟩
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
    exact c.eq_one z (le_of_lt hz)
  · refine ⟨0, ?_⟩
    filter_upwards [(isOpen_lt (continuous_const (y := (2 : ℝ))) continuous_norm).mem_nhds hy] with z hz
    exact c.eq_zero z (le_of_lt hz)

end XCutoff

/-! ### 3. Cutoffs are symbols of order `0`, uniformly in `R ≥ 1` (`d = 3`) -/

namespace XCutoff

variable (c : XCutoff 3)

/-- Dilations of a fixed smooth compact cutoff by radii at least one form a uniformly bounded
symbol family of order one. -/
theorem symbFam_aux (ψ : Vel 3 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hloc : ∀ y : Vel 3, (‖y‖ < 1 ∨ 2 < ‖y‖) → ∃ a, ψ =ᶠ[𝓝 y] fun _ => a)
    (h0 : ∀ y, |ψ y| ≤ 1) :
    SymbFam (fun R : ℝ => 1 ≤ R) (fun R X => ψ (R⁻¹ • X)) (fun _ _ => 1) := by
  refine ⟨fun R _ => hψ.comp (contDiff_const_smul _), fun k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, fun R _ X => by simpa using h0 _⟩
  · obtain ⟨M, -, hM⟩ := cutoff_deriv ψ hψ hloc hk.ne'
    exact ⟨M, fun R hR X => by simpa using (hM R hR X).1⟩

/-- **`χ_R` is a symbol of order `0`**: `|Dᵏχ_R| ≤ A_k ⟨X⟩^{−k}`, uniformly in `R ≥ 1`. -/
theorem symbFam_cut : SymbFam (fun R : ℝ => 1 ≤ R) c.cut (fun _ _ => 1) :=
  symbFam_aux c.χ c.contDiff c.locConst fun y =>
    abs_le.2 ⟨by linarith [c.nonneg y], c.le_one y⟩

/-- **`χ_R − 1` is a symbol of order `0`**, uniformly in `R ≥ 1`. -/
theorem symbFam_cut_sub_one :
    SymbFam (fun R : ℝ => 1 ≤ R) (fun R X => c.cut R X - 1) (fun _ _ => 1) :=
  symbFam_aux (fun y => c.χ y - 1) (c.contDiff.sub contDiff_const)
    (fun y hy => by
      obtain ⟨a, h⟩ := c.locConst y hy
      exact ⟨a - 1, h.mono fun z hz => by simp [hz]⟩)
    fun y => abs_le.2 ⟨by linarith [c.nonneg y], by linarith [c.le_one y]⟩

end XCutoff

/-! ### 4. Weighted jets and symbol-class coefficients -/

section Jets

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The **weighted jet** `Σ_{i ≤ N} ⟨X⟩ⁱ |∇ⁱ g(X)|` (part B's `jet`, for any target space). -/
def wjet (N : ℕ) (g : Vel 3 → F) (X : Vel 3) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), bracket X ^ i * ‖iteratedFDeriv ℝ i g X‖

/-- `wjet N g X` is nonnegative. -/
theorem wjet_nonneg (N : ℕ) (g : Vel 3 → F) (X : Vel 3) : 0 ≤ wjet N g X :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (bracket_pos X).le _)
    (norm_nonneg _)

/-- If `i ≤ N`, then `bracket X ^ i * ‖iteratedFDeriv ℝ i g X‖` is bounded above by `wjet N g X`.
-/
theorem le_wjet {i N : ℕ} (hi : i ≤ N) (g : Vel 3 → F) (X : Vel 3) :
    bracket X ^ i * ‖iteratedFDeriv ℝ i g X‖ ≤ wjet N g X :=
  Finset.single_le_sum (f := fun i => bracket X ^ i * ‖iteratedFDeriv ℝ i g X‖)
    (fun _ _ => mul_nonneg (pow_nonneg (bracket_pos X).le _) (norm_nonneg _))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

/-- If `N ≤ M`, then `wjet N g X` is bounded above by `wjet M g X`. -/
theorem wjet_mono {N M : ℕ} (h : N ≤ M) (g : Vel 3 → F) (X : Vel 3) :
    wjet N g X ≤ wjet M g X :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun i _ _ => mul_nonneg (pow_nonneg (bracket_pos X).le _) (norm_nonneg _)

/-- The norm of `g X` is bounded above by `wjet N g X`. -/
theorem norm_le_wjet (N : ℕ) (g : Vel 3 → F) (X : Vel 3) : ‖g X‖ ≤ wjet N g X := by
  simpa using le_wjet (Nat.zero_le N) g X

/-- The jet only sees the germ: it vanishes where `g` vanishes near `X`. -/
theorem wjet_eq_zero {g : Vel 3 → F} {X : Vel 3} (h : g =ᶠ[𝓝 X] 0) (N : ℕ) : wjet N g X = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(h.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds]
  simp

/-- If `g` is smooth, then `wjet N g` is continuous. -/
theorem continuous_wjet {g : Vel 3 → F} (hg : ContDiff ℝ ∞ g) (N : ℕ) : Continuous (wjet N g) :=
  continuous_finsetSum _ fun i _ => (continuous_bracket.pow i).mul
    (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm

/-- If `f` is smooth and `g` is smooth, then `wjet N (f + g) X` is bounded above by `wjet N f X +
wjet N g X`. -/
theorem wjet_add_le {f g : Vel 3 → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (N : ℕ)
    (X : Vel 3) : wjet N (f + g) X ≤ wjet N f X + wjet N g X := by
  unfold wjet
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.contDiffAt.of_le (by exact_mod_cast le_top)), ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (bracket_pos X).le _)

/-- `wjet N (-g) X` equals `wjet N g X`. -/
theorem wjet_neg (g : Vel 3 → F) (N : ℕ) (X : Vel 3) : wjet N (-g) X = wjet N g X := by
  unfold wjet
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_neg_apply, norm_neg]

/-- If `f` is smooth and `g` is smooth, then `wjet N (f - g) X` is bounded above by `wjet N f X +
wjet N g X`. -/
theorem wjet_sub_le {f g : Vel 3 → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (N : ℕ)
    (X : Vel 3) : wjet N (f - g) X ≤ wjet N f X + wjet N g X := by
  rw [sub_eq_add_neg, ← wjet_neg g N X]
  exact wjet_add_le hf hg.neg N X

/-- `⟨X⟩ · jet_N(∇g) ≤ jet_{N+1}(g)`. -/
theorem bracket_mul_wjet_fderiv_le (g : Vel 3 → F) (N : ℕ) (X : Vel 3) :
    bracket X * wjet N (fderiv ℝ g) X ≤ wjet (N + 1) g X := by
  unfold wjet
  rw [Finset.mul_sum, Finset.sum_range_succ' _ (N + 1)]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ => le_of_eq ?_) (by positivity)
  rw [norm_iteratedFDeriv_fderiv, pow_succ]; ring

/-- **Vector-valued symbol families**: `|Dᵏ a_j(X)| ≤ A_k m_j(X) ⟨X⟩^{−k}` uniformly over `j ∈ P`
(the vector-valued version of `SpAux.SymbFam`, to which it reduces for `F = ℝ`). -/
def SymbFamV {ι : Type*} (P : ι → Prop) (a : ι → Vel 3 → F) (m : ι → Vel 3 → ℝ) : Prop :=
  (∀ j, P j → ContDiff ℝ ∞ (a j)) ∧ ∀ k : ℕ, ∃ A : ℝ, ∀ j, P j → ∀ X,
    ‖iteratedFDeriv ℝ k (a j) X‖ ≤ A * m j X * (bracket X)⁻¹ ^ k

/-- The spatial symbol family bounds give the corresponding velocity-independent phase symbol
family. -/
theorem _root_.KineticTheory.Implosion.Background.SpAux.SymbFam.toV {ι : Type*} {P : ι → Prop}
    {a m : ι → Vel 3 → ℝ} (h : SymbFam P a m) : SymbFamV P a m := h

/-- **Leibniz bound for the weighted jet of a bilinear expression** `B(a_j, g)` with a symbol
family `a_j` of order `m_j`: `jet_N(B(a_j, g)) ≤ C m_j jet_N(g)`, `C` uniform in `j`. -/
theorem wjet_bil_le (Bl : F →L[ℝ] G →L[ℝ] H) {ι : Type*} {P : ι → Prop} {a : ι → Vel 3 → F}
    {m : ι → Vel 3 → ℝ} (ha : SymbFamV P a m) (hm : ∀ j X, 0 ≤ m j X) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, P j → ∀ g : Vel 3 → G, ContDiff ℝ ∞ g → ∀ X,
      wjet N (fun Y => Bl (a j Y) (g Y)) X ≤ C * m j X * wjet N g X := by
  choose A hA using ha.2
  set A' := ∑ i ∈ Finset.range (N + 1), |A i|
  have hA' : 0 ≤ A' := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨‖Bl‖ * ((N + 1) * (2 ^ N * A')), by positivity, fun j hj g hg X => ?_⟩
  have hJ := bracket_pos X
  set W := wjet N g X
  have hW : 0 ≤ W := wjet_nonneg N g X
  have hn : ∀ n ∈ Finset.range (N + 1), bracket X ^ n *
      ‖iteratedFDeriv ℝ n (fun Y => Bl (a j Y) (g Y)) X‖ ≤ ‖Bl‖ * (2 ^ N * A') * m j X * W := by
    intro n hn
    have hnN : n ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    have hL := Bl.norm_iteratedFDeriv_le_of_bilinear (ha.1 j hj) hg X
      (n := n) (by exact_mod_cast le_top)
    have hterm : ∀ i ∈ Finset.range (n + 1), bracket X ^ n * ((n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (a j) X‖ * ‖iteratedFDeriv ℝ (n - i) g X‖) ≤
        (n.choose i : ℝ) * (A' * m j X * W) := by
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have h1 : ‖iteratedFDeriv ℝ i (a j) X‖ ≤ |A i| * m j X * (bracket X)⁻¹ ^ i :=
        (hA i j hj X).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) (hm j X))
          (pow_nonneg (inv_nonneg.2 hJ.le) _))
      have h2 : bracket X ^ (n - i) * ‖iteratedFDeriv ℝ (n - i) g X‖ ≤ W :=
        le_wjet (by omega) g X
      have h3 : |A i| ≤ A' := Finset.single_le_sum (f := fun i => |A i|)
        (fun i _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
      have e : bracket X ^ n = bracket X ^ i * bracket X ^ (n - i) :=
          by rw [← pow_add]; congr 1; omega
      have e2 : bracket X ^ i * (bracket X)⁻¹ ^ i = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hJ.ne', one_pow]
      calc bracket X ^ n * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (a j) X‖ *
            ‖iteratedFDeriv ℝ (n - i) g X‖)
          ≤ bracket X ^ n * ((n.choose i : ℝ) * (|A i| * m j X * (bracket X)⁻¹ ^ i) *
            ‖iteratedFDeriv ℝ (n - i) g X‖) := by gcongr
        _ = (n.choose i : ℝ) * (|A i| * m j X) * (bracket X ^ i * (bracket X)⁻¹ ^ i) *
            (bracket X ^ (n - i) * ‖iteratedFDeriv ℝ (n - i) g X‖) := by rw [e]; ring
        _ ≤ (n.choose i : ℝ) * (A' * m j X) * 1 * W := by
            rw [e2, mul_one, mul_one]
            have h4 := hm j X
            exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 h4)
              (Nat.cast_nonneg _)) h2 (by positivity) (by positivity)
        _ = _ := by ring
    calc bracket X ^ n * ‖iteratedFDeriv ℝ n (fun Y => Bl (a j Y) (g Y)) X‖
        ≤ bracket X ^ n * (‖Bl‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (a j) X‖ * ‖iteratedFDeriv ℝ (n - i) g X‖) :=
          mul_le_mul_of_nonneg_left hL (pow_nonneg hJ.le _)
      _ = ‖Bl‖ * ∑ i ∈ Finset.range (n + 1), bracket X ^ n * ((n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (a j) X‖ * ‖iteratedFDeriv ℝ (n - i) g X‖) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ‖Bl‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A' * m j X * W) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (norm_nonneg Bl)
      _ = ‖Bl‖ * (2 ^ n * A') * m j X * W := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
      _ ≤ ‖Bl‖ * (2 ^ N * A') * m j X * W :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hnN) hA')
            (norm_nonneg Bl)) (hm j X)) hW
  calc wjet N (fun Y => Bl (a j Y) (g Y)) X
      ≤ ∑ _n ∈ Finset.range (N + 1), ‖Bl‖ * (2 ^ N * A') * m j X * W := Finset.sum_le_sum hn
    _ = ‖Bl‖ * ((N + 1) * (2 ^ N * A')) * m j X * W := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- The first-order operator `T g = A(∇g) + B g` with variable coefficients
`A(X) : L(ℝ³, F) → G`, `B(X) : F → G`. -/
def firstOrder (A : Vel 3 → (Vel 3 →L[ℝ] F) →L[ℝ] G) (B : Vel 3 → F →L[ℝ] G) (g : Vel 3 → F) :
    Vel 3 → G :=
  fun X => A X (fderiv ℝ g X) + B X (g X)

/-- Assume `A` is smooth, `B` is smooth, and `g` is smooth. Then `firstOrder A B g` is smooth. -/
theorem contDiff_firstOrder {A : Vel 3 → (Vel 3 →L[ℝ] F) →L[ℝ] G} {B : Vel 3 → F →L[ℝ] G}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) {g : Vel 3 → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (firstOrder A B g) :=
  (hA.clm_apply (hg.fderiv_right (m := ∞) le_rfl)).add (hB.clm_apply hg)

/-- `firstOrder A B g` agrees with `firstOrder A B g'` eventually along `𝓝 X`. -/
theorem firstOrder_congr (A : Vel 3 → (Vel 3 →L[ℝ] F) →L[ℝ] G) (B : Vel 3 → F →L[ℝ] G)
    {g g' : Vel 3 → F} {X : Vel 3} (h : g =ᶠ[𝓝 X] g') :
    firstOrder A B g =ᶠ[𝓝 X] firstOrder A B g' := by
  filter_upwards [h.fderiv (𝕜 := ℝ), h] with Y h1 h2
  simp only [firstOrder, h1, h2]

/-- **Weighted jets of first-order operators with symbol coefficients**: if `A_j` is a symbol of
order `1` (`|DᵏA_j| ≲ ⟨X⟩^{1−k}`) and `B_j` of order `0`, then
`jet_N(A_j ∇g + B_j g) ≤ C jet_{N+1}(g)`, `C` uniform in `j`. -/
theorem wjet_firstOrder_le {ι : Type*} {P : ι → Prop}
    {A : ι → Vel 3 → (Vel 3 →L[ℝ] F) →L[ℝ] G} {B : ι → Vel 3 → F →L[ℝ] G}
    (hA : SymbFamV P A (fun _ X => bracket X)) (hB : SymbFamV P B (fun _ _ => 1)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, P j → ∀ g : Vel 3 → F, ContDiff ℝ ∞ g → ∀ X,
      wjet N (firstOrder (A j) (B j) g) X ≤ C * wjet (N + 1) g X := by
  obtain ⟨C₁, hC₁, h₁⟩ := wjet_bil_le (ContinuousLinearMap.id ℝ ((Vel 3 →L[ℝ] F) →L[ℝ] G)) hA
    (fun _ X => (bracket_pos X).le) N
  obtain ⟨C₂, hC₂, h₂⟩ := wjet_bil_le (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) hB
    (fun _ _ => zero_le_one) N
  refine ⟨C₁ + C₂, by positivity, fun j hj g hg X => ?_⟩
  have hdg : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (m := ∞) le_rfl
  have hT1 : ContDiff ℝ ∞ (fun Y => A j Y (fderiv ℝ g Y)) := (hA.1 j hj).clm_apply hdg
  have hT2 : ContDiff ℝ ∞ (fun Y => B j Y (g Y)) := (hB.1 j hj).clm_apply hg
  have e : firstOrder (A j) (B j) g = (fun Y => A j Y (fderiv ℝ g Y)) + fun Y => B j Y (g Y) :=
    rfl
  rw [e]
  refine (wjet_add_le hT1 hT2 N X).trans ?_
  have i1 := h₁ j hj _ hdg X
  have i2 := h₂ j hj _ hg X
  simp only [ContinuousLinearMap.id_apply] at i1 i2
  have i3 := bracket_mul_wjet_fderiv_le g N X
  have i4 := wjet_mono (Nat.le_succ N) g X
  calc wjet N (fun Y => A j Y (fderiv ℝ g Y)) X + wjet N (fun Y => B j Y (g Y)) X
      ≤ C₁ * bracket X * wjet N (fderiv ℝ g) X + C₂ * 1 * wjet N g X := add_le_add i1 i2
    _ = C₁ * (bracket X * wjet N (fderiv ℝ g) X) + C₂ * wjet N g X := by ring
    _ ≤ C₁ * wjet (N + 1) g X + C₂ * wjet (N + 1) g X := by gcongr
    _ = _ := by ring

end Jets

/-! ### 5. The iterated Laplacian and the `Xⁿ_η` integrand -/

section Laplacian

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- If `‖L‖ ≤ 1` and `f` is smooth, then the norm of `iteratedFDeriv ℝ n (fun Y => L (f Y)) X` is
bounded above by the norm of `iteratedFDeriv ℝ n f X`. -/
theorem norm_iteratedFDeriv_clm_le_one (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1) {f : Vel 3 → F}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (X : Vel 3) :
    ‖iteratedFDeriv ℝ n (fun Y => L (f Y)) X‖ ≤ ‖iteratedFDeriv ℝ n f X‖ :=
  (L.norm_iteratedFDeriv_comp_left (f := f) hf.contDiffAt (by exact_mod_cast le_top)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL)

/-- If `f` is smooth and `‖e‖ ≤ 1`, then the norm of `fderiv ℝ (lapIter k f) X e` is bounded above
by `3 ^ k * ‖iteratedFDeriv ℝ (2 * k + 1) f X‖`. -/
theorem norm_fderiv_lapIter_apply_le {f : Vel 3 → F} (hf : ContDiff ℝ ∞ f) (k : ℕ) (X : Vel 3)
    {e : Vel 3} (he : ‖e‖ ≤ 1) :
    ‖fderiv ℝ (lapIter k f) X e‖ ≤ 3 ^ k * ‖iteratedFDeriv ℝ (2 * k + 1) f X‖ := by
  have h1 : ‖fderiv ℝ (lapIter k f) X e‖ ≤ ‖fderiv ℝ (lapIter k f) X‖ :=
    ((fderiv ℝ (lapIter k f) X).le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _) he)
  have h2 := norm_iteratedFDeriv_lapIter_le hf k 1 X
  rw [norm_iteratedFDeriv_one, show 1 + 2 * k = 2 * k + 1 by ring] at h2
  exact h1.trans h2

end Laplacian

section XnDens

/-- If `W` is smooth, then the norm of `iteratedFDeriv ℝ n (fun Y => (W Y).1) X` is bounded above
by the norm of `iteratedFDeriv ℝ n W X`. -/
theorem norm_iteratedFDeriv_fst_le {W : MacroField} (hW : ContDiff ℝ ∞ W) (n : ℕ) (X : Vel 3) :
    ‖iteratedFDeriv ℝ n (fun Y => (W Y).1) X‖ ≤ ‖iteratedFDeriv ℝ n W X‖ :=
  norm_iteratedFDeriv_clm_le_one (ContinuousLinearMap.fst ℝ (Vel 3) (ℝ × ℝ))
    (ContinuousLinearMap.norm_fst_le ..) hW n X

/-- If `W` is smooth, then the norm of `iteratedFDeriv ℝ n (fun Y => (W Y).2.1) X` is bounded
above by the norm of `iteratedFDeriv ℝ n W X`. -/
theorem norm_iteratedFDeriv_snd_fst_le {W : MacroField} (hW : ContDiff ℝ ∞ W) (n : ℕ)
    (X : Vel 3) : ‖iteratedFDeriv ℝ n (fun Y => (W Y).2.1) X‖ ≤ ‖iteratedFDeriv ℝ n W X‖ :=
  norm_iteratedFDeriv_clm_le_one ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ)))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      nlinarith [ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ, ContinuousLinearMap.norm_snd_le ℝ (Vel 3)
        (ℝ × ℝ), norm_nonneg (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ))])) hW n X

/-- If `W` is smooth, then the norm of `iteratedFDeriv ℝ n (fun Y => (W Y).2.2) X` is bounded
above by the norm of `iteratedFDeriv ℝ n W X`. -/
theorem norm_iteratedFDeriv_snd_snd_le {W : MacroField} (hW : ContDiff ℝ ∞ W) (n : ℕ)
    (X : Vel 3) : ‖iteratedFDeriv ℝ n (fun Y => (W Y).2.2) X‖ ≤ ‖iteratedFDeriv ℝ n W X‖ :=
  norm_iteratedFDeriv_clm_le_one ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ)))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      nlinarith [ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ, ContinuousLinearMap.norm_snd_le ℝ (Vel 3)
        (ℝ × ℝ), norm_nonneg (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ))])) hW n X

/-- `|Σ_g w_g ⟨T g_a, T g_b⟩| ≤ 4c² |DⁿW_a| |DⁿW_b|` when `|T f| ≤ c |Dⁿf|`. -/
theorem abs_macroPair_le {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {TU : (Vel 3 → Vel 3) → Vel 3 → Vel 3} {TS : (Vel 3 → ℝ) → Vel 3 → ℝ}
    (hU : ∀ f : Vel 3 → Vel 3, ContDiff ℝ ∞ f → ∀ X, ‖TU f X‖ ≤ c * ‖iteratedFDeriv ℝ n f X‖)
    (hS : ∀ f : Vel 3 → ℝ, ContDiff ℝ ∞ f → ∀ X, |TS f X| ≤ c * ‖iteratedFDeriv ℝ n f X‖)
    {Wa Wb : MacroField} (ha : ContDiff ℝ ∞ Wa) (hb : ContDiff ℝ ∞ Wb) (X : Vel 3) :
    |macroPair TU TS Wa Wb X| ≤
      4 * c ^ 2 * (‖iteratedFDeriv ℝ n Wa X‖ * ‖iteratedFDeriv ℝ n Wb X‖) := by
  have ha1 : ContDiff ℝ ∞ (fun Y => (Wa Y).1) := contDiff_fst.comp ha
  have hb1 : ContDiff ℝ ∞ (fun Y => (Wb Y).1) := contDiff_fst.comp hb
  have ha2 : ContDiff ℝ ∞ (fun Y => (Wa Y).2.1) := contDiff_fst.comp (contDiff_snd.comp ha)
  have hb2 : ContDiff ℝ ∞ (fun Y => (Wb Y).2.1) := contDiff_fst.comp (contDiff_snd.comp hb)
  have ha3 : ContDiff ℝ ∞ (fun Y => (Wa Y).2.2) := contDiff_snd.comp (contDiff_snd.comp ha)
  have hb3 : ContDiff ℝ ∞ (fun Y => (Wb Y).2.2) := contDiff_snd.comp (contDiff_snd.comp hb)
  set A := ‖iteratedFDeriv ℝ n Wa X‖
  set B := ‖iteratedFDeriv ℝ n Wb X‖
  have u1 : ‖TU _ X‖ ≤ c * A :=
    (hU _ ha1 X).trans (by gcongr; exact norm_iteratedFDeriv_fst_le ha n X)
  have u2 : ‖TU _ X‖ ≤ c * B :=
    (hU _ hb1 X).trans (by gcongr; exact norm_iteratedFDeriv_fst_le hb n X)
  have s1 : |TS _ X| ≤ c * A :=
    (hS _ ha2 X).trans (by gcongr; exact norm_iteratedFDeriv_snd_fst_le ha n X)
  have s2 : |TS _ X| ≤ c * B :=
    (hS _ hb2 X).trans (by gcongr; exact norm_iteratedFDeriv_snd_fst_le hb n X)
  have t1 : |TS _ X| ≤ c * A :=
    (hS _ ha3 X).trans (by gcongr; exact norm_iteratedFDeriv_snd_snd_le ha n X)
  have t2 : |TS _ X| ≤ c * B :=
    (hS _ hb3 X).trans (by gcongr; exact norm_iteratedFDeriv_snd_snd_le hb n X)
  have hA : 0 ≤ c * A := by positivity
  have hB : 0 ≤ c * B := by positivity
  unfold macroPair
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  have i1 := (abs_real_inner_le_norm (TU (fun Y => (Wa Y).1) X) (TU (fun Y => (Wb Y).1) X)).trans
    (mul_le_mul u1 u2 (norm_nonneg _) hA)
  have i2 := mul_le_mul s1 s2 (abs_nonneg _) hA
  have i3 := mul_le_mul t1 t2 (abs_nonneg _) hA
  nlinarith [mul_nonneg hA hB]

/-- `|topPair n A B| ≤ 12 · 9ⁿ |DⁿA| |DⁿB|`. -/
theorem abs_topPair_le {A B : MacroField} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (n : ℕ)
    (X : Vel 3) :
    |topPair n A B X| ≤ 12 * 9 ^ n * (‖iteratedFDeriv ℝ n A X‖ * ‖iteratedFDeriv ℝ n B X‖) := by
  have hc : (0 : ℝ) ≤ 3 ^ (n / 2) := by positivity
  have h9 : ((3 : ℝ) ^ (n / 2)) ^ 2 ≤ 9 ^ n := by
    rw [← pow_mul, show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hP : 0 ≤ ‖iteratedFDeriv ℝ n A X‖ * ‖iteratedFDeriv ℝ n B X‖ := by positivity
  unfold topPair
  split_ifs with hn
  · have e : 2 * (n / 2) = n := by obtain ⟨k, hk⟩ := hn; omega
    have h := abs_macroPair_le (n := n) hc
      (TU := lapIter (n / 2)) (TS := lapIter (n / 2))
      (fun f hf X => by have h := norm_lapIter_le hf (n / 2) X; rwa [e] at h)
      (fun f hf X => by
        have h := norm_lapIter_le hf (n / 2) X; rwa [e, Real.norm_eq_abs] at h) hA hB X
    nlinarith
  · have e : 2 * (n / 2) + 1 = n := by
      rcases Nat.even_or_odd n with h' | ⟨k, hk⟩
      · exact absurd h' hn
      · omega
    have hi : ∀ i : Fin 3, |macroPair
        (fun f Y => fderiv ℝ (lapIter (n / 2) f) Y (EuclideanSpace.single i 1))
        (fun f Y => fderiv ℝ (lapIter (n / 2) f) Y (EuclideanSpace.single i 1)) A B X| ≤
        4 * 9 ^ n * (‖iteratedFDeriv ℝ n A X‖ * ‖iteratedFDeriv ℝ n B X‖) := fun i => by
      have he : ‖(EuclideanSpace.single i (1 : ℝ) : Vel 3)‖ ≤ 1 := by simp
      have h := abs_macroPair_le (n := n) hc
        (TU := fun f Y => fderiv ℝ (lapIter (n / 2) f) Y (EuclideanSpace.single i 1))
        (TS := fun f Y => fderiv ℝ (lapIter (n / 2) f) Y (EuclideanSpace.single i 1))
        (fun f hf X => by
          have h := norm_fderiv_lapIter_apply_le hf (n / 2) X he; rwa [e] at h)
        (fun f hf X => by
          have h := norm_fderiv_lapIter_apply_le hf (n / 2) X he; rwa [e, Real.norm_eq_abs] at h)
        hA hB X
      nlinarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hi i).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith

/-- The integrand of `XnInner`. -/
def xnDens (Wt : SpatialWeight) (n : ℕ) (η ϖ : ℝ) (A B : MacroField) (X : Vel 3) : ℝ :=
  bracket X ^ η * (Wt.φ X ^ (2 * n) * topPair n A B X + ϖ * macroPair id id A B X)

/-- `XnInner Wt n η ϖ A B` is the integral `∫ X, xnDens Wt n η ϖ A B X`. -/
theorem XnInner_eq_integral (Wt : SpatialWeight) (n : ℕ) (η ϖ : ℝ) (A B : MacroField) :
    XnInner Wt n η ϖ A B = ∫ X, xnDens Wt n η ϖ A B X := rfl

/-- **The pointwise bound of the `X^N_η` integrand by weighted jets**:
`|xnDens A B| ≤ C ⟨X⟩^η jet_N(A) jet_N(B)`. -/
theorem abs_xnDens_le (Wt : SpatialWeight) (N : ℕ) (η ϖ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B : MacroField, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B → ∀ X,
      |xnDens Wt N η ϖ A B X| ≤ C * (bracket X ^ η * (wjet N A X * wjet N B X)) := by
  obtain ⟨c, K, hc, hK⟩ := Wt.comparable
  have hK0 : 0 ≤ K := by
    have h := hK 0
    nlinarith [bracket_pos (0 : Vel 3), h.1, h.2]
  refine ⟨K ^ (2 * N) * (12 * 9 ^ N) + |ϖ| * 4, by positivity, fun A B hA hB X => ?_⟩
  have hj := bracket_pos X
  have hjη : 0 < bracket X ^ η := Real.rpow_pos_of_pos hj _
  set a := wjet N A X
  set b := wjet N B X
  have ha := wjet_nonneg N A X
  have hb := wjet_nonneg N B X
  have hφ0 : 0 ≤ Wt.φ X := le_trans (by positivity) (hK X).1
  have hT : |Wt.φ X ^ (2 * N) * topPair N A B X| ≤ K ^ (2 * N) * (12 * 9 ^ N) * (a * b) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hφ0 _)]
    have h1 := abs_topPair_le hA hB N X
    have h2 : Wt.φ X ^ (2 * N) ≤ K ^ (2 * N) * (bracket X ^ N * bracket X ^ N) := by
      rw [← pow_add, ← two_mul, ← mul_pow]
      exact pow_le_pow_left₀ hφ0 (by linarith [(hK X).2]) _
    have h3 := le_wjet (le_refl N) A X
    have h4 := le_wjet (le_refl N) B X
    calc Wt.φ X ^ (2 * N) * |topPair N A B X|
        ≤ K ^ (2 * N) * (bracket X ^ N * bracket X ^ N) * (12 * 9 ^ N *
            (‖iteratedFDeriv ℝ N A X‖ * ‖iteratedFDeriv ℝ N B X‖)) :=
          mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      _ = K ^ (2 * N) * (12 * 9 ^ N) * ((bracket X ^ N * ‖iteratedFDeriv ℝ N A X‖) *
            (bracket X ^ N * ‖iteratedFDeriv ℝ N B X‖)) := by ring
      _ ≤ K ^ (2 * N) * (12 * 9 ^ N) * (a * b) := by gcongr
  have hM : |ϖ * macroPair id id A B X| ≤ |ϖ| * 4 * (a * b) := by
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h := abs_macroPair_le (n := 0) zero_le_one (TU := id) (TS := id)
      (fun f _ X => by simp) (fun f _ X => by simp [← Real.norm_eq_abs]) hA hB X
    simp only [norm_iteratedFDeriv_zero, one_pow, mul_one] at h
    have h3 := norm_le_wjet N A X
    have h4 := norm_le_wjet N B X
    calc _ ≤ 4 * (‖A X‖ * ‖B X‖) := h
      _ ≤ 4 * (a * b) := by gcongr
  unfold xnDens
  rw [abs_mul, abs_of_pos hjη]
  calc bracket X ^ η * |Wt.φ X ^ (2 * N) * topPair N A B X + ϖ * macroPair id id A B X|
      ≤ bracket X ^ η * (K ^ (2 * N) * (12 * 9 ^ N) * (a * b) + |ϖ| * 4 * (a * b)) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hT hM)) hjη.le
    _ = _ := by ring

/-- Assume `∀ f : Vel 3 → Vel 3, ContDiff ℝ ∞ f → Continuous (TU f)`, `∀ f : Vel 3 → ℝ, ContDiff ℝ
∞ f → Continuous (TS f)`, `Wa` is smooth, and `Wb` is smooth. Then `macroPair TU TS Wa Wb` is
continuous. -/
theorem continuous_macroPair {TU : (Vel 3 → Vel 3) → Vel 3 → Vel 3}
    {TS : (Vel 3 → ℝ) → Vel 3 → ℝ}
    (hU : ∀ f : Vel 3 → Vel 3, ContDiff ℝ ∞ f → Continuous (TU f))
    (hS : ∀ f : Vel 3 → ℝ, ContDiff ℝ ∞ f → Continuous (TS f)) {Wa Wb : MacroField}
    (ha : ContDiff ℝ ∞ Wa) (hb : ContDiff ℝ ∞ Wb) : Continuous (macroPair TU TS Wa Wb) := by
  have c1 := Continuous.inner (𝕜 := ℝ) (hU _ (contDiff_fst.comp ha)) (hU _ (contDiff_fst.comp hb))
  have c2 := (hS _ (contDiff_fst.comp (contDiff_snd.comp ha))).mul
    (hS _ (contDiff_fst.comp (contDiff_snd.comp hb)))
  have c3 := (hS _ (contDiff_snd.comp (contDiff_snd.comp ha))).mul
    (hS _ (contDiff_snd.comp (contDiff_snd.comp hb)))
  exact (c1.add c2).add (continuous_const.mul c3)

/-- If `A` is smooth and `B` is smooth, then `topPair n A B` is continuous. -/
theorem continuous_topPair {A B : MacroField} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (n : ℕ) : Continuous (topPair n A B) := by
  by_cases hn : Even n
  · have e : topPair n A B = macroPair (lapIter (n / 2)) (lapIter (n / 2)) A B :=
      funext fun X => by simp [topPair, hn]
    rw [e]
    exact continuous_macroPair (fun f hf => (contDiff_lapIter hf _).continuous)
      (fun f hf => (contDiff_lapIter hf _).continuous) hA hB
  · have e : topPair n A B = fun X => ∑ i : Fin 3, macroPair
        (fun f Y => fderiv ℝ (lapIter (n / 2) f) Y (EuclideanSpace.single i 1))
        (fun f Y => fderiv ℝ (lapIter (n / 2) f) Y (EuclideanSpace.single i 1)) A B X :=
      funext fun X => by simp [topPair, hn]
    rw [e]
    exact continuous_finsetSum _ fun i _ => continuous_macroPair
      (fun f hf => ((contDiff_lapIter hf _).continuous_fderiv (by simp)).clm_apply
        continuous_const)
      (fun f hf => ((contDiff_lapIter hf _).continuous_fderiv (by simp)).clm_apply
        continuous_const) hA hB

/-- If `A` is smooth and `B` is smooth, then `xnDens Wt n η ϖ A B` is continuous. -/
theorem continuous_xnDens (Wt : SpatialWeight) (n : ℕ) (η ϖ : ℝ) {A B : MacroField}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) : Continuous (xnDens Wt n η ϖ A B) :=
  (continuous_bracket_rpow η).mul (((Wt.contDiff.continuous.pow _).mul
    (continuous_topPair hA hB n)).add (continuous_const.mul
      (continuous_macroPair (fun _ hf => hf.continuous) (fun _ hf => hf.continuous) hA hB)))

/-- The iterated Laplacian of `f` at order `k` agrees with the iterated Laplacian of `g` at order
`k` eventually along `𝓝 X`. -/
theorem lapIter_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ)
    {f g : Vel 3 → F} {X : Vel 3} (h : f =ᶠ[𝓝 X] g) : lapIter k f =ᶠ[𝓝 X] lapIter k g := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [lapIter_succ, lapIter_succ]
    exact InnerProductSpace.laplacian_congr_nhds ih

/-- `topPair n A B X` equals `topPair n A' B' X`. -/
theorem topPair_congr {A A' B B' : MacroField} {X : Vel 3} (hA : A =ᶠ[𝓝 X] A')
    (hB : B =ᶠ[𝓝 X] B') (n : ℕ) : topPair n A B X = topPair n A' B' X := by
  have c1 : ∀ {W W' : MacroField}, W =ᶠ[𝓝 X] W' →
      lapIter (n / 2) (fun Y => (W Y).1) =ᶠ[𝓝 X] lapIter (n / 2) (fun Y => (W' Y).1) :=
    fun h => lapIter_congr _ (h.fun_comp Prod.fst)
  have c2 : ∀ {W W' : MacroField}, W =ᶠ[𝓝 X] W' →
      lapIter (n / 2) (fun Y => (W Y).2.1) =ᶠ[𝓝 X] lapIter (n / 2) (fun Y => (W' Y).2.1) :=
    fun h => lapIter_congr _ (h.fun_comp fun p => p.2.1)
  have c3 : ∀ {W W' : MacroField}, W =ᶠ[𝓝 X] W' →
      lapIter (n / 2) (fun Y => (W Y).2.2) =ᶠ[𝓝 X] lapIter (n / 2) (fun Y => (W' Y).2.2) :=
    fun h => lapIter_congr _ (h.fun_comp fun p => p.2.2)
  unfold topPair
  split_ifs
  · simp only [macroPair, (c1 hA).eq_of_nhds, (c2 hA).eq_of_nhds, (c3 hA).eq_of_nhds,
      (c1 hB).eq_of_nhds, (c2 hB).eq_of_nhds, (c3 hB).eq_of_nhds]
  · simp only [macroPair, (c1 hA).fderiv_eq, (c2 hA).fderiv_eq, (c3 hA).fderiv_eq,
      (c1 hB).fderiv_eq, (c2 hB).fderiv_eq, (c3 hB).fderiv_eq]

/-- `xnDens Wt n η ϖ A B X` equals `xnDens Wt n η ϖ A' B' X`. -/
theorem xnDens_congr (Wt : SpatialWeight) (n : ℕ) (η ϖ : ℝ) {A A' B B' : MacroField}
    {X : Vel 3} (hA : A =ᶠ[𝓝 X] A') (hB : B =ᶠ[𝓝 X] B') :
    xnDens Wt n η ϖ A B X = xnDens Wt n η ϖ A' B' X := by
  unfold xnDens
  rw [topPair_congr hA hB n]
  simp only [macroPair, id, hA.eq_of_nhds, hB.eq_of_nhds]

/-- **Dominated convergence for the `X^N_η` pairings** (generalizes part B's bridge lemma
`tendsto_XnInner`): local convergence `Aᵢ → A₀`, `Bᵢ → B₀` (eventually equal near every point)
and weighted jets dominated by `a, b` with `⟨X⟩^η a², ⟨X⟩^η b² ∈ L¹`. -/
theorem tendsto_XnInner_of_dominated (Wt : SpatialWeight) (N : ℕ) (η ϖ : ℝ) {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {A B : ι → MacroField} {A₀ B₀ : MacroField}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hAe : ∀ X, ∀ᶠ i in l, A i =ᶠ[𝓝 X] A₀) (hBe : ∀ X, ∀ᶠ i in l, B i =ᶠ[𝓝 X] B₀)
    {a b : Vel 3 → ℝ} (ha : ∀ᶠ i in l, ∀ X, wjet N (A i) X ≤ a X)
    (hb : ∀ᶠ i in l, ∀ X, wjet N (B i) X ≤ b X)
    (hai : Integrable fun X => bracket X ^ η * a X ^ 2)
    (hbi : Integrable fun X => bracket X ^ η * b X ^ 2) :
    Tendsto (fun i => XnInner Wt N η ϖ (A i) (B i)) l (𝓝 (XnInner Wt N η ϖ A₀ B₀)) := by
  obtain ⟨C, hC0, hC⟩ := abs_xnDens_le Wt N η ϖ
  refine tendsto_integral_of_eventuallyEq
    (((hai.add hbi).div_const 2).const_mul C)
    (Eventually.of_forall fun i => (continuous_xnDens Wt N η ϖ (hA i) (hB i)).aestronglyMeasurable)
    ?_ fun X => (hAe X).and (hBe X) |>.mono fun i h => xnDens_congr Wt N η ϖ h.1 h.2
  filter_upwards [ha, hb] with i hai' hbi' X
  refine (hC _ _ (hA i) (hB i) X).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  have hjη : 0 ≤ bracket X ^ η := (Real.rpow_pos_of_pos (bracket_pos X) _).le
  have h1 := wjet_nonneg N (A i) X
  have h2 := wjet_nonneg N (B i) X
  have h5 : wjet N (A i) X * wjet N (B i) X ≤ a X * b X :=
    mul_le_mul (hai' X) (hbi' X) h2 (h1.trans (hai' X))
  have h6 : a X * b X ≤ (a X ^ 2 + b X ^ 2) / 2 := by nlinarith [sq_nonneg (a X - b X)]
  calc bracket X ^ η * (wjet N (A i) X * wjet N (B i) X)
      ≤ bracket X ^ η * ((a X ^ 2 + b X ^ 2) / 2) := mul_le_mul_of_nonneg_left (h5.trans h6) hjη
    _ = _ := by simp only [Pi.add_apply]; ring

end XnDens

/-! ### 6. The cutoff approximation of macro fields -/

section Macro

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : XCutoff 3)

/-- **The cutoff approximation** `W_R = χ_R W` (for `F = Vel 3 × ℝ × ℝ`: macro fields). -/
def cutM (R : ℝ) (W : Vel 3 → F) : Vel 3 → F := fun X => c.cut R X • W X

/-- If `W` is smooth, then `cutM c R W` is smooth. -/
theorem contDiff_cutM {W : Vel 3 → F} (hW : ContDiff ℝ ∞ W) (R : ℝ) :
    ContDiff ℝ ∞ (cutM c R W) :=
  (c.contDiff_cut R).smul hW

/-- If `0 < R`, then `cutM c R W` has compact support. -/
theorem hasCompactSupport_cutM {R : ℝ} (hR : 0 < R) (W : Vel 3 → F) :
    HasCompactSupport (cutM c R W) :=
  (c.hasCompactSupport_cut hR).smul_right

/-- If `‖X‖ < R`, then `cutM c R W` agrees with `W` eventually along `𝓝 X`. -/
theorem cutM_eventuallyEq {R : ℝ} {X : Vel 3} (hX : ‖X‖ < R) (W : Vel 3 → F) :
    cutM c R W =ᶠ[𝓝 X] W :=
  (c.cut_eventuallyEq_one hX).mono fun Y h => by simp [cutM, h]

/-- Eventually along `atTop` in the variable `R`, `cutM c R W` agrees with `W` eventually along `𝓝
X`. -/
theorem eventually_cutM_eventuallyEq (W : Vel 3 → F) (X : Vel 3) :
    ∀ᶠ R in atTop, cutM c R W =ᶠ[𝓝 X] W :=
  (eventually_gt_atTop ‖X‖).mono fun _ hR => cutM_eventuallyEq c hR W

/-- `cutM c R W - W` is given pointwise by `fun X => (c.cut R X - 1) • W X`. -/
theorem cutM_sub (R : ℝ) (W : Vel 3 → F) :
    cutM c R W - W = fun X => (c.cut R X - 1) • W X := by
  funext X; simp [cutM, sub_smul]

/-- If `‖X‖ < R`, then `cutM c R W - W` agrees with `0` eventually along `𝓝 X`. -/
theorem cutM_sub_eventuallyEq_zero {R : ℝ} {X : Vel 3} (hX : ‖X‖ < R) (W : Vel 3 → F) :
    cutM c R W - W =ᶠ[𝓝 X] 0 :=
  (cutM_eventuallyEq c hX W).mono fun Y h => by simp [h]

/-- **Uniform jet bound of the cutoff approximation**: `jet_N(χ_R W) ≤ C jet_N(W)`, `R ≥ 1`. -/
theorem wjet_cutM_le (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ W : Vel 3 → F,
    ContDiff ℝ ∞ W → ∀ X, wjet N (cutM c R W) X ≤ C * wjet N W X := by
  obtain ⟨C, hC0, hC⟩ := wjet_bil_le (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)
    c.symbFam_cut.toV (fun _ _ => zero_le_one) N
  refine ⟨C, hC0, fun R hR W hW X => ?_⟩
  have h := hC R hR W hW X
  simp only [ContinuousLinearMap.lsmul_apply, mul_one] at h
  exact h

/-- **Uniform jet bound of the approximation error**: `jet_N(χ_R W − W) ≤ C jet_N(W)`,
`R ≥ 1` (and the left side vanishes on `{|X| < R}`, `wjet_eq_zero`). -/
theorem wjet_cutM_sub_le (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ W : Vel 3 → F,
    ContDiff ℝ ∞ W → ∀ X, wjet N (cutM c R W - W) X ≤ C * wjet N W X := by
  obtain ⟨C, hC0, hC⟩ := wjet_bil_le (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)
    c.symbFam_cut_sub_one.toV (fun _ _ => zero_le_one) N
  refine ⟨C, hC0, fun R hR W hW X => ?_⟩
  have h := hC R hR W hW X
  simp only [ContinuousLinearMap.lsmul_apply, mul_one] at h
  rw [cutM_sub]
  exact h

/-- `⟨X⟩^η jet_N(W)²` is integrable for `W` with `⟨X⟩^{η'/2+n}∇ⁿW ∈ L²` (all `n`),
`η ≤ η'` (`IsMacroRegular η' W` for macro fields). -/
theorem lintegral_wjet_sq_lt_top {η η' : ℝ} (hη : η ≤ η') {W : Vel 3 → F}
    (hW : ContDiff ℝ ∞ W) (hL2 : ∀ n : ℕ, ∫⁻ X, ENNReal.ofReal
      (bracket X ^ (η' + 2 * n) * ‖iteratedFDeriv ℝ n W X‖ ^ 2) < ⊤) (N : ℕ) :
    ∫⁻ X, ENNReal.ofReal (bracket X ^ η * wjet N W X ^ 2) < ⊤ := by
  set T : ℕ → Vel 3 → ℝ := fun i X => bracket X ^ (η' + 2 * (i : ℝ)) * ‖iteratedFDeriv ℝ i W X‖ ^ 2
  have hTc : ∀ i, Continuous (T i) := fun i => (continuous_bracket_rpow _).mul
    ((hW.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.pow 2)
  have hpt : ∀ X : Vel 3, bracket X ^ η * wjet N W X ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), ((N : ℝ) + 1) * T i X := by
    intro X
    have hj := bracket_pos X
    have hjη : 0 ≤ bracket X ^ η := (Real.rpow_pos_of_pos hj _).le
    have hCS := sq_sum_le_card_mul_sum_sq (s := Finset.range (N + 1))
      (f := fun i => bracket X ^ i * ‖iteratedFDeriv ℝ i W X‖)
    rw [Finset.card_range] at hCS
    have hterm : ∀ i ∈ Finset.range (N + 1),
        bracket X ^ η * (bracket X ^ i * ‖iteratedFDeriv ℝ i W X‖) ^ 2 ≤ T i X := by
      intro i _
      have h2 : bracket X ^ η * (bracket X ^ i) ^ 2 ≤ bracket X ^ (η' + 2 * (i : ℝ)) := by
        rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add hj]
        refine Real.rpow_le_rpow_of_exponent_le (one_le_bracket X) ?_
        push_cast; linarith
      calc bracket X ^ η * (bracket X ^ i * ‖iteratedFDeriv ℝ i W X‖) ^ 2
          = (bracket X ^ η * (bracket X ^ i) ^ 2) * ‖iteratedFDeriv ℝ i W X‖ ^ 2 := by ring
        _ ≤ T i X := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    calc bracket X ^ η * wjet N W X ^ 2
        ≤ bracket X ^ η * (((N + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (N + 1),
            (bracket X ^ i * ‖iteratedFDeriv ℝ i W X‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hCS hjη
      _ = ((N : ℝ) + 1) * ∑ i ∈ Finset.range (N + 1),
            bracket X ^ η * (bracket X ^ i * ‖iteratedFDeriv ℝ i W X‖) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; push_cast
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ((N : ℝ) + 1) * ∑ i ∈ Finset.range (N + 1), T i X :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = _ := by rw [Finset.mul_sum]
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ η * wjet N W X ^ 2)
      ≤ ∫⁻ X, ∑ i ∈ Finset.range (N + 1), ENNReal.ofReal (((N : ℝ) + 1) * T i X) :=
        lintegral_mono fun X => by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
            mul_nonneg (by positivity) (mul_nonneg (Real.rpow_pos_of_pos
              (bracket_pos X) _).le (sq_nonneg _))]
          exact ENNReal.ofReal_le_ofReal (hpt X)
    _ = ∑ i ∈ Finset.range (N + 1), ∫⁻ X, ENNReal.ofReal (((N : ℝ) + 1) * T i X) :=
        lintegral_finsetSum _ fun i _ => (continuous_const.mul (hTc i)).measurable.ennreal_ofReal
    _ < ⊤ := ENNReal.sum_lt_top.2 fun i _ => by
        simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hL2 i)

/-- Assume `g` is continuous, `∀ X, 0 ≤ g X`, and `∫⁻ X, ENNReal.ofReal (g X) < ⊤`. Then `g` is
integrable. -/
theorem integrable_of_lintegral_ofReal {g : Vel 3 → ℝ} (hg : Continuous g) (hg0 : ∀ X, 0 ≤ g X)
    (h : ∫⁻ X, ENNReal.ofReal (g X) < ⊤) : Integrable g :=
  ⟨hg.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0)]; exact h⟩

/-- Assume `η ≤ η'`, `W` is smooth, and `∀ n : ℕ, ∫⁻ X, ENNReal.ofReal (bracket X ^ (η' + 2 * n) *
‖iteratedFDeriv ℝ n W X‖ ^ 2) < ⊤`. Then `fun X => bracket X ^ η * wjet N W X ^ 2` is integrable.
-/
theorem integrable_wjet_sq {η η' : ℝ} (hη : η ≤ η') {W : Vel 3 → F}
    (hW : ContDiff ℝ ∞ W) (hL2 : ∀ n : ℕ, ∫⁻ X, ENNReal.ofReal
      (bracket X ^ (η' + 2 * n) * ‖iteratedFDeriv ℝ n W X‖ ^ 2) < ⊤) (N : ℕ) :
    Integrable fun X => bracket X ^ η * wjet N W X ^ 2 :=
  integrable_of_lintegral_ofReal ((continuous_bracket_rpow η).mul ((continuous_wjet hW N).pow 2))
    (fun X => mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le (sq_nonneg _))
    (lintegral_wjet_sq_lt_top hη hW hL2 N)

/-- **Operators with weighted-jet bounds** (losing `m` derivatives): smooth on smooth fields,
local, and `jet_N(T g) ≤ C jet_{N+m}(g)`. Examples: `JetOp.id`, `JetOp.firstOrder`
(variable-coefficient first-order operators with symbol coefficients, e.g. `L_E`, `L_{E,s}`). -/
structure JetOp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (T : (Vel 3 → F) → Vel 3 → G) (m : ℕ) : Prop where
  /-- For every `g`, if `g` is smooth, then `T g` is smooth. -/
  smooth : ∀ g, ContDiff ℝ ∞ g → ContDiff ℝ ∞ (T g)
  /-- For every `(g g' : Vel 3 → F) (X : Vel 3)`, if `g` agrees with `g'` eventually along `𝓝 X`,
  then `T g` agrees with `T g'` eventually along `𝓝 X`. -/
  local_ : ∀ (g g' : Vel 3 → F) (X : Vel 3), g =ᶠ[𝓝 X] g' → T g =ᶠ[𝓝 X] T g'
  /-- The weighted jet of order `N` of `T g` is controlled pointwise by the weighted jet of order
  `N + m` of `g`, uniformly over smooth inputs. -/
  jet_le : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ContDiff ℝ ∞ g → ∀ X,
    wjet N (T g) X ≤ C * wjet (N + m) g X

/-- The identity on fields depends only on the zeroth jet. -/
theorem JetOp.id : JetOp (id : (Vel 3 → F) → Vel 3 → F) 0 :=
  ⟨fun _ h => h, fun _ _ _ h => h, fun _ => ⟨1, zero_le_one, fun g _ X => by simp⟩⟩

/-- A first-order operator depends only on the first jet. -/
theorem JetOp.firstOrder {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : Vel 3 → (Vel 3 →L[ℝ] F) →L[ℝ] G} {B : Vel 3 → F →L[ℝ] G}
    (hA : SymbFamV (fun _ : Unit => True) (fun _ => A) (fun _ X => bracket X))
    (hB : SymbFamV (fun _ : Unit => True) (fun _ => B) (fun _ _ => 1)) :
    JetOp (firstOrder A B) 1 := by
  refine ⟨fun g hg => contDiff_firstOrder (hA.1 () trivial) (hB.1 () trivial) hg,
    fun g g' X h => firstOrder_congr A B h, fun N => ?_⟩
  obtain ⟨C, hC0, hC⟩ := wjet_firstOrder_le hA hB N
  exact ⟨C, hC0, fun g hg X => hC () trivial g hg X⟩

/-- `⟨X⟩^η (x + y)²` is integrable if `⟨X⟩^η x²` and `⟨X⟩^η y²` are. -/
theorem integrable_wsq_add {x y : Vel 3 → ℝ} (hx : Continuous x) (hy : Continuous y) (η : ℝ)
    (hxi : Integrable fun X => bracket X ^ η * x X ^ 2)
    (hyi : Integrable fun X => bracket X ^ η * y X ^ 2) :
    Integrable fun X => bracket X ^ η * (x X + y X) ^ 2 := by
  refine ((hxi.add hyi).const_mul 2).mono'
    ((continuous_bracket_rpow η).mul ((hx.add hy).pow 2)).aestronglyMeasurable
    (Eventually.of_forall fun X => ?_)
  have hjη : 0 ≤ bracket X ^ η := (Real.rpow_pos_of_pos (bracket_pos X) _).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hjη (sq_nonneg _))]
  have : (x X + y X) ^ 2 ≤ 2 * (x X ^ 2 + y X ^ 2) := by nlinarith [sq_nonneg (x X - y X)]
  have := mul_le_mul_of_nonneg_left this hjη
  simp only [Pi.add_apply]
  linarith

/-- **`χ_R W → W` in `X^N_η`**: `‖χ_R W − W‖²_{X^N_η} → 0` as `R → ∞`, for `W` regular with a
larger weight `η' ≥ η` (no measurability argument needed). -/
theorem tendsto_XnInner_cutM_sub (Wt : SpatialWeight) (N : ℕ) {η η' : ℝ} (hη : η ≤ η')
    (ϖ : ℝ) {W : MacroField} (hW : IsMacroRegular η' W) :
    Tendsto (fun R => XnInner Wt N η ϖ (cutM c R W - W) (cutM c R W - W)) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := abs_xnDens_le Wt N η ϖ
  obtain ⟨Cc, hCc0, hCc⟩ := wjet_cutM_sub_le (F := Vel 3 × ℝ × ℝ) c N
  have hD : ∀ R, ContDiff ℝ ∞ (cutM c R W - W) := fun R => (contDiff_cutM c hW.1 R).sub hW.1
  have hfin := lintegral_wjet_sq_lt_top hη hW.1 hW.2 N
  refine tendsto_integral_of_vanish (G := fun X => C * Cc ^ 2 * (bracket X ^ η * wjet N W X ^ 2))
    ?_ ?_ (Eventually.of_forall fun R X hX => ?_)
  · simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ C * Cc ^ 2)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  · filter_upwards [eventually_ge_atTop 1] with R hR X
    have h1 := hCc R hR W hW.1 X
    have h0 := wjet_nonneg N (cutM c R W - W) X
    have hjη : 0 ≤ bracket X ^ η := (Real.rpow_pos_of_pos (bracket_pos X) _).le
    refine (hC _ _ (hD R) (hD R) X).trans ?_
    have h2 : wjet N (cutM c R W - W) X * wjet N (cutM c R W - W) X ≤
        (Cc * wjet N W X) ^ 2 := by rw [sq]; exact mul_le_mul h1 h1 h0 (h0.trans h1)
    calc C * (bracket X ^ η * (wjet N (cutM c R W - W) X * wjet N (cutM c R W - W) X))
        ≤ C * (bracket X ^ η * (Cc * wjet N W X) ^ 2) := by gcongr
      _ = _ := by ring
  · have hz := wjet_eq_zero (cutM_sub_eventuallyEq_zero c hX W) N
    have := hC _ _ (hD R) (hD R) X
    rw [hz, mul_zero, mul_zero, mul_zero] at this
    exact abs_nonpos_iff.1 this

/-- **`χ_R W → W` in `X^N_η`** (norm form). -/
theorem tendsto_XnNorm_cutM_sub (Wt : SpatialWeight) (N : ℕ) {η η' : ℝ} (hη : η ≤ η')
    (ϖ : ℝ) {W : MacroField} (hW : IsMacroRegular η' W) :
    Tendsto (fun R => XnNorm Wt N η ϖ (cutM c R W - W)) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp (tendsto_XnInner_cutM_sub c Wt N hη ϖ hW)
  rwa [Real.sqrt_zero] at h

/-- **Passing to the limit along the cutoff approximation in `X^N_η` pairings**
(generalizes the bridge's `tendsto_XnInner_cut`): for jet operators `T₁, T₂` and fixed regular
`G₁, G₂`, `⟨T₁(χ_R f) − G₁, T₂(χ_R f) − G₂⟩_{X^N_η} → ⟨T₁ f − G₁, T₂ f − G₂⟩_{X^N_η}`. -/
theorem tendsto_XnInner_cutM {T₁ T₂ : MacroField → MacroField} {m₁ m₂ : ℕ} (h₁ : JetOp T₁ m₁)
    (h₂ : JetOp T₂ m₂) (Wt : SpatialWeight) (N : ℕ) {η η' : ℝ} (hη : η ≤ η') (ϖ : ℝ)
    {f G₁ G₂ : MacroField} (hf : IsMacroRegular η' f) (hG₁ : IsMacroRegular η' G₁)
    (hG₂ : IsMacroRegular η' G₂) :
    Tendsto (fun R => XnInner Wt N η ϖ (T₁ (cutM c R f) - G₁) (T₂ (cutM c R f) - G₂)) atTop
      (𝓝 (XnInner Wt N η ϖ (T₁ f - G₁) (T₂ f - G₂))) := by
  have hn : ∀ R, ContDiff ℝ ∞ (cutM c R f) := contDiff_cutM c hf.1
  have key : ∀ {T : MacroField → MacroField} {m : ℕ}, JetOp T m → ∀ {G : MacroField},
      IsMacroRegular η' G → ∃ a : Vel 3 → ℝ, Continuous a ∧
        (Integrable fun X => bracket X ^ η * a X ^ 2) ∧
        ∀ᶠ R in atTop, ∀ X, wjet N (T (cutM c R f) - G) X ≤ a X := by
    intro T m hT G hG
    obtain ⟨C, hC0, hC⟩ := hT.jet_le N
    obtain ⟨Cc, hCc0, hCc⟩ := wjet_cutM_le (F := Vel 3 × ℝ × ℝ) c (N + m)
    refine ⟨fun X => C * Cc * wjet (N + m) f X + wjet N G X,
      (continuous_const.mul (continuous_wjet hf.1 _)).add (continuous_wjet hG.1 _), ?_, ?_⟩
    · have i1 := (integrable_wjet_sq hη hf.1 hf.2 (N + m)).const_mul ((C * Cc) ^ 2)
      refine integrable_wsq_add (continuous_const.mul (continuous_wjet hf.1 _))
        (continuous_wjet hG.1 _) η (i1.congr (Eventually.of_forall fun X => by
          simp only [Pi.mul_apply]; ring))
        (integrable_wjet_sq hη hG.1 hG.2 N)
    · filter_upwards [eventually_ge_atTop 1] with R hR X
      refine (wjet_sub_le (hT.smooth _ (hn R)) hG.1 N X).trans (add_le_add ?_ le_rfl)
      calc wjet N (T (cutM c R f)) X ≤ C * wjet (N + m) (cutM c R f) X := hC _ (hn R) X
        _ ≤ C * (Cc * wjet (N + m) f X) := by gcongr; exact hCc R hR f hf.1 X
        _ = _ := by ring
  obtain ⟨a, -, hai, ha⟩ := key h₁ hG₁
  obtain ⟨b, -, hbi, hb⟩ := key h₂ hG₂
  exact tendsto_XnInner_of_dominated Wt N η ϖ (fun R => (h₁.smooth _ (hn R)).sub hG₁.1)
    (fun R => (h₂.smooth _ (hn R)).sub hG₂.1)
    (fun X => (eventually_cutM_eventuallyEq c f X).mono fun R h =>
      (h₁.local_ _ _ X h).sub EventuallyEq.rfl)
    (fun X => (eventually_cutM_eventuallyEq c f X).mono fun R h =>
      (h₂.local_ _ _ X h).sub EventuallyEq.rfl) ha hb hai hbi

end Macro

/-! ### 7. The cutoff approximation of phase fields (cutoff in `X`) -/

section Phase

open PhaseCalc

variable (c : XCutoff 3)

/-- **The cutoff approximation** `g_R(X, V) = χ_R(X) g(X, V)` of a phase field. -/
def cutP (R : ℝ) (g : PhaseFn) : PhaseFn := fun X V => c.cut R X * g X V

/-- `cutP c R g - g` equals `mulX (fun X => c.cut R X - 1) g`. -/
theorem cutP_sub (R : ℝ) (g : PhaseFn) : cutP c R g - g = mulX (fun X => c.cut R X - 1) g := by
  funext X V; simp only [cutP, mulX, Pi.sub_apply]; ring

/-- If `g` is jointly smooth, then `cutP c R g` is jointly smooth. -/
theorem sm_cutP {g : PhaseFn} (hg : Sm g) (R : ℝ) : Sm (cutP c R g) :=
  hg.mulX (c.contDiff_cut R)

/-- `g_R` vanishes for `|X| ≥ 2R` (compact support in `X`). -/
theorem cutP_eq_zero {R : ℝ} (hR : 0 < R) (g : PhaseFn) {X : Vel 3} (hX : 2 * R ≤ ‖X‖)
    (V : Vel 3) : cutP c R g X V = 0 := by
  simp [cutP, c.cut_eq_zero hR hX]

/-- `M_k(w)(X) = Σ_{j ≤ k} φ₁(X)ʲ |Dʲw(X)|`: the weighted jet of an `X`-multiplier. -/
def phiJet (Wt : SpatialWeight) (k : ℕ) (w : Vel 3 → ℝ) (X : Vel 3) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), Wt.φ X ^ j * ‖iteratedFDeriv ℝ j w X‖

/-- `S_k(g) = Σ_{|α|+|β| ≤ k} |D_{α,β} g|`. -/
def dabSum (B' : Background) (Wt : SpatialWeight) (s : ℝ) (k : ℕ) (g : PhaseFn)
    (X V : Vel 3) : ℝ :=
  ∑ q ∈ miPairs k, |B'.Dab Wt s q.1 q.2 g X V|

/-- If `q ∈ miPairs k`, then the absolute value of `B'.Dab Wt s q.1 q.2 g X V` is bounded above by
`dabSum B' Wt s k g X V`. -/
theorem le_dabSum (B' : Background) (Wt : SpatialWeight) (s : ℝ) {k : ℕ} (g : PhaseFn)
    {q : MI × MI} (hq : q ∈ miPairs k) (X V : Vel 3) :
    |B'.Dab Wt s q.1 q.2 g X V| ≤ dabSum B' Wt s k g X V :=
  Finset.single_le_sum (f := fun q : MI × MI => |B'.Dab Wt s q.1 q.2 g X V|)
    (fun _ _ => abs_nonneg _) hq

/-- `Wt.φ X` is nonnegative. -/
theorem phi_nonneg (Wt : SpatialWeight) (X : Vel 3) : 0 ≤ Wt.φ X := by
  obtain ⟨c, K, hc, hK⟩ := Wt.comparable
  exact le_trans (mul_pos hc (bracket_pos X)).le (hK X).1

/-- If `j ≤ k`, then `Wt.φ X ^ j * ‖iteratedFDeriv ℝ j w X‖` is bounded above by `phiJet Wt k w
X`. -/
theorem le_phiJet (Wt : SpatialWeight) {j k : ℕ} (hj : j ≤ k) (w : Vel 3 → ℝ) (X : Vel 3) :
    Wt.φ X ^ j * ‖iteratedFDeriv ℝ j w X‖ ≤ phiJet Wt k w X :=
  Finset.single_le_sum (f := fun j => Wt.φ X ^ j * ‖iteratedFDeriv ℝ j w X‖)
    (fun _ _ => mul_nonneg (pow_nonneg (phi_nonneg Wt X) _) (norm_nonneg _))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

/-- `phiJet Wt k w X` is nonnegative. -/
theorem phiJet_nonneg (Wt : SpatialWeight) (k : ℕ) (w : Vel 3 → ℝ) (X : Vel 3) :
    0 ≤ phiJet Wt k w X :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (phi_nonneg Wt X) _) (norm_nonneg _)

/-- `phiJet Wt k w X` vanishes. -/
theorem phiJet_eq_zero (Wt : SpatialWeight) (k : ℕ) {w : Vel 3 → ℝ} {X : Vel 3}
    (h : w =ᶠ[𝓝 X] 0) : phiJet Wt k w X = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [(h.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]; simp

/-- **Leibniz bound for `D_{α,β}` of a product with an `X`-multiplier**:
`|D_{α,β}(w g)| ≤ 2ᵏ M_k(w) S_k(g)` for `|α| + |β| ≤ k`. -/
theorem abs_Dab_mulX_le (B' : Background) (Wt : SpatialWeight) (s : ℝ) {w : Vel 3 → ℝ}
    (hw : ContDiff ℝ ∞ w) {g : PhaseFn} (hg : Sm g) {k : ℕ} {p : MI × MI} (hp : p ∈ miPairs k)
    (X V : Vel 3) :
    |B'.Dab Wt s p.1 p.2 (mulX w g) X V| ≤
      2 ^ k * (phiJet Wt k w X * dabSum B' Wt s k g X V) := by
  obtain ⟨α, β⟩ := p
  have hk : α.abs + β.abs ≤ k := mem_miPairs.1 hp
  have hφ := phi_nonneg Wt X
  have hM := phiJet_nonneg Wt k w X
  have hS : 0 ≤ dabSum B' Wt s k g X V := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have term : ∀ (l : List (Fin 3)) (γ : MI), l.length + γ.abs = α.abs →
      |(Wt.φ X ^ α.abs * B'.Cs s X ^ β.abs) * (dXL l w X * pdXV γ β g X V)| ≤
        phiJet Wt k w X * dabSum B' Wt s k g X V := by
    intro l γ hl
    have e : (Wt.φ X ^ α.abs * B'.Cs s X ^ β.abs) * (dXL l w X * pdXV γ β g X V) =
        (Wt.φ X ^ l.length * dXL l w X) * B'.Dab Wt s γ β g X V := by
      rw [Background.Dab, ← hl, pow_add]; ring
    rw [e, abs_mul]
    have h1 : |Wt.φ X ^ l.length * dXL l w X| ≤ phiJet Wt k w X := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hφ _)]
      exact (mul_le_mul_of_nonneg_left (abs_dXL_le hw l X) (pow_nonneg hφ _)).trans
        (le_phiJet Wt (by omega) w X)
    have hq : (γ, β) ∈ miPairs k := mem_miPairs.2 (by dsimp only; omega)
    exact mul_le_mul h1 (le_dabSum B' Wt s g hq X V) (abs_nonneg _) hM
  have hL : ∀ h ∈ (partsNR (lX α)).map fun q => mulX (dXL q.1 w) (pdXV (cnt q.2) β g),
      |(Wt.φ X ^ α.abs * B'.Cs s X ^ β.abs) * h X V| ≤
        phiJet Wt k w X * dabSum B' Wt s k g X V := by
    intro h hh
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hh
    obtain ⟨-, h2, -⟩ := partsNR_spec _ q hq
    refine term q.1 (cnt q.2) ?_
    have := congrArg MI.abs h2
    rw [miabs_add, miabs_cnt, cnt_lX] at this
    exact this
  have hlen : (((partsNR (lX α)).map fun q => mulX (dXL q.1 w) (pdXV (cnt q.2) β g)).length : ℝ)
      + 1 = 2 ^ α.abs := by
    have := length_partsNR (lX α)
    rw [length_lX] at this
    rw [List.length_map]
    exact_mod_cast this
  have e : B'.Dab Wt s α β (mulX w g) X V =
      (Wt.φ X ^ α.abs * B'.Cs s X ^ β.abs) * (dXL (lX α) w X * pdXV 0 β g X V) +
      (Wt.φ X ^ α.abs * B'.Cs s X ^ β.abs) *
        ((partsNR (lX α)).map fun q => mulX (dXL q.1 w) (pdXV (cnt q.2) β g)).sum X V := by
    rw [Background.Dab, pdXV_mulX' hw hg α β, Pi.add_apply, Pi.add_apply]
    simp only [mulX]; ring
  rw [e]
  have i1 := term (lX α) 0 (by rw [length_lX]; simp [MI.abs])
  have i2 := abs_mul_list_sum_le hL
  refine (abs_add_le _ _).trans ((add_le_add i1 i2).trans ?_)
  have e2 : ∀ a b : ℝ, b + a * b = (a + 1) * b := fun a b => by ring
  rw [e2, hlen]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (mul_nonneg hM hS)

/-- `M_k(χ_R − 1)` and `M_k(χ_R)` are bounded uniformly in `R ≥ 1`. -/
theorem phiJet_symbFam_le (Wt : SpatialWeight) (k : ℕ) {w : ℝ → Vel 3 → ℝ}
    (hw : SymbFam (fun R : ℝ => 1 ≤ R) w (fun _ _ => 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R → ∀ X, phiJet Wt k (w R) X ≤ K := by
  obtain ⟨a, Kφ, ha, hK⟩ := Wt.comparable
  have hKφ : 0 ≤ Kφ := by
    have h := hK 0
    nlinarith [bracket_pos (0 : Vel 3), h.1, h.2]
  choose A hA using hw.2
  refine ⟨∑ j ∈ Finset.range (k + 1), Kφ ^ j * |A j|, by positivity, fun R hR X => ?_⟩
  refine Finset.sum_le_sum fun j _ => ?_
  have hJ := bracket_pos X
  have h1 : Wt.φ X ^ j ≤ Kφ ^ j * bracket X ^ j := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (phi_nonneg Wt X) (hK X).2 j
  have h2 : ‖iteratedFDeriv ℝ j (w R) X‖ ≤ |A j| * (bracket X)⁻¹ ^ j :=
    (hA j R hR X).trans (by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (inv_nonneg.2 hJ.le) _))
  calc Wt.φ X ^ j * ‖iteratedFDeriv ℝ j (w R) X‖
      ≤ (Kφ ^ j * bracket X ^ j) * (|A j| * (bracket X)⁻¹ ^ j) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = Kφ ^ j * |A j| * (bracket X * (bracket X)⁻¹) ^ j := by ring
    _ = Kφ ^ j * |A j| := by rw [mul_inv_cancel₀ hJ.ne', one_pow, mul_one]

/-- If `g` is jointly smooth, then `fun p : Vel 3 × Vel 3 => pdXV α β g p.1 p.2` is continuous. -/
theorem continuous_jt_pdXV {g : PhaseFn} (hg : Sm g) (α β : MI) :
    Continuous fun p : Vel 3 × Vel 3 => pdXV α β g p.1 p.2 := by
  rw [pdXV_eq hg]; exact (hg.ddLs _).continuous

/-- If `g` is jointly smooth, then `fun p : Vel 3 × Vel 3 => B'.Dab Wt s α β g p.1 p.2` is
continuous. -/
theorem continuous_jt_Dab (B' : Background) (Wt : SpatialWeight) (s : ℝ) {g : PhaseFn}
    (hg : Sm g) (α β : MI) :
    Continuous fun p : Vel 3 × Vel 3 => B'.Dab Wt s α β g p.1 p.2 :=
  (((Wt.contDiff.continuous.comp continuous_fst).pow _).mul
    (((Background.SpAux.contDiff_Cs B' s).continuous.comp continuous_fst).pow _)).mul
      (continuous_jt_pdXV hg α β)

/-- If `fun z : Vel 3 × Vel 3 => f z.1 z.2` is continuous, then the map `fun V => ENNReal.ofReal
(f X V ^ 2)` is measurable. -/
theorem measurable_slice_sq {f : Vel 3 → Vel 3 → ℝ}
    (hf : Continuous fun z : Vel 3 × Vel 3 => f z.1 z.2) (X : Vel 3) :
    Measurable fun V => ENNReal.ofReal (f X V ^ 2) :=
  ((hf.comp (Continuous.prodMk continuous_const continuous_id)).pow 2).measurable.ennreal_ofReal

/-- If `fun z : Vel 3 × Vel 3 => f z.1 z.2` is continuous, then the map `fun X => ENNReal.ofReal
(bracket X ^ η) * ∫⁻ V, ENNReal.ofReal (f X V ^ 2)` is measurable. -/
theorem measurable_YIntegrand {f : Vel 3 → Vel 3 → ℝ}
    (hf : Continuous fun z : Vel 3 × Vel 3 => f z.1 z.2) (η : ℝ) :
    Measurable fun X => ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal (f X V ^ 2) :=
  (continuous_bracket_rpow η).measurable.ennreal_ofReal.mul
    (Measurable.lintegral_prod_right' (f := fun z : Vel 3 × Vel 3 => ENNReal.ofReal (f z.1 z.2 ^ 2))
      (hf.pow 2).measurable.ennreal_ofReal)

/-- **`χ_R g → g` in `Y_η` for each weighted derivative**: if `‖D_{α,β} g‖_{Y_η} < ∞` for all
`|α| + |β| ≤ k`, then `‖D_{α,β}(χ_R g − g)‖²_{Y_η} → 0` for `(α, β) ∈ miPairs k`. -/
theorem tendsto_YNormSq_Dab_cutP_sub (B' : Background) (Wt : SpatialWeight) (s η : ℝ) {k : ℕ}
    {g : PhaseFn} (hg : Sm g) (hfin : ∀ q ∈ miPairs k, YNormSq η (B'.Dab Wt s q.1 q.2 g) ≠ ⊤)
    {p : MI × MI} (hp : p ∈ miPairs k) :
    Tendsto (fun R => YNormSq η (B'.Dab Wt s p.1 p.2 (cutP c R g - g))) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := phiJet_symbFam_le Wt k c.symbFam_cut_sub_one
  have hw : ∀ R, ContDiff ℝ ∞ (fun X => c.cut R X - 1) := fun R =>
    (c.contDiff_cut R).sub contDiff_const
  obtain ⟨C, hC0, hpt⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ X V,
      B'.Dab Wt s p.1 p.2 (cutP c R g - g) X V ^ 2 ≤
        C * ∑ q ∈ miPairs k, B'.Dab Wt s q.1 q.2 g X V ^ 2 := by
    refine ⟨(2 ^ k * K) ^ 2 * (miPairs k).card, by positivity, fun R hR X V => ?_⟩
    have h1 := abs_Dab_mulX_le B' Wt s (hw R) hg hp X V
    rw [← cutP_sub] at h1
    have hS0 : 0 ≤ dabSum B' Wt s k g X V := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : |B'.Dab Wt s p.1 p.2 (cutP c R g - g) X V| ≤
        2 ^ k * K * dabSum B' Wt s k g X V :=
      h1.trans (by rw [mul_assoc]; gcongr; exact hK R hR X)
    have hCS := sq_sum_le_card_mul_sum_sq (s := miPairs k)
      (f := fun q => |B'.Dab Wt s q.1 q.2 g X V|)
    simp only [sq_abs] at hCS
    calc B'.Dab Wt s p.1 p.2 (cutP c R g - g) X V ^ 2
        = |B'.Dab Wt s p.1 p.2 (cutP c R g - g) X V| ^ 2 := (sq_abs _).symm
      _ ≤ (2 ^ k * K * dabSum B' Wt s k g X V) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = (2 ^ k * K) ^ 2 * dabSum B' Wt s k g X V ^ 2 := by ring
      _ ≤ (2 ^ k * K) ^ 2 * ((miPairs k).card * ∑ q ∈ miPairs k,
            B'.Dab Wt s q.1 q.2 g X V ^ 2) := mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
      _ = _ := by ring
  have hV : ∀ (q : MI × MI) (X : Vel 3), Measurable fun V =>
      ENNReal.ofReal (B'.Dab Wt s q.1 q.2 g X V ^ 2) := fun q X =>
    measurable_slice_sq (continuous_jt_Dab B' Wt s hg q.1 q.2) X
  have hI : ∀ q : MI × MI, Measurable fun X => ENNReal.ofReal (bracket X ^ η) *
      ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s q.1 q.2 g X V ^ 2) := fun q =>
    measurable_YIntegrand (continuous_jt_Dab B' Wt s hg q.1 q.2) η
  show Tendsto (fun R => ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
    ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (cutP c R g - g) X V ^ 2)) atTop (𝓝 0)
  refine tendsto_lintegral_of_vanish (H := fun X => ENNReal.ofReal C * ∑ q ∈ miPairs k,
    ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s q.1 q.2 g X V ^ 2)) ?_ ?_ ?_
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun q _ => hI q]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun q hq => hfin q hq)
  · filter_upwards [eventually_ge_atTop 1] with R hR X
    calc ENNReal.ofReal (bracket X ^ η) *
          ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (cutP c R g - g) X V ^ 2)
        ≤ ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal C *
            ∑ q ∈ miPairs k, ENNReal.ofReal (B'.Dab Wt s q.1 q.2 g X V ^ 2) := by
          gcongr with V
          rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => sq_nonneg _),
            ← ENNReal.ofReal_mul hC0]
          exact ENNReal.ofReal_le_ofReal (hpt R hR X V)
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum _ fun q _ => hV q X, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
  · refine Eventually.of_forall fun R X hX => ?_
    have hz : (fun Y => c.cut R Y - 1) =ᶠ[𝓝 X] 0 :=
      (c.cut_eventuallyEq_one hX).mono fun Y h => by simp [h]
    have h0 : ∀ V, B'.Dab Wt s p.1 p.2 (cutP c R g - g) X V = 0 := fun V => by
      have h1 := abs_Dab_mulX_le B' Wt s (hw R) hg hp X V
      rw [← cutP_sub, phiJet_eq_zero Wt k hz, zero_mul, mul_zero] at h1
      exact abs_nonpos_iff.1 h1
    simp [h0]

/-- **`χ_R g → g` in `Y^k_η`**: `‖χ_R g − g‖²_{Y^k_η} → 0` when `g` has finite weighted
`Y_η` norms of all `D_{α,β} g`, `|α| + |β| ≤ k`. -/
theorem tendsto_YkNormSq_cutP_sub (B' : Background) (Wt : SpatialWeight) (s ν η : ℝ) {k : ℕ}
    {g : PhaseFn} (hg : Sm g) (hfin : ∀ q ∈ miPairs k, YNormSq η (B'.Dab Wt s q.1 q.2 g) ≠ ⊤) :
    Tendsto (fun R => B'.YkNormSq Wt s ν k η (cutP c R g - g)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (miPairs k) fun p hp =>
    ENNReal.Tendsto.const_mul (tendsto_YNormSq_Dab_cutP_sub c B' Wt s η hg hfin hp)
      (Or.inr (ENNReal.ofReal_ne_top (r := Background.yCoeff ν k p.1 p.2)))
  simpa [Background.YkNormSq] using h

/-- **`χ_R g → g` in `Y^k_η`** (norm form). -/
theorem tendsto_YkNorm_cutP_sub (B' : Background) (Wt : SpatialWeight) (s ν η : ℝ) {k : ℕ}
    {g : PhaseFn} (hg : Sm g) (hfin : ∀ q ∈ miPairs k, YNormSq η (B'.Dab Wt s q.1 q.2 g) ≠ ⊤) :
    Tendsto (fun R => B'.YkNorm Wt s ν k η (cutP c R g - g)) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_YkNormSq_cutP_sub c B' Wt s ν η hg hfin))
  simpa [Function.comp_def, Background.YkNorm] using h

end Phase

/-! ### 8. The extension principle -/

section Extension

/-- **Extension principle (abstract)**: an inequality `Φ ≤ Ψ` along approximations `u_R` passes
to the limit `f` when `Φ(u_R) → Φ(f)` and `Ψ(u_R) → Ψ(f)`. -/
theorem le_of_tendsto_approx {α : Type*} {Φ Ψ : α → ℝ} {f : α} {u : ℝ → α}
    (hle : ∀ᶠ R in atTop, Φ (u R) ≤ Ψ (u R))
    (hΦ : Tendsto (fun R => Φ (u R)) atTop (𝓝 (Φ f)))
    (hΨ : Tendsto (fun R => Ψ (u R)) atTop (𝓝 (Ψ f))) : Φ f ≤ Ψ f :=
  le_of_tendsto_of_tendsto hΦ hΨ hle

variable (c : XCutoff 3)

/-- **Extension principle for macro fields**: an inequality between functionals that holds on
smooth compactly supported fields holds for every smooth `f` along which both sides are
continuous under the cutoff approximation (e.g. by `tendsto_XnInner_cutM`). -/
theorem macro_le_of_cutoff {Φ Ψ : MacroField → ℝ}
    (hle : ∀ g : MacroField, ContDiff ℝ ∞ g → HasCompactSupport g → Φ g ≤ Ψ g)
    {f : MacroField} (hf : ContDiff ℝ ∞ f)
    (hΦ : Tendsto (fun R => Φ (cutM c R f)) atTop (𝓝 (Φ f)))
    (hΨ : Tendsto (fun R => Ψ (cutM c R f)) atTop (𝓝 (Ψ f))) : Φ f ≤ Ψ f :=
  le_of_tendsto_approx ((eventually_gt_atTop 0).mono fun R hR =>
    hle _ (contDiff_cutM c hf R) (hasCompactSupport_cutM c hR f)) hΦ hΨ

/-- Phase fields with compact support in `X` (any support in `V`). -/
def IsXCompact (g : PhaseFn) : Prop := ∃ ρ : ℝ, ∀ X V, ρ ≤ ‖X‖ → g X V = 0

/-- The spatially cut-off phase field has bounded support in position uniformly over velocity. -/
theorem isXCompact_cutP {R : ℝ} (hR : 0 < R) (g : PhaseFn) : IsXCompact (cutP c R g) :=
  ⟨2 * R, fun _ V hX => cutP_eq_zero c hR g hX V⟩

/-- **Extension principle for phase fields** (cutoff in `X`). -/
theorem phase_le_of_cutoff {Φ Ψ : PhaseFn → ℝ}
    (hle : ∀ g : PhaseFn, PhaseCalc.Sm g → IsXCompact g → Φ g ≤ Ψ g)
    {f : PhaseFn} (hf : PhaseCalc.Sm f)
    (hΦ : Tendsto (fun R => Φ (cutP c R f)) atTop (𝓝 (Φ f)))
    (hΨ : Tendsto (fun R => Ψ (cutP c R f)) atTop (𝓝 (Ψ f))) : Φ f ≤ Ψ f :=
  le_of_tendsto_approx ((eventually_gt_atTop 0).mono fun R hR =>
    hle _ (sm_cutP c hf R) (isXCompact_cutP c hR f)) hΦ hΨ

end Extension

end KineticTheory.Implosion.CutoffDensity
