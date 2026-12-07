import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Theorem92.FixedPointConv
import PDEResearchLib.KineticTheory.Implosion.Spaces.MacroLimit
import PDEResearchLib.Toolkit.Calculus.Gluing.JointBorel
import PDEResearchLib.Toolkit.Calculus.Gluing.LocalSmoothSeries

/-!
# The limit of the fixed-point iteration, extended smoothly to `s < 0`

For the iteration `Ŵⁿ` (`MacroStability.FPIter`, `Ŵ⁰ = 0`) with increments `Dₙ = Ŵⁿ⁺¹ − Ŵⁿ`
(`FPIter.incr`, smooth on `ℝ × ℝ³` but controlled only for `s ≥ 0`):

* `FPIter.jet n j = ∂ₛʲDₙ(0, ·)`; `FPIter.JetBounds`: geometric bounds of their `X`-derivatives on
  the balls `‖X‖ ≤ j` (from `FPIter.jet_decay`);
* `FPIter.scale`: the Borel scales `εⱼ`, diagonal in the jet bounds and in the input bounds
  `C_b(2K, j, 0)`, `K ≤ j` (`scale_mul_c_le`, `scale_mul_Cb_le`); `FPIter.scalesOK`;
* `FPIter.G n`: the joint Borel series of the jets of `Dₙ`; `FPIter.ext n`: `Dₙ` for `s ≥ 0`,
  `Gₙ` for `s < 0`, smooth (`contDiff_ext`, gluing with matching jets);
* `FPIter.locSummable_ext`: the `Ẽₙ` have locally summable derivative bounds (geometric decay on
  `s ≥ 0`, Borel bounds on `s < 0`, a double series `summable_tsum_of_nonneg_fpe`);
* `FPIter.Winf = Σₙ Ẽₙ`, smooth (`contDiff_Winf`); on `s ≥ 0` all its derivatives are the limits
  of those of `Ŵᴺ` (`tendsto_iteratedFDeriv_Winf`), in particular `dirConv_iterDtW`
  (`∂ₛʲŴᴺ(s) → ∂ₛʲW∞(s)` with all `X`-derivatives, the form of `Spaces/MacroLimit.lean`);
* on `s < 0`: `Winf_neg`, `iteratedFDeriv_slice_Winf_neg` (the Borel series of the jets).
-/

open MeasureTheory Real Set Finset Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ENNReal Nat

noncomputable section

namespace KineticTheory.Implosion

open Toolkit.Calculus

/-! ### Generic facts -/

/-- **Double series of nonnegative terms**: rows summable and the row sums summable give the
column sums summable. -/
theorem summable_tsum_of_nonneg_fpe {a : ℕ → ℕ → ℝ} (h0 : ∀ n j, 0 ≤ a n j)
    (hrow : ∀ j, Summable fun n => a n j) (hcol : Summable fun j => ∑' n, a n j) :
    Summable (fun n => ∑' j, a n j) ∧ ∀ n, Summable fun j => a n j := by
  have hf : Summable (fun q : ℕ × ℕ => a q.2 q.1) :=
    (summable_prod_of_nonneg (fun q => h0 q.2 q.1)).2 ⟨hrow, hcol⟩
  have hg : Summable (fun q : ℕ × ℕ => a q.1 q.2) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.2 hf
  obtain ⟨h1, h2⟩ := (summable_prod_of_nonneg (fun q => h0 q.1 q.2)).1 hg
  exact ⟨h2, h1⟩

/-- **Interchange of a double series** dominated by a nonnegative double series with summable
rows and summable row sums. -/
theorem tsum_comm_of_bound_fpe {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → ℕ → E} {a : ℕ → ℕ → ℝ} (hfa : ∀ n j, ‖f n j‖ ≤ a n j)
    (hrow : ∀ j, Summable fun n => a n j) (hcol : Summable fun j => ∑' n, a n j) :
    ∑' n, ∑' j, f n j = ∑' j, ∑' n, f n j := by
  have h0 : ∀ n j, 0 ≤ a n j := fun n j => (norm_nonneg _).trans (hfa n j)
  have hp : Summable (fun q : ℕ × ℕ => a q.2 q.1) :=
    (summable_prod_of_nonneg (fun q => h0 q.2 q.1)).2 ⟨hrow, hcol⟩
  have hS : Summable (Function.uncurry fun (j n : ℕ) => f n j) :=
    Summable.of_norm_bounded hp fun q => hfa q.2 q.1
  exact hS.tsum_comm

/-- The Borel cutoff. -/
def psiFP : ℝ → ℝ := Classical.choose exists_borelCutoff

/-- `psiFP` is smooth. -/
theorem psiFP_contDiff : ContDiff ℝ ∞ psiFP := (Classical.choose_spec exists_borelCutoff).1

/-- For every `t`, if the absolute value of `t` is bounded above by `1 / 2`, then `psiFP t` equals
one. -/
theorem psiFP_one : ∀ t, |t| ≤ 1 / 2 → psiFP t = 1 :=
  (Classical.choose_spec exists_borelCutoff).2.1

/-- For every `t`, if `1` is bounded above by the absolute value of `t`, then `psiFP t` vanishes.
-/
theorem psiFP_zero : ∀ t, 1 ≤ |t| → psiFP t = 0 :=
  (Classical.choose_spec exists_borelCutoff).2.2

/-- The Borel terms are bounded with all derivatives. -/
theorem exists_bound_borelTerm_fpe {ε : ℝ} (hε : 0 < ε) (j i : ℕ) :
    ∃ B : ℝ, ∀ t, |iteratedDeriv i (borelTerm psiFP ε j) t| ≤ B := by
  have hc : HasCompactSupport (borelTerm psiFP ε j) := by
    have := hasCompactSupport_borelTerm_smul psiFP_zero hε j (1 : ℝ)
    simpa using this
  obtain ⟨B, hB⟩ := ((contDiff_borelTerm psiFP_contDiff ε j).continuous_iteratedFDeriv
    (m := i) (by exact_mod_cast le_top)).bounded_above_of_compact_support (hc.iteratedFDeriv i)
  exact ⟨B, fun t => by
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hB t⟩

namespace MacroStability

variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}
  {H : MacroStability B Q Wt P} {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR Q.γ B.r)} {W1in : MacroField}
  {Fmin : PhaseFn} {Cb : ℕ → ℕ → ℝ → ℝ} {θ : ℝ}

/-! ### Jets and scales -/

/-- The time jets `∂ₛʲDₙ(0, ·)` of the increments. -/
def FPIter.jet (it : H.FPIter δ hR W1in Fmin Cb θ) (n j : ℕ) : Vel 3 → Vel 3 × ℝ × ℝ :=
  fun Y => iteratedDeriv j (fun t => it.incr n (t, Y)) 0

/-- `it.jet n j` is smooth. -/
theorem FPIter.contDiff_jet (it : H.FPIter δ hR W1in Fmin Cb θ) (n j : ℕ) :
    ContDiff ℝ ∞ (it.jet n j) := by
  unfold FPIter.jet
  rw [slice_jet_eq_fpc (it.contDiff_incr n)]
  exact (PDEResLib.contDiff_iteratedFDeriv_apply (it.contDiff_incr n) _ _).comp
    (contDiff_const.prodMk contDiff_id)

/-- Geometric bounds of the jets on the balls `‖X‖ ≤ j`. -/
structure FPIter.JetBounds (it : H.FPIter δ hR W1in Fmin Cb θ) where
  /-- The prefactor in the geometric jet bound for each derivative order and ball radius. -/
  c : ℕ → ℕ → ℝ
  /-- The geometric decay ratio for each derivative order and ball radius. -/
  ρ : ℕ → ℕ → ℝ
  /-- For every `i j`, `c i j` is nonnegative. -/
  c_nonneg : ∀ i j, 0 ≤ c i j
  /-- For every `i j`, `ρ i j` is positive. -/
  ρ_pos : ∀ i j, 0 < ρ i j
  /-- For every `i j`, `ρ i j` is strictly less than `1`. -/
  ρ_lt : ∀ i j, ρ i j < 1
  /-- For every `(i j n : ℕ) (X : Vel 3)`, if the norm of `X` is bounded above by `(j : ℝ)`, then
  the norm of `iteratedFDeriv ℝ i (it.jet n j) X` is bounded above by `c i j * ρ i j ^ n`. -/
  bound : ∀ (i j n : ℕ) (X : Vel 3), ‖X‖ ≤ (j : ℝ) →
    ‖iteratedFDeriv ℝ i (it.jet n j) X‖ ≤ c i j * ρ i j ^ n

/-- If `3 ≤ 2 * P.k` and `0 < δ`, then `it.JetBounds` is nonempty. -/
theorem FPIter.exists_jetBounds (it : H.FPIter δ hR W1in Fmin Cb θ) (hk : 3 ≤ 2 * P.k)
    (hδ : 0 < δ) : Nonempty it.JetBounds := by
  have h := fun i j : ℕ => it.jet_decay hk hδ i j (j : ℝ)
  choose c ρ hρ hρ1 hb using h
  refine ⟨⟨fun i j => |c i j|, ρ, fun i j => abs_nonneg _, hρ, hρ1, fun i j n X hX => ?_⟩⟩
  exact (hb i j n X hX).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
    (pow_nonneg (hρ i j).le n))

/-- The sum controlled by the scale `εⱼ`. -/
def FPIter.scaleSum (it : H.FPIter δ hR W1in Fmin Cb θ) (jb : it.JetBounds) (j : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (j + 1), jb.c i j / (1 - jb.ρ i j)) +
    ∑ K ∈ Finset.range (j + 1), |Cb (2 * K) j 0|

/-- **The Borel scales** `εⱼ = 1/(1 + Aⱼ)`. -/
def FPIter.scale (it : H.FPIter δ hR W1in Fmin Cb θ) (jb : it.JetBounds) (j : ℕ) : ℝ :=
  (1 + it.scaleSum jb j)⁻¹

/-- `it.scaleSum jb j` is nonnegative. -/
theorem FPIter.scaleSum_nonneg (it : H.FPIter δ hR W1in Fmin Cb θ) (jb : it.JetBounds) (j : ℕ) :
    0 ≤ it.scaleSum jb j := by
  unfold FPIter.scaleSum
  refine add_nonneg (Finset.sum_nonneg fun i _ => ?_) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  exact div_nonneg (jb.c_nonneg i j) (by linarith [jb.ρ_lt i j])

/-- `it.scale jb j` is positive. -/
theorem FPIter.scale_pos (it : H.FPIter δ hR W1in Fmin Cb θ) (jb : it.JetBounds) (j : ℕ) :
    0 < it.scale jb j := inv_pos.2 (by linarith [it.scaleSum_nonneg jb j])

/-- `it.scale jb j` is bounded above by `1`. -/
theorem FPIter.scale_le_one (it : H.FPIter δ hR W1in Fmin Cb θ) (jb : it.JetBounds) (j : ℕ) :
    it.scale jb j ≤ 1 := inv_le_one_of_one_le₀ (by linarith [it.scaleSum_nonneg jb j])

/-- If `a ≤ it.scaleSum jb j`, then `it.scale jb j * a` is bounded above by `1`. -/
theorem FPIter.scale_mul_le (it : H.FPIter δ hR W1in Fmin Cb θ) (jb : it.JetBounds) (j : ℕ)
    {a : ℝ} (ha : a ≤ it.scaleSum jb j) : it.scale jb j * a ≤ 1 := by
  have h0 := it.scaleSum_nonneg jb j
  unfold FPIter.scale
  rw [inv_mul_le_iff₀ (by linarith), mul_one]
  linarith

/-- If `i ≤ j`, then `it.scale jb j * (jb.c i j / (1 - jb.ρ i j))` is bounded above by `1`. -/
theorem FPIter.scale_mul_c_le (it : H.FPIter δ hR W1in Fmin Cb θ) (jb : it.JetBounds) {i j : ℕ}
    (hij : i ≤ j) : it.scale jb j * (jb.c i j / (1 - jb.ρ i j)) ≤ 1 := by
  refine it.scale_mul_le jb j ((Finset.single_le_sum (f := fun i => jb.c i j / (1 - jb.ρ i j))
    (fun i _ => div_nonneg (jb.c_nonneg i j) (by linarith [jb.ρ_lt i j]))
    (Finset.mem_range.2 (by omega))).trans (le_add_of_nonneg_right ?_))
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The scales also control the input bounds `C_b(2K, j, 0)`, `K ≤ j` (used for the weighted
norms of `W∞(s)`, `s < 0`). -/
theorem FPIter.scale_mul_Cb_le (it : H.FPIter δ hR W1in Fmin Cb θ) (jb : it.JetBounds)
    {K j : ℕ} (hKj : K ≤ j) : it.scale jb j * |Cb (2 * K) j 0| ≤ 1 := by
  refine it.scale_mul_le jb j ((Finset.single_le_sum (f := fun K => |Cb (2 * K) j 0|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))).trans (le_add_of_nonneg_left ?_))
  exact Finset.sum_nonneg fun i _ => div_nonneg (jb.c_nonneg i j) (by linarith [jb.ρ_lt i j])

/-- `jb.c i j * jb.ρ i j ^ n` is bounded above by `jb.c i j / (1 - jb.ρ i j)`. -/
theorem FPIter.c_le_div (it : H.FPIter δ hR W1in Fmin Cb θ) (jb : it.JetBounds) (i j n : ℕ) :
    jb.c i j * jb.ρ i j ^ n ≤ jb.c i j / (1 - jb.ρ i j) := by
  have h1 : jb.c i j * jb.ρ i j ^ n ≤ jb.c i j :=
    mul_le_of_le_one_right (jb.c_nonneg i j) (pow_le_one₀ (jb.ρ_pos i j).le (jb.ρ_lt i j).le)
  exact h1.trans (le_div_self (jb.c_nonneg i j) (by linarith [jb.ρ_lt i j])
    (by linarith [jb.ρ_pos i j]))

/-- **The scales are admissible** for the jets of every increment. -/
theorem FPIter.scalesOK (it : H.FPIter δ hR W1in Fmin Cb θ) (jb : it.JetBounds) (n : ℕ) :
    BorelScalesOK (it.scale jb) (it.jet n) := by
  refine ⟨fun j => ⟨it.scale_pos jb j, it.scale_le_one jb j⟩, fun R k => ⟨max k ⌈R⌉₊,
    fun j hj i hi X hX => ?_⟩⟩
  have hXj : ‖X‖ ≤ j := by
    rw [mem_ball_zero_iff] at hX
    have h1 : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    have h2 : (⌈R⌉₊ : ℝ) ≤ j := by exact_mod_cast (le_max_right _ _).trans hj
    linarith
  calc it.scale jb j * ‖iteratedFDeriv ℝ i (it.jet n j) X‖
      ≤ it.scale jb j * (jb.c i j / (1 - jb.ρ i j)) :=
        mul_le_mul_of_nonneg_left ((jb.bound i j n X hXj).trans (it.c_le_div jb i j n))
          (it.scale_pos jb j).le
    _ ≤ 1 := it.scale_mul_c_le jb (hi.trans ((le_max_left _ _).trans hj))

/-! ### The extended increments -/

/-- The joint Borel series of the jets of `Dₙ`. -/
def FPIter.G (it : H.FPIter δ hR W1in Fmin Cb θ) (jb : it.JetBounds) (n : ℕ) :
    ℝ × Vel 3 → Vel 3 × ℝ × ℝ :=
  jointBorel psiFP (it.scale jb) (it.jet n)

/-- **The extended increment** `Ẽₙ`: `Dₙ` for `s ≥ 0`, `Gₙ` for `s < 0`. -/
def FPIter.ext (it : H.FPIter δ hR W1in Fmin Cb θ) (jb : it.JetBounds) (n : ℕ)
    (p : ℝ × Vel 3) : Vel 3 × ℝ × ℝ :=
  if 0 ≤ p.1 then it.incr n p else it.G jb n p

/-- `it.G jb n` is smooth. -/
theorem FPIter.contDiff_G (it : H.FPIter δ hR W1in Fmin Cb θ) (jb : it.JetBounds) (n : ℕ) :
    ContDiff ℝ ∞ (it.G jb n) :=
  contDiff_jointBorel psiFP_contDiff psiFP_zero (it.contDiff_jet n) (it.scalesOK jb n)

/-- `iteratedDeriv j (fun t => it.G jb n (t, X)) 0` equals `it.jet n j X`. -/
theorem FPIter.sJets_G (it : H.FPIter δ hR W1in Fmin Cb θ) (jb : it.JetBounds) (n j : ℕ)
    (X : Vel 3) : iteratedDeriv j (fun t => it.G jb n (t, X)) 0 = it.jet n j X :=
  iteratedDeriv_slice_jointBorel_zero psiFP_contDiff psiFP_one psiFP_zero (it.scalesOK jb n) j X

/-- For every `j X`, `iteratedDeriv j (fun t => it.incr n (t, X)) 0` equals `iteratedDeriv j (fun
t => it.G jb n (t, X)) 0`. -/
theorem FPIter.sJets_match (it : H.FPIter δ hR W1in Fmin Cb θ) (jb : it.JetBounds) (n : ℕ) :
    ∀ j X, iteratedDeriv j (fun t => it.incr n (t, X)) 0 =
      iteratedDeriv j (fun t => it.G jb n (t, X)) 0 := fun j X =>
  (it.sJets_G jb n j X).symm

/-- `it.ext jb n` is smooth. -/
theorem FPIter.contDiff_ext (it : H.FPIter δ hR W1in Fmin Cb θ) (jb : it.JetBounds) (n : ℕ) :
    ContDiff ℝ ∞ (it.ext jb n) :=
  contDiff_piecewise_of_sJets (it.contDiff_incr n) (it.contDiff_G jb n) (it.sJets_match jb n)

/-- If `0 ≤ p.1`, then `iteratedFDeriv ℝ k (it.ext jb n) p` equals `iteratedFDeriv ℝ k (it.incr n)
p`. -/
theorem FPIter.iteratedFDeriv_ext_nonneg (it : H.FPIter δ hR W1in Fmin Cb θ)
    (jb : it.JetBounds) (n k : ℕ) {p : ℝ × Vel 3} (hp : 0 ≤ p.1) :
    iteratedFDeriv ℝ k (it.ext jb n) p = iteratedFDeriv ℝ k (it.incr n) p :=
  iteratedFDeriv_piecewise_of_nonneg (it.contDiff_incr n) (it.contDiff_G jb n)
    (it.sJets_match jb n) k hp

/-- If `p.1 < 0`, then `iteratedFDeriv ℝ k (it.ext jb n) p` equals `iteratedFDeriv ℝ k (it.G jb n)
p`. -/
theorem FPIter.iteratedFDeriv_ext_neg (it : H.FPIter δ hR W1in Fmin Cb θ)
    (jb : it.JetBounds) (n k : ℕ) {p : ℝ × Vel 3} (hp : p.1 < 0) :
    iteratedFDeriv ℝ k (it.ext jb n) p = iteratedFDeriv ℝ k (it.G jb n) p :=
  iteratedFDeriv_piecewise_of_neg k hp

/-! ### Locally summable derivative bounds -/

/-- Geometric terms. -/
theorem summable_const_mul_geom_fpe (K r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ => K * r ^ n :=
  (summable_geometric_of_lt_one hr hr1).mul_left K

/-- If `0 ≤ r` and `r < 1`, then `∑' n : ℕ, K * r ^ n` equals `K / (1 - r)`. -/
theorem tsum_const_mul_geom_fpe (K r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, K * r ^ n = K / (1 - r) := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr1, div_eq_mul_inv]

/-- **The extended increments have locally summable derivative bounds.** -/
theorem FPIter.locSummable_ext (it : H.FPIter δ hR W1in Fmin Cb θ) (hk : 3 ≤ 2 * P.k)
    (hδ : 0 < δ) (jb : it.JetBounds) : LocSummableDerivs fun n => it.ext jb n := by
  obtain ⟨A, hA0, hA⟩ := abs_iteratedDeriv_borelTerm_le' psiFP_contDiff psiFP_zero
  intro p₀
  refine ⟨1, one_pos, fun k => ?_⟩
  set R₀ := ‖p₀.2‖ + 1
  set T₀ := |p₀.1| + 1
  obtain ⟨cD, ρD, hρD, hρD1, hD⟩ := it.decay hk hδ k T₀ R₀
  have hsm := fun m : ℕ => it.decay hk hδ m 0 R₀
  choose c2 ρ2 hρ2 hρ21 h2 using hsm
  have hBb := fun i j : ℕ => exists_bound_borelTerm_fpe (it.scale_pos jb j) j i
  choose Bb hBb using hBb
  set J₀ := max (k + 1) ⌈R₀⌉₊
  set e : ℕ → ℕ → ℝ := fun n j => if J₀ ≤ j then
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A i * (it.scale jb j / ((j - i)! : ℝ))) *
        (jb.c (k - i) j * jb.ρ (k - i) j ^ n)
    else ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * |Bb i j| *
        (|c2 (k - i + j)| * ρ2 (k - i + j) ^ n) with he
  have hsc : ∀ j, 0 < it.scale jb j := it.scale_pos jb
  have he0 : ∀ n j, 0 ≤ e n j := by
    intro n j
    simp only [he]
    split_ifs
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (hA0 i) (div_nonneg (hsc j).le (by positivity))))
        (mul_nonneg (jb.c_nonneg _ _) (pow_nonneg (jb.ρ_pos _ _).le _))
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity)
        (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (pow_nonneg (hρ2 _).le _))
  have hrow : ∀ j, Summable fun n => e n j := by
    intro j
    simp only [he]
    split_ifs
    · refine summable_sum fun i _ => ?_
      simp_rw [← mul_assoc]
      exact summable_const_mul_geom_fpe _ _ (jb.ρ_pos _ _).le (jb.ρ_lt _ _)
    · refine summable_sum fun i _ => ?_
      simp_rw [← mul_assoc]
      exact summable_const_mul_geom_fpe _ _ (hρ2 _).le (hρ21 _)
  set S : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hA0 i)
  have hcolle : ∀ j, J₀ ≤ j → ∑' n, e n j ≤ S / ((j - k)! : ℝ) := by
    intro j hj
    simp only [he, if_pos hj]
    rw [Summable.tsum_finsetSum fun i _ => by
      simp_rw [← mul_assoc]
      exact summable_const_mul_geom_fpe _ _ (jb.ρ_pos _ _).le (jb.ρ_lt _ _)]
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hkj : k - i ≤ j := by omega
    simp_rw [← mul_assoc]
    rw [tsum_const_mul_geom_fpe _ _ (jb.ρ_pos _ _).le (jb.ρ_lt _ _)]
    have h1 := it.scale_mul_c_le jb hkj
    have hfac : ((j - k)! : ℝ) ≤ ((j - i)! : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
    have hf0 : (0 : ℝ) < ((j - k)! : ℝ) := by positivity
    have hCA : 0 ≤ (k.choose i : ℝ) * A i := mul_nonneg (by positivity) (hA0 i)
    calc (k.choose i : ℝ) * A i * (it.scale jb j / ((j - i)! : ℝ)) * jb.c (k - i) j /
          (1 - jb.ρ (k - i) j)
        = (k.choose i : ℝ) * A i / ((j - i)! : ℝ) *
          (it.scale jb j * (jb.c (k - i) j / (1 - jb.ρ (k - i) j))) := by ring
      _ ≤ (k.choose i : ℝ) * A i / ((j - i)! : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hCA (by positivity))
      _ ≤ (k.choose i : ℝ) * A i / ((j - k)! : ℝ) := by
          rw [mul_one]; exact div_le_div_of_nonneg_left hCA hf0 hfac
  have hcol : Summable fun j => ∑' n, e n j := by
    set m : ℕ → ℝ := fun j => if J₀ ≤ j then S / ((j - k)! : ℝ) else ∑' n, e n j
    have hm : Summable m := by
      rw [← summable_nat_add_iff J₀]
      have e1 : (fun j => m (j + J₀)) = fun j => S / ((j + J₀ - k)! : ℝ) := by
        funext j; simp only [m, if_pos (by omega : J₀ ≤ j + J₀)]
      rw [e1]
      have hJ : k + 1 ≤ J₀ := le_max_left _ _
      have h := (summable_nat_add_iff (J₀ - (k + 1))).2 (summable_inv_factorial_sub S k)
      convert h using 2 with j
      congr 3
      omega
    refine Summable.of_nonneg_of_le (fun j => tsum_nonneg fun n => he0 n j) (fun j => ?_) hm
    simp only [m]
    split_ifs with hj
    · exact hcolle j hj
    · exact le_rfl
  obtain ⟨hsumN, hsumJ⟩ := summable_tsum_of_nonneg_fpe he0 hrow hcol
  refine ⟨fun n => cD * ρD ^ n + ∑' j, e n j,
    (summable_const_mul_geom_fpe cD ρD hρD.le hρD1).add hsumN, fun n p hp => ?_⟩
  have hdist := mem_ball.1 hp
  rw [Prod.dist_eq] at hdist
  have hp1 : |p.1| ≤ T₀ := by
    have h := (le_max_left _ _).trans_lt hdist
    rw [Real.dist_eq] at h
    have := abs_sub_abs_le_abs_sub p.1 p₀.1
    simp only [T₀]; linarith
  have hp2 : ‖p.2‖ ≤ R₀ := by
    have h := (le_max_right _ _).trans_lt hdist
    rw [dist_eq_norm] at h
    have := norm_sub_norm_le p.2 p₀.2
    simp only [R₀]; linarith
  have hte : 0 ≤ ∑' j, e n j := tsum_nonneg fun j => he0 n j
  by_cases hs : 0 ≤ p.1
  · rw [it.iteratedFDeriv_ext_nonneg jb n k hs]
    have := hD n p ⟨hs, (le_abs_self _).trans hp1, hp2⟩
    linarith
  · rw [it.iteratedFDeriv_ext_neg jb n k (not_le.1 hs)]
    unfold FPIter.G
    rw [iteratedFDeriv_jointBorel psiFP_contDiff psiFP_zero (it.contDiff_jet n)
      (it.scalesOK jb n)]
    refine (tsum_of_norm_bounded (hsumJ n).hasSum fun j => ?_).trans
      (le_add_of_nonneg_left (by
        have := pow_nonneg hρD.le n
        have h0 : 0 ≤ cD * ρD ^ n := by
          have := hD n (0, 0) ⟨le_rfl, by positivity, by simp [R₀]; positivity⟩
          exact (norm_nonneg _).trans this
        exact h0))
    refine (norm_iteratedFDeriv_borelTermSmul_le psiFP_contDiff _ j (it.contDiff_jet n j) k
      p).trans ?_
    simp only [he]
    split_ifs with hj
    · refine Finset.sum_le_sum fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hij : i < j := lt_of_lt_of_le (Nat.lt_succ_of_le hik) ((le_max_left _ _).trans hj)
      have hXj : ‖p.2‖ ≤ j := by
        have h1 : R₀ ≤ (⌈R₀⌉₊ : ℝ) := Nat.le_ceil R₀
        have h2 : (⌈R₀⌉₊ : ℝ) ≤ j := by exact_mod_cast (le_max_right _ _).trans hj
        linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hA _ (hsc j) (it.scale_le_one jb j) i j hij
        p.1) (by positivity)) (jb.bound (k - i) j n p.2 hXj) (norm_nonneg _)
        (mul_nonneg (by positivity) (mul_nonneg (hA0 i) (div_nonneg (hsc j).le (by positivity))))
    · refine Finset.sum_le_sum fun i _ => ?_
      have hj1 := (norm_iteratedFDeriv_slice_jet_le_fpc (it.contDiff_incr n) (k - i) j 0
        p.2).trans (h2 (k - i + j) n (0, p.2) ⟨le_rfl, le_rfl, hp2⟩)
      have hj2 : c2 (k - i + j) * ρ2 (k - i + j) ^ n ≤ |c2 (k - i + j)| * ρ2 (k - i + j) ^ n :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (hρ2 _).le _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((hBb i j p.1).trans (le_abs_self _))
        (by positivity)) (hj1.trans hj2) (norm_nonneg _)
        (mul_nonneg (by positivity) (abs_nonneg _))

/-! ### The limit -/

/-- **The limit of the iteration, extended to `s < 0`**: `W∞ = Σₙ Ẽₙ`. -/
def FPIter.Winf (it : H.FPIter δ hR W1in Fmin Cb θ) (jb : it.JetBounds) : ℝ → MacroField :=
  fun s X => ∑' n, it.ext jb n (s, X)

/-- **`W∞` is smooth on `ℝ × ℝ³`.** -/
theorem FPIter.contDiff_Winf (it : H.FPIter δ hR W1in Fmin Cb θ) (hk : 3 ≤ 2 * P.k)
    (hδ : 0 < δ) (jb : it.JetBounds) : ContDiff ℝ ∞ (jointW (it.Winf jb)) :=
  contDiff_tsum_of_loc (fun n => it.contDiff_ext jb n) (it.locSummable_ext hk hδ jb)

/-- The map `fun p => jointW W p - jointW W' p` equals `jointW W - jointW W'`. -/
theorem jointW_sub_fpe (W W' : ℝ → MacroField) :
    (fun p => jointW W p - jointW W' p) = jointW W - jointW W' := rfl

/-- **Identification on `s ≥ 0`**: every derivative of `W∞` is the limit of those of `Ŵᴺ`. -/
theorem FPIter.tendsto_iteratedFDeriv_Winf (it : H.FPIter δ hR W1in Fmin Cb θ)
    (hk : 3 ≤ 2 * P.k) (hδ : 0 < δ) (jb : it.JetBounds) (k : ℕ) {p : ℝ × Vel 3}
    (hp : 0 ≤ p.1) : Tendsto (fun N => iteratedFDeriv ℝ k (jointW (it.W N)) p) atTop
      (𝓝 (iteratedFDeriv ℝ k (jointW (it.Winf jb)) p)) := by
  have hloc := it.locSummable_ext hk hδ jb
  have hc := fun n => it.contDiff_ext jb n
  have h := (summable_iteratedFDeriv_of_loc hloc k p).hasSum.tendsto_sum_nat
  rw [← iteratedFDeriv_tsum_of_loc hc hloc k p] at h
  refine h.congr fun N => ?_
  have hterm : ∀ n, iteratedFDeriv ℝ k (it.ext jb n) p =
      iteratedFDeriv ℝ k (jointW (it.W (n + 1))) p - iteratedFDeriv ℝ k (jointW (it.W n)) p := by
    intro n
    rw [it.iteratedFDeriv_ext_nonneg jb n k hp]
    show iteratedFDeriv ℝ k (fun q => jointW (it.W (n + 1)) q - jointW (it.W n) q) p = _
    rw [jointW_sub_fpe, iteratedFDeriv_sub_apply
      ((it.contDiff_jointW (n + 1)).contDiffAt.of_le (by exact_mod_cast le_top))
      ((it.contDiff_jointW n).contDiffAt.of_le (by exact_mod_cast le_top))]
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun n => iteratedFDeriv ℝ k (jointW (it.W n)) p)]
  have h0 : jointW (it.W 0) = fun _ => 0 := by
    funext q; simp [jointW, it.W_zero]
  rw [h0, iteratedFDeriv_fun_zero, Pi.zero_apply, sub_zero]

/-- `∂ₛʲW(s)` as the slice of the iterated derivative along `e = (1, 0)`. -/
theorem iterDtW_eq_iteratedFDeriv_fpe {W : ℝ → MacroField} (hW : ContDiff ℝ ∞ (jointW W))
    (j : ℕ) (s : ℝ) :
    iterDtW j W s = fun Y => iteratedFDeriv ℝ j (jointW W) (s, Y) (fun _ => sDir (Vel 3)) :=
  slice_jet_eq_fpc hW j s

/-- The `X`-derivatives of `∂ₛʲW(s)` are derivatives of the joint function:
`Dᵏ[∂ₛʲW(s)](X)(v) = Dᵏ⁺ʲ W(s, X)((0, v₁), …, (0, vₖ), e, …, e)`. -/
theorem iteratedFDeriv_iterDtW_fpe {W : ℝ → MacroField} (hW : ContDiff ℝ ∞ (jointW W))
    (j : ℕ) (s : ℝ) (k : ℕ) (v : Fin k → Vel 3) (X : Vel 3) :
    iteratedFDeriv ℝ k (iterDtW j W s) X v = iteratedFDeriv ℝ (k + j) (jointW W) (s, X)
      (Fin.append (fun r => ContinuousLinearMap.inr ℝ ℝ (Vel 3) (v r)) fun _ => sDir (Vel 3)) := by
  have hh : ContDiff ℝ ∞ fun q => iteratedFDeriv ℝ j (jointW W) q (fun _ => sDir (Vel 3)) :=
    PDEResLib.contDiff_iteratedFDeriv_apply hW j _
  rw [iterDtW_eq_iteratedFDeriv_fpe hW, ← iteratedFDeriv_inr_fpc hh,
    PDEResLib.iteratedFDeriv_iteratedFDeriv_apply (hW.contDiffAt.of_le (mod_cast le_top))]

/-- **Convergence of the time derivatives on `s ≥ 0`** with all `X`-derivatives:
`∂ₛʲŴᴺ(s) → ∂ₛʲW∞(s)` (`DirConv`, the hypothesis of `XnNorm_le_of_dirConv`,
`isMacroRegular_of_dirConv`). -/
theorem FPIter.dirConv_iterDtW (it : H.FPIter δ hR W1in Fmin Cb θ) (hk : 3 ≤ 2 * P.k)
    (hδ : 0 < δ) (jb : it.JetBounds) (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    DirConv (fun N => iterDtW j (it.W N) s) (iterDtW j (it.Winf jb) s) := by
  intro k v X
  simp_rw [iteratedFDeriv_iterDtW_fpe (it.contDiff_jointW _) j s k v X,
    iteratedFDeriv_iterDtW_fpe (it.contDiff_Winf hk hδ jb) j s k v X]
  exact ((ContinuousMultilinearMap.apply ℝ _ _ _).continuous.tendsto _).comp
    (it.tendsto_iteratedFDeriv_Winf hk hδ jb _ (p := (s, X)) hs)

/-- `iterDtW 0 W s` equals `W s`. -/
theorem iterDtW_zero_eq_fpe (W : ℝ → MacroField) (s : ℝ) : iterDtW 0 W s = W s := by
  funext X; simp [iterDtW]

/-- **Convergence of the slices on `s ≥ 0`** with all `X`-derivatives: `Ŵᴺ(s) → W∞(s)`. -/
theorem FPIter.dirConv_slice (it : H.FPIter δ hR W1in Fmin Cb θ) (hk : 3 ≤ 2 * P.k)
    (hδ : 0 < δ) (jb : it.JetBounds) {s : ℝ} (hs : 0 ≤ s) :
    DirConv (fun N => it.W N s) (it.Winf jb s) := by
  have h := it.dirConv_iterDtW hk hδ jb 0 hs
  simp only [iterDtW_zero_eq_fpe] at h
  exact h

/-! ### `W∞` for `s < 0` -/

/-- **The `X`-derivatives of `W∞(s)`, `s < 0`**: the Borel series of the jets,
`Dᵐ_X W∞(s) = Σₙ Σⱼ βⱼ(s) Dᵐ(∂ₛʲDₙ(0, ·))`. -/
theorem FPIter.iteratedFDeriv_slice_Winf_neg (it : H.FPIter δ hR W1in Fmin Cb θ)
    (hk : 3 ≤ 2 * P.k) (hδ : 0 < δ) (jb : it.JetBounds) {s : ℝ} (hs : s < 0) (m : ℕ)
    (X : Vel 3) : iteratedFDeriv ℝ m (it.Winf jb s) X =
      ∑' n, ∑' j, borelTerm psiFP (it.scale jb j) j s • iteratedFDeriv ℝ m (it.jet n j) X := by
  have hloc := it.locSummable_ext hk hδ jb
  -- slices of the joint series
  set L := ContinuousLinearMap.inr ℝ ℝ (Vel 3)
  have hsl : ∀ (F : ℝ × Vel 3 → Vel 3 × ℝ × ℝ), ContDiff ℝ ∞ F → ∀ (k : ℕ) (Y : Vel 3),
      ‖iteratedFDeriv ℝ k (fun Y => F (s, Y)) Y‖ ≤ ‖iteratedFDeriv ℝ k F (s, Y)‖ := by
    intro F hF k Y
    have e : (fun Y => F (s, Y)) = (fun q => F ((s, 0) + q)) ∘ L := by
      funext Y; simp [L]
    have hG : ContDiff ℝ ∞ (fun q => F ((s, 0) + q)) := hF.comp (contDiff_const.add contDiff_id)
    rw [e, L.iteratedFDeriv_comp_right hG Y (by exact_mod_cast le_top),
      iteratedFDeriv_comp_add_left]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ (Vel 3)
    calc ‖iteratedFDeriv ℝ k F ((s, 0) + L Y)‖ * ∏ _i : Fin k, ‖L‖
        ≤ ‖iteratedFDeriv ℝ k F ((s, 0) + L Y)‖ * ∏ _i : Fin k, (1 : ℝ) := by gcongr
      _ = ‖iteratedFDeriv ℝ k F (s, Y)‖ := by simp [L]
  have hlocY : LocSummableDerivs fun n (Y : Vel 3) => it.ext jb n (s, Y) := by
    intro Y₀
    obtain ⟨r, hr, hu⟩ := hloc (s, Y₀)
    refine ⟨r, hr, fun k => ?_⟩
    obtain ⟨u, hus, hub⟩ := hu k
    refine ⟨u, hus, fun n Y hY => (hsl _ (it.contDiff_ext jb n) k Y).trans (hub n _ ?_)⟩
    rw [mem_ball, Prod.dist_eq, dist_self]
    simpa using hY
  have hcY : ∀ n, ContDiff ℝ ∞ fun Y => it.ext jb n (s, Y) := fun n =>
    (it.contDiff_ext jb n).comp (contDiff_const.prodMk contDiff_id)
  rw [show it.Winf jb s = fun Y => ∑' n, it.ext jb n (s, Y) from rfl,
    iteratedFDeriv_tsum_of_loc hcY hlocY m X]
  congr 1
  funext n
  have e : (fun Y => it.ext jb n (s, Y)) = fun Y => jointBorel psiFP (it.scale jb) (it.jet n)
      (s, Y) := by
    funext Y; simp only [FPIter.ext, if_neg (not_le.2 hs)]; rfl
  rw [e, iteratedFDeriv_slice_jointBorel psiFP_contDiff psiFP_zero (it.contDiff_jet n)
    (it.scalesOK jb n) s m X]

/-! ### `W∞` for `s < 0` in terms of its own jets -/

/-- The jets of `Ẽₙ` at `s = 0` are those of `Dₙ`. -/
theorem FPIter.sJets_ext (it : H.FPIter δ hR W1in Fmin Cb θ) (jb : it.JetBounds) (n j : ℕ)
    (Y : Vel 3) : iteratedDeriv j (fun t => it.ext jb n (t, Y)) 0 = it.jet n j Y :=
  iteratedDeriv_slice_piecewise_of_nonneg (it.contDiff_incr n) (it.contDiff_G jb n)
    (it.sJets_match jb n) j le_rfl Y

/-- The jets of the increments have locally summable `X`-derivative bounds. -/
theorem FPIter.locSummable_jet (it : H.FPIter δ hR W1in Fmin Cb θ) (hk : 3 ≤ 2 * P.k)
    (hδ : 0 < δ) (j : ℕ) : LocSummableDerivs fun n => it.jet n j := by
  intro Y₀
  refine ⟨1, one_pos, fun i => ?_⟩
  obtain ⟨c, ρ, hρ, hρ1, h⟩ := it.jet_decay hk hδ i j (‖Y₀‖ + 1)
  refine ⟨fun n => c * ρ ^ n, summable_const_mul_geom_fpe c ρ hρ.le hρ1, fun n Y hY => ?_⟩
  refine h n Y ?_
  have := norm_sub_norm_le Y Y₀
  rw [mem_ball, dist_eq_norm] at hY
  linarith

/-- **The jets of `W∞` at `s = 0`** are the sums of those of the increments, with all
`X`-derivatives. -/
theorem FPIter.iteratedFDeriv_iterDtW_Winf_zero (it : H.FPIter δ hR W1in Fmin Cb θ)
    (hk : 3 ≤ 2 * P.k) (hδ : 0 < δ) (jb : it.JetBounds) (j m : ℕ) (X : Vel 3) :
    iteratedFDeriv ℝ m (iterDtW j (it.Winf jb) 0) X =
      ∑' n, iteratedFDeriv ℝ m (it.jet n j) X := by
  have hloc := it.locSummable_ext hk hδ jb
  have e : iterDtW j (it.Winf jb) 0 = fun Y => ∑' n, it.jet n j Y := by
    funext Y
    show iteratedDeriv j (fun t => ∑' n, it.ext jb n (t, Y)) 0 = _
    rw [iteratedDeriv_slice_tsum_of_loc (fun n => it.contDiff_ext jb n) hloc j 0 Y]
    simp_rw [it.sJets_ext jb]
  rw [e, iteratedFDeriv_tsum_of_loc (fun n => it.contDiff_jet n j)
    (it.locSummable_jet hk hδ j) m X]

/-- **`W∞(s)`, `s < 0`, is the Borel series of its own jets at `s = 0`** (with all
`X`-derivatives): `Dᵐ_X W∞(s) = Σⱼ βⱼ(s) Dᵐ(∂ₛʲW∞(0))`. -/
theorem FPIter.iteratedFDeriv_slice_Winf_neg' (it : H.FPIter δ hR W1in Fmin Cb θ)
    (hk : 3 ≤ 2 * P.k) (hδ : 0 < δ) (jb : it.JetBounds) {s : ℝ} (hs : s < 0) (m : ℕ)
    (X : Vel 3) : iteratedFDeriv ℝ m (it.Winf jb s) X =
      ∑' j, borelTerm psiFP (it.scale jb j) j s •
        iteratedFDeriv ℝ m (iterDtW j (it.Winf jb) 0) X := by
  rw [it.iteratedFDeriv_slice_Winf_neg hk hδ jb hs m X]
  obtain ⟨A, hA0, hA⟩ := abs_iteratedDeriv_borelTerm_le' psiFP_contDiff psiFP_zero
  have hc := fun j : ℕ => it.jet_decay hk hδ m j ‖X‖
  choose c2 ρ2 hρ2 hρ21 h2 using hc
  have hBb := fun j : ℕ => exists_bound_borelTerm_fpe (it.scale_pos jb j) j 0
  choose Bb hBb using hBb
  set J₀ := max (m + 1) ⌈‖X‖⌉₊
  set e : ℕ → ℕ → ℝ := fun n j => if J₀ ≤ j then
      A 0 * (it.scale jb j / ((j - 0)! : ℝ)) * (jb.c m j * jb.ρ m j ^ n)
    else |Bb j| * (|c2 j| * ρ2 j ^ n) with he
  have hsc := it.scale_pos jb
  have hfa : ∀ n j, ‖borelTerm psiFP (it.scale jb j) j s • iteratedFDeriv ℝ m (it.jet n j) X‖ ≤
      e n j := by
    intro n j
    rw [norm_smul, Real.norm_eq_abs]
    simp only [he]
    split_ifs with hj
    · have hXj : ‖X‖ ≤ j := by
        have h1 : ‖X‖ ≤ (⌈‖X‖⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈‖X‖⌉₊ : ℝ) ≤ j := by exact_mod_cast (le_max_right _ _).trans hj
        linarith
      have hb := hA _ (hsc j) (it.scale_le_one jb j) 0 j (by omega) s
      rw [iteratedDeriv_zero] at hb
      exact mul_le_mul hb (jb.bound m j n X hXj) (norm_nonneg _)
        (mul_nonneg (hA0 0) (div_nonneg (hsc j).le (by positivity)))
    · have hb := hBb j s
      rw [iteratedDeriv_zero] at hb
      exact mul_le_mul (hb.trans (le_abs_self _)) ((h2 j n X le_rfl).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (hρ2 j).le _)))
        (norm_nonneg _) (abs_nonneg _)
  have hrow : ∀ j, Summable fun n => e n j := by
    intro j
    simp only [he]
    split_ifs
    · simp_rw [← mul_assoc]
      exact summable_const_mul_geom_fpe _ _ (jb.ρ_pos _ _).le (jb.ρ_lt _ _)
    · simp_rw [← mul_assoc]
      exact summable_const_mul_geom_fpe _ _ (hρ2 _).le (hρ21 _)
  have hcol : Summable fun j => ∑' n, e n j := by
    set mj : ℕ → ℝ := fun j => if J₀ ≤ j then A 0 * (1 ^ j / (j ! : ℝ)) else ∑' n, e n j
    have hm : Summable mj := by
      rw [← summable_nat_add_iff J₀]
      have e1 : (fun j => mj (j + J₀)) = fun j => A 0 * (1 ^ (j + J₀) / ((j + J₀)! : ℝ)) := by
        funext j; simp only [mj, if_pos (by omega : J₀ ≤ j + J₀)]
      rw [e1]
      exact ((summable_nat_add_iff J₀).2 (Real.summable_pow_div_factorial 1)).mul_left _
    refine Summable.of_nonneg_of_le (fun j => tsum_nonneg fun n => ?_) (fun j => ?_) hm
    · exact (norm_nonneg _).trans (hfa n j)
    · simp only [mj]
      split_ifs with hj
      · simp only [he, if_pos hj]
        simp_rw [← mul_assoc]
        rw [tsum_const_mul_geom_fpe _ _ (jb.ρ_pos _ _).le (jb.ρ_lt _ _)]
        have h1 := it.scale_mul_c_le jb (i := m) (j := j) (by omega)
        rw [one_pow, Nat.sub_zero]
        calc A 0 * (it.scale jb j / (j ! : ℝ)) * jb.c m j / (1 - jb.ρ m j)
            = A 0 / (j ! : ℝ) * (it.scale jb j * (jb.c m j / (1 - jb.ρ m j))) := by ring
          _ ≤ A 0 / (j ! : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg (hA0 0) (by positivity))
          _ = A 0 * (1 / (j ! : ℝ)) := by ring
      · exact le_rfl
  rw [tsum_comm_of_bound_fpe hfa hrow hcol]
  congr 1
  funext j
  rw [tsum_const_smul'', it.iteratedFDeriv_iterDtW_Winf_zero hk hδ jb j m X]

end MacroStability

end KineticTheory.Implosion
