import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.OscMaxPrinciple
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Extension
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Explicit harmonic barriers in `ℝᴺ × ℝ`

* `laplacian_eq_sum_lines` — on `ℝᴺ × ℝ`, `Δf(p) = Σᵢ ∂²_{xᵢ} f + ∂²_z f` (second derivatives
  along coordinate lines).
* `boxBarrier a h` — the **box barrier**
  `β(x, z) = Πᵢ cos(π xᵢ / 2a) · sinh(κ (h − z)) / sinh(κ h)`, `κ = π √N / 2a`:
  harmonic (`harmonicAt_boxBarrier`), `0 ≤ β ≤ 1` on the closed box `[−a, a]ᴺ × [0, h]`,
  `β = 0` on its lateral faces and on its top, and `β ≥ c > 0` on every smaller box
  (`boxBarrier_ge`). It replaces the paper's `b₁` and `b₃` (harmonic functions with
  discontinuous boundary data): `2 − 2β` is `2` on the sides and `≥ 0` at `z = 0`, and it is
  continuous up to the corners, so the maximum principle applies without exceptional sets.
-/

open Real InnerProductSpace
open scoped Laplacian

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-- The orthonormal basis `(eᵢ, 0)`, `(0, 1)` of `ℝᴺ × ℝ`. -/
def pBasis : OrthonormalBasis (Fin N ⊕ Unit) ℝ P :=
  (EuclideanSpace.basisFun (Fin N) ℝ).prod (OrthonormalBasis.singleton Unit ℝ)

/-- `f(p + t (eᵢ, 0))` in coordinates. -/
theorem ofLp_add_smul_x (p : P) (i : Fin N) (t : ℝ) :
    WithLp.ofLp (p + t • pBasis (Sum.inl i)) =
      ((WithLp.ofLp p).1 + t • EuclideanSpace.single i 1, (WithLp.ofLp p).2) := by
  simp [pBasis, Prod.ext_iff]

/-- `f(p + t (0, 1))` in coordinates. -/
theorem ofLp_add_smul_z (p : P) (t : ℝ) :
    WithLp.ofLp (p + t • pBasis (Sum.inr ())) = ((WithLp.ofLp p).1, (WithLp.ofLp p).2 + t) := by
  simp [pBasis, Prod.ext_iff]

/-- `Δf(p)` as the sum of the second derivatives along the coordinate lines. -/
theorem laplacian_eq_sum_lines {f : P → ℝ} {p : P} (hf : ContDiffAt ℝ 2 f p) :
    Δ f p = ∑ i : Fin N, deriv (deriv fun t : ℝ => f (p + t • pBasis (Sum.inl i))) 0 +
      deriv (deriv fun t : ℝ => f (p + t • pBasis (Sum.inr ()))) 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f pBasis]
  simp only [Fintype.sum_sum_type]
  simp only [iteratedFDeriv_two_eq_deriv_deriv_line hf, Fintype.univ_unit, Finset.sum_singleton]

/-- `(g'' = c)` from explicit first and second derivatives. -/
theorem deriv_deriv_eq_of_hasDerivAt {g g' : ℝ → ℝ} {c : ℝ} (h1 : ∀ t, HasDerivAt g (g' t) t)
    (h2 : HasDerivAt g' c 0) : deriv (deriv g) 0 = c := by
  rw [show deriv g = g' from funext fun t => (h1 t).deriv]; exact h2.deriv

/-- Splitting off the `i`-th factor of a product along the line `x + t eᵢ`. -/
theorem prod_cos_add_single (α : ℝ) (x : E) (i : Fin N) (t : ℝ) :
    ∏ j, cos (α * (x + t • EuclideanSpace.single i 1 : E) j) =
      cos (α * (x i + t)) * ∏ j ∈ Finset.univ.erase i, cos (α * x j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]

/-! ### The box barrier -/

/-- The frequency `α = π / 2a` in `x` of the box barrier. -/
def bxFreq (a : ℝ) : ℝ := π / (2 * a)

/-- The decay rate `κ = α √N` in `z` of the box barrier. -/
def bzRate (N : ℕ) (a : ℝ) : ℝ := bxFreq a * √N

/-- The **box barrier** `Πᵢ cos(α xᵢ) · sinh(κ (h − z)) / sinh(κ h)`. -/
def boxBarrier (N : ℕ) (a h : ℝ) (p : WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)) : ℝ :=
  (∏ i, cos (bxFreq a * (WithLp.ofLp p).1 i)) *
    (sinh (bzRate N a * (h - (WithLp.ofLp p).2)) / sinh (bzRate N a * h))

theorem contDiff_boxBarrier (a h : ℝ) : ContDiff ℝ 2 (boxBarrier N a h) := by
  unfold boxBarrier
  have h1 : ContDiff ℝ 2 fun p : P => (WithLp.ofLp p).1 :=
    (ContinuousLinearMap.fst ℝ E ℝ).contDiff.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).contDiff
  have h2 : ContDiff ℝ 2 fun p : P => (WithLp.ofLp p).2 :=
    (ContinuousLinearMap.snd ℝ E ℝ).contDiff.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).contDiff
  refine ContDiff.mul (contDiff_prod fun i _ => ?_) (ContDiff.div_const ?_ _)
  · exact Real.contDiff_cos.comp (contDiff_const.mul
      ((EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp h1))
  · exact Real.contDiff_sinh.comp (contDiff_const.mul (contDiff_const.sub h2))

theorem continuous_boxBarrier (a h : ℝ) : Continuous (boxBarrier N a h) :=
  (contDiff_boxBarrier a h).continuous

/-- The box barrier is harmonic: `−N α² + κ² = 0`. -/
theorem harmonicAt_boxBarrier (a h : ℝ) (p : P) : HarmonicAt (boxBarrier N a h) p := by
  refine ⟨(contDiff_boxBarrier a h).contDiffAt, Filter.Eventually.of_forall fun q => ?_⟩
  set α := bxFreq a
  set κ := bzRate N a
  set D := sinh (κ * h)
  set x := (WithLp.ofLp q).1
  set z := (WithLp.ofLp q).2
  rw [laplacian_eq_sum_lines (contDiff_boxBarrier a h).contDiffAt]
  have hx : ∀ i : Fin N, deriv (deriv fun t : ℝ => boxBarrier N a h (q + t • pBasis (Sum.inl i))) 0
      = -α ^ 2 * boxBarrier N a h q := by
    intro i
    set K := (∏ j ∈ Finset.univ.erase i, cos (α * x j)) * (sinh (κ * (h - z)) / D)
    have hg : (fun t : ℝ => boxBarrier N a h (q + t • pBasis (Sum.inl i))) =
        fun t => cos (α * (x i + t)) * K := by
      funext t
      simp only [boxBarrier, ofLp_add_smul_x, prod_cos_add_single, K, x, z, α, κ, D]
      ring
    have hq : boxBarrier N a h q = cos (α * x i) * K := by
      simp only [boxBarrier, K, x, z, α, κ, D]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; ring
    rw [hg, hq]
    refine deriv_deriv_eq_of_hasDerivAt (g' := fun t => -sin (α * (x i + t)) * α * K) (fun t => ?_) ?_
    · exact ((((hasDerivAt_id' t).const_add (x i)).const_mul α).cos.mul_const K).congr_deriv
        (by ring)
    · exact (((((hasDerivAt_id' (0 : ℝ)).const_add (x i)).const_mul α).sin.neg.mul_const
        α).mul_const K).congr_deriv (by simp only [add_zero]; ring)
  have hz : deriv (deriv fun t : ℝ => boxBarrier N a h (q + t • pBasis (Sum.inr ()))) 0
      = κ ^ 2 * boxBarrier N a h q := by
    set C := ∏ j, cos (α * x j)
    have hg : (fun t : ℝ => boxBarrier N a h (q + t • pBasis (Sum.inr ()))) =
        fun t => C * (sinh (κ * (h - z - t)) / D) := by
      funext t
      simp only [boxBarrier, ofLp_add_smul_z, C, x, z, α, κ, D, sub_sub]
    have hq : boxBarrier N a h q = C * (sinh (κ * (h - z)) / D) := rfl
    rw [hg, hq]
    refine deriv_deriv_eq_of_hasDerivAt
      (g' := fun t => C * (-(cosh (κ * (h - z - t)) * κ) / D)) (fun t => ?_) ?_
    · exact (((((hasDerivAt_id' t).const_sub (h - z)).const_mul κ).sinh.div_const D).const_mul
        C).congr_deriv (by ring)
    · exact ((((((hasDerivAt_id' (0 : ℝ)).const_sub (h - z)).const_mul κ).cosh.mul_const
        κ).neg.div_const D).const_mul C).congr_deriv (by rw [sub_zero]; ring)
  rw [Finset.sum_congr rfl fun i _ => hx i, hz, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hκ : κ ^ 2 = N * α ^ 2 := by
    simp only [κ, bzRate, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), α]; ring
  rw [hκ]; simp only [Pi.zero_apply]; ring

/-- `cos(α xᵢ) ∈ [0, 1]` for `|xᵢ| ≤ a`. -/
theorem cos_bxFreq_nonneg {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : |s| ≤ a) : 0 ≤ cos (bxFreq a * s) := by
  apply Real.cos_nonneg_of_mem_Icc
  have h1 : |bxFreq a * s| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos (by unfold bxFreq; positivity), bxFreq]
    calc π / (2 * a) * |s| ≤ π / (2 * a) * a := by gcongr
      _ = π / 2 := by field_simp
  constructor <;> linarith [abs_le.1 h1]

/-- `cos(α xᵢ) = 0` for `|xᵢ| = a`. -/
theorem cos_bxFreq_eq_zero {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : |s| = a) : cos (bxFreq a * s) = 0 := by
  rcases abs_eq ha.le |>.1 hs with h | h <;> rw [h]
  · rw [bxFreq, show π / (2 * a) * a = π / 2 by field_simp, cos_pi_div_two]
  · rw [bxFreq, show π / (2 * a) * -a = -(π / 2) by field_simp, cos_neg, cos_pi_div_two]

theorem bzRate_pos (hN : 0 < N) {a : ℝ} (ha : 0 < a) : 0 < bzRate N a := by
  unfold bzRate bxFreq; have : (0 : ℝ) < √N := by positivity
  positivity

/-- `0 ≤ β ≤ 1` on the closed box `[−a, a]ᴺ × [0, h]`. -/
theorem boxBarrier_mem_Icc (hN : 0 < N) {a h : ℝ} (ha : 0 < a) (hh : 0 < h) {p : P}
    (hx : ∀ i, |(WithLp.ofLp p).1 i| ≤ a) (hz0 : 0 ≤ (WithLp.ofLp p).2) (hzh : (WithLp.ofLp p).2 ≤ h) :
    0 ≤ boxBarrier N a h p ∧ boxBarrier N a h p ≤ 1 := by
  have hκ := bzRate_pos hN ha
  have hD : 0 < sinh (bzRate N a * h) := Real.sinh_pos_iff.2 (by positivity)
  have hS0 : 0 ≤ sinh (bzRate N a * (h - (WithLp.ofLp p).2)) :=
    Real.sinh_nonneg_iff.2 (mul_nonneg hκ.le (by linarith))
  have hS1 : sinh (bzRate N a * (h - (WithLp.ofLp p).2)) ≤ sinh (bzRate N a * h) :=
    Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left (by linarith) hκ.le)
  have hC0 : 0 ≤ ∏ i, cos (bxFreq a * (WithLp.ofLp p).1 i) :=
    Finset.prod_nonneg fun i _ => cos_bxFreq_nonneg ha (hx i)
  have hC1 : ∏ i, cos (bxFreq a * (WithLp.ofLp p).1 i) ≤ 1 :=
    Finset.prod_le_one (fun i _ => cos_bxFreq_nonneg ha (hx i)) fun i _ => cos_le_one _
  have hq0 : 0 ≤ sinh (bzRate N a * (h - (WithLp.ofLp p).2)) / sinh (bzRate N a * h) :=
    div_nonneg hS0 hD.le
  have hq1 : sinh (bzRate N a * (h - (WithLp.ofLp p).2)) / sinh (bzRate N a * h) ≤ 1 :=
    (div_le_one hD).2 hS1
  exact ⟨mul_nonneg hC0 hq0, mul_le_one₀ hC1 hq0 hq1⟩

/-- `β = 0` on the lateral faces `|xᵢ| = a`. -/
theorem boxBarrier_eq_zero_of_abs_eq {a h : ℝ} (ha : 0 < a) {p : P} {i : Fin N}
    (hi : |(WithLp.ofLp p).1 i| = a) : boxBarrier N a h p = 0 := by
  unfold boxBarrier
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (cos_bxFreq_eq_zero ha hi), zero_mul]

/-- `β = 0` on the top `z = h`. -/
theorem boxBarrier_eq_zero_of_top {a h : ℝ} {p : P} (hz : (WithLp.ofLp p).2 = h) :
    boxBarrier N a h p = 0 := by
  simp only [boxBarrier, hz, sub_self, mul_zero, Real.sinh_zero, zero_div]

/-- The positive constant `cos(π a'/2a)ᴺ sinh(κ (h − h'))/sinh(κ h)`. -/
def boxBarrierLow (N : ℕ) (a h a' h' : ℝ) : ℝ :=
  cos (bxFreq a * a') ^ N * (sinh (bzRate N a * (h - h')) / sinh (bzRate N a * h))

theorem boxBarrierLow_pos (hN : 0 < N) {a h a' h' : ℝ} (ha : 0 < a) (ha' : 0 ≤ a') (haa : a' < a)
    (hhh : h' < h) (hh' : 0 ≤ h') : 0 < boxBarrierLow N a h a' h' := by
  have hκ := bzRate_pos hN ha
  unfold boxBarrierLow
  have hc : 0 < cos (bxFreq a * a') := by
    apply Real.cos_pos_of_mem_Ioo
    have h1 : bxFreq a * a' < π / 2 := by
      rw [bxFreq, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.pi_pos]
    constructor <;> nlinarith [Real.pi_pos, show 0 ≤ bxFreq a * a' from
      mul_nonneg (by unfold bxFreq; positivity) ha']
  have h1 : 0 < sinh (bzRate N a * (h - h')) := Real.sinh_pos_iff.2 (by nlinarith)
  have h2 : 0 < sinh (bzRate N a * h) := Real.sinh_pos_iff.2 (by nlinarith)
  positivity

/-- **Lower bound**: `β ≥ cos(α a')ᴺ sinh(κ (h − h'))/sinh(κ h) > 0` on `[−a', a']ᴺ × [0, h']`. -/
theorem boxBarrier_ge (hN : 0 < N) {a h a' h' : ℝ} (ha : 0 < a) (hh : 0 < h) (haa : a' ≤ a)
    (hh' : h' ≤ h)
    {p : P} (hx : ∀ i, |(WithLp.ofLp p).1 i| ≤ a') (hz : (WithLp.ofLp p).2 ≤ h') :
    boxBarrierLow N a h a' h' ≤ boxBarrier N a h p := by
  have hκ := bzRate_pos hN ha
  have hα : 0 < bxFreq a := by unfold bxFreq; positivity
  unfold boxBarrierLow boxBarrier
  have hcos : ∀ i, cos (bxFreq a * a') ≤ cos (bxFreq a * (WithLp.ofLp p).1 i) := by
    intro i
    rw [← Real.cos_abs (bxFreq a * (WithLp.ofLp p).1 i), abs_mul, abs_of_pos hα]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · calc bxFreq a * a' ≤ bxFreq a * a := by gcongr
        _ ≤ π := by rw [bxFreq, show π / (2 * a) * a = π / 2 by field_simp]; linarith [Real.pi_pos]
    · exact mul_le_mul_of_nonneg_left (hx i) hα.le
  have ha' : 0 ≤ a' := (abs_nonneg _).trans (hx ⟨0, hN⟩)
  have hc0 : 0 ≤ cos (bxFreq a * a') := cos_bxFreq_nonneg ha (by rw [abs_of_nonneg ha']; exact haa)
  have hD : 0 < sinh (bzRate N a * h) := Real.sinh_pos_iff.2 (by positivity)
  have hpow : cos (bxFreq a * a') ^ N ≤ ∏ i, cos (bxFreq a * (WithLp.ofLp p).1 i) := by
    rw [← Fin.prod_const]
    exact Finset.prod_le_prod (fun _ _ => hc0) fun i _ => hcos i
  have hS : sinh (bzRate N a * (h - h')) ≤ sinh (bzRate N a * (h - (WithLp.ofLp p).2)) :=
    Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left (by linarith) hκ.le)
  have hS0 : 0 ≤ sinh (bzRate N a * (h - h')) :=
    Real.sinh_nonneg_iff.2 (mul_nonneg hκ.le (by linarith))
  exact mul_le_mul hpow (div_le_div_of_nonneg_right hS hD.le) (div_nonneg hS0 hD.le)
    ((pow_nonneg hc0 _).trans hpow)

/-! ### The lateral barrier -/

/-- The **lateral barrier** `exp(α(σ xᵢ − s)) cos(α(z − m))` (`σ = ±1`): harmonic, it decays
exponentially away from the face `σ xᵢ = s` of a slab `|z − m| < π/2α`. It replaces the paper's
`b₂` (Step 5 of Lemma 6). -/
def sideBarrier (N : ℕ) (i : Fin N) (σ α s m : ℝ) (p : WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)) :
    ℝ :=
  exp (α * (σ * (WithLp.ofLp p).1 i - s)) * cos (α * ((WithLp.ofLp p).2 - m))

theorem contDiff_sideBarrier (i : Fin N) (σ α s m : ℝ) :
    ContDiff ℝ 2 (sideBarrier N i σ α s m) := by
  unfold sideBarrier
  have h1 : ContDiff ℝ 2 fun p : P => (WithLp.ofLp p).1 :=
    (ContinuousLinearMap.fst ℝ E ℝ).contDiff.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).contDiff
  have h2 : ContDiff ℝ 2 fun p : P => (WithLp.ofLp p).2 :=
    (ContinuousLinearMap.snd ℝ E ℝ).contDiff.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).contDiff
  exact (Real.contDiff_exp.comp (contDiff_const.mul ((contDiff_const.mul
    ((EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp h1)).sub contDiff_const))).mul
    (Real.contDiff_cos.comp (contDiff_const.mul (h2.sub contDiff_const)))

/-- The lateral barrier is harmonic (`σ² = 1`). -/
theorem harmonicAt_sideBarrier (i : Fin N) {σ : ℝ} (hσ : σ ^ 2 = 1) (α s m : ℝ) (p : P) :
    HarmonicAt (sideBarrier N i σ α s m) p := by
  refine ⟨(contDiff_sideBarrier i σ α s m).contDiffAt, Filter.Eventually.of_forall fun q => ?_⟩
  set x := (WithLp.ofLp q).1
  set z := (WithLp.ofLp q).2
  rw [laplacian_eq_sum_lines (contDiff_sideBarrier i σ α s m).contDiffAt]
  have hx : ∀ j : Fin N, deriv (deriv fun t : ℝ =>
      sideBarrier N i σ α s m (q + t • pBasis (Sum.inl j))) 0 =
      if j = i then α ^ 2 * sideBarrier N i σ α s m q else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl]
      set K := cos (α * (z - m))
      have hg : (fun t : ℝ => sideBarrier N j σ α s m (q + t • pBasis (Sum.inl j))) =
          fun t => exp (α * (σ * (x j + t) - s)) * K := by
        funext t; simp only [sideBarrier, ofLp_add_smul_x, K, x, z]; simp
      rw [hg]
      refine deriv_deriv_eq_of_hasDerivAt
        (g' := fun t => exp (α * (σ * (x j + t) - s)) * (α * σ) * K) (fun t => ?_) ?_
      · exact (((((hasDerivAt_id' t).const_add (x j)).const_mul σ).sub_const s).const_mul
          α).exp.mul_const K |>.congr_deriv (by ring)
      · refine (((((((hasDerivAt_id' (0 : ℝ)).const_add (x j)).const_mul σ).sub_const s).const_mul
          α).exp.mul_const (α * σ)).mul_const K).congr_deriv ?_
        simp only [sideBarrier, add_zero, K, x, z]
        linear_combination (α ^ 2 * exp (α * (σ * (WithLp.ofLp q).1 j - s)) *
          cos (α * ((WithLp.ofLp q).2 - m))) * hσ
    · rw [if_neg hji]
      have hg : (fun t : ℝ => sideBarrier N i σ α s m (q + t • pBasis (Sum.inl j))) =
          fun _ => sideBarrier N i σ α s m q := by
        funext t
        simp only [sideBarrier, ofLp_add_smul_x, x, z]
        simp [Ne.symm hji]
      rw [hg]; simp
  have hz : deriv (deriv fun t : ℝ => sideBarrier N i σ α s m (q + t • pBasis (Sum.inr ()))) 0
      = -α ^ 2 * sideBarrier N i σ α s m q := by
    set C := exp (α * (σ * x i - s))
    have hg : (fun t : ℝ => sideBarrier N i σ α s m (q + t • pBasis (Sum.inr ()))) =
        fun t => C * cos (α * (z + t - m)) := by
      funext t; simp only [sideBarrier, ofLp_add_smul_z, C, x, z]
    rw [hg]
    refine deriv_deriv_eq_of_hasDerivAt
      (g' := fun t => C * (-sin (α * (z + t - m)) * α)) (fun t => ?_) ?_
    · exact ((((hasDerivAt_id' t).const_add z).sub_const m).const_mul α).cos.const_mul C
        |>.congr_deriv (by ring)
    · refine (((((hasDerivAt_id' (0 : ℝ)).const_add z).sub_const m).const_mul α).sin.neg.mul_const
        α).const_mul C |>.congr_deriv ?_
      simp only [sideBarrier, add_zero, C, x, z]; ring
  rw [Finset.sum_congr rfl fun j _ => hx j, Finset.sum_ite_eq' Finset.univ i, if_pos
    (Finset.mem_univ _), hz]
  simp only [Pi.zero_apply]; ring

end CaffarelliVasseur2010
