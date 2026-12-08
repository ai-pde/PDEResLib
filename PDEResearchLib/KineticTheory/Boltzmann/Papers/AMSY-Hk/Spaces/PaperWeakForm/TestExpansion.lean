import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PaperWeakForm.FromMode
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Torus.Periodic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Torus.Embedding
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Torus.WeakDeriv

/-!
# Paper tests as series of product tests

Every paper test `ψ` is a series of product tests (`exists_productSeries`): after a cutoff in
time and in velocity, `ψ` is a smooth `ℤ⁷`-periodic function of `((t − m)/L, x, v/L)`, and its
Fourier series gives `ψ(t, x, v) = Σ_K χ(t) χ(v) c_K e^{2πi K₀ (t−m)/L} e^{2πi K' · x}
e^{2πi K'' · v / L}`, absolutely convergent with all the bounds of `ProductSeries` because the
coefficients `c_K` decay faster than any power of `⟨K⟩`.

## Main statements

* `IsCollisionTest.mul_exp`: a collision test modulated by `e^{ℓ(v)}`, `ℓ` imaginary;
* `productSeries_of_hasSum`: the assembly of a `ProductSeries` from a complex series of
  modulated product tests;
* `exists_productSeries`.
-/

open MeasureTheory Set Filter PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology ContDiff PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

local notation "V" => Vel 3
local notation "S" => 𝓢(Vel 3, ℂ)

/-! ### Modulated collision tests -/

private theorem norm_exp_of_re_eq_zero {z : ℂ} (hz : z.re = 0) : ‖Complex.exp z‖ = 1 := by
  rw [Complex.norm_exp, hz, Real.exp_zero]

/-- A collision test modulated by `e^{ℓ(v)}`, `ℓ` linear with imaginary values, is a collision
test. -/
theorem IsCollisionTest.mul_exp {χ : V → ℂ} {C₀ C₁ : ℝ} {B : ℝ≥0}
    (h : IsCollisionTest χ C₀ C₁ B) (ℓ : V →L[ℝ] ℂ) (hℓ : ∀ v, (ℓ v).re = 0) :
    IsCollisionTest (fun v => χ v * Complex.exp (ℓ v)) C₀ (C₁ + C₀ * ‖ℓ‖)
      (B + Real.toNNReal (2 * C₁ * ‖ℓ‖ + C₀ * ‖ℓ‖ ^ 2)) := by
  have h₀ : 0 ≤ C₀ := (norm_nonneg _).trans (h.bound 0)
  have h₁ : 0 ≤ C₁ := (norm_nonneg _).trans (h.bound_fderiv 0)
  let e : V → ℂ := fun v => Complex.exp (ℓ v)
  have he (v : V) : HasFDerivAt e (e v • ℓ) v := ℓ.hasFDerivAt.cexp
  have hen (v : V) : ‖e v‖ = 1 := norm_exp_of_re_eq_zero (hℓ v)
  have hD (v : V) : HasFDerivAt (fun v => χ v * e v) (χ v • (e v • ℓ) + e v • fderiv ℝ χ v) v :=
    (h.differentiable v).hasFDerivAt.mul (he v)
  have hDf : fderiv ℝ (fun v => χ v * e v) = fun v => χ v • (e v • ℓ) + e v • fderiv ℝ χ v :=
    funext fun v => (hD v).fderiv
  have hDb (v : V) : ‖χ v • (e v • ℓ) + e v • fderiv ℝ χ v‖ ≤ C₁ + C₀ * ‖ℓ‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, hen, one_mul, one_mul]
    have := mul_le_mul_of_nonneg_right (h.bound v) (norm_nonneg ℓ)
    linarith [h.bound_fderiv v]
  -- Lipschitz bounds for `χ e` and `e`
  have hφL (x y : V) : ‖χ x * e x - χ y * e y‖ ≤ (C₁ + C₀ * ‖ℓ‖) * ‖x - y‖ := by
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun v => χ v * e v) (s := univ)
      (fun v _ => (hD v).differentiableAt) (fun v _ => by rw [hDf]; exact hDb v) convex_univ
      (mem_univ y) (mem_univ x)
    exact this
  have heL (x y : V) : ‖e x - e y‖ ≤ ‖ℓ‖ * ‖x - y‖ := by
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := e) (s := univ)
      (fun v _ => (he v).differentiableAt)
      (fun v _ => by rw [(he v).fderiv, norm_smul, hen, one_mul]) convex_univ
      (mem_univ y) (mem_univ x)
    exact this
  have hLip : LipschitzWith (B + Real.toNNReal (2 * C₁ * ‖ℓ‖ + C₀ * ‖ℓ‖ ^ 2))
      fun v => χ v • (e v • ℓ) + e v • fderiv ℝ χ v := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsplit : (χ x • (e x • ℓ) + e x • fderiv ℝ χ x) - (χ y • (e y • ℓ) + e y • fderiv ℝ χ y) =
        (χ x * e x - χ y * e y) • ℓ + (e x • (fderiv ℝ χ x - fderiv ℝ χ y) +
          (e x - e y) • fderiv ℝ χ y) := by
      ext w
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
      ring
    rw [hsplit]
    have hL := h.lipschitz_fderiv.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at hL
    have hxy := norm_nonneg (x - y)
    calc ‖(χ x * e x - χ y * e y) • ℓ + (e x • (fderiv ℝ χ x - fderiv ℝ χ y) +
          (e x - e y) • fderiv ℝ χ y)‖
        ≤ ‖χ x * e x - χ y * e y‖ * ‖ℓ‖ + (‖e x‖ * ‖fderiv ℝ χ x - fderiv ℝ χ y‖ +
          ‖e x - e y‖ * ‖fderiv ℝ χ y‖) := by
          refine (norm_add_le _ _).trans (add_le_add (norm_smul _ _).le ?_)
          exact (norm_add_le _ _).trans (add_le_add (norm_smul _ _).le (norm_smul _ _).le)
      _ ≤ (C₁ + C₀ * ‖ℓ‖) * ‖x - y‖ * ‖ℓ‖ + (1 * (B * ‖x - y‖) +
          ‖ℓ‖ * ‖x - y‖ * C₁) := by
          rw [hen]
          gcongr
          · exact hφL x y
          · exact heL x y
          · exact h.bound_fderiv y
      _ = _ := by
          rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]
          ring
  refine ⟨fun v => (hD v).differentiableAt, ?_, fun v => ?_, fun v => ?_, ?_⟩
  · rw [hDf]
    exact hLip.continuous
  · rw [norm_mul, hen, mul_one]
    exact h.bound v
  · rw [hDf]
    exact hDb v
  · rw [hDf]
    exact hLip

/-! ### Modulated time tests -/

/-- The modulated time test `χ(t) Re(β e^{iϖt})`. -/
def modTime (χ : ℝ → ℝ) (β : ℂ) (ϖ t : ℝ) : ℝ :=
  χ t * (β * Complex.exp (((ϖ * t : ℝ) : ℂ) * Complex.I)).re

/-- The modulated time factor is smooth. -/
theorem contDiff_modTime {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (β : ℂ) (ϖ : ℝ) :
    ContDiff ℝ ∞ (modTime χ β ϖ) := by
  unfold modTime
  refine hχ.mul (Complex.reCLM.contDiff.comp (contDiff_const.mul
    (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id)).mul contDiff_const))))

/-- The derivative of the modulated time factor. -/
theorem hasDerivAt_modTime {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (β : ℂ) (ϖ t : ℝ) :
    HasDerivAt (modTime χ β ϖ) (deriv χ t * (β * Complex.exp (((ϖ * t : ℝ) : ℂ) *
      Complex.I)).re + χ t * (β * (Complex.exp (((ϖ * t : ℝ) : ℂ) * Complex.I) *
        ((ϖ : ℂ) * Complex.I))).re) t := by
  have h₁ : HasDerivAt (fun t : ℝ => ((ϖ * t : ℝ) : ℂ) * Complex.I) ((ϖ : ℂ) * Complex.I) t := by
    have := (((hasDerivAt_id t).const_mul ϖ).ofReal_comp).mul_const Complex.I
    simpa using this
  have h₂ := (h₁.cexp.const_mul β)
  have h₃ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h₂
  have hd : HasDerivAt χ (deriv χ t) t :=
    ((hχ.differentiable (by simp)) t).hasDerivAt
  exact hd.mul h₃

/-- The modulated time factor is bounded by `‖β‖`. -/
theorem abs_modTime_le {χ : ℝ → ℝ} (h0 : ∀ t, |χ t| ≤ 1) (β : ℂ) (ϖ t : ℝ) :
    |modTime χ β ϖ t| ≤ ‖β‖ := by
  unfold modTime
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (h0 t)).trans ?_
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The derivative of the modulated time factor is bounded by `‖β‖ (C + |ϖ|)`. -/
theorem abs_deriv_modTime_le {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (h0 : ∀ t, |χ t| ≤ 1) {C : ℝ}
    (h1 : ∀ t, |deriv χ t| ≤ C) (β : ℂ) (ϖ t : ℝ) :
    |deriv (modTime χ β ϖ) t| ≤ ‖β‖ * (C + |ϖ|) := by
  rw [(hasDerivAt_modTime hχ β ϖ t).deriv]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have e1 : |(β * Complex.exp (((ϖ * t : ℝ) : ℂ) * Complex.I)).re| ≤ ‖β‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have e2 : |(β * (Complex.exp (((ϖ * t : ℝ) : ℂ) * Complex.I) * ((ϖ : ℂ) * Complex.I))).re| ≤
      ‖β‖ * |ϖ| := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs]
    ring_nf
    rfl
  have hβ := norm_nonneg β
  have hC : 0 ≤ C := (abs_nonneg _).trans (h1 0)
  calc |deriv χ t| * |(β * Complex.exp (((ϖ * t : ℝ) : ℂ) * Complex.I)).re| +
        |χ t| * |(β * (Complex.exp (((ϖ * t : ℝ) : ℂ) * Complex.I) * ((ϖ : ℂ) *
          Complex.I))).re|
      ≤ C * ‖β‖ + 1 * (‖β‖ * |ϖ|) := by
        gcongr
        · exact h1 t
        · exact h0 t
    _ = _ := by ring

/-- The modulated time test as a Schwartz function. -/
def timeTest {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (β : ℂ) (ϖ : ℝ) :
    𝓢(ℝ, ℝ) :=
  HasCompactSupport.toSchwartzMap (f := modTime χ β ϖ)
    (hχc.mono fun t ht => Function.mem_support.2 fun h => ht (by simp [modTime, h]))
    (contDiff_modTime hχ β ϖ)

/-- The time test has compact support. -/
theorem hasCompactSupport_timeTest {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (β : ℂ) (ϖ : ℝ) : HasCompactSupport (timeTest hχ hχc β ϖ) :=
  hχc.mono fun t ht => Function.mem_support.2 fun h => ht (by simp [timeTest, modTime, h])

/-- The time test as a function. -/
theorem coe_timeTest {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (β : ℂ)
    (ϖ : ℝ) : (timeTest hχ hχc β ϖ : ℝ → ℝ) = modTime χ β ϖ := rfl

/-- The time test is supported in `(−∞, T)`. -/
theorem tsupport_timeTest_subset {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (β : ℂ) (ϖ : ℝ) : tsupport (timeTest hχ hχc β ϖ) ⊆ tsupport χ :=
  closure_mono fun t ht => Function.mem_support.2 fun h => ht (by simp [coe_timeTest, modTime, h])

/-! ### Assembly of a series of product tests -/

private theorem re_mul_split (α Z : ℂ) :
    (α * Z).re = α.re * Z.re + (-Complex.I * α).re * (Complex.I * Z).re := by
  simp [Complex.mul_re]
  ring

/-- A complex series of modulated product tests `χ(t) βₖ e^{iϖₖt} e_{-nₖ}(x) φₖ(v)` with
summable bounds is a series of product tests, indexed by two copies of the index set (real and
imaginary parts of the time factor). -/
def productSeries_of_hasSum {T : ℝ} {ψ : ℝ → V → V → ℝ} {κ : Type*} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχT : tsupport χ ⊆ Iio T) {C : ℝ}
    (h0 : ∀ t, |χ t| ≤ 1) (h1 : ∀ t, |deriv χ t| ≤ C)
    (n : κ → Fin 3 → ℤ) (β : κ → ℂ) (ϖ : κ → ℝ) (φ : κ → S) (A : κ → ℝ≥0)
    (hφ : ∀ K, IsCollisionTest (φ K) (A K) (A K) (A K))
    (hτ : ∀ K v, ‖transportTest (n K) (φ K) v‖ ≤ A K)
    (hsum : Summable fun K => ‖β K‖ * (1 + C + |ϖ K|) * A K)
    (hψ : ∀ t x v, HasSum (fun K => (χ t : ℂ) * (β K * Complex.exp (((ϖ K * t : ℝ) : ℂ) *
      Complex.I)) * (planeWave (n K) x * φ K v)) (ψ t x v : ℂ)) :
    ProductSeries T ψ (κ ⊕ κ) where
  n := Sum.elim n n
  η := Sum.elim (fun K => timeTest hχ hχc (β K) (ϖ K))
    (fun K => timeTest hχ hχc (-Complex.I * β K) (ϖ K))
  φ := Sum.elim φ fun K => Complex.I • φ K
  E := Sum.elim (fun K => ‖β K‖ * (1 + C + |ϖ K|)) (fun K => ‖β K‖ * (1 + C + |ϖ K|))
  A := Sum.elim A A
  hasCompactSupport i := by
    cases i <;> exact hasCompactSupport_timeTest hχ hχc _ _
  tsupport_subset i := by
    cases i <;> exact (tsupport_timeTest_subset hχ hχc _ _).trans hχT
  summable := (HasSum.sum (f := Sum.elim (fun K => ‖β K‖ * (1 + C + |ϖ K|) * A K)
    (fun K => ‖β K‖ * (1 + C + |ϖ K|) * A K)) hsum.hasSum hsum.hasSum).summable.congr
      fun i => by cases i <;> rfl
  bound i t := by
    have hC : 0 ≤ C := (abs_nonneg _).trans (h1 0)
    cases i with
    | inl K =>
      refine (abs_modTime_le h0 (β K) (ϖ K) t).trans ?_
      exact le_mul_of_one_le_right (norm_nonneg _) (by linarith [abs_nonneg (ϖ K)])
    | inr K =>
      refine (abs_modTime_le h0 _ (ϖ K) t).trans ?_
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact le_mul_of_one_le_right (norm_nonneg _) (by linarith [abs_nonneg (ϖ K)])
  bound_deriv i t := by
    cases i with
    | inl K =>
      refine (abs_deriv_modTime_le hχ h0 h1 (β K) (ϖ K) t).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    | inr K =>
      refine (abs_deriv_modTime_le hχ h0 h1 _ (ϖ K) t).trans ?_
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  test i := by
    cases i with
    | inl K => exact hφ K
    | inr K =>
      exact ((hφ K).const_mul Complex.I).mono (by simp) (by simp) (by simp)
  bound_transport i v := by
    cases i with
    | inl K => exact hτ K v
    | inr K =>
      change ‖transportTest (n K) (Complex.I • φ K) v‖ ≤ A K
      rw [transportTest_smul, smul_apply, norm_smul, Complex.norm_I, one_mul]
      exact hτ K v
  hasSum t x v := by
    let a (K : κ) : ℝ := modTime χ (β K) (ϖ K) t * (planeWave (n K) x * φ K v).re
    let b (K : κ) : ℝ := modTime χ (-Complex.I * β K) (ϖ K) t *
      (planeWave (n K) x * (Complex.I * φ K v)).re
    have hE (K : κ) : 0 ≤ ‖β K‖ * (1 + C + |ϖ K|) * A K := by
      have hC : 0 ≤ C := (abs_nonneg _).trans (h1 0)
      positivity
    have hpw (K : κ) {z : ℂ} (hz : ‖z‖ ≤ A K) : ‖(planeWave (n K) x * z).re‖ ≤ A K := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_planeWave, one_mul]
      exact hz
    have hC : 0 ≤ C := (abs_nonneg _).trans (h1 0)
    have h1C (K : κ) : ‖β K‖ ≤ ‖β K‖ * (1 + C + |ϖ K|) :=
      le_mul_of_one_le_right (norm_nonneg _) (by linarith [abs_nonneg (ϖ K)])
    have ha : Summable a := hsum.of_norm_bounded fun K => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul ((abs_modTime_le h0 _ _ t).trans (h1C K)) (hpw K ((hφ K).bound v))
        (norm_nonneg _) (by positivity)
    have hb : Summable b := hsum.of_norm_bounded fun K => by
      rw [norm_mul, Real.norm_eq_abs]
      refine mul_le_mul ((abs_modTime_le h0 _ _ t).trans ?_) (hpw K ?_)
        (norm_nonneg _) (by positivity)
      · rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
        exact h1C K
      · rw [norm_mul, Complex.norm_I, one_mul]
        exact (hφ K).bound v
    have hab : HasSum (fun K => a K + b K) (ψ t x v) := by
      have h := Complex.reCLM.hasSum (hψ t x v)
      simp only [Complex.reCLM_apply, Complex.ofReal_re] at h
      refine h.congr_fun fun K => ?_
      simp only [a, b, modTime]
      rw [show (χ t : ℂ) * (β K * Complex.exp (((ϖ K * t : ℝ) : ℂ) * Complex.I)) *
          (planeWave (n K) x * φ K v) = (χ t : ℂ) * ((β K * Complex.exp (((ϖ K * t : ℝ) : ℂ) *
            Complex.I)) * (planeWave (n K) x * φ K v)) by ring, Complex.re_ofReal_mul,
        re_mul_split (β K * Complex.exp (((ϖ K * t : ℝ) : ℂ) * Complex.I))
          (planeWave (n K) x * φ K v),
        show -Complex.I * (β K * Complex.exp (((ϖ K * t : ℝ) : ℂ) * Complex.I)) =
          -Complex.I * β K * Complex.exp (((ϖ K * t : ℝ) : ℂ) * Complex.I) by ring,
        show Complex.I * (planeWave (n K) x * φ K v) =
          planeWave (n K) x * (Complex.I * φ K v) by ring]
      ring
    have hval : (∑' K, a K) + ∑' K, b K = ψ t x v :=
      (ha.hasSum.add hb.hasSum).unique hab
    rw [← hval]
    exact (HasSum.sum (f := Sum.elim a b) ha.hasSum hb.hasSum).congr_fun
      fun i => by cases i <;> rfl

/-! ### Periodization in time and velocity -/

/-- The signed distance `s − round s ∈ [−1/2, 1/2]` to the nearest integer. -/
def centredFract (s : ℝ) : ℝ := s - round s

/-- `centredFract` is unchanged by adding `0` or `1`. -/
theorem centredFract_add_ite (s : ℝ) (p : Prop) [Decidable p] :
    centredFract (s + if p then 1 else 0) = centredFract s := by
  unfold centredFract
  split_ifs
  · rw [round_add_one]; push_cast; ring
  · rw [add_zero]

/-- An integer at distance `< 1/2` from `s` is `round s`. -/
theorem round_eq_of_abs_sub_lt {s : ℝ} {r : ℤ} (h : |s - r| < 1 / 2) : round s = r := by
  rw [round_eq, Int.floor_eq_iff]
  rw [abs_lt] at h
  constructor <;> linarith

/-- `|⟨s⟩| ≤ |s − s′| + |⟨s′⟩|`. -/
theorem abs_centredFract_le_add (s s' : ℝ) :
    |centredFract s| ≤ |s - s'| + |centredFract s'| := by
  unfold centredFract
  calc |s - round s| ≤ |s - round s'| := round_le s (round s')
    _ = |(s - s') + (s' - round s')| := by ring_nf
    _ ≤ _ := abs_add_le _ _

/-- The spatial coordinates `(y₁, y₂, y₃)` of `y ∈ ℝ⁷`. -/
def spaceIdx : Fin 3 → Fin 7 := ![1, 2, 3]

/-- The velocity coordinates `(y₄, y₅, y₆)` of `y ∈ ℝ⁷`. -/
def velIdx : Fin 3 → Fin 7 := ![4, 5, 6]

local notation "E7" => EuclideanSpace ℝ (Fin 7)

/-- The spatial part of `y ∈ ℝ⁷`. -/
def spacePart (y : E7) : V := WithLp.toLp 2 fun j => y (spaceIdx j)

/-- The periodized velocity part `L (yⱼ − round yⱼ)` of `y ∈ ℝ⁷`. -/
def velPart (L : ℝ) (y : E7) : V := WithLp.toLp 2 fun j => L * centredFract (y (velIdx j))

/-- The coordinates of `ℝ⁷` are smooth. -/
theorem contDiff_coord (k : Fin 7) : ContDiff ℝ ∞ fun y : E7 => y k :=
  (EuclideanSpace.proj k : E7 →L[ℝ] ℝ).contDiff

/-- The spatial part of `y ∈ ℝ⁷` is smooth in `y`. -/
theorem contDiff_spacePart : ContDiff ℝ ∞ spacePart :=
  (contDiff_piLp 2).2 fun j => contDiff_coord (spaceIdx j)

/-- The periodization of a paper test: `G(y) = ψ(m + L ⟨y₀⟩, (y₁, y₂, y₃), L ⟨y₄,₅,₆⟩)`,
`⟨s⟩ = s − round s`. -/
def periodization {T : ℝ} (ψ : PaperTestFunction T) (m L : ℝ) (y : E7) : ℂ :=
  (ψ (m + L * centredFract (y 0)) (spacePart y) (velPart L y) : ℂ)

private theorem abs_apply_le_norm (y : E7) (k : Fin 7) : |y k| ≤ ‖y‖ := by
  have := PiLp.norm_apply_le y k
  rwa [Real.norm_eq_abs] at this

/-- The periodization is `ℤ⁷`-periodic. -/
theorem periodization_add_single {T : ℝ} (ψ : PaperTestFunction T) (m L : ℝ) (y : E7)
    (i : Fin 7) : periodization ψ m L (y + EuclideanSpace.single i 1) = periodization ψ m L y := by
  unfold periodization
  congr 1
  have h0 : centredFract ((y + EuclideanSpace.single i 1 : E7) 0) = centredFract (y 0) := by
    rw [PiLp.add_apply, PiLp.single_apply, centredFract_add_ite]
  have hv : velPart L (y + EuclideanSpace.single i 1) = velPart L y := by
    ext j
    simp only [velPart, PiLp.toLp_apply, PiLp.add_apply, PiLp.single_apply,
      centredFract_add_ite]
  have hx : spacePart (y + EuclideanSpace.single i 1) =
      spacePart y + PoissonSummation.latticePt (fun j => if spaceIdx j = i then 1 else 0) := by
    ext j
    simp only [spacePart, PoissonSummation.latticePt, PiLp.toLp_apply, PiLp.add_apply,
      PiLp.single_apply]
    split_ifs <;> simp
  rw [h0, hv, hx, ψ.periodic]

/-- The periodization of a test vanishing for `L/4 < |t − m|` or `L/4 < |v|` is smooth. -/
theorem contDiff_periodization {T : ℝ} (ψ : PaperTestFunction T) (m L : ℝ) (hL : 0 < L)
    (hvan : ∀ t x v, (L / 4 < |t - m| ∨ L / 4 < ‖v‖) → ψ t x v = 0) :
    ContDiff ℝ ∞ (periodization ψ m L) := by
  have hψ : ContDiff ℝ ∞ fun p : ℝ × V × V => ψ p.1 p.2.1 p.2.2 := ψ.contDiff
  refine contDiff_iff_contDiffAt.2 fun y₀ => ?_
  by_cases hsmall : |centredFract (y₀ 0)| < 1 / 3 ∧ ∀ j, |centredFract (y₀ (velIdx j))| < 1 / 3
  · -- near `y₀` the rounding is locally constant
    obtain ⟨h0, hv⟩ := hsmall
    let r0 := round (y₀ 0)
    let rv (j : Fin 3) := round (y₀ (velIdx j))
    let H : E7 → ℂ := fun y => (ψ (m + L * (y 0 - r0)) (spacePart y)
      (WithLp.toLp 2 fun j => L * (y (velIdx j) - rv j)) : ℂ)
    have hg : ContDiff ℝ ∞ fun y : E7 => ((m + L * (y 0 - r0)), spacePart y,
        (WithLp.toLp 2 fun j => L * (y (velIdx j) - rv j) : V)) := by
      refine (contDiff_const.add (contDiff_const.mul ((contDiff_coord 0).sub
        contDiff_const))).prodMk (contDiff_spacePart.prodMk ?_)
      exact (contDiff_piLp 2).2 fun j => contDiff_const.mul ((contDiff_coord _).sub contDiff_const)
    have hH : ContDiff ℝ ∞ H := Complex.ofRealCLM.contDiff.comp (hψ.comp hg)
    refine (hH.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds y₀ (by norm_num : (0 : ℝ) < 1 / 6)] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hc (k : Fin 7) (hk : |centredFract (y₀ k)| < 1 / 3) :
        centredFract (y k) = y k - round (y₀ k) := by
      unfold centredFract
      congr 2
      refine round_eq_of_abs_sub_lt ?_
      have h₁ : |y k - y₀ k| < 1 / 6 := by
        have := abs_apply_le_norm (y - y₀) k
        rw [PiLp.sub_apply] at this
        linarith
      have h₂ : |y₀ k - round (y₀ k)| < 1 / 3 := hk
      calc |y k - round (y₀ k)| = |(y k - y₀ k) + (y₀ k - round (y₀ k))| := by ring_nf
        _ ≤ |y k - y₀ k| + |y₀ k - round (y₀ k)| := abs_add_le _ _
        _ < 1 / 2 := by linarith
    change (ψ (m + L * centredFract (y 0)) (spacePart y) (velPart L y) : ℂ) =
      (ψ (m + L * (y 0 - r0)) (spacePart y) (WithLp.toLp 2 fun j => L * (y (velIdx j) - rv j)) : ℂ)
    rw [hc 0 h0]
    congr 3
    ext j
    simp only [velPart, PiLp.toLp_apply]
    rw [hc _ (hv j)]
  · -- near `y₀` the periodization vanishes
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds y₀ (by norm_num : (0 : ℝ) < 1 / 12)] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hfar (k : Fin 7) (hk : ¬ |centredFract (y₀ k)| < 1 / 3) :
        1 / 4 < |centredFract (y k)| := by
      have h₁ : |y₀ k - y k| < 1 / 12 := by
        have := abs_apply_le_norm (y - y₀) k
        rw [PiLp.sub_apply, abs_sub_comm] at this
        linarith
      have := abs_centredFract_le_add (y₀ k) (y k)
      push Not at hk
      linarith
    unfold periodization
    rw [Complex.ofReal_eq_zero]
    apply hvan
    rw [not_and_or] at hsmall
    rcases hsmall with h | h
    · left
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hL]
      have := hfar 0 h
      nlinarith
    · right
      push Not at h
      obtain ⟨j, hj⟩ := h
      have h₁ := hfar (velIdx j) (not_lt.2 hj)
      have h₂ : |L * centredFract (y (velIdx j))| ≤ ‖velPart L y‖ := by
        have := PiLp.norm_apply_le (velPart L y) j
        rwa [Real.norm_eq_abs] at this
      rw [abs_mul, abs_of_pos hL] at h₂
      nlinarith

/-! ### Fourier series of smooth periodic functions on `ℝ⁷` -/

/-- A smooth `ℤ⁷`-periodic function is the sum of its Fourier series at every point, and its
coefficients satisfy `Σ ⟨K⟩⁴ |c_K| < ∞`. -/
theorem fourier_expansion {G : E7 → ℂ} (hG : ContDiff ℝ ∞ G)
    (hp : ∀ y i, G (y + EuclideanSpace.single i 1) = G y) :
    (∀ y, HasSum (fun K => UnitAddTorus.mFourierCoeff (TorusSobolev.torusOf G hG.continuous hp) K *
      UnitAddTorus.mFourier K (TorusSobolev.toTorus y)) (G y)) ∧
    Summable fun K : Fin 7 → ℤ => TorusSobolev.bracket K ^ (4 : ℕ) *
      ‖UnitAddTorus.mFourierCoeff (TorusSobolev.torusOf G hG.continuous hp) K‖ := by
  have hs : ((Fintype.card (Fin 7) : ℕ) : ℝ) / 2 < 4 := by norm_num
  set c := fun K => UnitAddTorus.mFourierCoeff (TorusSobolev.torusOf G hG.continuous hp) K
  refine ⟨fun y => ?_, ?_⟩
  · let u := TorusSobolev.ofPeriodic G hG hp 4
    have h := (ContinuousMap.evalCLM ℂ (TorusSobolev.toTorus y)).hasSum
      (TorusSobolev.hasSum_toC hs u)
    simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul,
      TorusSobolev.coeff_ofPeriodic, u, TorusSobolev.toC_ofPeriodic] at h
    rwa [TorusSobolev.torusOf_toTorus] at h
  · have h1 : Summable fun K : Fin 7 → ℤ => (TorusSobolev.bracket K ^ (8 : ℕ))⁻¹ := by
      refine (TorusSobolev.summable_rpow_bracket_neg_two_mul (d := Fin 7) (s := 4)
        (by norm_num)).congr fun K => ?_
      rw [show (-2 * 4 : ℝ) = -((8 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (TorusSobolev.bracket_pos K).le, Real.rpow_natCast]
    have h2 : Summable fun K : Fin 7 → ℤ => TorusSobolev.bracket K ^ (16 : ℕ) * ‖c K‖ ^ 2 := by
      refine (TorusSobolev.summable_weighted_mFourierCoeff hG hp 8).congr fun K => ?_
      rw [show (2 * 8 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine (h1.add h2).of_nonneg_of_le (fun K => by positivity) fun K => ?_
    have hb := TorusSobolev.bracket_pos K
    set b := TorusSobolev.bracket K
    set x := ‖c K‖
    have hx : 0 ≤ x := norm_nonneg _
    have hb8 : 0 < b ^ 8 := by positivity
    have key : b ^ 4 * x = (b ^ 12 * x) * (b ^ 8)⁻¹ := by field_simp
    have key2 : b ^ 16 * x ^ 2 = (b ^ 12 * x) ^ 2 * (b ^ 8)⁻¹ := by field_simp
    rw [key, key2]
    have hz : 0 ≤ b ^ 12 * x := by positivity
    have : 0 ≤ (b ^ 8)⁻¹ * (1 + (b ^ 12 * x) ^ 2 - b ^ 12 * x) :=
      mul_nonneg (inv_pos.2 hb8).le (by nlinarith [sq_nonneg (b ^ 12 * x - 1)])
    nlinarith

/-- Each coordinate of `K` is bounded by `⟨K⟩`. -/
theorem abs_le_bracket {d : Type*} [Fintype d] (K : d → ℤ) (j : d) :
    |(K j : ℝ)| ≤ TorusSobolev.bracket K := by
  unfold TorusSobolev.bracket
  exact Real.abs_le_sqrt (by linarith [TorusSobolev.sq_le_normSq K j])

/-- `1 ≤ ⟨K⟩`. -/
theorem one_le_bracket' {d : Type*} [Fintype d] (K : d → ℤ) : 1 ≤ TorusSobolev.bracket K := by
  unfold TorusSobolev.bracket
  exact Real.one_le_sqrt.2 (by linarith [TorusSobolev.normSq_nonneg K])

/-- `|2πi Σ (−nⱼ) vⱼ| ≤ 2π (Σ |nⱼ|) |v|`. -/
theorem norm_planePhase_apply_le (n : Fin 3 → ℤ) (v : V) :
    ‖planePhase n v‖ ≤ 2 * Real.pi * (∑ j, |(n j : ℝ)|) * ‖v‖ := by
  rw [planePhase_apply, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hv : |v j| ≤ ‖v‖ := by
    have := PiLp.norm_apply_le v j
    rwa [Real.norm_eq_abs] at this
  have e : ‖2 * (Real.pi : ℂ) * Complex.I * (((-n j : ℤ)) : ℂ) * (v j : ℂ)‖ =
      2 * Real.pi * |(n j : ℝ)| * |v j| := by
    simp [Complex.norm_intCast, abs_of_pos Real.pi_pos]
  rw [e]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

/-! ### Cutoffs -/

/-- The support of a paper test can be normalized: `R > 0`, `T' < T` and `T' + R > 0`. -/
theorem PaperTestFunction.exists_support_normalized {T : ℝ} (ψ : PaperTestFunction T) :
    ∃ R T' : ℝ, 0 < R ∧ T' < T ∧ 0 < T' + R ∧
      ∀ t x v, (t ≤ -R ∨ T' ≤ t ∨ R ≤ ‖v‖) → ψ t x v = 0 := by
  obtain ⟨R, T', hT', h⟩ := ψ.exists_support
  refine ⟨max R (|T| + 2), max T' (T - 1), by positivity, max_lt hT' (by linarith),
    ?_, fun t x v ht => h t x v ?_⟩
  · have h₁ := le_max_right T' (T - 1)
    have h₂ := le_max_right R (|T| + 2)
    have h₃ := neg_abs_le T
    linarith
  · rcases ht with ht | ht | ht
    · exact Or.inl (ht.trans (neg_le_neg (le_max_left _ _)))
    · exact Or.inr (Or.inl ((le_max_left _ _).trans ht))
    · exact Or.inr (Or.inr ((le_max_left _ _).trans ht))

/-- A smooth time cutoff equal to one on `(−R, T')`, supported in a ball `|t − m| < ρ` whose
closure lies in `(−∞, T)`. -/
theorem exists_time_cutoff {R T' T : ℝ} (hTT : T' < T) (hpos : 0 < T' + R) :
    ∃ (χ : ℝ → ℝ) (m ρ C : ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Iio T ∧
      (∀ t, |χ t| ≤ 1) ∧ (∀ t, |deriv χ t| ≤ C) ∧ 0 < ρ ∧
      (∀ t, χ t ≠ 0 → |t - m| < ρ) ∧ (∀ t, -R < t → t < T' → χ t = 1) ∧
      (∀ t, ρ ≤ |t - m| → t ≤ -R ∨ T' ≤ t) := by
  let m := (T' - R) / 2
  let f : ContDiffBump m := ⟨(T' + R) / 2, (T' + R) / 2 + (T - T') / 2, by linarith,
    by linarith⟩
  have hd : Continuous (deriv (f : ℝ → ℝ)) := (f.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := hd.bounded_above_of_compact_support f.hasCompactSupport.deriv
  refine ⟨f, m, (T' + R) / 2 + (T - T') / 2, C, f.contDiff, f.hasCompactSupport, ?_,
    fun t => ?_, fun t => by rw [← Real.norm_eq_abs]; exact hC t, by linarith, fun t ht => ?_,
    fun t h₁ h₂ => ?_, fun t ht => ?_⟩
  · rw [f.tsupport_eq]
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    change t < T
    simp only [f, m] at ht
    linarith
  · rw [abs_of_nonneg (f.nonneg)]
    exact f.le_one
  · have := f.support_eq ▸ (Function.mem_support.2 ht)
    rw [Metric.mem_ball, Real.dist_eq] at this
    exact this
  · refine f.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    simp only [f, m]
    constructor <;> linarith
  · by_contra h
    push Not at h
    have : |t - m| ≤ (T' + R) / 2 := by
      rw [abs_le]; simp only [m]; constructor <;> linarith
    linarith

/-- A smooth velocity cutoff equal to one on `|v| ≤ R` and supported in `|v| < R + 1`. -/
theorem exists_velocity_cutoff {R : ℝ} (hR : 0 < R) :
    ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ v, 0 ≤ χ v) ∧ (∀ v, χ v ≤ 1) ∧
      (∀ v, ‖v‖ ≤ R → χ v = 1) ∧ (∀ v, χ v ≠ 0 → ‖v‖ < R + 1) := by
  let f : ContDiffBump (0 : V) := ⟨R, R + 1, hR, by linarith⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, fun v => f.nonneg, fun v => f.le_one,
    fun v hv => f.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff]), fun v hv => ?_⟩
  have := f.support_eq ▸ (Function.mem_support.2 hv)
  rwa [mem_ball_zero_iff] at this

/-! ### Modulated velocity tests -/

/-- The modulated velocity test `χ(v) e^{ℓ(v)}`. -/
def modVel {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (ℓ : V →L[ℝ] ℂ) : S :=
  HasCompactSupport.toSchwartzMap (f := fun v => (χ v : ℂ) * Complex.exp (ℓ v))
    (hχc.mono fun v hv => Function.mem_support.2 fun h => hv (by simp [h]))
    ((Complex.ofRealCLM.contDiff.comp hχ).mul (Complex.contDiff_exp.comp ℓ.contDiff))

/-- The modulated velocity test as a function. -/
theorem modVel_apply {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (ℓ : V →L[ℝ] ℂ) (v : V) : modVel hχ hχc ℓ v = (χ v : ℂ) * Complex.exp (ℓ v) := rfl

/-- The plane phase is purely imaginary. -/
theorem planePhase_re (n : Fin 3 → ℤ) (v : V) : (planePhase n v).re = 0 := by
  rw [planePhase_apply]
  simp [Complex.re_sum]

/-- The scaled phase `v ↦ 2πi k · v / L`. -/
def velPhase (L : ℝ) (k : Fin 3 → ℤ) : V →L[ℝ] ℂ := L⁻¹ • planePhase (-k)

/-- The scaled phase is purely imaginary. -/
theorem velPhase_re (L : ℝ) (k : Fin 3 → ℤ) (v : V) : (velPhase L k v).re = 0 := by
  simp [velPhase, Complex.real_smul, planePhase_re]

/-- The norm of the scaled phase is at most `2π Σ |kⱼ| / L`. -/
theorem norm_velPhase_le {L : ℝ} (hL : 0 < L) (k : Fin 3 → ℤ) :
    ‖velPhase L k‖ ≤ L⁻¹ * (2 * Real.pi * ∑ j, |(k j : ℝ)|) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [velPhase, smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hL), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_planePhase_apply_le _ v).trans (le_of_eq ?_))
    (inv_pos.2 hL).le
  simp

/-- Three coordinates of `K` have `Σ |Kⱼ| ≤ 3 ⟨K⟩`. -/
theorem sum_abs_le_bracket {d : Type*} [Fintype d] (K : d → ℤ) (idx : Fin 3 → d) :
    ∑ j, |(K (idx j) : ℝ)| ≤ 3 * TorusSobolev.bracket K := by
  calc ∑ j, |(K (idx j) : ℝ)| ≤ ∑ _j : Fin 3, TorusSobolev.bracket K :=
        Finset.sum_le_sum fun j _ => abs_le_bracket K (idx j)
    _ = _ := by simp

/-! ### The Fourier modes at the point `((t − m)/L, x, v/L)` -/

/-- The point `((t − m)/L, x, v/L)` of `ℝ⁷`. -/
def phasePoint (m L t : ℝ) (x v : V) : E7 :=
  WithLp.toLp 2 ![(t - m) / L, x 0, x 1, x 2, v 0 / L, v 1 / L, v 2 / L]

/-- The Fourier mode `K` at `((t − m)/L, x, v/L)` factors in `t`, `x` and `v`. -/
theorem mFourier_phasePoint (K : Fin 7 → ℤ) (m L t : ℝ) (x v : V) :
    UnitAddTorus.mFourier K (TorusSobolev.toTorus (phasePoint m L t x v)) =
      Complex.exp (((-(2 * Real.pi * K 0 * m / L)) : ℝ) * Complex.I) *
        Complex.exp (((2 * Real.pi * K 0 / L * t : ℝ)) * Complex.I) *
        planeWave (fun j => -K (spaceIdx j)) x *
          Complex.exp (velPhase L (fun j => K (velIdx j)) v) := by
  rw [TorusSobolev.mFourier_toTorus, planeWave_eq_exp, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  simp only [Fin.sum_univ_seven, Fin.sum_univ_three, planePhase_apply, velPhase, smul_apply,
    Complex.real_smul, phasePoint, spaceIdx, velIdx, PiLp.toLp_apply, Pi.neg_apply]
  simp
  field_simp
  ring

/-- `⟨s⟩ = s` for `|s| < 1/2`. -/
theorem centredFract_eq_self {s : ℝ} (hs : |s| < 1 / 2) : centredFract s = s := by
  unfold centredFract
  rw [round_eq_of_abs_sub_lt (r := 0) (by simpa using hs)]
  simp

/-- On the support of the cutoffs, the periodization at `((t − m)/L, x, v/L)` is `ψ(t, x, v)`. -/
theorem periodization_phasePoint {T : ℝ} (ψ : PaperTestFunction T) {m L : ℝ} (hL : 0 < L)
    {t : ℝ} (x : V) {v : V} (ht : |t - m| < L / 2) (hv : ‖v‖ < L / 2) :
    periodization ψ m L (phasePoint m L t x v) = ψ t x v := by
  have hv' (j : Fin 3) : |v j / L| < 1 / 2 := by
    have := PiLp.norm_apply_le v j
    rw [Real.norm_eq_abs] at this
    rw [abs_div, abs_of_pos hL, div_lt_iff₀ hL]
    linarith
  have ht' : |(t - m) / L| < 1 / 2 := by
    rw [abs_div, abs_of_pos hL, div_lt_iff₀ hL]
    linarith
  unfold periodization
  congr 1
  have h0 : (phasePoint m L t x v) 0 = (t - m) / L := rfl
  have hx : spacePart (phasePoint m L t x v) = x := by
    ext j
    fin_cases j <;> rfl
  have hvp : velPart L (phasePoint m L t x v) = v := by
    ext j
    simp only [velPart, PiLp.toLp_apply]
    fin_cases j <;>
    · simp only [phasePoint, velIdx, PiLp.toLp_apply]
      simp only [Fin.isValue, Matrix.cons_val, Fin.mk_one, Fin.reduceFinMk]
      rw [centredFract_eq_self (hv' _)]
      field_simp
  rw [h0, centredFract_eq_self ht', hx, hvp]
  congr 1
  field_simp
  ring

/-! ### Bounds on the modulated velocity tests -/

/-- Collision-test bounds of the modulated velocity tests, quadratic in `b`. -/
theorem isCollisionTest_modVel {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {C₀ C₁ : ℝ} {B : ℝ≥0} (h₀ : IsCollisionTest (fun v => (χ v : ℂ)) C₀ C₁ B)
    (ℓ : V →L[ℝ] ℂ) (hℓ : ∀ v, (ℓ v).re = 0) {Λ b A : ℝ} (hΛ : 0 ≤ Λ) (hb : 1 ≤ b)
    (hℓb : ‖ℓ‖ ≤ Λ * b) (hA : 4 * (C₀ + C₁ + B + 1) * (1 + Λ) ^ 2 * b ^ 2 ≤ A) :
    IsCollisionTest (modVel hχ hχc ℓ) (Real.toNNReal A) (Real.toNNReal A)
      (Real.toNNReal A) := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans (h₀.bound 0)
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (h₀.bound_fderiv 0)
  have hB := B.coe_nonneg
  set Q := C₀ + C₁ + B + 1 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set lam := ‖ℓ‖
  have hl0 : 0 ≤ lam := norm_nonneg _
  have hΛb : 1 + Λ * b ≤ (1 + Λ) * b := by nlinarith
  have hsq : (1 + Λ * b) ^ 2 ≤ (1 + Λ) ^ 2 * b ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hΛb 2
  have hsq' : (1 + lam) ^ 2 ≤ (1 + Λ * b) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hmain : Q * (1 + lam) ^ 2 ≤ A := by
    have h₁ : Q * (1 + lam) ^ 2 ≤ Q * ((1 + Λ) ^ 2 * b ^ 2) :=
      mul_le_mul_of_nonneg_left (hsq'.trans hsq) hQ0
    have h₂ : 0 ≤ Q * ((1 + Λ) ^ 2 * b ^ 2) := by positivity
    nlinarith
  have hA0 : 0 ≤ A := (by positivity : 0 ≤ Q * (1 + lam) ^ 2).trans hmain
  have h := h₀.mul_exp ℓ hℓ
  have h1l : 0 ≤ Q * lam := by positivity
  have h2l : 0 ≤ Q * lam ^ 2 := by positivity
  refine h.mono ?_ ?_ ?_
  · rw [Real.coe_toNNReal _ hA0]
    nlinarith
  · rw [Real.coe_toNNReal _ hA0]
    have : C₀ * lam ≤ Q * lam := mul_le_mul_of_nonneg_right (by linarith) hl0
    nlinarith
  · rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ hA0]
    have e1 : C₁ * lam ≤ Q * lam := mul_le_mul_of_nonneg_right (by linarith) hl0
    have e2 : C₀ * lam ^ 2 ≤ Q * lam ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    nlinarith

/-- Bound of the transport test of a modulated velocity test. -/
theorem norm_transportTest_modVel_le {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (h1 : ∀ v, |χ v| ≤ 1) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ v, χ v ≠ 0 → ‖v‖ < R + 1) (n : Fin 3 → ℤ) (ℓ : V →L[ℝ] ℂ)
    (hℓ : ∀ v, (ℓ v).re = 0) {b : ℝ} (hb : 0 ≤ b) (hn : ∑ j, |(n j : ℝ)| ≤ 3 * b) (v : V) :
    ‖transportTest n (modVel hχ hχc ℓ) v‖ ≤ 6 * Real.pi * (R + 1) * b := by
  rw [transportTest_apply, modVel_apply, norm_mul, norm_mul, norm_exp_of_re_eq_zero (hℓ v),
    mul_one, Complex.norm_real, Real.norm_eq_abs]
  by_cases h : χ v = 0
  · rw [h, abs_zero, mul_zero]
    have := Real.pi_pos
    positivity
  · have hv := hsupp v h
    have hp := norm_planePhase_apply_le n v
    have hπ := Real.pi_pos
    have h₁ : ‖planePhase n v‖ ≤ 2 * Real.pi * (3 * b) * (R + 1) := by
      refine hp.trans ?_
      have h₂ : 0 ≤ 2 * Real.pi * ∑ j, |(n j : ℝ)| := by positivity
      calc 2 * Real.pi * (∑ j, |(n j : ℝ)|) * ‖v‖ ≤ 2 * Real.pi * (∑ j, |(n j : ℝ)|) * (R + 1) :=
            mul_le_mul_of_nonneg_left hv.le h₂
        _ ≤ 2 * Real.pi * (3 * b) * (R + 1) := by gcongr
    calc ‖planePhase n v‖ * |χ v| ≤ (2 * Real.pi * (3 * b) * (R + 1)) * 1 :=
          mul_le_mul h₁ (h1 v) (abs_nonneg _) (by positivity)
      _ = _ := by ring

/-! ### Every paper test is a series of product tests -/

/-- The cutoffs times the periodization at `((t − m)/L, x, v/L)` give back the test. -/
theorem cutoff_mul_periodization {T : ℝ} (ψ : PaperTestFunction T) {m L R T' : ℝ} (hL : 0 < L)
    (hvan : ∀ t x v, (t ≤ -R ∨ T' ≤ t ∨ R ≤ ‖v‖) → ψ t x v = 0) {χt : ℝ → ℝ} {χv : V → ℝ}
    (hts : ∀ t, χt t ≠ 0 → |t - m| < L / 2) (hvs : ∀ v, χv v ≠ 0 → ‖v‖ < L / 2)
    (ht1 : ∀ t, -R < t → t < T' → χt t = 1) (hv1 : ∀ v, ‖v‖ ≤ R → χv v = 1)
    (t : ℝ) (x v : V) :
    (χt t : ℂ) * (χv v : ℂ) * periodization ψ m L (phasePoint m L t x v) = (ψ t x v : ℂ) := by
  have hin (hψ0 : ψ t x v ≠ 0) : χt t = 1 ∧ χv v = 1 := by
    have h1 : -R < t := by
      by_contra h; exact hψ0 (hvan t x v (Or.inl (not_lt.1 h)))
    have h2 : t < T' := by
      by_contra h; exact hψ0 (hvan t x v (Or.inr (Or.inl (not_lt.1 h))))
    have h3 : ‖v‖ < R := by
      by_contra h; exact hψ0 (hvan t x v (Or.inr (Or.inr (not_lt.1 h))))
    exact ⟨ht1 t h1 h2, hv1 v h3.le⟩
  by_cases hc : χt t ≠ 0 ∧ χv v ≠ 0
  · rw [periodization_phasePoint ψ hL x (hts t hc.1) (hvs v hc.2)]
    by_cases hψ0 : ψ t x v = 0
    · simp [hψ0]
    · rw [(hin hψ0).1, (hin hψ0).2]
      simp
  · have hψ0 : ψ t x v = 0 := by
      by_contra hψ0
      exact hc ⟨by rw [(hin hψ0).1]; norm_num, by rw [(hin hψ0).2]; norm_num⟩
    rw [hψ0]
    rw [not_and_or, not_not, not_not] at hc
    rcases hc with h | h <;> simp [h]

/-- **Expansion of paper tests.** Every paper test is a series of product tests. -/
theorem exists_productSeries {T : ℝ} (ψ : PaperTestFunction T) :
    ∃ (ι : Type) (_ : Countable ι), Nonempty (ProductSeries T ψ ι) := by
  obtain ⟨R, T', hR, hT', hpos, hvan⟩ := ψ.exists_support_normalized
  obtain ⟨χt, m, ρ, Ct, hχt, hχtc, hχtT, hχt1, hχtd, hρ, hχts, hχt_one, hχt_far⟩ :=
    exists_time_cutoff hT' hpos
  obtain ⟨χv, hχv, hχvc, hχv0, hχv1, hχv_one, hχvs⟩ := exists_velocity_cutoff hR
  have hCt : 0 ≤ Ct := (abs_nonneg _).trans (hχtd 0)
  have hχvabs (v : V) : |χv v| ≤ 1 := by rw [abs_of_nonneg (hχv0 v)]; exact hχv1 v
  -- the collision test `χ(v)`
  let φ₀ : S := HasCompactSupport.toSchwartzMap (f := fun v => (χv v : ℂ))
    (hχvc.mono fun v hv => Function.mem_support.2 fun h => hv (by simp [h]))
    (Complex.ofRealCLM.contDiff.comp hχv)
  obtain ⟨C₀, C₁, B, hφ₀⟩ : ∃ (C₀ C₁ : ℝ) (B : ℝ≥0),
      IsCollisionTest (fun v => (χv v : ℂ)) C₀ C₁ B := ⟨_, _, _, isCollisionTest_schwartz φ₀⟩
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans (hφ₀.bound 0)
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (hφ₀.bound_fderiv 0)
  -- the periodization and its Fourier series
  set L := 4 * (ρ + R + 2) with hLdef
  have hL : 0 < L := by positivity
  have hvanG : ∀ t x v, (L / 4 < |t - m| ∨ L / 4 < ‖v‖) → ψ t x v = 0 := by
    intro t x v h
    refine hvan t x v ?_
    rcases h with h | h
    · rcases hχt_far t (by linarith) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (by linarith))
  have hG := contDiff_periodization ψ m L hL hvanG
  have hp := periodization_add_single ψ m L
  obtain ⟨hFS, hdec⟩ := fourier_expansion hG hp
  set c := fun K => UnitAddTorus.mFourierCoeff (TorusSobolev.torusOf _ hG.continuous hp) K
    with hc
  -- the families
  set Λ := 6 * Real.pi / L with hΛdef
  have hΛ : 0 ≤ Λ := by positivity
  set Q' := 4 * (C₀ + C₁ + B + 1) * (1 + Λ) ^ 2 + 6 * Real.pi * (R + 1) with hQ'
  have hQ'0 : 0 ≤ Q' := by positivity
  let n (K : Fin 7 → ℤ) : Fin 3 → ℤ := fun j => -K (spaceIdx j)
  let kv (K : Fin 7 → ℤ) : Fin 3 → ℤ := fun j => K (velIdx j)
  let φ (K : Fin 7 → ℤ) : S := modVel hχv hχvc (velPhase L (kv K))
  let ϖ (K : Fin 7 → ℤ) : ℝ := 2 * Real.pi * K 0 / L
  let β (K : Fin 7 → ℤ) : ℂ := c K * Complex.exp (((-(2 * Real.pi * K 0 * m / L)) : ℝ) *
    Complex.I)
  let A (K : Fin 7 → ℤ) : ℝ≥0 := Real.toNNReal (Q' * TorusSobolev.bracket K ^ 2)
  have hbr (K : Fin 7 → ℤ) : 1 ≤ TorusSobolev.bracket K := one_le_bracket' K
  have hA (K : Fin 7 → ℤ) : (A K : ℝ) = Q' * TorusSobolev.bracket K ^ 2 :=
    Real.coe_toNNReal _ (by positivity)
  have hℓb (K : Fin 7 → ℤ) : ‖velPhase L (kv K)‖ ≤ Λ * TorusSobolev.bracket K := by
    refine (norm_velPhase_le hL (kv K)).trans ?_
    have h := sum_abs_le_bracket K velIdx
    have hπ := Real.pi_pos
    calc L⁻¹ * (2 * Real.pi * ∑ j, |(kv K j : ℝ)|) ≤ L⁻¹ * (2 * Real.pi *
          (3 * TorusSobolev.bracket K)) := by gcongr
      _ = Λ * TorusSobolev.bracket K := by rw [hΛdef]; field_simp; ring
  have hφ (K : Fin 7 → ℤ) : IsCollisionTest (φ K) (A K) (A K) (A K) := by
    refine isCollisionTest_modVel hχv hχvc hφ₀ _ (velPhase_re L _) hΛ (hbr K) (hℓb K) ?_
    have : 0 ≤ 6 * Real.pi * (R + 1) * TorusSobolev.bracket K ^ 2 := by positivity
    rw [hQ']
    nlinarith
  have hτ (K : Fin 7 → ℤ) (v : V) : ‖transportTest (n K) (φ K) v‖ ≤ A K := by
    have hn : ∑ j, |(n K j : ℝ)| ≤ 3 * TorusSobolev.bracket K := by
      simpa [n] using sum_abs_le_bracket K spaceIdx
    refine (norm_transportTest_modVel_le hχv hχvc hχvabs hR hχvs (n K) _ (velPhase_re L _)
      (by linarith [hbr K]) hn v).trans ?_
    rw [hA]
    have hb := hbr K
    have h₁ : 6 * Real.pi * (R + 1) * TorusSobolev.bracket K ≤
        6 * Real.pi * (R + 1) * TorusSobolev.bracket K ^ 2 := by
      have : 0 ≤ 6 * Real.pi * (R + 1) := by positivity
      exact mul_le_mul_of_nonneg_left (by nlinarith) this
    have h₂ : 0 ≤ 4 * (C₀ + C₁ + B + 1) * (1 + Λ) ^ 2 * TorusSobolev.bracket K ^ 2 := by
      positivity
    rw [hQ']
    nlinarith
  have hsum : Summable fun K => ‖β K‖ * (1 + Ct + |ϖ K|) * A K := by
    refine (hdec.mul_left ((1 + Ct + 2 * Real.pi / L) * Q')).of_nonneg_of_le
      (fun K => by positivity) fun K => ?_
    have hb := hbr K
    have hβ : ‖β K‖ = ‖c K‖ := by
      simp only [β, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hϖ : |ϖ K| ≤ 2 * Real.pi / L * TorusSobolev.bracket K := by
      simp only [ϖ]
      rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have := abs_le_bracket K 0
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) hL.le
    rw [hβ, hA]
    have hc0 := norm_nonneg (c K)
    have h₁ : 1 + Ct + |ϖ K| ≤ (1 + Ct + 2 * Real.pi / L) * TorusSobolev.bracket K := by
      have : 0 ≤ 2 * Real.pi / L := by positivity
      nlinarith
    have h₂ : TorusSobolev.bracket K ^ 3 ≤ TorusSobolev.bracket K ^ 4 :=
      pow_le_pow_right₀ hb (by norm_num)
    calc ‖c K‖ * (1 + Ct + |ϖ K|) * (Q' * TorusSobolev.bracket K ^ 2)
        ≤ ‖c K‖ * ((1 + Ct + 2 * Real.pi / L) * TorusSobolev.bracket K) *
            (Q' * TorusSobolev.bracket K ^ 2) := by gcongr
      _ = (1 + Ct + 2 * Real.pi / L) * Q' * (TorusSobolev.bracket K ^ 3 * ‖c K‖) := by ring
      _ ≤ (1 + Ct + 2 * Real.pi / L) * Q' * (TorusSobolev.bracket K ^ 4 * ‖c K‖) := by gcongr
  have hψ (t : ℝ) (x v : V) : HasSum (fun K => (χt t : ℂ) * (β K * Complex.exp
      (((ϖ K * t : ℝ) : ℂ) * Complex.I)) * (planeWave (n K) x * φ K v)) (ψ t x v : ℂ) := by
    have h := (hFS (phasePoint m L t x v)).mul_left ((χt t : ℂ) * (χv v : ℂ))
    rw [cutoff_mul_periodization ψ hL hvan (fun t ht => (hχts t ht).trans (by linarith))
      (fun v hv => (hχvs v hv).trans (by linarith)) hχt_one hχv_one t x v] at h
    refine h.congr_fun fun K => ?_
    rw [mFourier_phasePoint K m L t x v, modVel_apply]
    simp only [β, ϖ, n, kv]
    ring
  exact ⟨_, inferInstance, ⟨productSeries_of_hasSum hχt hχtc hχtT hχt1 hχtd n β ϖ φ A hφ hτ
    hsum hψ⟩⟩

end KineticTheory.Boltzmann.AMSY
