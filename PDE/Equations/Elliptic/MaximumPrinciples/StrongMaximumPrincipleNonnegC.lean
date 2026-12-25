import PDE.Equations.Elliptic.MaximumPrinciples.StrongMaximumPrinciplePositiveMax
import PDE.Basics.Laplace.PartialDerivativeCalculus

/-!
# Strong maximum principle with a nonnegative zero-order coefficient

Let `Lu = −Σᵢⱼ aⁱʲ ∂ᵢⱼu + Σᵢ bⁱ ∂ᵢu + c u` be uniformly elliptic on a connected open set
`U ⊆ ℝⁿ`, with `a` symmetric and bounded, `b` bounded, and `0 ≤ c ≤ K_c`. If `u ∈ C²(U)` satisfies
`Lu ≤ 0` in `U` and attains a **nonnegative** maximum `M = u(x_m) ≥ 0` at an interior point, then
`u ≡ M` (`strong_max_principle_nonneg_c`).

The library's `Elliptic.strong_max_principle_interior` treats `c = 0`. The two cases are reduced
to it as follows.

* `M > 0` (`strong_max_principle_nonneg_c_of_pos`): on the open set `{u > 0}` one has
  `c u ≥ 0`, hence `L₀u = Lu − cu ≤ 0`; the set `{u = M}` is open (apply the `c = 0` principle on
  small balls inside `{u > 0}`) and relatively closed, so it is all of `U`.
* `M = 0` (`strong_max_principle_nonneg_c_of_zero`): write `u = e^{αx_{i₀}} w`. The product
  formula `ellipticOp_expWeight_mul` gives `Lu = e^{αx_{i₀}} L̃w` with
  `L̃ = −Σ aⁱʲ∂ᵢⱼ + Σ(bⁱ − 2α aⁱ⁰ⁱ)∂ᵢ + (c − α² a⁰⁰ + α b⁰)`, whose zero-order coefficient is
  negative for `α` large. Since `w ≤ 0`, the `c = 0` part of `L̃` is `≤ 0` on `w`, and the
  `c = 0` principle applied to `w` (max `0` at `x_m`) gives `w ≡ 0`, i.e. `u ≡ 0`.

Also provided: `hessianEntry_mul` (product rule for Hessian entries of `C²` functions on an open
set). The positive-maximum case `strong_max_principle_nonneg_c_of_pos` and the decomposition
`ellipticOp_eq_zero_order_add` live in `StrongMaximumPrinciplePositiveMax` (imported here).
-/

open Set Filter Topology

namespace Elliptic

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ## Product rule for Hessian entries -/

/-- **Product rule for Hessian entries**: for `φ, w ∈ C²(U)`, `U` open, at `x ∈ U`,
`∂ᵢⱼ(φw) = φ ∂ᵢⱼw + ∂ᵢφ ∂ⱼw + ∂ⱼφ ∂ᵢw + w ∂ᵢⱼφ`. -/
theorem hessianEntry_mul {U : Set E} (hU : IsOpen U) {φ w : E → ℝ}
    (hφ : ContDiffOn ℝ 2 φ U) (hw : ContDiffOn ℝ 2 w U) {x : E} (hx : x ∈ U) (i j : Fin n) :
    hessianEntry (fun y => φ y * w y) x i j
      = φ x * hessianEntry w x i j + pd i φ x * pd j w x + pd j φ x * pd i w x
        + w x * hessianEntry φ x i j := by
  have hφw : ContDiffOn ℝ 2 (fun y => φ y * w y) U := hφ.mul hw
  have hφx : ContDiffAt ℝ 2 φ x := (hφ x hx).contDiffAt (hU.mem_nhds hx)
  have hwx : ContDiffAt ℝ 2 w x := (hw x hx).contDiffAt (hU.mem_nhds hx)
  have hφwx : ContDiffAt ℝ 2 (fun y => φ y * w y) x := (hφw x hx).contDiffAt (hU.mem_nhds hx)
  rw [hessianEntry, ← pd_pd_eq_iteratedFDeriv hφwx i j, hessianEntry,
    ← pd_pd_eq_iteratedFDeriv hwx i j, hessianEntry, ← pd_pd_eq_iteratedFDeriv hφx i j]
  -- first derivative of the product on `U`
  have h1 : ∀ y ∈ U, pd j (fun y => φ y * w y) y = pd j φ y * w y + φ y * pd j w y := by
    intro y hy
    exact pd_mul j (differentiableAt_of_contDiffOn hU (n := 1) hφ hy)
      (differentiableAt_of_contDiffOn hU (n := 1) hw hy)
  rw [pd_congr_of_isOpen i hU hx h1]
  have dφ : DifferentiableAt ℝ φ x := differentiableAt_of_contDiffOn hU (n := 1) hφ hx
  have dw : DifferentiableAt ℝ w x := differentiableAt_of_contDiffOn hU (n := 1) hw hx
  have dpφ : DifferentiableAt ℝ (pd j φ) x := differentiableAt_pd_of_contDiffOn hU (n := 0) hφ hx j
  have dpw : DifferentiableAt ℝ (pd j w) x := differentiableAt_pd_of_contDiffOn hU (n := 0) hw hx j
  rw [pd_add i (f := fun y => pd j φ y * w y) (g := fun y => φ y * pd j w y) (dpφ.mul dw)
    (dφ.mul dpw), pd_mul i dpφ dw, pd_mul i dφ dpw]
  ring

/-! ## Conjugation by the exponential weight -/

/-- The partial derivative of the exponential weight: `∂ᵢ e^{αx_{i₀}} = α e^{αx_{i₀}} δ_{i₀ i}`. -/
theorem pd_expWeight (α : ℝ) (i0 : Fin n) (x : E) (i : Fin n) :
    pd i (expWeight α i0) x = α * expWeight α i0 x * (if i0 = i then 1 else 0) :=
  fderiv_expWeight_single α i0 x i

/-- `∂ᵢ(e^{αx_{i₀}} w) = α e^{αx_{i₀}} δ_{i₀ i} w + e^{αx_{i₀}} ∂ᵢw` at points of differentiability. -/
theorem pd_expWeight_mul (α : ℝ) (i0 : Fin n) {w : E → ℝ} {x : E} (hw : DifferentiableAt ℝ w x)
    (i : Fin n) :
    pd i (fun y => expWeight α i0 y * w y) x
      = α * expWeight α i0 x * (if i0 = i then 1 else 0) * w x + expWeight α i0 x * pd i w x := by
  rw [pd_mul i ((contDiff_expWeight α i0 (m := 1)).differentiable one_ne_zero).differentiableAt hw,
    pd_expWeight]

/-- **Conjugation formula**: for `w ∈ C²(U)` and `A` symmetric at `x ∈ U`,
`L(e^{αx_{i₀}} w) = e^{αx_{i₀}} L̃ w` with
`L̃ = −Σ aⁱʲ∂ᵢⱼ + Σᵢ (bⁱ − 2α aⁱ⁰ⁱ) ∂ᵢ + (c − α² aⁱ⁰ⁱ⁰ + α bⁱ⁰)`. -/
theorem ellipticOp_expWeight_mul {U : Set E} (hU : IsOpen U)
    {A : E → Matrix (Fin n) (Fin n) ℝ} {b : E → Fin n → ℝ} {c : E → ℝ} {w : E → ℝ}
    (hw : ContDiffOn ℝ 2 w U) {x : E} (hx : x ∈ U) (hAsymm : (A x).IsSymm) (α : ℝ) (i0 : Fin n) :
    ellipticOp A b c (fun y => expWeight α i0 y * w y) x
      = expWeight α i0 x * ellipticOp A (fun y i => b y i - 2 * α * A y i0 i)
          (fun y => c y - α ^ 2 * A y i0 i0 + α * b y i0) w x := by
  classical
  set φ : E → ℝ := expWeight α i0 with hφdef
  have hφ : ContDiffOn ℝ 2 φ U := (contDiff_expWeight α i0).contDiffOn
  have hwx : DifferentiableAt ℝ w x := differentiableAt_of_contDiffOn hU (n := 1) hw hx
  -- Hessian entries of the product
  have hH : ∀ i j, hessianEntry (fun y => φ y * w y) x i j
      = φ x * hessianEntry w x i j
        + α * φ x * (if i0 = i then 1 else 0) * pd j w x
        + α * φ x * (if i0 = j then 1 else 0) * pd i w x
        + w x * (α ^ 2 * φ x * (if i0 = i then 1 else 0) * (if i0 = j then 1 else 0)) := by
    intro i j
    rw [hessianEntry_mul hU hφ hw hx i j, hφdef, pd_expWeight, pd_expWeight, hessianEntry_expWeight]
  -- first derivatives of the product
  have hD : ∀ i, fderiv ℝ (fun y => φ y * w y) x (EuclideanSpace.single i 1)
      = α * φ x * (if i0 = i then 1 else 0) * w x + φ x * pd i w x := fun i =>
    pd_expWeight_mul α i0 hwx i
  have hDw : ∀ i, fderiv ℝ w x (EuclideanSpace.single i 1) = pd i w x := fun i => rfl
  -- the four double sums
  have hs1 : ∑ i, ∑ j, A x i j * (α * φ x * (if i0 = i then 1 else 0) * pd j w x)
      = α * φ x * ∑ j, A x i0 j * pd j w x := by
    have : ∀ i j, A x i j * (α * φ x * (if i0 = i then 1 else 0) * pd j w x)
        = if i0 = i then α * φ x * (A x i j * pd j w x) else 0 := by
      intro i j; split_ifs <;> ring
    simp only [this]
    rw [Finset.mul_sum]
    have h2 : ∀ i, ∑ j, (if i0 = i then α * φ x * (A x i j * pd j w x) else 0)
        = if i0 = i then ∑ j, α * φ x * (A x i j * pd j w x) else 0 := by
      intro i; split_ifs <;> simp
    simp only [h2, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hs2 : ∑ i, ∑ j, A x i j * (α * φ x * (if i0 = j then 1 else 0) * pd i w x)
      = α * φ x * ∑ i, A x i0 i * pd i w x := by
    have : ∀ i j, A x i j * (α * φ x * (if i0 = j then 1 else 0) * pd i w x)
        = if i0 = j then α * φ x * (A x i j * pd i w x) else 0 := by
      intro i j; split_ifs <;> ring
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hAsymm.apply i0 i]
  have hs3 : ∑ i, ∑ j, A x i j * (w x * (α ^ 2 * φ x * (if i0 = i then 1 else 0)
      * (if i0 = j then 1 else 0))) = w x * (α ^ 2 * φ x * A x i0 i0) := by
    have : ∀ i j, A x i j * (w x * (α ^ 2 * φ x * (if i0 = i then 1 else 0)
        * (if i0 = j then 1 else 0)))
        = if i0 = i then (if i0 = j then w x * (α ^ 2 * φ x * A x i j) else 0) else 0 := by
      intro i j; split_ifs <;> ring
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h2 : ∀ i, ∑ j, (if i0 = i then (if i0 = j then w x * (α ^ 2 * φ x * A x i j) else 0)
        else 0) = if i0 = i then w x * (α ^ 2 * φ x * A x i i0) else 0 := by
      intro i; split_ifs <;> simp
    simp only [h2, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hs4 : ∑ i, b x i * (α * φ x * (if i0 = i then 1 else 0) * w x)
      = α * φ x * b x i0 * w x := by
    have : ∀ i, b x i * (α * φ x * (if i0 = i then 1 else 0) * w x)
        = if i0 = i then α * φ x * b x i * w x else 0 := by
      intro i; split_ifs <;> ring
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  -- assemble
  simp only [ellipticOp, hH, hD, hDw, mul_add, Finset.sum_add_distrib, hs1, hs2, hs3, hs4]
  have hA1 : ∑ i, ∑ j, A x i j * (φ x * hessianEntry w x i j)
      = φ x * ∑ i, ∑ j, A x i j * hessianEntry w x i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hb1 : ∑ i, b x i * (φ x * pd i w x) = φ x * ∑ i, b x i * pd i w x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hb2 : ∑ i, (b x i - 2 * α * A x i0 i) * pd i w x
      = (∑ i, b x i * pd i w x) - 2 * α * ∑ i, A x i0 i * pd i w x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hA1, hb1, hb2]
  ring

/-! ## The strong maximum principle with `c ≥ 0` -/

set_option maxHeartbeats 800000 in
/-- **Strong maximum principle, `c ≥ 0`, zero maximum.** If `Lu ≤ 0` in the connected open set
`U`, `0 ≤ c ≤ K_c`, `u ≤ 0` on `U` and `u(x_m) = 0` at some `x_m ∈ U`, then `u ≡ 0`. -/
theorem strong_max_principle_nonneg_c_of_zero {U : Set E} (hUopen : IsOpen U)
    (hUconn : IsPreconnected U)
    {A : E → Matrix (Fin n) (Fin n) ℝ} {b : E → Fin n → ℝ} {c : E → ℝ} {θ M K Kc : ℝ}
    (hA : IsUniformlyElliptic A U θ) (hAsymm : ∀ x ∈ U, (A x).IsSymm)
    (hAbd : ∀ x ∈ U, ∀ i j, |A x i j| ≤ K) (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ M)
    (hc : ∀ x ∈ U, 0 ≤ c x) (hcK : ∀ x ∈ U, c x ≤ Kc)
    {u : E → ℝ} (hu_smooth : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hsub : ∀ x ∈ U, ellipticOp A b c u x ≤ 0)
    (hnonpos : ∀ x ∈ U, u x ≤ 0) {xm : E} (hxm : xm ∈ U) (hzero : u xm = 0) :
    ∀ x ∈ U, u x = 0 := by
  classical
  -- degenerate dimension
  by_cases hn : n = 0
  · intro x hxU
    subst hn
    have : x = xm := Subsingleton.elim x xm
    rw [this, hzero]
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  set i0 : Fin n := ⟨0, hn'⟩ with hi0
  have hθ : 0 < θ := hA.1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hb xm hxm i0)
  have hKc0 : 0 ≤ Kc := (hc xm hxm).trans (hcK xm hxm)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hAbd xm hxm i0 i0)
  -- the conjugation parameter
  set α : ℝ := (M + Kc) / θ + 1 with hα
  have hα1 : 1 ≤ α := by
    have : 0 ≤ (M + Kc) / θ := div_nonneg (by linarith) hθ.le
    linarith
  have hα0 : 0 < α := by linarith
  have hαθ : θ * α = M + Kc + θ := by
    rw [hα, mul_add, mul_one, mul_div_cancel₀ _ hθ.ne']
  -- the conjugated zero-order coefficient is negative
  have hc_neg : ∀ x ∈ U, c x - α ^ 2 * A x i0 i0 + α * b x i0 < 0 := by
    intro x hxU
    have hA00 : θ ≤ A x i0 i0 := hA.le_diag hxU i0
    have hb0 : b x i0 ≤ M := (abs_le.mp (hb x hxU i0)).2
    have hcx : c x ≤ Kc := hcK x hxU
    have h1 : α * (θ * α) ≤ α * (α * A x i0 i0) := by
      apply mul_le_mul_of_nonneg_left _ hα0.le
      rw [mul_comm θ α]
      exact mul_le_mul_of_nonneg_left hA00 hα0.le
    have h2 : α * b x i0 ≤ α * M := mul_le_mul_of_nonneg_left hb0 hα0.le
    rw [hαθ] at h1
    have h3 : Kc ≤ α * Kc := le_mul_of_one_le_left hKc0 hα1
    have h4 : 0 < α * θ := mul_pos hα0 hθ
    nlinarith
  -- the conjugated function `w = e^{−αx_{i₀}} u`, so that `u = e^{αx_{i₀}} w`
  set w : E → ℝ := fun y => expWeight (-α) i0 y * u y with hwdef
  have hφinv : ∀ y, expWeight α i0 y * expWeight (-α) i0 y = 1 := by
    intro y
    simp only [expWeight]
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hu_eq : ∀ y, u y = expWeight α i0 y * w y := by
    intro y
    rw [hwdef]; dsimp only
    rw [← mul_assoc, hφinv, one_mul]
  have hu_fun : u = fun y => expWeight α i0 y * w y := funext hu_eq
  have hw_smooth : ∀ y ∈ U, ContDiffAt ℝ 2 w y := fun y hy =>
    (contDiff_expWeight (-α) i0).contDiffAt.mul (hu_smooth y hy)
  have hwOn : ContDiffOn ℝ 2 w U := fun y hy => (hw_smooth y hy).contDiffWithinAt
  have hw_nonpos : ∀ y ∈ U, w y ≤ 0 := fun y hy =>
    mul_nonpos_of_nonneg_of_nonpos (expWeight_pos _ _ _).le (hnonpos y hy)
  have hw_xm : w xm = 0 := by rw [hwdef]; dsimp only; rw [hzero, mul_zero]
  -- the conjugated operator and its `c = 0` part
  set b' : E → Fin n → ℝ := fun y i => b y i - 2 * α * A y i0 i with hb'
  set c' : E → ℝ := fun y => c y - α ^ 2 * A y i0 i0 + α * b y i0 with hc'
  have hsub' : ∀ y ∈ U, ellipticOp A b' (fun _ => 0) w y ≤ 0 := by
    intro y hy
    have h := hsub y hy
    rw [hu_fun, ellipticOp_expWeight_mul hUopen hwOn hy (hAsymm y hy) α i0] at h
    have hφpos : 0 < expWeight α i0 y := expWeight_pos _ _ _
    have hL : ellipticOp A b' c' w y ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have := mul_pos hφpos hcon
      linarith
    rw [ellipticOp_eq_zero_order_add] at hL
    have hcw : 0 ≤ c' y * w y := mul_nonneg_of_nonpos_of_nonpos (hc_neg y hy).le (hw_nonpos y hy)
    linarith
  have hb'_bd : ∀ y ∈ U, ∀ i, |b' y i| ≤ M + 2 * α * K := by
    intro y hy i
    rw [hb']; dsimp only
    calc |b y i - 2 * α * A y i0 i| ≤ |b y i| + |2 * α * A y i0 i| := abs_sub _ _
      _ = |b y i| + 2 * α * |A y i0 i| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * α)]
      _ ≤ M + 2 * α * K := by
          have := hAbd y hy i0 i
          have := hb y hy i
          gcongr
  -- apply the `c = 0` strong maximum principle to `w`
  have hw_const := strong_max_principle_interior hUopen hUconn hA hAsymm hAbd hb'_bd hw_smooth hsub'
    hxm (fun y hy => by rw [hw_xm]; exact hw_nonpos y hy)
  intro x hxU
  rw [hu_eq x, hw_const x hxU, hw_xm, mul_zero]

/-- **Strong maximum principle with `c ≥ 0`** (Evans §6.4.2, Theorem 3 / Gilbarg–Trudinger
Theorem 3.5). Let `Lu = −Σᵢⱼ aⁱʲ∂ᵢⱼu + Σᵢ bⁱ∂ᵢu + cu` be uniformly elliptic on the connected open
set `U ⊆ ℝⁿ` with `a` symmetric and bounded, `b` bounded and `0 ≤ c ≤ K_c`. If `u ∈ C²(U)`,
`Lu ≤ 0` in `U`, and `u` attains a nonnegative maximum over `U` at a point `x_m ∈ U`, then `u` is
constant on `U`. -/
theorem strong_max_principle_nonneg_c {U : Set E} (hUopen : IsOpen U)
    (hUconn : IsPreconnected U)
    {A : E → Matrix (Fin n) (Fin n) ℝ} {b : E → Fin n → ℝ} {c : E → ℝ} {θ M K Kc : ℝ}
    (hA : IsUniformlyElliptic A U θ) (hAsymm : ∀ x ∈ U, (A x).IsSymm)
    (hAbd : ∀ x ∈ U, ∀ i j, |A x i j| ≤ K) (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ M)
    (hc : ∀ x ∈ U, 0 ≤ c x) (hcK : ∀ x ∈ U, c x ≤ Kc)
    {u : E → ℝ} (hu_smooth : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hsub : ∀ x ∈ U, ellipticOp A b c u x ≤ 0)
    {xm : E} (hxm : xm ∈ U) (hmax : ∀ x ∈ U, u x ≤ u xm) (hnonneg : 0 ≤ u xm) :
    ∀ x ∈ U, u x = u xm := by
  rcases hnonneg.lt_or_eq with hpos | hzero
  · exact strong_max_principle_nonneg_c_of_pos hUopen hUconn hA hAsymm hAbd hb hc hu_smooth hsub
      hxm hmax hpos
  · have h := strong_max_principle_nonneg_c_of_zero hUopen hUconn hA hAsymm hAbd hb hc hcK
      hu_smooth hsub (fun x hx => (hmax x hx).trans hzero.symm.le) hxm hzero.symm
    intro x hx
    rw [h x hx]
    exact hzero

end Elliptic
