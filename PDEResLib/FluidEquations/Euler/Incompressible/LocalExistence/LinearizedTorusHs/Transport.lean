import PDEResLib.FluidEquations.Euler.Incompressible.LocalExistence.LinearizedTorusHs.Leray
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Torus.Commutator

/-!
# The transport operator `(v·∇)u` on `𝕋ᵈ`

Copied from `Galerkin/Tests/Problem104/Transport.lean`; declarations renamed.

## Main definitions

* `transport hr hrs : Hˢ × H^{r+1} → Hʳ`, `((v·∇)u)ᵢ = Σⱼ vⱼ ∂ⱼ uᵢ`, a continuous bilinear map for
  `d/2 < r ≤ s` (the product estimate in `Hʳ`);
* `transportL2 hs v : H¹ → L²` for `v ∈ Hˢ`, `s > d/2` (multiplication by `vⱼ` on `L²`).

## Main statements

* `norm_transport_le`, `coeff_transport`, `incl_transport` (compatibility between levels),
  `incl_transport_eq_transportL2`, `IsReal.transport`;
* `re_inner_transportL2_self` — **cancellation**: `Re ⟨(v·∇)F, F⟩_{L²} = 0` for real
  divergence-free `v` (integration by parts on the Fourier side);
* `exists_re_inner_transport_ge` — the `Hˢ` energy bound
  `Re ⟨(v·∇)w, w⟩_{Hˢ} ≥ −C ‖v‖_{Hˢ} ‖w‖²_{Hˢ}` for real divergence-free `v`, `s > d/2 + 1`
  (Kato–Ponce commutator + cancellation);
* `transportEnergyConst`, `re_inner_transport_ge` — a named constant for that bound;
* `re_inner_leray_transport_self` — `Re ⟨ℙ (v·∇)w, w⟩_{L²} = 0` for divergence-free `w`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace PDEResLib.TorusSobolev

namespace FluidEquations.IncompressibleTorus

open PDEResLib PDEResLib.TorusSobolev.VectorField
open PDEResLib.TorusSobolev (normSq sq_le_normSq bracket bracket_pos conv sobolevConst
    sobolevConst_nonneg VectorField)

variable {d : Type*} [Fintype d] {r s : ℝ}

variable (d) in
/-- The constant in `‖(v·∇)u‖_{Hʳ} ≤ transportConst d r ‖v‖_{Hˢ} ‖u‖_{H^{r+1}}`. -/
def transportConst (r : ℝ) : ℝ :=
  2 ^ r * 2 * sobolevConst d r * (2 * Real.pi) * Fintype.card d

/-- If `(Fintype.card d : ℝ) / 2 + 1 < s`, then `1` is bounded above by `s`. -/
theorem one_le_of_half_card_add_one_lt (hs : (Fintype.card d : ℝ) / 2 + 1 < s) : 1 ≤ s := by
  have : (0 : ℝ) ≤ Fintype.card d := Nat.cast_nonneg _
  linarith

/-- `transportConst d r` is nonnegative. -/
theorem transportConst_nonneg (r : ℝ) : 0 ≤ transportConst d r := by
  have := sobolevConst_nonneg (d := d) r
  unfold transportConst
  positivity

/-- `TorusSobolev.coeff (∑ j, B j) k` expands as the sum `∑ j, TorusSobolev.coeff (B j) k`. -/
private theorem hs_coeff_sum {t : ℝ} (B : d → TorusSobolev d t) (k : d → ℤ) :
    TorusSobolev.coeff (∑ j, B j) k = ∑ j, TorusSobolev.coeff (B j) k := by
  simpa only [TorusSobolev.coeffCLM_apply] using map_sum (TorusSobolev.coeffCLM (d := d) (s := t) k)
      B Finset.univ

/-- `TorusSobolev.coeff (component i u) k` equals `coeff u i k`. -/
private theorem coeff_def {t : ℝ} (u : VectorField d t) (i : d) (k : d → ℤ) :
    TorusSobolev.coeff (component i u) k = coeff u i k := rfl

/-- `TorusSobolev.coeff (component i u)` equals `coeff u i`. -/
private theorem coeff_fun_def {t : ℝ} (u : VectorField d t) (i : d) :
    TorusSobolev.coeff (component i u) = coeff u i := rfl

/-- If `0 ≤ A` and `∀ i, ‖component i X‖ ≤ A * ‖component i Y‖`, then the norm of `X` is bounded
above by `A * ‖Y‖`. -/
private theorem norm_le_of_comp_le {t t' : ℝ} {X : VectorField d t} {Y : VectorField d t'} {A : ℝ}
    (hA : 0 ≤ A)
    (h : ∀ i, ‖component i X‖ ≤ A * ‖component i Y‖) : ‖X‖ ≤ A * ‖Y‖ := by
  have h2 : ‖X‖ ^ 2 ≤ (A * ‖Y‖) ^ 2 := by
    rw [norm_sq_eq, mul_pow, norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  have hB : 0 ≤ A * ‖Y‖ := mul_nonneg hA (norm_nonneg _)
  nlinarith [norm_nonneg X]

/-- Assume `0 ≤ K`, `0 ≤ y`, and `∀ j, ‖B j‖ ≤ K * ‖component j v‖ * y`. Then the norm of `∑ j, B
j` is bounded above by `K * Fintype.card d * ‖v‖ * y`. -/
private theorem norm_sum_le_aux {t : ℝ} {E : Type*} [SeminormedAddCommGroup E] (v : VectorField d t)
    (B : d → E) {K y : ℝ} (hK : 0 ≤ K) (hy : 0 ≤ y) (h : ∀ j, ‖B j‖ ≤ K * ‖component j v‖ * y) :
    ‖∑ j, B j‖ ≤ K * Fintype.card d * ‖v‖ * y := by
  calc ‖∑ j, B j‖ ≤ ∑ j, ‖B j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : d, K * ‖v‖ * y := Finset.sum_le_sum fun j _ =>
        (h j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_component_le v j)
            hK)
            hy)
    _ = K * Fintype.card d * ‖v‖ * y := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The Sobolev norm of the componentwise transport sum is bounded by the product of the velocity
and differentiated-field norms times the transport constant. -/
private theorem norm_transport_aux (hr : (Fintype.card d : ℝ) / 2 < r) (hrs : r ≤ s)
    (v : VectorField d s) (u : VectorField d (r + 1)) :
    ‖(ofComponents fun i => ∑ j, TorusSobolev.mulCLM hr (TorusSobolev.inclusion hrs (component j v))
        (TorusSobolev.inclusion (s := r + 1 - 1) (t := r) (by linarith)
            (TorusSobolev.partialDeriv j (component i u))) : VectorField d r)‖
      ≤ transportConst d r * ‖v‖ * ‖u‖ := by
  have hK : 0 ≤ 2 ^ r * 2 * sobolevConst d r := by
    have := sobolevConst_nonneg (d := d) r; positivity
  refine norm_le_of_comp_le (mul_nonneg (transportConst_nonneg r) (norm_nonneg _)) fun i => ?_
  rw [component_ofComponents]
  refine (norm_sum_le_aux v _ hK (by positivity : 0 ≤ 2 * Real.pi * ‖component i u‖) fun j =>
      ?_).trans
    (le_of_eq (by unfold transportConst; ring))
  refine (TorusSobolev.norm_mulCLM_apply_le hr _ _).trans ?_
  refine mul_le_mul (mul_le_mul_of_nonneg_left (TorusSobolev.norm_inclusion_le _ _) hK)
    ((TorusSobolev.norm_inclusion_le _ _).trans (TorusSobolev.norm_partialDeriv_le _ _))
        (norm_nonneg _)
    (mul_nonneg hK (norm_nonneg _))

/-- `((v·∇)u)ᵢ = Σⱼ vⱼ ∂ⱼ uᵢ`, `Hˢ × H^{r+1} → Hʳ` for `d/2 < r ≤ s`. -/
def transport (hr : (Fintype.card d : ℝ) / 2 < r) (hrs : r ≤ s) :
    VectorField d s →L[ℂ] VectorField d (r + 1) →L[ℂ] VectorField d r :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ
      (fun v u => ofComponents fun i => ∑ j, TorusSobolev.mulCLM hr
          (TorusSobolev.inclusion hrs (component j v))
        (TorusSobolev.inclusion (s := r + 1 - 1) (t := r) (by linarith)
            (TorusSobolev.partialDeriv j (component i u))))
      (fun v₁ v₂ u => by ext i; simp [Finset.sum_add_distrib])
      (fun c v u => by ext i; simp [Finset.smul_sum])
      (fun v u₁ u₂ => by ext i; simp [Finset.sum_add_distrib])
      (fun c v u => by ext i; simp [Finset.smul_sum]))
    (transportConst d r) (fun v u => norm_transport_aux hr hrs v u)

/-- Each component of transport is the sum over directions of the velocity component times the
directional derivative of the transported component. -/
private theorem comp_transport (hr : (Fintype.card d : ℝ) / 2 < r) (hrs : r ≤ s)
    (v : VectorField d s)
    (u : VectorField d (r + 1)) (i : d) :
    component i (transport hr hrs v u) = ∑ j, TorusSobolev.mulCLM hr
        (TorusSobolev.inclusion hrs (component j v))
        (TorusSobolev.inclusion (s := r + 1 - 1) (t := r) (by linarith)
            (TorusSobolev.partialDeriv j (component i u))) := rfl

/-- If `(Fintype.card d : ℝ) / 2 < r` and `r ≤ s`, then `coeff (transport hr hrs v u) i k` expands
as the sum `∑ j, conv (coeff v j) (fun m => 2 * Real.pi * Complex.I * (m j : ℂ) * coeff u i m) k`.
-/
theorem coeff_transport (hr : (Fintype.card d : ℝ) / 2 < r) (hrs : r ≤ s) (v : VectorField d s)
    (u : VectorField d (r + 1)) (i : d) (k : d → ℤ) :
    coeff (transport hr hrs v u) i k
      = ∑ j, conv (coeff v j) (fun m => 2 * Real.pi * Complex.I * (m j : ℂ) * coeff u i m) k := by
  rw [← coeff_def, comp_transport, hs_coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TorusSobolev.coeff_mulCLM]
  congr 1 <;> funext m <;> simp only [TorusSobolev.coeff_inclusion, TorusSobolev.coeff_partialDeriv,
      coeff_def]

/-- If `(Fintype.card d : ℝ) / 2 < r` and `r ≤ s`, then the norm of `transport hr hrs v u` is
bounded above by `transportConst d r * ‖v‖ * ‖u‖`. -/
theorem norm_transport_le (hr : (Fintype.card d : ℝ) / 2 < r) (hrs : r ≤ s) (v : VectorField d s)
    (u : VectorField d (r + 1)) : ‖transport hr hrs v u‖ ≤ transportConst d r * ‖v‖ * ‖u‖ :=
  norm_transport_aux hr hrs v u

/-- Compatibility of `transport` between the levels `r' ≤ r`. -/
theorem incl_transport {r' : ℝ} (hr' : (Fintype.card d : ℝ) / 2 < r') (h : r' ≤ r)
    (hr : (Fintype.card d : ℝ) / 2 < r) (hrs : r ≤ s) (v : VectorField d s)
        (u : VectorField d (r + 1)) :
    inclusion h (transport hr hrs v u) = transport hr' (h.trans hrs) v (inclusion (by linarith) u)
        := by
  refine ext_coeff fun i k => ?_
  simp only [coeff_inclusion, coeff_transport]

omit [Fintype d] in
/-- If `∀ k, a (-k) = conj (a k)` and `∀ k, b (-k) = conj (b k)`, then `conv a (fun m => 2 *
Real.pi * Complex.I * (m j : ℂ) * b m) (-k)` equals the complex conjugate of `conv a (fun m => 2 *
Real.pi * Complex.I * (m j : ℂ) * b m) k`. -/
private theorem conv_neg_of_real {a b : (d → ℤ) → ℂ} (ha : ∀ k, a (-k) = conj (a k))
    (hb : ∀ k, b (-k) = conj (b k)) (j : d) (k : d → ℤ) :
    conv a (fun m => 2 * Real.pi * Complex.I * (m j : ℂ) * b m) (-k)
      = conj (conv a (fun m => 2 * Real.pi * Complex.I * (m j : ℂ) * b m) k) := by
  rw [conv, conv, Complex.conj_tsum, ← (Equiv.neg (d → ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  have h : -k - -m = -(k - m) := by abel
  simp only [Equiv.neg_apply, h, ha, hb, map_mul, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat, map_intCast, Pi.neg_apply, Int.cast_neg]
  ring

/-- Assume `(Fintype.card d : ℝ) / 2 < r`, `r ≤ s`, `v` is real, and `u` is real. Then `transport
hr hrs v u` is real. -/
theorem IsReal.transport (hr : (Fintype.card d : ℝ) / 2 < r) (hrs : r ≤ s) {v : VectorField d s}
    {u : VectorField d (r + 1)} (hv : IsReal v) (hu : IsReal u) : IsReal (transport hr hrs v u) :=
        by
  intro i k
  rw [coeff_transport, coeff_transport, map_sum]
  exact Finset.sum_congr rfl fun j _ => conv_neg_of_real (hv j) (hu i) j k

/-- `(v·∇)F ∈ L²` for `F ∈ H¹`, `v ∈ Hˢ`, `s > d/2`. -/
def transportL2 (hs : (Fintype.card d : ℝ) / 2 < s) (v : VectorField d s) : VectorField d 1 →L[ℂ]
    VectorField d 0 :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : d => TorusSobolev d 0)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ∑ j,
      (TorusSobolev.mulL2 (component j v) (TorusSobolev.summable_norm_coeff hs _)).comp
        ((TorusSobolev.inclusion (s := 1 - 1) (t := 0) (by norm_num)).comp
            ((TorusSobolev.partialDeriv j).comp (component i))))

/-- If `(Fintype.card d : ℝ) / 2 < s`, then `coeff (transportL2 hs v F) i k` expands as the sum `∑
j, conv (coeff v j) (fun m => 2 * Real.pi * Complex.I * (m j : ℂ) * coeff F i m) k`. -/
theorem coeff_transportL2 (hs : (Fintype.card d : ℝ) / 2 < s) (v : VectorField d s)
    (F : VectorField d 1)
    (i : d) (k : d → ℤ) :
    coeff (transportL2 hs v F) i k
      = ∑ j, conv (coeff v j) (fun m => 2 * Real.pi * Complex.I * (m j : ℂ) * coeff F i m) k := by
  have h : component i (transportL2 hs v F) = (∑ j,
      (TorusSobolev.mulL2 (component j v) (TorusSobolev.summable_norm_coeff hs _)).comp
        ((TorusSobolev.inclusion (s := 1 - 1) (t := 0) (by norm_num)).comp
            ((TorusSobolev.partialDeriv j).comp (component i)))) F := rfl
  rw [← coeff_def, h, _root_.sum_apply, hs_coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.comp_apply, TorusSobolev.coeff_mulL2]
  congr 1
  funext m
  simp only [ContinuousLinearMap.comp_apply, TorusSobolev.coeff_inclusion,
      TorusSobolev.coeff_partialDeriv, coeff_def]

/-- The transport operator agrees with its $L^2$ realization after the Sobolev inclusions. -/
theorem incl_transport_eq_transportL2 (hr : (Fintype.card d : ℝ) / 2 < r) (hrs : r ≤ s)
    (h0 : 0 ≤ r) (v : VectorField d s) (u : VectorField d (r + 1)) :
    inclusion h0 (transport hr hrs v u)
      = transportL2 (hr.trans_le hrs) v (inclusion (t := 1) (by linarith) u) := by
  refine ext_coeff fun i k => ?_
  simp only [coeff_inclusion, coeff_transport, coeff_transportL2]

omit [Fintype d] in
/-- `conv a b k` expands as the sum `∑' n, a (k - n) * b n`. -/
private theorem conv_eq_tsum_sub (a b : (d → ℤ) → ℂ) (k : d → ℤ) :
    conv a b k = ∑' n, a (k - n) * b n := by
  rw [conv, ← (Equiv.subLeft k).tsum_eq]
  simp only [Equiv.subLeft_apply, sub_sub_cancel]

/-- The finite (algebraic) cancellation behind `re_inner_transportL2_self`. -/
private theorem re_sum_cancel (a : d → (d → ℤ) → ℂ)
    (hreal : ∀ j n, a j (-n) = conj (a j n)) (hdiv : ∀ n, ∑ j, (n j : ℂ) * a j n = 0)
    (f : (d → ℤ) → ℂ) (A : Finset (d → ℤ)) :
    (∑ k ∈ A, conj (∑ j, ∑ n ∈ A, a j (k - n) * (2 * Real.pi * Complex.I * (n j : ℂ) * f n))
      * f k).re = 0 := by
  set c : ℂ := 2 * Real.pi * Complex.I with hc
  have hcc : conj c = -c := by
    simp only [hc, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
  have hconj : ∀ j (k n : d → ℤ), conj (a j (n - k)) = a j (k - n) := by
    intro j k n; rw [← hreal, neg_sub]
  set S := ∑ k ∈ A, conj (∑ j, ∑ n ∈ A, a j (k - n) * (c * (n j : ℂ) * f n)) * f k with hS
  have h1 : S = ∑ k ∈ A, ∑ n ∈ A, -c * conj (f k) * f n * ∑ j, (k j : ℂ) * a j (k - n) := by
    rw [hS]
    simp only [map_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, hconj, hcc, map_intCast]
    ring
  have h2 : conj S = ∑ k ∈ A, ∑ n ∈ A, c * conj (f k) * f n * ∑ j, (n j : ℂ) * a j (k - n) := by
    rw [hS]
    simp only [map_sum, map_mul, Complex.conj_conj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h3 : S + conj S = 0 := by
    rw [h2, h1, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun n _ => ?_
    have hd := hdiv (k - n)
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib] at hd
    linear_combination (-c * conj (f k) * f n) * hd
  have h4 := congrArg Complex.re h3
  rw [Complex.add_re, Complex.conj_re, Complex.zero_re] at h4
  linarith

/-- Assume `(Fintype.card d : ℝ) / 2 < s`, `v` is real, `v` is divergence-free, and `∀ i, ∀ k ∉ A,
coeff F i k = 0`. Then `(⟪transportL2 hs v F, inclusion (t := 0) zero_le_one F⟫_ℂ).re` vanishes.
-/
private theorem re_inner_transportL2_of_finite (hs : (Fintype.card d : ℝ) / 2 < s)
    {v : VectorField d s}
    (hv : IsReal v) (hdiv : IsDivFree v) (F : VectorField d 1) (A : Finset (d → ℤ))
    (hA : ∀ i, ∀ k ∉ A, coeff F i k = 0) :
    (⟪transportL2 hs v F, inclusion (t := 0) zero_le_one F⟫_ℂ).re = 0 := by
  rw [inner_eq_tsum, Complex.re_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hterm : ∀ k, coeff (transportL2 hs v F) i k
      = ∑ j, ∑ n ∈ A, coeff v j (k - n) * (2 * Real.pi * Complex.I * (n j : ℂ) * coeff F i n) := by
    intro k
    rw [coeff_transportL2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conv_eq_tsum_sub, tsum_eq_sum]
    intro n hn
    rw [hA i n hn, mul_zero, mul_zero]
  rw [tsum_eq_sum (s := A)]
  · simp only [coeff_inclusion, mul_zero, Real.rpow_zero, Complex.ofReal_one, one_mul, hterm]
    exact re_sum_cancel (fun j => coeff v j) (fun j n => hv j n) hdiv _ A
  · intro k hk
    rw [coeff_inclusion, hA i k hk, mul_zero, mul_zero, mul_zero]

/-- If `k` lies outside `Fintype.piFinset fun _ : d => Finset.Icc (-(N : ℤ)) N`, then
`TorusSobolev.projSymbol N k` vanishes. -/
private theorem projSymbol_eq_zero [DecidableEq d] {N : ℕ} {k : d → ℤ}
    (hk : k ∉ Fintype.piFinset fun _ : d => Finset.Icc (-(N : ℤ)) N) : TorusSobolev.projSymbol N k =
        0 := by
  rw [Fintype.mem_piFinset] at hk
  push Not at hk
  obtain ⟨a, ha⟩ := hk
  rw [Finset.mem_Icc] at ha
  have h1 : k a < -(N : ℤ) ∨ (N : ℤ) < k a := by omega
  have h2 : ((N : ℝ)) ^ 2 < ((k a : ℝ)) ^ 2 := by
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rcases h1 with h | h
    · have h' : (k a : ℝ) < -(N : ℝ) := by exact_mod_cast h
      nlinarith
    · have h' : (N : ℝ) < (k a : ℝ) := by exact_mod_cast h
      nlinarith
  have h3 := sq_le_normSq k a
  simp only [TorusSobolev.projSymbol]
  rw [if_neg (by linarith)]

/-- **Cancellation**: `Re ⟨(v·∇)F, F⟩_{L²} = 0` for real divergence-free `v ∈ Hˢ`, `s > d/2`. -/
theorem re_inner_transportL2_self (hs : (Fintype.card d : ℝ) / 2 < s) {v : VectorField d s}
    (hv : IsReal v) (hdiv : IsDivFree v) (F : VectorField d 1) :
    (⟪transportL2 hs v F, inclusion (t := 0) zero_le_one F⟫_ℂ).re = 0 := by
  classical
  have hcont : Continuous fun G : VectorField d 1 =>
      (⟪transportL2 hs v G, inclusion (t := 0) zero_le_one G⟫_ℂ).re :=
    Complex.continuous_re.comp ((transportL2 hs v).continuous.inner (inclusion _).continuous)
  have h := (hcont.tendsto F).comp (tendsto_proj F)
  have h0 : ∀ N : ℕ, (⟪transportL2 hs v (proj N F), inclusion (t := 0) zero_le_one (proj N F)⟫_ℂ).re
      = 0 := fun N =>
    re_inner_transportL2_of_finite hs hv hdiv _ _ fun i k hk => by
      rw [coeff_proj, projSymbol_eq_zero hk, zero_mul]
  refine tendsto_nhds_unique h ?_
  simp only [Function.comp_def, h0]
  exact tendsto_const_nhds

/-- The Fourier coefficient of the Bessel commutator with a partial derivative is the difference
of the corresponding weighted convolutions. -/
private theorem coeff_commutator_deriv (hs : (Fintype.card d : ℝ) / 2 + 1 < s)
    (f : TorusSobolev d s)
    (j : d) (g : TorusSobolev d (s + 1)) (k : d → ℤ) :
    TorusSobolev.coeff (TorusSobolev.besselCommutator hs f
        (TorusSobolev.partialDeriv j (TorusSobolev.inclusion (t := s) (by linarith) g))) k
      = ((bracket k ^ s : ℝ) : ℂ)
          * conv (TorusSobolev.coeff f) (fun m => 2 * Real.pi * Complex.I * (m j : ℂ) *
              TorusSobolev.coeff g m) k
        - conv (TorusSobolev.coeff f) (fun m => 2 * Real.pi * Complex.I * (m j : ℂ)
            * (((bracket m ^ s : ℝ) : ℂ) * TorusSobolev.coeff g m)) k := by
  have hg : TorusSobolev.coeff (TorusSobolev.partialDeriv j
      (TorusSobolev.inclusion (t := s) (by linarith) g))
      = TorusSobolev.coeff (TorusSobolev.inclusion (s := s) (t := s - 1) (by linarith)
          (TorusSobolev.inclusion (s := s + 1 - 1) (t := s) (by linarith)
              (TorusSobolev.partialDeriv j g))) := by
    funext m; simp only [TorusSobolev.coeff_partialDeriv, TorusSobolev.coeff_inclusion]
  have e1 : TorusSobolev.coeff (TorusSobolev.inclusion (s := s + 1 - 1) (t := s) (by linarith)
      (TorusSobolev.partialDeriv j g))
      = fun m => 2 * Real.pi * Complex.I * (m j : ℂ) * TorusSobolev.coeff g m := by
    funext m; simp only [TorusSobolev.coeff_partialDeriv, TorusSobolev.coeff_inclusion]
  rw [TorusSobolev.coeff_besselCommutator, hg, ← TorusSobolev.coeff_besselCommutator hs,
      TorusSobolev.coeff_besselCommutator_eq hs, TorusSobolev.coeff_mulCLM,
      e1]
  have hcomm :
      (fun m : d → ℤ => ((bracket m ^ s : ℝ) : ℂ) *
        (2 * Real.pi * Complex.I * (m j : ℂ) * TorusSobolev.coeff g m)) =
      (fun m => 2 * Real.pi * Complex.I * (m j : ℂ) *
        (((bracket m ^ s : ℝ) : ℂ) * TorusSobolev.coeff g m)) := by
    funext m
    ring
  rw [hcomm]

/-- **`Hˢ` energy bound** for the transport operator, `s > d/2 + 1`:
`Re ⟨(v·∇)w, w⟩_{Hˢ} ≥ −C ‖v‖_{Hˢ} ‖w‖²_{Hˢ}` for real divergence-free `v` and `w ∈ H^{s+1}`. -/
theorem exists_re_inner_transport_ge (hs : (Fintype.card d : ℝ) / 2 + 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : VectorField d s, IsReal v → IsDivFree v → ∀ w : VectorField d (s + 1),
      -(C * ‖v‖ * ‖(inclusion (t := s) (by linarith) w : VectorField d s)‖ ^ 2)
        ≤ (⟪transport (r := s) (by linarith) le_rfl v w, inclusion (t := s) (by linarith) w⟫_ℂ).re
            := by
  have hs' : (Fintype.card d : ℝ) / 2 < s := by linarith
  have hs1 : 1 ≤ s := one_le_of_half_card_add_one_lt hs
  have hK : 0 ≤ s * 2 ^ s * 2 * sobolevConst d (s - 1) := by
    have := sobolevConst_nonneg (d := d) (s - 1); positivity
  refine ⟨s * 2 ^ s * 2 * sobolevConst d (s - 1) * (2 * Real.pi) * Fintype.card d,
    by positivity, fun v hv hdiv w => ?_⟩
  have hws : s ≤ s + 1 := by linarith
  set W : VectorField d s := inclusion hws w with hW
  set T : VectorField d s := transport (r := s) hs' le_rfl v w with hT
  let Cf : VectorField d 0 := ofComponents fun i => ∑ j, TorusSobolev.besselCommutator hs
      (component j v) (TorusSobolev.partialDeriv j (component i W))
  let F : VectorField d 1 := inclusion (t := 1) (by linarith) (bessel s w)
  let F0 : VectorField d 0 := inclusion (t := 0) (by linarith) (bessel s W)
  have hF : ∀ i k,
      coeff (inclusion (t := 0) zero_le_one F) i k = ((bracket k ^ s : ℝ) : ℂ) * coeff w i k :=
    fun i k => by simp only [F, coeff_inclusion, coeff_bessel]
  have hF0 : ∀ i k, coeff F0 i k = ((bracket k ^ s : ℝ) : ℂ) * coeff w i k :=
    fun i k => by simp only [F0, W, coeff_inclusion, coeff_bessel]
  have hTi : ∀ i k, ((bracket k ^ s : ℝ) : ℂ) * coeff T i k
      = coeff Cf i k + coeff (transportL2 hs' v F) i k := by
    intro i k
    rw [hT, coeff_transport, coeff_transportL2, ← coeff_def Cf i, component_ofComponents,
        hs_coeff_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (fun m => 2 * Real.pi * Complex.I * (m j : ℂ) * coeff F i m)
        = fun m => 2 * Real.pi * Complex.I * (m j : ℂ)
            * (((bracket m ^ s : ℝ) : ℂ) * TorusSobolev.coeff (component i w) m) := by
      funext m; simp only [F, coeff_inclusion, coeff_bessel, coeff_def]
    rw [e, show component i W = TorusSobolev.inclusion hws (component i w) from rfl,
        coeff_commutator_deriv]
    simp only [coeff_fun_def]
    ring
  have hdecomp : ⟪T, W⟫_ℂ
      = ⟪Cf, F0⟫_ℂ + ⟪transportL2 hs' v F, inclusion (t := 0) zero_le_one F⟫_ℂ := by
    rw [inner_eq, inner_eq, inner_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (TorusSobolev.hasSum_inner _ _).unique ?_
    convert (TorusSobolev.hasSum_inner (component i Cf) (component i F0)).add
      (TorusSobolev.hasSum_inner (component i (transportL2 hs' v F))
          (component i (inclusion (t := 0) zero_le_one F)))
      using 1
    funext k
    have hT' := congrArg conj (hTi i k)
    simp only [map_mul, map_add, Complex.conj_ofReal] at hT'
    have hb : ((bracket k ^ (2 * s) : ℝ) : ℂ) = ((bracket k ^ s : ℝ) : ℂ) * ((bracket k ^ s : ℝ) :
        ℂ) := by
      rw [two_mul, Real.rpow_add (bracket_pos k), Complex.ofReal_mul]
    simp only [coeff_def, hF, hF0, hW, coeff_inclusion, mul_zero, Real.rpow_zero,
        Complex.ofReal_one,
      one_mul, hb]
    linear_combination (((bracket k ^ s : ℝ) : ℂ) * coeff w i k) * hT'
  have hCf : ‖Cf‖ ≤ (s * 2 ^ s * 2 * sobolevConst d (s - 1) * (2 * Real.pi) * Fintype.card d
      * ‖v‖) * ‖W‖ := by
    refine norm_le_of_comp_le (by positivity) fun i => ?_
    rw [show component i Cf = ∑ j, TorusSobolev.besselCommutator hs (component j v)
        (TorusSobolev.partialDeriv j (component i W)) from rfl]
    refine (norm_sum_le_aux v _ hK (by positivity : 0 ≤ 2 * Real.pi * ‖component i W‖) fun j =>
        ?_).trans
      (le_of_eq (by ring))
    refine (TorusSobolev.norm_besselCommutator_le hs _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (TorusSobolev.norm_partialDeriv_le _ _)
        (mul_nonneg hK (norm_nonneg _))
  have hF0n : ‖F0‖ ≤ ‖W‖ := (norm_inclusion_le _ _).trans (norm_bessel _ _).le
  have h1 := Complex.abs_re_le_norm ⟪Cf, F0⟫_ℂ
  have h2 := norm_inner_le_norm (𝕜 := ℂ) Cf F0
  have h3 := neg_abs_le (⟪Cf, F0⟫_ℂ).re
  have h4 : ‖Cf‖ * ‖F0‖ ≤ (s * 2 ^ s * 2 * sobolevConst d (s - 1) * (2 * Real.pi)
      * Fintype.card d * ‖v‖ * ‖W‖) * ‖W‖ :=
    mul_le_mul hCf hF0n (norm_nonneg _) (by positivity)
  rw [hdecomp, Complex.add_re, re_inner_transportL2_self hs' hv hdiv F, add_zero]
  nlinarith

variable (d) in
/-- The constant of the `Hˢ` energy bound `exists_re_inner_transport_ge` (it depends only on `d`
and `s`). -/
noncomputable def transportEnergyConst (hs : (Fintype.card d : ℝ) / 2 + 1 < s) : ℝ :=
  Classical.choose (exists_re_inner_transport_ge (d := d) hs)

/-- If `(Fintype.card d : ℝ) / 2 + 1 < s`, then `transportEnergyConst d hs` is nonnegative. -/
theorem transportEnergyConst_nonneg (hs : (Fintype.card d : ℝ) / 2 + 1 < s) :
    0 ≤ transportEnergyConst d hs :=
  (Classical.choose_spec (exists_re_inner_transport_ge (d := d) hs)).1

/-- `Re ⟨(v·∇)w, w⟩_{Hˢ} ≥ −transportEnergyConst ‖v‖_{Hˢ} ‖w‖²_{Hˢ}`. -/
theorem re_inner_transport_ge (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {v : VectorField d s}
    (hv : IsReal v) (hdiv : IsDivFree v) (w : VectorField d (s + 1)) :
    -(transportEnergyConst d hs * ‖v‖ * ‖(inclusion (t := s) (by linarith) w : VectorField d s)‖ ^
        2)
      ≤ (⟪transport (r := s) (by linarith) le_rfl v w, inclusion (t := s) (by linarith) w⟫_ℂ).re :=
  (Classical.choose_spec (exists_re_inner_transport_ge (d := d) hs)).2 v hv hdiv w

/-- `Re ⟨ℙ (v·∇)w, w⟩_{L²} = 0` for real divergence-free `v ∈ Hˢ` and divergence-free `w ∈ Hˢ`,
`s > d/2 + 1`. -/
theorem re_inner_leray_transport_self [DecidableEq d] (hs : (Fintype.card d : ℝ) / 2 + 1 < s)
    {v : VectorField d s} (hv : IsReal v) (hdiv : IsDivFree v) {w : VectorField d s}
        (hw : IsDivFree w) :
    (⟪inclusion (t := 0) (by linarith [one_le_of_half_card_add_one_lt hs])
        (leray (transport (r := s - 1) (by linarith) (by linarith) v (inclusion (by linarith) w))),
      inclusion (t := 0) (by linarith [one_le_of_half_card_add_one_lt hs]) w⟫_ℂ).re = 0 := by
  have hs1 := one_le_of_half_card_add_one_lt hs
  have hr : (Fintype.card d : ℝ) / 2 < s - 1 := by linarith
  have hrs : s - 1 ≤ s := by linarith
  have h0 : (0 : ℝ) ≤ s - 1 := by linarith
  rw [← leray_incl, inner_leray_left, leray_of_isDivFree hw.inclusion,
    incl_transport_eq_transportL2 hr hrs h0]
  have h := re_inner_transportL2_self (hr.trans_le hrs) hv hdiv
    (inclusion (t := 1) (by linarith) (inclusion (t := s - 1 + 1) (by linarith) w))
  simp only [inclusion_inclusion] at h ⊢
  exact h

end FluidEquations.IncompressibleTorus
