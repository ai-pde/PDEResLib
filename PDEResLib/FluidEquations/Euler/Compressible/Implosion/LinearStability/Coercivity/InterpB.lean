import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Coercivity.WeightedL2

/-!
# Top order (4.15): Lemmas B.2, B.3 (BCGJVY Appendix B)

The setting of the top-order estimate (see `Coercivity.lean`); `interp_step`, `interp_B2`
(Lemma B.2: integration by parts and the one-step estimate), `lap_chain`, `interp_B3`
(Lemma B.3: `|∇²g|²` against `|Δg|²` with a power weight).
-/

open Real Set MeasureTheory
open PDEResLib (bracket bracket_pos continuous_bracket_rpow fderiv_bracket_rpow norm_le_bracket
  one_le_bracket)
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

variable (P : ImplodingProfile)

/-! ### Top order (4.15)

The proof of (4.15) is split as in the paper. With `V = ΔᵏW`,

  `Δᵏ(L_{E,s}W) = L^{(k)}_{E,s} V + R_k W`,   `L^{(k)}_{E,s} V = L_{E,s}V − 2k M V`   (4.7),

where `M = ∂_ξ(c̄_xξ + Ū) Id + (∇C̄_s ⊗ e_P + e_P ⊗ ∇C̄_s)` (`commMat`) collects the leading
commutators of Lemma B.1 (`principalOp`), and `R_k` (`topRem`) is the lower-order remainder.

* `top_principal_le` ((4.9)–(4.13)): the weighted energy estimate of the principal part, with the
  `2k`-terms controlled by the weight condition (4.2a);
* `topRem_le` ((4.8)): `|R_k W| ≲ₖ Σ_{i<2k} ⟨X⟩^{−2k+i−r}|∇ⁱW|` for radial `W` (Lemma B.1 and the
  coefficient bounds (3.1a), (3.3a), (A.4), (A.5));
* `interp_B2`, `interp_B3` (Lemmas B.2, B.3, the latter for power weights);
* `remainder_absorb` ((4.14), **proved** from B.2, B.3) and `coercivity_top` (**proved** from the
  above, with `k₀ = max(6, ⌈(2a₁ + 1)/(2μ₁)⌉)`).
-/

section TopOrder

/-- The tuple `(e_{i 0}, …, e_{i (j-1)})` of coordinate vectors of `ℝ³`. -/
local notation "𝐞[" i "]" => fun l => EuclideanSpace.single ((i : Fin _ → Fin 3) l) (1 : ℝ)

/-- `|∇ʲf|² = Σ_{i : Fin j → Fin 3} |∂ᵢf|²` (the Euclidean norm of the `j`-tensor `∇ʲf`), with
`∂ᵢ f X = Dʲ f X (e_{i 0}, …, e_{i (j-1)})`. -/
def gradSq (j : ℕ) (f : R3 → St5) (X : R3) : ℝ :=
  ∑ i : Fin j → Fin 3, ‖iteratedFDeriv ℝ j f X 𝐞[i]‖ ^ 2

/-- `I_n = ∫ |∇ⁿf|² ⟨X⟩^{β_n}`, `β_n = 2nδ₁ + δ₂` (Lemma B.2). -/
def Iw (δ1 δ2 : ℝ) (n : ℕ) (f : R3 → St5) : ℝ :=
  ∫ X, bracket X ^ (2 * (n : ℝ) * δ1 + δ2) * gradSq n f X

/-- `gradSq j f X` is nonnegative. -/
theorem gradSq_nonneg (j : ℕ) (f : R3 → St5) (X : R3) : 0 ≤ gradSq j f X :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `gradSq 0 f X` equals the squared norm of `f X`. -/
theorem gradSq_zero (f : R3 → St5) (X : R3) : gradSq 0 f X = ‖f X‖ ^ 2 := by
  simp [gradSq]

/-- If `f` is of differentiability order `j`, then `gradSq j f` is continuous. -/
theorem continuous_gradSq (j : ℕ) {f : R3 → St5} (hf : ContDiff ℝ j f) :
    Continuous (gradSq j f) :=
  continuous_finsetSum _ fun _ _ =>
    (HyperbolicEquations.continuous_iteratedFDeriv_apply hf _).norm.pow 2

/-- If `X` lies outside the topological support of `f`, then `gradSq j f X` vanishes. -/
theorem gradSq_eq_zero {f : R3 → St5} {X : R3} (hX : X ∉ tsupport f) (j : ℕ) :
    gradSq j f X = 0 := by
  have h : iteratedFDeriv ℝ j f X = 0 :=
    Function.notMem_support.1 fun h => hX (support_iteratedFDeriv_subset j h)
  simp [gradSq, h]

/-- `Iw δ1 δ2 n f` is nonnegative. -/
theorem Iw_nonneg (δ1 δ2 : ℝ) (n : ℕ) (f : R3 → St5) : 0 ≤ Iw δ1 δ2 n f :=
  integral_nonneg fun X => mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le
    (gradSq_nonneg _ _ _)

/-! #### Lemma B.2: integration by parts and the one-step estimate -/

/-- Split the squared derivative energy of order `j + 1` according to the first coordinate
direction. -/
theorem gradSq_succ (j : ℕ) (f : R3 → St5) (X : R3) :
    gradSq (j + 1) f X = ∑ a : Fin 3, ∑ i : Fin j → Fin 3,
      ‖iteratedFDeriv ℝ (j + 1) f X 𝐞[Fin.cons a i]‖ ^ 2 := by
  unfold gradSq
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ fun p => rfl).symm

/-- `∂_{(a, i)} f = ∂_a ∂_i f` for `f` of class `C^{|i|+1}`. -/
theorem iteratedFDeriv_cons_eq (a : Fin 3) {j : ℕ} (i : Fin j → Fin 3) {f : R3 → St5}
    (hf : ContDiff ℝ (j + 1) f) :
    (fun X => iteratedFDeriv ℝ (j + 1) f X 𝐞[Fin.cons a i]) =
      HyperbolicEquations.pd a (fun X => iteratedFDeriv ℝ j f X 𝐞[i]) :=
  funext fun X => HyperbolicEquations.iteratedFDeriv_cons_apply
    ((hf.differentiable_iteratedFDeriv (by norm_cast; omega)) X) a i

/-- Assume `c` is continuous, `u` is continuous, `v` is continuous, and `u` has compact support.
Then `fun X => c X * RCLike.re ⟪u X, v X⟫ _ℂ` is integrable. -/
theorem integrable_re_inner {c : R3 → ℝ} (hc : Continuous c) {u v : R3 → St5}
    (hu : Continuous u) (hv : Continuous v) (huc : HasCompactSupport u) :
    Integrable fun X => c X * RCLike.re ⟪u X, v X⟫_ℂ :=
  (hc.mul (RCLike.continuous_re.comp (hu.inner hv))).integrable_of_hasCompactSupport
    (HasCompactSupport.intro huc.isCompact fun X hX => by
      simp [image_eq_zero_of_notMem_tsupport hX])

/-- Assume `c` is continuous, `u` is continuous, `v` is continuous, and `v` has compact support.
Then `fun X => c X * RCLike.re ⟪u X, v X⟫ _ℂ` is integrable. -/
theorem integrable_re_inner' {c : R3 → ℝ} (hc : Continuous c) {u v : R3 → St5}
    (hu : Continuous u) (hv : Continuous v) (hvc : HasCompactSupport v) :
    Integrable fun X => c X * RCLike.re ⟪u X, v X⟫_ℂ :=
  (hc.mul (RCLike.continuous_re.comp (hu.inner hv))).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hvc.isCompact fun X hX => by
      simp [image_eq_zero_of_notMem_tsupport hX])

/-- **Integration by parts**: `∫ w Re⟨∂ₐu, v⟩ = −∫ (w Re⟨u, ∂ₐv⟩ + ∂ₐw Re⟨u, v⟩)`. -/
theorem integral_ibp {w : R3 → ℝ} (hw : ContDiff ℝ ∞ w) {u v : R3 → St5}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (hv : ContDiff ℝ ∞ v) (a : Fin 3) :
    ∫ X, w X * RCLike.re ⟪HyperbolicEquations.pd a u X, v X⟫_ℂ =
      ∫ X, -(w X * RCLike.re ⟪u X, HyperbolicEquations.pd a v X⟫_ℂ +
        fderiv ℝ w X (e3 a) * RCLike.re ⟪u X, v X⟫_ℂ) := by
  set e : R3 := EuclideanSpace.single a 1
  set u1 := HyperbolicEquations.pd a u
  set v1 := HyperbolicEquations.pd a v
  have hu1 : ContDiff ℝ ∞ u1 := (hu.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hv1 : ContDiff ℝ ∞ v1 := (hv.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hu1c : HasCompactSupport u1 := huc.fderiv_apply (𝕜 := ℝ) e
  set φ : R3 → ℂ := fun X => ((w X : ℝ) : ℂ) * ⟪u X, v X⟫_ℂ
  have hφ : ContDiff ℝ ∞ φ :=
    (Complex.ofRealCLM.contDiff.comp hw).mul (hu.inner ℂ hv)
  have hφc : HasCompactSupport φ := huc.mono fun X hX h0 => hX (by simp [φ, h0])
  have h0 := HyperbolicEquations.SymmetricSystem.integral_fderiv_apply_eq_zero_of_isTestScalar
    hφ hφc e
  have hder : ∀ X, fderiv ℝ φ X e = ((fderiv ℝ w X e : ℝ) : ℂ) * ⟪u X, v X⟫_ℂ +
      ((w X : ℝ) : ℂ) * ⟪u X, v1 X⟫_ℂ + ((w X : ℝ) : ℂ) * ⟪u1 X, v X⟫_ℂ := fun X => by
    have hw' : DifferentiableAt ℝ (fun Y => ((w Y : ℝ) : ℂ)) X :=
      (Complex.ofRealCLM.differentiable.comp (hw.differentiable (by simp))) X
    have hi : DifferentiableAt ℝ (fun Y => ⟪u Y, v Y⟫_ℂ) X :=
      ((hu.differentiable (by simp)) X).inner ℂ ((hv.differentiable (by simp)) X)
    rw [show φ = fun Y => ((w Y : ℝ) : ℂ) * ⟪u Y, v Y⟫_ℂ from rfl, fderiv_fun_mul hw' hi]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [fderiv_inner_apply ℂ ((hu.differentiable (by simp)) X) ((hv.differentiable (by simp)) X)]
    have hc : fderiv ℝ (fun Y => ((w Y : ℝ) : ℂ)) X e = ((fderiv ℝ w X e : ℝ) : ℂ) := by
      have := (Complex.ofRealCLM.hasFDerivAt.comp X
        ((hw.differentiable (by simp)) X).hasFDerivAt).fderiv
      rw [show (fun Y => ((w Y : ℝ) : ℂ)) = Complex.ofRealCLM ∘ w from rfl, this]
      rfl
    rw [hc]
    change _ = _ * ⟪u X, v X⟫_ℂ + _ * ⟪u X, fderiv ℝ v X e⟫_ℂ + _ * ⟪fderiv ℝ u X e, v X⟫_ℂ
    ring
  simp only [hder] at h0
  have hcont : ∀ {p q : R3 → St5}, Continuous p → Continuous q →
      (HasCompactSupport p ∨ HasCompactSupport q) →
      ∀ {c : R3 → ℝ}, Continuous c → Integrable fun X => ((c X : ℝ) : ℂ) * ⟪p X, q X⟫_ℂ := by
    intro p q hp hq hpq c hc
    refine ((Complex.continuous_ofReal.comp hc).mul (hp.inner hq)).integrable_of_hasCompactSupport
      ?_
    rcases hpq with h | h
    · exact HasCompactSupport.intro h.isCompact fun X hX => by
        simp [image_eq_zero_of_notMem_tsupport hX]
    · exact HasCompactSupport.intro h.isCompact fun X hX => by
        simp [image_eq_zero_of_notMem_tsupport hX]
  have hwc := hw.continuous
  have hdw : Continuous fun X => fderiv ℝ w X e :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 := hcont hu.continuous hv.continuous (Or.inl huc) hdw
  have i2 := hcont hu.continuous hv1.continuous (Or.inl huc) hwc
  have i3 := hcont hu1.continuous hv.continuous (Or.inl hu1c) hwc
  have i12 : Integrable fun X => ((fderiv ℝ w X e : ℝ) : ℂ) * ⟪u X, v X⟫_ℂ +
      ((w X : ℝ) : ℂ) * ⟪u X, v1 X⟫_ℂ := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2] at h0
  have hre := congrArg RCLike.re h0
  rw [map_add, map_add, map_zero, ← integral_re i1, ← integral_re i2, ← integral_re i3] at hre
  have j1 : Integrable fun X => fderiv ℝ w X e * RCLike.re ⟪u X, v X⟫_ℂ :=
    integrable_re_inner hdw hu.continuous hv.continuous huc
  have j2 : Integrable fun X => w X * RCLike.re ⟪u X, v1 X⟫_ℂ :=
    integrable_re_inner hwc hu.continuous hv1.continuous huc
  rw [integral_neg, integral_add j2 j1]
  change ∫ X, w X * RCLike.re ⟪u1 X, v X⟫_ℂ = _
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at hre ⊢
  linarith

/-- **Integration by parts**: `∫ w |∂ₐg|² = −∫ (w Re⟨g, ∂ₐ²g⟩ + ∂ₐw Re⟨g, ∂ₐg⟩)`. -/
theorem integral_weight_pd_sq {w : R3 → ℝ} (hw : ContDiff ℝ ∞ w) {g : R3 → St5}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (a : Fin 3) :
    ∫ X, w X * ‖HyperbolicEquations.pd a g X‖ ^ 2 =
      ∫ X, -(w X * RCLike.re ⟪g X, HyperbolicEquations.pd a (HyperbolicEquations.pd a g) X⟫_ℂ +
        fderiv ℝ w X (e3 a) * RCLike.re ⟪g X, HyperbolicEquations.pd a g X⟫_ℂ) := by
  rw [← integral_ibp (v := HyperbolicEquations.pd a g) hw hg hgc (contDiff_pd hg a) a]
  congr 1; funext X
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Weighted AM–GM: `J^γ ab ≤ (t/2) J^α b² + (1/2t) J^β a²` when `2γ = α + β`. -/
theorem wamgm {J α β γ a b t : ℝ} (hJ : 0 < J) (hγ : 2 * γ = α + β) (ht : 0 < t) :
    J ^ γ * (a * b) ≤ t / 2 * (J ^ α * b ^ 2) + 1 / (2 * t) * (J ^ β * a ^ 2) := by
  have hsq : (J ^ γ) ^ 2 = J ^ α * J ^ β := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ.le, ← Real.rpow_add hJ]
    congr 1; push_cast; linarith
  set P := J ^ α * b ^ 2
  set Q := J ^ β * a ^ 2
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hR : (J ^ γ * (a * b)) ^ 2 = P * Q := by
    rw [mul_pow, hsq]; simp only [P, Q]; ring
  have e : (t / 2 * P + 1 / (2 * t) * Q) ^ 2 =
      (t / 2 * P - 1 / (2 * t) * Q) ^ 2 + P * Q := by field_simp; ring
  have key : (J ^ γ * (a * b)) ^ 2 ≤ (t / 2 * P + 1 / (2 * t) * Q) ^ 2 := by
    rw [hR, e]; nlinarith [sq_nonneg (t / 2 * P - 1 / (2 * t) * Q)]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq key (by positivity))

/-- The absolute value of `fderiv ℝ (fun Y => bracket Y ^ β) X (e3 a)` is bounded above by `|β| *
bracket X ^ (β - 1)`. -/
theorem abs_fderiv_bracket_rpow_le (β : ℝ) (X : R3) (a : Fin 3) :
    |fderiv ℝ (fun Y => bracket Y ^ β) X (e3 a)| ≤ |β| * bracket X ^ (β - 1) := by
  rw [fderiv_bracket_rpow]
  have hj := bracket_pos X
  have hin : |inner ℝ X (e3 a)| ≤ bracket X := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    simp only [e3, PiLp.norm_single, norm_one, mul_one]
    exact norm_le_bracket X
  rw [abs_mul, abs_mul, abs_div, abs_of_pos hj, abs_of_pos (Real.rpow_pos_of_pos hj _)]
  have : |inner ℝ X (e3 a)| / bracket X ≤ 1 := (div_le_one hj).2 hin
  have h0 : 0 ≤ |β| * bracket X ^ (β - 1) := by positivity
  nlinarith [abs_nonneg (inner ℝ X (e3 a)), div_nonneg (abs_nonneg (inner ℝ X (e3 a))) hj.le]

/-- The terms with two equal leading coordinate directions are bounded by the full squared
derivative energy of order `n + 2`. -/
theorem gradSq_diag_le (n : ℕ) (f : R3 → St5) (X : R3) :
    ∑ a : Fin 3, ∑ i : Fin n → Fin 3,
      ‖iteratedFDeriv ℝ (n + 1 + 1) f X 𝐞[Fin.cons a (Fin.cons a i)]‖ ^ 2 ≤ gradSq (n + 2) f X := by
  rw [gradSq_succ]
  refine Finset.sum_le_sum fun a _ => ?_
  have h : ∑ i' : Fin (n + 1) → Fin 3, ‖iteratedFDeriv ℝ (n + 1 + 1) f X 𝐞[Fin.cons a i']‖ ^ 2 =
      ∑ b : Fin 3, ∑ i : Fin n → Fin 3,
        ‖iteratedFDeriv ℝ (n + 1 + 1) f X 𝐞[Fin.cons a (Fin.cons b i)]‖ ^ 2 := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ fun p => rfl).symm
  rw [h]
  exact Finset.single_le_sum (f := fun b => ∑ i : Fin n → Fin 3,
    ‖iteratedFDeriv ℝ (n + 1 + 1) f X 𝐞[Fin.cons a (Fin.cons b i)]‖ ^ 2)
    (fun b _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)

/-- Summing the squared derivative energy over a redundant three-dimensional coordinate index
gives three times that energy. -/
theorem sum_const_gradSq (n : ℕ) (f : R3 → St5) (X : R3) :
    ∑ _a : Fin 3, ∑ i : Fin n → Fin 3, ‖iteratedFDeriv ℝ n f X 𝐞[i]‖ ^ 2 = 3 * gradSq n f X := by
  simp [gradSq]

/-- If `f` has compact support, then the map `fun X => c X * gradSq j f X` has compact support. -/
theorem hasCompactSupport_gradSq_mul {f : R3 → St5} (hf : HasCompactSupport f) (c : R3 → ℝ)
    (j : ℕ) : HasCompactSupport fun X => c X * gradSq j f X :=
  HasCompactSupport.intro hf fun X hX => by rw [gradSq_eq_zero hX, mul_zero]

/-- If `IsTestField f`, then `fun X => bracket X ^ β * gradSq j f X` is integrable. -/
theorem integrable_bracket_gradSq {f : R3 → St5} (hf : IsTestField f) (β : ℝ) (j : ℕ) :
    Integrable fun X => bracket X ^ β * gradSq j f X :=
  ((continuous_bracket_rpow β).mul (continuous_gradSq j (hf.1.of_le (by exact_mod_cast le_top))))
    |>.integrable_of_hasCompactSupport (hasCompactSupport_gradSq_mul hf.2 _ j)

/-- The pointwise integrand of the integration by parts. -/
def ibpDens (β : ℝ) (n : ℕ) (f : R3 → St5) (X : R3) : ℝ :=
  ∑ a : Fin 3, ∑ i : Fin n → Fin 3, -(bracket X ^ β * RCLike.re ⟪iteratedFDeriv ℝ n f X 𝐞[i],
    iteratedFDeriv ℝ (n + 1 + 1) f X 𝐞[Fin.cons a (Fin.cons a i)]⟫_ℂ +
      fderiv ℝ (fun Y => bracket Y ^ β) X (e3 a) *
        RCLike.re ⟪iteratedFDeriv ℝ n f X 𝐞[i], iteratedFDeriv ℝ (n + 1) f X 𝐞[Fin.cons a i]⟫_ℂ)

/-- If `IsTestField f`, then `∫ X, bracket X ^ β * gradSq (n + 1) f X` is the integral `∫ X,
ibpDens β n f X`. -/
theorem integral_bracket_gradSq_succ {f : R3 → St5} (hf : IsTestField f) (β : ℝ) (n : ℕ) :
    ∫ X, bracket X ^ β * gradSq (n + 1) f X = ∫ X, ibpDens β n f X := by
  have hw : ContDiff ℝ ∞ fun Y : R3 => bracket Y ^ β := (good_bracket_rpow β).2
  have hc : ∀ r : ℕ, ContDiff ℝ r f := fun r => contDiff_infty.1 hf.1 r
  have hg : ∀ i : Fin n → Fin 3, ContDiff ℝ ∞ (fun X => iteratedFDeriv ℝ n f X 𝐞[i]) := fun i =>
    PDEResLib.contDiff_iteratedFDeriv_apply hf.1 n _
  have hgc : ∀ i : Fin n → Fin 3, HasCompactSupport (fun X => iteratedFDeriv ℝ n f X 𝐞[i]) :=
    fun i => HyperbolicEquations.hasCompactSupport_iteratedFDeriv_apply hf.2 n _
  have e1 : ∀ a (i : Fin n → Fin 3),
      (fun X => iteratedFDeriv ℝ (n + 1 + 1) f X 𝐞[Fin.cons a (Fin.cons a i)]) =
        HyperbolicEquations.pd a (HyperbolicEquations.pd a
          (fun X => iteratedFDeriv ℝ n f X 𝐞[i])) := fun a i => by
    rw [iteratedFDeriv_cons_eq a _ (hc (n + 1 + 1)), iteratedFDeriv_cons_eq a i (hc (n + 1))]
  have hI : ∀ a (i : Fin n → Fin 3), Integrable fun X =>
      bracket X ^ β * ‖iteratedFDeriv ℝ (n + 1) f X 𝐞[Fin.cons a i]‖ ^ 2 := fun a i =>
    ((continuous_bracket_rpow β).mul
      ((HyperbolicEquations.continuous_iteratedFDeriv_apply (hc (n + 1)) _).norm.pow 2))
      |>.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (HyperbolicEquations.hasCompactSupport_iteratedFDeriv_apply hf.2
        (n + 1) 𝐞[Fin.cons a i]).isCompact fun X hX => by
          simp [image_eq_zero_of_notMem_tsupport hX])
  have hD : ∀ a (i : Fin n → Fin 3), Integrable fun X =>
      -(bracket X ^ β * RCLike.re ⟪iteratedFDeriv ℝ n f X 𝐞[i],
          iteratedFDeriv ℝ (n + 1 + 1) f X 𝐞[Fin.cons a (Fin.cons a i)]⟫_ℂ +
        fderiv ℝ (fun Y => bracket Y ^ β) X (e3 a) *
          RCLike.re ⟪iteratedFDeriv ℝ n f X 𝐞[i],
            iteratedFDeriv ℝ (n + 1) f X 𝐞[Fin.cons a i]⟫_ℂ) := fun a i => by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have h1 := HyperbolicEquations.continuous_iteratedFDeriv_apply (hc n) 𝐞[i]
      have h2 := HyperbolicEquations.continuous_iteratedFDeriv_apply (hc (n + 1 + 1))
        𝐞[Fin.cons a (Fin.cons a i)]
      have h3 := HyperbolicEquations.continuous_iteratedFDeriv_apply (hc (n + 1)) 𝐞[Fin.cons a i]
      have h4 : Continuous fun X => fderiv ℝ (fun Y => bracket Y ^ β) X (e3 a) :=
        (hw.continuous_fderiv (by simp)).clm_apply continuous_const
      exact (((continuous_bracket_rpow β).mul (RCLike.continuous_re.comp (h1.inner h2))).add
        (h4.mul (RCLike.continuous_re.comp (h1.inner h3)))).neg
    · exact HasCompactSupport.intro (hgc i).isCompact fun X hX => by
        have : iteratedFDeriv ℝ n f X 𝐞[i] = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun X => iteratedFDeriv ℝ n f X 𝐞[i]) hX
        simp [this]
  simp only [gradSq_succ, Finset.mul_sum, ibpDens]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => hI a i,
    integral_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => hD a i]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun i _ => hI a i, integral_finsetSum _ fun i _ => hD a i]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := integral_weight_pd_sq hw (hg i) (hgc i) a
  rw [← e1 a i, ← iteratedFDeriv_cons_eq a i (hc (n + 1))] at this
  exact this

/-- The weighted terms from integration by parts are bounded pointwise by squared norms of the
three input vectors with the two Young parameters. -/
theorem ibp_pt {β δ1 t s : ℝ} (hδ1' : δ1 ≤ 1) (ht : 0 < t) (hs : 0 < s) (X : R3) (a : Fin 3)
    (x y1 y2 : St5) :
    -(bracket X ^ β * RCLike.re ⟪x, y2⟫_ℂ + fderiv ℝ (fun Y => bracket Y ^ β) X (e3 a) *
        RCLike.re ⟪x, y1⟫_ℂ) ≤
      t / 2 * (bracket X ^ (β + 2 * δ1) * ‖y2‖ ^ 2) + 1 / (2 * t) * (bracket X ^ (β - 2 * δ1) *
          ‖x‖ ^ 2) +
        |β| * (s / 2 * (bracket X ^ β * ‖y1‖ ^ 2) +
          1 / (2 * s) * (bracket X ^ (β - 2 * δ1) * ‖x‖ ^ 2)) := by
  have hj := bracket_pos X
  have hre : ∀ u v : St5, -RCLike.re ⟪u, v⟫_ℂ ≤ ‖u‖ * ‖v‖ ∧ |RCLike.re ⟪u, v⟫_ℂ| ≤ ‖u‖ * ‖v‖ :=
    fun u v => ⟨(neg_le_abs _).trans ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm u v)),
      (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm u v)⟩
  have h1 : -(bracket X ^ β * RCLike.re ⟪x, y2⟫_ℂ) ≤
      t / 2 * (bracket X ^ (β + 2 * δ1) * ‖y2‖ ^ 2) +
        1 / (2 * t) * (bracket X ^ (β - 2 * δ1) * ‖x‖ ^ 2) := by
    have := wamgm (γ := β) (α := β + 2 * δ1) (β := β - 2 * δ1) hj (by ring) ht
      (a := ‖x‖) (b := ‖y2‖)
    have h := mul_le_mul_of_nonneg_left (hre x y2).1 (Real.rpow_pos_of_pos hj β).le
    linarith
  have h2 : -(fderiv ℝ (fun Y => bracket Y ^ β) X (e3 a) * RCLike.re ⟪x, y1⟫_ℂ) ≤
      |β| * (s / 2 * (bracket X ^ β * ‖y1‖ ^ 2) + 1 / (2 * s) * (bracket X ^ (β - 2 * δ1) *
          ‖x‖ ^ 2)) := by
    have hd := abs_fderiv_bracket_rpow_le β X a
    have hpow : bracket X ^ (β - 1) ≤ bracket X ^ (β - δ1) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_bracket X) (by linarith)
    have := wamgm (γ := β - δ1) (α := β) (β := β - 2 * δ1) hj (by ring) hs
      (a := ‖x‖) (b := ‖y1‖)
    have hxy : 0 ≤ ‖x‖ * ‖y1‖ := by positivity
    calc -(fderiv ℝ (fun Y => bracket Y ^ β) X (e3 a) * RCLike.re ⟪x, y1⟫_ℂ)
        ≤ |fderiv ℝ (fun Y => bracket Y ^ β) X (e3 a)| * (‖x‖ * ‖y1‖) := by
          refine (neg_le_abs _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hre x y1).2 (abs_nonneg _)
      _ ≤ |β| * bracket X ^ (β - δ1) * (‖x‖ * ‖y1‖) := by
          refine mul_le_mul_of_nonneg_right (hd.trans ?_) hxy
          exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = |β| * (bracket X ^ (β - δ1) * (‖x‖ * ‖y1‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (abs_nonneg _)
  linarith

/-- Assume `δ1 ≤ 1`, `0 < t`, and `0 < s`. Then `ibpDens β n f X` is bounded above by `t / 2 *
(bracket X ^ (β + 2 * δ1) * gradSq (n + 2) f X) + (3 / (2 * t) + 3 * |β| / (2 * s)) * (bracket X ^
(β - 2 * δ1) * gradSq n f X) + |β| * s / 2 * (bracket X ^ β * gradSq (n + 1) f X)`. -/
theorem ibpDens_le {β δ1 t s : ℝ} (hδ1' : δ1 ≤ 1) (ht : 0 < t) (hs : 0 < s) (n : ℕ)
    (f : R3 → St5) (X : R3) :
    ibpDens β n f X ≤ t / 2 * (bracket X ^ (β + 2 * δ1) * gradSq (n + 2) f X) +
      (3 / (2 * t) + 3 * |β| / (2 * s)) * (bracket X ^ (β - 2 * δ1) * gradSq n f X) +
        |β| * s / 2 * (bracket X ^ β * gradSq (n + 1) f X) := by
  have hj := bracket_pos X
  have hpt := fun a (i : Fin n → Fin 3) => ibp_pt (β := β) hδ1' ht hs X a
    (iteratedFDeriv ℝ n f X 𝐞[i]) (iteratedFDeriv ℝ (n + 1) f X 𝐞[Fin.cons a i])
    (iteratedFDeriv ℝ (n + 1 + 1) f X 𝐞[Fin.cons a (Fin.cons a i)])
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => hpt a i).trans ?_
  have hsplit : ∑ a : Fin 3, ∑ i : Fin n → Fin 3,
      (t / 2 * (bracket X ^ (β + 2 * δ1) *
          ‖iteratedFDeriv ℝ (n + 1 + 1) f X 𝐞[Fin.cons a (Fin.cons a i)]‖ ^ 2) +
        1 / (2 * t) * (bracket X ^ (β - 2 * δ1) * ‖iteratedFDeriv ℝ n f X 𝐞[i]‖ ^ 2) +
        |β| * (s / 2 * (bracket X ^ β * ‖iteratedFDeriv ℝ (n + 1) f X 𝐞[Fin.cons a i]‖ ^ 2) +
          1 / (2 * s) * (bracket X ^ (β - 2 * δ1) * ‖iteratedFDeriv ℝ n f X 𝐞[i]‖ ^ 2))) =
      t / 2 * bracket X ^ (β + 2 * δ1) * (∑ a : Fin 3, ∑ i : Fin n → Fin 3,
        ‖iteratedFDeriv ℝ (n + 1 + 1) f X 𝐞[Fin.cons a (Fin.cons a i)]‖ ^ 2) +
      (1 / (2 * t) + |β| / (2 * s)) * bracket X ^ (β - 2 * δ1) *
        (∑ _a : Fin 3, ∑ i : Fin n → Fin 3, ‖iteratedFDeriv ℝ n f X 𝐞[i]‖ ^ 2) +
      |β| * s / 2 * bracket X ^ β * (∑ a : Fin 3, ∑ i : Fin n → Fin 3,
        ‖iteratedFDeriv ℝ (n + 1) f X 𝐞[Fin.cons a i]‖ ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, sum_const_gradSq, ← gradSq_succ]
  have hd := gradSq_diag_le n f X
  have hp : 0 ≤ t / 2 * bracket X ^ (β + 2 * δ1) := by positivity
  have := mul_le_mul_of_nonneg_left hd hp
  have e : (1 / (2 * t) + |β| / (2 * s)) * bracket X ^ (β - 2 * δ1) * (3 * gradSq n f X) =
      (3 / (2 * t) + 3 * |β| / (2 * s)) * (bracket X ^ (β - 2 * δ1) * gradSq n f X) := by ring
  nlinarith

/-- **The one-step estimate** `I_{n+1} ≤ t I_{n+2} + C_t I_n`. -/
theorem interp_step {δ1 : ℝ} (_hδ1 : 0 < δ1) (hδ1' : δ1 ≤ 1) (δ2 : ℝ) (n : ℕ) {t : ℝ}
    (ht : 0 < t) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : R3 → St5, IsTestField f →
      Iw δ1 δ2 (n + 1) f ≤ t * Iw δ1 δ2 (n + 2) f + C * Iw δ1 δ2 n f := by
  set β := 2 * ((n + 1 : ℕ) : ℝ) * δ1 + δ2
  set B := |β|
  have hB : 0 ≤ B := abs_nonneg _
  set s := 1 / (B + 1)
  have hs : 0 < s := by positivity
  have hBs : B * s ≤ 1 := by
    simp only [s]; rw [mul_one_div, div_le_one (by positivity)]; linarith
  refine ⟨2 * (3 / (2 * (t / 2)) + 3 * B / (2 * s)), by positivity, fun f hf => ?_⟩
  have e2 : 2 * ((n + 2 : ℕ) : ℝ) * δ1 + δ2 = β + 2 * δ1 := by simp only [β]; push_cast; ring
  have e0 : 2 * (n : ℝ) * δ1 + δ2 = β - 2 * δ1 := by simp only [β]; push_cast; ring
  have hI : Iw δ1 δ2 (n + 1) f = ∫ X, ibpDens β n f X := integral_bracket_gradSq_succ hf β n
  have hR : Integrable fun X => t / 2 / 2 * (bracket X ^ (β + 2 * δ1) * gradSq (n + 2) f X) +
      (3 / (2 * (t / 2)) + 3 * B / (2 * s)) * (bracket X ^ (β - 2 * δ1) * gradSq n f X) +
        B * s / 2 * (bracket X ^ β * gradSq (n + 1) f X) :=
    (((integrable_bracket_gradSq hf _ _).const_mul _).add
      ((integrable_bracket_gradSq hf _ _).const_mul _)).add
      ((integrable_bracket_gradSq hf _ _).const_mul _)
  have hint : ∫ X, (t / 2 / 2 * (bracket X ^ (β + 2 * δ1) * gradSq (n + 2) f X) +
      (3 / (2 * (t / 2)) + 3 * B / (2 * s)) * (bracket X ^ (β - 2 * δ1) * gradSq n f X) +
        B * s / 2 * (bracket X ^ β * gradSq (n + 1) f X)) =
      t / 2 / 2 * Iw δ1 δ2 (n + 2) f + (3 / (2 * (t / 2)) + 3 * B / (2 * s)) * Iw δ1 δ2 n f +
        B * s / 2 * Iw δ1 δ2 (n + 1) f := by
    have i1 : Integrable fun X => t / 2 / 2 * (bracket X ^ (β + 2 * δ1) * gradSq (n + 2) f X) :=
      (integrable_bracket_gradSq hf _ _).const_mul _
    have i2 : Integrable fun X => (3 / (2 * (t / 2)) + 3 * B / (2 * s)) *
        (bracket X ^ (β - 2 * δ1) * gradSq n f X) := (integrable_bracket_gradSq hf _ _).const_mul _
    have i3 : Integrable fun X => B * s / 2 * (bracket X ^ β * gradSq (n + 1) f X) :=
      (integrable_bracket_gradSq hf _ _).const_mul _
    have i12 : Integrable fun X => t / 2 / 2 * (bracket X ^ (β + 2 * δ1) * gradSq (n + 2) f X) +
        (3 / (2 * (t / 2)) + 3 * B / (2 * s)) * (bracket X ^ (β - 2 * δ1) * gradSq n f X) :=
      i1.add i2
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul]
    simp only [Iw, e2, e0]
    rfl
  have hle : Iw δ1 δ2 (n + 1) f ≤ t / 2 / 2 * Iw δ1 δ2 (n + 2) f +
      (3 / (2 * (t / 2)) + 3 * B / (2 * s)) * Iw δ1 δ2 n f + B * s / 2 * Iw δ1 δ2 (n + 1) f := by
    rw [← hint, hI]
    by_cases hD : Integrable (ibpDens β n f)
    · exact integral_mono hD hR fun X => ibpDens_le hδ1' (half_pos ht) hs n f X
    · rw [integral_undef hD]
      refine integral_nonneg fun X => ?_
      have := gradSq_nonneg (n + 2) f X
      have := gradSq_nonneg n f X
      have := gradSq_nonneg (n + 1) f X
      have := bracket_pos X
      positivity
  have h0 := Iw_nonneg δ1 δ2 (n + 1) f
  have h2 := Iw_nonneg δ1 δ2 (n + 2) f
  have h3 : B * s / 2 * Iw δ1 δ2 (n + 1) f ≤ 1 / 2 * Iw δ1 δ2 (n + 1) f :=
    mul_le_mul_of_nonneg_right (by linarith) h0
  nlinarith [mul_nonneg ht.le h2]

/-- `I_n ≤ ε I_{n+1} + C_ε I_0`. -/
theorem interp_one {δ1 : ℝ} (hδ1 : 0 < δ1) (hδ1' : δ1 ≤ 1) (δ2 : ℝ) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : R3 → St5, IsTestField f →
      Iw δ1 δ2 n f ≤ ε * Iw δ1 δ2 (n + 1) f + C * Iw δ1 δ2 0 f := by
  induction n generalizing ε with
  | zero =>
    exact ⟨1, zero_le_one, fun f _ => by
      have := Iw_nonneg δ1 δ2 1 f
      nlinarith [Iw_nonneg δ1 δ2 0 f]⟩
  | succ n ih =>
    obtain ⟨C1, hC1, h1⟩ := interp_step hδ1 hδ1' δ2 n (half_pos hε)
    obtain ⟨C2, hC2, h2⟩ := ih (ε := 1 / (2 * C1 + 2)) (by positivity)
    refine ⟨2 * C1 * C2, by positivity, fun f hf => ?_⟩
    have a1 := h1 f hf
    have a2 := h2 f hf
    have hI := Iw_nonneg δ1 δ2 (n + 1) f
    have hI0 := Iw_nonneg δ1 δ2 0 f
    have hc : C1 * (1 / (2 * C1 + 2)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have a3 := mul_le_mul_of_nonneg_left a2 hC1
    have a4 : C1 * (1 / (2 * C1 + 2) * Iw δ1 δ2 (n + 1) f) ≤ 1 / 2 * Iw δ1 δ2 (n + 1) f := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc hI
    have e : n + 1 + 1 = n + 2 := rfl
    rw [e]
    nlinarith

/-- **Lemma B.2** ([23, Lemma C.2]; weighted interpolation): for `δ₁ ∈ (0, 1]`, `n < m` and
`ν > 0`, `I_n ≤ ν I_m + C_{ν,n,m} I_0`. -/
theorem interp_B2 {δ1 : ℝ} (hδ1 : 0 < δ1) (hδ1' : δ1 ≤ 1) (δ2 : ℝ) {n m : ℕ} (hnm : n < m)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, ∀ f : R3 → St5, IsTestField f →
      Iw δ1 δ2 n f ≤ ν * Iw δ1 δ2 m f + C * Iw δ1 δ2 0 f := by
  induction m, hnm using Nat.le_induction generalizing ν with
  | base => obtain ⟨C, -, h⟩ := interp_one hδ1 hδ1' δ2 n hν; exact ⟨C, h⟩
  | succ m hm ih =>
    obtain ⟨C1, h1⟩ := ih (ν := 1) one_pos
    obtain ⟨C2, -, h2⟩ := interp_one hδ1 hδ1' δ2 m hν
    refine ⟨C1 + C2, fun f hf => ?_⟩
    have := h1 f hf
    have := h2 f hf
    linarith

/-! #### Lemma B.3: `|∇²g|²` against `|Δg|²` with a power weight -/

section B3

open HyperbolicEquations (pd pd_pd_comm)

/-- One integration by parts in each of the directions `a`, `b`. -/
theorem level_ab (β : ℝ) {g : R3 → St5} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (a b : Fin 3) :
    ∫ X, bracket X ^ β * ‖pd a (pd b g) X‖ ^ 2 =
      ∫ X, (bracket X ^ β * RCLike.re ⟪pd a (pd a g) X, pd b (pd b g) X⟫_ℂ +
        fderiv ℝ (fun Y => bracket Y ^ β) X (e3 b) * RCLike.re ⟪pd a (pd a g) X, pd b g X⟫_ℂ -
        fderiv ℝ (fun Y => bracket Y ^ β) X (e3 a) * RCLike.re ⟪pd b g X, pd a (pd b g) X⟫_ℂ) := by
  have hw : ContDiff ℝ ∞ fun Y : R3 => bracket Y ^ β := (good_bracket_rpow β).2
  have hwc := hw.continuous
  have hdw : ∀ c : Fin 3, Continuous fun X => fderiv ℝ (fun Y => bracket Y ^ β) X (e3 c) := fun c =>
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  set gb := pd b g
  set H := pd a (pd a g)
  have hgb : ContDiff ℝ ∞ gb := LinearStability.contDiff_pd hg b
  have hgbc : HasCompactSupport gb := LinearStability.hasCompactSupport_pd hgc b
  have hH : ContDiff ℝ ∞ H := LinearStability.contDiff_pd (LinearStability.contDiff_pd hg a) a
  have hHc : HasCompactSupport H := LinearStability.hasCompactSupport_pd
      (LinearStability.hasCompactSupport_pd hgc a) a
  have hcomm : pd a (pd a gb) = pd b H := by
    simp only [gb, H]
    rw [pd_pd_comm (contDiff_infty.1 hg 2) a b,
      pd_pd_comm (contDiff_infty.1 (LinearStability.contDiff_pd hg a) 2) a b]
  have s1 := integral_weight_pd_sq hw hgb hgbc a
  rw [hcomm] at s1
  have s3 := integral_ibp hw hH hHc hgb b
  have hsym : ∀ X, RCLike.re ⟪gb X, pd b H X⟫_ℂ = RCLike.re ⟪pd b H X, gb X⟫_ℂ := fun X =>
    inner_re_symm _ _
  simp only [hsym] at s1
  have i1 : Integrable fun X => bracket X ^ β * RCLike.re ⟪pd b H X, gb X⟫_ℂ :=
    integrable_re_inner' hwc (LinearStability.contDiff_pd hH b).continuous hgb.continuous hgbc
  have i2 : Integrable fun X => fderiv ℝ (fun Y => bracket Y ^ β) X (e3 a) *
      RCLike.re ⟪gb X, pd a gb X⟫_ℂ :=
    integrable_re_inner (hdw a) hgb.continuous (LinearStability.contDiff_pd hgb a).continuous hgbc
  have i3 : Integrable fun X => bracket X ^ β * RCLike.re ⟪H X, pd b gb X⟫_ℂ :=
    integrable_re_inner hwc hH.continuous (LinearStability.contDiff_pd hgb b).continuous hHc
  have i4 : Integrable fun X => fderiv ℝ (fun Y => bracket Y ^ β) X (e3 b) *
      RCLike.re ⟪H X, gb X⟫_ℂ :=
    integrable_re_inner (hdw b) hH.continuous hgb.continuous hHc
  rw [integral_neg, integral_add i1 i2] at s1
  rw [integral_neg, integral_add i3 i4] at s3
  have i34 : Integrable fun X => bracket X ^ β * RCLike.re ⟪H X, pd b gb X⟫_ℂ +
      fderiv ℝ (fun Y => bracket Y ^ β) X (e3 b) * RCLike.re ⟪H X, gb X⟫_ℂ := i3.add i4
  rw [integral_sub i34 i2, integral_add i3 i4]
  have e : pd a gb = pd a (pd b g) := rfl
  rw [e] at s1 i2
  linarith

/-- `|∂ψ| |⟨u, v⟩| ≤ |β| ((s/2) ψ |v|² + (1/2s) ⟨X⟩^{β−2δ₁} |u|²)` for `ψ = ⟨X⟩^β`. -/
theorem abs_dw_inner_le {β δ1 s : ℝ} (hδ1' : δ1 ≤ 1) (hs : 0 < s) (X : R3) (c : Fin 3)
    (u v : St5) :
    |fderiv ℝ (fun Y => bracket Y ^ β) X (e3 c) * RCLike.re ⟪u, v⟫_ℂ| ≤
      |β| * (s / 2 * (bracket X ^ β * ‖v‖ ^ 2) + 1 / (2 * s) * (bracket X ^ (β - 2 * δ1) *
          ‖u‖ ^ 2)) := by
  have hj := bracket_pos X
  have hd := abs_fderiv_bracket_rpow_le β X c
  have hpow : bracket X ^ (β - 1) ≤ bracket X ^ (β - δ1) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_bracket X) (by linarith)
  have := wamgm (γ := β - δ1) (α := β) (β := β - 2 * δ1) hj (by ring) hs (a := ‖u‖) (b := ‖v‖)
  have hre : |RCLike.re ⟪u, v⟫_ℂ| ≤ ‖u‖ * ‖v‖ :=
    (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm u v)
  have hxy : 0 ≤ ‖u‖ * ‖v‖ := by positivity
  rw [abs_mul]
  calc |fderiv ℝ (fun Y => bracket Y ^ β) X (e3 c)| * |RCLike.re ⟪u, v⟫_ℂ|
      ≤ |β| * bracket X ^ (β - δ1) * (‖u‖ * ‖v‖) :=
        mul_le_mul (hd.trans (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))) hre
          (abs_nonneg _) (by positivity)
    _ = |β| * (bracket X ^ (β - δ1) * (‖u‖ * ‖v‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this (abs_nonneg _)

/-- The second-order sums `Σ_{a,b} |∂ₐ∂_b g|²` and `Σ_b |∂_b g|²`. -/
def sq2 (g : R3 → St5) (X : R3) : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, ‖pd a (pd b g) X‖ ^ 2

/-- Sum of the squared norms of the three spatial partial derivatives of `g` at `X`. -/
def sq1 (g : R3 → St5) (X : R3) : ℝ := ∑ b : Fin 3, ‖pd b g X‖ ^ 2

/-- `∑ a : Fin 3, ∑ b : Fin 3, RCLike.re ⟪pd a (pd a g) X, pd b (pd b g) X⟫_ℂ` equals the squared
norm of `lap g X`. -/
theorem sum_inner_lap (g : R3 → St5) (X : R3) :
    ∑ a : Fin 3, ∑ b : Fin 3, RCLike.re ⟪pd a (pd a g) X, pd b (pd b g) X⟫_ℂ = ‖lap g X‖ ^ 2 := by
  rw [lap_eq]
  change _ = ‖∑ i : Fin 3, pd i (pd i g) X‖ ^ 2
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  simp only [sum_inner, inner_sum, map_sum]
  exact Finset.sum_comm

/-- **The `|∇²g|²` vs `|Δg|²` estimate** with the weight `ψ = ⟨X⟩^β`:
`∫ ψ |∇²g|² ≤ ∫ ψ |Δg|² + |β| (2s ∫ ψ |∇²g|² + (3/s) ∫ ⟨X⟩^{β−2δ₁} |∇g|²)`. -/
theorem level_le {β δ1 s : ℝ} (hδ1' : δ1 ≤ 1) (hs : 0 < s) {g : R3 → St5}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∫ X, bracket X ^ β * sq2 g X ≤ (∫ X, bracket X ^ β * ‖lap g X‖ ^ 2) +
      |β| * (2 * s * (∫ X, bracket X ^ β * sq2 g X) +
        3 / s * ∫ X, bracket X ^ (β - 2 * δ1) * sq1 g X) := by
  have hw : ContDiff ℝ ∞ fun Y : R3 => bracket Y ^ β := (good_bracket_rpow β).2
  have hwc := hw.continuous
  have hdw : ∀ c : Fin 3, Continuous fun X => fderiv ℝ (fun Y => bracket Y ^ β) X (e3 c) := fun c =>
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpc : ∀ a b, Continuous (pd a (pd b g)) := fun a b =>
    (LinearStability.contDiff_pd (LinearStability.contDiff_pd hg b) a).continuous
  have hpcc : ∀ a b, HasCompactSupport (pd a (pd b g)) := fun a b =>
    LinearStability.hasCompactSupport_pd (LinearStability.hasCompactSupport_pd hgc b) a
  have hp1 : ∀ b, Continuous (pd b g) := fun b => (LinearStability.contDiff_pd hg b).continuous
  have hp1c : ∀ b, HasCompactSupport (pd b g) := fun b => LinearStability.hasCompactSupport_pd hgc b
  have hsqi : ∀ {c : R3 → ℝ}, Continuous c → ∀ {u : R3 → St5}, Continuous u →
      HasCompactSupport u → Integrable fun X => c X * ‖u X‖ ^ 2 := fun hc u hu huc =>
    (hc.mul (hu.norm.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.intro
      huc.isCompact fun X hX => by simp [image_eq_zero_of_notMem_tsupport hX])
  set T : Fin 3 → Fin 3 → R3 → ℝ := fun a b X =>
    bracket X ^ β * RCLike.re ⟪pd a (pd a g) X, pd b (pd b g) X⟫_ℂ +
      fderiv ℝ (fun Y => bracket Y ^ β) X (e3 b) * RCLike.re ⟪pd a (pd a g) X, pd b g X⟫_ℂ -
      fderiv ℝ (fun Y => bracket Y ^ β) X (e3 a) * RCLike.re ⟪pd b g X, pd a (pd b g) X⟫_ℂ
  have hT : ∀ a b, Integrable (T a b) := fun a b =>
    ((integrable_re_inner hwc (hpc a a) (hpc b b) (hpcc a a)).add
      (integrable_re_inner (hdw b) (hpc a a) (hp1 b) (hpcc a a))).sub
      (integrable_re_inner (hdw a) (hp1 b) (hpc a b) (hp1c b))
  have hL : ∫ X, bracket X ^ β * sq2 g X = ∫ X, ∑ a : Fin 3, ∑ b : Fin 3, T a b X := by
    simp only [sq2, Finset.mul_sum]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      hsqi hwc (hpc a b) (hpcc a b), integral_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun b _ => hT a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hsqi hwc (hpc a b) (hpcc a b),
      integral_finsetSum _ fun b _ => hT a b]
    exact Finset.sum_congr rfl fun b _ => level_ab β hg hgc a b
  have hI2 : Integrable fun X => bracket X ^ β * sq2 g X := by
    simp only [sq2, Finset.mul_sum]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      hsqi hwc (hpc a b) (hpcc a b)
  have hI1 : Integrable fun X => bracket X ^ (β - 2 * δ1) * sq1 g X := by
    simp only [sq1, Finset.mul_sum]
    exact integrable_finsetSum _ fun b _ => hsqi (continuous_bracket_rpow _) (hp1 b) (hp1c b)
  have hIl : Integrable fun X => bracket X ^ β * ‖lap g X‖ ^ 2 :=
    hsqi hwc (contDiff_lap hg).continuous (hasCompactSupport_lap hgc)
  have hR : Integrable fun X => bracket X ^ β * ‖lap g X‖ ^ 2 +
      |β| * (2 * s * (bracket X ^ β * sq2 g X) + 3 / s * (bracket X ^ (β - 2 * δ1) * sq1 g X)) :=
    hIl.add (((hI2.const_mul _).add (hI1.const_mul _)).const_mul _)
  have hRint : ∫ X, (bracket X ^ β * ‖lap g X‖ ^ 2 +
      |β| * (2 * s * (bracket X ^ β * sq2 g X) + 3 / s * (bracket X ^ (β - 2 * δ1) * sq1 g X))) =
      (∫ X, bracket X ^ β * ‖lap g X‖ ^ 2) + |β| * (2 * s * (∫ X, bracket X ^ β * sq2 g X) +
        3 / s * ∫ X, bracket X ^ (β - 2 * δ1) * sq1 g X) := by
    have h23 : Integrable fun X => 2 * s * (bracket X ^ β * sq2 g X) +
        3 / s * (bracket X ^ (β - 2 * δ1) * sq1 g X) := (hI2.const_mul _).add (hI1.const_mul _)
    rw [integral_add hIl (h23.const_mul _), integral_const_mul,
      integral_add (hI2.const_mul _) (hI1.const_mul _), integral_const_mul, integral_const_mul]
  rw [← hRint, hL]
  refine integral_mono (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    hT a b) hR fun X => ?_
  -- pointwise
  have hj := bracket_pos X
  have hψ : 0 ≤ bracket X ^ β := (Real.rpow_pos_of_pos hj _).le
  have hsplit : ∑ a : Fin 3, ∑ b : Fin 3, T a b X = bracket X ^ β * ‖lap g X‖ ^ 2 +
      ∑ a : Fin 3, ∑ b : Fin 3,
        (fderiv ℝ (fun Y => bracket Y ^ β) X (e3 b) * RCLike.re ⟪pd a (pd a g) X, pd b g X⟫_ℂ -
        fderiv ℝ (fun Y => bracket Y ^ β) X (e3 a) * RCLike.re ⟪pd b g X, pd a (pd b g) X⟫_ℂ) := by
    rw [← sum_inner_lap, Finset.mul_sum]
    simp only [Finset.mul_sum, T, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hsplit]
  refine add_le_add le_rfl ?_
  have hpt : ∀ a b : Fin 3,
      fderiv ℝ (fun Y => bracket Y ^ β) X (e3 b) * RCLike.re ⟪pd a (pd a g) X, pd b g X⟫_ℂ -
        fderiv ℝ (fun Y => bracket Y ^ β) X (e3 a) * RCLike.re ⟪pd b g X, pd a (pd b g) X⟫_ℂ ≤
      |β| * (s / 2 * (bracket X ^ β * ‖pd a (pd a g) X‖ ^ 2) +
        1 / (2 * s) * (bracket X ^ (β - 2 * δ1) * ‖pd b g X‖ ^ 2)) +
      |β| * (s / 2 * (bracket X ^ β * ‖pd a (pd b g) X‖ ^ 2) +
        1 / (2 * s) * (bracket X ^ (β - 2 * δ1) * ‖pd b g X‖ ^ 2)) := fun a b => by
    have h1 := abs_dw_inner_le (β := β) hδ1' hs X b (pd b g X) (pd a (pd a g) X)
    have h2 := abs_dw_inner_le (β := β) hδ1' hs X a (pd b g X) (pd a (pd b g) X)
    rw [inner_re_symm] at h1
    have := le_abs_self (fderiv ℝ (fun Y => bracket Y ^ β) X (e3 b) *
      RCLike.re ⟪pd a (pd a g) X, pd b g X⟫_ℂ)
    have := neg_abs_le (fderiv ℝ (fun Y => bracket Y ^ β) X (e3 a) *
      RCLike.re ⟪pd b g X, pd a (pd b g) X⟫_ℂ)
    linarith
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b).trans ?_
  have hdiag : ∑ a : Fin 3, ‖pd a (pd a g) X‖ ^ 2 ≤ sq2 g X := by
    unfold sq2
    exact Finset.sum_le_sum fun a _ => Finset.single_le_sum (f := fun b =>
      ‖pd a (pd b g) X‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have e : ∑ a : Fin 3, ∑ b : Fin 3,
      (|β| * (s / 2 * (bracket X ^ β * ‖pd a (pd a g) X‖ ^ 2) +
        1 / (2 * s) * (bracket X ^ (β - 2 * δ1) * ‖pd b g X‖ ^ 2)) +
      |β| * (s / 2 * (bracket X ^ β * ‖pd a (pd b g) X‖ ^ 2) +
        1 / (2 * s) * (bracket X ^ (β - 2 * δ1) * ‖pd b g X‖ ^ 2))) =
      |β| * (s / 2 * bracket X ^ β * (3 * ∑ a : Fin 3, ‖pd a (pd a g) X‖ ^ 2) +
        s / 2 * bracket X ^ β * sq2 g X + 1 / s * bracket X ^ (β - 2 * δ1) * (3 * sq1 g X)) := by
    simp only [sq2, sq1, Fin.sum_univ_three]
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h0 : 0 ≤ s / 2 * bracket X ^ β := by positivity
  have := mul_le_mul_of_nonneg_left hdiag h0
  calc s / 2 * bracket X ^ β * (3 * ∑ a : Fin 3, ‖pd a (pd a g) X‖ ^ 2) +
        s / 2 * bracket X ^ β * sq2 g X + 1 / s * bracket X ^ (β - 2 * δ1) * (3 * sq1 g X)
      = 3 * (s / 2 * bracket X ^ β * ∑ a : Fin 3, ‖pd a (pd a g) X‖ ^ 2) +
        s / 2 * bracket X ^ β * sq2 g X + 3 / s * (bracket X ^ (β - 2 * δ1) * sq1 g X) := by ring
    _ ≤ 3 * (s / 2 * bracket X ^ β * sq2 g X) +
        s / 2 * bracket X ^ β * sq2 g X + 3 / s * (bracket X ^ (β - 2 * δ1) * sq1 g X) := by
        gcongr
    _ = _ := by ring

/-- Assume `c` is continuous, `u` is continuous, and `u` has compact support. Then `fun X => c X *
‖u X‖ ^ 2` is integrable. -/
theorem integrable_mul_norm_sq {c : R3 → ℝ} (hc : Continuous c) {u : R3 → St5}
    (hu : Continuous u) (huc : HasCompactSupport u) : Integrable fun X => c X * ‖u X‖ ^ 2 :=
  (hc.mul (hu.norm.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.intro
    huc.isCompact fun X hX => by simp [image_eq_zero_of_notMem_tsupport hX])

/-- Assume `c` is continuous, `g` is smooth, and `g` has compact support. Then `fun X => c X * sq2
g X` is integrable. -/
theorem integrable_sq2 {c : R3 → ℝ} (hc : Continuous c) {g : R3 → St5} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) : Integrable fun X => c X * sq2 g X := by
  simp only [sq2, Finset.mul_sum]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_mul_norm_sq hc (LinearStability.contDiff_pd (LinearStability.contDiff_pd hg b)
        a).continuous
      (LinearStability.hasCompactSupport_pd (LinearStability.hasCompactSupport_pd hgc b) a)

/-- Assume `c` is continuous, `g` is smooth, and `g` has compact support. Then `fun X => c X * sq1
g X` is integrable. -/
theorem integrable_sq1 {c : R3 → ℝ} (hc : Continuous c) {g : R3 → St5} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) : Integrable fun X => c X * sq1 g X := by
  simp only [sq1, Finset.mul_sum]
  exact integrable_finsetSum _ fun b _ =>
    integrable_mul_norm_sq hc (LinearStability.contDiff_pd hg b).continuous
        (LinearStability.hasCompactSupport_pd hgc b)

/-- `∂^γ Δg = Σₐ ∂^{(a, a, γ)} g`. -/
theorem iteratedFDeriv_lap_apply {g : R3 → St5} {j : ℕ} (hg : ContDiff ℝ (j + 1 + 1) g)
    (γ : Fin j → Fin 3) (X : R3) :
    iteratedFDeriv ℝ j (lap g) X 𝐞[γ] =
      ∑ a : Fin 3, iteratedFDeriv ℝ (j + 1 + 1) g X 𝐞[Fin.cons a (Fin.cons a γ)] := by
  have hg' : ContDiff ℝ (j + 1) g := hg.of_le (by norm_cast; omega)
  have h2 : ∀ a, ContDiff ℝ j (pd a (pd a g)) := fun a =>
    HyperbolicEquations.SymmetricSystem.contDiff_pd_of_contDiff_succ
      (HyperbolicEquations.SymmetricSystem.contDiff_pd_of_contDiff_succ hg a) a
  have e : lap g = pd 0 (pd 0 g) + pd 1 (pd 1 g) + pd 2 (pd 2 g) := by
    simp [lap, Fin.sum_univ_three]
  have e2 : ∀ a, iteratedFDeriv ℝ j (pd a (pd a g)) X 𝐞[γ] =
      iteratedFDeriv ℝ (j + 1 + 1) g X 𝐞[Fin.cons a (Fin.cons a γ)] := fun a => by
    rw [HyperbolicEquations.SymmetricSystem.iteratedFDeriv_pd_apply
      (HyperbolicEquations.SymmetricSystem.contDiff_pd_of_contDiff_succ hg a).contDiffAt,
      HyperbolicEquations.SymmetricSystem.iteratedFDeriv_pd_apply hg.contDiffAt]
  have h01 : ContDiff ℝ j (pd 0 (pd 0 g) + pd 1 (pd 1 g)) := (h2 0).add (h2 1)
  rw [e, iteratedFDeriv_add_apply (h01.contDiffAt) (h2 2).contDiffAt,
    iteratedFDeriv_add_apply (h2 0).contDiffAt (h2 1).contDiffAt, Fin.sum_univ_three]
  simp only [add_apply, e2]

/-- `Δ ∂^γ g = Σₐ ∂^{(a, a, γ)} g`. -/
theorem lap_iteratedFDeriv_apply {g : R3 → St5} {j : ℕ} (hg : ContDiff ℝ (j + 1 + 1) g)
    (γ : Fin j → Fin 3) (X : R3) :
    lap (fun X => iteratedFDeriv ℝ j g X 𝐞[γ]) X =
      ∑ a : Fin 3, iteratedFDeriv ℝ (j + 1 + 1) g X 𝐞[Fin.cons a (Fin.cons a γ)] := by
  rw [lap_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← iteratedFDeriv_cons_eq a γ (hg.of_le (by norm_cast; omega)),
    ← iteratedFDeriv_cons_eq a _ hg]

/-- The squared norm of `∑ a, x a` is bounded above by `3 * ∑ a, ‖x a‖ ^ 2`. -/
theorem norm_sum3_sq_le (x : Fin 3 → St5) : ‖∑ a, x a‖ ^ 2 ≤ 3 * ∑ a, ‖x a‖ ^ 2 := by
  have h : ‖x 0 + x 1 + x 2‖ ≤ ‖x 0‖ + ‖x 1‖ + ‖x 2‖ :=
    (norm_add_le _ _).trans (by linarith [norm_add_le (x 0) (x 1)])
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have h0 := norm_nonneg (x 0 + x 1 + x 2)
  have h1 := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖), sq_nonneg (‖x 0‖ - ‖x 2‖), sq_nonneg (‖x 1‖ - ‖x 2‖)]

/-- `|∇ʲΔg|² ≤ 3 |∇^{j+2}g|²`. -/
theorem gradSq_lap_le {g : R3 → St5} (hg : ContDiff ℝ ∞ g) (j : ℕ) (X : R3) :
    gradSq j (lap g) X ≤ 3 * gradSq (j + 2) g X := by
  unfold gradSq
  simp only [iteratedFDeriv_lap_apply (hg.of_le (by exact_mod_cast le_top))]
  refine (Finset.sum_le_sum fun γ _ => norm_sum3_sq_le _).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact gradSq_diag_le j g X

/-- Expand the squared derivative energy of order `j + 2` by singling out the first two coordinate
directions. -/
theorem gradSq_succ_succ (j : ℕ) (f : R3 → St5) (X : R3) :
    gradSq (j + 2) f X = ∑ γ : Fin j → Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
      ‖iteratedFDeriv ℝ (j + 1 + 1) f X 𝐞[Fin.cons a (Fin.cons b γ)]‖ ^ 2 := by
  rw [gradSq_succ]
  have h : ∀ a : Fin 3,
      ∑ i' : Fin (j + 1) → Fin 3, ‖iteratedFDeriv ℝ (j + 1 + 1) f X 𝐞[Fin.cons a i']‖ ^ 2 =
        ∑ b : Fin 3, ∑ γ : Fin j → Fin 3,
          ‖iteratedFDeriv ℝ (j + 1 + 1) f X 𝐞[Fin.cons a (Fin.cons b γ)]‖ ^ 2 := by
    intro a
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ fun p => rfl).symm
  simp only [h]
  calc ∑ a : Fin 3, ∑ b : Fin 3, ∑ γ : Fin j → Fin 3,
        ‖iteratedFDeriv ℝ (j + 1 + 1) f X 𝐞[Fin.cons a (Fin.cons b γ)]‖ ^ 2
      = ∑ a : Fin 3, ∑ γ : Fin j → Fin 3, ∑ b : Fin 3,
        ‖iteratedFDeriv ℝ (j + 1 + 1) f X 𝐞[Fin.cons a (Fin.cons b γ)]‖ ^ 2 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- `∫ ψ |∇^{j+2}h|² ≤ ∫ ψ |∇ʲΔh|² + |β| (2s ∫ ψ |∇^{j+2}h|² + (3/s) ∫ ⟨X⟩^{β−2δ₁} |∇^{j+1}h|²)`. -/
theorem level_gradSq {β δ1 s : ℝ} (hδ1' : δ1 ≤ 1) (hs : 0 < s) {h : R3 → St5}
    (hh : IsTestField h) (j : ℕ) :
    ∫ X, bracket X ^ β * gradSq (j + 2) h X ≤ (∫ X, bracket X ^ β * gradSq j (lap h) X) +
      |β| * (2 * s * (∫ X, bracket X ^ β * gradSq (j + 2) h X) +
        3 / s * ∫ X, bracket X ^ (β - 2 * δ1) * gradSq (j + 1) h X) := by
  have hc : ∀ r : ℕ, ContDiff ℝ r h := fun r => contDiff_infty.1 hh.1 r
  let D (γ : Fin j → Fin 3) (X : R3) : St5 := iteratedFDeriv ℝ j h X 𝐞[γ]
  have hg (γ : Fin j → Fin 3) : ContDiff ℝ ∞ (D γ) :=
    PDEResLib.contDiff_iteratedFDeriv_apply hh.1 j _
  have hgc (γ : Fin j → Fin 3) : HasCompactSupport (D γ) :=
    HyperbolicEquations.hasCompactSupport_iteratedFDeriv_apply hh.2 j _
  have hw := continuous_bracket_rpow (E := R3) β
  have hw' := continuous_bracket_rpow (E := R3) (β - 2 * δ1)
  have P1 : ∀ X, bracket X ^ β * gradSq (j + 2) h X =
      ∑ γ : Fin j → Fin 3, bracket X ^ β * sq2 (D γ) X :=
      fun X => by
    rw [gradSq_succ_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [sq2, D]
    refine congrArg (fun t => bracket X ^ β * t) ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [HyperbolicEquations.iteratedFDeriv_cons_apply
      (((hc (j + 1 + 1)).differentiable_iteratedFDeriv (by norm_cast; omega)) X),
      iteratedFDeriv_cons_eq b γ (hc (j + 1))]
  have P2 : ∀ X, bracket X ^ β * gradSq j (lap h) X =
      ∑ γ : Fin j → Fin 3, bracket X ^ β * ‖lap (D γ) X‖ ^ 2 :=
      fun X => by
    rw [gradSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [D]
    rw [iteratedFDeriv_lap_apply (hc (j + 1 + 1)), lap_iteratedFDeriv_apply (hc (j + 1 + 1))]
  have P3 : ∀ X, bracket X ^ (β - 2 * δ1) * gradSq (j + 1) h X =
      ∑ γ : Fin j → Fin 3,
        bracket X ^ (β - 2 * δ1) * sq1 (D γ) X := fun X => by
    rw [gradSq_succ, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [sq1, D]
    refine congrArg (fun t => bracket X ^ (β - 2 * δ1) * t) ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [HyperbolicEquations.iteratedFDeriv_cons_apply
      (((hc (j + 1)).differentiable_iteratedFDeriv (by norm_cast; omega)) X)]
  simp only [P1, P2, P3]
  rw [integral_finsetSum _ fun γ _ => integrable_sq2 hw (hg γ) (hgc γ),
    integral_finsetSum _ fun γ _ => integrable_mul_norm_sq hw (contDiff_lap (hg γ)).continuous
      (hasCompactSupport_lap (hgc γ)),
    integral_finsetSum _ fun γ _ => integrable_sq1 hw' (hg γ) (hgc γ)]
  have each (γ : Fin j → Fin 3) := level_le (g := D γ) (β := β) hδ1' hs (hg γ) (hgc γ)
  refine (Finset.sum_le_sum (s := Finset.univ) fun γ _ => each γ).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]

/-- `∫ X, bracket X ^ β * gradSq j h X` is nonnegative. -/
theorem integral_gradSq_nonneg (β : ℝ) (j : ℕ) (h : R3 → St5) :
    0 ≤ ∫ X, bracket X ^ β * gradSq j h X :=
  integral_nonneg fun X => mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le
    (gradSq_nonneg _ _ _)

/-- If `IsTestField h`, then `∫ X, bracket X ^ β * gradSq j (lap h) X` is bounded above by `3 * ∫
X, bracket X ^ β * gradSq (j + 2) h X`. -/
theorem integral_gradSq_lap_le (β : ℝ) {h : R3 → St5} (hh : IsTestField h) (j : ℕ) :
    ∫ X, bracket X ^ β * gradSq j (lap h) X ≤ 3 * ∫ X, bracket X ^ β * gradSq (j + 2) h X := by
  rw [← integral_const_mul]
  refine integral_mono (integrable_bracket_gradSq ⟨contDiff_lap hh.1, hasCompactSupport_lap hh.2⟩
    β j) ((integrable_bracket_gradSq hh β _).const_mul _) fun X => ?_
  have := gradSq_lap_le hh.1 j X
  have hp : 0 ≤ bracket X ^ β := (Real.rpow_pos_of_pos (bracket_pos X) _).le
  calc bracket X ^ β * gradSq j (lap h) X ≤ bracket X ^ β * (3 * gradSq (j + 2) h X) :=
        mul_le_mul_of_nonneg_left this hp
    _ = 3 * (bracket X ^ β * gradSq (j + 2) h X) := by ring

/-- **Iteration**: `∫ ψ |∇^{2m}h|² ≤ ∫ ψ |Δᵐh|² + |β| 3ᵐ m (2s ∫ ψ |∇^{2m}h|²
+ (3/s) ∫ ⟨X⟩^{β−2δ₁} |∇^{2m−1}h|²)`. -/
theorem lap_chain {β δ1 s : ℝ} (hδ1' : δ1 ≤ 1) (hs : 0 < s) (m : ℕ) :
    ∀ h : R3 → St5, IsTestField h →
      ∫ X, bracket X ^ β * gradSq (2 * m) h X ≤ (∫ X, bracket X ^ β * ‖lapIter m h X‖ ^ 2) +
        |β| * 3 ^ m * m * (2 * s * (∫ X, bracket X ^ β * gradSq (2 * m) h X) +
          3 / s * ∫ X, bracket X ^ (β - 2 * δ1) * gradSq (2 * m - 1) h X) := by
  induction m with
  | zero =>
    intro h _
    simp [gradSq_zero, lapIter]
  | succ m ih =>
    intro h hh
    have hl : IsTestField (lap h) := ⟨contDiff_lap hh.1, hasCompactSupport_lap hh.2⟩
    have e1 : 2 * (m + 1) = 2 * m + 2 := by ring
    have e2 : 2 * m + 2 - 1 = 2 * m + 1 := by omega
    have e3 : lapIter (m + 1) h = lapIter m (lap h) := rfl
    rw [e1, e2, e3]
    have L := level_gradSq (β := β) hδ1' hs hh (2 * m)
    have IH := ih (lap h) hl
    set A := ∫ X, bracket X ^ β * gradSq (2 * m + 2) h X
    set A' := ∫ X, bracket X ^ (β - 2 * δ1) * gradSq (2 * m + 1) h X
    set B := ∫ X, bracket X ^ β * gradSq (2 * m) (lap h) X
    set B' := ∫ X, bracket X ^ (β - 2 * δ1) * gradSq (2 * m - 1) (lap h) X
    have hA0 : 0 ≤ A := integral_gradSq_nonneg _ _ _
    have hA'0 : 0 ≤ A' := integral_gradSq_nonneg _ _ _
    have hB : B ≤ 3 * A := integral_gradSq_lap_le β hh (2 * m)
    set K := |β| * 3 ^ m * (m : ℝ)
    have hK : 0 ≤ K := by positivity
    have hKB : K * (2 * s * B + 3 / s * B') ≤ 3 * K * (2 * s * A + 3 / s * A') := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · simp [K, hm]
      · have hB' : B' ≤ 3 * A' := by
          have := integral_gradSq_lap_le (β - 2 * δ1) hh (2 * m - 1)
          rwa [show 2 * m - 1 + 2 = 2 * m + 1 by omega] at this
        have : 2 * s * B + 3 / s * B' ≤ 3 * (2 * s * A + 3 / s * A') := by
          have h1 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 2 * s)
          have h2 := mul_le_mul_of_nonneg_left hB' (by positivity : (0 : ℝ) ≤ 3 / s)
          linarith
        calc K * (2 * s * B + 3 / s * B') ≤ K * (3 * (2 * s * A + 3 / s * A')) :=
              mul_le_mul_of_nonneg_left this hK
          _ = 3 * K * (2 * s * A + 3 / s * A') := by ring
    have hQ : 0 ≤ 2 * s * A + 3 / s * A' := by positivity
    have hc : 3 * K + |β| ≤ |β| * 3 ^ (m + 1) * ((m + 1 : ℕ) : ℝ) := by
      simp only [K]
      push_cast
      have h3 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
      have hb := abs_nonneg β
      have : |β| * 1 ≤ |β| * 3 ^ m := mul_le_mul_of_nonneg_left h3 hb
      have e : |β| * 3 ^ (m + 1) * ((m : ℝ) + 1) = 3 * (|β| * 3 ^ m * m) + 3 * (|β| * 3 ^ m) := by
        ring
      rw [e]
      linarith
    have hcQ := mul_le_mul_of_nonneg_right hc hQ
    linarith

end B3

/-- **Lemma B.3, (B.2a)** ([23, Lemma C.3]), for the power weight `ψ_{2n} = ⟨X⟩^{β_{2n}}`:
`∫ |∇²ⁿf|² ψ_{2n} ≤ (1 + ν) ∫ |Δⁿf|² ψ_{2n} + C_{ν,n} ∫ |f|² ⟨X⟩^{β₀}`. -/
theorem interp_B3 {δ1 : ℝ} (hδ1 : 0 < δ1) (hδ1' : δ1 ≤ 1) (δ2 : ℝ) (n : ℕ) {ν : ℝ}
    (hν : 0 < ν) :
    ∃ C : ℝ, ∀ f : R3 → St5, IsTestField f →
      Iw δ1 δ2 (2 * n) f ≤ (1 + ν) * (∫ X, bracket X ^ (2 * ((2 * n : ℕ) : ℝ) * δ1 + δ2) *
        ‖lapIter n f X‖ ^ 2) + C * Iw δ1 δ2 0 f := by
  rcases n with _ | n'
  · refine ⟨0, fun f hf => ?_⟩
    have e : Iw δ1 δ2 (2 * 0) f = ∫ X, bracket X ^ (2 * ((2 * 0 : ℕ) : ℝ) * δ1 + δ2) *
        ‖lapIter 0 f X‖ ^ 2 := by
      unfold Iw; congr 1; funext X; rw [gradSq_zero]; rfl
    have h0 : 0 ≤ ∫ X, bracket X ^ (2 * ((2 * 0 : ℕ) : ℝ) * δ1 + δ2) * ‖lapIter 0 f X‖ ^ 2 :=
      integral_nonneg fun X => mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le (sq_nonneg _)
    rw [e, zero_mul, add_zero]
    nlinarith
  set N := n' + 1 with hN
  set β := 2 * ((2 * N : ℕ) : ℝ) * δ1 + δ2 with hβ
  set K := |β| * 3 ^ N * (N : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  set θ := ν / (2 * (1 + ν)) with hθ
  have hθ0 : 0 < θ := by positivity
  set s := θ / (2 * (K + 1)) with hs
  have hs0 : 0 < s := by positivity
  set D := K * (3 / s) with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨C2, hC2⟩ := interp_B2 hδ1 hδ1' δ2 (n := 2 * N - 1) (m := 2 * N) (by omega)
    (ν := θ / (D + 1)) (by positivity)
  refine ⟨(1 + ν) * (D * C2), fun f hf => ?_⟩
  have hP := lap_chain (β := β) hδ1' hs0 N f hf
  have e : β - 2 * δ1 = 2 * ((2 * N - 1 : ℕ) : ℝ) * δ1 + δ2 := by
    rw [show 2 * N - 1 = 2 * n' + 1 by omega, hβ, hN]; push_cast; ring
  have hA' : ∫ X, bracket X ^ (β - 2 * δ1) * gradSq (2 * N - 1) f X = Iw δ1 δ2 (2 * N - 1) f := by
    unfold Iw; rw [e]
  have hA : ∫ X, bracket X ^ β * gradSq (2 * N) f X = Iw δ1 δ2 (2 * N) f := rfl
  rw [hA', hA] at hP
  have hB2 := hC2 f hf
  set A := Iw δ1 δ2 (2 * N) f
  set A' := Iw δ1 δ2 (2 * N - 1) f
  set I0 := Iw δ1 δ2 0 f
  set L := ∫ X, bracket X ^ β * ‖lapIter N f X‖ ^ 2
  have hA0 : 0 ≤ A := Iw_nonneg _ _ _ _
  have h1 : 2 * s * K ≤ θ := by
    rw [hs]
    rw [show 2 * (θ / (2 * (K + 1))) * K = θ * (K / (K + 1)) by field_simp]
    have : K / (K + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith
  have h2 : D * (θ / (D + 1)) ≤ θ := by
    rw [show D * (θ / (D + 1)) = θ * (D / (D + 1)) by field_simp]
    have : D / (D + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith
  have hP' : A ≤ L + 2 * s * K * A + D * A' := by
    have : K * (2 * s * A + 3 / s * A') = 2 * s * K * A + D * A' := by rw [hD]; ring
    linarith
  have h3 : D * A' ≤ D * (θ / (D + 1)) * A + D * C2 * I0 := by
    have := mul_le_mul_of_nonneg_left hB2 hD0
    linarith
  have h4 : 2 * s * K * A ≤ θ * A := mul_le_mul_of_nonneg_right h1 hA0
  have h5 : D * (θ / (D + 1)) * A ≤ θ * A := mul_le_mul_of_nonneg_right h2 hA0
  have h6 : A * (1 - 2 * θ) ≤ L + D * C2 * I0 := by linarith
  have h7 : (1 + ν) * (1 - 2 * θ) = 1 := by rw [hθ]; field_simp; ring
  have h8 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 1 + ν)
  have h9 : (1 + ν) * (A * (1 - 2 * θ)) = A := by
    rw [mul_left_comm, h7, mul_one]
  rw [h9] at h8
  linarith

end TopOrder

end LinearStability

end FluidEquations.CompressibleEuler.Implosion
