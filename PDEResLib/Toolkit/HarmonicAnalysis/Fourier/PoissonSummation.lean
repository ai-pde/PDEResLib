import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Algebra.Module.ZLattice.Summable

/-!
# Poisson summation on `ℝ^ι`

For a continuous function `f : EuclideanSpace ℝ ι → ℂ` with polynomial decay
`‖f x‖ ≤ C (1 + ‖x‖)^{-N}`, `N > card ι`, whose Fourier transform is summable over the
lattice `ℤ^ι`, we prove **Poisson's summation formula**

  `∑ m ∈ ℤ^ι, f m = ∑ k ∈ ℤ^ι, 𝓕 f k`,   `𝓕 f ξ = ∫ f(x) e^{-2πi x·ξ} dx`

(`PoissonSummation.tsum_eq_tsum_fourier`), and its corollary for Schwartz functions
(`PoissonSummation.schwartz_tsum_eq_tsum_fourier`, `LatticePointBall.poissonSummation3`).

The proof mirrors Mathlib's one-dimensional `Real.tsum_eq_tsum_fourier`: periodise `f` to
`F(x) = ∑ f(x + m)`, which descends to a continuous function on the torus `𝕋^ι`
(`UnitAddTorus ι`); its `k`-th multivariate Fourier coefficient is `𝓕 f (k)`
(`mFourierCoeff_torusLift`; the integral over the fundamental cube `[0,1)^ι` of the
periodisation is unfolded with `ZSpan.isAddFundamentalDomain`), and the pointwise convergence of
the multivariate Fourier series (`UnitAddTorus.hasSum_mFourier_series_apply_of_summable`) at `0`
gives the formula.

* `latticePt`, `latticeEquiv`: `ℤ^ι` as points of `EuclideanSpace ℝ ι` and as the `ℤ`-span `Λ` of
  the standard basis.
* `summable_one_add_norm_latticePt_pow_inv`: `∑ (1 + ‖m‖)^{-N} < ∞` for `N > card ι`.
* `cube`, `isAddFundamentalDomain_cube`, `integral_eq_tsum_cube`:
  `∫ g = ∑_{z ∈ Λ} ∫_{[0,1)^ι} g(z + x)`.
* `proj`, `isQuotientMap_proj`: the quotient map `ℝ^ι → 𝕋^ι`.
* `periodize`, `torusLiftCM`: the periodisation and its descent to the torus.
* `tsum_eq_tsum_fourier`: Poisson summation under decay + summability hypotheses.
* `schwartz_tsum_eq_tsum_fourier`: Poisson summation for Schwartz functions.
-/

open MeasureTheory Module Set Topology Filter
open scoped FourierTransform RealInnerProductSpace SchwartzMap

namespace PoissonSummation


variable {ι : Type*} [Fintype ι]

/-! ### The lattice `ℤ^ι` -/

/-- The lattice point `m ∈ ℤ^ι` as an element of `EuclideanSpace ℝ ι`. -/
def latticePt (m : ι → ℤ) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ (m i : ℝ)

omit [Fintype ι] in
/-- `latticePt m i` equals `(m i : ℝ)`. -/
@[simp] lemma latticePt_apply (m : ι → ℤ) (i : ι) : latticePt m i = (m i : ℝ) := rfl

omit [Fintype ι] in
/-- `latticePt` preserves addition. -/
lemma latticePt_add (m m' : ι → ℤ) : latticePt (m + m') = latticePt m + latticePt m' := by
  ext i; simp

omit [Fintype ι] in
/-- `latticePt (0 : ι → ℤ)` vanishes. -/
lemma latticePt_zero : latticePt (0 : ι → ℤ) = 0 := by
  ext i; simp

omit [Fintype ι] in
/-- `latticePt` commutes with negation. -/
lemma latticePt_neg (m : ι → ℤ) : latticePt (-m) = -latticePt m := by
  ext i; simp

/-- The standard basis of `EuclideanSpace ℝ ι`. -/
noncomputable abbrev stdBasis : Basis ι ℝ (EuclideanSpace ℝ ι) :=
  (EuclideanSpace.basisFun ι ℝ).toBasis

/-- The lattice `ℤ^ι ⊆ EuclideanSpace ℝ ι` as the `ℤ`-span of the standard basis. -/
noncomputable abbrev Λ : Submodule ℤ (EuclideanSpace ℝ ι) :=
  Submodule.span ℤ (Set.range (stdBasis (ι := ι)))

/-- `(stdBasis (ι := ι)).repr x i` equals `x i`. -/
lemma stdBasis_repr (x : EuclideanSpace ℝ ι) (i : ι) : (stdBasis (ι := ι)).repr x i = x i := by
  simp [stdBasis, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]

/-- `x` belongs to `(Λ : Submodule ℤ (EuclideanSpace ℝ ι))` if and only if for every `i`, there
exists `n : ℤ` such that `(n : ℝ)` equals `x i`. -/
lemma mem_Λ_iff (x : EuclideanSpace ℝ ι) :
    x ∈ (Λ : Submodule ℤ (EuclideanSpace ℝ ι)) ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = x i := by
  rw [Basis.mem_span_iff_repr_mem]
  simp only [stdBasis_repr, Set.mem_range, algebraMap_int_eq, Int.coe_castRingHom]

/-- `latticePt m` belongs to `(Λ : Submodule ℤ (EuclideanSpace ℝ ι))`. -/
lemma latticePt_mem (m : ι → ℤ) : latticePt m ∈ (Λ : Submodule ℤ (EuclideanSpace ℝ ι)) :=
  (mem_Λ_iff _).2 fun i ↦ ⟨m i, rfl⟩

/-- `ℤ^ι ≃ Λ`. -/
noncomputable def latticeEquiv : (ι → ℤ) ≃ (Λ : Submodule ℤ (EuclideanSpace ℝ ι)) where
  toFun m := ⟨latticePt m, latticePt_mem m⟩
  invFun z i := ⌊(z : EuclideanSpace ℝ ι) i⌋
  left_inv m := by ext i; simp
  right_inv z := by
    ext i
    obtain ⟨n, hn⟩ := (mem_Λ_iff _).1 z.property i
    simp [← hn]

/-- `((latticeEquiv m : (Λ : Submodule ℤ (EuclideanSpace ℝ ι))) : EuclideanSpace ℝ ι)` equals
`latticePt m`. -/
@[simp] lemma latticeEquiv_apply_coe (m : ι → ℤ) :
    ((latticeEquiv m : (Λ : Submodule ℤ (EuclideanSpace ℝ ι))) : EuclideanSpace ℝ ι)
      = latticePt m := rfl

/-- `finrank ℤ (Λ : Submodule ℤ (EuclideanSpace ℝ ι))` equals `Fintype.card ι`. -/
lemma finrank_Λ : finrank ℤ (Λ : Submodule ℤ (EuclideanSpace ℝ ι)) = Fintype.card ι := by
  rw [ZLattice.rank ℝ, finrank_euclideanSpace]

/-- Summability of `(1 + ‖z‖)^{-N}` over the lattice `Λ` for `N > card ι`. -/
lemma summable_Λ_one_add_norm_pow_inv {N : ℕ} (hN : Fintype.card ι < N) :
    Summable fun z : (Λ : Submodule ℤ (EuclideanSpace ℝ ι)) ↦
      ((1 + ‖(z : EuclideanSpace ℝ ι)‖) ^ N)⁻¹ := by
  have h := ZLattice.summable_norm_pow_inv (Λ : Submodule ℤ (EuclideanSpace ℝ ι)) N
    (by rw [finrank_Λ]; exact hN)
  refine Summable.of_norm_bounded_eventually
    (g := fun z : (Λ : Submodule ℤ (EuclideanSpace ℝ ι)) ↦ ‖z‖⁻¹ ^ N) h ?_
  have hfin : ({(0 : (Λ : Submodule ℤ (EuclideanSpace ℝ ι)))} : Set _).Finite :=
    Set.finite_singleton _
  filter_upwards [hfin.compl_mem_cofinite] with z hz
  have hz0 : (z : EuclideanSpace ℝ ι) ≠ 0 := by
    intro h0; apply hz; simp only [Set.mem_singleton_iff]; exact Subtype.ext h0
  have hpos : 0 < ‖(z : EuclideanSpace ℝ ι)‖ := norm_pos_iff.2 hz0
  rw [norm_inv, norm_pow, Real.norm_of_nonneg (by positivity), inv_pow]
  have hz' : ‖z‖ = ‖(z : EuclideanSpace ℝ ι)‖ := rfl
  rw [hz']
  gcongr
  linarith

/-- Summability of `(1 + ‖m‖)^{-N}` over `ℤ^ι` for `N > card ι`. -/
lemma summable_one_add_norm_latticePt_pow_inv {N : ℕ} (hN : Fintype.card ι < N) :
    Summable fun m : ι → ℤ ↦ ((1 + ‖latticePt m‖) ^ N)⁻¹ := by
  have := (summable_Λ_one_add_norm_pow_inv hN).comp_injective (latticeEquiv (ι := ι)).injective
  simpa [Function.comp_def] using this

/-! ### The fundamental cube -/

/-- The half-open unit cube `[0,1)^ι` in `EuclideanSpace ℝ ι`. -/
def cube : Set (EuclideanSpace ℝ ι) := {x | ∀ i, x i ∈ Ico (0 : ℝ) 1}

/-- `ZSpan.fundamentalDomain (stdBasis (ι := ι))` equals `cube`. -/
lemma fundamentalDomain_eq : ZSpan.fundamentalDomain (stdBasis (ι := ι)) = cube := by
  ext x; simp [ZSpan.mem_fundamentalDomain, cube]

omit [Fintype ι] in
/-- `cube (ι := ι)` is measurable. -/
lemma measurableSet_cube [Finite ι] : MeasurableSet (cube (ι := ι)) := by
  have := Fintype.ofFinite ι
  rw [← fundamentalDomain_eq]; exact ZSpan.fundamentalDomain_measurableSet _

/-- `cube (ι := ι)` is a fundamental domain for the additive action of `(Λ : Submodule ℤ
(EuclideanSpace ℝ ι))` with respect to `volume`. -/
lemma isAddFundamentalDomain_cube :
    IsAddFundamentalDomain (Λ : Submodule ℤ (EuclideanSpace ℝ ι)) (cube (ι := ι)) volume := by
  have := ZSpan.isAddFundamentalDomain (stdBasis (ι := ι)) (volume : Measure (EuclideanSpace ℝ ι))
  rwa [fundamentalDomain_eq] at this

/-- Lebesgue measure is invariant under translation by the lattice. -/
instance : VAddInvariantMeasure (Λ : Submodule ℤ (EuclideanSpace ℝ ι)) (EuclideanSpace ℝ ι)
    volume :=
  (inferInstance : VAddInvariantMeasure (Λ : Submodule ℤ (EuclideanSpace ℝ ι)).toAddSubgroup
    (EuclideanSpace ℝ ι) volume)

/-- `z +ᵥ x` equals `(z : EuclideanSpace ℝ ι) + x`. -/
lemma coe_vadd (z : (Λ : Submodule ℤ (EuclideanSpace ℝ ι))) (x : EuclideanSpace ℝ ι) :
    z +ᵥ x = (z : EuclideanSpace ℝ ι) + x := rfl

/-- Unfolding an integral over `ℝ^ι` along the translates of the fundamental cube. -/
lemma integral_eq_tsum_cube (g : EuclideanSpace ℝ ι → ℂ) (hg : Integrable g) :
    ∫ x, g x = ∑' z : (Λ : Submodule ℤ (EuclideanSpace ℝ ι)),
      ∫ x in cube, g ((z : EuclideanSpace ℝ ι) + x) := by
  simpa [coe_vadd] using isAddFundamentalDomain_cube.integral_eq_tsum'' g hg

/-- If `x ∈ cube`, then the norm of `x` is bounded above by `Fintype.card ι`. -/
lemma norm_le_card_of_mem_cube {x : EuclideanSpace ℝ ι} (hx : x ∈ cube) :
    ‖x‖ ≤ Fintype.card ι := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : ι, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h := hx i
        rw [Real.norm_eq_abs, abs_of_nonneg h.1]
        nlinarith [h.1, h.2]
    _ = Fintype.card ι := by simp
    _ ≤ (Fintype.card ι : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ Fintype.card ι ∨ (Fintype.card ι : ℝ) = 0 := by
          rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
          · right; exact_mod_cast h
          · left; exact_mod_cast h
        rcases this with h | h
        · nlinarith
        · rw [h]; norm_num

/-- `cube (ι := ι)` is contained in `Metric.closedBall 0 (Fintype.card ι)`. -/
lemma cube_subset_closedBall :
    (cube (ι := ι)) ⊆ Metric.closedBall 0 (Fintype.card ι) := fun x hx ↦ by
  rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_card_of_mem_cube hx

/-- The volume of `cube (ι := ι)` is finite. -/
lemma volume_cube_lt_top : volume (cube (ι := ι)) < ⊤ :=
  (measure_mono cube_subset_closedBall).trans_lt measure_closedBall_lt_top

/-! ### The torus -/

/-- The projection `ℝ^ι → 𝕋^ι`. -/
def proj (x : ι → ℝ) : UnitAddTorus ι := fun i ↦ (x i : UnitAddCircle)

omit [Fintype ι] in
/-- `(proj : (ι → ℝ) → UnitAddTorus ι)` equals `Pi.map fun _ (t : ℝ) ↦ (t : UnitAddCircle)`. -/
lemma proj_eq_piMap :
    (proj : (ι → ℝ) → UnitAddTorus ι) = Pi.map fun _ (t : ℝ) ↦ (t : UnitAddCircle) := rfl

omit [Fintype ι] in
/-- `(proj : (ι → ℝ) → UnitAddTorus ι)` is continuous. -/
lemma continuous_proj : Continuous (proj : (ι → ℝ) → UnitAddTorus ι) :=
  continuous_pi fun i ↦ continuous_quotient_mk'.comp (continuous_apply i)

omit [Fintype ι] in
/-- The projection onto the additive torus is an open map. -/
lemma isOpenMap_proj [Finite ι] : IsOpenMap (proj : (ι → ℝ) → UnitAddTorus ι) := by
  have := Fintype.ofFinite ι
  rw [proj_eq_piMap]
  exact IsOpenMap.piMap (fun _ ↦ QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ ↦ QuotientAddGroup.mk_surjective)

omit [Fintype ι] in
/-- `(proj : (ι → ℝ) → UnitAddTorus ι)` is surjective. -/
lemma surjective_proj [Finite ι] : Function.Surjective (proj : (ι → ℝ) → UnitAddTorus ι) := by
  have := Fintype.ofFinite ι
  rw [proj_eq_piMap]
  exact Function.Surjective.piMap fun _ ↦ QuotientAddGroup.mk_surjective

omit [Fintype ι] in
/-- `(proj : (ι → ℝ) → UnitAddTorus ι)` is a quotient map. -/
lemma isQuotientMap_proj [Finite ι] : IsQuotientMap (proj : (ι → ℝ) → UnitAddTorus ι) := by
  have := Fintype.ofFinite ι
  exact isOpenMap_proj.isQuotientMap continuous_proj surjective_proj

omit [Fintype ι] in
/-- `proj x` equals `proj y` if and only if there exists `m : ι → ℤ` such that `y` equals `x + fun
i => (m i : ℝ)`. -/
lemma proj_eq_iff (x y : ι → ℝ) :
    proj x = proj y ↔ ∃ m : ι → ℤ, y = x + fun i ↦ (m i : ℝ) := by
  constructor
  · intro h
    have h' : ∀ i, ∃ n : ℤ, (n : ℝ) = y i - x i := by
      intro i
      have := congrFun h i
      simp only [proj] at this
      rw [eq_comm, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at this
      obtain ⟨n, hn⟩ := this
      exact ⟨n, by simpa using hn⟩
    choose m hm using h'
    exact ⟨m, by ext i; simp only [Pi.add_apply]; linarith [hm i]⟩
  · rintro ⟨m, rfl⟩
    funext i
    simp only [proj, Pi.add_apply]
    rw [eq_comm, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    exact ⟨m i, by simp⟩

omit [Fintype ι] in
/-- `proj (0 : ι → ℝ)` vanishes. -/
lemma proj_zero : proj (0 : ι → ℝ) = 0 := by
  funext i; simp [proj]

/-- `mFourier (-k)` pulled back to `ℝ^ι` is the character `x ↦ 𝐞(-⟪x, k⟫)`. -/
lemma mFourier_neg_proj (k : ι → ℤ) (x : ι → ℝ) :
    UnitAddTorus.mFourier (-k) (proj x) = 𝐞 (-⟪WithLp.toLp 2 x, latticePt k⟫) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, proj, Pi.neg_apply,
    AddCircle.fourier_coe_apply,
    Real.fourierChar_apply, ← Complex.exp_sum]
  congr 1
  simp only [PiLp.inner_apply, latticePt_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  simp only [div_one, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `UnitAddTorus.mFourier k (0 : UnitAddTorus ι)` equals one. -/
lemma mFourier_zero_eval (k : ι → ℤ) : UnitAddTorus.mFourier k (0 : UnitAddTorus ι) = 1 := by
  simp [UnitAddTorus.mFourier]

/-- Periodicity of the character `𝐞(-⟪·, k⟫)` under the lattice. -/
lemma fourierChar_neg_inner_latticePt_add (m k : ι → ℤ) (y : EuclideanSpace ℝ ι) :
    𝐞 (-⟪latticePt m + y, latticePt k⟫) = 𝐞 (-⟪y, latticePt k⟫) := by
  rw [inner_add_left, neg_add, AddChar.map_add_eq_mul]
  have : ⟪latticePt m, latticePt k⟫ = ((∑ i, m i * k i : ℤ) : ℝ) := by
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  rw [this]
  have h1 : 𝐞 (-((∑ i, m i * k i : ℤ) : ℝ)) = 1 := by
    ext
    rw [Real.fourierChar_apply, Circle.coe_one]
    have := Complex.exp_int_mul_two_pi_mul_I (-(∑ i, m i * k i : ℤ))
    rw [← this]
    congr 1
    push_cast
    ring
  rw [h1, one_mul]

/-! ### Periodisation -/

variable (f : EuclideanSpace ℝ ι → ℂ)

/-- The periodisation `F(x) = ∑_{m ∈ ℤ^ι} f(m + x)`. -/
noncomputable def periodize (x : EuclideanSpace ℝ ι) : ℂ := ∑' m : ι → ℤ, f (latticePt m + x)

variable {f} {C : ℝ} {N : ℕ}

/-- Shifted decay bound: `‖f (m + x)‖ ≤ C (1+R)^N (1+‖m‖)^{-N}` for `‖x‖ ≤ R`. -/
lemma norm_le_of_decay (hC : ∀ x, ‖f x‖ ≤ C * ((1 + ‖x‖) ^ N)⁻¹) {R : ℝ} (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ ι} (hx : ‖x‖ ≤ R) (y : EuclideanSpace ℝ ι) :
    ‖f (y + x)‖ ≤ C * (1 + R) ^ N * ((1 + ‖y‖) ^ N)⁻¹ := by
  have hC0 : 0 ≤ C := by
    have := hC 0
    simp only [norm_zero, add_zero, one_pow, inv_one, mul_one] at this
    exact le_trans (norm_nonneg _) this
  refine (hC _).trans ?_
  rw [mul_assoc]
  gcongr
  have h1 : 1 + ‖y‖ ≤ (1 + ‖y + x‖) * (1 + R) := by
    have : ‖y‖ ≤ ‖y + x‖ + ‖x‖ := by
      calc ‖y‖ = ‖(y + x) - x‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖y + x‖ + ‖x‖ := norm_sub_le _ _
    nlinarith [norm_nonneg (y + x), norm_nonneg x]
  have h2 : (1 + ‖y‖) ^ N ≤ (1 + R) ^ N * (1 + ‖y + x‖) ^ N := by
    rw [← mul_pow, mul_comm]
    exact pow_le_pow_left₀ (by positivity) h1 N
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

/-- If `∀ x, ‖f x‖ ≤ C * ((1 + ‖x‖) ^ N)⁻¹` and `Fintype.card ι < N`, then `fun m : ι → ℤ ↦ f
(latticePt m + x)` is summable. -/
lemma summable_shift (hC : ∀ x, ‖f x‖ ≤ C * ((1 + ‖x‖) ^ N)⁻¹) (hN : Fintype.card ι < N)
    (x : EuclideanSpace ℝ ι) : Summable fun m : ι → ℤ ↦ f (latticePt m + x) :=
  Summable.of_norm_bounded ((summable_one_add_norm_latticePt_pow_inv hN).mul_left
    (C * (1 + ‖x‖) ^ N)) fun _ ↦ norm_le_of_decay hC (norm_nonneg x) le_rfl _

/-- Assume `f` is continuous, `∀ x, ‖f x‖ ≤ C * ((1 + ‖x‖) ^ N)⁻¹`, and `Fintype.card ι < N`. Then
`periodize f` is continuous. -/
lemma continuous_periodize (hf : Continuous f) (hC : ∀ x, ‖f x‖ ≤ C * ((1 + ‖x‖) ^ N)⁻¹)
    (hN : Fintype.card ι < N) : Continuous (periodize f) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hR : ‖x₀‖ < ‖x₀‖ + 1 := by linarith
  refine ContinuousOn.continuousAt (s := Metric.ball 0 (‖x₀‖ + 1)) ?_
    (Metric.isOpen_ball.mem_nhds (by simp [hR]))
  refine continuousOn_tsum (fun m ↦ (hf.comp (continuous_const.add continuous_id)).continuousOn)
    ((summable_one_add_norm_latticePt_pow_inv hN).mul_left (C * (1 + (‖x₀‖ + 1)) ^ N))
    fun _ x hx ↦ ?_
  exact norm_le_of_decay hC (by positivity) (le_of_lt (by simpa using hx)) _

omit [Fintype ι] in
/-- `periodize f (x + latticePt m)` equals `periodize f x`. -/
lemma periodize_add_latticePt [Finite ι] (x : EuclideanSpace ℝ ι) (m : ι → ℤ) :
    periodize f (x + latticePt m) = periodize f x := by
  have := Fintype.ofFinite ι
  unfold periodize
  have : ∀ m' : ι → ℤ, latticePt m' + (x + latticePt m) = latticePt (m' + m) + x := by
    intro m'; rw [latticePt_add]; abel
  simp_rw [this]
  exact (Equiv.addRight m).tsum_eq fun m' ↦ f (latticePt m' + x)

variable (f) in
/-- The periodisation descends to the torus `𝕋^ι`. -/
noncomputable def torusLift (θ : UnitAddTorus ι) : ℂ :=
  periodize f (WithLp.toLp 2 (Function.surjInv surjective_proj θ))

variable (f) in
/-- `torusLift f (proj x)` equals `periodize f (WithLp.toLp 2 x)`. -/
lemma torusLift_proj (x : ι → ℝ) : torusLift f (proj x) = periodize f (WithLp.toLp 2 x) := by
  unfold torusLift
  have h := Function.surjInv_eq surjective_proj (proj x)
  obtain ⟨m, hm⟩ := (proj_eq_iff _ _).1 h
  have : WithLp.toLp 2 x
      = WithLp.toLp 2 (Function.surjInv surjective_proj (proj x)) + latticePt m := by
    conv_lhs => rw [hm]
    rfl
  rw [this, periodize_add_latticePt]

/-- Assume `f` is continuous, `∀ x, ‖f x‖ ≤ C * ((1 + ‖x‖) ^ N)⁻¹`, and `Fintype.card ι < N`. Then
`torusLift f` is continuous. -/
lemma continuous_torusLift (hf : Continuous f) (hC : ∀ x, ‖f x‖ ≤ C * ((1 + ‖x‖) ^ N)⁻¹)
    (hN : Fintype.card ι < N) : Continuous (torusLift f) := by
  rw [isQuotientMap_proj.continuous_iff]
  have : torusLift f ∘ proj = fun x : ι → ℝ ↦ periodize f (WithLp.toLp 2 x) :=
    funext fun x ↦ torusLift_proj f x
  rw [this]
  exact (continuous_periodize hf hC hN).comp (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ)

/-- The periodisation as a continuous function on the torus. -/
noncomputable def torusLiftCM (hf : Continuous f) (hC : ∀ x, ‖f x‖ ≤ C * ((1 + ‖x‖) ^ N)⁻¹)
    (hN : Fintype.card ι < N) : C(UnitAddTorus ι, ℂ) :=
  ⟨torusLift f, continuous_torusLift hf hC hN⟩

/-! ### Integrability -/

/-- Assume `f` is almost everywhere strongly measurable, `∀ x, ‖f x‖ ≤ C * ((1 + ‖x‖) ^ N)⁻¹`, and
`Fintype.card ι < N`. Then `f` is almost everywhere strongly measurable. -/
lemma integrable_of_decay (hf : AEStronglyMeasurable f) (hC : ∀ x, ‖f x‖ ≤ C * ((1 + ‖x‖) ^ N)⁻¹)
    (hN : Fintype.card ι < N) : Integrable f := by
  have hint : Integrable fun x : EuclideanSpace ℝ ι ↦ C * (1 + ‖x‖) ^ (-(N : ℝ)) :=
    (integrable_one_add_norm (E := EuclideanSpace ℝ ι) (μ := volume)
      (by rw [finrank_euclideanSpace]; exact_mod_cast hN)).const_mul C
  refine hint.mono' hf (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  exact hC x

/-- The character-twisted integrand `x ↦ 𝐞(-⟪x, k⟫) f(x)`. -/
lemma integrable_char_mul (hf : AEStronglyMeasurable f) (hC : ∀ x, ‖f x‖ ≤ C * ((1 + ‖x‖) ^ N)⁻¹)
    (hN : Fintype.card ι < N) (k : ι → ℤ) :
    Integrable fun x : EuclideanSpace ℝ ι ↦ 𝐞 (-⟪x, latticePt k⟫) • f x :=
  (Real.fourierIntegral_convergent_iff (latticePt k)).2
    (integrable_of_decay hf hC hN)

/-- `fun x : EuclideanSpace ℝ ι ↦ 𝐞 (-⟪x, latticePt k⟫)` is continuous. -/
lemma continuous_char (k : ι → ℤ) :
    Continuous fun x : EuclideanSpace ℝ ι ↦ 𝐞 (-⟪x, latticePt k⟫) := by
  have h1 : Continuous fun x : EuclideanSpace ℝ ι ↦ ⟪x, latticePt k⟫ :=
    Continuous.inner continuous_id continuous_const
  exact Real.continuous_fourierChar.comp h1.neg

/-- If `f` is continuous, then `fun x : EuclideanSpace ℝ ι ↦ 𝐞 (-⟪x, latticePt k⟫) • f (latticePt
m + x)` is continuous. -/
lemma continuous_char_mul (hf : Continuous f) (k : ι → ℤ) (m : ι → ℤ) :
    Continuous fun x : EuclideanSpace ℝ ι ↦ 𝐞 (-⟪x, latticePt k⟫) • f (latticePt m + x) :=
  (continuous_char k).smul (hf.comp (continuous_const.add continuous_id))

/-! ### The Fourier coefficients of the periodisation -/

/-- The cube `(0,1]^ι` is a.e. equal to `[0,1)^ι`. -/
lemma iocCube_ae_eq_cube :
    ({x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Ioc (0 : ℝ) 1} : Set (EuclideanSpace ℝ ι))
      =ᵐ[volume] (cube (ι := ι)) := by
  have h1 : (Set.pi Set.univ fun _ : ι ↦ Ioc (0 : ℝ) 1)
      =ᵐ[(volume : Measure (ι → ℝ))] Set.pi Set.univ fun _ : ι ↦ Ico (0 : ℝ) 1 :=
    Measure.pi_Ioc_ae_eq_pi_Icc.trans Measure.pi_Ico_ae_eq_pi_Icc.symm
  have h2 := (PiLp.volume_preserving_ofLp ι).quasiMeasurePreserving.preimage_ae_eq h1
  have h3 : ({x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Ioc (0 : ℝ) 1} : Set (EuclideanSpace ℝ ι))
      = WithLp.ofLp ⁻¹' (Set.pi Set.univ fun _ : ι ↦ Ioc (0 : ℝ) 1) := by
    ext x; simp
  have h4 : (cube (ι := ι)) = WithLp.ofLp ⁻¹' (Set.pi Set.univ fun _ : ι ↦ Ico (0 : ℝ) 1) := by
    ext x; simp [cube]
  rw [h3, h4]
  exact h2

/-- Change of variables `ℝ^ι → EuclideanSpace ℝ ι` for the torus integral. -/
lemma setIntegral_toLp (G : EuclideanSpace ℝ ι → ℂ) :
    ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1}, G (WithLp.toLp 2 x)
      = ∫ y in {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Ioc (0 : ℝ) 1}, G y := by
  have h := (PiLp.volume_preserving_toLp ι).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding G
    {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Ioc (0 : ℝ) 1}
  exact h

/-- The `k`-th Fourier coefficient of the periodisation of `f` is `𝓕 f (k)`. -/
theorem mFourierCoeff_torusLift (hf : Continuous f) (hC : ∀ x, ‖f x‖ ≤ C * ((1 + ‖x‖) ^ N)⁻¹)
    (hN : Fintype.card ι < N) (k : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (torusLift f) k = 𝓕 f (latticePt k) := by
  classical
  set G : EuclideanSpace ℝ ι → ℂ := fun y ↦ 𝐞 (-⟪y, latticePt k⟫) • periodize f y with hG
  -- Step 1: the torus integral as an integral over the cube in `EuclideanSpace`
  have step1 : UnitAddTorus.mFourierCoeff (torusLift f) k = ∫ y in cube, G y := by
    rw [UnitAddTorus.mFourierCoeff_eq_integral (torusLift f) k (fun _ ↦ 0)]
    have : (fun x : ι → ℝ ↦ UnitAddTorus.mFourier (-k) (fun i ↦ (x i : UnitAddCircle))
        • torusLift f (fun i ↦ (x i : UnitAddCircle))) = fun x ↦ G (WithLp.toLp 2 x) := by
      funext x
      have h1 : (fun i ↦ (x i : UnitAddCircle)) = proj x := rfl
      rw [h1, mFourier_neg_proj, torusLift_proj]
      simp only [hG, Circle.smul_def, smul_eq_mul]
    simp only [zero_add]
    rw [this, setIntegral_toLp, setIntegral_congr_set iocCube_ae_eq_cube]
  -- Step 2: expand the periodisation and swap sum and integral
  set H : (ι → ℤ) → EuclideanSpace ℝ ι → ℂ :=
    fun m y ↦ 𝐞 (-⟪y, latticePt k⟫) • f (latticePt m + y) with hH
  have hGH : ∀ y, G y = ∑' m, H m y := by
    intro y
    simp only [hG, hH, periodize, Circle.smul_def, smul_eq_mul, tsum_mul_left]
  have hd : (0 : ℝ) ≤ Fintype.card ι := by positivity
  have hbound : ∀ m, ∀ y ∈ cube, ‖H m y‖ ≤
      C * (1 + Fintype.card ι) ^ N * ((1 + ‖latticePt m‖) ^ N)⁻¹ := by
    intro m y hy
    change ‖𝐞 (-⟪y, latticePt k⟫) • f (latticePt m + y)‖ ≤ _
    rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
    exact norm_le_of_decay hC hd (norm_le_card_of_mem_cube hy) _
  have hint : ∀ m, Integrable (H m) (volume.restrict cube) := by
    intro m
    refine Measure.integrableOn_of_bounded volume_cube_lt_top.ne
      (continuous_char_mul hf k m).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_cube (hbound m))
  have hsum : Summable fun m ↦ ∫ y in cube, ‖H m y‖ := by
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun y ↦ norm_nonneg _) (fun m ↦ ?_)
      (((summable_one_add_norm_latticePt_pow_inv hN).mul_left
        (C * (1 + Fintype.card ι) ^ N)).mul_right
        ((volume : Measure (EuclideanSpace ℝ ι)).real cube))
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cube)
      (f := fun y ↦ ‖H m y‖) volume_cube_lt_top
      (fun y hy ↦ by rw [norm_norm]; exact hbound m y hy)
    exact le_trans (Real.le_norm_self _) this
  have step2 : ∫ y in cube, G y = ∑' m, ∫ y in cube, H m y := by
    simp_rw [hGH]
    exact (hasSum_integral_of_summable_integral_norm hint hsum).tsum_eq.symm
  -- Step 3: periodicity of the character and reindexing by the lattice
  set G₀ : EuclideanSpace ℝ ι → ℂ := fun y ↦ 𝐞 (-⟪y, latticePt k⟫) • f y with hG₀
  have step3 : ∀ m, ∫ y in cube, H m y = ∫ y in cube, G₀ (latticePt m + y) := by
    intro m
    refine setIntegral_congr_fun measurableSet_cube fun y _ ↦ ?_
    simp only [hH, hG₀, fourierChar_neg_inner_latticePt_add]
  have step4 : ∑' m, ∫ y in cube, G₀ (latticePt m + y)
      = ∑' z : (Λ : Submodule ℤ (EuclideanSpace ℝ ι)),
        ∫ y in cube, G₀ ((z : EuclideanSpace ℝ ι) + y) := by
    rw [← (latticeEquiv (ι := ι)).tsum_eq]
    simp only [latticeEquiv_apply_coe]
  rw [step1, step2]
  simp_rw [step3]
  rw [step4, ← integral_eq_tsum_cube G₀ (integrable_char_mul hf.aestronglyMeasurable hC hN k),
    Real.fourier_eq]

/-! ### Poisson summation -/

/-- **Poisson summation on `ℝ^ι`** for a continuous function with polynomial decay of order
`N > card ι` whose Fourier transform is summable over the lattice. -/
theorem tsum_eq_tsum_fourier (hf : Continuous f) (hC : ∀ x, ‖f x‖ ≤ C * ((1 + ‖x‖) ^ N)⁻¹)
    (hN : Fintype.card ι < N) (hF : Summable fun k : ι → ℤ ↦ 𝓕 f (latticePt k)) :
    ∑' m : ι → ℤ, f (latticePt m) = ∑' k : ι → ℤ, 𝓕 f (latticePt k) := by
  have hcoeff : UnitAddTorus.mFourierCoeff (torusLiftCM hf hC hN) = fun k ↦ 𝓕 f (latticePt k) :=
    funext fun k ↦ mFourierCoeff_torusLift hf hC hN k
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := torusLiftCM hf hC hN)
    (by rw [hcoeff]; exact hF) 0
  simp only [mFourier_zero_eval, smul_eq_mul, mul_one, hcoeff] at h
  have h0 : (torusLiftCM hf hC hN) 0 = ∑' m : ι → ℤ, f (latticePt m) := by
    change torusLift f 0 = _
    rw [← proj_zero, torusLift_proj]
    simp [periodize]
  rw [h.tsum_eq, h0]

/-- Decay bound for a Schwartz function: `‖g x‖ ≤ C (1 + ‖x‖)^{-N}`. -/
lemma _root_.SchwartzMap.exists_norm_le_inv_one_add_pow {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (g : 𝓢(E, F)) (N : ℕ) :
    ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C * ((1 + ‖x‖) ^ N)⁻¹ := by
  refine ⟨2 ^ N * (Finset.Iic (N, (0 : ℕ))).sup
    (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) g, fun x ↦ ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, (0 : ℕ))) (k := N) (n := 0)
    le_rfl le_rfl g x
  rw [norm_iteratedFDeriv_zero] at h
  have hpos : 0 < (1 + ‖x‖) ^ N := by positivity
  rw [le_mul_inv_iff₀ hpos, mul_comm]
  exact h

/-- **Poisson summation on `ℝ^ι`** for Schwartz functions. -/
theorem schwartz_tsum_eq_tsum_fourier (g : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ∑' m : ι → ℤ, g (latticePt m)
      = ∑' k : ι → ℤ, 𝓕 (g : EuclideanSpace ℝ ι → ℂ) (latticePt k) := by
  obtain ⟨C, hC⟩ := g.exists_norm_le_inv_one_add_pow (Fintype.card ι + 1)
  obtain ⟨C', hC'⟩ := (𝓕 g).exists_norm_le_inv_one_add_pow (Fintype.card ι + 1)
  have hN : Fintype.card ι < Fintype.card ι + 1 := Nat.lt_succ_self _
  refine tsum_eq_tsum_fourier g.continuous hC hN ?_
  refine Summable.of_norm_bounded ((summable_one_add_norm_latticePt_pow_inv hN).mul_left C')
    fun k ↦ ?_
  have := hC' (latticePt k)
  rwa [SchwartzMap.fourier_coe] at this

end PoissonSummation
