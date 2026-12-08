import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PaperWeakForm.Series

/-!
# The mode-wise weak formulation implies the paper one, for series of product tests

A paper test `ψ` written as an absolutely convergent series of product tests
`ψ(t, x, v) = Σᵢ ηᵢ(t) Re(e_{-nᵢ}(x) φᵢ(v))` (`ProductSeries`) satisfies the paper weak identity
for every mode-wise weak solution (`ProductSeries.paperClauses_of_productSeries`): each of its
three terms is the series of the corresponding terms of the mode identities, whose sum vanishes.

* the transport term, by termwise differentiation of the series and dominated convergence in
  `v`, `θ` and `t`, with the bound `∫ |f(θ, v)| dv ≤ M + c ‖f(θ)‖`;
* the collision term, by the series rule for the weak collision term (`hasSum_weakCollision`)
  and dominated convergence in `θ` and `t`;
* the initial term, as the transport term.
-/

open MeasureTheory Set Filter PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(Vel 3, ℂ)

variable {K : CollisionKernel 3} {s γ : ℝ} {m₀ : ℝ≥0} {k : ℝ}

/-! ### Elementary facts -/

/-- The plane waves have modulus one. -/
theorem norm_planeWave (n : Fin 3 → ℤ) (x : V) : ‖planeWave n x‖ = 1 := by
  rw [planeWave_eq_exp, Complex.norm_exp, planePhase_apply]
  simp [Complex.re_sum]

/-- The bounds of a collision test can be enlarged. -/
theorem IsCollisionTest.mono {χ : V → ℂ} {C₀ C₁ C₀' C₁' : ℝ} {B B' : ℝ≥0}
    (h : IsCollisionTest χ C₀ C₁ B) (h₀ : C₀ ≤ C₀') (h₁ : C₁ ≤ C₁') (hB : B ≤ B') :
    IsCollisionTest χ C₀' C₁' B' :=
  ⟨h.differentiable, h.continuous_fderiv, fun v => (h.bound v).trans h₀,
    fun v => (h.bound_fderiv v).trans h₁, h.lipschitz_fderiv.weaken hB⟩

/-! ### Bounds on velocity slices -/

/-- For `l > 9/2` the velocity slices of the perturbation are integrable, with
`∫ |f(θ, v)| dv ≤ c ‖f(θ)‖`. -/
theorem PhaseSobolev.exists_perturbation_slice_bound (hkw : 9 / 2 < k) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (f : PhaseSobolev 0 m₀ k) (θ : Position),
      Integrable (f.perturbation θ) ∧
        (∫ v, ‖f.perturbation θ v‖) ≤ c * ‖f.derivative none θ‖ := by
  have hw : 9 / 2 < derivativeWeight m₀ k none := nine_half_lt_derivativeWeight_none hkw
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment _ hw
  refine ⟨‖J‖, norm_nonneg _, fun f θ => ?_⟩
  let u := f.derivative none θ
  have hp : MemLp (fun v => bracket v ^ (3 : ℕ) * f.perturbation θ v) 1 volume :=
    (Lp.memLp (J u)).ae_eq (hJ u)
  have hb1 (v : V) : ‖f.perturbation θ v‖ ≤ ‖bracket v ^ (3 : ℕ) * f.perturbation θ v‖ := by
    rw [norm_mul]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [norm_pow, Real.norm_of_nonneg (bracket_pos v).le]
    exact one_le_pow₀ (one_le_bracket v)
  have hpm : AEStronglyMeasurable (f.perturbation θ) volume := by
    have hinv : AEStronglyMeasurable (fun v : V => (bracket v ^ (3 : ℕ))⁻¹) volume :=
      ((continuous_bracket.pow 3).inv₀ fun v =>
        (pow_pos (bracket_pos v) 3).ne').aestronglyMeasurable
    refine (hinv.mul hp.1).congr (ae_of_all _ fun v => ?_)
    simp only [Pi.mul_apply]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_pos (bracket_pos v) 3).ne', one_mul]
  have hpi : Integrable (f.perturbation θ) :=
    (memLp_one_iff_integrable.mp hp).norm.mono' hpm (ae_of_all _ fun v => (hb1 v))
  refine ⟨hpi, ?_⟩
  have hnorm : (∫ v, ‖bracket v ^ (3 : ℕ) * f.perturbation θ v‖) = ‖J u‖ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [hJ u] with v hv
    rw [hv]
    rfl
  calc (∫ v, ‖f.perturbation θ v‖)
      ≤ ∫ v, ‖bracket v ^ (3 : ℕ) * f.perturbation θ v‖ :=
        integral_mono hpi.norm (memLp_one_iff_integrable.mp hp).norm hb1
    _ ≤ ‖J‖ * ‖u‖ := hnorm ▸ J.le_opNorm u

/-- `∫ (M + c ‖a(θ)‖)² dθ` and `∫ (M + c ‖a(θ)‖) dθ` are bounded by `κ (1 + ‖a‖²)` on the
torus. -/
theorem integral_affine_norm_le {w : ℝ} (M c : ℝ) (a : PhaseL2 0 w) :
    Integrable (fun θ => (M + c * ‖a θ‖) ^ 2) (volume : Measure Position) ∧
    (∫ θ, (M + c * ‖a θ‖) ^ 2) ≤
      (2 * M ^ 2 * (volume : Measure Position).real univ + 2 * c ^ 2 +
        (volume : Measure Position).real univ) * (1 + ‖a‖ ^ 2) ∧
    Integrable (fun θ => M + c * ‖a θ‖) (volume : Measure Position) ∧
    (∫ θ, (M + c * ‖a θ‖)) ≤
      (2 * M ^ 2 * (volume : Measure Position).real univ + 2 * c ^ 2 +
        (volume : Measure Position).real univ) * (1 + ‖a‖ ^ 2) := by
  set μP := (volume : Measure Position).real univ with hμP
  have hμ₀ : 0 ≤ μP := measureReal_nonneg
  have hg : MemLp (fun θ => M + c * ‖a θ‖) 2 (volume : Measure Position) :=
    (memLp_const M).add ((Lp.memLp a).norm.const_mul c)
  have hgi : Integrable (fun θ => (M + c * ‖a θ‖) ^ 2) (volume : Measure Position) :=
    (memLp_two_iff_integrable_sq hg.1).1 hg
  have ha2 : Integrable (fun θ => ‖a θ‖ ^ 2) (volume : Measure Position) :=
    (memLp_two_iff_integrable_sq (Lp.memLp a).norm.1).1 (Lp.memLp a).norm
  have hsq : (∫ θ, ‖a θ‖ ^ 2) = ‖a‖ ^ 2 := by
    have h := (Lp.memLp a).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    rw [Lp.norm_def, h, ENNReal.toReal_ofReal (by positivity)]
    norm_num
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
    norm_num
  have hg1 : Integrable (fun θ => M + c * ‖a θ‖) (volume : Measure Position) :=
    (integrable_const M).add ((Lp.memLp a).integrable one_le_two |>.norm.const_mul c)
  have h₁ : (∫ θ, (M + c * ‖a θ‖) ^ 2) ≤ 2 * M ^ 2 * μP + 2 * c ^ 2 * ‖a‖ ^ 2 := by
    have hI : Integrable (fun θ => 2 * M ^ 2 + 2 * c ^ 2 * ‖a θ‖ ^ 2)
        (volume : Measure Position) := (integrable_const _).add (ha2.const_mul _)
    have h := integral_mono hgi hI fun θ => by
        change (M + c * ‖a θ‖) ^ 2 ≤ 2 * M ^ 2 + 2 * c ^ 2 * ‖a θ‖ ^ 2
        nlinarith [sq_nonneg (M - c * ‖a θ‖)]
    rw [integral_add (integrable_const _) (ha2.const_mul _), integral_const, smul_eq_mul,
      integral_const_mul, hsq] at h
    linarith
  have h₂ : (∫ θ, (M + c * ‖a θ‖)) ≤ (∫ θ, (M + c * ‖a θ‖) ^ 2) + μP := by
    have hI : Integrable (fun θ => (M + c * ‖a θ‖) ^ 2 + 1) (volume : Measure Position) :=
      hgi.add (integrable_const 1)
    have h := integral_mono hg1 hI fun θ => by
      change M + c * ‖a θ‖ ≤ (M + c * ‖a θ‖) ^ 2 + 1
      nlinarith [sq_nonneg (M + c * ‖a θ‖ - 1)]
    have e2 : (∫ θ : Position, (1 : ℝ)) = μP := by
      rw [integral_const (μ := (volume : Measure Position)) (1 : ℝ), smul_eq_mul, mul_one]
    rw [integral_add hgi (integrable_const 1), e2] at h
    exact h
  have h3 : 0 ≤ 2 * M ^ 2 * μP * ‖a‖ ^ 2 := by positivity
  have h4 : 0 ≤ μP * ‖a‖ ^ 2 := by positivity
  have h5 : 0 ≤ 2 * c ^ 2 := by positivity
  have hκ : 2 * M ^ 2 * μP + 2 * c ^ 2 * ‖a‖ ^ 2 + μP ≤
      (2 * M ^ 2 * μP + 2 * c ^ 2 + μP) * (1 + ‖a‖ ^ 2) := by nlinarith
  exact ⟨hgi, by linarith, hg1, by linarith⟩

/-- The constant of `integral_affine_norm_le`. -/
def torusAffineConst (M c : ℝ) : ℝ :=
  2 * M ^ 2 * (volume : Measure Position).real univ + 2 * c ^ 2 +
    (volume : Measure Position).real univ

/-- The constant `torusAffineConst` is nonnegative. -/
theorem torusAffineConst_nonneg (M c : ℝ) : 0 ≤ torusAffineConst M c := by
  unfold torusAffineConst
  have : 0 ≤ (volume : Measure Position).real univ := measureReal_nonneg
  positivity

/-! ### Moments of series of velocity tests -/

private theorem integral_re_complex {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℂ} (hg : Integrable g μ) : ∫ x, (g x).re ∂μ = (∫ x, g x ∂μ).re :=
  integral_re hg

private theorem norm_mFourier_le (n : Fin 3 → ℤ) (θ : Position) :
    ‖UnitAddTorus.mFourier n θ‖ ≤ 1 :=
  ((UnitAddTorus.mFourier n).norm_coe_le_norm θ).trans UnitAddTorus.mFourier_norm.le

/-- `|Re ⟨f, φ⟩_n| ≤ b c κ (1 + ‖f‖²)` for `|φ| ≤ b`. -/
theorem PhaseSobolev.exists_norm_re_moment_le (hkw : 9 / 2 < k) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (u : PhaseSobolev 0 m₀ k), u.IsReal → ∀ (n : Fin 3 → ℤ) (g : S) (b : ℝ),
      (∀ v, ‖g v‖ ≤ b) → ‖(u.moment n g).re‖ ≤ b * (κ * (1 + ‖u‖ ^ 2)) := by
  obtain ⟨c, hc, hsl⟩ := PhaseSobolev.exists_perturbation_slice_bound (m₀ := m₀) hkw
  refine ⟨torusAffineConst 0 c, torusAffineConst_nonneg 0 c, fun u hu n g b hg => ?_⟩
  have hb : 0 ≤ b := (norm_nonneg _).trans (hg 0)
  let a := u.derivative none
  obtain ⟨-, -, hi, hle⟩ := integral_affine_norm_le 0 c a
  rw [← u.integral_perturbation_mul_re hu]
  have hθ (θ : Position) : ‖∫ v, u.perturbation θ v *
      (UnitAddTorus.mFourier (-n) θ * g v).re‖ ≤ b * (0 + c * ‖a θ‖) := by
    refine (norm_integral_le_of_norm_le ((hsl u θ).1.norm.const_mul b)
      (ae_of_all _ fun v => ?_)).trans ?_
    · rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_mFourier_le _ θ)).trans (hg v)
    · rw [integral_const_mul, zero_add]
      exact mul_le_mul_of_nonneg_left (hsl u θ).2 hb
  refine (norm_integral_le_of_norm_le (hi.const_mul b) (ae_of_all _ hθ)).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (hle.trans ?_) hb
  have hfa : ‖a‖ ≤ ‖u‖ := PiLp.norm_apply_le u.val none
  have : ‖a‖ ^ 2 ≤ ‖u‖ ^ 2 := by gcongr
  exact mul_le_mul_of_nonneg_left (by linarith) (torusAffineConst_nonneg 0 c)

/-- **Moments of a series of tests.** For a real `f ∈ Y_l` and a series
`Ψ(θ, v) = Σᵢ Re(e_{-nᵢ}(θ) gᵢ(v))` with `|gᵢ| ≤ bᵢ`, `Σ bᵢ < ∞`,
`∫∫ f Ψ = Σᵢ Re ⟨f, gᵢ⟩_{nᵢ}`. -/
theorem PhaseSobolev.hasSum_re_moment (hkw : 9 / 2 < k) (u : PhaseSobolev 0 m₀ k)
    (hu : u.IsReal) {ι : Type*} [Countable ι] {n : ι → Fin 3 → ℤ} {g : ι → S} {b : ι → ℝ}
    (hb : Summable b) (hg : ∀ i v, ‖g i v‖ ≤ b i) {Ψ : Position → V → ℝ}
    (hΨ : ∀ θ v, HasSum (fun i => (UnitAddTorus.mFourier (-n i) θ * g i v).re) (Ψ θ v)) :
    HasSum (fun i => (u.moment (n i) (g i)).re) (∫ θ, ∫ v, u.perturbation θ v * Ψ θ v) := by
  obtain ⟨c, hc, hsl⟩ := PhaseSobolev.exists_perturbation_slice_bound (m₀ := m₀) hkw
  let a := u.derivative none
  have hb₀ (i : ι) : 0 ≤ b i := (norm_nonneg _).trans (hg i 0)
  have hterm (i : ι) (θ : Position) (v : V) :
      ‖(UnitAddTorus.mFourier (-n i) θ * g i v).re‖ ≤ b i := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_mFourier_le _ θ)).trans (hg i v)
  have hinner (θ : Position) : HasSum (fun i => ∫ v, u.perturbation θ v *
      (UnitAddTorus.mFourier (-n i) θ * g i v).re) (∫ v, u.perturbation θ v * Ψ θ v) := by
    refine (hasSum_integral_of_summable_mul hb (hsl u θ).1.norm (fun i => ?_)
      (fun i => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => (hΨ θ v).mul_left _)).2
    · exact (hsl u θ).1.aestronglyMeasurable.mul (Complex.continuous_re.comp
        (continuous_const.mul (g i).continuous)).aestronglyMeasurable
    · rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hterm i θ v) (norm_nonneg _)
  have hval (i : ι) (θ : Position) : (∫ v, u.perturbation θ v *
      (UnitAddTorus.mFourier (-n i) θ * g i v).re) =
      (UnitAddTorus.mFourier (-n i) θ * ∫ v, g i v * (u.perturbation θ v : ℂ)).re := by
    have hint : Integrable (fun v => g i v * (u.perturbation θ v : ℂ)) :=
      (hsl u θ).1.ofReal.bdd_mul (g i).continuous.aestronglyMeasurable
        (ae_of_all _ fun v => hg i v)
    rw [← integral_const_mul, ← integral_re_complex (hint.const_mul _)]
    congr 1
    funext v
    rw [show UnitAddTorus.mFourier (-n i) θ * (g i v * (u.perturbation θ v : ℂ)) =
      (u.perturbation θ v : ℂ) * (UnitAddTorus.mFourier (-n i) θ * g i v) by ring,
      Complex.re_ofReal_mul]
  have hha : Integrable (fun θ => c * ‖a θ‖) (volume : Measure Position) :=
    ((Lp.memLp a).integrable one_le_two).norm.const_mul c
  have houter := (hasSum_integral_of_summable_mul hb hha (fun i => ?_)
    (fun i => ae_of_all _ fun θ => ?_) (ae_of_all _ hinner)).2
  · simpa only [u.integral_perturbation_mul_re hu] using houter
  · exact (Complex.continuous_re.comp_aestronglyMeasurable
      (u.integrable_mFourier_mul_perturbation hu (n i) (g i)).aestronglyMeasurable).congr
        (ae_of_all _ fun θ => (hval i θ).symm)
  · refine (norm_integral_le_of_norm_le ((hsl u θ).1.norm.const_mul (b i))
      (ae_of_all _ fun v => ?_)).trans ?_
    · rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hterm i θ v) (norm_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hsl u θ).2 (hb₀ i)

/-! ### Series of product tests -/

/-- A function `ψ(t, x, v)` written as an absolutely convergent series of product tests
`ηᵢ(t) Re(e_{-nᵢ}(x) φᵢ(v))`: the time tests are compactly supported before `T`, the velocity
tests are collision tests, and the bounds `|ηᵢ|, |ηᵢ'| ≤ Eᵢ`, `|φᵢ|, |Dφᵢ|, Lip(Dφᵢ),
|(v · ∇ₓ) φᵢ| ≤ Aᵢ` are summable: `Σ Eᵢ Aᵢ < ∞`. -/
structure ProductSeries (T : ℝ) (ψ : ℝ → V → V → ℝ) (ι : Type*) where
  /-- The spatial frequencies. -/
  n : ι → Fin 3 → ℤ
  /-- The time tests. -/
  η : ι → 𝓢(ℝ, ℝ)
  /-- The velocity tests. -/
  φ : ι → S
  /-- The bounds of the time tests. -/
  E : ι → ℝ
  /-- The bounds of the velocity tests. -/
  A : ι → ℝ≥0
  hasCompactSupport : ∀ i, HasCompactSupport (η i)
  tsupport_subset : ∀ i, tsupport (η i) ⊆ Iio T
  summable : Summable fun i => E i * A i
  bound : ∀ i t, |η i t| ≤ E i
  bound_deriv : ∀ i t, |deriv (η i : ℝ → ℝ) t| ≤ E i
  test : ∀ i, IsCollisionTest (φ i) (A i) (A i) (A i)
  bound_transport : ∀ i v, ‖transportTest (n i) (φ i) v‖ ≤ A i
  hasSum : ∀ t x v, HasSum (fun i => η i t * (planeWave (n i) x * φ i v).re) (ψ t x v)

namespace ProductSeries

variable {T : ℝ} {ι : Type*}

/-- The bounds `E i` of the time factors are nonnegative. -/
theorem E_nonneg {ψ : ℝ → V → V → ℝ} (P : ProductSeries T ψ ι) (i : ι) : 0 ≤ P.E i :=
  (abs_nonneg _).trans (P.bound i 0)

private theorem norm_re_planeWave_mul_le (n : Fin 3 → ℤ) (x : V) {z : ℂ} {r : ℝ}
    (hz : ‖z‖ ≤ r) : ‖(planeWave n x * z).re‖ ≤ r := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_planeWave, one_mul]
  exact hz

private theorem norm_mul_le_EA {ψ : ℝ → V → V → ℝ} (P : ProductSeries T ψ ι) (i : ι) {a r : ℝ}
    (ha : |a| ≤ P.E i) (hr : ‖r‖ ≤ P.A i) : ‖a * r‖ ≤ P.E i * P.A i := by
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul ha hr (norm_nonneg _) (P.E_nonneg i)

private theorem hasDerivAt_line (x v : V) (s : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v s := by
  simpa using ((hasDerivAt_id s).smul_const v).const_add x

private theorem hasDerivAt_planeWave_line (n : Fin 3 → ℤ) (x v : V) (s : ℝ) :
    HasDerivAt (fun s : ℝ => planeWave n (x + s • v)) (planeWave n (x + s • v) * planePhase n v)
      s := by
  have h₁ := (hasFDerivAt_planeWave n (x + s • v)).comp_hasDerivAt s (hasDerivAt_line x v s)
  exact h₁.congr_deriv (by rw [smul_apply, smul_eq_mul])

private theorem hasDerivAt_re_planeWave_line (n : Fin 3 → ℤ) (x v : V) (c : ℝ) (φ : S)
    (s : ℝ) : HasDerivAt (fun s : ℝ => c * (planeWave n (x + s • v) * φ v).re)
      (c * (planeWave n (x + s • v) * transportTest n φ v).re) s := by
  have h₂ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_planeWave_line n x v s).mul_const (φ v))
  refine (h₂.const_mul c).congr_deriv ?_
  rw [transportTest_apply, Complex.reCLM_apply, mul_assoc]

/-- The kinetic derivative of a series of product tests is the series of the kinetic
derivatives. -/
theorem hasSum_kineticDeriv (ψ : PaperTestFunction T) (P : ProductSeries T ψ ι) (t : ℝ)
    (θ : Position) (v : V) :
    HasSum (fun i => (UnitAddTorus.mFourier (-P.n i) θ *
      ((((deriv (P.η i : ℝ → ℝ) t : ℝ) : ℂ) • P.φ i +
        ((P.η i t : ℝ) : ℂ) • transportTest (P.n i) (P.φ i)) v)).re)
      (ψ.kineticDeriv t θ v) := by
  set x := TorusSobolev.cellRep θ
  -- the time derivative
  have hsum₁ : Summable fun i => deriv (P.η i : ℝ → ℝ) t * (planeWave (P.n i) x * P.φ i v).re :=
    P.summable.of_norm_bounded fun i => P.norm_mul_le_EA i (P.bound_deriv i t)
      (norm_re_planeWave_mul_le _ _ ((P.test i).bound v))
  have ht : HasDerivAt (fun s => ψ s x v)
      (∑' i, deriv (P.η i : ℝ → ℝ) t * (planeWave (P.n i) x * P.φ i v).re) t := by
    have hfun : (fun s => ψ s x v) =
        fun s => ∑' i, P.η i s * (planeWave (P.n i) x * P.φ i v).re :=
      funext fun s => (P.hasSum s x v).tsum_eq.symm
    rw [hfun]
    exact hasDerivAt_tsum P.summable
      (fun i s => ((P.η i).differentiableAt).hasDerivAt.mul_const _)
      (fun i s => P.norm_mul_le_EA i (P.bound_deriv i s)
        (norm_re_planeWave_mul_le _ _ ((P.test i).bound v)))
      (P.hasSum t x v).summable t
  -- the spatial derivative along `v`
  have hsum₂ : Summable fun i =>
      P.η i t * (planeWave (P.n i) x * transportTest (P.n i) (P.φ i) v).re :=
    P.summable.of_norm_bounded fun i => P.norm_mul_le_EA i (P.bound i t)
      (norm_re_planeWave_mul_le _ _ (P.bound_transport i v))
  have hline (s : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v s := hasDerivAt_line x v s
  have hwave (i : ι) (s : ℝ) := hasDerivAt_re_planeWave_line (P.n i) x v (P.η i t) (P.φ i) s
  have hx : HasDerivAt (fun s : ℝ => ψ t (x + s • v) v)
      (∑' i, P.η i t * (planeWave (P.n i) x * transportTest (P.n i) (P.φ i) v).re) 0 := by
    have hfun : (fun s : ℝ => ψ t (x + s • v) v) =
        fun s => ∑' i, P.η i t * (planeWave (P.n i) (x + s • v) * P.φ i v).re :=
      funext fun s => (P.hasSum t (x + s • v) v).tsum_eq.symm
    rw [hfun]
    have h0 : Summable fun i => P.η i t * (planeWave (P.n i) (x + (0 : ℝ) • v) * P.φ i v).re := by
      simpa using (P.hasSum t x v).summable
    have h := hasDerivAt_tsum P.summable hwave
      (fun i s => P.norm_mul_le_EA i (P.bound i t)
        (norm_re_planeWave_mul_le _ _ (P.bound_transport i v))) h0 0
    simpa using h
  have hd : DifferentiableAt ℝ (fun y => ψ t y v) x := by
    have h := ψ.contDiff.differentiable (by simp)
    exact (h.comp (differentiable_const t |>.prodMk
      (differentiable_id.prodMk (differentiable_const v)))) x
  have hx' : HasDerivAt (fun s : ℝ => ψ t (x + s • v) v) (fderiv ℝ (fun y => ψ t y v) x v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline 0) (by simp)
  have hk : ψ.kineticDeriv t θ v =
      (∑' i, deriv (P.η i : ℝ → ℝ) t * (planeWave (P.n i) x * P.φ i v).re) +
        ∑' i, P.η i t * (planeWave (P.n i) x * transportTest (P.n i) (P.φ i) v).re := by
    unfold PaperTestFunction.kineticDeriv
    rw [ht.deriv, hx'.unique hx]
  rw [hk]
  refine (hsum₁.hasSum.add hsum₂.hasSum).congr_fun fun i => ?_
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [← planeWave_cellRep, mul_add, Complex.add_re,
    show planeWave (P.n i) x * (((deriv (P.η i : ℝ → ℝ) t : ℝ) : ℂ) * P.φ i v) =
      ((deriv (P.η i : ℝ → ℝ) t : ℝ) : ℂ) * (planeWave (P.n i) x * P.φ i v) by ring,
    show planeWave (P.n i) x * ((P.η i t : ℂ) * transportTest (P.n i) (P.φ i) v) =
      (P.η i t : ℂ) * (planeWave (P.n i) x * transportTest (P.n i) (P.φ i) v) by ring,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]

/-! ### The collision term of a series of product tests -/

/-- The collision bound on the slices of the density: `|⟨Q(F, F), χ⟩| ≤ A D (M + c ‖f(θ)‖)²`
for collision tests with constants `A`. -/
theorem _root_.KineticTheory.Boltzmann.AMSY.PhaseSobolev.exists_collision_slice_bound
    (hK : AMSYKernel K s γ) (hkw : 9 / 2 < k) :
    ∃ M c D : ℝ, 0 ≤ M ∧ 0 ≤ c ∧ 0 ≤ D ∧ ∀ (u : PhaseSobolev 0 m₀ k) (θ : Position),
      MemLp (fun v => bracket v ^ (3 : ℕ) * u.density θ v) 1 volume ∧
      ∀ {χ : V → ℂ} {A : ℝ≥0}, IsCollisionTest χ A A A →
        ‖weakCollision K (u.density θ) (u.density θ) χ‖ ≤
          A * D * (M + c * ‖u.derivative none θ‖) ^ 2 := by
  obtain ⟨C, hC⟩ := hK.tail
  obtain ⟨M, c, hM, hc, hbr⟩ := PhaseSobolev.exists_bracket_density_bound (m₀ := m₀) hkw
  have hκ : 0 ≤ (C : ℝ) * angularMomentConst 3 s :=
    mul_nonneg C.coe_nonneg (angularMomentConst_nonneg hK.s_lt_one)
  refine ⟨M, c, 3 * ((C : ℝ) * angularMomentConst 3 s), hM, hc, by positivity,
    fun u θ => ⟨(hbr u θ).1, fun {χ A} hχ => ?_⟩⟩
  have hF := (hbr u θ).1
  have h₀ : 0 ≤ ∫ v, ‖bracket v ^ (3 : ℕ) * u.density θ v‖ :=
    integral_nonneg fun _ => norm_nonneg _
  refine (norm_weakCollision_le_moments hC hK.measurable_kin hK.s_lt_one hK.γ_pos.le
    hK.γ_le_one hK.kin_eq hχ hF hF).trans ?_
  rw [collisionTestConst, max_eq_right (by linarith [A.coe_nonneg])]
  have hA := A.coe_nonneg
  have hm := (hbr u θ).2
  have hsq : (∫ v, ‖bracket v ^ (3 : ℕ) * u.density θ v‖) *
      (∫ v, ‖bracket v ^ (3 : ℕ) * u.density θ v‖) ≤ (M + c * ‖u.derivative none θ‖) ^ 2 := by
    rw [sq]
    exact mul_le_mul hm hm h₀ (h₀.trans hm)
  calc (2 * (A : ℝ) + A) * ((C : ℝ) * angularMomentConst 3 s) *
        ((∫ v, ‖bracket v ^ (3 : ℕ) * u.density θ v‖) *
          ∫ v, ‖bracket v ^ (3 : ℕ) * u.density θ v‖)
      ≤ (2 * (A : ℝ) + A) * ((C : ℝ) * angularMomentConst 3 s) *
          (M + c * ‖u.derivative none θ‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

/-- The collision moment against a collision test with constants `A` is bounded by
`A D κ (1 + ‖f‖²)`. -/
theorem _root_.KineticTheory.Boltzmann.AMSY.PhaseSobolev.norm_collisionMoment_le
    {M c D : ℝ} (hD : 0 ≤ D)
    (hcol : ∀ (u : PhaseSobolev 0 m₀ k) (θ : Position),
      MemLp (fun v => bracket v ^ (3 : ℕ) * u.density θ v) 1 volume ∧
      ∀ {χ : V → ℂ} {A : ℝ≥0}, IsCollisionTest χ A A A →
        ‖weakCollision K (u.density θ) (u.density θ) χ‖ ≤
          A * D * (M + c * ‖u.derivative none θ‖) ^ 2)
    (u : PhaseSobolev 0 m₀ k) (n : Fin 3 → ℤ) {φ : S} {A : ℝ≥0}
    (hφ : IsCollisionTest φ A A A) :
    ‖collisionMoment K n φ u.density u.density‖ ≤
      A * D * (torusAffineConst M c * (1 + ‖u‖ ^ 2)) := by
  obtain ⟨hi, hle, -, -⟩ := integral_affine_norm_le M c (u.derivative none)
  unfold collisionMoment
  refine (norm_integral_le_of_norm_le (hi.const_mul (A * D)) (ae_of_all _ fun θ => ?_)).trans ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_mFourier_le _ θ)).trans
      ((hcol u θ).2 hφ)
  · rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (hle.trans ?_) (mul_nonneg A.coe_nonneg hD)
    have hfa : ‖u.derivative none‖ ≤ ‖u‖ := PiLp.norm_apply_le u.val none
    have : ‖u.derivative none‖ ^ 2 ≤ ‖u‖ ^ 2 := by gcongr
    exact mul_le_mul_of_nonneg_left (by linarith) (torusAffineConst_nonneg M c)

/-- The weak collision term of a series of product tests at a time `t` and a point `θ`. -/
theorem hasSum_weakCollision_onTorus (hK : AMSYKernel K s γ) (ψ : PaperTestFunction T)
    (P : ProductSeries T ψ ι) {F : V → ℝ}
    (hF : MemLp (fun v => bracket v ^ (3 : ℕ) * F v) 1 volume) (t : ℝ) (θ : Position) :
    HasSum (fun i => ((((P.η i t : ℝ) : ℂ) * UnitAddTorus.mFourier (-P.n i) θ) *
      weakCollision K F F (P.φ i)).re) (weakCollision K F F (ψ.onTorus t θ)) := by
  obtain ⟨C, hC⟩ := hK.tail
  set x := TorusSobolev.cellRep θ
  let c (i : ι) : ℂ := ((P.η i t : ℝ) : ℂ) * UnitAddTorus.mFourier (-P.n i) θ
  let g (i : ι) : V → ℂ := fun v => c i * P.φ i v
  let a (i : ι) : ℝ≥0 := ⟨P.E i * P.A i, mul_nonneg (P.E_nonneg i) (P.A i).coe_nonneg⟩
  have hc (i : ι) : ‖c i‖ ≤ P.E i := by
    simp only [c, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (norm_mFourier_le _ θ)).trans (P.bound i t)
  have hg (i : ι) : IsCollisionTest (g i) (a i) (a i) (a i) := by
    have h := (P.test i).const_mul (c i)
    have h₁ : ‖c i‖ * (P.A i : ℝ) ≤ (a i : ℝ) :=
      mul_le_mul_of_nonneg_right (hc i) (P.A i).coe_nonneg
    refine h.mono h₁ h₁ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm]
    exact h₁
  have ha : Summable a := NNReal.summable_coe.1 P.summable
  have hsum (v : V) : Summable fun i => g i v :=
    (NNReal.summable_coe.2 ha).of_norm_bounded fun i => (hg i).bound v
  have hS := hasSum_weakCollision hK hF ha hg
  have hT := IsCollisionTest.tsum ha hg
  have hre := weakCollision_re hC hK.measurable_kin hK.s_lt_one hK.γ_pos.le hK.γ_le_one
    hK.kin_eq hT.1 hF hF
  have hfun : ψ.onTorus t θ = fun v => (∑' i, g i v).re := by
    funext v
    have h₁ := Complex.reCLM.hasSum (hsum v).hasSum
    refine (P.hasSum t x v).unique (h₁.congr_fun fun i => ?_)
    simp only [Complex.reCLM_apply, g, c]
    rw [← planeWave_cellRep, mul_assoc, Complex.re_ofReal_mul]
  rw [hfun, hre]
  refine (Complex.reCLM.hasSum hS).congr_fun fun i => ?_
  simp only [Complex.reCLM_apply, g]
  rw [weakCollision_const_mul K F F (c i) (P.φ i).differentiable]

/-- The tested collision term of a series of product tests is integrable on the torus, and its
integral is the series of the collision moments. -/
theorem hasSum_collisionMoment (hK : AMSYKernel K s γ) (hkw : 9 / 2 < k) [Countable ι]
    (ψ : PaperTestFunction T) (P : ProductSeries T ψ ι) (u : PhaseSobolev 0 m₀ k) (t : ℝ) :
    Integrable (fun θ => weakCollision K (u.density θ) (u.density θ) (ψ.onTorus t θ)) ∧
    HasSum (fun i => (((P.η i t : ℝ) : ℂ) *
      collisionMoment K (P.n i) (P.φ i) u.density u.density).re)
      (∫ θ, weakCollision K (u.density θ) (u.density θ) (ψ.onTorus t θ)) := by
  obtain ⟨M, c, D, -, -, hD, hcol⟩ :=
    PhaseSobolev.exists_collision_slice_bound (m₀ := m₀) hK hkw
  obtain ⟨hi, -, -, -⟩ := integral_affine_norm_le M c (u.derivative none)
  have hW (i : ι) := (u.integrable_weakCollision_density hK hkw (P.n i) (P.φ i)).1
  have hmeas (i : ι) : AEStronglyMeasurable (fun θ => ((((P.η i t : ℝ) : ℂ) *
      UnitAddTorus.mFourier (-P.n i) θ) *
        weakCollision K (u.density θ) (u.density θ) (P.φ i)).re) volume :=
    Complex.continuous_re.comp_aestronglyMeasurable
      ((continuous_const.mul
        (UnitAddTorus.mFourier (-P.n i)).continuous).aestronglyMeasurable.mul
        (hW i).aestronglyMeasurable)
  have hb (i : ι) (θ : Position) : ‖((((P.η i t : ℝ) : ℂ) * UnitAddTorus.mFourier (-P.n i) θ) *
      weakCollision K (u.density θ) (u.density θ) (P.φ i)).re‖ ≤
      P.E i * P.A i * D * (M + c * ‖u.derivative none θ‖) ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h₁ : |P.η i t| * ‖UnitAddTorus.mFourier (-P.n i) θ‖ ≤ P.E i :=
      (mul_le_of_le_one_right (abs_nonneg _) (norm_mFourier_le _ θ)).trans (P.bound i t)
    calc |P.η i t| * ‖UnitAddTorus.mFourier (-P.n i) θ‖ *
          ‖weakCollision K (u.density θ) (u.density θ) (P.φ i)‖
        ≤ P.E i * (P.A i * D * (M + c * ‖u.derivative none θ‖) ^ 2) :=
          mul_le_mul h₁ ((hcol u θ).2 (P.test i)) (norm_nonneg _) (P.E_nonneg i)
      _ = _ := by ring
  obtain ⟨hint, hsum⟩ := hasSum_integral_of_summable_mul (P.summable.mul_right D) hi hmeas
    (fun i => ae_of_all _ (hb i))
    (ae_of_all _ fun θ => hasSum_weakCollision_onTorus hK ψ P (hcol u θ).1 t θ)
  refine ⟨hint, hsum.congr_fun fun i => ?_⟩
  have hI : Integrable (fun θ => (((P.η i t : ℝ) : ℂ) * UnitAddTorus.mFourier (-P.n i) θ) *
      weakCollision K (u.density θ) (u.density θ) (P.φ i)) :=
    (hW i).bdd_mul (continuous_const.mul
      (UnitAddTorus.mFourier (-P.n i)).continuous).aestronglyMeasurable
      (ae_of_all _ fun θ => (norm_mul_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (norm_mFourier_le _ θ)))
  rw [integral_re_complex hI]
  unfold collisionMoment
  simp_rw [mul_assoc]
  rw [integral_const_mul]

/-! ### The time integrals -/

variable {f₀ : PhaseSobolev 0 m₀ k} {f : ℝ → PhaseSobolev 0 m₀ k}

private theorem exists_ae_norm_le (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T))) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f t‖ ≤ R := by
  have hfin : eLpNormEssSup f (volume.restrict (Ioo 0 T)) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top]; exact hf.2.ne
  refine ⟨(eLpNormEssSup f (volume.restrict (Ioo 0 T))).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (Ioo 0 T))] with t ht
  simpa only [toReal_enorm] using ENNReal.toReal_mono hfin ht

private theorem one_add_sq_le {a R : ℝ} (ha : 0 ≤ a) (h : a ≤ R) : 1 + a ^ 2 ≤ 1 + R ^ 2 := by
  have := pow_le_pow_left₀ ha h 2
  linarith

/-- The transport term of the paper identity for a series of product tests is the series of the
transport terms of the mode identities. -/
theorem hasSum_transport (hkw : 9 / 2 < k) [Countable ι] (ψ : PaperTestFunction T)
    (P : ProductSeries T ψ ι) (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T)))
    (hreal : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).IsReal) :
    HasSum (fun i => ∫ t in Ioo 0 T,
      ((((deriv (P.η i : ℝ → ℝ) t : ℝ) : ℂ) * (f t).moment (P.n i) (P.φ i) +
        ((P.η i t : ℝ) : ℂ) * (f t).moment (P.n i) (transportTest (P.n i) (P.φ i))).re))
      (∫ t in Ioo 0 T, ∫ θ, ∫ v, (f t).perturbation θ v * ψ.kineticDeriv t θ v) := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  obtain ⟨R, hR₀, hR⟩ := exists_ae_norm_le hf
  obtain ⟨κ, hκ, hmom⟩ := PhaseSobolev.exists_norm_re_moment_le (m₀ := m₀) hkw
  let G (i : ι) (t : ℝ) : S := (((deriv (P.η i : ℝ → ℝ) t : ℝ) : ℂ)) • P.φ i +
    ((P.η i t : ℝ) : ℂ) • transportTest (P.n i) (P.φ i)
  have hG (i : ι) (t : ℝ) (v : V) : ‖G i t v‖ ≤ 2 * (P.E i * P.A i) := by
    simp only [G, add_apply, smul_apply, smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have h₁ := mul_le_mul (P.bound_deriv i t) ((P.test i).bound v) (norm_nonneg _) (P.E_nonneg i)
    have h₂ := mul_le_mul (P.bound i t) (P.bound_transport i v) (norm_nonneg _) (P.E_nonneg i)
    linarith
  have hGm (i : ι) (t : ℝ) : (f t).moment (P.n i) (G i t) =
      ((deriv (P.η i : ℝ → ℝ) t : ℝ) : ℂ) * (f t).moment (P.n i) (P.φ i) +
        ((P.η i t : ℝ) : ℂ) * (f t).moment (P.n i) (transportTest (P.n i) (P.φ i)) := by
    simp only [G, PhaseSobolev.moment_add, PhaseSobolev.moment_smul]
  have hpt : ∀ᵐ t ∂ν, HasSum (fun i =>
      ((((deriv (P.η i : ℝ → ℝ) t : ℝ) : ℂ) * (f t).moment (P.n i) (P.φ i) +
        ((P.η i t : ℝ) : ℂ) * (f t).moment (P.n i) (transportTest (P.n i) (P.φ i))).re))
      (∫ θ, ∫ v, (f t).perturbation θ v * ψ.kineticDeriv t θ v) := by
    filter_upwards [hreal] with t ht
    have h := (f t).hasSum_re_moment hkw ht (P.summable.mul_left 2) (fun i v => hG i t v)
      (P.hasSum_kineticDeriv ψ t)
    simpa only [hGm] using h
  have hmeas (i : ι) : AEStronglyMeasurable (fun t =>
      ((((deriv (P.η i : ℝ → ℝ) t : ℝ) : ℂ) * (f t).moment (P.n i) (P.φ i) +
        ((P.η i t : ℝ) : ℂ) * (f t).moment (P.n i) (transportTest (P.n i) (P.φ i))).re)) ν := by
    have hdc : Continuous (deriv (P.η i : ℝ → ℝ)) := ((P.η i).smooth 1).continuous_deriv le_rfl
    have h₁ := (integrableOn_moment hf (P.n i) (P.φ i)).bdd_mul
      (Complex.continuous_ofReal.comp hdc).aestronglyMeasurable (c := P.E i)
      (ae_of_all _ fun t => by rw [Function.comp_apply, Complex.norm_real]; exact P.bound_deriv i t)
    have h₂ := (integrableOn_moment hf (P.n i) (transportTest (P.n i) (P.φ i))).bdd_mul
      (Complex.continuous_ofReal.comp (P.η i).continuous).aestronglyMeasurable (c := P.E i)
      (ae_of_all _ fun t => by rw [Function.comp_apply, Complex.norm_real]; exact P.bound i t)
    exact Complex.continuous_re.comp_aestronglyMeasurable (h₁.add h₂).aestronglyMeasurable
  refine (hasSum_integral_of_summable_mul (μ := ν) (P.summable.mul_left 2)
    (integrable_const (κ * (1 + R ^ 2))) hmeas (fun i => ?_) hpt).2
  filter_upwards [hreal, hR] with t ht htR
  rw [← hGm]
  refine (hmom (f t) ht _ _ _ (hG i t)).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (one_add_sq_le (norm_nonneg _) htR) hκ)
    (mul_nonneg zero_le_two (mul_nonneg (P.E_nonneg i) (P.A i).coe_nonneg))

/-- The collision term of the paper identity for a series of product tests is integrable in
time and is the series of the collision terms of the mode identities. -/
theorem hasSum_collision (hK : AMSYKernel K s γ) (hkw : 9 / 2 < k) [Countable ι]
    (ψ : PaperTestFunction T) (P : ProductSeries T ψ ι)
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun t => ∫ θ : Position,
      weakCollision K ((f t).density θ) ((f t).density θ) (ψ.onTorus t θ)) (Ioo 0 T) ∧
    HasSum (fun i => ∫ t in Ioo 0 T, (((P.η i t : ℝ) : ℂ) *
      collisionMoment K (P.n i) (P.φ i) (f t).density (f t).density).re)
      (∫ t in Ioo 0 T, ∫ θ : Position,
        weakCollision K ((f t).density θ) ((f t).density θ) (ψ.onTorus t θ)) := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  obtain ⟨R, hR₀, hR⟩ := exists_ae_norm_le hf
  obtain ⟨M, c, D, -, -, hD, hcol⟩ :=
    PhaseSobolev.exists_collision_slice_bound (m₀ := m₀) hK hkw
  let κ := torusAffineConst M c
  have hκ : 0 ≤ κ := torusAffineConst_nonneg M c
  have hmeas (i : ι) : AEStronglyMeasurable (fun t => (((P.η i t : ℝ) : ℂ) *
      collisionMoment K (P.n i) (P.φ i) (f t).density (f t).density).re) ν :=
    Complex.continuous_re.comp_aestronglyMeasurable
      ((Complex.continuous_ofReal.comp (P.η i).continuous).aestronglyMeasurable.mul
        (integrableOn_collisionMoment hK hkw hf (P.n i) (P.φ i)).aestronglyMeasurable)
  refine hasSum_integral_of_summable_mul (μ := ν) (P.summable.mul_right (D * (κ * (1 + R ^ 2))))
    (integrable_const 1) hmeas (fun i => ?_)
    (ae_of_all _ fun t => (P.hasSum_collisionMoment hK hkw ψ (f t) t).2)
  filter_upwards [hR] with t htR
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_one]
  have h₁ := PhaseSobolev.norm_collisionMoment_le hD hcol (f t) (P.n i) (P.test i)
  have h₂ : (P.A i : ℝ) * D * (κ * (1 + ‖f t‖ ^ 2)) ≤ P.A i * (D * (κ * (1 + R ^ 2))) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (one_add_sq_le (norm_nonneg _) htR) hκ) hD) (P.A i).coe_nonneg
  calc |P.η i t| * ‖collisionMoment K (P.n i) (P.φ i) (f t).density (f t).density‖
      ≤ P.E i * (P.A i * (D * (κ * (1 + R ^ 2)))) :=
        mul_le_mul (P.bound i t) (h₁.trans h₂) (norm_nonneg _) (P.E_nonneg i)
    _ = _ := by ring

/-- The initial term of the paper identity for a series of product tests is the series of the
initial terms of the mode identities. -/
theorem hasSum_initial (hkw : 9 / 2 < k) [Countable ι] (ψ : PaperTestFunction T)
    (P : ProductSeries T ψ ι) (hf₀ : f₀.IsReal) :
    HasSum (fun i => (((P.η i 0 : ℝ) : ℂ) * f₀.moment (P.n i) (P.φ i)).re)
      (∫ θ : Position, ∫ v, f₀.perturbation θ v * ψ.onTorus 0 θ v) := by
  have hg (i : ι) (v : V) : ‖((((P.η i 0 : ℝ) : ℂ)) • P.φ i) v‖ ≤ P.E i * P.A i := by
    rw [smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (P.bound i 0) ((P.test i).bound v) (norm_nonneg _) (P.E_nonneg i)
  have h := f₀.hasSum_re_moment hkw hf₀ P.summable hg (Ψ := ψ.onTorus 0) fun θ v => by
    refine (P.hasSum 0 (TorusSobolev.cellRep θ) v).congr_fun fun i => ?_
    rw [smul_apply, smul_eq_mul, ← planeWave_cellRep, mul_left_comm, Complex.re_ofReal_mul]
  simpa only [PhaseSobolev.moment_smul] using h

/-- The real part of the mode residual, split into the transport, collision and initial
terms. -/
theorem re_modeResidual_eq (hK : AMSYKernel K s γ) (hkw : 9 / 2 < k)
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T))) (n : Fin 3 → ℤ) (φ : S) (η : 𝓢(ℝ, ℝ))
    {E : ℝ} (hE : ∀ t, |η t| ≤ E) (hE' : ∀ t, |deriv (η : ℝ → ℝ) t| ≤ E) :
    (modeResidual K T f₀ f n φ η).re =
      (∫ t in Ioo 0 T, ((((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * (f t).moment n φ +
        ((η t : ℝ) : ℂ) * (f t).moment n (transportTest n φ)).re)) +
      (∫ t in Ioo 0 T, (((η t : ℝ) : ℂ) *
        collisionMoment K n φ (f t).density (f t).density).re) +
      (((η 0 : ℝ) : ℂ) * f₀.moment n φ).re := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have hdc : Continuous (deriv (η : ℝ → ℝ)) := (η.smooth 1).continuous_deriv le_rfl
  have hη'm : AEStronglyMeasurable (fun t => ((deriv (η : ℝ → ℝ) t : ℝ) : ℂ)) ν :=
    (Complex.continuous_ofReal.comp hdc).aestronglyMeasurable
  have hηm : AEStronglyMeasurable (fun t => ((η t : ℝ) : ℂ)) ν :=
    (Complex.continuous_ofReal.comp η.continuous).aestronglyMeasurable
  have hη'b : ∀ᵐ t ∂ν, ‖((deriv (η : ℝ → ℝ) t : ℝ) : ℂ)‖ ≤ E :=
    ae_of_all _ fun t => by rw [Complex.norm_real]; exact hE' t
  have hηb : ∀ᵐ t ∂ν, ‖((η t : ℝ) : ℂ)‖ ≤ E :=
    ae_of_all _ fun t => by rw [Complex.norm_real]; exact hE t
  have hg₁ : Integrable (fun t => ((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * (f t).moment n φ +
      ((η t : ℝ) : ℂ) * (f t).moment n (transportTest n φ)) ν :=
    ((integrableOn_moment hf n φ).bdd_mul hη'm hη'b).add
      ((integrableOn_moment hf n (transportTest n φ)).bdd_mul hηm hηb)
  have hg₂ : Integrable (fun t => ((η t : ℝ) : ℂ) *
      collisionMoment K n φ (f t).density (f t).density) ν :=
    (integrableOn_collisionMoment hK hkw hf n φ).bdd_mul hηm hηb
  have hsum : modeResidual K T f₀ f n φ η =
      (∫ t in Ioo 0 T, ((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * (f t).moment n φ +
        ((η t : ℝ) : ℂ) * (f t).moment n (transportTest n φ)) +
      (∫ t in Ioo 0 T, ((η t : ℝ) : ℂ) * collisionMoment K n φ (f t).density (f t).density) +
      ((η 0 : ℝ) : ℂ) * f₀.moment n φ := by
    unfold modeResidual
    rw [← integral_add hg₁ hg₂]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  rw [hsum, Complex.add_re, Complex.add_re, ← integral_re_complex hg₁,
    ← integral_re_complex hg₂]

/-- **Mode ⇒ paper for series of product tests.** For a mode-wise weak solution with real
initial datum in `Y_l`, `l > 9/2`, a paper test written as a series of product tests satisfies
the integrability clauses and the identity of the paper weak formulation. -/
theorem paperClauses_of_productSeries (hK : AMSYKernel K s γ) (hkw : 9 / 2 < k)
    (hf₀ : f₀.IsReal) (hw : IsWeakSolution K T f₀ f) [Countable ι] (ψ : PaperTestFunction T)
    (P : ProductSeries T ψ ι) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun θ : Position =>
        weakCollision K ((f t).density θ) ((f t).density θ) (ψ.onTorus t θ))) ∧
    IntegrableOn (fun t => ∫ θ : Position,
      weakCollision K ((f t).density θ) ((f t).density θ) (ψ.onTorus t θ)) (Ioo 0 T) ∧
    (∫ t in Ioo 0 T, ∫ θ : Position, ∫ v, (f t).perturbation θ v * ψ.kineticDeriv t θ v) +
      (∫ t in Ioo 0 T, ∫ θ : Position,
        weakCollision K ((f t).density θ) ((f t).density θ) (ψ.onTorus t θ)) +
      ∫ θ : Position, ∫ v, f₀.perturbation θ v * ψ.onTorus 0 θ v = 0 := by
  obtain ⟨hf, hreal, hmode⟩ := hw
  obtain ⟨hI₂, hS₂⟩ := hasSum_collision hK hkw ψ P hf
  have hS₁ := hasSum_transport hkw ψ P hf hreal
  have hS₃ := hasSum_initial hkw ψ P hf₀
  refine ⟨ae_of_all _ fun t => (P.hasSum_collisionMoment hK hkw ψ (f t) t).1, hI₂, ?_⟩
  have h := (hS₁.add hS₂).add hS₃
  refine h.unique (hasSum_zero.congr_fun fun i => ?_)
  rw [← re_modeResidual_eq hK hkw hf (P.n i) (P.φ i) (P.η i) (P.bound i) (P.bound_deriv i)]
  have hz : modeResidual K T f₀ f (P.n i) (P.φ i) (P.η i) = 0 :=
    (hmode (P.n i) (P.φ i)).2.2 (P.η i) (P.hasCompactSupport i) (P.tsupport_subset i)
  rw [hz, Complex.zero_re]

end ProductSeries

end KineticTheory.Boltzmann.AMSY
