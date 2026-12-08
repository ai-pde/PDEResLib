import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PaperWeakForm.Basic

/-!
# Product tests of the paper weak formulation

For a time test `η`, a frequency `n` and a compactly supported velocity test `φ`, the function
`ψ(t, x, v) = η(t) Re(e^{-2πi n·x} φ(v))` is a real test function of the weak formulation of
AMSY (1.4) (`PaperTestFunction.product`). On the torus it is `η(t) Re(e_{-n}(θ) φ(v))`, and its
kinetic derivative is `η'(t) Re(e_{-n} φ) + η(t) Re(e_{-n} (transportTest n φ))`.

## Main definitions

* `planeWave n x = e_{-n}(π x)`, the plane wave on `ℝ³`;
* `PaperTestFunction.product η n φ`.
-/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal ContDiff SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

local notation "S" => 𝓢(Vel 3, ℂ)

/-- The linear phase `x ↦ Σᵢ 2πi (-nᵢ) xᵢ` of the plane wave `e_{-n}`. -/
def planePhase (n : Fin 3 → ℤ) : Vel 3 →L[ℝ] ℂ :=
  ∑ i : Fin 3, (2 * Real.pi * Complex.I * ((-n i : ℤ) : ℂ)) •
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i))

theorem planePhase_apply (n : Fin 3 → ℤ) (x : Vel 3) :
    planePhase n x = ∑ i : Fin 3, 2 * Real.pi * Complex.I * ((-n i : ℤ) : ℂ) * (x i : ℂ) := by
  simp [planePhase, smul_eq_mul]

/-- The plane wave `e_{-n}` lifted to `ℝ³`. -/
def planeWave (n : Fin 3 → ℤ) (x : Vel 3) : ℂ :=
  UnitAddTorus.mFourier (-n) (TorusSobolev.toTorus x)

theorem planeWave_eq_exp (n : Fin 3 → ℤ) (x : Vel 3) :
    planeWave n x = Complex.exp (planePhase n x) := by
  rw [planeWave, planePhase_apply, Complex.exp_sum]
  change ∏ i : Fin 3, fourier ((-n) i) ((x i : ℝ) : UnitAddCircle) = _
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_coe_apply, Pi.neg_apply]
  congr 1
  push_cast
  ring

theorem planeWave_cellRep (n : Fin 3 → ℤ) (θ : Position) :
    planeWave n (TorusSobolev.cellRep θ) = UnitAddTorus.mFourier (-n) θ := by
  rw [planeWave, TorusSobolev.toTorus_cellRep]

theorem planeWave_add_latticePt (n : Fin 3 → ℤ) (x : Vel 3) (z : Fin 3 → ℤ) :
    planeWave n (x + PoissonSummation.latticePt z) = planeWave n x := by
  rw [planeWave, TorusSobolev.toTorus_add_latticePt, planeWave]

theorem contDiff_planeWave (n : Fin 3 → ℤ) : ContDiff ℝ ∞ (planeWave n) := by
  have h : planeWave n = fun x => Complex.exp (planePhase n x) := funext (planeWave_eq_exp n)
  rw [h]
  exact Complex.contDiff_exp.comp (planePhase n).contDiff

theorem hasFDerivAt_planeWave (n : Fin 3 → ℤ) (x : Vel 3) :
    HasFDerivAt (planeWave n) (planeWave n x • planePhase n) x := by
  have h : planeWave n = fun x => Complex.exp (planePhase n x) := funext (planeWave_eq_exp n)
  rw [h]
  exact ((planePhase n).hasFDerivAt.cexp)

/-- The velocity factor of the transport test is the plane-wave phase in the direction `v`. -/
theorem transportTest_apply (n : Fin 3 → ℤ) (φ : S) (v : Vel 3) :
    transportTest n φ v = planePhase n v * φ v := by
  simp only [transportTest, sum_apply, smul_apply,
    FourierSchwartz.coordMul_apply, planePhase_apply, Finset.sum_mul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.zero_apply, sub_zero]
  push_cast
  ring

private theorem exists_lt_of_tsupport_subset {η : ℝ → ℝ} (hη : HasCompactSupport η) {T : ℝ}
    (hT : tsupport η ⊆ Iio T) : ∃ T' < T, ∀ t, T' ≤ t → η t = 0 := by
  rcases (tsupport η).eq_empty_or_nonempty with he | hne
  · refine ⟨T - 1, by linarith, fun t _ => image_eq_zero_of_notMem_tsupport ?_⟩
    rw [he]
    exact notMem_empty t
  · obtain ⟨m, hm, hmax⟩ := hη.isCompact.exists_isMaxOn hne continuous_id.continuousOn
    have hmT : m < T := hT hm
    refine ⟨(m + T) / 2, by linarith, fun t ht => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
    have : t ≤ m := hmax h
    linarith

private theorem exists_abs_of_hasCompactSupport {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [Zero F] {g : E → F} (hg : HasCompactSupport g) :
    ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → g x = 0 := by
  obtain ⟨R, hR⟩ := hg.isCompact.isBounded.subset_closedBall 0
  refine ⟨R + 1, fun x hx => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have := hR h
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

namespace PaperTestFunction

variable {T : ℝ}

/-- The product test `η(t) Re(e^{-2πi n·x} φ(v))`. -/
def product (η : 𝓢(ℝ, ℝ)) (hη : HasCompactSupport η) (hηT : tsupport η ⊆ Iio T)
    (n : Fin 3 → ℤ) (φ : S) (hφ : HasCompactSupport φ) : PaperTestFunction T where
  toFun t x v := η t * (planeWave n x * φ v).re
  contDiff := by
    have hη' : ContDiff ℝ ∞ fun p : ℝ × Vel 3 × Vel 3 => η p.1 :=
      (η.smooth ⊤).comp contDiff_fst
    have hw : ContDiff ℝ ∞ fun p : ℝ × Vel 3 × Vel 3 => planeWave n p.2.1 :=
      (contDiff_planeWave n).comp (contDiff_fst.comp contDiff_snd)
    have hφ' : ContDiff ℝ ∞ fun p : ℝ × Vel 3 × Vel 3 => φ p.2.2 :=
      (φ.smooth ⊤).comp (contDiff_snd.comp contDiff_snd)
    exact hη'.mul (Complex.reCLM.contDiff.comp (hw.mul hφ'))
  periodic t x v z := by
    simp only [planeWave_add_latticePt]
  exists_support := by
    obtain ⟨T', hT', hT'0⟩ := exists_lt_of_tsupport_subset hη hηT
    obtain ⟨R₁, hR₁⟩ := exists_abs_of_hasCompactSupport hη
    obtain ⟨R₂, hR₂⟩ := exists_abs_of_hasCompactSupport hφ
    refine ⟨max R₁ R₂, T', hT', fun t x v h => ?_⟩
    rcases h with h | h | h
    · have h' : R₁ ≤ ‖t‖ := by
        rw [Real.norm_eq_abs]
        linarith [le_max_left R₁ R₂, neg_abs_le t]
      rw [hR₁ t h', zero_mul]
    · rw [hT'0 t h, zero_mul]
    · rw [hR₂ v ((le_max_right _ _).trans h), mul_zero, Complex.zero_re, mul_zero]

variable {η : 𝓢(ℝ, ℝ)} {hη : HasCompactSupport η} {hηT : tsupport η ⊆ Iio T}
  {n : Fin 3 → ℤ} {φ : S} {hφ : HasCompactSupport φ}

theorem product_onTorus (t : ℝ) (θ : Position) (v : Vel 3) :
    (product η hη hηT n φ hφ).onTorus t θ v =
      η t * (UnitAddTorus.mFourier (-n) θ * φ v).re := by
  change η t * (planeWave n (TorusSobolev.cellRep θ) * φ v).re = _
  rw [planeWave_cellRep]

theorem product_kineticDeriv (t : ℝ) (θ : Position) (v : Vel 3) :
    (product η hη hηT n φ hφ).kineticDeriv t θ v =
      deriv η t * (UnitAddTorus.mFourier (-n) θ * φ v).re +
        η t * (UnitAddTorus.mFourier (-n) θ * transportTest n φ v).re := by
  let x := TorusSobolev.cellRep θ
  have ht : deriv (fun s => η s * (planeWave n x * φ v).re) t =
      deriv η t * (planeWave n x * φ v).re :=
    deriv_mul_const ((η.smooth 1).differentiable one_ne_zero t) _
  let L : ℂ →L[ℝ] ℝ := Complex.reCLM
  have hx : HasFDerivAt (fun y => η t * (planeWave n y * φ v).re)
      (η t • L.comp (φ v • planeWave n x • planePhase n)) x := by
    have h1 := (hasFDerivAt_planeWave n x).mul_const (φ v)
    exact (L.hasFDerivAt.comp x h1).const_mul (η t)
  change deriv (fun s => η s * (planeWave n x * φ v).re) t +
      fderiv ℝ (fun y => η t * (planeWave n y * φ v).re) x v = _
  rw [ht, hx.fderiv, planeWave_cellRep, transportTest_apply]
  simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply, Pi.smul_apply,
    smul_eq_mul, L, Complex.reCLM_apply]
  ring_nf

end PaperTestFunction

end KineticTheory.Boltzmann.AMSY
