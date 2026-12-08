import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PaperWeakForm.CollisionBound
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.MaxwellianEquilibrium
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PaperWeakForm.Moment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.Kernel

/-!
# The paper weak formulation gives the mode identity for compactly supported tests

For a velocity test `φ` with compact support, the product tests `η(t) Re(e_{-n}(x) φ(v))` and
`η(t) Re(e_{-n}(x) (-i φ)(v))` are real test functions of the paper weak formulation. Their
identities are the real and the imaginary part of the mode identity of `IsWeakSolution`
(`modeResidual_eq_zero_of_isPaperWeakSolution`).

On the way: the tested collision term of a density in `Y_l`, `l > 9/2`, is integrable on the torus
(`PhaseSobolev.integrable_weakCollision_density`), and its Fourier moment is integrable in time
for `f ∈ L^∞(0, T; Y_l)` (`integrableOn_collisionMoment`).
-/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(Vel 3, ℂ)

variable {K : CollisionKernel 3} {s γ : ℝ} {m₀ : ℝ≥0} {k : ℝ}

/-- The weight of the zeroth component of `Y_l` is `l`. -/
theorem nine_half_lt_derivativeWeight_none (hkw : 9 / 2 < k) :
    9 / 2 < derivativeWeight m₀ k none := by
  simpa only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero]
    using hkw

private theorem integrable_mFourier_mul (n : Fin 3 → ℤ) {q : Position → ℂ} (hq : Integrable q) :
    Integrable fun x => UnitAddTorus.mFourier (-n) x * q x :=
  hq.bdd_mul (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
    (ae_of_all _ fun x => ((UnitAddTorus.mFourier (-n)).norm_coe_le_norm x).trans
      UnitAddTorus.mFourier_norm.le)

/-- For `l > 9/2` the tested collision term of the density of `f ∈ Y_l` is integrable on the
torus, and its Fourier moment splits into the frozen and the Maxwellian parts. -/
theorem PhaseSobolev.integrable_weakCollision_density (hK : AMSYKernel K s γ) (hkw : 9 / 2 < k)
    (f : PhaseSobolev 0 m₀ k) (n : Fin 3 → ℤ) (φ : S) :
    Integrable (fun x : Position => weakCollision K (f.density x) (f.density x) φ) ∧
      collisionMoment K n φ f.density f.density =
        collisionMoment K n φ f.density f.perturbation +
          collisionMoment K n φ f.perturbation (fun _ => stdMaxwellian 3) := by
  obtain ⟨B, hB⟩ := hK.tail
  have hw := nine_half_lt_derivativeWeight_none (m₀ := m₀) hkw
  let F (x : Position) := weakCollision K (f.density x) (f.perturbation x) φ
  let G (x : Position) := weakCollision K (f.perturbation x) (stdMaxwellian 3) φ
  obtain ⟨_, hR⟩ := exists_continuous_frozen_density_collisionMoment hB hK.measurable_kin
    hK.s_lt_one hK.γ_pos.le hK.γ_le_one hK.kin_eq hw n φ
  obtain ⟨_, hL⟩ := exists_continuous_Maxwellian_sourceMoment hB hK.measurable_kin
    hK.s_lt_one hK.γ_pos.le hK.γ_le_one hK.kin_eq hw n φ
  have hF : Integrable F := (hR (f.derivative none) (f.derivative none)).1
  have hG : Integrable G := (hL (f.derivative none)).1
  have he := density_collision_eq_frozen hB hK.forward hK.measurable_kin hK.s_pos.le
    hK.s_lt_one hK.γ_pos hK.γ_le_one hK.kin_eq hw f f φ
  refine ⟨(hF.add hG).congr he.symm, ?_⟩
  unfold collisionMoment
  refine (integral_congr_ae
    (he.mono fun x hx => congrArg (UnitAddTorus.mFourier (-n) x * ·) hx)).trans ?_
  change (∫ x, UnitAddTorus.mFourier (-n) x * (F x + G x)) =
    (∫ x, UnitAddTorus.mFourier (-n) x * F x) + ∫ x, UnitAddTorus.mFourier (-n) x * G x
  simp_rw [mul_add]
  exact integral_add (integrable_mFourier_mul n hF) (integrable_mFourier_mul n hG)

/-- For `f ∈ L^∞(0, T; Y_l)`, `l > 9/2`, the Fourier moment of the collision term is integrable
in time. -/
theorem integrableOn_collisionMoment (hK : AMSYKernel K s γ) (hkw : 9 / 2 < k) {T : ℝ}
    {f : ℝ → PhaseSobolev 0 m₀ k} (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T)))
    (n : Fin 3 → ℤ) (φ : S) :
    IntegrableOn (fun t => collisionMoment K n φ (f t).density (f t).density) (Ioo 0 T) := by
  obtain ⟨B, hB⟩ := hK.tail
  have hw := nine_half_lt_derivativeWeight_none (m₀ := m₀) hkw
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let a (t : ℝ) := (f t).derivative none
  have hf₂ : MemLp f 2 ν := hf.mono_exponent le_top
  have ha : MemLp a 2 ν := hf₂.of_le
    ((PhaseSobolev.derivative none).continuous.comp_aestronglyMeasurable hf₂.1)
    (ae_of_all _ fun t => PiLp.norm_apply_le (f t).val none)
  obtain ⟨R, hR⟩ := exists_continuous_frozen_density_collisionMoment hB hK.measurable_kin
    hK.s_lt_one hK.γ_pos.le hK.γ_le_one hK.kin_eq hw n φ
  obtain ⟨L, hL⟩ := exists_continuous_Maxwellian_sourceMoment hB hK.measurable_kin
    hK.s_lt_one hK.γ_pos.le hK.γ_le_one hK.kin_eq hw n φ
  let P (t : ℝ) := collisionMoment K n φ (f t).density (f t).perturbation
  let M (t : ℝ) := collisionMoment K n φ (f t).perturbation (fun _ => stdMaxwellian 3)
  have hP : Integrable P ν :=
    (memLp_one_iff_integrable.1 (R.memLp_of_bilin 1
      (ha.add (memLp_const (maxwellianPhase _))) ha)).congr
      (ae_of_all _ fun t => (hR (a t) (a t)).2)
  have hM : Integrable M ν :=
    (L.integrable_comp (ha.integrable (by norm_num))).congr (ae_of_all _ fun t => (hL (a t)).2)
  exact (hP.add hM).congr (ae_of_all _ fun t =>
    ((f t).integrable_weakCollision_density hK hkw n φ).2.symm)

/-- The moment of `f ∈ L^∞(0, T; Y_l)` is integrable in time. -/
theorem integrableOn_moment {T : ℝ} {f : ℝ → PhaseSobolev 0 m₀ k}
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T))) (n : Fin 3 → ℤ) (φ : S) :
    IntegrableOn (fun t => (f t).moment n φ) (Ioo 0 T) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  exact ((phaseMomentCLM (derivativeWeight m₀ k none) n φ).comp
    (PhaseSobolev.derivative none)).integrable_comp (hf.integrable le_top)

/-- The moment is additive in the velocity test. -/
theorem PhaseSobolev.moment_add (f : PhaseSobolev 0 m₀ k) (n : Fin 3 → ℤ) (φ ψ : S) :
    f.moment n (φ + ψ) = f.moment n φ + f.moment n ψ := by
  simp only [PhaseSobolev.moment, map_add]

/-- The transport test is linear. -/
theorem transportTest_smul (n : Fin 3 → ℤ) (c : ℂ) (φ : S) :
    transportTest n (c • φ) = c • transportTest n φ := by
  ext v
  simp only [transportTest_apply, smul_apply, smul_eq_mul]
  ring

/-- A constant factor of the test passes through the collision moment. -/
theorem collisionMoment_smul (n : Fin 3 → ℤ) (c : ℂ) (φ : S) (F G : Position → Vel 3 → ℝ) :
    collisionMoment K n (c • φ) F G = c * collisionMoment K n φ F G := by
  unfold collisionMoment
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [show ((c • φ : S) : V → ℂ) = fun u => c * φ u from rfl,
    weakCollision_const_mul K _ _ c φ.differentiable]
  ring

/-- The left side of the mode identity of `IsWeakSolution`. -/
def modeResidual (K : CollisionKernel 3) (T : ℝ) (f₀ : PhaseSobolev 0 m₀ k)
    (f : ℝ → PhaseSobolev 0 m₀ k) (n : Fin 3 → ℤ) (φ : S) (η : 𝓢(ℝ, ℝ)) : ℂ :=
  (∫ t in Ioo 0 T,
    Complex.ofReal (deriv (η : ℝ → ℝ) t) * (f t).moment n φ +
      (η t : ℂ) * ((f t).moment n (transportTest n φ) +
        collisionMoment K n φ (f t).density (f t).density)) +
    (η 0 : ℂ) * f₀.moment n φ

/-- The mode residual is complex linear in the velocity test. -/
theorem modeResidual_smul (T : ℝ) (f₀ : PhaseSobolev 0 m₀ k) (f : ℝ → PhaseSobolev 0 m₀ k)
    (n : Fin 3 → ℤ) (c : ℂ) (φ : S) (η : 𝓢(ℝ, ℝ)) :
    modeResidual K T f₀ f n (c • φ) η = c * modeResidual K T f₀ f n φ η := by
  unfold modeResidual
  simp only [PhaseSobolev.moment_smul, transportTest_smul, collisionMoment_smul]
  rw [mul_add, ← integral_const_mul]
  congr 1
  · congr 1
    funext t
    ring
  · ring


private theorem integral_re_complex {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℂ} (hg : Integrable g μ) : ∫ x, (g x).re ∂μ = (∫ x, g x ∂μ).re :=
  integral_re hg

private theorem exists_bound_deriv {η : 𝓢(ℝ, ℝ)} (hη : HasCompactSupport η) :
    Continuous (deriv (η : ℝ → ℝ)) ∧ ∃ C, ∀ t, ‖deriv (η : ℝ → ℝ) t‖ ≤ C := by
  have hc : Continuous (deriv (η : ℝ → ℝ)) := (η.smooth 1).continuous_deriv le_rfl
  exact ⟨hc, hc.bounded_above_of_compact_support hη.deriv⟩

variable {T : ℝ} {f₀ : PhaseSobolev 0 m₀ k} {f : ℝ → PhaseSobolev 0 m₀ k}

/-- The real part of the mode identity: the paper identity for the product test
`η(t) Re(e_{-n}(x) φ(v))`. -/
theorem re_modeResidual_eq_zero (hK : AMSYKernel K s γ) (hkw : 9 / 2 < k) (hf₀ : f₀.IsReal)
    (hp : IsPaperWeakSolution K T f₀ f) (n : Fin 3 → ℤ) (φ : S) (hφ : HasCompactSupport φ)
    (η : 𝓢(ℝ, ℝ)) (hη : HasCompactSupport η) (hηT : tsupport η ⊆ Iio T) :
    (modeResidual K T f₀ f n φ η).re = 0 := by
  obtain ⟨hf, hreal, hψ⟩ := hp
  obtain ⟨-, -, hid⟩ := hψ (PaperTestFunction.product η hη hηT n φ hφ)
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  obtain ⟨B, hB⟩ := hK.tail
  obtain ⟨M, c, -, -, hmom⟩ := PhaseSobolev.exists_bracket_density_bound (m₀ := m₀) hkw
  let e (θ : Position) := UnitAddTorus.mFourier (-n) θ
  let η' (t : ℝ) : ℝ := deriv (η : ℝ → ℝ) t
  have hA : ∀ᵐ t ∂ν, (∫ θ : Position, ∫ v, (f t).perturbation θ v *
      (PaperTestFunction.product η hη hηT n φ hφ).kineticDeriv t θ v) =
      ((η' t : ℂ) * (f t).moment n φ + (η t : ℂ) * (f t).moment n (transportTest n φ)).re := by
    filter_upwards [hreal] with t ht
    have h := (f t).integral_perturbation_mul_re ht n
      ((η' t : ℂ) • φ + (η t : ℂ) • transportTest n φ)
    rw [PhaseSobolev.moment_add, PhaseSobolev.moment_smul, PhaseSobolev.moment_smul] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun θ => integral_congr_ae (ae_of_all _ fun v => ?_))
    beta_reduce
    rw [PaperTestFunction.product_kineticDeriv]
    congr 1
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [show e θ * (↑(η' t) * φ v + ↑(η t) * transportTest n φ v) =
      ↑(η' t) * (e θ * φ v) + ↑(η t) * (e θ * transportTest n φ v) by ring,
      Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hB₀ : (∫ θ : Position, ∫ v, f₀.perturbation θ v *
      (PaperTestFunction.product η hη hηT n φ hφ).onTorus 0 θ v) =
      ((η 0 : ℂ) * f₀.moment n φ).re := by
    have h := f₀.integral_perturbation_mul_re hf₀ n ((η 0 : ℂ) • φ)
    rw [PhaseSobolev.moment_smul] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun θ => integral_congr_ae (ae_of_all _ fun v => ?_))
    beta_reduce
    rw [PaperTestFunction.product_onTorus, smul_apply, smul_eq_mul]
    congr 1
    rw [mul_left_comm, Complex.re_ofReal_mul]
  have hC : ∀ t, (∫ θ : Position, weakCollision K ((f t).density θ) ((f t).density θ)
      ((PaperTestFunction.product η hη hηT n φ hφ).onTorus t θ)) =
      ((η t : ℂ) * collisionMoment K n φ (f t).density (f t).density).re := by
    intro t
    have hW := ((f t).integrable_weakCollision_density hK hkw n φ).1
    have hθ : ∀ θ, weakCollision K ((f t).density θ) ((f t).density θ)
        ((PaperTestFunction.product η hη hηT n φ hφ).onTorus t θ) =
        ((η t : ℂ) * (e θ * weakCollision K ((f t).density θ) ((f t).density θ) φ)).re := by
      intro θ
      have hχ := isCollisionTest_schwartz (((η t : ℂ) * e θ) • φ)
      have hF := (hmom (f t) θ).1
      have h := weakCollision_re hB hK.measurable_kin hK.s_lt_one hK.γ_pos.le hK.γ_le_one
        hK.kin_eq hχ hF hF
      have hfun : (PaperTestFunction.product η hη hηT n φ hφ).onTorus t θ =
          fun u => ((((η t : ℂ) * e θ) • φ : S) u).re := by
        funext u
        rw [PaperTestFunction.product_onTorus, smul_apply, smul_eq_mul, mul_assoc,
          Complex.re_ofReal_mul]
      rw [hfun, h, show ((((η t : ℂ) * e θ) • φ : S) : V → ℂ) =
          fun u => ((η t : ℂ) * e θ) * φ u from rfl,
        weakCollision_const_mul K _ _ _ φ.differentiable, mul_assoc]
    rw [integral_congr_ae (ae_of_all _ hθ),
      integral_re_complex ((integrable_mFourier_mul n hW).const_mul _), integral_const_mul]
    rfl
  obtain ⟨hdc, Cd, hCd⟩ := exists_bound_deriv hη
  obtain ⟨Ce, hCe⟩ := η.continuous.bounded_above_of_compact_support hη
  have hη'm : AEStronglyMeasurable (fun t => (η' t : ℂ)) ν :=
    (Complex.continuous_ofReal.comp hdc).aestronglyMeasurable
  have hηm : AEStronglyMeasurable (fun t => (η t : ℂ)) ν :=
    (Complex.continuous_ofReal.comp η.continuous).aestronglyMeasurable
  have hη'b : ∀ᵐ t ∂ν, ‖(η' t : ℂ)‖ ≤ Cd :=
    ae_of_all _ fun t => by rw [Complex.norm_real]; exact hCd t
  have hηb : ∀ᵐ t ∂ν, ‖(η t : ℂ)‖ ≤ Ce :=
    ae_of_all _ fun t => by rw [Complex.norm_real]; exact hCe t
  have hg₁ : Integrable (fun t => (η' t : ℂ) * (f t).moment n φ +
      (η t : ℂ) * (f t).moment n (transportTest n φ)) ν :=
    ((integrableOn_moment hf n φ).bdd_mul hη'm hη'b).add
      ((integrableOn_moment hf n (transportTest n φ)).bdd_mul hηm hηb)
  have hg₂ : Integrable (fun t => (η t : ℂ) *
      collisionMoment K n φ (f t).density (f t).density) ν :=
    (integrableOn_collisionMoment hK hkw hf n φ).bdd_mul hηm hηb
  have hsum : modeResidual K T f₀ f n φ η =
      (∫ t in Ioo 0 T, (η' t : ℂ) * (f t).moment n φ +
        (η t : ℂ) * (f t).moment n (transportTest n φ)) +
      (∫ t in Ioo 0 T, (η t : ℂ) * collisionMoment K n φ (f t).density (f t).density) +
      (η 0 : ℂ) * f₀.moment n φ := by
    unfold modeResidual
    rw [← integral_add hg₁ hg₂]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  rw [hsum, Complex.add_re, Complex.add_re, ← integral_re_complex hg₁,
    ← integral_re_complex hg₂]
  rw [integral_congr_ae hA, integral_congr_ae (ae_of_all _ hC), hB₀] at hid
  exact hid

/-- **Compact assembly.** The paper weak formulation gives the mode identity of
`IsWeakSolution` for compactly supported velocity tests. -/
theorem modeResidual_eq_zero_of_isPaperWeakSolution (hK : AMSYKernel K s γ) (hkw : 9 / 2 < k)
    (hf₀ : f₀.IsReal) (hp : IsPaperWeakSolution K T f₀ f) (n : Fin 3 → ℤ) (φ : S)
    (hφ : HasCompactSupport φ) (η : 𝓢(ℝ, ℝ)) (hη : HasCompactSupport η)
    (hηT : tsupport η ⊆ Iio T) :
    modeResidual K T f₀ f n φ η = 0 := by
  have h₁ := re_modeResidual_eq_zero hK hkw hf₀ hp n φ hφ η hη hηT
  have hφ' : HasCompactSupport ((-Complex.I) • φ) :=
    hφ.smul_left (f := fun _ : V => -Complex.I)
  have h₂ := re_modeResidual_eq_zero hK hkw hf₀ hp n _ hφ' η hη hηT
  rw [modeResidual_smul] at h₂
  apply Complex.ext h₁
  simpa [Complex.mul_re] using h₂

end KineticTheory.Boltzmann.AMSY
