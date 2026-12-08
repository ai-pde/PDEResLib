import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.FrozenCollisionTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PaperWeakForm.CollisionLinear

/-!
# Bounds on the weak collision term for smooth bounded tests

For a test `χ : ℝ³ → ℂ` that is bounded with bounded derivative and Lipschitz derivative, the
inner integrand of the weak collision term (`collisionKernelIntegrand`) is bounded by
`D(χ) ⟨v⟩³ ⟨v⋆⟩³` (`norm_collisionKernelIntegrand_le`), with `D(χ)` linear in the three
constants of `χ`. Hence, for inputs `F`, `G` with `⟨v⟩³ F, ⟨v⟩³ G ∈ L¹`:

* the three nested integrability hypotheses of `weakCollision_re_of_integrable` hold
  (`weakCollision_integrable_hyps`, step L3-hyp of roadmap §7A), so
  `⟨Q(F, G), Re χ⟩ = Re ⟨Q(F, G), χ⟩` (`weakCollision_re`);
* `‖⟨Q(F, G), χ⟩‖ ≤ D(χ) ‖⟨v⟩³ F‖₁ ‖⟨v⟩³ G‖₁` (`norm_weakCollision_le_moments`).

For a perturbation `f ∈ Y_l` with `l > 9/2`, every velocity slice of the density has the cube
moment (`PhaseSobolev.memLp_bracket_density`), bounded by the slice norm
(`PhaseSobolev.exists_bracket_density_bound`). This is step L4 of roadmap §7A.
-/

open MeasureTheory Metric PDEResLib
open scoped SchwartzMap ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "V" => Vel 3

variable {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} {χ : V → ℂ} {C₀ C₁ : ℝ} {B : ℝ≥0}

/-- The constant `D(χ)` of the kernel bound: `(max(B, 2 C₀) + C₁) C c_s`. -/
def collisionTestConst (C : ℝ≥0) (s : ℝ) (C₀ C₁ : ℝ) (B : ℝ≥0) : ℝ :=
  (max (B : ℝ) (2 * C₀) + C₁) * ((C : ℝ) * angularMomentConst 3 s)

/-- The constant `D(χ)` is nonnegative. -/
theorem collisionTestConst_nonneg (hs : s < 1) (h₁ : 0 ≤ C₁) :
    0 ≤ collisionTestConst C s C₀ C₁ B :=
  mul_nonneg (add_nonneg (le_trans B.coe_nonneg (le_max_left _ _)) h₁)
    (mul_nonneg C.coe_nonneg (angularMomentConst_nonneg hs))

/-- The inner integrand of the weak collision term is bounded by `D(χ) ⟨v⟩³ ⟨v⋆⟩³`. -/
theorem norm_collisionKernelIntegrand_le (hK : HasAngularTailBound K s C) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hχ : Differentiable ℝ χ) (h₀ : ∀ v, ‖χ v‖ ≤ C₀) (h₁ : ∀ v, ‖fderiv ℝ χ v‖ ≤ C₁)
    (h₂ : LipschitzWith B (fderiv ℝ χ)) (v w : V) :
    ‖collisionKernelIntegrand K χ v w‖ ≤
      collisionTestConst C s C₀ C₁ B * (bracket v ^ 3 * bracket w ^ 3) := by
  have hF := hK.hasFiniteMomentumTransfer (by decide : 2 ≤ 3) hs
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (h₁ v)
  have hmax : 0 ≤ max (B : ℝ) (2 * C₀) := le_trans B.coe_nonneg (le_max_left _ _)
  have h₂' := norm_integral_angularRemainder_le hF (fun _ _ => le_rfl) hχ h₀ h₂ v w
  have h₃ := ((fderiv ℝ χ v).le_opNorm _).trans
    (mul_le_mul (h₁ v) (norm_momentumTransfer_le hF hF (fun _ _ => le_rfl) (v - w))
      (norm_nonneg _) hC₁)
  obtain ⟨h₄, h₅⟩ := remainderWeight_le_bracket hK hs hγ hγ₁ hkin v w
  unfold collisionKernelIntegrand
  refine (norm_add_le _ _).trans ((add_le_add h₂' h₃).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left h₄ hmax)
    (mul_le_mul_of_nonneg_left h₅ hC₁)).trans_eq ?_
  unfold collisionTestConst
  ring

/-- The inner integrand of the weak collision term is jointly measurable. -/
theorem measurable_collisionKernelIntegrand (hk : Measurable K.kin) (hb : Measurable K.ang)
    (hc : Continuous χ) (hd : Continuous (fderiv ℝ χ)) :
    Measurable fun z : V × V => collisionKernelIntegrand K χ z.1 z.2 := by
  have hR := stronglyMeasurable_angularRemainder K hk hb hc hd
  exact (hR.integral_prod_right' (ν := sphereMeasure 3)).measurable.add
    ((continuous_fst.clm_apply continuous_snd).measurable.comp
      ((hd.measurable.comp measurable_fst).prodMk
        ((measurable_momentumTransfer K hk hb).comp (measurable_fst.sub measurable_snd))))

/-- The hypotheses on the test `χ` used by the bounds of this file. -/
structure IsCollisionTest (χ : V → ℂ) (C₀ C₁ : ℝ) (B : ℝ≥0) : Prop where
  /-- `χ` is differentiable. -/
  differentiable : Differentiable ℝ χ
  /-- `Dχ` is continuous. -/
  continuous_fderiv : Continuous (fderiv ℝ χ)
  /-- `|χ| ≤ C₀`. -/
  bound : ∀ v, ‖χ v‖ ≤ C₀
  /-- `|Dχ| ≤ C₁`. -/
  bound_fderiv : ∀ v, ‖fderiv ℝ χ v‖ ≤ C₁
  /-- `Dχ` is `B`-Lipschitz. -/
  lipschitz_fderiv : LipschitzWith B (fderiv ℝ χ)

variable {F G : V → ℝ}

/-- The integrand of the weak collision term is integrable on `ℝ³ × ℝ³` for inputs with
integrable cube moments. -/
theorem integrable_collisionKernelIntegrand_prod (hK : HasAngularTailBound K s C)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hχ : IsCollisionTest χ C₀ C₁ B)
    (hF : MemLp (fun v => bracket v ^ (3 : ℕ) * F v) 1 volume)
    (hG : MemLp (fun v => bracket v ^ (3 : ℕ) * G v) 1 volume) :
    Integrable (fun z : V × V => (F z.2 * G z.1) • collisionKernelIntegrand K χ z.1 z.2)
      (volume.prod volume) := by
  have hm := measurable_collisionKernelIntegrand (K := K) hk hK.measurable_ang
    hχ.differentiable.continuous hχ.continuous_fderiv
  have h₀ := (memLp_one_iff_integrable.mp hG).norm.mul_prod (memLp_one_iff_integrable.mp hF).norm
  refine (h₀.const_mul (collisionTestConst C s C₀ C₁ B)).mono' ?_ (ae_of_all _ fun z => ?_)
  · exact (((aemeasurable_of_memLp_bracket hF).comp_snd.mul
      (aemeasurable_of_memLp_bracket hG).comp_fst).aestronglyMeasurable.smul
        hm.aestronglyMeasurable)
  · rw [norm_smul, norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_collisionKernelIntegrand_le hK hs hγ hγ₁ hkin
      hχ.differentiable hχ.bound hχ.bound_fderiv hχ.lipschitz_fderiv z.1 z.2)
        (by positivity)).trans_eq ?_
    simp only [norm_mul, Real.norm_of_nonneg (pow_nonneg (bracket_pos _).le 3)]
    ring

/-- **L3-hyp.** The three nested integrability hypotheses of `weakCollision_re_of_integrable`
hold for inputs with integrable cube moments. -/
theorem weakCollision_integrable_hyps (hK : HasAngularTailBound K s C)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hχ : IsCollisionTest χ C₀ C₁ B)
    (hF : MemLp (fun v => bracket v ^ (3 : ℕ) * F v) 1 volume)
    (hG : MemLp (fun v => bracket v ^ (3 : ℕ) * G v) 1 volume) :
    (∀ v vs, Integrable (fun σ => angularRemainder K χ v vs σ) (sphereMeasure 3)) ∧
    (∀ v, Integrable fun vs => (F vs * G v) • collisionKernelIntegrand K χ v vs) ∧
    Integrable fun v => ∫ vs, (F vs * G v) • collisionKernelIntegrand K χ v vs := by
  refine ⟨fun v vs =>
    (hK.hasFiniteMomentumTransfer (by decide : 2 ≤ 3) hs).integrable_angularRemainder
      hχ.differentiable hχ.bound hχ.lipschitz_fderiv v vs, fun v => ?_,
    (integrable_collisionKernelIntegrand_prod hK hk hs hγ hγ₁ hkin hχ hF hG).integral_prod_left⟩
  have hm := measurable_collisionKernelIntegrand (K := K) hk hK.measurable_ang
    hχ.differentiable.continuous hχ.continuous_fderiv
  refine ((memLp_one_iff_integrable.mp hF).norm.const_mul
    (‖G v‖ * collisionTestConst C s C₀ C₁ B * bracket v ^ 3)).mono' ?_
    (ae_of_all _ fun vs => ?_)
  · exact (((aemeasurable_of_memLp_bracket hF).mul_const (G v)).aestronglyMeasurable.smul
      (hm.comp measurable_prodMk_left).aestronglyMeasurable)
  · rw [norm_smul, norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_collisionKernelIntegrand_le hK hs hγ hγ₁ hkin
      hχ.differentiable hχ.bound hχ.bound_fderiv hχ.lipschitz_fderiv v vs)
        (by positivity)).trans_eq ?_
    simp only [norm_mul, Real.norm_of_nonneg (pow_nonneg (bracket_pos _).le 3)]
    ring

/-- The weak collision term of `Re χ` is the real part of that of `χ`, for inputs with
integrable cube moments. -/
theorem weakCollision_re (hK : HasAngularTailBound K s C)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hχ : IsCollisionTest χ C₀ C₁ B)
    (hF : MemLp (fun v => bracket v ^ (3 : ℕ) * F v) 1 volume)
    (hG : MemLp (fun v => bracket v ^ (3 : ℕ) * G v) 1 volume) :
    weakCollision K F G (fun u => (χ u).re) = (weakCollision K F G χ).re := by
  obtain ⟨h₁, h₂, h₃⟩ := weakCollision_integrable_hyps hK hk hs hγ hγ₁ hkin hχ hF hG
  exact weakCollision_re_of_integrable K F G hχ.differentiable h₁ h₂ h₃

/-- `‖⟨Q(F, G), χ⟩‖ ≤ D(χ) ‖⟨v⟩³ F‖₁ ‖⟨v⟩³ G‖₁`. -/
theorem norm_weakCollision_le_moments (hK : HasAngularTailBound K s C)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hχ : IsCollisionTest χ C₀ C₁ B)
    (hF : MemLp (fun v => bracket v ^ (3 : ℕ) * F v) 1 volume)
    (hG : MemLp (fun v => bracket v ^ (3 : ℕ) * G v) 1 volume) :
    ‖weakCollision K F G χ‖ ≤ collisionTestConst C s C₀ C₁ B *
      ((∫ v, ‖bracket v ^ (3 : ℕ) * F v‖) * ∫ v, ‖bracket v ^ (3 : ℕ) * G v‖) := by
  have hi := integrable_collisionKernelIntegrand_prod hK hk hs hγ hγ₁ hkin hχ hF hG
  have he : weakCollision K F G χ = ∫ z, (F z.2 * G z.1) • collisionKernelIntegrand K χ z.1 z.2
      ∂(volume.prod volume) := by
    rw [integral_prod _ hi]
    rfl
  have h₀ := (memLp_one_iff_integrable.mp hG).norm.mul_prod (memLp_one_iff_integrable.mp hF).norm
  rw [he]
  refine (norm_integral_le_of_norm_le (h₀.const_mul (collisionTestConst C s C₀ C₁ B))
    (ae_of_all _ fun z => ?_)).trans_eq ?_
  · rw [norm_smul, norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_collisionKernelIntegrand_le hK hs hγ hγ₁ hkin
      hχ.differentiable hχ.bound hχ.bound_fderiv hχ.lipschitz_fderiv z.1 z.2)
        (by positivity)).trans_eq ?_
    simp only [norm_mul, Real.norm_of_nonneg (pow_nonneg (bracket_pos _).le 3)]
    ring
  · rw [integral_const_mul, integral_prod_mul (fun v : V => ‖bracket v ^ (3 : ℕ) * G v‖)
      (fun v : V => ‖bracket v ^ (3 : ℕ) * F v‖), mul_comm (∫ v, ‖_ * G v‖)]


/-- A Schwartz test satisfies the test hypotheses, with its first three sup seminorms. -/
theorem isCollisionTest_schwartz (ψ : 𝓢(V, ℂ)) :
    IsCollisionTest ψ (SchwartzMap.seminorm ℝ 0 0 ψ)
      (SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.fderivCLM ℝ V ℂ ψ))
      ⟨SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.fderivCLM ℝ V (V →L[ℝ] ℂ)
        (SchwartzMap.fderivCLM ℝ V ℂ ψ)), apply_nonneg _ _⟩ where
  differentiable := ψ.differentiable
  continuous_fderiv := (SchwartzMap.fderivCLM ℝ V ℂ ψ).continuous
  bound := SchwartzMap.norm_le_seminorm ℝ ψ
  bound_fderiv := SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.fderivCLM ℝ V ℂ ψ)
  lipschitz_fderiv := lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    (SchwartzMap.fderivCLM ℝ V ℂ ψ).differentiable fun v =>
      SchwartzMap.norm_le_seminorm ℝ
        (SchwartzMap.fderivCLM ℝ V (V →L[ℝ] ℂ) (SchwartzMap.fderivCLM ℝ V ℂ ψ)) v

variable {m₀ : ℝ≥0} {k : ℝ}

/-- For `l > 9/2`, every velocity slice of the density of `f ∈ Y_l` has an integrable cube
moment, bounded affinely by the slice norm. -/
theorem PhaseSobolev.exists_bracket_density_bound (hkw : 9 / 2 < k) :
    ∃ M c : ℝ, 0 ≤ M ∧ 0 ≤ c ∧ ∀ (f : PhaseSobolev 0 m₀ k) (θ : Position),
      MemLp (fun v => bracket v ^ (3 : ℕ) * f.density θ v) 1 volume ∧
      (∫ v, ‖bracket v ^ (3 : ℕ) * f.density θ v‖) ≤ M + c * ‖f.derivative none θ‖ := by
  have hw : 9 / 2 < derivativeWeight m₀ k none := by
    simpa only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero]
      using hkw
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment _ hw
  have hμ := memLp_bracket_stdMaxwellian
  refine ⟨∫ v, ‖bracket v ^ (3 : ℕ) * stdMaxwellian 3 v‖, ‖J‖,
    integral_nonneg fun _ => norm_nonneg _, norm_nonneg _, fun f θ => ?_⟩
  let u := f.derivative none θ
  have hp : MemLp (fun v => bracket v ^ (3 : ℕ) * f.perturbation θ v) 1 volume :=
    (Lp.memLp (J u)).ae_eq (hJ u)
  have hsum : (fun v => bracket v ^ (3 : ℕ) * f.density θ v) = fun v =>
      bracket v ^ (3 : ℕ) * stdMaxwellian 3 v + bracket v ^ (3 : ℕ) * f.perturbation θ v := by
    funext v
    simp only [PhaseSobolev.density]
    ring
  have hμ' := memLp_one_iff_integrable.mp hμ
  have hp' := memLp_one_iff_integrable.mp hp
  refine ⟨hsum ▸ hμ.add hp, ?_⟩
  simp only [PhaseSobolev.density, mul_add]
  have hnorm : (∫ v, ‖bracket v ^ (3 : ℕ) * f.perturbation θ v‖) = ‖J u‖ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [hJ u] with v hv
    rw [hv]
    rfl
  calc _ ≤ (∫ v, ‖bracket v ^ (3 : ℕ) * stdMaxwellian 3 v‖) +
          ∫ v, ‖bracket v ^ (3 : ℕ) * f.perturbation θ v‖ := by
        rw [← integral_add hμ'.norm hp'.norm]
        exact integral_mono (hμ'.add hp').norm (hμ'.norm.add hp'.norm)
          fun v => norm_add_le _ _
    _ ≤ _ := by
        rw [hnorm]
        gcongr
        exact J.le_opNorm u

/-- **L4.** For `l > 9/2` the weak collision term of a velocity slice of the density of
`f ∈ Y_l` is bounded by `D(χ) (M + c ‖f(θ)‖)²`. -/
theorem PhaseSobolev.exists_weakCollision_density_bound (hK : HasAngularTailBound K s C)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hkw : 9 / 2 < k) :
    ∃ M c : ℝ, 0 ≤ M ∧ 0 ≤ c ∧ ∀ (f : PhaseSobolev 0 m₀ k) (θ : Position)
      {χ : V → ℂ} {C₀ C₁ : ℝ} {B : ℝ≥0}, IsCollisionTest χ C₀ C₁ B →
      ‖weakCollision K (f.density θ) (f.density θ) χ‖ ≤
        collisionTestConst C s C₀ C₁ B * (M + c * ‖f.derivative none θ‖) ^ 2 := by
  obtain ⟨M, c, hM, hc, h⟩ := PhaseSobolev.exists_bracket_density_bound (m₀ := m₀) hkw
  refine ⟨M, c, hM, hc, fun f θ χ C₀ C₁ B hχ => ?_⟩
  obtain ⟨hF, hb⟩ := h f θ
  have hD := collisionTestConst_nonneg (C := C) (C₀ := C₀) (B := B) hs
    ((norm_nonneg _).trans (hχ.bound_fderiv 0))
  refine (norm_weakCollision_le_moments hK hk hs hγ hγ₁ hkin hχ hF hF).trans ?_
  rw [sq]
  have h₀ : 0 ≤ ∫ v, ‖bracket v ^ (3 : ℕ) * f.density θ v‖ := integral_nonneg fun _ => norm_nonneg _
  gcongr

end KineticTheory.Boltzmann.AMSY
