import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.SmoothTestCollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PhaseSobolevEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.VelocityRepresentative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedMoment

/-! # Norms of the velocity profiles in the adjoint estimate -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The weighted Lebesgue seminorm `ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f
v) p volume)`. -/
local notation "n[" w "," p "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume)

/-- The norm of `weightedVelocityReal w u` is bounded above by the norm of `u`. -/
private theorem weightedVelocityReal_norm_le {w : ℝ} (u : H 0 w 2) :
    ‖weightedVelocityReal w u‖ ≤ ‖u‖ :=
  ((weightedVelocityReal w).le_opNorm u).trans ((mul_le_mul_of_nonneg_right
    (norm_weightedVelocityReal_le w) (norm_nonneg u)).trans_eq (one_mul _))

/-- The spatial supremum bound at the common weight applies to the
velocity representative of the top component. -/
theorem exists_ae_commonWeight_velocity_profile_le {s k : ℝ} {m₀ : ℝ≥0} (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : PhaseSobolev s m₀ k,
      let g (x : Position) (v : V) := (velocityRepresentative
        (WeightedBesselPotentialSpace.inclusion ℂ hs (f.derivative none x)) v).re
      ∀ᵐ x ∂volume, n[k - 2 * (m₀ : ℝ),2,g x] ≤ C * ‖f.val‖ := by
  obtain ⟨C, hC, h⟩ :=
    PhaseSobolev.exists_continuousMap_commonWeight (s := s) (k := k) (m₀ := m₀)
  refine ⟨C, hC, fun f => ?_⟩
  intro g
  obtain ⟨F, hF, hFn⟩ := h f
  filter_upwards [hF] with x hx
  let w := k - 2 * (m₀ : ℝ)
  let u := WeightedBesselPotentialSpace.inclusion ℂ hs (f.derivative none x)
  let z : H 0 w 2 := WeightedBesselPotentialSpace.inclusion ℂ hs (F x)
  have hd : u.toDistribution = z.toDistribution := by
    dsimp only [u, z]
    rw [WeightedBesselPotentialSpace.toDistribution_inclusion,
      WeightedBesselPotentialSpace.toDistribution_inclusion, ← hx,
      WeightedBesselPotentialSpace.toDistribution_inclusionWeight]
  have hnorm : n[w,2,g x] = ‖weightedVelocityReal w z‖ := by
    rw [norm_weightedVelocityReal_eq]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [velocityRepresentative_congr u z hd] with v hv
    exact congrArg (fun q : ℂ => bracket v ^ w * q.re) hv
  rw [hnorm]
  exact (weightedVelocityReal_norm_le z).trans
    ((WeightedBesselPotentialSpace.norm_inclusion_apply_le hs (F x)).trans
      ((F.norm_coe_le_norm x).trans hFn))

/-- Velocity moments below the common weight by more than 3/2 are bounded
uniformly in space by the energy phase Sobolev field. -/
theorem exists_ae_low_velocity_moment_le {p k : ℝ} {m₀ : ℝ≥0}
    (hw : 3 / 2 + p < k - 2 * (m₀ : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : PhaseSobolev 0 m₀ k,
      ∀ᵐ x ∂volume, n[p,1,fun v => (velocityRepresentative (f.derivative none x) v).re] ≤
        C * ‖f.val‖ := by
  obtain ⟨A, hA, hmoment⟩ := exists_eLpNorm_weighted_one_le_two hw
  obtain ⟨B, hB, hphase⟩ :=
    exists_ae_commonWeight_velocity_profile_le (k := k) (m₀ := m₀) (s := 0) le_rfl
  refine ⟨A.toReal * B, mul_nonneg ENNReal.toReal_nonneg hB, fun f => ?_⟩
  have he (x : Position) :
      WeightedBesselPotentialSpace.inclusion ℂ (show (0 : ℝ) ≤ 0 from le_rfl)
        (f.derivative none x) = f.derivative none x := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    exact WeightedBesselPotentialSpace.toDistribution_inclusion le_rfl (f.derivative none x)
  have hphase' := hphase f
  dsimp only at hphase'
  simp only [he] at hphase'
  filter_upwards [hphase'] with x hx
  let u := f.derivative none x
  let z := WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k none) u
  have hz : u.toDistribution = z.toDistribution :=
    (WeightedBesselPotentialSpace.toDistribution_inclusionWeight _ _).symm
  let w := k - 2 * (m₀ : ℝ)
  let F (v : V) := (velocityRepresentative u v).re
  have hfin : eLpNorm (fun v => bracket v ^ w * F v) 2 volume ≠ ⊤ := by
    refine ((Lp.memLp (weightedVelocityReal w z)).ae_eq ?_).eLpNorm_ne_top
    filter_upwards [ae_weightedVelocityReal w z, velocityRepresentative_congr u z hz] with v hv h
    rw [hv, show F v = (velocityRepresentative z v).re from congrArg Complex.re h]
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top hA hfin)
    (hmoment (Complex.continuous_re.measurable.comp (measurable_velocityRepresentative u)))
  rw [ENNReal.toReal_mul] at hle
  exact hle.trans ((mul_le_mul_of_nonneg_left hx ENNReal.toReal_nonneg).trans_eq
    (mul_assoc _ _ _).symm)

/-- A common realization of two phase Sobolev fields with the same top coefficients
gives equality of their velocity distributions at each derivative. -/
theorem PhaseSobolev.SameFunction.ae_derivative_toDistribution_eq
    {s t k l : ℝ} {m₀ : ℝ≥0} {f : PhaseSobolev s m₀ k} {g : PhaseSobolev t m₀ l}
    (h : f.SameFunction g) (a : SpatialDerivative) :
    ∀ᵐ x : Position ∂volume,
      (f.derivative a x).toDistribution = (g.derivative a x).toDistribution := by
  let F := PhaseSobolev.inclusion (min_le_left s t) (min_le_left k l) f
  let G := PhaseSobolev.inclusion (min_le_right s t) (min_le_right k l) g
  have hFG : F.derivative a = G.derivative a := by
    apply phaseFourierCoeff_injective (min s t) (derivativeWeight m₀ (min k l) a)
    funext n
    apply WeightedBesselPotentialSpace.toDistribution_injective
    have hf := f.toDistribution_coeff_inclusion (min_le_left s t) (min_le_left k l) a n
    have hg := g.toDistribution_coeff_inclusion (min_le_right s t) (min_le_right k l) a n
    have he : (phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.derivative a)).toDistribution =
        (phaseFourierCoeff t (derivativeWeight m₀ l a) n (g.derivative a)).toDistribution :=
      (f.toDistribution_phaseFourierCoeff_derivative a n).trans
        ((congrArg (a.symbol n • ·) (h n)).trans
          (g.toDistribution_phaseFourierCoeff_derivative a n).symm)
    exact hf.trans (he.trans hg.symm)
  filter_upwards [f.toDistribution_derivative_inclusion (min_le_left s t) (min_le_left k l) a,
    g.toDistribution_derivative_inclusion (min_le_right s t) (min_le_right k l) a] with x hf hg
  change (F.derivative a x).toDistribution = _ at hf
  change (G.derivative a x).toDistribution = _ at hg
  rw [← hf, ← hg, hFG]

/-- The two common-weight background profiles used in the
second-order adjoint estimate are bounded by the corresponding phase Sobolev field norms. -/
theorem exists_ae_frozen_common_profiles_le {s γ k : ℝ} {m₀ : ℝ≥0} (hs : 0 ≤ s) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (g : PhaseSobolev 0 m₀ k) (G : PhaseSobolev s m₀ (k + γ / 2)), g.SameFunction G →
      ∀ᵐ x : Position ∂volume,
        n[k - 2 * (m₀ : ℝ),2,g.perturbation x] ≤ C₀ * ‖g.val‖ ∧
        n[k - 2 * (m₀ : ℝ) + γ / 2,2,g.perturbation x] ≤ C₁ * ‖G.val‖ := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_ae_commonWeight_velocity_profile_le
    (s := 0) (k := k) (m₀ := m₀) le_rfl
  obtain ⟨C₁, hC₁, h₁⟩ := exists_ae_commonWeight_velocity_profile_le
    (k := k + γ / 2) (m₀ := m₀) hs
  refine ⟨C₀, C₁, hC₀, hC₁, fun g G hg => ?_⟩
  filter_upwards [h₀ g, h₁ G, hg.ae_derivative_toDistribution_eq none] with x hx hy hdist
  let u := g.derivative none x
  let z := WeightedBesselPotentialSpace.inclusion ℂ hs (G.derivative none x)
  have hzero : WeightedBesselPotentialSpace.inclusion ℂ (show (0 : ℝ) ≤ 0 from le_rfl) u = u := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    exact WeightedBesselPotentialSpace.toDistribution_inclusion le_rfl u
  have hx' : n[k - 2 * (m₀ : ℝ),2,fun v => (velocityRepresentative
      (WeightedBesselPotentialSpace.inclusion ℂ (show (0 : ℝ) ≤ 0 from le_rfl) u) v).re] ≤
      C₀ * ‖g.val‖ := hx
  rw [hzero] at hx'
  refine ⟨hx', ?_⟩
  have hz : u.toDistribution = z.toDistribution :=
    hdist.trans (WeightedBesselPotentialSpace.toDistribution_inclusion hs (G.derivative none
        x)).symm
  let w := k - 2 * (m₀ : ℝ) + γ / 2
  have he : n[w,2,g.perturbation x] = n[w,2,fun v => (velocityRepresentative z v).re] := by
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [velocityRepresentative_congr u z hz] with v hv
    exact congrArg (fun a : ℂ => bracket v ^ w * a.re) hv
  rw [he, show w = k + γ / 2 - 2 * (m₀ : ℝ) by dsimp [w]; ring]
  exact hy

/-- The real perturbation of a finite smooth phase Sobolev field is the real part of
its finite Schwartz field, up to velocity null sets. -/
theorem PhaseSobolev.ae_perturbation_eq_real_finiteSchwartzField {k : ℝ} {m₀ : ℝ≥0}
    (u : PhaseSobolev 0 m₀ k) (D : Finset (Fin 3 → ℤ)) {P : (Fin 3 → ℤ) → 𝓢(V, ℂ)}
    (hP : HasSchwartzTopCoeffs u P) (hD : ∀ n ∉ D, P n = 0) :
    ∀ᵐ x : Position ∂volume,
      u.perturbation x =ᵐ[volume] fun v => (finiteSchwartzField D P x v).re := by
  filter_upwards [u.ae_derivative_finiteSchwartzField none D hP hD] with x hx
  have he (n : Fin 3 → ℤ) : SpatialDerivative.symbol none n • P n = P n := by
    simp only [SpatialDerivative.symbol, one_smul]
  simp only [he] at hx
  change (fun v => (velocityRepresentative (u.derivative none x) v).re) =ᵐ[volume] _
  rw [hx]
  exact (velocityRepresentative_ofSchwartz (finiteSchwartzField D P x)).mono
    fun _ hv => congrArg Complex.re hv

/-- The finite Schwartz field has a jointly measurable real velocity
representative, as required by the scalar moment bounds. -/
theorem measurable_uncurry_real_finiteSchwartzField (D : Finset (Fin 3 → ℤ))
    (P : (Fin 3 → ℤ) → 𝓢(V, ℂ)) :
    Measurable (Function.uncurry (fun x : Position => (finiteSchwartzField D P x)
      |>.postcompCLM Complex.reCLM)) := by
  have h : Continuous (fun x : Position × V => ∑ n ∈ D,
      UnitAddTorus.mFourier n x.1 * P n x.2) :=
    continuous_finsetSum D fun n _ =>
      ((UnitAddTorus.mFourier n).continuous.comp continuous_fst).mul
        ((P n).continuous.comp continuous_snd)
  have he : Function.uncurry (fun x : Position => (finiteSchwartzField D P x)
        |>.postcompCLM Complex.reCLM) =
      fun x : Position × V => (∑ n ∈ D, UnitAddTorus.mFourier n x.1 * P n x.2).re := by
    funext x
    simp only [Function.uncurry, finiteSchwartzField, SchwartzMap.postcompCLM_apply,
      Complex.reCLM_apply, sum_apply, smul_apply, smul_eq_mul]
  rw [he]
  exact (Complex.continuous_re.comp h).measurable

/-- The velocity (L^2) profile of the reconstructed real test at
each derivative has the weighted energy norm of that phase Sobolev field component. -/
theorem PhaseSobolev.memLp_finiteSchwartz_weighted_two_profile {k : ℝ} {m₀ : ℝ≥0}
    (u : PhaseSobolev 0 m₀ k) (hu : u.IsReal) (a : SpatialDerivative)
    (D : Finset (Fin 3 → ℤ)) {P : (Fin 3 → ℤ) → 𝓢(V, ℂ)}
    (hP : HasSchwartzTopCoeffs u P) (hD : ∀ n ∉ D, P n = 0) :
    let f (x : Position) := (finiteSchwartzField D (fun n => a.symbol n • P n) x)
      |>.postcompCLM Complex.reCLM
    let p (x : Position) := n[derivativeWeight m₀ k a,2,f x]
    MemLp p 2 volume ∧ (eLpNorm p 2 volume).toReal = ‖u.derivative a‖ := by
  intro f p
  have he : (fun x => ‖u.derivative a x‖) =ᵐ[volume] p := by
    filter_upwards [u.ae_derivative_finiteSchwartzField a D hP hD,
      u.ae_real_finiteSchwartzField hu a D hP hD] with x hx hreal
    have hf : (f x).postcompCLM Complex.ofRealCLM =
        finiteSchwartzField D (fun n => a.symbol n • P n) x := by
      ext v
      apply Complex.ext
      · simp [f, SchwartzMap.postcompCLM_apply]
      · simpa [f, SchwartzMap.postcompCLM_apply] using (hreal v).symm
    rw [hx, ← hf]
    exact norm_ofRealSchwartz_zero (derivativeWeight m₀ k a) (f x)
  refine ⟨(Lp.memLp (u.derivative a)).norm.ae_eq he, ?_⟩
  rw [← eLpNorm_congr_ae he, eLpNorm_norm, ← Lp.norm_def]

/-- The velocity Sobolev term in the smooth diagonal estimate is the
corresponding component of the fractional phase-space dissipation. -/
theorem PhaseSobolev.ae_weightedSchwartz_dissipation_norm_eq {s γ k : ℝ} {m₀ : ℝ≥0}
    (U : PhaseSobolev s m₀ (k + γ / 2)) (hU : U.IsReal) (a : SpatialDerivative)
    (D : Finset (Fin 3 → ℤ)) {P : (Fin 3 → ℤ) → 𝓢(V, ℂ)}
    (hP : HasSchwartzTopCoeffs U P) (hD : ∀ n ∉ D, P n = 0) :
    let f (x : Position) := (finiteSchwartzField D (fun n => a.symbol n • P n) x)
      |>.postcompCLM Complex.reCLM
    (fun x : Position => ‖(WeightedBesselPotentialSpace.ofSchwartz
      ((weightedSchwartzCLM (derivativeWeight m₀ k a) (f x)).postcompCLM Complex.ofRealCLM) :
        H s (γ / 2) 2)‖) =ᵐ[volume] fun x => ‖U.derivative a x‖ := by
  intro f
  filter_upwards [U.ae_derivative_finiteSchwartzField a D hP hD,
    U.ae_real_finiteSchwartzField hU a D hP hD] with x hx hry
  have he : (f x).postcompCLM Complex.ofRealCLM =
      finiteSchwartzField D (fun n => a.symbol n • P n) x := by
    ext v
    apply Complex.ext
    · simp [f, SchwartzMap.postcompCLM_apply]
    · simpa [f, SchwartzMap.postcompCLM_apply] using (hry v).symm
  rw [norm_weightedSchwartz_shift, WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ,
    he, show derivativeWeight m₀ k a + γ / 2 = derivativeWeight m₀ (k + γ / 2) a by
      unfold derivativeWeight
      ring, ← hx]

/-- The velocity Sobolev term in the smooth diagonal estimate is the
corresponding component of the fractional phase-space dissipation. -/
theorem PhaseSobolev.integral_weightedSchwartz_dissipation_eq {s γ k : ℝ} {m₀ : ℝ≥0}
    (U : PhaseSobolev s m₀ (k + γ / 2)) (hU : U.IsReal) (a : SpatialDerivative)
    (D : Finset (Fin 3 → ℤ)) {P : (Fin 3 → ℤ) → 𝓢(V, ℂ)}
    (hP : HasSchwartzTopCoeffs U P) (hD : ∀ n ∉ D, P n = 0) :
    let f (x : Position) := (finiteSchwartzField D (fun n => a.symbol n • P n) x)
      |>.postcompCLM Complex.reCLM
    (∫ x : Position, ‖(WeightedBesselPotentialSpace.ofSchwartz
      ((weightedSchwartzCLM (derivativeWeight m₀ k a) (f x)).postcompCLM Complex.ofRealCLM) :
        H s (γ / 2) 2)‖ ^ 2) = ‖U.derivative a‖ ^ 2 := by
  intro f
  rw [Lp.norm_def, ← L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two
    (Lp.memLp (U.derivative a))]
  exact integral_congr_ae ((U.ae_weightedSchwartz_dissipation_norm_eq hU a D hP hD).mono
    fun x hx => congrArg (· ^ (2 : ℕ)) hx)

end KineticTheory.Boltzmann.AMSY
