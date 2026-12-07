import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointCommutator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.TorusProduct
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.ContinuousCoercivity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.Transport
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.FrozenCollisionTest

/-! # Identifying continuous collision forms on the smooth adjoint tests -/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "Jᵣ" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

/-- If `0 ≤ s`, then `WeightedBesselPotentialSpace.inclusion ℂ hs
(WeightedBesselPotentialSpace.ofSchwartz g : H s w 2)` equals
`WeightedBesselPotentialSpace.ofSchwartz g`. -/
private theorem inclusion_schwartz {s w : ℝ} (hs : 0 ≤ s) (g : 𝓢(V, ℂ)) :
    WeightedBesselPotentialSpace.inclusion ℂ hs
      (WeightedBesselPotentialSpace.ofSchwartz g : H s w 2) =
      WeightedBesselPotentialSpace.ofSchwartz g := by
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [WeightedBesselPotentialSpace.toDistribution_inclusion,
    WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
    WeightedBesselPotentialSpace.toDistribution_ofSchwartz]

/-- For smooth second and test arguments, a collision form agreeing with
the weak pairing on Schwartz inputs also agrees on rough real backgrounds.
The identification uses continuity in the background at a fixed test. -/
theorem continuousForm_eq_weakCollision_on_adjoint_tests {K : CollisionKernel 3}
    {s γ σ w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hσ : 0 ≤ σ) (hw : 9 / 2 < w) (f : S) (φ : 𝓢(V, ℂ))
    (R : H σ w 2 →L[ℝ] ℂ)
    (hR : ∀ g : S, R ((Jᵣ σ w g : Hᵣ σ w) : H σ w 2) = weakCollision K g f φ)
    (g : Hᵣ σ w) :
    let G (v : V) :=
      (velocityRepresentative (WeightedBesselPotentialSpace.inclusion ℂ hσ (g : H σ w 2)) v).re
    R (g : H σ w 2) = weakCollision K G f φ := by
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment w hw
  obtain ⟨B, hB⟩ := exists_bilinear_weakCollision_fixed_test hK hk hs hγ hγ₁ hkin φ
  let I : H σ w 2 →L[ℂ] H 0 w 2 := WeightedBesselPotentialSpace.inclusion ℂ hσ
  let M := (memLp_moment_schwartz f).toLp _
  let T (u : Hᵣ σ w) := B (J (I u)) M
  have hc : Continuous T := (B.flip M).continuous.comp
    (J.continuous.comp (I.continuous.comp continuous_subtype_val))
  have hcore (u : S) : T (Jᵣ σ w u) = weakCollision K u f φ := by
    have hEq := hJ (I (Jᵣ σ w u))
    change (J (I (Jᵣ σ w u)) : V → ℝ) =ᵐ[volume] _ at hEq
    have hu := velocityRepresentative_ofSchwartz (w := w) (u.postcompCLM Complex.ofRealCLM)
    have hI : I (Jᵣ σ w u) =
        WeightedBesselPotentialSpace.ofSchwartz (u.postcompCLM Complex.ofRealCLM) :=
      inclusion_schwartz hσ (u.postcompCLM Complex.ofRealCLM)
    rw [hI] at hEq
    have he : J (I (Jᵣ σ w u)) = (memLp_moment_schwartz u).toLp _ := by
      apply Lp.ext
      filter_upwards [hEq, hu, (memLp_moment_schwartz u).coeFn_toLp] with v hv h₁ h₂
      rw [hI, hv, h₁, h₂]
      rfl
    change B (J (I (Jᵣ σ w u))) M = _
    rw [he]
    exact hB (memLp_moment_schwartz u) (memLp_moment_schwartz f)
  have hT : R (g : H σ w 2) = T g :=
    (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ (E := V) σ w).induction_on g
      (isClosed_eq (R.continuous.comp continuous_subtype_val) hc)
      (fun u => (hR u).trans (hcore u).symm)
  intro G
  rw [hT]
  have hG : MemLp (fun v => bracket v ^ (3 : ℕ) * G v) 1 volume :=
    (Lp.memLp (J (I g))).ae_eq (hJ (I g))
  have he : hG.toLp _ = J (I g) := Lp.ext (hG.coeFn_toLp.trans (hJ (I g)).symm)
  change B (J (I g)) M = _
  rw [← he]
  exact hB hG (memLp_moment_schwartz f)

/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM

/-- The weighted Lebesgue seminorm `ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f
v) p volume)`. -/
local notation "N[" w "," p "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume)

/-- Complex Schwartz functions on `V`. -/
local notation "Sℂ" => 𝓢(V, ℂ)
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)

/-- A finite spatial Fourier sum with Schwartz velocity coefficients. -/
def finiteSchwartzField (A : Finset Λ) (F : Λ → Sℂ) (x : Position) : Sℂ :=
  ∑ n ∈ A, UnitAddTorus.mFourier n x • F n

/-- On finite Schwartz Fourier sums the weighted collision test expands as a sum of the velocity
pairings times the corresponding torus characters. -/
private theorem weightedCollisionFourierTest_finiteSchwartzField {K : CollisionKernel 3}
    {s γ w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (A B D : Finset Λ) (F G P : Λ → Sℂ) (x : Position) :
    weightedCollisionFourierTest K w (finiteSchwartzField A F x)
      (finiteSchwartzField B G x) (finiteSchwartzField D P x) =
      ∑ n ∈ A, ∑ m ∈ B, ∑ j ∈ D, (UnitAddTorus.mFourier n x * UnitAddTorus.mFourier m x *
        UnitAddTorus.mFourier (-j) x) * weightedCollisionFourierTest K w (F n) (G m) (P j) := by
  obtain ⟨Q, hQ⟩ := exists_weightedCollisionFourierTest_trilinear hK hfwd hs₀ hs hγ hw hkin
  rw [← hQ]
  unfold finiteSchwartzField
  rw [map_sum Q, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_sum (Q (UnitAddTorus.mFourier n x • F n)), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hQ, weightedCollisionFourierTest_smul hK hfwd hs₀ hs hγ hw hkin,
    ← UnitAddTorus.mFourier_neg]

/-- The spatial integral of the collision term on smooth Fourier sums is
the Fourier pairing used in the spatial Leibniz commutator. -/
theorem integral_weightedCollisionFourierTest_finiteSchwartzField {K : CollisionKernel 3}
    {s γ w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (A B D : Finset Λ) (F G P : Λ → Sℂ) :
    (∫ x : Position, weightedCollisionFourierTest K w (finiteSchwartzField A F x)
      (finiteSchwartzField B G x) (finiteSchwartzField D P x)) =
      ∑ n ∈ A, ∑ m ∈ B with n + m ∈ D,
        weightedCollisionFourierTest K w (F n) (G m) (P (n + m)) := by
  classical
  simp_rw [weightedCollisionFourierTest_finiteSchwartzField hK hfwd hs₀ hs hγ hw hkin]
  exact integral_finset_sum_mFourier_triple A B D
    (fun n m j => weightedCollisionFourierTest K w (F n) (G m) (P j))

/-- If `∀ v, (f v).im = 0`, then `cS (f.postcompCLM Complex.reCLM)` equals `f`. -/
private theorem ofReal_postcomp_re_of_real (f : Sℂ) (hf : ∀ v, (f v).im = 0) :
    cS (f.postcompCLM Complex.reCLM) = f := by
  ext v
  exact Complex.ext rfl (hf v).symm

/-- For real smooth fields the Fourier triple pairing evaluates the actual
collision term integrated over space against the squared velocity weight. -/
theorem integral_weakCollision_finiteSchwartzField {K : CollisionKernel 3}
    {s γ w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (A B D : Finset Λ) (F G P : Λ → Sℂ)
    (hF : ∀ x v, (finiteSchwartzField A F x v).im = 0)
    (hG : ∀ x v, (finiteSchwartzField B G x v).im = 0)
    (hH : ∀ x v, (finiteSchwartzField D P x v).im = 0) :
    let R (L : Finset Λ) (U : Λ → Sℂ) (x : Position) :=
      (finiteSchwartzField L U x).postcompCLM Complex.reCLM
    (∫ x : Position, weakCollision K (R A F x) (R B G x)
      (cS (weightedSchwartzCLM w (weightedSchwartzCLM w (R D P x))))) =
      ∑ n ∈ A, ∑ m ∈ B with n + m ∈ D,
        weightedCollisionFourierTest K w (F n) (G m) (P (n + m)) := by
  classical
  intro R
  refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans
    (integral_weightedCollisionFourierTest_finiteSchwartzField hK hfwd hs₀ hs hγ hw hkin A B D
      F G P)
  have heF : cS (R A F x) = finiteSchwartzField A F x :=
    ofReal_postcomp_re_of_real _ (hF x)
  have heG : cS (R B G x) = finiteSchwartzField B G x :=
    ofReal_postcomp_re_of_real _ (hG x)
  have heH : cS (R D P x) = finiteSchwartzField D P x :=
    ofReal_postcomp_re_of_real _ (hH x)
  rw [← heF, ← heG, ← heH, weightedCollisionFourierTest_ofReal hK hfwd hs₀ hs hγ hw hkin]

/-- `(WeightedBesselPotentialSpace.ofSchwartz (c • f) : H s w 2)` equals `c •
WeightedBesselPotentialSpace.ofSchwartz f`. -/
private theorem ofSchwartz_smul_complex {s w : ℝ} (c : ℂ) (f : Sℂ) :
    (WeightedBesselPotentialSpace.ofSchwartz (c • f) : H s w 2) =
      c • WeightedBesselPotentialSpace.ofSchwartz f := by
  apply WeightedBesselPotentialSpace.toDistribution_injective
  simp only [WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
    WeightedBesselPotentialSpace.toDistribution_smul]
  exact map_smul (SchwartzMap.toTemperedDistributionCLM V ℂ) c f

/-- With the second and test slots smooth, the continuous collision pairing
is complex linear in the frozen background. This permits Fourier testing
of a rough background against the finite smooth test core. -/
theorem exists_complexLinear_adjoint_collision_firstSlot {K : CollisionKernel 3}
    {s γ σ d w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (f h : Sℂ)
    (R : H σ d 2 →L[ℝ] ℂ)
    (hR : ∀ F : Sℂ, R (WeightedBesselPotentialSpace.ofSchwartz F) =
      weightedCollisionFourierTest K w F f h) :
    ∃ A : H σ d 2 →L[ℂ] ℂ, ∀ u, A u = R u := by
  refine ⟨{ toFun := R, map_add' := R.map_add, map_smul' := ?_, cont := R.continuous },
    fun _ => rfl⟩
  intro c u
  change R (c • u) = c • R u
  have hc : IsClosed {u : H σ d 2 | R (c • u) = c • R u} :=
    isClosed_eq (R.continuous.comp ((continuous_const (y := c)).smul continuous_id))
      (by simpa only [smul_eq_mul] using R.continuous.const_mul c)
  have hDense : DenseRange (WeightedBesselPotentialSpace.ofSchwartz : Sℂ → H σ d 2) :=
    WeightedBesselPotentialSpace.denseRange_ofSchwartz (by norm_num : (2 : ENNReal) ≠ ⊤)
  refine hDense.induction_on u hc (fun F => ?_)
  change R (c • WeightedBesselPotentialSpace.ofSchwartz F) =
    c • R (WeightedBesselPotentialSpace.ofSchwartz F)
  rw [← ofSchwartz_smul_complex, hR, hR]
  simpa only [one_smul, mul_one, map_one, smul_eq_mul] using
    weightedCollisionFourierTest_smul hK hfwd hs₀ hs hγ hw hkin c 1 1 F f h

/-- The Fourier coefficient in the frozen slot can be taken before
applying the collision pairing against the fixed smooth inputs. -/
theorem fourierCoeff_adjoint_collision_firstSlot {K : CollisionKernel 3}
    {s γ σ d w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (f h : Sℂ)
    (R : H σ d 2 →L[ℝ] ℂ)
    (hR : ∀ F : Sℂ, R (WeightedBesselPotentialSpace.ofSchwartz F) =
      weightedCollisionFourierTest K w F f h)
    (F : PhaseL2 σ d) (n : Λ) :
    (∫ x : Position, UnitAddTorus.mFourier (-n) x * R (F x)) =
      R (phaseFourierCoeff σ d n F) := by
  obtain ⟨A, hA⟩ :=
    exists_complexLinear_adjoint_collision_firstSlot hK hfwd hs₀ hs hγ hw hkin f h R hR
  let χ := UnitAddTorus.mFourier (-n)
  have hF : Integrable (F : Position → H σ d 2) :=
    (Lp.memLp F).integrable (by norm_num)
  have hi : Integrable (fun x : Position => χ x • F x) := by
    refine hF.norm.mono' (χ.continuous.aestronglyMeasurable.smul hF.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((χ.norm_coe_le_norm x).trans UnitAddTorus.mFourier_norm.le)
  rw [phaseFourierCoeff_eq]
  unfold UnitAddTorus.mFourierCoeff
  simp_rw [← hA]
  change (∫ x, χ x * A (F x)) = A (∫ x, χ x • F x)
  rw [← A.integral_comp_comm hi]
  simp only [map_smul, smul_eq_mul]

/-- The adjoint collision pairing transfers the indicated Fourier shift between Schwartz slots. -/
theorem adjoint_collision_shift_smooth_slots {K : CollisionKernel 3}
    {s γ σ τ d e f₀ w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (Q : H σ d 2 →L[ℝ] H τ e 2 →L[ℝ] H τ f₀ 2 →L[ℝ] ℂ)
    (hQ : ∀ F f h : Sℂ, Q (WeightedBesselPotentialSpace.ofSchwartz F)
      (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w F f h)
    (f h : Sℂ) (a b : ℂ) (u : H σ d 2) :
    Q u (WeightedBesselPotentialSpace.ofSchwartz (a • f))
      (WeightedBesselPotentialSpace.ofSchwartz (b • h)) =
    (a * (starRingEnd ℂ) b) *
      Q u (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz h) := by
  let R₁ := ((Q.flip (WeightedBesselPotentialSpace.ofSchwartz (a • f))).flip
    (WeightedBesselPotentialSpace.ofSchwartz (b • h)))
  let R₂ := ((Q.flip (WeightedBesselPotentialSpace.ofSchwartz f)).flip
    (WeightedBesselPotentialSpace.ofSchwartz h))
  change R₁ u = (a * (starRingEnd ℂ) b) * R₂ u
  have hDense : DenseRange (WeightedBesselPotentialSpace.ofSchwartz : Sℂ → H σ d 2) :=
    WeightedBesselPotentialSpace.denseRange_ofSchwartz (by norm_num : (2 : ENNReal) ≠ ⊤)
  refine hDense.induction_on u
    (isClosed_eq R₁.continuous (R₂.continuous.const_mul (a * (starRingEnd ℂ) b))) (fun F => ?_)
  change Q _ _ _ = (a * (starRingEnd ℂ) b) * Q _ _ _
  rw [hQ, hQ]
  simpa only [one_smul, one_mul] using
    weightedCollisionFourierTest_smul hK hfwd hs₀ hs hγ hw hkin 1 a b F f h

/-- Two smooth adjoint modes select one coefficient of the rough frozen
background in the integrated collision pairing. -/
theorem integral_adjoint_collision_mode_pair {K : CollisionKernel 3}
    {s γ σ τ d e f₀ w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (Q : H σ d 2 →L[ℝ] H τ e 2 →L[ℝ] H τ f₀ 2 →L[ℝ] ℂ)
    (hQ : ∀ F f h : Sℂ, Q (WeightedBesselPotentialSpace.ofSchwartz F)
      (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w F f h)
    (F : PhaseL2 σ d) (f h : Sℂ) (n m : Λ) :
    let T (x : Position) := Q (F x)
      (WeightedBesselPotentialSpace.ofSchwartz (UnitAddTorus.mFourier n x • f))
      (WeightedBesselPotentialSpace.ofSchwartz (UnitAddTorus.mFourier m x • h))
    Integrable T ∧ (∫ x, T x) =
      Q (phaseFourierCoeff σ d (m - n) F)
        (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz h) := by
  intro T
  let R := (Q.flip (WeightedBesselPotentialSpace.ofSchwartz f)).flip
    (WeightedBesselPotentialSpace.ofSchwartz h)
  have hR (u : Sℂ) : R (WeightedBesselPotentialSpace.ofSchwartz u) =
      weightedCollisionFourierTest K w u f h := hQ u f h
  let χ := UnitAddTorus.mFourier (-(m - n))
  have he (x : Position) : T x = χ x * R (F x) := by
    change Q (F x) (WeightedBesselPotentialSpace.ofSchwartz (UnitAddTorus.mFourier n x • f))
      (WeightedBesselPotentialSpace.ofSchwartz (UnitAddTorus.mFourier m x • h)) = _
    rw [adjoint_collision_shift_smooth_slots hK hfwd hs₀ hs hγ hw hkin Q hQ,
      ← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add,
      show n + -m = -(m - n) by abel]
    rfl
  have hi := R.integrable_comp ((Lp.memLp F).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hi' := hi.bdd_mul χ.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => (χ.norm_coe_le_norm x).trans UnitAddTorus.mFourier_norm.le)
  refine ⟨hi'.congr (ae_of_all _ fun x => (he x).symm), ?_⟩
  simp_rw [he]
  exact fourierCoeff_adjoint_collision_firstSlot hK hfwd hs₀ hs hγ hw hkin f h R hR F (m - n)

/-- `(WeightedBesselPotentialSpace.ofSchwartz (∑ n ∈ A, f n) : H s w 2)` expands as the sum `∑ n ∈
A, WeightedBesselPotentialSpace.ofSchwartz (f n)`. -/
private theorem ofSchwartz_finset_sum {s w : ℝ} {ι : Type*} (A : Finset ι) (f : ι → Sℂ) :
    (WeightedBesselPotentialSpace.ofSchwartz (∑ n ∈ A, f n) : H s w 2) =
      ∑ n ∈ A, WeightedBesselPotentialSpace.ofSchwartz (f n) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply WeightedBesselPotentialSpace.toDistribution_injective
    rw [WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
      WeightedBesselPotentialSpace.toDistribution_zero, map_zero]
  | insert n A hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn, ← ih]
    apply WeightedBesselPotentialSpace.toDistribution_injective
    simp only [WeightedBesselPotentialSpace.toDistribution_add,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz, map_add]

/-- With the last two slots finite and smooth, the integrated collision
form is a finite pairing of actual Fourier coefficients of the rough
background. -/
theorem integrable_and_integral_adjoint_collision_finite_tests {K : CollisionKernel 3}
    {s γ σ τ d e f₀ w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (Q : H σ d 2 →L[ℝ] H τ e 2 →L[ℝ] H τ f₀ 2 →L[ℝ] ℂ)
    (hQ : ∀ F f h : Sℂ, Q (WeightedBesselPotentialSpace.ofSchwartz F)
      (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w F f h)
    (F : PhaseL2 σ d) (B D : Finset Λ) (f h : Λ → Sℂ) :
    Integrable (fun x : Position => Q (F x)
      (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField B f x))
      (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D h x))) ∧
    (∫ x : Position, Q (F x) (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField B f x))
        (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D h x))) =
      ∑ n ∈ B, ∑ m ∈ D, Q (phaseFourierCoeff σ d (m - n) F)
        (WeightedBesselPotentialSpace.ofSchwartz (f n))
        (WeightedBesselPotentialSpace.ofSchwartz (h m)) := by
  let I (n m : Λ) (x : Position) := Q (F x)
    (WeightedBesselPotentialSpace.ofSchwartz (UnitAddTorus.mFourier n x • f n))
    (WeightedBesselPotentialSpace.ofSchwartz (UnitAddTorus.mFourier m x • h m))
  have hI (n m : Λ) :=
    integral_adjoint_collision_mode_pair hK hfwd hs₀ hs hγ hw hkin Q hQ F (f n) (h m) n m
  have he (x : Position) :
      Q (F x) (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField B f x))
        (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D h x)) =
        ∑ n ∈ B, ∑ m ∈ D, I n m x := by
    simp only [finiteSchwartzField, ofSchwartz_finset_sum]
    rw [map_sum (Q (F x)), sum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_sum]
  refine ⟨?_, ?_⟩
  · simp_rw [he]
    exact integrable_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => (hI n m).1
  · simp_rw [he]
    rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => (hI n m).1]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_finsetSum _ fun m _ => (hI n m).1]
    exact Finset.sum_congr rfl fun m _ => (hI n m).2

/-- With the last two slots finite and smooth, the integrated collision
form is a finite pairing of actual Fourier coefficients of the rough
background. -/
theorem integral_adjoint_collision_finite_tests {K : CollisionKernel 3}
    {s γ σ τ d e f₀ w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (Q : H σ d 2 →L[ℝ] H τ e 2 →L[ℝ] H τ f₀ 2 →L[ℝ] ℂ)
    (hQ : ∀ F f h : Sℂ, Q (WeightedBesselPotentialSpace.ofSchwartz F)
      (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w F f h)
    (F : PhaseL2 σ d) (B D : Finset Λ) (f h : Λ → Sℂ) :
    (∫ x : Position, Q (F x) (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField B f x))
        (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D h x))) =
      ∑ n ∈ B, ∑ m ∈ D, Q (phaseFourierCoeff σ d (m - n) F)
        (WeightedBesselPotentialSpace.ofSchwartz (f n))
        (WeightedBesselPotentialSpace.ofSchwartz (h m)) :=
  (integrable_and_integral_adjoint_collision_finite_tests hK hfwd hs₀ hs hγ hw hkin Q hQ
    F B D f h).2

/-- Diagonal Fourier pairing for a spatially constant collision background. -/
theorem integral_adjoint_collision_const {K : CollisionKernel 3}
    {s γ σ d e w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (Q : H σ d 2 →L[ℝ] H σ e 2 →L[ℝ] H σ d 2 →L[ℝ] ℂ)
    (hQ : ∀ F f h : Sℂ, Q (WeightedBesselPotentialSpace.ofSchwartz F)
      (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w F f h)
    (F : Sℂ) (D : Finset Λ) (f h : Λ → Sℂ) :
    (∫ x : Position, Q (WeightedBesselPotentialSpace.ofSchwartz F)
        (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D f x))
        (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D h x))) =
      ∑ n ∈ D, Q (WeightedBesselPotentialSpace.ofSchwartz F)
        (WeightedBesselPotentialSpace.ofSchwartz (f n))
        (WeightedBesselPotentialSpace.ofSchwartz (h n)) := by
  classical
  have hF (x : Position) : finiteSchwartzField ({0} : Finset Λ) (fun _ => F) x = F := by
    simp [finiteSchwartzField, UnitAddTorus.mFourier_zero]
  simp_rw [hQ]
  simpa only [hF, Finset.sum_singleton, zero_add, Finset.filter_mem_eq_inter, Finset.inter_self]
    using integral_weightedCollisionFourierTest_finiteSchwartzField hK hfwd hs₀ hs hγ hw hkin
      ({0} : Finset Λ) D D (fun _ => F) f h

/-- A spatially constant Maxwellian contributes to the diagonal part
of the weighted adjoint collision. Its derivative commutator vanishes. -/
theorem integral_adjoint_collision_const_commutator_eq_zero {K : CollisionKernel 3}
    {s γ σ d e w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (Q : H σ d 2 →L[ℝ] H σ e 2 →L[ℝ] H σ d 2 →L[ℝ] ℂ)
    (hQ : ∀ F f h : Sℂ, Q (WeightedBesselPotentialSpace.ofSchwartz F)
      (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w F f h)
    (F : Sℂ) (a : SpatialDerivative) (D : Finset Λ) (P : Λ → Sℂ) :
    let L (f h : Λ → Sℂ) :=
      ∫ x : Position, Q (WeightedBesselPotentialSpace.ofSchwartz F)
        (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D f x))
        (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D h x))
    L P (fun n => ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • P n) =
      L (fun n => a.symbol n • P n) (fun n => a.symbol n • P n) := by
  intro L
  dsimp only [L]
  rw [integral_adjoint_collision_const hK hfwd hs₀ hs hγ hw hkin Q hQ,
    integral_adjoint_collision_const hK hfwd hs₀ hs hγ hw hkin Q hQ]
  apply Finset.sum_congr rfl
  intro n _
  have hsmooth := adjoint_collision_shift_smooth_slots hK hfwd hs₀ hs hγ hw hkin Q hQ
  rw [← one_smul ℂ (P n), hsmooth, hsmooth]
  simp only [one_mul, Complex.conj_ofReal, one_smul]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]

/-- Adding a spatially constant background changes only the diagonal
part of the finite weighted adjoint pairing. -/
theorem integral_adjoint_collision_commutator_add_const {K : CollisionKernel 3}
    {s γ σ d e w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (Q : H σ d 2 →L[ℝ] H σ e 2 →L[ℝ] H σ d 2 →L[ℝ] ℂ)
    (hQ : ∀ F f h : Sℂ, Q (WeightedBesselPotentialSpace.ofSchwartz F)
      (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w F f h)
    (F : PhaseL2 σ d) (μ : Sℂ) (a : SpatialDerivative) (D : Finset Λ) (P : Λ → Sℂ) :
    let M : H σ d 2 := WeightedBesselPotentialSpace.ofSchwartz μ
    let L (G : Position → H σ d 2) (f h : Λ → Sℂ) :=
      ∫ x : Position, Q (G x) (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D f x))
        (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D h x))
    let p (n : Λ) := a.symbol n • P n
    let q (n : Λ) := ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • P n
    L (fun x => F x + M) P q - L (fun x => F x + M) p p = L F P q - L F p p := by
  intro M L p q
  let M₀ : PhaseL2 σ d := (memLp_const (μ := (volume : Measure Position)) (p := 2) M).toLp _
  have hM : (⇑M₀) =ᵐ[volume] fun _ : Position => M := (memLp_const M).coeFn_toLp
  have hadd (f h : Λ → Sℂ) :
      L (fun x => F x + M) f h = L F f h + L (fun _ => M) f h := by
    let A (G : Position → H σ d 2) (x : Position) :=
      Q (G x) (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D f x))
        (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D h x))
    have hI (G : PhaseL2 σ d) : Integrable (A G) :=
      (integrable_and_integral_adjoint_collision_finite_tests hK hfwd hs₀ hs hγ hw hkin Q hQ
        G D D f h).1
    have hE : A M₀ =ᵐ[volume] A (fun _ => M) :=
      hM.mono fun x hx => by dsimp only [A]; rw [hx]
    have he (x : Position) : A (fun y => F y + M) x = A F x + A (fun _ => M) x := by
      simp only [A, map_add, add_apply]
    change (∫ x, A (fun y => F y + M) x) = _
    simp_rw [he]
    exact integral_add (hI F) ((hI M₀).congr hE)
  have hc : L (fun _ => M) P q = L (fun _ => M) p p :=
    integral_adjoint_collision_const_commutator_eq_zero hK hfwd hs₀ hs hγ hw hkin Q hQ μ a D P
  rw [hadd, hadd, hc]
  ring

/-- The second-order spatial Leibniz split at fixed test frequencies.
The frozen coefficient is allowed to be in the weighted Sobolev space. -/
theorem adjoint_collision_mode_pair_leibniz {K : CollisionKernel 3}
    {s γ σ d e w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (Q : H σ d 2 →L[ℝ] H σ e 2 →L[ℝ] H σ d 2 →L[ℝ] ℂ)
    (hQ : ∀ F f h : Sℂ, Q (WeightedBesselPotentialSpace.ofSchwartz F)
      (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w F f h)
    (ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}) (u : H σ d 2) (f h : Sℂ) (p n : Λ) :
    let a : SpatialDerivative := some (.inr ij)
    let i : SpatialDerivative := some (.inl ij.val.1)
    let j : SpatialDerivative := some (.inl ij.val.2)
    let L (b : ℂ) (c : ℂ) (g : Sℂ) := Q (b • u) (WeightedBesselPotentialSpace.ofSchwartz (c • f))
      (WeightedBesselPotentialSpace.ofSchwartz g)
    (‖a.symbol (p + n)‖ ^ 2 : ℝ) * Q u (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz h) =
      L 1 (a.symbol n) (a.symbol (p + n) • h) +
      L (a.symbol p) 1 (a.symbol (p + n) • h) +
      L (i.symbol p) (j.symbol n) (a.symbol (p + n) • h) +
      L (j.symbol p) (i.symbol n) (a.symbol (p + n) • h) := by
  intro a i j L
  let R := (Q.flip (WeightedBesselPotentialSpace.ofSchwartz f)).flip
    (WeightedBesselPotentialSpace.ofSchwartz h)
  have hR (F : Sℂ) : R (WeightedBesselPotentialSpace.ofSchwartz F) =
      weightedCollisionFourierTest K w F f h := hQ F f h
  obtain ⟨W, hW⟩ :=
    exists_complexLinear_adjoint_collision_firstSlot hK hfwd hs₀ hs hγ hw hkin f h R hR
  have he (b c z : ℂ) : L b c (z • h) = (c * (starRingEnd ℂ) z) * (b * R u) := by
    dsimp only [L]
    rw [adjoint_collision_shift_smooth_slots hK hfwd hs₀ hs hγ hw hkin Q hQ]
    change _ * R (b • u) = _
    rw [← hW, W.map_smul, smul_eq_mul, hW]
  simp only [he]
  change _ * R u = _
  have ha : a.symbol (p + n) = a.symbol n + a.symbol p + i.symbol p * j.symbol n +
      j.symbol p * i.symbol n := by
    have h := spatial_second_symbol_commutator ij p n
    linear_combination h
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  calc
    a.symbol (p + n) * (starRingEnd ℂ) (a.symbol (p + n)) * R u =
        (a.symbol n + a.symbol p + i.symbol p * j.symbol n + j.symbol p * i.symbol n) *
          (starRingEnd ℂ) (a.symbol (p + n)) * R u := by nth_rw 1 [ha]
    _ = _ := by ring

/-- `(⇑(∑ n ∈ D, UnitAddTorus.mFourierModeLp n (u n))) =ᵐ[volume] fun x : Position => ∑ n` belongs
to `D, UnitAddTorus.mFourier n x • u n`. -/
private theorem coeFn_sum_mFourierModeLp {s w : ℝ} (D : Finset Λ) (u : Λ → H s w 2) :
    (⇑(∑ n ∈ D, UnitAddTorus.mFourierModeLp n (u n))) =ᵐ[volume]
      fun x : Position => ∑ n ∈ D, UnitAddTorus.mFourier n x • u n := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | insert n D hn ih =>
    rw [Finset.sum_insert hn]
    let L := ContinuousLinearMap.toSpanSingleton ℂ (u n)
    have hi : (⇑(UnitAddTorus.mFourierModeLp n (u n))) =ᵐ[volume]
        fun x : Position => UnitAddTorus.mFourier n x • u n := by
      rw [UnitAddTorus.mFourierModeLp_apply]
      filter_upwards [L.coeFn_compLp (UnitAddTorus.mFourierLp 2 n),
        UnitAddTorus.coeFn_mFourierLp 2 n] with x hx hx'
      change (L.compLp (UnitAddTorus.mFourierLp 2 n)) x =
        UnitAddTorus.mFourier n x • u n
      rw [hx, hx']
      rfl
    filter_upwards [Lp.coeFn_add (UnitAddTorus.mFourierModeLp n (u n))
      (∑ j ∈ D, UnitAddTorus.mFourierModeLp j (u j)), hi, ih] with x hx hn' hD
    rw [hx, Pi.add_apply, hn', hD, Finset.sum_insert hn]

/-- A jet component with Schwartz coefficients supported in the test
frequencies is represented by the corresponding smooth velocity field. -/
theorem WeightedJet.ae_component_finiteSchwartzField {s k : ℝ} {m₀ : ℝ≥0}
    (f : WeightedJet s m₀ k) (a : SpatialDerivative) (D : Finset Λ) {P : Λ → Sℂ}
    (hP : HasSchwartzTopCoeffs f P) (hD : ∀ n ∉ D, P n = 0) :
    (⇑(f.component a)) =ᵐ[volume]
      fun x : Position => WeightedBesselPotentialSpace.ofSchwartz
        (finiteSchwartzField D (fun n => a.symbol n • P n) x) := by
  have hc (n : Λ) : phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.component a) =
      WeightedBesselPotentialSpace.ofSchwartz (a.symbol n • P n) := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    rw [f.toDistribution_phaseFourierCoeff_component, hP n,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz, map_smul]
  have hz (n : Λ) (hn : n ∉ D) :
      phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.component a) = 0 := by
    rw [hc, hD n hn, smul_zero]
    apply WeightedBesselPotentialSpace.toDistribution_injective
    rw [WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
      WeightedBesselPotentialSpace.toDistribution_zero, map_zero]
  rw [f.component_eq_sum_spatialMode a D hz]
  change (⇑(∑ n ∈ D, UnitAddTorus.mFourierModeLp n
    (phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.component a)))) =ᵐ[volume] _
  simp_rw [hc]
  refine (coeFn_sum_mFourierModeLp D _).trans (ae_of_all _ fun x => ?_)
  change (∑ n ∈ D, UnitAddTorus.mFourier n x •
    (WeightedBesselPotentialSpace.ofSchwartz (a.symbol n • P n) :
      H s (derivativeWeight m₀ k a) 2)) = WeightedBesselPotentialSpace.ofSchwartz
        (∑ n ∈ D, UnitAddTorus.mFourier n x • (a.symbol n • P n))
  rw [ofSchwartz_finset_sum]
  exact Finset.sum_congr rfl fun n _ => (ofSchwartz_smul_complex _ _).symm

/-- The reconstructed smooth velocity field of a real jet is real-valued. -/
theorem WeightedJet.ae_real_finiteSchwartzField {s k : ℝ} {m₀ : ℝ≥0}
    (f : WeightedJet s m₀ k) (hf : f.IsReal) (a : SpatialDerivative)
    (D : Finset Λ) {P : Λ → Sℂ}
    (hP : HasSchwartzTopCoeffs f P) (hD : ∀ n ∉ D, P n = 0) :
    ∀ᵐ x : Position ∂volume, ∀ v,
      (finiteSchwartzField D (fun n => a.symbol n • P n) x v).im = 0 := by
  filter_upwards [hf a, f.ae_component_finiteSchwartzField a D hP hD] with x hx h
  let u := finiteSchwartzField D (fun n => a.symbol n • P n) x
  have hu := (TemperedDistribution.isReal_toTemperedDistribution_iff u.hasTemperateGrowth)
  apply hu.mp
  change ((u : 𝓢'(V, ℂ))).IsReal
  rw [← WeightedBesselPotentialSpace.toDistribution_ofSchwartz (m := s)
    (ℓ := derivativeWeight m₀ k a) (p := 2), ← h]
  exact hx

/-- On real smooth test fields the completed adjoint pairing is the
physical weak collision integral, even for a rough frozen background. -/
theorem integral_adjoint_collision_form_eq_weak {K : CollisionKernel 3}
    {s γ σ d e w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hσ : 0 ≤ σ) (hd : 9 / 2 < d) (hw : 0 ≤ w) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (Q : H σ d 2 →L[ℝ] H σ e 2 →L[ℝ] H σ d 2 →L[ℝ] ℂ)
    (hQ : ∀ F f h : Sℂ, Q (WeightedBesselPotentialSpace.ofSchwartz F)
      (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w F f h)
    (F : PhaseL2 σ d) (f h : Position → Sℂ)
    (hF : ∀ᵐ x ∂volume, (F x).toDistribution.IsReal)
    (hf : ∀ᵐ x ∂volume, ∀ v, (f x v).im = 0)
    (hh : ∀ᵐ x ∂volume, ∀ v, (h x v).im = 0) :
    let G (x : Position) (v : V) := (velocityRepresentative
      (WeightedBesselPotentialSpace.inclusion ℂ hσ (F x)) v).re
    let z (x : Position) := (f x).postcompCLM Complex.reCLM
    let φ (x : Position) :=
      cS (weightedSchwartzCLM w (weightedSchwartzCLM w ((h x).postcompCLM Complex.reCLM)))
    (∫ x : Position, Q (F x) (WeightedBesselPotentialSpace.ofSchwartz (f x))
      (WeightedBesselPotentialSpace.ofSchwartz (h x))) =
      ∫ x : Position, weakCollision K (G x) (z x) (φ x) := by
  intro G z φ
  apply integral_congr_ae
  filter_upwards [hF, hf, hh] with x hFx hfx hhx
  let R := (Q.flip (WeightedBesselPotentialSpace.ofSchwartz (f x))).flip
    (WeightedBesselPotentialSpace.ofSchwartz (h x))
  have hR (a : S) : R (Jᵣ σ d a) = weakCollision K a (z x) (φ x) := by
    change Q (WeightedBesselPotentialSpace.ofSchwartz (cS a))
      (WeightedBesselPotentialSpace.ofSchwartz (f x))
      (WeightedBesselPotentialSpace.ofSchwartz (h x)) = _
    rw [hQ, ← ofReal_postcomp_re_of_real (f x) hfx, ← ofReal_postcomp_re_of_real (h x) hhx,
      weightedCollisionFourierTest_ofReal hK hfwd hs₀ hs hγ hw hkin]
  exact continuousForm_eq_weakCollision_on_adjoint_tests hK hk hs hγ.le hγ₁ hkin
    hσ hd (z x) (φ x) R hR ⟨F x, hFx⟩

/-- The adjoint test on a conjugate Schwartz function splits into evaluations on its real and
imaginary parts with opposite imaginary sign. -/
private theorem weighted_adjoint_test_eq_real_imag (w : ℝ) (h : Sℂ) :
    let φ (p : S) := cS (weightedSchwartzCLM w (weightedSchwartzCLM w p))
    SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (SchwartzMap.conjCLM h) =
      φ (h.postcompCLM Complex.reCLM) - Complex.I • φ (h.postcompCLM Complex.imCLM) := by
  intro φ
  ext v
  simp only [smulLeftCLM_bracketWeight_apply, SchwartzMap.conjCLM_apply, sub_apply,
    smul_apply, smul_eq_mul, φ, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    weightedSchwartzCLM_apply, Complex.ofReal_mul, Complex.reCLM_apply, Complex.imCLM_apply,
    show 2 * w = w + w by ring, Real.rpow_add (bracket_pos v)]
  have hc (z : ℂ) : (starRingEnd ℂ) z = (z.re : ℂ) - Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  rw [hc, Complex.real_smul, Complex.ofReal_mul]
  ring

/-- A continuous collision form against a weighted conjugate test agrees
with the cancellation pairing for a real background and real smooth input. -/
theorem continuousForm_eq_weakCollision_weighted_conj {K : CollisionKernel 3}
    {s γ σ τ d e w e' : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hσ : 0 ≤ σ) (hd : 9 / 2 < d) (hw : 0 ≤ w) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (Q : H σ d 2 →L[ℝ] H τ e 2 →L[ℝ] H τ e' 2 →L[ℝ] ℂ)
    (hQ : ∀ F f h : Sℂ, Q (WeightedBesselPotentialSpace.ofSchwartz F)
      (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w F f h)
    (F : Hᵣ σ d) (f : S) (h : Sℂ) :
    let G (v : V) := (velocityRepresentative
      (WeightedBesselPotentialSpace.inclusion ℂ hσ (F : H σ d 2)) v).re
    let ψ := SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (SchwartzMap.conjCLM h)
    Q F (WeightedBesselPotentialSpace.ofSchwartz (cS f))
        (WeightedBesselPotentialSpace.ofSchwartz h) = weakCollision K G f ψ := by
  intro G ψ
  let R := (Q.flip (WeightedBesselPotentialSpace.ofSchwartz (cS f))).flip
    (WeightedBesselPotentialSpace.ofSchwartz h)
  have hR (u : S) : R (Jᵣ σ d u) = weakCollision K u f ψ := by
    change Q (WeightedBesselPotentialSpace.ofSchwartz (cS u))
      (WeightedBesselPotentialSpace.ofSchwartz (cS f))
      (WeightedBesselPotentialSpace.ofSchwartz h) = weakCollision K u f ψ
    rw [hQ, weightedCollisionFourierTest_real_inputs hK hfwd hs₀ hs hγ hw hkin]
    let L := weakCollisionSchwartzTestₗ hK hk hs hγ.le hγ₁ hkin
      (memLp_moment_schwartz u) (memLp_moment_schwartz f)
    have hL (t : Sℂ) : L t = weakCollision K u f t :=
      weakCollisionSchwartzTestₗ_apply hK hk hs hγ.le hγ₁ hkin
        (memLp_moment_schwartz u) (memLp_moment_schwartz f) t
    simp_rw [← hL]
    rw [show ψ = _ from weighted_adjoint_test_eq_real_imag w h, map_sub, map_smul, smul_eq_mul]
  exact continuousForm_eq_weakCollision_on_adjoint_tests hK hk hs hγ.le hγ₁ hkin
    hσ hd f ψ R hR F

/-- Spatial integration preserves the identification with the weak
collision for real frozen backgrounds and conjugated Schwartz tests. -/
theorem integral_adjoint_collision_form_eq_weak_conj {K : CollisionKernel 3}
    {s γ σ τ d e w e' : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hσ : 0 ≤ σ) (hd : 9 / 2 < d) (hw : 0 ≤ w) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (Q : H σ d 2 →L[ℝ] H τ e 2 →L[ℝ] H τ e' 2 →L[ℝ] ℂ)
    (hQ : ∀ F f h : Sℂ, Q (WeightedBesselPotentialSpace.ofSchwartz F)
      (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w F f h)
    (F : PhaseL2 σ d) (f h : Position → Sℂ)
    (hF : ∀ᵐ x ∂volume, (F x).toDistribution.IsReal)
    (hf : ∀ᵐ x ∂volume, ∀ v, (f x v).im = 0) :
    let G (x : Position) (v : V) := (velocityRepresentative
      (WeightedBesselPotentialSpace.inclusion ℂ hσ (F x)) v).re
    let z (x : Position) := (f x).postcompCLM Complex.reCLM
    let φ (x : Position) :=
      SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (SchwartzMap.conjCLM (h x))
    (∫ x : Position, Q (F x) (WeightedBesselPotentialSpace.ofSchwartz (f x))
      (WeightedBesselPotentialSpace.ofSchwartz (h x))) =
      ∫ x : Position, weakCollision K (G x) (z x) (φ x) := by
  intro G z φ
  apply integral_congr_ae
  filter_upwards [hF, hf] with x hFx hfx
  have he := continuousForm_eq_weakCollision_weighted_conj hK hfwd hk hs₀ hs hγ hγ₁
    hσ hd hw hkin Q hQ ⟨F x, hFx⟩ (z x) (h x)
  change Q (F x) (WeightedBesselPotentialSpace.ofSchwartz (cS (z x)))
    (WeightedBesselPotentialSpace.ofSchwartz (h x)) = _ at he
  rw [show cS (z x) = f x from ofReal_postcomp_re_of_real (f x) hfx] at he
  exact he

/-- The diagonal adjoint estimate retaining the low velocity moments
from (3.14), as needed when the background norm is only in spatial L². -/
theorem exists_adjoint_weak_collision_diagonal_profiles {K : CollisionKernel 3} {s γ k a c C : ℝ}
    {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k) :
    let d := k + γ / 2
    let M := Jᵣ s d (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    ∃ δ α β A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < β ∧ 0 < A ∧ α = angularCosineLoss K 2 / 16 ∧
      ∀ {M₀ M₁ : ℝ} {g : Hᵣ s d} (f : S),
        g ∈ closure (Jᵣ s d '' {g : S | (∀ v, 0 ≤ stdMaxwellian 3 v + g v) ∧
          N[3 + γ + 2 * s,1,g] ≤ δ ∧ N[k,2,g] ≤ M₀ ∧ N[d,2,g] ≤ M₁}) →
        let F (v : V) := (velocityRepresentative
          (WeightedBesselPotentialSpace.inclusion ℂ hs₀.le ((M + g : Hᵣ s d) : H s d 2)) v).re
        let u := weightedSchwartzCLM k f
        let ψ := cS (weightedSchwartzCLM k u)
        let z : H s (γ / 2) 2 := WeightedBesselPotentialSpace.ofSchwartz (cS u)
        (weakCollision K F f ψ).re + α * N[d,2,f] ^ 2 + β * ‖z‖ ^ 2 ≤
          (partnerAngularMoment K γ k).toReal * N[γ,1,f] * M₁ * N[d,2,f] +
            A * (N[k,2,f] ^ 2 + N[1 + γ,1,f] * M₀ * N[k,2,f]) := by
  intro d M
  have hk₁ : 9 / 2 + γ / 2 + 2 * s < k := by
    linarith [le_max_right (4 + γ) (3 + γ + 2 * s)]
  have hd : 9 / 2 < d := by dsimp [d]; linarith
  obtain ⟨δ, α, β, A, hδ, hα, hβ, hA, hαeq, hcore⟩ :=
    exists_weak_weighted_self_coercive_on_schwartz_quantitative
      hK hs₀ hs hfwd hk hkin hγ hγ₁ ha hc hC hang hk₁
  obtain ⟨_, _, Q, _, hQ⟩ :=
    exists_weightedCollisionFourierTest_extension hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  refine ⟨δ, α, β, A, hδ, hα, hβ, hA, hαeq, ?_⟩
  intro M₀ M₁ g f hg F u ψ z
  let R := (Q.flip (Jᵣ s (d + 2 * s) f : H s (d + 2 * s) 2)).flip (Jᵣ s d f : H s d 2)
  have hR (a : S) : R (Jᵣ s d a) = weakCollision K a f ψ := by
    change Q (WeightedBesselPotentialSpace.ofSchwartz (cS a))
      (WeightedBesselPotentialSpace.ofSchwartz (cS f))
      (WeightedBesselPotentialSpace.ofSchwartz (cS f)) = _
    rw [hQ, weightedCollisionFourierTest_ofReal hK hfwd hs₀ hs hγ (by linarith) hkin]
  have he := continuousForm_eq_weakCollision_on_adjoint_tests hK hk hs hγ.le hγ₁ hkin
    hs₀.le hd f ψ R hR (M + g)
  change R (M + g) = weakCollision K F f ψ at he
  rw [← he]
  let L (g' : Hᵣ s d) := (R (M + g' : Hᵣ s d)).re + α * N[d,2,f] ^ 2 + β * ‖z‖ ^ 2
  let C₀ := (partnerAngularMoment K γ k).toReal * N[γ,1,f] * M₁ * N[d,2,f] +
    A * (N[k,2,f] ^ 2 + N[1 + γ,1,f] * M₀ * N[k,2,f])
  change L g ≤ C₀
  have hclosed : IsClosed {g' : Hᵣ s d | L g' ≤ C₀} := by
    apply isClosed_le _ continuous_const
    unfold L
    fun_prop
  apply (closure_minimal ?_ hclosed) hg
  rintro _ ⟨g', ⟨hpos, hsmall, hg₀, hg₁⟩, rfl⟩
  let μ := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  have hM : (μ : V → ℝ) = stdMaxwellian 3 := by
    funext v
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  have hB : (⇑(μ + g') : V → ℝ) = fun v => stdMaxwellian 3 v + g' v := by
    funext v
    change μ v + g' v = _
    rw [congrFun hM v]
  change L (Jᵣ s d g') ≤ C₀
  unfold L C₀
  rw [show M + Jᵣ s d g' = Jᵣ s d (μ + g') from (map_add (Jᵣ s d) μ g').symm,
    hR, hB]
  change (weakCollision K (fun v => stdMaxwellian 3 v + g' v) f
    (fun v => ((weightedSchwartzCLM k u v : ℝ) : ℂ))).re + _ + _ ≤ _
  rw [weakCollision_ofReal_schwartz_test _ _ _ _ (weightedSchwartzCLM k u).differentiable,
    Complex.ofReal_re]
  refine (hcore g' f hpos hsmall).trans ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg₁ (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg₀ (by positivity)) (by positivity))) hA.le)

/-- The spatial integral of the diagonal estimate with the two error
profiles of (6.4)–(6.8) kept separate. -/
theorem exists_integral_adjoint_collision_diagonal_profiles_le
    {K : CollisionKernel 3} {s γ k a c C : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k) :
    let d := k + γ / 2
    let M := Jᵣ s d (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    ∃ δ α β A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < β ∧ 0 < A ∧ α = angularCosineLoss K 2 / 16 ∧
      ∀ {X : Type} [MeasurableSpace X] (ν : Measure X)
        (g : X → Hᵣ s d) (f : X → S) (M₀ M₁ : X → ℝ),
        let F (x : X) (v : V) := (velocityRepresentative
          (WeightedBesselPotentialSpace.inclusion ℂ hs₀.le ((M + g x : Hᵣ s d) : H s d 2)) v).re
        let u (x : X) := weightedSchwartzCLM k (f x)
        let z (x : X) : H s (γ / 2) 2 := WeightedBesselPotentialSpace.ofSchwartz (cS (u x))
        let Q (x : X) := (weakCollision K (F x) (f x) (cS (weightedSchwartzCLM k (u x)))).re
        let W (x : X) := N[d,2,f x] ^ 2
        let P (x : X) := N[γ,1,f x] * M₁ x * N[d,2,f x]
        let R (x : X) := N[k,2,f x] ^ 2 + N[1 + γ,1,f x] * M₀ x * N[k,2,f x]
        (∀ᵐ x ∂ν, g x ∈ closure (Jᵣ s d '' {g : S |
          (∀ v, 0 ≤ stdMaxwellian 3 v + g v) ∧ N[3 + γ + 2 * s,1,g] ≤ δ ∧
            N[k,2,g] ≤ M₀ x ∧ N[d,2,g] ≤ M₁ x})) →
        Integrable Q ν → Integrable W ν → Integrable (fun x => ‖z x‖ ^ 2) ν →
        Integrable P ν → Integrable R ν →
        (∫ x, Q x ∂ν) + α * (∫ x, W x ∂ν) + β * (∫ x, ‖z x‖ ^ 2 ∂ν) ≤
          (partnerAngularMoment K γ k).toReal * (∫ x, P x ∂ν) + A * (∫ x, R x ∂ν) := by
  intro d M
  obtain ⟨δ, α, β, A, hδ, hα, hβ, hA, hαeq, hb⟩ :=
    exists_adjoint_weak_collision_diagonal_profiles hK hfwd hk hkin hs₀ hs hγ hγ₁ ha hc hC hang hw
  refine ⟨δ, α, β, A, hδ, hα, hβ, hA, hαeq, fun {X} _ ν g f M₀ M₁ => ?_⟩
  intro F u z Q W P R hg hQ hV hz hP hR
  let K₀ := (partnerAngularMoment K γ k).toReal
  have he : ∀ᵐ x ∂ν, Q x + α * W x + β * ‖z x‖ ^ 2 ≤ K₀ * P x + A * R x := by
    filter_upwards [hg] with x hx
    have h := hb (f x) hx
    dsimp only at h
    change _ ≤ _ at h
    simpa only [Q, W, P, R, K₀, mul_assoc] using h
  have hI := integral_mono_ae ((hQ.add (hV.const_mul α)).add (hz.const_mul β))
    ((hP.const_mul K₀).add (hR.const_mul A)) he
  have hL := integral_add (hQ.add (hV.const_mul α)) (hz.const_mul β)
  have hL' := integral_add hQ (hV.const_mul α)
  have hR' := integral_add (hP.const_mul K₀) (hR.const_mul A)
  simp only [Pi.add_apply] at hI hL
  rwa [hL, hL', hR', integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul] at hI

end KineticTheory.Boltzmann.AMSY
