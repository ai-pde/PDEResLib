import PDEResLib.KineticTheory.Transport.WeakSolutions.Energy.EnergySpace

/-! # Regularization of the free transport equation

The regularizing operators of an energy space `E` are `A_n = (η_n ⋆ₓ) ∘ χ_n(v)`: velocity cutoff
followed by position mollification. They map tests to tests, act on the pivot `L²` as self-adjoint
operators, converge strongly to the identity with a common bound, and turn free transport into the
bounded skew commutator `R_n = Σᵢ (∂ᵢη_n ⋆ₓ) ∘ vᵢχ_n(v)`, which is skew against every `A_m`.
These are the hypotheses of
`PDEResLib.GelfandTriple.exists_continuousOn_energy_eq_of_testRegularization`.

## Main definitions and results

* `mollifierKernel n`: the normalized bump of radius `1 / (n + 1)`.
* `TransportEnergySpace.regularize`, `regularizeL2`, `regularizeTest`, `commutatorL2`.
* `TransportEnergySpace.phaseTestL2_transport_regularizeTest`: `v·∇ₓ (A_n φ) = R_n φ` on the pivot.
* `TransportEnergySpace.inner_commutatorL2_regularizeL2`: `⟪R_k f, A_m f⟫ = 0`.
-/

open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory

variable {d : ℕ}

local notation "L²" => Lp ℝ 2 (volume : Measure (Vel d × Vel d))

/-! ### Mollifier kernels -/

/-- The bump of radius `1 / (n + 1)`. -/
def mollifierBump (n : ℕ) : ContDiffBump (0 : Vel d) :=
  PDEResLib.bumpOfRadius (Vel d) (1 / ((n : ℝ) + 1))

/-- The mollifier kernel `η_n`, of integral one and support in the ball of radius `1 / (n + 1)`. -/
def mollifierKernel (n : ℕ) : Vel d → ℝ := (mollifierBump n).normed volume

/-- The mollifier kernels are integrable. -/
theorem integrable_mollifierKernel (n : ℕ) : Integrable (mollifierKernel (d := d) n) volume :=
  (mollifierBump n).integrable_normed

/-- The mollifier kernels are `C¹`. -/
theorem contDiff_mollifierKernel (n : ℕ) : ContDiff ℝ 1 (mollifierKernel (d := d) n) :=
  (mollifierBump n).contDiff_normed

/-- The mollifier kernels have compact support. -/
theorem hasCompactSupport_mollifierKernel (n : ℕ) :
    HasCompactSupport (mollifierKernel (d := d) n) :=
  (mollifierBump n).hasCompactSupport_normed

/-- The mollifier kernels are even. -/
theorem mollifierKernel_neg (n : ℕ) (y : Vel d) : mollifierKernel n (-y) = mollifierKernel n y :=
  (mollifierBump n).normed_neg y

/-- The radii of the mollifiers tend to zero. -/
theorem tendsto_mollifierBump_rOut :
    Tendsto (fun n ↦ (mollifierBump (d := d) n).rOut) atTop (𝓝 0) := by
  have h (n : ℕ) : (mollifierBump (d := d) n).rOut = 1 / ((n : ℝ) + 1) :=
    PDEResLib.bumpOfRadius_rOut (by positivity)
  simp only [h]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The partial derivative `∂ᵢη_n`. -/
def mollifierDeriv (n : ℕ) (i : Fin d) : Vel d → ℝ :=
  fun y ↦ fderiv ℝ (mollifierKernel n) y (EuclideanSpace.single i 1)

/-- The derivatives of the mollifier kernels are integrable. -/
theorem integrable_mollifierDeriv (n : ℕ) (i : Fin d) : Integrable (mollifierDeriv n i) volume :=
  integrable_fderiv_apply (contDiff_mollifierKernel n) (hasCompactSupport_mollifierKernel n) _

/-- The derivatives of the mollifier kernels have compact support. -/
theorem hasCompactSupport_mollifierDeriv (n : ℕ) (i : Fin d) :
    HasCompactSupport (mollifierDeriv n i) :=
  ((hasCompactSupport_mollifierKernel n).fderiv (𝕜 := ℝ)).comp_left
    (g := fun A : Vel d →L[ℝ] ℝ ↦ A (EuclideanSpace.single i 1)) rfl

/-- The derivatives of the mollifier kernels are odd. -/
theorem mollifierDeriv_neg (n : ℕ) (i : Fin d) (y : Vel d) :
    mollifierDeriv n i (-y) = -mollifierDeriv n i y :=
  fderiv_neg_of_even ((contDiff_mollifierKernel n).differentiable one_ne_zero)
    (mollifierKernel_neg n) y _

/-! ### Two abstract facts -/

/-- A skew operator commuting with a symmetric one is orthogonal to it: `⟪P x, Q x⟫ = 0`. -/
private theorem inner_eq_zero_of_skew_of_comm {P Q : L² →L[ℝ] L²}
    (hP : ∀ x y, ⟪P x, y⟫ = -⟪x, P y⟫) (hQ : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫)
    (hPQ : ∀ x, P (Q x) = Q (P x)) (x : L²) : ⟪P x, Q x⟫ = 0 := by
  have h₁ := hQ (P x) x
  have h₂ := hP (Q x) x
  rw [← hPQ, h₂, real_inner_comm] at h₁
  linarith

/-- Uniformly bounded operators converging strongly to the identity, composed with operators
converging to the identity, converge to the identity. -/
theorem tendsto_apply_apply_of_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A B : ℕ → X →L[ℝ] X} {C : ℝ} (hA : ∀ n x, ‖A n x‖ ≤ C * ‖x‖) {x : X}
    (hAx : Tendsto (fun n ↦ A n x) atTop (𝓝 x)) (hBx : Tendsto (fun n ↦ B n x) atTop (𝓝 x)) :
    Tendsto (fun n ↦ A n (B n x)) atTop (𝓝 x) := by
  have h₀ : Tendsto (fun n ↦ A n (B n x - x)) atTop (𝓝 0) := by
    have h := (tendsto_iff_norm_sub_tendsto_zero.1 hBx).const_mul C
    rw [mul_zero] at h
    exact squeeze_zero_norm (fun n ↦ hA n _) h
  simpa using h₀.add hAx

namespace TransportEnergySpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  (E : TransportEnergySpace d W)

/-! ### Cutoffs -/

/-- The velocity cutoffs are smooth as functions on phase space. -/
theorem contDiff_cutoff_snd (n : ℕ) : ContDiff ℝ ∞ fun z : Vel d × Vel d ↦ E.cutoff n z.2 :=
  (E.contDiff_cutoff n).comp contDiff_snd

/-- The cutoff velocity component `vᵢ χ_n(v)`. -/
def coordCutoff (n : ℕ) (i : Fin d) : Vel d → ℝ := fun v ↦ v i * E.cutoff n v

/-- The velocity cutoffs times a coordinate are smooth. -/
theorem contDiff_coordCutoff (n : ℕ) (i : Fin d) : ContDiff ℝ ∞ (E.coordCutoff n i) :=
  (EuclideanSpace.proj i : Vel d →L[ℝ] ℝ).contDiff.mul (E.contDiff_cutoff n)

/-- The velocity cutoffs times a coordinate are smooth as functions on phase space. -/
theorem contDiff_coordCutoff_snd (n : ℕ) (i : Fin d) :
    ContDiff ℝ ∞ fun z : Vel d × Vel d ↦ E.coordCutoff n i z.2 :=
  (E.contDiff_coordCutoff n i).comp contDiff_snd

/-- The velocity cutoffs times a coordinate are bounded. -/
theorem exists_abs_coordCutoff_le (n : ℕ) (i : Fin d) : ∃ C, ∀ v, |E.coordCutoff n i v| ≤ C := by
  obtain ⟨C, hC⟩ := (E.contDiff_coordCutoff n i).continuous.bounded_above_of_compact_support
    ((E.hasCompactSupport_cutoff n).mul_left (f := fun v : Vel d ↦ v i))
  exact ⟨C, fun v ↦ by simpa only [Real.norm_eq_abs] using hC v⟩

/-! ### The regularizing operators -/

/-- `A_n = (η_n ⋆ₓ) ∘ χ_n(v)` on `W`. -/
def regularize (n : ℕ) : W →L[ℝ] W :=
  (E.convolve (mollifierKernel n) (integrable_mollifierKernel n)).comp (E.cutoffOp n)

/-- `A_n` on the pivot `L²`. -/
def regularizeL2 (n : ℕ) : L² →L[ℝ] L² :=
  (convolvePositionL2 (mollifierKernel n) (integrable_mollifierKernel n)).comp
    (mulVelocityL2 (E.cutoff n) (E.continuous_cutoff n) (E.exists_abs_cutoff_le' n))

/-- `A_n` on the tests. -/
def regularizeTest (n : ℕ) (φ : phaseTestFunctions d) : phaseTestFunctions d :=
  convolvePositionTest (mollifierKernel n) (integrable_mollifierKernel n)
    (hasCompactSupport_mollifierKernel n) (phaseTestMul (E.contDiff_cutoff_snd n) φ)

/-- The transport commutator `R_n = Σᵢ (∂ᵢη_n ⋆ₓ) ∘ vᵢχ_n(v)` on the pivot. -/
def commutatorL2 (n : ℕ) : L² →L[ℝ] L² :=
  ∑ i, (convolvePositionL2 (mollifierDeriv n i) (integrable_mollifierDeriv n i)).comp
    (mulVelocityL2 (E.coordCutoff n i) (E.contDiff_coordCutoff n i).continuous
      (E.exists_abs_coordCutoff_le n i))

/-- The regularization in the energy space corresponds to that in `L²`. -/
theorem toL2_regularize (n : ℕ) (w : W) :
    E.toL2 (E.regularize n w) = E.regularizeL2 n (E.toL2 w) := by
  simp only [regularize, regularizeL2, ContinuousLinearMap.comp_apply, toL2_convolve,
    toL2_cutoffOp]

/-- The cutoff operator on a test function is multiplication by the cutoff. -/
theorem cutoffOp_ofTest (n : ℕ) (φ : phaseTestFunctions d) :
    E.cutoffOp n (E.ofTest φ) = E.ofTest (phaseTestMul (E.contDiff_cutoff_snd n) φ) :=
  E.injective_toL2 (by rw [toL2_cutoffOp, toL2_ofTest, toL2_ofTest, phaseTestL2_phaseTestMul])

/-- The regularization of a test function is a test function. -/
theorem regularize_ofTest (n : ℕ) (φ : phaseTestFunctions d) :
    E.regularize n (E.ofTest φ) = E.ofTest (E.regularizeTest n φ) := by
  rw [regularize, ContinuousLinearMap.comp_apply, cutoffOp_ofTest, convolve_ofTest _ _
    (hasCompactSupport_mollifierKernel n)]
  rfl

/-- `A_n` is self-adjoint on the pivot. -/
theorem inner_regularizeL2 (n : ℕ) (f g : L²) :
    ⟪E.regularizeL2 n f, g⟫ = ⟪f, E.regularizeL2 n g⟫ := by
  simp only [regularizeL2, ContinuousLinearMap.comp_apply]
  rw [inner_convolvePositionL2_even _ (mollifierKernel_neg n), inner_mulVelocityL2,
    map_convolvePositionL2 _ _ (mulVelocityL2_translate _ _)]

/-- The regularizations are uniformly bounded on the energy space. -/
theorem norm_regularize_le : ∃ C, ∀ n w, ‖E.regularize n w‖ ≤ C * ‖w‖ := by
  obtain ⟨C, hC⟩ := E.exists_norm_cutoffOp_le
  refine ⟨C, fun n w ↦ ?_⟩
  change ‖E.convolve (mollifierKernel n) (integrable_mollifierKernel n) (E.cutoffOp n w)‖ ≤ C * ‖w‖
  exact (E.norm_convolve_normed_le (mollifierBump n) (E.cutoffOp n w)).trans (hC n w)

/-- The regularizations converge to the identity in the energy space. -/
theorem tendsto_regularize (w : W) : Tendsto (fun n ↦ E.regularize n w) atTop (𝓝 w) :=
  tendsto_apply_apply_of_norm_le (A := fun n ↦ E.convolve _ (integrable_mollifierKernel n))
    (fun n x ↦ (E.norm_convolve_normed_le (mollifierBump n) x).trans_eq (one_mul _).symm)
    (E.tendsto_convolve_normed w tendsto_mollifierBump_rOut) (E.tendsto_cutoffOp w)

/-- The regularizations converge to the identity in `L²`. -/
theorem tendsto_regularizeL2 (f : L²) : Tendsto (fun n ↦ E.regularizeL2 n f) atTop (𝓝 f) :=
  tendsto_apply_apply_of_norm_le
    (A := fun n ↦ convolvePositionL2 _ (integrable_mollifierKernel n))
    (fun n x ↦ (norm_convolvePositionL2_normed_le (mollifierBump n) x).trans_eq (one_mul _).symm)
    (tendsto_convolvePositionL2_normed f tendsto_mollifierBump_rOut)
    (tendsto_mulVelocityL2 E.continuous_cutoff E.exists_abs_cutoff_le'
      E.exists_abs_cutoff_le.choose_spec E.tendsto_cutoff f)

/-! ### Transport and the commutator -/

/-- `v·∇ₓ (A_n φ) = Σᵢ ∂ᵢη_n ⋆ₓ (vᵢ χ_n φ)` on tests. -/
theorem phaseTestTransport_regularizeTest (n : ℕ) (φ : phaseTestFunctions d) :
    phaseTestTransport (E.regularizeTest n φ) =
      ∑ i, convolvePositionTest (mollifierDeriv n i) (integrable_mollifierDeriv n i)
        (hasCompactSupport_mollifierDeriv n i)
        (phaseTestMul (E.contDiff_coordCutoff_snd n i) φ) := by
  apply Subtype.ext
  funext z
  rw [phaseTestTransport_apply, regularizeTest, transportDeriv_convolvePositionTest _
    (contDiff_mollifierKernel n), Submodule.coe_sum, Finset.sum_apply]
  simp only [convolvePositionTest_apply]
  rw [← integral_finsetSum _ fun i _ ↦
    integrable_convolvePositionTest_integrand (integrable_mollifierDeriv n i) _ z]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [fderiv_apply_eq_sum (mollifierKernel n) y z.2, Finset.sum_mul, phaseTestMul_apply,
    mollifierDeriv, coordCutoff, translatePosition]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- On the pivot, the transport of a regularized test is the commutator of the test. -/
theorem phaseTestL2_transport_regularizeTest (n : ℕ) (φ : phaseTestFunctions d) :
    phaseTestL2 (phaseTestTransport (E.regularizeTest n φ)) = E.commutatorL2 n (phaseTestL2 φ) := by
  rw [phaseTestTransport_regularizeTest, map_sum, commutatorL2, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← phaseTestL2_convolvePositionTest, ContinuousLinearMap.comp_apply,
    phaseTestL2_phaseTestMul]

/-- The commutator is skew on the pivot. -/
theorem inner_commutatorL2 (n : ℕ) (f g : L²) :
    ⟪E.commutatorL2 n f, g⟫ = -⟪f, E.commutatorL2 n g⟫ := by
  simp only [commutatorL2, _root_.sum_apply, sum_inner, inner_sum,
    ← Finset.sum_neg_distrib, ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_convolvePositionL2_odd _ (mollifierDeriv_neg n i), inner_mulVelocityL2,
    map_convolvePositionL2 _ _ (mulVelocityL2_translate _ _)]

/-- The commutator commutes with every regularization. -/
theorem commutatorL2_regularizeL2 (k m : ℕ) (f : L²) :
    E.commutatorL2 k (E.regularizeL2 m f) = E.regularizeL2 m (E.commutatorL2 k f) := by
  simp only [commutatorL2, _root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [regularizeL2, ContinuousLinearMap.comp_apply]
  rw [map_convolvePositionL2 _ _ (mulVelocityL2_translate _ _), mulVelocityL2_comm,
    convolvePositionL2_comm, ← map_convolvePositionL2 _ _ (mulVelocityL2_translate _ _),
    ← map_convolvePositionL2 _ _ (mulVelocityL2_translate _ _)]

/-- `⟪R_k f, A_m f⟫ = 0`. -/
theorem inner_commutatorL2_regularizeL2 (k m : ℕ) (f : L²) :
    ⟪E.commutatorL2 k f, E.regularizeL2 m f⟫ = 0 :=
  inner_eq_zero_of_skew_of_comm (E.inner_commutatorL2 k) (E.inner_regularizeL2 m)
    (E.commutatorL2_regularizeL2 k m) f

end TransportEnergySpace

end KineticTheory
