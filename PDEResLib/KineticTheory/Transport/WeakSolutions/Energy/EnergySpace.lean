import PDEResLib.KineticTheory.Transport.WeakSolutions.Operators.TestConvolution
import PDEResLib.KineticTheory.Transport.WeakSolutions.Operators.VelocityMultiplier
import PDEResLib.Toolkit.FunctionalAnalysis.Duality.GelfandTriple

/-! # Energy spaces for kinetic transport

An energy space for the free transport equation on `ℝᵈₓ × ℝᵈᵥ` is a Banach space `W` embedded
injectively into phase `L²`, containing the phase tests densely, and carrying an isometric
strongly continuous position translation group and a family of velocity cutoffs compatible with
the embedding. The weak formulation of `∂ₜf + v·∇ₓf = F + c f` with `F(t) ∈ W'` is stated in terms
of the phase tests.

## Main definitions and results

* `TransportEnergySpace d W`: the structure.
* `TransportEnergySpace.toGelfandTriple`: `W ⊂ L² ⊂ W'`.
* `TransportEnergySpace.convolve`: position convolution on `W`, with `toL2_convolve` and
  `convolve_ofTest`.
* `TransportEnergySpace.exists_norm_cutoffOp_le`: the cutoffs are uniformly bounded on `W`.
* `TransportEnergySpace.IsWeakSolution`: the weak transport equation with a `W'`-valued source and
  a phase potential `c`.

## Implementation notes

The space `W` is a parameter, as in `PDEResLib.GelfandTriple`. The compatibilities are stated
almost everywhere on representatives; their `L²` forms are `toL2_ofTest`, `toL2_translate` and
`toL2_cutoffOp`. The cutoff profile is a field because the strong convergence of the cutoffs on
`W` is a property of the particular space and profile.
-/

open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory

local notation "L²[" d "]" => Lp ℝ 2 (volume : Measure (Vel d × Vel d))

/-- An energy space for free transport: a Banach space `W ↪ L²(ℝᵈₓ × ℝᵈᵥ)` with dense phase tests,
position translations and velocity cutoffs. -/
structure TransportEnergySpace (d : ℕ) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] where
  /-- The embedding into phase `L²`. -/
  toL2 : W →L[ℝ] L²[d]
  /-- The embedding into `L²` is injective. -/
  injective_toL2 : Function.Injective toL2
  /-- The phase tests inside `W`. -/
  ofTest : phaseTestFunctions d →ₗ[ℝ] W
  /-- The embedding of a phase test into `L²` is the test function itself. -/
  toL2_ofTest_ae : ∀ φ, (toL2 (ofTest φ) : Vel d × Vel d → ℝ) =ᵐ[volume] φ.val
  /-- The phase tests are dense in `W`. -/
  denseRange_ofTest : DenseRange ofTest
  /-- Position translation `f ↦ f(· - h, ·)` on `W`. -/
  translate : Vel d → W →ₗᵢ[ℝ] W
  /-- In `L²`, `translate h` is the translation by `h` in position. -/
  toL2_translate_ae : ∀ h w,
    (toL2 (translate h w) : Vel d × Vel d → ℝ) =ᵐ[volume] fun z ↦ toL2 w (z.1 - h, z.2)
  /-- The translations are strongly continuous. -/
  continuous_translate : ∀ w, Continuous fun h ↦ translate h w
  /-- The velocity cutoff profile. -/
  cutoff : ℕ → Vel d → ℝ
  /-- The cutoffs are smooth. -/
  contDiff_cutoff : ∀ n, ContDiff ℝ ∞ (cutoff n)
  /-- The cutoffs have compact support. -/
  hasCompactSupport_cutoff : ∀ n, HasCompactSupport (cutoff n)
  /-- The cutoffs are uniformly bounded. -/
  exists_abs_cutoff_le : ∃ C, ∀ n v, |cutoff n v| ≤ C
  /-- The cutoffs converge pointwise to `1`. -/
  tendsto_cutoff : ∀ v, Tendsto (fun n ↦ cutoff n v) atTop (𝓝 1)
  /-- Multiplication by the cutoff on `W`. -/
  cutoffOp : ℕ → W →L[ℝ] W
  /-- In `L²`, `cutoffOp n` is multiplication by the cutoff. -/
  toL2_cutoffOp_ae : ∀ n w,
    (toL2 (cutoffOp n w) : Vel d × Vel d → ℝ) =ᵐ[volume] fun z ↦ cutoff n z.2 * toL2 w z
  /-- The cutoff operators converge strongly to the identity on `W`. -/
  tendsto_cutoffOp : ∀ w, Tendsto (fun n ↦ cutoffOp n w) atTop (𝓝 w)

namespace TransportEnergySpace

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  (E : TransportEnergySpace d W)

local notation "τ" => translatePositionLp (E := ℝ) (volume : Measure (Vel d))

/-- A test function in the energy space is mapped to its class in `L²`. -/
theorem toL2_ofTest (φ : phaseTestFunctions d) : E.toL2 (E.ofTest φ) = phaseTestL2 φ :=
  Lp.ext ((E.toL2_ofTest_ae φ).trans (coeFn_phaseTestL2 φ).symm)

/-- Translation in the energy space corresponds to translation in `L²`. -/
theorem toL2_translate (h : Vel d) (w : W) : E.toL2 (E.translate h w) = τ h (E.toL2 w) :=
  Lp.ext ((E.toL2_translate_ae h w).trans (coeFn_translatePositionLp volume h _).symm)

/-- The translation by zero is the identity. -/
theorem translate_zero (w : W) : E.translate 0 w = w :=
  E.injective_toL2 (by rw [toL2_translate, translatePositionLp_zero])

/-- The velocity cutoffs are continuous. -/
theorem continuous_cutoff (n : ℕ) : Continuous (E.cutoff n) :=
  (E.contDiff_cutoff n).continuous

/-- The velocity cutoffs are bounded. -/
theorem exists_abs_cutoff_le' (n : ℕ) : ∃ C, ∀ v, |E.cutoff n v| ≤ C :=
  ⟨_, E.exists_abs_cutoff_le.choose_spec n⟩

/-- The cutoff operator corresponds to multiplication by the cutoff in `L²`. -/
theorem toL2_cutoffOp (n : ℕ) (w : W) :
    E.toL2 (E.cutoffOp n w) =
      mulVelocityL2 (E.cutoff n) (E.continuous_cutoff n) (E.exists_abs_cutoff_le' n) (E.toL2 w) :=
  Lp.ext ((E.toL2_cutoffOp_ae n w).trans (coeFn_mulVelocityL2 _ _ _).symm)

/-- The cutoffs are uniformly bounded on `W`. -/
theorem exists_norm_cutoffOp_le : ∃ C, ∀ n w, ‖E.cutoffOp n w‖ ≤ C * ‖w‖ := by
  have h : ∀ w, ∃ C, ∀ n, ‖E.cutoffOp n w‖ ≤ C := fun w ↦ by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      (Metric.isBounded_range_of_tendsto _ (E.tendsto_cutoffOp w))
    exact ⟨C, fun n ↦ hC _ ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus h
  exact ⟨C, fun n w ↦ (E.cutoffOp n).le_of_opNorm_le (hC n) w⟩

/-- `W ⊂ L² ⊂ W'`. -/
def toGelfandTriple : PDEResLib.GelfandTriple W L²[d] where
  ι := E.toL2
  injective := E.injective_toL2
  denseRange := by
    refine denseRange_phaseTestL2.mono ?_
    rintro _ ⟨φ, rfl⟩
    exact ⟨E.ofTest φ, E.toL2_ofTest φ⟩

/-- The embedding of the Gelfand triple is the map to `L²`. -/
@[simp] theorem toGelfandTriple_ι : E.toGelfandTriple.ι = E.toL2 := rfl

/-- Position convolution `w ↦ ∫ η(y) τ_y w dy` on `W`. -/
def convolve (η : Vel d → ℝ) (hη : Integrable η volume) : W →L[ℝ] W :=
  translationAverage E.translate E.continuous_translate η hη

/-- Convolution in the energy space corresponds to convolution in `L²`. -/
theorem toL2_convolve {η : Vel d → ℝ} (hη : Integrable η volume) (w : W) :
    E.toL2 (E.convolve η hη w) = convolvePositionL2 η hη (E.toL2 w) := by
  rw [convolve, translationAverage_apply, convolvePositionL2_apply,
    ← E.toL2.integral_comp_comm (integrable_translationAverage _ E.continuous_translate hη w)]
  simp only [map_smul, toL2_translate]

/-- The convolution of a test function in the energy space is its convolution as a test function. -/
theorem convolve_ofTest {η : Vel d → ℝ} (hη : Integrable η volume) (hηc : HasCompactSupport η)
    (φ : phaseTestFunctions d) :
    E.convolve η hη (E.ofTest φ) = E.ofTest (convolvePositionTest η hη hηc φ) :=
  E.injective_toL2 (by
    rw [toL2_convolve, toL2_ofTest, toL2_ofTest, phaseTestL2_convolvePositionTest hη hηc])

/-- Convolution with a normalized bump function does not increase the norm. -/
theorem norm_convolve_normed_le (φ : ContDiffBump (0 : Vel d)) (w : W) :
    ‖E.convolve (φ.normed volume) φ.integrable_normed w‖ ≤ ‖w‖ :=
  norm_translationAverage_normed_le _ E.continuous_translate φ w

/-- The convolutions with bump functions of shrinking support converge to the identity. -/
theorem tendsto_convolve_normed (w : W) {φ : ℕ → ContDiffBump (0 : Vel d)}
    (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0)) :
    Tendsto (fun n ↦ E.convolve ((φ n).normed volume) (φ n).integrable_normed w)
      atTop (𝓝 w) :=
  tendsto_translationAverage_normed _ E.continuous_translate w (E.translate_zero w) hφ

/-- `u` solves `∂ₜf + v·∇ₓf = F + c f` weakly on `(0, T)` with `f(0) = u₀`: for every phase test `φ`
and admissible time test `η`,
`-∫₀ᵀ ⟨u, φ⟩ η' = η(0) ⟨u₀, φ⟩ + ∫₀ᵀ (F(t)(φ) + ⟨c u, φ⟩ + ⟨u, v·∇ₓφ⟩) η`. -/
def IsWeakSolution (T : ℝ) (c : Vel d × Vel d → ℝ) (F : ℝ → StrongDual ℝ W) (u₀ : L²[d])
    (u : ℝ → W) : Prop :=
  HasWeakTransportEquation T u₀ (fun t ↦ E.toL2 (u t))
    fun t φ ↦ F t (E.ofTest φ) + ∫ z, c z * E.toL2 (u t) z * φ.val z

end TransportEnergySpace

end KineticTheory
