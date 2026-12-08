import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Forms.TestedEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Mollification.TransportRegularization
import PDEResearchLib.Toolkit.FunctionalAnalysis.Operators.StrongConvergence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.CoreDensity
/-! # Component energy identity for hard potentials in AA §4 -/
open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap Topology
noncomputable section
open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA
local notation "V" => Vel 3
local notation "X" => smoothCollisionCore
local notation "W" => PlainCollisionGraph
local notation "H" => PhaseL2 3 3
local notation "J" => plainFieldL2
/-- Compact smooth fields are dense in the plain graph in the hard range. -/
theorem denseRange_plainCollisionCore
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    DenseRange (hK.smoothGraphLinear 0 0 0) := by
  let p (a : PhaseMultiIndex 3 3) := (0 : ℝ) * polynomialWeightExponent 0 a
  have hw : (ContinuousWeight.bracketRpow V ∘ p) = fun _ => ContinuousWeight.bracketRpow V 0 :=
    funext fun a => by simp only [Function.comp_apply, p, zero_mul]
  have hd : Dense (smoothDissipationCore K (derivativeOrders 0 0)
      (ContinuousWeight.bracketRpow V ∘ p)) := hw ▸ dense_smooth_fixed_dissipationSpace hK _ 0
  apply hd.mono
  rintro u ⟨f, hf, hfc, h⟩
  let φ : X := ⟨f, hf, hfc⟩
  refine ⟨φ, PhaseDissipationSpace.toEnergy_injective (PhaseSobolevSpace.ext_ae ?_)⟩
  exact (hK.smoothGraphLinear_spec 0 0 0 φ).1.trans h.symm
/-- Apply the Toolkit energy identity to the regularizations of a component equation. The hypotheses
describe the operators and their exact actions on compact tests, so the scalar identity is the only
input about the solution. -/
private theorem hardComponentEnergy_eq_of_testRegularization
    {K : CollisionKernel 3} {s γ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hT : 0 < T) (u₀ : H) {u : ℝ → W K} {F : ℝ → StrongDual ℝ (W K)}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hEq : ∀ φ : X, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ t, T ≤ t → η t = 0) →
      let L := hK.smoothGraphLinear 0 0 0;
      -(∫ t in Ioo 0 T, ⟪J K (u t), J K (L φ)⟫ * deriv η t) =
        η 0 * ⟪u₀, J K (L φ)⟫ + ∫ t in Ioo 0 T,
          (F t (L φ) + ⟪J K (u t), J K (L (phaseTransportCore φ))⟫) * η t)
    (A : ℕ → W K →L[ℝ] W K) (AH : ℕ → H →L[ℝ] H)
    (S : ℕ → W K →L[ℝ] H) (Ac : ℕ → X → X)
    (hAc : ∀ k φ, A k (hK.smoothGraphLinear 0 0 0 φ) = hK.smoothGraphLinear 0 0 0 (Ac k φ))
    (hAdj : ∀ k w z, ⟪J K (A k w), J K z⟫ = ⟪J K w, J K (A k z)⟫)
    (hInitAdj : ∀ k φ, ⟪AH k u₀, J K (hK.smoothGraphLinear 0 0 0 φ)⟫ =
      ⟪u₀, J K (A k (hK.smoothGraphLinear 0 0 0 φ))⟫)
    (hTransport : ∀ k w φ, ⟪J K w, J K (hK.smoothGraphLinear 0 0 0
      (phaseTransportCore (Ac k φ)))⟫ = -⟪S k w, J K (hK.smoothGraphLinear 0 0 0 φ)⟫)
    (hSkew : ∀ k w, ⟪S k w, J K (A k w)⟫ = 0)
    {C : ℝ} (hBound : ∀ k w, ‖A k (A k w)‖ ≤ C * ‖w‖)
    (hAA : ∀ w, Tendsto (fun k => A k (A k w)) atTop (𝓝 w))
    (hA : ∀ w, Tendsto (fun k => A k w) atTop (𝓝 w))
    (hAH : Tendsto (fun k => AH k u₀) atTop (𝓝 u₀)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖J K (u t)‖ ^ 2 =
      ‖u₀‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (u τ) := by
  let G := plainCollisionTriple hK
  let L := hK.smoothGraphLinear 0 0 0
  let dt (k : ℕ) (t : ℝ) := (F t).comp (A k) - G.j (S k (u t))
  have hL := denseRange_plainCollisionCore hK
  have hDense : Dense (Submodule.span ℝ (range L) : Set (W K)) := hL.mono Submodule.subset_span
  have hTest (k : ℕ) : ∀ v ∈ range L, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η →
      (∀ t, T ≤ t → η t = 0) →
      -(∫ t in Ioo 0 T, G.jι (A k (u t)) v * deriv η t) =
        η 0 * ⟪AH k u₀, G.ι v⟫ + ∫ t in Ioo 0 T, dt k t v * η t := by
    rintro v ⟨φ, rfl⟩ η hη hEnd
    have h := hEq (Ac k φ) η hη hEnd
    dsimp only at h
    simp_rw [← hAc k φ] at h
    rw [← hInitAdj k φ] at h
    have h₁ (t : ℝ) : ⟪J K (u t), J K (A k (L φ))⟫ =
        ⟪J K (A k (u t)), J K (L φ)⟫ := (hAdj k (u t) (L φ)).symm
    have h₂ (t : ℝ) := hTransport k (u t) φ
    have hSource (t : ℝ) : dt k t (L φ) =
        F t (A k (L φ)) + ⟪J K (u t), J K (L (phaseTransportCore (Ac k φ)))⟫ := by
      change F t (A k (L φ)) - ⟪S k (u t), J K (L φ)⟫ = _
      exact congrArg (F t (A k (L φ)) + ·) (h₂ t).symm
    change -(∫ t in Ioo 0 T, ⟪J K (A k (u t)), J K (L φ)⟫ * deriv η t) =
      η 0 * ⟪AH k u₀, J K (L φ)⟫ + ∫ t in Ioo 0 T, dt k t (L φ) * η t
    have hLeft : (∫ t in Ioo 0 T, ⟪J K (A k (u t)), J K (L φ)⟫ * deriv η t) =
        ∫ t in Ioo 0 T, ⟪J K (u t), J K (A k (L φ))⟫ * deriv η t :=
      integral_congr_ae (ae_of_all _ fun t => congrArg (· * deriv η t) (h₁ t).symm)
    rw [hLeft]
    simp_rw [hSource]
    exact h
  have hdt (k : ℕ) : MemLp (dt k) 2 (volume.restrict (Ioo 0 T)) :=
    (((ContinuousLinearMap.compL ℝ (W K) (W K) ℝ).flip (A k)).comp_memLp' hF).sub
      ((G.j.comp (S k)).comp_memLp' hu)
  have hw (k : ℕ) : G.MemW 0 T 2 2 (fun t => A k (u t)) (dt k) :=
    G.memW_of_forall_weak_initial hT hDense one_le_two one_le_two ((A k).comp_memLp' hu)
      (hdt k) (AH k u₀) (hTest k)
  have h0 (k : ℕ) : G.continuousRep 0 T (fun t => A k (u t)) 0 = AH k u₀ :=
    (hw k).continuousRep_left_eq_of_forall_weak_initial hT hDense (AH k u₀) (hTest k)
  exact energy_eq_of_regularized_memW G hT A A AH (fun k => G.j.comp (S k)) u₀
    hBound hAA hA hAH (fun k w => hSkew k w) hu hF hw h0
/-- If a collision graph component solves the weak transport equation with a square-integrable graph
dual source, its phase energy obeys the integrated balance obtained by testing with the component
itself: `‖h(t)‖² = ‖h(0)‖² + 2 ∫₀ᵗ F(h)`. -/
theorem hardComponentEnergy_eq {K : CollisionKernel 3} {s γ T : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hT : 0 < T) (u₀ : H)
    {u : ℝ → W K} {F : ℝ → StrongDual ℝ (W K)}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hEq : ∀ φ : X, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ t, T ≤ t → η t = 0) →
      let L := hK.smoothGraphLinear 0 0 0;
      -(∫ t in Ioo 0 T, ⟪J K (u t), J K (L φ)⟫ * deriv η t) =
        η 0 * ⟪u₀, J K (L φ)⟫ + ∫ t in Ioo 0 T,
          (F t (L φ) + ⟪J K (u t), J K (L (phaseTransportCore φ))⟫) * η t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖J K (u t)‖ ^ 2 =
      ‖u₀‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (u τ) := by
  let b (n : ℕ) := bumpOfRadius V (1 / ((n : ℝ) + 1))
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => (bumpOfRadius_rOut (by positivity)).symm
  let A (n : ℕ) := transportRegularization hK n (b n)
  let AH (n : ℕ) := transportRegularizationL2 n (b n)
  let S (n : ℕ) := (regularizedTransportL2 n (b n)).comp (J K)
  let Ac (n : ℕ) := transportRegularizationCore n (b n)
  obtain ⟨C, hC⟩ := exists_norm_plainVelocityCutoff_le hK
  have hC₀ := (norm_nonneg _).trans (hC 0)
  have hBound (n : ℕ) (w : W K) : ‖A n w‖ ≤ C * ‖w‖ :=
    (norm_positionMollifier_le (b n) (plainVelocityCutoff hK n w)).trans
      ((plainVelocityCutoff hK n).le_of_opNorm_le (hC n) w)
  have hA (w : W K) : Tendsto (fun n => A n w) atTop (𝓝 w) :=
    ContinuousLinearMap.tendsto_apply_apply_of_norm_le (T' := ContinuousLinearMap.id ℝ (W K))
      (fun n => (positionMollifier K (b n)).opNorm_le_bound zero_le_one
        (fun v => by simpa only [one_mul] using norm_positionMollifier_le (b n) v))
      (tendsto_plainVelocityCutoff hK w) (tendsto_positionMollifier w hb)
  have hAH : Tendsto (fun n => AH n u₀) atTop (𝓝 u₀) :=
    ContinuousLinearMap.tendsto_apply_apply_of_norm_le (T' := ContinuousLinearMap.id ℝ H)
      (fun n => (positionConvolutionL2 ((b n).normed volume)
        (b n).integrable_normed).opNorm_le_bound zero_le_one
          (fun v => by simpa only [one_mul] using norm_positionMollifierL2_le (b n) v))
      (tendsto_phaseVelocityCutoffL2 u₀) (tendsto_positionMollifierL2 u₀ hb)
  have hAA (w : W K) : Tendsto (fun n => A n (A n w)) atTop (𝓝 w) :=
    ContinuousLinearMap.tendsto_apply_apply_of_norm_le (T' := ContinuousLinearMap.id ℝ (W K))
      (fun n => (A n).opNorm_le_bound hC₀ (hBound n)) (hA w) (hA w)
  refine hardComponentEnergy_eq_of_testRegularization hK hT u₀ hu hF hEq
    A AH S Ac (fun n => transportRegularization_smoothGraphLinear hK n (b n))
    ?_ ?_ ?_ ?_ (C := C * C) ?_ hAA hA hAH
  · intro n w z
    simpa only [A, plainFieldL2_transportRegularization] using
      inner_transportRegularizationL2 n (b n) (J K w) (J K z)
  · intro n φ
    simpa only [A, AH, plainFieldL2_transportRegularization] using
      inner_transportRegularizationL2 n (b n) u₀ (J K (hK.smoothGraphLinear 0 0 0 φ))
  · intro n w φ
    dsimp only [Ac, S, ContinuousLinearMap.comp_apply]
    rw [← regularizedTransportL2_smoothGraphLinear hK]
    have he := inner_regularizedTransportL2 n (b n) (J K w)
      (J K (hK.smoothGraphLinear 0 0 0 φ))
    simpa only [neg_neg] using (congrArg Neg.neg he).symm
  · intro n w
    simpa only [A, S, ContinuousLinearMap.comp_apply, plainFieldL2_transportRegularization] using
      inner_regularizedTransportL2_diagonal n (b n) (J K w)
  · intro n w
    rw [mul_assoc]
    exact (hBound n _).trans (mul_le_mul_of_nonneg_left (hBound n w) hC₀)
end KineticTheory.Boltzmann.AMUXY.AA
