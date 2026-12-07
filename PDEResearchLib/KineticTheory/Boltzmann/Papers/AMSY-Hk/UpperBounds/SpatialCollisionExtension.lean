import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollisionComplex

/-! # The collision pairing on completed velocity spaces for Proposition 3.4 -/

open Filter MeasureTheory PDEResLib
open scoped NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ

/-- The real-linear inclusion of complex Schwartz functions into the weighted velocity Sobolev
space. -/
private def schwartzWeightedLinear (s w : ℝ) : S →ₗ[ℝ] H s w 2 where
  toFun := WeightedBesselPotentialSpace.ofSchwartz
  map_add' x y := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    simp only [WeightedBesselPotentialSpace.toDistribution_add,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz, map_add]
  map_smul' r x := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    simp only [WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
      RCLike.real_smul_eq_coe_smul (K := ℂ), WeightedBesselPotentialSpace.toDistribution_smul,
      RingHom.id_apply, map_smul]

/-- `schwartzWeightedLinear s w` has dense range. -/
private theorem denseRange_schwartzWeightedLinear (s w : ℝ) :
    DenseRange (schwartzWeightedLinear s w) :=
  WeightedBesselPotentialSpace.denseRange_ofSchwartz ENNReal.ofNat_ne_top

/-- Inclusion at a lowered Sobolev order and lowered weight, used for the
weak norms in the spatial collision estimate. -/
def spatialCollisionWeakInclusion {s t w v : ℝ} (hst : s ≤ t) (hwv : w ≤ v) :
    H t v 2 →L[ℂ] H s w 2 :=
  (WeightedBesselPotentialSpace.inclusion ℂ hst).comp
    (WeightedBesselPotentialSpace.inclusionWeight ℂ hwv)

/-- If `s ≤ t` and `w ≤ v`, then `(spatialCollisionWeakInclusion hst hwv u).toDistribution` equals
`u.toDistribution`. -/
@[simp]
theorem toDistribution_spatialCollisionWeakInclusion {s t w v : ℝ}
    (hst : s ≤ t) (hwv : w ≤ v) (u : H t v 2) :
    (spatialCollisionWeakInclusion hst hwv u).toDistribution = u.toDistribution := by
  simp only [spatialCollisionWeakInclusion, ContinuousLinearMap.comp_apply,
    WeightedBesselPotentialSpace.toDistribution_inclusion,
    WeightedBesselPotentialSpace.toDistribution_inclusionWeight]

/-- If `s ≤ t` and `w ≤ v`, then `spatialCollisionWeakInclusion hst hwv (schwartzWeightedLinear t
v φ)` equals `schwartzWeightedLinear s w φ`. -/
private theorem spatialCollisionWeakInclusion_schwartz {s t w v : ℝ}
    (hst : s ≤ t) (hwv : w ≤ v) (φ : S) :
    spatialCollisionWeakInclusion hst hwv (schwartzWeightedLinear t v φ) =
      schwartzWeightedLinear s w φ := by
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [toDistribution_spatialCollisionWeakInclusion]
  exact (WeightedBesselPotentialSpace.toDistribution_ofSchwartz (m := t) (ℓ := v) φ).trans
    (WeightedBesselPotentialSpace.toDistribution_ofSchwartz (m := s) (ℓ := w) φ).symm

set_option maxHeartbeats 1700000 in
/-- The Fourier-mode velocity pairing extends continuously to the Sobolev
inputs of Proposition 3.4, with the two weak norms retained separately. -/
theorem exists_weightedCollisionFourierTest_extension {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k) :
    let d := k + γ / 2
    let e := d + 2 * s
    let Y₁ : H s d 2 →L[ℂ] H 0 k 2 := spatialCollisionWeakInclusion hs₀.le (by dsimp [d]; linarith)
    let Y₂ : H s e 2 →L[ℂ] H 0 k 2 := spatialCollisionWeakInclusion hs₀.le
      (by dsimp [e, d]; linarith)
    let D₂ : H s e 2 →L[ℂ] H s d 2 := spatialCollisionWeakInclusion le_rfl
      (by dsimp [e]; linarith)
    ∃ A : ℝ, 0 ≤ A ∧ ∃ Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ,
      (∀ f g h, ‖Q f g h‖ ≤
        A * (‖Y₁ f‖ * (‖D₂ g‖ + ‖g‖) + ‖f‖ * ‖Y₂ g‖) * ‖h‖) ∧
      ∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K k f g h := by
  intro d e Y₁ Y₂ D₂
  obtain ⟨A, hA, hb⟩ := exists_norm_weightedCollisionFourierTest_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  have hk₀ : 0 ≤ k := by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  obtain ⟨P, hP⟩ := exists_weightedCollisionFourierTest_trilinear hK hfwd hs₀ hs hγ hk₀ hkin
  let j₁ := schwartzWeightedLinear s d
  let j₂ := schwartzWeightedLinear s e
  let j₀ := schwartzWeightedLinear 0 k
  have hy₁ (f : S) : Y₁ (j₁ f) = j₀ f := spatialCollisionWeakInclusion_schwartz _ _ f
  have hy₂ (g : S) : Y₂ (j₂ g) = j₀ g := spatialCollisionWeakInclusion_schwartz _ _ g
  have hd₂ (g : S) : D₂ (j₂ g) = j₁ g := spatialCollisionWeakInclusion_schwartz _ _ g
  have hb' (f g h : S) :
      ‖P f g h‖ ≤ A * (‖Y₁ (j₁ f)‖ * (‖D₂ (j₂ g)‖ + ‖j₂ g‖) +
        ‖j₁ f‖ * ‖Y₂ (j₂ g)‖) * ‖j₁ h‖ := by
    rw [hP, hy₁, hy₂, hd₂]
    exact hb f g h
  let M := A * (‖Y₁‖ * (‖D₂‖ + 1) + ‖Y₂‖)
  have hM : 0 ≤ M := by unfold M; positivity
  have hfBound (f : H s d 2) (g : H s e 2) :
      A * (‖Y₁ f‖ * (‖D₂ g‖ + ‖g‖) + ‖f‖ * ‖Y₂ g‖) ≤ M * ‖f‖ * ‖g‖ := by
    have hy := ContinuousLinearMap.le_opNorm Y₁ f
    have hd := ContinuousLinearMap.le_opNorm D₂ g
    have hg := ContinuousLinearMap.le_opNorm Y₂ g
    calc
      _ ≤ A * ((‖Y₁‖ * ‖f‖) * (‖D₂‖ * ‖g‖ + ‖g‖) + ‖f‖ * (‖Y₂‖ * ‖g‖)) := by gcongr
      _ = _ := by unfold M; ring
  have hj₁ : DenseRange j₁ := denseRange_schwartzWeightedLinear s d
  have hj₂ : DenseRange j₂ := denseRange_schwartzWeightedLinear s e
  obtain ⟨Q, _, hQ⟩ := exists_extend_trilinear_of_bound P j₁ j₂ j₁ hj₁ hj₂ hj₁ hM
    (fun f g h => (hb' f g h).trans
      (mul_le_mul_of_nonneg_right (hfBound (j₁ f) (j₂ g)) (norm_nonneg _)))
  refine ⟨A, hA, Q, fun f g h => ?_, fun f g h => (hQ f g h).trans (hP f g h)⟩
  have cont (u : H s d 2) (v : H s e 2) (w : H s d 2) :
      Continuous (fun f : H s d 2 => ‖Q f v w‖) :=
    ((Q.continuous.clm_apply continuous_const).clm_apply continuous_const).norm
  refine hj₁.induction_on f (isClosed_le (cont f g h) (by fun_prop)) fun f' => ?_
  refine hj₂.induction_on g
    (isClosed_le ((Q (j₁ f')).continuous.clm_apply continuous_const).norm (by fun_prop))
    fun g' => ?_
  refine hj₁.induction_on h
    (isClosed_le (Q (j₁ f') (j₂ g')).continuous.norm (by fun_prop)) fun h' => ?_
  rw [hQ]
  exact hb' f' g' h'

/-- If `s ≤ t` and `w ≤ v`, then the norm of `schwartzWeightedLinear s w f` is bounded above by
`‖spatialCollisionWeakInclusion hst hwv‖ * ‖schwartzWeightedLinear t v f‖`. -/
private theorem norm_schwartzWeightedLinear_le {s t w v : ℝ}
    (hst : s ≤ t) (hwv : w ≤ v) (f : S) :
    ‖schwartzWeightedLinear s w f‖ ≤
      ‖spatialCollisionWeakInclusion hst hwv‖ * ‖schwartzWeightedLinear t v f‖ := by
  rw [← spatialCollisionWeakInclusion_schwartz hst hwv f]
  exact (spatialCollisionWeakInclusion hst hwv).le_opNorm _

/-- The weighted collision core bound follows from the norms of the velocity inclusion operators.
-/
private theorem weightedL2_collision_core_bound {s k d e A : ℝ}
    (hs : 0 ≤ s) (hkd : k ≤ d) (hke : k ≤ e) (hde : d ≤ e) (hA : 0 ≤ A)
    (f g v : S) :
    let N (t w : ℝ) (u : S) := ‖schwartzWeightedLinear t w u‖
    let I₁ := spatialCollisionWeakInclusion (show (0 : ℝ) ≤ 0 from le_rfl) hkd
    let I₂ := spatialCollisionWeakInclusion hs hke
    let I₃ := spatialCollisionWeakInclusion (show s ≤ s from le_rfl) hde
    A * (N 0 k f * (N s d g + N s e g) + N 0 d f * N 0 k g) * N s d v ≤
      A * (‖I₁‖ * (‖I₃‖ + 1) + ‖I₂‖) * N 0 d f * N s e g * N s d v := by
  intro N I₁ I₂ I₃
  have h₁ : N 0 k f ≤ ‖I₁‖ * N 0 d f := norm_schwartzWeightedLinear_le le_rfl hkd f
  have h₂ : N 0 k g ≤ ‖I₂‖ * N s e g := norm_schwartzWeightedLinear_le hs hke g
  have h₃ : N s d g ≤ ‖I₃‖ * N s e g := norm_schwartzWeightedLinear_le le_rfl hde g
  calc
    _ ≤ A * ((‖I₁‖ * N 0 d f) * (‖I₃‖ * N s e g + N s e g) +
        N 0 d f * (‖I₂‖ * N s e g)) * N s d v := by
      dsimp only [N] at *
      gcongr
    _ = _ := by ring

/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "J" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

/-- If `0 ≤ B` and `∀ f g v, ‖P f g v‖ ≤ B * ‖J 0 d f‖ * ‖J s e g‖ * ‖J s d v‖`, then there exists
`Q : Hᵣ 0 d →L[ℝ] Hᵣ s e →L[ℝ] Hᵣ s d →L[ℝ] ℂ` such that for every `f g h : 𝓢(V, ℝ)`, `Q (J 0 d f)
(J s e g) (J s d h)` equals `P f g h`. -/
private theorem exists_extend_real_schwartz_trilinear {s d e : ℝ} {B : ℝ}
    (P : 𝓢(V, ℝ) →ₗ[ℝ] 𝓢(V, ℝ) →ₗ[ℝ] 𝓢(V, ℝ) →ₗ[ℝ] ℂ)
    (hB : 0 ≤ B) (h : ∀ f g v, ‖P f g v‖ ≤ B * ‖J 0 d f‖ * ‖J s e g‖ * ‖J s d v‖) :
    ∃ Q : Hᵣ 0 d →L[ℝ] Hᵣ s e →L[ℝ] Hᵣ s d →L[ℝ] ℂ,
      ∀ f g h : 𝓢(V, ℝ), Q (J 0 d f) (J s e g) (J s d h) = P f g h := by
  have hj (t w : ℝ) : DenseRange (J t w) :=
    WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ t w
  obtain ⟨Q, _, hQ⟩ := exists_extend_trilinear_of_bound P (J 0 d) (J s e) (J s d)
    (hj 0 d) (hj s e) (hj s d) hB h
  exact ⟨Q, hQ⟩

/-- The collision pairing on real Schwartz velocity tests is bounded by the product of three
weighted Sobolev norms. -/
private theorem exists_real_weightedL2_collision_bound {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k) :
    let d := k + γ / 2
    let e := d + 2 * s
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f g v : 𝓢(V, ℝ),
      ‖weakCollision K f g ((weightedSchwartzCLM k (weightedSchwartzCLM k v))
          |>.postcompCLM Complex.ofRealCLM)‖ ≤ B * ‖J 0 d f‖ * ‖J s e g‖ * ‖J s d v‖ := by
  intro d e
  obtain ⟨A, hA, h⟩ :=
    exists_norm_weakCollision_spatial_weightedL2_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  let I₁ : H 0 d 2 →L[ℂ] H 0 k 2 := spatialCollisionWeakInclusion le_rfl (by dsimp [d]; linarith)
  let I₂ : H s e 2 →L[ℂ] H 0 k 2 :=
    spatialCollisionWeakInclusion hs₀.le (by dsimp [e, d]; linarith)
  let I₃ : H s e 2 →L[ℂ] H s d 2 :=
    spatialCollisionWeakInclusion le_rfl (by dsimp [e]; linarith)
  let B := A * (‖I₁‖ * (‖I₃‖ + 1) + ‖I₂‖)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B, hB, fun f g v => ?_⟩
  refine (h f g v).trans ?_
  let C (u : 𝓢(V, ℝ)) := u.postcompCLM Complex.ofRealCLM
  have hx := weightedL2_collision_core_bound hs₀.le (show k ≤ d by dsimp [d]; linarith)
    (show k ≤ e by dsimp [e, d]; linarith) (show d ≤ e by dsimp [e]; linarith) hA (C f) (C g) (C v)
  simpa only [B, C, schwartzWeightedLinear, LinearMap.coe_mk, AddHom.coe_mk,
    WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ] using hx

/-- The continuous real collision form for the velocity spaces of (7.10). -/
structure RealWeightedCollisionForm (K : CollisionKernel 3) (s γ k : ℝ) where
  /-- The continuous real trilinear collision pairing of the three weighted velocity spaces, with
  complex values. -/
  pairing : Hᵣ 0 (k + γ / 2) →L[ℝ] Hᵣ s (k + γ / 2 + 2 * s) →L[ℝ]
    Hᵣ s (k + γ / 2) →L[ℝ] ℂ
  /-- `pairing (J 0 (k + γ / 2) f) (J s (k + γ / 2 + 2 * s) g) (J s (k + γ / 2) h)` equals
  `weakCollision K f g ((weightedSchwartzCLM k (weightedSchwartzCLM k h)) |>.postcompCLM
  Complex.ofRealCLM)`. -/
  agrees (f g h : 𝓢(V, ℝ)) :
    pairing (J 0 (k + γ / 2) f) (J s (k + γ / 2 + 2 * s) g) (J s (k + γ / 2) h) =
      weakCollision K f g ((weightedSchwartzCLM k (weightedSchwartzCLM k h))
        |>.postcompCLM Complex.ofRealCLM)

/-- On the viscous velocity domain, the real continuous collision form
only requires a weighted Lebesgue norm in the frozen slot. The weight
commutator keeps the partner-weight term at order zero. -/
theorem exists_weightedCollision_real_weightedL2_extension {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k) :
    Nonempty (RealWeightedCollisionForm K s γ k) := by
  let d := k + γ / 2
  let e := d + 2 * s
  have hk₀ : 0 ≤ k := by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  obtain ⟨B, hB, h⟩ := exists_real_weightedL2_collision_bound hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  obtain ⟨P, hP⟩ := exists_weighted_schwartzCollision_trilinear hK hfwd hs₀ hs hγ hk₀ hkin
  have hBound (f g v : 𝓢(V, ℝ)) : ‖P f g v‖ ≤ B * ‖J 0 d f‖ * ‖J s e g‖ * ‖J s d v‖ :=
    (congrArg norm (hP f g v)).symm ▸ h f g v
  obtain ⟨Q, hQ⟩ := exists_extend_real_schwartz_trilinear P hB hBound
  exact ⟨⟨Q, fun f g v => (hQ f g v).trans (hP f g v)⟩⟩

/-- The velocity collision pairing of two viscous arguments extends
continuously with only the order-zero weight in the frozen argument. -/
theorem exists_weightedCollisionFourierTest_viscous_extension {K : CollisionKernel 3}
    {s γ w r : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hkin : ∀ q ≥ 0, K.kin q = q ^ γ)
    (hr : 3 / 2 + γ + 2 * s < r) (hw : r ≤ w) :
    ∃ Q : H 0 w 2 →L[ℝ] H 1 (w + r) 2 →L[ℝ] H 1 (w + r) 2 →L[ℝ] ℂ,
      ∀ F f h : S, Q (WeightedBesselPotentialSpace.ofSchwartz F)
        (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K w F f h := by
  have hw₀ : 0 ≤ w := by linarith
  obtain ⟨A, hA, hbound⟩ :=
    exists_norm_weightedCollisionFourierTest_viscous_le hK hfwd hs₀ hs hγ hkin hr hw
  obtain ⟨P, hP⟩ := exists_weightedCollisionFourierTest_trilinear hK hfwd hs₀ hs hγ hw₀ hkin
  let J₀ := schwartzWeightedLinear 0 w
  let J₁ := schwartzWeightedLinear 1 (w + r)
  have hB (F f h : S) : ‖P F f h‖ ≤ A * ‖J₀ F‖ * ‖J₁ f‖ * ‖J₁ h‖ := by
    rw [hP]
    exact hbound F f h
  obtain ⟨Q, _, hQ⟩ := exists_extend_trilinear_of_bound P J₀ J₁ J₁
    (denseRange_schwartzWeightedLinear 0 w) (denseRange_schwartzWeightedLinear 1 (w + r))
    (denseRange_schwartzWeightedLinear 1 (w + r)) hA hB
  exact ⟨Q, fun F f h => (hQ F f h).trans (hP F f h)⟩

/-- The collision form and its angular truncations on the velocity spaces
used in (7.10), with convergence on their common Schwartz core. -/
theorem exists_weightedCollisionFourierTest_angularTruncations {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k) :
    let d := k + γ / 2
    let e := d + 2 * s
    let VForm := H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ
    ∃ Q : VForm, ∃ U : ℝ → VForm,
      ∀ f g h : S,
        Q (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz g)
          (WeightedBesselPotentialSpace.ofSchwartz h) = weightedCollisionFourierTest K k f g h ∧
        (∀ ε, U ε (WeightedBesselPotentialSpace.ofSchwartz f)
          (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
            weightedCollisionFourierTest (K.angularTruncation ε) k f g h) ∧
        Tendsto (fun ε => U ε (WeightedBesselPotentialSpace.ofSchwartz f)
          (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h))
          (𝓝[>] 0) (𝓝 (Q (WeightedBesselPotentialSpace.ofSchwartz f)
            (WeightedBesselPotentialSpace.ofSchwartz g)
            (WeightedBesselPotentialSpace.ofSchwartz h))) := by
  intro d e VForm
  obtain ⟨_, _, Q, _, hQ⟩ :=
    exists_weightedCollisionFourierTest_extension hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  have hex (ε : ℝ) : ∃ U : VForm, ∀ f g h : S,
      U (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz g)
          (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest (K.angularTruncation ε) k f g h := by
    obtain ⟨_, _, U, _, hU⟩ := exists_weightedCollisionFourierTest_extension
      (hK.angularTruncation ε) (hfwd.angularTruncation ε) hk hkin hs₀ hs hγ hγ₁ hw
    exact ⟨U, hU⟩
  choose U hU using hex
  refine ⟨Q, U, fun f g h => ⟨hQ f g h, fun ε => hU ε f g h, ?_⟩⟩
  simp_rw [hQ f g h, hU _ f g h]
  exact tendsto_weightedCollisionFourierTest_angularTruncation hK hs₀.le hs hγ hk hkin f g h

end KineticTheory.Boltzmann.AMSY
