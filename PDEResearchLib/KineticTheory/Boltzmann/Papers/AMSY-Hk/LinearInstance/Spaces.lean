import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.InviscidExistence

/-! # The real trial space for the forward polynomial equation

The viscous velocity regularity is that of AMSY (7.10). The graph norm also controls
one spatial derivative of each second-order spatial component at its assigned weight.
-/

open MeasureTheory PDEResLib Set
open scoped ENNReal NNReal PDEResLib.TorusSobolev

set_option synthInstance.maxHeartbeats 150000

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Ordered coordinate pairs indexing distinct second-order partial derivatives in dimension
three. -/
private abbrev SecondIndex := {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}
/-- The real weighted jet space `WeightedJet.realSubmodule s m k`. -/
local notation "H[" s "," m "," k "]" => WeightedJet.realSubmodule s m k

/-- The extra derivatives have the velocity weight of the second-order components
of the space in (7.10). -/
abbrev ForwardSpatialDerivatives (m₀ : ℝ≥0) (k : ℝ) :=
  PiLp 2 (fun _ : SecondIndex × Fin 3 => PhaseL2 1 (k + 3 * m₀ - m₀ * 2))

/-- Ambient Hilbert product for the additional derivatives in the viscous trial space. -/
abbrev ForwardTrialAmbient (m₀ : ℝ≥0) (k : ℝ) :=
  WithLp 2 (WeightedJet 1 m₀ (k + 3 * m₀) × ForwardSpatialDerivatives m₀ k)

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The selected Fourier coefficient of the base jet in the ambient forward trial space. -/
private def forwardBaseFourier (m₀ : ℝ≥0) (k : ℝ) (ij : SecondIndex) (n : Modes) :
    ForwardTrialAmbient m₀ k →L[ℂ]
      WeightedBesselPotentialSpace (Vel 3) ℂ 1 (k + 3 * m₀ - m₀ * 2) 2 :=
  let L := WithLp.fstL 2 ℂ (WeightedJet 1 m₀ (k + 3 * m₀)) (ForwardSpatialDerivatives m₀ k)
  let A := WeightedJet.component (s := 1) (m₀ := m₀) (k := k + 3 * m₀) (some (.inr ij))
  (phaseFourierCoeff 1 (derivativeWeight m₀ (k + 3 * m₀) (some (.inr ij))) n).comp (A.comp L)

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The selected Fourier coefficient of the additional spatial derivative in the ambient trial
space. -/
private def forwardExtraFourier (m₀ : ℝ≥0) (k : ℝ) (ij : SecondIndex) (i : Fin 3) (n : Modes) :
    ForwardTrialAmbient m₀ k →L[ℂ]
      WeightedBesselPotentialSpace (Vel 3) ℂ 1 (k + 3 * m₀ - m₀ * 2) 2 :=
  (phaseFourierCoeff 1 _ n).comp ((PiLp.proj 2 (𝕜 := ℂ) _ (ij, i)).comp
    (WithLp.sndL 2 ℂ _ _))

/-- Coefficient identities defining the extra derivatives as a closed Hilbert graph. -/
def forwardSpatialGraph (m₀ : ℝ≥0) (k : ℝ) : Submodule ℂ (ForwardTrialAmbient m₀ k) :=
  ⨅ (ij : SecondIndex) (i : Fin 3) (n : Modes),
    (forwardExtraFourier m₀ k ij i n -
      (SpatialDerivative.symbol (some (.inl i)) n) • forwardBaseFourier m₀ k ij n).ker

/-- `(forwardSpatialGraph m₀ k : Set (ForwardTrialAmbient m₀ k))` is closed. -/
theorem isClosed_forwardSpatialGraph (m₀ : ℝ≥0) (k : ℝ) :
    IsClosed (forwardSpatialGraph m₀ k : Set (ForwardTrialAmbient m₀ k)) := by
  unfold forwardSpatialGraph
  simp only [Submodule.coe_iInf]
  exact isClosed_iInter fun ij => isClosed_iInter fun i => isClosed_iInter fun n =>
    (forwardExtraFourier m₀ k ij i n -
      (SpatialDerivative.symbol (some (.inl i)) n) • forwardBaseFourier m₀ k ij n).isClosed_ker

/-- The normed vector space structure over `ℝ` on `ForwardTrialAmbient m₀ k`. -/
local instance forwardTrialAmbientRealNormedSpace (m₀ : ℝ≥0) (k : ℝ) :
    NormedSpace ℝ (ForwardTrialAmbient m₀ k) := NormedSpace.restrictScalars ℝ ℂ _

/-- The inner product space structure over `ℝ` on `ForwardTrialAmbient m₀ k`. -/
local instance forwardTrialAmbientInner (m₀ : ℝ≥0) (k : ℝ) :
    InnerProductSpace ℝ (ForwardTrialAmbient m₀ k) :=
  InnerProductSpace.rclikeToReal ℂ _

set_option maxHeartbeats 625000 in
/-- The real forward trial space is the part of the graph with real first component.
The graph equation determines all the additional components from that first component. -/
def forwardTrialSubmodule (m₀ : ℝ≥0) (k : ℝ) : Submodule ℝ (ForwardTrialAmbient m₀ k) where
  carrier := {u | u ∈ forwardSpatialGraph m₀ k ∧ (WithLp.ofLp u).1.IsReal}
  zero_mem' := ⟨(forwardSpatialGraph m₀ k).zero_mem, WeightedJet.isReal_zero 1 m₀ _⟩
  add_mem' hu hv := ⟨(forwardSpatialGraph m₀ k).add_mem hu.1 hv.1, hu.2.add hv.2⟩
  smul_mem' r u hu := by
    change (r : ℂ) • u ∈ forwardSpatialGraph m₀ k ∧ ((r : ℂ) • (WithLp.ofLp u).1).IsReal
    exact ⟨(forwardSpatialGraph m₀ k).smul_mem (r : ℂ) hu.1, hu.2.real_smul r⟩

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- `(forwardTrialSubmodule m₀ k : Set (ForwardTrialAmbient m₀ k))` is closed. -/
theorem isClosed_forwardTrialSubmodule (m₀ : ℝ≥0) (k : ℝ) :
    IsClosed (forwardTrialSubmodule m₀ k : Set (ForwardTrialAmbient m₀ k)) := by
  exact (isClosed_forwardSpatialGraph m₀ k).inter
    ((WeightedJet.isClosed_isReal 1 m₀ (k + 3 * m₀)).preimage
      (WithLp.fstL 2 ℂ _ _).continuous)

/-- The forward trial space, realized as the subspace satisfying the derivative compatibility
conditions. -/
abbrev ForwardTrialSpace (m₀ : ℝ≥0) (k : ℝ) := ↥(forwardTrialSubmodule m₀ k)

/-- The normed additive group structure on `ForwardTrialSpace m₀ k`. -/
instance (priority := 4000) forwardTrialNorm (m₀ : ℝ≥0) (k : ℝ) :
    NormedAddCommGroup (ForwardTrialSpace m₀ k) :=
  (forwardTrialSubmodule m₀ k).normedAddCommGroup

/-- The seminormed additive group structure on `ForwardTrialSpace m₀ k`. -/
instance (priority := 4000) forwardTrialSeminorm (m₀ : ℝ≥0) (k : ℝ) :
    SeminormedAddCommGroup (ForwardTrialSpace m₀ k) :=
  (forwardTrialSubmodule m₀ k).seminormedAddCommGroup

/-- The inner product space structure over `ℝ` on `ForwardTrialSpace m₀ k`. -/
instance (priority := 4000) forwardTrialInner (m₀ : ℝ≥0) (k : ℝ) :
    InnerProductSpace ℝ (ForwardTrialSpace m₀ k) :=
  Submodule.innerProductSpace (forwardTrialSubmodule m₀ k)

/-- The normed vector space structure over `ℝ` on `ForwardTrialSpace m₀ k`. -/
instance (priority := 4000) forwardTrialScalar (m₀ : ℝ≥0) (k : ℝ) :
    NormedSpace ℝ (ForwardTrialSpace m₀ k) :=
  (forwardTrialInner m₀ k).toNormedSpace

/-- `ForwardTrialSpace m₀ k` is complete. -/
instance (m₀ : ℝ≥0) (k : ℝ) : CompleteSpace (ForwardTrialSpace m₀ k) :=
  (isClosed_forwardTrialSubmodule m₀ k).completeSpace_coe

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Forget the extra spatial derivatives while retaining the viscous velocity norm. -/
def forwardTrialToViscous (m₀ : ℝ≥0) (k : ℝ) :
    ForwardTrialSpace m₀ k →L[ℝ] H[1, m₀, k + 3 * m₀] :=
  let L := ((WithLp.fstL 2 ℂ (WeightedJet 1 m₀ (k + 3 * m₀))
    (ForwardSpatialDerivatives m₀ k)).restrictScalars ℝ).comp (forwardTrialSubmodule m₀ k).subtypeL
  L.codRestrict (WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀)) fun u => u.property.2

set_option maxHeartbeats 675000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The graph norm splits into the viscous norm and the extra derivative norm. -/
theorem norm_sq_forwardTrialSpace {m₀ : ℝ≥0} {k : ℝ} (u : ForwardTrialSpace m₀ k) :
    ‖u‖ ^ 2 = ‖forwardTrialToViscous m₀ k u‖ ^ 2 + ‖(WithLp.ofLp u.val).2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u.val

set_option maxHeartbeats 525000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- `forwardExtraFourier m₀ k ij i n u.val` equals `SpatialDerivative.symbol (some (.inl i)) n •
forwardBaseFourier m₀ k ij n u.val`. -/
theorem forwardExtraFourier_eq {m₀ : ℝ≥0} {k : ℝ} (u : ForwardTrialSpace m₀ k)
    (ij : SecondIndex) (i : Fin 3) (n : Modes) :
    forwardExtraFourier m₀ k ij i n u.val =
      SpatialDerivative.symbol (some (.inl i)) n • forwardBaseFourier m₀ k ij n u.val := by
  have h : u.val ∈ forwardSpatialGraph m₀ k := u.property.1
  have h₁ := (Submodule.mem_iInf _).mp h ij
  have h₂ := (Submodule.mem_iInf _).mp h₁ i
  exact sub_eq_zero.mp ((Submodule.mem_iInf _).mp h₂ n)

set_option maxHeartbeats 675000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- `forwardTrialToViscous m₀ k` is injective. -/
theorem forwardTrialToViscous_injective (m₀ : ℝ≥0) (k : ℝ) :
    Function.Injective (forwardTrialToViscous m₀ k) := by
  intro u v huv
  have hbase : (WithLp.ofLp u.val).1 = (WithLp.ofLp v.val).1 :=
    congrArg Subtype.val huv
  apply Subtype.ext
  apply (WithLp.ofLp_injective 2)
  refine Prod.ext hbase ?_
  apply PiLp.ext
  intro a
  apply phaseFourierCoeff_injective 1 (k + 3 * m₀ - m₀ * 2)
  funext n
  change forwardExtraFourier m₀ k a.1 a.2 n u.val =
    forwardExtraFourier m₀ k a.1 a.2 n v.val
  rw [forwardExtraFourier_eq, forwardExtraFourier_eq]
  exact congrArg (SpatialDerivative.symbol (some (.inl a.2)) n • ·)
    (congrArg ((phaseFourierCoeff 1 _ n).comp
      (WeightedJet.component (s := 1) (m₀ := m₀) (k := k + 3 * m₀) (some (.inr a.1)))) hbase)

set_option maxHeartbeats 725000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The ambient graph coordinates obtained from finitely many spatial coefficients. -/
def forwardFiniteFieldAmbient {m₀ : ℝ≥0} {k : ℝ} (A : Finset Modes)
    (v : WeightedJet 1 m₀ (k + 3 * m₀)) : ForwardTrialAmbient m₀ k :=
  let w := k + 3 * m₀ - m₀ * 2
  let c (ij : SecondIndex) (n : Modes) := phaseFourierCoeff 1 w n (v.component (some (.inr ij)))
  let B := WeightedBesselPotentialSpace (Vel 3) ℂ 1 w 2
  let U := (UnitAddTorus.isHilbertSum_mFourierModeLp (d := Fin 3) (H := B)).linearIsometryEquiv
  let a (ij : SecondIndex) (i : Fin 3) : lp (fun _ : Modes => B) 2 :=
    ∑ n ∈ A, lp.single 2 n (SpatialDerivative.symbol (some (.inl i)) n • c ij n)
  WithLp.toLp 2 (v, WithLp.toLp 2 fun (a' : SecondIndex × Fin 3) => U.symm (a a'.1 a'.2))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- `forwardFiniteFieldAmbient (m₀ := m₀) (k := k) A` is continuous. -/
theorem continuous_forwardFiniteFieldAmbient {m₀ : ℝ≥0} {k : ℝ} (A : Finset Modes) :
    Continuous (forwardFiniteFieldAmbient (m₀ := m₀) (k := k) A) := by
  let w := k + 3 * m₀ - m₀ * 2
  let B := WeightedBesselPotentialSpace (Vel 3) ℂ 1 w 2
  let U := (UnitAddTorus.isHilbertSum_mFourierModeLp (d := Fin 3) (H := B)).linearIsometryEquiv
  let E := WithLp.prodContinuousLinearEquiv 2 ℂ (WeightedJet 1 m₀ (k + 3 * m₀))
    (ForwardSpatialDerivatives m₀ k)
  have h (q : SecondIndex × Fin 3) :
      Continuous (fun v : WeightedJet 1 m₀ (k + 3 * m₀) => U.symm
        (∑ n ∈ A, lp.single 2 n (SpatialDerivative.symbol (some (.inl q.2)) n •
          phaseFourierCoeff 1 w n (v.component (some (.inr q.1)))))) := by
    refine U.symm.continuous.comp (continuous_finsetSum _ fun n _ => ?_)
    let D := WeightedJet.component (s := 1) (m₀ := m₀) (k := k + 3 * m₀) (some (.inr q.1))
    exact (lp.singleContinuousLinearMap ℂ (fun _ : Modes => B) 2 n).continuous.comp
      (((phaseFourierCoeff 1 w n).continuous.comp D.continuous).const_smul
        (SpatialDerivative.symbol (some (.inl q.2)) n))
  exact E.symm.continuous.comp (continuous_id.prodMk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi h)))

set_option maxHeartbeats 675000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Finite spatial support gives the graph conditions for the field. -/
theorem forwardFiniteFieldAmbient_mem {m₀ : ℝ≥0} {k : ℝ}
    (v : H[1, m₀, k + 3 * m₀]) (A : Finset Modes)
    (hA : ∀ n ∉ A, phaseFourierCoeff 1 (derivativeWeight m₀ (k + 3 * m₀) none) n
      (v.val.component none) = 0) :
    forwardFiniteFieldAmbient A v.val ∈ forwardTrialSubmodule m₀ k := by
  classical
  let w := k + 3 * m₀ - m₀ * 2
  let c (ij : SecondIndex) (n : Modes) :=
    phaseFourierCoeff 1 w n (v.val.component (some (.inr ij)))
  let B := WeightedBesselPotentialSpace (Vel 3) ℂ 1 w 2
  let U := (UnitAddTorus.isHilbertSum_mFourierModeLp (d := Fin 3) (H := B)).linearIsometryEquiv
  let a (ij : SecondIndex) (i : Fin 3) : lp (fun _ : Modes => B) 2 :=
    ∑ n ∈ A, lp.single 2 n (SpatialDerivative.symbol (some (.inl i)) n • c ij n)
  let d (ij : SecondIndex) (i : Fin 3) : PhaseL2 1 w := U.symm (a ij i)
  let z := forwardFiniteFieldAmbient A v.val
  have hz : z ∈ forwardSpatialGraph m₀ k := by
    apply (Submodule.mem_iInf _).mpr
    intro ij
    apply (Submodule.mem_iInf _).mpr
    intro i
    apply (Submodule.mem_iInf _).mpr
    intro j
    apply sub_eq_zero.mpr
    change phaseFourierCoeff 1 w j (d ij i) =
      SpatialDerivative.symbol (some (.inl i)) j • c ij j
    change U (U.symm (a ij i)) j = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    change (∑ n ∈ A, lp.single 2 n (SpatialDerivative.symbol (some (.inl i)) n • c ij n)) j = _
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Finset.sum_pi_single]
    split_ifs with hj
    · rfl
    · have hzero : c ij j = 0 := by
        apply WeightedBesselPotentialSpace.toDistribution_injective
        have he := v.val.toDistribution_phaseFourierCoeff_component (some (.inr ij)) j
        rw [hA j hj, WeightedBesselPotentialSpace.toDistribution_zero, smul_zero] at he
        exact he.trans (WeightedBesselPotentialSpace.toDistribution_zero).symm
      rw [hzero, smul_zero]
  exact ⟨hz, v.property⟩

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Lift a finitely supported field to the graph without changing its viscous components. -/
theorem exists_forwardTrial_of_finite_support {m₀ : ℝ≥0} {k : ℝ}
    (v : H[1, m₀, k + 3 * m₀]) (A : Finset Modes)
    (hA : ∀ n ∉ A, phaseFourierCoeff 1 (derivativeWeight m₀ (k + 3 * m₀) none) n
      (v.val.component none) = 0) :
    ∃ u : ForwardTrialSpace m₀ k, forwardTrialToViscous m₀ k u = v :=
  ⟨⟨forwardFiniteFieldAmbient A v.val, forwardFiniteFieldAmbient_mem v A hA⟩, Subtype.ext rfl⟩

end KineticTheory.Boltzmann.AMSY
