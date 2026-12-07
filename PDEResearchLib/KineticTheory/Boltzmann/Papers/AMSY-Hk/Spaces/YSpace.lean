import PDEResearchLib.KineticTheory.Basic
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.TorusParsevalHilbert
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Torus.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.OrderEquivalence
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Real

/-! # Periodic spaces for the weighted local Boltzmann problem -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal Topology SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The spatial torus with normalized Haar measure. -/
abbrev Position := UnitAddTorus (Fin 3)

/-- Spatially square-integrable functions with values in the weighted velocity Sobolev space. -/
abbrev PhaseL2 (s w : ℝ) :=
  Lp (WeightedBesselPotentialSpace (Vel 3) ℂ s w 2) 2 (volume : Measure Position)

/-- Spatial derivatives of order at most two. The mixed second derivatives occur once,
as in the multi-index sum defining the norm in AMSY (1.6). -/
abbrev SpatialDerivative :=
  Option (Fin 3 ⊕ {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2})

/-- The order of the spatial derivative. -/
def SpatialDerivative.order : SpatialDerivative → ℕ
  | none => 0
  | some (.inl _) => 1
  | some (.inr _) => 2

/-- `a.order` is bounded above by `2`. -/
theorem SpatialDerivative.order_le_two (a : SpatialDerivative) : a.order ≤ 2 := by
  rcases a with _ | (i | ij) <;> simp [SpatialDerivative.order]

/-- The velocity weight for a derivative of order `a.order`. The paper's parameter
`l` corresponds to `k = m₀ * l`. -/
def derivativeWeight (m₀ : ℝ≥0) (k : ℝ) (a : SpatialDerivative) : ℝ :=
  k - m₀ * a.order

/-- The physical spatial derivative multiplier on the normalized unit torus. -/
def SpatialDerivative.symbol (a : SpatialDerivative) (n : Fin 3 → ℤ) : ℂ :=
  let coordinate (i : Fin 3) : ℂ := 2 * Real.pi * Complex.I * (n i : ℂ)
  match a with
  | none => 1
  | some (.inl i) => coordinate i
  | some (.inr ij) => coordinate ij.val.1 * coordinate ij.val.2

/-- The phase-space Fourier coefficient as a continuous linear map. -/
def phaseFourierCoeff (s w : ℝ) (n : Fin 3 → ℤ) :
    PhaseL2 s w →L[ℂ] WeightedBesselPotentialSpace (Vel 3) ℂ s w 2 :=
  let U := (UnitAddTorus.isHilbertSum_mFourierModeLp
    (d := Fin 3) (H := WeightedBesselPotentialSpace (Vel 3) ℂ s w 2)).linearIsometryEquiv
  LinearMap.mkContinuous
    { toFun := fun f => U f n
      map_add' := fun f g => by rw [map_add]; rfl
      map_smul' := fun c f => by rw [map_smul]; rfl }
    1 fun f => by
      change ‖U f n‖ ≤ 1 * ‖f‖
      simpa only [one_mul, U.norm_map] using lp.norm_apply_le_norm (by norm_num) (U f) n

/-- `phaseFourierCoeff s w n f` equals `UnitAddTorus.mFourierCoeff (⇑f) n`. -/
theorem phaseFourierCoeff_eq (s w : ℝ) (n : Fin 3 → ℤ) (f : PhaseL2 s w) :
    phaseFourierCoeff s w n f = UnitAddTorus.mFourierCoeff (⇑f) n :=
  UnitAddTorus.isHilbertSum_mFourierModeLp_linearIsometryEquiv_apply f n

/-- `(fun f : PhaseL2 s w => fun n => phaseFourierCoeff s w n f)` is injective. -/
theorem phaseFourierCoeff_injective (s w : ℝ) :
    Function.Injective (fun f : PhaseL2 s w => fun n => phaseFourierCoeff s w n f) := by
  let U := (UnitAddTorus.isHilbertSum_mFourierModeLp
    (d := Fin 3) (H := WeightedBesselPotentialSpace (Vel 3) ℂ s w 2)).linearIsometryEquiv
  intro f g h
  apply U.injective
  exact Subtype.ext h

/-- The weighted jet, with each spatial derivative in its own velocity weight. -/
abbrev PhaseJet (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :=
  PiLp 2 (fun a : SpatialDerivative => PhaseL2 s (derivativeWeight m₀ k a))

/-- The second-order weight is bounded above by each of the derivative weights. -/
theorem commonWeight_le (m₀ : ℝ≥0) (k : ℝ) (a : SpatialDerivative) :
    k - 2 * m₀ ≤ derivativeWeight m₀ k a := by
  have ha : (a.order : ℝ) ≤ 2 := by exact_mod_cast a.order_le_two
  unfold derivativeWeight
  exact sub_le_sub_left ((mul_le_mul_of_nonneg_left ha m₀.property).trans_eq (mul_comm _ _)) k

/-- The spatial Fourier coefficient of a jet component included at the common velocity weight. -/
private def jetCoeff (s : ℝ) (m₀ : ℝ≥0) (k : ℝ)
    (a : SpatialDerivative) (n : Fin 3 → ℤ) :
    PhaseJet s m₀ k →L[ℂ] WeightedBesselPotentialSpace (Vel 3) ℂ s (k - 2 * m₀) 2 :=
  (WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k a)).comp
    ((phaseFourierCoeff s (derivativeWeight m₀ k a) n).comp
      (PiLp.proj 2 (𝕜 := ℂ)
        (fun a : SpatialDerivative => PhaseL2 s (derivativeWeight m₀ k a)) a))

/-- The closed graph of the spatial derivatives at the assigned weights.
The coefficient identities impose the distributional derivative relations. -/
def weightedJetSubmodule (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : Submodule ℂ (PhaseJet s m₀ k) :=
  ⨅ (a : SpatialDerivative) (n : Fin 3 → ℤ),
    (jetCoeff s m₀ k a n - a.symbol n • jetCoeff s m₀ k none n).ker

/-- `(weightedJetSubmodule s m₀ k : Set (PhaseJet s m₀ k))` is closed. -/
theorem isClosed_weightedJetSubmodule (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    IsClosed (weightedJetSubmodule s m₀ k : Set (PhaseJet s m₀ k)) := by
  unfold weightedJetSubmodule
  simp only [Submodule.coe_iInf]
  change IsClosed (⋂ (a : SpatialDerivative) (n : Fin 3 → ℤ),
    ((jetCoeff s m₀ k a n - a.symbol n • jetCoeff s m₀ k none n).ker :
      Set (PhaseJet s m₀ k)))
  exact isClosed_iInter fun a => isClosed_iInter fun n =>
    (jetCoeff s m₀ k a n - a.symbol n • jetCoeff s m₀ k none n).isClosed_ker

/-- The weighted Sobolev jet space. At velocity order zero this is the complex version
of the paper's `Y_l`. At order `s` and weight `k + γ / 2` it is the space in (1.9). -/
abbrev WeightedJet (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) := ↥(weightedJetSubmodule s m₀ k)

/-- `WeightedJet s m₀ k` is complete. -/
instance instCompleteWeightedJet (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    CompleteSpace (WeightedJet s m₀ k) :=
  (isClosed_weightedJetSubmodule s m₀ k).completeSpace_coe

/-- The spatial derivative of the requested order. `none` recovers the function itself. -/
def WeightedJet.component {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (a : SpatialDerivative) :
    WeightedJet s m₀ k →L[ℂ] PhaseL2 s (derivativeWeight m₀ k a) :=
  (PiLp.proj 2 (𝕜 := ℂ)
    (fun a : SpatialDerivative => PhaseL2 s (derivativeWeight m₀ k a)) a).comp
    (weightedJetSubmodule s m₀ k).subtypeL

set_option synthInstance.maxHeartbeats 100000 in
/-- The squared norm of `f` expands as the sum `∑ a : SpatialDerivative, ‖f.component a‖ ^ 2`. -/
theorem WeightedJet.norm_sq_eq {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (f : WeightedJet s m₀ k) :
    ‖f‖ ^ 2 = ∑ a : SpatialDerivative, ‖f.component a‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ f.val

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 100000 in

/-- The spatial Fourier derivative relation in the ambient distribution space. -/
theorem WeightedJet.toDistribution_phaseFourierCoeff_component {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (f : WeightedJet s m₀ k) (a : SpatialDerivative) (n : Fin 3 → ℤ) :
    (phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.component a)).toDistribution =
      a.symbol n •
        (phaseFourierCoeff s (derivativeWeight m₀ k none) n
          (f.component none)).toDistribution := by
  have ha := (Submodule.mem_iInf _).mp f.property a
  have hn := (Submodule.mem_iInf _).mp ha n
  have hz : jetCoeff s m₀ k a n f.val - a.symbol n • jetCoeff s m₀ k none n f.val = 0 := hn
  have he := congrArg
    (WeightedBesselPotentialSpace.toDistribution (E := Vel 3) (F := ℂ)
      (m := s) (ℓ := k - 2 * m₀) (p := 2)) (sub_eq_zero.mp hz)
  change
    (WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k a)
      (phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.component a))).toDistribution =
    (a.symbol n • WeightedBesselPotentialSpace.inclusionWeight ℂ
      (commonWeight_le m₀ k none)
      (phaseFourierCoeff s (derivativeWeight m₀ k none) n
        (f.component none))).toDistribution at he
  exact he.trans (WeightedBesselPotentialSpace.toDistribution_smul _ _)

/-- The distribution of a weighted jet is determined by its zeroth-order component. -/
theorem WeightedJet.component_none_injective (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    Function.Injective (WeightedJet.component (s := s) (m₀ := m₀) (k := k) none) := by
  intro f g h
  apply Subtype.ext
  apply PiLp.ext
  intro a
  change f.component a = g.component a
  apply phaseFourierCoeff_injective s (derivativeWeight m₀ k a)
  funext n
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [f.toDistribution_phaseFourierCoeff_component a n,
    g.toDistribution_phaseFourierCoeff_component a n, h]

/-- A real weighted jet has real-valued velocity distributions almost everywhere in space. -/
def WeightedJet.IsReal {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (f : WeightedJet s m₀ k) : Prop :=
  ∀ a : SpatialDerivative, ∀ᵐ x : Position ∂volume,
    (f.component a x).toDistribution.IsReal

/-- `phaseFourierCoeff s w j (UnitAddTorus.mFourierModeLp n u)` equals `if n = j then u else 0`.
-/
private theorem phaseFourierCoeff_mode (s w : ℝ) (n j : Fin 3 → ℤ)
    (u : WeightedBesselPotentialSpace (Vel 3) ℂ s w 2) :
    phaseFourierCoeff s w j (UnitAddTorus.mFourierModeLp n u) = if n = j then u else 0 := by
  classical
  let L := UnitAddTorus.isHilbertSum_mFourierModeLp (d := Fin 3)
    (H := WeightedBesselPotentialSpace (Vel 3) ℂ s w 2)
  have he : UnitAddTorus.mFourierModeLp n u = L.linearIsometryEquiv.symm (lp.single 2 n u) := by
    rw [L.linearIsometryEquiv_symm_apply_single]
  rw [he]
  change L.linearIsometryEquiv (L.linearIsometryEquiv.symm (lp.single 2 n u)) j = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  by_cases h : n = j
  · subst j
    simp
  · rw [if_neg h]
    exact lp.single_apply_ne
      (E := fun _ : Fin 3 → ℤ => WeightedBesselPotentialSpace (Vel 3) ℂ s w 2) 2 n u (Ne.symm h)

set_option synthInstance.maxHeartbeats 150000 in
/-- The single spatial Fourier mode of a weighted jet, in the original
derivative-dependent velocity weights. -/
def WeightedJet.spatialMode {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (f : WeightedJet s m₀ k)
    (n : Fin 3 → ℤ) : WeightedJet s m₀ k := by
  classical
  let c (a : SpatialDerivative) := phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.component a)
  let p : PhaseJet s m₀ k := WithLp.toLp 2 (fun a => UnitAddTorus.mFourierModeLp n (c a))
  refine ⟨p, ?_⟩
  apply (Submodule.mem_iInf _).mpr
  intro a
  apply (Submodule.mem_iInf _).mpr
  intro j
  apply sub_eq_zero.mpr
  change (WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k a))
      (phaseFourierCoeff s (derivativeWeight m₀ k a) j (UnitAddTorus.mFourierModeLp n (c a))) =
    a.symbol j •
      (WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k none))
        (phaseFourierCoeff s (derivativeWeight m₀ k none) j
          (UnitAddTorus.mFourierModeLp n (c none)))
  simp only [phaseFourierCoeff_mode]
  by_cases h : n = j
  · subst j
    simp only [if_true]
    apply WeightedBesselPotentialSpace.toDistribution_injective
    simpa only [WeightedBesselPotentialSpace.toDistribution_inclusionWeight,
      WeightedBesselPotentialSpace.toDistribution_smul] using
        f.toDistribution_phaseFourierCoeff_component a n
  · simp [if_neg h]

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Finite spatial Fourier sums converge in the full weighted jet norm.
Each derivative stays in its own velocity space during this approximation. -/
theorem WeightedJet.hasSum_spatialMode {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (f : WeightedJet s m₀ k) : HasSum f.spatialMode f := by
  classical
  have hcomp (a : SpatialDerivative) : HasSum (fun n => (f.spatialMode n).component a)
      (f.component a) := by
    let L := UnitAddTorus.isHilbertSum_mFourierModeLp (d := Fin 3)
      (H := WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k a) 2)
    let U := L.linearIsometryEquiv
    have h := (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top (U (f.component a))).map
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap U.symm.continuous
    change HasSum (fun n => U.symm (lp.single 2 n (U (f.component a) n)))
      (U.symm (U (f.component a))) at h
    have he (n : Fin 3 → ℤ) : U.symm (lp.single 2 n (U (f.component a) n)) =
        (f.spatialMode n).component a := by
      change L.linearIsometryEquiv.symm (lp.single 2 n (U (f.component a) n)) = _
      rw [L.linearIsometryEquiv_symm_apply_single]
      rfl
    simpa only [he, U.symm_apply_apply] using h
  change Filter.Tendsto (fun B : Finset (Fin 3 → ℤ) => ∑ n ∈ B, f.spatialMode n) _ (𝓝 f)
  apply tendsto_subtype_rng.mpr
  apply (PiLp.homeomorph (2 : ℝ≥0∞) _).isInducing.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.2
  intro a
  change Filter.Tendsto (fun B : Finset (Fin 3 → ℤ) =>
    WeightedJet.component a (∑ n ∈ B, f.spatialMode n)) _ (𝓝 (f.component a))
  set_option synthInstance.maxHeartbeats 650000 in simp only [map_sum]
  exact hcomp a

/-- A phase component whose Fourier coefficients vanish outside a finite
set is exactly the corresponding finite Fourier sum. -/
theorem WeightedJet.component_eq_sum_spatialMode {s k : ℝ} {m₀ : ℝ≥0}
    (f : WeightedJet s m₀ k) (a : SpatialDerivative) (D : Finset (Fin 3 → ℤ))
    (hD : ∀ n ∉ D, phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.component a) = 0) :
    f.component a = ∑ n ∈ D, (f.spatialMode n).component a := by
  classical
  let w := derivativeWeight m₀ k a
  apply phaseFourierCoeff_injective s w
  funext n
  change phaseFourierCoeff s w n (f.component a) =
    phaseFourierCoeff s w n (∑ j ∈ D, (f.spatialMode j).component a)
  rw [map_sum (phaseFourierCoeff s w n)]

  have h (j : Fin 3 → ℤ) :
      phaseFourierCoeff s w n ((f.spatialMode j).component a) =
        if j = n then phaseFourierCoeff s w j (f.component a) else 0 :=
    phaseFourierCoeff_mode s w j n _
  simp only [h, Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · exact hD n hn

/-- `derivativeWeight m₀ k a` is bounded above by `derivativeWeight m₀ k none`. -/
private theorem derivativeWeight_le_none (m₀ : ℝ≥0) (k : ℝ) (a : SpatialDerivative) :
    derivativeWeight m₀ k a ≤ derivativeWeight m₀ k none := by
  simp only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero]
  exact sub_le_self _ (mul_nonneg m₀.property (Nat.cast_nonneg _))

set_option synthInstance.maxHeartbeats 150000 in
/-- Construct a weighted jet from one Fourier mode with a prescribed velocity
coefficient. Differentiation in space only multiplies the velocity coefficient. -/
def WeightedJet.singleSpatialMode {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (n : Fin 3 → ℤ)
    (u : WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k none) 2) :
    WeightedJet s m₀ k := by
  classical
  let c (a : SpatialDerivative) := a.symbol n •
    WeightedBesselPotentialSpace.inclusionWeight ℂ (derivativeWeight_le_none m₀ k a) u
  let p : PhaseJet s m₀ k := WithLp.toLp 2 (fun a => UnitAddTorus.mFourierModeLp n (c a))
  refine ⟨p, ?_⟩
  apply (Submodule.mem_iInf _).mpr
  intro a
  apply (Submodule.mem_iInf _).mpr
  intro j
  apply sub_eq_zero.mpr
  change (WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k a))
      (phaseFourierCoeff s (derivativeWeight m₀ k a) j (UnitAddTorus.mFourierModeLp n (c a))) =
    a.symbol j •
      (WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k none))
        (phaseFourierCoeff s (derivativeWeight m₀ k none) j
          (UnitAddTorus.mFourierModeLp n (c none)))
  simp only [phaseFourierCoeff_mode]
  by_cases h : n = j
  · subst j
    simp only [if_true]
    apply WeightedBesselPotentialSpace.toDistribution_injective
    simp only [c, WeightedBesselPotentialSpace.toDistribution_smul,
      WeightedBesselPotentialSpace.toDistribution_inclusionWeight, SpatialDerivative.symbol,
      one_smul]
  · simp [if_neg h]

set_option synthInstance.maxHeartbeats 150000 in
/-- The mode constructor recovers its prescribed top coefficient and
has zero top coefficients at every other frequency. -/
theorem WeightedJet.phaseFourierCoeff_singleSpatialMode {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (n j : Fin 3 → ℤ)
    (u : WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k none) 2) :
    phaseFourierCoeff s (derivativeWeight m₀ k none) j
      ((WeightedJet.singleSpatialMode n u).component none) = if n = j then u else 0 := by
  have h : WeightedBesselPotentialSpace.inclusionWeight ℂ
      (derivativeWeight_le_none m₀ k none) u = u := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    rw [WeightedBesselPotentialSpace.toDistribution_inclusionWeight]
  change phaseFourierCoeff s (derivativeWeight m₀ k none) j (UnitAddTorus.mFourierModeLp n
    (SpatialDerivative.symbol none n • WeightedBesselPotentialSpace.inclusionWeight ℂ
      (derivativeWeight_le_none m₀ k none) u)) = _
  rw [h, SpatialDerivative.symbol, one_smul, phaseFourierCoeff_mode]

set_option synthInstance.maxHeartbeats 150000 in
/-- `WeightedJet.singleSpatialMode (s := s) (m₀ := m₀) (k := k) n` is continuous. -/
theorem continuous_singleSpatialMode {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (n : Fin 3 → ℤ) :
    Continuous (WeightedJet.singleSpatialMode (s := s) (m₀ := m₀) (k := k) n) := by
  let c (a : SpatialDerivative)
      (u : WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k none) 2) :=
    a.symbol n • WeightedBesselPotentialSpace.inclusionWeight ℂ (derivativeWeight_le_none m₀ k a) u
  have hc (a : SpatialDerivative) : Continuous (c a) := by
    exact (WeightedBesselPotentialSpace.inclusionWeight ℂ
      (derivativeWeight_le_none m₀ k a) :
      WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k none) 2 →L[ℂ] _).continuous
        |>.const_smul (a.symbol n)
  have hp : Continuous (fun u => (WithLp.toLp 2 fun a => UnitAddTorus.mFourierModeLp n (c a u)) :
      _ → PhaseJet s m₀ k) := by
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a =>
      (UnitAddTorus.mFourierModeLp n).continuous.comp (hc a))
  exact hp.subtype_mk _

/-- `f.spatialMode n` equals `WeightedJet.singleSpatialMode n (phaseFourierCoeff s
(derivativeWeight m₀ k none) n (f.component none))`. -/
theorem WeightedJet.spatialMode_eq_singleSpatialMode {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (f : WeightedJet s m₀ k) (n : Fin 3 → ℤ) :
    f.spatialMode n = WeightedJet.singleSpatialMode n
      (phaseFourierCoeff s (derivativeWeight m₀ k none) n (f.component none)) := by
  apply WeightedJet.component_none_injective s m₀ k
  let u := phaseFourierCoeff s (derivativeWeight m₀ k none) n (f.component none)
  change UnitAddTorus.mFourierModeLp n u = UnitAddTorus.mFourierModeLp n
    ((SpatialDerivative.symbol none n) •
      WeightedBesselPotentialSpace.inclusionWeight ℂ (derivativeWeight_le_none m₀ k none) u)
  congr 1
  apply WeightedBesselPotentialSpace.toDistribution_injective
  simp only [SpatialDerivative.symbol, one_smul,
    WeightedBesselPotentialSpace.toDistribution_inclusionWeight]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Finite sums of periodic modes with Schwartz velocity coefficients are
dense in the full weighted jet space, including all the derivative weights. -/
theorem WeightedJet.dense_span_schwartz_modes (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    Dense (↑(Submodule.span ℂ {f : WeightedJet s m₀ k | ∃ (n : Fin 3 → ℤ) (φ : 𝓢(Vel 3, ℂ)),
      f = WeightedJet.singleSpatialMode n (WeightedBesselPotentialSpace.ofSchwartz φ)}) :
        Set (WeightedJet s m₀ k)) := by
  let S₀ := {f : WeightedJet s m₀ k | ∃ (n : Fin 3 → ℤ) (φ : 𝓢(Vel 3, ℂ)),
    f = WeightedJet.singleSpatialMode n (WeightedBesselPotentialSpace.ofSchwartz φ)}
  let P := Submodule.span ℂ S₀
  intro f
  change f ∈ closure (P : Set _)
  have hmode (n : Fin 3 → ℤ) : f.spatialMode n ∈ P.topologicalClosure := by
    rw [f.spatialMode_eq_singleSpatialMode n]
    let L := WeightedJet.singleSpatialMode (s := s) (m₀ := m₀) (k := k) n
    let T := Set.range (WeightedBesselPotentialSpace.ofSchwartz : 𝓢(Vel 3, ℂ) →
      WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k none) 2)
    have hT : Dense T := WeightedBesselPotentialSpace.denseRange_ofSchwartz (by norm_num)
    apply closure_mono (s := L '' T) ?_
      (image_closure_subset_closure_image (continuous_singleSpatialMode n) ⟨_, hT _, rfl⟩)
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨n, φ, rfl⟩
  have hsum (B : Finset (Fin 3 → ℤ)) : (∑ n ∈ B, f.spatialMode n) ∈ P.topologicalClosure :=
    Submodule.sum_mem _ fun n _ => hmode n
  exact P.isClosed_topologicalClosure.mem_of_tendsto f.hasSum_spatialMode
    (Filter.Eventually.of_forall hsum)

/-- `phaseFourierCoeff t z n (A.compLpL 2 volume f)` equals `A (phaseFourierCoeff s w n f)`. -/
theorem phaseFourierCoeff_compLp {s t w z : ℝ}
    (A : WeightedBesselPotentialSpace (Vel 3) ℂ s w 2 →L[ℂ]
      WeightedBesselPotentialSpace (Vel 3) ℂ t z 2)
    (f : PhaseL2 s w) (n : Fin 3 → ℤ) :
    phaseFourierCoeff t z n (A.compLpL 2 volume f) = A (phaseFourierCoeff s w n f) := by
  rw [phaseFourierCoeff_eq, phaseFourierCoeff_eq]
  unfold UnitAddTorus.mFourierCoeff
  have hi := (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hj : Integrable (fun x : Position => UnitAddTorus.mFourier (-n) x • f x) := by
    refine hi.norm.mono' ((UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable.smul
      hi.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have h := ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier (-n)) x
    rw [UnitAddTorus.mFourier_norm] at h
    exact (norm_smul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) h)
  rw [← A.integral_comp_comm hj]
  apply integral_congr_ae
  filter_upwards [A.coeFn_compLpL f] with x hx
  rw [hx, map_smul]

variable {s t k l : ℝ} {m₀ : ℝ≥0}

/-- The velocity inclusion lowering regularity and weight for a fixed derivative index. -/
private def inclusionVelocity (hs : s ≤ t) (hk : k ≤ l) (a : SpatialDerivative) :
    WeightedBesselPotentialSpace (Vel 3) ℂ t (derivativeWeight m₀ l a) 2 →L[ℂ]
      WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k a) 2 :=
  (WeightedBesselPotentialSpace.inclusionWeight ℂ (sub_le_sub_right hk _)).comp
    (WeightedBesselPotentialSpace.inclusion ℂ hs)

/-- If `s ≤ t` and `k ≤ l`, then `(inclusionVelocity hs hk a u).toDistribution` equals
`u.toDistribution`. -/
private theorem toDistribution_inclusionVelocity (hs : s ≤ t) (hk : k ≤ l)
    (a : SpatialDerivative)
    (u : WeightedBesselPotentialSpace (Vel 3) ℂ t (derivativeWeight m₀ l a) 2) :
    (inclusionVelocity hs hk a u).toDistribution = u.toDistribution := by
  change (WeightedBesselPotentialSpace.inclusionWeight ℂ (sub_le_sub_right hk _)
    (WeightedBesselPotentialSpace.inclusion ℂ hs u)).toDistribution = _
  rw [WeightedBesselPotentialSpace.toDistribution_inclusionWeight]
  exact WeightedBesselPotentialSpace.toDistribution_inclusion hs u

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Inclusion of weighted jets under a decrease of velocity order and velocity
weight. The inclusion preserves the velocity distribution in every component. -/
def WeightedJet.inclusion (hs : s ≤ t) (hk : k ≤ l) :
    WeightedJet t m₀ l →L[ℂ] WeightedJet s m₀ k := by
  let A (a : SpatialDerivative) :
      PhaseL2 t (derivativeWeight m₀ l a) →L[ℂ] PhaseL2 s (derivativeWeight m₀ k a) :=
    (inclusionVelocity (m₀ := m₀) hs hk a).compLpL 2 (volume : Measure Position)
  let U : WeightedJet t m₀ l →L[ℂ] PhaseJet s m₀ k :=
    (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun a => (A a).comp (WeightedJet.component a))
  refine U.codRestrict _ fun f => ?_
  apply (Submodule.mem_iInf _).mpr
  intro a
  apply (Submodule.mem_iInf _).mpr
  intro n
  apply sub_eq_zero.mpr
  change (WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k a)
      (phaseFourierCoeff s _ n (A a (f.component a)))) =
    a.symbol n • WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k none)
      (phaseFourierCoeff s _ n (A none (f.component none)))
  apply WeightedBesselPotentialSpace.toDistribution_injective
  simp only [A, phaseFourierCoeff_compLp, WeightedBesselPotentialSpace.toDistribution_smul,
    WeightedBesselPotentialSpace.toDistribution_inclusionWeight, toDistribution_inclusionVelocity]
  exact f.toDistribution_phaseFourierCoeff_component a n

set_option synthInstance.maxHeartbeats 150000 in
/-- If `s ≤ t` and `k ≤ l`, then for almost every `x : Position` with respect to `volume`,
`(((WeightedJet.inclusion hs hk f).component a) x).toDistribution` equals `(f.component a
x).toDistribution`. -/
theorem WeightedJet.toDistribution_component_inclusion (hs : s ≤ t) (hk : k ≤ l)
    (f : WeightedJet t m₀ l) (a : SpatialDerivative) :
    ∀ᵐ x : Position ∂volume,
      (((WeightedJet.inclusion hs hk f).component a) x).toDistribution =
        (f.component a x).toDistribution := by
  change ∀ᵐ x : Position ∂volume, (((inclusionVelocity hs hk a).compLpL 2 volume
    (f.component a)) x).toDistribution = _
  filter_upwards [(inclusionVelocity hs hk a).coeFn_compLpL (f.component a)] with x hx
  rw [hx, toDistribution_inclusionVelocity]

set_option synthInstance.maxHeartbeats 150000 in
/-- If `s ≤ t` and `k ≤ l`, then `(phaseFourierCoeff s _ n ((WeightedJet.inclusion hs hk
f).component a)).toDistribution` equals `(phaseFourierCoeff t _ n (f.component
a)).toDistribution`. -/
theorem WeightedJet.toDistribution_coeff_inclusion (hs : s ≤ t) (hk : k ≤ l)
    (f : WeightedJet t m₀ l) (a : SpatialDerivative) (n : Fin 3 → ℤ) :
    (phaseFourierCoeff s _ n ((WeightedJet.inclusion hs hk f).component a)).toDistribution =
      (phaseFourierCoeff t _ n (f.component a)).toDistribution := by
  change (phaseFourierCoeff s _ n ((inclusionVelocity hs hk a).compLpL 2 volume
    (f.component a))).toDistribution = _
  rw [phaseFourierCoeff_compLp, toDistribution_inclusionVelocity]

set_option synthInstance.maxHeartbeats 150000 in
/-- If `s ≤ t` and `k ≤ l`, then `WeightedJet.inclusion (m₀ := m₀) hs hk` is injective. -/
theorem WeightedJet.inclusion_injective (hs : s ≤ t) (hk : k ≤ l) :
    Function.Injective (WeightedJet.inclusion (m₀ := m₀) hs hk) := by
  intro f g h
  apply WeightedJet.component_none_injective t m₀ l
  apply phaseFourierCoeff_injective t (derivativeWeight m₀ l none)
  funext n
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [← WeightedJet.toDistribution_coeff_inclusion hs hk f none n,
    ← WeightedJet.toDistribution_coeff_inclusion hs hk g none n, h]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `s ≤ t` and `k ≤ l`, then `WeightedJet.inclusion hs hk (WeightedJet.singleSpatialMode (m₀
:= m₀) n (WeightedBesselPotentialSpace.ofSchwartz φ))` equals `WeightedJet.singleSpatialMode n
(WeightedBesselPotentialSpace.ofSchwartz φ)`. -/
private theorem inclusion_singleSpatialMode (hs : s ≤ t) (hk : k ≤ l)
    (n : Fin 3 → ℤ) (φ : 𝓢(Vel 3, ℂ)) :
    WeightedJet.inclusion hs hk (WeightedJet.singleSpatialMode (m₀ := m₀) n
      (WeightedBesselPotentialSpace.ofSchwartz φ)) =
        WeightedJet.singleSpatialMode n (WeightedBesselPotentialSpace.ofSchwartz φ) := by
  apply WeightedJet.component_none_injective s m₀ k
  apply phaseFourierCoeff_injective s (derivativeWeight m₀ k none)
  funext j
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [WeightedJet.toDistribution_coeff_inclusion]
  change (phaseFourierCoeff t _ j (UnitAddTorus.mFourierModeLp n
    (SpatialDerivative.symbol none n • WeightedBesselPotentialSpace.inclusionWeight ℂ
      (derivativeWeight_le_none m₀ l none)
      (WeightedBesselPotentialSpace.ofSchwartz φ)))).toDistribution =
    (phaseFourierCoeff s _ j (UnitAddTorus.mFourierModeLp n
      (SpatialDerivative.symbol none n • WeightedBesselPotentialSpace.inclusionWeight ℂ
        (derivativeWeight_le_none m₀ k none)
        (WeightedBesselPotentialSpace.ofSchwartz φ)))).toDistribution
  classical
  by_cases hn : n = j
  · simp only [phaseFourierCoeff_mode, hn, if_true, SpatialDerivative.symbol, one_smul,
      WeightedBesselPotentialSpace.toDistribution_inclusionWeight,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
  · simp only [phaseFourierCoeff_mode, if_neg hn, WeightedBesselPotentialSpace.toDistribution_zero]

set_option synthInstance.maxHeartbeats 150000 in
/-- Stronger weighted jets are dense in the weaker space, by the common
finite Fourier–Schwartz core. -/
theorem WeightedJet.inclusion_denseRange (hs : s ≤ t) (hk : k ≤ l) :
    DenseRange (WeightedJet.inclusion (m₀ := m₀) hs hk) := by
  let L := WeightedJet.inclusion (m₀ := m₀) hs hk
  have hS : {f : WeightedJet s m₀ k | ∃ (n : Fin 3 → ℤ) (φ : 𝓢(Vel 3, ℂ)),
      f = WeightedJet.singleSpatialMode n (WeightedBesselPotentialSpace.ofSchwartz φ)} ⊆
      (L.toLinearMap.range : Set _) := by
    rintro f ⟨n, φ, rfl⟩
    exact ⟨WeightedJet.singleSpatialMode n (WeightedBesselPotentialSpace.ofSchwartz φ),
      inclusion_singleSpatialMode hs hk n φ⟩
  exact (WeightedJet.dense_span_schwartz_modes s m₀ k).mono (Submodule.span_le.mpr hS)

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The Fourier projection used to regularize in space is contractive at
every velocity order and in all the derivative-dependent weights. -/
theorem WeightedJet.norm_sum_spatialMode_le (f : WeightedJet s m₀ k)
    (S : Finset (Fin 3 → ℤ)) : ‖∑ n ∈ S, f.spatialMode n‖ ≤ ‖f‖ := by
  classical
  let g := ∑ n ∈ S, f.spatialMode n
  have hcomp (a : SpatialDerivative) : ‖g.component a‖ ^ 2 ≤ ‖f.component a‖ ^ 2 := by
    let c (n : Fin 3 → ℤ) := phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.component a)
    let d (n : Fin 3 → ℤ) := phaseFourierCoeff s (derivativeWeight m₀ k a) n (g.component a)
    have he (j : Fin 3 → ℤ) : d j = if j ∈ S then c j else 0 := by
      unfold d g
      set_option synthInstance.maxHeartbeats 650000 in simp only [map_sum]
      change (∑ n ∈ S, phaseFourierCoeff s _ j (UnitAddTorus.mFourierModeLp n (c n))) = _
      simp only [phaseFourierCoeff_mode, Finset.sum_ite_eq']
    have hsum (u : PhaseL2 s (derivativeWeight m₀ k a)) :
        HasSum (fun n => ‖phaseFourierCoeff s _ n u‖ ^ 2) (‖u‖ ^ 2) := by
      simpa only [phaseFourierCoeff_eq] using UnitAddTorus.hasSum_sq_norm_mFourierCoeff u
    calc
      _ = ∑' n, ‖d n‖ ^ 2 := (hsum (g.component a)).tsum_eq.symm
      _ = ∑ n ∈ S, ‖d n‖ ^ 2 := tsum_eq_sum (fun n hn => by simp [he, hn])
      _ = ∑ n ∈ S, ‖c n‖ ^ 2 := Finset.sum_congr rfl fun n hn => by rw [he, if_pos hn]
      _ ≤ ‖f.component a‖ ^ 2 :=
        ((hsum (f.component a)).summable.sum_le_tsum S fun _ _ => sq_nonneg _).trans_eq
          (hsum (f.component a)).tsum_eq
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖g‖ ^ 2 ≤ ‖f‖ ^ 2
  rw [g.norm_sq_eq, f.norm_sq_eq]
  exact Finset.sum_le_sum fun a _ => hcomp a

set_option synthInstance.maxHeartbeats 150000 in
/-- `(fun f : WeightedJet s m₀ k => f.spatialMode n)` is continuous. -/
theorem WeightedJet.continuous_spatialMode (n : Fin 3 → ℤ) :
    Continuous (fun f : WeightedJet s m₀ k => f.spatialMode n) := by
  simp only [WeightedJet.spatialMode_eq_singleSpatialMode]
  exact (continuous_singleSpatialMode n).comp
    ((phaseFourierCoeff s (derivativeWeight m₀ k none) n).continuous.comp
      (WeightedJet.component none).continuous)

end KineticTheory.Boltzmann.AMSY
