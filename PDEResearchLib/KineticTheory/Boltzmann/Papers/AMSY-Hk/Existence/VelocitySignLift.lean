import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ContinuousSignTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.NonNegativity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.VelocityRepresentative

/-! # The lifted negative part of a real velocity coefficient -/

open Filter MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure V)`. -/
local notation "L" => Lp ℝ 2 (volume : Measure V)

/-- The real weighted (L²) pivot of one velocity coefficient. -/
def velocitySignPivot (s w : ℝ) (hs : 0 ≤ s) : Hᵣ s w →L[ℝ] L :=
  (weightedVelocityReal w).comp (Submodule.subtypeL _ |>.comp (realVelocityInclusion hs le_rfl))

/-- If `0 ≤ s`, then `(realVelocityInclusion hs (le_refl w) u).val` equals
`WeightedBesselPotentialSpace.inclusion ℂ hs u.val`. -/
private theorem realVelocityInclusion_zero_val {s w : ℝ} (hs : 0 ≤ s) (u : Hᵣ s w) :
    (realVelocityInclusion hs (le_refl w) u).val =
      WeightedBesselPotentialSpace.inclusion ℂ hs u.val := by
  apply WeightedBesselPotentialSpace.toDistribution_injective
  change (spatialCollisionWeakInclusion hs (le_refl w) u.val).toDistribution = _
  rw [toDistribution_spatialCollisionWeakInclusion,
    WeightedBesselPotentialSpace.toDistribution_inclusion]

/-- If `0 ≤ s`, then `(BesselPotentialSpace.toL2 ℂ hs u.val.toBessel : V → ℂ)` agrees with the map
`fun v => (velocitySignPivot s w hs u v : ℂ)` almost everywhere with respect to `volume`. -/
theorem ae_toL2_toBessel_eq_velocitySignPivot {s w : ℝ} (hs : 0 ≤ s) (u : Hᵣ s w) :
    (BesselPotentialSpace.toL2 ℂ hs u.val.toBessel : V → ℂ) =ᵐ[volume]
      fun v => (velocitySignPivot s w hs u v : ℂ) := by
  refine (ae_toL2_toBessel_eq_weighted_velocityRepresentative hs u.val u.property).trans ?_
  let U := WeightedBesselPotentialSpace.inclusion ℂ hs u.val
  have he : velocitySignPivot s w hs u = weightedVelocityReal w U := by
    change weightedVelocityReal w (realVelocityInclusion hs (le_refl w) u).val = _
    rw [realVelocityInclusion_zero_val]
  rw [he]
  exact (ae_weightedVelocityReal w U).mono fun _ hv => (congrArg Complex.ofReal hv).symm

/-- The velocity pivot map is injective, since its real coordinates
determine the underlying tempered distribution. -/
theorem velocitySignPivot_injective {s w : ℝ} (hs : 0 ≤ s) :
    Function.Injective (velocitySignPivot s w hs) := by
  intro u v huv
  apply Subtype.ext
  apply (WeightedBesselPotentialSpace.toBesselₗ V ℂ s w 2).injective
  apply BesselPotentialSpace.toL2_injective (E := V) (F := ℂ) hs
  apply Lp.ext
  refine (ae_toL2_toBessel_eq_velocitySignPivot hs u).trans ?_
  rw [huv]
  exact (ae_toL2_toBessel_eq_velocitySignPivot hs v).symm

/-- If `0 < s` and `s < 1`, then there exists `q : Hᵣ s w` such that `velocitySignPivot s w hs₀.le
q` equals `signedNegativePartL2 (velocitySignPivot s w hs₀.le u)`. -/
private theorem exists_velocityNegativePart {s w : ℝ} (hs₀ : 0 < s) (hs : s < 1)
    (u : Hᵣ s w) :
    ∃ q : Hᵣ s w, velocitySignPivot s w hs₀.le q =
      signedNegativePartL2 (velocitySignPivot s w hs₀.le u) := by
  let A := velocitySignPivot s w hs₀.le
  let F (v : V) := (bracket v ^ w)⁻¹ * A u v
  have hEq (v : V) : bracket v ^ w * F v = A u v := by
    unfold F
    rw [← mul_assoc, mul_inv_cancel₀ (bracket_rpow_pos v w).ne', one_mul]
  have hF : MemLp (fun v => bracket v ^ w * F v) 2 volume := by
    simpa only [hEq] using Lp.memLp (A u)
  have hU : (BesselPotentialSpace.toL2 ℂ hs₀.le u.val.toBessel : V → ℂ) =ᵐ[volume]
      fun v => (bracket v ^ w * F v : ℝ) := by
    simpa only [hEq] using ae_toL2_toBessel_eq_velocitySignPivot hs₀.le u
  obtain ⟨_, q, _, _, _, _, _, _, hq⟩ :=
    exists_disjoint_schwartz_of_signed_velocity_parts hs₀ hs u F hF hU
  refine ⟨q, Lp.ext ?_⟩
  have hV := ae_toL2_toBessel_eq_velocitySignPivot hs₀.le q
  filter_upwards [hV, hq, coeFn_signedNegativePartL2 (A u)] with v h₁ h₂ hv
  have he : A q v = bracket v ^ w * min (F v) 0 :=
    Complex.ofReal_injective (h₁.symm.trans h₂)
  rw [he, mul_min_of_nonneg _ _ (bracket_rpow_nonneg _ _), hEq, mul_zero]
  exact hv.symm

/-- The negative part lifted to the same weighted velocity Sobolev space. -/
def velocityNegativePart {s w : ℝ} (hs₀ : 0 < s) (hs : s < 1) (u : Hᵣ s w) : Hᵣ s w :=
  Classical.choose (exists_velocityNegativePart hs₀ hs u)

/-- If `0 < s` and `s < 1`, then `velocitySignPivot s w hs₀.le (velocityNegativePart hs₀ hs u)`
equals `signedNegativePartL2 (velocitySignPivot s w hs₀.le u)`. -/
theorem velocitySignPivot_negativePart {s w : ℝ} (hs₀ : 0 < s) (hs : s < 1) (u : Hᵣ s w) :
    velocitySignPivot s w hs₀.le (velocityNegativePart hs₀ hs u) =
      signedNegativePartL2 (velocitySignPivot s w hs₀.le u) :=
  Classical.choose_spec (exists_velocityNegativePart hs₀ hs u)

/-- If `0 < s` and `s < 1`, then `(velocitySignPivot s w hs₀.le (velocityNegativePart hs₀ hs u) :
V → ℝ)` agrees with the map `fun v => min (velocitySignPivot s w hs₀.le u v) 0` almost everywhere
with respect to `volume`. -/
theorem ae_velocitySignPivot_negativePart {s w : ℝ} (hs₀ : 0 < s) (hs : s < 1)
    (u : Hᵣ s w) :
    (velocitySignPivot s w hs₀.le (velocityNegativePart hs₀ hs u) : V → ℝ) =ᵐ[volume]
      fun v => min (velocitySignPivot s w hs₀.le u v) 0 := by
  rw [velocitySignPivot_negativePart]
  exact coeFn_signedNegativePartL2 _

/-- If `0 ≤ s`, then `(velocitySignPivot s w hs u : V → ℝ)` agrees with the map `fun v => bracket
v ^ w * (velocityRepresentative (WeightedBesselPotentialSpace.inclusion ℂ hs u.val) v).re` almost
everywhere with respect to `volume`. -/
theorem ae_velocitySignPivot_eq_weighted_velocityRepresentative {s w : ℝ}
    (hs : 0 ≤ s) (u : Hᵣ s w) :
    (velocitySignPivot s w hs u : V → ℝ) =ᵐ[volume] fun v =>
      bracket v ^ w * (velocityRepresentative
        (WeightedBesselPotentialSpace.inclusion ℂ hs u.val) v).re := by
  change (weightedVelocityReal w (realVelocityInclusion hs le_rfl u).val : V → ℝ) =ᵐ[volume] _
  rw [realVelocityInclusion_zero_val]
  exact ae_weightedVelocityReal _ _

/-- If `0 ≤ s`, then the norm of `velocitySignPivot s w hs u` equals the norm of
`WeightedBesselPotentialSpace.inclusion ℂ hs u.val`. -/
theorem norm_velocitySignPivot_eq_norm_inclusion {s w : ℝ} (hs : 0 ≤ s) (u : Hᵣ s w) :
    ‖velocitySignPivot s w hs u‖ = ‖WeightedBesselPotentialSpace.inclusion ℂ hs u.val‖ := by
  change ‖weightedVelocityReal w (realVelocityInclusion hs le_rfl u).val‖ = _
  rw [norm_weightedVelocityReal_of_isReal _ (realVelocityInclusion hs le_rfl u).property,
    realVelocityInclusion_zero_val]

/-- If `0 ≤ s` and `w ≤ r`, then the norm of `velocitySignPivot s w hs (realVelocityInclusion
le_rfl hw u)` equals the norm of `spatialCollisionWeakInclusion hs hw u.val`. -/
theorem norm_velocitySignPivot_weight_inclusion {s w r : ℝ} (hs : 0 ≤ s) (hw : w ≤ r)
    (u : Hᵣ s r) :
    ‖velocitySignPivot s w hs (realVelocityInclusion le_rfl hw u)‖ =
      ‖spatialCollisionWeakInclusion hs hw u.val‖ := by
  rw [norm_velocitySignPivot_eq_norm_inclusion]
  congr 1
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [WeightedBesselPotentialSpace.toDistribution_inclusion,
    toDistribution_spatialCollisionWeakInclusion]
  exact toDistribution_spatialCollisionWeakInclusion le_rfl hw u.val

set_option maxHeartbeats 500000 in
/-- If `0 ≤ s` and `w ≤ r`, then `(velocitySignPivot s w hs (realVelocityInclusion le_rfl h u) : V
→ ℝ)` agrees with the map `fun v => bracket v ^ (w - r) * velocitySignPivot s r hs u v` almost
everywhere with respect to `volume`. -/
theorem ae_velocitySignPivot_weight_inclusion {s w r : ℝ} (hs : 0 ≤ s) (h : w ≤ r)
    (u : Hᵣ s r) :
    (velocitySignPivot s w hs (realVelocityInclusion le_rfl h u) : V → ℝ) =ᵐ[volume]
      fun v => bracket v ^ (w - r) * velocitySignPivot s r hs u v := by
  let D := realVelocityInclusion (s := s) le_rfl h
  let A₀ : WeightedBesselPotentialSpace V ℂ s w 2 →L[ℂ]
      WeightedBesselPotentialSpace V ℂ 0 w 2 := WeightedBesselPotentialSpace.inclusion ℂ hs
  let D₀ : WeightedBesselPotentialSpace V ℂ s r 2 →L[ℂ]
      WeightedBesselPotentialSpace V ℂ 0 r 2 := WeightedBesselPotentialSpace.inclusion ℂ hs
  have he : (A₀ (D u).val).toDistribution = (D₀ u.val).toDistribution := by
    change (WeightedBesselPotentialSpace.inclusion ℂ hs (D u).val).toDistribution =
      (WeightedBesselPotentialSpace.inclusion ℂ hs u.val).toDistribution
    rw [WeightedBesselPotentialSpace.toDistribution_inclusion,
      WeightedBesselPotentialSpace.toDistribution_inclusion]
    exact toDistribution_spatialCollisionWeakInclusion le_rfl h u.val
  filter_upwards [ae_velocitySignPivot_eq_weighted_velocityRepresentative hs (D u),
    ae_velocitySignPivot_eq_weighted_velocityRepresentative hs u,
    velocityRepresentative_congr _ _ he] with v h₁ h₂ h₃
  change velocitySignPivot s w hs (D u) v = _
  rw [h₁, h₂, h₃, ← mul_assoc, ← Real.rpow_add (bracket_pos v), sub_add_cancel]

/-- Assume `0 < s`, `s < 1`, and `w ≤ r`. Then `realVelocityInclusion le_rfl h
(velocityNegativePart hs₀ hs u)` equals `velocityNegativePart hs₀ hs (realVelocityInclusion le_rfl
h u)`. -/
theorem velocityNegativePart_weight_inclusion {s w r : ℝ} (hs₀ : 0 < s) (hs : s < 1)
    (h : w ≤ r) (u : Hᵣ s r) :
    realVelocityInclusion le_rfl h (velocityNegativePart hs₀ hs u) =
      velocityNegativePart hs₀ hs (realVelocityInclusion le_rfl h u) := by
  let D := realVelocityInclusion (s := s) le_rfl h
  let U := velocityNegativePart hs₀ hs u
  apply velocitySignPivot_injective hs₀.le
  apply Lp.ext
  filter_upwards [ae_velocitySignPivot_weight_inclusion hs₀.le h U,
    ae_velocitySignPivot_weight_inclusion hs₀.le h u,
    ae_velocitySignPivot_negativePart hs₀ hs u, ae_velocitySignPivot_negativePart hs₀ hs (D u)]
    with v hDU hDu hU hD
  change velocitySignPivot s w hs₀.le (D U) v = _
  rw [hDU, hD, hDu, hU, mul_min_of_nonneg _ _ (bracket_rpow_nonneg _ _), mul_zero]

/-- `fracDiffENorm volume univ 2 s (fun v => min (f v) 0)` is bounded above by `fracDiffENorm
volume univ 2 s f`. -/
private theorem weighted_negative_profile_le {s : ℝ} (f : V → ℝ) :
    fracDiffENorm volume univ 2 s (fun v => min (f v) 0) ≤ fracDiffENorm volume univ 2 s f := by
  have hLip : LipschitzWith 1 (fun x : ℝ => min x 0) := LipschitzWith.id.min_const _
  refine (fracDiffENorm_le_mul_of_norm_sub_le (f := fun v => min (f v) 0)
    (g := f) (C := 1) ?_).trans_eq (one_mul _)
  intro x y
  simpa only [id_eq, NNReal.coe_one, one_mul] using hLip.norm_sub_le (f x) (f y)

/-- The sign lift has linear growth in the weighted fractional norm. -/
theorem exists_norm_velocityNegativePart_le {s w : ℝ} (hs₀ : 0 < s) (hs : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Hᵣ s w, ‖velocityNegativePart hs₀ hs u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, hcomp⟩ := weightedBessel_norm_sq_le_fracDiff (b := w) hs₀ hs
  let B := fracFourierConst (Module.finrank ℝ V) s
  have hB : B ≠ ⊤ := fracFourierConst_ne_top _ hs₀ hs
  let K := √(C * (1 + B.toReal))
  refine ⟨K, Real.sqrt_nonneg _, fun u => ?_⟩
  let F : V → ℝ := velocitySignPivot s w hs₀.le u
  let q := velocityNegativePart hs₀ hs u
  let Q : V → ℝ := velocitySignPivot s w hs₀.le q
  have hF : MemLp F 2 volume := Lp.memLp _
  have hQ : MemLp Q 2 volume := Lp.memLp _
  have hFU := ae_toL2_toBessel_eq_velocitySignPivot hs₀.le u
  have hQU := ae_toL2_toBessel_eq_velocitySignPivot hs₀.le q
  have hQN : Q =ᵐ[volume] fun v => min (F v) 0 := ae_velocitySignPivot_negativePart hs₀ hs u
  obtain ⟨hL, hS⟩ := norm_sq_real_velocity_profiles_le hs₀.le u.val hF hFU
  have hQL : eLpNorm Q 2 volume ≤ ‖u.val‖ₑ := by
    refine (eLpNorm_mono_ae ?_).trans hL
    filter_upwards [hQN] with v hv
    rw [hv]
    simpa only [min_self, sub_zero, NNReal.coe_one, one_mul, id_eq] using
      (LipschitzWith.id.min_const (0 : ℝ)).norm_sub_le (F v) 0
  have hQS : fracDiffENorm volume univ 2 s Q ^ 2 ≤ B * ‖u.val‖ₑ ^ 2 := by
    rw [fracDiffENorm_congr_ae (by simpa only [Measure.restrict_univ] using hQN)]
    exact (pow_le_pow_left' (weighted_negative_profile_le F) 2).trans hS
  have hQL' : (eLpNorm Q 2 volume).toReal ≤ ‖u.val‖ := by
    simpa only [toReal_enorm] using ENNReal.toReal_mono enorm_ne_top hQL
  have hQS' : (fracDiffENorm volume univ 2 s Q).toReal ^ 2 ≤ B.toReal * ‖u.val‖ ^ 2 := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top hB (ENNReal.pow_ne_top enorm_ne_top)) hQS
  have hq := (hcomp hQ q.val hQU).2
  have hsq : ‖q.val‖ ^ 2 ≤ C * (1 + B.toReal) * ‖u.val‖ ^ 2 := by
    have hu := pow_le_pow_left₀ ENNReal.toReal_nonneg hQL' 2
    exact hq.trans ((mul_le_mul_of_nonneg_left (add_le_add hu hQS') hC.le).trans_eq (by ring))
  change ‖q.val‖ ≤ K * ‖u.val‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ C * (1 + B.toReal) by positivity)]
  exact hsq

set_option maxHeartbeats 480000 in
set_option backward.isDefEq.respectTransparency false in
/-- Assume `0 < s`, `s < 1`, and `u` converges to `U` at infinity. Then there exists `(ns : ℕ →
ℕ)` such that `ns` is strictly increasing and the map `fun n => velocityNegativePart hs₀ hs (u (ns
n))` converges to `velocityNegativePart hs₀ hs U` at infinity. -/
private theorem exists_subseq_velocityNegativePart_tendsto {s w : ℝ}
    (hs₀ : 0 < s) (hs : s < 1) {u : ℕ → Hᵣ s w} {U : Hᵣ s w}
    (hu : Tendsto u atTop (𝓝 U)) :
    ∃ (ns : ℕ → ℕ), StrictMono ns ∧
      Tendsto (fun n => velocityNegativePart hs₀ hs (u (ns n))) atTop
        (𝓝 (velocityNegativePart hs₀ hs U)) := by
  let A := velocitySignPivot s w hs₀.le
  let f (n : ℕ) : V → ℝ := A (u n)
  let F : V → ℝ := A U
  let n₀ := velocityNegativePart hs₀ hs U
  have hF : MemLp F 2 volume := Lp.memLp _
  have hf (n : ℕ) : MemLp (f n) 2 volume := Lp.memLp _
  have hFr := ae_toL2_toBessel_eq_velocitySignPivot hs₀.le U
  have hfr (n : ℕ) := ae_toL2_toBessel_eq_velocitySignPivot hs₀.le (u n)
  obtain ⟨_, _, hC⟩ := weightedBessel_norm_sq_le_fracDiff (b := w) hs₀ hs
  have hFs := (hC hF U.val hFr).1
  have hur := (continuous_subtype_val.tendsto U).comp hu
  obtain ⟨hL, hS⟩ := tendsto_real_velocity_profiles_of_weightedBessel
    hs₀ hs (fun n => (u n).val) U.val f F hf hF hfr hFr hur
  have hMeasure := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => (hf n).1) hF.1 hL
  obtain ⟨ns, hns, hae⟩ := hMeasure.exists_seq_tendsto_ae
  let N (n : ℕ) := velocityNegativePart hs₀ hs (u (ns n))
  let p (n : ℕ) (v : V) := min (f (ns n) v) 0
  let P (v : V) := min (F v) 0
  have hN (n : ℕ) : (BesselPotentialSpace.toL2 ℂ hs₀.le (N n).val.toBessel : V → ℂ) =ᵐ[volume]
      fun v => (p n v : ℂ) :=
    (ae_toL2_toBessel_eq_velocitySignPivot hs₀.le (N n)).trans
      ((ae_velocitySignPivot_negativePart hs₀ hs (u (ns n))).mono fun _ hv =>
        congrArg Complex.ofReal hv)
  have hN₀ : (BesselPotentialSpace.toL2 ℂ hs₀.le n₀.val.toBessel : V → ℂ) =ᵐ[volume]
      fun v => (P v : ℂ) :=
    (ae_toL2_toBessel_eq_velocitySignPivot hs₀.le n₀).trans
      ((ae_velocitySignPivot_negativePart hs₀ hs U).mono fun _ hv => congrArg Complex.ofReal hv)
  have hLip : LipschitzWith 1 (fun r : ℝ => min r 0) := LipschitzWith.id.min_const _
  have hpt : ∀ᵐ v ∂volume, Tendsto (fun n => p n v) atTop (𝓝 (P v)) :=
    hae.mono fun _ hv => (hLip.continuous.tendsto _).comp hv
  have hNL : Tendsto (fun n => eLpNorm (p n - P) 2 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_comp_of_ae_approximation (X := V) (ν := volume)
      (f := fun n => f (ns n)) (g := F) (p := fun _ r => min r 0) (q := fun r => min r 0)
      (fun _ => hLip) hLip (fun _ => min_self (0 : ℝ)) (min_self (0 : ℝ)) hpt
      (fun n => (hf (ns n)).1) hF (hL.comp hns.tendsto_atTop)
  have hNS : Tendsto (fun n => fracDiffENorm volume univ 2 s (p n - P)) atTop (𝓝 0) :=
    tendsto_fracDiffENorm_comp_of_ae_approximation (d := 3) (s := s)
      (f := fun n => f (ns n)) (g := F) (p := fun _ r => min r 0) (q := fun r => min r 0)
      (fun _ => hLip) hLip hpt (fun n => (hf (ns n)).1) hF.1 hFs (hS.comp hns.tendsto_atTop)
  refine ⟨ns, hns, Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr ?_⟩
  exact tendsto_weightedBessel_of_real_velocity_profiles (w := w) hs₀ hs
    (fun n => (N n).val) n₀.val
    p P (fun n => (Lp.memLp (A (N n))).ae_eq (ae_velocitySignPivot_negativePart hs₀ hs (u (ns n))))
    ((Lp.memLp (A n₀)).ae_eq (ae_velocitySignPivot_negativePart hs₀ hs U)) hN hN₀ hNL hNS

/-- The lifted sign truncation is continuous in the weighted velocity
Sobolev norm, although the estimates use the Lipschitz property only
on the pointwise values. -/
theorem continuous_velocityNegativePart {s w : ℝ} (hs₀ : 0 < s) (hs : s < 1) :
    Continuous (velocityNegativePart (w := w) hs₀ hs) := by
  apply continuous_iff_continuousAt.mpr
  intro U
  apply tendsto_of_seq_tendsto
  intro u hu
  by_contra hbad
  rw [Metric.tendsto_atTop] at hbad
  push Not at hbad
  obtain ⟨ε, hε, hεf⟩ := hbad
  have hfreq : ∃ᶠ n in atTop,
      ε ≤ dist (velocityNegativePart hs₀ hs (u n)) (velocityNegativePart hs₀ hs U) :=
    frequently_atTop.2 hεf
  obtain ⟨ns, hns, hn⟩ := exists_seq_forall_of_frequently hfreq
  obtain ⟨js, _, hj⟩ := exists_subseq_velocityNegativePart_tendsto hs₀ hs (hu.comp hns)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hj ε hε
  exact (not_lt_of_ge (hn (js M))) (hM M le_rfl)

end KineticTheory.Boltzmann.AMSY
