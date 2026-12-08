import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Cutoff.CutoffDifferentiation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.PhaseLeibnizTerms

/-! # The tested Leibniz identity for the two finite cutoffs

This file proves the Leibniz formula (4.4) (p. 976) for `∂^α_β T(f, g, μ^{1/2})`, stated on tests
for the collision kernel with angular cutoff `ε` and relative-speed bound `R`. Moving `∂^a` from the
test `h` onto the pairing produces the same Leibniz terms as for the noncutoff operator. Background
derivatives fall on `μ^{1/2}` (only velocity directions contribute, since `μ` does not depend on
`x`).

## Main results

* `HasSchwartzCollisionSlices`: every mixed derivative of the input has Schwartz velocity slices.
* `IsPowerLawNonCutoff.cutoffPhaseBackground_directionalTest`: the first-order rule
  `-P(f, g, ∂_e h) = P(∂_e f, g, h) + P(f, ∂_e g, h) + P_{∂_e M}(f, g, h)`.
* `IsPowerLawNonCutoff.cutoffPhaseLeibnizPairing_eq_tested` and `cutoffPhaseLeibnizTerms_eq_tested`:
  the iterated version along a word of coordinate directions, i.e. the tested form of (4.4) for the
  cutoff operator.
-/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff LineDeriv SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "Y" => V × sphere (0 : V) 1
local notation "S" => smoothCollisionCore
local notation "SV" => 𝓢(V, ℝ)
local notation "I" => (Fin 3 ⊕ Fin 3)
local notation "D" => smoothPhaseDerivatives
local notation "dir" => phaseDirectionalDerivative

/-! ### Schwartz velocity slices -/

/-- Fixed smooth collision inputs have Schwartz velocity slices `v ↦ ∂^a f(x, v)` for every mixed
derivative `a` and position `x`. This property is used only on the test core. -/
def AMUXY.JFA.HasSchwartzCollisionSlices (f : Phase → ℝ) : Prop :=
  ∀ a : PhaseMultiIndex 3 3, ∀ x : V, ∃ g : SV, ∀ v, g v = D f a (x, v)

/-- Schwartz slices are preserved by a phase coordinate derivative. -/
theorem AMUXY.JFA.HasSchwartzCollisionSlices.derivative {f : Phase → ℝ}
    (hf : HasSchwartzCollisionSlices f) (hF : ContDiff ℝ ∞ f) (i : I) :
    HasSchwartzCollisionSlices (dir (phaseDirection i) f) := by
  intro a x
  have h : D (dir (phaseDirection i) f) a = D f (a + Pi.single i 1) := by
    obtain ⟨w, rfl⟩ := exists_phaseWordIndex_eq a
    have hD := contDiff_phaseDirectionalDerivative hF (phaseDirection i)
    induction w with
    | nil =>
      simpa only [phaseWordIndex, smoothPhaseDerivatives_zero, zero_add] using
        phaseDirectionalDerivative_coordinate_eq hF 0 i
    | cons j w ih =>
      rw [phaseWordIndex, add_comm (Pi.single j 1), ← phaseDirectionalDerivative_coordinate_eq hD,
        ih, phaseDirectionalDerivative_coordinate_eq hF]
      congr 1
      abel
  rw [h]
  exact hf _ x

/-- Compact smooth phase functions have Schwartz velocity slices. -/
theorem AMUXY.JFA.hasSchwartzCollisionSlices_of_core (f : S) :
    HasSchwartzCollisionSlices f := by
  intro a x
  exact ⟨smoothVelocitySlice _ (contDiff_smoothPhaseDerivatives f.property.1 a)
    (hasCompactSupport_smoothPhaseDerivatives f.property.2 a) x, fun _ => rfl⟩

/-- A phase derivative of a spatially constant profile `M(v)` is the velocity derivative
`∂_{e.2} M`. -/
theorem AMUXY.JFA.dir_velocityProfile (e : Phase) (M : SV) :
    dir e (fun z => M z.2) = fun z => (∂_{e.2} M) z.2 := by
  funext z
  let P : Phase →L[ℝ] V := ContinuousLinearMap.snd ℝ V V
  have h := (M.differentiable.differentiableAt.hasFDerivAt).comp z P.hasFDerivAt
  change HasFDerivAt (fun z => M z.2) _ z at h
  change fderiv ℝ (fun z => M z.2) z e = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rfl

/-! ### The Leibniz rule at finite cutoff -/

/-- The first derivative of the cutoff symmetric pairing obeys the same three-input rule as the
noncutoff operator. The third term differentiates the background profile `M`. It combines
`shiftedPhasePairing_sub_eq_phaseBackground` with the first-order product rule
`neg_shiftedPhasePairing_directionalTest` for the gain and loss terms. The background profile `M` is
a phase field that does not depend on position. -/
theorem NonCutoff.IsPowerLawNonCutoff.cutoffPhaseBackground_directionalTest
    {K : CollisionKernel 3} {s γ ε R : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hε : 0 < ε)
    (i : I) (M : SV) {f g : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfS : HasSchwartzCollisionSlices f) (hgS : HasSchwartzCollisionSlices g) (h : S) :
    let J := relativeSpeedRestriction (K.angularTruncation ε) R
    let e := phaseDirection i
    (-phaseBackgroundPairing J M f g (dir e h) =
      phaseBackgroundPairing J M (dir e f) g h + phaseBackgroundPairing J M f (dir e g) h +
        phaseBackgroundPairing J (∂_{e.2} M : SV) f g h) := by
  intro J e
  let J₀ := K.angularTruncation ε
  let h' : S := ⟨dir e h, contDiff_phaseDirectionalDerivative h.property.1 e,
    hasCompactSupport_phaseDirectionalDerivative h.property.2 e⟩
  let m (z : Phase) := M z.2
  have hm : ContDiff ℝ ∞ m := M.smooth'.comp contDiff_snd
  have hInt : IntegrableOn (fun y : Y => J₀.B y.1 y.2) {y | ‖y.1‖ < R}
      ((volume : Measure V).prod (sphereMeasure 3)) :=
    (hK.integrableOn_cutoff_relativeKernel hk hkin hε R).mono_set fun _ hy =>
      mem_ball_zero_iff.mpr hy
  have hPair {u v : Phase → ℝ} (hu : Continuous u) (hv : Continuous v)
      (huS : HasSchwartzCollisionSlices u) (hvS : HasSchwartzCollisionSlices v)
      (Q : SV) (φ : S) : phaseBackgroundPairing J Q u v φ =
        shiftedPhasePairing J₀ R true u v (fun z => Q z.2) φ -
          shiftedPhasePairing J₀ R false u v (fun z => Q z.2) φ := by
    choose F hF using huS 0
    choose G hG using hvS 0
    simp only [smoothPhaseDerivatives_zero] at hF hG
    exact (hK.shiftedPhasePairing_sub_eq_phaseBackground hk hkin hε hu hv F G hF hG Q φ).symm
  change -phaseBackgroundPairing J M f g h' = _
  rw [hPair hf.continuous hg.continuous hfS hgS M h',
    hPair (contDiff_phaseDirectionalDerivative hf e).continuous hg.continuous
      (hfS.derivative hf i) hgS M h,
    hPair hf.continuous (contDiff_phaseDirectionalDerivative hg e).continuous
      hfS (hgS.derivative hg i) M h,
    hPair hf.continuous hg.continuous hfS hgS (∂_{e.2} M) h]
  have hL (b : Bool) := neg_shiftedPhasePairing_directionalTest hInt b e hf hg hm h
  simp only [dir_velocityProfile, m] at hL
  linarith only [hL true, hL false]

/-- The tested cutoff derivatives expand over the same coordinate words as the full collision
pairing: the Leibniz pairing along a word `w` equals `(-1)^{|w|}` times the pairing with `∂^w h`. It
is proved by induction on the word `w`, applying `cutoffPhaseBackground_directionalTest` once per
letter. -/
theorem NonCutoff.IsPowerLawNonCutoff.cutoffPhaseLeibnizPairing_eq_tested
    {K : CollisionKernel 3} {s γ ε R : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hε : 0 < ε)
    (w : List I) (E : List V) {f g : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfS : HasSchwartzCollisionSlices f) (hgS : HasSchwartzCollisionSlices g) (h : S) :
    let J := relativeSpeedRestriction (K.angularTruncation ε) R
    phaseLeibnizPairing J (w.map phaseCoordinateWord) E f g h =
      (-1 : ℝ) ^ w.length *
        phaseBackgroundPairing J (maxwellianDerivative E) f g (D h (phaseWordIndex w)) := by
  intro J
  induction w generalizing E f g with
  | nil => simp [phaseLeibnizPairing, phaseWordIndex]
  | cons i w ih =>
    let e : Phase := phaseDirection i
    let h' : S := ⟨D h (phaseWordIndex w), contDiff_smoothPhaseDerivatives h.property.1 _,
      hasCompactSupport_smoothPhaseDerivatives h.property.2 _⟩
    have h'₁ : dir e h' = D h (phaseWordIndex (i :: w)) := by
      change dir (phaseDirection i) (D h (phaseWordIndex w)) = _
      rw [phaseDirectionalDerivative_coordinate_eq h.property.1, phaseWordIndex, add_comm]
    have hL := hK.cutoffPhaseBackground_directionalTest (R := R) hk hkin hε i
      (maxwellianDerivative E) hf hg hfS hgS h'
    change -phaseBackgroundPairing J (maxwellianDerivative E) f g (dir e h') =
      phaseBackgroundPairing J (maxwellianDerivative E) (dir e f) g h' +
        phaseBackgroundPairing J (maxwellianDerivative E) f (dir e g) h' +
          phaseBackgroundPairing J (∂_{e.2} (maxwellianDerivative E) : SV) f g h' at hL
    rw [h'₁] at hL
    have hLf := ih E (contDiff_phaseDirectionalDerivative hf e) hg (hfS.derivative hf i) hgS
    have hLg := ih E hf (contDiff_phaseDirectionalDerivative hg e) hfS (hgS.derivative hg i)
    cases i with
    | inl j =>
      have he : e = (EuclideanSpace.basisFun (Fin 3) ℝ j, 0) := phaseDirection_eq_coordinateWord _
      rw [he] at hL hLf hLg
      have hZero : phaseBackgroundPairing J (0 : SV) f g h' = 0 := by
        simp [phaseBackgroundPairing, backgroundCollisionPairing, backgroundCollisionIntegrand,
          backgroundTestDifference]
      simp only [LineDeriv.lineDerivOp_left_zero, hZero, add_zero] at hL
      simp only [List.map_cons, phaseCoordinateWord, phaseLeibnizPairing, hLf, hLg,
        List.length_cons, pow_succ, ← mul_add]
      change (-1 : ℝ) ^ w.length * _ = _
      rw [← hL]
      ring
    | inr j =>
      have he : e = (0, EuclideanSpace.basisFun (Fin 3) ℝ j) := phaseDirection_eq_coordinateWord _
      rw [he] at hL hLf hLg
      have hM : (∂_{(EuclideanSpace.basisFun (Fin 3) ℝ j)} (maxwellianDerivative E) : SV) =
          maxwellianDerivative (EuclideanSpace.basisFun (Fin 3) ℝ j :: E) := rfl
      simp only [hM] at hL
      simp only [List.map_cons, phaseCoordinateWord, phaseLeibnizPairing, hLf, hLg,
        ih _ hf hg hfS hgS, List.length_cons, pow_succ, ← mul_add]
      change (-1 : ℝ) ^ w.length * _ = _
      rw [← hL]
      ring

/-- The tested Leibniz formula (4.4) for the cutoff kernel: the sum over the Leibniz terms of
`P(∂^{a₁} f, ∂^{a₂} g, h)` with background `∂^{β₃} μ^{1/2}` equals `(-1)^{|w|} P(f, g, ∂^w h)`. -/
theorem NonCutoff.IsPowerLawNonCutoff.cutoffPhaseLeibnizTerms_eq_tested
    {K : CollisionKernel 3} {s γ ε R : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hε : 0 < ε)
    (w : List I) {f g : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfS : HasSchwartzCollisionSlices f) (hgS : HasSchwartzCollisionSlices g) (h : S) :
    let J := relativeSpeedRestriction (K.angularTruncation ε) R
    ((phaseLeibnizTerms w ⟨0, 0, []⟩).map fun q =>
      phaseBackgroundPairing J (maxwellianDerivative q.maxwellian) (D f q.first) (D g q.second)
        h).sum =
        (-1 : ℝ) ^ w.length * phaseBackgroundPairing J (maxwellianDerivative []) f g
          (D h (phaseWordIndex w)) := by
  intro J
  rw [← phaseLeibnizPairing_eq_sum_terms J w ⟨0, 0, []⟩ hf hg]
  simp only [smoothPhaseDerivatives_zero]
  exact hK.cutoffPhaseLeibnizPairing_eq_tested hk hkin hε w [] hf hg hfS hgS h

end KineticTheory.Boltzmann
