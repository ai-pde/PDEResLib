import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.SpatialCollisionLeibniz

/-! # Tested phase derivatives of the Boltzmann collision term

This file assembles the Leibniz formula (4.4) of [AMUXY12],

  `∂^α_β Γ(f, g) = ∑ C^{α₁, α₂}_{β₁, β₂, β₃} T(∂^{α₁}_{β₁} f, ∂^{α₂}_{β₂} g, ∂^{β₃} μ^{1/2})`,

in tested form on smooth compactly supported phase functions. The phase pairing
`phaseBackgroundPairing K m f g h = ∫_x (T(f(x, ·), g(x, ·), m), h(x, ·)) dx` is the spatial
integral of the symmetric velocity form. A spatial derivative of the test moves onto the two inputs
(`SpatialCollisionLeibniz`); a velocity derivative also moves onto the background Maxwellian.

## Main definitions

* `AMUXY.JFA.phaseLeibnizPairing K D E f g h`: the recursive expansion of a word `D` of spatial
  (`inl`) and velocity (`inr`) directions, starting from the background `∂^E μ^{1/2}`.

## Main results

* `IsPowerLawNonCutoff.phaseBackgroundPairing_velocity_lineDeriv`: one velocity derivative.
* `IsPowerLawNonCutoff.phaseLeibnizPairing_eq_tested`: the full expansion equals
  `(-1)^{|D|}` times the pairing tested with all derivatives on `h`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory PDEResLib
open scoped ContDiff SchwartzMap LineDeriv

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3

/-- The classical phase derivative in velocity agrees with the
directional derivative of its smooth velocity slice: `∂_e (f(x, ·)) = (∂_{(0, e)} f)(x, ·)` as
Schwartz functions of `v`. -/
theorem AMUXY.JFA.lineDeriv_smoothVelocitySlice {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (e x : V) :
    (∂_{e} (smoothVelocitySlice f hf hc x)) =
      smoothVelocitySlice (phaseDirectionalDerivative (0, e) f)
        (contDiff_phaseDirectionalDerivative hf _) (hasCompactSupport_phaseDirectionalDerivative
          hc _) x := by
  ext v
  rw [lineDeriv_smoothVelocitySlice_apply, smoothVelocitySlice_apply]
  rfl

/-- The velocity Leibniz rule integrated in the space variable.
Only a derivative in velocity can fall on the Maxwellian. The identity is the velocity Leibniz
rule `maxwellianDerivative_pairing_lineDeriv_test` applied to each slice `x` and integrated. -/
theorem NonCutoff.IsPowerLawNonCutoff.phaseBackgroundPairing_velocity_lineDeriv
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (E : List V) (e : V) {f g h : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (hhc : HasCompactSupport h) :
    -phaseBackgroundPairing K (maxwellianDerivative E) f g
          (phaseDirectionalDerivative (0, e) h) =
      phaseBackgroundPairing K (maxwellianDerivative E) (phaseDirectionalDerivative (0, e) f) g h +
        phaseBackgroundPairing K (maxwellianDerivative E) f (phaseDirectionalDerivative (0, e) g)
          h +
          phaseBackgroundPairing K (maxwellianDerivative (e :: E)) f g h := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure; infer_instance
  let d := phaseDirectionalDerivative (0, e)
  let m := maxwellianDerivative E
  let m' := maxwellianDerivative (e :: E)
  let B (q : V → ℝ) (F G H : Phase → ℝ) (x : V) :=
    backgroundCollisionPairing K q (fun v => F (x, v)) (fun v => G (x, v)) (fun v => H (x, v))
  have hi (M : List V) {F G H : Phase → ℝ}
      (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
      (hFc : HasCompactSupport F) (hGc : HasCompactSupport G) (hHc : HasCompactSupport H) :
      Integrable (B (maxwellianDerivative M) F G H) volume := by
    have hI := hK.integrable_phaseBackgroundIntegrand M
      (hF.of_le (by simp)) (hG.of_le (by simp)) (hH.of_le (by simp)) hFc hGc hHc
    exact hI.integral_prod_left.const_mul (1 / 2 : ℝ)
  have h₁ := hi E (contDiff_phaseDirectionalDerivative hf (0, e)) hg hh
    (hasCompactSupport_phaseDirectionalDerivative hfc _) hgc hhc
  have h₂ := hi E hf (contDiff_phaseDirectionalDerivative hg (0, e)) hh
    hfc (hasCompactSupport_phaseDirectionalDerivative hgc _) hhc
  have h₃ := hi (e :: E) hf hg hh hfc hgc hhc
  change -(∫ x : V, B m f g (d h) x) =
    (∫ x : V, B m (d f) g h x) + (∫ x : V, B m f (d g) h x) + ∫ x : V, B m' f g h x
  rw [← integral_neg, ← integral_add' h₁ h₂, ← integral_add' (h₁.add h₂) h₃]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    have he := hK.maxwellianDerivative_pairing_lineDeriv_test E e
      (smoothVelocitySlice f hf hfc x) (smoothVelocitySlice g hg hgc x)
      (smoothVelocitySlice h hh hhc x)
    rw [lineDeriv_smoothVelocitySlice hf hfc, lineDeriv_smoothVelocitySlice hg hgc,
      lineDeriv_smoothVelocitySlice hh hhc] at he
    exact he

/-- An arbitrary list of spatial and velocity derivatives may be tested
by transferring each derivative to an available input. A spatial direction `inl e` produces the
two terms with `∂_{(e, 0)}` on `f` or on `g`; a velocity direction `inr e` produces three terms,
the third one adding `e` to the derivatives of the Maxwellian. -/
def AMUXY.JFA.phaseLeibnizPairing (K : CollisionKernel 3) :
    List (V ⊕ V) → List V → (Phase → ℝ) → (Phase → ℝ) → (Phase → ℝ) → ℝ
  | [], E, f, g, h => phaseBackgroundPairing K (maxwellianDerivative E) f g h
  | .inl e :: D, E, f, g, h =>
    phaseLeibnizPairing K D E (phaseDirectionalDerivative (e, 0) f) g h +
      phaseLeibnizPairing K D E f (phaseDirectionalDerivative (e, 0) g) h
  | .inr e :: D, E, f, g, h =>
    phaseLeibnizPairing K D E (phaseDirectionalDerivative (0, e) f) g h +
      phaseLeibnizPairing K D E f (phaseDirectionalDerivative (0, e) g) h +
        phaseLeibnizPairing K D (e :: E) f g h

/-- The distributional derivative of the common collision form is the
full phase Leibniz expansion (4.4) on the compact smooth core:
`phaseLeibnizPairing K D E f g h = (-1)^{|D|} phaseBackgroundPairing K (∂^E μ^{1/2}) f g (∂^D h)`.
The proof is by induction on `D`, one direction at a time. -/
theorem NonCutoff.IsPowerLawNonCutoff.phaseLeibnizPairing_eq_tested
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (D : List (V ⊕ V)) (E : List V) {f g h : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (hhc : HasCompactSupport h) :
    phaseLeibnizPairing K D E f g h = (-1 : ℝ) ^ D.length *
      phaseBackgroundPairing K (maxwellianDerivative E) f g
        (D.foldr (fun e u => phaseDirectionalDerivative (e.elim (·, 0) (0, ·)) u) h) := by
  let Q (D : List (V ⊕ V)) := D.foldr
    (fun e u => phaseDirectionalDerivative (e.elim (·, 0) (0, ·)) u) h
  have hQ (D : List (V ⊕ V)) : ContDiff ℝ ∞ (Q D) ∧ HasCompactSupport (Q D) := by
    induction D with
    | nil => exact ⟨hh, hhc⟩
    | cons d D ih =>
      exact ⟨contDiff_phaseDirectionalDerivative ih.1 _,
        hasCompactSupport_phaseDirectionalDerivative ih.2 _⟩
  change phaseLeibnizPairing K D E f g h = _ * phaseBackgroundPairing K (maxwellianDerivative E)
    f g (Q D)
  induction D generalizing E f g with
  | nil => simp [Q, phaseLeibnizPairing]
  | cons d D ih =>
    obtain ⟨hs, hc⟩ := hQ D
    rcases d with e | e
    · rw [phaseLeibnizPairing,
        ih E (contDiff_phaseDirectionalDerivative hf _) hg
          (hasCompactSupport_phaseDirectionalDerivative hfc _) hgc,
        ih E hf (contDiff_phaseDirectionalDerivative hg _) hfc
          (hasCompactSupport_phaseDirectionalDerivative hgc _),
        List.length_cons, pow_succ, ← mul_add]
      rw [← hK.phaseBackgroundPairing_spatial_lineDeriv E e hf hg hs hfc hgc hc]
      change _ = (-1 : ℝ) ^ D.length * (-1) * phaseBackgroundPairing K (maxwellianDerivative E)
        f g (phaseDirectionalDerivative (e, 0) (Q D))
      ring
    · rw [phaseLeibnizPairing,
        ih E (contDiff_phaseDirectionalDerivative hf _) hg
          (hasCompactSupport_phaseDirectionalDerivative hfc _) hgc,
        ih E hf (contDiff_phaseDirectionalDerivative hg _) hfc
          (hasCompactSupport_phaseDirectionalDerivative hgc _),
        ih (e :: E) hf hg hfc hgc, List.length_cons, pow_succ, ← mul_add, ← mul_add]
      rw [← hK.phaseBackgroundPairing_velocity_lineDeriv E e hf hg hs hfc hgc hc]
      change _ = (-1 : ℝ) ^ D.length * (-1) * phaseBackgroundPairing K (maxwellianDerivative E)
        f g (phaseDirectionalDerivative (0, e) (Q D))
      ring

end KineticTheory.Boltzmann
