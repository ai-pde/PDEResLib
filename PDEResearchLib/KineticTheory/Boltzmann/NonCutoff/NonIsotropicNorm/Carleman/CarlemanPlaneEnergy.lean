import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Carleman.DiscardedPlaneEnergy

/-!
# Full-plane model Carleman energies

The full-plane comparison in AMUXY JFA (2012), Proposition 2.10,
holds for any positive Gaussian width. The two exponent pairs can be
compared as long as their sums are equal and the powers are locally
integrable on the plane.
-/

open MeasureTheory Set Metric PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The unit sphere centered at the origin of `V`. -/
local notation "S" => sphere (0 : V) 1

/-- The model Carleman energy with the transverse variable integrated
over the full perpendicular plane. -/
def fullPlaneEnergy (α β s ρ : ℝ) (g : V → ℝ) : ℝ≥0∞ :=
  ∫⁻ v : V, ∫⁻ e : S, (∫⁻ t in Ioi (0 : ℝ),
    (∫⁻ y : (ℝ ∙ (e : V))ᗮ, ENNReal.ofReal
      (‖y‖ ^ α * bracket y ^ β * Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)))) *
      ENNReal.ofReal (t ^ (-1 - 2 * s) * (g (v + t • (e : V)) - g v) ^ 2))
      ∂sphereMeasure 3

/-- The two full-plane model energies are uniformly comparable. No regularity
of the input is needed because the comparison is pointwise before the outer
lower integrals. -/
theorem fullPlaneEnergy_comparable {α β α' β' s ρ : ℝ}
    (hα : -2 < α) (hα' : -2 < α') (hSum : α + β = α' + β') (hρ : 0 < ρ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : V → ℝ,
      fullPlaneEnergy α β s ρ g ≤ C * fullPlaneEnergy α' β' s ρ g ∧
      fullPlaneEnergy α' β' s ρ g ≤ C * fullPlaneEnergy α β s ρ g := by
  obtain ⟨C, hC, H⟩ := exists_lintegral_submodule_norm_rpow_mul_bracket_mul_gaussian_comparable
    (E := V) (m := 2) (by norm_num)
    (by simpa using hα) (by simpa using hα') hSum hρ
  refine ⟨C, hC, fun g => ?_⟩
  let I (a b : ℝ) (v : V) (e : S) := ∫⁻ y : (ℝ ∙ (e : V))ᗮ,
    ENNReal.ofReal (‖y‖ ^ a * bracket y ^ b * Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)))
  have hpt (v : V) (e : S) :
      I α β v e ≤ C * I α' β' v e ∧ I α' β' v e ≤ C * I α β v e := by
    let L := (ℝ ∙ (e : V))ᗮ
    have he : (e : V) ≠ 0 := by
      have hh := norm_eq_of_mem_sphere e
      intro h
      simp [h] at hh
    have hh := (ℝ ∙ (e : V)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton he, finrank_euclideanSpace_fin] at hh
    have hL : Module.finrank ℝ L = 2 := by change 1 + Module.finrank ℝ L = 3 at hh; omega
    let u : L := L.orthogonalProjectionOnto v
    let w : Lᗮ := ⟨v - (u : V), L.sub_starProjection_mem_orthogonal v⟩
    have hw : (u : V) + (w : V) = v := by
      change (u : V) + (v - (u : V)) = v
      abel
    have h := H L hL u w
    have hi (a b : ℝ) :
        (∫⁻ y : L, ENNReal.ofReal (‖y‖ ^ a * bracket y ^ b *
          Real.exp (-(ρ * ‖(y : V) + (u : V) + (w : V)‖ ^ 2)))) = I a b v e := by
      apply lintegral_congr
      intro y
      rw [add_assoc, hw, add_comm (y : V) v]
    dsimp only at h
    rw [hi α β, hi α' β'] at h
    exact h
  have htransfer {a b a' b' : ℝ}
      (h : ∀ v e, I a b v e ≤ C * I a' b' v e) :
      fullPlaneEnergy a b s ρ g ≤ C * fullPlaneEnergy a' b' s ρ g := by
    let W (v : V) (e : S) (t : ℝ) :=
      ENNReal.ofReal (t ^ (-1 - 2 * s) * (g (v + t • (e : V)) - g v) ^ 2)
    change (∫⁻ v : V, ∫⁻ e : S, (∫⁻ t in Ioi (0 : ℝ), I a b v e * W v e t)
      ∂sphereMeasure 3) ≤ C * (∫⁻ v : V, ∫⁻ e : S,
        (∫⁻ t in Ioi (0 : ℝ), I a' b' v e * W v e t) ∂sphereMeasure 3)
    simp_rw [← lintegral_const_mul' C _ hC, ← mul_assoc]
    exact lintegral_mono fun v => lintegral_mono fun e => lintegral_mono fun t =>
      mul_le_mul_left (h v e) _
  exact ⟨htransfer (fun v e => (hpt v e).1), htransfer (fun v e => (hpt v e).2)⟩

/-- The model plane energy restricted to the cone for the angular cutoff. -/
def conePlaneEnergy (α β s ρ L : ℝ) (g : V → ℝ) : ℝ≥0∞ :=
  ∫⁻ v : V, ∫⁻ e : S, (∫⁻ t in Ioi (0 : ℝ),
    (∫⁻ y : (ℝ ∙ (e : V))ᗮ in {y | L * t ≤ ‖y‖}, ENNReal.ofReal
      (‖y‖ ^ α * bracket y ^ β * Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)))) *
      ENNReal.ofReal (t ^ (-1 - 2 * s) * (g (v + t • (e : V)) - g v) ^ 2))
      ∂sphereMeasure 3

/-- Restricting the model plane to the angular cone loses at most weighted
squared (L^2) energy. The radius multiplier can come from a local angular
cutoff, and the constant is uniform in the input. -/
theorem conePlaneEnergy_le_and_fullPlaneEnergy_le {α β s ρ L : ℝ}
    (hs : 0 < s) (hρ : 0 < ρ) (hL : 0 ≤ L) (hα : 2 * s - 2 < α)
    (hp : 2 * s - 2 < α + β) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : V → ℝ, Measurable g →
      conePlaneEnergy α β s ρ L g ≤ fullPlaneEnergy α β s ρ g ∧
      fullPlaneEnergy α β s ρ g ≤ conePlaneEnergy α β s ρ L g +
        C * (∫⁻ v : V, ENNReal.ofReal (bracket v ^ (α + β - 1) * g v ^ 2)) := by
  obtain ⟨C, hC, hEnv⟩ := discardedPlaneEnergyAtRadius_envelope hs hρ hL hα hp
  refine ⟨C, hC, fun g hg => ?_⟩
  obtain ⟨J, hJ, hJpt, hJint⟩ := hEnv g hg
  unfold conePlaneEnergy fullPlaneEnergy
  constructor
  · exact lintegral_mono fun v => lintegral_mono fun e => lintegral_mono fun t =>
      mul_le_mul_left (setLIntegral_le_lintegral _ _) _
  · let U (v : V) (e : S) (t : ℝ) :=
      (∫⁻ y : (ℝ ∙ (e : V))ᗮ in {y | L * t ≤ ‖y‖}, ENNReal.ofReal
        (‖y‖ ^ α * bracket y ^ β * Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)))) *
        ENNReal.ofReal (t ^ (-1 - 2 * s) * (g (v + t • (e : V)) - g v) ^ 2)
    have hv (v : V) (e : S) :
        (∫⁻ t in Ioi (0 : ℝ), (∫⁻ y : (ℝ ∙ (e : V))ᗮ, ENNReal.ofReal
            (‖y‖ ^ α * bracket y ^ β * Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)))) *
          ENNReal.ofReal (t ^ (-1 - 2 * s) * (g (v + t • (e : V)) - g v) ^ 2)) ≤
        J (v, e) + ∫⁻ t in Ioi (0 : ℝ), U v e t := by
      let Y := (ℝ ∙ (e : V))ᗮ
      let G (y : Y) := ENNReal.ofReal
        (‖y‖ ^ α * bracket y ^ β * Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)))
      let W (t : ℝ) := ENNReal.ofReal (t ^ (-1 - 2 * s) * (g (v + t • (e : V)) - g v) ^ 2)
      let B (t : ℝ) := ∫⁻ y : Y in {y | ‖y‖ ≤ L * t}, G y * W t
      have hG : Measurable G :=
        (((by fun_prop : Measurable fun y : Y => ‖y‖ ^ α).mul
          (continuous_bracket_rpow β).measurable).mul (by fun_prop)).ennreal_ofReal
      have hW : Measurable W := by unfold W; fun_prop
      let A := {z : ℝ × Y | ‖z.2‖ ≤ L * z.1}
      let T (z : ℝ × Y) := G z.2 * W z.1
      have hA : MeasurableSet A := measurableSet_le (by fun_prop) (by fun_prop)
      have hT : Measurable T := (hG.comp measurable_snd).mul (hW.comp measurable_fst)
      have hB : Measurable B := by
        have hEq (t : ℝ) : B t = ∫⁻ y : Y, A.indicator T (t, y) := by
          have hset : MeasurableSet {y : Y | ‖y‖ ≤ L * t} :=
            measurableSet_le measurable_norm measurable_const
          unfold B
          rw [← lintegral_indicator hset]
          apply lintegral_congr
          intro y
          rfl
        rw [funext hEq]
        exact (hT.indicator hA).lintegral_prod_right'
      have hpoint (t : ℝ) :
          (∫⁻ y : Y, G y) * W t ≤ B t + U v e t := by
        have hA₀ : MeasurableSet {y : Y | L * t ≤ ‖y‖} :=
          measurableSet_le measurable_const measurable_norm
        rw [← lintegral_mul_const' _ _ (by exact ENNReal.ofReal_ne_top),
          ← lintegral_add_compl _ hA₀]
        have hcond : {y : Y | L * t ≤ ‖y‖}ᶜ ⊆ {y | ‖y‖ ≤ L * t} :=
          fun _ h => (lt_of_not_ge (show ¬ L * t ≤ ‖_‖ from h)).le
        have hcone : (∫⁻ y : Y in {y | L * t ≤ ‖y‖}, G y * W t) = U v e t := by
          unfold U
          exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        rw [hcone, add_comm]
        exact add_le_add_left (lintegral_mono_set hcond) _
      have hbound : (∫⁻ t in Ioi (0 : ℝ), B t) ≤ J (v, e) := by
        refine (le_of_eq (setLIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_))).trans
          (hJpt v e)
        unfold B
        apply lintegral_congr
        intro y
        unfold G W
        rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (bracket_rpow_nonneg _ _)) (Real.exp_nonneg _))]
        congr 1
        ring
      refine le_trans (setLIntegral_mono' measurableSet_Ioi (fun t _ => hpoint t)) ?_
      rw [lintegral_add_left hB]
      exact add_le_add_left hbound _
    refine (lintegral_mono fun v => lintegral_mono (hv v)).trans ?_
    let Z (p : V × S) := ∫⁻ t in Ioi (0 : ℝ), U p.1 p.2 t
    have hsplit (v : V) : (∫⁻ e : S, J (v, e) + Z (v, e) ∂sphereMeasure 3) =
        (∫⁻ e : S, J (v, e) ∂sphereMeasure 3) + ∫⁻ e : S, Z (v, e) ∂sphereMeasure 3 :=
      lintegral_add_left (hJ.of_uncurry_left (f := fun v e => J (v, e)) (x := v)) _
    change (∫⁻ v : V, ∫⁻ e : S, J (v, e) + Z (v, e) ∂sphereMeasure 3) ≤ _
    simp_rw [hsplit]
    rw [lintegral_add_left hJ.lintegral_prod_right', add_comm]
    exact add_le_add_right hJint _

end KineticTheory.Boltzmann
