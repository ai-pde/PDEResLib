import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointProfileNorms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationContraction
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollisionExtension

/-! # The mixed collision estimate in the lower-order contraction -/

open MeasureTheory PDEResLib
open scoped NNReal PDEResLib.TorusSobolev SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace (Vel 3) ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace (Vel 3) ℂ
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

set_option maxHeartbeats 550000 in
/-- The mixed collision form is integrable over position and its integral satisfies the mixed
product estimate. -/
private theorem integral_mixed_collision_bound {s w d e : ℝ}
    {A M N : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (Y : H s d 2 →L[ℂ] H 0 w 2) (Z : H s e 2 →L[ℂ] H 0 w 2)
    (E : H s e 2 →L[ℂ] H s d 2)
    (Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ)
    (hQ : ∀ f g h, ‖Q f g h‖ ≤ A * (‖Y f‖ * (‖E g‖ + ‖g‖) + ‖f‖ * ‖Z g‖) * ‖h‖)
    (f h : PhaseL2 s d) (g : Position → H s e 2) (hg : AEStronglyMeasurable g volume)
    (hg₁ : ∀ᵐ x ∂volume, ‖E (g x)‖ + ‖g x‖ ≤ M) (hg₀ : ∀ᵐ x ∂volume, ‖Z (g x)‖ ≤ N) :
    let f₀ := Y.compLpL 2 volume f
    Integrable (fun x => Q (f x) (g x) (h x)) ∧
      ‖∫ x, Q (f x) (g x) (h x)‖ ≤ A * (M * ‖f₀‖ + N * ‖f‖) * ‖h‖ := by
  intro f₀
  let P (x : Position) := Q (f x) (g x) (h x)
  have hf := Lp.memLp f
  have hh := Lp.memLp h
  have h₀ := Lp.memLp f₀
  have hcont : Continuous (fun z : (H s d 2 × H s e 2) × H s d 2 => Q z.1.1 z.1.2 z.2) :=
    (((Q.continuous.comp continuous_fst).clm_apply continuous_snd).comp continuous_fst).clm_apply
      continuous_snd
  have hp : AEStronglyMeasurable P volume :=
    hcont.comp_aestronglyMeasurable ((hf.1.prodMk hg).prodMk hh.1)
  have hb : ∀ᵐ x ∂volume, ‖P x‖ ≤ A * (M * ‖f₀ x‖ + N * ‖f x‖) * ‖h x‖ := by
    filter_upwards [Y.coeFn_compLpL f, hg₁, hg₀] with x hx hx₁ hx₀
    refine (hQ (f x) (g x) (h x)).trans ?_
    change _ ≤ A * (M * ‖(Y.compLpL 2 volume f) x‖ + N * ‖f x‖) * ‖h x‖
    rw [hx, mul_comm M, mul_comm N]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hx₁ (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hx₀ (norm_nonneg _))) hA) (norm_nonneg _)
  have hi : Integrable (fun x => A * (M * ‖f₀ x‖ + N * ‖f x‖) * ‖h x‖) volume := by
    exact ((((h₀.norm.integrable_mul hh.norm).const_mul M).add
      ((hf.norm.integrable_mul hh.norm).const_mul N)).const_mul A).congr
        (ae_of_all _ fun x => by simp only [Pi.add_apply, Pi.mul_apply]; ring)
  have hP := hi.mono' hp hb
  refine ⟨hP, (norm_integral_le_integral_norm P).trans ?_⟩
  have h := integral_iteration_collision_profiles_le hA hM hN hP.norm hf.norm h₀.norm hh.norm
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ fun _ => norm_nonneg _)
    (hb.mono fun x hx => by rw [abs_of_nonneg (norm_nonneg (P x))]; exact hx)
  rw [abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h
  simpa only [eLpNorm_norm, ← Lp.norm_def] using h

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The zeroth spatial component of (7.22). One high-weight background
supremum multiplies the low difference norm and the other multiplies
the high difference norm. -/
theorem exists_iteration_top_collision_bound {K : CollisionKernel 3} {s γ w : ℝ}
    {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w) :
    let d := w + γ / 2
    let e := d + 2 * s
    let Y : H s d 2 →L[ℂ] H 0 w 2 := spatialCollisionWeakInclusion hs₀.le (by dsimp [d]; linarith)
    let Z : H s e 2 →L[ℂ] H 0 w 2 :=
      spatialCollisionWeakInclusion hs₀.le (by dsimp [d, e]; linarith)
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ,
      (∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K w f g h) ∧
      ∀ (f h : PhaseL2 s d) (g : Position → H s e 2) (M N : ℝ), 0 ≤ M → 0 ≤ N →
        AEStronglyMeasurable g volume → (∀ᵐ x ∂volume, ‖g x‖ ≤ M) →
        (∀ᵐ x ∂volume, ‖Z (g x)‖ ≤ N) →
        Integrable (fun x => Q (f x) (g x) (h x)) ∧
        ‖∫ x, Q (f x) (g x) (h x)‖ ≤ C * (M * ‖Y.compLpL 2 volume f‖ + N * ‖f‖) * ‖h‖ := by
  intro d e Y Z
  let E : H s e 2 →L[ℂ] H s d 2 := spatialCollisionWeakInclusion le_rfl
    (by dsimp [e]; linarith)
  obtain ⟨A, hA, Q, hQ, hCore⟩ :=
    exists_weightedCollisionFourierTest_extension hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  refine ⟨A * (‖E‖ + 1), by positivity, Q, hCore, fun f h g M N hM hN hg h₁ h₀ => ?_⟩
  have hE : ∀ᵐ x ∂volume, ‖E (g x)‖ + ‖g x‖ ≤ (‖E‖ + 1) * M := by
    filter_upwards [h₁] with x hx
    calc
      _ ≤ ‖E‖ * M + M :=
        add_le_add ((E.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) hx
      _ = _ := by ring
  obtain ⟨hi, hb⟩ := integral_mixed_collision_bound hA (mul_nonneg (by positivity) hM) hN
    Y Z E Q hQ f h g hg hE h₀
  refine ⟨hi, hb.trans ?_⟩
  let r := ‖E‖ + 1
  have hr : 1 ≤ r := le_add_of_nonneg_left (norm_nonneg _)
  let F := ‖Y.compLpL 2 volume f‖
  change A * (r * M * F + N * ‖f‖) * ‖h‖ ≤ A * r * (M * F + N * ‖f‖) * ‖h‖
  have hsmall := (one_mul _).ge.trans
    (mul_le_mul_of_nonneg_right hr (mul_nonneg hN (norm_nonneg f)))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hsmall) hA) (norm_nonneg h)).trans_eq ?_
  ring

end KineticTheory.Boltzmann.AMSY
