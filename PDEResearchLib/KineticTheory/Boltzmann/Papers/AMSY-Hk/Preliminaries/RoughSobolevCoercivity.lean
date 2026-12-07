import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.CompactWeightedEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorEnergy
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Fourier.Basic

/-! # Appendix B on the weighted Sobolev form domain -/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- Assume `∀ v, 0 ≤ F v`, `F` is measurable, `u` is measurable, and `v` is measurable. Then
`collisionDifferenceEnergyWith K F v` is bounded above by `2 * (collisionDifferenceEnergyWith K F
u + collisionDifferenceEnergyWith K F (fun z => v z - u z))`. -/
private theorem collisionDifferenceEnergyWith_le_twice_add
    (K : CollisionKernel 3) {F u v : V → ℝ} (hF : ∀ v, 0 ≤ F v)
    (hFm : Measurable F) (hu : Measurable u) (hv : Measurable v) :
    collisionDifferenceEnergyWith K F v ≤
      2 * (collisionDifferenceEnergyWith K F u +
        collisionDifferenceEnergyWith K F (fun z => v z - u z)) := by
  let p (x : Z) := postVel x.1.1 x.1.2 x.2
  let A (x : Z) := F x.1.2 * (u (p x) - u x.1.1) ^ 2
  let B (x : Z) := F x.1.2 * ((v (p x) - u (p x)) - (v x.1.1 - u x.1.1)) ^ 2
  have hA : Measurable A := by unfold A p; fun_prop
  have hB : Measurable B := by unfold B p; fun_prop
  have hA₀ (x : Z) : 0 ≤ A x := mul_nonneg (hF _) (sq_nonneg _)
  have hB₀ (x : Z) : 0 ≤ B x := mul_nonneg (hF _) (sq_nonneg _)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal 2 * (ENNReal.ofReal (A x) + ENNReal.ofReal (B x))
        ∂K.collisionMeasure := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_add (hA₀ x) (hB₀ x), ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      change F x.1.2 * (v (p x) - v x.1.1) ^ 2 ≤ 2 * (A x + B x)
      have hh : (v (p x) - v x.1.1) ^ 2 ≤
          2 * ((u (p x) - u x.1.1) ^ 2 +
            ((v (p x) - u (p x)) - (v x.1.1 - u x.1.1)) ^ 2) := by
        nlinarith only [sq_nonneg ((u (p x) - u x.1.1) -
          ((v (p x) - u (p x)) - (v x.1.1 - u x.1.1)))]
      exact (mul_le_mul_of_nonneg_left hh (hF _)).trans_eq (by dsimp [A, B]; ring)
    _ = _ := by
      have hm : Measurable (fun x => ENNReal.ofReal (A x) + ENNReal.ofReal (B x)) :=
        hA.ennreal_ofReal.add hB.ennreal_ofReal
      rw [lintegral_const_mul _ hm,
        lintegral_add_left hA.ennreal_ofReal, ENNReal.ofReal_ofNat]
      rfl

/-- Assume `w` is measurable, `∀ n, Measurable (w' n)`, the map `fun n => eLpNorm (fun v => w' n v
- w v) 2 volume` converges to `0` at infinity, `b` converges to `B` at infinity, and `∀ n,
fracDiffENorm volume univ 2 s (w' n) ^ 2 ≤ b n`. Then `fracDiffENorm volume univ 2 s w ^ 2` is
bounded above by `B`. -/
private theorem fracDiffENorm_sq_le_limit_bound {s : ℝ} {w : V → ℝ} {w' : ℕ → V → ℝ}
    (hwm : Measurable w) (hw'm : ∀ n, Measurable (w' n))
    (h₂ : Tendsto (fun n => eLpNorm (fun v => w' n v - w v) 2 volume) atTop (𝓝 0))
    {b : ℕ → ℝ≥0∞} {B : ℝ≥0∞} (hb : Tendsto b atTop (𝓝 B))
    (hle : ∀ n, fracDiffENorm volume univ 2 s (w' n) ^ 2 ≤ b n) :
    fracDiffENorm volume univ 2 s w ^ 2 ≤ B := by
  have hmeas := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
    (fun n => (hw'm n).aestronglyMeasurable) hwm.aestronglyMeasurable h₂
  obtain ⟨ns, hns, ha⟩ := hmeas.exists_seq_tendsto_ae
  have hf := fracDiffENorm_le_liminf (μ := volume) (Ω := univ) (p := 2) (s := s)
    (f := fun n => w' (ns n)) (g := w) (fun n => by simpa using (hw'm (ns n)).aestronglyMeasurable)
    (by simpa using ha)
  have hsqrt (n : ℕ) :
      fracDiffENorm volume univ 2 s (w' (ns n)) ≤ b (ns n) ^ (1 / 2 : ℝ) := by
    have h := ENNReal.rpow_le_rpow (hle (ns n)) (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h
    simpa using h
  have ht := ((hb.comp hns.tendsto_atTop).ennrpow_const (1 / 2)).liminf_eq
  change liminf (fun n => b (ns n) ^ (1 / 2 : ℝ)) atTop = _ at ht
  have hd := hf.trans (liminf_le_liminf (Eventually.of_forall hsqrt))
  rw [ht] at hd
  have he : (B ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = B := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  exact (pow_le_pow_left' hd 2).trans_eq he

/-- The transported collision estimate controls the Sobolev norm by the collision difference
energy and the weighted $L^2$ norm. -/
private theorem transport_collision_sobolev_bound {K : CollisionKernel 3} {s γ : ℝ}
    {F u : V → ℝ} {v : ℕ → V → ℝ} (hF : Measurable F) (hF₀ : ∀ x, 0 ≤ F x)
    (hu : Measurable u) (hv : ∀ n, Measurable (v n))
    (h₂ : Tendsto (fun n => eLpNorm (fun x => bracket x ^ (γ / 2) * (v n x - u x))
      2 volume) atTop (𝓝 0))
    (hE : Tendsto (fun n => collisionDifferenceEnergyWith K F (fun x => v n x - u x))
      atTop (𝓝 0)) {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (hbound : ∀ n, fracDiffENorm volume univ 2 s (fun x => bracket x ^ (γ / 2) * v n x) ^ 2 ≤
      D * (collisionDifferenceEnergyWith K F (v n) +
        eLpNorm (fun x => bracket x ^ (γ / 2) * v n x) 2 volume ^ 2)) :
    fracDiffENorm volume univ 2 s (fun x => bracket x ^ (γ / 2) * u x) ^ 2 ≤
      (2 * D) * (collisionDifferenceEnergyWith K F u +
        eLpNorm (fun x => bracket x ^ (γ / 2) * u x) 2 volume ^ 2) := by
  let w (x : V) := bracket x ^ (γ / 2) * u x
  let q (n : ℕ) (x : V) := bracket x ^ (γ / 2) * v n x
  have hw : Measurable w := (continuous_bracket_rpow _).measurable.mul hu
  have hq (n : ℕ) : Measurable (q n) := (continuous_bracket_rpow _).measurable.mul (hv n)
  let X (n : ℕ) := eLpNorm (fun x => q n x - w x) 2 volume
  let Y (n : ℕ) := collisionDifferenceEnergyWith K F (fun x => v n x - u x)
  let E := collisionDifferenceEnergyWith K F u
  let W := eLpNorm w 2 volume
  have hx : Tendsto X atTop (𝓝 0) := by simpa only [X, q, w, mul_sub] using h₂
  let b (n : ℕ) := D * (2 * (E + Y n) + (W + X n) ^ 2)
  have hb : Tendsto b atTop (𝓝 (D * (2 * E + W ^ 2))) := by
    have hL := ENNReal.Tendsto.const_mul ((tendsto_const_nhds (x := E)).add hE)
      (a := 2) (Or.inr ENNReal.ofNat_ne_top)
    have hR := ((tendsto_const_nhds (x := W)).add hx).ennrpow_const 2
    simpa only [b, Y, add_zero, ENNReal.rpow_two] using
      ENNReal.Tendsto.const_mul (hL.add hR) (a := D) (Or.inr hD)
  have hle (n : ℕ) : eLpNorm (q n) 2 volume ≤ W + X n := by
    have h := eLpNorm_add_le (μ := volume) (p := 2) hw.aestronglyMeasurable
      ((hq n).sub hw).aestronglyMeasurable (by norm_num)
    have he : q n - w = (fun x => q n x - w x) := rfl
    rw [add_comm w (q n - w), sub_add_cancel, he] at h
    exact h
  have h := fracDiffENorm_sq_le_limit_bound hw hq hx hb fun n =>
    (hbound n).trans (mul_le_mul_right (add_le_add
      (collisionDifferenceEnergyWith_le_twice_add K hF₀ hF hu (hv n))
      (pow_le_pow_left' (hle n) 2)) D)
  refine h.trans ?_
  change D * (2 * E + W ^ 2) ≤ (2 * D) * (E + W ^ 2)
  rw [mul_comm 2 D, mul_assoc D, mul_add (2 : ℝ≥0∞)]
  exact mul_le_mul_right (add_le_add le_rfl (le_mul_of_one_le_left'
    (by norm_num : (1 : ℝ≥0∞) ≤ 2))) D

/-- Fractional Sobolev coercivity of the collision form for the nonnegative
perturbative backgrounds of Appendix B. It holds on the weighted Sobolev
domain, with the same smallness moment as the Schwartz estimate. -/
theorem exists_weighted_fracDiff_sq_le_collisionDifferenceEnergyWith_add
    {K : CollisionKernel 3} {s γ a c C : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2) (ha : a ∈ Ioc 0 (Real.pi / 2))
    (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s)) :
    ∃ D δ : ℝ≥0∞, D ≠ ⊤ ∧ 0 < δ ∧ ∀ {F : V → ℝ}, Measurable F → (∀ v, 0 ≤ F v) →
      (∫⁻ v, ENNReal.ofReal (bracket v ^ max 2 (2 * s + γ) * |F v - stdMaxwellian 3 v|)) ≤ δ →
      Integrable (fun v => bracket v ^ (2 + γ) * F v) →
      ∀ {u : V → ℝ}, Measurable u →
        let w (v : V) := bracket v ^ (γ / 2) * u v
        MemLp w 2 volume → fracDiffENorm volume univ 2 s w ≠ ⊤ →
        fracDiffENorm volume univ 2 s w ^ 2 ≤
          D * (collisionDifferenceEnergyWith K F u + eLpNorm w 2 volume ^ 2) := by
  let b := max 2 (2 * s + γ)
  have hkin' (r : ℝ) (hr : 0 < r) := hkin r hr.le
  obtain ⟨A, δ₀, hA, hδ₀, hCore⟩ := exists_enorm_sq_ofSchwartz_le_collisionDifferenceEnergyWith_add
    hK hs₀ hs hfwd hk hkin' hγ hγ₂ ha hc hC hang
  let δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ zero_lt_one
  let C₀ := fracFourierConst (Module.finrank ℝ V) s
  have hC₀ : C₀ ≠ ⊤ := fracFourierConst_ne_top _ hs₀ hs
  let D := (C₀ * A) + 1
  have hD : D ≠ ⊤ := by unfold D; finiteness
  have hD₀ : D ≠ 0 := (zero_lt_one.trans_le le_add_self).ne'
  refine ⟨2 * (2 * D), δ, by finiteness, hδ, ?_⟩
  intro F hF hF₀ hSmall hFi u hu w hw₂ hwf
  have hFfin := (memLp_one_iff_integrable.mpr hFi).eLpNorm_ne_top
  have hb : b ≤ 2 + γ := max_le (by linarith) (by linarith)
  have hFb : Integrable (fun v => bracket v ^ b * F v) := by
    refine hFi.mono' ((continuous_bracket_rpow _).measurable.mul hF).aestronglyMeasurable ?_
    exact ae_of_all _ fun v => by
      change ‖bracket v ^ b * F v‖ ≤ bracket v ^ (2 + γ) * F v
      rw [Real.norm_of_nonneg (mul_nonneg (bracket_rpow_nonneg _ _) (hF₀ v))]
      exact mul_le_mul_of_nonneg_right (bracket_rpow_mono hb) (hF₀ v)
  have hG : Integrable (fun v => bracket v ^ b * |F v - stdMaxwellian 3 v|) := by
    let q (v : V) := bracket v ^ b * |F v - stdMaxwellian 3 v|
    have hq : Measurable q := (continuous_bracket_rpow _).measurable.mul
      (continuous_abs.measurable.comp (hF.sub continuous_maxwellian.measurable))
    refine ⟨hq.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    change (∫⁻ v, ‖q v‖ₑ) < ⊤
    have hq₀ (v : V) : 0 ≤ q v := mul_nonneg (bracket_rpow_nonneg _ _) (abs_nonneg _)
    simp only [← ofReal_norm, Real.norm_of_nonneg (hq₀ _)]
    exact hSmall.trans_lt ((min_le_right δ₀ 1).trans_lt ENNReal.one_lt_top)
  have hSch (g : S) :
      let v (x : V) := bracket x ^ (γ / 2) * g x
      fracDiffENorm volume univ 2 s v ^ 2 ≤
        D * (collisionDifferenceEnergyWith K F g + eLpNorm v 2 volume ^ 2) := by
    intro v
    let G := g.postcompCLM Complex.ofRealCLM
    let Q := SchwartzMap.smulLeftCLM ℂ (bracketWeight (γ / 2)) G
    have hQ (x : V) : Q x = (v x : ℂ) := by
      rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _)]
      change bracketWeight (γ / 2) x * (g x : ℂ) = _
      rw [bracketWeight_eq, Complex.ofReal_mul]
    have hFrac : fracDiffENorm volume univ 2 s (Q : V → ℂ) = fracDiffENorm volume univ 2 s v := by
      apply fracDiffENorm_congr_norm
      intro x y
      rw [hQ, hQ, ← Complex.ofReal_sub, Complex.norm_real]
    have hS := fracDiffENorm_two_sq_eq (Q.memLp 2) s
    rw [hFrac] at hS
    have hExp :
        (Q.memLp 2).toLp Q = BesselPotentialSpace.toL2 ℂ hs₀.le
          (BesselPotentialSpace.ofSchwartz (s := s) Q) := by
      rw [BesselPotentialSpace.toL2_ofSchwartz]
      rfl
    rw [hExp, BesselPotentialSpace.coe_toL2] at hS
    have hHom := BesselPotentialSpace.homogeneousSobolevENorm_le_enorm hs₀.le le_rfl
      (BesselPotentialSpace.ofSchwartz (s := s) Q)
    have hCore' := hCore hF hF₀ hG (hSmall.trans (min_le_left _ _)) g
    rw [WeightedBesselPotentialSpace.enorm_def, WeightedBesselPotentialSpace.toBessel_ofSchwartz]
      at hCore'
    have hW : (∫⁻ x : V, ENNReal.ofReal (bracket x ^ γ * g x ^ 2)) =
        eLpNorm v 2 volume ^ 2 := by
      rw [eLpNorm_two_sq]
      apply lintegral_congr
      intro x
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
      congr 1
      change _ = (bracket x ^ (γ / 2) * g x) ^ 2
      have hweight : (bracket x ^ (γ / 2)) ^ 2 = bracket x ^ γ := by
        rw [← Real.rpow_two, ← Real.rpow_mul (bracket_pos x).le,
          div_mul_cancel₀ _ (by norm_num)]
      rw [mul_pow (bracket x ^ (γ / 2)) (g x), hweight]
    rw [hW] at hCore'
    rw [hS]
    exact ((mul_le_mul_right ((pow_le_pow_left' hHom 2).trans hCore') C₀).trans_eq
      (by rw [mul_assoc])).trans (mul_le_mul_left le_self_add _)
  have hCompact {v : V → ℝ} (hvm : Measurable v) {R : ℝ} (hR : 0 ≤ R)
      (hvs : ∀ x, R < ‖x‖ → v x = 0)
      (h₂ : MemLp (fun x => bracket x ^ (γ / 2) * v x) 2 volume)
      (hf : fracDiffENorm volume univ 2 s (fun x => bracket x ^ (γ / 2) * v x) ≠ ⊤) :
      fracDiffENorm volume univ 2 s (fun x => bracket x ^ (γ / 2) * v x) ^ 2 ≤
        (2 * D) * (collisionDifferenceEnergyWith K F v +
          eLpNorm (fun x => bracket x ^ (γ / 2) * v x) 2 volume ^ 2) := by
    obtain ⟨p, q, hpq, hp₂, _, hpE⟩ :=
      exists_weighted_schwartz_approx_collisionDifferenceEnergyWith_of_support
        hK hs₀ hs hfwd hk hkin' hγ hγ₂ ha hc hC hR hang hF hF₀ hFb hvm hvs h₂ hf
    have h₂' : Tendsto (fun n => eLpNorm (fun x => bracket x ^ (γ / 2) * (p n x - v x))
        2 volume) atTop (𝓝 0) := by simpa only [hpq, mul_sub] using hp₂
    exact transport_collision_sobolev_bound hF hF₀ hvm
      (fun n => (p n).continuous.measurable) h₂' hpE hD (fun n => hSch (p n))
  by_cases hE : collisionDifferenceEnergyWith K F u = ⊤
  · rw [hE, top_add, ENNReal.mul_top (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hD₀))]
    exact le_top
  obtain ⟨v, hv, hvs, hE', h₂', hfin₂, hfinF⟩ :=
    exists_compactlySupported_approx_collisionDifferenceEnergyWith
      hK hfwd hk hkin hγ hs hF hF₀ hu hFfin hw₂.eLpNorm_ne_top hE
  have h₂'' : Tendsto (fun n => eLpNorm (fun x => bracket x ^ (γ / 2) * (v n x - u x))
      2 volume) atTop (𝓝 0) := by
    have he (n : ℕ) : (fun x => bracket x ^ (γ / 2) * (v n x - u x)) =
        -(fun x => bracket x ^ (γ / 2) * (u x - v n x)) := by
      ext x
      simp only [Pi.neg_apply, ← mul_neg, neg_sub]
    simpa only [he, eLpNorm_neg] using h₂'
  have hE'' : Tendsto (fun n => collisionDifferenceEnergyWith K F (fun x => v n x - u x))
      atTop (𝓝 0) := by
    have he (n : ℕ) : collisionDifferenceEnergyWith K F (fun x => v n x - u x) =
        collisionDifferenceEnergyWith K F (fun x => u x - v n x) := by
      apply lintegral_congr
      intro x
      congr 2
      ring
    simpa only [he] using hE'
  exact transport_collision_sobolev_bound hF hF₀ hu hv h₂'' hE'' (by finiteness)
    (fun n => hCompact (hv n) (by positivity) (fun x hx => hvs n x hx.le)
      (hfin₂ n) (hfinF hs₀ hwf n))

end KineticTheory.Boltzmann.AMSY
