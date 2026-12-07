import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension

/-! # Retaining dissipation when the weighted cutoff pairing diverges -/

open MeasureTheory Metric Filter Set PDEResLib
open scoped ENNReal NNReal Topology SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume`. -/
local notation "N[" p "," q "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume

/-- `commutatorAngularMoment (K.angularTruncation ε) 2` is bounded above by
`commutatorAngularMoment K 2`. -/
private theorem commutatorAngularMoment_cutoff_le (K : CollisionKernel 3) (ε : ℝ) :
    commutatorAngularMoment (K.angularTruncation ε) 2 ≤ commutatorAngularMoment K 2 := by
  change ENNReal.ofReal (2 * Real.pi) * (∫⁻ t in Ioo (-1 : ℝ) 1,
    ENNReal.ofReal ((K.angularTruncation ε).ang t * Real.arccos t ^ (2 : ℝ))) ≤ _
  apply mul_le_mul_right
  exact lintegral_mono fun t => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (K.angularTruncation_ang_le ε t)
      (Real.rpow_nonneg (Real.arccos_nonneg _) _))

/-- If `ν ≤ μ` and `A` is integrable with respect to `μ`, then `∫ x, A x ∂ν` is bounded above by
`∫ x, |A x| ∂μ`. -/
private theorem integral_le_of_submeasure {A : Z → ℝ} {μ ν : Measure Z} (hν : ν ≤ μ)
    (hA : Integrable A μ) : ∫ x, A x ∂ν ≤ ∫ x, |A x| ∂μ :=
  (integral_mono (hA.mono_measure hν) (hA.abs.mono_measure hν) (fun x => le_abs_self (A x))).trans
    (integral_mono_measure hν (ae_of_all _ fun _ => abs_nonneg _) hA.abs)

/-- The cutoff odd diagonal term is bounded by one eighth of the collision difference energy and a
lower-order remainder. -/
private theorem exists_cutoff_odd_diagonal_le
    {K : CollisionKernel 3} {s γ k : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hs : s < 1)
    (hk₀ : 0 < k) {F u : V → ℝ} (hF : Measurable F) (hF₀ : ∀ v, 0 ≤ F v)
    (hu : Measurable u) (hFM : N[2 + γ,1,F] ≠ ⊤)
    (hFMstrong : 1 / 2 ≤ s → N[4 + γ,1,F] ≠ ⊤) (hU : N[γ / 2,2,u] ≠ ⊤) :
    ∃ B : ℝ, ∀ ε, collisionDifferenceEnergyWith (K.angularTruncation ε) F u ≠ ⊤ →
      k * (∫ x, oddCommutatorIntegrandOnFunctions (commutatorCosine k) F u u x
        ∂(K.angularTruncation ε).collisionMeasure) ≤
      (collisionDifferenceEnergyWith (K.angularTruncation ε) F u).toReal / 8 + B := by
  let a := commutatorCosine k
  let O := oddCommutatorIntegrandOnFunctions a F u u
  rcases lt_or_ge s (1 / 2) with hmild | hstrong
  · have hO : Integrable O K.collisionMeasure :=
      integrable_mild_odd_diagonal_commutatorOnFunctions hK hfwd hk hkin hγ hγ₁ hmild
        (measurable_commutatorCosine k) (abs_commutatorCosine_le_one hk₀.le) hF hu hFM hU
    refine ⟨k * (∫ x, |O x| ∂K.collisionMeasure), fun ε _ => ?_⟩
    have hd : 0 ≤ (collisionDifferenceEnergyWith (K.angularTruncation ε) F u).toReal / 8 :=
      div_nonneg ENNReal.toReal_nonneg (by norm_num)
    exact (mul_le_mul_of_nonneg_left
      (integral_le_of_submeasure (collisionMeasure_angularTruncation_le K ε) hO) hk₀.le).trans
        (le_add_of_nonneg_left hd)
  · let η : ℝ := (8 * k)⁻¹
    have hη : 0 < η := by positivity
    let Z₀ := ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3))
    let B := ENNReal.ofReal (1 / η + 5) *
      (Z₀ * commutatorAngularMoment K 2 * N[γ / 2,2,u] ^ 2 * N[4 + γ,1,F])
    have hM : commutatorAngularMoment K 2 ≠ ⊤ :=
      commutatorAngularMoment_ne_top hK hfwd (by norm_num) (by linarith)
    have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM)
        (ENNReal.pow_ne_top hU)) (hFMstrong hstrong))
    refine ⟨k * B.toReal, fun ε hE => ?_⟩
    let J := K.angularTruncation ε
    let E := collisionDifferenceEnergyWith J F u
    have h := lintegral_odd_diagonal_commutatorOnFunctions_le (K := J)
      (K.measurable_angularTruncation_ang hK.measurable_ang ε)
      (hfwd.angularTruncation ε) hk hkin hγ (abs_commutatorCosine_le_one hk₀.le) hF hu
      (M := fun _ => 0) (g := F) measurable_const hF hF₀ (fun _ => le_rfl)
      (fun v => by simpa using le_abs_self (F v)) hη
    dsimp only at h
    have hzero : eLpNorm (fun _ : V => (0 : ℝ)) 1 volume = 0 := by simp
    simp only [mul_zero, hzero, add_zero] at h
    have ht : ‖∫ x, O x ∂J.collisionMeasure‖ₑ ≤ ENNReal.ofReal η * E + B :=
      ((enorm_integral_le_lintegral_enorm _).trans h).trans
        (add_le_add le_rfl (mul_le_mul_right (mul_le_mul_left (mul_le_mul_left
          (mul_le_mul_right (commutatorAngularMoment_cutoff_le K ε) Z₀) _) _) _))
    have hηE : ENNReal.ofReal η * E ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE
    have ht' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hηE, hB⟩) ht
    rw [ENNReal.toReal_add hηE hB, ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le,
      toReal_enorm, Real.norm_eq_abs] at ht'
    have he : k * η = 1 / 8 := by dsimp [η]; field_simp
    calc
      _ ≤ k * (η * E.toReal + B.toReal) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht') hk₀.le
      _ = _ := by rw [mul_add, ← mul_assoc, he]; ring

/-- Infinite collision-difference energy forces the signed weighted cutoff
pairing to tend to minus infinity. Only the velocity moments of (3.14) enter
the finite remainders in this implication. -/
theorem tendsto_cutoff_weighted_self_atBot_of_infinite_energy
    {K : CollisionKernel 3} {s γ k : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hs : s < 1)
    (hk₁ : 1 ≤ k) (hp : 0 ≤ 2 * k - 3 - γ) {F f : V → ℝ}
    (hF : Measurable F) (hF₀ : ∀ v, 0 ≤ F v) (hf : Measurable f)
    (hFi : Integrable (fun v => bracket v ^ (2 + γ) * |F v|))
    (hFMstrong : 1 / 2 ≤ s → N[4 + γ,1,F] ≠ ⊤) :
    let u (v : V) := bracket v ^ k * f v
    Integrable (fun v => bracket v ^ γ * u v ^ 2) →
    Integrable (regularCosineCommutatorIntegrand k F f u) K.collisionMeasure →
    collisionDifferenceEnergyWith K F u = ⊤ →
    Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε) F f
      (fun v => bracket v ^ k * u v)) (𝓝[>] 0) atBot := by
  intro u hui hR hE
  have hu : Measurable u := (continuous_bracket_rpow _).measurable.mul hf
  have hk₀ : 0 < k := by linarith
  have hFM : N[2 + γ,1,F] ≠ ⊤ := by
    have hi : Integrable (fun v => bracket v ^ (2 + γ) * F v) :=
      hFi.congr (ae_of_all _ fun v => by simp only [abs_of_nonneg (hF₀ v)])
    exact (memLp_one_iff_integrable.mpr hi).eLpNorm_ne_top
  have hFM' : N[γ,1,F] ≠ ⊤ :=
    ne_top_of_le_ne_top hFM (weightedNorm_mono (by linarith) 1 F)
  have hFi' : Integrable (fun v => bracket v ^ γ * |F v|) := by
    have hm := (continuous_bracket_rpow γ).measurable.mul hF
    have hi := memLp_one_iff_integrable.mp
      (show MemLp (fun v => bracket v ^ γ * F v) 1 volume from
        ⟨hm.aestronglyMeasurable, hFM'.lt_top⟩)
    simpa only [abs_of_nonneg (hF₀ _)] using hi
  have hU : N[γ / 2,2,u] ≠ ⊤ := by
    have hm : Measurable (fun v : V => bracket v ^ (γ / 2) * u v) :=
      (continuous_bracket_rpow (γ / 2)).measurable.mul hu
    refine ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
      (hui.congr (ae_of_all _ fun v => ?_))).eLpNorm_ne_top
    change bracket v ^ γ * u v ^ 2 = (bracket v ^ (γ / 2) * u v) ^ 2
    have hw : (bracket v ^ (γ / 2)) ^ 2 = bracket v ^ γ := by
      rw [← Real.rpow_two, ← Real.rpow_mul (bracket_pos v).le,
        div_mul_cancel₀ _ (by norm_num)]
    rw [mul_pow (bracket v ^ (γ / 2)) (u v), hw]
  obtain ⟨A, _, _, hA⟩ := integral_collisionDifference_sq_le_cosineCollisionSquare
    hK hfwd hk hkin hγ hs hk₁ hF hF₀ hu hFM' hU
  obtain ⟨B, hB⟩ := exists_cutoff_odd_diagonal_le
    hK hfwd hk hkin hγ hγ₁ hs hk₀ hF hF₀ hu hFM hFMstrong hU
  let R := regularCosineCommutatorIntegrand k F f u
  let C₀ := A / 4 + B + (∫ x, |R x| ∂K.collisionMeasure)
  have hEst (ε : ℝ) (hε : 0 < ε) :
      Cutoff.weakCollision (K.angularTruncation ε) F f (fun v => bracket v ^ k * u v) ≤
        C₀ - (collisionDifferenceEnergyWith (K.angularTruncation ε) F u).toReal / 8 := by
    let J := K.angularTruncation ε
    let D (x : Z) := F x.1.2 * (u (postVel x.1.1 x.1.2 x.2) - u x.1.1) ^ 2
    have hD₀ (x : Z) : 0 ≤ D x := mul_nonneg (hF₀ _) (sq_nonneg _)
    have hD : Integrable D J.collisionMeasure :=
      integrable_collisionDifference_sq_angularTruncation_of_moments
        hK hfwd hk hkin hγ hε hF hF₀ hu hFi' hui
    have hDf : collisionDifferenceEnergyWith J F u =
        ENNReal.ofReal (∫ x, D x ∂J.collisionMeasure) :=
      (ofReal_integral_eq_lintegral_ofReal hD (ae_of_all _ hD₀)).symm
    have hDt : collisionDifferenceEnergyWith J F u ≠ ⊤ := by
      rw [hDf]
      exact ENNReal.ofReal_ne_top
    have hL := integrable_cosineCollisionSquare_of_energy (K := J)
      (hK.angularTruncation ε) (hfwd.angularTruncation ε) hk hkin hγ hs hk₁ hF hF₀ hu hFM' hU hDt
    have hDL := hA (collisionMeasure_angularTruncation_le K ε) hD hL
    have hDreal : (collisionDifferenceEnergyWith J F u).toReal = ∫ x, D x ∂J.collisionMeasure := by
      rw [hDf, ENNReal.toReal_ofReal (integral_nonneg hD₀)]
    rw [← hDreal] at hDL
    have hRaw := integrable_cutoff_diagonal_displacement hK hfwd hk hkin hγ hε
      (measurable_commutatorCosine k) (abs_commutatorCosine_le_one hk₀.le) hF hu hFi hui
    have he := cutoff_weighted_self_eq_cancelled_terms hK hfwd hk hkin hγ hk₀.le hp hε
      hF hF₀ hf hFi' hui hR hRaw
    dsimp only at he
    have hM₀ : 0 ≤ ∫ w : V, F w * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2 :=
      integral_nonneg (fun w => mul_nonneg (hF₀ w)
        (integral_nonneg fun v => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)))
    have hAngle : 0 ≤ angularCosineLoss J (2 * k - 3 - γ) :=
      mul_nonneg (by positivity) (integral_nonneg fun t => mul_nonneg (J.ang_nonneg t)
        (sub_nonneg.mpr ((le_abs_self _).trans (abs_commutatorCosine_le_one hp t))))
    have hMR := mul_nonneg (div_nonneg hAngle (by norm_num : 0 ≤ (2 : ℝ))) hM₀
    have hReg := integral_le_of_submeasure (collisionMeasure_angularTruncation_le K ε) hR
    have hOdd := hB ε hDt
    dsimp only [C₀, R]
    linarith only [he, hDL, hMR, hReg, hOdd]
  have hlim := tendsto_cutoff_collisionDifferenceEnergyWith_toReal_atTop_of_moments
    hK hfwd hk hkin hγ hF hF₀ hu hFi' hui hE
  apply Filter.tendsto_atBot.2
  intro b
  filter_upwards [self_mem_nhdsWithin, Filter.tendsto_atTop.1 hlim (8 * (C₀ - b))]
    with ε hε hb
  have hε' : 0 < ε := hε
  linarith only [hEst ε hε', hb]

/-- For a nonnegative background the cutoff weighted self-collision pairing converges to the
extended pairing as the angular cutoff decreases to zero. -/
private theorem tendsto_cutoff_extendedWeightedSelfCollision_of_nonneg {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hk₁ : 9 / 2 ≤ k) {g f : V → ℝ}
    (hg : Measurable g) (hf : Measurable f)
    (hsmall : N[3 + γ + 2 * s,1,g] ≤ 1)
    (hgn : N[k + γ / 2,2,g] ≠ ⊤) (hfn : N[k + γ / 2,2,f] ≠ ⊤) :
    let F (v : V) := stdMaxwellian 3 v + g v
    (∀ v, 0 ≤ F v) →
    Tendsto (fun ε => Real.toEReal (Cutoff.weakCollision (K.angularTruncation ε) F f
      (fun v => bracket v ^ k * (bracket v ^ k * f v)))) (𝓝[>] 0)
      (𝓝 (extendedWeightedSelfCollision K γ k F f)) := by
  intro F hF₀
  have hgm := ne_top_of_le_ne_top ENNReal.one_ne_top hsmall
  let u (v : V) := bracket v ^ k * f v
  by_cases hE : collisionDifferenceEnergyWith K F u = ⊤
  · let M := stdMaxwellianPowerRealSchwartz 3 1 one_pos
    have hM (v : V) : M v = stdMaxwellian 3 v := by
      rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
    have hF : Measurable F := continuous_maxwellian.measurable.add hg
    have hu : Measurable u := (continuous_bracket_rpow _).measurable.mul hf
    have hg' {w : ℝ} (hw : w ≤ 3 + γ + 2 * s) : N[w,1,g] ≤ N[3 + γ + 2 * s,1,g] :=
      weightedNorm_mono hw 1 g
    have hFm {w : ℝ} (hw : w ≤ 3 + γ + 2 * s) : N[w,1,F] ≠ ⊤ := by
      let A (v : V) := bracket v ^ w * M v
      let B (v : V) := bracket v ^ w * g v
      have hA : Measurable A := (continuous_bracket_rpow _).measurable.mul M.continuous.measurable
      have hB : Measurable B := (continuous_bracket_rpow _).measurable.mul hg
      have he : (fun v => bracket v ^ w * F v) = A + B := by
        funext v
        change bracket v ^ w * (stdMaxwellian 3 v + g v) = _
        simp only [Pi.add_apply, A, B, hM, mul_add]
      rw [he]
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
        ⟨weightedSchwartz_eLpNorm_ne_top _ _ M, ne_top_of_le_ne_top hgm (hg' hw)⟩)
        (eLpNorm_add_le hA.aestronglyMeasurable hB.aestronglyMeasurable le_rfl)
    have hFi : Integrable (fun v => bracket v ^ (2 + γ) * |F v|) := by
      have h := memLp_one_iff_integrable.mp
        (show MemLp (fun v => bracket v ^ (2 + γ) * F v) 1 volume from
          ⟨((continuous_bracket_rpow _).measurable.mul hF).aestronglyMeasurable,
            (hFm (by linarith)).lt_top⟩)
      simpa only [abs_of_nonneg (hF₀ _)] using h
    have hUe (v : V) : bracket v ^ (γ / 2) * u v = bracket v ^ (k + γ / 2) * f v := by
      dsimp [u]
      rw [← mul_assoc, ← Real.rpow_add (bracket_pos v), add_comm]
    have hui : Integrable (fun v => bracket v ^ γ * u v ^ 2) := by
      let U (v : V) := bracket v ^ (γ / 2) * u v
      have hUm : Measurable U := (continuous_bracket_rpow _).measurable.mul hu
      have hU : eLpNorm U 2 volume ≠ ⊤ := by simpa only [U, hUe] using hfn
      refine ((memLp_two_iff_integrable_sq hUm.aestronglyMeasurable).mp
        ⟨hUm.aestronglyMeasurable, hU.lt_top⟩).congr (ae_of_all _ fun v => ?_)
      dsimp only [U]
      rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul (bracket_pos v).le,
        div_mul_cancel₀ _ (by norm_num)]
    obtain ⟨B, _, hR⟩ := exists_regular_weighted_self_bounds_of_measurable hK hfwd hk hkin
      hs hγ.le hγ₁ hk₁ one_pos M
    have hgm' := hg' (show 2 + γ ≤ 3 + γ + 2 * s by linarith)
    have hgmReal : N[2 + γ,1,g].toReal ≤ 1 := by
      simpa using (ENNReal.toReal_mono ENNReal.one_ne_top (hgm'.trans hsmall))
    obtain ⟨hRi, _, _, _⟩ := hR hg hf (ne_top_of_le_ne_top hgm hgm') hgn hfn hgmReal
    have he : (M : V → ℝ) + g = F := funext fun v => by
      change M v + g v = stdMaxwellian 3 v + g v
      rw [hM]
    rw [he] at hRi
    have h := tendsto_cutoff_weighted_self_atBot_of_infinite_energy hK hfwd hk hkin hγ.le hγ₁ hs
      (by linarith) (by linarith) hF hF₀ hf hFi (fun _ => hFm (by linarith)) hui hRi hE
    change collisionDifferenceEnergyWith K F (fun v => bracket v ^ k * f v) = ⊤ at hE
    rw [extendedWeightedSelfCollision, if_pos hE]
    exact EReal.tendsto_coe_atBot.comp h
  · have h := tendsto_cutoff_weighted_self_maxwellian_add_of_energy hK hfwd hk hkin hγ hγ₁
      hs₀ hs hk₁ hg hf hgm hgn hfn hF₀ hE
    change collisionDifferenceEnergyWith K F (fun v => bracket v ^ k * f v) ≠ ⊤ at hE
    rw [extendedWeightedSelfCollision, if_neg hE]
    exact EReal.tendsto_coe.mpr h

/-- With the Lebesgue norms of (3.14), the weighted cutoff pairing has an
extended real limit for any measurable representative of the inputs. -/
theorem tendsto_cutoff_extendedWeightedSelfCollision_maxwellian_add {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hk₁ : 9 / 2 ≤ k) {g f : V → ℝ}
    (hg : Measurable g) (hf : Measurable f) (hsmall : N[3 + γ + 2 * s,1,g] ≤ 1)
    (hgn : N[k + γ / 2,2,g] ≠ ⊤) (hfn : N[k + γ / 2,2,f] ≠ ⊤) :
    let F (v : V) := stdMaxwellian 3 v + g v
    (∀ᵐ v ∂volume, 0 ≤ F v) →
    Tendsto (fun ε => Real.toEReal (Cutoff.weakCollision (K.angularTruncation ε) F f
      (fun v => bracket v ^ k * (bracket v ^ k * f v)))) (𝓝[>] 0)
      (𝓝 (extendedWeightedSelfCollision K γ k F f)) := by
  intro F hF
  obtain ⟨g', hg', he, hPos⟩ := exists_ae_eq_nonnegative_maxwellian_add hg hF
  have hN (p : ℝ) (q : ℝ≥0∞) : N[p,q,g'] = N[p,q,g] :=
    eLpNorm_congr_ae (he.mono fun v hv => by simp only [hv])
  let F' (v : V) := stdMaxwellian 3 v + g' v
  have hF' : F' =ᵐ[volume] F := he.mono fun v hv => by simp only [F', F, hv]
  let φ (v : V) := bracket v ^ k * (bracket v ^ k * f v)
  have hQ (ε : ℝ) : Cutoff.weakCollision (K.angularTruncation ε) F' f φ =
      Cutoff.weakCollision (K.angularTruncation ε) F f φ := by
    unfold Cutoff.weakCollision
    apply integral_congr_ae
    refine ae_of_all _ fun v => integral_congr_ae ?_
    filter_upwards [hF'] with w hw
    rw [hw]
  have h := tendsto_cutoff_extendedWeightedSelfCollision_of_nonneg hK hfwd hk hkin hγ hγ₁
    hs₀ hs hk₁ hg' hf (by simpa only [hN] using hsmall) (by simpa only [hN] using hgn) hfn hPos
  change Tendsto (fun ε => Real.toEReal (Cutoff.weakCollision (K.angularTruncation ε) F' f φ))
    (𝓝[>] 0) (𝓝 (extendedWeightedSelfCollision K γ k F' f)) at h
  simpa only [hQ, extendedWeightedSelfCollision_congr_ae K γ k hF' EventuallyEq.rfl, φ] using h

end KineticTheory.Boltzmann.AMSY
