import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.CommutatorLimit
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.Diagonal
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.SliceEnergy

/-! # Transfer of the diagonal and commutator bounds along strong velocity approximations -/

open Filter MeasureTheory Set PDEResLib
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)

private theorem abs_sub_abs_self_le {a b : ℝ} (hb : 0 ≤ b) :
    |a - (|a|)| ≤ 2 * |a - b| := by
  rcases le_total 0 a with ha | ha
  · simp [abs_of_nonneg ha]
  · rw [abs_of_nonpos ha, abs_of_nonpos (by linarith : a - -a ≤ 0),
      abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
    linarith

theorem tendsto_modified_diagonal_components
    {K : CollisionKernel 3} {s γ ρ κ T t : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T) (ht : t ≤ T)
    {f h : V → ℝ} (hf : Measurable f) (hh : Measurable h) (hf₂ : MemLp f 2 volume)
    (hf₀ : 0 ≤ᵐ[volume] f) (hE : nonIsotropicEnergy K h ≠ ⊤) {F H : ℕ → S}
    (hF : Tendsto (fun n => eLpNorm ((F n : V → ℝ) - f) 2 volume) atTop (𝓝 0))
    (hH : Tendsto (fun n => nonIsotropicEnergy K ((H n : V → ℝ) - h)) atTop (𝓝 0)) :
    let m := muKappa ρ κ t
    let D := collisionDifferenceEnergyWith K (fun v => m v * |f v|) h
    Tendsto (fun n => (collisionDifferenceEnergyWith K (fun v => m v * |F n v|) (H n)).toReal)
      atTop (𝓝 D.toReal) ∧
    Tendsto (fun n => (collisionDifferenceEnergyWith K
      (fun v => m v * |F n v - (|F n v|)|) (H n)).toReal) atTop (𝓝 0) ∧
    Tendsto (fun n => (eLpNorm (F n) 2 volume).toReal)
      atTop (𝓝 (eLpNorm f 2 volume).toReal) := by
  intro m D
  have hm (n : ℕ) := (F n).continuous.measurable
  have h₂ (n : ℕ) := (F n).memLp 2 (volume : Measure V)
  have hhm (n : ℕ) := (H n).continuous.measurable
  let Fn (n : ℕ) (v : V) := F n v - |F n v|
  have hfm (n : ℕ) : Measurable (Fn n) :=
    (hm n).sub (continuous_abs.measurable.comp (hm n))
  have hf₂' (n : ℕ) : MemLp (Fn n) 2 volume := (h₂ n).sub ((h₂ n).abs)
  have hFn : Tendsto (fun n => eLpNorm (Fn n - (0 : V → ℝ)) 2 volume) atTop (𝓝 0) := by
    have hlim := ENNReal.Tendsto.const_mul (a := 2) hF
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) fun n => ?_
    rw [sub_zero]
    calc
      _ ≤ eLpNorm ((2 : ℝ) • ((F n : V → ℝ) - f)) 2 volume := by
        refine eLpNorm_mono_ae ?_
        filter_upwards [hf₀] with v hv
        simpa [Fn, Real.norm_eq_abs, abs_mul] using abs_sub_abs_self_le (a := F n v) hv
      _ = _ := by
        rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
  have hDroot := tendsto_modified_differenceEnergy_root hK hβ hκ hT ht hf hh
    hm hhm hf₂ h₂ hE hF hH
  have hEroot := tendsto_modified_differenceEnergy_root hK hβ hκ hT ht
    (f := (0 : V → ℝ)) measurable_zero hh hfm hhm (MemLp.zero) hf₂' hE hFn hH
  have hsq (u : ℝ≥0∞) : (u ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = u := by
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have hd := Tendsto.ennrpow_const 2 hDroot
  have he := Tendsto.ennrpow_const 2 hEroot
  simp only [hsq] at hd he
  rw [show collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |(0 : V → ℝ) v|) h =
    0 by simp [collisionDifferenceEnergyWith]] at he
  obtain ⟨A, hA, hDb⟩ := exists_modified_background_differenceEnergy_le_of_memLp hK hβ hκ hT
  have hDfin : D ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hDb t ht hf₂ hh hE)
  have hDr := (ENNReal.tendsto_toReal hDfin).comp hd
  have hEr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
  have hNr := (ENNReal.tendsto_toReal hf₂.eLpNorm_ne_top).comp
    (tendsto_eLpNorm_of_tendsto_eLpNorm_sub (fun n => (hm n).aestronglyMeasurable) hf₂ hF)
  exact ⟨hDr, hEr, hNr⟩

/-- Lemma 4.6 passes to strong velocity approximations of a nonnegative background.
The scalar remainder inputs are the limits of the corresponding Sobolev norms. -/
theorem exists_modified_diagonal_le_of_strong_approximation
    {K : CollisionKernel 3} {s γ ρ κ T s' : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hs' : 0 < s') (hss' : s' < s) (hs'₃ : s' < 3 / 4)
    (hβ' : -(3 / 2 : ℝ) < γ + 2 * s') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ {f h : V → ℝ}
      (_ : Measurable f) (_ : Measurable h) (_ : MemLp f 2 volume)
      (_ : 0 ≤ᵐ[volume] f) (_ : nonIsotropicEnergy K h ≠ ⊤)
      (F H : ℕ → S) (q w a b : ℝ),
      Tendsto (fun n => eLpNorm ((F n : V → ℝ) - f) 2 volume) atTop (𝓝 0) →
      Tendsto (fun n => nonIsotropicEnergy K ((H n : V → ℝ) - h)) atTop (𝓝 0) →
      Tendsto (fun n => modifiedWeakCollision K ρ κ t (F n) (H n) (H n)) atTop (𝓝 q) →
      Tendsto (fun n => (weightedVelocityEnergy (γ + 2 * s) (H n)).toReal) atTop (𝓝 w) →
      Tendsto (fun n => ‖(WeightedBesselPotentialSpace.ofSchwartz
        ((H n).postcompCLM Complex.ofRealCLM) :
        WeightedBesselPotentialSpace V ℂ s' (γ / 2) 2)‖ ^ 2)
        atTop (𝓝 a) →
      Tendsto (fun n => ‖(BesselPotentialSpace.ofSchwartz ((F n).postcompCLM Complex.ofRealCLM) :
        BesselPotentialSpace V ℂ (2 * s') 2)‖) atTop (𝓝 b) →
      let D := collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f v|) h
      let N := (eLpNorm f 2 volume).toReal
      q ≤ -(1 / 4 : ℝ) * D.toReal + C * (if -(3 / 2 : ℝ) < γ then N * w
        else min (N * (a + w)) (b * w)) := by
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith
  obtain ⟨C, hC, hbound⟩ := exists_modifiedWeakCollision_diagonal_le_dissipation_signed
    hK hκ hT₀ hT hs' hss' hs'₃ hβ'
  refine ⟨C, hC, ?_⟩
  intro t ht f h hf hh hf₂ hf₀ hE F H q w a b hF hH hq hw ha hb D N
  obtain ⟨hDr, hEr, hNr⟩ := tendsto_modified_diagonal_components hK hβ hκ hT ht.2
    hf hh hf₂ hf₀ hE hF hH
  have hR := (tendsto_const_nhds (x := -(1 / 4 : ℝ))).mul hDr
  have hrem : Tendsto (fun n => if -(3 / 2 : ℝ) < γ then
      (eLpNorm (F n) 2 volume).toReal * (weightedVelocityEnergy (γ + 2 * s) (H n)).toReal
      else min ((eLpNorm (F n) 2 volume).toReal *
        (‖(WeightedBesselPotentialSpace.ofSchwartz ((H n).postcompCLM Complex.ofRealCLM) :
          WeightedBesselPotentialSpace V ℂ s' (γ / 2) 2)‖ ^ 2 +
          (weightedVelocityEnergy (γ + 2 * s) (H n)).toReal))
        (‖(BesselPotentialSpace.ofSchwartz ((F n).postcompCLM Complex.ofRealCLM) :
          BesselPotentialSpace V ℂ (2 * s') 2)‖ *
          (weightedVelocityEnergy (γ + 2 * s) (H n)).toReal))
      atTop (𝓝 (if -(3 / 2 : ℝ) < γ then N * w else min (N * (a + w)) (b * w))) := by
    split_ifs
    · exact hNr.mul hw
    · exact (hNr.mul (ha.add hw)).min (hb.mul hw)
  have hlim := (hR.add (hrem.const_mul C)).add (hEr.div_const 2)
  simp only [ENNReal.toReal_zero, zero_div, add_zero] at hlim
  refine le_of_tendsto_of_tendsto hq hlim (Eventually.of_forall fun n => ?_)
  simpa only [Function.comp_apply, ENNReal.toReal_pow, toReal_enorm] using
    hbound t ht (F n) (H n)

/-- The test-side bound of Lemma 4.6 requires only L² convergence of the background. -/
theorem exists_modified_diagonal_le_of_strong_approximation_testSobolev
    {K : CollisionKernel 3} {s γ ρ κ T s' : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hs' : 0 < s') (hss' : s' < s) (hs'₃ : s' < 3 / 4)
    (hβ' : -(3 / 2 : ℝ) < γ + 2 * s') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ {f h : V → ℝ}
      (_ : Measurable f) (_ : Measurable h) (_ : MemLp f 2 volume)
      (_ : 0 ≤ᵐ[volume] f) (_ : nonIsotropicEnergy K h ≠ ⊤)
      (F H : ℕ → S) (q w a : ℝ),
      Tendsto (fun n => eLpNorm ((F n : V → ℝ) - f) 2 volume) atTop (𝓝 0) →
      Tendsto (fun n => nonIsotropicEnergy K ((H n : V → ℝ) - h)) atTop (𝓝 0) →
      Tendsto (fun n => modifiedWeakCollision K ρ κ t (F n) (H n) (H n)) atTop (𝓝 q) →
      Tendsto (fun n => (weightedVelocityEnergy (γ + 2 * s) (H n)).toReal) atTop (𝓝 w) →
      Tendsto (fun n => ‖(WeightedBesselPotentialSpace.ofSchwartz
        ((H n).postcompCLM Complex.ofRealCLM) :
        WeightedBesselPotentialSpace V ℂ s' (γ / 2) 2)‖ ^ 2) atTop (𝓝 a) →
      let D := collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f v|) h
      q ≤ -(1 / 4 : ℝ) * D.toReal + C * (eLpNorm f 2 volume).toReal *
        (if -(3 / 2 : ℝ) < γ then w else a + w) := by
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith
  obtain ⟨C, hC, hbound⟩ := exists_modified_diagonal_limit_le_dissipation_signed
    hK hκ hT₀ hT hs' hss' hs'₃ hβ'
  refine ⟨C, hC, ?_⟩
  intro t ht f h hf hh hf₂ hf₀ hE F H q w a hF hH hq hw ha D
  obtain ⟨hDr, hEr, hNr⟩ := tendsto_modified_diagonal_components hK hβ hκ hT ht.2
    hf hh hf₂ hf₀ hE hF hH
  have hrem : Tendsto (fun n => if -(3 / 2 : ℝ) < γ then
      (weightedVelocityEnergy (γ + 2 * s) (H n)).toReal else
      ‖(WeightedBesselPotentialSpace.ofSchwartz ((H n).postcompCLM Complex.ofRealCLM) :
        WeightedBesselPotentialSpace V ℂ s' (γ / 2) 2)‖ ^ 2 +
        (weightedVelocityEnergy (γ + 2 * s) (H n)).toReal)
      atTop (𝓝 (if -(3 / 2 : ℝ) < γ then w else a + w)) := by
    split_ifs
    · exact hw
    · exact ha.add hw
  have hlim := ((hDr.const_mul (-(1 / 4 : ℝ))).add
    ((hNr.const_mul C).mul hrem)).add (hEr.div_const 2)
  simp only [zero_div, add_zero] at hlim
  refine le_of_tendsto_of_tendsto hq hlim (Eventually.of_forall fun n => ?_)
  simpa only [Function.comp_apply, ENNReal.toReal_pow, toReal_enorm] using
    hbound t ht (F n) (H n) _
      (tendsto_modifiedWeakCollision hK hβ hκ hT₀ hT t ht (F n) (H n) (H n))

private theorem tendsto_ennreal_mul_of_finite {u v : ℕ → ℝ≥0∞} {a b : ℝ≥0∞}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    Tendsto (fun n => u n * v n) atTop (𝓝 (a * b)) :=
  ENNReal.Tendsto.mul hu (Or.inr hb) hv (Or.inr ha)

/-- Lemma 4.9 passes to compatible strong approximations of its two pairings. -/
theorem exists_modified_commutator_le_of_strong_approximation
    {K : CollisionKernel 3} {s γ ρ κ T s' : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hs' : max (2 * s - 1) 0 < s') (hss' : s' < s)
    (hβ' : -(3 / 2 : ℝ) < γ + 2 * s') (α ℓ : ℝ) (hα : 3 / 2 < α) (hℓ : 0 ≤ ℓ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ (x : V) {f h : V → ℝ}
      (_ : Measurable f) (_ : Measurable h) (_ : MemLp f 2 volume)
      (_ : nonIsotropicEnergy K h ≠ ⊤)
      (F G H GW HW : ℕ → S) (q₁ q₂ : ℝ) (b w₀ w₁ w₂ : ℝ≥0∞),
      b ≠ ⊤ → w₀ ≠ ⊤ → w₁ ≠ ⊤ → w₂ ≠ ⊤ →
      (∀ n v, GW n v = spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v)) * G n v) →
      (∀ n v, HW n v = spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v)) * H n v) →
      Tendsto (fun n => eLpNorm ((F n : V → ℝ) - f) 2 volume) atTop (𝓝 0) →
      Tendsto (fun n => nonIsotropicEnergy K ((H n : V → ℝ) - h)) atTop (𝓝 0) →
      Tendsto (fun n => modifiedWeakCollision K ρ κ t (F n) (G n) (HW n)) atTop (𝓝 q₁) →
      Tendsto (fun n => modifiedWeakCollision K ρ κ t (F n) (GW n) (H n)) atTop (𝓝 q₂) →
      Tendsto (fun n => ‖(BesselPotentialSpace.ofSchwartz ((F n).postcompCLM Complex.ofRealCLM) :
        BesselPotentialSpace V ℂ (max (2 * s' - 1) 0) 2)‖ₑ) atTop (𝓝 b) →
      Tendsto (fun n => weightedVelocityEnergy γ (GW n)) atTop (𝓝 w₀) →
      Tendsto (fun n => weightedVelocityEnergy (γ + 2 * s') (GW n)) atTop (𝓝 w₁) →
      Tendsto (fun n => weightedVelocityEnergy (γ + 2 * s) (H n)) atTop (𝓝 w₂) →
      let D := collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f v|) h
      let N := eLpNorm f 2 volume
      ‖q₁ - q₂‖ₑ ≤ C * D ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * w₀ ^ (1 / 2 : ℝ) +
        C * b * w₁ ^ (1 / 2 : ℝ) * w₂ ^ (1 / 2 : ℝ) := by
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith
  obtain ⟨C, hC, hbound⟩ := exists_enorm_modifiedWeakCollision_weight_commutator_le
    hK hκ hT₀ hT hs' hss' hβ' α ℓ hα hℓ
  refine ⟨C, hC, ?_⟩
  intro t ht x f h hf hh hf₂ hE F G H GW HW q₁ q₂ b w₀ w₁ w₂
    hb₀ hw₀ hw₁ hw₂ hGW hHW hF hH hq₁ hq₂ hb hW₀ hW₁ hW₂ D N
  have hd := tendsto_modified_differenceEnergy_root hK hβ hκ hT ht.2 hf hh
    (fun n => (F n).continuous.measurable) (fun n => (H n).continuous.measurable)
    hf₂ (fun n => (F n).memLp 2 volume) hE hF hH
  have hn := tendsto_eLpNorm_of_tendsto_eLpNorm_sub
    (fun n => (F n).continuous.aestronglyMeasurable) hf₂ hF
  obtain ⟨A, hA, hDb⟩ := exists_modified_background_differenceEnergy_le_of_memLp hK hβ hκ hT
  have hDfin : D ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hDb t ht.2 hf₂ hh hE)
  have hNfin : N ≠ ⊤ := hf₂.eLpNorm_ne_top
  have h₁ := tendsto_ennreal_mul_of_finite (u := fun _ => C) tendsto_const_nhds hd hC
    (by change D ^ (1 / 2 : ℝ) ≠ ⊤; finiteness)
  have h₂ := tendsto_ennreal_mul_of_finite h₁ (Tendsto.ennrpow_const (1 / 2) hn)
    (by change C * D ^ (1 / 2 : ℝ) ≠ ⊤; finiteness)
    (by change N ^ (1 / 2 : ℝ) ≠ ⊤; finiteness)
  have h₃ := tendsto_ennreal_mul_of_finite h₂ (Tendsto.ennrpow_const (1 / 2) hW₀)
    (by change C * D ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) ≠ ⊤; finiteness) (by finiteness)
  have h₄ := tendsto_ennreal_mul_of_finite (u := fun _ => C) tendsto_const_nhds hb hC hb₀
  have h₅ := tendsto_ennreal_mul_of_finite h₄ (Tendsto.ennrpow_const (1 / 2) hW₁)
    (by finiteness) (by finiteness)
  have h₆ := tendsto_ennreal_mul_of_finite h₅ (Tendsto.ennrpow_const (1 / 2) hW₂)
    (by finiteness) (by finiteness)
  exact le_of_tendsto_of_tendsto (hq₁.sub hq₂).enorm (h₃.add h₆)
    (Eventually.of_forall fun n => hbound t ht x (F n) (G n) (H n) (GW n) (HW n) (hGW n) (hHW n))

end KineticTheory.Boltzmann.AMUXY.ARMA
