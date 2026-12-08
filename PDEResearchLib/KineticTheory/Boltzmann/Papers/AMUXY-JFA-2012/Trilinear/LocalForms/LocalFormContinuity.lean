import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalForms.LocalPhysicalPairing

/-!
# Agreement and continuity of the local soft-potential collision form

Proposition 3.3 (p. 948) holds for all `γ > −3`, below the threshold `γ > −3/2 − 2s` of Theorem 1.2,
at the price of the local term `‖μ^{1/40} f‖_{L²} ‖μ^{1/60} g‖_{H^{max(−γ/2, 1)}}`. Case (3) of the
proof of Proposition 4.6 (p. 980) uses it with `g` in a two-derivative velocity Sobolev space. This
file proves that the local symmetric collision pairing is jointly continuous on these domains and
agrees with the collision form of Theorem 1.2.

## Main results

* `IsPowerLawNonCutoff.tendsto_local_symmetricPairing`: joint continuity.
* `IsPowerLawNonCutoff.collisionForm_eq_symmetricPairing_local`: agreement with the common form.
* `IsPowerLawNonCutoff.tendsto_collisionForm_local`: continuity of the common form.
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "E" "(" K "," f ")" => nonIsotropicEnergy K f
local notation "J" "(" K "," f ")" => E(K,f) ^ (1 / 2 : ℝ)
local notation "L" "(" f ")" => eLpNorm (f : V → ℝ) 2 volume
local notation "P" "(" K "," f "," g "," h ")" => symmetricPerturbationPairing K f g h

/-- The difference of two local pairings is bounded by the three one-slot differences, each
estimated by the local bound with the other two slots fixed. -/
private theorem NonCutoff.IsPowerLawNonCutoff.enorm_symmetricPairing_sub_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : γ + 2 * s ≤ 0)
    {f g h F G H : V → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hF : Measurable F) (hG : Measurable G) (hH : Measurable H)
    (hf₂ : MemLp f 2 volume) (hF₂ : MemLp F 2 volume)
    (hfE : E(K,f) ≠ ⊤) (hFE : E(K,F) ≠ ⊤) (hhE : E(K,h) ≠ ⊤) (hHE : E(K,H) ≠ ⊤)
    {u U : VelocitySobolevTwo} (hu : RepresentsVelocitySobolevTwo u g)
    (hU : RepresentsVelocitySobolevTwo U G)
    {C : ℝ≥0∞} (hc : ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      MemLp f 2 volume → E(K,f) ≠ ⊤ → E(K,h) ≠ ⊤ →
      ∀ w : VelocitySobolevTwo, RepresentsVelocitySobolevTwo w g →
      (∫⁻ z, ‖localSymmetricIntegrand f g h z‖ₑ ∂K.collisionMeasure) ≤
        C * (L(f) + J(K,f)) * ‖w‖ₑ * J(K,h)) :
    ‖P(K, F, G, H) - P(K, f, g, h)‖ₑ ≤
      (C * (L(F - f) + J(K,F - f)) * ‖U‖ₑ * J(K,H) +
        C * (L(f) + J(K,f)) * ‖U - u‖ₑ * J(K,H)) +
        C * (L(f) + J(K,f)) * ‖u‖ₑ * J(K,H - h) := by
  have hfE' := collisionEnergy_sub_ne_top hF hf hFE hfE
  have hhE' := collisionEnergy_sub_ne_top hH hh hHE hhE
  have iF := hK.integrable_localSymmetricIntegrand hβ hF hG hH hF₂ hFE hHE hU
  have if' := hK.integrable_localSymmetricIntegrand hβ hf hg hh hf₂ hfE hhE hu
  have i₁ := hK.integrable_localSymmetricIntegrand hβ (hF.sub hf) hG hH
    (hF₂.sub hf₂) hfE' hHE hU
  have i₂ := hK.integrable_localSymmetricIntegrand hβ hf (hG.sub hg) hH
    hf₂ hfE hHE (hU.sub hu)
  have i₃ := hK.integrable_localSymmetricIntegrand hβ hf hg (hH.sub hh) hf₂ hfE hhE' hu
  have h₁ := hc (hF.sub hf) hG hH (hF₂.sub hf₂) hfE' hHE U hU
  have h₂ := hc hf (hG.sub hg) hH hf₂ hfE hHE (U - u) (hU.sub hu)
  have h₃ := hc hf hg (hH.sub hh) hf₂ hfE hhE' u hu
  change ‖(1 / 2 : ℝ) * (∫ z, localSymmetricIntegrand F G H z ∂K.collisionMeasure) -
    (1 / 2 : ℝ) * (∫ z, localSymmetricIntegrand f g h z ∂K.collisionMeasure)‖ₑ ≤ _
  rw [← mul_sub, ← integral_sub' iF if', localSymmetricIntegrand_sub,
    integral_add' (i₁.add i₂) i₃, integral_add' i₁ i₂, enorm_mul]
  have hhalf : ‖(1 / 2 : ℝ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, Real.norm_of_nonneg (by norm_num)]
    exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≤ 1)
  refine (mul_le_of_le_one_left' hhalf).trans ((enorm_add_le _ _).trans (add_le_add ?_ ?_))
  · exact (enorm_add_le _ _).trans (add_le_add
      ((enorm_integral_le_lintegral_enorm _).trans h₁)
      ((enorm_integral_le_lintegral_enorm _).trans h₂))
  · exact (enorm_integral_le_lintegral_enorm _).trans h₃

/-- The three-term bound of `enorm_symmetricPairing_sub_le` tends to zero when the three differences
tend to zero and the other factors converge. -/
private theorem AMUXY.JFA.tendsto_localPairing_rhs {ι : Type*} {l : Filter ι}
    {C X Y Z : ℝ≥0∞} (hC : C ≠ ⊤) (hX : X ≠ ⊤) (hY : Y ≠ ⊤) (hZ : Z ≠ ⊤)
    {x y z Y' Z' : ι → ℝ≥0∞}
    (hx : Tendsto x l (𝓝 0)) (hy : Tendsto y l (𝓝 0)) (hz : Tendsto z l (𝓝 0))
    (hY' : Tendsto Y' l (𝓝 Y)) (hZ' : Tendsto Z' l (𝓝 Z)) :
    Tendsto (fun i => C * x i * Y' i * Z' i + C * X * y i * Z' i + C * X * Y * z i) l (𝓝 0) := by
  have h₁ := ENNReal.Tendsto.const_mul hx (a := C) (Or.inr hC)
  have h₂ := ENNReal.Tendsto.const_mul hy (a := C * X) (Or.inr (ENNReal.mul_ne_top hC hX))
  have h₃ := ENNReal.Tendsto.const_mul hz (a := C * X * Y)
    (Or.inr (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hX) hY))
  simp only [mul_zero] at h₁ h₂ h₃
  have h₁' := ENNReal.Tendsto.mul
    (ENNReal.Tendsto.mul h₁ (Or.inr hY) hY' (Or.inr ENNReal.zero_ne_top))
    (Or.inr hZ) hZ' (Or.inr (by simp))
  have h₂' := ENNReal.Tendsto.mul h₂ (Or.inr hZ) hZ' (Or.inr ENNReal.zero_ne_top)
  simpa only [zero_mul, zero_add] using (h₁'.add h₂').add h₃

/-- Joint continuity of the local symmetric collision pairing on the velocity
graph in its first and third slots and the two-derivative domain in its second. -/
theorem NonCutoff.IsPowerLawNonCutoff.tendsto_local_symmetricPairing
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : γ + 2 * s ≤ 0)
    {ι : Type*} {l : Filter ι} {f g h : V → ℝ} {F G H : ι → V → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf₂ : MemLp f 2 volume) (hfE : E(K,f) ≠ ⊤) (hhE : E(K,h) ≠ ⊤)
    (hF : ∀ i, Measurable (F i) ∧ MemLp (F i) 2 volume ∧ E(K,F i) ≠ ⊤)
    (hG : ∀ i, Measurable (G i)) (hH : ∀ i, Measurable (H i) ∧ E(K,H i) ≠ ⊤)
    {u : VelocitySobolevTwo} {U : ι → VelocitySobolevTwo}
    (hu : RepresentsVelocitySobolevTwo u g) (hU : ∀ i, RepresentsVelocitySobolevTwo (U i) (G i))
    (hUlim : Tendsto U l (𝓝 u))
    (hF₂ : Tendsto (fun i => L(F i - f)) l (𝓝 0))
    (hFt : Tendsto (fun i => J(K,F i - f)) l (𝓝 0))
    (hHt : Tendsto (fun i => J(K,H i - h)) l (𝓝 0)) :
    Tendsto (fun i => P(K, F i, G i, H i)) l (𝓝 (P(K, f, g, h))) := by
  obtain ⟨C, hC, hc⟩ := hK.exists_localSymmetricIntegrand_le hβ
  have hfL := hf₂.eLpNorm_ne_top
  have hfJ : J(K,f) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfE
  have hhJ : J(K,h) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hhE
  have hU₀ := (hUlim.sub (tendsto_const_nhds (x := u))).enorm
  rw [sub_self, enorm_zero] at hU₀
  have hHlim := tendsto_nonIsotropicEnergy_rpow_half_of_tendsto_sub K
    (fun i => (hH i).1) hh (fun i => (hH i).2) hhE hHt
  have hF₀ := hF₂.add hFt
  rw [add_zero] at hF₀
  have hR := tendsto_localPairing_rhs hC (ENNReal.add_ne_top.mpr ⟨hfL, hfJ⟩)
    (enorm_ne_top (x := u)) hhJ hF₀ hU₀ hHt hUlim.enorm hHlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun i => ‖P(K, F i, G i, H i) - P(K, f, g, h)‖ₑ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR (fun _ => bot_le) ?_
    exact fun i => hK.enorm_symmetricPairing_sub_le hβ hf hg hh
      (hF i).1 (hG i) (hH i).1 hf₂ (hF i).2.1 hfE (hF i).2.2 hhE (hH i).2 hu (hU i) hc
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hb
  change Tendsto (fun i => ‖P(K, F i, G i, H i) - P(K, f, g, h)‖ₑ.toReal) l (𝓝 0) at ht
  simpa only [toReal_enorm] using ht

/-- The local continuous pairing uses the same collision form as Theorem 1.2,
including below the global trilinear threshold. -/
theorem NonCutoff.IsPowerLawNonCutoff.collisionForm_eq_symmetricPairing_local
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : γ + 2 * s ≤ 0) {f g h : V → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf₂ : MemLp f 2 volume) (hfE : E(K,f) ≠ ⊤) (hhE : E(K,h) ≠ ⊤)
    {u : VelocitySobolevTwo} (hu : RepresentsVelocitySobolevTwo u g) :
    collisionForm K f g h = P(K, f, g, h) := by
  obtain ⟨F, hF⟩ := hK.exists_energy_approximation hf hfE
  obtain ⟨H, hH⟩ := hK.exists_energy_approximation hh hhE
  obtain ⟨G, hG, _⟩ := exists_velocitySobolevTwo_core hu
  have hG' := hK.energyApproximation_of_sobolevTwo hβ hg hu hG
  refine collisionForm_eq_symmetricPairing_of_approximation hF hG' hH ?_
  have ht := hK.tendsto_local_symmetricPairing hβ hf hg hh hf₂ hfE hhE
    (fun i => ⟨(F i).continuous.measurable, (F i).memLp 2 volume, hF.finite_energy i⟩)
    (fun i => (G i).continuous.measurable)
    (fun i => ⟨(H i).continuous.measurable, hH.finite_energy i⟩)
    hu (fun i => representsVelocitySobolevTwo_ofSchwartz (G i)) hG
    (hF.lp_tendsto hf₂) hF.energy_tendsto hH.energy_tendsto
  refine ht.congr fun i => ?_
  exact (hK.collisionForm_eq_symmetricPairing (F i) (G i) (H i)).symm.trans
    (hK.collisionForm_eq_smoothCollisionPairing (F i) (G i) (H i)
      (hK.tendsto_symmetricPairing_schwartz (F i) (G i) (H i)))

/-- The common collision form is jointly continuous in the local velocity domains. -/
theorem NonCutoff.IsPowerLawNonCutoff.tendsto_collisionForm_local
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : γ + 2 * s ≤ 0)
    {ι : Type*} {l : Filter ι} {f g h : V → ℝ} {F G H : ι → V → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf₂ : MemLp f 2 volume) (hfE : E(K,f) ≠ ⊤) (hhE : E(K,h) ≠ ⊤)
    (hF : ∀ i, Measurable (F i) ∧ MemLp (F i) 2 volume ∧ E(K,F i) ≠ ⊤)
    (hG : ∀ i, Measurable (G i)) (hH : ∀ i, Measurable (H i) ∧ E(K,H i) ≠ ⊤)
    {u : VelocitySobolevTwo} {U : ι → VelocitySobolevTwo}
    (hu : RepresentsVelocitySobolevTwo u g) (hU : ∀ i, RepresentsVelocitySobolevTwo (U i) (G i))
    (hUlim : Tendsto U l (𝓝 u))
    (hF₂ : Tendsto (fun i => L(F i - f)) l (𝓝 0))
    (hFt : Tendsto (fun i => J(K,F i - f)) l (𝓝 0))
    (hHt : Tendsto (fun i => J(K,H i - h)) l (𝓝 0)) :
    Tendsto (fun i => collisionForm K (F i) (G i) (H i)) l (𝓝 (collisionForm K f g h)) := by
  rw [hK.collisionForm_eq_symmetricPairing_local hβ hf hg hh hf₂ hfE hhE hu]
  refine (hK.tendsto_local_symmetricPairing hβ hf hg hh hf₂ hfE hhE hF hG hH hu hU
    hUlim hF₂ hFt hHt).congr (fun i => ?_)
  exact (hK.collisionForm_eq_symmetricPairing_local hβ
    (hF i).1 (hG i) (hH i).1 (hF i).2.1 (hF i).2.2 (hH i).2 (hU i)).symm

end KineticTheory.Boltzmann
