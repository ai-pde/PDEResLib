import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightedL2
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightedEnergy
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.SobolevUpper

/-! # Trilinearity and continuity of the perturbative collision form -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- Local notation for `(nonIsotropicEnergy K f) ^ (1 / 2 : ℝ)`. -/
local notation "J(" K ", " f ")" => (nonIsotropicEnergy K f) ^ (1 / 2 : ℝ)
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (β / 2) * f v) 2 volume`. -/
local notation "N(" β ", " f ")" => eLpNorm (fun v : V => bracket v ^ (β / 2) * f v) 2 volume

/-- AMUXY JFA 2012, §3. On the Schwartz core, telescope the three differences
using the same angular cutoff in all five pairings. -/
theorem NonCutoff.IsPowerLawNonCutoff.smoothCollisionPairing_sub_eq
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (f g h f' g' h' : S) :
    smoothCollisionPairing K f g h - smoothCollisionPairing K f' g' h' =
      smoothCollisionPairing K (f - f') g h + smoothCollisionPairing K f' (g - g') h +
        smoothCollisionPairing K f' g' (h - h') := by
  obtain ⟨R, hR, hkm, hkin, _, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨C, hC⟩ := hR.exists_angular_tail_bound
  have hcut (ε : ℝ) : (R.angularTruncation ε).collisionMeasure =
      (K.angularTruncation ε).collisionMeasure :=
    collisionMeasure_congr_kin_of_pos (fun r hr => (hkin r hr.le).trans
      (hK.kinetic_power r hr).symm) (by simp only [CollisionKernel.angularTruncation, hAng])
  have ht (F G H : S) :
      Tendsto (fun ε => symmetricPerturbationPairing (R.angularTruncation ε) F G H)
        (𝓝[>] (0 : ℝ)) (𝓝 (smoothCollisionPairing K F G H)) := by
    simp only [symmetricPerturbationPairing, hcut]
    exact hK.tendsto_smoothCollisionPairing F G H
  exact angularPerturbationPairing_sub_eq_sum hC hK.neg_three_lt_gamma hkm hkin
    (ht f g h) (ht f' g' h') (ht (f - f') g h) (ht f' (g - g') h) (ht f' g' (h - h'))

/-- The Schwartz pairing vanishes when one of its inputs is zero. -/
private theorem AMUXY.JFA.smoothCollisionPairing_zero {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (f g h : S) :
    smoothCollisionPairing K 0 g h = 0 ∧ smoothCollisionPairing K f 0 h = 0 ∧
      smoothCollisionPairing K f g 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    symm
    apply tendsto_nhds_unique _ (hK.tendsto_smoothCollisionPairing _ _ _)
    simp [symmetricPerturbationPairing, perturbationInputDifference, perturbationTest]

/-- AMUXY JFA 2012, §3. Homogeneity of the real Schwartz pairing in each slot. -/
theorem NonCutoff.IsPowerLawNonCutoff.smoothCollisionPairing_smul
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (c : ℝ) (f g h : S) :
    smoothCollisionPairing K (c • f) g h = c * smoothCollisionPairing K f g h ∧
      smoothCollisionPairing K f (c • g) h = c * smoothCollisionPairing K f g h ∧
      smoothCollisionPairing K f g (c • h) = c * smoothCollisionPairing K f g h := by
  have ht := (hK.tendsto_smoothCollisionPairing f g h).const_mul c
  refine ⟨?_, ?_, ?_⟩
  all_goals
    refine tendsto_nhds_unique (hK.tendsto_smoothCollisionPairing _ _ _) (ht.congr fun ε => ?_)
    simp only [symmetricPerturbationPairing, perturbationInputDifference, perturbationTest,
      smul_apply, smul_eq_mul]
    rw [mul_left_comm, ← integral_const_mul]
    congr 1
    congr 1
    ext x
    ring

/-- The square root of collision energy is finite exactly on the energy domain. -/
private theorem AMUXY.JFA.collisionRoot_ne_top {K : CollisionKernel 3} {f : V → ℝ} :
    J(K, f) ≠ ⊤ ↔ nonIsotropicEnergy K f ≠ ⊤ := by
  constructor
  · intro h he
    exact h (by rw [he, ENNReal.top_rpow_of_pos (by norm_num)])
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)

/-- AMUXY JFA 2012, Proposition 2.2 in the square-root weighted norm. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedL2_le_collisionRoot
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : V → ℝ}, Measurable f →
      N(γ + 2 * s, f) ≤ C * J(K, f) := by
  obtain ⟨A, hA, h⟩ := hK.exists_weightedVelocityEnergy_le
  refine ⟨A ^ (1 / 2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num) hA, fun {f} hf => ?_⟩
  rw [eLpNorm_two_bracket_mul_eq, two_mul, add_halves,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact ENNReal.rpow_le_rpow (h hf) (by norm_num)

/-- The weighted `L²` norm converges along energy approximants. -/
theorem NonCutoff.IsPowerLawNonCutoff.tendsto_weightedL2_of_tendsto_collisionRoot_sub
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {ι : Type*} {l : Filter ι} {f : V → ℝ}
    {F : ι → V → ℝ} (hf : Measurable f) (hF : ∀ i, Measurable (F i))
    (hE : nonIsotropicEnergy K f ≠ ⊤)
    (ht : Tendsto (fun i => J(K, F i - f)) l (𝓝 0)) :
    Tendsto (fun i => N(γ + 2 * s, F i)) l (𝓝 (N(γ + 2 * s, f))) := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let W (u : V → ℝ) (v : V) := bracket v ^ ((γ + 2 * s) / 2) * u v
  obtain ⟨C, hC, hN⟩ := hK.exists_weightedL2_le_collisionRoot
  have hm (u : V → ℝ) (hu : Measurable u) : Measurable (W u) :=
    (continuous_bracket_rpow _).measurable.mul hu
  have hmem : MemLp (W f) 2 volume :=
    ⟨(hm f hf).aestronglyMeasurable, (hN hf).trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hC (collisionRoot_ne_top.mpr hE)))⟩
  have hz := ENNReal.Tendsto.const_mul ht (a := C) (Or.inr hC)
  rw [mul_zero] at hz
  refine tendsto_eLpNorm_of_tendsto_eLpNorm_sub
    (fun i => (hm _ (hF i)).aestronglyMeasurable) hmem ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun _ => bot_le) (fun i => ?_)
  have he : W (F i) - W f = W (F i - f) := by
    funext v
    simp only [W, Pi.sub_apply, mul_sub]
  rw [he]
  exact hN ((hF i).sub hf)

/-- Collision energy of a difference of approximants is bounded by twice their errors
in the sense of the triangle inequality. -/
private theorem AMUXY.JFA.collisionRoot_sub_le {K : CollisionKernel 3} {f g r : V → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hr : Measurable r) :
    J(K, f - g) ≤ J(K, f - r) + J(K, g - r) := by
  have he : f - g = (f - r) + -(g - r) := by
    funext v
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    ring
  rw [he]
  refine (nonIsotropicEnergy_rpow_half_add_le K (hf.sub hr) (hg.sub hr).neg).trans_eq ?_
  rw [nonIsotropicEnergy_rpow_half_neg K (hg.sub hr)]

/-- A trilinear bound in the three collision norms makes the approximating
pairings Cauchy and gives the same limit for every choice of core sequences. -/
private theorem NonCutoff.IsPowerLawNonCutoff.tendsto_pairing_sub_zero
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hB : ∀ F G H : S, ‖smoothCollisionPairing K F G H‖ₑ ≤
      C * J(K, (F : V → ℝ)) * J(K, (G : V → ℝ)) * J(K, (H : V → ℝ)))
    {ι : Type*} {l : Filter ι} {f g h : V → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfE : nonIsotropicEnergy K f ≠ ⊤) (hgE : nonIsotropicEnergy K g ≠ ⊤)
    (hhE : nonIsotropicEnergy K h ≠ ⊤) {F G H F' G' H' : ι → S}
    (hF : Tendsto (fun i => J(K, (F i : V → ℝ) - f)) l (𝓝 0))
    (hG : Tendsto (fun i => J(K, (G i : V → ℝ) - g)) l (𝓝 0))
    (hH : Tendsto (fun i => J(K, (H i : V → ℝ) - h)) l (𝓝 0))
    (hF' : Tendsto (fun i => J(K, (F' i : V → ℝ) - f)) l (𝓝 0))
    (hG' : Tendsto (fun i => J(K, (G' i : V → ℝ) - g)) l (𝓝 0))
    (hH' : Tendsto (fun i => J(K, (H' i : V → ℝ) - h)) l (𝓝 0)) :
    Tendsto (fun i => ‖smoothCollisionPairing K (F i) (G i) (H i) -
      smoothCollisionPairing K (F' i) (G' i) (H' i)‖ₑ) l (𝓝 0) := by
  obtain ⟨D, hD, he⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  have hnorm {u : V → ℝ} (hu : Measurable u) (huE : nonIsotropicEnergy K u ≠ ⊤)
      {U : ι → S} (hU : Tendsto (fun i => J(K, (U i : V → ℝ) - u)) l (𝓝 0)) :
      Tendsto (fun i => J(K, (U i : V → ℝ))) l (𝓝 J(K, u)) :=
    tendsto_nonIsotropicEnergy_rpow_half_of_tendsto_sub K
      (fun i => (U i).continuous.measurable) hu
      (fun i => ne_top_of_le_ne_top (by finiteness) (he (U i))) huE hU
  have hdiff {u : V → ℝ} (hu : Measurable u) {U W : ι → S}
      (hU : Tendsto (fun i => J(K, (U i : V → ℝ) - u)) l (𝓝 0))
      (hW : Tendsto (fun i => J(K, (W i : V → ℝ) - u)) l (𝓝 0)) :
      Tendsto (fun i => J(K, ((U i - W i : S) : V → ℝ))) l (𝓝 0) := by
    have H := hU.add hW
    rw [add_zero] at H
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun i => bot_le)
      (fun i => collisionRoot_sub_le (U i).continuous.measurable (W i).continuous.measurable hu)
  have hd₁ := hdiff hf hF hF'
  have hd₂ := hdiff hg hG hG'
  have hd₃ := hdiff hh hH hH'
  have hv₁ := hnorm hf hfE hF'
  have hv₂ := hnorm hg hgE hG
  have hv₂' := hnorm hg hgE hG'
  have hv₃ := hnorm hh hhE hH
  have lim {X Y Z : ι → ℝ≥0∞} {x y z : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hz : z ≠ ⊤)
      (hX : Tendsto X l (𝓝 x)) (hY : Tendsto Y l (𝓝 y)) (hZ : Tendsto Z l (𝓝 z)) :
      Tendsto (fun i => C * X i * Y i * Z i) l (𝓝 (C * x * y * z)) :=
    ENNReal.Tendsto.mul (ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul hX (Or.inr hC))
      (Or.inr hy) hY (Or.inr (ENNReal.mul_ne_top hC hx))) (Or.inr hz) hZ
      (Or.inr (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hx) hy))
  have hn₁ := collisionRoot_ne_top.mpr hfE
  have hn₂ := collisionRoot_ne_top.mpr hgE
  have hn₃ := collisionRoot_ne_top.mpr hhE
  have hsum := ((lim ENNReal.zero_ne_top hn₂ hn₃ hd₁ hv₂ hv₃).add
    (lim hn₁ ENNReal.zero_ne_top hn₃ hv₁ hd₂ hv₃)).add
    (lim hn₁ hn₂ ENNReal.zero_ne_top hv₁ hv₂' hd₃)
  simp only [mul_zero, zero_mul, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun i => bot_le) ?_
  intro i
  change ‖smoothCollisionPairing K (F i) (G i) (H i) -
    smoothCollisionPairing K (F' i) (G' i) (H' i)‖ₑ ≤ _
  rw [hK.smoothCollisionPairing_sub_eq]
  exact (enorm_add_le _ _).trans (add_le_add
    ((enorm_add_le _ _).trans (add_le_add (hB _ _ _) (hB _ _ _))) (hB _ _ _))

/-- AMUXY JFA 2012, §3. Extend a three-energy bound for the Schwartz collision
form to every measurable input of finite collision energy. -/
theorem NonCutoff.IsPowerLawNonCutoff.isCollisionFormLimit_of_energy_bound
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hB : ∀ F G H : S, ‖smoothCollisionPairing K F G H‖ₑ ≤
      C * J(K, (F : V → ℝ)) * J(K, (G : V → ℝ)) * J(K, (H : V → ℝ)))
    {f g h : V → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfE : nonIsotropicEnergy K f ≠ ⊤) (hgE : nonIsotropicEnergy K g ≠ ⊤)
    (hhE : nonIsotropicEnergy K h ≠ ⊤) (F G H : ℕ → S)
    (hF : IsSchwartzEnergyApproximation K f F) (hG : IsSchwartzEnergyApproximation K g G)
    (hH : IsSchwartzEnergyApproximation K h H) :
    IsCollisionFormLimit K f g h (collisionForm K f g h) := by
  let P (i : ℕ) := smoothCollisionPairing K (F i) (G i) (H i)
  have fstLim : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have sndLim : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hc : CauchySeq P := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have he := hK.tendsto_pairing_sub_zero hC hB hf hg hh hfE hgE hhE
      (hF.energy_tendsto.comp fstLim) (hG.energy_tendsto.comp fstLim)
      (hH.energy_tendsto.comp fstLim) (hF.energy_tendsto.comp sndLim)
      (hG.energy_tendsto.comp sndLim) (hH.energy_tendsto.comp sndLim)
    simpa only [Function.comp_def, Real.dist_eq, ← Real.norm_eq_abs, toReal_enorm, P,
      ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc
  have hlim : IsCollisionFormLimit K f g h p := by
    refine ⟨⟨F, G, H, hF, hG, hH⟩, fun {F' G' H'} hF' hG' hH' => ?_⟩
    have he := hK.tendsto_pairing_sub_zero hC hB hf hg hh hfE hgE hhE
      hF'.energy_tendsto hG'.energy_tendsto hH'.energy_tendsto
      hF.energy_tendsto hG.energy_tendsto hH.energy_tendsto
    have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
    have ht : Tendsto (fun i => smoothCollisionPairing K (F' i) (G' i) (H' i) - P i)
        atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [Function.comp_def, toReal_enorm, sub_zero, ENNReal.toReal_zero, P] using hr
    simpa only [sub_add_cancel, zero_add] using ht.add hp
  rwa [hlim.collisionForm_eq]

/-- AMUXY JFA 2012, Proposition 3.4(ii) on the finite-energy domain.
Neither input needs ordinary unweighted square integrability. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_collisionForm_le_two_weights
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : -(3 / 2 : ℝ) < γ) (hγ' : -3 * s ≤ γ) :
    let β := γ + 2 * s
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      nonIsotropicEnergy K f ≠ ⊤ → nonIsotropicEnergy K g ≠ ⊤ → nonIsotropicEnergy K h ≠ ⊤ →
      IsCollisionFormLimit K f g h (collisionForm K f g h) ∧
      ‖collisionForm K f g h‖ₑ ≤ C * (N(β, f) * J(K, g) + N(β, g) * J(K, f)) * J(K, h) := by
  intro β
  obtain ⟨C, hC, hB⟩ := hK.exists_collisionForm_le_weighted_of_gamma_gt_neg_three_halves hγ hγ'
  obtain ⟨D, hD, hN⟩ := hK.exists_weightedL2_le_collisionRoot
  have hβ : β / 2 = s + γ / 2 := by dsimp only [β]; ring
  have hcore (F G H : S) : ‖smoothCollisionPairing K F G H‖ₑ ≤
      C * (N(β, (F : V → ℝ)) * J(K, (G : V → ℝ)) +
        N(β, (G : V → ℝ)) * J(K, (F : V → ℝ))) * J(K, (H : V → ℝ)) := by
    have ht := hK.tendsto_symmetricPairing_schwartz F G H
    rw [← hK.collisionForm_eq_smoothCollisionPairing F G H ht]
    simpa only [hβ] using hB F G H
  let A := C * (D + D)
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr ⟨hD, hD⟩)
  have hprod (F G H : S) : ‖smoothCollisionPairing K F G H‖ₑ ≤
      A * J(K, (F : V → ℝ)) * J(K, (G : V → ℝ)) * J(K, (H : V → ℝ)) := by
    have h₁ := mul_le_mul' (hN F.continuous.measurable) (le_refl J(K, (G : V → ℝ)))
    have h₂ := mul_le_mul' (hN G.continuous.measurable) (le_refl J(K, (F : V → ℝ)))
    refine (hcore F G H).trans ((mul_le_mul' (mul_le_mul' (le_refl C)
      (add_le_add h₁ h₂)) (le_refl J(K, (H : V → ℝ)))).trans_eq ?_)
    unfold A
    simp only [mul_add, add_mul]
    ac_rfl
  refine ⟨C, hC, fun {f g h} hf hg hh hfE hgE hhE => ?_⟩
  obtain ⟨F, G, H, hF, hG, hH⟩ := hK.exists_triple_energy_approximation hf hg hh hfE hgE hhE
  have hlim := hK.isCollisionFormLimit_of_energy_bound hA hprod hf hg hh hfE hgE hhE F G H hF hG hH
  refine ⟨hlim, ?_⟩
  have hJ {u : V → ℝ} (hu : Measurable u) (huE : nonIsotropicEnergy K u ≠ ⊤)
      {U : ℕ → S} (hU : IsSchwartzEnergyApproximation K u U) :=
    tendsto_nonIsotropicEnergy_rpow_half_of_tendsto_sub K
      (fun i => (U i).continuous.measurable) hu hU.finite_energy huE hU.energy_tendsto
  have htN {u : V → ℝ} (hu : Measurable u) (huE : nonIsotropicEnergy K u ≠ ⊤)
      {U : ℕ → S} (hU : IsSchwartzEnergyApproximation K u U) :=
    hK.tendsto_weightedL2_of_tendsto_collisionRoot_sub hu
      (fun i => (U i).continuous.measurable) huE hU.energy_tendsto
  have hJf := collisionRoot_ne_top.mpr hfE
  have hJg := collisionRoot_ne_top.mpr hgE
  have hJh := collisionRoot_ne_top.mpr hhE
  have hNf := ne_top_of_le_ne_top (ENNReal.mul_ne_top hD hJf) (hN hf)
  have hNg := ne_top_of_le_ne_top (ENNReal.mul_ne_top hD hJg) (hN hg)
  have hS := (ENNReal.Tendsto.mul (htN hf hfE hF) (Or.inr hJg) (hJ hg hgE hG) (Or.inr hNf)).add
    (ENNReal.Tendsto.mul (htN hg hgE hG) (Or.inr hJf) (hJ hf hfE hF) (Or.inr hNg))
  have hSfin := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hNf hJg, ENNReal.mul_ne_top hNg hJf⟩
  have hR := ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul hS (a := C) (Or.inr hC))
    (Or.inr hJh) (hJ hh hhE hH) (Or.inr (ENNReal.mul_ne_top hC hSfin))
  exact le_of_tendsto_of_tendsto (hlim.tendsto_approximation hF hG hH).enorm hR
    (Eventually.of_forall fun n => hcore (F n) (G n) (H n))

/-- Difference approximation on the intersection with ordinary velocity `L²`. -/
private theorem AMUXY.JFA.energyApproximation_sub
    {K : CollisionKernel 3} {f g : V → ℝ} {F G : ℕ → S}
    (hf : Measurable f) (hg : Measurable g) (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume)
    (hF : IsSchwartzEnergyApproximation K f F) (hG : IsSchwartzEnergyApproximation K g G) :
    IsSchwartzEnergyApproximation K (f - g) (fun n => F n - G n) := by
  have h₁ := hF.energy_tendsto.add hG.energy_tendsto
  have h₂ := (hF.lp_tendsto hf₂).add (hG.lp_tendsto hg₂)
  simp only [zero_add] at h₁ h₂
  have he (n : ℕ) : ((F n - G n : S) : V → ℝ) - (f - g) =
      ((F n : V → ℝ) - f) - ((G n : V → ℝ) - g) := by
    funext v
    simp only [Pi.sub_apply, sub_apply]
    ring
  have hmeas (n : ℕ) := (F n).continuous.measurable.sub hf
  have hmeas' (n : ℕ) := (G n).continuous.measurable.sub hg
  refine ⟨fun n => collisionRoot_ne_top.mp (ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨collisionRoot_ne_top.mpr (hF.finite_energy n),
      collisionRoot_ne_top.mpr (hG.finite_energy n)⟩) ?_), ?_, fun _ => ?_⟩
  · have h := collisionRoot_sub_le (K := K) (F n).continuous.measurable
      (G n).continuous.measurable (measurable_zero : Measurable (0 : V → ℝ))
    have hc : ((F n - G n : S) : V → ℝ) = (F n : V → ℝ) - G n := by
      funext v
      simp only [sub_apply, Pi.sub_apply]
    rw [hc]
    simpa only [sub_zero] using h
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => bot_le) ?_
    intro n
    dsimp only
    rw [he]
    simpa only [sub_zero] using collisionRoot_sub_le (K := K) (hmeas n) (hmeas' n)
      (measurable_zero : Measurable (0 : V → ℝ))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => bot_le) ?_
    intro n
    dsimp only
    rw [he]
    exact eLpNorm_sub_le (hmeas n).aestronglyMeasurable (hmeas' n).aestronglyMeasurable
      (by norm_num)

/-- A scalar pulls out of the square root of non-isotropic energy. -/
private theorem AMUXY.JFA.collisionRoot_smul (K : CollisionKernel 3) (c : ℝ) (f : V → ℝ) :
    J(K, c • f) = ‖c‖ₑ * J(K, f) := by
  have he : nonIsotropicEnergy K (c • f) = ENNReal.ofReal (c ^ 2) * nonIsotropicEnergy K f := by
    unfold nonIsotropicEnergy
    rw [mul_add]
    congr 1
    all_goals
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro x
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  rw [he, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have hc : ENNReal.ofReal (c ^ 2) = ‖c‖ₑ ^ (2 : ℕ) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  rw [hc, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Homogeneous form-core approximation in collision energy and ordinary `L²`. -/
private theorem AMUXY.JFA.energyApproximation_smul {K : CollisionKernel 3} {f : V → ℝ} {F : ℕ → S}
    (hf₂ : MemLp f 2 volume) (hF : IsSchwartzEnergyApproximation K f F) (c : ℝ) :
    IsSchwartzEnergyApproximation K (c • f) (fun n => c • F n) := by
  have he (n : ℕ) : ((c • F n : S) : V → ℝ) - c • f = c • ((F n : V → ℝ) - f) := by
    ext v
    simp only [smul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub]
  refine ⟨fun n => collisionRoot_ne_top.mp ?_, ?_, fun _ => ?_⟩
  · change J(K, c • (F n : V → ℝ)) ≠ ⊤
    rw [collisionRoot_smul]
    exact ENNReal.mul_ne_top enorm_ne_top (collisionRoot_ne_top.mpr (hF.finite_energy n))
  · simp_rw [he, collisionRoot_smul]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hF.energy_tendsto
      (a := ‖c‖ₑ) (Or.inr enorm_ne_top)
  · simp_rw [he, eLpNorm_const_smul]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (hF.lp_tendsto hf₂)
      (a := ‖c‖ₑ) (Or.inr enorm_ne_top)

/-- Every triple in the intersection used for whole-space energy estimates
has a common form-core limit in the range of Theorem 1.2. -/
private theorem NonCutoff.IsPowerLawNonCutoff.formLimit_of_memLp
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {f g h : V → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf₂ : MemLp f 2 volume) (hfE : nonIsotropicEnergy K f ≠ ⊤)
    (hgE : nonIsotropicEnergy K g ≠ ⊤) (hhE : nonIsotropicEnergy K h ≠ ⊤) :
    IsCollisionFormLimit K f g h (collisionForm K f g h) := by
  obtain ⟨C, hC, hN⟩ := hK.exists_weightedL2_le_collisionRoot
  obtain ⟨D, hD, hB⟩ := hK.exists_collisionForm_le hγ
  have he : (γ + 2 * s) / 2 = s + γ / 2 := by ring
  have hNg := ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (collisionRoot_ne_top.mpr hgE)) (hN hg)
  rw [he] at hNg
  refine (hB hf hg hh hfE hgE hhE ?_).1
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hf₂.2.ne hNg) (min_le_left _ _)

/-- Difference of two members of the velocity energy domain has finite energy. -/
theorem AMUXY.JFA.collisionEnergy_sub_ne_top {K : CollisionKernel 3} {f g : V → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfE : nonIsotropicEnergy K f ≠ ⊤)
    (hgE : nonIsotropicEnergy K g ≠ ⊤) : nonIsotropicEnergy K (f - g) ≠ ⊤ := by
  have h := collisionRoot_sub_le (K := K) hf hg (measurable_zero : Measurable (0 : V → ℝ))
  rw [sub_zero, sub_zero] at h
  exact collisionRoot_ne_top.mp (ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨collisionRoot_ne_top.mpr hfE, collisionRoot_ne_top.mpr hgE⟩) h)

/-- AMUXY JFA 2012, Theorem 1.2. The global collision form telescopes in the
three slots on the velocity `L²` intersection used by the evolution. -/
theorem NonCutoff.IsPowerLawNonCutoff.collisionForm_sub_eq
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {f g h f' g' h' : V → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf' : Measurable f') (hg' : Measurable g') (hh' : Measurable h')
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) (hh₂ : MemLp h 2 volume)
    (hf₂' : MemLp f' 2 volume) (hg₂' : MemLp g' 2 volume) (hh₂' : MemLp h' 2 volume)
    (hfE : nonIsotropicEnergy K f ≠ ⊤) (hgE : nonIsotropicEnergy K g ≠ ⊤)
    (hhE : nonIsotropicEnergy K h ≠ ⊤) (hfE' : nonIsotropicEnergy K f' ≠ ⊤)
    (hgE' : nonIsotropicEnergy K g' ≠ ⊤) (hhE' : nonIsotropicEnergy K h' ≠ ⊤) :
    collisionForm K f g h - collisionForm K f' g' h' =
      collisionForm K (f - f') g h + collisionForm K f' (g - g') h +
        collisionForm K f' g' (h - h') := by
  obtain ⟨F, G, H, hF, hG, hH⟩ := hK.exists_triple_energy_approximation hf hg hh hfE hgE hhE
  obtain ⟨F', G', H', hF', hG', hH'⟩ :=
    hK.exists_triple_energy_approximation hf' hg' hh' hfE' hgE' hhE'
  have L₁ := (hK.formLimit_of_memLp hγ hf hg hh hf₂ hfE hgE hhE).tendsto_approximation hF hG hH
  have L₂ := (hK.formLimit_of_memLp hγ hf' hg' hh' hf₂' hfE' hgE' hhE').tendsto_approximation
    hF' hG' hH'
  have L₃ := (hK.formLimit_of_memLp hγ (hf.sub hf') hg hh (hf₂.sub hf₂')
    (collisionEnergy_sub_ne_top hf hf' hfE hfE') hgE hhE).tendsto_approximation
    (energyApproximation_sub hf hf' hf₂ hf₂' hF hF') hG hH
  have L₄ := (hK.formLimit_of_memLp hγ hf' (hg.sub hg') hh hf₂' hfE'
    (collisionEnergy_sub_ne_top hg hg' hgE hgE') hhE).tendsto_approximation
    hF' (energyApproximation_sub hg hg' hg₂ hg₂' hG hG') hH
  have L₅ := (hK.formLimit_of_memLp hγ hf' hg' (hh.sub hh') hf₂' hfE' hgE'
    (collisionEnergy_sub_ne_top hh hh' hhE hhE')).tendsto_approximation
    hF' hG' (energyApproximation_sub hh hh' hh₂ hh₂' hH hH')
  exact tendsto_nhds_unique ((L₁.sub L₂).congr fun n => hK.smoothCollisionPairing_sub_eq
    (F n) (G n) (H n) (F' n) (G' n) (H' n)) ((L₃.add L₄).add L₅)

/-- AMUXY JFA 2012, Theorem 1.2. Homogeneity of the global form in each slot
on the intersection used by the evolution. -/
theorem NonCutoff.IsPowerLawNonCutoff.collisionForm_smul
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (c : ℝ)
    {f g h : V → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) (hh₂ : MemLp h 2 volume)
    (hfE : nonIsotropicEnergy K f ≠ ⊤) (hgE : nonIsotropicEnergy K g ≠ ⊤)
    (hhE : nonIsotropicEnergy K h ≠ ⊤) :
    collisionForm K (c • f) g h = c * collisionForm K f g h ∧
      collisionForm K f (c • g) h = c * collisionForm K f g h ∧
      collisionForm K f g (c • h) = c * collisionForm K f g h := by
  obtain ⟨F, G, H, hF, hG, hH⟩ := hK.exists_triple_energy_approximation hf hg hh hfE hgE hhE
  have hfin {u : V → ℝ} (hu : nonIsotropicEnergy K u ≠ ⊤) :
      nonIsotropicEnergy K (c • u) ≠ ⊤ := by
    apply collisionRoot_ne_top.mp
    rw [collisionRoot_smul]
    exact ENNReal.mul_ne_top enorm_ne_top (collisionRoot_ne_top.mpr hu)
  have L := ((hK.formLimit_of_memLp hγ hf hg hh hf₂ hfE hgE hhE).tendsto_approximation
    hF hG hH).const_mul c
  have L₁ := (hK.formLimit_of_memLp hγ (hf.const_smul c) hg hh
    (hf₂.const_smul c) (hfin hfE) hgE hhE).tendsto_approximation
    (energyApproximation_smul hf₂ hF c) hG hH
  have L₂ := (hK.formLimit_of_memLp hγ hf (hg.const_smul c) hh
    hf₂ hfE (hfin hgE) hhE).tendsto_approximation hF (energyApproximation_smul hg₂ hG c) hH
  have L₃ := (hK.formLimit_of_memLp hγ hf hg (hh.const_smul c)
    hf₂ hfE hgE (hfin hhE)).tendsto_approximation hF hG (energyApproximation_smul hh₂ hH c)
  refine ⟨tendsto_nhds_unique L₁ (L.congr fun n => ?_),
    tendsto_nhds_unique L₂ (L.congr fun n => ?_), tendsto_nhds_unique L₃ (L.congr fun n => ?_)⟩
  · exact (hK.smoothCollisionPairing_smul c (F n) (G n) (H n)).1.symm
  · exact (hK.smoothCollisionPairing_smul c (F n) (G n) (H n)).2.1.symm
  · exact (hK.smoothCollisionPairing_smul c (F n) (G n) (H n)).2.2.symm

/-- AMUXY JFA 2012, Proposition 3.4(ii) in real norms of the Phase 1
weighted velocity space and the velocity-slice dissipation. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_norm_collisionForm_le_two_weights
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : -(3 / 2 : ℝ) < γ) (hγ' : -3 * s ≤ γ) :
    let p := s + γ / 2
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : WeightedVelocityL2 p) {h : V → ℝ}, Measurable h →
      nonIsotropicEnergy K f ≠ ⊤ → nonIsotropicEnergy K g ≠ ⊤ → nonIsotropicEnergy K h ≠ ⊤ →
      ‖collisionForm K f g h‖ ≤ C * (‖f‖ * (J(K, (g : V → ℝ))).toReal +
        ‖g‖ * (J(K, (f : V → ℝ))).toReal) * (J(K, h)).toReal := by
  intro p
  obtain ⟨C, hC, hb⟩ := hK.exists_collisionForm_le_two_weights hγ hγ'
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun f g h hh hfE hgE hhE => ?_⟩
  have hf : Measurable (f : V → ℝ) := (Lp.stronglyMeasurable f).measurable
  have hg : Measurable (g : V → ℝ) := (Lp.stronglyMeasurable g).measurable
  have h := (hb hf hg hh hfE hgE hhE).2
  have hp : (γ + 2 * s) / 2 = p := by dsimp only [p]; ring
  rw [hp, ← enorm_weightedVelocityL2 p f, ← enorm_weightedVelocityL2 p g] at h
  have h₁ := ENNReal.mul_ne_top (show ‖f‖ₑ ≠ ⊤ from enorm_ne_top) (collisionRoot_ne_top.mpr hgE)
  have h₂ := ENNReal.mul_ne_top (show ‖g‖ₑ ≠ ⊤ from enorm_ne_top) (collisionRoot_ne_top.mpr hfE)
  have hfin := ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩))
    (collisionRoot_ne_top.mpr hhE)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_add h₁ h₂, toReal_enorm]
    using ENNReal.toReal_mono hfin h

/-- A one-sided product form of Theorem 1.2, with the ordinary `L²`
contribution in the first slot. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_collisionForm_le_one_sided_product
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      MemLp f 2 volume → nonIsotropicEnergy K f ≠ ⊤ → nonIsotropicEnergy K g ≠ ⊤ →
      nonIsotropicEnergy K h ≠ ⊤ →
      ‖collisionForm K f g h‖ₑ ≤ A * (J(K, f) + eLpNorm f 2 volume) * J(K, g) * J(K, h) := by
  obtain ⟨C, hC, hc⟩ := hK.exists_collisionForm_le hγ
  obtain ⟨D, hD, hd⟩ := hK.exists_weightedL2_le_collisionRoot
  let B := 2 * C * D
  have hB : B ≠ ⊤ := by unfold B; finiteness
  refine ⟨B, hB, fun {f g h} hf hg hh hf₂ hfE hgE hhE => ?_⟩
  have hγ' : (γ + 2 * s) / 2 = s + γ / 2 := by ring
  have hN (u : V → ℝ) (hu : Measurable u) :
      eLpNorm (fun v => bracket v ^ (s + γ / 2) * u v) 2 volume ≤ D * J(K, u) := by
    simpa only [hγ'] using hd hu
  let X := J(K, f)
  let Y := J(K, g)
  let U := eLpNorm f 2 volume
  let N (u : V → ℝ) := eLpNorm (fun v => bracket v ^ (s + γ / 2) * u v) 2 volume
  have hNg := ne_top_of_le_ne_top (ENNReal.mul_ne_top hD (collisionRoot_ne_top.mpr hgE)) (hN g hg)
  have h₁ : N f * Y ≤ D * X * Y := mul_le_mul_left (hN f hf) _
  have h₂ : N g * X ≤ D * X * Y := by
    rw [mul_right_comm]
    exact mul_le_mul_left (hN g hg) _
  have h₃ : min (U * N g) (N f * eLpNorm g 2 volume) ≤ D * U * Y := by
    exact ((min_le_left _ _).trans (mul_le_mul_right (hN g hg) U)).trans_eq
      (show U * (D * Y) = D * U * Y by ac_rfl)
  have H := (hc hf hg hh hfE hgE hhE
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hf₂.2.ne hNg) (min_le_left _ _))).2
  refine H.trans ((mul_le_mul_left (mul_le_mul_right
    (add_le_add (add_le_add h₁ h₂) h₃) C) _).trans ?_)
  change C * (D * X * Y + D * X * Y + D * U * Y) * J(K, h) ≤ B * (X + U) * Y * J(K, h)
  have he : D * X * Y + D * X * Y + D * U * Y ≤ (2 * D) * (X + U) * Y := by
    rw [mul_add, add_mul]
    refine add_le_add ?_ (mul_le_mul_left ?_ Y)
    · rw [two_mul, add_mul, add_mul]
    · rw [two_mul, add_mul]
      exact le_self_add
  exact (mul_le_mul_left (mul_le_mul_right he C) _).trans_eq (by unfold B; ac_rfl)

/-- AMUXY JFA 2012, Theorem 1.2. Joint continuity in the non-isotropic
energy and ordinary square-integrable velocity topology of the evolution. -/
theorem NonCutoff.IsPowerLawNonCutoff.tendsto_collisionForm_of_tendsto_sub
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {ι : Type*} {l : Filter ι} {f g h : V → ℝ} {F G H : ι → V → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) (hh₂ : MemLp h 2 volume)
    (hfE : nonIsotropicEnergy K f ≠ ⊤) (hgE : nonIsotropicEnergy K g ≠ ⊤)
    (hhE : nonIsotropicEnergy K h ≠ ⊤)
    (hF : ∀ i, Measurable (F i) ∧ MemLp (F i) 2 volume ∧ nonIsotropicEnergy K (F i) ≠ ⊤)
    (hG : ∀ i, Measurable (G i) ∧ MemLp (G i) 2 volume ∧ nonIsotropicEnergy K (G i) ≠ ⊤)
    (hH : ∀ i, Measurable (H i) ∧ MemLp (H i) 2 volume ∧ nonIsotropicEnergy K (H i) ≠ ⊤)
    (hF₂ : Tendsto (fun i => eLpNorm (F i - f) 2 volume) l (𝓝 0))
    (hFt : Tendsto (fun i => J(K, F i - f)) l (𝓝 0))
    (hGt : Tendsto (fun i => J(K, G i - g)) l (𝓝 0))
    (hHt : Tendsto (fun i => J(K, H i - h)) l (𝓝 0)) :
    Tendsto (fun i => collisionForm K (F i) (G i) (H i)) l (𝓝 (collisionForm K f g h)) := by
  obtain ⟨A, hA, hB⟩ := hK.exists_collisionForm_le_one_sided_product hγ
  let X := J(K, f) + eLpNorm f 2 volume
  let Y := J(K, g)
  let Z := J(K, h)
  have hX : X ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨collisionRoot_ne_top.mpr hfE, hf₂.2.ne⟩
  have hY : Y ≠ ⊤ := collisionRoot_ne_top.mpr hgE
  have hZ : Z ≠ ⊤ := collisionRoot_ne_top.mpr hhE
  have hg' := tendsto_nonIsotropicEnergy_rpow_half_of_tendsto_sub K
    (fun i => (hG i).1) hg (fun i => (hG i).2.2) hgE hGt
  have hh' := tendsto_nonIsotropicEnergy_rpow_half_of_tendsto_sub K
    (fun i => (hH i).1) hh (fun i => (hH i).2.2) hhE hHt
  have ht₁ := ENNReal.Tendsto.const_mul (hFt.add hF₂) (a := A) (Or.inr hA)
  have ht₂ := ENNReal.Tendsto.const_mul hGt (a := A * X)
    (Or.inr (ENNReal.mul_ne_top hA hX))
  simp only [add_zero, mul_zero] at ht₁ ht₂
  have L₁ := ENNReal.Tendsto.mul (ENNReal.Tendsto.mul ht₁ (Or.inr hY) hg'
    (Or.inr ENNReal.zero_ne_top)) (Or.inr hZ) hh' (Or.inr (by simp))
  have L₂ := ENNReal.Tendsto.mul ht₂ (Or.inr hZ) hh' (Or.inr ENNReal.zero_ne_top)
  have L₃ := ENNReal.Tendsto.const_mul hHt (a := A * X * Y)
    (Or.inr (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA hX) hY))
  have L := (L₁.add L₂).add L₃
  simp only [zero_mul, mul_zero, zero_add] at L
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : Tendsto (fun i => ‖collisionForm K (F i) (G i) (H i) -
      collisionForm K f g h‖ₑ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds L (fun _ => bot_le) ?_
    intro i
    obtain ⟨hFm, hF₂, hFe⟩ := hF i
    obtain ⟨hGm, hG₂, hGe⟩ := hG i
    obtain ⟨hHm, hH₂, hHe⟩ := hH i
    change ‖collisionForm K (F i) (G i) (H i) - collisionForm K f g h‖ₑ ≤ _
    rw [hK.collisionForm_sub_eq hγ hFm hGm hHm hf hg hh hF₂ hG₂ hH₂ hf₂ hg₂ hh₂
      hFe hGe hHe hfE hgE hhE]
    have b₁ := hB (hFm.sub hf) hGm hHm (hF₂.sub hf₂)
      (collisionEnergy_sub_ne_top hFm hf hFe hfE) hGe hHe
    have b₂ := hB hf (hGm.sub hg) hHm hf₂ hfE (collisionEnergy_sub_ne_top hGm hg hGe hgE) hHe
    have b₃ := hB hf hg (hHm.sub hh) hf₂ hfE hgE (collisionEnergy_sub_ne_top hHm hh hHe hhE)
    exact (enorm_add_le _ _).trans (add_le_add
      ((enorm_add_le _ _).trans (add_le_add b₁ b₂)) b₃)
  simpa only [Function.comp_def, toReal_enorm, ENNReal.toReal_zero]
    using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hbound

end KineticTheory.Boltzmann
