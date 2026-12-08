import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.ClassSlices
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.SliceTransfer

/-! # Common Schwartz approximation of Gaussian solution slices -/

open Filter MeasureTheory PDEResLib TemperedDistribution Set
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

/-- The real Schwartz embedding and the real L² embedding give the same distribution. -/
theorem toDistribution_realSchwartz {a w : ℝ} (k : S) :
    (jH a w k).1.toDistribution =
      ((LpComplexification.ofRealLp (k.toLp 2) : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) := by
  let kc := k.postcompCLM Complex.ofRealCLM
  have he : kc.toLp 2 volume = LpComplexification.ofRealLp (k.toLp 2 volume) := by
    apply Lp.ext
    filter_upwards [kc.coeFn_toLp 2, k.coeFn_toLp 2,
      LpComplexification.coeFn_ofRealLp (k.toLp 2 volume)] with v hv hkv hz
    simp only [hv, hz, hkv, kc, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  change (WeightedBesselPotentialSpace.ofSchwartz kc :
    WeightedBesselPotentialSpace V ℂ a w 2).toDistribution = _
  rw [← he, Lp.toTemperedDistribution_toLp_eq,
    WeightedBesselPotentialSpace.toDistribution_ofSchwartz]

/-- A single Schwartz sequence approximates the velocity slice in its full Sobolev order. -/
theorem VelocitySobolevBound.exists_schwartz_approximation {a N : ℝ} {f : V → ℝ}
    (hf : VelocitySobolevBound a f N) :
    ∃ (F : ℕ → S) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
      ∀ n, VelocitySobolevBound a ((F n : V → ℝ) - f) (e n) := by
  obtain ⟨u, hu, hs, _⟩ := hf
  let B : WeightedBesselPotentialSpace V ℂ a 0 2 :=
    WeightedBesselPotentialSpace.ofBessel (BesselPotentialSpace.ofMemSobolev hs)
  have hB : B.toDistribution =
      ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) := by
    rw [WeightedBesselPotentialSpace.toDistribution_ofBessel, neg_zero,
      smulLeftCLM_bracketWeight_zero, BesselPotentialSpace.toDistribution_ofMemSobolev]
  let U : Hᵣ a 0 := ⟨B, by
    change B.toDistribution.IsReal
    rw [hB, TemperedDistribution.isReal_lp_iff]
    filter_upwards [LpComplexification.coeFn_ofRealLp u] with v hv
    simp [hv]⟩
  obtain ⟨Y, hY, hlim⟩ := mem_closure_iff_seq_limit.mp
    (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ a 0 U)
  choose F hF using hY
  have hlim' := ((hlim.congr fun n => (hF n).symm).sub_const U).norm
  rw [sub_self, norm_zero] at hlim'
  refine ⟨F, _, hlim', fun n => ?_⟩
  let L := (F n).toLp 2 volume - u
  let D := jH a 0 (F n) - U
  have hD : D.1.toDistribution =
      ((LpComplexification.ofRealLp L : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) := by
    change ((jH a 0 (F n)).1 - B).toDistribution = _
    rw [WeightedBesselPotentialSpace.toDistribution_sub, toDistribution_realSchwartz, hB]
    simp only [L, map_sub, ← Lp.toTemperedDistributionCLM_apply (μ := volume)]
  have hDb := (WeightedBesselPotentialSpace.toBessel D.1).memSobolev
  rw [WeightedBesselPotentialSpace.toDistribution_toBessel, smulLeftCLM_bracketWeight_zero,
    hD] at hDb
  refine ⟨L, (Lp.coeFn_sub _ _).trans (((F n).coeFn_toLp 2 volume).sub hu), hDb, ?_⟩
  have he : BesselPotentialSpace.ofMemSobolev hDb =
      WeightedBesselPotentialSpace.toBessel D.1 := by
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistribution_ofMemSobolev,
      WeightedBesselPotentialSpace.toDistribution_toBessel, smulLeftCLM_bracketWeight_zero, hD]
  rw [he]
  rfl

/-- The same approximants work after any Schwartz multiplication and at every lower order. -/
theorem exists_schwartz_mul_approximation {a b w N : ℝ} {f : V → ℝ} (hba : b ≤ a)
    (hf : VelocitySobolevBound a f N) (F : ℕ → S) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (hF : ∀ n, VelocitySobolevBound a ((F n : V → ℝ) - f) (e n))
    (ψ : S) (G : ℕ → S) (hG : ∀ n v, G n v = ψ v * F n v) :
    ∃ u : L², ∃ U : Hᵣ b w,
      (u : V → ℝ) =ᵐ[volume] (fun v => ψ v * f v) ∧
      U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
      Tendsto (fun n => jH b w (G n)) atTop (𝓝 U) := by
  obtain ⟨C, _, hC⟩ := exists_weightedVelocitySobolev_of_schwartz_mul ψ b w
  obtain ⟨u, U, hu, hU, _⟩ := hC (hf.mono_order hba)
  refine ⟨u, U, hu, hU, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hb (n : ℕ) : ‖jH b w (G n) - U‖ ≤ C * e n := by
    obtain ⟨d, D, hd, hD, hnorm⟩ := hC ((hF n).mono_order hba)
    have heq : (G n).toLp 2 volume - u = d := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub ((G n).toLp 2 volume) u, (G n).coeFn_toLp 2 volume,
        hu, hd] with v hv hg hvu hvd
      rw [hv, Pi.sub_apply, hg, hvu, hvd, Pi.sub_apply, hG n v, mul_sub]
    have hDU : jH b w (G n) - U = D := by
      apply Subtype.ext
      apply WeightedBesselPotentialSpace.ext
      change ((jH b w (G n)).1 - U.1).toDistribution = D.1.toDistribution
      rw [WeightedBesselPotentialSpace.toDistribution_sub, toDistribution_realSchwartz, hU,
        hD, ← heq]
      simp only [map_sub, ← Lp.toTemperedDistributionCLM_apply (μ := volume)]
    simpa only [hDU] using hnorm
  have hsmall := he.const_mul C
  rw [mul_zero] at hsmall
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall
    (fun _ => norm_nonneg _) hb

/-- Gaussian slices and their weighted versions admit compatible approximation
in every lower Sobolev order and every polynomial velocity weight. -/
theorem exists_gaussianSlice_schwartz_approximation
    {a r ρ₀ N : ℝ} (hr : r < ρ₀) {f : PhaseSpace 3 3 → ℝ} {x : V}
    (hf : VelocitySobolevBound a (gaussianWeightedSlice ρ₀ f x) N) (α ℓ : ℝ) :
    let h := gaussianWeightedSlice r f x
    let W (v : V) := spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v))
    let Approximates (G : ℕ → S) (g : V → ℝ) := ∀ b ≤ a, ∀ w : ℝ,
      ∃ u : L², ∃ U : Hᵣ b w, (u : V → ℝ) =ᵐ[volume] g ∧
        U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
        Tendsto (fun n => jH b w (G n)) atTop (𝓝 U)
    ∃ H HW : ℕ → S, (∀ n v, HW n v = W v * H n v) ∧
      Approximates H h ∧ Approximates HW (fun v => W v * h v) := by
  intro h W Approximates
  let c := ρ₀ - r
  let k := ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (2 * c)
  have hc : 0 < 2 * c := by dsimp only [c]; linarith
  let ψ := (Real.exp (-c) / k) • stdMaxwellianPowerRealSchwartz 3 (2 * c) hc
  have hψ (v : V) : ψ v = muKappa c 0 0 v := by
    simp only [ψ, smul_apply, smul_eq_mul, stdMaxwellianPowerRealSchwartz_apply]
    simpa only [zero_mul, sub_zero, k] using (muKappa_eq_maxwellianPower c 0 0 v).symm
  have hh (v : V) : ψ v * gaussianWeightedSlice ρ₀ f x v = h v := by
    rw [hψ, show h v = gaussianWeightedSlice r f x v from rfl,
      gaussianWeightedSlice, gaussianWeightedSlice, muKappa, zero_mul, sub_zero,
      ← mul_assoc, ← Real.exp_add, ← bracket_sq]
    congr 2
    dsimp only [c]
    ring
  obtain ⟨χ, hχ⟩ := exists_schwartz_mul_spatialVelocityWeight α ℓ x ψ
  obtain ⟨F, e, he, hF⟩ := hf.exists_schwartz_approximation
  let H (n : ℕ) := SchwartzMap.smulLeftCLM ℝ (ψ : V → ℝ) (F n)
  let HW (n : ℕ) := SchwartzMap.smulLeftCLM ℝ (χ : V → ℝ) (F n)
  have hH (n : ℕ) (v : V) : H n v = ψ v * F n v := by
    dsimp only [H]
    rw [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, smul_eq_mul]
  have hHW (n : ℕ) (v : V) : HW n v = χ v * F n v := by
    dsimp only [HW]
    rw [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, smul_eq_mul]
  refine ⟨H, HW, fun n v => by rw [hHW, hχ, mul_assoc, hH], ?_, ?_⟩
  · intro b hb w
    simpa only [hh] using exists_schwartz_mul_approximation hb hf F e he hF ψ H hH
  · intro b hb w
    simpa only [hχ, mul_assoc, hh] using
      exists_schwartz_mul_approximation hb hf F e he hF χ HW hHW

private theorem weightedSobolevToL2_ae_of_schwartz_sub {a w : ℝ} (ha : 0 ≤ a)
    {u : L²} {U : Hᵣ a w} {g : V → ℝ} (hu : (u : V → ℝ) =ᵐ[volume] g)
    (hU : U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)))
    (k : S) :
    (JFA.weightedSobolevToL2 ha (jH a w k - U).1 : V → ℂ) =ᵐ[volume]
      fun v => ((bracket v ^ w * (k v - g v) : ℝ) : ℂ) := by
  change (JFA.weightedSobolevToL2 ha ((jH a w k).1 - U.1) : V → ℂ) =ᵐ[volume] _
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (JFA.weightedSobolevToL2 ha (jH a w k).1)
    (JFA.weightedSobolevToL2 ha U.1), JFA.weightedSobolevToL2_ofSchwartz_ae (ℓ := w) ha k,
    weightedSobolevToL2_ae_of_real_repr ha hU, hu] with v hsub hk hv hvg
  change (JFA.weightedSobolevToL2 ha (jH a w k).1 : V → ℂ) v = _ at hk
  simp only [hsub, Pi.sub_apply, hk, hv, hvg, mul_sub, Complex.ofReal_sub]

/-- Strong weighted Sobolev convergence controls the weighted velocity L² error. -/
theorem tendsto_eLpNorm_weighted_schwartz_sub {a w : ℝ} (ha : 0 ≤ a)
    {u : L²} {U : Hᵣ a w} {g : V → ℝ} (hu : (u : V → ℝ) =ᵐ[volume] g)
    (hU : U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)))
    {G : ℕ → S} (hG : Tendsto (fun n => jH a w (G n)) atTop (𝓝 U)) :
    Tendsto (fun n => eLpNorm (fun v => bracket v ^ w * (G n v - g v)) 2 volume)
      atTop (𝓝 0) := by
  have hc : Continuous (fun y : Hᵣ a w => JFA.weightedSobolevToL2 ha y.1) :=
    (JFA.weightedSobolevToL2 ha).continuous.comp continuous_subtype_val
  have hlim := ((hc.continuousAt.tendsto.comp (hG.sub_const U))).enorm
  change Tendsto (fun n => ‖JFA.weightedSobolevToL2 ha (jH a w (G n) - U).1‖ₑ) atTop
    (𝓝 ‖JFA.weightedSobolevToL2 ha (U - U).1‖ₑ) at hlim
  rw [sub_self, Submodule.coe_zero, map_zero, enorm_zero] at hlim
  apply hlim.congr
  intro n
  rw [Lp.enorm_def]
  exact eLpNorm_congr_norm_ae ((weightedSobolevToL2_ae_of_schwartz_sub ha hu hU (G n)).mono
    fun v hv => by rw [hv, Complex.norm_real])

/-- Strong weighted Sobolev convergence at order `s` controls the collision-form error. -/
theorem tendsto_nonIsotropicEnergy_schwartz_sub
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {u : L²} {U : Hᵣ s (s + γ / 2)} {g : V → ℝ} (hg : Measurable g)
    (hu : (u : V → ℝ) =ᵐ[volume] g)
    (hU : U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)))
    {G : ℕ → S} (hG : Tendsto (fun n => jH s (s + γ / 2) (G n)) atTop (𝓝 U)) :
    Tendsto (fun n => nonIsotropicEnergy K ((G n : V → ℝ) - g)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := hK.exists_nonIsotropicEnergy_le_weightedSobolev
  have hnorm := (hG.sub_const U).enorm
  rw [sub_self, enorm_zero] at hnorm
  have hlim := ENNReal.Tendsto.const_mul (a := C)
    ((ENNReal.continuous_pow 2).continuousAt.tendsto.comp hnorm) (Or.inr hC)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    (fun n => hbound ((G n).continuous.measurable.sub hg) _
      (weightedSobolevToL2_ae_of_schwartz_sub hK.s_pos.le hu hU (G n)))

/-- Strong velocity L² convergence of the Schwartz representatives. -/
theorem tendsto_toLp_of_schwartz {u : L²} {U : Hᵣ 0 0} {g : V → ℝ}
    (hu : (u : V → ℝ) =ᵐ[volume] g)
    (hU : U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)))
    {G : ℕ → S} (hG : Tendsto (fun n => jH 0 0 (G n)) atTop (𝓝 U)) :
    Tendsto (fun n => (G n).toLp 2 volume) atTop (𝓝 u) := by
  apply tendsto_iff_enorm_sub_tendsto_zero.mpr
  have h := tendsto_eLpNorm_weighted_schwartz_sub le_rfl hu hU hG
  simp only [Real.rpow_zero, one_mul] at h
  refine h.congr fun n => ?_
  rw [Lp.enorm_def]
  exact eLpNorm_congr_ae (((G n).coeFn_toLp 2 volume).sub hu).symm |>.trans
    (eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm)

/-- Convergence of the real weighted velocity energy on Schwartz approximations. -/
theorem tendsto_weightedVelocityEnergy_schwartz_toReal {p a : ℝ} (ha : 0 ≤ a)
    {u : L²} {U : Hᵣ a (p / 2)} {g : V → ℝ}
    (hu : (u : V → ℝ) =ᵐ[volume] g)
    (hU : U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)))
    {G : ℕ → S} (hG : Tendsto (fun n => jH a (p / 2) (G n)) atTop (𝓝 U)) :
    Tendsto (fun n => (weightedVelocityEnergy p (G n)).toReal) atTop
      (𝓝 (weightedVelocityEnergy p g).toReal) := by
  let M := JFA.weightedSobolevToL2 (ℓ := p / 2) ha
  have h (y : Lp ℂ 2 (volume : Measure V)) (k : V → ℝ)
      (hy : (y : V → ℂ) =ᵐ[volume] fun v => ((bracket v ^ (p / 2) * k v : ℝ) : ℂ)) :
      ‖y‖ ^ 2 = (weightedVelocityEnergy p k).toReal := by
    have he : eLpNorm y 2 volume = eLpNorm (fun v => bracket v ^ (p / 2) * k v) 2 volume :=
      eLpNorm_congr_norm_ae (hy.mono fun v hv => by rw [hv, Complex.norm_real])
    rw [weightedVelocityEnergy_eq_eLpNorm_sq, ENNReal.toReal_pow, ← toReal_enorm,
      Lp.enorm_def, he]
  have hc : Continuous (fun y : Hᵣ a (p / 2) => M y.1) :=
    M.continuous.comp continuous_subtype_val
  have hlim := ((hc.continuousAt.tendsto.comp hG).norm).pow 2
  rw [h (M U.1) g ((weightedSobolevToL2_ae_of_real_repr ha hU).trans
    (hu.mono fun v hv => by simp only [hv]))] at hlim
  exact hlim.congr fun n => h _ _ (JFA.weightedSobolevToL2_ofSchwartz_ae ha (G n))

/-- The mixed extension at zero auxiliary order and weight. -/
theorem exists_diagonal_extension
    {K : CollisionKernel 3} {s γ ρ κ T t : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : AdmissibleGamma s γ) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (ht : t ∈ Icc 0 T) {a b w z : ℝ}
    (ha : s + 0 = a) (hb : s - 0 = b) (hw : 0 + max (γ + 2 * s) 0 = w) (hz : -0 = z) :
    ∃ Γ : L² →L[ℝ] Hᵣ a w →L[ℝ] Hᵣ b z →L[ℝ] ℝ,
      ∀ f g h : S, Γ (f.toLp 2) (jH a w g) (jH b z h) =
        modifiedWeakCollision K ρ κ t f g h := by
  subst a b w z
  obtain ⟨_, _, Γ, _, hΓ⟩ := exists_modifiedWeakCollision_extension (m := 0) (ℓ := 0)
    hK hγ hκ hT₀ hT le_rfl hK.s_pos.le t ht
  exact ⟨Γ, hΓ⟩

set_option maxHeartbeats 1600000 in
/-- The sharp diagonal estimate on measurable Gaussian slices of the orders used
for uniqueness. The same realization agrees with angular limits on compact tests. -/
theorem exists_modified_diagonal_le_gaussianSlices_of_background_order
    {K : CollisionKernel 3} {s γ ρ κ T s' ρ₀ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : AdmissibleGamma s γ) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hr : ρ < ρ₀) (hs' : 0 < s') (hss' : s' < s) (hs'₃ : s' < 3 / 4)
    (hβ' : -(3 / 2 : ℝ) < γ + 2 * s') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x : V, ∀ {f h : PhaseSpace 3 3 → ℝ} {A B : ℝ},
      Measurable f → Measurable h →
      VelocitySobolevBound (2 * s') (gaussianWeightedSlice ρ₀ f x) A →
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ h x) B →
      let f₀ := gaussianWeightedSlice (ρ - κ * t) f x
      let h₀ := gaussianWeightedSlice (ρ - κ * t) h x
      (0 ≤ᵐ[volume] f₀) →
      ∃ Q : Hᵣ s 0 →L[ℝ] ℝ,
        (∀ k : S, HasCompactSupport (k : V → ℝ) →
          Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε)
            ρ κ t f₀ h₀ k)
            (𝓝[>] 0) (𝓝 (Q (jH s 0 k)))) ∧
        ∃ (u v : L²) (U : Hᵣ s 0) (U₁ : Hᵣ s' (γ / 2)) (U₂ : Hᵣ (2 * s') 0),
          (u : V → ℝ) =ᵐ[volume] f₀ ∧ (v : V → ℝ) =ᵐ[volume] h₀ ∧
          U.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
          U₁.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
          U₂.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
          let a := ‖U₁‖ ^ 2
          let b := ‖U₂‖
          let D := collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f₀ v|) h₀
          let N := (eLpNorm f₀ 2 volume).toReal
          let W := (weightedVelocityEnergy (γ + 2 * s) h₀).toReal
          Q U ≤ -(1 / 4 : ℝ) * D.toReal +
            C * (if -(3 / 2 : ℝ) < γ then N * W else min (N * (a + W)) (b * W)) := by
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith
  obtain ⟨C, hC, hb⟩ := exists_modified_diagonal_le_of_strong_approximation
    hK hκ hT₀ hT hs' hss' hs'₃ hβ'
  refine ⟨C, hC, ?_⟩
  intro t ht x f h A B hf hh hfS hhS f₀ h₀ hf₀
  have hr' := (sub_le_self ρ (mul_nonneg hκ ht.1)).trans_lt hr
  have hfm : Measurable f₀ := by unfold f₀ gaussianWeightedSlice bracket; fun_prop
  have hhm : Measurable h₀ := by unfold h₀ gaussianWeightedSlice bracket; fun_prop
  obtain ⟨F, _, _, hF, _⟩ := exists_gaussianSlice_schwartz_approximation hr' hfS 0 0
  obtain ⟨H, _, _, hH, _⟩ := exists_gaussianSlice_schwartz_approximation hr' hhS 0 0
  obtain ⟨u, U, hu, hU, hFu⟩ := hF 0 (by linarith [hK.s_pos]) 0
  obtain ⟨v, V₀, hv, hV, hHv⟩ := hH s le_rfl 0
  obtain ⟨u₂, U₂, hu₂, hU₂, hF₂⟩ := hF (2 * s') le_rfl 0
  obtain ⟨v₁, V₁, hv₁, hV₁, hH₁⟩ := hH s' hss'.le (γ / 2)
  obtain ⟨v₂, V₂, hv₂, hV₂, hH₂⟩ := hH s le_rfl (s + γ / 2)
  obtain ⟨_, V₃, _, _, hH₃⟩ := hH s le_rfl (max (γ + 2 * s) 0)
  obtain ⟨vW, VW, hvW, hVW, hHW⟩ := hH s le_rfl ((γ + 2 * s) / 2)
  obtain ⟨Γ, hΓ⟩ := exists_diagonal_extension hK hγ hκ hT₀ hT ht
    (add_zero s) (sub_zero s) (zero_add _) neg_zero
  have hFu' := tendsto_toLp_of_schwartz hu hU hFu
  have hHv' := tendsto_eLpNorm_weighted_schwartz_sub hK.s_pos.le hv hV hHv
  have hF' := tendsto_eLpNorm_weighted_schwartz_sub le_rfl hu hU hFu
  simp only [Real.rpow_zero, one_mul] at hHv' hF'
  have hflp : MemLp f₀ 2 volume := (Lp.memLp u).ae_eq hu
  have hhlp : MemLp h₀ 2 volume := (Lp.memLp v).ae_eq hv
  have hu' : hflp.toLp f₀ = u := Lp.ext (hflp.coeFn_toLp.trans hu.symm)
  have hlim : Tendsto (fun n => modifiedWeakCollision K ρ κ t (F n) (H n) (H n)) atTop
      (𝓝 (Γ u V₃ V₀)) := by
    have hc : Continuous (fun z : L² × Hᵣ s (max (γ + 2 * s) 0) × Hᵣ s 0 =>
        Γ z.1 z.2.1 z.2.2) :=
      ((Γ.continuous.comp continuous_fst).clm_apply
        (continuous_fst.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd)
    exact (hc.continuousAt.tendsto.comp (hFu'.prodMk_nhds (hH₃.prodMk_nhds hHv))).congr
      (fun n => hΓ (F n) (H n) (H n))
  obtain ⟨P, hP, hPF⟩ := hK.exists_nonIsotropicEnergy_le_weightedSobolev
  have hE : nonIsotropicEnergy K h₀ ≠ ⊤ := ne_top_of_le_ne_top (by finiteness)
    (hPF hhm V₂ ((weightedSobolevToL2_ae_of_real_repr hK.s_pos.le hV₂).trans
      (hv₂.mono fun v hv => by simp only [hv, h₀])))
  have hW := tendsto_weightedVelocityEnergy_schwartz_toReal hK.s_pos.le hvW hVW hHW
  rw [show v₁ = v from Lp.ext (hv₁.trans hv.symm)] at hV₁
  rw [show u₂ = u from Lp.ext (hu₂.trans hu.symm)] at hU₂
  have hB : Tendsto (fun n => ‖(BesselPotentialSpace.ofSchwartz
      ((F n).postcompCLM Complex.ofRealCLM) : BesselPotentialSpace V ℂ (2 * s') 2)‖)
      atTop (𝓝 ‖U₂‖) := by
    refine hF₂.norm.congr fun n => ?_
    rw [WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ,
      WeightedBesselPotentialSpace.norm_def, WeightedBesselPotentialSpace.toBessel_ofSchwartz]
    congr 2
    ext x
    simp [bracketWeight_zero]
  have hHF := tendsto_nonIsotropicEnergy_schwartz_sub hK hhm hv₂ hV₂ hH₂
  have hdiag := hb t ht hfm hhm hflp hf₀ hE F H _ _ _ _ hF' hHF hlim hW (hH₁.norm.pow 2) hB
  refine ⟨Γ u V₃, ?_, u, v, V₀, V₁, U₂, hu, hv, hV, hV₁, hU₂, hdiag⟩
  intro k hk
  rw [← hu']
  exact tendsto_modifiedCutoffWeakCollision_eq_extension hK hβ hκ hT₀ hT ht
    Γ hΓ hfm hhm hflp hhlp V₃ k hk F H (hu' ▸ hFu') hH₃ hHv'

/-- The diagonal estimate with the order-2s background used in Proposition 4.10. -/
theorem exists_modified_diagonal_le_gaussianSlices
    {K : CollisionKernel 3} {s γ ρ κ T s' ρ₀ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : AdmissibleGamma s γ) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hr : ρ < ρ₀) (hs' : 0 < s') (hss' : s' < s) (hs'₃ : s' < 3 / 4)
    (hβ' : -(3 / 2 : ℝ) < γ + 2 * s') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x : V, ∀ {f h : PhaseSpace 3 3 → ℝ} {A B : ℝ},
      Measurable f → Measurable h →
      VelocitySobolevBound (2 * s) (gaussianWeightedSlice ρ₀ f x) A →
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ h x) B →
      let f₀ := gaussianWeightedSlice (ρ - κ * t) f x
      let h₀ := gaussianWeightedSlice (ρ - κ * t) h x
      (0 ≤ᵐ[volume] f₀) →
      ∃ Q : Hᵣ s 0 →L[ℝ] ℝ,
        (∀ k : S, HasCompactSupport (k : V → ℝ) →
          Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε)
            ρ κ t f₀ h₀ k)
            (𝓝[>] 0) (𝓝 (Q (jH s 0 k)))) ∧
        ∃ (u v : L²) (U : Hᵣ s 0) (U₁ : Hᵣ s' (γ / 2)) (U₂ : Hᵣ (2 * s') 0),
          (u : V → ℝ) =ᵐ[volume] f₀ ∧ (v : V → ℝ) =ᵐ[volume] h₀ ∧
          U.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
          U₁.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
          U₂.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
          let a := ‖U₁‖ ^ 2
          let b := ‖U₂‖
          let D := collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f₀ v|) h₀
          let N := (eLpNorm f₀ 2 volume).toReal
          let W := (weightedVelocityEnergy (γ + 2 * s) h₀).toReal
          Q U ≤ -(1 / 4 : ℝ) * D.toReal +
            C * (if -(3 / 2 : ℝ) < γ then N * W else min (N * (a + W)) (b * W)) := by
  obtain ⟨C, hC, h⟩ := exists_modified_diagonal_le_gaussianSlices_of_background_order
    hK hγ hκ hT₀ hT hr hs' hss' hs'₃ hβ'
  exact ⟨C, hC, fun t ht x _ _ _ _ hf hg hF hG =>
    h t ht x hf hg (hF.mono_order (by linarith)) hG⟩

end KineticTheory.Boltzmann.AMUXY.ARMA
