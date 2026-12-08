import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.SobolevCoerciveDiagonal
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CoerciveCommutator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.NonnegativeUniqueness
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.RawCoercivity

/-! # Uniqueness under strong coercivity -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V

private theorem nonIsotropicEnergy_congr {K : CollisionKernel 3} {f g : V → ℝ}
    (hf : Measurable f) (hg : Measurable g) (h : f =ᵐ[volume] g) :
    nonIsotropicEnergy K f = nonIsotropicEnergy K g := by
  rw [nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq K hf,
    nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq K hg,
    eLpNorm_congr_ae (velocityCollisionVector_congr_ae K h)]

set_option maxHeartbeats 1600000 in
/-- The two coercivity inequalities use the same Gaussian phase energy comparison. -/
theorem ae_eq_of_gaussian_coercivity (weak : Bool) {K : CollisionKernel 3} {s γ T ρ₀ ρ κ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ) (hβ₂ : γ + 2 * s < 2)
    (hT : 0 < T) (hκ : 0 < κ) (hρT : 0 < ρ - κ * T) (hρ : ρ < ρ₀)
    {F₀ : Phase → ℝ} {F G : ℝ → Phase → ℝ}
    (hf : IsWeakSolutionF K T F₀ F) (hg : IsWeakSolutionF K T F₀ G)
    (hF : HasGaussianVelocitySlices T s ρ₀ F) (hG : HasGaussianVelocitySlices T s ρ₀ G)
    (hC : if weak then
        HasRawCoercivityOnCompactTests K γ s T F (fun ψ => ‖jH s (γ / 2) ψ‖ ^ 2) ∧
          (∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod (volume : Measure Phase), 0 ≤ F p.1 p.2)
      else HasRawCoercivityOnCompactTests K γ s T F (fun ψ => (nonIsotropicEnergy K ψ).toReal))
    (hUniform : ∃ M : ℝ, 0 < γ + 2 * s → ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ (F t) x) M)
    (h₀ : LocallyIntegrable (fun z => gaussianGauge ρ κ (0, z) * F₀ z) volume) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), F t =ᵐ[volume] G t := by
  let ν := volume.restrict (Ioo 0 T)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
  let α : ℝ := 7 / 4
  let ℓ : ℝ := 2
  let W := phaseVelocityWeight α ℓ
  let β := γ + 2 * s
  let βp := max β 0
  let L := ℓ - γ / 2
  let w := L + βp
  let z := γ / 2 - ℓ
  let r := (ρ + ρ₀) / 2
  let r' := (r + ρ₀) / 2
  have hs := hK.s_pos.le
  have hα : 3 / 2 < α := by norm_num [α]
  have hα₀ : 0 ≤ α := by norm_num [α]
  have hℓ : 0 ≤ ℓ := by norm_num [ℓ]
  have hz : -L = z := by dsimp [z, L]; ring
  have hr : ρ < r := by dsimp [r]; linarith
  have hrr' : r < r' := by dsimp [r', r]; linarith
  have hr' : r' < ρ₀ := by dsimp [r', r]; linarith
  have hβ₀ : 0 ≤ βp := le_max_right _ _
  have hβp₂ : βp < 2 := max_lt hβ₂ (by norm_num)
  have hDweight : s + γ / 2 ≤ βp := by
    dsimp only [βp, β]
    linarith [le_max_left (γ + 2 * s) 0, le_max_right (γ + 2 * s) 0]
  let time := projIcc 0 T hT.le
  obtain ⟨R₀, hR₀, R, hR, hRep⟩ := exists_weightedVelocityGraphTest hK α ℓ hα₀
  have hfam := exists_measurable_modifiedWeakCollision_extension (ℓ := L) hK hγ hκ.le hT.le hρT
    (le_rfl : (0 : ℝ) ≤ 0) hs
  dsimp only at hfam
  rw [add_zero s, sub_zero s, hz] at hfam
  obtain ⟨A, hA, Γ, hΓ, hΓS, hΓm⟩ := hfam
  obtain ⟨Q, u₁, uΔ, UΔ, U₂, hQ, hEval, hSource, hTest⟩ :=
    exists_gaussianWeightedDifferenceSource hK hγ hT hκ.le hρT hρ hα le_rfl le_rfl
      hA hR₀ R hR hRep Γ hΓ hΓS (hΓm (continuous_projIcc.measurable.comp measurable_fst)) hF hG
  obtain ⟨u, p, q, hu, hp, hq, hEnergyRep, hEnergy⟩ :=
    exists_energy_of_weightedGaussianSource hK hT hκ.le hρT hρ hα le_rfl le_rfl
      hf hg hF hG h₀ hQ hTest
  let J (t : ℝ) (f : V → ℝ) (v : V → ℝ) :=
    if weak then collisionDifferenceEnergyWith K (fun y => muKappa ρ κ t y * |f y|) v
    else nonIsotropicEnergy K v
  let N (v : L²) (Y : Hᵣ s (γ / 2)) :=
    if weak then ‖Y‖ ^ 2 else (nonIsotropicEnergy K v).toReal
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith [(max_lt_iff.mp hγ).2]
  obtain ⟨⟨a, ha, has, ha₃, haβ⟩, j, hj, hjs, hjβ⟩ :=
    exists_diagonal_commutator_orders hK.s_pos hK.s_lt_one (max_lt_iff.mp hγ).1 hβ
  obtain ⟨c, C, hc, hC₀, hDiag⟩ :
      ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᵐ t ∂ν, ∀ᵐ x : V,
        ∀ Λ : L² →L[ℝ] Hᵣ s βp →L[ℝ] Hᵣ s 0 →L[ℝ] ℝ,
        (∀ f g h : S, Λ (f.toLp 2) (jH s βp g) (jH s 0 h) =
          modifiedWeakCollision K ρ κ t f g h) →
        ∀ f : L², (f : V → ℝ) =ᵐ[volume] gaussianWeightedSlice (ρ - κ * t) (F t) x →
        ∀ (v : L²) (U : Hᵣ s βp) (Z : Hᵣ s 0) (Y : Hᵣ s (γ / 2)),
        U.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) :
          TemperedDistribution V ℂ) →
        Z.1.toDistribution = U.1.toDistribution → Y.1.toDistribution = U.1.toDistribution →
        Λ f U Z ≤ -c * (J t f v).toReal - c * N v Y +
          C * (weightedVelocityEnergy βp v).toReal := by
    cases weak
    · obtain ⟨c, C, hc, hC₀, h⟩ := HasRawCoercivityOnCompactTests.exists_modifiedDiagonal_le
        hK hγ hT.le hκ.le hρT hρ.le (w := βp) (z := 0) (r := βp) le_rfl hβ₀ hDweight
        (by linarith) hF (by simpa using hC)
      refine ⟨c / 2, C, half_pos hc, hC₀, h.mono fun t ht => ht.mono fun x hx => ?_⟩
      intro Λ hΛ f hf v U Z Y hU hZ _
      have he := hx Λ hΛ f hf v U U Z hU rfl hZ
      dsimp [J, N]
      linarith only [he]
    · obtain ⟨hraw, hpos⟩ := hC
      have hPos : ∀ᵐ t ∂ν, ∀ᵐ x : V, ∀ᵐ v : V, 0 ≤ F t (x, v) :=
        (Measure.ae_ae_of_ae_prod hpos).mono fun _ ht => Measure.ae_ae_of_ae_prod ht
      obtain ⟨c, C, hc, hC₀, h⟩ := hraw.exists_sobolevModifiedDiagonal_le hK hγ hT.le hκ.le
        hρT hρ.le (w := βp) rfl ha has ha₃ haβ hF hPos
      refine ⟨min c (1 / 16), C, lt_min hc (by norm_num), hC₀,
        h.mono fun t ht => ht.mono fun x hx => ?_⟩
      intro Λ hΛ f hf v U Z Y hU hZ hY
      refine (hx Λ hΛ f hf v U Z Y hU hZ hY).trans ?_
      dsimp [J, N]
      gcongr <;> first | exact min_le_left c (1 / 16 : ℝ) | exact min_le_right c (1 / 16 : ℝ)
  let ε := c / 2
  have hε : 0 < ε := half_pos hc
  obtain ⟨M, fL, hM, _, hFL⟩ := hF.exists_source_L2Field hκ.le hρ.le
  obtain ⟨B, D, hB, hD, hCom⟩ := exists_coercive_energyCommutator_le
    (w := w) (z := z) (w' := βp) (z' := 0) hK hγ hκ.le hT.le hρT hr hα hℓ hM hε hj hjs hjβ weak
  have hd := hF.sub hG
  let H (t : ℝ) (z : Phase) := W z * (F - G) t z
  let I (t : ℝ) (z : Phase) := W z * H t z
  have hH := hd.mul_phaseVelocityWeight (ℓ := ℓ) hK.s_pos hK.s_lt_one hr' hα₀
  have hI := hH.mul_phaseVelocityWeight (ℓ := ℓ) hK.s_pos hK.s_lt_one hrr' hα₀
  obtain ⟨_, _, _, hHS⟩ := (hH.lower_gaussian hrr').2
  obtain ⟨_, _, _, hIS⟩ := hI.2
  obtain ⟨_, _, _, hDS⟩ := (hd.lower_gaussian (hrr'.trans hr')).2
  obtain ⟨_, bf, hbf, hFS⟩ := (hF.lower_gaussian (hrr'.trans hr')).2
  obtain ⟨_, bg, hbg, hGS⟩ := hG.2
  obtain ⟨Mu, hMu⟩ := hUniform
  obtain ⟨Cref, hCref, hLiftF⟩ := exists_weightedVelocitySobolev_of_gaussianSlice
    (ρ := r) (b := s) le_rfl (hrr'.trans hr') 0
  let Nu := Cref * Mu
  let b (t : ℝ) := if 0 < β then Nu else bf t
  have hb : MemLp b 2 ν := by
    by_cases h : 0 < β
    · simpa only [b, if_pos h] using (memLp_const (μ := ν) (p := 2) Nu)
    · simpa only [b, if_neg h] using hbf
  have hBS : ∀ᵐ t ∂ν, ∀ᵐ x : V, VelocitySobolevBound s (gaussianWeightedSlice r (F t) x) (b t) := by
    by_cases h : 0 < β
    · filter_upwards [hMu h] with t ht
      apply ht.mono
      intro x hx
      obtain ⟨v, U, hv, hU, hN⟩ := hLiftF hx
      exact velocitySobolevBound_of_repr_zero hv U hU (by simpa only [b, if_pos h, Nu] using hN)
    · simpa only [b, if_neg h] using hFS.mono (fun _ ht => ht.mono fun _ hx => hx.2)
  obtain ⟨Cg, hCg, hLiftG⟩ := @exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    s s ρ₀ (ρ - κ * T) ρ le_rfl hρ w
  obtain ⟨_, _, l0⟩ := @exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    s s r (ρ - κ * T) ρ le_rfl hr 0
  obtain ⟨_, _, lw⟩ := @exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    s s r (ρ - κ * T) ρ le_rfl hr βp
  obtain ⟨_, _, lγ⟩ := @exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    s s r (ρ - κ * T) ρ le_rfl hr (γ / 2)
  obtain ⟨R₁, hR₁, hRS⟩ :=
    exists_norm_weightedGraphTest_le_of_sobolev hK.s_pos hK.s_lt_one hα₀ R hRep
  obtain ⟨_, _, l1⟩ := @exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    s s r (ρ - κ * T) ρ le_rfl hr 1
  obtain ⟨Ca, hCa, hDamp⟩ := exists_velocityEnergy_toReal_le_damping hβp₂ hκ
    (show 0 ≤ C + B + D * ‖Nu‖ by positivity)
  obtain ⟨Ct, hCt, hTr⟩ := exists_inner_weightedTransport_le α ℓ
  let Cg' := A * (R₀ + R₁) * Cg
  let P := Cg' ^ 2 / (4 * ε)
  let k (t : ℝ) := 2 * (Ct + Ca + C + B + D * ‖b t‖ + ε + P * bg t ^ 2)
  have hki : Integrable k ν := by
    have h₁ := (hb.norm.integrable (by norm_num)).const_mul D
    have h₂ := hbg.integrable_sq.const_mul P
    refine (((integrable_const (Ct + Ca + C + B + ε)).add h₁).add h₂).const_mul 2 |>.congr ?_
    exact ae_of_all _ fun t => by dsimp only [k, Pi.mul_apply, Pi.add_apply]; ring
  refine ae_eq_of_weightedGaussian_energyWork_le (k := k) hT (hEnergyRep.mono fun _ ht => ht.1)
    hEnergy hki (integrable_gaussianGraphWork hK hQ hp hq hu)
    (ae_of_all _ fun _ => by dsimp [k, P]; positivity) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hEnergyRep, hEval, hSource, hDiag, hFL,
    hBS, hGS, hHS, hIS, hDS] with t ht hEn hQe hRe hDt hFLt hBt hGt hHt hIt hdt
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have htt : (time t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem _ htI)
  have ht' : ρ - κ * t ∈ Icc (ρ - κ * T) ρ :=
    ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left htI.2 hκ.le) _,
      sub_le_self _ (mul_nonneg hκ.le htI.1)⟩
  have hΓt (a b c : S) := hΓS (time t) a b c
  simp only [htt] at hΓt
  obtain ⟨Λ, hΛ⟩ := exists_diagonal_extension hK hγ hκ.le hT.le hρT htI
    (add_zero s) (sub_zero s) (zero_add βp) neg_zero
  have hqr := hEn.2.2.trans (hEn.1.symm.mono fun y hy =>
    congrArg (fun a => κ * (1 + ‖y.2‖ ^ 2) * a) hy)
  have hFmeas : Measurable (F t) := hF.1.comp (measurable_const.prodMk measurable_id)
  have hHmeas : Measurable (H t) := (contDiff_phaseVelocityWeight α ℓ).continuous.measurable.mul
    (hFmeas.sub (hG.1.comp (measurable_const.prodMk measurable_id)))
  let d (x : V) := (plainGraphSections K (u t)) x
  let b₁ (x : V) := Γ (time t) (u₁ (t, x)) (UΔ (t, x)) (R x (d x))
  let b₂ (x : V) := Γ (time t) (uΔ (t, x)) (U₂ (t, x)) (R x (d x))
  let E (p : ℝ) (x : V) := (weightedVelocityEnergy p (d x).toL2).toReal
  let e := Ca + C + B + D * ‖b t‖ + ε + P * bg t ^ 2
  have hsection := ae_sections_of_ae_phase (u t) hEn.1
  have hPoint : ∀ᵐ x : V, b₁ x + b₂ x ≤ e * E 0 x + κ * E 2 x := by
    filter_upwards [hsection, hRe, hDt, hFLt, hBt, hGt, hHt, hIt, hdt] with
      x hx hrep hDiagx hFx hBx hGx hHx hIx hdx
    let v := (d x).toL2
    let h₀ := gaussianWeightedSlice (ρ - κ * t) (H t) x
    have hW := gaussianWeightedSlice_mul (ρ - κ * t) W ((F - G) t) x
    have hWW := gaussianWeightedSlice_mul (ρ - κ * t) W (H t) x
    have hv : (v : V → ℝ) =ᵐ[volume] h₀ := hx.trans (ae_of_all _ fun y =>
      (congrArg (W (x, y) * ·) (gaussianProfile_eq_gaussianWeightedSlice ρ κ (F - G) t x y)).trans
        (hW y).symm)
    have hY : (weightedSobolevToL2 hs (R x (d x)).1 : V → ℂ) =ᵐ[volume]
        (fun y => ((bracket y ^ z * gaussianWeightedSlice (ρ - κ * t) (I t) x y : ℝ) : ℂ)) :=
      (hRep x (d x)).trans (hv.mono fun y hy =>
        congrArg (fun a => ((bracket y ^ z * a : ℝ) : ℂ))
          ((congrArg (W (x, y) * ·) hy).trans (hWW y).symm))
    obtain ⟨v₁, V₁, hv₁, hV₁, _⟩ := lw _ ht' hHx.2
    obtain ⟨v₀, V₀, hv₀, hV₀, _⟩ := l0 _ ht' hHx.2
    obtain ⟨v₂, V₂, hv₂, hV₂, _⟩ := l1 _ ht' hHx.2
    have hE₂ : weightedVelocityEnergy 2 v ≠ ⊤ := by
      rw [velocityEnergy_congr hv]
      simpa only [mul_one] using weightedVelocityEnergy_ne_top_of_repr hs V₂
        (weightedRepresentation_of_distribution hs hv₂ hV₂)
    have hm : Measurable h₀ := by unfold h₀ gaussianWeightedSlice bracket; fun_prop
    have hJ := nonIsotropicEnergy_congr (K := K) (d x).measurable_toL2 hm hv
    have hE : weightedVelocityEnergy βp h₀ ≠ ⊤ :=
      (velocityEnergy_congr hv βp) ▸ ne_top_of_le_ne_top hE₂ (velocityEnergy_mono hβp₂.le v)
    obtain ⟨vγ, Y, hvγ, hVγ, _⟩ := lγ _ ht' hHx.2
    have hSame (v' : L²) (hv' : (v' : V → ℝ) =ᵐ[volume] h₀) : v' = v := Lp.ext (hv'.trans hv.symm)
    have hYγ := weightedRepresentation_of_distribution hs hvγ hVγ
    rw [hSame v₁ hv₁] at hV₁
    rw [hSame v₀ hv₀] at hV₀
    rw [hSame vγ hvγ] at hVγ
    have hDiag' := hDiagx Λ hΛ (u₁ (t, x)) hrep.1 v V₁ V₀ Y hV₁
      (hV₀.trans hV₁.symm) (hVγ.trans hV₁.symm)
    have hsx := (weightedRepresentation_of_distribution hs hrep.2.1 hrep.2.2.1)
    have hNu : ‖u₁ (t, x)‖ ≤ M := (show u₁ (t, x) = fL (t, x) from
      Lp.ext (hrep.1.trans hFx.1.symm)) ▸ hFx.2
    have hB₁ := hCom t htI x hFmeas hHmeas hBx hdx.2 hHx.2 hIx.2 hW hWW
      (Γ (time t)) Λ hΓt hΛ hrep.1 hNu hsx hY
      (weightedRepresentation_of_distribution hs hv hV₁)
      (weightedRepresentation_of_distribution hs hv hV₀)
      (hJ ▸ (d x).finite_dissipation) hE
    have hDE :
        collisionDifferenceEnergyWith K
          (fun y => muKappa ρ κ t y * |gaussianWeightedSlice (ρ - κ * t) (F t) x y|) h₀ =
        collisionDifferenceEnergyWith K (fun y => muKappa ρ κ t y * |u₁ (t, x) y|) v := by
      unfold collisionDifferenceEnergyWith
      apply lintegral_congr_ae
      filter_upwards [ae_velocity_collision_evaluations K hrep.1,
        ae_velocity_collision_evaluations K hv] with y hy hy'
      rw [hy.2.1, hy'.1, hy'.2.2]
    have hB₁' : b₁ x - Λ (u₁ (t, x)) V₁ V₀ ≤ ε * (J t (u₁ (t, x)) v).toReal +
        (B + D * ‖b t‖) * E βp x := by
      change _ ≤ ε * (J t (gaussianWeightedSlice (ρ - κ * t) (F t) x) h₀).toReal +
        (B + D * ‖b t‖) * (weightedVelocityEnergy βp h₀).toReal at hB₁
      simpa only [J, hDE, ← hJ, ← velocityEnergy_congr hv] using hB₁
    obtain ⟨vG, hvG, hVG⟩ := hrep.2.2.2
    have hNG := norm_le_of_same_repr (U₂ (t, x)) hvG hVG (hLiftG _ ht' hGx.2)
    have hN' : ‖U₂ (t, x)‖ ≤ Cg * ‖bg t‖ :=
      hNG.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hCg)
    have hDiff : (v : V → ℝ) =ᵐ[volume] (fun y => W (x, y) * uΔ (t, x) y) :=
      (hv.trans (ae_of_all _ hW)).trans
        (hrep.2.1.symm.mono fun y hy => congrArg (W (x, y) * ·) hy)
    have hCross (n : ℝ) {r : ℝ} (hr' : r ≤ R₀ + R₁)
        (hr : ‖R x (d x)‖ ≤ r * bracket x ^ (-α) * n) (hn : 0 ≤ n) :
        b₂ x ≤ (Cg' * ‖bg t‖) * bracket x ^ (-α) * ‖uΔ (t, x)‖ * n := calc
      _ ≤ A * ‖uΔ (t, x)‖ * (Cg * ‖bg t‖) * ((R₀ + R₁) * bracket x ^ (-α) * n) :=
        (le_abs_self _).trans ((hΓ _ _ _ _).trans (by
          gcongr <;> exact hr.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hr' (bracket_rpow_nonneg _ _)) hn)))
      _ = _ := by dsimp only [Cg']; ring
    have hB₂ : b₂ x ≤ ε * N v Y + (ε + P * bg t ^ 2) * E 0 x := by
      by_cases he : weak = true
      · have hr := hRS x (d x) Y (hYγ.trans (hv.symm.mono fun y hy =>
          congrArg (fun a : ℝ => ((bracket y ^ (γ / 2) * a : ℝ) : ℂ)) hy))
        have hbound := hCross ‖Y‖ (le_add_of_nonneg_left hR₀) hr (norm_nonneg _)
        have hp := spatialDecay_mul_pivotNorm_le hα₀ (by norm_num [α, ℓ]) x (uΔ (t, x)) (d x) hDiff
        have hh : b₂ x ≤ (Cg' * ‖bg t‖) * ‖v‖ * ‖Y‖ :=
          hbound.trans (by rw [mul_assoc (Cg' * _)]; gcongr)
        have hy := mul_sqrt_sqrt_le (D := ‖Y‖ ^ 2) (E := ‖v‖ ^ 2) (sq_nonneg _) (sq_nonneg _)
          hε (Cg' * ‖bg t‖)
        rw [Real.sqrt_sq (norm_nonneg Y), Real.sqrt_sq (norm_nonneg v)] at hy
        have hE₀ : ‖v‖ ^ 2 = E 0 x := by
          simp only [E, v, weightedVelocityEnergy_eq_eLpNorm_sq, zero_div, Real.rpow_zero, one_mul,
            ← Lp.enorm_def, ENNReal.toReal_pow, toReal_enorm]
        simp only [N, if_pos he]
        rw [Real.norm_eq_abs] at hh
        rw [mul_pow, Real.norm_eq_abs, sq_abs, hE₀,
          show Cg' ^ 2 * bg t ^ 2 / (4 * ε) = P * bg t ^ 2 by dsimp only [P]; ring] at hy
        nlinarith only [hy, hh, mul_nonneg hε.le (show 0 ≤ E 0 x from ENNReal.toReal_nonneg)]
      · have hB := crossCollision_le_graphEnergy (ℓ := ℓ) hα₀ (by norm_num [α, ℓ]) hε
          (by dsimp only [Cg']; positivity) x (uΔ (t, x)) (d x) hDiff
          (hCross _ (le_add_of_nonneg_right hR₁) (hR x (d x)) (norm_nonneg _))
        rw [mul_pow, Real.norm_eq_abs, sq_abs,
          show Cg' ^ 2 * bg t ^ 2 / (4 * ε) = P * bg t ^ 2 by dsimp only [P]; ring] at hB
        simpa only [N, if_neg he] using hB
    have hAB : (C + B + D * ‖b t‖) * E βp x ≤
        (Ca + C + B + D * ‖b t‖) * E 0 x + κ * E 2 x := by
      by_cases h : 0 < β
      · have hh := hDamp (d x).measurable_toL2 hE₂
        simp only [b, if_pos h] at hh ⊢
        have hcoef : Ca ≤ Ca + C + B + D * ‖Nu‖ := by
          linarith [mul_nonneg hD (norm_nonneg Nu)]
        exact hh.trans (add_le_add_left
          (mul_le_mul_of_nonneg_right hcoef (show 0 ≤ E 0 x from ENNReal.toReal_nonneg)) _)
      · have hh : βp = 0 := max_eq_right (le_of_not_gt h)
        rw [hh]
        have hpos := ENNReal.toReal_nonneg (a := weightedVelocityEnergy 2 v)
        nlinarith only [mul_nonneg hCa (show 0 ≤ E 0 x from ENNReal.toReal_nonneg),
          mul_nonneg hκ.le hpos]
    have hN₀ : 0 ≤ N v Y := by
      dsimp [N]
      split_ifs <;> positivity
    dsimp only [e, ε] at hB₁' hB₂ ⊢
    nlinarith only [hB₁', hDiag', hB₂, hAB, mul_nonneg hc.le hN₀,
      mul_nonneg hc.le (ENNReal.toReal_nonneg (a := J t (u₁ (t, x)) v))]
  have hWork : Q t (u t) = (∫ x, b₁ x + b₂ x) + ∫ _ : V, (0 : ℝ) := by
    rw [integral_zero, add_zero, integral_add (hQe (u t)).2.1 (hQe (u t)).2.2]
    exact (hQe (u t)).1
  calc
    _ ≤ 2 * ((Ct + e + 0) * ‖plainFieldL2 K (u t)‖ ^ 2) := mul_le_mul_of_nonneg_left
      (gaussianGraphWork_le_of_spatialBounds hK hκ Ct hTr (u t) (p t) (q t) (Q t)
        hEn.1 hEn.2.1 hqr hWork (A₁ := e) (A₂ := 0) (δ₁ := κ) (δ₂ := 0)
        (by dsimp [e, P]; positivity) le_rfl hκ.le le_rfl (by simp) hPoint
        (ae_of_all _ fun _ => by simp)) (by norm_num : (0 : ℝ) ≤ 2)
    _ = _ := by dsimp only [k, e]; ring

/-- Strong raw coercivity controls the order-s Gaussian comparison. If γ+2s is
nonpositive the reference Sobolev bound need only be square-integrable in time. -/
theorem ae_eq_of_gaussian_strongCoercivity :
    type_of% (@ae_eq_of_gaussian_coercivity false) := @ae_eq_of_gaussian_coercivity false

end KineticTheory.Boltzmann.AMUXY.ARMA
