import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.MacroSliceExpansion

/-!
# The macroscopic–macroscopic contribution in (6.11)

Estimation of `J¹¹` in the proof of Lemma 6.4 (p. 997): with `g₁ = (a + b·v + c|v|²) μ^{1/2}`,
`J¹¹ ∼ ∫ ∂^α_x(A²) (Γ(φ_k, φ_m), ∂^α_x g₂) dx`, where `φ_k, φ_m ∈ N`. The velocity factor is bounded
by `|||∂^α_x g₂|||` (Lemma 2.15), and the product of coefficients by Lemma 6.1, giving
`|J¹¹| ≲ ‖A‖_{H^N} ‖∇_x A‖_{H^{N−1}} ‖g₂‖_{X^N} ≲ E_N^{1/2} D_N`.

## Main results

* `IsPowerLawNonCutoff.exists_spatialComponentGraphPairing_macroMacro_le`: the bound for one Leibniz
  term.
* `IsPowerLawNonCutoff.exists_spatialEnergyGraphPairing_macroMacro_le`: the macroscopic–macroscopic
  term of (6.11).
-/

open Filter MeasureTheory PDEResLib MultiIndex
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "D" => VelocityDissipationSpace
local notation "I" => HydroIdx 3
local notation "A" => PhaseDerivativeIndex
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))

/-- The global collision form is bilinear in finite syntheses: `Γ(∑ aᵢ qᵢ, ∑ bⱼ qⱼ)` tested against
`w` is `∑ aᵢ bⱼ Γ(qᵢ, qⱼ)` tested against `w`. -/
private theorem AMUXY.JFA.globalCollisionForm_synthesis {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (q : I → D K) (a b : I → ℝ) (w : D K) :
    hK.globalCollisionForm hγ ![∑ i, a i • q i, ∑ i, b i • q i, w] =
      ∑ i, ∑ j, (a i * b j) * hK.globalCollisionForm hγ ![q i, q j, w] := by
  let B := (hK.globalCollisionForm hγ).toMultilinearMap
  have h₀ (f g : D K) : Function.update (![0, g, w] : Fin 3 → D K) 0 f = ![f, g, w] := by
    funext i
    fin_cases i <;> rfl
  have h₁ (f g : D K) : Function.update (![f, 0, w] : Fin 3 → D K) 1 g = ![f, g, w] := by
    funext i
    fin_cases i <;> rfl
  have ha (g : D K) : B ![∑ i, a i • q i, g, w] = ∑ i, a i * B ![q i, g, w] := by
    have hs (i : I) : B ![a i • q i, g, w] = a i * B ![q i, g, w] := by
      simpa only [h₀, smul_eq_mul] using B.map_update_smul ![0, g, w] 0 (a i) (q i)
    rw [← h₀, B.map_update_sum]
    simp only [h₀, hs]
  have hb (f : D K) : B ![f, ∑ j, b j • q j, w] = ∑ j, b j * B ![f, q j, w] := by
    have hs (j : I) : B ![f, b j • q j, w] = b j * B ![f, q j, w] := by
      simpa only [h₁, smul_eq_mul] using B.map_update_smul ![f, 0, w] 1 (b j) (q j)
    rw [← h₁, B.map_update_sum]
    simp only [h₁, hs]
  change B _ = ∑ i, ∑ j, (a i * b j) * B ![q i, q j, w]
  rw [ha]
  simp_rw [hb, Finset.mul_sum, mul_assoc]

/-- With two macroscopic basis profiles as inputs, the collision form is bounded by the ordinary
`L²` norm of the test, since `Γ(φ_k, φ_m)` behaves like `L₂ φ_k` (Lemma 2.15). -/
private theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_gaussianInputPairing_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i j : I, ∀ w : D K,
      ‖hK.globalCollisionForm hγ ![hK.schwartzToVelocityDissipation (macroBasisSchwartz i),
        hK.schwartzToVelocityDissipation (macroBasisSchwartz j), w]‖ₑ ≤ C * ‖w.val.snd‖ₑ := by
  obtain ⟨B, hB, hBound⟩ := hK.exists_enorm_globalCollisionForm_le_unweighted hsoft hγ
  let q (i : I) := hK.schwartzToVelocityDissipation (macroBasisSchwartz i)
  let C (i j : I) := B * (‖(q i).toL2‖ₑ * ‖(q j).val.snd‖ₑ +
    ‖(q i).val.snd‖ₑ * ‖(q j).toL2‖ₑ)
  refine ⟨∑ i, ∑ j, C i j, ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr
    fun j _ => by unfold C; finiteness, fun i j w => ?_⟩
  have hC : C i j ≤ ∑ k, ∑ l, C k l :=
    (Finset.single_le_sum (f := C i) (fun _ _ => bot_le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k => ∑ l, C k l) (fun _ _ => bot_le) (Finset.mem_univ i))
  exact (hBound ![q i, q j, w]).trans (mul_le_mul' hC le_rfl)

/-- Cauchy–Schwarz in position for a product of two coefficient derivatives against the collision
norm of a test slice, in the form used with Lemma 6.1. -/
private theorem AMUXY.JFA.macroProduct_lintegral_mul_collisionSlice_le
    {K : CollisionKernel 3} {N : ℕ}
    (u w : W K N) (i j : I) (a b c : A (derivativeOrders N 0)) :
    let f := spatialMacroCoefficient u i (macroSpatialIndex a)
    let g := spatialMacroCoefficient u j (macroSpatialIndex b)
    (∫⁻ x : V, ‖(f * g) x‖ₑ * velocitySliceDissipation K (w.toEnergy.components c) x) ≤
      eLpNorm (f * g) 2 volume * ‖w.coordinates.snd‖ₑ := by
  intro f g
  have hf : MemLp f 2 volume := memLp_spatialMomentDerivative u _ (by
    change order (macroSpatialIndex a) ≤ _
    rw [order_macroSpatialIndex]
    exact a.property.1)
  have hg : MemLp g 2 volume := memLp_spatialMomentDerivative u _ (by
    change order (macroSpatialIndex b) ≤ _
    rw [order_macroSpatialIndex]
    exact b.property.1)
  obtain ⟨hm, h₂, hD⟩ := finite_spatialGraphComponent w c
  let J := velocitySliceDissipation K (w.toEnergy.components c)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := (volume : Measure V))
    Real.HolderConjugate.two_two
    (hf.1.mul hg.1).enorm (aemeasurable_velocitySliceDissipation hm h₂ hD)
  have h₁ : (∫⁻ x : V, ‖(f * g) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = eLpNorm (f * g) 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    norm_num
  have h₂ : (∫⁻ x : V, J x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ‖w.coordinates.snd‖ₑ := by
    rw [lintegral_velocitySliceDissipation_sq hm h₂ hD, ← phaseDissipation_root_eq_coordinates]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    exact Finset.single_le_sum (f := fun c => sliceDissipation K (w.toEnergy.components c))
      (fun _ _ => bot_le) (Finset.mem_univ c)
  rw [h₁] at h
  exact h.trans (mul_le_mul' le_rfl h₂)

/-- Each macroscopic–macroscopic Leibniz term is controlled by one
spatial energy norm, one macroscopic gradient norm, and the test
collision norm. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_spatialComponentGraphPairing_macroMacro_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u w : W K N) (a b c : A (derivativeOrders N 0)),
      (∑ j, (a.val + b.val) j) ≤ N →
      let f := spatialMacroPart hK u
      ‖spatialComponentGraphPairing hK hγ ![a, b, c] ![f, f, w]‖ₑ ≤
        C * ‖u.toEnergy‖ₑ * spatialMacroCoefficientGradient u * ‖w.coordinates.snd‖ₑ := by
  obtain ⟨C₁, hC₁, hVelocity⟩ := hK.exists_enorm_gaussianInputPairing_le hsoft hγ
  obtain ⟨B, hB, hProduct⟩ := exists_spatialMacroCoefficient_product_le (K := K) hN
  let M := (Fintype.card I : ℝ≥0∞) ^ 2
  have hM : M ≠ ⊤ := by unfold M; finiteness
  refine ⟨M * C₁ * B, ENNReal.mul_ne_top (ENNReal.mul_ne_top hM hC₁) hB,
    fun u w a b c hab => ?_⟩
  intro f
  let F := (f.toEnergy.components a : Phase → ℝ)
  let G := (f.toEnergy.components b : Phase → ℝ)
  let H := (w.toEnergy.components c : Phase → ℝ)
  let J := velocitySliceDissipation K H
  let r (i : I) := spatialMacroCoefficient u i (macroSpatialIndex a)
  let p (j : I) := spatialMacroCoefficient u j (macroSpatialIndex b)
  let Q (i j : I) (x : V) := C₁ * (‖(r i * p j) x‖ₑ * J x)
  have ha : order (macroSpatialIndex a) ≤ N := (order_macroSpatialIndex a).trans_le a.property.1
  have hb : order (macroSpatialIndex b) ≤ N := (order_macroSpatialIndex b).trans_le b.property.1
  have hOrd : order (macroSpatialIndex a) + order (macroSpatialIndex b) ≤ N := by
    rw [order_macroSpatialIndex, order_macroSpatialIndex, ← Finset.sum_add_distrib]
    exact hab
  have hpt : ∀ᵐ x ∂(volume : Measure V),
      ‖spatialCollisionIntegrand hK hγ F G H x‖ₑ ≤ ∑ i, ∑ j, Q i j x := by
    filter_upwards [ae_velocitySlice_spatialMacroPart hK u a,
      ae_velocitySlice_spatialMacroPart hK u b] with x h₁ h₂
    change ‖hK.globalCollisionForm hγ ![velocitySlice K F x, velocitySlice K G x,
      velocitySlice K H x]‖ₑ ≤ _
    rw [h₁, h₂, globalCollisionForm_synthesis]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [enorm_mul]
    exact (mul_le_mul' le_rfl (hVelocity i j (velocitySlice K H x))).trans_eq (by
      change ‖(r i * p j) x‖ₑ * (C₁ * J x) = _
      unfold Q
      ac_rfl)
  obtain ⟨hm, h₂, hD⟩ := finite_spatialGraphComponent w c
  have hj : AEMeasurable J volume := aemeasurable_velocitySliceDissipation hm h₂ hD
  have hMeas (i j : I) : AEMeasurable (Q i j) volume := by
    have hr : MemLp (r i) 2 volume := memLp_spatialMomentDerivative u _ ha
    have hp : MemLp (p j) 2 volume := memLp_spatialMomentDerivative u _ hb
    exact aemeasurable_const.mul ((hr.1.mul hp.1).enorm.mul hj)
  have hTerm (i j : I) : (∫⁻ x, Q i j x) ≤
      C₁ * (B * ‖u.toEnergy‖ₑ * spatialMacroCoefficientGradient u * ‖w.coordinates.snd‖ₑ) := by
    unfold Q
    rw [lintegral_const_mul' _ _ hC₁]
    apply mul_le_mul' le_rfl
    exact (macroProduct_lintegral_mul_collisionSlice_le u w i j a b c).trans
      (mul_le_mul' (hProduct u _ _ i j hOrd) le_rfl)
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae hpt).trans ?_)
  have hOuter (i : I) : AEMeasurable (fun x => ∑ j, Q i j x) volume := by
    have e : (fun x => ∑ j, Q i j x) = ∑ j, Q i j :=
      funext fun x => (Finset.sum_apply x Finset.univ (fun j => Q i j)).symm
    rw [e]
    exact Finset.aemeasurable_sum Finset.univ fun j _ => hMeas i j
  rw [lintegral_finsetSum' _ (fun i _ => hOuter i)]
  let C₂ := C₁ * (B * ‖u.toEnergy‖ₑ * spatialMacroCoefficientGradient u * ‖w.coordinates.snd‖ₑ)
  have hSum : (∑ i : I, ∫⁻ x, ∑ j : I, Q i j x) ≤ ∑ _i : I, ∑ _j : I, C₂ := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [lintegral_finsetSum' _ (fun j _ => hMeas i j)]
    exact Finset.sum_le_sum fun j _ => hTerm i j
  refine hSum.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C₂, M, pow_two]
  ac_rfl

/-- The macroscopic–macroscopic energy term of (6.11). -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_spatialEnergyGraphPairing_macroMacro_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u w : W K N,
      let f := spatialMacroPart hK u
      ‖spatialEnergyGraphPairing hK hγ ![f, f, w]‖ ≤
        C * ‖u.toEnergy‖ * (spatialMacroCoefficientGradient u).toReal * phaseCollisionNorm w := by
  let Ix := A (derivativeOrders N 0)
  let c (a : Ix) (b : ↥(Finset.Iic a.val)) := phaseLeibnizCoefficient a.val b.val
  let B : ℝ≥0∞ := ∑ a : Ix, ∑ b : ↥(Finset.Iic a.val), (c a b : ℝ≥0∞)
  have hB : B ≠ ⊤ := ENNReal.sum_ne_top.mpr fun a _ =>
    ENNReal.sum_ne_top.mpr fun b _ => ENNReal.natCast_ne_top _
  obtain ⟨C, hC, hBound⟩ := hK.exists_spatialComponentGraphPairing_macroMacro_le hsoft hγ hN
  refine ⟨(B * C).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro u w f
  let Y := C * ‖u.toEnergy‖ₑ * spatialMacroCoefficientGradient u * ‖w.coordinates.snd‖ₑ
  have hY : Y ≠ ⊤ := by
    unfold Y
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC enorm_ne_top)
        (spatialMacroCoefficientGradient_ne_top u))
      enorm_ne_top
  have h (a : Ix) (b : ↥(Finset.Iic a.val)) :
      ‖spatialComponentGraphPairing hK hγ (spatialLeibnizIndices a b) ![f, f, w]‖ₑ ≤ Y := by
    let i := spatialLeibnizIndices a b
    have hh := hBound u w (i 0) (i 1) (i 2) (spatialLeibnizIndices_total a b)
    have he : (![i 0, i 1, i 2] : Fin 3 → Ix) = i := by
      funext j
      fin_cases j <;> rfl
    rwa [he] at hh
  have hh : ‖spatialEnergyGraphPairing hK hγ ![f, f, w]‖ₑ ≤ B * Y := by
    unfold spatialEnergyGraphPairing
    refine (enorm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ a : Ix, ∑ b : ↥(Finset.Iic a.val), (c a b : ℝ≥0∞) * Y := by
        refine Finset.sum_le_sum fun a _ => (enorm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun b _ => ?_
        rw [enorm_mul, ← ofReal_norm, Real.norm_of_nonneg (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
        exact mul_le_mul' le_rfl (h a b)
      _ = _ := by unfold B; simp only [Finset.sum_mul]
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hB hY) hh
  simpa only [Y, ENNReal.toReal_mul, toReal_enorm, phaseCollisionNorm, mul_assoc] using hr

end KineticTheory.Boltzmann
