import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationCollisionEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationDifferenceEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseSignedTransport

/-! # Contraction of the successive frozen problems at the lower weight -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal

/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- Local notation for `(some (Sum.inl i) : SpatialDerivative)`. -/
local notation "a[" i "]" => (some (Sum.inl i) : SpatialDerivative)

/-- Small radius and time caps can be chosen simultaneously so that the difference estimate is
contractive and its exponential factor is at most two. -/
private theorem exists_difference_caps {ε β b A B C S r : ℝ}
    (hε : 0 < ε) (hβ : 0 < β) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hS : 0 ≤ S) :
    ∃ δ > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∃ T₀ > (0 : ℝ),
      C * δ ≤ ε ∧ B * (S * δ) ^ 2 ≤ β / 256 ∧
      ∀ T ∈ Ioc 0 T₀, 2 * (A * T + B * (r ^ 2 * R₀)) ≤ 1 / 8 ∧
        Real.exp ((2 * b) * T) ≤ 2 := by
  let δg := ε / (1 + C)
  let δf := Real.sqrt (β / (256 * (1 + B))) / (1 + S)
  let δ := min δg δf
  let R₀ := 1 / (32 * (1 + B * r ^ 2))
  let T₀ := min (Real.log 2 / (1 + 2 * b)) (1 / (32 * (1 + A)))
  have hδg : 0 < δg := div_pos hε (by positivity)
  have hδf : 0 < δf := div_pos (Real.sqrt_pos.2 (div_pos hβ (by positivity)))
    (by positivity)
  have hδ : 0 < δ := lt_min hδg hδf
  have hR₀ : 0 < R₀ := by unfold R₀; positivity
  have hT₀ : 0 < T₀ := lt_min (div_pos (Real.log_pos (by norm_num)) (by positivity)) (by positivity)
  let N := S * δ
  have hδG : C * δ ≤ ε := by
    refine (mul_le_mul_of_nonneg_left (min_le_left δg δf) hC).trans ?_
    calc
      _ ≤ (1 + C) * δg := mul_le_mul_of_nonneg_right (by linarith only []) hδg.le
      _ = _ := by unfold δg; field_simp
  have hδN : N ≤ Real.sqrt (β / (256 * (1 + B))) := by
    refine (mul_le_mul_of_nonneg_left (min_le_right δg δf) hS).trans ?_
    calc
      _ ≤ (1 + S) * δf :=
        mul_le_mul_of_nonneg_right (by linarith only []) hδf.le
      _ = _ := by unfold δf; field_simp
  have hNg : B * N ^ 2 ≤ β / 256 := by
    have hn := pow_le_pow_left₀ (show 0 ≤ N by unfold N; positivity) hδN 2
    rw [Real.sq_sqrt (div_nonneg hβ.le (by positivity))] at hn
    have h := mul_le_mul_of_nonneg_left hn hB
    refine h.trans ?_
    calc
      _ = (β / 256) * (B / (1 + B)) := by field_simp
      _ ≤ β / 256 * 1 := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (show 0 < 1 + B by positivity)).mpr (by linarith only []))
        (div_nonneg hβ.le (by norm_num))
      _ = _ := mul_one _
  refine ⟨δ, hδ, R₀, hR₀, T₀, hT₀, hδG, hNg, fun T hT => ?_⟩
  have hsmall : 2 * (A * T + B * (r ^ 2 * R₀)) ≤ 1 / 8 := by
    have ht := hT.2.trans (min_le_right _ _)
    have hAt : A * T ≤ 1 / 32 := by
      have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1 + A by positivity)
      rw [show (1 + A) * (1 / (32 * (1 + A))) = 1 / 32 by field_simp] at h
      nlinarith only [h, hT.1]
    have hr : (1 + B * r ^ 2) * R₀ = 1 / 32 := by unfold R₀; field_simp
    nlinarith only [hAt, hr, hR₀]
  have hExp : Real.exp ((2 * b) * T) ≤ 2 := by
    have ht := mul_le_mul_of_nonneg_left (hT.2.trans (min_le_left _ _))
      (show 0 ≤ 1 + 2 * b by positivity)
    rw [show (1 + 2 * b) * (Real.log 2 / (1 + 2 * b)) = Real.log 2 by field_simp] at ht
    exact (Real.exp_le_exp.mpr (by linarith only [ht, hT.1])).trans_eq
      (Real.exp_log (by norm_num))
  exact ⟨hsmall, hExp⟩

set_option maxHeartbeats 3800000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The same contraction applies to consecutive iterates and to two
nonlinear weak solutions with the same initial perturbation. -/
theorem exists_frozen_difference_contraction {K : CollisionKernel 3}
    {s γ k w : ℝ} {B₀ m₀ : ℝ≥0} (hK : HasAngularTailBound K s B₀) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w)
    (hweight : (24 : ℝ) ≤ w - (3 + γ) / 2)
    (hwk : w ≤ derivativeWeight m₀ k none)
    (htr : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k a[i])
    (hbg : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ k + γ / 2 - 2 * (m₀ : ℝ))
    (Q : WeightedL2DiagonalCoercivity K s γ w hs₀.le hγ.le) :
    let d := w + γ / 2
    let e := d + 2 * s
    let hwd : w ≤ d := by dsimp [d]; linarith
    let hde : d ≤ e := by dsimp [e]; linarith
    let htop := commonWeight_le m₀ (k + γ / 2) none
    let J := lowerPhaseEnergyComponent (s := s) (he.trans htop)
    let D := (realVelocityInclusion (s := s) le_rfl hde).compLpL 2 μ
    let I := (realVelocityInclusion (t := s) (v := d) (w := d) hs₀.le le_rfl).compLpL 2 μ
    let L := lowerRealPhasePivot hwk
    ∃ δ > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∃ T₀ > (0 : ℝ),
      ∀ {T : ℝ}, T ∈ Ioc 0 T₀ → ∀ (f₀ : WeightedJet 0 m₀ k), f₀.IsReal →
      ∀ (g g' f f' : ℝ → WeightedJet 0 m₀ k)
        (G G' F F' : ℝ → WeightedJet s m₀ (k + γ / 2)),
      let ν := volume.restrict (Ioo 0 T)
      let E (f g : ℝ → WeightedJet 0 m₀ k) (F G : ℝ → WeightedJet s m₀ (k + γ / 2)) :=
        differenceEnergy ν (Q.α / 2) Q.β
          (fun t => ‖L (f t - g t)‖) (fun t => ‖I (D (J (F t - G t)))‖)
          (fun t => ‖D (J (F t - G t))‖)
      FrozenWeakEquation K T g f f₀ → FrozenWeakEquation K T g' f' f₀ →
      MemLp g ⊤ ν → MemLp g' ⊤ ν → MemLp f ⊤ ν → MemLp f' ⊤ ν →
      MemLp G 2 ν → MemLp G' 2 ν → MemLp F 2 ν → MemLp F' 2 ν →
      (∀ᵐ t ∂ν, (g t).IsReal ∧ (G t).IsReal ∧ (g t).SameTopCoeffs (G t) ∧
        (g t).HasNonnegativeDensity ∧ ‖g t‖ ≤ δ) →
      (∀ᵐ t ∂ν, (g' t).IsReal ∧ (G' t).IsReal ∧ (g' t).SameTopCoeffs (G' t)) →
      (∀ᵐ t ∂ν, (f t).IsReal ∧ (F t).IsReal ∧ (f t).SameTopCoeffs (F t)) →
      (∀ᵐ t ∂ν, (f' t).IsReal ∧ (F' t).IsReal ∧ (f' t).SameTopCoeffs (F' t) ∧ ‖f' t‖ ≤ δ) →
      (∫ t, ‖F' t‖ ^ 2 ∂ν) ≤ R₀ →
      E f f' F F' ≤ E g g' G G' / 2 := by
  intro d e hwd hde htop J D I L
  let G₀ := lowerBackgroundComponent (s := 0) hbg
  let C₀ := lowerBackgroundBound 0 hbg
  have hC₀ : 0 < C₀ := lowerBackgroundBound_pos 0 hbg
  let R := lowerBackgroundBound s he
  have hR : 0 < R := lowerBackgroundBound_pos s he
  let S := lowerBackgroundBound 0 (hwd.trans hbg)
  have hS : 0 < S := lowerBackgroundBound_pos 0 (hwd.trans hbg)
  have hC := exists_frozenDifference_collision_energy hK hfwd hk hkin hs₀ hs hγ hγ₁
    hw hweight hbg he Q
  dsimp only at hC
  obtain ⟨ε, hε, b, hb, A, hA, B, hB, hcol⟩ := hC
  let α := Q.α / 2
  let β := Q.β
  obtain ⟨δ, hδ, R₀, hR₀, T₀, hT₀, hδG, hNg, hCaps⟩ :=
    exists_difference_caps hε Q.fractional_pos hb hA hB hC₀.le hS.le (r := R)
  refine ⟨δ, hδ, R₀, hR₀, T₀, hT₀, ?_⟩
  intro T hT f₀ hf₀ g g' f f' G G' F F' ν E heq heq' hg hg' hf hf' hG hG' hF hF'
    hgG hgG' hfF hfF' hFsmall
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let H := phaseSignGelfandBetween μ hs₀.le hwd
  let M := maxwellianState 0 m₀ k
  let M₁ := maxwellianState s m₀ (k + γ / 2)
  let C := integrateVelocityForm μ Q.Q.pairing
  let A₀ := phaseTransport m₀ k w htr
  let U (t : ℝ) := D (J (F t - F' t))
  let W (t : ℝ) := C (G₀ (g t + M)) (J (F t - F' t)) +
    C (G₀ (g t - g' t)) (J (F' t)) + C (G₀ (g t - g' t)) (J M₁) -
      H.j (A₀ (f t - f' t))
  have hw' : 9 / 2 < w := by linarith only [hw, hγ, le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hWE := frozenDifferenceEquation_memW hK hfwd hk hkin hs₀.le hs hγ hγ₁ hw' hT.1
    Q.Q hwk htr hbg (he.trans htop) f₀ hf₀ g g' f f' F F' heq heq' hg hg'
    (hf.mono_exponent le_top) (hf'.mono_exponent le_top) hF hF'
    (hgG.mp (hfF.mono fun _ hh gg => ⟨gg.1, hh⟩))
    (hgG'.mp (hfF'.mono fun _ hh gg => ⟨gg.1, hh.1, hh.2.1, hh.2.2.1⟩))
  change H.MemW 0 T 2 2 U W ∧ _ ∧ _ at hWE
  obtain ⟨hU, hinit, hRep⟩ := hWE
  let p (t : ℝ) := ‖L (f t - f' t)‖
  let u (t : ℝ) := ‖I (U t)‖
  let v (t : ℝ) := ‖U t‖
  let U' (t : ℝ) := D (J (G t - G' t))
  let p' (t : ℝ) := ‖L (g t - g' t)‖
  let u' (t : ℝ) := ‖I (U' t)‖
  let v' (t : ℝ) := ‖U' t‖
  let m (t : ℝ) := R * ‖F' t‖
  let N := S * δ
  obtain ⟨hsmall, hExp⟩ := hCaps T hT
  have hm : MemLp m 2 ν := hF'.norm.const_mul _
  have hmI : (∫ t, m t ^ 2 ∂ν) ≤ R ^ 2 * R₀ := by
    have hInt : (∫ t, m t ^ 2 ∂ν) = R ^ 2 * (∫ t, ‖F' t‖ ^ 2 ∂ν) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun t => by change (R * ‖F' t‖) ^ 2 = _; ring)
    exact hInt.le.trans (mul_le_mul_of_nonneg_left hFsmall (sq_nonneg _))
  have hPairEq : ∀ᵐ t ∂ν, W t (U t) + (α / 2 * u t ^ 2 + β / 2 * v t ^ 2) ≤
      (2 * b) * (‖H.ι (U t)‖ ^ 2 / 2) +
        (α / 256 * u' t ^ 2 + (A + B * m t ^ 2) * p' t ^ 2 + B * N ^ 2 * v' t ^ 2) := by
    filter_upwards [hgG, hgG', hfF, hfF', hRep] with t ht ht' hft hft' hrep
    have hp₀ : (g t - g' t).IsReal := (WeightedJet.realSubmodule 0 m₀ k).sub_mem ht.1 ht'.1
    have hP₀ : (G t - G' t).IsReal := (WeightedJet.realSubmodule s m₀ (k + γ / 2)).sub_mem
      ht.2.1 ht'.2.1
    have hpP := ht.2.2.1.sub ht'.2.2
    have hpiv : H.ι (U' t) = L (g t - g' t) := by
      change H.ι ((realVelocityInclusion (s := s) le_rfl hde).compLpL 2 μ
        (lowerPhaseEnergyComponent (he.trans htop) (G t - G' t))) = _
      rw [lowerPhaseEnergyComponent_weight_comp hde (he.trans htop) _ hP₀]
      exact phaseSignGelfand_lowerPhaseEnergyComponent hs₀.le hwd hwk
        (hde.trans (he.trans htop)) hp₀ hP₀ hpP
    have hEps : C₀ * ‖g t‖ ≤ ε :=
      (mul_le_mul_of_nonneg_left ht.2.2.2.2 hC₀.le).trans hδG
    have h := hcol (g t) (g t - g' t) (f' t) (G t - G' t) (F' t) (F t - F' t)
      ht.1 ht.2.2.2.1 hEps hp₀ hP₀ hpP hft'.1 hft'.2.1 hft'.2.2.1
    have hn : S * ‖f' t‖ ≤ N := mul_le_mul_of_nonneg_left hft'.2.2.2 hS.le
    have hnSq : (S * ‖f' t‖) ^ 2 ≤ N ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hS.le (norm_nonneg (f' t))) hn 2
    have hnTerm : B * (S * ‖f' t‖) ^ 2 * v' t ^ 2 ≤ B * N ^ 2 * v' t ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnSq hB) (sq_nonneg (v' t))
    have hfReal : (f t - f' t).IsReal := (WeightedJet.realSubmodule 0 m₀ k).sub_mem hft.1 hft'.1
    have hTr : H.j (A₀ (f t - f' t)) (U t) = 0 :=
      (GelfandTriple.j_apply H _ _).trans
        ((congrArg (fun z => ⟪A₀ (f t - f' t), z⟫_ℝ) hrep).trans
          (phaseTransport_inner_pivot_eq_zero hwk htr (f t - f' t) hfReal))
    let collision := (C (G₀ (g t + M)) (J (F t - F' t)) +
      C (G₀ (g t - g' t)) (J (F' t)) + C (G₀ (g t - g' t)) (J M₁)) (U t)
    have hW' : W t (U t) = collision :=
      (congrArg (collision - ·) hTr).trans (sub_zero _)
    have h' : W t (U t) + (α / 2 * u t ^ 2 + β / 2 * v t ^ 2) ≤
        b * ‖H.ι (U t)‖ ^ 2 + (α / 256 * u' t ^ 2 + (A + B * m t ^ 2) * p' t ^ 2 +
          B * (S * ‖f' t‖) ^ 2 * v' t ^ 2) :=
      ((congrArg (· + (α / 2 * u t ^ 2 + β / 2 * v t ^ 2)) hW').le.trans h).trans_eq
        (congrArg (fun x : ℝ => b * ‖H.ι (U t)‖ ^ 2 +
          (α / 256 * u' t ^ 2 + (A + B * m t ^ 2) * x ^ 2 + B * (S * ‖f' t‖) ^ 2 * v' t ^ 2))
          (congrArg norm hpiv))
    have hmul : b * ‖H.ι (U t)‖ ^ 2 = (2 * b) * (‖H.ι (U t)‖ ^ 2 / 2) :=
      (mul_div_assoc (2 * b) _ 2).symm.trans (by ring) |>.symm
    exact h'.trans (add_le_add hmul.le (add_le_add le_rfl hnTerm))
  have hp : MemLp p ⊤ ν := (L.comp_memLp' (hf.sub hf')).norm
  have hv : MemLp U 2 ν := (D.comp J).comp_memLp' (hF.sub hF')
  have hv' : MemLp U' 2 ν := (D.comp J).comp_memLp' (hG.sub hG')
  have hp' : MemLp p' ⊤ ν := (L.comp_memLp' (hg.sub hg')).norm
  exact differenceEnergy_contracts_of_profiles hT.1 (div_nonneg Q.velocity_pos.le (by norm_num))
    Q.fractional_pos.le hA hB (by positivity) hsmall hNg hExp hU hinit p u v p' u' v' m
    hp (I.comp_memLp' hv).norm hv.norm hp' (I.comp_memLp' hv').norm hv'.norm hm hmI
    (hRep.mono fun _ ht => (congrArg norm ht).symm) hPairEq

end KineticTheory.Boltzmann.AMSY
