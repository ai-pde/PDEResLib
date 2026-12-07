import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.FrozenIterationBall
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationEstimate
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationConvergence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LocalRestriction

/-! # Theorem 1.1, including positivity and uniqueness -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal ProjectedSpace

/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- Local notation for `(some (Sum.inl i) : SpatialDerivative)`. -/
local notation "a[" i "]" => (some (Sum.inl i) : SpatialDerivative)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A local solution provides compatible real energy and dissipation representatives with a small
time-integrated squared norm. -/
private theorem local_solution_bounds {K : CollisionKernel 3}
    {s γ T ζ : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k}
    (hζ : 0 ≤ ζ) (h : IsLocalSolution K s γ T ζ f₀ f) :
    let ν := volume.restrict (Ioo 0 T)
    (∀ᵐ t ∂ν, ‖f t‖ ≤ ζ) ∧
    ∃ F : ℝ → WeightedJet s m₀ (k + γ / 2), MemLp F 2 ν ∧
      (∀ᵐ t ∂ν, (f t).IsReal ∧ (F t).IsReal ∧ (f t).SameTopCoeffs (F t)) ∧
      (∫ t, ‖F t‖ ^ 2 ∂ν) < ζ ^ 2 := by
  intro ν
  have hEss : ∀ᵐ t ∂ν, ‖f t‖ₑ ≤ eLpNormEssSup f ν := ae_le_eLpNormEssSup
  refine ⟨?_, ?_⟩
  · filter_upwards [hEss] with t ht
    have hbound : eLpNormEssSup f ν ≤ ENNReal.ofReal ζ := h.bounded
    simpa only [toReal_enorm, ENNReal.toReal_ofReal hζ] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht.trans hbound)
  · obtain ⟨F, hF, hEq, hD⟩ := h.dissipative
    refine ⟨F, hF, ?_, hD⟩
    filter_upwards [h.weak.2.1, hEq] with t hr ht
    have htop := WeightedJet.sameTopCoeffs_of_ae_eq ((ht none).mono fun _ he => he.symm)
    exact ⟨hr, (WeightedJet.isReal_iff_of_sameTopCoeffs htop).mp hr, htop⟩

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A difference energy bounded by half of itself forces equality of the two solution paths almost
everywhere in time. -/
private theorem local_eq_of_differenceEnergy_self {m₀ : ℝ≥0} {k w α β : ℝ} {ν : Measure ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hw : w ≤ derivativeWeight m₀ k none)
    {f g : ℝ → WeightedJet 0 m₀ k} (hf : MemLp f ⊤ ν) (hg : MemLp g ⊤ ν)
    (hR : ∀ᵐ t ∂ν, (f t).IsReal ∧ (g t).IsReal) {u v : ℝ → ℝ} :
    let p (t : ℝ) := ‖lowerRealPhasePivot hw (f t - g t)‖
    differenceEnergy ν α β p u v ≤ differenceEnergy ν α β p u v / 2 →
      f =ᵐ[ν] g := by
  intro p h
  have hp : MemLp p ⊤ ν := ((lowerRealPhasePivot hw).comp_memLp' (hf.sub hg)).norm
  filter_upwards [ae_zero_of_differenceEnergy_self hα hβ hp h, hR] with t ht hr
  change ‖lowerRealPhasePivot hw (f t - g t)‖ = 0 at ht
  have he := norm_eq_zero.mp ht
  rw [map_sub, sub_eq_zero] at he
  exact eq_of_lowerRealPhasePivot_eq hw hr.1 hr.2 he

set_option maxHeartbeats 590000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The squared norm of `u` is the integral `∫ t, ‖F t‖ ^ 2 ∂ν`. -/
private theorem real_timeL2_norm_sq {s k : ℝ} {m₀ : ℝ≥0} {ν : Measure ℝ}
    (u : Lp (WeightedJet.realSubmodule s m₀ k) 2 ν) {F : ℝ → WeightedJet s m₀ k}
    (h : (fun t => (timeL2Value u t).val) =ᵐ[ν] F) :
    ‖u‖ ^ 2 = ∫ t, ‖F t‖ ^ 2 ∂ν := by
  have hEq : ∀ᵐ t ∂ν, ‖u t‖ ^ 2 = ‖F t‖ ^ 2 :=
    h.mono fun _ ht => congrArg (fun x : WeightedJet s m₀ k => ‖x‖ ^ (2 : ℕ)) ht
  exact (L2NormSq.norm_sq_eq_integral u).trans (integral_congr_ae hEq)

set_option maxHeartbeats 780000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Assume `0 ≤ s`, `k ≤ l`, `∀ᵐ t ∂ν, (f t).SameTopCoeffs (timeL2Value u t).val`, and `∀ᵐ t ∂ν,
‖f t‖ ≤ ζ`. Then for almost every `t` with respect to `ν`, the norm of `(realPhaseInclusion m₀ hs
hkl).compLpL 2 ν u t` is bounded above by `ζ`. -/
private theorem ae_norm_realPhaseInclusion_le {s k l ζ : ℝ} {m₀ : ℝ≥0} {ν : Measure ℝ}
    (hs : 0 ≤ s) (hkl : k ≤ l) (u : Lp (WeightedJet.realSubmodule s m₀ l) 2 ν)
    {f : ℝ → WeightedJet 0 m₀ k}
    (hRep : ∀ᵐ t ∂ν, (f t).SameTopCoeffs (timeL2Value u t).val)
    (hf : ∀ᵐ t ∂ν, ‖f t‖ ≤ ζ) :
    ∀ᵐ t ∂ν, ‖(realPhaseInclusion m₀ hs hkl).compLpL 2 ν u t‖ ≤ ζ := by
  let I := realPhaseInclusion m₀ hs hkl
  filter_upwards [I.coeFn_compLpL u, hRep, hf] with t hI hr ht
  have heq : (I (u t)).val.SameTopCoeffs (f t) := fun n =>
    ((u t).val.toDistribution_coeff_inclusion hs hkl none n).trans (hr n).symm
  have he : (I (u t)).val = f t := WeightedJet.eq_of_moment_eq fun n φ =>
    congrArg (fun g : 𝓢'(Vel 3, ℂ) => g φ) (heq n)
  have hn₁ : ‖I.compLpL 2 ν u t‖ = ‖I (u t)‖ :=
    congrArg (fun v : WeightedJet.realSubmodule 0 m₀ k => ‖v‖) hI
  have hn₂ : ‖I (u t)‖ = ‖f t‖ := congrArg (fun v : WeightedJet 0 m₀ k => ‖v‖) he
  exact (hn₁.trans hn₂).le.trans ht

/-- `c * (x / 2)` equals `(1 / 2) * (c * x)`. -/
private theorem rescale_half (c x : ℝ) : c * (x / 2) = (1 / 2) * (c * x) := by ring

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- A contracting iteration on the prescribed solution ball yields a local solution with the given
initial jet. -/
private theorem exists_localSolution_of_contracting_ball {K : CollisionKernel 3}
    {s γ k w d e T ζ α β α₀ β₀ R : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hζ : 0 < ζ) (hα : 0 ≤ α) (hβ : 0 < β) (hR : 0 ≤ R)
    (hlk : w ≤ k) (hwl : 9 / 2 < derivativeWeight m₀ w none)
    (hw' : 9 / 2 < derivativeWeight m₀ k none) (hwk : w ≤ derivativeWeight m₀ k none)
    (hld : derivativeWeight m₀ w none ≤ d) (hde : d ≤ e)
    (he : e ≤ derivativeWeight m₀ (k + γ / 2) none) (f₀ : WeightedJet 0 m₀ k) :
    let ν := volume.restrict (Ioo 0 T)
    let X := FrozenIterationBall s γ T α₀ β₀ R hs₀.le m₀ k
    let next (f g : X) := FrozenWeakEquation K T f.f g.f f₀
    let J := lowerPhaseEnergyComponent (s := s) he
    let D := (realVelocityInclusion (s := s) le_rfl hde).compLpL 2 μ
    let I := (realVelocityInclusion (t := s) (v := d) (w := d) hs₀.le le_rfl).compLpL 2 μ
    let L := lowerRealPhasePivot hwk
    let E (f g : X) := differenceEnergy ν α β (fun t => ‖L (f.f t - g.f t)‖)
      (fun t => ‖I (D (J (f.F t - g.F t)))‖) (fun t => ‖D (J (f.F t - g.F t))‖)
    (∀ f : X, ∃ g : X, next f g) →
    (∀ f g h : X, next f g → next g h → E g h ≤ E f g / 2) →
    (∀ g : X, (∀ᵐ t ∂ν, ‖g.f t‖ ≤ ζ) ∧ (∫ t, ‖g.F t‖ ^ 2 ∂ν) ≤ ζ ^ 2 / 2) →
    ∃ f : ℝ → WeightedJet 0 m₀ k, IsLocalSolution K s γ T ζ f₀ f := by
  intro ν X next J D I L E hNext hStep hsmall
  obtain ⟨z⟩ : Nonempty X := FrozenIterationBall.nonempty hs₀.le hR
  let U (f : X) (t : ℝ) := D (J (f.F t))
  let hU (f : X) : MemLp (U f) 2 ν := (D.comp J).comp_memLp' f.dissipation
  let Z (f : X) := (hU f).toLp (U f)
  have hDist (f g : X) : dist (Z f) (Z g) ^ 2 ≤ (2 / β) * E f g := by
    let v (t : ℝ) := D (J (f.F t - g.F t))
    have hv : MemLp v 2 ν := (D.comp J).comp_memLp' (f.dissipation.sub g.dissipation)
    have hvEq : U f - U g =ᵐ[ν] v := ae_of_all _ fun t =>
      ((D.comp J).map_sub (f.F t) (g.F t)).symm
    have hEq : Z f - Z g = hv.toLp v := by
      exact (MemLp.toLp_sub (hU f) (hU g)).symm.trans
        (MemLp.toLp_congr ((hU f).sub (hU g)) hv hvEq)
    have hd : dist (Z f) (Z g) = ‖hv.toLp v‖ :=
      (dist_eq_norm (Z f) (Z g)).trans (congrArg norm hEq)
    exact (congrArg (· ^ (2 : ℕ)) hd).le.trans
      (norm_toLp_sq_le_differenceEnergy hα hβ (p := fun t => ‖L (f.f t - g.f t)‖)
        (I.comp_memLp' hv).norm hv)
  obtain ⟨q, y, _, _, hNextEq, hconv⟩ := FixedPoint.exists_iterates_tendsto_of_contraction
    (A := (univ : Set X)) (f₀ := z) (mem_univ z) next Z (fun f g => (2 / β) * E f g)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
    (fun f _ => by obtain ⟨g, heq⟩ := hNext f; exact ⟨g, mem_univ _, heq⟩)
    (fun f _ g _ => hDist f g)
    (fun f _ g _ h _ hfg hgh =>
      (mul_le_mul_of_nonneg_left (hStep f g h hfg hgh)
        (div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hβ.le)).trans_eq (rescale_half (2 / β) (E f g)))
  have hVR n := exists_real_timeL2 (q n).dissipation ((q n).real.mono fun _ h => h.2)
  choose v hv using hVR
  let H₀ := ((D.comp J).comp (Submodule.subtypeL (WeightedJet.realSubmodule s m₀ (k + γ / 2))))
  have hV (n : ℕ) : H₀.compLpL 2 ν (v n) = Z (q n) := by
    apply Lp.ext
    filter_upwards [H₀.coeFn_compLpL (v n), hv n, (hU (q n)).coeFn_toLp] with t h₁ h₂ h₃
    exact h₁.trans ((congrArg (fun x => D (J x)) h₂).trans h₃.symm)
  have hTend : Tendsto (fun n => H₀.compLpL 2 ν (v n)) atTop (𝓝 y) := by
    simpa only [hV] using hconv
  have hlg : w ≤ k + γ / 2 := hlk.trans (by linarith)
  have hCauchy :=
    cauchySeq_topComponent_of_lower hs₀.le hlg hde he hld v hTend.cauchySeq
  let M := Real.sqrt (ζ ^ 2 / 2)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hM_sq : M ^ 2 = ζ ^ 2 / 2 := Real.sq_sqrt (by positivity)
  have hMζ : M ^ 2 < ζ ^ 2 := hM_sq.trans_lt (by nlinarith only [sq_pos_of_pos hζ])
  have hvM (n : ℕ) : ‖v n‖ ≤ M := by
    apply le_of_sq_le_sq _ hM
    exact (real_timeL2_norm_sq (v n) (hv n)).le.trans ((hsmall (q n)).2.trans_eq hM_sq.symm)
  have hRep (n : ℕ) : ∀ᵐ t ∂ν, ((q n).f t).SameTopCoeffs (timeL2Value (v n) t).val := by
    filter_upwards [(q n).same, hv n] with t hs hv'
    exact hv'.symm ▸ hs
  have hγ' : k ≤ k + γ / 2 := by linarith
  have hvζ (n : ℕ) := ae_norm_realPhaseInclusion_le hs₀.le hγ' (v n) (hRep n) (hsmall (q n)).1
  exact exists_localSolution_of_frozen_cauchy hK hfwd hk hkin hs₀.le hs hγ hγ₁ hwl hw'
    hlk hM hMζ f₀ (fun n => (q n).f) v hNextEq hRep (fun n => (q n).nonnegative) hvM hvζ hCauchy

set_option maxHeartbeats 3400000 in
set_option synthInstance.maxHeartbeats 190000 in
set_option backward.isDefEq.respectTransparency false in
/-- The local time, smallness threshold and solution bound in AMSY Theorem 1.1
can all be chosen before the initial perturbation. -/
theorem localWellPosedness_uniformWithMargin
    {K : CollisionKernel 3} {s γ a c C : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hm₀ : max (4 * s) 1 < (m₀ : ℝ)) :
    UniformLocalWellPosednessWithMargin K s γ m₀ := by
  have hm₁ := (le_max_right (4 * s) 1).trans_lt hm₀
  have hm₂ := (le_max_left (4 * s) 1).trans_lt hm₀
  refine ⟨64 + 5 * (m₀ : ℝ), fun k hk₀ ρ hρ => ?_⟩
  let w := k - 4 * (m₀ : ℝ)
  let d := w + γ / 2
  let e := d + 2 * s
  have hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w := by
    rw [add_max]
    apply max_lt
    · dsimp [w]; linarith
    · dsimp [w]; linarith
  have hw₀ : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ) :=
    hw.trans_le (by dsimp [w]; linarith)
  have hw₂ : 24 ≤ w - (3 + γ) / 2 := by dsimp [w]; linarith
  have hw₃ : 24 ≤ k - 2 * (m₀ : ℝ) - (3 + γ) / 2 := by dsimp [w] at hw₂; linarith
  have hwk : w ≤ derivativeWeight m₀ k none := by
    simp only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero, w]
    linarith
  have htr (i : Fin 3) : w + 1 ≤ derivativeWeight m₀ k a[i] := by
    simp only [derivativeWeight, SpatialDerivative.order, Nat.cast_one, mul_one, w]
    linarith
  have hbg : d ≤ k - 2 * (m₀ : ℝ) := by dsimp [d, w]; linarith
  have he : e ≤ k + γ / 2 - 2 * (m₀ : ℝ) := by dsimp [e, d, w]; linarith
  have htop := commonWeight_le m₀ (k + γ / 2) none
  have hde : d ≤ e := by dsimp [e]; linarith
  obtain ⟨Q⟩ := exists_continuous_collision_coercive_weightedL2 hK hfwd hk hkin hs₀ hs
    hγ hγ₁ ha hc hC hang hw
  let J := lowerPhaseEnergyComponent (s := s) (he.trans htop)
  let D := (realVelocityInclusion (s := s) le_rfl hde).compLpL 2 μ
  let I := (realVelocityInclusion (t := s) (v := d) (w := d) hs₀.le le_rfl).compLpL 2 μ
  let L := lowerRealPhasePivot hwk
  let α := Q.α / 2
  let β := Q.β
  have hα : 0 < α := div_pos Q.velocity_pos (by norm_num)
  have hβ : 0 < β := Q.fractional_pos
  have hContr := exists_frozen_difference_contraction hK hfwd hk hkin hs₀ hs hγ hγ₁
    hw hw₂ hwk htr hbg he Q
  try dsimp only at hContr
  obtain ⟨δ, hδ, R₀, hR₀, T₀, hT₀, hcontract⟩ := hContr
  let ζ := min δ (min (Real.sqrt R₀) (ρ / 2))
  have hζ : 0 < ζ := lt_min hδ (lt_min (Real.sqrt_pos.2 hR₀) (half_pos hρ))
  have hζδ : ζ ≤ δ := min_le_left _ _
  have hζρ : ζ < ρ := ((min_le_right δ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self hρ)
  have hζR : ζ ^ 2 ≤ R₀ :=
    (pow_le_pow_left₀ hζ.le ((min_le_right δ _).trans (min_le_left _ _)) 2).trans_eq
      (Real.sq_sqrt hR₀.le)
  let r := ζ / 2
  have hr : 0 < r := half_pos hζ
  have hrζ : r ≤ ζ := (half_lt_self hζ).le
  have hBall := exists_frozen_iteration_ball hK hfwd hk hkin hs₀ hs hγ hγ₁ ha hc hC hang
    hm₁ hm₂ (show 5 * (m₀ : ℝ) ≤ k by linarith) hw₀ hw₃ hw hwk htr hbg (he.trans htop)
    Q hr hR₀ hT₀
  obtain ⟨α₀, hα₀, β₀, hβ₀, R, hR, T, hT, hsmall, δ₀, hδ₀, hNext⟩ := hBall
  refine ⟨δ₀, hδ₀, T, hT.1, ζ, ⟨hζ, hζρ⟩, ?_⟩
  intro f₀ hf₀ hp₀ hnorm
  let ν := volume.restrict (Ioo 0 T)
  let X := FrozenIterationBall s γ T α₀ β₀ R hs₀.le m₀ k
  let next (f g : X) := FrozenWeakEquation K T f.f g.f f₀
  let E (f g : X) := differenceEnergy ν α β (fun t => ‖L (f.f t - g.f t)‖)
    (fun t => ‖I (D (J (f.F t - g.F t)))‖) (fun t => ‖D (J (f.F t - g.F t))‖)
  have hReal (f : X) : ∀ᵐ t ∂ν,
      (f.f t).IsReal ∧ (f.F t).IsReal ∧ (f.f t).SameTopCoeffs (f.F t) :=
    f.real.mp (f.same.mono fun _ hh hr => ⟨hr.1, hr.2, hh⟩)
  have hδX (f : X) : ∀ᵐ t ∂ν, ‖f.f t‖ ≤ δ :=
    (hsmall f).1.mono fun _ ht => ht.trans (hrζ.trans hζδ)
  have hStep : ∀ f g h : X, next f g → next g h → E g h ≤ E f g / 2 := by
    intro f g h hf hg
    exact hcontract hT f₀ hf₀ f.f g.f g.f h.f f.F g.F g.F h.F hf hg
      f.bounded g.bounded g.bounded h.bounded
      f.dissipation g.dissipation g.dissipation h.dissipation
      ((hReal f).and (f.nonnegative.and (hδX f)) |>.mono fun _ ht =>
        ⟨ht.1.1, ht.1.2.1, ht.1.2.2, ht.2.1, ht.2.2⟩)
      (hReal g) (hReal g)
      (((hReal h).and (hδX h)).mono fun _ ht => ⟨ht.1.1, ht.1.2.1, ht.1.2.2, ht.2⟩)
      ((hsmall h).2.trans ((div_le_self (sq_nonneg r) (by norm_num)).trans
        ((pow_le_pow_left₀ hr.le hrζ 2).trans hζR)))
  have hwl : 9 / 2 < derivativeWeight m₀ w none := by
    simp only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero]
    linarith only [hw, hγ, le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hld : derivativeWeight m₀ w none ≤ d := by
    simp only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero, d]
    linarith
  have hlk : w ≤ k := by dsimp [w]; linarith
  have hw' : 9 / 2 < derivativeWeight m₀ k none := by
    simpa only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero]
      using hwl.trans_le (show derivativeWeight m₀ w none ≤ k by
        simpa only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero]
          using hlk)
  obtain ⟨f, hf⟩ := exists_localSolution_of_contracting_ball hK hfwd hk hkin hs₀ hs hγ hγ₁
    hr hα.le hβ hR.1.le hlk hwl hw' hwk hld hde (he.trans htop) f₀
    (hNext f₀ hf₀ hp₀ hnorm) hStep hsmall
  refine ⟨f, hf, fun U hU g hg => ?_⟩
  have hfU := (hf.restrict hU.2).increase_radius hr.le hrζ
  obtain ⟨hfn, F, hF, hfF, hFD⟩ := local_solution_bounds hζ.le hfU
  obtain ⟨hgn, G, hG, hgG, _⟩ := local_solution_bounds hζ.le hg
  have hfEq := frozen_fixed_point_of_isWeakSolution hK hfwd hk hkin hs₀.le hs hγ hγ₁ hw' hfU.weak
  have hgEq := frozen_fixed_point_of_isWeakSolution hK hfwd hk hkin hs₀.le hs hγ hγ₁ hw' hg.weak
  have hEq := hcontract ⟨hU.1, hU.2.trans hT.2⟩ f₀ hf₀ g f g f G F G F hgEq hfEq
    hg.weak.1 hfU.weak.1 hg.weak.1 hfU.weak.1 hG hF hG hF
    ((hgG.and (hg.nonnegative.and (hgn.mono fun _ hj => hj.trans hζδ))).mono
      fun _ hh => ⟨hh.1.1, hh.1.2.1, hh.1.2.2, hh.2.1, hh.2.2⟩)
    hfF hgG ((hfF.and (hfn.mono fun _ hj => hj.trans hζδ)).mono
      fun _ hh => ⟨hh.1.1, hh.1.2.1, hh.1.2.2, hh.2⟩)
    (hFD.le.trans hζR)
  exact local_eq_of_differenceEnergy_self hα.le hβ.le hwk hg.weak.1 hfU.weak.1
    (hg.weak.2.1.and hfU.weak.2.1) hEq

set_option synthInstance.maxHeartbeats 150000 in
/-- The uniform local theorem with its original radius and uniqueness statement. -/
theorem localWellPosedness_uniform {K : CollisionKernel 3} {s γ a c C : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hm₀ : max (4 * s) 1 < (m₀ : ℝ)) : UniformLocalWellPosedness K s γ m₀ := by
  obtain ⟨k₀, h⟩ :=
    localWellPosedness_uniformWithMargin hK hfwd hk hkin hs₀ hs hγ hγ₁ ha hc hC hang hm₀
  refine ⟨k₀, fun k hk₀ => ?_⟩
  obtain ⟨δ₀, hδ₀, T, hT, δ, hδ, hLoc⟩ := h k hk₀ 1 zero_lt_one
  refine ⟨δ₀, hδ₀, T, hT, δ, hδ.1, fun f₀ hr hp hn => ?_⟩
  obtain ⟨f, hf, hUnique⟩ := hLoc f₀ hr hp hn
  exact ⟨f, hf.increase_radius (half_pos hδ.1).le (half_lt_self hδ.1).le,
    hUnique T ⟨hT, le_rfl⟩⟩

set_option maxHeartbeats 750000 in
/-- AMSY Theorem 1.1. The small real perturbation of the Maxwellian has
a local weak solution in the stated weighted class, with nonnegative
full density and uniqueness in the same class. -/
theorem localWellPosedness {K : CollisionKernel 3} {s γ a c C : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hm₀ : max (4 * s) 1 < (m₀ : ℝ)) : LocalWellPosedness K s γ m₀ := by
  obtain ⟨k₀, h⟩ :=
    localWellPosedness_uniform hK hfwd hk hkin hs₀ hs hγ hγ₁ ha hc hC hang hm₀
  refine ⟨k₀, fun k hk₀ => ?_⟩
  obtain ⟨δ₀, hδ₀, T, hT, δ₁, hδ₁, hLocal⟩ := h k hk₀
  exact ⟨δ₀, hδ₀, fun f₀ hReal hPos hSize => ⟨T, hT, δ₁, hδ₁, hLocal f₀ hReal hPos hSize⟩⟩

end KineticTheory.Boltzmann.AMSY
