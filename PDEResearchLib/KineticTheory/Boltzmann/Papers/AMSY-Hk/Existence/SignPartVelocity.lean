import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedSobolev
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Real

/-! # Velocity realizations of the signed parts in (7.15) -/

open Filter MeasureTheory PDEResLib Set TemperedDistribution
open scoped NNReal ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The real Euclidean space of dimension `3`. -/
local notation "V" => EuclideanSpace ℝ (Fin 3)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V

/-- A real function satisfying the fractional-difference hypotheses represents a complex Sobolev
distribution of order `s` at exponent two. -/
private theorem memSobolev_of_fracDiff {s : ℝ} (hs₀ : 0 < s) (_hs : s < 1)
    {f : V → ℝ} (hf : MemLp f 2 volume) (hF : fracDiffENorm volume univ 2 s f ≠ ⊤) :
    let h := hf.ofReal (K := ℂ)
    MemSobolev s 2 (h.toLp _ : 𝓢'(V, ℂ)) := by
  intro h
  have he : fracDiffENorm volume univ 2 s (fun v => (f v : ℂ)) =
      fracDiffENorm volume univ 2 s f :=
    fracDiffENorm_congr_norm fun x y => by rw [← Complex.ofReal_sub, Complex.norm_real]
  have hE : fracDiffENorm volume univ 2 s f ^ 2 =
      fracFourierConst (Module.finrank ℝ V) s *
        homogeneousSobolevENorm s (h.toLp _ : 𝓢'(V, ℂ)) ^ 2 :=
    (congrArg (· ^ (2 : ℕ)) he.symm).trans (fracDiffENorm_two_sq_eq h s)
  let C := fracFourierConst (Module.finrank ℝ V) s
  have hC : C ≠ 0 := (fracFourierConst_pos (by rw [finrank_euclideanSpace_fin]; decide) s).ne'
  have hsmall : homogeneousSobolevENorm s (h.toLp _ : 𝓢'(V, ℂ)) < ⊤ := by
    by_contra! hn
    have htop : homogeneousSobolevENorm s (h.toLp _ : 𝓢'(V, ℂ)) = ⊤ := le_top.antisymm hn
    rw [htop, ENNReal.top_pow (by norm_num : (2 : ℕ) ≠ 0), ENNReal.mul_top hC] at hE
    exact ENNReal.pow_ne_top hF hE
  refine (memSobolev_two_iff_homogeneousSobolevENorm hs₀.le).mpr ⟨?_, hsmall⟩
  rw [homogeneousSobolevENorm_zero_lp]
  exact enorm_lt_top

set_option synthInstance.maxHeartbeats 100000 in
/-- A real velocity function with finite weighted fractional profiles
has a real weighted Bessel representative. -/
theorem exists_real_weightedBessel_of_fracDiff {s w : ℝ} (hs₀ : 0 < s) (hs : s < 1)
    {F : V → ℝ} (h₂ : MemLp (fun v => bracket v ^ w * F v) 2 volume)
    (hF : fracDiffENorm volume univ 2 s (fun v => bracket v ^ w * F v) ≠ ⊤) :
    ∃ z : Hᵣ s w, (BesselPotentialSpace.toL2 ℂ hs₀.le z.val.toBessel : V → ℂ) =ᵐ[volume]
      fun v => (bracket v ^ w * F v : ℝ) := by
  let h := h₂.ofReal (K := ℂ)
  let u : H s w 2 :=
    WeightedBesselPotentialSpace.ofBessel
      (BesselPotentialSpace.ofMemSobolev (memSobolev_of_fracDiff hs₀ hs h₂ hF))
  have hu : (BesselPotentialSpace.toL2 ℂ hs₀.le u.toBessel : V → ℂ) =ᵐ[volume]
      fun v => (bracket v ^ w * F v : ℝ) := by
    change (BesselPotentialSpace.toL2 ℂ hs₀.le
      (WeightedBesselPotentialSpace.toBessel (WeightedBesselPotentialSpace.ofBessel
        (BesselPotentialSpace.ofMemSobolev (memSobolev_of_fracDiff hs₀ hs h₂ hF)))) :
        V → ℂ) =ᵐ[volume] _
    rw [WeightedBesselPotentialSpace.toBessel_ofBessel, BesselPotentialSpace.toL2_ofMemSobolev]
    exact h.coeFn_toLp
  have hRealLp : (h.toLp _ : 𝓢'(V, ℂ)).IsReal := by
    rw [TemperedDistribution.isReal_lp_iff]
    filter_upwards [h.coeFn_toLp] with v hv
    rw [hv]
    rfl
  refine ⟨⟨u, ?_⟩, hu⟩
  change u.toDistribution.IsReal
  unfold u
  rw [WeightedBesselPotentialSpace.toDistribution_ofBessel,
    BesselPotentialSpace.toDistribution_ofMemSobolev]
  intro φ
  simp only [TemperedDistribution.smulLeftCLM_apply_apply]
  rw [← hRealLp (SchwartzMap.smulLeftCLM ℂ (bracketWeight (-w)) φ)]
  congr 1
  ext x
  simp only [SchwartzMap.conjCLM_apply, SchwartzMap.smulLeftCLM_apply_apply
    (hasTemperateGrowth_bracketWeight (-w)), bracketWeight, smul_eq_mul, map_mul,
    Complex.conj_ofReal]

/-- If `0 ≤ s` and `f` belongs to $L^2$ with respect to `volume`, then the $L^2$ seminorm of `f`
for `volume` is bounded above by the extended norm of `u` and `fracDiffENorm volume univ 2 s f ^
2` is bounded above by `fracFourierConst (Module.finrank ℝ V) s * ‖u‖ₑ ^ 2`. -/
theorem norm_sq_real_velocity_profiles_le {s w : ℝ} (hs : 0 ≤ s)
    (u : H s w 2) {f : V → ℝ} (hf : MemLp f 2 volume)
    (hr : (BesselPotentialSpace.toL2 ℂ hs u.toBessel : V → ℂ) =ᵐ[volume]
      fun v => (f v : ℂ)) :
    eLpNorm f 2 volume ≤ ‖u‖ₑ ∧
      fracDiffENorm volume univ 2 s f ^ 2 ≤
        fracFourierConst (Module.finrank ℝ V) s * ‖u‖ₑ ^ 2 := by
  let h := hf.ofReal (K := ℂ)
  have hL : h.toLp _ = BesselPotentialSpace.toL2 ℂ hs u.toBessel :=
    Lp.ext (h.coeFn_toLp.trans hr.symm)
  have hDist : (h.toLp _ : 𝓢'(V, ℂ)) = u.toBessel.toDistribution := by
    rw [hL, BesselPotentialSpace.coe_toL2]
  have h₀ := u.toBessel.homogeneousSobolevENorm_le_enorm le_rfl hs
  have h₁ := u.toBessel.homogeneousSobolevENorm_le_enorm hs le_rfl
  have hFrac : fracDiffENorm volume univ 2 s f ^ 2 =
      fracFourierConst (Module.finrank ℝ V) s *
        homogeneousSobolevENorm s (h.toLp _ : 𝓢'(V, ℂ)) ^ 2 := by
    have he : fracDiffENorm volume univ 2 s (fun v => (f v : ℂ)) =
        fracDiffENorm volume univ 2 s f :=
      fracDiffENorm_congr_norm fun x y => by rw [← Complex.ofReal_sub, Complex.norm_real]
    exact (congrArg (· ^ (2 : ℕ)) he.symm).trans (fracDiffENorm_two_sq_eq h s)
  refine ⟨?_, ?_⟩
  · have hnorm : ‖h.toLp _‖ₑ = eLpNorm f 2 volume := by
      rw [Lp.enorm_def, eLpNorm_congr_ae h.coeFn_toLp]
      exact eLpNorm_congr_norm_ae (ae_of_all _ fun _ => Complex.norm_real _)
    rw [← WeightedBesselPotentialSpace.enorm_def, ← hDist, homogeneousSobolevENorm_zero_lp,
      hnorm] at h₀
    exact h₀
  · rw [hFrac, hDist, ← WeightedBesselPotentialSpace.enorm_def] at *
    exact mul_le_mul_right (pow_le_pow_left' h₁ _) _

/-- If `0 ≤ s`, then `(BesselPotentialSpace.toL2 ℂ hs (u - v).toBessel : V → ℂ)` agrees with the
map `fun x => ((f - g) x : ℂ)` almost everywhere with respect to `volume`. -/
private theorem realVelocityProfile_sub {s w : ℝ} (hs : 0 ≤ s)
    (u v : H s w 2) {f g : V → ℝ}
    (hu : (BesselPotentialSpace.toL2 ℂ hs u.toBessel : V → ℂ) =ᵐ[volume]
      fun x => (f x : ℂ))
    (hv : (BesselPotentialSpace.toL2 ℂ hs v.toBessel : V → ℂ) =ᵐ[volume]
      fun x => (g x : ℂ)) :
    (BesselPotentialSpace.toL2 ℂ hs (u - v).toBessel : V → ℂ) =ᵐ[volume]
      fun x => ((f - g) x : ℂ) := by
  change (BesselPotentialSpace.toL2 ℂ hs
    (WeightedBesselPotentialSpace.toBesselₗ V ℂ s w 2 (u - v)) : V → ℂ) =ᵐ[volume] _
  rw [map_sub, map_sub]
  let A (z : H s w 2) := BesselPotentialSpace.toL2 ℂ hs z.toBessel
  change ((A u - A v : Lp ℂ 2 volume) : V → ℂ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub (A u) (A v), hu, hv] with x hx hxu hxv
  rw [hx, Pi.sub_apply, show A u x = (f x : ℂ) from hxu, show A v x = (g x : ℂ) from hxv]
  exact (Complex.ofReal_sub _ _).symm

/-- Convergence in the weighted Lebesgue and fractional difference
profiles implies convergence in the corresponding Bessel space. -/
theorem tendsto_weightedBessel_of_real_velocity_profiles {s w : ℝ} (hs₀ : 0 < s) (hs : s < 1)
    (u : ℕ → H s w 2) (U : H s w 2) (f : ℕ → V → ℝ) (F : V → ℝ)
    (hf : ∀ n, MemLp (f n) 2 volume) (hF : MemLp F 2 volume)
    (hu : ∀ n, (BesselPotentialSpace.toL2 ℂ hs₀.le (u n).toBessel : V → ℂ) =ᵐ[volume]
      fun v => (f n v : ℂ))
    (hU : (BesselPotentialSpace.toL2 ℂ hs₀.le U.toBessel : V → ℂ) =ᵐ[volume]
      fun v => (F v : ℂ))
    (hL : Tendsto (fun n => eLpNorm (f n - F) 2 volume) atTop (𝓝 0))
    (hS : Tendsto (fun n => fracDiffENorm volume univ 2 s (f n - F)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 U) := by
  obtain ⟨C, hC, hcomp⟩ := weightedBessel_norm_sq_le_fracDiff (b := w) hs₀ hs
  let d (n : ℕ) := C * ((eLpNorm (f n - F) 2 volume).toReal ^ 2 +
    (fracDiffENorm volume univ 2 s (f n - F)).toReal ^ 2)
  have hdt : Tendsto d atTop (𝓝 0) := by
    have h₁ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL
    have h₂ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hS
    simpa only [d, Function.comp_def, ENNReal.toReal_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_add, mul_zero] using ((h₁.pow 2).add (h₂.pow 2)).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (by simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp hdt))
  have hrep := realVelocityProfile_sub hs₀.le (u n) U (hu n) hU
  have hn := (hcomp ((hf n).sub hF) (u n - U) hrep).2
  exact (Real.le_sqrt (norm_nonneg _) (by unfold d; positivity)).mpr hn

/-- Convergence in the Bessel space gives convergence of both profiles
used in the simultaneous smooth sign approximation. -/
theorem tendsto_real_velocity_profiles_of_weightedBessel {s w : ℝ} (hs₀ : 0 < s) (hs : s < 1)
    (u : ℕ → H s w 2) (U : H s w 2) (f : ℕ → V → ℝ) (F : V → ℝ)
    (hf : ∀ n, MemLp (f n) 2 volume) (hF : MemLp F 2 volume)
    (hu : ∀ n, (BesselPotentialSpace.toL2 ℂ hs₀.le (u n).toBessel : V → ℂ) =ᵐ[volume]
      fun v => (f n v : ℂ))
    (hU : (BesselPotentialSpace.toL2 ℂ hs₀.le U.toBessel : V → ℂ) =ᵐ[volume]
      fun v => (F v : ℂ)) (ht : Tendsto u atTop (𝓝 U)) :
    Tendsto (fun n => eLpNorm (f n - F) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => fracDiffENorm volume univ 2 s (f n - F)) atTop (𝓝 0) := by
  let C := fracFourierConst (Module.finrank ℝ V) s
  have hCt : C ≠ ⊤ := fracFourierConst_ne_top _ hs₀ hs
  have hnorm : Tendsto (fun n => ‖u n - U‖ₑ) atTop (𝓝 0) := by
    simpa only [ofReal_norm, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.mp ht)
  have hb (n : ℕ) := norm_sq_real_velocity_profiles_le hs₀.le (u n - U)
    ((hf n).sub hF) (realVelocityProfile_sub hs₀.le (u n) U (hu n) hU)
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm
    (fun _ => bot_le) (fun n => (hb n).1), ?_⟩
  refine ENNReal.tendsto_zero_of_tendsto_rpow (show (0 : ℝ) < 2 by norm_num) ?_
  have hpow : Tendsto (fun n => ‖u n - U‖ₑ ^ 2) atTop (𝓝 0) := by
    simpa only [pow_two, zero_mul] using ENNReal.Tendsto.mul hnorm
      (Or.inr ENNReal.zero_ne_top) hnorm (Or.inr ENNReal.zero_ne_top)
  have hsq : Tendsto (fun n => C * ‖u n - U‖ₑ ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := C) hpow (Or.inr hCt)
  simp only [ENNReal.rpow_ofNat]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq
    (fun _ => bot_le) (fun n => (hb n).2)

end KineticTheory.Boltzmann.AMSY
