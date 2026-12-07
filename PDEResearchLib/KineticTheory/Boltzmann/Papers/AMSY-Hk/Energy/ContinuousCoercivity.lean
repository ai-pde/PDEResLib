import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.VelocityRepresentative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedRegular
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.AppendixB
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorEnergy
import PDEResearchLib.Toolkit.MeasureTheory.L2ProductConvergence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollisionExtension

/-! # The diagonal estimate on the continuous collision form -/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "J" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume`. -/
local notation "N[" w "," p "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume
/-- The weighted Lebesgue seminorm `ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f
v) p volume)`. -/
local notation "n[" w "," p "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume)

/-- At order zero the real Schwartz embedding has the weighted Lebesgue norm. -/
theorem norm_ofRealSchwartz_zero (w : ℝ) (f : S) : ‖(J 0 w f : Hᵣ 0 w)‖ = n[w,2,f] := by
  rw [WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ, ← toReal_enorm,
    WeightedBesselPotentialSpace.enorm_def, WeightedBesselPotentialSpace.toBessel_ofSchwartz,
    BesselPotentialSpace.enorm_ofSchwartz_zero]
  congr 1
  apply eLpNorm_congr_norm_ae
  refine ae_of_all _ fun v => ?_
  rw [smulLeftCLM_bracketWeight_apply]
  simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, norm_smul, Complex.norm_real,
    norm_mul]

/-- Moving a real Schwartz multiplier into the weight preserves the Bessel norm. -/
theorem norm_weightedSchwartz_shift (s k w : ℝ) (f : S) :
    ‖(WeightedBesselPotentialSpace.ofSchwartz (cS (weightedSchwartzCLM k f)) : H s w 2)‖ =
      ‖J s (k + w) f‖ := by
  rw [WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ, ← toReal_enorm, ← toReal_enorm,
    WeightedBesselPotentialSpace.enorm_def, WeightedBesselPotentialSpace.enorm_def,
    WeightedBesselPotentialSpace.toBessel_ofSchwartz,
    WeightedBesselPotentialSpace.toBessel_ofSchwartz]
  congr 3
  ext v
  rw [smulLeftCLM_bracketWeight_apply, smulLeftCLM_bracketWeight_apply]
  simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, weightedSchwartzCLM_apply,
    Complex.real_smul, ← Complex.ofReal_mul, ← mul_assoc, ← Real.rpow_add (bracket_pos v),
    add_comm w k]

/-- If `s ≤ t` and `w ≤ v`, then `spatialCollisionWeakInclusion hst hwv (J t v f : H t v 2)`
equals `(J s w f : H s w 2)`. -/
private theorem core_inclusion {s t w v : ℝ} (hst : s ≤ t) (hwv : w ≤ v) (f : S) :
    spatialCollisionWeakInclusion hst hwv (J t v f : H t v 2) = (J s w f : H s w 2) := by
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [toDistribution_spatialCollisionWeakInclusion]
  exact (WeightedBesselPotentialSpace.toDistribution_ofSchwartz (m := t) (ℓ := v) (cS f)).trans
    (WeightedBesselPotentialSpace.toDistribution_ofSchwartz (m := s) (ℓ := w) (cS f)).symm

/-- If `5 / 2 + γ < k`, then there exists `L : ℝ` such that `L` is nonnegative and for every `f :
S`, `n[γ,1,f]` is bounded above by `L * n[k,2,f]` and `n[1 + γ,1,f]` is bounded above by `L *
n[k,2,f]`. -/
private theorem exists_core_moment_bound {γ k : ℝ} (hk : 5 / 2 + γ < k) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f : S, n[γ,1,f] ≤ L * n[k,2,f] ∧
      n[1 + γ,1,f] ≤ L * n[k,2,f] := by
  obtain ⟨A, hA, ha⟩ := exists_eLpNorm_weighted_one_le_two (p := γ) (k := k) (by linarith)
  obtain ⟨B, hB, hb⟩ := exists_eLpNorm_weighted_one_le_two (p := 1 + γ) (k := k) (by linarith)
  refine ⟨max A.toReal B.toReal, ENNReal.toReal_nonneg.trans (le_max_left _ _), fun f => ?_⟩
  have hf := weightedSchwartz_eLpNorm_ne_top k 2 f
  have h₁ := ENNReal.toReal_mono (ENNReal.mul_ne_top hA hf) (ha f.continuous.measurable)
  have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top hB hf) (hb f.continuous.measurable)
  rw [ENNReal.toReal_mul] at h₁ h₂
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg),
    h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)⟩

/-- Assume `0 < ε`, `∀ v, 0 ≤ F v`, and the map `fun v => bracket v ^ w * F v` belongs to $L^2$
with respect to `volume`. Then there exists `G : S` such that `(∀ v, 0 ≤ G v)` and the norm of
`(WeightedBesselPotentialSpace.ofSchwartz (cS G) : H 0 w 2) - H₀` is strictly less than `ε` and
`n[w,2,fun v => G v - F v]` is strictly less than `ε`. -/
theorem exists_nonneg_schwartz_order_zero_sub_lt {w ε : ℝ} (hε : 0 < ε)
    {F : V → ℝ} (hF : ∀ v, 0 ≤ F v) (h₂ : MemLp (fun v => bracket v ^ w * F v) 2 volume)
    (H₀ : H 0 w 2)
    (hrep : (BesselPotentialSpace.besselLp H₀.toBessel : V → ℂ) =ᵐ[volume]
      (fun v => (bracket v ^ w * F v : ℝ))) :
    ∃ G : S, (∀ v, 0 ≤ G v) ∧
      ‖(WeightedBesselPotentialSpace.ofSchwartz (cS G) : H 0 w 2) - H₀‖ < ε ∧
      n[w,2,fun v => G v - F v] < ε := by
  obtain ⟨G, hG, hL⟩ := exists_nonneg_schwartz_weighted_two_sub_lt (ENNReal.ofReal_pos.mpr hε) hF h₂
  have hL' := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hL
  rw [ENNReal.toReal_ofReal hε.le] at hL'
  let U := (WeightedBesselPotentialSpace.ofSchwartz (cS G) : H 0 w 2)
  let Z := cS (weightedSchwartzCLM w G)
  have hU : BesselPotentialSpace.besselLp U.toBessel = Z.toLp 2 := by
    have hZ : SchwartzMap.smulLeftCLM ℂ (bracketWeight w) (cS G) = Z := by
      ext v
      rw [smulLeftCLM_bracketWeight_apply]
      simp [Z, weightedSchwartzCLM_apply, Complex.real_smul]
    calc
      _ = BesselPotentialSpace.toL2 ℂ (show (0 : ℝ) ≤ 0 from le_rfl) U.toBessel := by
        rw [BesselPotentialSpace.toL2_apply, BesselPotentialSpace.inclusion_refl]
      _ = _ := by
        rw [WeightedBesselPotentialSpace.toBessel_ofSchwartz, hZ,
          BesselPotentialSpace.toL2_ofSchwartz]
  let L := (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ 0 w 2).trans
    (BesselPotentialSpace.besselLpₗᵢ V ℂ 0 2)
  have hU' : L U = Z.toLp 2 := hU
  have hEq : (⇑(L (U - H₀))) =ᵐ[volume]
      (fun v => Complex.ofReal (bracket v ^ w * (G v - F v))) := by
    rw [map_sub, hU']
    filter_upwards [Lp.coeFn_sub (Z.toLp 2) (L H₀), Z.coeFn_toLp 2, hrep] with v hv hz hf
    change L H₀ v = _ at hf
    rw [hv, Pi.sub_apply, hz, hf]
    simp [Z, weightedSchwartzCLM_apply, mul_sub]
  refine ⟨G, hG, ?_, hL'⟩
  rw [← L.norm_map, Lp.norm_def, eLpNorm_congr_ae hEq]
  have hn : eLpNorm (fun v => ((bracket v ^ w * (G v - F v) : ℝ) : ℂ)) 2 volume =
      eLpNorm (fun v => bracket v ^ w * (G v - F v)) 2 volume := by
    rw [← eLpNorm_norm, ← eLpNorm_norm (f := fun v => bracket v ^ w * (G v - F v))]
    simp only [Complex.norm_real]
  rwa [hn]

set_option maxHeartbeats 1200000 in
/-- The admissible backgrounds for the continuous diagonal estimate are
approximated by taking nonnegative Schwartz approximants to the full
density and subtracting the Maxwellian. -/
theorem mem_closure_admissible_collision_background {s p k d δ M₀ M₁ : ℝ}
    (hs₀ : 0 ≤ s) (hs : s < 1) (hp : 3 / 2 + p < d) (hk : k ≤ d)
    {F₀ : V → ℝ} (hF₀m : Measurable F₀) (hF₀ae : ∀ᵐ v ∂volume, 0 ≤ F₀ v)
    (h₂₀ : MemLp (fun v => bracket v ^ d * F₀ v) 2 volume) (g : Hᵣ s d)
    (hrep : (BesselPotentialSpace.toL2 ℂ hs₀
      ((J s d (stdMaxwellianPowerRealSchwartz 3 1 one_pos) + g : Hᵣ s d) : H s d 2).toBessel :
        V → ℂ) =ᵐ[volume] (fun v => (bracket v ^ d * F₀ v : ℝ)))
    (hsmall : n[p,1,fun v => F₀ v - stdMaxwellian 3 v] < δ)
    (h₀ : n[k,2,fun v => F₀ v - stdMaxwellian 3 v] < M₀)
    (h₁ : n[d,2,fun v => F₀ v - stdMaxwellian 3 v] < M₁) :
    g ∈ closure (J s d '' {g : S | (∀ v, 0 ≤ stdMaxwellian 3 v + g v) ∧
      n[p,1,g] ≤ δ ∧ n[k,2,g] ≤ M₀ ∧ n[d,2,g] ≤ M₁}) := by
  let F (v : V) := max 0 (F₀ v)
  have hF : Measurable F := measurable_const.max hF₀m
  have hF₀ (v : V) : 0 ≤ F v := le_max_left _ _
  have hFe : F₀ =ᵐ[volume] F := hF₀ae.mono fun _ hv => (max_eq_right hv).symm
  have h₂ := h₂₀.ae_eq (hFe.mono fun v hv => congrArg (fun x => bracket v ^ d * x) hv)
  have hrep := hrep.trans (hFe.mono fun v hv =>
    congrArg (fun x : ℝ => ((bracket v ^ d * x : ℝ) : ℂ)) hv)
  have hmom_eq (w : ℝ) (q : ℝ≥0∞) :
      n[w,q,fun v => F₀ v - stdMaxwellian 3 v] =
        n[w,q,fun v => F v - stdMaxwellian 3 v] := by
    congr 1
    exact eLpNorm_congr_ae (hFe.mono fun v hv => by simp only [hv])
  rw [hmom_eq] at hsmall h₀ h₁
  let μ := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  let u (v : V) := F v - μ v
  have hμ (v : V) : μ v = stdMaxwellian 3 v := by
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  have hu : Measurable u := hF.sub μ.continuous.measurable
  have hub : N[d,2,u] ≠ ⊤ := by
    have hm := (weightedSchwartzCLM d μ).memLp 2 volume
    have he : MemLp (fun v => bracket v ^ d * u v) 2 volume := by
      refine (h₂.sub hm).ae_eq (ae_of_all _ fun x => ?_)
      change bracket x ^ d * F x - weightedSchwartzCLM d μ x = bracket x ^ d * u x
      rw [weightedSchwartzCLM_apply, show u x = F x - μ x from rfl, mul_sub]
    exact he.eLpNorm_ne_top
  have hbk := ne_top_of_le_ne_top hub (weightedNorm_mono hk 2 u)
  obtain ⟨A, hA, hmom⟩ := exists_eLpNorm_weighted_one_le_two hp
  have hbp := ne_top_of_le_ne_top (ENNReal.mul_ne_top hA hub) (hmom hu)
  simp only [← hμ] at hsmall h₀ h₁
  apply Metric.mem_closure_iff.2
  intro ε hε
  let Δ := min (δ - n[p,1,u]) (min (M₀ - n[k,2,u]) (M₁ - n[d,2,u]))
  have hΔ : 0 < Δ := lt_min (sub_pos.mpr hsmall) (lt_min (sub_pos.mpr h₀) (sub_pos.mpr h₁))
  let η := min ε (Δ / (A.toReal + 1))
  have hη : 0 < η := lt_min hε (by positivity)
  have hApprox : ∃ G : S, (∀ v, 0 ≤ G v) ∧
      ‖(WeightedBesselPotentialSpace.ofSchwartz (cS G) : H s d 2) - (J s d μ + g : Hᵣ s d)‖ < η ∧
      n[d,2,fun v => G v - F v] < η := by
    by_cases hpos : 0 < s
    · exact exists_nonneg_schwartz_weightedBessel_sub_lt hpos hs hη hF₀ h₂
        (↑(J s d μ + g) : H s d 2) hrep
    have hzero : s = 0 := le_antisymm (le_of_not_gt hpos) hs₀
    subst s
    rw [BesselPotentialSpace.toL2_apply, BesselPotentialSpace.inclusion_refl] at hrep
    exact exists_nonneg_schwartz_order_zero_sub_lt hη hF₀ h₂ (↑(J 0 d μ + g) : H 0 d 2) hrep
  obtain ⟨G, hG, hGdist, hG₂⟩ := hApprox
  let v := G - μ
  let e (x : V) := G x - F x
  have heb : N[d,2,e] ≠ ⊤ := by
    have hm := (weightedSchwartzCLM d G).memLp 2 volume
    have he : MemLp (fun v => bracket v ^ d * e v) 2 volume := by
      refine (hm.sub h₂).ae_eq (ae_of_all _ fun x => ?_)
      change weightedSchwartzCLM d G x - bracket x ^ d * F x = bracket x ^ d * e x
      rw [weightedSchwartzCLM_apply, show e x = G x - F x from rfl, mul_sub]
    exact he.eLpNorm_ne_top
  have heM := hmom (G.continuous.measurable.sub hF)
  have hebp := ne_top_of_le_ne_top (ENNReal.mul_ne_top hA heb) heM
  have hebk := ne_top_of_le_ne_top heb (weightedNorm_mono hk 2 e)
  have het : n[d,2,e] < η := hG₂
  have hηΔ : (A.toReal + 1) * η ≤ Δ := by
    have hh : η ≤ Δ / (A.toReal + 1) := min_le_right _ _
    exact mul_comm η _ ▸ (le_div_iff₀ (by positivity)).mp hh
  have heΔ : n[d,2,e] ≤ Δ := by
    nlinarith [het.le, ENNReal.toReal_nonneg (a := A), hη.le]
  have hek : n[k,2,e] ≤ Δ :=
    (ENNReal.toReal_mono heb (weightedNorm_mono hk 2 e)).trans heΔ
  have hep : n[p,1,e] ≤ Δ := by
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hA heb) heM
    rw [ENNReal.toReal_mul] at hh
    change n[p,1,e] ≤ A.toReal * n[d,2,e] at hh
    nlinarith [mul_le_mul_of_nonneg_left het.le (ENNReal.toReal_nonneg (a := A)), hη.le]
  have hn (r : ℝ) (b : ℝ≥0∞) (hb : 1 ≤ b) (huB : N[r,b,u] ≠ ⊤)
      (heB : N[r,b,e] ≠ ⊤) : n[r,b,v] ≤ n[r,b,u] + n[r,b,e] := by
    have heq : (fun x => bracket x ^ r * v x) =
        (fun x => bracket x ^ r * u x) + (fun x => bracket x ^ r * e x) := by
      funext x
      change bracket x ^ r * (G x - μ x) =
        bracket x ^ r * (F x - μ x) + bracket x ^ r * (G x - F x)
      ring
    rw [heq, ← ENNReal.toReal_add huB heB]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨huB, heB⟩) (eLpNorm_add_le
      ((continuous_bracket_rpow r).measurable.mul hu).aestronglyMeasurable
      ((continuous_bracket_rpow r).measurable.mul
        (G.continuous.measurable.sub hF)).aestronglyMeasurable hb)
  refine ⟨J s d v, ⟨v, ⟨?_, ?_, ?_, ?_⟩, rfl⟩, ?_⟩
  · intro x
    change 0 ≤ stdMaxwellian 3 x + (G x - μ x)
    rw [← hμ]
    rw [show μ x + (G x - μ x) = G x by ring]
    exact hG x
  · linarith [hn p 1 le_rfl hbp hebp, min_le_left (δ - n[p,1,u])
      (min (M₀ - n[k,2,u]) (M₁ - n[d,2,u]))]
  · have h := min_le_left (M₀ - n[k,2,u]) (M₁ - n[d,2,u])
    linarith [hn k 2 (by norm_num) hbk hebk, (min_le_right _ _ : Δ ≤ _).trans h]
  · have h := min_le_right (M₀ - n[k,2,u]) (M₁ - n[d,2,u])
    linarith [hn d 2 (by norm_num) hub heb, (min_le_right _ _ : Δ ≤ _).trans h]
  · have heq : J s d v - g = J s d G - (J s d μ + g) := by
      rw [map_sub]
      abel
    rw [dist_comm, dist_eq_norm, heq]
    exact hGdist.trans_le (min_le_left _ _)

/-- Positivity and the strict norm bounds on the real velocity
representative certify admissibility for the continuous coercivity bound. -/
theorem mem_closure_of_velocityRepresentative {s p k d δ M₀ M₁ : ℝ}
    (hs₀ : 0 ≤ s) (hs : s < 1) (hp : 3 / 2 + p < d) (hk : k ≤ d)
    (g : Hᵣ s d) :
    let M := J s d (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    let u := WeightedBesselPotentialSpace.inclusion ℂ hs₀ (↑(M + g) : H s d 2)
    let F (v : V) := (velocityRepresentative u v).re
    (∀ᵐ v ∂volume, 0 ≤ F v) →
    n[p,1,fun v => F v - stdMaxwellian 3 v] < δ →
    n[k,2,fun v => F v - stdMaxwellian 3 v] < M₀ →
    n[d,2,fun v => F v - stdMaxwellian 3 v] < M₁ →
    g ∈ closure (J s d '' {g : S | (∀ v, 0 ≤ stdMaxwellian 3 v + g v) ∧
      n[p,1,g] ≤ δ ∧ n[k,2,g] ≤ M₀ ∧ n[d,2,g] ≤ M₁}) := by
  intro M u F hF hsmall h₀ h₁
  have hFm : Measurable F := Complex.continuous_re.measurable.comp
    (measurable_velocityRepresentative u)
  have h₂ : MemLp (fun v => bracket v ^ d * F v) 2 volume :=
    (Lp.memLp (weightedVelocityReal d u)).ae_eq (ae_weightedVelocityReal d u)
  have hR := ae_toL2_toBessel_eq_weighted_velocityRepresentative hs₀
    (↑(M + g) : H s d 2) (M + g).property
  exact mem_closure_admissible_collision_background hs₀ hs hp hk hFm hF h₂ g hR hsmall h₀ h₁

/-- The weighted Schwartz embedding has the bracket-weighted test as its almost-everywhere $L^2$
representative. -/
private theorem ae_weighted_schwartz_toL2 {s w k : ℝ} (hs : 0 ≤ s) (f : S) :
    let H₀ : H s w 2 := WeightedBesselPotentialSpace.ofSchwartz (cS (weightedSchwartzCLM k f))
    (BesselPotentialSpace.toL2 ℂ hs H₀.toBessel : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ (k + w) * f v : ℝ) : ℂ)) := by
  intro H₀
  let z := cS (weightedSchwartzCLM (k + w) f)
  have he : SchwartzMap.smulLeftCLM ℂ (bracketWeight w) (cS (weightedSchwartzCLM k f)) = z := by
    ext v
    rw [smulLeftCLM_bracketWeight_apply]
    simp only [z, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, weightedSchwartzCLM_apply,
      Complex.real_smul, ← Complex.ofReal_mul, ← mul_assoc, ← Real.rpow_add (bracket_pos v),
      add_comm w k]
  change (BesselPotentialSpace.toL2 ℂ hs
    (WeightedBesselPotentialSpace.ofSchwartz (cS (weightedSchwartzCLM k f)) : H s w 2).toBessel :
      V → ℂ) =ᵐ[volume] _
  rw [WeightedBesselPotentialSpace.toBessel_ofSchwartz, he, BesselPotentialSpace.toL2_ofSchwartz]
  have hz : (z : V → ℂ) = fun v => ((bracket v ^ (k + w) * f v : ℝ) : ℂ) := by
    funext v
    simp only [z, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
      weightedSchwartzCLM_apply]
  rw [← hz]
  exact z.coeFn_toLp 2

/-- The angular loss coefficient on the Schwartz core of (3.14). -/
theorem exists_weak_weighted_self_coercive_on_schwartz_quantitative
    {K : CollisionKernel 3} {s γ k a c C : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hw : 9 / 2 + γ / 2 + 2 * s < k) :
    ∃ δ α β D : ℝ, 0 < δ ∧ 0 < α ∧ 0 < β ∧ 0 < D ∧ α = angularCosineLoss K 2 / 16 ∧
      ∀ g f : S, (∀ v, 0 ≤ stdMaxwellian 3 v + g v) → n[3 + γ + 2 * s,1,g] ≤ δ →
        let u := weightedSchwartzCLM k f
        let H₀ : H s (γ / 2) 2 := WeightedBesselPotentialSpace.ofSchwartz (cS u)
        weakCollision K (fun v => stdMaxwellian 3 v + g v) f (weightedSchwartzCLM k u) +
            α * n[k + γ / 2,2,f] ^ 2 + β * ‖H₀‖ ^ 2 ≤
          (partnerAngularMoment K γ k).toReal * n[γ,1,f] * n[k + γ / 2,2,g] * n[k + γ / 2,2,f] +
          D * (n[k,2,f] ^ 2 + n[1 + γ,1,f] * n[k,2,g] * n[k,2,f]) := by
  obtain ⟨δ, α, β, D, hδ, hδ₁, hα, hβ, hD, hαeq, hbound⟩ :=
    exists_extendedWeightedSelfCollision_coercive_quantitative hK hs₀ hs hfwd hk hkin hγ hγ₁
      ha hc hC hang hw
  obtain ⟨_, _, δ₁, _, _, hδ₁pos, hco⟩ :=
    exists_weakCollision_add_sobolev_and_difference_le_weighted_sq hK hs₀ hs hfwd hk hkin
      hγ.le hγ₁ ha hc hC hang
  let δ₂ := min δ (min δ₁ 1)
  have hδ₂ne : δ₂ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((min_le_right _ _).trans (min_le_right _ _))
  have hδ₂pos : 0 < δ₂ := lt_min hδ (lt_min hδ₁pos zero_lt_one)
  refine ⟨δ₂.toReal, α, β, D, ENNReal.toReal_pos hδ₂pos.ne' hδ₂ne,
    hα, hβ, hD, hαeq, fun g f hF hsmall => ?_⟩
  intro u H₀
  have hsmall' : N[3 + γ + 2 * s,1,g] ≤ δ₂ :=
    (ENNReal.toReal_le_toReal (weightedSchwartz_eLpNorm_ne_top _ _ g) hδ₂ne).mp hsmall
  let μ := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  let F := μ + g
  have hμ (v : V) : μ v = stdMaxwellian 3 v := by
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  have hΦ (v : V) : F v = stdMaxwellian 3 v + g v := by
    change μ v + g v = _
    rw [hμ]
  have hF₀ (v : V) : 0 ≤ F v := hΦ v ▸ hF v
  have hdist (v : V) : F v - stdMaxwellian 3 v = g v := by rw [hΦ]; ring
  let b := max 2 (2 * s + γ)
  have hb : b ≤ 3 + γ + 2 * s := max_le (by linarith) (by linarith)
  have hδb : N[b,1,g] ≤ δ₁ :=
    ((weightedNorm_mono hb 1 g).trans hsmall').trans
      ((min_le_right _ _).trans (min_le_left _ _))
  have hb' : (∫⁻ v, ENNReal.ofReal (bracket v ^ b * |F v - stdMaxwellian 3 v|)) ≤ δ₁ := by
    simpa only [eLpNorm_one_eq_lintegral_enorm, ← ofReal_norm, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (bracket_rpow_nonneg _ _), hdist] using hδb
  have hfi : Integrable (fun v => bracket v ^ b * |F v - stdMaxwellian 3 v|) := by
    simpa only [hdist, weightedSchwartzCLM_apply, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (bracket_rpow_nonneg _ _)] using (weightedSchwartzCLM b g).integrable.norm
  obtain ⟨_, _, hFin⟩ := hco F.continuous.measurable hF₀ hfi hb' u
  have ht := hbound g.continuous.measurable f.continuous.measurable
    (hsmall'.trans (min_le_left _ _)) (weightedSchwartz_eLpNorm_ne_top _ _ g)
    (weightedSchwartz_eLpNorm_ne_top _ _ f) (ae_of_all _ hF)
    H₀ (ae_weighted_schwartz_toL2 hs₀.le f)
  rw [← funext hΦ, extendedWeightedSelfCollision_eq_weakCollision_on_schwartz
    hK hfwd hk hkin hγ hγ₁ hs₀.le hs (by linarith) F f hF₀ hFin, EReal.coe_le_coe_iff] at ht
  rw [funext hΦ] at ht
  linarith only [ht]

set_option maxHeartbeats 1800000 in
/-- The collision form yields a continuous weighted estimate with coercive diagonal terms and an
error controlled by the partner angular moment. -/
private theorem exists_continuous_collision_coercive_of_form
    {K : CollisionKernel 3} {t s γ k a c C : ℝ}
    {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k)
    (Q : Hᵣ t (k + γ / 2) →L[ℝ] Hᵣ s (k + γ / 2 + 2 * s) →L[ℝ]
      Hᵣ s (k + γ / 2) →L[ℝ] ℂ)
    (hreal : ∀ F f h : S, Q (J t (k + γ / 2) F) (J s (k + γ / 2 + 2 * s) f) (J s (k + γ / 2) h) =
      weakCollision K F f (cS (weightedSchwartzCLM k (weightedSchwartzCLM k h)))) :
    let d := k + γ / 2
    let e := d + 2 * s
    let Y : H s e 2 →L[ℂ] H 0 k 2 :=
      spatialCollisionWeakInclusion hs₀.le (by dsimp [e, d]; linarith)
    let Z : H s e 2 →L[ℂ] H 0 d 2 :=
      spatialCollisionWeakInclusion hs₀.le (by dsimp [e]; linarith)
    let D : H s e 2 →L[ℂ] H s d 2 :=
      spatialCollisionWeakInclusion le_rfl (by dsimp [e]; linarith)
    let hDreal (f : Hᵣ s e) : (D f).toDistribution.IsReal := by
      rw [toDistribution_spatialCollisionWeakInclusion]
      exact f.property
    let M := J t d (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    ∃ δ α β A L : ℝ, 0 < δ ∧ 0 < α ∧ 0 < β ∧ 0 < A ∧ 0 ≤ L ∧
      α = angularCosineLoss K 2 / 16 ∧
        ∀ {M₀ M₁ : ℝ} {g : Hᵣ t d} (f : Hᵣ s e),
          g ∈ closure (J t d '' {g : S | (∀ v, 0 ≤ stdMaxwellian 3 v + g v) ∧
            n[3 + γ + 2 * s,1,g] ≤ δ ∧ n[k,2,g] ≤ M₀ ∧ n[d,2,g] ≤ M₁}) →
          (Q (M + g : Hᵣ t d) f ⟨D f, hDreal f⟩).re + α * ‖Z f‖ ^ 2 + β * ‖D f‖ ^ 2 ≤
            (partnerAngularMoment K γ k).toReal * L * M₁ * ‖Y f‖ * ‖Z f‖ +
              A * (1 + L * M₀) * ‖Y f‖ ^ 2 := by
  intro d e Y Z D hDreal M
  have hk' : 9 / 2 + γ / 2 + 2 * s < k := by
    linarith [le_max_right (4 + γ) (3 + γ + 2 * s)]
  have hk'' : 5 / 2 + γ < k := by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  obtain ⟨δ, α, β, A, hδ, hα, hβ, hA, hαeq, hcore⟩ :=
    exists_weak_weighted_self_coercive_on_schwartz_quantitative hK hs₀ hs hfwd hk hkin hγ hγ₁
      ha hc hC hang hk'
  obtain ⟨L, hL, hmom⟩ := exists_core_moment_bound hk''
  refine ⟨δ, α, β, A, L, hδ, hα, hβ, hA, hL, hαeq, ?_⟩
  intro M₀ M₁ g f hg
  let E (g : Hᵣ t d) (f : Hᵣ s e) : ℝ :=
    (Q (M + g : Hᵣ t d) f ⟨D f, hDreal f⟩).re + α * ‖Z f‖ ^ 2 + β * ‖D f‖ ^ 2
  let R (f : Hᵣ s e) : ℝ :=
    (partnerAngularMoment K γ k).toReal * L * M₁ * ‖Y f‖ * ‖Z f‖ +
      A * (1 + L * M₀) * ‖Y f‖ ^ 2
  have hgclosed : IsClosed {g' : Hᵣ t d | E g' f ≤ R f} := by
    apply isClosed_le _ continuous_const
    unfold E
    fun_prop
  apply (closure_minimal ?_ hgclosed) hg
  rintro _ ⟨g', ⟨hpos, hsmall, hg₀, hg₁⟩, rfl⟩
  change E (J t d g') f ≤ R f
  have hfclosed : IsClosed {f' : Hᵣ s e | E (J t d g') f' ≤ R f'} := by
    apply isClosed_le
    · unfold E
      fun_prop
    · unfold R
      fun_prop
  refine (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ s e).induction_on
    f hfclosed fun f' => ?_
  change E (J t d g') (J s e f') ≤ R (J s e f')
  have hY : ‖Y (J s e f')‖ = n[k,2,f'] := by
    rw [show Y (J s e f') = (J 0 k f' : H 0 k 2) from core_inclusion _ _ _]
    exact norm_ofRealSchwartz_zero k f'
  have hZ : ‖Z (J s e f')‖ = n[d,2,f'] := by
    rw [show Z (J s e f') = (J 0 d f' : H 0 d 2) from core_inclusion _ _ _]
    exact norm_ofRealSchwartz_zero d f'
  let μ := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  let φ := weightedSchwartzCLM k (weightedSchwartzCLM k f')
  have hμ (v : V) : μ v = stdMaxwellian 3 v := by
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  have hF : ((μ + g' : S) : V → ℝ) = fun v => stdMaxwellian 3 v + g' v := by
    funext v
    change μ v + g' v = _
    rw [hμ]
  have hQ' : (Q (M + J t d g' : Hᵣ t d) (J s e f') ⟨D (J s e f'), hDreal _⟩).re =
      weakCollision K (fun v => stdMaxwellian 3 v + g' v) f' φ := by
    have hDcore : (⟨D (J s e f'), hDreal _⟩ : Hᵣ s d) = J s d f' :=
      Subtype.ext (core_inclusion _ _ _)
    rw [hDcore, show M + J t d g' = J t d (μ + g') from (map_add (J t d) μ g').symm, hreal]
    change (weakCollision K (μ + g' : S) f' (fun v => (φ v : ℂ))).re = _
    rw [weakCollision_ofReal_schwartz_test _ _ _ _ φ.differentiable, Complex.ofReal_re, hF]
  have hD : ‖D (J s e f')‖ =
      ‖(WeightedBesselPotentialSpace.ofSchwartz (cS (weightedSchwartzCLM k f')) :
        H s (γ / 2) 2)‖ := by
    rw [show D (J s e f') = (J s d f' : H s d 2) from core_inclusion _ _ _,
      norm_weightedSchwartz_shift]
    rfl
  have ht := hcore g' f' hpos hsmall
  dsimp only at ht
  unfold E R
  rw [hY, hZ, hQ', hD]
  refine ht.trans ?_
  have h₁ := mul_le_mul (hmom f').1 hg₁ ENNReal.toReal_nonneg (by positivity)
  have h₂ := mul_le_mul (hmom f').2 hg₀ ENNReal.toReal_nonneg (by positivity)
  have hp := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ n[d,2,f'] from ENNReal.toReal_nonneg)
  have hr := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ n[k,2,f'] from ENNReal.toReal_nonneg)
  calc
    _ ≤ (partnerAngularMoment K γ k).toReal * ((L * n[k,2,f'] * M₁) * n[d,2,f']) +
        A * (n[k,2,f'] ^ 2 + (L * n[k,2,f'] * M₀) * n[k,2,f']) := by
      simpa only [mul_assoc] using add_le_add
        (mul_le_mul_of_nonneg_left hp
          (ENNReal.toReal_nonneg (a := partnerAngularMoment K γ k)))
        (mul_le_mul_of_nonneg_left (add_le_add_right hr (n[k,2,f'] ^ 2)) hA.le)
    _ = _ := by ring

/-- The diagonal bound (3.14) on the continuous forms used in (7.10).
The two background norms are bounded by `M₀` and `M₁`. The admissible
backgrounds are obtained by closing the corresponding Schwartz class. -/
theorem exists_continuous_collision_coercive {K : CollisionKernel 3} {s γ k a c C : ℝ}
    {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k) :
    let d := k + γ / 2
    let e := d + 2 * s
    let Y : H s e 2 →L[ℂ] H 0 k 2 :=
      spatialCollisionWeakInclusion hs₀.le (by dsimp [e, d]; linarith)
    let Z : H s e 2 →L[ℂ] H 0 d 2 :=
      spatialCollisionWeakInclusion hs₀.le (by dsimp [e]; linarith)
    let D : H s e 2 →L[ℂ] H s d 2 :=
      spatialCollisionWeakInclusion le_rfl (by dsimp [e]; linarith)
    let M := J s d (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    ∃ δ α β A L : ℝ, 0 < δ ∧ 0 < α ∧ 0 < β ∧ 0 < A ∧ 0 ≤ L ∧
      ∃ Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ,
        (∀ F f h : S, Q (J s d F) (J s e f) (J s d h) =
          weakCollision K F f (cS (weightedSchwartzCLM k (weightedSchwartzCLM k h)))) ∧
        ∀ {M₀ M₁ : ℝ} {g : Hᵣ s d} (f : Hᵣ s e),
          g ∈ closure (J s d '' {g : S | (∀ v, 0 ≤ stdMaxwellian 3 v + g v) ∧
            n[3 + γ + 2 * s,1,g] ≤ δ ∧ n[k,2,g] ≤ M₀ ∧ n[d,2,g] ≤ M₁}) →
          (Q (M + g : Hᵣ s d) f (D f)).re + α * ‖Z f‖ ^ 2 + β * ‖D f‖ ^ 2 ≤
            (partnerAngularMoment K γ k).toReal * L * M₁ * ‖Y f‖ * ‖Z f‖ +
              A * (1 + L * M₀) * ‖Y f‖ ^ 2 := by
  intro d e Y Z D M
  obtain ⟨_, _, Q, _, hQ⟩ :=
    exists_weightedCollisionFourierTest_extension hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  have hreal (F f h : S) : Q (J s d F) (J s e f) (J s d h) =
      weakCollision K F f (cS (weightedSchwartzCLM k (weightedSchwartzCLM k h))) :=
    (hQ (cS F) (cS f) (cS h)).trans
      (weightedCollisionFourierTest_ofReal hK hfwd hs₀ hs hγ
        (by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]) hkin F f h)
  let T : (H s d 2 →L[ℝ] ℂ) →L[ℝ] Hᵣ s d →L[ℝ] ℂ :=
    (ContinuousLinearMap.compL ℝ (Hᵣ s d) (H s d 2) ℂ).flip (Submodule.subtypeL (Hᵣ s d))
  let P : (H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ) →L[ℝ] Hᵣ s e →L[ℝ] H s d 2 →L[ℝ] ℂ :=
    (ContinuousLinearMap.compL ℝ (Hᵣ s e) (H s e 2) (H s d 2 →L[ℝ] ℂ)).flip
      (Submodule.subtypeL (Hᵣ s e))
  let R := ((ContinuousLinearMap.compL ℝ (Hᵣ s e) (H s d 2 →L[ℝ] ℂ)
    (Hᵣ s d →L[ℝ] ℂ) T).comp P).comp
    (Q.comp (Submodule.subtypeL (Hᵣ s d)))
  obtain ⟨δ, α, β, A, L, hδ, hα, hβ, hA, hL, _, hb⟩ :=
    exists_continuous_collision_coercive_of_form hK hfwd hk hkin hs₀ hs hγ hγ₁ ha hc hC hang hw
      R hreal
  exact ⟨δ, α, β, A, L, hδ, hα, hβ, hA, hL, Q, hreal, hb⟩

/-- The continuous diagonal coercivity estimate and its admissible
frozen backgrounds at the velocity orders used in (7.10). -/
structure WeightedL2DiagonalCoercivity (K : CollisionKernel 3) (s γ k : ℝ)
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) where
  /-- The continuous real weighted collision form whose diagonal is estimated. -/
  Q : RealWeightedCollisionForm K s γ k
  /-- The admissible smallness threshold for the frozen background. -/
  δ : ℝ
  /-- The coercivity coefficient of the velocity norm. -/
  α : ℝ
  /-- The coercivity coefficient of the fractional dissipation. -/
  β : ℝ
  /-- The constant multiplying the lower-order error. -/
  A : ℝ
  /-- The coefficient of the partner moment in the error estimate. -/
  L : ℝ
  /-- `δ` is positive. -/
  smallness_pos : 0 < δ
  /-- `α` is positive. -/
  velocity_pos : 0 < α
  /-- `α` equals `angularCosineLoss K 2 / 16`. -/
  velocity_eq : α = angularCosineLoss K 2 / 16
  /-- `β` is positive. -/
  fractional_pos : 0 < β
  /-- `A` is positive. -/
  error_pos : 0 < A
  /-- `L` is nonnegative. -/
  moment_nonneg : 0 ≤ L
  /-- The weighted diagonal estimate controls the coercive terms up to the partner angular moment
  and a lower-order squared norm. -/
  estimate :
    let d := k + γ / 2
    let e := d + 2 * s
    let Y : H s e 2 →L[ℂ] H 0 k 2 :=
      spatialCollisionWeakInclusion hs (by dsimp [e, d]; linarith)
    let Z : H s e 2 →L[ℂ] H 0 d 2 :=
      spatialCollisionWeakInclusion hs (by dsimp [e]; linarith)
    let D : H s e 2 →L[ℂ] H s d 2 :=
      spatialCollisionWeakInclusion le_rfl (by dsimp [e]; linarith)
    let hDreal (f : Hᵣ s e) : (D f).toDistribution.IsReal := by
      rw [toDistribution_spatialCollisionWeakInclusion]
      exact f.property
    let M := J 0 d (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
        ∀ {M₀ M₁ : ℝ} {g : Hᵣ 0 d} (f : Hᵣ s e),
          g ∈ closure (J 0 d '' {g : S | (∀ v, 0 ≤ stdMaxwellian 3 v + g v) ∧
            n[3 + γ + 2 * s,1,g] ≤ δ ∧ n[k,2,g] ≤ M₀ ∧ n[d,2,g] ≤ M₁}) →
          (Q.pairing (M + g) f ⟨D f, hDreal f⟩).re + α * ‖Z f‖ ^ 2 + β * ‖D f‖ ^ 2 ≤
            (partnerAngularMoment K γ k).toReal * L * M₁ * ‖Y f‖ * ‖Z f‖ +
              A * (1 + L * M₀) * ‖Y f‖ ^ 2

/-- The continuous form of (3.14) on the weighted Lebesgue background
domain and the viscous test domain. Positivity is preserved by the
velocity truncation and mollification of the full density. -/
theorem exists_continuous_collision_coercive_weightedL2 {K : CollisionKernel 3} {s γ k a c C : ℝ}
    {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k) :
    Nonempty (WeightedL2DiagonalCoercivity K s γ k hs₀.le hγ.le) := by
  obtain ⟨Q⟩ := exists_weightedCollision_real_weightedL2_extension
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  obtain ⟨δ, α, β, A, L, hδ, hα, hβ, hA, hL, hαeq, hb⟩ :=
    exists_continuous_collision_coercive_of_form hK hfwd hk hkin hs₀ hs hγ hγ₁ ha hc hC hang hw
      Q.pairing Q.agrees
  exact ⟨⟨Q, δ, α, β, A, L, hδ, hα, hαeq, hβ, hA, hL, hb⟩⟩

end KineticTheory.Boltzmann.AMSY
