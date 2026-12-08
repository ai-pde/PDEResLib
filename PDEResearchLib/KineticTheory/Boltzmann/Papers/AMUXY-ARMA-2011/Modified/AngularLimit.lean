import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.ComparisonBound
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! # Angular cutoff removal for the modified collision pairing -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)

private theorem exists_compact_weightedVelocityEnergy_sub_lt
    (p : ℝ) (h : S) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : S, HasCompactSupport (H : V → ℝ) ∧
      ((weightedVelocityEnergy p (h - H : S)) ^ (1 / 2 : ℝ)).toReal < ε := by
  let G := weightedSchwartzCLM (p / 2) h
  have hG : MemLp (G : V → ℝ) 2 (volume : Measure V) := G.memLp 2 volume
  obtain ⟨g, hgC, hgS, hdist⟩ := MemLp.exist_eLpNorm_sub_le ENNReal.ofNat_ne_top
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hG (ε := ε / 2) (by positivity)
  let ψ := hgC.toSchwartzMap hgS
  let H := weightedSchwartzCLM (-(p / 2)) ψ
  have hH (v : V) : bracket v ^ (p / 2) * H v = g v := by
    rw [weightedSchwartzCLM_apply, ← mul_assoc, ← Real.rpow_add (bracket_pos _),
      add_neg_cancel, Real.rpow_zero, one_mul]
    rfl
  refine ⟨H, ?_, ?_⟩
  · have he : (H : V → ℝ) = fun v => bracket v ^ (-(p / 2)) * g v :=
      funext (weightedSchwartzCLM_apply (-(p / 2)) ψ)
    rw [he]
    exact hgC.mul_left
  · rw [weightedVelocityEnergy_eq_eLpNorm_sq, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
      show (fun v => bracket v ^ (p / 2) * (h - H : S) v) = (G : V → ℝ) - g from by
        funext v
        simp only [sub_apply, Pi.sub_apply, mul_sub, hH, G, weightedSchwartzCLM_apply]]
    apply lt_of_le_of_lt (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist)
    rw [ENNReal.toReal_ofReal (by positivity)]
    linarith

/-- The angular limit for compact velocity tests is the raw pairing
with the Gaussian multiplier moved onto the test. -/
private theorem exists_tendsto_modifiedCutoffWeakCollision_of_compact
    {K : CollisionKernel 3} {s γ ρ κ t : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (ht : 0 < ρ - κ * t) (f g h : S) (hC : HasCompactSupport (h : V → ℝ)) :
    ∃ q : ℝ, Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε)
      ρ κ t f g h) (𝓝[>] 0) (𝓝 q) := by
  obtain ⟨F, hF⟩ := exists_schwartz_mul_muKappa ht f
  obtain ⟨G, hG⟩ := exists_schwartz_mul_muKappa ht g
  let L (v : V) := (muKappa ρ κ t v)⁻¹ * h v
  have hL : HasCompactSupport L := hC.mul_left
  have hS : ContDiff ℝ ∞ L := by
    have hm (v : V) : (muKappa ρ κ t v)⁻¹ =
        Real.exp ((ρ - κ * t) * (1 + ‖v‖ ^ 2)) := by
      rw [muKappa, Real.exp_neg, inv_inv]
    simp only [L, hm, ← real_inner_self_eq_norm_sq]
    have hi : ContDiff ℝ ∞ (fun v : V => ⟪v, v⟫) :=
      contDiff_id.inner ℝ contDiff_id
    exact (contDiff_const.mul (contDiff_const.add hi)).exp.mul h.smooth'
  let H := hL.toSchwartzMap hS
  refine ⟨weakCollision K F G H, (tendsto_raw_cutoff_pairing hK F G H).congr ?_⟩
  intro ε
  unfold modifiedCutoffWeakCollision
  rw [show (F : V → ℝ) = _ from funext hF, show (G : V → ℝ) = _ from funext hG]
  rfl

/-- The modified velocity form has an angular limit on the real Schwartz
core. Compact tests give the raw limit, and the comparison estimate
removes the compact support by weighted L² approximation. -/
theorem exists_tendsto_modifiedCutoffWeakCollision
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) (t : ℝ) (ht : t ∈ Icc 0 T) (f g h : S) :
    ∃ q : ℝ, Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε)
      ρ κ t f g h) (𝓝[>] 0) (𝓝 q) := by
  obtain ⟨R, hR, hk, hkin, _, hang⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨A, B, hA, hB, hbound⟩ :=
    exists_enorm_modifiedCutoffWeakCollision_sub_raw_le hR hβ hκ hT₀ hT
  let m := muKappa ρ κ t
  have hpos : 0 < ρ - κ * t := hT.trans_le
    (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hκ) ρ)
  let I (h : S) (ε : ℝ) := modifiedCutoffWeakCollision (R.angularTruncation ε) ρ κ t f g h -
    Cutoff.weakCollision (R.angularTruncation ε) (fun v => m v * f v) g h
  let N := eLpNorm f 2 (volume : Measure V)
  let W (h : S) := weightedVelocityEnergy (γ + 2 * s) h ^ (1 / 2 : ℝ)
  let D := collisionDifferenceEnergyWith R (fun v => m v * |f v|) g
  let C := A * D ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) + B * N * W g
  have hN : N ≠ ⊤ := (f.memLp 2 (volume : Measure V)).eLpNorm_ne_top
  have hW (h : S) : W h ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (by norm_num) (weightedVelocityEnergy_ne_top_ofSchwartz _ _)
  have hD : D ≠ ⊤ := by
    obtain ⟨A', hA', hA'bound⟩ := exists_modified_background_differenceEnergy_le hR hβ hκ hT
    obtain ⟨B', hB', hcore⟩ := hR.exists_schwartz_energy_le_weightedSobolev
    have hE : nonIsotropicEnergy R g ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hcore g)
    exact ne_top_of_le_ne_top (by finiteness) (hA'bound t ht.2 f g)
  have hWg := hW g
  have hC : C ≠ ⊤ := by dsimp only [C]; finiteness
  have hI (ε : ℝ) (hε : 0 < ε) (h H : S) : I (h - H) ε = I h ε - I H ε := by
    let J := R.angularTruncation ε
    let X (h : S) (x : (V × V) × sphere (0 : V) 1) := f x.1.2 * g x.1.1 *
      ((m (postVelStar x.1.1 x.1.2 x.2) - m x.1.2) * h (postVel x.1.1 x.1.2 x.2))
    have hX (h : S) : Integrable (X h) J.collisionMeasure ∧
        I h ε = ∫ x, X h x ∂J.collisionMeasure :=
      integral_modified_comparison_of_measurable_kinetic hR hk hkin hε hpos.le f g h
    rw [(hX (h - H)).2, (hX h).2, (hX H).2, ← integral_sub (hX h).1 (hX H).1]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [X, sub_apply]
    ring
  have hdist (ε : ℝ) (hε : 0 < ε) (h H : S) :
      dist (I h ε) (I H ε) ≤ C.toReal * (W (h - H)).toReal := by
    have he := hbound t ht ε hε f g (h - H)
    change ‖I (h - H) ε‖ₑ ≤
      A * D ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * W (h - H) + B * N * W g * W (h - H) at he
    rw [← add_mul] at he
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hC (hW _)) he
    rw [toReal_enorm, ENNReal.toReal_mul, hI ε hε, ← dist_eq_norm] at hh
    exact hh
  obtain ⟨F, hF⟩ := exists_schwartz_mul_muKappa hpos f
  have hRaw (h : S) : Tendsto (fun ε =>
      Cutoff.weakCollision (R.angularTruncation ε) (fun v => m v * f v) g h) (𝓝[>] 0)
      (𝓝 (weakCollision R F g h)) := by
    exact (tendsto_raw_cutoff_pairing hR F g h).congr (fun ε =>
      congrArg (fun A => Cutoff.weakCollision (R.angularTruncation ε) A g h)
        (funext hF))
  have hIlim : ∃ q : ℝ, Tendsto (I h) (𝓝[>] 0) (𝓝 q) := by
    apply cauchy_map_iff_exists_tendsto.mp
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    have hδ : 0 < ε / (4 * (C.toReal + 1)) := by positivity
    obtain ⟨H, hHC, hH⟩ := exists_compact_weightedVelocityEnergy_sub_lt (γ + 2 * s) h hδ
    obtain ⟨L, hL⟩ := exists_tendsto_modifiedCutoffWeakCollision_of_compact hR hpos f g H hHC
    have hconv : Tendsto (I H) (𝓝[>] 0) (𝓝 (L - weakCollision R F g H)) :=
      hL.sub (hRaw H)
    let c := L - weakCollision R F g H
    have heBound : C.toReal * (W (h - H)).toReal ≤ ε / 4 := by
      change (W (h - H)).toReal < ε / (4 * (C.toReal + 1)) at hH
      have hh := (lt_div_iff₀ (by positivity : 0 < 4 * (C.toReal + 1))).1 hH
      have hpos := ENNReal.toReal_nonneg (a := W (h - H))
      linarith only [hh, hpos]
    refine ⟨ball c (ε / 2), ?_, ?_⟩
    · change ∀ᶠ η in 𝓝[>] (0 : ℝ), I h η ∈ ball c (ε / 2)
      filter_upwards [self_mem_nhdsWithin,
        Metric.tendsto_nhds.mp hconv (ε / 4) (by positivity)] with η hη hη'
      exact (dist_triangle _ (I H η) _).trans_lt
        (by linarith only [(hdist η hη h H).trans heBound, hη'])
    · intro x hx y hy
      exact (dist_triangle x c y).trans_lt
        (by rw [dist_comm c y]; linarith only [mem_ball.mp hx, mem_ball.mp hy])
  obtain ⟨q, hq⟩ := hIlim
  refine ⟨q + weakCollision R F g h, ((hq.add (hRaw h)).congr fun ε => ?_)⟩
  unfold I modifiedCutoffWeakCollision
  have hk' (r : ℝ) (hr : 0 < r) :
      (R.angularTruncation ε).kin r = (K.angularTruncation ε).kin r :=
    (hkin r hr.le).trans (hK.kinetic_power r hr).symm
  have hb' : (R.angularTruncation ε).ang = (K.angularTruncation ε).ang := by
    change angularTruncation (fun _ θ => R.ang θ) ε 0 =
      angularTruncation (fun _ θ => K.ang θ) ε 0
    rw [hang]
  rw [sub_add_cancel, cutoffWeakCollision_congr_kin_of_pos hk' hb']

/-- The non-cutoff Gaussian-modified collision pairing,
defined as the angular cutoff limit. -/
noncomputable def modifiedWeakCollision (K : CollisionKernel 3) (ρ κ t : ℝ)
    (f g h : S) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε =>
    modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t f g h)

/-- The angular truncations converge to the modified pairing on Schwartz inputs. -/
theorem tendsto_modifiedWeakCollision
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) (t : ℝ) (ht : t ∈ Icc 0 T) (f g h : S) :
    Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t f g h)
      (𝓝[>] 0) (𝓝 (modifiedWeakCollision K ρ κ t f g h)) := by
  obtain ⟨q, hq⟩ := exists_tendsto_modifiedCutoffWeakCollision hK hβ hκ hT₀ hT t ht f g h
  unfold modifiedWeakCollision
  rw [hq.limUnder_eq]
  exact hq

end KineticTheory.Boltzmann.AMUXY.ARMA
