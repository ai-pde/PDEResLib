import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedRegular
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.AppendixB
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorEnergy
import PDEResearchLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension

/-! # Velocity coercivity for AMSY Proposition 3.2 -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume`. -/
local notation "N[" w "," p "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume
/-- The weighted Lebesgue seminorm `ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f
v) p volume)`. -/
local notation "n[" w "," p "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume)

/-- `fun v => bracket v ^ p * |g v|` is integrable. -/
private theorem integrable_weighted_schwartz_abs (p : ℝ) (g : S) :
    Integrable (fun v => bracket v ^ p * |g v|) := by
  simpa only [weightedSchwartzCLM_apply, abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _)] using
    (weightedSchwartzCLM p g).integrable.abs

/-- `n[p,1,g]` is the integral `∫ v, bracket v ^ p * |g v|`. -/
private theorem norm_weighted_one_eq_integral (p : ℝ) (g : S) :
    n[p,1,g] = ∫ v, bracket v ^ p * |g v| := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp_rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _)]
  have hpos (v : V) : 0 ≤ bracket v ^ p * |g v| :=
    mul_nonneg (bracket_rpow_nonneg _ _) (abs_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_weighted_schwartz_abs p g)
    (ae_of_all _ hpos), ENNReal.toReal_ofReal (integral_nonneg hpos)]

/-- `n[p / 2,2,g] ^ 2` is the integral `∫ v, bracket v ^ p * g v ^ 2`. -/
private theorem norm_weighted_two_sq_eq_integral (p : ℝ) (g : S) :
    n[p / 2,2,g] ^ 2 = ∫ v, bracket v ^ p * g v ^ 2 := by
  let u := weightedSchwartzCLM (p / 2) g
  have hu : MemLp (u : V → ℝ) 2 volume := u.memLp 2
  rw [← funext (weightedSchwartzCLM_apply (p / 2) g)]
  change (eLpNorm (u : V → ℝ) 2 volume).toReal ^ 2 = _
  rw [L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hu,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only [u]
  rw [Real.norm_eq_abs, sq_abs, weightedSchwartzCLM_apply, mul_pow, ← Real.rpow_two,
    ← Real.rpow_mul (bracket_pos v).le, div_mul_cancel₀ p (by norm_num)]

/-- Proposition 3.2 on the Schwartz velocity core. The perturbative
smallness uses only the paper's weighted (L¹) moment. The exact angular
coefficient in the first cross term is retained. -/
theorem exists_weak_weighted_self_coercive_on_schwartz
    {K : CollisionKernel 3} {s γ k a c C : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hk₁ : 9 / 2 + γ / 2 + 2 * s < k) :
    ∃ δ α β D : ℝ, 0 < δ ∧ 0 < α ∧ 0 < β ∧ 0 < D ∧ ∀ (g f : S),
      let F (v : V) := stdMaxwellian 3 v + g v
      (∀ v, 0 ≤ F v) → n[3 + γ + 2 * s,1,g] ≤ δ →
      let u := weightedSchwartzCLM k f
      let H : WeightedBesselPotentialSpace V ℂ s (γ / 2) 2 :=
        WeightedBesselPotentialSpace.ofSchwartz (u.postcompCLM Complex.ofRealCLM)
      weakCollision K F f (weightedSchwartzCLM k u) +
          α * n[k + γ / 2,2,f] ^ 2 + β * ‖H‖ ^ 2 ≤
        (partnerAngularMoment K γ k).toReal * n[γ,1,f] *
          n[k + γ / 2,2,g] * n[k + γ / 2,2,f] +
        D * (n[k,2,f] ^ 2 + n[1 + γ,1,f] * n[k,2,g] * n[k,2,f]) := by
  let M := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  have hM (v : V) : M v = stdMaxwellian 3 v := by
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  let m := 3 + γ + 2 * s
  have hk₀ : 0 < k := by linarith
  have hlo := angular_lower_mul_sin K ha.2 hc.le (fun θ hθ => (hang θ hθ).1)
  simp only [Nat.reduceSub, pow_one] at hlo
  obtain ⟨r, hr, A, hA, hmom⟩ :=
    exists_neg_angularCosineLoss_mul_kinetic_le hK hfwd hs hγ.le ha.1
      (by positivity : 0 < 2 / Real.pi * c) hlo
  obtain ⟨c₁, C₁, δ₁, hc₁, hC₁, hδ₁, hco⟩ :=
    exists_weakCollision_add_sobolev_and_difference_le_weighted_sq
      hK hs₀ hs hfwd hk hkin hγ.le hγ₁ ha hc hC hang
  obtain ⟨R, hR, hreg⟩ := exists_regular_weighted_self_bounds hK hfwd hk hkin hs
    hγ.le hγ₁ (by linarith : 9 / 2 ≤ k) (by positivity : 0 < A / 4) M
  let ρ := min (1 / 4 : ℝ) (A / (8 * (1 + R + C₁)))
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ' : ρ ≤ 1 / 4 := min_le_left _ _
  have hρC : ρ * (R + C₁) ≤ A / 8 := by
    have hle := (le_div_iff₀ (by positivity : 0 < 8 * (1 + R + C₁))).mp
      (min_le_right (1 / 4 : ℝ) (A / (8 * (1 + R + C₁))))
    nlinarith only [hle, hρ.le]
  let η := ρ / (16 * k)
  have hη : 0 < η := by positivity
  let J := ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)) * commutatorAngularMoment K 2
  let d := k * (1 / η + 5) * J.toReal
  have hd : 0 ≤ d := by positivity
  let A₀ := k * (4 / η + 9) * J.toReal * n[6 + γ,1,M]
  have hA₀ : 0 ≤ A₀ := by positivity
  obtain ⟨L, hL, hmild⟩ : ∃ L ≥ 0, ∀ (g u : S), s < 1 / 2 → n[2 + γ,1,g] ≤ 1 →
      k * |∫ x, oddCommutatorIntegrand (commutatorCosine k) (M + g) u u x
          ∂K.collisionMeasure| ≤ L * n[0,2,u] ^ 2 := by
    by_cases h : s < 1 / 2
    · obtain ⟨U, hU, hu⟩ := exists_enorm_integral_mild_odd_commutator_le
        hK hfwd hk hkin h hγ.le hγ₁
      refine ⟨k * U.toReal * (n[2 + γ,1,M] + 1), by positivity, ?_⟩
      intro g u _ hg
      have hf := hu (measurable_commutatorCosine k) (abs_commutatorCosine_le_one hk₀.le)
        (M + g) u
      have hU' := weightedSchwartz_eLpNorm_ne_top 0 2 u
      simp only [Real.rpow_zero, one_mul] at hU'
      have hP' := weightedSchwartz_eLpNorm_ne_top (2 + γ) 1 (M + g)
      have hbound := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top hU (ENNReal.pow_ne_top hU')) hP') hf
      simp only [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_pow]
        at hbound
      have hm := (norm_weighted_add_le (2 + γ) le_rfl M g).trans (add_le_add_right hg _)
      have hb := mul_le_mul_of_nonneg_left hm
        (show 0 ≤ U.toReal * (eLpNorm u 2 volume).toReal ^ 2 by positivity)
      simp only [Real.rpow_zero, one_mul]
      nlinarith only [mul_le_mul_of_nonneg_left (hbound.trans hb) hk₀.le]
    · exact ⟨0, le_rfl, fun _ _ h' => (h h').elim⟩
  let δ := min (min (min 1 r) (min δ₁ 1).toReal) (A / (8 * (1 + d)))
  have hδ : 0 < δ := lt_min
    (lt_min (lt_min zero_lt_one hr)
      (ENNReal.toReal_pos (lt_min hδ₁ zero_lt_one).ne' (ne_top_of_le_ne_top (by norm_num)
        (min_le_right _ _))))
    (by positivity)
  refine ⟨δ, A / 4, ρ * (c₁ / 4), R + A₀ + L, hδ, by positivity, by positivity,
    by positivity, ?_⟩
  intro g f F hF hg u H
  let Φ := M + g
  have hΦ (v : V) : Φ v = F v := by
    change M v + g v = _
    rw [hM]
  have hΦ₀ (v : V) : 0 ≤ Φ v := hΦ v ▸ hF v
  have hN (p : ℝ) (hp : p ≤ m) : n[p,1,g] ≤ n[m,1,g] :=
    ENNReal.toReal_mono (weightedSchwartz_eLpNorm_ne_top m 1 g) (weightedNorm_mono hp 1 g)
  have hg₂ : n[2 + γ,1,g] ≤ 1 :=
    ((hN _ (by dsimp [m]; linarith)).trans hg).trans
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hgγ : (∫ v, bracket v ^ γ * |g v|) ≤ r := by
    rw [← norm_weighted_one_eq_integral]
    exact ((hN _ (by dsimp [m]; linarith)).trans hg).trans
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  let b := max 2 (2 * s + γ)
  have hb : b ≤ m := max_le (by dsimp [m]; linarith) (by dsimp [m]; linarith)
  have hδne : min δ₁ 1 ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) (min_le_right _ _)
  have hgB : N[b,1,g] ≤ δ₁ := by
    refine ((ENNReal.toReal_le_toReal (weightedSchwartz_eLpNorm_ne_top b 1 g) hδne).mp
      (((hN _ hb).trans hg).trans
        ((min_le_left _ _).trans (min_le_right _ _)))).trans (min_le_left _ _)
  have hdiff (v : V) : Φ v - stdMaxwellian 3 v = g v := by
    rw [hΦ]; dsimp [F]; ring
  have hsmall : (∫⁻ v, ENNReal.ofReal (bracket v ^ b * |Φ v - stdMaxwellian 3 v|)) ≤ δ₁ := by
    simpa only [eLpNorm_one_eq_lintegral_enorm, ← ofReal_norm, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (bracket_rpow_nonneg _ _), hdiff] using hgB
  have hint : Integrable (fun v => bracket v ^ b * |Φ v - stdMaxwellian 3 v|) := by
    simpa only [hdiff] using integrable_weighted_schwartz_abs b g
  obtain ⟨hSob, hDif, hFin⟩ := hco Φ.continuous.measurable hΦ₀ hint hsmall u
  obtain ⟨hi₀, hi₁, hR₀, hR₁⟩ := hreg g f hg₂
  let U := n[k,2,f]
  let W := n[k + γ / 2,2,f]
  let E := (collisionDifferenceEnergyWith K Φ u).toReal
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  have hU : n[0,2,u] = U := by simp only [u, U, Real.rpow_zero, one_mul,
    weightedSchwartzCLM_apply]
  have hW : n[γ / 2,2,u] = W := by
    simp only [u, W, weightedSchwartzCLM_apply, ← mul_assoc, ← Real.rpow_add (bracket_pos _),
      add_comm (γ / 2) k]
  have hWsq : (∫ v, bracket v ^ γ * u v ^ 2) = W ^ 2 :=
    (norm_weighted_two_sq_eq_integral γ u).symm.trans (congrArg (· ^ (2 : ℕ)) hW)
  rw [hWsq] at hSob hDif
  have hQ := weak_weighted_self_le_moment_add_cosine_commutator hK hfwd hk hkin hγ hs₀.le hs
    hk₀.le (by linarith : 1 ≤ 2 * k - 3 - γ) Φ f hΦ₀ hi₀
  have hMoment := hmom (2 * k - 3 - γ) (by linarith) u g.continuous.measurable
    (integrable_weighted_schwartz_abs γ g) hgγ
  change -(angularCosineLoss K (2 * k - 3 - γ) / 2) *
    (∫ w : V, F w * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2) ≤ _ at hMoment
  rw [← funext hΦ, hWsq] at hMoment
  let O := ∫ x, oddCommutatorIntegrand (commutatorCosine k) Φ u u x ∂K.collisionMeasure
  have hO : k * O ≤ ρ / 16 * E + (A₀ + L) * U ^ 2 + (A / 8) * W ^ 2 := by
    by_cases h : s < 1 / 2
    · have hh := hmild g u h hg₂
      rw [hU] at hh
      have hle : L * U ^ 2 ≤ ρ / 16 * E + (A₀ + L) * U ^ 2 + (A / 8) * W ^ 2 := by
        nlinarith only [mul_nonneg (div_nonneg hρ.le (by norm_num : 0 ≤ (16 : ℝ))) hE,
          mul_nonneg hA₀ (sq_nonneg U),
          mul_nonneg (div_nonneg hA.le (by norm_num : 0 ≤ (8 : ℝ))) (sq_nonneg W)]
      exact (mul_le_mul_of_nonneg_left (le_abs_self O) hk₀.le).trans (hh.trans hle)
    · have hh := abs_integral_odd_diagonal_commutator_le hK (le_of_not_gt h) hs hfwd hk hkin
        hγ.le hγ₁ (abs_commutatorCosine_le_one hk₀.le) Φ u M.continuous.measurable
        g.continuous.measurable hΦ₀ (fun v => by rw [hM v]; exact (stdMaxwellian_pos v).le)
        (fun v => add_le_add_right (le_abs_self (g v)) (M v))
        (weightedSchwartz_eLpNorm_ne_top _ 1 M) (weightedSchwartz_eLpNorm_ne_top _ 1 g) hFin hη
      dsimp only at hh
      rw [hU, hW] at hh
      have hg' : n[3 + γ + 2 * s,1,g] ≤ A / (8 * (1 + d)) :=
        hg.trans (min_le_right _ _)
      have hdg : d * n[3 + γ + 2 * s,1,g] ≤ A / 8 := by
        have h' := (le_div_iff₀ (by positivity : 0 < 8 * (1 + d))).mp hg'
        nlinarith only [h', ENNReal.toReal_nonneg (a := N[3 + γ + 2 * s,1,g])]
      have hηk : k * η = ρ / 16 := by dsimp [η]; field_simp
      have hx : k * |O| ≤ ρ / 16 * E + A₀ * U ^ 2 + d * n[3 + γ + 2 * s,1,g] * W ^ 2 := by
        refine (mul_le_mul_of_nonneg_left hh hk₀.le).trans_eq ?_
        change k * (η * E + (4 / η + 9) * (J.toReal * U ^ 2 * n[6 + γ,1,M]) +
          (1 / η + 5) * (J.toReal * W ^ 2 * n[3 + γ + 2 * s,1,g])) = _
        dsimp only [A₀, d]
        rw [mul_add, mul_add, ← mul_assoc, hηk]
        ring
      have hle : ρ / 16 * E + A₀ * U ^ 2 + d * n[3 + γ + 2 * s,1,g] * W ^ 2 ≤
          ρ / 16 * E + (A₀ + L) * U ^ 2 + (A / 8) * W ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hdg (sq_nonneg W), mul_nonneg hL (sq_nonneg U)]
      exact (mul_le_mul_of_nonneg_left (le_abs_self O) hk₀.le).trans (hx.trans hle)
  have ht := hK.of_order_le (le_max_left s (1 / 2))
  have hdecomp := weak_weight_commutator_eq_regular_add_odd ht hfwd hk hkin
    (le_max_right s (1 / 2)) (max_lt hs (by norm_num)) hγ hk₀.le Φ f u hi₁
  simp_rw [← weightedSchwartzCLM_apply] at hdecomp
  let Q := weakCollision K Φ f (weightedSchwartzCLM k u)
  let Q₀ := weakCollision K Φ u u
  let P := (partnerAngularMoment K γ k).toReal * n[γ,1,f] *
    n[k + γ / 2,2,g] * n[k + γ / 2,2,f]
  let T := n[1 + γ,1,f] * n[k,2,g] * U
  let Z := P + R * (T + U ^ 2) + (A₀ + L) * U ^ 2
  have hq₁ : Q ≤ Z - (5 * A / 8) * W ^ 2 + ρ / 16 * E := by
    nlinarith only [hQ, hMoment, hO, (le_abs_self _).trans hR₀]
  have hq₂ : Q ≤ Z + (R + C₁ + A / 8) * W ^ 2 +
      ρ / 16 * E - E / 4 - (c₁ / 4) * ‖H‖ ^ 2 := by
    have hQ₀ : Q₀ ≤ (C₁ / 2) * W ^ 2 - E / 4 - (c₁ / 4) * ‖H‖ ^ 2 := by
      nlinarith only [hSob, hDif]
    nlinarith only [hdecomp, hO, hQ₀, (le_abs_self _).trans hR₁,
      mul_nonneg hC₁ (sq_nonneg W)]
  have hblend := add_le_add (mul_le_mul_of_nonneg_left hq₁ (by linarith : 0 ≤ 1 - ρ))
    (mul_le_mul_of_nonneg_left hq₂ hρ.le)
  change weakCollision K F f (weightedSchwartzCLM k u) +
      A / 4 * W ^ 2 + ρ * (c₁ / 4) * ‖H‖ ^ 2 ≤ P + (R + A₀ + L) * (U ^ 2 + T)
  rw [← funext hΦ]
  change Q + A / 4 * W ^ 2 + ρ * (c₁ / 4) * ‖H‖ ^ 2 ≤ P + (R + A₀ + L) * (U ^ 2 + T)
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  nlinarith only [hblend, mul_nonneg hρ.le hE,
    mul_le_mul_of_nonneg_right hρC (sq_nonneg W),
    mul_le_mul_of_nonneg_right hρ' (mul_nonneg hA.le (sq_nonneg W)),
    mul_nonneg hA.le (sq_nonneg W), mul_nonneg hA₀ hT, mul_nonneg hL hT]

/-- The integrated form (3.14) for Schwartz velocity slices. The spatial
measure can be the normalized Haar measure on the three-torus. -/
theorem exists_integral_weak_weighted_self_coercive_on_schwartz
    {K : CollisionKernel 3} {s γ k a c C : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hk₁ : 9 / 2 + γ / 2 + 2 * s < k) :
    ∃ δ α β D : ℝ, 0 < δ ∧ 0 < α ∧ 0 < β ∧ 0 < D ∧
      ∀ {X : Type*} [MeasurableSpace X] (ν : Measure X) (g f : X → S),
        let F (x : X) (v : V) := stdMaxwellian 3 v + g x v
        let u (x : X) := weightedSchwartzCLM k (f x)
        let H (x : X) : WeightedBesselPotentialSpace V ℂ s (γ / 2) 2 :=
          WeightedBesselPotentialSpace.ofSchwartz ((u x).postcompCLM Complex.ofRealCLM)
        let Q (x : X) := weakCollision K (F x) (f x) (weightedSchwartzCLM k (u x))
        let W (x : X) := n[k + γ / 2,2,f x] ^ 2
        let P (x : X) := n[γ,1,f x] * n[k + γ / 2,2,g x] * n[k + γ / 2,2,f x]
        let R (x : X) := n[k,2,f x] ^ 2 + n[1 + γ,1,f x] * n[k,2,g x] * n[k,2,f x]
        (∀ᵐ x ∂ν, (∀ v, 0 ≤ F x v) ∧ n[3 + γ + 2 * s,1,g x] ≤ δ) →
        Integrable Q ν → Integrable W ν → Integrable (fun x => ‖H x‖ ^ 2) ν →
        Integrable P ν → Integrable R ν →
        (∫ x, Q x ∂ν) + α * (∫ x, W x ∂ν) + β * (∫ x, ‖H x‖ ^ 2 ∂ν) ≤
          (partnerAngularMoment K γ k).toReal * (∫ x, P x ∂ν) + D * (∫ x, R x ∂ν) := by
  obtain ⟨δ, α, β, D, hδ, hα, hβ, hD, hbound⟩ :=
    exists_weak_weighted_self_coercive_on_schwartz hK hs₀ hs hfwd hk hkin hγ hγ₁ ha hc hC hang hk₁
  refine ⟨δ, α, β, D, hδ, hα, hβ, hD, ?_⟩
  intro X _ ν g f F u H Q W P R hsmall hQ hW hH hP hR
  let a := (partnerAngularMoment K γ k).toReal
  have hpt : ∀ᵐ x ∂ν, Q x + α * W x + β * ‖H x‖ ^ 2 ≤ a * P x + D * R x := by
    filter_upwards [hsmall] with x hx
    have he := hbound (g x) (f x) hx.1 hx.2
    simpa only [Q, W, P, R, a, mul_assoc] using he
  have hi := integral_mono_ae ((hQ.add (hW.const_mul α)).add (hH.const_mul β))
    ((hP.const_mul a).add (hR.const_mul D)) hpt
  change (∫ x, (Q + fun y => α * W y) x + β * ‖H x‖ ^ 2 ∂ν) ≤
    ∫ x, a * P x + D * R x ∂ν at hi
  rw [integral_add (hQ.add (hW.const_mul α)) (hH.const_mul β),
    integral_add (hP.const_mul a) (hR.const_mul D)] at hi
  simp only [Pi.add_apply] at hi
  rw [integral_add hQ (hW.const_mul α)] at hi
  simpa only [integral_const_mul] using hi

end KineticTheory.Boltzmann.AMSY
