import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicEnergyLower
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.KineticRegularization

/-!
# Regularized Maxwellian-difference energy

AMUXY JFA (2012), Remark 2.9 and Proposition 2.3.
-/

open Filter MeasureTheory Metric Set PDEResLib
open scoped Topology
open scoped ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann

open NonCutoff

variable {d : ℕ}

/-- Local notation for `((Vel d × Vel d) × sphere (0 : Vel d) 1)`. -/
local notation "Z" => ((Vel d × Vel d) × sphere (0 : Vel d) 1)

/-- The second component of the squared non-isotropic norm. -/
def maxwellianDifferenceEnergy (K : CollisionKernel d) (g : Vel d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Z, ENNReal.ofReal (g x.1.2 ^ 2 *
    (Real.sqrt (stdMaxwellian d (postVel x.1.1 x.1.2 x.2)) -
      Real.sqrt (stdMaxwellian d x.1.1)) ^ 2) ∂K.collisionMeasure

/-- Decomposition into the collision and Maxwellian differences. -/
theorem nonIsotropicEnergy_eq_add (K : CollisionKernel d) (g : Vel d → ℝ) :
    nonIsotropicEnergy K g = collisionDifferenceEnergy K g + maxwellianDifferenceEnergy K g := by
  unfold nonIsotropicEnergy collisionDifferenceEnergy collisionDifferenceEnergyOn
    maxwellianDifferenceEnergy
  rw [Measure.restrict_univ]

/-- A regularized power is dominated by two powers with their singularities at zero. -/
theorem bracket_real_rpow_le_two_mul_add {r : ℝ} (hr : 0 < r) (γ : ℝ) :
    bracket r ^ γ ≤ (2 : ℝ) ^ |γ| * (r ^ γ + r ^ min γ 0) := by
  have htwo : 1 ≤ (2 : ℝ) ^ |γ| := Real.one_le_rpow (by norm_num) (abs_nonneg _)
  have hn : ‖r‖ = r := by simp [Real.norm_eq_abs, abs_of_pos hr]
  rcases le_or_gt 0 γ with hγ | hγ
  · rw [min_eq_right hγ, Real.rpow_zero]
    by_cases ht : r ≤ 1
    · have hb := bracket_le_two_of_norm_le_one (show ‖r‖ ≤ 1 by rwa [hn])
      exact (Real.rpow_le_rpow (bracket_pos _).le hb hγ).trans
        (by
          rw [abs_of_nonneg hγ]
          exact le_mul_of_one_le_right (by positivity)
            (le_add_of_nonneg_left (Real.rpow_nonneg hr.le _)))
    · have hb := bracket_le_two_mul_norm (show 1 ≤ ‖r‖ by rw [hn]; exact le_of_lt (lt_of_not_ge ht))
      rw [hn] at hb
      have hh := Real.rpow_le_rpow (bracket_pos _).le hb hγ
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hr.le] at hh
      exact hh.trans (by
        rw [abs_of_nonneg hγ]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))
  · have hb : r ≤ bracket r := by simpa only [hn] using norm_le_bracket r
    exact (Real.rpow_le_rpow_of_nonpos hr hb hγ.le).trans
      ((le_mul_of_one_le_left (Real.rpow_nonneg hr.le _) htwo).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _))
          (by positivity)))

/-- Upper bound for the second energy of the regularized kernel. The
estimate uses only the angular upper bound. -/
theorem exists_maxwellianDifferenceEnergy_regularizedPower_le [NeZero d]
    {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hfwd : IsForwardSupported K) (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : -(d : ℝ) < γ + 2 * s) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g : Vel d → ℝ, Measurable g →
      maxwellianDifferenceEnergy (K.regularizedPower γ) g ≤
        B * ∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2) := by
  let δ := min γ 0
  have hδ : -(d : ℝ) < δ + 2 * s := by
    rw [add_comm δ, add_min]
    exact lt_min (by linarith) (by
      have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      linarith)
  let P (p : ℝ) : CollisionKernel d :=
    { K with kin := fun r => |r| ^ p, kin_nonneg := fun _ => Real.rpow_nonneg (abs_nonneg _) _ }
  have hP (p : ℝ) : HasAngularTailBound (P p) s C :=
    ⟨h.measurable_ang, h.lintegral_Ioc_le⟩
  have hPkin (p : ℝ) (r : ℝ) (hr : 0 ≤ r) : (P p).kin r = r ^ p := by
    simp [P, abs_of_nonneg hr]
  obtain ⟨A, hA, ha⟩ := (hP γ).exists_lintegral_maxwellianDifference_le hfwd hd hs₀ hs hγ (hPkin γ)
  obtain ⟨B, hB, hb⟩ := (hP δ).exists_lintegral_maxwellianDifference_le hfwd hd hs₀ hs hδ (hPkin δ)
  let L := ENNReal.ofReal ((2 : ℝ) ^ |γ|)
  let J := K.regularizedPower γ
  refine ⟨L * (A + B), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨hA, hB⟩), fun g hg => ?_⟩
  have hj : Measurable fun p : Vel d × Vel d => J.kin ‖p.1 - p.2‖ := by
    change Measurable fun p : Vel d × Vel d => (1 + ‖p.1 - p.2‖ ^ 2) ^ (γ / 2)
    fun_prop
  unfold maxwellianDifferenceEnergy
  rw [lintegral_maxwellianDifferenceEnergy_eq_of_measurable (K := J) h.measurable_ang hj hg]
  have hm : Measurable fun v : Vel d => ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2) :=
    ((continuous_bracket_rpow _).measurable.mul (hg.pow_const _)).ennreal_ofReal
  rw [← lintegral_const_mul _ hm]
  apply lintegral_mono
  intro vs
  dsimp only
  rw [ENNReal.ofReal_mul (bracket_rpow_nonneg _ _), ← mul_assoc]
  apply mul_le_mul_left
  let S := sphere (0 : Vel d) 1
  let F (p : Vel d × S) := (Real.sqrt (stdMaxwellian d (postVel p.1 vs p.2)) -
    Real.sqrt (stdMaxwellian d p.1)) ^ 2
  let U (K' : CollisionKernel d) (p : Vel d × S) :=
    ENNReal.ofReal (K'.B (p.1 - vs) p.2 * F p)
  have hF : Measurable F := by simp only [F, stdMaxwellian_def]; fun_prop
  have hu (p : ℝ) : Measurable (U (P p)) := by
    unfold U CollisionKernel.B
    have hk' : Measurable fun q : Vel d × S => (P p).kin ‖q.1 - vs‖ := by
      simp_rw [hPkin _ _ (norm_nonneg _)]
      fun_prop
    exact ((hk'.mul (h.measurable_ang.comp (by fun_prop))).mul hF).ennreal_ofReal
  have he (p : Vel d × S) : U J p ≤ L * (U (P γ) p + U (P δ) p) := by
    let r := ‖p.1 - vs‖
    let b := K.ang (inner ℝ (p.1 - vs) (p.2 : Vel d) / r)
    by_cases hr : r = 0
    · have hv : p.1 = vs := sub_eq_zero.mp (norm_eq_zero.mp hr)
      have hp : postVel vs vs p.2 = vs := by
        apply sub_eq_zero.mp
        rw [postVel_sub, sub_self]
        simp [postVel]
      simp [U, F, hv, hp]
    · have hr' := lt_of_le_of_ne (norm_nonneg (p.1 - vs)) (fun hz => hr hz.symm)
      have hJ : J.kin r = bracket r ^ γ := by
        change (1 + r ^ 2) ^ (γ / 2) = _
        rw [bracket_rpow_eq, Real.norm_eq_abs, sq_abs]
      have hb₀ : 0 ≤ b := K.ang_nonneg _
      have hF₀ : 0 ≤ F p := sq_nonneg _
      change ENNReal.ofReal (J.kin r * b * F p) ≤ L *
        (ENNReal.ofReal ((P γ).kin r * b * F p) + ENNReal.ofReal ((P δ).kin r * b * F p))
      rw [hJ, hPkin _ _ hr'.le, hPkin _ _ hr'.le, ← ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr'.le _) hb₀) hF₀)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr'.le _) hb₀) hF₀)]
      unfold L
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (bracket_real_rpow_le_two_mul_add hr' γ) hb₀) hF₀)
          |>.trans_eq (by dsimp only [δ]; ring))
  have hsum :
      (∫⁻ v : Vel d, ∫⁻ σ : S, L * (U (P γ) (v, σ) + U (P δ) (v, σ)) ∂sphereMeasure d) =
        L * ((∫⁻ v : Vel d, ∫⁻ σ : S, U (P γ) (v, σ) ∂sphereMeasure d) +
          ∫⁻ v : Vel d, ∫⁻ σ : S, U (P δ) (v, σ) ∂sphereMeasure d) := by
    have hsum₀ : Measurable fun q : Vel d × S => U (P γ) q + U (P δ) q := (hu γ).add (hu δ)
    have hsum₁ : Measurable fun q : Vel d × S => L * (U (P γ) q + U (P δ) q) :=
      measurable_const.mul hsum₀
    rw [← lintegral_prod _ hsum₁.aemeasurable, lintegral_const_mul _ hsum₀,
      lintegral_add_left (hu γ), lintegral_prod _ (hu γ).aemeasurable,
      lintegral_prod _ (hu δ).aemeasurable]
  change (∫⁻ v : Vel d, ∫⁻ σ : S, U J (v, σ) ∂sphereMeasure d) ≤ _
  refine (lintegral_mono fun v => lintegral_mono fun σ => he (v, σ)).trans ?_
  rw [hsum, mul_assoc, add_mul]
  apply mul_le_mul_right
  exact add_le_add (ha vs) ((hb vs).trans (mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (bracket_rpow_mono (by
      dsimp only [δ]; linarith [min_le_left γ 0]))) B))

/-- Lower bound for the second energy of the regularized kernel. -/
theorem exists_maxwellianDifferenceEnergy_regularizedPower_ge [NeZero d]
    {K : CollisionKernel d} (hb : Measurable K.ang) (hd : 2 ≤ d) {s γ θ₀ c : ℝ} (hs : 0 ≤ s)
    (hθ : 0 < θ₀) (hθπ : θ₀ ≤ Real.pi) (hc : 0 < c)
    (hlo : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ)) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ ∀ g : Vel d → ℝ, Measurable g →
      A * (∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)) ≤
        maxwellianDifferenceEnergy (K.regularizedPower γ) g := by
  apply exists_lintegral_maxwellianDifferenceEnergy_ge_of_kinetic_ge
    (K := K.regularizedPower γ) (δ := (2 : ℝ) ^ (-|γ|)) hb hd hs hθ hθπ hc hlo (by positivity)
  · intro r hr
    have hr₀ := zero_lt_one.trans_le hr
    have hn : ‖r‖ = r := by rw [Real.norm_eq_abs, abs_of_pos hr₀]
    have hJ : (K.regularizedPower γ).kin r = bracket r ^ γ := by
      change (1 + r ^ 2) ^ (γ / 2) = _
      rw [bracket_rpow_eq, Real.norm_eq_abs, sq_abs]
    rw [hJ]
    rcases le_or_gt 0 γ with hp | hp
    · have hb' : r ≤ bracket r := by simpa only [hn] using norm_le_bracket r
      refine (mul_le_of_le_one_left (Real.rpow_nonneg hr₀.le _) ?_).trans
        (Real.rpow_le_rpow hr₀.le hb' hp)
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (abs_nonneg _))
    · have hb' := bracket_le_two_mul_norm (show 1 ≤ ‖r‖ by rwa [hn])
      rw [hn] at hb'
      have hpow := Real.rpow_le_rpow_of_nonpos (bracket_pos _)
        hb' hp.le
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hr₀.le] at hpow
      simpa only [abs_of_neg hp, neg_neg] using hpow
  · change Measurable fun p : Vel d × Vel d => (1 + ‖p.1 - p.2‖ ^ 2) ^ (γ / 2)
    fun_prop

/-- If `Y ≤ B * W`, then `X + Y` is bounded above by `max 1 B * (X + W)`. -/
private theorem add_le_max_mul_add {X Y W B : ℝ≥0∞} (h : Y ≤ B * W) :
    X + Y ≤ max 1 B * (X + W) := by
  rw [mul_add]
  exact add_le_add (by simpa only [one_mul] using mul_le_mul_left (le_max_left 1 B) X)
    (h.trans (mul_le_mul_left (le_max_right 1 B) W))

/-- Assume `A ≠ 0`, `A ≠ ⊤`, and `A * W ≤ Y`. Then `W` is bounded above by `A⁻¹ * Y`. -/
private theorem le_inv_mul_of_mul_le {A W Y : ℝ≥0∞}
    (hA : A ≠ 0) (ht : A ≠ ⊤) (h : A * W ≤ Y) : W ≤ A⁻¹ * Y := by
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hA ht, one_mul] using
    mul_le_mul_right h A⁻¹

/-- In dimension three the grazing-angle asymptotic and finite mass away
from grazing give the angular tail upper bound and the local lower bound
for the sine-weighted density. -/
theorem exists_hasAngularTailBound_and_local_lower_of_tendsto
    (K : CollisionKernel 3) {s b₀ : ℝ} (hs : 0 < s) (hb₀ : 0 < b₀) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    ∃ C : ℝ≥0, HasAngularTailBound K s C ∧
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ Real.pi ∧ ∃ c : ℝ, 0 < c ∧
        ∀ θ ∈ Ioc 0 ε, c * θ ^ (-1 - 2 * s) ≤
          Real.sin θ ^ (3 - 2 : ℕ) * K.ang (Real.cos θ) := by
  obtain ⟨ε, hε, c, C, hc, _, hang⟩ :=
    exists_angular_power_bounds_of_tendsto K s b₀ hb₀ hasymp
  have hεπ : ε ≤ Real.pi := hε.2.trans (by linarith [Real.pi_pos])
  have hpow (θ : ℝ) (ht : 0 < θ) : θ * θ ^ (-2 - 2 * s) = θ ^ (-1 - 2 * s) := by
    rw [show -1 - 2 * s = 1 + (-2 - 2 * s) by ring, Real.rpow_add ht, Real.rpow_one]
  have hup : IsAngularUpperBoundNearZero K s := by
    refine ⟨hb, ε, ⟨hε.1, hεπ⟩, C, ?_, ?_⟩
    · intro θ ht
      simp only [show 3 - 2 = 1 by decide, pow_one]
      calc
        _ ≤ θ * (C * θ ^ (-2 - 2 * s)) :=
          mul_le_mul (Real.sin_lt ht.1).le (hang θ ht).2 (K.ang_nonneg _) ht.1.le
        _ = _ := by rw [mul_left_comm, hpow θ ht.1]
    · simpa only [show 3 - 2 = 1 by decide, pow_one] using hmass ε hε.1
  have hlo (θ : ℝ) (ht : θ ∈ Ioc 0 ε) :
      (2 / Real.pi * c) * θ ^ (-1 - 2 * s) ≤
        Real.sin θ ^ (3 - 2 : ℕ) * K.ang (Real.cos θ) := by
    rw [← hpow θ ht.1, show 3 - 2 = 1 by decide, pow_one]
    calc
      _ = (2 / Real.pi * θ) * (c * θ ^ (-2 - 2 * s)) := by ring
      _ ≤ _ := mul_le_mul (Real.mul_le_sin ht.1.le (ht.2.trans hε.2)) (hang θ ht).1
        (mul_nonneg hc.le (Real.rpow_nonneg ht.1.le _))
        (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.trans hεπ))
  obtain ⟨U, hU⟩ := hup.exists_hasAngularTailBound hs
  exact ⟨U, hU, ε, hε.1, hεπ, 2 / Real.pi * c, by positivity, hlo⟩

/-- The nonisotropic energies of the original and regularized power kernels are comparable under
the nonnegative-speed hypotheses. -/
private theorem exists_nonIsotropicEnergy_regularized_comparable_of_nonneg_speeds
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1) (hγ : -3 < γ)
    (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : Vel 3 → ℝ, Measurable g →
      nonIsotropicEnergy K g ≤ D * nonIsotropicEnergy (K.regularizedPower γ) g ∧
      nonIsotropicEnergy (K.regularizedPower γ) g ≤ D * nonIsotropicEnergy K g := by
  obtain ⟨J, hJ, hcomp⟩ := exists_collisionDifferenceEnergy_add_weighted_regularized_comparable
    K hs hγ hb₀ hfwd hb hmass (fun r hr => hkin r hr.le) hasymp
  obtain ⟨U, hU, ε, hε, hεπ, c, hc', hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  have hγs : -(3 : ℝ) < γ + 2 * s := by linarith
  obtain ⟨A, hA, hAt, hlow⟩ :=
    exists_lintegral_maxwellianDifferenceEnergy_ge hb (by decide) hs.le hε hεπ hc' hlo hkin
  obtain ⟨B, hB, hupp⟩ :=
    hU.exists_lintegral_maxwellianDifferenceEnergy_le hfwd (by decide) hs.le hs' hγs hkin
  obtain ⟨A', hA', hAt', hlow'⟩ :=
    exists_maxwellianDifferenceEnergy_regularizedPower_ge hb (by decide) hs.le hε hεπ hc' hlo
  obtain ⟨B', hB', hupp'⟩ :=
    exists_maxwellianDifferenceEnergy_regularizedPower_le hU hfwd (by decide) hs.le hs' hγs
  let M := max 1 B * J * max 1 A'⁻¹
  let N := max 1 B' * J * max 1 A⁻¹
  have hfin (b a : ℝ≥0∞) (hb' : b ≠ ⊤) (ha : a ≠ 0) :
      max 1 b * J * max 1 a⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (max_lt ENNReal.one_lt_top hb'.lt_top).ne hJ)
      (max_lt ENNReal.one_lt_top (ENNReal.inv_ne_top.mpr ha).lt_top).ne
  refine ⟨max M N, (max_lt (hfin B A' hB hA'.ne').lt_top
    (hfin B' A hB' hA.ne').lt_top).ne, fun g hg => ?_⟩
  rw [nonIsotropicEnergy_eq_add, nonIsotropicEnergy_eq_add]
  have hu₀ := add_le_max_mul_add (X := collisionDifferenceEnergy K g) (hupp g hg)
  have hu₁ := add_le_max_mul_add (X := collisionDifferenceEnergy (K.regularizedPower γ) g)
    (hupp' g hg)
  have hl₀ := add_le_max_mul_add (X := collisionDifferenceEnergy K g)
    (le_inv_mul_of_mul_le hA.ne' hAt (hlow g hg))
  have hl₁ := add_le_max_mul_add (X := collisionDifferenceEnergy (K.regularizedPower γ) g)
    (le_inv_mul_of_mul_le hA'.ne' hAt' (hlow' g hg))
  have hchain {x y z t : ℝ≥0∞} (a b : ℝ≥0∞)
      (h₁ : x ≤ a * y) (h₂ : y ≤ J * z) (h₃ : z ≤ b * t) :
      x ≤ (a * J * b) * t := by
    rw [mul_assoc, mul_assoc]
    exact h₁.trans (mul_le_mul_right (h₂.trans (mul_le_mul_right h₃ J)) a)
  exact ⟨(hchain _ _ hu₀ (hcomp g hg).1 hl₁).trans (mul_le_mul_left (le_max_left M N) _),
    (hchain _ _ hu₁ (hcomp g hg).2 hl₀).trans (mul_le_mul_left (le_max_right M N) _)⟩

/-- AMUXY JFA (2012), Proposition 2.3. The full squared energies for the
original and regularized kinetic powers are comparable. The comparison
holds for measurable inputs, with energies in the extended nonnegative reals.
Only the positive relative speeds enter the kinetic hypothesis. -/
theorem exists_nonIsotropicEnergy_regularized_comparable
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1) (hγ : -3 < γ)
    (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : Vel 3 → ℝ, Measurable g →
      nonIsotropicEnergy K g ≤ D * nonIsotropicEnergy (K.regularizedPower γ) g ∧
      nonIsotropicEnergy (K.regularizedPower γ) g ≤ D * nonIsotropicEnergy K g := by
  let P : CollisionKernel 3 :=
    { K with kin := fun r => |r| ^ γ, kin_nonneg := fun r => Real.rpow_nonneg (abs_nonneg r) _ }
  have hp (r : ℝ) (hr : 0 ≤ r) : P.kin r = r ^ γ := by simp [P, abs_of_nonneg hr]
  have hm : P.collisionMeasure = K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    apply withDensity_congr_ae
    have hne : ∀ᵐ p : Vel 3 × Vel 3 ∂(volume.prod volume), p.1 ≠ p.2 := by
      refine (Measure.ae_prod_iff_ae_ae
        (measurableSet_eq_fun measurable_fst measurable_snd).compl).2 ?_
      exact ae_of_all _ fun v => (Measure.ae_ne volume v).mono fun _ hn => Ne.symm hn
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hne] with x hx
    have hpos : 0 < ‖x.1.1 - x.1.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    simp only [CollisionKernel.B]
    rw [hp _ hpos.le, hkin _ hpos]
  have he (g : Vel 3 → ℝ) : nonIsotropicEnergy P g = nonIsotropicEnergy K g := by
    unfold nonIsotropicEnergy
    rw [hm]
  have hR : P.regularizedPower γ = K.regularizedPower γ := rfl
  obtain ⟨D, hD, h⟩ := exists_nonIsotropicEnergy_regularized_comparable_of_nonneg_speeds
    P hs hs' hγ hb₀ hfwd hb hmass hp hasymp
  exact ⟨D, hD, fun g hg => by simpa only [he, hR] using h g hg⟩

/-- A bounded velocity multiplier with a squared difference controlled by
the truncated displacement preserves the non-isotropic energy up to its
weighted squared L² term. -/
theorem NonCutoff.HasAngularTailBound.exists_nonIsotropicEnergy_mul_le_of_diff_sq
    [NeZero d] {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (hγ : -(d : ℝ) < γ + 2 * s) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) {q : Vel d → ℝ} (hqMeas : Measurable q)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hq : ∀ v, q v ^ 2 ≤ M)
    (hdiff : ∀ v w, (q w - q v) ^ 2 ≤ N * min (‖w - v‖ ^ 2) 1) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : Vel d → ℝ, Measurable g →
      nonIsotropicEnergy K (fun v => q v * g v) ≤
        D * (nonIsotropicEnergy K g +
          ∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)) := by
  obtain ⟨B, hB, hbound⟩ := h.exists_lintegral_min_postVel_mul_stdMaxwellian_le hd hs hγ hkin
  let T := ENNReal.ofReal M
  let U := ENNReal.ofReal N
  have hqM (v : Vel d) : q v ^ 2 ≤ M := hq v
  let D := 2 * T + 2 * U * B
  refine ⟨D, by
    dsimp only [D, T, U]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hB⟩,
    fun g hg => ?_⟩
  let F (x : Z) := ENNReal.ofReal (stdMaxwellian d x.1.2 *
    (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)
  let H (p : (Vel d × Vel d) × (Vel d × Vel d)) := ENNReal.ofReal
    (stdMaxwellian d p.1.2 * min (‖p.2.1 - p.1.1‖ ^ 2) 1 * g p.1.1 ^ 2)
  let G (x : Z) := H (collisionPair x)
  have hF : Measurable F := by simp only [F, stdMaxwellian_def]; fun_prop
  have hH : Measurable H := by simp only [H, stdMaxwellian_def]; fun_prop
  have hG : Measurable G := hH.comp continuous_collisionPair.measurable
  have hpoint (x : Z) :
      ENNReal.ofReal (stdMaxwellian d x.1.2 *
        (q (postVel x.1.1 x.1.2 x.2) * g (postVel x.1.1 x.1.2 x.2) -
          q x.1.1 * g x.1.1) ^ 2) ≤ 2 * (T * F x + U * G x) := by
    let w := postVel x.1.1 x.1.2 x.2
    let μ := stdMaxwellian d x.1.2
    let a₁ := q w * (g w - g x.1.1)
    let a₂ := g x.1.1 * (q w - q x.1.1)
    let R := min (‖w - x.1.1‖ ^ 2) 1
    have hμ₀ : 0 ≤ μ := (stdMaxwellian_pos _).le
    have hR : 0 ≤ R := le_min (sq_nonneg _) zero_le_one
    have he : q w * g w - q x.1.1 * g x.1.1 = a₁ + a₂ := by dsimp [a₁, a₂]; ring
    change ENNReal.ofReal (μ * (q w * g w - q x.1.1 * g x.1.1) ^ 2) ≤ _
    rw [he]
    have h₁ : μ * a₁ ^ 2 ≤ M * (μ * (g w - g x.1.1) ^ 2) := by
      dsimp only [a₁]
      rw [mul_pow, mul_left_comm]
      exact mul_le_mul_of_nonneg_right (hqM w)
        (mul_nonneg hμ₀ (sq_nonneg _))
    have h₂ : μ * a₂ ^ 2 ≤ N * (μ * R * g x.1.1 ^ 2) := by
      have hqdiff : (q w - q x.1.1) ^ 2 ≤ N * R := hdiff x.1.1 w
      dsimp only [a₂]
      rw [mul_pow, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left hqdiff (mul_nonneg hμ₀ (sq_nonneg _))).trans_eq (by ring)
    have hsq : (a₁ + a₂) ^ 2 ≤ 2 * (a₁ ^ 2 + a₂ ^ 2) := by nlinarith [sq_nonneg (a₁ - a₂)]
    have hsum : μ * (a₁ + a₂) ^ 2 ≤ 2 *
        (M * (μ * (g w - g x.1.1) ^ 2) + N * (μ * R * g x.1.1 ^ 2)) := by
      refine (mul_le_mul_of_nonneg_left hsq hμ₀).trans ?_
      rw [mul_left_comm, mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)
    dsimp only [T, U, F, G, H, collisionPair]
    rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul hN,
      ← ENNReal.ofReal_add (mul_nonneg hM (mul_nonneg hμ₀ (sq_nonneg _)))
        (mul_nonneg hN (mul_nonneg (mul_nonneg hμ₀ hR) (sq_nonneg _))),
      show ∀ z : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal z = ENNReal.ofReal (2 * z) from
        fun z => by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]]
    exact ENNReal.ofReal_le_ofReal hsum
  let W := ∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)
  have hGle : (∫⁻ x : Z, G x ∂K.collisionMeasure) ≤ B * W := by
    unfold G
    rw [lintegral_collisionPair_swap_labels K hk h.measurable_ang hH]
    refine le_trans (b := _) (le_of_eq (lintegral_congr fun x => ?_)) (hbound g hg)
    have he := postVel_add_postVelStar x.1.1 x.1.2 (x.2 : Vel d)
    have hsub : postVelStar x.1.1 x.1.2 x.2 - x.1.2 =
        -(postVel x.1.1 x.1.2 x.2 - x.1.1) := by
      calc
        _ = (postVel x.1.1 x.1.2 x.2 + postVelStar x.1.1 x.1.2 x.2) -
            (x.1.1 + x.1.2) - (postVel x.1.1 x.1.2 x.2 - x.1.1) := by abel
        _ = _ := by rw [he, sub_self, zero_sub]
    simp only [H, collisionPair, Prod.swap, hsub, norm_neg]
  have hfirst : collisionDifferenceEnergy K (fun v => q v * g v) ≤
      2 * T * collisionDifferenceEnergy K g + 2 * U * B * W := by
    unfold collisionDifferenceEnergy collisionDifferenceEnergyOn
    simp only [Measure.restrict_univ]
    refine (lintegral_mono hpoint).trans ?_
    have hTF : Measurable fun x => T * F x := measurable_const.mul hF
    have hUG : Measurable fun x => U * G x := measurable_const.mul hG
    have hsum : Measurable fun x => T * F x + U * G x := hTF.add hUG
    change (∫⁻ x : Z, 2 * (T * F x + U * G x) ∂K.collisionMeasure) ≤
      2 * T * (∫⁻ x : Z, F x ∂K.collisionMeasure) + 2 * U * B * W
    rw [lintegral_const_mul _ hsum, lintegral_add_left hTF,
      lintegral_const_mul _ hF, lintegral_const_mul _ hG, mul_add, mul_assoc, mul_assoc, mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right hGle U) 2)
  have hsecond : maxwellianDifferenceEnergy K (fun v => q v * g v) ≤
      T * maxwellianDifferenceEnergy K g := by
    unfold maxwellianDifferenceEnergy
    rw [← lintegral_const_mul _ (by
      simp only [stdMaxwellian_def]
      fun_prop)]
    apply lintegral_mono
    intro x
    dsimp only [T]
    rw [← ENNReal.ofReal_mul hM, mul_pow, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hqM _) (sq_nonneg _))
      (sq_nonneg _))
  rw [nonIsotropicEnergy_eq_add, nonIsotropicEnergy_eq_add]
  calc
    _ ≤ (2 * T * collisionDifferenceEnergy K g + 2 * U * B * W) +
          T * maxwellianDifferenceEnergy K g := add_le_add hfirst hsecond
    _ = 2 * T * collisionDifferenceEnergy K g + T * maxwellianDifferenceEnergy K g +
          2 * U * B * W := add_right_comm _ _ _
    _ ≤ D * (collisionDifferenceEnergy K g + maxwellianDifferenceEnergy K g + W) := by
      rw [mul_add, mul_add]
      exact add_le_add (add_le_add (mul_le_mul_left le_self_add _)
        (mul_le_mul_left ((le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans le_self_add)
          _)) (mul_le_mul_left le_add_self _)

/-- Multiplication by a positive Maxwellian power is bounded in the squared
non-isotropic energy up to a weighted squared L² term. The latter can be
absorbed when the angular kernel has a lower bound near grazing. -/
theorem NonCutoff.HasAngularTailBound.exists_nonIsotropicEnergy_mul_stdMaxwellian_rpow_le
    [NeZero d] {K : CollisionKernel d} {s γ a : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (hγ : -(d : ℝ) < γ + 2 * s) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (ha : 0 < a) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : Vel d → ℝ, Measurable g →
      nonIsotropicEnergy K (fun v => stdMaxwellian d v ^ a * g v) ≤
        D * (nonIsotropicEnergy K g +
          ∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)) := by
  obtain ⟨A, hA, hdiff⟩ := exists_stdMaxwellian_rpow_sub_sq_le_min (d := d) ha
  let m : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  let q (v : Vel d) := stdMaxwellian d v ^ a
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hq (v : Vel d) : 0 ≤ q v := Real.rpow_nonneg (stdMaxwellian_pos v).le _
  have hqle (v : Vel d) : q v ≤ m ^ a := by
    apply Real.rpow_le_rpow (stdMaxwellian_pos v).le _ ha.le
    rw [stdMaxwellian_def]
    exact mul_le_of_le_one_right hm (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖v‖]))
  have hqMeas : Measurable q :=
    (continuous_maxwellian.rpow_const (fun v => Or.inl (stdMaxwellian_pos v).ne')).measurable
  have hqdiff (v w : Vel d) : (q w - q v) ^ 2 ≤
      (A * (2 * m ^ a)) * min (‖w - v‖ ^ 2) 1 := by
    refine (hdiff v w).trans ?_
    let R := min (‖w - v‖ ^ 2) 1
    have hR : 0 ≤ R := le_min (sq_nonneg _) zero_le_one
    calc
      A * R * (q w + q v) ≤ A * R * (2 * m ^ a) :=
        mul_le_mul_of_nonneg_left (by linarith [hqle w, hqle v]) (mul_nonneg hA hR)
      _ = _ := by ring
  exact h.exists_nonIsotropicEnergy_mul_le_of_diff_sq hd hs hγ hk hkin hqMeas
    (sq_nonneg (m ^ a)) (by positivity)
    (fun v => pow_le_pow_left₀ (hq v) (hqle v) 2) hqdiff

/-- Gaussian localization in the non-isotropic energy, as used after
equation (3.6) in AMUXY JFA (2012). The grazing lower bound absorbs
the weighted L² term. -/
theorem NonCutoff.HasAngularTailBound.exists_nonIsotropicEnergy_mul_stdMaxwellian_rpow_le_of_lower
    [NeZero d] {K : CollisionKernel d} {s γ a θ₀ c : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : -(d : ℝ) < γ + 2 * s) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (ha : 0 < a)
    (hθ : 0 < θ₀) (hθπ : θ₀ ≤ Real.pi) (hc : 0 < c)
    (hlo : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : Vel d → ℝ, Measurable g →
      nonIsotropicEnergy K (fun v => stdMaxwellian d v ^ a * g v) ≤
        D * nonIsotropicEnergy K g := by
  obtain ⟨A, hA, hmul⟩ :=
    h.exists_nonIsotropicEnergy_mul_stdMaxwellian_rpow_le hd hs hγ hk hkin ha
  obtain ⟨B, hB, hl2⟩ :=
    exists_lintegral_weighted_sq_le_nonIsotropicEnergy
      h.measurable_ang hd hs₀ hθ hθπ hc hlo hkin
  refine ⟨A * (1 + B), ENNReal.mul_ne_top hA (ENNReal.add_ne_top.mpr ⟨by simp, hB⟩),
    fun g hg => (hmul g hg).trans ?_⟩
  rw [mul_assoc, add_mul, one_mul]
  exact mul_le_mul_right (add_le_add le_rfl (hl2 g hg)) A

end KineticTheory.Boltzmann
