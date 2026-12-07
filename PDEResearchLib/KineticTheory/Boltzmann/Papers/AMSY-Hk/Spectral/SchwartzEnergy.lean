import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.CollisionDifference
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.AngularMoments

/-!
# Schwartz functions have finite collision energy

For a kernel `B = |v - v⋆|^γ b(cos θ)` whose angular part satisfies the tail bound of order `2s`,
`s < 1`, and `γ + 2s ≥ 0`, the collision difference of `(v, v⋆) ↦ q(v⋆) φ(v) + q(v) φ(v⋆)` is
square integrable for Schwartz `q` and `φ`. This makes the Schwartz functions a dense subspace of
the domain of the collision-difference operator, which is the form core of the linearized
operator of AMSY §4.1.

The function `G(v, v⋆) = q(v⋆) φ(v) + q(v) φ(v⋆)` is Lipschitz and decays like a power of the
energy `1 + |v|² + |v⋆|²`, which collisions preserve. So
`|G(v′, v⋆′) - G(v, v⋆)|² ≲ min(|v′ - v|², E^{-2t})`, and the angular minimum moment of the tail
bound (`HasAngularTailBound.lintegral_sphere_min_postVelStar_le`) integrates this against `b`.
The kinetic factor is used only off the diagonal `v = v⋆`, where the collision difference
vanishes anyway.

## Main results

* `memLp_pairDifference_schwartz`: `Δ(q ⊗ φ) ∈ L²(µ_B)` for Schwartz `q`, `φ`.
-/

open MeasureTheory Metric Filter Set PDEResLib
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : ℕ}

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1

/-- Power decay and a Lipschitz bound for a Schwartz function. -/
private theorem exists_schwartz_decay_lipschitz {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : 𝓢(Vel d, F)) (t : ℝ) :
    ∃ A L : ℝ, 0 < A ∧ 0 < L ∧ (∀ v, ‖f v‖ ≤ A * (1 + ‖v‖ ^ 2) ^ (-t)) ∧
      ∀ v w, ‖f v - f w‖ ≤ L * ‖v - w‖ := by
  let N := ⌈t⌉₊
  let A₀ := 2 ^ (2 * N) * (Finset.Iic (2 * N, 0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f
  have hA₀ (v : Vel d) : (1 + ‖v‖) ^ (2 * N) * ‖f v‖ ≤ A₀ := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2 * N, 0)) (k := 2 * N)
      (n := 0) le_rfl le_rfl f v
    rwa [norm_iteratedFDeriv_zero] at h
  let L₀ := SchwartzMap.seminorm ℝ 0 1 f
  have hlip : LipschitzWith ⟨L₀ + 1, by positivity⟩ f := by
    refine lipschitzWith_of_nnnorm_fderiv_le (f.differentiable) fun x => ?_
    have hx := f.norm_iteratedFDeriv_le_seminorm ℝ 1 x
    rw [norm_iteratedFDeriv_one] at hx
    change ‖fderiv ℝ f x‖ ≤ L₀ + 1
    linarith
  refine ⟨A₀ + 1, L₀ + 1, by positivity, by positivity, fun v => ?_, fun v w => ?_⟩
  · have h1 : 1 ≤ 1 + ‖v‖ ^ 2 := le_add_of_nonneg_right (by positivity)
    have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
    have hle : (1 + ‖v‖ ^ 2) ^ t ≤ (1 + ‖v‖) ^ (2 * N) := by
      calc (1 + ‖v‖ ^ 2) ^ t ≤ (1 + ‖v‖ ^ 2) ^ (N : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil t)
        _ = (1 + ‖v‖ ^ 2) ^ N := Real.rpow_natCast _ _
        _ ≤ ((1 + ‖v‖) ^ 2) ^ N := pow_le_pow_left₀ hpos.le (by nlinarith [norm_nonneg v]) N
        _ = (1 + ‖v‖) ^ (2 * N) := by rw [pow_mul]
    rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc ‖f v‖ * (1 + ‖v‖ ^ 2) ^ t ≤ ‖f v‖ * (1 + ‖v‖) ^ (2 * N) :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ ≤ A₀ := by rw [mul_comm]; exact hA₀ v
      _ ≤ A₀ + 1 := by linarith
  · have := hlip.dist_le_mul v w
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this

/-- The energy weight of a pair of velocities. -/
private def energyWeight (v w : Vel d) : ℝ := 1 + ‖v‖ ^ 2 + ‖w‖ ^ 2

/-- `energyWeight v w` is positive. -/
private theorem energyWeight_pos (v w : Vel d) : 0 < energyWeight v w := by
  unfold energyWeight
  positivity

/-- If `‖σ‖ = 1`, then `energyWeight (postVel v w σ) (postVelStar v w σ)` equals `energyWeight v
w`. -/
private theorem energyWeight_post (v w σ : Vel d) (hσ : ‖σ‖ = 1) :
    energyWeight (postVel v w σ) (postVelStar v w σ) = energyWeight v w := by
  unfold energyWeight
  rw [add_assoc, norm_sq_postVel_add hσ, ← add_assoc]

/-- `energyWeight v w` is bounded above by `(1 + ‖v‖ ^ 2) * (1 + ‖w‖ ^ 2)`. -/
private theorem energyWeight_le_mul (v w : Vel d) :
    energyWeight v w ≤ (1 + ‖v‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
  unfold energyWeight
  nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖w‖, mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖w‖)]

/-- Product decay in terms of the conserved energy. -/
private theorem norm_mul_le_energyWeight {q : Vel d → ℝ} {φ : Vel d → ℂ} {A t : ℝ}
    (ht : 0 ≤ t) (hq : ∀ v, ‖q v‖ ≤ A * (1 + ‖v‖ ^ 2) ^ (-t))
    (hφ : ∀ v, ‖φ v‖ ≤ A * (1 + ‖v‖ ^ 2) ^ (-t)) (v w : Vel d) :
    ‖(q w : ℂ) * φ v‖ ≤ A ^ 2 * energyWeight v w ^ (-t) := by
  have hv : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hw : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [norm_mul, Complex.norm_real]
  calc ‖q w‖ * ‖φ v‖ ≤ (A * (1 + ‖w‖ ^ 2) ^ (-t)) * (A * (1 + ‖v‖ ^ 2) ^ (-t)) :=
        mul_le_mul (hq w) (hφ v) (norm_nonneg _) ((norm_nonneg _).trans (hq w))
    _ = A ^ 2 * ((1 + ‖v‖ ^ 2) * (1 + ‖w‖ ^ 2)) ^ (-t) := by
        rw [Real.mul_rpow hv.le hw.le]
        ring
    _ ≤ A ^ 2 * energyWeight v w ^ (-t) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact Real.rpow_le_rpow_of_nonpos (energyWeight_pos v w) (energyWeight_le_mul v w)
          (by linarith)

/-- The pointwise bound `|ΔG|² ≤ (4AL)² min(|v′ - v|², r²)`, `r = (A / L) E^{-t}`. -/
private theorem norm_pairDifference_sq_le {q : Vel d → ℝ} {φ : Vel d → ℂ} {A L t : ℝ}
    (hA : 0 < A) (hL : 0 < L) (ht : 0 ≤ t)
    (hq : ∀ v, ‖q v‖ ≤ A * (1 + ‖v‖ ^ 2) ^ (-t))
    (hφ : ∀ v, ‖φ v‖ ≤ A * (1 + ‖v‖ ^ 2) ^ (-t))
    (hqL : ∀ v w, ‖q v - q w‖ ≤ L * ‖v - w‖) (hφL : ∀ v w, ‖φ v - φ w‖ ≤ L * ‖v - w‖)
    (x : Z) :
    ‖pairDifference q φ x‖ ^ 2 ≤ (4 * A * L) ^ 2 *
      min (‖postVelStar (x.1.1 - x.1.2) 0 x.2‖ ^ 2)
        ((A / L * energyWeight x.1.1 x.1.2 ^ (-t)) ^ 2) := by
  obtain ⟨⟨v, w⟩, σ⟩ := x
  have hσ : ‖(σ : Vel d)‖ = 1 := norm_eq_of_mem_sphere σ
  set v' := postVel v w σ
  set w' := postVelStar v w σ
  set δ := ‖postVelStar (v - w) 0 σ‖
  set E := energyWeight v w
  have hδv : ‖v' - v‖ = δ := by
    rw [show v' - v = postVel v w σ - v from rfl, postVel_sub_self_eq_neg, norm_neg]
  have hδw : ‖w' - w‖ = δ := by
    rw [show w' - w = postVelStar v w σ - w from rfl, postVelStar_sub_self, norm_neg, hδv]
  have hBq (u : Vel d) : ‖q u‖ ≤ A := (hq u).trans (mul_le_of_le_one_right hA.le
    (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity))
      (by linarith)))
  have hBφ (u : Vel d) : ‖φ u‖ ≤ A := (hφ u).trans (mul_le_of_le_one_right hA.le
    (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity))
      (by linarith)))
  have hterm (a b a' b' : Vel d) (ha : ‖a' - a‖ = δ) (hb : ‖b' - b‖ = δ) :
      ‖(q b' : ℂ) * φ a' - (q b : ℂ) * φ a‖ ≤ 2 * A * L * δ := by
    have he : (q b' : ℂ) * φ a' - (q b : ℂ) * φ a =
        (q b' : ℂ) * (φ a' - φ a) + ((q b' - q b : ℝ) : ℂ) * φ a := by
      push_cast
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    have h1 : ‖q b'‖ * ‖φ a' - φ a‖ ≤ A * (L * δ) :=
      mul_le_mul (hBq b') (ha ▸ hφL a' a) (norm_nonneg _) hA.le
    have h2 : ‖q b' - q b‖ * ‖φ a‖ ≤ (L * δ) * A :=
      mul_le_mul (hb ▸ hqL b' b) (hBφ a) (norm_nonneg _) (by positivity)
    linarith
  have hlip : ‖pairDifference q φ ((v, w), σ)‖ ≤ 4 * A * L * δ := by
    have he : pairDifference q φ ((v, w), σ) =
        ((q w' : ℂ) * φ v' - (q w : ℂ) * φ v) + ((q v' : ℂ) * φ w' - (q v : ℂ) * φ w) := by
      simp only [pairDifference, v', w']
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    linarith [hterm v w v' w' hδv hδw, hterm w v w' v' hδw hδv]
  have hdec : ‖pairDifference q φ ((v, w), σ)‖ ≤ 4 * A ^ 2 * E ^ (-t) := by
    have hE' : energyWeight v' w' = E := energyWeight_post v w σ hσ
    have hE'' : energyWeight w' v' = E := by
      rw [← hE']
      unfold energyWeight
      ring
    have hE''' : energyWeight w v = E := by
      unfold E energyWeight
      ring
    have h1 := norm_mul_le_energyWeight ht hq hφ v' w'
    have h2 := norm_mul_le_energyWeight ht hq hφ w' v'
    have h3 := norm_mul_le_energyWeight ht hq hφ v w
    have h4 := norm_mul_le_energyWeight ht hq hφ w v
    rw [hE'] at h1
    rw [hE''] at h2
    rw [hE'''] at h4
    simp only [pairDifference]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_
    change ‖(q w' : ℂ) * φ v'‖ + ‖(q v' : ℂ) * φ w'‖ + (‖(q w : ℂ) * φ v‖ + ‖(q v : ℂ) * φ w‖)
      ≤ _
    linarith
  have hpos : 0 ≤ ‖pairDifference q φ ((v, w), σ)‖ := norm_nonneg _
  have hEt : 0 ≤ E ^ (-t) := Real.rpow_nonneg (energyWeight_pos v w).le _
  rcases le_total δ (A / L * E ^ (-t)) with hδr | hδr
  · rw [min_eq_left (pow_le_pow_left₀ (norm_nonneg _) hδr 2)]
    calc ‖pairDifference q φ ((v, w), σ)‖ ^ 2 ≤ (4 * A * L * δ) ^ 2 :=
          pow_le_pow_left₀ hpos hlip 2
      _ = _ := by ring
  · rw [min_eq_right (pow_le_pow_left₀ (by positivity) hδr 2)]
    calc ‖pairDifference q φ ((v, w), σ)‖ ^ 2 ≤ (4 * A ^ 2 * E ^ (-t)) ^ 2 :=
          pow_le_pow_left₀ hpos hdec 2
      _ = (4 * A * L) ^ 2 * (A / L * E ^ (-t)) ^ 2 := by field_simp
/-- The kernel with kinetic factor `|r|^γ` and the angular part of `K`. -/
private def powerKernel (K : CollisionKernel d) (γ : ℝ) : CollisionKernel d where
  kin r := |r| ^ γ
  ang := K.ang
  kin_nonneg r := Real.rpow_nonneg (abs_nonneg r) γ
  ang_nonneg := K.ang_nonneg

/-- The collision measure ignores the kinetic factor on the diagonal `v = v⋆`. -/
private theorem collisionMeasure_eq_powerKernel [NeZero d] {K : CollisionKernel d} {γ : ℝ}
    (hk : ∀ r > 0, K.kin r = r ^ γ) : K.collisionMeasure = (powerKernel K γ).collisionMeasure := by
  have hset : MeasurableSet {p : Vel d × Vel d | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hp : ∀ᵐ p : Vel d × Vel d ∂(volume.prod volume), p.1 ≠ p.2 := by
    rw [Measure.ae_prod_iff_ae_ae hset]
    exact ae_of_all _ fun v => by
      filter_upwards [(volume : Measure (Vel d)).ae_ne v] with w hw
      exact Ne.symm hw
  unfold CollisionKernel.collisionMeasure
  apply withDensity_congr_ae
  filter_upwards [Measure.ae_prod_iff_ae_ae (hset.preimage measurable_fst) |>.mpr
    (hp.mono fun p hp => ae_of_all (sphereMeasure d) fun _ => hp)] with x hx
  have hz : 0 < ‖x.1.1 - x.1.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  simp only [CollisionKernel.B, powerKernel, hk _ hz, abs_of_pos hz]

/-- `pairDifference q φ ((v, v), σ)` vanishes. -/
private theorem pairDifference_diag (q : Vel d → ℝ) (φ : Vel d → ℂ) (v : Vel d)
    (σ : sphere (0 : Vel d) 1) : pairDifference q φ ((v, v), σ) = 0 := by
  have h1 : postVel v v σ = v := by simp [postVel, ← two_smul ℝ v, smul_smul]
  have h2 : postVelStar v v σ = v := by simp [postVelStar, ← two_smul ℝ v, smul_smul]
  simp only [pairDifference, h1, h2, sub_self]

/-- The real inequality behind the angular integration:
`‖z‖^{γ+2s} r^{2-2s} ≲ (1 + |v|²)^{-b/2} (1 + |v⋆|²)^{-b/2}` for `r = (A / L) E^{-t}` and
`t (2 - 2s) = b + (γ + 2s) / 2`. -/
private theorem rpow_mul_rpow_le {v w : Vel d} {γ s A L b t : ℝ} (hz : v ≠ w)
    (ha : 0 ≤ γ + 2 * s) (hA : 0 < A) (hL : 0 < L) (hb : 0 ≤ b)
    (htb : t * (2 - 2 * s) = b + (γ + 2 * s) / 2) :
    ‖v - w‖ ^ γ * ((A / L * energyWeight v w ^ (-t)) ^ (2 - 2 * s) * ‖v - w‖ ^ (2 * s)) ≤
      2 ^ ((γ + 2 * s) / 2) * (A / L) ^ (2 - 2 * s) *
        ((1 + ‖v‖ ^ 2) ^ (-b / 2) * (1 + ‖w‖ ^ 2) ^ (-b / 2)) := by
  set a := γ + 2 * s
  set E := energyWeight v w
  have hE : 0 < E := energyWeight_pos v w
  have hzpos : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hAL : 0 < A / L := div_pos hA hL
  have hz2 : ‖v - w‖ ^ 2 ≤ 2 * E := by
    have h := norm_sub_le v w
    unfold E energyWeight
    nlinarith [norm_nonneg v, norm_nonneg w, sq_nonneg (‖v‖ - ‖w‖)]
  have hza : ‖v - w‖ ^ a ≤ 2 ^ (a / 2) * E ^ (a / 2) := by
    have he : ‖v - w‖ ^ a = (‖v - w‖ ^ 2) ^ (a / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hzpos.le]
      norm_num
      ring_nf
    rw [he, ← Real.mul_rpow (by norm_num) hE.le]
    exact Real.rpow_le_rpow (by positivity) hz2 (by linarith)
  have hEb : E ^ (-b) ≤ (1 + ‖v‖ ^ 2) ^ (-b / 2) * (1 + ‖w‖ ^ 2) ^ (-b / 2) := by
    have hprod : (1 + ‖v‖ ^ 2) * (1 + ‖w‖ ^ 2) ≤ E ^ 2 := by
      unfold E energyWeight
      nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖w‖, mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖w‖)]
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    calc E ^ (-b) = (E ^ 2) ^ (-b / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hE.le]
          norm_num
          ring_nf
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) hprod (by linarith)
  have hsplit : ‖v - w‖ ^ γ * ((A / L * E ^ (-t)) ^ (2 - 2 * s) * ‖v - w‖ ^ (2 * s)) =
      (A / L) ^ (2 - 2 * s) * (‖v - w‖ ^ a * E ^ (-(t * (2 - 2 * s)))) := by
    rw [Real.mul_rpow hAL.le (Real.rpow_nonneg hE.le _), ← Real.rpow_mul hE.le,
      show a = γ + 2 * s from rfl, Real.rpow_add hzpos]
    ring_nf
  rw [hsplit, htb]
  calc (A / L) ^ (2 - 2 * s) * (‖v - w‖ ^ a * E ^ (-(b + a / 2)))
      ≤ (A / L) ^ (2 - 2 * s) * ((2 ^ (a / 2) * E ^ (a / 2)) * E ^ (-(b + a / 2))) := by
        gcongr
    _ = 2 ^ (a / 2) * (A / L) ^ (2 - 2 * s) * E ^ (-b) := by
        rw [mul_assoc (2 ^ (a / 2)), ← Real.rpow_add hE]
        ring_nf
    _ ≤ _ := by gcongr

/-- **Schwartz functions have finite collision energy.** For a kernel with kinetic factor
`|z|^γ` (off the diagonal), the angular tail bound of order `2s`, `s < 1`, and `γ + 2s ≥ 0`, the
collision difference of `q ⊗ φ` is square integrable for Schwartz `q` and `φ`. No lower bound
on the kernel is used. -/
theorem memLp_pairDifference_schwartz {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ) (q : 𝓢(Vel d, ℝ))
    (φ : 𝓢(Vel d, ℂ)) : MemLp (pairDifference q φ) 2 K.collisionMeasure := by
  haveI : NeZero d := ⟨by omega⟩
  set a := γ + 2 * s
  set b : ℝ := d + 1
  set t := (b + a / 2) / (2 - 2 * s)
  have h2s : 0 < 2 - 2 * s := by linarith
  have htb : t * (2 - 2 * s) = b + a / 2 := div_mul_cancel₀ _ h2s.ne'
  have ht : 0 ≤ t := div_nonneg (by positivity) h2s.le
  obtain ⟨A₁, L₁, hA₁, hL₁, hq, hqL⟩ := exists_schwartz_decay_lipschitz q t
  obtain ⟨A₂, L₂, hA₂, hL₂, hφ, hφL⟩ := exists_schwartz_decay_lipschitz φ t
  set A := max A₁ A₂
  set L := max L₁ L₂
  have hA : 0 < A := lt_max_of_lt_left hA₁
  have hL : 0 < L := lt_max_of_lt_left hL₁
  have hq' (v : Vel d) : ‖q v‖ ≤ A * (1 + ‖v‖ ^ 2) ^ (-t) :=
    (hq v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hφ' (v : Vel d) : ‖φ v‖ ≤ A * (1 + ‖v‖ ^ 2) ^ (-t) :=
    (hφ v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hqL' (v w : Vel d) : ‖q v - q w‖ ≤ L * ‖v - w‖ :=
    (hqL v w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hφL' (v w : Vel d) : ‖φ v - φ w‖ ≤ L * ‖v - w‖ :=
    (hφL v w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  set c := NonCutoff.angularMomentConst d s
  have hc : 0 ≤ c := NonCutoff.angularMomentConst_nonneg hs
  set K₀ : ℝ := (C : ℝ) * (4 * A * L) ^ 2 * c * (2 ^ (a / 2) * (A / L) ^ (2 - 2 * s))
  have hK₀ : 0 ≤ K₀ := by positivity
  let W (u : Vel d) : ℝ := (1 + ‖u‖ ^ 2) ^ (-b / 2)
  let J := powerKernel K γ
  have hJk : Measurable J.kin := continuous_abs.measurable.pow_const γ
  have hJb : Measurable J.ang := h.measurable_ang
  let D : Z → ℝ≥0∞ := fun x => ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2)
  have hD : Measurable D := (J.measurable_B_comp hJk hJb (by fun_prop) (by fun_prop)).ennreal_ofReal
  let F : Z → ℝ≥0∞ := fun x => ‖pairDifference (⇑q) (⇑φ) x‖ₑ ^ 2
  -- the angular integral at fixed velocities
  have hσ (v w : Vel d) : ∫⁻ σ, D ((v, w), σ) * F ((v, w), σ) ∂sphereMeasure d ≤
      ENNReal.ofReal (K₀ * (W v * W w)) := by
    rcases eq_or_ne v w with rfl | hvw
    · simp only [F, pairDifference_diag, enorm_zero]
      simp
    have hz : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvw)
    have hpt (σ : sphere (0 : Vel d) 1) : D ((v, w), σ) * F ((v, w), σ) ≤
        ENNReal.ofReal (‖v - w‖ ^ γ * (4 * A * L) ^ 2) *
          ENNReal.ofReal (K.ang (⟪v - w, (σ : Vel d)⟫ / ‖v - w‖) *
            min (‖postVelStar (v - w) 0 σ‖ ^ 2)
              ((A / L * energyWeight v w ^ (-t)) ^ 2)) := by
      have hF : F ((v, w), σ) ≤ ENNReal.ofReal ((4 * A * L) ^ 2 *
          min (‖postVelStar (v - w) 0 σ‖ ^ 2) ((A / L * energyWeight v w ^ (-t)) ^ 2)) := by
        simp only [F]
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal
          (norm_pairDifference_sq_le hA hL ht hq' hφ' hqL' hφL' ((v, w), σ))
      have hDe : D ((v, w), σ) = ENNReal.ofReal (‖v - w‖ ^ γ *
          K.ang (⟪v - w, (σ : Vel d)⟫ / ‖v - w‖)) := by
        simp only [D, J, CollisionKernel.B, powerKernel, abs_norm]
      rw [hDe, ← ENNReal.ofReal_mul (by positivity)]
      refine (mul_le_mul_right hF _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (K.ang_nonneg _))]
      congr 1
      ring
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (h.lintegral_sphere_min_postVelStar_le hd hs (v - w)
      (r := A / L * energyWeight v w ^ (-t))
      (mul_pos (div_pos hA hL) (Real.rpow_pos_of_pos (energyWeight_pos v w) _))) _).trans ?_
    rw [mul_left_comm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr := rpow_mul_rpow_le hvw hγ hA hL (by positivity) htb
    calc (C : ℝ) * (‖v - w‖ ^ γ * (4 * A * L) ^ 2 *
          (c * (A / L * energyWeight v w ^ (-t)) ^ (2 - 2 * s) * ‖v - w‖ ^ (2 * s)))
        = (C : ℝ) * (4 * A * L) ^ 2 * c * (‖v - w‖ ^ γ *
          ((A / L * energyWeight v w ^ (-t)) ^ (2 - 2 * s) * ‖v - w‖ ^ (2 * s))) := by ring
      _ ≤ (C : ℝ) * (4 * A * L) ^ 2 * c * (2 ^ (a / 2) * (A / L) ^ (2 - 2 * s) *
          ((1 + ‖v‖ ^ 2) ^ (-b / 2) * (1 + ‖w‖ ^ 2) ^ (-b / 2))) := by gcongr
      _ = K₀ * (W v * W w) := by simp only [K₀, W]; ring
  -- the full integral
  have hW0 (u : Vel d) : 0 ≤ W u := Real.rpow_nonneg (by positivity) _
  have hWm : Measurable fun u => ENNReal.ofReal (W u) :=
    ((measurable_const.add (measurable_norm.pow_const 2)).pow_const _).ennreal_ofReal
  have hW : ∫⁻ u, ENNReal.ofReal (W u) < ⊤ := by
    have hi : Integrable W := integrable_rpow_neg_one_add_norm_sq (by
      rw [finrank_euclideanSpace_fin]
      simp [b])
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hW0)).1 hi.2
  have hmeas : Measurable (pairDifference (⇑q) (⇑φ)) :=
    measurable_pairDifference q.continuous.measurable φ.continuous.measurable
  rw [collisionMeasure_eq_powerKernel hk]
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hfin : ∫⁻ x, F x ∂J.collisionMeasure < ⊤ := by
    calc ∫⁻ x, F x ∂J.collisionMeasure
        ≤ ∫⁻ x, (D * F) x ∂((volume.prod volume).prod (sphereMeasure d)) :=
          lintegral_withDensity_le_lintegral_mul _ hD F
      _ ≤ ∫⁻ p, ∫⁻ σ, D (p, σ) * F (p, σ) ∂sphereMeasure d ∂(volume.prod volume) :=
          lintegral_prod_le _
      _ ≤ ∫⁻ v, ∫⁻ w, ∫⁻ σ, D ((v, w), σ) * F ((v, w), σ) ∂sphereMeasure d :=
          lintegral_prod_le _
      _ ≤ ∫⁻ v, ∫⁻ w, ENNReal.ofReal K₀ * ENNReal.ofReal (W v) * ENNReal.ofReal (W w) := by
          refine lintegral_mono fun v => lintegral_mono fun w => (hσ v w).trans_eq ?_
          rw [ENNReal.ofReal_mul hK₀, ENNReal.ofReal_mul (hW0 v), mul_assoc]
      _ = ENNReal.ofReal K₀ * (∫⁻ u, ENNReal.ofReal (W u)) * ∫⁻ u, ENNReal.ofReal (W u) := by
          simp_rw [lintegral_const_mul _ hWm]
          rw [lintegral_mul_const _ (hWm.const_mul _), lintegral_const_mul _ hWm]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW) hW
  have h2 : eLpNorm (pairDifference (⇑q) (⇑φ)) 2 J.collisionMeasure ^ 2 < ⊤ := by
    rw [eLpNorm_two_sq]
    exact hfin
  refine lt_top_iff_ne_top.2 fun htop => ?_
  rw [htop] at h2
  simp at h2

end KineticTheory.Boltzmann.AMSY
