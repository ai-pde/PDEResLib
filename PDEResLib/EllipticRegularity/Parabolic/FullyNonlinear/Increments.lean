import PDEResLib.EllipticRegularity.Foundations.Mechanisms.DifferenceBootstrap
import PDEResLib.EllipticRegularity.Parabolic.FullyNonlinear.Difference
import PDEResLib.EllipticRegularity.Parabolic.Viscosity.KrylovSafonov

/-!
# Increments of solutions of fully nonlinear parabolic equations

Let `u` be a viscosity solution of `F(D²u) − ∂ₜu = f`, where `F` is uniformly elliptic and `f` is
Lipschitz. The increments of `u` in space, and the increments towards the past in time, satisfy the
Pucci inequalities. The Krylov–Safonov estimate for the increments shows that `u` is Lipschitz in
space and in time, and that the difference quotients satisfy a uniform Hölder estimate.
 Both kinds of increments are treated together, as shifts `z ↦ z + e h` by the vectors `h` of a
normed space. The parabolic distance of `z` and `z + e h` is `‖h‖^θ`, with `θ = 1` for space and
`θ = 1/2` for time.

## Main definitions

* `IsParabolicLipschitzData`: the data of the interior estimates.
* `IsBackwardShift`: shifts in space and shifts towards the past.

## Main results

* `exists_holder_of_isParabolicPucci_bounded`: the Hölder estimate for bounded right-hand sides.
* `exists_increment_bounds`: the bounds for the increments.

## References

* L. Wang, *On the regularity theory of fully nonlinear parabolic equations: II*, Comm. Pure Appl.
  Math. 45 (1992), 141–178.
-/

open Metric Filter Topology PDEResLib Set MeasureTheory

noncomputable section

namespace EllipticRegularity.Parabolic

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {lam Lam : ℝ} {F : Matrix (Fin d) (Fin d) ℝ → ℝ} {f u : ℝ × (𝔼 d) → ℝ}

/-- An earlier point at a small parabolic distance lies in the backward cylinder. -/
theorem mem_cylinder_of_parabolicDist_lt {z w : ℝ × 𝔼 d} {r : ℝ} (hwz : w.1 ≤ z.1)
    (h : parabolicDist z w < r) : w ∈ cylinder z r := by
  have h1 := (abs_le.1 (abs_sub_le_sq_parabolicDist z w)).2
  have h2 := parabolicDist_nonneg z w
  refine ⟨⟨by nlinarith, hwz⟩, ?_⟩
  rw [mem_ball, dist_comm]
  exact (le_max_right _ _).trans_lt h

/-- **The interior Hölder estimate for a bounded right-hand side.** -/
theorem exists_holder_of_isParabolicPucci_bounded (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (u f : ℝ × (𝔼 d) → ℝ) (M N : ℝ) (z₀ : ℝ × 𝔼 d) (R : ℝ), 0 < R →
      0 ≤ N → IsParabolicPucciSub lam Lam f (cylinder z₀ R) u →
      IsParabolicPucciSuper lam Lam f (cylinder z₀ R) u → ContinuousOn f (cylinder z₀ R) →
      (∀ z ∈ cylinder z₀ R, |f z| ≤ N) → (∀ z ∈ cylinder z₀ R, |u z| ≤ M) →
      ∀ z ∈ cylinder z₀ (R / 2), ∀ w ∈ cylinder z₀ (R / 2),
        |u z - u w| ≤ C * (parabolicDist z w / R) ^ α * (M + R ^ 2 * N) := by
  obtain ⟨α, C, hα, hC, hmain⟩ := exists_holder_of_isParabolicPucci (d := d) hd hl hlL
  set ω : ℝ := (volume (ball (0 : 𝔼 d) 1)).toReal with hω
  set V : ℝ := ω ^ (1 / (d + 1) : ℝ) with hV
  refine ⟨α, C * (1 + V), hα, by positivity,
    fun u f M N z₀ R hR hN hsub hsup hf hfN hM z hz w hw ↦ ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z₀ (mem_cylinder_self z₀ hR))
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  have hvol : volume (cylinder z₀ R) = ENNReal.ofReal (R ^ (d + 2) * ω) := by
    rw [cylinder, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
      Measure.addHaar_ball volume _ hR.le, finrank_euclideanSpace_fin,
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : 𝔼 d)) (r := 1)).ne,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by simpa using sq_nonneg R)]
    congr 1
    ring
  have hcm : MeasurableSet (cylinder z₀ R) := measurableSet_Ioc.prod measurableSet_ball
  have hfm : AEStronglyMeasurable f (volume.restrict (cylinder z₀ R)) := hf.aestronglyMeasurable hcm
  have hnorm : eLpNorm f (d + 1 : ℕ) (volume.restrict (cylinder z₀ R)) ≤
      ENNReal.ofReal ((R ^ (d + 2) * ω) ^ (1 / (d + 1) : ℝ) * N) := by
    refine (eLpNorm_le_of_ae_bound (C := N) hfm ((ae_restrict_iff' hcm).2
      (ae_of_all _ fun y hy ↦ hfN y hy))).trans (le_of_eq ?_)
    rw [Measure.restrict_apply_univ, hvol, ENNReal.toReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    push_cast
    rw [one_div]
  have h1 := hmain u f _ M z₀ R hR (by positivity) hsub hsup hf hnorm hM z hz w hw
  have h2 : R ^ (d / (d + 1) : ℝ) * ((R ^ (d + 2) * ω) ^ (1 / (d + 1) : ℝ) * N) =
      V * (R ^ 2 * N) := by
    have h3 : R ^ (d / (d + 1) : ℝ) * (R ^ (d + 2)) ^ (1 / (d + 1) : ℝ) = R ^ 2 := by
      rw [← Real.rpow_natCast R (d + 2), ← Real.rpow_mul hR.le, ← Real.rpow_add hR,
        ← Real.rpow_natCast R 2]
      congr 1
      push_cast
      field_simp
      ring
    rw [Real.mul_rpow (by positivity) (by positivity), ← hV, ← h3]
    ring
  rw [h2] at h1
  refine h1.trans ?_
  have hV0 : 0 ≤ V := by positivity
  have hD : 0 ≤ parabolicDist z w := parabolicDist_nonneg z w
  have h3 : M + V * (R ^ 2 * N) ≤ (1 + V) * (M + R ^ 2 * N) := by
    have : 0 ≤ V * M := by positivity
    have : 0 ≤ R ^ 2 * N := by positivity
    linarith
  calc _ ≤ C * (parabolicDist z w / R) ^ α * ((1 + V) * (M + R ^ 2 * N)) := by gcongr
    _ = _ := by ring

/-- The data of the interior estimates: a viscosity solution of `F(D²u) − ∂ₜu = f` in the unit
cylinder with `|u| ≤ M`, where `F` is uniformly elliptic and `f` is Lipschitz with the constant `N`.
-/
structure IsParabolicLipschitzData (lam Lam : ℝ) (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (f u : ℝ × (𝔼 d) → ℝ) (M N : ℝ) : Prop where
  /-- The operator is uniformly elliptic. -/
  elliptic : IsUniformlyElliptic lam Lam F
  /-- The function is a viscosity solution in the unit cylinder. -/
  solution : IsParabolicViscositySolution F f (cylinder 0 1) u
  /-- The bound of the solution. -/
  bound : ∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, |u z| ≤ M
  /-- The Lipschitz constant is nonnegative. -/
  nonneg : 0 ≤ N
  /-- The Lipschitz bound of the right-hand side. -/
  lipschitz : ∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, ∀ w ∈ cylinder (0 : ℝ × 𝔼 d) 1,
    |f z - f w| ≤ N * ‖z - w‖

/-- The right-hand side is continuous. -/
theorem IsParabolicLipschitzData.continuousOn {M N : ℝ}
    (h : IsParabolicLipschitzData lam Lam F f u M N) : ContinuousOn f (cylinder 0 1) := by
  have h1 : LipschitzOnWith N.toNNReal f (cylinder 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ h.nonneg, Real.dist_eq, dist_eq_norm]
    exact h.lipschitz x hx y hy
  exact h1.continuousOn

/-- The vectors `e h` are **backward shifts** with the exponent `θ`: they do not point to the
future, they have the norm of `h`, and they move points by the parabolic distance `‖h‖^θ`. -/
structure IsBackwardShift {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (e : G → ℝ × 𝔼 d)
    (θ : ℝ) : Prop where
  /-- The exponent is positive. -/
  pos : 0 < θ
  /-- The shifts do not point to the future. -/
  time_nonpos : ∀ h, (e h).1 ≤ 0
  /-- The shift by `2h` is the shift by `h` taken twice. -/
  two_smul : ∀ h, e ((2 : ℝ) • h) = e h + e h
  /-- The norm of the shift. -/
  norm_eq : ∀ h, ‖e h‖ = ‖h‖
  /-- The parabolic distance of a point and the shifted point. -/
  dist_eq : ∀ z h, parabolicDist z (z + e h) = ‖h‖ ^ θ

/-- Shifts in space. -/
theorem isBackwardShift_space : IsBackwardShift (fun h : 𝔼 d ↦ ((0, h) : ℝ × 𝔼 d)) 1 where
  pos := one_pos
  time_nonpos := fun _ ↦ le_rfl
  two_smul := fun h ↦ by
    ext1
    · simp
    · exact _root_.two_smul ℝ h
  norm_eq := fun h ↦ by simp [Prod.norm_def]
  dist_eq := fun z h ↦ by simp [parabolicDist]

/-- Shifts in time towards the past. -/
theorem isBackwardShift_time : IsBackwardShift (fun h : ℝ ↦ ((-|h|, 0) : ℝ × 𝔼 d)) (1 / 2) where
  pos := by norm_num
  time_nonpos := fun h ↦ neg_nonpos.2 (abs_nonneg h)
  two_smul := fun h ↦ by
    ext1
    · simp only [smul_eq_mul, abs_mul, Prod.mk_add_mk]
      norm_num
      ring
    · simp
  norm_eq := fun h ↦ by simp [Prod.norm_def]
  dist_eq := fun z h ↦ by
    rw [← Real.sqrt_eq_rpow]
    simp [parabolicDist, Real.sqrt_nonneg]

/-- The sets `(−r, 0] × B_r`. -/
def pastBox (d : ℕ) (r : ℝ) : Set (ℝ × 𝔼 d) := Ioc (-r) 0 ×ˢ ball 0 r

/-- The largest of the sets is the unit cylinder. -/
theorem pastBox_one : pastBox d 1 = cylinder 0 1 := by
  simp [pastBox, cylinder]

/-- The sets increase. -/
theorem pastBox_subset {r s : ℝ} (hrs : r ≤ s) : pastBox d r ⊆ pastBox d s :=
  Set.prod_mono (Ioc_subset_Ioc (by linarith) le_rfl) (ball_subset_ball hrs)

/-- Backward cylinders with small radii are contained in the larger sets. -/
theorem cylinder_subset_pastBox {r s ρ : ℝ} {z : ℝ × 𝔼 d} (hz : z ∈ pastBox d r) (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hs : r + ρ ≤ s) : cylinder z ρ ⊆ pastBox d s := by
  refine Set.prod_mono (Ioc_subset_Ioc ?_ hz.1.2) (ball_subset_ball' ?_)
  · nlinarith [hz.1.1]
  · linarith [mem_ball.1 hz.2]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {e : G → ℝ × 𝔼 d} {θ : ℝ}

/-- Backward shifts lead to the larger sets. -/
theorem IsBackwardShift.add_mem (he : IsBackwardShift e θ) {r s : ℝ} {z : ℝ × 𝔼 d}
    (hz : z ∈ pastBox d r) {h : G} (hh : ‖h‖ ≤ s - r) : z + e h ∈ pastBox d s := by
  have h1 := he.norm_eq h
  have h2 : |(e h).1| ≤ ‖h‖ := h1 ▸ norm_fst_le (e h)
  have h3 : ‖(e h).2‖ ≤ ‖h‖ := h1 ▸ norm_snd_le (e h)
  have h4 := mem_ball_zero_iff.1 hz.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Prod.fst_add]
    linarith [hz.1.1, (abs_le.1 h2).1]
  · rw [Prod.fst_add]
    linarith [hz.1.2, he.time_nonpos h]
  · rw [mem_ball_zero_iff, Prod.snd_add]
    linarith [norm_add_le z.2 (e h).2]

/-- **The Hölder estimate for the increments** of a viscosity solution. -/
theorem exists_holder_increment (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ) (f u : ℝ × (𝔼 d) → ℝ)
      (M N : ℝ), IsParabolicLipschitzData lam Lam F f u M N →
      ∀ (p : ℝ × 𝔼 d) (y : ℝ × 𝔼 d) (ρ A : ℝ), 0 < ρ → ρ ≤ 1 → cylinder y ρ ⊆ pastBox d 1 →
      (∀ z ∈ cylinder y ρ, z + p ∈ pastBox d 1) → (∀ z ∈ cylinder y ρ, |u (z + p) - u z| ≤ A) →
      ∀ z ∈ cylinder y (ρ / 2), ∀ w ∈ cylinder y (ρ / 2),
        |u (z + p) - u z - (u (w + p) - u w)| ≤
          C * (parabolicDist z w / ρ) ^ α * (A + N * ‖p‖) := by
  obtain ⟨α, C, hα, hC, hmain⟩ := exists_holder_of_isParabolicPucci_bounded (d := d) hd hl hlL
  refine ⟨α, C, hα, hC, fun F f u M N hdata p y ρ A hρ hρ1 hy hyp hA z hz w hw ↦ ?_⟩
  rw [pastBox_one] at hy hyp
  have hN := hdata.nonneg
  obtain ⟨h1, h2⟩ := hdata.solution.isParabolicPucci_increment hdata.elliptic hl.le hlL
    hdata.continuousOn (isPastOpen_cylinder y ρ) hy hyp
  have h3 := hmain _ _ A (N * ‖p‖) y ρ hρ (by positivity) h1 h2
    ((hdata.continuousOn.comp (by fun_prop) hyp).sub (hdata.continuousOn.mono hy))
    (fun q hq ↦ by simpa using hdata.lipschitz _ (hyp q hq) _ (hy hq)) hA z hz w hw
  have hD : 0 ≤ parabolicDist z w := parabolicDist_nonneg z w
  have h4 : ρ ^ 2 * (N * ‖p‖) ≤ 1 * (N * ‖p‖) := by
    gcongr
    exact pow_le_one₀ hρ.le hρ1
  rw [one_mul] at h4
  exact h3.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- The second differences of a solution satisfy the assumptions of the bootstrap argument. -/
theorem exists_secondDifferenceData (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    (he : IsBackwardShift e θ) :
    ∃ α κ C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ) (f u : ℝ × (𝔼 d) → ℝ)
      (M N : ℝ), IsParabolicLipschitzData lam Lam F f u M N →
      SecondDifferenceData α κ C u (fun z h ↦ z + e h) (pastBox d) M N := by
  obtain ⟨α, C, hα, hC, hinc⟩ := exists_holder_increment (d := d) hd hl hlL
  have hθ := he.pos
  refine ⟨θ * α, α, (C + 2) * 4 ^ α, by positivity, by positivity, fun F f u M N hdata ↦
    { nonneg := hdata.nonneg
      mono := fun r s _ hrs _ ↦ pastBox_subset hrs
      shift_mem := fun r s _ _ x hx h hh ↦ he.add_mem hx hh.le
      shift_shift := fun x h ↦ by rw [he.two_smul, add_assoc]
      bound := fun x hx ↦ hdata.bound x (pastBox_one ▸ hx)
      second := fun r s hr hrs hs x hx h k hh hk A hA hAu ↦ ?_ }⟩
  have hN := hdata.nonneg
  set ρ := (s - r) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρ1 : ρ ≤ 1 := by rw [hρ]; linarith
  have hcyl : cylinder x ρ ⊆ pastBox d s :=
    cylinder_subset_pastBox hx hρ0.le hρ1 (by rw [hρ]; linarith)
  have hsplit : u (x + e h + e k) - u (x + e h) - u (x + e k) + u x =
      -(u (x + e h) - u x - (u (x + e k + e h) - u (x + e k))) := by
    rw [add_right_comm x (e h) (e k)]
    ring
  have hk0 : 0 ≤ ‖k‖ := norm_nonneg k
  have hsr : 0 < s - r := by linarith
  -- the power of the second shift
  have hpow : (‖k‖ ^ θ / ρ) ^ α ≤ 4 ^ α * (s - r) ^ (-α) * ‖k‖ ^ (θ * α) := by
    have h1 : ‖k‖ ^ θ / ρ = 2 * (s - r)⁻¹ * ‖k‖ ^ θ := by
      rw [hρ]
      field_simp
    rw [h1, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num)
      (by positivity), ← Real.rpow_mul hk0, Real.inv_rpow hsr.le, ← Real.rpow_neg hsr.le]
    gcongr
    norm_num
  rw [hsplit, abs_neg]
  rcases lt_or_ge (‖k‖ ^ θ) (ρ / 2) with h1 | h1
  · have h2 := hinc F f u M N hdata (e h) x ρ A hρ0 hρ1 (hcyl.trans (pastBox_subset (by linarith)))
      (fun z hz ↦ he.add_mem (hcyl hz) (by linarith)) (fun z hz ↦ hAu z (hcyl hz)) x
      (mem_cylinder_self x (by positivity)) (x + e k)
      (mem_cylinder_of_parabolicDist_lt (by
        rw [Prod.fst_add]
        linarith [he.time_nonpos k]) (by rwa [he.dist_eq]))
    rw [he.dist_eq, he.norm_eq] at h2
    calc _ ≤ C * (‖k‖ ^ θ / ρ) ^ α * (A + N * ‖h‖) := h2
      _ ≤ (C + 2) * (4 ^ α * (s - r) ^ (-α) * ‖k‖ ^ (θ * α)) * (A + N * ‖h‖) := by
          gcongr
          linarith
      _ = _ := by ring
  · have h2 := abs_le.1 (hAu x (hcyl (mem_cylinder_self x hρ0)))
    have h3 := abs_le.1 (hAu (x + e k) (he.add_mem hx (by linarith)))
    have h4 : 1 ≤ 4 ^ α * (s - r) ^ (-α) * ‖k‖ ^ (θ * α) := by
      have h5 : 1 ≤ 4 * (s - r)⁻¹ * ‖k‖ ^ θ := by
        rw [hρ] at h1
        calc (1 : ℝ) = 4 * (s - r)⁻¹ * ((s - r) / 2 / 2) := by
              field_simp
              norm_num
          _ ≤ _ := by gcongr
      have h6 := Real.one_le_rpow h5 hα.le
      rwa [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num)
        (by positivity), ← Real.rpow_mul hk0, Real.inv_rpow hsr.le, ← Real.rpow_neg hsr.le] at h6
    have h5 : 0 ≤ N * ‖h‖ := by positivity
    calc _ ≤ 2 * A := abs_le.2 ⟨by linarith, by linarith⟩
      _ ≤ (C + 2) * 1 * (A + N * ‖h‖) := by nlinarith [mul_nonneg hC.le hA, mul_nonneg hC.le h5]
      _ ≤ (C + 2) * (4 ^ α * (s - r) ^ (-α) * ‖k‖ ^ (θ * α)) * (A + N * ‖h‖) := by gcongr
      _ = _ := by ring

/-- **The bounds for the increments.** The increments are bounded by the norm of the shift, and
they satisfy a Hölder estimate for the parabolic distance with the same factor. -/
theorem exists_increment_bounds (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    (he : IsBackwardShift e θ) :
    ∃ α₀ C g : ℝ, 0 < α₀ ∧ 0 < C ∧ 0 < g ∧ g ≤ 1 / 32 ∧ ∀ α, 0 < α → α ≤ α₀ →
      ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ) (f u : ℝ × (𝔼 d) → ℝ) (M N : ℝ),
      IsParabolicLipschitzData lam Lam F f u M N →
      (∀ z ∈ pastBox d (3 / 4), ∀ h, ‖h‖ < g → |u (z + e h) - u z| ≤ C * (M + N) * ‖h‖) ∧
      ∀ z ∈ pastBox d (5 / 8), ∀ w ∈ pastBox d (5 / 8), parabolicDist z w < 1 / 32 →
        ∀ h, ‖h‖ < g → |u (z + e h) - u z - (u (w + e h) - u w)| ≤
          C * (M + N) * ‖h‖ * parabolicDist z w ^ α := by
  obtain ⟨α₁, κ, C₁, hα₁, hC₁, hdata₁⟩ := exists_secondDifferenceData (d := d) hd hl hlL he
  obtain ⟨C₂, g, hC₂, hg, hg32, hlip⟩ :=
    exists_abs_sub_le_of_secondDifferenceData (ℝ × 𝔼 d) G hα₁ κ hC₁
  obtain ⟨α₀, C, hα₀, hC, hinc⟩ := exists_holder_increment (d := d) hd hl hlL
  have hC₃ : C₂ ≤ C₂ + C * 16 ^ α₀ * (C₂ + 1) := le_add_of_nonneg_right (by positivity)
  refine ⟨α₀, C₂ + C * 16 ^ α₀ * (C₂ + 1), g, hα₀, by positivity, hg, hg32,
    fun α hα hαα F f u M N hdata ↦ ?_⟩
  have hN := hdata.nonneg
  have hM : 0 ≤ M := (abs_nonneg _).trans (hdata.bound 0 (mem_cylinder_self 0 one_pos))
  have hu0 : e 0 = 0 := norm_eq_zero.1 (by rw [he.norm_eq, norm_zero])
  have h1 : ∀ z ∈ pastBox d (3 / 4), ∀ h, ‖h‖ < g →
      |u (z + e h) - u z| ≤ C₂ * (M + N) * ‖h‖ := fun z hz h hh ↦ by
    rcases eq_or_ne h 0 with rfl | h0
    · simp [hu0]
    · exact hlip u _ _ M N (hdata₁ F f u M N hdata) z hz h h0 hh
  refine ⟨fun z hz h hh ↦ (h1 z hz h hh).trans (by gcongr), ?_⟩
  -- it suffices to consider points in the order of time
  have key : ∀ z ∈ pastBox d (5 / 8), ∀ w : ℝ × 𝔼 d, w.1 ≤ z.1 → parabolicDist z w < 1 / 32 →
      ∀ h, ‖h‖ < g → |u (z + e h) - u z - (u (w + e h) - u w)| ≤
        (C₂ + C * 16 ^ α₀ * (C₂ + 1)) * (M + N) * ‖h‖ * parabolicDist z w ^ α := by
    intro z hz w hwz hzw h hh
    have hcyl : cylinder z (1 / 16) ⊆ pastBox d (3 / 4) :=
      cylinder_subset_pastBox hz (by norm_num) (by norm_num) (by norm_num)
    have h2 := hinc F f u M N hdata (e h) z (1 / 16) (C₂ * (M + N) * ‖h‖) (by norm_num)
      (by norm_num) (hcyl.trans (pastBox_subset (by norm_num)))
      (fun q hq ↦ he.add_mem (hcyl hq) (by linarith)) (fun q hq ↦ h1 q (hcyl hq) h hh) z
      (mem_cylinder_self z (by norm_num)) w (mem_cylinder_of_parabolicDist_lt hwz (by
        norm_num
        exact hzw))
    have hD := parabolicDist_nonneg z w
    have h3 : parabolicDist z w ^ α₀ ≤ parabolicDist z w ^ α :=
      Real.rpow_le_rpow_of_exponent_ge' hD (by linarith) hα.le hαα
    rw [he.norm_eq, show parabolicDist z w / (1 / 16) = 16 * parabolicDist z w by ring,
      Real.mul_rpow (by norm_num) hD] at h2
    calc _ ≤ C * (16 ^ α₀ * parabolicDist z w ^ α₀) * (C₂ * (M + N) * ‖h‖ + N * ‖h‖) := h2
      _ ≤ C * (16 ^ α₀ * parabolicDist z w ^ α) * ((C₂ + 1) * (M + N) * ‖h‖) := by
          gcongr
          have : 0 ≤ M * ‖h‖ := by positivity
          linarith
      _ = C * 16 ^ α₀ * (C₂ + 1) * ((M + N) * ‖h‖ * parabolicDist z w ^ α) := by ring
      _ ≤ (C₂ + C * 16 ^ α₀ * (C₂ + 1)) * ((M + N) * ‖h‖ * parabolicDist z w ^ α) := by
          gcongr
          linarith
      _ = _ := by ring
  intro z hz w hw hzw h hh
  rcases le_total w.1 z.1 with h2 | h2
  · exact key z hz w h2 hzw h hh
  · rw [abs_sub_comm, parabolicDist_comm]
    rw [parabolicDist_comm] at hzw
    exact key w hw z h2 hzw h hh

end EllipticRegularity.Parabolic
