import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Holder
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Moser.WeakHarnack
import PDEResLib.EllipticRegularity.Elliptic.Euclidean.Harnack

/-!
# Harnack's inequality and Hölder continuity by Moser's method

Harnack's inequality for nonnegative weak solutions of `−∇·(A ∇u) + b·∇u = 0` follows from the local
maximum principle and the weak Harnack inequality, both proved by Moser's iteration. Harnack's
inequality gives the decay of the oscillation, and so a second proof of the De Giorgi–Nash theorem
that does not use De Giorgi classes.

## Main results

* `Moser.exists_harnack_of_isWeakSolution`: **Harnack's inequality**.
* `Moser.exists_oscillation_decay`: the decay of the oscillation, from Harnack's inequality.
* `Moser.exists_holder_representative_of_isWeakSolution`: **Hölder continuity** of weak solutions.

## Implementation notes

If `m ≤ u ≤ M` on `B_R`, then `M − u` and `u − m` are nonnegative solutions. Harnack's inequality
for both on `B_{R/2}` bounds the oscillation there by `C / (C + 1)` times `M − m`.

## References

* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math.,
  1961.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Sections 8.8 and 8.9.
-/

open MeasureTheory Metric Set TopologicalSpace Filter
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

namespace Moser

/-- If `v(y') ≤ w(y)` for almost all `y` and `y'`, then there is a number between `v` and `w`. -/
private theorem exists_between_of_ae_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [NeZero μ] {v w : α → ℝ} (h : ∀ᵐ y ∂μ, ∀ᵐ y' ∂μ, v y' ≤ w y) :
    ∃ s : ℝ, (∀ᵐ y ∂μ, v y ≤ s) ∧ ∀ᵐ y ∂μ, s ≤ w y := by
  obtain ⟨y₀, hy₀⟩ := h.exists
  have hbdd : IsBoundedUnder (· ≤ ·) (ae μ) v := ⟨w y₀, hy₀⟩
  -- `v ≥ −n` on a part of positive measure, for some `n`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∃ᵐ y ∂μ, -(n : ℝ) ≤ v y := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy⟩ := (ae_all_iff.2 hcon).exists
    obtain ⟨n, hn⟩ := exists_nat_gt (-v y)
    linarith [hy n]
  have hco : IsCoboundedUnder (· ≤ ·) (ae μ) v := ⟨-(n : ℝ), fun a ha ↦ by
    obtain ⟨y, hy1, hy2⟩ := (hn.and_eventually ha).exists
    exact hy1.trans hy2⟩
  exact ⟨essSup v μ, ae_le_essSup hbdd, h.mono fun y hy ↦ essSup_le_of_ae_le _ hy hco⟩

variable {d : ℕ+}

/-- **Harnack's inequality, by Moser's method**: if `u ≥ 0` is a weak solution of
`−∇·(A ∇u) + b·∇u = 0` in `B_R(x)` and `0 < σ < 1`, then `u(y') ≤ C u(y)` for almost all
`y, y' ∈ B_{σR}(x)`. The constant depends on `d`, `lam`, `Lam`, `κ`, `σ`, where `κ` is a bound of
`B R`. -/
theorem exists_harnack_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
      {B R : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      IsWeakSolution ⟨ball x R, isOpen_ball⟩ A b 0 0 u →
      IsEllipticWithDrift ⟨ball x R, isOpen_ball⟩ lam Lam B A b → B * R ≤ κ → 0 < R →
      (∀ᵐ y ∂volume.restrict (ball x R), 0 ≤ u y) →
      ∀ᵐ y ∂volume.restrict (ball x (σ * R)), ∀ᵐ y' ∂volume.restrict (ball x (σ * R)),
        u y' ≤ C * u y := by
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  obtain ⟨C₂, hC₂, hsup⟩ := exists_ae_le_rpow_of_isWeakSubsolution d hlam Lam κ (ε := 1) one_pos
    one_lt_two
  obtain ⟨C₁, hC₁, hinf⟩ := exists_weakHarnack_of_isWeakSupersolution d hlam Lam κ (ε := 1) one_pos
    (by linarith) (by linarith : 0 < (1 + σ) / 2) (by linarith)
  obtain ⟨C, hC, h⟩ := exists_harnack_of_weakHarnack d one_pos hσ hσ1 hC₁ hC₂
  refine ⟨C, hC, fun {A b u B R x} hu hA hκ hR hu0 ↦ ?_⟩
  simpa only [add_zero] using h x R 0 hR le_rfl u hu0
    (by simpa only [add_zero] using hinf hu.isWeakSupersolution hA hκ hR hu0) fun z r hr hz ↦ by
      have hle : (⟨ball z r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤
        ⟨ball x R, isOpen_ball⟩ := hz
      simpa only [add_zero] using hsup (hu.isWeakSubsolution.mono hle) (hA.mono hle)
        ((mul_le_mul_of_nonneg_left (radius_le_of_ball_subset hR hz) hA.bound_nonneg).trans hκ) hr

/-- One step of the decay of the oscillation. -/
private theorem exists_oscillation_step (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ {A : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
      {B R L s : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      IsWeakSolution ⟨ball x R, isOpen_ball⟩ A b 0 0 u →
      IsEllipticWithDrift ⟨ball x R, isOpen_ball⟩ lam Lam B A b → B * R ≤ κ → 0 < R → 0 ≤ L →
      (∀ᵐ y ∂volume.restrict (ball x R), u y ≤ s ∧ s ≤ u y + L) →
      ∃ s' : ℝ, ∀ᵐ y ∂volume.restrict (ball x (1 / 2 * R)), u y ≤ s' ∧ s' ≤ u y + η * L := by
  obtain ⟨C, hC, h⟩ := exists_harnack_of_isWeakSolution d hlam Lam κ (σ := 1 / 2) (by norm_num)
    (by norm_num)
  refine ⟨C / (C + 1), by positivity, (div_lt_one (by positivity)).2 (by linarith),
    fun {A b u B R L s x} hu hA hκ hR hL hs ↦ ?_⟩
  have hball : volume (ball x R) ≠ ⊤ := measure_ball_lt_top.ne
  have : NeZero (volume.restrict (ball x (1 / 2 * R))) :=
    ⟨Measure.restrict_eq_zero.not.2 (measure_ball_pos _ _ (by positivity)).ne'⟩
  -- the solutions `s − u` and `u − (s − L)`
  have h1 := h (u := fun y ↦ s - u y) (by
    have := (hu.sub_const hball s).neg
    simp only [neg_zero] at this
    exact this.congr_ae (ae_of_all _ fun y ↦ by simp)) hA hκ hR
    (hs.mono fun y hy ↦ sub_nonneg.2 hy.1)
  have h2 := h (hu.sub_const hball (s - L)) hA hκ hR (hs.mono fun y hy ↦ by linarith [hy.2])
  obtain ⟨s₁, h3, h4⟩ := exists_between_of_ae_ae h1
  obtain ⟨s₂, h5, h6⟩ := exists_between_of_ae_ae h2
  -- `s − s₁ ≤ u ≤ s − s₁ / C` and `s₂ / C ≤ u − (s − L) ≤ s₂`
  refine ⟨min (s - s₁ / C) (s₂ + s - L), ?_⟩
  filter_upwards [h3, h4, h5, h6] with y hy3 hy4 hy5 hy6
  refine ⟨le_min (by linarith [(div_le_iff₀' hC).2 hy4]) (by linarith), ?_⟩
  have h7 := mul_le_mul_of_nonneg_left (min_le_left (s - s₁ / C) (s₂ + s - L)) hC.le
  rw [mul_sub, mul_div_cancel₀ _ hC.ne'] at h7
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith [min_le_right (s - s₁ / C) (s₂ + s - L)]

/-- **Decay of the oscillation, from Harnack's inequality**: if `u` is a weak solution of
`−∇·(A ∇u) + b·∇u = 0` in `B_R(x)` with `|u| ≤ M`, then for every `r ≤ R` there is a constant `c`
with `|u − c| ≤ C (r / R)^α M` almost everywhere on `B_r(x)`. -/
theorem exists_oscillation_decay (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ {A : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
      {B R M : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      IsWeakSolution ⟨ball x R, isOpen_ball⟩ A b 0 0 u →
      IsEllipticWithDrift ⟨ball x R, isOpen_ball⟩ lam Lam B A b → B * R ≤ κ → 0 < R → 0 ≤ M →
      (∀ᵐ y ∂volume.restrict (ball x R), |u y| ≤ M) → ∀ r, 0 < r → r ≤ R →
      ∃ c : ℝ, ∀ᵐ y ∂volume.restrict (ball x r), |u y - c| ≤ C * (r / R) ^ α * M := by
  obtain ⟨η, hη0, hη1, hstep⟩ := exists_oscillation_step d hlam Lam κ
  obtain ⟨α, C, hα, hC, hdecay⟩ := exists_ae_abs_sub_le_of_geometric
    (X := EuclideanSpace ℝ (Fin d)) (τ := 1 / 2) (by norm_num) (by norm_num) hη0 hη1
  refine ⟨α, C * 2, hα, by positivity, fun {A b u B R M x} hu hA hκ hR hM0 hM r hr hrR ↦ ?_⟩
  have key (n : ℕ) : ∃ s : ℝ, ∀ᵐ y ∂volume.restrict (ball x ((1 / 2) ^ n * R)),
      u y ≤ s ∧ s ≤ u y + η ^ n * (2 * M) := by
    induction n with
    | zero =>
      refine ⟨M, ?_⟩
      rw [pow_zero, pow_zero, one_mul, one_mul]
      filter_upwards [hM] with y hy
      constructor <;> linarith [abs_le.1 hy]
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      have hle1 : (1 / 2 : ℝ) ^ n * R ≤ R :=
        mul_le_of_le_one_left hR.le (pow_le_one₀ (by norm_num) (by norm_num))
      have hle : (⟨ball x ((1 / 2) ^ n * R), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤
        ⟨ball x R, isOpen_ball⟩ := ball_subset_ball hle1
      obtain ⟨s', hs'⟩ := hstep (hu.mono hle) (hA.mono hle)
        ((mul_le_mul_of_nonneg_left hle1 hA.bound_nonneg).trans hκ) (by positivity)
        (by positivity) hs
      refine ⟨s', ?_⟩
      rwa [← mul_assoc (1 / 2 : ℝ), ← mul_assoc η, ← pow_succ', ← pow_succ'] at hs'
  obtain ⟨c, hc⟩ := hdecay (μ := volume) u (ball x) R (2 * M) hR (by positivity)
    (fun _ _ ↦ ball_subset_ball) (fun n ↦ by
      obtain ⟨s, hs⟩ := key n
      exact ⟨s - 2 * M * η ^ n, s, by linarith, hs.mono fun y hy ↦ ⟨by linarith [hy.2], hy.1⟩⟩)
    r hr hrR
  exact ⟨c, hc.mono fun y hy ↦ hy.trans_eq (by ring)⟩

/-- **Interior bound of weak solutions**: `|u| ≤ C (⨍_{B_R} |u|²)^{1/2}` on `B_{R/2}`. -/
theorem exists_ae_abs_le_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
      {B R : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      IsWeakSolution ⟨ball x R, isOpen_ball⟩ A b 0 0 u →
      IsEllipticWithDrift ⟨ball x R, isOpen_ball⟩ lam Lam B A b → B * R ≤ κ → 0 < R →
      ∀ᵐ y ∂volume.restrict (ball x (R / 2)), |u y| ≤ C *
        ((⨍⁻ y' in ball x R, ENNReal.ofReal (|u y'| ^ (2 : ℝ)) ∂volume) ^
          (1 / (2 : ℝ))).toReal := by
  obtain ⟨C, hC, h⟩ := exists_ae_rpow_two_le d hlam Lam κ
  refine ⟨√C, by positivity, fun {A b u B R x} hu hA hκ hR ↦ ?_⟩
  set I := ⨍⁻ y' in ball x R, ENNReal.ofReal (|u y'| ^ (2 : ℝ)) ∂volume with hI
  have hIt : I ≠ ⊤ := by
    simp only [hI, Real.rpow_two]
    exact (setLAverage_lt_top hu.1.memLp.abs.integrable_sq.lintegral_lt_top.ne).ne
  have hbound {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ∀ y, v y ≤ |u y|)
      (hvs : IsWeakSubsolution ⟨ball x R, isOpen_ball⟩ A b 0 0 v) :
      ∀ᵐ y ∂volume.restrict (ball x (R / 2)), v y ≤ √C * (I ^ (1 / (2 : ℝ))).toReal := by
    filter_upwards [h hvs hA hκ hR] with y hy
    refine le_sqrt_mul_toReal_of_ofReal_rpow_two_le hC.le hIt
      (hy.trans (mul_le_mul' le_rfl (laverage_mono_ae (.of_forall fun z ↦ ?_))))
    dsimp only
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two]
    gcongr
    exact hv z
  have hneg : IsWeakSolution ⟨ball x R, isOpen_ball⟩ A b 0 0 (-u) := by simpa using hu.neg
  filter_upwards [hbound (fun y ↦ le_abs_self _) hu.isWeakSubsolution,
    hbound (fun y ↦ neg_le_abs _) hneg.isWeakSubsolution] with y h1 h2
  exact abs_le'.2 ⟨h1, h2⟩

/-- **The De Giorgi–Nash theorem, by Moser's method**: if `−∇·(A ∇u) + b·∇u = 0` in `B_R(x₀)`, then
`u` is a.e. equal on `B_{R/4}(x₀)` to a function `v` with
`|v(x) − v(y)| ≤ C (|x − y|/R)^α (⨍_{B_R} |u|²)^{1/2}`. -/
theorem exists_holder_representative_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ {A : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
      {B R : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)},
      IsWeakSolution ⟨ball x₀ R, isOpen_ball⟩ A b 0 0 u →
      IsEllipticWithDrift ⟨ball x₀ R, isOpen_ball⟩ lam Lam B A b → B * R ≤ κ → 0 < R →
        ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, u =ᵐ[volume.restrict (ball x₀ (R / 4))] v ∧
          ∀ x ∈ ball x₀ (R / 4), ∀ y ∈ ball x₀ (R / 4), |v x - v y| ≤ C * (dist x y / R) ^ α *
            ((⨍⁻ y' in ball x₀ R,
              ENNReal.ofReal (|u y'| ^ (2 : ℝ)) ∂volume) ^ (1 / (2 : ℝ))).toReal := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_ae_abs_le_of_isWeakSolution d hlam Lam κ
  obtain ⟨α, C₂, hα, hC₂, hosc⟩ := exists_oscillation_decay d hlam Lam κ
  refine ⟨α, 2 * (C₂ * 4 ^ α + 4 ^ α) * 3 ^ α * C₁, hα, by positivity,
    fun {A b u B R x₀} hu hA hκ hR ↦ ?_⟩
  set N := ((⨍⁻ y' in ball x₀ R,
    ENNReal.ofReal (|u y'| ^ (2 : ℝ)) ∂volume) ^ (1 / (2 : ℝ))).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hM := hbd hu hA hκ hR
  obtain ⟨v, hv, hvh⟩ := exists_holderOnWith_of_oscillation_decay (μ := volume) (u := u)
    (M := C₁ * N) (K := C₂ * (C₁ * N) / (R / 4) ^ α) (s := R / 4)
    (isOpen_ball (x := x₀) (ε := R / 4)) (by positivity) (by positivity) hα (by positivity)
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hM)
    fun z hz r hr hrs ↦ by
      have hz' : dist z x₀ < R / 4 := hz
      have hle : (⟨ball z (R / 4), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤
        ⟨ball x₀ R, isOpen_ball⟩ := ball_subset_ball' (by linarith)
      obtain ⟨c, hc⟩ := hosc (hu.mono hle) (hA.mono hle)
        ((mul_le_mul_of_nonneg_left (by linarith) hA.bound_nonneg).trans hκ) (by positivity)
        (by positivity) (ae_restrict_of_ae_restrict_of_subset
          (ball_subset_ball' (by linarith)) hM) r hr hrs
      refine ⟨c, hc.mono fun y hy ↦ hy.trans_eq ?_⟩
      rw [Real.div_rpow hr.le (by positivity)]
      ring
  refine ⟨v, hv, fun x hx y hy ↦ (hvh x hx y hy).trans_eq ?_⟩
  rw [Real.div_rpow hR.le (by norm_num), Real.div_rpow dist_nonneg hR.le]
  field_simp

end Moser

end EllipticRegularity
