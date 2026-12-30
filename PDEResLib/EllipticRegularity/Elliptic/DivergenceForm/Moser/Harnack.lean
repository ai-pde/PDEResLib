import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Holder
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Moser.WeakHarnack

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
  have hσ' : (σ + 1) / 2 < 1 := by linarith
  have hσ'0 : 0 < (σ + 1) / 2 := by linarith
  have h1σ : 0 < (1 - σ) / 2 := by linarith
  obtain ⟨C₁, hC₁, hsup⟩ := exists_ae_le_rpow_of_isWeakSubsolution d hlam Lam κ (ε := 1) one_pos
    one_lt_two
  obtain ⟨C₂, hC₂, hinf⟩ := exists_weakHarnack_of_isWeakSupersolution d hlam Lam κ (ε := 1) one_pos
    (by linarith) hσ'0 hσ'
  set c := ((σ + 1) / 2 / ((1 - σ) / 2)) ^ (d : ℕ) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨C₁ * (c * C₂), by positivity, fun {A b u B R x} hu hA hκ hR hu0 ↦ ?_⟩
  have hsub : ball x (σ * R) ⊆ ball x ((σ + 1) / 2 * R) := ball_subset_ball (by nlinarith)
  have hsub' : ball x ((σ + 1) / 2 * R) ⊆ ball x R := ball_subset_ball (by nlinarith)
  have hδ : 0 < (1 - σ) / 2 * R := by positivity
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (hinf hu.isWeakSupersolution hA hκ hR hu0),
    ae_restrict_of_ae_restrict_of_subset (hsub.trans hsub') hu0] with y h1 h2
  refine ae_restrict_of_forall_ball measurableSet_ball fun z hz ↦
    ⟨(1 - σ) / 2 * R / 2, by positivity, ?_⟩
  have hz1 : ball z ((1 - σ) / 2 * R) ⊆ ball x ((σ + 1) / 2 * R) :=
    ball_subset_ball' (by linarith [mem_ball.1 hz])
  have hle : (⟨ball z ((1 - σ) / 2 * R), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤
    ⟨ball x R, isOpen_ball⟩ := hz1.trans hsub'
  have h3 := hsup (hu.isWeakSubsolution.mono hle) (hA.mono hle)
    ((mul_le_mul_of_nonneg_left (radius_le_of_ball_subset hR hle) hA.bound_nonneg).trans hκ) hδ
  refine h3.mono fun y' hy' ↦ hy'.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₁.le
  simp only [div_one, ENNReal.rpow_one, Real.rpow_one] at h1 ⊢
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ⨍⁻ y' in ball z ((1 - σ) / 2 * R), ENNReal.ofReal (max (u y') 0) ∂volume
      = ⨍⁻ y' in ball z ((1 - σ) / 2 * R), ENNReal.ofReal (u y') ∂volume := by
        rw [setLAverage_eq, setLAverage_eq]
        congr 1
        refine lintegral_congr fun y' ↦ ?_
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (by simp)]
    _ ≤ ENNReal.ofReal c * ⨍⁻ y' in ball x ((σ + 1) / 2 * R), ENNReal.ofReal (u y') ∂volume := by
        refine (setLAverage_ball_le_of_subset hδ (by positivity) hz1 _).trans_eq ?_
        rw [mul_div_mul_right _ _ hR.ne']
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (C₂ * u y) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul hc0.le, mul_assoc]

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
  have h7 : ∀ᵐ y ∂volume.restrict (ball x (1 / 2 * R)),
      ∀ᵐ y' ∂volume.restrict (ball x (1 / 2 * R)), u y' ≤ u y + C / (C + 1) * L := by
    filter_upwards [h3, h6] with y hy3 hy6
    filter_upwards [h4, h5] with y' hy4 hy5
    have h8 : (C + 1) * (u y' - u y) ≤ C * L := by linarith
    have h9 : u y' - u y ≤ C / (C + 1) * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    linarith
  obtain ⟨s', h8, h9⟩ := exists_between_of_ae_ae h7
  exact ⟨s', h8.and h9⟩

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
  have hα : (1 / 2 : ℝ) ^ Real.logb (1 / 2) η = η :=
    Real.rpow_logb (by norm_num) (by norm_num) hη0
  have hα0 : 0 < Real.logb (1 / 2) η :=
    (Real.logb_pos_iff_of_base_lt_one (by norm_num) (by norm_num) hη0).2 hη1
  refine ⟨Real.logb (1 / 2) η, 2 / η, hα0, by positivity,
    fun {A b u B R M x} hu hA hκ hR hM0 hM r hr hrR ↦ ?_⟩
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
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (div_pos hr hR) ((div_le_one hR).2 hrR)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  obtain ⟨s, hs⟩ := key n
  refine ⟨s, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball ((div_le_iff₀ hR).1 hn2)) hs] with y hy
  have h1 : η ^ (n + 1) ≤ (r / R) ^ Real.logb (1 / 2) η := by
    rw [show η ^ (n + 1) = ((1 / 2 : ℝ) ^ (n + 1)) ^ Real.logb (1 / 2) η by
      rw [← Real.rpow_pow_comm (by norm_num), hα]]
    exact Real.rpow_le_rpow (by positivity) hn1.le hα0.le
  have h2 : η ^ n * (2 * M) ≤ 2 / η * (r / R) ^ Real.logb (1 / 2) η * M := by
    calc η ^ n * (2 * M) = 2 / η * η ^ (n + 1) * M := by
          field_simp
          ring
      _ ≤ _ := by gcongr
  rw [abs_le]
  constructor <;> linarith [hy.1, hy.2]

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
    rw [hI, setLAverage_eq]
    refine ENNReal.div_ne_top ?_ (measure_ball_pos _ _ hR).ne'
    have h1 := ENNReal.rpow_ne_top_of_nonneg zero_le_two hu.1.memLp.eLpNorm_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hu.1.aestronglyMeasurable, ← ENNReal.rpow_mul] at h1
    simp only [ENNReal.toReal_ofNat] at h1
    rw [one_div_mul_cancel two_ne_zero, ENNReal.rpow_one] at h1
    refine ne_of_eq_of_ne (lintegral_congr fun y ↦ ?_) h1
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.norm_eq_abs]
  have hbound {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ∀ y, v y ≤ |u y|)
      (hvs : IsWeakSubsolution ⟨ball x R, isOpen_ball⟩ A b 0 0 v) :
      ∀ᵐ y ∂volume.restrict (ball x (R / 2)), v y ≤ √C * (I ^ (1 / (2 : ℝ))).toReal := by
    filter_upwards [h hvs hA hκ hR] with y hy
    have h1 : ENNReal.ofReal (v y) ^ (2 : ℝ) ≤ ENNReal.ofReal (C * I.toReal) := by
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal hIt]
      refine hy.trans (mul_le_mul' le_rfl ?_)
      rw [hI, setLAverage_eq, setLAverage_eq]
      refine ENNReal.div_le_div_right (lintegral_mono fun z ↦ ?_) _
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two]
      gcongr
      exact hv z
    rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hC.le]
    rcases le_total (v y) 0 with h0 | h0
    · exact h0.trans (Real.sqrt_nonneg _)
    · refine Real.le_sqrt_of_sq_le ?_
      rw [ENNReal.ofReal_rpow_of_nonneg h0 zero_le_two, Real.rpow_two] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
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
    (M := C₁ * N) (K := C₂ * (4 / R) ^ α * (C₁ * N)) (s := R / 4)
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
      have h2 : (r / (R / 4)) ^ α = (4 / R) ^ α * r ^ α := by
        rw [← Real.mul_rpow (by positivity) hr.le]
        congr 1
        field_simp
      rw [h2]
      ring
  refine ⟨v, hv, fun x hx y hy ↦ (hvh x hx y hy).trans_eq ?_⟩
  rw [Real.div_rpow (by norm_num) hR.le, Real.div_rpow hR.le (by norm_num),
    Real.div_rpow dist_nonneg hR.le]
  have hRα : R ^ α ≠ 0 := (Real.rpow_pos_of_pos hR α).ne'
  field_simp

end Moser

end EllipticRegularity
