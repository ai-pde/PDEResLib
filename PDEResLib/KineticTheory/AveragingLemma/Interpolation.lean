import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Interpolation of the velocity-frequency and source energies

The cutoff is common to all spatial modes after rescaling by the spatial
frequency. It can therefore be optimized after summing or integrating the
mode estimates.
-/

open Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace KineticTheory.AveragingLemma

/-- At the balancing scale `b = (V / G) ^ (1 / (2 (1 + s)))`, the velocity term
`b ^ (-2s) V` equals the interpolated energy `V ^ (1/(1+s)) G ^ (s/(1+s))`. -/
theorem inv_rpow_mul_eq_of_balance {V G : ℝ≥0∞} {s : ℝ} (hs : 0 ≤ s)
    (hV₀ : V ≠ 0) (hVtop : V ≠ ⊤) (hGtop : G ≠ ⊤) :
    (((V / G) ^ (1 / (2 * (1 + s)))) ^ (2 * s))⁻¹ * V =
      V ^ (1 / (1 + s)) * G ^ (s / (1 + s)) := by
  have hden : 0 < 1 + s := by positivity
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_neg]
  have hexp : -(1 / (2 * (1 + s)) * (2 * s)) = -(s / (1 + s)) := by
    field_simp
  rw [hexp, ENNReal.rpow_neg, ENNReal.div_rpow_of_nonneg V G (by positivity)]
  have hGp : G ^ (s / (1 + s)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hGtop
  have hVp : V ^ (s / (1 + s)) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hV₀) hVtop).ne'
  rw [ENNReal.inv_div (Or.inl hGp) (Or.inr hVp), div_eq_mul_inv, mul_assoc,
    ← ENNReal.rpow_neg, mul_comm (G ^ (s / (1 + s)))]
  congr 1
  calc
    _ = V ^ (-(s / (1 + s))) * V ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
    _ = _ := by
      rw [← ENNReal.rpow_add _ _ hV₀ hVtop]
      congr 1
      field_simp
      ring

/-- At the balancing scale `b = (V / G) ^ (1 / (2 (1 + s)))`, the source term
`b ^ 2 G` equals the interpolated energy `V ^ (1/(1+s)) G ^ (s/(1+s))`. -/
theorem rpow_sq_mul_eq_of_balance {V G : ℝ≥0∞} {s : ℝ} (hs : 0 ≤ s)
    (hG₀ : G ≠ 0) (hGtop : G ≠ ⊤) :
    ((V / G) ^ (1 / (2 * (1 + s)))) ^ 2 * G = V ^ (1 / (1 + s)) * G ^ (s / (1 + s)) := by
  have hden : 0 < 1 + s := by positivity
  rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  have hexp : 1 / (2 * (1 + s)) * ((2 : ℕ) : ℝ) = 1 / (1 + s) := by
    norm_num
    field_simp
  rw [hexp, ENNReal.div_rpow_of_nonneg V G (by positivity), div_eq_mul_inv, mul_assoc,
    ← ENNReal.rpow_neg]
  congr 1
  calc
    _ = G ^ (-(1 / (1 + s))) * G ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
    _ = _ := by
      rw [← ENNReal.rpow_add _ _ hG₀ hGtop]
      congr 1
      field_simp
      ring

/-- Assume `0 < s`, `V ≠ 0`, `V ≠ ⊤`, `G ≠ 0`, `G ≠ ⊤`, and `∀ b : ℝ≥0, b ≠ 0 → E ≤ 3 * ((b :
ℝ≥0∞) ^ (2 * s))⁻¹ * V + 8 * (b : ℝ≥0∞) ^ 2 * G`. Then `E` is bounded above by `11 * (V ^ (1 / (1
+ s)) * G ^ (s / (1 + s)))`. -/
private theorem optimize_positive {E V G : ℝ≥0∞} {s : ℝ} (hs : 0 < s)
    (hV₀ : V ≠ 0) (hVtop : V ≠ ⊤) (hG₀ : G ≠ 0) (hGtop : G ≠ ⊤)
    (h : ∀ b : ℝ≥0, b ≠ 0 → E ≤ 3 * ((b : ℝ≥0∞) ^ (2 * s))⁻¹ * V +
      8 * (b : ℝ≥0∞) ^ 2 * G) :
    E ≤ 11 * (V ^ (1 / (1 + s)) * G ^ (s / (1 + s))) := by
  have hden : 0 < 1 + s := by positivity
  set B : ℝ≥0∞ := V / G with hB
  have hB₀ : B ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hV₀, hGtop⟩
  have hBtop : B ≠ ⊤ := (ENNReal.div_lt_top hVtop hG₀).ne
  set b : ℝ≥0∞ := B ^ (1 / (2 * (1 + s))) with hb
  have hb₀ : b ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hB₀) hBtop).ne'
  have hbtop : b ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hBtop
  have hbound := h b.toNNReal (by
    intro hzero
    apply hb₀
    rw [← ENNReal.coe_toNNReal hbtop, hzero, ENNReal.coe_zero])
  rw [ENNReal.coe_toNNReal hbtop] at hbound
  rw [mul_assoc (3 : ℝ≥0∞), hb, hB, inv_rpow_mul_eq_of_balance hs.le hV₀ hVtop hGtop,
    mul_assoc (8 : ℝ≥0∞), rpow_sq_mul_eq_of_balance hs.le hG₀ hGtop, ← add_mul] at hbound
  norm_num at hbound ⊢
  exact hbound

/-- Optimize the common cutoff in the squared (L^2) energy estimate. The
positive perturbation of each energy allows either input to vanish. -/
theorem le_frequencyEnergy_interpolate {E V G : ℝ≥0∞} {s : ℝ} (hs : 0 < s)
    (hV : V ≠ ⊤) (hG : G ≠ ⊤)
    (h : ∀ b : ℝ≥0, b ≠ 0 → E ≤ 3 * ((b : ℝ≥0∞) ^ (2 * s))⁻¹ * V +
      8 * (b : ℝ≥0∞) ^ 2 * G) :
    E ≤ 11 * (V ^ (1 / (1 + s)) * G ^ (s / (1 + s))) := by
  let ε : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hε₀ (n : ℕ) : ε n ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (one_div_pos.mpr (by positivity))).ne'
  have hεtop (n : ℕ) : ε n ≠ ⊤ := ENNReal.ofReal_ne_top
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hVt : Tendsto (fun n => (V + ε n) ^ (1 / (1 + s))) atTop
      (𝓝 (V ^ (1 / (1 + s)))) := by
    have hh := (tendsto_const_nhds (x := V) (f := atTop)).add hε
    exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
      (by simpa only [add_zero] using hh)
  have hGt : Tendsto (fun n => (G + ε n) ^ (s / (1 + s))) atTop
      (𝓝 (G ^ (s / (1 + s)))) := by
    have hh := (tendsto_const_nhds (x := G) (f := atTop)).add hε
    exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
      (by simpa only [add_zero] using hh)
  have ht := (ENNReal.continuousAt_const_mul
    (b := V ^ (1 / (1 + s)) * G ^ (s / (1 + s)))
    (Or.inl (by norm_num : (11 : ℝ≥0∞) ≠ ⊤))).tendsto
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ht.comp (ENNReal.Tendsto.mul hVt (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hG))
      hGt (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hV)))) fun n => ?_
  apply optimize_positive hs
    (ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hε₀ n)) le_add_self))
    (ENNReal.add_ne_top.mpr ⟨hV, hεtop n⟩)
    (ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hε₀ n)) le_add_self))
    (ENNReal.add_ne_top.mpr ⟨hG, hεtop n⟩)
  intro b hb
  exact (h b hb).trans (by gcongr <;> exact le_self_add)

/-- Balancing the two positive source terms gives an interpolation bound with exponents $s/(1+s)$
and $s/(2+s)$. -/
private theorem optimize_positive_two_sources {E V G₀ G₁ c : ℝ≥0∞} {s : ℝ} (hs : 0 ≤ s)
    (hV₀ : V ≠ 0) (hVtop : V ≠ ⊤) (hG₀ : G₀ ≠ 0) (hG₀top : G₀ ≠ ⊤) (hG₁ : G₁ ≠ 0)
    (hG₁top : G₁ ≠ ⊤)
    (h : ∀ b : ℝ≥0, b ≠ 0 → E ≤ c * (((b : ℝ≥0∞) ^ (2 * s))⁻¹ * V + (b : ℝ≥0∞) ^ 2 * G₀ +
      (b : ℝ≥0∞) ^ 4 * G₁)) :
    E ≤ 2 * c * (V ^ (1 / (1 + s)) * G₀ ^ (s / (1 + s)) +
      V ^ (2 / (2 + s)) * G₁ ^ (s / (2 + s))) := by
  have hscale {x y : ℝ≥0∞} {e : ℝ} (hx : x ≠ 0) (hxtop : x ≠ ⊤) (hytop : y ≠ ⊤) (hy : y ≠ 0)
      (he : 0 ≤ e) : (x / y) ^ e ≠ 0 ∧ (x / y) ^ e ≠ ⊤ :=
    ⟨(ENNReal.rpow_pos (pos_iff_ne_zero.mpr (ENNReal.div_ne_zero.mpr ⟨hx, hytop⟩))
      (ENNReal.div_lt_top hxtop hy).ne).ne',
      ENNReal.rpow_ne_top_of_nonneg he (ENNReal.div_lt_top hxtop hy).ne⟩
  set X₀ := V ^ (1 / (1 + s)) * G₀ ^ (s / (1 + s)) with hX₀
  set X₁ := V ^ (2 / (2 + s)) * G₁ ^ (s / (2 + s)) with hX₁
  set b₀ : ℝ≥0∞ := (V / G₀) ^ (1 / (2 * (1 + s))) with hb₀
  set b' : ℝ≥0∞ := (V / G₁) ^ (1 / (2 * (1 + s / 2))) with hb'
  set b₁ : ℝ≥0∞ := b' ^ (1 / 2 : ℝ) with hb₁
  obtain ⟨hb₀0, hb₀top⟩ := hscale (e := 1 / (2 * (1 + s))) hV₀ hVtop hG₀top hG₀ (by positivity)
  obtain ⟨hb'0, hb'top⟩ := hscale (e := 1 / (2 * (1 + s / 2))) hV₀ hVtop hG₁top hG₁
    (by positivity)
  have hb₁0 : b₁ ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hb'0) hb'top).ne'
  have hb₁top : b₁ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hb'top
  have hX₁' : V ^ (1 / (1 + s / 2)) * G₁ ^ (s / 2 / (1 + s / 2)) = X₁ := by
    have h2s : 0 < 2 + s := by positivity
    rw [hX₁]
    congr 2 <;> field_simp
  have hV₀X : (b₀ ^ (2 * s))⁻¹ * V = X₀ := inv_rpow_mul_eq_of_balance hs hV₀ hVtop hG₀top
  have hG₀X : b₀ ^ 2 * G₀ = X₀ := rpow_sq_mul_eq_of_balance hs hG₀ hG₀top
  have hV₁X : (b₁ ^ (2 * s))⁻¹ * V = X₁ := by
    rw [hb₁, ← ENNReal.rpow_mul, show 1 / 2 * (2 * s) = 2 * (s / 2) by ring, hb',
      inv_rpow_mul_eq_of_balance (by positivity) hV₀ hVtop hG₁top, hX₁']
  have hG₁X : b₁ ^ 4 * G₁ = X₁ := by
    rw [hb₁, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * ((4 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, hb',
      rpow_sq_mul_eq_of_balance (by positivity) hG₁ hG₁top, hX₁']
  have hmin0 : min b₀ b₁ ≠ 0 := by
    rcases min_choice b₀ b₁ with hm | hm <;> rw [hm] <;> assumption
  have hmintop : min b₀ b₁ ≠ ⊤ := ne_top_of_le_ne_top hb₀top (min_le_left _ _)
  have hbound := h (min b₀ b₁).toNNReal (by
    intro hzero
    apply hmin0
    rw [← ENNReal.coe_toNNReal hmintop, hzero, ENNReal.coe_zero])
  rw [ENNReal.coe_toNNReal hmintop] at hbound
  have hV : ((min b₀ b₁) ^ (2 * s))⁻¹ * V ≤ X₀ + X₁ := by
    rcases min_choice b₀ b₁ with hm | hm
    · rw [hm, hV₀X]
      exact le_self_add
    · rw [hm, hV₁X]
      exact le_add_self
  have hG₀' : (min b₀ b₁) ^ 2 * G₀ ≤ X₀ := by
    rw [← hG₀X]
    gcongr
    exact min_le_left _ _
  have hG₁' : (min b₀ b₁) ^ 4 * G₁ ≤ X₁ := by
    rw [← hG₁X]
    gcongr
    exact min_le_right _ _
  calc
    E ≤ c * ((X₀ + X₁) + X₀ + X₁) := hbound.trans (by gcongr)
    _ = 2 * c * (X₀ + X₁) := by ring

/-- Optimize the common cutoff when the source has a part of order `b ^ 2` and a part of
order `b ^ 4`, as for a source `g₀ + div_v g` in Bouchut's Theorem 1.3 with `m = 1`. Each part
is interpolated against the velocity energy with its own exponent. -/
theorem le_frequencyEnergy_interpolate_two_sources {E V G₀ G₁ c : ℝ≥0∞} {s : ℝ} (hs : 0 ≤ s)
    (hc : c ≠ ⊤) (hV : V ≠ ⊤) (hG₀ : G₀ ≠ ⊤) (hG₁ : G₁ ≠ ⊤)
    (h : ∀ b : ℝ≥0, b ≠ 0 → E ≤ c * (((b : ℝ≥0∞) ^ (2 * s))⁻¹ * V + (b : ℝ≥0∞) ^ 2 * G₀ +
      (b : ℝ≥0∞) ^ 4 * G₁)) :
    E ≤ 2 * c * (V ^ (1 / (1 + s)) * G₀ ^ (s / (1 + s)) +
      V ^ (2 / (2 + s)) * G₁ ^ (s / (2 + s))) := by
  let ε : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hε₀ (n : ℕ) : ε n ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (one_div_pos.mpr (by positivity))).ne'
  have hεtop (n : ℕ) : ε n ≠ ⊤ := ENNReal.ofReal_ne_top
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hT (x : ℝ≥0∞) (e : ℝ) : Tendsto (fun n => (x + ε n) ^ e) atTop (𝓝 (x ^ e)) := by
    have hh := (tendsto_const_nhds (x := x) (f := atTop)).add hε
    exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
      (by simpa only [add_zero] using hh)
  have hprod (G : ℝ≥0∞) (hG : G ≠ ⊤) (a e : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e) :
      Tendsto (fun n => (V + ε n) ^ a * (G + ε n) ^ e) atTop (𝓝 (V ^ a * G ^ e)) :=
    ENNReal.Tendsto.mul (hT V a) (Or.inr (ENNReal.rpow_ne_top_of_nonneg he hG)) (hT G e)
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg ha hV))
  have hlim := ENNReal.Tendsto.const_mul
    ((hprod G₀ hG₀ (1 / (1 + s)) (s / (1 + s)) (by positivity) (by positivity)).add
      (hprod G₁ hG₁ (2 / (2 + s)) (s / (2 + s)) (by positivity) (by positivity)))
    (Or.inr (ENNReal.mul_ne_top (by norm_num) hc) : _ ∨ 2 * c ≠ ⊤)
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n => ?_
  have hpos (x : ℝ≥0∞) : x + ε n ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hε₀ n)) le_add_self)
  refine optimize_positive_two_sources hs (hpos V) (ENNReal.add_ne_top.mpr ⟨hV, hεtop n⟩)
    (hpos G₀) (ENNReal.add_ne_top.mpr ⟨hG₀, hεtop n⟩) (hpos G₁)
    (ENNReal.add_ne_top.mpr ⟨hG₁, hεtop n⟩) fun b hb => (h b hb).trans ?_
  gcongr <;> exact le_self_add

end KineticTheory.AveragingLemma
