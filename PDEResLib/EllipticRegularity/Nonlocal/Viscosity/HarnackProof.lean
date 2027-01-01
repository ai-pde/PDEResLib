import PDEResLib.EllipticRegularity.Nonlocal.Viscosity.PointEstimate

/-!
# The nonlocal Harnack inequality: the core estimate

Caffarelli–Silvestre (CPAM 2009), Theorem 10.1. For `u ≥ 0` with `𝓜⁺ u ≥ −C₀`, `𝓜⁻ u ≤ C₀` in
`B_1`, `C₀ ≤ 1`, `u(0) ≤ 1`, the quantity `u(x) (R₀ − |x|)^γ` is bounded on `B̄_{R₀}` by a constant
depending only on `d, λ, Λ, σ₀` (`exists_mul_rpow_le_of_isNonlocalPucci`). At a maximum point `x₀`
with value `t`:

* the `L^ε` lemma at `0` makes `{u > u(x₀)/4}` small in `B_{R₀}` (relative to `B_ρ(x₀)`);
* `w = ((1 − θ/2)^{−γ} u(x₀) − u)⁺` is a supersolution near `x₀` (truncation lemma, with the tail
  controlled at a touching point `x₁`), and the `L^ε` lemma for `w` at `x₀` makes `{u ≤ u(x₀)/2}`
  small in `B_ρ(x₀)`;

which is impossible for large `t`.

## References

* L. Caffarelli, L. Silvestre, *Regularity theory for fully nonlinear integro-differential
  equations*, Comm. Pure Appl. Math. 62 (2009), Theorem 10.1.
-/

open MeasureTheory Metric Set

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The choice of `θ`: `0 < θ ≤ 1` and `(1 − θ/2)^{−γ} ≤ 1 + δ`. -/
theorem exists_theta {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ (1 - θ / 2) ^ (-γ) ≤ 1 + δ := by
  set a := (1 + δ) ^ (-γ⁻¹)
  have ha1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by simpa using hγ)
  have ha0 : 0 < a := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨min 1 (2 * (1 - a)), lt_min one_pos (by linarith), min_le_left _ _, ?_⟩
  have h1 : a ≤ 1 - min 1 (2 * (1 - a)) / 2 := by linarith [min_le_right 1 (2 * (1 - a))]
  calc (1 - min 1 (2 * (1 - a)) / 2) ^ (-γ) ≤ a ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos ha0 h1 (by linarith)
    _ = 1 + δ := by
        rw [← Real.rpow_mul (by linarith), show -γ⁻¹ * -γ = 1 by field_simp, Real.rpow_one]

/-- On the ball of radius `θ * r` around `x₀`, the points lie in `B_{R₀}` and `u ≤ c` (step in the
proof of `exists_mul_rpow_le_of_isNonlocalPucci`). -/
private theorem exists_mul_rpow_le_of_isNonlocalPucci_hcU {d : ℕ} (K : ℝ) (hd1 : (1 : ℝ) ≤ d)
    {R₀ : ℝ} (hR₀_def : R₀ = 1 / (2 * K)) {γ : ℝ} (hγd2 : (d : ℝ) + 2 ≤ γ) {θ : ℝ} (hθ1 : θ ≤ 1)
    {u : E → ℝ} {x₀ : E} (hmax : IsMaxOn (fun x ↦ u x * (R₀ - ‖x‖) ^ γ) (closedBall 0 R₀) x₀)
    {t : ℝ} (ht_def : t = u x₀ * (R₀ - ‖x₀‖) ^ γ) (ht2 : 2 < t) (hx₀lt : ‖x₀‖ < R₀) {d₀ : ℝ}
    (hd₀_def : d₀ = R₀ - ‖x₀‖) (hd₀ : 0 < d₀) {r : ℝ} (hr_def : r = d₀ / 2) (hr : 0 < r)
    (hux₀ : u x₀ = t * d₀ ^ (-γ)) {c : ℝ} (hc_def : c = (1 - θ / 2) ^ (-γ) * u x₀) :
    ∀ y ∈ ball x₀ (θ * r), ‖y‖ < R₀ ∧ u y ≤ c := by
  subst hc_def hr_def hd₀_def ht_def hR₀_def
  set R₀ : ℝ := 1 / (2 * K) with hR₀_def
  set t : ℝ := u x₀ * (R₀ - ‖x₀‖) ^ γ with ht_def
  set d₀ : ℝ := R₀ - ‖x₀‖ with hd₀_def
  set r : ℝ := d₀ / 2 with hr_def
  set c : ℝ := (1 - θ / 2) ^ (-γ) * u x₀ with hc_def
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  have hθr : θ * r ≤ r := mul_le_of_le_one_left hr.le hθ1
  have hy1 : ‖y‖ < R₀ := by linarith [norm_le_insert' y x₀]
  refine ⟨hy1, ?_⟩
  have hRy : d₀ * (1 - θ / 2) ≤ R₀ - ‖y‖ := by
    have := norm_le_insert' y x₀
    have e : d₀ * (1 - θ / 2) = d₀ - θ * r := by rw [hr_def]; ring
    rw [e]; linarith
  have hpos : 0 < d₀ * (1 - θ / 2) := mul_pos hd₀ (by linarith)
  have hfy := hmax (mem_closedBall_zero_iff.2 hy1.le)
  simp only [mem_ofPred_eq] at hfy
  have h1 : (R₀ - ‖y‖) ^ (-γ) ≤ (d₀ * (1 - θ / 2)) ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos hpos hRy (by linarith)
  have h2 : u y = u y * (R₀ - ‖y‖) ^ γ * (R₀ - ‖y‖) ^ (-γ) := by
    rw [mul_assoc, ← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero, mul_one]
  calc u y = u y * (R₀ - ‖y‖) ^ γ * (R₀ - ‖y‖) ^ (-γ) := h2
    _ ≤ t * (d₀ * (1 - θ / 2)) ^ (-γ) :=
        mul_le_mul hfy h1 (Real.rpow_nonneg (by linarith) _) (by linarith)
    _ = c := by
        rw [hc_def, hux₀, Real.mul_rpow hd₀.le (by linarith)]; ring

/-- The right-hand side is small at scale `ρ'`, compared with `u x₀` (step in the proof of
`exists_mul_rpow_le_of_isNonlocalPucci`). -/
private theorem exists_mul_rpow_le_of_isNonlocalPucci_hsmall2 {d : ℕ} {Lam C₁ : ℝ} (hC₁ : 0 < C₁)
    (hL : 0 < Lam) {γ δ₁ : ℝ} (hδ₁ : 0 < δ₁) {θ : ℝ} (hθ : 0 < θ) {B₁ : ℝ}
    (hB₁_def : B₁ = 2 * (1 + 2 * Lam * C₁) * 4 ^ (d + 2) * (θ⁻¹) ^ (d + 2) * 2 ^ γ) {σ C₀ : ℝ}
    {u : E → ℝ} (hC₀1 : C₀ ≤ 1) (hσ0 : 0 ≤ σ) {x₀ : E} {t : ℝ} (htB : B₁ / δ₁ ≤ t) {r : ℝ}
    (hr : 0 < r) (hux₀pos : u x₀ ≠ 0) {ρ : ℝ} (hρ_def : ρ = θ * r / 2) (hρ : 0 < ρ)
    (hθr : θ * r ≤ 1 / 4) (hρ1 : ρ ≤ 1) {T : ℝ} (hT_def : T = 2 * Lam * (2 / ρ) ^ (d + 2) * C₁)
    {ρ' : ℝ} (hρ' : 0 ≤ ρ') (hρ'ρ : ρ' ≤ ρ) (hρ'σ : 0 ≤ ρ' ^ σ) (hut : u x₀ * (2 * r) ^ γ = t)
    (hr_pow : r ^ γ ≤ r ^ (d + 2)) : (C₀ + T) * ρ' ^ σ ≤ δ₁ / 2 * u x₀ := by
  have hρ'1 : ρ' ^ σ ≤ 1 := Real.rpow_le_one hρ' (hρ'ρ.trans hρ1) hσ0
  have h2ρ : 2 / ρ = 4 * θ⁻¹ * r⁻¹ := by rw [hρ_def]; field_simp; ring
  have h2ρ1 : 1 ≤ (2 / ρ) ^ (d + 2) :=
    one_le_pow₀ (by rw [le_div_iff₀ hρ]; linarith)
  have hCT : C₀ + T ≤ (1 + 2 * Lam * C₁) * (2 / ρ) ^ (d + 2) := by
    calc C₀ + T ≤ (2 / ρ) ^ (d + 2) + T := by linarith
      _ = _ := by rw [hT_def]; ring
  have hkey : (1 + 2 * Lam * C₁) * (2 / ρ) ^ (d + 2) * (2 * r) ^ γ ≤ B₁ / 2 := by
    rw [h2ρ, Real.mul_rpow (by norm_num) hr.le, hB₁_def, mul_pow, mul_pow]
    have hrr : (r⁻¹) ^ (d + 2) * r ^ γ ≤ 1 := by
      rw [inv_pow, inv_mul_le_one₀ (by positivity)]; exact hr_pow
    have hpos : 0 ≤ (1 + 2 * Lam * C₁) * (4 ^ (d + 2) * (θ⁻¹) ^ (d + 2)) * 2 ^ γ := by
      positivity
    calc (1 + 2 * Lam * C₁) * (4 ^ (d + 2) * θ⁻¹ ^ (d + 2) * r⁻¹ ^ (d + 2)) *
          (2 ^ γ * r ^ γ)
        = (1 + 2 * Lam * C₁) * (4 ^ (d + 2) * θ⁻¹ ^ (d + 2)) * 2 ^ γ *
            (r⁻¹ ^ (d + 2) * r ^ γ) := by ring
      _ ≤ (1 + 2 * Lam * C₁) * (4 ^ (d + 2) * θ⁻¹ ^ (d + 2)) * 2 ^ γ * 1 :=
          mul_le_mul_of_nonneg_left hrr hpos
      _ = _ := by ring
  have h2rγ : 0 < (2 * r) ^ γ := Real.rpow_pos_of_pos (by positivity) _
  have hδt : B₁ / 2 ≤ δ₁ / 2 * t := by
    have := (div_le_iff₀ hδ₁).1 htB
    calc B₁ / 2 ≤ t * δ₁ / 2 := by linarith
      _ = δ₁ / 2 * t := by ring
  calc (C₀ + T) * ρ' ^ σ ≤ (1 + 2 * Lam * C₁) * (2 / ρ) ^ (d + 2) * 1 :=
        mul_le_mul hCT hρ'1 hρ'σ (by positivity)
    _ = (1 + 2 * Lam * C₁) * (2 / ρ) ^ (d + 2) * (2 * r) ^ γ / (2 * r) ^ γ := by
        field_simp
    _ ≤ δ₁ / 2 * t / (2 * r) ^ γ := div_le_div_of_nonneg_right (hkey.trans hδt) h2rγ.le
    _ = δ₁ / 2 * u x₀ := by rw [← hut]; field_simp

/-- The first measure bound is at most half of `ρ' ^ d * ω` (step in the proof of
`exists_mul_rpow_le_of_isNonlocalPucci`). -/
private theorem exists_mul_rpow_le_of_isNonlocalPucci_hF1 (d : ℕ) {ε CL : ℝ} (hε : 0 ≤ ε)
    (hCL : 0 ≤ CL) {ω : ℝ} (hω_def : ω = volume.real (ball (0 : E) 1)) {γ δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hδ₁CL : CL * (2 * δ₁) ^ ε ≤ ω / 2) {θ : ℝ} (hθγ : (1 - θ / 2) ^ (-γ) ≤ 1 + δ₁ / 2) {σ C₀ : ℝ}
    {u : E → ℝ} (hC₀ : 0 ≤ C₀) {x₀ : E} (hux₀pos : 0 < u x₀) {c : ℝ}
    (hc_def : c = (1 - θ / 2) ^ (-γ) * u x₀) {T : ℝ} (hT : 0 < T) {ρ' : ℝ} (hρ' : 0 < ρ') {η : ℝ}
    (hη_def : η = max (-u x₀ + c) 0 + (C₀ + T) * ρ' ^ σ)
    (hsmall2 : (C₀ + T) * ρ' ^ σ ≤ δ₁ / 2 * u x₀) :
    CL * ρ' ^ d * (η / (u x₀ / 2)) ^ ε ≤ ρ' ^ d * (ω / 2) := by
  subst hη_def hω_def
  set ω : ℝ := volume.real (ball (0 : E) 1) with hω_def
  set η : ℝ := max (-u x₀ + c) 0 + (C₀ + T) * ρ' ^ σ with hη_def
  have hcx : max (-u x₀ + c) 0 ≤ δ₁ / 2 * u x₀ := by
    refine max_le ?_ (by positivity)
    have : (1 - θ / 2) ^ (-γ) * u x₀ ≤ (1 + δ₁ / 2) * u x₀ :=
      mul_le_mul_of_nonneg_right hθγ hux₀pos.le
    rw [hc_def]; linarith
  have hηb : η / (u x₀ / 2) ≤ 2 * δ₁ := by
    rw [div_le_iff₀ (by positivity)]; rw [hη_def]; linarith
  have := Real.rpow_le_rpow (by positivity) hηb hε
  calc CL * ρ' ^ d * (η / (u x₀ / 2)) ^ ε ≤ ρ' ^ d * (CL * (2 * δ₁) ^ ε) := by
        rw [mul_comm CL, mul_assoc]; gcongr
    _ ≤ ρ' ^ d * (ω / 2) := by gcongr

/-- The second measure bound is at most a quarter of `ρ' ^ d * ω` (step in the proof of
`exists_mul_rpow_le_of_isNonlocalPucci`). -/
private theorem exists_mul_rpow_le_of_isNonlocalPucci_hF2 {d : ℕ} {ε CL K : ℝ} (hε : 0 < ε)
    (hCL : 0 < CL) (hK : 1 ≤ K) {ω : ℝ} (hω_def : ω = volume.real (ball (0 : E) 1)) (hω : 0 < ω)
    {R₀ : ℝ} (hR₀_def : R₀ = 1 / (2 * K)) {γ : ℝ} (hγε : (d : ℝ) ≤ γ * ε) {θ : ℝ} (hθ : 0 < θ)
    {T₃ : ℝ} (hT₃_def : T₃ = (4 * CL * R₀ ^ d * 4 ^ ε * 2 ^ d * (2 * K / θ) ^ d / ω) ^ (1 / ε))
    {u : E → ℝ} {x₀ : E} {t : ℝ} (ht2 : 2 < t) (htT₃ : T₃ ≤ t) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1 / 4) (hux₀pos : u x₀ ≠ 0) {ρ' : ℝ} (hρ' : 0 < ρ') (hr_eq : 2 * K / θ * ρ' = r)
    (hut : u x₀ * (2 * r) ^ γ = t) : CL * R₀ ^ d * (1 / (u x₀ / 4)) ^ ε ≤ ρ' ^ d * (ω / 4) := by
  subst hR₀_def hω_def
  set ω : ℝ := volume.real (ball (0 : E) 1) with hω_def
  set R₀ : ℝ := 1 / (2 * K) with hR₀_def
  set Q := CL * R₀ ^ d * 4 ^ ε * 2 ^ d * (2 * K / θ) ^ d with hQ_def
  have hQ : 0 < Q := by positivity
  have ht0 : 0 < t := by linarith
  have htε : 4 * Q / ω ≤ t ^ ε := by
    have hT₃0 : 0 ≤ T₃ := by rw [hT₃_def]; positivity
    have := Real.rpow_le_rpow hT₃0 htT₃ hε.le
    rwa [hT₃_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one,
      show 4 * CL * R₀ ^ d * 4 ^ ε * 2 ^ d * (2 * K / θ) ^ d / ω = 4 * Q / ω by
        rw [hQ_def]; ring] at this
  have h2r : 0 < 2 * r := by positivity
  have h1 : 1 / (u x₀ / 4) = 4 * (2 * r) ^ γ / t := by
    rw [← hut]; field_simp
  have h2 : (4 * (2 * r) ^ γ / t) ^ ε = 4 ^ ε * (2 * r) ^ (γ * ε) / t ^ ε := by
    rw [Real.div_rpow (by positivity) ht0.le, Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul h2r.le]
  have h3 : (2 * r) ^ (γ * ε) ≤ (2 * r) ^ d := by
    have h2r1 : 2 * r ≤ 1 := by linarith only [hr1]
    have := Real.rpow_le_rpow_of_exponent_ge h2r h2r1 hγε
    rwa [Real.rpow_natCast] at this
  have h4 : (2 * r) ^ d = 2 ^ d * (2 * K / θ) ^ d * ρ' ^ d := by
    rw [← mul_pow, ← mul_pow, mul_assoc, hr_eq]
  have htε0 : 0 < t ^ ε := Real.rpow_pos_of_pos ht0 _
  calc CL * R₀ ^ d * (1 / (u x₀ / 4)) ^ ε
      = CL * R₀ ^ d * 4 ^ ε * (2 * r) ^ (γ * ε) / t ^ ε := by rw [h1, h2]; ring
    _ ≤ CL * R₀ ^ d * 4 ^ ε * (2 * r) ^ d / t ^ ε := by gcongr
    _ = Q * ρ' ^ d / t ^ ε := by rw [h4, hQ_def]; ring
    _ ≤ Q * ρ' ^ d / (4 * Q / ω) := by gcongr
    _ = ρ' ^ d * (ω / 4) := by field_simp

variable (d) in
/-- **The core Harnack estimate** (CS Theorem 10.1). -/
theorem exists_mul_rpow_le_of_isNonlocalPucci (hd : 0 < d) {lam Lam σ₀ : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) :
    ∃ R₀ T₀ γ : ℝ, 0 < R₀ ∧ R₀ ≤ 1 / 2 ∧ 0 ≤ T₀ ∧ 0 < γ ∧ ∀ σ, σ₀ ≤ σ → σ < 2 →
      ∀ (C₀ : ℝ) (u : E → ℝ), 0 ≤ C₀ → C₀ ≤ 1 →
      IsNonlocalPucciSub σ lam Lam (fun _ ↦ -C₀) (ball 0 1) u →
      IsNonlocalPucciSuper σ lam Lam (fun _ ↦ C₀) (ball 0 1) u → (∀ x, 0 ≤ u x) → u 0 ≤ 1 →
      ∀ x ∈ closedBall (0 : E) R₀, u x * (R₀ - ‖x‖) ^ γ ≤ T₀ := by
  obtain ⟨ε, CL, K, hε, hCL, hK, hLE⟩ := lEps_isNonlocalPucciSuper d hd hl hlL hσ₀
  obtain ⟨C₁, hC₁, hTP⟩ := exists_tail_point d hd hl hlL hσ₀
  have hL : 0 < Lam := hl.trans_le hlL
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set ω := volume.real (ball (0 : E) 1) with hω_def
  have hω : 0 < ω := volume_real_ball_pos d
  set R₀ : ℝ := 1 / (2 * K) with hR₀_def
  have hK0 : 0 < K := by linarith
  have hR₀ : 0 < R₀ := by positivity
  have hR₀1 : R₀ ≤ 1 / 2 := by
    rw [hR₀_def, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hKR₀ : K * R₀ = 1 / 2 := by rw [hR₀_def]; field_simp
  set γ : ℝ := max ((d : ℝ) / ε) ((d : ℝ) + 2) with hγ_def
  have hγ : 0 < γ := lt_max_of_lt_right (by positivity)
  have hγd2 : (d : ℝ) + 2 ≤ γ := le_max_right _ _
  have hγε : (d : ℝ) ≤ γ * ε := by
    have : (d : ℝ) / ε ≤ γ := le_max_left _ _
    rwa [div_le_iff₀ hε] at this
  set δ₁ : ℝ := (ω / (2 * CL)) ^ (1 / ε) / 2 with hδ₁_def
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₁CL : CL * (2 * δ₁) ^ ε ≤ ω / 2 := by
    rw [hδ₁_def, mul_div_cancel₀ _ (two_ne_zero), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hε.ne', Real.rpow_one]
    field_simp; rfl
  obtain ⟨θ, hθ, hθ1, hθγ⟩ := exists_theta hγ (half_pos hδ₁)
  set B₁ : ℝ := 2 * (1 + 2 * Lam * C₁) * 4 ^ (d + 2) * (θ⁻¹) ^ (d + 2) * 2 ^ γ with hB₁_def
  have hB₁ : 0 < B₁ := by positivity
  set T₃ : ℝ := (4 * CL * R₀ ^ d * 4 ^ ε * 2 ^ d * (2 * K / θ) ^ d / ω) ^ (1 / ε) with hT₃_def
  set T₀ : ℝ := max 2 (max (B₁ / δ₁) T₃) with hT₀_def
  have hT₀ : 0 ≤ T₀ := by positivity
  clear_value T₀ T₃ B₁ δ₁ γ
  refine ⟨R₀, T₀, γ, hR₀, hR₀1, hT₀, hγ, ?_⟩
  intro σ hσ hσ2 C₀ u hC₀ hC₀1 hsub hsup hu0 hu00
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have hR₀ball : closedBall (0 : E) R₀ ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
  have hcont : ContinuousOn (fun x : E ↦ u x * (R₀ - ‖x‖) ^ γ) (closedBall 0 R₀) :=
    (hsup.2.1.mono hR₀ball).mul ((continuous_const.sub continuous_norm).continuousOn.rpow_const
      fun _ _ ↦ Or.inr hγ.le)
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall (0 : E) R₀).exists_isMaxOn
    (nonempty_closedBall.2 hR₀.le) hcont
  intro x hx
  refine (hmax hx).trans ?_
  set t := u x₀ * (R₀ - ‖x₀‖) ^ γ with ht_def
  by_contra ht
  rw [not_le] at ht
  have ht2 : 2 < t := by rw [hT₀_def] at ht; exact (le_max_left _ _).trans_lt ht
  have htB : B₁ / δ₁ ≤ t := by
    rw [hT₀_def] at ht; exact ((le_max_left _ _).trans (le_max_right _ _)).trans ht.le
  have htT₃ : T₃ ≤ t := by
    rw [hT₀_def] at ht; exact ((le_max_right _ _).trans (le_max_right _ _)).trans ht.le
  have hx₀lt : ‖x₀‖ < R₀ := by
    by_contra h
    have h' : R₀ - ‖x₀‖ = 0 := by linarith [mem_closedBall_zero_iff.1 hx₀]
    rw [ht_def, h', Real.zero_rpow hγ.ne', mul_zero] at ht2
    linarith
  set d₀ := R₀ - ‖x₀‖ with hd₀_def
  have hd₀ : 0 < d₀ := by linarith
  have hd₀R : d₀ ≤ R₀ := by linarith [norm_nonneg x₀]
  set r := d₀ / 2 with hr_def
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 / 4 := by linarith
  have hux₀ : u x₀ = t * d₀ ^ (-γ) := by
    rw [ht_def, mul_assoc, ← Real.rpow_add hd₀, add_neg_cancel, Real.rpow_zero, mul_one]
  have hd₀γ : 1 ≤ d₀ ^ (-γ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd₀ (by linarith) (by linarith)
  have hux₀t : t ≤ u x₀ := by rw [hux₀]; exact le_mul_of_one_le_right (by linarith) hd₀γ
  have hux₀pos : 0 < u x₀ := by linarith
  have hθ2 : (1 : ℝ) ≤ (1 - θ / 2) ^ (-γ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith)
  set c := (1 - θ / 2) ^ (-γ) * u x₀ with hc_def
  have hcu : u x₀ ≤ c := le_mul_of_one_le_left hux₀pos.le hθ2
  have hc2 : 2 ≤ c := by linarith
  -- `u ≤ c` on `B_{θ r}(x₀)`
  have hcU : ∀ y ∈ ball x₀ (θ * r), ‖y‖ < R₀ ∧ u y ≤ c := exists_mul_rpow_le_of_isNonlocalPucci_hcU
      K hd1 rfl hγd2 hθ1 hmax rfl ht2 hx₀lt rfl hd₀ hr_def hr hux₀ hc_def
  clear_value c r d₀ t
  -- Step A: the `L^ε` lemma for `u` at `0`
  have hsupA : IsNonlocalPucciSuper σ lam Lam (fun _ ↦ C₀) (ball 0 (K * R₀)) u :=
    hsup.mono (ball_subset_ball (by rw [hKR₀]; norm_num)) fun _ _ ↦ le_rfl
  have hC₀R : C₀ * R₀ ^ σ ≤ 1 := by
    have : R₀ ^ σ ≤ 1 := Real.rpow_le_one hR₀.le (by linarith) hσ0.le
    calc C₀ * R₀ ^ σ ≤ 1 * 1 := mul_le_mul hC₀1 this (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hA := hLE σ hσ hσ2 0 R₀ C₀ 1 u hR₀ hC₀ one_pos hsupA hu0 hu00 hC₀R (u x₀ / 4)
    (by positivity)
  -- Step B: the tail point
  obtain ⟨x₁, hx₁, hTail⟩ := hTP σ hσ hσ2 C₀ u hC₀1 hu0 hsup hu00
  -- Step C: `w = (c − u)⁺` is a supersolution in `B_ρ(x₀)`
  set ρ := θ * r / 2 with hρ_def
  have hρ : 0 < ρ := by positivity
  have hθr : θ * r ≤ 1 / 4 := (mul_le_of_le_one_left hr.le hθ1).trans hr1
  have hρ1 : ρ ≤ 1 := by linarith
  have hρθr : ρ ≤ θ * r := by linarith
  have hballρ : ball x₀ ρ ⊆ ball (0 : E) 1 := fun y hy ↦ by
    rw [mem_ball_zero_iff]
    linarith [(hcU y (ball_subset_ball hρθr hy)).1]
  have hv : IsNonlocalPucciSuper σ lam Lam (fun _ ↦ C₀) (ball x₀ ρ) (fun z ↦ -u z + c) :=
    ((hsub.neg).add_const hσ0 c).mono hballρ fun _ _ ↦ by simp
  set T := 2 * Lam * (2 / ρ) ^ (d + 2) * C₁ with hT_def
  have hT : 0 < T := by positivity
  have htail : ∀ x ∈ ball x₀ ρ, ENNReal.ofReal (2 * (2 - σ) * Lam) *
      ∫⁻ y, ENNReal.ofReal (max (-(-u (x + y) + c)) 0 * nlKernel d σ y) ≤ ENNReal.ofReal T := by
    intro x hx
    have hxR : ‖x‖ < R₀ := (hcU x (ball_subset_ball hρθr hx)).1
    have hxx : ‖x - x₁‖ ≤ 1 := by linarith [norm_sub_le x x₁]
    have hvan : ∀ y : E, ‖y‖ < ρ → max (u (x + y) - c) 0 ≤ 0 := fun y hy ↦ by
      have hxy : x + y ∈ ball x₀ (θ * r) := by
        rw [mem_ball, dist_eq_norm] at hx ⊢
        have : x + y - x₀ = (x - x₀) + y := by abel
        rw [this]; linarith [norm_add_le (x - x₀) y]
      exact max_le (by linarith [(hcU _ hxy).2]) le_rfl
    have hs := lintegral_shift_le hd hσ0.le hσ2.le (g := fun z ↦ max (u z - c) 0)
      (g₂ := fun z ↦ max (u z - 2) 0) (fun z ↦ max_le_max (by linarith) le_rfl) hρ hρ1 hxx
      hvan
    have heq : (fun y ↦ ENNReal.ofReal (max (-(-u (x + y) + c)) 0 * nlKernel d σ y)) =
        fun y ↦ ENNReal.ofReal (max (u (x + y) - c) 0 * nlKernel d σ y) := by
      funext y; congr 3; ring
    rw [heq]
    calc ENNReal.ofReal (2 * (2 - σ) * Lam) *
          ∫⁻ y, ENNReal.ofReal (max (u (x + y) - c) 0 * nlKernel d σ y)
        ≤ ENNReal.ofReal (2 * (2 - σ) * Lam) * (ENNReal.ofReal ((2 / ρ) ^ (d + 2)) *
            ∫⁻ y, ENNReal.ofReal (max (u (x₁ + y) - 2) 0 * nlKernel d σ y)) := by gcongr
      _ = ENNReal.ofReal (2 * Lam * (2 / ρ) ^ (d + 2)) * (ENNReal.ofReal (2 - σ) *
            ∫⁻ y, ENNReal.ofReal (max (u (x₁ + y) - 2) 0 * nlKernel d σ y)) := by
          have h2σ : (0 : ℝ) ≤ 2 - σ := by linarith
          have e1 : ENNReal.ofReal (2 * (2 - σ) * Lam) * ENNReal.ofReal ((2 / ρ) ^ (d + 2)) =
              ENNReal.ofReal (2 * Lam * (2 / ρ) ^ (d + 2)) * ENNReal.ofReal (2 - σ) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
          rw [← mul_assoc, e1, mul_assoc]
      _ ≤ ENNReal.ofReal (2 * Lam * (2 / ρ) ^ (d + 2)) * ENNReal.ofReal C₁ := by gcongr
      _ = ENNReal.ofReal T := by
          rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Lam * (2 / ρ) ^ (d + 2))]
  have hw := hv.max_zero hd hσ0 hσ2 hl hlL (U := ball x₀ (θ * r)) (ball_subset_ball hρθr)
    (fun y hy ↦ by have := (hcU y hy).2; linarith) hC₀ hT.le htail
  -- Step D: the `L^ε` lemma for `w` at `x₀`
  set ρ' := ρ / K with hρ'_def
  have hρ' : 0 < ρ' := by positivity
  have hKρ' : K * ρ' = ρ := by rw [hρ'_def]; field_simp
  have hρ'ρ : ρ' ≤ ρ := div_le_self hρ.le hK
  have hr_eq : 2 * K / θ * ρ' = r := by
    rw [hρ'_def, hρ_def]; field_simp
  clear_value ρ' T ρ
  set η := max (-u x₀ + c) 0 + (C₀ + T) * ρ' ^ σ with hη_def
  have hρ'σ : 0 < ρ' ^ σ := Real.rpow_pos_of_pos hρ' σ
  have hη : 0 < η := add_pos_of_nonneg_of_pos (le_max_right _ _) (by positivity)
  have hD := hLE σ hσ hσ2 x₀ ρ' (C₀ + T) η (fun y ↦ max (-u y + c) 0) hρ' (by positivity) hη
    (by rw [hKρ']; exact hw) (fun x ↦ le_max_right _ _)
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (le_max_right _ _))
    (u x₀ / 2) (by positivity)
  -- Step E: `B_{ρ'}(x₀)` is covered by the two small sets
  have hcover : ball x₀ ρ' ⊆ {y | y ∈ ball x₀ ρ' ∧ u x₀ / 2 < max (-u y + c) 0} ∪
      {y | y ∈ ball (0 : E) R₀ ∧ u x₀ / 4 < u y} := by
    intro y hy
    by_cases h : u x₀ / 2 < max (-u y + c) 0
    · exact Or.inl ⟨hy, h⟩
    · right
      have hyU : y ∈ ball x₀ (θ * r) := ball_subset_ball (hρ'ρ.trans hρθr) hy
      refine ⟨mem_ball_zero_iff.2 (hcU y hyU).1, ?_⟩
      rw [not_lt] at h
      have := le_max_left (-u y + c) 0
      linarith
  have hvol : volume (ball x₀ ρ') ≤ ENNReal.ofReal (CL * ρ' ^ d * (η / (u x₀ / 2)) ^ ε +
      CL * R₀ ^ d * (1 / (u x₀ / 4)) ^ ε) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ((measure_mono hcover).trans (measure_union_le _ _)).trans (add_le_add hD hA)
  rw [volume_ball_eq x₀ hρ', ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol
  -- Step F: both terms are small for `t` large
  have hd₀r : d₀ = 2 * r := by rw [hr_def]; ring
  have hut : u x₀ * (2 * r) ^ γ = t := by
    rw [hux₀, ← hd₀r, mul_assoc, ← Real.rpow_add hd₀, neg_add_cancel, Real.rpow_zero, mul_one]
  have hr_pow : r ^ γ ≤ r ^ (d + 2) := by
    have := Real.rpow_le_rpow_of_exponent_ge hr (by linarith) hγd2
    rwa [show ((d : ℝ) + 2) = ((d + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at this
  have hsmall2 : (C₀ + T) * ρ' ^ σ ≤ δ₁ / 2 * u x₀ := exists_mul_rpow_le_of_isNonlocalPucci_hsmall2
      hC₁ hL hδ₁ hθ hB₁_def hC₀1 hσ0.le htB hr hux₀pos.ne' hρ_def hρ hθr hρ1 hT_def hρ'.le
      hρ'ρ hρ'σ.le hut
      hr_pow
  have hF1 : CL * ρ' ^ d * (η / (u x₀ / 2)) ^ ε ≤ ρ' ^ d * (ω / 2) :=
      exists_mul_rpow_le_of_isNonlocalPucci_hF1 d hε.le hCL.le rfl hδ₁ hδ₁CL hθγ hC₀ hux₀pos
        hc_def hT hρ'
      hη_def hsmall2
  have hF2 : CL * R₀ ^ d * (1 / (u x₀ / 4)) ^ ε ≤ ρ' ^ d * (ω / 4) :=
      exists_mul_rpow_le_of_isNonlocalPucci_hF2 hε hCL hK rfl hω rfl hγε hθ hT₃_def ht2 htT₃ hr hr1
      hux₀pos.ne' hρ' hr_eq hut
  have hρω : 0 < ρ' ^ d * ω := by positivity
  linarith

end EllipticRegularity
