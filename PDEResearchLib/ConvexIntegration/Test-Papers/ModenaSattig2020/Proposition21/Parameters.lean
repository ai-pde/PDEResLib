import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.Proposition21.Setup
import PDEResearchLib.ConvexIntegration.Library.Diffeo.Pullback
import PDEResearchLib.ConvexIntegration.Library.Scheme.ParameterLimits

/-!
# The choice of the parameters (Sections 6.1, 6.3)

* `exists_lower_bound`: for a smooth periodic defect `R₀` there is `m > 0` with
  `‖R₀(t)‖_{L¹} ≥ m` at every `t ∈ [0, 1]` where some component exceeds `ε` in absolute value
  (the compact set `B` of Section 6.3, on which the perturbations are active).
* The exponents (6.1): `α = 3/ϵ`, the integer `γ = ⌊α⌋ + 2` (so `α + 1 < γ ≤ α + 2 < α(1+ϵ)`),
  the gap `g = γ − α − 1 ∈ (0, 1]`, `β = bα + g/2`, and the requirement `N g > 1 + α + g/2` on
  the order `N` (`Base.NGood`), which replaces (6.1f).
* `Base.mkParams`: `μ = λ^α`, `ν = λ^γ`, `ω = λ^β`.
* The asymptotics: with these choices every error term of Sections 4–5 is a finite sum of
  negative powers of `λ`, hence tends to `0` as `λ → ∞` (`tendsto_oscX`, `tendsto_ωμ_oscX`,
  `tendsto_wX`, …).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.ModenaSattig

/-! ### A lower bound for the defect where it is large -/

theorem exists_lower_bound {n : ℕ} (s : ClassicalDefect (Fin (n + 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, 0 < m ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x j, ε < |s.R t x j| →
      m ≤ (eLpNorm (s.R t) 1 (vol (Fin (n + 1)))).toReal := by
  set N : ℝ → ℝ := fun t => (eLpNorm (s.R t) 1 (vol (Fin (n + 1)))).toReal with hN
  have hNc : Continuous N := by
    have e : N = fun t => ‖s.R_smooth.toLp 1 t‖ := by
      funext t; rw [IsSmoothPeriodic.norm_toLp]
    rw [e]; exact (s.R_smooth.continuous_toLp 1).norm
  -- positivity of `N t` where `R₀(t) ≠ 0`
  have hpos : ∀ t x j, s.R t x j ≠ 0 → 0 < N t := by
    intro t x j hx
    by_contra hle
    push Not at hle
    have h0 : N t = 0 := le_antisymm hle ENNReal.toReal_nonneg
    have hfin : eLpNorm (s.R t) 1 (vol (Fin (n + 1))) ≠ ⊤ :=
      (s.R_smooth.periodic t).eLpNorm_ne_top (s.R_smooth.continuous_slice t) 1
    have h1 : eLpNorm (s.R t) 1 (vol (Fin (n + 1))) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with h | h
      · exact h
      · exact absurd h hfin
    rw [eLpNorm_eq_zero_iff (s.R_smooth.continuous_slice t).aestronglyMeasurable one_ne_zero] at h1
    have hj : (fun y => s.R t y j) = 0 := by
      refine Torus.eq_zero_of_integral_mul_self_eq_zero ((s.R_smooth.periodic t).apply j)
        ((continuous_apply j).comp (s.R_smooth.continuous_slice t)) ?_
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h1] with y hy
      simp [hy]
    exact hx (congrFun hj x)
  -- the compact set of large values
  set K : Set (ℝ × (Fin (n + 1) → ℝ)) :=
    {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc (0 : Fin (n + 1) → ℝ) 1 ∧ ∃ j, ε ≤ |s.R q.1 q.2 j|}
    with hK
  have hKc : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ fun q hq => ⟨hq.1, hq.2.1⟩
    have e : K = (Prod.fst ⁻¹' Icc (0 : ℝ) 1) ∩ ((Prod.snd ⁻¹' Icc (0 : Fin (n + 1) → ℝ) 1) ∩
        ⋃ j, {q : ℝ × (Fin (n + 1) → ℝ) | ε ≤ |s.R q.1 q.2 j|}) := by
      ext q; simp [hK]
    rw [e]
    refine (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_Icc.preimage continuous_snd).inter (isClosed_iUnion_of_finite fun j => ?_))
    exact isClosed_le continuous_const
      (continuous_abs.comp ((continuous_apply j).comp s.R_smooth.continuous))
  set S := Prod.fst '' K with hS
  have hSc : IsCompact S := hKc.image continuous_fst
  -- every relevant time lies in `S`
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x j, ε < |s.R t x j| → t ∈ S := by
    intro t ht x j hx
    refine ⟨(t, Torus.fract x), ⟨ht, Torus.cube_subset_Icc (Torus.fract_mem_cube x), j, ?_⟩, rfl⟩
    have := ((s.R_smooth.periodic t).apply j).apply_fract x
    simp only at this ⊢
    rw [this]; exact hx.le
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · refine ⟨1, one_pos, fun t ht x j hx => ?_⟩
    have := hmem t ht x j hx
    rw [hSe] at this
    exact absurd this (Set.notMem_empty t)
  · obtain ⟨t₀, ht₀, hmin⟩ := hSc.exists_isMinOn hSne hNc.continuousOn
    obtain ⟨⟨t₁, x₀⟩, ⟨-, -, j₀, hj₀⟩, rfl⟩ := ht₀
    refine ⟨N t₁, hpos t₁ x₀ j₀ ?_, fun t ht x j hx => hmin (hmem t ht x j hx)⟩
    intro h0
    rw [h0, abs_zero] at hj₀
    linarith

/-! ### The exponents -/

namespace Base

variable {n : ℕ} (B : Base n)

/-- `α = 3/ϵ`, so that `αϵ = 3 > 1` (6.1a). -/
noncomputable def αe : ℝ := 3 / B.ϵ

/-- The integer `γ = ⌊α⌋ + 2`, with `α + 1 < γ ≤ α + 2` (6.1b, 6.1c). -/
noncomputable def γe : ℕ := ⌊B.αe⌋₊ + 2

/-- The gap `g = γ − α − 1 ∈ (0, 1]`. -/
noncomputable def ge : ℝ := B.γe - B.αe - 1

/-- `β = bα + g/2` (6.1d, 6.1e). -/
noncomputable def βe : ℝ := B.b * B.αe + B.ge / 2

/-- The requirement on the order `N` of `R_N`, replacing (6.1f). -/
def NGood : Prop := 1 + B.αe + B.ge / 2 < B.N * B.ge

theorem αe_pos : 0 < B.αe := div_pos three_pos B.ϵ_pos

theorem αe_mul_ϵ : B.αe * B.ϵ = 3 := by unfold αe; field_simp [B.ϵ_pos.ne']

theorem γe_cast : (B.γe : ℝ) = ⌊B.αe⌋₊ + 2 := by unfold γe; push_cast; ring

theorem ge_pos : 0 < B.ge := by
  unfold ge; rw [γe_cast]; linarith [Nat.lt_floor_add_one B.αe]

theorem ge_le_one : B.ge ≤ 1 := by
  unfold ge; rw [γe_cast]; linarith [Nat.floor_le B.αe_pos.le]

theorem two_le_γe : 2 ≤ B.γe := by unfold γe; omega

theorem βe_pos : 0 < B.βe := by
  unfold βe; have := B.b_pos; have := B.αe_pos; have := B.ge_pos; positivity

/-- An order `N` with `N g > 1 + α + g/2` exists. -/
theorem exists_NGood_order : ∃ N : ℕ, 1 + B.αe + B.ge / 2 < N * B.ge := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + B.αe + B.ge / 2) / B.ge)
  exact ⟨N, (div_lt_iff₀ B.ge_pos).1 hN⟩

/-! ### The parameters as functions of `λ` -/

/-- `μ = λ^α`, `ν = λ · λ^{γ−1} = λ^γ`, `ω = λ^β`. -/
noncomputable def mkParams (L : ℕ) (hL : L ≠ 0) (hμ : 2 * ((n + 1 : ℕ) : ℝ) < (L : ℝ) ^ B.αe) :
    Params n where
  lam := L
  lam_ne := hL
  νr := L ^ (B.γe - 1)
  νr_ne := pow_ne_zero _ hL
  μ := (L : ℝ) ^ B.αe
  μ_gt := hμ
  om := (L : ℝ) ^ B.βe
  om_pos := Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hL) _

theorem mkParams_ν (L : ℕ) (hL : L ≠ 0) (hμ : 2 * ((n + 1 : ℕ) : ℝ) < (L : ℝ) ^ B.αe) :
    ((B.mkParams L hL hμ).ν : ℝ) = (L : ℝ) ^ B.γe := by
  simp only [Params.ν, mkParams]
  push_cast
  rw [← pow_succ']
  congr 1

/-- The oscillation error as a function of `x = λ`. -/
noncomputable def oscX (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range B.N, (x * x ^ B.αe / x ^ B.γe) ^ (k + 1)
    + (x * x ^ B.αe) ^ (B.N + 1) / (x ^ B.γe) ^ B.N

theorem oscErr_mkParams (L : ℕ) (hL : L ≠ 0) (hμ : 2 * ((n + 1 : ℕ) : ℝ) < (L : ℝ) ^ B.αe) :
    B.oscErr (B.mkParams L hL hμ) = B.oscX L := by
  unfold oscErr oscX
  rw [B.mkParams_ν]
  rfl

/-! ### Asymptotics -/

theorem tendsto_rpow_neg {κ : ℝ} (hκ : κ < 0) : Tendsto (fun x : ℝ => x ^ κ) atTop (𝓝 0) :=
  tendsto_rpow_atTop_of_neg hκ

theorem x_mul_rpow_div {x : ℝ} (hx : 0 < x) : x * x ^ B.αe / x ^ B.γe = x ^ (-B.ge) := by
  rw [← Real.rpow_natCast, show x * x ^ B.αe = x ^ (1 + B.αe) by
    rw [Real.rpow_add hx, Real.rpow_one], ← Real.rpow_sub hx]
  congr 1; unfold ge; ring

theorem tail_eq {x : ℝ} (hx : 0 < x) :
    (x * x ^ B.αe) ^ (B.N + 1) / (x ^ B.γe) ^ B.N = x ^ (1 + B.αe - B.N * B.ge) := by
  rw [show x * x ^ B.αe = x ^ (1 + B.αe) by rw [Real.rpow_add hx, Real.rpow_one],
    ← Real.rpow_natCast (x ^ (1 + B.αe)), ← Real.rpow_mul hx.le, ← pow_mul,
    ← Real.rpow_natCast x, ← Real.rpow_sub hx]
  congr 1; unfold ge; push_cast; ring

theorem oscX_eq {x : ℝ} (hx : 0 < x) :
    B.oscX x = ∑ k ∈ Finset.range B.N, x ^ (-B.ge * (k + 1)) + x ^ (1 + B.αe - B.N * B.ge) := by
  unfold oscX
  rw [B.tail_eq hx]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [B.x_mul_rpow_div hx, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  push_cast; ring_nf

theorem tendsto_oscX (hN : B.NGood) : Tendsto B.oscX atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => ∑ k ∈ Finset.range B.N, x ^ (-B.ge * (k + 1))
      + x ^ (1 + B.αe - B.N * B.ge)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => ∑ k ∈ Finset.range B.N, x ^ (-B.ge * (k + 1))) atTop
        (𝓝 (∑ _k ∈ Finset.range B.N, (0 : ℝ))) :=
      tendsto_finsetSum _ fun k _ => tendsto_rpow_neg (by
        have := B.ge_pos; have : (0 : ℝ) < k + 1 := by positivity
        nlinarith)
    have h2 := tendsto_rpow_neg (κ := 1 + B.αe - B.N * B.ge) (by
      have := B.ge_pos; unfold NGood at hN; linarith)
    simpa using h1.add h2
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (B.oscX_eq hx).symm

/-- `(ω/μ^b) · oscErr → 0`. -/
theorem tendsto_ωμ_oscX (hN : B.NGood) :
    Tendsto (fun x : ℝ => x ^ B.βe / (x ^ B.αe) ^ B.b * B.oscX x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => ∑ k ∈ Finset.range B.N, x ^ (B.ge / 2 - B.ge * (k + 1))
      + x ^ (B.ge / 2 + (1 + B.αe - B.N * B.ge))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => ∑ k ∈ Finset.range B.N, x ^ (B.ge / 2 - B.ge * (k + 1)))
        atTop (𝓝 (∑ _k ∈ Finset.range B.N, (0 : ℝ))) :=
      tendsto_finsetSum _ fun k _ => tendsto_rpow_neg (by
        have := B.ge_pos; have : (0 : ℝ) ≤ k := by positivity
        nlinarith)
    have h2 := tendsto_rpow_neg (κ := B.ge / 2 + (1 + B.αe - B.N * B.ge)) (by
      unfold NGood at hN; linarith)
    simpa using h1.add h2
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [B.oscX_eq hx, ← Real.rpow_mul hx.le, ← Real.rpow_sub hx, mul_add, Finset.mul_sum]
  have e : B.βe - B.αe * B.b = B.ge / 2 := by unfold βe; ring
  rw [e]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.rpow_add hx]; ring_nf
  · rw [← Real.rpow_add hx]

/-- `(λμ + ν)/μ^{1+ϵ} → 0`. -/
theorem tendsto_wX :
    Tendsto (fun x : ℝ => (x * x ^ B.αe + x ^ B.γe) / (x ^ B.αe) ^ (1 + B.ϵ)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x ^ (-2 : ℝ) + x ^ (B.ge - 2)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg (κ := -2) (by norm_num)).add
      (tendsto_rpow_neg (κ := B.ge - 2) (by linarith [B.ge_le_one]))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hD : (x ^ B.αe) ^ (1 + B.ϵ) = x ^ (B.αe + 3) := by
    rw [← Real.rpow_mul hx.le, mul_add, mul_one, B.αe_mul_ϵ]
  rw [hD, add_div, show x * x ^ B.αe = x ^ (1 + B.αe) by rw [Real.rpow_add hx, Real.rpow_one],
    ← Real.rpow_natCast x B.γe, ← Real.rpow_sub hx, ← Real.rpow_sub hx]
  congr 2
  · ring
  · unfold ge; ring

/-- `μ^b/ω → 0`. -/
theorem tendsto_μω : Tendsto (fun x : ℝ => (x ^ B.αe) ^ B.b / x ^ B.βe) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg (κ := -(B.ge / 2)) (by linarith [B.ge_pos])).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [← Real.rpow_mul hx.le, ← Real.rpow_sub hx]
  congr 1; unfold βe; ring

/-- `μ^{−c} → 0` for `c > 0`. -/
theorem tendsto_μ_neg {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => (x ^ B.αe) ^ (-c)) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg (κ := B.αe * -c) (by nlinarith [B.αe_pos])).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [← Real.rpow_mul hx.le]

/-- `1/ω → 0`. -/
theorem tendsto_inv_ω : Tendsto (fun x : ℝ => 1 / x ^ B.βe) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg (κ := -B.βe) (by linarith [B.βe_pos])).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.rpow_neg hx.le, one_div]

/-- `λμ/ν → 0`. -/
theorem tendsto_lamμν : Tendsto (fun x : ℝ => x * x ^ B.αe / x ^ B.γe) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg (κ := -B.ge) (by linarith [B.ge_pos])).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [B.x_mul_rpow_div hx]

/-- `μ → ∞`. -/
theorem tendsto_μ : Tendsto (fun x : ℝ => x ^ B.αe) atTop atTop :=
  tendsto_rpow_atTop B.αe_pos

end Base

end ConvexIntegration.ModenaSattig
