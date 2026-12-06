import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2018.ParameterChoice

/-!
# Assembling the estimates (26a)–(26b)

Given the bounds on `ϑ, ϑ_c` (resp. `w, w_c`) of the form
`‖ϑ(t)‖_{L^p} ≤ η d c_p ‖R₀(t)‖_{L¹}^{1/p} + η E₁`, `|ϑ_c(t)| ≤ η E₂`, and the dichotomy
"`R₀(t)` is small everywhere (so that the perturbations vanish) or `‖R₀(t)‖_{L¹} ≥ m`",
this file derives the estimate (26a) `‖ρ₁(t) − ρ₀(t)‖_{L^p} ≤ M η ‖R₀(t)‖_{L¹}^{1/p}` with
`M ≥ 2 d c_p + 1`, provided `E₁ + E₂ ≤ (d c_p + 1) m^{1/p}`; and similarly (26b).
-/

open MeasureTheory Set Torus Filter Topology
open scoped ContDiff ENNReal

namespace ConvexIntegration

/-- The real-number core of the assembly. -/
theorem assemble_real {a c E₁ E₂ m Nr M s : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hm : 0 ≤ m) (hmN : m ≤ Nr) (hE : E₁ + E₂ ≤ (c + 1) * m ^ s) (hM : 2 * c + 1 ≤ M) :
    a * c * Nr ^ s + (a * E₁ + a * E₂) ≤ M * a * Nr ^ s := by
  have h1 : m ^ s ≤ Nr ^ s := Real.rpow_le_rpow hm hmN hs
  have h2 : 0 ≤ Nr ^ s := Real.rpow_nonneg (hm.trans hmN) _
  have h3 : a * E₁ + a * E₂ ≤ a * ((c + 1) * Nr ^ s) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left h1 (by linarith))) ha
  nlinarith [mul_nonneg ha h2]

namespace ModenaSzekelyhidi.Setup

variable {n : ℕ} (S : Setup n)

section reparam

variable (l : ℕ) (hl : l ≠ 0) (m : ℝ) (hm : 2 * ((n + 1 : ℕ) : ℝ) < m)

@[simp] theorem reparam_cr (r : ℝ) : (S.reparam l hl m hm).cr r = S.cr r := rfl
@[simp] theorem reparam_cr' (r : ℝ) : (S.reparam l hl m hm).cr' r = S.cr' r := rfl
@[simp] theorem reparam_cp : (S.reparam l hl m hm).cp = S.cp := rfl
@[simp] theorem reparam_cp' : (S.reparam l hl m hm).cp' = S.cp' := rfl
@[simp] theorem reparam_c1 : (S.reparam l hl m hm).c1 = S.c1 := rfl

end reparam

theorem ρ₁_sub_ρ₀_eq (t : ℝ) : (fun x => S.ρ₁ t x - S.ρ₀ t x) = fun x => S.ϑ t x + S.ϑc t := by
  funext x; simp only [ρ₁]; ring

theorem u₁_sub_u₀_eq_add (t : ℝ) :
    (fun x => S.u₁ t x - S.u₀ t x) = fun x => S.w t x + S.wc t x := by
  funext x; simp only [u₁]; abel

theorem eLpNorm_const_le (c : ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun _ : Fin (n + 1) → ℝ => c) p (vol (Fin (n + 1))) ≤ ENNReal.ofReal |c| :=
  eLpNorm_le_of_forall_le fun _ => le_of_eq (Real.norm_eq_abs c)

theorem eLpNorm_ρ₁_sub_ρ₀_le (t : ℝ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    eLpNorm (fun x => S.ρ₁ t x - S.ρ₀ t x) p (vol (Fin (n + 1)))
      ≤ eLpNorm (S.ϑ t) p (vol (Fin (n + 1))) + ENNReal.ofReal |S.ϑc t| := by
  rw [ρ₁_sub_ρ₀_eq]
  refine (eLpNorm_add_le (S.ϑ_smooth.continuous_slice t).aestronglyMeasurable
    aestronglyMeasurable_const hp).trans ?_
  have h := eLpNorm_const_le (n := n) (S.ϑc t) p
  exact add_le_add le_rfl h

theorem eLpNorm_u₁_sub_u₀_le (t : ℝ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    eLpNorm (fun x => S.u₁ t x - S.u₀ t x) p (vol (Fin (n + 1)))
      ≤ eLpNorm (S.w t) p (vol (Fin (n + 1))) + eLpNorm (S.wc t) p (vol (Fin (n + 1))) := by
  rw [u₁_sub_u₀_eq_add]
  exact eLpNorm_add_le (S.w_smooth.continuous_slice t).aestronglyMeasurable
    (S.wc_smooth.continuous_slice t).aestronglyMeasurable hp

theorem eLpNorm_R₀_ne_top (t : ℝ) (p : ℝ≥0∞) : eLpNorm (S.R₀ t) p (vol (Fin (n + 1))) ≠ ⊤ :=
  (S.sol.R_smooth.periodic t).eLpNorm_ne_top (S.sol.R_smooth.continuous_slice t) p

/-- `‖R₀(t)‖_{L¹} ≤ K` when `‖R₀(t, x)‖ ≤ K` everywhere. -/
theorem eLpNorm_R₀_le {t K : ℝ} (hK : ∀ x, ‖S.R₀ t x‖ ≤ K) :
    eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1))) ≤ ENNReal.ofReal K :=
  eLpNorm_le_of_forall_le hK

/-- The dichotomy: either `|R₀(t)| ≤ ε` everywhere, or `|R₀,ⱼ(t, x)| ≥ ε` somewhere. -/
theorem small_or_large (t : ℝ) :
    (∀ x j, |S.R₀ t x j| ≤ S.ε) ∨ ∃ x j, S.ε ≤ |S.R₀ t x j| := by
  by_cases h : ∀ x j, |S.R₀ t x j| ≤ S.ε
  · exact Or.inl h
  · push Not at h
    obtain ⟨x, j, hxj⟩ := h
    exact Or.inr ⟨x, j, hxj.le⟩

/-- **(26a)** from abstract bounds on `ϑ, ϑ_c`. -/
theorem ρ_le_of_bounds' {t E₁ E₂ m M : ℝ} (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hm : 0 ≤ m)
    (hϑ : eLpNorm (S.ϑ t) (ENNReal.ofReal S.p) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η * (((n : ℝ) + 1) * S.cp))
          * eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1))) ^ (1 / S.p)
        + ENNReal.ofReal (S.η * E₁))
    (hc : |S.ϑc t| ≤ S.η * E₂)
    (hM : 2 * (((n : ℝ) + 1) * S.cp) + 1 ≤ M)
    (hcase : (S.ϑ t = 0 ∧ S.ϑc t = 0) ∨
      (m ≤ (eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1)))).toReal
        ∧ E₁ + E₂ ≤ (((n : ℝ) + 1) * S.cp + 1) * m ^ (1 / S.p))) :
    (eLpNorm (fun x => S.ρ₁ t x - S.ρ₀ t x) (ENNReal.ofReal S.p) (vol (Fin (n + 1)))).toReal
      ≤ M * S.η
        * (eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ (ENNReal.ofReal S.p).toReal⁻¹ := by
  have hη := S.η_pos
  have hη0 : 0 ≤ S.η := hη.le
  have hp := S.p_pos
  have hcp := S.cp_nonneg
  have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  set Nr := (eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1)))).toReal with hNr
  have hNr0 : 0 ≤ Nr := ENNReal.toReal_nonneg
  have hNrs : 0 ≤ Nr ^ (1 / S.p) := Real.rpow_nonneg hNr0 _
  rw [ENNReal.toReal_ofReal hp.le, show S.p⁻¹ = 1 / S.p from (one_div _).symm]
  have hrhs : 0 ≤ M * S.η * Nr ^ (1 / S.p) := by
    have hM0 : 0 ≤ M := by linarith [mul_nonneg hn0 hcp]
    exact mul_nonneg (mul_nonneg hM0 hη.le) hNrs
  rcases hcase with ⟨h0, h0'⟩ | ⟨hmN, hE⟩
  · rw [ρ₁_sub_ρ₀_eq, h0, h0']
    simp only [Pi.zero_apply, add_zero, eLpNorm_zero', ENNReal.toReal_zero]
    exact hrhs
  · have hN : eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1))) = ENNReal.ofReal Nr :=
      (ENNReal.ofReal_toReal (S.eLpNorm_R₀_ne_top t 1)).symm
    have hbound : eLpNorm (fun x => S.ρ₁ t x - S.ρ₀ t x) (ENNReal.ofReal S.p) (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (S.η * (((n : ℝ) + 1) * S.cp) * Nr ^ (1 / S.p)
            + (S.η * E₁ + S.η * E₂)) := by
      refine (S.eLpNorm_ρ₁_sub_ρ₀_le t _ (by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal S.one_lt_p.le)).trans ?_
      have hc' : ENNReal.ofReal |S.ϑc t| ≤ ENNReal.ofReal (S.η * E₂) := ENNReal.ofReal_le_ofReal hc
      refine (add_le_add hϑ hc').trans ?_
      rw [hN, ofReal_rpow_one_div hNr0 hp,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact le_of_eq (by congr 1; ring)
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hbound).trans ?_
    exact assemble_real hη.le (by positivity) (by positivity) hm hmN hE hM

/-- **(26b)** from abstract bounds on `w, w_c`. -/
theorem u_le_of_bounds' {t E₁ E₂ m M : ℝ} (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hm : 0 ≤ m)
    (hw : eLpNorm (S.w t) (ENNReal.ofReal S.p') (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η⁻¹ * (((n : ℝ) + 1) * S.cp'))
          * eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1))) ^ (1 / S.p')
        + ENNReal.ofReal (S.η⁻¹ * E₁))
    (hwc : eLpNorm (S.wc t) (ENNReal.ofReal S.p') (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η⁻¹ * E₂))
    (hM : 2 * (((n : ℝ) + 1) * S.cp') + 1 ≤ M)
    (hcase : (S.w t = 0 ∧ S.wc t = 0) ∨
      (m ≤ (eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1)))).toReal
        ∧ E₁ + E₂ ≤ (((n : ℝ) + 1) * S.cp' + 1) * m ^ (1 / S.p'))) :
    (eLpNorm (fun x => S.u₁ t x - S.u₀ t x) (ENNReal.ofReal S.p') (vol (Fin (n + 1)))).toReal
      ≤ M * S.η⁻¹
        * (eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ (ENNReal.ofReal S.p').toReal⁻¹ := by
  have hη : 0 < S.η⁻¹ := inv_pos.2 S.η_pos
  have hη0 : 0 ≤ S.η⁻¹ := hη.le
  have hp := S.p'_pos
  have hcp := S.cp'_nonneg
  have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  set Nr := (eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1)))).toReal with hNr
  have hNr0 : 0 ≤ Nr := ENNReal.toReal_nonneg
  have hNrs : 0 ≤ Nr ^ (1 / S.p') := Real.rpow_nonneg hNr0 _
  rw [ENNReal.toReal_ofReal hp.le, show S.p'⁻¹ = 1 / S.p' from (one_div _).symm]
  have hrhs : 0 ≤ M * S.η⁻¹ * Nr ^ (1 / S.p') := by
    have hM0 : 0 ≤ M := by linarith [mul_nonneg hn0 hcp]
    exact mul_nonneg (mul_nonneg hM0 hη.le) hNrs
  rcases hcase with ⟨h0, h0'⟩ | ⟨hmN, hE⟩
  · rw [u₁_sub_u₀_eq_add, h0, h0']
    simp only [Pi.zero_apply, add_zero, eLpNorm_zero', ENNReal.toReal_zero]
    exact hrhs
  · have hN : eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1))) = ENNReal.ofReal Nr :=
      (ENNReal.ofReal_toReal (S.eLpNorm_R₀_ne_top t 1)).symm
    have hbound : eLpNorm (fun x => S.u₁ t x - S.u₀ t x) (ENNReal.ofReal S.p')
        (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (S.η⁻¹ * (((n : ℝ) + 1) * S.cp') * Nr ^ (1 / S.p')
            + (S.η⁻¹ * E₁ + S.η⁻¹ * E₂)) := by
      refine (S.eLpNorm_u₁_sub_u₀_le t _ (by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal S.one_lt_p'.le)).trans ?_
      refine (add_le_add hw hwc).trans ?_
      rw [hN, ofReal_rpow_one_div hNr0 hp,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact le_of_eq (by congr 1; ring)
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hbound).trans ?_
    exact assemble_real hη.le (by positivity) (by positivity) hm hmN hE hM

/-- **(26a)** in the shape produced by `eLpNorm_ϑ_le` and `abs_ϑc_le`. -/
theorem ρ_le_of_bounds {t e K m M : ℝ} (he : 0 ≤ e) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hϑ : eLpNorm (S.ϑ t) (ENNReal.ofReal S.p) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η * ((n + 1 : ℕ) : ℝ) * S.cp)
          * eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1))) ^ (1 / S.p)
        + ENNReal.ofReal (S.η * ((n + 1 : ℕ) : ℝ) * S.cp * e))
    (hc : |S.ϑc t| ≤ S.η * ((n + 1 : ℕ) : ℝ) * (2 * K / S.lam) * S.c1)
    (hM : 2 * (((n + 1 : ℕ) : ℝ) * S.cp) + 1 ≤ M)
    (hcase : (S.ϑ t = 0 ∧ S.ϑc t = 0) ∨
      (m ≤ (eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1)))).toReal
        ∧ ((n + 1 : ℕ) : ℝ) * S.cp * e + ((n + 1 : ℕ) : ℝ) * (2 * K / S.lam) * S.c1
            ≤ (((n + 1 : ℕ) : ℝ) * S.cp + 1) * m ^ (1 / S.p))) :
    (eLpNorm (fun x => S.ρ₁ t x - S.ρ₀ t x) (ENNReal.ofReal S.p) (vol (Fin (n + 1)))).toReal
      ≤ M * S.η
        * (eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ (ENNReal.ofReal S.p).toReal⁻¹ := by
  have hcp := S.cp_nonneg
  have hc1 := S.c1_nonneg
  have hlam := S.lam_pos
  have hd : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hdn : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hdn] at hϑ hc hM hcase
  refine S.ρ_le_of_bounds' (E₁ := ((n : ℝ) + 1) * S.cp * e)
    (E₂ := ((n : ℝ) + 1) * (2 * K / S.lam) * S.c1) (m := m) (by positivity) (by positivity) hm
    ?_ ?_ hM hcase
  · refine hϑ.trans (le_of_eq ?_)
    rw [show S.η * ((n : ℝ) + 1) * S.cp * e = S.η * (((n : ℝ) + 1) * S.cp * e) by ring,
      show S.η * ((n : ℝ) + 1) * S.cp = S.η * (((n : ℝ) + 1) * S.cp) by ring]
  · refine hc.trans (le_of_eq ?_); ring

/-- **(26b)** in the shape produced by `eLpNorm_w_le` and `eLpNorm_wc_le`. -/
theorem u_le_of_bounds {t e K m M : ℝ} (he : 0 ≤ e) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hw : eLpNorm (S.w t) (ENNReal.ofReal S.p') (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η⁻¹ * ((n + 1 : ℕ) : ℝ) * S.cp')
          * eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1))) ^ (1 / S.p')
        + ENNReal.ofReal (S.η⁻¹ * ((n + 1 : ℕ) : ℝ) * S.cp' * e))
    (hwc : eLpNorm (S.wc t) (ENNReal.ofReal S.p') (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η⁻¹ * ((n + 1 : ℕ) : ℝ) ^ 2 * (4 * K) * S.cp' / S.lam))
    (hM : 2 * (((n + 1 : ℕ) : ℝ) * S.cp') + 1 ≤ M)
    (hcase : (S.w t = 0 ∧ S.wc t = 0) ∨
      (m ≤ (eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1)))).toReal
        ∧ ((n + 1 : ℕ) : ℝ) * S.cp' * e + ((n + 1 : ℕ) : ℝ) ^ 2 * (4 * K) * S.cp' / S.lam
            ≤ (((n + 1 : ℕ) : ℝ) * S.cp' + 1) * m ^ (1 / S.p'))) :
    (eLpNorm (fun x => S.u₁ t x - S.u₀ t x) (ENNReal.ofReal S.p') (vol (Fin (n + 1)))).toReal
      ≤ M * S.η⁻¹
        * (eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ (ENNReal.ofReal S.p').toReal⁻¹ := by
  have hcp := S.cp'_nonneg
  have hlam := S.lam_pos
  have hdn : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hdn] at hw hwc hM hcase
  refine S.u_le_of_bounds' (E₁ := ((n : ℝ) + 1) * S.cp' * e)
    (E₂ := ((n : ℝ) + 1) ^ 2 * (4 * K) * S.cp' / S.lam) (m := m) (by positivity) (by positivity) hm
    ?_ ?_ hM hcase
  · refine hw.trans (le_of_eq ?_)
    rw [show S.η⁻¹ * ((n : ℝ) + 1) * S.cp' * e = S.η⁻¹ * (((n : ℝ) + 1) * S.cp' * e) by ring,
      show S.η⁻¹ * ((n : ℝ) + 1) * S.cp' = S.η⁻¹ * (((n : ℝ) + 1) * S.cp') by ring]
  · refine hwc.trans (le_of_eq ?_)
    congr 1; ring

/-! ### Assembling (26d) -/

/-- Replacing `‖R₀(t)‖_{L¹}` by a numerical bound in the estimates (E1)/(E3). -/
theorem le_ofReal_of_le_rpow {X N : ℝ≥0∞} {a b K s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hs : 0 < s) (h : X ≤ ENNReal.ofReal a * N ^ (1 / s) + ENNReal.ofReal b)
    (hN : N ≤ ENNReal.ofReal K) : X ≤ ENNReal.ofReal (a * K ^ (1 / s) + b) := by
  refine h.trans ?_
  calc ENNReal.ofReal a * N ^ (1 / s) + ENNReal.ofReal b
      ≤ ENNReal.ofReal a * ENNReal.ofReal K ^ (1 / s) + ENNReal.ofReal b := by gcongr
    _ = ENNReal.ofReal (a * K ^ (1 / s) + b) := by
        rw [ofReal_rpow_one_div hK hs, ← ENNReal.ofReal_mul ha,
          ← ENNReal.ofReal_add (by positivity) hb]

/-- Summing the five bounds on the pieces of `R₁`. -/
theorem defect_assemble {Q X Ψ L C N : ℝ≥0∞} {q x l c r₁ r₂ r₃ r : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x)
    (hl : 0 ≤ l) (hc : 0 ≤ c) (hQ : Q ≤ ENNReal.ofReal q) (hX : X ≤ ENNReal.ofReal x) (hΨ : Ψ ≤ N)
    (hL : L ≤ ENNReal.ofReal l) (hC : C ≤ ENNReal.ofReal c) (h₁ : q + c ≤ r₁) (h₂ : x ≤ r₂)
    (h₃ : l ≤ r₃) (hr : r₁ + r₂ + r₃ ≤ r) :
    Q + X + Ψ + L + C ≤ N + ENNReal.ofReal r := by
  have hsum : q + x + l + c ≤ r := by linarith
  calc Q + X + Ψ + L + C
      ≤ ENNReal.ofReal q + ENNReal.ofReal x + N + ENNReal.ofReal l + ENNReal.ofReal c := by
        gcongr
    _ = N + ENNReal.ofReal (q + x + l + c) := by
        rw [ENNReal.ofReal_add (by positivity) hc, ENNReal.ofReal_add (by positivity) hl,
          ENNReal.ofReal_add hq hx]
        ring
    _ ≤ N + ENNReal.ofReal r := by gcongr

theorem toReal_le_of_le_add_ofReal {X N : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) (hN : N ≠ ⊤)
    (h : X ≤ N + ENNReal.ofReal r) : X.toReal ≤ N.toReal + r := by
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hN, ENNReal.ofReal_ne_top⟩) h
  rwa [ENNReal.toReal_add hN ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr] at this

end ModenaSzekelyhidi.Setup

end ConvexIntegration
