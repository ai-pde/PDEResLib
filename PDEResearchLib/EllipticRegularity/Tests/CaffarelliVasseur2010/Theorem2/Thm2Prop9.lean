import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.Oscillation

/-!
# Theorem 2, helpers: the oscillation lemma for affine images, and the oscillation step

* `prop9_affine` — **Proposition 9 for `u = a θ + c`** (`a > 0`, `θ ∈ L²`): the proof of
  `proposition9`, with the cores `lemma6Core`, `lemma8Core` applied to `2ᵏ a θ + (2ᵏ c + 2 − 2ᵏ⁺¹)`.
  The §7 normalizations `θ̃ = a F + b` are affine images of `L²` functions, not `L²` functions.
* `osc_step` — **the oscillation step** (§7, Step 2): if `A ≤ θ* ≤ B` on `Q*₁` (for `θ` and the
  inequality (9) for `±θ`), then `A' ≤ θ* ≤ B'` on `Q*_{1/16}` with `B' − A' ≤ (1 − λ*/4)(B − A)`.
-/

open MeasureTheory PDEResLib
open scoped Pointwise

open PDEResLib.Laplace (poissonExtension poissonExtension_const_mul)

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

theorem lvl_affine (k : ℕ) (a c x : ℝ) :
    lvl k (a * x + c) = (2 ^ k * a) * x + (2 ^ k * c + (2 - 2 ^ (k + 1))) := by
  simp only [lvl]; ring

variable (N) in
/-- **Proposition 9 for `a θ + c`** (`a > 0`, `θ ∈ L²`). -/
theorem prop9_affine (hN : 2 ≤ N) (Φ : ℝ) :
    ∃ lamStar : ℝ, 0 < lamStar ∧ ∀ (a c : ℝ), 0 < a → ∀ θ : ℝ → E → ℝ,
      Measurable (Function.uncurry θ) → (∀ t, MemLp (θ t) 2) → LocalEnergy Φ θ (-1) 0 1 →
      (∀ q ∈ cylStar (N := N) 1, a * ext θ q + c ≤ 2) →
      volume (cylStar (N := N) 1) / 2 ≤
        volume {q | q ∈ cylStar (N := N) 1 ∧ a * ext θ q + c ≤ 0} →
      ∀ q ∈ cylStar (N := N) (1 / 16), a * ext θ q + c ≤ 2 - lamStar := by
  have hN0 : 0 < N := by omega
  set Φ' : ℝ := 16 * max Φ 0 with hΦ'
  obtain ⟨ε₀, lam, hε₀, hlam, h6⟩ := lemma6Core N hN Φ'
  obtain ⟨C, hC, h8⟩ := lemma8Core N hN Φ'
  set ε₁ : ℝ := (ε₀ / (4 ^ (N + 3) * C)) ^ 2 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hCε : 4 ^ (N + 3) * (C * √ε₁) ≤ ε₀ := by
    rw [hε₁, Real.sqrt_sq (by positivity)]; field_simp; exact le_rfl
  obtain ⟨δ₁, hδ₁, h8'⟩ := h8 ε₁ hε₁0
  set K : ℕ := ⌈(volume (cylStar (N := N) 4)).toReal / δ₁⌉₊ with hK
  set μ : ℝ := lam * (1 / 2) ^ (K + 1) with hμ
  set low := boxBarrierLow N (1 / 8) (1 / 8) (1 / 16) (1 / 16)
  have hlow : 0 < low :=
    boxBarrierLow_pos hN0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hμ0 : 0 < μ := by positivity
  refine ⟨μ * low, by positivity, ?_⟩
  intro a c ha θ hmeas hL2 hLE hle hhalf q hq
  -- the rescaled solutions `θ₁ = θ(·/4)`, `θ₂ = θ₁(·/4)`
  set θ₁ := rescale 4 θ with hθ₁
  set θ₂ := rescale 4 θ₁ with hθ₂
  have hL1 : ∀ t, MemLp (θ₁ t) 2 := memLp_rescale (by norm_num) hL2
  have hL2' : ∀ t, MemLp (θ₂ t) 2 := memLp_rescale (by norm_num) hL1
  have hm1 : Measurable (Function.uncurry θ₁) := measurable_rescale hmeas
  have hm2 : Measurable (Function.uncurry θ₂) := measurable_rescale hm1
  have hΦ0 : 0 ≤ max Φ 0 := le_max_right _ _
  have hE1' : LocalEnergy (4 * max Φ 0) θ₁ (-4) 0 4 := by
    have h := LocalEnergy.rescale (r := 4) (by norm_num) hLE
    rwa [show (4 : ℝ) * -1 = -4 by norm_num, mul_zero, mul_one] at h
  have hE1 : LocalEnergy Φ' θ₁ (-4) 0 4 := hE1'.mono (by rw [hΦ']; linarith) le_rfl le_rfl le_rfl
  have hE2 : LocalEnergy Φ' θ₂ (-4) 0 4 := by
    have h1 : LocalEnergy (4 * max Φ 0) θ₁ (-1) 0 1 :=
      hE1'.mono le_rfl (by norm_num) le_rfl (by norm_num)
    have h := LocalEnergy.rescale (r := 4) (by norm_num) h1
    rw [show (4 : ℝ) * -1 = -4 by norm_num, mul_zero, mul_one,
      max_eq_left (by positivity : (0 : ℝ) ≤ 4 * max Φ 0)] at h
    exact h.mono (by rw [hΦ']; linarith) le_rfl le_rfl le_rfl
  have hext1 : ∀ q, ext θ₁ q = ext θ ((4 : ℝ)⁻¹ • q) := ext_rescale (by norm_num) θ
  have hext2 : ∀ q, ext θ₂ q = ext θ₁ ((4 : ℝ)⁻¹ • q) := ext_rescale (by norm_num) θ₁
  have hle1 : ∀ q ∈ cylStar (N := N) 4, a * ext θ₁ q + c ≤ 2 := fun q hq => by
    rw [hext1]; exact hle _ (inv_smul_mem_cylStar (ρ := 1) (by norm_num) (by simpa using hq))
  have hle2 : ∀ q ∈ cylStar (N := N) 4, a * ext θ₂ q + c ≤ 2 := fun q hq => by
    rw [hext2]
    exact hle1 _ (cylStar_mono (by norm_num)
      (inv_smul_mem_cylStar (ρ := 1) (by norm_num) (by simpa using hq)))
  -- the half-measure hypothesis at scale `4`
  have hvol4 : volume (cylStar (N := N) 4) =
      ENNReal.ofReal (4 ^ (N + 2)) * volume (cylStar (N := N) 1) := by
    have h := volume_cylStar_comp_smul (N := N) (r := 4) (by norm_num) 1 (fun _ => True)
    simpa using h
  have hhalf1 : volume (cylStar (N := N) 4) / 2 ≤
      volume {q | q ∈ cylStar (N := N) 4 ∧ a * ext θ₁ q + c ≤ 0} := by
    have h := volume_cylStar_comp_smul (N := N) (r := 4) (by norm_num) 1
      (fun q => a * ext θ q + c ≤ 0)
    simp only [mul_one] at h
    simp_rw [hext1, h, hvol4, mul_div_assoc]
    gcongr
  -- the level `k₀`
  have hKδ : (volume (cylStar (N := N) 4)).toReal ≤ K * δ₁ := by
    have := Nat.le_ceil ((volume (cylStar (N := N) 4)).toReal / δ₁)
    rw [← hK, div_le_iff₀ hδ₁] at this; exact this
  have hg1 : Measurable fun q : ℝ × P => a * ext θ₁ q + c :=
    ((measurable_ext hm1).const_mul a).add_const c
  obtain ⟨k₀, hk₀K, hsmall⟩ := exists_level_small (measurableSet_cylStar 4)
    (volume_cylStar_lt_top 4) hg1 hδ₁ hKδ
  -- Lemma 8 for `θ̃_{k₀}`
  have h8out := h8' (2 ^ k₀ * a) (2 ^ k₀ * c + (2 - 2 ^ (k₀ + 1))) (by positivity) θ₁ hm1 hL1 hE1
    (fun q hq => by rw [← lvl_affine]; exact lvl_le_two (hle1 q hq))
    (hhalf1.trans (measure_mono fun q hq => ⟨hq.1, by rw [← lvl_affine]; exact lvl_nonpos hq.2⟩))
    (by simpa only [lvl_affine] using hsmall)
  -- Lemma 6 for `θ̃_{k₀+1}` at scale `1/4`
  have hsq : ∀ x : ℝ, ENNReal.ofReal (max (lvl (k₀ + 1) x) 0 ^ 2) =
      4 * ENNReal.ofReal (max (lvl k₀ x - 1) 0 ^ 2) := by
    intro x
    rw [lvl_succ, show (4 : ENNReal) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rcases le_total (lvl k₀ x - 1) 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  have hsmall6 : (∫⁻ q in cylStar (N := N) 4,
        ENNReal.ofReal (max ((2 ^ (k₀ + 1) * a) * ext θ₂ q +
          (2 ^ (k₀ + 1) * c + (2 - 2 ^ (k₀ + 1 + 1)))) 0 ^ 2)) +
      (∫⁻ q in cyl (N := N) 4,
        ENNReal.ofReal (max ((2 ^ (k₀ + 1) * a) * θ₂ q.1 q.2 +
          (2 ^ (k₀ + 1) * c + (2 - 2 ^ (k₀ + 1 + 1)))) 0 ^ 2)) ≤
      ENNReal.ofReal ε₀ := by
    have e1 := lintegral_cylStar_comp_smul (N := N) (r := 4) (by norm_num) 1
      (fun q => ENNReal.ofReal (max (lvl (k₀ + 1) (a * ext θ₁ q + c)) 0 ^ 2))
    have e2 := lintegral_cyl_comp_smul (N := N) (r := 4) (by norm_num) 1
      (fun q => ENNReal.ofReal (max (lvl (k₀ + 1) (a * Function.uncurry θ₁ q + c)) 0 ^ 2))
    simp only [mul_one] at e1 e2
    have e1' : (∫⁻ q in cylStar (N := N) 4,
        ENNReal.ofReal (max ((2 ^ (k₀ + 1) * a) * ext θ₂ q +
          (2 ^ (k₀ + 1) * c + (2 - 2 ^ (k₀ + 1 + 1)))) 0 ^ 2)) =
        ENNReal.ofReal (4 ^ (N + 2)) * (4 * ∫⁻ q in cylStar (N := N) 1,
          ENNReal.ofReal (max (lvl k₀ (a * ext θ₁ q + c) - 1) 0 ^ 2)) := by
      rw [← lintegral_const_mul' _ _ (by simp)]
      simp_rw [← hsq, ← lvl_affine, ← e1, hext2]
    have e2' : (∫⁻ q in cyl (N := N) 4,
        ENNReal.ofReal (max ((2 ^ (k₀ + 1) * a) * θ₂ q.1 q.2 +
          (2 ^ (k₀ + 1) * c + (2 - 2 ^ (k₀ + 1 + 1)))) 0 ^ 2)) =
        ENNReal.ofReal (4 ^ (N + 1)) * (4 * ∫⁻ q in cyl (N := N) 1,
          ENNReal.ofReal (max (lvl k₀ (a * θ₁ q.1 q.2 + c) - 1) 0 ^ 2)) := by
      rw [← lintegral_const_mul' _ _ (by simp)]
      simp_rw [← hsq, ← lvl_affine]
      exact e2
    rw [e1', e2']
    have a1 : ENNReal.ofReal (4 ^ (N + 2)) * 4 = ENNReal.ofReal (4 ^ (N + 3)) := by
      rw [show (4 : ENNReal) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by positivity)]
      ring_nf
    have a2 : ENNReal.ofReal (4 ^ (N + 1)) * 4 ≤ ENNReal.ofReal (4 ^ (N + 3)) := by
      rw [show (4 : ENNReal) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by
        rw [show (4 : ℝ) ^ (N + 3) = 4 ^ (N + 1) * 16 by ring]
        nlinarith [pow_pos (by norm_num : (0:ℝ) < 4) (N + 1)])
    calc ENNReal.ofReal (4 ^ (N + 2)) * (4 * ∫⁻ q in cylStar (N := N) 1,
            ENNReal.ofReal (max (lvl k₀ (a * ext θ₁ q + c) - 1) 0 ^ 2)) +
          ENNReal.ofReal (4 ^ (N + 1)) * (4 * ∫⁻ q in cyl (N := N) 1,
            ENNReal.ofReal (max (lvl k₀ (a * θ₁ q.1 q.2 + c) - 1) 0 ^ 2))
        ≤ ENNReal.ofReal (4 ^ (N + 3)) * ((∫⁻ q in cyl (N := N) 1,
            ENNReal.ofReal (max (lvl k₀ (a * θ₁ q.1 q.2 + c) - 1) 0 ^ 2)) +
            ∫⁻ q in cylStar (N := N) 1,
              ENNReal.ofReal (max (lvl k₀ (a * ext θ₁ q + c) - 1) 0 ^ 2)) := by
          rw [← mul_assoc, ← mul_assoc, a1, mul_add, add_comm]
          gcongr
      _ ≤ ENNReal.ofReal (4 ^ (N + 3)) * ENNReal.ofReal (C * √ε₁) := by
          gcongr; simpa only [lvl_affine] using h8out
      _ = ENNReal.ofReal (4 ^ (N + 3) * (C * √ε₁)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal ε₀ := ENNReal.ofReal_le_ofReal hCε
  have h6out := h6 (2 ^ (k₀ + 1) * a) (2 ^ (k₀ + 1) * c + (2 - 2 ^ (k₀ + 1 + 1))) (by positivity) θ₂
    hm2 hL2' hE2 (fun q hq => by rw [← lvl_affine]; exact lvl_le_two (hle2 q hq)) hsmall6
  -- the trace bound `a θ(s) + c ≤ 2 − μ` on `B_{1/8}`
  obtain ⟨⟨hs1, hs2⟩, ⟨hpx, hpz⟩, hp0⟩ := hq
  set s := q.1
  set p := q.2
  have htr : ∀ᵐ y ∂(volume.restrict (BMO.cube (0 : E) (1 / 8))), a * θ s y + c ≤ 2 - μ := by
    have h := h6out (16 * s) ⟨by linarith, by linarith⟩
    have h' : ∀ᵐ x ∂(volume.restrict (BMO.cube (0 : E) (16 * (1 / 8)))),
        lvl (k₀ + 1) (a * θ s ((16 : ℝ)⁻¹ • x) + c) ≤ 2 - lam := by
      rw [show (16 : ℝ) * (1 / 8) = 2 by norm_num]
      refine h.mono fun x hx => ?_
      have e : θ₂ (16 * s) x = θ s ((16 : ℝ)⁻¹ • x) := by
        simp only [θ₂, θ₁, rescale, smul_smul]
        congr 1 <;> norm_num
        ring
      rw [lvl_affine, ← e]; exact hx
    refine (ae_cube_of_ae_cube_comp_smul (r := 16)
      (g := fun y => lvl (k₀ + 1) (a * θ s y + c) ≤ 2 - lam) (by norm_num) (1 / 8) h').mono
      fun y hy => ?_
    have hP : (0 : ℝ) < 2 ^ (k₀ + 1) := by positivity
    have hμP : μ * 2 ^ (k₀ + 1) ≤ lam := by
      rw [hμ, mul_assoc]
      have : (1 / 2 : ℝ) ^ (K + 1) * 2 ^ (k₀ + 1) ≤ 1 := by
        rw [one_div, inv_pow, inv_mul_le_one₀ (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    simp only [lvl] at hy
    have : 2 ^ (k₀ + 1) * (a * θ s y + c - 2) ≤ -(μ * 2 ^ (k₀ + 1)) := by
      rw [pow_succ 2 (k₀ + 1)] at hy; nlinarith
    nlinarith
  -- the box barrier, for `θ` with the levels `(2 − c)/a`, `μ/a`
  have htr' : ∀ᵐ y ∂(volume.restrict (BMO.cube (0 : E) (1 / 8))), θ s y ≤ (2 - c) / a - μ / a := by
    refine htr.mono fun y hy => ?_
    rw [← sub_div, le_div_iff₀ ha]; linarith
  have hbar := poissonExt_le_sub_boxBarrier hN0 (hL2 s) (a := 1 / 8) (h := 1 / 8) (M := (2 - c) / a)
    (μ := μ / a) (by norm_num) (by norm_num) (by positivity) (fun p' hx hz0 hzh => ?_) htr' p ?_
  · have hβ : low ≤ boxBarrier N (1 / 8) (1 / 8) p :=
      boxBarrier_ge hN0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun i => (mem_cube_zero_iff.1 hpx i).le) (by linarith [abs_lt.1 hpz])
    have hb' : poissonExtension (θ s) p ≤ (2 - c) / a - μ / a * boxBarrier N (1 / 8) (1 / 8) p
        := hbar
    show a * poissonExtension (θ s) p + c ≤ 2 - μ * low
    have : a * poissonExtension (θ s) p ≤ (2 - c) - μ * boxBarrier N (1 / 8) (1 / 8) p := by
      have := mul_le_mul_of_nonneg_left hb' ha.le
      rw [mul_sub, mul_div_cancel₀ _ ha.ne', ← mul_assoc, mul_div_cancel₀ _ ha.ne'] at this
      exact this
    nlinarith
  · have := hle (s, p') ⟨⟨by linarith, hs2⟩, ⟨mem_cube_zero_iff.2 fun i => ?_, ?_⟩, hz0⟩
    · have h' : a * poissonExtension (θ s) p' + c ≤ 2 := this
      rw [le_div_iff₀ ha]; linarith
    · linarith [hx i]
    · rw [abs_of_pos hz0]; linarith
  · exact ⟨BMO.cube_mono 0 (by norm_num) hpx, hp0, by linarith [abs_lt.1 hpz]⟩

/-! ### The oscillation step -/

variable (N) in
/-- **The oscillation step** (§7, Step 2): one application of the oscillation lemma to the
normalized `θ̃ = (4/(B − A))(θ − (A + B)/2)` or to `−θ̃` reduces the oscillation of `θ*` from
`Q*₁` to `Q*_{1/16}` by the factor `1 − λ*/4`. -/
theorem osc_step (hN : 2 ≤ N) (Φ : ℝ) :
    ∃ lamStar : ℝ, 0 < lamStar ∧ lamStar ≤ 1 ∧ ∀ θ : ℝ → E → ℝ,
      Measurable (Function.uncurry θ) → (∀ t, MemLp (θ t) 2) → LocalEnergy Φ θ (-1) 0 1 →
      LocalEnergy Φ (fun t x => -θ t x) (-1) 0 1 →
      ∀ A B : ℝ, A < B → (∀ q ∈ cylStar (N := N) 1, A ≤ ext θ q ∧ ext θ q ≤ B) →
      ∃ A' B' : ℝ, B' - A' ≤ (1 - lamStar / 4) * (B - A) ∧
        ∀ q ∈ cylStar (N := N) (1 / 16), A' ≤ ext θ q ∧ ext θ q ≤ B' := by
  obtain ⟨lam, hlam, h9⟩ := prop9_affine N hN Φ
  refine ⟨min lam 1, by positivity, min_le_right _ _, fun θ hm hL hLE hLE' A B hAB hbd => ?_⟩
  set ω := B - A with hω
  have hω0 : 0 < ω := by linarith
  set a : ℝ := 4 / ω with ha
  have ha0 : 0 < a := by positivity
  have haω : a * ω = 4 := by rw [ha]; field_simp
  set c : ℝ := -(a * ((A + B) / 2)) with hc
  have hlam1 : min lam 1 ≤ lam := min_le_left _ _
  have hlam0 : 0 < min lam 1 := by positivity
  -- `θ̃* = a θ* + c ∈ [−2, 2]` on `Q*₁`
  have hnorm : ∀ q ∈ cylStar (N := N) 1, a * ext θ q + c ≤ 2 ∧ -2 ≤ a * ext θ q + c := by
    intro q hq
    obtain ⟨h1, h2⟩ := hbd q hq
    have e : a * ext θ q + c = a * (ext θ q - (A + B) / 2) := by rw [hc]; ring
    rw [e]
    constructor <;> nlinarith
  have hext_neg : ∀ q, ext (fun t x => -θ t x) q = -ext θ q := fun q => by
    simp only [ext]
    have := poissonExtension_const_mul (-1) (θ q.1) q.2
    simp only [neg_one_mul] at this
    exact this
  have hmeas : Measurable fun q : ℝ × P => a * ext θ q + c :=
    ((measurable_ext hm).const_mul a).add_const c
  by_cases hhalf : volume (cylStar (N := N) 1) / 2 ≤
      volume {q | q ∈ cylStar (N := N) 1 ∧ a * ext θ q + c ≤ 0}
  · -- `θ̃* ≤ 2 − λ*` on `Q*_{1/16}`
    have h := h9 a c ha0 θ hm hL hLE (fun q hq => (hnorm q hq).1) hhalf
    refine ⟨A, B - ω * min lam 1 / 4, ?_, fun q hq => ?_⟩
    · rw [hω]; nlinarith
    obtain ⟨h1, _⟩ := hbd q (cylStar_mono (by norm_num) hq)
    refine ⟨h1, ?_⟩
    have h' := h q hq
    have e : a * ext θ q + c = a * (ext θ q - (A + B) / 2) := by rw [hc]; ring
    rw [e] at h'
    have : a * (ext θ q - (A + B) / 2) ≤ a * (ω / 2 - ω * min lam 1 / 4) := by
      have : a * (ω / 2 - ω * min lam 1 / 4) = 2 - min lam 1 := by
        rw [show ω / 2 - ω * min lam 1 / 4 = ω * (1 / 2 - min lam 1 / 4) by ring, ← mul_assoc, haω]
        ring
      rw [this]; linarith
    have := le_of_mul_le_mul_left this ha0
    rw [hω] at this ⊢; linarith
  · -- `−θ̃* ≤ 2 − λ*` on `Q*_{1/16}`
    push_neg at hhalf
    have hm' : Measurable (Function.uncurry fun t x => -θ t x) := hm.neg
    have hL' : ∀ t, MemLp (fun x => -θ t x) 2 := fun t => (hL t).neg
    have hcompl : volume (cylStar (N := N) 1) / 2 ≤
        volume {q | q ∈ cylStar (N := N) 1 ∧ a * ext (fun t x => -θ t x) q + -c ≤ 0} := by
      set S₁ := {q | q ∈ cylStar (N := N) 1 ∧ a * ext θ q + c ≤ 0}
      set S₂ := {q | q ∈ cylStar (N := N) 1 ∧ 0 < a * ext θ q + c}
      have hS₂m : MeasurableSet S₂ :=
        (measurableSet_cylStar 1).inter (measurableSet_lt measurable_const hmeas)
      have hsplit : volume (cylStar (N := N) 1) = volume S₁ + volume S₂ := by
        rw [← measure_union (Set.disjoint_left.2 fun q h1 h2 => absurd h1.2 (not_le.2 h2.2)) hS₂m]
        congr 1; ext q
        simp only [S₁, S₂, Set.mem_union, Set.mem_setOf_eq]
        constructor
        · intro h; by_cases h0 : a * ext θ q + c ≤ 0
          · exact Or.inl ⟨h, h0⟩
          · exact Or.inr ⟨h, not_le.1 h0⟩
        · rintro (h | h) <;> exact h.1
      have hsub : S₂ ⊆ {q | q ∈ cylStar (N := N) 1 ∧ a * ext (fun t x => -θ t x) q + -c ≤ 0} := by
        intro q hq
        refine ⟨hq.1, ?_⟩
        rw [hext_neg]; linarith [hq.2]
      refine le_trans ?_ (measure_mono hsub)
      by_contra hcon
      push_neg at hcon
      have := ENNReal.add_lt_add hhalf hcon
      rw [← hsplit, ENNReal.add_halves] at this
      exact lt_irrefl _ this
    have h := h9 a (-c) ha0 (fun t x => -θ t x) hm' hL' hLE' (fun q hq => by
      rw [hext_neg]; linarith [(hnorm q hq).2]) hcompl
    refine ⟨A + ω * min lam 1 / 4, B, ?_, fun q hq => ?_⟩
    · rw [hω]; nlinarith
    obtain ⟨_, h2⟩ := hbd q (cylStar_mono (by norm_num) hq)
    refine ⟨?_, h2⟩
    have h' := h q hq
    rw [hext_neg] at h'
    have e : a * -ext θ q + -c = a * ((A + B) / 2 - ext θ q) := by rw [hc]; ring
    rw [e] at h'
    have : a * ((A + B) / 2 - ext θ q) ≤ a * (ω / 2 - ω * min lam 1 / 4) := by
      have : a * (ω / 2 - ω * min lam 1 / 4) = 2 - min lam 1 := by
        rw [show ω / 2 - ω * min lam 1 / 4 = ω * (1 / 2 - min lam 1 / 4) by ring, ← mul_assoc, haω]
        ring
      rw [this]; linarith
    have := le_of_mul_le_mul_left this ha0
    rw [hω] at this ⊢; linarith

end CaffarelliVasseur2010
