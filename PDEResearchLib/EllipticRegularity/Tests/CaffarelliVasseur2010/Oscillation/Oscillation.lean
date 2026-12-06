import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.OscScaling
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.OscLemma6
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.OscLemma8
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Caffarelli–Vasseur, §4–6: the De Giorgi lemmas for the extended problem

For `θ` satisfying inequality (9) (`LocalEnergy Φ`), with `θ*` its harmonic extension:

* `lemma6` — **from `L²` to `L^∞`** (Lemma 6): if `θ* ≤ 2` in `Q*₄` and
  `∫∫_{Q*₄} (θ*)₊² + ∫∫_{Q₄} θ₊² ≤ ε₀`, then `θ ≤ 2 − λ` on `Q₁`. Proof: De Giorgi iteration on
  `C_k = 2 − λ(1 + 2^{−k})` with the energies `A_k`, the barriers `b₁, b₂` (harmonic in half-cubes),
  Poisson-kernel bounds, and the support property `η_k θ*_k = 0` for `z ≥ δᵏ`.
* `lemma8` — **the second lemma** (Lemma 8): if `θ* ≤ 2` in `Q*₄`, `|{θ* ≤ 0} ∩ Q*₄| ≥ |Q*₄|/2` and
  `|{0 < θ* < 1} ∩ Q*₄| ≤ δ₁`, then `∫∫_{Q₁} (θ − 1)₊² + ∫∫_{Q*₁} (θ* − 1)₊² ≤ C √ε₁`. Proof:
  De Giorgi's isoperimetric lemma (Appendix A) on `(x, z)`-slices and propagation in time.
* `proposition9` — **the oscillation lemma** (Proposition 9): if `θ* ≤ 2` in `Q*₁` and
  `|{θ* ≤ 0} ∩ Q*₁| ≥ |Q*₁|/2`, then `θ* ≤ 2 − λ*` in `Q*_{1/16}`.

The cylinders are `Q_r = (−r, 0] × B_r` and `Q*_r = (−r, 0] × B_r × (0, r)` (time scales like space).
`N ≥ 2` as in Proposition 5.

## Structure of the proofs

Proposition 9 applies Lemmas 8 and 6 to `θ̃_k = 2ᵏ(θ − 2) + 2`, which is **not** in `L²`. So the
two lemmas are proved for affine images `u = a θ + c` (`a > 0`) of an `L²` solution `θ`
(`lemma6Core`, `lemma8Core`); inequality (9) for `θ` at all levels is (9) for `u` (rescale the
level). `lemma6Core` also concludes on the larger cube `B₂` (same proof, cubes `B_{2+2^{−k}}`):
Proposition 9 needs the bound on the trace beyond `B_{1/16}` to bound `θ*` up to the lateral
faces of `Q*_{1/16}` (the paper's `b₃` lives on `B*_{1/8}`).

Proposition 9 (`proposition9`): rescale by `4`
(`LocalEnergy.rescale`), choose a level `k₀ ≤ K₊` where `|{0 < θ̃*_{k₀} < 1}| ≤ δ₁`
(`exists_level_small`, the measure of `{θ̃*_k ≤ 0}` grows by `δ₁` otherwise), apply
`lemma8Core` to `θ̃_{k₀}` and `lemma6Core` to `θ̃_{k₀+1}` rescaled once more by `4`, and conclude
with the box barrier (`poissonExt_le_sub_boxBarrier`).

The two cores: `lemma6Core` is `lemma6_main` (`OscLemma6`: the De Giorgi iteration of the paper's
Steps 3–7, with energy tools in `OscEnergy` and cutoffs in `OscCutoff`); `lemma8Core` is
`lemma8_main` (`OscLemma8`: Appendix A on a box `Ω ⊂ B*₄` via `OscSobolev`, the local trace
inequality `OscTrace`, Chebyshev and propagation in time, `OscL8Setup`, `OscL8Steps`).

Helper files: `OscMaxPrinciple` (maximum principle with `limsup` boundary conditions),
`OscBarrier` (explicit harmonic barriers), `OscPoisson` (local boundary behaviour of `θ*`,
comparison on boxes), `OscScaling` (rescaling of (9), cylinders, scale invariance of `θ*`),
`OscMeasurable` (joint measurability of `(t, p) ↦ ∇U(t)(p)`).
-/

open MeasureTheory PDEResLib
open scoped Pointwise

open PDEResLib.Laplace (poissonExtension)

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-! ### The two cores (affine images `a θ + c` of `L²` solutions) -/

variable (N) in
/-- **Lemma 6 for `u = a θ + c`**, with the conclusion on `(−1, 0] × B₂`: the De Giorgi iteration
of the paper's Steps 2–7 on the cubes `B_{2+2^{−k}}` (`OscLemma6.lean`, `lemma6_main`). -/
theorem lemma6Core (hN : 2 ≤ N) (Φ : ℝ) :
    ∃ ε₀ lam : ℝ, 0 < ε₀ ∧ 0 < lam ∧ ∀ a c : ℝ, 0 < a → ∀ θ : ℝ → E → ℝ,
      Measurable (Function.uncurry θ) → (∀ t, MemLp (θ t) 2) → LocalEnergy Φ θ (-4) 0 4 →
      (∀ q ∈ cylStar (N := N) 4, a * ext θ q + c ≤ 2) →
      (∫⁻ q in cylStar (N := N) 4, ENNReal.ofReal (max (a * ext θ q + c) 0 ^ 2)) +
          (∫⁻ q in cyl (N := N) 4, ENNReal.ofReal (max (a * θ q.1 q.2 + c) 0 ^ 2)) ≤
        ENNReal.ofReal ε₀ →
      ∀ t ∈ Set.Ioc (-1 : ℝ) 0, ∀ᵐ x ∂(volume.restrict (BMO.cube (0 : E) 2)),
        a * θ t x + c ≤ 2 - lam :=
  lemma6_main hN Φ

variable (N) in
/-- **Lemma 8 for `u = a θ + c`**: De Giorgi's isoperimetric lemma (Appendix A) on a box
`Ω ⊂ B*₄`, Chebyshev in time, and propagation in time from a `t₀ ≤ −1` (`OscLemma8.lean`,
`lemma8_main`). -/
theorem lemma8Core (hN : 2 ≤ N) (Φ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε₁ : ℝ, 0 < ε₁ → ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ a c : ℝ, 0 < a →
      ∀ θ : ℝ → E → ℝ,
      Measurable (Function.uncurry θ) → (∀ t, MemLp (θ t) 2) → LocalEnergy Φ θ (-4) 0 4 →
      (∀ q ∈ cylStar (N := N) 4, a * ext θ q + c ≤ 2) →
      volume (cylStar (N := N) 4) / 2 ≤
        volume {q | q ∈ cylStar (N := N) 4 ∧ a * ext θ q + c ≤ 0} →
      volume {q | q ∈ cylStar (N := N) 4 ∧ 0 < a * ext θ q + c ∧ a * ext θ q + c < 1} ≤
        ENNReal.ofReal δ₁ →
      (∫⁻ q in cyl (N := N) 1, ENNReal.ofReal (max (a * θ q.1 q.2 + c - 1) 0 ^ 2)) +
          (∫⁻ q in cylStar (N := N) 1, ENNReal.ofReal (max (a * ext θ q + c - 1) 0 ^ 2)) ≤
        ENNReal.ofReal (C * Real.sqrt ε₁) :=
  lemma8_main N hN Φ

/-! ### The paper's statements -/

variable (N) in
/-- **Lemma 6** (Caffarelli–Vasseur): local `L²` to `L^∞` for the extended problem. -/
theorem lemma6 (hN : 2 ≤ N) (Φ : ℝ) :
    ∃ ε₀ lam : ℝ, 0 < ε₀ ∧ 0 < lam ∧ ∀ θ : ℝ → E → ℝ,
      Measurable (Function.uncurry θ) → (∀ t, MemLp (θ t) 2) → LocalEnergy Φ θ (-4) 0 4 →
      (∀ q ∈ cylStar (N := N) 4, ext θ q ≤ 2) →
      (∫⁻ q in cylStar (N := N) 4, ENNReal.ofReal (max (ext θ q) 0 ^ 2)) +
          (∫⁻ q in cyl (N := N) 4, ENNReal.ofReal (max (θ q.1 q.2) 0 ^ 2)) ≤ ENNReal.ofReal ε₀ →
      ∀ t ∈ Set.Ioc (-1 : ℝ) 0, ∀ᵐ x ∂(volume.restrict (BMO.cube (0 : E) 1)), θ t x ≤ 2 - lam := by
  obtain ⟨ε₀, lam, hε₀, hlam, h⟩ := lemma6Core N hN Φ
  refine ⟨ε₀, lam, hε₀, hlam, fun θ hm hL hE hle hsmall t ht => ?_⟩
  have h' := h 1 0 one_pos θ hm hL hE (by simpa using hle) (by simpa using hsmall) t ht
  exact ae_restrict_of_ae_restrict_of_subset (BMO.cube_mono 0 (by norm_num))
    (h'.mono fun x hx => by simpa using hx)

variable (N) in
/-- **Lemma 8** (Caffarelli–Vasseur): the second De Giorgi lemma for the extended problem. -/
theorem lemma8 (hN : 2 ≤ N) (Φ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε₁ : ℝ, 0 < ε₁ → ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ θ : ℝ → E → ℝ,
      Measurable (Function.uncurry θ) → (∀ t, MemLp (θ t) 2) → LocalEnergy Φ θ (-4) 0 4 →
      (∀ q ∈ cylStar (N := N) 4, ext θ q ≤ 2) →
      volume (cylStar (N := N) 4) / 2 ≤ volume {q | q ∈ cylStar (N := N) 4 ∧ ext θ q ≤ 0} →
      volume {q | q ∈ cylStar (N := N) 4 ∧ 0 < ext θ q ∧ ext θ q < 1} ≤ ENNReal.ofReal δ₁ →
      (∫⁻ q in cyl (N := N) 1, ENNReal.ofReal (max (θ q.1 q.2 - 1) 0 ^ 2)) +
          (∫⁻ q in cylStar (N := N) 1, ENNReal.ofReal (max (ext θ q - 1) 0 ^ 2)) ≤
        ENNReal.ofReal (C * Real.sqrt ε₁) := by
  obtain ⟨C, hC, h⟩ := lemma8Core N hN Φ
  refine ⟨C, hC, fun ε₁ hε₁ => ?_⟩
  obtain ⟨δ₁, hδ₁, h'⟩ := h ε₁ hε₁
  refine ⟨δ₁, hδ₁, fun θ hm hL hE hle hhalf hsmall => ?_⟩
  simpa using h' 1 0 one_pos θ hm hL hE (by simpa using hle) (by simpa using hhalf)
    (by simpa using hsmall)

/-! ### Proposition 9 -/

/-- The level map `x ↦ 2ᵏ(x − 2) + 2`, written `2ᵏ x + (2 − 2^{k+1})`. -/
def lvl (k : ℕ) (x : ℝ) : ℝ := 2 ^ k * x + (2 - 2 ^ (k + 1))

theorem lvl_succ (k : ℕ) (x : ℝ) : lvl (k + 1) x = 2 * (lvl k x - 1) := by
  simp only [lvl, pow_succ]; ring

theorem lvl_le_two {k : ℕ} {x : ℝ} (hx : x ≤ 2) : lvl k x ≤ 2 := by
  have : (2 : ℝ) ^ k * x ≤ 2 ^ k * 2 := mul_le_mul_of_nonneg_left hx (by positivity)
  simp only [lvl, pow_succ]; linarith

theorem lvl_nonpos {k : ℕ} {x : ℝ} (hx : x ≤ 0) : lvl k x ≤ 0 := by
  have : (2 : ℝ) ^ k * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hx
  have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  simp only [lvl, pow_succ]; linarith

/-- **Choice of the level** (the paper's `k₀ ≤ K₊`): the sets `{lvl k ∘ g ≤ 0}` increase with `k`
by `{0 < lvl k ∘ g < 1}`, so one of the first `K + 1` of these has measure `≤ δ` when
`μ(Q) ≤ K δ`. -/
theorem exists_level_small {α : Type*} [MeasurableSpace α] {μ : Measure α} {Q : Set α}
    (hQm : MeasurableSet Q) (hQ : μ Q < ⊤) {g : α → ℝ} (hg : Measurable g) {δ : ℝ} (hδ : 0 < δ)
    {K : ℕ} (hK : (μ Q).toReal ≤ K * δ) :
    ∃ k ≤ K, μ {q | q ∈ Q ∧ 0 < lvl k (g q) ∧ lvl k (g q) < 1} ≤ ENNReal.ofReal δ := by
  by_contra hcon
  push Not at hcon
  set A : ℕ → Set α := fun k => {q | q ∈ Q ∧ lvl k (g q) ≤ 0}
  set Cs : ℕ → Set α := fun k => {q | q ∈ Q ∧ 0 < lvl k (g q) ∧ lvl k (g q) < 1}
  have hCm : ∀ k, MeasurableSet (Cs k) := fun k =>
    hQm.inter ((measurableSet_lt measurable_const ((hg.const_mul _).add_const _)).inter
      (measurableSet_lt ((hg.const_mul _).add_const _) measurable_const))
  have hstep : ∀ k, A k ∪ Cs k ⊆ A (k + 1) := by
    rintro k q (⟨hq, h⟩ | ⟨hq, h1, h2⟩) <;> refine ⟨hq, ?_⟩ <;> rw [lvl_succ] <;> linarith
  have hdisj : ∀ k, Disjoint (A k) (Cs k) := fun k =>
    Set.disjoint_left.2 fun q hA hC => absurd hA.2 (not_le.2 hC.2.1)
  have hgrow : ∀ k ≤ K + 1, (k : ENNReal) * ENNReal.ofReal δ ≤ μ (A k) := by
    intro k
    induction k with
    | zero => intro; simp
    | succ k ih =>
      intro hk
      calc ((k + 1 : ℕ) : ENNReal) * ENNReal.ofReal δ
          = (k : ENNReal) * ENNReal.ofReal δ + ENNReal.ofReal δ := by push_cast; ring
        _ ≤ μ (A k) + μ (Cs k) := add_le_add (ih (by omega)) (hcon k (by omega)).le
        _ = μ (A k ∪ Cs k) := (measure_union (hdisj k) (hCm k)).symm
        _ ≤ μ (A (k + 1)) := measure_mono (hstep k)
  have h1 := hgrow (K + 1) le_rfl
  have h2 : μ (A (K + 1)) ≤ μ Q := measure_mono fun q hq => hq.1
  have h3 : μ Q ≤ ENNReal.ofReal (K * δ) := by
    rw [← ENNReal.ofReal_toReal hQ.ne]; exact ENNReal.ofReal_le_ofReal hK
  have h4 : ENNReal.ofReal (K * δ) < ((K + 1 : ℕ) : ENNReal) * ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by push_cast; nlinarith)
  exact absurd (h1.trans (h2.trans h3)) (not_le.2 h4)

variable (N) in
/-- **Proposition 9** (Caffarelli–Vasseur): the oscillation lemma. -/
theorem proposition9 (hN : 2 ≤ N) (Φ : ℝ) :
    ∃ lamStar : ℝ, 0 < lamStar ∧ ∀ θ : ℝ → E → ℝ,
      Measurable (Function.uncurry θ) → (∀ t, MemLp (θ t) 2) → LocalEnergy Φ θ (-1) 0 1 →
      (∀ q ∈ cylStar (N := N) 1, ext θ q ≤ 2) →
      volume (cylStar (N := N) 1) / 2 ≤ volume {q | q ∈ cylStar (N := N) 1 ∧ ext θ q ≤ 0} →
      ∀ q ∈ cylStar (N := N) (1 / 16), ext θ q ≤ 2 - lamStar := by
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
  intro θ hmeas hL2 hLE hle hhalf q hq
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
  have hle1 : ∀ q ∈ cylStar (N := N) 4, ext θ₁ q ≤ 2 := fun q hq => by
    rw [hext1]; exact hle _ (inv_smul_mem_cylStar (ρ := 1) (by norm_num) (by simpa using hq))
  have hle2 : ∀ q ∈ cylStar (N := N) 4, ext θ₂ q ≤ 2 := fun q hq => by
    rw [hext2]
    exact hle1 _ (cylStar_mono (by norm_num)
      (inv_smul_mem_cylStar (ρ := 1) (by norm_num) (by simpa using hq)))
  -- the half-measure hypothesis at scale `4`
  have hvol4 : volume (cylStar (N := N) 4) =
      ENNReal.ofReal (4 ^ (N + 2)) * volume (cylStar (N := N) 1) := by
    have h := volume_cylStar_comp_smul (N := N) (r := 4) (by norm_num) 1 (fun _ => True)
    simpa using h
  have hhalf1 : volume (cylStar (N := N) 4) / 2 ≤
      volume {q | q ∈ cylStar (N := N) 4 ∧ ext θ₁ q ≤ 0} := by
    have h := volume_cylStar_comp_smul (N := N) (r := 4) (by norm_num) 1 (fun q => ext θ q ≤ 0)
    simp only [mul_one] at h
    simp_rw [hext1, h, hvol4, mul_div_assoc]
    gcongr
  -- the level `k₀`
  have hKδ : (volume (cylStar (N := N) 4)).toReal ≤ K * δ₁ := by
    have := Nat.le_ceil ((volume (cylStar (N := N) 4)).toReal / δ₁)
    rw [← hK, div_le_iff₀ hδ₁] at this; exact this
  obtain ⟨k₀, hk₀K, hsmall⟩ := exists_level_small (measurableSet_cylStar 4)
    (volume_cylStar_lt_top 4) (measurable_ext hm1) hδ₁ hKδ
  -- Lemma 8 for `θ̃_{k₀}`
  have h8out := h8' (2 ^ k₀) (2 - 2 ^ (k₀ + 1)) (by positivity) θ₁ hm1 hL1 hE1
    (fun q hq => lvl_le_two (hle1 q hq))
    (hhalf1.trans (measure_mono fun q hq => ⟨hq.1, lvl_nonpos hq.2⟩)) hsmall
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
        ENNReal.ofReal (max (2 ^ (k₀ + 1) * ext θ₂ q + (2 - 2 ^ (k₀ + 1 + 1))) 0 ^ 2)) +
      (∫⁻ q in cyl (N := N) 4,
        ENNReal.ofReal (max (2 ^ (k₀ + 1) * θ₂ q.1 q.2 + (2 - 2 ^ (k₀ + 1 + 1))) 0 ^ 2)) ≤
      ENNReal.ofReal ε₀ := by
    have e1 := lintegral_cylStar_comp_smul (N := N) (r := 4) (by norm_num) 1
      (fun q => ENNReal.ofReal (max (lvl (k₀ + 1) (ext θ₁ q)) 0 ^ 2))
    have e2 := lintegral_cyl_comp_smul (N := N) (r := 4) (by norm_num) 1
      (fun q => ENNReal.ofReal (max (lvl (k₀ + 1) (Function.uncurry θ₁ q)) 0 ^ 2))
    simp only [mul_one] at e1 e2
    have e1' : (∫⁻ q in cylStar (N := N) 4,
        ENNReal.ofReal (max (2 ^ (k₀ + 1) * ext θ₂ q + (2 - 2 ^ (k₀ + 1 + 1))) 0 ^ 2)) =
        ENNReal.ofReal (4 ^ (N + 2)) * (4 * ∫⁻ q in cylStar (N := N) 1,
          ENNReal.ofReal (max (lvl k₀ (ext θ₁ q) - 1) 0 ^ 2)) := by
      rw [← lintegral_const_mul' _ _ (by simp)]
      simp_rw [← hsq, ← e1, hext2]; rfl
    have e2' : (∫⁻ q in cyl (N := N) 4,
        ENNReal.ofReal (max (2 ^ (k₀ + 1) * θ₂ q.1 q.2 + (2 - 2 ^ (k₀ + 1 + 1))) 0 ^ 2)) =
        ENNReal.ofReal (4 ^ (N + 1)) * (4 * ∫⁻ q in cyl (N := N) 1,
          ENNReal.ofReal (max (lvl k₀ (θ₁ q.1 q.2) - 1) 0 ^ 2)) := by
      rw [← lintegral_const_mul' _ _ (by simp)]
      simp_rw [← hsq]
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
            ENNReal.ofReal (max (lvl k₀ (ext θ₁ q) - 1) 0 ^ 2)) +
          ENNReal.ofReal (4 ^ (N + 1)) * (4 * ∫⁻ q in cyl (N := N) 1,
            ENNReal.ofReal (max (lvl k₀ (θ₁ q.1 q.2) - 1) 0 ^ 2))
        ≤ ENNReal.ofReal (4 ^ (N + 3)) * ((∫⁻ q in cyl (N := N) 1,
            ENNReal.ofReal (max (lvl k₀ (θ₁ q.1 q.2) - 1) 0 ^ 2)) +
            ∫⁻ q in cylStar (N := N) 1, ENNReal.ofReal (max (lvl k₀ (ext θ₁ q) - 1) 0 ^ 2)) := by
          rw [← mul_assoc, ← mul_assoc, a1, mul_add, add_comm]
          gcongr
      _ ≤ ENNReal.ofReal (4 ^ (N + 3)) * ENNReal.ofReal (C * √ε₁) := by gcongr; exact h8out
      _ = ENNReal.ofReal (4 ^ (N + 3) * (C * √ε₁)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal ε₀ := ENNReal.ofReal_le_ofReal hCε
  have h6out := h6 (2 ^ (k₀ + 1)) (2 - 2 ^ (k₀ + 1 + 1)) (by positivity) θ₂ hm2 hL2' hE2
    (fun q hq => lvl_le_two (hle2 q hq)) hsmall6
  -- the trace bound `θ(s) ≤ 2 − μ` on `B_{1/8}`
  obtain ⟨⟨hs1, hs2⟩, ⟨hpx, hpz⟩, hp0⟩ := hq
  set s := q.1
  set p := q.2
  have htr : ∀ᵐ y ∂(volume.restrict (BMO.cube (0 : E) (1 / 8))), θ s y ≤ 2 - μ := by
    have h := h6out (16 * s) ⟨by linarith, by linarith⟩
    have h' : ∀ᵐ x ∂(volume.restrict (BMO.cube (0 : E) (16 * (1 / 8)))),
        lvl (k₀ + 1) (θ s ((16 : ℝ)⁻¹ • x)) ≤ 2 - lam := by
      rw [show (16 : ℝ) * (1 / 8) = 2 by norm_num]
      refine h.mono fun x hx => ?_
      have e : θ₂ (16 * s) x = θ s ((16 : ℝ)⁻¹ • x) := by
        simp only [θ₂, θ₁, rescale, smul_smul]
        congr 1 <;> norm_num
        ring
      rw [← e]; exact hx
    refine (ae_cube_of_ae_cube_comp_smul (r := 16) (g := fun y => lvl (k₀ + 1) (θ s y) ≤ 2 - lam)
      (by norm_num) (1 / 8) h').mono fun y hy => ?_
    have hP : (0 : ℝ) < 2 ^ (k₀ + 1) := by positivity
    have hμP : μ * 2 ^ (k₀ + 1) ≤ lam := by
      rw [hμ, mul_assoc]
      have : (1 / 2 : ℝ) ^ (K + 1) * 2 ^ (k₀ + 1) ≤ 1 := by
        rw [one_div, inv_pow, inv_mul_le_one₀ (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    simp only [lvl] at hy
    have : 2 ^ (k₀ + 1) * (θ s y - 2) ≤ -(μ * 2 ^ (k₀ + 1)) := by
      rw [pow_succ 2 (k₀ + 1)] at hy; nlinarith
    nlinarith
  -- the box barrier
  have hbar := poissonExt_le_sub_boxBarrier hN0 (hL2 s) (a := 1 / 8) (h := 1 / 8) (M := 2)
    (μ := μ) (by norm_num) (by norm_num) hμ0.le (fun p' hx hz0 hzh => ?_) htr p ?_
  · have hβ : low ≤ boxBarrier N (1 / 8) (1 / 8) p :=
      boxBarrier_ge hN0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun i => (mem_cube_zero_iff.1 hpx i).le) (by linarith [abs_lt.1 hpz])
    show poissonExtension (θ s) p ≤ 2 - μ * low
    nlinarith
  · refine hle (s, p') ⟨⟨by linarith, hs2⟩, ⟨mem_cube_zero_iff.2 fun i => ?_, ?_⟩, hz0⟩
    · linarith [hx i]
    · rw [abs_of_pos hz0]; linarith
  · exact ⟨BMO.cube_mono 0 (by norm_num) hpx, hp0, by linarith [abs_lt.1 hpz]⟩

end CaffarelliVasseur2010
