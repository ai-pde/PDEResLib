import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBDefs
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Harmonic.Sequences
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.HalfSpace.PoissonIntegral

/-!
# Appendix B: the free term `P(t − t₁) ∗ b` in a Galilean frame

`freeTerm b t₁ c (t, x) = (P_{t−t₁} ∗ b)(x − (t − t₁)c)` is smooth for `t > t₁`; at distance `δ` from
the initial time it is Lipschitz and has second differences `O(|v|²)`, with constants linear in
`‖b‖_∞` and depending on `δ` and on the frame velocity through `1 + |c|`.

## Proof

`freeTerm b t₁ c = U ∘ G`, where `U = poissonExtension b` is the harmonic extension of `b` to the
half-space `ℝᴺ⁺¹₊` (harmonic, `|U| ≤ M`) and `G(t, x) = (x − (t − t₁)c, t − t₁)` is affine with
linear part of norm `≤ 2(1 + |c|)`. No derivative of the kernel is needed:

* the interior Lipschitz estimate for bounded harmonic functions
  (`PDEResLib.Laplace.norm_sub_le_of_bounded`) gives `|U(y) − U(y')| ≤ C M |y − y'| / δ` whenever
  `y` is at height `≥ δ` (`harmonic_abs_sub_le`; far points are handled by `|U| ≤ M`);
* the second difference `U(y + h) + U(y − h) − 2U(y) = W(y) − W(y − h)` with the harmonic
  `W = U(· + h) − U`, which is `O(M |h| / δ)` by the previous bound, so the Lipschitz estimate for
  `W` gives `O(M |h|² / δ²)` (`harmonic_second_diff_le`).
-/

open MeasureTheory Set InnerProductSpace
open scoped Laplacian


open PDEResLib.Laplace (halfSpacePoissonKernel halfSpacePoissonKernel_pos
  harmonicOnNhd_poissonExtension integrable_halfSpacePoissonKernel integral_halfSpacePoissonKernel
  isOpen_lt_snd poissonExtension poissonExtension_toLp upperHalfSpace)
noncomputable section

namespace CaffarelliVasseur2010

/-! ### Interior estimates for bounded harmonic functions on `ℝᵐ⁺¹` -/

section Harmonic

variable {m : ℕ}

/-- The model `ℝᵐ × ℝ = ℝᵐ⁺¹` of the half-space setting. -/
local notation "ℝᵐ⁺¹" => WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)

/-- `dim (ℝᵐ × ℝ) = m + 1`. -/
theorem finrank_prod_real :
    Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) = m + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m) × ℝ)).finrank_eq, Module.finrank_prod,
    finrank_euclideanSpace_fin, Module.finrank_self]

/-- Local Lipschitz bound `|u z − u z'| ≤ ((m+1)/(R/2)) M ‖z − z'‖` on `B(x, R/2)` for a function
harmonic (Mathlib's sense) on `Ω ⊇ B̄(x, R)` and bounded by `M` there. -/
theorem harmonic_norm_sub_le {Ω : Set (ℝᵐ⁺¹)} (hΩ : IsOpen Ω) {u : ℝᵐ⁺¹ → ℝ}
    (hu : HarmonicOnNhd u Ω) {x : ℝᵐ⁺¹} {R : ℝ} (hR : 0 < R)
    (hB : Metric.closedBall x R ⊆ Ω) {M : ℝ} (hM : ∀ y ∈ Metric.closedBall x R, |u y| ≤ M)
    {z z' : ℝᵐ⁺¹} (hz : z ∈ Metric.ball x (R / 2)) (hz' : z' ∈ Metric.ball x (R / 2)) :
    |u z - u z'| ≤ ((m : ℝ) + 1) / (R / 2) * M * ‖z - z'‖ := by
  have h := PDEResLib.Laplace.norm_sub_le_of_bounded hΩ hu.contDiffOn
    (fun y hy => (hu y hy).2.self_of_nhds) hR hB hM hz hz'
  rw [finrank_prod_real, Nat.cast_add, Nat.cast_one] at h
  simpa only [Real.norm_eq_abs] using h

/-- A harmonic function on `Ω` with `|u| ≤ M` everywhere satisfies
`|u y − u y'| ≤ (2(m+2)/r) M ‖y − y'‖` for every `y'` whenever `B̄(y, r) ⊆ Ω`. -/
theorem harmonic_abs_sub_le {Ω : Set (ℝᵐ⁺¹)} (hΩ : IsOpen Ω) {u : ℝᵐ⁺¹ → ℝ}
    (hu : HarmonicOnNhd u Ω) {M : ℝ} (hM : ∀ z, |u z| ≤ M) {y : ℝᵐ⁺¹} {r : ℝ} (hr : 0 < r)
    (hB : Metric.closedBall y r ⊆ Ω) (y' : ℝᵐ⁺¹) :
    |u y - u y'| ≤ 2 * ((m : ℝ) + 2) / r * M * ‖y - y'‖ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rcases lt_or_ge ‖y - y'‖ (r / 2) with h | h
  · have hy' : y' ∈ Metric.ball y (r / 2) := by rwa [Metric.mem_ball, dist_comm, dist_eq_norm]
    refine (harmonic_norm_sub_le hΩ hu hr hB (fun z _ => hM z)
      (Metric.mem_ball_self (half_pos hr)) hy').trans ?_
    have hc : ((m : ℝ) + 1) / (r / 2) ≤ 2 * ((m : ℝ) + 2) / r := by
      rw [div_le_div_iff₀ (half_pos hr) hr]; nlinarith
    gcongr
  · calc |u y - u y'| ≤ |u y| + |u y'| := abs_sub _ _
      _ ≤ ((m : ℝ) + 2) * M := by nlinarith [hM y, hM y']
      _ = 2 * ((m : ℝ) + 2) / r * M * (r / 2) := by field_simp
      _ ≤ _ := by gcongr

/-- `u(· + h)` is harmonic at `z` when `u` is harmonic at `z + h`. -/
theorem harmonicAt_comp_add_right {u : ℝᵐ⁺¹ → ℝ} {z h : ℝᵐ⁺¹} (hu : HarmonicAt u (z + h)) :
    HarmonicAt (fun w => u (w + h)) z := by
  refine ⟨hu.1.comp z (contDiffAt_id.add contDiffAt_const), ?_⟩
  filter_upwards [((continuous_add_const h).tendsto z).eventually hu.2] with w hw
  rw [Pi.zero_apply, PDEResLib.Laplace.laplacian_comp_add_right]
  exact hw

/-- **Second differences of bounded harmonic functions**: if `|u| ≤ M` and `u` is harmonic on
`Ω ⊇ B̄(y, r) ∪ B̄(y + h, r)`, then `|u(y + h) + u(y − h) − 2u(y)| ≤ (16(m+2)²/r²) M ‖h‖²`. -/
theorem harmonic_second_diff_le {Ω : Set (ℝᵐ⁺¹)} (hΩ : IsOpen Ω) {u : ℝᵐ⁺¹ → ℝ}
    (hu : HarmonicOnNhd u Ω) {M : ℝ} (hM : ∀ z, |u z| ≤ M) {y h : ℝᵐ⁺¹} {r : ℝ} (hr : 0 < r)
    (hB : Metric.closedBall y r ⊆ Ω) (hB' : Metric.closedBall (y + h) r ⊆ Ω) :
    |u (y + h) + u (y - h) - 2 * u y| ≤ 16 * ((m : ℝ) + 2) ^ 2 / r ^ 2 * M * ‖h‖ ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rcases lt_or_ge ‖h‖ (r / 4) with hh | hh
  · -- `W = u(· + h) − u` is harmonic on `Ω' = Ω ∩ (Ω − h)` and `O(M ‖h‖ / r)` on `B̄(y, r/2)`
    set Ω' := Ω ∩ (fun z => z + h) ⁻¹' Ω
    have hΩ' : IsOpen Ω' := hΩ.inter (hΩ.preimage (continuous_add_const h))
    have hW : HarmonicOnNhd (fun z => u (z + h) - u z) Ω' := fun z hz =>
      (harmonicAt_comp_add_right (hu _ hz.2)).sub (hu z hz.1)
    have hsub : ∀ z ∈ Metric.closedBall y (r / 2), Metric.closedBall z (r / 2) ⊆ Ω :=
      fun z hz w hw => hB (by
        rw [Metric.mem_closedBall] at hz hw ⊢
        linarith [dist_triangle w z y])
    have hB2 : Metric.closedBall y (r / 2) ⊆ Ω' := fun z hz =>
      ⟨hsub z hz (Metric.mem_closedBall_self (half_pos hr).le), hB' (by
        rw [Metric.mem_closedBall] at hz
        show dist (z + h) (y + h) ≤ r
        rw [dist_add_right]; linarith)⟩
    have hWM : ∀ z ∈ Metric.closedBall y (r / 2),
        |u (z + h) - u z| ≤ 2 * ((m : ℝ) + 2) / (r / 2) * M * ‖h‖ := fun z hz => by
      rw [abs_sub_comm]
      simpa only [sub_add_cancel_left, norm_neg] using
        harmonic_abs_sub_le hΩ hu hM (half_pos hr) (hsub z hz) (z + h)
    have hyh : y - h ∈ Metric.ball y (r / 2 / 2) := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
    have key := harmonic_norm_sub_le hΩ' hW (half_pos hr) hB2 hWM
      (Metric.mem_ball_self (half_pos (half_pos hr))) hyh
    simp only [sub_add_cancel, sub_sub_cancel] at key
    calc |u (y + h) + u (y - h) - 2 * u y| = |u (y + h) - u y - (u y - u (y - h))| := by
          ring_nf
      _ ≤ ((m : ℝ) + 1) / (r / 2 / 2) * (2 * ((m : ℝ) + 2) / (r / 2) * M * ‖h‖) * ‖h‖ := key
      _ = 16 * (((m : ℝ) + 1) * ((m : ℝ) + 2)) / r ^ 2 * M * ‖h‖ ^ 2 := by field_simp; ring
      _ ≤ _ := by gcongr; nlinarith
  · have h2 : r ^ 2 / 16 ≤ ‖h‖ ^ 2 := by nlinarith
    calc |u (y + h) + u (y - h) - 2 * u y| ≤ |u (y + h)| + |u (y - h)| + 2 * |u y| := by
          have := abs_add_three (u (y + h)) (u (y - h)) (-(2 * u y))
          rw [abs_neg, abs_mul, abs_two] at this
          simpa only [← sub_eq_add_neg] using this
      _ ≤ ((m : ℝ) + 2) ^ 2 * M := by
          nlinarith [hM y, hM (y + h), hM (y - h), mul_nonneg (by positivity : (0 : ℝ) ≤ m ^ 2 + 4 * m) hM0]
      _ = 16 * ((m : ℝ) + 2) ^ 2 / r ^ 2 * M * (r ^ 2 / 16) := by field_simp
      _ ≤ _ := by gcongr

end Harmonic

/-! ### The free term as a harmonic extension in Galilean coordinates -/

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The Galilean change of variables `(t, x) ↦ (x − (t − t₁)c, t − t₁)` into `ℝᴺ × ℝ`. -/
def galileo (t₁ : ℝ) (c : E) (p : ℝ × E) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (p.2 - (p.1 - t₁) • c, p.1 - t₁)

/-- The linear part `(s, w) ↦ (w − s c, s)` of `galileo`. -/
def galLin (c : E) (v : ℝ × E) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (v.2 - v.1 • c, v.1)

/-- `galileo (p + v) = galileo p + galLin v`. -/
theorem galileo_add (t₁ : ℝ) (c : E) (p v : ℝ × E) :
    galileo t₁ c (p + v) = galileo t₁ c p + galLin c v := by
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_ <;> simp only [galileo, galLin, WithLp.ofLp_add, WithLp.ofLp_toLp,
    Prod.fst_add, Prod.snd_add, Prod.mk_add_mk] <;> module

/-- `galileo (p − v) = galileo p − galLin v`. -/
theorem galileo_sub (t₁ : ℝ) (c : E) (p v : ℝ × E) :
    galileo t₁ c (p - v) = galileo t₁ c p - galLin c v := by
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_ <;> simp only [galileo, galLin, WithLp.ofLp_sub, WithLp.ofLp_toLp,
    Prod.fst_sub, Prod.snd_sub, Prod.mk_sub_mk] <;> module

/-- `‖galLin c v‖ ≤ 2(1 + V)‖v‖` for `‖c‖ ≤ V`. -/
theorem norm_galLin_le {c : E} {V : ℝ} (hc : ‖c‖ ≤ V) (v : ℝ × E) :
    ‖galLin c v‖ ≤ 2 * (1 + V) * ‖v‖ := by
  have h1 : |v.1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le v
  have h2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  have hV : 0 ≤ V := (norm_nonneg _).trans hc
  have h3 : ‖v.2 - v.1 • c‖ ≤ ‖v‖ + ‖v‖ * V := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
  have hn : ‖galLin c v‖ ≤ ‖v.2 - v.1 • c‖ + |v.1| := by
    rw [WithLp.prod_norm_eq_of_L2, Real.sqrt_le_left (by positivity)]
    simp only [galLin, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
    nlinarith [mul_nonneg (norm_nonneg (v.2 - v.1 • c)) (abs_nonneg v.1), sq_abs v.1]
  nlinarith [norm_nonneg v]

/-- Points at height `≥ δ` have their closed `δ/2`-ball in the upper half-space. -/
theorem closedBall_subset_upperHalfSpace {δ : ℝ} (hδ : 0 < δ) {y : WithLp 2 (E × ℝ)}
    (hy : δ ≤ (WithLp.ofLp y).2) :
    Metric.closedBall y (δ / 2) ⊆ upperHalfSpace E := fun z hz => by
  have h := WithLp.norm_snd_le (x := z - y)
  rw [← dist_eq_norm] at h
  have h' : |(WithLp.ofLp z).2 - (WithLp.ofLp y).2| ≤ δ / 2 := by
    refine le_trans ?_ (h.trans (Metric.mem_closedBall.mp hz))
    simp [Real.norm_eq_abs]
  show 0 < (WithLp.ofLp z).2
  linarith [(abs_le.mp h').1]

/-- `freeTerm b t₁ c p = U(galileo p)` for `p.1 > t₁`, `U = poissonExtension b`. -/
theorem freeTerm_eq_poissonExt (b : E → ℝ) {t₁ : ℝ} (c : E) {p : ℝ × E} (hp : t₁ < p.1) :
    freeTerm b t₁ c p = poissonExtension b (galileo t₁ c p) := by
  rw [freeTerm, galileo, poissonExtension_toLp (sub_pos.2 hp)]

/-- `|P_z ∗ b| ≤ M` when `|b| ≤ M`. -/
theorem abs_poissonExt_le_of_abs_le {b : E → ℝ} {M : ℝ}
    (hbM : ∀ x, |b x| ≤ M) (y : WithLp 2 (E × ℝ)) :
    |poissonExtension b y| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbM 0)
  rw [poissonExtension]
  split_ifs with hz
  · set z := (WithLp.ofLp y).2
    set x := (WithLp.ofLp y).1
    have hK : Integrable (fun w => halfSpacePoissonKernel E z (x - w) * M) :=
      ((integrable_halfSpacePoissonKernel hz).comp_sub_left x).mul_const M
    have hle : ∀ w, ‖halfSpacePoissonKernel E z (x - w) * b w‖ ≤
        halfSpacePoissonKernel E z (x - w) * M := fun w => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (halfSpacePoissonKernel_pos hz _),
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hbM w) (halfSpacePoissonKernel_pos hz _).le
    have h := norm_integral_le_of_norm_le hK (Filter.Eventually.of_forall hle)
    rwa [integral_mul_const, integral_sub_left_eq_self (halfSpacePoissonKernel E z)
      volume x, integral_halfSpacePoissonKernel hz, one_mul, Real.norm_eq_abs] at h
  · simpa using hM0

/-- **Free term bounds**: Lipschitz and `C^{1,1}` second differences on `[t₁ + δ, ∞) × ℝᴺ`. -/
theorem freeTerm_bounds (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ (b : E → ℝ) (M V t₁ : ℝ) (c : E), Measurable b → (∀ x, |b x| ≤ M) → ‖c‖ ≤ V →
      (∀ p q : ℝ × E, t₁ + δ ≤ p.1 → t₁ + δ ≤ q.1 →
        |freeTerm b t₁ c p - freeTerm b t₁ c q| ≤ K * M * (1 + V) * dist p q) ∧
      ∀ p v : ℝ × E, t₁ + δ ≤ p.1 - ‖v‖ →
        |freeTerm b t₁ c (p + v) + freeTerm b t₁ c (p - v) - 2 * freeTerm b t₁ c p|
          ≤ K * M * (1 + V) ^ 2 * ‖v‖ ^ 2 := by
  refine ⟨8 * ((N : ℝ) + 2) / δ + 256 * ((N : ℝ) + 2) ^ 2 / δ ^ 2,
    fun b M V t₁ c hb hbM hc => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbM 0)
  have hV : 0 ≤ V := (norm_nonneg _).trans hc
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set U := poissonExtension b
  have hU : HarmonicOnNhd U (upperHalfSpace E) :=
    harmonicOnNhd_poissonExtension (q := ⊤)
      (memLp_top_of_bound hb.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hbM x))
  have hUM : ∀ z, |U z| ≤ M := abs_poissonExt_le_of_abs_le hbM
  have hΩ : IsOpen (upperHalfSpace E) := isOpen_lt_snd 0
  have hball : ∀ p : ℝ × E, t₁ + δ ≤ p.1 →
      Metric.closedBall (galileo t₁ c p) (δ / 2) ⊆ upperHalfSpace E :=
    fun p hp => closedBall_subset_upperHalfSpace hδ (by simp only [galileo]; linarith)
  refine ⟨fun p q hp hq => ?_, fun p v hpv => ?_⟩
  · rw [freeTerm_eq_poissonExt b c (by linarith), freeTerm_eq_poissonExt b c (by linarith)]
    have h := harmonic_abs_sub_le hΩ hU hUM (half_pos hδ) (hball p hp) (galileo t₁ c q)
    have hq' : galileo t₁ c q = galileo t₁ c p - galLin c (p - q) := by
      rw [← galileo_sub, sub_sub_cancel]
    have hpq : galileo t₁ c p - galileo t₁ c q = galLin c (p - q) := by rw [hq', sub_sub_cancel]
    rw [hpq] at h
    calc _ ≤ 2 * ((N : ℝ) + 2) / (δ / 2) * M * ‖galLin c (p - q)‖ := h
      _ ≤ 2 * ((N : ℝ) + 2) / (δ / 2) * M * (2 * (1 + V) * ‖p - q‖) := by
          gcongr; exact norm_galLin_le hc _
      _ = 8 * ((N : ℝ) + 2) / δ * M * (1 + V) * dist p q := by
          rw [dist_eq_norm]; field_simp; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have hv1 : |v.1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le v
    have hp : t₁ + δ ≤ p.1 := by linarith [norm_nonneg v]
    have hp1 : t₁ + δ ≤ (p + v).1 := by simp only [Prod.fst_add]; linarith [(abs_le.mp hv1).1]
    have hp2 : t₁ + δ ≤ (p - v).1 := by simp only [Prod.fst_sub]; linarith [(abs_le.mp hv1).2]
    rw [freeTerm_eq_poissonExt b c (by linarith : t₁ < (p + v).1),
      freeTerm_eq_poissonExt b c (by linarith : t₁ < (p - v).1),
      freeTerm_eq_poissonExt b c (by linarith : t₁ < p.1), galileo_add, galileo_sub]
    have h := harmonic_second_diff_le hΩ hU hUM (half_pos hδ) (hball p hp)
      (by rw [← galileo_add]; exact hball _ hp1)
    calc _ ≤ 16 * ((N : ℝ) + 2) ^ 2 / (δ / 2) ^ 2 * M * ‖galLin c v‖ ^ 2 := h
      _ ≤ 16 * ((N : ℝ) + 2) ^ 2 / (δ / 2) ^ 2 * M * (2 * (1 + V) * ‖v‖) ^ 2 := by
          gcongr; exact norm_galLin_le hc v
      _ = 256 * ((N : ℝ) + 2) ^ 2 / δ ^ 2 * M * (1 + V) ^ 2 * ‖v‖ ^ 2 := by field_simp; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

end CaffarelliVasseur2010
