import PDEResLib.EllipticRegularity.Parabolic.Energy.Boundedness

/-!
# Slice-wise tools for parabolic De Giorgi classes

Measure-theoretic helpers for the parabolic second lemma (DiBenedetto, *Degenerate Parabolic
Equations*, Ch. II; Ladyzhenskaya–Solonnikov–Ural'tseva, Ch. II §7):

* `ae_slice_of_ae_prod`, `setLIntegral_Ioc_prod_inter`, `measure_Ioc_prod_inter` — Fubini on
  time–space rectangles;
* `Ioc_subset_iUnion_windows` — covering `(c − ℓ, b]` by the windows `(T − ℓ, T]`, `T ∈ [c, b]`;
* `isoperimetric_ae_ball` — the isoperimetric inequality on `B(x, ρ)`, `ρ ≤ r`, at a.e. slice of
  `(t − r², t]`;
* `exists_radius_pair` — **pigeonhole on radii**: in `[R, 2R]` there are `ρ < r' = ρ + R/N` with
  `|B_{r'}| ≤ (1 + ε) |B_ρ|`, `N` depending only on `ε` and `C_D`;
* `setLIntegral_max_sub_sq_le` — `∫_S (u−k)₊² ≤ (1−k)² |S ∩ {u > k}|` when `u ≤ 1` on `S`.

## References

* E. DiBenedetto, *Degenerate Parabolic Equations*, Springer, 1993, Chapter II.
* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Section II.7.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {Y : Type*} [MeasurableSpace Y] {μY : Measure Y} [SFinite μY]

/-- An a.e. statement on a rectangle holds on a.e. slice, at a.e. point. -/
theorem ae_slice_of_ae_prod {p : ℝ × Y → Prop} {I : Set ℝ} {B : Set Y}
    (h : ∀ᵐ y ∂((volume.prod μY).restrict (I ×ˢ B)), p y) :
    ∀ᵐ s ∂(volume.restrict I), ∀ᵐ x ∂(μY.restrict B), p (s, x) := by
  rw [← Measure.prod_restrict] at h
  exact Measure.ae_ae_of_ae_prod h

/-- Fubini on `((a, b] × B) ∩ S`. -/
theorem setLIntegral_Ioc_prod_inter {f : ℝ × Y → ℝ≥0∞} (hf : Measurable f) {S : Set (ℝ × Y)}
    (hS : MeasurableSet S) (a b : ℝ) (B : Set Y) :
    ∫⁻ y in Ioc a b ×ˢ B ∩ S, f y ∂(volume.prod μY) =
      ∫⁻ s in Ioc a b, ∫⁻ x in B ∩ {x | (s, x) ∈ S}, f (s, x) ∂μY := by
  rw [inter_comm, ← Measure.restrict_restrict hS, ← lintegral_indicator hS,
    setLIntegral_Ioc_prod (hf.indicator hS)]
  refine lintegral_congr fun s ↦ ?_
  have hS' : MeasurableSet {x | (s, x) ∈ S} := measurable_prodMk_left hS
  rw [inter_comm, ← Measure.restrict_restrict hS', ← lintegral_indicator hS']
  rfl

/-- `|((a, b] × B) ∩ S| = ∫_a^b |B ∩ S_s| ds`. -/
theorem measure_Ioc_prod_inter {S : Set (ℝ × Y)} (hS : MeasurableSet S) (a b : ℝ) (B : Set Y) :
    (volume.prod μY) (Ioc a b ×ˢ B ∩ S) = ∫⁻ s in Ioc a b, μY (B ∩ {x | (s, x) ∈ S}) := by
  have := setLIntegral_Ioc_prod_inter (μY := μY) measurable_const hS a b B (f := fun _ ↦ 1)
  simpa only [setLIntegral_const, one_mul] using this

/-- **Windows**: `(c − ℓ, b] ⊆ ⋃ₙ (Tₙ − ℓ, Tₙ]` with `Tₙ = max (b − nℓ/2) c ∈ [c, b]`. -/
theorem Ioc_subset_iUnion_windows {c b ℓ : ℝ} (hℓ : 0 < ℓ) :
    Ioc (c - ℓ) b ⊆ ⋃ n : ℕ, Ioc (max (b - n * (ℓ / 2)) c - ℓ) (max (b - n * (ℓ / 2)) c) := by
  intro τ hτ
  obtain ⟨h1, h2⟩ := hτ
  set n := ⌊(b - τ) / (ℓ / 2)⌋₊
  have hn1 : n * (ℓ / 2) ≤ b - τ := by
    have := Nat.floor_le (div_nonneg (sub_nonneg.2 h2) (by positivity : (0 : ℝ) ≤ ℓ / 2))
    rwa [le_div_iff₀ (by positivity)] at this
  have hn2 : b - τ < (n + 1) * (ℓ / 2) := by
    have := Nat.lt_floor_add_one ((b - τ) / (ℓ / 2))
    rwa [div_lt_iff₀ (by positivity)] at this
  refine mem_iUnion.2 ⟨n, ?_⟩
  rcases le_total c (b - n * (ℓ / 2)) with h | h
  · rw [max_eq_left h]; constructor <;> linarith
  · rw [max_eq_right h]; constructor <;> linarith

/-- The window covering for a.e. statements in time. -/
theorem ae_restrict_Ioc_of_windows {c b ℓ : ℝ} (hℓ : 0 < ℓ) (hcb : c ≤ b) {p : ℝ → Prop}
    (h : ∀ T, c ≤ T → T ≤ b → ∀ᵐ s ∂(volume.restrict (Ioc (T - ℓ) T)), p s) :
    ∀ᵐ s ∂(volume.restrict (Ioc (c - ℓ) b)), p s :=
  ae_restrict_of_ae_restrict_of_subset (Ioc_subset_iUnion_windows hℓ)
    ((ae_restrict_iUnion_iff _ _).2 fun n ↦ h _ (le_max_right _ _)
      (max_le (by have : (0 : ℝ) ≤ n * (ℓ / 2) := by positivity
                  linarith) hcb))

omit [SFinite μY] in
/-- The window covering for a.e. statements on time–space rectangles. -/
theorem ae_restrict_Ioc_prod_of_windows {c b ℓ : ℝ} (hℓ : 0 < ℓ) (hcb : c ≤ b) {B : Set Y}
    {p : ℝ × Y → Prop}
    (h : ∀ T, c ≤ T → T ≤ b → ∀ᵐ y ∂((volume.prod μY).restrict (Ioc (T - ℓ) T ×ˢ B)), p y) :
    ∀ᵐ y ∂((volume.prod μY).restrict (Ioc (c - ℓ) b ×ˢ B)), p y := by
  have hsub : Ioc (c - ℓ) b ×ˢ B ⊆ ⋃ n : ℕ,
      Ioc (max (b - n * (ℓ / 2)) c - ℓ) (max (b - n * (ℓ / 2)) c) ×ˢ B := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 (Ioc_subset_iUnion_windows hℓ hs)
    exact mem_iUnion.2 ⟨n, hn, hx⟩
  exact ae_restrict_of_ae_restrict_of_subset hsub
    ((ae_restrict_iUnion_iff _ _).2 fun n ↦ h _ (le_max_right _ _)
      (max_le (by have : (0 : ℝ) ≤ n * (ℓ / 2) := by positivity
                  linarith) hcb))

/-- `∫_S (u−k)₊² ≤ (1−k)² |S ∩ {u > k}|` when `u ≤ 1` a.e. on `S`. -/
theorem setLIntegral_max_sub_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → ℝ}
    (hu : Measurable u) {S : Set α} {k : ℝ} (h : ∀ᵐ y ∂(μ.restrict S), u y ≤ 1) :
    ∫⁻ y in S, ENNReal.ofReal (max (u y - k) 0 ^ 2) ∂μ ≤
      ENNReal.ofReal ((1 - k) ^ 2) * μ (S ∩ {y | k < u y}) := by
  have hm : MeasurableSet {y | k < u y} := measurableSet_lt measurable_const hu
  calc ∫⁻ y in S, ENNReal.ofReal (max (u y - k) 0 ^ 2) ∂μ
      ≤ ∫⁻ y in S, {y | k < u y}.indicator (fun _ ↦ ENNReal.ofReal ((1 - k) ^ 2)) y ∂μ := by
        refine lintegral_mono_ae (h.mono fun y hy ↦ ?_)
        by_cases hky : k < u y
        · rw [indicator_of_mem (show y ∈ {y | k < u y} from hky)]
          exact ENNReal.ofReal_le_ofReal (by
            rw [max_eq_left (by linarith)]; gcongr)
        · rw [indicator_of_notMem (show y ∉ {y | k < u y} from hky),
            max_eq_right (by linarith [not_lt.1 hky])]
          simp
    _ = _ := by
        rw [lintegral_indicator_const hm, Measure.restrict_apply hm, inter_comm]

/-- `∫_S (u−k)₊² ≤ (1−k)² |S|` when `u ≤ 1` a.e. on `S`. -/
theorem setLIntegral_max_sub_sq_le' {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → ℝ}
    (hu : Measurable u) {S : Set α} {k : ℝ} (h : ∀ᵐ y ∂(μ.restrict S), u y ≤ 1) :
    ∫⁻ y in S, ENNReal.ofReal (max (u y - k) 0 ^ 2) ∂μ ≤ ENNReal.ofReal ((1 - k) ^ 2) * μ S :=
  (setLIntegral_max_sub_sq_le hu h).trans (by gcongr; exact inter_subset_left)

omit [SFinite μY] in
/-- **Pigeonhole on radii**: for `ε > 0` there is `N ≥ 1` such that every `[R, 2R]` contains
`ρ < ρ + R/N ≤ 2R` with `|B(x, ρ + R/N)| ≤ (1 + ε) |B(x, ρ)|`. -/
theorem exists_radius_pair (BY : BallFamily Y μY) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ x (R : ℝ), 0 < R → ∃ ρ : ℝ, R ≤ ρ ∧ ρ + R / N ≤ 2 * R ∧
      μY (BY.ball x (ρ + R / N)) ≤ ENNReal.ofReal (1 + ε) * μY (BY.ball x ρ) := by
  set CD := max BY.doublingConst 1
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt CD (by linarith : (1 : ℝ) < 1 + ε)
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp only [pow_zero] at hN; linarith [le_max_right BY.doublingConst 1]
    · exact h
  refine ⟨N, hN0, fun x R hR ↦ ?_⟩
  set a : ℕ → ℝ := fun i ↦ R + i * (R / N)
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hstep : ∀ i < N, ENNReal.ofReal (1 + ε) * μY (BY.ball x (a i)) <
      μY (BY.ball x (a (i + 1))) :=
    fun i hi ↦ by
      have := hcon (a i) (by
        simp only [a]; have : 0 ≤ (i : ℝ) * (R / N) := by positivity
        linarith) (by
        simp only [a]
        have : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        have : (i : ℝ) * (R / N) + R / N ≤ R := by
          rw [← add_one_mul, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        linarith)
      simpa [a, add_mul, add_assoc] using this
  have hind : ∀ i ≤ N, ENNReal.ofReal ((1 + ε) ^ i) * μY (BY.ball x (a 0)) ≤
      μY (BY.ball x (a i)) := by
    intro i
    induction i with
    | zero => intro; simp
    | succ i ih =>
      intro hi
      rw [pow_succ, ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal ((1 + ε) ^ i)),
        mul_assoc]
      exact (mul_le_mul_right (ih (by omega)) _).trans (hstep i (by omega)).le
  have h0 : a 0 = R := by simp [a]
  have hN' : a N = 2 * R := by simp only [a]; field_simp; ring
  have := hind N le_rfl
  rw [h0, hN'] at this
  have hdb : ENNReal.ofReal ((1 + ε) ^ N) * μY (BY.ball x R) ≤
      ENNReal.ofReal CD * μY (BY.ball x R) :=
    (this.trans (BY.measure_ball_two_mul_le x R hR)).trans (by gcongr; exact le_max_left _ 1)
  have hpos := BY.measure_ball_pos x R hR
  have hlt := BY.measure_ball_lt_top x R
  rw [ENNReal.mul_le_mul_iff_left hpos.ne' hlt.ne,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hdb
  linarith

variable (P : ParabolicEnergySetting Y μY)

/-- The **isoperimetric inequality on `B(x, ρ)`**, `0 < ρ ≤ r`, holds at a.e. slice of `(t − r², t]`
(cover `(t − r², t]` by the windows `(T − ρ², T]` of the cylinders `Q_ρ(T, x) ⊆ Q_r(z)`). -/
theorem isoperimetric_ae_ball {z : ℝ × Y} {r : ℝ} (hr : 0 ≤ r) {ug : (ℝ × Y → ℝ) × (ℝ × Y → ℝ)}
    (hug : ug ∈ P.adm z r) {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    ∀ᵐ s ∂(volume.restrict (Ioc (z.1 - r ^ 2) z.1)), ∀ k h : ℝ, k < h →
      μY {x | x ∈ P.spatial.ball z.2 ρ ∧ ug.1 (s, x) ≤ k} ≠ 0 →
      ENNReal.ofReal (h - k) * μY {x | x ∈ P.spatial.ball z.2 ρ ∧ h ≤ ug.1 (s, x)} *
          μY {x | x ∈ P.spatial.ball z.2 ρ ∧ ug.1 (s, x) ≤ k} ^ (1 - 1 / P.nu) ≤
        ENNReal.ofReal (P.isoConst * ρ) * μY (P.spatial.ball z.2 ρ) ^ (1 - 1 / P.nu) *
          ∫⁻ x in P.spatial.ball z.2 ρ ∩ {x | k < ug.1 (s, x) ∧ ug.1 (s, x) < h},
            ENNReal.ofReal (ug.2 (s, x)) ∂μY := by
  have hρ2 : ρ ^ 2 ≤ r ^ 2 := by gcongr
  rw [show z.1 - r ^ 2 = z.1 - r ^ 2 + ρ ^ 2 - ρ ^ 2 by ring]
  refine ae_restrict_Ioc_of_windows (by positivity) (by linarith) fun T hT hT' ↦ ?_
  have hsub : parabolicCyl P.spatial (T, z.2) ρ ⊆ parabolicCyl P.spatial z r := by
    rw [parabolicCyl_of_pos _ _ hρ.le, parabolicCyl_of_pos _ _ hr]
    exact prod_mono (Ioc_subset_Ioc (by simp only; linarith) hT') (P.spatial.ball_mono _ hρr)
  exact P.isoperimetric (T, z.2) ρ hρ ug (P.adm_restrict z r (T, z.2) ρ hρ hsub hug)

end EllipticRegularity
