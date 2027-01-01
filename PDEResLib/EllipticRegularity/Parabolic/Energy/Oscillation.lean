import PDEResLib.EllipticRegularity.Parabolic.Energy.Step

/-!
# Oscillation decay and Hölder continuity for parabolic De Giorgi classes

Classical sources: LSU (Ch. II §7), DiBenedetto (*Degenerate Parabolic Equations*, Ch. II–III),
Gianazza–Vespri (parabolic De Giorgi classes), Lieberman (Ch. VI).

* `measureToPointwise_pdgClass` — **De Giorgi's second lemma, parabolic**: `u ≤ 1` on `Q_r(z)` and
  `u ≤ 0` on a fraction `μ₀` of the past region `(t − r², t − r²/2] × B(x, r/2)` give
  `u ≤ 1 − θ` on `Q_{r/4}(z)`. The proof has four parts:
  1. Fubini gives a positive-measure set of slices with `u ≤ 0` on a fraction `μ₀/2` of
     `B(x, r/2)` (`exists_initial_window`).
  2. One `step_lemma` (regain on standard cylinders) gives `u ≤ 1 − η₁` on a ball `B(x, a)`,
     `a ≈ √δ₁ r`.
  3. A chain of `step_lemma`s at the fixed scale `4a` (regain on cylinders of shape `δ₂/2`,
     affine rescaling at each step, `chain_steps`) carries this up to time `t`.
  4. The level-strip argument and local boundedness on `Q_{r/2}(z)` conclude (`final_step`).
* `exists_holder_pdgClass` — **parabolic Hölder continuity**, from `exists_holder_region` with the
  information region `pastRegion`.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Section II.7.
* E. DiBenedetto, *Degenerate Parabolic Equations*, Springer, 1993, Chapters II and III.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996, Chapter
  VI.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {Y : Type*} [MeasurableSpace Y] {μY : Measure Y} [SFinite μY]
  (P : ParabolicEnergySetting Y μY)

omit [SFinite μY] in
/-- The past region lies in the cylinder: `pastRegion z r ⊆ Q_r(z)` for `r > 0`. -/
theorem pastRegion_subset_parabolicCyl (BY : BallFamily Y μY) (z : ℝ × Y) {r : ℝ} (hr : 0 < r) :
    pastRegion BY z r ⊆ parabolicCyl BY z r := by
  rw [parabolicCyl_of_pos BY z hr.le]
  exact prod_mono (Ioc_subset_Ioc le_rfl (by linarith [pow_pos hr 2]))
    (BY.ball_mono _ (by linarith))

/-- The past region has positive measure: `|pastRegion z r| = (r²/2) |B(x, r/2)| > 0`. -/
theorem measure_pastRegion_pos (BY : BallFamily Y μY) (z : ℝ × Y) {r : ℝ} (hr : 0 < r) :
    0 < (volume.prod μY) (pastRegion BY z r) := by
  rw [pastRegion, Measure.prod_prod, Real.volume_Ioc]
  exact ENNReal.mul_pos (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; nlinarith [pow_pos hr 2])
    (BY.measure_ball_pos _ _ (by linarith)).ne'

/-- A property holding a.e. on a measurable set of positive measure holds on a set of positive
measure. -/
theorem measure_setOf_ne_zero_of_ae {J : Set ℝ} (hJm : MeasurableSet J) (hJ : volume J ≠ 0)
    {q : ℝ → Prop} (h : ∀ᵐ s ∂(volume.restrict J), q s) : volume {s | s ∈ J ∧ q s} ≠ 0 := by
  intro h0
  have h1 : volume ({s | ¬ q s} ∩ J) = 0 := by
    rw [← Measure.restrict_apply' hJm]; exact ae_iff.1 h
  exact hJ (measure_mono_null (fun s hs ↦ by
    by_cases hq : q s
    · exact Or.inl ⟨hs, hq⟩
    · exact Or.inr ⟨hq, hs⟩) (measure_union_null h0 h1))

omit [SFinite μY] in
/-- A property holding `μ`-a.e. on a measurable `B` holds on all of `B` up to measure zero. -/
theorem measure_le_inter_of_ae {B : Set Y} (hB : MeasurableSet B) {q : Y → Prop}
    (h : ∀ᵐ x ∂(μY.restrict B), q x) : μY B ≤ μY (B ∩ {x | q x}) := by
  have h0 : μY ({x | ¬ q x} ∩ B) = 0 := by rw [← Measure.restrict_apply' hB]; exact ae_iff.1 h
  calc μY B ≤ μY (B ∩ {x | q x} ∪ {x | ¬ q x} ∩ B) := measure_mono fun x hx ↦ by
        by_cases hq : q x
        · exact Or.inl ⟨hx, hq⟩
        · exact Or.inr ⟨hq, hx⟩
    _ ≤ μY (B ∩ {x | q x}) + μY ({x | ¬ q x} ∩ B) := measure_union_le _ _
    _ = _ := by rw [h0, add_zero]

/-- The rescaling `v = (u − (1 − ε))/ε`: `v ≤ c ↔ u ≤ 1 − ε + ε c`. -/
theorem rescale_le_iff {ε : ℝ} (hε : 0 < ε) (x c : ℝ) :
    1 / ε * x + -(1 - ε) / ε ≤ c ↔ x ≤ 1 - ε + ε * c := by
  rw [show 1 / ε * x + -(1 - ε) / ε = (x - (1 - ε)) / ε by ring, div_le_iff₀ hε]
  constructor <;> intro <;> linarith

/-- The rescaled function stays in the class and below `1`. -/
theorem rescale_mem {γ : ℝ} {z : ℝ × Y} {r : ℝ} {u : ℝ × Y → ℝ} (hu : u ∈ pdgClass P γ z r)
    (hu1 : ∀ᵐ y ∂((volume.prod μY).restrict (parabolicCyl P.spatial z r)), u y ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    (fun y ↦ 1 / ε * u y + -(1 - ε) / ε) ∈ pdgClass P γ z r ∧
      ∀ᵐ y ∂((volume.prod μY).restrict (parabolicCyl P.spatial z r)),
        1 / ε * u y + -(1 - ε) / ε ≤ 1 :=
  ⟨(isBallClass_pdgClass P γ).affine z r u hu _ _ (by positivity),
    hu1.mono fun y hy ↦ (rescale_le_iff hε _ _).2 (by linarith)⟩

/-- The chain windows `(t − (k+1)h/2, t − kh/2]`. -/
def chainWin (t h : ℝ) (k : ℕ) : Set ℝ := Ioc (t - (k + 1) * h / 2) (t - k * h / 2)

/-- **The chain of steps** at the fixed scale `4a` (`λ = 1`): from `u ≤ 1 − ε` on `B(x, a)` in the
window `n₀ + 1`, the step lemma and affine rescaling give `u ≤ 1 − ε η₂ⁱ` on `B(x, a)` in the window
`n₀ + 1 − i`. -/
theorem chain_steps {γ δ₂ η₂ α₂ : ℝ} (hδ₂ : 0 < δ₂) (hδ₂1 : δ₂ ≤ 1) (hη₂ : 0 < η₂)
    (hV2 : ∀ z r, 0 < r → ∀ u ∈ pdgClass P γ z r,
      (∀ᵐ y ∂((volume.prod μY).restrict (parabolicCyl P.spatial z r)), u y ≤ 1) →
      ∀ R₁, 0 < R₁ → 2 * R₁ ≤ r → ∀ p : ℝ,
      z.1 - r ^ 2 ≤ p + δ₂ * R₁ ^ 2 / 2 - 1 ^ 2 * R₁ ^ 2 → p + δ₂ * R₁ ^ 2 ≤ z.1 →
      ∀ S : Set ℝ, S ⊆ Ioc p (p + δ₂ * R₁ ^ 2 / 8) → S ⊆ Ioi (z.1 - r ^ 2) → volume S ≠ 0 →
      (∀ σ ∈ S, ENNReal.ofReal α₂ * μY (P.spatial.ball z.2 R₁) ≤
        μY (P.spatial.ball z.2 R₁ ∩ {x | u (σ, x) ≤ 0})) →
      ∀ᵐ τ ∂(volume.restrict (Ioc (p + δ₂ * R₁ ^ 2 / 2) (p + δ₂ * R₁ ^ 2))),
        ∀ᵐ x ∂(μY.restrict (P.spatial.ball z.2 (1 * R₁ / 2))), u (τ, x) ≤ 1 - η₂)
    {z : ℝ × Y} {r : ℝ} (hr : 0 < r) {u : ℝ × Y → ℝ} (hu : u ∈ pdgClass P γ z r)
    (hu1 : ∀ᵐ y ∂((volume.prod μY).restrict (parabolicCyl P.spatial z r)), u y ≤ 1)
    {a : ℝ} (ha : 0 < a) (h8a : 8 * a ≤ r)
    (hα₂ : ENNReal.ofReal α₂ * μY (P.spatial.ball z.2 (4 * a)) ≤ μY (P.spatial.ball z.2 a))
    {n₀ : ℕ} (hroom : z.1 - r ^ 2 ≤ z.1 - (n₀ + 1) * (δ₂ * (4 * a) ^ 2) / 2 - (4 * a) ^ 2)
    {ε : ℝ} (hε : 0 < ε)
    (hbase : ∀ᵐ τ ∂(volume.restrict (chainWin z.1 (δ₂ * (4 * a) ^ 2) (n₀ + 1))),
      ∀ᵐ x ∂(μY.restrict (P.spatial.ball z.2 a)), u (τ, x) ≤ 1 - ε) :
    ∀ i ≤ n₀ + 1, ∀ᵐ τ ∂(volume.restrict (chainWin z.1 (δ₂ * (4 * a) ^ 2) (n₀ + 1 - i))),
      ∀ᵐ x ∂(μY.restrict (P.spatial.ball z.2 a)), u (τ, x) ≤ 1 - ε * η₂ ^ i := by
  set h := δ₂ * (4 * a) ^ 2 with hh
  have hh0 : 0 < h := by positivity
  have hhle : h / 2 < (4 * a) ^ 2 := by rw [hh]; nlinarith [sq_nonneg (4 * a), pow_pos ha 2]
  intro i
  induction i with
  | zero => intro _; simpa using hbase
  | succ i ih =>
    intro hi
    have ih := ih (by omega)
    obtain ⟨j, hj⟩ : ∃ j, n₀ + 1 - i = j + 1 := ⟨n₀ - i, by omega⟩
    have hj' : n₀ + 1 - (i + 1) = j := by omega
    rw [hj] at ih
    rw [hj']
    have hjn : (j : ℝ) + 1 ≤ n₀ + 1 := by exact_mod_cast (show j + 1 ≤ n₀ + 1 by omega)
    set ε' := ε * η₂ ^ i with hε'
    have hε'0 : 0 < ε' := by positivity
    obtain ⟨hv, hv1⟩ := rescale_mem P hu hu1 hε'0
    set v := fun y ↦ 1 / ε' * u y + -(1 - ε') / ε'
    set p := z.1 - (j + 2) * h / 2 with hp
    have hwin : chainWin z.1 h (j + 1) = Ioc p (p + h / 2) := by
      rw [chainWin, hp]; push_cast; congr 1 <;> ring
    rw [hwin] at ih
    set S := {σ | σ ∈ Ioc p (p + h / 8) ∧ ENNReal.ofReal α₂ * μY (P.spatial.ball z.2 (4 * a)) ≤
      μY (P.spatial.ball z.2 (4 * a) ∩ {x | v (σ, x) ≤ 0})}
    have hS0 : volume S ≠ 0 := by
      refine measure_setOf_ne_zero_of_ae measurableSet_Ioc (by
          simp only [Real.volume_Ioc, add_sub_cancel_left, ne_eq, ENNReal.ofReal_eq_zero, not_le,
            Nat.ofNat_pos, div_pos_iff_of_pos_right]
          positivity)
        ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right (by linarith)) ih).mono
          fun τ hτ ↦ hα₂.trans ?_)
      refine (measure_le_inter_of_ae (q := fun x ↦ v (τ, x) ≤ 0)
        (P.spatial.measurableSet_ball _ _) (hτ.mono fun x hx ↦
        (rescale_le_iff hε'0 (u (τ, x)) 0).2 (by linarith))).trans ?_
      exact measure_mono (inter_subset_inter_left _ (P.spatial.ball_mono _ (by linarith)))
    have hplow : z.1 - r ^ 2 < p := by
      rw [hp]
      have : (j + 2) * h / 2 ≤ (n₀ + 1) * h / 2 + h / 2 := by nlinarith
      linarith
    have hout := hV2 z r hr v hv hv1 (4 * a) (by positivity) (by linarith) p (by
        rw [one_pow, one_mul]
        have : (j + 2) * h / 2 ≤ (n₀ + 1) * h / 2 + h / 2 := by nlinarith
        rw [hp]; linarith) (by rw [hp]; nlinarith) S (fun σ hσ ↦ hσ.1)
      (fun σ hσ ↦ lt_of_lt_of_le hplow hσ.1.1.le) hS0 (fun σ hσ ↦ hσ.2)
    have hwin' : Ioc (p + h / 2) (p + h) = chainWin z.1 h j := by
      rw [chainWin, hp]; congr 1 <;> ring
    rw [hwin'] at hout
    refine hout.mono fun τ hτ ↦ ?_
    refine (ae_restrict_of_ae_restrict_of_subset (P.spatial.ball_mono _ (by linarith)) hτ).mono
      fun x hx ↦ ?_
    have := (rescale_le_iff hε'0 _ _).1 hx
    rw [pow_succ, ← mul_assoc]
    linarith

/-- **The initial slices** (Fubini on the past region): if `u ≤ 0` on a fraction `μ₁` of
`(t − r², t − r²/2] × B(x, r/2)`, some window `(p, p + ℓ]`, `t − r² ≤ p < t − r²/2`, contains a set
of positive measure of slices with `u ≤ 0` on a fraction `μ₁/2` of `B(x, r/2)`. -/
theorem exists_initial_window {z : ℝ × Y} {r : ℝ} (hr : 0 < r) {u : ℝ × Y → ℝ} (hu : Measurable u)
    {μ₁ ℓ : ℝ} (hμ₁ : 0 < μ₁) (hℓ : 0 < ℓ) (hℓr : ℓ ≤ r ^ 2 / 2)
    (hinfo : ENNReal.ofReal μ₁ * (volume.prod μY) (pastRegion P.spatial z r) ≤
      (volume.prod μY) {y | y ∈ pastRegion P.spatial z r ∧ u y ≤ 0}) :
    ∃ p : ℝ, z.1 - r ^ 2 ≤ p ∧ p < z.1 - r ^ 2 / 2 ∧
      volume {σ | σ ∈ Ioc p (p + ℓ) ∧ σ ∈ Ioi (z.1 - r ^ 2) ∧
        ENNReal.ofReal (μ₁ / 2) * μY (P.spatial.ball z.2 (r / 2)) ≤
          μY (P.spatial.ball z.2 (r / 2) ∩ {x | u (σ, x) ≤ 0})} ≠ 0 := by
  set I := Ioc (z.1 - r ^ 2) (z.1 - r ^ 2 / 2)
  set B := P.spatial.ball z.2 (r / 2)
  set c := ENNReal.ofReal (μ₁ / 2) * μY B
  set G := {s | s ∈ I ∧ c ≤ μY (B ∩ {x | u (s, x) ≤ 0})}
  have hB0 : μY B ≠ 0 := (P.spatial.measure_ball_pos _ _ (by linarith)).ne'
  have hBt : μY B ≠ ⊤ := (P.spatial.measure_ball_lt_top _ _).ne
  have hm0 : (volume.prod μY) (pastRegion P.spatial z r) ≠ 0 :=
    (measure_pastRegion_pos P.spatial z hr).ne'
  have hmt : (volume.prod μY) (pastRegion P.spatial z r) ≠ ⊤ := by
    rw [pastRegion, Measure.prod_prod]; exact ENNReal.mul_ne_top (by simp) hBt
  have hG : volume G ≠ 0 := by
    intro hG0
    have hae : ∀ᵐ s ∂(volume.restrict I), μY (B ∩ {x | u (s, x) ≤ 0}) ≤ c := by
      filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hG0),
        ae_restrict_mem measurableSet_Ioc] with s hs hsI
      exact le_of_lt (not_le.1 fun h ↦ hs ⟨hsI, h⟩)
    have hle : (volume.prod μY) {y | y ∈ pastRegion P.spatial z r ∧ u y ≤ 0} ≤
        ENNReal.ofReal (μ₁ / 2) * (volume.prod μY) (pastRegion P.spatial z r) := by
      calc (volume.prod μY) {y | y ∈ pastRegion P.spatial z r ∧ u y ≤ 0}
          = ∫⁻ s in I, μY (B ∩ {x | u (s, x) ≤ 0}) :=
            measure_Ioc_prod_inter (measurableSet_le hu measurable_const) _ _ _
        _ ≤ ∫⁻ _ in I, c := lintegral_mono_ae hae
        _ = _ := by
            rw [setLIntegral_const, pastRegion, Measure.prod_prod]; ring
    have := (hinfo.trans hle)
    rw [ENNReal.mul_le_mul_iff_left hm0 hmt, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    linarith
  have hcover : G ⊆ ⋃ n : ℕ, G ∩ Ioc (max (z.1 - r ^ 2 / 2 - n * (ℓ / 2)) (z.1 - r ^ 2 + ℓ) - ℓ)
      (max (z.1 - r ^ 2 / 2 - n * (ℓ / 2)) (z.1 - r ^ 2 + ℓ)) := by
    intro s hs
    have := Ioc_subset_iUnion_windows (c := z.1 - r ^ 2 + ℓ) (b := z.1 - r ^ 2 / 2) hℓ
      (by rw [add_sub_cancel_right]; exact hs.1)
    obtain ⟨n, hn⟩ := mem_iUnion.1 this
    exact mem_iUnion.2 ⟨n, hs, hn⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ,
    volume (G ∩ Ioc (max (z.1 - r ^ 2 / 2 - n * (ℓ / 2)) (z.1 - r ^ 2 + ℓ) - ℓ)
      (max (z.1 - r ^ 2 / 2 - n * (ℓ / 2)) (z.1 - r ^ 2 + ℓ))) ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    exact hG (measure_mono_null hcover (measure_iUnion_null hne))
  set T := max (z.1 - r ^ 2 / 2 - n * (ℓ / 2)) (z.1 - r ^ 2 + ℓ)
  have hT1 : z.1 - r ^ 2 + ℓ ≤ T := le_max_right _ _
  have hT2 : T ≤ z.1 - r ^ 2 / 2 := max_le (by
    have : (0 : ℝ) ≤ n * (ℓ / 2) := by positivity
    linarith) (by linarith)
  refine ⟨T - ℓ, by linarith, by linarith, fun h0 ↦ hn (measure_mono_null ?_ h0)⟩
  rintro s ⟨hsG, hsT⟩
  exact ⟨by simpa using hsT, hsG.1.1, hsG.2⟩

/-- The choice of `N` in the final strip argument (real arithmetic):
`N (b_β A)² ≤ 4 c² K W`, `K ≤ K_c W`, `c ≤ C_c`, `K_c C_c² ≤ L`, `64 C₀⁴ L ≤ N b_β²` give
`4 C₀² A ≤ W`. -/
theorem final_density {Nn : ℕ} {A K W c : ℝ≥0∞} {bβ Kc Cc L C₀ : ℝ} (hbβ : 0 < bβ) (hW : W ≠ ⊤)
    (hKc : 0 ≤ Kc) (hCc : 0 ≤ Cc) (hNn : 0 < Nn)
    (h : (Nn : ℝ≥0∞) * (ENNReal.ofReal bβ * A) ^ 2 ≤ 4 * c ^ 2 * K * W)
    (hK : K ≤ ENNReal.ofReal Kc * W) (hc : c ≤ ENNReal.ofReal Cc) (hL : Kc * Cc ^ 2 ≤ L)
    (hN : 64 * C₀ ^ 4 * L ≤ Nn * bβ ^ 2) (hAW : A ≤ W) :
    ENNReal.ofReal (4 * C₀ ^ 2) * A ≤ W := by
  have hA : A ≠ ⊤ := ne_top_of_le_ne_top hW hAW
  have h' : (Nn : ℝ≥0∞) * (ENNReal.ofReal bβ * A) ^ 2 ≤
      4 * ENNReal.ofReal Cc ^ 2 * (ENNReal.ofReal Kc * W) * W := h.trans (by gcongr)
  have hr := ENNReal.toReal_mono (by finiteness) h'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hbβ.le,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal hCc, ENNReal.toReal_ofReal hKc,
    ENNReal.toReal_ofNat] at hr
  set a := A.toReal
  set w := W.toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hw : 0 ≤ w := ENNReal.toReal_nonneg
  have hpos : 0 < (Nn : ℝ) * bβ ^ 2 := by positivity
  have hL0 : 0 ≤ L := (by positivity : 0 ≤ Kc * Cc ^ 2).trans hL
  have hsq : (Nn : ℝ) * bβ ^ 2 * (4 * C₀ ^ 2 * a) ^ 2 ≤ (Nn : ℝ) * bβ ^ 2 * w ^ 2 := by
    calc (Nn : ℝ) * bβ ^ 2 * (4 * C₀ ^ 2 * a) ^ 2 = 16 * C₀ ^ 4 * ((Nn : ℝ) * (bβ * a) ^ 2) := by
          ring
      _ ≤ 16 * C₀ ^ 4 * (4 * Cc ^ 2 * (Kc * w) * w) := by gcongr
      _ = 16 * C₀ ^ 4 * 4 * (Kc * Cc ^ 2) * w ^ 2 := by ring
      _ ≤ 16 * C₀ ^ 4 * 4 * L * w ^ 2 := by gcongr
      _ = 64 * C₀ ^ 4 * L * w ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h4 : 4 * C₀ ^ 2 * a ≤ w := (pow_le_pow_iff_left₀ (by positivity) hw two_ne_zero).1
    (le_of_mul_le_mul_left hsq hpos)
  rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hW]
  exact ENNReal.ofReal_le_ofReal h4

/-- **The final step**: if `u ≤ 1 − ε` on `B(x, a)` for a.e. `τ ∈ (t − r²/4, t]`, with
`|B(x, r/2)| ≤ C_D^M |B(x, a)|`, then `u ≤ 1 − ε 2^{−(N+1)}` on `Q_{r/4}(z)` (level strips on
`Q_{r/2}(z)`, then local boundedness). -/
theorem final_step {γ : ℝ} (hγ : 0 ≤ γ) (M : ℕ) :
    ∃ N : ℕ, ∀ z r, 0 < r → ∀ u ∈ pdgClass P γ z r,
      (∀ᵐ y ∂((volume.prod μY).restrict (parabolicCyl P.spatial z r)), u y ≤ 1) →
      ∀ a, a ≤ r / 2 → μY (P.spatial.ball z.2 (r / 2)) ≤
        ENNReal.ofReal (max P.spatial.doublingConst 1 ^ M) * μY (P.spatial.ball z.2 a) →
      ∀ ε, 0 < ε →
      (∀ᵐ τ ∂(volume.restrict (Ioc (z.1 - r ^ 2 / 4) z.1)),
        ∀ᵐ x ∂(μY.restrict (P.spatial.ball z.2 a)), u (τ, x) ≤ 1 - ε) →
      ∀ᵐ y ∂((volume.prod μY).restrict (parabolicCyl P.spatial z (r / 4))),
        u y ≤ 1 - ε / 2 ^ (N + 1) := by
  set CD := max P.spatial.doublingConst 1 with hCD
  have hCD1 : 1 ≤ CD := le_max_right _ _
  obtain ⟨C₀, hC₀, hlb⟩ := ae_le_add_of_energyPlusOn P hγ one_pos le_rfl
  set β := 1 / CD ^ M with hβdef
  have hβ : 0 < β := by positivity
  set bβ := β ^ (1 - 1 / P.nu) with hbβdef
  have hbβ : 0 < bβ := Real.rpow_pos_of_pos hβ _
  set Ci := max P.isoConst 0
  set L := (4 / 3 + 4 * γ) * CD * Ci ^ 2 with hLdef
  set N : ℕ := ⌈64 * C₀ ^ 4 * L / bβ ^ 2⌉₊ + 1 with hNdef
  have hN : 64 * C₀ ^ 4 * L ≤ N * bβ ^ 2 := by
    rw [← div_le_iff₀ (by positivity)]
    calc _ ≤ (⌈64 * C₀ ^ 4 * L / bβ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ N := by rw [hNdef]; push_cast; linarith
  refine ⟨N, fun z r hr u hu hu1 a har hBa ε hε hfin ↦ ?_⟩
  obtain ⟨hv, hv1⟩ := rescale_mem P hu hu1 hε
  set v := fun y ↦ 1 / ε * u y + -(1 - ε) / ε
  obtain ⟨g, hadm, hP, -⟩ := hv
  have hvm := P.measurable_fst z r (v, g) hadm
  have hr2 : 0 < r / 2 := by linarith
  set B := P.spatial.ball z.2 (r / 2)
  have hWeq : thetaCyl P.spatial z 1 (r / 2) = Ioc (z.1 - r ^ 2 / 4) z.1 ×ˢ B := by
    rw [thetaCyl]; congr 2; ring
  have hEn : EnergyPlusOn P γ 1 z r v g := hP.energyPlusOn subset_rfl (by rw [one_mul]) le_rfl
  -- the slice information on `B(x, r/2)`
  have hinfoW : ∀ᵐ τ ∂(volume.restrict (Ioc (z.1 - r ^ 2 / 4) z.1)),
      ENNReal.ofReal β * μY B ≤ μY (B ∩ {x | v (τ, x) ≤ 1 - 1}) := by
    filter_upwards [hfin] with τ hτ
    calc ENNReal.ofReal β * μY B
        ≤ ENNReal.ofReal β * (ENNReal.ofReal (CD ^ M) * μY (P.spatial.ball z.2 a)) := by gcongr
      _ = μY (P.spatial.ball z.2 a) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hβ.le, hβdef, div_mul_cancel₀ _ (by positivity),
            ENNReal.ofReal_one, one_mul]
      _ ≤ μY (P.spatial.ball z.2 a ∩ {x | v (τ, x) ≤ 0}) :=
          measure_le_inter_of_ae (q := fun x ↦ v (τ, x) ≤ 0) (P.spatial.measurableSet_ball _ _)
            (hτ.mono fun x hx ↦ (rescale_le_iff hε (u (τ, x)) 0).2 (by linarith))
      _ ≤ _ := by
          rw [sub_self]; exact measure_mono (inter_subset_inter_left _ (P.spatial.ball_mono _ har))
  have hiso := ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc_left (by nlinarith : z.1 - r ^ 2 ≤ z.1 - r ^ 2 / 4))
    (isoperimetric_ae_ball P hr.le hadm hr2 (by linarith))
  -- the energy bounds on `Q_{r/2}(z)`
  set K := (ENNReal.ofReal ((1 * (r ^ 2 - (r / 2) ^ 2))⁻¹) +
    ENNReal.ofReal (γ * (r - r / 2) ^ (-2 : ℝ))) * (volume.prod μY) (thetaCyl P.spatial z 1 r)
  have hv1r : ∀ᵐ y ∂((volume.prod μY).restrict (thetaCyl P.spatial z 1 r)), v y ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset (thetaCyl_subset_parabolicCyl _ _ le_rfl hr.le) hv1
  have hen : ∀ j < N, ∫⁻ y in Ioc (z.1 - r ^ 2 / 4) z.1 ×ˢ B ∩ {y | 1 - 1 / 2 ^ j < v y},
      ENNReal.ofReal (g y ^ 2) ∂(volume.prod μY) ≤ ENNReal.ofReal ((1 / 2 ^ j) ^ 2) * K := by
    intro j _
    have h1 := (energy_thetaCyl P one_pos hvm hEn hr2 (by linarith) le_rfl (1 - 1 / 2 ^ j)).2
    rw [hWeq] at h1
    refine h1.trans ?_
    calc _ ≤ (ENNReal.ofReal ((1 * (r ^ 2 - (r / 2) ^ 2))⁻¹) +
          ENNReal.ofReal (γ * (r - r / 2) ^ (-2 : ℝ))) *
          (ENNReal.ofReal ((1 - (1 - 1 / 2 ^ j)) ^ 2) *
            (volume.prod μY) (thetaCyl P.spatial z 1 r)) := by
          gcongr; exact setLIntegral_max_sub_sq_le' hvm hv1r
      _ = _ := by rw [sub_sub_cancel]; ring
  have hstrip := measure_inter_lt_strip_le hvm (P.measurable_snd z r (v, g) hadm)
    (P.snd_nonneg z r (v, g) hadm) (P.spatial.measurableSet_ball _ _)
    (P.spatial.measure_ball_pos _ _ hr2).ne' (P.spatial.measure_ball_lt_top _ _).ne
    P.one_le_nu hβ one_pos N hinfoW hiso hen
  have hWm : (volume.prod μY) (Ioc (z.1 - r ^ 2 / 4) z.1 ×ˢ B) =
      ENNReal.ofReal (r ^ 2 / 4) * μY B := by
    rw [Measure.prod_prod, Real.volume_Ioc]; congr 2; ring
  set Wm := (volume.prod μY) (Ioc (z.1 - r ^ 2 / 4) z.1 ×ˢ B)
  have hWt : Wm ≠ ⊤ := by
    rw [hWm]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (P.spatial.measure_ball_lt_top _ _).ne
  set Kc := (4 / (3 * r ^ 2) + 4 * γ / r ^ 2) * (4 * CD)
  have hK : K ≤ ENNReal.ofReal Kc * Wm := by
    have e1 : (1 * (r ^ 2 - (r / 2) ^ 2))⁻¹ = 4 / (3 * r ^ 2) := by field_simp; ring
    have e2 : γ * (r - r / 2) ^ (-2 : ℝ) = 4 * γ / r ^ 2 := by
      rw [show r - r / 2 = r / 2 by ring, Real.rpow_neg hr2.le, Real.rpow_two]; field_simp; ring
    have hQr : (volume.prod μY) (thetaCyl P.spatial z 1 r) ≤ ENNReal.ofReal (4 * CD) * Wm := by
      rw [measure_thetaCyl, hWm, one_mul]
      have hd := P.spatial.measure_ball_two_mul_le z.2 (r / 2) hr2
      rw [show 2 * (r / 2) = r by ring] at hd
      calc ENNReal.ofReal (r ^ 2) * μY (P.spatial.ball z.2 r)
          ≤ ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal CD * μY B) :=
            mul_le_mul_right (hd.trans (by gcongr; exact le_max_left _ _)) _
        _ = ENNReal.ofReal (4 * CD) * (ENNReal.ofReal (r ^ 2 / 4) * μY B) := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    have hKeq : K = (ENNReal.ofReal (4 / (3 * r ^ 2)) + ENNReal.ofReal (4 * γ / r ^ 2)) *
        (volume.prod μY) (thetaCyl P.spatial z 1 r) := by rw [← e1, ← e2]
    calc K ≤ (ENNReal.ofReal (4 / (3 * r ^ 2)) + ENNReal.ofReal (4 * γ / r ^ 2)) *
          (ENNReal.ofReal (4 * CD) * Wm) := by rw [hKeq]; exact mul_le_mul_right hQr _
      _ = ENNReal.ofReal Kc * Wm := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
  have hdens := final_density (Nn := N) (A := (volume.prod μY)
      (Ioc (z.1 - r ^ 2 / 4) z.1 ×ˢ B ∩ {y | 1 - 1 / 2 ^ N < v y})) (Cc := Ci * r / 2) (L := L)
    (c := ENNReal.ofReal (P.isoConst * (r / 2))) (K := K) (W := Wm)
    (C₀ := C₀) hbβ hWt (by positivity) (by positivity) (by omega)
    (by rw [← ENNReal.ofReal_rpow_of_nonneg hβ.le (by
          rw [sub_nonneg, div_le_one (by linarith [P.one_le_nu])]; exact P.one_le_nu)]
        exact hstrip) hK
    (ENNReal.ofReal_le_ofReal (by
      calc P.isoConst * (r / 2) ≤ Ci * (r / 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hr2.le
        _ = Ci * r / 2 := by ring))
    (le_of_eq (by simp only [Kc, hLdef]; field_simp; ring)) hN (measure_mono inter_subset_left)
  -- local boundedness on `Q_{r/2}(z)`
  have hcyl : parabolicCyl P.spatial z (r / 2) ⊆ parabolicCyl P.spatial z r :=
    (parabolicBallFamily P.spatial).ball_mono z (by linarith)
  have hadm' := P.adm_restrict z r z (r / 2) hr2 hcyl hadm
  have hEn' : EnergyPlusOn P γ 1 z (r / 2) v g :=
    hP.energyPlusOn (P.spatial.ball_mono _ (by linarith)) (by nlinarith) le_rfl
  have hk : 1 - 1 / (2 : ℝ) ^ N ≤ 1 := by
    have : (0 : ℝ) < 1 / 2 ^ N := by positivity
    linarith
  have hout := ae_le_of_density_le P hvm one_pos hr2 hC₀ hk
    (hlb z (r / 2) hr2 v g hadm' hEn' (1 - 1 / 2 ^ N))
    (ae_restrict_of_ae_restrict_of_subset
      ((thetaCyl_subset_parabolicCyl _ _ le_rfl hr2.le).trans hcyl) hv1)
    (by rw [hWeq]; exact hdens)
  rw [show r / 2 / 2 = r / 4 by ring, thetaCyl_one _ _ (by linarith)] at hout
  refine hout.mono fun y hy ↦ ?_
  have := (rescale_le_iff hε (u y) _).1 hy
  have e : 1 - 1 / (2 : ℝ) ^ N + (1 - (1 - 1 / 2 ^ N)) / 2 = 1 - 1 / 2 ^ (N + 1) := by
    rw [pow_succ]; field_simp; ring
  rw [e] at this
  calc u y ≤ 1 - ε + ε * (1 - 1 / 2 ^ (N + 1)) := this
    _ = 1 - ε / 2 ^ (N + 1) := by ring

/-- `(t − L, t] ⊆ ⋃_{k ≤ n+1} (t − (k+1)h/2, t − kh/2]` when `L ≤ (n + 2) h/2`. -/
theorem Ioc_subset_biUnion_chainWin {t h L : ℝ} (hh : 0 < h) {n : ℕ}
    (hL : L ≤ (n + 2) * h / 2) :
    Ioc (t - L) t ⊆ ⋃ k ∈ Finset.range (n + 2), chainWin t h k := by
  intro τ hτ
  set k := ⌊(t - τ) / (h / 2)⌋₊
  have hk1 : k * (h / 2) ≤ t - τ := by
    have := Nat.floor_le (div_nonneg (sub_nonneg.2 hτ.2) (by positivity : (0 : ℝ) ≤ h / 2))
    rwa [le_div_iff₀ (by positivity)] at this
  have hk2 : t - τ < (k + 1) * (h / 2) := by
    have := Nat.lt_floor_add_one ((t - τ) / (h / 2))
    rwa [div_lt_iff₀ (by positivity)] at this
  have hkn : k < n + 2 := by
    have : (k : ℝ) * (h / 2) < (n + 2) * (h / 2) := by linarith [hτ.1]
    exact_mod_cast lt_of_mul_lt_mul_right this (by positivity)
  exact mem_biUnion (Finset.mem_range.2 hkn) ⟨by linarith, by linarith⟩

/-- **De Giorgi's second lemma, parabolic**: measure information in the past region gives a
pointwise bound later. -/
theorem measureToPointwise_pdgClass {γ μ₀ : ℝ} (hγ : 0 ≤ γ) (hμ₀ : 0 < μ₀) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ MeasureToPointwiseRegion (parabolicBallFamily P.spatial)
      (pastRegion P.spatial) (pdgClass P γ) μ₀ θ := by
  set μ₁ := min μ₀ 1
  have hμ₁ : 0 < μ₁ := lt_min hμ₀ one_pos
  have hμ₁1 : μ₁ ≤ 1 := min_le_right _ _
  set CD := max P.spatial.doublingConst 1 with hCD
  have hCD1 : 1 ≤ CD := le_max_right _ _
  -- the first step (regain on standard cylinders)
  obtain ⟨δ₁, hδ₁, hδ₁16, hV1⟩ := step_lemma P hγ (α := μ₁ / 2) (by positivity) (by linarith)
  set lam₁ := Real.sqrt (δ₁ / 2) with hlam₁def
  have hlam₁ : 0 < lam₁ := Real.sqrt_pos.2 (by positivity)
  have hlam₁sq : lam₁ ^ 2 = δ₁ / 2 := Real.sq_sqrt (by positivity)
  have hlam₁1 : lam₁ ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith : δ₁ / 2 ≤ 1)).trans_eq Real.sqrt_one
  obtain ⟨η₁, hη₁, hη₁1, hV1'⟩ := hV1 lam₁ hlam₁ hlam₁1 (by rw [hlam₁sq]; linarith)
  -- the chain steps (regain on cylinders of shape `δ₂/2`)
  obtain ⟨δ₂, hδ₂, hδ₂16, hV2⟩ := step_lemma P hγ (α := 1 / CD ^ 2) (by positivity)
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ hCD1)
  obtain ⟨η₂, hη₂, hη₂1, hV2'⟩ := hV2 1 one_pos le_rfl (by linarith)
  set J : ℕ := ⌈16 / (δ₁ * δ₂)⌉₊ + 1 with hJdef
  set ε := η₁ * η₂ ^ J with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (mul_le_of_le_one_left (by positivity) hη₁1).trans (pow_le_one₀ hη₂.le hη₂1)
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (4 / lam₁) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨N, hfinal⟩ := final_step P hγ M
  refine ⟨ε / 2 ^ (N + 1), by positivity, (div_le_self hε.le (one_le_pow₀ (by norm_num))).trans hε1,
    fun z r hr u hu hu1 hinfo ↦ ?_⟩
  change ∀ᵐ y ∂((volume.prod μY).restrict (parabolicCyl P.spatial z r)), u y ≤ 1 at hu1
  change ∀ᵐ y ∂((volume.prod μY).restrict (parabolicCyl P.spatial z (r / 4))),
    u y ≤ 1 - ε / 2 ^ (N + 1)
  have hum : Measurable u := by
    obtain ⟨g, hadm, -⟩ := hu; exact P.measurable_fst z r (u, g) hadm
  have hr2 : 0 < r / 2 := by linarith
  set h₁ := δ₁ * (r / 2) ^ 2 with hh₁
  have hh₁0 : 0 < h₁ := by positivity
  have hh₁r : h₁ ≤ r ^ 2 / 64 := by
    rw [hh₁]; exact (mul_le_mul_of_nonneg_right hδ₁16 (sq_nonneg _)).trans_eq (by ring)
  have hinfo' : ENNReal.ofReal μ₁ * (volume.prod μY) (pastRegion P.spatial z r) ≤
      (volume.prod μY) {y | y ∈ pastRegion P.spatial z r ∧ u y ≤ 0} :=
    le_trans (by gcongr; exact min_le_left _ _) hinfo
  obtain ⟨p, hp1, hp2, hS0⟩ := exists_initial_window P hr hum hμ₁ (ℓ := h₁ / 8) (by positivity)
    (by linarith [sq_nonneg r]) hinfo'
  let S := {σ | σ ∈ Ioc p (p + h₁ / 8) ∧ σ ∈ Ioi (z.1 - r ^ 2) ∧
    ENNReal.ofReal (μ₁ / 2) * μY (P.spatial.ball z.2 (r / 2)) ≤
      μY (P.spatial.ball z.2 (r / 2) ∩ {x | u (σ, x) ≤ 0})}
  have hout1 := hV1' z r hr u hu hu1 (r / 2) hr2 (by linarith) p (by rw [hlam₁sq]; linarith)
    (by linarith [sq_nonneg r]) S (fun σ hσ ↦ hσ.1) (fun σ hσ ↦ hσ.2.1) hS0 (fun σ hσ ↦ hσ.2.2)
  -- the chain, at the scale `a`
  set a := lam₁ * r / 8 with ha
  have ha0 : 0 < a := by positivity
  set h₂ := δ₂ * (4 * a) ^ 2 with hh₂
  have h4a : (4 * a) ^ 2 = h₁ / 2 := by
    rw [ha, hh₁, show (4 * (lam₁ * r / 8)) ^ 2 = lam₁ ^ 2 * r ^ 2 / 4 by ring, hlam₁sq]; ring
  have hh₂0 : 0 < h₂ := by positivity
  have hh₂1 : h₂ ≤ h₁ / 32 := by
    rw [hh₂, h4a]; exact (mul_le_mul_of_nonneg_right hδ₂16 (by positivity)).trans_eq (by ring)
  set X := (z.1 - p - h₁ / 2) / (h₂ / 2) with hX
  have hX2 : 2 ≤ X := by rw [hX, le_div_iff₀ (by positivity)]; linarith [sq_nonneg r]
  set n₀ := ⌊X⌋₊ - 2 with hn₀
  have hfl : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX2)
  have hn₀a : (n₀ : ℝ) + 2 ≤ X := by
    rw [hn₀, Nat.cast_sub hfl]; push_cast; linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ X)]
  have hn₀b : X < n₀ + 3 := by
    rw [hn₀, Nat.cast_sub hfl]; push_cast; linarith [Nat.lt_floor_add_one X]
  have hA : (n₀ + 2) * h₂ / 2 ≤ z.1 - p - h₁ / 2 := by
    have := mul_le_mul_of_nonneg_right hn₀a (by positivity : (0 : ℝ) ≤ h₂ / 2)
    rw [hX, div_mul_cancel₀ _ (by positivity)] at this; linarith
  have hB : z.1 - p - h₁ / 2 < (n₀ + 3) * h₂ / 2 := by
    have := mul_lt_mul_of_pos_right hn₀b (by positivity : (0 : ℝ) < h₂ / 2)
    rw [hX, div_mul_cancel₀ _ (by positivity)] at this; linarith
  have hwin : chainWin z.1 h₂ (n₀ + 1) ⊆ Ioc (p + δ₁ * (r / 2) ^ 2 / 2) (p + δ₁ * (r / 2) ^ 2) := by
    rw [chainWin]; push_cast
    exact Ioc_subset_Ioc (by linarith) (by linarith)
  have hbase : ∀ᵐ τ ∂(volume.restrict (chainWin z.1 h₂ (n₀ + 1))),
      ∀ᵐ x ∂(μY.restrict (P.spatial.ball z.2 a)), u (τ, x) ≤ 1 - η₁ :=
    (ae_restrict_of_ae_restrict_of_subset hwin hout1).mono fun τ hτ ↦
      ae_restrict_of_ae_restrict_of_subset (P.spatial.ball_mono _
        (show a ≤ lam₁ * (r / 2) / 2 by rw [ha]; linarith [mul_pos hlam₁ hr])) hτ
  have hα₂ : ENNReal.ofReal (1 / CD ^ 2) * μY (P.spatial.ball z.2 (4 * a)) ≤
      μY (P.spatial.ball z.2 a) := by
    calc ENNReal.ofReal (1 / CD ^ 2) * μY (P.spatial.ball z.2 (4 * a))
        ≤ ENNReal.ofReal (1 / CD ^ 2) * (ENNReal.ofReal (CD ^ 2) * μY (P.spatial.ball z.2 a)) := by
          gcongr; exact measure_ball_le_pow P.spatial z.2 ha0 2 (by norm_num)
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity),
            ENNReal.ofReal_one, one_mul]
  have hchain := chain_steps P hδ₂ (by linarith) hη₂ hV2' hr hu hu1 ha0
    (by rw [ha]; linarith [mul_le_of_le_one_left hr.le hlam₁1]) hα₂ (n₀ := n₀)
    (by rw [← hh₂, h4a]; linarith) hη₁ hbase
  -- the slice information on `(t − r²/4, t]`
  have hn₀J : n₀ + 1 ≤ J := by
    have h1 : (n₀ : ℝ) + 1 ≤ 16 / (δ₁ * δ₂) := by
      have : X ≤ r ^ 2 / (h₂ / 2) := by
        rw [hX]; gcongr; linarith
      have e : r ^ 2 / (h₂ / 2) = 16 / (δ₁ * δ₂) := by
        rw [hh₂, h4a, hh₁]; field_simp; ring
      linarith
    have h2 := Nat.le_ceil (16 / (δ₁ * δ₂))
    have : (n₀ : ℝ) + 1 < J := by rw [hJdef]; push_cast; linarith
    exact_mod_cast this.le
  have hfin : ∀ᵐ τ ∂(volume.restrict (Ioc (z.1 - r ^ 2 / 4) z.1)),
      ∀ᵐ x ∂(μY.restrict (P.spatial.ball z.2 a)), u (τ, x) ≤ 1 - ε := by
    have hsub := Ioc_subset_biUnion_chainWin (t := z.1) hh₂0 (n := n₀) (L := r ^ 2 / 4)
      (by linarith)
    refine ae_restrict_of_ae_restrict_of_subset hsub
      ((ae_restrict_biUnion_finset_iff _ _ _).2 fun k hk ↦ ?_)
    have hk := Finset.mem_range.1 hk
    have := hchain (n₀ + 1 - k) (by omega)
    rw [show n₀ + 1 - (n₀ + 1 - k) = k by omega] at this
    refine this.mono fun τ hτ ↦ hτ.mono fun x hx ↦ hx.trans ?_
    have := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hη₂.le hη₂1 (by omega : n₀ + 1 - k ≤ J)) hη₁.le
    rw [hεdef]
    linarith
  have hlr : lam₁ * r ≤ r := mul_le_of_le_one_left hr.le hlam₁1
  have hM' : 4 < 2 ^ M * lam₁ := (div_lt_iff₀ hlam₁).1 hM
  exact hfinal z r hr u hu hu1 a (by rw [ha]; linarith)
    (measure_ball_le_pow P.spatial z.2 ha0 M (by
      calc r / 2 = 4 * r / 8 := by ring
        _ ≤ 2 ^ M * lam₁ * r / 8 := by gcongr
        _ = 2 ^ M * a := by rw [ha]; ring)) ε hε hfin

/-- **Parabolic Hölder continuity** for parabolic De Giorgi classes. -/
theorem exists_holder_pdgClass {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ z R, 0 < R → ∀ u ∈ pdgClass P γ z R, ∀ M : ℝ,
      (∀ᵐ y ∂((volume.prod μY).restrict (parabolicCyl P.spatial z R)), |u y| ≤ M) →
      ∀ w ∈ parabolicCyl P.spatial z (R / 2), ∀ r, 0 < r → r ≤ R / 2 →
        ∃ c : ℝ, ∀ᵐ y ∂((volume.prod μY).restrict (parabolicCyl P.spatial w r)),
          |u y - c| ≤ C * (r / R) ^ α * M := by
  obtain ⟨θ, hθ, hθ1, hMP⟩ := measureToPointwise_pdgClass P hγ (by norm_num : (0 : ℝ) < 1 / 2)
  exact exists_holder_region (parabolicBallFamily P.spatial) (isBallClass_pdgClass P γ)
    (I := pastRegion P.spatial) le_rfl hθ hθ1 hMP

end EllipticRegularity
