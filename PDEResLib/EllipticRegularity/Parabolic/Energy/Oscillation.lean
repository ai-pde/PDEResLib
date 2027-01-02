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
     `a ≈ √δ₁ r` (`exists_first_regain`).
  3. A chain of `step_lemma`s at the fixed scale `4a` (regain on cylinders of shape `δ₂/2`,
     affine rescaling at each step, `chain_steps`) carries this up to time `t`
     (`exists_slice_bound`).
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
  have hae : {s | s ∈ J ∧ q s} =ᵐ[volume] J :=
    ((ae_restrict_iff' hJm).1 h).mono fun s hs ↦ ⟨And.left, fun h ↦ ⟨h, hs h⟩⟩
  rwa [measure_congr hae]

omit [SFinite μY] in
/-- A property holding `μ`-a.e. on a measurable `B` holds on all of `B` up to measure zero. -/
theorem measure_le_inter_of_ae {B : Set Y} (hB : MeasurableSet B) {q : Y → Prop}
    (h : ∀ᵐ x ∂(μY.restrict B), q x) : μY B ≤ μY (B ∩ {x | q x}) :=
  measure_mono_ae (((ae_restrict_iff' hB).1 h).mono fun _ hx hB ↦ ⟨hB, hx hB⟩)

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

/-- **One step of the chain** at the fixed scale `4a` (`λ = 1`): `u ≤ 1 − ε` on `B(x, a)` in the
window `j + 1` gives `u ≤ 1 − ε η₂` on `B(x, a)` in the window `j`, by the step lemma for
`(u − (1 − ε))/ε`. -/
theorem chain_step {γ δ₂ η₂ α₂ : ℝ} (hδ₂ : 0 < δ₂) (hδ₂1 : δ₂ ≤ 1)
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
    {j : ℕ} (hroom : z.1 - r ^ 2 ≤ z.1 - (j + 1) * (δ₂ * (4 * a) ^ 2) / 2 - (4 * a) ^ 2)
    {ε : ℝ} (hε : 0 < ε)
    (hbase : ∀ᵐ τ ∂(volume.restrict (chainWin z.1 (δ₂ * (4 * a) ^ 2) (j + 1))),
      ∀ᵐ x ∂(μY.restrict (P.spatial.ball z.2 a)), u (τ, x) ≤ 1 - ε) :
    ∀ᵐ τ ∂(volume.restrict (chainWin z.1 (δ₂ * (4 * a) ^ 2) j)),
      ∀ᵐ x ∂(μY.restrict (P.spatial.ball z.2 a)), u (τ, x) ≤ 1 - ε * η₂ := by
  have ha2 : 0 < (4 * a) ^ 2 := by positivity
  set h := δ₂ * (4 * a) ^ 2
  have hh0 : 0 < h := by positivity
  have hhle : h ≤ (4 * a) ^ 2 := mul_le_of_le_one_left ha2.le hδ₂1
  have hjh : 0 ≤ (j : ℝ) * h := by positivity
  obtain ⟨hv, hv1⟩ := rescale_mem P hu hu1 hε
  set v := fun y ↦ 1 / ε * u y + -(1 - ε) / ε
  set p := z.1 - (j + 2) * h / 2 with hp
  have hwin : chainWin z.1 h (j + 1) = Ioc p (p + h / 2) := by
    rw [chainWin, hp]; push_cast; congr 1 <;> ring
  have hwin' : chainWin z.1 h j = Ioc (p + h / 2) (p + h) := by
    rw [chainWin, hp]; congr 1 <;> ring
  rw [hwin] at hbase
  have hS0 := measure_setOf_ne_zero_of_ae (J := Ioc p (p + h / 8)) measurableSet_Ioc
    (by simpa using hh0)
    (q := fun σ ↦ ENNReal.ofReal α₂ * μY (P.spatial.ball z.2 (4 * a)) ≤
      μY (P.spatial.ball z.2 (4 * a) ∩ {x | v (σ, x) ≤ 0}))
    ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right (by linarith)) hbase).mono
      fun τ hτ ↦ hα₂.trans ((measure_le_inter_of_ae (q := fun x ↦ v (τ, x) ≤ 0)
        (P.spatial.measurableSet_ball _ _) (hτ.mono fun x hx ↦
          (rescale_le_iff hε (u (τ, x)) 0).2 (by linarith))).trans
        (measure_mono (inter_subset_inter_left _ (P.spatial.ball_mono _ (by linarith))))))
  have hout := hV2 z r hr v hv hv1 (4 * a) (by positivity) (by linarith) p (by linarith)
    (by linarith) _ (fun σ hσ ↦ And.left hσ) (fun σ hσ ↦ mem_Ioi.2 (by linarith [hσ.1.1])) hS0
    (fun σ hσ ↦ hσ.2)
  rw [hwin']
  refine hout.mono fun τ hτ ↦ (ae_restrict_of_ae_restrict_of_subset
    (P.spatial.ball_mono _ (by linarith)) hτ).mono fun x hx ↦ ?_
  linarith [(rescale_le_iff hε _ _).1 hx]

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
  intro i
  induction i with
  | zero => intro _; simpa using hbase
  | succ i ih =>
    intro hi
    obtain ⟨j, hj⟩ : ∃ j, n₀ + 1 - i = j + 1 := ⟨n₀ - i, by omega⟩
    have hjn : (j : ℝ) ≤ n₀ := by exact_mod_cast (show j ≤ n₀ by omega)
    have ih := ih (by omega)
    rw [hj] at ih
    rw [show n₀ + 1 - (i + 1) = j by omega, pow_succ, ← mul_assoc]
    exact chain_step P hδ₂ hδ₂1 hV2 hr hu hu1 ha h8a hα₂ (hroom.trans (by gcongr))
      (by positivity) ih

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
  set B := P.spatial.ball z.2 (r / 2)
  set c := ENNReal.ofReal (μ₁ / 2) * μY B
  by_contra! hne
  -- otherwise `|B ∩ {u(s) ≤ 0}| < c` for a.e. `s` in every window, so for a.e. `s`
  have hae : ∀ᵐ s ∂(volume.restrict (Ioc (z.1 - r ^ 2) (z.1 - r ^ 2 / 2))),
      μY (B ∩ {x | u (s, x) ≤ 0}) ≤ c := by
    have := ae_restrict_Ioc_of_windows (c := z.1 - r ^ 2 + ℓ) (b := z.1 - r ^ 2 / 2) hℓ
      (by linarith) (p := fun s ↦ μY (B ∩ {x | u (s, x) ≤ 0}) ≤ c) fun T hT hT' ↦ by
        filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1
          (hne (T - ℓ) (by linarith) (by linarith))), ae_restrict_mem measurableSet_Ioc]
          with s hs hsT
        exact le_of_not_ge fun h ↦ hs ⟨by simpa using hsT, mem_Ioi.2 (by linarith [hsT.1]), h⟩
    rwa [add_sub_cancel_right] at this
  have hle : (volume.prod μY) {y | y ∈ pastRegion P.spatial z r ∧ u y ≤ 0} ≤
      ENNReal.ofReal (μ₁ / 2) * (volume.prod μY) (pastRegion P.spatial z r) := by
    refine (measure_Ioc_prod_inter (measurableSet_le hu measurable_const) _ _ _).trans_le
      ((lintegral_mono_ae hae).trans_eq ?_)
    rw [setLIntegral_const, pastRegion, Measure.prod_prod]; ring
  have := hinfo.trans hle
  rw [ENNReal.mul_le_mul_iff_left (measure_pastRegion_pos P.spatial z hr).ne' (by
      rw [pastRegion, Measure.prod_prod]
      exact ENNReal.mul_ne_top (by simp) (P.spatial.measure_ball_lt_top _ _).ne),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  linarith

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
  have hr := ENNReal.toReal_mono (by finiteness) (h.trans (by gcongr :
    _ ≤ 4 * ENNReal.ofReal Cc ^ 2 * (ENNReal.ofReal Kc * W) * W))
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hbβ.le,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal hCc, ENNReal.toReal_ofReal hKc,
    ENNReal.toReal_ofNat] at hr
  rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hW]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_iff_left₀ (by positivity) ENNReal.toReal_nonneg
    two_ne_zero).1 (le_of_mul_le_mul_left ?_ (by positivity : 0 < (Nn : ℝ) * bβ ^ 2)))
  calc (Nn : ℝ) * bβ ^ 2 * (4 * C₀ ^ 2 * A.toReal) ^ 2
      = 16 * C₀ ^ 4 * ((Nn : ℝ) * (bβ * A.toReal) ^ 2) := by ring
    _ ≤ 16 * C₀ ^ 4 * (4 * Cc ^ 2 * (Kc * W.toReal) * W.toReal) := by gcongr
    _ = 64 * C₀ ^ 4 * (Kc * Cc ^ 2) * W.toReal ^ 2 := by ring
    _ ≤ 64 * C₀ ^ 4 * L * W.toReal ^ 2 := by gcongr
    _ ≤ _ := by gcongr

/-- `x ≤ D y` gives `D⁻¹ x ≤ y` for `D > 0`. -/
theorem ofReal_one_div_mul_le {D : ℝ} (hD : 0 < D) {x y : ℝ≥0∞} (h : x ≤ ENNReal.ofReal D * y) :
    ENNReal.ofReal (1 / D) * x ≤ y := by
  rw [one_div, ENNReal.ofReal_inv_of_pos hD, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_of_le_mul' h

/-- The energy constant of `energy_thetaCyl` from `Q_{r/2}` to `Q_r`, compared with `|Q_{r/2}|`:
`((r² − (r/2)²)⁻¹ + γ (r/2)^{−2}) |Q_r| ≤ (4/(3r²) + 4γ/r²) 4C_D |Q_{r/2}|`. -/
theorem energy_const_mul_measure_le {γ : ℝ} (hγ : 0 ≤ γ) (z : ℝ × Y) {r : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal ((1 * (r ^ 2 - (r / 2) ^ 2))⁻¹) + ENNReal.ofReal (γ * (r - r / 2) ^ (-2 : ℝ))) *
        (volume.prod μY) (thetaCyl P.spatial z 1 r) ≤
      ENNReal.ofReal ((4 / (3 * r ^ 2) + 4 * γ / r ^ 2) * (4 * max P.spatial.doublingConst 1)) *
        (volume.prod μY) (thetaCyl P.spatial z 1 (r / 2)) := by
  have hr2 : 0 < r / 2 := by positivity
  rw [show (1 * (r ^ 2 - (r / 2) ^ 2))⁻¹ = 4 / (3 * r ^ 2) by field_simp; ring,
    show γ * (r - r / 2) ^ (-2 : ℝ) = 4 * γ / r ^ 2 by
      rw [sub_half, Real.rpow_neg hr2.le, Real.rpow_two]; field_simp; ring,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    mul_assoc]
  refine mul_le_mul' le_rfl ?_
  have hd := P.spatial.measure_ball_two_mul_le_max z.2 hr2
  rw [mul_div_cancel₀ _ two_ne_zero] at hd
  rw [measure_thetaCyl, measure_thetaCyl, show 1 * r ^ 2 = 4 * (1 * (r / 2) ^ 2) by ring,
    ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_mul zero_le_four]
  exact (mul_le_mul' le_rfl hd).trans_eq (by ring)

/-- **Shrinking of superlevel sets**: for a fraction `β > 0` and `C₀` there is `N`, depending also
on `γ` and the constants of `P`, such that for `v ≤ 1` in `PDG⁺` on `Q_r(z)` with `v(τ) ≤ 0` on a
fraction `β` of `B(x, r/2)` for a.e. `τ ∈ (t − r²/4, t]`,
`4C₀² |Q_{r/2}(z) ∩ {v > 1 − 2^{−N}}| ≤ |Q_{r/2}(z)|`. -/
theorem exists_measure_superlevel_le {γ : ℝ} (hγ : 0 ≤ γ) (C₀ : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ N : ℕ, ∀ z r, 0 < r → ∀ v g, (v, g) ∈ P.adm z r → MemPDGPlus P γ z r v g →
      (∀ᵐ y ∂((volume.prod μY).restrict (parabolicCyl P.spatial z r)), v y ≤ 1) →
      (∀ᵐ τ ∂(volume.restrict (Ioc (z.1 - 1 * (r / 2) ^ 2) z.1)),
        ENNReal.ofReal β * μY (P.spatial.ball z.2 (r / 2)) ≤
          μY (P.spatial.ball z.2 (r / 2) ∩ {x | v (τ, x) ≤ 1 - 1})) →
      ENNReal.ofReal (4 * C₀ ^ 2) * (volume.prod μY)
          (thetaCyl P.spatial z 1 (r / 2) ∩ {y | 1 - 1 / 2 ^ N < v y}) ≤
        (volume.prod μY) (thetaCyl P.spatial z 1 (r / 2)) := by
  have hbβ : 0 < β ^ (1 - 1 / P.nu) := Real.rpow_pos_of_pos hβ _
  set Ci := max P.isoConst 0
  set CD := max P.spatial.doublingConst 1
  set L := (4 / 3 + 4 * γ) * CD * Ci ^ 2 with hL
  obtain ⟨N, hN⟩ := exists_nat_gt (64 * C₀ ^ 4 * L / (β ^ (1 - 1 / P.nu)) ^ 2)
  have hL0 : 0 ≤ L := by positivity
  refine ⟨N, fun z r hr v g hadm hP hv1 hinfo ↦ ?_⟩
  have hvm := P.measurable_fst z r (v, g) hadm
  have hr2 : 0 < r / 2 := by linarith
  have hEn : EnergyPlusOn P γ 1 z r v g := hP.energyPlusOn subset_rfl (by rw [one_mul]) le_rfl
  have hstrip := measure_inter_lt_strip_le hvm (P.measurable_snd z r (v, g) hadm)
    (P.snd_nonneg z r (v, g) hadm) (P.spatial.measurableSet_ball _ _)
    (P.spatial.measure_ball_pos _ _ hr2).ne' (P.spatial.measure_ball_lt_top _ _).ne
    P.one_le_nu hβ one_pos N hinfo (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc_left (by nlinarith)) (isoperimetric_ae_ball P hr.le hadm hr2 (by linarith)))
    fun j _ ↦ (energy_thetaCyl P one_pos hvm hEn hr2 (by linarith) le_rfl _).2.trans (by
      refine (mul_le_mul' le_rfl (setLIntegral_max_sub_sq_le' hvm
        (ae_restrict_of_ae_restrict_of_subset (thetaCyl_subset_parabolicCyl _ _ le_rfl hr.le)
          hv1))).trans_eq ?_
      rw [sub_sub_cancel, mul_left_comm])
  rw [ENNReal.ofReal_rpow_of_nonneg hβ.le
    (sub_nonneg.2 (div_le_one_of_le₀ P.one_le_nu (by linarith [P.one_le_nu])))] at hstrip
  exact final_density (Cc := Ci * (r / 2)) (L := L) hbβ (measure_thetaCyl_lt_top _ _ _ _).ne
    (by positivity) (by positivity)
    (Nat.cast_pos.1 ((by positivity : 0 ≤ 64 * C₀ ^ 4 * L / (β ^ (1 - 1 / P.nu)) ^ 2).trans_lt hN))
    hstrip (energy_const_mul_measure_le P hγ z hr)
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hr2.le))
    (le_of_eq (by rw [hL]; field_simp; ring)) ((div_lt_iff₀ (by positivity)).1 hN).le
    (measure_mono inter_subset_left)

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
  have hCD : 0 < max P.spatial.doublingConst 1 ^ M := by positivity
  obtain ⟨C₀, hC₀, hlb⟩ := ae_le_add_of_energyPlusOn P hγ one_pos le_rfl
  obtain ⟨N, hN⟩ := exists_measure_superlevel_le P hγ C₀ (one_div_pos.2 hCD)
  refine ⟨N, fun z r hr u hu hu1 a har hBa ε hε hfin ↦ ?_⟩
  obtain ⟨⟨g, hadm, hP, -⟩, hv1⟩ := rescale_mem P hu hu1 hε
  set v := fun y ↦ 1 / ε * u y + -(1 - ε) / ε
  have hr2 : 0 < r / 2 := by linarith
  have hdens := hN z r hr v g hadm hP hv1 (by
    rw [show z.1 - 1 * (r / 2) ^ 2 = z.1 - r ^ 2 / 4 by ring]
    filter_upwards [hfin] with τ hτ
    refine (ofReal_one_div_mul_le hCD hBa).trans ((measure_le_inter_of_ae
      (q := fun x ↦ v (τ, x) ≤ 1 - 1) (P.spatial.measurableSet_ball _ _) (hτ.mono fun x hx ↦
        (rescale_le_iff hε (u (τ, x)) _).2 (by linarith))).trans
      (measure_mono (inter_subset_inter_left _ (P.spatial.ball_mono _ har)))))
  -- local boundedness on `Q_{r/2}(z)`
  have hcyl : parabolicCyl P.spatial z (r / 2) ⊆ parabolicCyl P.spatial z r :=
    (parabolicBallFamily P.spatial).ball_mono z (by linarith)
  have hout := ae_le_of_density_le P (P.measurable_fst z r (v, g) hadm) one_pos hr2 hC₀
    (sub_le_self 1 (by positivity : 0 ≤ 1 / (2 : ℝ) ^ N))
    (hlb z (r / 2) hr2 v g (P.adm_restrict z r z (r / 2) hr2 hcyl hadm)
      (hP.energyPlusOn (P.spatial.ball_mono _ (by linarith)) (by nlinarith) le_rfl) _)
    (ae_restrict_of_ae_restrict_of_subset
      ((thetaCyl_subset_parabolicCyl _ _ le_rfl hr2.le).trans hcyl) hv1) hdens
  rw [show r / 2 / 2 = r / 4 by ring, thetaCyl_one _ _ (by linarith)] at hout
  refine hout.mono fun y hy ↦ ((rescale_le_iff hε (u y) _).1 hy).trans_eq ?_
  rw [pow_succ]; field_simp; ring

/-- `(t − L, t] ⊆ ⋃_{k ≤ n+1} (t − (k+1)h/2, t − kh/2]` when `L ≤ (n + 2) h/2`. -/
theorem Ioc_subset_biUnion_chainWin {t h L : ℝ} (hh : 0 < h) {n : ℕ}
    (hL : L ≤ (n + 2) * h / 2) :
    Ioc (t - L) t ⊆ ⋃ k ∈ Finset.range (n + 2), chainWin t h k := by
  intro τ hτ
  obtain ⟨k, hk1, hk2⟩ := exists_natCast_mul_le_lt (half_pos hh) (sub_nonneg.2 hτ.2)
  have hkn : k < n + 2 := by
    have : (k : ℝ) * (h / 2) < (n + 2) * (h / 2) := by linarith [hτ.1]
    exact_mod_cast lt_of_mul_lt_mul_right this (by positivity)
  exact mem_biUnion (Finset.mem_range.2 hkn) ⟨by linarith, by linarith⟩

/-- For `0 < h ≤ L` there is `n` with `(n + 2) h/2 ≤ L < (n + 3) h/2`. -/
theorem exists_natCast_add_two_mul_le_lt {h L : ℝ} (hh : 0 < h) (hL : h ≤ L) :
    ∃ n : ℕ, (n + 2) * h / 2 ≤ L ∧ L < (n + 3) * h / 2 := by
  obtain ⟨n, h1, h2⟩ := exists_natCast_mul_le_lt (half_pos hh) (sub_nonneg.2 hL)
  exact ⟨n, by linarith, by linarith⟩

/-- **The first regain step**: measure information in the past region gives `u ≤ 1 − η` on
`(p + h/2, p + h] × B(x, λr/4)` for some `p ∈ [t − r², t − r²/2)`, where `h = δ (r/2)²` and
`λ² = δ/2` (one `step_lemma` after `exists_initial_window`). -/
theorem exists_first_regain {γ μ₀ : ℝ} (hγ : 0 ≤ γ) (hμ₀ : 0 < μ₀) :
    ∃ δ lam η : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧ 0 < lam ∧ lam ^ 2 = δ / 2 ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ z r, 0 < r → ∀ u ∈ pdgClass P γ z r,
      (∀ᵐ y ∂((volume.prod μY).restrict (parabolicCyl P.spatial z r)), u y ≤ 1) →
      ENNReal.ofReal μ₀ * (volume.prod μY) (pastRegion P.spatial z r) ≤
        (volume.prod μY) {y | y ∈ pastRegion P.spatial z r ∧ u y ≤ 0} →
      ∃ p, z.1 - r ^ 2 ≤ p ∧ p < z.1 - r ^ 2 / 2 ∧
        ∀ᵐ τ ∂(volume.restrict (Ioc (p + δ * (r / 2) ^ 2 / 2) (p + δ * (r / 2) ^ 2))),
          ∀ᵐ x ∂(μY.restrict (P.spatial.ball z.2 (lam * (r / 2) / 2))), u (τ, x) ≤ 1 - η := by
  have hμ₁ : 0 < min μ₀ 1 := lt_min hμ₀ one_pos
  obtain ⟨δ, hδ, hδ1, hstep⟩ := step_lemma P hγ (half_pos hμ₁) (by linarith [min_le_right μ₀ 1])
  have hsq : Real.sqrt (δ / 2) ^ 2 = δ / 2 := Real.sq_sqrt (by positivity)
  obtain ⟨η, hη, hη1, hη'⟩ := hstep (Real.sqrt (δ / 2)) (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_le_one.2 (by linarith)) (by rw [hsq]; linarith)
  refine ⟨δ, _, η, hδ, hδ1, Real.sqrt_pos.2 (by positivity), hsq, hη, hη1,
    fun z r hr u hu hu1 hinfo ↦ ?_⟩
  have hum : Measurable u := by
    obtain ⟨g, hadm, -⟩ := hu; exact P.measurable_fst z r (u, g) hadm
  have hh : 0 < δ * (r / 2) ^ 2 := by positivity
  have hhr : δ * (r / 2) ^ 2 ≤ r ^ 2 / 64 :=
    (mul_le_mul_of_nonneg_right hδ1 (sq_nonneg _)).trans_eq (by ring)
  obtain ⟨p, hp1, hp2, hS0⟩ := exists_initial_window P hr hum hμ₁ (by positivity)
    (by linarith [sq_nonneg r] : δ * (r / 2) ^ 2 / 8 ≤ r ^ 2 / 2)
    (le_trans (by gcongr; exact min_le_left _ _) hinfo)
  refine ⟨p, hp1, hp2, hη' z r hr u hu hu1 (r / 2) (by positivity) (by linarith) p
    (by rw [hsq]; linarith) (by linarith [sq_nonneg r]) _ ?_ ?_ hS0 ?_⟩
  exacts [fun σ hσ ↦ hσ.1, fun σ hσ ↦ hσ.2.1, fun σ hσ ↦ hσ.2.2]

/-- **Slice bounds up to the final time**: measure information in the past region gives
`u(τ) ≤ 1 − ε` on `B(x, λr/8)` for a.e. `τ ∈ (t − r²/4, t]` (the first regain step, then the chain
of steps with at most `16/(δ₁δ₂)` members). -/
theorem exists_slice_bound {γ μ₀ : ℝ} (hγ : 0 ≤ γ) (hμ₀ : 0 < μ₀) :
    ∃ lam ε : ℝ, 0 < lam ∧ lam ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ z r, 0 < r → ∀ u ∈ pdgClass P γ z r,
      (∀ᵐ y ∂((volume.prod μY).restrict (parabolicCyl P.spatial z r)), u y ≤ 1) →
      ENNReal.ofReal μ₀ * (volume.prod μY) (pastRegion P.spatial z r) ≤
        (volume.prod μY) {y | y ∈ pastRegion P.spatial z r ∧ u y ≤ 0} →
      ∀ᵐ τ ∂(volume.restrict (Ioc (z.1 - r ^ 2 / 4) z.1)),
        ∀ᵐ x ∂(μY.restrict (P.spatial.ball z.2 (lam * r / 8))), u (τ, x) ≤ 1 - ε := by
  set CD := max P.spatial.doublingConst 1
  obtain ⟨δ₁, lam, η₁, hδ₁, hδ₁1, hlam, hlamsq, hη₁, hη₁1, hfirst⟩ := exists_first_regain P hγ hμ₀
  have hlam1 : lam ≤ 1 := (sq_le_one_iff₀ hlam.le).1 (by linarith)
  -- the chain steps (regain on cylinders of shape `δ₂/2`)
  obtain ⟨δ₂, hδ₂, hδ₂1, hV⟩ := step_lemma P hγ (α := 1 / CD ^ 2) (by positivity)
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (le_max_right _ _))
  obtain ⟨η₂, hη₂, hη₂1, hV⟩ := hV 1 one_pos le_rfl (by linarith)
  set J : ℕ := ⌈16 / (δ₁ * δ₂)⌉₊
  refine ⟨lam, η₁ * η₂ ^ J, hlam, hlam1, by positivity, (mul_le_of_le_one_left (by positivity)
    hη₁1).trans (pow_le_one₀ hη₂.le hη₂1), fun z r hr u hu hu1 hinfo ↦ ?_⟩
  obtain ⟨p, hp1, hp2, hout⟩ := hfirst z r hr u hu hu1 hinfo
  set h₁ := δ₁ * (r / 2) ^ 2 with hh₁
  have hh₁0 : 0 < h₁ := by positivity
  have hh₁r : h₁ ≤ r ^ 2 / 64 :=
    (mul_le_mul_of_nonneg_right hδ₁1 (sq_nonneg _)).trans_eq (by ring)
  set a := lam * r / 8 with ha
  have ha0 : 0 < a := by positivity
  set h₂ := δ₂ * (4 * a) ^ 2 with hh₂
  have h4a : (4 * a) ^ 2 = h₁ / 2 := by
    rw [ha, hh₁, show (4 * (lam * r / 8)) ^ 2 = lam ^ 2 * r ^ 2 / 4 by ring, hlamsq]; ring
  have hh₂0 : 0 < h₂ := by positivity
  have hh₂1 : h₂ ≤ h₁ / 32 := by
    rw [hh₂, h4a]; exact (mul_le_mul_of_nonneg_right hδ₂1 (by positivity)).trans_eq (by ring)
  obtain ⟨n₀, hA, hB⟩ := exists_natCast_add_two_mul_le_lt hh₂0
    (by linarith [sq_nonneg r] : h₂ ≤ z.1 - p - h₁ / 2)
  have hwin : chainWin z.1 h₂ (n₀ + 1) ⊆ Ioc (p + h₁ / 2) (p + h₁) := by
    rw [chainWin]; push_cast
    exact Ioc_subset_Ioc (by linarith) (by linarith)
  have hchain := chain_steps P hδ₂ (by linarith) hη₂ hV hr hu hu1 ha0
    (by rw [ha]; linarith [mul_le_of_le_one_left hr.le hlam1])
    (ofReal_one_div_mul_le (by positivity) (measure_ball_le_pow P.spatial z.2 ha0 2 (by norm_num)))
    (by rw [← hh₂, h4a]; linarith) hη₁
    ((ae_restrict_of_ae_restrict_of_subset hwin hout).mono fun τ hτ ↦
      ae_restrict_of_ae_restrict_of_subset (P.spatial.ball_mono _
        (by rw [ha]; linarith [mul_pos hlam hr])) hτ)
  have hn₀J : n₀ + 1 ≤ J := by
    have h1 : (n₀ : ℝ) + 2 ≤ 16 / (δ₁ * δ₂) := by
      rw [le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < r ^ 2 / 16)
      have : (n₀ + 2) * h₂ / 2 ≤ r ^ 2 := by linarith
      rw [hh₂, h4a, hh₁] at this
      linarith
    exact_mod_cast (by linarith : (n₀ : ℝ) + 1 ≤ 16 / (δ₁ * δ₂)).trans (Nat.le_ceil _)
  -- the windows `0, …, n₀ + 1` cover `(t − r²/4, t]`
  refine ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_biUnion_chainWin hh₂0 (n := n₀) (by linarith))
    ((ae_restrict_biUnion_finset_iff _ _ _).2 fun k hk ↦ ?_)
  have hk := Finset.mem_range.1 hk
  have := hchain (n₀ + 1 - k) (by omega)
  rw [show n₀ + 1 - (n₀ + 1 - k) = k by omega] at this
  refine this.mono fun τ hτ ↦ hτ.mono fun x hx ↦ hx.trans (sub_le_sub_left ?_ 1)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hη₂.le hη₂1 (by omega)) hη₁.le

/-- **De Giorgi's second lemma, parabolic**: measure information in the past region gives a
pointwise bound later. -/
theorem measureToPointwise_pdgClass {γ μ₀ : ℝ} (hγ : 0 ≤ γ) (hμ₀ : 0 < μ₀) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ MeasureToPointwiseRegion (parabolicBallFamily P.spatial)
      (pastRegion P.spatial) (pdgClass P γ) μ₀ θ := by
  obtain ⟨lam, ε, hlam, hlam1, hε, hε1, hslice⟩ := exists_slice_bound P hγ hμ₀
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (4 / lam) (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hlam] at hM
  obtain ⟨N, hfinal⟩ := final_step P hγ M
  refine ⟨ε / 2 ^ (N + 1), by positivity, (div_le_self hε.le (one_le_pow₀ one_le_two)).trans hε1,
    fun z r hr u hu hu1 hinfo ↦ hfinal z r hr u hu hu1 (lam * r / 8)
      (by linarith [mul_le_of_le_one_left hr.le hlam1])
      (measure_ball_le_pow P.spatial z.2 (by positivity) M ?_) ε hε
      (hslice z r hr u hu hu1 hinfo)⟩
  linarith [mul_le_mul_of_nonneg_right hM.le hr.le]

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
