import PDEResLib.EllipticRegularity.Elliptic.Energy.Oscillation
import PDEResLib.EllipticRegularity.Parabolic.Energy.Setting

/-!
# Local boundedness for parabolic De Giorgi classes

Classical sources: Ladyzhenskaya–Solonnikov–Ural'tseva (Ch. II, §6), DiBenedetto (*Degenerate
Parabolic Equations*, Ch. II), Lieberman (Ch. VI).

* `energy_thetaCyl` — the **cylinder energy estimate**: averaging the two-time energy inequality
  over `t₁ ∈ (t − r², t − ρ²]` gives, for `ρ < r ≤ R`,
  `ess sup_{(t−ρ², t]} ∫_{B_ρ} (u−k)₊² , ∫∫_{Q_ρ ∩ {u>k}} g² ≤ ((r²−ρ²)⁻¹ + γ (r−ρ)^{−2}) ∫∫_{Q_r}
  (u−k)₊²`;
* `ae_le_add_of_memPDGPlus` — **local boundedness** (De Giorgi's first lemma, parabolic): the
  parabolic Sobolev inequality, the energy estimate and Chebyshev give the recurrence
  `Y(h, ρ) ≤ C (r−ρ)^{−2} (h−k)^{−2κ} Y(k, r)^{1+κ}`, `κ = 2/(ν+2)`, for the normalized
  `Y(k, ρ) = ∫∫_{Q_{Rρ}} (u−k)₊² / |Q_R|`, and `exists_ae_le_of_level_radius` concludes.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Section II.6.
* E. DiBenedetto, *Degenerate Parabolic Equations*, Springer, 1993, Chapter II.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996, Chapter
  VI.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {Y : Type*} [MeasurableSpace Y] {μY : Measure Y} [SFinite μY]

/-- Fubini on a time–space rectangle. -/
theorem setLIntegral_Ioc_prod {f : ℝ × Y → ℝ≥0∞} (hf : Measurable f) (a b : ℝ) (B : Set Y) :
    ∫⁻ y in Ioc a b ×ˢ B, f y ∂(volume.prod μY) = ∫⁻ s in Ioc a b, ∫⁻ x in B, f (s, x) ∂μY := by
  rw [← Measure.prod_restrict, lintegral_prod _ hf.aemeasurable]

/-- **Left continuity at the top time**: a bound on `∫∫_{(a, t] × B ∩ S} f` for a.e. `t ∈ (a, T]`
holds at `t = T`. -/
theorem setLIntegral_Ioc_prod_inter_le_of_ae {f : ℝ × Y → ℝ≥0∞} {a T : ℝ} {B : Set Y}
    {S : Set (ℝ × Y)} {c : ℝ≥0∞}
    (h : ∀ᵐ t ∂(volume.restrict (Ioc a T)), ∫⁻ y in Ioc a t ×ˢ B ∩ S, f y ∂(volume.prod μY) ≤ c) :
    ∫⁻ y in Ioc a T ×ˢ B ∩ S, f y ∂(volume.prod μY) ≤ c := by
  rcases le_or_gt T a with hTa | haT
  · simp [Ioc_eq_empty_of_le hTa]
  have hlt : ∀ t < T, ∫⁻ y in Ioc a t ×ˢ B ∩ S, f y ∂(volume.prod μY) ≤ c := fun t ht ↦ by
    obtain ⟨t', ht', hc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (by simp [haT, ht] : volume (Ioc (max a t) T) ≠ 0)
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left (le_max_left _ _)) h)
    refine (lintegral_mono_set ?_).trans hc
    gcongr
    exact (le_max_right _ _).trans ht'.1.le
  obtain ⟨t, htm, htT, hlim⟩ := exists_seq_strictMono_tendsto T
  have hsub : Ioc a T ×ˢ B ∩ S ⊆ (⋃ n, Ioc a (t n) ×ˢ B ∩ S) ∪ ({T} ×ˢ univ) := by
    rintro ⟨s, x⟩ ⟨⟨⟨hs, hs'⟩, hx⟩, hS⟩
    rcases hs'.lt_or_eq with hsT | rfl
    · obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hsT)).exists
      exact .inl (mem_iUnion.2 ⟨n, ⟨⟨hs, le_of_lt hn⟩, hx⟩, hS⟩)
    · exact .inr ⟨rfl, mem_univ _⟩
  refine ((lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)).trans ?_
  have hmono : Monotone fun n ↦ Ioc a (t n) ×ˢ B ∩ S := fun m n hmn ↦ by
    have := htm.monotone hmn
    dsimp only
    gcongr
  rw [setLIntegral_measure_zero ({T} ×ˢ univ) _ (by simp [Measure.prod_prod]), add_zero,
    setLIntegral_iUnion_of_directed _ hmono.directed_le]
  exact iSup_le fun n ↦ hlt _ (htT n)

/-- **Chebyshev** for the truncation: `(h−k)² |S ∩ {u > h}| ≤ ∫_S (u−k)₊²`. -/
theorem ofReal_sq_mul_measure_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → ℝ}
    (hu : Measurable u) (S : Set α) {k h : ℝ} (hkh : k ≤ h) :
    ENNReal.ofReal ((h - k) ^ 2) * μ (S ∩ {y | h < u y}) ≤
      ∫⁻ y in S, ENNReal.ofReal (max (u y - k) 0 ^ 2) ∂μ := by
  rw [← setLIntegral_const]
  refine (setLIntegral_mono (by fun_prop) fun y hy ↦ ENNReal.ofReal_le_ofReal ?_).trans
    (lintegral_mono_set inter_subset_left)
  have : h - k ≤ max (u y - k) 0 := le_max_of_le_left (by linarith [hy.2.out])
  gcongr

/-- `∫_S (u−k)₊² < ∞` when `∫_S u² < ∞` and `|S| < ∞`. -/
theorem setLIntegral_max_sub_sq_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℝ} (hu : Measurable u) {S : Set α} (hS : μ S < ⊤)
    (h : ∫⁻ y in S, ENNReal.ofReal (u y ^ 2) ∂μ < ⊤) (k : ℝ) :
    ∫⁻ y in S, ENNReal.ofReal (max (u y - k) 0 ^ 2) ∂μ < ⊤ := by
  calc _ ≤ ∫⁻ y in S, (2 * ENNReal.ofReal (u y ^ 2) + ENNReal.ofReal (2 * k ^ 2)) ∂μ := by
        refine lintegral_mono fun y ↦ ?_
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases max_cases (u y - k) 0 with h | h <;> rw [h.1] <;>
          nlinarith [sq_nonneg (u y), sq_nonneg k, sq_nonneg (u y + k)]
    _ = 2 * ∫⁻ y in S, ENNReal.ofReal (u y ^ 2) ∂μ + ENNReal.ofReal (2 * k ^ 2) * μ S := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          setLIntegral_const]
    _ < ⊤ := by finiteness

omit [SFinite μY] in
/-- For `r ≥ 0`, `Q_r(z) = (t − r², t] × B(x, r)`. -/
theorem parabolicCyl_of_pos (BY : BallFamily Y μY) (z : ℝ × Y) {r : ℝ} (hr : 0 ≤ r) :
    parabolicCyl BY z r = Ioc (z.1 - r ^ 2) z.1 ×ˢ BY.ball z.2 r := by
  rw [parabolicCyl, max_eq_left hr]

/-- The cylinder of height `θ r²`: `Q^θ_r(z) = (t − θ r², t] × B(x, r)`. -/
def thetaCyl (BY : BallFamily Y μY) (z : ℝ × Y) (θ r : ℝ) : Set (ℝ × Y) :=
  Ioc (z.1 - θ * r ^ 2) z.1 ×ˢ BY.ball z.2 r

omit [SFinite μY] in
/-- `Q^1_r(z) = Q_r(z)` for `r > 0`. -/
theorem thetaCyl_one (BY : BallFamily Y μY) (z : ℝ × Y) {r : ℝ} (hr : 0 < r) :
    thetaCyl BY z 1 r = parabolicCyl BY z r := by
  rw [thetaCyl, parabolicCyl_of_pos BY z hr.le, one_mul]

omit [SFinite μY] in
/-- `Q^θ_r(z)` is monotone in `r ≥ 0`. -/
theorem thetaCyl_mono (BY : BallFamily Y μY) (z : ℝ × Y) {θ a b : ℝ} (hθ : 0 ≤ θ) (ha : 0 ≤ a)
    (hab : a ≤ b) : thetaCyl BY z θ a ⊆ thetaCyl BY z θ b :=
  prod_mono (Ioc_subset_Ioc_left (by gcongr)) (BY.ball_mono _ hab)

/-- `|Q^θ_r(z)| = θ r² |B(x, r)|` for `θ ≥ 0`. -/
theorem measure_thetaCyl (BY : BallFamily Y μY) (z : ℝ × Y) {θ : ℝ} (r : ℝ) :
    (volume.prod μY) (thetaCyl BY z θ r) = ENNReal.ofReal (θ * r ^ 2) * μY (BY.ball z.2 r) := by
  rw [thetaCyl, Measure.prod_prod, Real.volume_Ioc, sub_sub_cancel]

/-- `0 < |Q^θ_r(z)| < ∞` for `θ, r > 0`. -/
theorem measure_thetaCyl_pos (BY : BallFamily Y μY) (z : ℝ × Y) {θ r : ℝ} (hθ : 0 < θ)
    (hr : 0 < r) : 0 < (volume.prod μY) (thetaCyl BY z θ r) := by
  rw [measure_thetaCyl]
  exact ENNReal.mul_pos (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)
    (BY.measure_ball_pos _ _ hr).ne'

/-- `|Q^θ_r(z)| < ∞`. -/
theorem measure_thetaCyl_lt_top (BY : BallFamily Y μY) (z : ℝ × Y) (θ r : ℝ) :
    (volume.prod μY) (thetaCyl BY z θ r) < ⊤ := by
  rw [measure_thetaCyl]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (BY.measure_ball_lt_top _ _)

variable (P : ParabolicEnergySetting Y μY)

/-- The **two-time energy inequality on `Q^θ_R(z)`**: for balls `B(x, ρ) ⊂ B(x, r)`, `r ≤ R`, and
a.e. `t₁ < t₂` in `(t − θR², t]`. -/
def EnergyPlusOn (γ θ : ℝ) (z : ℝ × Y) (R : ℝ) (u g : ℝ × Y → ℝ) : Prop :=
  ∀ r, r ≤ R → ∀ ρ, 0 < ρ → ρ < r → ∀ k : ℝ,
    ∀ᵐ t₁ ∂(volume.restrict (Ioc (z.1 - θ * R ^ 2) z.1)), ∀ᵐ t₂ ∂(volume.restrict (Ioc t₁ z.1)),
      ∫⁻ x in P.spatial.ball z.2 ρ, ENNReal.ofReal (max (u (t₂, x) - k) 0 ^ 2) ∂μY +
          ∫⁻ y in Ioc t₁ t₂ ×ˢ P.spatial.ball z.2 ρ ∩ {y | k < u y}, ENNReal.ofReal (g y ^ 2)
            ∂(volume.prod μY) ≤
        ∫⁻ x in P.spatial.ball z.2 r, ENNReal.ofReal (max (u (t₁, x) - k) 0 ^ 2) ∂μY +
          ENNReal.ofReal (γ * (r - ρ) ^ (-2 : ℝ)) *
            ∫⁻ y in Ioc t₁ t₂ ×ˢ P.spatial.ball z.2 r, ENNReal.ofReal (max (u y - k) 0 ^ 2)
              ∂(volume.prod μY)

variable {P} in
/-- `PDG⁺` on `Q_R(z)` gives the energy inequality on every `Q^θ_{R'}(z')` inside it. -/
theorem MemPDGPlus.energyPlusOn {γ θ : ℝ} {z z' : ℝ × Y} {R R' : ℝ} {u g : ℝ × Y → ℝ}
    (h : MemPDGPlus P γ z R u g) (hB : P.spatial.ball z'.2 R' ⊆ P.spatial.ball z.2 R)
    (ht : z.1 - R ^ 2 ≤ z'.1 - θ * R' ^ 2) (hz : z'.1 ≤ z.1) : EnergyPlusOn P γ θ z' R' u g :=
  fun r hr ρ hρ hρr k ↦
    ae_ae_Ioc_mono ht hz (h z'.2 r ((P.spatial.ball_mono _ hr).trans hB) ρ hρ hρr k)

/-- **The cylinder energy estimate** on `Q^θ`: for `0 < ρ < r ≤ R`, averaging the two-time energy
inequality over `t₁ ∈ (t − θr², t − θρ²]` bounds both `ess sup_{(t−θρ², t]} ∫_{B_ρ} (u−k)₊²` and
`∫∫_{Q^θ_ρ ∩ {u>k}} g²` by `((θ(r²−ρ²))⁻¹ + γ (r−ρ)^{−2}) ∫∫_{Q^θ_r} (u−k)₊²`. -/
theorem energy_thetaCyl {γ θ : ℝ} (hθ : 0 < θ) {z : ℝ × Y} {R : ℝ} {u g : ℝ × Y → ℝ}
    (hu : Measurable u) (h : EnergyPlusOn P γ θ z R u g) {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hrR : r ≤ R) (k : ℝ) :
    essSup (fun s ↦ ∫⁻ x in P.spatial.ball z.2 ρ, ENNReal.ofReal (max (u (s, x) - k) 0 ^ 2) ∂μY)
        (volume.restrict (Ioc (z.1 - θ * ρ ^ 2) z.1)) ≤
      (ENNReal.ofReal ((θ * (r ^ 2 - ρ ^ 2))⁻¹) + ENNReal.ofReal (γ * (r - ρ) ^ (-2 : ℝ))) *
        ∫⁻ y in thetaCyl P.spatial z θ r, ENNReal.ofReal (max (u y - k) 0 ^ 2) ∂(volume.prod μY) ∧
    ∫⁻ y in thetaCyl P.spatial z θ ρ ∩ {y | k < u y}, ENNReal.ofReal (g y ^ 2) ∂(volume.prod μY) ≤
      (ENNReal.ofReal ((θ * (r ^ 2 - ρ ^ 2))⁻¹) + ENNReal.ofReal (γ * (r - ρ) ^ (-2 : ℝ))) *
        ∫⁻ y in thetaCyl P.spatial z θ r,
        ENNReal.ofReal (max (u y - k) 0 ^ 2) ∂(volume.prod μY) := by
  set Yr := ∫⁻ y in thetaCyl P.spatial z θ r, ENNReal.ofReal (max (u y - k) 0 ^ 2)
    ∂(volume.prod μY)
  set A := ENNReal.ofReal ((θ * (r ^ 2 - ρ ^ 2))⁻¹)
  set Γ := ENNReal.ofReal (γ * (r - ρ) ^ (-2 : ℝ))
  set I := Ioc (z.1 - θ * r ^ 2) (z.1 - θ * ρ ^ 2)
  have hf : Measurable fun y : ℝ × Y ↦ ENNReal.ofReal (max (u y - k) 0 ^ 2) := by fun_prop
  have hpos : 0 < θ * (r ^ 2 - ρ ^ 2) := mul_pos hθ (by nlinarith)
  have hθρ : 0 ≤ θ * ρ ^ 2 := by positivity
  have hθrR : θ * r ^ 2 ≤ θ * R ^ 2 := by gcongr; linarith
  have hvolI : volume I = ENNReal.ofReal (θ * (r ^ 2 - ρ ^ 2)) := by
    rw [Real.volume_Ioc]; congr 1; ring
  -- a good initial time `t₁ ∈ I`, where the slice integral is at most its average
  obtain ⟨t₁, ht₁N, ht₁F⟩ := exists_notMem_null_le_laverage (by
    rw [Ne, Measure.restrict_eq_zero, hvolI, ENNReal.ofReal_eq_zero, not_le]; exact hpos)
    (hf.lintegral_prod_right' (ν := μY.restrict (P.spatial.ball z.2 r))).aemeasurable
    (ae_iff.1 ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc (by linarith) (by linarith))
      (h r hrR ρ hρ hρr k)).and (ae_restrict_mem measurableSet_Ioc)))
  obtain ⟨ht₁good, ht₁, ht₁'⟩ := not_not.1 ht₁N
  have hFt₁ : ∫⁻ x in P.spatial.ball z.2 r, ENNReal.ofReal (max (u (t₁, x) - k) 0 ^ 2) ∂μY ≤
      A * Yr := by
    refine ht₁F.trans ?_
    rw [laverage_eq, Measure.restrict_apply_univ, hvolI, ENNReal.div_eq_inv_mul,
      ← ENNReal.ofReal_inv_of_pos hpos, ← setLIntegral_Ioc_prod hf]
    gcongr
    exact lintegral_mono_set (prod_mono (Ioc_subset_Ioc_right (by linarith)) le_rfl)
  have key : ∀ᵐ t₂ ∂(volume.restrict (Ioc t₁ z.1)),
      ∫⁻ x in P.spatial.ball z.2 ρ, ENNReal.ofReal (max (u (t₂, x) - k) 0 ^ 2) ∂μY +
        ∫⁻ y in Ioc t₁ t₂ ×ˢ P.spatial.ball z.2 ρ ∩ {y | k < u y}, ENNReal.ofReal (g y ^ 2)
          ∂(volume.prod μY) ≤ (A + Γ) * Yr := by
    filter_upwards [ht₁good, ae_restrict_mem measurableSet_Ioc] with t₂ h2 ht₂
    rw [add_mul]
    refine h2.trans (add_le_add hFt₁ (mul_le_mul' le_rfl (lintegral_mono_set
      (prod_mono (Ioc_subset_Ioc ht₁.le ht₂.2) le_rfl))))
  refine ⟨essSup_le_of_ae_le _ ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left ht₁')
    key).mono fun _ h ↦ le_self_add.trans h), (lintegral_mono_set (inter_subset_inter_left _
      (prod_mono (Ioc_subset_Ioc_left ht₁') le_rfl))).trans ?_⟩
  exact setLIntegral_Ioc_prod_inter_le_of_ae (key.mono fun _ h ↦ le_add_self.trans h)

/-- The radius bookkeeping of the recurrence: with `r̄ = (ρ + r)/2` and `0 < θ ≤ 1`,
`2 r̄² ((θ(r² − r̄²))⁻¹ + γ (r − r̄)^{−2}) + r̄²/(r̄ − ρ)² ≤ (12 + 8γ)/θ · (R/(r − ρ))²`. -/
theorem recurrence_coeff_le {γ θ ρ r R : ℝ} (hγ : 0 ≤ γ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hρ : 0 < ρ)
    (hρr : ρ < r) (hrR : r ≤ R) :
    2 * ((ρ + r) / 2) ^ 2 * ((θ * (r ^ 2 - ((ρ + r) / 2) ^ 2))⁻¹ +
        γ * (r - (ρ + r) / 2) ^ (-2 : ℝ)) + ((ρ + r) / 2) ^ 2 / ((ρ + r) / 2 - ρ) ^ 2 ≤
      (12 + 8 * γ) / θ * (R / (r - ρ)) ^ 2 := by
  set δ := r - ρ with hδ
  have hδ0 : 0 < δ := sub_pos.2 hρr
  set q := 4 / δ ^ 2 with hq
  have hq0 : 0 < q := by positivity
  have e1 : r - (ρ + r) / 2 = δ / 2 := by ring
  have e2 : (ρ + r) / 2 - ρ = δ / 2 := by ring
  have h1 : (θ * (r ^ 2 - ((ρ + r) / 2) ^ 2))⁻¹ ≤ q / θ := by
    rw [mul_inv, inv_mul_eq_div]
    gcongr
    rw [hq, inv_eq_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith [mul_pos hρ hδ0]
  have h2 : (r - (ρ + r) / 2) ^ (-2 : ℝ) = q := by
    rw [e1, Real.rpow_neg (by positivity), Real.rpow_two, hq]; field_simp; ring
  have h3 : ((ρ + r) / 2) ^ 2 / ((ρ + r) / 2 - ρ) ^ 2 = ((ρ + r) / 2) ^ 2 * q := by
    rw [e2, hq]; field_simp; ring
  have h4 : ((ρ + r) / 2) ^ 2 ≤ R ^ 2 := by gcongr <;> linarith
  have h5 : (12 + 8 * γ) / θ * (R / δ) ^ 2 = (3 + 2 * γ) * R ^ 2 * (q / θ) := by
    rw [hq]; field_simp; ring
  have hqθ : q ≤ q / θ := le_div_self hq0.le hθ hθ1
  rw [h2, h3, h5]
  have : 0 ≤ ((ρ + r) / 2) ^ 2 := by positivity
  calc 2 * ((ρ + r) / 2) ^ 2 * ((θ * (r ^ 2 - ((ρ + r) / 2) ^ 2))⁻¹ + γ * q) +
        ((ρ + r) / 2) ^ 2 * q
      ≤ 2 * ((ρ + r) / 2) ^ 2 * (q / θ + γ * (q / θ)) + ((ρ + r) / 2) ^ 2 * (q / θ) := by gcongr
    _ = (3 + 2 * γ) * ((ρ + r) / 2) ^ 2 * (q / θ) := by ring
    _ ≤ (3 + 2 * γ) * R ^ 2 * (q / θ) := by gcongr

omit [SFinite μY] in
/-- **Density of superlevel sets** (Chebyshev): for `B ⊆ A ⊆ S` and levels `k < h`,
`|A ∩ {u > h}| / |A| ≤ ∫_S (u−k)₊² / ((h−k)² |B|)`. -/
theorem measure_superlevel_div_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → ℝ}
    (hu : Measurable u) {A B S : Set α} (hBA : B ⊆ A) (hAS : A ⊆ S) {k h : ℝ} (hkh : k < h) :
    μ (A ∩ {y | h < u y}) / μ A ≤
      (∫⁻ y in S, ENNReal.ofReal (max (u y - k) 0 ^ 2) ∂μ) *
        (ENNReal.ofReal ((h - k) ^ 2) * μ B)⁻¹ := by
  have hd : ENNReal.ofReal ((h - k) ^ 2) ≠ 0 := by simpa [sub_eq_zero] using hkh.ne'
  rw [ENNReal.mul_inv (.inl hd) (.inl ENNReal.ofReal_ne_top), ← mul_assoc, ← div_eq_mul_inv,
    ← div_eq_mul_inv]
  refine ENNReal.div_le_div ?_ (measure_mono hBA)
  rw [ENNReal.le_div_iff_mul_le (.inl hd) (.inl ENNReal.ofReal_ne_top), mul_comm]
  exact (mul_le_mul' le_rfl (measure_mono (inter_subset_inter_left _ hAS))).trans
    (ofReal_sq_mul_measure_le hu S hkh.le)

/-- **The De Giorgi recurrence** on `Q^θ`: for `R/2 ≤ ρ < r ≤ R` and levels `k < k'`, the parabolic
Sobolev inequality on `Q^θ_{r̄}`, `r̄ = (ρ + r)/2`, the energy estimate on `Q^θ_{r̄} ⊆ Q^θ_r` and
Chebyshev give `∫∫_{Q^θ_ρ} (u−k')₊² ≤ S(θ) (12 + 8γ)/θ (R/(r−ρ))² (Y/((k'−k)² |Q^θ_{R/2}|))^κ Y`
with `Y = ∫∫_{Q^θ_r} (u−k)₊²` and `κ = 2/(ν+2)`. -/
theorem recurrence_thetaCyl {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) {z : ℝ × Y} {R : ℝ}
    {u g : ℝ × Y → ℝ} (hadm : (u, g) ∈ P.adm z R) (h : EnergyPlusOn P γ θ z R u g)
    {ρ r k k' : ℝ} (hρ : R / 2 ≤ ρ) (hρr : ρ < r) (hrR : r ≤ R) (hk : k < k') :
    ∫⁻ y in thetaCyl P.spatial z θ ρ, ENNReal.ofReal (max (u y - k') 0 ^ 2) ∂(volume.prod μY) ≤
      ENNReal.ofReal (max (P.sobolevConst θ) 0 * ((12 + 8 * γ) / θ) * (R / (r - ρ)) ^ 2) *
        ((∫⁻ y in thetaCyl P.spatial z θ r, ENNReal.ofReal (max (u y - k) 0 ^ 2)
            ∂(volume.prod μY)) *
          (ENNReal.ofReal ((k' - k) ^ 2) * (volume.prod μY) (thetaCyl P.spatial z θ (R / 2)))⁻¹) ^
          (2 / (P.nu + 2)) *
        ∫⁻ y in thetaCyl P.spatial z θ r, ENNReal.ofReal (max (u y - k) 0 ^ 2)
          ∂(volume.prod μY) := by
  have hR : 0 < R := by linarith
  have hρ0 : 0 < ρ := by linarith
  set rb := (ρ + r) / 2 with hrb
  have hrbr : rb < r := by linarith
  have hrb0 : 0 < rb := by linarith
  have hu := P.measurable_fst z R (u, g) hadm
  have hmono : ∀ a b, 0 ≤ a → a ≤ b → thetaCyl P.spatial z θ a ⊆ thetaCyl P.spatial z θ b :=
    fun a b ↦ thetaCyl_mono P.spatial z hθ.le
  set Yk := ∫⁻ y in thetaCyl P.spatial z θ r, ENNReal.ofReal (max (u y - k) 0 ^ 2)
    ∂(volume.prod μY)
  set D := Yk * (ENNReal.ofReal ((k' - k) ^ 2) *
    (volume.prod μY) (thetaCyl P.spatial z θ (R / 2)))⁻¹
  have hS := P.sobolev z rb hrb0 θ hθ hθ1 (u, g) (P.adm_restrict z R z rb hrb0
    ((parabolicBallFamily P.spatial).ball_mono z (by linarith)) hadm) ρ hρ0 (by linarith) k'
  obtain ⟨hE1, hE2⟩ := energy_thetaCyl P hθ hu h hrb0 hrbr hrR k'
  have hlev : ∀ s, 0 ≤ s → s ≤ r → ∫⁻ y in thetaCyl P.spatial z θ s,
      ENNReal.ofReal (max (u y - k') 0 ^ 2) ∂(volume.prod μY) ≤ Yk := fun s h0 hs ↦
    lintegral_mono' (Measure.restrict_mono (hmono s r h0 hs) le_rfl) fun y ↦ by gcongr
  have hdens : (volume.prod μY) (thetaCyl P.spatial z θ rb ∩ {y | k' < u y}) /
      (volume.prod μY) (thetaCyl P.spatial z θ rb) ≤ D :=
    measure_superlevel_div_le hu (hmono _ _ (by linarith) (by linarith))
      (hmono _ _ hrb0.le hrbr.le) hk
  have hA0 : 0 ≤ (θ * (r ^ 2 - rb ^ 2))⁻¹ := inv_nonneg.2 (mul_nonneg hθ.le (by nlinarith))
  have hΓ0 : 0 ≤ γ * (r - rb) ^ (-2 : ℝ) :=
    mul_nonneg hγ (Real.rpow_nonneg (by linarith) _)
  have hdiv : (volume.prod μY) (Ioc (z.1 - θ * rb ^ 2) z.1 ×ˢ P.spatial.ball z.2 rb) /
      μY (P.spatial.ball z.2 rb) = ENNReal.ofReal (θ * rb ^ 2) := by
    rw [← thetaCyl, measure_thetaCyl, ENNReal.mul_div_cancel_right
      (P.spatial.measure_ball_pos _ _ hrb0).ne' (P.spatial.measure_ball_lt_top _ _).ne]
  rw [hdiv] at hS
  rw [← ENNReal.ofReal_add hA0 hΓ0] at hE1 hE2
  set Λ := (θ * (r ^ 2 - rb ^ 2))⁻¹ + γ * (r - rb) ^ (-2 : ℝ)
  have hΛ : 0 ≤ Λ := add_nonneg hA0 hΓ0
  have hr' := mul_le_mul' (le_refl (ENNReal.ofReal Λ)) (hlev r (by linarith) le_rfl)
  have hν : 0 ≤ 2 / (P.nu + 2) := div_nonneg zero_le_two (by linarith [P.one_le_nu])
  calc _ ≤ ENNReal.ofReal (max (P.sobolevConst θ) 0) * D ^ (2 / (P.nu + 2)) *
        (ENNReal.ofReal (rb ^ 2) * (ENNReal.ofReal Λ * Yk) +
          ENNReal.ofReal (rb ^ 2) * (ENNReal.ofReal Λ * Yk) +
          ENNReal.ofReal (rb ^ 2 / (rb - ρ) ^ 2) * Yk) := by
        refine hS.trans ?_
        gcongr
        exacts [le_max_left _ _, hdens, hE2.trans hr', mul_le_of_le_one_left (sq_nonneg _) hθ1,
          hE1.trans hr', hlev rb hrb0.le hrbr.le]
    _ = ENNReal.ofReal (max (P.sobolevConst θ) 0) * D ^ (2 / (P.nu + 2)) *
        (ENNReal.ofReal (2 * rb ^ 2 * Λ + rb ^ 2 / (rb - ρ) ^ 2) * Yk) := by
        rw [ENNReal.ofReal_add (p := 2 * _ * Λ) (by positivity) (by positivity),
          ENNReal.ofReal_mul (q := Λ) (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat]
        ring
    _ ≤ ENNReal.ofReal (max (P.sobolevConst θ) 0) * D ^ (2 / (P.nu + 2)) *
        (ENNReal.ofReal ((12 + 8 * γ) / θ * (R / (r - ρ)) ^ 2) * Yk) := by
        gcongr
        exact recurrence_coeff_le hγ hθ hθ1 hρ0 hρr hrR
    _ = _ := by
        rw [mul_assoc (max _ _), ENNReal.ofReal_mul (le_max_right _ _)]
        ac_rfl

omit [SFinite μY] in
/-- `Q^θ_R(z) ⊆ Q_R(z)` for `θ ≤ 1`, `R ≥ 0`. -/
theorem thetaCyl_subset_parabolicCyl (BY : BallFamily Y μY) (z : ℝ × Y) {θ R : ℝ}
    (hθ1 : θ ≤ 1) (hR : 0 ≤ R) : thetaCyl BY z θ R ⊆ parabolicCyl BY z R := by
  rw [parabolicCyl_of_pos BY z hR]
  exact prod_mono (Ioc_subset_Ioc_left (by nlinarith [sq_nonneg R])) le_rfl

/-- **The recurrence for averages**: if `b ≤ C_D m` and `X ≤ A (Y / (δ² m))^κ Y`, then
`X/b ≤ A C_D^κ δ^{−2κ} (Y/b)^{1+κ}`. -/
theorem normalized_recurrence {b m X Y : ℝ≥0∞} {A CD κ δ : ℝ} (hA : 0 ≤ A) (hCD : 0 < CD)
    (hκ : 0 < κ) (hδ : 0 < δ) (hb0 : b ≠ 0) (hbt : b ≠ ⊤) (hm : b ≤ ENNReal.ofReal CD * m)
    (h : X ≤ ENNReal.ofReal A * (Y * (ENNReal.ofReal (δ ^ 2) * m)⁻¹) ^ κ * Y) :
    b⁻¹ * X ≤ ENNReal.ofReal (A * CD ^ κ * δ ^ (-(2 * κ))) * (b⁻¹ * Y) ^ (1 + κ) := by
  have hm' : m⁻¹ ≤ ENNReal.ofReal CD * b⁻¹ := by
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl hb0) (.inl hbt), mul_comm,
      ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul hm
  have hY : Y * (ENNReal.ofReal (δ ^ 2) * m)⁻¹ ≤
      ENNReal.ofReal ((δ ^ 2)⁻¹ * CD) * (b⁻¹ * Y) := by
    rw [ENNReal.mul_inv (.inl (by simpa using hδ.ne')) (.inl ENNReal.ofReal_ne_top),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    exact (mul_le_mul' le_rfl (mul_le_mul' le_rfl hm')).trans_eq (by ring)
  have hc : ((δ ^ 2)⁻¹ * CD) ^ κ = CD ^ κ * δ ^ (-(2 * κ)) := by
    rw [Real.mul_rpow (by positivity) hCD.le, Real.inv_rpow (by positivity), Real.rpow_neg hδ.le,
      Real.rpow_mul hδ.le, Real.rpow_two, mul_comm]
  calc b⁻¹ * X ≤ b⁻¹ * (ENNReal.ofReal A *
        (ENNReal.ofReal ((δ ^ 2)⁻¹ * CD) * (b⁻¹ * Y)) ^ κ * Y) := by
        refine mul_le_mul' le_rfl (h.trans ?_)
        gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hκ.le, ENNReal.ofReal_rpow_of_nonneg (by positivity)
          hκ.le, hc, mul_assoc A, ENNReal.ofReal_mul hA, add_comm 1 κ,
          ENNReal.rpow_add_of_nonneg _ _ hκ.le zero_le_one, ENNReal.rpow_one]
        ring

/-- **Local boundedness on `Q^θ`** (De Giorgi's first lemma, parabolic): under the energy inequality
on `Q^θ_R(z)`, `u ≤ k + C(θ) (⨍_{Q^θ_R} (u−k)₊²)^{1/2}` a.e. in `Q^θ_{R/2}`. -/
theorem ae_le_add_of_energyPlusOn {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z R, 0 < R → ∀ u g, (u, g) ∈ P.adm z R → EnergyPlusOn P γ θ z R u g →
      ∀ k : ℝ, ∀ᵐ y ∂((volume.prod μY).restrict (thetaCyl P.spatial z θ (R / 2))),
        u y ≤ k + C * ((⨍⁻ y' in thetaCyl P.spatial z θ R,
          ENNReal.ofReal (max (u y' - k) 0 ^ 2) ∂(volume.prod μY)) ^ (1 / 2 : ℝ)).toReal := by
  set κ := 2 / (P.nu + 2)
  have hκ : 0 < κ := div_pos two_pos (by linarith [P.one_le_nu])
  set CD := 4 * max P.spatial.doublingConst 1
  have hCD : 0 < CD := by positivity
  set A := (max (P.sobolevConst θ) 0 + 1) * ((12 + 8 * γ) / θ)
  obtain ⟨C, hC, hlr⟩ := exists_ae_le_of_level_radius (C := A * CD ^ κ) (γ := 2) (β := 2 * κ)
    (ε := κ) (p := 2) (q := 1) (by positivity) zero_le_two (by positivity) hκ two_pos one_pos
  refine ⟨C, hC, fun z R hR u g hadm h k ↦ ?_⟩
  have hu := P.measurable_fst z R (u, g) hadm
  have hb0 := (measure_thetaCyl_pos P.spatial z hθ hR).ne'
  have hbt := (measure_thetaCyl_lt_top P.spatial z θ R).ne
  set b := (volume.prod μY) (thetaCyl P.spatial z θ R) with hb
  have hm : b ≤ ENNReal.ofReal CD * (volume.prod μY) (thetaCyl P.spatial z θ (R / 2)) := by
    rw [hb, measure_thetaCyl, measure_thetaCyl, show θ * R ^ 2 = 4 * (θ * (R / 2) ^ 2) by ring,
      ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_mul zero_le_four]
    exact (mul_le_mul' le_rfl (P.spatial.measure_ball_le_of_half_le z.2 hR le_rfl)).trans_eq
      (by ring)
  refine (ae_le_const_iff_forall_gt_measure_zero _ _).2 fun c hc ↦ ?_
  obtain ⟨d, hd, hdc⟩ := exists_between (lt_sub_iff_add_lt'.2 hc)
  have key := hlr (μ := b⁻¹ • volume.prod μY) (u := u) (Q := fun s ↦ thetaCyl P.spatial z θ (s * R))
    (k₀ := k) (d := d) (fun s hs s' _ h ↦ thetaCyl_mono P.spatial z hθ.le
      (mul_nonneg (by linarith [hs.1]) hR.le) (by gcongr)) hu.aemeasurable
    (lt_of_le_of_lt (by positivity) hd) ?_ ?_ ?_
  · rw [Measure.restrict_smul, Measure.ae_ennreal_smul_measure_eq (by simpa using hbt),
      one_div_mul_eq_div] at key
    exact measure_mono_null (fun y (hy : c ≤ u y) ↦ not_le.2 (by linarith)) (ae_iff.1 key)
  · rw [Measure.restrict_smul, lintegral_smul_measure, one_mul, smul_eq_mul]
    simp only [Real.rpow_two]
    refine ENNReal.mul_ne_top (by simpa using hb0) (setLIntegral_max_sub_sq_lt_top hu hbt.lt_top
      ((lintegral_mono_set (thetaCyl_subset_parabolicCyl P.spatial z hθ1 hR.le)).trans_lt
        (P.lintegral_lt_top z R _ hadm)) k).ne
  · intro k₁ k₂ s s' _ hk _ hs hss' hs'
    have hrec := recurrence_thetaCyl P hγ hθ hθ1 hadm h (ρ := s * R) (r := s' * R) (by nlinarith)
      (by nlinarith) (by nlinarith) hk
    have hss : 0 < s' - s := sub_pos.2 hss'
    have hq : max (P.sobolevConst θ) 0 * ((12 + 8 * γ) / θ) * (R / (s' * R - s * R)) ^ 2 ≤
        A * (s' - s) ^ (-2 : ℝ) := by
      rw [← sub_mul, div_mul_cancel_right₀ hR.ne', inv_pow, Real.rpow_neg hss.le, Real.rpow_two]
      gcongr
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    simp only [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, Real.rpow_two,
      ENNReal.rpow_one]
    rw [mul_right_comm A]
    exact normalized_recurrence (by positivity) hCD hκ (sub_pos.2 hk) hb0 hbt hm
      (hrec.trans (by gcongr))
  · refine hd.le.trans' (le_of_eq ?_)
    simp only [Real.rpow_two, one_mul, ENNReal.rpow_one]
    rw [setLAverage_eq, ENNReal.toReal_rpow, Measure.restrict_smul, lintegral_smul_measure,
      smul_eq_mul, ENNReal.div_eq_inv_mul, div_mul_cancel_right₀ hκ.ne', one_div]

/-- **Local boundedness** for `PDG⁺`: `u ≤ k + C (⨍_{Q_R} (u−k)₊²)^{1/2}` a.e. in `Q_{R/2}`. -/
theorem ae_le_add_of_memPDGPlus {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z R, 0 < R → ∀ u g, (u, g) ∈ P.adm z R → MemPDGPlus P γ z R u g →
      ∀ k : ℝ, ∀ᵐ y ∂((volume.prod μY).restrict (parabolicCyl P.spatial z (R / 2))),
        u y ≤ k + C * ((⨍⁻ y' in parabolicCyl P.spatial z R,
          ENNReal.ofReal (max (u y' - k) 0 ^ 2) ∂(volume.prod μY)) ^ (1 / 2 : ℝ)).toReal := by
  obtain ⟨C, hC, hb⟩ := ae_le_add_of_energyPlusOn P hγ one_pos le_rfl
  refine ⟨C, hC, fun z R hR u g hadm h k ↦ ?_⟩
  have := hb z R hR u g hadm (h.energyPlusOn le_rfl (by rw [one_mul]) le_rfl) k
  rw [← thetaCyl_one _ _ (by linarith : 0 < R / 2), ← thetaCyl_one _ _ hR]
  exact this

end EllipticRegularity
