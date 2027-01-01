import PDEResLib.EllipticRegularity.Parabolic.Energy.Setting
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Iteration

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
  `Y(k, ρ) = ∫∫_{Q_{Rρ}} (u−k)₊² / |Q_{R/2}|`, and the level–radius lemma
  `exists_eq_zero_of_level_radius` concludes.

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
  set E : ℕ → Set (ℝ × Y) := fun n ↦ Ioc a (T - 1 / (n + 1)) ×ˢ B ∩ S
  have hE : Monotone E := fun m n hmn ↦ inter_subset_inter_left _ (prod_mono
    (Ioc_subset_Ioc_right (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)) _)) le_rfl)
  have hsub : Ioc a T ×ˢ B ∩ S ⊆ (⋃ n, E n) ∪ ({T} ×ˢ univ) := by
    rintro ⟨s, x⟩ ⟨⟨⟨hs, hs'⟩, hx⟩, hS⟩
    rcases hs'.lt_or_eq with hlt | rfl
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      exact Or.inl (mem_iUnion.2 ⟨n, ⟨⟨hs, by linarith⟩, hx⟩, hS⟩)
    · exact Or.inr ⟨rfl, mem_univ _⟩
  have hnull : (volume.prod μY) ({T} ×ˢ (univ : Set Y)) = 0 := by
    rw [Measure.prod_prod, Real.volume_singleton, zero_mul]
  calc ∫⁻ y in Ioc a T ×ˢ B ∩ S, f y ∂(volume.prod μY)
      ≤ ∫⁻ y in (⋃ n, E n) ∪ ({T} ×ˢ univ), f y ∂(volume.prod μY) := lintegral_mono_set hsub
    _ ≤ ∫⁻ y in ⋃ n, E n, f y ∂(volume.prod μY) + ∫⁻ y in {T} ×ˢ univ, f y ∂(volume.prod μY) :=
        lintegral_union_le _ _ _
    _ = ⨆ n, ∫⁻ y in E n, f y ∂(volume.prod μY) := by
        rw [setLIntegral_measure_zero _ _ hnull, add_zero,
          setLIntegral_iUnion_of_directed _ hE.directed_le]
    _ ≤ c := by
        refine iSup_le fun n ↦ ?_
        set a' := max a (T - 1 / (n + 1))
        have ha' : a' < T := max_lt haT (by linarith [show (0 : ℝ) < 1 / (n + 1) by positivity])
        have hne : (ae (volume.restrict (Ioc a' T))).NeBot :=
          ae_restrict_neBot.2 (by simp [Real.volume_Ioc, ha'])
        obtain ⟨t, ht, hct⟩ :=
          ((ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a') (b := T))).and
          (ae_restrict_of_ae_restrict_of_subset
            (Ioc_subset_Ioc_left (le_max_left a (T - 1 / (n + 1)))) h)).exists
        refine le_trans (lintegral_mono_set (inter_subset_inter_left _ (prod_mono
          (Ioc_subset_Ioc_right ?_) le_rfl))) hct
        exact (le_max_right _ _).trans ht.1.le

/-- **Chebyshev** for the truncation: `(h−k)² |S ∩ {u > h}| ≤ ∫_S (u−k)₊²`. -/
theorem ofReal_sq_mul_measure_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → ℝ}
    (hu : Measurable u) (S : Set α) {k h : ℝ} (hkh : k ≤ h) :
    ENNReal.ofReal ((h - k) ^ 2) * μ (S ∩ {y | h < u y}) ≤
      ∫⁻ y in S, ENNReal.ofReal (max (u y - k) 0 ^ 2) ∂μ := by
  calc ENNReal.ofReal ((h - k) ^ 2) * μ (S ∩ {y | h < u y})
      = ∫⁻ _ in S ∩ {y | h < u y}, ENNReal.ofReal ((h - k) ^ 2) ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in S ∩ {y | h < u y}, ENNReal.ofReal (max (u y - k) 0 ^ 2) ∂μ := by
        refine setLIntegral_mono (by fun_prop) fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
        have : h - k ≤ max (u y - k) 0 := le_max_of_le_left (by linarith [hy.2.out])
        gcongr
    _ ≤ _ := lintegral_mono_set inter_subset_left

/-- `∫_S (u−k)₊² < ∞` when `∫_S u² < ∞` and `|S| < ∞`. -/
theorem setLIntegral_max_sub_sq_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℝ} (hu : Measurable u) {S : Set α} (hS : μ S < ⊤)
    (h : ∫⁻ y in S, ENNReal.ofReal (u y ^ 2) ∂μ < ⊤) (k : ℝ) :
    ∫⁻ y in S, ENNReal.ofReal (max (u y - k) 0 ^ 2) ∂μ < ⊤ := by
  calc ∫⁻ y in S, ENNReal.ofReal (max (u y - k) 0 ^ 2) ∂μ
      ≤ ∫⁻ y in S, (2 * ENNReal.ofReal (u y ^ 2) + ENNReal.ofReal (2 * k ^ 2)) ∂μ := by
        refine lintegral_mono fun y ↦ ?_
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases le_total (u y - k) 0 with hneg | hpos
        · rw [max_eq_right hneg]; nlinarith [sq_nonneg (u y), sq_nonneg k]
        · rw [max_eq_left hpos]; nlinarith [sq_nonneg (u y + k)]
    _ = 2 * ∫⁻ y in S, ENNReal.ofReal (u y ^ 2) ∂μ + ENNReal.ofReal (2 * k ^ 2) * μ S := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          setLIntegral_const]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) h,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS⟩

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
  have hr : 0 < r := hρ.trans hρr
  set Yr := ∫⁻ y in thetaCyl P.spatial z θ r, ENNReal.ofReal (max (u y - k) 0 ^ 2)
    ∂(volume.prod μY) with hYr
  set A := ENNReal.ofReal ((θ * (r ^ 2 - ρ ^ 2))⁻¹)
  set Γ := ENNReal.ofReal (γ * (r - ρ) ^ (-2 : ℝ))
  set F : ℝ → ℝ≥0∞ := fun s ↦
    ∫⁻ x in P.spatial.ball z.2 r, ENNReal.ofReal (max (u (s, x) - k) 0 ^ 2) ∂μY
  set I := Ioc (z.1 - θ * r ^ 2) (z.1 - θ * ρ ^ 2)
  have hf : Measurable fun y : ℝ × Y ↦ ENNReal.ofReal (max (u y - k) 0 ^ 2) := by fun_prop
  have hF : Measurable F := hf.lintegral_prod_right'
  have hpos : 0 < θ * (r ^ 2 - ρ ^ 2) := mul_pos hθ (by nlinarith)
  have hθρ : 0 ≤ θ * ρ ^ 2 := by positivity
  have hθrR : θ * r ^ 2 ≤ θ * R ^ 2 := by gcongr
  have hvolI : volume I = ENNReal.ofReal (θ * (r ^ 2 - ρ ^ 2)) := by
    rw [Real.volume_Ioc]; congr 1; ring
  have hIF : ∫⁻ s in I, F s ≤ Yr := by
    rw [← setLIntegral_Ioc_prod hf, hYr, thetaCyl]
    exact lintegral_mono_set (prod_mono (Ioc_subset_Ioc_right (by linarith)) le_rfl)
  have hgood := ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc (by linarith : z.1 - θ * R ^ 2 ≤ z.1 - θ * r ^ 2)
      (by linarith : z.1 - θ * ρ ^ 2 ≤ z.1)) (h r hrR ρ hρ hρr k)
  have hN : volume.restrict I ({t | ¬ _} ∪ Iᶜ) = 0 :=
    measure_union_null (ae_iff.1 hgood) (by
      rw [Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self, measure_empty])
  obtain ⟨t₁, ht₁N, ht₁F⟩ := exists_notMem_null_le_laverage (by
    rw [Ne, Measure.restrict_eq_zero, hvolI, ENNReal.ofReal_eq_zero, not_le]; exact hpos)
    hF.aemeasurable hN
  simp only [mem_union, mem_ofPred_eq, mem_compl_iff, not_or, not_not] at ht₁N
  obtain ⟨ht₁good, ht₁I⟩ := ht₁N
  have ht₁I' : z.1 - θ * r ^ 2 < t₁ ∧ t₁ ≤ z.1 - θ * ρ ^ 2 := ht₁I
  have hFt₁ : F t₁ ≤ A * Yr := by
    refine ht₁F.trans ?_
    rw [laverage_eq, Measure.restrict_apply_univ, hvolI, div_eq_mul_inv,
      ← ENNReal.ofReal_inv_of_pos hpos, mul_comm]
    gcongr
  have key : ∀ᵐ t₂ ∂(volume.restrict (Ioc t₁ z.1)),
      ∫⁻ x in P.spatial.ball z.2 ρ, ENNReal.ofReal (max (u (t₂, x) - k) 0 ^ 2) ∂μY +
        ∫⁻ y in Ioc t₁ t₂ ×ˢ P.spatial.ball z.2 ρ ∩ {y | k < u y}, ENNReal.ofReal (g y ^ 2)
          ∂(volume.prod μY) ≤ (A + Γ) * Yr := by
    filter_upwards [ht₁good, ae_restrict_mem measurableSet_Ioc] with t₂ h2 ht₂
    refine h2.trans ?_
    rw [add_mul]
    gcongr
    rw [hYr, thetaCyl]
    exact lintegral_mono_set (prod_mono (Ioc_subset_Ioc ht₁I'.1.le ht₂.2) le_rfl)
  refine ⟨essSup_le_of_ae_le _ ?_, ?_⟩
  · exact (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left (by linarith [ht₁I'.2]))
      key).mono fun _ h ↦ le_self_add.trans h
  · rw [thetaCyl]
    refine (lintegral_mono_set (inter_subset_inter_left _ (prod_mono
      (Ioc_subset_Ioc_left (by linarith [ht₁I'.2])) le_rfl))).trans ?_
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
  have hρrb : ρ < rb := by linarith
  have hrbr : rb < r := by linarith
  have hrb0 : 0 < rb := by linarith
  have hu := P.measurable_fst z R (u, g) hadm
  have hmono : ∀ a b, 0 ≤ a → a ≤ b → thetaCyl P.spatial z θ a ⊆ thetaCyl P.spatial z θ b :=
    fun a b ha hab ↦ thetaCyl_mono P.spatial z hθ.le ha hab
  set Yk := ∫⁻ y in thetaCyl P.spatial z θ r, ENNReal.ofReal (max (u y - k) 0 ^ 2)
    ∂(volume.prod μY) with hYk
  set m := (volume.prod μY) (thetaCyl P.spatial z θ (R / 2))
  set κ := 2 / (P.nu + 2)
  have hκ : 0 ≤ κ := div_nonneg zero_le_two (by linarith [P.one_le_nu])
  have hadm' : (u, g) ∈ P.adm z rb :=
    P.adm_restrict z R z rb hrb0 ((parabolicBallFamily P.spatial).ball_mono z (by linarith)) hadm
  have hS := P.sobolev z rb hrb0 θ hθ hθ1 (u, g) hadm' ρ hρ0 hρrb k'
  obtain ⟨hE1, hE2⟩ := energy_thetaCyl P hθ hu h hrb0 hrbr hrR k'
  have hlev : ∀ S : Set (ℝ × Y), ∫⁻ y in S,
    ENNReal.ofReal (max (u y - k') 0 ^ 2) ∂(volume.prod μY) ≤
      ∫⁻ y in S, ENNReal.ofReal (max (u y - k) 0 ^ 2) ∂(volume.prod μY) := fun S ↦
    lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (by gcongr)
  have hYrb := (lintegral_mono_set (μ := volume.prod μY) (hmono _ _ hrb0.le hrbr.le)).trans
    (hlev _)
  have hd : ENNReal.ofReal ((k' - k) ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; nlinarith
  have hdens : (volume.prod μY) (Ioc (z.1 - θ * rb ^ 2) z.1 ×ˢ P.spatial.ball z.2 rb ∩
        {y | k' < u y}) / (volume.prod μY) (Ioc (z.1 - θ * rb ^ 2) z.1 ×ˢ P.spatial.ball z.2 rb) ≤
      Yk * (ENNReal.ofReal ((k' - k) ^ 2) * m)⁻¹ := by
    have hcheb := ofReal_sq_mul_measure_le (μ := volume.prod μY) hu (thetaCyl P.spatial z θ r)
      hk.le
    have h2 : (volume.prod μY) (thetaCyl P.spatial z θ r ∩ {y | k' < u y}) ≤
        Yk * (ENNReal.ofReal ((k' - k) ^ 2))⁻¹ := by
      rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hd) (Or.inl ENNReal.ofReal_ne_top),
        mul_comm]
      exact hcheb
    rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hd) (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc]
    gcongr
    · exact (measure_mono (inter_subset_inter_left _ (hmono _ _ hrb0.le hrbr.le))).trans h2
    · exact measure_mono (hmono _ _ (by linarith) (by linarith))
  have hfac : (volume.prod μY) (Ioc (z.1 - θ * rb ^ 2) z.1 ×ˢ P.spatial.ball z.2 rb) /
      μY (P.spatial.ball z.2 rb) = ENNReal.ofReal (θ * rb ^ 2) := by
    rw [← thetaCyl, measure_thetaCyl, ENNReal.mul_div_cancel_right
      (P.spatial.measure_ball_pos _ _ hrb0).ne' (P.spatial.measure_ball_lt_top _ _).ne]
  set A := ENNReal.ofReal ((θ * (r ^ 2 - rb ^ 2))⁻¹)
  set Γ := ENNReal.ofReal (γ * (r - rb) ^ (-2 : ℝ))
  have hA0 : 0 ≤ (θ * (r ^ 2 - rb ^ 2))⁻¹ := inv_nonneg.2 (mul_nonneg hθ.le (by nlinarith))
  have hAΓ : A + Γ = ENNReal.ofReal ((θ * (r ^ 2 - rb ^ 2))⁻¹ + γ * (r - rb) ^ (-2 : ℝ)) :=
    (ENNReal.ofReal_add hA0 (by positivity)).symm
  have hE : (A + Γ) * ∫⁻ y in thetaCyl P.spatial z θ r, ENNReal.ofReal (max (u y - k') 0 ^ 2)
      ∂(volume.prod μY) ≤ (A + Γ) * Yk := by gcongr; exact hlev _
  have hθrb : ENNReal.ofReal (θ * rb ^ 2) ≤ ENNReal.ofReal (rb ^ 2) :=
    ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg rb])
  have hbr : ENNReal.ofReal (rb ^ 2) *
        ∫⁻ y in Ioc (z.1 - θ * rb ^ 2) z.1 ×ˢ P.spatial.ball z.2 rb ∩ {y | k' < u y},
          ENNReal.ofReal (g y ^ 2) ∂(volume.prod μY) +
      (volume.prod μY) (Ioc (z.1 - θ * rb ^ 2) z.1 ×ˢ P.spatial.ball z.2 rb) /
          μY (P.spatial.ball z.2 rb) *
        essSup (fun s ↦ ∫⁻ x in P.spatial.ball z.2 rb,
          ENNReal.ofReal (max (u (s, x) - k') 0 ^ 2) ∂μY)
          (volume.restrict (Ioc (z.1 - θ * rb ^ 2) z.1)) +
      ENNReal.ofReal (rb ^ 2 / (rb - ρ) ^ 2) *
        ∫⁻ y in Ioc (z.1 - θ * rb ^ 2) z.1 ×ˢ P.spatial.ball z.2 rb,
          ENNReal.ofReal (max (u y - k') 0 ^ 2) ∂(volume.prod μY) ≤
      ENNReal.ofReal ((12 + 8 * γ) / θ * (R / (r - ρ)) ^ 2) * Yk := by
    rw [hfac]
    calc _ ≤ ENNReal.ofReal (rb ^ 2) * ((A + Γ) * Yk) + ENNReal.ofReal (rb ^ 2) * ((A + Γ) * Yk) +
          ENNReal.ofReal (rb ^ 2 / (rb - ρ) ^ 2) * Yk := by
          gcongr
          exacts [hE2.trans hE, hE1.trans hE, hYrb]
      _ = ENNReal.ofReal (2 * rb ^ 2 * ((θ * (r ^ 2 - rb ^ 2))⁻¹ + γ * (r - rb) ^ (-2 : ℝ)) +
            rb ^ 2 / (rb - ρ) ^ 2) * Yk := by
          rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (add_nonneg hA0
              (by positivity))) (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ← hAΓ]
          rw [ENNReal.ofReal_ofNat]
          ring
      _ ≤ _ := by
          gcongr
          exact recurrence_coeff_le hγ hθ hθ1 hρ0 hρr hrR
  calc _ ≤ _ := hS
    _ ≤ ENNReal.ofReal (max (P.sobolevConst θ) 0) *
          (Yk * (ENNReal.ofReal ((k' - k) ^ 2) * m)⁻¹) ^ κ *
        (ENNReal.ofReal ((12 + 8 * γ) / θ * (R / (r - ρ)) ^ 2) * Yk) := by
      gcongr
      exact le_max_left _ _
    _ = _ := by
      rw [ENNReal.ofReal_mul (p := max (P.sobolevConst θ) 0 * ((12 + 8 * γ) / θ)) (by positivity),
        ENNReal.ofReal_mul (le_max_right _ _), ENNReal.ofReal_mul (by positivity)]
      ring

omit [SFinite μY] in
/-- `Q^θ_R(z) ⊆ Q_R(z)` for `θ ≤ 1`, `R ≥ 0`. -/
theorem thetaCyl_subset_parabolicCyl (BY : BallFamily Y μY) (z : ℝ × Y) {θ R : ℝ}
    (hθ1 : θ ≤ 1) (hR : 0 ≤ R) : thetaCyl BY z θ R ⊆ parabolicCyl BY z R := by
  rw [parabolicCyl_of_pos BY z hR]
  exact prod_mono (Ioc_subset_Ioc_left (by nlinarith [sq_nonneg R])) le_rfl

/-- **Local boundedness on `Q^θ`** (De Giorgi's first lemma, parabolic): under the energy inequality
on `Q^θ_R(z)`, `u ≤ k + C(θ) (⨍_{Q^θ_R} (u−k)₊²)^{1/2}` a.e. in `Q^θ_{R/2}`. -/
theorem ae_le_add_of_energyPlusOn {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z R, 0 < R → ∀ u g, (u, g) ∈ P.adm z R → EnergyPlusOn P γ θ z R u g →
      ∀ k : ℝ, ∀ᵐ y ∂((volume.prod μY).restrict (thetaCyl P.spatial z θ (R / 2))),
        u y ≤ k + C * ((⨍⁻ y' in thetaCyl P.spatial z θ R,
          ENNReal.ofReal (max (u y' - k) 0 ^ 2) ∂(volume.prod μY)) ^ (1 / 2 : ℝ)).toReal := by
  set κ := 2 / (P.nu + 2) with hκdef
  have hκ : 0 < κ := div_pos two_pos (by linarith [P.one_le_nu])
  set Crec := (max (P.sobolevConst θ) 0 + 1) * ((12 + 8 * γ) / θ)
  have hCrec : 0 < Crec := by positivity
  obtain ⟨C', hC', hlr⟩ := exists_eq_zero_of_level_radius (C := Crec) (γ := 2) (β := 2 * κ)
    (ε := κ) hCrec zero_le_two (by positivity) hκ
  set CD := max P.spatial.doublingConst 1
  have hCD : 0 < CD := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨C' * (4 * CD) ^ (1 / 2 : ℝ), by positivity, ?_⟩
  intro z R hR u g hadm h k
  have hu := P.measurable_fst z R (u, g) hadm
  set Yf : ℝ → ℝ → ℝ≥0∞ := fun k' ρ ↦ ∫⁻ y in thetaCyl P.spatial z θ ρ,
    ENNReal.ofReal (max (u y - k') 0 ^ 2) ∂(volume.prod μY) with hYf
  have hmono : ∀ a b, 0 ≤ a → a ≤ b → thetaCyl P.spatial z θ a ⊆ thetaCyl P.spatial z θ b :=
    fun a b ha hab ↦ thetaCyl_mono P.spatial z hθ.le ha hab
  have hfinR : ∀ k', Yf k' R ≠ ⊤ := fun k' ↦
    ((lintegral_mono_set (thetaCyl_subset_parabolicCyl P.spatial z hθ1 hR.le)).trans_lt
      (setLIntegral_max_sub_sq_lt_top hu
      ((parabolicBallFamily P.spatial).measure_ball_lt_top z R)
      (P.lintegral_lt_top z R _ hadm) k')).ne
  have hfin : ∀ k' ρ, 0 ≤ ρ → ρ ≤ R → Yf k' ρ ≠ ⊤ := fun k' ρ h0 hρ ↦
    ne_top_of_le_ne_top (hfinR k') (lintegral_mono_set (hmono _ _ h0 hρ))
  set m := (volume.prod μY) (thetaCyl P.spatial z θ (R / 2)) with hm
  have hm0 : 0 < m := measure_thetaCyl_pos P.spatial z hθ (by linarith)
  have hmtop : m ≠ ⊤ := (measure_thetaCyl_lt_top P.spatial z θ _).ne
  set M := m.toReal
  have hM : 0 < M := ENNReal.toReal_pos hm0.ne' hmtop
  set rad : ℝ → ℝ := fun ρ' ↦ R * min (max ρ' 0) 1 with hrad
  have hrad0 : ∀ ρ', 0 ≤ rad ρ' := fun ρ' ↦ by
    simp only [hrad]; exact mul_nonneg hR.le (le_min (le_max_right _ _) zero_le_one)
  have hradR : ∀ ρ', rad ρ' ≤ R := fun ρ' ↦ by
    simp only [hrad]; nlinarith [min_le_right (max ρ' 0) 1]
  set U : ℝ → ℝ → ℝ := fun k' ρ' ↦ (Yf k' (rad ρ')).toReal / M with hU
  have key := hlr U k 1 one_pos (fun _ _ ↦ by positivity)
    (fun ρ' k₁ k₂ hk ↦ div_le_div_of_nonneg_right (ENNReal.toReal_mono
      (hfin _ _ (hrad0 _) (hradR _))
      (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (by gcongr))) hM.le)
    (fun k' ρ₁ ρ₂ hρ ↦ div_le_div_of_nonneg_right (ENNReal.toReal_mono
      (hfin _ _ (hrad0 _) (hradR _))
      (lintegral_mono_set (hmono _ _ (hrad0 _) (by simp only [hrad]; gcongr)))) hM.le) ?_
  · rw [Real.one_rpow, mul_one, show κ / (2 * κ) = 1 / 2 by field_simp] at key
    set L := k + C' * U k 1 ^ (1 / 2 : ℝ)
    have hrad1 : rad 1 = R := by simp [hrad]
    have hrad2 : rad (1 / 2) = R / 2 := by
      simp only [hrad]; rw [max_eq_left (by norm_num), min_eq_left (by norm_num)]; ring
    have hYL : Yf L (R / 2) = 0 := by
      have := key
      simp only [hU, div_eq_zero_iff, hM.ne', or_false, hrad2] at this
      exact (ENNReal.toReal_eq_zero_iff _).1 this |>.resolve_right
        (hfin _ _ (by linarith) (by linarith))
    have hae := (lintegral_eq_zero_iff (by fun_prop)).1 hYL
    set A := ⨍⁻ y' in thetaCyl P.spatial z θ R, ENNReal.ofReal (max (u y' - k) 0 ^ 2)
      ∂(volume.prod μY) with hA
    have hQ0 := measure_thetaCyl_pos P.spatial z hθ hR
    have hQtop := (measure_thetaCyl_lt_top P.spatial z θ R).ne
    have hQM : ((volume.prod μY) (thetaCyl P.spatial z θ R)).toReal ≤ 4 * CD * M := by
      have hd := P.spatial.measure_ball_two_mul_le z.2 (R / 2) (by linarith)
      rw [show 2 * (R / 2) = R by ring] at hd
      have hd' : (volume.prod μY) (thetaCyl P.spatial z θ R) ≤ ENNReal.ofReal (4 * CD) * m := by
        rw [hm, measure_thetaCyl, measure_thetaCyl]
        calc ENNReal.ofReal (θ * R ^ 2) * μY (P.spatial.ball z.2 R)
            ≤ ENNReal.ofReal (θ * R ^ 2) *
            (ENNReal.ofReal CD * μY (P.spatial.ball z.2 (R / 2))) := by
              gcongr; exact hd.trans (by gcongr; exact le_max_left _ _)
          _ = ENNReal.ofReal (4 * CD) * (ENNReal.ofReal (θ * (R / 2) ^ 2) *
                μY (P.spatial.ball z.2 (R / 2))) := by
              rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2; ring
      calc _ ≤ (ENNReal.ofReal (4 * CD) * m).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmtop) hd'
        _ = 4 * CD * M := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hUA : U k 1 ≤ 4 * CD * A.toReal := by
      have hQ0' := ENNReal.toReal_pos hQ0.ne' hQtop
      simp only [hU, hrad1]
      rw [hA, setLAverage_eq, ENNReal.toReal_div, div_le_iff₀ hM]
      calc (Yf k R).toReal = (Yf k R).toReal /
        ((volume.prod μY) (thetaCyl P.spatial z θ R)).toReal *
            ((volume.prod μY) (thetaCyl P.spatial z θ R)).toReal := by field_simp
        _ ≤ (Yf k R).toReal / ((volume.prod μY) (thetaCyl P.spatial z θ R)).toReal *
            (4 * CD * M) := by gcongr
        _ = _ := by ring
    have hL : L ≤ k + C' * (4 * CD) ^ (1 / 2 : ℝ) * (A ^ (1 / 2 : ℝ)).toReal := by
      rw [← ENNReal.toReal_rpow, mul_assoc, ← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * CD)
        ENNReal.toReal_nonneg]
      have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (div_nonneg ENNReal.toReal_nonneg hM.le) hUA (by norm_num : (0 : ℝ) ≤ 1 / 2)) hC'.le
      simp only [L]
      linarith
    filter_upwards [hae] with y hy
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hy
    have : max (u y - L) 0 ≤ 0 := by nlinarith [le_max_right (u y - L) 0]
    linarith [le_max_left (u y - L) 0]
  · intro k₁ k₂ ρ' r' hk h1 h2 h3
    have hρ'r : rad ρ' = R * ρ' := by
      simp only [hrad]; rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    have hr'r : rad r' = R * r' := by
      simp only [hrad]; rw [max_eq_left (by linarith), min_eq_left h3]
    simp only [hU, hρ'r, hr'r]
    have E : Yf k₂ (R * ρ') ≤ ENNReal.ofReal (max (P.sobolevConst θ) 0 * ((12 + 8 * γ) / θ) *
        (R / (R * r' - R * ρ')) ^ 2) * (Yf k₁ (R * r') *
          (ENNReal.ofReal ((k₂ - k₁) ^ 2) * m)⁻¹) ^ κ * Yf k₁ (R * r') :=
      recurrence_thetaCyl P hγ hθ hθ1 hadm h (ρ := R * ρ') (r := R * r') (by nlinarith)
        (by nlinarith) (by nlinarith) hk
    set a := (Yf k₁ (R * r')).toReal
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    set d := (k₂ - k₁) ^ 2
    have hd : 0 < d := by positivity
    have hYa : Yf k₁ (R * r') = ENNReal.ofReal a :=
      (ENNReal.ofReal_toReal (hfin _ _ (by nlinarith) (by nlinarith))).symm
    have hmM : m = ENNReal.ofReal M := (ENNReal.ofReal_toReal hmtop).symm
    rw [hYa, hmM] at E
    rw [← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul ha, ← div_eq_mul_inv, ENNReal.ofReal_rpow_of_nonneg (by positivity)
      hκ.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at E
    have E' := ENNReal.toReal_le_of_le_ofReal (by positivity) E
    have e1 : (R / (R * r' - R * ρ')) ^ 2 = (r' - ρ') ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_two, ← mul_sub, div_mul_eq_div_div,
        div_self hR.ne', div_pow, one_pow, one_div]
    have e2 : (a / (d * M)) ^ κ = (k₂ - k₁) ^ (-(2 * κ)) * (a / M) ^ κ := by
      rw [mul_comm d, ← div_div, Real.div_rpow (by positivity) hd.le, Real.rpow_neg (by linarith),
        Real.rpow_mul (by linarith), Real.rpow_two, div_eq_inv_mul]
    have e3 : (a / M) ^ (1 + κ) = (a / M) ^ κ * (a / M) := by
      rw [Real.rpow_add' (by positivity) (by linarith), Real.rpow_one, mul_comm]
    rw [e1, e2] at E'
    rw [e3, div_le_iff₀ hM]
    have h0 : 0 ≤ (r' - ρ') ^ (-2 : ℝ) * (k₂ - k₁) ^ (-(2 * κ)) * ((a / M) ^ κ * (a / M)) * M := by
      have := Real.rpow_nonneg (sub_nonneg.2 h2.le) (-2 : ℝ)
      have := Real.rpow_nonneg (sub_nonneg.2 hk.le) (-(2 * κ))
      positivity
    have hle : max (P.sobolevConst θ) 0 * ((12 + 8 * γ) / θ) ≤ Crec := by
      simp only [Crec]; gcongr; linarith
    calc _ ≤ _ := E'
      _ = max (P.sobolevConst θ) 0 * ((12 + 8 * γ) / θ) *
            ((r' - ρ') ^ (-2 : ℝ) * (k₂ - k₁) ^ (-(2 * κ)) * ((a / M) ^ κ * (a / M)) * M) := by
          field_simp
      _ ≤ Crec * ((r' - ρ') ^ (-2 : ℝ) * (k₂ - k₁) ^ (-(2 * κ)) * ((a / M) ^ κ * (a / M)) * M) :=
          mul_le_mul_of_nonneg_right hle h0
      _ = _ := by ring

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
