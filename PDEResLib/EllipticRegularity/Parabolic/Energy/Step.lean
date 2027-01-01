import PDEResLib.EllipticRegularity.Parabolic.Energy.Strip

/-!
# One step of the parabolic second lemma

DiBenedetto (*Degenerate Parabolic Equations*, Ch. II–III), LSU (Ch. II §7), Gianazza–Vespri
(parabolic De Giorgi classes). For `u ∈ PDG(Q_r(z))` with `u ≤ 1`, and a slice `σ` where `u ≤ 0` on
a fraction `α` of `B(x, R₁)` (`2R₁ ≤ r`):

1. **Radii** (`exists_radius_pair`): `R₁ ≤ ρ < r' = ρ + R₁/N` with `|B_{r'}| ≤ (1 + α₁/4)|B_ρ|`.
2. **Propagation** (`propagation_slice`): the two-time energy inequality at level `0` between
   `B_ρ ⊂ B_{r'}` keeps `u ≤ 1 − θ₀` on a fraction `β` of `B_ρ` for times in `(σ, σ + δR₁²]`.
3. **Strips** (`measure_inter_lt_strip_le`) on the short cylinder `W = (σ, p + δR₁²] × B_ρ`: the
   set `{u > 1 − θ₀2^{−N}}` has small density in `W`.
4. **Regain** (`ae_le_of_density_le`): local boundedness on the cylinders of height `δR₁²/2` and
   radius `λR₁` inside `W` (the Sobolev inequality on cylinders of shape `θ = δ/(2λ²)`) gives
   `u ≤ 1 − η` on `(p + δR₁²/2, p + δR₁²] × B(x, λR₁/2)` (`step_lemma`).

## References

* E. DiBenedetto, *Degenerate Parabolic Equations*, Springer, 1993, Chapters II and III.
* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Section II.7.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {Y : Type*} [MeasurableSpace Y] {μY : Measure Y} [SFinite μY]

/-- A property holding a.e. on `I` holds at some point of any `S ⊆ I` of positive measure. -/
theorem exists_mem_of_ae_restrict {I S : Set ℝ} (hI : MeasurableSet I) (hSI : S ⊆ I)
    (hS : volume S ≠ 0) {p : ℝ → Prop} (h : ∀ᵐ s ∂(volume.restrict I), p s) : ∃ s ∈ S, p s := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  have h0 : volume ({s | ¬ p s} ∩ I) = 0 := by rw [← Measure.restrict_apply' hI]; exact ae_iff.1 h
  exact hS (measure_mono_null (show S ⊆ {s | ¬ p s} ∩ I from fun s hs ↦ ⟨hne s hs, hSI hs⟩) h0)

omit [SFinite μY] in
/-- Iterated doubling: `|B(x, s)| ≤ C_D^m |B(x, t)|` for `s ≤ 2^m t`, `C_D = max C_D 1`. -/
theorem measure_ball_le_pow (BY : BallFamily Y μY) (x : Y) {t : ℝ} (ht : 0 < t) (m : ℕ) {s : ℝ}
    (hs : s ≤ 2 ^ m * t) :
    μY (BY.ball x s) ≤ ENNReal.ofReal (max BY.doublingConst 1 ^ m) * μY (BY.ball x t) := by
  refine (measure_mono (BY.ball_mono x hs)).trans ?_
  clear hs
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, pow_succ, ENNReal.ofReal_mul (by positivity),
      mul_comm (ENNReal.ofReal _),
      mul_assoc]
    calc μY (BY.ball x (2 * (2 ^ m * t)))
        ≤ ENNReal.ofReal BY.doublingConst * μY (BY.ball x (2 ^ m * t)) :=
          BY.measure_ball_two_mul_le x _ (by positivity)
      _ ≤ ENNReal.ofReal (max BY.doublingConst 1) * (ENNReal.ofReal (max BY.doublingConst 1 ^ m) *
            μY (BY.ball x t)) := by
          gcongr
          exact le_max_left _ _

/-- The fraction bookkeeping of the propagation step (real arithmetic). -/
theorem propagation_arith {α₁ bρ br P' Q' G H c : ℝ} (hα : 0 < α₁) (hα1 : α₁ ≤ 1)
    (hPQ : P' + Q' = br) (hQ : α₁ * br ≤ Q') (hbr : br ≤ (1 + α₁ / 4) * bρ) (hGH : G + H = bρ)
    (hG0 : 0 ≤ G) (hc : c ≤ α₁ / 4) (hbr0 : 0 ≤ br)
    (hmain : (1 - α₁ / 8) ^ 2 * G ≤ P' + c * br) : α₁ / 4 * bρ ≤ H := by
  have hbρ0 : 0 ≤ bρ := by nlinarith
  have h1 : (1 - α₁ / 4) * G ≤ (1 - α₁ / 8) ^ 2 * G := by
    gcongr; nlinarith
  have h2 : P' + c * br ≤ (1 - 3 * α₁ / 4) * br := by nlinarith
  have h3 : (1 - 3 * α₁ / 4) * br ≤ (1 - α₁ / 2) * bρ := by
    calc (1 - 3 * α₁ / 4) * br ≤ (1 - 3 * α₁ / 4) * ((1 + α₁ / 4) * bρ) := by
          gcongr; linarith
      _ ≤ (1 - α₁ / 2) * bρ := by nlinarith [mul_nonneg (sq_nonneg α₁) hbρ0]
  have h4 : (1 - α₁ / 4) * G ≤ (1 - α₁ / 4) * ((1 - α₁ / 4) * bρ) := by
    nlinarith [mul_nonneg (sq_nonneg α₁) hbρ0]
  have h5 : G ≤ (1 - α₁ / 4) * bρ := le_of_mul_le_mul_left h4 (by linarith)
  linarith

/-- `(1 − k) / 2C` as the square root of `(1−k)²/(4C²)`. -/
theorem rpow_half_sq_div {a C : ℝ} (ha : 0 ≤ a) (hC : 0 < C) :
    (a ^ 2 / (4 * C ^ 2)) ^ (1 / 2 : ℝ) = a / (2 * C) := by
  rw [show a ^ 2 / (4 * C ^ 2) = (a / (2 * C)) ^ 2 by field_simp; ring, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  norm_num

variable (P : ParabolicEnergySetting Y μY)

/-- **Regain from small density**: if local boundedness holds on `Q^θ_ρ(Z)` with constant `C`,
`u ≤ 1` there and `4C² |Q^θ_ρ(Z) ∩ {u > k}| ≤ |Q^θ_ρ(Z)|`, then `u ≤ k + (1−k)/2` on `Q^θ_{ρ/2}(Z)`.
-/
theorem ae_le_of_density_le {u : ℝ × Y → ℝ} (hu : Measurable u) {Z : ℝ × Y} {θ ρ C k : ℝ}
    (hθ : 0 < θ) (hρ : 0 < ρ) (hC : 0 < C) (hk : k ≤ 1)
    (hb : ∀ᵐ y ∂((volume.prod μY).restrict (thetaCyl P.spatial Z θ (ρ / 2))),
      u y ≤ k + C * ((⨍⁻ y' in thetaCyl P.spatial Z θ ρ,
        ENNReal.ofReal (max (u y' - k) 0 ^ 2) ∂(volume.prod μY)) ^ (1 / 2 : ℝ)).toReal)
    (hu1 : ∀ᵐ y ∂((volume.prod μY).restrict (thetaCyl P.spatial Z θ ρ)), u y ≤ 1)
    (hdens : ENNReal.ofReal (4 * C ^ 2) *
      (volume.prod μY) (thetaCyl P.spatial Z θ ρ ∩ {y | k < u y}) ≤
      (volume.prod μY) (thetaCyl P.spatial Z θ ρ)) :
    ∀ᵐ y ∂((volume.prod μY).restrict (thetaCyl P.spatial Z θ (ρ / 2))), u y ≤ k + (1 - k) / 2 := by
  set Q := thetaCyl P.spatial Z θ ρ
  have hQ0 := measure_thetaCyl_pos P.spatial Z hθ hρ
  have hQt := (measure_thetaCyl_lt_top P.spatial Z θ ρ).ne
  have h4 : ENNReal.ofReal (4 * C ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hA : ⨍⁻ y' in Q, ENNReal.ofReal (max (u y' - k) 0 ^ 2) ∂(volume.prod μY) ≤
      ENNReal.ofReal ((1 - k) ^ 2 / (4 * C ^ 2)) := by
    rw [setLAverage_eq, ENNReal.div_le_iff hQ0.ne' hQt]
    calc _ ≤ ENNReal.ofReal ((1 - k) ^ 2) * (volume.prod μY) (Q ∩ {y | k < u y}) :=
          setLIntegral_max_sub_sq_le hu hu1
      _ ≤ ENNReal.ofReal ((1 - k) ^ 2) * ((volume.prod μY) Q / ENNReal.ofReal (4 * C ^ 2)) := by
          gcongr
          rw [ENNReal.le_div_iff_mul_le (Or.inl h4) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
          exact hdens
      _ = _ := by
          rw [ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv, div_eq_mul_inv]; ring
  have hA' : ((⨍⁻ y' in Q, ENNReal.ofReal (max (u y' - k) 0 ^ 2) ∂(volume.prod μY)) ^
      (1 / 2 : ℝ)).toReal ≤ (1 - k) / (2 * C) := by
    refine ENNReal.toReal_le_of_le_ofReal (by have := sub_nonneg.2 hk; positivity) ?_
    rw [← rpow_half_sq_div (sub_nonneg.2 hk) hC, ← ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by norm_num)]
    gcongr
  filter_upwards [hb] with y hy
  have : C * ((⨍⁻ y' in Q, ENNReal.ofReal (max (u y' - k) 0 ^ 2) ∂(volume.prod μY)) ^
      (1 / 2 : ℝ)).toReal ≤ (1 - k) / 2 := by
    calc _ ≤ C * ((1 - k) / (2 * C)) := by gcongr
      _ = (1 - k) / 2 := by field_simp
  linarith

/-- The two-time energy inequality between `B(x₀, ρ) ⊂ B(x₀, r)` at level `k`, times `t₁ < t₂`
(the inner statement of `MemPDGPlus`). -/
def TwoTimeIneq (γ : ℝ) (u g : ℝ × Y → ℝ) (x₀ : Y) (ρ r k t₁ t₂ : ℝ) : Prop :=
  ∫⁻ x in P.spatial.ball x₀ ρ, ENNReal.ofReal (max (u (t₂, x) - k) 0 ^ 2) ∂μY +
      ∫⁻ y in Ioc t₁ t₂ ×ˢ P.spatial.ball x₀ ρ ∩ {y | k < u y}, ENNReal.ofReal (g y ^ 2)
        ∂(volume.prod μY) ≤
    ∫⁻ x in P.spatial.ball x₀ r, ENNReal.ofReal (max (u (t₁, x) - k) 0 ^ 2) ∂μY +
      ENNReal.ofReal (γ * (r - ρ) ^ (-2 : ℝ)) *
        ∫⁻ y in Ioc t₁ t₂ ×ˢ P.spatial.ball x₀ r, ENNReal.ofReal (max (u y - k) 0 ^ 2)
          ∂(volume.prod μY)

/-- **Propagation of slice information** (energy inequality at level `0`, `u ≤ 1`): for a.e.
`τ ∈ (σ, t]`, `(1−θ₀)² |B_ρ ∩ {u(τ) > 1−θ₀}| ≤ |B_{r'} ∩ {u(σ) > 0}| + γ (r'−ρ)^{−2} (τ − σ)
|B_{r'}|`. -/
theorem propagation_slice {γ : ℝ} {z : ℝ × Y} {r : ℝ} (hr : 0 ≤ r) {u g : ℝ × Y → ℝ}
    (hu : Measurable u)
    (hu1 : ∀ᵐ y ∂((volume.prod μY).restrict (parabolicCyl P.spatial z r)), u y ≤ 1)
    {ρ r' σ θ₀ : ℝ} (hr'r : r' ≤ r) (hσ : z.1 - r ^ 2 ≤ σ) (hθ₀1 : θ₀ ≤ 1)
    (hgood : ∀ᵐ t₂ ∂(volume.restrict (Ioc σ z.1)), TwoTimeIneq P γ u g z.2 ρ r' 0 σ t₂)
    (hσ1 : ∀ᵐ x ∂(μY.restrict (P.spatial.ball z.2 r')), u (σ, x) ≤ 1) :
    ∀ᵐ τ ∂(volume.restrict (Ioc σ z.1)),
      ENNReal.ofReal ((1 - θ₀) ^ 2) * μY (P.spatial.ball z.2 ρ ∩ {x | 1 - θ₀ < u (τ, x)}) ≤
        μY (P.spatial.ball z.2 r' ∩ {x | 0 < u (σ, x)}) +
          ENNReal.ofReal (γ * (r' - ρ) ^ (-2 : ℝ)) *
            (ENNReal.ofReal (τ - σ) * μY (P.spatial.ball z.2 r')) := by
  filter_upwards [hgood, ae_restrict_mem measurableSet_Ioc] with τ h2 hτ
  have huτ : Measurable fun x ↦ u (τ, x) := hu.comp measurable_prodMk_left
  have hcheb := ofReal_sq_mul_measure_le (μ := μY) huτ (P.spatial.ball z.2 ρ) (k := 0)
    (h := 1 - θ₀) (by linarith)
  simp only [TwoTimeIneq, sub_zero] at hcheb h2
  refine hcheb.trans (le_self_add.trans (h2.trans ?_))
  gcongr
  · have := setLIntegral_max_sub_sq_le (μ := μY) (u := fun x ↦ u (σ, x)) (k := 0)
      (hu.comp measurable_prodMk_left) hσ1
    simpa only [sub_zero, one_pow, ENNReal.ofReal_one, one_mul] using this
  · have hsub : Ioc σ τ ×ˢ P.spatial.ball z.2 r' ⊆ parabolicCyl P.spatial z r := by
      rw [parabolicCyl_of_pos _ _ hr]
      exact prod_mono (Ioc_subset_Ioc hσ hτ.2) (P.spatial.ball_mono _ hr'r)
    have := setLIntegral_max_sub_sq_le' (μ := volume.prod μY) (k := 0) hu
      (ae_restrict_of_ae_restrict_of_subset hsub hu1)
    simpa only [sub_zero, one_pow, ENNReal.ofReal_one, one_mul, Measure.prod_prod,
      Real.volume_Ioc] using this

/-- **The energy bound on the short cylinder**: for a good `σ` and `k ≤ 1`,
`∫∫_{(σ, T] × B_ρ ∩ {u > k}} g² ≤ (1−k)² (|B_{r'}| + γ (r'−ρ)^{−2} (T − σ) |B_{r'}|)`. -/
theorem energy_short_le {γ : ℝ} {z : ℝ × Y} {r : ℝ} (hr : 0 ≤ r) {u g : ℝ × Y → ℝ}
    (hu : Measurable u)
    (hu1 : ∀ᵐ y ∂((volume.prod μY).restrict (parabolicCyl P.spatial z r)), u y ≤ 1)
    {ρ r' σ T k : ℝ} (hr'r : r' ≤ r) (hσ : z.1 - r ^ 2 ≤ σ) (hT : T ≤ z.1)
    (hgood : ∀ᵐ t₂ ∂(volume.restrict (Ioc σ z.1)), TwoTimeIneq P γ u g z.2 ρ r' k σ t₂)
    (hσ1 : ∀ᵐ x ∂(μY.restrict (P.spatial.ball z.2 r')), u (σ, x) ≤ 1) :
    ∫⁻ y in Ioc σ T ×ˢ P.spatial.ball z.2 ρ ∩ {y | k < u y}, ENNReal.ofReal (g y ^ 2)
        ∂(volume.prod μY) ≤
      ENNReal.ofReal ((1 - k) ^ 2) * (μY (P.spatial.ball z.2 r') +
        ENNReal.ofReal (γ * (r' - ρ) ^ (-2 : ℝ)) *
          (ENNReal.ofReal (T - σ) * μY (P.spatial.ball z.2 r'))) := by
  refine setLIntegral_Ioc_prod_inter_le_of_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hT) hgood,
    ae_restrict_mem measurableSet_Ioc] with t₂ h2 ht₂
  refine le_add_self.trans (h2.trans ?_)
  have hsub : Ioc σ t₂ ×ˢ P.spatial.ball z.2 r' ⊆ parabolicCyl P.spatial z r := by
    rw [parabolicCyl_of_pos _ _ hr]
    exact prod_mono (Ioc_subset_Ioc hσ (ht₂.2.trans hT)) (P.spatial.ball_mono _ hr'r)
  have h3 : ∫⁻ y in Ioc σ t₂ ×ˢ P.spatial.ball z.2 r', ENNReal.ofReal (max (u y - k) 0 ^ 2)
      ∂(volume.prod μY) ≤ ENNReal.ofReal ((1 - k) ^ 2) *
        (ENNReal.ofReal (T - σ) * μY (P.spatial.ball z.2 r')) := by
    refine (setLIntegral_max_sub_sq_le' (μ := volume.prod μY) hu
      (ae_restrict_of_ae_restrict_of_subset hsub hu1)).trans ?_
    rw [Measure.prod_prod, Real.volume_Ioc]
    gcongr
    exact ht₂.2
  calc _ ≤ ENNReal.ofReal ((1 - k) ^ 2) * μY (P.spatial.ball z.2 r') +
        ENNReal.ofReal (γ * (r' - ρ) ^ (-2 : ℝ)) * (ENNReal.ofReal ((1 - k) ^ 2) *
          (ENNReal.ofReal (T - σ) * μY (P.spatial.ball z.2 r'))) :=
      add_le_add (setLIntegral_max_sub_sq_le' (μ := μY) (u := fun x ↦ u (σ, x))
        (hu.comp measurable_prodMk_left) hσ1) (mul_le_mul_right h3 _)
    _ = _ := by ring

omit [SFinite μY] in
/-- `|B ∩ {f > c}| + |B ∩ {f ≤ c}| = |B|`. -/
theorem measure_inter_lt_add_inter_le {f : Y → ℝ} (hf : Measurable f) (B : Set Y) (c : ℝ) :
    μY (B ∩ {x | c < f x}) + μY (B ∩ {x | f x ≤ c}) = μY B := by
  rw [add_comm, ← measure_inter_add_sdiff B (measurableSet_le hf measurable_const)]
  congr 2
  ext x; simp [not_le]

/-- **Slice information on the short cylinder** (the propagation step with fractions): if
`u ≤ 0` on a fraction `α₁` of `B_{r'}` at `σ`, `|B_{r'}| ≤ (1 + α₁/4)|B_ρ|` and
`γ (r'−ρ)^{−2} (τ − σ) ≤ α₁/4` up to `T₀`, then `u(τ) ≤ 1 − α₁/8` on a fraction `α₁/4` of `B_ρ` for
a.e. `τ ∈ (σ, T₀]`. -/
theorem slice_info_short {γ : ℝ} {z : ℝ × Y} {r : ℝ} (hr : 0 < r) {u g : ℝ × Y → ℝ}
    (hum : Measurable u)
    (hu1 : ∀ᵐ y ∂((volume.prod μY).restrict (parabolicCyl P.spatial z r)), u y ≤ 1)
    {α₁ ρ r' σ T₀ : ℝ} (hα₁ : 0 < α₁) (hα₁1 : α₁ ≤ 1) (hr'r : r' ≤ r)
    (hσlow : z.1 - r ^ 2 ≤ σ) (hT₀ : T₀ ≤ z.1)
    (hratio : μY (P.spatial.ball z.2 r') ≤ ENNReal.ofReal (1 + α₁ / 4) * μY (P.spatial.ball z.2 ρ))
    (hQσ : ENNReal.ofReal α₁ * μY (P.spatial.ball z.2 r') ≤
      μY (P.spatial.ball z.2 r' ∩ {x | u (σ, x) ≤ 0}))
    (hΓ0 : 0 ≤ γ * (r' - ρ) ^ (-2 : ℝ))
    (hΓh : ∀ τ, τ ≤ T₀ → γ * (r' - ρ) ^ (-2 : ℝ) * (τ - σ) ≤ α₁ / 4)
    (hgood : ∀ᵐ t₂ ∂(volume.restrict (Ioc σ z.1)), TwoTimeIneq P γ u g z.2 ρ r' 0 σ t₂)
    (hσ1 : ∀ᵐ x ∂(μY.restrict (P.spatial.ball z.2 r')), u (σ, x) ≤ 1) :
    ∀ᵐ τ ∂(volume.restrict (Ioc σ T₀)), ENNReal.ofReal (α₁ / 4) * μY (P.spatial.ball z.2 ρ) ≤
      μY (P.spatial.ball z.2 ρ ∩ {x | u (τ, x) ≤ 1 - α₁ / 8}) := by
  have hbρt : μY (P.spatial.ball z.2 ρ) ≠ ⊤ := (P.spatial.measure_ball_lt_top _ _).ne
  have hbrt : μY (P.spatial.ball z.2 r') ≠ ⊤ := (P.spatial.measure_ball_lt_top _ _).ne
  have hprop := propagation_slice P hr.le hum hu1 (ρ := ρ) (θ₀ := α₁ / 8) hr'r hσlow
    (by linarith) hgood hσ1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hT₀) hprop,
    ae_restrict_mem measurableSet_Ioc] with τ hτ hτmem
  have huτ : Measurable fun x ↦ u (τ, x) := hum.comp measurable_prodMk_left
  have huσ : Measurable fun x ↦ u (σ, x) := hum.comp measurable_prodMk_left
  have hGH := measure_inter_lt_add_inter_le (μY := μY) huτ (P.spatial.ball z.2 ρ) (1 - α₁ / 8)
  have hPQ := measure_inter_lt_add_inter_le (μY := μY) huσ (P.spatial.ball z.2 r') 0
  set G := μY (P.spatial.ball z.2 ρ ∩ {x | 1 - α₁ / 8 < u (τ, x)})
  set H := μY (P.spatial.ball z.2 ρ ∩ {x | u (τ, x) ≤ 1 - α₁ / 8})
  set Pσ := μY (P.spatial.ball z.2 r' ∩ {x | 0 < u (σ, x)})
  set Qσ := μY (P.spatial.ball z.2 r' ∩ {x | u (σ, x) ≤ 0})
  have hGt : G ≠ ⊤ := ne_top_of_le_ne_top hbρt (measure_mono inter_subset_left)
  have hHt : H ≠ ⊤ := ne_top_of_le_ne_top hbρt (measure_mono inter_subset_left)
  have hPt : Pσ ≠ ⊤ := ne_top_of_le_ne_top hbrt (measure_mono inter_subset_left)
  have hQt : Qσ ≠ ⊤ := ne_top_of_le_ne_top hbrt (measure_mono inter_subset_left)
  have hmain := ENNReal.toReal_mono (by finiteness) hτ
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hPt (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hΓ0,
    ENNReal.toReal_ofReal (by linarith [hτmem.1])] at hmain
  have hGHr : G.toReal + H.toReal = (μY (P.spatial.ball z.2 ρ)).toReal := by
    rw [← ENNReal.toReal_add hGt hHt, hGH]
  have hPQr : Pσ.toReal + Qσ.toReal = (μY (P.spatial.ball z.2 r')).toReal := by
    rw [← ENNReal.toReal_add hPt hQt, hPQ]
  have hQr : α₁ * (μY (P.spatial.ball z.2 r')).toReal ≤ Qσ.toReal := by
    have := ENNReal.toReal_mono hQt hQσ
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα₁.le] at this
  have hbrr : (μY (P.spatial.ball z.2 r')).toReal ≤
      (1 + α₁ / 4) * (μY (P.spatial.ball z.2 ρ)).toReal := by
    have := ENNReal.toReal_mono (by finiteness) hratio
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have key := propagation_arith hα₁ hα₁1 hPQr hQr hbrr hGHr ENNReal.toReal_nonneg
    (hΓh τ hτmem.2) ENNReal.toReal_nonneg (hmain.trans_eq (by ring))
  rw [← ENNReal.ofReal_toReal hHt, ← ENNReal.ofReal_toReal hbρt,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal key

/-- The strip bound in real form: `N (b_β a)² ≤ 32 C² δ R⁴ |B_{2R}|²` from
`N (b_β A)² ≤ 4 c² K |W|`, `K ≤ 2|B_{2R}|`, `|W| ≤ δR² |B_{2R}|`, `c ≤ 2 C R`. -/
theorem strip_real_bound {Nn : ℕ} {A K W c b2 : ℝ≥0∞} {bβ Ci δ R : ℝ} (hbβ : 0 ≤ bβ)
    (hCi : 0 ≤ Ci) (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hb2 : b2 ≠ ⊤)
    (h : (Nn : ℝ≥0∞) * (ENNReal.ofReal bβ * A) ^ 2 ≤ 4 * c ^ 2 * K * W) (hK : K ≤ 2 * b2)
    (hW : W ≤ ENNReal.ofReal (δ * R ^ 2) * b2) (hc : c ≤ ENNReal.ofReal (2 * Ci * R)) :
    (Nn : ℝ) * (bβ * A.toReal) ^ 2 ≤ 32 * Ci ^ 2 * δ * R ^ 4 * b2.toReal ^ 2 := by
  have h' : (Nn : ℝ≥0∞) * (ENNReal.ofReal bβ * A) ^ 2 ≤
      4 * ENNReal.ofReal (2 * Ci * R) ^ 2 * (2 * b2) * (ENNReal.ofReal (δ * R ^ 2) * b2) :=
    h.trans (by gcongr)
  have := ENNReal.toReal_mono (by finiteness) h'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hbβ,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Ci * R),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ δ * R ^ 2), ENNReal.toReal_ofNat] at this
  calc _ ≤ _ := this
    _ = _ := by ring

/-- The choice of `N`: from `N (b_β a)² ≤ 32 C_I² δ R⁴ B²` and `2048 C⁴ C_I² D² ≤ N b_β² δ` we get
`4 C² a (2 D) ≤ δ R² B`. -/
theorem density_real_bound {Nn bβ a Ci δ R B C D : ℝ} (ha : 0 ≤ a) (hpos : 0 < Nn * (bβ ^ 2 * δ))
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hNr : Nn * (bβ * a) ^ 2 ≤ 32 * Ci ^ 2 * δ * R ^ 4 * B ^ 2)
    (hN : 2048 * C ^ 4 * Ci ^ 2 * D ^ 2 ≤ Nn * (bβ ^ 2 * δ)) (hδ : 0 ≤ δ) :
    4 * C ^ 2 * a * (2 * D) ≤ δ * R ^ 2 * B := by
  have hsq : Nn * (bβ ^ 2 * δ) * (4 * C ^ 2 * a * (2 * D)) ^ 2 ≤
      Nn * (bβ ^ 2 * δ) * (δ * R ^ 2 * B) ^ 2 := by
    calc Nn * (bβ ^ 2 * δ) * (4 * C ^ 2 * a * (2 * D)) ^ 2
        = 64 * C ^ 4 * D ^ 2 * δ * (Nn * (bβ * a) ^ 2) := by ring
      _ ≤ 64 * C ^ 4 * D ^ 2 * δ * (32 * Ci ^ 2 * δ * R ^ 4 * B ^ 2) := by gcongr
      _ = 2048 * C ^ 4 * Ci ^ 2 * D ^ 2 * (δ * R ^ 2 * B) ^ 2 := by ring
      _ ≤ _ := by gcongr
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1
    (le_of_mul_le_mul_left hsq hpos)

/-- **Regain on one cylinder of shape `θ`** inside the short cylinder: with local boundedness on
`Q^θ_{λR₁}(T, x)` (height `δR₁²/2`) and the density bound, `u ≤ k + (1−k)/2` on
`(T − δR₁²/8, T] × B(x, λR₁/2)`. -/
theorem regain_at {γ θ C : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hC : 0 < C)
    (hlb : ∀ z R, 0 < R → ∀ u g, (u, g) ∈ P.adm z R → EnergyPlusOn P γ θ z R u g →
      ∀ k : ℝ, ∀ᵐ y ∂((volume.prod μY).restrict (thetaCyl P.spatial z θ (R / 2))),
        u y ≤ k + C * ((⨍⁻ y' in thetaCyl P.spatial z θ R,
          ENNReal.ofReal (max (u y' - k) 0 ^ 2) ∂(volume.prod μY)) ^ (1 / 2 : ℝ)).toReal)
    {z : ℝ × Y} {r : ℝ} (hr : 0 ≤ r) {u g : ℝ × Y → ℝ} (hadm : (u, g) ∈ P.adm z r)
    (hP : MemPDGPlus P γ z r u g)
    (hu1 : ∀ᵐ y ∂((volume.prod μY).restrict (parabolicCyl P.spatial z r)), u y ≤ 1)
    {T ρ' δR k : ℝ} (hρ' : 0 < ρ') (hρ'r : ρ' ≤ r) (hθρ : θ * ρ' ^ 2 = δR / 2)
    (hTlow : z.1 - r ^ 2 ≤ T - ρ' ^ 2) (hTlow' : z.1 - r ^ 2 ≤ T - δR / 2) (hTz : T ≤ z.1)
    (hk : k ≤ 1)
    (hdens : ENNReal.ofReal (4 * C ^ 2) *
        (volume.prod μY) (thetaCyl P.spatial (T, z.2) θ ρ' ∩ {y | k < u y}) ≤
      ENNReal.ofReal (δR / 2) * μY (P.spatial.ball z.2 ρ')) :
    ∀ᵐ y ∂((volume.prod μY).restrict (Ioc (T - δR / 8) T ×ˢ P.spatial.ball z.2 (ρ' / 2))),
      u y ≤ k + (1 - k) / 2 := by
  have hum := P.measurable_fst z r (u, g) hadm
  have hcyl : parabolicCyl P.spatial (T, z.2) ρ' ⊆ parabolicCyl P.spatial z r := by
    rw [parabolicCyl_of_pos _ _ hρ'.le, parabolicCyl_of_pos _ _ hr]
    exact prod_mono (Ioc_subset_Ioc hTlow hTz) (P.spatial.ball_mono _ hρ'r)
  have hadmT := P.adm_restrict z r (T, z.2) ρ' hρ' hcyl hadm
  have hEnT : EnergyPlusOn P γ θ (T, z.2) ρ' u g :=
    hP.energyPlusOn (P.spatial.ball_mono _ hρ'r) (by simp only; rw [hθρ]; exact hTlow') hTz
  have hu1T : ∀ᵐ y ∂((volume.prod μY).restrict (thetaCyl P.spatial (T, z.2) θ ρ')), u y ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset
      ((thetaCyl_subset_parabolicCyl _ _ hθ1 hρ'.le).trans hcyl) hu1
  have hout := ae_le_of_density_le P hum hθ hρ' hC hk (hlb (T, z.2) ρ' hρ' u g hadmT hEnT k) hu1T
    (by rwa [measure_thetaCyl, hθρ])
  have hset : thetaCyl P.spatial (T, z.2) θ (ρ' / 2) =
      Ioc (T - δR / 8) T ×ˢ P.spatial.ball z.2 (ρ' / 2) := by
    rw [thetaCyl, show θ * (ρ' / 2) ^ 2 = θ * ρ' ^ 2 / 4 by ring, hθρ]; congr 2; ring
  rwa [hset] at hout


/-- **One step of the parabolic second lemma** (see the module docstring). `δ` depends on `α`;
`η` depends on `α` and the radius ratio `λ` of the regain cylinders (shape `θ = δ/(2λ²) ≤ 1`). -/
theorem step_lemma {γ : ℝ} (hγ : 0 ≤ γ) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧ ∀ lam : ℝ, 0 < lam → lam ≤ 1 → δ ≤ 2 * lam ^ 2 →
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
    ∀ z r, 0 < r → ∀ u ∈ pdgClass P γ z r,
      (∀ᵐ y ∂((volume.prod μY).restrict (parabolicCyl P.spatial z r)), u y ≤ 1) →
      ∀ R₁, 0 < R₁ → 2 * R₁ ≤ r → ∀ p : ℝ,
      z.1 - r ^ 2 ≤ p + δ * R₁ ^ 2 / 2 - lam ^ 2 * R₁ ^ 2 → p + δ * R₁ ^ 2 ≤ z.1 →
      ∀ S : Set ℝ, S ⊆ Ioc p (p + δ * R₁ ^ 2 / 8) → S ⊆ Ioi (z.1 - r ^ 2) → volume S ≠ 0 →
      (∀ σ ∈ S, ENNReal.ofReal α * μY (P.spatial.ball z.2 R₁) ≤
        μY (P.spatial.ball z.2 R₁ ∩ {x | u (σ, x) ≤ 0})) →
      ∀ᵐ τ ∂(volume.restrict (Ioc (p + δ * R₁ ^ 2 / 2) (p + δ * R₁ ^ 2))),
        ∀ᵐ x ∂(μY.restrict (P.spatial.ball z.2 (lam * R₁ / 2))), u (τ, x) ≤ 1 - η := by
  set CD := max P.spatial.doublingConst 1 with hCD
  have hCD1 : 1 ≤ CD := le_max_right _ _
  set α₁ := α / CD with hα₁def
  have hα₁ : 0 < α₁ := by positivity
  have hα₁1 : α₁ ≤ 1 := div_le_one_of_le₀ (hα1.trans hCD1) (by linarith)
  obtain ⟨Np, hNp, hpair⟩ := exists_radius_pair P.spatial (ε := α₁ / 4) (by positivity)
  set δ := min (1 / 16) (α₁ / (4 * (γ * (Np : ℝ) ^ 2 + 1))) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδγ : γ * (Np : ℝ) ^ 2 * δ ≤ α₁ / 4 := by
    calc γ * (Np : ℝ) ^ 2 * δ ≤ (γ * (Np : ℝ) ^ 2 + 1) * (α₁ / (4 * (γ * (Np : ℝ) ^ 2 + 1))) :=
          mul_le_mul (by linarith) (min_le_right _ _) hδ.le (by positivity)
      _ = α₁ / 4 := by field_simp
  refine ⟨δ, hδ, min_le_left _ _, fun lam hlam hlam1 hδlam ↦ ?_⟩
  set θ' := δ / (2 * lam ^ 2) with hθ'def
  have hθ' : 0 < θ' := by positivity
  have hθ'1 : θ' ≤ 1 := by rw [div_le_one (by positivity)]; exact hδlam
  obtain ⟨C, hC, hlb⟩ := ae_le_add_of_energyPlusOn P hγ hθ' hθ'1
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 / lam) (by norm_num : (1 : ℝ) < 2)
  have hm' : 2 ≤ 2 ^ m * lam := by
    rw [div_lt_iff₀ hlam] at hm; linarith
  set bβ := (α₁ / 4) ^ (1 - 1 / P.nu) with hbβdef
  have hbβ : 0 < bβ := Real.rpow_pos_of_pos (by positivity) _
  set Ci := max P.isoConst 0
  set N : ℕ := ⌈2048 * C ^ 4 * Ci ^ 2 * (CD ^ m) ^ 2 / (bβ ^ 2 * δ)⌉₊ + 1 with hNdef
  have hN : 2048 * C ^ 4 * Ci ^ 2 * (CD ^ m) ^ 2 ≤ N * (bβ ^ 2 * δ) := by
    rw [← div_le_iff₀ (by positivity)]
    calc _ ≤ (⌈2048 * C ^ 4 * Ci ^ 2 * (CD ^ m) ^ 2 / (bβ ^ 2 * δ)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ N := by rw [hNdef]; push_cast; linarith
  refine ⟨α₁ / 8 / 2 ^ (N + 1), by positivity, ?_, ?_⟩
  · calc α₁ / 8 / 2 ^ (N + 1) ≤ α₁ / 8 := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ 1 := by linarith
  intro z r hr u hu hu1 R₁ hR₁ h2R₁ p hroom hpT S hS hS' hS0 hinfo
  obtain ⟨g, hadm, hP, -⟩ := hu
  have hum := P.measurable_fst z r (u, g) hadm
  obtain ⟨ρ, hρ1, hρ2, hratio⟩ := hpair z.2 R₁ hR₁
  set r' := ρ + R₁ / Np with hr'def
  have hρ0 : 0 < ρ := by linarith
  have hRN : 0 < R₁ / Np := by positivity
  have hρr' : ρ < r' := by linarith
  have hr'r : r' ≤ r := by linarith
  have hBsub : P.spatial.ball z.2 r' ⊆ P.spatial.ball z.2 r := P.spatial.ball_mono _ hr'r
  set kk : ℕ → ℝ := fun j ↦ 1 - α₁ / 8 / 2 ^ j with hkk
  have hu1' := hu1
  rw [parabolicCyl_of_pos _ _ hr.le] at hu1'
  have hgood : ∀ᵐ σ ∂(volume.restrict (Ioc (z.1 - r ^ 2) z.1)),
      (∀ᵐ x ∂(μY.restrict (P.spatial.ball z.2 r')), u (σ, x) ≤ 1) ∧
      (∀ᵐ t₂ ∂(volume.restrict (Ioc σ z.1)), TwoTimeIneq P γ u g z.2 ρ r' 0 σ t₂) ∧
      ∀ j : ℕ, ∀ᵐ t₂ ∂(volume.restrict (Ioc σ z.1)), TwoTimeIneq P γ u g z.2 ρ r' (kk j) σ t₂ := by
    filter_upwards [ae_slice_of_ae_prod hu1', hP z.2 r' hBsub ρ hρ0 hρr' 0,
      ae_all_iff.2 fun j ↦ hP z.2 r' hBsub ρ hρ0 hρr' (kk j)] with σ h1 h2 h3
    exact ⟨ae_restrict_of_ae_restrict_of_subset hBsub h1, h2, h3⟩
  obtain ⟨σ, hσS, hσ1, hσ0, hσk⟩ := exists_mem_of_ae_restrict measurableSet_Ioc
    (fun s hs ↦ ⟨hS' hs, (hS hs).2.trans (by
      have := mul_pos hδ (pow_pos hR₁ 2); linarith)⟩) hS0 hgood
  have hσ := hS hσS
  have hσlow : z.1 - r ^ 2 < σ := hS' hσS
  set T₀ := p + δ * R₁ ^ 2 with hT₀
  have hb2t : μY (P.spatial.ball z.2 (2 * R₁)) ≠ ⊤ := (P.spatial.measure_ball_lt_top _ _).ne
  have hbrb2 : μY (P.spatial.ball z.2 r') ≤ μY (P.spatial.ball z.2 (2 * R₁)) :=
    measure_mono (P.spatial.ball_mono _ hρ2)
  have hΓ : γ * (r' - ρ) ^ (-2 : ℝ) = γ * (Np : ℝ) ^ 2 / R₁ ^ 2 := by
    rw [show r' - ρ = R₁ / Np by rw [hr'def]; ring, Real.rpow_neg hRN.le, Real.rpow_two]
    field_simp
  have hΓ0 : 0 ≤ γ * (r' - ρ) ^ (-2 : ℝ) := by rw [hΓ]; positivity
  have hΓh : ∀ τ, τ ≤ T₀ → γ * (r' - ρ) ^ (-2 : ℝ) * (τ - σ) ≤ α₁ / 4 := fun τ hτ ↦ by
    rcases le_total τ σ with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos hΓ0 (by linarith)).trans (by positivity)
    calc γ * (r' - ρ) ^ (-2 : ℝ) * (τ - σ) ≤ γ * (Np : ℝ) ^ 2 / R₁ ^ 2 * (δ * R₁ ^ 2) := by
          rw [hΓ]; gcongr; linarith [hσ.1]
      _ = γ * (Np : ℝ) ^ 2 * δ := by field_simp
      _ ≤ α₁ / 4 := hδγ
  have hQσ : ENNReal.ofReal α₁ * μY (P.spatial.ball z.2 r') ≤
      μY (P.spatial.ball z.2 r' ∩ {x | u (σ, x) ≤ 0}) := by
    calc ENNReal.ofReal α₁ * μY (P.spatial.ball z.2 r')
        ≤ ENNReal.ofReal α₁ * (ENNReal.ofReal CD * μY (P.spatial.ball z.2 R₁)) := by
          gcongr
          exact hbrb2.trans ((P.spatial.measure_ball_two_mul_le _ _ hR₁).trans
            (by gcongr; exact le_max_left _ _))
      _ = ENNReal.ofReal α * μY (P.spatial.ball z.2 R₁) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hα₁.le, hα₁def, div_mul_cancel₀ _ (by linarith)]
      _ ≤ _ := (hinfo σ hσS).trans (measure_mono (inter_subset_inter_left _
          (P.spatial.ball_mono _ (by linarith))))
  -- (1) slice information on `B_ρ`, (2) strips on `W = (σ, T₀] × B_ρ`
  have hPS := slice_info_short P hr hum hu1 hα₁ hα₁1 hr'r hσlow.le hpT hratio hQσ hΓ0 hΓh hσ0 hσ1
  have hstrip := measure_inter_lt_strip_le hum (P.measurable_snd z r (u, g) hadm)
    (P.snd_nonneg z r (u, g) hadm) (P.spatial.measurableSet_ball _ _)
    (P.spatial.measure_ball_pos _ _ hρ0).ne' (P.spatial.measure_ball_lt_top _ _).ne
    P.one_le_nu (by positivity : 0 < α₁ / 4) (by positivity : 0 < α₁ / 8) N hPS
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hσlow.le hpT)
      (isoperimetric_ae_ball P hr.le hadm hρ0 (by linarith : ρ ≤ r)))
    (fun j _ ↦ by simpa only [hkk, sub_sub_cancel] using
      energy_short_le P hr.le hum hu1 hr'r hσlow.le hpT (hσk j) hσ1)
  set A := (volume.prod μY) (Ioc σ T₀ ×ˢ P.spatial.ball z.2 ρ ∩ {y | 1 - α₁ / 8 / 2 ^ N < u y})
  have hK2 : μY (P.spatial.ball z.2 r') + ENNReal.ofReal (γ * (r' - ρ) ^ (-2 : ℝ)) *
      (ENNReal.ofReal (T₀ - σ) * μY (P.spatial.ball z.2 r')) ≤
      2 * μY (P.spatial.ball z.2 (2 * R₁)) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hΓ0, two_mul]
    gcongr
    calc ENNReal.ofReal (γ * (r' - ρ) ^ (-2 : ℝ) * (T₀ - σ)) * μY (P.spatial.ball z.2 r')
        ≤ 1 * μY (P.spatial.ball z.2 r') := by
          gcongr; rw [ENNReal.ofReal_le_one]; linarith [hΓh T₀ le_rfl]
      _ ≤ _ := by rw [one_mul]; exact hbrb2
  have hNr := strip_real_bound (Nn := N) (A := A) (Ci := Ci) (δ := δ) (R := R₁)
    (c := ENNReal.ofReal (P.isoConst * ρ))
    (W := (volume.prod μY) (Ioc σ T₀ ×ˢ P.spatial.ball z.2 ρ)) hbβ.le
    (le_max_right _ _) hδ.le hR₁.le hb2t (by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by
        rw [sub_nonneg, div_le_one (by linarith [P.one_le_nu])]; exact P.one_le_nu)]
      exact hstrip) hK2 (by
      rw [Measure.prod_prod, Real.volume_Ioc]
      gcongr
      · linarith [hσ.1]
      · exact P.spatial.ball_mono _ (by linarith)) (ENNReal.ofReal_le_ofReal (by
      calc P.isoConst * ρ ≤ Ci * ρ := mul_le_mul_of_nonneg_right (le_max_left _ _) hρ0.le
        _ ≤ Ci * (2 * R₁) := mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
        _ = 2 * Ci * R₁ := by ring))
  have hAt : A ≠ ⊤ := ne_top_of_le_ne_top (by
      rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (by simp)
        (P.spatial.measure_ball_lt_top _ _).ne) (measure_mono inter_subset_left)
  have hX := density_real_bound ENNReal.toReal_nonneg (by positivity)
    ENNReal.toReal_nonneg (by positivity : (0 : ℝ) ≤ CD ^ m) hNr hN hδ.le
  -- (3) regain on the cylinders of shape `θ'`, then the windows
  have hkN : kk N + (1 - kk N) / 2 = 1 - α₁ / 8 / 2 ^ (N + 1) := by
    simp only [hkk, pow_succ]; field_simp; ring
  have hlR : 0 < lam * R₁ := by positivity
  have hlR1 : lam * R₁ ≤ R₁ := mul_le_of_le_one_left hR₁.le hlam1
  have h2m : 2 * R₁ ≤ 2 ^ m * (lam * R₁) := by
    calc 2 * R₁ ≤ 2 ^ m * lam * R₁ := by gcongr
      _ = _ := by ring
  have hθl : θ' * (lam * R₁) ^ 2 = δ * R₁ ^ 2 / 2 := by rw [hθ'def]; field_simp
  have hregain : ∀ T, σ + δ * R₁ ^ 2 / 2 ≤ T → T ≤ T₀ →
      ∀ᵐ y ∂((volume.prod μY).restrict
        (Ioc (T - δ * R₁ ^ 2 / 8) T ×ˢ P.spatial.ball z.2 (lam * R₁ / 2))),
        u y ≤ 1 - α₁ / 8 / 2 ^ (N + 1) := by
    intro T hT hT'
    have hQsub : thetaCyl P.spatial (T, z.2) θ' (lam * R₁) ⊆
        Ioc σ T₀ ×ˢ P.spatial.ball z.2 ρ := by
      rw [thetaCyl, hθl]
      exact prod_mono (Ioc_subset_Ioc (by simp only; linarith) hT')
        (P.spatial.ball_mono _ (hlR1.trans hρ1))
    have hB2BL : (μY (P.spatial.ball z.2 (2 * R₁))).toReal ≤
        CD ^ m * (μY (P.spatial.ball z.2 (lam * R₁))).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (P.spatial.measure_ball_lt_top _ _).ne)
        (measure_ball_le_pow P.spatial z.2 hlR m (s := 2 * R₁) h2m)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
    have hkN1 : kk N ≤ 1 := by
      have : 0 < α₁ / 8 / 2 ^ N := by positivity
      simp only [hkk]; linarith
    have hdens : ENNReal.ofReal (4 * C ^ 2) *
        (volume.prod μY) (thetaCyl P.spatial (T, z.2) θ' (lam * R₁) ∩ {y | kk N < u y}) ≤
        ENNReal.ofReal (δ * R₁ ^ 2 / 2) * μY (P.spatial.ball z.2 (lam * R₁)) := by
      calc ENNReal.ofReal (4 * C ^ 2) *
            (volume.prod μY) (thetaCyl P.spatial (T, z.2) θ' (lam * R₁) ∩ {y | kk N < u y})
          ≤ ENNReal.ofReal (4 * C ^ 2) * A := by
            gcongr; exact measure_mono (inter_subset_inter_left _ hQsub)
        _ = ENNReal.ofReal (4 * C ^ 2 * A.toReal) := by
            rw [ENNReal.ofReal_mul (p := 4 * C ^ 2) (by positivity), ENNReal.ofReal_toReal hAt]
        _ ≤ ENNReal.ofReal (δ * R₁ ^ 2 / 2 * (μY (P.spatial.ball z.2 (lam * R₁))).toReal) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hCDm : 0 < CD ^ m := by positivity
            calc 4 * C ^ 2 * A.toReal
                = 4 * C ^ 2 * A.toReal * (2 * CD ^ m) / (2 * CD ^ m) := by field_simp
              _ ≤ δ * R₁ ^ 2 * (μY (P.spatial.ball z.2 (2 * R₁))).toReal / (2 * CD ^ m) := by
                  gcongr
              _ ≤ δ * R₁ ^ 2 * (CD ^ m * (μY (P.spatial.ball z.2 (lam * R₁))).toReal) /
                  (2 * CD ^ m) := by gcongr
              _ = _ := by field_simp
        _ = _ := by
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_toReal (P.spatial.measure_ball_lt_top _ _).ne]
    have hout := regain_at P hθ' hθ'1 hC hlb hr.le hadm hP hu1 hlR (by linarith) hθl
      (by rw [mul_pow]; linarith [hσ.1]) (by linarith) (hT'.trans hpT) hkN1 hdens
    rwa [hkN] at hout
  have hall := ae_restrict_Ioc_prod_of_windows (c := σ + δ * R₁ ^ 2 / 2) (b := T₀)
    (ℓ := δ * R₁ ^ 2 / 8) (by positivity)
    (by linarith [hσ.2, mul_nonneg hδ.le (sq_nonneg R₁)]) hregain
  have hsub : Ioc (p + δ * R₁ ^ 2 / 2) T₀ ×ˢ P.spatial.ball z.2 (lam * R₁ / 2) ⊆
      Ioc (σ + δ * R₁ ^ 2 / 2 - δ * R₁ ^ 2 / 8) T₀ ×ˢ P.spatial.ball z.2 (lam * R₁ / 2) :=
    prod_mono (Ioc_subset_Ioc_left (by linarith [hσ.2])) le_rfl
  exact ae_slice_of_ae_prod (ae_restrict_of_ae_restrict_of_subset hsub hall)

end EllipticRegularity
