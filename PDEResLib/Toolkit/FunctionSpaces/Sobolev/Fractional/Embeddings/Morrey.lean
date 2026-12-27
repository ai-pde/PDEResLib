import Mathlib.MeasureTheory.Covering.DensityTheorem
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Compactness.Rellich
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.Holder

/-!
# The fractional Morrey embedding `W^{τ,p} ⊂ C^{0,τ-n/p}`

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `G` a Banach space, `1 ≤ p < ∞` and `τ p > n`. A function with finite Gagliardo seminorm
`[g]_{W^{τ,p}}` is a.e. Hölder continuous of order `α = τ - n/p`
(Campanato's argument: averages over comparable balls differ by `≲ R^α [g]`, and the averages over
the balls `B(x, 2^{-k} r)` converge to `g x` at Lebesgue points).

## Main results

* `PDEResLib.exists_fracDiffENorm_top_le_univ`: on the whole space,
  `[g]_{W^{τ-n/p,∞}(E)} ≤ C [g]_{W^{τ,p}(E)}` for every locally integrable `g`.

The estimates on domains (sets with the cone condition, bounded Lipschitz domains) are in
`Sobolev/Fractional/Cone/Holder.lean`. Together with
`PDEResLib.exists_holderOnWith_closure_ae_eq` (`Fractional/Embeddings/Holder.lean`) they give Hölder
representatives up to the boundary.
-/

open MeasureTheory Set Metric Module Filter Topology
open scoped ENNReal

noncomputable section

namespace PDEResLib

section Morrey

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {p : ℝ≥0∞} {τ : ℝ} {g : E → G}

local notation "n" => (finrank ℝ E : ℝ)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ G] [CompleteSpace G] in
/-- `‖v‖ₑᵖ ≤ D^e ‖v‖ₑᵖ / ‖x - z‖ₑ^e` if `‖x - z‖ ≤ D`, `e ≥ 0`, and `v = 0` when `x = z`. -/
private theorem rpow_le_mul_div_of_norm_le' {q e D : ℝ} (hq : 0 < q) (he : 0 ≤ e) {x z : E}
    (hxz : ‖x - z‖ ≤ D) {v : G} (hv : x = z → v = 0) :
    ‖v‖ₑ ^ q ≤ ENNReal.ofReal (D ^ e) * (‖v‖ₑ ^ q / ‖x - z‖ₑ ^ e) := by
  rcases eq_or_ne x z with rfl | hne
  · simp [hv rfl, ENNReal.zero_rpow_of_pos hq]
  have hd0 : ‖x - z‖ₑ ^ e ≠ 0 :=
    (ENNReal.rpow_pos (enorm_pos.2 (sub_ne_zero.2 hne)) enorm_ne_top).ne'
  have hdt : ‖x - z‖ₑ ^ e ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg he enorm_ne_top
  calc ‖v‖ₑ ^ q = ‖v‖ₑ ^ q / ‖x - z‖ₑ ^ e * ‖x - z‖ₑ ^ e := (ENNReal.div_mul_cancel hd0 hdt).symm
    _ ≤ ‖v‖ₑ ^ q / ‖x - z‖ₑ ^ e * ENNReal.ofReal (D ^ e) := by
        gcongr
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) he]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hxz he)
    _ = _ := mul_comm _ _

/-- **Averages over two balls in a common ball**: for `g` locally integrable, `1 ≤ p < ∞`,
`τ ≥ 0` and closed balls `B₁, B₂ ⊆ closedBall y R`,
`‖⨍_{B₁} g - ⨍_{B₂} g‖ₑᵖ ≤ μ(B₁)⁻¹ μ(B₂)⁻¹ (2R)^{n + τp} [g]ᵖ_{W^{τ,p}(E)}`. -/
theorem enorm_setAverage_sub_setAverage_rpow_le (hg : LocallyIntegrable g μ) (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hτ : 0 ≤ τ) {x₁ x₂ y : E} {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁ : closedBall x₁ r₁ ⊆ closedBall y R) (h₂ : closedBall x₂ r₂ ⊆ closedBall y R) :
    ‖⨍ z in closedBall x₁ r₁, g z ∂μ - ⨍ z in closedBall x₂ r₂, g z ∂μ‖ₑ ^ p.toReal ≤
      (μ (closedBall x₁ r₁))⁻¹ * (μ (closedBall x₂ r₂))⁻¹ *
        ENNReal.ofReal ((2 * R) ^ (n + τ * p.toReal)) * fracDiffENorm μ univ p τ g ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  set B₁ := closedBall x₁ r₁
  set B₂ := closedBall x₂ r₂
  have hB₁0 : μ B₁ ≠ 0 := (measure_closedBall_pos μ _ hr₁).ne'
  have hB₂0 : μ B₂ ≠ 0 := (measure_closedBall_pos μ _ hr₂).ne'
  have hB₁t : μ B₁ ≠ ⊤ := measure_closedBall_lt_top.ne
  have hB₂t : μ B₂ ≠ ⊤ := measure_closedBall_lt_top.ne
  have hi₁ : IntegrableOn g B₁ μ := hg.integrableOn_isCompact (isCompact_closedBall _ _)
  have hi₂ : IntegrableOn g B₂ μ := hg.integrableOn_isCompact (isCompact_closedBall _ _)
  set e := n + τ * p.toReal
  have he : 0 ≤ e := by positivity
  have hstep : ∀ w ∈ B₂, ‖(⨍ z in B₁, g z ∂μ) - g w‖ₑ ^ p.toReal ≤
      (μ B₁)⁻¹ * ENNReal.ofReal ((2 * R) ^ e) *
        ∫⁻ z, ‖g w - g z‖ₑ ^ p.toReal / ‖w - z‖ₑ ^ e ∂μ := fun w hw => by
    rw [enorm_sub_rev]
    refine (enorm_const_sub_setAverage_rpow_le hB₁0 hB₁t hi₁ hp hp' (g w)).trans ?_
    rw [mul_assoc]
    gcongr
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_closedBall fun z hz => ?_).trans
      (setLIntegral_le_lintegral _ _)
    refine rpow_le_mul_div_of_norm_le' hq he ?_ fun h => by rw [h, sub_self]
    have a := mem_closedBall.1 (h₂ hw)
    have b := mem_closedBall.1 (h₁ hz)
    rw [← dist_eq_norm]
    calc dist w z ≤ dist w y + dist z y := dist_triangle_right _ _ _
      _ ≤ 2 * R := by linarith
  have hfrac : fracDiffENorm μ univ p τ g ^ p.toReal =
      ∫⁻ w, ∫⁻ z, ‖g w - g z‖ₑ ^ p.toReal / ‖w - z‖ₑ ^ e ∂μ ∂μ := by
    have hm : AEStronglyMeasurable g (μ.restrict univ) := by
      rw [Measure.restrict_univ]
      exact hg.aestronglyMeasurable
    rw [fracDiffENorm_rpow_eq_lintegral hp0 hp' hm]
    simp only [Measure.restrict_univ]
    rfl
  calc _ = ‖(⨍ z in B₁, g z ∂μ) - ⨍ z in B₂, g z ∂μ‖ₑ ^ p.toReal := rfl
    _ ≤ (μ B₂)⁻¹ * ∫⁻ w in B₂, ‖(⨍ z in B₁, g z ∂μ) - g w‖ₑ ^ p.toReal ∂μ :=
        enorm_const_sub_setAverage_rpow_le hB₂0 hB₂t hi₂ hp hp' _
    _ ≤ (μ B₂)⁻¹ * ∫⁻ w in B₂, (μ B₁)⁻¹ * ENNReal.ofReal ((2 * R) ^ e) *
          ∫⁻ z, ‖g w - g z‖ₑ ^ p.toReal / ‖w - z‖ₑ ^ e ∂μ ∂μ := by
        exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_closedBall hstep)
    _ ≤ (μ B₂)⁻¹ * ((μ B₁)⁻¹ * ENNReal.ofReal ((2 * R) ^ e) *
          ∫⁻ w, ∫⁻ z, ‖g w - g z‖ₑ ^ p.toReal / ‖w - z‖ₑ ^ e ∂μ ∂μ) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hB₁0)
          ENNReal.ofReal_ne_top)]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))
    _ = _ := by rw [hfrac]; ring

/-- **Averages over comparable balls**: for `τ p > n` (`α = τ - n/p > 0`) there is `C < ∞` such
that for `g` locally integrable and closed balls `closedBall xᵢ rᵢ ⊆ closedBall y R` with
`R / 4 ≤ rᵢ`, `‖⨍_{B₁} g - ⨍_{B₂} g‖ₑ ≤ C R^α [g]_{W^{τ,p}(E)}`. -/
theorem exists_enorm_setAverage_sub_setAverage_le (hp : 1 ≤ p) (hp' : p ≠ ∞) (hτ : 0 ≤ τ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : E → G, LocallyIntegrable g μ → ∀ (x₁ x₂ y : E) (r₁ r₂ R : ℝ),
      0 < R → R / 4 ≤ r₁ → R / 4 ≤ r₂ → closedBall x₁ r₁ ⊆ closedBall y R →
      closedBall x₂ r₂ ⊆ closedBall y R →
      ‖⨍ z in closedBall x₁ r₁, g z ∂μ - ⨍ z in closedBall x₂ r₂, g z ∂μ‖ₑ ≤
        C * ENNReal.ofReal (R ^ (τ - n / p.toReal)) * fracDiffENorm μ univ p τ g := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  set V := μ (closedBall (0 : E) 1)
  have hV0 : V ≠ 0 := (measure_closedBall_pos μ _ one_pos).ne'
  have hVt : V ≠ ⊤ := measure_closedBall_lt_top.ne
  set K : ℝ := 4 ^ (2 * n) * 2 ^ (n + τ * p.toReal) with hKdef
  refine ⟨(V⁻¹ * V⁻¹ * ENNReal.ofReal K) ^ p.toReal⁻¹, ENNReal.rpow_ne_top_of_nonneg
    (inv_nonneg.2 hq.le) (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hV0)
      (ENNReal.inv_ne_top.2 hV0)) ENNReal.ofReal_ne_top),
    fun g hg x₁ x₂ y r₁ r₂ R hR hr₁ hr₂ h₁ h₂ => ?_⟩
  have hr₁0 : 0 < r₁ := by linarith
  have hr₂0 : 0 < r₂ := by linarith
  have hmain := enorm_setAverage_sub_setAverage_rpow_le (μ := μ) hg hp hp' hτ hr₁0 hr₂0 h₁ h₂
  set W := (ENNReal.ofReal ((R / 4) ^ finrank ℝ E) * V)⁻¹ with hWdef
  have hball : ∀ (x : E) (r : ℝ), R / 4 ≤ r → (μ (closedBall x r))⁻¹ ≤ W := fun x r hr => by
    rw [Measure.addHaar_closedBall' μ x (by linarith)]
    refine ENNReal.inv_le_inv.2 ?_
    gcongr
  have hW : W = ENNReal.ofReal (((R / 4) ^ finrank ℝ E)⁻¹) * V⁻¹ := by
    rw [hWdef, ENNReal.mul_inv (Or.inr hVt) (Or.inl ENNReal.ofReal_ne_top),
      ENNReal.ofReal_inv_of_pos (by positivity)]
  have hreal : ((R / 4) ^ finrank ℝ E)⁻¹ * ((R / 4) ^ finrank ℝ E)⁻¹ *
      (2 * R) ^ (n + τ * p.toReal) = K * R ^ (τ * p.toReal - n) := by
    have h4 : ((R / 4) ^ finrank ℝ E)⁻¹ = R ^ (-n) * 4 ^ n := by
      rw [Real.rpow_neg hR.le, Real.rpow_natCast, Real.rpow_natCast, div_pow]
      field_simp
    have h2 : (2 * R) ^ (n + τ * p.toReal) = 2 ^ (n + τ * p.toReal) * R ^ (n + τ * p.toReal) :=
      Real.mul_rpow (by norm_num) hR.le
    have hR1 : R ^ (τ * p.toReal - n) = R ^ (-n) * R ^ (-n) * R ^ (n + τ * p.toReal) := by
      rw [← Real.rpow_add hR, ← Real.rpow_add hR]
      ring_nf
    have h44 : (4 : ℝ) ^ (2 * n) = 4 ^ n * 4 ^ n := by
      rw [two_mul, Real.rpow_add (by norm_num)]
    rw [h4, h2, hR1, hKdef, h44]
    ring
  have hle : ‖⨍ z in closedBall x₁ r₁, g z ∂μ - ⨍ z in closedBall x₂ r₂, g z ∂μ‖ₑ ^ p.toReal ≤
      V⁻¹ * V⁻¹ * ENNReal.ofReal K * ENNReal.ofReal (R ^ (τ * p.toReal - n)) *
        fracDiffENorm μ univ p τ g ^ p.toReal := by
    refine hmain.trans ?_
    calc _ ≤ W * W * ENNReal.ofReal ((2 * R) ^ (n + τ * p.toReal)) *
          fracDiffENorm μ univ p τ g ^ p.toReal := by
          gcongr
          · exact hball _ _ hr₁
          · exact hball _ _ hr₂
      _ = _ := by
          have hE := congrArg ENNReal.ofReal hreal
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((R / 4) ^ finrank ℝ E)⁻¹ *
            ((R / 4) ^ finrank ℝ E)⁻¹), ENNReal.ofReal_mul (by positivity :
            (0 : ℝ) ≤ ((R / 4) ^ finrank ℝ E)⁻¹), ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ K)]
            at hE
          rw [hW, mul_assoc (V⁻¹ * V⁻¹), ← hE]
          ring
  calc ‖⨍ z in closedBall x₁ r₁, g z ∂μ - ⨍ z in closedBall x₂ r₂, g z ∂μ‖ₑ
      = (‖⨍ z in closedBall x₁ r₁, g z ∂μ - ⨍ z in closedBall x₂ r₂, g z ∂μ‖ₑ ^ p.toReal) ^
          p.toReal⁻¹ := (ENNReal.rpow_rpow_inv hq.ne' _).symm
    _ ≤ (V⁻¹ * V⁻¹ * ENNReal.ofReal K * ENNReal.ofReal (R ^ (τ * p.toReal - n)) *
          fracDiffENorm μ univ p τ g ^ p.toReal) ^ p.toReal⁻¹ :=
        ENNReal.rpow_le_rpow hle (inv_nonneg.2 hq.le)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le),
          ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le), ENNReal.rpow_rpow_inv hq.ne',
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.2 hq.le),
          ← Real.rpow_mul hR.le]
        congr 3
        field_simp

/-- **Morrey's embedding for the Gagliardo seminorm on the whole space**: for `1 ≤ p < ∞` and
`τ p > n` there is `C < ∞` with `[g]_{W^{τ-n/p,∞}(E)} ≤ C [g]_{W^{τ,p}(E)}` for every locally
integrable `g : E → G`, i.e. `‖g x - g y‖ ≤ C [g]_{W^{τ,p}(E)} ‖x - y‖^{τ-n/p}` for a.e.
`(x, y)`. -/
theorem exists_fracDiffENorm_top_le_univ (hp : 1 ≤ p) (hp' : p ≠ ∞) (hτn : n < τ * p.toReal) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : E → G, LocallyIntegrable g μ →
      fracDiffENorm μ univ ⊤ (τ - n / p.toReal) g ≤ C * fracDiffENorm μ univ p τ g := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have hτ : 0 ≤ τ := by
    have : 0 ≤ τ * p.toReal := (Nat.cast_nonneg _).trans hτn.le
    exact nonneg_of_mul_nonneg_left this hq
  set α := τ - n / p.toReal with hαdef
  have hα : 0 < α := by
    rw [hαdef, sub_pos, div_lt_iff₀ hq]
    exact hτn
  obtain ⟨C₁, hC₁, hC₁b⟩ := exists_enorm_setAverage_sub_setAverage_le (μ := μ) (G := G) hp hp' hτ
  set ρ : ℝ≥0∞ := ENNReal.ofReal ((1 / 2) ^ α)
  have hρ : ρ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2
      (Real.rpow_lt_one (by norm_num) (by norm_num) hα)
  set C₂ := C₁ * (1 - ρ)⁻¹
  have hC₂ : C₂ ≠ ⊤ := ENNReal.mul_ne_top hC₁ (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hρ).ne')
  refine ⟨2 * C₂ + C₁ * ENNReal.ofReal (2 ^ α), ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC₂, ENNReal.mul_ne_top hC₁ ENNReal.ofReal_ne_top⟩,
    fun g hg => ?_⟩
  set S := fracDiffENorm μ univ p τ g
  -- at Lebesgue points, `g` is close to its averages
  have hL : ∀ᵐ x ∂μ, ∀ r : ℝ, 0 < r →
      edist (g x) (⨍ z in closedBall x r, g z ∂μ) ≤ C₂ * ENNReal.ofReal (r ^ α) * S := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average μ hg 1] with x hx r hr
    set a : ℕ → G := fun N => ⨍ z in closedBall x (r * (1 / 2) ^ N), g z ∂μ with ha
    have hδ : Tendsto (fun N : ℕ => r * (1 / 2 : ℝ) ^ N) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => by
        simp only [mem_Ioi]; positivity⟩
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul r
    have hlim : Tendsto a atTop (𝓝 (g x)) := hx (fun _ => x) _ hδ
      (Eventually.of_forall fun N => mem_closedBall_self (by positivity))
    have hstep : ∀ k : ℕ, edist (a (k + 1)) (a k) ≤ C₁ * ENNReal.ofReal (r ^ α) * S * ρ ^ k :=
      fun k => by
      have hRk : 0 < r * (1 / 2 : ℝ) ^ k := by positivity
      rw [edist_eq_enorm_sub]
      refine (hC₁b g hg x x x _ _ _ hRk (by rw [pow_succ]; linarith) (by linarith)
        (closedBall_subset_closedBall (by rw [pow_succ]; linarith)) subset_rfl).trans_eq ?_
      rw [Real.mul_rpow hr.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
        (by norm_num), mul_comm (k : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
      ring
    have hsum : ∀ N : ℕ, edist (a N) (a 0) ≤
        C₁ * ENNReal.ofReal (r ^ α) * S * ∑ k ∈ Finset.range N, ρ ^ k := fun N => by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, mul_add]
        exact (edist_triangle _ (a N) _).trans (add_le_add (hstep N) ih |>.trans_eq
          (add_comm _ _))
    have hbound : ∀ N : ℕ, edist (a N) (a 0) ≤ C₂ * ENNReal.ofReal (r ^ α) * S := fun N =>
      (hsum N).trans (by
        rw [mul_right_comm C₁ (1 - ρ)⁻¹, mul_right_comm (C₁ * _) (1 - ρ)⁻¹,
          ← ENNReal.tsum_geometric]
        gcongr
        exact ENNReal.sum_le_tsum _)
    have ha0 : a 0 = ⨍ z in closedBall x r, g z ∂μ := by simp [ha]
    rw [← ha0]
    exact le_of_tendsto' (hlim.edist tendsto_const_nhds) hbound
  rw [fracDiffENorm_top_le_iff (hg.aestronglyMeasurable.restrict.fracDiffQuot _ _)]
  have hL' : ∀ᵐ x ∂μ.restrict univ, ∀ r : ℝ, 0 < r →
      edist (g x) (⨍ z in closedBall x r, g z ∂μ) ≤ C₂ * ENNReal.ofReal (r ^ α) * S := by
    rwa [Measure.restrict_univ]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hL',
    Measure.quasiMeasurePreserving_snd.ae hL'] with z h₁ h₂
  obtain ⟨x, y⟩ := z
  simp only at h₁ h₂ ⊢
  rcases eq_or_ne x y with rfl | hxy
  · simp
  set r := ‖x - y‖
  have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hmid : edist (⨍ z in closedBall x r, g z ∂μ) (⨍ z in closedBall y r, g z ∂μ) ≤
      C₁ * ENNReal.ofReal ((2 * r) ^ α) * S := by
    rw [edist_eq_enorm_sub]
    refine hC₁b g hg x y x r r (2 * r) (by positivity) (by linarith) (by linarith)
      (closedBall_subset_closedBall (by linarith)) fun w hw => ?_
    rw [mem_closedBall] at hw ⊢
    calc dist w x ≤ dist w y + dist y x := dist_triangle _ _ _
      _ ≤ r + r := by
          gcongr
          rw [dist_eq_norm, norm_sub_rev]
      _ = 2 * r := by ring
  have hpow : ENNReal.ofReal (r ^ α) = ‖x - y‖ₑ ^ α := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hr]
  rw [← edist_eq_enorm_sub, ← hpow]
  calc edist (g x) (g y) ≤ edist (g x) (⨍ z in closedBall x r, g z ∂μ) +
        edist (⨍ z in closedBall x r, g z ∂μ) (⨍ z in closedBall y r, g z ∂μ) +
        edist (⨍ z in closedBall y r, g z ∂μ) (g y) := edist_triangle4 _ _ _ _
    _ ≤ C₂ * ENNReal.ofReal (r ^ α) * S + C₁ * ENNReal.ofReal ((2 * r) ^ α) * S +
        C₂ * ENNReal.ofReal (r ^ α) * S := by
        gcongr
        · exact h₁ r hr
        · rw [edist_comm]; exact h₂ r hr
    _ = _ := by
        rw [Real.mul_rpow (by norm_num) hr.le, ENNReal.ofReal_mul (by positivity)]
        ring

end Morrey

end PDEResLib
