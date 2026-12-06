import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.OscL8Steps

/-!
# Lemma 8 (the paper's §5)

`lemma8_main` is the statement of `lemma8Core`. With `σ = √ε₁` (small; for large `ε₁` the bound is
trivial, `lemma8_trivial`), `K = 4E₀/σ²`, `γ = σ¹²`, `δ₁ = σ¹⁴/4`:

1. the energy `∫_{t_V}^0 G ≤ E₀` from (9) at level `−1` (`exists_tV`), so the bad times have
   measure `≤ 3σ²/4` (`bad_measure`);
2. a good `t₀ ≤ −1` with `|A(t₀)| ≥ |B*₄|/12` (`exists_t0`);
3. De Giorgi (`Bs_le`): `|B(t)| ≤ C'σ⁵` at good times with `|A(t)| ≥ α`, hence `∫_{B₃} u₊(t)² ≤ η₀/2`
   (`clean_of_good`, `clean_numerics`), and the propagation (`prop_step`, `As_ge`) carries
   `|A| ≥ α` to every good `s ∈ [t₀, 0]` (`time_induction`);
4. `∫∫_{Q*₁} (U − 1)₊² ≤ ∫_{−1}^0 |B(t)| ≤ C₁σ²` (`star_le`), and the trace inequality at level `1`
   with `λ = σ` gives `∫∫_{Q₁} (u − 1)₊² ≤ 2C₁σ + E₀σ` (`cyl_le`).
-/

open MeasureTheory Filter Topology PDEResLib Real
open scoped ENNReal

open PDEResLib.Laplace (poissonExtension)

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ} {Φ : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-- Tonelli on `J × S ⊆ ℝ × ℝᴺ`. -/
theorem lintegral_time_setE {f : ℝ × E → ℝ≥0∞} (hf : Measurable f) (J : Set ℝ) (S : Set E) :
    ∫⁻ t in J, ∫⁻ x in S, f (t, x) = ∫⁻ q in J ×ˢ S, f q := by
  have : (volume : Measure (ℝ × E)).restrict (J ×ˢ S) =
      (volume.restrict J).prod (volume.restrict S) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [this, lintegral_prod _ hf.aemeasurable]

/-- `cyl r = (−r, 0] × B_r`. -/
theorem cyl_eq (r : ℝ) : cyl (N := N) r = Set.Ioc (-r) 0 ×ˢ BMO.cube (0 : E) r := rfl

namespace L8Data

variable (D : L8Data N Φ)

/-- **The energy**: a time `t_V ∈ (−4, −4 + τ)` with `∫_{t_V}^0 G ≤ E₀`. -/
theorem exists_tV {LE : ℝ} (hLE0 : 0 ≤ LE) (hLE : ∀ p, ‖fderiv ℝ (ηE N) p‖ ≤ LE) {τ : ℝ}
    (hτ : 0 < τ) (hτ4 : τ ≤ 4) :
    ∃ tV ∈ Set.Ioo (-4 : ℝ) (-4 + τ), ∫⁻ t in Set.Ioc tV 0, D.Gs t ≤
      ENNReal.ofReal (9 * (volume (BMO.cube (0 : E) 4)).toReal +
        max Φ 0 * (9 * LE ^ 2 * Vtot N) * 4) := by
  have hval := D.energy_step isBoxCutoff_ηE hLE0 hLE (K := -1) le_rfl
  have hsub : Set.Ioo (-4 : ℝ) (-4 + τ) ⊆ Set.Ioo (-4 : ℝ) 0 := Set.Ioo_subset_Ioo le_rfl (by linarith)
  have h' := ae_restrict_of_ae_restrict_of_subset hsub hval
  haveI : (ae (volume.restrict (Set.Ioo (-4 : ℝ) (-4 + τ)))).NeBot :=
    ae_restrict_neBot.2 (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne')
  obtain ⟨tV, hE, hmem⟩ := (h'.and (ae_restrict_mem measurableSet_Ioo)).exists
  refine ⟨tV, hmem, ?_⟩
  have h0 := hE 0 (by have := hmem.2; linarith) le_rfl
  have hb := D.bot_bound isBoxCutoff_ηE (fun p => abs_cutG_le_one _ _ _) (K := -1) le_rfl
    (t := tV) ⟨hmem.1, by have := hmem.2; linarith⟩
  calc ∫⁻ t in Set.Ioc tV 0, D.Gs t ≤ _ := le_self_add
    _ ≤ _ := h0
    _ ≤ ENNReal.ofReal (9 * (volume (BMO.cube (0 : E) 4)).toReal) +
        ENNReal.ofReal (max Φ 0 * (9 * LE ^ 2 * Vtot N) * 4) := by
        have := Vtot_nonneg (N := N)
        have h4 : 0 - tV ≤ 4 := by have := hmem.1; linarith
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by have := Vtot_nonneg (N := N); positivity)]

/-- **The bulk estimate**: `∫∫_{Q*₁} (U − 1)₊² ≤ ∫_{(−1,0]} |B(t)|`. -/
theorem star_le :
    ∫⁻ q in cylStar (N := N) 1, ENNReal.ofReal (max (D.a * ext D.θ q + D.c - 1) 0 ^ 2) ≤
      ∫⁻ t in Set.Ioc (-1 : ℝ) 0, volume (D.sB t) := by
  have hf : Measurable fun q : ℝ × P => ENNReal.ofReal (max (D.a * ext D.θ q + D.c - 1) 0 ^ 2) :=
    (((((measurable_ext D.hθm).const_mul _).add_const _).sub_const _).max
      measurable_const).pow_const 2 |>.ennreal_ofReal
  rw [cylStar_eq, ← lintegral_time_P hf]
  refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
  have ht4 : t ∈ Set.Ioc (-4 : ℝ) 0 := ⟨by linarith [ht.1], ht.2⟩
  rw [← lintegral_indicator_one (D.measurableSet_sB t)]
  refine (setLIntegral_mono' (isOpen_openBox 1 1).measurableSet fun p hp => ?_).trans
    (setLIntegral_le_lintegral _ _)
  have hpΩ : p ∈ Ωb N := ⟨BMO.cube_mono 0 (by linarith [rΩ_ge (N := N)]) hp.1, hp.2.1,
    hp.2.2.trans (by linarith [rΩ_ge (N := N)])⟩
  have h2 : D.U t p ≤ 2 := D.U_le ht4 (Ωb_subset hpΩ)
  change ENNReal.ofReal (max (D.U t p - 1) 0 ^ 2) ≤ _
  rcases le_or_gt 1 (D.U t p) with h1 | h1
  · rw [Set.indicator_of_mem (show p ∈ D.sB t from ⟨hpΩ, h1⟩), Pi.one_apply, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [max_eq_left (by linarith)]; nlinarith
  · rw [max_eq_right (by linarith)]; simp

/-- **The boundary estimate**: `∫∫_{Q₁} (u − 1)₊² ≤ (1 + 1/σ) ∫∫_{Q*₁} (U − 1)₊² + σ ∫_{−1}^0 G`. -/
theorem cyl_le {σ : ℝ} (hσ : 0 < σ) :
    ∫⁻ q in cyl (N := N) 1, ENNReal.ofReal (max (D.a * D.θ q.1 q.2 + D.c - 1) 0 ^ 2) ≤
      ENNReal.ofReal (1 + 1 / σ) *
          (∫⁻ q in cylStar (N := N) 1, ENNReal.ofReal (max (D.a * ext D.θ q + D.c - 1) 0 ^ 2)) +
        ENNReal.ofReal σ * ∫⁻ t in Set.Ioc (-1 : ℝ) 0, D.Gs t := by
  have hfE : Measurable fun q : ℝ × E => ENNReal.ofReal (max (D.a * D.θ q.1 q.2 + D.c - 1) 0 ^ 2) :=
    ((((D.hθm.const_mul _).add_const _).sub_const _).max measurable_const).pow_const 2
      |>.ennreal_ofReal
  have hfP : Measurable fun q : ℝ × P => ENNReal.ofReal (max (D.a * ext D.θ q + D.c - 1) 0 ^ 2) :=
    (((((measurable_ext D.hθm).const_mul _).add_const _).sub_const _).max
      measurable_const).pow_const 2 |>.ennreal_ofReal
  rw [cyl_eq, ← lintegral_time_setE hfE, cylStar_eq, ← lintegral_time_P hfP]
  have hF : Measurable fun t => ∫⁻ p in openBox N 1 1,
      ENNReal.ofReal (max (D.a * ext D.θ (t, p) + D.c - 1) 0 ^ 2) :=
    hfP.lintegral_prod_right'
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (hF.const_mul _)]
  refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
  have h := trace_le_bulk (D.hL2 t) (D.measurable_θt t) D.a D.c 1 (ρ := 1) (h := 1) one_pos hσ
  rw [div_one] at h
  refine h.trans (add_le_add le_rfl ?_)
  gcongr
  calc ∫⁻ p in openBox N 1 1,
        ENNReal.ofReal (gradPart (fun q => D.a * poissonExtension (D.θ t) q + D.c) 1 p)
      ≤ ∫⁻ p in openBox N 1 1, ENNReal.ofReal (truncGradSq (ηE N) (D.U t) (-1) p) := by
        refine setLIntegral_mono' (isOpen_openBox 1 1).measurableSet fun p hp => ?_
        have hpΩ : p ∈ Ωb N := ⟨BMO.cube_mono 0 (by linarith [rΩ_ge (N := N)]) hp.1, hp.2.1,
          hp.2.2.trans (by linarith [rΩ_ge (N := N)])⟩
        rw [truncGradSq_ηE hpΩ]
        exact ENNReal.ofReal_le_ofReal (gradPart_mono (by norm_num) p)
    _ ≤ D.Gs t := lintegral_mono_set (openBox_subset_upperHalfSpace _ _)

/-- **The trivial bound**: the left-hand side of Lemma 8 is at most `2 · 2ᴺ`. -/
theorem lemma8_trivial :
    (∫⁻ q in cyl (N := N) 1, ENNReal.ofReal (max (D.a * D.θ q.1 q.2 + D.c - 1) 0 ^ 2)) +
        (∫⁻ q in cylStar (N := N) 1, ENNReal.ofReal (max (D.a * ext D.θ q + D.c - 1) 0 ^ 2)) ≤
      ENNReal.ofReal (2 * 2 ^ N) := by
  have hfE : Measurable fun q : ℝ × E => ENNReal.ofReal (max (D.a * D.θ q.1 q.2 + D.c - 1) 0 ^ 2) :=
    ((((D.hθm.const_mul _).add_const _).sub_const _).max measurable_const).pow_const 2
      |>.ennreal_ofReal
  have h1 : ∫⁻ q in cyl (N := N) 1, ENNReal.ofReal (max (D.a * D.θ q.1 q.2 + D.c - 1) 0 ^ 2) ≤
      ENNReal.ofReal (2 ^ N) := by
    rw [cyl_eq, ← lintegral_time_setE hfE]
    calc ∫⁻ t in Set.Ioc (-1 : ℝ) 0, ∫⁻ x in BMO.cube (0 : E) 1,
          ENNReal.ofReal (max (D.a * D.θ (t, x).1 (t, x).2 + D.c - 1) 0 ^ 2)
        ≤ ∫⁻ t in Set.Ioc (-1 : ℝ) 0, ∫⁻ x in BMO.cube (0 : E) 1, 1 := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
          have ht4 : t ∈ Set.Ioc (-4 : ℝ) 0 := ⟨by linarith [ht.1], ht.2⟩
          refine setLIntegral_mono_ae (by fun_prop) ?_
          filter_upwards [D.u_le' ht4] with x hx hx1
          have hu := hx (BMO.cube_mono 0 (by norm_num) hx1)
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          change max (D.u t x - 1) 0 ^ 2 ≤ 1
          rcases le_total (D.u t x) 1 with h | h
          · rw [max_eq_right (by linarith)]; norm_num
          · rw [max_eq_left (by linarith)]; nlinarith
      _ = ENNReal.ofReal (2 ^ N) := by
          simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
            one_mul, Real.volume_Ioc, BMO.volume_cube _ (zero_le_one' ℝ)]
          rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have h2 : ∫⁻ q in cylStar (N := N) 1, ENNReal.ofReal (max (D.a * ext D.θ q + D.c - 1) 0 ^ 2) ≤
      ENNReal.ofReal (2 ^ N) := by
    calc ∫⁻ q in cylStar (N := N) 1, ENNReal.ofReal (max (D.a * ext D.θ q + D.c - 1) 0 ^ 2)
        ≤ ∫⁻ q in cylStar (N := N) 1, 1 := by
          refine setLIntegral_mono' (measurableSet_cylStar 1) fun q hq => ?_
          rw [cylStar_eq] at hq
          have hU := D.U_le (t := q.1) ⟨by linarith [hq.1.1], hq.1.2⟩ (p := q.2)
            ⟨BMO.cube_mono 0 (by norm_num) hq.2.1, hq.2.2.1, hq.2.2.2.trans (by norm_num)⟩
          change ENNReal.ofReal (max (D.U q.1 q.2 - 1) 0 ^ 2) ≤ 1
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rcases le_total (D.U q.1 q.2) 1 with h | h
          · rw [max_eq_right (by linarith)]; norm_num
          · rw [max_eq_left (by linarith)]; nlinarith
      _ = ENNReal.ofReal (2 ^ N) := by
          rw [setLIntegral_const, one_mul, cylStar_eq, Measure.volume_eq_prod, Measure.prod_prod,
            Real.volume_Ioc, volume_openBox 1 1 (by norm_num) (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  calc _ ≤ ENNReal.ofReal (2 ^ N) + ENNReal.ofReal (2 ^ N) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * 2 ^ N) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end L8Data

/-- **The numerics of the clean step**: with `K = 4E₀/σ²`, `γ = σ¹²`, `b = C'σ⁵`,
`λ = η₀σ²/(16E₀)` and `C''(4C' + 1)σ ≤ η₀/4`, `C'' = 1 + 16E₀/η₀`:
`(1 + 1/λ)(4b + γ) + λK ≤ η₀/2`. -/
theorem clean_numerics {E₀ η₀ C' σ : ℝ} (hE₀ : 0 < E₀) (hη₀ : 0 < η₀) (hC' : 0 ≤ C')
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hsmall : (1 + 16 * E₀ / η₀) * (4 * C' + 1) * σ ≤ η₀ / 4) :
    (1 + 1 / (η₀ * σ ^ 2 / (16 * E₀))) * (4 * (C' * σ ^ 5) + σ ^ 12) +
      η₀ * σ ^ 2 / (16 * E₀) * (4 * E₀ / σ ^ 2) ≤ η₀ / 2 := by
  have e1 : η₀ * σ ^ 2 / (16 * E₀) * (4 * E₀ / σ ^ 2) = η₀ / 4 := by field_simp; ring
  have e2 : 1 + 1 / (η₀ * σ ^ 2 / (16 * E₀)) = 1 + 16 * E₀ / (η₀ * σ ^ 2) := by
    rw [one_div_div]
  rw [e1, e2]
  have hσ2 : σ ^ 2 ≤ 1 := pow_le_one₀ hσ.le hσ1
  have h12 : σ ^ 12 ≤ σ ^ 5 := pow_le_pow_of_le_one hσ.le hσ1 (by norm_num)
  have hA : 1 + 16 * E₀ / (η₀ * σ ^ 2) ≤ (1 + 16 * E₀ / η₀) / σ ^ 2 := by
    rw [le_div_iff₀ (by positivity), add_mul, one_mul,
      show 16 * E₀ / (η₀ * σ ^ 2) * σ ^ 2 = 16 * E₀ / η₀ by field_simp]
    linarith
  have hB : 4 * (C' * σ ^ 5) + σ ^ 12 ≤ (4 * C' + 1) * σ ^ 5 := by nlinarith
  have hpos : 0 ≤ 1 + 16 * E₀ / (η₀ * σ ^ 2) := by positivity
  calc (1 + 16 * E₀ / (η₀ * σ ^ 2)) * (4 * (C' * σ ^ 5) + σ ^ 12) + η₀ / 4
      ≤ (1 + 16 * E₀ / η₀) / σ ^ 2 * ((4 * C' + 1) * σ ^ 5) + η₀ / 4 := by
        gcongr
    _ = (1 + 16 * E₀ / η₀) * (4 * C' + 1) * σ * σ ^ 2 + η₀ / 4 := by field_simp
    _ ≤ (1 + 16 * E₀ / η₀) * (4 * C' + 1) * σ * 1 + η₀ / 4 := by
        gcongr
    _ ≤ η₀ / 2 := by linarith

namespace L8Data

variable (D : L8Data N Φ)

/-- **Step 4 of Lemma 8**: if the bad times have measure `≤ 3σ²/4`, `|B(t)| ≤ b = C'σ⁵` at the good
times of `(−1, 0]` and `∫_{−1}^0 G ≤ E₀`, then the left-hand side of Lemma 8 is at most
`(1 + 1/σ) C₁σ² + σE₀ + C₁σ²`, `C₁ = |B*₄| + C'`. -/
theorem final_estimate {tV K γ LP σ C' E₀ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC' : 0 ≤ C')
    (hE₀ : 0 ≤ E₀)
    (hbad : volume {t | t ∈ Set.Ioc (-4 : ℝ) 0 ∧ ¬ D.Good tV K γ LP t} ≤
      ENNReal.ofReal (3 * σ ^ 2 / 4))
    (hBfin : ∀ t ∈ Set.Ioc (-1 : ℝ) 0, D.Good tV K γ LP t →
      volume (D.sB t) ≤ ENNReal.ofReal (C' * σ ^ 5))
    (hGint : ∫⁻ t in Set.Ioc (-1 : ℝ) 0, D.Gs t ≤ ENNReal.ofReal E₀) :
    (∫⁻ q in cyl (N := N) 1, ENNReal.ofReal (max (D.a * D.θ q.1 q.2 + D.c - 1) 0 ^ 2)) +
        (∫⁻ q in cylStar (N := N) 1, ENNReal.ofReal (max (D.a * ext D.θ q + D.c - 1) 0 ^ 2)) ≤
      ENNReal.ofReal ((1 + 1 / σ) * ((8 ^ N * 4 + C') * σ ^ 2) + σ * E₀ +
        (8 ^ N * 4 + C') * σ ^ 2) := by
  set V4 : ℝ := 8 ^ N * 4
  have hV4 : 0 < V4 := by positivity
  set b := C' * σ ^ 5
  have hb : 0 ≤ b := by positivity
  have hstar : ∫⁻ q in cylStar (N := N) 1, ENNReal.ofReal (max (D.a * ext D.θ q + D.c - 1) 0 ^ 2) ≤
      ENNReal.ofReal ((V4 + C') * σ ^ 2) := by
    refine (D.star_le).trans ?_
    set bad := {t | t ∈ Set.Ioc (-4 : ℝ) 0 ∧ ¬ D.Good tV K γ LP t}
    have hpt : ∀ t ∈ Set.Ioc (-1 : ℝ) 0, volume (D.sB t) ≤
        bad.indicator (fun _ => ENNReal.ofReal V4) t + ENNReal.ofReal b := by
      intro t ht
      by_cases hg : D.Good tV K γ LP t
      · exact (hBfin t ht hg).trans le_add_self
      · have hbt : t ∈ bad := ⟨⟨by linarith [ht.1], ht.2⟩, hg⟩
        rw [Set.indicator_of_mem hbt]
        refine le_trans ?_ le_self_add
        rw [← volume_openBox_four]
        exact D.volume_sB_le t
    calc ∫⁻ t in Set.Ioc (-1 : ℝ) 0, volume (D.sB t)
        ≤ ∫⁻ t in Set.Ioc (-1 : ℝ) 0, (bad.indicator (fun _ => ENNReal.ofReal V4) t +
            ENNReal.ofReal b) := setLIntegral_mono' measurableSet_Ioc hpt
      _ = (∫⁻ t in Set.Ioc (-1 : ℝ) 0, bad.indicator (fun _ => ENNReal.ofReal V4) t) +
            ENNReal.ofReal b * volume (Set.Ioc (-1 : ℝ) 0) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ ENNReal.ofReal V4 * ENNReal.ofReal (3 * σ ^ 2 / 4) + ENNReal.ofReal b * 1 := by
          gcongr
          · exact (lintegral_indicator_const_le _ _).trans
              (mul_le_mul' le_rfl ((Measure.le_iff'.1 Measure.restrict_le_self _).trans hbad))
          · rw [Real.volume_Ioc]; norm_num
      _ ≤ ENNReal.ofReal ((V4 + C') * σ ^ 2) := by
          rw [mul_one, ← ENNReal.ofReal_mul hV4.le, ← ENNReal.ofReal_add (by positivity) hb]
          refine ENNReal.ofReal_le_ofReal ?_
          have h52 : σ ^ 5 ≤ σ ^ 2 := pow_le_pow_of_le_one hσ.le hσ1 (by norm_num)
          nlinarith [mul_le_mul_of_nonneg_left h52 hC']
  calc (∫⁻ q in cyl (N := N) 1, ENNReal.ofReal (max (D.a * D.θ q.1 q.2 + D.c - 1) 0 ^ 2)) +
        (∫⁻ q in cylStar (N := N) 1, ENNReal.ofReal (max (D.a * ext D.θ q + D.c - 1) 0 ^ 2))
      ≤ (ENNReal.ofReal (1 + 1 / σ) * ENNReal.ofReal ((V4 + C') * σ ^ 2) +
          ENNReal.ofReal σ * ENNReal.ofReal E₀) + ENNReal.ofReal ((V4 + C') * σ ^ 2) := by
        refine add_le_add ((D.cyl_le hσ).trans ?_) hstar
        gcongr
    _ = _ := by
        simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]

end L8Data

/-! ### Lemma 8 -/

variable (N) in
/-- **Lemma 8 for `u = aθ + c`** (the statement of `lemma8Core`). -/
theorem lemma8_main (hN : 2 ≤ N) (Φ : ℝ) :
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
        ENNReal.ofReal (C * Real.sqrt ε₁) := by
  have hN0 : 0 < N := by omega
  -- the constants (independent of `ε₁`)
  obtain ⟨CD, hCD0, hCD⟩ := dg_step (Φ := Φ) hN
  obtain ⟨sR, η₀, hsR0, hsR1, hη₀, hreg⟩ := exists_region (Φ := Φ) hN0
  obtain ⟨LP, hLP0, hLP⟩ := exists_fderiv_bound (isBoxCutoff_ηP (N := N))
  obtain ⟨LE, hLE0, hLE⟩ := exists_fderiv_bound (isBoxCutoff_ηE (N := N))
  have hVt := Vtot_nonneg (N := N)
  obtain ⟨E₁, hE₁def⟩ : ∃ E₁ : ℝ, E₁ = 9 * (volume (BMO.cube (0 : E) 4)).toReal +
      max Φ 0 * (9 * LE ^ 2 * Vtot N) * 4 := ⟨_, rfl⟩
  have hE₁ : 0 ≤ E₁ := by rw [hE₁def]; positivity
  obtain ⟨E₀, hE₀def⟩ : ∃ E₀ : ℝ, E₀ = E₁ + 1 := ⟨_, rfl⟩
  have hE₀ : 0 < E₀ := by rw [hE₀def]; linarith
  obtain ⟨V4, hV4def⟩ : ∃ V4 : ℝ, V4 = 8 ^ N * 4 := ⟨_, rfl⟩
  have hV4 : 0 < V4 := by rw [hV4def]; positivity
  obtain ⟨m₀, hm₀def⟩ : ∃ m₀ : ℝ, m₀ = (volume (regR N sR)).toReal := ⟨_, rfl⟩
  have hm₀ : 0 < m₀ := by
    rw [hm₀def]; exact ENNReal.toReal_pos (volume_regR_pos hsR0).ne' (volume_regR_ne_top _)
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = min (V4 / 12) (m₀ / 2) := ⟨_, rfl⟩
  have hα : 0 < α := by rw [hαdef]; exact lt_min (by positivity) (by positivity)
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = max Φ 0 * (9 * LP ^ 2 * Vtot N) := ⟨_, rfl⟩
  have hX : 0 ≤ X := by rw [hXdef]; positivity
  obtain ⟨δs, hδsdef⟩ : ∃ δs : ℝ, δs = η₀ / 2 / (X + 1) := ⟨_, rfl⟩
  have hδs : 0 < δs := by rw [hδsdef]; positivity
  obtain ⟨C', hC'def⟩ : ∃ C' : ℝ, C' = CD * (2 * √E₀) / α := ⟨_, rfl⟩
  have hC' : 0 ≤ C' := by rw [hC'def]; positivity
  obtain ⟨C'', hC''def⟩ : ∃ C'' : ℝ, C'' = 1 + 16 * E₀ / η₀ := ⟨_, rfl⟩
  have hC'' : 0 < C'' := by rw [hC''def]; positivity
  obtain ⟨σs, hσsdef⟩ : ∃ σs : ℝ, σs = min (1 / 2) (min (√(min (1 / 8) (δs / 4)))
      (min (√(m₀ / 2)) (η₀ / (4 * (C'' * (4 * C' + 1)))))) := ⟨_, rfl⟩
  have hσs : 0 < σs := by
    rw [hσsdef]
    refine lt_min (by norm_num) (lt_min (Real.sqrt_pos.2 (lt_min (by norm_num) (by positivity)))
      (lt_min (Real.sqrt_pos.2 (by positivity)) (by positivity)))
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : ℝ, C₁ = V4 + C' := ⟨_, rfl⟩
  have hC₁ : 0 ≤ C₁ := by rw [hC₁def]; linarith
  refine ⟨max (3 * C₁ + E₀) (2 * 2 ^ N / σs) + 1, by positivity, fun ε₁ hε₁ => ?_⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = min (√ε₁) σs := ⟨_, rfl⟩
  have hσ : 0 < σ := by rw [hσdef]; exact lt_min (Real.sqrt_pos.2 hε₁) hσs
  refine ⟨σ ^ 14 / 4, by positivity, fun a c ha θ hθm hL2 hE hle hhalf hsmallC => ?_⟩
  obtain ⟨D, rfl, rfl, rfl⟩ : ∃ D : L8Data N Φ, D.a = a ∧ D.c = c ∧ D.θ = θ :=
    ⟨⟨a, c, θ, ha, hθm, hL2, hE, hle⟩, rfl, rfl, rfl⟩
  -- the trivial case `ε₁ ≥ σ*²`
  by_cases hbig : σs ≤ √ε₁
  · refine (D.lemma8_trivial).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 2 * 2 ^ N / σs * σs ≤ 2 * 2 ^ N / σs * √ε₁ :=
      mul_le_mul_of_nonneg_left hbig (by positivity)
    rw [div_mul_cancel₀ _ hσs.ne'] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    linarith [le_max_right (3 * C₁ + E₀) (2 * 2 ^ N / σs)]
  push Not at hbig
  have hσeq : σ = √ε₁ := by rw [hσdef]; exact min_eq_left hbig.le
  -- the size conditions on `σ`
  have hσσs : σ ≤ σs := by rw [hσdef]; exact min_le_right _ _
  have hσ1 : σ ≤ 1 / 2 := hσσs.trans (by rw [hσsdef]; exact min_le_left _ _)
  have hσa : σ ≤ √(min (1 / 8) (δs / 4)) :=
    hσσs.trans (by rw [hσsdef]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hσb : σ ≤ √(m₀ / 2) :=
    hσσs.trans (by rw [hσsdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hσc : σ ≤ η₀ / (4 * (C'' * (4 * C' + 1))) :=
    hσσs.trans (by rw [hσsdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  have hσ2 : σ ^ 2 ≤ min (1 / 8) (δs / 4) := by
    rw [← Real.sq_sqrt (le_min (by norm_num) (by positivity) : (0 : ℝ) ≤ min (1 / 8) (δs / 4))]
    exact pow_le_pow_left₀ hσ.le hσa 2
  have hσ2a : σ ^ 2 ≤ 1 / 8 := hσ2.trans (min_le_left _ _)
  have hσ2b : σ ^ 2 ≤ δs / 4 := hσ2.trans (min_le_right _ _)
  have hσ3 : σ ^ 2 ≤ m₀ / 2 := by
    rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m₀ / 2)]
    exact pow_le_pow_left₀ hσ.le hσb 2
  have hσ4 : C'' * (4 * C' + 1) * σ ≤ η₀ / 4 := by
    rw [le_div_iff₀ (by positivity)] at hσc
    calc C'' * (4 * C' + 1) * σ = σ * (4 * (C'' * (4 * C' + 1))) / 4 := by ring
      _ ≤ η₀ / 4 := by linarith
  have hσle1 : σ ≤ 1 := by linarith
  -- the `ε₁`-dependent parameters
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 4 * E₀ / σ ^ 2 := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKdef]; positivity
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = σ ^ 12 := ⟨_, rfl⟩
  have hγ : 0 < γ := by rw [hγdef]; positivity
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = η₀ * σ ^ 2 / (16 * E₀) := ⟨_, rfl⟩
  have hlam : 0 < lam := by rw [hlamdef]; positivity
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = C' * σ ^ 5 := ⟨_, rfl⟩
  have hb : 0 ≤ b := by rw [hbdef]; positivity
  have hγm : γ ≤ m₀ / 2 := by
    rw [hγdef]; exact (pow_le_pow_of_le_one hσ.le hσle1 (by norm_num : 2 ≤ 12)).trans hσ3
  -- 1. the energy and the bad times
  obtain ⟨tV, htV, hG⟩ := D.exists_tV hLE0 hLE (τ := σ ^ 2 / 4) (by positivity) (by linarith [hσ2a])
  rw [← hE₁def] at hG
  have hG0 : ∫⁻ t in Set.Ioc tV 0, D.Gs t ≤ ENNReal.ofReal E₀ :=
    hG.trans (ENNReal.ofReal_le_ofReal (by rw [hE₀def]; linarith))
  have hval := D.energy_step isBoxCutoff_ηP hLP0 hLP (K := 0) (by norm_num)
  have hbad : volume {t | t ∈ Set.Ioc (-4 : ℝ) 0 ∧ ¬ D.Good tV K γ LP t} ≤
      ENNReal.ofReal (3 * σ ^ 2 / 4) := by
    refine (D.bad_measure htV.1 (by linarith [htV.2]) hK hγ hG0 hsmallC hval).trans ?_
    have e2 : E₀ / K = σ ^ 2 / 4 := by rw [hKdef]; field_simp
    have e3 : σ ^ 14 / 4 / γ = σ ^ 2 / 4 := by rw [hγdef]; field_simp
    have h1 := htV.1
    rw [e2, e3, ← ENNReal.ofReal_add (by linarith) (by positivity),
      ← ENNReal.ofReal_add (by have := sq_nonneg σ; linarith) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith [htV.2])
  -- 2. De Giorgi and the clean step at good times
  have hgood4 : ∀ t, D.Good tV K γ LP t → t ∈ Set.Ioc (-4 : ℝ) 0 := fun t hg =>
    ⟨htV.1.trans hg.1.1, hg.1.2.le⟩
  have hBs : ∀ t, D.Good tV K γ LP t → ENNReal.ofReal α ≤ volume (D.sA t) →
      volume (D.sB t) ≤ ENNReal.ofReal b := by
    intro t hg hA
    refine (D.Bs_le hCD hCD0.le (hgood4 t hg) hK.le hγ.le hα hg.2.1 hg.2.2.1 hA).trans_eq ?_
    congr 1
    have hsK : √K = 2 * √E₀ / σ := by
      rw [hKdef, Real.sqrt_div' _ (sq_nonneg σ), Real.sqrt_sq hσ.le, Real.sqrt_mul' _ hE₀.le,
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hsγ : √γ = σ ^ 6 := by
      rw [hγdef, show σ ^ 12 = (σ ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [hsK, hsγ, hbdef, hC'def]
    field_simp
  have hClean : ∀ t, D.Good tV K γ LP t → volume (D.sB t) ≤ ENNReal.ofReal b →
      ∫⁻ x in BMO.cube (0 : E) 3, ENNReal.ofReal (max (D.u t x) 0 ^ 2) ≤
        ENNReal.ofReal (η₀ / 2) := by
    intro t hg hB
    refine (D.clean_of_good (hgood4 t hg) hb hγ.le hK.le hlam hB hg.2.2.1 hg.2.1).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hlamdef, hbdef, hγdef, hKdef]
    exact clean_numerics hE₀ hη₀ hC' hσ hσle1 (by rw [← hC''def]; exact hσ4)
  -- 3. the starting time and the propagation
  obtain ⟨t₀, ht₀, hg₀, hA₀⟩ := D.exists_t0 hbad (by positivity) (by linarith [hσ2a]) hhalf
  rw [← hV4def] at hA₀
  have hα₀ : ENNReal.ofReal α ≤ volume (D.sA t₀) :=
    (ENNReal.ofReal_le_ofReal (by rw [hαdef]; exact min_le_left _ _)).trans hA₀
  have hind := time_induction (good := D.Good tV K γ LP)
    (cl := fun s => ENNReal.ofReal α ≤ volume (D.sA s) ∧
      ∫⁻ x in BMO.cube (0 : E) 3, ENNReal.ofReal (max (D.u s x) 0 ^ 2) ≤ ENNReal.ofReal (η₀ / 2))
    (t₀ := t₀) (δ := δs) (β := 3 * σ ^ 2 / 4) hδs (by linarith) hg₀
    ⟨hα₀, hClean t₀ hg₀ (hBs t₀ hg₀ hα₀)⟩
    (fun a' b' ha' hb' hab' => D.exists_good hbad (by positivity) (by linarith [ht₀.1]) hb' hab')
    (fun τ s hτ hcτ hs hτs hsδ => by
      have hs4 := hgood4 s hs
      have h1 := D.prop_step hτ.2.2.2 hcτ.2 hη₀.le hτs hs.1.2.le (by
        rw [← hXdef]
        have : s - τ ≤ δs := by linarith
        calc X * (s - τ) ≤ X * δs := mul_le_mul_of_nonneg_left this hX
          _ ≤ (X + 1) * δs := by linarith
          _ = η₀ / 2 := by rw [hδsdef]; field_simp)
      have hA := D.As_ge hsR0 hsR1 hreg hs4 h1 hs.2.2.1 (by rw [← hm₀def]; exact hγm)
      rw [← hm₀def] at hA
      have hA' : ENNReal.ofReal α ≤ volume (D.sA s) :=
        (ENNReal.ofReal_le_ofReal (by rw [hαdef]; exact min_le_right _ _)).trans hA
      exact ⟨hA', hClean s hs (hBs s hs hA')⟩)
  -- 4. the final estimates
  have hBfin : ∀ t ∈ Set.Ioc (-1 : ℝ) 0, D.Good tV K γ LP t → volume (D.sB t) ≤ ENNReal.ofReal b :=
    fun t ht hg => hBs t hg (hind t hg (by linarith [ht₀.2, ht.1]) hg.1.2.le).1
  have hGint : ∫⁻ t in Set.Ioc (-1 : ℝ) 0, D.Gs t ≤ ENNReal.ofReal E₀ :=
    (lintegral_mono_set (Set.Ioc_subset_Ioc_left (by linarith [htV.2, hσ2a]))).trans hG0
  refine (D.final_estimate hσ hσle1 hC' hE₀.le hbad (fun t ht hg => by rw [← hbdef]; exact hBfin t ht hg)
    hGint).trans ?_
  rw [← hV4def, ← hC₁def]
  calc ENNReal.ofReal ((1 + 1 / σ) * (C₁ * σ ^ 2) + σ * E₀ + C₁ * σ ^ 2)
      = ENNReal.ofReal ((1 + 1 / σ) * (C₁ * σ ^ 2) + σ * E₀ + C₁ * σ ^ 2) := rfl
    _ ≤ ENNReal.ofReal ((max (3 * C₁ + E₀) (2 * 2 ^ N / σs) + 1) * √ε₁) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← hσeq]
        have e : (1 + 1 / σ) * (C₁ * σ ^ 2) + σ * E₀ + C₁ * σ ^ 2 =
            (2 * C₁ * σ + C₁ + E₀) * σ := by field_simp; ring
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ hσ.le
        have := le_max_left (3 * C₁ + E₀) (2 * 2 ^ N / σs)
        have := mul_le_mul_of_nonneg_left hσ1 hC₁
        linarith

end CaffarelliVasseur2010
