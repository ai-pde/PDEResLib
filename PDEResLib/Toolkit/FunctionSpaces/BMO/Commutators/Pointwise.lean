import PDEResLib.Toolkit.FunctionSpaces.BMO.CalderonZygmund
import PDEResLib.Toolkit.FunctionSpaces.BMO.JohnNirenberg
import PDEResLib.Toolkit.FunctionSpaces.BMO.VMO.Basic
import PDEResLib.Toolkit.FunctionSpaces.BMO.Commutators.SharpMaximal

/-!
# The sharp maximal function of a commutator

For a Calderón–Zygmund convolution operator `T f = K ∗ f` and a function `b`, the commutator is
`[b, T] f = b T f - T (b f)`. For `b ∈ BMO` its sharp maximal function is bounded pointwise by
`C ‖b‖_BMO (M_s (T f) + M_s f)` for every `s > 1`, where `M_s g = (M |g|ˢ)^{1/s}` and `M` is the
Hardy–Littlewood maximal function.

## Main definitions

* `BMO.powMaximal s g`: the maximal function `(M gˢ)^{1/s}`.

## Main results

* `BMO.exists_lintegral_sub_average_rpow_le`: the `L^q` oscillation of `b` on the cube `2ᵏ Q` around
  its mean on `Q` grows at most linearly in `k`;
* `BMO.exists_lintegral_mul_rpow_le`: the Hölder estimate for `(b - b_Q) g` on `2ᵏ Q`;
* `BMO.exists_lintegral_far_le`: the part of the kernel away from the cube;
-/

open MeasureTheory Set Filter Topology ConvolutionL2
open scoped ENNReal NNReal FourierTransform

noncomputable section

namespace BMO

variable {n : ℕ}

/-! ### Oscillation on dilated cubes -/

/-- The means of a `BMO` function on `Q` and `2ᵏ Q` differ by at most `2ⁿ k ‖b‖`. -/
theorem eNorm_average_sub_average_two_pow_le {b : EuclideanSpace ℝ (Fin n) → ℂ} (hb : MemBMO b)
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ‖(⨍ y in cube c R, b y) - ⨍ y in cube c (2 ^ k * R), b y‖ₑ ≤ k * (2 ^ n * seminorm b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hRk : 0 < 2 ^ k * R := by positivity
    have hRk' : 0 < 2 ^ (k + 1) * R := by positivity
    have hsub : cube c (2 ^ k * R) ⊆ cube c (2 ^ (k + 1) * R) :=
      cube_mono c (by gcongr <;> simp)
    have h1 := enorm_setAverage_sub_le hsub (volume_cube_pos c hRk).ne' (volume_cube_ne_top c _)
      (hb.integrableOn_cube c _)
    have hvol : volume (cube c (2 ^ (k + 1) * R)) = 2 ^ n * volume (cube c (2 ^ k * R)) := by
      rw [pow_succ', mul_assoc, volume_cube_mul c c zero_le_two hRk.le, ENNReal.ofReal_ofNat]
    have h2 : (volume (cube c (2 ^ k * R)))⁻¹ * (volume (cube c (2 ^ (k + 1) * R)) *
        meanOsc b (cube c (2 ^ (k + 1) * R))) ≤ 2 ^ n * seminorm b := by
      calc _ = 2 ^ n * ((volume (cube c (2 ^ k * R)))⁻¹ * volume (cube c (2 ^ k * R))) *
            meanOsc b (cube c (2 ^ (k + 1) * R)) := by rw [hvol]; ring
        _ = 2 ^ n * meanOsc b (cube c (2 ^ (k + 1) * R)) := by
            rw [ENNReal.inv_mul_cancel (volume_cube_pos c hRk).ne' (volume_cube_ne_top c _),
              mul_one]
        _ ≤ _ := by gcongr; exact meanOsc_le_seminormOn hRk' (subset_univ _)
    calc _ = ‖((⨍ y in cube c R, b y) - ⨍ y in cube c (2 ^ k * R), b y) +
          ((⨍ y in cube c (2 ^ k * R), b y) - ⨍ y in cube c (2 ^ (k + 1) * R), b y)‖ₑ := by
          rw [sub_add_sub_cancel]
      _ ≤ _ := eNorm_add_le _ _
      _ ≤ k * (2 ^ n * seminorm b) + 2 ^ n * seminorm b := add_le_add ih (h1.trans h2)
      _ = _ := by push_cast; ring

/-- **Oscillation on dilated cubes**: `∫_{2ᵏQ} |b - b_Q|^q ≤ C ((k + 1) ‖b‖)^q |2ᵏQ|`. -/
theorem exists_lintegral_sub_average_rpow_le (n : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (b : EuclideanSpace ℝ (Fin n) → ℂ), MemBMO b →
      ∀ (c : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R → ∀ k : ℕ,
        ∫⁻ x in cube c (2 ^ k * R), ‖b x - ⨍ y in cube c R, b y‖ₑ ^ q ≤
          C * ((k + 1) * seminorm b) ^ q * volume (cube c (2 ^ k * R)) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨A, -, hA⟩ := laverage_rpow_le (F := ℂ) n hq0
  refine ⟨2 ^ (q - 1) * (ENNReal.ofReal A ^ q + (2 ^ n) ^ q), ?_, fun b hb c R hR k ↦ ?_⟩
  · refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by finiteness))
      (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) <;>
    exact ENNReal.rpow_ne_top_of_nonneg hq0.le (by finiteness)
  set Q := cube c (2 ^ k * R)
  have hRk : 0 < 2 ^ k * R := by positivity
  have hV0 : volume Q ≠ 0 := (volume_cube_pos c hRk).ne'
  have hVt : volume Q ≠ ⊤ := volume_cube_ne_top c _
  set S := seminorm b
  set a := ⨍ y in Q, b y
  have h1 : ∫⁻ x in Q, ‖b x - a‖ₑ ^ q ≤ (ENNReal.ofReal A * S) ^ q * volume Q := by
    have h2 := hA b c _ hRk ⟨fun c' r' _ _ ↦ hb.integrableOn_cube c' r',
      (seminormOn_mono (subset_univ _)).trans_lt hb.seminormOn_lt_top⟩
    have h3 : (⨍⁻ x in Q, ‖b x - a‖ₑ ^ q ∂volume) ≤ (ENNReal.ofReal A * S) ^ q := by
      have h4 := ENNReal.rpow_le_rpow (h2.trans (mul_le_mul_right
        (seminormOn_mono (f := b) (subset_univ Q)) _)) hq0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at h4
    rw [setLAverage_eq] at h3
    exact (ENNReal.div_le_iff hV0 hVt).1 h3
  have h2 : ‖a - ⨍ y in cube c R, b y‖ₑ ≤ k * (2 ^ n * S) := by
    rw [← eNorm_neg, neg_sub]
    exact eNorm_average_sub_average_two_pow_le hb c hR k
  calc ∫⁻ x in Q, ‖b x - ⨍ y in cube c R, b y‖ₑ ^ q
      ≤ ∫⁻ x in Q, 2 ^ (q - 1) * (‖b x - a‖ₑ ^ q + (k * (2 ^ n * S)) ^ q) := by
        refine lintegral_mono fun x ↦ ?_
        refine le_trans ?_ (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq)
        gcongr
        calc _ = ‖(b x - a) + (a - ⨍ y in cube c R, b y)‖ₑ := by rw [sub_add_sub_cancel]
          _ ≤ _ := (eNorm_add_le _ _).trans (by gcongr)
    _ = 2 ^ (q - 1) * ((∫⁻ x in Q, ‖b x - a‖ₑ ^ q) + (k * (2 ^ n * S)) ^ q * volume Q) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by finiteness)),
          lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ 2 ^ (q - 1) * ((ENNReal.ofReal A * ((k + 1) * S)) ^ q * volume Q +
          (2 ^ n * ((k + 1) * S)) ^ q * volume Q) := by
        gcongr 2 ^ (q - 1) * (?_ + ?_)
        · refine h1.trans ?_
          gcongr
          exact le_mul_of_one_le_left zero_le le_add_self
        · gcongr ?_ ^ q * _
          calc (k : ℝ≥0∞) * (2 ^ n * S) = 2 ^ n * (k * S) := by ring
            _ ≤ _ := by gcongr; exact le_self_add
    _ = _ := by
        generalize ((k : ℝ≥0∞) + 1) * S = σ
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
        ring

/-! ### The maximal function of a power -/

/-- The maximal function `M_s g = (M gˢ)^{1/s}`. -/
def powMaximal (s : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    ℝ≥0∞ :=
  PDEResLib.maximalFunction volume (fun y ↦ g y ^ s) x ^ (1 / s)

/-- The mean over a cube is bounded by the maximal function at every point of the cube. -/
theorem lintegral_cube_le_maximalFunction (h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    {c x : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R) (hx : x ∈ cube c R) :
    ∫⁻ y in cube c R, h y ≤ ENNReal.ofReal ((2 * n + 1) ^ n) * volume (cube c R) *
      PDEResLib.maximalFunction volume h x := by
  have hr : 0 < (2 * n + 1) * R := by positivity
  have hsub : cube c R ⊆ Metric.ball x ((2 * n + 1) * R) := fun y hy ↦ by
    rw [Metric.mem_ball]
    have h1 := norm_sub_le_of_mem_cube hR.le hx
    have h2 := norm_sub_le_of_mem_cube hR.le hy
    rw [← dist_eq_norm] at h1 h2
    linarith [dist_triangle_right y x c]
  refine (lintegral_mono_set hsub).trans
    ((PDEResLib.lintegral_ball_le_measure_mul_maximalFunction h x hr).trans ?_)
  gcongr
  refine (measure_mono (ball_subset_cube x _)).trans_eq ?_
  rw [volume_cube_mul x c (by positivity) hR.le, ENNReal.ofReal_pow (by positivity)]

/-- **The Hölder step**: for `1 ≤ t < s`,
`∫_{2ᵏQ} (|b - b_Q| g)ᵗ ≤ C ((k + 1) ‖b‖ M_s g (x))ᵗ |2ᵏQ|` for every `x ∈ Q`. -/
theorem exists_lintegral_mul_rpow_le (n : ℕ) {t s : ℝ} (ht : 1 ≤ t) (hts : t < s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (b : EuclideanSpace ℝ (Fin n) → ℂ), MemBMO b →
      ∀ g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, AEMeasurable g →
      ∀ (c x : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R → x ∈ cube c R → ∀ k : ℕ,
        ∫⁻ y in cube c (2 ^ k * R), (‖b y - ⨍ z in cube c R, b z‖ₑ * g y) ^ t ≤
          C * ((k + 1) * seminorm b * powMaximal s g x) ^ t * volume (cube c (2 ^ k * R)) := by
  have ht0 : 0 < t := by linarith
  have hst : 0 < s - t := by linarith
  have hs0 : 0 < s := by linarith
  -- Hölder's inequality with `1 / t = 1 / q + 1 / s`
  set q := t * s / (s - t)
  have hq0 : 0 < q := by positivity
  have hqs : 1 / t = 1 / q + 1 / s := by simp only [q]; field_simp; ring
  have hT : q.HolderTriple s t := ⟨by simpa only [one_div] using hqs.symm, hq0, hs0⟩
  obtain ⟨C₁, hC₁, h₁⟩ := exists_lintegral_sub_average_rpow_le n (ht.trans hT.lt.le)
  set D : ℝ≥0∞ := ENNReal.ofReal ((2 * n + 1) ^ n)
  refine ⟨(C₁ ^ (1 / q) * D ^ (1 / s)) ^ t, ENNReal.rpow_ne_top_of_nonneg ht0.le
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hC₁)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)),
    fun b hb g hg c x R hR hx k ↦ ?_⟩
  set a := ⨍ z in cube c R, b z
  set Q := cube c (2 ^ k * R)
  have hxQ : x ∈ Q := cube_mono c (le_mul_of_one_le_left hR.le (one_le_pow₀ one_le_two)) hx
  have hbm : AEMeasurable (fun y ↦ ‖b y - a‖ₑ) (volume.restrict Q) :=
    ((hb.integrableOn_cube c _).aestronglyMeasurable.sub aestronglyMeasurable_const).eNorm
  set σ : ℝ≥0∞ := (k + 1) * seminorm b
  set M := PDEResLib.maximalFunction volume (fun y ↦ g y ^ s) x
  rw [← ENNReal.rpow_le_rpow_iff (one_div_pos.2 ht0)]
  calc (∫⁻ y in Q, (‖b y - a‖ₑ * g y) ^ t) ^ (1 / t)
      ≤ (∫⁻ y in Q, ‖b y - a‖ₑ ^ q) ^ (1 / q) * (∫⁻ y in Q, g y ^ s) ^ (1 / s) :=
        ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hT _ hbm hg.restrict
    _ ≤ (C₁ * σ ^ q * volume Q) ^ (1 / q) * (D * volume Q * M) ^ (1 / s) := by
        gcongr
        · exact h₁ b hb c R hR k
        · exact lintegral_cube_le_maximalFunction _ (by positivity) hxQ
    _ = C₁ ^ (1 / q) * D ^ (1 / s) * (σ * M ^ (1 / s)) * volume Q ^ (1 / t) := by
        simp only [hqs, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hq0).le,
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hs0).le, ← ENNReal.rpow_mul,
          mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
          ENNReal.rpow_add_of_nonneg _ _ (one_div_pos.2 hq0).le (one_div_pos.2 hs0).le]
        ring
    _ = _ := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ ht0.le,
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 ht0).le, ← ENNReal.rpow_mul,
          mul_one_div_cancel ht0.ne', ENNReal.rpow_one, powMaximal]

/-! ### The far part of the kernel -/

/-- The set `{|y - c| > R}` is covered by the dyadic annuli `{2ᵏ R < |y - c| ≤ 2ᵏ⁺¹ R}`. -/
theorem setLIntegral_lt_norm_sub_le_tsum {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (f : E → ℝ≥0∞) (c : E) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in {y | R < ‖y - c‖}, f y ∂μ ≤
      ∑' k : ℕ, ∫⁻ y in {y | 2 ^ k * R < ‖y - c‖ ∧ ‖y - c‖ ≤ 2 ^ (k + 1) * R}, f y ∂μ := by
  refine (lintegral_mono_set fun y hy ↦ ?_).trans (lintegral_iUnion_le _ _)
  have hy : R < ‖y - c‖ := hy
  obtain ⟨m, h1, h2⟩ := exists_mem_Ioc_zpow (div_pos (hR.trans hy) hR) (one_lt_two (α := ℝ))
  lift m to ℕ using Int.lt_add_one_iff.1
    ((one_lt_zpow_iff_right₀ one_lt_two).1 (((one_lt_div hR).2 hy).trans_le h2))
  exact mem_iUnion.2 ⟨m, (lt_div_iff₀ hR).1 (by exact_mod_cast h1),
    (div_le_iff₀ hR).1 (by exact_mod_cast h2)⟩

/-- If `|∇K(x)| ≤ A |x|^{-n-1}`, `|w - c| ≤ ρ` and `|y - c| > 2ᵏ⁺¹ ρ`, then
`|K(w - y) - K(c - y)| ≤ A 2^{-k(n+1)} ρ^{-n}`. -/
theorem eNorm_kernel_sub_le_of_two_pow_le {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Differentiable ℝ K) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ‖fderiv ℝ K x‖ ≤ A / ‖x‖ ^ (n + 1))
    {c w y : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hρ : 0 < ρ) (hw : ‖w - c‖ ≤ ρ) {k : ℕ}
    (hy : 2 ^ k * (2 * ρ) < ‖y - c‖) :
    ‖K (w - y) - K (c - y)‖ₑ ≤ ENNReal.ofReal (A / ((2 ^ k) ^ (n + 1) * ρ ^ n)) := by
  have h2 : 2 * ρ < ‖y - c‖ :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)).trans_lt hy
  have h3 := CZKernel.norm_sub_le_of_fderiv_bound (x := c - y) (y := c - w) hK hA0 hA (by
    rw [norm_sub_rev c w, norm_sub_rev c y]
    exact (mul_le_mul_of_nonneg_left hw zero_le_two).trans_lt h2)
  rw [sub_sub_sub_cancel_left, norm_sub_rev c w, norm_sub_rev c y] at h3
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (h3.trans ?_)
  calc 2 ^ (n + 1) * A * ‖w - c‖ / ‖y - c‖ ^ (n + 1)
      ≤ 2 ^ (n + 1) * A * ρ / (2 ^ k * (2 * ρ)) ^ (n + 1) := by gcongr
    _ = _ := by
        rw [mul_pow, mul_pow, pow_succ ρ]
        field_simp

/-- **The far part**: for a kernel with `|∇K(x)| ≤ A |x|^{-n-1}`, the part of the difference
`K(w - y) - K(c - y)` at distance more than `2ρ` from `c`, tested against `|b - b_Q| g`. -/
theorem exists_lintegral_far_le (n : ℕ) {s : ℝ} (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ K : EuclideanSpace ℝ (Fin n) → ℂ, Differentiable ℝ K → 0 ≤ A →
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ‖fderiv ℝ K x‖ ≤ A / ‖x‖ ^ (n + 1)) →
      ∀ b : EuclideanSpace ℝ (Fin n) → ℂ, MemBMO b →
      ∀ g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, AEMeasurable g →
      ∀ (c x w : EuclideanSpace ℝ (Fin n)) (ρ : ℝ), 0 < ρ → x ∈ cube c (8 * ρ) → ‖w - c‖ ≤ ρ →
        ∫⁻ y in {y | 2 * ρ < ‖y - c‖}, ‖K (w - y) - K (c - y)‖ₑ *
            (‖b y - ⨍ z in cube c (8 * ρ), b z‖ₑ * g y) ≤
          C * (seminorm b * powMaximal s g x) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_lintegral_mul_rpow_le n le_rfl hs
  have hsum : Summable fun k : ℕ ↦ A * 16 ^ n * (((k : ℝ) + 1) * (1 / 2) ^ k) := by
    refine Summable.mul_left _ ?_
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
    have h2 := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    exact (h1.add h2).congr fun k ↦ by ring
  refine ⟨C₁ * ∑' k : ℕ, ENNReal.ofReal (A * 16 ^ n * (((k : ℝ) + 1) * (1 / 2) ^ k)),
    ENNReal.mul_ne_top hC₁ hsum.tsum_ofReal_ne_top, fun K hK hA0 hA b hb g hg c x w ρ hρ hx hw ↦ ?_⟩
  set a := ⨍ z in cube c (8 * ρ), b z
  set ann : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    {y | 2 ^ k * (2 * ρ) < ‖y - c‖ ∧ ‖y - c‖ ≤ 2 ^ (k + 1) * (2 * ρ)}
  have hann (k : ℕ) : MeasurableSet (ann k) := by measurability
  have hcube (k : ℕ) : ann k ⊆ cube c (2 ^ k * (8 * ρ)) := by
    refine fun y hy ↦ ball_subset_cube c _ (mem_ball_iff_norm.2 (hy.2.trans_lt ?_))
    rw [pow_succ]
    linarith [show (0 : ℝ) < 2 ^ k * ρ by positivity]
  have hterm (k : ℕ) : ∫⁻ y in ann k, ‖K (w - y) - K (c - y)‖ₑ * (‖b y - a‖ₑ * g y) ≤
      C₁ * ENNReal.ofReal (A * 16 ^ n * (((k : ℝ) + 1) * (1 / 2) ^ k)) *
        (seminorm b * powMaximal s g x) := by
    have hRk : 0 < 2 ^ k * (8 * ρ) := by positivity
    calc _ ≤ ∫⁻ y in ann k, ENNReal.ofReal (A / ((2 ^ k) ^ (n + 1) * ρ ^ n)) *
          (‖b y - a‖ₑ * g y) :=
          setLIntegral_mono' (hann k) fun y hy ↦ by
            gcongr; exact eNorm_kernel_sub_le_of_two_pow_le hK hA0 hA hρ hw hy.1
      _ = ENNReal.ofReal (A / ((2 ^ k) ^ (n + 1) * ρ ^ n)) * ∫⁻ y in ann k, ‖b y - a‖ₑ * g y :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (A / ((2 ^ k) ^ (n + 1) * ρ ^ n)) *
            (C₁ * ((k + 1) * seminorm b * powMaximal s g x) *
              volume (cube c (2 ^ k * (8 * ρ)))) := by
          gcongr
          refine (lintegral_mono_set (hcube k)).trans ?_
          simpa only [ENNReal.rpow_one] using h₁ b hb g hg c x (8 * ρ) (by positivity) hx k
      _ = C₁ * (ENNReal.ofReal (A / ((2 ^ k) ^ (n + 1) * ρ ^ n)) * (k + 1) *
            volume (cube c (2 ^ k * (8 * ρ)))) * (seminorm b * powMaximal s g x) := by ring
      _ = _ := by
          congr 2
          rw [volume_cube c hRk.le, show (k : ℝ≥0∞) + 1 = ENNReal.ofReal ((k : ℝ) + 1) by
              rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
                ENNReal.ofReal_one],
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show 2 * (2 ^ k * (8 * ρ)) = 16 * 2 ^ k * ρ by ring, mul_pow, mul_pow,
            pow_succ _ n, one_div, inv_pow]
          field_simp
  calc _ ≤ ∑' k, ∫⁻ y in ann k, ‖K (w - y) - K (c - y)‖ₑ * (‖b y - a‖ₑ * g y) :=
        setLIntegral_lt_norm_sub_le_tsum _ _ c (by positivity)
    _ ≤ _ := tsum_le_tsum hterm
    _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]

end BMO
