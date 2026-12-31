import Mathlib.MeasureTheory.Function.UnifTight
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.BoundedLift
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.DiagonalSubsequence

/-!
# Weak compactness in `L¹`: the Dunford–Pettis theorem

Let `(α, μ)` be a measure space and `F` a real Hilbert space. A sequence `fₙ ∈ L¹(μ; F)` converges
*weakly in `L¹`* to `f` if `∫ ⟪fₙ, g⟫ → ∫ ⟪f, g⟫` for all bounded measurable `g`. For a `σ`-finite
measure these `g` represent the dual of `L¹`.

The Dunford–Pettis theorem: a uniformly integrable and uniformly tight sequence, bounded in `L¹`,
has a subsequence which converges weakly in `L¹`. The converse is in `VitaliHahnSaks.lean`.

## Main definitions

* `PDEResLib.TendstoWeakL1 f f₀ μ`: weak convergence in `L¹`.

## Main results

* `PDEResLib.TendstoWeakL1.eLpNorm_le`: lower semicontinuity of the `L¹` norm.
* `PDEResLib.TendstoWeakL1.ae_eq`: uniqueness of weak limits.
* `PDEResLib.exists_subseq_tendstoWeakL1`: **the Dunford–Pettis theorem**.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- **Weak convergence in `L¹`**: `∫ ⟪fₙ, g⟫ → ∫ ⟪f₀, g⟫` for all measurable `g` with `|g| ≤ 1`. -/
def TendstoWeakL1 (f : ℕ → α → F) (f₀ : α → F) (μ : Measure α) : Prop :=
  ∀ g : α → F, StronglyMeasurable g → (∀ x, ‖g x‖ ≤ 1) →
    Tendsto (fun n ↦ ∫ x, ⟪f n x, g x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪f₀ x, g x⟫ ∂μ))

/-- The pairing of an integrable function with a bounded function is integrable. -/
theorem integrable_inner_of_norm_le {f g : α → F} (hf : Integrable f μ)
    (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖g x‖ ≤ C) :
    Integrable (fun x ↦ ⟪f x, g x⟫) μ := by
  refine (hf.norm.mul_const C).mono' (hf.1.inner hg) ?_
  filter_upwards [hC] with x hx
  exact (norm_inner_le_norm _ _).trans (by gcongr)

/-- The pairing of an integrable function with a function bounded by `1`. -/
theorem abs_integral_inner_le {f g : α → F} (hf : Integrable f μ) (hg : ∀ x, ‖g x‖ ≤ 1) :
    |∫ x, ⟪f x, g x⟫ ∂μ| ≤ (eLpNorm f 1 μ).toReal := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.1, ← integral_norm_eq_lintegral_eNorm hf.1]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (.of_forall fun x ↦ abs_nonneg _) hf.norm (.of_forall fun x ↦ ?_))
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (hg x) (norm_nonneg _)).trans_eq (mul_one _))

/-- The sign of an integrable function realises its norm. -/
theorem exists_integral_inner_eq (f : α → F) (hf : Integrable f μ) :
    ∃ g : α → F, StronglyMeasurable g ∧ (∀ x, ‖g x‖ ≤ 1) ∧
      ∫ x, ⟪f x, g x⟫ ∂μ = (eLpNorm f 1 μ).toReal := by
  obtain ⟨f', hf', e⟩ := hf.1
  refine ⟨fun x ↦ ‖f' x‖⁻¹ • f' x, ?_, fun x ↦ ?_, ?_⟩
  · exact (hf'.norm.measurable.inv.stronglyMeasurable).smul hf'
  · rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  · rw [eLpNorm_one_eq_lintegral_eNorm hf.1, ← integral_norm_eq_lintegral_eNorm hf.1]
    refine integral_congr_ae ?_
    filter_upwards [e] with x hx
    rw [← hx, real_inner_smul_right, real_inner_self_eq_norm_sq]
    by_cases h : ‖f x‖ = 0
    · simp [h]
    · field_simp

namespace TendstoWeakL1

variable {f : ℕ → α → F} {f₀ f₁ : α → F}

/-- Weak convergence passes to subsequences. -/
theorem comp_strictMono (h : TendstoWeakL1 f f₀ μ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoWeakL1 (fun n ↦ f (φ n)) f₀ μ :=
  fun g hg hg1 ↦ (h g hg hg1).comp hφ.tendsto_atTop

/-- Weak convergence against bounded functions. -/
theorem tendsto_integral (h : TendstoWeakL1 f f₀ μ) {g : α → F} (hg : StronglyMeasurable g) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) :
    Tendsto (fun n ↦ ∫ x, ⟪f n x, g x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪f₀ x, g x⟫ ∂μ)) := by
  set K := max C 1
  have hK : 0 < K := lt_max_of_lt_right one_pos
  have h1 := (h (fun x ↦ K⁻¹ • g x) (hg.const_smul _) fun x ↦ by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hK.le, inv_mul_le_iff₀ hK, mul_one]
    exact (hC x).trans (le_max_left _ _)).const_mul K
  simp only [real_inner_smul_right, integral_const_mul] at h1
  simpa only [mul_inv_cancel_left₀ hK.ne'] using h1

/-- **The `L¹` norm is lower semicontinuous** for weak convergence. -/
theorem eLpNorm_le (h : TendstoWeakL1 f f₀ μ) (hf : ∀ n, Integrable (f n) μ)
    (hf₀ : Integrable f₀ μ) {C : ℝ≥0∞} (hC : ∃ᶠ n in atTop, eLpNorm (f n) 1 μ ≤ C) :
    eLpNorm f₀ 1 μ ≤ C := by
  rcases eq_or_ne C ⊤ with rfl | hCt
  · exact le_top
  obtain ⟨g, hg, hg1, e⟩ := exists_integral_inner_eq f₀ hf₀
  have hfin : eLpNorm f₀ 1 μ ≠ ⊤ := (memLp_one_iff_integrable.2 hf₀).eLpNorm_ne_top
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal hCt, ← e]
  refine ENNReal.ofReal_le_ofReal (le_of_tendsto_of_frequently (h g hg hg1) ?_)
  refine hC.mono fun n hn ↦ (le_abs_self _).trans ((abs_integral_inner_le (hf n) hg1).trans ?_)
  exact ENNReal.toReal_mono hCt hn

/-- Weak limits in `L¹` are unique. -/
theorem ae_eq (h : TendstoWeakL1 f f₀ μ) (h' : TendstoWeakL1 f f₁ μ) (hf₀ : Integrable f₀ μ)
    (hf₁ : Integrable f₁ μ) : f₀ =ᵐ[μ] f₁ := by
  obtain ⟨g, hg, hg1, e⟩ := exists_integral_inner_eq (f₀ - f₁) (hf₀.sub hf₁)
  have hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1 := .of_forall hg1
  have h1 : ∫ x, ⟪(f₀ - f₁) x, g x⟫ ∂μ = 0 := by
    simp only [Pi.sub_apply, inner_sub_left]
    rw [integral_sub (integrable_inner_of_norm_le hf₀ hg.aestronglyMeasurable hb)
      (integrable_inner_of_norm_le hf₁ hg.aestronglyMeasurable hb),
      tendsto_nhds_unique (h g hg hg1) (h' g hg hg1), sub_self]
  rw [h1] at e
  have h2 : eLpNorm (f₀ - f₁) 1 μ = 0 := by
    have h3 := (memLp_one_iff_integrable.2 (hf₀.sub hf₁)).eLpNorm_ne_top
    exact ((ENNReal.toReal_eq_zero_iff _).1 e.symm).resolve_right h3
  have h4 := (eLpNorm_eq_zero_iff one_ne_zero).1 h2
  filter_upwards [h4] with x hx
  exact sub_eq_zero.1 hx

end TendstoWeakL1

/-! ### Compactness -/

section Compactness

variable [CompleteSpace F]

/-- Bounded sequences in `L²` whose members vanish outside a fixed set of finite measure have
subsequences which converge weakly in `L¹`, to a limit which vanishes outside the same set. -/
private theorem exists_subseq_of_bounded_two {G : ℕ → α → F} {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s < ⊤) (hG : ∀ n, MemLp (G n) 2 μ) (hGs : ∀ n, ∀ x ∉ s, G n x = 0) {M : ℝ≥0}
    (hM : ∀ n, eLpNorm (G n) 2 μ ≤ M) :
    ∃ (φ : ℕ → ℕ) (h : α → F), StrictMono φ ∧ Integrable h μ ∧
      TendstoWeakL1 (fun n ↦ G (φ n)) h μ := by
  have hb (n : ℕ) : ‖(hG n).toLp‖ ≤ M := by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_coe_of_le_coe (hM n)
  obtain ⟨φ, y, hφ, hy⟩ := exists_weakTendsto_subseq_of_norm_le hb
  have hyi : Integrable (s.indicator y) μ := by
    refine (integrable_indicator_iff hs).2 ?_
    have : IsFiniteMeasure (μ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact ((Lp.memLp y).restrict s).integrable (by norm_num)
  refine ⟨φ, s.indicator y, hφ, hyi, fun g hg hg1 ↦ ?_⟩
  have hgs : MemLp (s.indicator g) 2 μ :=
    (memLp_indicator_iff_restrict hs.nullMeasurableSet).2 <| by
      have : IsFiniteMeasure (μ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
      exact MemLp.of_bound hg.aestronglyMeasurable 1 (.of_forall hg1)
  let g' : Lp F 2 μ := hgs.toLp
  have hg' : g' =ᵐ[μ] s.indicator g := hgs.coeFn_toLp
  have h1 := hy.tendsto_inner g'
  simp only [L2.inner_def] at h1
  have e1 : ∫ x, ⟪y x, g' x⟫ ∂μ = ∫ x, ⟪s.indicator y x, g x⟫ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hg'] with x hx
    rw [hx]
    by_cases hxs : x ∈ s <;> simp [hxs]
  have e2 (n : ℕ) : ∫ x, ⟪(hG (φ n)).toLp (G (φ n)) x, g' x⟫ ∂μ = ∫ x, ⟪G (φ n) x, g x⟫ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hg', (hG (φ n)).coeFn_toLp] with x hx hx'
    rw [hx, hx']
    by_cases hxs : x ∈ s
    · simp [hxs]
    · simp [hxs, hGs (φ n) x hxs]
  simp only [e1, e2] at h1
  exact h1

omit [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- The truncation step: a uniformly integrable and tight sequence is uniformly close in `L¹` to a
sequence which is bounded and carried by a set of finite measure. -/
private theorem exists_truncation {f : ℕ → α → F} (hf : UniformIntegrable f 1 μ)
    (ht : UnifTight f 1 μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (G : ℕ → α → F) (s : Set α) (M : ℝ≥0), MeasurableSet s ∧ μ s < ⊤ ∧ (∀ n, MemLp (G n) 2 μ) ∧
      (∀ n, ∀ x ∉ s, G n x = 0) ∧ (∀ n, eLpNorm (G n) 2 μ ≤ M) ∧
        ∀ n, eLpNorm (f n - G n) 1 μ ≤ ε := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε
  obtain ⟨C, hC⟩ := hf.spec one_ne_zero ENNReal.one_ne_top hε2
  obtain ⟨s, hs, hμs, hsε⟩ := ht.exists_measurableSet_indicator hε2.ne'
  have hfm (n : ℕ) : AEStronglyMeasurable (f n) μ := (hf.memLp one_ne_zero n).aestronglyMeasurable
  let A : ℕ → Set α := fun n ↦ {x | C ≤ ‖f n x‖₊}
  have hA (n : ℕ) : NullMeasurableSet (A n) μ :=
    nullMeasurableSet_le aemeasurable_const (hfm n).nnNorm.aemeasurable
  let G : ℕ → α → F := fun n ↦ s.indicator ((A n)ᶜ.indicator (f n))
  have hGm (n : ℕ) : AEStronglyMeasurable (G n) μ :=
    ((hfm n).indicator₀ (hA n).compl).indicator hs
  have hw (n : ℕ) (x : α) : ‖(A n)ᶜ.indicator (f n) x‖ ≤ C := by
    by_cases hx : x ∈ A n
    · rw [indicator_of_notMem (not_not.2 hx), norm_zero]
      exact C.val_nonneg
    · rw [indicator_of_mem hx]
      exact (not_le.1 hx).le
  let M : ℝ≥0∞ := μ s ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal C
  have hMt : M ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by simp) hμs.ne)
    ENNReal.ofReal_ne_top
  have hM (n : ℕ) : eLpNorm (G n) 2 μ ≤ M := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
    refine (eLpNorm_le_of_ae_bound ((hfm n).indicator₀ (hA n).compl).restrict
      (.of_forall (hw n))).trans_eq ?_
    rw [Measure.restrict_apply_univ]
  refine ⟨G, s, M.toNNReal, hs, hμs, fun n ↦
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hM n).trans_lt hMt.lt_top),
    fun n x hx ↦ indicator_of_notMem hx _, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [ENNReal.coe_toNNReal hMt]
    exact hM n
  · have e : f n - G n = sᶜ.indicator (f n) + s.indicator ((A n).indicator (f n)) := by
      funext x
      by_cases hx : x ∈ s <;> by_cases hx' : x ∈ A n <;> simp [G, hx, hx']
    have h2 : eLpNorm (s.indicator ((A n).indicator (f n))) 1 μ ≤ ε / 2 :=
      (eLpNorm_indicator_le ((A n).indicator (f n)) hs.nullMeasurableSet).trans (hC n)
    rw [e]
    exact (eLpNorm_add_le le_rfl).trans ((add_le_add (hsε n) h2).trans_eq (ENNReal.add_halves ε))

/-- **The Dunford–Pettis theorem**: a sequence which is bounded in `L¹`, uniformly integrable and
uniformly tight has a subsequence which converges weakly in `L¹`. The measure space is arbitrary. -/
theorem exists_subseq_tendstoWeakL1 {f : ℕ → α → F} (hf : UniformIntegrable f 1 μ)
    (ht : UnifTight f 1 μ) :
    ∃ (φ : ℕ → ℕ) (f₀ : α → F), StrictMono φ ∧ Integrable f₀ μ ∧
      TendstoWeakL1 (fun n ↦ f (φ n)) f₀ μ := by
  have hfi (n : ℕ) : Integrable (f n) μ := memLp_one_iff_integrable.1 (hf.memLp one_ne_zero n)
  let ε : ℕ → ℝ≥0∞ := fun k ↦ (1 / 2) ^ k
  have hε (k : ℕ) : 0 < ε k := ENNReal.pow_pos (by norm_num) k
  have hεt (k : ℕ) : ε k ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hε0 : Tendsto ε atTop (𝓝 0) := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
    rw [one_div]; exact ENNReal.inv_lt_one.2 (by norm_num))
  choose G s M hs hμs hG hGs hM hd using fun k ↦ exists_truncation hf ht (hε k).ne'
  have hGi (k n : ℕ) : Integrable (G k n) μ := by
    have : IsFiniteMeasure (μ.restrict (s k)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hμs k⟩
    have e : (s k).indicator (G k n) = G k n := indicator_eq_self.2 fun x hx ↦ by
      by_contra h
      exact hx (hGs k n x h)
    rw [← e, integrable_indicator_iff (hs k)]
    exact ((hG k n).restrict (s k)).integrable (by norm_num)
  -- one subsequence for all truncation levels
  obtain ⟨φ, hφ, hP⟩ := exists_strictMono_forall
    (P := fun k φ ↦ ∃ h : α → F, Integrable h μ ∧ TendstoWeakL1 (fun n ↦ G k (φ n)) h μ)
    (fun k φ _ ↦ by
      obtain ⟨ψ, h, hψ, hi, hw⟩ := exists_subseq_of_bounded_two (G := fun n ↦ G k (φ n)) (hs k)
        (hμs k) (fun n ↦ hG k _) (fun n ↦ hGs k _) (fun n ↦ hM k _)
      exact ⟨ψ, hψ, h, hi, hw⟩)
    (fun k φ ψ hψ ⟨h, hi, hw⟩ ↦ ⟨h, hi, hw.comp_strictMono hψ⟩)
    (fun k φ m ⟨h, hi, hw⟩ ↦ ⟨h, hi, fun g hg hg1 ↦
      (tendsto_add_atTop_iff_nat m).1 (hw g hg hg1)⟩)
  choose h hhi hhw using hP
  -- the limits form a Cauchy sequence
  have hcau (k m : ℕ) : eLpNorm (h k - h m) 1 μ ≤ ε k + ε m := by
    have hw : TendstoWeakL1 (fun n ↦ G k (φ n) - G m (φ n)) (h k - h m) μ := fun g hg hg1 ↦ by
      have hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1 := .of_forall hg1
      have e {a b : α → F} (ha : Integrable a μ) (hb' : Integrable b μ) :
          ∫ x, ⟪(a - b) x, g x⟫ ∂μ = ∫ x, ⟪a x, g x⟫ ∂μ - ∫ x, ⟪b x, g x⟫ ∂μ := by
        simp only [Pi.sub_apply, inner_sub_left]
        exact integral_sub (integrable_inner_of_norm_le ha hg.aestronglyMeasurable hb)
          (integrable_inner_of_norm_le hb' hg.aestronglyMeasurable hb)
      simp only [e (hGi _ _) (hGi _ _), e (hhi _) (hhi _)]
      exact (hhw k g hg hg1).sub (hhw m g hg hg1)
    refine hw.eLpNorm_le (fun n ↦ (hGi _ _).sub (hGi _ _)) ((hhi k).sub (hhi m))
      (Eventually.frequently (.of_forall fun n ↦ ?_))
    have e : G k (φ n) - G m (φ n) = (f (φ n) - G m (φ n)) - (f (φ n) - G k (φ n)) := by abel
    rw [e, add_comm]
    exact (eLpNorm_sub_le le_rfl).trans (add_le_add (hd m _) (hd k _))
  obtain ⟨f₀, hf₀, hlim⟩ := Lp.cauchy_complete_eLpNorm le_rfl
    (fun k ↦ memLp_one_iff_integrable.2 (hhi k)) (B := fun k ↦ 3 * ε k)
    (by
      rw [ENNReal.tsum_mul_left]
      refine ENNReal.mul_ne_top (by norm_num) ?_
      rw [ENNReal.tsum_geometric]
      norm_num)
    fun N n m hn hm ↦ (hcau n m).trans_lt <| by
      have hmono {i : ℕ} (hi : N ≤ i) : ε i ≤ ε N := pow_le_pow_right_of_le_one (by norm_num) hi
      calc ε n + ε m ≤ ε N + ε N := add_le_add (hmono hn) (hmono hm)
        _ = 2 * ε N := (two_mul _).symm
        _ < 3 * ε N := ENNReal.mul_lt_mul_left (hε N).ne' (hεt N) (by norm_num)
  have hf₀i := memLp_one_iff_integrable.1 hf₀
  refine ⟨φ, f₀, hφ, hf₀i, fun g hg hg1 ↦ ?_⟩
  have hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1 := .of_forall hg1
  have hdiff {a b : α → F} (ha : Integrable a μ) (hb' : Integrable b μ) :
      |∫ x, ⟪a x, g x⟫ ∂μ - ∫ x, ⟪b x, g x⟫ ∂μ| ≤ (eLpNorm (a - b) 1 μ).toReal := by
    rw [← integral_sub (integrable_inner_of_norm_le ha hg.aestronglyMeasurable hb)
      (integrable_inner_of_norm_le hb' hg.aestronglyMeasurable hb)]
    simp only [← inner_sub_left]
    exact abs_integral_inner_le (ha.sub hb') hg1
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have h1 : ∀ᶠ k in atTop, (ε k).toReal < δ / 3 ∧ (eLpNorm (h k - f₀) 1 μ).toReal < δ / 3 := by
    have a1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hε0
    have a2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    rw [ENNReal.toReal_zero] at a1 a2
    exact (a1.eventually (gt_mem_nhds (by positivity))).and
      (a2.eventually (gt_mem_nhds (by positivity)))
  obtain ⟨k, hk1, hk2⟩ := h1.exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hhw k g hg hg1) (δ / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have b1 : |∫ x, ⟪f (φ n) x, g x⟫ ∂μ - ∫ x, ⟪G k (φ n) x, g x⟫ ∂μ| < δ / 3 :=
    ((hdiff (hfi _) (hGi _ _)).trans (ENNReal.toReal_mono (hεt k) (hd k _))).trans_lt hk1
  have b2 := hN n hn
  have b3 := (hdiff (hhi k) hf₀i).trans_lt hk2
  rw [Real.dist_eq] at b2 ⊢
  rw [abs_lt] at b1 b2 b3 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

end Compactness

end PDEResLib
