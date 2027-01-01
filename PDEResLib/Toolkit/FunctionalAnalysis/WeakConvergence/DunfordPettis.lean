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

/-- The pairing with a function bounded by `1` is `1`-Lipschitz for the `L¹` norm. -/
theorem dist_integral_inner_le {a b g : α → F} (ha : Integrable a μ) (hb : Integrable b μ)
    (hg : StronglyMeasurable g) (hg1 : ∀ x, ‖g x‖ ≤ 1) :
    dist (∫ x, ⟪a x, g x⟫ ∂μ) (∫ x, ⟪b x, g x⟫ ∂μ) ≤ (eLpNorm (a - b) 1 μ).toReal := by
  rw [Real.dist_eq, ← integral_sub
    (integrable_inner_of_norm_le ha hg.aestronglyMeasurable (.of_forall hg1))
    (integrable_inner_of_norm_le hb hg.aestronglyMeasurable (.of_forall hg1))]
  simp only [← inner_sub_left]
  exact abs_integral_inner_le (ha.sub hb) hg1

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

/-- Weak convergence is compatible with differences. -/
theorem sub {f' : ℕ → α → F} (h : TendstoWeakL1 f f₀ μ) (h' : TendstoWeakL1 f' f₁ μ)
    (hf : ∀ n, Integrable (f n) μ) (hf' : ∀ n, Integrable (f' n) μ) (hf₀ : Integrable f₀ μ)
    (hf₁ : Integrable f₁ μ) : TendstoWeakL1 (fun n ↦ f n - f' n) (f₀ - f₁) μ := fun g hg hg1 ↦ by
  have e {a b : α → F} (ha : Integrable a μ) (hb : Integrable b μ) :
      ∫ x, ⟪(a - b) x, g x⟫ ∂μ = ∫ x, ⟪a x, g x⟫ ∂μ - ∫ x, ⟪b x, g x⟫ ∂μ := by
    simp only [Pi.sub_apply, inner_sub_left]
    exact integral_sub (integrable_inner_of_norm_le ha hg.aestronglyMeasurable (.of_forall hg1))
      (integrable_inner_of_norm_le hb hg.aestronglyMeasurable (.of_forall hg1))
  simp only [e (hf _) (hf' _), e hf₀ hf₁]
  exact (h g hg hg1).sub (h' g hg hg1)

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

/-- **Interchange of limits.** If for every `k` the sequence `G k` converges weakly in `L¹` and
`‖f n - G k n‖_{L¹} ≤ ε k` for all `n`, with `ε k → 0`, then `f` converges weakly in `L¹`. -/
theorem exists_tendstoWeakL1_of_approx [CompleteSpace F] {f : ℕ → α → F} {G : ℕ → ℕ → α → F}
    {h : ℕ → α → F} (hf : ∀ n, Integrable (f n) μ) (hG : ∀ k n, Integrable (G k n) μ)
    (hh : ∀ k, Integrable (h k) μ) (hw : ∀ k, TendstoWeakL1 (G k) (h k) μ) {ε : ℕ → ℝ}
    (hε0 : ∀ k, 0 ≤ ε k) (hε : Tendsto ε atTop (𝓝 0))
    (hd : ∀ k n, eLpNorm (f n - G k n) 1 μ ≤ ENNReal.ofReal (ε k)) :
    ∃ f₀ : α → F, Integrable f₀ μ ∧ TendstoWeakL1 f f₀ μ := by
  have hh' (k : ℕ) := memLp_one_iff_integrable.2 (hh k)
  -- the limits `h k` form a Cauchy sequence
  have hcau (k m : ℕ) : dist ((hh' k).toLp (h k)) ((hh' m).toLp (h m)) ≤ ε k + ε m := by
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
    refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (hε0 k) (hε0 m)) ?_
    refine ((hw k).sub (hw m) (hG k) (hG m) (hh k) (hh m)).eLpNorm_le
      (fun n ↦ (hG k n).sub (hG m n)) ((hh k).sub (hh m)) (Frequently.of_forall fun n ↦ ?_)
    rw [ENNReal.ofReal_add (hε0 k) (hε0 m), add_comm,
      ← sub_sub_sub_cancel_left (G m n) (G k n) (f n)]
    exact (eLpNorm_sub_le le_rfl).trans (add_le_add (hd m n) (hd k n))
  obtain ⟨f₀, hlim⟩ := cauchySeq_tendsto_of_complete <|
    cauchySeq_iff_tendsto_dist_atTop_0 (u := fun k ↦ (hh' k).toLp (h k)) |>.2 <|
      squeeze_zero (fun _ ↦ dist_nonneg) (fun p : ℕ × ℕ ↦ hcau p.1 p.2) (by
        simpa [prod_atTop_atTop_eq] using (hε.comp tendsto_fst).add (hε.comp tendsto_snd))
  have hf₀ : Integrable f₀ μ := L1.integrable_coeFn f₀
  refine ⟨f₀, hf₀, fun g hg hg1 ↦ ?_⟩
  refine TendstoUniformlyOnFilter.tendsto_of_eventually_tendsto
    (F := fun k n ↦ ∫ x, ⟪G k n x, g x⟫ ∂μ) (L := fun k ↦ ∫ x, ⟪h k x, g x⟫ ∂μ) ?_
    (.of_forall fun k ↦ hw k g hg hg1) (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
      (fun _ ↦ dist_nonneg) (fun k ↦ (dist_integral_inner_le (hh k) hf₀ hg hg1).trans_eq ?_)
      (tendsto_iff_dist_tendsto_zero.1 hlim)))
  · refine Metric.tendstoUniformlyOnFilter_iff.2 fun δ hδ ↦ ?_
    filter_upwards [(hε.eventually_lt_const hδ).prod_inl _] with p hp
    exact ((dist_integral_inner_le (hf _) (hG _ _) hg hg1).trans
      (ENNReal.toReal_le_of_le_ofReal (hε0 _) (hd _ _))).trans_lt hp
  · rw [dist_eq_norm, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hh' k).toLp (h k)) f₀, (hh' k).coeFn_toLp] with x h1 h2
    rw [h1, Pi.sub_apply, Pi.sub_apply, h2]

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
    ∃ (G : ℕ → α → F) (s : Set α) (M : ℝ≥0), MeasurableSet s ∧ μ s < ⊤ ∧
      (∀ n, Integrable (G n) μ) ∧ (∀ n, MemLp (G n) 2 μ) ∧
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
    ((memLp_one_iff_integrable.1 (hf.memLp one_ne_zero n)).indicator₀ (hA n).compl).indicator hs,
    fun n ↦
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
  choose G s M hs hμs hGi hG hGs hM hd using fun k : ℕ ↦
    exists_truncation hf ht (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := k))).ne'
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
  obtain ⟨f₀, hf₀, hw⟩ := exists_tendstoWeakL1_of_approx (fun n ↦ hfi (φ n))
    (fun k n ↦ hGi k (φ n)) hhi hhw (fun k ↦ Nat.one_div_pos_of_nat.le)
    tendsto_one_div_add_atTop_nhds_zero_nat fun k n ↦ hd k (φ n)
  exact ⟨φ, f₀, hφ, hf₀, hw⟩

end Compactness

end PDEResLib
