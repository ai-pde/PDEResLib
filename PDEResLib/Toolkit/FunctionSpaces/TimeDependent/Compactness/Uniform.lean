import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.Compactness.Theorem
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# The Aubin–Lions–Simon compactness theorem in `C([a, b]; B)`

Let `X`, `B`, `Y` be real Banach spaces, `i : X → B` a **compact** operator and `j : B → Y` a
continuous **injective** linear map, and `a < b`.

* **Continuity in `B`** (`TimeDependent.exists_continuous_ae_eq_of_bounded_of_deriv`): if
  `f ∈ L^∞(a, b; X)` and `j ∘ i ∘ f` has a weak derivative `g ∈ L¹(a, b; Y)`, then `i ∘ f` agrees
  a.e. on `(a, b)` with a function continuous on `[a, b]` with values in `B`, whose image under
  `j` satisfies the fundamental theorem of calculus with `g`.
* **Theorem** (J. Simon, "Compact sets in the space `Lᵖ(0, T; B)`", Ann. Mat. Pura Appl. 1987,
  Corollary 4, case `p = ∞`; `TimeDependent.exists_isCompact_closure_of_bounded_of_bounded_deriv`).
  If `f k` is bounded in `L^∞(a, b; X)` and the weak time derivatives of `j ∘ i ∘ f k` are
  bounded in `Lʳ(a, b; Y)` with `r > 1`, then the continuous representatives of `i ∘ f k` form a
  relatively compact subset of `C([a, b]; B)`.
* The sequential form `TimeDependent.exists_subseq_tendstoUniformly_of_bounded_of_bounded_deriv`:
  a subsequence of the continuous representatives converges uniformly on `[a, b]`.

## Implementation notes

* Let `M` bound `‖f‖_{L^∞(X)}` and `K = closure (i '' closedBall 0 M)`, a compact subset of `B`.
  The `Y`-valued continuous representative `ũ` of `j ∘ i ∘ f` takes values in `j '' K` on `[a, b]`
  (a closed set containing `ũ t` for a.e. `t`), and the representative of `i ∘ f` is
  `(j|_K)⁻¹ ∘ ũ` (`Function.invFunOn`).
* Ehrling's lemma, extended to `K` by continuity, gives for every `η > 0` a constant `C_η` with
  `‖y₁ - y₂‖ ≤ 2 η M + C_η ‖j y₁ - j y₂‖` on `K`: the inverse of `j` on `j '' K` is uniformly
  continuous with a modulus depending only on `M`. Continuity in `B` follows from continuity of
  `ũ`, and equicontinuity of the family from the Hölder bound
  `‖ũ t - ũ s‖ ≤ |t - s|^{1 - 1/r} ‖u'‖_{Lʳ}`, which needs `r > 1` (Simon's hypothesis).
* Compactness is Arzelà–Ascoli (`BoundedContinuousFunction.arzela_ascoli`) transported to
  `C(Icc a b, B)` by `ContinuousMap.isometryEquivBoundedOfCompact`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

namespace TimeDependent

variable {X B Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {a b : ℝ} {r : ℝ≥0∞} {ι : Type*}

variable {i : X →L[ℝ] B} {j : B →L[ℝ] Y}

omit [CompleteSpace Y] in
/-- Ehrling's inequality `‖i x‖ ≤ η ‖x‖ + C ‖j (i x)‖`, extended by continuity to differences of
points of `closure (i '' closedBall 0 M)`. -/
private theorem norm_sub_le_of_mem_closure_image {η Cη M : ℝ} (hη : 0 ≤ η)
    (hEhr : ∀ x, ‖i x‖ ≤ η * ‖x‖ + Cη * ‖j (i x)‖) {y₁ y₂ : B}
    (h₁ : y₁ ∈ closure (i '' closedBall 0 M)) (h₂ : y₂ ∈ closure (i '' closedBall 0 M)) :
    ‖y₁ - y₂‖ ≤ η * (2 * M) + Cη * ‖j y₁ - j y₂‖ := by
  have hT : IsClosed {q : B × B | ‖q.1 - q.2‖ ≤ η * (2 * M) + Cη * ‖j q.1 - j q.2‖} :=
    isClosed_le (continuous_fst.sub continuous_snd).norm (continuous_const.add
      (continuous_const.mul ((j.continuous.comp continuous_fst).sub
        (j.continuous.comp continuous_snd)).norm))
  have hsub : (i '' closedBall 0 M) ×ˢ (i '' closedBall 0 M) ⊆
      {q : B × B | ‖q.1 - q.2‖ ≤ η * (2 * M) + Cη * ‖j q.1 - j q.2‖} := by
    rintro ⟨_, _⟩ ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
    rw [mem_closedBall_zero_iff] at hx₁ hx₂
    have h := hEhr (x₁ - x₂)
    rw [map_sub, map_sub] at h
    have hx : ‖x₁ - x₂‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith)
    calc ‖i x₁ - i x₂‖ ≤ η * ‖x₁ - x₂‖ + Cη * ‖j (i x₁) - j (i x₂)‖ := h
      _ ≤ η * (2 * M) + Cη * ‖j (i x₁) - j (i x₂)‖ := by gcongr
  have h := closure_minimal hsub hT
  rw [closure_prod_eq] at h
  exact h (Set.mk_mem_prod h₁ h₂)

/-- The continuous representative, with the information used for compactness: it takes values in
`closure (i '' closedBall 0 M)` and its image under `j` satisfies the fundamental theorem of
calculus. -/
private theorem exists_rep (hab : a < b) (hi : IsCompactOperator i) (hj : Function.Injective j)
    {M : ℝ} {f : ℝ → X} {g : ℝ → Y} (hfM : ∀ᵐ t ∂(volume.restrict (Ioo a b)), ‖f t‖ ≤ M)
    (hg : HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ j (i (f t))) 1 g)
    (hgi : IntegrableOn g (Ioo a b)) :
    ∃ v : C(Icc a b, B), (fun t ↦ i (f t)) =ᵐ[volume.restrict (Ioo a b)] IccExtend hab.le v ∧
      (∀ t, v t ∈ closure (i '' closedBall 0 M)) ∧
      ∀ s t : Icc a b, j (v t) - j (v s) = ∫ τ in (s : ℝ)..t, g τ := by
  obtain ⟨ũ, hcont, hae, hFTC⟩ := hg.exists_continuousOn_Icc hab hgi
  set K := closure (i '' closedBall (0 : X) M) with hKdef
  have hK : IsCompact K := hi.isCompact_closure_image_of_bounded isBounded_closedBall
  have hjK : IsClosed (j '' K) := (hK.image j.continuous).isClosed
  -- a.e. on `(a, b)`, `ũ t = j (i (f t))` with `i (f t) ∈ K`
  have hgood : ∀ᵐ t ∂(volume.restrict (Ioo a b)), ũ t = j (i (f t)) ∧ i (f t) ∈ K := by
    filter_upwards [hae, hfM] with t h1 h2
    exact ⟨h1, subset_closure ⟨f t, mem_closedBall_zero_iff.2 h2, rfl⟩⟩
  have hne : (j '' K).Nonempty := by
    have : (ae (volume.restrict (Ioo a b))).NeBot :=
      ae_restrict_neBot.2 (by rw [Real.volume_Ioo]; simpa using hab)
    obtain ⟨t, ht⟩ := hgood.exists
    exact ⟨_, _, ht.2, rfl⟩
  -- `ũ` takes values in `j '' K` on `[a, b]`
  have hmem : ∀ t ∈ Icc a b, ũ t ∈ j '' K := by
    have heq : EqOn (fun t ↦ infDist (ũ t) (j '' K)) (fun _ ↦ (0 : ℝ)) (Icc a b) := by
      refine eqOn_Icc_of_ae_eq hab.ne ((continuous_infDist_pt _).comp_continuousOn hcont)
        continuousOn_const (hgood.mono fun t ht ↦ ?_)
      change infDist (ũ t) (j '' K) = 0
      rw [ht.1]
      exact infDist_zero_of_mem ⟨_, ht.2, rfl⟩
    intro t ht
    rw [hjK.mem_iff_infDist_zero hne]
    exact heq ht
  set w : ℝ → B := fun t ↦ Function.invFunOn j K (ũ t) with hwdef
  have hw : ∀ t ∈ Icc a b, w t ∈ K ∧ j (w t) = ũ t := fun t ht ↦
    ⟨Function.invFunOn_mem (hmem t ht), Function.invFunOn_eq (hmem t ht)⟩
  -- continuity of `w` on `[a, b]`, from Ehrling's lemma
  have hwc : ContinuousOn w (Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    set η := ε / (4 * (|M| + 1)) with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨Cη, hCη0, hEhr⟩ := hi.exists_norm_le_mul_add_mul_norm_comp j hj hη0
    obtain ⟨δ, hδ, hδu⟩ := Metric.continuousOn_iff.1 hcont t ht (ε / (2 * (Cη + 1)))
      (by positivity)
    refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
    have hd := hδu s hs hst
    rw [dist_eq_norm] at hd ⊢
    have h1 := norm_sub_le_of_mem_closure_image hη0.le hEhr (hw s hs).1 (hw t ht).1
    rw [(hw s hs).2, (hw t ht).2] at h1
    have h2 : η * (2 * M) ≤ ε / 2 := by
      rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [le_abs_self M, abs_nonneg M]
    have h3 : Cη * ‖ũ s - ũ t‖ ≤ Cη * (ε / (2 * (Cη + 1))) := by gcongr
    have h4 : Cη * (ε / (2 * (Cη + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    linarith
  refine ⟨⟨(Icc a b).domRestrict w, hwc.domRestrict⟩, ?_, fun t ↦ (hw t t.property).1, fun s t ↦ ?_⟩
  · filter_upwards [hgood, ae_restrict_mem measurableSet_Ioo] with t ht htI
    have htI' : t ∈ Icc a b := Ioo_subset_Icc_self htI
    rw [IccExtend_of_mem hab.le _ htI']
    change i (f t) = w t
    exact hj ((ht.1.symm.trans (hw t htI').2.symm))
  · change j (w t) - j (w s) = _
    rw [(hw t t.property).2, (hw s s.property).2]
    exact hFTC s s.property t t.property

/-- From `‖f‖_{L^∞} ≤ C` to the pointwise bound a.e. -/
private theorem ae_norm_le_of_eLpNorm_top_le {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    {f : ℝ → E} {C : ℝ≥0} (h : eLpNorm f ∞ μ ≤ C) : ∀ᵐ t ∂μ, ‖f t‖ ≤ C := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with t ht
  rw [eLpNorm_exponent_top
    (aestronglyMeasurable_of_eLpNorm_ne_top (h.trans_lt ENNReal.coe_lt_top).ne)] at h
  have := ht.trans h
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal] at this
  exact (ENNReal.ofReal_le_ofReal_iff C.coe_nonneg).1 this

/-- **Continuity in `B`**: let `i : X → B` be a compact operator and `j : B → Y` a continuous
injective linear map between Banach spaces. If `f ∈ L^∞(a, b; X)` and `g ∈ L¹(a, b; Y)` is a weak
derivative of `j ∘ i ∘ f` on `(a, b)`, then `i ∘ f` agrees a.e. on `(a, b)` with a function `v`
continuous on `[a, b]` with values in `B`, and `j (v t) - j (v s) = ∫_s^t g`. -/
theorem exists_continuous_ae_eq_of_bounded_of_deriv (hab : a < b) (hi : IsCompactOperator i)
    (hj : Function.Injective j) {f : ℝ → X} {g : ℝ → Y}
    (hf : eLpNorm f ∞ (volume.restrict (Ioo a b)) ≠ ∞)
    (hg : HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ j (i (f t))) 1 g)
    (hgi : IntegrableOn g (Ioo a b)) :
    ∃ v : C(Icc a b, B), (fun t ↦ i (f t)) =ᵐ[volume.restrict (Ioo a b)] IccExtend hab.le v ∧
      ∀ s t : Icc a b, j (v t) - j (v s) = ∫ τ in (s : ℝ)..t, g τ := by
  obtain ⟨v, hv, -, hFTC⟩ := exists_rep hab hi hj
    (ae_norm_le_of_eLpNorm_top_le (C := (eLpNorm f ∞ _).toNNReal) (ENNReal.coe_toNNReal hf).ge)
    hg hgi
  exact ⟨v, hv, hFTC⟩

/-- **The Aubin–Lions–Simon theorem in `C([a, b]; B)`** (Simon's Corollary 4, `p = ∞`): let
`i : X → B` be a compact operator and `j : B → Y` a continuous injective linear map between Banach
spaces, and `1 < r`. If `f k` is bounded in `L^∞(a, b; X)` and the weak time derivatives `g k` of
`j ∘ i ∘ f k` are bounded in `Lʳ(a, b; Y)`, then the continuous representatives `v k` of
`i ∘ f k` form a relatively compact subset of `C([a, b]; B)`. -/
theorem exists_isCompact_closure_of_bounded_of_bounded_deriv (hab : a < b) (hr : 1 < r)
    (hi : IsCompactOperator i) (hj : Function.Injective j) {f : ι → ℝ → X} {g : ι → ℝ → Y}
    {C C' : ℝ≥0} (hfC : ∀ k, eLpNorm (f k) ∞ (volume.restrict (Ioo a b)) ≤ C)
    (hg : ∀ k, HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ j (i (f k t))) 1 (g k))
    (hgC : ∀ k, eLpNorm (g k) r (volume.restrict (Ioo a b)) ≤ C') :
    ∃ v : ι → C(Icc a b, B),
      (∀ k, (fun t ↦ i (f k t)) =ᵐ[volume.restrict (Ioo a b)] IccExtend hab.le (v k)) ∧
      IsCompact (closure (range v)) := by
  have hgm : ∀ k, MemLp (g k) r (volume.restrict (Ioo a b)) := fun k ↦
    ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hr).ne').2
      ((hgC k).trans_lt ENNReal.coe_lt_top))
  have hgi : ∀ k, IntegrableOn (g k) (Ioo a b) := fun k ↦ (hgm k).integrable hr.le
  choose v hv hvK hFTC using fun k ↦
    exists_rep hab hi hj (ae_norm_le_of_eLpNorm_top_le (hfC k)) (hg k) (hgi k)
  refine ⟨v, hv, ?_⟩
  set K := closure (i '' closedBall (0 : X) C)
  have hK : IsCompact K := hi.isCompact_closure_image_of_bounded isBounded_closedBall
  -- the Hölder exponent `θ = 1 - 1/r > 0`
  set θ := 1 - r.toReal⁻¹ with hθdef
  have hθ : 0 < θ := by
    rcases eq_or_ne r ∞ with rfl | hrt
    · simp [hθdef]
    · have : 1 < r.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hrt).2 hr
      exact sub_pos.2 (inv_lt_one_of_one_lt₀ this)
  -- uniform equicontinuity
  have hmod : ∀ ε > 0, ∃ δ > 0, ∀ s t : Icc a b, dist s t < δ → ∀ k, dist (v k s) (v k t) < ε := by
    intro ε hε
    set η := ε / (4 * ((C : ℝ) + 1)) with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨Cη, hCη0, hEhr⟩ := hi.exists_norm_le_mul_add_mul_norm_comp j hj hη0
    set κ := Cη * C' with hκ
    have hκ0 : 0 ≤ κ := mul_nonneg hCη0 C'.coe_nonneg
    set δ := (ε / (2 * (κ + 1))) ^ θ⁻¹ with hδ
    refine ⟨δ, by positivity, fun s t hst k ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := norm_sub_le_of_mem_closure_image hη0.le hEhr (hvK k s) (hvK k t)
    have h2 : ‖j (v k s) - j (v k t)‖ ≤ |(s : ℝ) - t| ^ θ * C' := by
      rw [hFTC k t s]
      refine (norm_intervalIntegral_le_of_memLp hr.le (hgm k) t.property s.property).trans ?_
      gcongr
      exact ENNReal.toReal_le_coe_of_le_coe (hgC k)
    have h3 : |(s : ℝ) - t| ^ θ < ε / (2 * (κ + 1)) := by
      have hlt : |(s : ℝ) - t| < δ := by rwa [Subtype.dist_eq, Real.dist_eq] at hst
      calc |(s : ℝ) - t| ^ θ < δ ^ θ := Real.rpow_lt_rpow (abs_nonneg _) hlt hθ
        _ = ε / (2 * (κ + 1)) := Real.rpow_inv_rpow (by positivity) hθ.ne'
    have h4 : η * (2 * C) ≤ ε / 2 := by
      rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [C.coe_nonneg]
    have h5 : Cη * (|(s : ℝ) - t| ^ θ * C') ≤ κ * (ε / (2 * (κ + 1))) := by
      rw [hκ, mul_comm (|(s : ℝ) - t| ^ θ), ← mul_assoc]
      gcongr
    have h6 : κ * (ε / (2 * (κ + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    calc ‖v k s - v k t‖ ≤ η * (2 * C) + Cη * ‖j (v k s) - j (v k t)‖ := h1
      _ ≤ η * (2 * C) + Cη * (|(s : ℝ) - t| ^ θ * C') := by gcongr
      _ < ε := by linarith
  -- Arzelà–Ascoli
  set Φ := ContinuousMap.isometryEquivBoundedOfCompact (Icc a b) B
  have hA : IsCompact (closure (range fun k ↦ Φ (v k))) := by
    refine BoundedContinuousFunction.arzela_ascoli K hK _ ?_ ?_
    · rintro _ t ⟨k, rfl⟩
      exact hvK k t
    · refine (Metric.uniformEquicontinuous_iff.2 fun ε hε ↦ ?_).equicontinuous
      obtain ⟨δ, hδ, hδε⟩ := hmod ε hε
      exact ⟨δ, hδ, fun s t hst ↦ by rintro ⟨_, k, rfl⟩; exact hδε s t hst k⟩
  have hrange : range v = Φ.symm '' range fun k ↦ Φ (v k) := by
    rw [← range_comp]; simp [Function.comp_def]
  have e := Φ.symm.toHomeomorph.image_closure (range fun k ↦ Φ (v k))
  rw [IsometryEquiv.coe_toHomeomorph] at e
  rw [hrange, ← e]
  exact hA.image Φ.symm.continuous

/-- **The Aubin–Lions–Simon theorem in `C([a, b]; B)`, sequential form** (Simon's Corollary 4,
`p = ∞`): under the hypotheses of `exists_isCompact_closure_of_bounded_of_bounded_deriv` for a
sequence `f n`, the continuous representatives `v n` of `i ∘ f n` have a subsequence converging
uniformly on `[a, b]` to a continuous function `w : C([a, b]; B)`. -/
theorem exists_subseq_tendstoUniformly_of_bounded_of_bounded_deriv (hab : a < b) (hr : 1 < r)
    (hi : IsCompactOperator i) (hj : Function.Injective j) {f : ℕ → ℝ → X} {g : ℕ → ℝ → Y}
    {C C' : ℝ≥0} (hfC : ∀ n, eLpNorm (f n) ∞ (volume.restrict (Ioo a b)) ≤ C)
    (hg : ∀ n, HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ j (i (f n t))) 1 (g n))
    (hgC : ∀ n, eLpNorm (g n) r (volume.restrict (Ioo a b)) ≤ C') :
    ∃ v : ℕ → C(Icc a b, B),
      (∀ n, (fun t ↦ i (f n t)) =ᵐ[volume.restrict (Ioo a b)] IccExtend hab.le (v n)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : C(Icc a b, B),
        TendstoUniformly (fun n ↦ ⇑(v (φ n))) w atTop := by
  obtain ⟨v, hv, hK⟩ := exists_isCompact_closure_of_bounded_of_bounded_deriv hab hr hi hj hfC hg hgC
  obtain ⟨w, -, φ, hφ, hlim⟩ := hK.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  exact ⟨v, hv, φ, hφ, w, ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim⟩

end TimeDependent

end PDEResLib
