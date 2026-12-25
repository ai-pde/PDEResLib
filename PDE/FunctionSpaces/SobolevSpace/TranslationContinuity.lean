import PDE.FunctionSpaces.SobolevSpace.TestFunctionsDenseWkp

/-!
# Continuity of translations in `L^p(ℝᵈ)` and `W^{k,p}(ℝᵈ)`

* `Sobolev.tendsto_eLpNorm_translate_sub`: for `f ∈ L^p(ℝᵈ)`, `1 ≤ p < ∞`,
  `‖f(· + h) − f‖_p → 0` as `h → 0` (approximate `f` in `L^p` by a continuous compactly supported
  `g`, which is uniformly continuous; the translation is an isometry of `L^p`).
* `Sobolev.translateWkp h u ∈ W^{k,p}(ℝᵈ)` is the translate `τ_h u = u(· + h)` of
  `u ∈ W^{k,p}(ℝᵈ)`; its weak derivatives are the translates of the weak derivatives of `u`
  (`Sobolev.weakDeriv_translateWkp_ae`), because `∫ u(x+h) ∂ˢψ(x) dx = ∫ u(y) ∂ˢ[ψ(· − h)](y) dy`.
* `Sobolev.tendsto_translateWkp`: **translations are continuous in `W^{k,p}(ℝᵈ)`**,
  `τ_h u → u` in `W^{k,p}` as `h → 0` (`1 ≤ p < ∞`), since every component
  `‖D^s(τ_h u) − D^s u‖_p = ‖τ_h(D^s u) − D^s u‖_p → 0`.
-/

open MeasureTheory ENNReal Filter Topology Metric Set
open scoped Convolution

namespace Sobolev

variable {d : ℕ+}

/-! ## Continuity of translations in `L^p(ℝᵈ)` -/

/-- Translation is an `L^p` isometry: `‖f(· + h)‖_p = ‖f‖_p`. -/
theorem eLpNorm_translate_eq {p : ℝ≥0∞} {f : (Fin d → ℝ) → ℝ} (hf : AEStronglyMeasurable f volume)
    (h : Fin d → ℝ) : eLpNorm (fun x => f (x + h)) p volume = eLpNorm f p volume :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_add_right volume h)

/-- Continuity of translations for continuous compactly supported functions. -/
theorem tendsto_eLpNorm_translate_sub_of_continuous {p : ℝ≥0∞}
    {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun h : Fin d → ℝ => eLpNorm (fun x => g (x + h) - g x) p volume) (𝓝 0) (𝓝 0) := by
  set K : Set (Fin d → ℝ) := cthickening 1 (tsupport g) with hK
  have hKc : IsCompact K := hgc.cthickening
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  set A : ℝ≥0∞ := volume K ^ p.toReal⁻¹ with hA
  have hA_ne : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hKc.measure_lt_top.ne
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- choose `δ > 0` with `A * ofReal δ ≤ ε`
  have hlim : Tendsto (fun δ : ℝ => A * ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have := ENNReal.Tendsto.const_mul h1 (Or.inr hA_ne)
    simpa using this
  obtain ⟨δ, hδε, hδ⟩ := ((ENNReal.tendsto_nhds_zero.mp hlim ε hε).and self_mem_nhdsWithin).exists
  have hδ0 : 0 < δ := hδ
  -- uniform continuity of `g`
  obtain ⟨η, hη0, hη⟩ := Metric.uniformContinuous_iff.mp
    (hgc.uniformContinuous_of_continuous hg) δ hδ0
  have hmem : Metric.ball (0 : Fin d → ℝ) (min η 1) ∈ 𝓝 (0 : Fin d → ℝ) :=
    Metric.ball_mem_nhds _ (lt_min hη0 one_pos)
  filter_upwards [hmem] with h hh
  rw [mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := (lt_of_lt_of_le hh (min_le_right _ _)).le
  have hhη : ‖h‖ < η := lt_of_lt_of_le hh (min_le_left _ _)
  -- the difference is supported in `K`
  have hsupp : (fun x => g (x + h) - g x) = K.indicator (fun x => g (x + h) - g x) := by
    funext x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have h1 : x ∉ tsupport g := fun hx' => hx (self_subset_cthickening _ hx')
      have h2 : x + h ∉ tsupport g := fun hx' =>
        hx (Metric.mem_cthickening_of_dist_le x (x + h) 1 (tsupport g) hx'
          (by rw [dist_eq_norm, sub_add_cancel_left, norm_neg]; exact hh1))
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2, sub_zero]
  -- pointwise bound by `δ`
  have hbound : ∀ x, ‖g (x + h) - g x‖ ≤ δ := by
    intro x
    have := hη (a := x + h) (b := x) (by rw [dist_eq_norm, add_sub_cancel_left]; exact hhη)
    rw [Real.dist_eq] at this
    exact this.le
  calc eLpNorm (fun x => g (x + h) - g x) p volume
      = eLpNorm (K.indicator fun x => g (x + h) - g x) p volume := by rw [← hsupp]
    _ = eLpNorm (fun x => g (x + h) - g x) p (volume.restrict K) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hKm
    _ ≤ (volume.restrict K) univ ^ p.toReal⁻¹ * ENNReal.ofReal δ :=
        eLpNorm_le_of_ae_bound (ae_of_all _ hbound)
    _ = A * ENNReal.ofReal δ := by rw [Measure.restrict_apply_univ]
    _ ≤ ε := hδε

/-- **Continuity of translations in `L^p(ℝᵈ)`**, `1 ≤ p < ∞`: `‖f(· + h) − f‖_p → 0` as `h → 0`. -/
theorem tendsto_eLpNorm_translate_sub {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f p volume) :
    Tendsto (fun h : Fin d → ℝ => eLpNorm (fun x => f (x + h) - f x) p volume) (𝓝 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : ε / 3 ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hε.ne']
  obtain ⟨g, hgc, hfg, hg, hgLp⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hpt hε3
  have hcont := tendsto_eLpNorm_translate_sub_of_continuous hg hgc (p := p)
  rw [ENNReal.tendsto_nhds_zero] at hcont
  filter_upwards [hcont (ε / 3) (pos_iff_ne_zero.mpr hε3)] with h hh
  have hmp : MeasurePreserving (fun x : Fin d → ℝ => x + h) volume volume :=
    measurePreserving_add_right volume h
  have hf_h : AEStronglyMeasurable (fun x => f (x + h)) volume :=
    hf.1.comp_measurePreserving hmp
  have hg_h : AEStronglyMeasurable (fun x => g (x + h)) volume :=
    (hg.comp (continuous_add_const h)).aestronglyMeasurable
  have hsplit : (fun x => f (x + h) - f x) = fun x =>
      ((f (x + h) - g (x + h)) + (g (x + h) - g x)) + (g x - f x) := by
    funext x; ring
  have h1 : eLpNorm (fun x => f (x + h) - g (x + h)) p volume ≤ ε / 3 := by
    have := eLpNorm_translate_eq (p := p) (hf.1.sub hg.aestronglyMeasurable) h
    simp only [Pi.sub_apply] at this
    rw [this]; exact hfg
  have h3 : eLpNorm (fun x => g x - f x) p volume ≤ ε / 3 := by
    have : (fun x => g x - f x) = g - f := rfl
    rw [this, eLpNorm_sub_comm]; exact hfg
  calc eLpNorm (fun x => f (x + h) - f x) p volume
      = eLpNorm (fun x => ((f (x + h) - g (x + h)) + (g (x + h) - g x)) + (g x - f x)) p volume := by
        rw [hsplit]
    _ ≤ eLpNorm (fun x => (f (x + h) - g (x + h)) + (g (x + h) - g x)) p volume
        + eLpNorm (fun x => g x - f x) p volume :=
        eLpNorm_add_le ((hf_h.sub hg_h).add (hg_h.sub hg.aestronglyMeasurable))
          (hg.aestronglyMeasurable.sub hf.1) hp1
    _ ≤ (eLpNorm (fun x => f (x + h) - g (x + h)) p volume
        + eLpNorm (fun x => g (x + h) - g x) p volume) + eLpNorm (fun x => g x - f x) p volume :=
        add_le_add (eLpNorm_add_le (hf_h.sub hg_h) (hg_h.sub hg.aestronglyMeasurable) hp1) le_rfl
    _ ≤ (ε / 3 + ε / 3) + ε / 3 := add_le_add (add_le_add h1 hh) h3
    _ = ε := ENNReal.add_thirds ε

/-! ## Translations of Sobolev functions on `ℝᵈ` -/

theorem muU_univ_eq_volume : μU d Set.univ = volume := by
  unfold μU; exact Measure.restrict_univ

theorem integral_muU_univ (F : (Fin d → ℝ) → ℝ) :
    ∫ x, F x ∂(μU d Set.univ) = ∫ x, F x ∂volume := by
  rw [muU_univ_eq_volume]

theorem eLpNorm_muU_univ (F : (Fin d → ℝ) → ℝ) (p : ℝ≥0∞) :
    eLpNorm F p (μU d Set.univ) = eLpNorm F p volume := by
  rw [muU_univ_eq_volume]

theorem measurePreserving_add_right_muU (h : Fin d → ℝ) :
    MeasurePreserving (fun x : Fin d → ℝ => x + h) (μU d Set.univ) (μU d Set.univ) := by
  rw [muU_univ_eq_volume]; exact measurePreserving_add_right volume h

/-- The translate `τ_h f = f(· + h)` of an `L¹_loc(ℝᵈ)` class. -/
noncomputable def translateClass (h : Fin d → ℝ) (f : Lp_locU d 1 Set.univ) : Lp_locU d 1 Set.univ :=
  ⟨(f : (Fin d → ℝ) →ₘ[μU d Set.univ] ℝ).compMeasurePreserving (fun x => x + h)
      (measurePreserving_add_right_muU h), by
    intro C hC _
    have hCh : IsCompact ((fun x : Fin d → ℝ => x + h) '' C) := hC.image (continuous_add_const h)
    have hpre : (fun x : Fin d → ℝ => x + h) ⁻¹' ((fun x : Fin d → ℝ => x + h) '' C) = C :=
      Set.preimage_image_eq C (add_left_injective h)
    have hmp : MeasurePreserving (fun x : Fin d → ℝ => x + h) (volume.restrict C)
        (volume.restrict ((fun x : Fin d → ℝ => x + h) '' C)) := by
      have := (measurePreserving_add_right volume h).restrict_preimage hCh.isClosed.measurableSet
      rwa [hpre] at this
    have h1 : MemLp (fun x => (f : (Fin d → ℝ) → ℝ) (x + h)) 1 (volume.restrict C) :=
      (f.prop _ hCh (subset_univ _)).comp_measurePreserving hmp
    refine (memLp_congr_ae ?_).mpr h1
    have hae : ⇑((f : (Fin d → ℝ) →ₘ[μU d Set.univ] ℝ).compMeasurePreserving (fun x => x + h)
        (measurePreserving_add_right_muU h)) =ᵐ[volume] fun x => (f : (Fin d → ℝ) → ℝ) (x + h) := by
      have := AEEqFun.coeFn_compMeasurePreserving (f : (Fin d → ℝ) →ₘ[μU d Set.univ] ℝ)
        (measurePreserving_add_right_muU h)
      have hfilt : ae (μU d Set.univ) = ae (volume : Measure (Fin d → ℝ)) := by
        rw [muU_univ_eq_volume]
      rw [hfilt] at this
      exact this
    exact ae_restrict_of_ae hae⟩

theorem translateClass_coe (h : Fin d → ℝ) (f : Lp_locU d 1 Set.univ) :
    ((translateClass h f : Lp_locU d 1 Set.univ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d Set.univ] fun x => (f : (Fin d → ℝ) → ℝ) (x + h) :=
  AEEqFun.coeFn_compMeasurePreserving _ (measurePreserving_add_right_muU h)

/-- The shifted test function `ψ(· − h)` is again a test function on `ℝᵈ`. -/
theorem shift_mem_Cc_infty {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_infty d) (h : Fin d → ℝ) :
    (fun y => ψ (y - h)) ∈ Cc_infty d := by
  refine ⟨?_, subset_univ _, hψ.2.2.comp (contDiff_id.sub contDiff_const)⟩
  have : (fun y => ψ (y - h)) = ψ ∘ (Homeomorph.subRight h) := by
    funext y; simp [Homeomorph.subRight]
  rw [this]
  exact hψ.1.comp_homeomorph _

/-- **Weak derivatives commute with translation**: if `Df = D^s f` weakly, then
`τ_h Df = D^s (τ_h f)` weakly. -/
theorem isWeakMultiDerivU_translateClass {n : ℕ} (s : Fin n → Fin d)
    {f Df : Lp_locU d 1 Set.univ} (hf : IsWeakMultiDerivU Set.univ s f Df) (h : Fin d → ℝ) :
    IsWeakMultiDerivU Set.univ s (translateClass h f) (translateClass h Df) := by
  intro ψ hψ
  have hψ' := shift_mem_Cc_infty hψ h
  have hD : ∀ y, iteratedFDeriv ℝ n (fun z => ψ (z - h)) y (unitSeq s)
      = iteratedFDeriv ℝ n ψ (y - h) (unitSeq s) := by
    intro y; rw [iteratedFDeriv_comp_sub']
  have step1 : ∫ x, ((translateClass h f : Lp_locU d 1 Set.univ) : (Fin d → ℝ) → ℝ) x •
        iteratedFDeriv ℝ n ψ x (unitSeq s) ∂(μU d Set.univ)
      = ∫ x, (f : (Fin d → ℝ) → ℝ) (x + h) • iteratedFDeriv ℝ n ψ x (unitSeq s) ∂(μU d Set.univ) := by
    refine integral_congr_ae ?_
    filter_upwards [translateClass_coe h f] with x hx
    rw [hx]
  have step2 : ∫ x, (f : (Fin d → ℝ) → ℝ) (x + h) • iteratedFDeriv ℝ n ψ x (unitSeq s) ∂(μU d Set.univ)
      = ∫ y, (f : (Fin d → ℝ) → ℝ) y • iteratedFDeriv ℝ n ψ (y - h) (unitSeq s) ∂(μU d Set.univ) := by
    rw [integral_muU_univ, integral_muU_univ]
    have := integral_add_right_eq_self (μ := volume)
      (fun y => (f : (Fin d → ℝ) → ℝ) y • iteratedFDeriv ℝ n ψ (y - h) (unitSeq s)) h
    simp only [add_sub_cancel_right] at this
    exact this
  have step3 : ∫ y, (f : (Fin d → ℝ) → ℝ) y • iteratedFDeriv ℝ n ψ (y - h) (unitSeq s) ∂(μU d Set.univ)
      = ∫ y, (f : (Fin d → ℝ) → ℝ) y • iteratedFDeriv ℝ n (fun z => ψ (z - h)) y (unitSeq s)
          ∂(μU d Set.univ) := by
    congr 1; funext y; rw [hD]
  have step4 := hf (fun z => ψ (z - h)) hψ'
  have step5 : ∫ y, ψ (y - h) • (Df : (Fin d → ℝ) → ℝ) y ∂(μU d Set.univ)
      = ∫ x, ψ x • (Df : (Fin d → ℝ) → ℝ) (x + h) ∂(μU d Set.univ) := by
    rw [integral_muU_univ, integral_muU_univ]
    have := integral_add_right_eq_self (μ := volume)
      (fun y => ψ (y - h) • (Df : (Fin d → ℝ) → ℝ) y) h
    simp only [add_sub_cancel_right] at this
    exact this.symm
  have step6 : ∫ x, ψ x • (Df : (Fin d → ℝ) → ℝ) (x + h) ∂(μU d Set.univ)
      = ∫ x, ψ x • ((translateClass h Df : Lp_locU d 1 Set.univ) : (Fin d → ℝ) → ℝ) x
          ∂(μU d Set.univ) := by
    refine integral_congr_ae ?_
    filter_upwards [translateClass_coe h Df] with x hx
    rw [hx]
  rw [step1, step2, step3, step4, step5, step6]

/-- The translate `τ_h u = u(· + h) ∈ W^{k,p}(ℝᵈ)` of `u ∈ W^{k,p}(ℝᵈ)`. -/
noncomputable def translateWkp {k : ℕ} {p : ℝ≥0∞} (h : Fin d → ℝ)
    (u : WkpU d k p Set.univ isOpen_univ) : WkpU d k p Set.univ isOpen_univ :=
  ⟨translateClass h u.val, by
    refine ⟨?_, fun n hn s => ?_⟩
    · refine (memLp_congr_ae (translateClass_coe h u.val)).mpr ?_
      exact (WkpU.memLp u).comp_measurePreserving (measurePreserving_add_right_muU h)
    · have hIs := isWeakMultiDerivU_translateClass s
        (WeakmultiderivU_spec Set.univ u.val s (WkpU.hasWeakDeriv u n hn s)) h
      refine ⟨⟨_, hIs⟩, ?_⟩
      have huniq := WeakmultiderivU_unique isOpen_univ s (translateClass h u.val) ⟨_, hIs⟩ _ hIs
      refine (memLp_congr_ae huniq).mpr ?_
      refine (memLp_congr_ae (translateClass_coe h _)).mpr ?_
      exact (WkpU.weakDeriv_memLp u n hn s).comp_measurePreserving
        (measurePreserving_add_right_muU h)⟩

theorem translateWkp_coe {k : ℕ} {p : ℝ≥0∞} (h : Fin d → ℝ) (u : WkpU d k p Set.univ isOpen_univ) :
    ⇑(translateWkp h u) =ᵐ[μU d Set.univ] fun x => u (x + h) :=
  translateClass_coe h u.val

/-- `D^s (τ_h u) = τ_h (D^s u)` a.e. -/
theorem weakDeriv_translateWkp_ae {k : ℕ} {p : ℝ≥0∞} (h : Fin d → ℝ)
    (u : WkpU d k p Set.univ isOpen_univ) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    (WkpU.weakDeriv (translateWkp h u) n hn s : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d Set.univ] fun x => (WkpU.weakDeriv u n hn s : (Fin d → ℝ) → ℝ) (x + h) := by
  have hIs := isWeakMultiDerivU_translateClass s
    (WeakmultiderivU_spec Set.univ u.val s (WkpU.hasWeakDeriv u n hn s)) h
  have huniq := WeakmultiderivU_unique isOpen_univ s (translateClass h u.val)
    (WkpU.hasWeakDeriv (translateWkp h u) n hn s) _ hIs
  exact huniq.trans (translateClass_coe h _)

/-! ## Continuity of translations in `W^{k,p}(ℝᵈ)` -/

/-- If every component `‖D^s(g j)‖_p → 0`, then `‖g j‖_{W^{k,p}} → 0`. -/
theorem WkpU.tendsto_norm_zero_of_derivELpNorm {U : Set (Fin d → ℝ)} {hU : IsOpen U} {k : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} {l : Filter ι} {g : ι → WkpU d k p U hU}
    (h : ∀ (n : Fin (k + 1)) (s : Fin n.val → Fin d),
      Tendsto (fun j => WkpU.derivELpNorm (g j) n.val s) l (𝓝 0)) :
    Tendsto (fun j => ‖g j‖) l (𝓝 0) := by
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => WkpU.norm_le_sum_derivELpNorm (g j)) ?_
  simpa using tendsto_finsetSum Finset.univ fun n _ =>
    tendsto_finsetSum Finset.univ fun s _ =>
      (ENNReal.tendsto_toReal zero_ne_top).comp (h n s)

/-- Each component of `τ_h u − u` tends to `0` in `L^p` as `h → 0`. -/
theorem tendsto_derivELpNorm_translateWkp_sub {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (u : WkpU d k p Set.univ isOpen_univ) (n : Fin (k + 1)) (s : Fin n.val → Fin d) :
    Tendsto (fun h : Fin d → ℝ => WkpU.derivELpNorm (translateWkp h u - u) n.val s) (𝓝 0) (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  rcases n with ⟨m, hm⟩
  cases m with
  | zero =>
    have hconv := tendsto_eLpNorm_translate_sub hp1 hpt
      ((WkpU.memLp u).mono_measure (le_of_eq muU_univ_eq_volume.symm))
    refine hconv.congr fun h => ?_
    simp only [WkpU.derivELpNorm]
    rw [← eLpNorm_muU_univ]
    refine eLpNorm_congr_ae ?_
    filter_upwards [WkpU.coeFn_sub' (translateWkp h u) u, translateWkp_coe h u] with x hx1 hx2
    rw [hx1, hx2]
  | succ m =>
    simp only [WkpU.derivELpNorm]
    split_ifs with hn
    · have hconv := tendsto_eLpNorm_translate_sub hp1 hpt
        ((WkpU.weakDeriv_memLp u ⟨m + 1, Nat.succ_pos m⟩ hn s).mono_measure (le_of_eq muU_univ_eq_volume.symm))
      refine hconv.congr fun h => ?_
      rw [← eLpNorm_muU_univ]
      refine eLpNorm_congr_ae ?_
      filter_upwards [WkpU.weakDeriv_sub (translateWkp h u) u ⟨m + 1, Nat.succ_pos m⟩ hn s,
        weakDeriv_translateWkp_ae h u ⟨m + 1, Nat.succ_pos m⟩ hn s] with x hx1 hx2
      rw [hx1, hx2]
    · exact tendsto_const_nhds

/-- **Translations are continuous in `W^{k,p}(ℝᵈ)`** (`1 ≤ p < ∞`): `‖τ_h u − u‖_{W^{k,p}} → 0`
as `h → 0`. -/
theorem tendsto_norm_translateWkp_sub {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (u : WkpU d k p Set.univ isOpen_univ) :
    Tendsto (fun h : Fin d → ℝ => ‖translateWkp h u - u‖) (𝓝 0) (𝓝 0) :=
  WkpU.tendsto_norm_zero_of_derivELpNorm fun n s => tendsto_derivELpNorm_translateWkp_sub hpt u n s

/-- **Translations are continuous in `W^{k,p}(ℝᵈ)`** (`1 ≤ p < ∞`): `τ_h u → u` in `W^{k,p}(ℝᵈ)`
as `h → 0`. -/
theorem tendsto_translateWkp {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (u : WkpU d k p Set.univ isOpen_univ) :
    Tendsto (fun h : Fin d → ℝ => translateWkp h u) (𝓝 0) (𝓝 u) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_norm_translateWkp_sub hpt u)

end Sobolev
