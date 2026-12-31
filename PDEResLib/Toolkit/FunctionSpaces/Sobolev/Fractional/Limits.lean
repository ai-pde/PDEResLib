import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Space

/-!
# Lower semicontinuity and limits in `W^{s,p}(Ω; F)`

Lower semicontinuity of the homogeneous seminorm of order `s` on `W^{⌊s⌋₊,p}(Ω; F)`, and its
consequences for the bundled space `W^{s,p}(Ω; F)` (`Sobolev/Fractional/Space.lean`): balls of
`W^{s,p}` are closed for the topology of `W^{⌊s⌋₊,p}`, and convergence in `W^{s,p}` is
convergence in `W^{⌊s⌋₊,p}` plus convergence of the top-order seminorm.

## Main results

* `lowerSemicontinuous_homogeneousWspENorm`, `homogeneousWspENorm_le_of_tendsto`: lower
  semicontinuity along `W^{⌊s⌋₊,p}` convergence; `memWsp_of_tendsto`: the limit of a sequence with
  bounded seminorm lies in `W^{s,p}`.
* `WspSpace.norm_le_of_tendsto`, `WspSpace.exists_norm_le_of_tendsto`: if `uᵢ ∈ W^{s,p}` with
  `‖uᵢ‖_{W^{s,p}} ≤ C` converge in `W^{⌊s⌋₊,p}` to `v`, then `v ∈ W^{s,p}` and
  `‖v‖_{W^{s,p}} ≤ C`.
* `WspSpace.tendsto_iff`, `WspSpace.tendsto_iff_homogeneousWspENorm`: convergence in `W^{s,p}`.

## Implementation notes

All results hold for every `1 ≤ p ≤ ∞` and every measure `μ`; the filters are arbitrary
(nontrivial where a bound is passed to the limit).
-/

open MeasureTheory TopologicalSpace Filter Topology
open scoped ENNReal

noncomputable section

namespace PDEResLib

/-! ### The homogeneous seminorm -/

section Semicontinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {s : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {ι : Type*} {l : Filter ι}

/-- The homogeneous seminorm of order `s` is **lower semicontinuous** on `W^{⌊s⌋₊,p}(Ω; F)`. -/
theorem lowerSemicontinuous_homogeneousWspENorm :
    LowerSemicontinuous fun v : WkpSpace μ Ω p ⌊s⌋₊ F ↦ homogeneousWspENorm μ Ω p s v := by
  by_cases hs : Int.fract s = 0
  · have e : (fun v : WkpSpace μ Ω p ⌊s⌋₊ F ↦ homogeneousWspENorm μ Ω p s v) =
        fun v ↦ ‖v.derivLp ⌊s⌋₊ le_rfl‖ₑ := by
      funext v
      rw [homogeneousWspENorm_of_fract_eq_zero hs, WkpSpace.homogeneousWkpENorm_eq_enorm_derivLp]
    rw [e]
    exact (continuous_eNorm.comp (WkpSpace.continuous_derivLp _ _)).lowerSemicontinuous
  · have e : (fun v : WkpSpace μ Ω p ⌊s⌋₊ F ↦ homogeneousWspENorm μ Ω p s v) =
        (fun g : Lp (FrobeniusMultilinear E F ⌊s⌋₊) p (μ.restrict Ω) ↦
          fracDiffENorm μ Ω p (Int.fract s) g) ∘ WkpSpace.derivLp ⌊s⌋₊ le_rfl := by
      funext v
      exact v.homogeneousWspENorm_eq_fracDiffENorm_derivLp hs
    rw [e]
    exact lowerSemicontinuous_fracDiffENorm.comp (WkpSpace.continuous_derivLp _ _)

/-- **Lower semicontinuity**: if `uᵢ → v` in `W^{⌊s⌋₊,p}(Ω; F)` and eventually
`homogeneousWspENorm μ Ω p s uᵢ ≤ S`, then `homogeneousWspENorm μ Ω p s v ≤ S`. -/
theorem homogeneousWspENorm_le_of_tendsto [l.NeBot] {u : ι → WkpSpace μ Ω p ⌊s⌋₊ F}
    {v : WkpSpace μ Ω p ⌊s⌋₊ F} (hu : Tendsto u l (𝓝 v)) {S : ℝ≥0∞}
    (hS : ∀ᶠ i in l, homogeneousWspENorm μ Ω p s (u i) ≤ S) :
    homogeneousWspENorm μ Ω p s v ≤ S :=
  (lowerSemicontinuous_homogeneousWspENorm.isClosed_preimage S).mem_of_tendsto hu hS

/-- A limit in `W^{⌊s⌋₊,p}(Ω; F)` of functions with bounded homogeneous seminorm of order `s` lies
in `W^{s,p}(Ω; F)`. -/
theorem memWsp_of_tendsto [l.NeBot] {u : ι → WkpSpace μ Ω p ⌊s⌋₊ F} {v : WkpSpace μ Ω p ⌊s⌋₊ F}
    (hu : Tendsto u l (𝓝 v)) {S : ℝ≥0∞} (hS : ∀ᶠ i in l, homogeneousWspENorm μ Ω p s (u i) ≤ S)
    (hS' : S ≠ ⊤) : MemWsp μ Ω p s v :=
  memWsp_iff_memWkp_and_homogeneousWspENorm_lt_top.2
    ⟨v.memWkp, (homogeneousWspENorm_le_of_tendsto hu hS).trans_lt hS'.lt_top⟩

/-! ### The bundled space -/

namespace WspSpace

variable (s) in
/-- The second component of the `W^{s,p}` norm of `v ∈ W^{⌊s⌋₊,p}` (auxiliary): the homogeneous
seminorm of order `s` for noninteger `s`, and `0` otherwise. -/
private def topSeminorm (v : WkpSpace μ Ω p ⌊s⌋₊ F) : ℝ≥0∞ :=
  if Int.fract s = 0 then 0 else homogeneousWspENorm μ Ω p s v

/-- The norm of the fractional difference quotient is the top-order seminorm. -/
private theorem enorm_fracDiffQuotLp_eq_topSeminorm (u : WspSpace μ Ω p s F) :
    ‖u.fracDiffQuotLp‖ₑ = topSeminorm s u.toWkpSpace := by
  rw [topSeminorm]
  split_ifs with hs
  · simp [fracDiffQuotLp_of_fract_eq_zero hs]
  · exact enorm_fracDiffQuotLp hs u

/-- The top-order fractional seminorm is lower semicontinuous. -/
private theorem lowerSemicontinuous_topSeminorm :
    LowerSemicontinuous (topSeminorm (μ := μ) (Ω := Ω) (p := p) (F := F) s) := by
  by_cases hs : Int.fract s = 0
  · have e : topSeminorm (μ := μ) (Ω := Ω) (p := p) (F := F) s = fun _ ↦ 0 :=
      funext fun _ ↦ ite_eq_left hs
    rw [e]
    exact lowerSemicontinuous_const
  · have e : topSeminorm (μ := μ) (Ω := Ω) (p := p) (F := F) s =
        fun v : WkpSpace μ Ω p ⌊s⌋₊ F ↦ homogeneousWspENorm μ Ω p s v :=
      funext fun _ ↦ ite_eq_right hs
    rw [e]
    exact lowerSemicontinuous_homogeneousWspENorm

/-- **Lower semicontinuity of the norm**: if `uᵢ → w` in `W^{⌊s⌋₊,p}(Ω; F)` and eventually
`‖uᵢ‖_{W^{s,p}} ≤ C`, then `‖w‖_{W^{s,p}} ≤ C`. -/
theorem norm_le_of_tendsto [l.NeBot] {u : ι → WspSpace μ Ω p s F} {w : WspSpace μ Ω p s F}
    (hu : Tendsto (fun i ↦ (u i).toWkpSpace) l (𝓝 w.toWkpSpace)) {C : ℝ}
    (hC : ∀ᶠ i in l, ‖u i‖ ≤ C) : ‖w‖ ≤ C := by
  have hC0 : 0 ≤ C := let ⟨i, hi⟩ := hC.exists; (norm_nonneg _).trans hi
  rw [← ENNReal.ofReal_le_ofReal_iff hC0, ofReal_norm]
  have hle : ∀ᶠ i in l, ‖u i‖ₑ ≤ ENNReal.ofReal C :=
    hC.mono fun i hi ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hi
  rcases eq_or_ne p ∞ with rfl | hp
  · have key : ∀ u : WspSpace μ Ω ∞ s F,
        ‖u‖ₑ = max ‖u.toWkpSpace‖ₑ (topSeminorm s u.toWkpSpace) := by
      intro u
      rw [← enorm_fracDiffQuotLp_eq_topSeminorm, ← ofReal_norm, norm_eq_max, ENNReal.ofReal_max,
        ofReal_norm, ofReal_norm]
    have hΦ : LowerSemicontinuous fun v : WkpSpace μ Ω ∞ ⌊s⌋₊ F ↦
        max ‖v‖ₑ (topSeminorm s v) :=
      continuous_eNorm.lowerSemicontinuous.sup lowerSemicontinuous_topSeminorm
    rw [key]
    exact (hΦ.isClosed_preimage _).mem_of_tendsto hu (hle.mono fun i hi ↦ by rwa [key] at hi)
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    have key : ∀ u : WspSpace μ Ω p s F, ‖u‖ₑ = (‖u.toWkpSpace‖ₑ ^ p.toReal +
        topSeminorm s u.toWkpSpace ^ p.toReal) ^ (1 / p.toReal) := by
      intro u
      rw [← enorm_fracDiffQuotLp_eq_topSeminorm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        norm_eq_add hp, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    have hΦ : LowerSemicontinuous fun v : WkpSpace μ Ω p ⌊s⌋₊ F ↦
        (‖v‖ₑ ^ p.toReal + topSeminorm s v ^ p.toReal) ^ (1 / p.toReal) := by
      have h₁ : LowerSemicontinuous fun v : WkpSpace μ Ω p ⌊s⌋₊ F ↦
          ‖v‖ₑ ^ p.toReal + topSeminorm s v ^ p.toReal :=
        (ENNReal.continuous_rpow_const.comp continuous_eNorm).lowerSemicontinuous.add
          (ENNReal.continuous_rpow_const.comp_lowerSemicontinuous lowerSemicontinuous_topSeminorm
            (ENNReal.monotone_rpow_of_nonneg hp0.le))
      exact ENNReal.continuous_rpow_const.comp_lowerSemicontinuous h₁
        (ENNReal.monotone_rpow_of_nonneg (by positivity))
    rw [key]
    exact (hΦ.isClosed_preimage _).mem_of_tendsto hu (hle.mono fun i hi ↦ by rwa [key] at hi)

/-- **Weak closedness of balls**: if `uᵢ ∈ W^{s,p}(Ω; F)` converge to `v` in `W^{⌊s⌋₊,p}(Ω; F)`
and eventually `‖uᵢ‖_{W^{s,p}} ≤ C`, then `v ∈ W^{s,p}(Ω; F)` and `‖v‖_{W^{s,p}} ≤ C`. -/
theorem exists_norm_le_of_tendsto [l.NeBot] {u : ι → WspSpace μ Ω p s F}
    {v : WkpSpace μ Ω p ⌊s⌋₊ F} (hu : Tendsto (fun i ↦ (u i).toWkpSpace) l (𝓝 v)) {C : ℝ}
    (hC : ∀ᶠ i in l, ‖u i‖ ≤ C) : ∃ w : WspSpace μ Ω p s F, w.toWkpSpace = v ∧ ‖w‖ ≤ C := by
  have hmem : MemWsp μ Ω p s v := by
    by_cases hs : Int.fract s = 0
    · exact (memWsp_iff_of_fract_eq_zero hs).2 v.memWkp
    refine memWsp_of_tendsto hu (S := ENNReal.ofReal C) (hC.mono fun i hi ↦ ?_)
      ENNReal.ofReal_ne_top
    refine (homogeneousWspENorm_le_enorm hs (u i)).trans ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hi
  exact ⟨ofWkpSpace v hmem, rfl, norm_le_of_tendsto hu hC⟩

/-- **Convergence in `W^{s,p}`**: `uᵢ → w` iff `uᵢ → w` in `W^{⌊s⌋₊,p}` and the difference
quotients of `D^k uᵢ` converge in `Lᵖ(Ω × Ω)`. -/
theorem tendsto_iff {u : ι → WspSpace μ Ω p s F} {w : WspSpace μ Ω p s F} :
    Tendsto u l (𝓝 w) ↔ Tendsto (fun i ↦ (u i).toWkpSpace) l (𝓝 w.toWkpSpace) ∧
      Tendsto (fun i ↦ (u i).fracDiffQuotLp) l (𝓝 w.fracDiffQuotLp) := by
  rw [tendsto_iff_norm_sub_tendsto_zero (f := u),
    tendsto_iff_norm_sub_tendsto_zero (f := fun i ↦ (u i).toWkpSpace),
    tendsto_iff_norm_sub_tendsto_zero (f := fun i ↦ (u i).fracDiffQuotLp)]
  refine ⟨fun h ↦ ⟨squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) h,
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) h⟩, fun h ↦ ?_⟩
  · rw [← toWkpSpace_sub]
    exact norm_toWkpSpace_le _
  · rw [← fracDiffQuotLp_sub]
    exact norm_fracDiffQuotLp_le _
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ (norm_le_add (u i - w)).trans_eq ?_)
      (by simpa using h.1.add h.2)
    rw [toWkpSpace_sub, fracDiffQuotLp_sub]

/-- **Convergence in `W^{s,p}`**, noninteger `s`: `uᵢ → w` iff `uᵢ → w` in `W^{⌊s⌋₊,p}` and
`homogeneousWspENorm μ Ω p s (uᵢ - w) → 0`. -/
theorem tendsto_iff_homogeneousWspENorm (hs : Int.fract s ≠ 0) {u : ι → WspSpace μ Ω p s F}
    {w : WspSpace μ Ω p s F} :
    Tendsto u l (𝓝 w) ↔ Tendsto (fun i ↦ (u i).toWkpSpace) l (𝓝 w.toWkpSpace) ∧
      Tendsto (fun i ↦ homogeneousWspENorm μ Ω p s (⇑(u i) - ⇑w)) l (𝓝 0) := by
  rw [tendsto_iff, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine and_congr_right' (tendsto_congr fun i ↦ ?_)
  rw [← eLpNorm_congr_ae (Lp.coeFn_sub _ _), ← Lp.eNorm_def, ← fracDiffQuotLp_sub,
    enorm_fracDiffQuotLp hs]
  exact homogeneousWspENorm_congr_ae (Lp.coeFn_sub _ _)

end WspSpace

end Semicontinuity

end PDEResLib
