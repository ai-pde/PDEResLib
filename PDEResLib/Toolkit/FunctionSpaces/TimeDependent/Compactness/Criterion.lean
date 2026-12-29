import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.Compactness.CellAverage
import PDEResLib.Toolkit.FunctionalAnalysis.Compactness.EhrlingLemma
import PDEResLib.Toolkit.FunctionalAnalysis.Compactness.TotallyBoundedApproximation

/-!
# Compactness criteria in `Lᵖ(a, b; B)` by cell averages

Let `B` be a real Banach space, `a < b` and `1 ≤ p < ∞`. This file proves the two abstract
steps of J. Simon's compactness theory ("Compact sets in the space `Lᵖ(0, T; B)`", Ann. Mat. Pura
Appl. 1987), with the time translations of Simon replaced by the averages over the cells of
uniform partitions of `(a, b]` (`TimeDependent.cellAverage`).

* **Criterion** (Simon's Theorem 1, sufficient direction, averaging form;
  `TimeDependent.totallyBounded_of_integral_of_cellAverage`): a family `F k ∈ Lᵖ(a, b; B)` is
  totally bounded in `Lᵖ(a, b; B)` if
  1. for all `a ≤ c < d ≤ b`, the integrals `∫_c^d F k` form a totally bounded subset of `B`, and
  2. `F k` is approximated by its cell averages uniformly in `k`: for every `ε > 0` there is
     `N ≥ 1` with `‖F k - cellAverage a b N (F k)‖_{Lᵖ(a, b; B)} ≤ ε` for all `k`.
* **Compact embedding** (Simon's Theorem 5, averaging form;
  `TimeDependent.totallyBounded_of_bounded_of_cellAverage`): let `X`, `B`, `Y` be Banach spaces,
  `i : X → B` a compact operator and `j : B → Y` a continuous injective linear map. If `f k` is
  bounded in `Lᵖ(a, b; X)` and `j ∘ i ∘ f k` is approximated by its cell averages in
  `Lᵖ(a, b; Y)` uniformly in `k`, then `i ∘ f k` is totally bounded in `Lᵖ(a, b; B)`.

The approximation hypothesis of the second statement follows from a bound on the time derivative
(`TimeDependent.eLpNorm_sub_cellAverage_le`); this gives the Aubin–Lions–Simon theorem in
`Compactness/Theorem.lean`.

## Implementation notes

* The cell averages of `F k` at level `N` are the images of the vector of cell means under the
  continuous (Lipschitz) map `(Fin N → B) → Lᵖ(a, b; B)` sending `y` to the step function with
  value `y n` on the `n`-th cell. Since the cell means range in compact sets, the cell averages
  form a relatively compact set, and condition 2 approximates the family by it
  (`TotallyBoundedApprox.totallyBounded_of_approx`).
* The second statement uses Ehrling's lemma
  (`IsCompactOperator.exists_norm_le_mul_add_mul_norm_comp`) pointwise,
  `‖i x‖ ≤ η ‖x‖ + C_η ‖j (i x)‖` with `x = f k t - cellAverage (f k) t`, and the contraction
  `‖cellAverage f‖_{Lᵖ} ≤ ‖f‖_{Lᵖ}` (`TimeDependent.eLpNorm_cellAverage_le`).
* The sets are written `{v : Lp B p _ | ∃ k, v =ᵐ[_] F k}` (the image of the family in `Lp`),
  so no membership proof appears in the statements.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

namespace TimeDependent

variable {B : Type*} [NormedAddCommGroup B] {a b : ℝ} {p : ℝ≥0∞} {ι : Type*}

/-! ### Step functions on the cells -/

/-- The step function with value `y n` on the `n`-th cell of the uniform partition of `(a, b]`
into `N` cells (and `0` elsewhere). -/
private def cellStep (a b : ℝ) (N : ℕ) (y : Fin N → B) (t : ℝ) : B :=
  if h : cellIndex a b N t < N then y ⟨cellIndex a b N t, h⟩ else 0

/-- A step function on the cells is strongly measurable. -/
private theorem stronglyMeasurable_cellStep (N : ℕ) (y : Fin N → B) :
    StronglyMeasurable (cellStep a b N y) := by
  have : cellStep a b N y =
      (fun n : ℕ ↦ if h : n < N then y ⟨n, h⟩ else 0) ∘ cellIndex a b N := rfl
  rw [this]
  exact StronglyMeasurable.of_discrete.comp_measurable measurable_cellIndex

/-- The step functions depend on their values in a `1`-Lipschitz way. -/
private theorem norm_cellStep_sub_le (N : ℕ) (y y' : Fin N → B) (t : ℝ) :
    ‖cellStep a b N y t - cellStep a b N y' t‖ ≤ dist y y' := by
  unfold cellStep
  split_ifs with h
  · rw [← dist_eq_norm]; exact dist_le_pi_dist y y' _
  · simp

/-- A step function on a bounded interval is in `L^p`. -/
private theorem memLp_cellStep (N : ℕ) (y : Fin N → B) :
    MemLp (cellStep a b N y) p (volume.restrict (Ioo a b)) := by
  refine MemLp.of_bound (stronglyMeasurable_cellStep N y).aestronglyMeasurable (dist y 0)
    (Eventually.of_forall fun t ↦ ?_)
  have h := norm_cellStep_sub_le (a := a) (b := b) N y 0 t
  have h0 : cellStep a b N (0 : Fin N → B) t = 0 := by unfold cellStep; split_ifs <;> rfl
  rwa [h0, sub_zero] at h

/-- The step functions as a map `(Fin N → B) → Lᵖ(a, b; B)`. -/
private def cellStepLp (a b : ℝ) (N : ℕ) (y : Fin N → B) :
    Lp B p (volume.restrict (Ioo a b)) :=
  (memLp_cellStep N y).toLp _

/-- The map from the values to the step function in `L^p` is continuous. -/
private theorem continuous_cellStepLp [Fact (1 ≤ p)] (N : ℕ) :
    Continuous (cellStepLp (B := B) (p := p) a b N) := by
  set μ := volume.restrict (Ioo a b)
  refine (LipschitzWith.of_dist_le' (K := (μ univ ^ p.toReal⁻¹).toReal) fun y y' ↦ ?_).continuous
  rw [Lp.dist_def]
  have hae : ⇑(cellStepLp (p := p) a b N y) - ⇑(cellStepLp (p := p) a b N y') =ᵐ[μ]
      cellStep a b N y - cellStep a b N y' :=
    (memLp_cellStep N y).coeFn_toLp.sub (memLp_cellStep N y').coeFn_toLp
  rw [eLpNorm_congr_ae hae]
  have hb := eLpNorm_le_of_ae_bound (f := cellStep a b N y - cellStep a b N y')
    ((memLp_cellStep (p := p) N y).aestronglyMeasurable.sub
      (memLp_cellStep (p := p) N y').aestronglyMeasurable) (p := p) (μ := μ)
    (Eventually.of_forall fun t ↦ norm_cellStep_sub_le (a := a) (b := b) N y y' t)
  have hfin : μ univ ^ p.toReal⁻¹ * ENNReal.ofReal (dist y y') ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (measure_ne_top μ univ)) ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono hfin hb).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal dist_nonneg]

variable [NormedSpace ℝ B]

/-- The step function of the cell means is the cell average. -/
private theorem cellStep_cellMean (hab : a < b) {N : ℕ} (hN : N ≠ 0) (F : ℝ → B) {t : ℝ}
    (ht : t ∈ Ioc a b) :
    cellStep a b N (fun n : Fin N ↦ cellMean a b N F n) t = cellAverage a b N F t := by
  obtain ⟨hlt, -⟩ := cellIndex_lt_and_mem hab hN ht
  simp [cellStep, hlt, cellAverage]

/-! ### The criterion -/

/-- **Compactness criterion in `Lᵖ(a, b; B)` by cell averages** (Simon's Theorem 1, sufficient
direction, with averages over uniform partitions in place of translations): for `1 ≤ p < ∞`, a
family `F k` is totally bounded in `Lᵖ(a, b; B)` if the integrals `∫_c^d F k`
(`a ≤ c < d ≤ b`) form totally bounded subsets of `B` and `F k` is approximated by its cell
averages in `Lᵖ(a, b; B)`, uniformly in `k`. -/
theorem totallyBounded_of_integral_of_cellAverage [CompleteSpace B] [Fact (1 ≤ p)] (hab : a < b)
    {F : ι → ℝ → B}
    (hint : ∀ c d, a ≤ c → c < d → d ≤ b →
      TotallyBounded (range fun k ↦ ∫ t in c..d, F k t))
    (happrox : ∀ ε > 0, ∃ N, N ≠ 0 ∧ ∀ k,
      eLpNorm (F k - cellAverage a b N (F k)) p (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal ε) :
    TotallyBounded
      {v : Lp B p (volume.restrict (Ioo a b)) | ∃ k, v =ᵐ[volume.restrict (Ioo a b)] F k} := by
  refine TotallyBoundedApprox.totallyBounded_of_approx fun ε hε ↦ ?_
  obtain ⟨N, hN, hNε⟩ := happrox ε hε
  set μ := volume.restrict (Ioo a b)
  -- the cell means of the family range in compact sets
  set Q : Fin N → Set B := fun n ↦ (fun x ↦ ((b - a) / N)⁻¹ • x) ''
    closure (range fun k ↦ ∫ t in cellPoint a b N n..cellPoint a b N (n + 1), F k t)
  have hQ : ∀ n, IsCompact (Q n) := fun n ↦ by
    refine IsCompact.image ?_ (continuous_const_smul _)
    have h0 : a ≤ cellPoint a b N n := by
      simpa [cellPoint_zero] using cellPoint_mono (N := N) hab.le (Nat.zero_le n)
    have h1 : cellPoint a b N (n + 1) ≤ b := by
      simpa [cellPoint_self hN] using cellPoint_mono (N := N) hab.le (Nat.succ_le_of_lt n.isLt)
    have h01 : cellPoint a b N n < cellPoint a b N (n + 1) := by
      rw [← sub_pos, cellPoint_succ_sub]
      exact div_pos (sub_pos.2 hab) (by exact_mod_cast Nat.pos_of_ne_zero hN)
    exact isCompact_iff_totallyBounded_isComplete.2
      ⟨(hint _ _ h0 h01 h1).closure, isClosed_closure.isComplete⟩
  refine ⟨cellStepLp a b N '' Set.pi univ Q,
    ((isCompact_univ_pi hQ).image (continuous_cellStepLp N)).totallyBounded, ?_⟩
  rintro v ⟨k, hk⟩
  refine ⟨cellStepLp a b N fun n ↦ cellMean a b N (F k) n,
    ⟨_, fun n _ ↦ ⟨_, subset_closure ⟨k, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  rw [Lp.dist_def]
  have hae : ⇑v - ⇑(cellStepLp (p := p) a b N fun n ↦ cellMean a b N (F k) n) =ᵐ[μ]
      F k - cellAverage a b N (F k) := by
    filter_upwards [hk, (memLp_cellStep (p := p) N fun n ↦ cellMean a b N (F k) n).coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3
    rw [Pi.sub_apply, Pi.sub_apply, h1, cellStepLp, h2,
      cellStep_cellMean hab hN _ (Ioo_subset_Ioc_self h3)]
  rw [eLpNorm_congr_ae hae]
  exact ENNReal.toReal_le_of_le_ofReal hε.le (hNε k)

/-! ### Compact embeddings: Ehrling's lemma -/

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [CompleteSpace B]

/-- **Simon's compactness theorem, averaging form** (Simon's Theorem 5 with averages over uniform
partitions in place of translations): let `i : X → B` be a compact operator and `j : B → Y` a
continuous injective linear map between Banach spaces, and `1 ≤ p < ∞`. If `f k` is bounded in
`Lᵖ(a, b; X)` and `j ∘ i ∘ f k` is approximated by its cell averages in `Lᵖ(a, b; Y)`, uniformly
in `k`, then the family `i ∘ f k` is totally bounded in `Lᵖ(a, b; B)`. -/
theorem totallyBounded_of_bounded_of_cellAverage [Fact (1 ≤ p)] (hab : a < b) (hp : p ≠ ∞)
    {i : X →L[ℝ] B} (hi : IsCompactOperator i) (j : B →L[ℝ] Y) (hj : Function.Injective j)
    {f : ι → ℝ → X} {C : ℝ≥0} (hf : ∀ k, MemLp (f k) p (volume.restrict (Ioo a b)))
    (hfC : ∀ k, eLpNorm (f k) p (volume.restrict (Ioo a b)) ≤ C)
    (happrox : ∀ ε > 0, ∃ N, N ≠ 0 ∧ ∀ k,
      eLpNorm ((fun t ↦ j (i (f k t))) - cellAverage a b N fun t ↦ j (i (f k t))) p
        (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal ε) :
    TotallyBounded {v : Lp B p (volume.restrict (Ioo a b)) |
      ∃ k, v =ᵐ[volume.restrict (Ioo a b)] fun t ↦ i (f k t)} := by
  have hp1 : 1 ≤ p := Fact.out
  set μ := volume.restrict (Ioo a b)
  have hfi : ∀ k, IntegrableOn (f k) (Ioo a b) := fun k ↦ (hf k).integrable hp1
  have hfi' : ∀ k, IntegrableOn (f k) (Ioc a b) := fun k ↦ by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]; exact hfi k
  have hfC' : ∀ k, (eLpNorm (f k) p μ).toReal ≤ C := fun k ↦
    ENNReal.toReal_le_coe_of_le_coe (hfC k)
  refine totallyBounded_of_integral_of_cellAverage hab
    (fun c d hac hcd hdb ↦ ?_) (fun ε hε ↦ ?_)
  · -- the integrals `∫_c^d i ∘ f k = i (∫_c^d f k)` range in the image of a ball
    set R := (b - a) ^ (1 - p.toReal⁻¹) * (C : ℝ)
    have hsub : (range fun k ↦ ∫ t in c..d, i (f k t)) ⊆ i '' Metric.closedBall 0 R := by
      rintro _ ⟨k, rfl⟩
      have hii : IntervalIntegrable (f k) volume c d :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).2
          ((hfi' k).mono_set (Ioc_subset_Ioc hac hdb))
      refine ⟨∫ t in c..d, f k t, ?_, (i.intervalIntegral_comp_comm hii).symm⟩
      rw [mem_closedBall_zero_iff]
      calc ‖∫ t in c..d, f k t‖ ≤ ∫ t in c..d, ‖f k t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hcd.le
        _ = ∫ t in Ioc c d, ‖f k t‖ := intervalIntegral.integral_of_le hcd.le
        _ ≤ ∫ t in Ioc a b, ‖f k t‖ :=
            setIntegral_mono_set (hfi' k).norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall (Ioc_subset_Ioc hac hdb))
        _ = ∫ t in Ioo a b, ‖f k t‖ := integral_Ioc_eq_integral_Ioo
        _ ≤ (b - a) ^ (1 - p.toReal⁻¹) * (eLpNorm (f k) p μ).toReal :=
            setIntegral_norm_le_eLpNorm hab.le hp1 (hf k)
        _ ≤ R := mul_le_mul_of_nonneg_left (hfC' k) (Real.rpow_nonneg (sub_nonneg.2 hab.le) _)
    exact (hi.isCompact_closure_image_of_bounded Metric.isBounded_closedBall).totallyBounded.subset
      (hsub.trans subset_closure)
  · -- Ehrling's lemma, pointwise in time
    set η := ε / (4 * ((C : ℝ) + 1)) with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨Cη, hCη0, hEhr⟩ := hi.exists_norm_le_mul_add_mul_norm_comp j hj hη0
    set ε₂ := ε / (2 * (Cη + 1)) with hε₂
    obtain ⟨N, hN, hNε⟩ := happrox ε₂ (by positivity)
    refine ⟨N, hN, fun k ↦ ?_⟩
    set x : ℝ → X := f k - cellAverage a b N (f k) with hx
    have hxm : AEStronglyMeasurable x μ :=
      (hf k).aestronglyMeasurable.sub (stronglyMeasurable_cellAverage _).aestronglyMeasurable
    have hjixm : AEStronglyMeasurable (fun t ↦ j (i (x t))) μ :=
      (j.comp i).continuous.comp_aestronglyMeasurable hxm
    have hpt : ∀ᵐ t ∂μ, ‖((fun t ↦ i (f k t)) - cellAverage a b N fun t ↦ i (f k t)) t‖ ≤
        ‖η * ‖x t‖ + Cη * ‖j (i (x t))‖‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (by positivity), Pi.sub_apply,
        ← map_cellAverage hab hN i (hfi k) (Ioo_subset_Ioc_self ht), ← map_sub]
      exact hEhr (x t)
    have hjx : (fun t ↦ j (i (x t))) =ᵐ[μ]
        (fun t ↦ j (i (f k t))) - cellAverage a b N fun t ↦ j (i (f k t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h := map_cellAverage hab hN (j.comp i) (hfi k) (Ioo_subset_Ioc_self ht)
      simp only [ContinuousLinearMap.comp_apply] at h
      simp only [hx, Pi.sub_apply, map_sub, h]
    have hxC : eLpNorm x p μ ≤ 2 * C := by
      refine (eLpNorm_sub_le
        hp1).trans ?_
      rw [two_mul]
      exact add_le_add (hfC k)
        ((eLpNorm_cellAverage_le hab hN hp1 hp (hf k).aestronglyMeasurable).trans (hfC k))
    have hjxε : eLpNorm (fun t ↦ j (i (x t))) p μ ≤ ENNReal.ofReal ε₂ := by
      rw [eLpNorm_congr_ae hjx]; exact hNε k
    have hsplit : eLpNorm (fun t ↦ η * ‖x t‖ + Cη * ‖j (i (x t))‖) p μ ≤
        ENNReal.ofReal η * eLpNorm x p μ +
          ENNReal.ofReal Cη * eLpNorm (fun t ↦ j (i (x t))) p μ := by
      refine (eLpNorm_add_le hp1).trans ?_
      gcongr
      · refine (eLpNorm_const_smul_le (c := η) (f := fun t ↦ ‖x t‖)).trans ?_
        rw [eLpNorm_norm _ (by fun_prop), Real.eNorm_eq_ofReal hη0.le]
      · refine (eLpNorm_const_smul_le (c := Cη) (f := fun t ↦ ‖j (i (x t))‖)).trans ?_
        rw [eLpNorm_norm _ (by fun_prop), Real.eNorm_eq_ofReal hCη0]
    refine (eLpNorm_mono_ae ((i.continuous.comp_aestronglyMeasurable
      (hf k).aestronglyMeasurable).sub
        (stronglyMeasurable_cellAverage _).aestronglyMeasurable) hpt).trans (hsplit.trans ?_)
    calc ENNReal.ofReal η * eLpNorm x p μ +
          ENNReal.ofReal Cη * eLpNorm (fun t ↦ j (i (x t))) p μ
        ≤ ENNReal.ofReal η * (2 * C) + ENNReal.ofReal Cη * ENNReal.ofReal ε₂ := by gcongr
      _ = ENNReal.ofReal (η * (2 * C) + Cη * ε₂) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hη0.le,
          ENNReal.ofReal_mul hCη0, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
          ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : η * (2 * C) ≤ ε / 2 := by
          rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith [C.coe_nonneg]
        have h2 : Cη * ε₂ ≤ ε / 2 := by
          rw [hε₂, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
        linarith

end TimeDependent

end PDEResLib
