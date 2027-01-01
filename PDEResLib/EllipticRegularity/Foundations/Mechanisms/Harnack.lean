import PDEResLib.EllipticRegularity.Foundations.Covering.Covering
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The `L^ε` lemma and the Harnack inequality

The abstract half of Krylov–Safonov theory, on any `DyadicSystem`. The method-specific input is the
**dyadic point estimate** with constants `M > 1`, `0 < μ < 1`: whenever `u ≤ t` at some point of the
parent of a dyadic cube `Q`, then `u ≤ M t` on a fraction `μ` of `Q`. (Viscosity methods derive it
from ABP and barriers, energy methods from De Giorgi's lemmas, in both cases by scaling a unit-size
estimate.)

The estimate comes in a measure-theoretic form (`DyadicPointEstimate`, for a.e.-defined functions,
e.g. energy methods) and a pointwise form (`DyadicPointEstimatePointwise`, for continuous viscosity
solutions), which implies the former; the theorems below take the measure-theoretic form.

* `measure_gt_pow_le` — **measure decay**: for `u` with the dyadic point estimate and
  `|{u ≤ M} ∩ Q₀| ≥ μ |Q₀|`, `|{u > Mᵏ} ∩ Q₀| ≤ (1 − μ)ᵏ |Q₀|` for all `k` (by the covering lemma
  `measure_le_mul_of_dyadic`, with `E = {u > M^{k+1}}`, `F = {u > Mᵏ}`);
* `measure_gt_le_rpow` — the **`L^ε` lemma**: `|{u > t} ∩ Q₀| ≤ C t^{−ε} |Q₀|` for all `t > 0`,
  `ε = log(1/(1−μ)) / log M`;
* `setLIntegral_rpow_le_of_measure_gt_le` — **layer cake**: such a distribution bound gives
  `⨍_A u^{ε/2} ≤ C'`, the form used in the weak Harnack inequality;
* `ae_le_mul_of_setAverage_rpow_le_of_le_setAverage_rpow` — **Harnack from its two halves**: a weak
  Harnack bound
  `(⨍_A u^ε)^{1/ε} ≤ C₁ u` a.e. on `A⁺` and a local bound `u ≤ C₂ (⨍_A u^ε)^{1/ε}` a.e. on `A⁻` give
  `u(x) ≤ C₁ C₂ u(y)` for a.e. `x ∈ A⁻`, `y ∈ A⁺`. (`A⁻`, `A⁺` are arbitrary: the same cylinder in
  the elliptic case, a past and a future cylinder in the parabolic and kinetic cases.)

The time-shifted ("stacked") covering lemma used for the parabolic and kinetic `L^ε` lemmas, and
Harnack chains over connected sets, will be added with the first papers that need them.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Chapter 4.
-/

open MeasureTheory

noncomputable section

namespace EllipticRegularity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The **dyadic point estimate** with constants `M, μ₀` for `u`, measure-theoretic form: if
`{u ≤ t}` has positive measure in the parent of a dyadic cube `Q`, then `u ≤ M t` on a fraction `μ₀`
of `Q`. -/
def DyadicPointEstimate (D : DyadicSystem X μ) (u : X → ℝ) (M μ₀ : ℝ) : Prop :=
  ∀ k, ∀ Q ∈ D.cubes (k + 1), ∀ t : ℝ, 0 < t → 0 < μ {x | x ∈ D.parent Q ∧ u x ≤ t} →
    ENNReal.ofReal μ₀ * μ Q ≤ μ {y | y ∈ Q ∧ u y ≤ M * t}

/-- The **dyadic point estimate**, pointwise form: if `u ≤ t` at some point of the parent of a
dyadic cube `Q`, then `u ≤ M t` on a fraction `μ₀` of `Q`. -/
def DyadicPointEstimatePointwise (D : DyadicSystem X μ) (u : X → ℝ) (M μ₀ : ℝ) : Prop :=
  ∀ k, ∀ Q ∈ D.cubes (k + 1), ∀ t : ℝ, 0 < t → (∃ x ∈ D.parent Q, u x ≤ t) →
    ENNReal.ofReal μ₀ * μ Q ≤ μ {y | y ∈ Q ∧ u y ≤ M * t}

/-- The pointwise form implies the measure-theoretic form. -/
theorem DyadicPointEstimatePointwise.toDyadicPointEstimate {D : DyadicSystem X μ} {u : X → ℝ}
    {M μ₀ : ℝ} (h : DyadicPointEstimatePointwise D u M μ₀) : DyadicPointEstimate D u M μ₀ :=
  fun k Q hQ t ht hpos ↦ h k Q hQ t ht (nonempty_of_measure_ne_zero hpos.ne')

/-- If `u ≤ L` on a fraction `c` of `Q` (of finite measure), then `u > L` on at most a fraction
`1 − c` of `Q`. -/
lemma measure_gt_le_of_measure_le {Q : Set X} (hQ : μ Q ≠ ⊤) {u : X → ℝ} (hu : Measurable u)
    {L c : ℝ} (hc : 0 ≤ c) (h : ENNReal.ofReal c * μ Q ≤ μ {y | y ∈ Q ∧ u y ≤ L}) :
    μ {y | y ∈ Q ∧ L < u y} ≤ ENNReal.ofReal (1 - c) * μ Q := by
  have hS : MeasurableSet {y | u y ≤ L} := measurableSet_le hu measurable_const
  have hsplit := measure_inter_add_sdiff (μ := μ) Q hS
  have hsub : {y | y ∈ Q ∧ u y ≤ L} ⊆ Q := fun _ hy ↦ hy.1
  have hle : μ {y | y ∈ Q ∧ u y ≤ L} ≠ ⊤ := ((measure_mono hsub).trans_lt hQ.lt_top).ne
  have hdiff : Q \ {y | u y ≤ L} = {y | y ∈ Q ∧ L < u y} := by ext y; simp
  rw [hdiff, add_comm] at hsplit
  have heq := ENNReal.eq_sub_of_add_eq hle hsplit
  rw [heq, ENNReal.ofReal_sub _ hc, ENNReal.ofReal_one, ENNReal.sub_mul fun _ _ ↦ hQ, one_mul]
  exact tsub_le_tsub_left h _

namespace DyadicSystem

variable (D : DyadicSystem X μ)

/-- The top cube is measurable. -/
lemma measurableSet_top : MeasurableSet D.top :=
  D.measurableSet_of_mem 0 D.top (by rw [D.cubes_zero]; rfl)

/-- Every dyadic cube lies in the top cube. -/
lemma subset_top {k : ℕ} {Q : Set X} (hQ : Q ∈ D.cubes k) : Q ⊆ D.top :=
  D.sUnion_cubes k ▸ Set.subset_sUnion_of_mem hQ

end DyadicSystem

/-- One step of the measure decay: `|{u > M^{k+1}} ∩ Q₀| ≤ (1 − μ₀) |{u > Mᵏ} ∩ Q₀|`. -/
lemma measure_gt_pow_succ_le (D : DyadicSystem X μ) {u : X → ℝ} (hu : Measurable u)
    {M μ₀ : ℝ} (hM : 1 < M) (hμ₀ : 0 < μ₀) (hpt : DyadicPointEstimate D u M μ₀)
    (htop : ENNReal.ofReal μ₀ * μ D.top ≤ μ {y | y ∈ D.top ∧ u y ≤ M}) (k : ℕ) :
    μ {y | y ∈ D.top ∧ M ^ (k + 1) < u y} ≤
      ENNReal.ofReal (1 - μ₀) * μ {y | y ∈ D.top ∧ M ^ k < u y} := by
  set E := {y | y ∈ D.top ∧ M ^ (k + 1) < u y}
  set F := {y | y ∈ D.top ∧ M ^ k < u y}
  have hmeas : ∀ L : ℝ, MeasurableSet {y | y ∈ D.top ∧ L < u y} := fun L ↦
    D.measurableSet_top.inter (measurableSet_lt measurable_const hu)
  have hMk : M ^ k ≤ M ^ (k + 1) := pow_le_pow_right₀ hM.le k.le_succ
  have hEF : E ⊆ F := fun y hy ↦ ⟨hy.1, hMk.trans_lt hy.2⟩
  -- `F'`: `F` together with the null parts `P \ F` of the cubes `P` almost contained in `F`
  set S : ℕ → Set (Set X) := fun j ↦ {P | P ∈ D.cubes j ∧ μ (P \ F) = 0}
  set N := ⋃ j, ⋃ P ∈ S j, P \ F
  have hS (j : ℕ) : (S j).Countable := (D.countable_cubes j).mono fun _ (h : _ ∈ S j) ↦ h.1
  have hN : μ N = 0 := measure_iUnion_null fun j ↦
    (measure_biUnion_null_iff (hS j)).2 fun _ h ↦ h.2
  have hNmeas : MeasurableSet N := MeasurableSet.iUnion fun j ↦
    MeasurableSet.biUnion (hS j) fun P h ↦
      (D.measurableSet_of_mem j P h.1).diff (hmeas _)
  have hFtop : F ⊆ D.top := fun y hy ↦ hy.1
  have hF'top : F ∪ N ⊆ D.top := Set.union_subset hFtop <| Set.iUnion_subset fun j ↦
    Set.iUnion₂_subset fun P h ↦ Set.sdiff_subset.trans (D.subset_top h.1)
  -- the measure of `{u > M} ∩ Q₀`, hence of `E`, is at most `(1 − μ₀) |Q₀|`
  have hEM : E ⊆ {y | y ∈ D.top ∧ M < u y} := fun y hy ↦
    ⟨hy.1, (le_self_pow₀ hM.le k.succ_ne_zero).trans_lt hy.2⟩
  have hsmall : μ E ≤ ENNReal.ofReal (1 - μ₀) * μ D.top := (measure_mono hEM).trans
    (measure_gt_le_of_measure_le D.measure_top_lt_top.ne hu hμ₀.le htop)
  -- a cube in which `E` has density `> 1 − μ₀` has its parent inside `F` up to a null set
  have hpred : ∀ j, ∀ Q ∈ D.cubes (j + 1), ENNReal.ofReal (1 - μ₀) * μ Q < μ (E ∩ Q) →
      D.parent Q ⊆ F ∪ N := by
    intro j Q hQ hbad
    have hpar := D.parent_mem j Q hQ
    have hnull : μ (D.parent Q \ F) = 0 := by
      by_contra hne
      have hpos : 0 < μ {x | x ∈ D.parent Q ∧ u x ≤ M ^ k} :=
        (pos_iff_ne_zero.2 hne).trans_le <| measure_mono fun x hx ↦
          ⟨hx.1, not_lt.1 fun h ↦ hx.2 ⟨D.subset_top hpar hx.1, h⟩⟩
      have hQtop : μ Q ≠ ⊤ :=
        ((measure_mono (D.subset_top hQ)).trans_lt D.measure_top_lt_top).ne
      have := measure_gt_le_of_measure_le hQtop hu hμ₀.le
        (hpt j Q hQ (M ^ k) (pow_pos (zero_lt_one.trans hM) k) hpos)
      have hsub : E ∩ Q ⊆ {y | y ∈ Q ∧ M * M ^ k < u y} := fun y hy ↦
        ⟨hy.2, by rw [← pow_succ']; exact hy.1.2⟩
      exact (hbad.trans_le ((measure_mono hsub).trans this)).false
    intro x hx
    by_cases hxF : x ∈ F
    · exact Or.inl hxF
    · exact Or.inr (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨_, ⟨hpar, hnull⟩, hx, hxF⟩⟩)
  calc μ E ≤ ENNReal.ofReal (1 - μ₀) * μ (F ∪ N) :=
        measure_le_mul_of_dyadic D (hmeas _) (hEF.trans Set.subset_union_left) hF'top
          (by linarith) hsmall hpred
    _ ≤ ENNReal.ofReal (1 - μ₀) * μ F :=
        by gcongr _ * ?_; exact (measure_union_le F N).trans (by rw [hN, add_zero])

/-- **Measure decay** from the dyadic point estimate. -/
theorem measure_gt_pow_le (D : DyadicSystem X μ) {u : X → ℝ} (hu : Measurable u)
    {M μ₀ : ℝ} (hM : 1 < M) (hμ₀ : 0 < μ₀) (hμ₀' : μ₀ < 1) (hpt : DyadicPointEstimate D u M μ₀)
    (htop : ENNReal.ofReal μ₀ * μ D.top ≤ μ {y | y ∈ D.top ∧ u y ≤ M}) (k : ℕ) :
    μ {y | y ∈ D.top ∧ M ^ k < u y} ≤ ENNReal.ofReal ((1 - μ₀) ^ k) * μ D.top := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, ENNReal.ofReal_one, one_mul]
    exact measure_mono fun y hy ↦ hy.1
  | succ k ih =>
    calc _ ≤ ENNReal.ofReal (1 - μ₀) * μ {y | y ∈ D.top ∧ M ^ k < u y} :=
          measure_gt_pow_succ_le D hu hM hμ₀ hpt htop k
      _ ≤ ENNReal.ofReal (1 - μ₀) * (ENNReal.ofReal ((1 - μ₀) ^ k) * μ D.top) := by gcongr
      _ = ENNReal.ofReal ((1 - μ₀) ^ (k + 1)) * μ D.top := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith), pow_succ']

/-- **The `L^ε` lemma.** -/
theorem measure_gt_le_rpow {M μ₀ : ℝ} (hM : 1 < M) (hμ₀ : 0 < μ₀) (hμ₀' : μ₀ < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (D : DyadicSystem X μ) (u : X → ℝ), Measurable u →
      DyadicPointEstimate D u M μ₀ →
      ENNReal.ofReal μ₀ * μ D.top ≤ μ {y | y ∈ D.top ∧ u y ≤ M} →
      ∀ t : ℝ, 0 < t → μ {y | y ∈ D.top ∧ t < u y} ≤ ENNReal.ofReal (C * t ^ (-ε)) * μ D.top := by
  have ha0 : 0 < 1 - μ₀ := by linarith
  have ha1 : 1 - μ₀ < 1 := by linarith
  have hε : 0 < -Real.log (1 - μ₀) / Real.log M :=
    div_pos (neg_pos.2 (Real.log_neg ha0 ha1)) (Real.log_pos hM)
  refine ⟨_, (1 - μ₀)⁻¹, hε, inv_pos.2 ha0, fun D u hu hpt htop t ht ↦ ?_⟩
  rcases le_or_gt t 1 with ht1 | ht1
  · -- `t ≤ 1`: the bound exceeds `|Q₀|`
    have hsub : {y | y ∈ D.top ∧ t < u y} ⊆ D.top := fun _ hy ↦ hy.1
    refine (measure_mono hsub).trans
      (le_mul_of_one_le_left bot_le ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal <| one_le_mul_of_one_le_of_one_le ((one_le_inv₀ ha0).2 ha1.le)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (neg_nonpos.2 hε.le))
  · -- `t > 1`: `Mᵏ ≤ t < M^{k+1}` for `k = ⌊log_M t⌋`
    set k := ⌊Real.logb M t⌋₊
    have hMk : M ^ k ≤ t :=
      calc M ^ k = M ^ (k : ℝ) := (Real.rpow_natCast M k).symm
        _ ≤ M ^ Real.logb M t :=
          Real.rpow_le_rpow_of_exponent_le hM.le (Nat.floor_le (Real.logb_nonneg hM ht1.le))
        _ = t := Real.rpow_logb (by linarith) hM.ne' ht
    have heq : t ^ (-(-Real.log (1 - μ₀) / Real.log M)) = (1 - μ₀) ^ Real.logb M t := by
      rw [Real.rpow_def_of_pos ht, Real.rpow_def_of_pos ha0, Real.logb]
      congr 1; ring
    have hpow : (1 - μ₀) ^ k ≤ (1 - μ₀)⁻¹ * t ^ (-(-Real.log (1 - μ₀) / Real.log M)) :=
      calc (1 - μ₀) ^ k = (1 - μ₀)⁻¹ * (1 - μ₀) ^ ((k : ℝ) + 1) := by
            rw [Real.rpow_add_one ha0.ne', Real.rpow_natCast]; field_simp
        _ ≤ _ := by
          rw [heq]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ha0 ha1.le
            (Nat.lt_floor_add_one _).le) (inv_nonneg.2 ha0.le)
    calc μ {y | y ∈ D.top ∧ t < u y} ≤ μ {y | y ∈ D.top ∧ M ^ k < u y} :=
          measure_mono fun y hy ↦ ⟨hy.1, hMk.trans_lt hy.2⟩
      _ ≤ ENNReal.ofReal ((1 - μ₀) ^ k) * μ D.top :=
          measure_gt_pow_le D hu hM hμ₀ hμ₀' hpt htop k
      _ ≤ _ := by gcongr

/-- **The `L^ε` lemma for a growing family of sets.** Let `G t` be increasing in `t`. If, whenever
`G t` meets the parent of a dyadic cube `Q`, the set `G (M t)` fills a fraction `μ₀` of `Q`, then
the measure of the complement of `G t` decays like a power of `t`. -/
theorem measure_sdiff_le_rpow {M μ₀ : ℝ} (hM : 1 < M) (hμ₀ : 0 < μ₀) (hμ₀' : μ₀ < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (D : DyadicSystem X μ) (G : ℝ → Set X),
      (∀ t, 1 ≤ t → MeasurableSet (G t)) → Monotone G →
      (∀ k, ∀ Q ∈ D.cubes (k + 1), ∀ t, 1 ≤ t → (D.parent Q ∩ G t).Nonempty →
        ENNReal.ofReal μ₀ * μ Q ≤ μ (Q ∩ G (M * t))) →
      ENNReal.ofReal μ₀ * μ D.top ≤ μ (D.top ∩ G M) →
      ∀ t : ℝ, 0 < t → μ (D.top \ G t) ≤ ENNReal.ofReal (C * t ^ (-ε)) * μ D.top := by
  classical
  obtain ⟨ε, C, hε, hC, h⟩ := measure_gt_le_rpow (X := X) (μ := μ) hM hμ₀ hμ₀'
  refine ⟨ε, C, hε, hC, fun D G hG hmono hpt htop t ht ↦ ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t hM
  have h1 (k : ℕ) : 1 ≤ M ^ k := one_le_pow₀ hM.le
  -- `v = Mᵏ` for the first `k` with `y ∈ G (Mᵏ)`, truncated at `k = n`
  have hex (y : X) : ∃ k, k = n ∨ y ∈ G (M ^ k) := ⟨n, Or.inl rfl⟩
  set v : X → ℝ := fun y ↦ M ^ Nat.find (hex y) with hv
  have hvm : Measurable v := by
    refine (measurable_from_top (f := fun k : ℕ ↦ M ^ k)).comp (measurable_find hex fun k ↦ ?_)
    by_cases hk : k = n
    · simp [hk]
    · simpa [hk] using hG _ (h1 k)
  have hvG {y : X} {k : ℕ} (hy : y ∈ G (M ^ k)) : v y ≤ M ^ k :=
    pow_le_pow_right₀ hM.le (Nat.find_min' (hex y) (Or.inr hy))
  have hvn (y : X) : v y ≤ M ^ n := pow_le_pow_right₀ hM.le (Nat.find_min' (hex y) (Or.inl rfl))
  have hest : DyadicPointEstimatePointwise D v M μ₀ := by
    rintro k Q hQ s hs ⟨x, hx, hxs⟩
    rcases Nat.find_spec (hex x) with hk | hk
    · have hall : {y | y ∈ Q ∧ v y ≤ M * s} = Q := by
        refine Set.Subset.antisymm (fun y hy ↦ hy.1) fun y hy ↦ ⟨hy, (hvn y).trans ?_⟩
        have h2 : M ^ n ≤ s := by simpa only [hv, hk] using hxs
        nlinarith
      rw [hall]
      calc ENNReal.ofReal μ₀ * μ Q ≤ 1 * μ Q := by
            gcongr
            exact ENNReal.ofReal_le_one.2 hμ₀'.le
        _ = μ Q := one_mul _
    · refine (hpt k Q hQ _ (h1 _) ⟨x, hx, hk⟩).trans (measure_mono fun y hy ↦ ⟨hy.1, ?_⟩)
      have h2 := hy.2
      rw [← pow_succ'] at h2
      refine (hvG h2).trans ?_
      rw [pow_succ']
      gcongr
  have htop' : ENNReal.ofReal μ₀ * μ D.top ≤ μ {y | y ∈ D.top ∧ v y ≤ M} := by
    refine htop.trans (measure_mono fun y hy ↦ ⟨hy.1, ?_⟩)
    have h2 : y ∈ G (M ^ 1) := by simpa using hy.2
    simpa using hvG h2
  have hsub : D.top \ G t ⊆ {y | y ∈ D.top ∧ t < v y} := by
    refine fun y hy ↦ ⟨hy.1, not_le.1 fun hle ↦ ?_⟩
    rcases Nat.find_spec (hex y) with hk | hk
    · have h2 : M ^ n ≤ t := by simpa only [hv, hk] using hle
      linarith
    · exact hy.2 (hmono hle hk)
  exact (measure_mono hsub).trans (h D v hvm hest.toDyadicPointEstimate htop' t ht)

/-- `∫_{(1, ∞)} C s^{−2} ds = C`. -/
lemma lintegral_Ioi_one_mul_rpow_neg_two {C : ℝ} (hC : 0 ≤ C) :
    ∫⁻ s in Set.Ioi (1 : ℝ), ENNReal.ofReal (C * s ^ (-2 : ℝ)) = ENNReal.ofReal C := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul C)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 1 < s) ↦
      mul_nonneg hC (Real.rpow_nonneg (zero_lt_one.trans hs).le _)),
    integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

/-- **Layer cake**: a distribution bound `|{u > t} ∩ A| ≤ C t^{−ε} |A|` gives `⨍_A u^{ε/2} ≤ C'`. -/
theorem setLIntegral_rpow_le_of_measure_gt_le {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (A : Set X) (u : X → ℝ), MeasurableSet A → Measurable u →
      (∀ y ∈ A, 0 ≤ u y) →
      (∀ t : ℝ, 0 < t → μ {y | y ∈ A ∧ t < u y} ≤ ENNReal.ofReal (C * t ^ (-ε)) * μ A) →
      ∫⁻ y in A, ENNReal.ofReal (u y ^ (ε / 2)) ∂μ ≤ ENNReal.ofReal C' * μ A := by
  refine ⟨1 + C, by linarith, fun A u hA hu hu0 hdist ↦ ?_⟩
  have hv : Measurable fun y ↦ u y ^ (ε / 2) := hu.pow_const _
  -- the distribution function of `u^{ε/2}` is `≤ C s^{−2} |A|`
  have hbound : ∀ s : ℝ, 0 < s → μ.restrict A {y | s < u y ^ (ε / 2)} ≤
      ENNReal.ofReal (C * s ^ (-2 : ℝ)) * μ A := by
    intro s hs
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hv)]
    have hsub : {y | s < u y ^ (ε / 2)} ∩ A ⊆ {y | y ∈ A ∧ s ^ (2 / ε) < u y} := by
      rintro y ⟨hy, hyA⟩
      refine ⟨hyA, ?_⟩
      calc s ^ (2 / ε) < (u y ^ (ε / 2)) ^ (2 / ε) := Real.rpow_lt_rpow hs.le hy (by positivity)
        _ = u y := by
          rw [← Real.rpow_mul (hu0 y hyA), show ε / 2 * (2 / ε) = 1 by field_simp, Real.rpow_one]
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ := hdist _ (Real.rpow_pos_of_pos hs _)
      _ = _ := by rw [← Real.rpow_mul hs.le, show 2 / ε * -ε = -2 by field_simp]
  calc ∫⁻ y in A, ENNReal.ofReal (u y ^ (ε / 2)) ∂μ
        = ∫⁻ s in Set.Ioi 0, μ.restrict A {y | s < u y ^ (ε / 2)} :=
          lintegral_eq_lintegral_meas_lt _ (ae_restrict_of_forall_mem hA fun y hy ↦
            Real.rpow_nonneg (hu0 y hy) _) hv.aemeasurable
    _ = (∫⁻ s in Set.Ioc 0 1, μ.restrict A {y | s < u y ^ (ε / 2)}) +
          ∫⁻ s in Set.Ioi 1, μ.restrict A {y | s < u y ^ (ε / 2)} := by
          rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
            lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    _ ≤ (∫⁻ _ in Set.Ioc (0 : ℝ) 1, μ A) +
          ∫⁻ s in Set.Ioi 1, ENNReal.ofReal (C * s ^ (-2 : ℝ)) * μ A := by
          refine add_le_add (lintegral_mono fun s ↦ ?_)
            (setLIntegral_mono' measurableSet_Ioi fun s (hs : 1 < s) ↦
              hbound s (zero_lt_one.trans hs))
          exact (measure_mono (Set.subset_univ _)).trans (Measure.restrict_apply_univ A).le
    _ = ENNReal.ofReal (1 + C) * μ A := by
          rw [setLIntegral_const, Real.volume_Ioc, lintegral_mul_const _ (by fun_prop),
            lintegral_Ioi_one_mul_rpow_neg_two hC.le, ENNReal.ofReal_add zero_le_one hC.le]
          simp [add_mul]

/-- **Harnack from weak Harnack and a local bound.** -/
theorem ae_le_mul_of_setAverage_rpow_le_of_le_setAverage_rpow {A Aminus Aplus : Set X} {u : X → ℝ}
    {ε C₁ C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hweak : ∀ᵐ y ∂μ.restrict Aplus,
      (⨍ x in A, u x ^ ε ∂μ) ^ (1 / ε) ≤ C₁ * u y)
    (hlocal : ∀ᵐ x ∂μ.restrict Aminus, u x ≤ C₂ * (⨍ x' in A, u x' ^ ε ∂μ) ^ (1 / ε)) :
    ∀ᵐ x ∂μ.restrict Aminus, ∀ᵐ y ∂μ.restrict Aplus, u x ≤ C₁ * C₂ * u y := by
  filter_upwards [hlocal] with x hx
  filter_upwards [hweak] with y hy
  calc u x ≤ C₂ * (⨍ x' in A, u x' ^ ε ∂μ) ^ (1 / ε) := hx
    _ ≤ C₂ * (C₁ * u y) := mul_le_mul_of_nonneg_left hy hC₂
    _ = C₁ * C₂ * u y := by ring

end EllipticRegularity
