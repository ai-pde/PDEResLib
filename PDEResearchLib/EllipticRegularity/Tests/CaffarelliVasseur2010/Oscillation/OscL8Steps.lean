import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.OscL8Setup

/-!
# Lemma 8: good times and the propagation in time

With the data of `OscL8Setup`:

* `L8Data.Good tV K γ L t` — `t ∈ (t_V, 0)`, `G(t) ≤ K`, `|C(t)| ≤ γ`, and (9) at level `0` holds
  from `t` (`EnergyFrom`); `L8Data.bad_measure` — **Chebyshev in time**: the bad times in `(−4, 0]`
  have measure `≤ (t_V + 4) + E₀/K + δ₁/γ` (Tonelli, `lintegral_volume_slice`);
* `L8Data.Bs_le` — at a good time with `|A(t)| ≥ α`: `|B(t)| ≤ C_D √K √γ / α` (`dg_step`);
* `L8Data.clean_of_good` — then `∫_{B₃} u₊(t)²` is small (`clean_bound`);
* `L8Data.As_ge` — `∫_{B₁} u₊(t)² ≤ η₀` gives `|A(t)| ≥ |R|/2` (`exists_region`);
* `time_induction` — the abstract time-stepping (steps `δ/3`, bad set of measure `< δ/3`);
* `L8Data.exists_t0` — a good `t₀ ≤ −1` with `|A(t₀)| ≥ |B*₄|/12` (half-measure hypothesis,
  `|Ω| ≥ (7/8)|B*₄|`).
-/

open MeasureTheory Filter Topology PDEResLib Real
open scoped ENNReal

open PDEResLib.Laplace (upperHalfSpace)

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ} {Φ : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-- **Tonelli for slices**: `∫⁻_{t ∈ J} |{p | (t, p) ∈ S}| = |S ∩ (J × P)|`. -/
theorem lintegral_volume_slice {S : Set (ℝ × P)} (hS : MeasurableSet S) {J : Set ℝ}
    (hJ : MeasurableSet J) :
    ∫⁻ t in J, volume {p | (t, p) ∈ S} = volume (S ∩ J ×ˢ Set.univ) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (hS.inter (hJ.prod MeasurableSet.univ)),
    ← lintegral_indicator hJ]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ J
  · rw [Set.indicator_of_mem ht]; congr 1; ext p; simp [ht]
  · rw [Set.indicator_of_notMem ht]; symm
    convert measure_empty (μ := (volume : Measure P)); ext p; simp [ht]

/-- `cylStar r = (−r, 0] × B*_r` with `B*_r = (−r, r)ᴺ × (0, r)`. -/
theorem cylStar_eq (r : ℝ) : cylStar (N := N) r = Set.Ioc (-r) 0 ×ˢ openBox N r r := by
  ext ⟨t, p⟩
  simp only [cylStar, box, upperHalfSpace, openBox, Set.mem_prod, Set.mem_inter_iff,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨ht, ⟨hx, hz⟩, hz0⟩
    exact ⟨ht, hx, hz0, by rwa [abs_of_pos hz0] at hz⟩
  · rintro ⟨ht, hx, hz0, hz⟩
    exact ⟨ht, ⟨hx, by rwa [abs_of_pos hz0]⟩, hz0⟩

namespace L8Data

variable (D : L8Data N Φ)

theorem measurable_Gs : Measurable D.Gs :=
  measurable_truncGrad_time D.hθm D.hL2 (contDiff_cutG (N := N)
    (by linarith [rΩ_ge (N := N)]) rΩ_lt_rE).continuous.measurable (-1)

theorem sC_eq (t : ℝ) : D.sC t =
    {p | (t, p) ∈ {q : ℝ × P | q.2 ∈ Ωb N ∧ 0 < D.U q.1 q.2 ∧ D.U q.1 q.2 < 1}} := rfl

theorem measurableSet_Cprod :
    MeasurableSet {q : ℝ × P | q.2 ∈ Ωb N ∧ 0 < D.U q.1 q.2 ∧ D.U q.1 q.2 < 1} :=
  ((isOpen_openBox _ _).measurableSet.preimage measurable_snd).inter
    ((measurableSet_lt measurable_const D.measurable_U).inter
      (measurableSet_lt D.measurable_U measurable_const))

theorem measurable_volume_sC : Measurable fun t => volume (D.sC t) :=
  measurable_measure_prodMk_left D.measurableSet_Cprod

/-- `∫_{(−4,0]} |C(t)| ≤ |{0 < U < 1} ∩ Q*₄|`. -/
theorem lintegral_volume_sC :
    ∫⁻ t in Set.Ioc (-4 : ℝ) 0, volume (D.sC t) ≤
      volume {q | q ∈ cylStar (N := N) 4 ∧ 0 < D.a * ext D.θ q + D.c ∧ D.a * ext D.θ q + D.c < 1} := by
  refine (le_of_eq (lintegral_volume_slice D.measurableSet_Cprod
    (measurableSet_Ioc (a := (-4 : ℝ)) (b := 0)))).trans (measure_mono fun q hq => ?_)
  obtain ⟨⟨hΩ, h0, h1⟩, ht, -⟩ := hq
  rw [cylStar_eq]
  exact ⟨⟨ht, Ωb_subset hΩ⟩, h0, h1⟩

/-- A **good time**: `t ∈ (t_V, 0)`, `G(t) ≤ K`, `|C(t)| ≤ γ`, (9) at level `0` from `t`. -/
def Good (tV K γ L t : ℝ) : Prop :=
  t ∈ Set.Ioo tV 0 ∧ D.Gs t ≤ ENNReal.ofReal K ∧ volume (D.sC t) ≤ ENNReal.ofReal γ ∧
    D.EnergyFrom (ηP N) 0 L t

/-- **Chebyshev in time**: the bad times in `(−4, 0]` have measure at most
`(t_V + 4) + E₀/K + δ₁/γ`. -/
theorem bad_measure {tV K γ δ₁ L E₀ : ℝ} (htV : -4 < tV) (htV0 : tV ≤ 0) (hK : 0 < K)
    (hγ : 0 < γ) (hG : ∫⁻ t in Set.Ioc tV 0, D.Gs t ≤ ENNReal.ofReal E₀)
    (hC : volume {q | q ∈ cylStar (N := N) 4 ∧ 0 < D.a * ext D.θ q + D.c ∧
      D.a * ext D.θ q + D.c < 1} ≤ ENNReal.ofReal δ₁)
    (hval : ∀ᵐ t ∂(volume.restrict (Set.Ioo (-4 : ℝ) 0)), D.EnergyFrom (ηP N) 0 L t) :
    volume {t | t ∈ Set.Ioc (-4 : ℝ) 0 ∧ ¬ D.Good tV K γ L t} ≤
      ENNReal.ofReal (tV + 4) + ENNReal.ofReal (E₀ / K) + ENNReal.ofReal (δ₁ / γ) := by
  set S1 := Set.Ioc (-4 : ℝ) tV
  set S2 := {t | t ∈ Set.Ioc tV 0 ∧ ENNReal.ofReal K ≤ D.Gs t}
  set S3 := {t | t ∈ Set.Ioc (-4 : ℝ) 0 ∧ ENNReal.ofReal γ ≤ volume (D.sC t)}
  set S4 := {t | t ∈ Set.Ioo (-4 : ℝ) 0 ∧ ¬ D.EnergyFrom (ηP N) 0 L t}
  have hsub : {t | t ∈ Set.Ioc (-4 : ℝ) 0 ∧ ¬ D.Good tV K γ L t} ⊆ S1 ∪ S2 ∪ S3 ∪ S4 ∪ {0} := by
    rintro t ⟨ht, hng⟩
    by_cases h1 : t ≤ tV
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨ht.1, h1⟩)))
    by_cases h0 : t = 0
    · exact Or.inr h0
    push Not at h1
    have ht0 : t < 0 := lt_of_le_of_ne ht.2 h0
    simp only [Good, not_and_or] at hng
    rcases hng with h | h | h | h
    · exact absurd ⟨h1, ht0⟩ h
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, ht.2⟩, (not_le.1 h).le⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨ht, (not_le.1 h).le⟩))
    · exact Or.inl (Or.inr ⟨⟨ht.1, ht0⟩, h⟩)
  have m1 : volume S1 = ENNReal.ofReal (tV + 4) := by rw [Real.volume_Ioc]; ring_nf
  have m2 : volume S2 ≤ ENNReal.ofReal (E₀ / K) := by
    have h := meas_ge_le_lintegral_div (μ := volume.restrict (Set.Ioc tV 0))
      D.measurable_Gs.aemeasurable (ε := ENNReal.ofReal K) (ENNReal.ofReal_pos.2 hK).ne'
      ENNReal.ofReal_ne_top
    rw [Measure.restrict_apply' measurableSet_Ioc] at h
    calc volume S2 = volume ({t | ENNReal.ofReal K ≤ D.Gs t} ∩ Set.Ioc tV 0) := by
          congr 1; ext t; simp [S2, and_comm]
      _ ≤ (∫⁻ t in Set.Ioc tV 0, D.Gs t) / ENNReal.ofReal K := h
      _ ≤ ENNReal.ofReal E₀ / ENNReal.ofReal K := by gcongr
      _ = ENNReal.ofReal (E₀ / K) := (ENNReal.ofReal_div_of_pos hK).symm
  have m3 : volume S3 ≤ ENNReal.ofReal (δ₁ / γ) := by
    have h := meas_ge_le_lintegral_div (μ := volume.restrict (Set.Ioc (-4 : ℝ) 0))
      D.measurable_volume_sC.aemeasurable (ε := ENNReal.ofReal γ)
      (ENNReal.ofReal_pos.2 hγ).ne' ENNReal.ofReal_ne_top
    rw [Measure.restrict_apply' measurableSet_Ioc] at h
    calc volume S3 = volume ({t | ENNReal.ofReal γ ≤ volume (D.sC t)} ∩ Set.Ioc (-4 : ℝ) 0) := by
          congr 1; ext t; simp [S3, and_comm]
      _ ≤ (∫⁻ t in Set.Ioc (-4 : ℝ) 0, volume (D.sC t)) / ENNReal.ofReal γ := h
      _ ≤ ENNReal.ofReal δ₁ / ENNReal.ofReal γ := by gcongr; exact D.lintegral_volume_sC.trans hC
      _ = ENNReal.ofReal (δ₁ / γ) := (ENNReal.ofReal_div_of_pos hγ).symm
  have m4 : volume S4 = 0 := by
    have := (ae_restrict_iff' measurableSet_Ioo).1 hval
    rw [ae_iff] at this
    refine measure_mono_null (fun t ht => ?_) this
    simp only [Set.mem_setOf_eq, not_forall]
    exact ⟨ht.1, ht.2⟩
  calc volume {t | t ∈ Set.Ioc (-4 : ℝ) 0 ∧ ¬ D.Good tV K γ L t}
      ≤ volume (S1 ∪ S2 ∪ S3 ∪ S4 ∪ {0}) := measure_mono hsub
    _ ≤ volume S1 + volume S2 + volume S3 + volume S4 + volume ({0} : Set ℝ) := by
        refine (measure_union_le _ _).trans ?_
        gcongr
        refine (measure_union_le _ _).trans ?_
        gcongr
        refine (measure_union_le _ _).trans ?_
        gcongr
        exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (tV + 4) + ENNReal.ofReal (E₀ / K) + ENNReal.ofReal (δ₁ / γ) := by
        rw [m1, m4, Real.volume_singleton, add_zero, add_zero]
        gcongr

/-- A long enough interval in `(−4, 0]` contains a good time. -/
theorem exists_good {tV K γ L β : ℝ}
    (hbad : volume {t | t ∈ Set.Ioc (-4 : ℝ) 0 ∧ ¬ D.Good tV K γ L t} ≤ ENNReal.ofReal β)
    (hβ : 0 ≤ β) {a b : ℝ} (ha : -4 < a) (hb : b ≤ 0) (hab : β < b - a) :
    ∃ τ ∈ Set.Icc a b, D.Good tV K γ L τ := by
  by_contra hcon
  push Not at hcon
  have hsub : Set.Icc a b ⊆ {t | t ∈ Set.Ioc (-4 : ℝ) 0 ∧ ¬ D.Good tV K γ L t} :=
    fun t ht => ⟨⟨ha.trans_le ht.1, ht.2.trans hb⟩, hcon t ht⟩
  have h := (measure_mono hsub).trans hbad
  rw [Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff'] at h
  rcases h with h | h <;> linarith [hab]

/-- **De Giorgi at a good time**: `|A(t)| ≥ α > 0` gives `|B(t)| ≤ C_D √K √γ / α`. -/
theorem Bs_le {CD : ℝ}
    (hCD : ∀ (D : L8Data N Φ) (t : ℝ), t ∈ Set.Ioc (-4 : ℝ) 0 → ∀ K : ℝ,
      D.Gs t ≤ ENNReal.ofReal K → volume (D.sA t) * volume (D.sB t) ≤
        ENNReal.ofReal CD * ENNReal.ofReal K ^ (1 / 2 : ℝ) * volume (D.sC t) ^ (1 / 2 : ℝ))
    (hCD0 : 0 ≤ CD) {t : ℝ} (ht : t ∈ Set.Ioc (-4 : ℝ) 0) {K γ α : ℝ} (hK : 0 ≤ K) (hγ : 0 ≤ γ)
    (hα : 0 < α) (hG : D.Gs t ≤ ENNReal.ofReal K) (hCs : volume (D.sC t) ≤ ENNReal.ofReal γ)
    (hA : ENNReal.ofReal α ≤ volume (D.sA t)) :
    volume (D.sB t) ≤ ENNReal.ofReal (CD * √K * √γ / α) := by
  have h := hCD D t ht K hG
  have hX : volume (D.sA t) * volume (D.sB t) ≤ ENNReal.ofReal (CD * √K * √γ) := by
    refine h.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hCD0, Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hK (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg hγ (by norm_num)]
    gcongr
  rw [ENNReal.ofReal_div_of_pos hα, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hα).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact (mul_le_mul' hA le_rfl).trans hX

/-- **Clean at a good time**: `|B(t)| ≤ b`, `|C(t)| ≤ γ`, `G(t) ≤ K` give
`∫_{B₃} u₊(t)² ≤ (1 + 1/λ)(4b + γ) + λK`. -/
theorem clean_of_good {t : ℝ} (ht : t ∈ Set.Ioc (-4 : ℝ) 0) {b γ K lam : ℝ} (hb : 0 ≤ b)
    (hγ : 0 ≤ γ) (hK : 0 ≤ K) (hlam : 0 < lam) (hB : volume (D.sB t) ≤ ENNReal.ofReal b)
    (hCs : volume (D.sC t) ≤ ENNReal.ofReal γ) (hG : D.Gs t ≤ ENNReal.ofReal K) :
    ∫⁻ x in BMO.cube (0 : E) 3, ENNReal.ofReal (max (D.u t x) 0 ^ 2) ≤
      ENNReal.ofReal ((1 + 1 / lam) * (4 * b + γ) + lam * K) := by
  refine (D.clean_bound ht hlam).trans ?_
  calc ENNReal.ofReal (1 + 1 / lam) * (4 * volume (D.sB t) + volume (D.sC t)) +
        ENNReal.ofReal lam * D.Gs t
      ≤ ENNReal.ofReal (1 + 1 / lam) * (4 * ENNReal.ofReal b + ENNReal.ofReal γ) +
        ENNReal.ofReal lam * ENNReal.ofReal K := by gcongr
    _ = _ := by
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
        simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]

end L8Data

/-! ### The region `R` -/

/-- The open box `R = (−s, s)ᴺ × (s/2, s)`. -/
def regR (N : ℕ) (s : ℝ) : Set (WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)) :=
  {p | (∀ i, |(WithLp.ofLp p).1 i| < s) ∧ s / 2 < (WithLp.ofLp p).2 ∧ (WithLp.ofLp p).2 < s}

theorem isOpen_regR (s : ℝ) : IsOpen (regR N s) := by
  have hc2 : Continuous fun p : P => (WithLp.ofLp p).2 := by fun_prop
  refine IsOpen.inter ?_ ((isOpen_lt continuous_const hc2).inter (isOpen_lt hc2 continuous_const))
  have : {q : P | ∀ i, |(WithLp.ofLp q).1 i| < s} = ⋂ i, {q : P | |(WithLp.ofLp q).1 i| < s} := by
    ext; simp
  show IsOpen {q : P | ∀ i, |(WithLp.ofLp q).1 i| < s}
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt
    (by fun_prop : Continuous fun q : P => |(WithLp.ofLp q).1 i|) continuous_const

theorem regR_subset_openBox (s : ℝ) : regR N s ⊆ openBox N s s := fun p hp =>
  ⟨mem_cube_zero_iff.2 hp.1, (lt_of_le_of_lt (by
    have := hp.2.1; have : 0 < s := by
      have h1 := hp.2.1; have h2 := hp.2.2; linarith
    positivity) hp.2.1), hp.2.2⟩

theorem volume_regR_pos {s : ℝ} (hs : 0 < s) : 0 < volume (regR N s) :=
  (isOpen_regR s).measure_pos volume ⟨pt 0 (3 * s / 4), fun i => by simp [pt, hs],
    by simp only [pt]; linarith, by simp only [pt]; linarith⟩

theorem volume_regR_ne_top (s : ℝ) : volume (regR N s) ≠ ⊤ :=
  ((isBounded_openBox s s).subset (regR_subset_openBox s)).measure_lt_top.ne

namespace L8Data

variable (D : L8Data N Φ)

/-- **Boundary to bulk at a time**: `∫_{B₁} u₊(t)² ≤ η₀` and `|C(t)| ≤ γ ≤ |R|/2` give
`|A(t)| ≥ |R|/2`. -/
theorem As_ge {sR η₀ : ℝ} (hsR : 0 < sR) (hsR1 : sR < 1 / 2)
    (hreg : ∀ (D : L8Data N Φ) (t : ℝ), t ∈ Set.Ioc (-4 : ℝ) 0 →
      ∫⁻ x in BMO.cube (0 : E) 1, ENNReal.ofReal (max (D.u t x) 0 ^ 2) ≤ ENNReal.ofReal η₀ →
      ∀ p : P, (∀ i, |(WithLp.ofLp p).1 i| ≤ sR) → sR / 2 ≤ (WithLp.ofLp p).2 →
        (WithLp.ofLp p).2 ≤ sR → D.U t p ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ Set.Ioc (-4 : ℝ) 0)
    (h1 : ∫⁻ x in BMO.cube (0 : E) 1, ENNReal.ofReal (max (D.u t x) 0 ^ 2) ≤ ENNReal.ofReal η₀)
    {γ : ℝ} (hCs : volume (D.sC t) ≤ ENNReal.ofReal γ)
    (hγ : γ ≤ (volume (regR N sR)).toReal / 2) :
    ENNReal.ofReal ((volume (regR N sR)).toReal / 2) ≤ volume (D.sA t) := by
  set m₀ := (volume (regR N sR)).toReal
  have hRΩ : regR N sR ⊆ Ωb N := fun p hp =>
    let h := regR_subset_openBox sR hp
    ⟨BMO.cube_mono 0 (by linarith [rΩ_ge (N := N)]) h.1, h.2.1,
      h.2.2.trans (by linarith [rΩ_ge (N := N)])⟩
  have hsub : regR N sR ⊆ D.sA t ∪ D.sC t := by
    intro p hp
    have hU := hreg D t ht h1 p (fun i => (hp.1 i).le) hp.2.1.le hp.2.2.le
    rcases le_or_gt (D.U t p) 0 with h0 | h0
    · exact Or.inl ⟨hRΩ hp, h0⟩
    · exact Or.inr ⟨hRΩ hp, h0, by linarith⟩
  have hR : ENNReal.ofReal m₀ = volume (regR N sR) := ENNReal.ofReal_toReal (volume_regR_ne_top _)
  have hm : 0 ≤ m₀ := ENNReal.toReal_nonneg
  have key : ENNReal.ofReal (m₀ / 2) + ENNReal.ofReal (m₀ / 2) ≤
      volume (D.sA t) + ENNReal.ofReal (m₀ / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, hR]
    calc volume (regR N sR) ≤ volume (D.sA t ∪ D.sC t) := measure_mono hsub
      _ ≤ volume (D.sA t) + volume (D.sC t) := measure_union_le _ _
      _ ≤ volume (D.sA t) + ENNReal.ofReal (m₀ / 2) := by
          gcongr; exact hCs.trans (ENNReal.ofReal_le_ofReal hγ)
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 key

end L8Data

/-! ### The time-stepping induction -/

/-- **Time stepping**: if `t₀` is good and clean, every interval of length `> β` in `[t₀, 0]`
contains a good time, `β < δ/3`, and a clean good time `τ` makes every good `s ∈ (τ, τ + δ]`
clean, then every good `s ∈ [t₀, 0]` is clean. -/
theorem time_induction {good cl : ℝ → Prop} {t₀ δ β : ℝ} (hδ : 0 < δ) (hβ : β < δ / 3)
    (h₀ : good t₀) (hc₀ : cl t₀)
    (hex : ∀ a b, t₀ ≤ a → b ≤ 0 → β < b - a → ∃ τ ∈ Set.Icc a b, good τ)
    (hstep : ∀ τ s, good τ → cl τ → good s → τ < s → s ≤ τ + δ → cl s) :
    ∀ s, good s → t₀ ≤ s → s ≤ 0 → cl s := by
  have key : ∀ n : ℕ, ∀ s, good s → t₀ ≤ s → s ≤ 0 → s - t₀ ≤ n * (δ / 3) → cl s := by
    intro n
    induction n with
    | zero =>
      intro s hs hs0 _ hn
      have : s = t₀ := by simp at hn; linarith
      rwa [this]
    | succ n ih =>
      intro s hs hts hs0 hn
      rcases eq_or_lt_of_le hts with heq | hlt
      · rwa [← heq]
      by_cases hsmall : s - t₀ ≤ δ
      · exact hstep t₀ s h₀ hc₀ hs hlt (by linarith)
      push Not at hsmall
      obtain ⟨τ, ⟨hτa, hτb⟩, hτ⟩ := hex (max t₀ (s - δ)) (s - δ / 3) (le_max_left _ _)
        (by linarith) (by
          rcases le_total t₀ (s - δ) with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith)
      have hτ0 : t₀ ≤ τ := (le_max_left _ _).trans hτa
      have hcτ : cl τ := ih τ hτ hτ0 (by linarith) (by push_cast at hn; nlinarith)
      exact hstep τ s hτ hcτ hs (by linarith) (by linarith [le_max_right t₀ (s - δ)])
  intro s hs hts hs0
  obtain ⟨n, hn⟩ := exists_nat_ge ((s - t₀) / (δ / 3))
  exact key n s hs hts hs0 (by rwa [div_le_iff₀ (by positivity)] at hn)

/-! ### The starting time -/

/-- `|B*₄| = 4 · 8ᴺ`. -/
theorem volume_openBox_four : volume (openBox N 4 4) = ENNReal.ofReal (8 ^ N * 4) := by
  rw [volume_openBox 4 4 (by norm_num) (by norm_num)]; norm_num

/-- `|Ω| ≥ (7/8) |B*₄|` (Bernoulli). -/
theorem volume_Ωb_ge : ENNReal.ofReal (7 / 8 * (8 ^ N * 4)) ≤ volume (Ωb N) := by
  have hr := rΩ_ge (N := N)
  rw [Ωb, volume_openBox _ _ (by linarith) (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  set x : ℝ := 1 / (8 * ((N : ℝ) + 1))
  have hx : rΩ N = 4 * (1 + -x) := by simp only [rΩ, x]; field_simp; ring
  have hx1 : x ≤ 1 := by
    simp only [x]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hb := one_add_mul_le_pow (a := -x) (by linarith) (N + 1)
  have hnx : ((N + 1 : ℕ) : ℝ) * -x = -(1 / 8) := by simp only [x]; push_cast; field_simp
  rw [hnx] at hb
  rw [hx, show (2 * (4 * (1 + -x))) ^ N * (4 * (1 + -x)) = 8 ^ N * 4 * (1 + -x) ^ (N + 1) by
    rw [show 2 * (4 * (1 + -x)) = 8 * (1 + -x) by ring, mul_pow, pow_succ]; ring]
  have : (0 : ℝ) < 8 ^ N * 4 := by positivity
  nlinarith

namespace L8Data

variable (D : L8Data N Φ)

/-- **The starting time**: a good `t₀ ∈ (−4, −1]` with `|A(t₀)| ≥ |B*₄|/12`. -/
theorem exists_t0 {tV K γ L β : ℝ}
    (hbad : volume {t | t ∈ Set.Ioc (-4 : ℝ) 0 ∧ ¬ D.Good tV K γ L t} ≤ ENNReal.ofReal β)
    (hβ0 : 0 ≤ β) (hβ : β < 1 / 4)
    (hhalf : volume (cylStar (N := N) 4) / 2 ≤
      volume {q | q ∈ cylStar (N := N) 4 ∧ D.a * ext D.θ q + D.c ≤ 0}) :
    ∃ t₀ ∈ Set.Ioc (-4 : ℝ) (-1), D.Good tV K γ L t₀ ∧
      ENNReal.ofReal (8 ^ N * 4 / 12) ≤ volume (D.sA t₀) := by
  set V4 : ℝ := 8 ^ N * 4
  have hV4 : 0 < V4 := by positivity
  set J := Set.Ioc (-4 : ℝ) (-1)
  -- `∫_J |A(t)| ≥ V4/2`
  have hSA : MeasurableSet {q : ℝ × P | q.2 ∈ Ωb N ∧ D.U q.1 q.2 ≤ 0} :=
    ((isOpen_openBox _ _).measurableSet.preimage measurable_snd).inter
      (measurableSet_le D.measurable_U measurable_const)
  have hI : ENNReal.ofReal (V4 / 2) ≤ ∫⁻ t in J, volume (D.sA t) := by
    have e1 : ∫⁻ t in J, volume (D.sA t) =
        volume ({q : ℝ × P | q.2 ∈ Ωb N ∧ D.U q.1 q.2 ≤ 0} ∩ J ×ˢ Set.univ) :=
      lintegral_volume_slice hSA measurableSet_Ioc
    have hsub : {q | q ∈ cylStar (N := N) 4 ∧ D.a * ext D.θ q + D.c ≤ 0} ⊆
        ({q : ℝ × P | q.2 ∈ Ωb N ∧ D.U q.1 q.2 ≤ 0} ∩ J ×ˢ Set.univ) ∪
          (J ×ˢ (openBox N 4 4 \ Ωb N)) ∪ (Set.Ioc (-1 : ℝ) 0 ×ˢ openBox N 4 4) := by
      rintro ⟨t, p⟩ ⟨hq, hU⟩
      rw [cylStar_eq] at hq
      obtain ⟨ht, hp⟩ := hq
      by_cases ht1 : t ≤ -1
      · by_cases hpΩ : p ∈ Ωb N
        · exact Or.inl (Or.inl ⟨⟨hpΩ, hU⟩, ⟨ht.1, ht1⟩, trivial⟩)
        · exact Or.inl (Or.inr ⟨⟨ht.1, ht1⟩, hp, hpΩ⟩)
      · exact Or.inr ⟨⟨not_le.1 ht1, ht.2⟩, hp⟩
    have hdiff : volume (openBox N 4 4 \ Ωb N) ≤ ENNReal.ofReal (V4 / 8) := by
      rw [measure_diff Ωb_subset (isOpen_openBox _ _).measurableSet.nullMeasurableSet
        (volume_openBox_ne_top _ _), volume_openBox_four]
      calc ENNReal.ofReal V4 - volume (Ωb N) ≤ ENNReal.ofReal V4 - ENNReal.ofReal (7 / 8 * V4) :=
            tsub_le_tsub_left volume_Ωb_ge _
        _ = ENNReal.ofReal (V4 / 8) := by
            rw [← ENNReal.ofReal_sub _ (by positivity)]; congr 1; ring
    have hcyl : volume (cylStar (N := N) 4) = ENNReal.ofReal (4 * V4) := by
      rw [cylStar_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
        volume_openBox_four, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; simp only [V4]; ring
    have hup := hhalf.trans (measure_mono hsub)
    rw [hcyl] at hup
    have h2 : volume (J ×ˢ (openBox N 4 4 \ Ωb N)) ≤ ENNReal.ofReal (3 * (V4 / 8)) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
        show (-1 : ℝ) - -4 = 3 by norm_num, ENNReal.ofReal_mul (by norm_num)]
      gcongr
    have h3 : volume (Set.Ioc (-1 : ℝ) 0 ×ˢ openBox N 4 4) = ENNReal.ofReal V4 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, volume_openBox_four,
        show (0 : ℝ) - -1 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
    have hsum : ENNReal.ofReal (4 * V4) / 2 ≤
        (∫⁻ t in J, volume (D.sA t)) + ENNReal.ofReal (3 * (V4 / 8)) + ENNReal.ofReal V4 := by
      exact hup.trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        (add_le_add e1.symm.le h2)) h3.le))
    set I := ∫⁻ t in J, volume (D.sA t)
    have hX : ENNReal.ofReal (V4 / 2) + ENNReal.ofReal (3 * (V4 / 8) + V4) ≤
        I + ENNReal.ofReal (3 * (V4 / 8) + V4) := by
      calc ENNReal.ofReal (V4 / 2) + ENNReal.ofReal (3 * (V4 / 8) + V4)
          = ENNReal.ofReal (V4 / 2 + (3 * (V4 / 8) + V4)) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
        _ ≤ ENNReal.ofReal (4 * V4) / 2 := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by norm_num)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ I + ENNReal.ofReal (3 * (V4 / 8)) + ENNReal.ofReal V4 := hsum
        _ = I + ENNReal.ofReal (3 * (V4 / 8) + V4) := by
            rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hX
  -- if no good time in `J` had `|A| ≥ V4/12`, then `∫_J |A| < V4/2`
  by_contra hcon
  push Not at hcon
  set bad := {t | t ∈ Set.Ioc (-4 : ℝ) 0 ∧ ¬ D.Good tV K γ L t}
  have hpt : ∀ t ∈ J, volume (D.sA t) ≤
      bad.indicator (fun _ => ENNReal.ofReal V4) t + ENNReal.ofReal (V4 / 12) := by
    intro t ht
    by_cases hg : D.Good tV K γ L t
    · exact (hcon t ht hg).le.trans le_add_self
    · have hb : t ∈ bad := ⟨⟨ht.1, ht.2.trans (by norm_num)⟩, hg⟩
      rw [Set.indicator_of_mem hb]
      refine le_trans ?_ le_self_add
      calc volume (D.sA t) ≤ volume (openBox N 4 4) := measure_mono fun p hp => Ωb_subset hp.1
        _ = ENNReal.ofReal V4 := volume_openBox_four
  have hupper : ∫⁻ t in J, volume (D.sA t) ≤ ENNReal.ofReal (V4 * β + V4 / 4) := by
    calc ∫⁻ t in J, volume (D.sA t)
        ≤ ∫⁻ t in J, (bad.indicator (fun _ => ENNReal.ofReal V4) t + ENNReal.ofReal (V4 / 12)) :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ = (∫⁻ t in J, bad.indicator (fun _ => ENNReal.ofReal V4) t) +
            ENNReal.ofReal (V4 / 12) * volume J := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ ENNReal.ofReal V4 * ENNReal.ofReal β + ENNReal.ofReal (V4 / 12) * ENNReal.ofReal 3 := by
          gcongr
          · exact (lintegral_indicator_const_le _ _).trans
              (mul_le_mul' le_rfl ((Measure.le_iff'.1 Measure.restrict_le_self _).trans hbad))
          · rw [Real.volume_Ioc]; norm_num
      _ = ENNReal.ofReal (V4 * β + V4 / 4) := by
          simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
          congr 1; ring
  have := hI.trans hupper
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  nlinarith

end L8Data

end CaffarelliVasseur2010
