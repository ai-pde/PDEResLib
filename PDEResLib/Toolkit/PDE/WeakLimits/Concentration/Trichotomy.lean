import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# The first concentration–compactness lemma

Let `ρₙ` be measures of the same finite mass `M > 0` on a metric space. After passing to a
subsequence, one of three things happens (P.-L. Lions):

* **compactness**: up to small errors the mass stays in balls `B(yₙ, R)` with `R` fixed;
* **vanishing**: the mass in balls of fixed radius tends to zero, uniformly in the centre;
* **dichotomy**: the mass splits into two parts, of masses `ℓ` and `M - ℓ` with `0 < ℓ < M`, whose
  distance tends to infinity.

The proof uses the concentration functions `r ↦ sup_y ρₙ(B(y, r))` of P. Lévy.

## Main definitions

* `PDEResLib.concentrationFun ρ r`: the concentration function `sup_y ρ(B(y, r))`.
* `PDEResLib.IsTightUpToTranslation`, `PDEResLib.IsVanishing`, `PDEResLib.IsDichotomous`.

## Main results

* `PDEResLib.concentration_compactness_trichotomy`: the lemma.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The concentration function `sup_y ρ(B(y, r))` of a measure `ρ`. -/
def concentrationFun (ρ : Measure X) (r : ℝ) : ℝ≥0∞ := ⨆ y, ρ (ball y r)

/-- Compactness: there are centres `yₙ` such that, for every `ε > 0`, all but `ε` of the mass of
`ρₙ` lies in `B(yₙ, R)` for large `n`, with `R` independent of `n`. -/
def IsTightUpToTranslation (ρ : ℕ → Measure X) : Prop :=
  ∃ y : ℕ → X, ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ R : ℝ, ∀ᶠ n in atTop, ρ n (ball (y n) R)ᶜ ≤ ε

/-- Vanishing: the mass of `ρₙ` in balls of fixed radius tends to zero, uniformly in the centre. -/
def IsVanishing (ρ : ℕ → Measure X) : Prop :=
  ∀ r : ℝ, Tendsto (fun n ↦ concentrationFun (ρ n) r) atTop (𝓝 0)

/-- Dichotomy: for some `0 < ℓ < M`, the mass of `ρₙ` in `B(yₙ, Rₙ)` tends to `ℓ` and the mass
outside `B(yₙ, Sₙ)` tends to `M - ℓ`, where `Rₙ → ∞` and `Sₙ - Rₙ → ∞`. -/
def IsDichotomous (ρ : ℕ → Measure X) (M : ℝ≥0∞) : Prop :=
  ∃ ℓ : ℝ≥0∞, 0 < ℓ ∧ ℓ < M ∧ ∃ (y : ℕ → X) (R S : ℕ → ℝ), Tendsto R atTop atTop ∧
    Tendsto (fun n ↦ S n - R n) atTop atTop ∧
    Tendsto (fun n ↦ ρ n (ball (y n) (R n))) atTop (𝓝 ℓ) ∧
    Tendsto (fun n ↦ ρ n (ball (y n) (S n))ᶜ) atTop (𝓝 (M - ℓ))

/-- Concentration functions are monotone. -/
theorem concentrationFun_mono (ρ : Measure X) : Monotone (concentrationFun ρ) :=
  fun _ _ h ↦ iSup_mono fun _ ↦ measure_mono (ball_subset_ball h)

/-- The mass of a ball is at most the value of the concentration function. -/
theorem measure_ball_le_concentrationFun (ρ : Measure X) (y : X) (r : ℝ) :
    ρ (ball y r) ≤ concentrationFun ρ r := le_iSup (fun y ↦ ρ (ball y r)) y

/-- If for every `j` the property `P j n` holds for large `n`, then `P (m n) n` holds for large `n`,
for some sequence `m n → ∞`. -/
private theorem exists_tendsto_eventually {P : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ n in atTop, P j n) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ᶠ n in atTop, P (m n) n := by
  classical
  refine ⟨fun n ↦ Nat.findGreatest (fun j ↦ P j n) n, tendsto_atTop.2 fun j ↦ ?_, ?_⟩
  · filter_upwards [h j, eventually_ge_atTop j] with n hn hj
    exact Nat.le_findGreatest hj hn
  · filter_upwards [h 0] with n hn
    exact Nat.findGreatest_spec (P := fun j ↦ P j n) (Nat.zero_le n) hn

variable [OpensMeasurableSpace X]

/-- If the values of the concentration functions at the integers converge to `Q`, and `sup Q` is the
total mass `M` of the measures `σₙ`, then `(σₙ)` is tight up to translations. -/
theorem isTightUpToTranslation_of_tendsto [Nonempty X] {σ : ℕ → Measure X} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hM0 : M ≠ 0) (hσ : ∀ n, σ n univ = M) {Q : ℕ → ℝ≥0∞}
    (hQ : ∀ k : ℕ, Tendsto (fun n ↦ concentrationFun (σ n) k) atTop (𝓝 (Q k)))
    (hQM : ⨆ k, Q k = M) : IsTightUpToTranslation σ := by
  have hfin (n : ℕ) : IsFiniteMeasure (σ n) := ⟨by rw [hσ]; exact hM.lt_top⟩
  -- balls of a fixed radius which contain more than a given mass `a < M`
  have hball (a : ℝ≥0∞) (ha : a < M) : ∃ k : ℕ, ∀ᶠ n in atTop, ∃ y, a < σ n (ball y k) := by
    obtain ⟨k, hk⟩ := lt_iSup_iff.1 (hQM.symm ▸ ha)
    exact ⟨k, ((hQ k).eventually_const_lt hk).mono fun n hn ↦ lt_iSup_iff.1 hn⟩
  obtain ⟨k₀, hk₀⟩ := hball _ (ENNReal.half_lt_self hM0 hM)
  have hy (n : ℕ) : ∃ y, (∃ z, M / 2 < σ n (ball z k₀)) → M / 2 < σ n (ball y k₀) := by
    by_cases h : ∃ z, M / 2 < σ n (ball z k₀)
    · exact h.imp fun z hz _ ↦ hz
    · exact ⟨Classical.arbitrary X, fun h' ↦ absurd h' h⟩
  choose y hy using hy
  refine ⟨y, fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := hball _ (max_lt (ENNReal.sub_lt_self hM hM0 hε) (ENNReal.half_lt_self hM0 hM))
  refine ⟨k₀ + 2 * k, ?_⟩
  filter_upwards [hk₀, hk] with n h1 ⟨z, hz⟩
  -- two balls with more than half of the mass meet
  obtain ⟨x, hx1, hx2⟩ : (ball (y n) k₀ ∩ ball z k).Nonempty :=
    nonempty_inter_of_measure_lt_add (σ n) measurableSet_ball (subset_univ _) (subset_univ _) (by
      rw [hσ, ← ENNReal.add_halves M]
      exact ENNReal.add_lt_add (hy n h1) ((le_max_right _ _).trans_lt hz))
  have hsub : ball z k ⊆ ball (y n) (k₀ + 2 * k) := fun w hw ↦ by
    rw [mem_ball] at *
    linarith [dist_triangle w z (y n), dist_triangle_left z (y n) x]
  rw [measure_compl measurableSet_ball (measure_ne_top _ _), hσ]
  exact tsub_le_iff_left.2 (tsub_le_iff_right.1
    ((le_max_left _ _).trans (hz.le.trans (measure_mono hsub))))

/-- If the values of the concentration functions at the integers converge to `Q`, where
`0 < sup Q < M` and `M` is the total mass of the measures `σₙ`, then `(σₙ)` is dichotomous. -/
theorem isDichotomous_of_tendsto [Nonempty X] {σ : ℕ → Measure X} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hσ : ∀ n, σ n univ = M) {Q : ℕ → ℝ≥0∞} (hQmono : Monotone Q)
    (hQ : ∀ k : ℕ, Tendsto (fun n ↦ concentrationFun (σ n) k) atTop (𝓝 (Q k)))
    (h0 : ⨆ k, Q k ≠ 0) (hQM : ⨆ k, Q k < M) : IsDichotomous σ M := by
  have hfin (n : ℕ) : IsFiniteMeasure (σ n) := ⟨by rw [hσ]; exact hM.lt_top⟩
  have hQℓ : Tendsto Q atTop (𝓝 (⨆ k, Q k)) := tendsto_atTop_iSup hQmono
  have hℓt : ⨆ k, Q k ≠ ⊤ := ne_top_of_le_ne_top hM hQM.le
  have hQt (k : ℕ) : Q k ≠ ⊤ := ne_top_of_le_ne_top hℓt (le_iSup Q k)
  set e : ℕ → ℝ≥0∞ := fun j ↦ ((j : ℝ≥0∞) + 1)⁻¹
  have he0 (j : ℕ) : 0 < e j := ENNReal.inv_pos.2 (by finiteness)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
  obtain ⟨m, hm, hmP⟩ := exists_tendsto_eventually (P := fun j n ↦
    Q j - e j ≤ concentrationFun (σ n) j ∧
      concentrationFun (σ n) ((j ^ 2 : ℕ) : ℝ) ≤ Q (j ^ 2) + e j) fun j ↦ by
    filter_upwards [(ENNReal.tendsto_nhds (hQt j)).1 (hQ j) (e j) (he0 j),
      (ENNReal.tendsto_nhds (hQt (j ^ 2))).1 (hQ (j ^ 2)) (e j) (he0 j)] with n h1 h2
    exact ⟨h1.1, h2.2⟩
  have hy (n : ℕ) : ∃ y, concentrationFun (σ n) (m n) - e n ≤ σ n (ball y (m n)) := by
    rcases eq_or_ne (concentrationFun (σ n) (m n)) 0 with h0 | h0
    · exact ⟨Classical.arbitrary X, by simp [h0]⟩
    · obtain ⟨y, hy⟩ := lt_iSup_iff.1 (ENNReal.sub_lt_self (ne_top_of_le_ne_top hM
        (iSup_le fun y ↦ (measure_mono (subset_univ _)).trans (hσ n).le)) h0 (he0 n).ne')
      exact ⟨y, hy.le⟩
  choose y hy using hy
  have hlow : Tendsto (fun n ↦ Q (m n) - e (m n) - e n) atTop (𝓝 (⨆ k, Q k)) := by
    simpa using ENNReal.Tendsto.sub (ENNReal.Tendsto.sub (hQℓ.comp hm) (he.comp hm) (.inl hℓt)) he
      (.inr ENNReal.zero_ne_top)
  have hup : Tendsto (fun n ↦ Q (m n ^ 2) + e (m n)) atTop (𝓝 (⨆ k, Q k)) := by
    simpa using (hQℓ.comp ((tendsto_pow_atTop two_ne_zero).comp hm)).add (he.comp hm)
  have h1 : ∀ᶠ n in atTop, Q (m n) - e (m n) - e n ≤ σ n (ball (y n) (m n)) :=
    hmP.mono fun n hn ↦ (tsub_le_tsub_right hn.1 _).trans (hy n)
  have h2 : ∀ᶠ n in atTop, σ n (ball (y n) ((m n ^ 2 : ℕ) : ℝ)) ≤ Q (m n ^ 2) + e (m n) :=
    hmP.mono fun n hn ↦ (measure_ball_le_concentrationFun _ _ _).trans hn.2
  have h3 (n : ℕ) : σ n (ball (y n) (m n)) ≤ σ n (ball (y n) ((m n ^ 2 : ℕ) : ℝ)) :=
    measure_mono (ball_subset_ball (by exact_mod_cast Nat.le_self_pow two_ne_zero _))
  refine ⟨_, pos_iff_ne_zero.2 h0, hQM, y, fun n ↦ m n, fun n ↦ ((m n ^ 2 : ℕ) : ℝ),
    tendsto_natCast_atTop_atTop.comp hm, ?_, ?_, ?_⟩
  · have h4 : Tendsto (fun t : ℝ ↦ t * (t - 1)) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    refine (h4.comp (tendsto_natCast_atTop_atTop.comp hm)).congr fun n ↦ ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup h1
      (h2.mono fun n hn ↦ (h3 n).trans hn)
  · simp only [measure_compl measurableSet_ball (measure_ne_top _ _), hσ]
    exact ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow
      hup (h1.mono fun n hn ↦ hn.trans (h3 n)) h2) (.inl hM)

/-- **The first concentration–compactness lemma** (P.-L. Lions): measures `ρₙ` with the same finite
mass `M > 0` have a subsequence for which compactness, vanishing or dichotomy holds. -/
theorem concentration_compactness_trichotomy {ρ : ℕ → Measure X} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hM0 : M ≠ 0) (hρ : ∀ n, ρ n univ = M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (IsTightUpToTranslation (fun n ↦ ρ (φ n)) ∨
      IsVanishing (fun n ↦ ρ (φ n)) ∨ IsDichotomous (fun n ↦ ρ (φ n)) M) := by
  -- a subsequence along which the concentration functions converge at the integers
  obtain ⟨Q, φ, hφ, hQ⟩ := CompactSpace.tendsto_subseq
    (fun n (k : ℕ) ↦ concentrationFun (ρ n) k)
  rw [tendsto_pi_nhds] at hQ
  refine ⟨φ, hφ, ?_⟩
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hM0 (by rw [← hρ 0, univ_eq_empty_iff.2 h, measure_empty])
  have hQmono : Monotone Q := fun i j hij ↦ le_of_tendsto_of_tendsto' (hQ i) (hQ j) fun n ↦
    concentrationFun_mono _ (by exact_mod_cast hij)
  have hQM : ⨆ k, Q k ≤ M := iSup_le fun k ↦ le_of_tendsto' (hQ k) fun n ↦
    iSup_le fun y ↦ (measure_mono (subset_univ _)).trans (hρ _).le
  rcases hQM.eq_or_lt with h | h
  · exact .inl (isTightUpToTranslation_of_tendsto hM hM0 (fun _ ↦ hρ _) hQ h)
  rcases eq_or_ne (⨆ k, Q k) 0 with h0 | h0
  · refine .inr (.inl fun r ↦ ?_)
    obtain ⟨k, hk⟩ := exists_nat_ge r
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.iSup_eq_zero.1 h0 k ▸ hQ k) (fun _ ↦ zero_le) fun n ↦ concentrationFun_mono _ hk
  · exact .inr (.inr (isDichotomous_of_tendsto hM (fun _ ↦ hρ _) hQmono hQ h0 h))

end PDEResLib
