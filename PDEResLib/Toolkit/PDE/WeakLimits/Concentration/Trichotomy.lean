import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.Instances.ENNReal.Lemmas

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
  set σ : ℕ → Measure X := fun n ↦ ρ (φ n) with hσ
  have hσM (n : ℕ) : σ n univ = M := hρ _
  have hfin (n : ℕ) : IsFiniteMeasure (σ n) := ⟨by rw [hσM]; exact hM.lt_top⟩
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hM0 (by rw [← hρ 0, univ_eq_empty_iff.2 h, measure_empty])
  have hQ' (k : ℕ) : Tendsto (fun n ↦ concentrationFun (σ n) k) atTop (𝓝 (Q k)) := hQ k
  have hcM (n : ℕ) (r : ℝ) : concentrationFun (σ n) r ≤ M :=
    iSup_le fun y ↦ (measure_mono (subset_univ _)).trans (hσM n).le
  have hQM (k : ℕ) : Q k ≤ M := le_of_tendsto' (hQ' k) fun n ↦ hcM n k
  have hQmono : Monotone Q := fun i j hij ↦ le_of_tendsto_of_tendsto' (hQ' i) (hQ' j) fun n ↦
    concentrationFun_mono _ (by exact_mod_cast hij)
  set ℓ := ⨆ k, Q k with hℓ
  have hQℓ : Tendsto Q atTop (𝓝 ℓ) := tendsto_atTop_iSup hQmono
  have hℓM : ℓ ≤ M := iSup_le hQM
  have hcompl (n : ℕ) (y : X) (r : ℝ) : σ n (ball y r)ᶜ = M - σ n (ball y r) := by
    rw [measure_compl measurableSet_ball (measure_ne_top _ _), hσM]
  rcases hℓM.eq_or_lt with hℓM | hℓM
  · -- compactness
    left
    have hhalf : M / 2 < ℓ := (ENNReal.half_lt_self hM0 hM).trans_eq hℓM.symm
    -- balls of a fixed radius which contain more than a given mass `a < M`
    have hball (a : ℝ≥0∞) (ha : a < ℓ) : ∃ k : ℕ, ∀ᶠ n in atTop, ∃ y, a < σ n (ball y k) := by
      obtain ⟨k, hk⟩ := lt_iSup_iff.1 ha
      exact ⟨k, ((hQ' k).eventually_const_lt hk).mono fun n hn ↦ lt_iSup_iff.1 hn⟩
    obtain ⟨k₀, hk₀⟩ := hball _ hhalf
    have hy (n : ℕ) : ∃ y, (∃ z, M / 2 < σ n (ball z k₀)) → M / 2 < σ n (ball y k₀) := by
      by_cases h : ∃ z, M / 2 < σ n (ball z k₀)
      · exact h.imp fun z hz _ ↦ hz
      · exact ⟨hne.some, fun h' ↦ absurd h' h⟩
    choose y hy using hy
    refine ⟨y, fun ε hε ↦ ?_⟩
    have ha : max (M - ε) (M / 2) < ℓ :=
      max_lt ((ENNReal.sub_lt_self hM hM0 hε).trans_eq hℓM.symm) hhalf
    obtain ⟨k, hk⟩ := hball _ ha
    refine ⟨k₀ + 2 * k, ?_⟩
    filter_upwards [hk₀, hk] with n h1 ⟨z, hz⟩
    have h2 := hy n h1
    obtain ⟨x, hx1, hx2⟩ : (ball (y n) k₀ ∩ ball z k).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h
      have h3 : σ n (ball (y n) k₀) + σ n (ball z k) ≤ M := by
        rw [← measure_union h measurableSet_ball, ← hσM n]
        exact measure_mono (subset_univ _)
      have h4 := ENNReal.add_lt_add h2 ((le_max_right _ _).trans_lt hz)
      rw [ENNReal.add_halves] at h4
      exact absurd h3 (not_le.2 h4)
    have hsub : ball z k ⊆ ball (y n) (k₀ + 2 * k) := fun w hw ↦ by
      rw [mem_ball] at *
      have e1 := dist_triangle w z (y n)
      have e2 := dist_triangle z x (y n)
      rw [dist_comm z x] at e2
      linarith
    rw [hcompl]
    refine tsub_le_iff_left.2 ?_
    have h5 : M - ε ≤ σ n (ball (y n) (k₀ + 2 * k)) :=
      (le_max_left _ _).trans (hz.le.trans (measure_mono hsub))
    exact tsub_le_iff_right.1 h5
  right
  rcases eq_or_ne ℓ 0 with hℓ0 | hℓ0
  · -- vanishing
    left
    intro r
    obtain ⟨k, hk⟩ := exists_nat_ge r
    have h0 : Q k = 0 := le_antisymm ((le_iSup Q k).trans hℓ0.le) zero_le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h0 ▸ hQ' k)
      (fun _ ↦ zero_le) fun n ↦ concentrationFun_mono _ hk
  · -- dichotomy
    right
    have hℓt : ℓ ≠ ⊤ := ne_top_of_le_ne_top hM hℓM.le
    have hQt (k : ℕ) : Q k ≠ ⊤ := ne_top_of_le_ne_top hM (hQM k)
    set e : ℕ → ℝ≥0∞ := fun j ↦ ((j : ℝ≥0∞) + 1)⁻¹
    have he0 (j : ℕ) : 0 < e j := ENNReal.inv_pos.2 (by finiteness)
    have he : Tendsto e atTop (𝓝 0) := by
      have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
      simpa [e] using this
    obtain ⟨m, hm, hmP⟩ := exists_tendsto_eventually (P := fun j n ↦
      Q j - e j ≤ concentrationFun (σ n) j ∧
        concentrationFun (σ n) ((j ^ 2 : ℕ) : ℝ) ≤ Q (j ^ 2) + e j) fun j ↦ by
      filter_upwards [(ENNReal.tendsto_nhds (hQt j)).1 (hQ' j) (e j) (he0 j),
        (ENNReal.tendsto_nhds (hQt (j ^ 2))).1 (hQ' (j ^ 2)) (e j) (he0 j)] with n h1 h2
      exact ⟨h1.1, h2.2⟩
    have hy (n : ℕ) : ∃ y, concentrationFun (σ n) (m n) - e n ≤ σ n (ball y (m n)) := by
      rcases eq_or_ne (concentrationFun (σ n) (m n)) 0 with h0 | h0
      · exact ⟨hne.some, by simp [h0]⟩
      · obtain ⟨y, hy⟩ := lt_iSup_iff.1
          (ENNReal.sub_lt_self (ne_top_of_le_ne_top hM (hcM n (m n))) h0 (he0 n).ne')
        exact ⟨y, hy.le⟩
    choose y hy using hy
    have hem : Tendsto (fun n ↦ e (m n)) atTop (𝓝 0) := he.comp hm
    have hm2 : Tendsto (fun n ↦ m n ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp hm
    have hlow : Tendsto (fun n ↦ Q (m n) - e (m n) - e n) atTop (𝓝 ℓ) := by
      have h1 := ENNReal.Tendsto.sub (ENNReal.Tendsto.sub (hQℓ.comp hm) hem (.inl hℓt)) he
        (.inr ENNReal.zero_ne_top)
      simpa using h1
    have hup : Tendsto (fun n ↦ Q (m n ^ 2) + e (m n)) atTop (𝓝 ℓ) := by
      simpa using (hQℓ.comp hm2).add hem
    have hle (n : ℕ) : ((m n : ℕ) : ℝ) ≤ ((m n ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_self_pow two_ne_zero _
    have h1 : ∀ᶠ n in atTop, Q (m n) - e (m n) - e n ≤ σ n (ball (y n) (m n)) :=
      hmP.mono fun n hn ↦ (tsub_le_tsub_right hn.1 _).trans (hy n)
    have h2 : ∀ᶠ n in atTop, σ n (ball (y n) ((m n ^ 2 : ℕ) : ℝ)) ≤ Q (m n ^ 2) + e (m n) :=
      hmP.mono fun n hn ↦ (measure_ball_le_concentrationFun _ _ _).trans hn.2
    have h3 (n : ℕ) : σ n (ball (y n) (m n)) ≤ σ n (ball (y n) ((m n ^ 2 : ℕ) : ℝ)) :=
      measure_mono (ball_subset_ball (hle n))
    refine ⟨ℓ, pos_iff_ne_zero.2 hℓ0, hℓM, y, fun n ↦ m n, fun n ↦ ((m n ^ 2 : ℕ) : ℝ),
      tendsto_natCast_atTop_atTop.comp hm, ?_, ?_, ?_⟩
    · have h4 : Tendsto (fun t : ℝ ↦ t * (t - 1)) atTop atTop :=
        tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-1) tendsto_id)
      refine (h4.comp (tendsto_natCast_atTop_atTop.comp hm)).congr fun n ↦ ?_
      simp only [Function.comp_apply]
      push_cast
      ring
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup h1
        (h2.mono fun n hn ↦ (h3 n).trans hn)
    · simp only [hcompl]
      exact ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow
        hup (h1.mono fun n hn ↦ hn.trans (h3 n)) h2) (.inl hM)

end PDEResLib
