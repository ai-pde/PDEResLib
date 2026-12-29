import PDEResLib.Toolkit.MeasureTheory.Lp.LpDualityRepresentation
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakConvergenceSequences
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Weak convergence and weak sequential compactness in `L^p`, `1 < p < ∞`

For a finite measure `μ` and `1 < p < ∞` with conjugate exponent `q` (`1/p + 1/q = 1`):

* `LpDuality.weakTendsto_iff_forall_integral`: weak convergence `u_k ⇀ u` in `L^p(μ)` (i.e.
  `Λ(u_k) → Λ(u)` for every `Λ ∈ (L^p)*`, `WeakConv.WeakTendsto`) holds **iff**
  `∫ u_k h → ∫ u h` for every `h ∈ L^q(μ)` — the textbook definition of weak convergence in `L^p`
  (Evans Appendix D), by the duality `(L^p)* = L^q` (`LpDuality.exists_Lq_rep`);
* `LpDuality.exists_subseq_weakTendsto`: **weak sequential compactness**: every bounded sequence
  in `L^p(μ)` has a weakly convergent subsequence (`μ` on a countably generated σ-algebra, so that
  `L^q(μ)` is separable). Proof: the pairings `h ↦ ∫ h u_k` form a bounded sequence in the dual of
  the separable space `L^q`; the sequential Banach–Alaoglu theorem
  (`WeakDual.isSeqCompact_closedBall`) gives a weak-* convergent subsequence, whose limit functional
  is represented by some `u ∈ L^p` by duality `(L^q)* = L^p`.
* `LpDuality.exists_subseq_weakTendsto_fin`: the same for finitely many sequences simultaneously
  (one common subsequence), by induction.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace WeakConv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A subsequence of a weakly convergent sequence converges weakly to the same limit. -/
theorem WeakTendsto.comp_strictMono {x : ℕ → X} {a : X} (h : WeakTendsto x a) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : WeakTendsto (fun j ↦ x (φ j)) a :=
  fun ℓ ↦ (h ℓ).comp hφ.tendsto_atTop

end WeakConv

namespace LpDuality

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]

omit [IsFiniteMeasure μ] [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- Hölder: `|∫ f g| ≤ ‖f‖_{L^p} ‖g‖_{L^q}` for `f ∈ L^p`, `g ∈ L^q` (as `Lp` elements). -/
theorem abs_integral_mul_le_norm_mul_norm (f : Lp ℝ p μ) (g : Lp ℝ q μ) :
    |∫ x, f x * g x ∂μ| ≤ ‖f‖ * ‖g‖ := by
  have h1 : ‖∫ x, f x * g x ∂μ‖ ≤ (∫⁻ x, ENNReal.ofReal ‖f x * g x‖ ∂μ).toReal :=
    norm_integral_le_lintegral_norm _
  simp_rw [ofReal_norm] at h1
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have hm : AEStronglyMeasurable (fun x ↦ f x * g x) μ :=
    (Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable g)
  rw [Lp.norm_def, Lp.norm_def, ← eLpNorm_one_eq_lintegral_eNorm hm, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top g)) ?_
  exact eLpNorm_smul_le_mul_eLpNorm (Lp.aestronglyMeasurable f) (Lp.aestronglyMeasurable g)

omit [IsFiniteMeasure μ] in
/-- The pairing functional `f ↦ ∫ f g` has norm at most `‖g‖_{L^q}`. -/
theorem norm_pairingCLM_le (g : Lp ℝ q μ) : ‖(pairingCLM g : Lp ℝ p μ →L[ℝ] ℝ)‖ ≤ ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun f ↦ by
    rw [pairingCLM_apply, Real.norm_eq_abs, mul_comm]
    exact abs_integral_mul_le_norm_mul_norm f g

/-- **Weak convergence in `L^p` is pairing convergence against `L^q`** (`1 < p < ∞`, `μ` finite):
`Λ(u_k) → Λ(u)` for every `Λ ∈ (L^p)*` iff `∫ u_k h → ∫ u h` for every `h ∈ L^q`. -/
theorem weakTendsto_iff_forall_integral (hp1 : 1 < p) (hpt : p ≠ ⊤) (u : ℕ → Lp ℝ p μ)
    (ulim : Lp ℝ p μ) :
    WeakConv.WeakTendsto u ulim ↔
      ∀ h : Lp ℝ q μ, Tendsto (fun k ↦ ∫ x, u k x * h x ∂μ) atTop (𝓝 (∫ x, ulim x * h x ∂μ)) := by
  constructor
  · intro H h
    have := H (pairingCLM h)
    simpa only [pairingCLM_apply] using this
  · intro H Λ
    obtain ⟨g, hg⟩ := exists_Lq_rep (q := q) hpt Λ hp1
    simp only [hg]
    exact H g

/-- **Weak sequential compactness of bounded sets in `L^p`** (`1 < p < ∞`, `μ` finite on a
countably generated σ-algebra): every bounded sequence has a weakly convergent subsequence. -/
theorem exists_subseq_weakTendsto [MeasurableSpace.CountablyGenerated α] (hp1 : 1 < p) (hpt : p ≠ ⊤)
    (hq1 : 1 < q) (hqt : q ≠ ⊤) (u : ℕ → Lp ℝ p μ) {M : ℝ} (hM : ∀ k, ‖u k‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (ulim : Lp ℝ p μ), StrictMono φ ∧
      WeakConv.WeakTendsto (fun j ↦ u (φ j)) ulim := by
  have : Fact (q ≠ ⊤) := ⟨hqt⟩
  -- the pairings `h ↦ ∫ h u_k` in the weak dual of `L^q`
  let T : Lp ℝ p μ → WeakDual ℝ (Lp ℝ q μ) := fun v ↦
    StrongDual.toWeakDual (pairingCLM (p := q) (q := p) v)
  have hmem : ∀ k, T (u k) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (Lp ℝ q μ)) M := by
    intro k
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, T,
      StrongDual.toStrongDual_toWeakDual]
    exact (norm_pairingCLM_le (u k)).trans (hM k)
  obtain ⟨Λw, -, φ, hφ, hlim⟩ :=
    (WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := Lp ℝ q μ) 0 M) hmem
  -- represent the limit functional by an element of `L^p`
  obtain ⟨ulim, hulim⟩ := exists_Lq_rep (p := q) (q := p) hqt (WeakDual.toStrongDual Λw) hq1
  refine ⟨φ, ulim, hφ, ?_⟩
  rw [weakTendsto_iff_forall_integral (q := q) hp1 hpt]
  intro h
  have h1 : Tendsto (fun j ↦ (T (u (φ j))) h) atTop (𝓝 (Λw h)) :=
    ((WeakDual.continuous_eval continuous_id h).tendsto Λw).comp hlim
  have h2 : ∀ j, (T (u (φ j))) h = ∫ x, u (φ j) x * h x ∂μ := fun j ↦ by
    simp only [T, StrongDual.toWeakDual_apply, pairingCLM_apply]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  have h3 : Λw h = ∫ x, ulim x * h x ∂μ := by
    rw [← WeakDual.toStrongDual_apply, hulim h]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  simpa only [h2, h3] using h1

/-- Weak sequential compactness for finitely many bounded sequences simultaneously: one common
subsequence along which all of them converge weakly. -/
theorem exists_subseq_weakTendsto_fin [MeasurableSpace.CountablyGenerated α] (hp1 : 1 < p)
    (hpt : p ≠ ⊤) (hq1 : 1 < q) (hqt : q ≠ ⊤) :
    ∀ (n : ℕ) (v : Fin n → ℕ → Lp ℝ p μ) (M : ℝ), (∀ i k, ‖v i k‖ ≤ M) →
      ∃ (φ : ℕ → ℕ) (w : Fin n → Lp ℝ p μ), StrictMono φ ∧
        ∀ i, WeakConv.WeakTendsto (fun j ↦ v i (φ j)) (w i) := by
  intro n
  induction n with
  | zero =>
    intro v M _
    exact ⟨id, fun i ↦ i.elim0, strictMono_id, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro v M hM
    obtain ⟨φ₁, w₁, hφ₁, hw₁⟩ := ih (fun i ↦ v (Fin.castSucc i)) M fun i k ↦ hM _ k
    obtain ⟨φ₂, wl, hφ₂, hwl⟩ := exists_subseq_weakTendsto (q := q) hp1 hpt hq1 hqt
      (fun j ↦ v (Fin.last n) (φ₁ j)) (M := M) fun j ↦ hM _ _
    refine ⟨φ₁ ∘ φ₂, Fin.snoc w₁ wl, hφ₁.comp hφ₂, fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simpa [Fin.snoc_last] using hwl
    · simp only [Fin.snoc_castSucc]
      exact (hw₁ i).comp_strictMono hφ₂

end LpDuality
