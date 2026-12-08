import PDEResearchLib.KineticTheory.Boltzmann.PhaseSobolev.EnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.EnergyCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.EnergyMollification
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Embeddings.SliceEmbedding

/-! # Density for the Hilbert spaces of the frozen equation

The energy spaces of [AMUXY12] are realized as phase Sobolev spaces `PhaseSobolevSpace I (⟨v⟩^p)`:
closed graphs of weighted weak derivative families in `L²(ℝ⁶)`. This file shows how to produce
elements from weak derivative families and from smooth compactly supported functions, and proves
that the latter are dense for antitone weights, by truncation and mollification.

## Main results

* `exists_energy_representative`: a weak derivative family with weighted components in `L²`
  defines an element of the energy space.
* `exists_smooth_energy_representative`: every smooth compactly supported function belongs to every
  weighted phase Sobolev space, with components `⟨v⟩^{p(a)} ∂^a f`.
* `dense_smooth_energySpace`: density of the smooth compactly supported functions.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)

/-- A family of phase derivatives with finite component energies has the
unique Hilbert-space representative of its zeroth-order field. -/
theorem exists_energy_representative {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
    {D : A → Phase → ℝ} (hD : HasPhaseWeakDerivatives I D)
    (hLp : ∀ a ∈ I.indices, MemLp (fun z => wt a z.2 * D a z) 2 volume) :
    ∃ u : PhaseSobolevSpace I wt, u.representative =ᵐ[volume] D 0 ∧
      ∀ a : PhaseDerivativeIndex I,
        ⇑(u.components a) =ᵐ[volume] fun z => wt a.val z.2 * D a.val z := by
  obtain ⟨u, hu⟩ := MemPhaseSobolev.exists_representative (weight := wt)
    (I := I) (f := D 0) ⟨D, rfl, hD, hLp⟩
  refine ⟨u, hu, fun a => ?_⟩
  have hU := (mem_phaseSobolevGraph_iff wt u.components).mp u.ofGraph.property
  filter_upwards [hU.ae_eq hD hu a.val a.property] with z hz
  rw [← phaseWeight_mul_componentRepresentative wt u.components a z, hz]

/-- A smooth compactly supported field belongs to every bracket-weighted
phase Sobolev space in the paper. -/
theorem exists_smooth_energy_representative {I : PhaseDerivativeSet 3 3} (p : A → ℝ)
    {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ u : PhaseSobolevSpace I (w ∘ p), u.representative =ᵐ[volume] f ∧
      ∀ a : PhaseDerivativeIndex I, ⇑(u.components a) =ᵐ[volume]
        fun z => bracket z.2 ^ p a.val * smoothPhaseDerivatives f a.val z := by
  have hLp (a : A) (_ : a ∈ I.indices) :
      MemLp (fun z => bracket z.2 ^ p a * smoothPhaseDerivatives f a z) 2 volume :=
    (((continuous_bracket_rpow (p a)).comp continuous_snd).mul
      (contDiff_smoothPhaseDerivatives hf a).continuous).memLp_of_hasCompactSupport
      (hasCompactSupport_smoothPhaseDerivatives hc a).mul_left
  obtain ⟨u, hu, hD⟩ := exists_energy_representative (I := I) (wt := w ∘ p)
    (smoothPhaseDerivatives_hasWeakDerivatives hf) hLp
  refine ⟨u, (by simpa only [smoothPhaseDerivatives_zero] using hu), fun a => ?_⟩
  exact hD a

/-- An element lies in the closure of a set if every component can be approximated within `δ` by
the components of a single element of the set, for every `δ > 0`. -/
private theorem phaseEnergy_mem_closure_of_components {I : PhaseDerivativeSet 3 3}
    {wt : PhaseWeight 3 3} (u : PhaseSobolevSpace I wt) (S : Set (PhaseSobolevSpace I wt))
    (h : ∀ δ : ℝ, 0 < δ → ∃ v ∈ S, ∀ a : PhaseDerivativeIndex I,
      ‖(v - u).components a‖ ≤ δ) : u ∈ closure S := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let N : ℝ := Fintype.card (PhaseDerivativeIndex I)
  let δ := ε / (2 * (N + 1))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨v, hv, hnorm⟩ := h δ hδ
  refine ⟨v, hv, ?_⟩
  have hsq : ‖v - u‖ ^ 2 ≤ N * δ ^ 2 := by
    rw [PhaseSobolevSpace.norm_sq]
    calc
      _ ≤ ∑ _a : PhaseDerivativeIndex I, δ ^ 2 :=
        Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hnorm a) 2
      _ = _ := by simp [N, nsmul_eq_mul]
  have hδ₁ : (N + 1) * δ = ε / 2 := by
    dsimp [δ]
    field_simp
  rw [dist_comm, dist_eq_norm]
  have hsq' : ‖v - u‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [← hδ₁, mul_pow]
    exact hsq.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg N]) (sq_nonneg δ))
  exact (le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hsq').trans_lt
    (by linarith)

/-- Bracket-weighted energy graphs admit the common smooth spatial and
velocity core. This is the ordinary energy density used for the embedding `V ↪ H` of the test
space into the energy space. -/
theorem dense_smooth_energySpace (I : PhaseDerivativeSet 3 3) {p : A → ℝ}
    (hp : Antitone p) :
    Dense {u : PhaseSobolevSpace I (w ∘ p) | ∃ f : Phase → ℝ, ContDiff ℝ ∞ f ∧
      HasCompactSupport f ∧ u.representative =ᵐ[volume] f} := by
  classical
  intro u
  apply phaseEnergy_mem_closure_of_components
  intro δ hδ
  let D := phaseComponentRepresentative (w ∘ p) u.components
  let G (n : ℕ) := weakPhaseProduct (phaseCutoffDerivatives n) D
  have hD := (mem_phaseSobolevGraph_iff (w ∘ p) u.components).mp u.ofGraph.property
  have hm (a : A) : Measurable (D a) := by
    by_cases ha : a ∈ I.indices
    · simp only [D, phaseComponentRepresentative, dif_pos ha]
      exact (continuous_inv_phaseWeight (w (p a))).measurable.mul
        (Lp.stronglyMeasurable _).measurable
    · simp [D, phaseComponentRepresentative, ha, measurable_zero]
  have he (a : PhaseDerivativeIndex I) :
      (fun z => bracket z.2 ^ p a.val * D a.val z) = ⇑(u.components a) :=
    funext (phaseWeight_mul_componentRepresentative (w ∘ p) u.components a)
  have hLp (a : A) (ha : a ∈ I.indices) :
      MemLp (fun z => bracket z.2 ^ p a * D a z) 2 volume := by
    rw [he ⟨a, ha⟩]
    exact Lp.memLp _
  have hδ' : 0 < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.mpr (by positivity)
  have hCut a := weightedEnergy_cutoff hp hm hLp a
  obtain ⟨n, hn⟩ := (eventually_all.2 fun a => (hCut a).2.eventually_lt_const hδ').exists
  let T (m : ℕ) (a : A) := mollifyPhaseComponent m (G n a)
  have hM (a : PhaseDerivativeIndex I) := weightedEnergy_mollify ((hCut a).1 n).2.1
    ((hCut a).1 n).2.2 (p a.val) ((hCut a).1 n).1
  obtain ⟨m, hm₀⟩ := (eventually_all.2 fun a => (hM a).2.2.eventually_lt_const hδ').exists
  have hG : HasPhaseWeakDerivatives I (G n) :=
    HasPhaseWeakDerivatives.weakPhaseProduct hD (contDiff_phaseCutoffDerivatives n)
      (fderiv_phaseCutoffDerivatives n)
  have hT : HasPhaseWeakDerivatives I (T m) :=
    mollify_hasPhaseWeakDerivatives hG (fun a ha => (hM ⟨a, ha⟩).1)
      (phaseMollifierBump m).contDiff_normed (phaseMollifierBump m).hasCompactSupport_normed
  have hCompact (a : PhaseDerivativeIndex I) := (hM a).2.1 m
  have hTLp (a : A) (ha : a ∈ I.indices) : MemLp
      (fun z => bracket z.2 ^ p a * T m a z) 2 volume :=
    (((continuous_bracket_rpow (p a)).comp continuous_snd).mul
      (hCompact ⟨a, ha⟩).1.continuous).memLp_of_hasCompactSupport (hCompact ⟨a, ha⟩).2.mul_left
  obtain ⟨v, hv, hv'⟩ := exists_energy_representative (wt := w ∘ p) hT hTLp
  refine ⟨v, ⟨T m 0, (hCompact ⟨0, I.zero_mem⟩).1, (hCompact ⟨0, I.zero_mem⟩).2, hv⟩,
    fun a => ?_⟩
  let U (z : Phase) := bracket z.2 ^ p a.val * (T m a.val z - G n a.val z)
  let V (z : Phase) := bracket z.2 ^ p a.val * (G n a.val z - D a.val z)
  have hu : AEStronglyMeasurable U volume :=
    (((continuous_bracket_rpow _).measurable.comp measurable_snd).mul
      ((hCompact a).1.continuous.measurable.sub ((hCut a).1 n).2.1)).aestronglyMeasurable
  have hv₀ : AEStronglyMeasurable V volume :=
    (((continuous_bracket_rpow _).measurable.comp measurable_snd).mul
      (((hCut a).1 n).2.1.sub (hm a.val))).aestronglyMeasurable
  have heq : ⇑((v - u).components a) =ᵐ[volume] U + V := by
    change ⇑(v.components a - u.components a) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_sub (v.components a) (u.components a), hv' a] with z hz hz'
    rw [hz, Pi.sub_apply, hz', ← he a]
    change bracket z.2 ^ p a.val * T m a.val z - bracket z.2 ^ p a.val * D a.val z = _
    dsimp [U, V]
    ring
  have hbound : eLpNorm (U + V) 2 volume ≤ ENNReal.ofReal δ := by
    refine (eLpNorm_add_le hu hv₀ (by norm_num)).trans ?_
    have hhalf := ENNReal.ofReal_add (show 0 ≤ δ / 2 by positivity) (show 0 ≤ δ / 2 by positivity)
    rw [show δ = δ / 2 + δ / 2 by ring, hhalf]
    exact add_le_add ((hm₀ a).le) ((hn a).le)
  rw [Lp.norm_def, eLpNorm_congr_ae heq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal hδ.le)

end KineticTheory.Boltzmann.AMUXY.JFA
