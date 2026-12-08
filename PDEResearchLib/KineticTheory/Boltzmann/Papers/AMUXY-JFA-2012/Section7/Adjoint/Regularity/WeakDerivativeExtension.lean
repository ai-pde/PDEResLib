import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Regularity.EnergyTranslation

/-! # One more derivative of a mixed phase Sobolev graph

Suppose `u` lies in the mixed graph with orders `(N, M)`, and its weak derivatives `vᵢ = ∂ᵢ u` in
all six phase directions lie in the same graph. Then `u` lies in the graph with orders
`(N + 1, M + 1)`. Each new index `a` is `c + eⱼ` for an old index `c`, and its component is taken
from `vⱼ`. The weak derivatives commute, so different predecessors give the same component. Antitone
weights let a new component inherit the norm bound of its predecessor.

## Main result

* `exists_phaseEnergy_enlargedOrders_of_weakDerivatives`: the element `U` of the enlarged graph,
  with the same representative as `u` and `‖U‖ ≤ √(#indices) · R`.

## Proof outline

For a new index `a` of the enlarged family, `exists_predecessor` writes `a = c + eⱼ` with `c` old.
The candidate derivative `∂^a u` is the stored `c`-component of `vⱼ`. Another predecessor `c'` with
`a = c' + eᵢ` gives the same function a.e. By `common_predecessor`, both come from a common `c''`,
and weak derivatives in two directions commute. `enlarged_hasPhaseWeakDerivatives` then verifies the
weak derivative relations of the enlarged family. `weightedPhaseComponent_memLp_le_of_le` gives the
`L²` bound of each new component, using that the weights decrease along the family. The element `U`
is obtained from `MemPhaseSobolev.exists_representative`.
-/

open Filter MeasureTheory PDEResLib TopologicalSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "J" => (Fin 3 ⊕ Fin 3)
local notation "e" => (fun j : J => (Pi.single j 1 : A))

/-! ### Index arithmetic in the derivative families -/

/-- Adding a unit index raises the total order by one. -/
private theorem totalOrder_add_unit (a : A) (i : J) :
    (∑ j, (a + e i) j) = (∑ j, a j) + 1 := by
  classical
  simp [Pi.add_apply, Finset.sum_add_distrib]

/-- Adding a unit index raises the velocity order by one for a velocity direction and keeps it for a
spatial direction. -/
private theorem velocityOrder_add_unit (a : A) (i : J) :
    velocityOrder (a + e i) = velocityOrder a + (i.elim (fun _ => 0) (fun _ => 1)) := by
  classical
  cases i <;> simp [velocityOrder, Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply]

/-- An index is below its successor `a + eᵢ`. -/
private theorem le_add_unit (a : A) (i : J) : a ≤ a + e i := fun j => Nat.le_add_right (a j) (e i j)

/-- If `aᵢ > 0`, then `a - eᵢ + eᵢ = a`. -/
private theorem sub_unit_add (a : A) (i : J) (hi : 0 < a i) : a - e i + e i = a := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    simpa only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] using Nat.sub_add_cancel hi
  · simp [Ne.symm h]

/-- Every index of the enlarged family outside the original family is `b + eᵢ` for some original
index `b` and direction `i`. -/
private theorem exists_predecessor {N M : ℕ} {a : A}
    (ha : a ∈ (derivativeOrders (N + 1) (M + 1)).indices)
    (hout : a ∉ (derivativeOrders N M).indices) :
    ∃ (i : J) (b : A), b ∈ (derivativeOrders N M).indices ∧ b + e i = a := by
  classical
  change (∑ j, a j) ≤ N + 1 ∧ velocityOrder a ≤ M + 1 at ha
  change ¬ ((∑ j, a j) ≤ N ∧ velocityOrder a ≤ M) at hout
  by_cases hv : velocityOrder a ≤ M
  · have ht : N < ∑ j, a j := by omega
    obtain ⟨i, hi⟩ : ∃ i, 0 < a i := by
      by_contra! hz
      have h0 : (∑ j, a j) = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hz i)
      omega
    let b := a - e i
    have he : b + e i = a := sub_unit_add a i hi
    have hle : b ≤ a := fun j => Nat.sub_le _ _
    refine ⟨i, b, ⟨?_, (velocityOrder_mono hle).trans hv⟩, he⟩
    rw [← he, totalOrder_add_unit] at ha
    omega
  · have ht : 0 < velocityOrder a := by omega
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, 0 < a (.inr i) := by
      by_contra! hz
      have h0 : velocityOrder a = 0 :=
        Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hz i)
      omega
    let b := a - e (.inr i)
    have he : b + e (.inr i) = a := sub_unit_add a (.inr i) hi
    rw [← he, totalOrder_add_unit, velocityOrder_add_unit] at ha
    simp only [Sum.elim_inr] at ha
    refine ⟨.inr i, b, ⟨?_, ?_⟩, he⟩
    · omega
    · omega

/-- If `a + eᵢ = b + eⱼ` with `i ≠ j`, both `a` and `b` are successors of a common index `c` of the
downward-closed family. -/
private theorem common_predecessor {I : PhaseDerivativeSet 3 3}
    {a b : A} {i j : J}
    (ha : a ∈ I.indices) (hij : i ≠ j) (hab : a + e i = b + e j) :
    ∃ c : A, c ∈ I.indices ∧ c + e j = a ∧ c + e i = b := by
  classical
  have hj : 0 < a j := by
    have h := congrFun hab j
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)] at h
    omega
  let c := a - e j
  have hca : c + e j = a := sub_unit_add a j hj
  refine ⟨c, I.downward_closed (fun k => Nat.sub_le _ _) ha, hca, ?_⟩
  apply add_right_cancel (b := e j)
  rw [add_right_comm, hca, hab]

/-! ### Building the element of the enlarged graph -/

/-- An antitone weight bounds a higher-coordinate representative by its predecessor norm: for
`b ≤ a`, `⟨v⟩^{p(a)} ∂^b y` is in `L²` with norm at most `‖y‖`, since `p(a) ≤ p(b)`. -/
private theorem weightedPhaseComponent_memLp_le_of_le
    {I : PhaseDerivativeSet 3 3} {p : A → ℝ} (hp : Antitone p)
    (y : PhaseSobolevSpace I (ContinuousWeight.bracketRpow (Vel 3) ∘ p))
    {a b : A} (hb : b ∈ I.indices) (hle : b ≤ a) {R : ℝ} (hy : ‖y‖ ≤ R) :
    let w := ContinuousWeight.bracketRpow (Vel 3) ∘ p
    let F := phaseComponentRepresentative w y.components b
    AEStronglyMeasurable F volume →
      MemLp (fun z => w a z.2 * F z) 2 volume ∧
      eLpNorm (fun z => w a z.2 * F z) 2 volume ≤ ENNReal.ofReal R := by
  intro w F hF
  let k : PhaseDerivativeIndex I := ⟨b, hb⟩
  have hMono : ∀ᵐ z ∂volume, ‖w a z.2 * F z‖ ≤ ‖w b z.2 * F z‖ :=
    ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos ((w a).pos_of_top z.2),
        abs_mul, abs_of_pos ((w b).pos_of_top z.2)]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (hp hle)
  refine ⟨((Lp.memLp (y.components k)).ae_eq
    (ae_of_all _ fun z => (phaseWeight_mul_componentRepresentative w y.components k z).symm)).mono
      ?_ hMono, (eLpNorm_mono_ae hMono).trans ?_⟩
  · exact ((w a).continuous_of_top.measurable.comp measurable_snd).aestronglyMeasurable.mul
      hF
  · rw [eLpNorm_congr_ae (ae_of_all _ (phaseWeight_mul_componentRepresentative _ _ k)),
      ← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((PiLp.norm_apply_le _ k).trans hy)

/-- A predecessor can absorb the next derivative when the extended component is admissible: if
`a + eᵢ` is in the enlarged family and `c + eⱼ = a`, then `c + eᵢ` is in the original family. -/
private theorem predecessor_add_unit_mem
    {N M : ℕ} {a c : A} {i j : J}
    (hb : a + e i ∈ (derivativeOrders (N + 1) (M + 1)).indices)
    (ha₀ : a ∉ (derivativeOrders N M).indices)
    (hc : c ∈ (derivativeOrders N M).indices) (hca : c + e j = a) :
    c + e i ∈ (derivativeOrders N M).indices := by
  change (∑ k, (a + e i) k) ≤ N + 1 ∧ velocityOrder (a + e i) ≤ M + 1 at hb
  change ¬ ((∑ k, a k) ≤ N ∧ velocityOrder a ≤ M) at ha₀
  change (∑ k, c k) ≤ N ∧ velocityOrder c ≤ M at hc
  change (∑ k, (c + e i) k) ≤ N ∧ velocityOrder (c + e i) ≤ M
  rw [totalOrder_add_unit, velocityOrder_add_unit] at hb ⊢
  have hva : M < velocityOrder a := by omega
  have htotal : (∑ k, a k) = (∑ k, c k) + 1 := by rw [← hca, totalOrder_add_unit]
  cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] at hb ⊢ <;> omega

/-- Consistent predecessor representatives satisfy the weak derivative relations on the enlarged
set. -/
private theorem enlarged_hasPhaseWeakDerivatives {N M : ℕ}
    {U D : A → Phase → ℝ} {W : J → A → Phase → ℝ} :
    let I := derivativeOrders N M
    let I' := derivativeOrders (N + 1) (M + 1)
    HasPhaseWeakDerivatives I U →
    (∀ j, HasPhaseWeakDerivatives I (W j)) →
    (∀ (i : J) (a : A), a ∈ I.indices →
      HasWeakLineDeriv volume ⊤ (U a) (phaseDirection i) (W i a)) →
    (∀ a ∈ I.indices, D a = U a) →
    (∀ a ∈ I'.indices, a ∉ I.indices →
      ∃ (j : J) (c : A), c ∈ I.indices ∧ c + e j = a ∧ D a = W j c) →
    (∀ (a b : A) (i : J), a ∈ I'.indices → a ∉ I.indices →
      b ∈ I.indices → b + e i = a → W i b =ᵐ[volume.restrict (⊤ : Opens Phase)] D a) →
    HasPhaseWeakDerivatives I' D := by
  intro I I' hU hW hdir hDold hDnew hchoice a i hb
  let b := a + e i
  have ha := I'.downward_closed (le_add_unit a i) hb
  by_cases hb₀ : b ∈ I.indices
  · rw [hDold b hb₀, hDold a (I.downward_closed (le_add_unit a i) hb₀)]
    exact hU a i hb₀
  by_cases ha₀ : a ∈ I.indices
  · rw [hDold a ha₀]
    exact (hdir i a ha₀).congr_ae Filter.EventuallyEq.rfl (hchoice b a i hb hb₀ ha₀ rfl)
  obtain ⟨j, c, hc, hca, hd⟩ := hDnew a ha ha₀
  rw [hd]
  have hci := predecessor_add_unit_mem hb ha₀ hc hca
  have hcb : c + e i + e j = b := by rw [add_right_comm, hca]
  exact (hW j c i hci).congr_ae Filter.EventuallyEq.rfl (hchoice b _ j hb hb₀ hci hcb)

/-- Extend the mixed graph by one total and one velocity order when the derivatives in all
coordinate directions belong to the original graph. Antitone weights allow a new component to
inherit the norm bound of its predecessor. -/
theorem exists_phaseEnergy_enlargedOrders_of_weakDerivatives {N M : ℕ} {p : A → ℝ}
    (hp : Antitone p)
    (u : PhaseSobolevSpace (derivativeOrders N M) (ContinuousWeight.bracketRpow (Vel 3) ∘ p))
    (v : J → PhaseSobolevSpace (derivativeOrders N M) (ContinuousWeight.bracketRpow (Vel 3) ∘ p))
    (hv : ∀ (i : J) (a : PhaseDerivativeIndex (derivativeOrders N M)),
      HasWeakLineDeriv volume ⊤
        (phaseComponentRepresentative (ContinuousWeight.bracketRpow (Vel 3) ∘ p) u.components a.val)
        (phaseDirection i)
        (phaseComponentRepresentative (ContinuousWeight.bracketRpow (Vel 3) ∘ p) (v i).components
          a.val))
    {R : ℝ} (huR : ‖u‖ ≤ R) (hvR : ∀ i, ‖v i‖ ≤ R) :
    ∃ U : PhaseSobolevSpace (derivativeOrders (N + 1) (M + 1))
        (ContinuousWeight.bracketRpow (Vel 3) ∘ p),
      U.representative =ᵐ[volume] u.representative ∧
      ‖U‖ ≤ Real.sqrt (Fintype.card (PhaseDerivativeIndex (derivativeOrders (N + 1) (M + 1)))) * R
        := by
  classical
  let I := derivativeOrders N M
  let I' := derivativeOrders (N + 1) (M + 1)
  let w := ContinuousWeight.bracketRpow (Vel 3) ∘ p
  let U := phaseComponentRepresentative w u.components
  let W (i : J) := phaseComponentRepresentative w (v i).components
  have hU := (mem_phaseSobolevGraph_iff w u.components).mp u.ofGraph.property
  have hW (i : J) := (mem_phaseSobolevGraph_iff w (v i).components).mp (v i).ofGraph.property
  have hdir (i : J) (a : A) (ha : a ∈ I.indices) :
      HasWeakLineDeriv volume ⊤ (U a) (phaseDirection i) (W i a) := hv i ⟨a, ha⟩
  let P (a : A) (ha : a ∈ I'.indices) (hn : a ∉ I.indices) :=
    (exists_predecessor ha hn).choose
  let B (a : A) (ha : a ∈ I'.indices) (hn : a ∉ I.indices) :=
    (exists_predecessor ha hn).choose_spec.choose
  have hPB (a : A) (ha : a ∈ I'.indices) (hn : a ∉ I.indices) :
      B a ha hn ∈ I.indices ∧ B a ha hn + e (P a ha hn) = a :=
    (exists_predecessor ha hn).choose_spec.choose_spec
  let D (a : A) := if ha : a ∈ I.indices then U a
    else if hm : a ∈ I'.indices then W (P a hm ha) (B a hm ha) else 0
  have hDold (a : A) (ha : a ∈ I.indices) : D a = U a := by simp [D, ha]
  have hDnew (a : A) (ha : a ∈ I'.indices) (hn : a ∉ I.indices) :
      D a = W (P a ha hn) (B a ha hn) := by simp [D, ha, hn]
  have hchoice (a b : A) (i : J) (ha : a ∈ I'.indices) (hna : a ∉ I.indices)
      (hb : b ∈ I.indices) (hba : b + e i = a) :
      W i b =ᵐ[volume.restrict (⊤ : Opens Phase)] D a := by
    rw [hDnew a ha hna]
    let j := P a ha hna
    let c := B a ha hna
    obtain ⟨hc, hca⟩ := hPB a ha hna
    change W i b =ᵐ[_] W j c
    by_cases hij : i = j
    · have hbc : b + e i = c + e i := by rw [hba, hij, hca]
      have he : b = c := add_right_cancel hbc
      rw [hij, he]
    · obtain ⟨d, _, hdb, hdc⟩ := common_predecessor hb hij (hba.trans hca.symm)
      apply (show HasWeakLineDeriv volume ⊤ (U d) (phaseDirection j) (U b) by
        simpa only [hdb] using hU d j (hdb.symm ▸ hb)).ae_eq_swap (hdir i b hb)
      · simpa only [hdc] using hU d i (hdc.symm ▸ hc)
      · exact hdir j c hc
  have hWeak : HasPhaseWeakDerivatives I' D :=
    enlarged_hasPhaseWeakDerivatives hU hW hdir hDold
      (fun a ha hn => ⟨P a ha hn, B a ha hn, (hPB a ha hn).1, (hPB a ha hn).2, hDnew a ha hn⟩)
      hchoice
  have hControlled (a : A) (ha : a ∈ I'.indices) :
      MemLp (fun z => w a z.2 * D a z) 2 volume ∧
        eLpNorm (fun z => w a z.2 * D a z) 2 volume ≤ ENNReal.ofReal R := by
    by_cases ha₀ : a ∈ I.indices
    · rw [hDold a ha₀]
      let k : PhaseDerivativeIndex I := ⟨a, ha₀⟩
      have hRep : (fun z => w a z.2 * U a z) =ᵐ[volume] ⇑(u.components k) :=
        ae_of_all volume (phaseWeight_mul_componentRepresentative w u.components k)
      refine ⟨(Lp.memLp (u.components k)).ae_eq hRep.symm, ?_⟩
      rw [eLpNorm_congr_ae hRep, ← Lp.enorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((PiLp.norm_apply_le _ k).trans huR)
    rw [hDnew a ha ha₀]
    obtain ⟨hb, hba⟩ := hPB a ha ha₀
    let b := B a ha ha₀
    have hle : b ≤ a := hba ▸ le_add_unit b (P a ha ha₀)
    exact weightedPhaseComponent_memLp_le_of_le hp (v (P a ha ha₀)) hb hle (hvR _)
      (locallyIntegrableOn_univ.mp (hv _ ⟨_, hb⟩).2.1).aestronglyMeasurable
  have hM : MemPhaseSobolev I' w u.representative :=
    ⟨D, hDold 0 I.zero_mem, hWeak, fun a ha => (hControlled a ha).1⟩
  obtain ⟨U', hU'⟩ := hM.exists_representative
  refine ⟨U', hU', ?_⟩
  have hR : 0 ≤ R := (norm_nonneg u).trans huR
  have hcoord (a : PhaseDerivativeIndex I') : ‖U'.components a‖ ≤ R := by
    have hRep := (mem_phaseSobolevGraph_iff w U'.components).mp U'.ofGraph.property
    have hCoe := hWeak.ae_eq hRep
      (by rw [hDold 0 I.zero_mem]; exact hU'.symm) a.val a.property
    have hPair : (fun z => w a.val z.2 * D a.val z) =ᵐ[volume]
        fun z => w a.val z.2 * phaseComponentRepresentative w U'.components a.val z :=
      hCoe.mono fun z hz => congrArg (w a.val z.2 * ·) hz
    have hE : (fun z => w a.val z.2 * D a.val z) =ᵐ[volume] ⇑(U'.components a) :=
      hPair.trans (ae_of_all _ (phaseWeight_mul_componentRepresentative w U'.components a))
    have ht := (hControlled a.val a.property).2
    rw [eLpNorm_congr_ae hE, ← Lp.enorm_def, ← ofReal_norm] at ht
    exact (ENNReal.ofReal_le_ofReal_iff hR).mp ht
  have hSquare : ‖U'‖ ^ 2 ≤ (Fintype.card (PhaseDerivativeIndex I') : ℝ) * R ^ 2 := by
    rw [U'.norm_sq]
    exact (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord a) 2).trans_eq
      (by simp)
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ Real.sqrt _ * R)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hSquare

end KineticTheory.Boltzmann.AMUXY.JFA
