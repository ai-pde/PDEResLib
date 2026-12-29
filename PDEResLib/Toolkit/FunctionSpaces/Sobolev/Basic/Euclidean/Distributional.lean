import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.PartialDeriv
import PDEResLib.Toolkit.Calculus.Differentiation.IteratedFDerivSymmetry

/-!
# The distributional characterization of `W^{k,p}(Ω)` on `ℝⁿ`

`Sobolev/Basic/Euclidean/PartialDeriv.lean` proves Evans' identities
`∫_Ω ∂^α φ • u = (-1)^{|α|} ∫_Ω φ • ∂^α u` (`|α| ≤ k`, `φ` a test function) for `u ∈ W^{k,p}(Ω)`.
This file proves the converse: functions `g α ∈ Lᵖ(Ω)` satisfying these identities for all test
functions and all `|α| ≤ k` (with `g 0 = u`) make `u` an element of `W^{k,p}(Ω)` with weak partial
derivatives `∂^α u = g α`.

## Main results

* `PDEResLib.iteratedFDeriv_apply_single_eq_of_multiIndexOf_eq`: the iterated partial derivative
  `D^j φ x (e_{s 0}, …)` of a `C^∞` function only depends on the multi-index of `s`, by the
  symmetry of iterated derivatives `PDEResLib.iteratedFDeriv_comp_perm_of_contDiff`
  (`Toolkit/Calculus/Differentiation/IteratedFDerivSymmetry.lean`).
* `PDEResLib.hasWeakLineDeriv_of_forall_setIntegral_eq`: Evans' identities for `α` and
  `α + eᵢ` give `∂ᵢ (g α) = g (α + eᵢ)` weakly.
* **The converse of Evans' characterization**: `PDEResLib.memWkp_of_forall_setIntegral_eq`
  (locally integrable `g α`, any measure) and `PDEResLib.memWkp_of_forall_setIntegral_eq_of_one_le`
  (`1 ≤ p`, locally finite `μ`), both with `∂^α u = g α` a.e. on `Ω`; and the characterization
  `PDEResLib.memWkp_iff_forall_setIntegral_eq`.

## Implementation notes

* The converse reduces to the textbook characterization `memWkp_iff_exists_multiIndex`: testing
  Evans' identity for `α` against `∂ᵢ φ` and using `∂^α ∂ᵢ φ = ∂^{α + eᵢ} φ` gives
  `∂ᵢ (g α) = g (α + eᵢ)` weakly.
-/

open MeasureTheory TopologicalSpace Filter Distributions Finset
open scoped ENNReal ContDiff LineDeriv

noncomputable section

namespace PDEResLib

/-! ### Iterated derivatives of test functions on `ℝⁿ` -/

section Euclidean

variable {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Appending a direction `i` at the end adds `eᵢ` to the multi-index. -/
theorem multiIndexOf_snoc {j : ℕ} (s : Fin j → Fin n) (i : Fin n) :
    multiIndexOf (Fin.snoc s i : Fin (j + 1) → Fin n) = multiIndexOf s + Pi.single i 1 := by
  funext i'
  simp only [multiIndexOf, card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp_all

/-- The iterated partial derivative `D^j φ x (e_{s 0}, …, e_{s (j-1)})` of a `C^∞` function only
depends on the multi-index of `s` (and `j = |α|` may be given up to equality). -/
theorem iteratedFDeriv_apply_single_eq_of_multiIndexOf_eq {φ : EuclideanSpace ℝ (Fin n) → G}
    (hφ : ContDiff ℝ ∞ φ) {j₁ j₂ : ℕ} (hj : j₁ = j₂) {s₁ : Fin j₁ → Fin n} {s₂ : Fin j₂ → Fin n}
    (hs : multiIndexOf s₁ = multiIndexOf s₂) (x : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ j₁ φ x (fun m ↦ EuclideanSpace.single (s₁ m) 1) =
      iteratedFDeriv ℝ j₂ φ x (fun m ↦ EuclideanSpace.single (s₂ m) 1) := by
  subst hj
  obtain ⟨σ, rfl⟩ := exists_perm_of_multiIndexOf_eq hs
  exact (iteratedFDeriv_comp_perm_of_contDiff (hφ.contDiffAt.of_le (mod_cast le_top)) _ σ).symm

/-- `D^j (∂_v φ) x t = D^{j+1} φ x (t, v)` for a test function `φ`. -/
theorem iteratedFDeriv_testFunction_lineDerivOp_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) (v : E) {j : ℕ} (t : Fin j → E) (x : E) :
    iteratedFDeriv ℝ j (∂_{v} φ : 𝓓(Ω, ℝ)) x t =
      iteratedFDeriv ℝ (j + 1) φ x (Fin.snoc t v) := by
  have e : ((∂_{v} φ : 𝓓(Ω, ℝ)) : E → ℝ) =
      (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ (φ : E → ℝ) :=
    funext fun y ↦ testFunction_lineDerivOp_apply φ v y
  rw [e, (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left
    (φ.contDiff.fderiv_right (m := ∞) le_rfl).contDiffAt (by exact_mod_cast le_top),
    iteratedFDeriv_succ_apply_right]
  simp

/-- `∂^α (∂ᵢ φ) = ∂^{α + eᵢ} φ` for a test function `φ` on `ℝⁿ`. -/
theorem iteratedFDeriv_testFunction_lineDerivOp_single {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω, ℝ)) (α : Fin n → ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ (∑ m, α m) (∂_{EuclideanSpace.single i (1 : ℝ)} φ : 𝓓(Ω, ℝ)) x
        (fun m ↦ EuclideanSpace.single (multiIndexTuple α m) 1) =
      iteratedFDeriv ℝ (∑ m, (α + Pi.single i 1 : Fin n → ℕ) m) φ x
        (fun m ↦ EuclideanSpace.single (multiIndexTuple (α + Pi.single i 1 : Fin n → ℕ) m) 1) := by
  rw [iteratedFDeriv_testFunction_lineDerivOp_apply]
  have e : (Fin.snoc (fun m ↦ EuclideanSpace.single (multiIndexTuple α m) (1 : ℝ))
      (EuclideanSpace.single i 1) : Fin (∑ m, α m + 1) → EuclideanSpace ℝ (Fin n)) =
      fun m ↦ EuclideanSpace.single ((Fin.snoc (multiIndexTuple α) i :
        Fin (∑ m, α m + 1) → Fin n) m) 1 :=
    (Fin.comp_snoc (fun i ↦ EuclideanSpace.single i (1 : ℝ)) (multiIndexTuple α) i).symm
  rw [e]
  exact iteratedFDeriv_apply_single_eq_of_multiIndexOf_eq φ.contDiff
    (by simp [sum_add_distrib]) (by rw [multiIndexOf_snoc, multiIndexOf_multiIndexTuple,
      multiIndexOf_multiIndexTuple]) x

/-! ### The converse of Evans' characterization -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k : ℕ}
  {μ : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
  {u : EuclideanSpace ℝ (Fin n) → F}

omit [CompleteSpace F] in
/-- **From Evans' identities to weak partial derivatives**: if `g α` and `g (α + eᵢ)` are
locally integrable on `Ω` and satisfy `∫_Ω ∂^β φ • u = (-1)^{|β|} ∫_Ω φ • g β` for `β = α` and
`β = α + eᵢ` and every test function `φ`, then `∂ᵢ (g α) = g (α + eᵢ)` weakly on `Ω`. -/
theorem hasWeakLineDeriv_of_forall_setIntegral_eq {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → F}
    {α : Fin n → ℕ} {i : Fin n} (hα : LocallyIntegrableOn (g α) Ω μ)
    (hαi : LocallyIntegrableOn (g (α + Pi.single i 1)) Ω μ)
    (hg : ∀ β ∈ ({α, α + Pi.single i 1} : Set (Fin n → ℕ)), ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in Ω, iteratedFDeriv ℝ (∑ m, β m) φ x
          (fun m ↦ EuclideanSpace.single (multiIndexTuple β m) 1) • u x ∂μ =
        (-1 : ℝ) ^ (∑ m, β m) • ∫ x in Ω, φ x • g β x ∂μ) :
    HasWeakLineDeriv μ Ω (g α) (EuclideanSpace.single i 1) (g (α + Pi.single i 1)) := by
  refine ⟨hα, hαi, fun φ ↦ ?_⟩
  set a := ∑ m, α m
  have hA := hg α (by simp) (∂_{EuclideanSpace.single i (1 : ℝ)} φ)
  have hB := hg (α + Pi.single i 1) (by simp) φ
  have hsum : ∑ m, (α + Pi.single i 1 : Fin n → ℕ) m = a + 1 := by simp [a, sum_add_distrib]
  have hpow : (-1 : ℝ) ^ (∑ m, (α + Pi.single i 1 : Fin n → ℕ) m) = -(-1) ^ a := by
    rw [hsum, pow_succ, mul_neg_one]
  rw [hpow] at hB
  simp only [iteratedFDeriv_testFunction_lineDerivOp_single, hB,
    testFunction_lineDerivOp_apply] at hA
  -- `hA : -(-1)^a • ∫ φ • g (α + eᵢ) = (-1)^a • ∫ ∂ᵢφ • g α`
  have h1 : ((-1 : ℝ) ^ a) * (-1) ^ a = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  calc ∫ x in Ω, fderiv ℝ φ x (EuclideanSpace.single i 1) • g α x ∂μ
      = ((-1 : ℝ) ^ a * (-1) ^ a) • ∫ x in Ω, fderiv ℝ φ x (EuclideanSpace.single i 1) • g α x ∂μ
        := by rw [h1, one_smul]
    _ = -∫ x in Ω, φ x • g (α + Pi.single i 1) x ∂μ := by
        rw [mul_smul, ← hA, neg_smul, smul_neg, smul_smul, h1, one_smul]

/-- **The converse of Evans' characterization of `W^{k,p}(Ω)`** (`n ≥ 1`): let `g α`
(`α : Fin n → ℕ`, `|α| ≤ k`) be locally integrable on `Ω` and in `Lᵖ(Ω)`, with `g 0 = u`, such that
`∫_Ω ∂^α φ • u = (-1)^{|α|} ∫_Ω φ • g α` for every test function `φ` and `|α| ≤ k`. Then
`u ∈ W^{k,p}(Ω)` and `∂^α u = g α` a.e. on `Ω` for `|α| ≤ k`. Any measure `μ`. -/
theorem memWkp_of_forall_setIntegral_eq [NeZero n]
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → F} (hg₀ : g 0 = u)
    (hloc : ∀ α : Fin n → ℕ, ∑ i, α i ≤ k → LocallyIntegrableOn (g α) Ω μ)
    (hgp : ∀ α : Fin n → ℕ, ∑ i, α i ≤ k → MemLp (g α) p (μ.restrict Ω))
    (hg : ∀ α : Fin n → ℕ, ∑ i, α i ≤ k → ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in Ω, iteratedFDeriv ℝ (∑ i, α i) φ x
          (fun m ↦ EuclideanSpace.single (multiIndexTuple α m) 1) • u x ∂μ =
        (-1 : ℝ) ^ (∑ i, α i) • ∫ x in Ω, φ x • g α x ∂μ) :
    MemWkp μ Ω p k u ∧
      ∀ α : Fin n → ℕ, ∑ i, α i ≤ k → weakPartialDeriv μ Ω α u =ᵐ[μ.restrict Ω] g α := by
  have hline : ∀ α : Fin n → ℕ, ∑ i, α i < k → ∀ i, HasWeakLineDeriv μ Ω (g α)
      (EuclideanSpace.single i 1) (g (α + Pi.single i 1)) := by
    intro α hα i
    have hαi : ∑ m, (α + Pi.single i 1 : Fin n → ℕ) m ≤ k := by
      simp only [Pi.add_apply, sum_add_distrib, Finset.sum_pi_single', mem_univ, ite_true]
      omega
    refine hasWeakLineDeriv_of_forall_setIntegral_eq (u := u) (hloc α hα.le) (hloc _ hαi) ?_
    rintro β (rfl | rfl)
    exacts [hg _ hα.le, hg _ hαi]
  have h : MemWkp μ Ω p k u := memWkp_iff_exists_multiIndex.2 ⟨g, hg₀, hline, hgp⟩
  refine ⟨h, fun α hα ↦ ?_⟩
  have key := h.hasWeakFTaylorSeriesUpTo.ae_eq_apply_single_of_partials
    (g := fun j s ↦ g (multiIndexOf s)) (fun s ↦ by simpa using hg₀)
    (fun j hj i s ↦ by
      rw [multiIndexOf_cons]
      exact hline _ (by rwa [sum_multiIndexOf]) i) hα (multiIndexTuple α)
  simp only [multiIndexOf_multiIndexTuple] at key
  exact key.symm

/-- **The converse of Evans' characterization**, `1 ≤ p`, locally finite `μ`: functions
`g α ∈ Lᵖ(Ω)` (`|α| ≤ k`, `g 0 = u`) with `∫_Ω ∂^α φ • u = (-1)^{|α|} ∫_Ω φ • g α` for every test
function `φ` give `u ∈ W^{k,p}(Ω)` with `∂^α u = g α` a.e. on `Ω`. -/
theorem memWkp_of_forall_setIntegral_eq_of_one_le [NeZero n] [IsLocallyFiniteMeasure μ]
    (hp : 1 ≤ p) {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → F} (hg₀ : g 0 = u)
    (hgp : ∀ α : Fin n → ℕ, ∑ i, α i ≤ k → MemLp (g α) p (μ.restrict Ω))
    (hg : ∀ α : Fin n → ℕ, ∑ i, α i ≤ k → ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in Ω, iteratedFDeriv ℝ (∑ i, α i) φ x
          (fun m ↦ EuclideanSpace.single (multiIndexTuple α m) 1) • u x ∂μ =
        (-1 : ℝ) ^ (∑ i, α i) • ∫ x in Ω, φ x • g α x ∂μ) :
    MemWkp μ Ω p k u ∧
      ∀ α : Fin n → ℕ, ∑ i, α i ≤ k → weakPartialDeriv μ Ω α u =ᵐ[μ.restrict Ω] g α :=
  memWkp_of_forall_setIntegral_eq hg₀
    (fun α hα ↦ locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hgp α hα).locallyIntegrable hp)) hgp hg

/-- **Evans' characterization of `W^{k,p}(Ω)`** (`n ≥ 1`, `1 ≤ p`, locally finite `μ`):
`u ∈ W^{k,p}(Ω)` iff there are `g α ∈ Lᵖ(Ω)` (`|α| ≤ k`) with `g 0 = u` and
`∫_Ω ∂^α φ • u = (-1)^{|α|} ∫_Ω φ • g α` for every test function `φ` and `|α| ≤ k`; then
`g α = ∂^α u` a.e. on `Ω`. -/
theorem memWkp_iff_forall_setIntegral_eq [NeZero n] [IsLocallyFiniteMeasure μ] (hp : 1 ≤ p) :
    MemWkp μ Ω p k u ↔ ∃ g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → F, g 0 = u ∧
      (∀ α : Fin n → ℕ, ∑ i, α i ≤ k → MemLp (g α) p (μ.restrict Ω)) ∧
      ∀ α : Fin n → ℕ, ∑ i, α i ≤ k → ∀ φ : 𝓓(Ω, ℝ),
        ∫ x in Ω, iteratedFDeriv ℝ (∑ i, α i) φ x
            (fun m ↦ EuclideanSpace.single (multiIndexTuple α m) 1) • u x ∂μ =
          (-1 : ℝ) ^ (∑ i, α i) • ∫ x in Ω, φ x • g α x ∂μ :=
  ⟨fun h ↦ ⟨fun α ↦ weakPartialDeriv μ Ω α u, weakPartialDeriv_zero,
    fun _ hα ↦ h.memLp_weakPartialDeriv hα,
    fun _ hα φ ↦ h.setIntegral_iteratedFDeriv_smul_eq_weakPartialDeriv hα φ⟩,
    fun ⟨_, hg₀, hgp, hg⟩ ↦ (memWkp_of_forall_setIntegral_eq_of_one_le hp hg₀ hgp hg).1⟩

end Euclidean

end PDEResLib
