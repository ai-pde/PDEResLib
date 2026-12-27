import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.ProductRule
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Multilinear
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Frobenius

/-!
# The Leibniz rule for weak derivatives

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` open
and `F` a real Banach space. For a multiplier `ψ ∈ C^k(Ω)` (real-valued; no bound on `ψ` beyond
`Ω`, no regularity across `∂Ω`) and `f` with weak differentials up to order `k` on `Ω`, this file
proves the Leibniz rule at all orders, in the basis-free form of
`Sobolev/Calculus/Leibniz/Multilinear.lean`:

`D^j (ψ • f) x (m) = Σ_{s ⊆ Fin j} D^{|s|} ψ x (m|_s) • D^{|sᶜ|} f x (m|_{sᶜ})`  (`j ≤ k`),

and deduces that multipliers with bounded derivatives act on `W^{k,p}(Ω; F)`.

## Main results

* `PDEResLib.HasWeakFTaylorSeriesUpTo.contDiffOn_smul`: **the Leibniz rule**: if `D` is a family
  of weak differentials of `f` up to order `k` on `Ω` and `ψ ∈ C^k(Ω)`, then
  `j ↦ (x ↦ leibniz j (D^• ψ x) (D • x))` is a family of weak differentials of `ψ • f`.
* `PDEResLib.HasWeakFTaylorSeriesUpTo.weakIteratedFDeriv_contDiffOn_smul` (and `_apply`),
  `PDEResLib.MemWkp.weakIteratedFDeriv_contDiffOn_smul`: the Leibniz formula for the chosen weak
  differentials, a.e. on `Ω`; `PDEResLib.HasWeakFDeriv.weakFDeriv_smul_of_contDiffOn`: the first
  order case `D (ψ • f) = ψ • Df + Dψ ⊗ f` for `ψ ∈ C¹(Ω)`.
* `PDEResLib.MemWkp.contDiffOn_smul`: `ψ • f ∈ W^{k,p}(Ω; F)` for `f ∈ W^{k,p}(Ω; F)` and
  `ψ ∈ C^k(Ω)` with `‖D^i ψ‖ ≤ M` on `Ω` for `i ≤ k` (any `p`).
* `PDEResLib.MemWkp.eLpNorm_weakIteratedFDeriv_contDiffOn_smul_le`: the Leibniz estimate
  `‖D^j (ψ • f)‖_{Lᵖ(Ω)} ≤ M Σ_{s ⊆ Fin j} ‖D^{|sᶜ|} f‖_{Lᵖ(Ω)}` (`1 ≤ p`).
* `PDEResLib.MemWkp.contDiff_smul_of_isBounded`,
  `PDEResLib.MemWkp.contDiff_smul_of_hasCompactSupport`: the bound on the derivatives is
  automatic for `ψ ∈ C^k(E)` and bounded `Ω`, resp. compactly supported `ψ`;
  `PDEResLib.exists_bound_iteratedFDeriv` combines bounds on finitely many derivatives.
* `PDEResLib.leibnizTermCLM`, `PDEResLib.leibniz_eq_sum`: the term of the Leibniz map indexed by
  `s ⊆ Fin j` as a continuous bilinear map, and the Leibniz map as their sum.
* `PDEResLib.contDiffOn_iteratedFDeriv_of_isOpen`: the iterated derivatives of a `C^k` function on
  an open set are `C^m` there for `m + i ≤ k`.

## Implementation notes

* The proof is an induction on the order with the bilinear product rule
  `HasWeakLineDeriv.bilin_of_contDiffOn` (`Sobolev/Calculus/Leibniz/ProductRule.lean`) applied to
  each term `(D^{|s|} ψ, D^{|sᶜ|} f) ↦ (m ↦ D^{|s|} ψ (m|_s) • D^{|sᶜ|} f (m|_{sᶜ}))`, a continuous
  bilinear map with finite-dimensional first factor, followed by the combinatorial recursion
  `leibniz_succ_apply_cons`. Only `ψ ∈ C^k(Ω)` is needed: the first-order rule holds for `C¹`
  multipliers.
* The term maps are built with `LinearMap.mkContinuous₂` and stated types, so that the normed
  instances of the spaces of multilinear maps are the canonical ones; `leibniz` is made locally
  irreducible, as unfolding it during unification is expensive.
-/

open MeasureTheory TopologicalSpace Filter Set
open scoped ContDiff ENNReal NNReal Finset

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ}

/-! ### The Leibniz family as a sum of bilinear terms -/

section Family

variable (E F) in
/-- The term of the Leibniz map indexed by `s ⊆ Fin j`, `(A, B) ↦ (m ↦ A (m|_s) • B (m|_{sᶜ}))`,
as a continuous bilinear map. -/
def leibnizTermCLM (s : Finset (Fin j)) :
    (E [×#s]→L[ℝ] ℝ) →L[ℝ] (E [×#sᶜ]→L[ℝ] F) →L[ℝ] E [×j]→L[ℝ] F :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun A B => (ContinuousMultilinearMap.curryFinFinset ℝ E F (s := s) rfl rfl).symm
      (A.smulRight B))
    (fun A A' B => by ext; simp [add_smul]) (fun c A B => by ext; simp [smul_smul])
    (fun A B B' => by ext; simp) (fun c A B => by ext; simp [smul_smul, mul_comm])) 1
    (fun A B => by
      rw [LinearMap.mk₂_apply, LinearIsometryEquiv.norm_map,
        ContinuousMultilinearMap.norm_smulRight, one_mul])

/-- Evaluation of `leibnizTermCLM`. -/
theorem leibnizTermCLM_apply_apply (s : Finset (Fin j)) (A : E [×#s]→L[ℝ] ℝ)
    (B : E [×#sᶜ]→L[ℝ] F) (m : Fin j → E) :
    leibnizTermCLM E F s A B m =
      A (fun i => m (s.orderEmbOfFin rfl i)) • B (fun i => m (sᶜ.orderEmbOfFin rfl i)) := by
  simp [leibnizTermCLM, ContinuousMultilinearMap.curryFinFinset_symm_apply,
    finSumEquivOfFinset_inl, finSumEquivOfFinset_inr]

/-- The Leibniz map as a sum of the bilinear terms `leibnizTermCLM`. -/
theorem leibniz_eq_sum (P : (i : ℕ) → E [×i]→L[ℝ] ℝ) (Q : (i : ℕ) → E [×i]→L[ℝ] F) :
    leibniz j P Q = ∑ s : Finset (Fin j), leibnizTermCLM E F s (P #s) (Q #sᶜ) :=
  rfl

variable [MeasurableSpace E] [OpensMeasurableSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  {Ω : Opens E}

/-- The Leibniz family is locally integrable if its factors are continuous, resp. locally
integrable. -/
private theorem locallyIntegrableOn_leibniz {P : (i : ℕ) → E → E [×i]→L[ℝ] ℝ}
    {Q : (i : ℕ) → E → E [×i]→L[ℝ] F} (hP : ∀ i ≤ j, ContinuousOn (P i) Ω)
    (hQ : ∀ i ≤ j, LocallyIntegrableOn (Q i) Ω μ) :
    LocallyIntegrableOn (fun x => leibniz j (fun i => P i x) (fun i => Q i x)) Ω μ := by
  simp only [leibniz_eq_sum]
  exact locallyIntegrableOn_finset_sum _ fun s _ =>
    locallyIntegrableOn_bilin_of_continuousOn (leibnizTermCLM E F s) Ω.isOpen
      (hP _ (card_finset_fin_le s)) (hQ _ (card_finset_fin_le sᶜ))

/-- The Leibniz family is a.e. strongly measurable on `Ω` if its factors are continuous, resp.
a.e. strongly measurable. -/
private theorem aestronglyMeasurable_leibniz {P : (i : ℕ) → E → E [×i]→L[ℝ] ℝ}
    {Q : (i : ℕ) → E → E [×i]→L[ℝ] F} (hP : ∀ i ≤ j, ContinuousOn (P i) Ω)
    (hQ : ∀ i ≤ j, AEStronglyMeasurable (Q i) (μ.restrict Ω)) :
    AEStronglyMeasurable (fun x => leibniz j (fun i => P i x) (fun i => Q i x))
      (μ.restrict Ω) := by
  simp only [leibniz_eq_sum]
  refine Finset.aestronglyMeasurable_fun_sum _ fun s _ => ?_
  exact (leibnizTermCLM E F s).aestronglyMeasurable_comp₂
    ((hP _ (card_finset_fin_le s)).aestronglyMeasurable Ω.isOpen.measurableSet)
      (hQ _ (card_finset_fin_le sᶜ))

end Family

/- The Leibniz map is only manipulated through `leibniz_apply`, `leibniz_eq_sum` and
`leibniz_succ_apply_cons`; unfolding it during unification is expensive. -/
attribute [local irreducible] leibniz

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [CompleteSpace F] {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ} {f : E → F}
  {D : (j : ℕ) → E → E [×j]→L[ℝ] F} {ψ : E → ℝ} {M : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- The iterated derivatives of a `C^k` function on an open set `s` are `C^m` on `s` for
`m + i ≤ k`. -/
theorem contDiffOn_iteratedFDeriv_of_isOpen {s : Set E} (hψ : ContDiffOn ℝ k ψ s)
    (hs : IsOpen s) {m i : ℕ} (h : m + i ≤ k) : ContDiffOn ℝ m (iteratedFDeriv ℝ i ψ) s :=
  fun x hx => ((hψ.contDiffAt (hs.mem_nhds hx)).iteratedFDeriv_right
    (by exact_mod_cast h)).contDiffWithinAt

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The terms of a family of weak differentials up to order `k ≥ 1` are locally integrable. -/
private theorem HasWeakFTaylorSeriesUpTo.locallyIntegrableOn_apply
    (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) (hk : 0 < k) {i : ℕ} (hi : i ≤ k) :
    LocallyIntegrableOn (D i) Ω μ := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [show D 0 = fun x => (continuousMultilinearCurryFin0 ℝ E F).symm (f x) from funext h.1]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm : F →L[ℝ] E [×0]→L[ℝ] F)
      |>.locallyIntegrableOn_comp (h.locallyIntegrableOn hk)
  · exact (h.of_le hi).locallyIntegrableOn_top hi0

/-! ### The Leibniz rule -/

variable [μ.IsAddHaarMeasure]

/-- **The Leibniz rule for weak derivatives**: if `D` is a family of weak differentials of `f` up
to order `k` on `Ω` and `ψ ∈ C^k(Ω)`, then `ψ • f` has the family of weak differentials
`D^j (ψ • f) x = leibniz j (D^• ψ x) (D • x)`, i.e.
`D^j (ψ • f) x (m) = Σ_{s ⊆ Fin j} D^{|s|} ψ x (m|_s) • D |sᶜ| x (m|_{sᶜ})`. -/
theorem HasWeakFTaylorSeriesUpTo.contDiffOn_smul (hψ : ContDiffOn ℝ k ψ Ω)
    (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) :
    HasWeakFTaylorSeriesUpTo μ Ω k (fun x => ψ x • f x)
      (fun j x => leibniz j (fun i => iteratedFDeriv ℝ i ψ x) (fun i => D i x)) := by
  refine ⟨fun x => ?_, fun j hj => ?_⟩
  · ext m
    rw [leibniz_zero_apply, h.1 x, iteratedFDeriv_zero_apply]
    simp
  have hk : 0 < k := by omega
  have hψc : ∀ i ≤ k, ContinuousOn (iteratedFDeriv ℝ i ψ) Ω := fun i hi =>
    (contDiffOn_iteratedFDeriv_of_isOpen hψ Ω.isOpen (m := 0) (by omega)).continuousOn
  refine ⟨ContinuousLinearMap.locallyIntegrableOn_comp (E := E →L[ℝ] E [×j]→L[ℝ] F)
    (H := E [×(j + 1)]→L[ℝ] F) (𝕜 := ℝ) (𝕜' := ℝ) (σ := RingHom.id ℝ)
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F
      ).toContinuousLinearEquiv.toContinuousLinearMap)
    (locallyIntegrableOn_leibniz (j := j + 1) (P := fun i => iteratedFDeriv ℝ i ψ) (Q := D)
      (fun i hi => hψc i (by omega)) (fun i hi => h.locallyIntegrableOn_apply hk (by omega))),
    fun v => ?_⟩
  have hterm : ∀ s : Finset (Fin j), HasWeakLineDeriv μ Ω
      (fun x => leibnizTermCLM E F s (iteratedFDeriv ℝ #s ψ x) (D #sᶜ x)) v
      (fun x => leibnizTermCLM E F s (iteratedFDeriv ℝ #s ψ x)
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (#sᶜ + 1) => E) F
            (D (#sᶜ + 1) x) v) +
        leibnizTermCLM E F s (fderiv ℝ (iteratedFDeriv ℝ #s ψ) x v) (D #sᶜ x)) := fun s =>
    ((h.2 _ (by have := card_finset_fin_le sᶜ; omega)).hasWeakLineDeriv v).bilin_of_contDiffOn
      (leibnizTermCLM E F s) (contDiffOn_iteratedFDeriv_of_isOpen hψ Ω.isOpen (m := 1)
        (by have := card_finset_fin_le s; omega))
  refine (hasWeakLineDeriv_finset_sum Finset.univ fun s _ => hterm s).congr_ae
    (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · simp only [leibniz_eq_sum]
  · ext m
    rw [continuousMultilinearCurryLeftEquiv_apply, leibniz_succ_apply_cons]
    simp only [_root_.sum_apply, add_apply,
      leibnizTermCLM_apply_apply, iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons,
      continuousMultilinearCurryLeftEquiv_apply]
    exact Finset.sum_congr rfl fun s _ => add_comm _ _

/-- **The Leibniz formula for the chosen weak differentials**: if `f` has weak differentials up to
order `k` on `Ω` and `ψ ∈ C^k(Ω)`, then for `j ≤ k`,
`D^j (ψ • f) = leibniz j (D^• ψ) (D^• f)` a.e. on `Ω`. -/
theorem HasWeakFTaylorSeriesUpTo.weakIteratedFDeriv_contDiffOn_smul (hψ : ContDiffOn ℝ k ψ Ω)
    (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) (hj : j ≤ k) :
    PDEResLib.weakIteratedFDeriv μ Ω j (fun x => ψ x • f x) =ᵐ[μ.restrict Ω] fun x =>
      leibniz j (fun i => iteratedFDeriv ℝ i ψ x)
        (fun i => PDEResLib.weakIteratedFDeriv μ Ω i f x) :=
  (h.weakIteratedFDeriv.contDiffOn_smul hψ).weakIteratedFDeriv_ae_eq hj

/-- **The Leibniz formula, applied**: if `f` has weak differentials up to order `k` on `Ω` and
`ψ ∈ C^k(Ω)`, then for `j ≤ k` and a.e. `x ∈ Ω`, for all `m : Fin j → E`,
`D^j (ψ • f) x (m) = Σ_{s ⊆ Fin j} D^{|s|} ψ x (m|_s) • D^{|sᶜ|} f x (m|_{sᶜ})`. -/
theorem HasWeakFTaylorSeriesUpTo.weakIteratedFDeriv_contDiffOn_smul_apply
    (hψ : ContDiffOn ℝ k ψ Ω) (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) (hj : j ≤ k) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ m : Fin j → E,
      PDEResLib.weakIteratedFDeriv μ Ω j (fun x => ψ x • f x) x m =
        ∑ s : Finset (Fin j), iteratedFDeriv ℝ #s ψ x (fun i => m (s.orderEmbOfFin rfl i)) •
          PDEResLib.weakIteratedFDeriv μ Ω #sᶜ f x (fun i => m (sᶜ.orderEmbOfFin rfl i)) := by
  filter_upwards [h.weakIteratedFDeriv_contDiffOn_smul hψ hj] with x hx m
  rw [hx, leibniz_apply]

/-- **The weak differential of a product** with `ψ ∈ C¹(Ω)`:
`D (ψ • f) = ψ • Df + Dψ ⊗ f` a.e. on `Ω`. -/
theorem HasWeakFDeriv.weakFDeriv_smul_of_contDiffOn {Df : E → E →L[ℝ] F}
    (hψ : ContDiffOn ℝ 1 ψ Ω) (h : HasWeakFDeriv μ Ω f Df) :
    weakFDeriv μ Ω (fun x => ψ x • f x) =ᵐ[μ.restrict Ω]
      fun x => ψ x • Df x + (fderiv ℝ ψ x).smulRight (f x) :=
  (h.smul_of_contDiffOn hψ).weakFDeriv_ae_eq

/-! ### Sobolev functions -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- The pointwise bound `‖D^j (ψ • f)‖ ≤ M Σ_{s ⊆ Fin j} ‖D^{|sᶜ|} f‖` on `Ω` for a family of weak
differentials, when `‖D^i ψ‖ ≤ M` on `Ω` for `i ≤ j`. -/
private theorem norm_leibniz_le_on (hM : ∀ i ≤ j, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M)
    {Q : (i : ℕ) → E → E [×i]→L[ℝ] F} {x : E} (hx : x ∈ Ω) :
    ‖leibniz j (fun i => iteratedFDeriv ℝ i ψ x) (fun i => Q i x)‖ ≤
      ‖M * ∑ s : Finset (Fin j), ‖Q #sᶜ x‖‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) x hx)
  rw [Real.norm_of_nonneg (mul_nonneg hM0 (Finset.sum_nonneg fun _ _ => norm_nonneg _))]
  exact norm_leibniz_le_of_le j _ fun i hi => hM i hi x hx

/-- **Smooth multipliers on `W^{k,p}`**: if `ψ ∈ C^k(Ω)` has bounded derivatives up to order `k`
on `Ω` (`‖D^i ψ‖ ≤ M`) and `f ∈ W^{k,p}(Ω; F)`, then `ψ • f ∈ W^{k,p}(Ω; F)`. -/
theorem MemWkp.contDiffOn_smul (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) (hf : MemWkp μ Ω p k f) :
    MemWkp μ Ω p k (fun x => ψ x • f x) := by
  obtain ⟨D, hD, hp⟩ := hf.exists_hasWeakFTaylorSeriesUpTo
  refine memWkp_iff.2 ⟨_, hD.contDiffOn_smul hψ, fun j hj => ?_⟩
  have hψc : ∀ i ≤ j, ContinuousOn (iteratedFDeriv ℝ i ψ) Ω := fun i hi =>
    (contDiffOn_iteratedFDeriv_of_isOpen hψ Ω.isOpen (m := 0) (by omega)).continuousOn
  refine MemLp.mono (((memLp_finsetSum Finset.univ fun s _ =>
      (hp _ ((card_finset_fin_le sᶜ).trans hj)).norm).const_mul M))
    (aestronglyMeasurable_leibniz (P := fun i => iteratedFDeriv ℝ i ψ) (Q := D) hψc
      fun i hi => (hp i (hi.trans hj)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx =>
      norm_leibniz_le_on (fun i hi => hM i (hi.trans hj)) hx)

/-- **The Leibniz formula for Sobolev functions**: for `f ∈ W^{k,p}(Ω; F)`, `ψ ∈ C^k(Ω)` and
`j ≤ k`, `D^j (ψ • f) = leibniz j (D^• ψ) (D^• f)` a.e. on `Ω`. -/
theorem MemWkp.weakIteratedFDeriv_contDiffOn_smul (hψ : ContDiffOn ℝ k ψ Ω)
    (hf : MemWkp μ Ω p k f) (hj : j ≤ k) :
    weakIteratedFDeriv μ Ω j (fun x => ψ x • f x) =ᵐ[μ.restrict Ω] fun x =>
      leibniz j (fun i => iteratedFDeriv ℝ i ψ x) (fun i => weakIteratedFDeriv μ Ω i f x) :=
  hf.hasWeakFTaylorSeriesUpTo.weakIteratedFDeriv_contDiffOn_smul hψ hj

/-- **The Leibniz estimate**: for `f ∈ W^{k,p}(Ω; F)`, `1 ≤ p`, `ψ ∈ C^k(Ω)` with `‖D^i ψ‖ ≤ M` on
`Ω` (`i ≤ k`) and `j ≤ k`,
`‖D^j (ψ • f)‖_{Lᵖ(Ω)} ≤ M Σ_{s ⊆ Fin j} ‖D^{|sᶜ|} f‖_{Lᵖ(Ω)}` (`2^j` terms). -/
theorem MemWkp.eLpNorm_weakIteratedFDeriv_contDiffOn_smul_le (hp : 1 ≤ p)
    (hψ : ContDiffOn ℝ k ψ Ω) (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M)
    (hf : MemWkp μ Ω p k f) (hj : j ≤ k) :
    eLpNorm (weakIteratedFDeriv μ Ω j (fun x => ψ x • f x)) p (μ.restrict Ω) ≤
      ENNReal.ofReal M * ∑ s : Finset (Fin j),
        eLpNorm (weakIteratedFDeriv μ Ω #sᶜ f) p (μ.restrict Ω) := by
  have he := hf.weakIteratedFDeriv_contDiffOn_smul hψ hj
  have hm := ((hf.contDiffOn_smul hψ hM).memLp_weakIteratedFDeriv hj).aestronglyMeasurable.congr he
  rw [eLpNorm_congr_ae he]
  refine (eLpNorm_mono_ae hm (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx =>
    norm_leibniz_le_on (fun i hi => hM i (hi.trans hj)) (Q := fun i => weakIteratedFDeriv μ Ω i f)
      hx)).trans ?_
  have hsm (s : Finset (Fin j)) :=
    (hf.memLp_weakIteratedFDeriv ((card_finset_fin_le sᶜ).trans hj)).aestronglyMeasurable
  calc eLpNorm (fun x => M * ∑ s : Finset (Fin j), ‖weakIteratedFDeriv μ Ω #sᶜ f x‖) p
        (μ.restrict Ω)
      = ‖M‖ₑ * eLpNorm (∑ s : Finset (Fin j), fun x => ‖weakIteratedFDeriv μ Ω #sᶜ f x‖) p
          (μ.restrict Ω) := by
        rw [← eLpNorm_const_smul]
        congr 1
        ext x
        simp
    _ ≤ ‖M‖ₑ * ∑ s : Finset (Fin j), eLpNorm (fun x => ‖weakIteratedFDeriv μ Ω #sᶜ f x‖) p
          (μ.restrict Ω) := by
        gcongr
        exact eLpNorm_sum_le hp
    _ = _ := by
        simp only [eLpNorm_norm _ (hsm _)]
        rcases le_or_gt 0 M with hM0 | hM0
        · rw [Real.enorm_of_nonneg hM0]
        · have hΩ : (Ω : Set E) = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
            absurd ((norm_nonneg _).trans (hM 0 (Nat.zero_le _) x hx)) (not_le.2 hM0)
          simp [hΩ]

/-! ### Multipliers with bounded derivatives -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F]
  [μ.IsAddHaarMeasure] in
/-- Bounds on a set `S` for each of the iterated derivatives `D^i ψ`, `i ≤ k`, give one common
bound. -/
theorem exists_bound_iteratedFDeriv {S : Set E}
    (h : ∀ i ≤ k, ∃ C, ∀ x ∈ S, ‖iteratedFDeriv ℝ i ψ x‖ ≤ C) :
    ∃ M, ∀ i ≤ k, ∀ x ∈ S, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M := by
  induction k with
  | zero =>
    obtain ⟨C, hC⟩ := h 0 le_rfl
    exact ⟨C, fun i hi x hx => by obtain rfl : i = 0 := (by omega); exact hC x hx⟩
  | succ k ih =>
    obtain ⟨M, hM⟩ := ih fun i hi => h i (by omega)
    obtain ⟨C, hC⟩ := h (k + 1) le_rfl
    refine ⟨max M C, fun i hi x hx => ?_⟩
    rcases Nat.lt_or_ge i (k + 1) with hik | hik
    · exact (hM i (by omega) x hx).trans (le_max_left _ _)
    · obtain rfl : i = k + 1 := by omega
      exact (hC x hx).trans (le_max_right _ _)

/-- **Smooth multipliers on bounded domains**: for `Ω` bounded, `ψ ∈ C^k(E)` and
`f ∈ W^{k,p}(Ω; F)`, `ψ • f ∈ W^{k,p}(Ω; F)`. -/
theorem MemWkp.contDiff_smul_of_isBounded (hΩ : Bornology.IsBounded (Ω : Set E))
    (hψ : ContDiff ℝ k ψ) (hf : MemWkp μ Ω p k f) : MemWkp μ Ω p k (fun x => ψ x • f x) := by
  obtain ⟨M, hM⟩ := exists_bound_iteratedFDeriv (ψ := ψ) (k := k) (S := closure Ω) fun i hi =>
    hΩ.isCompact_closure.exists_bound_of_continuousOn
      (hψ.continuous_iteratedFDeriv (by exact_mod_cast hi)).continuousOn
  exact hf.contDiffOn_smul hψ.contDiffOn fun i hi x hx => hM i hi x (subset_closure hx)

/-- **Compactly supported multipliers**: for `ψ ∈ C^k(E)` with compact support and
`f ∈ W^{k,p}(Ω; F)`, `ψ • f ∈ W^{k,p}(Ω; F)`. -/
theorem MemWkp.contDiff_smul_of_hasCompactSupport (hψ : ContDiff ℝ k ψ)
    (hψc : HasCompactSupport ψ) (hf : MemWkp μ Ω p k f) :
    MemWkp μ Ω p k (fun x => ψ x • f x) := by
  obtain ⟨M, hM⟩ := exists_bound_iteratedFDeriv (ψ := ψ) (k := k) (S := Set.univ) fun i hi => by
    obtain ⟨C, hC⟩ := (hψ.continuous_iteratedFDeriv (by exact_mod_cast hi))
      |>.bounded_above_of_compact_support (hψc.iteratedFDeriv i)
    exact ⟨C, fun x _ => hC x⟩
  exact hf.contDiffOn_smul hψ.contDiffOn fun i hi x _ => hM i hi x (Set.mem_univ x)

end PDEResLib
