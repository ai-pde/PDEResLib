import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Diffeo

/-!
# Sobolev spaces `W^{k,p}` under `C^k` changes of variables

Let `E`, `E'` be finite-dimensional real normed spaces with additive Haar measures `μ`, `μ'`, let
`U ⊆ E`, `V ⊆ E'` be open, and let `Φ : E → E'` be of class `C^k` on `U` with `Φ(U) ⊆ V`. This file
proves the **weak Faà di Bruno formula**: if `u` has weak differentials `D j` up to order `k` on `V`
and `Φ` does not concentrate mass (`(μ.restrict K).map Φ ≤ C_K • μ'` for compact `K ⊆ U`), then
`u ∘ Φ` has weak differentials up to order `k` on `U`, given by Mathlib's Taylor composition
`FormalMultilinearSeries.taylorComp` of the series `(D j (Φ x))_j` and `(D^j Φ(x))_j`. Under a
global domination `(μ.restrict U).map Φ ≤ C • μ'` and bounds `‖D^m Φ‖ ≤ M` on `U` (`1 ≤ m ≤ k`) this
gives `u ∘ Φ ∈ W^{k,p}(U)` for `u ∈ W^{k,p}(V)`, with explicit bounds. For `E' = E` the domination
follows from a lower Jacobian bound, e.g. from a bound on the derivative of the inverse map.

## Main definitions

* `PDEResLib.compTaylorFamily D Φ j x`: the `j`-th term `Σ_c D_{|c|}(Φ x) (D^{c₁}Φ(x), ...)` of the
  Taylor composition of `(D i (Φ x))_i` with `(D^i Φ(x))_i` (sum over ordered partitions `c` of
  `{0, ..., j - 1}`), the candidate for `D^j (u ∘ Φ)`.

## Main results

* `PDEResLib.taylorComp_zero`, `PDEResLib.taylorComp_sub`, `PDEResLib.norm_taylorComp_le`: the
  order-`0` term, linearity in the outer series, and
  `‖(q.taylorComp p) n‖ ≤ max M 1 ^ n Σ_c ‖q |c|‖` when `‖p m‖ ≤ M` for `1 ≤ m ≤ n`.
* `PDEResLib.HasWeakFTaylorSeriesUpTo.comp_contDiffOn`: the weak Faà di Bruno formula (only local
  hypotheses); `PDEResLib.locallyIntegrableOn_compTaylorFamily`, `PDEResLib.memLp_compTaylorFamily`,
  `PDEResLib.eLpNorm_compTaylorFamily_le`: integrability and `Lᵖ` bounds of the family;
  `PDEResLib.HasWeakFTaylorSeriesUpTo.comp_of_det_ne_zero` for local diffeomorphisms of `E`.
* `PDEResLib.MemWkp.comp_contDiffOn`: `u ∘ Φ ∈ W^{k,p}(U)` for `u ∈ W^{k,p}(V)`;
  `PDEResLib.MemWkp.weakIteratedFDeriv_comp_ae_eq`: `D^j (u ∘ Φ) = compTaylorFamily (D^· u) Φ j`
  a.e. on `U`; `PDEResLib.MemWkp.eLpNorm_weakIteratedFDeriv_comp_le`:
  `‖D^j (u ∘ Φ)‖_{Lᵖ(U)} ≤ max M 1 ^ j C^{1/p} Σ_c ‖D^{|c|} u‖_{Lᵖ(V)}` for `1 ≤ p`.
* `PDEResLib.MemWkp.comp_contDiff_of_isBounded`: for `Φ ∈ C^k(E)` and bounded `U` the derivative
  bounds are automatic (`PDEResLib.exists_bound_iteratedFDeriv_of_isBounded`).
* Diffeomorphisms of open subsets of `E`: `PDEResLib.MemWkp.comp_of_le_abs_det` (Jacobian bounded
  below) and `PDEResLib.MemWkp.comp_of_leftInvOn` (`Φ` with a left inverse `Ψ` on `V` with
  `‖DΨ‖ ≤ M'`, the classical bi-bounded `C^k` diffeomorphism).

## Implementation notes

The proof mollifies `u` (`uₙ = ρₙ ⋆ u`, smooth near `Φ(K)` with `D^i uₙ = ρₙ ⋆ D i` there), applies
the classical Faà di Bruno formula `iteratedFDeriv_comp` to `uₙ ∘ Φ`, and passes to the limit with
the closure criterion `PDEResLib.hasWeakFDeriv_of_tendsto_lintegral`: the Taylor composition is
linear in the outer series and bounded by the derivatives of `Φ` on `K`. No Leibniz rule for weak
derivatives is needed, and the value space stays `F` at every order.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set Topology
open scoped ENNReal NNReal ContDiff Convolution

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Taylor composition of formal multilinear series -/

section TaylorComp

/-- The order-`0` term of a Taylor composition is the order-`0` term of the outer series. -/
theorem taylorComp_zero (q : FormalMultilinearSeries ℝ E' F) (p : FormalMultilinearSeries ℝ E E') :
    q.taylorComp p 0 = (continuousMultilinearCurryFin0 ℝ E F).symm (q 0 0) := by
  ext m
  simp only [FormalMultilinearSeries.taylorComp,
    FormalMultilinearSeries.compAlongOrderedFinpartition, Finset.univ_unique,
    Finset.sum_singleton, OrderedFinpartition.compAlongOrderFinpartition_apply,
    continuousMultilinearCurryFin0_symm_apply]
  change q 0 _ = q 0 _
  congr 1
  exact Subsingleton.elim _ _

/-- The Taylor composition is linear in the outer series. -/
theorem taylorComp_sub (q q' : FormalMultilinearSeries ℝ E' F)
    (p : FormalMultilinearSeries ℝ E E') (n : ℕ) :
    q.taylorComp p n - q'.taylorComp p n = (q - q').taylorComp p n := by
  simp only [FormalMultilinearSeries.taylorComp, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ext v
  simp [FormalMultilinearSeries.compAlongOrderedFinpartition]

/-- **Bound for the Taylor composition**: if `‖p m‖ ≤ M` for `1 ≤ m ≤ n`, then
`‖(q.taylorComp p) n‖ ≤ max M 1 ^ n Σ_c ‖q |c|‖`, the sum over ordered partitions `c` of `n`. -/
theorem norm_taylorComp_le (q : FormalMultilinearSeries ℝ E' F)
    (p : FormalMultilinearSeries ℝ E E') (n : ℕ) {M : ℝ}
    (hp : ∀ m, 1 ≤ m → m ≤ n → ‖p m‖ ≤ M) :
    ‖q.taylorComp p n‖ ≤ max M 1 ^ n * ∑ c : OrderedFinpartition n, ‖q c.length‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
  rw [mul_comm]
  gcongr
  calc ∏ i, ‖p (c.partSize i)‖ ≤ ∏ _i : Fin c.length, max M 1 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
          (hp _ (c.partSize_pos i) (c.partSize_le i)).trans (le_max_left _ _)
    _ = max M 1 ^ c.length := by simp
    _ ≤ max M 1 ^ n := pow_le_pow_right₀ (le_max_right _ _) c.length_le

end TaylorComp

/-! ### The candidate family -/

section Family

variable {D : (j : ℕ) → E' → E' [×j]→L[ℝ] F} {Φ : E → E'}

variable (D Φ) in
/-- The **Taylor composition family** of `D` and `Φ`: `compTaylorFamily D Φ j x` is the `j`-th term
of the Taylor composition of `(D i (Φ x))_i` with the Taylor series `(D^i Φ(x))_i` of `Φ`, that is
`Σ_c D_{|c|}(Φ x) (D^{c₁}Φ(x), ..., D^{c_{|c|}}Φ(x))` over ordered partitions `c` of
`{0, ..., j - 1}`. By the Faà di Bruno formula, it is the `j`-th (weak) differential of `u ∘ Φ`
when `D` is the family of (weak) differentials of `u`. -/
def compTaylorFamily (j : ℕ) (x : E) : E [×j]→L[ℝ] F :=
  FormalMultilinearSeries.taylorComp (fun i ↦ D i (Φ x)) (ftaylorSeries ℝ Φ x) j

/-- The Taylor composition family as an explicit sum over ordered partitions. -/
theorem compTaylorFamily_eq_sum (j : ℕ) (x : E) :
    compTaylorFamily D Φ j x = ∑ c : OrderedFinpartition j,
      c.compAlongOrderedFinpartitionL ℝ E E' F (D c.length (Φ x))
        (fun i ↦ iteratedFDeriv ℝ (c.partSize i) Φ x) :=
  rfl

/-- The order-`0` term of the Taylor composition family. -/
theorem compTaylorFamily_zero (x : E) :
    compTaylorFamily D Φ 0 x = (continuousMultilinearCurryFin0 ℝ E F).symm (D 0 (Φ x) 0) :=
  taylorComp_zero _ _

/-- Pointwise bound: if `‖D^m Φ(x)‖ ≤ M` for `1 ≤ m ≤ j`, then
`‖compTaylorFamily D Φ j x‖ ≤ max M 1 ^ j Σ_c ‖D |c| (Φ x)‖`. -/
theorem norm_compTaylorFamily_le {j : ℕ} {x : E} {M : ℝ}
    (hM : ∀ m, 1 ≤ m → m ≤ j → ‖iteratedFDeriv ℝ m Φ x‖ ≤ M) :
    ‖compTaylorFamily D Φ j x‖ ≤ max M 1 ^ j * ∑ c : OrderedFinpartition j, ‖D c.length (Φ x)‖ :=
  norm_taylorComp_le _ _ j hM

variable [MeasurableSpace E] {ν : Measure E}

/-- Measurability of the Taylor composition family on a measurable set `s` on which the
`D i ∘ Φ` (`i ≤ j`) are a.e. strongly measurable and the `D^m Φ` (`1 ≤ m ≤ j`) are continuous. -/
theorem aestronglyMeasurable_compTaylorFamily [OpensMeasurableSpace E] [FiniteDimensional ℝ E]
    {s : Set E}
    (hs : MeasurableSet s) {j : ℕ}
    (hD : ∀ i ≤ j, AEStronglyMeasurable (fun x ↦ D i (Φ x)) (ν.restrict s))
    (hΦ : ∀ m, 1 ≤ m → m ≤ j → ContinuousOn (iteratedFDeriv ℝ m Φ) s) :
    AEStronglyMeasurable (compTaylorFamily D Φ j) (ν.restrict s) := by
  have e : compTaylorFamily D Φ j = fun x ↦ ∑ c : OrderedFinpartition j,
      c.compAlongOrderedFinpartitionL ℝ E E' F (D c.length (Φ x))
        (fun i ↦ iteratedFDeriv ℝ (c.partSize i) Φ x) :=
    funext fun x ↦ compTaylorFamily_eq_sum j x
  rw [e]
  refine Finset.aestronglyMeasurable_fun_sum _ fun c _ ↦ ?_
  exact (c.compAlongOrderedFinpartitionL ℝ E E' F).continuous_uncurry_of_multilinear
    |>.comp_aestronglyMeasurable ((hD _ c.length_le).prodMk ((continuousOn_pi.2 fun i ↦
      hΦ _ (c.partSize_pos i) (c.partSize_le i)).aestronglyMeasurable hs))

end Family

/-! ### The weak Faà di Bruno formula -/

section FaaDiBruno

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [CompleteSpace F]
  {μ : Measure E} {μ' : Measure E'} {Φ : E → E'} {U : Opens E} {V : Opens E'}
  {D : (j : ℕ) → E' → E' [×j]→L[ℝ] F}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [CompleteSpace F] in
/-- The derivatives of `Φ` of order at most `j ≤ k` are bounded on a compact `K ⊆ U`. -/
private theorem exists_bound_iteratedFDeriv {k j : ℕ} (hjk : j ≤ k) (hΦ : ContDiffOn ℝ k Φ U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ B : ℝ, ∀ m ≤ j, ∀ x ∈ K, ‖iteratedFDeriv ℝ m Φ x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun x (m : Fin (j + 1)) ↦
    iteratedFDeriv ℝ m Φ x) (continuousOn_pi.2 fun m ↦
      (ContinuousOn.continuousOn_iteratedFDeriv hΦ U.isOpen
        (by exact_mod_cast (show (m : ℕ) ≤ k by omega))).mono hKU)
  exact ⟨B, fun m hm x hx ↦ (norm_le_pi_norm (fun m : Fin (j + 1) ↦ iteratedFDeriv ℝ m Φ x)
    ⟨m, by omega⟩).trans (hB x hx)⟩

omit [FiniteDimensional ℝ E'] [CompleteSpace F] in
/-- **Local integrability of the Taylor composition family** on `U`, for `D i ∈ L¹_loc(V)`
(`i ≤ j ≤ k`), `Φ ∈ C^k(U)` with `Φ(U) ⊆ V` not concentrating mass on compact sets. -/
theorem locallyIntegrableOn_compTaylorFamily {j k : ℕ} (hjk : j ≤ k)
    (hD : ∀ i ≤ j, LocallyIntegrableOn (D i) V μ') (hΦ : ContDiffOn ℝ k Φ U)
    (hmaps : MapsTo Φ U V)
    (hdom : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (μ.restrict K).map Φ ≤ C • μ') :
    LocallyIntegrableOn (compTaylorFamily D Φ j) U μ := by
  rw [locallyIntegrableOn_iff U.isOpen.isLocallyClosed]
  intro K hKU hK
  obtain ⟨B, hB⟩ := exists_bound_iteratedFDeriv hjk hΦ hK hKU
  have hI : ∀ i ≤ j, IntegrableOn (fun x ↦ D i (Φ x)) K μ := fun i hi ↦
    ((hD i hi).comp_of_map_le hΦ.continuousOn hmaps hdom).integrableOn_compact_subset hKU hK
  refine Integrable.mono' ((integrable_finsetSum (Finset.univ : Finset (OrderedFinpartition j))
    fun c _ ↦ (hI c.length c.length_le).norm).const_mul (max B 1 ^ j))
    (aestronglyMeasurable_compTaylorFamily hK.measurableSet (fun i hi ↦ (hI i hi).1)
      fun m _ hm ↦ (ContinuousOn.continuousOn_iteratedFDeriv hΦ U.isOpen
        (by exact_mod_cast hm.trans hjk)).mono hKU)
    (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ ?_)
  exact norm_compTaylorFamily_le fun m _ hm ↦ hB m hm x hx

variable [μ.IsAddHaarMeasure] [μ'.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E'] [BorelSpace E'] [μ'.IsAddHaarMeasure] in
/-- The families of weak differentials are locally integrable. -/
private theorem HasWeakFTaylorSeriesUpTo.locallyIntegrableOn_le {k : ℕ} {u : E' → F}
    (h : HasWeakFTaylorSeriesUpTo μ' V k u D) (hk : 0 < k) {i : ℕ} (hi : i ≤ k) :
    LocallyIntegrableOn (D i) V μ' := by
  rcases hi.lt_or_eq with hi | rfl
  · exact (h.hasWeakFDeriv hi).locallyIntegrableOn
  · exact h.locallyIntegrableOn_top hk

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [CompleteSpace F] [μ'.IsAddHaarMeasure]
  [μ.IsAddHaarMeasure] in
/-- Local integrability is preserved by postcomposition with a linear isometry equivalence. -/
private theorem locallyIntegrableOn_linearIsometryEquiv_comp {G G' : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    (L : G ≃ₗᵢ[ℝ] G') {g : E → G} {s : Set E} (hg : LocallyIntegrableOn g s μ) :
    LocallyIntegrableOn (fun x ↦ L (g x)) s μ :=
  (L.toContinuousLinearEquiv : G →L[ℝ] G').locallyIntegrableOn_comp hg

/-- A linear isometry equivalence preserves distances in `‖·‖ₑ`. -/
private theorem enorm_linearIsometryEquiv_sub {G G' : Type*} [SeminormedAddCommGroup G]
    [Module ℝ G] [SeminormedAddCommGroup G'] [Module ℝ G'] (L : G ≃ₗᵢ[ℝ] G') (a b : G) :
    ‖L a - L b‖ₑ = ‖a - b‖ₑ := by
  rw [← map_sub, LinearIsometryEquiv.eNorm_map]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [CompleteSpace F] in
/-- The difference of the derivatives of `v ∘ Φ` (classical Faà di Bruno formula) and the Taylor
composition family of `D`, in terms of the differences `D^l v - D l`. -/
private theorem enorm_iteratedFDeriv_comp_sub_compTaylorFamily_le {k i : ℕ} (hi : i ≤ k)
    {v : E' → F} {x : E} (hv : ContDiffAt ℝ k v (Φ x)) (hΦ : ContDiffAt ℝ k Φ x) {B : ℝ}
    (hB : ∀ m ≤ i, ‖iteratedFDeriv ℝ m Φ x‖ ≤ B) :
    ‖iteratedFDeriv ℝ i (v ∘ Φ) x - compTaylorFamily D Φ i x‖ₑ ≤ ENNReal.ofReal (max B 1 ^ i) *
      ∑ c : OrderedFinpartition i, ‖iteratedFDeriv ℝ c.length v (Φ x) - D c.length (Φ x)‖ₑ := by
  set q : FormalMultilinearSeries ℝ E' F := fun l ↦ D l (Φ x)
  have hsub := taylorComp_sub (ftaylorSeries ℝ v (Φ x)) q (ftaylorSeries ℝ Φ x) i
  have h := norm_taylorComp_le (ftaylorSeries ℝ v (Φ x) - q)
    (ftaylorSeries ℝ Φ x) i fun m _ hm ↦ hB m hm
  rw [iteratedFDeriv_comp hv hΦ (by exact_mod_cast hi), compTaylorFamily]
  erw [hsub]
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
  simp only [ofReal_norm]
  rfl

omit [μ.IsAddHaarMeasure] in
/-- Convergence of the derivatives of `(ρₙ ⋆ u) ∘ Φ` to the Taylor composition family in `L¹(K)`. -/
private theorem tendsto_lintegral_iteratedFDeriv_comp_sub {k : ℕ} {u : E' → F}
    (h : HasWeakFTaylorSeriesUpTo μ' V k u D) (hk : 0 < k) (hΦ : ContDiffOn ℝ k Φ U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (hKV : MapsTo Φ K V) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hdK : (μ.restrict K).map Φ ≤ C • μ'.restrict (Φ '' K)) {δ : ℝ}
    (hK'δ : MapsTo Φ K (shrinkOpens V δ))
    (hev : ∀ᶠ n : ℕ in atTop,
      shrinkOpens V δ ≤ shrinkOpens V (bumpOfRadius E' (1 / ((n : ℝ) + 1))).rOut)
    {i : ℕ} (hi : i ≤ k) :
    Tendsto (fun n : ℕ ↦ ∫⁻ x in K, ‖iteratedFDeriv ℝ i
      (((bumpOfRadius E' (1 / ((n : ℝ) + 1))).normed μ' ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ'] u) ∘
        Φ) x - compTaylorFamily D Φ i x‖ₑ ∂μ) atTop (𝓝 0) := by
  have hcK : ContinuousOn Φ K := hΦ.continuousOn.mono hKU
  have hK' : IsCompact (Φ '' K) := hK.image_of_continuousOn hcK
  have hK'V : Φ '' K ⊆ V := image_subset_iff.2 hKV
  have hDl : ∀ l ≤ k, LocallyIntegrableOn (D l) V μ' := fun l hl ↦ h.locallyIntegrableOn_le hk hl
  obtain ⟨B, hB⟩ := exists_bound_iteratedFDeriv hi hΦ hK hKU
  set A : ℝ := max B 1 ^ i
  have hlim := ENNReal.Tendsto.const_mul (tendsto_finsetSum (Finset.univ :
    Finset (OrderedFinpartition i)) fun c _ ↦ tendsto_lintegral_normed_convolution_comp_sub
      (hDl c.length (c.length_le.trans hi)) hK hcK hKV hC hdK)
    (Or.inr (ENNReal.ofReal_ne_top (r := A)))
  simp only [Finset.sum_const_zero, mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hev] with n hn
  set b := bumpOfRadius E' (1 / ((n : ℝ) + 1))
  set ρ := b.normed μ'
  have hmeas : ∀ c : OrderedFinpartition i, AEMeasurable (fun x ↦
      ‖(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ'] D c.length) (Φ x) - D c.length (Φ x)‖ₑ)
      (μ.restrict K) := fun c ↦ by
    have hl := hDl c.length (c.length_le.trans hi)
    have h1 : ContinuousOn (fun x ↦ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ'] D c.length) (Φ x))
        K := (contDiffOn_normed_convolution b hl).continuousOn.comp hcK
      fun x hx ↦ hn (hK'δ hx)
    exact ((h1.aestronglyMeasurable hK.measurableSet).sub
      (((hl.integrableOn_compact_subset hK'V hK').1).comp_of_map_le
        (hcK.aemeasurable hK.measurableSet) hdK)).eNorm
  rw [← lintegral_finsetSum' _ fun c _ ↦ hmeas c, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hK.measurableSet fun x hx ↦ ?_
  have hxV : Φ x ∈ shrinkOpens V b.rOut := hn (hK'δ hx)
  have h1 : ContDiffAt ℝ k (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ'] u) (Φ x) :=
    (((contDiffOn_normed_convolution b (h.locallyIntegrableOn hk)).contDiffAt
      ((shrinkOpens V _).isOpen.mem_nhds hxV))).of_le (WithTop.coe_le_coe.2 le_top)
  refine (enorm_iteratedFDeriv_comp_sub_compTaylorFamily_le hi h1
    (hΦ.contDiffAt (U.isOpen.mem_nhds (hKU hx))) fun m hm ↦ hB m hm x hx).trans_eq ?_
  simp only [A, h.iteratedFDeriv_normed_convolution b (OrderedFinpartition.length_le _ |>.trans hi)
    hxV, ρ]

/-- **Weak Faà di Bruno formula**: let `Φ` be of class `C^k` on `U` with `Φ(U) ⊆ V`, such that for
every compact `K ⊆ U` the pushforward of `μ.restrict K` is dominated by `C_K • μ'` (`C_K < ∞`). If
`D` is a family of weak differentials of `u` up to order `k` on `V`, then the Taylor composition
family `compTaylorFamily D Φ` is a family of weak differentials of `u ∘ Φ` up to order `k` on
`U`. -/
theorem HasWeakFTaylorSeriesUpTo.comp_contDiffOn {k : ℕ} {u : E' → F}
    (h : HasWeakFTaylorSeriesUpTo μ' V k u D) (hΦ : ContDiffOn ℝ k Φ U) (hmaps : MapsTo Φ U V)
    (hdom : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (μ.restrict K).map Φ ≤ C • μ') :
    HasWeakFTaylorSeriesUpTo μ U k (u ∘ Φ) (compTaylorFamily D Φ) := by
  refine ⟨fun x ↦ ?_, fun j hj ↦ ?_⟩
  · rw [compTaylorFamily_zero, h.zero_eq]
    simp
  have hk : 0 < k := by omega
  have hDl : ∀ l ≤ k, LocallyIntegrableOn (D l) V μ' := fun l hl ↦ h.locallyIntegrableOn_le hk hl
  have hc : ContinuousOn Φ U := hΦ.continuousOn
  have hj' : j + 1 ≤ k := hj
  refine hasWeakFDeriv_of_tendsto_lintegral
    (locallyIntegrableOn_compTaylorFamily hj.le (fun i hi ↦ hDl i (hi.trans hj.le)) hΦ hmaps
      hdom) (locallyIntegrableOn_linearIsometryEquiv_comp _
        (locallyIntegrableOn_compTaylorFamily (j := j + 1) hj' (fun i hi ↦ hDl i (hi.trans hj'))
          hΦ hmaps hdom)) fun K hK hKU ↦ ?_
  obtain ⟨C, hC, hdK⟩ := hdom K hK hKU
  have hcK := hc.mono hKU
  have hdK' := map_restrict_le_smul_restrict_image hK hcK hdK
  have hKV : MapsTo Φ K V := fun x hx ↦ hmaps (hKU hx)
  obtain ⟨δ, W, hKW, hWU, hWV, hev⟩ := exists_opens_mapsTo_shrinkOpens hc hmaps hK hKU
  set φ : ℕ → ContDiffBump (0 : E') := fun n ↦ bumpOfRadius E' (1 / ((n : ℝ) + 1))
  refine ⟨W, fun n ↦ iteratedFDeriv ℝ j
      (((φ n).normed μ' ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ'] u) ∘ Φ),
    fun n x ↦ continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F
      (iteratedFDeriv ℝ (j + 1)
        (((φ n).normed μ' ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ'] u) ∘ Φ) x),
    hKW, ?_, tendsto_lintegral_iteratedFDeriv_comp_sub h hk hΦ hK hKU hKV hC hdK'
      (hWV.mono_left hKW) hev hj.le, ?_⟩
  · filter_upwards [hev] with n hn
    have hsmooth : ContDiffOn ℝ k
        (((φ n).normed μ' ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ'] u) ∘ Φ) W :=
      (((contDiffOn_normed_convolution (φ n) (h.locallyIntegrableOn hk)).mono
        hn).of_le (WithTop.coe_le_coe.2 le_top)).comp (hΦ.mono hWU) hWV
    exact (hasWeakFTaylorSeriesUpTo_iteratedFDeriv (μ := μ) hsmooth).hasWeakFDeriv hj
  · refine (tendsto_lintegral_iteratedFDeriv_comp_sub h hk hΦ hK hKU hKV hC hdK'
      (hWV.mono_left hKW) hev hj').congr fun n ↦ lintegral_congr fun x ↦ ?_
    exact (enorm_linearIsometryEquiv_sub
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F) _ _).symm

end FaaDiBruno

/-! ### Sobolev functions -/

section Sobolev

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [CompleteSpace F]
  {μ : Measure E} {μ' : Measure E'} {Φ : E → E'} {U : Opens E} {V : Opens E'}
  {D : (j : ℕ) → E' → E' [×j]→L[ℝ] F} {p : ℝ≥0∞} {k j : ℕ} {C : ℝ≥0∞} {M : ℝ}

omit [FiniteDimensional ℝ E'] [CompleteSpace F] in
/-- Pointwise bound for the Taylor composition family on `U` and measurability, under a global
domination and bounds `‖D^m Φ‖ ≤ M` on `U` for `1 ≤ m ≤ k`. -/
private theorem compTaylorFamily_aux (hjk : j ≤ k)
    (hD : ∀ i ≤ j, AEStronglyMeasurable (D i) (μ'.restrict V)) (hΦ : ContDiffOn ℝ k Φ U)
    (hmaps : MapsTo Φ U V) (hdom : (μ.restrict U).map Φ ≤ C • μ')
    (hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M) :
    AEStronglyMeasurable (compTaylorFamily D Φ j) (μ.restrict U) ∧
      ∀ᵐ x ∂μ.restrict U, ‖compTaylorFamily D Φ j x‖ ≤
        max M 1 ^ j * ‖∑ c : OrderedFinpartition j, ‖D c.length (Φ x)‖‖ := by
  have hΦm : AEMeasurable Φ (μ.restrict U) := hΦ.continuousOn.aemeasurable U.isOpen.measurableSet
  have hdV := map_restrict_le_smul_restrict_of_mapsTo U.isOpen.measurableSet
    V.isOpen.measurableSet hΦm hmaps hdom
  refine ⟨aestronglyMeasurable_compTaylorFamily U.isOpen.measurableSet
    (fun i hi ↦ (hD i hi).comp_of_map_le hΦm hdV) fun m _ hm ↦
      ContinuousOn.continuousOn_iteratedFDeriv hΦ U.isOpen (by exact_mod_cast hm.trans hjk),
    ae_restrict_of_forall_mem U.isOpen.measurableSet fun x hx ↦ ?_⟩
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact norm_compTaylorFamily_le fun m h1 hm ↦ hM m h1 (hm.trans hjk) x hx

omit [FiniteDimensional ℝ E'] [CompleteSpace F] in
/-- **`Lᵖ` membership of the Taylor composition family**: under a global domination
`(μ.restrict U).map Φ ≤ C • μ'` (`C < ∞`) and bounds `‖D^m Φ‖ ≤ M` on `U` (`1 ≤ m ≤ k`),
`D i ∈ Lᵖ(V)` for `i ≤ j ≤ k` gives `compTaylorFamily D Φ j ∈ Lᵖ(U)`. -/
theorem memLp_compTaylorFamily (hjk : j ≤ k) (hD : ∀ i ≤ j, MemLp (D i) p (μ'.restrict V))
    (hΦ : ContDiffOn ℝ k Φ U) (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤)
    (hdom : (μ.restrict U).map Φ ≤ C • μ')
    (hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M) :
    MemLp (compTaylorFamily D Φ j) p (μ.restrict U) := by
  have hΦm : AEMeasurable Φ (μ.restrict U) := hΦ.continuousOn.aemeasurable U.isOpen.measurableSet
  have hdV := map_restrict_le_smul_restrict_of_mapsTo U.isOpen.measurableSet
    V.isOpen.measurableSet hΦm hmaps hdom
  obtain ⟨hmeas, hle⟩ :=
    compTaylorFamily_aux hjk (fun i hi ↦ (hD i hi).aestronglyMeasurable) hΦ hmaps hdom hM
  have hg : MemLp (fun x ↦ max M 1 ^ j * ∑ c : OrderedFinpartition j, ‖D c.length (Φ x)‖) p
      (μ.restrict U) := by
    refine MemLp.const_mul (memLp_finsetSum (Finset.univ : Finset (OrderedFinpartition j))
      (f := fun c x ↦ ‖D c.length (Φ x)‖) fun c _ ↦ ?_) _
    exact ((hD c.length c.length_le).comp_of_map_le hΦm hdV hC).norm
  refine MemLp.of_le hg hmeas (hle.mono fun x hx ↦ hx.trans_eq ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    norm_nonneg _))]

omit [FiniteDimensional ℝ E'] [CompleteSpace F] in
/-- **`Lᵖ` bound for the Taylor composition family** (`1 ≤ p`): under a global domination
`(μ.restrict U).map Φ ≤ C • μ'` and bounds `‖D^m Φ‖ ≤ M` on `U` (`1 ≤ m ≤ k`),
`‖compTaylorFamily D Φ j‖_{Lᵖ(U)} ≤ max M 1 ^ j C^{1/p} Σ_c ‖D |c|‖_{Lᵖ(V)}`, the sum over the
ordered partitions `c` of `j`. -/
theorem eLpNorm_compTaylorFamily_le (hjk : j ≤ k)
    (hD : ∀ i ≤ j, AEStronglyMeasurable (D i) (μ'.restrict V)) (hΦ : ContDiffOn ℝ k Φ U)
    (hmaps : MapsTo Φ U V) (hdom : (μ.restrict U).map Φ ≤ C • μ')
    (hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M) (hp : 1 ≤ p) :
    eLpNorm (compTaylorFamily D Φ j) p (μ.restrict U) ≤ ENNReal.ofReal (max M 1 ^ j) *
      (C ^ (1 / p).toReal *
        ∑ c : OrderedFinpartition j, eLpNorm (D c.length) p (μ'.restrict V)) := by
  have hΦm : AEMeasurable Φ (μ.restrict U) := hΦ.continuousOn.aemeasurable U.isOpen.measurableSet
  have hdV := map_restrict_le_smul_restrict_of_mapsTo U.isOpen.measurableSet
    V.isOpen.measurableSet hΦm hmaps hdom
  obtain ⟨hmeas, hle⟩ := compTaylorFamily_aux hjk hD hΦ hmaps hdom hM
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas hle p).trans ?_
  gcongr
  have e : (fun x ↦ ∑ c : OrderedFinpartition j, ‖D c.length (Φ x)‖) =
      ∑ c : OrderedFinpartition j, fun x ↦ ‖(D c.length ∘ Φ) x‖ := by
    funext x
    simp
  rw [e, Finset.mul_sum]
  refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  rw [eLpNorm_norm _ ((hD c.length c.length_le).comp_of_map_le hΦm hdV)]
  exact eLpNorm_comp_le_of_map_le (hD c.length c.length_le) hΦm hdV p

variable [μ.IsAddHaarMeasure] [μ'.IsAddHaarMeasure] {u : E' → F}

/-- **Sobolev functions under `C^k` changes of variables**: let `Φ` be of class `C^k` on `U` with
`Φ(U) ⊆ V`, `(μ.restrict U).map Φ ≤ C • μ'` (`C < ∞`) and `‖D^m Φ‖ ≤ M` on `U` for `1 ≤ m ≤ k`.
Then `u ∘ Φ ∈ W^{k,p}(U)` for every `u ∈ W^{k,p}(V)`. -/
theorem MemWkp.comp_contDiffOn (h : MemWkp μ' V p k u) (hΦ : ContDiffOn ℝ k Φ U)
    (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤) (hdom : (μ.restrict U).map Φ ≤ C • μ')
    (hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M) :
    MemWkp μ U p k (u ∘ Φ) := by
  obtain ⟨D, hD, hp⟩ := h.exists_hasWeakFTaylorSeriesUpTo
  have hΦm : AEMeasurable Φ (μ.restrict U) := hΦ.continuousOn.aemeasurable U.isOpen.measurableSet
  exact memWkp_iff.2 ⟨compTaylorFamily D Φ, hD.comp_contDiffOn hΦ hmaps fun K hK hKU ↦
    ⟨C, hC, map_restrict_le_of_subset hKU hΦm hdom⟩, fun j hj ↦
      memLp_compTaylorFamily hj (fun i hi ↦ hp i (hi.trans hj)) hΦ hmaps hC hdom hM⟩

/-- **Weak Faà di Bruno formula for Sobolev functions**: under the local hypotheses of
`HasWeakFTaylorSeriesUpTo.comp_contDiffOn`, the weak differentials of `u ∘ Φ` up to order `k` are
the Taylor compositions of the weak differentials of `u ∈ W^{k,p}(V)` with those of `Φ`, a.e. on
`U`. -/
theorem MemWkp.weakIteratedFDeriv_comp_ae_eq (h : MemWkp μ' V p k u) (hΦ : ContDiffOn ℝ k Φ U)
    (hmaps : MapsTo Φ U V)
    (hdom : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (μ.restrict K).map Φ ≤ C • μ')
    (hj : j ≤ k) :
    weakIteratedFDeriv μ U j (u ∘ Φ) =ᵐ[μ.restrict U]
      compTaylorFamily (fun i ↦ weakIteratedFDeriv μ' V i u) Φ j :=
  (h.hasWeakFTaylorSeriesUpTo.comp_contDiffOn hΦ hmaps hdom).weakIteratedFDeriv_ae_eq hj

/-- **Norm bound for Sobolev functions under `C^k` changes of variables** (`1 ≤ p`): under the
hypotheses of `MemWkp.comp_contDiffOn`, for `j ≤ k`,
`‖D^j (u ∘ Φ)‖_{Lᵖ(U)} ≤ max M 1 ^ j C^{1/p} Σ_c ‖D^{|c|} u‖_{Lᵖ(V)}`, the sum over the ordered
partitions `c` of `j` (so `|c| ≤ j`). -/
theorem MemWkp.eLpNorm_weakIteratedFDeriv_comp_le (h : MemWkp μ' V p k u)
    (hΦ : ContDiffOn ℝ k Φ U) (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤)
    (hdom : (μ.restrict U).map Φ ≤ C • μ')
    (hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M) (hp : 1 ≤ p)
    (hj : j ≤ k) :
    eLpNorm (weakIteratedFDeriv μ U j (u ∘ Φ)) p (μ.restrict U) ≤
      ENNReal.ofReal (max M 1 ^ j) * (C ^ (1 / p).toReal *
        ∑ c : OrderedFinpartition j, eLpNorm (weakIteratedFDeriv μ' V c.length u) p
          (μ'.restrict V)) := by
  have hΦm : AEMeasurable Φ (μ.restrict U) := hΦ.continuousOn.aemeasurable U.isOpen.measurableSet
  rw [eLpNorm_congr_ae (h.weakIteratedFDeriv_comp_ae_eq hΦ hmaps (fun K hK hKU ↦
    ⟨C, hC, map_restrict_le_of_subset hKU hΦm hdom⟩) hj)]
  exact eLpNorm_compTaylorFamily_le hj (fun i hi ↦ (h.memLp_weakIteratedFDeriv
    (hi.trans hj)).aestronglyMeasurable) hΦ hmaps hdom hM hp

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] [CompleteSpace F] [μ.IsAddHaarMeasure] [μ'.IsAddHaarMeasure] in
/-- A `C^k` map has bounded derivatives up to order `k` on bounded sets. -/
theorem exists_bound_iteratedFDeriv_of_isBounded (hΦ : ContDiff ℝ k Φ) {s : Set E}
    (hs : Bornology.IsBounded s) :
    ∃ M : ℝ, ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ s, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M := by
  obtain ⟨B, hB⟩ := hs.isCompact_closure.exists_bound_of_continuousOn
    (f := fun x (m : Fin (k + 1)) ↦ iteratedFDeriv ℝ m Φ x) (continuous_pi fun m ↦
      hΦ.continuous_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_iff.1 m.isLt)).continuousOn
  exact ⟨B, fun m _ hm x hx ↦ (norm_le_pi_norm (fun m : Fin (k + 1) ↦ iteratedFDeriv ℝ m Φ x)
    ⟨m, by omega⟩).trans (hB x (subset_closure hx))⟩

/-- **Sobolev functions under `C^k` maps on bounded sets**: if `Φ` is of class `C^k` on `E` and
`U` is bounded, then the derivative bounds are automatic: `u ∘ Φ ∈ W^{k,p}(U)` for
`u ∈ W^{k,p}(V)` whenever `Φ(U) ⊆ V` and `(μ.restrict U).map Φ ≤ C • μ'` (`C < ∞`). -/
theorem MemWkp.comp_contDiff_of_isBounded (h : MemWkp μ' V p k u) (hΦ : ContDiff ℝ k Φ)
    (hU : Bornology.IsBounded (U : Set E)) (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤)
    (hdom : (μ.restrict U).map Φ ≤ C • μ') : MemWkp μ U p k (u ∘ Φ) :=
  let ⟨_, hM⟩ := exists_bound_iteratedFDeriv_of_isBounded hΦ hU
  h.comp_contDiffOn hΦ.contDiffOn hmaps hC hdom hM

end Sobolev

/-! ### Diffeomorphisms of open subsets of `E` -/

section Jacobian

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Φ : E → E} {U V : Opens E}
  {D : (j : ℕ) → E → E [×j]→L[ℝ] F} {p : ℝ≥0∞} {k j : ℕ} {M : ℝ} {u : E → F}

/-- **Weak Faà di Bruno formula for local diffeomorphisms**: if `Φ` is of class `C^k` (`k ≥ 1`) and
injective on `U` with `det DΦ ≠ 0` there and `Φ(U) ⊆ V`, then `compTaylorFamily D Φ` is a family of
weak differentials of `u ∘ Φ` up to order `k` on `U` for every family `D` of `u` on `V`. -/
theorem HasWeakFTaylorSeriesUpTo.comp_of_det_ne_zero (h : HasWeakFTaylorSeriesUpTo μ V k u D)
    (hk : 1 ≤ k) (hΦ : ContDiffOn ℝ k Φ U) (hmaps : MapsTo Φ U V) (hinj : InjOn Φ U)
    (hdet : ∀ x ∈ U, (fderiv ℝ Φ x).det ≠ 0) :
    HasWeakFTaylorSeriesUpTo μ U k (u ∘ Φ) (compTaylorFamily D Φ) :=
  h.comp_contDiffOn hΦ hmaps
    (exists_map_restrict_le_smul_of_det_ne_zero (hΦ.of_le (by exact_mod_cast hk)) hinj hdet)

omit [CompleteSpace F] in
/-- If `|det DΦ| ≥ c` and `Φ` is injective, the image under `Φ` of the measure on `U` is at most
`c⁻¹ μ`. -/
private theorem map_restrict_le_of_le_abs_det' (hk : 1 ≤ k) (hΦ : ContDiffOn ℝ k Φ U)
    (hinj : InjOn Φ U) {c : ℝ} (hc : 0 < c) (hdet : ∀ x ∈ U, c ≤ |(fderiv ℝ Φ x).det|) :
    (μ.restrict U).map Φ ≤ ENNReal.ofReal c⁻¹ • μ :=
  (map_restrict_le_of_le_abs_det U.isOpen.measurableSet (fun x hx ↦
    ((hΦ.differentiableOn (by exact_mod_cast (by omega : k ≠ 0))).differentiableAt
      (U.isOpen.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt) hinj hc hdet).trans
    (by gcongr; exact Measure.restrict_le_self)

/-- **Sobolev functions under `C^k` maps with Jacobian bounded below**: if `Φ` is of class `C^k`
(`k ≥ 1`) and injective on `U`, `Φ(U) ⊆ V`, `c ≤ |det DΦ|` (`c > 0`) and `‖D^m Φ‖ ≤ M`
(`1 ≤ m ≤ k`) on `U`, then `u ∘ Φ ∈ W^{k,p}(U)` for `u ∈ W^{k,p}(V)`, and for `1 ≤ p`, `j ≤ k`,
`‖D^j (u ∘ Φ)‖_{Lᵖ(U)} ≤ max M 1 ^ j c^{-1/p} Σ_π ‖D^{|π|} u‖_{Lᵖ(V)}` (`π` ranging over the
ordered partitions of `j`). -/
theorem MemWkp.comp_of_le_abs_det (h : MemWkp μ V p k u) (hk : 1 ≤ k)
    (hΦ : ContDiffOn ℝ k Φ U) (hmaps : MapsTo Φ U V) (hinj : InjOn Φ U) {c : ℝ} (hc : 0 < c)
    (hdet : ∀ x ∈ U, c ≤ |(fderiv ℝ Φ x).det|)
    (hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M) :
    MemWkp μ U p k (u ∘ Φ) ∧ (1 ≤ p → ∀ j ≤ k,
      eLpNorm (weakIteratedFDeriv μ U j (u ∘ Φ)) p (μ.restrict U) ≤
        ENNReal.ofReal (max M 1 ^ j) * (ENNReal.ofReal c⁻¹ ^ (1 / p).toReal *
          ∑ π : OrderedFinpartition j, eLpNorm (weakIteratedFDeriv μ V π.length u) p
            (μ.restrict V))) := by
  have hdom := map_restrict_le_of_le_abs_det' (μ := μ) hk hΦ hinj hc hdet
  exact ⟨h.comp_contDiffOn hΦ hmaps ENNReal.ofReal_ne_top hdom hM, fun hp j hj ↦
    h.eLpNorm_weakIteratedFDeriv_comp_le hΦ hmaps ENNReal.ofReal_ne_top hdom hM hp hj⟩

/-- **Invariance of `W^{k,p}` under `C^k` diffeomorphisms**: let `Φ` be of class `C^k` (`k ≥ 1`) on
`U` with `Φ(U) ⊆ V` and `‖D^m Φ‖ ≤ M` on `U` (`1 ≤ m ≤ k`), and let `Ψ` be differentiable on `V`
with `Ψ ∘ Φ = id` on `U` and `‖DΨ‖ ≤ M'` on `V` (e.g. `Φ : U → V` a `C^k` diffeomorphism with
inverse `Ψ`). Then `u ∘ Φ ∈ W^{k,p}(U)` for `u ∈ W^{k,p}(V)`, and for `1 ≤ p`, `j ≤ k`,
`‖D^j (u ∘ Φ)‖_{Lᵖ(U)} ≤ max M 1 ^ j (max M' 1)^{n/p} Σ_c ‖D^{|c|} u‖_{Lᵖ(V)}`, `n = dim E`. -/
theorem MemWkp.comp_of_leftInvOn (h : MemWkp μ V p k u) (hk : 1 ≤ k)
    (hΦ : ContDiffOn ℝ k Φ U) (hmaps : MapsTo Φ U V) {Ψ : E → E}
    (hΨ : DifferentiableOn ℝ Ψ V) (hleft : ∀ x ∈ U, Ψ (Φ x) = x) {M' : ℝ}
    (hM' : ∀ y ∈ V, ‖fderiv ℝ Ψ y‖ ≤ M')
    (hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M) :
    MemWkp μ U p k (u ∘ Φ) ∧ (1 ≤ p → ∀ j ≤ k,
      eLpNorm (weakIteratedFDeriv μ U j (u ∘ Φ)) p (μ.restrict U) ≤
        ENNReal.ofReal (max M 1 ^ j) *
          (ENNReal.ofReal (max M' 1 ^ Module.finrank ℝ E) ^ (1 / p).toReal *
            ∑ c : OrderedFinpartition j, eLpNorm (weakIteratedFDeriv μ V c.length u) p
              (μ.restrict V))) := by
  have hdom : (μ.restrict U).map Φ ≤ ENNReal.ofReal (max M' 1 ^ Module.finrank ℝ E) • μ :=
    (map_restrict_le_of_leftInvOn (μ := μ) U.isOpen (fun x hx ↦
      (hΦ.differentiableOn (by exact_mod_cast (by omega : k ≠ 0))).differentiableAt
        (U.isOpen.mem_nhds hx)) hmaps (fun y hy ↦ hΨ.differentiableAt (V.isOpen.mem_nhds hy))
      hleft hM').trans (by gcongr; exact Measure.restrict_le_self)
  exact ⟨h.comp_contDiffOn hΦ hmaps ENNReal.ofReal_ne_top hdom hM, fun hp j hj ↦
    h.eLpNorm_weakIteratedFDeriv_comp_le hΦ hmaps ENNReal.ofReal_ne_top hdom hM hp hj⟩

end Jacobian

end PDEResLib
