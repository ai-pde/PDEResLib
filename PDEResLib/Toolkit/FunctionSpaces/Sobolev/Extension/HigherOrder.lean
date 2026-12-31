import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Extension.HigherReflection
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Higher-order reflection of `W^{k,p}` functions across a hyperplane

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`,
`ℓ : E →L[ℝ] ℝ` and `v` with `ℓ v = 1`, and `Rⱼ = flatScale ℓ v aⱼ` the scaled reflections with
`aⱼ = 1 / (j + 1)` (`ℓ (Rⱼ x) = -aⱼ ℓ x`). The **higher-order reflection of order `k`**
(Babich, Hestenes) of a function `f` on `U₊ = U ∩ {ℓ > 0}` is

  `f` on `{ℓ > 0}`,  `Σ_{j < k} cⱼ f (Rⱼ x)` on `{ℓ ≤ 0}`,

where the coefficients solve the Vandermonde system `Σⱼ cⱼ (-aⱼ)ⁱ = 1`, `i < k`
(`babichCoeff`). It maps `W^{n,p}(U₊)` to `W^{n,p}(U)` for every `n ≤ k` and `1 ≤ p ≤ ∞`, for
an open `U` with `Rⱼ U ⊆ U` (for instance a cylinder `{‖π (x - c)‖ < r, |ℓ x| < h}`).

## Main definitions

* `PDEResLib.babichScale j = 1 / (j + 1)`, `PDEResLib.babichCoeff k` (a Vandermonde solution).
* `PDEResLib.babichExtension ℓ v k f`, and the family of its weak differentials
  `PDEResLib.babichFamily ℓ v k D`.

## Main results

* `PDEResLib.HasWeakFDeriv.sum_scaledExtension`: for continuous linear maps `Aⱼ` with
  `Σⱼ cⱼ Aⱼ = id`, the function `f` on `{ℓ > 0}`, `Σⱼ cⱼ Aⱼ (f (Rⱼ x))` elsewhere has the weak
  differential `Df` on `{ℓ > 0}`, `Σⱼ cⱼ Aⱼ ∘ Df (Rⱼ x) ∘ Rⱼ` elsewhere (first order).
* `PDEResLib.sum_babichCoeff_smul_compContinuousLinearMap`: for `m < k` and every
  `m`-multilinear `A`, `Σⱼ cⱼ A (Rⱼ ·, …, Rⱼ ·) = A`. This is where the Vandermonde conditions
  enter: they make the derivatives of order `< k` continuous across the hyperplane.
* `PDEResLib.HasWeakFTaylorSeriesUpTo.babichExtension` and **`PDEResLib.MemWkp.babichExtension`**:
  `f ∈ W^{n,p}(U₊)` implies `babichExtension ℓ v k f ∈ W^{n,p}(U)` for `n ≤ k`, `1 ≤ p ≤ ∞`.

## Proof

Each `f ∘ Rⱼ` glued to `f` is a scaled extension, which is in `W^{1,p}`
(`Sobolev/Extension/HigherReflection.lean`). Writing the reflection of `D^m f` as
`Σⱼ cⱼ Aⱼ (scaledExtension aⱼ (D^m f))` with `Aⱼ A = A (Rⱼ ·, …, Rⱼ ·)` (valid on `{ℓ > 0}`
since `Σⱼ cⱼ Aⱼ = id` for `m < k`), its weak differential is the reflection of `D^{m+1} f`,
and the family of weak differentials is obtained by induction on the order.
-/

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : E →L[ℝ] ℝ} {v : E}

/-! ### Scales and coefficients -/

/-- The scales `aⱼ = 1 / (j + 1)` of the higher-order reflection. -/
def babichScale (j : ℕ) : ℝ :=
  ((j : ℝ) + 1)⁻¹

/-- The scales of the Babich reflection are positive. -/
theorem babichScale_pos (j : ℕ) : 0 < babichScale j :=
  inv_pos.2 (by positivity)

/-- The scales of the Babich reflection are at most `1`. -/
theorem babichScale_le_one (j : ℕ) : babichScale j ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])

/-- The scales of the Babich reflection are pairwise distinct. -/
theorem babichScale_injective : Function.Injective babichScale := fun i j h ↦ by
  have : (i : ℝ) + 1 = j + 1 := inv_injective h
  exact_mod_cast add_right_cancel this

/-- **Vandermonde coefficients**: there are `c₀, …, c_{k-1}` with `Σⱼ cⱼ (-aⱼ)ⁱ = 1` for all
`i < k`. -/
theorem exists_babichCoeff (k : ℕ) :
    ∃ c : Fin k → ℝ, ∀ i < k, ∑ j, c j * (-babichScale j) ^ i = 1 := by
  set x : Fin k → ℝ := fun j ↦ -babichScale j
  have hx : Function.Injective x := fun i j h ↦
    Fin.ext (babichScale_injective (neg_injective h))
  set V := Matrix.vandermonde x
  have hV : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hx)
  refine ⟨Matrix.vecMul (fun _ ↦ 1) V⁻¹, fun i hi ↦ ?_⟩
  have h : Matrix.vecMul (Matrix.vecMul (fun _ ↦ (1 : ℝ)) V⁻¹) V = fun _ ↦ 1 := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hV, Matrix.vecMul_one]
  have := congrFun h ⟨i, hi⟩
  simpa [Matrix.vecMul, dotProduct, V, Matrix.vandermonde_apply, x] using this

/-- The coefficients of the higher-order reflection of order `k` (a fixed solution of the
Vandermonde system `Σⱼ cⱼ (-aⱼ)ⁱ = 1`, `i < k`). -/
def babichCoeff (k : ℕ) : Fin k → ℝ :=
  (exists_babichCoeff k).choose

/-- The moment conditions `∑ c_j (-a_j)^i = 1` for `i < k`, which match the derivatives across the
boundary. -/
theorem sum_babichCoeff_mul_pow (k : ℕ) {i : ℕ} (hi : i < k) :
    ∑ j, babichCoeff k j * (-babichScale j) ^ i = 1 :=
  (exists_babichCoeff k).choose_spec i hi

/-- The first scale of the Babich reflection is `1`. -/
theorem babichScale_zero : babichScale 0 = 1 := by
  simp [babichScale]

/-- The reflection of order `1` has the single coefficient `c₀ = 1`. -/
theorem babichCoeff_one (j : Fin 1) : babichCoeff 1 j = 1 := by
  simpa [Subsingleton.elim j 0] using sum_babichCoeff_mul_pow 1 zero_lt_one

/-- **The multilinear Vandermonde identity**: for `m < k` and `A : E [×m]→L[ℝ] F`,
`Σⱼ cⱼ A (Rⱼ ·, …, Rⱼ ·) = A`. -/
theorem sum_babichCoeff_smul_compContinuousLinearMap
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k m : ℕ} (hm : m < k)
    (A : E [×m]→L[ℝ] F) :
    ∑ j : Fin k, babichCoeff k j •
      A.compContinuousLinearMap (fun _ ↦ flatScale ℓ v (babichScale j)) = A := by
  classical
  set N : E → E := fun y ↦ ℓ y • v
  set P : E → E := fun y ↦ y - ℓ y • v
  have hexp : ∀ (j : Fin k) (w : Fin m → E),
      A (fun i ↦ flatScale ℓ v (babichScale j) (w i)) = ∑ s : Finset (Fin m),
        (-babichScale j) ^ s.card • A (s.piecewise (fun i ↦ N (w i)) fun i ↦ P (w i)) := by
    intro j w
    have e : (fun i ↦ flatScale ℓ v (babichScale j) (w i)) =
        (fun i ↦ (-babichScale j) • N (w i)) + fun i ↦ P (w i) := by
      funext i
      simp only [Pi.add_apply, flatScale_apply, N, P]
      module
    rw [e, A.map_add_univ]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h := A.map_piecewise_smul (fun _ ↦ -babichScale j)
      (s.piecewise (fun i ↦ N (w i)) fun i ↦ P (w i)) s
    rw [Finset.prod_const] at h
    rw [← h]
    congr 1
    funext i
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
  ext w
  simp only [sum_apply, smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, hexp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hc : ∀ s : Finset (Fin m), ∑ j : Fin k, babichCoeff k j * (-babichScale j) ^ s.card = 1 :=
    fun s ↦ sum_babichCoeff_mul_pow k ((Finset.card_le_univ s).trans_lt (by simpa using hm))
  simp only [hc, one_smul]
  rw [← A.map_add_univ]
  congr 1
  funext i
  simp [N, P]

/-! ### The first-order lemma for linear combinations -/

section FirstOrder

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {U : Opens E} {g : E → G} {Dg : E → E →L[ℝ] G}

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The weak derivative of a finite sum is the sum of the weak derivatives. -/
theorem HasWeakFDeriv.finset_sum {ι : Type*} (s : Finset ι) {f : ι → E → G}
    {Df : ι → E → E →L[ℝ] G} (h : ∀ i ∈ s, HasWeakFDeriv μ U (f i) (Df i)) :
    HasWeakFDeriv μ U (fun x ↦ ∑ i ∈ s, f i x) (fun x ↦ ∑ i ∈ s, Df i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasWeakFDeriv_zero (μ := μ) (Ω := U) (F := G)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **First-order lemma for linear combinations of scaled extensions.** Let `aⱼ > 0`,
`R_{aⱼ} U ⊆ U`, `Aⱼ : G →L[ℝ] G` with `Σⱼ cⱼ • Aⱼ = id`, and `g ∈ Lᵖ(U₊)` with a weak
differential `Dg ∈ Lᵖ(U₊)` (`1 ≤ p`). Then `x ↦ g x` (`ℓ x > 0`), `Σⱼ cⱼ • Aⱼ (g (Rⱼ x))`
(otherwise) has the weak differential `Dg x`, resp. `Σⱼ cⱼ • Aⱼ ∘ Dg (Rⱼ x) ∘ Rⱼ`, on `U`. -/
theorem HasWeakFDeriv.sum_scaledExtension (hv : ℓ v = 1) {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : ∀ j, 0 < a j) (hU : ∀ j, MapsTo (flatScale ℓ v (a j)) U U) (c : ι → ℝ)
    (A : ι → G →L[ℝ] G) (hA : ∑ j, c j • A j = ContinuousLinearMap.id ℝ G) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hg : HasWeakFDeriv μ (U ⊓ openHalfSpace ℓ) g Dg)
    (hgL : MemLp g p (μ.restrict (U ⊓ openHalfSpace ℓ : Opens E)))
    (hDgL : MemLp Dg p (μ.restrict (U ⊓ openHalfSpace ℓ : Opens E))) :
    HasWeakFDeriv μ U
      (fun x ↦ if 0 < ℓ x then g x else ∑ j, c j • A j (g (flatScale ℓ v (a j) x)))
      (fun x ↦ if 0 < ℓ x then Dg x else
        ∑ j, c j • (A j).comp ((Dg (flatScale ℓ v (a j) x)).comp (flatScale ℓ v (a j)))) := by
  have hAy : ∀ y : G, ∑ j, c j • A j y = y := fun y ↦ by
    have := congrArg (fun T : G →L[ℝ] G ↦ T y) hA
    simpa using this
  have hAT : ∀ T : E →L[ℝ] G, ∑ j, c j • (A j).comp T = T := fun T ↦ by
    ext w
    simp [hAy]
  have hj : ∀ j, HasWeakFDeriv μ U (fun x ↦ c j • A j (PDEResLib.scaledExtension ℓ v (a j) g x))
      (fun x ↦ c j • (A j).comp (scaledExtensionDeriv ℓ v (a j) Dg x)) := fun j ↦ by
    have hL := hgL.scaledExtension hv (ha j) (hU j)
    have hDL := hDgL.scaledExtensionDeriv hv (ha j) (hU j)
    exact ((hg.scaledExtension hv (ha j) (hU j) (locallyIntegrableOn_of_memLp_restrict hL hp)
      (locallyIntegrableOn_of_memLp_restrict hDL hp)).continuousLinearMap_comp (A j)).const_smul
        (c j)
  convert HasWeakFDeriv.finset_sum Finset.univ fun j _ ↦ hj j using 1
  · funext x
    by_cases hx : 0 < ℓ x
    · simp only [ite_eq_left hx, scaledExtension_of_pos _ g hx, hAy]
    · simp only [ite_eq_right hx, scaledExtension_of_nonpos _ g (not_lt.1 hx)]
  · funext x
    by_cases hx : 0 < ℓ x
    · simp only [ite_eq_left hx, scaledExtensionDeriv_of_pos _ Dg hx, hAT]
    · simp only [ite_eq_right hx, scaledExtensionDeriv_of_nonpos _ Dg (not_lt.1 hx)]

end FirstOrder

/-! ### The higher-order reflection -/

section Order

variable (ℓ v) in
/-- The **higher-order reflection of order `k`** of `f` from `{ℓ > 0}`: `f` on `{ℓ > 0}` and
`Σ_{j < k} cⱼ f (Rⱼ x)` elsewhere, `Rⱼ = flatScale ℓ v (1 / (j + 1))`. -/
def babichExtension {F : Type*} [AddCommGroup F] [Module ℝ F] (k : ℕ) (f : E → F) : E → F :=
  fun x ↦ if 0 < ℓ x then f x else
    ∑ j : Fin k, babichCoeff k j • f (flatScale ℓ v (babichScale j) x)

variable (ℓ v) in
/-- The family of weak differentials of the higher-order reflection: `D m` on `{ℓ > 0}` and
`Σⱼ cⱼ D m (Rⱼ x) (Rⱼ ·, …, Rⱼ ·)` elsewhere. -/
def babichFamily {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ)
    (D : (m : ℕ) → E → E [×m]→L[ℝ] F) (m : ℕ) (x : E) : E [×m]→L[ℝ] F :=
  if 0 < ℓ x then D m x else ∑ j : Fin k, babichCoeff k j •
    (D m (flatScale ℓ v (babichScale j) x)).compContinuousLinearMap
      (fun _ ↦ flatScale ℓ v (babichScale j))

/-- The Babich extension agrees with `f` on the half-space `ℓ > 0`. -/
theorem babichExtension_of_pos {F : Type*} [AddCommGroup F] [Module ℝ F] (k : ℕ) (f : E → F)
    {x : E} (hx : 0 < ℓ x) : babichExtension ℓ v k f x = f x := by
  rw [babichExtension, ite_eq_left hx]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {U : Opens E}

omit [CompleteSpace F] in
/-- The family of differentials of the higher-order reflection is in `Lᵖ(U)`. -/
theorem memLp_babichFamily (hv : ℓ v = 1) {k : ℕ}
    (hU : ∀ j : Fin k, MapsTo (flatScale ℓ v (babichScale j)) U U) {p : ℝ≥0∞}
    {D : (m : ℕ) → E → E [×m]→L[ℝ] F} {m : ℕ}
    (hD : MemLp (D m) p (μ.restrict (U ⊓ openHalfSpace ℓ : Opens E))) :
    MemLp (babichFamily ℓ v k D m) p (μ.restrict U) := by
  have hH : MeasurableSet {x : E | 0 < ℓ x} := measurableSet_lt measurable_const ℓ.measurable
  set A : Fin k → (E [×m]→L[ℝ] F) →L[ℝ] (E [×m]→L[ℝ] F) := fun j ↦
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ flatScale ℓ v (babichScale j))
  have e : babichFamily ℓ v k D m = {x | 0 < ℓ x}.indicator (D m) +
      {x | 0 < ℓ x}ᶜ.indicator (fun x ↦ ∑ j : Fin k, babichCoeff k j •
        A j (scaledExtension ℓ v (babichScale j) (D m) x)) := by
    funext x
    by_cases hx : 0 < ℓ x
    · rw [Pi.add_apply, indicator_of_mem (show x ∈ {x : E | 0 < ℓ x} from hx),
        indicator_of_notMem (show x ∉ {x : E | 0 < ℓ x}ᶜ from fun h ↦ h hx), add_zero,
        babichFamily, ite_eq_left hx]
    · rw [Pi.add_apply, indicator_of_notMem (show x ∉ {x : E | 0 < ℓ x} from hx),
        indicator_of_mem (show x ∈ {x : E | 0 < ℓ x}ᶜ from hx), zero_add, babichFamily,
        ite_eq_right hx]
      simp only [scaledExtension_of_nonpos _ _ (not_lt.1 hx), A,
        ContinuousMultilinearMap.compContinuousLinearMapL_apply]
  have h₁ : MemLp ({x | 0 < ℓ x}.indicator (D m)) p (μ.restrict U) := by
    refine (memLp_indicator_iff_restrict (ε := E [×m]→L[ℝ] F) hH.nullMeasurableSet).2 ?_
    rw [Measure.restrict_restrict hH, inter_comm]
    exact hD
  have h₂ : MemLp (fun x ↦ ∑ j : Fin k, babichCoeff k j •
      A j (scaledExtension ℓ v (babichScale j) (D m) x)) p (μ.restrict U) :=
    memLp_finsetSum (ε' := E [×m]→L[ℝ] F) _ fun j _ ↦
      ((A j).comp_memLp' (hD.scaledExtension hv (babichScale_pos j) (hU j))).const_smul
        (babichCoeff k j)
  rw [e]
  exact MemLp.add (ε := E [×m]→L[ℝ] F) h₁ (MemLp.indicator (ε := E [×m]→L[ℝ] F)
    hH.compl.nullMeasurableSet h₂)

/-- **The higher-order reflection of a family of weak differentials.** If `D` is a family of
weak differentials of `f` up to order `n ≤ k` on `U₊`, in `Lᵖ(U₊)` (`1 ≤ p`), then
`babichFamily ℓ v k D` is a family of weak differentials of `babichExtension ℓ v k f` up to
order `n` on `U` (`Rⱼ U ⊆ U`). -/
theorem HasWeakFTaylorSeriesUpTo.babichExtension (hv : ℓ v = 1) {k n : ℕ} (hn : n ≤ k)
    (hU : ∀ j : Fin k, MapsTo (flatScale ℓ v (babichScale j)) U U) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : E → F} {D : (m : ℕ) → E → E [×m]→L[ℝ] F}
    (hD : HasWeakFTaylorSeriesUpTo μ (U ⊓ openHalfSpace ℓ) n f D)
    (hDL : ∀ m ≤ n, MemLp (D m) p (μ.restrict (U ⊓ openHalfSpace ℓ : Opens E))) :
    HasWeakFTaylorSeriesUpTo μ U n (PDEResLib.babichExtension ℓ v k f) (babichFamily ℓ v k D) := by
  refine ⟨fun x ↦ ?_, fun m hm ↦ ?_⟩
  · by_cases hx : 0 < ℓ x
    · simp only [babichFamily, PDEResLib.babichExtension, ite_eq_left hx, hD.1 x]
    · simp only [babichFamily, PDEResLib.babichExtension, ite_eq_right hx, hD.1]
      ext w
      simp
  · set A : Fin k → (E [×m]→L[ℝ] F) →L[ℝ] (E [×m]→L[ℝ] F) := fun j ↦
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ flatScale ℓ v (babichScale j))
    have hA : ∑ j, babichCoeff k j • A j = ContinuousLinearMap.id ℝ _ := by
      ext B : 1
      simpa [A] using sum_babichCoeff_smul_compContinuousLinearMap (hm.trans_le hn) B
    set C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F
    have hDm1 : MemLp (fun x ↦ C (D (m + 1) x)) p
        (μ.restrict (U ⊓ openHalfSpace ℓ : Opens E)) := by
      refine MemLp.congr_norm (g := fun x ↦ C (D (m + 1) x)) (hDL (m + 1) hm) ?_ ?_
      · exact C.continuous.comp_aestronglyMeasurable (hDL (m + 1) hm).aestronglyMeasurable
      · exact ae_of_all _ fun x ↦ (C.norm_map _).symm
    have h := HasWeakFDeriv.sum_scaledExtension hv (a := fun j : Fin k ↦ babichScale j)
      (fun j ↦ babichScale_pos j) hU (babichCoeff k) A hA hp (hD.2 m hm)
      (hDL m hm.le) hDm1
    have hcons : ∀ (R : E →L[ℝ] E) (w : E) (q : Fin m → E),
        (fun i ↦ R ((Fin.cons w q : Fin (m + 1) → E) i)) =
          (Fin.cons (R w) (fun i ↦ R (q i)) : Fin (m + 1) → E) := by
      intro R w q
      funext i
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp
    convert h using 1
    · funext x
      by_cases hx : 0 < ℓ x
      · simp [babichFamily, hx]
      · simp [babichFamily, hx, A]
    · funext x
      by_cases hx : 0 < ℓ x
      · simp [babichFamily, hx, C]
      · simp only [babichFamily, ite_eq_right hx]
        ext w q
        simp [A, C, hcons]

/-- **The higher-order reflection maps `W^{n,p}(U₊)` to `W^{n,p}(U)`** for `n ≤ k` and
`1 ≤ p ≤ ∞`, for an open `U` with `Rⱼ U ⊆ U` (`j < k`). -/
theorem MemWkp.babichExtension (hv : ℓ v = 1) {k n : ℕ} (hn : n ≤ k)
    (hU : ∀ j : Fin k, MapsTo (flatScale ℓ v (babichScale j)) U U) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : E → F} (hf : MemWkp μ (U ⊓ openHalfSpace ℓ) p n f) :
    MemWkp μ U p n (PDEResLib.babichExtension ℓ v k f) := by
  obtain ⟨D, hD, hDL⟩ := hf.exists_hasWeakFTaylorSeriesUpTo
  exact memWkp_iff.2 ⟨_, hD.babichExtension hv hn hU hp hDL,
    fun m hm ↦ memLp_babichFamily hv hU (hDL m hm)⟩

/-- The `Lᵖ` constant `1 + Σⱼ |cⱼ| (j + 2)` of the higher-order reflection of order `k`. -/
def babichConst (k : ℕ) : ℝ :=
  1 + ∑ j : Fin k, |babichCoeff k j| * ((j : ℝ) + 2)

/-- The constant of the Babich extension is at least `1`. -/
theorem one_le_babichConst (k : ℕ) : 1 ≤ babichConst k :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ by positivity)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- The higher-order reflection in terms of scaled extensions. -/
theorem babichExtension_eq_indicator_add (k : ℕ) (g : E → F) :
    PDEResLib.babichExtension ℓ v k g = {x | 0 < ℓ x}.indicator g +
      {x | 0 < ℓ x}ᶜ.indicator (∑ j : Fin k, babichCoeff k j •
        scaledExtension ℓ v (babichScale j) g) := by
  funext x
  by_cases hx : 0 < ℓ x
  · rw [Pi.add_apply, indicator_of_mem (show x ∈ {x : E | 0 < ℓ x} from hx),
      indicator_of_notMem (show x ∉ {x : E | 0 < ℓ x}ᶜ from fun h ↦ h hx), add_zero,
      babichExtension_of_pos k g hx]
  · rw [Pi.add_apply, indicator_of_notMem (show x ∉ {x : E | 0 < ℓ x} from hx),
      indicator_of_mem (show x ∈ {x : E | 0 < ℓ x}ᶜ from hx), zero_add,
      PDEResLib.babichExtension, ite_eq_right hx, Finset.sum_apply]
    simp only [Pi.smul_apply, scaledExtension_of_nonpos _ g (not_lt.1 hx)]

omit [CompleteSpace F] in
/-- **`Lᵖ` bound for the higher-order reflection** (`1 ≤ p`):
`‖babichExtension ℓ v k g‖_{Lᵖ(U)} ≤ (1 + Σⱼ |cⱼ| (j + 2)) ‖g‖_{Lᵖ(U₊)}`, and the reflection is
a.e. strongly measurable. -/
theorem eLpNorm_babichExtension_le (hv : ℓ v = 1) {k : ℕ}
    (hU : ∀ j : Fin k, MapsTo (flatScale ℓ v (babichScale j)) U U) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : E → F} (hg : AEStronglyMeasurable g (μ.restrict (U ⊓ openHalfSpace ℓ : Opens E))) :
    AEStronglyMeasurable (PDEResLib.babichExtension ℓ v k g) (μ.restrict U) ∧
      eLpNorm (PDEResLib.babichExtension ℓ v k g) p (μ.restrict U) ≤
        ENNReal.ofReal (babichConst k) *
          eLpNorm g p (μ.restrict (U ⊓ openHalfSpace ℓ : Opens E)) := by
  have hH : MeasurableSet {x : E | 0 < ℓ x} := measurableSet_lt measurable_const ℓ.measurable
  set Up : Set E := ((U ⊓ openHalfSpace ℓ : Opens E) : Set E)
  have hres : (μ.restrict U).restrict {x | 0 < ℓ x} = μ.restrict Up := by
    rw [Measure.restrict_restrict hH, inter_comm]
    rfl
  have hj : ∀ j : Fin k, AEStronglyMeasurable (scaledExtension ℓ v (babichScale j) g)
      (μ.restrict U) := fun j ↦ by
    rw [scaledExtension_eq_comp]
    exact hg.comp_of_map_le measurable_scaledFold.aemeasurable
      (map_scaledFold_le hv (babichScale_pos j) (hU j))
  have h₁ : AEStronglyMeasurable ({x | 0 < ℓ x}.indicator g) (μ.restrict U) := by
    refine (aestronglyMeasurable_indicator_iff hH).2 ?_
    rw [hres]
    exact hg
  have hsum : AEStronglyMeasurable (∑ j : Fin k, babichCoeff k j •
      scaledExtension ℓ v (babichScale j) g) (μ.restrict U) :=
    Finset.aestronglyMeasurable_sum _ fun j _ ↦ (hj j).const_smul _
  have h₂ := hsum.indicator hH.compl
  rw [babichExtension_eq_indicator_add]
  refine ⟨h₁.add h₂, (eLpNorm_add_le hp).trans ?_⟩
  have e₁ : eLpNorm ({x | 0 < ℓ x}.indicator g) p (μ.restrict U) = eLpNorm g p (μ.restrict Up) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hH.nullMeasurableSet, hres]
  have hterm : ∀ j : Fin k, eLpNorm (babichCoeff k j • scaledExtension ℓ v (babichScale j) g) p
      (μ.restrict U) ≤ ENNReal.ofReal (|babichCoeff k j| * ((j : ℝ) + 2)) *
        eLpNorm g p (μ.restrict Up) := fun j ↦ by
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg _),
      mul_assoc]
    gcongr
    refine (eLpNorm_scaledExtension_le hv (babichScale_pos j) (hU j) hg p).trans ?_
    gcongr
    have h1p : (1 / p).toReal ≤ 1 := by
      have : 1 / p ≤ 1 := by rw [one_div]; exact ENNReal.inv_le_one.2 hp
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    have hb : 1 + (babichScale j)⁻¹ = (j : ℝ) + 2 := by
      rw [babichScale, inv_inv]
      ring
    rw [hb]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((j : ℝ) + 2) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    exact (ENNReal.rpow_le_rpow_of_exponent_le h1 h1p).trans_eq (ENNReal.rpow_one _)
  calc eLpNorm ({x | 0 < ℓ x}.indicator g) p (μ.restrict U) +
        eLpNorm ({x | 0 < ℓ x}ᶜ.indicator (∑ j : Fin k, babichCoeff k j •
          scaledExtension ℓ v (babichScale j) g)) p (μ.restrict U)
      ≤ eLpNorm g p (μ.restrict Up) + ∑ j : Fin k,
          ENNReal.ofReal (|babichCoeff k j| * ((j : ℝ) + 2)) * eLpNorm g p (μ.restrict Up) := by
        rw [e₁]
        gcongr
        refine (eLpNorm_indicator_le _ hH.compl.nullMeasurableSet).trans
          ((eLpNorm_sum_le hp).trans ?_)
        exact Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ENNReal.ofReal (babichConst k) * eLpNorm g p (μ.restrict Up) := by
        rw [← Finset.sum_mul, ← one_add_mul, babichConst,
          ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun j _ ↦ by positivity),
          ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]

end Order

end PDEResLib
