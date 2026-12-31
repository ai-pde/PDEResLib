import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.Distributional
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# The unit-cube pointwise bound

For a smooth `u : (ι → ℝ) → F` (`ι` finite, `F` a real Banach space) and every point `x`,
`‖u(x)‖ ≤ Σ_{T ⊆ ι} ∫_{x + [0,1]^ι} ‖∂_T u‖`,
where `∂_T u = D^{|T|} u (e_{t₁}, …, e_{t_{|T|}})` (`T = {t₁, …, t_{|T|}}`, `e_i` the standard
basis) is the mixed derivative in the coordinates of `T`, each coordinate at most once. This is
an elementary `W^{d,1} ⊂ L^∞` embedding with explicit constant `1`, local on unit cubes. The proof
iterates the one-dimensional bound `‖f(a)‖ ≤ ∫_a^{a+1} (‖f‖ + ‖f'‖)` (FTC, averaged over the
endpoint) over the coordinates, with Mathlib's iterated marginal integrals `∫⋯∫⁻_s` providing the
Fubini step. Cauchy–Schwarz on the cube gives the `L²` version, with a weight comparable on unit
cubes.

## Main results

* `PDEResLib.enorm_le_setLIntegral_Icc_add_one`: the one-dimensional bound.
* `PDEResLib.enorm_le_sum_setLIntegral_Icc_of_family`: the bound for an abstract family `D T` of
  continuous functions with `∂ᵢ D_T = D_{T ∪ {i}}` (`i ∉ T`).
* `PDEResLib.enorm_le_sum_setLIntegral_Icc_iteratedFDeriv`: **the unit-cube bound**
  `‖u x‖ ≤ Σ_T ∫_{Icc x (x + 1)} ‖D^{|T|} u (e_T)‖` for `u` of class `C^∞` on `ι → ℝ`, and
  `PDEResLib.enorm_le_sum_setLIntegral_iteratedFDeriv_euclideanSpace`, the same on
  `EuclideanSpace ℝ ι`.
* `PDEResLib.mul_enorm_le_sum_sqrt_setLIntegral_Icc_iteratedFDeriv`: the weighted `L²` version
  `W(x) ‖u(x)‖ ≤ K Σ_T (∫_{Icc x (x + 1)} (W ‖∂_T u‖)²)^{1/2}` when `W(x) ≤ K W(y)` on the cube.
* `PDEResLib.lintegral_le_sqrt_lintegral_sq`: `∫ f ≤ (∫ f²)^{1/2}` for a measure of mass `≤ 1`.
* `ContinuousMultilinearMap.norm_le_sum_norm_apply_single`:
  `‖M‖ ≤ Σ_{r : Fin n → ι} ‖M (e_{r 1}, …, e_{r n})‖` on `EuclideanSpace ℝ ι`, to pass from
  coordinate derivatives to `‖iteratedFDeriv‖`.

## Implementation notes

* The unit cube `x + [0,1]^ι` is `Set.Icc x (x + 1)` in the product order of `ι → ℝ`.
* Mixed derivatives are `iteratedFDeriv` applied to basis vectors, the coordinates of `T` listed
  by `T.equivFin`; by the symmetry of iterated derivatives of smooth functions
  (`PDEResLib.iteratedFDeriv_comp_perm_of_contDiff`) any enumeration gives the same value
  (`PDEResLib.iteratedFDeriv_apply_single_eq_of_range_eq`).
-/

open MeasureTheory Set Finset Function
open scoped ENNReal ContDiff

noncomputable section

namespace PDEResLib

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### The one-dimensional bound -/

/-- `‖f(a)‖ ≤ ∫_a^{a+1} (‖f‖ + ‖f'‖)`. -/
theorem enorm_le_setLIntegral_Icc_add_one [CompleteSpace F] {f f' : ℝ → F}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') (a : ℝ) :
    ‖f a‖ₑ ≤ ∫⁻ t in Icc a (a + 1), (‖f t‖ₑ + ‖f' t‖ₑ) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t ↦ (hf t).continuousAt
  have hvol : volume (Icc a (a + 1)) = 1 := by simp [Real.volume_Icc]
  have key : ∀ t ∈ Icc a (a + 1), ‖f a‖ₑ ≤ ‖f t‖ₑ + ∫⁻ s in Icc a (a + 1), ‖f' s‖ₑ := by
    intro t ht
    have hFTC : ∫ s in a..t, f' s = f t - f a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hf s)
        (hf'.intervalIntegrable a t)
    have e : f a = f t - ∫ s in a..t, f' s := by rw [hFTC]; abel
    rw [e]
    refine (eNorm_sub_le).trans (add_le_add le_rfl ?_)
    rw [intervalIntegral.integral_of_le ht.1]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
  calc ‖f a‖ₑ = ∫⁻ _ in Icc a (a + 1), ‖f a‖ₑ := by simp [hvol]
    _ ≤ ∫⁻ t in Icc a (a + 1), (‖f t‖ₑ + ∫⁻ s in Icc a (a + 1), ‖f' s‖ₑ) :=
      setLIntegral_mono' measurableSet_Icc key
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, setLIntegral_const, hvol, mul_one,
        lintegral_add_left hfc.eNorm.measurable]

/-! ### The bound for a family of mixed derivatives -/

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The unit cube `x + [0,1]^ι` as a product of the coordinate measures. -/
theorem pi_restrict_Icc_add_one (x : ι → ℝ) [Fintype ι] :
    Measure.pi (fun i ↦ (volume : Measure ℝ).restrict (Icc (x i) (x i + 1))) =
      volume.restrict (Icc x (x + 1)) := by
  rw [volume_pi, ← pi_univ_Icc, Measure.restrict_pi_pi]
  rfl

/-- The volume of `Icc x (x + 1)` equals one. -/
theorem volume_Icc_add_one (x : ι → ℝ) : volume (Icc x (x + 1)) = 1 := by
  simp [Real.volume_Icc_pi]

variable [DecidableEq ι]

omit [Fintype ι] in
/-- The induction behind `enorm_le_sum_setLIntegral_Icc_of_family`: integrating out the
coordinates of `s` (over the unit cube at `x`) at points `y` that agree with `x` on `s`. -/
private theorem enorm_le_sum_lmarginal [Finite ι] [CompleteSpace F] (D : Finset ι → (ι → ℝ) → F)
    (hc : ∀ T, Continuous (D T))
    (hd : ∀ T i, i ∉ T → ∀ (y : ι → ℝ) (t : ℝ),
      HasDerivAt (fun s ↦ D T (update y i s)) (D (insert i T) (update y i t)) t)
    (x : ι → ℝ) (s : Finset ι) :
    ∀ R, Disjoint R s → ∀ y : ι → ℝ, (∀ j ∈ s, y j = x j) →
      ‖D R y‖ₑ ≤ ∑ T ∈ s.powerset,
        (∫⋯∫⁻_s, (fun z ↦ ‖D (R ∪ T) z‖ₑ)
          ∂(fun i ↦ (volume : Measure ℝ).restrict (Icc (x i) (x i + 1)))) y := by
  have := Fintype.ofFinite ι
  have hm : ∀ T, Measurable fun z ↦ ‖D T z‖ₑ := fun T ↦ (hc T).eNorm.measurable
  induction s using Finset.induction_on with
  | empty => intro R _ y _; simp
  | @insert i s hi ih =>
    intro R hR y hy
    have hiR : i ∉ R := fun h ↦ Finset.disjoint_left.1 hR h (mem_insert_self i s)
    have hRs : Disjoint R s := hR.mono_right (subset_insert i s)
    have hRs' : Disjoint (insert i R) s := disjoint_insert_left.2 ⟨hi, hRs⟩
    have hy' : ∀ t, ∀ j ∈ s, update y i t j = x j := fun t j hj ↦ by
      rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]; exact hy j (mem_insert_of_mem hj)
    have hcu : Continuous (update y i) := continuous_const.update i continuous_id
    have h1 := enorm_le_setLIntegral_Icc_add_one (hd R i hiR y) ((hc _).comp hcu) (y i)
    rw [update_eq_self, hy i (mem_insert_self i s)] at h1
    have hmeas : ∀ U, Measurable fun t ↦
        (∫⋯∫⁻_s, (fun z ↦ ‖D U z‖ₑ)
          ∂(fun i ↦ (volume : Measure ℝ).restrict (Icc (x i) (x i + 1)))) (update y i t) :=
      fun U ↦ ((hm U).lmarginal _).comp (measurable_update y)
    refine h1.trans ?_
    calc ∫⁻ t in Icc (x i) (x i + 1), (‖D R (update y i t)‖ₑ + ‖D (insert i R) (update y i t)‖ₑ)
        ≤ ∫⁻ t in Icc (x i) (x i + 1),
          (∑ T ∈ s.powerset, (∫⋯∫⁻_s, (fun z ↦ ‖D (R ∪ T) z‖ₑ)
              ∂(fun i ↦ (volume : Measure ℝ).restrict (Icc (x i) (x i + 1)))) (update y i t) +
          ∑ T ∈ s.powerset, (∫⋯∫⁻_s, (fun z ↦ ‖D (insert i R ∪ T) z‖ₑ)
              ∂(fun i ↦ (volume : Measure ℝ).restrict (Icc (x i) (x i + 1)))) (update y i t)) :=
          lintegral_mono fun t ↦
            add_le_add (ih R hRs _ (hy' t)) (ih (insert i R) hRs' _ (hy' t))
      _ = _ := by
        rw [lintegral_add_left (Finset.measurable_sum _ fun T _ ↦ hmeas _),
          lintegral_finsetSum _ fun T _ ↦ hmeas _, lintegral_finsetSum _ fun T _ ↦ hmeas _,
          Finset.sum_powerset_insert hi]
        congr 1
        · refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [lmarginal_insert _ (hm _) hi]
        · refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [lmarginal_insert _ (hm _) hi, Finset.insert_union, Finset.union_insert]

/-- **The unit-cube bound for a family of mixed derivatives.** If the functions `D T`
(`T ⊆ ι`) are continuous and `∂ᵢ D_T = D_{T ∪ {i}}` for `i ∉ T`, then
`‖D_∅(x)‖ ≤ Σ_T ∫_{x + [0,1]^ι} ‖D_T‖`. -/
theorem enorm_le_sum_setLIntegral_Icc_of_family [CompleteSpace F] (D : Finset ι → (ι → ℝ) → F)
    (hc : ∀ T, Continuous (D T))
    (hd : ∀ T i, i ∉ T → ∀ (y : ι → ℝ) (t : ℝ),
      HasDerivAt (fun s ↦ D T (update y i s)) (D (insert i T) (update y i t)) t)
    (x : ι → ℝ) :
    ‖D ∅ x‖ₑ ≤ ∑ T : Finset ι, ∫⁻ y in Icc x (x + 1), ‖D T y‖ₑ := by
  have h := enorm_le_sum_lmarginal D hc hd x univ ∅ (Finset.disjoint_empty_left _) x
    (fun _ _ ↦ rfl)
  simpa [lmarginal_univ, pi_restrict_Icc_add_one] using h

/-! ### Mixed derivatives as iterated derivatives -/

/-- Mixed derivatives do not depend on the enumeration of the coordinates: for an injective
`s : Fin n → ι` with range `T`, `D^n u y (e_{s 0}, …) = D^{|T|} u y (e_T)` (`e_T` listed by
`T.equivFin`). -/
theorem iteratedFDeriv_apply_single_eq_of_range_eq {u : (ι → ℝ) → F} (hu : ContDiff ℝ ∞ u)
    {n : ℕ} {s : Fin n → ι} (hs : Injective s) {T : Finset ι} (hT : range s = T)
    (y : ι → ℝ) :
    iteratedFDeriv ℝ n u y (fun k ↦ Pi.single (s k) (1 : ℝ)) =
      iteratedFDeriv ℝ #T u y (fun k ↦ Pi.single (T.equivFin.symm k : ι) (1 : ℝ)) := by
  have hmem : ∀ k, s k ∈ T := fun k ↦ by
    rw [← Finset.mem_coe, ← hT]
    exact mem_range_self k
  have hn : n = #T := by
    have : Finset.univ.image s = T := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rw [← Finset.mem_coe, ← hT, Set.mem_range]
    rw [← this, Finset.card_image_of_injective _ hs, card_univ, Fintype.card_fin]
  subst hn
  let σ : Fin #T → Fin #T := fun k ↦ T.equivFin ⟨s k, hmem k⟩
  have hσ : Injective σ := fun a b hab ↦ hs (by
    simpa using congrArg Subtype.val (T.equivFin.injective hab))
  let e : Equiv.Perm (Fin #T) := Equiv.ofBijective σ hσ.bijective_of_finite
  have he : (fun k ↦ Pi.single (s k) (1 : ℝ)) =
      (fun k ↦ Pi.single (T.equivFin.symm k : ι) (1 : ℝ)) ∘ e := by
    funext k
    simp [e, σ]
  rw [he, iteratedFDeriv_comp_perm_of_contDiff (hu.contDiffAt.of_le (mod_cast le_top))]

/-- The mixed derivatives `∂_T u = D^{|T|} u (e_T)` satisfy `∂ᵢ ∂_T u = ∂_{T ∪ {i}} u` for
`i ∉ T`. -/
theorem hasDerivAt_iteratedFDeriv_apply_single_update {u : (ι → ℝ) → F} (hu : ContDiff ℝ ∞ u)
    {T : Finset ι} {i : ι} (hi : i ∉ T) (y : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun r ↦ iteratedFDeriv ℝ #T u (update y i r)
        (fun k ↦ Pi.single (T.equivFin.symm k : ι) (1 : ℝ)))
      (iteratedFDeriv ℝ #(insert i T) u (update y i t)
        (fun k ↦ Pi.single ((insert i T).equivFin.symm k : ι) (1 : ℝ))) t := by
  set sT : Fin #T → ι := fun k ↦ (T.equivFin.symm k : ι)
  have hD := ((contDiff_iteratedFDeriv_apply hu #T fun k ↦ Pi.single (sT k) (1 : ℝ))
    |>.differentiable (by simp) (update y i t)).hasFDerivAt
  have h := hD.comp_hasDerivAt t (hasDerivAt_update y i t)
  have hsT : Injective sT := Subtype.val_injective.comp T.equivFin.symm.injective
  have hrange : range sT = T := by
    simp only [sT]
    rw [← comp_def Subtype.val T.equivFin.symm, T.equivFin.symm.surjective.range_comp,
      Subtype.range_coe]
  have hcons : Injective (Fin.cons i sT : Fin (#T + 1) → ι) :=
    Fin.cons_injective_iff.2 ⟨by rw [hrange]; exact hi, hsT⟩
  have hrange' : range (Fin.cons i sT : Fin (#T + 1) → ι) = ↑(insert i T) := by
    rw [Fin.range_cons, hrange, Finset.coe_insert]
  have key : fderiv ℝ (fun z ↦ iteratedFDeriv ℝ #T u z fun k ↦ Pi.single (sT k) (1 : ℝ))
      (update y i t) (Pi.single i 1) =
        iteratedFDeriv ℝ (#T + 1) u (update y i t)
          (fun k ↦ Pi.single ((Fin.cons i sT : Fin (#T + 1) → ι) k) 1) := by
    rw [← iteratedFDeriv_succ_apply_cons
      (hu.differentiable_iteratedFDeriv (mod_cast WithTop.coe_lt_top _) _)]
    congr 1
    funext k
    refine Fin.cases ?_ (fun k ↦ ?_) k <;> simp
  rw [← iteratedFDeriv_apply_single_eq_of_range_eq hu hcons hrange', ← key]
  exact h

/-- **The unit-cube bound** `‖u x‖ ≤ Σ_{T ⊆ ι} ∫_{x + [0,1]^ι} ‖∂_T u‖` for `u` of class `C^∞`
on `ι → ℝ`, with `∂_T u = D^{|T|} u (e_T)` the mixed derivative in the coordinates of `T`. -/
theorem enorm_le_sum_setLIntegral_Icc_iteratedFDeriv [CompleteSpace F] {u : (ι → ℝ) → F}
    (hu : ContDiff ℝ ∞ u) (x : ι → ℝ) :
    ‖u x‖ₑ ≤ ∑ T : Finset ι, ∫⁻ y in Icc x (x + 1),
      ‖iteratedFDeriv ℝ #T u y (fun k ↦ Pi.single (T.equivFin.symm k : ι) (1 : ℝ))‖ₑ := by
  have h := enorm_le_sum_setLIntegral_Icc_of_family
    (fun T y ↦ iteratedFDeriv ℝ #T u y (fun k ↦ Pi.single (T.equivFin.symm k : ι) (1 : ℝ)))
    (fun T ↦ (contDiff_iteratedFDeriv_apply hu _ _).continuous)
    (fun _ _ hi ↦ hasDerivAt_iteratedFDeriv_apply_single_update hu hi) x
  have h0 : iteratedFDeriv ℝ #(∅ : Finset ι) u x
      (fun k ↦ Pi.single ((∅ : Finset ι).equivFin.symm k : ι) (1 : ℝ)) = u x :=
    iteratedFDeriv_zero_apply _
  rwa [h0] at h

/-- **The unit-cube bound on `EuclideanSpace ℝ ι`**: `‖u x‖ ≤ Σ_{T ⊆ ι} ∫_{x + [0,1]^ι} ‖∂_T u‖`
for `u` of class `C^∞`, with `∂_T u = D^{|T|} u (e_T)`, `e_i = EuclideanSpace.single i 1`. -/
theorem enorm_le_sum_setLIntegral_iteratedFDeriv_euclideanSpace [CompleteSpace F]
    {u : EuclideanSpace ℝ ι → F} (hu : ContDiff ℝ ∞ u) (x : EuclideanSpace ℝ ι) :
    ‖u x‖ₑ ≤ ∑ T : Finset ι, ∫⁻ y in {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Icc (x i) (x i + 1)},
      ‖iteratedFDeriv ℝ #T u y
        (fun k ↦ EuclideanSpace.single (T.equivFin.symm k : ι) (1 : ℝ))‖ₑ := by
  let L : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι)
  have hL : ∀ y, L y = WithLp.toLp 2 y := fun _ ↦ rfl
  have h := enorm_le_sum_setLIntegral_Icc_iteratedFDeriv (hu.comp L.contDiff) (WithLp.ofLp x)
  have hder : ∀ (T : Finset ι) (y : ι → ℝ),
      iteratedFDeriv ℝ #T (u ∘ L) y (fun k ↦ Pi.single (T.equivFin.symm k : ι) (1 : ℝ)) =
        iteratedFDeriv ℝ #T u (WithLp.toLp 2 y)
          (fun k ↦ EuclideanSpace.single (T.equivFin.symm k : ι) (1 : ℝ)) := by
    intro T y
    rw [L.iteratedFDeriv_comp_right hu y (by exact_mod_cast le_top)]
    rfl
  simp only [hder, comp_apply, hL, WithLp.toLp_ofLp] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun T _ ↦ ?_))
  have hpre : {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Icc (x i) (x i + 1)} =
      WithLp.ofLp ⁻¹' Icc (WithLp.ofLp x) (WithLp.ofLp x + 1) := by
    ext y
    simp [Pi.le_def, forall_and]
  rw [hpre, ← (PiLp.volume_preserving_ofLp ι).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding]

/-! ### The `L²` version -/

/-- **Cauchy–Schwarz for a measure of mass at most one**: `∫ f ≤ (∫ f²)^{1/2}`. -/
theorem lintegral_le_sqrt_lintegral_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (hν : ν univ ≤ 1) {f : α → ℝ≥0∞} (hf : AEMeasurable f ν) :
    ∫⁻ y, f y ∂ν ≤ (∫⁻ y, f y ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf
    (g := fun _ ↦ 1) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, lintegral_const, one_pow, one_mul,
    ENNReal.rpow_two] at h
  refine h.trans ?_
  calc (∫⁻ y, f y ^ 2 ∂ν) ^ (1 / 2 : ℝ) * ν univ ^ (1 / 2 : ℝ)
      ≤ (∫⁻ y, f y ^ 2 ∂ν) ^ (1 / 2 : ℝ) * 1 := by
        gcongr
        exact ENNReal.rpow_le_one hν (by norm_num)
    _ = _ := mul_one _

/-- **The weighted `L²` unit-cube bound.** If `W(x) ≤ K W(y)` on the cube `x + [0,1]^ι`, then
`W(x) ‖u(x)‖ ≤ K Σ_{T ⊆ ι} (∫_{x + [0,1]^ι} (W ‖∂_T u‖)²)^{1/2}`. -/
theorem mul_enorm_le_sum_sqrt_setLIntegral_Icc_iteratedFDeriv [CompleteSpace F]
    {u : (ι → ℝ) → F} (hu : ContDiff ℝ ∞ u) {W : (ι → ℝ) → ℝ≥0∞} (hW : Measurable W)
    {K : ℝ≥0∞} (x : ι → ℝ) (hK : ∀ y ∈ Icc x (x + 1), W x ≤ K * W y) :
    W x * ‖u x‖ₑ ≤ K * ∑ T : Finset ι, (∫⁻ y in Icc x (x + 1), (W y *
      ‖iteratedFDeriv ℝ #T u y (fun k ↦ Pi.single (T.equivFin.symm k : ι) (1 : ℝ))‖ₑ) ^ 2) ^
        (1 / 2 : ℝ) := by
  set P : Finset ι → (ι → ℝ) → ℝ≥0∞ := fun T y ↦
    ‖iteratedFDeriv ℝ #T u y (fun k ↦ Pi.single (T.equivFin.symm k : ι) (1 : ℝ))‖ₑ
  have hm : ∀ T, Measurable (P T) := fun T ↦
    (contDiff_iteratedFDeriv_apply hu _ _).continuous.eNorm.measurable
  have hvol : (volume.restrict (Icc x (x + 1))) univ ≤ 1 := by
    rw [Measure.restrict_apply_univ, volume_Icc_add_one]
  calc W x * ‖u x‖ₑ ≤ W x * ∑ T : Finset ι, ∫⁻ y in Icc x (x + 1), P T y := by
        gcongr; exact enorm_le_sum_setLIntegral_Icc_iteratedFDeriv hu x
    _ = ∑ T : Finset ι, ∫⁻ y in Icc x (x + 1), W x * P T y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun T _ ↦ (lintegral_const_mul _ (hm T)).symm
    _ ≤ ∑ T : Finset ι, ∫⁻ y in Icc x (x + 1), K * (W y * P T y) := by
        refine Finset.sum_le_sum fun T _ ↦ setLIntegral_mono' measurableSet_Icc ?_
        intro y hy
        rw [← mul_assoc]; gcongr; exact hK y hy
    _ = K * ∑ T : Finset ι, ∫⁻ y in Icc x (x + 1), W y * P T y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun T _ ↦ lintegral_const_mul _ (hW.mul (hm T))
    _ ≤ _ := by
        gcongr with T
        exact lintegral_le_sqrt_lintegral_sq hvol (hW.mul (hm T)).aemeasurable

/-! ### From coordinate derivatives to `iteratedFDeriv` -/

/-- The norm of a multilinear map on `EuclideanSpace ℝ ι` is at most the sum of the norms of its
values on tuples of standard basis vectors. -/
theorem _root_.ContinuousMultilinearMap.norm_le_sum_norm_apply_single {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ EuclideanSpace ℝ ι) F) :
    ‖M‖ ≤ ∑ r : Fin n → ι, ‖M fun k ↦ EuclideanSpace.single (r k) 1‖ := by
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hv : v = fun k ↦ ∑ j, v k j • EuclideanSpace.single j (1 : ℝ) := funext fun k ↦ by
    simpa using ((EuclideanSpace.basisFun ι ℝ).sum_repr (v k)).symm
  calc ‖M v‖ = ‖M fun k ↦ ∑ j, v k j • EuclideanSpace.single j (1 : ℝ)‖ := by rw [← hv]
    _ = ‖∑ r : Fin n → ι, (∏ k, v k (r k)) • M fun k ↦ EuclideanSpace.single (r k) 1‖ := by
        rw [M.map_sum]; simp_rw [M.map_smul_univ]
    _ ≤ ∑ r : Fin n → ι, (∏ k, ‖v k‖) * ‖M fun k ↦ EuclideanSpace.single (r k) 1‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [norm_smul, norm_prod]
        gcongr with k
        exact PiLp.norm_apply_le (v k) (r k)
    _ = _ := by rw [Finset.sum_mul]; simp_rw [mul_comm]

end PDEResLib
