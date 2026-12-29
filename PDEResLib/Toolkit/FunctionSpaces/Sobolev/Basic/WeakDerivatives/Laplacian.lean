import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The weak Laplacian `Δu = Σᵢ ∂ᵢᵢu` on `W^{k+2,p}(Ω)`

Let `E` be a finite-dimensional real inner-product space, `μ` a measure on `E`, `Ω : Opens E` and
`F` a real Banach space. The weak Laplacian of `f : E → F` is the trace of its second weak
differential,

`Δf(x) = Σᵢ D²f(x)(bᵢ, bᵢ)`,

for any orthonormal basis `(bᵢ)` of `E`. For `u ∈ W^{k+2,p}(Ω; F)` it lies in `W^{k,p}(Ω; F)`, and
`‖Δu‖_{W^{k,p}} ≤ n ‖u‖_{W^{k+2,p}}`, `n = dim E`.

## Main definitions

* `PDEResLib.traceTwo E F : (E [×2]→L[ℝ] F) →L[ℝ] F`: the trace `A ↦ Σᵢ A(bᵢ, bᵢ)` of a
  continuous bilinear map (`b = stdOrthonormalBasis ℝ E`).
* `PDEResLib.weakLaplacian μ Ω f : E → F`: `x ↦ traceTwo (D²f(x))`, with `D²f` the chosen second
  weak differential `weakIteratedFDeriv μ Ω 2 f`.
* `PDEResLib.WkpSpace.laplacian : W^{k+2,p}(Ω; F) →L[ℝ] W^{k,p}(Ω; F)`.

## Main results

* `traceTwo_eq_sum`: the trace in any orthonormal basis; `norm_traceTwo_le`: `‖traceTwo‖ ≤ n`;
  `laplacian_eq_traceTwo`: Mathlib's Laplacian `Δ f x` is `traceTwo (D²f(x))`.
* `weakLaplacian_eq_sum`: `Δf(x) = Σᵢ D²f(x)(vᵢ, vᵢ)` for every orthonormal basis `v`;
  `weakLaplacian_congr_ae`; `weakLaplacian_ae_eq_laplacian`: for `f ∈ C²(Ω)` the weak Laplacian
  is Mathlib's Laplacian, a.e. on `Ω`.
* `MemWkp.weakLaplacian_memWkp`: `u ∈ W^{k+2,p}(Ω) → Δu ∈ W^{k,p}(Ω)`;
  `MemWkp.weakLaplacian_add`, `MemWkp.weakLaplacian_sub`, `MemWkp.weakLaplacian_const_smul`
  (a.e. on `Ω`); `MemWkp.homogeneousWkpENorm_weakLaplacian_le`:
  `|Δu|_{Ẇ^{i,p}} ≤ n |u|_{Ẇ^{i+2,p}}` for `i ≤ k`.
* `WkpSpace.coeFn_laplacian`, `WkpSpace.norm_laplacian_apply_le`
  (`‖Δu‖_{W^{k,p}} ≤ n ‖u‖_{W^{k+2,p}}`, all `1 ≤ p ≤ ∞`) and `WkpSpace.norm_laplacian_le`.
-/

open MeasureTheory TopologicalSpace Filter InnerProductSpace TensorProduct
open scoped ENNReal NNReal ContDiff Laplacian

noncomputable section

namespace PDEResLib

/-! ### The trace of a bilinear map -/

section Trace

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **trace** `A ↦ Σᵢ A(bᵢ, bᵢ)` of a continuous bilinear map `A : E [×2]→L[ℝ] F`, in the
standard orthonormal basis `b` of `E`; it does not depend on the orthonormal basis
(`traceTwo_eq_sum`). -/
def traceTwo : (E [×2]→L[ℝ] F) →L[ℝ] F :=
  ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) F
    ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]

variable {E F}

/-- The trace of a bilinear form in the standard orthonormal basis. -/
theorem traceTwo_apply (A : E [×2]→L[ℝ] F) :
    traceTwo E F A = ∑ i, A ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i] := by
  simp [traceTwo]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Replacing the first entry of a pair. -/
private theorem update_vecCons_zero {α : Type*} (x y z : α) :
    Function.update ![x, y] 0 z = ![z, y] := by
  ext i; fin_cases i <;> rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Replacing the second entry of a pair. -/
private theorem update_vecCons_one {α : Type*} (x y z : α) :
    Function.update ![x, y] 1 z = ![x, z] := by
  ext i; fin_cases i <;> rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A continuous bilinear map `E [×2]→L[ℝ] F` as a bilinear map `E →ₗ E →ₗ F`. -/
private def toBilin (A : E [×2]→L[ℝ] F) : E →ₗ[ℝ] E →ₗ[ℝ] F :=
  LinearMap.mk₂ ℝ (fun x y ↦ A ![x, y])
    (fun x x' y ↦ by simpa only [update_vecCons_zero] using A.map_update_add ![x, y] 0 x x')
    (fun c x y ↦ by simpa only [update_vecCons_zero] using A.map_update_smul ![x, y] 0 c x)
    (fun x y y' ↦ by simpa only [update_vecCons_one] using A.map_update_add ![x, y] 1 y y')
    (fun c x y ↦ by simpa only [update_vecCons_one] using A.map_update_smul ![x, y] 1 c y)

/-- The trace in any orthonormal basis is the value on the canonical covariant tensor, so it does
not depend on the basis. -/
private theorem sum_apply_eq_lift {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (A : E [×2]→L[ℝ] F) :
    ∑ i, A ![v i, v i] = lift (toBilin A) (canonicalCovariantTensor E) := by
  simp [canonicalCovariantTensor_eq_sum E v, toBilin]

/-- **The trace does not depend on the orthonormal basis**: `traceTwo A = Σᵢ A(vᵢ, vᵢ)` for every
orthonormal basis `v` of `E`. -/
theorem traceTwo_eq_sum {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (A : E [×2]→L[ℝ] F) : traceTwo E F A = ∑ i, A ![v i, v i] := by
  rw [traceTwo_apply, sum_apply_eq_lift, sum_apply_eq_lift]

omit [FiniteDimensional ℝ E] in
/-- `|Σᵢ A(vᵢ, vᵢ)| ≤ n ‖A‖` for an orthonormal family indexed by a type with `n` elements. -/
theorem norm_sum_apply_le {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (A : E [×2]→L[ℝ] F) : ‖∑ i, A ![v i, v i]‖ ≤ Fintype.card ι * ‖A‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖A ![v i, v i]‖ ≤ ∑ _i : ι, ‖A‖ := Finset.sum_le_sum fun i _ ↦ by
        refine (A.le_opNorm _).trans (le_of_eq ?_)
        simp [Fin.prod_univ_two, v.orthonormal.1 i]
    _ = Fintype.card ι * ‖A‖ := by simp [Finset.card_univ]

variable (E F) in
/-- `‖traceTwo‖ ≤ n = dim E`. -/
theorem norm_traceTwo_le : ‖traceTwo E F‖ ≤ Module.finrank ℝ E := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun A ↦ ?_
  rw [traceTwo_apply]
  refine (norm_sum_apply_le _ A).trans (le_of_eq ?_)
  rw [Fintype.card_fin]

/-- **Mathlib's Laplacian is the trace of the second differential**: `Δf(x) = traceTwo (D²f(x))`. -/
theorem laplacian_eq_traceTwo (f : E → F) (x : E) :
    Δ f x = traceTwo E F (iteratedFDeriv ℝ 2 f x) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, traceTwo_apply]

end Trace

/-! ### The weak Laplacian -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {k i : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f g : E → F}

variable (μ Ω) in
/-- The **weak Laplacian** `Δf(x) = Σᵢ D²f(x)(bᵢ, bᵢ)` of `f` on `Ω`: the trace of the chosen
second weak differential `weakIteratedFDeriv μ Ω 2 f` (meaningful when `f` has weak differentials
up to order `2` on `Ω`). -/
def weakLaplacian (f : E → F) : E → F :=
  fun x ↦ traceTwo E F (weakIteratedFDeriv μ Ω 2 f x)

omit [BorelSpace E] in
/-- The weak Laplacian is the trace of the second weak derivative. -/
theorem weakLaplacian_apply (f : E → F) (x : E) :
    weakLaplacian μ Ω f x = traceTwo E F (weakIteratedFDeriv μ Ω 2 f x) := rfl

omit [BorelSpace E] in
/-- The weak Laplacian in any orthonormal basis: `Δf(x) = Σᵢ D²f(x)(vᵢ, vᵢ)`. -/
theorem weakLaplacian_eq_sum {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E) (f : E → F) :
    weakLaplacian μ Ω f = fun x ↦ ∑ i, weakIteratedFDeriv μ Ω 2 f x ![v i, v i] := by
  funext x
  exact traceTwo_eq_sum v _

/-- The weak Laplacian only depends on the a.e. class of `f` on `Ω`. -/
theorem weakLaplacian_congr_ae (hfg : f =ᵐ[μ.restrict Ω] g) :
    weakLaplacian μ Ω f =ᵐ[μ.restrict Ω] weakLaplacian μ Ω g := by
  filter_upwards [weakIteratedFDeriv_congr_ae (j := 2) hfg] with x hx
  simp only [weakLaplacian_apply, hx]

/-- **Consistency**: for `f ∈ C²(Ω)`, the weak Laplacian is Mathlib's Laplacian, a.e. on `Ω`. -/
theorem weakLaplacian_ae_eq_laplacian [μ.IsAddHaarMeasure] (hf : ContDiffOn ℝ 2 f Ω) :
    weakLaplacian μ Ω f =ᵐ[μ.restrict Ω] Δ f := by
  filter_upwards [weakIteratedFDeriv_ae_eq_iteratedFDeriv (μ := μ) hf le_rfl] with x hx
  rw [weakLaplacian_apply, hx, laplacian_eq_traceTwo]

namespace MemWkp

/-- **The weak Laplacian of a `W^{k+2,p}` function is in `W^{k,p}`.** -/
theorem weakLaplacian_memWkp (h : MemWkp μ Ω p (k + 2) f) :
    MemWkp μ Ω p k (weakLaplacian μ Ω f) :=
  (h.weakIteratedFDeriv_memWkp (j := 2) (k := k) (by omega)).continuousLinearMap_comp
    (traceTwo E F)

/-- The weak Laplacian is additive on `W^{2,p}`. -/
theorem weakLaplacian_add (hf : MemWkp μ Ω p 2 f) (hg : MemWkp μ Ω p 2 g) :
    weakLaplacian μ Ω (f + g) =ᵐ[μ.restrict Ω] weakLaplacian μ Ω f + weakLaplacian μ Ω g := by
  filter_upwards [hf.weakIteratedFDeriv_add hg le_rfl] with x hx
  simp only [weakLaplacian_apply, Pi.add_apply, hx, map_add]

/-- The weak Laplacian of a difference of `W^{2,p}` functions. -/
theorem weakLaplacian_sub (hf : MemWkp μ Ω p 2 f) (hg : MemWkp μ Ω p 2 g) :
    weakLaplacian μ Ω (f - g) =ᵐ[μ.restrict Ω] weakLaplacian μ Ω f - weakLaplacian μ Ω g := by
  filter_upwards [hf.weakIteratedFDeriv_sub hg le_rfl] with x hx
  simp only [weakLaplacian_apply, Pi.sub_apply, hx, map_sub]

/-- A constant factor comes out of the weak Laplacian. -/
theorem weakLaplacian_const_smul (c : ℝ) (hf : MemWkp μ Ω p 2 f) :
    weakLaplacian μ Ω (c • f) =ᵐ[μ.restrict Ω] c • weakLaplacian μ Ω f := by
  filter_upwards [hf.weakIteratedFDeriv_const_smul c le_rfl] with x hx
  simp only [weakLaplacian_apply, Pi.smul_apply, hx, map_smul]

/-- **Seminorm bound**: `|Δu|_{Ẇ^{i,p}(Ω)} ≤ n |u|_{Ẇ^{i+2,p}(Ω)}` for `u ∈ W^{k+2,p}(Ω)`, `i ≤ k`,
`n = dim E`. -/
theorem homogeneousWkpENorm_weakLaplacian_le (h : MemWkp μ Ω p (k + 2) f) (hi : i ≤ k) :
    homogeneousWkpENorm μ Ω p i (weakLaplacian μ Ω f) ≤
      Module.finrank ℝ E * homogeneousWkpENorm μ Ω p (i + 2) f := by
  have hD := (h.weakIteratedFDeriv_memWkp (j := 2) (k := k) (by omega)).hasWeakFTaylorSeriesUpTo
  calc homogeneousWkpENorm μ Ω p i (weakLaplacian μ Ω f)
      ≤ ‖traceTwo E F‖ₑ * homogeneousWkpENorm μ Ω p i (weakIteratedFDeriv μ Ω 2 f) :=
        (hD.of_le hi).homogeneousWkpENorm_continuousLinearMap_comp_le (traceTwo E F)
    _ ≤ Module.finrank ℝ E * homogeneousWkpENorm μ Ω p (i + 2) f := by
        gcongr
        · rw [← ofReal_norm, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (norm_traceTwo_le E F)
        · exact h.homogeneousWkpENorm_weakIteratedFDeriv_le (by omega) hi

end MemWkp

/-! ### The Laplacian on the bundled spaces -/

namespace WkpSpace

variable [Fact (1 ≤ p)]

/-- If `|v|_{Ẇ^{i,p}} ≤ c |u|_{Ẇ^{i+2,p}}` for all `i ≤ k`, then
`‖v‖_{W^{k,p}} ≤ c ‖u‖_{W^{k+2,p}}`. -/
private theorem norm_le_mul_of_homogeneousWkpENorm_le (v : WkpSpace μ Ω p k F)
    (u : WkpSpace μ Ω p (k + 2) F) (c : ℝ≥0)
    (h : ∀ i ≤ k, homogeneousWkpENorm μ Ω p i v ≤ c * homogeneousWkpENorm μ Ω p (i + 2) u) :
    ‖v‖ ≤ c * ‖u‖ := by
  have hd : ∀ i (hi : i ≤ k), ‖derivLp i hi v‖ ≤ c * ‖derivLp (i + 2) (by omega) u‖ :=
    fun i hi ↦ by
      have := h i hi
      rw [homogeneousWkpENorm_eq_enorm_derivLp v hi,
        homogeneousWkpENorm_eq_enorm_derivLp u (by omega : i + 2 ≤ k + 2)] at this
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul c.coe_nonneg] at this
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [norm_eq_iSup]
    exact ciSup_le fun i ↦ (hd i _).trans
      (mul_le_mul_of_nonneg_left (norm_derivLp_le _ _ u) c.coe_nonneg)
  · have hq0 : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [norm_eq_sum hp, norm_eq_sum hp]
    set a : Fin (k + 3) → ℝ := fun m ↦ ‖derivLp m (Nat.lt_succ_iff.1 m.isLt) u‖ ^ p.toReal
    have ha : ∀ m, 0 ≤ a m := fun m ↦ by positivity
    calc (∑ i : Fin (k + 1), ‖derivLp i (Nat.lt_succ_iff.1 i.isLt) v‖ ^ p.toReal) ^
          (1 / p.toReal)
        ≤ (∑ i : Fin (k + 1), (c : ℝ) ^ p.toReal * a i.succ.succ) ^ (1 / p.toReal) := by
          refine Real.rpow_le_rpow (by positivity) (Finset.sum_le_sum fun i _ ↦ ?_)
            (by positivity)
          exact (Real.rpow_le_rpow (norm_nonneg _) (hd i _) hq0.le).trans_eq
            (Real.mul_rpow c.coe_nonneg (norm_nonneg _))
      _ = c * (∑ i : Fin (k + 1), a i.succ.succ) ^ (1 / p.toReal) := by
          rw [← Finset.mul_sum, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul c.coe_nonneg, mul_one_div_cancel hq0.ne', Real.rpow_one]
      _ ≤ c * (∑ m : Fin (k + 3), a m) ^ (1 / p.toReal) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_
            (by positivity)) c.coe_nonneg
          rw [Fin.sum_univ_succ (n := k + 2), Fin.sum_univ_succ (n := k + 1)]
          exact le_add_of_nonneg_of_le (ha _) (le_add_of_nonneg_left (ha _))

/-- **Norm bound for the weak Laplacian**: `‖Δu‖_{W^{k,p}(Ω)} ≤ n ‖u‖_{W^{k+2,p}(Ω)}`. -/
theorem norm_ofMemWkp_weakLaplacian_le (u : WkpSpace μ Ω p (k + 2) F) :
    ‖ofMemWkp u.memWkp.weakLaplacian_memWkp‖ ≤ Module.finrank ℝ E * ‖u‖ :=
  norm_le_mul_of_homogeneousWkpENorm_le _ u ⟨Module.finrank ℝ E, Nat.cast_nonneg _⟩
    fun i hi ↦ by
      rw [homogeneousWkpENorm_congr_ae (coeFn_ofMemWkp _)]
      exact_mod_cast u.memWkp.homogeneousWkpENorm_weakLaplacian_le hi

variable (μ Ω p k F) in
/-- The **Laplacian** `Δ : W^{k+2,p}(Ω; F) →L[ℝ] W^{k,p}(Ω; F)`, `u ↦ Σᵢ ∂ᵢᵢu`. -/
def laplacian : WkpSpace μ Ω p (k + 2) F →L[ℝ] WkpSpace μ Ω p k F :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ofMemWkp u.memWkp.weakLaplacian_memWkp
      map_add' := fun u v ↦ by
        refine ext (Lp.ext ?_)
        change (ofMemWkp _ : E → F) =ᵐ[μ.restrict Ω] ⇑(ofMemWkp _ + ofMemWkp _ :
          WkpSpace μ Ω p k F)
        filter_upwards [coeFn_ofMemWkp (u + v).memWkp.weakLaplacian_memWkp,
          coeFn_ofMemWkp u.memWkp.weakLaplacian_memWkp,
          coeFn_ofMemWkp v.memWkp.weakLaplacian_memWkp,
          Lp.coeFn_add (ofMemWkp u.memWkp.weakLaplacian_memWkp).toLp
            (ofMemWkp v.memWkp.weakLaplacian_memWkp).toLp,
          weakLaplacian_congr_ae (μ := μ) (Ω := Ω) (Lp.coeFn_add u.toLp v.toLp),
          (u.memWkp.of_le (by omega : 2 ≤ k + 2)).weakLaplacian_add
            (v.memWkp.of_le (by omega : 2 ≤ k + 2))] with x h1 h2 h3 h4 h5 h6
        rw [h1]
        change _ = ⇑((ofMemWkp u.memWkp.weakLaplacian_memWkp).toLp +
          (ofMemWkp v.memWkp.weakLaplacian_memWkp).toLp : Lp F p (μ.restrict Ω)) x
        rw [h4, Pi.add_apply, h2, h3]
        change weakLaplacian μ Ω (⇑(u.toLp + v.toLp)) x = _
        rw [h5, h6]
        rfl
      map_smul' := fun c u ↦ by
        refine ext (Lp.ext ?_)
        change (ofMemWkp _ : E → F) =ᵐ[μ.restrict Ω] ⇑(c • ofMemWkp _ : WkpSpace μ Ω p k F)
        filter_upwards [coeFn_ofMemWkp (c • u).memWkp.weakLaplacian_memWkp,
          coeFn_ofMemWkp u.memWkp.weakLaplacian_memWkp,
          Lp.coeFn_smul c (ofMemWkp u.memWkp.weakLaplacian_memWkp).toLp,
          weakLaplacian_congr_ae (μ := μ) (Ω := Ω) (Lp.coeFn_smul c u.toLp),
          (u.memWkp.of_le (by omega : 2 ≤ k + 2)).weakLaplacian_const_smul c]
          with x h1 h2 h3 h4 h5
        rw [h1]
        change _ = ⇑(c • (ofMemWkp u.memWkp.weakLaplacian_memWkp).toLp :
          Lp F p (μ.restrict Ω)) x
        rw [h3, Pi.smul_apply, h2]
        change weakLaplacian μ Ω (⇑(c • u.toLp)) x = _
        rw [h4, h5]
        rfl }
    (Module.finrank ℝ E) norm_ofMemWkp_weakLaplacian_le

/-- `Δu = Σᵢ ∂ᵢᵢu` a.e. on `Ω`. -/
theorem coeFn_laplacian (u : WkpSpace μ Ω p (k + 2) F) :
    (laplacian μ Ω p k F u : E → F) =ᵐ[μ.restrict Ω] weakLaplacian μ Ω u :=
  coeFn_ofMemWkp u.memWkp.weakLaplacian_memWkp

/-- **Norm bound**: `‖Δu‖_{W^{k,p}(Ω)} ≤ n ‖u‖_{W^{k+2,p}(Ω)}`, `n = dim E`, for all
`1 ≤ p ≤ ∞`. -/
theorem norm_laplacian_apply_le (u : WkpSpace μ Ω p (k + 2) F) :
    ‖laplacian μ Ω p k F u‖ ≤ Module.finrank ℝ E * ‖u‖ :=
  norm_ofMemWkp_weakLaplacian_le u

/-- The Laplacian on Sobolev spaces has norm at most the dimension of the space. -/
theorem norm_laplacian_le : ‖laplacian μ Ω p k F‖ ≤ Module.finrank ℝ E :=
  LinearMap.mkContinuous_norm_le _ (Nat.cast_nonneg _) _

end WkpSpace

end PDEResLib
