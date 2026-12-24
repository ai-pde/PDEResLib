import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResLib.Toolkit.Calculus.ConvexRightDerivative.Library.ConvexRightDerivative

/-!
# Calculus in `W^{1,p}(U)`: truncations, compositions, multipliers, function-level weak derivatives

Additions to the Sobolev layer (`WkpU`, `WkpU0`, `H1U0`), on open `U ⊆ Fin d → ℝ`:

* `Sobolev.truncElem hb u k` — the truncation `(u − k)₊ ∈ W^{1,p}(U)` (`U` bounded), with the chain
  rule `weakDeriv_truncElem_ae` and `truncElem_mem_WkpU0`;
* chain rules: `exists_comp_elem_of_integral_identity`, `exists_c1Comp_mem_WkpU0`,
  `exists_convexComp_mem_WkpU0`, `exists_comp_mem_WkpU_of_map_zero` (any open `U`, `F(0) = 0`),
  `exists_comp_mem_WkpU_of_isBounded`; convergence from components `tendsto_of_ae_eq_components`;
* Lipschitz compositions in `Lᵖ` (`memLp_comp_of_map_zero`, `eLpNorm_comp_sub_le`), Evans' formula
  and limit for `posApprox` (`posApprox_eq_ite`, `tendsto_posApprox_nhdsGT`), constants have zero
  weak derivative (`weakDeriv_constClassP_ae`);
* `C¹` multipliers and transfer: `WkpU.integral_mul_fderiv_eq_neg_of_contDiff_one`,
  `exists_c1Mul_mem_WkpU0_of_isOpen`, `exists_c1Mul_mem_WkpU0`, `exists_transfer_mem_WkpU`;
* density `mem_WkpU0_univ` (`W^{1,p}(ℝᵈ) = W₀^{1,p}(ℝᵈ)`, `p < ∞`);
* `Sobolev.gradNormW1` (`|Du|`) and `sum_eLpNorm_weakDeriv_le_gradNormW1`;
* function-level weak derivatives `Sobolev.IsWeakPartialDerivOn` (uniqueness
  `IsWeakPartialDerivOn.ae_eq`, approximation chain rule `isWeakPartialDerivOn_comp_of_tendsto`),
  `Sobolev.IsW1pOn`, the exit `IsW1pOn.exists_WkpU`, and point removability
  `isWeakPartialDerivOn_univ_of_contDiffOn_compl_singleton`;
* the unfolded `W^{1,p}(U)` membership `mem_WkpU_one_iff`, smooth functions in every `Hᵏ(U)`
  (`contClass_mem_WkpU`), weak derivatives of `C¹(Ū')` representatives
  (`weakDeriv_ae_eq_fderiv_of_contDiffOn_closure`), componentwise density of `C_c^∞` in `H¹(ℝᵈ)`
  (`exists_Cc_tendsto_H1_univ`);
* weak derivatives of `C¹(U)` representatives (`weakDeriv_ae_eq_fderiv_of_ae_eq_contDiffOn`);
  `Sobolev.IsW1pLoc p U u g` (`u ∈ W^{1,p}_loc(U)` with weak gradient `g`) and its cutoff exit
  `IsW1pLoc.exists_cutoffMul_mem_WkpU`; the test functions `G(v) φ`
  (`exists_compMul_mem_WkpU`, `mem_WkpU0_of_ae_eq_mul_Cc`, `ae_nonneg_of_ae_eq_compMul`); and
  `exists_lipschitz_reduction` (a convex `Φ` agrees with a convex Lipschitz `F`, with its right
  derivative, on the range of an essentially bounded `u`).

Adapted from the reference snapshot (sources cited per declaration).
-/

namespace Library

/-! ## L26: Calculus in `W^{1,p}(U)`: truncations, chain rules, `C¹` multipliers, density in `W^{1,p}(ℝᵈ)`, function-level weak gradients -/

section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}

/-- The **truncation** `(u − k)₊ = max(u − k, 0)` of `u ∈ W^{1,p}(U)`, `U` bounded open, as an
element of `W^{1,p}(U)`.
Encoding: `posPartElem (u − k)` with the constant `k` taken as the Library element
`constClassP hU hb p k` (this is why `U` must be bounded: constants lie in `Lᵖ(U)`); a concrete
element, so consumers can take its weak derivatives `WkpU.weakDeriv (truncElem hb u k) 1 …`
directly. Reference: `Elliptic.truncElem`
(`PDE/Equations/Elliptic/DivergenceForm/DeGiorgiTruncationCaccioppoli.lean`). -/
noncomputable def truncElem [Fact (1 ≤ p)] (hb : Bornology.IsBounded U) (u : WkpU d 1 p U hU)
    (k : ℝ) : WkpU d 1 p U hU :=
  posPartElem (u - constClassP hU hb p k)

/-- **Test functions are dense in `W^{1,p}(ℝᵈ)`** (`1 ≤ p < ∞`): every `u ∈ W^{1,p}(ℝᵈ)` lies in
`W₀^{1,p}(ℝᵈ)`.
Reuse rationale: `W^{1,p}(ℝᵈ) = W₀^{1,p}(ℝᵈ)` is the standard density theorem behind every whole-space Sobolev, Morrey and Gagliardo–Nirenberg inequality (they are proved for test functions and extended by density). -/
theorem mem_WkpU0_univ [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (u : WkpU d 1 p Set.univ isOpen_univ) :
    u ∈ WkpU0 d 1 p Set.univ isOpen_univ := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  obtain ⟨C, hC0, hC⟩ := exists_cutoff_deriv_bound (d := d)
  set R : ℕ → ℝ := fun m => (m : ℝ) + 1 with hR
  have hRpos : ∀ m, 0 < R m := fun m => by positivity
  set ζ : ℕ → (Fin d → ℝ) → ℝ := fun m => cutoff (R m) with hζ
  have hζs : ∀ m, ContDiff ℝ ∞ (ζ m) := fun m => contDiff_cutoff (R m)
  have hζ1 : ∀ m x, |ζ m x| ≤ 1 := fun m x => by
    rw [abs_le]; constructor <;> linarith [cutoff_nonneg (d := d) (R m) x,
      cutoff_le_one (d := d) (R m) x]
  set gi : Fin d → Lp_locU d 1 Set.univ := fun i =>
    WeakmultiderivU Set.univ u.val (fun _ => i) (WkpU.hasWeakDeriv u 1 le_rfl (fun _ => i))
    with hgi
  -- the truncated elements
  have hmem : ∀ m, contMul (U := Set.univ) (hζs m).continuous u.val ∈
      WkpU d 1 p Set.univ isOpen_univ := by
    intro m
    refine mem_WkpU_one_of_weakDerivs _ ((memLp_congr_ae (contMul_coe _ _)).mpr
      (memLp_contMul_of_bounded (hζs m).continuous.aestronglyMeasurable (hζ1 m) (WkpU.memLp u)))
      (fun i => contMul (U := Set.univ) (hζs m).continuous (gi i) +
        contMul (U := Set.univ) (continuous_partial (hζs m) i) u.val)
      (fun i => isWeakMultiDerivU_smooth_mul isOpen_univ i
        (WeakmultiderivU_spec Set.univ u.val (fun _ => i)
          (WkpU.hasWeakDeriv u 1 le_rfl (fun _ => i))) (hζs m)) fun i => ?_
    refine (memLp_congr_ae (AEEqFun.coeFn_add _ _)).mpr (MemLp.add ?_ ?_)
    · exact (memLp_congr_ae (contMul_coe _ _)).mpr (memLp_contMul_of_bounded
        (hζs m).continuous.aestronglyMeasurable (hζ1 m)
        (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)))
    · exact (memLp_congr_ae (contMul_coe _ _)).mpr (memLp_contMul_of_bounded
        (continuous_partial (hζs m) i).aestronglyMeasurable (fun x => hC (R m) (hRpos m) x i)
        (WkpU.memLp u))
  set v : ℕ → WkpU d 1 p Set.univ isOpen_univ := fun m => ⟨_, hmem m⟩ with hv
  have hvc : ∀ m, ⇑(v m) =ᵐ[μU d Set.univ] fun x => ζ m x * (u : (Fin d → ℝ) → ℝ) x :=
    fun m => contMul_coe (U := Set.univ) (hζs m).continuous u.val
  have hvd : ∀ m i, (WkpU.weakDeriv (v m) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d Set.univ] fun x => ζ m x *
        (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x +
          fderiv ℝ (ζ m) x (Pi.single i 1) * (u : (Fin d → ℝ) → ℝ) x := by
    intro m i
    have huniq := WeakmultiderivU_unique isOpen_univ (fun _ : Fin 1 => i) (v m).val
      (WkpU.hasWeakDeriv (v m) 1 le_rfl (fun _ => i)) _
      (isWeakMultiDerivU_smooth_mul isOpen_univ i
        (WeakmultiderivU_spec Set.univ u.val (fun _ => i)
          (WkpU.hasWeakDeriv u 1 le_rfl (fun _ => i))) (hζs m))
    refine huniq.trans ?_
    filter_upwards [AEEqFun.coeFn_add (contMul (U := Set.univ) (hζs m).continuous (gi i)).1
        (contMul (U := Set.univ) (continuous_partial (hζs m) i) u.val).1,
      contMul_coe (U := Set.univ) (hζs m).continuous (gi i),
      contMul_coe (U := Set.univ) (continuous_partial (hζs m) i) u.val] with x hadd hcg hcf
    change ((contMul (U := Set.univ) (hζs m).continuous (gi i)).1 +
      (contMul (U := Set.univ) (continuous_partial (hζs m) i) u.val).1 :
      (Fin d → ℝ) →ₘ[μU d Set.univ] ℝ) x = _
    rw [hadd, Pi.add_apply, hcg, hcf]
    rfl
  -- `v m ∈ W₀^{1,p}`
  have hv0 : ∀ m, v m ∈ WkpU0 d 1 p Set.univ isOpen_univ := by
    intro m
    refine mem_WkpU0_of_ae_zero_outside_compact hpt (v m)
      (isCompact_closedBall (0 : Fin d → ℝ) (2 * R m)) (subset_univ _) ?_
    filter_upwards [hvc m] with x hx hxK
    rw [hx, show ζ m x = 0 from cutoff_eq_zero (hRpos m) (by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxK; exact hxK.le), zero_mul]
  -- pointwise behaviour of the cutoffs
  have hζlim : ∀ x, ∀ᶠ m in atTop, ζ m x = 1 := fun x => by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop N] with m hm
    exact cutoff_eq_one (hRpos m) (by
      have : (N : ℝ) ≤ m := by exact_mod_cast hm
      simp only [hR]; linarith)
  have hDζlim : ∀ (x : Fin d → ℝ) (i : Fin d),
      Tendsto (fun m => fderiv ℝ (ζ m) x (Pi.single i 1)) atTop (nhds 0) := by
    intro x i
    have hb : Tendsto (fun m : ℕ => C / R m) atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
      rw [mul_zero] at this
      refine this.congr fun m => ?_
      simp only [hR]; ring
    exact squeeze_zero_norm (fun m => by rw [Real.norm_eq_abs]; exact hC (R m) (hRpos m) x i) hb
  -- convergence `v m → u`
  have hlim : Tendsto v atTop (nhds u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine WkpU.tendsto_norm_zero_of_components ?_ fun i => ?_
    · have h := tendsto_eLpNorm_zero_of_dominated (μ := μU d Set.univ) hp0 hpt
        (f := fun m x => (ζ m x - 1) * (u : (Fin d → ℝ) → ℝ) x)
        (fun m => ((hζs m).continuous.aestronglyMeasurable.sub
          aestronglyMeasurable_const).mul (WkpU.aestronglyMeasurable u)) (WkpU.memLp u)
        (fun m => ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          refine mul_le_of_le_one_left (abs_nonneg _) ?_
          rw [abs_le]; constructor <;> linarith [cutoff_nonneg (d := d) (R m) x,
            cutoff_le_one (d := d) (R m) x])
        (ae_of_all _ fun x => by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hζlim x] with m hm
          rw [hm, sub_self, zero_mul])
      refine h.congr fun m => eLpNorm_congr_ae ?_
      filter_upwards [WkpU.coeFn_sub' (v m) u, hvc m] with x h1 h2
      rw [h1, h2]; ring
    · have hgm := (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).aestronglyMeasurable
      have h := tendsto_eLpNorm_zero_of_dominated (μ := μU d Set.univ) hp0 hpt
        (f := fun m x => (ζ m x - 1) *
          (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x +
            fderiv ℝ (ζ m) x (Pi.single i 1) * (u : (Fin d → ℝ) → ℝ) x)
        (g := fun x => |(WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x| +
          C * |(u : (Fin d → ℝ) → ℝ) x|)
        (fun m => (((hζs m).continuous.aestronglyMeasurable.sub
          aestronglyMeasurable_const).mul hgm).add
          ((continuous_partial (hζs m) i).aestronglyMeasurable.mul (WkpU.aestronglyMeasurable u)))
        ((WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).abs.add ((WkpU.memLp u).abs.const_mul C))
        (fun m => ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 : |ζ m x - 1| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [cutoff_nonneg (d := d) (R m) x,
              cutoff_le_one (d := d) (R m) x]
          have h2 : |fderiv ℝ (ζ m) x (Pi.single i 1)| ≤ C := by
            refine (hC (R m) (hRpos m) x i).trans ?_
            rw [div_le_iff₀ (hRpos m)]
            nlinarith [show (1 : ℝ) ≤ R m by simp only [hR]; linarith [Nat.cast_nonneg (α := ℝ) m]]
          calc |(ζ m x - 1) * (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x +
                fderiv ℝ (ζ m) x (Pi.single i 1) * (u : (Fin d → ℝ) → ℝ) x|
              ≤ |ζ m x - 1| * |(WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x| +
                  |fderiv ℝ (ζ m) x (Pi.single i 1)| * |(u : (Fin d → ℝ) → ℝ) x| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ 1 * |(WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x| +
                  C * |(u : (Fin d → ℝ) → ℝ) x| := by gcongr
            _ ≤ _ := by
                rw [one_mul]; exact le_abs_self _)
        (ae_of_all _ fun x => by
          have h1 : Tendsto (fun m => (ζ m x - 1) *
              (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x) atTop (nhds 0) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hζlim x] with m hm
            rw [hm, sub_self, zero_mul]
          have h2 := (hDζlim x i).mul_const ((u : (Fin d → ℝ) → ℝ) x)
          rw [zero_mul] at h2
          simpa using h1.add h2)
      refine h.congr fun m => eLpNorm_congr_ae ?_
      filter_upwards [WkpU.weakDeriv_sub (v m) u 1 le_rfl (fun _ => i), hvd m i] with x h1 h2
      rw [h1, h2]; ring
  exact mem_WkpU0_of_tendsto hv0 hlim

/-- `g` is the `i`-th **weak partial derivative** of the function `u` on `U ⊆ ℝᵈ`: both are
locally integrable on `U` and `∫_U u ∂ᵢφ = −∫_U g φ` for every test function `φ ∈ C_c^∞(U)`.
Encoding: function level (`(Fin d → ℝ) → ℝ`, not `Lp_locU` classes), with the Library's test
functions `Cc_inftyU d U` and `∂ᵢφ = fderiv ℝ φ x (Pi.single i 1)`; this is the form in which
explicit singular functions are shown to be Sobolev. For classes it is equivalent to the
Library's `IsWeakMultiDerivU U (fun _ => i)` (`isWeakMultiDerivU_fin_one_iff`).
Reference: `WeakDerivND.IsWeakPartialDerivOn`
(`PDE/FunctionSpaces/SobolevSpace/WeakDerivativeND.lean`). -/
def IsWeakPartialDerivOn (U : Set (Fin d → ℝ)) (u : (Fin d → ℝ) → ℝ) (i : Fin d)
    (g : (Fin d → ℝ) → ℝ) : Prop :=
  LocallyIntegrableOn u U ∧ LocallyIntegrableOn g U ∧
    ∀ φ : (Fin d → ℝ) → ℝ, φ ∈ Cc_inftyU d U →
      ∫ x in U, u x * fderiv ℝ φ x (Pi.single i 1) = -∫ x in U, g x * φ x

/-- `u ∈ W^{1,p}(U)` **with weak gradient `g = (g₁, …, g_d)`**, at the level of functions:
`u ∈ Lᵖ(U)`, every `gᵢ ∈ Lᵖ(U)`, and `gᵢ` is the weak `i`-th partial derivative of `u` on `U`.
Encoding: a `Prop` about a function and a chosen gradient (the textbook definition, Evans
§5.2.2), so weak-solution notions phrased with `(u, g)` (e.g. `Elliptic.IsWeakSolutionSquare`)
pair with it directly; `IsW1pOn.exists_WkpU` passes to the Library's `WkpU`.
Reference: `Sobolev.IsW1pOn`
(`PDE/Equations/Elliptic/DivergenceForm/SemilinearSquareWeakCoord.lean`). -/
def IsW1pOn (p : ℝ≥0∞) (U : Set (Fin d → ℝ)) (u : (Fin d → ℝ) → ℝ)
    (g : Fin d → (Fin d → ℝ) → ℝ) : Prop :=
  MemLp u p (μU d U) ∧ (∀ i, MemLp (g i) p (μU d U)) ∧ ∀ i, IsWeakPartialDerivOn U u i (g i)

/-- [tbnode: ref:bbfac0a4449d193bc6205799] **`W^{1,p}` membership from a weak gradient**: for open
`U`, `1 ≤ p ≤ ∞`, `u ∈ Lᵖ(U)` with weak gradient `g`, `gᵢ ∈ Lᵖ(U)` (the Library predicate
`IsW1pOn p U u g`), `u` is represented by an element `w ∈ W^{1,p}(U)` with `∂ᵢw = gᵢ` a.e.
Reference: `Sobolev.toClass_mem_WkpU_of_hasWeakGradientOn` (`W1pOfWeakGradient.lean`, lines 70–86).
[uses: IsW1pOn, Library.Sobolev.mem_WkpU_one_of_weakDerivs, Library.Sobolev.Lp_locU.ofLocallyIntegrableOn, Library.isWeakMultiDerivU_fin_one_iff, Library.WeakmultiderivU_unique] -/
theorem IsW1pOn.exists_WkpU {u : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ}
    (h : IsW1pOn p U u g) :
    ∃ w : WkpU d 1 p U hU, (⇑w =ᵐ[μU d U] u) ∧
      ∀ i : Fin d, (WkpU.weakDeriv w 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] g i := by
  obtain ⟨hu, hg, hw⟩ := h
  have i0 : Fin d := ⟨0, d.pos⟩
  set f : Lp_locU d 1 U := Lp_locU.ofLocallyIntegrableOn hU (hw i0).1 with hf
  set G : Fin d → Lp_locU d 1 U := fun i => Lp_locU.ofLocallyIntegrableOn hU (hw i).2.1 with hG
  have hfc : ((f : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] u :=
    Lp_locU.ofLocallyIntegrableOn_coe hU (hw i0).1
  have hGc : ∀ i, ((G i : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] g i :=
    fun i => Lp_locU.ofLocallyIntegrableOn_coe hU (hw i).2.1
  have hder : ∀ i, IsWeakMultiDerivU U (fun _ : Fin 1 => i) f (G i) := by
    intro i
    rw [isWeakMultiDerivU_fin_one_iff]
    intro φ hφ
    have hfc' : ((f : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[volume.restrict U] u :=
      hfc
    have hGc' : ((G i : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
        =ᵐ[volume.restrict U] g i := hGc i
    have e1 : ∫ x in U, ((f : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) x *
        fderiv ℝ φ x (Pi.single i 1) = ∫ x in U, u x * fderiv ℝ φ x (Pi.single i 1) :=
      integral_congr_ae (hfc'.mono fun x hx => by simp only [hx])
    have e2 : ∫ x in U, ((G i : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) x * φ x =
        ∫ x in U, g i x * φ x :=
      integral_congr_ae (hGc'.mono fun x hx => by simp only [hx])
    rw [e1, e2]
    exact (hw i).2.2 φ hφ
  have hmem : f ∈ WkpU d 1 p U hU :=
    mem_WkpU_one_of_weakDerivs f ((memLp_congr_ae hfc).mpr hu) G hder
      (fun i => (memLp_congr_ae (hGc i)).mpr (hg i))
  refine ⟨⟨f, hmem⟩, hfc, fun i => ?_⟩
  have huniq := WeakmultiderivU_unique hU (fun _ : Fin 1 => i) f
    (WkpU.hasWeakDeriv (⟨f, hmem⟩ : WkpU d 1 p U hU) 1 le_rfl (fun _ => i)) (G i) (hder i)
  exact huniq.trans (hGc i)

end Sobolev
end

section
-- [B4] Localization of `H¹(ℝᵈ)` to balls, Rellich on balls, the tight Rellich theorem on `ℝᵈ`
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

variable {d : ℕ+}

end


section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {d : ℕ+}

end

section
open MeasureTheory Set Bornology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

/-- [tbnode: ref:55a787a0411869ad04439482] **Weak derivatives of a `C¹` representative**: if `w ∈ W^{1,p}(U)` agrees a.e. on `U` with a
function `φ ∈ C¹(ℝᵈ)`, then each weak derivative `∂ᵢw` is the classical partial derivative
`∂ᵢφ = Dφ(·) eᵢ` a.e. on `U` (any `p`, any open `U`).
Reference: `Sobolev.weakDeriv_ae_eq_of_ae_eq_contDiff`
(`PDE/FunctionSpaces/SobolevSpace/PoincareL1Ball.lean`).
[uses: Library.WeakmultiderivU_unique, Library.Sobolev.isWeakMultiDerivU_contClass] -/
theorem weakDeriv_ae_eq_of_ae_eq_contDiff {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
    (w : WkpU d 1 p U hU) {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hw : (w : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] φ) (i : Fin d) :
    (WkpU.weakDeriv w 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => fderiv ℝ φ x (Pi.single i 1) := by
  have hval : w.val = contClass (U := U) hφ.continuous := by
    apply Subtype.ext
    apply AEEqFun.ext
    exact hw.trans (contClass_coe hφ.continuous).symm
  have hW : IsWeakMultiDerivU U (fun _ : Fin 1 => i) w.val
      (contClass (U := U) (continuous_derivAlong hφ (fun _ => i))) := by
    rw [hval]; exact isWeakMultiDerivU_contClass hU hφ _
  have h := WeakmultiderivU_unique hU (fun _ : Fin 1 => i) w.val
    (WkpU.hasWeakDeriv w 1 le_rfl (fun _ => i)) _ hW
  refine h.trans ((contClass_coe (continuous_derivAlong hφ (fun _ => i))).trans
    (ae_of_all _ fun x => ?_))
  simp [derivAlong, iteratedFDeriv_one_apply, unitSeq]

end Sobolev

end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Set
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev
end

/-! ### The textbook form of `IsW1pOn` -/

section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

end Library

namespace Library

section

open MeasureTheory Set

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-- [tbnode: ref:3967cc58c613602dbbcb2e79] **Classical derivatives of a `C¹(U)` function are weak
derivatives**: for open `U ⊆ ℝᵈ` and `w ∈ C¹(U)` (`ContDiffOn ℝ 1 w U`), for every coordinate `i`
the classical partial derivative `y ↦ Dw(y) eᵢ` is the weak `i`-th partial derivative of `w` on
`U` (`IsWeakPartialDerivOn`): both are locally integrable on `U` and `∫_U w ∂ᵢη = −∫_U ∂ᵢw η`
for all `η ∈ C_c^∞(U)`. No integrability of `w` or `Dw` on all of `U` is needed.
Reference: `Sobolev.hasWeakGradientOn_of_contDiffOn`
(`PDE/FunctionSpaces/SobolevSpace/ClassicalC2ZeroBoundaryH1U0.lean`, lines 48–50).
[uses: Library.Sobolev.IsWeakPartialDerivOn, Library.Sobolev.integral_mul_fderiv_eq_neg_of_contDiffOn] -/
theorem isWeakPartialDerivOn_of_contDiffOn (hU : IsOpen U) {w : (Fin d → ℝ) → ℝ}
    (hw : ContDiffOn ℝ 1 w U) (i : Fin d) :
    IsWeakPartialDerivOn U w i (fun y => fderiv ℝ w y (Pi.single i 1)) := by
  refine ⟨hw.continuousOn.locallyIntegrableOn hU.measurableSet, ?_, fun φ hφ =>
    integral_mul_fderiv_eq_neg_of_contDiffOn hU hw hφ (Pi.single i 1)⟩
  exact ((hw.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
    continuousOn_const).locallyIntegrableOn hU.measurableSet

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}

end Sobolev

end

end Library

namespace Library

open MeasureTheory Set

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}

/-! ### Lipschitz compositions in `Lᵖ` -/

/-! ### Evans' approximation of the positive part -/

/-! ### Chain rules for `F ∘ u` -/

/-! ### Function-level weak partial derivatives: uniqueness and the approximation chain rule -/

/-- [tbnode: ref:7a36005f9ad5e1a1993b9be0] **Uniqueness of function-level weak partial derivatives**: if `g` and `h` are both weak
`i`-th partial derivatives of `u` on an open `U` (`IsWeakPartialDerivOn`), then `g = h` a.e. on
`U`.
Basic fact (eliminator) of the Library definition `IsWeakPartialDerivOn`; it is the uniqueness
clause of the `L¹_loc` chain rule (node of `isWeakPartialDerivOn_comp`).
[uses: Library.Sobolev.IsWeakPartialDerivOn, Library.Sobolev.integrable_mul_of_locallyIntegrableOn] -/
theorem IsWeakPartialDerivOn.ae_eq (hU : IsOpen U) {u g h : (Fin d → ℝ) → ℝ} {i : Fin d}
    (hg : IsWeakPartialDerivOn U u i g) (hh : IsWeakPartialDerivOn U u i h) :
    g =ᵐ[μU d U] h := by
  have key := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun x => g x - h x) (hg.2.1.sub hh.2.1) ?_
  · unfold μU
    filter_upwards [ae_restrict_of_ae key, ae_restrict_mem hU.measurableSet] with x hx hxU
    exact sub_eq_zero.mp (hx hxU)
  · intro ψ hψ hc hsub
    have hψU : ψ ∈ Cc_inftyU d U := ⟨hc, hsub, hψ⟩
    have e1 := hg.2.2 ψ hψU
    have e2 := hh.2.2 ψ hψU
    have i1 : Integrable (fun x => g x * ψ x) (volume.restrict U) :=
      integrable_mul_of_locallyIntegrableOn hg.2.1 hψ.continuous hc hsub
    have i2 : Integrable (fun x => h x * ψ x) (volume.restrict U) :=
      integrable_mul_of_locallyIntegrableOn hh.2.1 hψ.continuous hc hsub
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (fun hm => hx (hsub hm))])]
    have : ∫ x in U, ψ x • (g x - h x) = (∫ x in U, g x * ψ x) - ∫ x in U, h x * ψ x := by
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [smul_eq_mul]; ring)
    have e3 := e1.symm.trans e2
    rw [neg_inj] at e3
    rw [this]
    exact sub_eq_zero.mpr e3

end Sobolev

end

end Library

namespace Library

/-! ### `C¹(U)` representatives, `W^{1,p}_loc(U)`, test functions `G(v) φ`, Lipschitz reduction of convex functions -/

section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}

end Sobolev

end

section
open MeasureTheory Set
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

/-- **Weak partial derivatives restrict to subsets**: if `g` is the weak `i`-th partial
derivative of `u` on `U` and `V ⊆ U`, then `g` is the weak `i`-th partial derivative of
`u` on `V`. It moves whole-space or large-domain weak gradients to balls, annuli and other
subdomains.
[uses: Library.Sobolev.IsWeakPartialDerivOn] -/
theorem IsWeakPartialDerivOn.mono {U V : Set (Fin d → ℝ)} (hVU : V ⊆ U)
    {u g : (Fin d → ℝ) → ℝ} {i : Fin d} (h : IsWeakPartialDerivOn U u i g) :
    IsWeakPartialDerivOn V u i g := by
  refine ⟨h.1.mono_set hVU, h.2.1.mono_set hVU, fun φ hφ => ?_⟩
  have hφU : φ ∈ Cc_inftyU d U := ⟨hφ.1, hφ.2.1.trans hVU, hφ.2.2⟩
  have hsupp : ∀ f : (Fin d → ℝ) → ℝ, ∀ x, x ∉ tsupport φ → f x * φ x = 0 := fun f x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hsuppD : ∀ x, x ∉ tsupport φ → u x * fderiv ℝ φ x (Pi.single i 1) = 0 := fun x hx => by
    have : fderiv ℝ φ x = 0 := by
      have h0 : φ =ᶠ[nhds x] fun _ => 0 := by
        rw [Filter.EventuallyEq, eventually_nhds_iff]
        refine ⟨(tsupport φ)ᶜ, fun y hy => image_eq_zero_of_notMem_tsupport hy,
          (isClosed_tsupport φ).isOpen_compl, hx⟩
      rw [h0.fderiv_eq]; simp
    rw [this]; simp
  have e1 : ∫ x in V, u x * fderiv ℝ φ x (Pi.single i 1) =
      ∫ x in U, u x * fderiv ℝ φ x (Pi.single i 1) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hsuppD x
        (fun hm => hx (hφ.2.1 hm))),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hsuppD x
        (fun hm => hx (hφU.2.1 hm)))]
  have e2 : ∫ x in V, g x * φ x = ∫ x in U, g x * φ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hsupp g x
        (fun hm => hx (hφ.2.1 hm))),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hsupp g x
        (fun hm => hx (hφU.2.1 hm)))]
  rw [e1, e2]
  exact h.2.2 φ hφU

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}

end Sobolev

end

end Library

namespace Library

section VectorChainRule

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-! ### The chain rule for `C¹` maps of several `W^{1,p}` functions -/

end Sobolev

end VectorChainRule

section WeakPartialProducts

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev

end WeakPartialProducts

end Library

/-! ### Weak partial derivatives under distributional limits

* `Sobolev.isWeakPartialDerivOn_of_tendsto_integral`: if `gₖ` is the weak `i`-th partial of
  `uₖ` on `U` and the test pairings `∫_U uₖ ∂ᵢη`, `∫_U gₖ η` converge to those of locally
  integrable `u`, `g`, then `g` is the weak `i`-th partial of `u`.
-/

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev

end Library

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

/-! ### Removable points for weak derivatives -/

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library

namespace Library

section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

end Library
