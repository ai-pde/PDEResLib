import PDE.Methods.Galerkin.Basis.EllipticInverse
import PDE.FunctionSpaces.SobolevSpace.IntegrationByPartsH1

/-!
# Smooth Functions on a Bounded Open Set as `H¹` Elements

On a bounded open set `U ⊆ ℝᵈ`, the restriction of a `C¹` function `φ : ℝᵈ → ℝ` belongs to
`H¹(U) = W^{1,2}(U)`: `φ` and its partial derivatives are bounded on `U` (finite measure), and the
weak partial derivatives are the classical ones (integration by parts against test functions).

* `contClass hφ : Lp_locU d 1 U` — the class of a continuous function; `contClass_coe`.
* `contClass_memLp` — bounded continuous functions on a bounded `U` are in `L²(U)`.
* `isWeakMultiDerivU_contClass` — the weak derivative of a `C¹` function is its classical
  derivative `derivAlong φ s x = D¹φ(x)[e_{s 0}]`.
* `smoothClass hU hb hφ : WkpU d 1 2 U hU` — the `H¹(U)` element of a `C¹` function;
  `smoothClass_coe`, `smoothClass_weakDeriv` (weak derivative a.e. equal to
  `partialDeriv i φ = fderiv ℝ φ x (Pi.single i 1)`).
* `constClass`, `affineClass` — constants and affine functions `a + Σᵢ bᵢ xᵢ` as `H¹(U)` elements.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
open PDE.Background.FunctionalAnalysis.TestFunctionPairingND

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

theorem measure_lt_top_of_isBounded (hb : Bornology.IsBounded U) : (μU d U) univ < ⊤ := by
  rw [μU, Measure.restrict_apply_univ]
  exact hb.measure_lt_top

/-- A continuous function on `ℝᵈ` as an element of `Lp_locU d 1 U`. -/
noncomputable def contClass {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ) : Lp_locU d 1 U :=
  ⟨AEEqFun.mk φ hφ.aestronglyMeasurable, fun C hC hCU =>
    (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl) (AEEqFun.coeFn_mk φ _))).mpr
      (memLp_one_iff_integrable.mpr (hφ.continuousOn.integrableOn_compact hC))⟩

theorem contClass_coe {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ) :
    ((contClass (U := U) hφ : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] φ :=
  AEEqFun.coeFn_mk _ _

/-- A continuous function is in `L²(U)` when `U` is bounded. -/
theorem contClass_memLp (hb : Bornology.IsBounded U) {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ) :
    MemLp ((contClass (U := U) hφ : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) 2 (μU d U) := by
  haveI : IsFiniteMeasure (μU d U) := ⟨measure_lt_top_of_isBounded hb⟩
  refine (memLp_congr_ae (contClass_coe hφ)).mpr ?_
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hφ.continuousOn
  refine MemLp.of_bound hφ.aestronglyMeasurable M ?_
  exact ae_mono (Measure.restrict_mono subset_closure le_rfl)
    ((ae_restrict_iff' hb.isCompact_closure.isClosed.measurableSet).mpr
      (ae_of_all _ (fun x hx => hM x hx)))

/-- The classical derivative of `φ` along the multi-index `s : Fin 1 → Fin d`:
`derivAlong φ s x = D¹φ(x)[e_{s 0}]`. -/
noncomputable def derivAlong (φ : (Fin d → ℝ) → ℝ) (s : Fin 1 → Fin d) (x : Fin d → ℝ) : ℝ :=
  iteratedFDeriv ℝ 1 φ x (unitSeq s)

theorem derivAlong_eq_partialDeriv (φ : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    derivAlong φ (fun _ => i) x = partialDeriv i φ x := by
  simp only [derivAlong, partialDeriv, iteratedFDeriv_one_apply, unitSeq]

theorem continuous_derivAlong {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (s : Fin 1 → Fin d) :
    Continuous (derivAlong φ s) := by
  unfold derivAlong
  exact (ContinuousMultilinearMap.apply ℝ (fun _ => Fin d → ℝ) ℝ (unitSeq s)).continuous.comp
    (hφ.continuous_iteratedFDeriv le_rfl)

set_option maxHeartbeats 800000 in
/-- **Weak derivative of a `C¹` function** on an open set: the classical derivative. -/
theorem isWeakMultiDerivU_contClass (hU : IsOpen U) {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (s : Fin 1 → Fin d) :
    IsWeakMultiDerivU U s (contClass (U := U) hφ.continuous)
      (contClass (U := U) (continuous_derivAlong hφ s)) := by
  intro ψ hψ
  have hψcomp : HasCompactSupport ψ := hψ.1
  have hψsupp : tsupport ψ ⊆ U := hψ.2.1
  have hψsmooth := hψ.2.2
  have hψc1 : ContDiff ℝ 1 ψ := hψsmooth.of_le (by exact_mod_cast le_top)
  have hDψ : (fun x => (iteratedFDeriv ℝ 1 ψ x) (unitSeq s)) ∈ Cc_inftyU d U :=
    FderivCcinfty s hψ
  calc ∫ x, (contClass (U := U) hφ.continuous : (Fin d → ℝ) → ℝ) x •
          (iteratedFDeriv ℝ 1 ψ x) (unitSeq s) ∂μU d U
      = ∫ x, φ x • (iteratedFDeriv ℝ 1 ψ x) (unitSeq s) ∂μU d U := by
        refine integral_congr_ae ((contClass_coe hφ.continuous).mono fun x hx => ?_)
        dsimp only; rw [hx]
    _ = ∫ x, (iteratedFDeriv ℝ 1 ψ x) (unitSeq s) • φ x ∂μU d U := by
        congr 1; funext x; rw [smul_eq_mul, smul_eq_mul, mul_comm]
    _ = ∫ x, (iteratedFDeriv ℝ 1 ψ x) (unitSeq s) • φ x ∂volume :=
        integral_muU_eq_volume_of_Cc hU hDψ φ
    _ = ∫ x, φ x * fderiv ℝ ψ x (Pi.single (s 0) 1) ∂volume := by
        congr 1; funext x
        rw [smul_eq_mul, mul_comm, iteratedFDeriv_one_apply]
        simp [unitSeq]
    _ = - ∫ x, fderiv ℝ φ x (Pi.single (s 0) 1) * ψ x ∂volume :=
        integral_mul_dirDeriv_eq_neg hU hφ.contDiffOn hψc1 hψcomp hψsupp _
    _ = - ∫ x, ψ x • derivAlong φ s x ∂volume := by
        congr 2; funext x
        rw [smul_eq_mul, mul_comm]; congr 1
        simp [derivAlong, iteratedFDeriv_one_apply, unitSeq]
    _ = - ∫ x, ψ x • derivAlong φ s x ∂μU d U := by
        rw [← integral_muU_eq_volume_of_Cc hU hψ (derivAlong φ s)]
    _ = (-1 : ℝ) ^ (1 : ℕ) •
        ∫ x, ψ x • (contClass (U := U) (continuous_derivAlong hφ s) : (Fin d → ℝ) → ℝ) x
          ∂μU d U := by
        rw [pow_one, neg_smul, one_smul]; congr 1
        refine integral_congr_ae ((contClass_coe (continuous_derivAlong hφ s)).mono fun x hx => ?_)
        dsimp only; rw [hx]

/-- The `C¹` function `φ` as an element of `H¹(U)` (`U` bounded open). -/
noncomputable def smoothClass (hU : IsOpen U) (hb : Bornology.IsBounded U) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) : WkpU d 1 2 U hU :=
  ⟨contClass (U := U) hφ.continuous, by
    refine ⟨contClass_memLp hb hφ.continuous, ?_⟩
    rintro ⟨nv, hpos⟩ hn s
    have h1 : nv = 1 := by
      have h2 : nv ≤ 1 := hn
      omega
    subst h1
    refine ⟨⟨contClass (U := U) (continuous_derivAlong hφ s), isWeakMultiDerivU_contClass hU hφ s⟩, ?_⟩
    have huniq := WeakmultiderivU_unique hU s (contClass (U := U) hφ.continuous)
      ⟨contClass (U := U) (continuous_derivAlong hφ s), isWeakMultiDerivU_contClass hU hφ s⟩
      (contClass (U := U) (continuous_derivAlong hφ s)) (isWeakMultiDerivU_contClass hU hφ s)
    exact (memLp_congr_ae huniq).mpr (contClass_memLp hb (continuous_derivAlong hφ s))⟩

theorem smoothClass_coe (hU : IsOpen U) (hb : Bornology.IsBounded U) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) : ⇑(smoothClass hU hb hφ) =ᵐ[μU d U] φ :=
  contClass_coe hφ.continuous

theorem smoothClass_weakDeriv (hU : IsOpen U) (hb : Bornology.IsBounded U) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (i : Fin d) :
    (WkpU.weakDeriv (smoothClass hU hb hφ) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] partialDeriv i φ := by
  -- The canonical weak derivative agrees a.e. with any other weak derivative
  have huniq := WeakmultiderivU_unique hU (fun _ => i)
    (contClass (U := U) hφ.continuous)
    (WkpU.hasWeakDeriv (smoothClass hU hb hφ) 1 le_rfl (fun _ => i))
    (contClass (U := U) (continuous_derivAlong hφ (fun _ => i)))
    (isWeakMultiDerivU_contClass hU hφ (fun _ => i))
  -- huniq : WkpU.weakDeriv ... =ᵐ contClass (continuous_derivAlong ...)
  -- contClass_coe gives: contClass ... =ᵐ derivAlong φ (fun _ => i)
  -- derivAlong_eq_partialDeriv gives pointwise equality
  calc (WkpU.weakDeriv (smoothClass hU hb hφ) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] (contClass (U := U) (continuous_derivAlong hφ (fun _ => i)) :
        (Fin d → ℝ) → ℝ) := huniq
    _ =ᵐ[μU d U] derivAlong φ (fun _ => i) := contClass_coe _
    _ =ᵐ[μU d U] partialDeriv i φ :=
        ae_of_all _ (fun x => derivAlong_eq_partialDeriv φ i x)

/-- The constant function `c` as an element of `H¹(U)`. -/
noncomputable def constClass (hU : IsOpen U) (hb : Bornology.IsBounded U) (c : ℝ) :
    WkpU d 1 2 U hU :=
  smoothClass hU hb (contDiff_const (c := c))

/-- The affine function `x ↦ a + Σᵢ bᵢ xᵢ` as an element of `H¹(U)`. -/
noncomputable def affineClass (hU : IsOpen U) (hb : Bornology.IsBounded U) (a : ℝ) (b : Fin d → ℝ) :
    WkpU d 1 2 U hU :=
  smoothClass hU hb (φ := fun x => a + ∑ i, b i * x i)
    (contDiff_const.add (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i)))

theorem constClass_coe (hU : IsOpen U) (hb : Bornology.IsBounded U) (c : ℝ) :
    ⇑(constClass hU hb c) =ᵐ[μU d U] fun _ => c :=
  smoothClass_coe hU hb _

theorem affineClass_coe (hU : IsOpen U) (hb : Bornology.IsBounded U) (a : ℝ) (b : Fin d → ℝ) :
    ⇑(affineClass hU hb a b) =ᵐ[μU d U] fun x => a + ∑ i, b i * x i :=
  smoothClass_coe hU hb _

theorem partialDeriv_const (c : ℝ) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (fun _ : Fin d → ℝ => c) x = 0 := by
  simp [partialDeriv, fderiv_const]

theorem partialDeriv_affine (a : ℝ) (b : Fin d → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (fun x : Fin d → ℝ => a + ∑ j, b j * x j) x = b i := by
  simp only [partialDeriv]
  set L : (Fin d → ℝ) →L[ℝ] ℝ := ∑ j, b j • ContinuousLinearMap.proj j
  have hfL : (fun x : Fin d → ℝ => a + ∑ j, b j * x j) = fun y => a + L y := by
    ext y; simp [L, ContinuousLinearMap.sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply]
  rw [hfL, fderiv_const_add, ContinuousLinearMap.fderiv]
  simp [L, ContinuousLinearMap.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, Finset.sum_ite_eq', smul_eq_mul]

theorem constClass_weakDeriv (hU : IsOpen U) (hb : Bornology.IsBounded U) (c : ℝ) (i : Fin d) :
    (WkpU.weakDeriv (constClass hU hb c) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun _ => 0 := by
  have h := smoothClass_weakDeriv hU hb (contDiff_const (c := c)) i
  filter_upwards [h] with x hx
  exact hx.trans (partialDeriv_const c i x)

theorem affineClass_weakDeriv (hU : IsOpen U) (hb : Bornology.IsBounded U) (a : ℝ) (b : Fin d → ℝ)
    (i : Fin d) :
    (WkpU.weakDeriv (affineClass hU hb a b) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun _ => b i := by
  have h := smoothClass_weakDeriv hU hb
    (φ := fun x => a + ∑ i, b i * x i)
    (contDiff_const.add (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i))) i
  filter_upwards [h] with x hx
  exact hx.trans (partialDeriv_affine a b i x)

/-! ## Cauchy–Schwarz bounds for `H¹` products -/

/-- `|∫_U u v| ≤ ‖u‖_{H¹} ‖v‖_{H¹}` for `u, v ∈ H¹(U)` (Cauchy–Schwarz in `L²` and
`‖u‖_{L²} ≤ ‖u‖_{H¹}`). -/
theorem abs_integral_mul_le (hU : IsOpen U) (u v : WkpU d 1 2 U hU) :
    |∫ x, (⇑u : (Fin d → ℝ) → ℝ) x * (⇑v : (Fin d → ℝ) → ℝ) x ∂(μU d U)| ≤ ‖u‖ * ‖v‖ := by
  have hinner : ⟪WkpU.toLp u, WkpU.toLp v⟫_ℝ =
      ∫ x, (⇑u) x * (⇑v) x ∂μU d U := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(WkpU.memLp u).coeFn_toLp, (WkpU.memLp v).coeFn_toLp] with x hu hv
    rw [show (WkpU.toLp u : (Fin d → ℝ) → ℝ) x =
          ((WkpU.memLp u).toLp u.val.val : (Fin d → ℝ) → ℝ) x from rfl,
        show (WkpU.toLp v : (Fin d → ℝ) → ℝ) x =
          ((WkpU.memLp v).toLp v.val.val : (Fin d → ℝ) → ℝ) x from rfl]
    rw [hu, hv, Real.inner_apply]
  rw [← hinner]
  calc |⟪WkpU.toLp u, WkpU.toLp v⟫_ℝ|
      ≤ ‖WkpU.toLp u‖ * ‖WkpU.toLp v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * ‖v‖ := mul_le_mul (WkpU.norm_toLp_le u) (WkpU.norm_toLp_le v)
        (norm_nonneg _) (le_trans (norm_nonneg _) (WkpU.norm_toLp_le u))

/-- `|∫_U (∂ᵢu) v| ≤ ‖u‖_{H¹} ‖v‖_{H¹}`. -/
theorem abs_integral_weakDeriv_mul_le (hU : IsOpen U) (u v : WkpU d 1 2 U hU) (i : Fin d) :
    |∫ x, (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x *
      (⇑v : (Fin d → ℝ) → ℝ) x ∂(μU d U)| ≤ ‖u‖ * ‖v‖ := by
  have hinner : ⟪WkpU.derivtoLp u 1 le_rfl (fun _ => i), WkpU.toLp v⟫_ℝ =
      ∫ x, (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x *
        (⇑v) x ∂μU d U := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).coeFn_toLp,
      (WkpU.memLp v).coeFn_toLp] with x hdu hv
    rw [show (WkpU.derivtoLp u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x =
          ((WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).toLp
            (WkpU.weakDeriv u 1 le_rfl (fun _ => i)) : (Fin d → ℝ) → ℝ) x from rfl,
        show (WkpU.toLp v : (Fin d → ℝ) → ℝ) x =
          ((WkpU.memLp v).toLp v.val.val : (Fin d → ℝ) → ℝ) x from rfl]
    rw [hdu, hv, Real.inner_apply]
  rw [← hinner]
  calc |⟪WkpU.derivtoLp u 1 le_rfl (fun _ => i), WkpU.toLp v⟫_ℝ|
      ≤ ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ * ‖WkpU.toLp v‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * ‖v‖ := mul_le_mul (WkpU.norm_derivtoLp_le u 1 le_rfl (fun _ => i))
        (WkpU.norm_toLp_le v) (norm_nonneg _)
        (le_trans (norm_nonneg _) (WkpU.norm_derivtoLp_le u 1 le_rfl (fun _ => i)))

/-- Products of `H¹(U)` functions (and of a weak derivative with an `H¹` function) are
integrable. -/
theorem integrable_mul (hU : IsOpen U) (u v : WkpU d 1 2 U hU) :
    Integrable (fun x => (⇑u : (Fin d → ℝ) → ℝ) x * (⇑v : (Fin d → ℝ) → ℝ) x) (μU d U) := by
  exact HkU.integrable_val_mul u v

theorem integrable_weakDeriv_mul (hU : IsOpen U) (u v : WkpU d 1 2 U hU) (i : Fin d) :
    Integrable (fun x => (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x *
      (⇑v : (Fin d → ℝ) → ℝ) x) (μU d U) := by
  exact MemLp.integrable_mul (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)) (WkpU.memLp v)

end Sobolev
