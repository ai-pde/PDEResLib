import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Pi
import PDE.FunctionSpaces.SobolevSpace.SobolevSpaces
import PDE.FunctionSpaces.SobolevSpace.BoundedDomainSmoothElements
import PDE.Background.MeasureTheory.MollifiersAndConvolution

/-!
# One-dimensional Sobolev functions: the absolutely continuous representative

On an interval `(a, b) ⊆ ℝ` (realised as `SobolevOneDim.Ioo1 a b ⊆ R1`, the ambient
space of the Sobolev layer), a locally integrable `u` with an *integrable* weak derivative `g`
agrees almost everywhere with a continuous function `ũ` satisfying

  `ũ x − ũ y = ∫_y^x g(t) dt`   for all `x, y ∈ (a, b)`

(`SobolevOneDim.exists_continuous_rep`). In particular every `u ∈ W^{1,p}((a,b))`, `1 ≤ p ≤ ∞`,
has such a representative (`SobolevOneDim.WkpU.exists_continuous_rep`), which is uniformly
continuous on `(a, b)` (`SobolevOneDim.uniformContinuousOn_Ioo1`).

## Proof route

* `integral_primitive_mul_deriv`: the primitive `v(x) = ∫_a^x g` of an integrable `g` vanishing off
  `(a, b)` satisfies `∫ v φ' = −∫ g φ` for every `C¹` test function `φ` supported in `(a, b)`
  (Fubini on the triangle `a < t ≤ x < b` and the fundamental theorem of calculus for `φ`);
* transported to `Fin 1 → ℝ` (`emb t = fun _ => t`), this says that `v` has weak derivative `g`
  (`isWeakMultiDerivU_primitive`), so `u − v` has weak derivative `0` (`isWeakMultiDerivU_sub`) and
  is a.e. constant on the connected set `(a, b)` (`Mollifier.ae_eq_const_of_weakDeriv_zero`).
-/

open MeasureTheory Set Filter Topology ENNReal

namespace SobolevOneDim

/-- The ambient space `ℝ¹ = R1` of the Sobolev layer (written with `d = (1 : ℕ+)` so that
the dimension unifies with the library's `Lp_locU d`, `WkpU d`, `IsWeakMultiDerivU`). -/
abbrev R1 : Type := Fin ((1 : ℕ+) : ℕ) → ℝ

/-! ## The interval `(a, b)` inside `R1` -/

/-- The open interval `(a, b)` as a subset of `ℝ¹ = R1`. -/
def Ioo1 (a b : ℝ) : Set R1 := {x | a < x 0 ∧ x 0 < b}

/-- The identification `ℝ → R1`, `t ↦ (fun _ => t)`. -/
def emb (t : ℝ) : R1 := fun _ => t

@[simp] theorem emb_apply (t : ℝ) (i : Fin ((1 : ℕ+) : ℕ)) : emb t i = t := rfl

theorem emb_zero_apply (x : R1) : emb (x 0) = x := by
  funext i; rw [Fin.fin_one_eq_zero i]; rfl

theorem mem_Ioo1_iff {a b : ℝ} {x : R1} : x ∈ Ioo1 a b ↔ x 0 ∈ Ioo a b := Iff.rfl

theorem emb_preimage_Ioo1 (a b : ℝ) : emb ⁻¹' Ioo1 a b = Ioo a b := rfl

theorem isOpen_Ioo1 (a b : ℝ) : IsOpen (Ioo1 a b) := isOpen_Ioo.preimage (continuous_apply 0)

theorem continuous_emb : Continuous emb := continuous_pi fun _ => continuous_id

theorem contDiff_emb {n : WithTop ℕ∞} : ContDiff ℝ n emb := contDiff_pi.mpr fun _ => contDiff_id

theorem Ioo1_eq_image (a b : ℝ) : Ioo1 a b = emb '' Ioo a b := by
  ext x; constructor
  · intro hx; exact ⟨x 0, hx, emb_zero_apply x⟩
  · rintro ⟨t, ht, rfl⟩; exact ht

theorem isConnected_Ioo1 {a b : ℝ} (hab : a < b) : IsConnected (Ioo1 a b) := by
  rw [Ioo1_eq_image]
  exact (isConnected_Ioo hab).image emb continuous_emb.continuousOn

theorem Ioo1_subset_pi_Icc (a b : ℝ) : Ioo1 a b ⊆ univ.pi fun _ : Fin ((1 : ℕ+) : ℕ) => Icc a b := by
  intro x hx i _
  rw [Fin.fin_one_eq_zero i]
  exact ⟨hx.1.le, hx.2.le⟩

theorem isCompact_pi_Icc (a b : ℝ) : IsCompact (univ.pi fun _ : Fin ((1 : ℕ+) : ℕ) => Icc a b) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem isBounded_Ioo1 (a b : ℝ) : Bornology.IsBounded (Ioo1 a b) :=
  (isCompact_pi_Icc a b).isBounded.subset (Ioo1_subset_pi_Icc a b)

instance isFiniteMeasure_μU_Ioo1 (a b : ℝ) : IsFiniteMeasure (μU 1 (Ioo1 a b)) :=
  ⟨Sobolev.measure_lt_top_of_isBounded (isBounded_Ioo1 a b)⟩

/-- A continuous function on `ℝ¹` is uniformly continuous on the bounded interval `(a, b)`. -/
theorem uniformContinuousOn_Ioo1 {f : R1 → ℝ} (hf : Continuous f) (a b : ℝ) :
    UniformContinuousOn f (Ioo1 a b) :=
  ((isCompact_pi_Icc a b).uniformContinuousOn_of_continuous hf.continuousOn).mono
    (Ioo1_subset_pi_Icc a b)

/-! ## Transport of integrals along `emb` -/

theorem measurePreserving_emb : MeasurePreserving emb volume volume := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).symm (MeasurableEquiv.funUnique (Fin 1) ℝ)
  exact h

theorem measurableEmbedding_emb : MeasurableEmbedding emb :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding

theorem setIntegral_Ioo1 {a b : ℝ} (f : R1 → ℝ) :
    ∫ x in Ioo1 a b, f x = ∫ t in Ioo a b, f (emb t) := by
  have h := measurePreserving_emb.setIntegral_preimage_emb measurableEmbedding_emb f (Ioo1 a b)
  rw [← h]; rfl

theorem integrableOn_Ioo1_iff {a b : ℝ} (f : R1 → ℝ) :
    IntegrableOn f (Ioo1 a b) ↔ IntegrableOn (fun t => f (emb t)) (Ioo a b) := by
  have h := measurePreserving_emb.integrableOn_comp_preimage measurableEmbedding_emb
    (f := f) (s := Ioo1 a b)
  exact h.symm

/-! ## Transport of test functions -/

theorem hasDerivAt_emb (t : ℝ) : HasDerivAt emb (fun _ => (1 : ℝ)) t := by
  have h := (hasDerivAt_id t).smul_const (fun _ : Fin ((1 : ℕ+) : ℕ) => (1 : ℝ))
  have he : (fun y : ℝ => id y • fun _ : Fin ((1 : ℕ+) : ℕ) => (1 : ℝ)) = emb := by
    funext y i; simp only [emb, id, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [he, one_smul] at h
  exact h

theorem pi_single_zero_eq : (Pi.single (0 : Fin ((1 : ℕ+) : ℕ)) (1 : ℝ) : R1) = fun _ => 1 := by
  funext i; rw [Fin.fin_one_eq_zero i]; exact Pi.single_eq_same _ _

theorem deriv_comp_emb {φ : R1 → ℝ} (hφ : ContDiff ℝ 1 φ) (t : ℝ) :
    deriv (fun s => φ (emb s)) t = fderiv ℝ φ (emb t) (Pi.single 0 1) := by
  have hd : HasFDerivAt φ (fderiv ℝ φ (emb t)) (emb t) :=
    ((hφ.differentiable one_ne_zero) (emb t)).hasFDerivAt
  have h := hd.comp_hasDerivAt t (hasDerivAt_emb t)
  rw [pi_single_zero_eq]
  exact h.deriv

theorem tsupport_comp_emb_subset {a b : ℝ} {φ : R1 → ℝ} (hφ : tsupport φ ⊆ Ioo1 a b) :
    tsupport (fun s => φ (emb s)) ⊆ Ioo a b := by
  have h1 : tsupport (fun s => φ (emb s)) ⊆ emb ⁻¹' tsupport φ := by
    unfold tsupport
    rw [show Function.support (fun s => φ (emb s)) = emb ⁻¹' Function.support φ from
      Function.support_comp_eq_preimage φ emb]
    exact continuous_emb.closure_preimage_subset _
  exact h1.trans (preimage_mono hφ)

theorem hasCompactSupport_comp_emb {a b : ℝ} {φ : R1 → ℝ} (hφ : tsupport φ ⊆ Ioo1 a b) :
    HasCompactSupport (fun s => φ (emb s)) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_comp_emb_subset hφ).trans Ioo_subset_Icc_self)

/-! ## The primitive has weak derivative `g` (on `ℝ`) -/

/-- **Integration by parts against a primitive.** If `g` is integrable on `ℝ` and vanishes off
`(a, b)`, and `φ` is `C¹` with support in `(a, b)`, then
`∫_a^b (∫_a^x g) φ'(x) dx = −∫_a^b g φ`. -/
theorem integral_primitive_mul_deriv {a b : ℝ} {g : ℝ → ℝ} (hg : Integrable g)
    (hg0 : ∀ t, t ∉ Ioo a b → g t = 0) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφs : tsupport φ ⊆ Ioo a b) :
    ∫ x in Ioo a b, (∫ t in a..x, g t) * deriv φ x = -∫ x in Ioo a b, g x * φ x := by
  have hφc : HasCompactSupport φ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hφs.trans Ioo_subset_Icc_self)
  have hφ'cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hφ'int : Integrable (deriv φ) :=
    hφ'cont.integrable_of_hasCompactSupport hφc.deriv
  have hφ0 : ∀ t, t ∉ Ioo a b → φ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (hφs h)
  -- the integrand on the product space
  set S : Set (ℝ × ℝ) := {z | a < z.2 ∧ z.2 ≤ z.1} with hSdef
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  set F : ℝ × ℝ → ℝ := S.indicator fun z => deriv φ z.1 * g z.2 with hFdef
  have hFint : Integrable F ((volume.restrict (Ioo a b)).prod volume) :=
    (hφ'int.integrableOn.mul_prod hg).indicator hS
  -- Step 1: the left side as an iterated integral
  have h1 : ∫ x in Ioo a b, (∫ t in a..x, g t) * deriv φ x = ∫ x in Ioo a b, ∫ t, F (x, t) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hFx : (fun t => F (x, t)) = (Ioc a x).indicator fun t => deriv φ x * g t := by
      funext t
      simp only [hFdef, hSdef, Set.indicator, Set.mem_setOf_eq, Set.mem_Ioc]
    rw [hFx, integral_indicator measurableSet_Ioc, integral_const_mul,
      ← intervalIntegral.integral_of_le hx.1.le, mul_comm]
  -- Step 2: Fubini
  have h2 : ∫ x in Ioo a b, ∫ t, F (x, t) = ∫ t, ∫ x in Ioo a b, F (x, t) :=
    integral_integral_swap (f := fun x t => F (x, t)) hFint
  -- Step 3: the inner integral
  have h3 : ∀ t, ∫ x in Ioo a b, F (x, t) = -(g t * φ t) := by
    intro t
    by_cases hat : a < t
    · have hFt : (fun x => F (x, t)) = (Ici t).indicator fun x => deriv φ x * g t := by
        funext x
        simp only [hFdef, hSdef, Set.indicator, Set.mem_setOf_eq, Set.mem_Ici, hat, true_and]
      rw [hFt, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
      by_cases htb : t < b
      · have hset : Ici t ∩ Ioo a b = Ico t b := by
          ext x
          simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
          constructor
          · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
        rw [hset, integral_mul_const, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le htb.le,
          intervalIntegral.integral_deriv_eq_sub
            (fun x _ => ((hφ.differentiable one_ne_zero) x))
            (hφ'cont.intervalIntegrable _ _),
          hφ0 b (fun h => lt_irrefl b h.2)]
        ring
      · have hset : Ici t ∩ Ioo a b = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_empty_iff_false, iff_false, not_and,
            not_lt]
          intro h1 _; linarith
        rw [hset, Measure.restrict_empty, integral_zero_measure,
          hφ0 t (fun h => htb h.2), mul_zero, neg_zero]
    · have hFt : (fun x => F (x, t)) = fun _ => (0 : ℝ) := by
        funext x
        simp only [hFdef, hSdef, Set.indicator, Set.mem_setOf_eq, hat, false_and, if_false]
      rw [hFt, integral_zero, hg0 t (fun h => hat h.1), zero_mul, neg_zero]
  -- Step 4: assemble
  rw [h1, h2]
  simp_rw [h3]
  rw [integral_neg, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => by rw [hg0 t ht, zero_mul])]

/-! ## Weak derivatives: difference and the primitive -/

/-- Weak derivatives are compatible with differences. -/
theorem isWeakMultiDerivU_sub {d : ℕ+} {U : Set (Fin d → ℝ)} (hU : IsOpen U) {n : ℕ}
    {s : Fin n → Fin d} {f₁ f₂ g₁ g₂ : Lp_locU d 1 U}
    (h₁ : IsWeakMultiDerivU U s f₁ g₁) (h₂ : IsWeakMultiDerivU U s f₂ g₂) :
    IsWeakMultiDerivU U s (f₁ - f₂) (g₁ - g₂) := by
  intro ψ hψ
  have e1 := h₁ ψ hψ
  have e2 := h₂ ψ hψ
  set ψdev := fun x => (iteratedFDeriv ℝ n ψ x) (unitSeq s) with hψdev
  have hψdev : ψdev ∈ Cc_inftyU d U := FderivCcinfty s hψ
  have hint : ∀ (f : Lp_locU d 1 U) (θ : (Fin d → ℝ) → ℝ), θ ∈ Cc_inftyU d U →
      Integrable (fun x => (f : (Fin d → ℝ) → ℝ) x • θ x) (μU d U) := by
    intro f θ hθ
    have hloc : LocallyIntegrableOn (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) U volume :=
      LplocLocallyIntegU d 1 (le_refl 1) U hU f.prop
    have h := IntMulLocalintComp U hloc hθ.1 hθ.2.1 hθ.2.2.continuous
    refine (Integrable.mono_measure ?_ (by unfold μU; exact Measure.restrict_le_self))
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, mul_comm]
  have hint' : ∀ (f : Lp_locU d 1 U) (θ : (Fin d → ℝ) → ℝ), θ ∈ Cc_inftyU d U →
      Integrable (fun x => θ x • (f : (Fin d → ℝ) → ℝ) x) (μU d U) := by
    intro f θ hθ
    refine (hint f θ hθ).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, mul_comm]
  calc ∫ x, ((f₁ - f₂ : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x • ψdev x ∂μU d U
      = ∫ x, ((f₁ : (Fin d → ℝ) → ℝ) x • ψdev x - (f₂ : (Fin d → ℝ) → ℝ) x • ψdev x) ∂μU d U := by
        refine integral_congr_ae ?_
        filter_upwards [AEEqFun.coeFn_sub (f₁ : (Fin d → ℝ) →ₘ[μU d U] ℝ) f₂] with x hx
        rw [show ((f₁ - f₂ : Lp_locU d 1 U) : (Fin d → ℝ) →ₘ[μU d U] ℝ) =
          (f₁ : (Fin d → ℝ) →ₘ[μU d U] ℝ) - f₂ from rfl, hx, Pi.sub_apply, sub_smul]
    _ = (-1 : ℝ) ^ n • ∫ x, ψ x • (g₁ : (Fin d → ℝ) → ℝ) x ∂μU d U
          - (-1 : ℝ) ^ n • ∫ x, ψ x • (g₂ : (Fin d → ℝ) → ℝ) x ∂μU d U := by
        rw [integral_sub (hint f₁ ψdev hψdev) (hint f₂ ψdev hψdev), e1, e2]
    _ = (-1 : ℝ) ^ n • ∫ x, ψ x • ((g₁ - g₂ : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x ∂μU d U := by
        rw [← smul_sub, ← integral_sub (hint' g₁ ψ hψ) (hint' g₂ ψ hψ)]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [AEEqFun.coeFn_sub (g₁ : (Fin d → ℝ) →ₘ[μU d U] ℝ) g₂] with x hx
        rw [show ((g₁ - g₂ : Lp_locU d 1 U) : (Fin d → ℝ) →ₘ[μU d U] ℝ) =
          (g₁ : (Fin d → ℝ) →ₘ[μU d U] ℝ) - g₂ from rfl, hx, Pi.sub_apply, smul_sub]

variable {a b : ℝ}

/-- The extension by zero of `t ↦ g (emb t)` outside `(a, b)`. -/
noncomputable def gExt (a b : ℝ) (g : R1 → ℝ) : ℝ → ℝ :=
  (Ioo a b).indicator fun t => g (emb t)

theorem gExt_of_mem {g : R1 → ℝ} {t : ℝ} (ht : t ∈ Ioo a b) : gExt a b g t = g (emb t) :=
  indicator_of_mem ht _

theorem gExt_of_notMem {g : R1 → ℝ} {t : ℝ} (ht : t ∉ Ioo a b) : gExt a b g t = 0 :=
  indicator_of_notMem ht _

theorem integrable_gExt {g : R1 → ℝ} (hg : IntegrableOn g (Ioo1 a b)) :
    Integrable (gExt a b g) :=
  ((integrableOn_Ioo1_iff g).mp hg).integrable_indicator measurableSet_Ioo

/-- The primitive `x ↦ ∫_a^{x₀} g` of `g`, as a function on `ℝ¹`. -/
noncomputable def primitive (a b : ℝ) (g : R1 → ℝ) (x : R1) : ℝ :=
  ∫ t in a..(x 0), gExt a b g t

theorem continuous_primitive {g : R1 → ℝ} (hg : IntegrableOn g (Ioo1 a b)) :
    Continuous (primitive a b g) :=
  (intervalIntegral.continuous_primitive (fun _ _ => (integrable_gExt hg).intervalIntegrable) a).comp
    (continuous_apply 0)

theorem primitive_sub {g : R1 → ℝ} (hg : IntegrableOn g (Ioo1 a b)) {x y : R1}
    (hx : x ∈ Ioo1 a b) (hy : y ∈ Ioo1 a b) :
    primitive a b g x - primitive a b g y = ∫ t in (y 0)..(x 0), g (emb t) := by
  unfold primitive
  rw [intervalIntegral.integral_interval_sub_left (integrable_gExt hg).intervalIntegrable
    (integrable_gExt hg).intervalIntegrable]
  refine intervalIntegral.integral_congr fun t ht => ?_
  refine gExt_of_mem ?_
  rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨lt_of_lt_of_le hy.1 h1, lt_of_le_of_lt h2 hx.2⟩
  · exact ⟨lt_of_lt_of_le hx.1 h1, lt_of_le_of_lt h2 hy.2⟩

/-- **The primitive has weak derivative `g`** on `(a, b)`. -/
theorem isWeakMultiDerivU_primitive (g : Lp_locU 1 1 (Ioo1 a b))
    (hg : IntegrableOn (g : R1 → ℝ) (Ioo1 a b)) :
    IsWeakMultiDerivU (Ioo1 a b) (fun _ : Fin 1 => (0 : Fin ((1 : ℕ+) : ℕ)))
      (Sobolev.contClass (U := Ioo1 a b) (continuous_primitive hg)) g := by
  rw [isWeakMultiDerivU_fin_one_iff]
  intro φ hφ
  have hφ1 : ContDiff ℝ 1 φ := hφ.2.2.of_le (by exact_mod_cast le_top)
  have hφemb : ContDiff ℝ 1 fun s => φ (emb s) := hφ1.comp contDiff_emb
  calc ∫ x in Ioo1 a b, (Sobolev.contClass (U := Ioo1 a b) (continuous_primitive hg) :
          R1 → ℝ) x * fderiv ℝ φ x (Pi.single 0 1)
      = ∫ x in Ioo1 a b, primitive a b g x * fderiv ℝ φ x (Pi.single 0 1) := by
        refine integral_congr_ae ?_
        filter_upwards [Sobolev.contClass_coe (U := Ioo1 a b) (continuous_primitive hg)] with x hx
        rw [hx]
    _ = ∫ t in Ioo a b, (∫ s in a..t, gExt a b g s) * deriv (fun s => φ (emb s)) t := by
        rw [setIntegral_Ioo1]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
        rw [deriv_comp_emb hφ1]; rfl
    _ = -∫ t in Ioo a b, gExt a b g t * φ (emb t) :=
        integral_primitive_mul_deriv (integrable_gExt hg) (fun t ht => gExt_of_notMem ht) hφemb
          (tsupport_comp_emb_subset hφ.2.1)
    _ = -∫ t in Ioo a b, (g : R1 → ℝ) (emb t) * φ (emb t) := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        rw [gExt_of_mem ht]
    _ = -∫ x in Ioo1 a b, (g : R1 → ℝ) x * φ x := by
        rw [setIntegral_Ioo1 (fun x => (g : R1 → ℝ) x * φ x)]

/-! ## The continuous representative -/

/-- **The absolutely continuous representative** of a one-dimensional Sobolev function: if `u` is
locally integrable on `(a, b)` with an integrable weak derivative `g`, then `u` agrees a.e. with a
continuous `ũ` satisfying `ũ x − ũ y = ∫_y^x g`. -/
theorem exists_continuous_rep (hab : a < b) (u g : Lp_locU 1 1 (Ioo1 a b))
    (hg : IsWeakMultiDerivU (Ioo1 a b) (fun _ : Fin 1 => (0 : Fin ((1 : ℕ+) : ℕ))) u g)
    (hgint : IntegrableOn (g : R1 → ℝ) (Ioo1 a b)) :
    ∃ ũ : R1 → ℝ, Continuous ũ ∧ (u : R1 → ℝ) =ᵐ[μU 1 (Ioo1 a b)] ũ ∧
      ∀ x ∈ Ioo1 a b, ∀ y ∈ Ioo1 a b,
        ũ x - ũ y = ∫ t in (y 0)..(x 0), (g : R1 → ℝ) (emb t) := by
  set V : Lp_locU 1 1 (Ioo1 a b) := Sobolev.contClass (U := Ioo1 a b) (continuous_primitive hgint)
  have hV : IsWeakMultiDerivU (Ioo1 a b) (fun _ : Fin 1 => (0 : Fin ((1 : ℕ+) : ℕ))) V g :=
    isWeakMultiDerivU_primitive g hgint
  have hdiff : IsWeakMultiDerivU (Ioo1 a b) (fun _ : Fin 1 => (0 : Fin ((1 : ℕ+) : ℕ))) (u - V) 0 := by
    have h := isWeakMultiDerivU_sub (isOpen_Ioo1 a b) hg hV
    rwa [sub_self] at h
  obtain ⟨c, hc⟩ := Mollifier.ae_eq_const_of_weakDeriv_zero (isOpen_Ioo1 a b)
    (isConnected_Ioo1 hab) (u - V) (fun i => by rw [Fin.fin_one_eq_zero i]; exact hdiff)
  refine ⟨fun x => primitive a b g x + c, (continuous_primitive hgint).add continuous_const, ?_, ?_⟩
  · filter_upwards [hc, AEEqFun.coeFn_sub (u : R1 →ₘ[μU 1 (Ioo1 a b)] ℝ) V,
      Sobolev.contClass_coe (U := Ioo1 a b) (continuous_primitive hgint)] with x hx1 hx2 hx3
    rw [show ((u - V : Lp_locU 1 1 (Ioo1 a b)) : R1 →ₘ[μU 1 (Ioo1 a b)] ℝ) =
      (u : R1 →ₘ[μU 1 (Ioo1 a b)] ℝ) - V from rfl, hx2, Pi.sub_apply] at hx1
    change (V : R1 → ℝ) x = primitive a b g x at hx3
    linarith
  · intro x hx y hy
    simp only
    rw [← primitive_sub hgint hx hy]; ring

/-- **`W^{1,p}((a,b))` functions have a continuous representative** (`1 ≤ p ≤ ∞`), with
`ũ x − ũ y = ∫_y^x u'`. -/
theorem WkpU.exists_continuous_rep {p : ℝ≥0∞} (hab : a < b) (hp : 1 ≤ p)
    (u : WkpU 1 1 p (Ioo1 a b) (isOpen_Ioo1 a b)) :
    ∃ ũ : R1 → ℝ, Continuous ũ ∧
      ((u : Lp_locU 1 1 (Ioo1 a b)) : R1 → ℝ) =ᵐ[μU 1 (Ioo1 a b)] ũ ∧
      ∀ x ∈ Ioo1 a b, ∀ y ∈ Ioo1 a b,
        ũ x - ũ y = ∫ t in (y 0)..(x 0),
          (WkpU.weakDeriv u 1 le_rfl (fun _ => (0 : Fin ((1 : ℕ+) : ℕ))) : R1 → ℝ) (emb t) := by
  have hgint : IntegrableOn
      (WkpU.weakDeriv u 1 le_rfl (fun _ => (0 : Fin ((1 : ℕ+) : ℕ))) : R1 → ℝ) (Ioo1 a b) :=
    (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => (0 : Fin ((1 : ℕ+) : ℕ)))).integrable hp
  exact SobolevOneDim.exists_continuous_rep hab u.val (WeakmultiderivU (Ioo1 a b) u.val _ (WkpU.hasWeakDeriv u 1 le_rfl _))
    (WeakmultiderivU_spec (Ioo1 a b) u.val _ (WkpU.hasWeakDeriv u 1 le_rfl _)) hgint

/-- **`W^{1,p}((a,b))` functions are uniformly continuous** (through their continuous
representative), `1 ≤ p ≤ ∞`. -/
theorem WkpU.exists_uniformContinuousOn_rep {p : ℝ≥0∞} (hab : a < b) (hp : 1 ≤ p)
    (u : WkpU 1 1 p (Ioo1 a b) (isOpen_Ioo1 a b)) :
    ∃ ũ : R1 → ℝ, ((u : Lp_locU 1 1 (Ioo1 a b)) : R1 → ℝ) =ᵐ[μU 1 (Ioo1 a b)] ũ ∧
      UniformContinuousOn ũ (Ioo1 a b) := by
  obtain ⟨ũ, hcont, hae, -⟩ := SobolevOneDim.WkpU.exists_continuous_rep hab hp u
  exact ⟨ũ, hae, uniformContinuousOn_Ioo1 hcont a b⟩

end SobolevOneDim
