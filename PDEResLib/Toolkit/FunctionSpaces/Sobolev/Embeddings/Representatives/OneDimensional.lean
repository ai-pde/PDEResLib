import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.PoincareWirtinger
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.ProductRule
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.OneDimensional
import Mathlib.Data.Real.Sign

/-!
# One-dimensional Sobolev functions: the absolutely continuous representative

Let `Ω ⊆ ℝ` be open and preconnected (an open interval, possibly unbounded) and `F` a real Banach
space. A function `f : ℝ → F` with a weak differential `Df` on `Ω` (so `f` and `Df` are locally
integrable on `Ω`) agrees a.e. on `Ω` with a function `g` continuous on `Ω` such that

  `g x - g y = ∫_y^x Df(t) 1 dt`   for all `x, y ∈ Ω`.

In particular every `f ∈ W^{1,p}(Ω; F)`, `1 ≤ p ≤ ∞`, has such a representative. No integrability
of `Df` up to the boundary of `Ω` is needed.

## Main results

* `PDEResLib.setIntegral_deriv_smul_primitive`: integration by parts against the primitive,
  `∫_a^b φ'(x) (∫_a^x g) dx = -∫_a^b φ g` for `g` integrable vanishing off `(a, b)` and
  `φ ∈ C¹` supported in `(a, b)`.
* `PDEResLib.hasWeakFDeriv_primitive`: the primitive `x ↦ ∫_c^x h` of a function `h` locally
  integrable on `Ω` has weak derivative `h` on `Ω`.
* `PDEResLib.HasWeakFDeriv.exists_continuousOn_ae_eq_integral`: the continuous representative.
* `PDEResLib.MemWkp.exists_continuousOn_ae_eq_integral`: the same for `f ∈ W^{k,p}(Ω; F)`, `k ≥ 1`.
* The same facts for a weak derivative `g` along `1` (`PDEResLib.HasWeakLineDeriv volume Ω f 1 g`),
  deduced from the above: `PDEResLib.hasWeakLineDeriv_intervalIntegral` (`t ↦ ∫_{t₀}^t g` has
  weak derivative `g`), `PDEResLib.HasWeakLineDeriv.exists_ae_eq_add_intervalIntegral`
  (`f = C + ∫_{t₀}^t g` a.e. on `Ω`) and its form
  `PDEResLib.HasWeakLineDeriv.exists_ae_eq_add_intervalIntegral_of_integrableOn` on `(a, b)`
  with `g ∈ L¹(a, b)`.
* **Jumps exclude weak derivatives.** `PDEResLib.not_hasWeakLineDeriv_of_jump`: if near `c` (off
  `c`) `u = G + 1_{(c, ∞)} F` with `G`, `F` of class `C¹` at `c` and `F c ≠ 0`, then `u` has no
  weak derivative on any open set containing `c` (step functions, `x ↦ if x ≤ 1 then x else 2`,
  ...); `PDEResLib.not_hasWeakLineDeriv_sign`: the sign function has none near `0`. Both reduce
  to the Heaviside function (`PDEResLib.not_hasWeakLineDeriv_indicator_Ioi`,
  `Sobolev/Basic/WeakDerivatives/OneDimensional.lean`) by the product rule with a `C¹` multiplier.

## Implementation notes

The primitive `P` of `h = Df(·) 1` has weak derivative `h` (Fubini on the triangle
`a < t ≤ x < b`), so `f - P` has zero weak differential on the connected set `Ω` and is a.e.
constant (`PDEResLib.exists_ae_eq_const_of_hasWeakFDeriv_zero`).
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEResLib

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Integration by parts against a primitive**: for `g` integrable and vanishing off `(a, b)`,
and `φ ∈ C¹` with `tsupport φ ⊆ (a, b)`,
`∫_{(a,b)} φ'(x) (∫_a^x g) dx = -∫_{(a,b)} φ g`. -/
theorem setIntegral_deriv_smul_primitive {a b : ℝ} {g : ℝ → F} (hg : Integrable g)
    (hg0 : ∀ t, t ∉ Ioo a b → g t = 0) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφs : tsupport φ ⊆ Ioo a b) :
    ∫ x in Ioo a b, deriv φ x • (∫ t in a..x, g t) = -∫ x in Ioo a b, φ x • g x := by
  have hφc : HasCompactSupport φ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hφs.trans Ioo_subset_Icc_self)
  have hφ'cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hφ'int : Integrable (deriv φ) := hφ'cont.integrable_of_hasCompactSupport hφc.deriv
  have hφ0 : ∀ t, t ∉ Ioo a b → φ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (hφs h)
  set S : Set (ℝ × ℝ) := {z | a < z.2 ∧ z.2 ≤ z.1} with hSdef
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  set G : ℝ × ℝ → F := S.indicator fun z => deriv φ z.1 • g z.2 with hGdef
  have hGint : Integrable G ((volume.restrict (Ioo a b)).prod volume) :=
    (hφ'int.integrableOn.smul_prod hg).indicator hS
  have h1 : ∫ x in Ioo a b, deriv φ x • (∫ t in a..x, g t) =
      ∫ x in Ioo a b, ∫ t, G (x, t) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hGx : (fun t => G (x, t)) = (Ioc a x).indicator fun t => deriv φ x • g t := by
      funext t
      simp only [hGdef, hSdef, Set.indicator, Set.mem_setOf_eq, Set.mem_Ioc]
    rw [hGx, integral_indicator measurableSet_Ioc, integral_smul,
      ← intervalIntegral.integral_of_le hx.1.le]
  have h2 : ∫ x in Ioo a b, ∫ t, G (x, t) = ∫ t, ∫ x in Ioo a b, G (x, t) :=
    integral_integral_swap (f := fun x t => G (x, t)) hGint
  have h3 : ∀ t, ∫ x in Ioo a b, G (x, t) = -(φ t • g t) := by
    intro t
    by_cases hat : a < t
    · have hGt : (fun x => G (x, t)) = (Ici t).indicator fun x => deriv φ x • g t := by
        funext x
        simp only [hGdef, hSdef, Set.indicator, Set.mem_setOf_eq, Set.mem_Ici, hat, true_and]
      rw [hGt, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
      by_cases htb : t < b
      · have hset : Ici t ∩ Ioo a b = Ico t b := by
          ext x
          simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
          constructor
          · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
        rw [hset, integral_smul_const, integral_Ico_eq_integral_Ioo,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htb.le,
          intervalIntegral.integral_deriv_eq_sub
            (fun x _ => ((hφ.differentiable one_ne_zero) x))
            (hφ'cont.intervalIntegrable _ _),
          hφ0 b (fun h => lt_irrefl b h.2), zero_sub, neg_smul]
      · have hset : Ici t ∩ Ioo a b = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_empty_iff_false, iff_false, not_and,
            not_lt]
          intro h1 _; linarith
        rw [hset, Measure.restrict_empty, integral_zero_measure,
          hφ0 t (fun h => htb h.2), zero_smul, neg_zero]
    · have hGt : (fun x => G (x, t)) = fun _ => (0 : F) := by
        funext x
        simp only [hGdef, hSdef, Set.indicator, Set.mem_setOf_eq, hat, false_and, if_false]
      rw [hGt, integral_zero, hg0 t (fun h => hat h.1), smul_zero, neg_zero]
  rw [h1, h2]
  simp_rw [h3]
  rw [integral_neg, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => by rw [hg0 t ht, smul_zero])]

/-- A compact subset `K` of an open preconnected set `Ω ⊆ ℝ`, together with a point `c ∈ Ω`, lies
in an open interval `(a, b)` with `[a, b] ⊆ Ω`. -/
theorem exists_Icc_subset_of_isCompact {Ω : Set ℝ} (hΩo : IsOpen Ω) (hΩ : IsPreconnected Ω)
    {K : Set ℝ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {c : ℝ} (hc : c ∈ Ω) :
    ∃ a b, Icc a b ⊆ Ω ∧ insert c K ⊆ Ioo a b := by
  have hK' : IsCompact (insert c K) := hK.insert c
  have hKΩ' : insert c K ⊆ Ω := insert_subset hc hKΩ
  obtain ⟨δ, hδ, hsub⟩ := hK'.exists_cthickening_subset_open hΩo hKΩ'
  have hne : (insert c K).Nonempty := insert_nonempty c K
  set m := sInf (insert c K)
  set M := sSup (insert c K)
  have hm : m ∈ insert c K := hK'.sInf_mem hne
  have hM : M ∈ insert c K := hK'.sSup_mem hne
  have ha : m - δ ∈ Ω := hsub (mem_cthickening_of_dist_le _ m _ _ hm
    (by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith))
  have hb : M + δ ∈ Ω := hsub (mem_cthickening_of_dist_le _ M _ _ hM
    (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith))
  refine ⟨m - δ, M + δ, hΩ.ordConnected.out ha hb, fun x hx => ⟨?_, ?_⟩⟩
  · linarith [hK'.isBounded.bddBelow.mono le_rfl |> fun h => csInf_le h hx]
  · linarith [le_csSup hK'.isBounded.bddAbove hx]

variable {Ω : Opens ℝ}

/-- **The primitive is a weak antiderivative**: for `Ω ⊆ ℝ` open and preconnected, `c ∈ Ω` and `h`
locally integrable on `Ω`, the primitive `P x = ∫_c^x h` is continuous on `Ω` and has the weak
differential `x ↦ (v ↦ v • h x)` on `Ω`. -/
theorem hasWeakFDeriv_primitive (hΩ : IsPreconnected (Ω : Set ℝ)) {c : ℝ} (hc : c ∈ Ω)
    {h : ℝ → F} (hh : LocallyIntegrableOn h Ω) :
    ContinuousOn (fun x => ∫ t in c..x, h t) Ω ∧
      HasWeakFDeriv volume Ω (fun x => ∫ t in c..x, h t)
        (fun x => ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (h x)) := by
  set P : ℝ → F := fun x => ∫ t in c..x, h t
  have hΩo : IsOpen (Ω : Set ℝ) := Ω.isOpen
  have hint : ∀ x ∈ (Ω : Set ℝ), ∀ y ∈ (Ω : Set ℝ), IntervalIntegrable h volume x y :=
    fun x hx y hy => (hh.integrableOn_compact_subset (hΩ.ordConnected.uIcc_subset hx hy)
      isCompact_uIcc).intervalIntegrable
  -- continuity
  have hcont : ContinuousOn P Ω := by
    intro x hx
    obtain ⟨a, b, hab, hsub⟩ := exists_Icc_subset_of_isCompact hΩo hΩ isCompact_singleton
      (singleton_subset_iff.2 hx) hc
    have hxab : x ∈ Ioo a b := hsub (mem_insert_of_mem _ rfl)
    have hcab : c ∈ Ioo a b := hsub (mem_insert _ _)
    have hab' : a ≤ b := (hxab.1.trans hxab.2).le
    have hP := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      (hint a (hab ⟨le_rfl, hab'⟩) b (hab ⟨hab', le_rfl⟩))
      (by rw [uIcc_of_le hab']; exact Ioo_subset_Icc_self hcab)
    rw [uIcc_of_le hab'] at hP
    exact (hP.continuousAt (Icc_mem_nhds hxab.1 hxab.2)).continuousWithinAt
  refine ⟨hcont, ?_⟩
  have hDf : LocallyIntegrableOn
      (fun x => ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (h x)) Ω :=
    locallyIntegrableOn_of_norm_le_add hh
      ((ContinuousLinearMap.smulRightL ℝ ℝ F (ContinuousLinearMap.id ℝ ℝ)).continuous
        |>.comp_aestronglyMeasurable hh.aestronglyMeasurable) 0 1 fun x => by
      rw [ContinuousLinearMap.norm_smulRight_apply, zero_add, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le
  -- the weak derivative along `1`
  have h1 : HasWeakLineDeriv volume Ω P 1 h := by
    refine ⟨hcont.locallyIntegrableOn Ω.isOpen.measurableSet, hh, fun φ => ?_⟩
    obtain ⟨a, b, hab, hsub⟩ := exists_Icc_subset_of_isCompact hΩo hΩ φ.hasCompactSupport
      φ.tsupport_subset hc
    have hcab : c ∈ Ioo a b := hsub (mem_insert _ _)
    have hK : tsupport φ ⊆ Ioo a b := (subset_insert _ _).trans hsub
    have hab' : a ≤ b := (hcab.1.trans hcab.2).le
    set g : ℝ → F := (Ioo a b).indicator h
    have hgi : Integrable g := (integrable_indicator_iff measurableSet_Ioo).2
      ((hh.integrableOn_compact_subset hab isCompact_Icc).mono_set Ioo_subset_Icc_self)
    have hgii : ∀ x y, IntervalIntegrable g volume x y := fun x y => hgi.intervalIntegrable
    have hφ1 : ContDiff ℝ 1 φ := φ.contDiff.of_le (by exact_mod_cast le_top)
    have hφ0 : ∀ t, t ∉ tsupport φ → φ t = 0 := fun t ht => image_eq_zero_of_notMem_tsupport ht
    have hφ'0 : ∀ t, t ∉ tsupport φ → deriv φ t = 0 := fun t ht =>
      Function.notMem_support.1 fun h' => ht (support_deriv_subset h')
    have hIBP := setIntegral_deriv_smul_primitive hgi (fun t ht => indicator_of_notMem ht h)
      hφ1 hK
    -- the left side
    have hL : ∫ x in (Ω : Set ℝ), fderiv ℝ φ x 1 • P x =
        ∫ x in Ioo a b, deriv φ x • P x := by
      simp_rw [fderiv_apply_one_eq_deriv]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      · intro x hx; rw [hφ'0 x fun h' => hx (hK h'), zero_smul]
      · intro x hx; rw [hφ'0 x fun h' => hx (φ.tsupport_subset h'), zero_smul]
    have hP : ∀ x ∈ Ioo a b, P x = (∫ t in a..x, g t) - ∫ t in a..c, g t := by
      intro x hx
      rw [intervalIntegral.integral_interval_sub_left (hgii a x) (hgii a c)]
      refine intervalIntegral.integral_congr fun t ht => ?_
      exact (indicator_of_mem ((ordConnected_Ioo).uIcc_subset hcab hx ht) h).symm
    have hcontg : Continuous fun x => ∫ t in a..x, g t :=
      intervalIntegral.continuous_primitive hgii a
    have hint1 : IntegrableOn (fun x => deriv φ x • ∫ t in a..x, g t) (Ioo a b) :=
      (((hφ1.continuous_deriv le_rfl).smul hcontg).continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    have hint2 : IntegrableOn (fun x => deriv φ x • ∫ t in a..c, g t) (Ioo a b) :=
      (((hφ1.continuous_deriv le_rfl).smul continuous_const).continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    have hderiv0 : ∫ x in Ioo a b, deriv φ x = 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab',
        intervalIntegral.integral_deriv_eq_sub (fun x _ => (hφ1.differentiable one_ne_zero) x)
          ((hφ1.continuous_deriv le_rfl).intervalIntegrable _ _),
        hφ0 a fun h' => (hK h').1.false, hφ0 b fun h' => (hK h').2.false, sub_zero]
    have hR : ∫ x in (Ω : Set ℝ), φ x • h x = ∫ x in Ioo a b, φ x • g x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      · congr 1; funext x
        by_cases hx : x ∈ Ioo a b
        · simp only [g, indicator_of_mem hx]
        · rw [hφ0 x fun h' => hx (hK h'), zero_smul, zero_smul]
      · intro x hx; rw [hφ0 x fun h' => hx (hK h'), zero_smul]
      · intro x hx; rw [hφ0 x fun h' => hx (φ.tsupport_subset h'), zero_smul]
    rw [hL, hR, ← hIBP,
      setIntegral_congr_fun measurableSet_Ioo fun x hx => by rw [hP x hx, smul_sub],
      integral_sub hint1 hint2, integral_smul_const, hderiv0, zero_smul, sub_zero]
  refine ⟨hDf, fun v => ?_⟩
  have := h1.smul_direction v
  simp only [smul_eq_mul, mul_one] at this
  convert this using 1
  funext x
  simp

/-- **The absolutely continuous representative**: for `Ω ⊆ ℝ` open and preconnected, a function
`f` with a weak differential `Df` on `Ω` agrees a.e. on `Ω` with a function `g` continuous on `Ω`
satisfying `g x - g y = ∫_y^x Df(t) 1 dt` for all `x, y ∈ Ω`. -/
theorem HasWeakFDeriv.exists_continuousOn_ae_eq_integral (hΩ : IsPreconnected (Ω : Set ℝ))
    {f : ℝ → F} {Df : ℝ → ℝ →L[ℝ] F} (h : HasWeakFDeriv volume Ω f Df) :
    ∃ g : ℝ → F, ContinuousOn g Ω ∧ g =ᵐ[volume.restrict Ω] f ∧
      ∀ x ∈ (Ω : Set ℝ), ∀ y ∈ (Ω : Set ℝ), g x - g y = ∫ t in y..x, Df t 1 := by
  rcases (Ω : Set ℝ).eq_empty_or_nonempty with he | ⟨c, hc⟩
  · refine ⟨f, by rw [he]; exact continuousOn_empty _, by rw [he, Measure.restrict_empty],
      fun x hx => by rw [he] at hx; exact absurd hx (notMem_empty x)⟩
  have hh : LocallyIntegrableOn (fun t => Df t 1) Ω := (h.2 1).2.1
  obtain ⟨hPc, hPD⟩ := hasWeakFDeriv_primitive hΩ hc hh
  set P : ℝ → F := fun x => ∫ t in c..x, Df t 1
  have hD : HasWeakFDeriv volume Ω (f - P) 0 := (h.sub hPD).congr_ae EventuallyEq.rfl
    (Eventually.of_forall fun x => ContinuousLinearMap.ext_ring (by simp))
  obtain ⟨C, hC⟩ := exists_ae_eq_const_of_hasWeakFDeriv_zero (μ := volume) hΩ hD
  have hint : ∀ x ∈ (Ω : Set ℝ), IntervalIntegrable (fun t => Df t 1) volume c x :=
    fun x hx => (hh.integrableOn_compact_subset (hΩ.ordConnected.uIcc_subset hc hx)
      isCompact_uIcc).intervalIntegrable
  refine ⟨fun x => P x + C, hPc.add continuousOn_const, hC.mono fun x hx => ?_,
    fun x hx y hy => ?_⟩
  · simp only [Pi.sub_apply] at hx
    rw [← hx]
    show P x + (f x - P x) = f x
    abel
  · simp only [P, add_sub_add_right_eq_sub]
    exact intervalIntegral.integral_interval_sub_left (hint x hx) (hint y hy)

/-- **One-dimensional Sobolev functions are continuous**: for `Ω ⊆ ℝ` open and preconnected and
`f ∈ W^{k,p}(Ω; F)`, `k ≥ 1`, any `p`, `f` agrees a.e. on `Ω` with a function `g` continuous on
`Ω` with `g x - g y = ∫_y^x f'(t) dt` for `x, y ∈ Ω` (`f' = Df(·) 1` the weak derivative). -/
theorem MemWkp.exists_continuousOn_ae_eq_integral (hΩ : IsPreconnected (Ω : Set ℝ)) {p : ℝ≥0∞}
    {k : ℕ} {f : ℝ → F} (hf : MemWkp volume Ω p k f) (hk : 1 ≤ k) :
    ∃ g : ℝ → F, ContinuousOn g Ω ∧ g =ᵐ[volume.restrict Ω] f ∧
      ∀ x ∈ (Ω : Set ℝ), ∀ y ∈ (Ω : Set ℝ), g x - g y = ∫ t in y..x, weakFDeriv volume Ω f t 1 :=
  (hf.hasWeakFDeriv_weakFDeriv hk).exists_continuousOn_ae_eq_integral hΩ

/-! ### Weak derivatives along `1` -/

/-- **Primitives are weakly differentiable**: on a connected open set `Ω ⊆ ℝ`, for `t₀ ∈ Ω` and
`g ∈ L¹_loc(Ω; F)`, the primitive `t ↦ ∫_{t₀}^t g` has weak derivative `g`. -/
theorem hasWeakLineDeriv_intervalIntegral {Ω : Opens ℝ} (hΩ : IsPreconnected (Ω : Set ℝ))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ω) {g : ℝ → F} (hg : LocallyIntegrableOn g Ω) :
    HasWeakLineDeriv volume Ω (fun t => ∫ s in t₀..t, g s) 1 g := by
  simpa using (hasWeakFDeriv_primitive hΩ ht₀ hg).2.2 1

/-- **A function with a weak derivative is a primitive**: if `g` is a weak derivative of `f` on a
connected open set `Ω ⊆ ℝ` and `t₀ ∈ Ω`, then `f = C + ∫_{t₀}^t g` a.e. on `Ω` for a constant
`C`. -/
theorem HasWeakLineDeriv.exists_ae_eq_add_intervalIntegral {Ω : Opens ℝ}
    (hΩ : IsPreconnected (Ω : Set ℝ)) {t₀ : ℝ} (ht₀ : t₀ ∈ Ω) {f g : ℝ → F}
    (h : HasWeakLineDeriv volume Ω f 1 g) :
    ∃ C : F, ∀ᵐ t ∂volume.restrict Ω, f t = C + ∫ s in t₀..t, g s := by
  -- in dimension one the weak derivative along `1` determines the weak differential
  have hD : HasWeakFDeriv volume Ω f
      (fun x => ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (g x)) := by
    rw [hasWeakFDeriv_iff_basis (Module.Basis.singleton Unit ℝ)]
    refine ⟨h.1, (hasWeakFDeriv_primitive hΩ ht₀ h.2.1).2.1, fun i => ?_⟩
    rw [Module.Basis.singleton_apply]
    simpa using h
  obtain ⟨G, -, hGf, hG⟩ := hD.exists_continuousOn_ae_eq_integral hΩ
  refine ⟨G t₀, ?_⟩
  filter_upwards [hGf, ae_restrict_mem Ω.isOpen.measurableSet] with t hGt ht
  rw [← hGt, ← sub_eq_iff_eq_add', hG t ht t₀ ht₀]
  simp

/-- **A function with a weak derivative in `L¹(a, b)` is a primitive**: if `g ∈ L¹(a, b)` is a weak
derivative of `f` on `(a, b)`, then `f = C + ∫_a^t g` a.e. on `(a, b)`. -/
theorem HasWeakLineDeriv.exists_ae_eq_add_intervalIntegral_of_integrableOn {a b : ℝ}
    (hab : a < b) {f g : ℝ → F} (h : HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ f 1 g)
    (hg : IntegrableOn g (Ioo a b)) :
    ∃ C : F, ∀ᵐ t ∂volume.restrict (Ioo a b), f t = C + ∫ s in a..t, g s := by
  obtain ⟨t₀, ht₀⟩ : ∃ t, t ∈ Ioo a b := ⟨(a + b) / 2, by constructor <;> linarith⟩
  obtain ⟨C, hC⟩ := h.exists_ae_eq_add_intervalIntegral (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
    isPreconnected_Ioo ht₀
  have hii : ∀ t ∈ Ioo a b, IntervalIntegrable g volume a t := fun t ht =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2
      (hg.mono_set fun x hx => ⟨hx.1, hx.2.trans_lt ht.2⟩)
  refine ⟨C - ∫ s in a..t₀, g s, (ae_restrict_mem measurableSet_Ioo).mp (hC.mono ?_)⟩
  intro t ht htI
  rw [ht, ← intervalIntegral.integral_interval_sub_left (hii t htI) (hii t₀ ht₀)]
  abel

/-! ### Jumps -/

/-- **A jump excludes a weak derivative.** If, off the point `c`, `u = G + 1_{(c, ∞)} F` near `c`,
where `G` and `F` are of class `C¹` at `c` and `F c ≠ 0`, then `u` has no weak derivative on any
open set containing `c`. -/
theorem not_hasWeakLineDeriv_of_jump {Ω : Opens ℝ} {c : ℝ} (hc : c ∈ Ω) {G F u : ℝ → ℝ}
    (hG : ContDiffAt ℝ 1 G c) (hF : ContDiffAt ℝ 1 F c) (hFc : F c ≠ 0)
    (hu : u =ᶠ[𝓝[≠] c] fun x => G x + (Ioi c).indicator F x) (g : ℝ → ℝ) :
    ¬ HasWeakLineDeriv volume Ω u 1 g := by
  intro h
  have hev := ((((hG.eventually (by simp)).and (hF.eventually (by simp))).and
    (hF.continuousAt.eventually_ne hFc)).and (Ω.isOpen.mem_nhds hc)).and
    (eventually_nhdsWithin_iff.1 hu)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  let Ω' : Opens ℝ := ⟨ball c δ, isOpen_ball⟩
  have hΩ' : Ω' ≤ Ω := fun x hx => (hball x hx).1.2
  have hG' : ContDiffOn ℝ 1 G Ω' := fun x hx => (hball x hx).1.1.1.1.contDiffWithinAt
  have hF' : ContDiffOn ℝ 1 F Ω' := fun x hx => (hball x hx).1.1.1.2.contDiffWithinAt
  have hψ : ContDiffOn ℝ 1 (fun x => (F x)⁻¹) Ω' := hF'.inv fun x hx => (hball x hx).1.1.2
  have h' := ((h.mono hΩ').sub (hasWeakLineDeriv_of_contDiffOn hG' 1)).smul_of_contDiffOn hψ
  refine not_hasWeakLineDeriv_indicator_Ioi (Ω := Ω') (c := c) (mem_ball_self hδ) _
    (h'.congr_ae ?_ (ae_eq_refl _))
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
    simp [ae_iff]
  refine (ae_restrict_of_ae hne).mp (ae_restrict_of_forall_mem isOpen_ball.measurableSet ?_)
  intro x hx hxc
  have hux := (hball x hx).2 hxc
  have hFx := (hball x hx).1.1.2
  simp only [Pi.sub_apply, hux, add_sub_cancel_left, smul_eq_mul]
  by_cases hxi : x ∈ Ioi c <;> simp [hxi, hFx]

/-- **The sign function has no weak derivative** on an open set containing `0`. -/
theorem not_hasWeakLineDeriv_sign {Ω : Opens ℝ} (hc : (0 : ℝ) ∈ Ω) (g : ℝ → ℝ) :
    ¬ HasWeakLineDeriv volume Ω Real.sign 1 g := by
  refine not_hasWeakLineDeriv_of_jump hc (G := fun _ => -1) (F := fun _ => 2) contDiffAt_const
    contDiffAt_const two_ne_zero ?_ g
  filter_upwards [self_mem_nhdsWithin] with x hx
  rcases lt_or_gt_of_ne hx with hx | hx
  · simp [Real.sign_of_neg hx, not_lt.2 hx.le]
  · simp [Real.sign_of_pos hx, hx]; norm_num

end PDEResLib
