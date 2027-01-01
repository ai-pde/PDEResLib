import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex.Poincare
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.ProductRule
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.OneDimensional
import Mathlib.Basic.Real.Sign

/-!
# One-dimensional Sobolev functions: the absolutely continuous representative

Let `Ω ⊆ ℝ` be open and preconnected (an open interval, possibly unbounded) and `F` a real Banach
space. A function `f : ℝ → F` with a weak differential `Df` on `Ω` (so `f` and `Df` are locally
integrable on `Ω`) agrees a.e. on `Ω` with a function `g` continuous on `Ω` such that

  `g x - g y = ∫_y^x Df(t) 1 dt`   for all `x, y ∈ Ω`.

In particular every `f ∈ W^{1,p}(Ω; F)`, `1 ≤ p ≤ ∞`, has such a representative. No integrability
of `Df` up to the boundary of `Ω` is needed.

## Main results

* `PDEResLib.integral_deriv_smul_primitive`: integration by parts against a primitive,
  `∫ φ'(x) (∫_c^x g) dx = -∫ φ g` for `g ∈ L¹(ℝ)` and `φ ∈ C¹_c(ℝ)`.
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

/-- **Integration by parts against a primitive**: for `g ∈ L¹(ℝ; F)`, `c ∈ ℝ` and `φ ∈ C¹` with
compact support, `∫ φ'(x) (∫_c^x g) dx = -∫ φ g`. -/
theorem integral_deriv_smul_primitive {g : ℝ → F} (hg : Integrable g) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (c : ℝ) :
    ∫ x, deriv φ x • (∫ t in c..x, g t) = -∫ x, φ x • g x := by
  have hφ' : Integrable (deriv φ) :=
    (hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hφc.deriv
  set G : ℝ × ℝ → F := {z | z.2 ≤ z.1}.indicator fun z ↦ deriv φ z.1 • g z.2
  have hG : Integrable G (volume.prod volume) :=
    (hφ'.smul_prod hg).indicator (measurableSet_le measurable_snd measurable_fst)
  -- the two partial integrals of `G`
  have h1 (x) : ∫ t, G (x, t) = deriv φ x • ∫ t in Iic x, g t :=
    (integral_indicator measurableSet_Iic).trans (integral_smul (deriv φ x) g)
  have h2 (t) : ∫ x, G (x, t) = -(φ t • g t) := by
    refine (integral_indicator (measurableSet_Ici (a := t))).trans ?_
    refine (integral_smul_const (deriv φ) (g t)).trans ?_
    rw [integral_Ici_eq_integral_Ioi, hφc.integral_Ioi_deriv_eq hφ, neg_smul]
  have h3 : ∫ x, deriv φ x = 0 := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x ↦ (hφ.differentiable one_ne_zero x).hasDerivAt) hφ'
    (hφ.continuous.integrable_of_hasCompactSupport hφc)
  have h4 (x) : deriv φ x • (∫ t in c..x, g t) =
      (∫ t, G (x, t)) - deriv φ x • ∫ t in Iic c, g t := by
    rw [h1, ← smul_sub, intervalIntegral.integral_Iic_sub_Iic hg.integrableOn hg.integrableOn]
  simp_rw [h4]
  rw [integral_sub hG.integral_prod_left (hφ'.smul_const _), integral_smul_const, h3, zero_smul,
    sub_zero, integral_integral_swap (f := fun x t ↦ G (x, t)) hG]
  simp_rw [h2]
  exact integral_neg _

/-- **Integration by parts against a primitive**: for `g` integrable and vanishing off `(a, b)`,
and `φ ∈ C¹` with `tsupport φ ⊆ (a, b)`,
`∫_{(a,b)} φ'(x) (∫_a^x g) dx = -∫_{(a,b)} φ g`. -/
theorem setIntegral_deriv_smul_primitive {a b : ℝ} {g : ℝ → F} (hg : Integrable g)
    (hg0 : ∀ t, t ∉ Ioo a b → g t = 0) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφs : tsupport φ ⊆ Ioo a b) :
    ∫ x in Ioo a b, deriv φ x • (∫ t in a..x, g t) = -∫ x in Ioo a b, φ x • g x := by
  have hφc : HasCompactSupport φ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hφs.trans Ioo_subset_Icc_self)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφs (tsupport_deriv_subset h)), zero_smul],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hg0 x hx, smul_zero]]
  exact integral_deriv_smul_primitive hg hφ hφc a

/-- A compact subset `K` of an open preconnected set `Ω ⊆ ℝ`, together with a point `c ∈ Ω`, lies
in an open interval `(a, b)` with `[a, b] ⊆ Ω`. -/
theorem exists_Icc_subset_of_isCompact {Ω : Set ℝ} (hΩo : IsOpen Ω) (hΩ : IsPreconnected Ω)
    {K : Set ℝ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {c : ℝ} (hc : c ∈ Ω) :
    ∃ a b, Icc a b ⊆ Ω ∧ insert c K ⊆ Ioo a b := by
  have hK' : IsCompact (insert c K) := hK.insert c
  have hKΩ' : insert c K ⊆ Ω := insert_subset hc hKΩ
  have hne := insert_nonempty c K
  obtain ⟨a, ham, ha⟩ := (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (hΩo.mem_nhds
    (hKΩ' (hK'.sInf_mem hne))))).exists (f := 𝓝[<] (sInf (insert c K)))
  obtain ⟨b, hbM, hb⟩ := (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (hΩo.mem_nhds
    (hKΩ' (hK'.sSup_mem hne))))).exists (f := 𝓝[>] (sSup (insert c K)))
  exact ⟨a, b, hΩ.ordConnected.out ha hb, fun x hx ↦
    ⟨(show a < _ from ham).trans_le (csInf_le hK'.bddBelow hx),
      (le_csSup hK'.bddAbove hx).trans_lt (show _ < b from hbM)⟩⟩

variable {Ω : Opens ℝ}

/-- **The primitive is a weak antiderivative**: for `Ω ⊆ ℝ` open and preconnected, `c ∈ Ω` and `h`
locally integrable on `Ω`, the primitive `P x = ∫_c^x h` is continuous on `Ω` and has the weak
differential `x ↦ (v ↦ v • h x)` on `Ω`. -/
theorem hasWeakFDeriv_primitive (hΩ : IsPreconnected (Ω : Set ℝ)) {c : ℝ} (hc : c ∈ Ω)
    {h : ℝ → F} (hh : LocallyIntegrableOn h Ω) :
    ContinuousOn (fun x ↦ ∫ t in c..x, h t) Ω ∧
      HasWeakFDeriv volume Ω (fun x ↦ ∫ t in c..x, h t)
        (fun x ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (h x)) := by
  set P : ℝ → F := fun x ↦ ∫ t in c..x, h t
  -- near a compact set, `h` and `P` agree with an integrable function and its primitive
  have key {K : Set ℝ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) : ∃ g : ℝ → F, Integrable g ∧
      ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ x ∈ U, h x = g x ∧ P x = ∫ t in c..x, g t := by
    obtain ⟨a, b, hab, hsub⟩ := exists_Icc_subset_of_isCompact Ω.isOpen hΩ hK hKΩ hc
    exact ⟨(Ioo a b).indicator h, (integrable_indicator_iff measurableSet_Ioo).2
      ((hh.integrableOn_compact_subset hab isCompact_Icc).mono_set Ioo_subset_Icc_self),
      Ioo a b, isOpen_Ioo, (subset_insert _ _).trans hsub, fun x hx ↦
        ⟨(indicator_of_mem hx h).symm, intervalIntegral.integral_congr fun t ht ↦
          (indicator_of_mem (ordConnected_Ioo.uIcc_subset (hsub (mem_insert _ _)) hx ht) h).symm⟩⟩
  have hcont : ContinuousOn P Ω := fun x hx ↦ by
    obtain ⟨g, hg, U, hU, hxU, hP⟩ := key isCompact_singleton (singleton_subset_iff.2 hx)
    exact ((intervalIntegral.continuous_primitive (fun _ _ ↦ hg.intervalIntegrable)
      c).continuousAt.congr (Filter.mem_of_superset (hU.mem_nhds (hxU rfl)) fun y hy ↦
        (hP y hy).2.symm)).continuousWithinAt
  -- the weak derivative along `1`
  have h1 : HasWeakLineDeriv volume Ω P 1 h := by
    refine ⟨hcont.locallyIntegrableOn Ω.isOpen.measurableSet, hh, fun φ ↦ ?_⟩
    obtain ⟨g, hg, U, -, hU, hP⟩ := key φ.hasCompactSupport φ.tsupport_subset
    have h0 (x) (hx : x ∉ tsupport φ) : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have h0' (x) (hx : x ∉ tsupport φ) : deriv φ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h' ↦ hx (tsupport_deriv_subset h')
    simp_rw [fderiv_apply_one_eq_deriv]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [h0' x fun h' ↦ hx (φ.tsupport_subset h'), zero_smul],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [h0 x fun h' ↦ hx (φ.tsupport_subset h'), zero_smul]]
    convert integral_deriv_smul_primitive hg (φ.contDiff.of_le (by exact_mod_cast le_top))
      φ.hasCompactSupport c using 3 with x x
    · by_cases hx : x ∈ tsupport φ
      · rw [(hP x (hU hx)).2]
      · rw [h0' x hx, zero_smul, zero_smul]
    · funext x
      by_cases hx : x ∈ tsupport φ
      · rw [(hP x (hU hx)).1]
      · rw [h0 x hx, zero_smul, zero_smul]
  refine ⟨hcont, ContinuousLinearMap.locallyIntegrableOn_comp
    (StrongDual.smulRightL ℝ ℝ F (ContinuousLinearMap.id ℝ ℝ)) hh, fun v ↦ ?_⟩
  simpa [Pi.smul_def] using h1.smul_direction v

/-- **The absolutely continuous representative**: for `Ω ⊆ ℝ` open and preconnected, a function
`f` with a weak differential `Df` on `Ω` agrees a.e. on `Ω` with a function `g` continuous on `Ω`
satisfying `g x - g y = ∫_y^x Df(t) 1 dt` for all `x, y ∈ Ω`. -/
theorem HasWeakFDeriv.exists_continuousOn_ae_eq_integral (hΩ : IsPreconnected (Ω : Set ℝ))
    {f : ℝ → F} {Df : ℝ → ℝ →L[ℝ] F} (h : HasWeakFDeriv volume Ω f Df) :
    ∃ g : ℝ → F, ContinuousOn g Ω ∧ g =ᵐ[volume.restrict Ω] f ∧
      ∀ x ∈ (Ω : Set ℝ), ∀ y ∈ (Ω : Set ℝ), g x - g y = ∫ t in y..x, Df t 1 := by
  rcases (Ω : Set ℝ).eq_empty_or_nonempty with he | ⟨c, hc⟩
  · refine ⟨f, by rw [he]; exact continuousOn_empty _, by rw [he, Measure.restrict_empty],
      fun x hx ↦ by rw [he] at hx; exact absurd hx (notMem_empty x)⟩
  have hh : LocallyIntegrableOn (fun t ↦ Df t 1) Ω := (h.2 1).2.1
  obtain ⟨hPc, hPD⟩ := hasWeakFDeriv_primitive hΩ hc hh
  set P : ℝ → F := fun x ↦ ∫ t in c..x, Df t 1
  have hD : HasWeakFDeriv volume Ω (f - P) 0 := (h.sub hPD).congr_ae EventuallyEq.rfl
    (Eventually.of_forall fun x ↦ ContinuousLinearMap.ext_ring (by simp))
  obtain ⟨C, hC⟩ := exists_ae_eq_const_of_hasWeakFDeriv_zero (μ := volume) hΩ hD
  have hint : ∀ x ∈ (Ω : Set ℝ), IntervalIntegrable (fun t ↦ Df t 1) volume c x :=
    fun x hx ↦ (hh.integrableOn_compact_subset (hΩ.ordConnected.uIcc_subset hc hx)
      isCompact_uIcc).intervalIntegrable
  refine ⟨fun x ↦ P x + C, hPc.add continuousOn_const, hC.mono fun x hx ↦ ?_,
    fun x hx y hy ↦ ?_⟩
  · simp only [Pi.sub_apply] at hx
    rw [← hx]
    simp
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
    HasWeakLineDeriv volume Ω (fun t ↦ ∫ s in t₀..t, g s) 1 g := by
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
      (fun x ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (g x)) := by
    rw [hasWeakFDeriv_iff_basis (Module.Basis.singleton Unit ℝ)]
    refine ⟨h.1, (hasWeakFDeriv_primitive hΩ ht₀ h.2.1).2.1, fun i ↦ ?_⟩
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
  have hii : ∀ t ∈ Ioo a b, IntervalIntegrable g volume a t := fun t ht ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2
      (hg.mono_set fun x hx ↦ ⟨hx.1, hx.2.trans_lt ht.2⟩)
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
    (hu : u =ᶠ[𝓝[≠] c] fun x ↦ G x + (Ioi c).indicator F x) (g : ℝ → ℝ) :
    ¬ HasWeakLineDeriv volume Ω u 1 g := by
  intro h
  have hev := ((((hG.eventually (by simp)).and (hF.eventually (by simp))).and
    (hF.continuousAt.eventually_ne hFc)).and (Ω.isOpen.mem_nhds hc)).and
    (eventually_nhdsWithin_iff.1 hu)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  let Ω' : Opens ℝ := ⟨ball c δ, isOpen_ball⟩
  have hΩ' : Ω' ≤ Ω := fun x hx ↦ (hball x hx).1.2
  have hG' : ContDiffOn ℝ 1 G Ω' := fun x hx ↦ (hball x hx).1.1.1.1.contDiffWithinAt
  have hF' : ContDiffOn ℝ 1 F Ω' := fun x hx ↦ (hball x hx).1.1.1.2.contDiffWithinAt
  have hψ : ContDiffOn ℝ 1 (fun x ↦ (F x)⁻¹) Ω' := hF'.inv fun x hx ↦ (hball x hx).1.1.2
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
  refine not_hasWeakLineDeriv_of_jump hc (G := fun _ ↦ -1) (F := fun _ ↦ 2) contDiffAt_const
    contDiffAt_const two_ne_zero ?_ g
  filter_upwards [self_mem_nhdsWithin] with x hx
  rcases lt_or_gt_of_ne hx with hx | hx
  · simp [Real.sign_of_neg hx, not_lt.2 hx.le]
  · simp [Real.sign_of_pos hx, hx]; norm_num

end PDEResLib
