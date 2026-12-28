import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PDE.FunctionSpaces.SobolevSpace.ZeroTraceSpaces
import PDE.Background.FunctionalAnalysis.HilbertWeakCompactness
import PDE.FunctionSpaces.SobolevSpace.MollificationCore

/-!
# Rellich–Kondrachov compactness (G3) - assembly

Target: for bounded open `U`, every bounded sequence in `H¹₀(U)` has a subsequence whose
`L²`-projections converge strongly in `L²(U)`.  Architecture (weak-subsequence-first):

1. extract a weakly convergent subsequence via the Hilbert-space lemma
   (`bounded_seq_weak_subseq_in_hilbert`);
2. for the differences `v_j` split `‖toLp v_j‖ ≤ ‖toLp v_j − mollify_ε v_j‖ + ‖mollify_ε v_j‖`;
3. the first term is `≲ ε·‖v_j‖_{H¹}` uniformly - `eLpNorm_mollify_sub_le` (G3b) +
   `eLpNorm_fderiv_le_sum` + `isWeakMultiDerivU_one_of_Cc` (G3b-ibp) on `Cc∞`
   representatives, extended to `H¹₀` by density;
4. for fixed `ε` the second term tends to `0` by weak convergence + dominated convergence
   (kernel pairings are continuous functionals; supports live in the fixed compact
   `closure U + ball ε`, using boundedness of `U`).

This file uses the focused `ZeroTraceSpaces` and `MollificationCore` interfaces. It does not
depend on the Sobolev-specific `mollify_weakDeriv` compatibility theorem.
-/

open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-! ## Bridges between the `W^{k,p}` layer and the mollification layer -/

/-- The `Lp` element `WkpU.toLp f` carries literally the same a.e. class as `f`. -/
lemma WkpU.toLp_val {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    [Fact (1 ≤ p)] (f : WkpU d k p U hU) :
    ((WkpU.toLp f : Lp ℝ p (μU d U)) : (Fin d → ℝ) →ₘ[μU d U] ℝ) = f.val.val :=
  AEEqFun.mk_coeFn _

/-- The Sobolev `eNorm` is the `ENNReal` version of the norm. -/
lemma WkpU.eNorm_eq_ofReal_norm {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)}
    {hU : IsOpen U} [Fact (1 ≤ p)] (f : WkpU d k p U hU) :
    WkpU.eNorm k p f = ENNReal.ofReal ‖f‖ := by
  have h1 : ‖f‖ = (WkpU.eNorm k p f).toReal := rfl
  rw [h1, ENNReal.ofReal_toReal (WkpU.eNorm_ne_top f)]

/-- **The order-1 weak derivative of a base-set element is classical**: if `u ∈ W^{1,2}`
has the `Cc∞` representative `φ`, its weak `s`-derivative is (the class of) the classical
directional derivative of `φ`.  G3b-ibp (`isWeakMultiDerivU_one_of_Cc`) + uniqueness. -/
lemma weakDeriv_eq_classical_of_rep {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    {u : WkpU d 1 2 U hU} {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U)
    (hrep : (u.val.val : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] φ)
    (s : Fin 1 → Fin d) (hn : ((1 : ℕ+) : ℕ) ≤ 1) :
    (WkpU.weakDeriv u 1 hn s : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x ↦ (iteratedFDeriv ℝ 1 φ x) (unitSeq s) := by
  obtain ⟨hDcomp, hDsupp, hDsmooth⟩ := id (FderivCcinfty s hφ)
  have hDcont : Continuous fun x ↦ (iteratedFDeriv ℝ 1 φ x) (unitSeq s) :=
    hDsmooth.continuous
  have hDmem : MemLp (fun x ↦ (iteratedFDeriv ℝ 1 φ x) (unitSeq s)) 1 volume :=
    hDcont.memLp_of_hasCompactSupport hDcomp
  have hmk_mem : (AEEqFun.mk (fun x ↦ (iteratedFDeriv ℝ 1 φ x) (unitSeq s))
      hDcont.aestronglyMeasurable : (Fin d → ℝ) →ₘ[μU d U] ℝ) ∈ Lp_locU d 1 U := by
    intro C hC hCU
    refine (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
      (AEEqFun.coeFn_mk _ _))).mpr ?_
    exact hDmem.mono_measure Measure.restrict_le_self
  set Df : Lp_locU d 1 U := ⟨_, hmk_mem⟩ with hDfdef
  have hDf_coe : ((Df : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x ↦ (iteratedFDeriv ℝ 1 φ x) (unitSeq s) := AEEqFun.coeFn_mk _ _
  have hIs : IsWeakMultiDerivU U s u.val Df :=
    isWeakMultiDerivU_one_of_Cc hU hφ s hrep hDf_coe
  have huniq := WeakmultiderivU_unique hU s u.val (WkpU.hasWeakDeriv u 1 hn s) Df hIs
  exact huniq.trans hDf_coe

/-- **Mollification error for base-set elements in the Sobolev norm** (Cc∞ level of G3b):
`‖u − mollify u‖_{L²(U)} ≤ rOut · d · ‖u‖_{W^{1,2}}`. -/
theorem eLpNorm_sub_mollify_of_rep {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (φb : ContDiffBump (0 : Fin d → ℝ))
    {u : WkpU d 1 2 U hU} {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U)
    (hrep : (u.val.val : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] φ) :
    eLpNorm (fun x ↦ (u.val.val : (Fin d → ℝ) → ℝ) x - mollify φb U u.val.val x)
        2 (μU d U)
      ≤ ENNReal.ofReal φb.rOut * ((d : ℕ) : ℝ≥0∞) * WkpU.eNorm 1 2 u := by
  obtain ⟨hφcomp, hφsupp, hφsmooth⟩ := id hφ
  have hφc1 : ContDiff ℝ 1 φ := hφsmooth.of_le (by exact_mod_cast le_top)
  have hn : ((1 : ℕ+) : ℕ) ≤ 1 := le_rfl
  -- pass to the representative, to `volume`, flip, and apply G3b
  have h1 : eLpNorm (fun x ↦ (u.val.val : (Fin d → ℝ) → ℝ) x - mollify φb U u.val.val x)
      2 (μU d U) = eLpNorm (fun x ↦ φ x - mollify φb U u.val.val x) 2 (μU d U) := by
    refine eLpNorm_congr_ae (hrep.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx]
  have h2 : eLpNorm (fun x ↦ φ x - mollify φb U u.val.val x) 2 (μU d U)
      ≤ eLpNorm (fun x ↦ φ x - mollify φb U u.val.val x) 2 volume :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  have h3 : eLpNorm (fun x ↦ φ x - mollify φb U u.val.val x) 2 volume
      = eLpNorm (fun x ↦ mollify φb U u.val.val x - φ x) 2 volume := by
    refine Eq.trans ?_
      (eLpNorm_neg (fun x ↦ mollify φb U u.val.val x - φ x) 2 volume)
    refine eLpNorm_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.neg_apply]
    ring
  have h4 := eLpNorm_mollify_sub_le φb hU (f := u.val.val) hrep hφ
  -- per direction: the classical partial is the weak derivative, and its `L²` norm is
  -- bounded by the Sobolev norm
  have h5 : ∀ i : Fin d,
      eLpNorm (fun x ↦ fderiv ℝ φ x (Pi.single i 1)) 2 volume ≤ WkpU.eNorm 1 2 u := by
    intro i
    obtain ⟨hDcomp, hDsupp, hDsmooth⟩ := id (FderivCcinfty (fun _ : Fin 1 ↦ i) hφ)
    have hDe : (fun x ↦ fderiv ℝ φ x (Pi.single i 1))
        = fun x ↦ (iteratedFDeriv ℝ 1 φ x) (unitSeq (fun _ : Fin 1 ↦ i)) := by
      funext x
      rw [iteratedFDeriv_one_apply]
      rfl
    have hind : (fun x ↦ (iteratedFDeriv ℝ 1 φ x) (unitSeq (fun _ : Fin 1 ↦ i)))
        = U.indicator fun x ↦ (iteratedFDeriv ℝ 1 φ x) (unitSeq (fun _ : Fin 1 ↦ i)) := by
      funext z
      by_cases hz : z ∈ U
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        exact image_eq_zero_of_notMem_tsupport
          (f := fun x ↦ (iteratedFDeriv ℝ 1 φ x) (unitSeq (fun _ : Fin 1 ↦ i)))
          fun hmem ↦ hz (hDsupp hmem)
    have hstep : eLpNorm (fun x ↦ (iteratedFDeriv ℝ 1 φ x) (unitSeq (fun _ : Fin 1 ↦ i)))
        2 volume
        = eLpNorm (fun x ↦ (iteratedFDeriv ℝ 1 φ x) (unitSeq (fun _ : Fin 1 ↦ i)))
        2 (μU d U) := by
      conv_lhs => rw [hind]
      exact eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet.nullMeasurableSet
    rw [hDe, hstep]
    have hid := weakDeriv_eq_classical_of_rep hφ hrep (fun _ : Fin 1 ↦ i) hn
    rw [eLpNorm_congr_ae hid.symm, WkpU.eLpNorm_weakDeriv_eq u 1 hn (fun _ : Fin 1 ↦ i)]
    exact WkpU.derivELpNorm_le_eNorm u 1 hn (fun _ : Fin 1 ↦ i)
  have h6 : eLpNorm (fun x ↦ ‖fderiv ℝ φ x‖) 2 volume
      ≤ ((d : ℕ) : ℝ≥0∞) * WkpU.eNorm 1 2 u := by
    refine (eLpNorm_fderiv_le_sum hφc1).trans ?_
    calc (∑ i : Fin d, eLpNorm (fun x ↦ fderiv ℝ φ x (Pi.single i 1)) 2 volume)
        ≤ ∑ _i : Fin d, WkpU.eNorm 1 2 u := Finset.sum_le_sum fun i _ ↦ h5 i
      _ = ((d : ℕ) : ℝ≥0∞) * WkpU.eNorm 1 2 u := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1]
  refine h2.trans ?_
  rw [h3]
  refine h4.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right h6 _

/-! ## Density extension: the mollification error bound on all of `W^{1,2}₀` -/

/-- The `L²` seminorm of the underlying class is bounded by the Sobolev norm. -/
lemma WkpU.eLpNorm_coe_le {U : Set (Fin d → ℝ)} {hU : IsOpen U} (f : WkpU d 1 2 U hU) :
    eLpNorm ((f.val.val : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) 2 (μU d U)
      ≤ ENNReal.ofReal ‖f‖ := by
  refine le_trans (le_of_eq ?_)
    ((WkpU.derivELpNorm_zero_le_eNorm f).trans_eq (WkpU.eNorm_eq_ofReal_norm f))
  rfl

/-- The `L²` seminorm of a difference of classes is bounded by the Sobolev distance. -/
lemma WkpU.eLpNorm_coe_sub_le {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f g : WkpU d 1 2 U hU) :
    eLpNorm (fun x ↦ (f.val.val : (Fin d → ℝ) → ℝ) x
        - (g.val.val : (Fin d → ℝ) → ℝ) x) 2 (μU d U)
      ≤ ENNReal.ofReal ‖f - g‖ := by
  have hval : (f - g).val.val = f.val.val - g.val.val := rfl
  have hae : (fun x ↦ (f.val.val : (Fin d → ℝ) → ℝ) x
      - (g.val.val : (Fin d → ℝ) → ℝ) x)
      =ᵐ[μU d U] (((f - g).val.val : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) := by
    rw [hval]
    filter_upwards [AEEqFun.coeFn_sub f.val.val g.val.val] with x hx
    rw [hx]
    rfl
  rw [eLpNorm_congr_ae hae]
  exact WkpU.eLpNorm_coe_le (f - g)

/-- **Mollification error bound on `W^{1,2}₀(U)`** (G3b, full):
`‖v − mollify v‖_{L²(U)} ≤ rOut · d · ‖v‖_{W^{1,2}}` for every `v` in the closure of the
test-function classes.  Density: both sides are continuous along `W^{1,2}` convergence
(the projection and the mollification are non-expansive). -/
theorem eLpNorm_sub_mollify_of_mem_WkpU0 {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (φb : ContDiffBump (0 : Fin d → ℝ))
    {v : WkpU d 1 2 U hU} (hv : v ∈ WkpU0 d 1 2 U hU) :
    eLpNorm (fun x ↦ (v.val.val : (Fin d → ℝ) → ℝ) x - mollify φb U v.val.val x)
        2 (μU d U)
      ≤ ENNReal.ofReal φb.rOut * ((d : ℕ) : ℝ≥0∞) * WkpU.eNorm 1 2 v := by
  have hv' : v ∈ closure (WkpU0.baseSet d 1 2 U hU) := hv
  rw [mem_closure_iff_seq_limit] at hv'
  obtain ⟨w, hw_mem, hw_lim⟩ := hv'
  set K : ℝ≥0∞ := ENNReal.ofReal φb.rOut * ((d : ℕ) : ℝ≥0∞) + 2 with hK
  -- the target inequality holds with an extra `K·‖w n − v‖` slack, for every n
  have hbound : ∀ n,
      eLpNorm (fun x ↦ (v.val.val : (Fin d → ℝ) → ℝ) x - mollify φb U v.val.val x)
          2 (μU d U)
        ≤ ENNReal.ofReal φb.rOut * ((d : ℕ) : ℝ≥0∞) * WkpU.eNorm 1 2 v
            + K * ENNReal.ofReal ‖w n - v‖ := by
    intro n
    obtain ⟨φ, hφ, hφrep⟩ := hw_mem n
    have hMwn : Continuous (mollify φb U (w n).val.val) :=
      (mollify_contDiff φb hU (WkpU.memLp (w n)) (n := 1)).continuous
    have hMv : Continuous (mollify φb U v.val.val) :=
      (mollify_contDiff φb hU (WkpU.memLp v) (n := 1)).continuous
    have hA : AEStronglyMeasurable
        (fun x ↦ (v.val.val : (Fin d → ℝ) → ℝ) x
          - ((w n).val.val : (Fin d → ℝ) → ℝ) x) (μU d U) :=
      v.val.val.aestronglyMeasurable.sub (w n).val.val.aestronglyMeasurable
    have hB : AEStronglyMeasurable
        (fun x ↦ ((w n).val.val : (Fin d → ℝ) → ℝ) x - mollify φb U (w n).val.val x)
        (μU d U) :=
      (w n).val.val.aestronglyMeasurable.sub hMwn.aestronglyMeasurable
    have hC : AEStronglyMeasurable
        (fun x ↦ mollify φb U (w n).val.val x - mollify φb U v.val.val x) (μU d U) :=
      hMwn.aestronglyMeasurable.sub hMv.aestronglyMeasurable
    have hsplit : (fun x ↦ (v.val.val : (Fin d → ℝ) → ℝ) x - mollify φb U v.val.val x)
        = (fun x ↦ (v.val.val : (Fin d → ℝ) → ℝ) x
            - ((w n).val.val : (Fin d → ℝ) → ℝ) x)
          + ((fun x ↦ ((w n).val.val : (Fin d → ℝ) → ℝ) x
              - mollify φb U (w n).val.val x)
            + fun x ↦ mollify φb U (w n).val.val x - mollify φb U v.val.val x) := by
      funext x
      simp only [Pi.add_apply]
      ring
    -- the three pieces
    have hAbound : eLpNorm (fun x ↦ (v.val.val : (Fin d → ℝ) → ℝ) x
        - ((w n).val.val : (Fin d → ℝ) → ℝ) x) 2 (μU d U)
        ≤ ENNReal.ofReal ‖w n - v‖ := by
      refine (WkpU.eLpNorm_coe_sub_le v (w n)).trans (le_of_eq ?_)
      exact congrArg ENNReal.ofReal (norm_sub_rev v (w n))
    have hBbound : eLpNorm (fun x ↦ ((w n).val.val : (Fin d → ℝ) → ℝ) x
        - mollify φb U (w n).val.val x) 2 (μU d U)
        ≤ ENNReal.ofReal φb.rOut * ((d : ℕ) : ℝ≥0∞) * WkpU.eNorm 1 2 v
          + ENNReal.ofReal φb.rOut * ((d : ℕ) : ℝ≥0∞) * ENNReal.ofReal ‖w n - v‖ := by
      refine (eLpNorm_sub_mollify_of_rep φb hφ hφrep).trans ?_
      rw [← mul_add]
      refine mul_le_mul_right ?_ _
      have htri : ‖w n‖ ≤ ‖v‖ + ‖w n - v‖ := by
        have h_eq : w n = v + (w n - v) := by abel
        calc ‖w n‖ = ‖v + (w n - v)‖ := by rw [← h_eq]
          _ ≤ ‖v‖ + ‖w n - v‖ := norm_add_le _ _
      calc WkpU.eNorm 1 2 (w n) = ENNReal.ofReal ‖w n‖ := WkpU.eNorm_eq_ofReal_norm _
        _ ≤ ENNReal.ofReal (‖v‖ + ‖w n - v‖) := ENNReal.ofReal_le_ofReal htri
        _ ≤ ENNReal.ofReal ‖v‖ + ENNReal.ofReal ‖w n - v‖ := ENNReal.ofReal_add_le
        _ = WkpU.eNorm 1 2 v + ENNReal.ofReal ‖w n - v‖ := by
            rw [WkpU.eNorm_eq_ofReal_norm]
    have hCbound : eLpNorm (fun x ↦ mollify φb U (w n).val.val x
        - mollify φb U v.val.val x) 2 (μU d U)
        ≤ ENNReal.ofReal ‖w n - v‖ := by
      have hC_eq : (fun x ↦ mollify φb U (w n).val.val x - mollify φb U v.val.val x)
          = mollify φb U ((w n).val.val - v.val.val) := by
        funext x
        rw [mollify_sub φb hU (WkpU.memLp (w n)) (WkpU.memLp v) x]
      have hval : (w n).val.val - v.val.val = ((w n) - v).val.val := rfl
      calc eLpNorm (fun x ↦ mollify φb U (w n).val.val x - mollify φb U v.val.val x)
            2 (μU d U)
          ≤ eLpNorm (fun x ↦ mollify φb U (w n).val.val x - mollify φb U v.val.val x)
            2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = eLpNorm (mollify φb U ((w n).val.val - v.val.val)) 2 volume := by rw [hC_eq]
        _ ≤ eLpNorm (((w n).val.val - v.val.val : (Fin d → ℝ) →ₘ[μU d U] ℝ) :
              (Fin d → ℝ) → ℝ) 2 (μU d U) :=
            eLpNorm_mollify_le φb hU (by norm_num) (by norm_num) (by norm_num) _
        _ ≤ ENNReal.ofReal ‖w n - v‖ := by
            rw [hval]
            exact WkpU.eLpNorm_coe_le ((w n) - v)
    calc eLpNorm (fun x ↦ (v.val.val : (Fin d → ℝ) → ℝ) x - mollify φb U v.val.val x)
          2 (μU d U)
        = eLpNorm ((fun x ↦ (v.val.val : (Fin d → ℝ) → ℝ) x
            - ((w n).val.val : (Fin d → ℝ) → ℝ) x)
          + ((fun x ↦ ((w n).val.val : (Fin d → ℝ) → ℝ) x
              - mollify φb U (w n).val.val x)
            + fun x ↦ mollify φb U (w n).val.val x - mollify φb U v.val.val x))
          2 (μU d U) := by rw [← hsplit]
      _ ≤ eLpNorm (fun x ↦ (v.val.val : (Fin d → ℝ) → ℝ) x
            - ((w n).val.val : (Fin d → ℝ) → ℝ) x) 2 (μU d U)
          + eLpNorm ((fun x ↦ ((w n).val.val : (Fin d → ℝ) → ℝ) x
              - mollify φb U (w n).val.val x)
            + fun x ↦ mollify φb U (w n).val.val x - mollify φb U v.val.val x)
            2 (μU d U) := eLpNorm_add_le one_le_two
      _ ≤ eLpNorm (fun x ↦ (v.val.val : (Fin d → ℝ) → ℝ) x
            - ((w n).val.val : (Fin d → ℝ) → ℝ) x) 2 (μU d U)
          + (eLpNorm (fun x ↦ ((w n).val.val : (Fin d → ℝ) → ℝ) x
              - mollify φb U (w n).val.val x) 2 (μU d U)
            + eLpNorm (fun x ↦ mollify φb U (w n).val.val x
              - mollify φb U v.val.val x) 2 (μU d U)) :=
          add_le_add le_rfl (eLpNorm_add_le one_le_two)
      _ ≤ ENNReal.ofReal ‖w n - v‖
          + ((ENNReal.ofReal φb.rOut * ((d : ℕ) : ℝ≥0∞) * WkpU.eNorm 1 2 v
              + ENNReal.ofReal φb.rOut * ((d : ℕ) : ℝ≥0∞) * ENNReal.ofReal ‖w n - v‖)
            + ENNReal.ofReal ‖w n - v‖) :=
          add_le_add hAbound (add_le_add hBbound hCbound)
      _ = ENNReal.ofReal φb.rOut * ((d : ℕ) : ℝ≥0∞) * WkpU.eNorm 1 2 v
            + K * ENNReal.ofReal ‖w n - v‖ := by
          rw [hK]
          ring
  -- send `n → ∞`: the slack vanishes
  have hK_ne_top : K ≠ ⊤ := by
    rw [hK]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _),
        ENNReal.ofNat_ne_top⟩
  have hnorm0 : Tendsto (fun n ↦ ‖w n - v‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hw_lim
  have hslack : Tendsto (fun n ↦ K * ENNReal.ofReal ‖w n - v‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ENNReal.ofReal ‖w n - v‖) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal hnorm0
      rwa [ENNReal.ofReal_zero] at this
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr hK_ne_top)
    rwa [mul_zero] at h2
  have htend : Tendsto (fun n ↦
      ENNReal.ofReal φb.rOut * ((d : ℕ) : ℝ≥0∞) * WkpU.eNorm 1 2 v
        + K * ENNReal.ofReal ‖w n - v‖) atTop
      (𝓝 (ENNReal.ofReal φb.rOut * ((d : ℕ) : ℝ≥0∞) * WkpU.eNorm 1 2 v)) := by
    have := (tendsto_const_nhds (x := ENNReal.ofReal φb.rOut * ((d : ℕ) : ℝ≥0∞)
      * WkpU.eNorm 1 2 v) (f := atTop)).add hslack
    rwa [add_zero] at this
  exact ge_of_tendsto' htend hbound

/-! ## The kernel pairing: mollification against a weakly convergent sequence -/

/-- The shifted mollification kernel `t ↦ η(x − t)` as an element of `L²(U)`. -/
noncomputable def kernelLp (φb : ContDiffBump (0 : Fin d → ℝ)) (U : Set (Fin d → ℝ))
    (x : Fin d → ℝ) : Lp ℝ 2 (μU d U) :=
  MemLp.toLp (fun t ↦ φb.normed volume (x - t))
    (((φb.continuous_normed.comp
        (continuous_const.sub continuous_id)).memLp_of_hasCompactSupport
      (IsCompact.of_isClosed_subset (isCompact_closedBall x φb.rOut) (isClosed_tsupport _)
        (tsupport_normed_shift_subset φb x))).mono_measure Measure.restrict_le_self)

/-- **Mollification is the `L²(U)` pairing with the shifted kernel.** -/
lemma mollify_eq_inner (φb : ContDiffBump (0 : Fin d → ℝ)) (hU : IsOpen U)
    (w : Lp ℝ 2 (μU d U)) (x : Fin d → ℝ) :
    mollify φb U (w : (Fin d → ℝ) →ₘ[μU d U] ℝ) x = inner ℝ w (kernelLp φb U x) := by
  rw [mollify_eq_integral_muU φb hU _ x, L2.inner_def]
  refine integral_congr_ae ?_
  have hcoe : ⇑(kernelLp φb U x) =ᵐ[μU d U] fun t ↦ φb.normed volume (x - t) := by
    simp only [kernelLp]
    exact MemLp.coeFn_toLp _
  filter_upwards [hcoe] with t ht
  rw [ht, RCLike.inner_apply, RCLike.conj_to_real, smul_eq_mul]
  exact mul_comm _ _

/-- **Dominated convergence for mollified weak limits**: if `y j ⇀ a` weakly in `L²(U)`
with `U` bounded, then `mollify (y j) → mollify a` strongly in `L²(U)` for each fixed
mollifier.  Pointwise convergence comes from pairing with the kernel; the uniform bound
`‖y j − a‖·‖kernel‖` dominates on the finite measure. -/
lemma tendsto_eLpNorm_mollify_sub_of_weak {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (φb : ContDiffBump (0 : Fin d → ℝ)) (hUbdd : Bornology.IsBounded U)
    {y : ℕ → Lp ℝ 2 (μU d U)} {a : Lp ℝ 2 (μU d U)} {C : ℝ}
    (hybdd : ∀ j, ‖y j‖ ≤ C)
    (hweak : ∀ v : Lp ℝ 2 (μU d U),
      Tendsto (fun j ↦ inner ℝ (y j) v) atTop (𝓝 (inner ℝ a v))) :
    Tendsto (fun j ↦ eLpNorm
        (fun x ↦ mollify φb U (y j : (Fin d → ℝ) →ₘ[μU d U] ℝ) x
          - mollify φb U (a : (Fin d → ℝ) →ₘ[μU d U] ℝ) x) 2 (μU d U))
      atTop (𝓝 0) := by
  haveI : IsFiniteMeasure (μU d U) := by
    obtain ⟨R, hR⟩ := hUbdd.subset_closedBall 0
    constructor
    calc μU d U Set.univ = volume U := by rw [μU, Measure.restrict_apply_univ]
      _ ≤ volume (Metric.closedBall 0 R) := measure_mono hR
      _ < ⊤ := (isCompact_closedBall 0 R).measure_lt_top
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hybdd 0)
  have hηmem : MemLp (φb.normed volume) 2 volume :=
    (φb.continuous_normed (μ := volume)).memLp_of_hasCompactSupport
      (φb.hasCompactSupport_normed (μ := volume))
  set Kb := (eLpNorm (φb.normed volume) 2 volume).toReal with hKb
  -- uniform kernel bound
  have hker_norm : ∀ x, ‖kernelLp φb U x‖ ≤ Kb := by
    intro x
    rw [Lp.norm_def]
    have h1 : eLpNorm (⇑(kernelLp φb U x)) 2 (μU d U)
        = eLpNorm (fun t ↦ φb.normed volume (x - t)) 2 (μU d U) := by
      refine eLpNorm_congr_ae ?_
      simp only [kernelLp]
      exact MemLp.coeFn_toLp _
    have h2 : eLpNorm (fun t ↦ φb.normed volume (x - t)) 2 (μU d U)
        ≤ eLpNorm (fun t ↦ φb.normed volume (x - t)) 2 volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    have h3 : eLpNorm (fun t ↦ φb.normed volume (x - t)) 2 volume
        = eLpNorm (φb.normed volume) 2 volume := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
          (show Continuous fun t ↦ φb.normed volume (x - t) from
            φb.continuous_normed.comp (continuous_const.sub continuous_id)).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
          φb.continuous_normed.aestronglyMeasurable]
      congr 1
      have hm : Measurable fun t : Fin d → ℝ ↦
          ‖φb.normed volume t‖ₑ ^ ((2:ℝ≥0∞)).toReal :=
        (ENNReal.continuous_rpow_const.measurable).comp
          (φb.continuous_normed.measurable.enorm)
      exact lintegral_comp_const_sub hm x
    exact ENNReal.toReal_mono hηmem.eLpNorm_lt_top.ne (h1.le.trans (h2.trans h3.le))
  -- pointwise convergence via the pairing
  have hpt : ∀ x, Tendsto (fun j ↦
      mollify φb U (y j : (Fin d → ℝ) →ₘ[μU d U] ℝ) x
        - mollify φb U (a : (Fin d → ℝ) →ₘ[μU d U] ℝ) x) atTop (𝓝 0) := by
    intro x
    have h2 := (hweak (kernelLp φb U x)).sub_const (inner ℝ a (kernelLp φb U x))
    rw [sub_self] at h2
    refine h2.congr fun j ↦ ?_
    rw [mollify_eq_inner φb hU (y j) x, mollify_eq_inner φb hU a x]
  -- uniform bound via Cauchy–Schwarz
  set D := (C + ‖a‖) * Kb with hD
  have hDbd : ∀ j x, |mollify φb U (y j : (Fin d → ℝ) →ₘ[μU d U] ℝ) x
      - mollify φb U (a : (Fin d → ℝ) →ₘ[μU d U] ℝ) x| ≤ D := by
    intro j x
    rw [mollify_eq_inner φb hU (y j) x, mollify_eq_inner φb hU a x, ← inner_sub_left]
    calc |inner ℝ (y j - a) (kernelLp φb U x)|
        ≤ ‖y j - a‖ * ‖kernelLp φb U x‖ := abs_real_inner_le_norm _ _
      _ ≤ (C + ‖a‖) * Kb := by
          refine mul_le_mul ?_ (hker_norm x) (norm_nonneg _)
            (add_nonneg hC0 (norm_nonneg a))
          exact (norm_sub_le _ _).trans (add_le_add (hybdd j) le_rfl)
  -- measurability of the squared enorms
  have hFmeas : ∀ j, Measurable fun x ↦
      ‖mollify φb U (y j : (Fin d → ℝ) →ₘ[μU d U] ℝ) x
        - mollify φb U (a : (Fin d → ℝ) →ₘ[μU d U] ℝ) x‖ₑ ^ (2:ℝ) := by
    intro j
    have hcj : Continuous fun x ↦
        mollify φb U (y j : (Fin d → ℝ) →ₘ[μU d U] ℝ) x
          - mollify φb U (a : (Fin d → ℝ) →ₘ[μU d U] ℝ) x :=
      ((mollify_contDiff φb hU (Lp.memLp (y j)) (n := 1)).continuous).sub
        ((mollify_contDiff φb hU (Lp.memLp a) (n := 1)).continuous)
    exact (ENNReal.continuous_rpow_const.measurable).comp hcj.enorm.measurable
  -- lintegral-level dominated convergence
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := μU d U)
    (F := fun j x ↦ ‖mollify φb U (y j : (Fin d → ℝ) →ₘ[μU d U] ℝ) x
      - mollify φb U (a : (Fin d → ℝ) →ₘ[μU d U] ℝ) x‖ₑ ^ (2:ℝ))
    (f := fun _ ↦ 0)
    (fun _ ↦ ENNReal.ofReal D ^ (2:ℝ)) hFmeas
    (fun j ↦ Filter.Eventually.of_forall fun x ↦ by
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [← enorm_norm, Real.norm_eq_abs, Real.enorm_of_nonneg (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hDbd j x))
    (by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        (measure_ne_top _ _))
    (Filter.Eventually.of_forall fun x ↦ by
      have h1 := (hpt x).abs
      rw [abs_zero] at h1
      have h2 : Tendsto (fun j ↦ ENNReal.ofReal
          |mollify φb U (y j : (Fin d → ℝ) →ₘ[μU d U] ℝ) x
            - mollify φb U (a : (Fin d → ℝ) →ₘ[μU d U] ℝ) x|) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal h1
        rwa [ENNReal.ofReal_zero] at this
      have h3 := ((ENNReal.continuous_rpow_const (y := (2:ℝ))).tendsto
        (0 : ℝ≥0∞)).comp h2
      rw [show ((0:ℝ≥0∞) ^ (2:ℝ)) = 0 from ENNReal.zero_rpow_of_pos (by norm_num)] at h3
      refine h3.congr fun j ↦ ?_
      dsimp only [Function.comp]
      congr 1
      rw [← enorm_norm, Real.norm_eq_abs, Real.enorm_of_nonneg (abs_nonneg _)])
  rw [lintegral_zero] at hlim
  -- back to the eLpNorm
  have h4 := ((ENNReal.continuous_rpow_const (y := 1/(2:ℝ))).tendsto (0 : ℝ≥0∞)).comp hlim
  rw [show ((0:ℝ≥0∞) ^ (1/(2:ℝ))) = 0 from ENNReal.zero_rpow_of_pos (by norm_num)] at h4
  refine h4.congr fun j ↦ ?_
  dsimp only [Function.comp]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (((mollify_contDiff φb hU (Lp.memLp (y j)) (n := 1)).continuous).fun_sub
      ((mollify_contDiff φb hU (Lp.memLp a) (n := 1)).continuous)).aestronglyMeasurable]
  have htwo : ((2:ℝ≥0∞).toReal) = (2:ℝ) := by norm_num
  rw [htwo]

/-! ## Rellich–Kondrachov -/

/-- **Rellich–Kondrachov compactness (G3)**: for a bounded open `U ⊆ ℝᵈ`, every bounded
sequence in `H¹₀(U)` has a subsequence whose `L²`-projections converge strongly in
`L²(U)`.

Architecture (weak-subsequence-first): extract a weakly convergent subsequence of the
`L²`-projections (`bounded_seq_weak_subseq_in_hilbert` - separability of `L²(U)` is
proven, no `H¹₀`-separability needed); show the subsequence is `L²`-Cauchy by splitting
through a mollification of radius `r`: the mollification error is `≤ r·d·2C` uniformly
(`eLpNorm_sub_mollify_of_mem_WkpU0`), while for fixed `r` the mollified sequence
converges strongly by weak convergence of the kernel pairings + dominated convergence
(`tendsto_eLpNorm_mollify_sub_of_weak`, using boundedness of `U` for the finite
measure).  If `L²(U)` happens to be finite-dimensional the statement is direct
Bolzano–Weierstrass. -/
theorem rellich_kondrachov {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (hUbdd : Bornology.IsBounded U)
    (u : ℕ → H1U0 d U hU) {C : ℝ} (hbdd : ∀ n, ‖u n‖ ≤ C) :
    ∃ (m : ℕ → ℕ) (a : Lp ℝ 2 (μU d U)), StrictMono m ∧
      Tendsto (fun j ↦ WkpU.toLp (u (m j)).val) atTop (𝓝 a) := by
  have hybdd : ∀ n, ‖WkpU.toLp (u n).val‖ ≤ C := fun n ↦
    (WkpU.norm_toLp_le (u n).val).trans (hbdd n)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hybdd 0)
  by_cases hfd : FiniteDimensional ℝ (Lp ℝ 2 (μU d U))
  · -- finite-dimensional `L²`: direct Bolzano–Weierstrass
    haveI := hfd
    obtain ⟨a, -, m, hm, hconv⟩ := tendsto_subseq_of_bounded
      (Metric.isBounded_closedBall (x := (0 : Lp ℝ 2 (μU d U))) (r := C))
      (fun n ↦ mem_closedBall_zero_iff.mpr (hybdd n))
    exact ⟨m, a, hm, hconv⟩
  · -- infinite-dimensional: weak subsequence + mollifier splitting
    obtain ⟨m, a, hm, hweak⟩ := bounded_seq_weak_subseq_in_hilbert hfd hybdd
    have hybdd' : ∀ j, ‖WkpU.toLp (u (m j)).val‖ ≤ C := fun j ↦ hybdd (m j)
    have hcauchy : CauchySeq (fun j ↦ WkpU.toLp (u (m j)).val) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      -- mollifier radius: `r · 2Cd ≤ ε/3`
      set r : ℝ := ε / (3 * (2 * C * ((d : ℕ) : ℝ) + 1)) with hr
      have hcd : (0:ℝ) ≤ 2 * C * ((d : ℕ) : ℝ) :=
        mul_nonneg (mul_nonneg (by norm_num) hC0) (Nat.cast_nonneg _)
      have hden : (0:ℝ) < 3 * (2 * C * ((d : ℕ) : ℝ) + 1) := by linarith
      have hr_pos : 0 < r := div_pos hε hden
      set φb : ContDiffBump (0 : Fin d → ℝ) :=
        ⟨r/2, r, half_pos hr_pos, half_lt_self hr_pos⟩ with hφbdef
      have hrOut : φb.rOut = r := rfl
      have hrmain : r * (2 * C * ((d : ℕ) : ℝ)) ≤ ε / 3 := by
        rw [hr, div_mul_eq_mul_div, div_le_iff₀ hden]
        have hrhs : ε / 3 * (3 * (2 * C * ((d : ℕ) : ℝ) + 1))
            = ε * (2 * C * ((d : ℕ) : ℝ)) + ε := by ring
        rw [hrhs]
        linarith [hε.le]
      -- dominated convergence for this fixed mollifier
      have hDCT := tendsto_eLpNorm_mollify_sub_of_weak hU φb hUbdd hybdd' hweak
      have hev := hDCT.eventually_lt_const
        (ENNReal.ofReal_pos.mpr (by positivity : (0:ℝ) < ε/6))
      rw [eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      refine ⟨N, fun p hp q hq ↦ ?_⟩
      set v : WkpU d 1 2 U hU := (u (m p)).val - (u (m q)).val with hvdef
      have hv0 : v ∈ WkpU0 d 1 2 U hU := Submodule.sub_mem _ (u (m p)).2 (u (m q)).2
      -- the distance is the class `eLpNorm`
      have hsub : WkpU.toLp (u (m p)).val - WkpU.toLp (u (m q)).val = WkpU.toLp v :=
        (WkpU.toLp_sub _ _).symm
      have hdist : dist (WkpU.toLp (u (m p)).val) (WkpU.toLp (u (m q)).val)
          = (eLpNorm ((v.val.val : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
              2 (μU d U)).toReal := by
        rw [dist_eq_norm, hsub, Lp.norm_def]
        congr 1
        exact eLpNorm_congr_ae (WkpU.memLp v).coeFn_toLp
      -- the class of `v` is the difference of the projected subsequence elements
      have hvclass : v.val.val
          = ((WkpU.toLp (u (m p)).val : Lp ℝ 2 (μU d U)) : (Fin d → ℝ) →ₘ[μU d U] ℝ)
            - ((WkpU.toLp (u (m q)).val : Lp ℝ 2 (μU d U)) : (Fin d → ℝ) →ₘ[μU d U] ℝ) := by
        rw [WkpU.toLp_val, WkpU.toLp_val]
        exact rfl
      have hmoll_cont : Continuous (mollify φb U v.val.val) :=
        (mollify_contDiff φb hU (WkpU.memLp v) (n := 1)).continuous
      -- split off the mollification
      have hsplitv : ((v.val.val : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
          = (fun x ↦ ((v.val.val : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) x
              - mollify φb U v.val.val x)
            + fun x ↦ mollify φb U v.val.val x := by
        funext x
        simp only [Pi.add_apply]
        ring
      -- piece 1: the uniform mollification error
      have hpiece1 : eLpNorm (fun x ↦
          ((v.val.val : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) x
            - mollify φb U v.val.val x) 2 (μU d U) ≤ ENNReal.ofReal (ε/3) := by
        refine (eLpNorm_sub_mollify_of_mem_WkpU0 φb hv0).trans ?_
        have hnv : ‖v‖ ≤ 2 * C := by
          calc ‖v‖ ≤ ‖(u (m p)).val‖ + ‖(u (m q)).val‖ := norm_sub_le _ _
            _ ≤ C + C := add_le_add (hbdd (m p)) (hbdd (m q))
            _ = 2 * C := by ring
        have hcollapse : ENNReal.ofReal (r * ((d:ℕ):ℝ) * ‖v‖)
            = ENNReal.ofReal φb.rOut * ((d:ℕ) : ℝ≥0∞) * WkpU.eNorm 1 2 v := by
          rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ r * ((d:ℕ):ℝ)),
            ENNReal.ofReal_mul hr_pos.le, ENNReal.ofReal_natCast,
            ← WkpU.eNorm_eq_ofReal_norm, hrOut]
        rw [← hcollapse]
        refine ENNReal.ofReal_le_ofReal ?_
        calc r * ((d:ℕ):ℝ) * ‖v‖
            ≤ r * ((d:ℕ):ℝ) * (2*C) :=
              mul_le_mul_of_nonneg_left hnv (by positivity)
          _ = r * (2 * C * ((d:ℕ):ℝ)) := by ring
          _ ≤ ε/3 := hrmain
      -- piece 2: the mollified terms are close for large indices
      have hMp : Continuous (mollify φb U
          ((WkpU.toLp (u (m p)).val : Lp ℝ 2 (μU d U)) : (Fin d → ℝ) →ₘ[μU d U] ℝ)) :=
        (mollify_contDiff φb hU (Lp.memLp _) (n := 1)).continuous
      have hMq : Continuous (mollify φb U
          ((WkpU.toLp (u (m q)).val : Lp ℝ 2 (μU d U)) : (Fin d → ℝ) →ₘ[μU d U] ℝ)) :=
        (mollify_contDiff φb hU (Lp.memLp _) (n := 1)).continuous
      have hMa : Continuous (mollify φb U (a : (Fin d → ℝ) →ₘ[μU d U] ℝ)) :=
        (mollify_contDiff φb hU (Lp.memLp a) (n := 1)).continuous
      have hpiece2 : eLpNorm (fun x ↦ mollify φb U v.val.val x) 2 (μU d U)
          ≤ ENNReal.ofReal (ε/6) + ENNReal.ofReal (ε/6) := by
        have heq : (fun x ↦ mollify φb U v.val.val x)
            = (fun x ↦ mollify φb U
                ((WkpU.toLp (u (m p)).val : Lp ℝ 2 (μU d U)) :
                  (Fin d → ℝ) →ₘ[μU d U] ℝ) x
                - mollify φb U (a : (Fin d → ℝ) →ₘ[μU d U] ℝ) x)
              + fun x ↦ mollify φb U (a : (Fin d → ℝ) →ₘ[μU d U] ℝ) x
                - mollify φb U
                  ((WkpU.toLp (u (m q)).val : Lp ℝ 2 (μU d U)) :
                    (Fin d → ℝ) →ₘ[μU d U] ℝ) x := by
          funext x
          simp only [Pi.add_apply]
          rw [hvclass, mollify_sub φb hU (Lp.memLp _) (Lp.memLp _) x]
          ring
        rw [heq]
        refine le_trans (eLpNorm_add_le one_le_two) ?_
        refine add_le_add (le_of_lt (hN p hp)) ?_
        have hflip : eLpNorm (fun x ↦ mollify φb U (a : (Fin d → ℝ) →ₘ[μU d U] ℝ) x
            - mollify φb U ((WkpU.toLp (u (m q)).val : Lp ℝ 2 (μU d U)) :
              (Fin d → ℝ) →ₘ[μU d U] ℝ) x) 2 (μU d U)
            = eLpNorm (fun x ↦ mollify φb U
                ((WkpU.toLp (u (m q)).val : Lp ℝ 2 (μU d U)) :
                  (Fin d → ℝ) →ₘ[μU d U] ℝ) x
              - mollify φb U (a : (Fin d → ℝ) →ₘ[μU d U] ℝ) x) 2 (μU d U) := by
          refine Eq.trans ?_ (eLpNorm_neg (fun x ↦ mollify φb U
            ((WkpU.toLp (u (m q)).val : Lp ℝ 2 (μU d U)) :
              (Fin d → ℝ) →ₘ[μU d U] ℝ) x
            - mollify φb U (a : (Fin d → ℝ) →ₘ[μU d U] ℝ) x) 2 (μU d U))
          refine eLpNorm_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only [Pi.neg_apply]
          ring
        rw [hflip]
        exact le_of_lt (hN q hq)
      -- combine and convert to the real distance
      have hEbound : eLpNorm ((v.val.val : (Fin d → ℝ) →ₘ[μU d U] ℝ) :
          (Fin d → ℝ) → ℝ) 2 (μU d U)
          ≤ ENNReal.ofReal (ε/3) + (ENNReal.ofReal (ε/6) + ENNReal.ofReal (ε/6)) := by
        calc eLpNorm ((v.val.val : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
              2 (μU d U)
            = eLpNorm ((fun x ↦
                ((v.val.val : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) x
                  - mollify φb U v.val.val x)
              + fun x ↦ mollify φb U v.val.val x) 2 (μU d U) := by rw [← hsplitv]
          _ ≤ eLpNorm (fun x ↦
                ((v.val.val : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) x
                  - mollify φb U v.val.val x) 2 (μU d U)
              + eLpNorm (fun x ↦ mollify φb U v.val.val x) 2 (μU d U) :=
              eLpNorm_add_le one_le_two
          _ ≤ ENNReal.ofReal (ε/3) + (ENNReal.ofReal (ε/6) + ENNReal.ofReal (ε/6)) :=
              add_le_add hpiece1 hpiece2
      rw [hdist]
      have hle : (eLpNorm ((v.val.val : (Fin d → ℝ) →ₘ[μU d U] ℝ) :
          (Fin d → ℝ) → ℝ) 2 (μU d U)).toReal ≤ ε/3 + (ε/6 + ε/6) := by
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
        refine hEbound.trans (le_of_eq ?_)
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
      have hlt : ε/3 + (ε/6 + ε/6) < ε := by linarith
      exact lt_of_le_of_lt hle hlt
    obtain ⟨a', ha'⟩ := cauchySeq_tendsto_of_complete hcauchy
    exact ⟨m, a', hm, ha'⟩

/-! ## G3d: the inclusion `H¹₀(U) ↪ L²(U)` is a compact operator -/

/-- The inclusion `H¹₀(U) → L²(U)` as a continuous linear map. -/
noncomputable def H1U0.toL2CLM {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    H1U0 d U hU →L[ℝ] Lp ℝ 2 (μU d U) :=
  WkpU.toLpCLM.comp (Submodule.subtypeL (WkpU0 d 1 2 U hU))

@[simp] lemma H1U0.toL2CLM_apply {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (u : H1U0 d U hU) : H1U0.toL2CLM u = WkpU.toLp u.val := rfl

/-- **G3d: the inclusion `H¹₀(U) ↪ L²(U)` is a compact operator** for bounded `U` - the
operator-theoretic form of Rellich–Kondrachov, ready for the compact-self-adjoint spectral
theorem.  Sequential compactness of the closed image of the unit ball via
`rellich_kondrachov` + a `1/n` approximation argument. -/
theorem isCompactOperator_toL2CLM {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (hUbdd : Bornology.IsBounded U) :
    IsCompactOperator (H1U0.toL2CLM (d := d) (U := U) (hU := hU)) := by
  refine ⟨closure (⇑(H1U0.toL2CLM (d := d) (U := U) (hU := hU)) '' Metric.closedBall 0 1), ?_, ?_⟩
  · refine IsSeqCompact.isCompact ?_
    intro x hx
    have happrox : ∀ n : ℕ, ∃ u : H1U0 d U hU, ‖u‖ ≤ 1 ∧
        dist (x n) (H1U0.toL2CLM u) < 1/(n+1 : ℝ) := by
      intro n
      have hxn := hx n
      rw [Metric.mem_closure_iff] at hxn
      obtain ⟨y, hy_mem, hy_dist⟩ := hxn (1/(n+1 : ℝ)) (by positivity)
      obtain ⟨u, hu_ball, hu_eq⟩ := hy_mem
      exact ⟨u, mem_closedBall_zero_iff.mp hu_ball, by rwa [hu_eq]⟩
    choose u hu_norm hu_dist using happrox
    obtain ⟨m, a, hm, hconv⟩ := rellich_kondrachov hUbdd u hu_norm
    have hconv' : Tendsto (fun j ↦ H1U0.toL2CLM (u (m j))) atTop (𝓝 a) := hconv
    refine ⟨a, ?_, m, hm, ?_⟩
    · refine mem_closure_of_tendsto hconv' (Filter.Eventually.of_forall fun j ↦ ?_)
      exact ⟨u (m j), mem_closedBall_zero_iff.mpr (hu_norm (m j)), rfl⟩
    · rw [tendsto_iff_dist_tendsto_zero]
      have hg : Tendsto (fun j : ℕ ↦ 1/(j+1 : ℝ)
          + dist (H1U0.toL2CLM (u (m j))) a) atTop (𝓝 0) := by
        have h1 : Tendsto (fun j : ℕ ↦ 1/(j+1 : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 : Tendsto (fun j ↦ dist (H1U0.toL2CLM (u (m j))) a) atTop (𝓝 0) :=
          tendsto_iff_dist_tendsto_zero.mp hconv'
        have h3 := h1.add h2
        rwa [add_zero] at h3
      refine squeeze_zero (fun j ↦ dist_nonneg) (fun j ↦ ?_) hg
      have htri : dist ((x ∘ m) j) a
          ≤ dist (x (m j)) (H1U0.toL2CLM (u (m j)))
            + dist (H1U0.toL2CLM (u (m j))) a := dist_triangle _ _ _
      refine htri.trans (add_le_add ?_ le_rfl)
      refine (hu_dist (m j)).le.trans ?_
      have hmj : (j : ℝ) + 1 ≤ (m j : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ hm.le_apply
      exact one_div_le_one_div_of_le (by positivity) hmj
  · refine Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) ?_
    intro z hz
    exact subset_closure ⟨z, hz, rfl⟩
