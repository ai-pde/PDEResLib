import PDEResLib.Galerkin.Hyperbolic.SecondOrder.Pointwise
import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.Calculus

/-!
# Second-order hyperbolic problems: uniqueness for the principal part (Evans' trick)

`pointwise_principal_eq_zero`: if `a₀` is symmetric, Lipschitz in `t` and satisfies the Gårding
inequality, the only pointwise solution of `u'' + A₀(t)u = 0` with `u(0) = 0`, `u'(0) = 0` is
`u = 0`.

Proof (Evans §7.2.2, Theorem 4, without lower-order terms): fix `s ∈ (0, T]` and test the equation
with `v(t) = ∫ₜˢ u(τ) dτ` (`t ≤ s`), which lies in `V` with `v' = −u`. Integrating by parts
(`⟨u'', v⟩` against the continuous representatives, `w̃(0) = 0`, `v(s) = 0`) and using the symmetry
of `a₀`, `½‖ιu(s)‖² + ½ a₀(0; v(0), v(0)) = −½ ∫₀ˢ ∂ₜa₀(t; v, v)`. With `|∂ₜa₀| ≤ K‖v‖²`, Gårding
and `W(t) = ∫₀ᵗ u`, an absorption argument on intervals of a fixed length `δ` (Evans' iteration)
gives `u = 0` on `[0, T]`.

The `V'`-valued integration by parts is done in `V` via the Riesz representative of `u''`
(`inner_primitive`, from the product rule `TimeDependent.integral_eq_sub_of_bilinear`); the
time-dependent energy `t ↦ a₀(t; v, v)` is handled by `form_energy` (absolute continuity and an
a.e. bound on its derivative).
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Product rule for two Bochner primitives `∫₀ᵗ y` and `c + ∫₀ᵗ q` in `V`. -/
private lemma inner_primitive {s : ℝ} (hs : 0 ≤ s) {y q : ℝ → V}
    (hy : IntervalIntegrable y volume 0 s) (hq : IntervalIntegrable q volume 0 s) (c : V)
    {v : ℝ → V} (hv : ∀ t, v t = c + ∫ τ in (0 : ℝ)..t, q τ) :
    IntervalIntegrable (fun t ↦ ⟪y t, v t⟫ + ⟪∫ τ in (0 : ℝ)..t, y τ, q t⟫) volume 0 s ∧
      ∫ t in (0 : ℝ)..s, (⟪y t, v t⟫ + ⟪∫ τ in (0 : ℝ)..t, y τ, q t⟫)
        = ⟪∫ τ in (0 : ℝ)..s, y τ, v s⟫ := by
  have hyI : IntegrableOn y (Ioo 0 s) := (intervalIntegrable_iff_integrableOn_Ioo_of_le hs).1 hy
  have hqI : IntegrableOn q (Ioo 0 s) := (intervalIntegrable_iff_integrableOn_Ioo_of_le hs).1 hq
  have hsub : ∀ {g : ℝ → V}, IntervalIntegrable g volume 0 s → ∀ x ∈ Icc 0 s, ∀ t ∈ Icc 0 s,
      (∫ τ in (0 : ℝ)..t, g τ) - ∫ τ in (0 : ℝ)..x, g τ = ∫ τ in x..t, g τ := fun hg x hx t ht ↦
    intervalIntegral.integral_interval_sub_left
      (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hs]; exact ht)))
      (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hs]; exact hx)))
  have hP := hsub hy
  have hQ : ∀ x ∈ Icc 0 s, ∀ t ∈ Icc 0 s, v t - v x = ∫ τ in x..t, q τ := fun x hx t ht ↦ by
    rw [hv t, hv x, add_sub_add_left_eq_sub, hsub hq x hx t ht]
  have h0 : (0 : ℝ) ∈ Icc 0 s := left_mem_Icc.2 hs
  refine ⟨(PDEResLib.TimeDependent.intervalIntegrable_bilinear_of_sub_eq_integral hs (innerSL ℝ)
    hyI hqI hQ).add (PDEResLib.TimeDependent.intervalIntegrable_bilinear_of_sub_eq_integral hs
      (innerSL ℝ).flip hqI hyI hP), ?_⟩
  have h := PDEResLib.TimeDependent.integral_eq_sub_of_bilinear (innerSL ℝ) hyI hqI hP hQ h0
    (right_mem_Icc.2 hs)
  simp only [intervalIntegral.integral_same, map_zero, zero_apply,
    sub_zero] at h
  exact h

omit [InnerProductSpace ℝ V] in
/-- Energy for a time-dependent symmetric form along `v = c + ∫₀ᵗ q`:
`|a(s; v, v) − a(r; v, v) − 2∫ᵣˢ a(q, v)| ≤ |K| ∫ᵣˢ ‖v‖²` (the `∂ₜa` error). -/
private lemma form_energy [NormedSpace ℝ V] {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {M K : ℝ}
    (hb : ∀ t x y, |a t x y| ≤ M * ‖x‖ * ‖y‖) (hsymm : ∀ t x y, a t x y = a t y x)
    (hlip : ∀ s t x y, |a t x y - a s x y| ≤ K * |t - s| * ‖x‖ * ‖y‖)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) {q : ℝ → V} (hq : IntervalIntegrable q volume 0 s)
    (c : V) {v : ℝ → V} (hv : ∀ t, v t = c + ∫ τ in (0 : ℝ)..t, q τ) :
    IntervalIntegrable (fun t ↦ a t (q t) (v t)) volume r s ∧
      |a s (v s) (v s) - a r (v r) (v r) - 2 * ∫ t in r..s, a t (q t) (v t)|
        ≤ |K| * ∫ t in r..s, ‖v t‖ ^ 2 := by
  have hs : 0 ≤ s := hr.trans hrs
  have hlip' : ∀ s t x y, |a t x y - a s x y| ≤ |K| * ‖x‖ * ‖y‖ * |t - s| := fun s t x y ↦
    (hlip s t x y).trans (by
      calc _ ≤ |K| * |t - s| * ‖x‖ * ‖y‖ := by gcongr; exact le_abs_self K
        _ = _ := by ring)
  have hmeas : ∀ x y, Measurable fun t ↦ a t x y := fun x y ↦
    (LipschitzWith.of_dist_le_mul (f := fun t ↦ a t x y)
      (K := Real.toNNReal (|K| * ‖x‖ * ‖y‖)) fun t t' ↦ by
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
        exact hlip' t' t _ _).continuous.measurable
  have hb' : ∀ t x y, |a t x y| ≤ |M| * ‖x‖ * ‖y‖ := fun t x y ↦
    (hb t x y).trans (by gcongr; exact le_abs_self M)
  have hvc : ContinuousOn v (uIcc 0 s) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ))
      (b := s) (f := q) ((intervalIntegrable_iff_integrableOn_Icc_of_le hs).1 hq |>.mono_set
        (by rw [uIcc_of_le hs]))
    exact (continuousOn_const.add h).congr fun t _ ↦ hv t
  obtain ⟨R, hR⟩ := isCompact_uIcc.exists_bound_of_continuousOn hvc
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 left_mem_uIcc)
  have hrI : uIcc r s ⊆ uIcc 0 s := uIcc_subset_uIcc (by rw [uIcc_of_le hs]; exact ⟨hr, hrs⟩)
    right_mem_uIcc
  -- integrability of `a(q, v)`
  have hI : IntervalIntegrable (fun t ↦ a t (q t) (v t)) volume 0 s := by
    refine (hq.norm.mul_const (|M| * R)).mono_fun' ?_ ?_
    · exact UniquenessAux.aestronglyMeasurable_apply_apply a hmeas hq.def'.aestronglyMeasurable
        ((hvc.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    · refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun τ hτ ↦ ?_)
      change ‖a τ (q τ) (v τ)‖ ≤ ‖q τ‖ * (|M| * R)
      rw [Real.norm_eq_abs]
      calc |a τ (q τ) (v τ)| ≤ |M| * ‖q τ‖ * ‖v τ‖ := hb' _ _ _
        _ ≤ |M| * ‖q τ‖ * R := by gcongr; exact hR τ (uIoc_subset_uIcc hτ)
        _ = ‖q τ‖ * (|M| * R) := by ring
  have hIrs := hI.mono_set hrI
  refine ⟨hIrs, ?_⟩
  -- absolute continuity of `E(t) = a(t; v t, v t)` on `[r, s]`
  set E : ℝ → ℝ := fun t ↦ a t (v t) (v t) with hE
  have hqrs := hq.mono_set hrI
  have hg : IntervalIntegrable (fun τ ↦ |K| * R ^ 2 + 2 * |M| * R * ‖q τ‖) volume r s :=
    intervalIntegrable_const.add (hqrs.norm.const_mul _)
  set N : ℝ → ℝ := fun x ↦ ∫ τ in r..x, (|K| * R ^ 2 + 2 * |M| * R * ‖q τ‖) with hN
  have hNac : AbsolutelyContinuousOnInterval N r s :=
    hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hkey : ∀ x ∈ uIcc r s, ∀ y ∈ uIcc r s, y ≤ x → |E x - E y| ≤ N x - N y := by
    intro x hx y hy hyx
    have hxy : IntervalIntegrable q volume y x := hqrs.mono_set (uIcc_subset_uIcc hy hx)
    have hsub : v x - v y = ∫ τ in y..x, q τ := by
      rw [hv x, hv y, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left (hq.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (hrI hx))) (hq.mono_set (uIcc_subset_uIcc left_mem_uIcc (hrI hy)))]
    have hNsub : N x - N y = |K| * R ^ 2 * (x - y) + 2 * |M| * R * ∫ τ in y..x, ‖q τ‖ := by
      rw [hN, intervalIntegral.integral_interval_sub_left (hg.mono_set (uIcc_subset_uIcc
        left_mem_uIcc hx)) (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc hy)),
        intervalIntegral.integral_add intervalIntegrable_const (hxy.norm.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
      ring
    have hd : ‖v x - v y‖ ≤ ∫ τ in y..x, ‖q τ‖ := by
      rw [hsub]; exact intervalIntegral.norm_integral_le_integral_norm hyx
    have hsplit : E x - E y = (a x (v x) (v x) - a y (v x) (v x))
        + (a y (v x - v y) (v x) + a y (v y) (v x - v y)) := by
      simp only [hE, map_sub, sub_apply]; ring
    have h1 := hlip' y x (v x) (v x)
    have h2 := hb' y (v x - v y) (v x)
    have h3 := hb' y (v y) (v x - v y)
    have hvx := hR x (hrI hx)
    have hvy := hR y (hrI hy)
    rw [hsplit, hNsub]
    calc _ ≤ |a x (v x) (v x) - a y (v x) (v x)| + (|a y (v x - v y) (v x)|
          + |a y (v y) (v x - v y)|) := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ |K| * R * R * (x - y) + (|M| * (∫ τ in y..x, ‖q τ‖) * R
          + |M| * R * (∫ τ in y..x, ‖q τ‖)) := by
        gcongr
        · exact h1.trans (by rw [abs_of_nonneg (sub_nonneg.2 hyx)]; gcongr)
        · exact h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) hvx
            (norm_nonneg _) (mul_nonneg (abs_nonneg _)
              (intervalIntegral.integral_nonneg hyx fun _ _ ↦ norm_nonneg _)))
        · exact h3.trans (by gcongr)
      _ = _ := by ring
  have hEac : AbsolutelyContinuousOnInterval E r s := by
    refine hNac.of_dist_le_mul zero_le_one fun x hx y hy ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total y x with h | h
    · exact (hkey x hx y hy h).trans (by rw [one_mul]; exact le_abs_self _)
    · rw [abs_sub_comm, abs_sub_comm (N x)]
      exact (hkey y hy x hx h).trans (by rw [one_mul]; exact le_abs_self _)
  -- the derivative of `E`
  have hderiv : ∀ᵐ t, t ∈ Ioc r s →
      ‖deriv E t - 2 * a t (q t) (v t)‖ ≤ |K| * ‖v t‖ ^ 2 := by
    filter_upwards [hq.ae_hasDerivAt_integral, hEac.ae_differentiableAt] with t h1 h2 ht
    have htI : t ∈ uIcc r s := by rw [uIcc_of_le hrs]; exact Ioc_subset_Icc_self ht
    have hvd : HasDerivAt v (q t) t := by
      have := (h1 (hrI htI) 0 left_mem_uIcc).const_add c
      rwa [← funext hv] at this
    have hgd := (a t).hasDerivAt_of_bilinear (fun _ ↦ hvd) (fun _ ↦ hvd)
    rw [hsymm t (v t) (q t), ← two_mul] at hgd
    have hd := (h2 htI).hasDerivAt.sub hgd
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ x in 𝓝 t, ‖v x‖ ^ 2 < ‖v t‖ ^ 2 + ε / (|K| + 1) :=
      (hvd.continuousAt.norm.pow 2).eventually_lt continuousAt_const
        (lt_add_of_pos_right _ (by positivity))
    have hle := hd.le_of_lip' (C := |K| * (‖v t‖ ^ 2 + ε / (|K| + 1))) (by positivity)
      (hev.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        have h := hlip' t x (v x) (v x)
        calc |E x - a t (v x) (v x) - (E t - a t (v t) (v t))|
            = |a x (v x) (v x) - a t (v x) (v x)| := by simp [hE]
          _ ≤ |K| * (‖v x‖ ^ 2) * |x - t| := by rw [sq, ← mul_assoc]; exact h
          _ ≤ _ := by gcongr)
    calc _ ≤ |K| * (‖v t‖ ^ 2 + ε / (|K| + 1)) := hle
      _ = |K| * ‖v t‖ ^ 2 + |K| / (|K| + 1) * ε := by ring
      _ ≤ |K| * ‖v t‖ ^ 2 + 1 * ε := by
        gcongr; rw [div_le_one (by positivity)]; linarith
      _ = _ := by ring
  -- integrate
  have hD := hEac.intervalIntegrable_deriv
  have hbd : IntervalIntegrable (fun t ↦ |K| * ‖v t‖ ^ 2) volume r s :=
    ((hvc.mono hrI).norm.pow 2).intervalIntegrable.const_mul _
  have h := intervalIntegral.norm_integral_le_of_norm_le hrs hderiv hbd
  rw [intervalIntegral.integral_sub hD (hIrs.const_mul 2), hEac.integral_deriv_eq_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    Real.norm_eq_abs] at h
  exact h


omit [CompleteSpace V] [InnerProductSpace ℝ V] in
/-- A family of functionals vanishing a.e. on each vector vanishes a.e. (`V` separable). -/
private lemma ae_eq_zero_of_forall [NormedSpace ℝ V]
    [TopologicalSpace.SeparableSpace V] {μ : Measure ℝ}
    {L : ℝ → StrongDual ℝ V} (h : ∀ x, ∀ᵐ t ∂μ, L t x = 0) : ∀ᵐ t ∂μ, L t = 0 := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense V
  filter_upwards [(ae_ball_iff hDc).2 fun x _ ↦ h x] with t ht
  exact ContinuousLinearMap.ext fun x ↦
    congrFun (Continuous.ext_on hDd (L t).continuous continuous_const ht) x

/-- Continuation in time: if `uc` and `W` vanish up to `r`, they vanish for a further time `δ` (step
in the proof of `pointwise_principal_eq_zero`). -/
private theorem pointwise_principal_eq_zero_hstep {V : Type u_1} {H : Type u_2}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {G : GelfandTriple V H}
    {a₀ a₁ : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {M K θ γ : ℝ} (ha : SecondOrderForm G a₀ a₁ M K θ γ) {T : ℝ}
    {u : ℝ → V} {uc : ℝ → H} (hucc : ContinuousOn uc (Icc 0 T))
    (huc_ae : ∀ᵐ (t : ℝ) ∂volume.restrict (Ioc 0 T), uc t = (G.ι : V → H) (u t))
    (hTI : uIcc 0 T = Icc 0 T) (huI : IntervalIntegrable u volume 0 T) {W : ℝ → V}
    (hW_def : W = fun t ↦ ∫ τ in (0 : ℝ)..t, u τ) (hWc : ContinuousOn W (Icc 0 T))
    (hkey : ∀ r s, 0 ≤ r → r ≤ s → s ≤ T → (∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) r)), u t = 0) → W r
    = 0 → ‖uc s‖ ^ 2 + a₀ r (W s) (W s) ≤ |K| * ∫ t in r..s, ‖W s - W t‖ ^ 2) (hθ : 0 < θ) {κ : ℝ}
    (hκ_def : κ = min 1 θ) (hκ0 : 0 < κ) (hκθ : κ ≤ θ) (hκ1 : κ ≤ 1) {δ : ℝ}
    (hδ_def : δ = κ / (4 * (|γ| + 4 * |K| + 1))) (hδ0 : 0 < δ) (hδc : (|γ| + 4 * |K|) * δ ≤ κ / 4)
    (hδ1 : δ ≤ 1) :
    ∀ r ∈ Icc 0 T, (∀ t ∈ Icc 0 r, uc t = 0 ∧ W t = 0) → ∀ t ∈ Icc r (min (r + δ) T), uc t = 0 ∧ W t
    = 0 := by
  subst hδ_def hκ_def hW_def
  set W : ℝ → V := fun t ↦ ∫ τ in (0 : ℝ)..t, u τ with hW_def
  set κ : ℝ := min 1 θ with hκ_def
  set δ : ℝ := κ / (4 * (|γ| + 4 * |K| + 1)) with hδ_def
  intro r hr hzero
  set R := min (r + δ) T with hR
  have hrR : r ≤ R := le_min (by linarith) hr.2
  have hRT : R ≤ T := min_le_right _ _
  have hRsub : Icc r R ⊆ Icc 0 T := Icc_subset_Icc hr.1 hRT
  have hWr : W r = 0 := (hzero r ⟨hr.1, le_rfl⟩).2
  have hu0 : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) r)), u t = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hr.2) huc_ae,
      ae_restrict_mem measurableSet_Ioc] with t h1 h2
    exact G.injective (by rw [← h1, (hzero t (Ioc_subset_Icc_self h2)).1, map_zero])
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hrR)
    ((hucc.mono hRsub).norm.add (hWc.mono hRsub).norm)
  have hmax' : ∀ t ∈ Icc r R, ‖uc t‖ + ‖W t‖ ≤ ‖uc s‖ + ‖W s‖ := fun t ht ↦ hmax ht
  have hsT : s ≤ T := hs.2.trans hRT
  have hsr : s - r ≤ δ := by have := hs.2.trans (min_le_left _ _); linarith
  have hk := hkey r s hr.1 hs.1 hsT hu0 hWr
  have hg := ha.garding r (W s)
  set ρ := ‖uc s‖ + ‖W s‖ with hρ
  have hsI : uIcc r s ⊆ uIcc 0 T := uIcc_subset_uIcc (by rw [hTI]; exact hr)
    (by rw [hTI]; exact ⟨hr.1.trans hs.1, hsT⟩)
  -- `‖ιW(s)‖ ≤ δρ`, since `ιW(s) = ∫ᵣˢ uc`
  have hιW : ‖G.ι (W s)‖ ≤ δ * ρ := by
    have h1 : W s = ∫ t in r..s, u t := by
      rw [← sub_zero (W s), ← hWr]
      exact intervalIntegral.integral_interval_sub_left
        (huI.mono_set (uIcc_subset_uIcc left_mem_uIcc (hsI right_mem_uIcc)))
        (huI.mono_set (uIcc_subset_uIcc left_mem_uIcc (hsI left_mem_uIcc)))
    have h2 : G.ι (W s) = ∫ t in r..s, uc t := by
      rw [h1, ← G.ι.intervalIntegral_comp_comm (huI.mono_set hsI)]
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hs.1]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 huc_ae] with t h ht
      exact (h ⟨hr.1.trans_lt ht.1, ht.2.trans hsT⟩).symm
    rw [h2]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ρ) fun t ht ↦ ?_).trans ?_
    · rw [uIoc_of_le hs.1] at ht
      linarith [hmax' t ⟨ht.1.le, ht.2.trans hs.2⟩, norm_nonneg (W t)]
    · rw [abs_of_nonneg (sub_nonneg.2 hs.1), mul_comm]
      exact mul_le_mul_of_nonneg_right hsr (add_nonneg (norm_nonneg _) (norm_nonneg _))
  -- `∫ᵣˢ ‖W(s) − W(t)‖² ≤ δ (2ρ)²`
  have hint : ∫ t in r..s, ‖W s - W t‖ ^ 2 ≤ δ * (2 * ρ) ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (2 * ρ) ^ 2)
      fun t ht ↦ ?_).trans ?_
    · rw [uIoc_of_le hs.1] at ht
      have h1 := hmax' t ⟨ht.1.le, ht.2.trans hs.2⟩
      rw [norm_pow, norm_norm]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      linarith [norm_nonneg (uc t), norm_nonneg (uc s)]
    · rw [abs_of_nonneg (sub_nonneg.2 hs.1), mul_comm]
      exact mul_le_mul_of_nonneg_right hsr (sq_nonneg _)
  -- absorb
  have hX : ‖uc s‖ ^ 2 + θ * ‖W s‖ ^ 2 ≤ (|γ| + 4 * |K|) * δ * ρ ^ 2 := by
    have e1 : γ * ‖G.ι (W s)‖ ^ 2 ≤ |γ| * (δ * ρ) ^ 2 :=
      (mul_le_mul_of_nonneg_right (le_abs_self γ) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hιW 2) (abs_nonneg _))
    have e2 : |K| * ∫ t in r..s, ‖W s - W t‖ ^ 2 ≤ |K| * (δ * (2 * ρ) ^ 2) :=
      mul_le_mul_of_nonneg_left hint (abs_nonneg _)
    have e3 : |γ| * (δ * ρ) ^ 2 ≤ |γ| * δ * ρ ^ 2 := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_of_le_one hδ0.le hδ1 two_ne_zero) (abs_nonneg _)) (sq_nonneg _)
    have e4 : |K| * (δ * (2 * ρ) ^ 2) = 4 * |K| * δ * ρ ^ 2 := by ring
    linarith
  have hρ2 : ρ ^ 2 ≤ 2 * (‖uc s‖ ^ 2 + ‖W s‖ ^ 2) := by
    have : ρ ^ 2 + (‖uc s‖ - ‖W s‖) ^ 2 = 2 * (‖uc s‖ ^ 2 + ‖W s‖ ^ 2) := by rw [hρ]; ring
    linarith [sq_nonneg (‖uc s‖ - ‖W s‖)]
  have hlow : κ * (‖uc s‖ ^ 2 + ‖W s‖ ^ 2) ≤ ‖uc s‖ ^ 2 + θ * ‖W s‖ ^ 2 := by
    rw [mul_add]
    linarith [mul_le_of_le_one_left (sq_nonneg ‖uc s‖) hκ1,
      mul_le_mul_of_nonneg_right hκθ (sq_nonneg ‖W s‖)]
  have hzero2 : ‖uc s‖ ^ 2 + ‖W s‖ ^ 2 ≤ 0 := by
    set X := ‖uc s‖ ^ 2 + ‖W s‖ ^ 2
    have h1 := mul_le_mul_of_nonneg_left hρ2 (by positivity : (0 : ℝ) ≤ (|γ| + 4 * |K|) * δ)
    have h2 := mul_le_mul_of_nonneg_right hδc (by positivity : (0 : ℝ) ≤ 2 * X)
    have h3 : κ * X ≤ 0 := by linarith
    by_contra h
    linarith [mul_pos hκ0 (not_le.1 h)]
  have hρ0 : ρ ≤ 0 :=
    (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) (sq_nonneg ρ)) |>.le
  intro t ht
  have h := (hmax' t ht).trans hρ0
  exact ⟨norm_eq_zero.1 (by linarith [norm_nonneg (uc t), norm_nonneg (W t)]),
    norm_eq_zero.1 (by linarith [norm_nonneg (uc t), norm_nonneg (W t)])⟩

/-- **Uniqueness for the principal part**: zero data and zero forcing force `u = 0`. -/
theorem pointwise_principal_eq_zero {G : GelfandTriple V H} (B : Basis G)
    {a₀ a₁ : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {M K θ γ : ℝ} (ha : SecondOrderForm G a₀ a₁ M K θ γ)
    {T : ℝ} (hT : 0 < T) {u : ℝ → V}
    (hu : IsPointwiseSolutionSecondOrder G a₀ 0 0 0 0 T u) :
    u =ᵐ[volume.restrict (Ioc (0 : ℝ) T)] 0 := by
  have := B.separableSpace
  obtain ⟨hu, w, z, hw, hz, hvel, hd, heq, ⟨uc, hucc, huc_ae, huc0⟩, ⟨wc, hwcc, hwc_ae, hwc0⟩⟩ := hu
  rw [map_zero] at huc0
  have hμ : volume.restrict (Ioc (0 : ℝ) T) = volume.restrict (Icc (0 : ℝ) T) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hTI : uIcc 0 T = Icc 0 T := uIcc_of_le hT.le
  have huI : IntervalIntegrable u volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 (hu.integrable one_le_two)
  -- the equation `z = −A₀u` in `V'`, a.e.
  have heq' : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), z t + a₀ t (u t) = 0 :=
    ae_eq_zero_of_forall fun x ↦ (heq x).mono fun t ht ↦ by simpa using ht
  -- `wc(t) = ∫₀ᵗ z` in `V'`, written with the Riesz representative `zr` of `z`
  set zr : ℝ → V := fun t ↦ (InnerProductSpace.toDual ℝ V).symm (z t) with hzr
  have hzrI : IntervalIntegrable zr volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 ((ContinuousLinearMap.comp_memLp'
      (InnerProductSpace.toDual ℝ V).symm.toLinearIsometry.toContinuousLinearMap hz).integrable
        one_le_two)
  have hwcF : ∀ t ∈ Icc 0 T, ∀ x, wc t x = ⟪∫ τ in (0 : ℝ)..t, zr τ, x⟫ := by
    have hF : ∀ x, ∀ t ∈ Icc 0 T, ⟪∫ τ in (0 : ℝ)..t, zr τ, x⟫ = ∫ τ in (0 : ℝ)..t, z τ x := by
      intro x t ht
      have h := (innerSL ℝ x).intervalIntegral_comp_comm
        (hzrI.mono_set (uIcc_subset_uIcc left_mem_uIcc (hTI ▸ ht)))
      simp only [innerSL_apply_apply] at h
      rw [real_inner_comm, ← h]
      exact intervalIntegral.integral_congr fun τ _ ↦ by
        rw [real_inner_comm, hzr, InnerProductSpace.toDual_symm_apply]
    have hFc : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, zr τ) (Icc 0 T) := by
      have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ))
        (b := T) (f := zr)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).1 hzrI |>.mono_set (by rw [hTI]))
      rwa [hTI] at h
    intro t ht x
    have hzx : IntegrableOn (fun t ↦ z t x) (Ioc 0 T) :=
      (hz.integrable one_le_two).apply_continuousLinearMap x
    obtain ⟨c, hc⟩ := ((PDEResLib.TimeDependent.hasWeakLineDeriv_iff_forall_apply.1 hd).2.2
      x).exists_ae_eq_add_intervalIntegral_of_integrableOn hT (hzx.mono_set Ioo_subset_Ioc_self)
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hc
    have hae : (fun t ↦ wc t x) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
        fun t ↦ c + ⟪∫ τ in (0 : ℝ)..t, zr τ, x⟫ := by
      rw [← hμ]
      filter_upwards [hwc_ae, hc, ae_restrict_mem measurableSet_Ioc] with t h1 h2 h3
      rw [h1, h2, hF x t (Ioc_subset_Icc_self h3)]
    have hEq := Measure.eqOn_Icc_of_ae_eq volume hT.ne hae (hwcc.clm_apply continuousOn_const)
      (continuousOn_const.add (hFc.inner continuousOn_const))
    have h0 := hEq (left_mem_Icc.2 hT.le)
    simp only [hwc0, GelfandTriple.j_apply, inner_zero_left, intervalIntegral.integral_same,
      add_zero] at h0
    simpa [← h0] using hEq ht
  -- `½‖uc(s)‖² = ∫₀ˢ ⟪w, ιu⟫` (Lions–Magenes energy identity)
  have hwL : MemLp (fun t ↦ G.j (w t)) 2 (volume.restrict (Ioc (0 : ℝ) T)) :=
    G.j.comp_memLp' hw
  obtain ⟨ũ, hũc, hũae, hũE⟩ := (show G.MemW 0 T 2 2 u (fun t ↦ G.j (w t)) from
    ⟨by rw [restrict_Ioo_eq_restrict_Ioc]; exact hu,
      by rw [restrict_Ioo_eq_restrict_Ioc]; exact hwL,
      hvel.continuousLinearMap_comp G.j⟩).exists_continuousOn_norm_sq_eq hT
  rw [restrict_Ioo_eq_restrict_Ioc] at hũae
  have hũ : EqOn ũ uc (Icc 0 T) := Measure.eqOn_Icc_of_ae_eq volume hT.ne
    (by rw [← hμ]; filter_upwards [hũae, huc_ae] with t h1 h2; rw [h1, h2]) hũc hucc
  have hen : ∀ s ∈ Icc 0 T, ‖uc s‖ ^ 2 = 2 * ∫ t in (0 : ℝ)..s, ⟪w t, G.ι (u t)⟫ := by
    intro s hs
    have h := hũE 0 (left_mem_Icc.2 hT.le) s hs
    rwa [hũ hs, hũ (left_mem_Icc.2 hT.le), huc0, norm_zero, zero_pow two_ne_zero,
      zero_add] at h
  have hzx : ∀ t x, ⟪zr t, x⟫ = z t x := fun t x ↦ InnerProductSpace.toDual_symm_apply
  have hwuI : IntervalIntegrable (fun t ↦ ⟪w t, G.ι (u t)⟫) volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
      (((hw.norm.integrable_mul hu.norm).mul_const ‖G.ι‖).mono'
        (hw.aestronglyMeasurable.inner
          (G.ι.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable))
        (Eventually.of_forall fun t ↦ ?_))
    calc ‖⟪w t, G.ι (u t)⟫‖ ≤ ‖w t‖ * ‖G.ι (u t)‖ := norm_inner_le_norm _ _
      _ ≤ ‖w t‖ * (‖G.ι‖ * ‖u t‖) := by gcongr; exact G.ι.le_opNorm _
      _ = ‖w t‖ * ‖u t‖ * ‖G.ι‖ := by ring
  -- the primitive `W(t) = ∫₀ᵗ u`
  set W : ℝ → V := fun t ↦ ∫ τ in (0 : ℝ)..t, u τ with hW
  have hWc : ContinuousOn W (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ))
      (b := T) (f := u) ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).1 huI |>.mono_set
        (by rw [hTI]))
    rwa [hTI] at h
  -- **Evans' identity** with `v(t) = W(s) − W(t)`, given `u = 0` on `(0, r)`
  have hkey : ∀ r s, 0 ≤ r → r ≤ s → s ≤ T →
      (∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) r)), u t = 0) → W r = 0 →
      ‖uc s‖ ^ 2 + a₀ r (W s) (W s) ≤ |K| * ∫ t in r..s, ‖W s - W t‖ ^ 2 := by
    intro r s hr hrs hsT hu0 hWr
    have hs0 : 0 ≤ s := hr.trans hrs
    have hsI : uIcc 0 s ⊆ uIcc 0 T :=
      uIcc_subset_uIcc left_mem_uIcc (by rw [hTI]; exact ⟨hs0, hsT⟩)
    have hus : IntervalIntegrable u volume 0 s := huI.mono_set hsI
    have hv : ∀ t, W s - W t = W s + ∫ τ in (0 : ℝ)..t, -u τ := fun t ↦ by
      rw [intervalIntegral.integral_neg, sub_eq_add_neg]
    obtain ⟨-, hP⟩ := inner_primitive hs0 (hzrI.mono_set hsI) hus.neg (W s) hv
    obtain ⟨hAI, -⟩ := form_energy ha.bound₀ ha.symm₀ ha.lipschitz₀ le_rfl hs0 hus.neg (W s) hv
    obtain ⟨-, hA⟩ := form_energy ha.bound₀ ha.symm₀ ha.lipschitz₀ hr hrs hus.neg (W s) hv
    simp only [Pi.neg_apply] at hP hAI hA
    have hae : ∀ᵐ t, t ∈ uIoc 0 s → ⟪zr t, W s - W t⟫ + ⟪∫ τ in (0 : ℝ)..t, zr τ, -u t⟫
        = a₀ t (-u t) (W s - W t) - ⟪w t, G.ι (u t)⟫ := by
      rw [uIoc_of_le hs0]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 (heq'.and hwc_ae)] with t h ht
      have htT : t ∈ Ioc 0 T := ⟨ht.1, ht.2.trans hsT⟩
      obtain ⟨h1, h2⟩ := h htT
      have h3 := congrArg (fun ℓ : StrongDual ℝ V ↦ ℓ (W s - W t)) h1
      simp only [add_apply, zero_apply] at h3
      rw [inner_neg_right, ← hwcF t (Ioc_subset_Icc_self htT), h2, GelfandTriple.j_apply, hzx,
        map_neg,
        neg_apply]
      linarith
    have h1 : ∫ t in (0 : ℝ)..s, (a₀ t (-u t) (W s - W t) - ⟪w t, G.ι (u t)⟫) = 0 := by
      rw [← intervalIntegral.integral_congr_ae hae, hP]; simp
    rw [intervalIntegral.integral_sub hAI (hwuI.mono_set hsI)] at h1
    have hrI : r ∈ uIcc 0 s := by rw [uIcc_of_le hs0]; exact ⟨hr, hrs⟩
    have h2 : ∫ t in (0 : ℝ)..s, a₀ t (-u t) (W s - W t)
        = ∫ t in r..s, a₀ t (-u t) (W s - W t) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hAI.mono_set (uIcc_subset_uIcc left_mem_uIcc hrI))
        (hAI.mono_set (uIcc_subset_uIcc hrI right_mem_uIcc))]
      have h0 : ∫ t in (0 : ℝ)..r, a₀ t (-u t) (W s - W t) = 0 := by
        rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)),
          intervalIntegral.integral_zero]
        rw [uIoc_of_le hr]
        exact ((ae_restrict_iff' measurableSet_Ioc).1 hu0).mono fun t h ht ↦ by simp [h ht]
      rw [h0, zero_add]
    have h3 := hen s ⟨hs0, hsT⟩
    rw [sub_self, hWr, sub_zero, map_zero] at hA
    rw [h2] at h1
    have h4 := (abs_le.1 hA).1
    linarith
  -- **one step**: if `uc = W = 0` on `[0, r]`, then also on `[r, r + δ]`
  have hθ := ha.θ_pos
  set κ := min 1 θ with hκ
  have hκ0 : 0 < κ := lt_min one_pos hθ
  have hκθ : κ ≤ θ := min_le_right _ _
  have hκ1 : κ ≤ 1 := min_le_left _ _
  set δ := κ / (4 * (|γ| + 4 * |K| + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hc0 : 0 ≤ |γ| + 4 * |K| := by positivity
  have hδc : (|γ| + 4 * |K|) * δ ≤ κ / 4 :=
    calc (|γ| + 4 * |K|) * δ ≤ (|γ| + 4 * |K| + 1) * δ :=
        mul_le_mul_of_nonneg_right (by linarith) hδ0.le
      _ = κ / 4 := by rw [hδ]; field_simp
  have hδ1 : δ ≤ 1 :=
    (div_le_self hκ0.le (by linarith : (1 : ℝ) ≤ 4 * (|γ| + 4 * |K| + 1))).trans hκ1
  have hstep : ∀ r ∈ Icc 0 T, (∀ t ∈ Icc 0 r, uc t = 0 ∧ W t = 0) → ∀ t ∈ Icc r (min (r + δ) T), uc
      t = 0 ∧ W t = 0 := pointwise_principal_eq_zero_hstep ha hucc huc_ae hTI huI rfl hWc hkey hθ
      rfl hκ0 hκθ hκ1 rfl hδ0 hδc hδ1
  -- iterate the step
  have hind : ∀ n : ℕ, ∀ t ∈ Icc 0 (min (n * δ) T), uc t = 0 ∧ W t = 0 := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simp only [Nat.cast_zero, zero_mul, min_eq_left hT.le, Icc_self, mem_singleton_iff] at ht
      subst ht
      exact ⟨huc0, intervalIntegral.integral_same⟩
    | succ n ih =>
      intro t ht
      set r := min (n * δ) T with hr_def
      have hr : r ∈ Icc 0 T := ⟨le_min (by positivity) hT.le, min_le_right _ _⟩
      rcases le_total t r with htr | htr
      · exact ih t ⟨ht.1, htr⟩
      · refine hstep r hr ih t ⟨htr, ht.2.trans ?_⟩
        push_cast
        rcases le_total (n * δ) T with h | h
        · rw [hr_def, min_eq_left h]; exact min_le_min (by linarith) le_rfl
        · rw [hr_def, min_eq_right h]; exact (min_le_right _ _).trans (le_min (by linarith) le_rfl)
  obtain ⟨n, hn⟩ := exists_nat_ge (T / δ)
  have hall : ∀ t ∈ Icc 0 T, uc t = 0 := by
    intro t ht
    refine (hind n t ⟨ht.1, ?_⟩).1
    rw [min_eq_right ((div_le_iff₀ hδ0).1 hn)]; exact ht.2
  filter_upwards [huc_ae, ae_restrict_mem measurableSet_Ioc] with t h1 h2
  exact G.injective (by rw [Pi.zero_apply, map_zero, ← h1, hall t (Ioc_subset_Icc_self h2)])

end AbstractGalerkin
