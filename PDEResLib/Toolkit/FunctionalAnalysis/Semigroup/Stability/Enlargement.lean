import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.Enlargement
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Stability.DissipativeCompact

/-!
# One-step enlargement of semigroup decay

The bounded perturbation maps the large space directly into the reference
space. The decay transfer uses one Duhamel integral, as in the single-step
case of the factorization method. The spectral construction is in
`SpectralTheory.Enlargement`.
-/

open Set Filter Topology ContinuousLinearMap MeasureTheory
open scoped InnerProductSpace NNReal

noncomputable section

namespace C0Semigroup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- `addBounded (addBounded B K) (-K)` equals `B`. -/
private theorem addBounded_neg_cancel (B : X →ₗ.[ℂ] X) (K : X →L[ℂ] X) :
    addBounded (addBounded B K) (-K) = B := by
  refine LinearPMap.ext (show (addBounded (addBounded B K) (-K)).domain = B.domain from rfl)
    fun y hy hy' ↦ ?_
  change B ⟨y, hy'⟩ + K y + (-K) y = B ⟨y, hy'⟩
  simp

/-- The generator's Riesz projection commutes with the semigroup. -/
theorem commute_rieszProjClosed (L : C0Semigroup ℂ X) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hL : Metric.sphere c r ⊆ Spectral.resolventSet L.generator)
    {t : ℝ} (ht : 0 ≤ t) :
    Commute (L t) (Spectral.rieszProjClosed L.generator c r) := by
  exact comp_eq_of_generator_intertwines L L _ (fun x ↦
    ⟨Spectral.rieszProjClosed_mem_domain hr hL x, Spectral.rieszProjClosed_commute hr hL x⟩) ht

/-- A dissipative semigroup supplies the large-space resolvent hypotheses
for one-step spectral enlargement. -/
theorem spectrum_inter_halfPlane_generator_addBounded
    (B : C0Semigroup ℂ X) (l : E →ₗ.[ℂ] E) (i : E →L[ℂ] X) (A : X →L[ℂ] E)
    (h : Spectral.IsExtensionAlong (addBounded B.generator (i.comp A)) l i)
    (hi : Function.Injective i) {MB ω a : ℝ} (hB : B.IsBound MB ω) (hω : ω ≤ a)
    {s : Set ℂ} (hs : s.Countable) (hLoc : Spectral.spectrum l ∩ {z : ℂ | a < z.re} = s)
    (hEig : ∀ z ∈ s, Spectral.HasEigenvalue l z) :
    Spectral.spectrum (addBounded B.generator (i.comp A)) ∩ {z : ℂ | a < z.re} = s ∧
      ∀ z : ℂ, a < z.re → z ∉ s →
        Spectral.HasResolventAt (addBounded B.generator (i.comp A)) z
          (Spectral.enlargementResolvent B.generator l i A z) := by
  refine Spectral.spectrum_inter_halfPlane_addBounded B.generator l i A h hi hs hLoc hEig
    (fun z hz ↦ B.mem_resolventSet_generator hB (hω.trans_lt hz)) ?_
  have hinv : Tendsto (fun t : ℝ ↦ (t - ω)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-ω) tendsto_id)
  have hu : Tendsto (fun t : ℝ ↦ (‖i.comp A‖ * MB) * (t - ω)⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul (‖i.comp A‖ * MB)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [eventually_gt_atTop ω] with t ht
    calc
      ‖(i.comp A).comp (Spectral.resolvent B.generator t)‖ ≤
          ‖i.comp A‖ * ‖Spectral.resolvent B.generator t‖ := opNorm_comp_le _ _
      _ ≤ ‖i.comp A‖ * (MB / ((t : ℂ).re - ω)) :=
        mul_le_mul_of_nonneg_left (B.norm_resolvent_generator_le hB (by simpa using ht))
          (norm_nonneg _)
      _ = _ := by rw [Complex.ofReal_re, div_eq_mul_inv, mul_assoc]

/-- Variation of constants with the full semigroup on the left inside
the integral. -/
theorem apply_eq_add_integral_perturbation_left
    (B L : C0Semigroup ℂ X) (K : X →L[ℂ] X)
    (hL : L.generator = addBounded B.generator K) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    L t x = B t x + ∫ s in (0 : ℝ)..t, L (t - s) (K (B s x)) := by
  obtain ⟨M, ω, -, -, hLb⟩ := L.exists_isBound
  obtain ⟨T, hT, -, hD⟩ := exists_perturbation L hLb (-K)
  have hg : addBounded L.generator (-K) = B.generator :=
    hL ▸ addBounded_neg_cancel B.generator K
  have hEq (s : ℝ) (hs : 0 ≤ s) : T s = B s :=
    eq_of_generator_eq T B (hT.trans hg) hs
  have h := hD t ht x
  rw [hEq t ht] at h
  have hI : (∫ s in (0 : ℝ)..t, L (t - s) ((-K) (T s x))) =
      -(∫ s in (0 : ℝ)..t, L (t - s) (K (B s x))) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    simp [hEq s hs.1]
  rw [hI] at h
  exact (sub_eq_iff_eq_add.mp (by simpa only [sub_eq_add_neg] using h.symm))

/-- If `b < 0`, then `(∫ s in (0 : ℝ)..t, Real.exp (b * s))` is bounded above by `(-b)⁻¹`. -/
private theorem integral_exp_mul_le {b t : ℝ} (hb : b < 0) :
    (∫ s in (0 : ℝ)..t, Real.exp (b * s)) ≤ (-b)⁻¹ := by
  have hd (s : ℝ) : HasDerivAt (fun y : ℝ ↦ Real.exp (b * y) / b) (Real.exp (b * s)) s := by
    have h := ((((hasDerivAt_id s).const_mul b).exp).div_const b)
    simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hb.ne] using h
  have hc : Continuous (fun s : ℝ ↦ Real.exp (b * s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (hc.intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero, inv_neg]
  rw [one_div]
  have he : Real.exp (b * t) / b ≤ 0 := div_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hb.le
  linarith

/-- A one-step bounded perturbation transfers decay of the projected
semigroup from the reference space. The decay rate can be kept when it
is strictly above the growth bound of the dissipative semigroup. -/
theorem norm_comp_sub_projection_le_of_enlargement
    (B L : C0Semigroup ℂ X) (l : C0Semigroup ℂ E)
    (i : E →L[ℂ] X) (A : X →L[ℂ] E)
    (hL : L.generator = addBounded B.generator (i.comp A))
    (hi : Spectral.IsExtensionAlong L.generator l.generator i)
    (P : X →L[ℂ] X) (p : E →L[ℂ] E) (hP : P.comp i = i.comp p)
    {MB Ml ω a : ℝ} (hB : B.IsBound MB ω) (hMl : 0 ≤ Ml) (hω : ω < a)
    (hl : ∀ t ≥ 0, ‖((1 : E →L[ℂ] E) - p).comp (l t)‖ ≤ Ml * Real.exp (a * t))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖((1 : X →L[ℂ] X) - P).comp (L t)‖ ≤
      (‖(1 : X →L[ℂ] X) - P‖ * MB + ‖i‖ * Ml * ‖A‖ * MB / (a - ω)) *
        Real.exp (a * t) := by
  let Q := (1 : X →L[ℂ] X) - P
  let q := (1 : E →L[ℂ] E) - p
  let C := ‖i‖ * Ml * ‖A‖ * MB
  have hMB := hB.nonneg
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hQ (y : E) : Q (i y) = i (q y) := by
    have he : P (i y) = i (p y) := DFunLike.congr_fun hP y
    simp [Q, q, he, map_sub]
  refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let F (s : ℝ) := i (q (l (t - s) (A (B s x))))
  have hBcont : ContinuousOn (fun s ↦ B s x) (Icc 0 t) :=
    (B.continuousOn_apply x).mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici (0 : ℝ))
  have hF : ContinuousOn F (Icc 0 t) := by
    let path (s : ℝ) : ℝ × E := (t - s, A (B s x))
    have hp : ContinuousOn path (Icc 0 t) :=
      (continuousOn_const.sub continuousOn_id).prodMk (A.continuous.comp_continuousOn hBcont)
    have hm : MapsTo path (Icc 0 t) (Ici 0 ×ˢ univ) := by
      intro s hs
      exact ⟨sub_nonneg.mpr hs.2, mem_univ _⟩
    change ContinuousOn ((i.comp q) ∘ ((fun p : ℝ × E ↦ l p.1 p.2) ∘ path)) (Icc 0 t)
    exact (i.comp q).continuous.comp_continuousOn (l.continuousOn_uncurry.comp hp hm)
  have hFi : IntervalIntegrable F volume 0 t :=
    hF.intervalIntegrable_of_Icc ht
  have hEq : Q (L t x) = Q (B t x) + ∫ s in (0 : ℝ)..t, F s := by
    rw [apply_eq_add_integral_perturbation_left B L (i.comp A) hL ht x, Q.map_add]
    apply congrArg (Q (B t x) + ·)
    have hc : ContinuousOn (fun s ↦ L (t - s) ((i.comp A) (B s x))) (Icc 0 t) := by
      let path (s : ℝ) : ℝ × X := (t - s, (i.comp A) (B s x))
      have hp : ContinuousOn path (Icc 0 t) :=
        (continuousOn_const.sub continuousOn_id).prodMk
          ((i.comp A).continuous.comp_continuousOn hBcont)
      have hm : MapsTo path (Icc 0 t) (Ici 0 ×ˢ univ) := by
        intro s hs
        exact ⟨sub_nonneg.mpr hs.2, mem_univ _⟩
      change ContinuousOn ((fun p : ℝ × X ↦ L p.1 p.2) ∘ path) (Icc 0 t)
      exact L.continuousOn_uncurry.comp hp hm
    rw [← Q.intervalIntegral_comp_comm (hc.intervalIntegrable_of_Icc ht)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    have he : L (t - s) (i (A (B s x))) = i (l (t - s) (A (B s x))) :=
      DFunLike.congr_fun (comp_eq_of_generator_intertwines L l i hi (sub_nonneg.mpr hs.2)) _
    change Q (L (t - s) (i (A (B s x)))) = F s
    rw [he, hQ]
  have hpt (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      ‖F s‖ ≤ (C * Real.exp (a * t) * ‖x‖) * Real.exp ((ω - a) * s) := by
    have hs' := sub_nonneg.mpr hs.2
    calc
      ‖F s‖ ≤ ‖i‖ * ‖q (l (t - s) (A (B s x)))‖ := i.le_opNorm _
      _ ≤ ‖i‖ * ((Ml * Real.exp (a * (t - s))) * ‖A (B s x)‖) :=
        mul_le_mul_of_nonneg_left ((q.comp (l (t - s))).le_of_opNorm_le (hl _ hs') _)
          (norm_nonneg _)
      _ ≤ ‖i‖ * ((Ml * Real.exp (a * (t - s))) *
          (‖A‖ * ((MB * Real.exp (ω * s)) * ‖x‖))) := by
        gcongr
        exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB.norm_apply_le hs.1 x)
          (norm_nonneg _))
      _ = _ := by
        rw [show (ω - a) * s = a * (t - s) + ω * s - a * t by ring,
          Real.exp_sub, Real.exp_add]
        field_simp [Real.exp_ne_zero]
        dsimp [C]
        ring
  have hInt : ‖∫ s in (0 : ℝ)..t, F s‖ ≤ C / (a - ω) * Real.exp (a * t) * ‖x‖ := by
    let D := C * Real.exp (a * t) * ‖x‖
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hc : Continuous (fun s : ℝ ↦ D * Real.exp ((ω - a) * s)) := by fun_prop
    calc
      ‖∫ s in (0 : ℝ)..t, F s‖ ≤ ∫ s in (0 : ℝ)..t, ‖F s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in (0 : ℝ)..t, D * Real.exp ((ω - a) * s) :=
        intervalIntegral.integral_mono_on ht hFi.norm (hc.intervalIntegrable _ _) hpt
      _ ≤ D * (-(ω - a))⁻¹ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_exp_mul_le (sub_neg.mpr hω)) hD
      _ = _ := by
        dsimp [D]
        rw [neg_sub, div_eq_mul_inv]
        ring
  have hBt : ‖Q (B t x)‖ ≤ ‖Q‖ * MB * Real.exp (a * t) * ‖x‖ := by
    calc
      ‖Q (B t x)‖ ≤ ‖Q‖ * ‖B t x‖ := Q.le_opNorm _
      _ ≤ ‖Q‖ * ((MB * Real.exp (a * t)) * ‖x‖) := by
        gcongr
        exact (hB.norm_apply_le ht x).trans (by gcongr)
      _ = _ := by ring
  change ‖Q (L t x)‖ ≤ _
  rw [hEq]
  exact (norm_add_le _ _).trans ((add_le_add hBt hInt).trans (by
    change _ ≤ (‖Q‖ * MB + C / (a - ω)) * Real.exp (a * t) * ‖x‖
    exact le_of_eq (by ring)))

/-- Decay on the complement of a common Riesz contour transfers to the
large-space semigroup. The large-space generator can be obtained from
`exists_perturbation` applied to the dissipative semigroup. -/
theorem norm_comp_sub_rieszProjClosed_le_of_enlargement
    (B L : C0Semigroup ℂ X) (l : C0Semigroup ℂ E)
    (i : E →L[ℂ] X) (A : X →L[ℂ] E)
    (hL : L.generator = addBounded B.generator (i.comp A))
    (hi : Spectral.IsExtensionAlong L.generator l.generator i)
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hLc : Metric.sphere c r ⊆ Spectral.resolventSet L.generator)
    (hlc : Metric.sphere c r ⊆ Spectral.resolventSet l.generator)
    {MB Ml ω a : ℝ} (hB : B.IsBound MB ω) (hMl : 0 ≤ Ml) (hω : ω < a)
    (hl : ∀ t ≥ 0, ‖((1 : E →L[ℂ] E) -
      Spectral.rieszProjClosed l.generator c r).comp (l t)‖ ≤ Ml * Real.exp (a * t))
    {t : ℝ} (ht : 0 ≤ t) :
    let Q := (1 : X →L[ℂ] X) - Spectral.rieszProjClosed L.generator c r
    ‖(L t).comp Q‖ ≤ (‖Q‖ * MB + ‖i‖ * Ml * ‖A‖ * MB / (a - ω)) * Real.exp (a * t) := by
  let P := Spectral.rieszProjClosed L.generator c r
  let Q := (1 : X →L[ℂ] X) - P
  have hP : (L t).comp P = P.comp (L t) := commute_rieszProjClosed L hr hLc ht
  have hQ : (L t).comp Q = Q.comp (L t) := by
    simp only [Q, comp_sub, sub_comp, one_def, comp_id, id_comp, hP]
  change ‖(L t).comp Q‖ ≤ _
  rw [hQ]
  exact norm_comp_sub_projection_le_of_enlargement B L l i A hL hi _ _
    (hi.rieszProjClosed_comp hr.le hLc hlc) hB hMl hω hl ht

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace E] in
/-- A closed dissipative part generates a semigroup if the full
operator extends a reference operator along a dense map and the latter
has a sufficiently large real resolvent point. At that point the
reference resolvent gives dense range, while dissipativity and
closedness give closed range. This is the generation step of the
one-step enlargement (Gualdani–Mischler–Mouhot, Theorem 2.1). -/
theorem exists_generators_of_dense_reference_resolvent
    (B : H →ₗ.[ℂ] H) (K : H →L[ℂ] H) (l : E →ₗ.[ℂ] E) (i : E →L[ℂ] H)
    (hB : B.IsClosed) (hi : DenseRange i)
    (h : Spectral.IsExtensionAlong (addBounded B K) l i) {ω lam : ℝ}
    (hdiss : ∀ x : B.domain, RCLike.re ⟪B x, (x : H)⟫_ℂ ≤ ω * ‖(x : H)‖ ^ 2)
    (hlam : ω + ‖K‖ < lam) (hl : (lam : ℂ) ∈ Spectral.resolventSet l) :
    ∃ S T : C0Semigroup ℂ H, S.generator = B ∧ S.IsBound 1 ω ∧
      T.generator = addBounded B K := by
  let L := addBounded B K
  let δ := lam - (ω + ‖K‖)
  have hδ : 0 < δ := sub_pos.mpr hlam
  have hd (x : L.domain) :
      RCLike.re ⟪L x, (x : H)⟫_ℂ ≤ (ω + ‖K‖) * ‖(x : H)‖ ^ 2 := by
    let u : B.domain := ⟨x, x.property⟩
    have hK := (re_inner_le_norm (𝕜 := ℂ) (K x) (x : H)).trans
      (mul_le_mul_of_nonneg_right (K.le_opNorm (x : H)) (norm_nonneg _))
    change RCLike.re ⟪B u + K x, (u : H)⟫_ℂ ≤ _
    rw [inner_add_left, _root_.map_add]
    nlinarith [hdiss u]
  have hlow (x : L.domain) : δ * ‖(x : H)‖ ≤ ‖lam • (x : H) - L x‖ := by
    have he : RCLike.re ⟪lam • (x : H) - L x, (x : H)⟫_ℂ =
        lam * ‖(x : H)‖ ^ 2 - RCLike.re ⟪L x, (x : H)⟫_ℂ := by
      rw [inner_sub_left, map_sub, RCLike.real_smul_eq_coe_smul (K := ℂ),
        inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
    have hn := (re_inner_le_norm (𝕜 := ℂ) (lam • (x : H) - L x) (x : H))
    rw [he] at hn
    rcases (norm_nonneg (x : H)).eq_or_lt with hzero | hpos
    · rw [← hzero, mul_zero]
      exact norm_nonneg _
    · dsimp [δ]
      nlinarith [hd x]
  let F : B.graph →L[ℂ] H :=
    (((lam : ℂ) • fst ℂ H H - snd ℂ H H) - K.comp (fst ℂ H H)).comp B.graph.subtypeL
  have hF (p : B.graph) : F p = (lam : ℂ) • (p : H × H).1 - (p : H × H).2 -
      K (p : H × H).1 := rfl
  let C : ℝ≥0 := ⟨δ⁻¹ + (|lam| + ‖K‖) * δ⁻¹ + 1, by positivity⟩
  have hFn (p : B.graph) : ‖p‖ ≤ C * ‖F p‖ := by
    obtain ⟨x, hx, hx₂⟩ := (LinearPMap.mem_graph_iff B).mp p.property
    have he : F p = lam • (x : H) - L x := by
      rw [hF, ← hx, ← hx₂, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      change (lam : ℂ) • (x : H) - B x - K x = (lam : ℂ) • (x : H) - (B x + K x)
      abel
    have hxbound : ‖(x : H)‖ ≤ δ⁻¹ * ‖F p‖ := by
      rw [he, ← div_eq_inv_mul, le_div_iff₀ hδ, mul_comm]
      exact hlow x
    have hp₂ : (p : H × H).2 = (lam : ℂ) • (p : H × H).1 - K (p : H × H).1 - F p := by
      rw [hF]
      abel
    have hsecond : ‖(p : H × H).2‖ ≤ (|lam| + ‖K‖) * (δ⁻¹ * ‖F p‖) + ‖F p‖ := by
      rw [hp₂, ← hx]
      calc
        _ ≤ ‖(lam : ℂ) • (x : H)‖ + ‖K x‖ + ‖F p‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ (|lam| + ‖K‖) * ‖(x : H)‖ + ‖F p‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, add_mul]
          exact add_le_add (add_le_add le_rfl (K.le_opNorm _)) le_rfl
        _ ≤ _ := by gcongr
    change max ‖(p : H × H).1‖ ‖(p : H × H).2‖ ≤
      (δ⁻¹ + (|lam| + ‖K‖) * δ⁻¹ + 1) * ‖F p‖
    rw [max_le_iff, ← hx]
    constructor
    · refine hxbound.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hn : 0 ≤ (|lam| + ‖K‖) * δ⁻¹ := by positivity
      linarith
    · refine hsecond.trans ?_
      have hn : 0 ≤ δ⁻¹ * ‖F p‖ := by positivity
      nlinarith
  letI : CompleteSpace B.graph := hB.completeSpace_coe
  have hclosed : IsClosed (range F) :=
    (F.antilipschitz_of_bound hFn).isClosed_range F.uniformContinuous
  have hdense : Dense (range F) := hi.mono (by
    rintro _ ⟨y, rfl⟩
    let v : l.domain := ⟨Spectral.resolvent l lam y, Spectral.resolvent_mem_domain hl y⟩
    obtain ⟨hv, he⟩ := h v
    let w : B.domain := ⟨i v, hv⟩
    refine ⟨⟨(w, B w), (LinearPMap.mem_graph_iff' B).mpr ⟨w, rfl⟩⟩, ?_⟩
    change (lam : ℂ) • (w : H) - B w - K w = i y
    have he' : B w + K w = i (l v) := he
    rw [sub_sub, he', ← map_smul, ← map_sub]
    exact congrArg i (Spectral.smul_sub_apply_resolvent hl y))
  have hsurj (y : H) : ∃ x : L.domain, lam • (x : H) - L x = y := by
    have hm : y ∈ range F := hclosed.closure_eq ▸ hdense y
    obtain ⟨p, hp⟩ := hm
    obtain ⟨x, hx, hx₂⟩ := (LinearPMap.mem_graph_iff B).mp p.property
    refine ⟨x, ?_⟩
    rw [← hp, hF, ← hx, ← hx₂, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change (lam : ℂ) • (x : H) - (B x + K x) = _
    abel
  obtain ⟨T, hT, hTb⟩ := exists_generator_eq_of_re_inner_le L (ω + ‖K‖) hd hlam hsurj
  obtain ⟨S, hS, -, -⟩ := exists_perturbation T hTb (-K)
  have hSB : S.generator = B := hS.trans (hT ▸ addBounded_neg_cancel B K)
  refine ⟨S, T, hSB, isBound_of_re_inner_le S ?_, hT⟩
  intro x
  have hx : (x : H) ∈ B.domain := hSB ▸ x.property
  have he := (LinearPMap.ext_iff.1 hSB).2 (hf := x.property) (hg := hx)
  change S.generator x = B ⟨x, hx⟩ at he
  rw [he]
  exact hdiss ⟨x, hx⟩

end Hilbert

end C0Semigroup
