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
  have hMB := hB.nonneg
  have haω := sub_pos.2 hω
  have hQ (y : E) : Q (i y) = i (q y) := by
    have he : P (i y) = i (p y) := DFunLike.congr_fun hP y
    simp [Q, q, he, map_sub]
  refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
  set D := ‖i‖ * Ml * ‖A‖ * MB * Real.exp (a * t) * ‖x‖ with hD
  have hc : ContinuousOn (fun s ↦ L (t - s) ((i.comp A) (B s x))) (Icc 0 t) :=
    L.continuousOn_sub_apply ((i.comp A).continuous.comp_continuousOn
      ((B.continuousOn_apply x).mono Icc_subset_Ici_self))
  have hpt (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) :
      ‖Q (L (t - s) ((i.comp A) (B s x)))‖ ≤ D * Real.exp ((ω - a) * s) := by
    have hs' := sub_nonneg.mpr hs.2
    have he : L (t - s) ((i.comp A) (B s x)) = i (l (t - s) (A (B s x))) :=
      DFunLike.congr_fun (comp_eq_of_generator_intertwines L l i hi hs') _
    rw [he, hQ]
    refine (i.le_opNorm_of_le ((q.comp (l (t - s))).le_of_opNorm_le_of_le (hl _ hs')
      (A.le_opNorm_of_le (hB.norm_apply_le hs.1.le x)))).trans_eq ?_
    rw [show a * (t - s) = a * t + -(a * s) by ring, sub_mul, sub_eq_add_neg, Real.exp_add,
      Real.exp_add, hD]
    ring
  have hInt := intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all volume hpt)
    ((by fun_prop : Continuous fun s : ℝ ↦ D * Real.exp ((ω - a) * s)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hInt
  change ‖Q (L t x)‖ ≤ _
  rw [apply_eq_add_integral_perturbation_left B L (i.comp A) hL ht x, Q.map_add,
    ← Q.intervalIntegral_comp_comm (hc.intervalIntegrable_of_Icc ht)]
  have hBt : ‖Q (B t x)‖ ≤ ‖Q‖ * (MB * Real.exp (a * t) * ‖x‖) :=
    Q.le_opNorm_of_le ((hB.mono le_rfl hω.le).norm_apply_le ht x)
  refine (norm_add_le _ _).trans ((add_le_add hBt (hInt.trans (mul_le_mul_of_nonneg_left
    (integral_exp_mul_le (sub_neg.mpr hω)) (by positivity)))).trans_eq ?_)
  rw [neg_sub, hD, add_mul, div_eq_mul_inv]
  ring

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

omit [CompleteSpace X] in
/-- A bounded perturbation of a closed operator is closed. -/
theorem isClosed_addBounded {B : X →ₗ.[ℂ] X} (hB : B.IsClosed) (K : X →L[ℂ] X) :
    (addBounded B K).IsClosed := by
  have h : ((addBounded B K).graph : Set (X × X)) =
      (fun p : X × X ↦ (p.1, p.2 - K p.1)) ⁻¹' B.graph := by
    ext ⟨x, y⟩
    simp only [mem_preimage, SetLike.mem_coe, LinearPMap.mem_graph_iff, addBounded_apply]
    exact exists_congr fun z ↦ and_congr_right fun hz ↦ by rw [eq_sub_iff_add_eq, ← hz]
  change IsClosed ((addBounded B K).graph : Set (X × X))
  rw [h]
  exact hB.preimage (by fun_prop)

/-- **Closed range**: if `P` is closed, `δ ‖x‖ ≤ ‖c x − P x‖` on `D(P)` with `δ > 0`, and `c − P`
has dense range, then `c − P` is onto. -/
theorem exists_smul_sub_eq_of_isClosed_of_dense {P : X →ₗ.[ℂ] X} (hP : P.IsClosed) {δ : ℝ}
    (hδ : 0 < δ) {c : ℂ} (hlow : ∀ x : P.domain, δ * ‖(x : X)‖ ≤ ‖c • (x : X) - P x‖)
    (hd : Dense (range fun x : P.domain ↦ c • (x : X) - P x)) (y : X) :
    ∃ x : P.domain, c • (x : X) - P x = y := by
  obtain ⟨z, hz, hzy⟩ := mem_closure_iff_seq_limit.1 (hd y)
  choose x hx using hz
  have hcau : CauchySeq fun n ↦ (x n : X) := by
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (by simpa using (cauchySeq_iff_tendsto_dist_atTop_0.1 hzy.cauchySeq).const_mul δ⁻¹))
    have h := hlow (x n.1 - x n.2)
    rw [LinearPMap.map_sub, AddSubgroupClass.coe_sub, smul_sub, sub_sub_sub_comm] at h
    rwa [dist_eq_norm, dist_eq_norm, ← hx, ← hx, ← div_eq_inv_mul, le_div_iff₀' hδ]
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcau
  have hPx : Tendsto (fun n ↦ P (x n)) atTop (𝓝 (c • x₀ - y)) :=
    ((hx₀.const_smul c).sub hzy).congr fun n ↦ by rw [← hx n, sub_sub_cancel]
  obtain ⟨w, hw₁, hw₂⟩ := P.mem_graph_iff.1 (hP.mem_of_tendsto (hx₀.prodMk_nhds hPx)
    (.of_forall fun n ↦ P.mem_graph (x n)))
  exact ⟨w, by rw [hw₂, hw₁, sub_sub_cancel]⟩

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
  have hd (x : (addBounded B K).domain) :
      RCLike.re ⟪addBounded B K x, (x : H)⟫_ℂ ≤ (ω + ‖K‖) * ‖(x : H)‖ ^ 2 := by
    have hK := (re_inner_le_norm (𝕜 := ℂ) (K x) (x : H)).trans
      (mul_le_mul_of_nonneg_right (K.le_opNorm (x : H)) (norm_nonneg _))
    rw [addBounded_apply, inner_add_left, _root_.map_add]
    nlinarith [hdiss x]
  have hlow (x : (addBounded B K).domain) :
      (lam - (ω + ‖K‖)) * ‖(x : H)‖ ≤ ‖(lam : ℂ) • (x : H) - addBounded B K x‖ := by
    have he : RCLike.re ⟪(lam : ℂ) • (x : H) - addBounded B K x, (x : H)⟫_ℂ =
        lam * ‖(x : H)‖ ^ 2 - RCLike.re ⟪addBounded B K x, (x : H)⟫_ℂ := by
      rw [inner_sub_left, map_sub, inner_smul_left, Complex.conj_ofReal]
      exact congrArg (· - _) ((RCLike.re_ofReal_mul (K := ℂ) _ _).trans
        (by rw [inner_self_eq_norm_sq]))
    have hn := re_inner_le_norm (𝕜 := ℂ) ((lam : ℂ) • (x : H) - addBounded B K x) (x : H)
    rw [he] at hn
    rcases (norm_nonneg (x : H)).eq_or_lt with hzero | hpos
    · rw [← hzero, mul_zero]
      exact norm_nonneg _
    · nlinarith [hd x]
  have hdense : Dense (range fun x : (addBounded B K).domain ↦
      (lam : ℂ) • (x : H) - addBounded B K x) := hi.mono <| by
    rintro _ ⟨y, rfl⟩
    obtain ⟨hv, he⟩ := h ⟨Spectral.resolvent l lam y, Spectral.resolvent_mem_domain hl y⟩
    refine ⟨⟨_, hv⟩, ?_⟩
    change (lam : ℂ) • i (Spectral.resolvent l lam y) - _ = i y
    rw [he, ← i.map_smul, ← i.map_sub, Spectral.smul_sub_apply_resolvent hl y]
  obtain ⟨T, hT, hTb⟩ := exists_generator_eq_of_re_inner_le (addBounded B K) (ω + ‖K‖) hd hlam
    (exists_smul_sub_eq_of_isClosed_of_dense (isClosed_addBounded hB K) (sub_pos.2 hlam) hlow
      hdense)
  obtain ⟨S, hS, -, -⟩ := exists_perturbation T hTb (-K)
  have hSB : S.generator = B := hS.trans (hT ▸ addBounded_neg_cancel B K)
  exact ⟨S, T, hSB, isBound_of_re_inner_le S (hSB ▸ hdiss), hT⟩

end Hilbert

end C0Semigroup
