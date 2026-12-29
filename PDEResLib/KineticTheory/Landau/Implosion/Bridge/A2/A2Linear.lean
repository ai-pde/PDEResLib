import PDEResLib.KineticTheory.Landau.Implosion.Bridge.A2.Semigroup.A2Unstable
import PDEResLib.KineticTheory.Landau.Implosion.Bridge.A2.Semigroup.A2Spectral

/-!
# The unstable correction of the Duhamel formula (BCGJVY (9.4), Lemma 9.8)

Abstract setting: a `C₀`-semigroup `T = e^{tA}` on a Hilbert space `H`, a finite-rank projection
`Q` commuting with `T`, `ran Q ⊂ D(A)`, decay `‖T t x‖ ≤ C e^{−λ_s t}‖x‖` on `ker Q`, and all
eigenvalues of `A` on `ran Q` in `{Re z > −λ_u}` (`exists_refined_splitting`), `λ_s < λ_u < μ`.

* `orbit_eq_exp`: on the finite-dimensional invariant space `V = ran Q`, `T t = exp(t A|_V)`;
* `exp_neg_le`: `‖exp(−t A|_V)‖ ≲ e^{λ_u t}` (part B's `unstable_backward`);
* `exists_unstable_correction` (**Lemma 9.8**): the canonical map
  `U f = ∫₀^∞ e^{−s'A}Q f(s') ds' ∈ ran Q` (the paper's `W_{2,u}(0)`) is additive on continuous
  `μ`-decaying forcings, and whenever `‖f(s)‖ ≤ M e^{−μs}`, `‖U f‖ ≤ CM` and the mild solution
  with data `−U f` decays: `‖T s (−U f) + ∫₀ˢ T(s − s') f(s') ds'‖ ≤ C M e^{−λ_s s}`.
-/

open Set Filter Topology MeasureTheory
open NormedSpace (exp)

noncomputable section

namespace KineticTheory.Landau.Implosion.A2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (T : C0Semigroup ℂ H)

/-- `A|_V` as a continuous operator on a finite-dimensional invariant subspace. -/
def genL (V : Submodule ℂ H) [FiniteDimensional ℂ V] (hdom : ∀ v ∈ V, v ∈ T.generator.domain)
    (hinv : ∀ v (hv : v ∈ V), T.generator ⟨v, hdom v hv⟩ ∈ V) : V →L[ℂ] V :=
  LinearMap.toContinuousLinearMap (restrictGen T V hdom hinv)

omit [CompleteSpace H] in
/-- If `∀ v ∈ V, v ∈ T.generator.domain` and `∀ v (hv : v ∈ V), T.generator ⟨v, hdom v hv⟩ ∈ V`,
then `(genL T V hdom hinv v : H)` equals `T.generator ⟨v, hdom v v.2⟩`. -/
theorem genL_apply (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (hdom : ∀ v ∈ V, v ∈ T.generator.domain)
    (hinv : ∀ v (hv : v ∈ V), T.generator ⟨v, hdom v hv⟩ ∈ V) (v : V) :
    (genL T V hdom hinv v : H) = T.generator ⟨v, hdom v v.property⟩ := rfl

section Exp

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- `t ↦ exp(tB)` on a finite-dimensional space. -/
def expL (B : W →L[ℂ] W) (t : ℝ) : W →L[ℂ] W := exp (t • B)

/-- `expL B (s + t)` equals `expL B s * expL B t`. -/
theorem expL_add (B : W →L[ℂ] W) (s t : ℝ) : expL B (s + t) = expL B s * expL B t := by
  have := FiniteDimensional.completeSpace ℂ W
  let : NormedAlgebra ℚ (W →L[ℂ] W) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [expL, expL, expL, add_smul,
    NormedSpace.exp_add_of_commute ((Commute.refl B).smul_left s |>.smul_right t)]

omit [FiniteDimensional ℂ W] in
/-- `expL B 0 v` equals `v`. -/
theorem expL_zero_apply (B : W →L[ℂ] W) (v : W) : expL B 0 v = v := by
  rw [expL, zero_smul, NormedSpace.exp_zero]; rfl

/-- `expL B t (expL B (-t) v)` equals `v`. -/
theorem expL_apply_neg (B : W →L[ℂ] W) (t : ℝ) (v : W) : expL B t (expL B (-t) v) = v := by
  rw [← mul_apply_eq_comp, ← expL_add, add_neg_cancel, expL_zero_apply]

/-- `expL B s (expL B (-t) v)` equals `expL B (s - t) v`. -/
theorem expL_sub_apply (B : W →L[ℂ] W) (s t : ℝ) (v : W) :
    expL B s (expL B (-t) v) = expL B (s - t) v := by
  rw [← mul_apply_eq_comp, ← expL_add, sub_eq_add_neg]

/-- The derivative of `expL B` at `t` is `expL B t * B`. -/
theorem hasDerivAt_expL (B : W →L[ℂ] W) (t : ℝ) : HasDerivAt (expL B) (expL B t * B) t := by
  have := FiniteDimensional.completeSpace ℂ W
  exact hasDerivAt_exp_smul_const (𝕂 := ℝ) B t

/-- The derivative of `(fun τ : ℝ ↦ expL B (-τ))` at `t` is `-(expL B (-t) * B)`. -/
theorem hasDerivAt_expL_neg (B : W →L[ℂ] W) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ expL B (-τ)) (-(expL B (-t) * B)) t := by
  have h := (hasDerivAt_expL B (-t)).scomp t (hasDerivAt_neg t)
  rw [neg_one_smul] at h
  exact h

/-- If the derivative of `c` within `S` at `t` is `c'`, then the derivative of the map `fun τ ↦
expL B (-τ) (c τ)` within `S` at `t` is `-(expL B (-t) (B (c t))) + expL B (-t) c'`. -/
theorem hasDerivWithinAt_expL_neg_apply (B : W →L[ℂ] W) {c : ℝ → W} {c' : W} {S : Set ℝ} {t : ℝ}
    (hc : HasDerivWithinAt c c' S t) :
    HasDerivWithinAt (fun τ ↦ expL B (-τ) (c τ))
      (-(expL B (-t) (B (c t))) + expL B (-t) c') S t := by
  have hE := (ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_expL_neg B t)
  have h := hE.hasDerivWithinAt.clm_apply hc
  exact h

/-- `expL B` is continuous. -/
theorem continuous_expL (B : W →L[ℂ] W) : Continuous (expL B) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_expL B t).continuousAt

end Exp

/-- **On a finite-dimensional invariant subspace, `T t = exp(t A|_V)`.** -/
theorem orbit_eq_exp (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (hdom : ∀ v ∈ V, v ∈ T.generator.domain)
    (hinv : ∀ v (hv : v ∈ V), T.generator ⟨v, hdom v hv⟩ ∈ V)
    (hTV : ∀ t : ℝ, 0 ≤ t → ∀ v ∈ V, T t v ∈ V) (PV : H →L[ℂ] V) (hPV : ∀ v : V, PV v = v)
    {t : ℝ} (ht : 0 ≤ t) (v : V) :
    T t (v : H) = (expL (genL T V hdom hinv) t v : H) := by
  set B := genL T V hdom hinv
  set c : ℝ → V := fun τ ↦ PV (T τ v)
  have hc : ∀ τ, 0 ≤ τ → (c τ : H) = T τ v := fun τ hτ ↦ by
    have := hPV ⟨T τ v, hTV τ hτ v v.property⟩
    simp only [c]
    rw [this]
  have hdc : ∀ τ, 0 ≤ τ → HasDerivWithinAt c (B (c τ)) (Ici 0) τ := by
    intro τ hτ
    have h1 := T.hasDerivWithinAt_apply ⟨v, hdom v v.property⟩ hτ
    have h2 := (PV.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt τ h1
    refine h2.congr_deriv ?_
    have e1 : T τ (T.generator ⟨v, hdom v v.property⟩) = T.generator ⟨T τ v,
        T.apply_mem_domain (hdom v v.property) hτ⟩ := (T.generator_apply_apply _ hτ).symm
    have hmem : T.generator ⟨T τ v, T.apply_mem_domain (hdom v v.property) hτ⟩ ∈ V := by
      have := hinv (T τ v) (hTV τ hτ v v.property)
      exact this
    refine Subtype.ext ?_
    rw [genL_apply]
    change ((PV (T τ (T.generator ⟨v, hdom v v.property⟩)) : V) : H) = _
    rw [e1, hPV ⟨_, hmem⟩]
    change T.generator _ = T.generator _
    congr 1
    exact Subtype.ext (hc τ hτ).symm
  set φ : ℝ → V := fun τ ↦ expL B (-τ) (c τ)
  have hdφ : ∀ τ, 0 ≤ τ → HasDerivWithinAt φ 0 (Ici 0) τ := by
    intro τ hτ
    have h := hasDerivWithinAt_expL_neg_apply B (hdc τ hτ)
    rwa [neg_add_cancel] at h
  have hcont : ContinuousOn φ (Icc 0 t) := fun τ hτ ↦
    ((hdφ τ hτ.1).continuousWithinAt).mono (fun x hx ↦ hx.1)
  have hconst := constant_of_has_deriv_right_zero hcont (fun x hx ↦
    (hdφ x hx.1).mono (Ici_subset_Ici.2 hx.1)) t ⟨ht, le_rfl⟩
  have h0 : φ 0 = v := by
    simp only [φ, c, neg_zero, expL_zero_apply, C0Semigroup.map_zero_apply]
    exact hPV v
  rw [h0] at hconst
  rw [← hc t ht]
  congr 1
  rw [← hconst]
  exact (expL_apply_neg B t (c t)).symm

/-! ### The splitting hypotheses -/

section Splitting

variable (Q : H →L[ℂ] H) (hQ : Q * Q = Q)
  (hfin : FiniteDimensional ℂ (LinearMap.range (Q : H →ₗ[ℂ] H)))
  (hcomm : ∀ t : ℝ, 0 ≤ t → Commute (T t) Q) (hdom : ∀ x : H, Q x ∈ T.generator.domain)

include hQ in
omit [CompleteSpace H] in
/-- If `v ∈ LinearMap.range (Q : H →ₗ[ℂ] H)`, then `Q v` equals `v`. -/
theorem Q_of_mem {v : H} (hv : v ∈ LinearMap.range (Q : H →ₗ[ℂ] H)) : Q v = v := by
  obtain ⟨y, rfl⟩ := hv
  change (Q * Q) y = Q y
  rw [hQ]

include hcomm hQ in
omit [CompleteSpace H] in
/-- If `0 ≤ t` and `v ∈ LinearMap.range (Q : H →ₗ[ℂ] H)`, then `T t v` belongs to the range of `(Q
: H →ₗ[ℂ] H)`. -/
theorem T_mem_range {t : ℝ} (ht : 0 ≤ t) {v : H} (hv : v ∈ LinearMap.range (Q : H →ₗ[ℂ] H)) :
    T t v ∈ LinearMap.range (Q : H →ₗ[ℂ] H) := by
  refine ⟨T t v, ?_⟩
  have := congrArg (fun S : H →L[ℂ] H ↦ S v) (hcomm t ht).eq
  change T t (Q v) = Q (T t v) at this
  change Q (T t v) = T t v
  rw [← this, Q_of_mem Q hQ hv]

include hQ hdom in
omit [CompleteSpace H] in
/-- If `v ∈ LinearMap.range (Q : H →ₗ[ℂ] H)`, then `v` belongs to `T.generator.domain`. -/
theorem dom_of_mem {v : H} (hv : v ∈ LinearMap.range (Q : H →ₗ[ℂ] H)) :
    v ∈ T.generator.domain := by
  rw [← Q_of_mem Q hQ hv]; exact hdom v

include hfin hcomm hQ in
omit [CompleteSpace H] in
/-- If `v ∈ LinearMap.range (Q : H →ₗ[ℂ] H)` and `v ∈ T.generator.domain`, then `T.generator ⟨v,
hd⟩` belongs to the range of `(Q : H →ₗ[ℂ] H)`. -/
theorem gen_mem_range (v : H) (hv : v ∈ LinearMap.range (Q : H →ₗ[ℂ] H))
    (hd : v ∈ T.generator.domain) :
    T.generator ⟨v, hd⟩ ∈ LinearMap.range (Q : H →ₗ[ℂ] H) := by
  have := hfin
  have hVc : IsClosed ((LinearMap.range (Q : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
    Submodule.isClosed_of_finiteDimensional _
  refine hVc.mem_of_tendsto (T.hasGenAt_generator ⟨v, hd⟩) ?_
  filter_upwards [self_mem_nhdsWithin] with h' hh'
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (T_mem_range T Q hQ hcomm
    (le_of_lt hh') hv) hv)

end Splitting

/-! ### Lemma 9.8 -/

/-- If `0 < b` and `0 ≤ s`, then `∫ x in (0 : ℝ)..s, Real.exp (-b * x)` is bounded above by `1 /
b`. -/
theorem integral_exp_Ioc_le {b : ℝ} (hb : 0 < b) (s : ℝ) (hs : 0 ≤ s) :
    ∫ x in (0 : ℝ)..s, Real.exp (-b * x) ≤ 1 / b := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := s) Real.exp
    (show -b ≠ 0 by linarith)
  rw [h, integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
  have he : Real.exp (-b * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  rw [show (-b)⁻¹ * (Real.exp (-b * s) - 1) = (1 - Real.exp (-b * s)) / b by
    field_simp; ring]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-b * s)]) hb.le

/-- The part of the corrected solution in the range of `Q` is minus the integral over `(s, ∞)` of
the forcing (step in the proof of `exists_unstable_correction`). -/
private theorem exists_unstable_correction_hQD {H : Type u_1} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : C0Semigroup ℂ H} {Q : H →L[ℂ] H}
    (hcomm : ∀ (t : ℝ), 0 ≤ t → Commute (T.toFun t) Q) [FiniteDimensional ℂ ↥(↑Q : H →ₗ[ℂ] H).range]
    (hQV : ∀ v ∈ (↑Q : H →ₗ[ℂ] H).range, (Q : H → H) v = v)
    (hdomV : ∀ v ∈ (↑Q : H →ₗ[ℂ] H).range, v ∈ T.generator.domain)
    (hinv : ∀ (v : H) (hv : v ∈ (↑Q : H →ₗ[ℂ] H).range), (↑T.generator : ↥T.generator.domain → H)
    ⟨v, hdomV v hv⟩ ∈ (↑Q : H →ₗ[ℂ] H).range)
    (hPVc : ∀ (x : H), (↑((Q.codRestrict (↑Q : H →ₗ[ℂ] H).range fun x ↦ LinearMap.mem_range_self (↑Q
    : H →ₗ[ℂ] H) x : H → ↥(↑Q : H →ₗ[ℂ] H).range) x) : H) = (Q : H → H) x)
    (hTE : ∀ (t : ℝ), 0 ≤ t → ∀ (v : ↥(↑Q : H →ₗ[ℂ] H).range), (T.toFun t : H → H) (↑v : H) =
    (↑((expL (genL T (↑Q : H →ₗ[ℂ] H).range hdomV hinv) t : ↥(↑Q : H →ₗ[ℂ] H).range → ↥(↑Q : H →ₗ[ℂ]
    H).range) v) : H)) {f : ℝ → H}
    (hgc : Continuous fun s ↦ (Q.codRestrict (↑Q : H →ₗ[ℂ] H).range fun x ↦ LinearMap.mem_range_self
    (↑Q : H →ₗ[ℂ] H) x : H → ↥(↑Q : H →ₗ[ℂ] H).range) (f s))
    (hFint : IntegrableOn (fun s' ↦ (expL (genL T (↑Q : H →ₗ[ℂ] H).range hdomV hinv) (-s') : ↥(↑Q :
    H →ₗ[ℂ] H).range → ↥(↑Q : H →ₗ[ℂ] H).range) ((Q.codRestrict (↑Q : H →ₗ[ℂ] H).range fun x ↦
    LinearMap.mem_range_self (↑Q : H →ₗ[ℂ] H) x : H → ↥(↑Q : H →ₗ[ℂ] H).range) (f s'))) (Ioi 0)
    volume) {s : ℝ} (hs : 0 ≤ s)
    (hQint : (Q : H → H) (∫ s' in 0..s, (T.toFun (s - s') : H → H) (f s')) = ∫ s' in 0..s, (T.toFun
    (s - s') : H → H) ((Q : H → H) (f s'))) :
    (Q : H → H) ((T.toFun s : H → H) (-(↑(∫ s' in Ioi 0, (expL (genL T (↑Q : H →ₗ[ℂ] H).range hdomV
    hinv) (-s') : ↥(↑Q : H →ₗ[ℂ] H).range → ↥(↑Q : H →ₗ[ℂ] H).range) ((Q.codRestrict (↑Q : H →ₗ[ℂ]
    H).range fun x ↦ LinearMap.mem_range_self (↑Q : H →ₗ[ℂ] H) x : H → ↥(↑Q : H →ₗ[ℂ] H).range) (f
    s'))) : H)) + ∫ s' in 0..s, (T.toFun (s - s') : H → H) (f s')) = -(↑(∫ s' in Ioi s, (expL (genL
    T (↑Q : H →ₗ[ℂ] H).range hdomV hinv) (s - s') : ↥(↑Q : H →ₗ[ℂ] H).range → ↥(↑Q : H →ₗ[ℂ]
    H).range) ((Q.codRestrict (↑Q : H →ₗ[ℂ] H).range fun x ↦ LinearMap.mem_range_self (↑Q : H →ₗ[ℂ]
    H) x : H → ↥(↑Q : H →ₗ[ℂ] H).range) (f s'))) : H) := by
  set V : Submodule ℂ H := LinearMap.range (Q : H →ₗ[ℂ] H) with hV_def
  set PV : H →L[ℂ] V := Q.codRestrict V (fun x ↦ LinearMap.mem_range_self _ x) with hPV_def
  set B : ↥V →L[ℂ] ↥V := genL T V hdomV hinv with hB_def
  set E : ℝ → ↥V →L[ℂ] ↥V := expL B with hE_def
  set g : ℝ → V := fun s ↦ PV (f s) with hg_def
  set F : ℝ → V := fun s' ↦ E (-s') (g s') with hF_def
  set uV : V := ∫ s' in Ioi 0, F s' with huV_def
  set D : H := T s (-(uV : H)) + ∫ s' in (0 : ℝ)..s, T (s - s') (f s') with hD_def
  have e1 : Q (T s (-(uV : H))) = -(E s uV : H) := by
    have := congrArg (fun S : H →L[ℂ] H ↦ S (-(uV : H))) (hcomm s hs).eq
    change T s (Q (-(uV : H))) = Q (T s (-(uV : H))) at this
    rw [← this, map_neg, hQV _ uV.property, map_neg, hTE s hs]
  have e2 : ∫ s' in (0 : ℝ)..s, T (s - s') (Q (f s')) =
      ((∫ s' in (0 : ℝ)..s, E (s - s') (g s') : V) : H) := by
    have hint : IntervalIntegrable (fun s' ↦ E (s - s') (g s')) volume 0 s :=
      (((continuous_expL B).comp (continuous_const.sub continuous_id)).clm_apply
        hgc).intervalIntegrable _ _
    refine (intervalIntegral.integral_congr fun r hr ↦ ?_).trans
      (V.subtypeL.intervalIntegral_comp_comm hint)
    rw [uIcc_of_le hs] at hr
    change T (s - r) (Q (f r)) = (E (s - r) (PV (f r)) : H)
    rw [← hTE (s - r) (by linarith [hr.2]), hPVc]
  have hEF : ∀ s', E s (F s') = E (s - s') (g s') := fun s' ↦ expL_sub_apply B s s' _
  have hGint : IntegrableOn (fun s' ↦ E (s - s') (g s')) (Ioi 0) := by
    exact ((E s).integrable_comp hFint).congr (Eventually.of_forall fun s' ↦ hEF s')
  have e3 : E s uV = (∫ s' in Ioc 0 s, E (s - s') (g s')) +
      ∫ s' in Ioi s, E (s - s') (g s') := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hGint.mono_set Ioc_subset_Ioi_self) (hGint.mono_set (Ioi_subset_Ioi hs)),
      Ioc_union_Ioi_eq_Ioi hs, ← (E s).integral_comp_comm hFint]
    simp_rw [hEF]
  rw [map_add, e1, hQint, e2, e3, intervalIntegral.integral_of_le hs]
  push_cast
  abel

/-- Exponential decay of the part of the corrected solution in the range of `1 - Q` (step in the
proof of `exists_unstable_correction`). -/
private theorem exists_unstable_correction_hPDb {H : Type u_1} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : C0Semigroup ℂ H} {Q : H →L[ℂ] H} (hQ : Q * Q = Q) {lamS μ : ℝ}
    [FiniteDimensional ℂ ↥(↑Q : H →ₗ[ℂ] H).range]
    (hdomV : ∀ v ∈ (↑Q : H →ₗ[ℂ] H).range, v ∈ T.generator.domain)
    (hinv : ∀ (v : H) (hv : v ∈ (↑Q : H →ₗ[ℂ] H).range), (↑T.generator : ↥T.generator.domain → H)
    ⟨v, hdomV v hv⟩ ∈ (↑Q : H →ₗ[ℂ] H).range) {Cd : ℝ}
    (hCd : ∀ (t : ℝ), 0 ≤ t → ∀ (x : H), (Q : H → H) x = 0 → ‖(T.toFun t : H → H) x‖ ≤ Cd * Real.exp
    (-lamS * t) * ‖x‖) (hb2 : 0 < μ - lamS) {f : ℝ → H} {M : ℝ}
    (hM : ∀ (s : ℝ), 0 ≤ s → ‖f s‖ ≤ M * Real.exp (-μ * s)) (hM0 : 0 ≤ M) {s : ℝ} (hs : 0 ≤ s)
    (hPD : ((T.toFun s : H → H) (-(↑(∫ s' in Ioi 0, (expL (genL T (↑Q : H →ₗ[ℂ] H).range hdomV hinv)
    (-s') : ↥(↑Q : H →ₗ[ℂ] H).range → ↥(↑Q : H →ₗ[ℂ] H).range) ((Q.codRestrict (↑Q : H →ₗ[ℂ]
    H).range fun x ↦ LinearMap.mem_range_self (↑Q : H →ₗ[ℂ] H) x : H → ↥(↑Q : H →ₗ[ℂ] H).range) (f
    s'))) : H)) + ∫ s' in 0..s, (T.toFun (s - s') : H → H) (f s')) - (Q : H → H) ((T.toFun s : H →
    H) (-(↑(∫ s' in Ioi 0, (expL (genL T (↑Q : H →ₗ[ℂ] H).range hdomV hinv) (-s') : ↥(↑Q : H →ₗ[ℂ]
    H).range → ↥(↑Q : H →ₗ[ℂ] H).range) ((Q.codRestrict (↑Q : H →ₗ[ℂ] H).range fun x ↦
    LinearMap.mem_range_self (↑Q : H →ₗ[ℂ] H) x : H → ↥(↑Q : H →ₗ[ℂ] H).range) (f s'))) : H)) + ∫ s'
    in 0..s, (T.toFun (s - s') : H → H) (f s')) = ∫ s' in 0..s, (T.toFun (s - s') : H → H) (f s' -
    (Q : H → H) (f s'))) : ‖((T.toFun s : H → H) (-(↑(∫ s' in Ioi 0, (expL (genL T (↑Q : H →ₗ[ℂ]
    H).range hdomV hinv) (-s') : ↥(↑Q : H →ₗ[ℂ] H).range → ↥(↑Q : H →ₗ[ℂ] H).range) ((Q.codRestrict
    (↑Q : H →ₗ[ℂ] H).range fun x ↦ LinearMap.mem_range_self (↑Q : H →ₗ[ℂ] H) x : H → ↥(↑Q : H →ₗ[ℂ]
    H).range) (f s'))) : H)) + ∫ s' in 0..s, (T.toFun (s - s') : H → H) (f s')) - (Q : H → H)
    ((T.toFun s : H → H) (-(↑(∫ s' in Ioi 0, (expL (genL T (↑Q : H →ₗ[ℂ] H).range hdomV hinv) (-s')
    : ↥(↑Q : H →ₗ[ℂ] H).range → ↥(↑Q : H →ₗ[ℂ] H).range) ((Q.codRestrict (↑Q : H →ₗ[ℂ] H).range fun
    x ↦ LinearMap.mem_range_self (↑Q : H →ₗ[ℂ] H) x : H → ↥(↑Q : H →ₗ[ℂ] H).range) (f s'))) : H)) +
    ∫ s' in 0..s, (T.toFun (s - s') : H → H) (f s'))‖ ≤ max Cd 0 * ‖1 - Q‖ * M / (μ - lamS) *
    Real.exp (-lamS * s) := by
  set V : Submodule ℂ H := LinearMap.range (Q : H →ₗ[ℂ] H) with hV_def
  set PV : H →L[ℂ] V := Q.codRestrict V (fun x ↦ LinearMap.mem_range_self _ x) with hPV_def
  set B : ↥V →L[ℂ] ↥V := genL T V hdomV hinv with hB_def
  set E : ℝ → ↥V →L[ℂ] ↥V := expL B with hE_def
  set Cd' : ℝ := max Cd 0 with hCd'_def
  set g : ℝ → V := fun s ↦ PV (f s) with hg_def
  set F : ℝ → V := fun s' ↦ E (-s') (g s') with hF_def
  set uV : V := ∫ s' in Ioi 0, F s' with huV_def
  set D : H := T s (-(uV : H)) + ∫ s' in (0 : ℝ)..s, T (s - s') (f s') with hD_def
  rw [hPD]
  have hb : ∀ r ∈ Ioc (0 : ℝ) s, ‖T (s - r) (f r - Q (f r))‖ ≤
      Cd' * ‖(1 : H →L[ℂ] H) - Q‖ * M * Real.exp (-lamS * s) *
        Real.exp (-(μ - lamS) * r) := by
    intro r hr
    have hQ0 : Q (f r - Q (f r)) = 0 := by
      rw [map_sub]
      change Q (f r) - (Q * Q) (f r) = 0
      rw [hQ, sub_self]
    have hP : ‖f r - Q (f r)‖ ≤ ‖(1 : H →L[ℂ] H) - Q‖ * (M * Real.exp (-μ * r)) := by
      have := ((1 : H →L[ℂ] H) - Q).le_opNorm (f r)
      refine this.trans (mul_le_mul_of_nonneg_left (hM r hr.1.le) (norm_nonneg _))
    calc ‖T (s - r) (f r - Q (f r))‖ ≤ Cd * Real.exp (-lamS * (s - r)) * ‖f r - Q (f r)‖ :=
          hCd _ (by linarith [hr.2]) _ hQ0
      _ ≤ Cd' * Real.exp (-lamS * (s - r)) * ‖f r - Q (f r)‖ := by
          gcongr; exact le_max_left _ _
      _ ≤ Cd' * Real.exp (-lamS * (s - r)) * (‖(1 : H →L[ℂ] H) - Q‖ *
          (M * Real.exp (-μ * r))) := by gcongr
      _ = Cd' * ‖(1 : H →L[ℂ] H) - Q‖ * M * (Real.exp (-lamS * (s - r)) *
          Real.exp (-μ * r)) := by ring
      _ = _ := by rw [← Real.exp_add, mul_assoc (Cd' * ‖(1 : H →L[ℂ] H) - Q‖ * M),
            ← Real.exp_add]; ring_nf
  refine (intervalIntegral.norm_integral_le_of_norm_le hs
    (Eventually.of_forall hb) ((Continuous.intervalIntegrable (by fun_prop) _ _))).trans ?_
  rw [intervalIntegral.integral_const_mul]
  have hI := integral_exp_Ioc_le hb2 s hs
  have hk : 0 ≤ Cd' * ‖(1 : H →L[ℂ] H) - Q‖ * M * Real.exp (-lamS * s) := by positivity
  calc Cd' * ‖(1 : H →L[ℂ] H) - Q‖ * M * Real.exp (-lamS * s) *
        ∫ x in (0 : ℝ)..s, Real.exp (-(μ - lamS) * x)
      ≤ Cd' * ‖(1 : H →L[ℂ] H) - Q‖ * M * Real.exp (-lamS * s) * (1 / (μ - lamS)) :=
        mul_le_mul_of_nonneg_left hI hk
    _ = _ := by ring

/-- **Lemma 9.8** (the unstable correction), with the canonical map
`U f = ∫_{(0,∞)} e^{−s'A} Q f(s') ds'` (so `U f` depends only on `f` on `(0, ∞)`). `U` is additive
on continuous `μ`-decaying forcings (the Bochner integral of a non-integrable function is `0`, so
not on all `f`); this gives the linearity of `A₂` used in Proposition 9.6. -/
theorem exists_unstable_correction (Q : H →L[ℂ] H) (hQ : Q * Q = Q)
    (hfin : FiniteDimensional ℂ (LinearMap.range (Q : H →ₗ[ℂ] H)))
    (hcomm : ∀ t : ℝ, 0 ≤ t → Commute (T t) Q) (hdom : ∀ x : H, Q x ∈ T.generator.domain)
    {lamS lamU μ : ℝ} (hSU : lamS < lamU) (hUμ : lamU < μ)
    (hdec : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : H, Q x = 0 →
      ‖T t x‖ ≤ C * Real.exp (-lamS * t) * ‖x‖)
    (hspec : ∀ (z : ℂ) (x : T.generator.domain), (x : H) ≠ 0 → Q x = x →
      T.generator x = z • (x : H) → -lamU < z.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ U : (ℝ → H) → H, (∀ f, Q (U f) = U f) ∧
      (∀ f g : ℝ → H, Continuous f → Continuous g →
        (∃ M, ∀ s, 0 ≤ s → ‖f s‖ ≤ M * Real.exp (-μ * s)) →
        (∃ M, ∀ s, 0 ≤ s → ‖g s‖ ≤ M * Real.exp (-μ * s)) → U (f - g) = U f - U g) ∧
      ∀ f : ℝ → H, Continuous f → ∀ M : ℝ,
        (∀ s, 0 ≤ s → ‖f s‖ ≤ M * Real.exp (-μ * s)) → ‖U f‖ ≤ C * M ∧
        ∀ s, 0 ≤ s → ‖T s (-U f) + ∫ s' in (0 : ℝ)..s, T (s - s') (f s')‖ ≤
          C * M * Real.exp (-lamS * s) := by
  have := hfin
  set V := LinearMap.range (Q : H →ₗ[ℂ] H)
  have hQV : ∀ v ∈ V, Q v = v := fun v hv ↦ Q_of_mem Q hQ hv
  have hdomV : ∀ v ∈ V, v ∈ T.generator.domain := fun v hv ↦ dom_of_mem T Q hQ hdom hv
  have hinv : ∀ v (hv : v ∈ V), T.generator ⟨v, hdomV v hv⟩ ∈ V :=
    fun v hv ↦ gen_mem_range T Q hQ hfin hcomm v hv _
  have hTV : ∀ t : ℝ, 0 ≤ t → ∀ v ∈ V, T t v ∈ V :=
    fun t ht v hv ↦ T_mem_range T Q hQ hcomm ht hv
  set PV : H →L[ℂ] V := Q.codRestrict V (fun x ↦ LinearMap.mem_range_self _ x)
  have hPV : ∀ v : V, PV v = v := fun v ↦ Subtype.ext (hQV v v.property)
  have hPVc : ∀ x, (PV x : H) = Q x := fun x ↦ rfl
  set B := genL T V hdomV hinv
  set E := expL B
  have hTE : ∀ t : ℝ, 0 ≤ t → ∀ v : V, T t (v : H) = (E t v : H) :=
    fun t ht v ↦ orbit_eq_exp T V hdomV hinv hTV PV hPV ht v
  obtain ⟨Cu, hCu⟩ := FluidEquations.CompressibleEuler.Implosion.LinearStability.unstable_backward
    T Q hQ hfin hcomm hdom hspec
  set Cu' := max Cu 0
  have hback : ∀ t : ℝ, 0 ≤ t → ∀ v : V, ‖E (-t) v‖ ≤ Cu' * Real.exp (lamU * t) * ‖v‖ := by
    intro t ht v
    have h := hCu t ht (E (-t) v : H) (hQV _ (E (-t) v).property)
    rw [hTE t ht, expL_apply_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le) (norm_nonneg _))
  obtain ⟨Cd, hCd⟩ := hdec
  set Cd' := max Cd 0
  have hb1 : 0 < μ - lamU := by linarith
  have hb2 : 0 < μ - lamS := by linarith
  set C := Cu' * ‖PV‖ * (2 / (μ - lamU)) + Cd' * ‖(1 : H →L[ℂ] H) - Q‖ / (μ - lamS)
  have hCu0 : 0 ≤ Cu' := le_max_right _ _
  have hCd0 : 0 ≤ Cd' := le_max_right _ _
  have hC0 : 0 ≤ C := by positivity
  have hg' : ∀ (f : ℝ → H) (M : ℝ), (∀ s, 0 ≤ s → ‖f s‖ ≤ M * Real.exp (-μ * s)) →
      ∀ s, 0 ≤ s → ‖PV (f s)‖ ≤ ‖PV‖ * M * Real.exp (-μ * s) := fun f M hM s hs ↦ by
    calc ‖PV (f s)‖ ≤ ‖PV‖ * ‖f s‖ := PV.le_opNorm _
      _ ≤ ‖PV‖ * (M * Real.exp (-μ * s)) := mul_le_mul_of_nonneg_left (hM s hs) (norm_nonneg PV)
      _ = _ := by ring
  -- the integrand of `U f` decays
  have hFb' : ∀ (f : ℝ → H) (M : ℝ), (∀ s, 0 ≤ s → ‖f s‖ ≤ M * Real.exp (-μ * s)) →
      ∀ s', 0 ≤ s' → ‖E (-s') (PV (f s'))‖ ≤ Cu' * ‖PV‖ * M * Real.exp (-(μ - lamU) * s') := by
    intro f M hM s' hs'
    calc ‖E (-s') (PV (f s'))‖ ≤ Cu' * Real.exp (lamU * s') * ‖PV (f s')‖ := hback s' hs' _
      _ ≤ Cu' * Real.exp (lamU * s') * (‖PV‖ * M * Real.exp (-μ * s')) := by
          gcongr; exact hg' f M hM s' hs'
      _ = Cu' * ‖PV‖ * M * (Real.exp (lamU * s') * Real.exp (-μ * s')) := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hexpI : ∀ c : ℝ, IntegrableOn (fun x ↦ Real.exp (-(μ - lamU) * x)) (Ioi c) :=
    fun c ↦ integrableOn_exp_mul_Ioi (by linarith) c
  have hFint' : ∀ f : ℝ → H, Continuous f → ∀ M : ℝ,
      (∀ s, 0 ≤ s → ‖f s‖ ≤ M * Real.exp (-μ * s)) →
      IntegrableOn (fun s' ↦ E (-s') (PV (f s'))) (Ioi 0) := by
    intro f hf M hM
    refine Integrable.mono' ((hexpI 0).const_mul (Cu' * ‖PV‖ * M))
      (((continuous_expL B).comp continuous_neg).clm_apply
        (PV.continuous.comp hf)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s' hs' ↦ ?_)
    exact hFb' f M hM s' (le_of_lt hs')
  let U : (ℝ → H) → H := fun f ↦ ((∫ s' in Ioi 0, E (-s') (PV (f s')) : V) : H)
  refine ⟨C, hC0, U, fun f ↦ hQV _ (∫ s' in Ioi 0, E (-s') (PV (f s')) : V).property, ?_,
    fun f hf M hM ↦ ?_⟩
  · rintro f₁ f₂ hf₁ hf₂ ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩
    simp only [U, Pi.sub_apply, map_sub]
    rw [integral_sub (hFint' f₁ hf₁ M₁ hM₁) (hFint' f₂ hf₂ M₂ hM₂), Submodule.coe_sub]
  set g : ℝ → V := fun s ↦ PV (f s)
  have hgc : Continuous g := PV.continuous.comp hf
  set F : ℝ → V := fun s' ↦ E (-s') (g s')
  set uV : V := ∫ s' in Ioi 0, F s'
  change ‖(uV : H)‖ ≤ C * M ∧ ∀ s, 0 ≤ s → ‖T s (-(uV : H)) +
    ∫ s' in (0 : ℝ)..s, T (s - s') (f s')‖ ≤ C * M * Real.exp (-lamS * s)
  have hM0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (hM 0 le_rfl)
    simpa using this
  have hg : ∀ s, 0 ≤ s → ‖g s‖ ≤ ‖PV‖ * M * Real.exp (-μ * s) := hg' f M hM
  have hFb : ∀ s', 0 ≤ s' → ‖F s'‖ ≤ Cu' * ‖PV‖ * M * Real.exp (-(μ - lamU) * s') :=
    hFb' f M hM
  have hFint : IntegrableOn F (Ioi 0) := hFint' f hf M hM
  -- the bound on `u`
  have hu : ‖uV‖ ≤ Cu' * ‖PV‖ * M / (μ - lamU) := by
    refine (norm_integral_le_of_norm_le ((hexpI 0).const_mul (Cu' * ‖PV‖ * M))
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s' hs' ↦
        hFb s' (le_of_lt hs')))).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero]
    field_simp
  refine ⟨?_, fun s hs ↦ ?_⟩
  · calc ‖(uV : H)‖ = ‖uV‖ := rfl
      _ ≤ Cu' * ‖PV‖ * M / (μ - lamU) := hu
      _ ≤ C * M := by
          have h1 : Cu' * ‖PV‖ * M / (μ - lamU) ≤ Cu' * ‖PV‖ * (2 / (μ - lamU)) * M := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            have : 0 ≤ Cu' * ‖PV‖ * M * (μ - lamU)⁻¹ := by positivity
            nlinarith
          have h2 : 0 ≤ Cd' * ‖(1 : H →L[ℂ] H) - Q‖ / (μ - lamS) * M := by positivity
          simp only [C, add_mul]
          linarith
  -- integrability of Duhamel integrands
  have hII : ∀ φ : ℝ → H, Continuous φ →
      IntervalIntegrable (fun r ↦ T (s - r) (φ r)) volume 0 s := by
    intro φ hφ
    refine ContinuousOn.intervalIntegrable_of_Icc hs ?_
    refine T.continuousOn_uncurry.comp (f := fun r ↦ (s - r, φ r))
      ((continuous_const.sub continuous_id).prodMk hφ).continuousOn fun r hr ↦ ⟨?_, mem_univ _⟩
    change (0 : ℝ) ≤ s - r
    linarith [hr.2]
  set D := T s (-(uV : H)) + ∫ s' in (0 : ℝ)..s, T (s - s') (f s')
  -- the unstable part
  have hQint : Q (∫ s' in (0 : ℝ)..s, T (s - s') (f s')) =
      ∫ s' in (0 : ℝ)..s, T (s - s') (Q (f s')) := by
    rw [← Q.intervalIntegral_comp_comm (hII f hf)]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hs] at hr
    have := congrArg (fun S : H →L[ℂ] H ↦ S (f r)) (hcomm (s - r) (by linarith [hr.2])).eq
    exact this.symm
  have hQD : Q D = -((∫ s' in Ioi s, E (s - s') (g s') : V) : H) := exists_unstable_correction_hQD
      hcomm hQV hdomV hinv hPVc hTE hgc hFint hs hQint
  have hQDb : ‖Q D‖ ≤ Cu' * ‖PV‖ * M / (μ - lamU) * Real.exp (-μ * s) := by
    rw [hQD, norm_neg]
    change ‖∫ s' in Ioi s, E (s - s') (g s')‖ ≤ _
    have hb : ∀ s' ∈ Ioi s, ‖E (s - s') (g s')‖ ≤
        Cu' * ‖PV‖ * M * Real.exp (-lamU * s) * Real.exp (-(μ - lamU) * s') := by
      intro s' hs'
      have hss : 0 ≤ s' - s := by linarith [mem_Ioi.1 hs']
      have e : s - s' = -(s' - s) := by ring
      calc ‖E (s - s') (g s')‖ ≤ Cu' * Real.exp (lamU * (s' - s)) * ‖g s'‖ := by
            rw [e]; exact hback _ hss _
        _ ≤ Cu' * Real.exp (lamU * (s' - s)) * (‖PV‖ * M * Real.exp (-μ * s')) := by
            gcongr; exact hg s' (by linarith [mem_Ioi.1 hs'])
        _ = Cu' * ‖PV‖ * M * (Real.exp (lamU * (s' - s)) * Real.exp (-μ * s')) := by ring
        _ = _ := by rw [← Real.exp_add, mul_assoc (Cu' * ‖PV‖ * M), ← Real.exp_add]; ring_nf
    refine (norm_integral_le_of_norm_le (((hexpI s).const_mul _))
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hb))).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
    rw [show -μ * s = -lamU * s + -(μ - lamU) * s by ring, Real.exp_add]
    field_simp
  -- the stable part
  have hPD : D - Q D = ∫ s' in (0 : ℝ)..s, T (s - s') (f s' - Q (f s')) := by
    have e1 : Q (T s (-(uV : H))) = T s (-(uV : H)) := by
      have := congrArg (fun S : H →L[ℂ] H ↦ S (-(uV : H))) (hcomm s hs).eq
      change T s (Q (-(uV : H))) = Q (T s (-(uV : H))) at this
      rw [← this, map_neg, hQV _ uV.property]
    simp only [D, map_add, e1, hQint]
    have e2 : ∫ s' in (0 : ℝ)..s, T (s - s') (f s' - Q (f s')) =
        (∫ s' in (0 : ℝ)..s, T (s - s') (f s')) - ∫ s' in (0 : ℝ)..s, T (s - s') (Q (f s')) := by
      simp_rw [map_sub]
      exact intervalIntegral.integral_sub (hII f hf) (hII (fun r ↦ Q (f r)) (Q.continuous.comp hf))
    rw [e2]
    abel
  have hPDb : ‖D - Q D‖ ≤ Cd' * ‖(1 : H →L[ℂ] H) - Q‖ * M / (μ - lamS) * Real.exp (-lamS * s) :=
      exists_unstable_correction_hPDb hQ hdomV hinv hCd hb2 hM hM0 hs hPD
  -- conclusion
  have hμs : Real.exp (-μ * s) ≤ Real.exp (-lamS * s) :=
    Real.exp_le_exp.2 (by nlinarith)
  calc ‖D‖ = ‖Q D + (D - Q D)‖ := by rw [add_sub_cancel]
    _ ≤ ‖Q D‖ + ‖D - Q D‖ := norm_add_le _ _
    _ ≤ Cu' * ‖PV‖ * M / (μ - lamU) * Real.exp (-lamS * s) +
        Cd' * ‖(1 : H →L[ℂ] H) - Q‖ * M / (μ - lamS) * Real.exp (-lamS * s) := by
        gcongr
        exact hQDb.trans (mul_le_mul_of_nonneg_left hμs (by positivity))
    _ ≤ C * M * Real.exp (-lamS * s) := by
        have he := Real.exp_pos (-lamS * s)
        have h1 : Cu' * ‖PV‖ * M / (μ - lamU) ≤ Cu' * ‖PV‖ * (2 / (μ - lamU)) * M := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          have : 0 ≤ Cu' * ‖PV‖ * M * (μ - lamU)⁻¹ := by positivity
          nlinarith
        have e : C * M * Real.exp (-lamS * s) = Cu' * ‖PV‖ * (2 / (μ - lamU)) * M *
            Real.exp (-lamS * s) + Cd' * ‖(1 : H →L[ℂ] H) - Q‖ * M / (μ - lamS) *
              Real.exp (-lamS * s) := by simp only [C]; ring
        rw [e]
        gcongr

end KineticTheory.Landau.Implosion.A2
