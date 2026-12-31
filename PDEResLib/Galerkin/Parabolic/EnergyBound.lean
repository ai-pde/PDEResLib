import PDEResLib.Galerkin.Parabolic.Pointwise
import PDEResLib.Galerkin.Hyperbolic.SecondOrder.Pointwise

/-!
# Parabolic problems: energy bounds and the primitive identity

For a pointwise solution of `u' + A(t)u = f`, `u(0) = u₀` (`IsPointwiseSolution`):

* `IsPointwiseSolution.exists_primitive` — the primitive identity in `V'`:
  `ιᵀιu(t) = ιᵀu₀ + ∫₀ᵗ u'` for a.e. `t`, with `u'(t)v + a(t; u, v) = f(t)v`;
* `IsPointwiseSolution.norm_sq_le` — the energy bound for the continuous `H`-representative:
  `‖uc(t)‖²_H ≤ e^{2|γ|T} (‖u₀‖² + θ⁻¹ ∫₀ᵀ ‖f‖²_{V'})` on `[0,T]` (Gårding);
* `IsPointwiseSolution.norm_sq_le_of_lower` — without forcing, a lower bound
  `a(t; v, v) ≥ −β‖ιv‖²` alone gives `‖uc(t)‖²_H ≤ e^{2|β|T} ‖u₀‖²` (the dissipative part of `a`
  plays no role, so the bound is uniform in, e.g., the viscosity).

The energy bounds come from the Lions–Magenes theorem
`PDEResLib.GelfandTriple.MemW.exists_continuousOn_norm_sq_eq` (continuity and the energy identity
`‖uc(t)‖² = ‖u₀‖² + 2∫₀ᵗ ⟨u', u⟩`) and the Grönwall lemma
`AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral`; the primitive identity is the
`V'`-valued primitive representation
`HasWeakLineDeriv.exists_ae_eq_add_intervalIntegral_of_integrableOn`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable {G : GelfandTriple V H} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {M θ γ : ℝ} {T : ℝ}
  {f : ℝ → StrongDual ℝ V} {u₀ : H} {u : ℝ → V}

omit [CompleteSpace V] [InnerProductSpace ℝ V] in
/-- A "∀ v, a.e. t" identity `L(t)v = 0` holds a.e. at `v = u(t)` (no separability of `V`: the
essential range of `u` is separable). -/
private lemma ae_apply_self_eq_zero [NormedSpace ℝ V]
    {μ : Measure ℝ} (hu : AEStronglyMeasurable u μ)
    {L : ℝ → StrongDual ℝ V} (h : ∀ v, ∀ᵐ t ∂μ, L t v = 0) : ∀ᵐ t ∂μ, L t (u t) = 0 := by
  obtain ⟨S, ⟨c, hcc, hSc⟩, hSu⟩ := hu.isSeparable_ae_range
  have hall : ∀ᵐ t ∂μ, ∀ v ∈ c, L t v = 0 := (ae_ball_iff hcc).2 fun v _ ↦ h v
  filter_upwards [hSu, hall] with t ht hL
  have hs : c ⊆ {v | L t v = 0} := fun v hv ↦ hL v hv
  have hc : IsClosed {v | L t v = 0} := isClosed_eq (L t).continuous continuous_const
  exact closure_minimal hs hc (hSc ht)

/-- The energy identity `‖uc(t)‖² = ‖uc(0)‖² + 2∫₀ᵗ u'(u)` for any continuous representative `uc`
(Lions–Magenes, `GelfandTriple.MemW.exists_continuousOn_norm_sq_eq`). -/
private lemma energy_identity_aux (hT : 0 < T) {u' : ℝ → StrongDual ℝ V}
    (hu : MemLp u 2 (volume.restrict (Ioc (0 : ℝ) T)))
    (hu' : MemLp u' 2 (volume.restrict (Ioc (0 : ℝ) T)))
    (hd : PDEResLib.HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ G.jι (u t)) 1 u')
    {uc : ℝ → H}
    (hc : ContinuousOn uc (Icc 0 T))
    (hae : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), uc t = G.ι (u t)) :
    IntervalIntegrable (fun τ ↦ u' τ (u τ)) volume 0 T ∧
      ∀ t ∈ Icc 0 T, ‖uc t‖ ^ 2 = ‖uc 0‖ ^ 2 + 2 * ∫ τ in (0 : ℝ)..t, u' τ (u τ) := by
  obtain ⟨ũ, hũc, hũae, hE⟩ := (show G.MemW 0 T 2 2 u u' from
    ⟨by rw [restrict_Ioo_eq_restrict_Ioc]; exact hu,
      by rw [restrict_Ioo_eq_restrict_Ioc]; exact hu',
      hd⟩).exists_continuousOn_norm_sq_eq hT
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hae' : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), uc t = G.ι (u t) := by
    rw [restrict_Ioo_eq_restrict_Ioc]; exact hae
  have heq : EqOn ũ uc (Icc 0 T) := PDEResLib.TimeDependent.eqOn_Icc_of_ae_eq hT.ne hũc hc (by
    filter_upwards [hũae, hae'] with t h1 h2
    rw [h1, h2])
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
    ((hu'.norm.integrable_mul hu.norm).mono'
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).aestronglyMeasurable_comp₂
        hu'.aestronglyMeasurable hu.aestronglyMeasurable)
      (Eventually.of_forall fun τ ↦ (u' τ).le_opNorm (u τ))), fun t ht ↦ ?_⟩
  rw [← heq ht, ← heq h0T]
  exact hE 0 h0T t ht

/-- Grönwall for `η(t) = c + 2∫₀ᵗ g` (`AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral`).
-/
private lemma add_two_mul_integral_le_exp_mul_mul_add_integral (hT : 0 ≤ T) {g φ : ℝ → ℝ} {K c : ℝ}
    (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hgI : IntervalIntegrable g volume 0 T) (hφI : IntervalIntegrable φ volume 0 T)
    (hφ : ∀ t ∈ Icc 0 T, 0 ≤ φ t)
    (hineq : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)),
      2 * g t ≤ K * (c + 2 * ∫ τ in (0 : ℝ)..t, g τ) + φ t) :
    ∀ t ∈ Icc 0 T, c + 2 * ∫ τ in (0 : ℝ)..t, g τ ≤
        Real.exp (K * T) * (c + ∫ s in (0 : ℝ)..T, φ s) := by
  set η : ℝ → ℝ := fun t ↦ c + 2 * ∫ τ in (0 : ℝ)..t, g τ with hη
  have hηac : AbsolutelyContinuousOnInterval η 0 T :=
    (AbsolutelyContinuousOnInterval.const c 0 T).add
      ((hgI.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).const_mul 2)
  have hder := (ae_restrict_iff' measurableSet_Icc).2
    (hgI.ae_hasDerivAt_integral.mono fun t ht htI ↦ ht (by rwa [uIcc_of_le hT]))
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hineq
  refine AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral hT hK hηac hφI ?_ hφ
    (by simp) hc
  filter_upwards [hder, hineq] with t h1 h2
  rw [((h1 0 left_mem_uIcc).const_mul 2).const_add c |>.deriv]
  exact h2

/-- The primitive identity `ιᵀιu(t) = ιᵀu₀ + ∫₀ᵗ u'` in `V'`. -/
theorem IsPointwiseSolution.exists_primitive (hT : 0 < T) (ha : ParabolicForm G a M θ γ)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) (h : IsPointwiseSolution G a f u₀ T u) :
    ∃ u' : ℝ → StrongDual ℝ V, MemLp u' 2 (volume.restrict (Ioc (0 : ℝ) T)) ∧
      (∀ v : V, ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), u' t v + a t (u t) v = f t v) ∧
      ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)),
        G.j (G.ι (u t)) = G.j u₀ + ∫ τ in (0 : ℝ)..t, u' τ := by
  -- `ha`, `hf` are not needed (kept for uniformity with `isWeakSolution_of_pointwise`)
  have _ := ha
  have _ := hf
  obtain ⟨hu, ⟨u', hu'L, hd, heq⟩, uc, hc, hae, h0⟩ := h
  refine ⟨u', hu'L, heq, ?_⟩
  set μ := volume.restrict (Ioc (0 : ℝ) T)
  have hμ' : μ = volume.restrict (Icc (0 : ℝ) T) := Measure.restrict_congr_set Ioc_ae_eq_Icc
  -- the primitive identity in `V'`
  obtain ⟨ℓ, hℓP⟩ := hd.exists_ae_eq_add_intervalIntegral_of_integrableOn hT
    (IntegrableOn.mono_set (hu'L.integrable one_le_two) Ioo_subset_Ioc_self)
  have hP : ∀ᵐ t ∂μ, G.j (G.ι (u t)) = ℓ + ∫ τ in (0 : ℝ)..t, u' τ := by
    have h' : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
        G.j (G.ι (u t)) = ℓ + ∫ τ in (0 : ℝ)..t, u' τ := hℓP
    rwa [restrict_Ioo_eq_restrict_Ioc] at h'
  -- the constant `ℓ = ιᵀu₀`: both `ιᵀuc` and `ℓ + ∫₀ᵗ u'` are continuous on `[0,T]`
  have hℓ : ℓ = G.j u₀ := by
    have hF : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, u' τ) (Icc 0 T) := by
      have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ))
        (b := T) (f := u')
        (by rw [uIcc_of_le hT.le, IntegrableOn, ← hμ']; exact hu'L.integrable one_le_two)
      rwa [uIcc_of_le hT.le] at hp
    have := Measure.eqOn_Icc_of_ae_eq volume hT.ne (f := fun t ↦ G.j (uc t))
      (g := fun t ↦ ℓ + ∫ τ in (0 : ℝ)..t, u' τ) (by
        rw [← hμ']
        filter_upwards [hae, hP] with t h1 h2
        simp only [h1, h2]) (G.j.continuous.comp_continuousOn hc) (continuousOn_const.add hF)
      (left_mem_Icc.2 hT.le)
    simpa [h0] using this.symm
  filter_upwards [hP] with t ht
  rw [ht, hℓ]

/-- **Energy bound** for parabolic problems (Gårding). -/
theorem IsPointwiseSolution.norm_sq_le (hT : 0 < T) (ha : ParabolicForm G a M θ γ)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) (h : IsPointwiseSolution G a f u₀ T u) :
    ∃ uc : ℝ → H, ContinuousOn uc (Icc 0 T) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), uc t = G.ι (u t)) ∧ uc 0 = u₀ ∧
      ∀ t ∈ Icc 0 T,
        ‖uc t‖ ^ 2 ≤ Real.exp (2 * |γ| * T) * (‖u₀‖ ^ 2 + θ⁻¹ * ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2) := by
  obtain ⟨hu, ⟨u', hu'L, hd, heq⟩, uc, hc, hae, h0⟩ := h
  refine ⟨uc, hc, hae, h0, ?_⟩
  obtain ⟨hgI, hE⟩ := energy_identity_aux hT hu hu'L hd hc hae
  rw [h0] at hE
  have hθ := ha.θ_pos
  -- `u'(u) = f(u) − a(u, u)` a.e.
  have hself := ae_apply_self_eq_zero hu.aestronglyMeasurable
    (L := fun t ↦ u' t + a t (u t) - f t) fun v ↦ by
      filter_upwards [heq v] with t ht
      simp [ht]
  have hfI : IntervalIntegrable (fun s ↦ θ⁻¹ * ‖f s‖ ^ 2) volume 0 T :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)).const_mul _
  intro t ht
  have hg := add_two_mul_integral_le_exp_mul_mul_add_integral hT.le (by positivity : 0 ≤ 2 * |γ|)
      (sq_nonneg ‖u₀‖) hgI hfI
    (fun _ _ ↦ by positivity) (by
      filter_upwards [hself, hae, ae_restrict_mem measurableSet_Ioc] with τ h1 h2 h3
      rw [← hE τ (Ioc_subset_Icc_self h3), h2]
      simp only [add_apply, sub_apply] at h1
      have hfu : f τ (u τ) ≤ ‖f τ‖ * ‖u τ‖ := (le_abs_self _).trans ((f τ).le_opNorm (u τ))
      have hga := ha.garding τ (u τ)
      have hy : 2 * ‖f τ‖ * ‖u τ‖ ≤ θ⁻¹ * ‖f τ‖ ^ 2 + θ * ‖u τ‖ ^ 2 := by
        have e : θ⁻¹ * ‖f τ‖ ^ 2 + θ * ‖u τ‖ ^ 2 - 2 * ‖f τ‖ * ‖u τ‖
            = θ⁻¹ * (‖f τ‖ - θ * ‖u τ‖) ^ 2 := by field_simp; ring
        nlinarith [mul_nonneg (inv_nonneg.2 hθ.le) (sq_nonneg (‖f τ‖ - θ * ‖u τ‖))]
      have hγ : γ * ‖G.ι (u τ)‖ ^ 2 ≤ |γ| * ‖G.ι (u τ)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self γ) (sq_nonneg _)
      nlinarith [sq_nonneg ‖u τ‖]) t ht
  rw [hE t ht]
  simpa [intervalIntegral.integral_const_mul] using hg

/-- **Energy bound without forcing** from a lower bound `a(t; v, v) ≥ −β‖ιv‖²` only. -/
theorem IsPointwiseSolution.norm_sq_le_of_lower (hT : 0 < T) (ha : ParabolicForm G a M θ γ)
    {β : ℝ} (hβ : ∀ t v, -(β * ‖G.ι v‖ ^ 2) ≤ a t v v) (h : IsPointwiseSolution G a 0 u₀ T u) :
    ∃ uc : ℝ → H, ContinuousOn uc (Icc 0 T) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), uc t = G.ι (u t)) ∧ uc 0 = u₀ ∧
      ∀ t ∈ Icc 0 T, ‖uc t‖ ^ 2 ≤ Real.exp (2 * |β| * T) * ‖u₀‖ ^ 2 := by
  -- only the lower bound `hβ` on `a` is used
  have _ := ha
  obtain ⟨hu, ⟨u', hu'L, hd, heq⟩, uc, hc, hae, h0⟩ := h
  refine ⟨uc, hc, hae, h0, ?_⟩
  obtain ⟨hgI, hE⟩ := energy_identity_aux hT hu hu'L hd hc hae
  rw [h0] at hE
  -- `u'(u) = −a(u, u)` a.e.
  have hself := ae_apply_self_eq_zero hu.aestronglyMeasurable
    (L := fun t ↦ u' t + a t (u t)) fun v ↦ by
      filter_upwards [heq v] with t ht
      simpa using ht
  intro t ht
  have hg := add_two_mul_integral_le_exp_mul_mul_add_integral hT.le (by positivity : 0 ≤ 2 * |β|)
      (sq_nonneg ‖u₀‖) hgI
    (intervalIntegrable_const (c := (0 : ℝ))) (fun _ _ ↦ le_rfl) (by
      filter_upwards [hself, hae, ae_restrict_mem measurableSet_Ioc] with τ h1 h2 h3
      rw [← hE τ (Ioc_subset_Icc_self h3), h2]
      simp only [add_apply] at h1
      have hb := hβ τ (u τ)
      have hβ' : β * ‖G.ι (u τ)‖ ^ 2 ≤ |β| * ‖G.ι (u τ)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self β) (sq_nonneg _)
      linarith) t ht
  rw [hE t ht]
  simpa using hg

end AbstractGalerkin
