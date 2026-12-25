import PDE.Methods.Galerkin.Parabolic.HilbertWeakTimeDerivative
import PDE.FunctionSpaces.SobolevSpace.WeakDerivativeIntervalPrimitive

/-!
# Hilbert-valued time trace theorem: `H¹(0,T;H) ⊂ C([0,T];H)`

For a real separable Hilbert space `H` and `f, f' ∈ L²(0,T;H)` with `f'` the weak time derivative
of `f` (`HilbertBochner.IsWeakTimeDerivHilbert`), `f` has a representative `g` which is
continuous on `[0,T]`, satisfies the **fundamental theorem of calculus** `g(t) = g(s) + ∫ₛᵗ f'`
for all `s, t ∈ [0,T]`, and the **trace estimate**

  `‖g(t)‖² ≤ (2/T + 2T) (‖f‖²_{L²(0,T;H)} + ‖f'‖²_{L²(0,T;H)})`  for every `t ∈ [0,T]`

(Evans §5.9.2, Theorem 2, Hilbert-valued form). Proof: for every `v ∈ H` the scalar coefficient
`t ↦ ⟪f(t), v⟫` has the weak derivative `⟪f'(t), v⟫`, hence equals `αᵥ + ∫₀ᵗ ⟪f', v⟫` a.e.
(`SobolevOneDim.ae_eq_const_add_integral_of_weak_deriv`); the constants are `αᵥ = ⟪c, v⟫` for
`c = T⁻¹ ∫₀ᵀ (f − F)`, `F(t) = ∫₀ᵗ f'`; a countable dense set of test vectors removes the
dependence of the null set on `v`, so `f = c + F` a.e. The bound follows from
`‖g(t)‖ ≤ ‖g(s)‖ + ∫₀ᵀ ‖f'‖`, Cauchy–Schwarz and averaging over `s ∈ [0,T]`.

## Main declarations

* `HilbertBochner.norm_sq_eq_integral`, `HilbertBochner.sq_integral_norm_le` — `L²(0,T;H)` norm
  identities (`‖f‖² = ∫₀ᵀ ‖f(t)‖²`, `(∫₀ᵀ ‖f‖)² ≤ T ‖f‖²`);
* `HilbertBochner.exists_continuous_rep` — the time trace theorem.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal Interval

namespace HilbertBochner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ}

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- `L²(0,T;H) ⊂ L¹(0,T;H)`. -/
lemma integrableOn_Icc (f : Lp H 2 (volume.restrict (Icc (0:ℝ) T))) :
    IntegrableOn f (Icc (0:ℝ) T) :=
  (Lp.memLp f).integrable one_le_two

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Elements of `L²(0,T;H)` are interval integrable between points of `[0,T]`. -/
lemma intervalIntegrable_of_mem_Icc (f : Lp H 2 (volume.restrict (Icc (0:ℝ) T))) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T) : IntervalIntegrable f volume s t :=
  ((integrableOn_Icc f).mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable

omit [CompleteSpace H] in
/-- `‖f‖²_{L²(0,T;H)} = ∫₀ᵀ ‖f(t)‖² dt`. -/
lemma norm_sq_eq_integral (f : Lp H 2 (volume.restrict (Icc (0:ℝ) T))) :
    ‖f‖ ^ 2 = ∫ t in Icc (0:ℝ) T, ‖f t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun t => real_inner_self_eq_norm_sq _)

omit [CompleteSpace H] in
/-- `t ↦ ‖f(t)‖²` is integrable on `[0,T]`. -/
lemma integrable_norm_sq (f : Lp H 2 (volume.restrict (Icc (0:ℝ) T))) :
    Integrable (fun t => ‖f t‖ ^ 2) (volume.restrict (Icc (0:ℝ) T)) :=
  (L2.integrable_inner f f).congr (Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _)

omit [CompleteSpace H] in
/-- **Cauchy–Schwarz on `[0,T]`**: `(∫₀ᵀ ‖f(t)‖ dt)² ≤ T ‖f‖²_{L²(0,T;H)}`. -/
lemma sq_integral_norm_le (hT : 0 < T) (f : Lp H 2 (volume.restrict (Icc (0:ℝ) T))) :
    (∫ t in Icc (0:ℝ) T, ‖f t‖) ^ 2 ≤ T * ‖f‖ ^ 2 := by
  have hmem : MemLp (fun t => ‖f t‖) (ENNReal.ofReal 2) (volume.restrict (Icc (0:ℝ) T)) := by
    rw [ENNReal.ofReal_ofNat]; exact (Lp.memLp f).norm
  have hone : MemLp (fun _ : ℝ => (1:ℝ)) (ENNReal.ofReal 2) (volume.restrict (Icc (0:ℝ) T)) :=
    memLp_const 1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun t => norm_nonneg (f t)) (Eventually.of_forall fun _ => zero_le_one)
    hmem hone
  simp only [mul_one, Real.one_rpow] at h
  rw [setIntegral_const, Real.volume_real_Icc_of_le hT.le, sub_zero, smul_eq_mul, mul_one] at h
  have h2 : ∫ t in Icc (0:ℝ) T, ‖f t‖ ^ (2:ℝ) = ‖f‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp)
  rw [h2] at h
  have hnn : 0 ≤ ∫ t in Icc (0:ℝ) T, ‖f t‖ := integral_nonneg fun t => norm_nonneg _
  have hT2 : (‖f‖ ^ 2) ^ (1 / 2:ℝ) * T ^ (1 / 2:ℝ) = ‖f‖ * Real.sqrt T := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rw [hT2] at h
  calc (∫ t in Icc (0:ℝ) T, ‖f t‖) ^ 2 ≤ (‖f‖ * Real.sqrt T) ^ 2 := pow_le_pow_left₀ hnn h 2
    _ = T * ‖f‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hT.le]; ring

/-- **Hilbert-valued time trace theorem** (`H¹(0,T;H) ⊂ C([0,T];H)`, Evans §5.9.2 Thm 2): if
`f' ∈ L²(0,T;H)` is the weak time derivative of `f ∈ L²(0,T;H)`, `H` separable, then `f` has a
representative `g` continuous on `[0,T]` with `g(t) = g(s) + ∫ₛᵗ f'` for all `s, t ∈ [0,T]` and
`‖g(t)‖² ≤ (2/T + 2T)(‖f‖² + ‖f'‖²)` for all `t ∈ [0,T]`. -/
theorem exists_continuous_rep [TopologicalSpace.SeparableSpace H] (hT : 0 < T)
    {f f' : Lp H 2 (volume.restrict (Icc (0:ℝ) T))} (hf : IsWeakTimeDerivHilbert T f f') :
    ∃ g : ℝ → H, ContinuousOn g (Icc (0:ℝ) T) ∧
      (∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)), g t = f t) ∧
      (∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T, g t = g s + ∫ τ in s..t, f' τ) ∧
      ∀ t ∈ Icc (0:ℝ) T, ‖g t‖ ^ 2 ≤ (2 / T + 2 * T) * (‖f‖ ^ 2 + ‖f'‖ ^ 2) := by
  classical
  have h0T : (0:ℝ) ∈ Icc (0:ℝ) T := left_mem_Icc.mpr hT.le
  have hf'int : IntegrableOn f' (Icc (0:ℝ) T) := integrableOn_Icc f'
  have hfint : IntegrableOn f (Icc (0:ℝ) T) := integrableOn_Icc f
  -- the primitive `F(t) = ∫₀ᵗ f'`
  obtain ⟨F, hF⟩ : ∃ F : ℝ → H, ∀ t, F t = ∫ τ in (0:ℝ)..t, f' τ := ⟨_, fun _ => rfl⟩
  have hFcont : ContinuousOn F (Icc (0:ℝ) T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0:ℝ))
      (b := T) (f := f') (by rwa [uIcc_of_le hT.le])
    rw [uIcc_of_le hT.le] at h
    exact h.congr fun t _ => hF t
  have hFint : IntegrableOn F (Icc (0:ℝ) T) := hFcont.integrableOn_compact isCompact_Icc
  -- `F(t) − F(s) = ∫ₛᵗ f'`
  have hFsub : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T, F t = F s + ∫ τ in s..t, f' τ := by
    intro s hs t ht
    rw [hF t, hF s, ← intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_of_mem_Icc f' h0T ht) (intervalIntegrable_of_mem_Icc f' h0T hs)]
    abel
  -- scalar coefficients of the primitive
  have hFinner : ∀ (v : H) (t : ℝ), t ∈ Icc (0:ℝ) T →
      ⟪F t, v⟫_ℝ = ∫ τ in (0:ℝ)..t, ⟪f' τ, v⟫_ℝ := by
    intro v t ht
    have h := (innerSL ℝ v).intervalIntegral_comp_comm (intervalIntegrable_of_mem_Icc f' h0T ht)
    simp only [innerSL_apply_apply] at h
    calc ⟪F t, v⟫_ℝ = ⟪v, F t⟫_ℝ := real_inner_comm _ _
      _ = ∫ τ in (0:ℝ)..t, ⟪v, f' τ⟫_ℝ := by rw [hF t, h]
      _ = ∫ τ in (0:ℝ)..t, ⟪f' τ, v⟫_ℝ :=
          intervalIntegral.integral_congr fun τ _ => real_inner_comm _ _
  -- for every `v`: `⟪f(t), v⟫ = αᵥ + ⟪F(t), v⟫` a.e.
  have hcoef : ∀ v : H, ∃ α : ℝ, ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)),
      ⟪f t, v⟫_ℝ = α + ⟪F t, v⟫_ℝ := by
    intro v
    obtain ⟨α, hα⟩ := SobolevOneDim.ae_eq_const_add_integral_of_weak_deriv hT
      (c := fun t => ⟪f t, v⟫_ℝ) (g := fun t => ⟪f' t, v⟫_ℝ) (integrable_inner_const f v)
      (integrable_inner_const f' v)
      (fun φ hφ hφc hφs => hf v φ ⟨hφ.of_le (by exact_mod_cast le_top), hφc, hφs⟩)
    refine ⟨α, ?_⟩
    filter_upwards [hα, ae_restrict_mem measurableSet_Icc] with t ht htI
    rw [ht, hFinner v t htI]
  choose α hα using hcoef
  -- the constant `c`
  obtain ⟨c, hc⟩ : ∃ c : H, c = (1 / T) • ∫ t in Icc (0:ℝ) T, (f t - F t) := ⟨_, rfl⟩
  have hcv : ∀ v : H, ⟪c, v⟫_ℝ = α v := by
    intro v
    have h1 : ⟪∫ t in Icc (0:ℝ) T, (f t - F t), v⟫_ℝ
        = ∫ t in Icc (0:ℝ) T, ⟪v, f t - F t⟫_ℝ := by
      have h := integral_inner (𝕜 := ℝ) (hfint.sub hFint) v
      simp only [Pi.sub_apply] at h
      rw [h]
      exact real_inner_comm _ _
    have h2 : ∫ t in Icc (0:ℝ) T, ⟪v, f t - F t⟫_ℝ = ∫ t in Icc (0:ℝ) T, α v := by
      refine integral_congr_ae ?_
      filter_upwards [hα v] with t ht
      rw [inner_sub_right, real_inner_comm (f t), real_inner_comm (F t), ht]
      ring
    rw [hc, real_inner_smul_left, h1, h2, setIntegral_const, Real.volume_real_Icc_of_le hT.le,
      sub_zero, smul_eq_mul]
    field_simp
  -- `f = c + F` a.e. (countable dense set of test vectors)
  have hae : ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)), c + F t = f t := by
    obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense H
    haveI : Countable s := hs_count.to_subtype
    have hall : ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)), ∀ v : s,
        ⟪f t, v⟫_ℝ = α v + ⟪F t, v⟫_ℝ := ae_all_iff.mpr fun v => hα v
    filter_upwards [hall] with t ht
    have hdiff : ∀ v : H, ⟪f t - (c + F t), v⟫_ℝ = 0 := by
      have hcont : Continuous fun v : H => ⟪f t - (c + F t), v⟫_ℝ :=
        continuous_const.inner continuous_id
      have hzero : s ⊆ {v : H | ⟪f t - (c + F t), v⟫_ℝ = 0} := fun v hv => by
        show ⟪f t - (c + F t), v⟫_ℝ = 0
        rw [inner_sub_left, inner_add_left, ht ⟨v, hv⟩, hcv v]
        ring
      have hsub : closure s ⊆ {v : H | ⟪f t - (c + F t), v⟫_ℝ = 0} :=
        closure_minimal hzero (isClosed_eq hcont continuous_const)
      intro v
      exact hsub (by rw [hs_dense.closure_eq]; trivial)
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp (hdiff _))).symm
  -- the representative and its properties
  have hgsub : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
      c + F t = (c + F s) + ∫ τ in s..t, f' τ := by
    intro s hs t ht
    rw [hFsub s hs t ht, add_assoc]
  refine ⟨fun t => c + F t, continuousOn_const.add hFcont, hae, hgsub, ?_⟩
  intro t ht
  -- pointwise bound through every base point `s`
  have hbound : ∀ s ∈ Icc (0:ℝ) T,
      ‖c + F t‖ ^ 2 ≤ 2 * ‖c + F s‖ ^ 2 + 2 * T * ‖f'‖ ^ 2 := by
    intro s hs
    have h1 : ‖∫ τ in s..t, f' τ‖ ≤ ∫ τ in Icc (0:ℝ) T, ‖f' τ‖ := by
      calc ‖∫ τ in s..t, f' τ‖ ≤ ∫ τ in Ι s t, ‖f' τ‖ :=
            intervalIntegral.norm_integral_le_integral_norm_uIoc
        _ ≤ ∫ τ in Icc (0:ℝ) T, ‖f' τ‖ :=
            setIntegral_mono_set hf'int.norm (Eventually.of_forall fun _ => norm_nonneg _)
              (Eventually.of_forall fun x hx => (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) hx)
    have h2 : (∫ τ in Icc (0:ℝ) T, ‖f' τ‖) ^ 2 ≤ T * ‖f'‖ ^ 2 := sq_integral_norm_le hT f'
    have h3 : ‖c + F t‖ ≤ ‖c + F s‖ + ∫ τ in Icc (0:ℝ) T, ‖f' τ‖ := by
      rw [hgsub s hs t ht]
      exact (norm_add_le _ _).trans (by gcongr)
    calc ‖c + F t‖ ^ 2 ≤ (‖c + F s‖ + ∫ τ in Icc (0:ℝ) T, ‖f' τ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ ≤ 2 * ‖c + F s‖ ^ 2 + 2 * (∫ τ in Icc (0:ℝ) T, ‖f' τ‖) ^ 2 := by
          nlinarith [sq_nonneg (‖c + F s‖ - ∫ τ in Icc (0:ℝ) T, ‖f' τ‖)]
      _ ≤ 2 * ‖c + F s‖ ^ 2 + 2 * T * ‖f'‖ ^ 2 := by linarith
  -- integrate the bound over `s ∈ [0,T]`
  have hgsq : Integrable (fun s => ‖c + F s‖ ^ 2) (volume.restrict (Icc (0:ℝ) T)) :=
    (integrable_norm_sq f).congr (hae.mono fun s hs => by simp only [hs])
  have hgint : ∫ s in Icc (0:ℝ) T, ‖c + F s‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    exact integral_congr_ae (hae.mono fun s hs => by simp only [hs])
  have hint : ∫ s in Icc (0:ℝ) T, ‖c + F t‖ ^ 2
      ≤ ∫ s in Icc (0:ℝ) T, (2 * ‖c + F s‖ ^ 2 + 2 * T * ‖f'‖ ^ 2) :=
    setIntegral_mono_on (integrable_const _) ((hgsq.const_mul 2).add (integrable_const _))
      measurableSet_Icc hbound
  rw [integral_add (hgsq.const_mul 2) (integrable_const _), integral_const_mul, hgint,
    setIntegral_const, setIntegral_const, Real.volume_real_Icc_of_le hT.le, sub_zero, smul_eq_mul,
    smul_eq_mul] at hint
  -- `T ‖g(t)‖² ≤ 2‖f‖² + 2T²‖f'‖²`
  have hdiv : ‖c + F t‖ ^ 2 ≤ (2 / T) * ‖f‖ ^ 2 + 2 * T * ‖f'‖ ^ 2 := by
    have h := div_le_div_of_nonneg_right hint hT.le
    rw [mul_div_cancel_left₀ _ hT.ne'] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  have hpos : 0 ≤ 2 * T * ‖f‖ ^ 2 + (2 / T) * ‖f'‖ ^ 2 := by positivity
  nlinarith [hdiv, hpos]

end HilbertBochner
