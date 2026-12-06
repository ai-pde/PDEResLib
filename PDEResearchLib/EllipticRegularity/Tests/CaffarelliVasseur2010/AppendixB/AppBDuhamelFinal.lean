import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBDuhamelIdentity

/-!
# Appendix B, Duhamel formula: the formula tested against `ψ`

* `abs_Qfun_le`, `continuous_Qfun`, `measurable_Qfun` — `|Q(s, x)| ≤ L_G M' (t − s)^{α−1}`
  (`G(s)` is `α`-Hölder and `∫ |∇P_τ| |z|^α = τ^{α−1} M'`), continuity in `x`, joint measurability;
* `continuous_freeTerm`, `continuous_duhamelTerm` — both terms of the formula are continuous in `x`;
* `Hfun_start` — `H(t₁) = ∫ ψ · freeTerm`;
* `pairing_identity` — `∫ g(t) ψ = ∫ ψ · freeTerm − ∫ ψ · duhamelTerm`, by the fundamental
  theorem of calculus for right derivatives on `[t₁, t']`, `t' → t⁻`, and Fubini in `(s, x)`.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

open PDEResLib.Laplace (continuous_halfSpacePoissonKernel halfSpacePoissonKernel
  halfSpacePoissonKernel_neg halfSpacePoissonKernel_nonneg integrable_halfSpacePoissonKernel
  measurable_halfSpacePoissonKernel_uncurry)
noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

local notation "PK" => halfSpacePoissonKernel E

section Final

variable {g : ℝ × EuclideanSpace ℝ (Fin N) → ℝ}
  {w : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {t₁ α C t a : ℝ} {c : EuclideanSpace ℝ (Fin N)}

/-- `G = (g − a)(w − c)` is continuous. -/
theorem continuous_Gfun (hgc : Continuous g) (hwc : Continuous w) (a : ℝ) (c : E) :
    Continuous (Gfun g w a c) := by
  unfold Gfun; exact (hgc.sub continuous_const).smul (hwc.sub continuous_const)

/-- `G(s, ·)` is `α`-Hölder with constant `L_G = C(C + |c|) + (C + |a|)C`. -/
theorem norm_Gfun_sub_le (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C)
    (hw : BddHolderOn w (Ici t₁ ×ˢ univ) α C) (hα : 0 < α) (a : ℝ) (c : E) {s : ℝ}
    (hs : t₁ ≤ s) (y y' : E) :
    ‖Gfun g w a c (s, y) - Gfun g w a c (s, y')‖ ≤
      (C * (C + ‖c‖) + (C + |a|) * C) * ‖y - y'‖ ^ α := by
  have hsp : ∀ {F : Type _} [NormedAddCommGroup F] {h : ℝ × E → F},
      BddHolderOn h (Ici t₁ ×ˢ univ) α C → ‖h (s, y) - h (s, y')‖ ≤ C * ‖y - y'‖ ^ α := by
    intro F _ h hh
    have := holder_le hh hs hs y y'
    rwa [sub_self, abs_zero, Real.zero_rpow hα.ne', zero_add] at this
  have hC : 0 ≤ C := (norm_nonneg _).trans (holder_bound hg hs y)
  have h1 : ‖w (s, y) - c‖ ≤ C + ‖c‖ :=
    (norm_sub_le _ _).trans (add_le_add (holder_bound hw hs y) le_rfl)
  have h2 : |g (s, y') - a| ≤ C + |a| := (abs_sub _ _).trans (add_le_add
    (by rw [← Real.norm_eq_abs]; exact holder_bound hg hs y') le_rfl)
  have key : Gfun g w a c (s, y) - Gfun g w a c (s, y') =
      (g (s, y) - g (s, y')) • (w (s, y) - c) + (g (s, y') - a) • (w (s, y) - w (s, y')) := by
    simp only [Gfun, sub_smul, smul_sub]; abel
  rw [key]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have e1 := mul_le_mul (show |g (s, y) - g (s, y')| ≤ C * ‖y - y'‖ ^ α by
    rw [← Real.norm_eq_abs]; exact hsp hg) h1 (norm_nonneg _) (by positivity)
  have e2 := mul_le_mul h2 (hsp hw) (norm_nonneg _) (by positivity)
  nlinarith [e1, e2]

/-- `Q(s, x) = ∫ ⟨∇P_τ(u), G(s, x − τc − u) − G(s, x − τc)⟩ du`. -/
theorem Qfun_eq_shift (G : ℝ × E → E) (t : ℝ) (c : E) (s : ℝ) (x : E) :
    Qfun G t c s x = ∫ v, ⟪gradP (t - s) v, G (s, x - (t - s) • c - v) - G (s, x - (t - s) • c)⟫ := by
  rw [Qfun, ← integral_sub_left_eq_self (fun v => ⟪gradP (t - s) v,
    G (s, x - (t - s) • c - v) - G (s, x - (t - s) • c)⟫) volume (x - (t - s) • c)]
  simp only [sub_sub_cancel]

/-- `M' = ∫ |∇P_1| |z|^α`. -/
def momGrad (N : ℕ) (α : ℝ) : ℝ := ∫ z : EuclideanSpace ℝ (Fin N), ‖gradP 1 z‖ * ‖z‖ ^ α

/-- **Bound on the Duhamel integrand**: `|Q(s, x)| ≤ L_G M' (t − s)^{α−1}`. -/
theorem abs_Qfun_le (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C)
    (hw : BddHolderOn w (Ici t₁ ×ˢ univ) α C) (hα : 0 < α) (hα1 : α < 1) (a : ℝ) (c : E)
    {s : ℝ} (hs : t₁ ≤ s) (hst : s < t) (x : E) :
    |Qfun (Gfun g w a c) t c s x| ≤
      (C * (C + ‖c‖) + (C + |a|) * C) * momGrad N α * (t - s) ^ (α - 1) := by
  have hτ : 0 < t - s := sub_pos.2 hst
  obtain ⟨hi, hI⟩ := integral_norm_gradP_mul_rpow (N := N) hα.le hα1 hτ
  set LG := C * (C + ‖c‖) + (C + |a|) * C
  rw [Qfun_eq_shift, ← Real.norm_eq_abs]
  calc _ ≤ ∫ v, LG * (‖gradP (t - s) v‖ * ‖v‖ ^ α) :=
        norm_integral_le_of_norm_le (hi.const_mul LG) (ae_of_all _ fun v => by
          rw [Real.norm_eq_abs]
          refine (abs_real_inner_le_norm _ _).trans ?_
          have := norm_Gfun_sub_le hg hw hα a c hs (x - (t - s) • c - v) (x - (t - s) • c)
          rw [sub_sub_cancel_left, norm_neg] at this
          calc ‖gradP (t - s) v‖ * ‖Gfun g w a c (s, x - (t - s) • c - v) -
                Gfun g w a c (s, x - (t - s) • c)‖
              ≤ ‖gradP (t - s) v‖ * (LG * ‖v‖ ^ α) :=
                mul_le_mul_of_nonneg_left this (norm_nonneg _)
            _ = _ := by ring)
    _ = _ := by rw [integral_const_mul, hI, momGrad]; ring

/-- `x ↦ Q(s, x)` is continuous for `t₁ ≤ s < t`. -/
theorem continuous_Qfun (hgc : Continuous g) (hwc : Continuous w)
    (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C) (hw : BddHolderOn w (Ici t₁ ×ˢ univ) α C)
    (hα : 0 < α) (hα1 : α < 1) (a : ℝ) (c : E) {s : ℝ} (hs : t₁ ≤ s) (hst : s < t) :
    Continuous (Qfun (Gfun g w a c) t c s) := by
  have hτ : 0 < t - s := sub_pos.2 hst
  obtain ⟨hi, -⟩ := integral_norm_gradP_mul_rpow (N := N) hα.le hα1 hτ
  have hG := continuous_Gfun hgc hwc a c
  set LG := C * (C + ‖c‖) + (C + |a|) * C
  rw [show Qfun (Gfun g w a c) t c s = fun x => ∫ v, ⟪gradP (t - s) v,
    Gfun g w a c (s, x - (t - s) • c - v) - Gfun g w a c (s, x - (t - s) • c)⟫ from
    funext (Qfun_eq_shift _ t c s)]
  refine continuous_of_dominated (bound := fun v => LG * (‖gradP (t - s) v‖ * ‖v‖ ^ α))
    (fun x => ?_) (fun x => ae_of_all _ fun v => ?_) (hi.const_mul LG)
    (ae_of_all _ fun v => by fun_prop)
  · have hm : Measurable fun v : E => ⟪gradP (t - s) v,
        Gfun g w a c (s, x - (t - s) • c - v) - Gfun g w a c (s, x - (t - s) • c)⟫ := by
      have := hG.measurable; unfold gradP; fun_prop
    exact hm.aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := norm_Gfun_sub_le hg hw hα a c hs (x - (t - s) • c - v) (x - (t - s) • c)
    rw [sub_sub_cancel_left, norm_neg] at this
    calc _ ≤ ‖gradP (t - s) v‖ * (LG * ‖v‖ ^ α) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := by ring

/-- `(s, x) ↦ Q(s, x)` is measurable. -/
theorem measurable_Qfun (hgc : Continuous g) (hwc : Continuous w) (a : ℝ) (c : E) :
    Measurable (fun q : ℝ × E => Qfun (Gfun g w a c) t c q.1 q.2) := by
  have hG := (continuous_Gfun hgc hwc a c).measurable
  have hF : Measurable fun p : (ℝ × E) × E => ⟪gradP (t - p.1.1) (p.1.2 - (t - p.1.1) • c - p.2),
      Gfun g w a c (p.1.1, p.2) - Gfun g w a c (p.1.1, p.1.2 - (t - p.1.1) • c)⟫ := by
    unfold gradP; fun_prop
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- `(t − s)^{α−1}` is integrable on `(t₁, t)` for `α > 0`. -/
theorem integrableOn_rpow_sub (ht : t₁ < t) (hα : 0 < α) :
    IntegrableOn (fun s => (t - s) ^ (α - 1)) (Ioo t₁ t) := by
  have h1 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - t₁) (r := α - 1)
    (by linarith)
  have h2 : IntervalIntegrable (fun s => (t - s) ^ (α - 1)) volume t₁ t := by
    simpa using (h1.comp_sub_left t).symm
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).1 h2).mono_set Ioo_subset_Ioc_self

/-- `freeTerm(t, ·)` is continuous. -/
theorem continuous_freeTerm (hgc : Continuous g) (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C)
    (ht : t₁ < t) (c : E) :
    Continuous fun x => freeTerm (fun x => g (t₁, x)) t₁ c (t, x) := by
  have hτ : 0 < t - t₁ := sub_pos.2 ht
  have hrw : ∀ x, freeTerm (fun x => g (t₁, x)) t₁ c (t, x) =
      ∫ v, PK (t - t₁) v * g (t₁, x - (t - t₁) • c - v) := by
    intro x
    rw [freeTerm, ← integral_sub_left_eq_self (fun v => PK (t - t₁) v *
      g (t₁, x - (t - t₁) • c - v)) volume (x - (t - t₁) • c)]
    simp only [sub_sub_cancel]
  simp_rw [hrw]
  refine continuous_of_dominated (bound := fun v => PK (t - t₁) v * C) (fun x => ?_)
    (fun x => ae_of_all _ fun v => ?_)
    ((integrable_halfSpacePoissonKernel hτ).mul_const C) (ae_of_all _ fun v => by fun_prop)
  · exact ((measurable_halfSpacePoissonKernel_uncurry.comp (measurable_const.prodMk
      measurable_id)).mul
      (hgc.comp (continuous_const.prodMk (continuous_const.sub continuous_id))).measurable
      ).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (halfSpacePoissonKernel_nonneg hτ.le _)]
    exact mul_le_mul_of_nonneg_left (holder_bound hg le_rfl _)
      (halfSpacePoissonKernel_nonneg hτ.le _)

/-- `duhamelTerm(t, ·)` is continuous. -/
theorem continuous_duhamelTerm (hgc : Continuous g) (hwc : Continuous w)
    (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C) (hw : BddHolderOn w (Ici t₁ ×ˢ univ) α C)
    (hα : 0 < α) (hα1 : α < 1) (ht : t₁ < t) (a : ℝ) (c : E) :
    Continuous fun x => duhamelTerm (Gfun g w a c) t₁ c (t, x) := by
  set K := (C * (C + ‖c‖) + (C + |a|) * C) * momGrad N α
  have hQm := measurable_Qfun (t := t) hgc hwc a c
  show Continuous fun x => ∫ s in Ioo t₁ t, Qfun (Gfun g w a c) t c s x
  refine continuous_of_dominated (bound := fun s => K * (t - s) ^ (α - 1)) (fun x => ?_)
    (fun x => ?_) ((integrableOn_rpow_sub ht hα).const_mul K) ?_
  · exact (hQm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
      rw [Real.norm_eq_abs]; exact abs_Qfun_le hg hw hα hα1 a c hs.1.le hs.2 x
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
      continuous_Qfun hgc hwc hg hw hα hα1 a c hs.1.le hs.2

/-- **Start of the evolution**: `H(t₁) = ∫ ψ(x) freeTerm(t, x) dx`. -/
theorem Hfun_start (hgc : Continuous g) (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (ht : t₁ < t) (c : E) :
    Hfun g ψ t c t₁ = ∫ x, ψ x * freeTerm (fun x => g (t₁, x)) t₁ c (t, x) := by
  set τ := t - t₁
  have hτ : 0 < τ := sub_pos.2 ht
  have hψi := testFn_integrable hψ hψc
  have hc := hψ.continuous
  have hP := continuous_halfSpacePoissonKernel («E» := E) hτ
  set F : E × E → ℝ := fun p => PK τ (p.1 + τ • c) * (g (t₁, p.2 + p.1) * ψ p.2)
  have hF : Integrable F (volume.prod volume) := by
    refine ((integrable_poissonKernel_add hτ (τ • c)).mul_prod (hψi.abs.const_mul C)).mono'
      ?_ (ae_of_all _ fun p => ?_)
    · exact (by fun_prop : Continuous F).aestronglyMeasurable
    · simp only [F, norm_mul, Real.norm_eq_abs, abs_of_nonneg
        (halfSpacePoissonKernel_nonneg hτ.le _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by rw [← Real.norm_eq_abs]; exact holder_bound hg le_rfl _) (abs_nonneg _))
        (halfSpacePoissonKernel_nonneg hτ.le _)
  have e1 : Hfun g ψ t c t₁ = ∫ z, ∫ y, F (z, y) := by
    simp only [Hfun, mPair_eq, ← integral_const_mul, F, kap, τ]
  rw [e1, integral_integral_swap (f := fun z y => F (z, y)) hF]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [F]
  rw [show (fun z => PK τ (z + τ • c) * (g (t₁, y + z) * ψ y)) =
    fun z => ψ y * (PK τ (z + τ • c) * g (t₁, y + z)) from funext fun z => by ring,
    integral_const_mul, freeTerm]
  congr 1
  rw [← integral_sub_right_eq_self (fun z => PK τ (z + τ • c) * g (t₁, y + z)) y]
  congr 1; funext x₁
  simp only [add_sub_cancel]
  rw [← halfSpacePoissonKernel_neg]
  congr 2; abel

/-- **The formula tested against `ψ`**: `∫ g(t) ψ = ∫ ψ · freeTerm − ∫ ψ · duhamelTerm`. -/
theorem pairing_identity {θ : ℝ → E → ℝ} {u : ℝ → E → E} (hN : 1 ≤ N)
    (hsol : ∀ T : ℝ, 0 < T → IsWeakSolution θ u (θ 0) T) (ht₁ : 0 < t₁) (hgc : Continuous g)
    (hwc : Continuous w) (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C)
    (hw : BddHolderOn w (Ici t₁ ×ˢ univ) α C) (hα : 0 < α) (hα1 : α < 1)
    (hθg : ∀ t, t₁ ≤ t → θ t =ᵐ[volume] fun x => g (t, x))
    (huw : ∀ t, t₁ ≤ t → u t =ᵐ[volume] fun x => w (t, x))
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (a : ℝ) (c : E) (ht : t₁ < t) :
    ∫ y, g (t, y) * ψ y = (∫ x, ψ x * freeTerm (fun x => g (t₁, x)) t₁ c (t, x)) -
      ∫ x, ψ x * duhamelTerm (Gfun g w a c) t₁ c (t, x) := by
  have hψi := testFn_integrable hψ hψc
  have hc := hψ.continuous
  set Q := Qfun (Gfun g w a c) t c
  set K := (C * (C + ‖c‖) + (C + |a|) * C) * momGrad N α
  set Dfin : ℝ → ℝ := fun s => -∫ x, ψ x * Q s x
  have hQm := measurable_Qfun (t := t) hgc hwc a c
  have hPm : Measurable fun q : ℝ × E => ψ q.2 * Q q.1 q.2 :=
    (hc.measurable.comp measurable_snd).mul hQm
  have hDm : Measurable Dfin :=
    (hPm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg
  have hrp := integrableOn_rpow_sub ht hα
  have hDb : ∀ s ∈ Ioo t₁ t, ‖Dfin s‖ ≤ (∫ x, |ψ x|) * K * (t - s) ^ (α - 1) := by
    intro s hs
    rw [norm_neg, ← integral_mul_const, ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((hψi.abs.mul_const _).mul_const _)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_Qfun_le hg hw hα hα1 a c hs.1.le hs.2 x) (abs_nonneg _)
  have hDi : IntegrableOn Dfin (Ioo t₁ t) :=
    Integrable.mono' (hrp.const_mul _) hDm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo hDb)
  -- the fundamental theorem of calculus on `[t₁, t']`
  have hFTC : ∀ t' ∈ Ioo t₁ t, Hfun g ψ t c t' - Hfun g ψ t c t₁ = ∫ s in t₁..t', Dfin s := by
    intro t' ht'
    refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht'.1.le ?_ ?_ ?_).symm
    · exact fun σ hσ => (continuousWithinAt_Hfun hgc hg hα hψi hσ.1
        (hσ.2.trans_lt ht'.2)).mono Icc_subset_Ici_self
    · intro σ hσ
      have h := hasDerivWithinAt_Hfun (c := c) hN hsol ht₁ hgc hwc hg hw hα hθg huw hψ hψc
        hσ.1.le (hσ.2.trans ht'.2)
      rwa [Dfun_eq_neg_integral_Qfun hN hsol ht₁ hgc hwc hg hw hθg huw hψ hψc a hσ.1
        (hσ.2.trans ht'.2)] at h
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht'.1.le).2
        (hDi.mono_set (Ioc_subset_Ioo_right ht'.2))
  -- the limit `t' → t⁻`
  have hI1 : Tendsto (fun t' => Hfun g ψ t c t' - Hfun g ψ t c t₁) (𝓝[<] t)
      (𝓝 ((∫ y, g (t, y) * ψ y) - Hfun g ψ t c t₁)) :=
    (tendsto_Hfun hgc hg hα hα1 hψi ht).sub_const _
  have hIcc : IntegrableOn Dfin (uIcc t₁ t) := by
    rw [uIcc_of_le ht.le, integrableOn_Icc_iff_integrableOn_Ioo]; exact hDi
  have hI2 : Tendsto (fun t' => ∫ s in t₁..t', Dfin s) (𝓝[<] t) (𝓝 (∫ s in t₁..t, Dfin s)) := by
    have h := intervalIntegral.continuousOn_primitive_interval hIcc t (by
      rw [uIcc_of_le ht.le]; exact ⟨ht.le, le_rfl⟩)
    rw [uIcc_of_le ht.le] at h
    exact h.tendsto.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT ht)
      Ioo_subset_Icc_self))
  have hlim : (∫ y, g (t, y) * ψ y) - Hfun g ψ t c t₁ = ∫ s in t₁..t, Dfin s :=
    tendsto_nhds_unique hI1 (hI2.congr' (eventually_of_mem (Ioo_mem_nhdsLT ht)
      (fun t' ht' => (hFTC t' ht').symm)))
  -- Fubini in `(s, x)`
  have hFub : ∫ s in t₁..t, Dfin s = -∫ x, ψ x * duhamelTerm (Gfun g w a c) t₁ c (t, x) := by
    rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    simp only [Dfin, integral_neg]
    congr 1
    have hint : Integrable (Function.uncurry fun s x => ψ x * Q s x)
        ((volume.restrict (Ioo t₁ t)).prod volume) := by
      refine ((hrp.const_mul K).mul_prod hψi.abs).mono' hPm.aestronglyMeasurable ?_
      have hae : ∀ᵐ p ∂((volume.restrict (Ioo t₁ t)).prod (volume : Measure E)),
          p.1 ∈ Ioo t₁ t :=
        Measure.quasiMeasurePreserving_fst.ae (p := fun s => s ∈ Ioo t₁ t)
          (ae_restrict_mem measurableSet_Ioo)
      refine hae.mono fun p hp => ?_
      · simp only [Function.uncurry, norm_mul, Real.norm_eq_abs]
        rw [mul_comm |ψ p.2|]
        exact mul_le_mul_of_nonneg_right ((abs_Qfun_le hg hw hα hα1 a c hp.1.le hp.2 p.2).trans_eq
          (by ring)) (abs_nonneg _)
    rw [integral_integral_swap hint]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [integral_const_mul]
    rfl
  rw [Hfun_start hgc hg hψ hψc ht c] at hlim
  linarith

end Final

end CaffarelliVasseur2010
