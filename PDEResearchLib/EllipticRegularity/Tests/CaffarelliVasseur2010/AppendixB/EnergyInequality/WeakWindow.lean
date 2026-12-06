import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBRiesz
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.EnergyInequality.Mollifier

/-!
# Appendix B, energy bound: the weak formulation on a time window

`AppBDuhamelWeak` assumes representatives `g`, `w` of `θ`, `u` on the whole half-line `[t₁, ∞)`.
Here the representatives are only assumed to represent `θ`, `u` on a window `[t₁, T)`:

* `isWeakSolution_of_eqOn` — a weak solution on `(0, T)` only sees its values on `[0, T)`;
* `weak_time_identity_window`, `divFree_window` — the time identity and `div w(s) = 0` for
  `t₁ ≤ s₁ ≤ s₂ < T`, resp. `t₁ < s < T` (apply `weak_sep` to the pair `θ`, `u` modified to be
  `g`, `w` after `T`);
* `velocity_window` — on `[t₁, T]` the velocity has a bounded Hölder representative (apply
  `appB_velocity_holder` to `θ(min t T)`, whose `L²` norm is bounded by the bound on `(0, T + 1)`);
* `memLp_velocity` — `‖u(t)_j‖₂ ≤ (Σ_k |A_{jk}|) ‖θ(t)‖₂` (Riesz transforms are `L²`-contractions).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- A weak solution on `(0, T)` only depends on the values on `[0, T)`. -/
theorem isWeakSolution_of_eqOn {θ θ' : ℝ → E → ℝ} {u u' : ℝ → E → E} {T : ℝ} (hT : 0 < T)
    (h : IsWeakSolution θ u (θ 0) T) (hθ' : Measurable (Function.uncurry θ'))
    (hu' : Measurable (Function.uncurry u'))
    (heq : ∀ t, 0 ≤ t → t < T → θ' t = θ t ∧ u' t = u t) :
    IsWeakSolution θ' u' (θ' 0) T := by
  obtain ⟨-, -, h0, ⟨K, hK⟩, hE, hloc, hdiv, hweak⟩ := h
  have e0 : θ' 0 = θ 0 := (heq 0 le_rfl hT).1
  have hS : MeasurableSet (Ioo (0 : ℝ) T ×ˢ (univ : Set E)) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hQ : ∀ q ∈ Ioo (0 : ℝ) T ×ˢ (univ : Set E), θ' q.1 = θ q.1 ∧ u' q.1 = u q.1 :=
    fun q hq => heq q.1 hq.1.1.le hq.1.2
  refine ⟨hθ', hu', e0 ▸ h0, ⟨K, fun t ht => ?_⟩, ?_, fun K' hK' => ?_, fun φ hφ hφc => ?_,
    fun φ hφ hφc hφT => ?_⟩
  · rw [(heq t ht.1.le ht.2).1]; exact hK t ht
  · rwa [setLIntegral_congr_fun measurableSet_Ioo (fun t ht => by rw [(heq t ht.1.le ht.2).1])]
  · have hS' : MeasurableSet (Ioo (0 : ℝ) T ×ˢ K') := measurableSet_Ioo.prod hK'.measurableSet
    obtain ⟨h1, h2⟩ := hloc K' hK'
    refine ⟨h1.congr_fun (fun q hq => ?_) hS', h2.congr_fun (fun q hq => ?_) hS'⟩
    · simp only [(heq q.1 hq.1.1.le hq.1.2).2]
    · simp only [(heq q.1 hq.1.1.le hq.1.2).1, (heq q.1 hq.1.1.le hq.1.2).2]
  · exact (setIntegral_congr_fun hS fun q hq => by simp only [(hQ q hq).2]).trans (hdiv φ hφ hφc)
  · refine Eq.trans ?_ (hweak φ hφ hφc hφT)
    rw [e0]
    congr 1
    exact setIntegral_congr_fun hS fun q hq => by simp only [(hQ q hq).1, (hQ q hq).2]

section Window

variable {θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
  {u : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {g : ℝ × EuclideanSpace ℝ (Fin N) → ℝ}
  {w : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {t₁ T C : ℝ}

/-- The solution modified to be `g` after time `T`. -/
def cutθ (θ : ℝ → E → ℝ) (g : ℝ × E → ℝ) (T : ℝ) (t : ℝ) : E → ℝ :=
  if t < T then θ t else fun x => g (t, x)

/-- The velocity modified to be `w` after time `T`. -/
def cutu (u : ℝ → E → E) (w : ℝ × E → E) (T : ℝ) (t : ℝ) : E → E :=
  if t < T then u t else fun x => w (t, x)

/-- The modified pair is still a weak solution on `(0, T)`, represented by `g`, `w` on `[t₁, ∞)`. -/
theorem cut_props (hsol : ∀ T : ℝ, 0 < T → IsWeakSolution θ u (θ 0) T) (ht₁ : 0 < t₁)
    (hT : t₁ < T) (hgc : Continuous g) (hwc : Continuous w)
    (hθg : ∀ t, t₁ ≤ t → t < T → θ t =ᵐ[volume] fun x => g (t, x))
    (huw : ∀ t, t₁ ≤ t → t < T → u t =ᵐ[volume] fun x => w (t, x)) :
    IsWeakSolution (cutθ θ g T) (cutu u w T) (cutθ θ g T 0) T ∧
      (∀ t, t₁ ≤ t → cutθ θ g T t =ᵐ[volume] fun x => g (t, x)) ∧
      ∀ t, t₁ ≤ t → cutu u w T t =ᵐ[volume] fun x => w (t, x) := by
  have hsT := hsol T (by linarith)
  have hm : MeasurableSet {p : ℝ × E | p.1 < T} := measurableSet_lt measurable_fst measurable_const
  refine ⟨isWeakSolution_of_eqOn (by linarith) hsT ?_ ?_ fun t _ ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have e : Function.uncurry (cutθ θ g T) = fun p => if p.1 < T then Function.uncurry θ p
        else g p := by
      funext p; simp only [Function.uncurry, cutθ]; split_ifs <;> rfl
    rw [e]; exact Measurable.ite hm hsT.1 hgc.measurable
  · have e : Function.uncurry (cutu u w T) = fun p => if p.1 < T then Function.uncurry u p
        else w p := by
      funext p; simp only [Function.uncurry, cutu]; split_ifs <;> rfl
    rw [e]; exact Measurable.ite hm hsT.2.1 hwc.measurable
  · simp [cutθ, cutu, ht]
  · by_cases hT' : t < T
    · simp only [cutθ, hT', if_true]; exact hθg t ht hT'
    · simp only [cutθ, hT', if_false]; rfl
  · by_cases hT' : t < T
    · simp only [cutu, hT', if_true]; exact huw t ht hT'
    · simp only [cutu, hT', if_false]; rfl

/-- **Weak time identity on a window**: for `f ∈ C_c^∞(ℝᴺ)` and `t₁ ≤ s₁ ≤ s₂ < T`,
`∫ g(s₂) f − ∫ g(s₁) f = ∫_{s₁}^{s₂} ∫ g(r, y)(∇f(y) · w(r, y) − Λf(y)) dy dr`. -/
theorem weak_time_identity_window (hN : 1 ≤ N)
    (hsol : ∀ T : ℝ, 0 < T → IsWeakSolution θ u (θ 0) T) (ht₁ : 0 < t₁) (hT : t₁ < T)
    (hgc : Continuous g) (hwc : Continuous w)
    (hg : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖g p‖ ≤ C)
    (hw : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖w p‖ ≤ C)
    (hθg : ∀ t, t₁ ≤ t → t < T → θ t =ᵐ[volume] fun x => g (t, x))
    (huw : ∀ t, t₁ ≤ t → t < T → u t =ᵐ[volume] fun x => w (t, x))
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {s₁ s₂ : ℝ} (h1 : t₁ ≤ s₁)
    (h12 : s₁ ≤ s₂) (h2 : s₂ < T) :
    (∫ y, g (s₂, y) * f y) - ∫ y, g (s₁, y) * f y =
      ∫ r in s₁..s₂, ∫ y, g (r, y) * (fderiv ℝ f y (w (r, y)) - fracLap f y) := by
  obtain ⟨hsol', hθg', huw'⟩ := cut_props hsol ht₁ hT hgc hwc hθg huw
  set m : ℝ → ℝ := fun r => ∫ y, g (max r t₁, y) * f y with hm
  set A : ℝ → ℝ := fun r =>
    ∫ y, g (max r t₁, y) * (fderiv ℝ f y (w (max r t₁, y)) - fracLap f y) with hA
  have hmc : Continuous m := continuous_clamp_pairing hgc hg (testFn_integrable hf hfc)
  have hAc : Continuous A := continuous_clamp_A hN hgc hwc hg hw hf hfc
  have hprim : ∀ r, HasDerivAt (fun r => ∫ r' in t₁..r, A r') (A r) r := fun r =>
    (hAc.integral_hasStrictDerivAt t₁ r).hasDerivAt
  have hPc : Continuous fun r => ∫ r' in t₁..r, A r' :=
    continuous_iff_continuousAt.2 fun r => (hprim r).continuousAt
  set q : ℝ → ℝ := fun r => m r - ∫ r' in t₁..r, A r' with hq
  have hqc : Continuous q := hmc.sub hPc
  have hzero : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo t₁ T →
      ∫ r, q r * deriv η r = 0 := by
    intro η hη hηc hηs
    obtain ⟨hW, -⟩ := weak_sep hN hsol' ht₁ hgc hwc hg hw hθg' huw' hf hfc hη hηc hηs
    have hη'c : Continuous (deriv η) := hη.continuous_deriv (by simp)
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun r => ∫ r' in t₁..r, A r') (v := η) (u' := A) (v' := deriv η)
      (fun r _ => hprim r) (fun r _ => ((hη.differentiable (by simp)) r).hasDerivAt)
      ((hPc.mul hη'c).integrable_of_hasCompactSupport hηc.deriv.mul_left)
      ((hAc.mul hη.continuous).integrable_of_hasCompactSupport hηc.mul_left)
      ((hPc.mul hη.continuous).integrable_of_hasCompactSupport hηc.mul_left)
    have e : ∫ r, q r * deriv η r = (∫ r, deriv η r * m r) + ∫ r, η r * A r := by
      simp only [q, sub_mul]
      rw [integral_sub (f := fun r => m r * deriv η r)
        (g := fun r => (∫ r' in t₁..r, A r') * deriv η r)
        ((hmc.mul hη'c).integrable_of_hasCompactSupport hηc.deriv.mul_left)
        ((hPc.mul hη'c).integrable_of_hasCompactSupport hηc.deriv.mul_left), hibp]
      simp only [mul_comm (deriv η _), mul_comm (η _)]
      ring
    rw [e]; exact hW
  obtain ⟨k, hk⟩ := DuBoisReymond.eq_const_of_integral_mul_deriv_eq_zero hT hqc hzero
  have hk' : ∀ r, t₁ ≤ r → r < T → q r = k := by
    intro r hr hrT
    rcases hr.lt_or_eq with hr | rfl
    · exact hk r ⟨hr, hrT⟩
    · have hlim : Tendsto q (𝓝[>] t₁) (𝓝 k) :=
        tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT hT)
          (fun r hr => (hk r hr).symm))
      exact tendsto_nhds_unique ((hqc.tendsto t₁).mono_left nhdsWithin_le_nhds) hlim
  have e1 := hk' s₁ h1 (by linarith)
  have e2 := hk' s₂ (h1.trans h12) h2
  simp only [q, m, max_eq_left h1, max_eq_left (h1.trans h12)] at e1 e2
  have hsub := intervalIntegral.integral_interval_sub_left
    (hAc.intervalIntegrable (μ := volume) t₁ s₂) (hAc.intervalIntegrable (μ := volume) t₁ s₁)
  have hAA : ∫ r in s₁..s₂, A r =
      ∫ r in s₁..s₂, ∫ y, g (r, y) * (fderiv ℝ f y (w (r, y)) - fracLap f y) :=
    intervalIntegral.integral_congr (fun r hr => by
      rw [uIcc_of_le h12] at hr; simp only [A, max_eq_left (h1.trans hr.1)])
  linarith

/-- **`div w(s) = 0` on a window**: `∫ ∇f · w(s) = 0` for `t₁ < s < T`. -/
theorem divFree_window (hN : 1 ≤ N) (hsol : ∀ T : ℝ, 0 < T → IsWeakSolution θ u (θ 0) T)
    (ht₁ : 0 < t₁) (hT : t₁ < T) (hgc : Continuous g) (hwc : Continuous w)
    (hg : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖g p‖ ≤ C)
    (hw : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖w p‖ ≤ C)
    (hθg : ∀ t, t₁ ≤ t → t < T → θ t =ᵐ[volume] fun x => g (t, x))
    (huw : ∀ t, t₁ ≤ t → t < T → u t =ᵐ[volume] fun x => w (t, x))
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {s : ℝ} (hs : t₁ < s)
    (hsT : s < T) : ∫ y, fderiv ℝ f y (w (s, y)) = 0 := by
  obtain ⟨hsol', hθg', huw'⟩ := cut_props hsol ht₁ hT hgc hwc hθg huw
  have hDfc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hQc : Continuous fun r => ∫ y, fderiv ℝ f y (w (max r t₁, y)) := by
    refine continuous_of_dominated (bound := fun y => ‖fderiv ℝ f y‖ * C) (fun r => ?_)
      (fun r => ae_of_all _ fun y => ((fderiv ℝ f y).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (clamp_bounds hg hw r y).2 (norm_nonneg _)))
      ((testFn_integrable_fderiv hf hfc).norm.mul_const C) (ae_of_all _ fun y => by fun_prop)
    exact (hDfc.clm_apply (hwc.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have h := PDEResLib.TestFunctionPairing.eq_zero_of_integral_mul_eq_zero_of_continuousOn
    (μ := volume) isOpen_Ioo hQc.continuousOn (fun η hη hηc hηs =>
      (weak_sep hN hsol' ht₁ hgc hwc hg hw hθg' huw' hf hfc hη hηc hηs).2) s ⟨hs, hsT⟩
  simpa [max_eq_left hs.le] using h

end Window

/-- **`L²` bound of the velocity**: `‖u(t)_j‖₂ ≤ (Σ_k |A_{jk}|) ‖θ(t)‖₂`. -/
theorem memLp_velocity (A : Matrix (Fin N) (Fin N) ℝ) {θ : ℝ → E → ℝ} {u : ℝ → E → E}
    (hu : IsQGVelocity A θ u) (t : ℝ) (j : Fin N) :
    MemLp (fun x => u t x j) 2 volume ∧
      eLpNorm (fun x => u t x j) 2 volume ≤
        ENNReal.ofReal (∑ k, |A j k|) * eLpNorm (θ t) 2 volume := by
  obtain ⟨G, hG, hR⟩ := hu t
  have hGn : eLpNorm (G : E → ℂ) 2 volume = eLpNorm (θ t) 2 volume :=
    eLpNorm_congr_norm_ae (by filter_upwards [hG] with x hx; rw [hx, Complex.norm_real])
  set v : Fin N → E → ℝ := fun k x => ((BMO.riesz k G : E → ℂ) x).re
  have hv : ∀ k, MemLp (v k) 2 volume ∧ eLpNorm (v k) 2 volume ≤ eLpNorm (θ t) 2 volume := by
    intro k
    have hR2 := Lp.memLp (BMO.riesz k G)
    refine ⟨hR2.re, ?_⟩
    have h1 : eLpNorm (v k) 2 volume ≤ eLpNorm (BMO.riesz k G : E → ℂ) 2 volume :=
      eLpNorm_mono fun x => by
        simp only [v, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
    have h2 := (riesz_rep_memLp k G (w := (BMO.riesz k G : E → ℂ)) (ae_eq_refl _)).2
    rw [Lp.norm_def] at h2
    refine h1.trans ?_
    rw [← hGn]
    exact (ENNReal.toReal_le_toReal hR2.2.ne (Lp.memLp G).2.ne).1 h2
  have hsum : MemLp (fun x => ∑ k, A j k * v k x) 2 volume := by
    have e : (fun x => ∑ k, A j k * v k x) = ∑ k, fun x => A j k * v k x := by
      ext x; simp [Finset.sum_apply]
    rw [e]; exact memLp_finsetSum' _ fun k _ => (hv k).1.const_mul _
  have hle : eLpNorm (fun x => ∑ k, A j k * v k x) 2 volume ≤
      ENNReal.ofReal (∑ k, |A j k|) * eLpNorm (θ t) 2 volume := by
    have e : (fun x => ∑ k, A j k * v k x) = ∑ k, fun x => A j k * v k x := by
      ext x; simp [Finset.sum_apply]
    rw [e]
    refine (eLpNorm_sum_le (fun k _ => ((hv k).1.const_mul _).1) (by norm_num)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => abs_nonneg _), Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have : (fun x => A j k * v k x) = A j k • v k := rfl
    rw [this, eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv k).2 (zero_le)
  exact ⟨hsum.ae_eq (hR j).symm, (eLpNorm_congr_ae (hR j)).trans_le hle⟩

/-- **The velocity on a window**: on `[t₁, T]` the velocity has a bounded `α'`-Hölder
representative, obtained from `appB_velocity_holder` applied to the frozen solution
`θ(min t T)`. -/
theorem velocity_window (hN : 1 ≤ N) (A : Matrix (Fin N) (Fin N) ℝ) {θ : ℝ → E → ℝ}
    {u : ℝ → E → E} (hsol : ∀ T : ℝ, 0 < T → IsWeakSolution θ u (θ 0) T)
    (hu : IsQGVelocity A θ u) {t₁ T α C : ℝ} (ht₁ : 0 < t₁) (hT : t₁ ≤ T) {g : ℝ × E → ℝ}
    (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C)
    (hθg : ∀ t, t₁ ≤ t → θ t =ᵐ[volume] fun x => g (t, x)) (hα : 0 < α) (hα1 : α < 1)
    {α' : ℝ} (hα' : 0 < α') (hα'α : α' < α) :
    ∃ C' : ℝ, ∃ w : ℝ × E → E, BddHolderOn w (Ici t₁ ×ˢ univ) α' C' ∧
      ∀ t, t₁ ≤ t → t ≤ T → u t =ᵐ[volume] fun x => w (t, x) := by
  obtain ⟨K, hK⟩ := (hsol (T + 1) (by linarith)).2.2.2.1
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg.1 (t₁, 0) ⟨mem_Ici.2 le_rfl, trivial⟩)
  have hmem : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), (min p.1 T, p.2) ∈ Ici t₁ ×ˢ (univ : Set E) :=
    fun p hp => ⟨mem_Ici.2 (le_min hp.1 hT), trivial⟩
  have hu' : IsQGVelocity A (fun t => θ (min t T)) (fun t => u (min t T)) := fun t => hu (min t T)
  have hθ' : HolderRepr (fun t => θ (min t T)) t₁ α C := by
    refine ⟨fun p => g (min p.1 T, p.2), ⟨fun p hp => hg.1 _ (hmem p hp), fun p hp q hq => ?_⟩,
      fun t ht => hθg (min t T) (le_min ht hT)⟩
    refine (hg.2 _ (hmem p hp) _ (hmem q hq)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg ?_ hα.le) hC)
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_le_max ?_ le_rfl
    simp only [Real.dist_eq]
    simpa using abs_min_sub_min_le_max p.1 T q.1 T
  have hL2 : ∀ t, t₁ ≤ t → ∫⁻ x, ENNReal.ofReal (θ (min t T) x ^ 2) ≤ ENNReal.ofReal K :=
    fun t ht => hK _ ⟨lt_min (by linarith) (by linarith), by
      have := min_le_right t T; linarith⟩
  obtain ⟨C', w, hw, huw⟩ := appB_velocity_holder hN A hu' hθ' hα hα1 hL2 hα' hα'α
  exact ⟨C', w, hw, fun t ht htT => by simpa [min_eq_left htT] using huw t ht⟩

end CaffarelliVasseur2010
