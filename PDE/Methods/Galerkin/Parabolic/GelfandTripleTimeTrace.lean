import PDE.Methods.Galerkin.Parabolic.GelfandTripleEnergyIdentity
import PDE.Methods.Galerkin.Parabolic.HilbertTimeTrace

/-!
# Time trace theorem in the Gelfand triple `H¹₀ ⊂ L² ⊂ H⁻¹` (Evans §5.9.2, Theorem 3)

Let `u ∈ L²(0,T;H¹₀(U))` have weak time derivative `u' ∈ L²(0,T;H⁻¹(U))` (`IsWeakTimeDeriv`).
Then `u` has a representative `ũ ∈ C([0,T];L²(U))` (`ũ(t) = ι u(t)` for a.e. `t`) satisfying the
**energy identity for all times**

  `‖ũ(t)‖²_{L²} = ‖ũ(s)‖²_{L²} + 2 ∫ₛᵗ ⟨u'(τ), u(τ)⟩ dτ`   for all `s, t ∈ [0,T]`

(`Parabolic.exists_continuous_rep_of_isWeakTimeDeriv`), and the trace estimate

  `‖ũ(t)‖²_{L²} ≤ (1/T + 1) (‖u‖²_{L²(0,T;H¹₀)} + ‖u'‖²_{L²(0,T;H⁻¹)})`  for all `t ∈ [0,T]`

(`Parabolic.norm_sq_le_of_energy_identity`). This upgrades the a.e. identity
`exists_ae_norm_sq_eq_const_add_integral_pairing` to a genuine continuous representative.

**Route (Galerkin basis instead of time mollification).** With a Galerkin basis `(wₖ)`
(`L²`-orthonormal, projections `Pₘ` non-expansive in `H¹`), the coefficients
`cₖ(t) = (u(t), wₖ)_{L²}` agree a.e. with the continuous primitives
`Cₖ(t) = αₖ + ∫₀ᵗ ⟨u', wₖ⟩`. Put `Vₘ(t) = ∑_{k<m} Cₖ(t) ι wₖ ∈ L²(U)` (continuous in `t`) and
`Eₘ(t) = ‖Vₘ(t)‖² = ∑_{k<m} Cₖ(t)²`. The finite-dimensional identity
`Eₘ(t) − Eₘ(t₀) = 2∫_{t₀}^t ⟨u', Pₘ u⟩` (for all `t`, since the `Cₖ` are absolutely continuous)
gives, for `m ≤ n` and every `t ∈ [0,T]`,

  `‖Vₙ(t) − Vₘ(t)‖² = Eₙ(t) − Eₘ(t) ≤ aₙ + aₘ`,
  `aₘ = |Eₘ(t₀) − ‖ι u(t₀)‖²| + 2 ∫₀ᵀ |⟨u', Pₘ u − u⟩| → 0`

(Parseval at a good base point `t₀`, dominated convergence), so `(Vₘ)` is uniformly Cauchy on
`[0,T]`; its uniform limit `ũ` is continuous, equals `ι u(t) = lim ι Pₘ u(t)` at a.e. `t`, and
`‖ũ(t)‖² = lim Eₘ(t)` inherits the energy identity.

The trace estimate follows from the energy identity with `2|⟨u',u⟩| ≤ ‖u'‖² + ‖u‖²` and
averaging over the base point `s ∈ [0,T]`.

Also provided: `Parabolic.eqOn_Icc_of_ae_eq` — two functions continuous on `[0,T]` which agree
a.e. on `[0,T]` agree everywhere on `[0,T]` (so the continuous representative is unique, and
`HasInitialValue` can be read off from it).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace Interval

namespace Parabolic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}

/-- **Uniqueness of continuous representatives on `[0,T]`**: two functions continuous on `[0,T]`
which agree a.e. on `[0,T]` agree at every point of `[0,T]`. -/
lemma eqOn_Icc_of_ae_eq {X : Type*} [TopologicalSpace X] [T2Space X] (hT : 0 < T)
    {f g : ℝ → X} (hfg : f =ᵐ[volume.restrict (Icc (0:ℝ) T)] g)
    (hf : ContinuousOn f (Icc (0:ℝ) T)) (hg : ContinuousOn g (Icc (0:ℝ) T)) :
    EqOn f g (Icc (0:ℝ) T) :=
  Measure.eqOn_of_ae_eq hfg hf hg (by rw [interior_Icc, closure_Ioo hT.ne])

/-- `IsWeakTimeDeriv` in the smooth-test-function form used by the energy identity. -/
lemma IsWeakTimeDeriv.pairing_identity {u : L2TH10U d U hU T} {u' : L2TH10U_dual d U hU T}
    (hw : IsWeakTimeDeriv T u u') (v : H1U0 d U hU) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo 0 T) :
    ∫ t in Icc (0:ℝ) T, deriv φ t * inner ℝ (WkpU.toLp (u t).val) (WkpU.toLp v.val)
      = - ∫ t in Icc (0:ℝ) T, φ t * (u' t) v := by
  have h := hw v φ ⟨hφ.of_le (by exact_mod_cast le_top), hφc, hφs⟩
  simpa only [H1U0_inclusion_Hinv_apply] using h

/-- `|∫ₛᵗ g| ≤ ∫₀ᵀ |g|` for `s, t ∈ [0,T]`. -/
lemma abs_intervalIntegral_le_setIntegral_abs {g : ℝ → ℝ} (hg : IntegrableOn g (Icc (0:ℝ) T))
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T) :
    |∫ τ in s..t, g τ| ≤ ∫ τ in Icc (0:ℝ) T, |g τ| := by
  calc |∫ τ in s..t, g τ| = ‖∫ τ in s..t, g τ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ τ in Ι s t, ‖g τ‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ τ in Icc (0:ℝ) T, ‖g τ‖ :=
        setIntegral_mono_set hg.norm (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall fun x hx => (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) hx)
    _ = ∫ τ in Icc (0:ℝ) T, |g τ| := by simp only [Real.norm_eq_abs]

/-- `t ↦ ⟨u'(t), Pₘ u(t) − u(t)⟩` is integrable on `[0,T]`, dominated by `2‖u'(t)‖ ‖u(t)‖`. -/
lemma integrable_dual_pairing_galerkinProj_sub (G : GalerkinBasis d U hU) (m : ℕ)
    (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T) :
    Integrable (fun s => (u' s) (galerkinProj G m (u s) - u s)) (volume.restrict (Icc (0:ℝ) T)) := by
  refine ((integrable_norm_mul_norm u u').const_mul 2).mono'
    ((ContinuousLinearMap.id ℝ (H1U0 d U hU →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
      (Lp.aestronglyMeasurable u')
      ((aestronglyMeasurable_galerkinProj G m u).sub (Lp.aestronglyMeasurable u)))
    (Eventually.of_forall fun s => ?_)
  calc ‖(u' s) (galerkinProj G m (u s) - u s)‖
      ≤ ‖u' s‖ * ‖galerkinProj G m (u s) - u s‖ := (u' s).le_opNorm _
    _ ≤ ‖u' s‖ * (‖galerkinProj G m (u s)‖ + ‖u s‖) := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖u' s‖ * (‖u s‖ + ‖u s‖) := by gcongr; exact galerkinProj_H1_le G m _
    _ = 2 * (‖u' s‖ * ‖u s‖) := by ring

/-- `∫₀ᵀ |⟨u'(s), Pₘ u(s) − u(s)⟩| ds → 0` (dominated convergence). -/
lemma tendsto_integral_abs_dual_pairing_galerkinProj_sub (G : GalerkinBasis d U hU)
    (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T) :
    Tendsto (fun m => ∫ s in Icc (0:ℝ) T, |(u' s) (galerkinProj G m (u s) - u s)|) atTop
      (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := volume.restrict (Icc (0:ℝ) T))
    (F := fun m s => |(u' s) (galerkinProj G m (u s) - u s)|) (f := fun _ => (0:ℝ))
    (fun s => 2 * (‖u' s‖ * ‖u s‖))
    (Eventually.of_forall fun m => (integrable_dual_pairing_galerkinProj_sub G m u u').1.norm.congr
      (Eventually.of_forall fun s => Real.norm_eq_abs _))
    (Eventually.of_forall fun m => Eventually.of_forall fun s => ?_)
    ((integrable_norm_mul_norm u u').const_mul 2)
    (Eventually.of_forall fun s => ?_)
  · simpa using h
  · rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
    calc ‖(u' s) (galerkinProj G m (u s) - u s)‖
        ≤ ‖u' s‖ * ‖galerkinProj G m (u s) - u s‖ := (u' s).le_opNorm _
      _ ≤ ‖u' s‖ * (‖galerkinProj G m (u s)‖ + ‖u s‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖u' s‖ * (‖u s‖ + ‖u s‖) := by gcongr; exact galerkinProj_H1_le G m _
      _ = 2 * (‖u' s‖ * ‖u s‖) := by ring
  · show Tendsto (fun m => |(u' s) (galerkinProj G m (u s) - u s)|) atTop (𝓝 (0:ℝ))
    have h1 : Tendsto (fun m => (u' s) (galerkinProj G m (u s) - u s)) atTop (𝓝 ((u' s) 0)) :=
      ((u' s).continuous.tendsto _).comp
        (tendsto_sub_nhds_zero_iff.2 (tendsto_galerkinProj G (u s)))
    rw [(u' s).map_zero] at h1
    exact (tendsto_zero_iff_abs_tendsto_zero _).1 h1

set_option maxHeartbeats 1000000 in
/-- **Time trace theorem in the Gelfand triple** (Evans §5.9.2, Theorem 3 (i)–(ii)): if
`u' ∈ L²(0,T;H⁻¹)` is the weak time derivative of `u ∈ L²(0,T;H¹₀)`, then `u` has a
representative `ũ ∈ C([0,T];L²(U))` with `‖ũ(t)‖² = ‖ũ(s)‖² + 2∫ₛᵗ ⟨u', u⟩` for **all**
`s, t ∈ [0,T]`. -/
theorem exists_continuous_rep_of_isWeakTimeDeriv (G : GalerkinBasis d U hU) (hT : 0 < T)
    {u : L2TH10U d U hU T} {u' : L2TH10U_dual d U hU T} (hw : IsWeakTimeDeriv T u u') :
    ∃ ũ : ℝ → Lp ℝ 2 (μU d U), ContinuousOn ũ (Icc (0:ℝ) T) ∧
      (∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)), ũ t = WkpU.toLp (u t).val) ∧
      ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
        ‖ũ t‖ ^ 2 = ‖ũ s‖ ^ 2 + 2 * ∫ τ in s..t, (u' τ) (u τ) := by
  classical
  have hw' := IsWeakTimeDeriv.pairing_identity hw
  -- Step 1: coefficients `cₖ(t) = (u(t), wₖ)` are a.e. the primitives `Cₖ(t) = αₖ + ∫₀ᵗ ⟨u', wₖ⟩`
  choose α hα using fun k => exists_ae_inner_eq_const_add_integral hT u u' hw' (G.w k)
  have hae : ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)), ∀ k,
      (inner ℝ (WkpU.toLp (u t).val) (WkpU.toLp (G.w k).val) : ℝ)
        = α k + ∫ s in (0:ℝ)..t, (u' s) (G.w k) := ae_all_iff.2 hα
  have hgII : ∀ k, IntervalIntegrable (fun s => (u' s) (G.w k)) volume 0 T := fun k =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 (integrable_dual_apply u' (G.w k))
  obtain ⟨C, hCdef⟩ : ∃ C : ℕ → ℝ → ℝ, ∀ k t, C k t = α k + ∫ s in (0:ℝ)..t, (u' s) (G.w k) :=
    ⟨_, fun _ _ => rfl⟩
  have hCcont : ∀ k, ContinuousOn (C k) (Icc (0:ℝ) T) := by
    intro k
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0:ℝ))
      (b := T) (f := fun s => (u' s) (G.w k))
      (by rw [uIcc_of_le hT.le]; exact integrable_dual_apply u' (G.w k))
    rw [uIcc_of_le hT.le] at h
    exact (continuousOn_const.add h).congr fun t _ => hCdef k t
  -- the finite sums `Vₘ(t) = ∑_{k<m} Cₖ(t) ι wₖ`, `Eₘ(t) = ∑_{k<m} Cₖ(t)²`
  obtain ⟨e, he⟩ : ∃ e : ℕ → Lp ℝ 2 (μU d U), e = fun k => WkpU.toLp (G.w k).val := ⟨_, rfl⟩
  have hon : Orthonormal ℝ e := by rw [he]; exact G.orthonormal_L2
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ → ℝ → ℝ, ∀ m t, E m t = ∑ k : Fin m, C (k : ℕ) t ^ 2 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨V, hVdef⟩ : ∃ V : ℕ → ℝ → Lp ℝ 2 (μU d U),
      ∀ m t, V m t = ∑ k : Fin m, C (k : ℕ) t • e (k : ℕ) := ⟨_, fun _ _ => rfl⟩
  have hVcont : ∀ m, ContinuousOn (V m) (Icc (0:ℝ) T) := by
    intro m
    have h : ContinuousOn (fun t => ∑ k : Fin m, C (k : ℕ) t • e (k : ℕ)) (Icc (0:ℝ) T) :=
      continuousOn_finsetSum Finset.univ fun k _ => (hCcont (k : ℕ)).smul continuousOn_const
    exact h.congr fun t _ => hVdef m t
  have hnorm_sub : ∀ m n, m ≤ n → ∀ t, ‖V n t - V m t‖ ^ 2 = E n t - E m t := by
    intro m n hmn t
    have h1 : V n t - V m t = ∑ k ∈ Finset.Ico m n, C k t • e k := by
      rw [hVdef n t, hVdef m t, Fin.sum_univ_eq_sum_range (fun k => C k t • e k) n,
        Fin.sum_univ_eq_sum_range (fun k => C k t • e k) m, Finset.sum_Ico_eq_sub _ hmn]
    have h2 : E n t - E m t = ∑ k ∈ Finset.Ico m n, C k t ^ 2 := by
      rw [hEdef n t, hEdef m t, Fin.sum_univ_eq_sum_range (fun k => C k t ^ 2) n,
        Fin.sum_univ_eq_sum_range (fun k => C k t ^ 2) m, Finset.sum_Ico_eq_sub _ hmn]
    rw [h1, h2, ← real_inner_self_eq_norm_sq, hon.inner_sum]
    simp only [RCLike.conj_to_real, sq]
  have hVnorm : ∀ m t, ‖V m t‖ ^ 2 = E m t := by
    intro m t
    have h := hnorm_sub 0 m (Nat.zero_le m) t
    have h0 : V 0 t = 0 := by rw [hVdef]; simp
    have hE0 : E 0 t = 0 := by rw [hEdef]; simp
    rwa [h0, hE0, sub_zero, sub_zero] at h
  -- Step 2: the finite-dimensional identity for all `s, t ∈ [0,T]`
  have hfin : ∀ (m : ℕ) (s t : ℝ), s ∈ Icc (0:ℝ) T → t ∈ Icc (0:ℝ) T →
      E m t - E m s = 2 * ∫ τ in s..t, (u' τ) (galerkinProj G m (u τ)) := by
    intro m s t hs ht
    have hEC : ∀ r, E m r
        = ∑ k : Fin m, (α (k : ℕ) + ∫ τ in (0:ℝ)..r, (u' τ) (G.w (k : ℕ))) ^ 2 := by
      intro r
      rw [hEdef]
      exact Finset.sum_congr rfl fun k _ => by rw [hCdef]
    have hint : (∫ τ in s..t, ∑ k : Fin m,
          (α (k : ℕ) + ∫ r in (0:ℝ)..τ, (u' r) (G.w (k : ℕ))) * (u' τ) (G.w (k : ℕ)))
        = ∫ τ in s..t, (u' τ) (galerkinProj G m (u τ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have h := (ae_restrict_iff' measurableSet_Icc).1 hae
      filter_upwards [h] with τ hτ hτI
      have hτ' := hτ (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hτI))
      rw [dual_apply_galerkinProj_eq_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hτ' k]
    calc E m t - E m s
        = ∑ k : Fin m, (α (k : ℕ) + ∫ τ in (0:ℝ)..t, (u' τ) (G.w (k : ℕ))) ^ 2
          - ∑ k : Fin m, (α (k : ℕ) + ∫ τ in (0:ℝ)..s, (u' τ) (G.w (k : ℕ))) ^ 2 := by
          rw [hEC t, hEC s]
      _ = 2 * ∫ τ in s..t, ∑ k : Fin m,
            (α (k : ℕ) + ∫ r in (0:ℝ)..τ, (u' r) (G.w (k : ℕ))) * (u' τ) (G.w (k : ℕ)) :=
          sum_sq_primitive_sub_eq_integral hT (fun k s => (u' s) (G.w k)) α hgII m hs ht
      _ = 2 * ∫ τ in s..t, (u' τ) (galerkinProj G m (u τ)) := by rw [hint]
  -- Step 3: a base point `t₀` where all coefficients agree with their primitives
  have hν : volume.restrict (Icc (0:ℝ) T) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc, sub_zero]
    exact (ENNReal.ofReal_pos.2 hT).ne'
  haveI : NeBot (ae (volume.restrict (Icc (0:ℝ) T))) := ae_neBot.2 hν
  obtain ⟨t₀, ht₀, ht₀I⟩ := (hae.and (ae_restrict_mem measurableSet_Icc)).exists
  have hEt₀ : Tendsto (fun m => E m t₀) atTop (𝓝 (‖WkpU.toLp (u t₀).val‖ ^ 2)) := by
    refine (G.tendsto_sum_inner_sq (WkpU.toLp (u t₀).val)).congr fun m => ?_
    rw [hEdef]
    exact Finset.sum_congr rfl fun k _ => by rw [ht₀ k, hCdef]
  -- Step 4: the uniform Cauchy estimate `‖Vₙ(t) − Vₘ(t)‖² ≤ aₙ + aₘ`
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ → ℝ,
      ∀ m, b m = ∫ s in Icc (0:ℝ) T, |(u' s) (galerkinProj G m (u s) - u s)| :=
    ⟨_, fun _ => rfl⟩
  have hb : Tendsto b atTop (𝓝 0) :=
    (tendsto_integral_abs_dual_pairing_galerkinProj_sub G u u').congr fun m => (hbdef m).symm
  have hPII : ∀ m, IntervalIntegrable (fun s => (u' s) (galerkinProj G m (u s))) volume 0 T :=
    fun m => (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2
      (integrable_dual_pairing_galerkinProj G m u u')
  have hFII : IntervalIntegrable (fun s => (u' s) (u s)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 (integrable_dual_pairing u u')
  have hdiff : ∀ m, ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
      |(∫ τ in s..t, (u' τ) (galerkinProj G m (u τ))) - ∫ τ in s..t, (u' τ) (u τ)| ≤ b m := by
    intro m s hs t ht
    have hsub : uIcc s t ⊆ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact uIcc_subset_Icc hs ht
    have heq : (∫ τ in s..t, (u' τ) (galerkinProj G m (u τ))) - ∫ τ in s..t, (u' τ) (u τ)
        = ∫ τ in s..t, (u' τ) (galerkinProj G m (u τ) - u τ) := by
      rw [← intervalIntegral.integral_sub ((hPII m).mono_set hsub) (hFII.mono_set hsub)]
      exact intervalIntegral.integral_congr fun τ _ => by rw [(u' τ).map_sub]
    rw [heq, hbdef]
    exact abs_intervalIntegral_le_setIntegral_abs
      (integrable_dual_pairing_galerkinProj_sub G m u u') hs ht
  obtain ⟨a, hadef⟩ : ∃ a : ℕ → ℝ,
      ∀ m, a m = |E m t₀ - ‖WkpU.toLp (u t₀).val‖ ^ 2| + 2 * b m := ⟨_, fun _ => rfl⟩
  have ha : Tendsto a atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => |E m t₀ - ‖WkpU.toLp (u t₀).val‖ ^ 2|) atTop (𝓝 0) := by
      have := (hEt₀.sub_const (‖WkpU.toLp (u t₀).val‖ ^ 2)).abs
      rwa [sub_self, abs_zero] at this
    have := h1.add (hb.const_mul 2)
    rw [mul_zero, add_zero] at this
    exact this.congr fun m => (hadef m).symm
  have hkey : ∀ m n, m ≤ n → ∀ t ∈ Icc (0:ℝ) T, E n t - E m t ≤ a n + a m := by
    intro m n hmn t ht
    have h1 := hfin n t₀ t ht₀I ht
    have h2 := hfin m t₀ t ht₀I ht
    have h3 := abs_le.1 (hdiff n t₀ ht₀I t ht)
    have h4 := abs_le.1 (hdiff m t₀ ht₀I t ht)
    have h5 := le_abs_self (E n t₀ - ‖WkpU.toLp (u t₀).val‖ ^ 2)
    have h6 := neg_abs_le (E m t₀ - ‖WkpU.toLp (u t₀).val‖ ^ 2)
    rw [hadef n, hadef m]
    linarith [h3.1, h3.2, h4.1, h4.2]
  have hUC : UniformCauchySeqOn V atTop (Icc (0:ℝ) T) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hε2 : 0 < ε ^ 2 / 2 := by positivity
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 ha) (ε ^ 2 / 2) hε2
    have hlt : ∀ m, N₀ ≤ m → a m < ε ^ 2 / 2 := by
      intro m hm
      have := hN₀ m hm
      rw [Real.dist_eq, sub_zero] at this
      exact (abs_lt.1 this).2
    refine ⟨N₀, fun m hm n hn t ht => ?_⟩
    have hsq : dist (V m t) (V n t) ^ 2 < ε ^ 2 := by
      rcases le_total m n with hmn | hnm
      · rw [dist_eq_norm, norm_sub_rev, hnorm_sub m n hmn t]
        linarith [hkey m n hmn t ht, hlt m hm, hlt n hn]
      · rw [dist_eq_norm, hnorm_sub n m hnm t]
        linarith [hkey n m hnm t ht, hlt m hm, hlt n hn]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  -- Step 5: the uniform limit
  have hlim : ∀ t ∈ Icc (0:ℝ) T, ∃ l, Tendsto (fun m => V m t) atTop (𝓝 l) := fun t ht =>
    cauchySeq_tendsto_of_complete (hUC.cauchySeq ht)
  obtain ⟨ũ, hũdef⟩ : ∃ ũ : ℝ → Lp ℝ 2 (μU d U),
      ∀ t, ũ t = limUnder atTop (fun m => V m t) := ⟨_, fun _ => rfl⟩
  have hũt : ∀ t ∈ Icc (0:ℝ) T, Tendsto (fun m => V m t) atTop (𝓝 (ũ t)) := fun t ht => by
    rw [hũdef]; exact tendsto_nhds_limUnder (hlim t ht)
  have hunif : TendstoUniformlyOn V ũ atTop (Icc (0:ℝ) T) :=
    hUC.tendstoUniformlyOn_of_tendsto hũt
  refine ⟨ũ, hunif.continuousOn (Eventually.of_forall hVcont).frequently, ?_, ?_⟩
  · -- `ũ(t) = ι u(t)` at every good `t`: `Vₘ(t) = ι Pₘ u(t) → ι u(t)`
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htI
    have h1 : Tendsto (fun m => V m t) atTop (𝓝 (WkpU.toLp (u t).val)) := by
      have h := (H1U0.toL2CLM.continuous.tendsto (u t)).comp (tendsto_galerkinProj G (u t))
      refine h.congr fun m => ?_
      simp only [Function.comp, H1U0.toL2CLM_apply, galerkinProj_toLp]
      rw [hVdef, he]
      exact Finset.sum_congr rfl fun k _ => by rw [ht k, hCdef]
    exact tendsto_nhds_unique (hũt t htI) h1
  · -- the energy identity: `‖ũ(t)‖² = lim Eₘ(t)`
    intro s hs t ht
    have hEt : Tendsto (fun m => E m t) atTop (𝓝 (‖ũ t‖ ^ 2)) :=
      (((hũt t ht).norm).pow 2).congr fun m => hVnorm m t
    have hEs : Tendsto (fun m => E m s) atTop (𝓝 (‖ũ s‖ ^ 2)) :=
      (((hũt s hs).norm).pow 2).congr fun m => hVnorm m s
    have hR : Tendsto (fun m => E m s + 2 * ∫ τ in s..t, (u' τ) (galerkinProj G m (u τ))) atTop
        (𝓝 (‖ũ s‖ ^ 2 + 2 * ∫ τ in s..t, (u' τ) (u τ))) :=
      hEs.add ((tendsto_intervalIntegral_dual_pairing_galerkinProj G u u' hs ht).const_mul 2)
    refine tendsto_nhds_unique hEt (hR.congr fun m => ?_)
    have := hfin m s t hs ht
    linarith

/-- The time trace theorem on a bounded nonempty open set (Galerkin basis supplied by
`exists_galerkinBasis`). -/
theorem exists_continuous_rep_of_isWeakTimeDeriv' (hb : Bornology.IsBounded U) (hne : U.Nonempty)
    (hT : 0 < T) {u : L2TH10U d U hU T} {u' : L2TH10U_dual d U hU T}
    (hw : IsWeakTimeDeriv T u u') :
    ∃ ũ : ℝ → Lp ℝ 2 (μU d U), ContinuousOn ũ (Icc (0:ℝ) T) ∧
      (∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)), ũ t = WkpU.toLp (u t).val) ∧
      ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
        ‖ũ t‖ ^ 2 = ‖ũ s‖ ^ 2 + 2 * ∫ τ in s..t, (u' τ) (u τ) := by
  obtain ⟨G⟩ := exists_galerkinBasis d U hU hb hne
  exact exists_continuous_rep_of_isWeakTimeDeriv G hT hw

set_option maxHeartbeats 1000000 in
/-- **Trace estimate** (Evans §5.9.2, Theorem 3 (iii)) for any continuous `L²`-representative `ũ`
of `u` satisfying the energy identity: `‖ũ(t)‖² ≤ (1/T + 1)(‖u‖²_{L²(0,T;H¹₀)} + ‖u'‖²_{L²(0,T;H⁻¹)})`
for every `t ∈ [0,T]`. -/
theorem norm_sq_le_of_energy_identity (hT : 0 < T) {u : L2TH10U d U hU T}
    {u' : L2TH10U_dual d U hU T} {ũ : ℝ → Lp ℝ 2 (μU d U)}
    (hae : ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)), ũ t = WkpU.toLp (u t).val)
    (hE : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
      ‖ũ t‖ ^ 2 = ‖ũ s‖ ^ 2 + 2 * ∫ τ in s..t, (u' τ) (u τ)) :
    ∀ t ∈ Icc (0:ℝ) T, ‖ũ t‖ ^ 2 ≤ (1 / T + 1) * (‖u‖ ^ 2 + ‖u'‖ ^ 2) := by
  intro t ht
  have hu2 : Integrable (fun τ => ‖u τ‖ ^ 2) (volume.restrict (Icc (0:ℝ) T)) :=
    HilbertBochner.integrable_norm_sq u
  have hu'2 : Integrable (fun τ => ‖u' τ‖ ^ 2) (volume.restrict (Icc (0:ℝ) T)) :=
    HilbertBochner.integrable_norm_sq u'
  -- `2 ∫₀ᵀ |⟨u', u⟩| ≤ ‖u‖² + ‖u'‖²`
  have hI : 2 * ∫ τ in Icc (0:ℝ) T, |(u' τ) (u τ)| ≤ ‖u‖ ^ 2 + ‖u'‖ ^ 2 := by
    have h1 : ∀ τ, 2 * |(u' τ) (u τ)| ≤ ‖u τ‖ ^ 2 + ‖u' τ‖ ^ 2 := by
      intro τ
      have h := (u' τ).le_opNorm (u τ)
      rw [Real.norm_eq_abs] at h
      nlinarith [sq_nonneg (‖u τ‖ - ‖u' τ‖), abs_nonneg ((u' τ) (u τ))]
    calc 2 * ∫ τ in Icc (0:ℝ) T, |(u' τ) (u τ)|
        = ∫ τ in Icc (0:ℝ) T, 2 * |(u' τ) (u τ)| := (integral_const_mul _ _).symm
      _ ≤ ∫ τ in Icc (0:ℝ) T, (‖u τ‖ ^ 2 + ‖u' τ‖ ^ 2) :=
          integral_mono_of_nonneg (Eventually.of_forall fun τ => by positivity) (hu2.add hu'2)
            (Eventually.of_forall h1)
      _ = ‖u‖ ^ 2 + ‖u'‖ ^ 2 := by
          rw [integral_add hu2 hu'2, HilbertBochner.norm_sq_eq_integral,
            HilbertBochner.norm_sq_eq_integral]
  have hpt : ∀ s ∈ Icc (0:ℝ) T, ‖ũ t‖ ^ 2 ≤ ‖ũ s‖ ^ 2 + (‖u‖ ^ 2 + ‖u'‖ ^ 2) := by
    intro s hs
    rw [hE s hs t ht]
    have h := abs_intervalIntegral_le_setIntegral_abs (integrable_dual_pairing u u') hs ht
    linarith [le_abs_self (∫ τ in s..t, (u' τ) (u τ))]
  -- integrability of `s ↦ ‖ũ(s)‖²` and `∫₀ᵀ ‖ũ(s)‖² ≤ ‖u‖²`
  have hmeas : AEStronglyMeasurable (fun s => ‖WkpU.toLp (u s).val‖ ^ 2)
      (volume.restrict (Icc (0:ℝ) T)) := by
    have h := (continuous_norm.pow 2).comp_aestronglyMeasurable
      (H1U0.toL2CLM.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
    simp only [H1U0.toL2CLM_apply] at h
    exact h
  have hũint : Integrable (fun s => ‖ũ s‖ ^ 2) (volume.restrict (Icc (0:ℝ) T)) := by
    refine (hu2.mono' hmeas (Eventually.of_forall fun s => ?_)).congr
      (hae.mono fun s hs => ?_)
    · show ‖‖WkpU.toLp (u s).val‖ ^ 2‖ ≤ ‖u s‖ ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (H1U0.l2_norm_le_norm _) 2
    · simp only [hs]
  have hũle : ∫ s in Icc (0:ℝ) T, ‖ũ s‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    calc ∫ s in Icc (0:ℝ) T, ‖ũ s‖ ^ 2 = ∫ s in Icc (0:ℝ) T, ‖WkpU.toLp (u s).val‖ ^ 2 :=
          integral_congr_ae (hae.mono fun s hs => by simp only [hs])
      _ ≤ ∫ s in Icc (0:ℝ) T, ‖u s‖ ^ 2 :=
          integral_mono_of_nonneg (Eventually.of_forall fun s => by positivity) hu2
            (Eventually.of_forall fun s => by
              show ‖WkpU.toLp (u s).val‖ ^ 2 ≤ ‖u s‖ ^ 2
              exact pow_le_pow_left₀ (norm_nonneg _) (H1U0.l2_norm_le_norm _) 2)
      _ = ‖u‖ ^ 2 := (HilbertBochner.norm_sq_eq_integral u).symm
  have hint : ∫ s in Icc (0:ℝ) T, ‖ũ t‖ ^ 2
      ≤ ∫ s in Icc (0:ℝ) T, (‖ũ s‖ ^ 2 + (‖u‖ ^ 2 + ‖u'‖ ^ 2)) :=
    setIntegral_mono_on (integrable_const _) (hũint.add (integrable_const _)) measurableSet_Icc hpt
  rw [integral_add hũint (integrable_const _), setIntegral_const, setIntegral_const,
    Real.volume_real_Icc_of_le hT.le, sub_zero, smul_eq_mul, smul_eq_mul] at hint
  have h3 : T * ‖ũ t‖ ^ 2 ≤ ‖u‖ ^ 2 + T * (‖u‖ ^ 2 + ‖u'‖ ^ 2) := by linarith
  have h4 : ‖ũ t‖ ^ 2 ≤ ‖u‖ ^ 2 / T + (‖u‖ ^ 2 + ‖u'‖ ^ 2) := by
    have h := div_le_div_of_nonneg_right h3 hT.le
    rwa [mul_div_cancel_left₀ _ hT.ne', add_div, mul_div_cancel_left₀ _ hT.ne'] at h
  have h5 : ‖u‖ ^ 2 / T ≤ (‖u‖ ^ 2 + ‖u'‖ ^ 2) / T :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖u'‖]) hT.le
  calc ‖ũ t‖ ^ 2 ≤ ‖u‖ ^ 2 / T + (‖u‖ ^ 2 + ‖u'‖ ^ 2) := h4
    _ ≤ (‖u‖ ^ 2 + ‖u'‖ ^ 2) / T + (‖u‖ ^ 2 + ‖u'‖ ^ 2) := by linarith
    _ = (1 / T + 1) * (‖u‖ ^ 2 + ‖u'‖ ^ 2) := by ring

end Parabolic
