import PDEResLib.Toolkit.PDE.WeakSolutions.TestedWeakForm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Energy identities through regularized tests

A weak solution `u` of an evolution equation `u' = F - 𝒯 u` whose transport part `𝒯` is not
bounded into `V'` is not covered by the Lions–Magenes theorem. If bounded regularizations `A_k`
map the tests to tests and turn `𝒯` into bounded operators `S_k` with zero diagonal, the curves
`A_k u` lie in `MemW`, and their energy identities pass to the limit. This file proves this in a
Gelfand triple `V ⊂ H ⊂ V'`, with no structure on the operators beyond the identities used.

## Main results

* `GelfandTriple.energy_eq_of_regularized_memW`: the limit of regularized energy identities,
  almost everywhere in time.
* `integral_mul_deriv_eq_Ioo_of_forall_compact`, `hasWeakLineDeriv_of_forall_compact`: scalar
  weak identities tested by compactly supported times vanishing before `T` give the Toolkit's
  test form on `(a, b)`, `b < T`, and a weak derivative on `(a, T)`.
* `GelfandTriple.exists_continuousOn_energy_eq_of_testRegularization`: the energy identity with a
  continuous representative in `H`, for every time in `[0, T]`.
* `GelfandTriple.ae_energy_eq_of_testRegularization`: its almost-everywhere form.

## Proof outline

Each `A_k u` has the weak derivative `F ∘ A_k - S_k u` on `(0, T)`, so it is `MemW` with a
continuous representative `ũ_k`. The differences `A_k u - A_m u` are `MemW` too, and their
transport terms vanish because `⟪S_k v, ι (A_m v)⟫ = 0` for all `k, m`. Their energy identities
make `ũ_k` uniformly Cauchy on `[0, T]`; the uniform limit is the continuous representative of
`u`, and the energy identities of `ũ_k` pass to the limit at every time.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

noncomputable section

namespace PDEResLib

namespace GelfandTriple

section Pairing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T : ℝ} {u : ℝ → V} {F : ℝ → StrongDual ℝ V}

/-- Strong convergence and a common operator bound suffice to pass to the limit in the regularized
source pairing `∫₀ᵗ F(A_n u)` on every time subinterval, by dominated convergence. -/
theorem tendsto_source_pairing_intervalIntegral (A : ℕ → V →L[ℝ] V) {C : ℝ}
    (hA : ∀ n x, ‖A n x‖ ≤ C * ‖x‖)
    (hLim : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 x))
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Tendsto (fun n => ∫ τ in 0..t, F τ (A n (u τ))) atTop
      (𝓝 (∫ τ in 0..t, F τ (u τ))) := by
  let μ := volume.restrict (Ioc 0 t)
  have hμ : μ ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono (Ioc_subset_Ioo_right ht.2) le_rfl
  have hU := hu.mono_measure hμ
  have hFs := hF.mono_measure hμ
  simp only [intervalIntegral.integral_of_le ht.1.le]
  refine tendsto_integral_of_dominated_convergence
    (fun τ => C * (‖F τ‖ * ‖u τ‖)) (fun n => ?_) ?_ (fun n => ?_) ?_
  · exact (ContinuousLinearMap.id ℝ (StrongDual ℝ V)).aestronglyMeasurable_comp₂
      hFs.aestronglyMeasurable ((A n).comp_memLp' hU).aestronglyMeasurable
  · exact ((hFs.norm.integrable_mul hU.norm)).const_mul C
  · exact ae_of_all _ fun τ => ((F τ).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hA n (u τ)) (norm_nonneg _)).trans_eq (by ring))
  · exact ae_of_all _ fun τ => (F τ).continuous.continuousAt.tendsto.comp (hLim (u τ))

/-- The pairing `τ ↦ F τ (u τ)` of two square-integrable curves is integrable. -/
theorem integrable_dual_apply {μ : Measure ℝ} (hu : MemLp u 2 μ) (hF : MemLp F 2 μ) :
    Integrable (fun τ => F τ (u τ)) μ :=
  (hF.norm.integrable_mul hu.norm).mono'
    ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).aestronglyMeasurable_comp₂ hF.aestronglyMeasurable hu.aestronglyMeasurable)
    (Eventually.of_forall fun τ => (F τ).le_opNorm (u τ))

/-- Dominated convergence for source pairings along any countably generated filter: if `B_i → B₀`
strongly with a common bound, then `∫ ‖F(B_i u) - F(B₀ u)‖ → 0`. -/
private theorem tendsto_integral_norm_apply_sub {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {μ : Measure ℝ} (hu : MemLp u 2 μ) (hF : MemLp F 2 μ)
    {B : ι → V →L[ℝ] V} (B₀ : V →L[ℝ] V) {C : ℝ} (hB : ∀ i x, ‖B i x‖ ≤ C * ‖x‖)
    (hlim : ∀ x, Tendsto (fun i => B i x) l (𝓝 (B₀ x))) :
    Tendsto (fun i => ∫ τ, ‖F τ (B i (u τ)) - F τ (B₀ (u τ))‖ ∂μ) l (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _τ, (0 : ℝ) ∂μ := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun τ => (C + ‖B₀‖) * (‖F τ‖ * ‖u τ‖)) (Eventually.of_forall fun i => ?_)
    (Eventually.of_forall fun i => ae_of_all _ fun τ => ?_)
    ((hF.norm.integrable_mul hu.norm).const_mul _) (ae_of_all _ fun τ => ?_)
  · let I := ContinuousLinearMap.id ℝ (StrongDual ℝ V)
    exact ((I.aestronglyMeasurable_comp₂ hF.aestronglyMeasurable ((B i).comp_memLp' hu).aestronglyMeasurable).sub
      (I.aestronglyMeasurable_comp₂ hF.aestronglyMeasurable (B₀.comp_memLp' hu).aestronglyMeasurable)).norm
  · rw [norm_norm, ← map_sub]
    refine ((F τ).le_opNorm _).trans ?_
    have h := (norm_sub_le (B i (u τ)) (B₀ (u τ))).trans
      (add_le_add (hB i (u τ)) (B₀.le_opNorm (u τ)))
    calc ‖F τ‖ * ‖B i (u τ) - B₀ (u τ)‖ ≤ ‖F τ‖ * (C * ‖u τ‖ + ‖B₀‖ * ‖u τ‖) :=
          mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := by ring
  · have h := ((F τ).continuous.tendsto _).comp (hlim (u τ))
    have h' := (h.sub_const (F τ (B₀ (u τ)))).norm
    simpa only [Function.comp_apply, sub_self, norm_zero] using h'

end Pairing

section Energy

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} {u : ℝ → V} {F : ℝ → StrongDual ℝ V}

/-- A limit of regularized scalar energy identities. The regularized derivative may contain any
transport term with zero diagonal. All time regularity is supplied by the Toolkit's Gelfand triple.
The Toolkit energy identity for `MemW` curves gives the identity for each regularization. The
transport term drops out on the diagonal. The left side converges by strong convergence, and the
source side by `tendsto_source_pairing_intervalIntegral`. -/
theorem energy_eq_of_regularized_memW (G : GelfandTriple V H) (hT : 0 < T)
    (Au Af : ℕ → V →L[ℝ] V) (AH : ℕ → H →L[ℝ] H)
    (S : ℕ → V →L[ℝ] StrongDual ℝ V) (u₀ : H) {C : ℝ}
    (hFBound : ∀ n x, ‖Af n (Au n x)‖ ≤ C * ‖x‖)
    (hFA : ∀ x, Tendsto (fun n => Af n (Au n x)) atTop (𝓝 x))
    (hAu : ∀ x, Tendsto (fun n => Au n x) atTop (𝓝 x))
    (hAH : Tendsto (fun n => AH n u₀) atTop (𝓝 u₀))
    (hS : ∀ n x, S n x (Au n x) = 0)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hw : ∀ n, G.MemW 0 T 2 2 (fun t => Au n (u t))
      (fun t => (F t).comp (Af n) - S n (u t)))
    (hInit : ∀ n, G.continuousRep 0 T (fun t => Au n (u t)) 0 = AH n u₀) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖G.ι (u t)‖ ^ 2 =
      ‖u₀‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (u τ) := by
  haveI : (2 : ℝ≥0∞).HolderConjugate 2 := by infer_instance
  have hAE := ae_all_iff.2 fun n => (hw n).continuousRep_ae_eq hT
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hAE] with t ht hRep
  have he (n : ℕ) : ‖G.ι (Au n (u t))‖ ^ 2 =
      ‖AH n u₀‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (Af n (Au n (u τ))) := by
    have h := (hw n).norm_continuousRep_sq_eq hT ⟨le_rfl, hT.le⟩ (Ioo_subset_Icc_self ht)
    rw [hInit n, hRep n] at h
    simpa only [sub_apply, ContinuousLinearMap.comp_apply, hS, sub_zero] using h
  have hz := tendsto_source_pairing_intervalIntegral (fun n => (Af n).comp (Au n))
    hFBound hFA hu hF ht
  have hc : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hR := (hAH.norm.pow 2).add (hc.mul hz)
  have hL := ((G.ι.continuous.continuousAt.tendsto.comp (hAu (u t))).norm.pow 2)
  exact tendsto_nhds_unique hL ((funext he).symm ▸ hR)

end Energy

/-! ### Scalar weak identities tested before the terminal time -/

section Scalar

variable {a b T c : ℝ} {q w : ℝ → ℝ}

/-- A smooth compactly supported function on `(a, T)` vanishes after some `τ < T`. -/
private theorem exists_lt_forall_eq_zero_of_tsupport_subset {η : ℝ → ℝ}
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ioo a T) : ∃ τ < T, ∀ t ≥ τ, η t = 0 := by
  rcases (tsupport η).eq_empty_or_nonempty with he | hne
  · refine ⟨T - 1, by linarith, fun t _ => image_eq_zero_of_notMem_tsupport ?_⟩
    rw [he]
    exact notMem_empty t
  · obtain ⟨x, hx, hmax⟩ := hc.isCompact.exists_isMaxOn hne continuous_id.continuousOn
    have hxT := (hs hx).2
    refine ⟨(x + T) / 2, by linarith, fun t ht => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
    have := hmax h
    simp only [mem_setOf_eq, id] at this
    linarith

/-- **Restriction of compact time tests.** Weak identities on `(a, T)` tested by smooth compactly
supported `η` vanishing before `T` give the identities on `(a, b)`, `b < T`, for every smooth `η`
vanishing on `[b, ∞)`, the test form of `GelfandTriple.eq_left_of_forall_weak_initial`. -/
theorem integral_mul_deriv_eq_Ioo_of_forall_compact (hbT : b < T)
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → (∃ τ < T, ∀ t ≥ τ, η t = 0) →
      -∫ t in Ioo a T, q t * deriv η t = η a * c + ∫ t in Ioo a T, w t * η t)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηb : ∀ t, b ≤ t → η t = 0) :
    -∫ t in Ioo a b, q t * deriv η t = η a * c + ∫ t in Ioo a b, w t * η t := by
  let χ : ContDiffBump a := ⟨|T - a| + 1, |T - a| + 2, by positivity, by linarith⟩
  let θ (t : ℝ) := χ t * η t
  have hθa : θ a = η a := by
    change χ a * η a = η a
    rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le), one_mul]
  have hin (t : ℝ) (ht : t ∈ Ioo a T) : θ =ᶠ[𝓝 t] η := by
    have hi : t ∈ Metric.ball a χ.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]
      change t - a < |T - a| + 1
      linarith [le_abs_self (T - a), ht.2]
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hi] with s hs
    change χ s * η s = η s
    rw [show χ s = (1 : ℝ) from hs, one_mul]
  have hE := h θ (χ.contDiff.mul hη) χ.hasCompactSupport.mul_right
    ⟨b, hbT, fun t ht => by simp [θ, hηb t ht]⟩
  have e₁ : ∫ t in Ioo a T, q t * deriv θ t = ∫ t in Ioo a T, q t * deriv η t :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht => by simp only [(hin t ht).deriv_eq]
  have e₂ : ∫ t in Ioo a T, w t * θ t = ∫ t in Ioo a T, w t * η t :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht => by simp only [(hin t ht).self_of_nhds]
  rw [hθa, e₁, e₂] at hE
  have hd {t : ℝ} (ht : b < t) : deriv η t = 0 := by
    have hh : η =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      exact hηb r hr.le
    simpa using hh.deriv_eq
  have hsd (t : ℝ) (ht : t ∈ Ioo a T \ Ioo a b) : b ≤ t :=
    le_of_not_gt fun hb => ht.2 ⟨ht.1.1, hb⟩
  have h₁ := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume) (s := Ioo a b)
    (t := Ioo a T) (f := fun t => q t * deriv η t) measurableSet_Ioo.nullMeasurableSet
    (Ioo_subset_Ioo_right hbT.le) (by
      filter_upwards [volume.ae_ne b] with t hne ht
      simp [hd ((hsd t ht).lt_of_ne hne.symm)])
  have h₂ := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) (s := Ioo a b)
    (t := Ioo a T) (f := fun t => w t * η t) measurableSet_Ioo (Ioo_subset_Ioo_right hbT.le)
    (fun t ht => by simp [hηb t (hsd t ht)])
  rw [h₁, h₂] at hE
  exact hE

/-- **Weak derivative from compact time tests.** The same identities give the weak derivative
`q' = w` on all of `(a, T)`: a test supported in `(a, T)` vanishes at `a` and before `T`. -/
theorem hasWeakLineDeriv_of_forall_compact (hq : LocallyIntegrableOn q (Ioo a T))
    (hw : LocallyIntegrableOn w (Ioo a T))
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → (∃ τ < T, ∀ t ≥ τ, η t = 0) →
      -∫ t in Ioo a T, q t * deriv η t = η a * c + ∫ t in Ioo a T, w t * η t) :
    HasWeakLineDeriv volume ⟨Ioo a T, isOpen_Ioo⟩ q 1 w := by
  refine ⟨hq, hw, fun φ => ?_⟩
  have hs : tsupport φ ⊆ Ioo a T := φ.tsupport_subset
  have ha : φ a = 0 := image_eq_zero_of_notMem_tsupport fun hx => lt_irrefl a (hs hx).1
  have hE := h φ φ.contDiff φ.hasCompactSupport
    (exists_lt_forall_eq_zero_of_tsupport_subset φ.hasCompactSupport hs)
  rw [ha, zero_mul, zero_add] at hE
  change ∫ x in Ioo a T, deriv φ x • q x = -∫ x in Ioo a T, φ x • w x
  have e₁ : ∫ x in Ioo a T, deriv φ x • q x = ∫ x in Ioo a T, q x * deriv φ x :=
    integral_congr_ae (ae_of_all _ fun x => by simp only [smul_eq_mul]; ring)
  have e₂ : ∫ x in Ioo a T, φ x • w x = ∫ x in Ioo a T, w x * φ x :=
    integral_congr_ae (ae_of_all _ fun x => by simp only [smul_eq_mul]; ring)
  rw [e₁, e₂]
  linarith

end Scalar

/-! ### The energy identity through regularized tests -/

section TestRegularization

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} {u : ℝ → V} {F : ℝ → StrongDual ℝ V}

/-- On `[0, T]`, `|∫₀ᵗ g| ≤ ∫_{(0,T)} |g|`. -/
private theorem abs_intervalIntegral_le {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : |∫ τ in 0..t, g τ| ≤ ∫ τ in Ioo 0 T, |g τ| := by
  rw [intervalIntegral.integral_of_le ht.1]
  refine abs_integral_le_integral_abs.trans ?_
  have hst : Ioc 0 t ≤ᵐ[volume] Ioo 0 T := by
    filter_upwards [Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := T) (μ := volume)] with τ hτ hmem
    exact hτ.mpr (Ioc_subset_Ioc_right ht.2 hmem)
  exact setIntegral_mono_set hg.abs (ae_of_all _ fun _ => abs_nonneg _) hst

/-- A function integrable on `(0, T)` is interval integrable on `[0, t]`, `t ∈ [0, T]`. -/
private theorem intervalIntegrable_of_integrableOn {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) : IntervalIntegrable g volume 0 t := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2 (hg.mono_set_ae ?_)
  filter_upwards [Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := T) (μ := volume)] with τ hτ hmem
  exact hτ.mpr (Ioc_subset_Ioc_right ht.2 hmem)

/-- **Energy identity through regularized tests.** Let `u ∈ L²(0, T; V)` satisfy the weak equation
`u' = F - 𝒯 u` on tests `ι φ`, `φ ∈ D`, whose span is dense in `V`; the transport of a test is
`tr φ ∈ H`, and the time tests are smooth, compactly supported and vanish before `T`. Suppose that
bounded operators `A_k` map tests to tests (`A_k ∘ ι = ι ∘ Ac_k`), act on the pivot as self-adjoint
operators `AH_k`, turn transport into bounded operators `S_k : V → H` with
`⟪S_k v, ι (A_m v)⟫ = 0` for all `k, m`, and converge strongly to the identity with a common
bound. Then `ι ∘ u` has a representative `ũ`, continuous on `[0, T]`, with `ũ 0 = u₀` and
`‖ũ t‖² = ‖u₀‖² + 2 ∫₀ᵗ F(u)` for every `t ∈ [0, T]`. -/
theorem exists_continuousOn_energy_eq_of_testRegularization (G : GelfandTriple V H)
    (hT : 0 < T) {D : Type*} (ι : D → V) (hι : Dense (Submodule.span ℝ (range ι) : Set V))
    (tr : D → H) {u₀ : H}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hEq : ∀ φ : D, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∃ τ < T, ∀ t ≥ τ, η t = 0) →
      -(∫ t in Ioo 0 T, ⟪G.ι (u t), G.ι (ι φ)⟫ * deriv η t) =
        η 0 * ⟪u₀, G.ι (ι φ)⟫ + ∫ t in Ioo 0 T, (F t (ι φ) + ⟪G.ι (u t), tr φ⟫) * η t)
    (A : ℕ → V →L[ℝ] V) (AH : ℕ → H →L[ℝ] H) (S : ℕ → V →L[ℝ] H) (Ac : ℕ → D → D)
    (hAc : ∀ k φ, A k (ι φ) = ι (Ac k φ)) (hAH : ∀ k v, G.ι (A k v) = AH k (G.ι v))
    (hAdj : ∀ k x y, ⟪AH k x, y⟫ = ⟪x, AH k y⟫)
    (hTr : ∀ k v φ, ⟪G.ι v, tr (Ac k φ)⟫ = -⟪S k v, G.ι (ι φ)⟫)
    (hSkew : ∀ k m v, ⟪S k v, G.ι (A m v)⟫ = 0)
    {C : ℝ} (hBound : ∀ k v, ‖A k v‖ ≤ C * ‖v‖)
    (hA : ∀ v, Tendsto (fun k => A k v) atTop (𝓝 v))
    (hAH₀ : Tendsto (fun k => AH k u₀) atTop (𝓝 u₀)) :
    ∃ ũ : ℝ → H, ContinuousOn ũ (Icc 0 T) ∧
      (ũ =ᵐ[volume.restrict (Ioo 0 T)] fun t => G.ι (u t)) ∧ ũ 0 = u₀ ∧
      ∀ t ∈ Icc 0 T, ‖ũ t‖ ^ 2 = ‖u₀‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (u τ) := by
  haveI : (2 : ℝ≥0∞).HolderConjugate 2 := by infer_instance
  haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  set C' := max C 0
  have hC : ∀ k v, ‖A k v‖ ≤ C' * ‖v‖ := fun k v =>
    (hBound k v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hC₀ : 0 ≤ C' := le_max_right _ _
  let dt (k : ℕ) (t : ℝ) : StrongDual ℝ V := (F t).comp (A k) - G.j (S k (u t))
  have hdt (k : ℕ) : MemLp (dt k) 2 (volume.restrict (Ioo 0 T)) :=
    (((ContinuousLinearMap.compL ℝ V V ℝ).flip (A k)).comp_memLp' hF).sub
      ((G.j.comp (S k)).comp_memLp' hu)
  -- the regularizations satisfy the weak equation with derivative `F ∘ A_k - S_k u`
  have hTest (k : ℕ) (φ : D) : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∃ τ < T, ∀ t ≥ τ, η t = 0) →
      -∫ t in Ioo 0 T, G.jι (A k (u t)) (ι φ) * deriv η t =
        η 0 * ⟪AH k u₀, G.ι (ι φ)⟫ + ∫ t in Ioo 0 T, dt k t (ι φ) * η t := by
    intro η hη hc hEnd
    have h := hEq (Ac k φ) η hη hc hEnd
    have e₁ (t : ℝ) : ⟪G.ι (u t), G.ι (ι (Ac k φ))⟫ = G.jι (A k (u t)) (ι φ) := by
      rw [jι_apply, ← hAc, hAH, hAH, hAdj]
    have e₂ : ⟪u₀, G.ι (ι (Ac k φ))⟫ = ⟪AH k u₀, G.ι (ι φ)⟫ := by
      rw [← hAc, hAH, hAdj]
    have e₃ (t : ℝ) : F t (ι (Ac k φ)) + ⟪G.ι (u t), tr (Ac k φ)⟫ = dt k t (ι φ) := by
      rw [hTr, ← hAc]
      simp only [dt, sub_apply, ContinuousLinearMap.comp_apply, j_apply]
      ring
    simpa only [e₁, e₂, e₃] using h
  have hw (k : ℕ) : G.MemW 0 T 2 2 (fun t => A k (u t)) (dt k) := by
    refine G.memW_of_forall_hasWeakLineDeriv_apply hι one_le_two one_le_two
      ((A k).comp_memLp' hu) (hdt k) ?_
    rintro _ ⟨φ, rfl⟩
    have hq : IntegrableOn (fun t => G.jι (A k (u t)) (ι φ)) (Ioo 0 T) :=
      ((((ContinuousLinearMap.apply ℝ ℝ (ι φ)).comp G.jι).comp (A k)).comp_memLp'
        hu).integrable one_le_two
    have hw' : IntegrableOn (fun t => dt k t (ι φ)) (Ioo 0 T) :=
      ((ContinuousLinearMap.apply ℝ ℝ (ι φ)).comp_memLp' (hdt k)).integrable one_le_two
    exact hasWeakLineDeriv_of_forall_compact hq.locallyIntegrableOn hw'.locallyIntegrableOn
      (hTest k φ)
  -- continuous representatives of the regularizations and their initial values
  let U (k : ℕ) : ℝ → H := G.continuousRep 0 T (fun t => A k (u t))
  have hUc (k : ℕ) : ContinuousOn (U k) (Icc 0 T) := (hw k).continuousOn_continuousRep hT
  have hUae (k : ℕ) : U k =ᵐ[volume.restrict (Ioo 0 T)] fun t => G.ι (A k (u t)) :=
    (hw k).continuousRep_ae_eq hT
  have hU0 (k : ℕ) : U k 0 = AH k u₀ := by
    have hsub : Ioo (0 : ℝ) (T / 2) ⊆ Ioo 0 T := Ioo_subset_Ioo_right (by linarith)
    refine G.eq_left_of_forall_weak_initial (half_pos hT) hι
      ((hUc k).mono (Icc_subset_Icc_right (by linarith)))
      (ae_restrict_of_ae_restrict_of_subset hsub (hUae k))
      (IntegrableOn.mono_set ((hdt k).integrable one_le_two) hsub)
      (AH k u₀) ?_
    rintro _ ⟨φ, rfl⟩ η hη hηb
    exact integral_mul_deriv_eq_Ioo_of_forall_compact (by linarith) (hTest k φ) η hη hηb
  have hE (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖U k t‖ ^ 2 = ‖AH k u₀‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (A k (A k (u τ))) := by
    have h := (hw k).norm_continuousRep_sq_eq hT ⟨le_rfl, hT.le⟩ ht
    change ‖U k t‖ ^ 2 = ‖U k 0‖ ^ 2 + _ at h
    rw [h, hU0 k]
    congr 2
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [dt, sub_apply, ContinuousLinearMap.comp_apply, j_apply, hSkew, sub_zero]
  -- energy identities of the differences
  let B (p : ℕ × ℕ) : V →L[ℝ] V := (A p.1 - A p.2).comp (A p.1 - A p.2)
  have hdiff (k m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖U k t - U m t‖ ^ 2 =
      ‖AH k u₀ - AH m u₀‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (B (k, m) (u τ)) := by
    have hkm := (hw k).sub (hw m)
    have heq := G.eqOn_continuousRep (u := (fun t => A k (u t)) - fun t => A m (u t)) hT
      ((hUc k).sub (hUc m)) (by
        filter_upwards [hUae k, hUae m] with τ h₁ h₂
        simp [h₁, h₂])
    have h := hkm.norm_continuousRep_sq_eq hT ⟨le_rfl, hT.le⟩ ht
    rw [heq ht, heq ⟨le_rfl, hT.le⟩] at h
    simp only [Pi.sub_apply] at h
    change ‖U k t - U m t‖ ^ 2 = ‖U k 0 - U m 0‖ ^ 2 + _ at h
    rw [h, hU0, hU0]
    congr 2
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [B, dt, sub_apply, ContinuousLinearMap.comp_apply, j_apply,
      map_sub, hSkew, sub_zero]
  let c (p : ℕ × ℕ) : ℝ :=
    ‖AH p.1 u₀ - AH p.2 u₀‖ ^ 2 + 2 * ∫ τ in Ioo 0 T, |F τ (B p (u τ))|
  have hcle (k m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖U k t - U m t‖ ^ 2 ≤ c (k, m) := by
    rw [hdiff k m t ht]
    have hi : IntegrableOn (fun τ => F τ (B (k, m) (u τ))) (Ioo 0 T) :=
      integrable_dual_apply ((B (k, m)).comp_memLp' hu) hF
    have h₁ := abs_intervalIntegral_le hi ht
    have h₂ := le_abs_self (∫ τ in 0..t, F τ (B (k, m) (u τ)))
    dsimp only [c]
    linarith
  -- the bounds tend to zero
  have h₁ : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have h₂ : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have hy (x : V) : Tendsto (fun p : ℕ × ℕ => A p.1 x - A p.2 x) atTop (𝓝 0) := by
    simpa using ((hA x).comp h₁).sub ((hA x).comp h₂)
  have hBy (p : ℕ × ℕ) (x : V) : ‖B p x‖ ≤ 2 * C' * ‖A p.1 x - A p.2 x‖ := by
    change ‖A p.1 (A p.1 x - A p.2 x) - A p.2 (A p.1 x - A p.2 x)‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    linarith [hC p.1 (A p.1 x - A p.2 x), hC p.2 (A p.1 x - A p.2 x)]
  have hB (p : ℕ × ℕ) (x : V) : ‖B p x‖ ≤ (2 * C' * (2 * C')) * ‖x‖ := by
    have hd : ‖A p.1 x - A p.2 x‖ ≤ 2 * C' * ‖x‖ := by
      refine (norm_sub_le _ _).trans ?_
      linarith [hC p.1 x, hC p.2 x]
    calc ‖B p x‖ ≤ 2 * C' * ‖A p.1 x - A p.2 x‖ := hBy p x
      _ ≤ 2 * C' * (2 * C' * ‖x‖) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by ring
  have hBlim (x : V) : Tendsto (fun p => B p x) atTop (𝓝 ((0 : V →L[ℝ] V) x)) := by
    rw [zero_apply]
    have h' : Tendsto (fun p : ℕ × ℕ => 2 * C' * ‖A p.1 x - A p.2 x‖) atTop (𝓝 0) := by
      simpa using ((hy x).norm).const_mul (2 * C')
    exact squeeze_zero_norm (fun p => hBy p x) h'
  have hc : Tendsto c atTop (𝓝 0) := by
    have hI := tendsto_integral_norm_apply_sub hu hF 0 hB hBlim
    simp only [zero_apply, map_zero, sub_zero, Real.norm_eq_abs] at hI
    have hAHd : Tendsto (fun p : ℕ × ℕ => AH p.1 u₀ - AH p.2 u₀) atTop (𝓝 0) := by
      simpa using (hAH₀.comp h₁).sub (hAH₀.comp h₂)
    simpa using (hAHd.norm.pow 2).add (hI.const_mul 2)
  -- the uniform limit
  have hUC : UniformCauchySeqOn U atTop (Icc 0 T) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hc).2 (ε ^ 2) (by positivity))
    refine ⟨max N.1 N.2, fun k hk m hm t ht => ?_⟩
    have hp : c (k, m) < ε ^ 2 :=
      hN (k, m) ⟨(le_max_left _ _).trans hk, (le_max_right _ _).trans hm⟩
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le ((hcle k m t ht).trans_lt hp)
  let ũ (t : ℝ) : H := limUnder atTop fun k => U k t
  have hlim (t : ℝ) (ht : t ∈ Icc 0 T) : Tendsto (fun k => U k t) atTop (𝓝 (ũ t)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hUC.cauchySeq ht))
  refine ⟨ũ, (hUC.tendstoUniformlyOn_of_tendsto hlim).continuousOn
    (Eventually.of_forall hUc).frequently, ?_, ?_, fun t ht => ?_⟩
  · filter_upwards [ae_all_iff.2 hUae, ae_restrict_mem measurableSet_Ioo] with t ht hti
    refine tendsto_nhds_unique (hlim t (Ioo_subset_Icc_self hti)) ?_
    simp only [ht]
    exact G.ι.continuous.continuousAt.tendsto.comp (hA (u t))
  · exact tendsto_nhds_unique (hlim 0 ⟨le_rfl, hT.le⟩) (by simpa only [hU0] using hAH₀)
  · have hsrc : Tendsto (fun k => ∫ τ in 0..t, F τ (A k (A k (u τ)))) atTop
        (𝓝 (∫ τ in 0..t, F τ (u τ))) := by
      have hI := tendsto_integral_norm_apply_sub hu hF (B := fun k => (A k).comp (A k))
        (ContinuousLinearMap.id ℝ V) (C := C' * C') (fun k x => by
          calc ‖A k (A k x)‖ ≤ C' * ‖A k x‖ := hC k _
            _ ≤ C' * (C' * ‖x‖) := mul_le_mul_of_nonneg_left (hC k x) hC₀
            _ = C' * C' * ‖x‖ := by ring) (fun x => by
          have h1 : Tendsto (fun k => A k (A k x - x)) atTop (𝓝 0) :=
            squeeze_zero_norm (fun k => hC k _)
              (by simpa using ((hA x).sub_const x).norm.const_mul C')
          simpa using h1.add (hA x))
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hI)
      have hi₁ : IntegrableOn (fun τ => F τ (A k (A k (u τ)))) (Ioo 0 T) :=
        integrable_dual_apply (((A k).comp (A k)).comp_memLp' hu) hF
      have hi₂ : IntegrableOn (fun τ => F τ (u τ)) (Ioo 0 T) := integrable_dual_apply hu hF
      have e : (∫ τ in 0..t, F τ (A k (A k (u τ)))) - ∫ τ in 0..t, F τ (u τ) =
          ∫ τ in 0..t, (F τ (A k (A k (u τ))) - F τ (u τ)) :=
        (intervalIntegral.integral_sub (intervalIntegrable_of_integrableOn hi₁ ht)
          (intervalIntegrable_of_integrableOn hi₂ ht)).symm
      rw [Real.norm_eq_abs, e]
      refine (abs_intervalIntegral_le (hi₁.sub hi₂) ht).trans_eq ?_
      simp [Real.norm_eq_abs]
    have hfun : (fun k => ‖U k t‖ ^ 2) =
        fun k => ‖AH k u₀‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (A k (A k (u τ))) :=
      funext fun k => hE k t ht
    have hR : Tendsto (fun k => ‖U k t‖ ^ 2) atTop
        (𝓝 (‖u₀‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (u τ))) := by
      rw [hfun]
      exact (hAH₀.norm.pow 2).add (hsrc.const_mul 2)
    exact tendsto_nhds_unique ((hlim t ht).norm.pow 2) hR

/-- **Energy identity through regularized tests**, almost-everywhere form:
`‖u(t)‖² = ‖u₀‖² + 2 ∫₀ᵗ F(u)` for a.e. `t ∈ (0, T)`. -/
theorem ae_energy_eq_of_testRegularization (G : GelfandTriple V H)
    (hT : 0 < T) {D : Type*} (ι : D → V) (hι : Dense (Submodule.span ℝ (range ι) : Set V))
    (tr : D → H) {u₀ : H}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hEq : ∀ φ : D, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∃ τ < T, ∀ t ≥ τ, η t = 0) →
      -(∫ t in Ioo 0 T, ⟪G.ι (u t), G.ι (ι φ)⟫ * deriv η t) =
        η 0 * ⟪u₀, G.ι (ι φ)⟫ + ∫ t in Ioo 0 T, (F t (ι φ) + ⟪G.ι (u t), tr φ⟫) * η t)
    (A : ℕ → V →L[ℝ] V) (AH : ℕ → H →L[ℝ] H) (S : ℕ → V →L[ℝ] H) (Ac : ℕ → D → D)
    (hAc : ∀ k φ, A k (ι φ) = ι (Ac k φ)) (hAH : ∀ k v, G.ι (A k v) = AH k (G.ι v))
    (hAdj : ∀ k x y, ⟪AH k x, y⟫ = ⟪x, AH k y⟫)
    (hTr : ∀ k v φ, ⟪G.ι v, tr (Ac k φ)⟫ = -⟪S k v, G.ι (ι φ)⟫)
    (hSkew : ∀ k m v, ⟪S k v, G.ι (A m v)⟫ = 0)
    {C : ℝ} (hBound : ∀ k v, ‖A k v‖ ≤ C * ‖v‖)
    (hA : ∀ v, Tendsto (fun k => A k v) atTop (𝓝 v))
    (hAH₀ : Tendsto (fun k => AH k u₀) atTop (𝓝 u₀)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ‖G.ι (u t)‖ ^ 2 = ‖u₀‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (u τ) := by
  obtain ⟨ũ, -, hae, -, hE⟩ := exists_continuousOn_energy_eq_of_testRegularization G hT ι hι tr
    hu hF hEq A AH S Ac hAc hAH hAdj hTr hSkew hBound hA hAH₀
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hti
  rw [← ht, hE t (Ioo_subset_Icc_self hti)]

end TestRegularization

end GelfandTriple

end PDEResLib
