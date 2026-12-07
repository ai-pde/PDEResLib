import PDEResearchLib.ConvexIntegration.Flow.TwoTime

/-!
# Inverse flow maps as smooth families of volume-preserving diffeomorphisms

From a two-time flow `X` of a divergence-free field `u` (`Torus.IsTwoTimeFlow`, constructed in
`Flow/TwoTime.lean`) we obtain, for every base time `s`, the **inverse flow map**

  `Φ(t) = X(s; t, ·)`,   `Φ(t)⁻¹ = X(t; s, ·)`,

as a smooth family `IsTwoTimeFlow.inverseFlow s : SFlow (Fin d)` (equation (53) of
Modena–Székelyhidi 2019, with `tᵢ = s`), and prove:

* `IsTwoTimeFlow.transport` — `∂ₜΦ + DΦ u = 0`: `Φ` is transported by `u`;
* `IsTwoTimeFlow.inverseFlow_self` — `Φ(s) = id`;
* `IsTwoTimeFlow.exists_normD_le_two` — uniformly in base times in a compact interval, `DΦ(t)` and
  `DΦ(t)⁻¹` are bounded by `2` for `|t − s| ≤ ε` (the choice of the time scale `τ` in (71a)).
-/

open MeasureTheory Set Filter Topology ConvexIntegration
open scoped ENNReal ContDiff

namespace Torus

namespace IsTwoTimeFlow

variable {d : ℕ} {u : ℝ → (Fin d → ℝ) → Fin d → ℝ} {X : ℝ → ℝ → (Fin d → ℝ) → Fin d → ℝ}
  (hX : IsTwoTimeFlow u X)
include hX

/-- `X s t` is smooth. -/
theorem contDiff_slice (s t : ℝ) : ContDiff ℝ ∞ (X s t) :=
  hX.contDiff.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-- The diffeomorphism `X(s; t, ·)` of the torus, with inverse `X(t; s, ·)`. -/
def sdiff (s t : ℝ) : SDiff (Fin d) where
  toFun := X s t
  invFun := X t s
  left_inv x := by rw [hX.cocycle, hX.self]
  right_inv y := by rw [hX.cocycle, hX.self]
  contDiff_toFun := hX.contDiff_slice s t
  contDiff_invFun := hX.contDiff_slice t s
  toFun_add_latticePt := hX.add_latticePt s t
  abs_det_fderiv := hX.abs_det_fderiv s t

/-- `hX.sdiff s t x` equals `X s t x`. -/
@[simp] theorem sdiff_apply (s t : ℝ) (x : Fin d → ℝ) : hX.sdiff s t x = X s t x := rfl

/-- `(hX.sdiff s t).invFun` equals `X t s`. -/
@[simp] theorem sdiff_invFun (s t : ℝ) : (hX.sdiff s t).invFun = X t s := rfl

/-- `(hX.sdiff s t).normDinv` equals `(hX.sdiff t s).normD`. -/
theorem normDinv_sdiff (s t : ℝ) : (hX.sdiff s t).normDinv = (hX.sdiff t s).normD := rfl

/-- The **inverse flow map** with base time `s`: `Φ(t) = X(s; t, ·)`. -/
def inverseFlow (s : ℝ) : SFlow (Fin d) where
  toFun t := hX.sdiff s t
  contDiff_toFun := hX.contDiff.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
  contDiff_invFun := hX.contDiff.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))

/-- `hX.inverseFlow s t x` equals `X s t x`. -/
@[simp] theorem inverseFlow_apply (s t : ℝ) (x : Fin d → ℝ) : hX.inverseFlow s t x = X s t x :=
  rfl

/-- `hX.inverseFlow s s x` equals `x`. -/
theorem inverseFlow_self (s : ℝ) (x : Fin d → ℝ) : hX.inverseFlow s s x = x := hX.self s x

/-- The joint derivative of `(r, y) ↦ X(s; r, y)`. -/
theorem differentiable_uncurry (s : ℝ) :
    Differentiable ℝ fun p : ℝ × (Fin d → ℝ) => X s p.1 p.2 :=
  ((hX.inverseFlow s).contDiff_uncurry).differentiable (by simp)

/-- **The inverse flow map is transported by `u`**: `∂ₜ X(s; t, x) + D_x X(s; t, x) u(t, x) = 0`. -/
theorem transport (s t : ℝ) (x : Fin d → ℝ) :
    dt (fun t x => X s t x) t x + fderiv ℝ (X s t) x (u t x) = 0 := by
  set G : ℝ × (Fin d → ℝ) → Fin d → ℝ := fun p => X s p.1 p.2 with hG
  have hGd : HasFDerivAt G (fderiv ℝ G (t, x)) (t, x) := (hX.differentiable_uncurry s (t, x)).hasFDerivAt
  -- along the trajectory `r ↦ (r, X(r; t, x))` the map `G` is constant
  have hc0 : HasDerivAt (fun r : ℝ => ((r, X r t x) : ℝ × (Fin d → ℝ)))
      ((1 : ℝ), u t (X t t x)) t := (hasDerivAt_id t).prodMk (hX.hasDerivAt t t x)
  have h1 := ((hX.differentiable_uncurry s (t, X t t x)).hasFDerivAt).comp_hasDerivAt t hc0
  rw [hX.self] at h1
  have hconst : (G ∘ fun r : ℝ => ((r, X r t x) : ℝ × (Fin d → ℝ))) = fun _ => X s t x := by
    funext r; simp [hG, hX.cocycle]
  rw [hconst] at h1
  have h0 : fderiv ℝ G (t, x) ((1 : ℝ), u t x) = 0 := ((hasDerivAt_const t (X s t x)).unique h1).symm
  -- the two partial derivatives
  have hdt : dt (fun t x => X s t x) t x = fderiv ℝ G (t, x) ((1 : ℝ), (0 : Fin d → ℝ)) := by
    have h2 : HasDerivAt (fun r : ℝ => ((r, x) : ℝ × (Fin d → ℝ))) ((1 : ℝ), (0 : Fin d → ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (hGd.comp_hasDerivAt t h2).deriv
  have hdx : fderiv ℝ (X s t) x (u t x) = fderiv ℝ G (t, x) ((0 : ℝ), u t x) :=
    SFlow.fderiv_slice_apply (θ := fun r y => X s r y) (hX.differentiable_uncurry s) t x (u t x)
  rw [hdt, hdx, ← map_add]
  simpa using h0

/-- The transport property in the form used by `SFlow.dt_add_div_comp`. -/
theorem inverseFlow_transport (s t : ℝ) (x : Fin d → ℝ) :
    dt (fun t x => hX.inverseFlow s t x) t x + fderiv ℝ (hX.inverseFlow s t) x (u t x) = 0 :=
  hX.transport s t x

/-- `(s, t, x) ↦ D_x X(s; t, x)` is continuous. -/
theorem continuous_fderiv :
    Continuous fun p : ℝ × ℝ × (Fin d → ℝ) => fderiv ℝ (X p.1 p.2.1) p.2.2 := by
  set G : ℝ × ℝ × (Fin d → ℝ) → Fin d → ℝ := fun p => X p.1 p.2.1 p.2.2 with hG
  have hd : Differentiable ℝ G := hX.contDiff.differentiable (by simp)
  have e : (fun p : ℝ × ℝ × (Fin d → ℝ) => fderiv ℝ (X p.1 p.2.1) p.2.2)
      = fun p => (fderiv ℝ G p).comp
          ((ContinuousLinearMap.inr ℝ ℝ (ℝ × (Fin d → ℝ))).comp
            (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))) := by
    funext p
    have hemb : HasFDerivAt (fun y : Fin d → ℝ => ((p.1, p.2.1, y) : ℝ × ℝ × (Fin d → ℝ)))
        ((ContinuousLinearMap.inr ℝ ℝ (ℝ × (Fin d → ℝ))).comp
          (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))) p.2.2 := by
      have h := (hasFDerivAt_const p.1 p.2.2).prodMk
        ((hasFDerivAt_const p.2.1 p.2.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2.2))
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp
    have h := ((hd (p.1, p.2.1, p.2.2)).hasFDerivAt).comp p.2.2 hemb
    exact h.fderiv
  rw [e]
  exact ((hX.contDiff.continuous_fderiv (by simp))).clm_comp continuous_const

/-- **Uniform bounds near the base time** (the choice of `τ` in (71a)): for base times and times in
a compact interval, `‖DΦ(t)‖_{C⁰} ≤ 2` and `‖DΦ(t)⁻¹‖_{C⁰} ≤ 2` as soon as `|t − s| ≤ ε`. -/
theorem exists_normD_le_two (a b : ℝ) :
    ∃ ε > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |t - s| ≤ ε →
      (hX.sdiff s t).normD ≤ 2 ∧ (hX.sdiff s t).normDinv ≤ 2 := by
  set D : ℝ × ℝ × (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    fun p => fderiv ℝ (X p.1 p.2.1) p.2.2 with hD
  set K : Set (ℝ × ℝ × (Fin d → ℝ)) := Icc a b ×ˢ Icc a b ×ˢ Icc (0 : Fin d → ℝ) 1 with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hu := hKc.uniformContinuousOn_of_continuous hX.continuous_fderiv.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, h⟩ := hu 1 one_pos
  have hDid : ∀ s x, D (s, s, x) = ContinuousLinearMap.id ℝ (Fin d → ℝ) := fun s x => by
    simp only [hD]
    have : X s s = id := funext (hX.self s)
    rw [this, fderiv_id]
  -- the pointwise bound, for `x` in the closed cube and then everywhere
  have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |t - s| < δ → ∀ x, ‖D (s, t, x)‖ ≤ 2 := by
    intro s hs t ht hts x
    have hper : D (s, t, x) = D (s, t, fract x) := by
      simp only [hD]
      exact ((hX.sdiff s t).isPeriodic_fderiv.apply_fract x).symm
    rw [hper]
    have hx : fract x ∈ Icc (0 : Fin d → ℝ) 1 := cube_subset_Icc (fract_mem_cube x)
    have hdist : dist ((s, t, fract x) : ℝ × ℝ × (Fin d → ℝ)) (s, s, fract x) < δ := by
      simpa [Prod.dist_eq, Real.dist_eq] using hts
    have h1 : dist (D (s, t, fract x)) (D (s, s, fract x)) < 1 :=
      h _ ⟨hs, ht, hx⟩ _ ⟨hs, hs, hx⟩ hdist
    rw [hDid, dist_eq_norm] at h1
    calc ‖D (s, t, fract x)‖
        = ‖(D (s, t, fract x) - ContinuousLinearMap.id ℝ (Fin d → ℝ))
            + ContinuousLinearMap.id ℝ (Fin d → ℝ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖D (s, t, fract x) - ContinuousLinearMap.id ℝ (Fin d → ℝ)‖
            + ‖ContinuousLinearMap.id ℝ (Fin d → ℝ)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add h1.le ContinuousLinearMap.norm_id_le
      _ = 2 := by norm_num
  refine ⟨δ / 2, half_pos hδ, fun s hs t ht hts => ⟨?_, ?_⟩⟩
  · exact supNorm_le (by norm_num) fun x => key s hs t ht (by linarith) x
  · rw [normDinv_sdiff]
    refine supNorm_le (by norm_num) fun x => key t ht s hs ?_ x
    rw [abs_sub_comm]; linarith

end IsTwoTimeFlow

end Torus
