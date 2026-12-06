import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The weak maximum principle with `limsup` boundary conditions

On a real finite-dimensional inner product space `F` (`F ≠ 0`):

* `iteratedFDeriv_two_eq_deriv_deriv_line` — `D²f(p)(e, e) = (d/dt)² f(p + t e)|_{t=0}`;
* `IsLocalMax.laplacian_nonpos` — the second-derivative test `Δv(p) ≤ 0` at a local maximum;
* `laplacian_norm_sq` — `Δ‖x‖² = 2 dim F`;
* `le_zero_of_harmonicOnNhd_of_limsup` — **weak maximum principle**: if `w` is harmonic in the
  bounded open set `U` and `limsup_{x → y, x ∈ U} w(x) ≤ 0` at every `y ∈ ∂U`, then `w ≤ 0` in `U`.

No continuity up to the boundary is assumed: the boundary condition is a `limsup`, which is what
comparisons with Poisson integrals of `L²` data give (`Θ` has no pointwise boundary values).
Proof: `v = w + ε‖x‖²` has `Δv > 0`, hence no interior maximum; the superlevel set
`{v ≥ c}` (`c` above the boundary `limsup` of `v`) has compact closure inside `U`.
-/

open Filter Topology InnerProductSpace
open scoped Laplacian

noncomputable section

namespace CaffarelliVasseur2010

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- `D²f(p)(e, e)` is the second derivative of `f` along the line `t ↦ p + t e`. -/
theorem iteratedFDeriv_two_eq_deriv_deriv_line {f : F → ℝ} {p : F} (hf : ContDiffAt ℝ 2 f p)
    (e : F) : iteratedFDeriv ℝ 2 f p ![e, e] = deriv (deriv fun t : ℝ => f (p + t • e)) 0 := by
  have hline : ∀ s : ℝ, HasDerivAt (fun t : ℝ => p + t • e) e s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const e).const_add p
  have hc : Tendsto (fun t : ℝ => p + t • e) (𝓝 0) (𝓝 p) := by
    have h := (by fun_prop : Continuous fun t : ℝ => p + t • e).tendsto 0
    rwa [zero_smul, add_zero] at h
  have hdiff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (p + s • e) :=
    hc.eventually ((hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp))
  have hd1 : deriv (fun t : ℝ => f (p + t • e)) =ᶠ[𝓝 0] fun s => fderiv ℝ f (p + s • e) e := by
    filter_upwards [hdiff] with s hs
    exact (hs.hasFDerivAt.comp_hasDerivAt s (hline s)).deriv
  rw [hd1.deriv_eq, iteratedFDeriv_two_apply]
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ f (p + s • e)) (fderiv ℝ (fderiv ℝ f) p e) 0 := by
    have h := (show HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) (p + (0 : ℝ) • e) by
      simpa using hf'.hasFDerivAt).comp_hasDerivAt (0 : ℝ) (hline 0)
    exact h
  have h2 := h1.clm_apply (hasDerivAt_const (0 : ℝ) e)
  simp only [map_zero, add_zero] at h2
  rw [h2.deriv]
  simp

/-- One-dimensional second-derivative test. -/
theorem deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ 2 g t)
    (hmax : IsLocalMax g t) : deriv (deriv g) t ≤ 0 := by
  have hd : deriv g t = 0 := hmax.deriv_eq_zero
  refine le_of_not_gt fun hpos => ?_
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hd hg.continuousAt
  have hev : g =ᶠ[𝓝 t] fun _ => g t := by
    filter_upwards [hmax, hmin] with x h1 h2
    exact le_antisymm h1 h2
  have : deriv g =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [hev.eventually_nhds] with x hx
    rw [(show g =ᶠ[𝓝 x] fun _ => g t from hx).deriv_eq]; simp
  rw [this.deriv_eq] at hpos
  simp at hpos

/-- **Second-derivative test**: `Δv(p) ≤ 0` at a local maximum of a `C²` function. -/
theorem IsLocalMax.laplacian_nonpos {v : F → ℝ} {p : F} (hv : ContDiffAt ℝ 2 v p)
    (hmax : IsLocalMax v p) : Δ v p ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_nonpos fun i _ => ?_
  set e := stdOrthonormalBasis ℝ F i
  rw [iteratedFDeriv_two_eq_deriv_deriv_line hv]
  have hc : Tendsto (fun t : ℝ => p + t • e) (𝓝 0) (𝓝 p) := by
    have h := (by fun_prop : Continuous fun t : ℝ => p + t • e).tendsto 0
    rwa [zero_smul, add_zero] at h
  refine deriv_deriv_nonpos_of_isLocalMax ?_ ?_
  · have hl : ContDiffAt ℝ 2 (fun t : ℝ => p + t • e) 0 := by fun_prop
    exact (show ContDiffAt ℝ 2 v (p + (0 : ℝ) • e) by simpa using hv).comp (0 : ℝ) hl
  · exact (hc.eventually hmax).mono fun t ht => by simpa using ht

/-- `Δ‖x‖² = 2 dim F`. -/
theorem laplacian_norm_sq (x : F) : Δ (fun y : F => ‖y‖ ^ 2) x = 2 * Module.finrank ℝ F := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hsmooth : ContDiffAt ℝ 2 (fun y : F => ‖y‖ ^ 2) x := (contDiff_norm_sq ℝ).contDiffAt
  have hline : ∀ i, iteratedFDeriv ℝ 2 (fun y : F => ‖y‖ ^ 2) x
      ![stdOrthonormalBasis ℝ F i, stdOrthonormalBasis ℝ F i] = 2 := by
    intro i
    set e := stdOrthonormalBasis ℝ F i
    have he : ‖e‖ = 1 := (stdOrthonormalBasis ℝ F).orthonormal.1 i
    rw [iteratedFDeriv_two_eq_deriv_deriv_line hsmooth]
    have hg : (fun t : ℝ => ‖x + t • e‖ ^ 2) = fun t => ‖x‖ ^ 2 + 2 * inner ℝ x e * t + t ^ 2 := by
      funext t
      rw [norm_add_sq_real, norm_smul, inner_smul_right, he, Real.norm_eq_abs, mul_one, sq_abs]
      ring
    have hd : deriv (fun t : ℝ => ‖x‖ ^ 2 + 2 * inner ℝ x e * t + t ^ 2) =
        fun t => 2 * inner ℝ x e + 2 * t := by
      funext t
      have h : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + 2 * inner ℝ x e * t + t ^ 2)
          (2 * inner ℝ x e * 1 + ((2 : ℕ) : ℝ) * t ^ (2 - 1)) t :=
        HasDerivAt.add (HasDerivAt.const_add _ ((hasDerivAt_id' t).const_mul _)) (hasDerivAt_pow 2 t)
      rw [h.deriv]; push_cast; ring
    rw [hg, hd]
    have := ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * inner ℝ x e)
    simp only [id, mul_one] at this
    exact this.deriv
  simp_rw [hline]
  simp [mul_comm]

/-- **Weak maximum principle, `limsup` form**: if `w` is harmonic in the bounded open set `U`
and `limsup w ≤ 0` at each boundary point (`∀ ε > 0, w ≤ ε` near `y` in `U`), then `w ≤ 0` in
`U`. -/
theorem le_zero_of_harmonicOnNhd_of_limsup [Nontrivial F] {U : Set F} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {w : F → ℝ} (hw : HarmonicOnNhd w U)
    (hbd : ∀ y ∈ frontier U, ∀ ε > 0, ∀ᶠ x in 𝓝[U] y, w x ≤ ε) : ∀ x ∈ U, w x ≤ 0 := by
  intro x₀ hx₀
  by_contra hneg
  push Not at hneg
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  set c := w x₀
  set ε := c / (2 * (1 + R ^ 2)) with hε
  have hε0 : 0 < ε := by positivity
  have hεR : ε * (1 + R ^ 2) = c / 2 := by rw [hε]; field_simp
  set v : F → ℝ := fun x => w x + ε * ‖x‖ ^ 2 with hv
  have hvU : ∀ x ∈ U, v x ≤ w x + ε * R ^ 2 := fun x hx => by
    have : ‖x‖ ≤ R := by simpa using hR hx
    have : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    simp only [hv]; nlinarith
  set A := {x | x ∈ U ∧ c ≤ v x}
  have hx₀A : x₀ ∈ A := ⟨hx₀, by simp only [hv, c]; nlinarith [sq_nonneg ‖x₀‖]⟩
  -- the closure of `A` stays inside `U`
  have hclA : closure A ⊆ U := by
    intro y hy
    by_contra hyU
    have hyfr : y ∈ frontier U := by
      rw [hU.frontier_eq]
      exact ⟨closure_mono (fun x hx => hx.1) hy, hyU⟩
    have hev := hbd y hyfr ε hε0
    have hfreq : ∃ᶠ x in 𝓝[U] y, x ∈ A := by
      rw [mem_closure_iff_frequently] at hy
      rw [Filter.Frequently, eventually_nhdsWithin_iff]
      intro h
      exact hy (h.mono fun x hx hxA => hx hxA.1 hxA)
    obtain ⟨x, hxw, hxA⟩ := (hev.and_frequently hfreq).exists
    have := hvU x hxA.1
    have : c ≤ ε + ε * R ^ 2 := by linarith [hxA.2]
    linarith
  have hcont : ContinuousOn v U :=
    hw.continuousOn.add (continuousOn_const.mul (continuous_norm.pow 2).continuousOn)
  have hcpt : IsCompact (closure A) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (hb.subset hclA)
  obtain ⟨p, hpA, hpmax⟩ :=
    hcpt.exists_isMaxOn ⟨x₀, subset_closure hx₀A⟩ (hcont.mono hclA)
  have hpU := hclA hpA
  have hcp : c ≤ v p := (hx₀A.2).trans (hpmax (subset_closure hx₀A))
  have hlocmax : IsLocalMax v p := by
    filter_upwards [hU.mem_nhds hpU] with x hxU
    by_cases hxA : c ≤ v x
    · exact hpmax (subset_closure ⟨hxU, hxA⟩)
    · exact (lt_of_not_ge hxA).le.trans hcp
  have hsm : ContDiffAt ℝ 2 v p :=
    (hw p hpU).1.add (contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt)
  have hlap : Δ v p = 2 * ε * Module.finrank ℝ F := by
    have h1 : Δ v p = Δ w p + Δ (fun x : F => ε * ‖x‖ ^ 2) p :=
      ContDiffAt.laplacian_add (hw p hpU).1 (contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt)
    have h2 : Δ (fun x : F => ε * ‖x‖ ^ 2) p = ε * (2 * Module.finrank ℝ F) := by
      rw [show (fun x : F => ε * ‖x‖ ^ 2) = ε • fun x : F => ‖x‖ ^ 2 from rfl,
        laplacian_smul ε (contDiff_norm_sq ℝ).contDiffAt, laplacian_norm_sq]
      rfl
    rw [h1, h2, (hw p hpU).2.self_of_nhds]
    simp only [Pi.zero_apply]; ring
  have hpos : 0 < Δ v p := by
    rw [hlap]
    have : 0 < Module.finrank ℝ F := Module.finrank_pos
    positivity
  exact absurd (IsLocalMax.laplacian_nonpos hsm hlocmax) (not_le.2 hpos)

end CaffarelliVasseur2010
