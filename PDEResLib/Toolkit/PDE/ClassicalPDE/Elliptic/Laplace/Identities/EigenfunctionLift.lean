import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Harmonic.Analyticity
import PDEResLib.Toolkit.Calculus.SpaceTime.ProductSliceSecondDerivatives
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Interior bounds for `Δg = σ g` through a harmonic lift

Let `E` be a finite-dimensional real inner product space of dimension `n`, `Δ` Mathlib's
Laplacian, and `g ∈ C²(B₁)` a solution of `Δg = σ g` on the unit ball `B₁ ⊆ E` (`σ = 1`: `Δg = g`;
`σ = −1`: `Δg = −g`, the Helmholtz/eigenfunction case, for which `g²` is **not** subharmonic). If
`φ : ℝ → ℝ` solves `φ'' = −σ φ` (`φ = cos` for `σ = 1`, `φ = cosh` for `σ = −1`), then the
**lift** `u(y, t) = g(y) φ(t)` on the `ℓ²`-product `E ×₂ ℝ = WithLp 2 (E × ℝ)` is harmonic on the
cylinder `B₁ × ℝ`. Hence `u²` is subharmonic and the sub-mean-value inequality, together with
Fubini on `E ×₂ ℝ ≅ E × ℝ`, gives an interior `L^∞`–`L²` bound for `g`; the Cauchy estimates for
`u`, restricted to the slice `t = 0`, bound every derivative of `g`.

## Main results

* `PDEResLib.Laplace.EigenfunctionLift.lift`: the lift `u(y,t) = g(y) φ(t)`;
  `laplacian_lift`: `Δu(y,t) = Δg(y) φ(t) + g(y) φ''(t)`; `laplacian_lift_eq_zero`: the lift is
  harmonic on the cylinder over `Ω` when `Δg = σ g` on `Ω` and `φ'' = −σ φ`.
* `PDEResLib.Laplace.EigenfunctionLift.sq_le_integral_mul`: **the interior `L^∞`–`L²` bound**
  `g(x)² ≤ |B_r|⁻¹ (∫_{B₁} g²) (∫_{−r}^{r} φ²)` whenever `B̄(x, r) ⊆ B₁`, `|B_r|` the volume of a
  ball of radius `r` in `E ×₂ ℝ`; `abs_le_of_laplacian_eq_self`,
  `abs_le_of_laplacian_eq_neg_self`: the cases `Δg = ±g` on `B̄_{5/8}`.
* `PDEResLib.Laplace.EigenfunctionLift.norm_iteratedFDeriv_le`: **bounds for all derivatives**
  `‖D^k g(x)‖ ≤ ((n+1) · 8(ℓ+1))^ℓ · M_φ √(K_φ ∫_{B₁} g²)` on `B̄_{1/2}` for `k ≤ ℓ`.

## Implementation notes

The Laplacian of the lift is computed in the orthonormal basis of `E ×₂ ℝ` obtained from
`stdOrthonormalBasis ℝ E` and the unit vector of `ℝ` (`OrthonormalBasis.prod`), through the
slice formulas of `Calculus/SpaceTime/ProductSliceSecondDerivatives.lean`. Fubini uses that
`WithLp.ofLp : E ×₂ ℝ → E × ℝ` is measure preserving (`WithLp.volume_preserving_ofLp`).
-/

open MeasureTheory Set InnerProductSpace Module
open scoped Laplacian ContDiff

noncomputable section

namespace PDEResLib.Laplace.EigenfunctionLift

variable {E : Type*}

/-! ### The lift `u(y,t) = g(y) φ(t)` -/

/-- The lift `u(y,t) = g(y) φ(t)` of `g : E → ℝ` to the `ℓ²`-product `E ×₂ ℝ`. -/
def lift (g : E → ℝ) (φ : ℝ → ℝ) (p : WithLp 2 (E × ℝ)) : ℝ :=
  g (WithLp.ofLp p).1 * φ (WithLp.ofLp p).2

/-- The same product function on the plain product `E × ℝ`. -/
def prodFun (g : E → ℝ) (φ : ℝ → ℝ) (q : E × ℝ) : ℝ := g q.1 * φ q.2

/-- `lift g φ (WithLp.toLp 2 (x, t))` equals `g x * φ t`. -/
theorem lift_toLp (g : E → ℝ) (φ : ℝ → ℝ) (x : E) (t : ℝ) :
    lift g φ (WithLp.toLp 2 (x, t)) = g x * φ t := rfl

/-- The cylinder `{(y,t) : y ∈ Ω}` over `Ω` in `E ×₂ ℝ`. -/
def cylinder (Ω : Set E) : Set (WithLp 2 (E × ℝ)) := {p | (WithLp.ofLp p).1 ∈ Ω}

/-- `p` belongs to `cylinder Ω` if and only if `(WithLp.ofLp p).1` belongs to `Ω`. -/
theorem mem_cylinder {Ω : Set E} {p : WithLp 2 (E × ℝ)} :
    p ∈ cylinder Ω ↔ (WithLp.ofLp p).1 ∈ Ω :=
  Iff.rfl

/-- The product set `Ω × I` seen inside `E ×₂ ℝ`. -/
def prodSet (Ω : Set E) (I : Set ℝ) : Set (WithLp 2 (E × ℝ)) := WithLp.ofLp ⁻¹' (Ω ×ˢ I)

/-- `p` belongs to `prodSet Ω I` if and only if `(WithLp.ofLp p).1` belongs to `Ω` and
`(WithLp.ofLp p).2` belongs to `I`. -/
theorem mem_prodSet {Ω : Set E} {I : Set ℝ} {p : WithLp 2 (E × ℝ)} :
    p ∈ prodSet Ω I ↔ (WithLp.ofLp p).1 ∈ Ω ∧ (WithLp.ofLp p).2 ∈ I := Iff.rfl

/-- If `Ω ⊆ Ω'` and `I ⊆ I'`, then `prodSet Ω I` is contained in `prodSet Ω' I'`. -/
theorem prodSet_mono {Ω Ω' : Set E} {I I' : Set ℝ} (hΩ : Ω ⊆ Ω') (hI : I ⊆ I') :
    prodSet Ω I ⊆ prodSet Ω' I' := fun _ hp ↦ ⟨hΩ hp.1, hI hp.2⟩

/-- `prodSet Ω I` is contained in `cylinder Ω`. -/
theorem prodSet_subset_cylinder (Ω : Set E) (I : Set ℝ) : prodSet Ω I ⊆ cylinder Ω :=
  fun _ hp ↦ hp.1

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- `prodFun g φ` equals `lift g φ ∘ (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm`. -/
theorem prodFun_eq_comp [NormedSpace ℝ E] (g : E → ℝ) (φ : ℝ → ℝ) :
    prodFun g φ = lift g φ ∘ (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm := rfl

omit [InnerProductSpace ℝ E] in
/-- `lift g φ` equals `prodFun g φ ∘ (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ)`. -/
theorem lift_eq_comp [NormedSpace ℝ E] (g : E → ℝ) (φ : ℝ → ℝ) :
    lift g φ = prodFun g φ ∘ (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ) := rfl

omit [InnerProductSpace ℝ E] in
/-- If `g` is of differentiability order `k` at `x` and `φ` is of differentiability order `k`,
then `prodFun g φ` is of differentiability order `k` at `(x, t)`. -/
theorem contDiffAt_prodFun [NormedSpace ℝ E]
    {g : E → ℝ} {φ : ℝ → ℝ} {k : WithTop ℕ∞} {x : E} {t : ℝ}
    (hg : ContDiffAt ℝ k g x) (hφ : ContDiff ℝ k φ) : ContDiffAt ℝ k (prodFun g φ) (x, t) :=
  (hg.comp (x, t) contDiffAt_fst).mul (hφ.contDiffAt.comp (x, t) contDiffAt_snd)

omit [InnerProductSpace ℝ E] in
/-- If `Ω` is open, then `cylinder Ω` is open. -/
theorem isOpen_cylinder [NormedSpace ℝ E] {Ω : Set E} (hΩ : IsOpen Ω) : IsOpen (cylinder Ω) :=
  hΩ.preimage (continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).continuous)

omit [InnerProductSpace ℝ E] in
/-- Assume `g` is of differentiability order `k` at `(WithLp.ofLp p).1` and `φ` is of
differentiability order `k`. Then `lift g φ` is of differentiability order `k` at `p`. -/
theorem contDiffAt_lift [NormedSpace ℝ E]
    {g : E → ℝ} {φ : ℝ → ℝ} {k : WithTop ℕ∞} {p : WithLp 2 (E × ℝ)}
    (hg : ContDiffAt ℝ k g (WithLp.ofLp p).1) (hφ : ContDiff ℝ k φ) :
    ContDiffAt ℝ k (lift g φ) p := by
  rw [lift_eq_comp]
  exact (contDiffAt_prodFun hg hφ).comp p
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).contDiff.contDiffAt

/-- Assume `Ω` is open, `g` is of differentiability order `k` on `Ω`, and `φ` is of
differentiability order `k`. Then `lift g φ` is of differentiability order `k` on `cylinder Ω`. -/
theorem contDiffOn_lift {g : E → ℝ} {φ : ℝ → ℝ} {k : WithTop ℕ∞} {Ω : Set E}
    (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ k g Ω) (hφ : ContDiff ℝ k φ) :
    ContDiffOn ℝ k (lift g φ) (cylinder Ω) := fun _p hp ↦
  (contDiffAt_lift (hg.contDiffAt (hΩ.mem_nhds hp)) hφ).contDiffWithinAt

/-! ### The Laplacian of the lift -/

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- `iteratedFDeriv ℝ 2 (lift g φ) (WithLp.toLp 2 q) ![WithLp.toLp 2 a, WithLp.toLp 2 a]` equals
`iteratedFDeriv ℝ 2 (prodFun g φ) q ![a, a]`. -/
theorem iteratedFDeriv_two_lift [NormedSpace ℝ E] (g : E → ℝ) (φ : ℝ → ℝ) (q a : E × ℝ) :
    iteratedFDeriv ℝ 2 (lift g φ) (WithLp.toLp 2 q) ![WithLp.toLp 2 a, WithLp.toLp 2 a] =
      iteratedFDeriv ℝ 2 (prodFun g φ) q ![a, a] := by
  set L := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm with hL
  have h := L.iteratedFDerivWithin_comp_right (lift g φ) uniqueDiffOn_univ (x := q)
    (mem_univ _) 2
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  rw [prodFun_eq_comp, h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hpt : L q = WithLp.toLp 2 q := rfl
  rw [hpt]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- **Laplacian of the lift**: `Δu(x,t) = Δg(x) φ(t) + g(x) φ''(t)` for `u(y,t) = g(y) φ(t)`. -/
theorem laplacian_lift_toLp {g : E → ℝ} {φ : ℝ → ℝ} {x : E} {t : ℝ}
    (hg : ContDiffAt ℝ 2 g x) (hφ : ContDiff ℝ 2 φ) :
    Δ (lift g φ) (WithLp.toLp 2 (x, t)) = Δ g x * φ t + g x * deriv (deriv φ) t := by
  have hG : ContDiffAt ℝ 2 (prodFun g φ) (x, t) := contDiffAt_prodFun hg hφ
  set e := stdOrthonormalBasis ℝ E with he
  set b := e.prod (OrthonormalBasis.singleton Unit ℝ) with hb
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (lift g φ) b) _,
    Fintype.sum_sum_type]
  have h1 : ∀ i, iteratedFDeriv ℝ 2 (lift g φ) (WithLp.toLp 2 (x, t))
      ![b (Sum.inl i), b (Sum.inl i)] =
      iteratedFDeriv ℝ 2 (prodFun g φ) (x, t) ![(e i, 0), (e i, 0)] := by
    intro i
    have : b (Sum.inl i) = WithLp.toLp 2 (e i, 0) := by
      rw [hb, OrthonormalBasis.prod_apply]; rfl
    rw [this]
    exact iteratedFDeriv_two_lift g φ (x, t) (e i, 0)
  have h2 : iteratedFDeriv ℝ 2 (lift g φ) (WithLp.toLp 2 (x, t))
      ![b (Sum.inr ()), b (Sum.inr ())] =
      iteratedFDeriv ℝ 2 (prodFun g φ) (x, t) ![((0 : E), (1 : ℝ)), (0, 1)] := by
    have : b (Sum.inr ()) = WithLp.toLp 2 ((0 : E), (1 : ℝ)) := by
      rw [hb, OrthonormalBasis.prod_apply]
      simp
    rw [this]
    exact iteratedFDeriv_two_lift g φ (x, t) (0, 1)
  simp only [h1, h2, Fintype.sum_unique]
  rw [← ProductSlice.laplacian_spaceSlice hG e, ← ProductSlice.deriv_deriv_timeSlice hG]
  have hsp : (fun y ↦ prodFun g φ (y, t)) = φ t • g := by
    funext y; simp [prodFun, mul_comm]
  have htm : (fun s ↦ prodFun g φ (x, s)) = fun s ↦ g x * φ s := rfl
  rw [hsp, laplacian_smul (φ t) hg, htm, deriv_const_mul_field', deriv_const_mul_field']
  simp [mul_comm]

/-- Laplacian of the lift at an arbitrary point `p = (y, t)` of `E ×₂ ℝ`. -/
theorem laplacian_lift {g : E → ℝ} {φ : ℝ → ℝ} {p : WithLp 2 (E × ℝ)}
    (hg : ContDiffAt ℝ 2 g (WithLp.ofLp p).1) (hφ : ContDiff ℝ 2 φ) :
    Δ (lift g φ) p =
      Δ g (WithLp.ofLp p).1 * φ (WithLp.ofLp p).2 +
        g (WithLp.ofLp p).1 * deriv (deriv φ) (WithLp.ofLp p).2 := by
  obtain ⟨⟨x, t⟩⟩ := p
  exact laplacian_lift_toLp hg hφ

/-- **The lift is harmonic**: if `Δg = σ g` on the open set `Ω` and `φ'' = −σ φ`, then the
Laplacian of `u(y,t) = g(y) φ(t)` vanishes on the cylinder over `Ω`. -/
theorem laplacian_lift_eq_zero {g : E → ℝ} {φ : ℝ → ℝ} {σ : ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω) (hpde : ∀ x ∈ Ω, Δ g x = σ * g x)
    (hφ : ContDiff ℝ 2 φ) (hφ'' : ∀ t, deriv (deriv φ) t = -σ * φ t) :
    ∀ p ∈ cylinder Ω, Δ (lift g φ) p = 0 := by
  intro p hp
  rw [laplacian_lift (hg.contDiffAt (hΩ.mem_nhds hp)) hφ, hpde _ hp, hφ'']
  ring

/-! ### Fubini on `E ×₂ ℝ ≅ E × ℝ` -/

section Fubini

variable [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `(WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)` is a measurable embedding. -/
theorem measurableEmbedding_ofLp :
    MeasurableEmbedding (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) :=
  (MeasurableEquiv.toLp 2 (E × ℝ)).symm.measurableEmbedding

/-- If `fun x ↦ g x ^ 2` is integrable on `Ω` and `fun t ↦ φ t ^ 2` is integrable on `I`, then
`fun p ↦ lift g φ p ^ 2` is integrable on `prodSet Ω I`. -/
theorem integrableOn_lift_sq {g : E → ℝ} {φ : ℝ → ℝ} {Ω : Set E} {I : Set ℝ}
    (hg : IntegrableOn (fun x ↦ g x ^ 2) Ω) (hφ : IntegrableOn (fun t ↦ φ t ^ 2) I) :
    IntegrableOn (fun p ↦ lift g φ p ^ 2) (prodSet Ω I) := by
  have h : IntegrableOn (fun q : E × ℝ ↦ g q.1 ^ 2 * φ q.2 ^ 2) (Ω ×ˢ I) := by
    have := hg.mul_prod hφ
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at this
  have h' := ((WithLp.volume_preserving_ofLp E ℝ).integrableOn_comp_preimage
    measurableEmbedding_ofLp (f := fun q : E × ℝ ↦ g q.1 ^ 2 * φ q.2 ^ 2)
    (s := Ω ×ˢ I)).mpr h
  have heq : (fun p : WithLp 2 (E × ℝ) ↦ lift g φ p ^ 2) =
      (fun q : E × ℝ ↦ g q.1 ^ 2 * φ q.2 ^ 2) ∘ WithLp.ofLp := by
    funext p; simp [lift, mul_pow]
  rw [heq]
  exact h'

/-- `∫ p in prodSet Ω I, lift g φ p ^ 2` equals `(∫ x in Ω, g x ^ 2) * ∫ t in I, φ t ^ 2`. -/
theorem setIntegral_lift_sq (g : E → ℝ) (φ : ℝ → ℝ) (Ω : Set E) (I : Set ℝ) :
    ∫ p in prodSet Ω I, lift g φ p ^ 2 = (∫ x in Ω, g x ^ 2) * ∫ t in I, φ t ^ 2 := by
  have h := (WithLp.volume_preserving_ofLp E ℝ).setIntegral_preimage_emb
    measurableEmbedding_ofLp (fun q : E × ℝ ↦ g q.1 ^ 2 * φ q.2 ^ 2) (Ω ×ˢ I)
  calc ∫ p in prodSet Ω I, lift g φ p ^ 2
      = ∫ p in (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) ⁻¹' (Ω ×ˢ I),
          g (WithLp.ofLp p).1 ^ 2 * φ (WithLp.ofLp p).2 ^ 2 := by
        simp only [lift, mul_pow, prodSet]
    _ = ∫ y in Ω ×ˢ I, g y.1 ^ 2 * φ y.2 ^ 2 ∂((volume : Measure E).prod volume) := by
        rw [← Measure.volume_eq_prod]; exact h
    _ = _ := setIntegral_prod_mul (fun a ↦ g a ^ 2) (fun b ↦ φ b ^ 2) Ω I

end Fubini

/-! ### Balls in `E ×₂ ℝ` inside cylinders -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `p - WithLp.toLp 2 (x, 0)` equals `WithLp.toLp 2 ((WithLp.ofLp p).1 - x, (WithLp.ofLp p).2 -
0)`. -/
theorem sub_toLp_eq (p : WithLp 2 (E × ℝ)) (x : E) :
    p - WithLp.toLp 2 (x, 0) =
      WithLp.toLp 2 ((WithLp.ofLp p).1 - x, (WithLp.ofLp p).2 - 0) := rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The norm of `(WithLp.ofLp p).1 - x` is bounded above by the norm of `p - WithLp.toLp 2 (x,
0)`. -/
theorem norm_fst_sub_le (p : WithLp 2 (E × ℝ)) (x : E) :
    ‖(WithLp.ofLp p).1 - x‖ ≤ ‖p - WithLp.toLp 2 (x, 0)‖ := by
  have h := WithLp.norm_fst_le (p := 2) (α := E) (β := ℝ) (p - WithLp.toLp 2 (x, 0))
  rw [WithLp.fst, sub_toLp_eq, WithLp.ofLp_toLp] at h
  rwa [sub_toLp_eq]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The absolute value of `(WithLp.ofLp p).2` is bounded above by the norm of `p - WithLp.toLp 2
(x, 0)`. -/
theorem abs_snd_le (p : WithLp 2 (E × ℝ)) (x : E) :
    |(WithLp.ofLp p).2| ≤ ‖p - WithLp.toLp 2 (x, 0)‖ := by
  have h := WithLp.norm_snd_le (p := 2) (α := E) (β := ℝ) (p - WithLp.toLp 2 (x, 0))
  rw [WithLp.snd, sub_toLp_eq, WithLp.ofLp_toLp, sub_zero, Real.norm_eq_abs] at h
  rwa [sub_toLp_eq, sub_zero]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `Metric.ball (WithLp.toLp 2 (x, 0) : WithLp 2 (E × ℝ)) r` is contained in `prodSet
(Metric.ball x r) (Ioo (-r) r)`. -/
theorem ball_toLp_subset_prodSet (x : E) (r : ℝ) :
    Metric.ball (WithLp.toLp 2 (x, 0) : WithLp 2 (E × ℝ)) r ⊆
      prodSet (Metric.ball x r) (Ioo (-r) r) := by
  intro p hp
  rw [Metric.mem_ball, dist_eq_norm] at hp
  refine ⟨Metric.mem_ball.mpr ?_, ?_⟩
  · rw [dist_eq_norm]; exact lt_of_le_of_lt (norm_fst_sub_le p x) hp
  · exact abs_lt.mp (lt_of_le_of_lt (abs_snd_le p x) hp)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If `Metric.closedBall x r ⊆ Ω`, then `Metric.closedBall (WithLp.toLp 2 (x, 0) : WithLp 2 (E ×
ℝ)) r` is contained in `cylinder Ω`. -/
theorem closedBall_toLp_subset_cylinder {x : E} {r : ℝ} {Ω : Set E}
    (h : Metric.closedBall x r ⊆ Ω) :
    Metric.closedBall (WithLp.toLp 2 (x, 0) : WithLp 2 (E × ℝ)) r ⊆ cylinder Ω := by
  intro p hp
  rw [Metric.mem_closedBall, dist_eq_norm] at hp
  exact h (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact (norm_fst_sub_le p x).trans hp))

/-! ### The interior `L^∞`–`L²` bound -/

section Bounds

variable [MeasurableSpace E] [BorelSpace E]

/-- **Interior bound for `Δg = σ g` through the harmonic lift.** If `g ∈ C²(B₁)` solves
`Δg = σ g` on the unit ball `B₁ ⊆ E`, `g² ∈ L¹(B₁)`, and `φ ∈ C²(ℝ)` solves `φ'' = −σ φ` with
`φ(0) = 1`, then for every `x` with `B̄(x, r) ⊆ B₁`,
`g(x)² ≤ |B_r|⁻¹ (∫_{B₁} g²) (∫_{−r}^{r} φ²)`, with `|B_r|` the volume of a ball of radius `r`
in `E ×₂ ℝ`. -/
theorem sq_le_integral_mul {g : E → ℝ} {φ : ℝ → ℝ} {σ : ℝ}
    (hg : ContDiffOn ℝ 2 g (Metric.ball 0 1))
    (hpde : ∀ x ∈ Metric.ball (0 : E) 1, Δ g x = σ * g x)
    (hint : IntegrableOn (fun x ↦ g x ^ 2) (Metric.ball 0 1))
    (hφ : ContDiff ℝ 2 φ) (hφ'' : ∀ t, deriv (deriv φ) t = -σ * φ t) (hφ0 : φ 0 = 1)
    {x : E} {r : ℝ} (hr : 0 < r) (hx : Metric.closedBall x r ⊆ Metric.ball 0 1) :
    g x ^ 2 ≤ (1 / (volume (Metric.ball (0 : WithLp 2 (E × ℝ)) r)).toReal) *
      ((∫ y in Metric.ball (0 : E) 1, g y ^ 2) * ∫ t in Ioo (-r) r, φ t ^ 2) := by
  have hO : IsOpen (cylinder (Metric.ball (0 : E) 1)) := isOpen_cylinder Metric.isOpen_ball
  have hu : ContDiffOn ℝ 2 (lift g φ) (cylinder (Metric.ball (0 : E) 1)) :=
    contDiffOn_lift Metric.isOpen_ball hg hφ
  have hharm := laplacian_lift_eq_zero Metric.isOpen_ball hg hpde hφ hφ''
  have hball : Metric.ball (WithLp.toLp 2 (x, 0) : WithLp 2 (E × ℝ)) r ⊆
      prodSet (Metric.ball (0 : E) 1) (Ioo (-r) r) :=
    (ball_toLp_subset_prodSet x r).trans
      (prodSet_mono (Metric.ball_subset_closedBall.trans hx) subset_rfl)
  have hcont : ContinuousOn (lift g φ)
      (Metric.closedBall (WithLp.toLp 2 (x, 0) : WithLp 2 (E × ℝ)) r) :=
    hu.continuousOn.mono (closedBall_toLp_subset_cylinder hx)
  have hφint : IntegrableOn (fun t ↦ φ t ^ 2) (Ioo (-r) r) :=
    ((hφ.continuous.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hintB := integrableOn_lift_sq (φ := φ) (I := Ioo (-r) r) hint hφint
  have key := sq_le_of_mul_laplacian_nonneg_of_ball_subset hO hr hball
    (prodSet_subset_cylinder _ _) hu (fun p hp ↦ by rw [hharm p hp, mul_zero]) hcont hintB
  rw [setIntegral_lift_sq, lift_toLp, hφ0, mul_one, measureReal_def, Measure.addHaar_ball_center,
    ← one_div] at key
  exact key

/-! ### The model profiles `cos` (for `Δg = g`) and `cosh` (for `Δg = −g`) -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of `deriv Real.cos` at `t` equals `-1 * Real.cos t`. -/
theorem deriv_deriv_cos (t : ℝ) : deriv (deriv Real.cos) t = -1 * Real.cos t := by
  rw [Real.deriv_cos']
  have : (fun x ↦ -Real.sin x) = -Real.sin := rfl
  rw [this, deriv.neg, Real.deriv_sin]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of `deriv Real.cosh` at `t` equals `-(-1) * Real.cosh t`. -/
theorem deriv_deriv_cosh (t : ℝ) : deriv (deriv Real.cosh) t = -(-1) * Real.cosh t := by
  rw [Real.deriv_cosh, Real.deriv_sinh]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `x ∈ Metric.closedBall (0 : E) (5 / 8)`, then `Metric.closedBall x (1 / 4)` is contained in
`Metric.ball (0 : E) 1`. -/
theorem closedBall_quarter_subset {x : E} (hx : x ∈ Metric.closedBall (0 : E) (5 / 8)) :
    Metric.closedBall x (1 / 4) ⊆ Metric.ball (0 : E) 1 := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  rw [Metric.mem_ball, dist_zero_right]
  calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
    _ < 1 := by linarith

variable (E) in
/-- The dimensional constant `K_φ = |B_{1/4}|⁻¹ ∫_{−1/4}^{1/4} φ²` (`|B_{1/4}|` in `E ×₂ ℝ`). -/
def quarterConst (φ : ℝ → ℝ) : ℝ :=
  (1 / (volume (Metric.ball (0 : WithLp 2 (E × ℝ)) (1 / 4))).toReal) *
    ∫ t in Ioo (-(1 / 4)) (1 / 4), φ t ^ 2

/-- Pointwise interior bound with the quarter-radius constant: `g(x)² ≤ K_φ ∫_{B₁} g²` for
`‖x‖ ≤ 5/8`. -/
theorem sq_le_quarterConst_mul {g : E → ℝ} {φ : ℝ → ℝ} {σ : ℝ}
    (hg : ContDiffOn ℝ 2 g (Metric.ball 0 1))
    (hpde : ∀ x ∈ Metric.ball (0 : E) 1, Δ g x = σ * g x)
    (hint : IntegrableOn (fun x ↦ g x ^ 2) (Metric.ball 0 1))
    (hφ : ContDiff ℝ 2 φ) (hφ'' : ∀ t, deriv (deriv φ) t = -σ * φ t) (hφ0 : φ 0 = 1)
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) (5 / 8)) :
    g x ^ 2 ≤ quarterConst E φ * ∫ y in Metric.ball (0 : E) 1, g y ^ 2 := by
  have h := sq_le_integral_mul hg hpde hint hφ hφ'' hφ0 (by norm_num : (0 : ℝ) < 1 / 4)
    (closedBall_quarter_subset hx)
  rw [quarterConst]
  linarith [h]

/-- **`Δg = g`: `|g(x)| ≤ √(K_cos ∫_{B₁} g²)` on `B_{1/2}`** (indeed on `B̄_{5/8}`). -/
theorem abs_le_of_laplacian_eq_self {g : E → ℝ}
    (hg : ContDiffOn ℝ 2 g (Metric.ball 0 1))
    (hpde : ∀ x ∈ Metric.ball (0 : E) 1, Δ g x = g x)
    (hint : IntegrableOn (fun x ↦ g x ^ 2) (Metric.ball 0 1))
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) (5 / 8)) :
    |g x| ≤ Real.sqrt (quarterConst E Real.cos * ∫ y in Metric.ball (0 : E) 1, g y ^ 2) :=
  Real.abs_le_sqrt (sq_le_quarterConst_mul hg (σ := 1) (fun x hx ↦ by rw [hpde x hx, one_mul])
    hint Real.contDiff_cos deriv_deriv_cos Real.cos_zero hx)

/-- **`Δg = −g`: `|g(x)| ≤ √(K_cosh ∫_{B₁} g²)` on `B_{1/2}`** (indeed on `B̄_{5/8}`). -/
theorem abs_le_of_laplacian_eq_neg_self {g : E → ℝ}
    (hg : ContDiffOn ℝ 2 g (Metric.ball 0 1))
    (hpde : ∀ x ∈ Metric.ball (0 : E) 1, Δ g x = -g x)
    (hint : IntegrableOn (fun x ↦ g x ^ 2) (Metric.ball 0 1))
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) (5 / 8)) :
    |g x| ≤ Real.sqrt (quarterConst E Real.cosh * ∫ y in Metric.ball (0 : E) 1, g y ^ 2) :=
  Real.abs_le_sqrt (sq_le_quarterConst_mul hg (σ := -1)
    (fun x hx ↦ by rw [hpde x hx, neg_one_mul]) hint Real.contDiff_cosh
    deriv_deriv_cosh Real.cosh_zero hx)

end Bounds

/-! ### Derivative bounds through the Cauchy estimates for the harmonic lift -/

variable (E) in
/-- The isometric slice embedding `ι y = (y, 0)` of `E` into `E ×₂ ℝ`. -/
def sliceEmb : E →L[ℝ] WithLp 2 (E × ℝ) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm : E × ℝ →L[ℝ] WithLp 2 (E × ℝ)).comp
    (ContinuousLinearMap.inl ℝ E ℝ)

omit [FiniteDimensional ℝ E] in
/-- `sliceEmb E y` equals `WithLp.toLp 2 (y, 0)`. -/
theorem sliceEmb_apply (y : E) : sliceEmb E y = WithLp.toLp 2 (y, 0) := rfl

omit [FiniteDimensional ℝ E] in
/-- The norm of `sliceEmb E y` equals the norm of `y`. -/
theorem norm_sliceEmb_apply (y : E) : ‖sliceEmb E y‖ = ‖y‖ := by
  rw [sliceEmb_apply]
  exact WithLp.norm_toLp_fst 2 E ℝ y

omit [FiniteDimensional ℝ E] in
/-- The norm of `sliceEmb E` is bounded above by `1`. -/
theorem norm_sliceEmb_le : ‖sliceEmb E‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    rw [norm_sliceEmb_apply, one_mul]

omit [FiniteDimensional ℝ E] in
/-- If `φ 0 = 1`, then `lift g φ ∘ sliceEmb E` equals `g`. -/
theorem lift_comp_sliceEmb (g : E → ℝ) {φ : ℝ → ℝ} (hφ0 : φ 0 = 1) :
    lift g φ ∘ sliceEmb E = g := by
  funext y
  simp [lift, sliceEmb_apply, hφ0]

omit [FiniteDimensional ℝ E] in
/-- `sliceEmb E ⁻¹' cylinder Ω` equals `Ω`. -/
theorem sliceEmb_preimage_cylinder (Ω : Set E) : sliceEmb E ⁻¹' cylinder Ω = Ω := by
  ext y
  simp [cylinder, sliceEmb_apply]

omit [FiniteDimensional ℝ E] in
/-- `D^k g(x) = D^k u(x,0) ∘ (ι, …, ι)` for the lift `u` with `φ(0) = 1`. -/
theorem iteratedFDeriv_eq_comp_sliceEmb {g : E → ℝ} {φ : ℝ → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω) (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 1) (k : ℕ)
    {x : E} (hx : x ∈ Ω) :
    iteratedFDeriv ℝ k g x =
      (iteratedFDeriv ℝ k (lift g φ) (sliceEmb E x)).compContinuousLinearMap
        fun _ ↦ sliceEmb E := by
  have hu : ContDiffOn ℝ ∞ (lift g φ) (cylinder Ω) := contDiffOn_lift hΩ hg hφ
  have hO : IsOpen (cylinder Ω) := isOpen_cylinder hΩ
  have hxO : sliceEmb E x ∈ cylinder Ω := by rw [mem_cylinder, sliceEmb_apply]; exact hx
  have h := ContinuousLinearMap.iteratedFDerivWithin_comp_right (sliceEmb E) hu
    hO.uniqueDiffOn (by rw [sliceEmb_preimage_cylinder]; exact hΩ.uniqueDiffOn) hxO
    (i := k) (WithTop.coe_le_coe.mpr le_top)
  rw [sliceEmb_preimage_cylinder, lift_comp_sliceEmb g hφ0, iteratedFDerivWithin_of_isOpen k hΩ hx,
    iteratedFDerivWithin_of_isOpen k hO hxO] at h
  exact h

omit [FiniteDimensional ℝ E] in
/-- `‖D^k g(x)‖ ≤ ‖D^k u(x,0)‖` for the lift `u` (the slice embedding has norm `≤ 1`). -/
theorem norm_iteratedFDeriv_le_lift {g : E → ℝ} {φ : ℝ → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω) (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 1) (k : ℕ)
    {x : E} (hx : x ∈ Ω) :
    ‖iteratedFDeriv ℝ k g x‖ ≤ ‖iteratedFDeriv ℝ k (lift g φ) (sliceEmb E x)‖ := by
  rw [iteratedFDeriv_eq_comp_sliceEmb hΩ hg hφ hφ0 k hx]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin k, ‖sliceEmb E‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ ContinuousLinearMap.opNorm_nonneg _)
      (fun _ _ ↦ norm_sliceEmb_le)
  calc ‖iteratedFDeriv ℝ k (lift g φ) (sliceEmb E x)‖ * ∏ _i : Fin k, ‖sliceEmb E‖
      ≤ ‖iteratedFDeriv ℝ k (lift g φ) (sliceEmb E x)‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = _ := mul_one _

variable [MeasurableSpace E] [BorelSpace E]

/-- **Sup bound for the lift** on the closed ball `B̄((x,0), 1/8)`, `‖x‖ ≤ 1/2`:
`|u(p)| ≤ M_φ √(K_φ ∫_{B₁} g²)` where `|φ| ≤ M_φ` on `[−1/8, 1/8]`. -/
theorem abs_lift_le {g : E → ℝ} {φ : ℝ → ℝ} {σ : ℝ}
    (hg : ContDiffOn ℝ 2 g (Metric.ball 0 1))
    (hpde : ∀ x ∈ Metric.ball (0 : E) 1, Δ g x = σ * g x)
    (hint : IntegrableOn (fun x ↦ g x ^ 2) (Metric.ball 0 1))
    (hφ : ContDiff ℝ 2 φ) (hφ'' : ∀ t, deriv (deriv φ) t = -σ * φ t) (hφ0 : φ 0 = 1)
    {Mφ : ℝ} (hMφ : ∀ t ∈ Icc (-(1 / 8)) (1 / 8), |φ t| ≤ Mφ)
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) (1 / 2))
    {p : WithLp 2 (E × ℝ)}
    (hp : p ∈ Metric.closedBall (WithLp.toLp 2 (x, 0) : WithLp 2 (E × ℝ)) (1 / 8)) :
    |lift g φ p| ≤
      Mφ * Real.sqrt (quarterConst E φ * ∫ y in Metric.ball (0 : E) 1, g y ^ 2) := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hp
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have h1 := (norm_fst_sub_le p x).trans hp
  have h2 := (abs_snd_le p x).trans hp
  have hy : (WithLp.ofLp p).1 ∈ Metric.closedBall (0 : E) (5 / 8) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖(WithLp.ofLp p).1‖ = ‖((WithLp.ofLp p).1 - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖(WithLp.ofLp p).1 - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 5 / 8 := by linarith
  have hgy : |g (WithLp.ofLp p).1| ≤
      Real.sqrt (quarterConst E φ * ∫ y in Metric.ball (0 : E) 1, g y ^ 2) :=
    Real.abs_le_sqrt (sq_le_quarterConst_mul hg hpde hint hφ hφ'' hφ0 hy)
  have ht : |φ (WithLp.ofLp p).2| ≤ Mφ := hMφ _ (abs_le.mp h2)
  have hM0 : 0 ≤ Mφ := (abs_nonneg _).trans ht
  rw [lift, abs_mul, mul_comm]
  exact mul_le_mul ht hgy (abs_nonneg _) hM0

/-- **Interior bounds for all derivatives** (Cauchy estimates for the harmonic lift): if
`g ∈ C^∞(B₁)` solves `Δg = σ g`, `g² ∈ L¹(B₁)`, `φ'' = −σ φ`, `φ(0) = 1`, `|φ| ≤ M_φ` on
`[−1/8, 1/8]`, then for every `ℓ`, every `k ≤ ℓ` and every `x ∈ B̄_{1/2}`,

  `‖D^k g(x)‖ ≤ ((n+1) · 8(ℓ+1))^ℓ · M_φ √(K_φ ∫_{B₁} g²)`, `n = dim E`. -/
theorem norm_iteratedFDeriv_le {g : E → ℝ} {φ : ℝ → ℝ} {σ : ℝ}
    (hg : ContDiffOn ℝ ∞ g (Metric.ball 0 1))
    (hpde : ∀ x ∈ Metric.ball (0 : E) 1, Δ g x = σ * g x)
    (hint : IntegrableOn (fun x ↦ g x ^ 2) (Metric.ball 0 1))
    (hφ : ContDiff ℝ ∞ φ) (hφ'' : ∀ t, deriv (deriv φ) t = -σ * φ t) (hφ0 : φ 0 = 1)
    {Mφ : ℝ} (hMφ : ∀ t ∈ Icc (-(1 / 8)) (1 / 8), |φ t| ≤ Mφ) (ℓ : ℕ) :
    ∀ k ≤ ℓ, ∀ x ∈ Metric.closedBall (0 : E) (1 / 2),
      ‖iteratedFDeriv ℝ k g x‖ ≤ (((finrank ℝ E : ℝ) + 1) * (8 * ((ℓ : ℝ) + 1))) ^ ℓ *
        (Mφ * Real.sqrt (quarterConst E φ * ∫ y in Metric.ball (0 : E) 1, g y ^ 2)) := by
  intro k hk x hx
  have hg2 : ContDiffOn ℝ 2 g (Metric.ball 0 1) := hg.of_le (WithTop.coe_le_coe.mpr le_top)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hO : IsOpen (cylinder (Metric.ball (0 : E) 1)) := isOpen_cylinder Metric.isOpen_ball
  have hu : ContDiffOn ℝ ∞ (lift g φ) (cylinder (Metric.ball (0 : E) 1)) :=
    contDiffOn_lift Metric.isOpen_ball hg hφ
  have hharm := laplacian_lift_eq_zero Metric.isOpen_ball hg2 hpde hφ2 hφ''
  set δ : ℝ := 1 / (8 * ((ℓ : ℝ) + 1)) with hδ
  have hℓ0 : (0 : ℝ) < 8 * ((ℓ : ℝ) + 1) := by positivity
  have hδpos : 0 < δ := by positivity
  have hkδ : (k : ℝ) * δ ≤ 1 / 8 := by
    rw [hδ, div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv, div_le_div_iff₀ hℓ0 (by norm_num)]
    have : (k : ℝ) ≤ ℓ := by exact_mod_cast hk
    nlinarith
  have hxball : Metric.closedBall x (1 / 8) ⊆ Metric.ball (0 : E) 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      _ < 1 := by linarith
  have hsub : Metric.closedBall (WithLp.toLp 2 (x, 0) : WithLp 2 (E × ℝ)) ((k : ℝ) * δ) ⊆
      Metric.closedBall (WithLp.toLp 2 (x, 0) : WithLp 2 (E × ℝ)) (1 / 8) :=
    Metric.closedBall_subset_closedBall hkδ
  have hball : Metric.closedBall (WithLp.toLp 2 (x, 0) : WithLp 2 (E × ℝ)) ((k : ℝ) * δ) ⊆
      cylinder (Metric.ball (0 : E) 1) :=
    hsub.trans (closedBall_toLp_subset_cylinder hxball)
  set M : ℝ := Mφ * Real.sqrt (quarterConst E φ * ∫ y in Metric.ball (0 : E) 1, g y ^ 2)
    with hM
  have hMbound : ∀ p ∈ Metric.closedBall (WithLp.toLp 2 (x, 0) : WithLp 2 (E × ℝ))
      ((k : ℝ) * δ), |lift g φ p| ≤ M := fun p hp ↦
    abs_lift_le hg2 hpde hint hφ2 hφ'' hφ0 hMφ hx (hsub hp)
  have hcauchy := norm_iteratedFDeriv_le_pow hO (hu.of_le (WithTop.coe_le_coe.mpr le_top))
    hharm k (WithLp.toLp 2 (x, 0)) hδpos hball hMbound
  rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self,
    Nat.cast_add, Nat.cast_one] at hcauchy
  have hM0 : 0 ≤ M := by
    have := hMbound _ (Metric.mem_closedBall_self (by positivity))
    exact (abs_nonneg _).trans this
  have hslice := norm_iteratedFDeriv_le_lift Metric.isOpen_ball hg hφ hφ0 k
    (Metric.closedBall_subset_ball (by norm_num) hx)
  rw [sliceEmb_apply] at hslice
  have hbase : ((finrank ℝ E : ℝ) + 1) / δ = ((finrank ℝ E : ℝ) + 1) * (8 * ((ℓ : ℝ) + 1)) := by
    rw [hδ, div_div_eq_mul_div, div_one]
  have hone : (1 : ℝ) ≤ ((finrank ℝ E : ℝ) + 1) * (8 * ((ℓ : ℝ) + 1)) := by
    have h1 : (1 : ℝ) ≤ (finrank ℝ E : ℝ) + 1 := by
      linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ finrank ℝ E)]
    have h2 : (1 : ℝ) ≤ 8 * ((ℓ : ℝ) + 1) := by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
    nlinarith
  calc ‖iteratedFDeriv ℝ k g x‖
      ≤ ‖iteratedFDeriv ℝ k (lift g φ) (WithLp.toLp 2 (x, 0))‖ := hslice
    _ ≤ (((finrank ℝ E : ℝ) + 1) / δ) ^ k * M := hcauchy
    _ = (((finrank ℝ E : ℝ) + 1) * (8 * ((ℓ : ℝ) + 1))) ^ k * M := by rw [hbase]
    _ ≤ (((finrank ℝ E : ℝ) + 1) * (8 * ((ℓ : ℝ) + 1))) ^ ℓ * M :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hone hk) hM0

end PDEResLib.Laplace.EigenfunctionLift
