import PDEResLib.HyperbolicEquations.SymmetricSystems.Quasilinear.LocalExistence.Linear
import PDEResLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Kato.Basic

/-!
# Quasilinear symmetric hyperbolic systems: the fixed-point space

The `ℝⁿ` counterpart of `FluidEquations/…/Incompressible/LocalExistence/TorusHs/Space.lean`.
Because of the loss of a derivative, the solution map of the linearized problem is a contraction
only in `L²` on an `Hˢ`-bounded set (Kato's two-norm scheme, `Hyperbolic/Kato/Basic.lean`). The space is

  `X_{T,R} = Kato.paths T B_R = {g ∈ C([0,T]; L²) : g(t) ∈ B_R for all t}`,
  `B_R = incl(Hˢ_ℝ ∩ B̄_R(0)) ⊂ L²`,

with the sup metric of `C([0,T]; L²)`.

* `l2emb n m hs : Hˢ_ℝ → L²`, the inclusion;
* `ballL2 hs R = B_R`, closed in `L²` (`isClosed_ballL2`, from
  `isClosed_inclusion_image_realSubmodule_closedBall`), so `X_{T,R}` is complete;
* `stronglyMeasurable_lift`: the lift `Kato.lift (l2emb n m hs) hT g` of `g ∈ X_{T,R}` is strongly
  measurable (smoothing truncations `P_N : L² → Hˢ` followed by the orthogonal projection onto the
  real fields recover `x ∈ Hˢ_ℝ` from `l2emb x`, `tendsto_projSmooth_inclusion`);
* `dist_le_of_ae_norm_sub_sq_le`: the contraction estimate in the sup metric from an a.e.
  difference estimate `‖w₁ − w₂‖² ≤ A ∫₀ᵗ ‖w₁ − w₂‖² + K ∫₀ᵗ ‖g₁ − g₂‖ ‖w₁ − w₂‖` with
  `A T ≤ 1/2` (the first term is absorbed; this replaces a Grönwall step).
-/

open MeasureTheory Set Filter Topology PDEResLib PDEResLib.BesselPotentialSpace

noncomputable section

namespace HyperbolicEquations.Quasilinear

variable {n m : ℕ} {s : ℝ}

variable (n m) in
/-- The inclusion `Hˢ_ℝ → L²`. -/
def l2emb (hs : (n : ℝ) / 2 + 1 < s) : 𝐇ᵣ[n, m] s →L[ℝ] 𝐇[n, m] 0 :=
  ((inclusion (EuclideanSpace ℂ (Fin m)) (E := Sp n) (s' := 0) (s := s)
      (by linarith [one_lt_of_half_add_one_lt hs])).restrictScalars ℝ).comp
    (realSubmodule (Sp n) s (Fin m)).subtypeL

/-- If `(n : ℝ) / 2 + 1 < s`, then `s` is nonnegative. -/
theorem zero_le_of_half_add_one_lt (hs : (n : ℝ) / 2 + 1 < s) : (0 : ℝ) ≤ s := by
  linarith [one_lt_of_half_add_one_lt hs]

/-- If `(n : ℝ) / 2 + 1 < s`, then `l2emb n m hs x` equals `inclusion _ (s' := 0)
(zero_le_of_half_add_one_lt hs) (x : 𝐇[n, m] s)`. -/
theorem l2emb_apply (hs : (n : ℝ) / 2 + 1 < s) (x : 𝐇ᵣ[n, m] s) :
    l2emb n m hs x = inclusion _ (s' := 0) (zero_le_of_half_add_one_lt hs) (x : 𝐇[n, m] s) :=
  rfl

/-- If `(n : ℝ) / 2 + 1 < s`, then `l2emb n m hs` is injective. -/
theorem l2emb_injective (hs : (n : ℝ) / 2 + 1 < s) : Function.Injective (l2emb n m hs) :=
  fun _ _ h ↦ Subtype.ext (inclusion_injective (zero_le_of_half_add_one_lt hs) h)

/-- If `(n : ℝ) / 2 + 1 < s`, then the norm of `l2emb n m hs x` is bounded above by the norm of
`x`. -/
theorem norm_l2emb_le (hs : (n : ℝ) / 2 + 1 < s) (x : 𝐇ᵣ[n, m] s) :
    ‖l2emb n m hs x‖ ≤ ‖x‖ :=
  norm_inclusion_apply_le (zero_le_of_half_add_one_lt hs) _

/-- `B_R = incl(Hˢ_ℝ ∩ B̄_R(0)) ⊂ L²`. -/
def ballL2 (hs : (n : ℝ) / 2 + 1 < s) (R : ℝ) : Set (𝐇[n, m] 0) :=
  l2emb n m hs '' Metric.closedBall 0 R

/-- If `(n : ℝ) / 2 + 1 < s`, then `ballL2 (m := m) hs R` is closed. -/
theorem isClosed_ballL2 (hs : (n : ℝ) / 2 + 1 < s) (R : ℝ) :
    IsClosed (ballL2 (m := m) hs R) := by
  convert isClosed_inclusion_image_realSubmodule_closedBall (E := Sp n) (ι := Fin m)
    (zero_le_of_half_add_one_lt hs) R using 1
  ext y
  simp only [ballL2, mem_image, mem_inter_iff, SetLike.mem_coe, Metric.mem_closedBall,
    dist_zero_right]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, ⟨x.property, by simpa using hx⟩, (l2emb_apply hs x).symm⟩
  · rintro ⟨x, ⟨hx, hxR⟩, rfl⟩
    exact ⟨⟨x, hx⟩, by simpa using hxR, l2emb_apply hs ⟨x, hx⟩⟩

/-- If `0 ≤ T` and `g ∈ Kato.paths T (ballL2 hs R)`, then the norm of `Kato.lift (l2emb n m hs) hT
g t` is bounded above by `R`. -/
theorem norm_le_of_mem_ballL2 {hs : (n : ℝ) / 2 + 1 < s} {R : ℝ} {T : ℝ} (hT : 0 ≤ T)
    {g : C(Icc (0 : ℝ) T, 𝐇[n, m] 0)} (hg : g ∈ Kato.paths T (ballL2 hs R)) (t : ℝ) :
    ‖Kato.lift (l2emb n m hs) hT g t‖ ≤ R :=
  mem_closedBall_zero_iff.1 (Kato.lift_mem _ (l2emb_injective hs) hT hg t)

/-- The lift `t ↦ l2emb⁻¹ (g t) ∈ Hˢ_ℝ` of `g ∈ X_{T,R}` is strongly measurable. -/
theorem stronglyMeasurable_lift (hs : (n : ℝ) / 2 + 1 < s) {T R : ℝ} (hT : 0 ≤ T)
    {g : C(Icc (0 : ℝ) T, 𝐇[n, m] 0)} (hg : g ∈ Kato.paths T (ballL2 hs R)) :
    StronglyMeasurable (Kato.lift (l2emb n m hs) hT g) := by
  have h0 := zero_le_of_half_add_one_lt hs
  set K := realSubmodule (Sp n) s (Fin m)
  have hmem : ∀ N (x : 𝐇ᵣ[n, m] s),
      projSmooth _ (N : ℝ) h0 (l2emb n m hs x) ∈ K := fun N x ↦
    IsRealVector.projSmooth _ h0 (IsRealVector.inclusion h0 x.property)
  refine Kato.stronglyMeasurable_lift _ hT (fun t ↦ image_subset_range _ _ (hg t))
    (fun N y ↦ K.orthogonalProjectionOnto (projSmooth _ (N : ℝ) h0 y))
    (fun N ↦ K.orthogonalProjectionOnto.continuous.comp (projSmooth _ (N : ℝ) h0).continuous)
    fun x ↦ ?_
  have hP : ∀ N : ℕ, K.orthogonalProjectionOnto (projSmooth _ (N : ℝ) h0 (l2emb n m hs x))
      = ⟨_, hmem N x⟩ := fun N ↦
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := K) ⟨_, hmem N x⟩
  simp only [hP]
  refine tendsto_subtype_rng.2 ?_
  simpa only [l2emb_apply, Function.comp_def] using
    (tendsto_projSmooth_inclusion h0 (x : 𝐇[n, m] s)).comp tendsto_natCast_atTop_atTop

/-- **Contraction estimate** in the sup metric: if `wᵢ = Φᵢ` a.e. on `(0,T]`, `A T ≤ 1/2`, and
`‖w₁(t) − w₂(t)‖² ≤ A ∫₀ᵗ ‖w₁ − w₂‖² + K ∫₀ᵗ ‖g₁ − g₂‖ ‖w₁ − w₂‖` a.e., then
`dist Φ₁ Φ₂ ≤ 2 K T dist g₁ g₂`. This is a Grönwall-type estimate. -/
theorem dist_le_of_ae_norm_sub_sq_le {E : Type*} [NormedAddCommGroup E] {T A K : ℝ}
    (hT : 0 < T) (hA : 0 ≤ A) (hAT : A * T ≤ 1 / 2) (hK : 0 ≤ K)
    {g₁ g₂ Φ₁ Φ₂ : C(Icc (0 : ℝ) T, E)} {w₁ w₂ : ℝ → E}
    (he₁ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), w₁ t = Φ₁ (projIcc 0 T hT.le t))
    (he₂ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), w₂ t = Φ₂ (projIcc 0 T hT.le t))
    (hest : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖w₁ t - w₂ t‖ ^ 2 ≤
      A * (∫ τ in (0 : ℝ)..t, ‖w₁ τ - w₂ τ‖ ^ 2) + K * ∫ τ in (0 : ℝ)..t,
        ‖g₁ (projIcc 0 T hT.le τ) - g₂ (projIcc 0 T hT.le τ)‖ * ‖w₁ τ - w₂ τ‖) :
    dist Φ₁ Φ₂ ≤ 2 * K * T * dist g₁ g₂ := by
  generalize hD : dist g₁ g₂ = D
  generalize hW : dist Φ₁ Φ₂ = W
  have hD0 : 0 ≤ D := hD ▸ dist_nonneg
  have hW0 : 0 ≤ W := hW ▸ dist_nonneg
  have hwW : ∀ᵐ τ, τ ∈ Ioc 0 T → ‖w₁ τ - w₂ τ‖ ≤ W := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 he₁,
      (ae_restrict_iff' measurableSet_Ioc).1 he₂] with τ h1 h2 hτ
    rw [h1 hτ, h2 hτ, ← dist_eq_norm, ← hW]
    exact ContinuousMap.dist_apply_le_dist _
  have hint : ∀ᵐ τ, τ ∈ Ioc 0 T →
      ‖g₁ (projIcc 0 T hT.le τ) - g₂ (projIcc 0 T hT.le τ)‖ * ‖w₁ τ - w₂ τ‖ ≤ D * W := by
    filter_upwards [hwW] with τ h hτ
    rw [← dist_eq_norm, ← hD]
    exact mul_le_mul (ContinuousMap.dist_apply_le_dist _) (h hτ) (norm_nonneg _) dist_nonneg
  -- bound an interval integral over `(0,t] ⊆ (0,T]` by `M t`
  have hbd : ∀ {f : ℝ → ℝ} {M : ℝ}, 0 ≤ M → (∀ᵐ τ, τ ∈ Ioc 0 T → |f τ| ≤ M) →
      ∀ t ∈ Ioc 0 T, ∫ τ in (0 : ℝ)..t, f τ ≤ M * T := by
    intro f M hM hf t htm
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := 0) (b := t)
      (C := M) (f := f) (by
        filter_upwards [hf] with τ hτ hτt
        rw [uIoc_of_le htm.1.le] at hτt
        exact hτ ⟨hτt.1, hτt.2.trans htm.2⟩)
    rw [sub_zero, abs_of_pos htm.1] at hb
    calc _ ≤ _ := Real.le_norm_self _
      _ ≤ _ := hb
      _ ≤ M * T := mul_le_mul_of_nonneg_left htm.2 hM
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      dist (Φ₁ (projIcc 0 T hT.le t)) (Φ₂ (projIcc 0 T hT.le t))
        ≤ √(A * (W ^ 2 * T) + K * (D * W * T)) := by
    filter_upwards [hest, he₁, he₂, ae_restrict_mem measurableSet_Ioc] with t ht h1 h2 htm
    rw [dist_eq_norm, ← h1, ← h2]
    refine Real.le_sqrt_of_sq_le (ht.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hA)
      (mul_le_mul_of_nonneg_left ?_ hK)))
    · refine hbd (sq_nonneg W) ?_ t htm
      filter_upwards [hwW] with τ hτ hτI
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hτ hτI) 2
    · refine hbd (by positivity) ?_ t htm
      filter_upwards [hint] with τ hτ hτI
      rw [abs_of_nonneg (by positivity)]
      exact hτ hτI
  have hle := Kato.dist_le_of_ae hT (Real.sqrt_nonneg _) hpt
  rw [hW] at hle
  have hW2 := (Real.le_sqrt hW0 (by positivity)).1 hle
  have hAW : A * (W ^ 2 * T) ≤ W ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_right hAT (sq_nonneg W)
    nlinarith
  rcases hW0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    nlinarith

end HyperbolicEquations.Quasilinear
