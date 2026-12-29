import PDEResLib.FluidEquations.Euler.Incompressible.LocalExistence.TorusHs.Difference
import PDEResLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Kato.Basic

/-!
# Incompressible Euler: the fixed-point space

Copied from `Galerkin/Tests/Problem105/Space.lean`; declarations renamed.

Because of the loss of a derivative,
the solution map of the linearized problem is a contraction only
in a weaker norm (`L²`) on an `Hˢ`-bounded set: this is Kato's two-norm scheme
(`Hyperbolic/Kato/Basic.lean`). The space is

  `X_{T,R} = Kato.paths T B_R = {g ∈ C([0,T]; L²) : g(t) ∈ B_R for all t}`,
  `B_R = VectorField.inclusion(Hˢ_σ ∩ B̄_R(0)) ⊂ L²`,

with the sup metric of `C([0,T]; L²)`.

* `ballL2 hs R = B_R`, closed in `L²` (`isClosed_ballL2`, from the Toolkit lemma
  `isClosed_inclusion_image_solenoidal_closedBall`: closed `Hˢ`-balls are closed in `L²`), so
  `X_{T,R}` is
  complete (`Kato.isComplete_paths`);
* the `Hˢ`-valued function represented by `g ∈ X_{T,R}` is `Kato.lift (l2emb hs) hT g`; it is
  strongly measurable (`stronglyMeasurable_lift`: Fourier truncations `P_N : L² → Hˢ_σ` followed by
  the orthogonal projection onto `Hˢ_σ` recover `x ∈ Hˢ_σ` from `l2emb x`,
  `tendsto_projSmooth_inclusion`);
* `dist_le_of_ae_sq_le`: the contraction estimate in the sup metric, from an a.e. difference
  estimate `‖w₁ − w₂‖² ≤ K ∫₀ᵗ ‖g₁ − g₂‖ ‖w₁ − w₂‖` (`Kato.dist_le_of_ae`).
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

namespace FluidEquations.IncompressibleTorus

open AbstractGalerkin PDEResLib PDEResLib.TorusSobolev.VectorField
open PDEResLib.TorusSobolev (VectorField Solenoidal conv conv_comm sobolevConst
  sobolevConst_nonneg normSq bracket bracket_pos)

variable {d : Type*} [Fintype d] {s : ℝ}

/-- `B_R = VectorField.inclusion(Hˢ_σ ∩ B̄_R(0)) ⊂ L²`. -/
noncomputable def ballL2 (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (R : ℝ) : Set (VectorField d 0) :=
  l2emb hs '' Metric.closedBall 0 R

/-- If `(Fintype.card d : ℝ) / 2 + 1 < s`, then `ballL2 (d := d) hs R` is closed. -/
theorem isClosed_ballL2 (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (R : ℝ) :
    IsClosed (ballL2 (d := d) hs R) := by
  have h0 : (0 : ℝ) ≤ s := by linarith [one_le_of_half_card_add_one_lt hs]
  convert isClosed_inclusion_image_solenoidal_closedBall (d := d) h0 R using 1
  ext y
  simp only [ballL2, mem_image, mem_inter_iff, SetLike.mem_coe, Metric.mem_closedBall,
      dist_zero_right]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, ⟨x.property, by simpa using hx⟩, (l2emb_apply hs x).symm⟩
  · rintro ⟨x, ⟨hx, hxR⟩, rfl⟩
    exact ⟨⟨x, hx⟩, by simpa using hxR, l2emb_apply hs ⟨x, hx⟩⟩

/-- The fixed-point space `X_{T,R} = {g ∈ C([0,T]; L²) : g(t) ∈ B_R ∀ t}`. -/
noncomputable abbrev eulerSpace (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (T R : ℝ) :
    Set C(Icc (0 : ℝ) T,
    VectorField d 0) :=
  Kato.paths T (ballL2 hs R)

/-- The lift `t ↦ l2emb⁻¹ (g t) ∈ Hˢ_σ` of `g ∈ X_{T,R}` is strongly measurable. -/
theorem stronglyMeasurable_lift (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {T R : ℝ} (hT : 0 ≤ T)
    {g : C(Icc (0 : ℝ) T, VectorField d 0)} (hg : g ∈ eulerSpace hs T R) :
    StronglyMeasurable (Kato.lift (l2emb hs) hT g) := by
  have h0 : (0 : ℝ) ≤ s := by linarith [one_le_of_half_card_add_one_lt hs]
  -- `P_N x ∈ Hˢ_σ` for `x ∈ Hˢ_σ`
  have hmem : ∀ N (x : Solenoidal d s), projSmooth N h0 (l2emb hs x) ∈ solenoidal d s := fun N x ↦
      by
    obtain ⟨hr, hd⟩ := x.property
    refine ⟨fun i k ↦ ?_, fun k ↦ ?_⟩
    · have := (IsReal.proj N hr) i k
      simpa only [l2emb_apply, coeff_projSmooth, coeff_inclusion, coeff_proj] using this
    · have := (IsDivFree.proj N hd) k
      simpa only [l2emb_apply, coeff_projSmooth, coeff_inclusion, coeff_proj] using this
  refine Kato.stronglyMeasurable_lift _ hT (fun t ↦ image_subset_range _ _ (hg t))
    (fun N y ↦ (solenoidal d s).orthogonalProjectionOnto (projSmooth N h0 y))
    (fun N ↦ (solenoidal d s).orthogonalProjectionOnto.continuous.comp
        (projSmooth N h0).continuous)
    fun x ↦ ?_
  have hP : ∀ N, (solenoidal d s).orthogonalProjectionOnto (projSmooth N h0 (l2emb hs x))
      = ⟨_, hmem N x⟩ := fun N ↦
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := solenoidal d s) ⟨_, hmem N x⟩
  simp only [hP]
  refine tendsto_subtype_rng.2 ?_
  simpa only [l2emb_apply] using tendsto_projSmooth_inclusion h0 (x : VectorField d s)

/-- **Contraction estimate** in the sup metric: if `wᵢ = Φᵢ` a.e. on `(0,T]` and
`‖w₁(t) − w₂(t)‖² ≤ K ∫₀ᵗ ‖g₁ − g₂‖ ‖w₁ − w₂‖` a.e., then `dist Φ₁ Φ₂ ≤ K T dist g₁ g₂`. -/
theorem dist_le_of_ae_sq_le {E : Type*} [NormedAddCommGroup E] {T K : ℝ} (hT : 0 < T)
    (hK : 0 ≤ K) {g₁ g₂ Φ₁ Φ₂ : C(Icc (0 : ℝ) T, E)} {w₁ w₂ : ℝ → E}
    (he₁ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), w₁ t = Φ₁ (projIcc 0 T hT.le t))
    (he₂ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), w₂ t = Φ₂ (projIcc 0 T hT.le t))
    (hest : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖w₁ t - w₂ t‖ ^ 2 ≤ K * ∫ τ in (0 : ℝ)..t,
      ‖g₁ (projIcc 0 T hT.le τ) - g₂ (projIcc 0 T hT.le τ)‖ * ‖w₁ τ - w₂ τ‖) :
    dist Φ₁ Φ₂ ≤ K * T * dist g₁ g₂ := by
  generalize hD : dist g₁ g₂ = D
  generalize hW : dist Φ₁ Φ₂ = W
  have hD0 : 0 ≤ D := hD ▸ dist_nonneg
  have hW0 : 0 ≤ W := hW ▸ dist_nonneg
  have hint : ∀ᵐ τ, τ ∈ Ioc 0 T →
      ‖g₁ (projIcc 0 T hT.le τ) - g₂ (projIcc 0 T hT.le τ)‖ * ‖w₁ τ - w₂ τ‖ ≤ D * W := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 he₁,
      (ae_restrict_iff' measurableSet_Ioc).1 he₂] with τ h1 h2 hτ
    rw [h1 hτ, h2 hτ, ← dist_eq_norm, ← dist_eq_norm, ← hD, ← hW]
    exact mul_le_mul (ContinuousMap.dist_apply_le_dist _) (ContinuousMap.dist_apply_le_dist _)
      dist_nonneg dist_nonneg
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      dist (Φ₁ (projIcc 0 T hT.le t)) (Φ₂ (projIcc 0 T hT.le t)) ≤ √(K * (T * (D * W))) := by
    filter_upwards [hest, he₁, he₂, ae_restrict_mem measurableSet_Ioc] with t ht h1 h2 htm
    rw [dist_eq_norm, ← h1, ← h2]
    refine Real.le_sqrt_of_sq_le (ht.trans (mul_le_mul_of_nonneg_left ?_ hK))
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := 0) (b := t)
      (C := D * W) (f := fun τ ↦
        ‖g₁ (projIcc 0 T hT.le τ) - g₂ (projIcc 0 T hT.le τ)‖ * ‖w₁ τ - w₂ τ‖) (by
        filter_upwards [hint] with τ hτ hτt
        rw [uIoc_of_le htm.1.le] at hτt
        rw [Real.norm_of_nonneg (by positivity)]
        exact hτ ⟨hτt.1, hτt.2.trans htm.2⟩)
    rw [sub_zero, abs_of_pos htm.1] at hb
    calc _ ≤ _ := Real.le_norm_self _
      _ ≤ _ := hb
      _ ≤ D * W * T := mul_le_mul_of_nonneg_left htm.2 (by positivity)
      _ = _ := mul_comm _ _
  have hle := Kato.dist_le_of_ae hT (Real.sqrt_nonneg _) hpt
  rw [hW] at hle
  have hW2 := (Real.le_sqrt hW0 (by positivity)).1 hle
  rcases hW0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    calc W * W = W ^ 2 := (sq W).symm
      _ ≤ _ := hW2
      _ = _ := by ring

end FluidEquations.IncompressibleTorus
