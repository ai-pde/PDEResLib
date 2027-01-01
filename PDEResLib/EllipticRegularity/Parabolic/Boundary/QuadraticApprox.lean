import PDEResLib.EllipticRegularity.Elliptic.Boundary.QuadraticApprox
import PDEResLib.EllipticRegularity.Parabolic.Boundary.HalfCylinder

/-!
# Approximation by polynomials up to a flat lateral boundary

Let `u` be of class `C^{2,1}` above a hyperplane, with zero lateral boundary values, and let
`∂ₜu − tr(A₀ D²u)` be Hölder continuous at a point `z`, for a constant symmetric matrix `A₀`. Then
`u` is approximated by a polynomial of parabolic degree two on the backward cylinders with the top
center `z`, with an error of the order `2 + α`, uniformly for `z` up to the hyperplane. If `z` is
close to the hyperplane, then the odd extension of the difference of `u` and a multiple of
`(ℓ(x) − c)²` satisfies an equation with a right side that vanishes at `z`.

## Main results

* `exists_odd_extension`: the extension of solutions with zero boundary values.
* `exists_extension_sub_square`: the extension of the difference to a multiple of `(ℓ(x) − c)²`.
* `exists_parabolic_approximation_halfSpace`: the approximation.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996, Chapter
  IV.
-/

open MeasureTheory TopologicalSpace Set Metric Module Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- The function `a (ℓ(x) − c)²` as a polynomial of parabolic degree two. -/
theorem square_eq_parabPoly {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) (a c : ℝ) (z : ℝ × E) : (fun y : ℝ × E ↦ a * (ℓ y.2 - c) ^ 2) =
      parabPoly z (a * (ℓ z.2 - c) ^ 2) ((2 * a * (ℓ z.2 - c)) • ℓ) (squareForm ℓ a) 0 := by
  funext y
  rw [parabPoly, zero_mul, add_zero, ← square_eq_quadPoly]

/-- **The square with a given value of the operator.** For every `g₀` there is a multiple `p` of
`(ℓ(x) − c)²` with `∂ₜp − tr(A₀ D²p) = g₀`, which is at most `2 ρ² |g₀| / λ` at distances up to `ρ`
from a point that is close to the hyperplane. -/
theorem exists_square_of_operator_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {A₀ : E →L[ℝ] E} {lam : ℝ}
    (hlam : 0 < lam) (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) (c g₀ : ℝ) :
    ∃ a : ℝ, (∀ y : ℝ × E, timeDeriv (fun y : ℝ × E ↦ a * (ℓ y.2 - c) ^ 2) y -
        hessianTrace A₀ (spaceFDeriv (spaceFDeriv fun y : ℝ × E ↦ a * (ℓ y.2 - c) ^ 2) y) = g₀) ∧
      ∀ (z y : ℝ × E) (ρ : ℝ), 0 ≤ ρ → |ℓ z.2 - c| ≤ ‖ℓ‖ * ρ → ‖y.2 - z.2‖ ≤ ρ →
        |a * (ℓ y.2 - c) ^ 2| ≤ 2 / lam * (ρ ^ 2 * |g₀|) := by
  obtain ⟨a, ha, hab⟩ := exists_square_of_hessianTrace_eq hℓ hlam hlow c g₀
  refine ⟨a, fun y ↦ ?_, fun z y ρ ↦ hab z.2 y.2 ρ⟩
  have h1 : timeDeriv (fun y : ℝ × E ↦ a * (ℓ y.2 - c) ^ 2) y = 0 := by simp [timeDeriv]
  have h2 : spaceFDeriv (spaceFDeriv fun y : ℝ × E ↦ a * (ℓ y.2 - c) ^ 2) y = squareForm ℓ a :=
    fderiv_fderiv_square y.2
  rw [h1, h2, zero_sub, ha]

/-- **The values of an odd extension** on `Q_r(z)`, `z ∈ H`, are, up to the sign, values of the
function at points of `Q̄_{Lr}(z) ∩ H`, if the reflection along `v` increases distances at most by
the factor `L`. -/
theorem exists_abs_spaceReflectGlue_eq {z y : ℝ × 𝔼 d} {r L c : ℝ} {ℓ : (𝔼 d) →L[ℝ] ℝ} {v : 𝔼 d}
    (hv : ℓ v = 1) (hL1 : 1 ≤ L) (hvL : reflectionBound ℓ v ≤ L) (hr : 0 ≤ r) (hz : c < ℓ z.2)
    (hy : y ∈ cylinder z r) (hyc : ℓ y.2 ≠ c) :
    ∃ y' ∈ closedCylinder z (L * r) ∩ halfSpace (spaceForm ℓ) c, ∀ g : ℝ × (𝔼 d) → ℝ,
      |spaceReflectGlue ℓ hv c g (fun y ↦ -g y) y| = |g y'| := by
  have hrL : r ≤ L * r := le_mul_of_one_le_left hr hL1
  have hy' := closedCylinder_subset_closedCylinder z hr hrL (cylinder_subset_closedCylinder z r hy)
  rcases lt_or_gt_of_ne hyc with hyc | hyc
  · refine ⟨(y.1, hyperplaneReflection ℓ hv c y.2), ⟨⟨hy'.1, mem_closedBall.2 ?_⟩, ?_⟩, fun g ↦ by
      rw [spaceReflectGlue_of_le hv hyc.le, abs_neg]⟩
    · exact (dist_hyperplaneReflection_le hv c hz.le hyc.le).trans
        (mul_le_mul hvL (mem_ball.1 hy.2).le dist_nonneg (zero_le_one.trans hL1))
    · change c < ℓ (hyperplaneReflection ℓ hv c y.2)
      rw [apply_hyperplaneReflection]
      linarith
  · exact ⟨y, ⟨hy', hyc⟩, fun g ↦ by rw [spaceReflectGlue_of_lt hv hyc]⟩

/-- **The odd extension near the hyperplane.** Let `w` be of class `C^{2,1}` near `Q̄_ρ(z) ∩ H` with
zero boundary values and `|∂ₜw − tr(A₀ D²w)| ≤ M (d(·, z)/ρ)^α`, and let the reflection along `v`
leave `A₀` invariant and increase distances at most by the factor `L`. Then `w` has an extension to
`Q_{ρ/L}(z)` which is a weak solution with a right side bounded by `M (r/(ρ/L))^α` on `Q_r(z)`, and
which has the same bound as `w`. -/
theorem exists_odd_extension {U : Set (ℝ × 𝔼 d)} {z : ℝ × 𝔼 d} {ρ L M X K c α : ℝ}
    {ℓ : (𝔼 d) →L[ℝ] ℝ} {v : 𝔼 d} {A₀ : (𝔼 d) →L[ℝ] 𝔼 d} {w : ℝ × (𝔼 d) → ℝ} (hv : ℓ v = 1)
    (hrefl : reflectCoeff ℓ v A₀ = A₀) (hL1 : 1 ≤ L) (hvL : reflectionBound ℓ v ≤ L)
    (hU : IsOpen U) (hsub : closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) c ⊆ U) (hρ : 0 < ρ)
    (hM : 0 ≤ M) (hα : 0 < α) (hz : c < ℓ z.2) (hw : IsC21On w U)
    (hG : ∀ y ∈ closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) c, |timeDeriv w y -
      hessianTrace A₀ (spaceFDeriv (spaceFDeriv w) y)| ≤ M * (parabolicDist y z / ρ) ^ α)
    (hX : ∀ y ∈ closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) c, |w y| ≤ X)
    (hK : ∀ y ∈ closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) c, ‖spaceFDeriv w y‖ ≤ K)
    (h0 : ∀ t ∈ Ioo (z.1 - ρ ^ 2) z.1, ∀ x ∈ ball z.2 ρ, ℓ x = c →
      Tendsto (fun x ↦ w (t, x)) (𝓝[halfSpace ℓ c] x) (𝓝 0)) :
    ∃ (g' w' : ℝ × (𝔼 d) → ℝ) (Dw' : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ),
      IsWeakSolution (z.1 - (ρ / L) ^ 2) z.1 (openBall z.2 (ρ / L)) (fun _ ↦ A₀) 0 g' 0 w' Dw' ∧
      AEStronglyMeasurable g' (volume.restrict (cylinder z (ρ / L))) ∧
      (∀ r, 0 < r → r ≤ ρ / L → ∀ᵐ y ∂volume.restrict (cylinder z r),
        |g' y - 0| ≤ M * (r / (ρ / L)) ^ α) ∧
      (∀ᵐ y ∂volume.restrict (cylinder z (ρ / L)), |w' y| ≤ X) ∧
      ∀ y, c < ℓ y.2 → w' y = w y := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hρ'0 : 0 < ρ / L := by positivity
  have hρρ : ρ / L ≤ ρ := div_le_self hρ.le hL1
  have hLr : ∀ {r}, r ≤ ρ / L → L * r ≤ ρ := fun h ↦ (le_div_iff₀' hL0).1 h
  have hIoo : ∀ t ∈ Ioo (z.1 - (ρ / L) ^ 2) z.1, t ∈ Ioo (z.1 - ρ ^ 2) z.1 := fun t ht ↦
    ⟨lt_of_le_of_lt (by gcongr) ht.1, ht.2⟩
  have hmem : ∀ t ∈ Ioo (z.1 - (ρ / L) ^ 2) z.1, ∀ x ∈ ball z.2 ρ, c < ℓ x →
      (t, x) ∈ closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) c := fun t ht x hx hxc ↦
    ⟨⟨Ioo_subset_Icc_self (hIoo t ht), ball_subset_closedBall hx⟩, hxc⟩
  have hSB : ∀ x ∈ ball z.2 (ρ / L), ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ ball z.2 ρ :=
    fun x hx hxc ↦ hyperplaneReflection_mem_ball hv hL0 hvL hz.le hx hxc
  have hs := isWeakSolution_spaceReflectGlue (T₀ := z.1 - (ρ / L) ^ 2) (T₁ := z.1) hv hrefl hρρ hSB
    hU hw (fun t ht x hx hxc ↦ hsub (hmem t ht x hx hxc))
    (fun t ht x hx hxc ↦ hX _ (hmem t ht x hx hxc))
    (fun t ht x hx hxc ↦ hK _ (hmem t ht x hx hxc)) (G := M)
    (fun t ht x hx hxc ↦ (hG _ (hmem t ht x hx hxc)).trans (mul_le_of_le_one_right hM
      (Real.rpow_le_one (div_nonneg (parabolicDist_nonneg _ _) hρ.le) ((div_le_one hρ).2
        (parabolicDist_le_of_mem_closedCylinder hρ.le (hmem t ht x hx hxc).1)) hα.le)))
    fun t ht x hx hxc ↦ h0 t (hIoo t ht) x hx hxc
  set g : ℝ × (𝔼 d) → ℝ := fun y ↦
    timeDeriv w y - hessianTrace A₀ (spaceFDeriv (spaceFDeriv w) y) with hg
  have hne : ∀ᵐ y : ℝ × 𝔼 d, ℓ y.2 ≠ c :=
    ae_apply_ne (ℓ := spaceForm ℓ) (v := ((0 : ℝ), v)) (c := c) (spaceForm_dir hv)
  refine ⟨_, _, _, hs, ?_, fun r hr hrρ ↦ ?_, ?_, fun y hy ↦ spaceReflectGlue_of_lt hv hy⟩
  · set Q := timeCylinder (z.1 - (ρ / L) ^ 2) z.1 ⟨ball z.2 ρ, isOpen_ball⟩
    have hg0 : AEStronglyMeasurable g
        (volume.restrict (Q ⊓ halfSpace (spaceForm ℓ) c : Opens (ℝ × 𝔼 d))) :=
      ((hw.continuousOn_timeDeriv_sub_hessianTrace A₀).mono
        fun (y : ℝ × 𝔼 d) (hy : y ∈ Q ⊓ halfSpace (spaceForm ℓ) c) ↦
          hsub (hmem y.1 hy.1.1 y.2 hy.1.2 hy.2)).aestronglyMeasurable
            (Opens.isOpen _).measurableSet
    rw [restrict_cylinder, spaceReflectGlue_eq]
    refine aestronglyMeasurable_reflectGlue (ℓ := spaceForm ℓ) (v := ((0 : ℝ), v))
      (spaceForm_dir hv) (fun y hy hyc ↦ ?_)
      (timeCylinder_mono le_rfl le_rfl (ball_subset_ball hρρ)) hg0 hg0.neg
    rw [hyperplaneReflection_spaceForm hv]
    exact ⟨hy.1, hSB y.2 hy.2 hyc⟩
  · filter_upwards [ae_restrict_mem (measurableSet_cylinder z r), ae_restrict_of_ae hne]
      with y hy hyc
    obtain ⟨y', hy', h⟩ := exists_abs_spaceReflectGlue_eq hv hL1 hvL hr.le hz hy hyc
    have h1 := parabolicDist_nonneg y' z
    have h2 := parabolicDist_le_of_mem_closedCylinder (by positivity) hy'.1
    rw [sub_zero, h, show r / (ρ / L) = L * r / ρ by field_simp]
    refine (hG y' ⟨closedCylinder_subset_closedCylinder z (by positivity) (hLr hrρ) hy'.1,
      hy'.2⟩).trans ?_
    gcongr
  · filter_upwards [ae_restrict_mem (measurableSet_cylinder z _), ae_restrict_of_ae hne]
      with y hy hyc
    obtain ⟨y', hy', h⟩ := exists_abs_spaceReflectGlue_eq hv hL1 hvL hρ'0.le hz hy hyc
    exact (h w).trans_le (hX y' ⟨closedCylinder_subset_closedCylinder z (by positivity)
      (hLr le_rfl) hy'.1, hy'.2⟩)

/-- **The extension to a full cylinder.** Let `u` be of class `C^{2,1}` near `Q̄_ρ(z) ∩ H` with zero
boundary values, and let `G = ∂ₜu − tr(A₀ D²u)` be Hölder continuous at `z`. Then there is a
multiple of `(ℓ(x) − c)²` such that its difference to `u` has an extension from `H` to `Q_{ρ/L}(z)`
which is a weak solution with a right side that is Hölder continuous at `z`. If the cylinder is
contained in `H`, this is `u`, and otherwise it is an odd extension. -/
theorem exists_extension_sub_square {U : Set (ℝ × 𝔼 d)} {z : ℝ × 𝔼 d} {ρ L M X K c α lam : ℝ}
    {ℓ : (𝔼 d) →L[ℝ] ℝ} {v : 𝔼 d} {A₀ : (𝔼 d) →L[ℝ] 𝔼 d} {u G : ℝ × (𝔼 d) → ℝ} (hv : ℓ v = 1)
    (hrefl : reflectCoeff ℓ v A₀ = A₀) (hL1 : 1 ≤ L) (hvL : reflectionBound ℓ v ≤ L)
    (hlam : 0 < lam) (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ)
    (hU : IsOpen U) (hsub : closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) c ⊆ U) (hρ : 0 < ρ)
    (hM : 0 ≤ M) (hα : 0 < α) (hz : c < ℓ z.2) (hu : IsC21On u U)
    (hGu : G = fun y ↦ timeDeriv u y - hessianTrace A₀ (spaceFDeriv (spaceFDeriv u) y))
    (hG : ∀ y ∈ closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) c,
      |G y - G z| ≤ M * (parabolicDist y z / ρ) ^ α)
    (hX : ∀ y ∈ closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) c, |u y| ≤ X)
    (hK : ∀ y ∈ closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) c, ‖spaceFDeriv u y‖ ≤ K)
    (h0 : ∀ t ∈ Ioo (z.1 - ρ ^ 2) z.1, ∀ x ∈ ball z.2 ρ, ℓ x = c →
      Tendsto (fun x ↦ u (t, x)) (𝓝[halfSpace ℓ c] x) (𝓝 0)) :
    ∃ (a g₀ : ℝ) (g' w' : ℝ × (𝔼 d) → ℝ) (Dw' : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ), |g₀| ≤ |G z| ∧
      IsWeakSolution (z.1 - (ρ / L) ^ 2) z.1 (openBall z.2 (ρ / L)) (fun _ ↦ A₀) 0 g' 0 w' Dw' ∧
      AEStronglyMeasurable g' (volume.restrict (cylinder z (ρ / L))) ∧
      (∀ r, 0 < r → r ≤ ρ / L → ∀ᵐ y ∂volume.restrict (cylinder z r),
        |g' y - g₀| ≤ M * (r / (ρ / L)) ^ α) ∧
      (∀ᵐ y ∂volume.restrict (cylinder z (ρ / L)), |w' y| ≤ X + 2 / lam * (ρ ^ 2 * |G z|)) ∧
      ∀ y, c < ℓ y.2 → w' y = u y - a * (ℓ y.2 - c) ^ 2 := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hρ'0 : 0 < ρ / L := by positivity
  have hρρ : ρ / L ≤ ρ := div_le_self hρ.le hL1
  by_cases hfar : ‖ℓ‖ * (ρ / L) < ℓ z.2 - c
  · have hsub' : closedCylinder z (ρ / L) ⊆ closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) c :=
      fun y hy ↦ ⟨closedCylinder_subset_closedCylinder z hρ'0.le hρρ hy,
        closedBall_subset_halfSpace hfar hy.2⟩
    have hcyl : ∀ {r}, 0 < r → r ≤ ρ / L → cylinder z r ⊆ closedCylinder z (ρ / L) :=
      fun hr hrρ ↦ (cylinder_subset_closedCylinder z _).trans
        (closedCylinder_subset_closedCylinder z hr.le hrρ)
    refine ⟨0, G z, G, u, _, le_rfl, hGu ▸ hu.isWeakSolution hU A₀ isBounded_ball ((Set.prod_mono
      Subset.rfl closure_ball_subset_closedBall).trans (hsub'.trans hsub)), ?_, fun r hr hrρ ↦
        ae_restrict_of_forall_mem (measurableSet_cylinder z r) fun y hy ↦ ?_,
      ae_restrict_of_forall_mem (measurableSet_cylinder z _) fun y hy ↦
        (hX y (hsub' (hcyl hρ'0 le_rfl hy))).trans (le_add_of_nonneg_right (by positivity)),
      fun y _ ↦ by rw [zero_mul, sub_zero]⟩
    · rw [hGu]
      exact ((hu.continuousOn_timeDeriv_sub_hessianTrace A₀).mono ((hcyl hρ'0 le_rfl).trans
        (hsub'.trans hsub))).aestronglyMeasurable (measurableSet_cylinder z _)
    · have h1 := parabolicDist_nonneg y z
      have h2 := parabolicDist_le_of_mem_closedCylinder hr.le
        (cylinder_subset_closedCylinder z r hy)
      exact (hG y (hsub' (hcyl hr hrρ hy))).trans (by gcongr)
  have hzρ : |ℓ z.2 - c| ≤ ‖ℓ‖ * ρ := by
    rw [abs_of_pos (sub_pos.2 hz)]
    exact (not_lt.1 hfar).trans (by gcongr)
  have hℓ : ℓ ≠ 0 := fun h ↦ by simp [h] at hv
  obtain ⟨a, hpG, hpb⟩ := exists_square_of_operator_eq hℓ hlam hlow c (G z)
  set p : ℝ × (𝔼 d) → ℝ := fun y ↦ a * (ℓ y.2 - c) ^ 2 with hp
  have hpC : ContDiff ℝ 2 p := by fun_prop
  obtain ⟨hw, hwt, hwx, hwxx⟩ := hu.add_smul hU (hpC.contDiffOn.isC21On hU) (-1)
  have e : (fun y ↦ u y + (-1 : ℝ) • p y) = fun y ↦ u y - p y := by
    funext y
    rw [neg_one_smul, sub_eq_add_neg]
  rw [e] at hw hwt hwx hwxx
  obtain ⟨K₂, hK₂⟩ := (isCompact_closedCylinder z ρ).exists_bound_of_continuousOn
    ((hpC.contDiffOn.isC21On isOpen_univ).continuousOn_spaceFDeriv.mono (subset_univ _))
  refine ⟨a, 0, ?_⟩
  simp only [abs_zero, abs_nonneg, true_and]
  refine exists_odd_extension (K := K + K₂) hv hrefl hL1 hvL hU hsub hρ hM hα hz hw
    (fun y hy ↦ ?_) (fun y hy ↦ (abs_sub _ _).trans (add_le_add (hX y hy)
      (hpb z y ρ hρ.le hzρ (mem_closedBall_iff_norm.1 hy.1.2)))) (fun y hy ↦ ?_)
    fun t ht x hx hxc ↦ ?_
  · have h1 := hG y hy
    rw [← hpG y, hGu] at h1
    rw [hwt (hsub hy), hwxx (hsub hy), hessianTrace_add, hessianTrace_smul]
    convert h1 using 2
    simp only [smul_eq_mul]
    ring
  · rw [hwx (hsub hy)]
    refine (norm_add_le _ _).trans (add_le_add (hK y hy) ?_)
    rw [neg_one_smul, norm_neg]
    exact hK₂ y hy.1
  · have h2 : Continuous fun x ↦ p (t, x) := by fun_prop
    simpa [hp, hxc] using (h0 t ht x hx hxc).sub ((h2.tendsto x).mono_left nhdsWithin_le_nhds)

/-- **Approximation by polynomials up to a flat lateral boundary.** Let `u` be of class `C^{2,1}`
near `Q̄_ρ(z) ∩ H`, `z ∈ H`, with zero boundary values at the hyperplane and `|u| ≤ X`, and let
`G = ∂ₜu − tr(A₀ D²u)` with a constant symmetric matrix `A₀` satisfy
`|G(y) − G(z)| ≤ M (d(y, z)/ρ)^α`. Then a polynomial of parabolic degree two approximates `u` on
`Q_r(z) ∩ H` with the error `C (X + ρ² |G(z)| + ρ² M) (r/ρ)^{2+α}` for all `r ≤ σ ρ`. The bound `K`
of the gradient does not enter the estimate. -/
theorem exists_parabolic_approximation_halfSpace (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ σ C : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < C ∧ ∀ (U : Set (ℝ × 𝔼 d)) (z : ℝ × 𝔼 d) (ρ M X K c : ℝ)
      (ℓ : (𝔼 d) →L[ℝ] ℝ) (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (u : ℝ × (𝔼 d) → ℝ), IsOpen U →
      closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) c ⊆ U → 0 < ρ → 0 ≤ M → ℓ ≠ 0 → c < ℓ z.2 →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      (∀ ξ η, inner ℝ (A₀ ξ) η = inner ℝ ξ (A₀ η)) → IsC21On u U →
      (∀ y ∈ closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) c,
        |(timeDeriv u y - hessianTrace A₀ (spaceFDeriv (spaceFDeriv u) y)) -
          (timeDeriv u z - hessianTrace A₀ (spaceFDeriv (spaceFDeriv u) z))| ≤
            M * (parabolicDist y z / ρ) ^ α) →
      (∀ y ∈ closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) c, |u y| ≤ X) →
      (∀ y ∈ closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) c, ‖spaceFDeriv u y‖ ≤ K) →
      (∀ t ∈ Ioo (z.1 - ρ ^ 2) z.1, ∀ x ∈ ball z.2 ρ, ℓ x = c →
        Tendsto (fun x ↦ u (t, x)) (𝓝[halfSpace ℓ c] x) (𝓝 0)) →
      ∃ e l B a, (∀ v v', B v v' = B v' v) ∧ ∀ r, 0 < r → r ≤ σ * ρ →
        ∀ y ∈ cylinder z r ∩ halfSpace (spaceForm ℓ) c, |u y - parabPoly z e l B a y| ≤
          C * (X + ρ ^ 2 * |timeDeriv u z - hessianTrace A₀ (spaceFDeriv (spaceFDeriv u) z)| +
            ρ ^ 2 * M) * (r / ρ) ^ (2 + α) := by
  obtain ⟨C, hC, happ⟩ := exists_parabolic_approximation d hα hα1 hlam Lam
  set L : ℝ := 1 + 2 * (|Lam| / lam) with hL
  have hL1 : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  refine ⟨1 / L, C * (2 + 2 / lam) * L ^ (2 + α), by positivity, (div_le_one hL0).2 hL1,
    by positivity, fun U z ρ M X K c ℓ A₀ u hU hsub hρ hM hℓ hz hlow hup hsym hu hG hX hK h0 ↦ ?_⟩
  obtain ⟨G, hGu⟩ : ∃ G, G = fun y ↦ timeDeriv u y -
    hessianTrace A₀ (spaceFDeriv (spaceFDeriv u) y) := ⟨_, rfl⟩
  have hGz := congrFun hGu z
  rw [← hGz]
  have hX0 : 0 ≤ X := (abs_nonneg _).trans (hX z ⟨mem_closedCylinder_self z hρ.le, hz⟩)
  have hρρ : ρ / L ≤ ρ := div_le_self hρ.le hL1
  obtain ⟨v, hv, hrefl, hvL⟩ := exists_conormal hℓ hlam hlow (hup.trans (le_abs_self _)) hsym
  obtain ⟨a, g₀, g', w', _, hg₀, hs, hg'm, hosc, hw'X, hw'e⟩ := exists_extension_sub_square hv hrefl
    hL1 hvL hlam hlow hU hsub hρ hM hα hz hu hGu (by rw [hGu]; exact hG) hX hK h0
  obtain ⟨e, l, B, b, hB, h⟩ := happ z (ρ / L) g₀ M _ A₀ g' w' _ (by positivity) hM
    (by positivity) hlow hup hs hg'm hosc hw'X
  refine ⟨e + a * (ℓ z.2 - c) ^ 2, l + (2 * a * (ℓ z.2 - c)) • ℓ, B + squareForm ℓ a, b + 0,
    fun v v' ↦ ?_, fun r hr hrρ y hy ↦ ?_⟩
  · simp only [add_apply, squareForm_apply, hB v v']
    ring
  replace hrρ : r ≤ ρ / L := hrρ.trans_eq (by ring)
  have hwm : AEStronglyMeasurable w' (volume.restrict (cylinder z r)) := by
    have h1 := hs.1.memLp.aestronglyMeasurable
    rw [← restrict_cylinder] at h1
    exact h1.mono_measure (Measure.restrict_mono (cylinder_subset_cylinder z hr.le hrρ) le_rfl)
  have hwc : ContinuousOn (w' - parabPoly z e l B b)
      (cylinder z r ∩ halfSpace (spaceForm ℓ) c) := by
    refine ContinuousOn.sub (ContinuousOn.congr (f := fun y ↦ u y - a * (ℓ y.2 - c) ^ 2)
      ((hu.continuousOn.mono ?_).sub (by fun_prop)) fun y hy ↦ hw'e y hy.2)
      continuous_parabPoly.continuousOn
    exact (inter_subset_inter_left _ ((cylinder_subset_closedCylinder z r).trans
      (closedCylinder_subset_closedCylinder z hr.le (hrρ.trans hρρ)))).trans hsub
  -- from the bound almost everywhere to the bound
  have h2 := ae_restrict_of_ae_restrict_of_subset (inter_subset_left :
    cylinder z r ∩ halfSpace (spaceForm ℓ) c ⊆ cylinder z r) ((eLpNorm_top_avgMeasure_le_iff hr
      (by positivity) (hwm.sub continuous_parabPoly.aestronglyMeasurable)).1 (h r hr hrρ))
  rw [cylinder_inter_halfSpace] at hwc h2 hy
  have h1 := forall_abs_le_of_ae_prod (sub_lt_self z.1 (sq_pos_of_pos hr))
    (isOpen_ball.inter (halfSpace ℓ c).isOpen) hwc h2 y hy
  rw [Pi.sub_apply, hw'e y hy.2.2, sub_right_comm, sub_sub, div_div_rpow_eq hr.le hρ.le hL0.le]
      at h1
  rw [← parabPoly_add, ← square_eq_parabPoly, Pi.add_apply]
  refine h1.trans ?_
  have h3 : X + 2 / lam * (ρ ^ 2 * |G z|) + (ρ / L) ^ 2 * |g₀| + (ρ / L) ^ 2 * M ≤
      (2 + 2 / lam) * (X + ρ ^ 2 * |G z| + ρ ^ 2 * M) := by
    calc _ ≤ X + 2 / lam * (ρ ^ 2 * |G z|) + ρ ^ 2 * |G z| + ρ ^ 2 * M := by gcongr
      _ ≤ X + 2 / lam * (ρ ^ 2 * |G z|) + ρ ^ 2 * |G z| + ρ ^ 2 * M + (X + ρ ^ 2 * |G z| +
            ρ ^ 2 * M + 2 / lam * (X + ρ ^ 2 * M)) := le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  calc _ ≤ C * ((2 + 2 / lam) * (X + ρ ^ 2 * |G z| + ρ ^ 2 * M)) *
        (L ^ (2 + α) * (r / ρ) ^ (2 + α)) := by gcongr
    _ = _ := by ring

end EllipticRegularity.Parabolic
