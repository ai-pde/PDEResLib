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
  set n := (InnerProductSpace.toDual ℝ E).symm ℓ with hn
  have hnn : ‖n‖ = ‖ℓ‖ := LinearIsometryEquiv.norm_map _ _
  have hℓ0 : 0 < ‖ℓ‖ := norm_pos_iff.2 hℓ
  set t := inner ℝ (A₀ n) n with ht
  have ht1 : lam * ‖ℓ‖ ^ 2 ≤ t := hnn ▸ hlow n
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht1
  refine ⟨-(g₀ / (2 * t)), fun y ↦ ?_, fun z y ρ hρ hz hy ↦ ?_⟩
  · have h1 : timeDeriv (fun y : ℝ × E ↦ -(g₀ / (2 * t)) * (ℓ y.2 - c) ^ 2) y = 0 := by
      simp [timeDeriv]
    have h2 : spaceFDeriv (spaceFDeriv fun y : ℝ × E ↦ -(g₀ / (2 * t)) * (ℓ y.2 - c) ^ 2) y =
        squareForm ℓ (-(g₀ / (2 * t))) := fderiv_fderiv_square y.2
    rw [h1, h2, hessianTrace_squareForm A₀ fun x ↦ (InnerProductSpace.toDual_symm_apply).symm,
      ← hn, ← ht]
    field_simp
    ring
  · have h1 : |ℓ y.2 - c| ≤ 2 * (‖ℓ‖ * ρ) := by
      have h2 : |ℓ (y.2 - z.2)| ≤ ‖ℓ‖ * ρ := (ℓ.le_opNorm _).trans (by gcongr)
      have h3 : ℓ y.2 - c = ℓ (y.2 - z.2) + (ℓ z.2 - c) := by rw [map_sub]; ring
      rw [h3]
      exact (abs_add_le _ _).trans (by linarith)
    calc |-(g₀ / (2 * t)) * (ℓ y.2 - c) ^ 2| = |g₀| / (2 * t) * |ℓ y.2 - c| ^ 2 := by
          rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * t), abs_pow]
      _ ≤ |g₀| / (2 * (lam * ‖ℓ‖ ^ 2)) * (2 * (‖ℓ‖ * ρ)) ^ 2 := by gcongr
      _ = _ := by field_simp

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
  set H : Set (ℝ × 𝔼 d) := ((halfSpace (spaceForm ℓ) c : Opens (ℝ × 𝔼 d)) :
    Set (ℝ × 𝔼 d)) with hH
  set ρ' := ρ / L with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  have hρρ : ρ' ≤ ρ := div_le_self hρ.le hL1
  have hIoo : ∀ t ∈ Ioo (z.1 - ρ' ^ 2) z.1, t ∈ Ioo (z.1 - ρ ^ 2) z.1 := fun t ht ↦
    ⟨lt_of_le_of_lt (by gcongr) ht.1, ht.2⟩
  have hmem : ∀ t ∈ Ioo (z.1 - ρ' ^ 2) z.1, ∀ x ∈ ball z.2 ρ, c < ℓ x →
      (t, x) ∈ closedCylinder z ρ ∩ H := fun t ht x hx hxc ↦
    ⟨⟨Ioo_subset_Icc_self (hIoo t ht), ball_subset_closedBall hx⟩, hxc⟩
  have hSB : ∀ x ∈ ball z.2 ρ', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ ball z.2 ρ :=
    fun x hx hxc ↦ hyperplaneReflection_mem_ball hv hL0 hvL hz.le hx hxc
  have hs := isWeakSolution_spaceReflectGlue (T₀ := z.1 - ρ' ^ 2) (T₁ := z.1) hv hrefl hρρ hSB hU
    hw (fun t ht x hx hxc ↦ hsub (hmem t ht x hx hxc))
    (fun t ht x hx hxc ↦ hX _ (hmem t ht x hx hxc))
    (fun t ht x hx hxc ↦ hK _ (hmem t ht x hx hxc)) (G := M)
    (fun t ht x hx hxc ↦ (hG _ (hmem t ht x hx hxc)).trans (by
      refine mul_le_of_le_one_right hM (Real.rpow_le_one
        (div_nonneg (parabolicDist_nonneg _ _) hρ.le) ((div_le_one hρ).2 ?_) hα.le)
      exact parabolicDist_le_of_mem_closedCylinder hρ.le (hmem t ht x hx hxc).1))
    fun t ht x hx hxc ↦ h0 t (hIoo t ht) x hx hxc
  set g : ℝ × (𝔼 d) → ℝ := fun y ↦
    timeDeriv w y - hessianTrace A₀ (spaceFDeriv (spaceFDeriv w) y) with hg
  set w' := spaceReflectGlue ℓ hv c w fun y ↦ -w y with hw'
  set g' := spaceReflectGlue ℓ hv c g fun y ↦ -g y with hg'
  -- reflected points
  have hrpt : ∀ {r}, 0 < r → r ≤ ρ' → ∀ y ∈ cylinder z r, ℓ y.2 < c →
      (y.1, hyperplaneReflection ℓ hv c y.2) ∈ closedCylinder z ρ ∩ H ∧
        parabolicDist (y.1, hyperplaneReflection ℓ hv c y.2) z ≤ L * r := by
    intro r hr hrρ y hy hyc
    have h1 : dist (hyperplaneReflection ℓ hv c y.2) z.2 ≤ L * r :=
      (dist_hyperplaneReflection_le hv c hz.le hyc.le).trans
        (mul_le_mul hvL (mem_ball.1 hy.2).le dist_nonneg hL0.le)
    have h2 : (y.1, hyperplaneReflection ℓ hv c y.2) ∈ closedCylinder z (L * r) := by
      refine ⟨⟨?_, hy.1.2⟩, mem_closedBall.2 h1⟩
      have h3 : r ^ 2 ≤ (L * r) ^ 2 := by
        gcongr
        exact le_mul_of_one_le_left hr.le hL1
      linarith [hy.1.1]
    have h4 : L * r ≤ ρ := by
      calc L * r ≤ L * ρ' := by gcongr
        _ = ρ := by rw [hρ']; field_simp
    refine ⟨⟨closedCylinder_subset_closedCylinder z (by positivity) h4 h2, ?_⟩,
      parabolicDist_le_of_mem_closedCylinder (by positivity) h2⟩
    change c < ℓ (hyperplaneReflection ℓ hv c y.2)
    rw [apply_hyperplaneReflection]
    linarith
  have hcylH : ∀ {r}, 0 < r → r ≤ ρ' → ∀ y ∈ cylinder z r, c < ℓ y.2 →
      y ∈ closedCylinder z ρ ∩ H := fun hr hrρ y hy hyc ↦
    ⟨closedCylinder_subset_closedCylinder z hr.le (hrρ.trans hρρ)
      (cylinder_subset_closedCylinder z _ hy), hyc⟩
  have hne : ∀ᵐ y : ℝ × 𝔼 d, ℓ y.2 ≠ c :=
    ae_apply_ne (ℓ := spaceForm ℓ) (v := ((0 : ℝ), v)) (c := c) (spaceForm_dir hv)
  have hosc : ∀ r, 0 < r → r ≤ ρ' → ∀ᵐ y ∂volume.restrict (cylinder z r),
      |g' y - 0| ≤ M * (r / ρ') ^ α := fun r hr hrρ ↦ by
    filter_upwards [ae_restrict_mem (measurableSet_cylinder z r), ae_restrict_of_ae hne]
      with y hy hyc
    rw [sub_zero]
    rcases lt_or_gt_of_ne hyc with hyc | hyc
    · obtain ⟨h1, h2⟩ := hrpt hr hrρ y hy hyc
      rw [hg', spaceReflectGlue_of_le hv hyc.le, abs_neg]
      refine (hG _ h1).trans ?_
      have h3 := parabolicDist_nonneg (y.1, hyperplaneReflection ℓ hv c y.2) z
      have h4 : r / ρ' = L * r / ρ := by rw [hρ']; field_simp
      rw [h4]
      gcongr
    · rw [hg', spaceReflectGlue_of_lt hv hyc]
      refine (hG _ (hcylH hr hrρ y hy hyc)).trans ?_
      have h3 := parabolicDist_nonneg y z
      have h4 := parabolicDist_le_of_mem_closedCylinder hr.le
        (cylinder_subset_closedCylinder z r hy)
      gcongr
  have hw'X : ∀ᵐ y ∂volume.restrict (cylinder z ρ'), |w' y| ≤ X := by
    filter_upwards [ae_restrict_mem (measurableSet_cylinder z ρ'), ae_restrict_of_ae hne]
      with y hy hyc
    rcases lt_or_gt_of_ne hyc with hyc | hyc
    · rw [hw', spaceReflectGlue_of_le hv hyc.le, abs_neg]
      exact hX _ (hrpt hρ'0 le_rfl y hy hyc).1
    · rw [hw', spaceReflectGlue_of_lt hv hyc]
      exact hX _ (hcylH hρ'0 le_rfl y hy hyc)
  -- measurability
  set Q := timeCylinder (z.1 - ρ' ^ 2) z.1 ⟨ball z.2 ρ, isOpen_ball⟩ with hQ
  set Q' := timeCylinder (z.1 - ρ' ^ 2) z.1 ⟨ball z.2 ρ', isOpen_ball⟩ with hQ'
  have hQB : ∀ y ∈ Q', spaceForm ℓ y ≤ c →
      hyperplaneReflection (spaceForm ℓ) (spaceForm_dir hv) c y ∈ Q := fun y hy hyc ↦ by
    rw [hyperplaneReflection_spaceForm hv]
    exact ⟨hy.1, hSB y.2 hy.2 hyc⟩
  have hgc : ContinuousOn g U := by
    refine hw.continuousOn_timeDeriv.sub (continuousOn_finsetSum _ fun i _ ↦ ?_)
    exact (hw.continuousOn_spaceFDeriv_two.clm_apply continuousOn_const).clm_apply
      continuousOn_const
  have hg0 : AEStronglyMeasurable g
      (volume.restrict (Q ⊓ halfSpace (spaceForm ℓ) c : Opens (ℝ × 𝔼 d))) :=
    (hgc.mono fun (y : ℝ × 𝔼 d) (hy : y ∈ Q ⊓ halfSpace (spaceForm ℓ) c) ↦
      hsub (hmem y.1 hy.1.1 y.2 hy.1.2 hy.2)).aestronglyMeasurable (Opens.isOpen _).measurableSet
  have hg'm : AEStronglyMeasurable g' (volume.restrict (cylinder z ρ')) := by
    rw [restrict_cylinder, hg', spaceReflectGlue_eq]
    exact aestronglyMeasurable_reflectGlue (ℓ := spaceForm ℓ) (v := ((0 : ℝ), v))
      (spaceForm_dir hv) hQB
      (timeCylinder_mono le_rfl le_rfl (ball_subset_ball hρρ)) hg0 hg0.neg
  have hw'm : AEStronglyMeasurable w' (volume.restrict (cylinder z ρ')) := by
    rw [restrict_cylinder]
    exact hs.1.memLp.aestronglyMeasurable
  exact ⟨g', w', _, hs, hg'm, hosc, hw'X, fun y hy ↦ spaceReflectGlue_of_lt hv hy⟩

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
  set K₁ : ℝ := 2 + 2 / lam with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  refine ⟨1 / L, C * K₁ * L ^ (2 + α), by positivity, (div_le_one hL0).2 hL1, by positivity,
    fun U z ρ M X K c ℓ A₀ u hU hsub hρ hM hℓ hz hlow hup hsym hu hG hX hK h0 ↦ ?_⟩
  set H : Set (ℝ × 𝔼 d) := ((halfSpace (spaceForm ℓ) c : Opens (ℝ × 𝔼 d)) :
    Set (ℝ × 𝔼 d)) with hH
  set G := fun y ↦ timeDeriv u y - hessianTrace A₀ (spaceFDeriv (spaceFDeriv u) y) with hGdef
  change ∀ y ∈ closedCylinder z ρ ∩ H, |G y - G z| ≤ _ at hG
  change ∃ e l B a, (∀ v v', B v v' = B v' v) ∧ ∀ r, 0 < r → r ≤ 1 / L * ρ → ∀ y ∈ cylinder z r ∩ H,
    |u y - parabPoly z e l B a y| ≤ C * K₁ * L ^ (2 + α) * (X + ρ ^ 2 * |G z| + ρ ^ 2 * M) *
      (r / ρ) ^ (2 + α)
  have hzK : z ∈ closedCylinder z ρ ∩ H := ⟨mem_closedCylinder_self z hρ.le, hz⟩
  have hX0 : 0 ≤ X := (abs_nonneg _).trans (hX z hzK)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK z hzK)
  set ρ' := ρ / L with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  have hρρ : ρ' ≤ ρ := div_le_self hρ.le hL1
  have hLρ : 1 / L * ρ = ρ' := by rw [hρ']; ring
  set Y := X + ρ ^ 2 * |G z| + ρ ^ 2 * M with hY
  have hY0 : 0 ≤ Y := by positivity
  have hscale : ∀ r, 0 < r → (r / ρ') ^ (2 + α) = L ^ (2 + α) * (r / ρ) ^ (2 + α) := fun r hr ↦ by
    rw [← Real.mul_rpow hL0.le (by positivity)]
    congr 1
    rw [hρ']
    field_simp
  -- it suffices to extend a multiple of the solution to the full cylinder
  suffices h : ∃ e l B a, (∀ v v', B v v' = B v' v) ∧ ∀ r, 0 < r → r ≤ ρ' →
      ∀ y ∈ cylinder z r ∩ H, |u y - parabPoly z e l B a y| ≤
        C * (K₁ * Y) * (r / ρ') ^ (2 + α) by
    obtain ⟨e, l, B, a, hB, h⟩ := h
    refine ⟨e, l, B, a, hB, fun r hr hrρ y hy ↦ (h r hr (hrρ.trans_eq hLρ) y hy).trans_eq ?_⟩
    rw [hscale r hr]
    ring
  have hGc : ContinuousOn G U := by
    refine hu.continuousOn_timeDeriv.sub (continuousOn_finsetSum _ fun i _ ↦ ?_)
    exact (hu.continuousOn_spaceFDeriv_two.clm_apply continuousOn_const).clm_apply
      continuousOn_const
  -- from bounds almost everywhere to bounds
  have hfinal : ∀ {w p : ℝ × (𝔼 d) → ℝ} {r Z : ℝ}, 0 < r → r ≤ ρ' → 0 ≤ Z → Continuous p →
      AEStronglyMeasurable w (volume.restrict (cylinder z r)) →
      ContinuousOn w (cylinder z r ∩ H) →
      eLpNorm (w - p) ⊤ ((parabolic d).avgMeasure z r) ≤ ENNReal.ofReal Z →
      ∀ y ∈ cylinder z r ∩ H, |w y - p y| ≤ Z := by
    intro w p r Z hr hrρ hZ hp hwm hwc hwp
    have h1 := (eLpNorm_top_avgMeasure_le_iff hr hZ (hwm.sub hp.aestronglyMeasurable)).1 hwp
    have h2 := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left : cylinder z r ∩ H ⊆ cylinder z r) h1
    have h3 : ContinuousOn (w - p) (cylinder z r ∩ H) := hwc.sub hp.continuousOn
    rw [hH, cylinder_inter_halfSpace] at h2 h3 ⊢
    exact forall_abs_le_of_ae_prod (sub_lt_self z.1 (sq_pos_of_pos hr))
      (isOpen_ball.inter (halfSpace ℓ c).isOpen) h3 h2
  by_cases hfar : ‖ℓ‖ * ρ' < ℓ z.2 - c
  · -- the cylinder is contained in the half-space
    have hsub' : closedCylinder z ρ' ⊆ closedCylinder z ρ ∩ H := fun y hy ↦ by
      refine ⟨closedCylinder_subset_closedCylinder z hρ'0.le hρρ hy, ?_⟩
      change c < ℓ y.2
      have h1 : |ℓ (y.2 - z.2)| ≤ ‖ℓ‖ * ρ' :=
        (ℓ.le_opNorm _).trans (by gcongr; exact mem_closedBall_iff_norm.1 hy.2)
      rw [map_sub] at h1
      linarith [neg_abs_le (ℓ y.2 - ℓ z.2)]
    have hcyl : ∀ {r}, 0 < r → r ≤ ρ' → cylinder z r ⊆ closedCylinder z ρ' := fun hr hrρ ↦
      (cylinder_subset_closedCylinder z _).trans (closedCylinder_subset_closedCylinder z hr.le hrρ)
    have hsol := hu.isWeakSolution (T₀ := z.1 - ρ' ^ 2) (T₁ := z.1) (Ω := openBall z.2 ρ') hU A₀
      isBounded_ball ((Set.prod_mono Subset.rfl closure_ball_subset_closedBall).trans
        (hsub'.trans hsub))
    have hGm : AEStronglyMeasurable G (volume.restrict (cylinder z ρ')) :=
      (hGc.mono ((hcyl hρ'0 le_rfl).trans (hsub'.trans hsub))).aestronglyMeasurable
        (measurableSet_cylinder z ρ')
    obtain ⟨e, l, B, a, hB, h⟩ := happ z ρ' (G z) M X A₀ G u _ hρ'0 hM hX0 hlow hup hsol hGm
      (fun r hr hrρ ↦ (ae_restrict_iff' (measurableSet_cylinder z r)).2 (ae_of_all _ fun y hy ↦ by
        have h1 := parabolicDist_nonneg y z
        have h2 := parabolicDist_le_of_mem_closedCylinder hr.le
          (cylinder_subset_closedCylinder z r hy)
        exact (hG y (hsub' (hcyl hr hrρ hy))).trans (by gcongr)))
      ((ae_restrict_iff' (measurableSet_cylinder z ρ')).2 (ae_of_all _ fun y hy ↦
        hX y (hsub' (hcyl hρ'0 le_rfl hy))))
    refine ⟨e, l, B, a, hB, fun r hr hrρ ↦ ?_⟩
    have hcu : ContinuousOn u (cylinder z r) :=
      hu.continuousOn.mono ((hcyl hr hrρ).trans (hsub'.trans hsub))
    refine hfinal hr hrρ (by positivity) continuous_parabPoly
      (hcu.aestronglyMeasurable (measurableSet_cylinder z r)) (hcu.mono inter_subset_left)
      ((h r hr hrρ).trans (ENNReal.ofReal_le_ofReal ?_))
    gcongr
    calc X + ρ' ^ 2 * |G z| + ρ' ^ 2 * M ≤ Y := by rw [hY]; gcongr
      _ ≤ K₁ * Y := le_mul_of_one_le_left hY0 (by
          rw [hK₁]
          have : 0 < 2 / lam := by positivity
          linarith)
  · -- the cylinder is close to the hyperplane
    have hzρ : |ℓ z.2 - c| ≤ ‖ℓ‖ * ρ := by
      rw [abs_of_pos (sub_pos.2 hz)]
      exact (not_lt.1 hfar).trans (by gcongr)
    obtain ⟨v, hv, hrefl, hvL⟩ := exists_conormal hℓ hlam hlow (hup.trans (le_abs_self _)) hsym
    obtain ⟨a, hpG, hpb⟩ := exists_square_of_operator_eq hℓ hlam hlow c (G z)
    set p : ℝ × (𝔼 d) → ℝ := fun y ↦ a * (ℓ y.2 - c) ^ 2 with hp
    have hpC : ContDiff ℝ 2 p := by fun_prop
    have hpU : IsC21On p U := hpC.contDiffOn.isC21On hU
    obtain ⟨hw, hwt, hwx, hwxx⟩ := hu.add_smul hU hpU (-1)
    set w : ℝ × (𝔼 d) → ℝ := fun y ↦ u y + (-1 : ℝ) • p y with hwdef
    have hwG : ∀ y ∈ U, timeDeriv w y - hessianTrace A₀ (spaceFDeriv (spaceFDeriv w) y) =
        G y - G z := fun y hy ↦ by
      rw [hwt hy, hwxx hy, hessianTrace_add, hessianTrace_smul, ← hpG y, hGdef]
      simp only [smul_eq_mul]
      ring
    have hpV : IsC21On p univ := hpC.contDiffOn.isC21On isOpen_univ
    obtain ⟨K₂, hK₂⟩ := (isCompact_closedCylinder z ρ).exists_bound_of_continuousOn
      (hpV.continuousOn_spaceFDeriv.mono (subset_univ _))
    set X' := X + 2 / lam * (ρ ^ 2 * |G z|) with hX'
    have hX'0 : 0 ≤ X' := by positivity
    -- the bounds of `w`
    have hwX : ∀ y ∈ closedCylinder z ρ ∩ H, |w y| ≤ X' := fun y hy ↦ by
      have h1 : w y = u y - p y := by
        change u y + (-1 : ℝ) • p y = _
        rw [smul_eq_mul]
        ring
      rw [h1]
      exact (abs_sub _ _).trans (add_le_add (hX y hy)
        (hpb z y ρ hρ.le hzρ (mem_closedBall_iff_norm.1 hy.1.2)))
    have hwK : ∀ y ∈ closedCylinder z ρ ∩ H, ‖spaceFDeriv w y‖ ≤ K + K₂ := fun y hy ↦ by
      rw [hwx (hsub hy)]
      refine (norm_add_le _ _).trans (add_le_add (hK y hy) ?_)
      rw [norm_smul, norm_neg, norm_one, one_mul]
      exact hK₂ y hy.1
    have hwM : ∀ y ∈ closedCylinder z ρ ∩ H, |timeDeriv w y -
        hessianTrace A₀ (spaceFDeriv (spaceFDeriv w) y)| ≤ M * (parabolicDist y z / ρ) ^ α :=
      fun y hy ↦ by rw [hwG y (hsub hy)]; exact hG y hy
    have hw0 : ∀ t ∈ Ioo (z.1 - ρ ^ 2) z.1, ∀ x ∈ ball z.2 ρ, ℓ x = c →
        Tendsto (fun x ↦ w (t, x)) (𝓝[halfSpace ℓ c] x) (𝓝 0) := fun t ht x hx hxc ↦ by
        have h1 : Tendsto (fun x ↦ p (t, x)) (𝓝[halfSpace ℓ c] x) (𝓝 0) := by
          have h2 : Continuous fun x ↦ p (t, x) := by fun_prop
          have h3 : p (t, x) = 0 := by simp [hp, hxc]
          rw [← h3]
          exact (h2.tendsto x).mono_left nhdsWithin_le_nhds
        have h2 := (h0 t ht x hx hxc).add (h1.const_smul (-1 : ℝ))
        rwa [smul_zero, add_zero] at h2
    obtain ⟨g', w', _, hs, hg'm, hosc, hw'X, hw'e⟩ := exists_odd_extension hv hrefl hL1 hvL hU hsub
      hρ hM hα hz hw hwM hwX hwK hw0
    have hcylH : ∀ {r}, 0 < r → r ≤ ρ' → ∀ y ∈ cylinder z r, c < ℓ y.2 →
        y ∈ closedCylinder z ρ ∩ H := fun hr hrρ y hy hyc ↦
      ⟨closedCylinder_subset_closedCylinder z hr.le (hrρ.trans hρρ)
        (cylinder_subset_closedCylinder z _ hy), hyc⟩
    have hw'm : AEStronglyMeasurable w' (volume.restrict (cylinder z ρ')) := by
      rw [restrict_cylinder]
      exact hs.1.memLp.aestronglyMeasurable
    obtain ⟨e, l, B, b, hB, h⟩ := happ z ρ' 0 M X' A₀ g' w' _ hρ'0 hM hX'0 hlow hup hs hg'm hosc
      hw'X
    refine ⟨e + a * (ℓ z.2 - c) ^ 2, l + (2 * a * (ℓ z.2 - c)) • ℓ, B + squareForm ℓ a, b + 0,
      fun v v' ↦ ?_, fun r hr hrρ y hy ↦ ?_⟩
    · simp only [add_apply, squareForm_apply, hB v v']
      ring
    have hwc : ContinuousOn w' (cylinder z r ∩ H) :=
      (hw.continuousOn.mono fun (y : ℝ × 𝔼 d) (hy : y ∈ cylinder z r ∩ H) ↦
        hsub (hcylH hr hrρ y hy.1 hy.2)).congr fun y hy ↦ hw'e y hy.2
    have h1 := hfinal hr hrρ (by positivity) continuous_parabPoly
      (hw'm.mono_measure (Measure.restrict_mono (cylinder_subset_cylinder z hr.le hrρ) le_rfl)) hwc
      (h r hr hrρ) y hy
    rw [← parabPoly_add, ← square_eq_parabPoly, Pi.add_apply]
    have h2 : w' y = u y - p y := by
      rw [hw'e y hy.2]
      change u y + (-1 : ℝ) • p y = _
      rw [smul_eq_mul]
      ring
    rw [h2, sub_right_comm, sub_sub] at h1
    refine h1.trans ?_
    gcongr
    rw [abs_zero, mul_zero, add_zero]
    calc X' + ρ' ^ 2 * M ≤ X' + ρ ^ 2 * M := by gcongr
      _ ≤ X' + ρ ^ 2 * M + (X + 2 * (ρ ^ 2 * |G z|) + ρ ^ 2 * M +
            2 / lam * (X + ρ ^ 2 * M)) := le_add_of_nonneg_right (by positivity)
      _ = _ := by rw [hK₁, hX', hY]; ring

end EllipticRegularity.Parabolic
