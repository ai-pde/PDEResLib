import PDEResLib.EllipticRegularity.Elliptic.Schauder.QuadraticDecay
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.DecayIteration
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Data.Splitting
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Moser.ReverseHolder
import PDEResLib.EllipticRegularity.Parabolic.Schauder.CaloricApproximation
import PDEResLib.EllipticRegularity.Parabolic.Schauder.Mollification

/-!
# Decay towards polynomials of parabolic degree two

Let `u` be a weak solution of `∂ₜu − ∇·(A₀ ∇u) = f` with a constant matrix `A₀` on a backward
cylinder. If `f` is Hölder continuous at the center `z` for the parabolic distance, then `u` is
approximated on the cylinders `Q_r(z)` by a polynomial of parabolic degree two, with an error
`r^{2+α}`. Only the behavior of `f` at the point `z` is used. The errors are measured in the maximum
norm.

## Main results

* `exists_parabPoly_approx_of_isWeakSolution`: solutions of the homogeneous equation.
* `exists_comparison_of_bounded`: comparison with a solution of the homogeneous equation.
* `exists_parabolic_decay`: one step of the decay.
* `exists_parabolic_approximation`: the approximation on all cylinders.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996, Chapter
  IV.
-/

open MeasureTheory TopologicalSpace Set Metric Module Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

/-- Spaces of linear maps between finite-dimensional spaces are proper. -/
private theorem properSpace_clm (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    ProperSpace (V →L[ℝ] W) := FiniteDimensional.proper ℝ _

/-- The values of a convergent sequence of linear maps converge. -/
private theorem tendsto_clm_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {L : ℕ → V →L[ℝ] W} {L₀ : V →L[ℝ] W}
    (h : Tendsto L atTop (𝓝 L₀)) (v : V) : Tendsto (fun n ↦ L n v) atTop (𝓝 (L₀ v)) :=
  ((ContinuousLinearMap.apply ℝ W v).continuous.tendsto L₀).comp h

/-- Three bounded sequences in proper spaces converge along a common subsequence. -/
private theorem exists_subseq_tendsto {X Y Z : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [NormedAddCommGroup Y] [ProperSpace Y] [NormedAddCommGroup Z] [ProperSpace Z] {x : ℕ → X}
    {y : ℕ → Y} {z : ℕ → Z} {a b c : ℝ} (hx : ∀ n, ‖x n‖ ≤ a) (hy : ∀ n, ‖y n‖ ≤ b)
    (hz : ∀ n, ‖z n‖ ≤ c) : ∃ x₀ y₀ z₀, ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (x ∘ ns) atTop (𝓝 x₀) ∧ Tendsto (y ∘ ns) atTop (𝓝 y₀) ∧
        Tendsto (z ∘ ns) atTop (𝓝 z₀) := by
  have hbd : ∀ n, (x n, y n, z n) ∈ closedBall (0 : X × Y × Z) (max a (max b c)) := fun n ↦ by
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
    exact max_le_max (hx n) (max_le_max (hy n) (hz n))
  obtain ⟨⟨x₀, y₀, z₀⟩, -, ns, hns, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall hbd
  exact ⟨x₀, y₀, z₀, ns, hns, (continuous_fst.tendsto _).comp hlim,
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim,
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim⟩

/-- **Approximation of weak solutions of the homogeneous equation.** If `|h| ≤ N` on `Q_r(z)`, then
`h` differs on `Q_{θr}(z)`, `θ ≤ 1/32`, from a polynomial `p` with `∂ₜp = tr(A₀ D²p)` by at most
`C N θ³`. -/
theorem exists_parabPoly_approx_of_isWeakSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {lam : ℝ}
    (hlam : 0 < lam) {Lam : ℝ} (hLam : 0 ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A₀ : E →L[ℝ] E) (z : ℝ × E) (r N : ℝ) (h : ℝ × E → ℝ)
      (Dh : ℝ × E → E →L[ℝ] ℝ), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam → 0 < r →
      0 ≤ N → IsWeakSolution (z.1 - r ^ 2) z.1 ⟨ball z.2 r, isOpen_ball⟩ (fun _ ↦ A₀) 0 0 0 h Dh →
      (∀ᵐ y ∂volume.restrict (cylinder z r), |h y| ≤ N) →
      ∃ c l B, (∀ a b, B a b = B b a) ∧ ∀ θ, 0 < θ → θ ≤ 1 / 32 →
        ∀ᵐ y ∂volume.restrict (cylinder z (θ * r)),
          |h y - parabPoly z c l B (hessianTrace A₀ B) y| ≤ C * N * θ ^ 3 := by
  obtain ⟨C, hC, happ⟩ := exists_parabPoly_approx_of_isCaloric (E := E) hlam hLam
  refine ⟨8 * C, by positivity, fun A₀ z r N h Dh hlow hup hr hN hh hb ↦ ?_⟩
  have hr2 : 0 < r / 2 := half_pos hr
  obtain ⟨H, U, hH, hlim⟩ := hh.exists_isCaloric_tendsto hr2 (half_lt_self hr) hN hb
  have hpoly := fun n ↦ happ A₀ hlow hup (U n) (H n) z (r / 2) N (hH n).1 (hH n).2.1 hr2
    (hH n).2.2.1 fun y _ ↦ (hH n).2.2.2 y
  choose c l B hB hc hl hBn hapx using hpoly
  -- a convergent subsequence of the coefficients
  have hp1 : ProperSpace (E →L[ℝ] ℝ) := properSpace_clm E ℝ
  have hp2 : ProperSpace (E →L[ℝ] E →L[ℝ] ℝ) := properSpace_clm E (E →L[ℝ] ℝ)
  obtain ⟨c₀, l₀, B₀, ns, hns, h1, h2, h3⟩ :=
    exists_subseq_tendsto (x := c) (Z := E →L[ℝ] E →L[ℝ] ℝ) hc hl hBn
  replace h2 : Tendsto (fun n ↦ l (ns n)) atTop (𝓝 l₀) := h2
  replace h3 : Tendsto (fun n ↦ B (ns n)) atTop (𝓝 B₀) := h3
  have h3' : ∀ a b, Tendsto (fun n ↦ B (ns n) a b) atTop (𝓝 (B₀ a b)) := fun a b ↦
    tendsto_clm_apply (tendsto_clm_apply h3 a) b
  have hlimp : ∀ y, Tendsto (fun n ↦ parabPoly z (c (ns n)) (l (ns n)) (B (ns n))
      (hessianTrace A₀ (B (ns n))) y) atTop (𝓝 (parabPoly z c₀ l₀ B₀ (hessianTrace A₀ B₀) y)) :=
    fun y ↦ by
      have h4 : Tendsto (fun n ↦ hessianTrace A₀ (B (ns n))) atTop (𝓝 (hessianTrace A₀ B₀)) :=
        tendsto_finsetSum _ fun i _ ↦ h3' _ _
      exact ((h1.add (tendsto_clm_apply h2 _)).add ((h3' _ _).const_mul _)).add
        (h4.mul_const _)
  refine ⟨c₀, l₀, B₀, fun a b ↦ tendsto_nhds_unique (h3' a b) ?_, fun θ hθ hθ1 ↦ ?_⟩
  · simpa only [hB _ a b] using h3' b a
  · have hsub : cylinder z (θ * r) ⊆ cylinder z (r / 2) :=
      cylinder_subset_cylinder z (by positivity) (by nlinarith)
    have hm : MeasurableSet (cylinder z (θ * r)) := measurableSet_Ioc.prod measurableSet_ball
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hlim, ae_restrict_mem hm]
      with y hy hy'
    refine le_of_tendsto (((hy.comp hns.tendsto_atTop).sub (hlimp y)).abs)
      (.of_forall fun n ↦ ?_)
    refine (hapx (ns n) (2 * θ) (by positivity) (by linarith) y ?_).trans_eq (by ring)
    convert hy' using 2
    ring

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- The maximum norm on a cylinder. -/
theorem eLpNorm_top_avgMeasure_le_iff {w : ℝ × (𝔼 d) → ℝ} {z : ℝ × 𝔼 d} {r X : ℝ} (hr : 0 < r)
    (hX : 0 ≤ X) (hw : AEStronglyMeasurable w (volume.restrict (cylinder z r))) :
    eLpNorm w ⊤ ((parabolic d).avgMeasure z r) ≤ ENNReal.ofReal X ↔
      ∀ᵐ y ∂volume.restrict (cylinder z r), |w y| ≤ X := by
  have hw' : AEStronglyMeasurable w ((parabolic d).avgMeasure z r) := hw.smul_measure _
  constructor
  · intro h
    refine (CylinderGeometry.ae_avgMeasure_iff (G := parabolic d) z hr).1 ?_
    rw [eLpNorm_exponent_top hw'] at h
    filter_upwards [ae_le_eLpNormEssSup (f := w) (μ := (parabolic d).avgMeasure z r)] with y hy
    have h1 := hy.trans h
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hX, Real.norm_eq_abs] at h1
  · intro h
    exact (eLpNorm_le_of_ae_bound (C := X) hw'
      ((CylinderGeometry.ae_avgMeasure_iff (G := parabolic d) z hr).2 h)).trans_eq (by simp)

/-- **Comparison with a solution of the homogeneous equation**, for a bounded right side: a weak
solution `w` of `∂ₜw − ∇·(A₀ ∇w) = f`, `|f| ≤ ε`, on `Q_r(z)` differs from a solution of the
homogeneous equation by at most `C r² ε`. -/
theorem exists_comparison_of_bounded (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℝ × 𝔼 d) (r ε : ℝ) (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (f w : ℝ × (𝔼 d) → ℝ)
      (Dw : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ), 0 < r → 0 ≤ ε →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      IsWeakSolution (z.1 - r ^ 2) z.1 (openBall z.2 r) (fun _ ↦ A₀) 0 f 0 w Dw →
      AEStronglyMeasurable f (volume.restrict (cylinder z r)) →
      (∀ᵐ y ∂volume.restrict (cylinder z r), |f y| ≤ ε) →
      ∃ h Dh, IsWeakSolution (z.1 - r ^ 2) z.1 (openBall z.2 r) (fun _ ↦ A₀) 0 0 0 h Dh ∧
        ∀ᵐ y ∂volume.restrict (cylinder z r), |w y - h y| ≤ C * (r ^ 2 * ε) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  set q : ℝ≥0 := (d : ℕ) + 2 with hq
  set s : ℝ≥0 := (d : ℕ) + 3 with hs
  have hqR : (q : ℝ) = d + 2 := by rw [hq]; push_cast; rfl
  have hsR : (s : ℝ) = d + 3 := by rw [hs]; push_cast; rfl
  obtain ⟨C, hC, h⟩ := exists_isWeakSolution_abs_le_dataNorm d (q := q) (s := s)
    (by rw [← NNReal.coe_le_coe, hqR]; push_cast; linarith) (by rw [hqR]; linarith)
    (by rw [hsR]; linarith) hlam 0
  set v := volume.real (ball (0 : 𝔼 d) 1) with hv
  have hv0 : 0 < v :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hvol : volume (ball (0 : 𝔼 d) 1) = ENNReal.ofReal v :=
    (ofReal_measureReal measure_ball_lt_top.ne).symm
  refine ⟨C * v ^ (1 / (q : ℝ)), by positivity,
    fun z r ε A₀ f w Dw hr hε hlow hup hw hfm hf ↦ ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict (cylinder z r)) := by
    rw [restrict_cylinder]
    exact isFiniteMeasure_restrict.2 (volume_cylinder_ne_top _ _ _ _)
  have hA₀ : IsEllipticCoeff (timeCylinder (z.1 - r ^ 2) z.1 (openBall z.2 r)) lam Lam 0
      (fun _ ↦ A₀) 0 :=
    ⟨hlam, aestronglyMeasurable_const, ae_of_all _ fun _ ↦ hlow, ae_of_all _ fun _ ↦ hup,
      aestronglyMeasurable_const, ae_of_all _ fun _ ↦ by simp, le_rfl⟩
  obtain ⟨g, Dg, hg, hgb⟩ := h z r (fun _ ↦ A₀) 0 0 f Lam 0 hr hA₀ (by simp)
    (MemLp.of_bound hfm ε hf) MemLp.zero
  refine ⟨w - g, Dw - Dg, hw.sub hg hA₀, ?_⟩
  have hfq : (eLpNorm f q (volume.restrict (cylinder z r))).toReal ≤ r * v ^ (1 / (q : ℝ)) * ε := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (eLpNorm_le_of_ae_bound hfm hf).trans_eq ?_
    rw [Measure.restrict_apply_univ, volume_cylinder z hr, hvol, ENNReal.coe_toReal,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) hv0.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hr.le, one_div, hqR]
    push_cast
    rw [mul_inv_cancel₀ (by positivity), Real.rpow_one]
  have hdata : parabolicDataNorm f 0 q s z r ≤ v ^ (1 / (q : ℝ)) * (r ^ 2 * ε) := by
    have h1 : (2 : ℝ) - ((d : ℝ) + 2) / q = 1 := by
      rw [hqR, div_self (by positivity)]
      norm_num
    rw [parabolicDataNorm, eLpNorm_zero, ENNReal.toReal_zero, mul_zero, zero_add, h1,
      Real.rpow_one]
    calc _ ≤ r * (r * v ^ (1 / (q : ℝ)) * ε) := by gcongr
      _ = _ := by ring
  filter_upwards [hgb] with y hy
  rw [Pi.sub_apply, sub_sub_cancel]
  refine hy.trans ?_
  rw [mul_assoc]
  gcongr

/-- **One step of the decay.** A solution `w` of `∂ₜw − ∇·(A₀ ∇w) = f`, `|f| ≤ ε`, `|w| ≤ X` on
`Q_r(z)` differs on `Q_{θr}(z)`, `θ ≤ 1/32`, from a polynomial `p` with `∂ₜp = tr(A₀ D²p)` by at
most `C (θ³ X + r² ε)`. -/
theorem exists_parabolic_decay (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℝ × 𝔼 d) (r ε X : ℝ) (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (f w : ℝ × (𝔼 d) → ℝ)
      (Dw : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ), 0 < r → 0 ≤ ε → 0 ≤ X →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      IsWeakSolution (z.1 - r ^ 2) z.1 (openBall z.2 r) (fun _ ↦ A₀) 0 f 0 w Dw →
      AEStronglyMeasurable f (volume.restrict (cylinder z r)) →
      (∀ᵐ y ∂volume.restrict (cylinder z r), |f y| ≤ ε) →
      (∀ᵐ y ∂volume.restrict (cylinder z r), |w y| ≤ X) →
      ∃ c l B, (∀ a b, B a b = B b a) ∧ ∀ θ, 0 < θ → θ ≤ 1 / 32 →
        ∀ᵐ y ∂volume.restrict (cylinder z (θ * r)),
          |w y - parabPoly z c l B (hessianTrace A₀ B) y| ≤ C * (θ ^ 3 * X + r ^ 2 * ε) := by
  obtain ⟨C₁, hC₁, hcomp⟩ := exists_comparison_of_bounded d hlam Lam
  obtain ⟨C₂, hC₂, happ⟩ := exists_parabPoly_approx_of_isWeakSolution (E := 𝔼 d) hlam
    (le_max_right Lam 0)
  refine ⟨C₁ + C₂ * (1 + C₁), by positivity,
    fun z r ε X A₀ f w Dw hr hε hX hlow hup hw hfm hf hwX ↦ ?_⟩
  obtain ⟨h, Dh, hh, hwh⟩ := hcomp z r ε A₀ f w Dw hr hε hlow hup hw hfm hf
  set Y := C₁ * (r ^ 2 * ε) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hhX : ∀ᵐ y ∂volume.restrict (cylinder z r), |h y| ≤ X + Y := by
    filter_upwards [hwX, hwh] with y h1 h2
    have h3 := abs_sub (w y) (w y - h y)
    rw [sub_sub_cancel] at h3
    linarith
  obtain ⟨c, l, B, hB, hp⟩ := happ A₀ z r (X + Y) h Dh hlow (hup.trans (le_max_left _ _)) hr
    (by positivity) hh hhX
  refine ⟨c, l, B, hB, fun θ hθ hθ1 ↦ ?_⟩
  have hsub : cylinder z (θ * r) ⊆ cylinder z r :=
    cylinder_subset_cylinder z (by positivity) (by nlinarith)
  filter_upwards [hp θ hθ hθ1, ae_restrict_of_ae_restrict_of_subset hsub hwh] with y h1 h2
  have h3 := abs_add_le (w y - h y) (h y - parabPoly z c l B (hessianTrace A₀ B) y)
  rw [sub_add_sub_cancel] at h3
  refine h3.trans ((add_le_add h2 h1).trans ?_)
  have h4 : θ ^ 3 ≤ 1 := pow_le_one₀ hθ.le (by linarith)
  have h5 : C₂ * Y * θ ^ 3 ≤ C₂ * Y * 1 := by gcongr
  have h6 : 0 ≤ (C₁ + C₂ * C₁) * (θ ^ 3 * X) := by positivity
  have h7 : 0 ≤ C₂ * (r ^ 2 * ε) := by positivity
  rw [hY] at h5 ⊢
  linarith

/-- Polynomials of parabolic degree two are weak solutions of the equation with a constant right
side. -/
theorem isWeakSolution_parabPoly (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (z w : ℝ × 𝔼 d) (r c a : ℝ)
    (l : (𝔼 d) →L[ℝ] ℝ) {B : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} (hB : ∀ v v', B v v' = B v' v) :
    IsWeakSolution (z.1 - r ^ 2) z.1 (openBall z.2 r) (fun _ ↦ A₀) 0
      (fun _ ↦ a - hessianTrace A₀ B) 0 (parabPoly w c l B a)
        (spaceFDeriv (parabPoly w c l B a)) := by
  have h1 : IsC21On (parabPoly w c l B a) univ :=
    contDiff_parabPoly.contDiffOn.isC21On isOpen_univ
  have h2 := h1.isWeakSolution (T₀ := z.1 - r ^ 2) (T₁ := z.1) (Ω := openBall z.2 r) isOpen_univ A₀
    isBounded_ball (subset_univ _)
  have h3 : ∀ y, timeDeriv (parabPoly w c l B a) y = a := fun y ↦ by
    have h4 : HasDerivAt (fun s ↦ quadPoly w.2 c l B y.2 + a * (s - w.1)) (a * 1) y.1 :=
      (((hasDerivAt_id y.1).sub_const w.1).const_mul a).const_add _
    rw [mul_one] at h4
    exact h4.deriv
  have h4 : ∀ y, spaceFDeriv (spaceFDeriv (parabPoly w c l B a)) y = B := fun y ↦ by
    have h5 : ∀ x, spaceFDeriv (parabPoly w c l B a) (y.1, x) = fderiv ℝ (quadPoly w.2 c l B) x :=
      fun x ↦ fderiv_add_const _
    change fderiv ℝ (fun x ↦ spaceFDeriv (parabPoly w c l B a) (y.1, x)) y.2 = B
    rw [funext h5]
    exact fderiv_fderiv_quadPoly hB y.2
  simpa only [h3, h4] using h2

/-- **The difference of two solutions** with different data `f`, `f'`. -/
theorem IsWeakSolution.sub_of_locallyIntegrableOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {T₀ T₁ : ℝ}
    {Ω : Opens E} {A : ℝ × E → E →L[ℝ] E} {b : ℝ × E → E} {lam Lam B : ℝ} {f f' u v : ℝ × E → ℝ}
    {Du Dv : ℝ × E → E →L[ℝ] ℝ} (hu : IsWeakSolution T₀ T₁ Ω A b f 0 u Du)
    (hv : IsWeakSolution T₀ T₁ Ω A b f' 0 v Dv)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b)
    (hf : LocallyIntegrableOn f (timeCylinder T₀ T₁ Ω))
    (hf' : LocallyIntegrableOn f' (timeCylinder T₀ T₁ Ω)) :
    IsWeakSolution T₀ T₁ Ω A b (f - f') 0 (u - v) (Du - Dv) := by
  have e1 : u - v = fun z ↦ u z + -1 * v z := by
    ext z
    simp [sub_eq_add_neg]
  have e2 : Du - Dv = fun z ↦ Du z + (-1 : ℝ) • Dv z := by
    ext z : 1
    rw [Pi.sub_apply]
    module
  rw [e1, e2]
  refine ⟨hu.1.add_const_mul hv.1 (-1), fun φ ↦ ?_⟩
  have h1 : ∀ g : ℝ × E → ℝ, dataForm (timeCylinder T₀ T₁ Ω) g 0 φ =
      ∫ z in timeCylinder T₀ T₁ Ω, φ z • g z := fun g ↦ by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have h2 : ((0 : ℝ), (0 : ℝ × E → E) z) = 0 := rfl
    simp only [h2, map_zero, add_zero, smul_eq_mul, mul_comm]
  rw [weakForm_add_const_mul hu.1 hv.1 hA, hu.2 φ, hv.2 φ, h1, h1, h1, neg_one_mul,
    ← sub_eq_add_neg, ← integral_sub (TestFunction.integrable_smul φ hf).restrict
      (TestFunction.integrable_smul φ hf').restrict]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [Pi.sub_apply, smul_sub]

/-- **Pointwise approximation by polynomials of parabolic degree two.** Let
`∂ₜu − ∇·(A₀ ∇u) = f` on `Q_ρ(z)` with `|f − f₀| ≤ M (r/ρ)^α` on `Q_r(z)`, `r ≤ ρ`. Then there is a
polynomial which approximates `u` on all cylinders `Q_r(z)` with the error `C N (r/ρ)^{2+α}`, where
`N = sup |u| + ρ² |f₀| + ρ² M`. -/
theorem exists_parabolic_approximation (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℝ × 𝔼 d) (ρ f₀ M X : ℝ) (A₀ : (𝔼 d) →L[ℝ] 𝔼 d)
      (f u : ℝ × (𝔼 d) → ℝ) (Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ), 0 < ρ → 0 ≤ M → 0 ≤ X →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      IsWeakSolution (z.1 - ρ ^ 2) z.1 (openBall z.2 ρ) (fun _ ↦ A₀) 0 f 0 u Du →
      AEStronglyMeasurable f (volume.restrict (cylinder z ρ)) →
      (∀ r, 0 < r → r ≤ ρ →
        ∀ᵐ y ∂volume.restrict (cylinder z r), |f y - f₀| ≤ M * (r / ρ) ^ α) →
      (∀ᵐ y ∂volume.restrict (cylinder z ρ), |u y| ≤ X) →
      ∃ c l B a, (∀ v v', B v v' = B v' v) ∧ ∀ r, 0 < r → r ≤ ρ →
        eLpNorm (u - parabPoly z c l B a) ⊤ ((parabolic d).avgMeasure z r) ≤
          ENNReal.ofReal (C * (X + ρ ^ 2 * |f₀| + ρ ^ 2 * M) * (r / ρ) ^ (2 + α)) := by
  obtain ⟨C₁, hC₁, hdec⟩ := exists_parabolic_decay d hlam Lam
  obtain ⟨θ, hθ, hθθ₁, hCθ⟩ := exists_mul_cube_le (C := C₁) hα1 (by norm_num : (0 : ℝ) < 1 / 32)
  have hθ1 : θ < 1 := hθθ₁.trans_lt (by norm_num)
  have hβ : (0 : ℝ) ≤ 2 + α := by positivity
  obtain ⟨C₂, hC₂, hiter⟩ := exists_approximation_of_improvement (parabolic (d : ℕ))
    (le_top : 1 ≤ (⊤ : ℝ≥0∞)) hβ hθ hθ1
  obtain ⟨C₃, hC₃, hcamp⟩ := (parabolicQuadraticSpace (d : ℕ)
    (le_top : 1 ≤ (⊤ : ℝ≥0∞))).existsUnique_approximation le_top hβ (by linarith : (2 : ℝ) < 2 + α)
  refine ⟨C₃ * (C₂ * (1 + C₁)), by positivity,
    fun z ρ f₀ M X A₀ f u Du hρ hM hX hlow hup hu hfm hf huX ↦ ?_⟩
  set P : Set (ℝ × (𝔼 d) → ℝ) := {p | ∃ c l B a, (∀ v v', B v v' = B v' v) ∧
    a - hessianTrace A₀ B = f₀ ∧ p = parabPoly z c l B a} with hP
  have hum : AEStronglyMeasurable u (volume.restrict (cylinder z ρ)) := by
    rw [restrict_cylinder]
    exact hu.1.memLp.aestronglyMeasurable
  have hmeas : ∀ {r c l B a}, r ≤ ρ → 0 < r → AEStronglyMeasurable (u - parabPoly z c l B a)
      (volume.restrict (cylinder z r)) := fun hrρ hr ↦
    (hum.mono_measure (Measure.restrict_mono (cylinder_subset_cylinder z hr.le hrρ) le_rfl)).sub
      continuous_parabPoly.aestronglyMeasurable
  -- the first polynomial
  have hstart : eLpNorm (u - parabPoly z 0 0 0 f₀) ⊤ ((parabolic d).avgMeasure z ρ) ≤
      ENNReal.ofReal (X + ρ ^ 2 * |f₀|) := by
    refine (eLpNorm_top_avgMeasure_le_iff hρ (by positivity) (hmeas le_rfl hρ)).2 ?_
    filter_upwards [huX, ae_restrict_mem (measurableSet_cylinder z ρ)] with y hy hyz
    refine (abs_sub (u y) (parabPoly z 0 0 0 f₀ y)).trans (add_le_add hy ?_)
    have h1 : parabPoly z 0 0 0 f₀ y = f₀ * (y.1 - z.1) := by simp [parabPoly, quadPoly]
    have h2 : |y.1 - z.1| ≤ ρ ^ 2 :=
      abs_le.2 ⟨by linarith [hyz.1.1], by linarith [hyz.1.2, sq_nonneg ρ]⟩
    rw [h1, abs_mul, mul_comm]
    gcongr
  -- the improvement from one scale to the next
  have hstep : ∀ (r Y : ℝ) (p : ℝ × (𝔼 d) → ℝ), 0 < r → r ≤ ρ → 0 ≤ Y → p ∈ P →
      eLpNorm (u - p) ⊤ ((parabolic d).avgMeasure z r) ≤ ENNReal.ofReal Y →
      ∃ p' ∈ P, eLpNorm (u - p') ⊤ ((parabolic d).avgMeasure z (θ * r)) ≤
        ENNReal.ofReal (θ ^ (2 + α) / 2 * Y + C₁ * (ρ ^ 2 * M) * (r / ρ) ^ (2 + α)) := by
    rintro r Y p hr hrρ hY ⟨c, l, B, a, hB, htr, rfl⟩ hpY
    have hsub : cylinder z r ⊆ cylinder z ρ := cylinder_subset_cylinder z hr.le hrρ
    have hfm' : AEStronglyMeasurable f (volume.restrict (cylinder z r)) :=
      hfm.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hfin : IsFiniteMeasure (volume.restrict (cylinder z r)) := by
      rw [restrict_cylinder]
      exact isFiniteMeasure_restrict.2 (volume_cylinder_ne_top _ _ _ _)
    have hA₀ : IsEllipticCoeff (timeCylinder (z.1 - r ^ 2) z.1 (openBall z.2 r)) lam Lam 0
        (fun _ ↦ A₀) 0 :=
      ⟨hlam, aestronglyMeasurable_const, ae_of_all _ fun _ ↦ hlow, ae_of_all _ fun _ ↦ hup,
        aestronglyMeasurable_const, ae_of_all _ fun _ ↦ by simp, le_rfl⟩
    have hp := isWeakSolution_parabPoly A₀ z z r c a l hB
    rw [htr] at hp
    have hfi : IntegrableOn f (timeCylinder (z.1 - r ^ 2) z.1 (openBall z.2 r)) := by
      have h1 : Integrable (fun y ↦ f y - f₀) (volume.restrict (cylinder z r)) :=
        (MemLp.of_bound (p := 1) (hfm'.sub aestronglyMeasurable_const) _
          (hf r hr hrρ)).integrable le_rfl
      have h2 := (h1.add (integrable_const f₀)).congr
        (ae_of_all _ fun x ↦ sub_add_cancel (f x) f₀)
      rwa [restrict_cylinder] at h2
    have hci : IntegrableOn (fun _ ↦ f₀) (timeCylinder (z.1 - r ^ 2) z.1 (openBall z.2 r) :
        Set (ℝ × 𝔼 d)) := integrableOn_const (volume_cylinder_ne_top _ _ _ _)
    have hsol := (hu.mono (by gcongr) le_rfl (ball_subset_ball hrρ)).sub_of_locallyIntegrableOn hp
      hA₀ hfi.locallyIntegrableOn hci.locallyIntegrableOn
    obtain ⟨c', l', B', hB', hdecθ⟩ := hdec z r (M * (r / ρ) ^ α) Y A₀ _ _ _ hr
      (by positivity) hY hlow hup hsol (hfm'.sub aestronglyMeasurable_const) (hf r hr hrρ)
      ((eLpNorm_top_avgMeasure_le_iff hr hY (hmeas hrρ hr)).1 hpY)
    refine ⟨_, ⟨c + c', l + l', B + B', a + hessianTrace A₀ B', fun v v' ↦ ?_, ?_, rfl⟩, ?_⟩
    · simp only [add_apply, hB v v', hB' v v']
    · rw [hessianTrace_add, ← htr]
      ring
    · refine (eLpNorm_top_avgMeasure_le_iff (by positivity) (by positivity)
        (hmeas (by nlinarith) (by positivity))).2 ?_
      filter_upwards [hdecθ θ hθ hθθ₁] with y hy
      rw [← parabPoly_add, ← sub_sub]
      refine hy.trans ?_
      have h1 : r ^ 2 * (M * (r / ρ) ^ α) = ρ ^ 2 * M * (r / ρ) ^ (2 + α) := by
        rw [Real.rpow_add (by positivity), Real.rpow_two]
        field_simp
      rw [h1, mul_add]
      refine add_le_add ?_ (le_of_eq (by ring))
      rw [← mul_assoc]
      gcongr
  have happ := hiter P z ρ (X + ρ ^ 2 * |f₀|) (C₁ * (ρ ^ 2 * M)) u _ hρ (by positivity)
    (by positivity) ⟨0, 0, 0, f₀, fun _ _ ↦ rfl, by simp [hessianTrace], rfl⟩ hstart hstep
  -- the limit
  set N := X + ρ ^ 2 * |f₀| + ρ ^ 2 * M with hN
  have hN0 : 0 ≤ N := by positivity
  have hsum : X + ρ ^ 2 * |f₀| + C₁ * (ρ ^ 2 * M) ≤ (1 + C₁) * N := by
    have h1 : 0 ≤ C₁ * (X + ρ ^ 2 * |f₀|) + ρ ^ 2 * M := by positivity
    rw [hN]
    linarith
  obtain ⟨p, ⟨hp, hpu⟩, -⟩ := hcamp z ρ (C₂ * (1 + C₁) * N) u hρ (by positivity)
    fun r hr hrρ ↦ by
      obtain ⟨p, ⟨c, l, B, a, hB, -, rfl⟩, hpr⟩ := happ r hr hrρ
      refine ⟨_, (mem_parabolicQuadraticSpace z).2 ⟨c, l, B, a, hB, rfl⟩,
        hpr.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      rw [mul_assoc C₂ _ N]
      gcongr
  obtain ⟨c, l, B, a, hB, rfl⟩ := (mem_parabolicQuadraticSpace z).1 hp
  refine ⟨c, l, B, a, hB, fun r hr hrρ ↦ (hpu r hr hrρ).trans_eq ?_⟩
  congr 1
  ring

end EllipticRegularity.Parabolic
