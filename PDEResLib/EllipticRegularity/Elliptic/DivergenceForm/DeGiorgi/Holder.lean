import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Regularity
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.Gluing
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.Holder

/-!
# Hölder continuity of weak solutions

A weak solution of `−∇·(A ∇u) + b·∇u = f − ∇·F` with bounded measurable coefficients, `f ∈ L^q` with
`q > d/2` and `F ∈ L^s` with `s > d`, is a.e. equal to a locally Hölder continuous function.

## Main results

* `exists_forall_abs_sub_le_of_oscillation_decay`: a modulus of continuity from the decay of the
  oscillation, for balls and for parabolic cylinders.
* `exists_holderOnWith_of_oscillation_decay`: a function whose oscillation on balls of radius `r`
  decays like `r^α` has a Hölder continuous representative.
* `exists_holder_representative_of_isWeakSolution_of_data`: the **De Giorgi–Nash theorem** on a
  ball, with a scale-invariant estimate; `exists_holder_representative_of_isWeakSolution` is the
  case `f = 0`, `F = 0`.
* `exists_locally_holder_representative_of_isWeakSolution_of_data`: a representative that is Hölder
  continuous near every point of `Ω`, with an exponent depending only on the dimension, on `q` and
  `s`, and on the ellipticity constants; `exists_locally_holder_representative_of_isWeakSolution` is
  the case `f = 0`, `F = 0`.

## Implementation notes

The oscillation decay holds for a.e. pair of points: it is used on countably many balls, with
centers in a dense set and rational radii.

## References

* E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali multipli
  regolari*, Mem. Accad. Sci. Torino, 1957.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 8.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **A modulus of continuity from oscillation decay**, for almost all points. Let `B w r` be sets
in a measure space (balls or cylinders) and `δ` a distance function, such that two points `x`, `y`
of `U` are, for every `q > 2 δ(x, y)`, in a common set `B (p n) q` with a center from the sequence
`p`. If `|u| ≤ M` a.e. on `U` and, for every `w ∈ U` and `r ≤ s`, `u` is a.e. within `K r^α` of a
constant on `B w r`, then `|u(x) − u(y)| ≤ 2 (K + M / s^α) 3^α δ(x, y)^α` for almost all `x` and
`y`. -/
theorem exists_forall_abs_sub_le_of_oscillation_decay {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {U : Set X} (hU : MeasurableSet U) {u : X → ℝ} {δ : X → X → ℝ}
    (hδ : ∀ x y, 0 ≤ δ x y) (hδ0 : ∀ x y, δ x y = 0 → x = y) {B : X → ℝ → Set X}
    (hB : ∀ w r, MeasurableSet (B w r)) {p : ℕ → X} (hp : ∀ x ∈ U, ∀ y ∈ U, 0 < δ x y →
      ∀ q, 2 * δ x y < q → ∃ n, p n ∈ U ∧ x ∈ B (p n) q ∧ y ∈ B (p n) q)
    {M K α s : ℝ} (hM0 : 0 ≤ M) (hK0 : 0 ≤ K) (hα : 0 < α) (hs : 0 < s)
    (hM : ∀ᵐ y ∂ν.restrict U, |u y| ≤ M) (h : ∀ w ∈ U, ∀ r, 0 < r → r ≤ s →
      ∃ c : ℝ, ∀ᵐ y ∂ν.restrict (B w r), |u y - c| ≤ K * r ^ α) :
    ∃ S ⊆ U, (∀ᵐ y ∂ν.restrict U, y ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, |u x - u y| ≤ 2 * (K + M / s ^ α) * 3 ^ α * δ x y ^ α := by
  -- one constant for each set of a countable family
  let I := {i : ℕ × ℚ // p i.1 ∈ U ∧ 0 < (i.2 : ℝ) ∧ (i.2 : ℝ) ≤ s}
  choose c hc using fun i : I ↦ h _ i.2.1 i.1.2 i.2.2.1 i.2.2.2
  have hall : ∀ᵐ y ∂ν, ∀ i : I, y ∈ B (p i.1.1) i.1.2 → |u y - c i| ≤ K * (i.1.2 : ℝ) ^ α :=
    ae_all_iff.2 fun i ↦ (ae_restrict_iff' (hB _ _)).1 (hc i)
  refine ⟨{y | y ∈ U ∧ |u y| ≤ M ∧ ∀ i : I, y ∈ B (p i.1.1) i.1.2 →
    |u y - c i| ≤ K * (i.1.2 : ℝ) ^ α}, fun y hy ↦ hy.1,
    (ae_restrict_mem hU).and (hM.and (ae_restrict_of_ae hall)), ?_⟩
  rintro x ⟨hxU, hxM, hx⟩ y ⟨hyU, hyM, hy⟩
  rcases (hδ x y).eq_or_lt with hd | hd
  · rw [hδ0 x y hd.symm, sub_self, abs_zero]
    have := hδ y y
    positivity
  rw [mul_assoc _ (3 ^ α), ← Real.mul_rpow (by norm_num) hd.le]
  rcases le_or_gt (3 * δ x y) s with hds | hds
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : 2 * δ x y < 3 * δ x y)
    have hq0 : 0 < (q : ℝ) := by linarith
    obtain ⟨n, hnU, hxn, hyn⟩ := hp x hxU y hyU hd q hq1
    let i : I := ⟨(n, q), hnU, hq0, hq2.le.trans hds⟩
    have h1 : |u x - c i| ≤ K * (q : ℝ) ^ α := hx i hxn
    have h2 : |u y - c i| ≤ K * (q : ℝ) ^ α := hy i hyn
    have h3 : K * (q : ℝ) ^ α ≤ K * (3 * δ x y) ^ α := by gcongr
    have h4 : |u x - u y| ≤ |u x - c i| + |u y - c i| := by
      simpa only [Real.dist_eq] using dist_triangle_right (u x) (u y) (c i)
    have h5 : 0 ≤ M / s ^ α * (3 * δ x y) ^ α := by positivity
    linarith
  · have h1 : |u x - u y| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
    have h2 : M ≤ M / s ^ α * (3 * δ x y) ^ α := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      gcongr
    have h3 : 0 ≤ K * (3 * δ x y) ^ α := by positivity
    linarith

/-- The bound `|w(x) − w(y)| ≤ C |x − y|^α` on `S` with real constants, as Hölder continuity. -/
theorem holderOnWith_of_abs_sub_le {X : Type*} [PseudoMetricSpace X] {w : X → ℝ} {S : Set X}
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    (h : ∀ x ∈ S, ∀ y ∈ S, |w x - w y| ≤ C * dist x y ^ α) :
    HolderOnWith C.toNNReal α.toNNReal w S := fun x hx y hy ↦ by
  rw [edist_dist, edist_dist, Real.coe_toNNReal _ hα, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα,
    ← ENNReal.ofReal.eq_1 C, ← ENNReal.ofReal_mul hC, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- **Hölder representative from oscillation decay**: if `|u| ≤ M` a.e. on an open set `U` and, for
every `z ∈ U` and `r ≤ s`, `u` is a.e. within `K r^α` of a constant on `B_r(z)`, then `u` is a.e.
equal on `U` to a function which is Hölder continuous on `U`. -/
theorem exists_holderOnWith_of_oscillation_decay {U : Set E} (hU : IsOpen U) {u : E → ℝ}
    {M K α s : ℝ} (hM0 : 0 ≤ M) (hK0 : 0 ≤ K) (hα : 0 < α) (hs : 0 < s)
    (hM : ∀ᵐ y ∂μ.restrict U, |u y| ≤ M)
    (h : ∀ z ∈ U, ∀ r, 0 < r → r ≤ s →
      ∃ c : ℝ, ∀ᵐ y ∂μ.restrict (ball z r), |u y - c| ≤ K * r ^ α) :
    ∃ v : E → ℝ, u =ᵐ[μ.restrict U] v ∧ ∀ x ∈ U, ∀ y ∈ U,
      |v x - v y| ≤ 2 * (K + M / s ^ α) * 3 ^ α * dist x y ^ α := by
  obtain ⟨S, -, hS, hSh⟩ := exists_forall_abs_sub_le_of_oscillation_decay hU.measurableSet
    (fun x y : E ↦ dist_nonneg) (fun x y ↦ dist_eq_zero.1) (fun _ _ ↦ measurableSet_ball)
    (p := denseSeq E) (fun x hx y hy hd q hq ↦ by
      obtain ⟨n, hnU, hnx⟩ := (denseRange_denseSeq E).exists_mem_open
        (hU.inter (isOpen_ball (x := x) (ε := dist x y))) ⟨x, hx, mem_ball_self hd⟩
      rw [mem_ball'] at hnx
      exact ⟨n, hnU, mem_ball.2 (by linarith),
        mem_ball.2 (by linarith [dist_triangle_left y (denseSeq E n) x])⟩) hM0 hK0 hα hs hM h
  have hα' : 0 < α.toNNReal := Real.toNNReal_pos.2 hα
  have hH : 0 ≤ 2 * (K + M / s ^ α) * 3 ^ α := by positivity
  obtain ⟨v, hv, hvh⟩ := exists_holderOnWith_closure_eqOn hα'
    (holderOnWith_of_abs_sub_le hH hα.le hSh)
  refine ⟨v, hS.mono fun x hx ↦ (hv hx).symm, fun x hx y hy ↦ ?_⟩
  have hcl : U ⊆ closure S := fun x hx ↦ mem_closure_iff.2 fun O hO hxO ↦ by
    by_contra hne
    have h0 : μ.restrict U O = 0 := measure_mono_null
      (show O ⊆ {y | ¬y ∈ S} from fun y hy hyS ↦ hne ⟨y, hy, hyS⟩) (ae_iff.1 hS)
    rw [Measure.restrict_apply hO.measurableSet] at h0
    exact ((hO.inter hU).measure_pos μ ⟨x, hxO, hx⟩).ne' h0
  have := hvh.dist_le (hcl hx) (hcl hy)
  rwa [Real.coe_toNNReal _ hα.le, Real.coe_toNNReal _ hH, Real.dist_eq] at this

/-- **The De Giorgi–Nash theorem with data**: if `−∇·(A ∇u) + b·∇u = f − ∇·F` in `Ω` and
`B_R(x₀) ⊆ Ω`, then `u` is a.e. equal on `B_{R/4}(x₀)` to a function `v` with
`|v(x) − v(y)| ≤ C (|x − y|/R)^α N`, where
`N = (⨍_{B_R} |u|²)^{1/2} + R^{1 − d/s} ‖F‖_{L^s} + R^{2 − d/q} ‖f‖_{L^q}`. The constants depend
only on the dimension, the exponents, the ellipticity constants and a bound `κ` of `B R`. -/
theorem exists_holder_representative_of_isWeakSolution_of_data (d : ℕ+) {q s : ℝ≥0} (hq : 1 < q)
    (hdq : (d : ℝ) < 2 * q) (hs : 2 ≤ s) (hds : (d : ℝ) < s) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ), IsWeakSolution Ω A b f F u →
      IsEllipticCoeff Ω lam Lam A → AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x₀ R ⊆ Ω → B * R ≤ κ →
      MemLp f q (volume.restrict (ball x₀ R)) → MemLp F s (volume.restrict (ball x₀ R)) →
        ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, u =ᵐ[volume.restrict (ball x₀ (R / 4))] v ∧
          ∀ x ∈ ball x₀ (R / 4), ∀ y ∈ ball x₀ (R / 4), |v x - v y| ≤ C * (dist x y / R) ^ α *
            (((⨍⁻ y' in ball x₀ R,
              ENNReal.ofReal (|u y'| ^ (2 : ℝ)) ∂volume) ^ (1 / (2 : ℝ))).toReal +
                dataNorm f F q s x₀ R) := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_ae_abs_le_of_isWeakSolution_of_data d hq hdq hs hds hlam Lam κ
  obtain ⟨α, C₂, hα, hC₂, hosc⟩ :=
    exists_oscillation_decay_of_isWeakSolution_of_data d hq hdq hs hds hlam Lam κ
  refine ⟨α, 2 * (2 * C₂ * 4 ^ α + 8 ^ α) * 3 ^ α * (C₁ + 1), hα, by positivity,
    fun Ω A b F f u B h hA hb hB hB0 x₀ R hR hΩ hκ hf hF ↦ ?_⟩
  set H := dataNorm f F q s x₀ R
  have hH : 0 ≤ H := dataNorm_nonneg hR.le
  set N := ((⨍⁻ y' in ball x₀ R,
    ENNReal.ofReal (|u y'| ^ (2 : ℝ)) ∂volume) ^ (1 / (2 : ℝ))).toReal + H
  have hHN : H ≤ N := le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hN : 0 ≤ N := hH.trans hHN
  have hM := (hbd Ω A b F f u B h hA hb hB hB0 x₀ R hR hΩ hκ hf hF).mono fun y hy ↦
    hy.trans (mul_le_mul_of_nonneg_right (by linarith : C₁ ≤ C₁ + 1) hN)
  obtain ⟨v, hv, hvh⟩ := exists_holderOnWith_of_oscillation_decay (μ := volume) (u := u)
    (M := (C₁ + 1) * N) (K := 2 * C₂ * ((C₁ + 1) * N) / (R / 4) ^ α) (s := R / 8)
    (isOpen_ball (x := x₀) (ε := R / 4)) (by positivity) (by positivity) hα (by positivity)
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hM)
    fun z hz r hr hrs ↦ by
      have hz' : dist z x₀ < R / 4 := hz
      have hsub : ball z (R / 4) ⊆ ball x₀ R := ball_subset_ball' (by linarith)
      have hmono := Measure.restrict_mono hsub
        (le_refl (volume : Measure (EuclideanSpace ℝ (Fin d))))
      obtain ⟨c, hc⟩ := hosc Ω A b F f u B h hA hb hB hB0 z (R / 4) (by positivity)
        (hsub.trans hΩ) ((mul_le_mul_of_nonneg_left (by linarith) hB0).trans hκ)
        (hf.mono_measure hmono) (hF.mono_measure hmono) ((C₁ + 1) * N)
        (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball' (by linarith)) hM) r hr
        (by linarith)
      refine ⟨c, hc.mono fun y hy ↦ hy.trans ?_⟩
      have h1 : dataNorm f F q s z (R / 4) ≤ (C₁ + 1) * N :=
        ((dataNorm_mono hdq hds (by positivity) (by linarith) hsub hf hF).trans hHN).trans
          (le_mul_of_one_le_left hN (by linarith))
      calc C₂ * (r / (R / 4)) ^ α * ((C₁ + 1) * N + dataNorm f F q s z (R / 4))
          ≤ C₂ * (r / (R / 4)) ^ α * ((C₁ + 1) * N + (C₁ + 1) * N) := by gcongr
        _ = _ := by
            rw [Real.div_rpow hr.le (by positivity)]
            ring
  refine ⟨v, hv, fun x hx y hy ↦ (hvh x hx y hy).trans_eq ?_⟩
  rw [Real.div_rpow hR.le (by norm_num), Real.div_rpow hR.le (by norm_num),
    Real.div_rpow dist_nonneg hR.le]
  field_simp

/-- **The De Giorgi–Nash theorem**: if `−∇·(A ∇u) + b·∇u = 0` in `Ω` and `B_R(x₀) ⊆ Ω`, then `u` is
a.e. equal on `B_{R/4}(x₀)` to a function `v` with
`|v(x) − v(y)| ≤ C (|x − y|/R)^α (⨍_{B_R} |u|²)^{1/2}`. The constants depend only on the dimension,
the ellipticity constants and a bound `κ` of `B R`. -/
theorem exists_holder_representative_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (B : ℝ), IsWeakSolution Ω A b 0 0 u → IsEllipticCoeff Ω lam Lam A →
      AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x₀ R ⊆ Ω → B * R ≤ κ →
        ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, u =ᵐ[volume.restrict (ball x₀ (R / 4))] v ∧
          ∀ x ∈ ball x₀ (R / 4), ∀ y ∈ ball x₀ (R / 4), |v x - v y| ≤ C * (dist x y / R) ^ α *
            ((⨍⁻ y' in ball x₀ R,
              ENNReal.ofReal (|u y'| ^ (2 : ℝ)) ∂volume) ^ (1 / (2 : ℝ))).toReal := by
  obtain ⟨h1, h2, h3, h4⟩ := exponent_zero_data d
  obtain ⟨α, C, hα, hC, h⟩ :=
    exists_holder_representative_of_isWeakSolution_of_data d h1 h2 h3 h4 hlam Lam κ
  refine ⟨α, C, hα, hC, fun Ω A b u B hu hA hb hB hB0 x₀ R hR hΩ hκ ↦ ?_⟩
  simpa using h Ω A b 0 0 u B hu hA hb hB hB0 x₀ R hR hΩ hκ MemLp.zero MemLp.zero

/-- **Local Hölder continuity of weak solutions with data**: a weak solution of
`−∇·(A ∇u) + b·∇u = f − ∇·F` in `Ω` with bounded measurable coefficients, `f ∈ L^q(Ω)`, `q > d/2`,
and `F ∈ L^s(Ω)`, `s > d`, is a.e. equal to a function which is Hölder continuous near every point
of `Ω`. The exponent depends only on the dimension, on `q` and `s`, and on the ellipticity
constants. -/
theorem exists_locally_holder_representative_of_isWeakSolution_of_data (d : ℕ+) {q s : ℝ≥0}
    (hq : 1 < q) (hdq : (d : ℝ) < 2 * q) (hs : 2 ≤ s) (hds : (d : ℝ) < s) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) :
    ∃ α : ℝ≥0, 0 < α ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ), IsWeakSolution Ω A b f F u →
      IsEllipticCoeff Ω lam Lam A → AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) →
      MemLp f q (volume.restrict Ω) → MemLp F s (volume.restrict Ω) →
        ∃ v : EuclideanSpace ℝ (Fin d) → ℝ,
          u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] v ∧
          ∀ x ∈ Ω, ∃ C : ℝ≥0, ∃ r > 0, HolderOnWith C α v (ball x r) := by
  obtain ⟨α, C, hα, hC, hrep⟩ :=
    exists_holder_representative_of_isWeakSolution_of_data d hq hdq hs hds hlam Lam 1
  refine ⟨α.toNNReal, Real.toNNReal_pos.2 hα, fun Ω A b F f u B h hA hb hB hf hF ↦ ?_⟩
  -- a representative near each point
  have hloc (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ Ω) : ∃ r > 0, ball x r ⊆ Ω ∧ ∃ (K : ℝ≥0)
      (w : EuclideanSpace ℝ (Fin d) → ℝ), HolderOnWith K α.toNNReal w (ball x r) ∧
        u =ᵐ[volume.restrict (ball x r)] w := by
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
    have hB1 : 0 < max B 0 + 1 := by positivity
    set R := min ε (1 / (max B 0 + 1))
    have hR : 0 < R := lt_min hε (by positivity)
    have hRΩ : ball x R ⊆ Ω := (ball_subset_ball (min_le_left _ _)).trans hεΩ
    have hκ : max B 0 * R ≤ 1 := by
      have h1 : R * (max B 0 + 1) ≤ 1 := (le_div_iff₀ hB1).1 (min_le_right _ _)
      linarith
    obtain ⟨w, hw, hwh⟩ := hrep Ω A b F f u (max B 0) h hA hb
      (hB.mono fun y hy ↦ hy.trans (le_max_left _ _)) (le_max_right _ _) x R hR
      hRΩ hκ (hf.mono_measure (Measure.restrict_mono hRΩ le_rfl))
      (hF.mono_measure (Measure.restrict_mono hRΩ le_rfl))
    set N := ((⨍⁻ y' in ball x R,
      ENNReal.ofReal (|u y'| ^ (2 : ℝ)) ∂volume) ^ (1 / (2 : ℝ))).toReal + dataNorm f F q s x R
    have hN : 0 ≤ N := add_nonneg ENNReal.toReal_nonneg (dataNorm_nonneg hR.le)
    refine ⟨R / 4, by positivity, (ball_subset_ball (by linarith)).trans hRΩ,
      (C / R ^ α * N).toNNReal, w, holderOnWith_of_abs_sub_le (by positivity) hα.le
        fun y hy z hz ↦ (hwh y hy z hz).trans_eq ?_, hw⟩
    rw [Real.div_rpow dist_nonneg hR.le]
    ring
  have hα' : 0 < α.toNNReal := Real.toNNReal_pos.2 hα
  obtain ⟨v, huv, hv⟩ := exists_ae_eq_forall_eqOn (μ := volume) Ω.isOpen (u := u) fun x hx ↦ by
    obtain ⟨r, hr, hrΩ, K, w, hw, huw⟩ := hloc x hx
    exact ⟨ball x r, hrΩ, isOpen_ball, mem_ball_self hr, w, hw.continuousOn hα', huw⟩
  refine ⟨v, huv, fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hrΩ, K, w, hw, huw⟩ := hloc x hx
  have hvw := hv _ hrΩ isOpen_ball w (hw.continuousOn hα') huw
  exact ⟨K, r, hr, fun y hy z hz ↦ by simpa only [hvw hy, hvw hz] using hw y hy z hz⟩

/-- **Local Hölder continuity of weak solutions**: a weak solution of `−∇·(A ∇u) + b·∇u = 0` in `Ω`
with bounded measurable coefficients is a.e. equal to a function which is Hölder continuous near
every point of `Ω`. The exponent depends only on the dimension and the ellipticity constants. -/
theorem exists_locally_holder_representative_of_isWeakSolution (d : ℕ+) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) :
    ∃ α : ℝ≥0, 0 < α ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (B : ℝ), IsWeakSolution Ω A b 0 0 u → IsEllipticCoeff Ω lam Lam A →
      AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) →
        ∃ v : EuclideanSpace ℝ (Fin d) → ℝ,
          u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] v ∧
          ∀ x ∈ Ω, ∃ C : ℝ≥0, ∃ r > 0, HolderOnWith C α v (ball x r) := by
  obtain ⟨h1, h2, h3, h4⟩ := exponent_zero_data d
  obtain ⟨α, hα, h⟩ :=
    exists_locally_holder_representative_of_isWeakSolution_of_data d h1 h2 h3 h4 hlam Lam
  exact ⟨α, hα, fun Ω A b u B hu hA hb hB ↦ h Ω A b 0 0 u B hu hA hb hB MemLp.zero MemLp.zero⟩

end EllipticRegularity
