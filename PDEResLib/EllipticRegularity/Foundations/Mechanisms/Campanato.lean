import PDEResLib.EllipticRegularity.Foundations.Mechanisms.DecayIteration
import PDEResLib.Toolkit.MeasureTheory.Lp.ENNRealEstimates
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Campanato's lemma

If a function is approximated on every cylinder `Q_r(z)`, up to an error `M r^β`, by some element of
a finite-dimensional space `P`, then a single element of `P` gives this approximation at all
scales. This is the last step of Schauder estimates, where `P` consists of polynomials. No equation
enters, and the cylinders may be elliptic, parabolic or kinetic.

The errors are averages `(⨍_{Q_r(z)} |u − p|^s)^{1/s}` with any exponent `1 ≤ s ≤ ∞`. The case
`s = 2` is used with energy estimates, and `s = ∞` with the maximum principle.

## Main definitions

* `ApproximationSpace G s m`: a finite-dimensional space of functions, invariant under the scaling
  maps of the geometry `G`, whose elements grow at most like `r^{-m}` from `Q_r` to `Q_1`.

## Main results

* `exists_norm_equiv_eLpNorm`: coefficients are controlled by averages.
* `ApproximationSpace.ofLinearMap`: the construction from a parametrization by coefficients.
* `ApproximationSpace.existsUnique_approximation`: **Campanato's lemma**.

## Implementation notes

The elements `p_j` which approximate `u` on `Q_{2^{-j}}` satisfy
`‖p_{j+1} − p_j‖ ≤ C M 2^{-jβ}` on `Q_{2^{-j}}`. The growth condition turns this into a bound by
`C M 2^{-j(β − m)}` on `Q_1`. So the `p_j` form a Cauchy sequence for `β > m`, and the limit belongs
to `P` because `P` has finite dimension.

## References

* S. Campanato, *Proprietà di una famiglia di spazi funzionali*, Ann. Scuola Norm. Sup. Pisa, 1964.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Edizioni della Normale, 2012, Chapter 5.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Sequences with geometric increments in `L^s`.** If `‖p_{k+1} − p_k‖_s ≤ A λᵏ` and `p_k → q` in
`L^s`, then `‖p_0 − q‖_s ≤ A / (1 − λ)`. -/
theorem eLpNorm_sub_le_of_geometric {ν : Measure X} {s : ℝ≥0∞} (hs : 1 ≤ s) {p : ℕ → X → ℝ}
    {q : X → ℝ} {A lam : ℝ≥0∞} (h : ∀ k, eLpNorm (p (k + 1) - p k) s ν ≤ A * lam ^ k)
    (hlim : Tendsto (fun k ↦ eLpNorm (p k - q) s ν) atTop (𝓝 0)) :
    eLpNorm (p 0 - q) s ν ≤ A * (1 - lam)⁻¹ := by
  have key (k : ℕ) : eLpNorm (p 0 - q) s ν ≤
      ∑ l ∈ Finset.range k, A * lam ^ l + eLpNorm (p k - q) s ν := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans ?_
      rw [Finset.sum_range_succ, add_assoc, ← sub_add_sub_cancel (p k) (p (k + 1)) q]
      exact add_le_add le_rfl ((eLpNorm_add_le hs).trans
        (add_le_add (eLpNorm_sub_comm (p k) _ s ν ▸ h k) le_rfl))
  refine ge_of_tendsto' (by simpa using hlim.const_add (A * (1 - lam)⁻¹)) fun k ↦
    (key k).trans (add_le_add ?_ le_rfl)
  rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  exact sum_le_tsum _

/-- A finite-dimensional space of functions which is invariant under the scaling maps of `G`, and
whose elements grow at most like `r^{-m}` from the cylinder `Q_r` to `Q_1`. The averages are taken
with the exponent `s`. -/
structure ApproximationSpace (G : CylinderGeometry X μ) (s : ℝ≥0∞) (m : ℝ) where
  /-- The functions of the space. -/
  carrier : Submodule ℝ (X → ℝ)
  /-- The space has finite dimension. -/
  finiteDimensional : FiniteDimensional ℝ carrier
  /-- The space is invariant under the scaling maps. -/
  comp_map : ∀ p ∈ carrier, ∀ z r, 0 < r → p ∘ G.map z r ∈ carrier
  /-- The functions are integrable on the unit cylinder. -/
  memLp : ∀ p ∈ carrier, MemLp p s (G.avgMeasure G.origin 1)
  /-- A function of the space is determined by its values on the unit cylinder. -/
  eq_zero_of_ae : ∀ p ∈ carrier, p =ᵐ[G.avgMeasure G.origin 1] 0 → p = 0
  /-- The growth of the functions of the space. -/
  growth : ∃ C : ℝ, ∀ p ∈ carrier, ∀ r, 0 < r → r ≤ 1 →
    eLpNorm p s (G.avgMeasure G.origin 1) ≤
      ENNReal.ofReal (C * r ^ (-m)) * eLpNorm p s (G.avgMeasure G.origin r)

namespace ApproximationSpace

variable {G : CylinderGeometry X μ} {s : ℝ≥0∞} {m β : ℝ} (P : ApproximationSpace G s m)

/-- Every function of the space is the rescaling of another one. -/
theorem exists_comp_map_eq {p : X → ℝ} (hp : p ∈ P.carrier) (z : X) {r : ℝ} (hr : 0 < r) :
    ∃ q ∈ P.carrier, q ∘ G.map z r = p := by
  have := P.finiteDimensional
  let L : P.carrier →ₗ[ℝ] P.carrier :=
    { toFun := fun q ↦ ⟨q.val ∘ G.map z r, P.comp_map _ q.property z r hr⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hL : Function.Injective L := fun q q' h ↦
    Subtype.ext ((G.surjective_map z r hr).injective_comp_right (congrArg Subtype.val h))
  obtain ⟨q, hq⟩ := LinearMap.injective_iff_surjective.1 hL ⟨p, hp⟩
  exact ⟨q.val, q.property, congrArg Subtype.val hq⟩

/-- The growth condition between two arbitrary radii. -/
theorem exists_growth : ∃ C : ℝ, 0 < C ∧ ∀ p ∈ P.carrier, ∀ ρ r, 0 < ρ → ρ ≤ r →
    eLpNorm p s (G.avgMeasure G.origin r) ≤
      ENNReal.ofReal (C * (r / ρ) ^ m) * eLpNorm p s (G.avgMeasure G.origin ρ) := by
  obtain ⟨C, hC⟩ := P.growth
  refine ⟨max C 1, by positivity, fun p hp ρ r hρ hρr ↦ ?_⟩
  have hr := hρ.trans_le hρr
  have h := hC _ (P.comp_map p hp G.origin r hr) (ρ / r) (by positivity) ((div_le_one hr).2 hρr)
  rw [CylinderGeometry.eLpNorm_comp_map s _ hr one_pos,
    CylinderGeometry.eLpNorm_comp_map s _ hr (by positivity), mul_one,
    mul_div_cancel₀ _ hr.ne'] at h
  refine h.trans ?_
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  gcongr
  exact le_max_left _ _

/-- A Cauchy sequence of functions of the space has its limit in the space. -/
theorem exists_tendsto (hs : 1 ≤ s) {p : ℕ → X → ℝ} (hp : ∀ j, p j ∈ P.carrier) {K lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam : lam < 1)
    (h : ∀ j, eLpNorm (p (j + 1) - p j) s (G.avgMeasure G.origin 1) ≤
      ENNReal.ofReal (K * lam ^ j)) :
    ∃ q ∈ P.carrier,
      Tendsto (fun j ↦ eLpNorm (p j - q) s (G.avgMeasure G.origin 1)) atTop (𝓝 0) := by
  have := P.finiteDimensional
  have : Fact (1 ≤ s) := ⟨hs⟩
  let L : P.carrier →ₗ[ℝ] Lp ℝ s (G.avgMeasure G.origin 1) :=
    { toFun := fun q ↦ (P.memLp _ q.property).toLp _
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let a : ℕ → Lp ℝ s (G.avgMeasure G.origin 1) := fun j ↦ L ⟨p j, hp j⟩
  have ha : CauchySeq a := by
    refine cauchySeq_of_edist_le_geometric (ENNReal.ofReal lam) (ENNReal.ofReal K)
      (by simpa using hlam) ENNReal.ofReal_ne_top fun j ↦ ?_
    rw [edist_comm, ← ENNReal.ofReal_pow hlam0, ← ENNReal.ofReal_mul' (pow_nonneg hlam0 j)]
    exact (Lp.edist_toLp_toLp _ _ (P.memLp _ (hp _)) (P.memLp _ (hp _))).trans_le (h j)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete ha
  have hbL : b ∈ LinearMap.range L :=
    (Submodule.isClosed_of_finiteDimensional (LinearMap.range L)).mem_of_tendsto hb
      (Eventually.of_forall fun j ↦ ⟨_, rfl⟩)
  obtain ⟨q, rfl⟩ := hbL
  refine ⟨q.val, q.property, ?_⟩
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hb
  refine h1.congr fun j ↦ eLpNorm_congr_ae ?_
  exact ((P.memLp _ (hp j)).coeFn_toLp).sub ((P.memLp _ q.property).coeFn_toLp)

/-- **Consecutive approximations.** If `p_j ∈ P` approximates `u` on `Q_{2^{-j}}` up to an error
`M 2^{-jβ}`, then on every cylinder `Q_{2^{-i}}` the differences `p_{i+k+1} − p_{i+k}` decay
geometrically in `k`, with the ratio `2^{-(β-m)}`. -/
theorem exists_eLpNorm_succ_sub_le (hs : 1 ≤ s) (hβ : 0 ≤ β) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℝ) (u : X → ℝ) (p : ℕ → X → ℝ), 0 ≤ M → (∀ j, p j ∈ P.carrier) →
      (∀ j, eLpNorm (u - p j) s (G.avgMeasure G.origin ((1 / 2) ^ j)) ≤
        ENNReal.ofReal (M * ((1 / 2) ^ j) ^ β)) → ∀ i k : ℕ,
      eLpNorm (p (i + (k + 1)) - p (i + k)) s (G.avgMeasure G.origin ((1 / 2) ^ i)) ≤
        ENNReal.ofReal (K * M * ((1 / 2) ^ i) ^ β) *
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (β - m)) ^ k := by
  obtain ⟨C₀, hC₀, hgrow⟩ := P.exists_growth
  set D : ℝ := 2 ^ G.dim
  refine ⟨C₀ * 2 ^ m * (1 + D), by positivity, fun M u p hM hp hup i k ↦ ?_⟩
  have hr0 (j : ℕ) : (0 : ℝ) < (1 / 2) ^ j := by positivity
  have hle {i j : ℕ} (hij : i ≤ j) : ((1 : ℝ) / 2) ^ j ≤ (1 / 2) ^ i :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  -- two consecutive approximations are close on the smaller cylinder
  have hstep (j) : eLpNorm (p (j + 1) - p j) s (G.avgMeasure G.origin ((1 / 2) ^ (j + 1))) ≤
      ENNReal.ofReal ((1 + D) * M * ((1 / 2) ^ j) ^ β) := by
    have h1 := (CylinderGeometry.eLpNorm_avgMeasure_le hs G.origin (hr0 (j + 1)) (hle j.le_succ)
      (u - p j)).trans (mul_le_mul_right (hup j) _)
    rw [show ((1 : ℝ) / 2) ^ j / (1 / 2) ^ (j + 1) = 2 by rw [pow_succ]; field_simp,
      ← ENNReal.ofReal_mul (by positivity)] at h1
    have h2 := (hup (j + 1)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hr0 _).le (hle j.le_succ) hβ) hM))
    rw [← sub_sub_sub_cancel_left (p j) (p (j + 1)) u]
    refine (eLpNorm_sub_le hs).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  -- and, by the growth condition, on every larger cylinder
  refine (hgrow _ (P.carrier.sub_mem (hp _) (hp _)) _ _ (hr0 _) (hle (by omega))).trans
    ((mul_le_mul_right (hstep (i + k)) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have h1 : ((1 : ℝ) / 2) ^ i / (1 / 2) ^ (i + k + 1) = 2 * 2 ^ k := by
    rw [pow_succ, pow_add]
    field_simp
    rw [← mul_pow]
    norm_num
  have h2 : ((2 : ℝ) ^ k) ^ m * ((1 / 2) ^ k) ^ β = ((1 / 2) ^ (β - m)) ^ k := by
    rw [← Real.rpow_pow_comm (by norm_num), ← Real.rpow_pow_comm (by norm_num), ← mul_pow,
      Real.rpow_sub (by norm_num), one_div, Real.inv_rpow (by norm_num) m, div_inv_eq_mul,
      mul_comm]
  rw [h1, Real.mul_rpow (by norm_num) (by positivity), pow_add,
    Real.mul_rpow (by positivity) (by positivity), ← h2]
  congr 1
  ring

/-- Campanato's lemma on the unit cylinder: existence. -/
theorem exists_approximation_unit (hs : 1 ≤ s) (hβ : 0 ≤ β) (hmβ : m < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ) (u : X → ℝ), 0 ≤ M →
      (∀ r, 0 < r → r ≤ 1 → ∃ p ∈ P.carrier,
        eLpNorm (u - p) s (G.avgMeasure G.origin r) ≤ ENNReal.ofReal (M * r ^ β)) →
      ∃ p ∈ P.carrier, ∀ r, 0 < r → r ≤ 1 →
        eLpNorm (u - p) s (G.avgMeasure G.origin r) ≤ ENNReal.ofReal (C * M * r ^ β) := by
  obtain ⟨K, hK0, hstep⟩ := P.exists_eLpNorm_succ_sub_le hs hβ
  obtain ⟨C₁, hC₁, hgeo⟩ := exists_approximation_of_geometric G hs hβ (θ := 1 / 2)
    (by norm_num) (by norm_num)
  set lam : ℝ := (1 / 2) ^ (β - m) with hlam
  have hlam0 : 0 < lam := by positivity
  have hsum : 0 < 1 - lam :=
    sub_pos.2 (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith))
  refine ⟨C₁ * (1 + K / (1 - lam)), by positivity, fun M u hM h ↦ ?_⟩
  have hr0 (j : ℕ) : (0 : ℝ) < (1 / 2) ^ j := by positivity
  have hr1 (j : ℕ) : ((1 : ℝ) / 2) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  choose p hp hup using fun j : ℕ ↦ h _ (hr0 j) (hr1 j)
  have hdiff := hstep M u p hM hp hup
  obtain ⟨q, hq, hlim⟩ := P.exists_tendsto hs hp hlam0.le (sub_pos.1 hsum) (K := K * M) fun j ↦ by
    simpa [ENNReal.ofReal_mul (mul_nonneg hK0.le hM), ENNReal.ofReal_pow hlam0.le] using hdiff 0 j
  -- the limit is close to every approximation
  have key (i : ℕ) : eLpNorm (u - q) s (G.avgMeasure G.origin ((1 / 2) ^ i * 1)) ≤
      ENNReal.ofReal ((1 + K / (1 - lam)) * M * ((1 / 2) ^ β) ^ i) := by
    have hpq := eLpNorm_sub_le_of_geometric hs (p := fun k ↦ p (i + k)) (hdiff i)
      (PDEResLib.tendsto_zero_of_le_const_mul ENNReal.ofReal_ne_top
        (hlim.comp (tendsto_add_atTop_nat i))
        (.of_forall fun k ↦ by
          simpa [add_comm] using
            CylinderGeometry.eLpNorm_avgMeasure_le hs G.origin (hr0 i) (hr1 i) (p (i + k) - q)))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hlam0.le, ← ENNReal.ofReal_inv_of_pos hsum,
      ← ENNReal.ofReal_mul (by positivity)] at hpq
    rw [mul_one, Real.rpow_pow_comm (by norm_num), ← sub_add_sub_cancel u (p i) q]
    refine (eLpNorm_add_le hs).trans ((add_le_add (hup i) hpq).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  refine ⟨q, hq, fun r hr hr1' ↦ ?_⟩
  obtain ⟨_, rfl, h⟩ := hgeo {q} G.origin 1 ((1 + K / (1 - lam)) * M) u one_pos (by positivity)
    (fun i ↦ ⟨q, rfl, key i⟩) r hr hr1'
  simpa [mul_assoc] using h

/-- A function of the space whose averages over `Q_r(o)` decay like `r^β`, `β > m`, vanishes. -/
theorem eq_zero_of_decay (hs : 1 ≤ s) (hmβ : m < β) {q : X → ℝ} (hq : q ∈ P.carrier) {M : ℝ}
    (h : ∀ r, 0 < r → r ≤ 1 →
      eLpNorm q s (G.avgMeasure G.origin r) ≤ ENNReal.ofReal (M * r ^ β)) : q = 0 := by
  obtain ⟨C, hC, hgrow⟩ := P.exists_growth
  refine P.eq_zero_of_ae q hq ?_
  have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (C * M * r ^ (β - m))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (Real.continuousAt_rpow_const 0 (β - m) (.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at h1
    simpa using ENNReal.tendsto_ofReal ((h1.mono_left nhdsWithin_le_nhds).const_mul (C * M))
  refine (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hs).ne').1
    (le_antisymm (ge_of_tendsto hlim ?_) bot_le)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with r ⟨hr0, hr1⟩
  refine (hgrow q hq r 1 hr0 hr1).trans ((mul_le_mul_right (h r hr0 hr1) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), one_div, Real.inv_rpow hr0.le, Real.rpow_sub hr0]
  congr 1
  field_simp

/-- **Campanato's lemma.** If on every cylinder `Q_r(z)`, `r ≤ R`, some element of `P` approximates
`u` up to an error `M (r/R)^β` with `β > m`, then exactly one element of `P` approximates `u` at all
these scales with errors `C M (r/R)^β`. The constant depends only on `P` and `β`. -/
theorem existsUnique_approximation (hs : 1 ≤ s) (hβ : 0 ≤ β) (hmβ : m < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : X) (R M : ℝ) (u : X → ℝ), 0 < R → 0 ≤ M →
      (∀ r, 0 < r → r ≤ R → ∃ p ∈ P.carrier,
        eLpNorm (u - p) s (G.avgMeasure z r) ≤ ENNReal.ofReal (M * (r / R) ^ β)) →
      ∃! p : X → ℝ, p ∈ P.carrier ∧ ∀ r, 0 < r → r ≤ R →
        eLpNorm (u - p) s (G.avgMeasure z r) ≤ ENNReal.ofReal (C * M * (r / R) ^ β) := by
  obtain ⟨C, hC, hunit⟩ := P.exists_approximation_unit hs hβ hmβ
  refine ⟨C, hC, fun z R M u hR hM h ↦ ?_⟩
  -- averages over `Q_{Rρ}(z)` become averages over `Q_ρ(o)`
  have hscale : ∀ (f g : X → ℝ) {ρ : ℝ}, 0 < ρ →
      eLpNorm (f ∘ G.map z R - g ∘ G.map z R) s (G.avgMeasure G.origin ρ) =
        eLpNorm (f - g) s (G.avgMeasure z (R * ρ)) := fun f g ρ hρ ↦
    CylinderGeometry.eLpNorm_comp_map s z hR hρ (f - g)
  obtain ⟨q', hq', hq'u⟩ := hunit M (u ∘ G.map z R) hM fun ρ hρ hρ1 ↦ by
    obtain ⟨p, hp, hpu⟩ := h (R * ρ) (by positivity) (by nlinarith)
    refine ⟨p ∘ G.map z R, P.comp_map p hp z R hR, ?_⟩
    rw [mul_div_cancel_left₀ ρ hR.ne'] at hpu
    exact (hscale _ _ hρ).trans_le hpu
  obtain ⟨q, hq, rfl⟩ := P.exists_comp_map_eq hq' z hR
  refine ⟨q, ⟨hq, fun r hr hrR ↦ ?_⟩, fun p ⟨hp, hpu⟩ ↦ ?_⟩
  · have h1 := hq'u (r / R) (by positivity) ((div_le_one hR).2 hrR)
    rwa [hscale _ _ (by positivity), mul_div_cancel₀ _ hR.ne'] at h1
  · have h1 : (p - q) ∘ G.map z R = 0 := by
      refine P.eq_zero_of_decay hs hmβ (P.comp_map _ (P.carrier.sub_mem hp hq) z R hR)
        (M := 2 * (C * M)) fun ρ hρ hρ1 ↦ ?_
      have h2 := hpu (R * ρ) (by positivity) (by nlinarith)
      rw [mul_div_cancel_left₀ ρ hR.ne'] at h2
      have h3 := hq'u ρ hρ hρ1
      rw [hscale _ _ hρ] at h3
      rw [CylinderGeometry.eLpNorm_comp_map s z hR hρ,
        show p - q = (u - q) - (u - p) by abel, two_mul, add_mul,
        ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (eLpNorm_sub_le hs).trans (add_le_add h3 h2)
    exact sub_eq_zero.1 ((G.surjective_map z R hR).injective_comp_right h1)

/-! ### Construction from coefficients -/

/-- For a linear family of functions `Φ v` with finitely many coefficients `v`, determined by their
values on the unit cylinder, the size of the coefficients is equivalent to the average of `Φ v`. -/
theorem _root_.EllipticRegularity.exists_norm_equiv_eLpNorm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ν : Measure X} (hs : 1 ≤ s) (Φ : V →ₗ[ℝ] X → ℝ)
    (hmem : ∀ v, MemLp (Φ v) s ν) (hzero : ∀ v, Φ v =ᵐ[ν] 0 → v = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ v, ENNReal.ofReal ‖v‖ ≤ ENNReal.ofReal K * eLpNorm (Φ v) s ν ∧
      eLpNorm (Φ v) s ν ≤ ENNReal.ofReal (K * ‖v‖) := by
  have : Fact (1 ≤ s) := ⟨hs⟩
  let L : V →ₗ[ℝ] Lp ℝ s ν :=
    { toFun := fun v ↦ (hmem v).toLp _
      map_add' := fun v w ↦ by
        simp only [map_add]
        rfl
      map_smul' := fun c v ↦ by
        simp only [map_smul]
        rfl }
  have hLn : ∀ v, eLpNorm (Φ v) s ν = ENNReal.ofReal ‖L v‖ := fun v ↦ by
    change _ = ENNReal.ofReal ‖(hmem v).toLp _‖
    rw [Lp.norm_toLp, ENNReal.ofReal_toReal (hmem v).eLpNorm_ne_top]
  have hker : LinearMap.ker L = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv ↦ hzero v ?_
    have h1 : eLpNorm (Φ v) s ν = 0 := by rw [hLn, hv]; simp
    exact (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hs).ne').1 h1
  obtain ⟨K, hK0, hK⟩ := L.exists_antilipschitzWith hker
  refine ⟨max K ‖LinearMap.toContinuousLinearMap L‖, lt_max_of_lt_left hK0, fun v ↦ ⟨?_, ?_⟩⟩
  · rw [hLn, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : ‖v‖ ≤ K * ‖L v‖ := by simpa using hK.le_mul_dist v 0
    exact h2.trans (by gcongr; exact le_max_left _ _)
  · rw [hLn]
    refine ENNReal.ofReal_le_ofReal ?_
    exact ((LinearMap.toContinuousLinearMap L).le_opNorm v).trans
      (by gcongr; exact le_max_right _ _)

/-- An approximation space given by a linear parametrization `Φ` of its functions by coefficients in
a finite-dimensional space `V`. The growth condition is reduced to an estimate of the coefficients:
if `Φ v ∘ T_{o,r} = Φ w`, then `‖v‖ ≤ r^{-m} ‖w‖`. -/
def ofLinearMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hs : 1 ≤ s) (Φ : V →ₗ[ℝ] X → ℝ) (hmem : ∀ v, MemLp (Φ v) s (G.avgMeasure G.origin 1))
    (hzero : ∀ v, Φ v =ᵐ[G.avgMeasure G.origin 1] 0 → v = 0)
    (hmap : ∀ v z r, 0 < r → ∃ w, Φ v ∘ G.map z r = Φ w)
    (hgrow : ∀ v r, 0 < r → r ≤ 1 →
      ∃ w, Φ v ∘ G.map G.origin r = Φ w ∧ ‖v‖ ≤ r ^ (-m) * ‖w‖) :
    ApproximationSpace G s m where
  carrier := LinearMap.range Φ
  finiteDimensional := inferInstance
  comp_map := by
    rintro _ ⟨v, rfl⟩ z r hr
    obtain ⟨w, hw⟩ := hmap v z r hr
    exact ⟨w, hw.symm⟩
  memLp := by
    rintro _ ⟨v, rfl⟩
    exact hmem v
  eq_zero_of_ae := by
    rintro _ ⟨v, rfl⟩ hv
    rw [hzero v hv, map_zero]
  growth := by
    obtain ⟨K, hK0, hK⟩ := exists_norm_equiv_eLpNorm hs Φ hmem hzero
    refine ⟨K * K, ?_⟩
    rintro _ ⟨v, rfl⟩ r hr hr1
    obtain ⟨w, hw, hvw⟩ := hgrow v r hr hr1
    have h1 : eLpNorm (Φ v) s (G.avgMeasure G.origin r) =
        eLpNorm (Φ w) s (G.avgMeasure G.origin 1) := by
      rw [← hw, CylinderGeometry.eLpNorm_comp_map s _ hr one_pos, mul_one]
    rw [h1]
    calc eLpNorm (Φ v) s (G.avgMeasure G.origin 1) ≤ ENNReal.ofReal (K * (r ^ (-m) * ‖w‖)) :=
          (hK v).2.trans (ENNReal.ofReal_le_ofReal (by gcongr))
      _ = ENNReal.ofReal (K * r ^ (-m)) * ENNReal.ofReal ‖w‖ := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal (K * r ^ (-m)) *
          (ENNReal.ofReal K * eLpNorm (Φ w) s (G.avgMeasure G.origin 1)) := by
          gcongr
          exact (hK w).1
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_right_comm]

end ApproximationSpace

end EllipticRegularity
