import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.BoundedLift
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Torus.VectorField

/-!
# Solenoidal fields `Hˢ_σ(𝕋ᵈ)` and the duality `H^{s−1} × H^{s+1} → ℂ`

## Main definitions

* `VectorField.pair f w = ⟨f, w⟩_{Hˢ}` for `f ∈ H^{s−1}`, `w ∈ H^{s+1}` (the duality extending the
  `Hˢ` inner product) and its real part `VectorField.rpair` as a real bilinear form;
* `TorusSobolev.Solenoidal d s = Hˢ_σ`: the real Hilbert space of real divergence-free fields, with
  the inclusions `Solenoidal.inclusion : Hˢ_σ → Hᵗ_σ` (`t ≤ s`).

## Main statements

* `pair_inclusion_laplacian` (`⟨Δu, w⟩_{Hˢ} = −Σⱼ ⟨∂ⱼu, ∂ⱼw⟩_{Hˢ}`),
  `re_inner_laplacian_self_nonpos` (`Re⟨Δu, u⟩_{L²} ≤ 0`);
* `eq_zero_of_re_pair` — a real divergence-free `z ∈ H^{s−1}` with `Re⟨z, w⟩_{Hˢ} = 0` for all
  `w ∈ H^{s+1}_σ` vanishes;
* `isClosed_inclusion_image_solenoidal_closedBall` — closed `Hˢ`-balls of `Hˢ_σ` are closed in
  `Hᵗ`, `t ≤ s`;
* `Solenoidal.denseRange_inclusion`, `Solenoidal.not_finiteDimensional` (for `2 ≤ d`),
  completeness and separability of `Hˢ_σ`.
-/

noncomputable section

open Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace PDEResLib

namespace TorusSobolev

variable {d : Type*} [Fintype d]

namespace VectorField

variable {s t : ℝ}

/-! ### The duality `H^{s−1} × H^{s+1} → ℂ` -/

/-- `⟨f, w⟩_{Hˢ} = Σᵢ Σₖ ⟨k⟩^{2s} conj(f̂ᵢ(k)) ŵᵢ(k)` for `f ∈ H^{s−1}`, `w ∈ H^{s+1}`. -/
def pair (f : VectorField d (s - 1)) (w : VectorField d (s + 1)) : ℂ :=
  ⟪(inclusion (by linarith) (bessel (-1) f) : VectorField d s),
    (inclusion (by linarith) (bessel 1 w) : VectorField d s)⟫_ℂ

/-- The pairing in Fourier coefficients. -/
theorem pair_eq_tsum (f : VectorField d (s - 1)) (w : VectorField d (s + 1)) :
    pair f w = ∑ i, ∑' k,
      ((bracket k ^ (2 * s) : ℝ) : ℂ) * (conj (coeff f i k) * coeff w i k) := by
  rw [pair, inner_eq_tsum]
  refine Finset.sum_congr rfl fun i _ ↦ tsum_congr fun k ↦ ?_
  rw [coeff_inclusion, coeff_inclusion, coeff_bessel, coeff_bessel, map_mul, Complex.conj_ofReal]
  have h : ((bracket k ^ (-1 : ℝ) : ℝ) : ℂ) * ((bracket k ^ (1 : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (bracket_pos k)]; norm_num
  linear_combination (((bracket k ^ (2 * s) : ℝ) : ℂ) * conj (coeff f i k) * coeff w i k) * h

/-- `|⟨f, w⟩_{Hˢ}| ≤ ‖f‖_{H^{s−1}} ‖w‖_{H^{s+1}}`. -/
theorem norm_pair_le (f : VectorField d (s - 1)) (w : VectorField d (s + 1)) :
    ‖pair f w‖ ≤ ‖f‖ * ‖w‖ := by
  rw [pair]
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
  exact mul_le_mul ((norm_inclusion_le _ _).trans_eq (norm_bessel _ _))
    ((norm_inclusion_le _ _).trans_eq (norm_bessel _ _)) (norm_nonneg _) (norm_nonneg _)

/-- For `f ∈ Hˢ`, the pairing is the `Hˢ` inner product. -/
theorem pair_inclusion_left (f : VectorField d s) (w : VectorField d (s + 1)) :
    pair (inclusion (by linarith) f) w = ⟪f, (inclusion (by linarith) w : VectorField d s)⟫_ℂ := by
  rw [pair_eq_tsum, inner_eq_tsum]
  simp only [coeff_inclusion]

/-- The real part of the pairing, as a real bilinear form. -/
def rpair : VectorField d (s - 1) →L[ℝ] VectorField d (s + 1) →L[ℝ] ℝ :=
  (innerSL ℝ (E := VectorField d s)).bilinearComp
    (((inclusion (by linarith)).comp (bessel (d := d) (s := s - 1) (-1))).restrictScalars ℝ)
    (((inclusion (by linarith)).comp (bessel (d := d) (s := s + 1) 1)).restrictScalars ℝ)

/-- `rpair f w = Re ⟨f, w⟩_{Hˢ}`. -/
theorem rpair_apply (f : VectorField d (s - 1)) (w : VectorField d (s + 1)) :
    rpair f w = (pair f w).re :=
  rfl

/-- `⟨Δu, w⟩_{Hˢ} = −Σⱼ ⟨∂ⱼu, ∂ⱼw⟩_{Hˢ}` for `u, w ∈ H^{s+1}`. -/
theorem pair_inclusion_laplacian (u w : VectorField d (s + 1)) :
    pair (inclusion (t := s - 1) (s := s + 1 - 2) (by linarith) (laplacian u)) w
      = -∑ j, ⟪(inclusion (t := s) (s := s + 1 - 1) (by linarith) (partialDeriv j u) :
          VectorField d s),
        inclusion (t := s) (s := s + 1 - 1) (by linarith) (partialDeriv j w)⟫_ℂ := by
  simp_rw [inner_eq_tsum]
  rw [pair_eq_tsum, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hS : ∀ j, Summable fun k ↦ ((bracket k ^ (2 * s) : ℝ) : ℂ) *
      (conj (coeff (inclusion (t := s) (s := s + 1 - 1) (by linarith) (partialDeriv j u)) i k) *
        coeff (inclusion (t := s) (s := s + 1 - 1) (by linarith) (partialDeriv j w)) i k) :=
    fun j ↦ (TorusSobolev.hasSum_inner
      (component i (inclusion (t := s) (s := s + 1 - 1) (by linarith) (partialDeriv j u)))
      (component i (inclusion (t := s) (s := s + 1 - 1) (by linarith) (partialDeriv j w)))).summable
  rw [← Summable.tsum_finsetSum (fun j _ ↦ hS j), ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  simp only [coeff_inclusion, coeff_laplacian, coeff_partialDeriv, map_mul, map_neg,
    Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat, normSq]
  push_cast
  simp only [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  linear_combination (-4 * ((bracket k ^ (2 * s) : ℝ) : ℂ) * (Real.pi : ℂ) ^ 2 * (k j : ℂ) ^ 2 *
    conj (coeff u i k) * coeff w i k) * Complex.I_sq

/-- `Re ⟨Δu, u⟩_{L²} ≤ 0` for `u ∈ Hˢ`, `s ≥ 2`. -/
theorem re_inner_laplacian_self_nonpos (hs : 2 ≤ s) (u : VectorField d s) :
    (⟪(inclusion (t := 0) (s := s - 2) (by linarith) (laplacian u) : VectorField d 0),
      inclusion (t := 0) (by linarith) u⟫_ℂ).re ≤ 0 := by
  have h : ⟪(inclusion (t := 0) (s := s - 2) (by linarith) (laplacian u) : VectorField d 0),
      inclusion (t := 0) (by linarith) u⟫_ℂ = ((∑ i, ∑' k, bracket k ^ (2 * (0 : ℝ)) *
        -(4 * Real.pi ^ 2 * normSq k * ‖coeff u i k‖ ^ 2) : ℝ) : ℂ) := by
    rw [inner_eq_tsum]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ tsum_congr fun k ↦ ?_
    simp only [coeff_inclusion, coeff_laplacian, map_mul, map_neg, Complex.conj_ofReal,
      ← Complex.conj_mul']
    push_cast
    ring
  rw [h, Complex.ofReal_re]
  refine Finset.sum_nonpos fun i _ ↦ tsum_nonpos fun k ↦ ?_
  have := normSq_nonneg k
  exact mul_nonpos_of_nonneg_of_nonpos (rpow_bracket_pos k _).le
    (neg_nonpos.2 (by positivity))

/-- A real divergence-free `z ∈ H^{s−1}` that pairs to zero with every `w ∈ H^{s+1}_σ`
vanishes. -/
theorem eq_zero_of_re_pair {z : VectorField d (s - 1)} (hz : z ∈ solenoidal d (s - 1))
    (h : ∀ w ∈ solenoidal d (s + 1), (pair z w).re = 0) : z = 0 := by
  obtain ⟨hzr, hzd⟩ := hz
  let w : VectorField d (s + 1) := inclusion (by linarith) (bessel (-2) z)
  have hws : w ∈ solenoidal d (s + 1) := ⟨(hzr.bessel _).inclusion, (hzd.bessel _).inclusion⟩
  have hp : pair z w = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [pair_eq_tsum, norm_sq_eq_tsum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [coeff_inclusion, coeff_bessel, show 2 * (s - 1) = 2 * s + -2 by ring,
      Real.rpow_add (bracket_pos k)]
    push_cast [← Complex.conj_mul']
    ring
  have h0 := h w hws
  rw [hp, Complex.ofReal_re] at h0
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)

/-- **Closed `Hˢ`-balls are closed in `Hᵗ`** (`t ≤ s`), also within the real divergence-free
fields: `inclusion (Hˢ_σ ∩ B̄_R)` is closed in `Hᵗ`. -/
theorem isClosed_inclusion_image_solenoidal_closedBall (h : t ≤ s) (R : ℝ) :
    IsClosed (inclusion h ''
      ((solenoidal d s : Set (VectorField d s)) ∩ Metric.closedBall 0 R)) := by
  refine IsSeqClosed.isClosed fun x p hx hp ↦ ?_
  choose y hy hyx using hx
  obtain ⟨z, hz, hzR, hzs⟩ := exists_mem_lift_of_tendsto_of_norm_le
    ((inclusion (d := d) h).restrictScalars ℝ) (fun n ↦ mem_closedBall_zero_iff.1 (hy n).2)
    isClosed_solenoidal (solenoidal d s).convex (fun n ↦ (hy n).1)
    (hp.congr fun n ↦ (hyx n).symm)
  exact ⟨z, ⟨hzs, mem_closedBall_zero_iff.2 hzR⟩, hz⟩

end VectorField

open VectorField

variable (d) in
/-- `Hˢ_σ`: real divergence-free vector fields in `Hˢ(𝕋ᵈ; ℂᵈ)`, a real Hilbert space. -/
abbrev Solenoidal (s : ℝ) : Type _ := ↥(solenoidal d s)

namespace Solenoidal

variable {s t : ℝ}

/-- `Hˢ_σ` is complete. -/
instance instCompleteSpace : CompleteSpace (Solenoidal d s) :=
  isClosed_solenoidal.isComplete.completeSpace_coe

/-- The inclusion `Hˢ_σ ⊂ Hᵗ_σ`, `t ≤ s`. -/
def inclusion (h : t ≤ s) : Solenoidal d s →L[ℝ] Solenoidal d t :=
  (((VectorField.inclusion (d := d) h).restrictScalars ℝ).comp
    (solenoidal d s).subtypeL).codRestrict (solenoidal d t)
    fun u ↦ ⟨u.property.1.inclusion, u.property.2.inclusion⟩

/-- The inclusion `Hˢ_σ ⊂ Hᵗ_σ` is the inclusion `Hˢ ⊂ Hᵗ` on the underlying fields. -/
@[simp] theorem coe_inclusion (h : t ≤ s) (u : Solenoidal d s) :
    (inclusion h u : VectorField d t) = VectorField.inclusion h (u : VectorField d s) := rfl

/-- The inclusion `Hˢ_σ ⊂ Hᵗ_σ` is injective. -/
theorem inclusion_injective (h : t ≤ s) : Function.Injective (inclusion (d := d) h) :=
  fun _ _ huv ↦ Subtype.ext (VectorField.inclusion_injective h (congrArg Subtype.val huv))

/-- `Hˢ_σ` is dense in `Hᵗ_σ`, `t ≤ s` (Fourier truncation preserves `Hᵗ_σ`). -/
theorem denseRange_inclusion (h : t ≤ s) : DenseRange (inclusion (d := d) h) := by
  intro u
  have hmem : ∀ N, VectorField.proj N (u : VectorField d t) ∈ solenoidal d t :=
    fun N ↦ ⟨u.property.1.proj N, u.property.2.proj N⟩
  have ht : Tendsto (fun N ↦ (⟨VectorField.proj N (u : VectorField d t), hmem N⟩ :
      Solenoidal d t)) atTop (𝓝 u) :=
    tendsto_subtype_rng.2 (VectorField.tendsto_proj _)
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun N ↦ ?_)
  obtain ⟨w, hw⟩ := exists_proj_eq_inclusion N (u : VectorField d t) h
  have hwc : ∀ i k, VectorField.coeff w i k =
      VectorField.coeff (VectorField.proj N (u : VectorField d t)) i k :=
    fun i k ↦ by rw [← hw, VectorField.coeff_inclusion]
  have hws : w ∈ solenoidal d s := ⟨fun i k ↦ by rw [hwc, hwc]; exact (hmem N).1 i k,
    fun k ↦ by simp_rw [hwc]; exact (hmem N).2 k⟩
  exact ⟨⟨w, hws⟩, Subtype.ext hw⟩

/-- For `d ≥ 2` there are infinitely many independent real divergence-free modes, so `Hˢ_σ` is
infinite-dimensional. -/
theorem not_finiteDimensional (hd : 2 ≤ Fintype.card d) :
    ¬ FiniteDimensional ℝ (Solenoidal d s) := by
  classical
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hd
  let K : ℕ → (d → ℤ) := fun n ↦ Pi.single b ((n : ℤ) + 1)
  have hKa : ∀ n, K n a = 0 := fun n ↦ Pi.single_eq_of_ne hab _
  have hKb : ∀ n, K n b = (n : ℤ) + 1 := fun n ↦ Pi.single_eq_same _ _
  have hKneg : ∀ m n, K n ≠ -K m := fun m n h ↦ by
    have := congrFun h b; rw [Pi.neg_apply, hKb, hKb] at this; omega
  have hKinj : ∀ m n, K n = K m ↔ n = m := fun m n ↦
    ⟨fun h ↦ by have := congrFun h b; rw [hKb, hKb] at this; omega, fun h ↦ h ▸ rfl⟩
  let v : ℕ → VectorField d s :=
    fun n ↦ ofComponents (Pi.single a (fourierMode (K n) + fourierMode (-K n)))
  have hcoeff : ∀ n i k, VectorField.coeff (v n) i k =
      if i = a then (if k = K n then 1 else 0) + (if k = -K n then 1 else 0) else 0 := by
    intro n i k
    rcases eq_or_ne i a with rfl | hi
    · simp [VectorField.coeff, v, Pi.single_apply]
    · simp [VectorField.coeff, v, hi]
  have hv : ∀ n, v n ∈ solenoidal d s := fun n ↦ by
    refine ⟨fun i k ↦ ?_, fun k ↦ Finset.sum_eq_zero fun i _ ↦ ?_⟩
    · simp only [hcoeff, neg_eq_iff_eq_neg, neg_neg]
      split_ifs <;> simp [add_comm]
    · rw [hcoeff]
      split_ifs with hi h1 h2 h2 <;> simp [*]
  have hli : LinearIndependent ℝ (fun n ↦ (⟨v n, hv n⟩ : Solenoidal d s)) := by
    refine linearIndependent_iff'.2 fun S g hg n hn ↦ ?_
    have := congrArg
      (fun w : Solenoidal d s ↦ VectorField.coeff (w : VectorField d s) a (K n)) hg
    simpa [VectorField.coeff_sum, hcoeff, hKneg, hKinj, hn] using this
  exact fun _ ↦ not_finite_iff_infinite.2 inferInstance hli.finite

end Solenoidal

end TorusSobolev

end PDEResLib
