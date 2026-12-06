import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Torus.VectorField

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
  refine Finset.sum_congr rfl fun i _ => tsum_congr fun k => ?_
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
  refine Finset.sum_congr rfl fun i _ => ?_
  have hS : ∀ j, Summable fun k => ((bracket k ^ (2 * s) : ℝ) : ℂ) *
      (conj (coeff (inclusion (t := s) (s := s + 1 - 1) (by linarith) (partialDeriv j u)) i k) *
        coeff (inclusion (t := s) (s := s + 1 - 1) (by linarith) (partialDeriv j w)) i k) :=
    fun j => (TorusSobolev.hasSum_inner
      (component i (inclusion (t := s) (s := s + 1 - 1) (by linarith) (partialDeriv j u)))
      (component i (inclusion (t := s) (s := s + 1 - 1) (by linarith) (partialDeriv j w)))).summable
  rw [← Summable.tsum_finsetSum (fun j _ => hS j), ← tsum_neg]
  refine tsum_congr fun k => ?_
  simp only [coeff_inclusion, coeff_laplacian, coeff_partialDeriv, map_mul, map_neg,
    Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat, normSq]
  push_cast
  simp only [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination (-4 * ((bracket k ^ (2 * s) : ℝ) : ℂ) * (Real.pi : ℂ) ^ 2 * (k j : ℂ) ^ 2 *
    conj (coeff u i k) * coeff w i k) * Complex.I_sq

/-- `Re ⟨Δu, u⟩_{L²} ≤ 0` for `u ∈ Hˢ`, `s ≥ 2`. -/
theorem re_inner_laplacian_self_nonpos (hs : 2 ≤ s) (u : VectorField d s) :
    (⟪(inclusion (t := 0) (s := s - 2) (by linarith) (laplacian u) : VectorField d 0),
      inclusion (t := 0) (by linarith) u⟫_ℂ).re ≤ 0 := by
  have h : ⟪(inclusion (t := 0) (s := s - 2) (by linarith) (laplacian u) : VectorField d 0),
      inclusion (t := 0) (by linarith) u⟫_ℂ = ((∑ i, ∑' k, bracket k ^ (2 * (0 : ℝ)) *
        -(4 * Real.pi ^ 2 * normSq k * ‖coeff u i k‖ ^ 2) : ℝ) : ℂ) := by
    rw [inner_eq_tsum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    have hc : conj (coeff u i k) * coeff u i k = ((‖coeff u i k‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.conj_mul]; norm_cast
    rw [coeff_inclusion, coeff_inclusion, coeff_laplacian, map_mul, map_neg, Complex.conj_ofReal]
    calc ((bracket k ^ (2 * (0 : ℝ)) : ℝ) : ℂ) * (-((4 * Real.pi ^ 2 * normSq k : ℝ) : ℂ) *
          conj (coeff u i k) * coeff u i k)
        = ((bracket k ^ (2 * (0 : ℝ)) : ℝ) : ℂ) * -((4 * Real.pi ^ 2 * normSq k : ℝ) : ℂ) *
          (conj (coeff u i k) * coeff u i k) := by ring
      _ = _ := by rw [hc]; push_cast; ring
  rw [h, Complex.ofReal_re]
  refine Finset.sum_nonpos fun i _ => tsum_nonpos fun k => ?_
  have := normSq_nonneg k
  exact mul_nonpos_of_nonneg_of_nonpos (rpow_bracket_pos k _).le
    (neg_nonpos.2 (by positivity))

/-- A real divergence-free `z ∈ H^{s−1}` that pairs to zero with every `w ∈ H^{s+1}_σ`
vanishes. -/
theorem eq_zero_of_re_pair {z : VectorField d (s - 1)} (hz : z ∈ solenoidal d (s - 1))
    (h : ∀ w ∈ solenoidal d (s + 1), (pair z w).re = 0) : z = 0 := by
  obtain ⟨hzr, hzd⟩ := hz
  have hle : s + 1 ≤ s - 1 - (-2) := by linarith
  obtain ⟨w, hw⟩ : ∃ w : VectorField d (s + 1), w = inclusion hle (bessel (-2) z) := ⟨_, rfl⟩
  have hws : w ∈ solenoidal d (s + 1) :=
    hw ▸ ⟨(hzr.bessel _).inclusion, (hzd.bessel _).inclusion⟩
  have hp : pair z w = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [pair_eq_tsum, norm_sq_eq_tsum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [hw, coeff_inclusion, coeff_bessel]
    have hb : bracket k ^ (2 * s) * bracket k ^ (-2 : ℝ) = bracket k ^ (2 * (s - 1)) := by
      rw [← Real.rpow_add (bracket_pos k)]; ring_nf
    have hc : conj (coeff z i k) * coeff z i k = ((‖coeff z i k‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.conj_mul]; norm_cast
    calc ((bracket k ^ (2 * s) : ℝ) : ℂ) * (conj (coeff z i k) *
          (((bracket k ^ (-2 : ℝ) : ℝ) : ℂ) * coeff z i k))
        = ((bracket k ^ (2 * s) * bracket k ^ (-2 : ℝ) : ℝ) : ℂ) *
          (conj (coeff z i k) * coeff z i k) := by push_cast; ring
      _ = _ := by rw [hb, hc]; push_cast; ring
  have h0 := h w hws
  rw [hp, Complex.ofReal_re] at h0
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)

/-- **Closed `Hˢ`-balls are closed in `Hᵗ`** (`t ≤ s`), also within the real divergence-free
fields: `inclusion (Hˢ_σ ∩ B̄_R)` is closed in `Hᵗ` (Fatou on the Fourier coefficients). -/
theorem isClosed_inclusion_image_solenoidal_closedBall (h : t ≤ s) (R : ℝ) :
    IsClosed (inclusion h ''
      ((solenoidal d s : Set (VectorField d s)) ∩ Metric.closedBall 0 R)) := by
  refine IsSeqClosed.isClosed fun x p hx hp => ?_
  choose y hy hyx using hx
  have hyR : ∀ n, ‖y n‖ ≤ R := fun n => by
    simpa [Metric.mem_closedBall, dist_zero_right] using (hy n).2
  have hR : 0 ≤ R := (norm_nonneg _).trans (hyR 0)
  -- coefficients converge
  have hc : ∀ i k, Tendsto (fun n => coeff (y n) i k) atTop (𝓝 (coeff p i k)) := fun i k => by
    have := ((continuous_coeff (s := t) i k).tendsto p).comp hp
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, ← hyx n, coeff_inclusion]
  set f : d → (d → ℤ) → ℝ := fun i k => bracket k ^ (2 * s) * ‖coeff p i k‖ ^ 2 with hf
  have hf0 : ∀ i k, 0 ≤ f i k := fun i k => mul_nonneg (rpow_bracket_pos k _).le (sq_nonneg _)
  -- finite partial sums are bounded by `R²`
  have key : ∀ F : Finset (d → ℤ), ∑ i, ∑ k ∈ F, f i k ≤ R ^ 2 := by
    intro F
    have ht : Tendsto (fun n => ∑ i, ∑ k ∈ F, bracket k ^ (2 * s) * ‖coeff (y n) i k‖ ^ 2)
        atTop (𝓝 (∑ i, ∑ k ∈ F, f i k)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
        tendsto_const_nhds.mul (((hc i k).norm).pow 2)
    refine le_of_tendsto' ht fun n => ?_
    calc ∑ i, ∑ k ∈ F, bracket k ^ (2 * s) * ‖coeff (y n) i k‖ ^ 2
        ≤ ∑ i, ∑' k, bracket k ^ (2 * s) * ‖coeff (y n) i k‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => Summable.sum_le_tsum _
            (fun k _ => mul_nonneg (rpow_bracket_pos k _).le (sq_nonneg _))
            (TorusSobolev.summable_norm_sq (component i (y n)))
      _ = ‖y n‖ ^ 2 := (norm_sq_eq_tsum _).symm
      _ ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hyR n) 2
  have hsum : ∀ i, Summable (f i) := fun i =>
    summable_of_sum_le (hf0 i) fun F =>
      (Finset.single_le_sum (f := fun i => ∑ k ∈ F, f i k)
        (fun i _ => Finset.sum_nonneg fun k _ => hf0 i k) (Finset.mem_univ i)).trans (key F)
  let z : VectorField d s := ofComponents fun i => ofCoeff (coeff p i) (hsum i)
  have hz : ∀ i k, coeff z i k = coeff p i k := fun i k => coeff_ofCoeff _ (hsum i) k
  have hpz : inclusion h z = p := ext_coeff fun i k => by rw [coeff_inclusion, hz]
  -- `p ∈ Hᵗ_σ`
  have hps : p ∈ solenoidal d t := isClosed_solenoidal.mem_of_tendsto hp
    (Eventually.of_forall fun n => by
      rw [← hyx n]; exact ⟨(hy n).1.1.inclusion, (hy n).1.2.inclusion⟩)
  refine ⟨z, ⟨⟨fun i k => ?_, fun k => ?_⟩, ?_⟩, hpz⟩
  · rw [hz, hz]; exact hps.1 i k
  · simp_rw [hz]; exact hps.2 k
  · rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_pow_le_pow_left₀ two_ne_zero hR ?_
    rw [norm_sq_eq_tsum]
    simp_rw [hz]
    have ht : Tendsto (fun F : Finset (d → ℤ) => ∑ i, ∑ k ∈ F, f i k) atTop
        (𝓝 (∑ i, ∑' k, f i k)) :=
      tendsto_finsetSum _ fun i _ => (hsum i).hasSum
    exact le_of_tendsto' ht key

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
    fun u => ⟨u.2.1.inclusion, u.2.2.inclusion⟩

/-- The inclusion `Hˢ_σ ⊂ Hᵗ_σ` is the inclusion `Hˢ ⊂ Hᵗ` on the underlying fields. -/
@[simp] theorem coe_inclusion (h : t ≤ s) (u : Solenoidal d s) :
    (inclusion h u : VectorField d t) = VectorField.inclusion h (u : VectorField d s) := rfl

/-- The inclusion `Hˢ_σ ⊂ Hᵗ_σ` is injective. -/
theorem inclusion_injective (h : t ≤ s) : Function.Injective (inclusion (d := d) h) :=
  fun _ _ huv => Subtype.ext (VectorField.inclusion_injective h (congrArg Subtype.val huv))

/-- `Hˢ_σ` is dense in `Hᵗ_σ`, `t ≤ s` (Fourier truncation preserves `Hᵗ_σ`). -/
theorem denseRange_inclusion (h : t ≤ s) : DenseRange (inclusion (d := d) h) := by
  intro u
  have hmem : ∀ N, VectorField.proj N (u : VectorField d t) ∈ solenoidal d t :=
    fun N => ⟨u.2.1.proj N, u.2.2.proj N⟩
  have ht : Tendsto (fun N => (⟨VectorField.proj N (u : VectorField d t), hmem N⟩ :
      Solenoidal d t)) atTop (𝓝 u) :=
    tendsto_subtype_rng.2 (VectorField.tendsto_proj _)
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun N => ?_)
  obtain ⟨w, hw⟩ := exists_proj_eq_inclusion N (u : VectorField d t) h
  have hwc : ∀ i k, VectorField.coeff w i k =
      VectorField.coeff (VectorField.proj N (u : VectorField d t)) i k :=
    fun i k => by rw [← hw, VectorField.coeff_inclusion]
  have hws : w ∈ solenoidal d s := ⟨fun i k => by rw [hwc, hwc]; exact (hmem N).1 i k,
    fun k => by simp_rw [hwc]; exact (hmem N).2 k⟩
  exact ⟨⟨w, hws⟩, Subtype.ext hw⟩

/-- For `d ≥ 2` there are infinitely many independent real divergence-free modes, so `Hˢ_σ` is
infinite-dimensional. -/
theorem not_finiteDimensional (hd : 2 ≤ Fintype.card d) :
    ¬ FiniteDimensional ℝ (Solenoidal d s) := by
  classical
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hd
  let K : ℕ → (d → ℤ) := fun n => Pi.single b ((n : ℤ) + 1)
  have hKa : ∀ n, K n a = 0 := fun n => Pi.single_eq_of_ne hab _
  have hKb : ∀ n, K n b = (n : ℤ) + 1 := fun n => Pi.single_eq_same _ _
  have hKinj : ∀ m n, K n = K m ↔ n = m := fun m n => by
    constructor
    · intro h; have := congrFun h b; rw [hKb, hKb] at this; omega
    · rintro rfl; rfl
  have hKneg : ∀ m n, K n ≠ -K m := fun m n h => by
    have := congrFun h b; rw [Pi.neg_apply, hKb, hKb] at this; omega
  let v : ℕ → VectorField d s :=
    fun n => ofComponents (Pi.single a (fourierMode (K n) + fourierMode (-K n)))
  have hcoeff : ∀ n i k, VectorField.coeff (v n) i k = if i = a then
      ((Pi.single (K n) 1 : (d → ℤ) → ℂ) k + (Pi.single (-K n) 1 : (d → ℤ) → ℂ) k) else 0 := by
    intro n i k
    change TorusSobolev.coeff ((Pi.single a (fourierMode (K n) + fourierMode (-K n)) :
      d → TorusSobolev d s) i) k = _
    by_cases hi : i = a
    · subst hi; simp
    · simp [hi]
  have hv : ∀ n, v n ∈ solenoidal d s := by
    intro n
    refine ⟨fun i k => ?_, fun k => ?_⟩
    · simp only [hcoeff, Pi.single_apply, neg_eq_iff_eq_neg, neg_neg]
      split_ifs <;> simp [add_comm]
    · rw [Finset.sum_eq_single a (fun j _ hj => by rw [hcoeff, if_neg hj, mul_zero])
        (fun h => absurd (Finset.mem_univ a) h), hcoeff, if_pos rfl]
      simp only [Pi.single_apply]
      split_ifs with h1 h2 h2
      · subst h1; simp [hKa]
      · subst h1; simp [hKa]
      · rw [h2]; simp [hKa]
      · simp
  have hval : ∀ m n, VectorField.coeff (v m) a (K n) = if n = m then 1 else 0 := by
    intro m n
    rw [hcoeff, if_pos rfl, Pi.single_apply, Pi.single_apply, if_neg (hKneg m n)]
    simp only [hKinj, add_zero]
  have hli : LinearIndependent ℝ (fun n => (⟨v n, hv n⟩ : Solenoidal d s)) := by
    rw [linearIndependent_iff']
    intro S g hg n hn
    have := congrArg
      (fun w : Solenoidal d s => VectorField.coeff (w : VectorField d s) a (K n)) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, VectorField.coeff_sum,
      VectorField.coeff_smul_real, hval, Submodule.coe_zero, VectorField.coeff_zero, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, hn,
      if_true] at this
    exact_mod_cast this
  intro hfin
  haveI := hli.finite
  exact not_finite ℕ

end Solenoidal

end TorusSobolev

end PDEResLib
