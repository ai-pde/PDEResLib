import PDEResLib.KineticTheory.Landau.Conservation
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Differentiating velocity convolutions of phase-space families

For a family `F(x, v)` of functions of the velocity `v ∈ ℝᵈ`, depending smoothly on a parameter
`x ∈ E`, with all derivatives decaying rapidly in `v`, locally uniformly in `x` (`LocDecay F`),
and a continuous kernel `K` of polynomial growth, the velocity convolution

  `(K ⋆ᵥ F)(x, v) = ∫ F(x, v − w) K(w) dw`

is smooth in `(x, v)` and every derivative falls on `F`:
`D_{(ξ, ζ)} (K ⋆ᵥ F) = K ⋆ᵥ (D_{(ξ, ζ)} F)`.

This is the analytic input of the Leibniz rule for the Landau coefficients `A[F] = Φ ∗ F`,
`b[F] = (∇·Φ) ∗ F` along phase-space families (BCGJVY Lemma 5.5): both `x`-derivatives and
`v`-derivatives move onto `F`.

## Main definitions

* `LocDecay F`: `F` is smooth and `(1 + |v|)^m |Dⁿ F(x, v)| ≤ C(n, m, R)` for `|x| ≤ R`;
* `LocPoly G`: `G` is smooth and `|Dⁿ G(x, v)| ≤ C(n, R) (1 + |v|)^{k(n, R)}` for `|x| ≤ R`;
* `vconv K F`: the velocity convolution `(x, v) ↦ ∫ F(x, v − w) K(w) dw`.

## Main statements

* `LocDecay.fderiv_apply`, `LocDecay.mul`: `LocDecay` is preserved by directional derivatives and
  by multiplication with `LocPoly` functions;
* `hasFDerivAt_vconv`, `fderiv_vconv_apply`: the first derivative of `K ⋆ᵥ F`;
* `contDiff_vconv`: `K ⋆ᵥ F` is smooth;
* `LocPoly.vconv`: `K ⋆ᵥ F` has polynomially bounded derivatives, locally uniformly in `x`.
-/

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KineticTheory.Landau

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `F` is smooth, and all its derivatives decay rapidly in `v`, locally uniformly in `x`. -/
def LocDecay (F : E × Vel d → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ ∀ (n m : ℕ) (R : ℝ), ∃ C, ∀ x v, ‖x‖ ≤ R →
    (1 + ‖v‖) ^ m * ‖iteratedFDeriv ℝ n F (x, v)‖ ≤ C

/-- `G` is smooth, and all its derivatives grow at most polynomially in `v`, locally uniformly in
`x`. -/
def LocPoly (G : E × Vel d → ℝ) : Prop :=
  ContDiff ℝ ∞ G ∧ ∀ (n : ℕ) (R : ℝ), ∃ C : ℝ, ∃ k : ℕ, ∀ x v, ‖x‖ ≤ R →
    ‖iteratedFDeriv ℝ n G (x, v)‖ ≤ C * (1 + ‖v‖) ^ k

/-- The velocity convolution `(K ⋆ᵥ F)(x, v) = ∫ F(x, v − w) K(w) dw`. -/
def vconv (K : Vel d → ℝ) (F : E × Vel d → ℝ) (p : E × Vel d) : ℝ :=
  ∫ w, F (p.1, p.2 - w) * K w

/-! ### Closure properties -/

/-- If `F` is smooth, then the norm of `iteratedFDeriv ℝ n (fun q => fderiv ℝ F q u) p` is bounded
above by `‖iteratedFDeriv ℝ (n + 1) F p‖ * ‖u‖`. -/
theorem norm_iteratedFDeriv_fderiv_apply_le {F : E × Vel d → ℝ} (hF : ContDiff ℝ ∞ F)
    (u : E × Vel d) (n : ℕ) (p : E × Vel d) :
    ‖iteratedFDeriv ℝ n (fun q => fderiv ℝ F q u) p‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) F p‖ * ‖u‖ := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by exact_mod_cast le_top)
  have e : (fun q => fderiv ℝ F q u) = (ContinuousLinearMap.apply ℝ ℝ u) ∘ fderiv ℝ F := rfl
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_left _ hd.contDiffAt
    (by exact_mod_cast le_top)]
  have hap : ‖ContinuousLinearMap.apply ℝ ℝ u‖ ≤ ‖u‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun T => by
      rw [ContinuousLinearMap.apply_apply, mul_comm]; exact T.le_opNorm u
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_fderiv, mul_comm]
  exact mul_le_mul_of_nonneg_left hap (norm_nonneg _)

/-- If `F` is smooth with derivatives rapidly decreasing in velocity locally uniformly in
position, then `F` is smooth. -/
theorem LocDecay.contDiff {F : E × Vel d → ℝ} (hF : LocDecay F) : ContDiff ℝ ∞ F := hF.1

/-- If `F` is smooth with derivatives rapidly decreasing in velocity locally uniformly in
position, then the map `fun q => fderiv ℝ F q u` is smooth with derivatives rapidly decreasing in
velocity locally uniformly in position. -/
theorem LocDecay.fderiv_apply {F : E × Vel d → ℝ} (hF : LocDecay F) (u : E × Vel d) :
    LocDecay fun q => fderiv ℝ F q u := by
  refine ⟨?_, fun n m R => ?_⟩
  · exact (hF.1.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
  · obtain ⟨C, hC⟩ := hF.2 (n + 1) m R
    refine ⟨C * ‖u‖, fun x v hx => ?_⟩
    calc (1 + ‖v‖) ^ m * ‖iteratedFDeriv ℝ n (fun q => fderiv ℝ F q u) (x, v)‖
        ≤ (1 + ‖v‖) ^ m * (‖iteratedFDeriv ℝ (n + 1) F (x, v)‖ * ‖u‖) := by
          gcongr; exact norm_iteratedFDeriv_fderiv_apply_le hF.1 u n (x, v)
      _ = ((1 + ‖v‖) ^ m * ‖iteratedFDeriv ℝ (n + 1) F (x, v)‖) * ‖u‖ := by ring
      _ ≤ C * ‖u‖ := by gcongr; exact hC x v hx

/-- If `G` has locally uniform polynomial velocity bounds on its derivatives, then the map `fun q
=> fderiv ℝ G q u` has locally uniform polynomial velocity bounds on its derivatives. -/
theorem LocPoly.fderiv_apply {G : E × Vel d → ℝ} (hG : LocPoly G) (u : E × Vel d) :
    LocPoly fun q => fderiv ℝ G q u := by
  refine ⟨?_, fun n R => ?_⟩
  · exact (hG.1.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
  · obtain ⟨C, k, hC⟩ := hG.2 (n + 1) R
    refine ⟨C * ‖u‖, k, fun x v hx => ?_⟩
    calc ‖iteratedFDeriv ℝ n (fun q => fderiv ℝ G q u) (x, v)‖
        ≤ ‖iteratedFDeriv ℝ (n + 1) G (x, v)‖ * ‖u‖ :=
          norm_iteratedFDeriv_fderiv_apply_le hG.1 u n (x, v)
      _ ≤ C * (1 + ‖v‖) ^ k * ‖u‖ := by gcongr; exact hC x v hx
      _ = _ := by ring

/-- If `F` is smooth with derivatives rapidly decreasing in velocity locally uniformly in
position, then `F` has locally uniform polynomial velocity bounds on its derivatives. -/
theorem LocDecay.locPoly {F : E × Vel d → ℝ} (hF : LocDecay F) : LocPoly F := by
  refine ⟨hF.1, fun n R => ?_⟩
  obtain ⟨C, hC⟩ := hF.2 n 0 R
  exact ⟨C, 0, fun x v hx => by simpa using hC x v hx⟩

/-- `LocDecay · LocPoly ⊆ LocDecay`. -/
theorem LocDecay.mul {F G : E × Vel d → ℝ} (hF : LocDecay F) (hG : LocPoly G) :
    LocDecay fun p => F p * G p := by
  refine ⟨hF.1.mul hG.1, fun n m R => ?_⟩
  choose CG kG hCG using fun i => hG.2 i R
  choose CF hCF using fun i => hF.2 i (m + kG (n - i)) R
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (|CF i| * |CG (n - i)|),
    fun x v hx => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hF.1 hG.1 (x, v)
    (by exact_mod_cast le_top)) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h1 := hCF i x v hx
  have h2 := hCG (n - i) x v hx
  have hA : 0 ≤ ‖iteratedFDeriv ℝ i F (x, v)‖ := norm_nonneg _
  have hB : 0 ≤ ‖iteratedFDeriv ℝ (n - i) G (x, v)‖ := norm_nonneg _
  have e : (1 + ‖v‖) ^ (m + kG (n - i)) = (1 + ‖v‖) ^ m * (1 + ‖v‖) ^ kG (n - i) := pow_add _ _ _
  rw [e] at h1
  have h3 : (1 + ‖v‖) ^ m * ‖iteratedFDeriv ℝ i F (x, v)‖ * (1 + ‖v‖) ^ kG (n - i) ≤ |CF i| :=
    by nlinarith [le_abs_self (CF i)]
  have h4 : ‖iteratedFDeriv ℝ (n - i) G (x, v)‖ ≤ |CG (n - i)| * (1 + ‖v‖) ^ kG (n - i) :=
    h2.trans (by gcongr; exact le_abs_self _)
  calc (1 + ‖v‖) ^ m * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i F (x, v)‖ *
        ‖iteratedFDeriv ℝ (n - i) G (x, v)‖)
      ≤ (1 + ‖v‖) ^ m * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i F (x, v)‖ *
        (|CG (n - i)| * (1 + ‖v‖) ^ kG (n - i))) := by gcongr
    _ = (n.choose i : ℝ) * |CG (n - i)| *
        ((1 + ‖v‖) ^ m * ‖iteratedFDeriv ℝ i F (x, v)‖ * (1 + ‖v‖) ^ kG (n - i)) := by ring
    _ ≤ (n.choose i : ℝ) * |CG (n - i)| * |CF i| := by gcongr
    _ = _ := by ring

/-- Assume `F` has locally uniform polynomial velocity bounds on its derivatives and `G` has
locally uniform polynomial velocity bounds on its derivatives. Then the map `fun p => F p * G p`
has locally uniform polynomial velocity bounds on its derivatives. -/
theorem LocPoly.mul {F G : E × Vel d → ℝ} (hF : LocPoly F) (hG : LocPoly G) :
    LocPoly fun p => F p * G p := by
  refine ⟨hF.1.mul hG.1, fun n R => ?_⟩
  choose CG kG hCG using fun i => hG.2 i R
  choose CF kF hCF using fun i => hF.2 i R
  set k := ∑ i ∈ Finset.range (n + 1), (kF i + kG (n - i))
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (|CF i| * |CG (n - i)|), k,
    fun x v hx => ?_⟩
  have hv : 1 ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
  refine (norm_iteratedFDeriv_mul_le hF.1 hG.1 (x, v) (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hk : kF i + kG (n - i) ≤ k := Finset.single_le_sum (f := fun i => kF i + kG (n - i))
    (fun _ _ => Nat.zero_le _) hi
  have h1 : ‖iteratedFDeriv ℝ i F (x, v)‖ ≤ |CF i| * (1 + ‖v‖) ^ kF i :=
    (hCF i x v hx).trans (by gcongr; exact le_abs_self _)
  have h2 : ‖iteratedFDeriv ℝ (n - i) G (x, v)‖ ≤ |CG (n - i)| * (1 + ‖v‖) ^ kG (n - i) :=
    (hCG (n - i) x v hx).trans (by gcongr; exact le_abs_self _)
  calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i F (x, v)‖ * ‖iteratedFDeriv ℝ (n - i) G (x, v)‖
      ≤ (n.choose i : ℝ) * (|CF i| * (1 + ‖v‖) ^ kF i) *
          (|CG (n - i)| * (1 + ‖v‖) ^ kG (n - i)) := by gcongr
    _ = (n.choose i : ℝ) * (|CF i| * |CG (n - i)|) * (1 + ‖v‖) ^ (kF i + kG (n - i)) := by
        rw [pow_add]; ring
    _ ≤ _ := by gcongr

/-- Assume `F` has locally uniform polynomial velocity bounds on its derivatives and `G` has
locally uniform polynomial velocity bounds on its derivatives. Then the map `fun p => F p + G p`
has locally uniform polynomial velocity bounds on its derivatives. -/
theorem LocPoly.add {F G : E × Vel d → ℝ} (hF : LocPoly F) (hG : LocPoly G) :
    LocPoly fun p => F p + G p := by
  refine ⟨hF.1.add hG.1, fun n R => ?_⟩
  obtain ⟨CF, kF, hCF⟩ := hF.2 n R
  obtain ⟨CG, kG, hCG⟩ := hG.2 n R
  refine ⟨|CF| + |CG|, kF + kG, fun x v hx => ?_⟩
  have hv : 1 ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
  rw [show (fun p => F p + G p) = F + G from rfl,
    iteratedFDeriv_add_apply (hF.1.contDiffAt.of_le (by exact_mod_cast le_top))
      (hG.1.contDiffAt.of_le (by exact_mod_cast le_top))]
  refine (norm_add_le _ _).trans ?_
  have h1 := (hCF x v hx).trans (mul_le_mul_of_nonneg_right (le_abs_self CF) (by positivity))
  have h2 := (hCG x v hx).trans (mul_le_mul_of_nonneg_right (le_abs_self CG) (by positivity))
  have e1 : (1 + ‖v‖) ^ kF ≤ (1 + ‖v‖) ^ (kF + kG) := pow_le_pow_right₀ hv (by omega)
  have e2 : (1 + ‖v‖) ^ kG ≤ (1 + ‖v‖) ^ (kF + kG) := pow_le_pow_right₀ hv (by omega)
  calc _ ≤ |CF| * (1 + ‖v‖) ^ kF + |CG| * (1 + ‖v‖) ^ kG := add_le_add h1 h2
    _ ≤ |CF| * (1 + ‖v‖) ^ (kF + kG) + |CG| * (1 + ‖v‖) ^ (kF + kG) := by gcongr
    _ = _ := by ring

/-- A constant function has locally uniform polynomial derivative bounds in velocity. -/
theorem LocPoly.const (a : ℝ) : LocPoly (E := E) (d := d) fun _ => a := by
  refine ⟨contDiff_const, fun n R => ⟨|a|, 0, fun x v _ => ?_⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [iteratedFDeriv_const_of_ne hn.ne']; simp

/-- Slices of `LocDecay` families decay rapidly with all their derivatives. -/
theorem LocDecay.slice_decay {F : E × Vel d → ℝ} (hF : LocDecay F) (x : E) (k n : ℕ) :
    ∃ C, ∀ v : Vel d, ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (fun v => F (x, v)) v‖ ≤ C := by
  obtain ⟨C, hC⟩ := hF.2 n k ‖x‖
  refine ⟨C, fun v => ?_⟩
  have e : (fun v => F (x, v)) = (fun p => F ((x, 0) + p)) ∘ ContinuousLinearMap.inr ℝ E (Vel d) :=
    funext fun v => by simp
  have h1 : ContDiff ℝ ∞ fun p => F ((x, 0) + p) := hF.1.comp (contDiff_const.add contDiff_id)
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ h1 _ (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_left]
  have h2 : ‖(iteratedFDeriv ℝ n F ((x, 0) + ContinuousLinearMap.inr ℝ E (Vel d) v)
      ).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ E (Vel d)‖ ≤
      ‖iteratedFDeriv ℝ n F (x, v)‖ := by
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have : (x, (0 : Vel d)) + ContinuousLinearMap.inr ℝ E (Vel d) v = (x, v) := by simp
    rw [this]
    refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun _ _ => ?_)
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp
  calc ‖v‖ ^ k * _ ≤ (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ n F (x, v)‖ := by
        gcongr; linarith [norm_nonneg v]
    _ ≤ C := hC x v le_rfl

/-- Assume `F` is smooth with derivatives rapidly decreasing in velocity locally uniformly in
position and `G` is smooth with derivatives rapidly decreasing in velocity locally uniformly in
position. Then the map `fun p => F p + G p` is smooth with derivatives rapidly decreasing in
velocity locally uniformly in position. -/
theorem LocDecay.add {F G : E × Vel d → ℝ} (hF : LocDecay F) (hG : LocDecay G) :
    LocDecay fun p => F p + G p := by
  refine ⟨hF.1.add hG.1, fun n m R => ?_⟩
  obtain ⟨CF, hCF⟩ := hF.2 n m R
  obtain ⟨CG, hCG⟩ := hG.2 n m R
  refine ⟨CF + CG, fun x v hx => ?_⟩
  rw [show (fun p => F p + G p) = F + G from rfl,
    iteratedFDeriv_add_apply (hF.1.contDiffAt.of_le (by exact_mod_cast le_top))
      (hG.1.contDiffAt.of_le (by exact_mod_cast le_top))]
  calc (1 + ‖v‖) ^ m * ‖iteratedFDeriv ℝ n F (x, v) + iteratedFDeriv ℝ n G (x, v)‖
      ≤ (1 + ‖v‖) ^ m * ‖iteratedFDeriv ℝ n F (x, v)‖ +
          (1 + ‖v‖) ^ m * ‖iteratedFDeriv ℝ n G (x, v)‖ := by
        rw [← mul_add]; gcongr; exact norm_add_le _ _
    _ ≤ CF + CG := add_le_add (hCF x v hx) (hCG x v hx)

/-- The zero function satisfies rapid velocity decay for every derivative locally uniformly in
position. -/
theorem LocDecay.zero : LocDecay (E := E) (d := d) fun _ => 0 := by
  refine ⟨contDiff_const, fun n m R => ⟨0, fun x v _ => ?_⟩⟩
  rw [iteratedFDeriv_fun_zero]; simp

/-- If `∀ F ∈ L, LocDecay F`, then `fun p => (L.map fun F => F p).sum` is smooth with derivatives
rapidly decreasing in velocity locally uniformly in position. -/
theorem LocDecay.list_sum {L : List (E × Vel d → ℝ)} (hL : ∀ F ∈ L, LocDecay F) :
    LocDecay fun p => (L.map fun F => F p).sum := by
  induction L with
  | nil => simpa using LocDecay.zero
  | cons F L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hL F List.mem_cons_self).add (ih fun G hG => hL G (List.mem_cons_of_mem _ hG))

/-- If `G` has locally uniform polynomial velocity bounds on its derivatives, then the map `fun p
=> -G p` has locally uniform polynomial velocity bounds on its derivatives. -/
theorem LocPoly.neg {G : E × Vel d → ℝ} (hG : LocPoly G) : LocPoly fun p => -G p := by
  have := hG.mul (LocPoly.const (-1))
  simpa using this

/-- A smooth function depending only on position has locally uniform polynomial velocity bounds on
its derivatives. -/
theorem LocPoly.comp_fst {a : E → ℝ} (ha : ContDiff ℝ ∞ a) [ProperSpace E] :
    LocPoly (d := d) fun p : E × Vel d => a p.1 := by
  refine ⟨ha.comp contDiff_fst, fun n R => ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    ((ha.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).norm.continuousOn)
  refine ⟨C, 0, fun x v hx => ?_⟩
  have e : (fun p : E × Vel d => a p.1) = a ∘ ContinuousLinearMap.fst ℝ E (Vel d) := rfl
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ ha _ (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ∏ _i : Fin n, ‖ContinuousLinearMap.fst ℝ E (Vel d)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by simpa using norm_fst_le p
  have h2 := hC x (by simpa using hx)
  rw [Real.norm_eq_abs, abs_norm] at h2
  simp only [pow_zero, mul_one]
  calc _ ≤ ‖iteratedFDeriv ℝ n a x‖ * 1 :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ C := by simpa using h2

/-- If `∀ p : E × Vel d, |L p| ≤ K * ‖p.2‖`, then the map `fun p => L p` has locally uniform
polynomial velocity bounds on its derivatives. -/
theorem LocPoly.clm (L : E × Vel d →L[ℝ] ℝ) {K : ℝ} (hL : ∀ p : E × Vel d, |L p| ≤ K * ‖p.2‖) :
    LocPoly fun p => L p := by
  refine ⟨L.contDiff, fun n R => ?_⟩
  refine ⟨(|K| + ‖L‖) * (1 + |R|), 1, fun x v hx => ?_⟩
  have hR : 0 ≤ |R| := abs_nonneg R
  have hv : 0 ≤ ‖v‖ := norm_nonneg v
  have hLn : 0 ≤ ‖L‖ := norm_nonneg L
  have hK : 0 ≤ |K| := abs_nonneg K
  rcases n with _ | n
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    refine (hL (x, v)).trans ?_
    have h1 : K * ‖v‖ ≤ |K| * ‖v‖ := mul_le_mul_of_nonneg_right (le_abs_self K) hv
    simp only [pow_one]
    nlinarith [mul_nonneg hK hv, mul_nonneg hLn hv, mul_nonneg (mul_nonneg hK hv) hR,
      mul_nonneg (mul_nonneg hLn hv) hR, mul_nonneg hK hR, mul_nonneg hLn hR]
  · rw [← norm_iteratedFDeriv_fderiv]
    have e : fderiv ℝ (fun p => L p) = fun _ => L := funext fun p => L.fderiv
    rw [e]
    rcases n with _ | n
    · rw [norm_iteratedFDeriv_zero]
      simp only [pow_one]
      nlinarith [mul_nonneg hK hv, mul_nonneg hLn hv, mul_nonneg (mul_nonneg hK hv) hR,
        mul_nonneg (mul_nonneg hLn hv) hR, mul_nonneg hK hR, mul_nonneg hLn hR]
    · rw [iteratedFDeriv_const_of_ne (by omega)]; simp; positivity

/-! ### The velocity convolution -/

section Conv

variable {K : Vel d → ℝ} {CK : ℝ} {k : ℕ}

/-- If `∀ z, |K z| ≤ CK * (1 + ‖z‖) ^ k` and `∀ v, (1 + ‖v‖) ^ (k + d + 1) * |a v| ≤ S`, then the
absolute value of `a (v - w) * K w` is bounded above by `S * CK * (1 + ‖v‖) ^ (k + d + 1) * (1 +
‖w‖) ^ (-((d : ℝ) + 1))`. -/
theorem vconv_integrand_le (hK : ∀ z, |K z| ≤ CK * (1 + ‖z‖) ^ k) {a : Vel d → ℝ} {S : ℝ}
    (ha : ∀ v, (1 + ‖v‖) ^ (k + d + 1) * |a v| ≤ S) (v w : Vel d) :
    |a (v - w) * K w| ≤ S * CK * (1 + ‖v‖) ^ (k + d + 1) * (1 + ‖w‖) ^ (-((d : ℝ) + 1)) := by
  have h := norm_conv_integrand_le (K := K) (C := CK) (k := k) (fun z => by simpa using hK z)
    (ContinuousLinearMap.mul ℝ ℝ) (b := 1) zero_le_one
    (fun x y => by simp [norm_mul]) (f := a) (S := S) (fun x => by simpa using ha x) v w
  simpa [Real.norm_eq_abs] using h

/-- Assume `K` is continuous, `∀ z, |K z| ≤ CK * (1 + ‖z‖) ^ k`, `a` is continuous, and `∀ v, (1 +
‖v‖) ^ (k + d + 1) * |a v| ≤ S`. Then `fun w => a (v - w) * K w` is integrable. -/
theorem integrable_vconv_integrand (hKc : Continuous K) (hK : ∀ z, |K z| ≤ CK * (1 + ‖z‖) ^ k)
    {a : Vel d → ℝ} (hac : Continuous a) {S : ℝ}
    (ha : ∀ v, (1 + ‖v‖) ^ (k + d + 1) * |a v| ≤ S) (v : Vel d) :
    Integrable fun w => a (v - w) * K w := by
  refine (integrable_one_add_norm_neg.const_mul
    (S * CK * (1 + ‖v‖) ^ (k + d + 1))).mono' ?_ ?_
  · exact ((hac.comp (continuous_const.sub continuous_id)).mul hKc).aestronglyMeasurable
  · exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]; exact vconv_integrand_le hK ha v w

/-- If `F` is smooth with derivatives rapidly decreasing in velocity locally uniformly in
position, then there exists `C` such that for every `x v`, if the norm of `x` is bounded above by
`R`, then `(1 + ‖v‖) ^ m * |‖fderiv ℝ F (x, v)‖|` is bounded above by `C`. -/
theorem norm_fderiv_le_of_locDecay {F : E × Vel d → ℝ} (hF : LocDecay F) (m : ℕ) (R : ℝ) :
    ∃ C, ∀ x v, ‖x‖ ≤ R → (1 + ‖v‖) ^ m * |‖fderiv ℝ F (x, v)‖| ≤ C := by
  obtain ⟨C, hC⟩ := hF.2 1 m R
  exact ⟨C, fun x v hx => by rw [abs_norm, ← norm_iteratedFDeriv_one]; exact hC x v hx⟩

/-- If `F` is smooth with derivatives rapidly decreasing in velocity locally uniformly in
position, then there exists `C` such that for every `x v`, if the norm of `x` is bounded above by
`R`, then `(1 + ‖v‖) ^ m * |F (x, v)|` is bounded above by `C`. -/
theorem abs_le_of_locDecay {F : E × Vel d → ℝ} (hF : LocDecay F) (m : ℕ) (R : ℝ) :
    ∃ C, ∀ x v, ‖x‖ ≤ R → (1 + ‖v‖) ^ m * |F (x, v)| ≤ C := by
  obtain ⟨C, hC⟩ := hF.2 0 m R
  exact ⟨C, fun x v hx => by
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]; exact hC x v hx⟩

omit [NormedSpace ℝ E] in
/-- If `p ∈ Metric.ball p₀ 1`, then the norm of `p.1` is bounded above by `‖p₀.1‖ + 1` and `1 +
‖p.2‖` is bounded above by `2 + ‖p₀.2‖`. -/
theorem norm_fst_le_of_mem_ball {p p₀ : E × Vel d} (hp : p ∈ Metric.ball p₀ 1) :
    ‖p.1‖ ≤ ‖p₀.1‖ + 1 ∧ 1 + ‖p.2‖ ≤ 2 + ‖p₀.2‖ := by
  rw [Metric.mem_ball, dist_eq_norm] at hp
  have h1 : ‖p.1 - p₀.1‖ ≤ ‖p - p₀‖ := norm_fst_le (p - p₀)
  have h2 : ‖p.2 - p₀.2‖ ≤ ‖p - p₀‖ := norm_snd_le (p - p₀)
  have h3 := norm_le_norm_add_norm_sub' p.1 p₀.1
  have h4 := norm_le_norm_add_norm_sub' p.2 p₀.2
  constructor <;> linarith

/-- **The derivative of a velocity convolution** falls on the family. -/
theorem hasFDerivAt_vconv (hKc : Continuous K) (hK : ∀ z, |K z| ≤ CK * (1 + ‖z‖) ^ k)
    {F : E × Vel d → ℝ} (hF : LocDecay F) (p₀ : E × Vel d) :
    HasFDerivAt (vconv K F) (∫ w, K w • fderiv ℝ F (p₀.1, p₀.2 - w)) p₀ := by
  set R := ‖p₀.1‖ + 1
  obtain ⟨C0, hC0⟩ := abs_le_of_locDecay hF (k + d + 1) R
  obtain ⟨C1, hC1⟩ := norm_fderiv_le_of_locDecay hF (k + d + 1) R
  have hFc : Continuous F := hF.1.continuous
  have hF'c : Continuous (fderiv ℝ F) := hF.1.continuous_fderiv (by simp)
  have hdiff : Differentiable ℝ F := hF.1.differentiable (by simp)
  have hint : ∀ p : E × Vel d, ‖p.1‖ ≤ R →
      Integrable fun w => F (p.1, p.2 - w) * K w := fun p hp =>
    integrable_vconv_integrand hKc hK
      (hFc.comp ((continuous_const (y := p.1)).prodMk (continuous_id (X := Vel d))))
      (fun v => hC0 p.1 v hp) p.2
  have hbound : ∀ w, ∀ p ∈ Metric.ball p₀ 1,
      ‖K w • fderiv ℝ F (p.1, p.2 - w)‖ ≤
        C1 * CK * (2 + ‖p₀.2‖) ^ (k + d + 1) * (1 + ‖w‖) ^ (-((d : ℝ) + 1)) := by
    intro w p hp
    obtain ⟨hp1, hp2⟩ := norm_fst_le_of_mem_ball hp
    have h := vconv_integrand_le hK (a := fun q => ‖fderiv ℝ F (p.1, q)‖)
      (fun v => hC1 p.1 v hp1) p.2 w
    have hC1' : 0 ≤ C1 := le_trans (by positivity) (hC1 p.1 p.2 hp1)
    have hCK : 0 ≤ CK := by
      have := hK 0; simp only [norm_zero, add_zero, one_pow, mul_one] at this
      exact le_trans (abs_nonneg _) this
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    rw [abs_mul, abs_norm] at h
    refine h.trans ?_
    gcongr
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun p : E × Vel d => fun w => F (p.1, p.2 - w) * K w)
    (F' := fun p : E × Vel d => fun w => K w • fderiv ℝ F (p.1, p.2 - w))
    (Metric.ball_mem_nhds p₀ one_pos) ?_ (hint p₀ (by simp [R])) ?_ (Eventually.of_forall hbound)
    (integrable_one_add_norm_neg.const_mul _) ?_
  · exact Eventually.of_forall fun p => ((hFc.comp (continuous_const.prodMk
      (continuous_const.sub continuous_id))).mul hKc).aestronglyMeasurable
  · exact (hKc.smul (hF'c.comp (continuous_const.prodMk
      (continuous_const.sub continuous_id)))).aestronglyMeasurable
  · refine Eventually.of_forall fun w p _ => ?_
    have hg : HasFDerivAt (fun q : E × Vel d => (q.1, q.2 - w))
        (ContinuousLinearMap.id ℝ (E × Vel d)) p := by
      have : (fun q : E × Vel d => (q.1, q.2 - w)) = fun q => q - (0, w) := by
        funext q; ext <;> simp
      rw [this]; exact (hasFDerivAt_id p).sub_const _
    have h := ((hdiff (p.1, p.2 - w)).hasFDerivAt.comp p hg).mul_const (K w)
    rw [ContinuousLinearMap.comp_id] at h
    exact h

/-- Assume `K` is continuous, `∀ z, |K z| ≤ CK * (1 + ‖z‖) ^ k`, and `F` is smooth with
derivatives rapidly decreasing in velocity locally uniformly in position. Then `fun w => K w •
fderiv ℝ F (p₀.1, p₀.2 - w)` is integrable. -/
theorem integrable_vconv_deriv (hKc : Continuous K) (hK : ∀ z, |K z| ≤ CK * (1 + ‖z‖) ^ k)
    {F : E × Vel d → ℝ} (hF : LocDecay F) (p₀ : E × Vel d) :
    Integrable fun w => K w • fderiv ℝ F (p₀.1, p₀.2 - w) := by
  obtain ⟨C1, hC1⟩ := norm_fderiv_le_of_locDecay hF (k + d + 1) ‖p₀.1‖
  have hF'c : Continuous (fderiv ℝ F) := hF.1.continuous_fderiv (by simp)
  refine (integrable_one_add_norm_neg.const_mul
    (C1 * CK * (1 + ‖p₀.2‖) ^ (k + d + 1))).mono' ?_ (Eventually.of_forall fun w => ?_)
  · exact (hKc.smul (hF'c.comp (continuous_const.prodMk
      (continuous_const.sub continuous_id)))).aestronglyMeasurable
  · have h := vconv_integrand_le hK (a := fun q => ‖fderiv ℝ F (p₀.1, q)‖)
      (fun v => hC1 p₀.1 v le_rfl) p₀.2 w
    rw [abs_mul, abs_norm] at h
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact h

/-- Assume `K` is continuous, `∀ z, |K z| ≤ CK * (1 + ‖z‖) ^ k`, and `F` is smooth with
derivatives rapidly decreasing in velocity locally uniformly in position. Then `fderiv ℝ (vconv K
F) p u` equals `vconv K (fun q => fderiv ℝ F q u) p`. -/
theorem fderiv_vconv_apply (hKc : Continuous K) (hK : ∀ z, |K z| ≤ CK * (1 + ‖z‖) ^ k)
    {F : E × Vel d → ℝ} (hF : LocDecay F) (p u : E × Vel d) :
    fderiv ℝ (vconv K F) p u = vconv K (fun q => fderiv ℝ F q u) p := by
  rw [(hasFDerivAt_vconv hKc hK hF p).fderiv,
    ContinuousLinearMap.integral_apply (integrable_vconv_deriv hKc hK hF p)]
  unfold vconv
  congr 1; funext w
  simp [mul_comm]

/-- Assume `K` is continuous, `∀ z, |K z| ≤ CK * (1 + ‖z‖) ^ k`, and `F` is smooth with
derivatives rapidly decreasing in velocity locally uniformly in position. Then `vconv K F` is
differentiable. -/
theorem differentiable_vconv (hKc : Continuous K) (hK : ∀ z, |K z| ≤ CK * (1 + ‖z‖) ^ k)
    {F : E × Vel d → ℝ} (hF : LocDecay F) : Differentiable ℝ (vconv K F) :=
  fun p => (hasFDerivAt_vconv hKc hK hF p).differentiableAt

/-- **Velocity convolutions of `LocDecay` families are smooth.** -/
theorem contDiff_vconv [FiniteDimensional ℝ E] (hKc : Continuous K)
    (hK : ∀ z, |K z| ≤ CK * (1 + ‖z‖) ^ k) {F : E × Vel d → ℝ} (hF : LocDecay F) :
    ContDiff ℝ ∞ (vconv K F) := by
  have key : ∀ n : ℕ, ∀ F : E × Vel d → ℝ, LocDecay F → ContDiff ℝ n (vconv K F) := by
    intro n
    induction n with
    | zero => intro F hF; exact contDiff_zero.2 (differentiable_vconv hKc hK hF).continuous
    | succ n ih =>
      intro F hF
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
      refine ⟨differentiable_vconv hKc hK hF, fun h => absurd h (by simp), fun u => ?_⟩
      have e : (fun p => fderiv ℝ (vconv K F) p u) = vconv K (fun q => fderiv ℝ F q u) :=
        funext fun p => fderiv_vconv_apply hKc hK hF p u
      rw [e]; exact ih _ (hF.fderiv_apply u)
  exact contDiff_infty.2 fun n => key n F hF

end Conv

/-! ### The Landau coefficients as velocity convolutions -/

section Coefficients

open scoped RealInnerProductSpace

variable {γ : ℝ}

/-- The scalar kernel `z ↦ ⟪e, Φ(z) e'⟫`. -/
def kerC (γ : ℝ) (e e' : Vel d) (z : Vel d) : ℝ := ⟪e, kernel γ z e'⟫

/-- The scalar kernel `z ↦ ⟪e, (∇·Φ)(z)⟫`. -/
def kerD (γ : ℝ) (e : Vel d) (z : Vel d) : ℝ := ⟪e, kernelDiv γ z⟫

/-- If `0 ≤ γ`, then `kerC γ e e'` is continuous. -/
theorem continuous_kerC (hγ : 0 ≤ γ) (e e' : Vel d) : Continuous (kerC γ e e') :=
  continuous_const.inner (continuous_kernel (by linarith) e')

/-- If `0 ≤ γ`, then `kerD γ e` is continuous. -/
theorem continuous_kerD (hγ : 0 ≤ γ) (e : Vel d) : Continuous (kerD γ e) :=
  continuous_const.inner (continuous_kernelDiv hγ)

/-- If `0 ≤ γ`, then the norm of `kernel γ z e` is bounded above by `2 * ‖e‖ * (1 + ‖z‖) ^ ⌈γ +
2⌉₊`. -/
theorem norm_kernel_apply_le (hγ : 0 ≤ γ) (z e : Vel d) :
    ‖kernel γ z e‖ ≤ 2 * ‖e‖ * (1 + ‖z‖) ^ ⌈γ + 2⌉₊ := by
  have h := (kernelCLM γ z).le_opNorm e
  rw [kernelCLM_apply] at h
  refine h.trans ?_
  have := norm_kernelCLM_le (by linarith : -1 < γ) z
  calc ‖kernelCLM γ z‖ * ‖e‖ ≤ 2 * (1 + ‖z‖) ^ ⌈γ + 2⌉₊ * ‖e‖ := by gcongr
    _ = _ := by ring

/-- If `0 ≤ γ`, then the absolute value of `kerC γ e e' z` is bounded above by `(2 * ‖e‖ * ‖e'‖) *
(1 + ‖z‖) ^ ⌈γ + 2⌉₊`. -/
theorem abs_kerC_le (hγ : 0 ≤ γ) (e e' z : Vel d) :
    |kerC γ e e' z| ≤ (2 * ‖e‖ * ‖e'‖) * (1 + ‖z‖) ^ ⌈γ + 2⌉₊ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc ‖e‖ * ‖kernel γ z e'‖ ≤ ‖e‖ * (2 * ‖e'‖ * (1 + ‖z‖) ^ ⌈γ + 2⌉₊) := by
        gcongr; exact norm_kernel_apply_le hγ z e'
    _ = _ := by ring

/-- If `0 ≤ γ`, then the absolute value of `kerD γ e z` is bounded above by `(‖e‖ * |(d : ℝ) - 1|)
* (1 + ‖z‖) ^ ⌈γ + 1⌉₊`. -/
theorem abs_kerD_le (hγ : 0 ≤ γ) (e z : Vel d) :
    |kerD γ e z| ≤ (‖e‖ * |(d : ℝ) - 1|) * (1 + ‖z‖) ^ ⌈γ + 1⌉₊ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc ‖e‖ * ‖kernelDiv γ z‖ ≤ ‖e‖ * (|(d : ℝ) - 1| * (1 + ‖z‖) ^ ⌈γ + 1⌉₊) := by
        gcongr; exact norm_kernelDiv_le_pow hγ z
    _ = _ := by ring

/-- `⟪e, A[F(x, ·)](v) e'⟫ = (kerC ⋆ᵥ F)(x, v)`. -/
theorem inner_diffMatrix_eq_vconv (hγ : 0 ≤ γ) {F : E × Vel d → ℝ} (hF : LocDecay F)
    (x : E) (v e e' : Vel d) :
    ⟪e, diffMatrix γ (fun w => F (x, w)) v e'⟫ = vconv (kerC γ e e') F (x, v) := by
  obtain ⟨S, hS⟩ := abs_le_of_locDecay hF (⌈γ + 2⌉₊ + d + 1) ‖x‖
  have hFc : Continuous fun w => F (x, w) :=
    hF.1.continuous.comp (continuous_const.prodMk continuous_id)
  have hK : ∀ z : Vel d, ‖kernel γ z e'‖ ≤ (2 * ‖e'‖) * (1 + ‖z‖) ^ ⌈γ + 2⌉₊ :=
    fun z => norm_kernel_apply_le hγ z e'
  have hi0 : Integrable fun w => F (x, v - w) * ‖kernel γ w e'‖ :=
    integrable_vconv_integrand (continuous_kernel (by linarith) e').norm
      (fun z => by rw [abs_norm]; exact hK z) hFc (fun v => hS x v le_rfl) v
  have hi1 : Integrable fun w => F (x, v - w) • kernel γ w e' := by
    refine hi0.norm.mono' ((hFc.comp (continuous_const.sub continuous_id)).smul
      (continuous_kernel (by linarith) e')).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [norm_smul, Real.norm_eq_abs, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm]
  have hi2 : Integrable fun vs => F (x, vs) • kernel γ (v - vs) e' := by
    have := hi1.comp_sub_left v
    simpa only [sub_sub_cancel] using this
  unfold diffMatrix vconv
  rw [← integral_inner hi2]
  simp only [inner_smul_right]
  rw [← integral_sub_left_eq_self (fun vs => F (x, vs) * ⟪e, kernel γ (v - vs) e'⟫) volume v]
  simp only [sub_sub_cancel, kerC]

/-- `⟪e, b[F(x, ·)](v)⟫ = (kerD ⋆ᵥ F)(x, v)`. -/
theorem inner_drift_eq_vconv (hγ : 0 ≤ γ) {F : E × Vel d → ℝ} (hF : LocDecay F)
    (x : E) (v e : Vel d) :
    ⟪e, drift γ (fun w => F (x, w)) v⟫ = vconv (kerD γ e) F (x, v) := by
  obtain ⟨S, hS⟩ := abs_le_of_locDecay hF (⌈γ + 1⌉₊ + d + 1) ‖x‖
  have hFc : Continuous fun w => F (x, w) :=
    hF.1.continuous.comp (continuous_const.prodMk continuous_id)
  have hK : ∀ z : Vel d, ‖kernelDiv γ z‖ ≤ |(d : ℝ) - 1| * (1 + ‖z‖) ^ ⌈γ + 1⌉₊ :=
    norm_kernelDiv_le_pow hγ
  have hi0 : Integrable fun w => F (x, v - w) * ‖kernelDiv γ w‖ :=
    integrable_vconv_integrand (continuous_kernelDiv hγ).norm
      (fun z => by rw [abs_norm]; exact hK z) hFc (fun v => hS x v le_rfl) v
  have hi1 : Integrable fun w => F (x, v - w) • kernelDiv γ w := by
    refine hi0.norm.mono' ((hFc.comp (continuous_const.sub continuous_id)).smul
      (continuous_kernelDiv hγ)).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [norm_smul, Real.norm_eq_abs, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm]
  have hi2 : Integrable fun vs => F (x, vs) • kernelDiv γ (v - vs) := by
    have := hi1.comp_sub_left v
    simpa only [sub_sub_cancel] using this
  unfold drift vconv
  rw [← integral_inner hi2]
  simp only [inner_smul_right]
  rw [← integral_sub_left_eq_self (fun vs => F (x, vs) * ⟪e, kernelDiv γ (v - vs)⟫) volume v]
  simp only [sub_sub_cancel, kerD]

end Coefficients

end KineticTheory.Landau
