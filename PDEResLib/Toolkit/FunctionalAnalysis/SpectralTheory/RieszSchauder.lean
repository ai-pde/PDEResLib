import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Riesz–Schauder theory for compact operators

Let `T` be a compact operator on a Banach space `X` over a nontrivially normed field `𝕜` and
`μ ≠ 0`. Mathlib's Fredholm alternative (`hasEigenvalue_or_mem_resolventSet`) says that `μ` is
either an eigenvalue of `T` or in its resolvent set. This file adds the structure of the nonzero
spectrum:

* `finiteDimensional_ker_pow`: the generalized eigenspaces `ker (T − μ)ⁿ` are finite-dimensional
  (this needs `𝕜` complete: for `𝕜 = ℚ` and `X = ℝ`, the identity is compact and `ker (T − 1) = ℝ`
  is infinite-dimensional over `ℚ`);
* `isClosed_range_pow`: the ranges `ran (T − μ)ⁿ` are closed;
* `exists_ascent`, `exists_descent`: the kernels and ranges of `(T − μ)ⁿ` stabilize;
* `exists_isCompl`: `X = ker (T − μ)ⁿ ⊕ ran (T − μ)ⁿ` for all large `n`;
* `finite_spectrum_inter`: for `ε > 0` only finitely many spectral values satisfy `ε ≤ ‖μ‖`;
* `countable_spectrum`: the spectrum is countable.

## Proof

`(T − μ)ⁿ = K − ν` with `K` compact and `ν = −(−μ)ⁿ ≠ 0` (`rs_exists_compact_pow`). For such an
operator the kernel has a compact unit ball, and the operator is bounded below modulo its kernel
(a compactness argument), so its range is closed. Ascent, descent and the discreteness of the
spectrum all follow from one Riesz-lemma construction (`rs_false_of_increasing`,
`rs_false_of_decreasing`): a strictly monotone chain of closed `T`-invariant subspaces on which
`T − λₙ` steps down produces a sequence whose `T`-images are uniformly separated, contradicting
compactness.
-/

open Filter Topology Metric

open scoped Pointwise

noncomputable section

namespace RieszSchauder

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] {T : X →L[𝕜] X} {μ : 𝕜}

/-- `(T − μ)ⁿ` as a linear map. -/
abbrev powSub (T : X →L[𝕜] X) (μ : 𝕜) (n : ℕ) : X →ₗ[𝕜] X :=
  (((T - μ • 1) ^ n : X →L[𝕜] X) : X →ₗ[𝕜] X)

/-! ### Auxiliary constructions -/

section Aux

omit [CompleteSpace X] in
/-- A compact operator cannot uniformly separate the images of a bounded sequence. -/
private theorem rs_no_sep_seq (hT : IsCompactOperator T) {R ε : ℝ} (hε : 0 < ε) (f : ℕ → X)
    (hf : ∀ n, ‖f n‖ ≤ R) (hsep : ∀ m n, m < n → ε ≤ ‖T (f m) - T (f n)‖) : False := by
  obtain ⟨K, hK, hK'⟩ := hT.image_closedBall_subset_compact R
  obtain ⟨y, -, ψ, hψ, hψy⟩ := hK.tendsto_subseq (x := fun n ↦ T (f n))
    (fun n ↦ hK' ⟨f n, mem_closedBall_zero_iff.2 (hf n), rfl⟩)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hψy.cauchySeq ε hε
  have h1 : ‖T (f (ψ (N + 1))) - T (f (ψ N))‖ < ε := by
    simpa [dist_eq_norm] using hN (N + 1) (Nat.le_succ N)
  have h2 := hsep (ψ N) (ψ (N + 1)) (hψ (Nat.lt_succ_self N))
  rw [norm_sub_rev] at h2
  linarith

omit [CompleteSpace X] in
/-- One Riesz-lemma step inside a subspace `G ⊇ F` with `F` closed. -/
private theorem rs_riesz_step {F G : Submodule 𝕜 X} (hF : IsClosed (F : Set X)) (hFG : F ≤ G)
    (hne : ∃ x ∈ G, x ∉ F) {c : 𝕜} (hc : 1 < ‖c‖) :
    ∃ x ∈ G, ‖x‖ ≤ ‖c‖ + 1 ∧ ∀ y ∈ F, 1 ≤ ‖x - y‖ := by
  have h₁ : IsClosed ((F.comap G.subtype : Submodule 𝕜 G) : Set G) := by
    rw [Submodule.comap_coe]
    exact hF.preimage continuous_subtypeVal
  have h₂ : ∃ x : G, x ∉ F.comap G.subtype := by
    obtain ⟨x, hxG, hxF⟩ := hne
    exact ⟨⟨x, hxG⟩, by simpa using hxF⟩
  obtain ⟨⟨x, hx⟩, hxn, hxy⟩ := riesz_lemma_of_norm_lt hc (R := ‖c‖ + 1) (by linarith) h₁ h₂
  refine ⟨x, hx, by simpa using hxn, fun y hy ↦ ?_⟩
  have := hxy ⟨y, hFG hy⟩ (by simpa using hy)
  simpa using this

omit [CompleteSpace X] in
/-- A strictly increasing chain of closed `T`-invariant subspaces on which `T − λₙ` steps down,
with `‖λₙ‖ ≥ ε > 0`, contradicts compactness of `T`. -/
private theorem rs_false_of_increasing (hT : IsCompactOperator T) {ε : ℝ} (hε : 0 < ε)
    (V : ℕ → Submodule 𝕜 X) (hVc : ∀ n, IsClosed (V n : Set X)) (hmono : ∀ n, V n ≤ V (n + 1))
    (hstrict : ∀ n, ∃ x ∈ V (n + 1), x ∉ V n) (hinv : ∀ n, ∀ y ∈ V n, T y ∈ V n)
    (lam : ℕ → 𝕜) (hlam : ∀ n, ε ≤ ‖lam n‖)
    (hstep : ∀ n, ∀ y ∈ V (n + 1), T y - lam n • y ∈ V n) : False := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hmono' : Monotone V := monotone_nat_of_le_succ hmono
  choose f hfV hfn hfar using fun n ↦ rs_riesz_step (hVc n) (hmono n) (hstrict n) hc
  refine rs_no_sep_seq hT hε f hfn fun m n hmn ↦ ?_
  have hlam0 : lam n ≠ 0 := by
    intro h; have := hlam n; rw [h, norm_zero] at this; linarith
  set w := (T (f n) - lam n • f n) - T (f m) with hw
  have hwV : w ∈ V n :=
    Submodule.sub_mem _ (hstep n _ (hfV n)) (hinv n _ (hmono' (Nat.succ_le_of_lt hmn) (hfV m)))
  have hz : -((lam n)⁻¹ • w) ∈ V n := Submodule.neg_mem _ (Submodule.smul_mem _ _ hwV)
  have key : T (f m) - T (f n) = -(lam n • (f n - -((lam n)⁻¹ • w))) := by
    rw [sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hlam0, one_smul, hw]
    abel
  calc ε ≤ ‖lam n‖ * 1 := by rw [mul_one]; exact hlam n
    _ ≤ ‖lam n‖ * ‖f n - -((lam n)⁻¹ • w)‖ :=
        mul_le_mul_of_nonneg_left (hfar n _ hz) (norm_nonneg _)
    _ = ‖T (f m) - T (f n)‖ := by rw [key, norm_neg, norm_smul]

omit [CompleteSpace X] in
/-- A strictly decreasing chain of closed `T`-invariant subspaces on which `T − λₙ` steps down,
with `‖λₙ‖ ≥ ε > 0`, contradicts compactness of `T`. -/
private theorem rs_false_of_decreasing (hT : IsCompactOperator T) {ε : ℝ} (hε : 0 < ε)
    (W : ℕ → Submodule 𝕜 X) (hWc : ∀ n, IsClosed (W n : Set X)) (hanti : ∀ n, W (n + 1) ≤ W n)
    (hstrict : ∀ n, ∃ x ∈ W n, x ∉ W (n + 1)) (hinv : ∀ n, ∀ y ∈ W n, T y ∈ W n)
    (lam : ℕ → 𝕜) (hlam : ∀ n, ε ≤ ‖lam n‖)
    (hstep : ∀ n, ∀ y ∈ W n, T y - lam n • y ∈ W (n + 1)) : False := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hanti' : Antitone W := antitone_nat_of_succ_le hanti
  choose f hfW hfn hfar using fun n ↦ rs_riesz_step (hWc (n + 1)) (hanti n) (hstrict n) hc
  refine rs_no_sep_seq hT hε f hfn fun m n hmn ↦ ?_
  have hlam0 : lam m ≠ 0 := by
    intro h; have := hlam m; rw [h, norm_zero] at this; linarith
  set w := (T (f m) - lam m • f m) - T (f n) with hw
  have hwW : w ∈ W (m + 1) :=
    Submodule.sub_mem _ (hstep m _ (hfW m))
      (hanti' (Nat.succ_le_of_lt hmn) (hinv n _ (hfW n)))
  have hz : -((lam m)⁻¹ • w) ∈ W (m + 1) := Submodule.neg_mem _ (Submodule.smul_mem _ _ hwW)
  have key : T (f m) - T (f n) = lam m • (f m - -((lam m)⁻¹ • w)) := by
    rw [sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hlam0, one_smul, hw]
    abel
  calc ε ≤ ‖lam m‖ * 1 := by rw [mul_one]; exact hlam m
    _ ≤ ‖lam m‖ * ‖f m - -((lam m)⁻¹ • w)‖ :=
        mul_le_mul_of_nonneg_left (hfar m _ hz) (norm_nonneg _)
    _ = ‖T (f m) - T (f n)‖ := by rw [key, norm_smul]

omit [CompleteSpace X] in
/-- `(T − μ)ⁿ = K + (−μ)ⁿ` with `K` compact. -/
private theorem rs_exists_compact_pow (hT : IsCompactOperator T) (μ : 𝕜) (n : ℕ) :
    ∃ K : X →L[𝕜] X, IsCompactOperator K ∧
      (T - μ • 1) ^ n = K + (-μ) ^ n • (1 : X →L[𝕜] X) := by
  induction n with
  | zero => exact ⟨0, isCompactOperator_zero, by simp⟩
  | succ n ih =>
    obtain ⟨K, hK, hKe⟩ := ih
    refine ⟨K * (T - μ • 1) + (-μ) ^ n • T, ?_, ?_⟩
    · have h1 : IsCompactOperator (⇑K ∘ ⇑(T - μ • 1)) := hK.comp_clm _
      have h2 : IsCompactOperator ((-μ) ^ n • ⇑T) := hT.smul _
      exact h1.add h2
    · rw [pow_succ, hKe, add_mul, smul_mul_assoc, one_mul, pow_succ, smul_sub, smul_smul,
        mul_neg, neg_smul, sub_eq_add_neg]
      abel

omit [CompleteSpace X] in
/-- `(T − μ)ⁿ = K − ν` with `K` compact and `ν ≠ 0`. -/
private theorem rs_exists_compact_sub (hT : IsCompactOperator T) (hμ : μ ≠ 0) (n : ℕ) :
    ∃ K : X →L[𝕜] X, IsCompactOperator K ∧ ∃ ν : 𝕜, ν ≠ 0 ∧
      (T - μ • 1) ^ n = K - ν • (1 : X →L[𝕜] X) := by
  obtain ⟨K, hK, hKe⟩ := rs_exists_compact_pow hT μ n
  refine ⟨K, hK, -(-μ) ^ n, neg_ne_zero.2 (pow_ne_zero n (neg_ne_zero.2 hμ)), ?_⟩
  rw [hKe, neg_smul, sub_neg_eq_add]

variable {K : X →L[𝕜] X} {ν : 𝕜}

omit [CompleteSpace X] in
/-- Compactness extraction: if `u` is bounded and `(K − ν) u → y`, a subsequence of `u` converges
to some `w` with `(K − ν) w = y`. -/
private theorem rs_exists_subseq (hK : IsCompactOperator K) (hν : ν ≠ 0) {R : ℝ} {u : ℕ → X}
    (hu : ∀ k, ‖u k‖ ≤ R) {y : X}
    (hy : Tendsto (fun k ↦ (K - ν • 1 : X →L[𝕜] X) (u k)) atTop (𝓝 y)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w : X, Tendsto (u ∘ ψ) atTop (𝓝 w) ∧
      (K - ν • 1 : X →L[𝕜] X) w = y := by
  obtain ⟨C, hC, hC'⟩ := hK.image_closedBall_subset_compact R
  obtain ⟨v, -, ψ, hψ, hψv⟩ := hC.tendsto_subseq (x := fun k ↦ K (u k))
    (fun k ↦ hC' ⟨u k, mem_closedBall_zero_iff.2 (hu k), rfl⟩)
  have heq : u ∘ ψ = fun k ↦ ν⁻¹ • (K (u (ψ k)) - (K - ν • 1 : X →L[𝕜] X) (u (ψ k))) := by
    funext k
    simp only [Function.comp_apply, sub_apply, smul_apply, one_apply_eq_self, sub_sub_cancel,
      smul_smul, inv_mul_cancel₀ hν, one_smul]
  have hlim : Tendsto (u ∘ ψ) atTop (𝓝 (ν⁻¹ • (v - y))) := by
    rw [heq]
    exact (hψv.sub (hy.comp hψ.tendsto_atTop)).const_smul ν⁻¹
  refine ⟨ψ, hψ, _, hlim, ?_⟩
  have h1 : Tendsto (fun k ↦ (K - ν • 1 : X →L[𝕜] X) ((u ∘ ψ) k)) atTop
      (𝓝 ((K - ν • 1 : X →L[𝕜] X) (ν⁻¹ • (v - y)))) :=
    ((K - ν • 1 : X →L[𝕜] X).continuous.tendsto _).comp hlim
  exact tendsto_nhds_unique h1 (hy.comp hψ.tendsto_atTop)

omit [CompleteSpace X] in
/-- `K − ν` is bounded below modulo its kernel. -/
private theorem rs_exists_bound (hK : IsCompactOperator K) (hν : ν ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, infDist x (LinearMap.ker
      ((K - ν • 1 : X →L[𝕜] X) : X →ₗ[𝕜] X) : Set X) ≤ C * ‖(K - ν • 1 : X →L[𝕜] X) x‖ := by
  set S : X →L[𝕜] X := K - ν • 1 with hS
  set N : Submodule 𝕜 X := LinearMap.ker (S : X →ₗ[𝕜] X) with hN
  have hNne : (N : Set X).Nonempty := ⟨0, N.zero_mem⟩
  by_contra hcon
  push Not at hcon
  have hx : ∀ n : ℕ, ∃ x : X, ((n : ℝ) + 1) * ‖S x‖ < infDist x (N : Set X) :=
    fun n ↦ hcon _ (by positivity)
  choose x hxn using hx
  have hdpos : ∀ n, 0 < infDist (x n) (N : Set X) := fun n ↦
    lt_of_le_of_lt (by positivity) (hxn n)
  have hz : ∀ n, ∃ z ∈ (N : Set X), dist (x n) z < 2 * infDist (x n) (N : Set X) := fun n ↦
    (infDist_lt_iff hNne).1 (by linarith [hdpos n])
  choose z hzN hzd using hz
  set u : ℕ → X := fun n ↦ x n - z n with hu
  have hSu : ∀ n, S (u n) = S (x n) := fun n ↦ by
    have : S (z n) = 0 := hzN n
    simp [hu, map_sub, this]
  have hun : ∀ n, ‖u n‖ < 2 * infDist (x n) (N : Set X) := fun n ↦ by
    simpa [hu, dist_eq_norm] using hzd n
  have hdu : ∀ n, infDist (x n) (N : Set X) ≤ ‖u n‖ := fun n ↦ by
    simpa [hu, dist_eq_norm] using infDist_le_dist_of_mem (x := x n) (hzN n)
  have hu0 : ∀ n, u n ≠ 0 := fun n h ↦ by
    have := hdu n; rw [h, norm_zero] at this; linarith [hdpos n]
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hc0 : 0 < ‖c‖ := lt_trans one_pos hc
  choose a ha0 hwlt hwge _hjunk using fun n ↦ rescale_to_shell hc (ε := 1) one_pos (hu0 n)
  set w : ℕ → X := fun n ↦ a n • u n with hw
  -- lower bound on the distance to the kernel
  have hdw : ∀ n, 1 / (2 * ‖c‖) ≤ infDist (w n) (N : Set X) := by
    intro n
    rw [le_infDist hNne]
    intro y hy
    have hmem : z n + (a n)⁻¹ • y ∈ (N : Set X) :=
      N.add_mem (hzN n) (N.smul_mem _ hy)
    have h1 := infDist_le_dist_of_mem (x := x n) hmem
    have h2 : dist (w n) y = ‖a n‖ * dist (x n) (z n + (a n)⁻¹ • y) := by
      rw [dist_eq_norm, dist_eq_norm, ← norm_smul]
      congr 1
      simp only [hw, hu, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ (ha0 n), one_smul]
      abel
    have h3 : ‖w n‖ = ‖a n‖ * ‖u n‖ := norm_smul _ _
    have ha : 0 < ‖a n‖ := norm_pos_iff.2 (ha0 n)
    have hlt : ‖u n‖ < 2 * dist (x n) (z n + (a n)⁻¹ • y) :=
      lt_of_lt_of_le (hun n) (by linarith [h1])
    have h7 : ‖a n‖ * ‖u n‖ < 2 * (‖a n‖ * dist (x n) (z n + (a n)⁻¹ • y)) := by
      calc ‖a n‖ * ‖u n‖ < ‖a n‖ * (2 * dist (x n) (z n + (a n)⁻¹ • y)) :=
            mul_lt_mul_of_pos_left hlt ha
        _ = 2 * (‖a n‖ * dist (x n) (z n + (a n)⁻¹ • y)) := by ring
    have h8 : 1 / ‖c‖ ≤ ‖a n‖ * ‖u n‖ := h3 ▸ hwge n
    rw [div_le_iff₀ hc0] at h8
    have h9 : ‖a n‖ * ‖u n‖ * ‖c‖ ≤ 2 * (‖a n‖ * dist (x n) (z n + (a n)⁻¹ • y)) * ‖c‖ :=
      mul_le_mul_of_nonneg_right h7.le hc0.le
    rw [h2, div_le_iff₀ (by positivity)]
    linarith
  -- `S w → 0`
  have hSw : ∀ n, ‖S (w n)‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have h1 : ‖S (w n)‖ = ‖a n‖ * ‖S (x n)‖ := by
      rw [hw]; simp only [map_smul, norm_smul, hSu]
    have h2 : ‖w n‖ = ‖a n‖ * ‖u n‖ := norm_smul _ _
    have h3 := hwlt n
    have h4 := hxn n
    have h5 := hdu n
    have h6 : 0 ≤ ‖a n‖ := norm_nonneg _
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [h1, le_div_iff₀ hn1]
    have : ((n : ℝ) + 1) * ‖S (x n)‖ ≤ ‖u n‖ := by linarith
    calc ‖a n‖ * ‖S (x n)‖ * ((n : ℝ) + 1) = ‖a n‖ * (((n : ℝ) + 1) * ‖S (x n)‖) := by ring
      _ ≤ ‖a n‖ * ‖u n‖ := mul_le_mul_of_nonneg_left this h6
      _ ≤ 1 := by rw [← h2]; exact h3.le
  have hSw0 : Tendsto (fun n ↦ S (w n)) atTop (𝓝 0) :=
    squeeze_zero_norm hSw tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨ψ, -, w₀, hw₀, hSw₀⟩ :=
    rs_exists_subseq hK hν (R := 1) (u := w) (fun n ↦ (hwlt n).le) hSw0
  have hw₀N : w₀ ∈ (N : Set X) := hSw₀
  have hd : Tendsto (fun k ↦ dist ((w ∘ ψ) k) w₀) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hw₀
  obtain ⟨k, hk⟩ := (hd.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * ‖c‖) by
    positivity))).exists
  have := infDist_le_dist_of_mem (x := (w ∘ ψ) k) hw₀N
  have := hdw (ψ k)
  simp only [Function.comp_apply] at *
  linarith

omit [CompleteSpace X] in
/-- The range of `K − ν` is closed. -/
private theorem rs_isClosed_range (hK : IsCompactOperator K) (hν : ν ≠ 0) :
    IsClosed (Set.range (K - ν • 1 : X →L[𝕜] X)) := by
  set S : X →L[𝕜] X := K - ν • 1 with hS
  set N : Submodule 𝕜 X := LinearMap.ker (S : X →ₗ[𝕜] X) with hN
  have hNne : (N : Set X).Nonempty := ⟨0, N.zero_mem⟩
  obtain ⟨C, hC, hbound⟩ := rs_exists_bound hK hν
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  obtain ⟨ys, hys, hlim⟩ := mem_closure_iff_seq_limit.1 hy
  choose xs hxs using hys
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto ys hlim)
  have hz : ∀ k, ∃ z ∈ (N : Set X), dist (xs k) z < C * B + 1 := fun k ↦ by
    refine (infDist_lt_iff hNne).1 (lt_of_le_of_lt (hbound (xs k)) ?_)
    have : ‖S (xs k)‖ ≤ B := by rw [hxs k]; exact hB _ ⟨k, rfl⟩
    nlinarith
  choose z hzN hzd using hz
  have hu : ∀ k, ‖xs k - z k‖ ≤ C * B + 1 := fun k ↦ by
    rw [← dist_eq_norm]; exact (hzd k).le
  have hSu : ∀ k, S (xs k - z k) = ys k := fun k ↦ by
    have : S (z k) = 0 := hzN k
    rw [map_sub, this, sub_zero, hxs k]
  obtain ⟨-, -, w, -, hw⟩ := rs_exists_subseq hK hν (u := fun k ↦ xs k - z k) hu
    (y := y) (hlim.congr fun k ↦ (hSu k).symm)
  exact ⟨w, hw⟩

omit [CompleteSpace X] in
/-- The kernel of `K − ν` is finite-dimensional when `𝕜` is complete. -/
private theorem rs_finiteDimensional_ker [CompleteSpace 𝕜] (hK : IsCompactOperator K)
    (hν : ν ≠ 0) :
    FiniteDimensional 𝕜 (LinearMap.ker ((K - ν • 1 : X →L[𝕜] X) : X →ₗ[𝕜] X)) := by
  set S : X →L[𝕜] X := K - ν • 1 with hS
  set E := LinearMap.ker (S : X →ₗ[𝕜] X)
  obtain ⟨Kc, hKc, hKc'⟩ := hK.image_closedBall_subset_compact 1
  have hA : IsCompact (ν⁻¹ • Kc) := hKc.image (continuous_const_smul ν⁻¹)
  have hclosed : IsClosed (E : Set X) := S.isClosed_ker
  have hpre : IsCompact ((Subtype.val : E → X) ⁻¹' (ν⁻¹ • Kc)) :=
    hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hA
  refine FiniteDimensional.of_isCompact_closedBall₀ 𝕜 one_pos
    (hpre.of_isClosed_subset isClosed_closedBall fun x hx ↦ ?_)
  have hx1 : ‖(x : X)‖ ≤ 1 := by simpa using hx
  have hSx : S (x : X) = 0 := x.property
  have hKx : K (x : X) = ν • (x : X) := by
    have : K (x : X) - ν • (x : X) = 0 := by simpa [hS] using hSx
    exact sub_eq_zero.1 this
  have hmem : K (x : X) ∈ Kc := hKc' ⟨x, mem_closedBall_zero_iff.2 hx1, rfl⟩
  change (x : X) ∈ ν⁻¹ • Kc
  have : (x : X) = ν⁻¹ • K (x : X) := by rw [hKx, smul_smul, inv_mul_cancel₀ hν, one_smul]
  rw [this]
  exact Set.smul_mem_smul_set hmem

omit [CompleteSpace X] in
/-- `x` belongs to the kernel of `powSub T μ n` if and only if `((T - μ • 1) ^ n) x` vanishes. -/
theorem rs_mem_ker_powSub {n : ℕ} {x : X} :
    x ∈ LinearMap.ker (powSub T μ n) ↔ ((T - μ • 1) ^ n) x = 0 :=
  LinearMap.mem_ker

omit [CompleteSpace X] in
/-- `y` belongs to the range of `powSub T μ n` if and only if there exists `x` such that `((T - μ
• 1) ^ n) x` equals `y`. -/
theorem rs_mem_range_powSub {n : ℕ} {y : X} :
    y ∈ LinearMap.range (powSub T μ n) ↔ ∃ x, ((T - μ • 1) ^ n) x = y :=
  LinearMap.mem_range

omit [CompleteSpace X] in
/-- `T` commutes with `T - μ • 1`. -/
private theorem rs_commute (T : X →L[𝕜] X) (μ : 𝕜) : Commute T (T - μ • 1) :=
  (Commute.refl T).sub_right ((Commute.one_right T).smul_right μ)

omit [CompleteSpace X] in
/-- `(S ^ (a + b)) x` equals `(S ^ a) ((S ^ b) x)`. -/
private theorem rs_pow_add_apply (S : X →L[𝕜] X) (a b : ℕ) (x : X) :
    (S ^ (a + b)) x = (S ^ a) ((S ^ b) x) := by
  rw [pow_add, mul_apply_eq_comp]

end Aux

omit [CompleteSpace X] in
/-- If `T` is a compact operator and `μ ≠ 0`, then the kernel of `powSub T μ n` is finite
dimensional over `𝕜`. -/
theorem finiteDimensional_ker_pow [CompleteSpace 𝕜] (hT : IsCompactOperator T) (hμ : μ ≠ 0)
    (n : ℕ) : FiniteDimensional 𝕜 (LinearMap.ker (powSub T μ n)) := by
  obtain ⟨K, hK, ν, hν, he⟩ := rs_exists_compact_sub hT hμ n
  rw [powSub, he]
  exact rs_finiteDimensional_ker hK hν

omit [CompleteSpace X] in
/-- If `T` is a compact operator and `μ ≠ 0`, then `(LinearMap.range (powSub T μ n) : Set X)` is
closed. -/
theorem isClosed_range_pow (hT : IsCompactOperator T) (hμ : μ ≠ 0) (n : ℕ) :
    IsClosed (LinearMap.range (powSub T μ n) : Set X) := by
  obtain ⟨K, hK, ν, hν, he⟩ := rs_exists_compact_sub hT hμ n
  rw [powSub, he, LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  exact rs_isClosed_range hK hν

omit [CompleteSpace X] in
/-- If `T` is a compact operator and `μ ≠ 0`, then there exists `m : ℕ` such that for every `n`,
if `m` is bounded above by `n`, then the kernel of `powSub T μ n` equals the kernel of `powSub T μ
m`. -/
theorem exists_ascent (hT : IsCompactOperator T) (hμ : μ ≠ 0) :
    ∃ m : ℕ, ∀ n, m ≤ n → LinearMap.ker (powSub T μ n) = LinearMap.ker (powSub T μ m) := by
  set S : X →L[𝕜] X := T - μ • 1 with hS
  set V : ℕ → Submodule 𝕜 X := fun n ↦ LinearMap.ker (powSub T μ n) with hV
  have hmem : ∀ n x, x ∈ V n ↔ (S ^ n) x = 0 := fun n x ↦ rs_mem_ker_powSub
  -- stabilization
  have hstab : ∀ m, V m = V (m + 1) → ∀ n, m ≤ n → V n = V m := by
    intro m hm
    have hstep : ∀ j, V (j + m + 1) = V (j + m) := by
      intro j
      ext x
      rw [hmem, hmem, show j + m + 1 = (m + 1) + j by ring, show j + m = m + j by ring,
        rs_pow_add_apply S (m + 1) j x, rs_pow_add_apply S m j x, ← hmem (m + 1), ← hmem m, hm]
    intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show m + (j + 1) = j + m + 1 by ring, hstep, add_comm j m]
      exact ih (Nat.le_add_right _ _)
  by_contra hne
  have hmono : ∀ n, V n ≤ V (n + 1) := fun n x hx ↦ by
    rw [hmem] at hx ⊢
    rw [pow_succ', mul_apply_eq_comp, hx, map_zero]
  have hstrict : ∀ n, ∃ x ∈ V (n + 1), x ∉ V n := by
    intro n
    by_contra hn
    push Not at hn
    exact hne ⟨n, hstab n (le_antisymm (hmono n) hn)⟩
  have hcomm : ∀ n, T * S ^ n = S ^ n * T := fun n ↦ ((rs_commute T μ).pow_right n).eq
  refine rs_false_of_increasing hT (norm_pos_iff.2 hμ) V
    (fun n ↦ ContinuousLinearMap.isClosed_ker (S ^ n)) hmono hstrict ?_ (fun _ ↦ μ)
    (fun _ ↦ le_rfl) ?_
  · intro n y hy
    rw [hmem] at hy ⊢
    rw [← mul_apply_eq_comp, ← hcomm, mul_apply_eq_comp, hy, map_zero]
  · intro n y hy
    rw [hmem] at hy ⊢
    have : T y - μ • y = S y := by simp [hS]
    rw [this, ← mul_apply_eq_comp, ← pow_succ, hy]

omit [CompleteSpace X] in
/-- If `T` is a compact operator and `μ ≠ 0`, then there exists `m : ℕ` such that for every `n`,
if `m` is bounded above by `n`, then the range of `powSub T μ n` equals the range of `powSub T μ
m`. -/
theorem exists_descent (hT : IsCompactOperator T) (hμ : μ ≠ 0) :
    ∃ m : ℕ, ∀ n, m ≤ n → LinearMap.range (powSub T μ n) = LinearMap.range (powSub T μ m) := by
  set S : X →L[𝕜] X := T - μ • 1 with hS
  set W : ℕ → Submodule 𝕜 X := fun n ↦ LinearMap.range (powSub T μ n) with hW
  have hmem : ∀ n y, y ∈ W n ↔ ∃ x, (S ^ n) x = y := fun n y ↦ rs_mem_range_powSub
  have hstab : ∀ m, W m = W (m + 1) → ∀ n, m ≤ n → W n = W m := by
    intro m hm
    have hstep : ∀ j, W (j + m + 1) = W (j + m) := by
      intro j
      ext y
      rw [hmem, hmem]
      constructor
      · rintro ⟨x, rfl⟩
        have h1 : (S ^ (m + 1)) x ∈ W m := by rw [hm]; exact (hmem _ _).2 ⟨x, rfl⟩
        obtain ⟨x', hx'⟩ := (hmem _ _).1 h1
        refine ⟨x', ?_⟩
        rw [rs_pow_add_apply S j m x', hx', ← rs_pow_add_apply S j (m + 1) x]
        rfl
      · rintro ⟨x, rfl⟩
        have h1 : (S ^ m) x ∈ W (m + 1) := by rw [← hm]; exact (hmem _ _).2 ⟨x, rfl⟩
        obtain ⟨x', hx'⟩ := (hmem _ _).1 h1
        refine ⟨x', ?_⟩
        rw [show j + m + 1 = j + (m + 1) by ring, rs_pow_add_apply S j (m + 1) x', hx',
          ← rs_pow_add_apply S j m x]
    intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show m + (j + 1) = j + m + 1 by ring, hstep, add_comm j m]
      exact ih (Nat.le_add_right _ _)
  by_contra hne
  have hanti : ∀ n, W (n + 1) ≤ W n := fun n y hy ↦ by
    obtain ⟨x, rfl⟩ := (hmem _ _).1 hy
    exact (hmem _ _).2 ⟨S x, by rw [pow_succ, mul_apply_eq_comp]⟩
  have hstrict : ∀ n, ∃ x ∈ W n, x ∉ W (n + 1) := by
    intro n
    by_contra hn
    push Not at hn
    exact hne ⟨n, hstab n (le_antisymm (fun y hy ↦ hn y hy) (hanti n))⟩
  have hcomm : ∀ n, T * S ^ n = S ^ n * T := fun n ↦ ((rs_commute T μ).pow_right n).eq
  refine rs_false_of_decreasing hT (norm_pos_iff.2 hμ) W
    (fun n ↦ isClosed_range_pow hT hμ n) hanti hstrict ?_ (fun _ ↦ μ) (fun _ ↦ le_rfl) ?_
  · intro n y hy
    obtain ⟨x, rfl⟩ := (hmem _ _).1 hy
    refine (hmem _ _).2 ⟨T x, ?_⟩
    rw [← mul_apply_eq_comp, ← hcomm, mul_apply_eq_comp]
  · intro n y hy
    obtain ⟨x, rfl⟩ := (hmem _ _).1 hy
    refine (hmem _ _).2 ⟨x, ?_⟩
    have : T ((S ^ n) x) - μ • (S ^ n) x = S ((S ^ n) x) := by simp [hS]
    rw [this, ← mul_apply_eq_comp, ← pow_succ']

omit [CompleteSpace X] in
/-- **Riesz decomposition** `X = ker (T − μ)ⁿ ⊕ ran (T − μ)ⁿ` for every `n` beyond the common
value of the ascent and descent. (Stated for all large `n`: for `n = 0` the decomposition
`X = 0 ⊕ X` is trivial.) -/
theorem exists_isCompl (hT : IsCompactOperator T) (hμ : μ ≠ 0) :
    ∃ m : ℕ, ∀ n, m ≤ n →
      IsCompl (LinearMap.ker (powSub T μ n)) (LinearMap.range (powSub T μ n)) := by
  set S : X →L[𝕜] X := T - μ • 1 with hS
  obtain ⟨p, hp⟩ := exists_ascent hT hμ
  obtain ⟨q, hq⟩ := exists_descent hT hμ
  refine ⟨max p q, fun m hm ↦ ?_⟩
  have hker : LinearMap.ker (powSub T μ (m + m)) = LinearMap.ker (powSub T μ m) := by
    rw [hp (m + m) (le_trans ((le_max_left _ _).trans hm) (Nat.le_add_right _ _)),
      hp m ((le_max_left _ _).trans hm)]
  have hran : LinearMap.range (powSub T μ (m + m)) = LinearMap.range (powSub T μ m) := by
    rw [hq (m + m) (le_trans ((le_max_right _ _).trans hm) (Nat.le_add_right _ _)),
      hq m ((le_max_right _ _).trans hm)]
  refine IsCompl.of_eq ?_ ?_
  · rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hxk, hxr⟩ := Submodule.mem_inf.1 hx
    obtain ⟨y, rfl⟩ := rs_mem_range_powSub.1 hxr
    have h1 : y ∈ LinearMap.ker (powSub T μ (m + m)) := by
      rw [rs_mem_ker_powSub, rs_pow_add_apply]
      exact rs_mem_ker_powSub.1 hxk
    rw [hker] at h1
    exact rs_mem_ker_powSub.1 h1
  · rw [Submodule.eq_top_iff']
    intro x
    have h1 : (S ^ m) x ∈ LinearMap.range (powSub T μ (m + m)) := by
      rw [hran]; exact rs_mem_range_powSub.2 ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := rs_mem_range_powSub.1 h1
    rw [rs_pow_add_apply] at hy
    refine Submodule.mem_sup.2 ⟨x - (S ^ m) y, ?_, (S ^ m) y, rs_mem_range_powSub.2 ⟨y, rfl⟩,
      sub_add_cancel _ _⟩
    rw [rs_mem_ker_powSub, map_sub, hy, sub_self]

/-- The product `∏_{i < n} (T − μᵢ)` (in the order `(T − μₙ₋₁) ⋯ (T − μ₀)`). -/
private def rsProdSub (T : X →L[𝕜] X) (μs : ℕ → 𝕜) : ℕ → X →L[𝕜] X
  | 0 => 1
  | n + 1 => (T - μs n • 1) * rsProdSub T μs n

omit [CompleteSpace X] in
/-- The operator commutes with the products of its shifts. -/
private theorem rs_commute_prodSub (T : X →L[𝕜] X) (μs : ℕ → 𝕜) (n : ℕ) :
    Commute T (rsProdSub T μs n) := by
  induction n with
  | zero => exact Commute.one_right T
  | succ n ih => exact (rs_commute T (μs n)).mul_right ih

/-- The spectrum of a compact operator has no accumulation point other than `0`. -/
theorem finite_spectrum_inter (hT : IsCompactOperator T) {ε : ℝ} (hε : 0 < ε) :
    {z ∈ spectrum 𝕜 T | ε ≤ ‖z‖}.Finite := by
  by_contra hinf
  set s := {z ∈ spectrum 𝕜 T | ε ≤ ‖z‖}
  let e := Set.Infinite.natEmbedding s hinf
  set μs : ℕ → 𝕜 := fun i ↦ (e i : 𝕜) with hμs
  have hinj : Function.Injective μs := fun i j h ↦ e.injective (Subtype.ext h)
  have hspec : ∀ i, μs i ∈ spectrum 𝕜 T := fun i ↦ (e i).property.1
  have hge : ∀ i, ε ≤ ‖μs i‖ := fun i ↦ (e i).property.2
  have hne : ∀ i, μs i ≠ 0 := fun i h ↦ by
    have := hge i; rw [h, norm_zero] at this; linarith
  have hev : ∀ i, ∃ v : X, T v = μs i • v ∧ v ≠ 0 := by
    intro i
    obtain ⟨v, hv⟩ := ((IsCompactOperator.hasEigenvalue_iff_mem_spectrum hT (hne i)).2
      (hspec i)).exists_hasEigenvector
    exact ⟨v, hv.apply_eq_smul, (Module.End.hasEigenvector_iff.1 hv).2⟩
  choose v hv hv0 using hev
  set P := rsProdSub T μs with hP
  have hcomm : ∀ n, Commute T (P n) := rs_commute_prodSub T μs
  have hcomm' : ∀ n (c : 𝕜) (y' : X),
      (P n) ((T - c • 1 : X →L[𝕜] X) y') = (T - c • 1 : X →L[𝕜] X) ((P n) y') := by
    intro n c y'
    have : Commute (P n) (T - c • 1) :=
      ((hcomm n).symm).sub_right ((Commute.one_right (P n)).smul_right c)
    rw [← mul_apply_eq_comp, this.eq, mul_apply_eq_comp]
  set V : ℕ → Submodule 𝕜 X := fun n ↦ LinearMap.ker ((P n : X →L[𝕜] X) : X →ₗ[𝕜] X) with hV
  have hmem : ∀ n x, x ∈ V n ↔ (P n) x = 0 := fun n x ↦ by simp [hV]
  have hPs : ∀ n x, (P (n + 1)) x = (T - μs n • 1) ((P n) x) := fun n x ↦ rfl
  have hmono : ∀ n, V n ≤ V (n + 1) := fun n x hx ↦ by
    rw [hmem] at hx ⊢; rw [hPs, hx, map_zero]
  have hinv : ∀ n, ∀ y ∈ V n, T y ∈ V n := fun n y hy ↦ by
    rw [hmem] at hy ⊢
    rw [← mul_apply_eq_comp, ← (hcomm n).eq, mul_apply_eq_comp, hy,
      map_zero]
  have hstep : ∀ n, ∀ y ∈ V (n + 1), T y - μs n • y ∈ V n := fun n y hy ↦ by
    rw [hmem] at hy ⊢
    have : T y - μs n • y = (T - μs n • 1) y := by simp
    rw [this, hcomm', ← hPs, hy]
  -- eigenvectors give strictness
  have hPv : ∀ n j, (P j) (v n) = (∏ i ∈ Finset.range j, (μs n - μs i)) • v n := by
    intro n j
    induction j with
    | zero => simp [hP, rsProdSub]
    | succ j ih =>
      rw [hPs, ih, map_smul, Finset.prod_range_succ, mul_smul]
      congr 1
      simp [hv n, sub_smul]
  have hstrict : ∀ n, ∃ x ∈ V (n + 1), x ∉ V n := by
    intro n
    refine ⟨v n, ?_, ?_⟩
    · rw [hmem, hPs, ← hcomm']
      have : (T - μs n • 1) (v n) = 0 := by simp [hv n]
      rw [this, map_zero]
    · rw [hmem, hPv]
      refine smul_ne_zero ?_ (hv0 n)
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      rw [sub_ne_zero]
      intro h
      exact (Nat.ne_of_lt (Finset.mem_range.1 hi)).symm (hinj h)
  exact rs_false_of_increasing hT hε V (fun n ↦ ContinuousLinearMap.isClosed_ker (P n)) hmono
    hstrict hinv μs hge hstep

/-- The spectrum of a compact operator is countable. -/
theorem countable_spectrum (hT : IsCompactOperator T) : (spectrum 𝕜 T).Countable := by
  have hsub : spectrum 𝕜 T ⊆
      {0} ∪ ⋃ n : ℕ, {z ∈ spectrum 𝕜 T | 1 / ((n : ℝ) + 1) ≤ ‖z‖} := by
    intro z hz
    by_cases h0 : z = 0
    · exact Or.inl h0
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 h0)
      exact Or.inr (Set.mem_iUnion.2 ⟨n, hz, hn.le⟩)
  refine Set.Countable.mono hsub ((Set.countable_singleton 0).union
    (Set.countable_iUnion fun n ↦ (finite_spectrum_inter hT (by positivity)).countable))

end RieszSchauder
