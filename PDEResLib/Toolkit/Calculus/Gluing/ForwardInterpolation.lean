import PDEResLib.Toolkit.Calculus.Differentiation.IteratedFDerivSymmetry
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Forward interpolation of derivatives

An elementary interpolation inequality using only values **ahead** of the point (so that it
applies on a half-space `s ≥ 0` without any extension):

* `norm_deriv_le_forward`: `‖f′(s)‖ ≤ 2A/h + Bh` if `‖f‖ ≤ A`, `‖f″‖ ≤ B` on `[s, s + h]`;
* `norm_deriv_le_sqrt_forward`: `‖f′(s)‖ ≤ 3√(cM)` if `‖f‖ ≤ c ≤ M`, `‖f″‖ ≤ M` on `[s, s + 1]`.

Iterated over derivatives `Dᵏ g(p)(v₁, …, vₖ)` in forward directions of `ℝ × E` (`(vᵢ).1 ≥ 0`, so
that `p + t vᵢ` stays in the half-space; boxes `InBox T R`: `0 ≤ s ≤ T`, `‖X‖ ≤ R`):

* `decay_iteratedFDeriv_apply_of_forward`: if `‖gₙ‖ ≤ c ρ₀ⁿ` on every box and every forward
  iterated directional derivative `Dᵏ gₙ(v)` is bounded on every box uniformly in `n`, then
  `‖Dᵏ gₙ(v)‖ ≤ c_v ρ_vⁿ` with `ρ_v < 1` (`ρ_{(d, v)} = √ρ_v`);
* `norm_le_sum_basis_jg`, `norm_iteratedFDeriv_le_sum_basis`: `‖M‖ ≤ Kᵏ Σ_w ‖M(b_{w₁}, …)‖` for a
  basis `b` of a finite-dimensional space (`K = Σᵢ ‖b.coord i‖`), so `‖Dᵏ g‖` is controlled by
  the iterated directional derivatives along basis words;
* `decay_iteratedFDeriv_of_forward`: the decay of all `‖Dᵏ gₙ‖` on boxes, for a basis of forward
  vectors (e.g. `(1, 0)`, `(0, eᵢ)`).

The uniform bounds are checked with `ContinuousMultilinearMap.le_opNorm`
(`‖Dᵏ g(v)‖ ≤ ‖Dᵏ g‖ Π ‖vᵢ‖`).

Used for the fixed point of BCGJVY Theorem 9.2 (`KineticTheory/Implosion/Bootstrap`): the
contraction controls only a low norm of the increments `Ŵⁿ⁺¹ − Ŵⁿ`, the solvability bounds all
derivatives uniformly; interpolation gives geometric decay of every derivative on `s ≥ 0`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Toolkit.Calculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### One dimension -/

/-- **Forward interpolation**: `‖f′(s)‖ ≤ 2A/h + Bh` if `‖f‖ ≤ A` and `‖f″‖ ≤ B` on
`[s, s + h]`. -/
theorem norm_deriv_le_forward {f : ℝ → V} (hf : ContDiff ℝ ∞ f) {s h A B : ℝ} (hh : 0 < h)
    (hA : ∀ t ∈ Icc s (s + h), ‖f t‖ ≤ A) (hB : ∀ t ∈ Icc s (s + h), ‖deriv (deriv f) t‖ ≤ B) :
    ‖deriv f s‖ ≤ 2 * A / h + B * h := by
  have hs : s ∈ Icc s (s + h) := ⟨le_rfl, by linarith⟩
  have hsh : s + h ∈ Icc s (s + h) := ⟨by linarith, le_rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB s hs)
  have hd1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hd2 : Differentiable ℝ (deriv f) :=
    (hf.iterate_deriv 1).differentiable (by simp)
  -- `‖f′(t) − f′(s)‖ ≤ B (t − s)`
  have h1 : ∀ t ∈ Icc s (s + h), ‖deriv f t - deriv f s‖ ≤ B * (t - s) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t _ ↦ (hd2 t).hasDerivAt.hasDerivWithinAt)
      (fun t ht ↦ hB t (Ico_subset_Icc_self ht))
  -- `g(t) = f(t) − (t − s) f′(s)`, `‖g′‖ ≤ Bh`
  set g : ℝ → V := fun t ↦ f t - (t - s) • deriv f s with hg
  have hgd : ∀ t, HasDerivAt g (deriv f t - deriv f s) t := by
    intro t
    have := (hd1 t).hasDerivAt.sub (((hasDerivAt_id t).sub_const s).smul_const (deriv f s))
    simp only [one_smul, id_eq] at this
    exact this
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment' (C := B * h)
    (fun t _ ↦ (hgd t).hasDerivWithinAt)
    (fun t ht ↦ (h1 t (Ico_subset_Icc_self ht)).trans
      (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hB0)) (s + h) hsh
  have e : g (s + h) - g s = f (s + h) - f s - h • deriv f s := by
    simp only [hg, sub_self, zero_smul, sub_zero, add_sub_cancel_left]
    abel
  rw [e] at h2
  have h3 : h * ‖deriv f s‖ ≤ 2 * A + B * h * h := by
    have : ‖h • deriv f s‖ ≤ ‖f (s + h)‖ + ‖f s‖ + ‖f (s + h) - f s - h • deriv f s‖ := by
      calc ‖h • deriv f s‖ = ‖(f (s + h) - f s) - (f (s + h) - f s - h • deriv f s)‖ := by
            congr 1; abel
        _ ≤ ‖f (s + h) - f s‖ + ‖f (s + h) - f s - h • deriv f s‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [norm_sub_le (f (s + h)) (f s)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh] at this
    have := hA (s + h) hsh
    have := hA s hs
    have : B * h * (s + h - s) = B * h * h := by ring
    linarith
  rw [div_add' _ _ _ hh.ne', le_div_iff₀ hh]
  nlinarith

/-- **Forward interpolation, optimized**: if `‖f‖ ≤ c` and `‖f″‖ ≤ M` on `[s, s + 1]` with
`0 < c ≤ M`, then `‖f′(s)‖ ≤ 3√(cM)`. -/
theorem norm_deriv_le_sqrt_forward {f : ℝ → V} (hf : ContDiff ℝ ∞ f) {s c M : ℝ} (hc : 0 < c)
    (hcM : c ≤ M) (hA : ∀ t ∈ Icc s (s + 1), ‖f t‖ ≤ c)
    (hB : ∀ t ∈ Icc s (s + 1), ‖deriv (deriv f) t‖ ≤ M) : ‖deriv f s‖ ≤ 3 * √(c * M) := by
  have hM : 0 < M := hc.trans_le hcM
  set q := √(c * M) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (mul_pos hc hM)
  have hqq : q * q = c * M := Real.mul_self_sqrt (mul_pos hc hM).le
  have hqM : q ≤ M := by
    rw [hq, Real.sqrt_le_left]
    · nlinarith
    · exact hM.le
  set h := q / M with hh
  have hh0 : 0 < h := div_pos hq0 hM
  have hh1 : h ≤ 1 := (div_le_one hM).2 hqM
  have hsub : Icc s (s + h) ⊆ Icc s (s + 1) := Icc_subset_Icc le_rfl (by linarith)
  have key := norm_deriv_le_forward hf hh0 (fun t ht ↦ hA t (hsub ht)) (fun t ht ↦ hB t (hsub ht))
  have e1 : 2 * c / h = 2 * q := by
    rw [hh, div_div_eq_mul_div, div_eq_iff hq0.ne']
    nlinarith
  have e2 : M * h = q := by rw [hh]; field_simp
  linarith

/-! ### Lines in a normed space -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative along the line `t ↦ p + t d`. -/
theorem hasDerivAt_line {g : G → V} (hg : Differentiable ℝ g) (p d : G) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ g (p + t • d)) (fderiv ℝ g (p + t • d) d) t := by
  have hl : HasDerivAt (fun t : ℝ ↦ p + t • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add p
  exact (hg (p + t • d)).hasFDerivAt.comp_hasDerivAt t hl

/-- If `g` is differentiable, then the derivative of `(fun t : ℝ ↦ g (p + t • d))` is given
pointwise by `fun t ↦ fderiv ℝ g (p + t • d) d`. -/
theorem deriv_line {g : G → V} (hg : Differentiable ℝ g) (p d : G) :
    deriv (fun t : ℝ ↦ g (p + t • d)) = fun t ↦ fderiv ℝ g (p + t • d) d :=
  funext fun t ↦ (hasDerivAt_line hg p d t).deriv

/-- The derivative along the line `t ↦ p + t d` of `Dᵏ g(·)(w)` is `Dᵏ⁺¹ g(p + t d)(d, w)`. -/
private theorem deriv_line_iteratedFDeriv {g : G → V} (hg : ContDiff ℝ ∞ g) (k : ℕ)
    (w : Fin k → G) (p d : G) :
    deriv (fun t : ℝ ↦ iteratedFDeriv ℝ k g (p + t • d) w) =
      fun t ↦ iteratedFDeriv ℝ (k + 1) g (p + t • d) (Fin.cons d w) := by
  rw [deriv_line ((PDEResLib.contDiff_iteratedFDeriv_apply hg k w).differentiable (by simp)) p d]
  funext t
  rw [PDEResLib.iteratedFDeriv_succ_apply_cons
    (hg.differentiable_iteratedFDeriv (mod_cast WithTop.coe_lt_top _) _)]

/-! ### Words of forward directions in `ℝ × E` -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The box `0 ≤ s ≤ T`, `‖X‖ ≤ R` of `ℝ × E`. -/
def InBox (T R : ℝ) (p : ℝ × E) : Prop := 0 ≤ p.1 ∧ p.1 ≤ T ∧ ‖p.2‖ ≤ R

/-- A forward step stays in a larger box. -/
theorem InBox.add_smul {T R : ℝ} {p d : ℝ × E} (hp : InBox T R p) (hd : 0 ≤ d.1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : InBox (T + d.1) (R + ‖d.2‖) (p + t • d) := by
  obtain ⟨h0, h1, h2⟩ := hp
  have hm : t * d.1 ≤ d.1 := mul_le_of_le_one_left hd ht.2
  refine ⟨?_, ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith [ht.1]
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linarith
  · simp only [Prod.snd_add, Prod.smul_snd]
    refine (norm_add_le _ _).trans (add_le_add h2 ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- **Decay of all forward iterated directional derivatives** by interpolation: if `‖gₙ‖ ≤ c ρ₀ⁿ`
on every box, and every forward `Dᵏ gₙ(v)` is bounded on every box uniformly in `n`, then every
forward `Dᵏ gₙ(v)` decays geometrically on every box. -/
theorem decay_iteratedFDeriv_apply_of_forward {g : ℕ → ℝ × E → V}
    (hg : ∀ n, ContDiff ℝ ∞ (g n)) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀1 : ρ₀ < 1)
    (hbase : ∀ T R : ℝ, ∃ c : ℝ, ∀ n p, InBox T R p → ‖g n p‖ ≤ c * ρ₀ ^ n)
    (hunif : ∀ (k : ℕ) (v : Fin k → ℝ × E), (∀ i, 0 ≤ (v i).1) → ∀ T R : ℝ, ∃ M : ℝ, ∀ n p,
      InBox T R p → ‖iteratedFDeriv ℝ k (g n) p v‖ ≤ M) :
    ∀ (k : ℕ) (v : Fin k → ℝ × E), (∀ i, 0 ≤ (v i).1) → ∀ T R : ℝ, ∃ c ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ n p, InBox T R p → ‖iteratedFDeriv ℝ k (g n) p v‖ ≤ c * ρ ^ n := by
  intro k
  induction k with
  | zero =>
    intro v _ T R
    obtain ⟨c, hc⟩ := hbase T R
    exact ⟨c, ρ₀, hρ₀, hρ₀1, fun n p hp ↦ by simpa using hc n p hp⟩
  | succ k ih =>
    intro v hfw T R
    set d := v 0
    set l : Fin k → ℝ × E := Fin.tail v
    have hv : v = Fin.cons d l := (Fin.cons_self_tail v).symm
    have hd : 0 ≤ d.1 := hfw 0
    have hl : ∀ i, 0 ≤ (l i).1 := fun i ↦ hfw i.succ
    have hddl : ∀ i, 0 ≤ ((Fin.cons d (Fin.cons d l) : Fin (k + 2) → ℝ × E) i).1 :=
      fun i ↦ Fin.cases hd (fun i ↦ Fin.cases hd hl i) i
    obtain ⟨c, ρ, hρ, hρ1, hc⟩ := ih l hl (T + d.1) (R + ‖d.2‖)
    obtain ⟨M, hM⟩ := hunif (k + 2) _ hddl (T + d.1) (R + ‖d.2‖)
    set c' := |c| + 1
    set M' := max M c'
    have hc' : 0 < c' := by positivity
    refine ⟨3 * √(c' * M'), √ρ, Real.sqrt_pos.2 hρ, ?_, fun n p hp ↦ ?_⟩
    · rw [Real.sqrt_lt' one_pos, one_pow]; exact hρ1
    set f : ℝ → V := fun t ↦ iteratedFDeriv ℝ k (g n) (p + t • d) l with hf
    have hfc : ContDiff ℝ ∞ f :=
      (PDEResLib.contDiff_iteratedFDeriv_apply (hg n) k l).comp
        (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hD1 : deriv f = fun t ↦ iteratedFDeriv ℝ (k + 1) (g n) (p + t • d) (Fin.cons d l) :=
      deriv_line_iteratedFDeriv (hg n) k l p d
    have hD2 : deriv (deriv f) =
        fun t ↦ iteratedFDeriv ℝ (k + 2) (g n) (p + t • d) (Fin.cons d (Fin.cons d l)) := by
      rw [hD1]
      exact deriv_line_iteratedFDeriv (hg n) (k + 1) _ p d
    have hρn : 0 < ρ ^ n := pow_pos hρ n
    have hcn : 0 < c' * ρ ^ n := mul_pos hc' hρn
    have hcM : c' * ρ ^ n ≤ M' :=
      (mul_le_of_le_one_right hc'.le (pow_le_one₀ hρ.le hρ1.le)).trans (le_max_right _ _)
    have hA : ∀ t ∈ Icc (0 : ℝ) (0 + 1), ‖f t‖ ≤ c' * ρ ^ n := by
      intro t ht
      rw [zero_add] at ht
      refine (hc n _ (hp.add_smul hd ht)).trans ?_
      exact mul_le_mul_of_nonneg_right ((le_abs_self c).trans (by linarith)) hρn.le
    have hB : ∀ t ∈ Icc (0 : ℝ) (0 + 1), ‖deriv (deriv f) t‖ ≤ M' := by
      intro t ht
      rw [zero_add] at ht
      rw [hD2]
      exact (hM n _ (hp.add_smul hd ht)).trans (le_max_left _ _)
    have key := norm_deriv_le_sqrt_forward hfc hcn hcM hA hB
    rw [hD1] at key
    simp only [zero_smul, add_zero, ← hv] at key
    refine key.trans (le_of_eq ?_)
    have hsq : √(ρ ^ n) = √ρ ^ n := by
      rw [show ρ ^ n = (√ρ ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hρ.le],
        Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)]
    rw [show c' * ρ ^ n * M' = c' * M' * ρ ^ n by ring,
      Real.sqrt_mul (mul_nonneg hc'.le (le_max_of_le_right hc'.le)), hsq]
    ring

/-! ### Multilinear maps on a basis -/

/-- The constant `K = Σᵢ ‖b.coord i‖` of a basis of a finite-dimensional space. -/
def basisConst {ι : Type*} [Fintype ι] [FiniteDimensional ℝ G] (b : Module.Basis ι ℝ G) : ℝ :=
  ∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i)‖

/-- `basisConst b` is nonnegative. -/
theorem basisConst_nonneg {ι : Type*} [Fintype ι] [FiniteDimensional ℝ G]
    (b : Module.Basis ι ℝ G) : 0 ≤ basisConst b :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- **A multilinear map is controlled by its values on basis vectors**:
`‖M‖ ≤ Kᵏ Σ_w ‖M(b_{w₁}, …, b_{wₖ})‖`, `K = basisConst b`. -/
theorem norm_le_sum_basis_jg {ι : Type*} [Fintype ι] [FiniteDimensional ℝ G]
    (b : Module.Basis ι ℝ G) {k : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ G) V) :
    ‖M‖ ≤ basisConst b ^ k * ∑ w : Fin k → ι, ‖M fun r ↦ b (w r)‖ := by
  set K := basisConst b
  have hK : ∀ i x, ‖b.coord i x‖ ≤ K * ‖x‖ := fun i x ↦ by
    have h1 := (LinearMap.toContinuousLinearMap (b.coord i)).le_opNorm x
    rw [LinearMap.coe_toContinuousLinearMap'] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact Finset.single_le_sum (f := fun i ↦ ‖LinearMap.toContinuousLinearMap (b.coord i)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
  have hK0 : 0 ≤ K := basisConst_nonneg b
  refine M.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hv : v = fun r ↦ ∑ i, b.coord i (v r) • b i := funext fun r ↦ by
    simp [Module.Basis.coord_apply, Module.Basis.sum_repr]
  calc ‖M v‖ = ‖M fun r ↦ ∑ i, b.coord i (v r) • b i‖ := by rw [← hv]
    _ = ‖∑ w : Fin k → ι, (∏ r, b.coord (w r) (v r)) • M fun r ↦ b (w r)‖ := by
        rw [M.map_sum]; simp_rw [M.map_smul_univ]
    _ ≤ ∑ w : Fin k → ι, (∏ r, (K * ‖v r‖)) * ‖M fun r ↦ b (w r)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
        rw [norm_smul, norm_prod]
        gcongr with r
        exact hK _ _
    _ = K ^ k * ∑ w : Fin k → ι, ‖M fun r ↦ b (w r)‖ * ∏ r, ‖v r‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

/-- `‖Dᵏ g(x)‖ ≤ Kᵏ Σ_w ‖Dᵏ g(x)(b_{w₁}, …, b_{wₖ})‖`. -/
theorem norm_iteratedFDeriv_le_sum_basis {ι : Type*} [Fintype ι] [FiniteDimensional ℝ G]
    (b : Module.Basis ι ℝ G) {g : G → V} (k : ℕ) (x : G) :
    ‖iteratedFDeriv ℝ k g x‖ ≤ basisConst b ^ k *
      ∑ w : Fin k → ι, ‖iteratedFDeriv ℝ k g x fun r ↦ b (w r)‖ :=
  norm_le_sum_basis_jg b _

/-- `ℝ × E` has a basis of forward vectors: `(1, 0)` and `(0, eᵢ)`. -/
theorem exists_forward_basis [FiniteDimensional ℝ E] :
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℝ (ℝ × E)), ∀ i, 0 ≤ (b i).1 := by
  refine ⟨Unit ⊕ Fin (Module.finrank ℝ E), inferInstance,
    (Module.Basis.singleton Unit ℝ).prod (Module.finBasis ℝ E), ?_⟩
  rintro (i | i)
  · simp
  · simp

/-- **Decay of all derivatives on boxes**: under the hypotheses of
`decay_iteratedFDeriv_apply_of_forward`, for a basis of forward vectors, `‖Dᵏ gₙ‖ ≤ c ρⁿ` on every
box, `ρ < 1`. -/
theorem decay_iteratedFDeriv_of_forward {ι : Type*} [Fintype ι] [FiniteDimensional ℝ E]
    (b : Module.Basis ι ℝ (ℝ × E))
    (hb : ∀ i, 0 ≤ (b i).1) {g : ℕ → ℝ × E → V} (hg : ∀ n, ContDiff ℝ ∞ (g n)) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ₀1 : ρ₀ < 1)
    (hbase : ∀ T R : ℝ, ∃ c : ℝ, ∀ n p, InBox T R p → ‖g n p‖ ≤ c * ρ₀ ^ n)
    (hunif : ∀ (k : ℕ) (v : Fin k → ℝ × E), (∀ i, 0 ≤ (v i).1) → ∀ T R : ℝ, ∃ M : ℝ, ∀ n p,
      InBox T R p → ‖iteratedFDeriv ℝ k (g n) p v‖ ≤ M) (k : ℕ) (T R : ℝ) :
    ∃ c ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ n p, InBox T R p → ‖iteratedFDeriv ℝ k (g n) p‖ ≤ c * ρ ^ n := by
  have hw : ∀ w : Fin k → ι, ∃ c ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ n p, InBox T R p →
      ‖iteratedFDeriv ℝ k (g n) p fun r ↦ b (w r)‖ ≤ c * ρ ^ n := fun w ↦
    decay_iteratedFDeriv_apply_of_forward hg hρ₀ hρ₀1 hbase hunif k _ (fun r ↦ hb _) T R
  choose c ρ hρ hρ1 hc using hw
  set K := basisConst b
  have hK0 : 0 ≤ K := basisConst_nonneg b
  set P := ∏ w : Fin k → ι, (1 - ρ w)
  have hP0 : 0 < P := Finset.prod_pos fun w _ ↦ by linarith [hρ1 w]
  have hPw : ∀ w, P ≤ 1 - ρ w := by
    intro w
    classical
    show ∏ w, (1 - ρ w) ≤ 1 - ρ w
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
    refine mul_le_of_le_one_right (by linarith [hρ1 w]) ?_
    exact Finset.prod_le_one₀ (fun v _ ↦ by linarith [hρ1 v]) fun v _ ↦ by linarith [hρ v]
  have hP1 : P ≤ 1 :=
    Finset.prod_le_one₀ (fun v _ ↦ by linarith [hρ1 v]) fun v _ ↦ by linarith [hρ v]
  refine ⟨K ^ k * ∑ w, |c w|, 1 - P / 2, by linarith, by linarith, fun n p hp ↦ ?_⟩
  refine (norm_iteratedFDeriv_le_sum_basis b k p).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ ?_) (pow_nonneg hK0 k)
  refine (hc w n p hp).trans ?_
  have hρw : ρ w ≤ 1 - P / 2 := by linarith [hPw w]
  exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (hρ w).le hρw n)
    (pow_nonneg (hρ w).le n) (abs_nonneg _)

end Toolkit.Calculus
