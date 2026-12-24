import PDEResLib.KineticTheory.Implosion.Calculus.MomentsBridge
import PDEResLib.KineticTheory.Implosion.Spaces.ProjMacroAux

/-!
# The Leibniz bound for multipliers that are symbols

For a symbol `c` of order `m` at the basic scales (`SymCalc.ImpSym`) and any smooth `g`,

  `|D_{α,β}(c g)| ≤ K m Σ_{|α'|+|β'| ≤ |α|+|β|} |D_{α',β'} g|`   (`abs_Dab_mul_le_of_sym`),

uniformly over siblings and `s ≥ 0`. Proof by the rescaling trick: `D_{α,β}(c g)(X, V)` is a value
of the `n`-th derivative at `0` of `rs c · rs g` (`PhaseSpace.abs_scaled_pdXV_le`), whose norm is
bounded by the Leibniz rule (`norm_iteratedFDeriv_mul_le`) and, conversely, the norm of
`∇ⁿ(rs g)(0)` is bounded by its values on the coordinate directions (`norm_le_sum_ed`), which are
the weighted derivatives `D_{α',β'} g(X, V)` (`iteratedFDeriv_resc_ed`).
-/

open MeasureTheory Real Set Finset
open scoped ContDiff

noncomputable section

namespace KineticTheory.Implosion


/-- Count indices with decidable equality (as in `PhaseEmbedding`). -/
local instance (priority := high) idxBEqL : BEq PhaseEmbedding.Idx := instBEqOfDecidableEq

namespace LeibnizAux

open PhaseEmbedding PhaseCalc

/-- The coordinates of a phase-space point. -/
def crd (p : Vel 3 × Vel 3) : PhaseEmbedding.Idx → ℝ := Sum.elim (fun i => p.1 i) (fun i => p.2 i)

/-- `p` expands as the sum `∑ k, crd p k • ed k`. -/
theorem eq_sum_crd (p : Vel 3 × Vel 3) : p = ∑ k, crd p k • ed k := by
  have h1 : (∑ k, crd p k • ed k) = phi (∑ k, crd p k • Pi.single k (1 : ℝ)) := by
    simp only [ed, map_sum, map_smul]
  have h2 : (∑ k, crd p k • Pi.single k (1 : ℝ)) = crd p := by
    ext k; simp [Pi.single_apply]
  rw [h1, h2]
  refine Prod.ext ?_ ?_ <;> ext j <;> simp [phi_apply, crd]

/-- The absolute value of `crd p k` is bounded above by the norm of `p`. -/
theorem abs_crd_le (p : Vel 3 × Vel 3) (k : PhaseEmbedding.Idx) : |crd p k| ≤ ‖p‖ := by
  rcases k with i | i
  · exact (PiLp.norm_apply_le p.1 i).trans (norm_fst_le p)
  · exact (PiLp.norm_apply_le p.2 i).trans (norm_snd_le p)

/-- The norm of a multilinear form on phase space is bounded by its values on the coordinate
directions. -/
theorem norm_le_sum_ed {n : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => Vel 3 × Vel 3) ℝ) :
    ‖M‖ ≤ ∑ r : Fin n → PhaseEmbedding.Idx, |M (fun j => ed (r j))| := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have hv : v = fun j => ∑ k, crd (v j) k • ed k := funext fun j => eq_sum_crd (v j)
  conv_lhs => rw [hv, M.map_sum]
  simp_rw [M.map_smul_univ]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod, mul_comm]
  gcongr
  exact abs_crd_le _ _

/-- The scaling of the coordinate directions by `Lr a b`. -/
def kap (a b : ℝ) : PhaseEmbedding.Idx → ℝ := Sum.elim (fun _ => a) (fun _ => b)

/-- `Lr a b (ed k)` equals `kap a b k • ed k`. -/
theorem Lr_ed (a b : ℝ) (k : PhaseEmbedding.Idx) : Lr a b (ed k) = kap a b k • ed k := by
  rcases k with i | i
  · rw [ed_inl]; refine Prod.ext ?_ ?_ <;> simp [Lr, PhaseEmbedding.eX, kap]
  · rw [ed_inr]; refine Prod.ext ?_ ?_ <;> simp [Lr, PhaseEmbedding.eV, kap]

/-- `(l.map (kap a b)).prod` equals `a ^ (∑ i, l.count (.inl i)) * b ^ (∑ i, l.count (.inr i))`.
-/
theorem prod_kap (a b : ℝ) (l : List PhaseEmbedding.Idx) :
    (l.map (kap a b)).prod =
      a ^ (∑ i, l.count (.inl i)) * b ^ (∑ i, l.count (.inr i)) := by
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    rcases k with i | i
    · simp only [List.count_cons, beq_iff_eq, Sum.inl.injEq, reduceCtorEq, if_false,
        add_zero, Finset.sum_add_distrib, kap, Sum.elim_inl]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), pow_succ]
      ring
    · simp only [List.count_cons, beq_iff_eq, Sum.inr.injEq, reduceCtorEq, if_false,
        add_zero, Finset.sum_add_distrib, kap, Sum.elim_inr]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), pow_succ]
      ring

/-- **The values of `∇ⁿ(rs g)(0)` on coordinate directions** are weighted coordinate
derivatives: `∇ⁿ(rs g)(0)(e_{r 0}, …) = a^{|α|} b^{|β|} ∂^α_X ∂^β_V g(X, V)` with `α, β` the counts
of `r`. -/
theorem iteratedFDeriv_resc_ed {g : PhaseFn} (hg : Sm g) (X V : Vel 3) (a b : ℝ) {n : ℕ}
    (r : Fin n → PhaseEmbedding.Idx) :
    iteratedFDeriv ℝ n (jt (resc X V a b g)) 0 (fun j => ed (r j)) =
      a ^ (∑ i, (List.ofFn r).count (.inl i)) * b ^ (∑ i, (List.ofFn r).count (.inr i)) *
        pdXV (fun i => (List.ofFn r).count (.inl i)) (fun i => (List.ofFn r).count (.inr i))
          g X V := by
  set l := (List.ofFn r).map ed
  have hR : Sm (resc X V a b g) := hg.resc X V a b
  have hperm : l.Perm (lst (fun i => (List.ofFn r).count (.inl i))
      (fun i => (List.ofFn r).count (.inr i))) := by
    rw [show lst (fun i => (List.ofFn r).count (.inl i)) (fun i => (List.ofFn r).count (.inr i)) =
      dirList (fun i => (List.ofFn r).count (.inl i)) (fun i => (List.ofFn r).count (.inr i))
      from rfl, dirList_eq]; exact (perm_idxList _).map ed
  have e1 : iteratedFDeriv ℝ n (jt (resc X V a b g)) 0 (fun j => ed (r j)) =
      ddL l (resc X V a b g) 0 0 := by
    have h := iteratedFDeriv_ed_eq_pdXV hR r 0 0
    rw [PhaseCalc.pdXV_eq hR, ← ddL_perm hR hperm] at h
    exact h
  have e2 : ddL l (resc X V a b g) 0 0 = ddL (l.map (Lr a b)) g X V := by
    rw [ddL_resc hg]; simp [resc]
  have e3 : l.map (Lr a b) = l.map fun u => (if u.2 = 0 then a else b) • u := by
    refine List.map_congr_left fun u hu => ?_
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hu
    rw [Lr_ed]
    rcases k with i | i
    · rw [ed_inl]; simp [PhaseEmbedding.eX, kap]
    · rw [ed_inr, if_neg]
      · simp [kap]
      · intro h
        have := congrArg (fun v : Vel 3 => v i) h
        simp [PhaseEmbedding.eV] at this
  have e4 : (l.map fun u : Vel 3 × Vel 3 => if u.2 = 0 then a else b) =
      (List.ofFn r).map (kap a b) := by
    simp only [l, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    rcases k with i | i
    · simp [ed_inl, PhaseEmbedding.eX, kap]
    · simp only [Function.comp_apply, ed_inr, PhaseEmbedding.eV, kap, Sum.elim_inr]
      rw [if_neg]
      intro h
      have := congrArg (fun v : Vel 3 => v i) h
      simp at this
  have e5 : ddL l g X V = pdXV (fun i => (List.ofFn r).count (.inl i))
      (fun i => (List.ofFn r).count (.inr i)) g X V := by
    rw [PhaseCalc.pdXV_eq hg, ddL_perm hg hperm]
  rw [e1, e2, e3, PhaseCalc.ddL_map_smul hg, Pi.smul_apply, Pi.smul_apply, e4, prod_kap, e5,
    smul_eq_mul]

end LeibnizAux

namespace Background

variable (B : Background) (Wt : SpatialWeight)

open PhaseEmbedding PhaseCalc LeibnizAux in
/-- **The reverse rescaling bound**: `‖∇ⁿ(rs g)(0)‖ ≤ Σ_{|q| = n} #·|D_q g(X, V)|`, in the form
`≤ 6ⁿ Σ_{q ∈ miPairs n} |D_q g(X, V)|`. -/
theorem norm_iteratedFDeriv_resc_le (B' : Background) (s : ℝ) {g : PhaseFn} (hg : Sm g)
    (X V : Vel 3) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (jt (resc X V (Wt.φ X) (B'.Cs s X) g)) 0‖ ≤
      6 ^ n * ∑ q ∈ miPairs n, |B'.Dab Wt s q.1 q.2 g X V| := by
  set S := ∑ q ∈ miPairs n, |B'.Dab Wt s q.1 q.2 g X V|
  refine (norm_le_sum_ed _).trans ?_
  have hterm : ∀ r : Fin n → PhaseEmbedding.Idx,
      |iteratedFDeriv ℝ n (jt (resc X V (Wt.φ X) (B'.Cs s X) g)) 0 (fun j => ed (r j))| ≤ S := by
    intro r
    rw [iteratedFDeriv_resc_ed hg]
    set α : MI := fun i => (List.ofFn r).count (.inl i)
    set β : MI := fun i => (List.ofFn r).count (.inr i)
    have hab : α.abs + β.abs = n := by
      have h : ∀ l : List PhaseEmbedding.Idx,
          (∑ i, l.count (.inl i)) + (∑ i, l.count (.inr i)) = l.length := by
        intro l
        induction l with
        | nil => simp
        | cons k l ih =>
          rcases k with i | i <;>
          · simp only [List.count_cons, beq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
              if_false, add_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
              if_true, List.length_cons]
            omega
      have := h (List.ofFn r)
      rw [List.length_ofFn] at this
      exact this
    have hq : (α, β) ∈ miPairs n := mem_miPairs.2 (le_of_eq hab)
    have e : Wt.φ X ^ (∑ i, (List.ofFn r).count (.inl i)) *
        B'.Cs s X ^ (∑ i, (List.ofFn r).count (.inr i)) * pdXV α β g X V =
        B'.Dab Wt s α β g X V := rfl
    rw [e]
    let terms : MI × MI → ℝ := fun q => |B'.Dab Wt s q.1 q.2 g X V|
    change terms (α, β) ≤ ∑ q ∈ miPairs n, terms q
    exact Finset.single_le_sum (f := terms) (fun _ _ => abs_nonneg _) hq
  calc ∑ r : Fin n → PhaseEmbedding.Idx, |iteratedFDeriv ℝ n
        (jt (resc X V (Wt.φ X) (B'.Cs s X) g)) 0 (fun j => ed (r j))|
      ≤ ∑ _r : Fin n → PhaseEmbedding.Idx, S := Finset.sum_le_sum fun r _ => hterm r
    _ = 6 ^ n * S := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_sum,
          Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

open PhaseEmbedding PhaseCalc LeibnizAux SymCalc in
/-- **The Leibniz bound for a symbol multiplier**: if `c` is a symbol of order `m` at the basic
scales, then `|D_{α,β}(c g)| ≤ K m Σ_{|q| ≤ |α|+|β|} |D_q g|` for every smooth `g`, uniformly over
siblings and `s ≥ 0`. -/
theorem abs_Dab_mul_le_of_sym {m c : SymCalc.Idx → PhaseFn} (hc : ImpSym B Wt m c) (α β : MI) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g : PhaseFn, Sm g → ∀ X V,
      |B'.Dab Wt s α β (fun Y W => c (B', s) Y W * g Y W) X V| ≤
        K * m (B', s) X V * ∑ q ∈ miPairs (α.abs + β.abs), |B'.Dab Wt s q.1 q.2 g X V| := by
  set n := α.abs + β.abs
  obtain ⟨K₁, hK₁, hb⟩ := hc.bd n
  refine ⟨2 ^ n * 6 ^ n * K₁, by positivity, fun B' hB' s hs g hg X V => ?_⟩
  set S := ∑ q ∈ miPairs n, |B'.Dab Wt s q.1 q.2 g X V|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcS : Sm (c (B', s)) := hc.smooth (B', s) ⟨hB', hs⟩
  have hBD := hb (B', s) ⟨hB', hs⟩ X V
  have hm0 : 0 ≤ K₁ * m (B', s) X V := hBD.nonneg
  have hcg : Sm (fun Y W => c (B', s) Y W * g Y W) := hcS.mul hg
  have h1 := abs_scaled_pdXV_le hcg α β X V (Wt.φ X) (B'.Cs s X)
  refine h1.trans ?_
  have e2 : jt (resc X V (Wt.φ X) (B'.Cs s X) (fun Y W => c (B', s) Y W * g Y W)) =
      fun q => jt (resc X V (Wt.φ X) (B'.Cs s X) (c (B', s))) q *
        jt (resc X V (Wt.φ X) (B'.Cs s X) g) q := rfl
  rw [e2]
  refine (norm_iteratedFDeriv_mul_le (N := ∞) (hcS.resc X V _ _) (hg.resc X V _ _) 0
    (by exact_mod_cast le_top)).trans ?_
  have hterm : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (jt (resc X V (Wt.φ X) (B'.Cs s X) (c (B', s)))) 0‖ *
      ‖iteratedFDeriv ℝ (n - i) (jt (resc X V (Wt.φ X) (B'.Cs s X) g)) 0‖ ≤
      (n.choose i : ℝ) * (K₁ * m (B', s) X V) * (6 ^ n * S) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    gcongr
    · exact hBD.2 i hi'
    · refine (norm_iteratedFDeriv_resc_le Wt B' s hg X V (n - i)).trans ?_
      have h6 : (6 : ℝ) ^ (n - i) ≤ 6 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      have hS' : ∑ q ∈ miPairs (n - i), |B'.Dab Wt s q.1 q.2 g X V| ≤ S :=
        Finset.sum_le_sum_of_subset_of_nonneg (FMAux.miPairs_mono (by omega))
          fun _ _ _ => abs_nonneg _
      exact mul_le_mul h6 hS' (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast; ring

end Background

end KineticTheory.Implosion
