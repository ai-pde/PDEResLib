import PDEResLib.KineticTheory.Implosion.Calculus.CollisionWeightedGamma
import PDEResLib.KineticTheory.Implosion.Calculus.ScalingTransfer

/-!
# Phase regularity under the local velocity frame (input of `CollisionWeighted.lean`)

Part of the kinetic implosion framework (BCGJVY, arXiv 2602.05981). At a fixed time `s ≥ 0`
(where `C̄_s ≍ 1`, `|Ū| ≲ 1`), phase regularity is preserved by the change to the local frame
`V = Ū(X) + C̄_s(X) w` and back:

* `CollWt.isPhaseRegular_toFrame`: `f ∈ IsPhaseRegular η ⟹
  (X, w) ↦ C̄_s(X)^p f(X, Ū(X) + C̄_s(X) w) ∈ IsPhaseRegular η` (any real `p`);
* `CollWt.isPhaseRegular_ofFrame`: `K ∈ IsPhaseRegular η ⟹ (X, V) ↦ K(X, V̊) ∈ IsPhaseRegular η`.

Method: the weighted derivatives are derivatives at `0` of the rescaled function
`q ↦ H(X + φ₁(X) q₁, V + b q₂)` (`sDs`, `abs_scaled_pdXV_le`); the frame change is a composition
with a map whose rescaled derivatives are bounded (symbol calculus, `bd_vec`), so Faà di Bruno
(`norm_iteratedFDeriv_comp_le`) applies; the `V`-integrals change variables (`lintegral_resc`,
`lintegral_comp_toRef`).
-/

open MeasureTheory Set Finset
open PDEResLib (bracket bracket_le_one_add bracket_pos bracket_pow_nonneg continuous_bracket
  norm_le_bracket one_add_norm_le_two_bracket one_le_bracket)
open scoped ENNReal ContDiff

noncomputable section


namespace KineticTheory.Implosion

open KineticTheory.BDn

namespace CollWt

open PhaseCalc PhaseEmbedding

/-- Count indices with decidable equality (as in `CollisionSmoothPhase`). -/
local instance (priority := high) idxBEq3 : BEq PhaseEmbedding.Idx := instBEqOfDecidableEq

/-! ### Scaled derivative norms -/

/-- `‖Dⁿ_q H(X + a q₁, V + b q₂)|_{q=0}‖`. -/
def sDs (a b : ℝ) (H : PhaseFn) (n : ℕ) (X V : Vel 3) : ℝ :=
  ‖iteratedFDeriv ℝ n (jt (resc X V a b H)) 0‖

/-- The `X`-counts of a list of coordinate directions. -/
def cX (l : List Idx) : MI := fun i ↦ l.count (.inl i)

/-- The `V`-counts of a list of coordinate directions. -/
def cV (l : List Idx) : MI := fun i ↦ l.count (.inr i)

/-- `(l.map fun k ↦ Sum.elim (fun _ ↦ a) (fun _ ↦ b) k).prod` equals `a ^ (cX l).abs * b ^ (cV
l).abs`. -/
theorem prod_map_elim (a b : ℝ) (l : List Idx) :
    (l.map fun k ↦ Sum.elim (fun _ ↦ a) (fun _ ↦ b) k).prod =
      a ^ (cX l).abs * b ^ (cV l).abs := by
  induction l with
  | nil => simp [cX, cV, MI.abs]
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    rcases k with i | i
    · have h1 : (cX (Sum.inl i :: l)).abs = (cX l).abs + 1 := by
        simp only [cX, MI.abs, List.count_cons]
        simp [Finset.sum_add_distrib, Finset.sum_ite_eq]
      have h2 : (cV (Sum.inl i :: l)).abs = (cV l).abs := by
        simp [cV, MI.abs]
      rw [h1, h2]; simp only [Sum.elim_inl]; ring
    · have h1 : (cV (Sum.inr i :: l)).abs = (cV l).abs + 1 := by
        simp only [cV, MI.abs, List.count_cons]
        simp [Finset.sum_add_distrib, Finset.sum_ite_eq]
      have h2 : (cX (Sum.inr i :: l)).abs = (cX l).abs := by
        simp [cX, MI.abs]
      rw [h1, h2]; simp only [Sum.elim_inr]; ring

/-- **Expansion of the scaled derivative norm in coordinates.** -/
theorem sDs_le_sum {H : PhaseFn} (hH : Sm H) (a b : ℝ) (n : ℕ) (X V : Vel 3) :
    sDs a b H n X V ≤ ∑ r : Fin n → Idx, |a| ^ (cX (List.ofFn r)).abs *
      |b| ^ (cV (List.ofFn r)).abs * |pdXV (cX (List.ofFn r)) (cV (List.ofFn r)) H X V| := by
  have hHc : ContDiff ℝ ∞ (jt H) := hH
  refine (norm_le_sum_ed _).trans (le_of_eq (Finset.sum_congr rfl fun r _ ↦ ?_))
  set κ : Idx → ℝ := fun k ↦ Sum.elim (fun _ ↦ a) (fun _ ↦ b) k
  have hL : ∀ k, Lr a b (ed k) = κ k • ed k := by
    intro k
    rcases k with i | i
    · rw [ed_inl]; ext <;> simp [Lr, PhaseEmbedding.eX, κ]
    · rw [ed_inr]; ext <;> simp [Lr, PhaseEmbedding.eV, κ]
  have hHa : ContDiff ℝ ∞ fun q ↦ jt H ((X, V) + q) := hHc.comp (contDiff_const.add contDiff_id)
  have e1 : jt (resc X V a b H) = (fun q ↦ jt H ((X, V) + q)) ∘ Lr a b := jt_resc X V a b H
  rw [e1, (Lr a b).iteratedFDeriv_comp_right hHa 0 (by exact_mod_cast le_top),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left,
    map_zero, add_zero]
  simp only [hL, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  have hp : ∏ j, κ (r j) = ((List.ofFn r).map κ).prod := by
    rw [List.map_ofFn, List.prod_ofFn]; rfl
  rw [hp, prod_map_elim, abs_mul, abs_mul, abs_pow, abs_pow]
  congr 1
  exact congrArg abs (iteratedFDeriv_jointFn_ed_eq_pdXV hH r X V)

/-- The weighted derivative is bounded by the scaled derivative norm. -/
theorem abs_le_sDs {H : PhaseFn} (hH : Sm H) (α β : MI) (a b : ℝ) (X V : Vel 3) :
    |a ^ α.abs * b ^ β.abs * pdXV α β H X V| ≤ sDs a b H (α.abs + β.abs) X V :=
  abs_scaled_pdXV_le hH α β X V a b

/-- **Faà di Bruno** for the composition with a map with bounded derivatives, `f 0 = 0`. -/
theorem norm_comp_le {G : Vel 3 × Vel 3 → ℝ} {f : Vel 3 × Vel 3 → Vel 3 × Vel 3} {n : ℕ}
    {D : ℝ} (hG : ContDiff ℝ ∞ G) (hf : BD n D f) (h0 : f 0 = 0) :
    ‖iteratedFDeriv ℝ n (G ∘ f) 0‖ ≤ n.factorial *
      (∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i G 0‖) * max 1 D ^ n := by
  refine norm_iteratedFDeriv_comp_le hG hf.1 (by exact_mod_cast le_top) 0 (fun i hi ↦ ?_)
    fun i h1 hi ↦ ?_
  · rw [h0]
    exact Finset.single_le_sum (f := fun i ↦ ‖iteratedFDeriv ℝ i G 0‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  · calc ‖iteratedFDeriv ℝ i f 0‖ ≤ D := hf.2 i hi
      _ ≤ max 1 D := le_max_right _ _
      _ ≤ max 1 D ^ i := le_self_pow₀ (le_max_left _ _) (by omega)

/-! ### Background bounds at a fixed time -/

variable (B : Background) (Wt : SpatialWeight)

/-- If `0 ≤ s`, then there exists `c K : ℝ` such that `c` is positive and for every `X`, `c` is
bounded above by `B.Cs s X` and `B.Cs s X` is bounded above by `K`. -/
theorem Cs_two_sided {s : ℝ} (hs : 0 ≤ s) :
    ∃ c K : ℝ, 0 < c ∧ ∀ X, c ≤ B.Cs s X ∧ B.Cs s X ≤ K := by
  obtain ⟨c, C, hc, h⟩ := B.Cs_comparable
  obtain ⟨c', K, hc', hK, hb⟩ := Background.SpAux.Cs_bounds B
  have e : B.withR0 B.R0 B.one_le_R0 = B := by cases B; rfl
  refine ⟨c * B.Rs s ^ (-B.r + 1), K, by have := B.Rs_pos s; positivity, fun X ↦ ⟨?_, ?_⟩⟩
  · have h1 := (h B.R0 B.one_le_R0 s hs X).1
    rw [e] at h1
    have : 0 ≤ bracket X ^ (-B.r + 1) := (Real.rpow_pos_of_pos (bracket_pos X) _).le
    nlinarith
  · exact (hb B ⟨rfl, rfl⟩ s X).2 hs

/-- There exists `K : ℝ` such that `K` is nonnegative and for every `X`, the norm of `B.Ubar X` is
bounded above by `K`. -/
theorem Ubar_bdd : ∃ K : ℝ, 0 ≤ K ∧ ∀ X, ‖B.Ubar X‖ ≤ K := by
  obtain ⟨KU, hKU, hU⟩ := Background.SpAux.Ubar_le B
  obtain ⟨c', K, hc', hK, hb⟩ := Background.SpAux.Cs_bounds B
  refine ⟨KU * K, mul_nonneg hKU hK.le, fun X ↦ ?_⟩
  exact (hU B ⟨rfl, rfl⟩ 0 X).trans (mul_le_mul_of_nonneg_left ((hb B ⟨rfl, rfl⟩ 0 X).2 le_rfl)
    hKU)

/-- `Wt.φ X` is positive. -/
theorem phi_pos (X : Vel 3) : 0 < Wt.φ X := by
  obtain ⟨c, C, C1, hc, -, h⟩ := Background.SpAux.phi_bounds Wt
  exact lt_of_lt_of_le (mul_pos hc (bracket_pos X)) (h X).1

/-- Vector-valued symbols: coordinatewise symbols of order `m > 0` have normalized rescalings
with bounded derivatives (for `B` itself, `s ≥ 0`). -/
theorem bd_vec {m : SymCalc.Idx → PhaseFn} {h : SymCalc.Idx → Vel 3 → Vel 3 → Vel 3}
    (hh : ∀ i, SymCalc.ImpSym B Wt m fun j X V ↦ h j X V i)
    (hm : ∀ j, Background.SpAux.Adm B j → ∀ X V, 0 < m j X V) (n : ℕ) :
    ∃ K, ∀ s, 0 ≤ s → ∀ X V, BD n K fun q : Vel 3 × Vel 3 ↦
      (m (B, s) X V)⁻¹ • h (B, s) (X + Wt.φ X • q.1) (V + B.Cs s X • q.2) := by
  choose K hK using fun i ↦ (hh i).normalized hm n
  have t := fun s (hs : 0 ≤ s) X V i ↦
    (hK i (B, s) ⟨⟨rfl, rfl⟩, hs⟩ X V).smul (BD.const (EuclideanSpace.single i (1 : ℝ)))
  refine ⟨_, fun s hs X V ↦ ((t s hs X V 0).add ((t s hs X V 1).add (t s hs X V 2))).congr
    (funext fun q ↦ ?_)⟩
  conv_rhs => rw [PhaseSpace.vel_eq_sum ((m (B, s) X V)⁻¹ • _)]
  simp only [Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul, SymCalc.scX, SymCalc.scV, add_assoc]

/-- `(X, V) ↦ (q ↦ (q₁, Y(q) − Y(0)))`, the rescaled inverse frame map. -/
def fB (s : ℝ) (X V : Vel 3) (q : Vel 3 × Vel 3) : Vel 3 × Vel 3 :=
  (q.1, (bracket (B.Vring s X V))⁻¹ • B.Vring s (X + Wt.φ X • q.1) (V + B.Cs s X • q.2) -
    (bracket (B.Vring s X V))⁻¹ • B.Vring s (X + Wt.φ X • (0 : Vel 3)) (V + B.Cs s X • (0 : Vel 3)))

/-- There exists `D : ℝ` such that for every `s`, if `s` is nonnegative, then for every `X V`, `fB
B Wt s X V` is smooth with derivatives through order `n` bounded at the origin by `D`. -/
theorem bd_fB (n : ℕ) : ∃ D : ℝ, ∀ s, 0 ≤ s → ∀ X V, BD n D (fB B Wt s X V) := by
  obtain ⟨KY, h⟩ := bd_vec B Wt (SymCalc.sym_Vring B Wt) (fun j _ X V ↦ SymCalc.jv_pos j X V) n
  refine ⟨1 + (KY + 1), fun s hs X V ↦ ?_⟩
  have hY := h s hs X V
  set Y := fun q : Vel 3 × Vel 3 ↦ (bracket (B.Vring s X V))⁻¹ •
    B.Vring s (X + Wt.φ X • q.1) (V + B.Cs s X • q.2)
  have h1 : BD n 1 fun q : Vel 3 × Vel 3 ↦
      ((ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3)).comp
        (ContinuousLinearMap.fst ℝ (Vel 3) (Vel 3))) q :=
    BD.clm _ ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      have := ContinuousLinearMap.norm_inl_le_one ℝ (Vel 3) (Vel 3)
      have := ContinuousLinearMap.norm_fst_le ℝ (Vel 3) (Vel 3)
      nlinarith [norm_nonneg (ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3)),
        norm_nonneg (ContinuousLinearMap.fst ℝ (Vel 3) (Vel 3))]))
  have h2 := BD.clm_comp (hY.add (BD.const (-Y 0))) (ContinuousLinearMap.inr ℝ (Vel 3) (Vel 3))
  have hY0 : ‖-Y 0‖ ≤ 1 := by
    rw [norm_neg]
    simp only [Y, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (bracket_pos _)]
    simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero]
    have := norm_le_bracket (B.Vring s X V)
    rw [inv_mul_le_iff₀ (bracket_pos _), mul_one]; exact this
  have hKY := hY.nonneg
  refine ((h1.add h2).mono ?_).congr ?_
  · have := ContinuousLinearMap.norm_inr_le_one ℝ (Vel 3) (Vel 3)
    have : ‖ContinuousLinearMap.inr ℝ (Vel 3) (Vel 3)‖ * (KY + ‖-Y 0‖) ≤ 1 * (KY + 1) :=
      mul_le_mul this (by linarith) (by positivity) zero_le_one
    linarith
  · funext q
    simp only [fB, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add, Y]
    rfl

/-- `fB B Wt s X V 0` vanishes. -/
theorem fB_zero (s : ℝ) (X V : Vel 3) : fB B Wt s X V 0 = 0 := by
  simp [fB]

/-- The rescaled function of `(X, V) ↦ K(X, V̊)` is a composition with `fB`. -/
theorem resc_ofFrame (K : PhaseFn) (s : ℝ) (X V : Vel 3) :
    jt (resc X V (Wt.φ X) (B.Cs s X) fun Y W ↦ K Y (B.Vring s Y W)) =
      jt (resc X (B.Vring s X V) (Wt.φ X) (bracket (B.Vring s X V)) K) ∘ fB B Wt s X V := by
  funext q
  have hJ := (bracket_pos (B.Vring s X V)).ne'
  simp only [jt, resc, Function.comp_apply, fB, smul_zero, add_zero, smul_sub, smul_smul,
    mul_inv_cancel₀ hJ, one_smul, add_sub_cancel]

/-- `⟨V⟩ ≲ ⟨V̊⟩` at a fixed time. -/
theorem bracket_le_Vring {s : ℝ} (hs : 0 ≤ s) : ∃ C : ℝ, 1 ≤ C ∧ ∀ X V,
    bracket V ≤ C * bracket (B.Vring s X V) := by
  obtain ⟨c, K, hc, hCs⟩ := Cs_two_sided B hs
  obtain ⟨KU, hKU, hU⟩ := Ubar_bdd B
  refine ⟨2 * (1 + KU + K), by nlinarith [(hCs 0).1, (hCs 0).2], fun X V ↦ ?_⟩
  have hC := B.Cs_pos s X
  have hV : V = B.Ubar X + B.Cs s X • B.Vring s X V := by
    simp only [Background.Vring, smul_smul, mul_inv_cancel₀ hC.ne', one_smul]; abel
  have h1 : ‖V‖ ≤ KU + K * ‖B.Vring s X V‖ := by
    calc ‖V‖ = ‖B.Ubar X + B.Cs s X • B.Vring s X V‖ := by rw [← hV]
      _ ≤ ‖B.Ubar X‖ + B.Cs s X * ‖B.Vring s X V‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg hC.le]
      _ ≤ KU + K * ‖B.Vring s X V‖ := by
          gcongr
          · exact hU X
          · exact (hCs X).2
  have h2 := bracket_le_one_add V
  have h3 := norm_le_bracket (B.Vring s X V)
  have h4 := one_le_bracket (B.Vring s X V)
  have hK0 : 0 ≤ K := le_trans hc.le ((hCs 0).1.trans (hCs 0).2)
  nlinarith

/-- `(cX l).abs + (cV l).abs` equals `l.length`. -/
theorem cX_add_cV (l : List Idx) : (cX l).abs + (cV l).abs = l.length := by
  induction l with
  | nil => simp [cX, cV, MI.abs]
  | cons k l ih =>
    rcases k with i | i
    · have h1 : (cX (Sum.inl i :: l)).abs = (cX l).abs + 1 := by
        simp only [cX, MI.abs, List.count_cons]
        simp [Finset.sum_add_distrib, Finset.sum_ite_eq]
      have h2 : (cV (Sum.inl i :: l)).abs = (cV l).abs := by simp [cV, MI.abs]
      rw [h1, h2, List.length_cons]; omega
    · have h1 : (cV (Sum.inr i :: l)).abs = (cV l).abs + 1 := by
        simp only [cV, MI.abs, List.count_cons]
        simp [Finset.sum_add_distrib, Finset.sum_ite_eq]
      have h2 : (cX (Sum.inr i :: l)).abs = (cX l).abs := by simp [cX, MI.abs]
      rw [h1, h2, List.length_cons]; omega

/-- Assume `0 ≤ A`, `∀ j, 0 ≤ x j`, and `|P| ≤ A * ∑ j ∈ S, x j`. Then `P ^ 2` is bounded above by
`A ^ 2 * (S.card * ∑ j ∈ S, x j ^ 2)`. -/
theorem sq_le_of_abs_le_sum {ι : Type*} (S : Finset ι) {P A : ℝ} (x : ι → ℝ) (_hA : 0 ≤ A)
    (hx : ∀ j, 0 ≤ x j) (h : |P| ≤ A * ∑ j ∈ S, x j) :
    P ^ 2 ≤ A ^ 2 * (S.card * ∑ j ∈ S, x j ^ 2) := by
  have h0 : 0 ≤ ∑ j ∈ S, x j := Finset.sum_nonneg fun j _ ↦ hx j
  calc P ^ 2 = |P| ^ 2 := (sq_abs P).symm
    _ ≤ (A * ∑ j ∈ S, x j) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = A ^ 2 * (∑ j ∈ S, x j) ^ 2 := by ring
    _ ≤ A ^ 2 * (S.card * ∑ j ∈ S, x j ^ 2) := by
        gcongr; exact sq_sum_le_card S x

/-- If `0 < x`, then `x ^ (η + 2 * (k : ℝ)) * (x ^ (-(k : ℝ))) ^ 2 * x ^ (2 * j)` equals `x ^ (η +
2 * (j : ℝ))`. -/
theorem rpow_weight_eq {x : ℝ} (hx : 0 < x) (η : ℝ) (k j : ℕ) :
    x ^ (η + 2 * (k : ℝ)) * (x ^ (-(k : ℝ))) ^ 2 * x ^ (2 * j) = x ^ (η + 2 * (j : ℝ)) := by
  rw [← Real.rpow_natCast (x ^ (-(k : ℝ))), ← Real.rpow_mul hx.le, ← Real.rpow_natCast x (2 * j),
    ← Real.rpow_add hx, ← Real.rpow_add hx]
  congr 1; push_cast; ring

/-- `fun V : Vel 3 ↦ ((X, B.Vring s X V) : Vel 3 × Vel 3)` is continuous. -/
theorem continuous_slice_Vring (s : ℝ) (X : Vel 3) :
    Continuous fun V : Vel 3 ↦ ((X, B.Vring s X V) : Vel 3 × Vel 3) :=
  (contDiff_const.prodMk ((Background.SpAux.contDiff_Vring B s).comp
    (contDiff_const.prodMk contDiff_id))).continuous

include Wt in
/-- **Phase regularity is preserved by `K ↦ K(X, V̊)`** at a fixed time `s ≥ 0`. -/
theorem isPhaseRegular_ofFrame {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {K : PhaseFn}
    (hK : IsPhaseRegular η K) : IsPhaseRegular η (fun X V ↦ K X (B.Vring s X V)) := by
  have hKS : Sm K := hK.1
  have hHS : Sm (fun X V ↦ K X (B.Vring s X V)) := by
    change ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 ↦ K p.1 (B.Vring s p.1 p.2))
    exact hKS.comp (contDiff_fst.prodMk (Background.SpAux.contDiff_Vring B s))
  refine ⟨hHS, fun α β m ↦ ?_⟩
  set n := α.abs + β.abs
  obtain ⟨D, hD⟩ := bd_fB B Wt n
  obtain ⟨cφ, Cφ, C1, hcφ, -, hφ⟩ := Background.SpAux.phi_bounds Wt
  obtain ⟨c, Kc, hc, hCs⟩ := Cs_two_sided B hs
  obtain ⟨CV, hCV1, hCV⟩ := bracket_le_Vring B hs
  obtain ⟨S, hS⟩ : ∃ S : Finset ((i : ℕ) × (Fin i → Idx)),
      S = (Finset.range (n + 1)).sigma fun _ ↦ Finset.univ := ⟨_, rfl⟩
  set a : ((i : ℕ) × (Fin i → Idx)) → MI := fun j ↦ cX (List.ofFn j.2)
  set b : ((i : ℕ) × (Fin i → Idx)) → MI := fun j ↦ cV (List.ofFn j.2)
  set A₀ : ℝ := ((cφ ^ α.abs * c ^ β.abs)⁻¹ * (n.factorial * max 1 D ^ n * max 1 Cφ ^ n))
  have hA₀ : 0 ≤ A₀ := by positivity
  set E : ℝ := A₀ ^ 2 * S.card * CV ^ m
  have hE : 0 ≤ E := by positivity
  -- the terms
  obtain ⟨T, hT⟩ : ∃ T : ((i : ℕ) × (Fin i → Idx)) → Vel 3 → Vel 3 → ℝ, T = fun j X W ↦
      E * (bracket X ^ (η + 2 * ((a j).abs : ℝ)) * bracket W ^ (m + 2 * n) *
        pdXV (a j) (b j) K X W ^ 2) := ⟨_, rfl⟩
  have hTc : ∀ j, Continuous fun q : Vel 3 × Vel 3 ↦ T j q.1 q.2 := fun j ↦ by
    rw [hT]
    have h2 : Sm (pdXV (a j) (b j) K) := by rw [pdXV_eq hKS]; exact hKS.ddLs _
    exact continuous_const.mul ((((continuous_bracket.comp continuous_fst).rpow_const
      fun _ ↦ Or.inl (bracket_pos _).ne').mul
      ((continuous_bracket.comp continuous_snd).pow _)).mul (h2.continuous.pow 2))
  have hT0 : ∀ j X W, 0 ≤ T j X W := fun j X W ↦ hT ▸ mul_nonneg hE (mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (bracket_pos X).le _) (bracket_pow_nonneg _ _)) (sq_nonneg _))
  -- the pointwise bound
  have hpt : ∀ (X : Vel 3) (V : Vel 3), bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m *
      pdXV α β (fun X V ↦ K X (B.Vring s X V)) X V ^ 2 ≤ ∑ j ∈ S, T j X (B.Vring s X V) := by
    intro X V
    set W := B.Vring s X V
    have hJX := bracket_pos X
    have hJW := bracket_pos W
    have hφX := hφ X
    have hφ0 : 0 < Wt.φ X := lt_of_lt_of_le (mul_pos hcφ hJX) hφX.1
    have hCs0 := B.Cs_pos s X
    -- the scaled bound
    have h1 := abs_le_sDs hHS α β (Wt.φ X) (B.Cs s X) X V
    have h2 : sDs (Wt.φ X) (B.Cs s X) (fun X V ↦ K X (B.Vring s X V)) n X V ≤
        n.factorial * (∑ i ∈ Finset.range (n + 1),
          sDs (Wt.φ X) (bracket W) K i X W) * max 1 D ^ n := by
      unfold sDs
      rw [resc_ofFrame B Wt K s X V]
      exact norm_comp_le (hKS.resc _ _ _ _) (hD s hs X V) (fB_zero B Wt s X V)
    have h3 : ∀ i ∈ Finset.range (n + 1), sDs (Wt.φ X) (bracket W) K i X W ≤
        ∑ r : Fin i → Idx, max 1 Cφ ^ n * (bracket X ^ (cX (List.ofFn r)).abs * bracket W ^ n *
          |pdXV (cX (List.ofFn r)) (cV (List.ofFn r)) K X W|) := by
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      refine (sDs_le_sum hKS _ _ i X W).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      have hlen := cX_add_cV (List.ofFn r)
      rw [List.length_ofFn] at hlen
      rw [abs_of_pos hφ0, abs_of_pos hJW]
      have hp := abs_nonneg (pdXV (cX (List.ofFn r)) (cV (List.ofFn r)) K X W)
      have e1 : Wt.φ X ^ (cX (List.ofFn r)).abs ≤
          max 1 Cφ ^ n * bracket X ^ (cX (List.ofFn r)).abs := by
        calc Wt.φ X ^ (cX (List.ofFn r)).abs ≤ (max 1 Cφ * bracket X) ^ (cX (List.ofFn r)).abs :=
              pow_le_pow_left₀ hφ0.le (hφX.2.1.trans (mul_le_mul_of_nonneg_right
                (le_max_right _ _) hJX.le)) _
          _ = max 1 Cφ ^ (cX (List.ofFn r)).abs * bracket X ^ (cX (List.ofFn r)).abs :=
              mul_pow _ _ _
          _ ≤ max 1 Cφ ^ n * bracket X ^ (cX (List.ofFn r)).abs := by
              gcongr
              · exact le_max_left _ _
              · omega
      have e2 : bracket W ^ (cV (List.ofFn r)).abs ≤ bracket W ^ n :=
        pow_le_pow_right₀ (one_le_bracket W) (by omega)
      calc Wt.φ X ^ (cX (List.ofFn r)).abs * bracket W ^ (cV (List.ofFn r)).abs *
            |pdXV (cX (List.ofFn r)) (cV (List.ofFn r)) K X W|
          ≤ (max 1 Cφ ^ n * bracket X ^ (cX (List.ofFn r)).abs) * bracket W ^ n *
            |pdXV (cX (List.ofFn r)) (cV (List.ofFn r)) K X W| := by gcongr
        _ = _ := by ring
    -- combine into `|pdXV| ≤ A Σ x`
    have hlow : (cφ ^ α.abs * c ^ β.abs) * bracket X ^ α.abs ≤ Wt.φ X ^ α.abs * B.Cs s X ^ β.abs :=
        by
      rw [mul_right_comm, ← mul_pow]
      gcongr
      · exact hφX.1
      · exact (hCs X).1
    set x : ((i : ℕ) × (Fin i → Idx)) → ℝ := fun j ↦ bracket X ^ (a j).abs * bracket W ^ n *
      |pdXV (a j) (b j) K X W|
    have hx : ∀ j, 0 ≤ x j := fun j ↦ by positivity
    have hmain : |pdXV α β (fun X V ↦ K X (B.Vring s X V)) X V| ≤
        (A₀ * bracket X ^ (-(α.abs : ℝ))) * ∑ j ∈ S, x j := by
      have hpos : 0 < (cφ ^ α.abs * c ^ β.abs) * bracket X ^ α.abs := by positivity
      have hstep : (cφ ^ α.abs * c ^ β.abs) * bracket X ^ α.abs *
          |pdXV α β (fun X V ↦ K X (B.Vring s X V)) X V| ≤
          n.factorial * max 1 D ^ n * max 1 Cφ ^ n * ∑ j ∈ S, x j := by
        calc (cφ ^ α.abs * c ^ β.abs) * bracket X ^ α.abs *
              |pdXV α β (fun X V ↦ K X (B.Vring s X V)) X V|
            ≤ |Wt.φ X ^ α.abs * B.Cs s X ^ β.abs *
                pdXV α β (fun X V ↦ K X (B.Vring s X V)) X V| := by
              rw [abs_mul, abs_of_pos (by positivity : 0 < Wt.φ X ^ α.abs * B.Cs s X ^ β.abs)]
              exact mul_le_mul_of_nonneg_right hlow (abs_nonneg _)
          _ ≤ _ := h1.trans h2
          _ ≤ n.factorial * (∑ i ∈ Finset.range (n + 1), ∑ r : Fin i → Idx,
                max 1 Cφ ^ n * (bracket X ^ (cX (List.ofFn r)).abs * bracket W ^ n *
                  |pdXV (cX (List.ofFn r)) (cV (List.ofFn r)) K X W|)) * max 1 D ^ n := by
              gcongr with i hi; exact h3 i hi
          _ = n.factorial * max 1 D ^ n * max 1 Cφ ^ n * ∑ j ∈ S, x j := by
              rw [hS, Finset.sum_sigma]
              simp only [← Finset.mul_sum, x, a, b]
              ring
      have hinvX : bracket X ^ (-(α.abs : ℝ)) = (bracket X ^ α.abs)⁻¹ := by
        rw [Real.rpow_neg hJX.le, Real.rpow_natCast]
      rw [hinvX]
      refine ((le_div_iff₀' hpos).2 hstep).trans (le_of_eq ?_)
      simp only [A₀]
      field_simp
    have hsq := sq_le_of_abs_le_sum S x (by positivity) hx hmain
    have hV := pow_le_pow_left₀ (bracket_pos V).le (hCV X V) m
    have hjm : bracket V ^ m ≤ CV ^ m * bracket W ^ m := by rw [← mul_pow]; exact hV
    set P := pdXV α β (fun X V ↦ K X (B.Vring s X V)) X V
    have hw0 : 0 ≤ bracket X ^ (η + 2 * (α.abs : ℝ)) := Real.rpow_nonneg hJX.le _
    calc bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m * P ^ 2
        ≤ bracket X ^ (η + 2 * (α.abs : ℝ)) * (CV ^ m * bracket W ^ m) *
            ((A₀ * bracket X ^ (-(α.abs : ℝ))) ^ 2 * (S.card * ∑ j ∈ S, x j ^ 2)) := by
          gcongr
      _ = ∑ j ∈ S, E * (bracket X ^ (η + 2 * (α.abs : ℝ)) * (bracket X ^ (-(α.abs : ℝ))) ^ 2 *
            bracket X ^ (2 * (a j).abs)) * (bracket W ^ (m + 2 * n) * pdXV (a j) (b j) K X W ^ 2) :=
                by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [x, E, mul_pow, sq_abs]
          ring
      _ = ∑ j ∈ S, T j X W := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [rpow_weight_eq hJX η α.abs (a j).abs, hT]; ring
  -- integration
  have hmV : ∀ X j, Measurable fun V ↦ ENNReal.ofReal (T j X (B.Vring s X V)) := by
    intro X j
    have hc : Continuous fun V : Vel 3 ↦ T j X (B.Vring s X V) :=
      (hTc j).comp (continuous_slice_Vring B s X)
    exact hc.measurable.ennreal_ofReal
  have hmeas : ∀ j, Measurable fun q : Vel 3 × Vel 3 ↦ ENNReal.ofReal (T j q.1 q.2) :=
    fun j ↦ (hTc j).measurable.ennreal_ofReal
  calc ∫⁻ X, ∫⁻ V, ENNReal.ofReal (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m *
        pdXV α β (fun X V ↦ K X (B.Vring s X V)) X V ^ 2)
      ≤ ∫⁻ X, ∑ j ∈ S, ENNReal.ofReal (Kc ^ 3) * ∫⁻ W, ENNReal.ofReal (T j X W) := by
        refine lintegral_mono fun X ↦ ?_
        calc ∫⁻ V, ENNReal.ofReal (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m *
              pdXV α β (fun X V ↦ K X (B.Vring s X V)) X V ^ 2)
            ≤ ∫⁻ V, ∑ j ∈ S, ENNReal.ofReal (T j X (B.Vring s X V)) := by
              refine lintegral_mono fun V ↦ ?_
              rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hT0 j X _]
              exact ENNReal.ofReal_le_ofReal (hpt X V)
          _ = ∑ j ∈ S, ∫⁻ V, ENNReal.ofReal (T j X (B.Vring s X V)) := by
              exact lintegral_finsetSum S fun j _ ↦ hmV X j
          _ ≤ ∑ j ∈ S, ENNReal.ofReal (Kc ^ 3) * ∫⁻ W, ENNReal.ofReal (T j X W) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have e : ∫⁻ V, ENNReal.ofReal (T j X (B.Vring s X V)) =
                  ENNReal.ofReal (B.Cs s X ^ 3) * ∫⁻ W, ENNReal.ofReal (T j X W) := by
                exact VelScaling.lintegral_comp_toRef (B.Cs_pos s X) (B.Ubar X)
                  (fun W ↦ ENNReal.ofReal (T j X W))
              rw [e]
              exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
                (B.Cs_pos s X).le (hCs X).2 3)) _
    _ = ∑ j ∈ S, ENNReal.ofReal (Kc ^ 3) * ∫⁻ X, ∫⁻ W, ENNReal.ofReal (T j X W) := by
        have hmX : ∀ j, Measurable fun X ↦ ∫⁻ W, ENNReal.ofReal (T j X W) :=
          fun j ↦ (hmeas j).lintegral_prod_right'
        rw [lintegral_finsetSum S (f := fun j X ↦ ENNReal.ofReal (Kc ^ 3) *
          ∫⁻ W, ENNReal.ofReal (T j X W)) fun j _ ↦ measurable_const.mul (hmX j)]
        exact Finset.sum_congr rfl fun j _ ↦ lintegral_const_mul _ (hmX j)
    _ < ⊤ := by
        refine ENNReal.sum_lt_top.2 fun j _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        have h := hK.2 (a j) (b j) (m + 2 * n)
        refine lt_of_le_of_lt (le_of_eq ?_) (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := E)) h)
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun X ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun W ↦ ?_
        rw [← ENNReal.ofReal_mul hE, hT]

/-! ### The forward frame map -/

/-- `q ↦ (q₁, G(q) − G(0) + u(q)(w + q₂) − w)`, the rescaled frame map. -/
def fF (s : ℝ) (X w : Vel 3) (q : Vel 3 × Vel 3) : Vel 3 × Vel 3 :=
  (q.1, ((B.Cs s X)⁻¹ • B.Ubar (X + Wt.φ X • q.1) - (B.Cs s X)⁻¹ • B.Ubar (X + Wt.φ X • 0)) +
    ((B.Cs s X)⁻¹ * B.Cs s (X + Wt.φ X • q.1)) • (w + q.2) - w)

/-- `fF B Wt s X w 0` vanishes. -/
theorem fF_zero (s : ℝ) (X w : Vel 3) : fF B Wt s X w 0 = 0 := by
  have hC := (B.Cs_pos s X).ne'
  simp [fF, inv_mul_cancel₀ hC]

/-- For each order `n`, the `BD` bound for the rescaled force grows at most linearly in $1+\|w\|$,
uniformly in position and nonnegative time. -/
theorem bd_fF (n : ℕ) : ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ s, 0 ≤ s → ∀ X w,
    BD n (D₀ * (1 + ‖w‖)) (fF B Wt s X w) := by
  have ha : ∀ j X V, 0 ≤ SymCalc.scX Wt j X V ∧ SymCalc.scX Wt j X V ≤ Wt.φ X :=
    fun _ X _ ↦ ⟨(SymCalc.phi_pos Wt X).le, le_rfl⟩
  have hm : ∀ j, Background.SpAux.Adm B j → ∀ X (V : Vel 3), 0 < j.1.Cs j.2 X :=
    fun j _ X _ ↦ SymCalc.Cs_pos' j X
  obtain ⟨Ku, h⟩ := (SymCalc.sym_Cs B Wt (b := SymCalc.scV) ha).normalized hm n
  obtain ⟨KG, h'⟩ := bd_vec B Wt (SymCalc.sym_Ubar B Wt ha) hm n
  obtain ⟨KU, hKU, hU⟩ := Background.SpAux.Ubar_le B
  have hKu : 0 ≤ Ku := (h (B, 0) ⟨⟨rfl, rfl⟩, le_rfl⟩ 0 0).nonneg
  have hKG : 0 ≤ KG := (h' 0 le_rfl 0 0).nonneg
  refine ⟨1 + (KG + KU) + 2 ^ n * Ku + 1, by positivity, fun s hs X w ↦ ?_⟩
  have hu := h (B, s) ⟨⟨rfl, rfl⟩, hs⟩ X 0
  have hG := h' s hs X 0
  set G := fun q : Vel 3 × Vel 3 ↦ (B.Cs s X)⁻¹ • B.Ubar (X + Wt.φ X • q.1)
  set u := fun q : Vel 3 × Vel 3 ↦ (B.Cs s X)⁻¹ * B.Cs s (X + Wt.φ X • q.1)
  have hC := B.Cs_pos s X
  have hG0 : ‖-G 0‖ ≤ KU := by
    simp only [G, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hC, Prod.fst_zero,
      smul_zero, add_zero]
    rw [inv_mul_le_iff₀ hC, mul_comm]; exact hU B ⟨rfl, rfl⟩ s X
  have h1 : BD n 1 fun q : Vel 3 × Vel 3 ↦
      ((ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3)).comp
        (ContinuousLinearMap.fst ℝ (Vel 3) (Vel 3))) q :=
    BD.clm _ ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      have := ContinuousLinearMap.norm_inl_le_one ℝ (Vel 3) (Vel 3)
      have := ContinuousLinearMap.norm_fst_le ℝ (Vel 3) (Vel 3)
      nlinarith [norm_nonneg (ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3)),
        norm_nonneg (ContinuousLinearMap.fst ℝ (Vel 3) (Vel 3))]))
  have hwq : BD n (‖w‖ + 1) fun q : Vel 3 × Vel 3 ↦ w + q.2 :=
    (BD.const w).add (BD.clm (ContinuousLinearMap.snd ℝ (Vel 3) (Vel 3))
      (ContinuousLinearMap.norm_snd_le ℝ _ _))
  have h2 := BD.clm_comp ((((hG.add (BD.const (-G 0))).add (hu.smul hwq)).add
    (BD.const (-w)))) (ContinuousLinearMap.inr ℝ (Vel 3) (Vel 3))
  refine ((h1.add h2).mono ?_).congr ?_
  · have hi := ContinuousLinearMap.norm_inr_le_one ℝ (Vel 3) (Vel 3)
    have hw := norm_nonneg w
    rw [norm_neg] at hG0
    simp only [norm_neg]
    have hG00 := norm_nonneg (G 0)
    have : ‖ContinuousLinearMap.inr ℝ (Vel 3) (Vel 3)‖ *
        (KG + ‖G 0‖ + 2 ^ n * Ku * (‖w‖ + 1) + ‖w‖) ≤
        1 * (KG + KU + 2 ^ n * Ku * (‖w‖ + 1) + ‖w‖) :=
      mul_le_mul hi (by linarith) (by positivity) zero_le_one
    nlinarith [mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n) hKu) hw,
      mul_nonneg (add_nonneg hKG hKU) hw]
  · funext q
    simp only [fF, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add, G, sub_eq_add_neg]
    rfl

/-- The rescaled function of `C̄_s^p f(X, Ū + C̄_s w)`. -/
theorem resc_toFrame (p : ℝ) (f : PhaseFn) (s : ℝ) (X w : Vel 3) :
    jt (resc X w (Wt.φ X) 1 fun Y w' ↦ B.Cs s Y ^ p * f Y (B.Ubar Y + B.Cs s Y • w')) =
      fun q ↦ (B.Cs s X ^ p * ((B.Cs s X)⁻¹ * B.Cs s (X + Wt.φ X • q.1)) ^ p) *
        (jt (resc X (B.Ubar X + B.Cs s X • w) (Wt.φ X) (B.Cs s X) f) ∘ fF B Wt s X w) q := by
  funext q
  have hC := B.Cs_pos s X
  have hC' := B.Cs_pos s (X + Wt.φ X • q.1)
  simp only [jt, resc, Function.comp_apply, fF, one_smul, smul_zero, add_zero]
  congr 1
  · rw [Real.mul_rpow (by positivity) hC'.le, ← mul_assoc, ← Real.mul_rpow hC.le (by positivity),
      mul_inv_cancel₀ hC.ne', Real.one_rpow, one_mul]
  · congr 1
    simp only [smul_add, smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul,
      one_smul]
    abel

/-- If `0 ≤ s`, then there exists `C : ℝ` such that `1` is bounded above by `C` and for every `X
w`, the velocity bracket of `w` is bounded above by `C * bracket (B.Ubar X + B.Cs s X • w)`. -/
theorem bracket_le_toFrame {s : ℝ} (hs : 0 ≤ s) : ∃ C : ℝ, 1 ≤ C ∧ ∀ X w,
    bracket w ≤ C * bracket (B.Ubar X + B.Cs s X • w) := by
  obtain ⟨c, K, hc, hCs⟩ := Cs_two_sided B hs
  obtain ⟨KU, hKU, hU⟩ := Ubar_bdd B
  have hci0 : 0 < c⁻¹ := by positivity
  have hcK : 0 ≤ c⁻¹ * KU := by positivity
  refine ⟨1 + c⁻¹ + c⁻¹ * KU, by linarith, fun X w ↦ ?_⟩
  have hC := B.Cs_pos s X
  set V := B.Ubar X + B.Cs s X • w
  have hw : w = (B.Cs s X)⁻¹ • (V - B.Ubar X) := by
    simp only [V, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hC.ne', one_smul]
  have h1 : ‖w‖ ≤ c⁻¹ * (‖V‖ + KU) := by
    rw [hw, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hC.le)]
    have : ‖V - B.Ubar X‖ ≤ ‖V‖ + KU := (norm_sub_le _ _).trans (by linarith [hU X])
    calc (B.Cs s X)⁻¹ * ‖V - B.Ubar X‖ ≤ c⁻¹ * (‖V‖ + KU) := by
          gcongr
          · exact (hCs X).1
    _ = _ := rfl
  have h2 := bracket_le_one_add w
  have h3 := norm_le_bracket V
  have h4 := one_le_bracket V
  have hci : 0 < c⁻¹ := by positivity
  nlinarith [mul_nonneg hci.le hKU]

/-- `fun w : Vel 3 ↦ ((X, B.Ubar X + B.Cs s X • w) : Vel 3 × Vel 3)` is continuous. -/
theorem continuous_slice_toFrame (s : ℝ) (X : Vel 3) :
    Continuous fun w : Vel 3 ↦ ((X, B.Ubar X + B.Cs s X • w) : Vel 3 × Vel 3) :=
  continuous_const.prodMk (continuous_const.add (continuous_id.const_smul (B.Cs s X)))

/-- Assume `0 < c`, `c ≤ x`, and `x ≤ K`. Then `x ^ p` is bounded above by `c ^ p + K ^ p`. -/
theorem rpow_le_of_mem {c K x p : ℝ} (hc : 0 < c) (hx : c ≤ x) (hxK : x ≤ K) :
    x ^ p ≤ c ^ p + K ^ p := by
  have hx0 : 0 < x := hc.trans_le hx
  rcases le_total 0 p with hp | hp
  · have := Real.rpow_le_rpow hx0.le hxK hp
    have := Real.rpow_nonneg hc.le p
    linarith
  · have := Real.rpow_le_rpow_of_nonpos hc hx hp
    have := Real.rpow_nonneg (hc.le.trans (hx.trans hxK)) p
    linarith

/-- The multiplier `q ↦ C̄_s(X + φ₁ q₁)^p / C̄_s(X)^p` has bounded derivatives. -/
theorem bd_mult (n : ℕ) (p : ℝ) : ∃ Kp : ℝ, ∀ s, 0 ≤ s → ∀ X,
    BD n Kp fun q : Vel 3 × Vel 3 ↦ ((B.Cs s X)⁻¹ * B.Cs s (X + Wt.φ X • q.1)) ^ p := by
  obtain ⟨K, h⟩ := (SymCalc.sym_Cs_rpow B Wt (b := SymCalc.scV) (fun _ X _ ↦
    ⟨(SymCalc.phi_pos Wt X).le, le_rfl⟩) p).normalized (fun j _ X _ ↦
      Real.rpow_pos_of_pos (SymCalc.Cs_pos' j X) p) n
  refine ⟨K, fun s hs X ↦ (h (B, s) ⟨⟨rfl, rfl⟩, hs⟩ X 0).congr (funext fun q ↦ ?_)⟩
  have h0 := B.Cs_pos s X
  rw [Real.mul_rpow (inv_nonneg.2 h0.le) (B.Cs_pos s _).le, Real.inv_rpow h0.le]

/-- Bound of the iterated derivatives of the rescaled function composed with `fF` (step in the proof
of `isPhaseRegular_toFrame`). -/
private theorem isPhaseRegular_toFrame_hbig {s : ℝ} (hs : 0 ≤ s) {f : PhaseFn} (hfS : Sm f)
    {n : ℕ} {D₀ : ℝ}
    (hD : ∀ (s : ℝ), 0 ≤ s → ∀ (X w : Vel 3), BD n (D₀ * (1 + ‖w‖)) (fF B Wt s X w)) (X w V : Vel 3)
    :
    ∀ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ (n - i) (jt (resc X V (Wt.φ X) (B.Cs s X) f) ∘ fF
    B Wt s X w) 0‖ ≤ n.factorial * (∑ i ∈ Finset.range (n + 1), sDs (Wt.φ X) (B.Cs s X) f i X V) *
    max 1 (D₀ * (1 + ‖w‖)) ^ n := by
  intro i hi
  have hi' : n - i ≤ n := Nat.sub_le n i
  have hc' := norm_comp_le (n := n - i) (hfS.resc X V (Wt.φ X) (B.Cs s X))
    ⟨(hD s hs X w).1, fun k hk ↦ (hD s hs X w).2 k (hk.trans hi')⟩ (fF_zero B Wt s X w)
  refine hc'.trans ?_
  have hsum : ∑ k ∈ Finset.range (n - i + 1), ‖iteratedFDeriv ℝ k
      (jt (resc X V (Wt.φ X) (B.Cs s X) f)) 0‖ ≤ ∑ k ∈ Finset.range (n + 1),
        sDs (Wt.φ X) (B.Cs s X) f k X V :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 (Nat.succ_le_succ hi')) fun _ _ _ ↦ norm_nonneg _
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range (n - i + 1), ‖iteratedFDeriv ℝ k
      (jt (resc X V (Wt.φ X) (B.Cs s X) f)) 0‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hfac : ((n - i).factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi'
  have hpow : max 1 (D₀ * (1 + ‖w‖)) ^ (n - i) ≤ max 1 (D₀ * (1 + ‖w‖)) ^ n :=
    pow_le_pow_right₀ (le_max_left _ _) hi'
  have hnn : 0 ≤ (n.factorial : ℝ) * ∑ k ∈ Finset.range (n + 1),
      sDs (Wt.φ X) (B.Cs s X) f k X V :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  gcongr

/-- Bound of the scaled derivative sums `sDs` by weighted derivatives of `f` (step in the proof of
`isPhaseRegular_toFrame`). -/
private theorem isPhaseRegular_toFrame_h3 {s : ℝ} {f : PhaseFn} (hfS : Sm f) (n : ℕ)
    {cφ Cφ C1 c Kc : ℝ} (hCs : ∀ (X : Vel 3), c ≤ B.Cs s X ∧ B.Cs s X ≤ Kc) {X : Vel 3}
    (V : Vel 3) (hJX : 0 < bracket X)
    (hφX : cφ * bracket X ≤ Wt.φ X ∧ Wt.φ X ≤ Cφ * bracket X ∧ ‖fderiv ℝ Wt.φ X‖ ≤ C1)
    (hφ0 : 0 < Wt.φ X) (hCs0 : 0 < B.Cs s X) :
    ∀ i ∈ Finset.range (n + 1), sDs (Wt.φ X) (B.Cs s X) f i X V ≤ ∑ r : Fin i → Idx, (max 1 Cφ ^ n *
    max 1 Kc ^ n) * (bracket X ^ (cX (List.ofFn r)).abs * |pdXV (cX (List.ofFn r)) (cV (List.ofFn
    r)) f X V|) := by
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  refine (sDs_le_sum hfS _ _ i X V).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  have hlen := cX_add_cV (List.ofFn r)
  rw [List.length_ofFn] at hlen
  rw [abs_of_pos hφ0, abs_of_pos hCs0]
  have hp := abs_nonneg (pdXV (cX (List.ofFn r)) (cV (List.ofFn r)) f X V)
  have e1 : Wt.φ X ^ (cX (List.ofFn r)).abs ≤
      max 1 Cφ ^ n * bracket X ^ (cX (List.ofFn r)).abs := by
    calc Wt.φ X ^ (cX (List.ofFn r)).abs ≤ (max 1 Cφ * bracket X) ^ (cX (List.ofFn r)).abs :=
          pow_le_pow_left₀ hφ0.le (hφX.2.1.trans (mul_le_mul_of_nonneg_right
            (le_max_right _ _) hJX.le)) _
      _ = max 1 Cφ ^ (cX (List.ofFn r)).abs * bracket X ^ (cX (List.ofFn r)).abs :=
          mul_pow _ _ _
      _ ≤ max 1 Cφ ^ n * bracket X ^ (cX (List.ofFn r)).abs := by
          gcongr
          · exact le_max_left _ _
          · omega
  have e2 : B.Cs s X ^ (cV (List.ofFn r)).abs ≤ max 1 Kc ^ n :=
    calc B.Cs s X ^ (cV (List.ofFn r)).abs ≤ max 1 Kc ^ (cV (List.ofFn r)).abs :=
          pow_le_pow_left₀ hCs0.le ((hCs X).2.trans (le_max_right _ _)) _
      _ ≤ max 1 Kc ^ n := pow_le_pow_right₀ (le_max_left _ _) (by omega)
  calc Wt.φ X ^ (cX (List.ofFn r)).abs * B.Cs s X ^ (cV (List.ofFn r)).abs *
        |pdXV (cX (List.ofFn r)) (cV (List.ofFn r)) f X V|
      ≤ (max 1 Cφ ^ n * bracket X ^ (cX (List.ofFn r)).abs) * max 1 Kc ^ n *
        |pdXV (cX (List.ofFn r)) (cV (List.ofFn r)) f X V| := by gcongr
    _ = _ := by ring

/-- The factor `max 1 (D₀ * (1 + ‖w‖)) ^ n` is at most a constant times `bracket w ^ n` (step in the
proof of `isPhaseRegular_toFrame`). -/
private theorem isPhaseRegular_toFrame_hw2 (n : ℕ) (D₀ : ℝ) (w : Vel 3) :
    max 1 (D₀ * (1 + ‖w‖)) ^ n ≤ (max 1 D₀ * 2) ^ n * bracket w ^ n := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  have h5 := one_add_norm_le_two_bracket w
  have h6 : 1 ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
  rcases le_total 1 (D₀ * (1 + ‖w‖)) with h | h
  · rw [max_eq_right h]
    calc D₀ * (1 + ‖w‖) ≤ max 1 D₀ * (2 * bracket w) :=
          mul_le_mul (le_max_right _ _) h5 (by positivity) (by positivity)
      _ = _ := by ring
  · rw [max_eq_left h]
    have := one_le_bracket w
    nlinarith [le_max_left 1 D₀]

/-- Pointwise bound of the derivatives of `f` in the moving frame by the terms `x j` (step in the
proof of `isPhaseRegular_toFrame`). -/
private theorem isPhaseRegular_toFrame_hmain {s p : ℝ} {f : PhaseFn} {α β : MI} {n : ℕ}
    (hn_def : n = α.abs + β.abs) {D₀ Kp cφ Cφ C1 : ℝ} (hcφ : 0 < cφ) {c Kc : ℝ}
    {S : Finset ((i : ℕ) × (Fin i → Idx))}
    (hS : S = (Finset.range (n + 1)).sigma fun _ ↦ Finset.univ) (hKp0 : 0 ≤ Kp) {A₀ : ℝ}
    (hA₀_def : A₀ = (cφ ^ α.abs)⁻¹ * ((c ^ p + Kc ^ p) * Kp * 2 ^ n * n.factorial * (max 1 D₀ * 2) ^
    n * (max 1 Cφ ^ n * max 1 Kc ^ n))) (hcp : 0 ≤ c ^ p + Kc ^ p) {X w V : Vel 3}
    (hV_def : V = B.Ubar X + B.Cs s X • w) (hJX : 0 < bracket X)
    (hφX : cφ * bracket X ≤ Wt.φ X ∧ Wt.φ X ≤ Cφ * bracket X ∧ ‖fderiv ℝ Wt.φ X‖ ≤ C1)
    (hφ0 : 0 < Wt.φ X)
    (h1 : |Wt.φ X ^ α.abs * pdXV α β (fun X w ↦ B.Cs s X ^ p * f X (B.Ubar X + B.Cs s X • w)) X w| ≤
    sDs (Wt.φ X) 1 (fun X w ↦ B.Cs s X ^ p * f X (B.Ubar X + B.Cs s X • w)) (α.abs + β.abs) X w)
    (h2 : sDs (Wt.φ X) 1 (fun X w ↦ B.Cs s X ^ p * f X (B.Ubar X + B.Cs s X • w)) n X w ≤ B.Cs s X ^
    p * Kp * 2 ^ n * (n.factorial * (∑ i ∈ Finset.range (n + 1), sDs (Wt.φ X) (B.Cs s X) f i X V) *
    max 1 (D₀ * (1 + ‖w‖)) ^ n))
    (h3 : ∀ i ∈ Finset.range (n + 1), sDs (Wt.φ X) (B.Cs s X) f i X V ≤ ∑ r : Fin i → Idx, (max 1 Cφ
    ^ n * max 1 Kc ^ n) * (bracket X ^ (cX (List.ofFn r)).abs * |pdXV (cX (List.ofFn r)) (cV
    (List.ofFn r)) f X V|)) (hw2 : max 1 (D₀ * (1 + ‖w‖)) ^ n ≤ (max 1 D₀ * 2) ^ n * bracket w ^ n)
    (hCp : B.Cs s X ^ p ≤ c ^ p + Kc ^ p) {x : (i : ℕ) × (Fin i → Idx) → ℝ}
    (hxdef : x = fun j ↦ bracket X ^ (cX (List.ofFn j.snd)).abs * bracket w ^ n * |pdXV (cX
    (List.ofFn j.snd)) (cV (List.ofFn j.snd)) f X V|) : |pdXV α β (fun X w ↦ B.Cs s X ^ p * f X
    (B.Ubar X + B.Cs s X • w)) X w| ≤ (A₀ * bracket X ^ (-(α.abs : ℝ))) * ∑ j ∈ S, x j := by
  subst hV_def hA₀_def hn_def
  set n : ℕ := α.abs + β.abs with hn_def
  set A₀ : ℝ := (cφ ^ α.abs)⁻¹ * ((c ^ p + Kc ^ p) * Kp * 2 ^ n * n.factorial * (max 1 D₀ * 2) ^ n *
      (max 1 Cφ ^ n * max 1 Kc ^ n)) with hA₀_def
  set V : Vel 3 := B.Ubar X + B.Cs s X • w with hV_def
  have hpos : 0 < cφ ^ α.abs * bracket X ^ α.abs := by positivity
  have hS3 : (∑ i ∈ Finset.range (n + 1), sDs (Wt.φ X) (B.Cs s X) f i X V) * bracket w ^ n ≤
      (max 1 Cφ ^ n * max 1 Kc ^ n) * ∑ j ∈ S, x j := by
    rw [hS, Finset.sum_sigma, hxdef, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    refine (mul_le_mul_of_nonneg_right (h3 i hi) (bracket_pow_nonneg _ _)).trans (le_of_eq ?_)
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hstep : cφ ^ α.abs * bracket X ^ α.abs *
      |pdXV α β (fun X w ↦ B.Cs s X ^ p * f X (B.Ubar X + B.Cs s X • w)) X w| ≤
      (c ^ p + Kc ^ p) * Kp * 2 ^ n * n.factorial * (max 1 D₀ * 2) ^ n *
        ((max 1 Cφ ^ n * max 1 Kc ^ n) * ∑ j ∈ S, x j) := by
    have hlow : cφ ^ α.abs * bracket X ^ α.abs ≤ Wt.φ X ^ α.abs := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hφX.1 _
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range (n + 1), sDs (Wt.φ X) (B.Cs s X) f i X V :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    calc cφ ^ α.abs * bracket X ^ α.abs *
          |pdXV α β (fun X w ↦ B.Cs s X ^ p * f X (B.Ubar X + B.Cs s X • w)) X w|
        ≤ |Wt.φ X ^ α.abs * pdXV α β
            (fun X w ↦ B.Cs s X ^ p * f X (B.Ubar X + B.Cs s X • w)) X w| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < Wt.φ X ^ α.abs)]
          exact mul_le_mul_of_nonneg_right hlow (abs_nonneg _)
      _ ≤ _ := h1.trans h2
      _ ≤ (c ^ p + Kc ^ p) * Kp * 2 ^ n * (n.factorial * (∑ i ∈ Finset.range (n + 1),
            sDs (Wt.φ X) (B.Cs s X) f i X V) * ((max 1 D₀ * 2) ^ n * bracket w ^ n)) := by
          gcongr
      _ = (c ^ p + Kc ^ p) * Kp * 2 ^ n * n.factorial * (max 1 D₀ * 2) ^ n *
            ((∑ i ∈ Finset.range (n + 1), sDs (Wt.φ X) (B.Cs s X) f i X V) * bracket w ^ n) :=
                by
          ring
      _ ≤ _ := by gcongr
  have hinvX : bracket X ^ (-(α.abs : ℝ)) = (bracket X ^ α.abs)⁻¹ := by
    rw [Real.rpow_neg hJX.le, Real.rpow_natCast]
  rw [hinvX]
  refine ((le_div_iff₀' hpos).2 hstep).trans (le_of_eq ?_)
  simp only [A₀]
  field_simp

include Wt in
/-- **Phase regularity is preserved by `f ↦ C̄_s^p f(X, Ū + C̄_s w)`** at a fixed time `s ≥ 0`. -/
theorem isPhaseRegular_toFrame {s : ℝ} (hs : 0 ≤ s) (p : ℝ) {η : ℝ} {f : PhaseFn}
    (hf : IsPhaseRegular η f) :
    IsPhaseRegular η (fun X w ↦ B.Cs s X ^ p * f X (B.Ubar X + B.Cs s X • w)) := by
  have hfS : Sm f := hf.1
  have hFS : Sm (fun X w ↦ B.Cs s X ^ p * f X (B.Ubar X + B.Cs s X • w)) := by
    change ContDiff ℝ ∞ (fun q : Vel 3 × Vel 3 ↦
      B.Cs s q.1 ^ p * f q.1 (B.Ubar q.1 + B.Cs s q.1 • q.2))
    have hC : ContDiff ℝ ∞ fun q : Vel 3 × Vel 3 ↦ B.Cs s q.1 :=
      (Background.SpAux.contDiff_Cs B s).comp contDiff_fst
    have hU : ContDiff ℝ ∞ fun q : Vel 3 × Vel 3 ↦ B.Ubar q.1 :=
      B.P.contDiff_vel.comp contDiff_fst
    refine (hC.rpow_const_of_ne fun q ↦ (B.Cs_pos s q.1).ne').mul ?_
    exact hfS.comp (contDiff_fst.prodMk (hU.add (hC.smul contDiff_snd)))
  refine ⟨hFS, fun α β m ↦ ?_⟩
  set n := α.abs + β.abs
  obtain ⟨D₀, hD₀, hD⟩ := bd_fF B Wt n
  obtain ⟨Kp, hKp⟩ := bd_mult B Wt n p
  obtain ⟨cφ, Cφ, C1, hcφ, -, hφ⟩ := Background.SpAux.phi_bounds Wt
  obtain ⟨c, Kc, hc, hCs⟩ := Cs_two_sided B hs
  obtain ⟨CW, hCW1, hCW⟩ := bracket_le_toFrame B hs
  obtain ⟨S, hS⟩ : ∃ S : Finset ((i : ℕ) × (Fin i → Idx)),
      S = (Finset.range (n + 1)).sigma fun _ ↦ Finset.univ := ⟨_, rfl⟩
  have hKp0 : 0 ≤ Kp := (hKp s hs 0).nonneg
  set A₀ : ℝ := (cφ ^ α.abs)⁻¹ * ((c ^ p + Kc ^ p) * Kp * 2 ^ n * n.factorial *
    (max 1 D₀ * 2) ^ n * (max 1 Cφ ^ n * max 1 Kc ^ n))
  have hcp : 0 ≤ c ^ p + Kc ^ p := add_nonneg (Real.rpow_nonneg hc.le _)
    (Real.rpow_nonneg (hc.le.trans ((hCs 0).1.trans (hCs 0).2)) _)
  have hA₀ : 0 ≤ A₀ := by positivity
  set E : ℝ := A₀ ^ 2 * S.card * CW ^ (m + 2 * n)
  have hE : 0 ≤ E := by positivity
  obtain ⟨T, hT⟩ : ∃ T : ((i : ℕ) × (Fin i → Idx)) → Vel 3 → Vel 3 → ℝ, T = fun j X V ↦
      E * (bracket X ^ (η + 2 * ((cX (List.ofFn j.2)).abs : ℝ)) * bracket V ^ (m + 2 * n) *
        pdXV (cX (List.ofFn j.2)) (cV (List.ofFn j.2)) f X V ^ 2) := ⟨_, rfl⟩
  have hTc : ∀ j, Continuous fun q : Vel 3 × Vel 3 ↦ T j q.1 q.2 := fun j ↦ by
    rw [hT]
    have h2 : Sm (pdXV (cX (List.ofFn j.2)) (cV (List.ofFn j.2)) f) := by
      rw [pdXV_eq hfS]; exact hfS.ddLs _
    exact continuous_const.mul ((((continuous_bracket.comp continuous_fst).rpow_const
      fun _ ↦ Or.inl (bracket_pos _).ne').mul
      ((continuous_bracket.comp continuous_snd).pow _)).mul (h2.continuous.pow 2))
  have hT0 : ∀ j X V, 0 ≤ T j X V := fun j X V ↦ hT ▸ mul_nonneg hE (mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (bracket_pos X).le _) (bracket_pow_nonneg _ _)) (sq_nonneg _))
  -- the pointwise bound
  have hpt : ∀ (X : Vel 3) (w : Vel 3), bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket w ^ m *
      pdXV α β (fun X w ↦ B.Cs s X ^ p * f X (B.Ubar X + B.Cs s X • w)) X w ^ 2 ≤
        ∑ j ∈ S, T j X (B.Ubar X + B.Cs s X • w) := by
    intro X w
    set V := B.Ubar X + B.Cs s X • w
    have hJX := bracket_pos X
    have hJV := bracket_pos V
    have hφX := hφ X
    have hφ0 : 0 < Wt.φ X := lt_of_lt_of_le (mul_pos hcφ hJX) hφX.1
    have hCs0 := B.Cs_pos s X
    have h1 := abs_le_sDs hFS α β (Wt.φ X) 1 X w
    rw [one_pow, mul_one] at h1
    -- the product rule
    have hmult := hKp s hs X
    have hcomp : ContDiff ℝ ∞ (jt (resc X V (Wt.φ X) (B.Cs s X) f) ∘ fF B Wt s X w) :=
      (hfS.resc _ _ _ _).comp (hD s hs X w).1
    have h2 : sDs (Wt.φ X) 1 (fun X w ↦ B.Cs s X ^ p * f X (B.Ubar X + B.Cs s X • w)) n X w ≤
        B.Cs s X ^ p * Kp * 2 ^ n * (n.factorial * (∑ i ∈ Finset.range (n + 1),
          sDs (Wt.φ X) (B.Cs s X) f i X V) * max 1 (D₀ * (1 + ‖w‖)) ^ n) := by
      unfold sDs
      rw [resc_toFrame B Wt p f s X w]
      have hm : ContDiff ℝ ∞ fun q : Vel 3 × Vel 3 ↦
          B.Cs s X ^ p * ((B.Cs s X)⁻¹ * B.Cs s (X + Wt.φ X • q.1)) ^ p :=
        contDiff_const.mul hmult.1
      refine (norm_iteratedFDeriv_mul_le hm hcomp 0 (by exact_mod_cast le_top)).trans ?_
      have hcomp' := norm_comp_le (n := n) (hfS.resc X V (Wt.φ X) (B.Cs s X)) (hD s hs X w)
        (fF_zero B Wt s X w)
      have hbig : ∀ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ (n - i) (jt (resc X V (Wt.φ X) (B.Cs
          s X) f) ∘ fF B Wt s X w) 0‖ ≤ n.factorial * (∑ i ∈ Finset.range (n + 1), sDs (Wt.φ X)
          (B.Cs s X) f i X V) * max 1 (D₀ * (1 + ‖w‖)) ^ n := isPhaseRegular_toFrame_hbig B Wt hs
          hfS hD X w V
      have hmi : ∀ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i (fun q : Vel 3 × Vel 3 ↦
          B.Cs s X ^ p * ((B.Cs s X)⁻¹ * B.Cs s (X + Wt.φ X • q.1)) ^ p) 0‖ ≤
            B.Cs s X ^ p * Kp := by
        intro i hi
        have h' := (hmult.const_smul (B.Cs s X ^ p)).2 i
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
        rw [abs_of_nonneg (Real.rpow_nonneg hCs0.le _)] at h'
        exact h'
      calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i
            (fun q : Vel 3 × Vel 3 ↦
            B.Cs s X ^ p * ((B.Cs s X)⁻¹ * B.Cs s (X + Wt.φ X • q.1)) ^ p) 0‖ *
            ‖iteratedFDeriv ℝ (n - i)
              (jt (resc X V (Wt.φ X) (B.Cs s X) f) ∘ fF B Wt s X w) 0‖
          ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (B.Cs s X ^ p * Kp) *
            (n.factorial * (∑ i ∈ Finset.range (n + 1),
              sDs (Wt.φ X) (B.Cs s X) f i X V) * max 1 (D₀ * (1 + ‖w‖)) ^ n) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            gcongr
            · exact hmi i hi
            · exact hbig i hi
        _ = _ := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
            simp only [sDs]; push_cast; ring
    have h3 : ∀ i ∈ Finset.range (n + 1), sDs (Wt.φ X) (B.Cs s X) f i X V ≤ ∑ r : Fin i → Idx, (max
        1 Cφ ^ n * max 1 Kc ^ n) * (bracket X ^ (cX (List.ofFn r)).abs * |pdXV (cX (List.ofFn r))
        (cV (List.ofFn r)) f X V|) := isPhaseRegular_toFrame_h3 B Wt hfS n hCs V hJX hφX hφ0
        hCs0
    have hw2 : max 1 (D₀ * (1 + ‖w‖)) ^ n ≤ (max 1 D₀ * 2) ^ n * bracket w ^ n :=
        isPhaseRegular_toFrame_hw2 n D₀ w
    have hCp : B.Cs s X ^ p ≤ c ^ p + Kc ^ p := rpow_le_of_mem hc (hCs X).1 (hCs X).2
    obtain ⟨x, hxdef⟩ : ∃ x : ((i : ℕ) × (Fin i → Idx)) → ℝ, x = fun j ↦
        bracket X ^ (cX (List.ofFn j.2)).abs * bracket w ^ n *
          |pdXV (cX (List.ofFn j.2)) (cV (List.ofFn j.2)) f X V| := ⟨_, rfl⟩
    have hx : ∀ j, 0 ≤ x j := fun j ↦ by
      rw [hxdef]
      exact mul_nonneg (mul_nonneg (bracket_pow_nonneg _ _) (bracket_pow_nonneg _ _)) (abs_nonneg _)
    have hmain : |pdXV α β (fun X w ↦ B.Cs s X ^ p * f X (B.Ubar X + B.Cs s X • w)) X w| ≤ (A₀ *
        bracket X ^ (-(α.abs : ℝ))) * ∑ j ∈ S, x j := isPhaseRegular_toFrame_hmain B Wt rfl hcφ hS
        hKp0 rfl hcp rfl hJX hφX hφ0 h1 h2 h3 hw2 hCp hxdef
    have hsq := sq_le_of_abs_le_sum S x (mul_nonneg hA₀ (Real.rpow_nonneg hJX.le _)) hx hmain
    have hV := pow_le_pow_left₀ (bracket_pos w).le (hCW X w) (m + 2 * n)
    rw [mul_pow] at hV
    set P := pdXV α β (fun X w ↦ B.Cs s X ^ p * f X (B.Ubar X + B.Cs s X • w)) X w
    calc bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket w ^ m * P ^ 2
        ≤ bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket w ^ m *
            ((A₀ * bracket X ^ (-(α.abs : ℝ))) ^ 2 * (S.card * ∑ j ∈ S, x j ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg (Real.rpow_nonneg hJX.le _)
            (bracket_pow_nonneg _ _))
      _ = ∑ j ∈ S, A₀ ^ 2 * S.card * (bracket X ^ (η + 2 * (α.abs : ℝ)) *
            (bracket X ^ (-(α.abs : ℝ))) ^ 2 * bracket X ^ (2 * (cX (List.ofFn j.2)).abs)) *
            (bracket w ^ (m + 2 * n) * pdXV (cX (List.ofFn j.2)) (cV (List.ofFn j.2)) f X V ^ 2) :=
                by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hxdef]
          simp only [mul_pow, sq_abs]
          ring
      _ ≤ ∑ j ∈ S, T j X V := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [rpow_weight_eq hJX η α.abs _, hT]
          simp only [E]
          have := Real.rpow_nonneg hJX.le (η + 2 * ((cX (List.ofFn j.2)).abs : ℝ))
          have hp2 := sq_nonneg (pdXV (cX (List.ofFn j.2)) (cV (List.ofFn j.2)) f X V)
          calc A₀ ^ 2 * S.card * bracket X ^ (η + 2 * ((cX (List.ofFn j.2)).abs : ℝ)) *
                (bracket w ^ (m + 2 * n) * pdXV (cX (List.ofFn j.2)) (cV (List.ofFn j.2)) f X V ^ 2)
              ≤ A₀ ^ 2 * S.card * bracket X ^ (η + 2 * ((cX (List.ofFn j.2)).abs : ℝ)) *
                (CW ^ (m + 2 * n) * bracket V ^ (m + 2 * n) *
                  pdXV (cX (List.ofFn j.2)) (cV (List.ofFn j.2)) f X V ^ 2) := by gcongr
            _ = _ := by ring
  -- integration
  have hmV : ∀ X j, Measurable fun w ↦ ENNReal.ofReal (T j X (B.Ubar X + B.Cs s X • w)) :=
    fun X j ↦ ((hTc j).comp (continuous_slice_toFrame B s X)).measurable.ennreal_ofReal
  have hmeas : ∀ j, Measurable fun q : Vel 3 × Vel 3 ↦ ENNReal.ofReal (T j q.1 q.2) :=
    fun j ↦ (hTc j).measurable.ennreal_ofReal
  calc ∫⁻ X, ∫⁻ w, ENNReal.ofReal (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket w ^ m *
        pdXV α β (fun X w ↦ B.Cs s X ^ p * f X (B.Ubar X + B.Cs s X • w)) X w ^ 2)
      ≤ ∫⁻ X, ∑ j ∈ S, ENNReal.ofReal ((c ^ 3)⁻¹) * ∫⁻ V, ENNReal.ofReal (T j X V) := by
        refine lintegral_mono fun X ↦ ?_
        calc ∫⁻ w, ENNReal.ofReal (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket w ^ m *
              pdXV α β (fun X w ↦ B.Cs s X ^ p * f X (B.Ubar X + B.Cs s X • w)) X w ^ 2)
            ≤ ∫⁻ w, ∑ j ∈ S, ENNReal.ofReal (T j X (B.Ubar X + B.Cs s X • w)) := by
              refine lintegral_mono fun w ↦ ?_
              rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hT0 j X _]
              exact ENNReal.ofReal_le_ofReal (hpt X w)
          _ = ∑ j ∈ S, ∫⁻ w, ENNReal.ofReal (T j X (B.Ubar X + B.Cs s X • w)) :=
              lintegral_finsetSum S fun j _ ↦ hmV X j
          _ ≤ ∑ j ∈ S, ENNReal.ofReal ((c ^ 3)⁻¹) * ∫⁻ V, ENNReal.ofReal (T j X V) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have e : ∫⁻ w, ENNReal.ofReal (T j X (B.Ubar X + B.Cs s X • w)) =
                  ENNReal.ofReal ((B.Cs s X ^ 3)⁻¹) * ∫⁻ V, ENNReal.ofReal (T j X V) :=
                VelScaling.lintegral_resc (B.Cs_pos s X) (B.Ubar X)
                  (fun V ↦ ENNReal.ofReal (T j X V))
              rw [e]
              exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity)
                (pow_le_pow_left₀ hc.le (hCs X).1 3))) _
    _ = ∑ j ∈ S, ENNReal.ofReal ((c ^ 3)⁻¹) * ∫⁻ X, ∫⁻ V, ENNReal.ofReal (T j X V) := by
        have hmX : ∀ j, Measurable fun X ↦ ∫⁻ V, ENNReal.ofReal (T j X V) :=
          fun j ↦ (hmeas j).lintegral_prod_right'
        rw [lintegral_finsetSum S (f := fun j X ↦ ENNReal.ofReal ((c ^ 3)⁻¹) *
          ∫⁻ V, ENNReal.ofReal (T j X V)) fun j _ ↦ measurable_const.mul (hmX j)]
        exact Finset.sum_congr rfl fun j _ ↦ lintegral_const_mul _ (hmX j)
    _ < ⊤ := by
        refine ENNReal.sum_lt_top.2 fun j _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        have h := hf.2 (cX (List.ofFn j.2)) (cV (List.ofFn j.2)) (m + 2 * n)
        refine lt_of_le_of_lt (le_of_eq ?_) (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := E)) h)
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun X ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun W ↦ ?_
        rw [← ENNReal.ofReal_mul hE, hT]

end CollWt

end KineticTheory.Implosion
