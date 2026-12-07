import PDEResearchLib.KineticTheory.Landau.Implosion.CollisionEnergy.L55Terms

/-!
# Lemma 5.5 (proof, part 4) and the statements

`L55.comm_right_core`, linearity in the `f`-slot, `L55.rest_bound`, `L55.comm_left_terms`,
`L55.comm_left_core`; `commutator_nonlinColl_right`, `commutator_nonlinColl_left`: BCGJVY
Lemma 5.5 (at the level of the framework's `D_{α,β}`).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_pos one_le_bracket)

variable {γ : ℝ}

/-- The standard orthonormal coordinate basis of velocity space. -/
local notation "𝔟" => EuclideanSpace.basisFun (Fin 3) ℝ

section L55proof

open KineticTheory.Implosion.PhaseCalc
open KineticTheory.Implosion.PhaseEmbedding (Idx ed phi coords)
open Filter
open scoped ContDiff

-- (part 16)
namespace L55

variable {γ : ℝ}

/-- If `∀ i ∈ L, Sm (F i)`, then `ddL l (L.map F).sum` equals `(L.map fun i => ddL l (F i)).sum`.
-/
theorem ddL_list_sum {ι : Type*} (L : List ι) {F : ι → PhaseFn} (hF : ∀ i ∈ L, Sm (F i))
    (l : List (Vel 3 × Vel 3)) : ddL l (L.map F).sum = (L.map fun i => ddL l (F i)).sum := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction l with
    | nil => rfl
    | cons u l ih =>
      rw [ddL_cons, ih]; funext X V; show fderiv ℝ (fun _ => (0 : ℝ)) (X, V) u = 0; simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have hL : Sm (L.map F).sum := Sm.list_sum fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg; exact hF i (List.mem_cons_of_mem _ hi)
    rw [ddL_add (hF a List.mem_cons_self) hL, ih fun i hi => hF i (List.mem_cons_of_mem _ hi)]

/-- If `∀ i ∈ L, Integrable (F i)`, then `fun V => (L.map fun i => F i V).sum` is integrable and
`∫ V, (L.map fun i => F i V).sum` equals `(L.map fun i => ∫ V, F i V).sum`. -/
theorem integral_list_sum {ι : Type*} (L : List ι) {F : ι → Vel 3 → ℝ}
    (hF : ∀ i ∈ L, Integrable (F i)) :
    Integrable (fun V => (L.map fun i => F i V).sum) ∧
      ∫ V, (L.map fun i => F i V).sum = (L.map fun i => ∫ V, F i V).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨hi, he⟩ := ih fun i hi => hF i (List.mem_cons_of_mem _ hi)
    simp only [List.map_cons, List.sum_cons]
    refine ⟨(hF a List.mem_cons_self).add hi, ?_⟩
    rw [integral_add (hF a List.mem_cons_self) hi, he]

/-- If `∀ i ∈ L, Integrable (F i)`, then the absolute value of `∫ V, (L.map fun i => F i V).sum`
is bounded above by `(L.map fun i => |∫ V, F i V|).sum`. -/
theorem abs_integral_list_sum_le {ι : Type*} (L : List ι) {F : ι → Vel 3 → ℝ}
    (hF : ∀ i ∈ L, Integrable (F i)) :
    |∫ V, (L.map fun i => F i V).sum| ≤ (L.map fun i => |∫ V, F i V|).sum := by
  rw [(integral_list_sum L hF).2]; exact list_abs_sum_le _ _

/-- If `∀ i ∈ L, F i ≤ M`, then `(L.map F).sum` is bounded above by `L.length * M`. -/
theorem list_sum_le_length_mul {ι : Type*} (L : List ι) {F : ι → ℝ} {M : ℝ}
    (h : ∀ i ∈ L, F i ≤ M) : (L.map F).sum ≤ L.length * M := by
  calc (L.map F).sum ≤ (L.map fun _ => M).sum := List.sum_le_sum fun i hi => h i hi
    _ = L.length * M := by rw [List.map_const', List.sum_replicate, nsmul_eq_mul]


variable (Wt : SpatialWeight)

/-- If `H` is jointly smooth, then `B'.Dab Wt s α β H X V` equals `wt B' Wt s
(PhaseEmbedding.idxList α β) X * ddL ((PhaseEmbedding.idxList α β).map ed) H X V`. -/
theorem Dab_eq_wt_ddL {H : PhaseFn} (hH : Sm H) (B' : Background) (s : ℝ) (α β : MI)
    (X V : Vel 3) :
    B'.Dab Wt s α β H X V =
      wt B' Wt s (PhaseEmbedding.idxList α β) X *
        ddL ((PhaseEmbedding.idxList α β).map ed) H X V := by
  have h1 := Dt_eq_Dab B' Wt s hH (PhaseEmbedding.idxList α β) X V
  rw [aX_idxList, aV_idxList] at h1
  exact h1.symm

/-- Assume `0 ≤ γ`, `∀ W, G X W = a * H X W`, `LandauCoercive γ`, and `LandauTrilinear γ`. Then
`B'.nonlinColl (landau γ hγ hc ht) s f G X V` equals `a * B'.nonlinColl (landau γ hγ hc ht) s f H
X V`. -/
theorem nonlinColl_smul_right (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ)
    (B' : Background) (s : ℝ) (f G H : PhaseFn) (a : ℝ) (X : Vel 3)
    (hGH : ∀ W, G X W = a * H X W) (V : Vel 3) :
    B'.nonlinColl (landau γ hγ hc ht) s f G X V =
      a * B'.nonlinColl (landau γ hγ hc ht) s f H X V := by
  unfold Background.nonlinColl
  simp only [landau_Q, hGH]
  have e : (fun W => √(B'.M1 s X W) * (a * H X W)) = fun W => a * (√(B'.M1 s X W) * H X W) :=
    funext fun W => by ring
  rw [e, collision_const_mul_right]; ring

omit Wt in
/-- If `q ∈ splits t`, then `aX q.1 i` is bounded above by `aX t i` and `aX q.2 i` is bounded
above by `aX t i` and `aV q.1 i` is bounded above by `aV t i` and `aV q.2 i` is bounded above by
`aV t i`. -/
theorem length_aX_le {t : List Idx} {q : List Idx × List Idx} (hq : q ∈ splits t) (i : Fin 3) :
    aX q.1 i ≤ aX t i ∧ aX q.2 i ≤ aX t i ∧ aV q.1 i ≤ aV t i ∧ aV q.2 i ≤ aV t i := by
  have h1 := congrFun (aX_add hq) i
  have h2 := congrFun (aV_add hq) i
  simp only [Pi.add_apply] at h1 h2
  omega

omit Wt in
/-- If `r ∈ fL t`, then `aX r i` is bounded above by `aX t i` and `aV r i` is bounded above by `aV
t i` and `r.length` is bounded above by `t.length`. -/
theorem fL_le {t r : List Idx} (hr : r ∈ fL t) (i : Fin 3) :
    aX r i ≤ aX t i ∧ aV r i ≤ aV t i ∧ r.length ≤ t.length := by
  obtain ⟨q, hq, r', hr', rfl⟩ := mem_fL hr
  have a1 := length_aX_le hq i
  have a2 := length_aX_le hr' i
  have l1 := mem_splits_length hq
  have l2 := mem_splits_length hr'
  refine ⟨by omega, by omega, by omega⟩

omit Wt in
/-- The index pairs of the commutator terms lie in the Leibniz set. -/
theorem mem_S_right (α β : MI) {q : List Idx × List Idx}
    (hq : q ∈ splits (PhaseEmbedding.idxList α β)) {p2 : List Idx × List Idx}
    (hp2 : p2 ∈ splits q.2) (hlt : p2.2.length < (PhaseEmbedding.idxList α β).length)
    {r : List Idx} (hr : r ∈ fL p2.1) :
    ((aX r, aV r), (aX p2.2, aV p2.2)) ∈ leibnizPairs α β ∧
      (aX p2.2, aV p2.2) ≠ (α, β) := by
  have hn : (PhaseEmbedding.idxList α β).length = α.abs + β.abs := by
    rw [← abs_aX_add_aV, aX_idxList, aV_idxList]
  have l1 := mem_splits_length hq
  have l2 := mem_splits_length hp2
  have hr3 := (fL_le hr 0).2.2
  simp only [leibnizPairs, Finset.mem_filter, Finset.mem_product, PhaseCalc.mem_miPairs,
    abs_aX_add_aV]
  refine ⟨⟨⟨by omega, by omega⟩, fun i => ?_⟩, fun h => ?_⟩
  · have a1 := length_aX_le hq i
    have a2 := congrFun (aX_add hp2) i
    have a2' := congrFun (aV_add hp2) i
    have a3 := fL_le hr i
    have e1 := congrFun (aX_idxList α β) i
    have e2 := congrFun (aV_idxList α β) i
    simp only [Pi.add_apply] at a2 a2'
    constructor <;> omega
  · have : p2.2.length = α.abs + β.abs := by
      rw [← abs_aX_add_aV, show aX p2.2 = α from congrArg Prod.fst h,
        show aV p2.2 = β from congrArg Prod.snd h]
    omega

omit Wt in
/-- `(L.map F).sum - (L.map G).sum` equals `(L.map fun i => F i - G i).sum`. -/
theorem list_sum_sub {ι : Type*} (L : List ι) (F G : ι → ℝ) :
    (L.map F).sum - (L.map G).sum = (L.map fun i => F i - G i).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

omit Wt in
/-- `(L.map F).sum * a` equals `(L.map fun i => F i * a).sum`. -/
theorem list_sum_mul {ι : Type*} (L : List ι) (F : ι → ℝ) (a : ℝ) :
    (L.map F).sum * a = (L.map fun i => F i * a).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]

/-- `wt B' Wt s t X` is nonnegative. -/
theorem wt_nonneg (B' : Background) (s : ℝ) (t : List Idx) (X : Vel 3) :
    0 ≤ wt B' Wt s t X := by
  unfold wt
  obtain ⟨cφ, Cφ, hcφ, hφ⟩ := Wt.comparable
  have := bracket_pos X
  have : 0 < Wt.φ X := lt_of_lt_of_le (by positivity) (hφ X).1
  have := B'.Cs_pos s X
  positivity

/-- **BCGJVY Lemma 5.5, right version (core)**. -/
theorem comm_right_core (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ)
    (B : Background) (α β : MI) : ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
    ∀ f g : PhaseFn, LocDecay (jt f) → LocDecay (jt g) →
    ∀ (h : Vel 3 → ℝ), IsSchwartzFn h → ∀ X,
      |∫ V, (B'.Dab Wt s α β (B'.nonlinColl (landau γ hγ hc ht) s f g) X V -
          B'.nonlinColl (landau γ hγ hc ht) s f (B'.Dab Wt s α β g) X V) * h V| ≤
        C * ∑ q ∈ (leibnizPairs α β).filter (fun q => q.2 ≠ (α, β)),
          (B'.Cs s X)⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 f X) *
            sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s q.2.1 q.2.2 g X) *
            sigmaLoc γ (B'.Cs s X) (B'.Ubar X) h := by
  set n := α.abs + β.abs
  set t₀ := PhaseEmbedding.idxList α β
  have hn : t₀.length = n := by rw [← abs_aX_add_aV, aX_idxList, aV_idxList]
  obtain ⟨CI, hCI, hCIlen, hCIeq⟩ := comm_right_terms Wt hγ t₀
  choose K hK0 hK using fun d : ℝ × Pc × Sl => term_bound Wt hγ B n d.2.1 d.2.2
  refine ⟨(Dl.map fun d => K d * |d.1|).sum * 4 ^ n * 4 ^ n,
    fun B' hB' s hs f g hf hg h hh X => ?_⟩
  set c := B'.Cs s X
  obtain ⟨RS, hRSdef⟩ : ∃ RS, RS = ∑ q ∈ (leibnizPairs α β).filter (fun q => q.2 ≠ (α, β)),
      c⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 f X) *
      sigmaLoc γ c (B'.Ubar X) (B'.Dab Wt s q.2.1 q.2.2 g X) * sigmaLoc γ c (B'.Ubar X) h :=
    ⟨_, rfl⟩
  rw [← hRSdef]
  have hc0 := B'.Cs_pos s X
  have hRS : 0 ≤ RS := hRSdef ▸ Finset.sum_nonneg fun q _ => by
    have := Real.sqrt_nonneg (l2NormSq (B'.Dab Wt s q.1.1 q.1.2 f X)).toReal
    have := Real.sqrt_nonneg (sigmaLocSq γ c (B'.Ubar X) (B'.Dab Wt s q.2.1 q.2.2 g X)).toReal
    have := Real.sqrt_nonneg (sigmaLocSq γ c (B'.Ubar X) h).toReal
    unfold l2Norm sigmaLoc; positivity
  -- the pointwise identity
  have hl₀ : LocDecay (jt (ddL (t₀.map ed) g)) := locDecay_ddL hg _
  have hNph : ∀ Y W, B'.nonlinColl (landau γ hγ hc ht) s f g Y W =
      (Dl.map fun d => Tm B' s γ d f g).sum Y W := fun Y W => by
    rw [nonlinColl_eq_Tm B' s hγ hc ht hf hg, list_sum_apply]
  have hSm : Sm (Dl.map fun d => Tm B' s γ d f g).sum := Sm.list_sum fun F hF => by
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hF; exact sm_Tm hγ B' s d hf hg.1
  have hId : ∀ V, B'.Dab Wt s α β (B'.nonlinColl (landau γ hγ hc ht) s f g) X V -
      B'.nonlinColl (landau γ hγ hc ht) s f (B'.Dab Wt s α β g) X V =
      (Dl.map fun d => (CI.map fun p => CT Wt γ B' s d f g p X V).sum).sum := by
    intro V
    have e1 : B'.Dab Wt s α β (B'.nonlinColl (landau γ hγ hc ht) s f g) X V =
        B'.Dab Wt s α β (Dl.map fun d => Tm B' s γ d f g).sum X V := by
      rw [show B'.nonlinColl (landau γ hγ hc ht) s f g = (Dl.map fun d => Tm B' s γ d f g).sum
        from funext fun Y => funext fun W => hNph Y W]
    have e2 : B'.nonlinColl (landau γ hγ hc ht) s f (B'.Dab Wt s α β g) X V =
        wt B' Wt s t₀ X * B'.nonlinColl (landau γ hγ hc ht) s f (ddL (t₀.map ed) g) X V :=
      nonlinColl_smul_right hγ hc ht B' s f _ _ _ X (fun W => Dab_eq_wt_ddL Wt hg.1 B' s α β X W) V
    rw [e1, e2, Dab_eq_wt_ddL Wt hSm, ddL_list_sum Dl (fun d _ => sm_Tm hγ B' s d hf hg.1),
      list_sum_apply, nonlinColl_eq_Tm B' s hγ hc ht hf hl₀, list_mul_sum, list_mul_sum,
      list_sum_sub]
    refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
    exact hCIeq B' s d f g hf hg.1 X V
  -- integrability and the bound of each term
  have hlen : ∀ p ∈ CI, p.1.length ≤ n ∧ p.2.1.length ≤ n ∧ p.2.2.length ≤ n := by
    intro p hp
    obtain ⟨q, hq, h1, h2, -⟩ := hCI p hp
    have l1 := mem_splits_length hq
    have l2 := mem_splits_length h2
    rw [h1]; omega
  have hterm : ∀ d, ∀ p ∈ CI, Integrable (fun V => CT Wt γ B' s d f g p X V * h V) ∧
      |∫ V, CT Wt γ B' s d f g p X V * h V| ≤ K d * |d.1| * 4 ^ n * RS := by
    intro d p hp
    obtain ⟨l1, l2, l3⟩ := hlen p hp
    obtain ⟨hi, hb⟩ := hK d B' hB' s hs X f g hf hg d.1 p.1 p.2 l1 l2 l3 h hh
    refine ⟨hi, hb.trans ?_⟩
    obtain ⟨q, hq, -, hp2, hlt⟩ := hCI p hp
    -- each product is bounded by the full sum
    have hone : ∀ r ∈ fL p.2.1, c⁻¹ ^ 3 * l2Norm (fun V => Dt B' Wt s r f X V) *
        sigmaLoc γ c (B'.Ubar X) (fun V => Dt B' Wt s p.2.2 g X V) *
        sigmaLoc γ c (B'.Ubar X) h ≤ RS := by
      intro r hr
      obtain ⟨hm1, hm2⟩ := mem_S_right α β hq hp2 hlt hr
      have e1 : (fun V => Dt B' Wt s r f X V) = B'.Dab Wt s (aX r) (aV r) f X :=
        funext fun V => Dt_eq_Dab B' Wt s hf.1 r X V
      have e2 : (fun V => Dt B' Wt s p.2.2 g X V) = B'.Dab Wt s (aX p.2.2) (aV p.2.2) g X :=
        funext fun V => Dt_eq_Dab B' Wt s hg.1 p.2.2 X V
      rw [e1, e2, hRSdef]
      have hF0 : ∀ q ∈ (leibnizPairs α β).filter (fun q => q.2 ≠ (α, β)), 0 ≤ c⁻¹ ^ 3 *
          l2Norm (B'.Dab Wt s q.1.1 q.1.2 f X) *
          sigmaLoc γ c (B'.Ubar X) (B'.Dab Wt s q.2.1 q.2.2 g X) *
          sigmaLoc γ c (B'.Ubar X) h := fun q _ => by
        have := Real.sqrt_nonneg (l2NormSq (B'.Dab Wt s q.1.1 q.1.2 f X)).toReal
        have := Real.sqrt_nonneg (sigmaLocSq γ c (B'.Ubar X) (B'.Dab Wt s q.2.1 q.2.2 g X)).toReal
        have := Real.sqrt_nonneg (sigmaLocSq γ c (B'.Ubar X) h).toReal
        unfold l2Norm sigmaLoc; positivity
      have key := Finset.single_le_sum hF0 (Finset.mem_filter.2 ⟨hm1, hm2⟩)
      exact key
    have hsum : c⁻¹ ^ 3 * ((fL p.2.1).map fun r => l2Norm fun V => Dt B' Wt s r f X V).sum *
        sigmaLoc γ c (B'.Ubar X) (fun V => Dt B' Wt s p.2.2 g X V) *
        sigmaLoc γ c (B'.Ubar X) h ≤ 4 ^ n * RS := by
      rw [mul_comm (c⁻¹ ^ 3), mul_assoc, mul_assoc, list_sum_mul]
      calc ((fL p.2.1).map fun r => (l2Norm fun V => Dt B' Wt s r f X V) * (c⁻¹ ^ 3 *
            (sigmaLoc γ c (B'.Ubar X) (fun V => Dt B' Wt s p.2.2 g X V) *
              sigmaLoc γ c (B'.Ubar X) h))).sum
          ≤ (fL p.2.1).length * RS := list_sum_le_length_mul _ fun r hr => by
            have := hone r hr; linarith [this]
        _ ≤ 4 ^ n * RS := by
            gcongr
            have := length_fL_le p.2.1
            have h4 : 4 ^ p.2.1.length ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) l2
            exact_mod_cast this.trans h4
    calc K d * |d.1| * c⁻¹ ^ 3 *
          ((fL p.2.1).map fun r => l2Norm fun V => Dt B' Wt s r f X V).sum *
          sigmaLoc γ c (B'.Ubar X) (fun V => Dt B' Wt s p.2.2 g X V) *
          sigmaLoc γ c (B'.Ubar X) h
        = (K d * |d.1|) * (c⁻¹ ^ 3 *
          ((fL p.2.1).map fun r => l2Norm fun V => Dt B' Wt s r f X V).sum *
          sigmaLoc γ c (B'.Ubar X) (fun V => Dt B' Wt s p.2.2 g X V) *
          sigmaLoc γ c (B'.Ubar X) h) := by ring
      _ ≤ (K d * |d.1|) * (4 ^ n * RS) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg (hK0 d) (abs_nonneg _))
      _ = _ := by ring
  -- summing up
  simp_rw [hId, list_sum_mul]
  have hint1 : ∀ d ∈ Dl, Integrable fun V =>
      (CI.map fun p => CT Wt γ B' s d f g p X V * h V).sum :=
    fun d _ => (integral_list_sum CI fun p hp => (hterm d p hp).1).1
  refine (abs_integral_list_sum_le Dl hint1).trans ?_
  calc (Dl.map fun d => |∫ V, (CI.map fun p => CT Wt γ B' s d f g p X V * h V).sum|).sum
      ≤ (Dl.map fun d => (CI.map fun p => K d * |d.1| * 4 ^ n * RS).sum).sum := by
        refine list_sum_le_sum _ fun d _ => ?_
        refine (abs_integral_list_sum_le CI fun p hp => (hterm d p hp).1).trans ?_
        exact list_sum_le_sum _ fun p hp => (hterm d p hp).2
    _ ≤ (Dl.map fun d => 4 ^ n * (K d * |d.1| * 4 ^ n * RS)).sum := by
        refine list_sum_le_sum _ fun d _ => ?_
        refine (list_sum_le_length_mul _ fun p _ => le_rfl).trans ?_
        have := mul_nonneg (mul_nonneg (mul_nonneg (hK0 d) (abs_nonneg d.1))
          (by positivity : (0 : ℝ) ≤ 4 ^ n)) hRS
        have h4 : (CI.length : ℝ) ≤ 4 ^ n := by
          have := hCIlen; rw [hn] at this; exact_mod_cast this
        exact mul_le_mul_of_nonneg_right h4 this
    _ = _ := by
        refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
        ring

end L55

-- (part 17)
namespace L55

variable {γ : ℝ}

/-! #### Linearity in the `f`-slot -/

/-- Assume `K` is continuous, `∀ z, |K z| ≤ CK * (1 + ‖z‖) ^ k`, `F₁` is smooth with derivatives
rapidly decreasing in velocity locally uniformly in position, and `F₂` is smooth with derivatives
rapidly decreasing in velocity locally uniformly in position. Then `vconv K (fun q => F₁ q - F₂ q)
p` equals `vconv K F₁ p - vconv K F₂ p`. -/
theorem vconv_sub {K : Vel 3 → ℝ} (hKc : Continuous K) {CK : ℝ} {k : ℕ}
    (hK : ∀ z, |K z| ≤ CK * (1 + ‖z‖) ^ k) {F₁ F₂ : Vel 3 × Vel 3 → ℝ} (h₁ : LocDecay F₁)
    (h₂ : LocDecay F₂) (p : Vel 3 × Vel 3) :
    vconv K (fun q => F₁ q - F₂ q) p = vconv K F₁ p - vconv K F₂ p := by
  unfold vconv
  rw [← integral_sub (integrable_vconv_of_locDecay hKc hK h₁ p.1 p.2)
    (integrable_vconv_of_locDecay hKc hK h₂ p.1 p.2)]
  congr 1; funext w; ring

/-- Assume `0 ≤ γ`, `SFc F₁`, and `SFc F₂`. Then `Acoef γ j k` preserves subtraction. -/
theorem Acoef_sub (hγ : 0 ≤ γ) {F₁ F₂ : PhaseFn} (h₁ : SFc F₁) (h₂ : SFc F₂) (j k : Fin 3) :
    Acoef γ j k (F₁ - F₂) = Acoef γ j k F₁ - Acoef γ j k F₂ := by
  funext X V
  exact vconv_sub (continuous_kerC hγ _ _) (abs_kerC_le hγ _ _) h₁ h₂ (X, V)

/-- Assume `0 ≤ γ`, `SFc F₁`, and `SFc F₂`. Then `Bcoef γ j` preserves subtraction. -/
theorem Bcoef_sub (hγ : 0 ≤ γ) {F₁ F₂ : PhaseFn} (h₁ : SFc F₁) (h₂ : SFc F₂) (j : Fin 3) :
    Bcoef γ j (F₁ - F₂) = Bcoef γ j F₁ - Bcoef γ j F₂ := by
  funext X V
  exact vconv_sub (continuous_kerD hγ _) (abs_kerD_le hγ _) h₁ h₂ (X, V)

/-- If `f` is jointly smooth and `g` is jointly smooth, then `dd u (f - g)` equals `dd u f - dd u
g`. -/
theorem dd_sub' {f g : PhaseFn} (hf : Sm f) (hg : Sm g) (u : Vel 3 × Vel 3) :
    dd u (f - g) = dd u f - dd u g := by
  have := dd_add hf (hg.smul (-1)) u
  rw [dd_smul hg] at this
  simpa [sub_eq_add_neg] using this

/-- Assume `0 ≤ γ`, `G` is jointly smooth, `SFc F₁`, and `SFc F₂`. Then `τ.op γ (F₁ - F₂) G`
equals `τ.op γ F₁ G - τ.op γ F₂ G`. -/
theorem Pc.op_sub (hγ : 0 ≤ γ) (τ : Pc) {F₁ F₂ G : PhaseFn} (h₁ : SFc F₁) (h₂ : SFc F₂)
    (hG : Sm G) : τ.op γ (F₁ - F₂) G = τ.op γ F₁ G - τ.op γ F₂ G := by
  have hA := fun j k => sm_Acoef hγ h₁ j k
  have hA' := fun j k => sm_Acoef hγ h₂ j k
  have hB := fun j => sm_Bcoef hγ h₁ j
  have hB' := fun j => sm_Bcoef hγ h₂ j
  cases τ with
  | p0 =>
    simp only [Pc.op, P0, Acoef_sub hγ h₁ h₂, sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact dd_sub' (Sm.finsum fun k _ => sm_mul (hA j k) (hG.deriv _))
      (Sm.finsum fun k _ => sm_mul (hA' j k) (hG.deriv _)) _
  | p1 =>
    simp only [Pc.op, P1, Bcoef_sub hγ h₁ h₂, mul_sub]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact dd_sub' (sm_mul hG (hB j)) (sm_mul hG (hB' j)) _
  | p2 k =>
    simp only [Pc.op, P2, Acoef_sub hγ h₁ h₂, mul_sub]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact dd_sub' (sm_mul hG (hA j k)) (sm_mul hG (hA' j k)) _
  | p3 k =>
    simp only [Pc.op, P3, Acoef_sub hγ h₁ h₂, sub_mul, Finset.sum_sub_distrib]
  | p4 j k => simp only [Pc.op, P4, Acoef_sub hγ h₁ h₂, mul_sub]
  | p5 k => simp only [Pc.op, P5, Bcoef_sub hγ h₁ h₂, mul_sub]

variable (Wt : SpatialWeight)

/-- **The `f`-slot derivative minus its main term** `M₁^{1/2} (∂_t f) P`: pointwise bound by
lower-order derivatives of `f`. -/
theorem fpr_rest_le (B : Background) (n : ℕ) (σ : Sl) (t : List Idx) :
    ∃ FL : List (List Idx), FL.length ≤ 4 ^ t.length ∧
      (∀ r ∈ FL, r.length < t.length ∧ ∀ i, aX r i ≤ aX t i ∧ aV r i ≤ aV t i) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (f : PhaseFn), Sm f → ∀ X V,
      t.length ≤ n →
      bracket (B'.Vring s X V) ^ (-((2 * n + 2 : ℕ) : ℝ)) *
          |wt B' Wt s t X * (fpr B' s f (σ.P B' s) (t.map ed) X V -
            ddL (t.map ed) f X V * σ.P B' s X V)| ≤
        K * (FL.map fun r => |Dt B' Wt s r f X V|).sum := by
  obtain ⟨L, hL, hL1⟩ := splits_eq_append t
  obtain ⟨L'', hL'', hL''1⟩ := splits_eq_cons t
  have hLmem : ∀ q ∈ L, q ∈ splits t := fun q hq => by rw [hL]; exact List.mem_append_left _ hq
  have hL''mem : ∀ q ∈ L'', q ∈ splits t := fun q hq => by
    rw [hL'']; exact List.mem_cons_of_mem _ hq
  have hLl : L.length + 1 = 2 ^ t.length := by
    have := congrArg List.length hL
    rw [length_splits, List.length_append, List.length_singleton] at this; omega
  have hL''l : L''.length + 1 = 2 ^ t.length := by
    have := congrArg List.length hL''
    rw [length_splits, List.length_cons] at this; omega
  refine ⟨(L.flatMap fun q => (splits q.2).map Prod.fst) ++ L''.map Prod.fst, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_flatMap, List.length_map]
    have h1 : (L.map fun q => ((splits q.2).map Prod.fst).length).sum ≤
        L.length * 2 ^ t.length := by
      calc (L.map fun q => ((splits q.2).map Prod.fst).length).sum
          ≤ (L.map fun _ => 2 ^ t.length).sum := List.sum_le_sum fun q hq => by
            rw [List.length_map, length_splits]
            have := mem_splits_length (hLmem q hq)
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = L.length * 2 ^ t.length := by rw [List.map_const', List.sum_replicate, smul_eq_mul]
    have h4 : (4 : ℕ) ^ t.length = 2 ^ t.length * 2 ^ t.length := by
      rw [← mul_pow]; norm_num
    rw [h4]
    show _ ≤ 2 ^ t.length * 2 ^ t.length
    calc (L.map fun q => ((splits q.2).map Prod.fst).length).sum + L''.length
        ≤ L.length * 2 ^ t.length + L''.length := Nat.add_le_add_right h1 _
      _ ≤ (L.length + 1) * 2 ^ t.length := by rw [add_mul, one_mul]; omega
      _ = 2 ^ t.length * 2 ^ t.length := by rw [hLl]
  · intro r hr
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hr
    rcases hr with ⟨q, hq, r', hr', rfl⟩ | ⟨q, hq, rfl⟩
    · have l1 := mem_splits_length (hLmem q hq)
      have l2 := mem_splits_length hr'
      have h3 : q.1.length ≠ 0 := fun h => hL1 q hq (List.length_eq_zero_iff.1 h)
      refine ⟨by omega, fun i => ?_⟩
      have a1 := length_aX_le (hLmem q hq) i
      have a2 := length_aX_le hr' i
      omega
    · have l1 := mem_splits_length (hL''mem q hq)
      have h3 : q.2.length ≠ 0 := fun h => hL''1 q hq (List.length_eq_zero_iff.1 h)
      refine ⟨by omega, fun i => ?_⟩
      have a1 := length_aX_le (hL''mem q hq) i
      omega
  · obtain ⟨Km, hKm0, hKm⟩ := UB_smP Wt B n
    obtain ⟨KP, hKP0, hKP⟩ := UB_slot Wt B n σ
    refine ⟨(Km + 1) * KP, by positivity, fun B' hB' s hs f hf X V ht => ?_⟩
    set P := σ.P B' s
    have hPs : Sm P := (Sl.locPoly B' s σ).1
    have hm := smP_pos B' s X V
    set J := bracket (B'.Vring s X V)
    have hJ : 1 ≤ J := one_le_bracket _
    have hJ0 : 0 < J := by linarith
    have hfP : Sm (f * P) := sm_mul hf hPs
    -- the main identity
    have eF : ∀ q : List Idx × List Idx, q ∈ splits t → wt B' Wt s t X *
        (ddL (q.2.map ed) (f * P) X V * Rl B' s (q.1.map ed) X V) =
        Dt B' Wt s q.2 (f * P) X V * (Dt B' Wt s q.1 (smP B' s) X V / smP B' s X V) := by
      intro q hq
      simp only [Dt]
      have hR : Rl B' s (q.1.map ed) X V =
          ddL (q.1.map ed) (smP B' s) X V / smP B' s X V := by
        rw [ddL_smP]; simp only [Pi.mul_apply]; field_simp
      rw [hR, wt_split B' Wt s hq]; ring
    have e : wt B' Wt s t X * (fpr B' s f P (t.map ed) X V - ddL (t.map ed) f X V * P X V) =
        (L.map fun q => Dt B' Wt s q.2 (f * P) X V *
          (Dt B' Wt s q.1 (smP B' s) X V / smP B' s X V)).sum +
        (L''.map fun r => Dt B' Wt s r.1 f X V * Dt B' Wt s r.2 P X V).sum := by
      have e1 : wt B' Wt s t X * fpr B' s f P (t.map ed) X V =
          (L.map fun q => Dt B' Wt s q.2 (f * P) X V *
            (Dt B' Wt s q.1 (smP B' s) X V / smP B' s X V)).sum + Dt B' Wt s t (f * P) X V := by
        rw [fpr, splits_map, List.map_map, list_sum_apply, list_mul_sum]
        rw [show (splits t).map _ = _ from rfl] at *
        simp only [Function.comp_def]
        rw [hL, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        congr 1
        · exact congrArg List.sum (List.map_congr_left fun q hq => eF q (hLmem q hq))
        · simp only [Dt, Pi.mul_apply]
          rw [show Rl B' s [] X V = 1 from rfl]; ring
      have e2 : Dt B' Wt s t (f * P) X V = wt B' Wt s t X * (ddL (t.map ed) f X V * P X V) +
          (L''.map fun r => Dt B' Wt s r.1 f X V * Dt B' Wt s r.2 P X V).sum := by
        rw [Dt_mul B' Wt s hf hPs, hL'', List.map_cons, List.sum_cons]
        congr 1
        simp only [Dt, wt_nil Wt, one_mul]
        rw [show ddL (List.map ed []) P X V = P X V from rfl]; ring
      rw [mul_sub, e1, e2]; ring
    rw [e]
    have hpos : 0 ≤ J ^ (-((2 * n + 2 : ℕ) : ℝ)) := (Real.rpow_pos_of_pos hJ0 _).le
    have hJn : J ^ (-((2 * n + 2 : ℕ) : ℝ)) * (J ^ (2 * n) * J ^ 2) = 1 := by
      rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_add hJ0]; norm_num
    have hJ2 : J ^ (-((2 * n + 2 : ℕ) : ℝ)) * J ^ 2 ≤ 1 := by
      have : J ^ 2 ≤ J ^ (2 * n) * J ^ 2 := by
        have : (1 : ℝ) ≤ J ^ (2 * n) := one_le_pow₀ hJ
        nlinarith [pow_pos hJ0 2]
      calc _ ≤ J ^ (-((2 * n + 2 : ℕ) : ℝ)) * (J ^ (2 * n) * J ^ 2) :=
            mul_le_mul_of_nonneg_left this hpos
        _ = 1 := hJn
    -- bounds of the two sums
    have b1 : |(L.map fun q => Dt B' Wt s q.2 (f * P) X V *
        (Dt B' Wt s q.1 (smP B' s) X V / smP B' s X V)).sum| ≤
        (L.map fun q => (Km * J ^ (2 * n)) * (KP * J ^ 2 *
          ((splits q.2).map fun r => |Dt B' Wt s r.1 f X V|).sum)).sum := by
      refine (list_abs_sum_le _ _).trans (list_sum_le_sum _ fun q hq => ?_)
      have hl := mem_splits_length (hLmem q hq)
      rw [abs_mul, abs_div, abs_of_pos hm, mul_comm]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
      · rw [div_le_iff₀ hm]
        have := hKm B' hB' s hs X V q.1 (by omega)
        simp only at this
        rw [mul_assoc]; exact this
      · refine (abs_Dt_mul_le B' Wt s hf hPs q.2 X V).trans ?_
        rw [list_mul_sum]
        refine list_sum_le_sum _ fun r hr => ?_
        have hl' := mem_splits_length hr
        calc |Dt B' Wt s r.1 f X V| * |Dt B' Wt s r.2 P X V|
            ≤ |Dt B' Wt s r.1 f X V| * (KP * J ^ 2) :=
              mul_le_mul_of_nonneg_left (by
                have := hKP B' hB' s hs X V r.2 (by omega); simpa using this) (abs_nonneg _)
          _ = _ := by ring
    have b2 : |(L''.map fun r => Dt B' Wt s r.1 f X V * Dt B' Wt s r.2 P X V).sum| ≤
        (L''.map fun r => KP * J ^ 2 * |Dt B' Wt s r.1 f X V|).sum := by
      refine (list_abs_sum_le _ _).trans (list_sum_le_sum _ fun r hr => ?_)
      have hl := mem_splits_length (hL''mem r hr)
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (by
        have := hKP B' hB' s hs X V r.2 (by omega); simpa using this) (abs_nonneg _)
    set A := (L.map fun q => ((splits q.2).map fun r => |Dt B' Wt s r.1 f X V|).sum).sum
    set Bs := (L''.map fun r => |Dt B' Wt s r.1 f X V|).sum
    have hA0 : 0 ≤ A := list_sum_nonneg _ fun q _ => list_sum_nonneg _ fun r _ => abs_nonneg _
    have hB0 : 0 ≤ Bs := list_sum_nonneg _ fun r _ => abs_nonneg _
    have b1' : J ^ (-((2 * n + 2 : ℕ) : ℝ)) * |(L.map fun q => Dt B' Wt s q.2 (f * P) X V *
        (Dt B' Wt s q.1 (smP B' s) X V / smP B' s X V)).sum| ≤ Km * KP * A := by
      refine (mul_le_mul_of_nonneg_left b1 hpos).trans (le_of_eq ?_)
      rw [list_mul_sum, list_mul_sum]
      refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
      calc J ^ (-((2 * n + 2 : ℕ) : ℝ)) * (Km * J ^ (2 * n) * (KP * J ^ 2 *
            ((splits q.2).map fun r => |Dt B' Wt s r.1 f X V|).sum))
          = (J ^ (-((2 * n + 2 : ℕ) : ℝ)) * (J ^ (2 * n) * J ^ 2)) * (Km * KP *
            ((splits q.2).map fun r => |Dt B' Wt s r.1 f X V|).sum) := by ring
        _ = _ := by rw [hJn, one_mul]
    have b2' : J ^ (-((2 * n + 2 : ℕ) : ℝ)) *
        |(L''.map fun r => Dt B' Wt s r.1 f X V * Dt B' Wt s r.2 P X V).sum| ≤ KP * Bs := by
      refine (mul_le_mul_of_nonneg_left b2 hpos).trans ?_
      rw [list_mul_sum, list_mul_sum]
      refine list_sum_le_sum _ fun r _ => ?_
      have := abs_nonneg (Dt B' Wt s r.1 f X V)
      calc J ^ (-((2 * n + 2 : ℕ) : ℝ)) * (KP * J ^ 2 * |Dt B' Wt s r.1 f X V|)
          = (J ^ (-((2 * n + 2 : ℕ) : ℝ)) * J ^ 2) * (KP * |Dt B' Wt s r.1 f X V|) := by ring
        _ ≤ 1 * (KP * |Dt B' Wt s r.1 f X V|) :=
            mul_le_mul_of_nonneg_right hJ2 (by positivity)
        _ = _ := one_mul _
    have hsplit : (List.map (fun r => |Dt B' Wt s r f X V|)
        ((L.flatMap fun q => (splits q.2).map Prod.fst) ++ L''.map Prod.fst)).sum = A + Bs := by
      rw [List.map_append, List.sum_append, sum_flatMap']
      simp only [List.map_map, Function.comp_def, A, Bs]
    rw [hsplit]
    calc J ^ (-((2 * n + 2 : ℕ) : ℝ)) * |(L.map fun q => Dt B' Wt s q.2 (f * P) X V *
          (Dt B' Wt s q.1 (smP B' s) X V / smP B' s X V)).sum +
          (L''.map fun r => Dt B' Wt s r.1 f X V * Dt B' Wt s r.2 P X V).sum|
        ≤ J ^ (-((2 * n + 2 : ℕ) : ℝ)) * |(L.map fun q => Dt B' Wt s q.2 (f * P) X V *
          (Dt B' Wt s q.1 (smP B' s) X V / smP B' s X V)).sum| + J ^ (-((2 * n + 2 : ℕ) : ℝ)) *
          |(L''.map fun r => Dt B' Wt s r.1 f X V * Dt B' Wt s r.2 P X V).sum| := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hpos
      _ ≤ Km * KP * A + KP * Bs := add_le_add b1' b2'
      _ ≤ (Km + 1) * KP * (A + Bs) := by
          nlinarith [mul_nonneg hKm0 hKP0, mul_nonneg hKP0 hA0, mul_nonneg hKP0 hB0,
            mul_nonneg (mul_nonneg hKm0 hKP0) hB0]

end L55

-- (part 18)
namespace L55

variable {γ : ℝ} (Wt : SpatialWeight)

/-- Assume `F` is smooth with derivatives rapidly decreasing in velocity locally uniformly in
position and `G` is smooth with derivatives rapidly decreasing in velocity locally uniformly in
position. Then the map `fun p => F p - G p` is smooth with derivatives rapidly decreasing in
velocity locally uniformly in position. -/
theorem LocDecay.sub' {F G : Vel 3 × Vel 3 → ℝ} (hF : LocDecay F) (hG : LocDecay G) :
    LocDecay fun p => F p - G p := by
  have := hF.add (hG.mul (LocPoly.const (-1)))
  simpa [sub_eq_add_neg] using this

/-- **The bound of the main-term difference** in the `f`-slot (left version). -/
theorem rest_bound (hγ : 0 ≤ γ) (B : Background) (n : ℕ) (τ : Pc) (σ : Sl) (t : List Idx)
    (ht : t.length ≤ n) :
    ∃ FL : List (List Idx), FL.length ≤ 4 ^ n ∧
      (∀ r ∈ FL, r.length < t.length ∧ ∀ i, aX r i ≤ aX t i ∧ aV r i ≤ aV t i) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X (f g : PhaseFn), LocDecay (jt f) →
      LocDecay (jt g) → ∀ (a₀ : ℝ) (h : Vel 3 → ℝ), IsSchwartzFn h →
      Integrable (fun V => wt B' Wt s t X * (a₀ * (kap B' s τ.cp X V *
        (τ.op γ (Fs B' s (fpr B' s f (σ.P B' s) (t.map ed)) one) g X V -
          τ.op γ (Fs B' s (ddL (t.map ed) f) (σ.P B' s)) g X V))) * h V) ∧
      |∫ V, wt B' Wt s t X * (a₀ * (kap B' s τ.cp X V *
        (τ.op γ (Fs B' s (fpr B' s f (σ.P B' s) (t.map ed)) one) g X V -
          τ.op γ (Fs B' s (ddL (t.map ed) f) (σ.P B' s)) g X V))) * h V| ≤
        K * |a₀| * (B'.Cs s X)⁻¹ ^ 3 * (FL.map fun r => l2Norm fun V => Dt B' Wt s r f X V).sum *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (g X) * sigmaLoc γ (B'.Cs s X) (B'.Ubar X) h := by
  obtain ⟨FL, hFLl, hFL, Kf, hKf0, hKf⟩ := fpr_rest_le Wt B n σ t
  have hFLl' : FL.length ≤ 4 ^ n := hFLl.trans (Nat.pow_le_pow_right (by norm_num) ht)
  refine ⟨FL, hFLl', hFL, ?_⟩
  obtain ⟨Kp, hKp0, hKp⟩ := piece_bound hγ ((2 * n + 2 : ℕ) : ℝ) (by positivity)
  refine ⟨Kp * (Kf * 2 ^ n), by positivity, fun B' hB' s hs X f g hf hg a₀ h hh => ?_⟩
  set c := B'.Cs s X with hcdef
  set u := B'.Ubar X
  have hc : 0 < c := B'.Cs_pos s X
  set P := σ.P B' s
  have hP := Sl.locPoly B' s σ
  set φ : PhaseFn := fpr B' s f P (t.map ed) - ddL (t.map ed) f * P
  have hφ : LocDecay (jt φ) := by
    have := L55.LocDecay.sub' (locDecay_fpr B' s hf hP (t.map ed))
      ((locDecay_ddL hf (t.map ed)).mul hP)
    exact this
  have hgX := isSchwartzFn_of_locDecay hg X
  have eop : ∀ V, τ.op γ (Fs B' s (fpr B' s f P (t.map ed)) one) g X V -
      τ.op γ (Fs B' s (ddL (t.map ed) f) P) g X V = τ.op γ (Fs B' s φ one) g X V := by
    intro V
    have hF1 : SFc (Fs B' s (fpr B' s f P (t.map ed)) one) :=
      locDecay_Fs B' s (locDecay_fpr B' s hf hP _) locPoly_one
    have hF2 : SFc (Fs B' s (ddL (t.map ed) f * P) one) :=
      locDecay_Fs B' s ((locDecay_ddL hf _).mul hP) locPoly_one
    have eF : Fs B' s φ one = Fs B' s (fpr B' s f P (t.map ed)) one -
        Fs B' s (ddL (t.map ed) f * P) one := by
      funext Y W; simp only [Fs, φ, one, Pi.mul_apply, Pi.sub_apply]; ring
    rw [eF, Pc.op_sub hγ τ hF1 hF2 hg.1, Fs_eq B' s (ddL (t.map ed) f) P]; rfl
  obtain ⟨hint, hbd⟩ := hKp B' s X φ one g hφ locPoly_one hg.1 hgX h hh τ
  have hcp : 0 < c⁻¹ ^ τ.cp := by positivity
  set M := wt B' Wt s t X * a₀ * (c⁻¹ ^ τ.cp) * (c⁻¹ ^ τ.cp)⁻¹ with hMdef
  have eI : ∀ V, wt B' Wt s t X * (a₀ * (kap B' s τ.cp X V *
        (τ.op γ (Fs B' s (fpr B' s f P (t.map ed)) one) g X V -
          τ.op γ (Fs B' s (ddL (t.map ed) f) P) g X V))) * h V =
      M * (c⁻¹ ^ τ.cp * τ.op γ (Fs B' s φ one) g X V * h V) := by
    intro V
    rw [eop, hMdef]
    simp only [kap]
    rw [← hcdef]
    field_simp
  simp_rw [eI]
  refine ⟨hint.const_mul M, ?_⟩
  rw [integral_const_mul, abs_mul]
  have hw := wt_nonneg Wt B' s t X
  have hM : |M| = wt B' Wt s t X * |a₀| := by
    rw [hMdef, mul_assoc _ (c⁻¹ ^ τ.cp), mul_inv_cancel₀ hcp.ne', mul_one, abs_mul,
      abs_of_nonneg hw]
  -- the `f`-slot
  have hDtc : ∀ r : List Idx, Continuous fun V => Dt B' Wt s r f X V := fun r =>
    continuous_const.mul ((locDecay_ddL hf (r.map ed)).1.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hDtS : ∀ r : List Idx, IsSchwartzFn fun V => Dt B' Wt s r f X V := fun r =>
    isSchwartzFn_const_mul (isSchwartzFn_of_locDecay (locDecay_ddL hf (r.map ed)) X) _
  have hwL : wt B' Wt s t X * wL2 ((2 * n + 2 : ℕ) : ℝ) c u (fun W => φ X W * one X W) ≤
      Kf * 2 ^ n * (FL.map fun r => l2Norm fun V => Dt B' Wt s r f X V).sum := by
    rw [← abs_of_nonneg hw, ← wL2_smul]
    refine (wL2_le_list FL (ψ := fun r V => Dt B' Wt s r f X V) hKf0
      (fun r _ => hDtc r) (fun r _ => lintegral_sq_ne_top (hDtS r)) fun V => ?_).trans ?_
    · have := hKf B' hB' s hs f hf.1 X V ht
      calc _ = bracket (B'.Vring s X V) ^ (-((2 * n + 2 : ℕ) : ℝ)) *
            |wt B' Wt s t X * (fpr B' s f P (t.map ed) X V - ddL (t.map ed) f X V * P X V)| := by
            simp only [one, mul_one, φ, Pi.sub_apply, Pi.mul_apply]; rfl
        _ ≤ _ := this
    · have hL : √(FL.length : ℝ) ≤ 2 ^ n := by
        rw [Real.sqrt_le_left (by positivity)]
        calc (FL.length : ℝ) ≤ 4 ^ n := by exact_mod_cast hFLl'
          _ = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hS := list_sum_nonneg FL (F := fun r => l2Norm fun V => Dt B' Wt s r f X V)
        fun r _ => Real.sqrt_nonneg _
      gcongr
  have hW0 := wL2_nonneg ((2 * n + 2 : ℕ) : ℝ) c u (fun W => φ X W * one X W)
  have hσg : 0 ≤ sigmaLoc γ c u (g X) := Real.sqrt_nonneg _
  have hσh : 0 ≤ sigmaLoc γ c u h := Real.sqrt_nonneg _
  have hci : 0 ≤ c⁻¹ ^ 3 := by positivity
  rw [hM]
  calc wt B' Wt s t X * |a₀| * |∫ V, c⁻¹ ^ τ.cp * τ.op γ (Fs B' s φ one) g X V * h V|
      ≤ wt B' Wt s t X * |a₀| * (Kp * c⁻¹ ^ 3 *
          wL2 ((2 * n + 2 : ℕ) : ℝ) c u (fun W => φ X W * one X W) *
          sigmaLoc γ c u (g X) * sigmaLoc γ c u h) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = Kp * |a₀| * c⁻¹ ^ 3 * (wt B' Wt s t X *
          wL2 ((2 * n + 2 : ℕ) : ℝ) c u (fun W => φ X W * one X W)) *
          sigmaLoc γ c u (g X) * sigmaLoc γ c u h := by ring
    _ ≤ Kp * |a₀| * c⁻¹ ^ 3 * (Kf * 2 ^ n *
          (FL.map fun r => l2Norm fun V => Dt B' Wt s r f X V).sum) *
          sigmaLoc γ c u (g X) * sigmaLoc γ c u h := by gcongr
    _ = _ := by ring

/-- **The commutator `D_t N(f, g) − N(D_t f, g)`, term by term** (left version). -/
theorem comm_left_terms (hγ : 0 ≤ γ) (t₀ : List Idx) :
    ∃ CI : List (List Idx × (List Idx × List Idx)),
      (∀ p ∈ CI, ∃ q ∈ splits t₀, p.1 = q.1 ∧ p.2 ∈ splits q.2 ∧ p.2.1.length < t₀.length) ∧
      CI.length ≤ 4 ^ t₀.length ∧
      ∀ (B' : Background) (s : ℝ) (d : ℝ × Pc × Sl) (f g : PhaseFn), LocDecay (jt f) → Sm g →
        ∀ X V, wt B' Wt s t₀ X * ddL (t₀.map ed) (Tm B' s γ d f g) X V -
          wt B' Wt s t₀ X * Tm B' s γ d (ddL (t₀.map ed) f) g X V =
          (CI.map fun p => CT Wt γ B' s d f g p X V).sum +
          wt B' Wt s t₀ X * (d.1 * (kap B' s d.2.1.cp X V *
            (d.2.1.op γ (Fs B' s (fpr B' s f (d.2.2.P B' s) (t₀.map ed)) one) g X V -
              d.2.1.op γ (Fs B' s (ddL (t₀.map ed) f) (d.2.2.P B' s)) g X V))) := by
  obtain ⟨L, hL, hL1⟩ := splits_eq_append t₀
  obtain ⟨L'', hL'', hL''1⟩ := splits_eq_cons t₀
  have hLmem : ∀ q ∈ L, q ∈ splits t₀ := fun q hq => by rw [hL]; exact List.mem_append_left _ hq
  have hL''mem : ∀ q ∈ L'', q ∈ splits t₀ := fun q hq => by
    rw [hL'']; exact List.mem_cons_of_mem _ hq
  refine ⟨(L.flatMap fun q => (splits q.2).map fun q' => (q.1, q')) ++
    L''.map fun q' => ([], q'), ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨q, hq, q', hq', rfl⟩ | ⟨q', hq', rfl⟩
    · refine ⟨q, hLmem q hq, rfl, hq', ?_⟩
      have h1 := mem_splits_length (hLmem q hq)
      have h2 := mem_splits_length hq'
      have h3 : q.1.length ≠ 0 := fun h => hL1 q hq (List.length_eq_zero_iff.1 h)
      simp only; omega
    · refine ⟨([], t₀), by rw [hL]; simp, rfl, hL''mem q' hq', ?_⟩
      have h2 := mem_splits_length (hL''mem q' hq')
      have h3 : q'.2.length ≠ 0 := fun h => hL''1 q' hq' (List.length_eq_zero_iff.1 h)
      simp only; omega
  · rw [List.length_append, List.length_flatMap, List.length_map]
    have hLl : L.length + 1 = 2 ^ t₀.length := by
      have := congrArg List.length hL
      rw [length_splits, List.length_append, List.length_singleton] at this; omega
    have hL''l : L''.length + 1 = 2 ^ t₀.length := by
      have := congrArg List.length hL''
      rw [length_splits, List.length_cons] at this; omega
    have h1 : (L.map fun q => ((splits q.2).map fun q' => (q.1, q')).length).sum ≤
        L.length * 2 ^ t₀.length := by
      calc (L.map fun q => ((splits q.2).map fun q' => (q.1, q')).length).sum
          ≤ (L.map fun _ => 2 ^ t₀.length).sum := List.sum_le_sum fun q hq => by
            rw [List.length_map, length_splits]
            have := mem_splits_length (hLmem q hq)
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = L.length * 2 ^ t₀.length := by
            rw [List.map_const', List.sum_replicate, smul_eq_mul]
    have h4 : (4 : ℕ) ^ t₀.length = 2 ^ t₀.length * 2 ^ t₀.length := by
      rw [← mul_pow]; norm_num
    rw [h4]
    calc (L.map fun q => ((splits q.2).map fun q' => (q.1, q')).length).sum + L''.length
        ≤ L.length * 2 ^ t₀.length + L''.length := Nat.add_le_add_right h1 _
      _ ≤ (L.length + 1) * 2 ^ t₀.length := by rw [add_mul, one_mul]; omega
      _ = 2 ^ t₀.length * 2 ^ t₀.length := by rw [hLl]
  · intro B' s d f g hf hg X V
    have hFP := Sl.locPoly B' s d.2.2
    rw [ddL_Tm hγ B' s d hf hg, splits_map, List.map_map, hL, List.map_append, List.sum_append]
    simp only [Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, splits_map, List.map_map]
    rw [hL'', List.map_cons, List.sum_cons]
    dsimp only
    simp only [List.map_nil]
    have key : ∀ w a A k m Bs m' : ℝ,
        w * (a * (A + k * (m + Bs))) - w * (a * (k * m')) =
          (w * (a * A) + w * (a * (k * Bs))) + w * (a * (k * (m - m'))) :=
      fun _ _ _ _ _ _ _ => by ring
    rw [show Tm B' s γ d (ddL (t₀.map ed) f) g X V = d.1 * (kap B' s d.2.1.cp X V *
      d.2.1.op γ (Fs B' s (ddL (t₀.map ed) f) (d.2.2.P B' s)) g X V) from rfl]
    rw [show ddL [] (kap B' s d.2.1.cp) = kap B' s d.2.1.cp from rfl,
      show ddL [] g = g from rfl, key]
    have eF : ddL (t₀.map ed) (Fs B' s f (d.2.2.P B' s)) =
        Fs B' s (fpr B' s f (d.2.2.P B' s) (t₀.map ed)) one := by
      rw [ddL_Fs B' s hf.1 hFP.1]; funext Y W
      show smP B' s Y W * _ = smP B' s Y W * (_ * 1); rw [mul_one]
    rw [eF]
    congr 1
    rw [list_mul_sum, list_mul_sum, list_mul_sum, list_mul_sum, list_mul_sum,
      List.map_append, List.sum_append, sum_flatMap']
    congr 1
    · refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
      rw [list_mul_sum, list_mul_sum, list_mul_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun q' hq' => ?_)
      simp only [Function.comp_apply, CT]
      rw [wt_split B' Wt s (hLmem q hq), wt_split B' Wt s hq']
      ring
    · rw [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
      simp only [Function.comp_apply, CT, wt_nil Wt, one_mul]
      rw [wt_split B' Wt s (hL''mem q hq)]
      rfl

end L55

-- (part 19)
namespace L55

variable {γ : ℝ} (Wt : SpatialWeight)

/-- Assume `0 ≤ γ`, `∀ W, F X W = a * H X W`, `LandauCoercive γ`, and `LandauTrilinear γ`. Then
`B'.nonlinColl (landau γ hγ hc ht) s F g X V` equals `a * B'.nonlinColl (landau γ hγ hc ht) s H g
X V`. -/
theorem nonlinColl_smul_left (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ)
    (B' : Background) (s : ℝ) (F H g : PhaseFn) (a : ℝ) (X : Vel 3)
    (hFH : ∀ W, F X W = a * H X W) (V : Vel 3) :
    B'.nonlinColl (landau γ hγ hc ht) s F g X V =
      a * B'.nonlinColl (landau γ hγ hc ht) s H g X V := by
  unfold Background.nonlinColl
  simp only [landau_Q, hFH]
  have e : (fun W => √(B'.M1 s X W) * (a * H X W)) = fun W => a * (√(B'.M1 s X W) * H X W) :=
    funext fun W => by ring
  have h1 := collision_const_mul γ a 1 (fun W => √(B'.M1 s X W) * H X W)
    (fun W => √(B'.M1 s X W) * g X W) V
  simp only [one_mul] at h1
  rw [e, h1]; ring

omit Wt in
/-- Assume `q ∈ splits (PhaseEmbedding.idxList α β)`, `p2 ∈ splits q.2`, `p2.1.length <
(PhaseEmbedding.idxList α β).length`, and `r ∈ fL p2.1`. Then `((aX r, aV r), (aX p2.2, aV p2.2))`
belongs to `leibnizPairs α β` and `(aX r, aV r)` differs from `(α, β)`. -/
theorem mem_S_left (α β : MI) {q : List Idx × List Idx}
    (hq : q ∈ splits (PhaseEmbedding.idxList α β)) {p2 : List Idx × List Idx}
    (hp2 : p2 ∈ splits q.2) (hlt : p2.1.length < (PhaseEmbedding.idxList α β).length)
    {r : List Idx} (hr : r ∈ fL p2.1) :
    ((aX r, aV r), (aX p2.2, aV p2.2)) ∈ leibnizPairs α β ∧ (aX r, aV r) ≠ (α, β) := by
  have hn : (PhaseEmbedding.idxList α β).length = α.abs + β.abs := by
    rw [← abs_aX_add_aV, aX_idxList, aV_idxList]
  have l1 := mem_splits_length hq
  have l2 := mem_splits_length hp2
  have hr3 := (fL_le hr 0).2.2
  simp only [leibnizPairs, Finset.mem_filter, Finset.mem_product, PhaseCalc.mem_miPairs,
    abs_aX_add_aV]
  refine ⟨⟨⟨by omega, by omega⟩, fun i => ?_⟩, fun h => ?_⟩
  · have a1 := length_aX_le hq i
    have a2 := congrFun (aX_add hp2) i
    have a2' := congrFun (aV_add hp2) i
    have a3 := fL_le hr i
    have e1 := congrFun (aX_idxList α β) i
    have e2 := congrFun (aV_idxList α β) i
    simp only [Pi.add_apply] at a2 a2'
    constructor <;> omega
  · have : r.length = α.abs + β.abs := by
      rw [← abs_aX_add_aV, show aX r = α from congrArg Prod.fst h,
        show aV r = β from congrArg Prod.snd h]
    omega

omit Wt in
/-- Assume `r.length < (PhaseEmbedding.idxList α β).length ∧ ∀ i, aX r i ≤ aX
(PhaseEmbedding.idxList α β) i ∧ aV r i ≤ aV (PhaseEmbedding.idxList α β) i`. Then `((aX r, aV r),
((0 : MI), (0 : MI)))` belongs to `leibnizPairs α β` and `(aX r, aV r)` differs from `(α, β)`. -/
theorem mem_S_left_rest (α β : MI) {r : List Idx}
    (hr : r.length < (PhaseEmbedding.idxList α β).length ∧
      ∀ i, aX r i ≤ aX (PhaseEmbedding.idxList α β) i ∧
        aV r i ≤ aV (PhaseEmbedding.idxList α β) i) :
    ((aX r, aV r), ((0 : MI), (0 : MI))) ∈ leibnizPairs α β ∧ (aX r, aV r) ≠ (α, β) := by
  have hn : (PhaseEmbedding.idxList α β).length = α.abs + β.abs := by
    rw [← abs_aX_add_aV, aX_idxList, aV_idxList]
  simp only [leibnizPairs, Finset.mem_filter, Finset.mem_product, PhaseCalc.mem_miPairs,
    abs_aX_add_aV]
  refine ⟨⟨⟨by omega, by simp [MI.abs]⟩, fun i => ?_⟩, fun h => ?_⟩
  · have := hr.2 i
    rw [aX_idxList, aV_idxList] at this
    simp only [Pi.zero_apply, add_zero]
    exact this
  · have : r.length = α.abs + β.abs := by
      rw [← abs_aX_add_aV, show aX r = α from congrArg Prod.fst h,
        show aV r = β from congrArg Prod.snd h]
    omega

/-- `B'.Dab Wt s 0 0 g X` equals `g X`. -/
theorem Dab_zero (B' : Background) (s : ℝ) (g : PhaseFn) (X : Vel 3) :
    B'.Dab Wt s 0 0 g X = g X := by
  funext V
  simp [Background.Dab, MI.abs, pdXV]

/-- **BCGJVY Lemma 5.5, left version (core)**. -/
theorem comm_left_core (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ)
    (B : Background) (α β : MI) : ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
    ∀ f g : PhaseFn, LocDecay (jt f) → LocDecay (jt g) →
    ∀ (h : Vel 3 → ℝ), IsSchwartzFn h → ∀ X,
      |∫ V, (B'.Dab Wt s α β (B'.nonlinColl (landau γ hγ hc ht) s f g) X V -
          B'.nonlinColl (landau γ hγ hc ht) s (B'.Dab Wt s α β f) g X V) * h V| ≤
        C * ∑ q ∈ (leibnizPairs α β).filter (fun q => q.1 ≠ (α, β)),
          (B'.Cs s X)⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 f X) *
            sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s q.2.1 q.2.2 g X) *
            sigmaLoc γ (B'.Cs s X) (B'.Ubar X) h := by
  set n := α.abs + β.abs
  set t₀ := PhaseEmbedding.idxList α β
  have hn : t₀.length = n := by rw [← abs_aX_add_aV, aX_idxList, aV_idxList]
  obtain ⟨CI, hCI, hCIlen, hCIeq⟩ := comm_left_terms Wt hγ t₀
  choose K hK0 hK using fun d : ℝ × Pc × Sl => term_bound Wt hγ B n d.2.1 d.2.2
  choose FL hFLl hFL K' hK'0 hK' using fun d : ℝ × Pc × Sl =>
    rest_bound Wt hγ B n d.2.1 d.2.2 t₀ hn.le
  refine ⟨(Dl.map fun d => (K d + K' d) * |d.1|).sum * 4 ^ n * (4 ^ n + 1),
    fun B' hB' s hs f g hf hg h hh X => ?_⟩
  set c := B'.Cs s X
  obtain ⟨RS, hRSdef⟩ : ∃ RS, RS = ∑ q ∈ (leibnizPairs α β).filter (fun q => q.1 ≠ (α, β)),
      c⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 f X) *
      sigmaLoc γ c (B'.Ubar X) (B'.Dab Wt s q.2.1 q.2.2 g X) * sigmaLoc γ c (B'.Ubar X) h :=
    ⟨_, rfl⟩
  rw [← hRSdef]
  have hc0 := B'.Cs_pos s X
  have hF0 : ∀ q ∈ (leibnizPairs α β).filter (fun q => q.1 ≠ (α, β)), 0 ≤ c⁻¹ ^ 3 *
      l2Norm (B'.Dab Wt s q.1.1 q.1.2 f X) *
      sigmaLoc γ c (B'.Ubar X) (B'.Dab Wt s q.2.1 q.2.2 g X) *
      sigmaLoc γ c (B'.Ubar X) h := fun q _ => by
    have := Real.sqrt_nonneg (l2NormSq (B'.Dab Wt s q.1.1 q.1.2 f X)).toReal
    have := Real.sqrt_nonneg (sigmaLocSq γ c (B'.Ubar X) (B'.Dab Wt s q.2.1 q.2.2 g X)).toReal
    have := Real.sqrt_nonneg (sigmaLocSq γ c (B'.Ubar X) h).toReal
    unfold l2Norm sigmaLoc; positivity
  have hRS : 0 ≤ RS := hRSdef ▸ Finset.sum_nonneg hF0
  -- the pointwise identity
  have hl₀ : LocDecay (jt (ddL (t₀.map ed) f)) := locDecay_ddL hf _
  have hNph : ∀ Y W, B'.nonlinColl (landau γ hγ hc ht) s f g Y W =
      (Dl.map fun d => Tm B' s γ d f g).sum Y W := fun Y W => by
    rw [nonlinColl_eq_Tm B' s hγ hc ht hf hg, list_sum_apply]
  have hSm : Sm (Dl.map fun d => Tm B' s γ d f g).sum := Sm.list_sum fun F hF => by
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hF; exact sm_Tm hγ B' s d hf hg.1
  set R : (ℝ × Pc × Sl) → Vel 3 → ℝ := fun d V => wt B' Wt s t₀ X * (d.1 *
    (kap B' s d.2.1.cp X V *
      (d.2.1.op γ (Fs B' s (fpr B' s f (d.2.2.P B' s) (t₀.map ed)) one) g X V -
        d.2.1.op γ (Fs B' s (ddL (t₀.map ed) f) (d.2.2.P B' s)) g X V))) with hRdef
  have hId : ∀ V, B'.Dab Wt s α β (B'.nonlinColl (landau γ hγ hc ht) s f g) X V -
      B'.nonlinColl (landau γ hγ hc ht) s (B'.Dab Wt s α β f) g X V =
      (Dl.map fun d => (CI.map fun p => CT Wt γ B' s d f g p X V).sum + R d V).sum := by
    intro V
    have e1 : B'.Dab Wt s α β (B'.nonlinColl (landau γ hγ hc ht) s f g) X V =
        B'.Dab Wt s α β (Dl.map fun d => Tm B' s γ d f g).sum X V := by
      rw [show B'.nonlinColl (landau γ hγ hc ht) s f g = (Dl.map fun d => Tm B' s γ d f g).sum
        from funext fun Y => funext fun W => hNph Y W]
    have e2 : B'.nonlinColl (landau γ hγ hc ht) s (B'.Dab Wt s α β f) g X V =
        wt B' Wt s t₀ X * B'.nonlinColl (landau γ hγ hc ht) s (ddL (t₀.map ed) f) g X V :=
      nonlinColl_smul_left hγ hc ht B' s _ _ g _ X (fun W => Dab_eq_wt_ddL Wt hf.1 B' s α β X W) V
    rw [e1, e2, Dab_eq_wt_ddL Wt hSm, ddL_list_sum Dl (fun d _ => sm_Tm hγ B' s d hf hg.1),
      list_sum_apply, nonlinColl_eq_Tm B' s hγ hc ht hl₀ hg, list_mul_sum, list_mul_sum,
      list_sum_sub]
    refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
    exact hCIeq B' s d f g hf hg.1 X V
  -- integrability and the bound of each term
  have hlen : ∀ p ∈ CI, p.1.length ≤ n ∧ p.2.1.length ≤ n ∧ p.2.2.length ≤ n := by
    intro p hp
    obtain ⟨q, hq, h1, h2, -⟩ := hCI p hp
    have l1 := mem_splits_length hq
    have l2 := mem_splits_length h2
    rw [h1]; omega
  have hterm : ∀ d, ∀ p ∈ CI, Integrable (fun V => CT Wt γ B' s d f g p X V * h V) ∧
      |∫ V, CT Wt γ B' s d f g p X V * h V| ≤ K d * |d.1| * 4 ^ n * RS := by
    intro d p hp
    obtain ⟨l1, l2, l3⟩ := hlen p hp
    obtain ⟨hi, hb⟩ := hK d B' hB' s hs X f g hf hg d.1 p.1 p.2 l1 l2 l3 h hh
    refine ⟨hi, hb.trans ?_⟩
    obtain ⟨q, hq, -, hp2, hlt⟩ := hCI p hp
    have hone : ∀ r ∈ fL p.2.1, c⁻¹ ^ 3 * l2Norm (fun V => Dt B' Wt s r f X V) *
        sigmaLoc γ c (B'.Ubar X) (fun V => Dt B' Wt s p.2.2 g X V) *
        sigmaLoc γ c (B'.Ubar X) h ≤ RS := by
      intro r hr
      obtain ⟨hm1, hm2⟩ := mem_S_left α β hq hp2 hlt hr
      have e1 : (fun V => Dt B' Wt s r f X V) = B'.Dab Wt s (aX r) (aV r) f X :=
        funext fun V => Dt_eq_Dab B' Wt s hf.1 r X V
      have e2 : (fun V => Dt B' Wt s p.2.2 g X V) = B'.Dab Wt s (aX p.2.2) (aV p.2.2) g X :=
        funext fun V => Dt_eq_Dab B' Wt s hg.1 p.2.2 X V
      rw [e1, e2, hRSdef]
      have key := Finset.single_le_sum hF0 (Finset.mem_filter.2 ⟨hm1, hm2⟩)
      exact key
    have hsum : c⁻¹ ^ 3 * ((fL p.2.1).map fun r => l2Norm fun V => Dt B' Wt s r f X V).sum *
        sigmaLoc γ c (B'.Ubar X) (fun V => Dt B' Wt s p.2.2 g X V) *
        sigmaLoc γ c (B'.Ubar X) h ≤ 4 ^ n * RS := by
      rw [mul_comm (c⁻¹ ^ 3), mul_assoc, mul_assoc, list_sum_mul]
      calc ((fL p.2.1).map fun r => (l2Norm fun V => Dt B' Wt s r f X V) * (c⁻¹ ^ 3 *
            (sigmaLoc γ c (B'.Ubar X) (fun V => Dt B' Wt s p.2.2 g X V) *
              sigmaLoc γ c (B'.Ubar X) h))).sum
          ≤ (fL p.2.1).length * RS := list_sum_le_length_mul _ fun r hr => by
            have := hone r hr; linarith [this]
        _ ≤ 4 ^ n * RS := by
            gcongr
            have := length_fL_le p.2.1
            have h4 : 4 ^ p.2.1.length ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) l2
            exact_mod_cast this.trans h4
    calc K d * |d.1| * c⁻¹ ^ 3 *
          ((fL p.2.1).map fun r => l2Norm fun V => Dt B' Wt s r f X V).sum *
          sigmaLoc γ c (B'.Ubar X) (fun V => Dt B' Wt s p.2.2 g X V) *
          sigmaLoc γ c (B'.Ubar X) h
        = (K d * |d.1|) * (c⁻¹ ^ 3 *
          ((fL p.2.1).map fun r => l2Norm fun V => Dt B' Wt s r f X V).sum *
          sigmaLoc γ c (B'.Ubar X) (fun V => Dt B' Wt s p.2.2 g X V) *
          sigmaLoc γ c (B'.Ubar X) h) := by ring
      _ ≤ (K d * |d.1|) * (4 ^ n * RS) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg (hK0 d) (abs_nonneg _))
      _ = _ := by ring
  have hrest : ∀ d, Integrable (fun V => R d V * h V) ∧
      |∫ V, R d V * h V| ≤ K' d * |d.1| * 4 ^ n * RS := by
    intro d
    obtain ⟨hi, hb⟩ := hK' d B' hB' s hs X f g hf hg d.1 h hh
    refine ⟨hi, hb.trans ?_⟩
    have hone : ∀ r ∈ FL d, c⁻¹ ^ 3 * l2Norm (fun V => Dt B' Wt s r f X V) *
        sigmaLoc γ c (B'.Ubar X) (g X) * sigmaLoc γ c (B'.Ubar X) h ≤ RS := by
      intro r hr
      obtain ⟨hm1, hm2⟩ := mem_S_left_rest α β (hFL d r hr)
      have e1 : (fun V => Dt B' Wt s r f X V) = B'.Dab Wt s (aX r) (aV r) f X :=
        funext fun V => Dt_eq_Dab B' Wt s hf.1 r X V
      rw [e1, ← Dab_zero Wt B' s g X, hRSdef]
      have key := Finset.single_le_sum hF0 (Finset.mem_filter.2 ⟨hm1, hm2⟩)
      exact key
    have hsum : c⁻¹ ^ 3 * ((FL d).map fun r => l2Norm fun V => Dt B' Wt s r f X V).sum *
        sigmaLoc γ c (B'.Ubar X) (g X) * sigmaLoc γ c (B'.Ubar X) h ≤ 4 ^ n * RS := by
      rw [mul_comm (c⁻¹ ^ 3), mul_assoc, mul_assoc, list_sum_mul]
      calc ((FL d).map fun r => (l2Norm fun V => Dt B' Wt s r f X V) * (c⁻¹ ^ 3 *
            (sigmaLoc γ c (B'.Ubar X) (g X) * sigmaLoc γ c (B'.Ubar X) h))).sum
          ≤ (FL d).length * RS := list_sum_le_length_mul _ fun r hr => by
            have := hone r hr; linarith [this]
        _ ≤ 4 ^ n * RS := by gcongr; exact_mod_cast hFLl d
    calc K' d * |d.1| * c⁻¹ ^ 3 *
          ((FL d).map fun r => l2Norm fun V => Dt B' Wt s r f X V).sum *
          sigmaLoc γ c (B'.Ubar X) (g X) * sigmaLoc γ c (B'.Ubar X) h
        = (K' d * |d.1|) * (c⁻¹ ^ 3 *
          ((FL d).map fun r => l2Norm fun V => Dt B' Wt s r f X V).sum *
          sigmaLoc γ c (B'.Ubar X) (g X) * sigmaLoc γ c (B'.Ubar X) h) := by ring
      _ ≤ (K' d * |d.1|) * (4 ^ n * RS) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg (hK'0 d) (abs_nonneg _))
      _ = _ := by ring
  -- summing up
  have e : ∀ V, (B'.Dab Wt s α β (B'.nonlinColl (landau γ hγ hc ht) s f g) X V -
      B'.nonlinColl (landau γ hγ hc ht) s (B'.Dab Wt s α β f) g X V) * h V =
      (Dl.map fun d => (CI.map fun p => CT Wt γ B' s d f g p X V * h V).sum +
        R d V * h V).sum := fun V => by
    rw [hId, list_sum_mul]
    refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
    rw [add_mul, list_sum_mul]
  simp_rw [e]
  have hint1 : ∀ d ∈ Dl, Integrable fun V =>
      (CI.map fun p => CT Wt γ B' s d f g p X V * h V).sum + R d V * h V :=
    fun d _ => (integral_list_sum CI fun p hp => (hterm d p hp).1).1.add (hrest d).1
  refine (abs_integral_list_sum_le Dl hint1).trans ?_
  have hCIn : (CI.length : ℝ) ≤ 4 ^ n := by
    have := hCIlen; rw [hn] at this; exact_mod_cast this
  calc (Dl.map fun d => |∫ V, (CI.map fun p => CT Wt γ B' s d f g p X V * h V).sum +
        R d V * h V|).sum
      ≤ (Dl.map fun d => 4 ^ n * (K d * |d.1| * 4 ^ n * RS) +
          K' d * |d.1| * 4 ^ n * RS).sum := by
        refine list_sum_le_sum _ fun d _ => ?_
        rw [integral_add (integral_list_sum CI fun p hp => (hterm d p hp).1).1 (hrest d).1]
        refine (abs_add_le _ _).trans (add_le_add ?_ (hrest d).2)
        refine (abs_integral_list_sum_le CI fun p hp => (hterm d p hp).1).trans ?_
        refine (list_sum_le_sum _ fun p hp => (hterm d p hp).2).trans ?_
        refine (list_sum_le_length_mul _ fun p _ => le_rfl).trans ?_
        have := mul_nonneg (mul_nonneg (mul_nonneg (hK0 d) (abs_nonneg d.1))
          (by positivity : (0 : ℝ) ≤ 4 ^ n)) hRS
        exact mul_le_mul_of_nonneg_right hCIn this
    _ ≤ (Dl.map fun d => (K d + K' d) * |d.1| * 4 ^ n * (4 ^ n + 1) * RS).sum := by
        refine list_sum_le_sum _ fun d _ => ?_
        have h1 := mul_nonneg (mul_nonneg (hK0 d) (abs_nonneg d.1)) hRS
        have h2 := mul_nonneg (mul_nonneg (hK'0 d) (abs_nonneg d.1)) hRS
        have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
        nlinarith [mul_nonneg h1 (by positivity : (0 : ℝ) ≤ 4 ^ n),
          mul_nonneg h2 (by positivity : (0 : ℝ) ≤ 4 ^ n),
          mul_nonneg (mul_nonneg h2 (by positivity : (0 : ℝ) ≤ 4 ^ n))
            (by positivity : (0 : ℝ) ≤ 4 ^ n)]
    _ = _ := by
        rw [list_sum_mul, list_sum_mul, list_sum_mul]

end L55

end L55proof

section Commutator

variable (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ) (B : Background)
  (Wt : SpatialWeight)

/-- **BCGJVY Lemma 5.5** (derivatives on `g`): `|⟨D_{α,β}N(f, g) − N(f, D_{α,β}g), h⟩_V| ≲
Σ_{(α₂,β₂) ≺ (α,β)} C̄_s^{−3} ‖D_{α₁,β₁}f‖_{L²} ‖D_{α₂,β₂}g‖_σ ‖h‖_σ`. -/
theorem commutator_nonlinColl_right (α β : MI) {η : ℝ} : ∃ C : ℝ, ∀ B', B.Sibling B' →
    ∀ s, 0 ≤ s → ∀ f g : PhaseFn, IsPhaseRegular η f → IsPhaseRegular η g →
    ∀ (h : Vel 3 → ℝ), IsSchwartzFn h → ∀ X,
      |∫ V, (B'.Dab Wt s α β (B'.nonlinColl (landau γ hγ hc ht) s f g) X V -
          B'.nonlinColl (landau γ hγ hc ht) s f (B'.Dab Wt s α β g) X V) * h V| ≤
        C * ∑ q ∈ (leibnizPairs α β).filter (fun q => q.2 ≠ (α, β)),
          (B'.Cs s X)⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 f X) *
            sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s q.2.1 q.2.2 g X) *
            sigmaLoc γ (B'.Cs s X) (B'.Ubar X) h := by
  obtain ⟨C, hC⟩ := L55.comm_right_core Wt hγ hc ht B α β
  exact ⟨C, fun B' hB' s hs f g hf hg h hh X => hC B' hB' s hs f g
    (L55.locDecay_of_phaseRegular hf) (L55.locDecay_of_phaseRegular hg) h hh X⟩

/-- **BCGJVY Lemma 5.5** (derivatives on `f`): the same with `N(D_{α,β}f, g)` and
`(α₁, β₁) ≺ (α, β)`. -/
theorem commutator_nonlinColl_left (α β : MI) {η : ℝ} : ∃ C : ℝ, ∀ B', B.Sibling B' →
    ∀ s, 0 ≤ s → ∀ f g : PhaseFn, IsPhaseRegular η f → IsPhaseRegular η g →
    ∀ (h : Vel 3 → ℝ), IsSchwartzFn h → ∀ X,
      |∫ V, (B'.Dab Wt s α β (B'.nonlinColl (landau γ hγ hc ht) s f g) X V -
          B'.nonlinColl (landau γ hγ hc ht) s (B'.Dab Wt s α β f) g X V) * h V| ≤
        C * ∑ q ∈ (leibnizPairs α β).filter (fun q => q.1 ≠ (α, β)),
          (B'.Cs s X)⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 f X) *
            sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s q.2.1 q.2.2 g X) *
            sigmaLoc γ (B'.Cs s X) (B'.Ubar X) h := by
  obtain ⟨C, hC⟩ := L55.comm_left_core Wt hγ hc ht B α β
  exact ⟨C, fun B' hB' s hs f g hf hg h hh X => hC B' hB' s hs f g
    (L55.locDecay_of_phaseRegular hf) (L55.locDecay_of_phaseRegular hg) h hh X⟩

end Commutator

end KineticTheory.Landau.Implosion
