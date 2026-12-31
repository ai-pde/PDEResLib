import Mathlib.Analysis.InnerProductSpace.Continuous
import PDEResLib.OptimalTransport.CyclicalMonotone

/-!
# Rockafellar's theorem: cyclically monotone sets are subdifferentials of convex functions

On a real inner product space `V`, a set `Γ ⊆ V × V` is **cyclically monotone**
(`OptimalTransport.IsCyclicallyMonotone Γ`) if it is `c`-cyclically monotone for the cost
`c(x, y) = −⟪x, y⟫`, i.e. (`isCyclicallyMonotone_iff`)

  `∑ᵢ ⟪yᵢ, xᵢ₊₁ − xᵢ⟫ ≤ 0`   around every cycle `(x_0, y_0), …, (x_n, y_n) ∈ Γ`.

For the quadratic cost this is the same as `c`-cyclical monotonicity
(`isCCyclicallyMonotone_sq_iff`: `‖x − y‖²` and `−2⟪x, y⟫` differ by `‖x‖² + ‖y‖²`, whose cyclic
sums cancel).

**Rockafellar's theorem** (`isCyclicallyMonotone_iff_exists_potential`): `Γ` is cyclically
monotone iff there is a lower semicontinuous `φ : V → EReal`, never `⊥`, convex on its domain
`{φ ≠ ⊤}`, which is finite on the first projection of `Γ` and has `Γ` inside its
subdifferential:

  `φ(x) + ⟪y, w − x⟫ ≤ φ(w)`   for all `(x, y) ∈ Γ`, `w ∈ V`.

The potential is Rockafellar's chain supremum (`potential Γ p`), for a base point `p ∈ Γ`:

  `φ(w) = sup ⟪yₙ, w − xₙ⟫ + ∑_{i<n} ⟪yᵢ, xᵢ₊₁ − xᵢ⟫`,

over chains `p = (x_0, y_0), …, (x_n, y_n)` in `Γ` (`chainVal`). It is a supremum of continuous
affine functions, hence convex and lower semicontinuous. Appending `(x, y) ∈ Γ` to a chain gives
the subgradient inequality (`chainVal_snoc`). Cyclic monotonicity gives `φ(p.1) ≤ 0`
(`chainVal_cycle`), hence finiteness on `Γ`.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace OptimalTransport

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `Γ` is **cyclically monotone**: `c`-cyclically monotone for `c(x, y) = −⟪x, y⟫`. -/
def IsCyclicallyMonotone (Γ : Set (V × V)) : Prop :=
  IsCCyclicallyMonotone (fun z : V × V ↦ -⟪z.1, z.2⟫) Γ

/-- Cyclical monotonicity in terms of closed chains of points. -/
theorem isCyclicallyMonotone_iff {Γ : Set (V × V)} :
    IsCyclicallyMonotone Γ ↔ ∀ (n : ℕ) (z : Fin (n + 1) → V × V), (∀ i, z i ∈ Γ) →
      ∑ i, ⟪(z i).2, (z (i + 1)).1 - (z i).1⟫ ≤ 0 := by
  refine forall_congr' fun n ↦ forall_congr' fun z ↦ imp_congr_right fun _ ↦ ?_
  simp only [inner_sub_right, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    real_inner_comm (z _).2]
  constructor <;> intro h <;> linarith

/-- For the quadratic cost, `c`-cyclical monotonicity is cyclical monotonicity. -/
theorem isCCyclicallyMonotone_sq_iff {Γ : Set (V × V)} :
    IsCCyclicallyMonotone (fun z : V × V ↦ ‖z.1 - z.2‖ ^ 2) Γ ↔ IsCyclicallyMonotone Γ := by
  refine forall_congr' fun n ↦ forall_congr' fun z ↦ imp_congr_right fun _ ↦ ?_
  have hshift : ∑ i, ‖(z (i + 1)).1‖ ^ 2 = ∑ i, ‖(z i).1‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i ↦ rfl
  simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_neg_distrib, hshift]
  constructor <;> intro h <;> nlinarith

/-! ### Chains -/

/-- The value at `w` of the chain `z 0, …, z n`:
`⟪yₙ, w − xₙ⟫ + ∑_{i<n} ⟪yᵢ, xᵢ₊₁ − xᵢ⟫`. -/
def chainVal {n : ℕ} (z : Fin (n + 1) → V × V) (w : V) : ℝ :=
  ∑ i : Fin n, ⟪(z i.castSucc).2, (z i.succ).1 - (z i.castSucc).1⟫ +
    ⟪(z (Fin.last n)).2, w - (z (Fin.last n)).1⟫

/-- Closing a chain at its starting point gives the cyclic sum. -/
theorem chainVal_cycle {n : ℕ} (z : Fin (n + 1) → V × V) :
    chainVal z (z 0).1 = ∑ i, ⟪(z i).2, (z (i + 1)).1 - (z i).1⟫ := by
  rw [Fin.sum_univ_castSucc, chainVal, Fin.last_add_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.coeSucc_eq_succ]

/-- Appending a point `q` to a chain. -/
theorem chainVal_snoc {n : ℕ} (z : Fin (n + 1) → V × V) (q : V × V) (w : V) :
    chainVal (Fin.snoc z q : Fin (n + 2) → V × V) w = chainVal z q.1 + ⟪q.2, w - q.1⟫ := by
  simp only [chainVal, Fin.sum_univ_castSucc (n := n), Fin.snoc_castSucc, Fin.succ_castSucc,
    Fin.succ_last, Fin.snoc_last]

/-- The chain value is affine in `w`. -/
theorem chainVal_eq {n : ℕ} (z : Fin (n + 1) → V × V) (w : V) :
    chainVal z w = chainVal z 0 + ⟪(z (Fin.last n)).2, w⟫ := by
  simp only [chainVal, inner_sub_right, zero_sub, inner_neg_right]
  ring

/-- The value of a chain depends continuously on its end point. -/
theorem continuous_chainVal {n : ℕ} (z : Fin (n + 1) → V × V) : Continuous (chainVal z) := by
  have h : chainVal z = fun w ↦ chainVal z 0 + ⟪(z (Fin.last n)).2, w⟫ :=
    funext (chainVal_eq z)
  rw [h]
  exact continuous_const.add (continuous_const.inner continuous_id)

/-- The value of a chain is affine in its end point. -/
theorem chainVal_combo {n : ℕ} (z : Fin (n + 1) → V × V) (x y : V) {a b : ℝ}
    (hab : a + b = 1) : chainVal z (a • x + b • y) = a * chainVal z x + b * chainVal z y := by
  rw [chainVal_eq, chainVal_eq z x, chainVal_eq z y, inner_add_right, inner_smul_right,
    inner_smul_right]
  have : chainVal z 0 = a * chainVal z 0 + b * chainVal z 0 := by rw [← add_mul, hab, one_mul]
  linarith

/-! ### Rockafellar's potential -/

/-- **Rockafellar's potential** with base point `p`: the supremum of the chain values over all
chains in `Γ` starting at `p`. -/
def potential (Γ : Set (V × V)) (p : V × V) (w : V) : EReal :=
  ⨆ (n : ℕ) (z : Fin (n + 1) → V × V) (_ : z 0 = p ∧ ∀ i, z i ∈ Γ), (chainVal z w : EReal)

variable {Γ : Set (V × V)} {p : V × V}

/-- The value of a chain in `Γ` that starts at `p` is at most the potential. -/
theorem chainVal_le_potential {n : ℕ} {z : Fin (n + 1) → V × V} (h0 : z 0 = p)
    (hz : ∀ i, z i ∈ Γ) (w : V) : (chainVal z w : EReal) ≤ potential Γ p w :=
  le_iSup_of_le n (le_iSup_of_le z (le_iSup_of_le ⟨h0, hz⟩ le_rfl))

/-- The one-point chain: `⟪p.2, w − p.1⟫ ≤ φ(w)`. -/
theorem inner_le_potential (hp : p ∈ Γ) (w : V) : (⟪p.2, w - p.1⟫ : EReal) ≤ potential Γ p w := by
  have h := chainVal_le_potential (z := fun _ : Fin 1 ↦ p) rfl (fun _ ↦ hp) w
  simpa [chainVal] using h

/-- The potential never takes the value `-∞`. -/
theorem potential_ne_bot (hp : p ∈ Γ) (w : V) : potential Γ p w ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (inner_le_potential hp w)

/-- The potential is lower semicontinuous. -/
theorem lowerSemicontinuous_potential : LowerSemicontinuous (potential Γ p) := by
  refine lowerSemicontinuous_iSup fun n ↦ lowerSemicontinuous_iSup fun z ↦
    lowerSemicontinuous_iSup fun _ ↦ ?_
  exact (continuous_coe_real_ereal.comp (continuous_chainVal z)).lowerSemicontinuous

/-- Cyclic monotonicity gives `φ(p.1) ≤ 0`. -/
theorem potential_base_le_zero (hΓ : IsCyclicallyMonotone Γ) : potential Γ p p.1 ≤ 0 := by
  refine iSup_le fun n ↦ iSup_le fun z ↦ iSup_le fun ⟨h0, hz⟩ ↦ ?_
  rw [← h0, chainVal_cycle]
  exact EReal.coe_le_coe_iff.mpr (by exact_mod_cast isCyclicallyMonotone_iff.mp hΓ n z hz)

/-- Subtracting and adding a real number does nothing in the extended reals. -/
theorem add_coe_neg_add_coe (a : EReal) (r : ℝ) : a + ((-r : ℝ) : EReal) + (r : EReal) = a := by
  induction a with
  | bot => simp
  | top => simp
  | coe a => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring

/-- **Subgradient inequality**: `φ(x) + ⟪y, w − x⟫ ≤ φ(w)` for `(x, y) ∈ Γ`. -/
theorem potential_add_inner_le (hq : q ∈ Γ) (w : V) :
    potential Γ p q.1 + ⟪q.2, w - q.1⟫ ≤ potential Γ p w := by
  have hle : potential Γ p q.1 ≤ potential Γ p w + ((-⟪q.2, w - q.1⟫ : ℝ) : EReal) := by
    refine iSup_le fun n ↦ iSup_le fun z ↦ iSup_le fun ⟨h0, hz⟩ ↦ ?_
    have hsnoc : (Fin.snoc z q : Fin (n + 2) → V × V) 0 = p := by
      have : (0 : Fin (n + 2)) = Fin.castSucc (0 : Fin (n + 1)) := rfl
      rw [this, Fin.snoc_castSucc, h0]
    have hmem : ∀ i, (Fin.snoc z q : Fin (n + 2) → V × V) i ∈ Γ := fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]; exact hq
      · rw [Fin.snoc_castSucc]; exact hz j
    have h := chainVal_le_potential hsnoc hmem w
    rw [chainVal_snoc] at h
    calc (chainVal z q.1 : EReal)
        = ((chainVal z q.1 + ⟪q.2, w - q.1⟫ : ℝ) : EReal) + ((-⟪q.2, w - q.1⟫ : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; ring
      _ ≤ potential Γ p w + ((-⟪q.2, w - q.1⟫ : ℝ) : EReal) := add_le_add_left h _
  calc potential Γ p q.1 + ⟪q.2, w - q.1⟫
      ≤ potential Γ p w + ((-⟪q.2, w - q.1⟫ : ℝ) : EReal) + (⟪q.2, w - q.1⟫ : EReal) :=
        add_le_add_left hle _
    _ = potential Γ p w := add_coe_neg_add_coe _ _

/-- The potential is finite on the first projection of `Γ`. -/
theorem potential_ne_top (hΓ : IsCyclicallyMonotone Γ) (hq : q ∈ Γ) :
    potential Γ p q.1 ≠ ⊤ := by
  intro htop
  have h := (potential_add_inner_le (p := p) hq p.1).trans (potential_base_le_zero hΓ)
  rw [htop, EReal.top_add_coe] at h
  exact absurd h (by simp)

/-- On its domain the potential is a convex combination bound. -/
theorem potential_combo_le (hp : p ∈ Γ) {x y : V} (hx : potential Γ p x ≠ ⊤)
    (hy : potential Γ p y ≠ ⊤) {a b : ℝ} (hab : a + b = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    potential Γ p (a • x + b • y) ≤
      ((a * (potential Γ p x).toReal + b * (potential Γ p y).toReal : ℝ) : EReal) := by
  refine iSup_le fun n ↦ iSup_le fun z ↦ iSup_le fun ⟨h0, hz⟩ ↦ ?_
  have hxle : chainVal z x ≤ (potential Γ p x).toReal := by
    have h := chainVal_le_potential h0 hz x
    rw [← EReal.coe_toReal hx (potential_ne_bot hp x)] at h
    exact EReal.coe_le_coe_iff.mp h
  have hyle : chainVal z y ≤ (potential Γ p y).toReal := by
    have h := chainVal_le_potential h0 hz y
    rw [← EReal.coe_toReal hy (potential_ne_bot hp y)] at h
    exact EReal.coe_le_coe_iff.mp h
  rw [chainVal_combo z x y hab]
  exact EReal.coe_le_coe_iff.mpr (add_le_add (mul_le_mul_of_nonneg_left hxle ha)
    (mul_le_mul_of_nonneg_left hyle hb))

/-- The potential is convex on the set where it is finite. -/
theorem convexOn_potential (hp : p ∈ Γ) :
    ConvexOn ℝ {w | potential Γ p w ≠ ⊤} (fun w ↦ (potential Γ p w).toReal) := by
  have hdom : Convex ℝ {w | potential Γ p w ≠ ⊤} := by
    intro x hx y hy a b ha hb hab
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (potential_combo_le hp hx hy hab ha hb)
  refine ⟨hdom, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := potential_combo_le hp hx hy hab ha hb
  have hfin : potential Γ p (a • x + b • y) ≠ ⊤ := hdom hx hy ha hb hab
  rw [← EReal.coe_toReal hfin (potential_ne_bot hp _)] at h
  simpa only [smul_eq_mul] using EReal.coe_le_coe_iff.mp h

/-! ### Rockafellar's theorem -/

/-- A set inside the subdifferential of a function (at points where it is finite) is cyclically
monotone. -/
theorem isCyclicallyMonotone_of_subgradient {f : V → ℝ}
    (h : ∀ q ∈ Γ, ∀ q' ∈ Γ, f q.1 + ⟪q.2, q'.1 - q.1⟫ ≤ f q'.1) : IsCyclicallyMonotone Γ := by
  refine isCyclicallyMonotone_iff.mpr fun n z hz ↦ ?_
  have hshift : ∑ i, f (z (i + 1)).1 = ∑ i, f (z i).1 :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i ↦ rfl
  calc ∑ i, ⟪(z i).2, (z (i + 1)).1 - (z i).1⟫ ≤ ∑ i, (f (z (i + 1)).1 - f (z i).1) :=
        Finset.sum_le_sum fun i _ ↦ by linarith [h (z i) (hz i) (z (i + 1)) (hz (i + 1))]
    _ = 0 := by rw [Finset.sum_sub_distrib, hshift, sub_self]

/-- **Rockafellar's theorem.** `Γ ⊆ V × V` is cyclically monotone iff it lies in the
subdifferential of a lower semicontinuous function `φ : V → EReal`, never `⊥`, convex on its
domain and finite on the first projection of `Γ`. -/
theorem isCyclicallyMonotone_iff_exists_potential :
    IsCyclicallyMonotone Γ ↔ ∃ φ : V → EReal, LowerSemicontinuous φ ∧ (∀ w, φ w ≠ ⊥) ∧
      ConvexOn ℝ {w | φ w ≠ ⊤} (fun w ↦ (φ w).toReal) ∧
      ∀ q ∈ Γ, φ q.1 ≠ ⊤ ∧ ∀ w, φ q.1 + ⟪q.2, w - q.1⟫ ≤ φ w := by
  constructor
  · intro hΓ
    rcases Γ.eq_empty_or_nonempty with hempty | ⟨p, hp⟩
    · refine ⟨fun _ ↦ 0, lowerSemicontinuous_const, fun _ ↦ EReal.zero_ne_bot, ?_, ?_⟩
      · simpa using (convexOn_const (0 : ℝ) convex_univ : ConvexOn ℝ univ fun _ : V ↦ (0 : ℝ))
      · intro q hq; rw [hempty] at hq; exact absurd hq (Set.notMem_empty q)
    · exact ⟨potential Γ p, lowerSemicontinuous_potential, potential_ne_bot hp,
        convexOn_potential hp, fun q hq ↦ ⟨potential_ne_top hΓ hq, potential_add_inner_le hq⟩⟩
  · rintro ⟨φ, -, hbot, -, hφ⟩
    refine isCyclicallyMonotone_of_subgradient (f := fun w ↦ (φ w).toReal) fun q hq q' hq' ↦ ?_
    have h := (hφ q hq).2 q'.1
    rw [← EReal.coe_toReal (hφ q hq).1 (hbot _), ← EReal.coe_toReal (hφ q' hq').1 (hbot _),
      ← EReal.coe_add] at h
    exact EReal.coe_le_coe_iff.mp h

end OptimalTransport
