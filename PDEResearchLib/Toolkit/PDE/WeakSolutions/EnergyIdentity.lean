import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.Calculus
import PDEResearchLib.Toolkit.PDE.WeakSolutions.Transfer

/-!
# Energy identities for quantities derived from a weak solution

A priori estimates differentiate energies such as `E(t) = Σₖ cₖ ‖Pₖ u(t)‖²` (sums over derivatives,
moments, weighted pieces) in time. For a weak solution `u' = w` in the dual of a Gelfand triple and
operators `Pₖ` compatible with the triples (`GelfandTriple.MemW.map`), this file shows that `E`
evaluated on the Lions–Magenes representatives is absolutely continuous with
`E(t) - E(s) = ∫ₛᵗ Σₖ 2 cₖ ⟨Pₖ♯ w, Pₖ u⟩`: the computation of the smooth case.

## Main results

* `GelfandTriple.MemW.sum_norm_continuousRep_map_sq_sub_eq`: the energy identity for a finite
  weighted sum of squared norms of compatible images of `u`.
* `GelfandTriple.MemW.absolutelyContinuousOnInterval_sum_norm_sq_map`: such an energy is
  absolutely continuous on `[a, b]`.
* `GelfandTriple.MemW.intervalIntegrable_cross`: the cross pairing `⟨w₁, u₂⟩ + ⟨w₂, u₁⟩` of two
  weak solutions is integrable.
* `GelfandTriple.MemW.energy_sub_eq`: the energy identity with interaction terms
  `Σₖ cₖ ‖Pₖ ũ‖² + Σₗ dₗ ⟪Qₗ ũ, Rₗ ũ⟫` (e.g. macro–micro interaction functionals).
* `TimeDependent.finsetSum_sub_eq_intervalIntegral`: energy identities add up, which assembles
  energies whose terms live in different triples.

## Implementation notes

All images in one identity lie in one target triple `G₂` (enough for Sobolev scales and moment
families); energies mixing different target spaces are assembled with
`TimeDependent.finsetSum_sub_eq_intervalIntegral`. Interaction terms are inner products of two
images in the target pivot space; a general bounded bilinear form `B(x, y) = ⟪x, K y⟫` reduces to
this with `R` replaced by `K ∘ R`.

## References

* J.-L. Lions, E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. I,
  Springer 1972, Ch. 1 §2–3.
* R. Temam, *Navier–Stokes Equations*, North-Holland 1977, Ch. III, Lemma 1.2.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace PDEResLib

namespace GelfandTriple

variable {V₁ H₁ V₂ H₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [CompleteSpace V₂]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {G₁ : GelfandTriple V₁ H₁} {G₂ : GelfandTriple V₂ H₂}
  {a b : ℝ} {p q : ℝ≥0∞} [p.HolderConjugate q] {u : ℝ → V₁} {w : ℝ → StrongDual ℝ V₁}
  {ι : Type*} (s : Finset ι) (c : ι → ℝ) (P : ι → V₁ →L[ℝ] V₂)
  (Ps : ι → StrongDual ℝ V₁ →L[ℝ] StrongDual ℝ V₂)

/-- **Energy identity for a weighted sum of compatible images**: for `u' = w` in `V₁'` and
compatible pairs `(Pₖ, Pₖ♯)`, `E(t) = Σₖ cₖ ‖ũₖ(t)‖²` with `ũₖ` the Lions–Magenes representative
of `Pₖ ∘ u` satisfies `E(t) - E(s) = ∫ₛᵗ Σₖ cₖ · 2 ⟨Pₖ♯ w, Pₖ u⟩` for `s, t ∈ [a, b]`. -/
theorem MemW.sum_norm_continuousRep_map_sq_sub_eq (hab : a < b) (hW : G₁.MemW a b p q u w)
    (hP : ∀ k x, Ps k (G₁.jι x) = G₂.jι (P k x)) {s₀ t₀ : ℝ} (hs : s₀ ∈ Icc a b)
    (ht : t₀ ∈ Icc a b) :
    ∑ k ∈ s, c k * ‖G₂.continuousRep a b (fun τ => P k (u τ)) t₀‖ ^ 2 -
        ∑ k ∈ s, c k * ‖G₂.continuousRep a b (fun τ => P k (u τ)) s₀‖ ^ 2 =
      ∫ τ in s₀..t₀, ∑ k ∈ s, c k * (2 * Ps k (w τ) (P k (u τ))) := by
  have hk (k : ι) := hW.map (P k) (Ps k) (hP k)
  rw [← Finset.sum_sub_distrib, intervalIntegral.integral_finsetSum fun k _ =>
    ((hk k).intervalIntegrable_apply hs ht).const_mul 2 |>.const_mul (c k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, (hk k).norm_continuousRep_sq_sub_eq hab hs ht]
  simp only [intervalIntegral.integral_const_mul]

/-- **The energy of compatible images is absolutely continuous**: `t ↦ Σₖ cₖ ‖ũₖ(t)‖²` is
absolutely continuous on `[a, b]`. -/
theorem MemW.absolutelyContinuousOnInterval_sum_norm_sq_map (hab : a < b)
    (hW : G₁.MemW a b p q u w) (hP : ∀ k x, Ps k (G₁.jι x) = G₂.jι (P k x)) :
    AbsolutelyContinuousOnInterval
      (fun t => ∑ k ∈ s, c k * ‖G₂.continuousRep a b (fun τ => P k (u τ)) t‖ ^ 2) a b := by
  refine TimeDependent.absolutelyContinuousOnInterval_of_sub_eq_integral hab.le
    (p := fun τ => ∑ k ∈ s, c k * (2 * Ps k (w τ) (P k (u τ)))) ?_
    fun _ hs _ ht => hW.sum_norm_continuousRep_map_sq_sub_eq s c P Ps hab hP hs ht
  exact integrable_finsetSum _ fun k _ =>
    ((hW.map (P k) (Ps k) (hP k)).integrableOn_apply.const_mul 2).const_mul (c k)

/-! ### Interaction terms -/

section Interaction

variable {κ : Type*} (s' : Finset κ) (d : κ → ℝ) (Q R : κ → V₁ →L[ℝ] V₂)
  (Qs Rs : κ → StrongDual ℝ V₁ →L[ℝ] StrongDual ℝ V₂)

omit [p.HolderConjugate q] in
/-- The cross pairing `⟨w₁, u₂⟩ + ⟨w₂, u₁⟩` of two weak solutions on the same triple is
interval integrable on `[s, t] ⊆ [a, b]` (by polarization). -/
theorem MemW.intervalIntegrable_cross [p.HolderConjugate q] {u₁ u₂ : ℝ → V₂}
    {w₁ w₂ : ℝ → StrongDual ℝ V₂} (h₁ : G₂.MemW a b p q u₁ w₁) (h₂ : G₂.MemW a b p q u₂ w₂)
    {s₀ t₀ : ℝ} (hs : s₀ ∈ Icc a b) (ht : t₀ ∈ Icc a b) :
    IntervalIntegrable (fun τ => w₁ τ (u₂ τ) + w₂ τ (u₁ τ)) volume s₀ t₀ := by
  have hA := (h₁.add h₂).intervalIntegrable_apply hs ht
  have hS := (h₁.sub h₂).intervalIntegrable_apply hs ht
  refine ((hA.sub hS).const_mul (1 / 2)).congr fun τ _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply, map_add, map_sub, add_apply, sub_apply]
  ring

/-- **Energy identity with interaction terms**: for compatible pairs `(Pₖ, Pₖ♯)`, `(Qₗ, Qₗ♯)`,
`(Rₗ, Rₗ♯)` into one target triple, the energy
`E(t) = Σₖ cₖ ‖P̃ₖ(t)‖² + Σₗ dₗ ⟪Q̃ₗ(t), R̃ₗ(t)⟫` (Lions–Magenes representatives of the images)
satisfies `E(t) - E(s) = ∫ₛᵗ (Σₖ cₖ · 2 ⟨Pₖ♯ w, Pₖ u⟩ + Σₗ dₗ (⟨Qₗ♯ w, Rₗ u⟩ + ⟨Rₗ♯ w, Qₗ u⟩))`. -/
theorem MemW.energy_sub_eq (hab : a < b) (hW : G₁.MemW a b p q u w)
    (hP : ∀ k x, Ps k (G₁.jι x) = G₂.jι (P k x)) (hQ : ∀ l x, Qs l (G₁.jι x) = G₂.jι (Q l x))
    (hR : ∀ l x, Rs l (G₁.jι x) = G₂.jι (R l x)) {s₀ t₀ : ℝ} (hs : s₀ ∈ Icc a b)
    (ht : t₀ ∈ Icc a b) :
    (∑ k ∈ s, c k * ‖G₂.continuousRep a b (fun τ => P k (u τ)) t₀‖ ^ 2 +
        ∑ l ∈ s', d l * inner ℝ (G₂.continuousRep a b (fun τ => Q l (u τ)) t₀)
          (G₂.continuousRep a b (fun τ => R l (u τ)) t₀)) -
      (∑ k ∈ s, c k * ‖G₂.continuousRep a b (fun τ => P k (u τ)) s₀‖ ^ 2 +
        ∑ l ∈ s', d l * inner ℝ (G₂.continuousRep a b (fun τ => Q l (u τ)) s₀)
          (G₂.continuousRep a b (fun τ => R l (u τ)) s₀)) =
      ∫ τ in s₀..t₀, (∑ k ∈ s, c k * (2 * Ps k (w τ) (P k (u τ))) +
        ∑ l ∈ s', d l * (Qs l (w τ) (R l (u τ)) + Rs l (w τ) (Q l (u τ)))) := by
  have hQl (l : κ) := hW.map (Q l) (Qs l) (hQ l)
  have hRl (l : κ) := hW.map (R l) (Rs l) (hR l)
  have hPk (k : ι) := hW.map (P k) (Ps k) (hP k)
  have hq : IntervalIntegrable (fun τ => ∑ k ∈ s, c k * (2 * Ps k (w τ) (P k (u τ))))
      volume s₀ t₀ := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum s fun k _ =>
      (((hPk k).intervalIntegrable_apply hs ht).const_mul 2).const_mul (c k)
  have hi : IntervalIntegrable
      (fun τ => ∑ l ∈ s', d l * (Qs l (w τ) (R l (u τ)) + Rs l (w τ) (Q l (u τ))))
      volume s₀ t₀ := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum s' fun l _ =>
      ((hQl l).intervalIntegrable_cross (hRl l) hs ht).const_mul (d l)
  rw [intervalIntegral.integral_add hq hi, add_sub_add_comm,
    hW.sum_norm_continuousRep_map_sq_sub_eq s c P Ps hab hP hs ht, ← Finset.sum_sub_distrib,
    intervalIntegral.integral_finsetSum fun l _ =>
      ((hQl l).intervalIntegrable_cross (hRl l) hs ht).const_mul (d l)]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_sub, (hQl l).inner_continuousRep_eq hab (hRl l) hs ht, add_sub_cancel_left,
    intervalIntegral.integral_const_mul]

end Interaction

end GelfandTriple

/-! ### Energies over several target spaces -/

namespace TimeDependent

/-- **Energies are additive**: if each `Fₖ` satisfies `Fₖ t - Fₖ s = ∫ₛᵗ fₖ` on `[a, b]` with
`fₖ ∈ L¹(a, b)`, then so does `Σₖ Fₖ`, with density `Σₖ fₖ`, and the sum is absolutely
continuous. Energies whose terms live in different Gelfand triples are assembled this way from the
single-triple identities. -/
theorem finsetSum_sub_eq_intervalIntegral {ι : Type*} (s : Finset ι) {a b : ℝ}
    {F f : ι → ℝ → ℝ} (hf : ∀ k ∈ s, IntegrableOn (f k) (Ioo a b))
    (hF : ∀ k ∈ s, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, F k y - F k x = ∫ τ in x..y, f k τ)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ∑ k ∈ s, F k y - ∑ k ∈ s, F k x = ∫ τ in x..y, ∑ k ∈ s, f k τ := by
  rw [← Finset.sum_sub_distrib, intervalIntegral.integral_finsetSum fun k hk =>
    ((show IntegrableOn (f k) (Icc a b) by
      rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]; exact hf k hk).mono_set
        (uIcc_subset_Icc hx hy)).intervalIntegrable]
  exact Finset.sum_congr rfl fun k hk => hF k hk x hx y hy

end TimeDependent

end PDEResLib
