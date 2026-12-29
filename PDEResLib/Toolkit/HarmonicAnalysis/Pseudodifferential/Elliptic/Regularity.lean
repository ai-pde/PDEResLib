import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Boundedness.Localization
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Elliptic.Parametrix

/-!
# Elliptic regularity

Let `P = Op(a)` be an elliptic pseudodifferential operator of order `m`. If `u ∈ H^t` for some real
`t` and `P u ∈ H^s`, then `u ∈ H^{s+m}`, and
`‖u‖_{H^{s+m}} ≤ C (‖P u‖_{H^s} + ‖u‖_{H^t})`.

## Main results

* `IsSmoothingSymbol.memSobolev`: operators with smoothing symbols map every Sobolev space to every
  other.
* `IsElliptic.memSobolev`: **elliptic regularity**.
* `IsElliptic.exists_norm_le`: **the elliptic estimate**.
* `IsElliptic.memSobolev_iff`: for `u ∈ H^t` we have `u ∈ H^{s+m}` if and only if `P u ∈ H^s`.
* `IsElliptic.memSobolev_localized`: **local elliptic regularity**: if `u ∈ H^t` for some `t` and
  `χ P u ∈ H^s`, where `χ = 1` near the support of `φ`, then `φ u ∈ H^{s+m}`.

## Implementation notes

With the left parametrix `Q` we have `u = Q P u − K u`, where the symbol of `K` is smoothing.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Section 18.1.
-/

open TemperedDistribution
open scoped SchwartzMap Topology

noncomputable section

namespace PDEResLib

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
  {m s t : ℝ} {a : E × E → F →L[ℂ] G}

/-- Operators with smoothing symbols map every Sobolev space to every other. -/
theorem IsSmoothingSymbol.memSobolev (ha : IsSmoothingSymbol a) {u : 𝓢'(E, F)}
    (hu : MemSobolev t 2 u) : MemSobolev s 2 (pseudodiffOpDistrib a u) := by
  simpa using (ha (t - s)).memSobolev hu

/-- A distribution in terms of its image under an elliptic operator: `u = Q P u − K u`. -/
private theorem IsElliptic.exists_eq_sub (h : IsElliptic m a) (ha : IsSymbol 1 0 m a) :
    ∃ (b : E × E → G →L[ℂ] F) (k : E × E → F →L[ℂ] F), IsSymbol 1 0 (-m) b ∧ IsSmoothingSymbol k ∧
      ∀ u : 𝓢'(E, F),
        u = pseudodiffOpDistrib b (pseudodiffOpDistrib a u) - pseudodiffOpDistrib k u := by
  obtain ⟨b, hb, hk⟩ := h.exists_leftParametrix ha
  refine ⟨b, _, hb, hk, fun u ↦ ?_⟩
  have h0 : IsSymbol 1 0 0 (symbolComp b a) := by simpa using hb.symbolComp ha
  rw [pseudodiffOpDistrib_sub h0 (isSymbol_const _), pseudodiffOpDistrib_id,
    ← pseudodiffOpDistrib_comp hb ha]
  exact (sub_sub_cancel _ _).symm

/-- **The elliptic estimate**: if `u ∈ H^t` and `P u ∈ H^s` for an elliptic operator `P` of order
`m`, then `u ∈ H^{s+m}` and `‖u‖_{H^{s+m}} ≤ C (‖P u‖_{H^s} + ‖u‖_{H^t})`. -/
theorem IsElliptic.exists_norm_le (h : IsElliptic m a) (ha : IsSymbol 1 0 m a) (s t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : 𝓢'(E, F)) (hu : MemSobolev t 2 u)
      (hPu : MemSobolev s 2 (pseudodiffOpDistrib a u)), ∃ hu' : MemSobolev (s + m) 2 u,
        ‖BesselPotentialSpace.ofMemSobolev hu'‖
          ≤ C * (‖BesselPotentialSpace.ofMemSobolev hPu‖
            + ‖BesselPotentialSpace.ofMemSobolev hu‖) := by
  obtain ⟨b, k, hb, hk, hbk⟩ := h.exists_eq_sub ha
  obtain ⟨C₁, hC₁0, hC₁⟩ := hb.exists_norm_pseudodiffOpDistrib_le (s := s) (t := s + m)
    (by rw [sub_neg_eq_add])
  obtain ⟨C₂, hC₂0, hC₂⟩ := (hk (t - (s + m))).exists_norm_pseudodiffOpDistrib_le (s := t)
    (t := s + m) (by rw [sub_sub_cancel])
  refine ⟨max C₁ C₂, hC₁0.trans (le_max_left _ _), fun u hu hPu ↦ ?_⟩
  obtain ⟨h1, h1'⟩ := hC₁ _ hPu
  obtain ⟨h2, h2'⟩ := hC₂ u hu
  have hu' : MemSobolev (s + m) 2 u := (hbk u).symm ▸ h1.sub h2
  refine ⟨hu', ?_⟩
  have h3 : BesselPotentialSpace.ofMemSobolev hu' = BesselPotentialSpace.ofMemSobolev h1
      + (-1 : ℂ) • BesselPotentialSpace.ofMemSobolev h2 := by
    refine BesselPotentialSpace.ext ?_
    change u = pseudodiffOpDistrib b (pseudodiffOpDistrib a u)
      + (-1 : ℂ) • pseudodiffOpDistrib k u
    rw [neg_smul, one_smul, ← sub_eq_add_neg]
    exact hbk u
  have hn1 := norm_nonneg (BesselPotentialSpace.ofMemSobolev hPu)
  have hn2 := norm_nonneg (BesselPotentialSpace.ofMemSobolev hu)
  rw [h3, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact h1'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn1)
  · rw [norm_smul, norm_neg, norm_one, one_mul]
    exact h2'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn2)

/-- **Elliptic regularity**: if `u ∈ H^t` for some `t` and `P u ∈ H^s` for an elliptic operator `P`
of order `m`, then `u ∈ H^{s+m}`. -/
theorem IsElliptic.memSobolev (h : IsElliptic m a) (ha : IsSymbol 1 0 m a) {u : 𝓢'(E, F)}
    (hu : MemSobolev t 2 u) (hPu : MemSobolev s 2 (pseudodiffOpDistrib a u)) :
    MemSobolev (s + m) 2 u := by
  obtain ⟨C, -, hC⟩ := h.exists_norm_le ha s t
  exact (hC u hu hPu).choose

/-- For `u ∈ H^t` and an elliptic operator `P` of order `m` we have `u ∈ H^{s+m}` if and only if
`P u ∈ H^s`. -/
theorem IsElliptic.memSobolev_iff (h : IsElliptic m a) (ha : IsSymbol 1 0 m a) {u : 𝓢'(E, F)}
    (hu : MemSobolev t 2 u) :
    MemSobolev (s + m) 2 u ↔ MemSobolev s 2 (pseudodiffOpDistrib a u) :=
  ⟨fun hu' ↦ by simpa using ha.memSobolev hu', h.memSobolev ha hu⟩

/-- **Local elliptic regularity**: let `u ∈ H^t` for some `t`, and let `χ = 1` near every point
where `φ ≠ 0`. If `χ P u ∈ H^s` for an elliptic operator `P` of order `m`, then `φ u ∈ H^{s+m}`. -/
theorem IsElliptic.memSobolev_localized (h : IsElliptic m a) (ha : IsSymbol 1 0 m a)
    {φ χ : E → ℂ} (hφ : HasBoundedDerivatives φ) (hχ : HasBoundedDerivatives χ)
    (hφχ : ∀ x, φ x = 0 ∨ χ =ᶠ[𝓝 x] fun _ ↦ 1) {u : 𝓢'(E, F)} (hu : MemSobolev t 2 u)
    (hPu : MemSobolev s 2 (smulLeftCLM G χ (pseudodiffOpDistrib a u))) :
    MemSobolev (s + m) 2 (smulLeftCLM F φ u) := by
  obtain ⟨b, k, hb, hk, hbk⟩ := h.exists_eq_sub ha
  rw [hbk u, map_sub]
  refine MemSobolev.sub ?_ (hφ.memSobolev_smulLeftCLM (hk.memSobolev hu))
  simpa using hb.memSobolev_localized hφ hχ hφχ (ha.memSobolev hu) hPu

end PDEResLib
