import PDEResearchLib.Toolkit.PDE.WeakSolutions.EnergyIdentity

/-!
# The hypocoercive entropy inequality for weak solutions with a source

Let `u' = w` weakly in the dual of a Gelfand triple `V ⊆ H ⊆ V'` (`GelfandTriple.MemW`), where
`w = 𝒜 u + S` with a generator `𝒜 : V → V'` (in kinetic applications `𝒜 = L - T` in weak form) and
a source `S`. For a compensator `K` compatible with the triple (`K♯ ∘ jι = jι ∘ K`), the modified
entropy

  `E(t) = ½ ‖ũ(t)‖² + ε ⟪K̃u(t), ũ(t)⟫`   (Lions–Magenes representatives)

is absolutely continuous, and the pointwise dissipation inequality of the generator

  `⟨𝒜 x, x⟩ + ε (⟨K♯ 𝒜 x, x⟩ + ⟨𝒜 x, K x⟩) ≤ -D(x)`   for `x ∈ V`

gives the integrated entropy inequality

  `E(t) - E(s) + ∫ₛᵗ D(u) ≤ ∫ₛᵗ (⟨S, u⟩ + ε (⟨K♯ S, u⟩ + ⟨S, K u⟩))`.

In the hypocoercive setting `D(x) = c₁ ‖(1 - P) x‖² + c₂ ‖P x‖²` and `K` is the modified-entropy
compensator `A + K_mac` of `Toolkit/FunctionalAnalysis/Hypocoercivity` (`Dissipation.lean` proves
the dissipation inequality at the operator level); the right side is the pairing
`⟨S, (1 + ε (K + K*)) u⟩` of the source with the entropy multiplier.

## Main results

* `GelfandTriple.MemW.entropy_sub_eq`: the entropy identity `E(t) - E(s) = ∫ₛᵗ (⟨w, u⟩ +
  ε (⟨K♯ w, u⟩ + ⟨w, K u⟩))`;
* `GelfandTriple.MemW.entropy_sub_add_integral_le`: the entropy inequality with a source.

## Implementation notes

The identity is `GelfandTriple.MemW.energy_sub_eq` with one squared norm and one interaction term.
The generator enters only through the pointwise inequality on `V`, so neither linearity of `𝒜` nor
an operator-level identification of `D(𝒜)` is needed.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace PDEResLib

namespace GelfandTriple

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {G : GelfandTriple V H}
  {a b : ℝ} {p q : ℝ≥0∞} [p.HolderConjugate q] {u : ℝ → V} {w : ℝ → StrongDual ℝ V}

/-- **The entropy identity**: for `u' = w` and a compatible pair `(K, K♯)`, the modified entropy
`E = ½ ‖ũ‖² + ε ⟪K̃u, ũ⟫` satisfies `E(t) - E(s) = ∫ₛᵗ (⟨w, u⟩ + ε (⟨K♯ w, u⟩ + ⟨w, K u⟩))`. -/
theorem MemW.entropy_sub_eq (hab : a < b) (hW : G.MemW a b p q u w) (K : V →L[ℝ] V)
    (Ks : StrongDual ℝ V →L[ℝ] StrongDual ℝ V) (hK : ∀ x, Ks (G.jι x) = G.jι (K x)) (ε : ℝ)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (1 / 2 * ‖G.continuousRep a b u t‖ ^ 2 +
        ε * inner ℝ (G.continuousRep a b (fun τ => K (u τ)) t) (G.continuousRep a b u t)) -
      (1 / 2 * ‖G.continuousRep a b u s‖ ^ 2 +
        ε * inner ℝ (G.continuousRep a b (fun τ => K (u τ)) s) (G.continuousRep a b u s)) =
      ∫ τ in s..t, (w τ (u τ) + ε * (Ks (w τ) (u τ) + w τ (K (u τ)))) := by
  have h := hW.energy_sub_eq (s := (Finset.univ : Finset Unit)) (c := fun _ => 1 / 2)
    (P := fun _ => ContinuousLinearMap.id ℝ V) (Ps := fun _ => ContinuousLinearMap.id ℝ _)
    (s' := (Finset.univ : Finset Unit)) (d := fun _ => ε) (Q := fun _ => K)
    (R := fun _ => ContinuousLinearMap.id ℝ V) (Qs := fun _ => Ks)
    (Rs := fun _ => ContinuousLinearMap.id ℝ _) hab (fun _ _ => rfl) (fun _ => hK)
    (fun _ _ => rfl) hs ht
  simp only [Finset.univ_unique, Finset.sum_singleton, ContinuousLinearMap.coe_id', id_eq] at h
  rw [h]
  congr 1
  ext τ
  ring

/-- **The hypocoercive entropy inequality with a source.** Let `u' = w` weakly with
`w = 𝒜 u + S` a.e. on `(a, b)`, `(K, K♯)` a compatible pair and `D : V → ℝ` a dissipation with
`⟨𝒜 x, x⟩ + ε (⟨K♯ 𝒜 x, x⟩ + ⟨𝒜 x, K x⟩) ≤ -D(x)` on `V`. Then for `s ≤ t` in `[a, b]`

  `E(t) - E(s) + ∫ₛᵗ D(u) ≤ ∫ₛᵗ (⟨S, u⟩ + ε (⟨K♯ S, u⟩ + ⟨S, K u⟩))`,

`E = ½ ‖ũ‖² + ε ⟪K̃u, ũ⟫`, provided `D ∘ u` and the source pairing are integrable on `[s, t]`. -/
theorem MemW.entropy_sub_add_integral_le (hab : a < b) (hW : G.MemW a b p q u w) (K : V →L[ℝ] V)
    (Ks : StrongDual ℝ V →L[ℝ] StrongDual ℝ V) (hK : ∀ x, Ks (G.jι x) = G.jι (K x)) (ε : ℝ)
    (𝒜 : V → StrongDual ℝ V) (S : ℝ → StrongDual ℝ V)
    (hw : ∀ᵐ τ ∂volume.restrict (Ioo a b), w τ = 𝒜 (u τ) + S τ) (D : V → ℝ)
    (hdiss : ∀ x, 𝒜 x x + ε * (Ks (𝒜 x) x + 𝒜 x (K x)) ≤ -D x)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hD : IntervalIntegrable (fun τ => D (u τ)) volume s t)
    (hS : IntervalIntegrable (fun τ => S τ (u τ) + ε * (Ks (S τ) (u τ) + S τ (K (u τ)))) volume
      s t) :
    (1 / 2 * ‖G.continuousRep a b u t‖ ^ 2 +
        ε * inner ℝ (G.continuousRep a b (fun τ => K (u τ)) t) (G.continuousRep a b u t)) -
      (1 / 2 * ‖G.continuousRep a b u s‖ ^ 2 +
        ε * inner ℝ (G.continuousRep a b (fun τ => K (u τ)) s) (G.continuousRep a b u s)) +
      ∫ τ in s..t, D (u τ) ≤
      ∫ τ in s..t, (S τ (u τ) + ε * (Ks (S τ) (u τ) + S τ (K (u τ)))) := by
  rw [hW.entropy_sub_eq hab K Ks hK ε hs ht]
  have hF : IntervalIntegrable (fun τ => w τ (u τ) + ε * (Ks (w τ) (u τ) + w τ (K (u τ))))
      volume s t :=
    (hW.intervalIntegrable_apply hs ht).add
      (((hW.map K Ks hK).intervalIntegrable_cross hW hs ht).const_mul ε)
  have hle : ∫ τ in s..t, (w τ (u τ) + ε * (Ks (w τ) (u τ) + w τ (K (u τ)))) ≤
      ∫ τ in s..t, (-D (u τ) + (S τ (u τ) + ε * (Ks (S τ) (u τ) + S τ (K (u τ))))) := by
    refine intervalIntegral.integral_mono_ae_restrict hst hF (hD.neg.add hS) ?_
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have hw' : ∀ᵐ τ ∂volume.restrict (Icc a b), w τ = 𝒜 (u τ) + S τ := by
      rwa [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hw'] with τ hτ
    rw [hτ]
    simp only [_root_.add_apply, _root_.map_add]
    linarith [hdiss (u τ)]
  rw [intervalIntegral.integral_add (f := fun τ => -D (u τ)) hD.neg hS,
    intervalIntegral.integral_neg] at hle
  linarith

end GelfandTriple

end PDEResLib
