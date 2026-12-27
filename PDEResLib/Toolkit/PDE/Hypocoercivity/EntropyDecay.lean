import PDEResLib.Toolkit.PDE.Hypocoercivity.EntropyInequality
import PDEResLib.Toolkit.ODE.Inequalities.GronwallAbsolutelyContinuous

/-!
# Hypocoercive decay with a source

For a weak solution of `u' = 𝒜 u + S` (`GelfandTriple.MemW`) with the modified entropy

  `E(t) = ½ ‖ũ(t)‖² + ε ⟪K̃u(t), ũ(t)⟫`,

the entropy inequality (`MemW.entropy_sub_add_integral_le`) and an **absorption** bound for the
source,

  `⟨S, u⟩ + ε (⟨K♯ S, u⟩ + ⟨S, K u⟩) ≤ D(u) - κ ent(u) + σ`,

give the Duhamel form of hypocoercive decay

  `E(t) ≤ e^{-κ (t - a)} E(a) + ∫ₐᵗ e^{-κ (t - τ)} σ(τ) dτ`.

In applications `D` is the hypocoercive dissipation of the generator, `κ ent ≤ ½ D` comes from the
dissipation lower bound, and the absorption is Young's inequality: for a microscopic source
(`P S = 0`) the pairing `⟨S, u⟩` only sees `(1 - P) u` and is absorbed by the microscopic part of
`D`, so `σ` is the square of the source in the dual of the microscopic dissipation norm, with no
loss at low frequencies. Combined mode by mode with `Hypocoercivity.lintegral_weight_le_of_duhamel`
this gives the Duhamel term of decay on `ℝ^d`.

## Main results

* `GelfandTriple.MemW.entropy_le_exp_of_absorb`: the Duhamel decay estimate above.

## References

* [DMS15] J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for linear kinetic equations
  conserving mass*, Trans. Amer. Math. Soc. 367 (2015) 3807–3828.
* [Duan11] R. Duan, *Hypocoercivity of linear degenerately dissipative kinetic equations*,
  Nonlinearity 24 (2011) 2165–2189.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace PDEResLib

namespace GelfandTriple

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {G : GelfandTriple V H}
  {a b : ℝ} {p q : ℝ≥0∞} [p.HolderConjugate q] {u : ℝ → V} {w : ℝ → StrongDual ℝ V}

/-- **Hypocoercive decay with a source (Duhamel form).** Let `u' = w` weakly on `(a, b)` with
`w = 𝒜 u + S` a.e., `(K, K♯)` a compatible pair, and `D` a dissipation with
`⟨𝒜 x, x⟩ + ε (⟨K♯ 𝒜 x, x⟩ + ⟨𝒜 x, K x⟩) ≤ -D(x)` on `V`. If the source is absorbed,

  `⟨S, u⟩ + ε (⟨K♯ S, u⟩ + ⟨S, K u⟩) ≤ D(u) - κ (½ ‖u‖² + ε ⟪K u, u⟫) + σ`   a.e.,

with `σ` integrable, then the entropy `E = ½ ‖ũ‖² + ε ⟪K̃u, ũ⟫` satisfies
`E(t) ≤ e^{-κ(t-a)} E(a) + ∫ₐᵗ e^{-κ(t-τ)} σ(τ) dτ` on `[a, b]`. -/
theorem MemW.entropy_le_exp_of_absorb (hab : a < b) (hW : G.MemW a b p q u w) (K : V →L[ℝ] V)
    (Ks : StrongDual ℝ V →L[ℝ] StrongDual ℝ V) (hK : ∀ x, Ks (G.jι x) = G.jι (K x)) (ε : ℝ)
    (𝒜 : V → StrongDual ℝ V) (S : ℝ → StrongDual ℝ V)
    (hw : ∀ᵐ τ ∂volume.restrict (Ioo a b), w τ = 𝒜 (u τ) + S τ) (D : V → ℝ)
    (hdiss : ∀ x, 𝒜 x x + ε * (Ks (𝒜 x) x + 𝒜 x (K x)) ≤ -D x) {κ : ℝ} {σ : ℝ → ℝ}
    (habs : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      S τ (u τ) + ε * (Ks (S τ) (u τ) + S τ (K (u τ))) ≤
        D (u τ) - κ * (1 / 2 * ‖G.ι (u τ)‖ ^ 2 + ε * inner ℝ (G.ι (K (u τ))) (G.ι (u τ))) + σ τ)
    (hσ : IntervalIntegrable σ volume a b) {t : ℝ} (ht : t ∈ Icc a b) :
    1 / 2 * ‖G.continuousRep a b u t‖ ^ 2 +
        ε * inner ℝ (G.continuousRep a b (fun τ => K (u τ)) t) (G.continuousRep a b u t) ≤
      Real.exp (-κ * (t - a)) * (1 / 2 * ‖G.continuousRep a b u a‖ ^ 2 +
        ε * inner ℝ (G.continuousRep a b (fun τ => K (u τ)) a) (G.continuousRep a b u a)) +
      ∫ τ in a..t, Real.exp (-κ * (t - τ)) * σ τ := by
  set E : ℝ → ℝ := fun s => 1 / 2 * ‖G.continuousRep a b u s‖ ^ 2 +
    ε * inner ℝ (G.continuousRep a b (fun τ => K (u τ)) s) (G.continuousRep a b u s) with hEdef
  set e : ℝ → ℝ := fun τ => w τ (u τ) + ε * (Ks (w τ) (u τ) + w τ (K (u τ))) with hedef
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hE : ∀ s ∈ Icc a b, E s = E a + ∫ τ in a..s, e τ := fun s hs => by
    have h : E s - E a = ∫ τ in a..s, e τ := hW.entropy_sub_eq hab K Ks hK ε haI hs
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have he : IntervalIntegrable e volume a b :=
    (hW.intervalIntegrable_apply haI hbI).add
      (((hW.map K Ks hK).intervalIntegrable_cross hW haI hbI).const_mul ε)
  -- the density is at most `-κ E + σ` almost everywhere
  have hrep := hW.continuousRep_ae_eq hab
  have hrepK := (hW.map K Ks hK).continuousRep_ae_eq hab
  have hle : ∀ᵐ τ ∂volume.restrict (Ioc a b), e τ ≤ -κ * E τ + σ τ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [hw, habs, hrep, hrepK] with τ hwτ habsτ hrτ hrKτ
    have hd : 𝒜 (u τ) (u τ) + ε * (Ks (𝒜 (u τ)) (u τ) + 𝒜 (u τ) (K (u τ))) ≤ -D (u τ) :=
      hdiss (u τ)
    simp only [hedef, hEdef, hrτ, hrKτ, hwτ, _root_.add_apply, map_add]
    linarith only [hd, habsτ]
  change E t ≤ Real.exp (-κ * (t - a)) * E a +
    ∫ τ in a..t, Real.exp (-κ * (t - τ)) * σ τ
  clear_value E e
  exact Gronwall.le_exp_neg_mul_add_integral_of_ae_le hE he hσ hle ht

end GelfandTriple

end PDEResLib
